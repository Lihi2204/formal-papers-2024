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

public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_2405_06641.GraphColoring
public import Papers.arxiv_2405_06641.Model
public import Papers.arxiv_2405_06641.Recovery

import PaperLib.InformationTheory.Coding.ReedSolomon
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Fin

/-!
# Nearest-Neighbor Graphs, Latency Optimality, and Binary Storage Codes

Formalization of storage-code admissibility on directed graphs, nearest-neighbor graphs
$\mathcal{G}_{k-1}$, scalar MDS code admissibility via `TauCeti.IsMDS`, per-node worst-case and
average latency optimality characterizations, the $k = 2$ universal uncoded optimality corollary,
and the $(k + 1)$-coloring binary index-coding storage scheme from Sections II-A, III, and IV and
Appendices B, D, and E of Srivathsa Acharya, P. Vijay Kumar, and Viveck R. Cadambe, *On Existence
of Latency Optimal Uncoded Storage Schemes in Geo-Distributed Data Storage Systems*
(`arXiv:2405.06641v1`).

## Main declarations

- `Papers.arxiv_2405_06641.IsAdmissible`, `Papers.arxiv_2405_06641.isAdmissible_def`,
  `Papers.arxiv_2405_06641.UncodedScheme.isAdmissible_toLinearStorageCode_iff`: admissibility of a
  linear storage code on a `Digraph (Fin n)` (`Definition 2`) and equivalence with
  `IsAdmissibleUncoded`.
- `Papers.arxiv_2405_06641.IsNearestNeighborGraph`,
  `Papers.arxiv_2405_06641.isNearestNeighborGraph_def`,
  `Papers.arxiv_2405_06641.IsNearestNeighborGraph.sorted_inNeighbors_rtt_eq`,
  `Papers.arxiv_2405_06641.exists_isNearestNeighborGraph`: loopless nearest-neighbor directed
  subgraphs $\mathcal{G}_{k-1}$ (`Definition 3`, `rem:nng`), their sorted incoming-edge weights
  $\lambda_1^{(i)}, \dots, \lambda_{k-1}^{(i)}$, and existence for all $1 \le k \le n$.
- `Papers.arxiv_2405_06641.LinearStorageCode.isAdmissible_of_isMDS`,
  `Papers.arxiv_2405_06641.exists_scalarMDS_isAdmissible`: admissibility and existence of scalar
  MDS storage codes (`TauCeti.IsMDS C.scalarLinearCode`) on any nearest-neighbor graph
  $\mathcal{G}_{k-1}$ (`Example 3`).
- `Papers.arxiv_2405_06641.IsAdmissible.fileLatency_le_sortedRTT`,
  `Papers.arxiv_2405_06641.IsAdmissible.worstCaseLatency_eq_sortedRTT`: per-node worst-case
  latency optimality $L_{\max}^{(i)}(\mathcal{C}) = \lambda_{k-1}^{(i)}$ of any code admissible on
  $\mathcal{G}_{k-1}$ (`prop:wc_bng`).
- `Papers.arxiv_2405_06641.StorageNetwork.sum_sortedRTT_le_sum_of_card_eq`,
  `Papers.arxiv_2405_06641.StorageNetwork.sum_eq_sum_sortedRTT_iff_of_card_eq`,
  `Papers.arxiv_2405_06641.IsAdmissibleUncoded.averageLatency_eq_lowerBound`,
  `Papers.arxiv_2405_06641.exists_isNearestNeighborGraph_of_optimal_uncoded`: average latency
  optimality of admissible uncoded schemes on $\mathcal{G}_{k-1}$ and the converse
  (`prop: uncoded_bng`, `eq_opt_uncoded`, `app:uncoded_bng`).
- `exists_optimal_uncoded_iff_exists_nearestNeighborGraph_chromaticNumber_eq`,
  `Papers.arxiv_2405_06641.exists_optimal_uncoded_of_two`: necessary and sufficient vertex
  coloring characterization $\chi(\mathcal{H}) = k$ (`thm:vc` + `prop: uncoded_bng`) and universal
  existence of optimal uncoded schemes for $k = 2$ (`corr:k_2`, `app:k_2`).
- `Papers.arxiv_2405_06641.binaryCodeGenMatrix`,
  `Papers.arxiv_2405_06641.binaryStorageCode`,
  `Papers.arxiv_2405_06641.binaryStorageCode_isAdmissible`,
  `Papers.arxiv_2405_06641.binaryStorageCode_worstCaseLatency_eq`,
  `Papers.arxiv_2405_06641.exists_binaryStorageCode_of_chromaticNumber_eq_succ`,
  `Papers.arxiv_2405_06641.binaryStorageCode_encode_coded_node`,
  `Papers.arxiv_2405_06641.binaryStorageCode_decode_missingFile`: the binary ($\mathbb{F}_2$)
  index-coding storage scheme for $\chi(\mathcal{H}) = k + 1$, its admissibility, per-node
  worst-case latency optimality, and explicit XOR encoding/decoding identities (`sec:coded storage`,
  `sec:binary code`, `eq_index_coding`, `app:binary code`).

## Source correspondence

- **Section II-A** (Definition 2): `IsAdmissible`,
  `UncodedScheme.isAdmissible_toLinearStorageCode_iff`.
- **Section III** (Definition 3, Example 3):
  `IsNearestNeighborGraph`, `IsNearestNeighborGraph.sorted_inNeighbors_rtt_eq`,
  `exists_isNearestNeighborGraph`, `LinearStorageCode.isAdmissible_of_isMDS`,
  `IsAdmissible.fileLatency_le_sortedRTT`, `IsAdmissible.worstCaseLatency_eq_sortedRTT`.
- **Section III & Appendix B** (`\label{prop: uncoded_bng}`, `\eqref{eq_opt_uncoded}`):
  `StorageNetwork.sum_sortedRTT_le_sum_of_card_eq`,
  `StorageNetwork.sum_eq_sum_sortedRTT_iff_of_card_eq`,
  `IsAdmissibleUncoded.averageLatency_eq_lowerBound`,
  `exists_isNearestNeighborGraph_of_optimal_uncoded`.
- **Section III & Appendix D**:
  `exists_optimal_uncoded_iff_exists_nearestNeighborGraph_chromaticNumber_eq`,
  `exists_optimal_uncoded_of_two`.
- **Section IV & Appendix E** (`\label{sec:coded storage}`,
  `\eqref{eq_index_coding}`): `binaryCodeGenMatrix`,
  `binaryStorageCode`, `binaryStorageCode_isAdmissible`,
  `binaryStorageCode_worstCaseLatency_eq`,
  `exists_binaryStorageCode_of_chromaticNumber_eq_succ`, `binaryStorageCode_encode_coded_node`,
  `binaryStorageCode_decode_missingFile`.

## Formalization notes

Proposition 3 (`\eqref{eq_opt_uncoded}`) prints `\sum_{j \in [k]} \lambda_j^{(i)}` (1-based)
instead of the 0-based sum `\sum_{j = 0}^{k - 1} \lambda_j^{(i)}` proved in Appendix B; Appendix E
writes `W_{\mu(t)} = X_t - \sum_{f \in S, f \ne r} W_f` instead of
`W_{\mu(r)} = X_t - \sum_{f \in S \setminus \{\mu(r)\}} W_f`. Both discrepancies are witnessed in
`Papers/arxiv_2405_06641/Errata.lean` and documented in `Papers/arxiv_2405_06641/README.md`
(`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2405_06641

/-! ### Admissible Storage Codes on a Directed Graph -/

/-- A linear storage code `C` is admissible on a directed graph `D` if every node `i : Fin n`
can linearly decode every information file `j : Fin k` using only its own stored data and the data
stored at its incoming neighbors in `D` (i.e., from `closedInNeighborhood D i`). -/
def IsAdmissible {n k α : ℕ} {F : Type*} [Field F] (C : LinearStorageCode n k α F)
    (D : Digraph (Fin n)) : Prop :=
  ∀ i : Fin n, ∀ j : Fin k, C.CanDecodeFile (closedInNeighborhood D i) j

/-- Definitional expansion of `IsAdmissible`. -/
theorem isAdmissible_def {n k α : ℕ} {F : Type*} [Field F] (C : LinearStorageCode n k α F)
    (D : Digraph (Fin n)) :
    IsAdmissible C D ↔ ∀ i : Fin n, ∀ j : Fin k, C.CanDecodeFile (closedInNeighborhood D i) j := by
  rfl

/-- Monotonicity of code admissibility: if `C` is admissible on `D₁` and every incoming neighbor
in `D₁` is also an incoming neighbor in `D₂`, then `C` is admissible on `D₂`. -/
theorem IsAdmissible.mono {n k α : ℕ} {F : Type*} [Field F] {C : LinearStorageCode n k α F}
    {D₁ D₂ : Digraph (Fin n)} (h : IsAdmissible C D₁)
    (hsub : ∀ i : Fin n, inNeighbors D₁ i ⊆ inNeighbors D₂ i) :
    IsAdmissible C D₂ := fun i j ↦ by
  have hsub' : closedInNeighborhood D₁ i ⊆ closedInNeighborhood D₂ i := by
    rw [closedInNeighborhood_def, closedInNeighborhood_def]
    exact Finset.insert_subset_insert i (hsub i)
  exact (h i j).mono hsub'

/-- The linear storage code induced by a surjective uncoded storage scheme `σ` is admissible on a
directed graph `D` if and only if `σ` satisfies `IsAdmissibleUncoded σ D`. -/
@[simp, grind =]
theorem UncodedScheme.isAdmissible_toLinearStorageCode_iff (F : Type*) [Field F] {n k : ℕ}
    (σ : UncodedScheme n k) (hσ : Function.Surjective σ) (D : Digraph (Fin n)) :
    IsAdmissible (σ.toLinearStorageCode F hσ) D ↔ IsAdmissibleUncoded σ D := by
  simp [isAdmissible_def, isAdmissibleUncoded_def, UncodedScheme.canDecodeFile_iff]

/-! ### Nearest-Neighbor Graphs $\mathcal{G}_{k-1}$ -/

/-- A loopless directed graph `D` on a storage network `G` is a `(k - 1)`-nearest-neighbor graph
($\mathcal{G}_{k-1}$) if `D` has no self-loops, every node `i : Fin n` has exactly `k - 1` incoming
neighbors, and every incoming neighbor `t ∈ inNeighbors D i` satisfies
$\tau(t, i) \le \tau(u, i)$ for all nodes `u ∉ closedInNeighborhood D i`. -/
def IsNearestNeighborGraph {n : ℕ} (G : StorageNetwork n) (k : ℕ) (D : Digraph (Fin n)) : Prop :=
  D.IsLoopless ∧
    ∀ i : Fin n,
      (inNeighbors D i).card = k - 1 ∧
        ∀ t ∈ inNeighbors D i, ∀ u : Fin n, u ∉ closedInNeighborhood D i → G.rtt t i ≤ G.rtt u i

/-- Definitional expansion of `IsNearestNeighborGraph`. -/
theorem isNearestNeighborGraph_def {n : ℕ} (G : StorageNetwork n) (k : ℕ)
    (D : Digraph (Fin n)) :
    IsNearestNeighborGraph G k D ↔
      D.IsLoopless ∧
        ∀ i : Fin n,
          (inNeighbors D i).card = k - 1 ∧
            ∀ t ∈ inNeighbors D i,
              ∀ u : Fin n, u ∉ closedInNeighborhood D i → G.rtt t i ≤ G.rtt u i := by
  rfl

/-- Every nearest-neighbor graph `D` is loopless. -/
theorem IsNearestNeighborGraph.isLoopless {n : ℕ} {G : StorageNetwork n} {k : ℕ}
    {D : Digraph (Fin n)} (hD : IsNearestNeighborGraph G k D) : D.IsLoopless :=
  hD.1

/-- In a `(k - 1)`-nearest-neighbor graph `D`, every node `i` has `k - 1` incoming neighbors. -/
theorem IsNearestNeighborGraph.card_inNeighbors {n : ℕ} {G : StorageNetwork n} {k : ℕ}
    {D : Digraph (Fin n)} (hD : IsNearestNeighborGraph G k D) (i : Fin n) :
    (inNeighbors D i).card = k - 1 :=
  (hD.2 i).1

/-- In a `(k - 1)`-nearest-neighbor graph `D` with `1 ≤ k`, every node `i` has closed
in-neighborhood of cardinality `k`. -/
theorem IsNearestNeighborGraph.card_closedInNeighborhood {n : ℕ} {G : StorageNetwork n} {k : ℕ}
    {D : Digraph (Fin n)} (hD : IsNearestNeighborGraph G k D) (hk : 1 ≤ k) (i : Fin n) :
    (closedInNeighborhood D i).card = k := by
  rw [Papers.arxiv_2405_06641.card_closedInNeighborhood hD.isLoopless,
    hD.card_inNeighbors i, Nat.sub_add_cancel hk]

/-- In a `(k - 1)`-nearest-neighbor graph `D`, every node `t` in the closed in-neighborhood of `i`
has round-trip time to `i` at most that of any node `u` outside the closed in-neighborhood of `i`.
-/
theorem IsNearestNeighborGraph.rtt_le_of_mem_closedInNeighborhood {n : ℕ} {G : StorageNetwork n}
    {k : ℕ} {D : Digraph (Fin n)} (hD : IsNearestNeighborGraph G k D) (i : Fin n)
    {t u : Fin n} (ht : t ∈ closedInNeighborhood D i) (hu : u ∉ closedInNeighborhood D i) :
    G.rtt t i ≤ G.rtt u i := by
  rcases (mem_closedInNeighborhood D i t).mp ht with rfl | ht_in
  · rw [G.rtt_self_eq]
    exact G.rtt_nonneg u t
  · exact (hD.2 i).2 t ((mem_inNeighbors D i t).mpr ht_in) u hu

/-- In a `(k - 1)`-nearest-neighbor graph `D` with `1 ≤ k ≤ n`, every node `t` in the closed
in-neighborhood of `i` has round-trip time $\tau(t, i) \le \lambda_{k-1}^{(i)}$. -/
theorem IsNearestNeighborGraph.rtt_le_sortedRTT {n : ℕ} {G : StorageNetwork n} {k : ℕ}
    {D : Digraph (Fin n)} (hD : IsNearestNeighborGraph G k D) (hk : 1 ≤ k) (hkn : k ≤ n)
    (i : Fin n) {t : Fin n} (ht : t ∈ closedInNeighborhood D i) :
    G.rtt t i ≤
      G.sortedRTT i ⟨k - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hk Nat.one_pos) hkn⟩ := by
  let m : Fin n := ⟨k - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hk Nat.one_pos) hkn⟩
  let L : ℝ := G.sortedRTT i m
  change G.rtt t i ≤ L
  by_contra! hgt
  have hcard_le : m.val < (Finset.univ.filter fun u : Fin n ↦ G.rtt u i ≤ L).card :=
    (G.lt_card_rtt_le_iff_sortedRTT_le i m L).mpr le_rfl
  have hnot_sub :
      ¬ (Finset.univ.filter fun u : Fin n ↦ G.rtt u i ≤ L) ⊆
          (closedInNeighborhood D i).erase t := by
    intro hsub
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem ht, hD.card_closedInNeighborhood hk i] at hle
    exact Nat.lt_irrefl (k - 1) (lt_of_lt_of_le hcard_le hle)
  obtain ⟨u, hu_filt, hu_not_erase⟩ := Finset.not_subset.mp hnot_sub
  have huL : G.rtt u i ≤ L := (Finset.mem_filter.mp hu_filt).2
  have hut : u ≠ t := by
    rintro rfl
    exact not_le_of_gt hgt huL
  have hu_not_mem : u ∉ closedInNeighborhood D i := fun hu_mem ↦
    hu_not_erase (Finset.mem_erase.mpr ⟨hut, hu_mem⟩)
  have hle : G.rtt t i ≤ G.rtt u i :=
    hD.rtt_le_of_mem_closedInNeighborhood i ht hu_not_mem
  exact not_lt_of_ge (le_trans hle huL) hgt

private lemma sortedRTT_orderIso_eq {n : ℕ} (G : StorageNetwork n) (i : Fin n)
    {k : ℕ} (hkn : k ≤ n) {S : Finset (Fin n)} (hS : S.card = k)
    (hle : ∀ t ∈ S, ∀ u : Fin n, u ∉ S → G.rtt t i ≤ G.rtt u i) :
    let τ : Equiv.Perm (Fin n) := Tuple.sort (fun t ↦ G.rtt t i)
    let P : Finset (Fin n) := S.image τ.symm
    let hP : P.card = k := by rw [Finset.card_image_of_injective S τ.symm.injective, hS]
    let e : Fin k ≃o P := P.orderIsoOfFin hP
    ∀ j : Fin k, G.sortedRTT i (e j).1 = G.sortedRTT i (Fin.castLE hkn j) := by
  classical
  intro τ P hP e j
  refine le_antisymm ?_ ?_
  · have himg :
        P.filter (fun m : Fin n ↦ m < (e j).1) =
          (Finset.Iio j).image (fun j' : Fin k ↦ (e j').1) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Iio]
      refine ⟨?_, ?_⟩
      · rintro ⟨hmP, hmlt⟩
        refine ⟨e.symm ⟨m, hmP⟩, ?_, by simp⟩
        exact e.symm_apply_lt.mpr hmlt
      · rintro ⟨j', hj', rfl⟩
        exact ⟨(e j').2, e.strictMono hj'⟩
    have hnot_sub :
        ¬ Finset.Iic (Fin.castLE hkn j) ⊆ P.filter (fun m : Fin n ↦ m < (e j).1) := by
      intro hsub
      have hcard_le := Finset.card_le_card hsub
      have hinj : Function.Injective (fun j' : Fin k ↦ (e j').1) :=
        Subtype.val_injective.comp e.injective
      rw [himg, Finset.card_image_of_injective _ hinj, Fin.card_Iic, Fin.card_Iio,
        Fin.val_castLE] at hcard_le
      exact Nat.not_succ_le_self j.val hcard_le
    obtain ⟨m, hm_Iic, hm_not_filt⟩ := Finset.not_subset.mp hnot_sub
    have hm_le : m ≤ Fin.castLE hkn j := Finset.mem_Iic.mp hm_Iic
    by_cases hmP : m ∈ P
    · have he_le : (e j).1 ≤ m := not_lt.mp fun hlt ↦
        hm_not_filt (Finset.mem_filter.mpr ⟨hmP, hlt⟩)
      exact G.monotone_sortedRTT i (le_trans he_le hm_le)
    · have hτe_mem : τ (e j).1 ∈ S := by
        obtain ⟨t, htS, hτt⟩ := Finset.mem_image.mp (e j).2
        have hEq : τ (e j).1 = t := by rw [← hτt, τ.apply_symm_apply]
        rwa [hEq]
      have hτm_notMem : τ m ∉ S := fun hmem ↦
        hmP (Finset.mem_image.mpr ⟨τ m, hmem, τ.symm_apply_apply m⟩)
      have hrtt_le : G.sortedRTT i (e j).1 ≤ G.sortedRTT i m := by
        rw [G.sortedRTT_def, G.sortedRTT_def]
        exact hle (τ (e j).1) hτe_mem (τ m) hτm_notMem
      exact le_trans hrtt_le (G.monotone_sortedRTT i hm_le)
  · refine G.monotone_sortedRTT i ?_
    by_contra! hlt
    have hsub : P.filter (fun m : Fin n ↦ m ≤ (e j).1) ⊆ Finset.Iio (Fin.castLE hkn j) := by
      intro m hm
      rw [Finset.mem_Iio]
      exact lt_of_le_of_lt (Finset.mem_filter.mp hm).2 hlt
    have himg :
        P.filter (fun m : Fin n ↦ m ≤ (e j).1) =
          (Finset.Iic j).image (fun j' : Fin k ↦ (e j').1) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Iic]
      refine ⟨?_, ?_⟩
      · rintro ⟨hmP, hmle⟩
        refine ⟨e.symm ⟨m, hmP⟩, ?_, by simp⟩
        exact e.symm_apply_le.mpr hmle
      · rintro ⟨j', hj', rfl⟩
        exact ⟨(e j').2, e.monotone hj'⟩
    have hcard_le := Finset.card_le_card hsub
    have hinj : Function.Injective (fun j' : Fin k ↦ (e j').1) :=
      Subtype.val_injective.comp e.injective
    rw [himg, Finset.card_image_of_injective _ hinj, Fin.card_Iic, Fin.card_Iio,
      Fin.val_castLE] at hcard_le
    exact Nat.not_succ_le_self j.val hcard_le

/-- Remark 1 (`rem:nng`): in a `(k - 1)`-nearest-neighbor graph `D` with `1 ≤ k ≤ n`, the
incoming edges to node `i`, when sorted in ascending order of round-trip time, have weights
$\lambda_1^{(i)}, \dots, \lambda_{k-1}^{(i)}$. -/
theorem IsNearestNeighborGraph.sorted_inNeighbors_rtt_eq {n : ℕ} {G : StorageNetwork n} {k : ℕ}
    {D : Digraph (Fin n)} (hD : IsNearestNeighborGraph G k D) (hk : 1 ≤ k) (hkn : k ≤ n)
    (i : Fin n) (e : Fin (k - 1) ≃ ↥(inNeighbors D i)) (m : Fin (k - 1)) :
    G.rtt (e (Tuple.sort (fun r : Fin (k - 1) ↦ G.rtt (e r).1 i) m)).1 i =
      G.sortedRTT i ⟨m.val + 1, by omega⟩ := by
  classical
  let f : Fin (k - 1) → ℝ := fun r ↦ G.rtt (e r).1 i
  let g : Fin (k - 1) → ℝ := fun r ↦ G.sortedRTT i ⟨r.val + 1, by omega⟩
  have hmono_g : Monotone g := fun a b hab ↦
    G.monotone_sortedRTT i (Fin.le_def.mpr (Nat.add_le_add_right hab 1))
  let S : Finset (Fin n) := closedInNeighborhood D i
  have hS : S.card = k := hD.card_closedInNeighborhood hk i
  let τ : Equiv.Perm (Fin n) := Tuple.sort (fun t ↦ G.rtt t i)
  let P : Finset (Fin n) := S.image τ.symm
  have hP : P.card = k := by
    rw [Finset.card_image_of_injective S τ.symm.injective, hS]
  let ord : Fin k ≃o P := P.orderIsoOfFin hP
  have hord : ∀ j : Fin k, G.sortedRTT i (ord j).1 = G.sortedRTT i (Fin.castLE hkn j) :=
    sortedRTT_orderIso_eq G i hkn hS fun t ht u hu ↦
      hD.rtt_le_of_mem_closedInNeighborhood i ht hu
  have hmult_S :
      S.val.map (fun t ↦ G.rtt t i) =
        (Finset.univ : Finset (Fin k)).val.map (fun j ↦ G.sortedRTT i (Fin.castLE hkn j)) := by
    have hS_eq : S = P.image τ := by
      ext t
      simp [P]
    have hP_eq : P = (Finset.univ : Finset (Fin k)).image (fun j ↦ (ord j).1) := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun hx ↦ ⟨ord.symm ⟨x, hx⟩, by simp⟩, fun ⟨j, hj⟩ ↦ hj ▸ (ord j).2⟩
    have hinj_ord : Function.Injective (fun j : Fin k ↦ (ord j).1) :=
      Subtype.val_injective.comp ord.injective
    rw [hS_eq, Finset.image_val_of_injOn (τ.injective.injOn), Multiset.map_map]
    rw [hP_eq, Finset.image_val_of_injOn (hinj_ord.injOn), Multiset.map_map]
    refine Multiset.map_congr rfl fun j _ ↦ ?_
    change G.rtt (τ (ord j).1) i = G.sortedRTT i (Fin.castLE hkn j)
    rw [← G.sortedRTT_def i (ord j).1, hord j]
  have hmult_in :
      (inNeighbors D i).val.map (fun t ↦ G.rtt t i) =
        (Finset.univ : Finset (Fin (k - 1))).val.map g := by
    have hS_ins : S = insert i (inNeighbors D i) := closedInNeighborhood_def D i
    have hi_notMem : i ∉ inNeighbors D i := notMem_inNeighbors_self hD.isLoopless i
    have hL : S.val.map (fun t ↦ G.rtt t i) =
        (0 : ℝ) ::ₘ (inNeighbors D i).val.map (fun t ↦ G.rtt t i) := by
      rw [hS_ins, Finset.insert_val_of_notMem hi_notMem, Multiset.map_cons, G.rtt_self_eq]
    have hR : (Finset.univ : Finset (Fin k)).val.map (fun j ↦ G.sortedRTT i (Fin.castLE hkn j)) =
        (0 : ℝ) ::ₘ (Finset.univ : Finset (Fin (k - 1))).val.map g := by
      let zeroFin : Fin k := ⟨0, hk⟩
      let succFin : Fin (k - 1) → Fin k := fun r ↦ ⟨r.val + 1, by omega⟩
      have hsucc_inj : Function.Injective succFin := fun a b h ↦
        Fin.ext (Nat.succ.inj (congrArg Fin.val h))
      have huniv :
          (Finset.univ : Finset (Fin k)) =
            insert zeroFin ((Finset.univ : Finset (Fin (k - 1))).image succFin) := by
        ext j
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and, true_iff]
        by_cases hj : j.val = 0
        · exact Or.inl (Fin.ext hj)
        · right
          refine ⟨⟨j.val - 1, by omega⟩, Fin.ext ?_⟩
          dsimp [succFin]
          omega
      have hzero_notMem : zeroFin ∉ (Finset.univ : Finset (Fin (k - 1))).image succFin := by
        simp [zeroFin, succFin]
      rw [huniv, Finset.insert_val_of_notMem hzero_notMem, Multiset.map_cons,
        Finset.image_val_of_injOn hsucc_inj.injOn, Multiset.map_map]
      congr 1
      · exact G.sortedRTT_zero i (Fin.castLE hkn zeroFin) rfl
    rw [hL, hR] at hmult_S
    exact (Multiset.cons_inj_right (0 : ℝ)).mp hmult_S
  have hmult_fg :
      (Finset.univ : Finset (Fin (k - 1))).val.map (fun x ↦ f (Tuple.sort f x)) =
        (Finset.univ : Finset (Fin (k - 1))).val.map g := by
    have hperm :
        (Finset.univ : Finset (Fin (k - 1))).val.map (fun x ↦ f (Tuple.sort f x)) =
          (Finset.univ : Finset (Fin (k - 1))).val.map f := by
      change (Finset.univ : Finset (Fin (k - 1))).val.map (f ∘ Tuple.sort f) = _
      rw [← Multiset.map_map]
      congr 1
      have hbij : (Finset.univ : Finset (Fin (k - 1))).image (Tuple.sort f) = Finset.univ := by
        ext x
        simp
      rw [← Finset.image_val_of_injOn (Tuple.sort f).injective.injOn, hbij]
    have hmap_e :
        (Finset.univ : Finset (Fin (k - 1))).val.map f =
          (inNeighbors D i).val.map (fun t ↦ G.rtt t i) := by
      have hinj_e : Function.Injective (fun r : Fin (k - 1) ↦ (e r).1) :=
        Subtype.val_injective.comp e.injective
      have himg_e :
          (Finset.univ : Finset (Fin (k - 1))).image (fun r ↦ (e r).1) = inNeighbors D i := by
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨r, hr⟩ ↦ hr ▸ (e r).2, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp⟩⟩
      rw [← himg_e, Finset.image_val_of_injOn hinj_e.injOn, Multiset.map_map]
      rfl
    rw [hperm, hmap_e, hmult_in]
  have hlist :
      List.ofFn (fun x ↦ f (Tuple.sort f x)) = List.ofFn g := by
    have hperm_list : (List.ofFn (fun x ↦ f (Tuple.sort f x))).Perm (List.ofFn g) := by
      rw [← Multiset.coe_eq_coe]
      simpa [Fin.univ_val_map] using hmult_fg
    have hsort1 : (List.ofFn (fun x ↦ f (Tuple.sort f x))).Pairwise (· ≤ ·) :=
      List.pairwise_ofFn.mpr fun a b hab ↦ Tuple.monotone_sort f (le_of_lt hab)
    have hsort2 : (List.ofFn g).Pairwise (· ≤ ·) :=
      List.pairwise_ofFn.mpr fun a b hab ↦ hmono_g (le_of_lt hab)
    exact List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2) hsort1 hsort2 hperm_list
  have hfun : (fun x ↦ f (Tuple.sort f x)) = g := List.ofFn_injective hlist
  exact congr_fun hfun m

private abbrev SelfFirstKey : Type := ℕ ×ₗ ℝ

private def selfFirstKey {n : ℕ} (G : StorageNetwork n) (i t : Fin n) : SelfFirstKey :=
  toLex (if t = i then 0 else 1, G.rtt t i)

/-- For any storage network `G` on `n` nodes and any `1 ≤ k ≤ n`, there exists a
`(k - 1)`-nearest-neighbor directed graph `D` of `G`. -/
theorem exists_isNearestNeighborGraph {n : ℕ} (G : StorageNetwork n) (k : ℕ) (hk : 1 ≤ k)
    (hkn : k ≤ n) :
    ∃ D : Digraph (Fin n), IsNearestNeighborGraph G k D := by
  classical
  have hn : 0 < n := Nat.lt_of_lt_of_le hk hkn
  let π : Fin n → Equiv.Perm (Fin n) := fun i ↦ Tuple.sort (selfFirstKey G i)
  let S : Fin n → Finset (Fin n) := fun i ↦
    (Finset.univ : Finset (Fin k)).image fun j : Fin k ↦ π i (Fin.castLE hkn j)
  have hπ0 : ∀ i : Fin n, π i ⟨0, hn⟩ = i := by
    intro i
    have h0_le : (⟨0, hn⟩ : Fin n) ≤ (π i).symm i := Fin.le_def.mpr (Nat.zero_le _)
    have hle : selfFirstKey G i (π i ⟨0, hn⟩) ≤ selfFirstKey G i (π i ((π i).symm i)) :=
      Tuple.monotone_sort (selfFirstKey G i) h0_le
    rw [(π i).apply_symm_apply] at hle
    by_contra hne
    have h1 : (ofLex (selfFirstKey G i (π i ⟨0, hn⟩))).1 ≤ (ofLex (selfFirstKey G i i)).1 :=
      (Prod.Lex.le_iff.mp hle).elim le_of_lt fun h ↦ le_of_eq h.1
    simp [selfFirstKey, hne] at h1
  have hi_mem : ∀ i : Fin n, i ∈ S i := by
    intro i
    rw [Finset.mem_image]
    refine ⟨⟨0, hk⟩, Finset.mem_univ _, ?_⟩
    exact hπ0 i
  have hScard : ∀ i : Fin n, (S i).card = k := by
    intro i
    dsimp [S]
    have hinj : Function.Injective (fun j : Fin k ↦ π i (Fin.castLE hkn j)) :=
      (π i).injective.comp (Fin.castLE_injective hkn)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  let D : Digraph (Fin n) := ⟨fun t i ↦ t ∈ (S i).erase i⟩
  have hD_loopless : D.IsLoopless := by
    rw [Digraph.isLoopless_iff]
    intro i hi
    exact (Finset.notMem_erase i (S i)) hi
  have hin : ∀ i : Fin n, inNeighbors D i = (S i).erase i := fun i ↦ by
    ext t
    simp [D]
  have hclosed : ∀ i : Fin n, closedInNeighborhood D i = S i := fun i ↦ by
    rw [closedInNeighborhood_def, hin i, Finset.insert_erase (hi_mem i)]
  refine ⟨D, hD_loopless, fun i ↦ ⟨?_, ?_⟩⟩
  · rw [hin i, Finset.card_erase_of_mem (hi_mem i), hScard i]
  · intro t ht u hu
    rw [hin i] at ht
    rw [hclosed i] at hu
    have ht_ne : t ≠ i := (Finset.mem_erase.mp ht).1
    have ht_S : t ∈ S i := (Finset.mem_erase.mp ht).2
    have hu_ne : u ≠ i := fun h ↦ hu (h ▸ hi_mem i)
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ht_S
    let mu : Fin n := (π i).symm u
    have hmu_ge : k ≤ mu.val := by
      by_contra! hlt
      apply hu
      rw [Finset.mem_image]
      refine ⟨⟨mu.val, hlt⟩, Finset.mem_univ _, ?_⟩
      exact (π i).apply_symm_apply u
    have hidx_le : Fin.castLE hkn j ≤ mu := Fin.le_def.mpr (le_trans (le_of_lt j.isLt) hmu_ge)
    have hkey_le :
        selfFirstKey G i (π i (Fin.castLE hkn j)) ≤ selfFirstKey G i (π i mu) :=
      Tuple.monotone_sort (selfFirstKey G i) hidx_le
    rw [(π i).apply_symm_apply u] at hkey_le
    rcases Prod.Lex.le_iff.mp hkey_le with hlt | ⟨_, hrtt⟩
    · simp [selfFirstKey, ht_ne, hu_ne] at hlt
    · simpa [selfFirstKey] using hrtt

/-! ### Example 3: Scalar MDS Codes and Proposition 2 (Worst-Case Latency Optimality) -/

/-- Example 3: every scalar ($\alpha = 1$) storage code generating an MDS linear code
(`TauCeti.IsMDS C.scalarLinearCode`) is admissible on any `(k - 1)`-nearest-neighbor graph
$\mathcal{G}_{k-1}$ when $1 \le k$. -/
theorem LinearStorageCode.isAdmissible_of_isMDS {n k : ℕ} {G : StorageNetwork n}
    {D : Digraph (Fin n)} {F : Type*} [Field F] [DecidableEq F] {C : LinearStorageCode n k 1 F}
    (hMDS : TauCeti.IsMDS C.scalarLinearCode) (hD : IsNearestNeighborGraph G k D) (hk : 1 ≤ k) :
    IsAdmissible C D :=
  fun i j ↦ C.canDecodeFile_of_isMDS hMDS (hD.card_closedInNeighborhood hk i) j

private lemma exists_scalarMDS_of_prime {n k p : ℕ} [Fact (Nat.Prime p)]
    (G : StorageNetwork n) (hnp : n ≤ p) (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F)
      (C : LinearStorageCode n k 1 F),
      TauCeti.IsMDS C.scalarLinearCode ∧
        ∀ D : Digraph (Fin n), IsNearestNeighborGraph G k D → IsAdmissible C D := by
  let α : Fin n → ZMod p := fun i ↦ (i.val : ZMod p)
  have hα : Function.Injective α := fun i j hij ↦ by
    have hi : i.val < p := lt_of_lt_of_le i.isLt hnp
    have hj : j.val < p := lt_of_lt_of_le j.isLt hnp
    have hval : (i.val : ZMod p).val = (j.val : ZMod p).val := congrArg ZMod.val hij
    rw [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] at hval
    exact Fin.ext hval
  let G_mat : Matrix (Fin k) (Fin n) (ZMod p) := TauCeti.grsVandermonde α 1 k
  have hli : LinearIndependent (ZMod p) G_mat.row :=
    TauCeti.linearIndependent_row_grsVandermonde hα 1 (by simpa using hkn)
  let G_code : Matrix (Fin k × Fin 1) (Fin n × Fin 1) (ZMod p) :=
    Matrix.of fun (j, _) (i, _) ↦ G_mat j i
  have hinj : Function.Injective G_code.vecMul := by
    intro w₁ w₂ hw
    have hlin :
        ∑ j : Fin k, w₁ (j, 0) • G_mat.row j = ∑ j : Fin k, w₂ (j, 0) • G_mat.row j := by
      ext i
      have hwi := congr_fun hw (i, 0)
      simpa [G_code, Matrix.vecMul, dotProduct, Matrix.row, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Fintype.sum_prod_type] using hwi
    have hcoeff := Fintype.linearIndependent_iff.mp hli (fun j ↦ w₁ (j, 0) - w₂ (j, 0)) (by
      simp_rw [sub_smul, Finset.sum_sub_distrib, hlin, sub_self])
    ext ⟨j, a⟩
    obtain rfl : a = 0 := Subsingleton.elim a 0
    exact sub_eq_zero.mp (hcoeff j)
  let C : LinearStorageCode n k 1 (ZMod p) := ⟨G_code, hinj⟩
  have hscalar : C.scalarGenMatrix = G_mat := by
    ext j i
    rw [LinearStorageCode.scalarGenMatrix_apply]
    rfl
  have hcode : C.scalarLinearCode = TauCeti.reedSolomonCode α k := by
    rw [LinearStorageCode.scalarLinearCode_def, hscalar, TauCeti.generatedBy_grsVandermonde,
      ← TauCeti.reedSolomonCode_def]
  have hMDS : TauCeti.IsMDS C.scalarLinearCode := by
    rw [hcode]
    exact TauCeti.isMDS_reedSolomonCode hα hk (by simpa using hkn)
  exact ⟨ZMod p, inferInstance, inferInstance, inferInstance, C, hMDS, fun D hD ↦
    C.isAdmissible_of_isMDS hMDS hD hk⟩

/-- Existence of admissible codes on $\mathcal{G}_{k-1}$ (Section III, Example 3): for any storage
network `G` on `n` nodes and any `1 ≤ k ≤ n`, there exist a finite field `F` and a scalar
($\alpha = 1$) linear storage code `C` whose underlying linear code is MDS
(`TauCeti.IsMDS C.scalarLinearCode`), and which is therefore admissible on every
`(k - 1)`-nearest-neighbor graph `D` of `G`. -/
theorem exists_scalarMDS_isAdmissible {n k : ℕ} (G : StorageNetwork n) (hk : 1 ≤ k)
    (hkn : k ≤ n) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F)
      (C : LinearStorageCode n k 1 F),
      TauCeti.IsMDS C.scalarLinearCode ∧
        ∀ D : Digraph (Fin n), IsNearestNeighborGraph G k D → IsAdmissible C D := by
  obtain ⟨p, hnp, hp⟩ := Nat.exists_infinite_primes n
  exact @exists_scalarMDS_of_prime n k p ⟨hp⟩ G hnp hk hkn

/-- For any storage code `C` admissible on a `(k - 1)`-nearest-neighbor graph `D`, the recovery
latency $l_j^{(i)}$ of every file $j$ at every node $i$ is at most $\lambda_{k-1}^{(i)}$. -/
theorem IsAdmissible.fileLatency_le_sortedRTT {n k α : ℕ} {G : StorageNetwork n}
    {D : Digraph (Fin n)} {F : Type*} [Field F] {C : LinearStorageCode n k α F}
    (hadm : IsAdmissible C D) (hD : IsNearestNeighborGraph G k D) (hk : 1 ≤ k) (hkn : k ≤ n)
    (i : Fin n) (j : Fin k) :
    G.fileLatency C i j ≤
      G.sortedRTT i ⟨k - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hk Nat.one_pos) hkn⟩ :=
  G.fileLatency_le_of_canDecodeFile C i j (G.sortedRTT_nonneg i _) (hadm i j) fun _ ht ↦
    hD.rtt_le_sortedRTT hk hkn i ht

/-- Proposition 2 (`prop:wc_bng`): any linear storage code `C` with positive sub-packetization `α`
that is admissible on a `(k - 1)`-nearest-neighbor graph `D` achieves the per-node worst-case
latency lower bound $L_{\max}^{(i)}(\mathcal{C}) = \lambda_{k-1}^{(i)}$ at every node `i`. -/
theorem IsAdmissible.worstCaseLatency_eq_sortedRTT {n k α : ℕ} [NeZero α] {G : StorageNetwork n}
    {D : Digraph (Fin n)} {F : Type*} [Field F] {C : LinearStorageCode n k α F}
    (hadm : IsAdmissible C D) (hD : IsNearestNeighborGraph G k D) (hk : 1 ≤ k) (hkn : k ≤ n)
    (i : Fin n) :
    G.worstCaseLatency C i =
      G.sortedRTT i ⟨k - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hk Nat.one_pos) hkn⟩ := by
  have : NeZero k := ⟨Nat.ne_of_gt hk⟩
  refine le_antisymm ?_ (G.sortedRTT_le_worstCaseLatency C i hk hkn)
  rw [G.worstCaseLatency_le_iff]
  exact hadm.fileLatency_le_sortedRTT hD hk hkn i

/-! ### Proposition 3: Uncoded Average Latency Optimality and Converse on $\mathcal{G}_{k-1}$ -/

/-- For any node `i : Fin n` and any `k`-element subset `S : Finset (Fin n)` of nodes (`k ≤ n`),
the sum of the `k` smallest round-trip times $\sum_{j < k} \lambda_j^{(i)}$ to node `i` is at most
the sum $\sum_{t \in S} \tau(t, i)$ of round-trip times from `S` to `i`. -/
theorem StorageNetwork.sum_sortedRTT_le_sum_of_card_eq {n : ℕ} (G : StorageNetwork n) (i : Fin n)
    {k : ℕ} (hkn : k ≤ n) {S : Finset (Fin n)} (hS : S.card = k) :
    ∑ j : Fin k, G.sortedRTT i (Fin.castLE hkn j) ≤ ∑ t ∈ S, G.rtt t i := by
  classical
  let τ : Equiv.Perm (Fin n) := Tuple.sort (fun t ↦ G.rtt t i)
  let P : Finset (Fin n) := S.image τ.symm
  have hP : P.card = k := by
    rw [Finset.card_image_of_injective S τ.symm.injective, hS]
  have hsum_P : ∑ t ∈ S, G.rtt t i = ∑ m ∈ P, G.sortedRTT i m := by
    have hS_eq : S = P.image τ := by
      ext t
      simp [P]
    rw [hS_eq, Finset.sum_image (fun _ _ _ _ h ↦ τ.injective h)]
    exact Finset.sum_congr rfl fun m _ ↦ (G.sortedRTT_def i m).symm
  let e : Fin k ≃o P := P.orderIsoOfFin hP
  have hsum_e : ∑ m ∈ P, G.sortedRTT i m = ∑ j : Fin k, G.sortedRTT i (e j).1 := by
    rw [← Finset.sum_coe_sort P (G.sortedRTT i)]
    exact (Equiv.sum_comp e.toEquiv (fun x : P ↦ G.sortedRTT i x.1)).symm
  rw [hsum_P, hsum_e]
  refine Finset.sum_le_sum fun j _ ↦ G.monotone_sortedRTT i ?_
  by_contra! hlt
  have hsub : P.filter (fun m : Fin n ↦ m ≤ (e j).1) ⊆ Finset.Iio (Fin.castLE hkn j) := by
    intro m hm
    rw [Finset.mem_Iio]
    exact lt_of_le_of_lt (Finset.mem_filter.mp hm).2 hlt
  have himg :
      P.filter (fun m : Fin n ↦ m ≤ (e j).1) =
        (Finset.Iic j).image (fun j' : Fin k ↦ (e j').1) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Iic]
    refine ⟨?_, ?_⟩
    · rintro ⟨hmP, hmle⟩
      refine ⟨e.symm ⟨m, hmP⟩, ?_, by simp⟩
      exact e.symm_apply_le.mpr hmle
    · rintro ⟨j', hj', rfl⟩
      exact ⟨(e j').2, e.monotone hj'⟩
  have hcard_le := Finset.card_le_card hsub
  have hinj : Function.Injective (fun j' : Fin k ↦ (e j').1) :=
    Subtype.val_injective.comp e.injective
  rw [himg, Finset.card_image_of_injective _ hinj, Fin.card_Iic, Fin.card_Iio,
    Fin.val_castLE] at hcard_le
  exact Nat.not_succ_le_self j.val hcard_le

/-- For any node `i : Fin n` and any `k`-element subset `S : Finset (Fin n)` (`k ≤ n`), the sum
$\sum_{t \in S} \tau(t, i)$ equals the sum of the `k` smallest round-trip times
$\sum_{j < k} \lambda_j^{(i)}$ if and only if every `t ∈ S` has $\tau(t, i) \le \tau(u, i)$ for
every `u ∉ S`. -/
theorem StorageNetwork.sum_eq_sum_sortedRTT_iff_of_card_eq {n : ℕ} (G : StorageNetwork n)
    (i : Fin n) {k : ℕ} (hkn : k ≤ n) {S : Finset (Fin n)} (hS : S.card = k) :
    ∑ t ∈ S, G.rtt t i = ∑ j : Fin k, G.sortedRTT i (Fin.castLE hkn j) ↔
      ∀ t ∈ S, ∀ u : Fin n, u ∉ S → G.rtt t i ≤ G.rtt u i := by
  classical
  refine ⟨?_, ?_⟩
  · intro hEq t ht u hu
    by_contra! hlt
    let S' : Finset (Fin n) := insert u (S.erase t)
    have hu_not_erase : u ∉ S.erase t := fun h ↦ hu (Finset.mem_of_mem_erase h)
    have hS'_card : S'.card = k := by
      rw [Finset.card_insert_of_notMem hu_not_erase, Finset.card_erase_of_mem ht,
        Nat.sub_add_cancel (Finset.card_pos.mpr ⟨t, ht⟩), hS]
    have hsum_le := G.sum_sortedRTT_le_sum_of_card_eq i hkn hS'_card
    have hsum_S' : ∑ x ∈ S', G.rtt x i < ∑ x ∈ S, G.rtt x i := by
      rw [Finset.sum_insert hu_not_erase, ← Finset.add_sum_erase S (fun x ↦ G.rtt x i) ht]
      gcongr
    rw [hEq] at hsum_S'
    exact not_lt_of_ge hsum_le hsum_S'
  · intro hle
    let τ : Equiv.Perm (Fin n) := Tuple.sort (fun t ↦ G.rtt t i)
    let P : Finset (Fin n) := S.image τ.symm
    have hP : P.card = k := by
      rw [Finset.card_image_of_injective S τ.symm.injective, hS]
    have hsum_P : ∑ t ∈ S, G.rtt t i = ∑ m ∈ P, G.sortedRTT i m := by
      have hS_eq : S = P.image τ := by
        ext t
        simp [P]
      rw [hS_eq, Finset.sum_image (fun _ _ _ _ h ↦ τ.injective h)]
      exact Finset.sum_congr rfl fun m _ ↦ (G.sortedRTT_def i m).symm
    let e : Fin k ≃o P := P.orderIsoOfFin hP
    have hsum_e : ∑ m ∈ P, G.sortedRTT i m = ∑ j : Fin k, G.sortedRTT i (e j).1 := by
      rw [← Finset.sum_coe_sort P (G.sortedRTT i)]
      exact (Equiv.sum_comp e.toEquiv (fun x : P ↦ G.sortedRTT i x.1)).symm
    rw [hsum_P, hsum_e]
    exact Finset.sum_congr rfl fun j _ ↦ sortedRTT_orderIso_eq G i hkn hS hle j

/-- Proposition 3 (forward direction): any uncoded storage scheme `σ` that is admissible on a
`(k - 1)`-nearest-neighbor graph `D` (with `1 ≤ k ≤ n`) achieves the average latency lower bound
$L_{\mathrm{avg}}(\mathcal{C}) =
\frac{1}{kn} \sum_{i \in \mathcal{N}} \sum_{j < k} \lambda_j^{(i)}$. -/
theorem IsAdmissibleUncoded.averageLatency_eq_lowerBound (F : Type*) [Field F] {n k : ℕ}
    {G : StorageNetwork n} {D : Digraph (Fin n)} {σ : UncodedScheme n k}
    (hadm : IsAdmissibleUncoded σ D) (hD : IsNearestNeighborGraph G k D) (hk : 1 ≤ k)
    (hkn : k ≤ n) :
    G.averageLatency (σ.toLinearStorageCode F (hadm.surjective (Nat.lt_of_lt_of_le hk hkn))) =
      G.averageLatencyLowerBound k hkn := by
  classical
  let hσ := hadm.surjective (Nat.lt_of_lt_of_le hk hkn)
  let C := σ.toLinearStorageCode F hσ
  refine le_antisymm ?_ (G.averageLatencyLowerBound_le_averageLatency C hkn)
  rw [G.averageLatency_def, G.averageLatencyLowerBound_def]
  have hkn_inv_nonneg : 0 ≤ ((k : ℝ) * (n : ℝ))⁻¹ :=
    inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg n))
  refine mul_le_mul_of_nonneg_left ?_ hkn_inv_nonneg
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hinj : Set.InjOn σ (closedInNeighborhood D i) :=
    hadm.injOn_closedInNeighborhood hD.isLoopless i (hD.card_inNeighbors i) hk
  have himg : (closedInNeighborhood D i).image σ = Finset.univ := by
    ext j
    simp only [Finset.mem_image, Finset.mem_univ, iff_true]
    exact (isAdmissibleUncoded_def σ D).mp hadm i j
  have hsum_file :
      ∑ j : Fin k, G.fileLatency C i j =
        ∑ t ∈ closedInNeighborhood D i, G.fileLatency C i (σ t) := by
    rw [← himg, Finset.sum_image hinj]
  have hsum_rtt :
      ∑ t ∈ closedInNeighborhood D i, G.rtt t i =
        ∑ j : Fin k, G.sortedRTT i (Fin.castLE hkn j) :=
    (G.sum_eq_sum_sortedRTT_iff_of_card_eq i hkn (hD.card_closedInNeighborhood hk i)).mpr
      fun t ht u hu ↦ hD.rtt_le_of_mem_closedInNeighborhood i ht hu
  rw [hsum_file, ← hsum_rtt]
  exact Finset.sum_le_sum fun t _ ↦ UncodedScheme.fileLatency_le_rtt F hσ G i t

/-- Proposition 3 (converse): if a surjective uncoded storage scheme `σ : Fin n → Fin k` achieves
the average latency lower bound on storage network `G` (with `1 ≤ k ≤ n`), then `σ` is admissible
on some `(k - 1)`-nearest-neighbor directed graph `D` of `G`. -/
theorem exists_isNearestNeighborGraph_of_optimal_uncoded (F : Type*) [Field F] {n k : ℕ}
    {G : StorageNetwork n} (hk : 1 ≤ k) (hkn : k ≤ n) {σ : UncodedScheme n k}
    (hσ : Function.Surjective σ)
    (havg : G.averageLatency (σ.toLinearStorageCode F hσ) = G.averageLatencyLowerBound k hkn) :
    ∃ D : Digraph (Fin n), IsNearestNeighborGraph G k D ∧ IsAdmissibleUncoded σ D := by
  classical
  let C := σ.toLinearStorageCode F hσ
  have hex : ∀ (i : Fin n) (j : Fin k), ∃ t : Fin n, σ t = j ∧ G.rtt t i = G.fileLatency C i j :=
    UncodedScheme.exists_node_of_fileLatency F hσ G
  let v : Fin n → Fin k → Fin n := fun i j ↦
    if j = σ i then i else (hex i j).choose
  have hσv : ∀ (i : Fin n) (j : Fin k), σ (v i j) = j := by
    intro i j
    dsimp [v]
    split_ifs with h
    · exact h.symm
    · exact (hex i j).choose_spec.1
  have hrtt_v : ∀ (i : Fin n) (j : Fin k), G.rtt (v i j) i = G.fileLatency C i j := by
    intro i j
    dsimp [v]
    split_ifs with h
    · subst h
      rw [G.rtt_self_eq]
      have hle := UncodedScheme.fileLatency_le_rtt F hσ G i i
      rw [G.rtt_self_eq] at hle
      exact le_antisymm (G.fileLatency_nonneg C i (σ i)) hle
    · exact (hex i j).choose_spec.2
  have hvinj : ∀ i : Fin n, Function.Injective (v i) := fun i ↦
    Function.LeftInverse.injective (hσv i)
  let S : Fin n → Finset (Fin n) := fun i ↦ Finset.univ.image (v i)
  have hScard : ∀ i : Fin n, (S i).card = k := fun i ↦ by
    dsimp [S]
    rw [Finset.card_image_of_injective _ (hvinj i), Finset.card_univ, Fintype.card_fin]
  have hi_mem : ∀ i : Fin n, i ∈ S i := fun i ↦ by
    rw [Finset.mem_image]
    refine ⟨σ i, Finset.mem_univ _, ?_⟩
    simp [v]
  have hsum_S : ∀ i : Fin n, ∑ t ∈ S i, G.rtt t i = ∑ j : Fin k, G.fileLatency C i j := fun i ↦ by
    dsimp [S]
    rw [Finset.sum_image fun _ _ _ _ h ↦ hvinj i h]
    exact Finset.sum_congr rfl fun j _ ↦ hrtt_v i j
  have hkn_pos : (0 : ℝ) < (k : ℝ) * (n : ℝ) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le hk hkn)
    exact mul_pos hk_pos hn_pos
  have hsum_all :
      ∑ i : Fin n, ∑ t ∈ S i, G.rtt t i =
        ∑ i : Fin n, ∑ j : Fin k, G.sortedRTT i (Fin.castLE hkn j) := by
    have h1 : G.averageLatency C = G.averageLatencyLowerBound k hkn := havg
    rw [G.averageLatency_def, G.averageLatencyLowerBound_def] at h1
    have h2 := mul_left_cancel₀ (inv_ne_zero hkn_pos.ne') h1
    rw [← h2]
    exact Finset.sum_congr rfl fun i _ ↦ hsum_S i
  have hsum_eq :
      ∀ i : Fin n, ∑ t ∈ S i, G.rtt t i = ∑ j : Fin k, G.sortedRTT i (Fin.castLE hkn j) := by
    have hle :
        ∀ i ∈ (Finset.univ : Finset (Fin n)),
          ∑ j : Fin k, G.sortedRTT i (Fin.castLE hkn j) ≤ ∑ t ∈ S i, G.rtt t i :=
      fun i _ ↦ G.sum_sortedRTT_le_sum_of_card_eq i hkn (hScard i)
    intro i
    exact ((Finset.sum_eq_sum_iff_of_le hle).mp hsum_all.symm i (Finset.mem_univ i)).symm
  let D : Digraph (Fin n) := ⟨fun t i ↦ t ∈ (S i).erase i⟩
  have hD_loopless : D.IsLoopless := by
    rw [Digraph.isLoopless_iff]
    intro i hi
    exact (Finset.notMem_erase i (S i)) hi
  have hin : ∀ i : Fin n, inNeighbors D i = (S i).erase i := fun i ↦ by
    ext t
    simp [D]
  have hclosed : ∀ i : Fin n, closedInNeighborhood D i = S i := fun i ↦ by
    rw [closedInNeighborhood_def, hin i, Finset.insert_erase (hi_mem i)]
  refine ⟨D, ⟨hD_loopless, fun i ↦ ⟨?_, ?_⟩⟩, ?_⟩
  · rw [hin i, Finset.card_erase_of_mem (hi_mem i), hScard i]
  · intro t ht u hu
    rw [hin i] at ht
    rw [hclosed i] at hu
    have ht_S : t ∈ S i := (Finset.mem_erase.mp ht).2
    exact (G.sum_eq_sum_sortedRTT_iff_of_card_eq i hkn (hScard i)).mp (hsum_eq i) t ht_S u hu
  · rw [isAdmissibleUncoded_def]
    intro i j
    rw [hclosed i]
    exact ⟨v i j, Finset.mem_image_of_mem (v i) (Finset.mem_univ j), hσv i j⟩

/-! ### Theorem 1 + Proposition 3 and Corollary 1 (`k = 2`) -/

/-- A storage network `G` (with `1 ≤ k ≤ n`) admits a surjective uncoded storage scheme `σ` that
simultaneously meets the per-node worst-case latency lower bound
$L_{\max}^{(i)}(\mathcal{C}) = \lambda_{k-1}^{(i)}$ at every node and the average latency lower
bound $L_{\mathrm{avg}}(\mathcal{C}) = \frac{1}{kn} \sum_i \sum_{j < k} \lambda_j^{(i)}$ if and
only if there exists a `(k - 1)`-nearest-neighbor graph `D` of `G` whose extended graph
`extendedGraph D` has chromatic number `k`. -/
theorem exists_optimal_uncoded_iff_exists_nearestNeighborGraph_chromaticNumber_eq
    (F : Type*) [Field F] {n : ℕ} (G : StorageNetwork n) (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    (∃ (σ : UncodedScheme n k) (hσ : Function.Surjective σ),
      (∀ i : Fin n,
        G.worstCaseLatency (σ.toLinearStorageCode F hσ) i =
          G.sortedRTT i ⟨k - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hk Nat.one_pos) hkn⟩) ∧
        G.averageLatency (σ.toLinearStorageCode F hσ) = G.averageLatencyLowerBound k hkn) ↔
      ∃ D : Digraph (Fin n),
        IsNearestNeighborGraph G k D ∧ (extendedGraph D).chromaticNumber = k := by
  have hn : 0 < n := Nat.lt_of_lt_of_le hk hkn
  refine ⟨?_, ?_⟩
  · rintro ⟨σ, hσ, _, havg⟩
    obtain ⟨D, hD, hadm⟩ := exists_isNearestNeighborGraph_of_optimal_uncoded F hk hkn hσ havg
    refine ⟨D, hD, ?_⟩
    exact (exists_isAdmissibleUncoded_iff_chromaticNumber_eq hD.isLoopless hD.card_inNeighbors
      hk hn).mp ⟨σ, hadm⟩
  · rintro ⟨D, hD, hchrom⟩
    obtain ⟨σ, hadm⟩ :=
      (exists_isAdmissibleUncoded_iff_chromaticNumber_eq hD.isLoopless hD.card_inNeighbors
        hk hn).mpr hchrom
    let hσ : Function.Surjective σ := hadm.surjective hn
    have hadm_lin : IsAdmissible (UncodedScheme.toLinearStorageCode F σ hσ) D :=
      (UncodedScheme.isAdmissible_toLinearStorageCode_iff F σ hσ D).mpr hadm
    refine ⟨σ, hσ, ?_, hadm.averageLatency_eq_lowerBound F hD hk hkn⟩
    intro i
    exact hadm_lin.worstCaseLatency_eq_sortedRTT hD hk hkn i

/-- Corollary 1 (`corr:k_2`): for any storage network `G` on `n ≥ 2` nodes and `k = 2` files, there
always exists a surjective uncoded storage scheme that simultaneously achieves the per-node
worst-case latency lower bound $\lambda_1^{(i)}$ at every node and the average latency lower bound.
-/
theorem exists_optimal_uncoded_of_two (F : Type*) [Field F] {n : ℕ} (G : StorageNetwork n)
    (hn : 2 ≤ n) :
    ∃ (σ : UncodedScheme n 2) (hσ : Function.Surjective σ),
      (∀ i : Fin n,
        G.worstCaseLatency (σ.toLinearStorageCode F hσ) i =
          G.sortedRTT i ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hn⟩) ∧
        G.averageLatency (σ.toLinearStorageCode F hσ) = G.averageLatencyLowerBound 2 hn := by
  rw [exists_optimal_uncoded_iff_exists_nearestNeighborGraph_chromaticNumber_eq F G 2
    (by omega) hn]
  obtain ⟨D, hD_loopless, hD1, hchrom⟩ :=
    exists_two_colorable_one_nearestNeighbor hn G.rtt G.rtt_symm
  refine ⟨D, ⟨hD_loopless, fun i ↦ ⟨(hD1 i).1, ?_⟩⟩, hchrom⟩
  intro t ht u hu
  have hu_ne : u ≠ i := fun h ↦ hu (h ▸ self_mem_closedInNeighborhood D i)
  exact (hD1 i).2 t ((mem_inNeighbors D i t).mp ht) u hu_ne

/-! ### Section IV & Appendix E: Admissible Binary Storage Codes for $\chi(\mathcal{H}) = k + 1$ -/

/-- Local `Fact (Nat.Prime 2)` instance scoped to `Papers.arxiv_2405_06641` so `ZMod 2` is
recognized as a field for the binary XOR storage code construction. -/
scoped instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The $(k \times n)$ binary generator matrix over $\mathbb{F}_2$ (`ZMod 2`) with
sub-packetization $\alpha = 1$ associated to a $(k + 1)$-coloring
`C : (extendedGraph D).Coloring (Option (Fin k))` of the extended graph of `D`:
- if `C i = some c`, column `i` is the standard basis vector of file `c`;
- if `C i = none`, column `i` is the indicator vector of the missing-file index set
  `codedFileIndices D C i`. -/
noncomputable def binaryCodeGenMatrix {n k : ℕ} [NeZero k] (D : Digraph (Fin n))
    (C : (extendedGraph D).Coloring (Option (Fin k))) :
    Matrix (Fin k × Fin 1) (Fin n × Fin 1) (ZMod 2) :=
  Matrix.of fun (j, _) (i, _) ↦
    match C i with
    | some c => if j = c then 1 else 0
    | none => if j ∈ codedFileIndices D C i then 1 else 0

/-- Definitional expansion of `binaryCodeGenMatrix`. -/
theorem binaryCodeGenMatrix_def {n k : ℕ} [NeZero k] (D : Digraph (Fin n))
    (C : (extendedGraph D).Coloring (Option (Fin k))) :
    binaryCodeGenMatrix D C =
      Matrix.of fun (j, _) (i, _) ↦
        match C i with
        | some c => if j = c then 1 else 0
        | none => if j ∈ codedFileIndices D C i then 1 else 0 := by
  rfl

/-- Entrywise evaluation of `binaryCodeGenMatrix`. -/
@[simp, grind =]
theorem binaryCodeGenMatrix_apply {n k : ℕ} [NeZero k] (D : Digraph (Fin n))
    (C : (extendedGraph D).Coloring (Option (Fin k))) (j : Fin k) (a : Fin 1)
    (i : Fin n) (b : Fin 1) :
    binaryCodeGenMatrix D C (j, a) (i, b) =
      match C i with
      | some c => if j = c then 1 else 0
      | none => if j ∈ codedFileIndices D C i then 1 else 0 := by
  rfl

/-- Local recovery lemma for `binaryCodeGenMatrix`: if `D` is loopless and every node has `k - 1`
incoming neighbors, then for every node `r : Fin n` and file `j : Fin k` there is a recovery vector
supported on `closedInNeighborhood D r` that extracts file `j` over `ZMod 2`. -/
theorem exists_recovery_vec_binaryCodeGenMatrix {n k : ℕ} [NeZero k]
    {D : Digraph (Fin n)} (C : (extendedGraph D).Coloring (Option (Fin k))) (hD : D.IsLoopless)
    (hcard : ∀ w, (inNeighbors D w).card = k - 1) (r : Fin n) (j : Fin k) (a : Fin 1) :
    ∃ rv : Fin n × Fin 1 → ZMod 2,
      (∀ t b, t ∉ closedInNeighborhood D r → rv (t, b) = 0) ∧
        ∀ j' a', ∑ x : Fin n × Fin 1, binaryCodeGenMatrix D C (j', a') x * rv x =
          if (j', a') = (j, a) then 1 else 0 := by
  classical
  have ha : a = 0 := Subsingleton.elim a 0
  subst ha
  rcases exists_uncoded_or_unique_coded_in_closedInNeighborhood C hD hcard r j with
    ⟨u, hu_mem, hCu⟩ | ⟨t, ht_mem, ht_none, htr, hmissing_eq, hother⟩
  · refine ⟨fun x ↦ if x.1 = u then 1 else 0, ?_, ?_⟩
    · intro v b hv
      have hne : v ≠ u := fun h ↦ hv (h ▸ hu_mem)
      simp [hne]
    · intro j' a'
      have ha' : a' = 0 := Subsingleton.elim a' 0
      subst ha'
      rw [Fintype.sum_prod_type]
      simp [hCu]
  · let F_other : Finset (Fin k) := (codedFileIndices D C t).erase j
    let w : Fin k → Fin n := fun f ↦
      if hf : f ∈ F_other then (hother f hf).choose else t
    have hw_mem : ∀ f ∈ F_other, w f ∈ (closedInNeighborhood D r).erase t := by
      intro f hf
      simp only [w, hf, ↓reduceDIte]
      exact (hother f hf).choose_spec.1
    have hw_color : ∀ f ∈ F_other, C (w f) = some f := by
      intro f hf
      simp only [w, hf, ↓reduceDIte]
      exact (hother f hf).choose_spec.2
    have hwinj : Set.InjOn w F_other := by
      intro f₁ hf₁ f₂ hf₂ hEq
      have h1 : C (w f₁) = C (w f₂) := congrArg C hEq
      rw [hw_color f₁ hf₁, hw_color f₂ hf₂] at h1
      exact Option.some.inj h1
    let U : Finset (Fin n) := F_other.image w
    have ht_notMem_U : t ∉ U := by
      rw [Finset.mem_image]
      rintro ⟨f, hf, hwf⟩
      exact (Finset.mem_erase.mp (hw_mem f hf)).1 hwf
    have hU_sub : insert t U ⊆ closedInNeighborhood D r := by
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hvU
      · exact ht_mem
      · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hvU
        exact (Finset.mem_erase.mp (hw_mem f hf)).2
    refine ⟨fun x ↦ if x.1 ∈ insert t U then 1 else 0, ?_, ?_⟩
    · intro v b hv
      have hv_notMem : v ∉ insert t U := fun h ↦ hv (hU_sub h)
      simp [hv_notMem]
    · intro j' a'
      have ha' : a' = 0 := Subsingleton.elim a' 0
      subst ha'
      rw [Fintype.sum_prod_type]
      have hsum_reduce :
          (∑ x : Fin n, ∑ y : Fin 1,
            binaryCodeGenMatrix D C (j', 0) (x, y) * (if x ∈ insert t U then 1 else 0)) =
            ∑ x ∈ insert t U, binaryCodeGenMatrix D C (j', 0) (x, 0) := by
        simp only [Fintype.sum_unique, Fin.default_eq_zero, mul_ite, mul_one, mul_zero]
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [hsum_reduce, Finset.sum_insert ht_notMem_U, Finset.sum_image hwinj]
      have ht_term :
          binaryCodeGenMatrix D C (j', 0) (t, 0) =
            if j' ∈ codedFileIndices D C t then 1 else 0 := by
        simp [ht_none]
      have hU_term :
          ∑ f ∈ F_other, binaryCodeGenMatrix D C (j', 0) (w f, 0) =
            if j' ∈ F_other then 1 else 0 := by
        have hcongr :
            ∑ f ∈ F_other, binaryCodeGenMatrix D C (j', 0) (w f, 0) =
              ∑ f ∈ F_other, (if j' = f then (1 : ZMod 2) else 0) := by
          refine Finset.sum_congr rfl fun f hf ↦ ?_
          simp [hw_color f hf]
        rw [hcongr, Finset.sum_ite_eq]
      rw [ht_term, hU_term]
      have hj_coded : j ∈ codedFileIndices D C t := by
        rw [← hmissing_eq]
        exact missingFile_mem_codedFileIndices D C htr
      by_cases hj' : j' = j
      · subst hj'
        have hnot : j' ∉ F_other := Finset.notMem_erase j' _
        simp [hj_coded, hnot]
      · by_cases hmem : j' ∈ codedFileIndices D C t
        · have hmem_other : j' ∈ F_other := Finset.mem_erase.mpr ⟨hj', hmem⟩
          simp only [hmem, hmem_other, ↓reduceIte, Prod.mk.injEq, hj', and_true]
          decide
        · have hnot_other : j' ∉ F_other := fun h ↦ hmem (Finset.mem_of_mem_erase h)
          simp [hmem, hnot_other, hj']

/-- On a nonempty loopless `(k - 1)`-in-regular directed graph `D`, the encoding linear map
`W ↦ Wᵀ · binaryCodeGenMatrix D C` is injective. -/
theorem binaryCodeGenMatrix_vecMul_injective {n k : ℕ} [NeZero k] {D : Digraph (Fin n)}
    (C : (extendedGraph D).Coloring (Option (Fin k))) (hD : D.IsLoopless)
    (hcard : ∀ w, (inNeighbors D w).card = k - 1) (hn : 0 < n) :
    Function.Injective (binaryCodeGenMatrix D C).vecMul := by
  intro W₁ W₂ hW
  change (binaryCodeGenMatrix D C).vecMul W₁ = (binaryCodeGenMatrix D C).vecMul W₂ at hW
  ext ⟨j, a⟩
  obtain ⟨rv, _, hrv⟩ := exists_recovery_vec_binaryCodeGenMatrix C hD hcard ⟨0, hn⟩ j a
  have hextract :
      ∀ W : Fin k × Fin 1 → ZMod 2,
        ∑ x : Fin n × Fin 1, (binaryCodeGenMatrix D C).vecMul W x * rv x = W (j, a) := by
    intro W
    calc
      ∑ x : Fin n × Fin 1, (binaryCodeGenMatrix D C).vecMul W x * rv x =
          ∑ x : Fin n × Fin 1,
            (∑ p : Fin k × Fin 1, W p * binaryCodeGenMatrix D C p x) * rv x :=
        rfl
      _ = ∑ p : Fin k × Fin 1,
            W p * ∑ x : Fin n × Fin 1, binaryCodeGenMatrix D C p x * rv x := by
        simp_rw [Finset.sum_mul, mul_assoc]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [← Finset.mul_sum]
      _ = ∑ p : Fin k × Fin 1, W p * (if p = (j, a) then 1 else 0) := by
        refine Finset.sum_congr rfl fun ⟨j', a'⟩ _ ↦ ?_
        rw [hrv j' a']
      _ = W (j, a) := by
        simp
  rw [← hextract W₁, ← hextract W₂, hW]

/-- The binary ($\mathbb{F}_2$) index-coding linear storage code with sub-packetization $\alpha = 1$
associated to a $(k + 1)$-coloring `C : (extendedGraph D).Coloring (Option (Fin k))` of the
extended graph of a nonempty loopless `(k - 1)`-in-regular directed graph `D`. -/
noncomputable def binaryStorageCode {n k : ℕ} [NeZero k] (D : Digraph (Fin n))
    (C : (extendedGraph D).Coloring (Option (Fin k))) (hD : D.IsLoopless)
    (hcard : ∀ w, (inNeighbors D w).card = k - 1) (hn : 0 < n) :
    LinearStorageCode n k 1 (ZMod 2) where
  genMatrix := binaryCodeGenMatrix D C
  vecMul_injective := binaryCodeGenMatrix_vecMul_injective C hD hcard hn

/-- The generator matrix of `binaryStorageCode` is `binaryCodeGenMatrix`. -/
@[simp, grind =]
theorem binaryStorageCode_genMatrix {n k : ℕ} [NeZero k] (D : Digraph (Fin n))
    (C : (extendedGraph D).Coloring (Option (Fin k))) (hD : D.IsLoopless)
    (hcard : ∀ w, (inNeighbors D w).card = k - 1) (hn : 0 < n) :
    (binaryStorageCode D C hD hcard hn).genMatrix = binaryCodeGenMatrix D C := by
  rfl

/-- Section IV-A (`sec:binary code`): at an uncoded node `u` (`C u = some j`), `binaryStorageCode`
stores the uncoded file $W_j$. -/
theorem binaryStorageCode_encode_uncoded_node {n k : ℕ} [NeZero k] (D : Digraph (Fin n))
    (C : (extendedGraph D).Coloring (Option (Fin k))) (hD : D.IsLoopless)
    (hcard : ∀ w, (inNeighbors D w).card = k - 1) (hn : 0 < n)
    (W : Fin k × Fin 1 → ZMod 2) {u : Fin n} {j : Fin k} (hCu : C u = some j) :
    (binaryStorageCode D C hD hcard hn).encode W (u, 0) = W (j, 0) := by
  rw [LinearStorageCode.encode_apply, binaryStorageCode_genMatrix, Matrix.vecMul, dotProduct,
    Fintype.sum_prod_type]
  simp [hCu]

/-- Equation `eq_index_coding`: at a coded node `t` (`C t = none`), `binaryStorageCode` stores the
bitwise XOR sum $X_t = \sum_{f \in S} W_f$ where $S = \{\mu(r) : r \in \{t\} \cup \mathcal{R}(t)\}$.
-/
theorem binaryStorageCode_encode_coded_node {n k : ℕ} [NeZero k] (D : Digraph (Fin n))
    (C : (extendedGraph D).Coloring (Option (Fin k))) (hD : D.IsLoopless)
    (hcard : ∀ w, (inNeighbors D w).card = k - 1) (hn : 0 < n)
    (W : Fin k × Fin 1 → ZMod 2) {t : Fin n} (hCt : C t = none) :
    (binaryStorageCode D C hD hcard hn).encode W (t, 0) =
      ∑ f ∈ codedFileIndices D C t, W (f, 0) := by
  rw [LinearStorageCode.encode_apply, binaryStorageCode_genMatrix, Matrix.vecMul, dotProduct,
    Fintype.sum_prod_type]
  simp only [Fintype.sum_unique, Fin.default_eq_zero, binaryCodeGenMatrix_apply, hCt,
    mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- Appendix E (`app:binary code`, repaired decoding identity): for a coded transmit node `t`
(`C t = none`) and any node `r ∈ {t} ∪ R(t)`, subtracting (XORing) the remaining files
`f ∈ S \ {μ(r)}` from `X_t` recovers the missing file `W_{μ(r)}`. -/
theorem binaryStorageCode_decode_missingFile {n k : ℕ} [NeZero k] (D : Digraph (Fin n))
    (C : (extendedGraph D).Coloring (Option (Fin k))) (hD : D.IsLoopless)
    (hcard : ∀ w, (inNeighbors D w).card = k - 1) (hn : 0 < n)
    (W : Fin k × Fin 1 → ZMod 2) {t r : Fin n} (hCt : C t = none)
    (htr : r ∈ insert t (receiveNodes D t)) :
    W (missingFile D C t r, 0) =
      (binaryStorageCode D C hD hcard hn).encode W (t, 0) -
        ∑ f ∈ (codedFileIndices D C t).erase (missingFile D C t r), W (f, 0) := by
  rw [binaryStorageCode_encode_coded_node D C hD hcard hn W hCt]
  have hmem : missingFile D C t r ∈ codedFileIndices D C t :=
    missingFile_mem_codedFileIndices D C htr
  rw [← Finset.add_sum_erase _ _ hmem, add_sub_cancel_right]

/-- The binary index-coding storage code constructed from any $(k + 1)$-coloring of
`extendedGraph D` is admissible on `D`. -/
theorem binaryStorageCode_isAdmissible {n k : ℕ} [NeZero k] (D : Digraph (Fin n))
    (C : (extendedGraph D).Coloring (Option (Fin k))) (hD : D.IsLoopless)
    (hcard : ∀ w, (inNeighbors D w).card = k - 1) (hn : 0 < n) :
    IsAdmissible (binaryStorageCode D C hD hcard hn) D := by
  intro r j
  rw [LinearStorageCode.canDecodeFile_def]
  exact exists_recovery_vec_binaryCodeGenMatrix C hD hcard r j

/-- On any `(k - 1)`-nearest-neighbor graph `D` of a storage network `G` (with `1 ≤ k ≤ n`), the
binary index-coding storage code constructed from a $(k + 1)$-coloring of `extendedGraph D`
achieves the per-node worst-case latency lower bound
$L_{\max}^{(i)}(\mathcal{C}) = \lambda_{k-1}^{(i)}$ at every node `i : Fin n`. -/
theorem binaryStorageCode_worstCaseLatency_eq {n k : ℕ} [NeZero k] {G : StorageNetwork n}
    {D : Digraph (Fin n)} (hD : IsNearestNeighborGraph G k D)
    (C : (extendedGraph D).Coloring (Option (Fin k))) (hk : 1 ≤ k) (hkn : k ≤ n) (i : Fin n) :
    G.worstCaseLatency
        (binaryStorageCode D C hD.isLoopless hD.card_inNeighbors (Nat.lt_of_lt_of_le hk hkn)) i =
      G.sortedRTT i ⟨k - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hk Nat.one_pos) hkn⟩ :=
  (binaryStorageCode_isAdmissible D C hD.isLoopless hD.card_inNeighbors
    (Nat.lt_of_lt_of_le hk hkn)).worstCaseLatency_eq_sortedRTT hD hk hkn i

/-- Section IV (`sec:coded storage`): whenever a `(k - 1)`-nearest-neighbor graph `D` has extended
graph chromatic number $\chi(\mathcal{H}) = k + 1$ (with `1 ≤ k ≤ n`), there exists a binary
($\mathbb{F}_2$, $\alpha = 1$) linear storage code admissible on `D` that achieves the per-node
worst-case latency lower bound $\lambda_{k-1}^{(i)}$ at every node `i`. -/
theorem exists_binaryStorageCode_of_chromaticNumber_eq_succ {n k : ℕ} {G : StorageNetwork n}
    {D : Digraph (Fin n)} (hD : IsNearestNeighborGraph G k D) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hchrom : (extendedGraph D).chromaticNumber = k + 1) :
    ∃ C : LinearStorageCode n k 1 (ZMod 2),
      IsAdmissible C D ∧
        ∀ i : Fin n,
          G.worstCaseLatency C i =
            G.sortedRTT i ⟨k - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hk Nat.one_pos) hkn⟩ := by
  have : NeZero k := ⟨Nat.ne_of_gt hk⟩
  have hcol : (extendedGraph D).Colorable (k + 1) := by
    rw [← SimpleGraph.chromaticNumber_le_iff_colorable]
    exact_mod_cast hchrom.le
  obtain ⟨colFin⟩ := hcol
  let e : Fin (k + 1) ≃ Option (Fin k) := finSuccEquivLast
  let colOpt : (extendedGraph D).Coloring (Option (Fin k)) :=
    SimpleGraph.Coloring.mk (fun v ↦ e (colFin v)) fun {u v} hadj ↦
      e.injective.ne (colFin.valid hadj)
  have hn : 0 < n := Nat.lt_of_lt_of_le hk hkn
  refine ⟨binaryStorageCode D colOpt hD.isLoopless hD.card_inNeighbors hn,
    binaryStorageCode_isAdmissible D colOpt hD.isLoopless hD.card_inNeighbors hn, ?_⟩
  intro i
  exact binaryStorageCode_worstCaseLatency_eq hD colOpt hk hkn i

end Papers.arxiv_2405_06641
