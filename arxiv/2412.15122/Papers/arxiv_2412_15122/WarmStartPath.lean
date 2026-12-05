module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gangli Liu, "Solving the all pairs shortest
   path problem after minor update of a large dense graph", arXiv:2412.15122,
   https://arxiv.org/abs/2412.15122. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_15122.RemoveAndModify
public import Mathlib.Data.ENat.Basic

import Mathlib.Data.List.FinRange
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Warm-Start Shortest Path Calculation (Section 4) and Concrete Witnesses

This module formalizes Section 4 (`main.tex:577-625`) of Gangli Liu,
*"Solving the all pairs shortest path problem after minor update of a large dense graph"*
(`arXiv:2412.15122`), together with concrete non-degenerate intended-domain witnesses covering
every theorem, corollary, definition, and algorithm of the paper:

* **Candidate node list** (`candidateNodeList`, `main.tex:596-606`): retains `i`, `j`, and every
  `t ∉ {i, j}` with `¬ (M i j < M i t + M t j)`.
* **Induced small-graph distance preservation** (`spd_smallMatrix_eq`): every shortest walk from
  `i` to `j` in `G` stays inside `candidateNodeList`, so the shortest distance from index `0` to
  index `K - 1` in `small_matrix` equals `SPD(i, j | G)`.
* **Algorithm 7** (`\label{alg:sp_apsp}`, `main.tex:584-625`): `warmCalShortestPath`,
  `warmCalShortestPathFin`, correctness (`warmCalShortestPath_correct`,
  `warmCalShortestPath_of_some`, `warmCalShortestPath_eq_none_of_unreachable`), and
  `O(n + K^2)` work bound (`warmCalShortestPathWork_linear_of_bounded`).
* **Concrete non-degenerate witnesses**:
  - 4-vertex undirected weighted dense graph reproducing Figures 1–3 (`main.tex:381-415`)
    including empty `need_update_list` upon removing `C` (`Cost = 0`) and full non-empty
    `need_update_list` upon removing `B` (`Cost = 1`, `A ↦ {C, D}`, `C ↦ {A}`, `D ↦ {A}`),
    plus edge update and warm-start path reconstruction.
  - 4-vertex directed asymmetric weighted graph jointly witnessing Theorems 1–4 and
    Corollaries 1–3 with `SPD(0, 3) ≠ SPD(3, 0)`.
  - Parameterized `N ≥ 3` best-case (`Φ = 0`, `Cost = 0`) and worst-case (`Φ = N - 1`,
    `Cost = 1`) graph families.
-/

public section

open Cslib.Algorithms.ShortestPaths MinTropical

namespace Papers.arxiv_2412_15122

section Algorithm7WarmStartPath

variable {R : Type*} [LinearOrderedAddCommMonoidWithTop R]
variable {V : Type*} [DecidableEq V]

/-- The `candidate_node_list` constructed in Algorithm 7 (`main.tex:596-606`) for distinct
endpoints `i ≠ j`: starts with `i`, appends all `t ∈ verts` with `t ≠ i`, `t ≠ j`, and
`¬ (M i j < M i t + M t j)`, and ends with `j`. -/
def candidateNodeList (M : Matrix V V (MinTropical R)) (verts : List V) (i j : V) : List V :=
  i :: ((verts.filter fun t ↦ t ≠ i ∧ t ≠ j ∧ ¬ (M i j < M i t * M t j)) ++ [j])

theorem candidateNodeList_length_ge_two (M : Matrix V V (MinTropical R)) (verts : List V)
    (i j : V) :
    2 ≤ (candidateNodeList M verts i j).length := by
  simp [candidateNodeList]

theorem candidateNodeList_length_pos (M : Matrix V V (MinTropical R)) (verts : List V)
    (i j : V) :
    0 < (candidateNodeList M verts i j).length :=
  Nat.lt_of_lt_of_le (by omega) (candidateNodeList_length_ge_two M verts i j)

theorem candidateNodeList_getElem_zero (M : Matrix V V (MinTropical R)) (verts : List V)
    (i j : V) :
    (candidateNodeList M verts i j)[0]'(candidateNodeList_length_pos M verts i j) = i := by
  simp [candidateNodeList]

theorem candidateNodeList_getElem_last (M : Matrix V V (MinTropical R)) (verts : List V)
    (i j : V) :
    (candidateNodeList M verts i j)[(candidateNodeList M verts i j).length - 1]'(
      Nat.sub_lt (candidateNodeList_length_pos M verts i j) Nat.one_pos) = j := by
  simp [candidateNodeList]

theorem candidateNodeList_nodup (M : Matrix V V (MinTropical R)) {verts : List V}
    (hnd : verts.Nodup) {i j : V} (hij : i ≠ j) :
    (candidateNodeList M verts i j).Nodup := by
  unfold candidateNodeList
  set mid := verts.filter fun t ↦ t ≠ i ∧ t ≠ j ∧ ¬ (M i j < M i t * M t j)
  have hmid_nd : mid.Nodup := hnd.filter _
  have hi_not_mid : i ∉ mid := by
    intro h
    exact (of_decide_eq_true (List.mem_filter.mp h).2).1 rfl
  have hj_not_mid : j ∉ mid := by
    intro h
    exact (of_decide_eq_true (List.mem_filter.mp h).2).2.1 rfl
  rw [List.nodup_cons]
  refine ⟨?_, ?_⟩
  · simp [hi_not_mid, hij]
  · rw [List.nodup_append]
    refine ⟨hmid_nd, List.nodup_singleton j, fun x hx y hy ↦ ?_⟩
    rw [List.mem_singleton.mp hy]
    exact fun hxj ↦ hj_not_mid (hxj ▸ hx)

theorem mem_candidateNodeList_iff (M : Matrix V V (MinTropical R)) {verts : List V}
    (hverts : ∀ v : V, v ∈ verts) {i j t : V} :
    t ∈ candidateNodeList M verts i j ↔
      t = i ∨ t = j ∨ ¬ (M i j < M i t * M t j) := by
  simp only [candidateNodeList, List.mem_cons, List.mem_append, List.mem_filter,
    List.not_mem_nil, or_false, hverts t, true_and, decide_eq_true_eq]
  constructor
  · rintro (rfl | ⟨_, _, hnot⟩ | rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr hnot)
    · exact Or.inr (Or.inl rfl)
  · rintro (rfl | rfl | hnot)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
    · by_cases hti : t = i
      · exact Or.inl hti
      · by_cases htj : t = j
        · exact Or.inr (Or.inr htj)
        · exact Or.inr (Or.inl ⟨hti, htj, hnot⟩)

/-- Every vertex on any shortest walk from `i` to `j` lies in `candidateNodeList M verts i j`. -/
theorem mem_candidateNodeList_of_shortest_walk {W M : Matrix V V (MinTropical R)}
    {verts : List V} (hverts : ∀ v : V, v ∈ verts)
    (hM : IsShortestDistances W M) {i j : V} {l : List V}
    (hlast : l.getLastD i = j) (hopt : walkWeight W i l = M i j) :
    ∀ v ∈ l, v ∈ candidateNodeList M verts i j := by
  intro v hv
  rw [mem_candidateNodeList_iff M hverts]
  right
  right
  obtain ⟨s, u, rfl⟩ := List.append_of_mem hv
  have hs_last : (s ++ [v]).getLastD i = v := by simp
  have hu_last : u.getLastD v = j := by
    rw [List.append_cons, List.getLastD_append, hs_last] at hlast
    exact hlast
  have h1 : M i v ≤ walkWeight W i (s ++ [v]) := by
    have h := le_walkWeight_of_isShortestDistances hM i (s ++ [v])
    rwa [hs_last] at h
  have h2 : M v j ≤ walkWeight W v u := by
    have h := le_walkWeight_of_isShortestDistances hM v u
    rwa [hu_last] at h
  have hle : M i v * M v j ≤ M i j := by
    rw [← hopt]
    calc
      M i v * M v j ≤ walkWeight W i (s ++ [v]) * walkWeight W v u := mul_le_mul' h1 h2
      _ = walkWeight W i ((s ++ [v]) ++ u) := by rw [walkWeight_append W i (s ++ [v]) u, hs_last]
      _ = walkWeight W i (s ++ v :: u) := by rw [List.append_assoc, List.singleton_append]
  exact not_lt_of_ge hle

/-- **Small-graph distance preservation**: for `i ≠ j`, the shortest path distance from index `0`
(representing `i`) to index `K - 1` (representing `j`) in `small_matrix`
(`inducedSubmatrix W (candidateNodeList M verts i j)`) equals `M i j = SPD(i, j | G)`. -/
theorem spd_smallMatrix_eq [Finite V] {W M : Matrix V V (MinTropical R)}
    {verts : List V} (hverts : ∀ v : V, v ∈ verts) (hnd : verts.Nodup)
    (hW : NoNegCycle W) (hM : IsShortestDistances W M) {i j : V} (hij : i ≠ j)
    {Dsmall : Matrix (Fin (candidateNodeList M verts i j).length)
      (Fin (candidateNodeList M verts i j).length) (MinTropical R)}
    (hDsmall : IsShortestDistances (inducedSubmatrix W (candidateNodeList M verts i j)) Dsmall) :
    Dsmall ⟨0, candidateNodeList_length_pos M verts i j⟩
      ⟨(candidateNodeList M verts i j).length - 1,
        Nat.sub_lt (candidateNodeList_length_pos M verts i j) Nat.one_pos⟩ = M i j := by
  let L := candidateNodeList M verts i j
  let startIdx : Fin L.length := ⟨0, candidateNodeList_length_pos M verts i j⟩
  let endIdx : Fin L.length :=
    ⟨L.length - 1, Nat.sub_lt (candidateNodeList_length_pos M verts i j) Nat.one_pos⟩
  have hstart : L[startIdx] = i := candidateNodeList_getElem_zero M verts i j
  have hend : L[endIdx] = j := candidateNodeList_getElem_last M verts i j
  have hLnd : L.Nodup := candidateNodeList_nodup M hnd hij
  have hinj : Function.Injective (fun a : Fin L.length ↦ L[a]) := by
    intro a b hab
    exact Fin.ext ((List.Nodup.getElem_inj_iff hLnd).mp hab)
  have hsub_eq : inducedSubmatrix W L = W.submatrix (fun a : Fin L.length ↦ L[a])
      (fun b : Fin L.length ↦ L[b]) := by
    ext a b
    simp
  have hDsub : IsShortestDistances
      (W.submatrix (fun a : Fin L.length ↦ L[a]) (fun b : Fin L.length ↦ L[b])) Dsmall := by
    rwa [← hsub_eq]
  apply le_antisymm
  · rcases exists_nodup_walk_eq_of_isShortestDistances hW hM i j with h0 | ⟨l, _, hlast, hw⟩
    · rw [h0]
      exact le_zero _
    · have hmem : ∀ v ∈ l, ∃ a : Fin L.length, L[a] = v := by
        intro v hv
        have hvL : v ∈ L := mem_candidateNodeList_of_shortest_walk hverts hM hlast hw v hv
        obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hvL
        exact ⟨⟨k, hk⟩, hget⟩
      obtain ⟨l', hmap, hw'⟩ :=
        exists_walk_lift (W := W) (e := fun a : Fin L.length ↦ L[a]) startIdx l hmem
      have hlast' : l'.getLastD startIdx = endIdx := by
        apply hinj
        calc
          L[l'.getLastD startIdx]
              = (l'.map fun a : Fin L.length ↦ L[a]).getLastD L[startIdx] :=
                (List.getLastD_map (f := fun a : Fin L.length ↦ L[a])).symm
          _ = j := by rw [hmap, hstart, hlast]
          _ = L[endIdx] := hend.symm
      have hle := le_walkWeight_of_isShortestDistances hDsub startIdx l'
      rw [hlast', hw', hstart, hw] at hle
      exact hle
  · have hge := le_submatrix_of_isShortestDistances (fun a : Fin L.length ↦ L[a]) hM hDsub
      startIdx endIdx
    simpa only [hstart, hend] using hge

/-- **Algorithm 7** (`\label{alg:sp_apsp}`, `main.tex:584-625`):
Warm-start calculation of the shortest path from `i` to `j` given the precomputed APSP matrix `M`
and adjacency weight matrix `W`:
- If `i = j`, immediately returns `some [i]` (lines 591–593).
- Otherwise builds `candidate_node_list`, extracts `small_matrix`, runs Dijkstra from index `0`
  to `K - 1`, and translates the index path back to original vertex labels (lines 595–621). -/
def warmCalShortestPath (W M : Matrix V V (MinTropical R)) (verts : List V) (i j : V) :
    Option (List V) :=
  if i = j then
    some [i]
  else
    let L := candidateNodeList M verts i j
    let small := inducedSubmatrix W L
    let startIdx : Fin L.length := ⟨0, candidateNodeList_length_pos M verts i j⟩
    let endIdx : Fin L.length :=
      ⟨L.length - 1, Nat.sub_lt (candidateNodeList_length_pos M verts i j) Nat.one_pos⟩
    (dijkstraShortestPath small (List.finRange L.length) startIdx endIdx).map
      fun path ↦ path.map fun idx ↦ L[idx]

/-- Specialization of Algorithm 7 (`warmCalShortestPath`) to `Fin N`. -/
def warmCalShortestPathFin {N : ℕ} (W M : Matrix (Fin N) (Fin N) (MinTropical R))
    (i j : Fin N) : Option (List (Fin N)) :=
  warmCalShortestPath W M (List.finRange N) i j

private theorem candidateNodeList_getElem_injective (M : Matrix V V (MinTropical R))
    {verts : List V} (hnd : verts.Nodup) {i j : V} (hij : i ≠ j) :
    Function.Injective (fun a : Fin (candidateNodeList M verts i j).length ↦
      (candidateNodeList M verts i j)[a]) := by
  intro a b hab
  exact Fin.ext ((List.Nodup.getElem_inj_iff (candidateNodeList_nodup M hnd hij)).mp hab)

omit [DecidableEq V] in
private theorem inducedSubmatrix_nonneg {W : Matrix V V (MinTropical R)}
    (hW : ∀ a b, 1 ≤ W a b) (L : List V) :
    ∀ a b : Fin L.length, 1 ≤ inducedSubmatrix W L a b :=
  fun a b ↦ by rw [inducedSubmatrix_apply]; exact hW _ _

private theorem lift_small_path_properties [Finite V] {W M : Matrix V V (MinTropical R)}
    {verts : List V} (hverts : ∀ v : V, v ∈ verts) (hnd : verts.Nodup)
    (hW : ∀ a b, 1 ≤ W a b) (hM : IsShortestDistances W M) {i j : V} (hij : i ≠ j)
    {q : List (Fin (candidateNodeList M verts i j).length)}
    (hq_head : q.head? = some ⟨0, candidateNodeList_length_pos M verts i j⟩)
    (hq_last : q.getLast? = some ⟨(candidateNodeList M verts i j).length - 1,
      Nat.sub_lt (candidateNodeList_length_pos M verts i j) Nat.one_pos⟩)
    (hq_nd : q.Nodup)
    (hq_wt : walkWeight (inducedSubmatrix W (candidateNodeList M verts i j))
      ⟨0, candidateNodeList_length_pos M verts i j⟩ q.tail =
        apspFin (inducedSubmatrix W (candidateNodeList M verts i j))
          ⟨0, candidateNodeList_length_pos M verts i j⟩
          ⟨(candidateNodeList M verts i j).length - 1,
            Nat.sub_lt (candidateNodeList_length_pos M verts i j) Nat.one_pos⟩) :
    let L := candidateNodeList M verts i j
    let p := q.map fun idx ↦ L[idx]
    p.head? = some i ∧ p.getLast? = some j ∧ p.Nodup ∧ walkWeight W i p.tail = M i j := by
  have hWnc : NoNegCycle W := noNegCycle_of_nonneg hW
  have hDsmall := isShortestDistances_apspFin
    (noNegCycle_of_nonneg (inducedSubmatrix_nonneg hW (candidateNodeList M verts i j)))
  have hspd_eq := spd_smallMatrix_eq hverts hnd hWnc hM hij hDsmall
  refine ⟨?_, ?_, hq_nd.map (candidateNodeList_getElem_injective M hnd hij), ?_⟩
  · rw [List.head?_map, hq_head, Option.map_some]
    exact congrArg some (candidateNodeList_getElem_zero M verts i j)
  · rw [List.getLast?_map, hq_last, Option.map_some]
    exact congrArg some (candidateNodeList_getElem_last M verts i j)
  · rw [← List.map_tail]
    have hsub_eq : inducedSubmatrix W (candidateNodeList M verts i j) =
        W.submatrix (fun a : Fin (candidateNodeList M verts i j).length ↦
          (candidateNodeList M verts i j)[a])
          (fun b : Fin (candidateNodeList M verts i j).length ↦
            (candidateNodeList M verts i j)[b]) := by
      ext a b; simp
    have hwt_map : walkWeight W i (q.tail.map fun idx ↦ (candidateNodeList M verts i j)[idx]) =
        walkWeight (inducedSubmatrix W (candidateNodeList M verts i j))
          ⟨0, candidateNodeList_length_pos M verts i j⟩ q.tail := by
      rw [hsub_eq, walkWeight_submatrix]
      exact congrArg (fun x ↦ walkWeight W x _) (candidateNodeList_getElem_zero M verts i j).symm
    rw [hwt_map, hq_wt, hspd_eq]

/-- **Correctness of Algorithm 7 (`warmCalShortestPath`)**: on any graph with non-negative edge
weights and valid APSP matrix `M`, whenever `j` is reachable from `i` (`M i j ≠ 0`),
`warmCalShortestPath` returns `some p` where `p` is a simple (`Nodup`) shortest path from `i`
to `j` of weight `M i j`. -/
theorem warmCalShortestPath_correct [Finite V] {W M : Matrix V V (MinTropical R)}
    {verts : List V} (hverts : ∀ v : V, v ∈ verts) (hnd : verts.Nodup)
    (hW : ∀ a b, 1 ≤ W a b) (hM : IsShortestDistances W M) {i j : V}
    (hreach : M i j ≠ 0) :
    ∃ p : List V, warmCalShortestPath W M verts i j = some p ∧
      p.head? = some i ∧ p.getLast? = some j ∧ p.Nodup ∧
      walkWeight W i p.tail = M i j := by
  have hWnc : NoNegCycle W := noNegCycle_of_nonneg hW
  unfold warmCalShortestPath
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    refine ⟨[i], rfl, rfl, rfl, List.nodup_singleton i, ?_⟩
    simpa only [List.tail_cons, walkWeight_nil] using
      (diag_eq_one_of_isShortestDistances hWnc hM i).symm
  · simp only [hij, ↓reduceIte]
    have hnn := inducedSubmatrix_nonneg hW (candidateNodeList M verts i j)
    have hDsmall := isShortestDistances_apspFin (noNegCycle_of_nonneg hnn)
    have hspd_eq := spd_smallMatrix_eq hverts hnd hWnc hM hij hDsmall
    obtain ⟨q, hq_eq, hq_head, hq_last, hq_nd, hq_wt⟩ :=
      dijkstraShortestPath_correct List.mem_finRange hnn hDsmall (hspd_eq.symm ▸ hreach)
    refine ⟨q.map fun idx ↦ (candidateNodeList M verts i j)[idx], ?_,
      lift_small_path_properties hverts hnd hW hM hij hq_head hq_last hq_nd hq_wt⟩
    rw [hq_eq, Option.map_some]

/-- When `i ≠ j` and `j` is unreachable from `i` (`M i j = 0`), Algorithm 7 returns `none`. -/
theorem warmCalShortestPath_eq_none_of_unreachable [Finite V]
    {W M : Matrix V V (MinTropical R)}
    {verts : List V} (hverts : ∀ v : V, v ∈ verts) (hnd : verts.Nodup)
    (hW : ∀ a b, 1 ≤ W a b) (hM : IsShortestDistances W M) {i j : V}
    (hij : i ≠ j) (h0 : M i j = 0) :
    warmCalShortestPath W M verts i j = none := by
  have hWnc : NoNegCycle W := noNegCycle_of_nonneg hW
  unfold warmCalShortestPath
  simp only [hij, ↓reduceIte]
  have hne_idx :
      (⟨(candidateNodeList M verts i j).length - 1,
        Nat.sub_lt (candidateNodeList_length_pos M verts i j) Nat.one_pos⟩ :
        Fin (candidateNodeList M verts i j).length) ≠
      ⟨0, candidateNodeList_length_pos M verts i j⟩ := by
    intro h
    have hge := candidateNodeList_length_ge_two M verts i j
    have hval : (candidateNodeList M verts i j).length - 1 = 0 := congrArg Fin.val h
    omega
  have hnn := inducedSubmatrix_nonneg hW (candidateNodeList M verts i j)
  have hDsmall := isShortestDistances_apspFin (noNegCycle_of_nonneg hnn)
  have hspd_eq : apspFin (inducedSubmatrix W (candidateNodeList M verts i j))
      ⟨0, candidateNodeList_length_pos M verts i j⟩
      ⟨(candidateNodeList M verts i j).length - 1,
        Nat.sub_lt (candidateNodeList_length_pos M verts i j) Nat.one_pos⟩ = 0 :=
    (spd_smallMatrix_eq hverts hnd hWnc hM hij hDsmall).trans h0
  rw [dijkstraShortestPath_eq_none_of_unreachable List.mem_finRange hnn hDsmall hne_idx hspd_eq,
    Option.map_none]

/-- Any path `p` returned by Algorithm 7 (`warmCalShortestPath`) is a valid simple shortest path
from `i` to `j` in `G`. -/
theorem warmCalShortestPath_of_some [Finite V] {W M : Matrix V V (MinTropical R)}
    {verts : List V} (hverts : ∀ v : V, v ∈ verts) (hnd : verts.Nodup)
    (hW : ∀ a b, 1 ≤ W a b) (hM : IsShortestDistances W M) {i j : V} {p : List V}
    (hp : warmCalShortestPath W M verts i j = some p) :
    p.head? = some i ∧ p.getLast? = some j ∧ p.Nodup ∧ walkWeight W i p.tail = M i j := by
  have hWnc : NoNegCycle W := noNegCycle_of_nonneg hW
  unfold warmCalShortestPath at hp
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, Option.some.injEq] at hp
    subst hp
    refine ⟨rfl, rfl, List.nodup_singleton i, ?_⟩
    simpa only [List.tail_cons, walkWeight_nil] using
      (diag_eq_one_of_isShortestDistances hWnc hM i).symm
  · simp only [hij, ↓reduceIte, Option.map_eq_some_iff] at hp
    obtain ⟨q, hq_eq, rfl⟩ := hp
    have hnn := inducedSubmatrix_nonneg hW (candidateNodeList M verts i j)
    have hDsmall := isShortestDistances_apspFin (noNegCycle_of_nonneg hnn)
    obtain ⟨hq_head, hq_last, hq_nd, hq_wt⟩ :=
      dijkstraShortestPath_of_some List.mem_finRange hnn hDsmall hq_eq
    exact lift_small_path_properties hverts hnd hW hM hij hq_head hq_last hq_nd hq_wt

/-- Correctness of `warmCalShortestPathFin` on `Fin N`. -/
theorem warmCalShortestPathFin_correct {N : ℕ} {W M : Matrix (Fin N) (Fin N) (MinTropical R)}
    (hW : ∀ a b, 1 ≤ W a b) (hM : IsShortestDistances W M) {i j : Fin N}
    (hreach : M i j ≠ 0) :
    ∃ p : List (Fin N), warmCalShortestPathFin W M i j = some p ∧
      p.head? = some i ∧ p.getLast? = some j ∧ p.Nodup ∧
      walkWeight W i p.tail = M i j :=
  warmCalShortestPath_correct List.mem_finRange (List.nodup_finRange N) hW hM hreach

/-- Operation-count model for Algorithm 7 (`main.tex:582`): `O(n)` candidate filtering plus
`O(K^2)` dense Dijkstra on the `K`-vertex `small_matrix`. -/
def warmCalShortestPathWork (M : Matrix V V (MinTropical R)) (verts : List V) (i j : V) : ℕ :=
  if i = j then 0 else verts.length + (candidateNodeList M verts i j).length ^ 2

/-- **`O(n)` complexity of Algorithm 7 when the candidate list size is bounded**
(`main.tex:582`): whenever `K = |candidate_node_list| ≤ C`, total work is at most `N + C^2`. -/
theorem warmCalShortestPathWork_linear_of_bounded (M : Matrix V V (MinTropical R))
    (verts : List V) (i j : V) {C : ℕ}
    (hK : (candidateNodeList M verts i j).length ≤ C) :
    warmCalShortestPathWork M verts i j ≤ verts.length + C ^ 2 := by
  unfold warmCalShortestPathWork
  split_ifs
  · exact Nat.zero_le _
  · exact Nat.add_le_add_left (Nat.pow_le_pow_left hK 2) verts.length

end Algorithm7WarmStartPath

section ConcreteWitnesses

/-- Direct criterion for verifying a candidate APSP matrix `D` on a concrete graph `W`:
if `D` has unit diagonal, bounds all edges, satisfies the triangle inequality, and every entry
is achieved by an explicit witness walk, then `IsShortestDistances W D`. -/
private theorem isShortestDistances_of_triangle_sound {R : Type*}
    [LinearOrderedAddCommMonoidWithTop R] {V : Type*}
    {W D : Matrix V V (MinTropical R)} (hW : NoNegCycle W)
    (hdiag : ∀ i, D i i = 1) (hedge : ∀ i j, D i j ≤ W i j)
    (htri : ∀ i j k, D i k ≤ D i j * D j k)
    (hsound : ∀ i j, D i j = 0 ∨ ∃ l : List V, l.getLastD i = j ∧ walkWeight W i l = D i j) :
    IsShortestDistances W D := by
  have hle : ∀ (i : V) (l : List V), D i (l.getLastD i) ≤ walkWeight W i l := by
    intro i l
    induction l generalizing i with
    | nil => simp [hdiag i]
    | cons v rest ih =>
      rw [List.getLastD_cons, walkWeight_cons]
      exact (htri i v (rest.getLastD v)).trans (mul_le_mul' (hedge i v) (ih v))
  exact isShortestDistances_of_sound_complete hW hsound (fun i l _ ↦ hle i l)

/-- 4-node undirected weighted complete graph witnessing Figures 1–3 (`main.tex:381-415`):
vertices `0 = A, 1 = B, 2 = C, 3 = D`, with edges `A–B: 1`, `B–C: 1`, `B–D: 1`, `C–D: 1`,
`A–C: 10`, `A–D: 10`, and diagonal `0`. -/
def fig1Weight : Matrix (Fin 4) (Fin 4) (MinTropical ENat) :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => trop 0
    | 0, 1 => trop 1
    | 0, 2 => trop 10
    | 0, 3 => trop 10
    | 1, 0 => trop 1
    | 1, 1 => trop 0
    | 1, 2 => trop 1
    | 1, 3 => trop 1
    | 2, 0 => trop 10
    | 2, 1 => trop 1
    | 2, 2 => trop 0
    | 2, 3 => trop 1
    | 3, 0 => trop 10
    | 3, 1 => trop 1
    | 3, 2 => trop 1
    | 3, 3 => trop 0
    | _, _ => 0

/-- Exact APSP matrix of `fig1Weight`. -/
def fig1APSP : Matrix (Fin 4) (Fin 4) (MinTropical ENat) :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => trop 0
    | 0, 1 => trop 1
    | 0, 2 => trop 2
    | 0, 3 => trop 2
    | 1, 0 => trop 1
    | 1, 1 => trop 0
    | 1, 2 => trop 1
    | 1, 3 => trop 1
    | 2, 0 => trop 2
    | 2, 1 => trop 1
    | 2, 2 => trop 0
    | 2, 3 => trop 1
    | 3, 0 => trop 2
    | 3, 1 => trop 1
    | 3, 2 => trop 1
    | 3, 3 => trop 0
    | _, _ => 0

private def fig1Walk : Fin 4 → Fin 4 → List (Fin 4)
  | 0, 2 => [1, 2]
  | 0, 3 => [1, 3]
  | 2, 0 => [1, 0]
  | 3, 0 => [1, 0]
  | i, j => if i = j then [] else [j]

theorem fig1Weight_nonneg : ∀ a b : Fin 4, 1 ≤ fig1Weight a b :=
  fun _ _ ↦ untrop_le_iff.mp zero_le

theorem fig1_isShortestDistances : IsShortestDistances fig1Weight fig1APSP := by
  refine isShortestDistances_of_triangle_sound (noNegCycle_of_nonneg fig1Weight_nonneg)
    (by decide) (by decide) (by decide) (fun i j ↦ Or.inr ⟨fig1Walk i j, ?_, ?_⟩)
  · fin_cases i <;> fin_cases j <;> rfl
  · fin_cases i <;> fin_cases j <;> exact untrop_injective (by decide)

/-- **Figure 2 witness** (`main.tex:381-397`): removing node `C` (`2`) from `fig1Weight` yields
an empty `need_update_list` (`Φ = 0`, `Cost = 0`), quadratic work `6`, and unchanged shortest
distances for all remaining pairs among `{A, B, D}`. -/
theorem fig2_remove_C_witness :
    phiCount fig1APSP (2 : Fin 4) = 0 ∧
    removeNodeCost fig1APSP (2 : Fin 4) = 0 ∧
    apspRemoveNodeWork fig1APSP (2 : Fin 4) (1 / 2) = 6 ∧
    IsShortestDistances (removeNodeGraph fig1Weight (2 : Fin 4))
      (apspRemoveNodeFin fig1Weight fig1APSP (2 : Fin 4) (1 / 2)) := by
  have hphi : phiCount fig1APSP (2 : Fin 4) = 0 := by
    rw [phiCount_eq_zero_iff]
    intro i j hj
    rw [mem_needUpdateSet] at hj
    have hlt : ∀ a b : Fin 4, a ≠ 2 → b ≠ 2 → b ≠ a →
        fig1APSP a b < fig1APSP a 2 * fig1APSP 2 b := by decide
    exact hj.2 (hlt i.1 j.1 i.2 j.2 (fun h ↦ hj.1 (Subtype.ext h)))
  have hcost : removeNodeCost fig1APSP (2 : Fin 4) = 0 :=
    removeNodeCost_eq_zero_of_phiCount_eq_zero hphi
  have hwork : apspRemoveNodeWork fig1APSP (2 : Fin 4) (1 / 2) = 6 := by
    rw [apspRemoveNodeWork_best_case hphi (by norm_num)]
    simp
  exact ⟨hphi, hcost, hwork,
    isShortestDistances_apspRemoveNodeFin fig1Weight_nonneg fig1_isShortestDistances (1 / 2)⟩

/-- **Figure 3 witness** (`main.tex:399-415`): removing node `B` (`1`) from `fig1Weight` yields
`Φ = 3`, `Cost = 1`, `SPD(A, C | G) = 2 ≠ 10 = SPD(A, C | G - B)`, and
`SPD(C, D | G) = 1 = SPD(C, D | G - B)`, with `apspRemoveNodeFin` returning the exact APSP of
`G - B`. -/
theorem fig3_remove_B_witness :
    phiCount fig1APSP (1 : Fin 4) = 3 ∧
    removeNodeCost fig1APSP (1 : Fin 4) = 1 ∧
    fig1APSP 0 2 = trop 2 ∧
    apspRemoveNodeFin fig1Weight fig1APSP (1 : Fin 4) (1 / 2)
      ⟨0, by decide⟩ ⟨2, by decide⟩ = trop 10 ∧
    fig1APSP 2 3 = trop 1 ∧
    apspRemoveNodeFin fig1Weight fig1APSP (1 : Fin 4) (1 / 2)
      ⟨2, by decide⟩ ⟨3, by decide⟩ = trop 1 ∧
    IsShortestDistances (removeNodeGraph fig1Weight (1 : Fin 4))
      (apspRemoveNodeFin fig1Weight fig1APSP (1 : Fin 4) (1 / 2)) := by
  have hphi : phiCount fig1APSP (1 : Fin 4) = 3 := by
    have hiff := phiCount_eq_card_sub_one_iff fig1APSP (1 : Fin 4)
    rw [Fintype.card_fin] at hiff
    rw [hiff]
    intro i
    rcases i with ⟨v, hv⟩
    fin_cases v
    · exact ⟨⟨2, by decide⟩, mem_needUpdateSet.mpr
        ⟨(fun h ↦ by cases h),
          by change ¬ fig1APSP 0 2 < fig1APSP 0 1 * fig1APSP 1 2; decide⟩⟩
    · exact absurd rfl hv
    · exact ⟨⟨0, by decide⟩, mem_needUpdateSet.mpr
        ⟨(fun h ↦ by cases h),
          by change ¬ fig1APSP 2 0 < fig1APSP 2 1 * fig1APSP 1 0; decide⟩⟩
    · exact ⟨⟨0, by decide⟩, mem_needUpdateSet.mpr
        ⟨(fun h ↦ by cases h),
          by change ¬ fig1APSP 3 0 < fig1APSP 3 1 * fig1APSP 1 0; decide⟩⟩
  have hcost : removeNodeCost fig1APSP (1 : Fin 4) = 1 :=
    removeNodeCost_eq_one_of_phiCount_eq (by decide) hphi
  have hrem_apsp : IsShortestDistances (removeNodeGraph fig1Weight (1 : Fin 4))
      (apspRemoveNodeFin fig1Weight fig1APSP (1 : Fin 4) (1 / 2)) :=
    isShortestDistances_apspRemoveNodeFin fig1Weight_nonneg fig1_isShortestDistances (1 / 2)
  have hrem_spec : IsShortestDistances (removeNodeGraph fig1Weight (1 : Fin 4))
      (removeNodeGraph fig1Weight (1 : Fin 4)) := by
    refine isShortestDistances_of_triangle_sound
      (noNegCycle_removeNodeGraph (noNegCycle_of_nonneg fig1Weight_nonneg) 1)
      (fun a ↦ by rcases a with ⟨v, hv⟩; fin_cases v <;> simp [fig1Weight] at hv ⊢)
      (fun _ _ ↦ le_rfl)
      (fun a b c ↦ by
        rcases a with ⟨va, hva⟩; rcases b with ⟨vb, hvb⟩; rcases c with ⟨vc, hvc⟩
        have htri : ∀ x y z : Fin 4, x ≠ 1 → y ≠ 1 → z ≠ 1 →
            fig1Weight x z ≤ fig1Weight x y * fig1Weight y z := by decide
        simpa only [removeNodeGraph_apply] using htri va vb vc hva hvb hvc)
      (fun a b ↦ Or.inr ⟨[b], rfl, by simp [walkWeight_cons, walkWeight_nil]⟩)
  have heq : apspRemoveNodeFin fig1Weight fig1APSP (1 : Fin 4) (1 / 2) =
      removeNodeGraph fig1Weight (1 : Fin 4) :=
    hrem_apsp.unique hrem_spec
  refine ⟨hphi, hcost, by decide, ?_, by decide, ?_, hrem_apsp⟩
  · rw [heq, removeNodeGraph_apply]; decide
  · rw [heq, removeNodeGraph_apply]; decide

/-- **Algorithm 6 & Algorithm 7 witness** on `fig1Weight`:
1. Updating directed edge `(A, C)` to weight `1` yields exact updated APSP with `SPD(A, C) = 1`.
2. Warm-start shortest path from `A` (`0`) to `C` (`2`) in `fig1Weight` excludes `D` (`3`)
   (`candidate_node_list = [0, 1, 2]`) and returns a simple shortest path of optimal weight `2`. -/
theorem fig1_modify_and_warmStart_witness :
    IsShortestDistances (modifyEdgeGraph fig1Weight 0 2 (trop 1))
      (apspModifyEdgeFin fig1Weight fig1APSP 0 2 (trop 1) (1 / 2)) ∧
    apspModifyEdgeFin fig1Weight fig1APSP 0 2 (trop 1) (1 / 2) 0 2 = trop 1 ∧
    candidateNodeList fig1APSP (List.finRange 4) 0 2 = [0, 1, 2] ∧
    ∃ p : List (Fin 4), warmCalShortestPathFin fig1Weight fig1APSP 0 2 = some p ∧
      p.head? = some 0 ∧ p.getLast? = some 2 ∧ p.Nodup ∧
      walkWeight fig1Weight 0 p.tail = trop 2 := by
  have hmod := isShortestDistances_apspModifyEdgeFin fig1Weight_nonneg fig1_isShortestDistances
    0 2 (w := trop 1) (untrop_le_iff.mp zero_le) (1 / 2)
  have hmod_02 : apspModifyEdgeFin fig1Weight fig1APSP 0 2 (trop 1) (1 / 2) 0 2 = trop 1 := by
    apply le_antisymm
    · have hle := le_edge_of_isShortestDistances hmod 0 2
      rwa [modifyEdgeGraph_apply_eq] at hle
    · refine (hmod 0 2).2 ?_
      rintro _ ⟨l, hl, rfl⟩
      have hge1 : ∀ (a : Fin 4) (p : List (Fin 4)), a ≠ p.getLastD a →
          trop (1 : ENat) ≤ walkWeight (modifyEdgeGraph fig1Weight 0 2 (trop 1)) a p := by
        intro a p
        induction p generalizing a with
        | nil => intro h; exact absurd rfl h
        | cons x xs ih =>
          intro hne
          rw [List.getLastD_cons] at hne
          rw [walkWeight_cons]
          by_cases hax : a = x
          · subst hax
            have hrest := ih a hne
            have hnn : 1 ≤ modifyEdgeGraph fig1Weight 0 2 (trop 1) a a := by
              by_cases h02 : a = 0 ∧ a = 2
              · exact absurd (h02.1.symm.trans h02.2) (by decide)
              · rw [modifyEdgeGraph_apply_ne _ _ h02]; exact fig1Weight_nonneg a a
            exact hrest.trans (le_mul_of_one_le_left' hnn)
          · have hedge : trop (1 : ENat) ≤ modifyEdgeGraph fig1Weight 0 2 (trop 1) a x := by
              by_cases h02 : a = 0 ∧ x = 2
              · rcases h02 with ⟨rfl, rfl⟩
                rw [modifyEdgeGraph_apply_eq]
              · rw [modifyEdgeGraph_apply_ne _ _ h02]
                have hge : ∀ u v : Fin 4, u ≠ v → trop (1 : ENat) ≤ fig1Weight u v := by decide
                exact hge a x hax
            have hrest_nn : 1 ≤ walkWeight (modifyEdgeGraph fig1Weight 0 2 (trop 1)) x xs :=
              one_le_walkWeight_of_nonneg (fun u v ↦ by
                by_cases h02 : u = 0 ∧ v = 2
                · rcases h02 with ⟨rfl, rfl⟩; rw [modifyEdgeGraph_apply_eq]
                  exact untrop_le_iff.mp zero_le
                · rw [modifyEdgeGraph_apply_ne _ _ h02]; exact fig1Weight_nonneg u v) x xs
            exact hedge.trans (le_mul_of_one_le_right' hrest_nn)
      exact hge1 0 l (by rw [hl]; decide)
  have hcand : candidateNodeList fig1APSP (List.finRange 4) 0 2 = [0, 1, 2] := by decide
  have hwarm := warmCalShortestPathFin_correct fig1Weight_nonneg fig1_isShortestDistances
    (i := 0) (j := 2) (by decide)
  have h02 : fig1APSP 0 2 = trop 2 := by decide
  rw [h02] at hwarm
  exact ⟨hmod, hmod_02, hcand, hwarm⟩

/-- 4-node directed asymmetric weighted graph jointly witnessing Theorems 1–4 and
Corollaries 1–3 (`SPD(0, 3) = 3 ≠ 5 = SPD(3, 0)`). -/
def asymDirectedWeight : Matrix (Fin 4) (Fin 4) (MinTropical ENat) :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => trop 0
    | 0, 1 => trop 1
    | 0, 2 => trop 5
    | 0, 3 => trop 10
    | 1, 0 => trop 7
    | 1, 1 => trop 0
    | 1, 2 => trop 1
    | 1, 3 => trop 2
    | 2, 0 => trop 4
    | 2, 1 => trop 8
    | 2, 2 => trop 0
    | 2, 3 => trop 1
    | 3, 0 => trop 9
    | 3, 1 => trop 2
    | 3, 2 => trop 1
    | 3, 3 => trop 0
    | _, _ => 0

/-- Exact APSP matrix of `asymDirectedWeight`. -/
def asymDirectedAPSP : Matrix (Fin 4) (Fin 4) (MinTropical ENat) :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => trop 0
    | 0, 1 => trop 1
    | 0, 2 => trop 2
    | 0, 3 => trop 3
    | 1, 0 => trop 5
    | 1, 1 => trop 0
    | 1, 2 => trop 1
    | 1, 3 => trop 2
    | 2, 0 => trop 4
    | 2, 1 => trop 3
    | 2, 2 => trop 0
    | 2, 3 => trop 1
    | 3, 0 => trop 5
    | 3, 1 => trop 2
    | 3, 2 => trop 1
    | 3, 3 => trop 0
    | _, _ => 0

private def asymWalk : Fin 4 → Fin 4 → List (Fin 4)
  | 0, 2 => [1, 2]
  | 0, 3 => [1, 3]
  | 1, 0 => [2, 0]
  | 2, 1 => [3, 1]
  | 3, 0 => [2, 0]
  | i, j => if i = j then [] else [j]

/-- **Joint non-vacuity witness for Theorems 1–4 & Corollaries 1–3** on the directed asymmetric
graph `asymDirectedWeight`: verifies non-negative weights, exact APSP, strict directed asymmetry
(`SPD(0, 3) = 3 ≠ 5 = SPD(3, 0)`), and the strict inequality hypothesis of Theorem 4 /
Corollary 3 (`SPD(0, 2) = 2 < 3 + 1 = SPD(0, 3) + SPD(3, 2)`). -/
theorem directed_asymmetry_nonvacuity_witness :
    (∀ a b : Fin 4, 1 ≤ asymDirectedWeight a b) ∧
    IsShortestDistances asymDirectedWeight asymDirectedAPSP ∧
    asymDirectedAPSP 0 3 = trop 3 ∧
    asymDirectedAPSP 3 0 = trop 5 ∧
    untrop (asymDirectedAPSP 0 2) <
      untrop (asymDirectedAPSP 0 3) + untrop (asymDirectedAPSP 3 2) := by
  have hnn : ∀ a b : Fin 4, 1 ≤ asymDirectedWeight a b :=
    fun _ _ ↦ untrop_le_iff.mp zero_le
  have hapsp : IsShortestDistances asymDirectedWeight asymDirectedAPSP := by
    refine isShortestDistances_of_triangle_sound (noNegCycle_of_nonneg hnn)
      (by decide) (by decide) (by decide) (fun i j ↦ Or.inr ⟨asymWalk i j, ?_, ?_⟩)
    · fin_cases i <;> fin_cases j <;> rfl
    · fin_cases i <;> fin_cases j <;> exact untrop_injective (by decide)
  exact ⟨hnn, hapsp, by decide, by decide, by decide⟩

/-- Parameterized best-case family on `Fin N`: every edge incident to `k` has weight `10`, while
every edge between distinct vertices in `V \ {k}` has weight `1` (diagonal `0`). -/
def peripheralNodeGraph (N : ℕ) (k : Fin N) : Matrix (Fin N) (Fin N) (MinTropical ENat) :=
  Matrix.of fun i j ↦
    if i = j then trop 0
    else if i = k ∨ j = k then trop 10
    else trop 1

/-- In `peripheralNodeGraph N k`, removing `k` affects no remaining pair:
`Φ = 0` and `Cost = 0`, witnessing the `O(N^2)` best-case complexity for every `N`. -/
theorem peripheralNodeGraph_best_case {N : ℕ} (k : Fin N) :
    phiCount (apspFin (peripheralNodeGraph N k)) k = 0 ∧
    removeNodeCost (apspFin (peripheralNodeGraph N k)) k = 0 := by
  have hnn : ∀ a b : Fin N, 1 ≤ peripheralNodeGraph N k a b :=
    fun _ _ ↦ untrop_le_iff.mp zero_le
  have hM : IsShortestDistances (peripheralNodeGraph N k) (apspFin (peripheralNodeGraph N k)) :=
    isShortestDistances_apspFin (noNegCycle_of_nonneg hnn)
  have h10_out : ∀ v : Fin N, v ≠ k →
      trop (10 : ENat) ≤ apspFin (peripheralNodeGraph N k) k v := by
    intro v hvk
    refine (hM k v).2 ?_
    rintro _ ⟨l, hl, rfl⟩
    have hexists_leave : ∀ (a : Fin N) (p : List (Fin N)),
        a = k → p.getLastD a ≠ k →
          trop (10 : ENat) ≤ walkWeight (peripheralNodeGraph N k) a p := by
      intro a p
      induction p generalizing a with
      | nil => intro ha hne; exact absurd ha hne
      | cons x xs ih =>
        intro ha hne
        rw [List.getLastD_cons] at hne
        rw [walkWeight_cons]
        by_cases hxk : x = k
        · exact (ih x hxk hne).trans (le_mul_of_one_le_left' (hnn a x))
        · have hedge : peripheralNodeGraph N k a x = trop 10 := by
            subst ha
            simp [peripheralNodeGraph, Ne.symm hxk]
          rw [hedge]
          exact le_mul_of_one_le_right' (one_le_walkWeight_of_nonneg hnn x xs)
    exact hexists_leave k l rfl (hl.symm ▸ hvk)
  have h10_in : ∀ v : Fin N, v ≠ k →
      trop (10 : ENat) ≤ apspFin (peripheralNodeGraph N k) v k := by
    intro v hvk
    refine (hM v k).2 ?_
    rintro _ ⟨l, hl, rfl⟩
    have hexists_enter : ∀ (a : Fin N) (p : List (Fin N)),
        a ≠ k → p.getLastD a = k →
          trop (10 : ENat) ≤ walkWeight (peripheralNodeGraph N k) a p := by
      intro a p
      induction p generalizing a with
      | nil => intro ha hne; exact absurd hne ha
      | cons x xs ih =>
        intro ha hne
        rw [List.getLastD_cons] at hne
        rw [walkWeight_cons]
        by_cases hxk : x = k
        · have hedge : peripheralNodeGraph N k a x = trop 10 := by
            subst hxk
            simp [peripheralNodeGraph, ha]
          rw [hedge]
          exact le_mul_of_one_le_right' (one_le_walkWeight_of_nonneg hnn x xs)
        · exact (ih x hxk hne).trans (le_mul_of_one_le_left' (hnn a x))
    exact hexists_enter v l hvk hl
  have hphi : phiCount (apspFin (peripheralNodeGraph N k)) k = 0 := by
    rw [phiCount_eq_zero_iff]
    intro i j hj
    rw [mem_needUpdateSet] at hj
    have hij : i.1 ≠ j.1 := fun h ↦ hj.1 (Subtype.ext h.symm)
    have hdir : apspFin (peripheralNodeGraph N k) i.1 j.1 ≤ trop (1 : ENat) := by
      have hle := le_edge_of_isShortestDistances hM i.1 j.1
      have hedge : peripheralNodeGraph N k i.1 j.1 = trop 1 := by
        simp [peripheralNodeGraph, hij, i.2, j.2]
      rwa [hedge] at hle
    have hthru : trop (20 : ENat) ≤
        apspFin (peripheralNodeGraph N k) i.1 k * apspFin (peripheralNodeGraph N k) k j.1 := by
      calc
        trop (20 : ENat) = trop (10 : ENat) * trop (10 : ENat) := by
          apply untrop_injective
          simp only [untrop_mul, untrop_trop]
          decide
        _ ≤ apspFin (peripheralNodeGraph N k) i.1 k * apspFin (peripheralNodeGraph N k) k j.1 :=
          mul_le_mul' (h10_in i.1 i.2) (h10_out j.1 j.2)
    have hlt : apspFin (peripheralNodeGraph N k) i.1 j.1 <
        apspFin (peripheralNodeGraph N k) i.1 k * apspFin (peripheralNodeGraph N k) k j.1 := by
      have h120 : (trop (1 : ENat) : MinTropical ENat) < trop (20 : ENat) := by
        rw [← untrop_lt_iff]
        simp only [untrop_trop]
        decide
      exact lt_of_le_of_lt hdir (lt_of_lt_of_le h120 hthru)
    exact hj.2 hlt
  exact ⟨hphi, removeNodeCost_eq_zero_of_phiCount_eq_zero hphi⟩

/-- Parameterized worst-case star family on `Fin N`: edges `(i, k)` and `(k, i)` have weight `1`,
and all non-diagonal edges between remaining vertices are absent (`0 = ⊤`). -/
def starCenterGraph (N : ℕ) (k : Fin N) : Matrix (Fin N) (Fin N) (MinTropical ENat) :=
  Matrix.of fun i j ↦
    if i = j then trop 0
    else if i = k ∨ j = k then trop 1
    else 0

/-- In `starCenterGraph N k` (`N ≥ 3`), every remaining node needs update when removing the hub
`k`: `Φ = N - 1` and `Cost = 1`, witnessing the `O(N^3)` worst-case regime for every `N ≥ 3`. -/
theorem starCenterGraph_worst_case {N : ℕ} (hN : 2 < N) (k : Fin N) :
    phiCount (apspFin (starCenterGraph N k)) k = N - 1 ∧
    removeNodeCost (apspFin (starCenterGraph N k)) k = 1 := by
  have hnn : ∀ a b : Fin N, 1 ≤ starCenterGraph N k a b :=
    fun _ _ ↦ untrop_le_iff.mp zero_le
  have hM : IsShortestDistances (starCenterGraph N k) (apspFin (starCenterGraph N k)) :=
    isShortestDistances_apspFin (noNegCycle_of_nonneg hnn)
  have hrem_inf : ∀ i j : Fin N, i ≠ k → i ≠ j →
      ∀ l : List (Fin N), k ∉ l → l.getLastD i = j →
        walkWeight (starCenterGraph N k) i l = 0 := by
    intro i j hi hij l
    induction l generalizing i with
    | nil =>
      intro _ hl
      exact absurd hl hij
    | cons w rest ih =>
      intro hnot hl
      rw [List.getLastD_cons] at hl
      have hwk : w ≠ k := fun h ↦ hnot (h ▸ List.mem_cons_self)
      have hnot_rest : k ∉ rest := fun h ↦ hnot (List.mem_cons_of_mem _ h)
      rw [walkWeight_cons]
      by_cases hiw : i = w
      · subst hiw
        rw [ih i hi hij hnot_rest hl, mul_zero]
      · have hedge : starCenterGraph N k i w = 0 := by
          simp [starCenterGraph, hiw, hi, hwk]
        rw [hedge, zero_mul]
  have hphi : phiCount (apspFin (starCenterGraph N k)) k = N - 1 := by
    have hiff := phiCount_eq_card_sub_one_iff (apspFin (starCenterGraph N k)) k
    rw [Fintype.card_fin] at hiff
    rw [hiff]
    intro i
    have hcard_rem : 1 < Fintype.card {v : Fin N // v ≠ k} := by
      rw [Fintype.card_subtype_compl (fun v : Fin N ↦ v = k), Fintype.card_subtype_eq,
        Fintype.card_fin]
      omega
    have : Nontrivial {v : Fin N // v ≠ k} := Fintype.one_lt_card_iff_nontrivial.mp hcard_rem
    obtain ⟨j, hji⟩ := exists_ne i
    refine ⟨j, mem_needUpdateSet.mpr ⟨hji, ?_⟩⟩
    have hij_val : i.1 ≠ j.1 := fun h ↦ hji (Subtype.ext h.symm)
    have hge : apspFin (starCenterGraph N k) i.1 k *
        apspFin (starCenterGraph N k) k j.1 ≤
        apspFin (starCenterGraph N k) i.1 j.1 := by
      refine (hM i.1 j.1).2 ?_
      rintro _ ⟨l, hl, rfl⟩
      by_cases hk : k ∈ l
      · obtain ⟨s, u, rfl⟩ := List.append_of_mem hk
        have hs_last : (s ++ [k]).getLastD i.1 = k := by simp
        have hu_last : u.getLastD k = j.1 := by
          rw [List.append_cons, List.getLastD_append, hs_last] at hl
          exact hl
        have h1 : apspFin (starCenterGraph N k) i.1 k ≤
            walkWeight (starCenterGraph N k) i.1 (s ++ [k]) := by
          have h := le_walkWeight_of_isShortestDistances hM i.1 (s ++ [k])
          rwa [hs_last] at h
        have h2 : apspFin (starCenterGraph N k) k j.1 ≤
            walkWeight (starCenterGraph N k) k u := by
          have h := le_walkWeight_of_isShortestDistances hM k u
          rwa [hu_last] at h
        calc
          apspFin (starCenterGraph N k) i.1 k * apspFin (starCenterGraph N k) k j.1
              ≤ walkWeight (starCenterGraph N k) i.1 (s ++ [k]) *
                  walkWeight (starCenterGraph N k) k u := mul_le_mul' h1 h2
          _ = walkWeight (starCenterGraph N k) i.1 ((s ++ [k]) ++ u) := by
              rw [walkWeight_append _ i.1 (s ++ [k]) u, hs_last]
          _ = walkWeight (starCenterGraph N k) i.1 (s ++ k :: u) := by
              rw [List.append_assoc, List.singleton_append]
      · rw [hrem_inf i.1 j.1 i.2 hij_val l hk hl]
        exact le_zero _
    exact not_lt_of_ge hge
  have hcard : 1 < Fintype.card (Fin N) := by rw [Fintype.card_fin]; omega
  have hphi' : phiCount (apspFin (starCenterGraph N k)) k = Fintype.card (Fin N) - 1 := by
    rwa [Fintype.card_fin]
  exact ⟨hphi, removeNodeCost_eq_one_of_phiCount_eq hcard hphi'⟩

end ConcreteWitnesses

end Papers.arxiv_2412_15122
