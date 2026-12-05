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

public import Papers.arxiv_2412_15122.AddNode
public import Papers.arxiv_2412_15122.Dijkstra
public import Mathlib.Basic.Real.Basic

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# APSP After Removing a Node and After Modifying an Edge (Sections 3.2 and 3.3)

This module formalizes Sections 3.2 and 3.3 (`main.tex:378-575`) of Gangli Liu,
*"Solving the all pairs shortest path problem after minor update of a large dense graph"*
(`arXiv:2412.15122`):

* **`need_update_list`** (`main.tex:416-427`): `needUpdateSet`, `mem_needUpdateSet_iff_eq`,
  and `spd_eq_of_notMem_needUpdateSet`.
* **Definition 1** (`\label{def:cost_defi}`, `main.tex:487-497`):
  `phiCount` (`Φ(M_G, G_k)`), `removeNodeCost`, `removeNodeCostReal`, and range `[0, 1]`
  (`removeNodeCost_mem_Icc`, `removeNodeCostReal_mem_Icc`).
* **Algorithm 5** (`\label{alg:APSPremove}`, `main.tex:503-539`):
  `apspRemoveNode`, `apspRemoveNodeFin`, and exactness `isShortestDistances_apspRemoveNode`.
* **Algorithm 6** (`\label{alg:APSPmodify}`, `main.tex:547-574`):
  `apspModifyEdge`, `apspModifyEdgeFin`, `apspModifyUndirectedEdge`, and exactness
  `isShortestDistances_apspModifyEdge` / `isShortestDistances_apspModifyUndirectedEdge`.
* **Operation-count complexity bounds** (`main.tex:427, 501, 544`):
  `O(n^2)` best-case and `O(n^3)` worst-case bounds for both node removal and edge modification.
-/

public section

open Cslib.Algorithms.ShortestPaths MinTropical

namespace Papers.arxiv_2412_15122

section NeedUpdateAndCost

variable {R : Type*} [LinearOrderedAddCommMonoidWithTop R]
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For a node `k` being removed and a remaining source node `i ≠ k`, `needUpdateSet M k i` is
the set of remaining target nodes `j ≠ i` whose shortest path distance from `i` may be affected
by removing `k`, i.e., `¬ (M i j < M i k + M k j)` (`need_update_list[i]` in
`main.tex:416-427, 512`). -/
def needUpdateSet (M : Matrix V V (MinTropical R)) (k : V) (i : {v : V // v ≠ k}) :
    Finset {v : V // v ≠ k} :=
  Finset.univ.filter fun j ↦ j ≠ i ∧ ¬ (M i.1 j.1 < M i.1 k * M k j.1)

theorem mem_needUpdateSet {M : Matrix V V (MinTropical R)} {k : V}
    {i j : {v : V // v ≠ k}} :
    j ∈ needUpdateSet M k i ↔ j ≠ i ∧ ¬ (M i.1 j.1 < M i.1 k * M k j.1) := by
  simp [needUpdateSet]

/-- When `M` is the APSP matrix of a graph without negative cycles, `j ∈ needUpdateSet M k i`
iff `j ≠ i` and `SPD(i, j | G) = SPD(i, k | G) + SPD(k, j | G)` (`main.tex:423-427`). -/
theorem mem_needUpdateSet_iff_eq {W M : Matrix V V (MinTropical R)}
    (hW : NoNegCycle W) (hM : IsShortestDistances W M)
    {k : V} {i j : {v : V // v ≠ k}} :
    j ∈ needUpdateSet M k i ↔ j ≠ i ∧ M i.1 j.1 = M i.1 k * M k j.1 := by
  rw [mem_needUpdateSet]
  have htri : M i.1 j.1 ≤ M i.1 k * M k j.1 :=
    triangle_of_isShortestDistances hW hM i.1 k j.1
  constructor
  · rintro ⟨hne, hnotlt⟩
    exact ⟨hne, le_antisymm htri (le_of_not_gt hnotlt)⟩
  · rintro ⟨hne, heq⟩
    exact ⟨hne, by rw [heq]; exact lt_irrefl _⟩

/-- Every pair `(i, j)` omitted from `need_update_list` retains its exact shortest path distance
after removing node `k` (`main.tex:416-427`, Corollary 3). -/
theorem spd_eq_of_notMem_needUpdateSet {W M : Matrix V V (MinTropical R)}
    (hW : NoNegCycle W) (hM : IsShortestDistances W M)
    {k : V} {Drem : Matrix {v : V // v ≠ k} {v : V // v ≠ k} (MinTropical R)}
    (hDrem : IsShortestDistances (removeNodeGraph W k) Drem)
    {i j : {v : V // v ≠ k}} (hnot : j ∉ needUpdateSet M k i) :
    M i.1 j.1 = Drem i j := by
  by_cases hij : j = i
  · subst hij
    have h1 := diag_eq_one_of_isShortestDistances hW hM j.1
    have h2 := diag_eq_one_of_isShortestDistances (noNegCycle_removeNodeGraph hW k) hDrem j
    exact h1.trans h2.symm
  · have hlt : M i.1 j.1 < M i.1 k * M k j.1 := by
      by_contra hnotlt
      exact hnot (mem_needUpdateSet.mpr ⟨hij, hnotlt⟩)
    have hlt_untrop : untrop (M i.1 j.1) < untrop (M i.1 k) + untrop (M k j.1) := by
      simpa only [untrop_mul] using untrop_lt_iff.mpr hlt
    exact corollary3_unnecessary_removed_node hW hM i.2 j.2 hDrem hlt_untrop

/-- `Φ(M_G, G_k)` (Definition 1, `main.tex:495`): the number of remaining nodes `i ≠ k` whose
`need_update_list[i]` is non-empty. -/
def phiCount (M : Matrix V V (MinTropical R)) (k : V) : ℕ :=
  (Finset.univ.filter fun i : {v : V // v ≠ k} ↦ (needUpdateSet M k i).Nonempty).card

/-- `Φ(M_G, G_k) ≤ N - 1`, since there are `N - 1` remaining nodes after removing `k`. -/
theorem phiCount_le (M : Matrix V V (MinTropical R)) (k : V) :
    phiCount M k ≤ Fintype.card V - 1 := by
  calc
    phiCount M k ≤ Fintype.card {v : V // v ≠ k} := Finset.card_filter_le _ _
    _ = Fintype.card V - 1 := Fintype.card_subtype_compl (fun v ↦ v = k)

/-- `Φ(M_G, G_k) = 0` iff every `need_update_list[i]` is empty. -/
theorem phiCount_eq_zero_iff (M : Matrix V V (MinTropical R)) (k : V) :
    phiCount M k = 0 ↔ ∀ i j : {v : V // v ≠ k}, j ∉ needUpdateSet M k i := by
  unfold phiCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h i j hj
    exact h (Finset.mem_univ i) ⟨j, hj⟩
  · intro h i _ ⟨j, hj⟩
    exact h i j hj

/-- `Φ(M_G, G_k) = N - 1` iff every remaining vertex has a non-empty `need_update_list[i]`. -/
theorem phiCount_eq_card_sub_one_iff (M : Matrix V V (MinTropical R)) (k : V) :
    phiCount M k = Fintype.card V - 1 ↔
      ∀ i : {v : V // v ≠ k}, (needUpdateSet M k i).Nonempty := by
  unfold phiCount
  have hcard : Fintype.card {v : V // v ≠ k} = Fintype.card V - 1 :=
    Fintype.card_subtype_compl (fun v ↦ v = k)
  rw [← hcard]
  constructor
  · intro h i
    have heq :
        (Finset.univ.filter fun x : {v : V // v ≠ k} ↦ (needUpdateSet M k x).Nonempty) =
          Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by simpa using h.ge)
    have hmem :
        i ∈ Finset.univ.filter fun x : {v : V // v ≠ k} ↦ (needUpdateSet M k x).Nonempty := by
      rw [heq]; exact Finset.mem_univ i
    exact (Finset.mem_filter.mp hmem).2
  · intro h
    have heq :
        (Finset.univ.filter fun x : {v : V // v ≠ k} ↦ (needUpdateSet M k x).Nonempty) =
          Finset.univ :=
      Finset.filter_eq_self.mpr (fun i _ ↦ h i)
    rw [heq, Finset.card_univ]

/-- **Definition 1** (`\label{def:cost_defi}`, `main.tex:487-497`),
computable rational form:
`C(G, M_G, G_k) = Φ(M_G, G_k) / (N - 1)`. -/
def removeNodeCost (M : Matrix V V (MinTropical R)) (k : V) : ℚ :=
  (phiCount M k : ℚ) / ((Fintype.card V - 1 : ℕ) : ℚ)

/-- If `Φ(M_G, G_k) = 0`, then `C(G, M_G, G_k) = 0`. -/
theorem removeNodeCost_eq_zero_of_phiCount_eq_zero {M : Matrix V V (MinTropical R)} {k : V}
    (h : phiCount M k = 0) :
    removeNodeCost M k = 0 := by
  simp [removeNodeCost, h]

/-- If `1 < N` and `Φ(M_G, G_k) = N - 1`, then `C(G, M_G, G_k) = 1`. -/
theorem removeNodeCost_eq_one_of_phiCount_eq {M : Matrix V V (MinTropical R)} {k : V}
    (hcard : 1 < Fintype.card V) (h : phiCount M k = Fintype.card V - 1) :
    removeNodeCost M k = 1 := by
  unfold removeNodeCost
  rw [h]
  have hne : ((Fintype.card V - 1 : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast (show Fintype.card V - 1 ≠ 0 by omega)
  exact div_self hne

/-- **Definition 1** (`\label{def:cost_defi}`, `main.tex:487-497`),
real-valued form:
`C(G, M_G, G_k) = Φ(M_G, G_k) / (N - 1) ∈ [0, 1]`. -/
noncomputable def removeNodeCostReal (M : Matrix V V (MinTropical R)) (k : V) : ℝ :=
  (phiCount M k : ℝ) / ((Fintype.card V - 1 : ℕ) : ℝ)

theorem removeNodeCostReal_eq_cast (M : Matrix V V (MinTropical R)) (k : V) :
    removeNodeCostReal M k = (removeNodeCost M k : ℝ) := by
  simp [removeNodeCostReal, removeNodeCost]

/-- The rational removal cost lies in `[0, 1]` for every graph with `N ≥ 2` vertices
(Definition 1, `main.tex:495`). -/
theorem removeNodeCost_mem_Icc (M : Matrix V V (MinTropical R)) (k : V)
    (hcard : 1 < Fintype.card V) :
    removeNodeCost M k ∈ Set.Icc (0 : ℚ) 1 := by
  have hpos : (0 : ℚ) < ((Fintype.card V - 1 : ℕ) : ℚ) := by
    exact_mod_cast Nat.sub_pos_of_lt hcard
  have hle : (phiCount M k : ℚ) ≤ ((Fintype.card V - 1 : ℕ) : ℚ) := by
    exact_mod_cast phiCount_le M k
  refine ⟨div_nonneg (Nat.cast_nonneg _) hpos.le, ?_⟩
  exact (div_le_one hpos).mpr hle

/-- The real removal cost `C(G, M_G, G_k)` lies in `[0, 1]` for every graph with `N ≥ 2`
vertices (Definition 1, `main.tex:495`). -/
theorem removeNodeCostReal_mem_Icc (M : Matrix V V (MinTropical R)) (k : V)
    (hcard : 1 < Fintype.card V) :
    removeNodeCostReal M k ∈ Set.Icc (0 : ℝ) 1 := by
  rw [removeNodeCostReal_eq_cast]
  have hq := removeNodeCost_mem_Icc M k hcard
  exact ⟨by exact_mod_cast hq.1, by exact_mod_cast hq.2⟩

end NeedUpdateAndCost

section Algorithm5RemoveNode

variable {R : Type*} [LinearOrderedAddCommMonoidWithTop R]

/-- Computable enumeration of `{v : Fin N // v ≠ k}` from `List.finRange N`. -/
def remainingVertsFin {N : ℕ} (k : Fin N) : List {v : Fin N // v ≠ k} :=
  (List.finRange N).filterMap fun v ↦ if h : v ≠ k then some ⟨v, h⟩ else none

theorem mem_remainingVertsFin {N : ℕ} (k : Fin N) (v : {x : Fin N // x ≠ k}) :
    v ∈ remainingVertsFin k := by
  rw [remainingVertsFin, List.mem_filterMap]
  refine ⟨v.1, List.mem_finRange v.1, ?_⟩
  simp [v.2]

/-- **Algorithm 5** (`\label{alg:APSPremove}`, `main.tex:503-539`):
Warm-start calculation of the APSP matrix `M_{G - G_k}` after removing node `k` from `G`:
- If `C(G, M_G, G_k) > δ`, falls back to Floyd–Warshall on `G - G_k` (lines 516–519).
- Otherwise, for each remaining node `i`:
  - if `|need_update_list[i]| > 1`, computes `dijkstra_one_to_all_others(G - G_k, i)` and updates
    all `j ∈ need_update_list[i]` (lines 523–527);
  - else if `|need_update_list[i]| > 0` (i.e., `= 1`), computes `dijkstra_one_to_one(G - G_k, i, j)`
    for the single affected target `j` (lines 528–530);
  - else leaves row `i` unchanged from `M` (lines 531–533). -/
def apspRemoveNode {V : Type*} [Fintype V] [DecidableEq V]
    (W M : Matrix V V (MinTropical R)) (k : V)
    (vertsRem : List {v : V // v ≠ k}) (δ : ℚ) :
    Matrix {v : V // v ≠ k} {v : V // v ≠ k} (MinTropical R) :=
  let Wrem := removeNodeGraph W k
  if removeNodeCost M k > δ then
    apspFloydWarshall vertsRem Wrem
  else
    fun i j ↦
      let upd := needUpdateSet M k i
      if j ∈ upd then
        if upd.card > 1 then
          dijkstraOneToAll Wrem vertsRem i j
        else
          dijkstraOneToOne Wrem vertsRem i j
      else
        M i.1 j.1

/-- Specialization of Algorithm 5 (`apspRemoveNode`) to `Fin N`. -/
def apspRemoveNodeFin {N : ℕ} (W M : Matrix (Fin N) (Fin N) (MinTropical R))
    (k : Fin N) (δ : ℚ) :
    Matrix {v : Fin N // v ≠ k} {v : Fin N // v ≠ k} (MinTropical R) :=
  apspRemoveNode W M k (remainingVertsFin k) δ

/-- **Correctness of Algorithm 5 (`apspRemoveNode`)**: on any graph with non-negative edge weights
and valid precomputed APSP matrix `M`, for every threshold `δ`, `apspRemoveNode` returns the
exact APSP matrix of `G - G_k`. -/
theorem isShortestDistances_apspRemoveNode {V : Type*} [Fintype V] [DecidableEq V]
    {W M : Matrix V V (MinTropical R)} {k : V} {vertsRem : List {v : V // v ≠ k}}
    (hverts : ∀ v : {v : V // v ≠ k}, v ∈ vertsRem)
    (hW : ∀ a b, 1 ≤ W a b) (hM : IsShortestDistances W M) (δ : ℚ) :
    IsShortestDistances (removeNodeGraph W k) (apspRemoveNode W M k vertsRem δ) := by
  have hWnc : NoNegCycle W := noNegCycle_of_nonneg hW
  have hWrem_nonneg : ∀ a b : {v : V // v ≠ k}, 1 ≤ removeNodeGraph W k a b :=
    fun a b ↦ by rw [removeNodeGraph_apply]; exact hW a.1 b.1
  have hWrem_nc : NoNegCycle (removeNodeGraph W k) := noNegCycle_of_nonneg hWrem_nonneg
  have hFW : IsShortestDistances (removeNodeGraph W k)
      (apspFloydWarshall vertsRem (removeNodeGraph W k)) :=
    isShortestDistances_apspFloydWarshall hWrem_nc hverts
  unfold apspRemoveNode
  dsimp only
  by_cases hcost : removeNodeCost M k > δ
  · simp only [hcost, ↓reduceIte]
    exact hFW
  · simp only [hcost, ↓reduceIte]
    suffices heq :
        (fun i j : {v : V // v ≠ k} ↦
          let upd := needUpdateSet M k i
          if j ∈ upd then
            if upd.card > 1 then dijkstraOneToAll (removeNodeGraph W k) vertsRem i j
            else dijkstraOneToOne (removeNodeGraph W k) vertsRem i j
          else M i.1 j.1) =
        apspFloydWarshall vertsRem (removeNodeGraph W k) by
      rwa [heq]
    ext i j
    dsimp only
    split_ifs with hmem hcard
    · exact dijkstraOneToAll_eq hverts hWrem_nonneg hFW i j
    · exact dijkstraOneToOne_eq hverts hWrem_nonneg hFW i j
    · exact spd_eq_of_notMem_needUpdateSet hWnc hM hFW hmem

/-- Correctness of `apspRemoveNodeFin` on `Fin N`. -/
theorem isShortestDistances_apspRemoveNodeFin {N : ℕ}
    {W M : Matrix (Fin N) (Fin N) (MinTropical R)} {k : Fin N}
    (hW : ∀ a b, 1 ≤ W a b) (hM : IsShortestDistances W M) (δ : ℚ) :
    IsShortestDistances (removeNodeGraph W k) (apspRemoveNodeFin W M k δ) :=
  isShortestDistances_apspRemoveNode (mem_remainingVertsFin k) hW hM δ

end Algorithm5RemoveNode

section Algorithm6ModifyEdge

variable {R : Type*} [LinearOrderedAddCommMonoidWithTop R]

/-- **Algorithm 6** (`\label{alg:APSPmodify}`, `main.tex:547-574`):
Warm-start calculation of the APSP matrix `M_{G'}` after modifying the directed edge `(u, v)` to
weight `w`:
1. Computes `Cost_u = C(G, M_G, u)` and `Cost_v = C(G, M_G, v)` and chooses the cheaper endpoint
   `k` (`main.tex:556-562`).
2. Computes `M_{G - G_k}` via Algorithm 5 (`apspRemoveNode`, `main.tex:564`).
3. Updates the graph to `G'` and re-inserts `k` via warm-start node addition (`apspAddNode`,
   `main.tex:567-568`). -/
def apspModifyEdge {V : Type*} [Fintype V] [DecidableEq V]
    (W M : Matrix V V (MinTropical R))
    (vertsRem : ∀ k : V, List {v : V // v ≠ k})
    (u v : V) (w : MinTropical R) (δ : ℚ) :
    Matrix V V (MinTropical R) :=
  let k : V := if removeNodeCost M u < removeNodeCost M v then u else v
  let Mrem := apspRemoveNode W M k (vertsRem k) δ
  let W' := modifyEdgeGraph W u v w
  let e := optionRemoveEquiv k
  (apspAddNode (W'.submatrix e e) Mrem).submatrix e.symm e.symm

/-- Specialization of Algorithm 6 (`apspModifyEdge`) to `Fin N`. -/
def apspModifyEdgeFin {N : ℕ} (W M : Matrix (Fin N) (Fin N) (MinTropical R))
    (u v : Fin N) (w : MinTropical R) (δ : ℚ) :
    Matrix (Fin N) (Fin N) (MinTropical R) :=
  apspModifyEdge W M remainingVertsFin u v w δ

/-- **Correctness of Algorithm 6 (`apspModifyEdge`)** for directed graphs: on any graph with
non-negative edge weights, new edge weight `1 ≤ w`, and valid precomputed APSP matrix `M`,
`apspModifyEdge` returns the exact APSP matrix of the modified graph `G'`. -/
theorem isShortestDistances_apspModifyEdge {V : Type*} [Fintype V] [DecidableEq V]
    {W M : Matrix V V (MinTropical R)}
    {vertsRem : ∀ k : V, List {v : V // v ≠ k}}
    (hverts : ∀ k (x : {v : V // v ≠ k}), x ∈ vertsRem k)
    (hW : ∀ a b, 1 ≤ W a b) (hM : IsShortestDistances W M)
    (u v : V) {w : MinTropical R} (hw : 1 ≤ w) (δ : ℚ) :
    IsShortestDistances (modifyEdgeGraph W u v w)
      (apspModifyEdge W M vertsRem u v w δ) := by
  let k : V := if removeNodeCost M u < removeNodeCost M v then u else v
  let W' := modifyEdgeGraph W u v w
  let e := optionRemoveEquiv k
  have hW'_nonneg : ∀ a b, 1 ≤ W' a b := by
    intro a b
    by_cases h : a = u ∧ b = v
    · rcases h with ⟨rfl, rfl⟩
      simpa [W'] using hw
    · simpa [W', modifyEdgeGraph_apply_ne W w h] using hW a b
  have hW'_nc : NoNegCycle W' := noNegCycle_of_nonneg hW'_nonneg
  have hrem_eq : removeNodeGraph W' k = removeNodeGraph W k := by
    by_cases hlt : removeNodeCost M u < removeNodeCost M v
    · have hk : k = u := by simp [k, hlt]
      rw [hk]
      exact removeNodeGraph_modifyEdgeGraph_left W u v w
    · have hk : k = v := by simp [k, hlt]
      rw [hk]
      exact removeNodeGraph_modifyEdgeGraph_right W u v w
  have hMrem : IsShortestDistances (removeNodeGraph W' k)
      (apspRemoveNode W M k (vertsRem k) δ) := by
    rw [hrem_eq]
    exact isShortestDistances_apspRemoveNode (hverts k) hW hM δ
  have hsub : (W'.submatrix e e).submatrix some some = removeNodeGraph W' k := by
    ext a b
    simp [e]
  have hMrem_sub : IsShortestDistances ((W'.submatrix e e).submatrix some some)
      (apspRemoveNode W M k (vertsRem k) δ) := by
    rwa [hsub]
  have hadd := isShortestDistances_apspAddNode (hW'_nc.submatrix e) hMrem_sub
  have hback := hadd.submatrix e.symm
  have hW_id : (W'.submatrix e e).submatrix e.symm e.symm = W' := by
    ext a b
    simp
  rw [hW_id] at hback
  exact hback

/-- Correctness of `apspModifyEdgeFin` on `Fin N`. -/
theorem isShortestDistances_apspModifyEdgeFin {N : ℕ}
    {W M : Matrix (Fin N) (Fin N) (MinTropical R)}
    (hW : ∀ a b, 1 ≤ W a b) (hM : IsShortestDistances W M)
    (u v : Fin N) {w : MinTropical R} (hw : 1 ≤ w) (δ : ℚ) :
    IsShortestDistances (modifyEdgeGraph W u v w) (apspModifyEdgeFin W M u v w δ) :=
  isShortestDistances_apspModifyEdge mem_remainingVertsFin hW hM u v hw δ

/-- **Algorithm 6, undirected-edge variant**: updates both directions
`(u, v)` and `(v, u)` to `w` by removing the cheaper endpoint and re-inserting it. -/
def apspModifyUndirectedEdge {V : Type*} [Fintype V] [DecidableEq V]
    (W M : Matrix V V (MinTropical R))
    (vertsRem : ∀ k : V, List {v : V // v ≠ k})
    (u v : V) (w : MinTropical R) (δ : ℚ) :
    Matrix V V (MinTropical R) :=
  let k : V := if removeNodeCost M u < removeNodeCost M v then u else v
  let Mrem := apspRemoveNode W M k (vertsRem k) δ
  let W' := modifyUndirectedEdgeGraph W u v w
  let e := optionRemoveEquiv k
  (apspAddNode (W'.submatrix e e) Mrem).submatrix e.symm e.symm

/-- Correctness of `apspModifyUndirectedEdge` for undirected edge updates. -/
theorem isShortestDistances_apspModifyUndirectedEdge {V : Type*} [Fintype V] [DecidableEq V]
    {W M : Matrix V V (MinTropical R)}
    {vertsRem : ∀ k : V, List {v : V // v ≠ k}}
    (hverts : ∀ k (x : {v : V // v ≠ k}), x ∈ vertsRem k)
    (hW : ∀ a b, 1 ≤ W a b) (hM : IsShortestDistances W M)
    (u v : V) {w : MinTropical R} (hw : 1 ≤ w) (δ : ℚ) :
    IsShortestDistances (modifyUndirectedEdgeGraph W u v w)
      (apspModifyUndirectedEdge W M vertsRem u v w δ) := by
  let k : V := if removeNodeCost M u < removeNodeCost M v then u else v
  let W' := modifyUndirectedEdgeGraph W u v w
  let e := optionRemoveEquiv k
  have hW'_nonneg : ∀ a b, 1 ≤ W' a b := by
    intro a b
    by_cases h : (a = u ∧ b = v) ∨ (a = v ∧ b = u)
    · simpa [W', modifyUndirectedEdgeGraph_apply_of_mem W w h] using hw
    · simpa [W', modifyUndirectedEdgeGraph_apply_ne W w h] using hW a b
  have hW'_nc : NoNegCycle W' := noNegCycle_of_nonneg hW'_nonneg
  have hrem_eq : removeNodeGraph W' k = removeNodeGraph W k := by
    by_cases hlt : removeNodeCost M u < removeNodeCost M v
    · have hk : k = u := by simp [k, hlt]
      rw [hk]
      exact removeNodeGraph_modifyUndirectedEdgeGraph_left W u v w
    · have hk : k = v := by simp [k, hlt]
      rw [hk]
      exact removeNodeGraph_modifyUndirectedEdgeGraph_right W u v w
  have hMrem : IsShortestDistances (removeNodeGraph W' k)
      (apspRemoveNode W M k (vertsRem k) δ) := by
    rw [hrem_eq]
    exact isShortestDistances_apspRemoveNode (hverts k) hW hM δ
  have hsub : (W'.submatrix e e).submatrix some some = removeNodeGraph W' k := by
    ext a b
    simp [e]
  have hMrem_sub : IsShortestDistances ((W'.submatrix e e).submatrix some some)
      (apspRemoveNode W M k (vertsRem k) δ) := by
    rwa [hsub]
  have hadd := isShortestDistances_apspAddNode (hW'_nc.submatrix e) hMrem_sub
  have hback := hadd.submatrix e.symm
  have hW_id : (W'.submatrix e e).submatrix e.symm e.symm = W' := by
    ext a b
    simp
  rw [hW_id] at hback
  exact hback

end Algorithm6ModifyEdge

section ComplexityBounds

variable {R : Type*} [LinearOrderedAddCommMonoidWithTop R]
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Elementary operation count model for Algorithm 5 (`main.tex:427, 501`):
`(N - 1) * (N - 2)` checks to construct `need_update_list`, plus either `(N - 1)^3` for
Floyd–Warshall when `Cost > δ`, or `Φ(M, k) * (N - 1)^2` for one dense Dijkstra call per
non-empty entry of `need_update_list`. -/
def apspRemoveNodeWork (M : Matrix V V (MinTropical R)) (k : V) (δ : ℚ) : ℕ :=
  let m := Fintype.card V - 1
  m * (m - 1) + if removeNodeCost M k > δ then m ^ 3 else phiCount M k * m ^ 2

/-- **Best-case `O(n^2)` complexity of Algorithm 5** (`main.tex:501`):
when `need_update_list` is empty (`Φ(M, k) = 0`) and `0 ≤ δ`, no Dijkstra or Floyd–Warshall
recomputation is executed, so total work is `(N - 1)(N - 2) ≤ N^2`. -/
theorem apspRemoveNodeWork_best_case {M : Matrix V V (MinTropical R)} {k : V} {δ : ℚ}
    (hphi : phiCount M k = 0) (hδ : 0 ≤ δ) :
    apspRemoveNodeWork M k δ = (Fintype.card V - 1) * (Fintype.card V - 2) := by
  have hcost : removeNodeCost M k = 0 := by
    simp [removeNodeCost, hphi]
  have hnot : ¬ (removeNodeCost M k > δ) := by
    rw [hcost]
    exact not_lt_of_ge hδ
  simp only [apspRemoveNodeWork, hnot, ↓reduceIte, hphi, zero_mul, add_zero]
  rfl

/-- When `removeNodeCost M k > δ`, Algorithm 5 falls back to Floyd–Warshall with exact work
`(N - 1)(N - 2) + (N - 1)^3`. -/
theorem apspRemoveNodeWork_of_gt {M : Matrix V V (MinTropical R)} {k : V} {δ : ℚ}
    (hgt : removeNodeCost M k > δ) :
    apspRemoveNodeWork M k δ =
      (Fintype.card V - 1) * (Fintype.card V - 2) + (Fintype.card V - 1) ^ 3 := by
  simp only [apspRemoveNodeWork, hgt, ↓reduceIte]
  rfl

/-- **Worst-case `O(n^3)` complexity of Algorithm 5** (`main.tex:501`):
for every graph, removed node `k`, and threshold `δ`,
`apspRemoveNodeWork M k δ ≤ (N - 1)(N - 2) + (N - 1)^3`. -/
theorem apspRemoveNodeWork_le_cubic (M : Matrix V V (MinTropical R)) (k : V) (δ : ℚ) :
    apspRemoveNodeWork M k δ ≤
      (Fintype.card V - 1) * (Fintype.card V - 2) + (Fintype.card V - 1) ^ 3 := by
  unfold apspRemoveNodeWork
  dsimp only
  have hsub : Fintype.card V - 1 - 1 = Fintype.card V - 2 := by omega
  rw [hsub]
  split_ifs
  · exact le_rfl
  · have hphi : phiCount M k ≤ Fintype.card V - 1 := phiCount_le M k
    have hmul : phiCount M k * (Fintype.card V - 1) ^ 2 ≤ (Fintype.card V - 1) ^ 3 := by
      calc
        phiCount M k * (Fintype.card V - 1) ^ 2
            ≤ (Fintype.card V - 1) * (Fintype.card V - 1) ^ 2 :=
              Nat.mul_le_mul_right _ hphi
        _ = (Fintype.card V - 1) ^ 3 := by ring
    exact Nat.add_le_add_left hmul _

/-- Elementary operation count model for Algorithm 6 (`main.tex:544`):
evaluating removal costs of both endpoints `u, v` (`2(N - 1)(N - 2)`), running Algorithm 5 on the
cheaper endpoint `k`, and re-inserting `k` via `apspAddNode` (`3(N - 1)^2` tropical ops). -/
def apspModifyEdgeWork (M : Matrix V V (MinTropical R)) (u v : V) (δ : ℚ) : ℕ :=
  let m := Fintype.card V - 1
  let k := if removeNodeCost M u < removeNodeCost M v then u else v
  2 * (m * (m - 1)) + apspRemoveNodeWork M k δ + 3 * m ^ 2

/-- **Best-case `O(n^2)` complexity of Algorithm 6** (`main.tex:544`):
whenever at least one endpoint of the modified edge has empty `need_update_list` and `0 ≤ δ`,
Algorithm 6 chooses a zero-cost endpoint and runs in strictly quadratic work
`3(N - 1)(N - 2) + 3(N - 1)^2`. -/
theorem apspModifyEdgeWork_best_case {M : Matrix V V (MinTropical R)} {u v : V} {δ : ℚ}
    (hcard : 1 < Fintype.card V) (hphi : phiCount M u = 0 ∨ phiCount M v = 0) (hδ : 0 ≤ δ) :
    apspModifyEdgeWork M u v δ =
      3 * ((Fintype.card V - 1) * (Fintype.card V - 2)) + 3 * (Fintype.card V - 1) ^ 2 := by
  let k := if removeNodeCost M u < removeNodeCost M v then u else v
  have hk_phi : phiCount M k = 0 := by
    have hcu_nn : 0 ≤ removeNodeCost M u := (removeNodeCost_mem_Icc M u hcard).1
    have hcv_nn : 0 ≤ removeNodeCost M v := (removeNodeCost_mem_Icc M v hcard).1
    have hpos : (0 : ℚ) < ((Fintype.card V - 1 : ℕ) : ℚ) := by
      exact_mod_cast Nat.sub_pos_of_lt hcard
    by_cases hlt : removeNodeCost M u < removeNodeCost M v
    · have hk : k = u := by simp [k, hlt]
      rw [hk]
      rcases hphi with hu | hv
      · exact hu
      · exfalso
        have hcv0 : removeNodeCost M v = 0 := by simp [removeNodeCost, hv]
        linarith
    · have hk : k = v := by simp [k, hlt]
      rw [hk]
      rcases hphi with hu | hv
      · have hcu0 : removeNodeCost M u = 0 := by simp [removeNodeCost, hu]
        have hcv0 : removeNodeCost M v = 0 := le_antisymm (by linarith) hcv_nn
        have hcast0 : (phiCount M v : ℚ) = 0 := by
          have hdiv := hcv0
          unfold removeNodeCost at hdiv
          exact (div_eq_zero_iff.mp hdiv).resolve_right (ne_of_gt hpos)
        exact_mod_cast hcast0
      · exact hv
  have hrem := apspRemoveNodeWork_best_case hk_phi hδ
  change 2 * ((Fintype.card V - 1) * (Fintype.card V - 1 - 1)) + apspRemoveNodeWork M k δ +
      3 * (Fintype.card V - 1) ^ 2 = _
  rw [hrem]
  have hsub : Fintype.card V - 1 - 1 = Fintype.card V - 2 := by omega
  rw [hsub]
  ring

/-- **Worst-case `O(n^3)` complexity of Algorithm 6** (`main.tex:544`):
for every graph, edge `(u, v)`, and threshold `δ`,
`apspModifyEdgeWork M u v δ ≤ 3(N - 1)(N - 2) + 3(N - 1)^2 + (N - 1)^3`. -/
theorem apspModifyEdgeWork_le_cubic (M : Matrix V V (MinTropical R)) (u v : V) (δ : ℚ) :
    apspModifyEdgeWork M u v δ ≤
      3 * ((Fintype.card V - 1) * (Fintype.card V - 2)) + 3 * (Fintype.card V - 1) ^ 2 +
        (Fintype.card V - 1) ^ 3 := by
  let k := if removeNodeCost M u < removeNodeCost M v then u else v
  have hrem := apspRemoveNodeWork_le_cubic M k δ
  change 2 * ((Fintype.card V - 1) * (Fintype.card V - 1 - 1)) + apspRemoveNodeWork M k δ +
      3 * (Fintype.card V - 1) ^ 2 ≤ _
  have hsub : Fintype.card V - 1 - 1 = Fintype.card V - 2 := by omega
  rw [hsub]
  omega

end ComplexityBounds

end Papers.arxiv_2412_15122
