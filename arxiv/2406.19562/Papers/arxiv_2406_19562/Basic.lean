module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chassidy Bozeman, Christine Cheng, Pamela
   E. Harris, Stephen Lasinis, Shanise Walker, "The Pinnacle Sets of a Graph", arXiv:2406.19562,
   https://arxiv.org/abs/2406.19562v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_19562.Defs
public import PaperLib.Combinatorics.SimpleGraph.GeneralizedPetersen.Basic
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Data.List.TFAE

import Mathlib.Tactic.IntervalCases
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Pinnacle Sets of Graphs: Basic Characterizations, Examples, and Edge Deletion

This module formalizes the Section 1–2 examples and characterization theorems together with the
Section 6 edge-deletion lemma from Bozeman, Cheng, Harris, Lasinis, and Walker, *The Pinnacle
Sets of a Graph* (`arXiv:2406.19562`), under standard Lean axioms:

1. **Introductory graph-labeling examples**: the 5-vertex graph `exampleFig1Graph` with the two
   labelings `lam1` (pinnacle set `{4, 5}`) and `lam2` (pinnacle set `{5}`).
2. **Realizing arbitrary pinnacle sets (`constructPathForestGraph`,
   `constructTreeFromPinnacleSet`)**: every nonempty finite subset `S ⊆ [1, n]` with maximum `n`
   is a pinnacle set of an acyclic path-forest graph on `n` vertices; when `1 ∉ S ∨ S.card = 1`,
   `S` is realized by a tree; when `1 ∈ S` and `2 ≤ S.card`, no connected graph has `S` as a
   pinnacle set; plus concrete witnesses for `{1, 5, 6, 8}` and `{3, 5, 9}`.
3. **Petersen graph basic-labeling witness**: the explicit vertex labeling `lamFig3` and embedding
   `fFig3` of `SimpleGraph.generalizedPetersenGraph 5 2` witnessing `IsBasicLabeling` and pinnacle
   set `{8, 9, 10}`.
4. **Size-`k` pinnacle set characterizations (`bigthm1_tfae`, `bigthmcor_tfae`,
   `exists_isPinnacleSet_card_eq_card_connectedComponent`,
   `card_connectedComponent_le_card_of_isPinnacleSet`)**: equivalence between having a size-`k`
   pinnacle set, realizing `topPinnacleSet (Fintype.card V) k`, and having a size-`k` dominating
   independent set (or any size-`k` independent set when connected), together with the minimum
   pinnacle-set size equal to the number of connected components.
5. **Single-edge deletion bounds (`pinnacleSet_subset_deleteEdges_singleton`,
   `pinnacleSet_deleteEdges_card_bounds`, `exists_isPinnacleSet_deleteEdges_card_bounds`)**:
   deleting one edge preserves all existing pinnacles and creates at most one new pinnacle.

## Main declarations

- `Papers.arxiv_2406_19562.exampleFig1Graph`, `Papers.arxiv_2406_19562.lam1`,
  `Papers.arxiv_2406_19562.lam2`, `Papers.arxiv_2406_19562.pinnacleSet_exampleFig1Graph_lam1`,
  `Papers.arxiv_2406_19562.pinnacleSet_exampleFig1Graph_lam2`
- `Papers.arxiv_2406_19562.finIdLabeling`,
  `Papers.arxiv_2406_19562.constructPathForestGraph`,
  `Papers.arxiv_2406_19562.exists_graph_isPinnacleSet`,
  `Papers.arxiv_2406_19562.constructTreeFromPinnacleSet`,
  `Papers.arxiv_2406_19562.exists_isTree_isPinnacleSet`,
  `Papers.arxiv_2406_19562.not_connected_of_one_mem_isPinnacleSet`,
  `Papers.arxiv_2406_19562.construct_graph_from_pinnacleSet`
- `Papers.arxiv_2406_19562.exampleFig2LeftGraph`,
  `Papers.arxiv_2406_19562.exampleFig2RightGraph`
- `Papers.arxiv_2406_19562.lamFig3`, `Papers.arxiv_2406_19562.fFig3`,
  `Papers.arxiv_2406_19562.isBasicLabeling_fig3`,
  `Papers.arxiv_2406_19562.pinnacleSet_generalizedPetersenGraph_lamFig3`
- `Papers.arxiv_2406_19562.bigthm1_tfae`,
  `Papers.arxiv_2406_19562.exists_isPinnacleSet_card_iff_top`,
  `Papers.arxiv_2406_19562.exists_isPinnacleSet_card_iff_indep_reachable`,
  `Papers.arxiv_2406_19562.isPinnacleSet_top_iff_indep_reachable`
- `Papers.arxiv_2406_19562.bigthmcor_tfae`,
  `Papers.arxiv_2406_19562.exists_isPinnacleSet_card_iff_indep_of_connected`,
  `Papers.arxiv_2406_19562.isPinnacleSet_top_iff_indep_of_connected`
- `Papers.arxiv_2406_19562.exists_isPinnacleSet_card_eq_card_connectedComponent`,
  `Papers.arxiv_2406_19562.card_connectedComponent_le_card_of_isPinnacleSet`
- `Papers.arxiv_2406_19562.pinnacleSet_subset_deleteEdges_singleton`,
  `Papers.arxiv_2406_19562.pinnacleSet_deleteEdges_card_bounds`,
  `Papers.arxiv_2406_19562.exists_isPinnacleSet_deleteEdges_card_bounds`

## Source correspondence

Corresponds to `mainarxiv.tex` (`arXiv:2406.19562v1`):
- Section 1, Figure `fig:pin example on graph` (lines 192–221): `exampleFig1Graph`, `lam1`,
  `lam2`, `pinnacleSet_exampleFig1Graph_lam1`, `pinnacleSet_exampleFig1Graph_lam2`.
- Section 2, Figure `fig:enter-label` and Theorem `thm:Construct graphs from pinnacle set`
  (lines 249–304): `constructPathForestGraph`, `exists_graph_isPinnacleSet`,
  `constructTreeFromPinnacleSet`, `exists_isTree_isPinnacleSet`,
  `not_connected_of_one_mem_isPinnacleSet`, `construct_graph_from_pinnacleSet`,
  `exampleFig2LeftGraph`, `exampleFig2RightGraph`.
- Section 2, Figure `basiclabelingexample` (lines 329, 350–378): `lamFig3`, `fFig3`,
  `isBasicLabeling_fig3`, `pinnacleSet_generalizedPetersenGraph_lamFig3`.
- Section 2, Theorem `bigthm1`, Corollary `bigthmcor`, and Corollary `bigthmcor2`
  (lines 383–441): `bigthm1_tfae`, `bigthmcor_tfae`,
  `exists_isPinnacleSet_card_eq_card_connectedComponent`,
  `card_connectedComponent_le_card_of_isPinnacleSet`.
- Section 6, Edge-deletion lemma (lines 2086–2094):
  `pinnacleSet_subset_deleteEdges_singleton`, `pinnacleSet_deleteEdges_card_bounds`,
  `exists_isPinnacleSet_deleteEdges_card_bounds`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_19562

/-! ### 1. Introductory 5-Vertex Graph Examples -/

section Fig1Examples

/-- The 5-vertex simple graph with edges `{s(0,1), s(1,2), s(2,4), s(4,3), s(3,1), s(1,4)}`. -/
def exampleFig1Graph : SimpleGraph (Fin 5) :=
  SimpleGraph.fromEdgeSet {s(0, 1), s(1, 2), s(2, 4), s(4, 3), s(3, 1), s(1, 4)}

theorem exampleFig1Graph_adj_iff (u v : Fin 5) :
    exampleFig1Graph.Adj u v ↔
      u ≠ v ∧ (s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 4) ∨
        s(u, v) = s(4, 3) ∨ s(u, v) = s(3, 1) ∨ s(u, v) = s(1, 4)) := by
  simp [exampleFig1Graph, and_comm]

instance instDecidableRelExampleFig1GraphAdj : DecidableRel exampleFig1Graph.Adj := fun u v ↦
  decidable_of_iff _ (exampleFig1Graph_adj_iff u v).symm

/-- First vertex labeling `[5, 2, 3, 1, 4]` on `exampleFig1Graph`. -/
def lam1 : VertexLabeling (Fin 5) where
  toFun := fun
    | 0 => 4
    | 1 => 1
    | 2 => 2
    | 3 => 0
    | 4 => 3
  invFun := fun
    | 0 => 3
    | 1 => 1
    | 2 => 2
    | 3 => 4
    | 4 => 0
  left_inv := by intro x; fin_cases x <;> rfl
  right_inv := by intro x; fin_cases x <;> rfl

/-- Second vertex labeling `[1, 3, 5, 2, 4]` on `exampleFig1Graph`. -/
def lam2 : VertexLabeling (Fin 5) where
  toFun := fun
    | 0 => 0
    | 1 => 2
    | 2 => 4
    | 3 => 1
    | 4 => 3
  invFun := fun
    | 0 => 0
    | 1 => 3
    | 2 => 1
    | 3 => 4
    | 4 => 2
  left_inv := by intro x; fin_cases x <;> rfl
  right_inv := by intro x; fin_cases x <;> rfl

private lemma labelVal_lam1_eq (v : Fin 5) :
    labelVal lam1 v = match v.1 with
      | 0 => 5
      | 1 => 2
      | 2 => 3
      | 3 => 1
      | _ => 4 := by
  fin_cases v <;> · rw [labelVal_def]; rfl

private lemma labelVal_lam2_eq (v : Fin 5) :
    labelVal lam2 v = match v.1 with
      | 0 => 1
      | 1 => 3
      | 2 => 5
      | 3 => 2
      | _ => 4 := by
  fin_cases v <;> · rw [labelVal_def]; rfl

private lemma isPinnacle_exampleFig1Graph_lam1_iff (v : Fin 5) :
    IsPinnacle exampleFig1Graph lam1 v ↔ v = 0 ∨ v = 4 := by
  rw [isPinnacle_def]
  fin_cases v
  · refine ⟨fun _ ↦ Or.inl rfl, fun _ w hw ↦ ?_⟩
    rw [labelVal_lam1_eq, labelVal_lam1_eq]
    fin_cases w <;> simp_all [exampleFig1Graph_adj_iff]
  · refine ⟨fun h ↦ ?_, fun h ↦ by rcases h with h | h <;> exact absurd h (by decide)⟩
    have hlt := h 0 (by decide)
    simp [labelVal_lam1_eq] at hlt
  · refine ⟨fun h ↦ ?_, fun h ↦ by rcases h with h | h <;> exact absurd h (by decide)⟩
    have hlt := h 4 (by decide)
    simp [labelVal_lam1_eq] at hlt
  · refine ⟨fun h ↦ ?_, fun h ↦ by rcases h with h | h <;> exact absurd h (by decide)⟩
    have hlt := h 1 (by decide)
    simp [labelVal_lam1_eq] at hlt
  · refine ⟨fun _ ↦ Or.inr rfl, fun _ w hw ↦ ?_⟩
    rw [labelVal_lam1_eq, labelVal_lam1_eq]
    fin_cases w <;> simp_all [exampleFig1Graph_adj_iff]

private lemma isPinnacle_exampleFig1Graph_lam2_iff (v : Fin 5) :
    IsPinnacle exampleFig1Graph lam2 v ↔ v = 2 := by
  rw [isPinnacle_def]
  fin_cases v
  · refine ⟨fun h ↦ ?_, fun h ↦ absurd h (by decide)⟩
    have hlt := h 1 (by decide)
    simp [labelVal_lam2_eq] at hlt
  · refine ⟨fun h ↦ ?_, fun h ↦ absurd h (by decide)⟩
    have hlt := h 2 (by decide)
    simp [labelVal_lam2_eq] at hlt
  · refine ⟨fun _ ↦ rfl, fun _ w hw ↦ ?_⟩
    rw [labelVal_lam2_eq, labelVal_lam2_eq]
    fin_cases w <;> simp_all [exampleFig1Graph_adj_iff]
  · refine ⟨fun h ↦ ?_, fun h ↦ absurd h (by decide)⟩
    have hlt := h 1 (by decide)
    simp [labelVal_lam2_eq] at hlt
  · refine ⟨fun h ↦ ?_, fun h ↦ absurd h (by decide)⟩
    have hlt := h 2 (by decide)
    simp [labelVal_lam2_eq] at hlt

/-- The first labeling `lam1` on `exampleFig1Graph` has pinnacle set `{4, 5}`. -/
theorem pinnacleSet_exampleFig1Graph_lam1 :
    pinnacleSet exampleFig1Graph lam1 = {4, 5} := by
  ext k
  rw [mem_pinnacleSet_iff]
  simp only [isPinnacle_exampleFig1Graph_lam1_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨v, rfl, rfl | rfl⟩
    · rw [labelVal_lam1_eq]; decide
    · rw [labelVal_lam1_eq]; decide
  · rintro (rfl | rfl)
    · exact ⟨4, by rw [labelVal_lam1_eq]; rfl, Or.inr rfl⟩
    · exact ⟨0, by rw [labelVal_lam1_eq]; rfl, Or.inl rfl⟩

/-- The second labeling `lam2` on `exampleFig1Graph` has pinnacle set `{5}`. -/
theorem pinnacleSet_exampleFig1Graph_lam2 :
    pinnacleSet exampleFig1Graph lam2 = {5} := by
  ext k
  rw [mem_pinnacleSet_iff]
  simp only [isPinnacle_exampleFig1Graph_lam2_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨v, rfl, rfl⟩
    rw [labelVal_lam2_eq]
    rfl
  · rintro rfl
    exact ⟨2, by rw [labelVal_lam2_eq]; rfl, rfl⟩

end Fig1Examples

/-! ### 2. Constructing Graphs and Trees from a Prescribed Pinnacle Set -/

section ConstructFromPinnacleSet

/-- The canonical identity vertex labeling on `Fin n` assigning vertex `v` label `v.1 + 1`. -/
def finIdLabeling (n : ℕ) : VertexLabeling (Fin n) where
  toFun := Fin.cast (Fintype.card_fin n).symm
  invFun := Fin.cast (Fintype.card_fin n)
  left_inv v := by ext; rfl
  right_inv j := by ext; rfl

@[simp]
theorem labelVal_finIdLabeling (n : ℕ) (v : Fin n) :
    labelVal (finIdLabeling n) v = v.1 + 1 := rfl

/-- Path-forest graph on `Fin n` realizing a prescribed pinnacle set `S`: vertices `u` and `v`
with consecutive 1-based labels `u.1 + 1` and `u.1 + 2` are joined precisely when the smaller
label is not in `S`. -/
def constructPathForestGraph (S : Finset ℕ) (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := (u.1 + 1 = v.1 ∧ u.1 + 1 ∉ S) ∨ (v.1 + 1 = u.1 ∧ v.1 + 1 ∉ S)
  symm := ⟨by
    intro u v h
    rcases h with h | h
    · exact Or.inr h
    · exact Or.inl h⟩
  loopless := ⟨by
    intro v h
    rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> omega⟩

theorem constructPathForestGraph_adj_iff (S : Finset ℕ) (n : ℕ) (u v : Fin n) :
    (constructPathForestGraph S n).Adj u v ↔
      (u.1 + 1 = v.1 ∧ u.1 + 1 ∉ S) ∨ (v.1 + 1 = u.1 ∧ v.1 + 1 ∉ S) :=
  Iff.rfl

instance instDecidableRelConstructPathForestGraphAdj (S : Finset ℕ) (n : ℕ) :
    DecidableRel (constructPathForestGraph S n).Adj := fun u v ↦
  decidable_of_iff _ (constructPathForestGraph_adj_iff S n u v).symm

/-- `constructPathForestGraph S n` is acyclic for any `S` and `n`. -/
theorem isAcyclic_constructPathForestGraph (S : Finset ℕ) (n : ℕ) :
    (constructPathForestGraph S n).IsAcyclic := by
  refine SimpleGraph.isAcyclic_of_forall_adj_le_eq (fun v : Fin n ↦ v.1) ?_
  intro v u w hvu hvw hu hv
  rw [constructPathForestGraph_adj_iff] at hvu hvw
  rcases hvu with ⟨_, _⟩ | ⟨_, _⟩
  · omega
  · rcases hvw with ⟨_, _⟩ | ⟨_, _⟩
    · omega
    · ext; omega

/-- Under the identity labeling `finIdLabeling n`, the pinnacle set of
`constructPathForestGraph S n` equals `S` whenever `S ⊆ [1, n]` and `n ∈ S`. -/
theorem pinnacleSet_constructPathForestGraph {S : Finset ℕ} {n : ℕ}
    (hne : S.Nonempty) (hpos : ∀ s ∈ S, 1 ≤ s) (hmax : S.max' hne = n) :
    pinnacleSet (constructPathForestGraph S n) (finIdLabeling n) = S := by
  have hn_mem : n ∈ S := hmax ▸ Finset.max'_mem S hne
  have hle_n : ∀ s ∈ S, s ≤ n := fun s hs ↦ hmax ▸ Finset.le_max' S s hs
  have hpinn_iff : ∀ v : Fin n,
      IsPinnacle (constructPathForestGraph S n) (finIdLabeling n) v ↔ v.1 + 1 ∈ S := by
    intro v
    rw [isPinnacle_def]
    constructor
    · intro hv
      by_contra hv_not
      have hne_n : v.1 + 1 ≠ n := by
        intro heq
        rw [heq] at hv_not
        exact hv_not hn_mem
      have hlt : v.1 + 1 < n := Nat.lt_of_le_of_ne v.isLt hne_n
      let w : Fin n := ⟨v.1 + 1, hlt⟩
      have hadj : (constructPathForestGraph S n).Adj v w :=
        (constructPathForestGraph_adj_iff S n v w).mpr (Or.inl ⟨rfl, hv_not⟩)
      have hlt_lab := hv w hadj
      rw [labelVal_finIdLabeling, labelVal_finIdLabeling] at hlt_lab
      change v.1 + 1 + 1 < v.1 + 1 at hlt_lab
      omega
    · intro hvS w hadj
      rw [constructPathForestGraph_adj_iff] at hadj
      rcases hadj with ⟨_, hnot⟩ | ⟨hw, _⟩
      · exact absurd hvS hnot
      · rw [labelVal_finIdLabeling, labelVal_finIdLabeling]
        omega
  ext k
  rw [mem_pinnacleSet_iff]
  constructor
  · rintro ⟨v, hk, hv⟩
    rw [labelVal_finIdLabeling] at hk
    rw [← hk]
    exact (hpinn_iff v).mp hv
  · intro hkS
    have hk1 : 1 ≤ k := hpos k hkS
    have hkn : k ≤ n := hle_n k hkS
    refine ⟨⟨k - 1, by omega⟩, ?_,
      (hpinn_iff ⟨k - 1, by omega⟩).mpr (by simpa [Nat.sub_add_cancel hk1] using hkS)⟩
    rw [labelVal_finIdLabeling]
    dsimp
    omega

/-- Every nonempty finite set `S` of positive integers with maximum `n` is the pinnacle set of an
acyclic graph on `Fin n`. -/
theorem exists_graph_isPinnacleSet {S : Finset ℕ} {n : ℕ} (hne : S.Nonempty)
    (hpos : ∀ s ∈ S, 1 ≤ s) (hmax : S.max' hne = n) :
    ∃ G : SimpleGraph (Fin n), G.IsAcyclic ∧ IsPinnacleSet G S := by
  refine ⟨constructPathForestGraph S n, isAcyclic_constructPathForestGraph S n, ?_⟩
  rw [isPinnacleSet_def]
  exact ⟨finIdLabeling n, pinnacleSet_constructPathForestGraph hne hpos hmax⟩

/-- Double-star tree on `Fin n` (`2 ≤ n`) realizing a pinnacle set `S` with `1 ∉ S` and `n ∈ S`:
vertex `⟨0, _⟩` (label `1`) is adjacent to `⟨n - 1, _⟩` (label `n`), vertices with
`v.1 + 1 ∈ S` (excluding `0` and `n - 1`) attach as leaves to `⟨0, _⟩`, and remaining vertices
attach as leaves to `⟨n - 1, _⟩`. -/
def constructTreeFromPinnacleSet (S : Finset ℕ) {n : ℕ} (hn : 2 ≤ n) : SimpleGraph (Fin n) where
  Adj u v :=
    let z : Fin n := ⟨0, by omega⟩
    let r : Fin n := ⟨n - 1, by omega⟩
    (u = z ∧ v = r) ∨ (u = r ∧ v = z) ∨
    (u = z ∧ v ≠ z ∧ v ≠ r ∧ v.1 + 1 ∈ S) ∨ (v = z ∧ u ≠ z ∧ u ≠ r ∧ u.1 + 1 ∈ S) ∨
    (u = r ∧ v ≠ z ∧ v ≠ r ∧ v.1 + 1 ∉ S) ∨ (v = r ∧ u ≠ z ∧ u ≠ r ∧ u.1 + 1 ∉ S)
  symm := ⟨by
    intro u v h
    rcases h with h | h | h | h | h | h
    · exact Or.inr (Or.inl ⟨h.2, h.1⟩)
    · exact Or.inl ⟨h.2, h.1⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))⟩
  loopless := ⟨by
    intro v h
    have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := by
      intro heq
      have hval := congrArg Fin.val heq
      change 0 = n - 1 at hval
      omega
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ |
        ⟨h1, _, h3, _⟩ | ⟨h1, _, h3, _⟩
    · exact hne (h1.symm.trans h2)
    · exact hne (h2.symm.trans h1)
    · exact h2 h1
    · exact h2 h1
    · exact h3 h1
    · exact h3 h1⟩

theorem constructTreeFromPinnacleSet_adj_iff (S : Finset ℕ) {n : ℕ} (hn : 2 ≤ n)
    (u v : Fin n) :
    (constructTreeFromPinnacleSet S hn).Adj u v ↔
      let z : Fin n := ⟨0, by omega⟩
      let r : Fin n := ⟨n - 1, by omega⟩
      (u = z ∧ v = r) ∨ (u = r ∧ v = z) ∨
      (u = z ∧ v ≠ z ∧ v ≠ r ∧ v.1 + 1 ∈ S) ∨ (v = z ∧ u ≠ z ∧ u ≠ r ∧ u.1 + 1 ∈ S) ∨
      (u = r ∧ v ≠ z ∧ v ≠ r ∧ v.1 + 1 ∉ S) ∨ (v = r ∧ u ≠ z ∧ u ≠ r ∧ u.1 + 1 ∉ S) :=
  Iff.rfl

instance instDecidableRelConstructTreeFromPinnacleSetAdj (S : Finset ℕ) {n : ℕ} (hn : 2 ≤ n) :
    DecidableRel (constructTreeFromPinnacleSet S hn).Adj := fun u v ↦
  decidable_of_iff _ (constructTreeFromPinnacleSet_adj_iff S hn u v).symm

/-- `constructTreeFromPinnacleSet S hn` is a tree for any `S` and `2 ≤ n`. -/
theorem isTree_constructTreeFromPinnacleSet (S : Finset ℕ) {n : ℕ} (hn : 2 ≤ n) :
    (constructTreeFromPinnacleSet S hn).IsTree := by
  let z : Fin n := ⟨0, by omega⟩
  let r : Fin n := ⟨n - 1, by omega⟩
  have hzr : z ≠ r := by
    intro heq
    have hval := congrArg Fin.val heq
    change 0 = n - 1 at hval
    omega
  have hadjzr : (constructTreeFromPinnacleSet S hn).Adj z r :=
    (constructTreeFromPinnacleSet_adj_iff S hn z r).mpr (Or.inl ⟨rfl, rfl⟩)
  refine ⟨?_, ?_⟩
  · rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨z, fun v ↦ ?_⟩
    by_cases hvz : v = z
    · subst hvz; exact .refl z
    · by_cases hvr : v = r
      · subst hvr; exact hadjzr.reachable
      · by_cases hvS : v.1 + 1 ∈ S
        · exact ((constructTreeFromPinnacleSet_adj_iff S hn z v).mpr
            (Or.inr (Or.inr (Or.inl ⟨rfl, hvz, hvr, hvS⟩)))).reachable
        · exact hadjzr.reachable.trans ((constructTreeFromPinnacleSet_adj_iff S hn r v).mpr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hvz, hvr, hvS⟩)))))).reachable
  · refine SimpleGraph.isAcyclic_of_forall_adj_le_eq
        (fun v : Fin n ↦ if v = z ∨ v = r then (0 : ℕ) else 1) ?_
    intro v u w hvu hvw hu hv
    rw [constructTreeFromPinnacleSet_adj_iff] at hvu hvw
    by_cases hvz : v = z
    · subst hvz
      have hu_eq : u = r := by
        have hdisj : u = z ∨ u = r := by
          by_contra hnot
          split_ifs at hu <;> omega
        rcases hdisj with rfl | rfl
        · exact False.elim ((constructTreeFromPinnacleSet S hn).loopless.irrefl z hvu)
        · rfl
      have hw_eq : w = r := by
        have hdisj : w = z ∨ w = r := by
          by_contra hnot
          split_ifs at hv <;> omega
        rcases hdisj with rfl | rfl
        · exact False.elim ((constructTreeFromPinnacleSet S hn).loopless.irrefl z hvw)
        · rfl
      exact hu_eq.trans hw_eq.symm
    · by_cases hvr : v = r
      · subst hvr
        have hu_eq : u = z := by
          have hdisj : u = z ∨ u = r := by
            by_contra hnot
            split_ifs at hu <;> omega
          rcases hdisj with rfl | rfl
          · rfl
          · exact False.elim ((constructTreeFromPinnacleSet S hn).loopless.irrefl r hvu)
        have hw_eq : w = z := by
          have hdisj : w = z ∨ w = r := by
            by_contra hnot
            split_ifs at hv <;> omega
          rcases hdisj with rfl | rfl
          · rfl
          · exact False.elim ((constructTreeFromPinnacleSet S hn).loopless.irrefl r hvw)
        exact hu_eq.trans hw_eq.symm
      · rcases hvu with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨rfl, _, _, huS⟩ |
            ⟨h1, _⟩ | ⟨rfl, _, _, hu_not⟩
        · exact False.elim (hvz h1)
        · exact False.elim (hvr h1)
        · exact False.elim (hvz h1)
        · rcases hvw with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨rfl, _⟩ |
              ⟨h1, _⟩ | ⟨_, _, _, hw_not⟩
          · exact False.elim (hvz h1)
          · exact False.elim (hvr h1)
          · exact False.elim (hvz h1)
          · rfl
          · exact False.elim (hvr h1)
          · exact False.elim (hw_not huS)
        · exact False.elim (hvr h1)
        · rcases hvw with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, _, _, hwS⟩ |
              ⟨h1, _⟩ | ⟨rfl, _⟩
          · exact False.elim (hvz h1)
          · exact False.elim (hvr h1)
          · exact False.elim (hvz h1)
          · exact False.elim (hu_not hwS)
          · exact False.elim (hvr h1)
          · rfl

/-- Under `finIdLabeling n`, the tree `constructTreeFromPinnacleSet S hn` has pinnacle set `S`
whenever `1 ∉ S` and `S ⊆ [1, n]` has maximum `n` (`2 ≤ n`). -/
theorem pinnacleSet_constructTreeFromPinnacleSet {S : Finset ℕ} {n : ℕ} (hn : 2 ≤ n)
    (hne : S.Nonempty) (hpos : ∀ s ∈ S, 1 ≤ s) (hmax : S.max' hne = n) (h1 : 1 ∉ S) :
    pinnacleSet (constructTreeFromPinnacleSet S hn) (finIdLabeling n) = S := by
  let z : Fin n := ⟨0, by omega⟩
  let r : Fin n := ⟨n - 1, by omega⟩
  have hn_mem : n ∈ S := hmax ▸ Finset.max'_mem S hne
  have hle_n : ∀ s ∈ S, s ≤ n := fun s hs ↦ hmax ▸ Finset.le_max' S s hs
  have hpinn_iff : ∀ v : Fin n,
      IsPinnacle (constructTreeFromPinnacleSet S hn) (finIdLabeling n) v ↔ v.1 + 1 ∈ S := by
    intro v
    rw [isPinnacle_def]
    by_cases hvz : v = z
    · subst hvz
      have hadj : (constructTreeFromPinnacleSet S hn).Adj z r :=
        (constructTreeFromPinnacleSet_adj_iff S hn z r).mpr (Or.inl ⟨rfl, rfl⟩)
      constructor
      · intro hv
        have hlt := hv r hadj
        rw [labelVal_finIdLabeling, labelVal_finIdLabeling] at hlt
        change (n - 1) + 1 < 0 + 1 at hlt
        omega
      · intro hmem
        exact False.elim (h1 (by simpa [z] using hmem))
    · by_cases hvr : v = r
      · subst hvr
        constructor
        · intro _
          change (n - 1) + 1 ∈ S
          simpa [Nat.sub_add_cancel (by omega : 1 ≤ n)] using hn_mem
        · intro _ w hw
          have hne_w : w ≠ r := ((constructTreeFromPinnacleSet S hn).ne_of_adj hw).symm
          have hw_lt : w.1 < n - 1 := by
            have := w.isLt
            have hval_ne : w.1 ≠ n - 1 := fun heq ↦ hne_w (Fin.ext heq)
            omega
          rw [labelVal_finIdLabeling, labelVal_finIdLabeling]
          change w.1 + 1 < (n - 1) + 1
          omega
      · constructor
        · intro hv
          by_contra hv_not
          have hadj : (constructTreeFromPinnacleSet S hn).Adj v r :=
            (constructTreeFromPinnacleSet_adj_iff S hn v r).mpr
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hvz, hvr, hv_not⟩)))))
          have hlt := hv r hadj
          rw [labelVal_finIdLabeling, labelVal_finIdLabeling] at hlt
          change (n - 1) + 1 < v.1 + 1 at hlt
          omega
        · intro hvS w hw
          rw [constructTreeFromPinnacleSet_adj_iff] at hw
          have hwz : w = z := by
            rcases hw with ⟨h1', _⟩ | ⟨h1', _⟩ | ⟨h1', _⟩ | ⟨rfl, _⟩ |
                ⟨h1', _⟩ | ⟨_, _, _, hv_not⟩
            · exact False.elim (hvz h1')
            · exact False.elim (hvr h1')
            · exact False.elim (hvz h1')
            · rfl
            · exact False.elim (hvr h1')
            · exact False.elim (hv_not hvS)
          subst hwz
          have hv_pos : 0 < v.1 := Nat.pos_of_ne_zero (fun heq ↦ hvz (Fin.ext heq))
          rw [labelVal_finIdLabeling, labelVal_finIdLabeling]
          change 0 + 1 < v.1 + 1
          omega
  ext k
  rw [mem_pinnacleSet_iff]
  constructor
  · rintro ⟨v, hk, hv⟩
    rw [labelVal_finIdLabeling] at hk
    rw [← hk]
    exact (hpinn_iff v).mp hv
  · intro hkS
    have hk1 : 1 ≤ k := hpos k hkS
    have hkn : k ≤ n := hle_n k hkS
    refine ⟨⟨k - 1, by omega⟩, ?_,
      (hpinn_iff ⟨k - 1, by omega⟩).mpr (by simpa [Nat.sub_add_cancel hk1] using hkS)⟩
    rw [labelVal_finIdLabeling]
    dsimp
    omega

/-- When `1 ∉ S` or `S.card = 1`, every nonempty finite set `S ⊆ [1, n]` with maximum `n` is the
pinnacle set of a tree on `Fin n`. -/
theorem exists_isTree_isPinnacleSet {S : Finset ℕ} {n : ℕ} (hne : S.Nonempty)
    (hpos : ∀ s ∈ S, 1 ≤ s) (hmax : S.max' hne = n) (hcond : 1 ∉ S ∨ S.card = 1) :
    ∃ T : SimpleGraph (Fin n), T.IsTree ∧ IsPinnacleSet T S := by
  have hn_mem : n ∈ S := hmax ▸ Finset.max'_mem S hne
  have hn_pos : 1 ≤ n := hpos n hn_mem
  rcases Nat.eq_or_lt_of_le hn_pos with h1n | h2n
  · have hn1 : n = 1 := h1n.symm
    subst hn1
    have hS1 : S = {1} := by
      ext s
      simp only [Finset.mem_singleton]
      constructor
      · intro hs
        have hs1 := hpos s hs
        have hsn : s ≤ 1 := hmax ▸ Finset.le_max' S s hs
        omega
      · rintro rfl
        exact hn_mem
    refine ⟨(⊥ : SimpleGraph (Fin 1)), SimpleGraph.IsTree.of_subsingleton, ?_⟩
    rw [isPinnacleSet_def]
    refine ⟨finIdLabeling 1, ?_⟩
    ext k
    rw [mem_pinnacleSet_iff, hS1, Finset.mem_singleton]
    constructor
    · rintro ⟨v, rfl, _⟩
      rw [labelVal_finIdLabeling]
      omega
    · rintro rfl
      refine ⟨0, by rw [labelVal_finIdLabeling]; rfl, isPinnacle_of_no_adj _ (fun w hw ↦ hw)⟩
  · have h1 : 1 ∉ S := by
      rcases hcond with h1 | hcard
      · exact h1
      · intro h1S
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
        have h1a : 1 = a := by simpa [ha] using h1S
        have hna : n = a := by simpa [ha] using hn_mem
        omega
    refine ⟨constructTreeFromPinnacleSet S h2n, isTree_constructTreeFromPinnacleSet S h2n, ?_⟩
    rw [isPinnacleSet_def]
    exact ⟨finIdLabeling n, pinnacleSet_constructTreeFromPinnacleSet h2n hne hpos hmax h1⟩

/-- If `1 ∈ S` and `2 ≤ S.card`, then no connected graph can have `S` as a pinnacle set. -/
theorem not_connected_of_one_mem_isPinnacleSet {V : Type*} [Fintype V] {G : SimpleGraph V}
    {S : Finset ℕ} (h1 : 1 ∈ S) (hcard : 2 ≤ S.card) (hS : IsPinnacleSet G S) :
    ¬G.Connected := by
  rcases hS with ⟨lam, rfl⟩
  obtain ⟨v, hv_val, hv_pinn⟩ := mem_pinnacleSet_iff.mp h1
  obtain ⟨k, hkS, hk1⟩ := Finset.exists_mem_ne (by omega : 1 < (pinnacleSet G lam).card) 1
  obtain ⟨w, hw_val, _⟩ := mem_pinnacleSet_iff.mp hkS
  have hvw : v ≠ w := by
    intro heq
    subst heq
    exact hk1 (hw_val.symm.trans hv_val)
  intro hconn
  obtain ⟨u, hadj⟩ := (hconn v w).nonempty_neighborSet_left hvw
  have hlt := hv_pinn.lt_of_adj hadj
  have hpos := labelVal_pos lam u
  omega

/-- Combined realization theorem for arbitrary subsets `S ⊆ [1, n]` with maximum `n`:
realizability by an acyclic graph, tree realizability when `1 ∉ S ∨ S.card = 1`, and
disconnectedness whenever `1 ∈ S` and `2 ≤ S.card`. -/
theorem construct_graph_from_pinnacleSet {S : Finset ℕ} {n : ℕ} (hne : S.Nonempty)
    (hpos : ∀ s ∈ S, 1 ≤ s) (hmax : S.max' hne = n) :
    (∃ G : SimpleGraph (Fin n), G.IsAcyclic ∧ IsPinnacleSet G S) ∧
      ((1 ∉ S ∨ S.card = 1) → ∃ T : SimpleGraph (Fin n), T.IsTree ∧ IsPinnacleSet T S) ∧
      (1 ∈ S → 2 ≤ S.card → ∀ G : SimpleGraph (Fin n), IsPinnacleSet G S → ¬G.Connected) :=
  ⟨exists_graph_isPinnacleSet hne hpos hmax,
    fun hcond ↦ exists_isTree_isPinnacleSet hne hpos hmax hcond,
    fun h1 hcard _ hS ↦ not_connected_of_one_mem_isPinnacleSet h1 hcard hS⟩

/-- Concrete disconnected path-forest witness on `Fin 8` realizing `{1, 5, 6, 8}`. -/
def exampleFig2LeftGraph : SimpleGraph (Fin 8) :=
  constructPathForestGraph ({1, 5, 6, 8} : Finset ℕ) 8

private lemma fig2Left_max :
    ({1, 5, 6, 8} : Finset ℕ).max' (by simp) = 8 := by
  apply le_antisymm
  · refine Finset.max'_le _ _ _ (fun s hs ↦ ?_)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl <;> norm_num
  · exact Finset.le_max' _ _ (by simp)

theorem exampleFig2LeftGraph_isAcyclic : exampleFig2LeftGraph.IsAcyclic :=
  isAcyclic_constructPathForestGraph _ _

theorem pinnacleSet_exampleFig2LeftGraph :
    pinnacleSet exampleFig2LeftGraph (finIdLabeling 8) = {1, 5, 6, 8} :=
  pinnacleSet_constructPathForestGraph (by simp)
    (fun s hs ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl | rfl <;> norm_num)
    fig2Left_max

theorem exampleFig2LeftGraph_isPinnacleSet :
    IsPinnacleSet exampleFig2LeftGraph {1, 5, 6, 8} :=
  ⟨finIdLabeling 8, pinnacleSet_exampleFig2LeftGraph⟩

theorem exampleFig2LeftGraph_not_connected : ¬exampleFig2LeftGraph.Connected :=
  not_connected_of_one_mem_isPinnacleSet (by simp) (by decide)
    exampleFig2LeftGraph_isPinnacleSet

/-- Concrete tree witness on `Fin 9` realizing `{3, 5, 9}`. -/
def exampleFig2RightGraph : SimpleGraph (Fin 9) :=
  constructTreeFromPinnacleSet ({3, 5, 9} : Finset ℕ) (by norm_num : 2 ≤ 9)

private lemma fig2Right_max :
    ({3, 5, 9} : Finset ℕ).max' (by simp) = 9 := by
  apply le_antisymm
  · refine Finset.max'_le _ _ _ (fun s hs ↦ ?_)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl <;> norm_num
  · exact Finset.le_max' _ _ (by simp)

theorem exampleFig2RightGraph_isTree : exampleFig2RightGraph.IsTree :=
  isTree_constructTreeFromPinnacleSet _ _

theorem pinnacleSet_exampleFig2RightGraph :
    pinnacleSet exampleFig2RightGraph (finIdLabeling 9) = {3, 5, 9} :=
  pinnacleSet_constructTreeFromPinnacleSet (by norm_num : 2 ≤ 9) (by simp)
    (fun s hs ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl <;> norm_num)
    fig2Right_max
    (by decide)

theorem exampleFig2RightGraph_isPinnacleSet :
    IsPinnacleSet exampleFig2RightGraph {3, 5, 9} :=
  ⟨finIdLabeling 9, pinnacleSet_exampleFig2RightGraph⟩

end ConstructFromPinnacleSet

/-! ### 3. Basic Labeling Example on the Petersen Graph -/

section Fig3PetersenExample

private lemma fig3_card : Fintype.card (ZMod 5 ⊕ ZMod 5) = 10 := by
  rw [Fintype.card_sum, ZMod.card]

/-- The explicit vertex labeling of `GP(5, 2)` assigning outer vertices `0..4` the labels
`8, 7, 2, 10, 4` and inner vertices `0..4` the labels `6, 1, 9, 3, 5`. -/
def lamFig3 : VertexLabeling (ZMod 5 ⊕ ZMod 5) where
  toFun v := Fin.cast (by rw [Fintype.card_sum, ZMod.card] : 10 = Fintype.card (ZMod 5 ⊕ ZMod 5))
    (match v with
      | .inl 0 => 7
      | .inl 1 => 6
      | .inl 2 => 1
      | .inl 3 => 9
      | .inl 4 => 3
      | .inr 0 => 5
      | .inr 1 => 0
      | .inr 2 => 8
      | .inr 3 => 2
      | .inr 4 => 4)
  invFun j :=
    match Fin.cast (by rw [Fintype.card_sum, ZMod.card] :
        Fintype.card (ZMod 5 ⊕ ZMod 5) = 10) j with
    | 0 => .inr 1
    | 1 => .inl 2
    | 2 => .inr 3
    | 3 => .inl 4
    | 4 => .inr 4
    | 5 => .inr 0
    | 6 => .inl 1
    | 7 => .inl 0
    | 8 => .inr 2
    | 9 => .inl 3
  left_inv := by
    rintro (i | i) <;> fin_cases i <;> rfl
  right_inv := by
    intro j
    rcases j with ⟨m, hm⟩
    have hm' : m < 10 := by
      have hc : Fintype.card (ZMod 5 ⊕ ZMod 5) = 10 := by rw [Fintype.card_sum, ZMod.card]
      exact hc ▸ hm
    apply Fin.ext
    dsimp
    interval_cases m <;> rfl

/-- The corresponding injective embedding of `ZMod 5 ⊕ ZMod 5` into `Finset.Icc 1 10`. -/
def fFig3 : (ZMod 5 ⊕ ZMod 5) ↪ Finset.Icc 1 10 where
  toFun v := ⟨labelVal lamFig3 v, Finset.mem_Icc.mpr ⟨labelVal_pos lamFig3 v, by
    have hle := labelVal_le lamFig3 v
    have hc : Fintype.card (ZMod 5 ⊕ ZMod 5) = 10 := by rw [Fintype.card_sum, ZMod.card]
    omega⟩⟩
  inj' u v h := labelVal_injective lamFig3 (congrArg Subtype.val h)

theorem fFig3_coe (v : ZMod 5 ⊕ ZMod 5) : (fFig3 v : ℕ) = labelVal lamFig3 v := rfl

private lemma fig3_labelVal_inl (i : ZMod 5) :
    labelVal lamFig3 (.inl i) = match i.val with
      | 0 => 8
      | 1 => 7
      | 2 => 2
      | 3 => 10
      | _ => 4 := by
  fin_cases i <;> · rw [labelVal_def]; rfl

private lemma fig3_labelVal_inr (i : ZMod 5) :
    labelVal lamFig3 (.inr i) = match i.val with
      | 0 => 6
      | 1 => 1
      | 2 => 9
      | 3 => 3
      | _ => 5 := by
  fin_cases i <;> · rw [labelVal_def]; rfl

private lemma fig3_bfsLayer_one :
    bfsLayer (SimpleGraph.generalizedPetersenGraph 5 2) {.inl 0, .inl 3, .inr 2} 1 =
      {.inl 1, .inl 2, .inl 4, .inr 0, .inr 3, .inr 4} := by
  ext v
  rw [mem_bfsLayer_succ_iff, bfsLayer_zero, bfsCumul_zero]
  revert v
  decide

private lemma fig3_bfsLayer_two :
    bfsLayer (SimpleGraph.generalizedPetersenGraph 5 2) {.inl 0, .inl 3, .inr 2} 2 =
      {.inr 1} := by
  ext v
  rw [mem_bfsLayer_succ_iff, bfsCumul_succ, bfsCumul_zero, Nat.zero_add, fig3_bfsLayer_one]
  revert v
  decide

private lemma fig3_bfsCumul_two :
    bfsCumul (SimpleGraph.generalizedPetersenGraph 5 2) {.inl 0, .inl 3, .inr 2} 2 =
      Finset.univ := by
  ext v
  rw [bfsCumul_succ, bfsCumul_succ, bfsCumul_zero, fig3_bfsLayer_one, fig3_bfsLayer_two]
  revert v
  decide

private lemma fig3_bfsLayer_eq_empty_of_three_le {j : ℕ} (hj : 3 ≤ j) :
    bfsLayer (SimpleGraph.generalizedPetersenGraph 5 2) {.inl 0, .inl 3, .inr 2} j = ∅ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  ext v
  simp only [Finset.notMem_empty, iff_false]
  intro hv
  have hnot := ((mem_bfsLayer_succ_iff _ _ _).mp hv).2
  have hmem : v ∈ bfsCumul (SimpleGraph.generalizedPetersenGraph 5 2)
      {.inl 0, .inl 3, .inr 2} m :=
    bfsCumul_mono _ _ (by omega : 2 ≤ m) (fig3_bfsCumul_two.symm ▸ Finset.mem_univ v)
  exact hnot hmem

/-- `fFig3` is a basic labeling of `(GP(5, 2), [10], {.inl 0, .inl 3, .inr 2})`. -/
theorem isBasicLabeling_fig3 :
    IsBasicLabeling (SimpleGraph.generalizedPetersenGraph 5 2) (Finset.Icc 1 10)
      {.inl 0, .inl 3, .inr 2} fFig3 := by
  refine (isBasicLabeling_def _ _ _ _).mpr ⟨fun w hw ↦ ?_, ?_⟩
  · left
    rcases Finset.mem_Icc.mp hw with ⟨hw1, hw2⟩
    interval_cases w
    · exact ⟨.inr 1, by rw [fFig3_coe, fig3_labelVal_inr]; rfl⟩
    · exact ⟨.inl 2, by rw [fFig3_coe, fig3_labelVal_inl]; rfl⟩
    · exact ⟨.inr 3, by rw [fFig3_coe, fig3_labelVal_inr]; rfl⟩
    · exact ⟨.inl 4, by rw [fFig3_coe, fig3_labelVal_inl]; rfl⟩
    · exact ⟨.inr 4, by rw [fFig3_coe, fig3_labelVal_inr]; rfl⟩
    · exact ⟨.inr 0, by rw [fFig3_coe, fig3_labelVal_inr]; rfl⟩
    · exact ⟨.inl 1, by rw [fFig3_coe, fig3_labelVal_inl]; rfl⟩
    · exact ⟨.inl 0, by rw [fFig3_coe, fig3_labelVal_inl]; rfl⟩
    · exact ⟨.inr 2, by rw [fFig3_coe, fig3_labelVal_inr]; rfl⟩
    · exact ⟨.inl 3, by rw [fFig3_coe, fig3_labelVal_inl]; rfl⟩
  · intro u v i j hui hvj hij
    rw [fFig3_coe, fFig3_coe]
    have hj_lt : j < 3 := by
      by_contra hge
      rw [fig3_bfsLayer_eq_empty_of_three_le (not_lt.mp hge)] at hvj
      exact Finset.notMem_empty v hvj
    have hi_lt : i < 3 := lt_trans hij hj_lt
    interval_cases i <;> interval_cases j <;> try omega
    · rw [bfsLayer_zero] at hui
      rw [fig3_bfsLayer_one] at hvj
      have hu_ge : 8 ≤ labelVal lamFig3 u := by
        rcases Finset.mem_insert.mp hui with rfl | hui'
        · rw [fig3_labelVal_inl]; decide
        · rcases Finset.mem_insert.mp hui' with rfl | hui''
          · rw [fig3_labelVal_inl]; decide
          · rw [Finset.mem_singleton.mp hui'', fig3_labelVal_inr]; decide
      have hv_le : labelVal lamFig3 v ≤ 7 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hvj
        rcases hvj with rfl | rfl | rfl | rfl | rfl | rfl
        · rw [fig3_labelVal_inl]; decide
        · rw [fig3_labelVal_inl]; decide
        · rw [fig3_labelVal_inl]; decide
        · rw [fig3_labelVal_inr]; decide
        · rw [fig3_labelVal_inr]; decide
        · rw [fig3_labelVal_inr]; decide
      omega
    · rw [bfsLayer_zero] at hui
      rw [fig3_bfsLayer_two, Finset.mem_singleton] at hvj
      subst hvj
      rw [fig3_labelVal_inr]
      rcases Finset.mem_insert.mp hui with rfl | hui'
      · rw [fig3_labelVal_inl]; decide
      · rcases Finset.mem_insert.mp hui' with rfl | hui''
        · rw [fig3_labelVal_inl]; decide
        · rw [Finset.mem_singleton.mp hui'', fig3_labelVal_inr]; decide
    · rw [fig3_bfsLayer_one] at hui
      rw [fig3_bfsLayer_two, Finset.mem_singleton] at hvj
      subst hvj
      rw [fig3_labelVal_inr]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hui
      rcases hui with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [fig3_labelVal_inl]; decide
      · rw [fig3_labelVal_inl]; decide
      · rw [fig3_labelVal_inl]; decide
      · rw [fig3_labelVal_inr]; decide
      · rw [fig3_labelVal_inr]; decide
      · rw [fig3_labelVal_inr]; decide

/-- The labeling `lamFig3` on `GP(5, 2)` has pinnacle set `{8, 9, 10}`. -/
theorem pinnacleSet_generalizedPetersenGraph_lamFig3 :
    pinnacleSet (SimpleGraph.generalizedPetersenGraph 5 2) lamFig3 = {8, 9, 10} := by
  let I : Finset (ZMod 5 ⊕ ZMod 5) := {.inl 0, .inl 3, .inr 2}
  have hI_indep :
      (SimpleGraph.generalizedPetersenGraph 5 2).IsIndepSet (I : Set (ZMod 5 ⊕ ZMod 5)) := by
    intro u hu v hv hne hadj
    simp only [I, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · exact hne rfl
    · simp only [SimpleGraph.generalizedPetersenGraph_adj_inl_inl] at hadj
      rcases hadj.2 with h | h <;> exact absurd h (by decide)
    · simp only [SimpleGraph.generalizedPetersenGraph_adj_inl_inr] at hadj
      exact absurd hadj (by decide)
    · simp only [SimpleGraph.generalizedPetersenGraph_adj_inl_inl] at hadj
      rcases hadj.2 with h | h <;> exact absurd h (by decide)
    · exact hne rfl
    · simp only [SimpleGraph.generalizedPetersenGraph_adj_inl_inr] at hadj
      exact absurd hadj (by decide)
    · simp only [SimpleGraph.generalizedPetersenGraph_adj_inr_inl] at hadj
      exact absurd hadj (by decide)
    · simp only [SimpleGraph.generalizedPetersenGraph_adj_inr_inl] at hadj
      exact absurd hadj (by decide)
    · exact hne rfl
  have hreach : ∀ v : ZMod 5 ⊕ ZMod 5,
      ∃ u ∈ I, (SimpleGraph.generalizedPetersenGraph 5 2).Reachable u v := by
    intro v
    exact ⟨.inl 0, by simp [I],
      (SimpleGraph.connected_generalizedPetersenGraph (n := 5) (k := 2) (by decide)).preconnected
        (.inl 0) v⟩
  have hcard : Fintype.card (ZMod 5 ⊕ ZMod 5) ≤ (Finset.Icc 1 10).card := by
    rw [fig3_card, Nat.card_Icc]
  have hpinn_emb : pinnacleSet (SimpleGraph.generalizedPetersenGraph 5 2) lamFig3 =
      pinnacleSetOfEmbedding (SimpleGraph.generalizedPetersenGraph 5 2)
        (fFig3.trans (Function.Embedding.subtype (· ∈ Finset.Icc 1 10))) := by
    ext k
    simp only [mem_pinnacleSet_iff, mem_pinnacleSetOfEmbedding_iff, isPinnacle_def,
      Function.Embedding.trans_apply, Function.Embedding.coe_subtype, fFig3_coe]
  rw [hpinn_emb, pinnacleSet_of_isBasicLabeling hI_indep hreach hcard isBasicLabeling_fig3,
    topSubset_Icc_eq_topPinnacleSet]
  have hI_card : I.card = 3 := by decide
  rw [hI_card]
  ext k
  rw [mem_topPinnacleSet_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

end Fig3PetersenExample

/-! ### 4. Size-`k` Pinnacle Set Characterizations and Component Lower Bound -/

section Characterizations

private lemma exists_isPinnacle_reachable {V : Type*} [Fintype V] (G : SimpleGraph V)
    (lam : VertexLabeling V) (v : V) :
    ∃ z : V, IsPinnacle G lam z ∧ G.Reachable z v := by
  classical
  let comp : Finset V := Finset.univ.filter (G.Reachable v)
  have hv_mem : v ∈ comp := Finset.mem_filter.mpr ⟨Finset.mem_univ v, .refl v⟩
  obtain ⟨z, hz_mem, hz_max⟩ := comp.exists_max_image (labelVal lam) ⟨v, hv_mem⟩
  have hzv : G.Reachable v z := (Finset.mem_filter.mp hz_mem).2
  refine ⟨z, ?_, hzv.symm⟩
  rw [isPinnacle_def]
  intro w hadj
  have hw_mem : w ∈ comp :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ w, hzv.trans hadj.reachable⟩
  have hle : labelVal lam w ≤ labelVal lam z := hz_max w hw_mem
  have hne : labelVal lam w ≠ labelVal lam z :=
    fun heq ↦ (G.ne_of_adj hadj).symm (labelVal_injective lam heq)
  omega

/-- Characterization of graphs having a size-`k` pinnacle set (`TFAE`). -/
theorem bigthm1_tfae {V : Type*} [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (hkn : k ≤ Fintype.card V) :
    List.TFAE [
      ∃ S, IsPinnacleSet G S ∧ S.card = k,
      IsPinnacleSet G (topPinnacleSet (Fintype.card V) k),
      ∃ I : Finset V, G.IsIndepSet (I : Set V) ∧ I.card = k ∧ ∀ v : V, ∃ u ∈ I, G.Reachable u v
    ] := by
  have h13 : (∃ S, IsPinnacleSet G S ∧ S.card = k) →
      ∃ I : Finset V, G.IsIndepSet (I : Set V) ∧ I.card = k ∧
        ∀ v : V, ∃ u ∈ I, G.Reachable u v := by
    rintro ⟨S, ⟨lam, rfl⟩, hcard⟩
    refine ⟨preimagePinnacleSet G lam, isIndepSet_preimagePinnacleSet G lam, ?_, fun v ↦ ?_⟩
    · rw [← pinnacleSet_card_eq_preimage_card, hcard]
    · obtain ⟨z, hz_pinn, hzv⟩ := exists_isPinnacle_reachable G lam v
      exact ⟨z, (mem_preimagePinnacleSet_iff).mpr hz_pinn, hzv⟩
  have h32 : (∃ I : Finset V, G.IsIndepSet (I : Set V) ∧ I.card = k ∧
      ∀ v : V, ∃ u ∈ I, G.Reachable u v) →
      IsPinnacleSet G (topPinnacleSet (Fintype.card V) k) := by
    rintro ⟨I, hI_indep, hI_card, hreach⟩
    obtain ⟨lam, hlam⟩ := exists_basic_vertexLabeling G I hI_indep hreach
    rw [hI_card] at hlam
    exact ⟨lam, hlam⟩
  have h21 : IsPinnacleSet G (topPinnacleSet (Fintype.card V) k) →
      ∃ S, IsPinnacleSet G S ∧ S.card = k := fun htop ↦
    ⟨topPinnacleSet (Fintype.card V) k, htop, card_topPinnacleSet hkn⟩
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  · exact Iff.rfl
  · exact ⟨fun h ↦ h32 (h13 h), h21⟩
  · exact ⟨h13, fun h ↦ h21 (h32 h)⟩
  · exact ⟨h21, fun h ↦ h32 (h13 h)⟩
  · exact Iff.rfl
  · exact ⟨fun h ↦ h13 (h21 h), h32⟩
  · exact ⟨fun h ↦ h21 (h32 h), h13⟩
  · exact ⟨h32, fun h ↦ h13 (h21 h)⟩
  · exact Iff.rfl

/-- `G` has a size-`k` pinnacle set iff `topPinnacleSet (Fintype.card V) k` is a pinnacle set. -/
theorem exists_isPinnacleSet_card_iff_top {V : Type*} [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (hkn : k ≤ Fintype.card V) :
    (∃ S, IsPinnacleSet G S ∧ S.card = k) ↔
      IsPinnacleSet G (topPinnacleSet (Fintype.card V) k) :=
  (bigthm1_tfae G hkn).out 1 2

/-- `G` has a size-`k` pinnacle set iff `G` has a size-`k` independent set reaching all vertices. -/
theorem exists_isPinnacleSet_card_iff_indep_reachable {V : Type*} [Fintype V] (G : SimpleGraph V)
    {k : ℕ} (hkn : k ≤ Fintype.card V) :
    (∃ S, IsPinnacleSet G S ∧ S.card = k) ↔
      ∃ I : Finset V, G.IsIndepSet (I : Set V) ∧ I.card = k ∧ ∀ v : V, ∃ u ∈ I, G.Reachable u v :=
  (bigthm1_tfae G hkn).out 1 3

/-- `topPinnacleSet (Fintype.card V) k` is a pinnacle set of `G` iff `G` has a size-`k`
independent set reaching all vertices. -/
theorem isPinnacleSet_top_iff_indep_reachable {V : Type*} [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (hkn : k ≤ Fintype.card V) :
    IsPinnacleSet G (topPinnacleSet (Fintype.card V) k) ↔
      ∃ I : Finset V, G.IsIndepSet (I : Set V) ∧ I.card = k ∧ ∀ v : V, ∃ u ∈ I, G.Reachable u v :=
  (bigthm1_tfae G hkn).out 2 3

/-- For a connected graph `G`, having a size-`k` pinnacle set (`1 ≤ k ≤ Fintype.card V`) is
equivalent to realizing `topPinnacleSet (Fintype.card V) k` and to having a size-`k` independent
set (`TFAE`). -/
theorem bigthmcor_tfae {V : Type*} [Fintype V] (G : SimpleGraph V) (hconn : G.Connected) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card V) :
    List.TFAE [
      ∃ S, IsPinnacleSet G S ∧ S.card = k,
      IsPinnacleSet G (topPinnacleSet (Fintype.card V) k),
      ∃ I : Finset V, G.IsIndepSet (I : Set V) ∧ I.card = k
    ] := by
  have h12 : (∃ S, IsPinnacleSet G S ∧ S.card = k) ↔
      IsPinnacleSet G (topPinnacleSet (Fintype.card V) k) :=
    exists_isPinnacleSet_card_iff_top G hkn
  have h13 : (∃ S, IsPinnacleSet G S ∧ S.card = k) ↔
      ∃ I : Finset V, G.IsIndepSet (I : Set V) ∧ I.card = k := by
    rw [exists_isPinnacleSet_card_iff_indep_reachable G hkn]
    constructor
    · rintro ⟨I, hI_indep, hI_card, _⟩
      exact ⟨I, hI_indep, hI_card⟩
    · rintro ⟨I, hI_indep, hI_card⟩
      refine ⟨I, hI_indep, hI_card, fun v ↦ ?_⟩
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (hI_card ▸ hk1)
      exact ⟨u, hu, hconn u v⟩
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  · exact Iff.rfl
  · exact h12
  · exact h13
  · exact h12.symm
  · exact Iff.rfl
  · exact h12.symm.trans h13
  · exact h13.symm
  · exact h13.symm.trans h12
  · exact Iff.rfl

/-- A connected graph has a size-`k` pinnacle set (`1 ≤ k ≤ Fintype.card V`) iff it has a
size-`k` independent set. -/
theorem exists_isPinnacleSet_card_iff_indep_of_connected {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hconn : G.Connected) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card V) :
    (∃ S, IsPinnacleSet G S ∧ S.card = k) ↔
      ∃ I : Finset V, G.IsIndepSet (I : Set V) ∧ I.card = k :=
  (bigthmcor_tfae G hconn hk1 hkn).out 1 3

/-- For a connected graph `G`, `topPinnacleSet (Fintype.card V) k` (`1 ≤ k ≤ Fintype.card V`) is a
pinnacle set of `G` iff `G` has a size-`k` independent set. -/
theorem isPinnacleSet_top_iff_indep_of_connected {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hconn : G.Connected) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card V) :
    IsPinnacleSet G (topPinnacleSet (Fintype.card V) k) ↔
      ∃ I : Finset V, G.IsIndepSet (I : Set V) ∧ I.card = k :=
  (bigthmcor_tfae G hconn hk1 hkn).out 2 3

/-- Every finite graph `G` has a pinnacle set whose cardinality equals the number of connected
components of `G`. -/
theorem exists_isPinnacleSet_card_eq_card_connectedComponent {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    ∃ S, IsPinnacleSet G S ∧ S.card = Nat.card G.ConnectedComponent := by
  classical
  have : Fintype G.ConnectedComponent := Fintype.ofFinite _
  let rep : G.ConnectedComponent → V := fun c ↦ c.nonempty_supp.some
  have hrep : ∀ c : G.ConnectedComponent, G.connectedComponentMk (rep c) = c := fun c ↦
    (SimpleGraph.ConnectedComponent.mem_supp_iff c (rep c)).mp c.nonempty_supp.some_mem
  let I : Finset V := Finset.univ.image rep
  have hI_inj : Function.Injective rep := by
    intro c₁ c₂ heq
    have h := congrArg G.connectedComponentMk heq
    rwa [hrep c₁, hrep c₂] at h
  have hI_card : I.card = Nat.card G.ConnectedComponent := by
    rw [Finset.card_image_of_injective _ hI_inj, Finset.card_univ, Nat.card_eq_fintype_card]
  have hI_indep : G.IsIndepSet (I : Set V) := by
    intro u hu v hv hne hadj
    simp only [I, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hu hv
    rcases hu with ⟨c₁, rfl⟩
    rcases hv with ⟨c₂, rfl⟩
    have hc : c₁ = c₂ := by
      have hmk := SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj
      rwa [hrep c₁, hrep c₂] at hmk
    subst hc
    exact hne rfl
  have hreach : ∀ v : V, ∃ u ∈ I, G.Reachable u v := by
    intro v
    refine ⟨rep (G.connectedComponentMk v),
      Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
    exact SimpleGraph.ConnectedComponent.exact (hrep (G.connectedComponentMk v))
  obtain ⟨lam, hlam⟩ := exists_basic_vertexLabeling G I hI_indep hreach
  refine ⟨topPinnacleSet (Fintype.card V) I.card, ⟨lam, hlam⟩, ?_⟩
  rw [card_topPinnacleSet (Finset.card_le_univ I), hI_card]

/-- Every pinnacle set of a finite graph `G` has cardinality at least the number of connected
components of `G`. -/
theorem card_connectedComponent_le_card_of_isPinnacleSet {V : Type*} [Fintype V]
    (G : SimpleGraph V) {S : Finset ℕ} (hS : IsPinnacleSet G S) :
    Nat.card G.ConnectedComponent ≤ S.card := by
  classical
  have : Fintype G.ConnectedComponent := Fintype.ofFinite _
  rcases hS with ⟨lam, rfl⟩
  rw [pinnacleSet_card_eq_preimage_card, Nat.card_eq_fintype_card]
  have himg : (preimagePinnacleSet G lam).image G.connectedComponentMk = Finset.univ := by
    ext c
    simp only [Finset.mem_image, mem_preimagePinnacleSet_iff, Finset.mem_univ, iff_true]
    let x := c.nonempty_supp.some
    have hx : G.connectedComponentMk x = c :=
      (SimpleGraph.ConnectedComponent.mem_supp_iff c x).mp c.nonempty_supp.some_mem
    obtain ⟨z, hz_pinn, hzr⟩ := exists_isPinnacle_reachable G lam x
    exact ⟨z, hz_pinn, (SimpleGraph.ConnectedComponent.sound hzr).trans hx⟩
  calc Fintype.card G.ConnectedComponent
      = (Finset.univ : Finset G.ConnectedComponent).card := (Finset.card_univ).symm
    _ = ((preimagePinnacleSet G lam).image G.connectedComponentMk).card := by rw [himg]
    _ ≤ (preimagePinnacleSet G lam).card := Finset.card_image_le

/-- The minimum cardinality of a pinnacle set of a finite graph `G` equals the number of
connected components of `G`. -/
theorem bigthmcor2 {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (∃ S, IsPinnacleSet G S ∧ S.card = Nat.card G.ConnectedComponent) ∧
      ∀ S, IsPinnacleSet G S → Nat.card G.ConnectedComponent ≤ S.card :=
  ⟨exists_isPinnacleSet_card_eq_card_connectedComponent G,
    fun _ hS ↦ card_connectedComponent_le_card_of_isPinnacleSet G hS⟩

end Characterizations

/-! ### 5. Single-Edge Deletion Bounds -/

section EdgeDeletion

/-- Deleting an edge from `G` preserves every existing pinnacle of `(G, lam)`. -/
theorem pinnacleSet_subset_deleteEdges_singleton {V : Type*} [Fintype V] (G : SimpleGraph V)
    (lam : VertexLabeling V) (e : Sym2 V) :
    pinnacleSet G lam ⊆ pinnacleSet (G.deleteEdges {e}) lam := by
  intro k hk
  rw [mem_pinnacleSet_iff] at hk ⊢
  rcases hk with ⟨v, rfl, hv⟩
  refine ⟨v, rfl, fun w hw ↦ ?_⟩
  exact hv w (SimpleGraph.deleteEdges_le {e} hw)

/-- Deleting a single edge increases the size of `(G, lam)`'s pinnacle set by at most `1` and
never decreases it. -/
theorem pinnacleSet_deleteEdges_card_bounds {V : Type*} [Fintype V] (G : SimpleGraph V)
    (lam : VertexLabeling V) (e : Sym2 V) :
    (pinnacleSet G lam).card ≤ (pinnacleSet (G.deleteEdges {e}) lam).card ∧
      (pinnacleSet (G.deleteEdges {e}) lam).card ≤ (pinnacleSet G lam).card + 1 := by
  classical
  refine ⟨Finset.card_le_card (pinnacleSet_subset_deleteEdges_singleton G lam e), ?_⟩
  rw [pinnacleSet_card_eq_preimage_card, pinnacleSet_card_eq_preimage_card]
  have hsub : preimagePinnacleSet G lam ⊆ preimagePinnacleSet (G.deleteEdges {e}) lam := by
    intro v hv
    rw [mem_preimagePinnacleSet_iff] at hv ⊢
    exact fun w hw ↦ hv w (SimpleGraph.deleteEdges_le {e} hw)
  have hdiff_le :
      (preimagePinnacleSet (G.deleteEdges {e}) lam \ preimagePinnacleSet G lam).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun x hx y hy ↦ ?_
    rw [Finset.mem_sdiff, mem_preimagePinnacleSet_iff, mem_preimagePinnacleSet_iff] at hx hy
    have hex_pair : ∀ z : V,
        IsPinnacle (G.deleteEdges {e}) lam z → ¬IsPinnacle G lam z →
        ∃ w : V, s(z, w) = e ∧ labelVal lam z < labelVal lam w := by
      intro z hz_del hz_not
      rw [isPinnacle_def] at hz_not
      push Not at hz_not
      obtain ⟨w, hadj, hle⟩ := hz_not
      have hne : z ≠ w := G.ne_of_adj hadj
      have hlt : labelVal lam z < labelVal lam w :=
        lt_of_le_of_ne hle (fun heq ↦ hne (labelVal_injective lam heq))
      have hnot_del : ¬(G.deleteEdges {e}).Adj z w := fun hdel ↦
        lt_asymm hlt (hz_del w hdel)
      rw [SimpleGraph.deleteEdges_adj] at hnot_del
      have he_eq : s(z, w) = e := by
        by_contra hne_e
        exact hnot_del ⟨hadj, hne_e⟩
      exact ⟨w, he_eq, hlt⟩
    obtain ⟨wx, hex, hltx⟩ := hex_pair x hx.1 hx.2
    obtain ⟨wy, hey, hlty⟩ := hex_pair y hy.1 hy.2
    have heq : s(x, wx) = s(y, wy) := hex.trans hey.symm
    rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact False.elim (lt_asymm hltx hlty)
  have hcard_eq : (preimagePinnacleSet (G.deleteEdges {e}) lam).card =
      (preimagePinnacleSet G lam).card +
        (preimagePinnacleSet (G.deleteEdges {e}) lam \ preimagePinnacleSet G lam).card := by
    rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
      Finset.union_sdiff_of_subset hsub]
  omega

/-- If `S` is a pinnacle set of `G`, then deleting `e : Sym2 V` admits a pinnacle set `T` of
`G.deleteEdges {e}` with `S ⊆ T` and `S.card ≤ T.card ≤ S.card + 1`. -/
theorem exists_isPinnacleSet_deleteEdges_card_bounds {V : Type*} [Fintype V]
    {G : SimpleGraph V} {S : Finset ℕ} (hS : IsPinnacleSet G S) (e : Sym2 V) :
    ∃ T, IsPinnacleSet (G.deleteEdges {e}) T ∧ S ⊆ T ∧ S.card ≤ T.card ∧ T.card ≤ S.card + 1 := by
  rcases hS with ⟨lam, rfl⟩
  obtain ⟨hlo, hhi⟩ := pinnacleSet_deleteEdges_card_bounds G lam e
  exact ⟨pinnacleSet (G.deleteEdges {e}) lam, ⟨lam, rfl⟩,
    pinnacleSet_subset_deleteEdges_singleton G lam e, hlo, hhi⟩

/-- Specialization of `exists_isPinnacleSet_deleteEdges_card_bounds` to edges `e : G.edgeSet`. -/
theorem exists_isPinnacleSet_deleteEdges_edgeSet_card_bounds {V : Type*} [Fintype V]
    {G : SimpleGraph V} {S : Finset ℕ} (hS : IsPinnacleSet G S) (e : G.edgeSet) :
    ∃ T, IsPinnacleSet (G.deleteEdges {(e : Sym2 V)}) T ∧
      S ⊆ T ∧ S.card ≤ T.card ∧ T.card ≤ S.card + 1 :=
  exists_isPinnacleSet_deleteEdges_card_bounds hS (e : Sym2 V)

end EdgeDeletion

end Papers.arxiv_2406_19562
