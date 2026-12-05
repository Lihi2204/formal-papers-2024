module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshimi Egawa, Michitaka Furuya, "Forbidden
   subgraphs generating a finite set of graphs with minimum degree three and large girth",
   arXiv:2404.10996, https://arxiv.org/abs/2404.10996v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_10996.Basic
public import Papers.arxiv_2404_10996.MooreAndPaths
public import Papers.arxiv_2404_10996.Trees

import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Tactic.FinCases

/-!
# Diameter Bounds for $\{C_3, C_4\}$-Free Graphs of Minimum Degree At Least Three

This module formalizes the diameter upper bounds for finite connected $\{C_3, C_4\}$-free graphs
of minimum degree at least three from Yoshimi Egawa and Michitaka Furuya, *Forbidden subgraphs
generating a finite set of graphs with minimum degree three and large girth* (`arXiv:2404.10996`),
proved under standard Lean axioms:

- **Off-path neighbor families along shortest walks**: existence of off-path neighbor sequences
  `a : Fin (p.length + 1) → V` when every vertex has at least three neighbors
  (`exists_offPath_neighbor_seq`), subsingleton/cardinality-at-most-one intersection of off-path
  vertex neighborhoods with `p.support`, injectivity of `a`, and index-gap bounds `2 ≤ i' - i ≤ 3`
  for adjacent off-path neighbors.
- **Structural tree-forcing reductions along shortest paths**: forcing both `treeT81 ⊴ G` and
  `treeT82 ⊴ G` from distance-at-least-three return edges, forcing `treeT81 ⊴ G` or `treeT82 ⊴ G`
  from asymmetric distance-two off-path chords, forcing `treeT81 ⊴ G` or `treeT82 ⊴ G` whenever a
  second-step off-path vertex sends an edge back to `p.support`, and finding an index
  `i₀ ∈ {7, 10, 13}` with `G.neighborSet (a i₀) ∩ G.neighborSet (a (i₀ + 3)) = ∅`.
- **Main diameter bounds**: induced containment of `treeT81` at diameter `≥ 20`, `treeT82` at
  diameter `≥ 16`, and `treeT9` at diameter `≥ 12`, together with their conjunction
  `prop_diambound`.

## Main declarations

- `exists_offPath_neighbor_seq`, `subsingleton_neighborSet_inter_support`,
  `ncard_neighborSet_inter_support_le_one`, `neighborSet_offPath_inter_support_eq_singleton`,
  `injective_offPath_neighbor_seq`, `two_le_sub_and_sub_le_three_of_adj_offPath`.
- `isIndContained_treeT81_and_treeT82_of_three_le_natAbs`,
  `isIndContained_treeT81_of_adj_offPath_two_xor`,
  `isIndContained_treeT82_of_adj_offPath_two_of_not_adj_one`,
  `isIndContained_treeT81_of_neighborSet_inter_support_nonempty`,
  `isIndContained_treeT82_of_neighborSet_inter_support_nonempty`,
  `exists_mem_seven_ten_thirteen_neighborSet_inter_eq_empty`.
- `isIndContained_treeT81_of_twenty_le_diam`, `isIndContained_treeT82_of_sixteen_le_diam`,
  `isIndContained_treeT9_of_twelve_le_diam`, `prop_diambound`.

## Source correspondence

- `main.tex` (`arXiv:2404.10996`), Section 3:
  - `\label{lem-diambound-01}`: `subsingleton_neighborSet_inter_support`,
    `ncard_neighborSet_inter_support_le_one`, `neighborSet_offPath_inter_support_eq_singleton`,
    `injective_offPath_neighbor_seq`, `two_le_sub_and_sub_le_three_of_adj_offPath`.
  - `\label{cl-diambound-1}`: `isIndContained_treeT81_and_treeT82_of_three_le_natAbs`.
  - `\label{cl-diambound-2}`: `isIndContained_treeT81_of_adj_offPath_two_xor`,
    `isIndContained_treeT82_of_adj_offPath_two_of_not_adj_one`.
  - `\label{cl-diambound-3}`: `isIndContained_treeT81_of_neighborSet_inter_support_nonempty`,
    `isIndContained_treeT82_of_neighborSet_inter_support_nonempty`.
  - `\label{cl-diambound-4}`: `exists_mem_seven_ten_thirteen_neighborSet_inter_eq_empty`.
- Section 1 & Section 3: `isIndContained_treeT81_of_twenty_le_diam`,
  `isIndContained_treeT82_of_sixteen_le_diam`, `isIndContained_treeT9_of_twelve_le_diam`,
  `prop_diambound`.

## Formalization Notes

None. Note two minor typographical slips in the Section 3 proof prose of `main.tex`: line 3539
writes `u_{i+1}, a_i, u_{i+1}, \ldots, u_{i+5}` for `u_{i+1}, a_{i+1}, u_{i+2}, \ldots, u_{i+5}`,
and line 3562 writes `Let i be an integer with 6+p \le j \le d-(6+p)` for `Let j be an integer`.
-/

public section

namespace Papers.arxiv_2404_10996

open SimpleGraph

/-! ### 1. Off-Path Neighbor Sequences and Shortest-Walk Properties -/

section OffPathNeighbors

variable {V : Type*} {G : SimpleGraph V}

/-- Along any shortest walk `p` in a graph where every vertex has at least three neighbors, there
exists an off-path neighbor `a i ∉ p.support` adjacent to `p.getVert i.1` for each index `i`. -/
theorem exists_offPath_neighbor_seq {u₀ v₀ : V} {p : G.Walk u₀ v₀} (hp : p.length = G.dist u₀ v₀)
    (hdeg : ∀ x : V, 3 ≤ (G.neighborSet x).ncard) :
    ∃ a : Fin (p.length + 1) → V,
      ∀ i : Fin (p.length + 1), G.Adj (p.getVert i.1) (a i) ∧ a i ∉ p.support := by
  have hseq := isInducedPathSeq_getVert_of_length_eq_dist hp
  have hex : ∀ i : Fin (p.length + 1), ∃ w : V, G.Adj (p.getVert i.1) w ∧ w ∉ p.support := by
    intro i
    have hi : i.1 < p.length + 1 := i.2
    obtain ⟨w, hadj, hw1, hw2⟩ := exists_adj_ne_ne_of_three_le_ncard (hdeg (p.getVert i.1))
      (p.getVert (i.1 - 1)) (p.getVert (min (i.1 + 1) p.length))
    refine ⟨w, hadj, fun hmem ↦ ?_⟩
    obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.mp hmem
    rcases (hseq.adj_iff i ⟨j, by omega⟩).mp hadj with h1 | h1
    · exact hw2 (congrArg p.getVert (show j = min (i.1 + 1) p.length by dsimp at h1; omega))
    · exact hw1 (congrArg p.getVert (show j = i.1 - 1 by dsimp at h1; omega))
  choose a ha using hex
  exact ⟨a, ha⟩

/-- In a $\{C_3, C_4\}$-free graph, any vertex `y` outside the support of a shortest walk `p` has
at most one neighbor in `p.support` (expressed as `Set.Subsingleton`). -/
theorem subsingleton_neighborSet_inter_support (hG : IsC3C4Free G) {u₀ v₀ : V}
    {p : G.Walk u₀ v₀} (hp : p.length = G.dist u₀ v₀) {y : V} (hy : y ∉ p.support) :
    (G.neighborSet y ∩ {z : V | z ∈ p.support}).Subsingleton := by
  rintro z₁ ⟨hz₁_adj, hz₁_mem⟩ z₂ ⟨hz₂_adj, hz₂_mem⟩
  obtain ⟨i₁, rfl, hi₁⟩ := Walk.mem_support_iff_exists_getVert.mp hz₁_mem
  obtain ⟨i₂, rfl, hi₂⟩ := Walk.mem_support_iff_exists_getVert.mp hz₂_mem
  have hinj : Function.Injective (fun t : Fin (p.length + 1) ↦ p.getVert t.1) :=
    (isInducedPathSeq_getVert_of_length_eq_dist hp).injective
  suffices hle : ∀ {a b : ℕ} (hab : a ≤ b) (hb : b ≤ p.length),
      G.Adj y (p.getVert a) → G.Adj y (p.getVert b) → a = b by
    rcases le_total i₁ i₂ with h | h
    · exact congrArg p.getVert (hle h hi₂ hz₁_adj hz₂_adj)
    · exact congrArg p.getVert (hle h hi₁ hz₂_adj hz₁_adj).symm
  intro a b hab hb hya hyb
  by_contra hne
  have hdiff_le : b - a ≤ 2 := by
    let w : G.Walk (p.getVert a) (p.getVert b) := .cons hya.symm (.cons hyb .nil)
    have hd := dist_getVert_of_length_eq_dist hp hab hb
    have hle_w : G.dist (p.getVert a) (p.getVert b) ≤ 2 := dist_le w
    omega
  rcases (show b = a + 1 ∨ b = a + 2 by omega) with rfl | rfl
  · exact hG.not_adj_of_adj_adj hya (p.adj_getVert_succ (i := a) (by omega)) hyb
  · have hadj1 : G.Adj (p.getVert a) (p.getVert (a + 1)) :=
      p.adj_getVert_succ (i := a) (by omega)
    have hadj2 : G.Adj (p.getVert (a + 2)) (p.getVert (a + 1)) :=
      (p.adj_getVert_succ (i := a + 1) (by omega)).symm
    have hne_pa : p.getVert a ≠ p.getVert (a + 2) := fun heq ↦ by
      have := hinj (a₁ := ⟨a, by omega⟩) (a₂ := ⟨a + 2, by omega⟩) heq
      exact absurd (congrArg Fin.val this) (show a ≠ a + 2 by omega)
    have hy_ne : y ≠ p.getVert (a + 1) := fun h ↦ hy (h ▸ p.getVert_mem_support (a + 1))
    exact hy_ne (hG.eq_of_common_neighbors hne_pa hya.symm hadj1 hyb.symm hadj2)

/-- In a $\{C_3, C_4\}$-free graph, any vertex `y` outside the support of a shortest walk `p` has
at most one neighbor in `p.support` as measured by `Set.ncard`. -/
theorem ncard_neighborSet_inter_support_le_one (hG : IsC3C4Free G) {u₀ v₀ : V}
    {p : G.Walk u₀ v₀} (hp : p.length = G.dist u₀ v₀) {y : V} (hy : y ∉ p.support) :
    (G.neighborSet y ∩ {z : V | z ∈ p.support}).ncard ≤ 1 := by
  rcases (subsingleton_neighborSet_inter_support hG hp hy).eq_empty_or_singleton with h | ⟨w, h⟩ <;>
    simp [h]

/-- Each off-path neighbor `a i` of `p.getVert i.1` along a shortest walk `p` in a
$\{C_3, C_4\}$-free graph meets `p.support` exclusively at `p.getVert i.1`. -/
theorem neighborSet_offPath_inter_support_eq_singleton (hG : IsC3C4Free G) {u₀ v₀ : V}
    {p : G.Walk u₀ v₀} (hp : p.length = G.dist u₀ v₀) {a : Fin (p.length + 1) → V}
    (ha : ∀ i : Fin (p.length + 1), G.Adj (p.getVert i.1) (a i) ∧ a i ∉ p.support)
    (i : Fin (p.length + 1)) :
    G.neighborSet (a i) ∩ {z : V | z ∈ p.support} = {p.getVert i.1} := by
  have hmem : p.getVert i.1 ∈ G.neighborSet (a i) ∩ {z : V | z ∈ p.support} :=
    ⟨(ha i).1.symm, p.getVert_mem_support i.1⟩
  have hsub := subsingleton_neighborSet_inter_support hG hp (ha i).2
  ext z
  exact ⟨fun hz ↦ Set.mem_singleton_iff.mpr (hsub hz hmem),
    fun hz ↦ (Set.mem_singleton_iff.mp hz).symm ▸ hmem⟩

/-- An off-path neighbor sequence along a shortest walk in a $\{C_3, C_4\}$-free graph is
injective. -/
theorem injective_offPath_neighbor_seq (hG : IsC3C4Free G) {u₀ v₀ : V}
    {p : G.Walk u₀ v₀} (hp : p.length = G.dist u₀ v₀) {a : Fin (p.length + 1) → V}
    (ha : ∀ i : Fin (p.length + 1), G.Adj (p.getVert i.1) (a i) ∧ a i ∉ p.support) :
    Function.Injective a := by
  intro i i' heq
  have hseq := isInducedPathSeq_getVert_of_length_eq_dist hp
  have h1 := neighborSet_offPath_inter_support_eq_singleton hG hp ha i
  have h2 := neighborSet_offPath_inter_support_eq_singleton hG hp ha i'
  rw [heq, h2] at h1
  exact hseq.injective (Set.singleton_eq_singleton_iff.mp h1.symm)

/-- Along a shortest walk in a $\{C_3, C_4\}$-free graph, if `a i` and `a i'` are adjacent with
`i < i'`, then `2 ≤ i'.1 - i.1 ≤ 3`. -/
theorem two_le_sub_and_sub_le_three_of_adj_offPath (hG : IsC3C4Free G) {u₀ v₀ : V}
    {p : G.Walk u₀ v₀} (hp : p.length = G.dist u₀ v₀) {a : Fin (p.length + 1) → V}
    (ha : ∀ i : Fin (p.length + 1), G.Adj (p.getVert i.1) (a i) ∧ a i ∉ p.support)
    {i i' : Fin (p.length + 1)} (hii' : i < i') (hadj : G.Adj (a i) (a i')) :
    2 ≤ i'.1 - i.1 ∧ i'.1 - i.1 ≤ 3 := by
  have hlt : i.1 < i'.1 := hii'
  have hi' : i'.1 < p.length + 1 := i'.2
  refine ⟨?_, ?_⟩
  · by_contra hlt2
    have hsucc : i'.1 = i.1 + 1 := by omega
    have hadj_u : G.Adj (p.getVert i.1) (p.getVert i'.1) :=
      hsucc ▸ p.adj_getVert_succ (i := i.1) (by omega)
    have hne1 : p.getVert i.1 ≠ a i' := fun h ↦ (ha i').2 (h ▸ p.getVert_mem_support i.1)
    have hne2 : a i ≠ p.getVert i'.1 := fun h ↦ (ha i).2 (h ▸ p.getVert_mem_support i'.1)
    exact hne2 (hG.eq_of_common_neighbors hne1 (ha i).1 hadj_u hadj.symm (ha i').1.symm)
  · let w : G.Walk (p.getVert i.1) (p.getVert i'.1) :=
      .cons (ha i).1 (.cons hadj (.cons (ha i').1.symm .nil))
    have hd := dist_getVert_of_length_eq_dist hp hlt.le (by omega)
    have hle : G.dist (p.getVert i.1) (p.getVert i'.1) ≤ 3 := dist_le w
    omega

/-! ### 2. Private Embedding and Walk-Symmetry Helpers -/

private lemma adj_getVert_offPath_iff (hG : IsC3C4Free G) {u₀ v₀ : V} {p : G.Walk u₀ v₀}
    (hp : p.length = G.dist u₀ v₀) {a : Fin (p.length + 1) → V}
    (ha : ∀ k : Fin (p.length + 1), G.Adj (p.getVert k.1) (a k) ∧ a k ∉ p.support)
    {m : ℕ} (hm : m ≤ p.length) (r : Fin (p.length + 1)) :
    G.Adj (p.getVert m) (a r) ↔ m = r.1 := by
  have hinj : Function.Injective (fun t : Fin (p.length + 1) ↦ p.getVert t.1) :=
    (isInducedPathSeq_getVert_of_length_eq_dist hp).injective
  have hsing := neighborSet_offPath_inter_support_eq_singleton hG hp ha r
  refine ⟨fun hadj ↦ ?_, fun heq ↦ heq ▸ (ha r).1⟩
  have hmem : p.getVert m ∈ G.neighborSet (a r) ∩ {z : V | z ∈ p.support} :=
    ⟨hadj.symm, p.getVert_mem_support m⟩
  rw [hsing, Set.mem_singleton_iff] at hmem
  exact congrArg Fin.val (hinj (a₁ := ⟨m, by omega⟩) (a₂ := r) hmem)

private lemma not_adj_offPath_of_invalid_gap (hG : IsC3C4Free G) {u₀ v₀ : V} {p : G.Walk u₀ v₀}
    (hp : p.length = G.dist u₀ v₀) {a : Fin (p.length + 1) → V}
    (ha : ∀ k : Fin (p.length + 1), G.Adj (p.getVert k.1) (a k) ∧ a k ∉ p.support)
    {i j : ℕ} (hi : i < p.length + 1) (hj : j < p.length + 1)
    (hgap : ¬ (2 ≤ Int.natAbs ((i : ℤ) - (j : ℤ)) ∧ Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ 3)) :
    ¬ G.Adj (a ⟨i, hi⟩) (a ⟨j, hj⟩) := by
  intro hadj
  rcases lt_trichotomy i j with hij | rfl | hji
  · have h := two_le_sub_and_sub_le_three_of_adj_offPath hG hp ha (Fin.mk_lt_mk.mpr hij) hadj
    change 2 ≤ j - i ∧ j - i ≤ 3 at h
    exact hgap ⟨by omega, by omega⟩
  · exact G.loopless.irrefl _ hadj
  · have h := two_le_sub_and_sub_le_three_of_adj_offPath hG hp ha (Fin.mk_lt_mk.mpr hji) hadj.symm
    change 2 ≤ i - j ∧ i - j ≤ 3 at h
    exact hgap ⟨by omega, by omega⟩

private lemma ne_offPath (hG : IsC3C4Free G) {u₀ v₀ : V} {p : G.Walk u₀ v₀}
    (hp : p.length = G.dist u₀ v₀) {a : Fin (p.length + 1) → V}
    (ha : ∀ k : Fin (p.length + 1), G.Adj (p.getVert k.1) (a k) ∧ a k ∉ p.support)
    {i j : ℕ} (hi : i < p.length + 1) (hj : j < p.length + 1) (hne : i ≠ j) :
    a ⟨i, hi⟩ ≠ a ⟨j, hj⟩ :=
  (injective_offPath_neighbor_seq hG hp ha).ne (Fin.ne_of_val_ne hne)

private def revOffPath {u₀ v₀ : V} (p : G.Walk u₀ v₀) (a : Fin (p.length + 1) → V) :
    Fin (p.reverse.length + 1) → V :=
  fun k ↦ a ⟨p.length - k.1, Nat.lt_succ_of_le (Nat.sub_le p.length k.1)⟩

private lemma length_reverse_eq_dist {u₀ v₀ : V} {p : G.Walk u₀ v₀}
    (hp : p.length = G.dist u₀ v₀) : p.reverse.length = G.dist v₀ u₀ := by
  rw [Walk.length_reverse, dist_comm]; exact hp

private lemma revOffPath_spec {u₀ v₀ : V} {p : G.Walk u₀ v₀} {a : Fin (p.length + 1) → V}
    (ha : ∀ k : Fin (p.length + 1), G.Adj (p.getVert k.1) (a k) ∧ a k ∉ p.support) :
    ∀ k : Fin (p.reverse.length + 1),
      G.Adj (p.reverse.getVert k.1) (revOffPath p a k) ∧
        revOffPath p a k ∉ p.reverse.support := by
  intro k
  dsimp only [revOffPath]
  rw [Walk.getVert_reverse, Walk.support_reverse, List.mem_reverse]
  exact ha ⟨p.length - k.1, Nat.lt_succ_of_le (Nat.sub_le p.length k.1)⟩

private lemma offPath_mem_not_support (hG : IsC3C4Free G) {u₀ v₀ : V} {p : G.Walk u₀ v₀}
    (hp : p.length = G.dist u₀ v₀) {a : Fin (p.length + 1) → V}
    (ha : ∀ k : Fin (p.length + 1), G.Adj (p.getVert k.1) (a k) ∧ a k ∉ p.support)
    {i : Fin (p.length + 1)} {y : V} (hy : y ∈ G.neighborSet (a i) \ {p.getVert i.1}) :
    y ∉ p.support := by
  intro hmem
  have hsing := neighborSet_offPath_inter_support_eq_singleton hG hp ha i
  have hy_in : y ∈ G.neighborSet (a i) ∩ {z : V | z ∈ p.support} := ⟨hy.1, hmem⟩
  rw [hsing, Set.mem_singleton_iff] at hy_in
  exact hy.2 hy_in

private lemma isInducedPathSeq_cons_offPath (hG : IsC3C4Free G) {u₀ v₀ : V} {p : G.Walk u₀ v₀}
    (hp : p.length = G.dist u₀ v₀) {a : Fin (p.length + 1) → V}
    (ha : ∀ k : Fin (p.length + 1), G.Adj (p.getVert k.1) (a k) ∧ a k ∉ p.support)
    {m n : ℕ} (hn : 1 ≤ n) (hmn : m + n ≤ p.length + 1) :
    IsInducedPathSeq G
      (Fin.cons (a ⟨m, by omega⟩) (fun k : Fin n ↦ p.getVert (m + k.1))) := by
  have hsub := (isInducedPathSeq_getVert_of_length_eq_dist hp).subseq (a := m) (m := n) hmn
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
  · refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
    · exact fun _ ↦ rfl
    · intro hij; rw [Fin.cons_zero, Fin.cons_succ] at hij
      exact False.elim ((ha ⟨m, by omega⟩).2 (by rw [hij]; exact p.getVert_mem_support _))
    · intro hij; rw [Fin.cons_succ, Fin.cons_zero] at hij
      exact False.elim ((ha ⟨m, by omega⟩).2 (by rw [← hij]; exact p.getVert_mem_support _))
    · exact fun hij ↦ congrArg Fin.succ (hsub.injective hij)
  · refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
    · simp
    · have hj' : j'.1 < n := j'.2
      simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ, zero_add]
      rw [adj_comm, adj_getVert_offPath_iff hG hp ha (m := m + j'.1) (by omega) ⟨m, by omega⟩]
      change m + j'.1 = m ↔ 1 = j'.1 + 1 ∨ j'.1 + 1 + 1 = 0; omega
    · have hi' : i'.1 < n := i'.2
      simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ, zero_add]
      rw [adj_getVert_offPath_iff hG hp ha (m := m + i'.1) (by omega) ⟨m, by omega⟩]
      change m + i'.1 = m ↔ i'.1 + 1 + 1 = 0 ∨ 1 = i'.1 + 1; omega
    · simp only [Fin.cons_succ, Fin.val_succ]
      rw [hsub.adj_iff i' j']; omega

private lemma eq_succ_rev_of_ne_seven {r : Fin 8} (hr : r ≠ 7) :
    ∃ t : Fin 7, r.rev = t.succ ∧ t.1 = 6 - r.1 := by
  have hrev : r.rev ≠ 0 := fun h ↦ hr <| Fin.ext <| by
    have := congrArg Fin.val h; simp only [Fin.val_rev, Fin.val_zero] at this; omega
  obtain ⟨t, ht⟩ := Fin.eq_succ_of_ne_zero hrev
  refine ⟨t, ht, ?_⟩
  have := congrArg Fin.val ht
  simp only [Fin.val_rev, Fin.val_succ] at this
  omega

private lemma isIndContained_treeT9_of_spine_branch {s : Fin 9 → V} (hs : IsInducedPathSeq G s)
    {v₀ v₁ : V} (hadj0 : ∀ k : Fin 9, G.Adj (s k) v₀ ↔ k = 2)
    (hnadj1 : ∀ k : Fin 9, ¬ G.Adj (s k) v₁) (h01 : G.Adj v₀ v₁)
    (hdisj : ∀ k : Fin 9, s k ≠ v₀ ∧ s k ≠ v₁) :
    treeT9 ⊴ G := by
  let f : Fin 9 ⊕ Fin 2 → V := Sum.elim s ![v₀, v₁]
  refine ⟨{ toFun := f, inj' := ?_, map_rel_iff' := ?_ }⟩
  · rintro (i | a) (j | b) hij
    · exact congrArg Sum.inl (hs.injective hij)
    · fin_cases b
      · exact False.elim ((hdisj i).1 hij)
      · exact False.elim ((hdisj i).2 hij)
    · fin_cases a
      · exact False.elim ((hdisj j).1 hij.symm)
      · exact False.elim ((hdisj j).2 hij.symm)
    · have h01_ne : v₀ ≠ v₁ := h01.ne
      fin_cases a <;> fin_cases b <;> simp_all [f, Ne.symm]
  · intro x y
    change G.Adj (f x) (f y) ↔ treeT9.Adj x y
    rcases x with i | a <;> rcases y with j | b
    · change G.Adj (s i) (s j) ↔ (pathGraph 9).Adj i j
      rw [hs.adj_iff, pathGraph_adj]
    · fin_cases b
      · simpa [f, Fin.ext_iff] using hadj0 i
      · dsimp [f]; simp [hnadj1 i]
    · fin_cases a
      · dsimp [f]; rw [adj_comm]; simpa [Fin.ext_iff] using hadj0 j
      · dsimp [f]; rw [adj_comm]; simp [hnadj1 j]
    · fin_cases a <;> fin_cases b <;> dsimp [f] <;> simp [h01, h01.symm]

private lemma isIndContained_treeT81_of_spine_pendants {s : Fin 8 → V} (hs : IsInducedPathSeq G s)
    {v₀ v₁ w₄ w₅ : V}
    (hadj0 : ∀ k : Fin 8, G.Adj (s k) v₀ ↔ k = 2)
    (hnadj1 : ∀ k : Fin 8, ¬ G.Adj (s k) v₁)
    (hadj4 : ∀ k : Fin 8, G.Adj (s k) w₄ ↔ k = 4)
    (hadj5 : ∀ k : Fin 8, G.Adj (s k) w₅ ↔ k = 5)
    (hdisj : ∀ k : Fin 8, s k ≠ v₀ ∧ s k ≠ v₁ ∧ s k ≠ w₄ ∧ s k ≠ w₅)
    (hnodup : List.Nodup [v₀, v₁, w₄, w₅]) (h01 : G.Adj v₀ v₁)
    (hn04 : ¬ G.Adj v₀ w₄) (hn05 : ¬ G.Adj v₀ w₅)
    (hn14 : ¬ G.Adj v₁ w₄) (hn15 : ¬ G.Adj v₁ w₅) (hn45 : ¬ G.Adj w₄ w₅) :
    treeT81 ⊴ G := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true] at hnodup
  obtain ⟨⟨hne01, hne04, hne05⟩, ⟨hne14, hne15⟩, hne45⟩ := hnodup
  let f : Fin 8 ⊕ Fin 4 → V := Sum.elim s ![v₀, v₁, w₄, w₅]
  refine ⟨{ toFun := f, inj' := ?_, map_rel_iff' := ?_ }⟩
  · rintro (i | a) (j | b) hij
    · exact congrArg Sum.inl (hs.injective hij)
    · fin_cases b
      · exact False.elim ((hdisj i).1 hij)
      · exact False.elim ((hdisj i).2.1 hij)
      · exact False.elim ((hdisj i).2.2.1 hij)
      · exact False.elim ((hdisj i).2.2.2 hij)
    · fin_cases a
      · exact False.elim ((hdisj j).1 hij.symm)
      · exact False.elim ((hdisj j).2.1 hij.symm)
      · exact False.elim ((hdisj j).2.2.1 hij.symm)
      · exact False.elim ((hdisj j).2.2.2 hij.symm)
    · fin_cases a <;> fin_cases b <;> simp_all [f, Ne.symm]
  · intro x y
    change G.Adj (f x) (f y) ↔ treeT81.Adj x y
    rcases x with i | a <;> rcases y with j | b
    · change G.Adj (s i) (s j) ↔ (pathGraph 8).Adj i j
      rw [hs.adj_iff, pathGraph_adj]
    · fin_cases b
      · dsimp [f]; simpa using hadj0 i
      · dsimp [f]; simp [hnadj1 i]
      · dsimp [f]; simpa using hadj4 i
      · dsimp [f]; simpa using hadj5 i
    · fin_cases a
      · dsimp [f]; rw [adj_comm]; simpa using hadj0 j
      · dsimp [f]; rw [adj_comm]; simp [hnadj1 j]
      · dsimp [f]; rw [adj_comm]; simpa using hadj4 j
      · dsimp [f]; rw [adj_comm]; simpa using hadj5 j
    · have h10 : G.Adj v₁ v₀ := h01.symm
      have hn40 : ¬ G.Adj w₄ v₀ := fun h ↦ hn04 h.symm
      have hn50 : ¬ G.Adj w₅ v₀ := fun h ↦ hn05 h.symm
      have hn41 : ¬ G.Adj w₄ v₁ := fun h ↦ hn14 h.symm
      have hn51 : ¬ G.Adj w₅ v₁ := fun h ↦ hn15 h.symm
      have hn54 : ¬ G.Adj w₅ w₄ := fun h ↦ hn45 h.symm
      fin_cases a <;> fin_cases b <;> dsimp [f] <;>
        first
        | exact iff_of_false (G.loopless.irrefl _) (by decide)
        | exact iff_of_true h01 (by decide) | exact iff_of_true h10 (by decide)
        | exact iff_of_false hn04 (by decide) | exact iff_of_false hn40 (by decide)
        | exact iff_of_false hn05 (by decide) | exact iff_of_false hn50 (by decide)
        | exact iff_of_false hn14 (by decide) | exact iff_of_false hn41 (by decide)
        | exact iff_of_false hn15 (by decide) | exact iff_of_false hn51 (by decide)
        | exact iff_of_false hn45 (by decide) | exact iff_of_false hn54 (by decide)

private lemma isIndContained_treeT82_of_spine_pendants {s : Fin 8 → V} (hs : IsInducedPathSeq G s)
    {v₀ v₁ w₃ : V}
    (hadj0 : ∀ k : Fin 8, G.Adj (s k) v₀ ↔ k = 2)
    (hnadj1 : ∀ k : Fin 8, ¬ G.Adj (s k) v₁)
    (hadj3 : ∀ k : Fin 8, G.Adj (s k) w₃ ↔ k = 3)
    (hdisj : ∀ k : Fin 8, s k ≠ v₀ ∧ s k ≠ v₁ ∧ s k ≠ w₃)
    (hnodup : List.Nodup [v₀, v₁, w₃]) (h01 : G.Adj v₀ v₁)
    (hn03 : ¬ G.Adj v₀ w₃) (hn13 : ¬ G.Adj v₁ w₃) :
    treeT82 ⊴ G := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true] at hnodup
  obtain ⟨⟨hne01, hne03⟩, hne13⟩ := hnodup
  let f : Fin 8 ⊕ Fin 3 → V := Sum.elim s ![v₀, v₁, w₃]
  refine ⟨{ toFun := f, inj' := ?_, map_rel_iff' := ?_ }⟩
  · rintro (i | a) (j | b) hij
    · exact congrArg Sum.inl (hs.injective hij)
    · fin_cases b
      · exact False.elim ((hdisj i).1 hij)
      · exact False.elim ((hdisj i).2.1 hij)
      · exact False.elim ((hdisj i).2.2 hij)
    · fin_cases a
      · exact False.elim ((hdisj j).1 hij.symm)
      · exact False.elim ((hdisj j).2.1 hij.symm)
      · exact False.elim ((hdisj j).2.2 hij.symm)
    · fin_cases a <;> fin_cases b <;> simp_all [f, Ne.symm]
  · intro x y
    change G.Adj (f x) (f y) ↔ treeT82.Adj x y
    rcases x with i | a <;> rcases y with j | b
    · change G.Adj (s i) (s j) ↔ (pathGraph 8).Adj i j
      rw [hs.adj_iff, pathGraph_adj]
    · fin_cases b
      · dsimp [f]; simpa using hadj0 i
      · dsimp [f]; simp [hnadj1 i]
      · dsimp [f]; simpa using hadj3 i
    · fin_cases a
      · dsimp [f]; rw [adj_comm]; simpa using hadj0 j
      · dsimp [f]; rw [adj_comm]; simp [hnadj1 j]
      · dsimp [f]; rw [adj_comm]; simpa using hadj3 j
    · have h10 : G.Adj v₁ v₀ := h01.symm
      have hn30 : ¬ G.Adj w₃ v₀ := fun h ↦ hn03 h.symm
      have hn31 : ¬ G.Adj w₃ v₁ := fun h ↦ hn13 h.symm
      fin_cases a <;> fin_cases b <;> dsimp [f] <;>
        first
        | exact iff_of_false (G.loopless.irrefl _) (by decide)
        | exact iff_of_true h01 (by decide) | exact iff_of_true h10 (by decide)
        | exact iff_of_false hn03 (by decide) | exact iff_of_false hn30 (by decide)
        | exact iff_of_false hn13 (by decide) | exact iff_of_false hn31 (by decide)

/-! ### 3. Structural Reductions Along Shortest Walks -/

private lemma not_adj_offPath_of_shortcut_four {u₀ v₀ : V} {p : G.Walk u₀ v₀}
    (hp : p.length = G.dist u₀ v₀) {a : Fin (p.length + 1) → V}
    (ha : ∀ k : Fin (p.length + 1), G.Adj (p.getVert k.1) (a k) ∧ a k ∉ p.support)
    {k m h : ℕ} (hk : k < p.length + 1) (hm : m < p.length + 1) (hh : h < p.length + 1)
    (hkm : G.Adj (a ⟨k, hk⟩) (a ⟨m, hm⟩)) (hmh : G.Adj (a ⟨m, hm⟩) (a ⟨h, hh⟩)) :
    h ≤ k + 4 := by
  rcases le_or_gt h k with hle | hlt
  · omega
  · let w : G.Walk (p.getVert k) (p.getVert h) :=
      .cons (ha ⟨k, hk⟩).1 (.cons hkm (.cons hmh (.cons (ha ⟨h, hh⟩).1.symm .nil)))
    have hd := dist_getVert_of_length_eq_dist hp hlt.le (by omega)
    have hle_w : G.dist (p.getVert k) (p.getVert h) ≤ 4 := dist_le w
    omega

private lemma treeT81_of_subseq_spine (hG : IsC3C4Free G) {u₀ v₀ : V} {p : G.Walk u₀ v₀}
    (hp : p.length = G.dist u₀ v₀) {a : Fin (p.length + 1) → V}
    (ha : ∀ r : Fin (p.length + 1), G.Adj (p.getVert r.1) (a r) ∧ a r ∉ p.support)
    {i₀ : ℕ} (hi₀_ge : 2 ≤ i₀) (hi₀_le : i₀ + 5 ≤ p.length) {y : V}
    (hy_not : y ∉ p.support) (hadj_y : G.Adj (a ⟨i₀, by omega⟩) y)
    (hny_spine : ∀ r : Fin 8, ¬ G.Adj (p.getVert (i₀ - 2 + r.1)) y)
    (hn02 : ¬ G.Adj (a ⟨i₀, by omega⟩) (a ⟨i₀ + 2, by omega⟩))
    (hn03 : ¬ G.Adj (a ⟨i₀, by omega⟩) (a ⟨i₀ + 3, by omega⟩))
    (hny2 : ¬ G.Adj y (a ⟨i₀ + 2, by omega⟩))
    (hny3 : ¬ G.Adj y (a ⟨i₀ + 3, by omega⟩)) :
    treeT81 ⊴ G := by
  let k0 : Fin (p.length + 1) := ⟨i₀, by omega⟩
  let k2 : Fin (p.length + 1) := ⟨i₀ + 2, by omega⟩
  let k3 : Fin (p.length + 1) := ⟨i₀ + 3, by omega⟩
  let s : Fin 8 → V := fun r ↦ p.getVert (i₀ - 2 + r.1)
  have hs : IsInducedPathSeq G s :=
    (isInducedPathSeq_getVert_of_length_eq_dist hp).subseq (a := i₀ - 2) (m := 8) (by omega)
  refine isIndContained_treeT81_of_spine_pendants hs
    (v₀ := a k0) (v₁ := y) (w₄ := a k2) (w₅ := a k3)
    (fun r ↦ by
      have := r.2; rw [adj_getVert_offPath_iff hG hp ha (by omega) k0, Fin.ext_iff]
      change i₀ - 2 + r.1 = i₀ ↔ r.1 = 2; omega)
    hny_spine
    (fun r ↦ by
      have := r.2; rw [adj_getVert_offPath_iff hG hp ha (by omega) k2, Fin.ext_iff]
      change i₀ - 2 + r.1 = i₀ + 2 ↔ r.1 = 4; omega)
    (fun r ↦ by
      have := r.2; rw [adj_getVert_offPath_iff hG hp ha (by omega) k3, Fin.ext_iff]
      change i₀ - 2 + r.1 = i₀ + 3 ↔ r.1 = 5; omega)
    (fun r ↦ ⟨fun h ↦ (ha k0).2 (h ▸ p.getVert_mem_support _),
      fun h ↦ hy_not (h ▸ p.getVert_mem_support _),
      fun h ↦ (ha k2).2 (h ▸ p.getVert_mem_support _),
      fun h ↦ (ha k3).2 (h ▸ p.getVert_mem_support _)⟩)
    ?_ hadj_y hn02 hn03 hny2 hny3
    (not_adj_offPath_of_invalid_gap hG hp ha _ _ (by omega))
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true, not_false_eq_true]
  exact ⟨⟨hadj_y.ne, ne_offPath hG hp ha _ _ (by omega), ne_offPath hG hp ha _ _ (by omega)⟩,
    ⟨by rintro rfl; exact hn02 hadj_y, by rintro rfl; exact hn03 hadj_y⟩,
    ne_offPath hG hp ha _ _ (by omega)⟩

private lemma treeT82_of_subseq_spine (hG : IsC3C4Free G) {u₀ v₀ : V} {p : G.Walk u₀ v₀}
    (hp : p.length = G.dist u₀ v₀) {a : Fin (p.length + 1) → V}
    (ha : ∀ r : Fin (p.length + 1), G.Adj (p.getVert r.1) (a r) ∧ a r ∉ p.support)
    {i₀ : ℕ} (hi₀_ge : 2 ≤ i₀) (hi₀_le : i₀ + 5 ≤ p.length) {y : V}
    (hy_not : y ∉ p.support) (hadj_y : G.Adj (a ⟨i₀, by omega⟩) y)
    (hny_spine : ∀ r : Fin 8, ¬ G.Adj (p.getVert (i₀ - 2 + r.1)) y)
    (hny1 : ¬ G.Adj y (a ⟨i₀ + 1, by omega⟩)) :
    treeT82 ⊴ G := by
  let k0 : Fin (p.length + 1) := ⟨i₀, by omega⟩
  let k1 : Fin (p.length + 1) := ⟨i₀ + 1, by omega⟩
  have hn01 : ¬ G.Adj (a k0) (a k1) := not_adj_offPath_of_invalid_gap hG hp ha _ _ (by omega)
  let s : Fin 8 → V := fun r ↦ p.getVert (i₀ - 2 + r.1)
  have hs : IsInducedPathSeq G s :=
    (isInducedPathSeq_getVert_of_length_eq_dist hp).subseq (a := i₀ - 2) (m := 8) (by omega)
  refine isIndContained_treeT82_of_spine_pendants hs
    (v₀ := a k0) (v₁ := y) (w₃ := a k1)
    (fun r ↦ by
      have := r.2; rw [adj_getVert_offPath_iff hG hp ha (by omega) k0, Fin.ext_iff]
      change i₀ - 2 + r.1 = i₀ ↔ r.1 = 2; omega)
    hny_spine
    (fun r ↦ by
      have := r.2; rw [adj_getVert_offPath_iff hG hp ha (by omega) k1, Fin.ext_iff]
      change i₀ - 2 + r.1 = i₀ + 1 ↔ r.1 = 3; omega)
    (fun r ↦ ⟨fun h ↦ (ha k0).2 (h ▸ p.getVert_mem_support _),
      fun h ↦ hy_not (h ▸ p.getVert_mem_support _),
      fun h ↦ (ha k1).2 (h ▸ p.getVert_mem_support _)⟩)
    ?_ hadj_y hn01 hny1
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true, not_false_eq_true]
  exact ⟨⟨hadj_y.ne, ne_offPath hG hp ha _ _ (by omega)⟩, by rintro rfl; exact hn01 hadj_y⟩

private lemma treeT81_of_cons_spine (hG : IsC3C4Free G) {u₀ v₀ : V} {p : G.Walk u₀ v₀}
    (hp : p.length = G.dist u₀ v₀) {a : Fin (p.length + 1) → V}
    (ha : ∀ r : Fin (p.length + 1), G.Adj (p.getVert r.1) (a r) ∧ a r ∉ p.support)
    {m : ℕ} (hm1 : 1 ≤ m) (hm6 : m + 6 ≤ p.length)
    (hadj : G.Adj (a ⟨m + 1, by omega⟩) (a ⟨m - 1, by omega⟩))
    (hn_m_3 : ¬ G.Adj (a ⟨m, by omega⟩) (a ⟨m + 3, by omega⟩))
    (hn_1_3 : ¬ G.Adj (a ⟨m + 1, by omega⟩) (a ⟨m + 3, by omega⟩)) :
    treeT81 ⊴ G := by
  let im1 : Fin (p.length + 1) := ⟨m - 1, by omega⟩
  let i0 : Fin (p.length + 1) := ⟨m, by omega⟩
  let ip1 : Fin (p.length + 1) := ⟨m + 1, by omega⟩
  let ip3 : Fin (p.length + 1) := ⟨m + 3, by omega⟩
  let ip4 : Fin (p.length + 1) := ⟨m + 4, by omega⟩
  have hn_1_4 : ¬ G.Adj (a ip1) (a ip4) := fun h ↦ by
    have := not_adj_offPath_of_shortcut_four hp ha _ _ _ hadj.symm h; omega
  let s : Fin 8 → V := Fin.cons (a i0) (fun r : Fin 7 ↦ p.getVert (m + r.1))
  have hs : IsInducedPathSeq G s :=
    isInducedPathSeq_cons_offPath hG hp ha (by decide) (by omega)
  refine isIndContained_treeT81_of_spine_pendants hs
    (v₀ := a ip1) (v₁ := a im1) (w₄ := a ip3) (w₅ := a ip4) ?_ ?_ ?_ ?_ ?_ ?_
    hadj hn_1_3 hn_1_4
    (not_adj_offPath_of_invalid_gap hG hp ha _ _ (by omega))
    (not_adj_offPath_of_invalid_gap hG hp ha _ _ (by omega))
    (not_adj_offPath_of_invalid_gap hG hp ha _ _ (by omega))
  · intro r; refine Fin.cases ?_ (fun r' ↦ ?_) r
    · dsimp only [s, Fin.cons_zero]
      exact iff_of_false (not_adj_offPath_of_invalid_gap hG hp ha _ _ (by omega)) (by decide)
    · have := r'.2; simp only [s, Fin.cons_succ, Fin.ext_iff, Fin.val_succ]
      rw [adj_getVert_offPath_iff hG hp ha (by omega) ip1]
      change m + r'.1 = m + 1 ↔ r'.1 + 1 = 2; omega
  · intro r; refine Fin.cases ?_ (fun r' ↦ ?_) r
    · exact not_adj_offPath_of_invalid_gap hG hp ha _ _ (by omega)
    · have := r'.2; simp only [s, Fin.cons_succ]
      rw [adj_getVert_offPath_iff hG hp ha (by omega) im1]
      change m + r'.1 ≠ m - 1; omega
  · intro r; refine Fin.cases ?_ (fun r' ↦ ?_) r
    · dsimp only [s, Fin.cons_zero]; exact iff_of_false hn_m_3 (by decide)
    · have := r'.2; simp only [s, Fin.cons_succ, Fin.ext_iff, Fin.val_succ]
      rw [adj_getVert_offPath_iff hG hp ha (by omega) ip3]
      change m + r'.1 = m + 3 ↔ r'.1 + 1 = 4; omega
  · intro r; refine Fin.cases ?_ (fun r' ↦ ?_) r
    · dsimp only [s, Fin.cons_zero]
      exact iff_of_false (not_adj_offPath_of_invalid_gap hG hp ha _ _ (by omega)) (by decide)
    · have := r'.2; simp only [s, Fin.cons_succ, Fin.ext_iff, Fin.val_succ]
      rw [adj_getVert_offPath_iff hG hp ha (by omega) ip4]
      change m + r'.1 = m + 4 ↔ r'.1 + 1 = 5; omega
  · intro r; refine Fin.cases ?_ (fun r' ↦ ?_) r
    · dsimp only [s, Fin.cons_zero]
      exact ⟨ne_offPath hG hp ha _ _ (by omega), ne_offPath hG hp ha _ _ (by omega),
        ne_offPath hG hp ha _ _ (by omega), ne_offPath hG hp ha _ _ (by omega)⟩
    · exact ⟨fun h ↦ (ha ip1).2 (h ▸ p.getVert_mem_support _),
        fun h ↦ (ha im1).2 (h ▸ p.getVert_mem_support _),
        fun h ↦ (ha ip3).2 (h ▸ p.getVert_mem_support _),
        fun h ↦ (ha ip4).2 (h ▸ p.getVert_mem_support _)⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
      and_true, not_false_eq_true]
    exact ⟨⟨ne_offPath hG hp ha _ _ (by omega), ne_offPath hG hp ha _ _ (by omega),
        ne_offPath hG hp ha _ _ (by omega)⟩,
      ⟨ne_offPath hG hp ha _ _ (by omega), ne_offPath hG hp ha _ _ (by omega)⟩,
      ne_offPath hG hp ha _ _ (by omega)⟩

private lemma treeT81_and_treeT82_of_adj_offPath_three_right (hG : IsC3C4Free G) {u₀ v₀ : V}
    {p : G.Walk u₀ v₀} (hp : p.length = G.dist u₀ v₀) {a : Fin (p.length + 1) → V}
    (ha : ∀ r : Fin (p.length + 1), G.Adj (p.getVert r.1) (a r) ∧ a r ∉ p.support)
    {k : ℕ} (hk8 : k + 8 ≤ p.length)
    (hadj : G.Adj (a ⟨k, by omega⟩) (a ⟨k + 3, by omega⟩)) :
    treeT81 ⊴ G ∧ treeT82 ⊴ G := by
  let ik : Fin (p.length + 1) := ⟨k, by omega⟩
  have hny_spine : ∀ r : Fin 8, ¬ G.Adj (p.getVert ((k + 3) - 2 + r.1)) (a ik) := fun r h ↦ by
    have := r.2; rw [adj_getVert_offPath_iff hG hp ha (by omega) ik] at h
    change (k + 3) - 2 + r.1 = k at h; omega
  refine ⟨treeT81_of_subseq_spine hG hp ha (i₀ := k + 3) (by omega) (by omega)
    (ha ik).2 hadj.symm hny_spine
    (fun h ↦ by have := not_adj_offPath_of_shortcut_four hp ha _ _ _ hadj h; omega)
    (fun h ↦ by have := not_adj_offPath_of_shortcut_four hp ha _ _ _ hadj h; omega)
    (not_adj_offPath_of_invalid_gap hG hp ha _ _ (by omega))
    (not_adj_offPath_of_invalid_gap hG hp ha _ _ (by omega)),
    treeT82_of_subseq_spine hG hp ha (i₀ := k + 3) (by omega) (by omega)
      (ha ik).2 hadj.symm hny_spine
      (not_adj_offPath_of_invalid_gap hG hp ha _ _ (by omega))⟩

private lemma treeT81_and_treeT82_of_adj_offPath_three_left (hG : IsC3C4Free G) {u₀ v₀ : V}
    {p : G.Walk u₀ v₀} (hp : p.length = G.dist u₀ v₀) {a : Fin (p.length + 1) → V}
    (ha : ∀ r : Fin (p.length + 1), G.Adj (p.getVert r.1) (a r) ∧ a r ∉ p.support)
    {k : ℕ} (hk5 : 5 ≤ k) (hk3 : k + 3 ≤ p.length)
    (hadj : G.Adj (a ⟨k, by omega⟩) (a ⟨k + 3, by omega⟩)) :
    treeT81 ⊴ G ∧ treeT82 ⊴ G := by
  have hlen_rev := p.length_reverse
  let k' : ℕ := p.length - (k + 3)
  have hk'8 : k' + 8 ≤ p.reverse.length := by omega
  have heq1 : revOffPath p a ⟨k', by omega⟩ = a ⟨k + 3, by omega⟩ := by
    dsimp [revOffPath, k']; congr 1; exact Fin.ext (show p.length - (p.length - (k + 3)) = k + 3
      by omega)
  have heq2 : revOffPath p a ⟨k' + 3, by omega⟩ = a ⟨k, by omega⟩ := by
    dsimp [revOffPath, k']; congr 1; exact Fin.ext (show p.length - (p.length - (k + 3) + 3) = k
      by omega)
  exact treeT81_and_treeT82_of_adj_offPath_three_right hG (length_reverse_eq_dist hp)
    (revOffPath_spec ha) hk'8 (by rw [heq1, heq2]; exact hadj.symm)

/-- Along a shortest walk `p` in a $\{C_3, C_4\}$-free graph, if `5 ≤ i`, `i + 5 ≤ p.length`, and
some neighbor `y ≠ p.getVert i` of `a i` is adjacent to `p.getVert j` with `|i - j| ≥ 3`, then
both `treeT81 ⊴ G` and `treeT82 ⊴ G` hold. -/
theorem isIndContained_treeT81_and_treeT82_of_three_le_natAbs (hG : IsC3C4Free G) {u₀ v₀ : V}
    {p : G.Walk u₀ v₀} (hp : p.length = G.dist u₀ v₀) {a : Fin (p.length + 1) → V}
    (ha : ∀ k : Fin (p.length + 1), G.Adj (p.getVert k.1) (a k) ∧ a k ∉ p.support)
    {i j : ℕ} (hi_ge : 5 ≤ i) (hi_le : i + 5 ≤ p.length) (hj_le : j ≤ p.length)
    {y : V} (hy : y ∈ G.neighborSet (a ⟨i, by omega⟩) \ {p.getVert i})
    (hyj : G.Adj y (p.getVert j)) (hdiff : 3 ≤ Int.natAbs ((i : ℤ) - (j : ℤ))) :
    treeT81 ⊴ G ∧ treeT82 ⊴ G := by
  classical
  have hy_not : y ∉ p.support := offPath_mem_not_support hG hp ha hy
  let jf : Fin (p.length + 1) := ⟨j, by omega⟩
  let ifin : Fin (p.length + 1) := ⟨i, by omega⟩
  have hij_ne : ifin ≠ jf := Fin.ne_of_val_ne (show i ≠ j by omega)
  let a' : Fin (p.length + 1) → V := Function.update a jf y
  have ha' : ∀ k : Fin (p.length + 1), G.Adj (p.getVert k.1) (a' k) ∧ a' k ∉ p.support := by
    intro k; by_cases hkj : k = jf
    · subst hkj; simp [a', jf, hyj.symm, hy_not]
    · simp [a', hkj, ha k]
  have hadj' : G.Adj (a' ifin) (a' jf) := by
    dsimp only [a']; rw [Function.update_of_ne hij_ne, Function.update_self]; exact hy.1
  rcases le_or_gt j i with hji | hij
  · have hlt : jf < ifin := Fin.mk_lt_mk.mpr (by omega)
    have h23 := two_le_sub_and_sub_le_three_of_adj_offPath hG hp ha' hlt hadj'.symm
    change 2 ≤ i - j ∧ i - j ≤ 3 at h23
    have hj_eq : i = j + 3 := by omega
    subst hj_eq
    exact treeT81_and_treeT82_of_adj_offPath_three_right hG hp ha' (by omega) hadj'.symm
  · have hlt : ifin < jf := Fin.mk_lt_mk.mpr hij
    have h23 := two_le_sub_and_sub_le_three_of_adj_offPath hG hp ha' hlt hadj'
    change 2 ≤ j - i ∧ j - i ≤ 3 at h23
    have hj_eq : j = i + 3 := by omega
    subst hj_eq
    exact treeT81_and_treeT82_of_adj_offPath_three_left hG hp ha' hi_ge (by omega) hadj'

private lemma treeT81_of_adj_offPath_three_ge_four (hG : IsC3C4Free G) {u₀ v₀ : V}
    {p : G.Walk u₀ v₀} (hp : p.length = G.dist u₀ v₀) {a : Fin (p.length + 1) → V}
    (ha : ∀ r : Fin (p.length + 1), G.Adj (p.getVert r.1) (a r) ∧ a r ∉ p.support)
    {k : ℕ} (hk4 : 4 ≤ k) (hk3 : k + 3 ≤ p.length)
    (hadj : G.Adj (a ⟨k, by omega⟩) (a ⟨k + 3, by omega⟩)) :
    treeT81 ⊴ G := by
  rcases le_or_gt 5 k with hk5 | hk_lt
  · exact (treeT81_and_treeT82_of_adj_offPath_three_left hG hp ha hk5 hk3 hadj).1
  obtain rfl : k = 4 := by omega
  let i0 : Fin (p.length + 1) := ⟨0, by omega⟩
  let i1 : Fin (p.length + 1) := ⟨1, by omega⟩
  let i2 : Fin (p.length + 1) := ⟨2, by omega⟩
  let i4 : Fin (p.length + 1) := ⟨4, by omega⟩
  let i7 : Fin (p.length + 1) := ⟨7, by omega⟩
  have hn14 : ¬ G.Adj (a i1) (a i4) := fun h ↦ by
    have := not_adj_offPath_of_shortcut_four hp ha _ _ _ h hadj; omega
  have hn24 : ¬ G.Adj (a i2) (a i4) := fun h ↦ by
    have := not_adj_offPath_of_shortcut_four hp ha _ _ _ h hadj; omega
  by_cases h02 : G.Adj (a i0) (a i2)
  · exact treeT81_of_cons_spine hG hp ha (m := 1) (by omega) (by omega) h02.symm hn14 hn24
  · let s₀ : Fin 8 → V := Fin.cons (a i0) (fun r : Fin 7 ↦ p.getVert (0 + r.1))
    have hs : IsInducedPathSeq G (s₀ ∘ Fin.rev) :=
      (isInducedPathSeq_cons_offPath hG hp ha (by decide) (by omega)).comp_rev
    have hs_eq : ∀ r : Fin 8, r ≠ 7 → (s₀ ∘ Fin.rev) r = p.getVert (6 - r.1) := by
      intro r hr
      obtain ⟨t, ht, hval⟩ := eq_succ_rev_of_ne_seven hr
      simp [s₀, ht, hval]
    have hs7 : (s₀ ∘ Fin.rev) 7 = a i0 := by simp [s₀]
    refine isIndContained_treeT81_of_spine_pendants hs
      (v₀ := a i4) (v₁ := a i7) (w₄ := a i2) (w₅ := a i1) ?_ ?_ ?_ ?_ ?_
      ?_ hadj (fun h ↦ hn24 h.symm) (fun h ↦ hn14 h.symm)
      (not_adj_offPath_of_invalid_gap hG hp ha _ _ (by decide))
      (not_adj_offPath_of_invalid_gap hG hp ha _ _ (by decide))
      (not_adj_offPath_of_invalid_gap hG hp ha _ _ (by decide))
    · intro r; by_cases hr : r = 7
      · subst hr; rw [hs7]
        exact iff_of_false (not_adj_offPath_of_invalid_gap hG hp ha _ _ (by decide)) (by decide)
      · rw [hs_eq r hr, adj_getVert_offPath_iff hG hp ha (by omega) i4, Fin.ext_iff]
        have := Fin.val_ne_of_ne hr; change 6 - r.1 = 4 ↔ r.1 = 2; omega
    · intro r; by_cases hr : r = 7
      · subst hr; rw [hs7]; exact not_adj_offPath_of_invalid_gap hG hp ha _ _ (by decide)
      · rw [hs_eq r hr, adj_getVert_offPath_iff hG hp ha (by omega) i7]
        change 6 - r.1 ≠ 7; omega
    · intro r; by_cases hr : r = 7
      · subst hr; rw [hs7]; exact iff_of_false h02 (by decide)
      · rw [hs_eq r hr, adj_getVert_offPath_iff hG hp ha (by omega) i2, Fin.ext_iff]
        have := Fin.val_ne_of_ne hr; change 6 - r.1 = 2 ↔ r.1 = 4; omega
    · intro r; by_cases hr : r = 7
      · subst hr; rw [hs7]
        exact iff_of_false (not_adj_offPath_of_invalid_gap hG hp ha _ _ (by decide)) (by decide)
      · rw [hs_eq r hr, adj_getVert_offPath_iff hG hp ha (by omega) i1, Fin.ext_iff]
        have := Fin.val_ne_of_ne hr; change 6 - r.1 = 1 ↔ r.1 = 5; omega
    · intro r; by_cases hr : r = 7
      · subst hr; rw [hs7]
        exact ⟨ne_offPath hG hp ha _ _ (by decide), ne_offPath hG hp ha _ _ (by decide),
          ne_offPath hG hp ha _ _ (by decide), ne_offPath hG hp ha _ _ (by decide)⟩
      · rw [hs_eq r hr]
        exact ⟨fun h ↦ (ha i4).2 (h ▸ p.getVert_mem_support _),
          fun h ↦ (ha i7).2 (h ▸ p.getVert_mem_support _),
          fun h ↦ (ha i2).2 (h ▸ p.getVert_mem_support _),
          fun h ↦ (ha i1).2 (h ▸ p.getVert_mem_support _)⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
        and_true, not_false_eq_true]
      exact ⟨⟨ne_offPath hG hp ha _ _ (by decide), ne_offPath hG hp ha _ _ (by decide),
          ne_offPath hG hp ha _ _ (by decide)⟩,
        ⟨ne_offPath hG hp ha _ _ (by decide), ne_offPath hG hp ha _ _ (by decide)⟩,
        ne_offPath hG hp ha _ _ (by decide)⟩

private lemma treeT82_of_adj_offPath_three_seven (hG : IsC3C4Free G) {u₀ v₀ : V}
    {p : G.Walk u₀ v₀} (hp : p.length = G.dist u₀ v₀) {a : Fin (p.length + 1) → V}
    (ha : ∀ r : Fin (p.length + 1), G.Adj (p.getVert r.1) (a r) ∧ a r ∉ p.support)
    {k : ℕ} (hk1 : 1 ≤ k) (hk7 : k + 7 ≤ p.length)
    (hadj : G.Adj (a ⟨k, by omega⟩) (a ⟨k + 3, by omega⟩)) :
    treeT82 ⊴ G := by
  let ik : Fin (p.length + 1) := ⟨k, by omega⟩
  let i3 : Fin (p.length + 1) := ⟨k + 3, by omega⟩
  let i4 : Fin (p.length + 1) := ⟨k + 4, by omega⟩
  let i7 : Fin (p.length + 1) := ⟨k + 7, by omega⟩
  by_cases h47 : G.Adj (a i4) (a i7)
  · exact (treeT81_and_treeT82_of_adj_offPath_three_left hG hp ha (k := k + 4)
      (by omega) (by omega) h47).2
  · have hlen_rev := p.length_reverse
    let m : ℕ := p.length - (k + 7)
    let s : Fin 8 → V :=
      (Fin.cons (revOffPath p a ⟨m, by omega⟩)
        (fun r : Fin 7 ↦ p.reverse.getVert (m + r.1))) ∘ Fin.rev
    have hs : IsInducedPathSeq G s :=
      (isInducedPathSeq_cons_offPath hG (length_reverse_eq_dist hp) (revOffPath_spec ha)
        (by decide) (by omega)).comp_rev
    have hs_eq : ∀ r : Fin 8, r ≠ 7 → s r = p.getVert (k + 1 + r.1) := by
      intro r hr
      obtain ⟨t, ht, hval⟩ := eq_succ_rev_of_ne_seven hr
      simp only [s, Function.comp_apply, ht, Fin.cons_succ, Walk.getVert_reverse]
      congr 1; omega
    have hs7 : s 7 = a i7 := by
      simp only [s, Function.comp_apply, show (7 : Fin 8).rev = 0 from rfl, Fin.cons_zero,
        revOffPath]
      congr 1; exact Fin.ext (show p.length - m = k + 7 by omega)
    refine isIndContained_treeT82_of_spine_pendants hs
      (v₀ := a i3) (v₁ := a ik) (w₃ := a i4) ?_ ?_ ?_ ?_ ?_ hadj.symm
      (not_adj_offPath_of_invalid_gap hG hp ha _ _ (by omega))
      (not_adj_offPath_of_invalid_gap hG hp ha _ _ (by omega))
    · intro r; by_cases hr : r = 7
      · subst hr; rw [hs7]
        exact iff_of_false (not_adj_offPath_of_invalid_gap hG hp ha _ _ (by omega)) (by decide)
      · have := r.2; rw [hs_eq r hr, adj_getVert_offPath_iff hG hp ha (by omega) i3, Fin.ext_iff]
        change k + 1 + r.1 = k + 3 ↔ r.1 = 2; omega
    · intro r; by_cases hr : r = 7
      · subst hr; rw [hs7]; exact not_adj_offPath_of_invalid_gap hG hp ha _ _ (by omega)
      · have := r.2; rw [hs_eq r hr, adj_getVert_offPath_iff hG hp ha (by omega) ik]
        change k + 1 + r.1 ≠ k; omega
    · intro r; by_cases hr : r = 7
      · subst hr; rw [hs7]; exact iff_of_false (fun h ↦ h47 h.symm) (by decide)
      · have := r.2; rw [hs_eq r hr, adj_getVert_offPath_iff hG hp ha (by omega) i4, Fin.ext_iff]
        change k + 1 + r.1 = k + 4 ↔ r.1 = 3; omega
    · intro r; by_cases hr : r = 7
      · subst hr; rw [hs7]
        exact ⟨ne_offPath hG hp ha _ _ (by omega), ne_offPath hG hp ha _ _ (by omega),
          ne_offPath hG hp ha _ _ (by omega)⟩
      · rw [hs_eq r hr]
        exact ⟨fun h ↦ (ha i3).2 (h ▸ p.getVert_mem_support _),
          fun h ↦ (ha ik).2 (h ▸ p.getVert_mem_support _),
          fun h ↦ (ha i4).2 (h ▸ p.getVert_mem_support _)⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
        and_true, not_false_eq_true]
      exact ⟨⟨ne_offPath hG hp ha _ _ (by omega), ne_offPath hG hp ha _ _ (by omega)⟩,
        ne_offPath hG hp ha _ _ (by omega)⟩

private lemma treeT81_of_adj_sub_two_not_adj_add_two (hG : IsC3C4Free G) {u₀ v₀ : V}
    {p : G.Walk u₀ v₀} (hp : p.length = G.dist u₀ v₀) {a : Fin (p.length + 1) → V}
    (ha : ∀ k : Fin (p.length + 1), G.Adj (p.getVert k.1) (a k) ∧ a k ∉ p.support)
    {i : ℕ} (hi_ge : 5 ≤ i) (hi_le : i + 5 ≤ p.length)
    (hadj : G.Adj (a ⟨i, by omega⟩) (a ⟨i - 2, by omega⟩))
    (hnadj : ¬ G.Adj (a ⟨i, by omega⟩) (a ⟨i + 2, by omega⟩)) :
    treeT81 ⊴ G := by
  have heq_p2 : (⟨(i - 1) + 3, by omega⟩ : Fin (p.length + 1)) = ⟨i + 2, by omega⟩ :=
    Fin.ext (show (i - 1) + 3 = i + 2 by omega)
  have heq_0 : (⟨(i - 1) + 1, by omega⟩ : Fin (p.length + 1)) = ⟨i, by omega⟩ :=
    Fin.ext (show (i - 1) + 1 = i by omega)
  have heq_m2 : (⟨(i - 1) - 1, by omega⟩ : Fin (p.length + 1)) = ⟨i - 2, by omega⟩ :=
    Fin.ext (show (i - 1) - 1 = i - 2 by omega)
  by_cases hm1_p2 : G.Adj (a ⟨i - 1, by omega⟩) (a ⟨i + 2, by omega⟩)
  · exact treeT81_of_adj_offPath_three_ge_four hG hp ha (k := i - 1) (by omega) (by omega)
      (by rwa [heq_p2])
  · exact treeT81_of_cons_spine hG hp ha (m := i - 1) (by omega) (by omega)
      (by rwa [heq_0, heq_m2]) (by rwa [heq_p2]) (by rwa [heq_0, heq_p2])

/-- Along a shortest walk `p` in a $\{C_3, C_4\}$-free graph, if `5 ≤ i`, `i + 5 ≤ p.length`, and
`a i` is adjacent to exactly one of `a (i + 2)` and `a (i - 2)`, then `treeT81 ⊴ G`. -/
theorem isIndContained_treeT81_of_adj_offPath_two_xor (hG : IsC3C4Free G) {u₀ v₀ : V}
    {p : G.Walk u₀ v₀} (hp : p.length = G.dist u₀ v₀) {a : Fin (p.length + 1) → V}
    (ha : ∀ k : Fin (p.length + 1), G.Adj (p.getVert k.1) (a k) ∧ a k ∉ p.support)
    {i : ℕ} (hi_ge : 5 ≤ i) (hi_le : i + 5 ≤ p.length)
    (h : (G.Adj (a ⟨i, by omega⟩) (a ⟨i + 2, by omega⟩) ∧
        ¬ G.Adj (a ⟨i, by omega⟩) (a ⟨i - 2, by omega⟩)) ∨
      (G.Adj (a ⟨i, by omega⟩) (a ⟨i - 2, by omega⟩) ∧
        ¬ G.Adj (a ⟨i, by omega⟩) (a ⟨i + 2, by omega⟩))) :
    treeT81 ⊴ G := by
  rcases h with ⟨hadj, hnadj⟩ | ⟨hadj, hnadj⟩
  · have hlen_rev := p.length_reverse
    let i' : ℕ := p.length - i
    have heq0 : revOffPath p a ⟨i', by omega⟩ = a ⟨i, by omega⟩ := by
      dsimp [revOffPath, i']; congr 1
      exact Fin.ext (show p.length - (p.length - i) = i by omega)
    have heqm2 : revOffPath p a ⟨i' - 2, by omega⟩ = a ⟨i + 2, by omega⟩ := by
      dsimp [revOffPath, i']; congr 1
      exact Fin.ext (show p.length - (p.length - i - 2) = i + 2 by omega)
    have heqp2 : revOffPath p a ⟨i' + 2, by omega⟩ = a ⟨i - 2, by omega⟩ := by
      dsimp [revOffPath, i']; congr 1
      exact Fin.ext (show p.length - (p.length - i + 2) = i - 2 by omega)
    exact treeT81_of_adj_sub_two_not_adj_add_two hG (length_reverse_eq_dist hp)
      (revOffPath_spec ha) (i := i') (by omega) (by omega)
      (by rwa [heq0, heqm2]) (by rwa [heq0, heqp2])
  · exact treeT81_of_adj_sub_two_not_adj_add_two hG hp ha hi_ge hi_le hadj hnadj

private lemma treeT82_of_adj_sub_two_not_adj_one (hG : IsC3C4Free G) {u₀ v₀ : V}
    {p : G.Walk u₀ v₀} (hp : p.length = G.dist u₀ v₀) {a : Fin (p.length + 1) → V}
    (ha : ∀ k : Fin (p.length + 1), G.Adj (p.getVert k.1) (a k) ∧ a k ∉ p.support)
    {i : ℕ} (hi_ge : 5 ≤ i) (hi_le : i + 5 ≤ p.length)
    (hadj : G.Adj (a ⟨i, by omega⟩) (a ⟨i - 2, by omega⟩))
    (hnadj : ¬ G.Adj (a ⟨i - 1, by omega⟩) (a ⟨i + 1, by omega⟩)) :
    treeT82 ⊴ G := by
  let im2 : Fin (p.length + 1) := ⟨i - 2, by omega⟩
  let im1 : Fin (p.length + 1) := ⟨i - 1, by omega⟩
  let i0 : Fin (p.length + 1) := ⟨i, by omega⟩
  let ip1 : Fin (p.length + 1) := ⟨i + 1, by omega⟩
  have heq_p1 : (⟨(i - 2) + 3, by omega⟩ : Fin (p.length + 1)) = ip1 :=
    Fin.ext (show (i - 2) + 3 = i + 1 by omega)
  by_cases hm2_p1 : G.Adj (a im2) (a ip1)
  · exact treeT82_of_adj_offPath_three_seven hG hp ha (k := i - 2) (by omega) (by omega)
      (by rwa [heq_p1])
  let s : Fin 8 → V := Fin.cons (a im1) (fun r : Fin 7 ↦ p.getVert (i - 1 + r.1))
  have hs : IsInducedPathSeq G s :=
    isInducedPathSeq_cons_offPath hG hp ha (by decide) (by omega)
  refine isIndContained_treeT82_of_spine_pendants hs
    (v₀ := a i0) (v₁ := a im2) (w₃ := a ip1) ?_ ?_ ?_ ?_ ?_
    hadj (not_adj_offPath_of_invalid_gap hG hp ha _ _ (by omega)) hm2_p1
  · intro r; refine Fin.cases ?_ (fun r' ↦ ?_) r
    · dsimp only [s, Fin.cons_zero]
      exact iff_of_false (not_adj_offPath_of_invalid_gap hG hp ha _ _ (by omega)) (by decide)
    · have := r'.2; simp only [s, Fin.cons_succ, Fin.ext_iff, Fin.val_succ]
      rw [adj_getVert_offPath_iff hG hp ha (by omega) i0]
      change i - 1 + r'.1 = i ↔ r'.1 + 1 = 2; omega
  · intro r; refine Fin.cases ?_ (fun r' ↦ ?_) r
    · exact not_adj_offPath_of_invalid_gap hG hp ha _ _ (by omega)
    · have := r'.2; simp only [s, Fin.cons_succ]
      rw [adj_getVert_offPath_iff hG hp ha (by omega) im2]
      change i - 1 + r'.1 ≠ i - 2; omega
  · intro r; refine Fin.cases ?_ (fun r' ↦ ?_) r
    · dsimp only [s, Fin.cons_zero]; exact iff_of_false hnadj (by decide)
    · have := r'.2; simp only [s, Fin.cons_succ, Fin.ext_iff, Fin.val_succ]
      rw [adj_getVert_offPath_iff hG hp ha (by omega) ip1]
      change i - 1 + r'.1 = i + 1 ↔ r'.1 + 1 = 3; omega
  · intro r; refine Fin.cases ?_ (fun r' ↦ ?_) r
    · dsimp only [s, Fin.cons_zero]
      exact ⟨ne_offPath hG hp ha _ _ (by omega), ne_offPath hG hp ha _ _ (by omega),
        ne_offPath hG hp ha _ _ (by omega)⟩
    · exact ⟨fun h ↦ (ha i0).2 (h ▸ p.getVert_mem_support _),
        fun h ↦ (ha im2).2 (h ▸ p.getVert_mem_support _),
        fun h ↦ (ha ip1).2 (h ▸ p.getVert_mem_support _)⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
      and_true, not_false_eq_true]
    exact ⟨⟨ne_offPath hG hp ha _ _ (by omega), ne_offPath hG hp ha _ _ (by omega)⟩,
      ne_offPath hG hp ha _ _ (by omega)⟩

/-- Along a shortest walk `p` in a $\{C_3, C_4\}$-free graph, if `5 ≤ i`, `i + 5 ≤ p.length`, `a i`
is adjacent to `a (i + 2)` or `a (i - 2)`, and `a (i - 1)` is not adjacent to `a (i + 1)`, then
`treeT82 ⊴ G`. -/
theorem isIndContained_treeT82_of_adj_offPath_two_of_not_adj_one (hG : IsC3C4Free G) {u₀ v₀ : V}
    {p : G.Walk u₀ v₀} (hp : p.length = G.dist u₀ v₀) {a : Fin (p.length + 1) → V}
    (ha : ∀ k : Fin (p.length + 1), G.Adj (p.getVert k.1) (a k) ∧ a k ∉ p.support)
    {i : ℕ} (hi_ge : 5 ≤ i) (hi_le : i + 5 ≤ p.length)
    (hadj : G.Adj (a ⟨i, by omega⟩) (a ⟨i + 2, by omega⟩) ∨
      G.Adj (a ⟨i, by omega⟩) (a ⟨i - 2, by omega⟩))
    (hnadj : ¬ G.Adj (a ⟨i - 1, by omega⟩) (a ⟨i + 1, by omega⟩)) :
    treeT82 ⊴ G := by
  rcases hadj with hadj_add | hadj_sub
  · have hlen_rev := p.length_reverse
    let i' : ℕ := p.length - i
    have heq0 : revOffPath p a ⟨i', by omega⟩ = a ⟨i, by omega⟩ := by
      dsimp [revOffPath, i']; congr 1
      exact Fin.ext (show p.length - (p.length - i) = i by omega)
    have heqm2 : revOffPath p a ⟨i' - 2, by omega⟩ = a ⟨i + 2, by omega⟩ := by
      dsimp [revOffPath, i']; congr 1
      exact Fin.ext (show p.length - (p.length - i - 2) = i + 2 by omega)
    have heqm1 : revOffPath p a ⟨i' - 1, by omega⟩ = a ⟨i + 1, by omega⟩ := by
      dsimp [revOffPath, i']; congr 1
      exact Fin.ext (show p.length - (p.length - i - 1) = i + 1 by omega)
    have heqp1 : revOffPath p a ⟨i' + 1, by omega⟩ = a ⟨i - 1, by omega⟩ := by
      dsimp [revOffPath, i']; congr 1
      exact Fin.ext (show p.length - (p.length - i + 1) = i - 1 by omega)
    exact treeT82_of_adj_sub_two_not_adj_one hG (length_reverse_eq_dist hp)
      (revOffPath_spec ha) (i := i') (by omega) (by omega)
      (by rwa [heq0, heqm2]) (by rw [heqm1, heqp1, adj_comm]; exact hnadj)
  · exact treeT82_of_adj_sub_two_not_adj_one hG hp ha hi_ge hi_le hadj_sub hnadj

private lemma false_of_adj_offPath_chain_three {u₀ v₀ : V} {p : G.Walk u₀ v₀}
    (hp : p.length = G.dist u₀ v₀) {a : Fin (p.length + 1) → V}
    (ha : ∀ k : Fin (p.length + 1), G.Adj (p.getVert k.1) (a k) ∧ a k ∉ p.support)
    {j : ℕ} (hj2 : 2 ≤ j) (hj4 : j + 4 ≤ p.length)
    (h1 : G.Adj (a ⟨j - 2, by omega⟩) (a ⟨j, by omega⟩))
    (h2 : G.Adj (a ⟨j, by omega⟩) (a ⟨j + 2, by omega⟩))
    (h3 : G.Adj (a ⟨j + 2, by omega⟩) (a ⟨j + 4, by omega⟩)) :
    False := by
  let w : G.Walk (p.getVert (j - 2)) (p.getVert (j + 4)) :=
    .cons (ha ⟨j - 2, by omega⟩).1
      (.cons h1 (.cons h2 (.cons h3 (.cons (ha ⟨j + 4, by omega⟩).1.symm .nil))))
  have hd := dist_getVert_of_length_eq_dist hp (i := j - 2) (j := j + 4) (by omega) hj4
  have hle : G.dist (p.getVert (j - 2)) (p.getVert (j + 4)) ≤ 5 := dist_le w
  omega

private lemma exists_sub_two_adj_or_trees_of_adj_support (hG : IsC3C4Free G) {u₀ v₀ : V}
    {p : G.Walk u₀ v₀} (hp : p.length = G.dist u₀ v₀) {a : Fin (p.length + 1) → V}
    (ha : ∀ k : Fin (p.length + 1), G.Adj (p.getVert k.1) (a k) ∧ a k ∉ p.support)
    {B j : ℕ} (hB : 5 ≤ B) (hj_ge : B ≤ j) (hj_le : j + B ≤ p.length)
    {y : V} (hy : y ∈ G.neighborSet (a ⟨j, by omega⟩) \ {p.getVert j})
    (hne : (G.neighborSet y ∩ {z : V | z ∈ p.support}).Nonempty) :
    (treeT81 ⊴ G ∧ treeT82 ⊴ G) ∨
      ∃ (u₁ v₁ : V) (q : G.Walk u₁ v₁) (_ : q.length = G.dist u₁ v₁)
        (b : Fin (q.length + 1) → V) (m : ℕ) (_ : B ≤ m) (_ : m + B ≤ q.length),
        (∀ k : Fin (q.length + 1), G.Adj (q.getVert k.1) (b k) ∧ b k ∉ q.support) ∧
          G.Adj (b ⟨m, by omega⟩) (b ⟨m - 2, by omega⟩) := by
  classical
  obtain ⟨z, hyz, hz_mem⟩ := hne
  obtain ⟨j', rfl, hj'_le⟩ := Walk.mem_support_iff_exists_getVert.mp hz_mem
  rcases le_or_gt 3 (Int.natAbs ((j : ℤ) - (j' : ℤ))) with h3 | hlt3
  · exact Or.inl (isIndContained_treeT81_and_treeT82_of_three_le_natAbs hG hp ha
      (by omega) (by omega) hj'_le hy hyz h3)
  have hj_ne : j' ≠ j := fun h ↦ by
    subst h; exact hG.not_adj_of_adj_adj (ha ⟨j', by omega⟩).1 hy.1 hyz.symm
  have hnot1 : Int.natAbs ((j : ℤ) - (j' : ℤ)) ≠ 1 := fun h1 ↦ by
    have hadj_jj' : G.Adj (p.getVert j) (p.getVert j') := by
      rcases (show j + 1 = j' ∨ j' + 1 = j by omega) with rfl | rfl
      · exact p.adj_getVert_succ (i := j) (by omega)
      · exact (p.adj_getVert_succ (i := j') (by omega)).symm
    have hy_not : y ∉ p.support := offPath_mem_not_support hG hp ha hy
    have hne1 : p.getVert j ≠ y := fun h ↦ hy_not (h ▸ p.getVert_mem_support j)
    have hne2 : a ⟨j, by omega⟩ ≠ p.getVert j' :=
      fun h ↦ (ha ⟨j, by omega⟩).2 (h ▸ p.getVert_mem_support j')
    exact hne2 (hG.eq_of_common_neighbors hne1 (ha ⟨j, by omega⟩).1 hadj_jj' hy.1.symm hyz)
  have hy_not : y ∉ p.support := offPath_mem_not_support hG hp ha hy
  let jf : Fin (p.length + 1) := ⟨j, by omega⟩
  let j'f : Fin (p.length + 1) := ⟨j', by omega⟩
  let a' : Fin (p.length + 1) → V := Function.update a j'f y
  have ha' : ∀ k : Fin (p.length + 1), G.Adj (p.getVert k.1) (a' k) ∧ a' k ∉ p.support := by
    intro k; by_cases hkj' : k = j'f
    · subst hkj'; simp [a', j'f, hyz.symm, hy_not]
    · simp [a', hkj', ha k]
  have hadj' : G.Adj (a' jf) (a' j'f) := by
    dsimp only [a']
    rw [Function.update_of_ne (Fin.ne_of_val_ne (show j ≠ j' from hj_ne.symm)),
      Function.update_self]
    exact hy.1
  rcases (show j' = j - 2 ∨ j' = j + 2 by omega) with hj_eq | hj_eq
  · have heq : (⟨j - 2, by omega⟩ : Fin (p.length + 1)) = j'f := Fin.ext hj_eq.symm
    exact Or.inr ⟨u₀, v₀, p, hp, a', j, hj_ge, hj_le, ha', by rwa [heq]⟩
  · have hlen_rev := p.length_reverse
    let m : ℕ := p.length - j
    have heq0 : revOffPath p a' ⟨m, by omega⟩ = a' jf := by
      dsimp [revOffPath, m, jf]; congr 1
      exact Fin.ext (show p.length - (p.length - j) = j by omega)
    have heqm2 : revOffPath p a' ⟨m - 2, by omega⟩ = a' j'f := by
      dsimp [revOffPath, m, j'f]; congr 1
      exact Fin.ext (show p.length - (p.length - j - 2) = j' by omega)
    exact Or.inr ⟨v₀, u₀, p.reverse, length_reverse_eq_dist hp, revOffPath p a', m,
      by omega, by omega, revOffPath_spec ha', by rwa [heq0, heqm2]⟩

/-- Along a shortest walk `p` in a $\{C_3, C_4\}$-free graph, if `7 ≤ j`, `j + 7 ≤ p.length`, and
some neighbor `y ≠ p.getVert j` of `a j` has a neighbor in `p.support`, then `treeT81 ⊴ G`. -/
theorem isIndContained_treeT81_of_neighborSet_inter_support_nonempty (hG : IsC3C4Free G)
    {u₀ v₀ : V} {p : G.Walk u₀ v₀} (hp : p.length = G.dist u₀ v₀) {a : Fin (p.length + 1) → V}
    (ha : ∀ k : Fin (p.length + 1), G.Adj (p.getVert k.1) (a k) ∧ a k ∉ p.support)
    {j : ℕ} (hj_ge : 7 ≤ j) (hj_le : j + 7 ≤ p.length)
    {y : V} (hy : y ∈ G.neighborSet (a ⟨j, by omega⟩) \ {p.getVert j})
    (hne : (G.neighborSet y ∩ {z : V | z ∈ p.support}).Nonempty) :
    treeT81 ⊴ G := by
  rcases exists_sub_two_adj_or_trees_of_adj_support hG hp ha (by decide) hj_ge hj_le hy hne with
    ⟨ht81, _⟩ | ⟨u₁, v₁, q, hq, b, m, hm_ge, hm_le, hb, hadj_m2⟩
  · exact ht81
  by_contra hnot
  have hadj_p2 : G.Adj (b ⟨m, by omega⟩) (b ⟨m + 2, by omega⟩) := by
    by_contra hn
    exact hnot (isIndContained_treeT81_of_adj_offPath_two_xor hG hq hb (i := m)
      (by omega) (by omega) (Or.inr ⟨hadj_m2, hn⟩))
  have hadj_p4 : G.Adj (b ⟨m + 2, by omega⟩) (b ⟨m + 4, by omega⟩) := by
    by_contra hn
    exact hnot (isIndContained_treeT81_of_adj_offPath_two_xor hG hq hb (i := m + 2)
      (by omega) (by omega) (Or.inr ⟨hadj_p2.symm, hn⟩))
  exact false_of_adj_offPath_chain_three hq hb (j := m) (by omega) (by omega)
    hadj_m2.symm hadj_p2 hadj_p4

/-- Along a shortest walk `p` in a $\{C_3, C_4\}$-free graph, if `8 ≤ j`, `j + 8 ≤ p.length`, and
some neighbor `y ≠ p.getVert j` of `a j` has a neighbor in `p.support`, then `treeT82 ⊴ G`. -/
theorem isIndContained_treeT82_of_neighborSet_inter_support_nonempty (hG : IsC3C4Free G)
    {u₀ v₀ : V} {p : G.Walk u₀ v₀} (hp : p.length = G.dist u₀ v₀) {a : Fin (p.length + 1) → V}
    (ha : ∀ k : Fin (p.length + 1), G.Adj (p.getVert k.1) (a k) ∧ a k ∉ p.support)
    {j : ℕ} (hj_ge : 8 ≤ j) (hj_le : j + 8 ≤ p.length)
    {y : V} (hy : y ∈ G.neighborSet (a ⟨j, by omega⟩) \ {p.getVert j})
    (hne : (G.neighborSet y ∩ {z : V | z ∈ p.support}).Nonempty) :
    treeT82 ⊴ G := by
  rcases exists_sub_two_adj_or_trees_of_adj_support hG hp ha (by decide) hj_ge hj_le hy hne with
    ⟨_, ht82⟩ | ⟨u₁, v₁, q, hq, b, m, hm_ge, hm_le, hb, hadj_m2⟩
  · exact ht82
  by_contra hnot
  have step : ∀ {t : ℕ} (ht_ge : 5 ≤ t) (ht_le : t + 5 ≤ q.length),
      G.Adj (b ⟨t, by omega⟩) (b ⟨t - 2, by omega⟩) →
        G.Adj (b ⟨t + 1, by omega⟩) (b ⟨t - 1, by omega⟩) := fun ht_ge ht_le hadj_t ↦
    by_contra fun hn ↦ hnot (isIndContained_treeT82_of_adj_offPath_two_of_not_adj_one hG hq hb
      ht_ge ht_le (Or.inr hadj_t) (fun h ↦ hn h.symm))
  have h1 := step (t := m) (by omega) (by omega) hadj_m2
  have h2 := step (t := m + 1) (by omega) (by omega) h1
  have h3 := step (t := m + 2) (by omega) (by omega) h2
  have h4 := step (t := m + 3) (by omega) (by omega) h3
  exact false_of_adj_offPath_chain_three hq hb (j := m) (by omega) (by omega)
    hadj_m2.symm h2.symm h4.symm

/-- Along any shortest walk `p` of length at least `16`, there exists `i₀ ∈ {7, 10, 13}` such that
`a i₀` and `a (i₀ + 3)` have no common neighbor in `G`. -/
theorem exists_mem_seven_ten_thirteen_neighborSet_inter_eq_empty {u₀ v₀ : V} {p : G.Walk u₀ v₀}
    (hp : p.length = G.dist u₀ v₀) (hd : 16 ≤ p.length) (a : Fin (p.length + 1) → V)
    (ha : ∀ k : Fin (p.length + 1), G.Adj (p.getVert k.1) (a k) ∧ a k ∉ p.support) :
    ∃ i₀ ∈ ({7, 10, 13} : Set ℕ), ∃ _ : i₀ + 3 ≤ p.length,
      G.neighborSet (a ⟨i₀, by omega⟩) ∩ G.neighborSet (a ⟨i₀ + 3, by omega⟩) = ∅ := by
  by_contra! hall
  obtain ⟨z₁, hz₁a, hz₁b⟩ := hall 7 (by simp) (by omega)
  obtain ⟨z₂, hz₂a, hz₂b⟩ := hall 10 (by simp) (by omega)
  obtain ⟨z₃, hz₃a, hz₃b⟩ := hall 13 (by simp) (by omega)
  let w : G.Walk (p.getVert 7) (p.getVert 16) :=
    .cons (ha ⟨7, by omega⟩).1
      (.cons hz₁a (.cons hz₁b.symm (.cons hz₂a (.cons hz₂b.symm
        (.cons hz₃a (.cons hz₃b.symm (.cons (ha ⟨16, by omega⟩).1.symm .nil)))))))
  have hd7_16 := dist_getVert_of_length_eq_dist hp (i := 7) (j := 16) (by decide) hd
  have hle : G.dist (p.getVert 7) (p.getVert 16) ≤ 8 := dist_le w
  omega

end OffPathNeighbors

/-! ### 4. Main Diameter Bounds for $\{C_3, C_4\}$-Free Graphs -/

section MainDiamBounds

private lemma exists_neighbor_diff_not_adj {V : Type*} {G : SimpleGraph V} (hG : IsC3C4Free G)
    {u w x : V} (huw : u ≠ w) (hdeg : 3 ≤ (G.neighborSet u).ncard) :
    ∃ y : V, y ∈ G.neighborSet u \ {x} ∧ ¬ G.Adj y w := by
  obtain ⟨y₁, y₂, hne, hy₁, hy₁x, hy₂, hy₂x⟩ := exists_two_adj_ne_of_three_le_ncard hdeg x
  by_cases h₁ : G.Adj y₁ w
  · refine ⟨y₂, ⟨hy₂, hy₂x⟩, fun h₂ ↦ hne ?_⟩
    exact hG.eq_of_common_neighbors huw hy₁ hy₂ h₁.symm h₂.symm
  · exact ⟨y₁, ⟨hy₁, hy₁x⟩, h₁⟩

private lemma isIndContained_treeT9_of_length_twelve {V : Type*} {G : SimpleGraph V}
    (hG : IsC3C4Free G) {u₀ v₀ : V} {q : G.Walk u₀ v₀} (hq : q.length = G.dist u₀ v₀)
    (hlen : q.length = 12) {a : Fin (q.length + 1) → V}
    (ha : ∀ k : Fin (q.length + 1), G.Adj (q.getVert k.1) (a k) ∧ a k ∉ q.support)
    {y : V} (hy : y ∈ G.neighborSet (a ⟨6, by omega⟩) \ {q.getVert 6})
    (hy8 : ¬ G.Adj y (q.getVert 8)) (hy9 : ¬ G.Adj y (q.getVert 9)) :
    treeT9 ⊴ G := by
  have hy_not : y ∉ q.support := offPath_mem_not_support hG hq ha hy
  let i5 : Fin (q.length + 1) := ⟨5, by omega⟩
  let i6 : Fin (q.length + 1) := ⟨6, by omega⟩
  have hy_not_ge5 : ∀ m : ℕ, 5 ≤ m → m ≤ 12 → ¬ G.Adj y (q.getVert m) := by
    intro m hm5 hm12 hadj_m
    rcases (show m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ 10 ≤ m by omega) with
      rfl | rfl | rfl | rfl | rfl | hm10
    · have hadj56 : G.Adj (q.getVert 6) (q.getVert 5) :=
        (q.adj_getVert_succ (i := 5) (by omega)).symm
      have hne1 : q.getVert 6 ≠ y := fun h ↦ hy_not (h ▸ q.getVert_mem_support 6)
      have hne2 : a i6 ≠ q.getVert 5 := fun h ↦ (ha i6).2 (h ▸ q.getVert_mem_support 5)
      exact hne2 (hG.eq_of_common_neighbors hne1 (ha i6).1 hadj56 hy.1.symm hadj_m)
    · exact hG.not_adj_of_adj_adj (ha i6).1 hy.1 hadj_m.symm
    · have hadj67 : G.Adj (q.getVert 6) (q.getVert 7) := q.adj_getVert_succ (i := 6) (by omega)
      have hne1 : q.getVert 6 ≠ y := fun h ↦ hy_not (h ▸ q.getVert_mem_support 6)
      have hne2 : a i6 ≠ q.getVert 7 := fun h ↦ (ha i6).2 (h ▸ q.getVert_mem_support 7)
      exact hne2 (hG.eq_of_common_neighbors hne1 (ha i6).1 hadj67 hy.1.symm hadj_m)
    · exact hy8 hadj_m
    · exact hy9 hadj_m
    · let w : G.Walk (q.getVert 6) (q.getVert m) :=
        .cons (ha i6).1 (.cons hy.1 (.cons hadj_m .nil))
      have hd := dist_getVert_of_length_eq_dist hq (i := 6) (j := m) (by omega) (by omega)
      have hle : G.dist (q.getVert 6) (q.getVert m) ≤ 3 := dist_le w
      omega
  have hu4_u5 : G.Adj (q.getVert 5) (q.getVert 4) := (q.adj_getVert_succ (i := 4) (by omega)).symm
  have hu4_ne_a5 : q.getVert 4 ≠ a i5 := fun h ↦ (ha i5).2 (h ▸ q.getVert_mem_support 4)
  have hy_ne_u5 : y ≠ q.getVert 5 := fun h ↦ hy_not (h ▸ q.getVert_mem_support 5)
  have hchoice : ¬ G.Adj y (q.getVert 4) ∨ ¬ G.Adj y (a i5) := by
    by_contra! hboth
    exact hu4_ne_a5 (hG.eq_of_common_neighbors hy_ne_u5 hboth.1 hboth.2 hu4_u5 (ha i5).1)
  rcases hchoice with hny_u4 | hny_a5
  · let s : Fin 9 → V := fun r ↦ q.getVert (4 + r.1)
    have hs : IsInducedPathSeq G s :=
      (isInducedPathSeq_getVert_of_length_eq_dist hq).subseq (a := 4) (m := 9) (by omega)
    refine isIndContained_treeT9_of_spine_branch hs (v₀ := a i6) (v₁ := y)
      (fun r ↦ by
        have := r.2; rw [adj_getVert_offPath_iff hG hq ha (by omega) i6, Fin.ext_iff]
        change 4 + r.1 = 6 ↔ r.1 = 2; omega)
      (fun r h ↦ by
        have := r.2
        rcases eq_or_ne r 0 with rfl | hr0
        · exact hny_u4 h.symm
        · have : 1 ≤ r.1 := Nat.one_le_iff_ne_zero.mpr (Fin.val_ne_of_ne hr0)
          exact hy_not_ge5 (4 + r.1) (by omega) (by omega) h.symm)
      hy.1
      (fun r ↦ ⟨fun h ↦ (ha i6).2 (h ▸ q.getVert_mem_support _),
        fun h ↦ hy_not (h ▸ q.getVert_mem_support _)⟩)
  · let s : Fin 9 → V := Fin.cons (a i5) (fun r : Fin 8 ↦ q.getVert (5 + r.1))
    have hs : IsInducedPathSeq G s :=
      isInducedPathSeq_cons_offPath hG hq ha (by decide) (by omega)
    have hn56 : ¬ G.Adj (a i5) (a i6) :=
      not_adj_offPath_of_invalid_gap hG hq ha _ _ (by decide)
    refine isIndContained_treeT9_of_spine_branch hs (v₀ := a i6) (v₁ := y) ?_ ?_ hy.1 ?_
    · intro r; refine Fin.cases ?_ (fun r' ↦ ?_) r
      · dsimp only [s, Fin.cons_zero]; exact iff_of_false hn56 (by decide)
      · have := r'.2; simp only [s, Fin.cons_succ, Fin.ext_iff, Fin.val_succ]
        rw [adj_getVert_offPath_iff hG hq ha (by omega) i6]
        change 5 + r'.1 = 6 ↔ r'.1 + 1 = 2; omega
    · intro r; refine Fin.cases ?_ (fun r' ↦ ?_) r
      · dsimp only [s, Fin.cons_zero]; exact fun h ↦ hny_a5 h.symm
      · have := r'.2; exact fun h ↦ hy_not_ge5 (5 + r'.1) (by omega) (by omega) h.symm
    · intro r; refine Fin.cases ?_ (fun r' ↦ ?_) r
      · dsimp only [s, Fin.cons_zero]
        exact ⟨ne_offPath hG hq ha _ _ (by decide), by rintro rfl; exact hn56 hy.1.symm⟩
      · exact ⟨fun h ↦ (ha i6).2 (h ▸ q.getVert_mem_support _),
          fun h ↦ hy_not (h ▸ q.getVert_mem_support _)⟩

/-- Every finite connected $\{C_3, C_4\}$-free graph with minimum degree at least `3` and diameter
at least `12` contains `treeT9` as an induced subgraph. -/
theorem isIndContained_treeT9_of_twelve_le_diam {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hG : IsC3C4Free G) (hmin : 3 ≤ G.minDegree)
    (hdiam : 12 ≤ G.diam) :
    treeT9 ⊴ G := by
  have : Nonempty V := hconn.nonempty
  obtain ⟨u₀, v₀, huv⟩ := G.exists_dist_eq_diam
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u₀ v₀
  have hdeg : ∀ x : V, 3 ≤ (G.neighborSet x).ncard := three_le_ncard_neighborSet_of_minDegree hmin
  let q : G.Walk u₀ (p.getVert 12) := p.take 12
  have hplen : 12 ≤ p.length := by omega
  have hq_len : q.length = 12 := by simp [q, Walk.take_length, hplen]
  have hq_dist : q.length = G.dist u₀ (p.getVert 12) := by
    have hd := dist_getVert_of_length_eq_dist hp (Nat.zero_le 12) hplen
    simpa [Walk.getVert_zero, hq_len] using hd.symm
  obtain ⟨a, ha⟩ := exists_offPath_neighbor_seq hq_dist hdeg
  obtain ⟨y, hy_adj, hy_ne⟩ := exists_adj_ne_of_two_le_ncard
    (Nat.le_of_succ_le (hdeg (a ⟨6, by omega⟩))) (q.getVert 6)
  have hy_mem : y ∈ G.neighborSet (a ⟨6, by omega⟩) \ {q.getVert 6} := ⟨hy_adj, hy_ne⟩
  have hy_not : y ∉ q.support := offPath_mem_not_support hG hq_dist ha hy_mem
  have hsub : (G.neighborSet y ∩ {z : V | z ∈ q.support}).Subsingleton :=
    subsingleton_neighborSet_inter_support hG hq_dist hy_not
  by_cases h89 : ¬ G.Adj y (q.getVert 8) ∧ ¬ G.Adj y (q.getVert 9)
  · exact isIndContained_treeT9_of_length_twelve hG hq_dist hq_len ha hy_mem h89.1 h89.2
  · have h8_or_9 : G.Adj y (q.getVert 8) ∨ G.Adj y (q.getVert 9) := by tauto
    have hinj_q : Function.Injective (fun t : Fin (q.length + 1) ↦ q.getVert t.1) :=
      (isInducedPathSeq_getVert_of_length_eq_dist hq_dist).injective
    have hn34 : ∀ m ∈ ({3, 4} : Set ℕ), ¬ G.Adj y (q.getVert m) := by
      intro m hm hadj_m
      have hm_lt : m < q.length + 1 := by simp at hm; omega
      rcases h8_or_9 with hadj8 | hadj9
      · have heq := hsub ⟨hadj_m, q.getVert_mem_support m⟩ ⟨hadj8, q.getVert_mem_support 8⟩
        have : m = 8 := congrArg Fin.val (hinj_q (a₁ := ⟨m, hm_lt⟩) (a₂ := ⟨8, by omega⟩) heq)
        simp at hm; omega
      · have heq := hsub ⟨hadj_m, q.getVert_mem_support m⟩ ⟨hadj9, q.getVert_mem_support 9⟩
        have : m = 9 := congrArg Fin.val (hinj_q (a₁ := ⟨m, hm_lt⟩) (a₂ := ⟨9, by omega⟩) heq)
        simp at hm; omega
    have hq'_len : q.reverse.length = 12 := by simp [hq_len]
    have heq6 : revOffPath q a ⟨6, by omega⟩ = a ⟨6, by omega⟩ := by
      dsimp [revOffPath]; congr 1; exact Fin.ext (show q.length - 6 = 6 by omega)
    have hget6 : q.reverse.getVert 6 = q.getVert 6 := by simp [Walk.getVert_reverse, hq_len]
    have hget8 : q.reverse.getVert 8 = q.getVert 4 := by simp [Walk.getVert_reverse, hq_len]
    have hget9 : q.reverse.getVert 9 = q.getVert 3 := by simp [Walk.getVert_reverse, hq_len]
    exact isIndContained_treeT9_of_length_twelve hG (length_reverse_eq_dist hq_dist) hq'_len
      (revOffPath_spec ha) (y := y) (by rwa [heq6, hget6])
      (by rw [hget8]; exact hn34 4 (by simp)) (by rw [hget9]; exact hn34 3 (by simp))

/-- Every finite connected $\{C_3, C_4\}$-free graph with minimum degree at least `3` and diameter
at least `20` contains `treeT81` as an induced subgraph. -/
theorem isIndContained_treeT81_of_twenty_le_diam {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hG : IsC3C4Free G) (hmin : 3 ≤ G.minDegree)
    (hdiam : 20 ≤ G.diam) :
    treeT81 ⊴ G := by
  have : Nonempty V := hconn.nonempty
  obtain ⟨u₀, v₀, huv⟩ := G.exists_dist_eq_diam
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u₀ v₀
  have hdeg : ∀ x : V, 3 ≤ (G.neighborSet x).ncard := three_le_ncard_neighborSet_of_minDegree hmin
  have hplen : 20 ≤ p.length := by omega
  obtain ⟨a, ha⟩ := exists_offPath_neighbor_seq hp hdeg
  obtain ⟨i₀, hi₀_mem, _, hinter_empty⟩ :=
    exists_mem_seven_ten_thirteen_neighborSet_inter_eq_empty hp (by omega) a ha
  have hi₀_bounds : 7 ≤ i₀ ∧ i₀ + 7 ≤ p.length := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi₀_mem; omega
  let k0 : Fin (p.length + 1) := ⟨i₀, by omega⟩
  let k2 : Fin (p.length + 1) := ⟨i₀ + 2, by omega⟩
  let k3 : Fin (p.length + 1) := ⟨i₀ + 3, by omega⟩
  obtain ⟨y, hy, hny_k2⟩ := exists_neighbor_diff_not_adj hG
    (u := a k0) (w := a k2) (x := p.getVert i₀)
    (ne_offPath hG hp ha _ _ (by omega)) (hdeg (a k0))
  by_cases hy_supp : (G.neighborSet y ∩ {z : V | z ∈ p.support}).Nonempty
  · exact isIndContained_treeT81_of_neighborSet_inter_support_nonempty hG hp ha
      hi₀_bounds.1 hi₀_bounds.2 hy hy_supp
  by_cases hadj_02 : G.Adj (a k0) (a k2)
  · exact isIndContained_treeT81_of_neighborSet_inter_support_nonempty hG hp ha
      hi₀_bounds.1 hi₀_bounds.2 (y := a k2)
      ⟨hadj_02, fun h ↦ (ha k2).2 (h ▸ p.getVert_mem_support i₀)⟩
      ⟨p.getVert (i₀ + 2), (ha k2).1.symm, p.getVert_mem_support _⟩
  by_cases hadj_03 : G.Adj (a k0) (a k3)
  · exact isIndContained_treeT81_of_neighborSet_inter_support_nonempty hG hp ha
      hi₀_bounds.1 hi₀_bounds.2 (y := a k3)
      ⟨hadj_03, fun h ↦ (ha k3).2 (h ▸ p.getVert_mem_support i₀)⟩
      ⟨p.getVert (i₀ + 3), (ha k3).1.symm, p.getVert_mem_support _⟩
  exact treeT81_of_subseq_spine hG hp ha (i₀ := i₀) (by omega) (by omega)
    (offPath_mem_not_support hG hp ha hy) hy.1
    (fun r h ↦ hy_supp ⟨p.getVert _, h.symm, p.getVert_mem_support _⟩)
    hadj_02 hadj_03 hny_k2
    (fun h ↦ Set.eq_empty_iff_forall_notMem.mp hinter_empty y ⟨hy.1, h.symm⟩)

/-- Every finite connected $\{C_3, C_4\}$-free graph with minimum degree at least `3` and diameter
at least `16` contains `treeT82` as an induced subgraph. -/
theorem isIndContained_treeT82_of_sixteen_le_diam {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hG : IsC3C4Free G) (hmin : 3 ≤ G.minDegree)
    (hdiam : 16 ≤ G.diam) :
    treeT82 ⊴ G := by
  have : Nonempty V := hconn.nonempty
  obtain ⟨u₀, v₀, huv⟩ := G.exists_dist_eq_diam
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u₀ v₀
  have hdeg : ∀ x : V, 3 ≤ (G.neighborSet x).ncard := three_le_ncard_neighborSet_of_minDegree hmin
  have hplen : 16 ≤ p.length := by omega
  obtain ⟨a, ha⟩ := exists_offPath_neighbor_seq hp hdeg
  let k8 : Fin (p.length + 1) := ⟨8, by omega⟩
  let k9 : Fin (p.length + 1) := ⟨9, by omega⟩
  obtain ⟨y', hy', hny'_9⟩ := exists_neighbor_diff_not_adj hG
    (u := a k8) (w := a k9) (x := p.getVert 8)
    (ne_offPath hG hp ha _ _ (by decide)) (hdeg (a k8))
  by_cases hy'_supp : (G.neighborSet y' ∩ {z : V | z ∈ p.support}).Nonempty
  · exact isIndContained_treeT82_of_neighborSet_inter_support_nonempty hG hp ha
      (j := 8) (by decide) (by omega) hy' hy'_supp
  exact treeT82_of_subseq_spine hG hp ha (i₀ := 8) (by decide) (by omega)
    (offPath_mem_not_support hG hp ha hy') hy'.1
    (fun r h ↦ hy'_supp ⟨p.getVert _, h.symm, p.getVert_mem_support _⟩) hny'_9

/-- Combined diameter upper-bound theorem for finite connected $\{C_3, C_4\}$-free graphs of
minimum degree at least `3`: diameter `≥ 20` forces `treeT81 ⊴ G`, diameter `≥ 16` forces
`treeT82 ⊴ G`, and diameter `≥ 12` forces `treeT9 ⊴ G`. -/
theorem prop_diambound {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hG : IsC3C4Free G) (hmin : 3 ≤ G.minDegree) :
    (20 ≤ G.diam → treeT81 ⊴ G) ∧
      (16 ≤ G.diam → treeT82 ⊴ G) ∧
      (12 ≤ G.diam → treeT9 ⊴ G) :=
  ⟨isIndContained_treeT81_of_twenty_le_diam hconn hG hmin,
    isIndContained_treeT82_of_sixteen_le_diam hconn hG hmin,
    isIndContained_treeT9_of_twelve_le_diam hconn hG hmin⟩

end MainDiamBounds

end Papers.arxiv_2404_10996
