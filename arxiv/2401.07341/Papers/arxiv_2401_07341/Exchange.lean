module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dorit S. Hochbaum, "Binary weights spanning
   trees and the $k$-red spanning tree problem in linear time", arXiv:2401.07341,
   https://arxiv.org/abs/2401.07341. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_07341.Defs
import Mathlib.Data.Finset.SDiff
import Mathlib.Tactic.Linarith

/-!
# Spanning-Tree Exchange Operations, Claim 2.1, and Binary-Weight MST/MaxST

This module formalizes Section 2 of Dorit S. Hochbaum, *Binary weights spanning trees and the
$k$-red spanning tree problem in linear time* (`arXiv:2401.07341`, `main.tex:85-99`), together with
the exact spanning-forest characterizations of binary-weight minimum and maximum spanning trees.

## Main definitions

* `exchangeTree`: the spanning-tree exchange operation (`main.tex:88`) that adds an edge
  `s(u, v) ∉ T.edgeSet` and deletes an edge `e'` from the unique `u`–`v` path in `T`.

## Main results

* `isTree_exchangeTree`, `isSpanningTree_exchangeTree`: adding a non-tree edge and removing a
  path edge preserves the spanning-tree property.
* `exists_exchange_toward`: symmetric-difference exchange step (`main.tex:94`) moving one edge
  closer from `T₁` to `T₂` while changing the red edge count by at most `1`.
* `exists_kRedSpanningTree_between`: discrete intermediate value theorem for spanning trees
  (achieved in at most `|E(T₂) \ E(T₁)| < |V|` exchanges).
* `claim_2_1`, `claim_2_1_partition`: **Claim 2.1** (`main.tex:90-92`) — a `k`-red spanning tree
  exists if and only if `|T_min ∩ E_r| ≥ k` and `|T_max ∩ E_b| ≥ n - 1 - k`.
* `isMST_redEdgeCount_eq_redForestSize`, `isMaxST_blueEdgeCount_eq_blueForestSize`,
  `isMST_binaryWeight_iff_redEdgeCount_eq`, `isMaxST_binaryWeight_iff_blueEdgeCount_eq`:
  exact component-count characterization of binary-weight MSTs and MaxSTs.
-/

public section

namespace Papers.arxiv_2401_07341

open SimpleGraph

section ExchangeOperation

variable {V : Type*}

/-- The spanning-tree exchange operation (`main.tex:88`): add edge `s(u, v)` to `T` and remove
edge `e'`. -/
def exchangeTree (T : SimpleGraph V) (u v : V) (e' : Sym2 V) : SimpleGraph V :=
  (T ⊔ SimpleGraph.edge u v).deleteEdges {e'}

/-- The edge set of `exchangeTree T u v e'` when `u ≠ v`. -/
theorem edgeSet_exchangeTree {T : SimpleGraph V} {u v : V} (huv : u ≠ v) (e' : Sym2 V) :
    (exchangeTree T u v e').edgeSet = insert s(u, v) T.edgeSet \ {e'} := by
  ext z
  have hdiag : z = s(u, v) → z ∉ Sym2.diagSet := by
    rintro rfl
    simpa only [Sym2.mem_diagSet, Sym2.mk_isDiag_iff] using huv
  simp only [exchangeTree, edgeSet_deleteEdges, edgeSet_sup, edgeSet_edge, Set.mem_sdiff,
    Set.mem_union, Set.mem_singleton_iff, Set.mem_insert_iff]
  tauto

/-- Adding a non-tree edge `s(u, v)` to a finite tree `T` and deleting any edge `e'` on the
unique `u`–`v` path in `T` yields a tree on `V` (`main.tex:88`). -/
theorem isTree_exchangeTree [Finite V] {T : SimpleGraph V} (hT : T.IsTree) {u v : V}
    (huv : u ≠ v) (hnotMem : s(u, v) ∉ T.edgeSet) {p : T.Walk u v} (hp : p.IsPath)
    {e' : Sym2 V} (he' : e' ∈ p.edges) :
    (exchangeTree T u v e').IsTree ∧ e' ∈ T.edgeSet ∧ e' ≠ s(u, v) := by
  have := Fintype.ofFinite V
  classical
  have he'T : e' ∈ T.edgeSet := p.edges_subset_edgeSet he'
  have hne_e : e' ≠ s(u, v) := fun h ↦ hnotMem (h ▸ he'T)
  have hadj_vu : (T ⊔ SimpleGraph.edge u v).Adj v u :=
    (sup_adj T (SimpleGraph.edge u v) v u).mpr
      (.inr ((edge_adj u v v u).mpr ⟨.inr ⟨rfl, rfl⟩, huv.symm⟩))
  let p_sup : (T ⊔ SimpleGraph.edge u v).Walk u v := p.mapLe le_sup_left
  have hp_sup : p_sup.IsPath := hp.mapLe le_sup_left
  have hnot_p : s(v, u) ∉ p_sup.edges := by
    rw [Walk.edges_map, Hom.coe_ofLE, Sym2.map_id, List.map_id_fun, id_eq, Sym2.eq_swap]
    exact fun hm ↦ hnotMem (p.edges_subset_edgeSet hm)
  have hcyc : (Walk.cons hadj_vu p_sup).IsCycle :=
    Path.cons_isCycle ⟨p_sup, hp_sup⟩ hadj_vu hnot_p
  have he'_cyc : e' ∈ (Walk.cons hadj_vu p_sup).edges := by
    rw [Walk.edges_cons]
    exact List.mem_cons_of_mem _ (by simpa [p_sup] using he')
  have hnot_bridge : ¬ (T ⊔ SimpleGraph.edge u v).IsBridge e' := fun hb ↦
    hb.notMem_edges_of_isCycle hcyc he'_cyc
  have hconn_sup : (T ⊔ SimpleGraph.edge u v).Connected := hT.connected.mono le_sup_left
  have hconn' : (exchangeTree T u v e').Connected :=
    hconn_sup.preconnected.connected_deleteEdges_of_not_isBridge hnot_bridge
  have hedge_set : (exchangeTree T u v e').edgeSet = insert s(u, v) T.edgeSet \ {e'} :=
    edgeSet_exchangeTree huv e'
  have hcard' : (exchangeTree T u v e').edgeSet.ncard + 1 = Nat.card V := by
    have he'_ins : e' ∈ insert s(u, v) T.edgeSet := Set.mem_insert_of_mem _ he'T
    rw [hedge_set, Set.ncard_sdiff_singleton_of_mem he'_ins,
      Set.ncard_insert_of_notMem hnotMem (Set.toFinite _), Nat.add_sub_cancel,
      hT.ncard_edgeSet_add_one]
  have htree' : (exchangeTree T u v e').IsTree := by
    rw [isTree_iff_connected_and_card, Nat.card_coe_set_eq]
    exact ⟨hconn', hcard'⟩
  exact ⟨htree', he'T, hne_e⟩

/-- Performing an exchange with a non-tree edge `G.Adj u v` and a path edge `e'` produces another
spanning tree of `G` (`main.tex:88`). -/
theorem isSpanningTree_exchangeTree [Finite V] {G T : SimpleGraph V}
    (hT : G.IsSpanningTree T) {u v : V} (hadj : G.Adj u v) (hnotMem : s(u, v) ∉ T.edgeSet)
    {p : T.Walk u v} (hp : p.IsPath) {e' : Sym2 V} (he' : e' ∈ p.edges) :
    G.IsSpanningTree (exchangeTree T u v e') := by
  have hle : exchangeTree T u v e' ≤ G :=
    (deleteEdges_le _).trans (sup_le hT.1 ((edge_le_iff _).2 (.inr hadj)))
  exact ⟨hle, (isTree_exchangeTree hT.2 hadj.ne hnotMem hp he').1⟩

/-- Exact red-edge balance under a single edge exchange. -/
theorem redEdgeCount_exchangeTree_balance [Finite V] {T : SimpleGraph V} {u v : V}
    (huv : u ≠ v) (hnotMem : s(u, v) ∉ T.edgeSet) {e' : Sym2 V} (he'T : e' ∈ T.edgeSet)
    (E_r : Set (Sym2 V)) :
    redEdgeCount (exchangeTree T u v e') E_r + (by classical exact if e' ∈ E_r then 1 else 0) =
      redEdgeCount T E_r + (by classical exact if s(u, v) ∈ E_r then 1 else 0) := by
  classical
  have hne : e' ≠ s(u, v) := fun h ↦ hnotMem (h ▸ he'T)
  have hset : (exchangeTree T u v e').edgeSet ∩ E_r =
      (insert s(u, v) T.edgeSet ∩ E_r) \ {e'} := by
    rw [edgeSet_exchangeTree huv e']
    ext z
    simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rw [redEdgeCount_eq_ncard_inter, redEdgeCount_eq_ncard_inter, hset]
  have hins : (insert s(u, v) T.edgeSet ∩ E_r).ncard =
      (T.edgeSet ∩ E_r).ncard + (if s(u, v) ∈ E_r then 1 else 0) := by
    by_cases hR : s(u, v) ∈ E_r
    · have heq : insert s(u, v) T.edgeSet ∩ E_r = insert s(u, v) (T.edgeSet ∩ E_r) := by
        ext z
        simp only [Set.mem_inter_iff, Set.mem_insert_iff]
        constructor
        · rintro ⟨rfl | hzT, hzR⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hzT, hzR⟩
        · rintro (rfl | ⟨hzT, hzR⟩)
          · exact ⟨Or.inl rfl, hR⟩
          · exact ⟨Or.inr hzT, hzR⟩
      have hnm : s(u, v) ∉ T.edgeSet ∩ E_r := fun h ↦ hnotMem h.1
      rw [heq, Set.ncard_insert_of_notMem hnm (Set.toFinite _)]
      simp only [hR, ↓reduceIte]
    · have heq : insert s(u, v) T.edgeSet ∩ E_r = T.edgeSet ∩ E_r := by
        ext z
        simp only [Set.mem_inter_iff, Set.mem_insert_iff]
        constructor
        · rintro ⟨rfl | hzT, hzR⟩
          · exact absurd hzR hR
          · exact ⟨hzT, hzR⟩
        · rintro ⟨hzT, hzR⟩
          exact ⟨Or.inr hzT, hzR⟩
      rw [heq]
      simp only [hR, ↓reduceIte, Nat.add_zero]
  by_cases he'R : e' ∈ E_r
  · have hmem : e' ∈ insert s(u, v) T.edgeSet ∩ E_r := ⟨Set.mem_insert_of_mem _ he'T, he'R⟩
    have hdiff := Set.ncard_sdiff_singleton_add_one hmem (Set.toFinite _)
    simp only [he'R, ↓reduceIte]
    rw [hdiff, hins]
  · have hnot : e' ∉ insert s(u, v) T.edgeSet ∩ E_r := fun h ↦ he'R h.2
    have hdiff : ((insert s(u, v) T.edgeSet ∩ E_r) \ {e'}).ncard =
        (insert s(u, v) T.edgeSet ∩ E_r).ncard := by
      congr 1
      ext z
      simp only [Set.mem_sdiff, Set.mem_singleton_iff]
      exact ⟨fun h ↦ h.1, fun hz ↦ ⟨hz, fun hze ↦ hnot (hze ▸ hz)⟩⟩
    simp only [he'R, ↓reduceIte, Nat.add_zero]
    rw [hdiff, hins]

private def liftWalkOfEdgesSubset {H₁ H₂ : SimpleGraph V} :
    ∀ {u v : V} (p : H₁.Walk u v), (∀ e ∈ p.edges, e ∈ H₂.edgeSet) →
      { q : H₂.Walk u v // q.support = p.support ∧ q.edges = p.edges }
  | _, _, .nil, _ => ⟨.nil, rfl, rfl⟩
  | u, _, .cons (v := w) hadj tail, hsub => by
    have hadj₂ : H₂.Adj u w := by
      have hmem : s(u, w) ∈ H₂.edgeSet :=
        hsub s(u, w) (by simp only [Walk.edges_cons, List.mem_cons, true_or])
      exact H₂.mem_edgeSet.mp hmem
    have htail : ∀ e ∈ tail.edges, e ∈ H₂.edgeSet := fun e he ↦
      hsub e (by simp only [Walk.edges_cons, List.mem_cons]; exact Or.inr he)
    let ⟨q, hsupp, hedges⟩ := liftWalkOfEdgesSubset tail htail
    exact ⟨.cons hadj₂ q, by simp only [Walk.support_cons, hsupp],
      by simp only [Walk.edges_cons, hedges]⟩

/-- **Symmetric-difference exchange lemma** (`main.tex:94`): given spanning trees `T₁, T₂` of `G`
and an edge `e ∈ E(T₂) \ E(T₁)`, there exists `e' ∈ E(T₁) \ E(T₂)` on the unique path between the
endpoints of `e` in `T₁` such that exchanging `e` for `e'` yields a spanning tree `T'` with
`|E(T₂) \ E(T')| = |E(T₂) \ E(T₁)| - 1` and `|redEdgeCount T' - redEdgeCount T₁| ≤ 1`. -/
theorem exists_exchange_toward [Finite V] {G T₁ T₂ : SimpleGraph V}
    (hT₁ : G.IsSpanningTree T₁) (hT₂ : G.IsSpanningTree T₂) {e : Sym2 V}
    (he : e ∈ T₂.edgeSet \ T₁.edgeSet) (E_r : Set (Sym2 V)) :
    ∃ (u v : V) (e' : Sym2 V),
      e = s(u, v) ∧ e' ∈ T₁.edgeSet \ T₂.edgeSet ∧
      G.IsSpanningTree (exchangeTree T₁ u v e') ∧
      (T₂.edgeSet \ (exchangeTree T₁ u v e').edgeSet).ncard + 1 =
        (T₂.edgeSet \ T₁.edgeSet).ncard ∧
      redEdgeCount (exchangeTree T₁ u v e') E_r ≤ redEdgeCount T₁ E_r + 1 ∧
      redEdgeCount T₁ E_r ≤ redEdgeCount (exchangeTree T₁ u v e') E_r + 1 := by
  induction e using Sym2.ind with
  | _ u v =>
    have he₂ : s(u, v) ∈ T₂.edgeSet := he.1
    have he₁ : s(u, v) ∉ T₁.edgeSet := he.2
    have hadj₂ : T₂.Adj u v := T₂.mem_edgeSet.mp he₂
    have hadjG : G.Adj u v := hT₂.1 hadj₂
    obtain ⟨p, hp⟩ := hT₁.2.connected.exists_isPath u v
    have hex : ∃ e' ∈ p.edges, e' ∉ T₂.edgeSet := by
      by_contra hall
      push Not at hall
      obtain ⟨q, hsupp, hedges⟩ := liftWalkOfEdgesSubset p hall
      have hqPath : q.IsPath := by
        rw [Walk.isPath_def, hsupp]
        exact hp.support_nodup
      have hnot_q : s(v, u) ∉ q.edges := by
        rw [hedges, Sym2.eq_swap]
        exact fun hm ↦ he₁ (p.edges_subset_edgeSet hm)
      have hcyc : (Walk.cons hadj₂.symm q).IsCycle :=
        Path.cons_isCycle ⟨q, hqPath⟩ hadj₂.symm hnot_q
      exact hT₂.2.isAcyclic _ hcyc
    obtain ⟨e', he'p, he'not₂⟩ := hex
    have he'T₁ : e' ∈ T₁.edgeSet := p.edges_subset_edgeSet he'p
    have hST' : G.IsSpanningTree (exchangeTree T₁ u v e') :=
      isSpanningTree_exchangeTree hT₁ hadjG he₁ hp he'p
    have hsdiff : T₂.edgeSet \ (exchangeTree T₁ u v e').edgeSet =
        (T₂.edgeSet \ T₁.edgeSet) \ {s(u, v)} := by
      rw [edgeSet_exchangeTree hadjG.ne e']
      ext z
      simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hz₂, hzNot⟩
        refine ⟨⟨hz₂, fun hz₁ ↦ hzNot ⟨Or.inr hz₁, fun hze' ↦ he'not₂ (hze' ▸ hz₂)⟩⟩, ?_⟩
        rintro rfl
        exact hzNot ⟨Or.inl rfl, fun hze' ↦ he'not₂ (hze' ▸ he₂)⟩
      · rintro ⟨⟨hz₂, hzNot₁⟩, hzNe⟩
        refine ⟨hz₂, ?_⟩
        rintro ⟨rfl | hz₁, _⟩
        · exact hzNe rfl
        · exact hzNot₁ hz₁
    have hcard : (T₂.edgeSet \ (exchangeTree T₁ u v e').edgeSet).ncard + 1 =
        (T₂.edgeSet \ T₁.edgeSet).ncard := by
      rw [hsdiff]
      exact Set.ncard_sdiff_singleton_add_one he (Set.toFinite _)
    have hbal := redEdgeCount_exchangeTree_balance hadjG.ne he₁ he'T₁ E_r
    refine ⟨u, v, e', rfl, ⟨he'T₁, he'not₂⟩, hST', hcard, ?_, ?_⟩ <;>
      · split_ifs at hbal <;> omega

/-- **Discrete intermediate value theorem for spanning trees** (`main.tex:94`): if `T₁` and `T₂`
are spanning trees of `G` with `redEdgeCount T₁ E_r ≤ k ≤ redEdgeCount T₂ E_r`, then there exists
a `k`-red spanning tree of `G` (reachable from `T₁` by at most `|E(T₂) \ E(T₁)|` exchanges). -/
theorem exists_kRedSpanningTree_between [Finite V] {G T₁ T₂ : SimpleGraph V}
    {E_r : Set (Sym2 V)} {k : ℕ} (hT₁ : G.IsSpanningTree T₁) (hT₂ : G.IsSpanningTree T₂)
    (hlo : redEdgeCount T₁ E_r ≤ k) (hhi : k ≤ redEdgeCount T₂ E_r) :
    ExistsKRedSpanningTree G E_r k := by
  suffices h : ∀ d : ℕ, ∀ T₁ : SimpleGraph V,
      G.IsSpanningTree T₁ → (T₂.edgeSet \ T₁.edgeSet).ncard = d →
      redEdgeCount T₁ E_r ≤ k → ExistsKRedSpanningTree G E_r k by
    exact h (T₂.edgeSet \ T₁.edgeSet).ncard T₁ hT₁ rfl hlo
  intro d
  induction d with
  | zero =>
    intro T₁ hT₁ hzero hlo₁
    have hsub : T₂.edgeSet ⊆ T₁.edgeSet := by
      have hempty : T₂.edgeSet \ T₁.edgeSet = ∅ :=
        (Set.ncard_eq_zero (Set.toFinite _)).mp hzero
      exact Set.sdiff_eq_empty.mp hempty
    have hle : redEdgeCount T₂ E_r ≤ redEdgeCount T₁ E_r := by
      rw [redEdgeCount_eq_ncard_inter, redEdgeCount_eq_ncard_inter]
      exact Set.ncard_le_ncard (Set.inter_subset_inter_left E_r hsub) (Set.toFinite _)
    exact existsKRedSpanningTree_iff.mpr ⟨T₁, isKRedSpanningTree_iff.mpr ⟨hT₁, by omega⟩⟩
  | succ d ih =>
    intro T₁ hT₁ hcard hlo₁
    by_cases heq : redEdgeCount T₁ E_r = k
    · exact existsKRedSpanningTree_iff.mpr ⟨T₁, isKRedSpanningTree_iff.mpr ⟨hT₁, heq⟩⟩
    · have hne : (T₂.edgeSet \ T₁.edgeSet).Nonempty := by
        rw [← Set.ncard_pos (Set.toFinite _), hcard]
        omega
      obtain ⟨e, he⟩ := hne
      obtain ⟨u, v, e', _, _, hST', hcard', hstep, _⟩ :=
        exists_exchange_toward hT₁ hT₂ he E_r
      exact ih (exchangeTree T₁ u v e') hST' (by omega) (by omega)

/-- **Claim 2.1** (`main.tex:90-92`): given a binary-weight minimum spanning tree `T_min` and
maximum spanning tree `T_max` of a finite graph `G`, a `k`-red spanning tree exists if and only if
`redEdgeCount T_min E_r ≥ k` and `blueEdgeCount T_max E_r ≥ |V| - 1 - k`. -/
theorem claim_2_1 [Finite V] {G T_min T_max : SimpleGraph V} {E_r : Set (Sym2 V)} {k : ℕ}
    (hTmin : G.IsMST (binaryWeight E_r) T_min) (hTmax : IsMaxST G (binaryWeight E_r) T_max) :
    ExistsKRedSpanningTree G E_r k ↔
      k ≤ redEdgeCount T_min E_r ∧ Nat.card V - 1 - k ≤ blueEdgeCount T_max E_r := by
  constructor
  · intro hex
    obtain ⟨T, hTk⟩ := existsKRedSpanningTree_iff.mp hex
    have hT := hTk.isSpanningTree
    have hk := hTk.redEdgeCount_eq
    have hmin_r : redEdgeCount T E_r ≤ redEdgeCount T_min E_r :=
      (isMST_binaryWeight_iff.mp hTmin).2 T hT
    have hmax_b : blueEdgeCount T E_r ≤ blueEdgeCount T_max E_r :=
      (isMaxST_binaryWeight_iff.mp hTmax).2 T hT
    have hTb : blueEdgeCount T E_r = Nat.card V - 1 - k := hTk.blueEdgeCount_eq
    exact ⟨hk ▸ hmin_r, hTb ▸ hmax_b⟩
  · rintro ⟨hmin_k, hmax_k⟩
    have hTmin_tot : redEdgeCount T_min E_r + blueEdgeCount T_min E_r + 1 = Nat.card V := by
      rw [redEdgeCount_add_blueEdgeCount, hTmin.1.2.ncard_edgeSet_add_one]
    have hTmax_tot : redEdgeCount T_max E_r + blueEdgeCount T_max E_r + 1 = Nat.card V := by
      rw [redEdgeCount_add_blueEdgeCount, hTmax.isSpanningTree.2.ncard_edgeSet_add_one]
    have hlo : redEdgeCount T_max E_r ≤ k := by omega
    exact exists_kRedSpanningTree_between hTmax.isSpanningTree hTmin.1 hlo hmin_k

/-- **Claim 2.1 (explicit partition form)** (`main.tex:90-92`): when `E_r` and `E_b` partition
`G.edgeSet`, a `k`-red spanning tree exists if and only if `|T_min ∩ E_r| ≥ k` and
`|T_max ∩ E_b| ≥ |V| - 1 - k`. -/
theorem claim_2_1_partition [Finite V] {G T_min T_max : SimpleGraph V} {E_r E_b : Set (Sym2 V)}
    {k : ℕ} (h_union : E_r ∪ E_b = G.edgeSet) (h_disj : Disjoint E_r E_b)
    (hTmin : G.IsMST (binaryWeight E_r) T_min) (hTmax : IsMaxST G (binaryWeight E_r) T_max) :
    ExistsKRedSpanningTree G E_r k ↔
      k ≤ (T_min.edgeSet ∩ E_r).ncard ∧ Nat.card V - 1 - k ≤ (T_max.edgeSet ∩ E_b).ncard := by
  rw [claim_2_1 hTmin hTmax, redEdgeCount_eq_ncard_inter,
    blueEdgeCount_eq_ncard_inter_of_partition hTmax.isSpanningTree.1 h_union h_disj]

end ExchangeOperation

section ForestSizesAndBinaryMST

variable {V : Type*}

/-- If `F ≤ H` has the same reachability relation as `H`, then `F` and `H` have the same number
of connected components. -/
theorem card_connectedComponent_eq_of_reachable_eq {F H : SimpleGraph V}
    (hreach : F.Reachable = H.Reachable) :
    Nat.card F.ConnectedComponent = Nat.card H.ConnectedComponent := by
  have heq : F.ConnectedComponent ≃ H.ConnectedComponent :=
    { toFun := Quot.lift (H.connectedComponentMk) (fun a b hab ↦
        ConnectedComponent.sound (hreach ▸ hab))
      invFun := Quot.lift (F.connectedComponentMk) (fun a b hab ↦
        ConnectedComponent.sound (hreach.symm ▸ hab))
      left_inv := fun C ↦ Quot.inductionOn C fun _ ↦ rfl
      right_inv := fun C ↦ Quot.inductionOn C fun _ ↦ rfl }
  exact Nat.card_congr heq

/-- If `F ≤ H`, then `H` has at most as many connected components as `F`. -/
theorem card_connectedComponent_le_of_le [Finite V] {F H : SimpleGraph V} (hFH : F ≤ H) :
    Nat.card H.ConnectedComponent ≤ Nat.card F.ConnectedComponent := by
  have hsurj : Function.Surjective (ConnectedComponent.map (Hom.ofLE hFH)) := by
    intro C
    obtain ⟨v, rfl⟩ := C.exists_rep
    exact ⟨F.connectedComponentMk v, rfl⟩
  exact Nat.card_le_card_of_surjective _ hsurj

/-- Every spanning forest `F` of a finite graph `H` satisfies `|E(F)| + c(H) = |V|`. -/
theorem ncard_edgeSet_add_card_connectedComponent_of_spanningForest [Finite V]
    {F H : SimpleGraph V} (hF : F.IsAcyclic) (hreach : F.Reachable = H.Reachable) :
    F.edgeSet.ncard + Nat.card H.ConnectedComponent = Nat.card V := by
  rw [← card_connectedComponent_eq_of_reachable_eq hreach]
  exact hF.ncard_edgeSet_add_card_connectedComponent

/-- Every acyclic subgraph `F ≤ H` on a finite vertex set has at most `|V| - c(H)` edges. -/
theorem ncard_edgeSet_add_card_connectedComponent_le_of_le_isAcyclic [Finite V]
    {F H : SimpleGraph V} (hFH : F ≤ H) (hF : F.IsAcyclic) :
    F.edgeSet.ncard + Nat.card H.ConnectedComponent ≤ Nat.card V := by
  have h1 := hF.ncard_edgeSet_add_card_connectedComponent
  have h2 := card_connectedComponent_le_of_le hFH
  omega

/-- Every spanning tree of `G` has at most `q = redForestSize G E_r` red edges. -/
theorem redEdgeCount_le_redForestSize [Finite V] {G T : SimpleGraph V}
    (hT : G.IsSpanningTree T) (E_r : Set (Sym2 V)) :
    redEdgeCount T E_r ≤ redForestSize G E_r := by
  rw [redEdgeCount_eq_ncard_edgeSet_redGraph]
  have hle : redGraph T E_r ≤ redGraph G E_r := redGraph_mono hT.1 E_r
  have hacyc : (redGraph T E_r).IsAcyclic := hT.2.isAcyclic.anti (redGraph_le T E_r)
  have h1 := ncard_edgeSet_add_card_connectedComponent_le_of_le_isAcyclic hle hacyc
  have h2 := redForestSize_add_redComponentCount G E_r
  rw [redComponentCount_eq] at h2
  omega

/-- Every spanning tree of `G` has at most `q_b = blueForestSize G E_r` blue edges. -/
theorem blueEdgeCount_le_blueForestSize [Finite V] {G T : SimpleGraph V}
    (hT : G.IsSpanningTree T) (E_r : Set (Sym2 V)) :
    blueEdgeCount T E_r ≤ blueForestSize G E_r := by
  rw [blueEdgeCount_eq_ncard_edgeSet_blueGraph]
  have hle : blueGraph T E_r ≤ blueGraph G E_r := blueGraph_mono hT.1 E_r
  have hacyc : (blueGraph T E_r).IsAcyclic := hT.2.isAcyclic.anti (blueGraph_le T E_r)
  have h1 := ncard_edgeSet_add_card_connectedComponent_le_of_le_isAcyclic hle hacyc
  have h2 := blueForestSize_add_blueComponentCount G E_r
  rw [blueComponentCount_eq] at h2
  omega

/-- Every finite connected graph admits a spanning tree with exactly `q = redForestSize G E_r`
red edges (obtained by extending a spanning forest of `G_r` to a spanning tree of `G`). -/
theorem exists_spanningTree_redEdgeCount_eq_redForestSize [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (E_r : Set (Sym2 V)) :
    ∃ T, G.IsSpanningTree T ∧ redEdgeCount T E_r = redForestSize G E_r := by
  obtain ⟨F, hFr, hFacyc, hFreach⟩ := (redGraph G E_r).exists_isAcyclic_reachable_eq_le
  obtain ⟨T, hFT, hTG, hTtree⟩ :=
    hG.exists_isTree_le_of_le_of_isAcyclic (hFr.trans (redGraph_le G E_r)) hFacyc
  have hF_le_redT : F ≤ redGraph T E_r := by
    intro u v huv
    exact redGraph_adj.mpr ⟨hFT huv, (redGraph_adj.mp (hFr huv)).2⟩
  have hcardF : F.edgeSet.ncard = redForestSize G E_r := by
    have h1 := ncard_edgeSet_add_card_connectedComponent_of_spanningForest hFacyc hFreach
    have h2 := redForestSize_add_redComponentCount G E_r
    rw [redComponentCount_eq] at h2
    omega
  have hge : redForestSize G E_r ≤ redEdgeCount T E_r := by
    rw [redEdgeCount_eq_ncard_edgeSet_redGraph, ← hcardF]
    exact Set.ncard_le_ncard (edgeSet_mono hF_le_redT) (Set.toFinite _)
  have hle : redEdgeCount T E_r ≤ redForestSize G E_r :=
    redEdgeCount_le_redForestSize ⟨hTG, hTtree⟩ E_r
  exact ⟨T, ⟨hTG, hTtree⟩, le_antisymm hle hge⟩

/-- Every finite connected graph admits a spanning tree with exactly `q_b = blueForestSize G E_r`
blue edges (obtained by extending a spanning forest of `G_b` to a spanning tree of `G`). -/
theorem exists_spanningTree_blueEdgeCount_eq_blueForestSize [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (E_r : Set (Sym2 V)) :
    ∃ T, G.IsSpanningTree T ∧ blueEdgeCount T E_r = blueForestSize G E_r := by
  obtain ⟨F, hFb, hFacyc, hFreach⟩ := (blueGraph G E_r).exists_isAcyclic_reachable_eq_le
  obtain ⟨T, hFT, hTG, hTtree⟩ :=
    hG.exists_isTree_le_of_le_of_isAcyclic (hFb.trans (blueGraph_le G E_r)) hFacyc
  have hF_le_blueT : F ≤ blueGraph T E_r := by
    intro u v huv
    exact blueGraph_adj.mpr ⟨hFT huv, (blueGraph_adj.mp (hFb huv)).2⟩
  have hcardF : F.edgeSet.ncard = blueForestSize G E_r := by
    have h1 := ncard_edgeSet_add_card_connectedComponent_of_spanningForest hFacyc hFreach
    have h2 := blueForestSize_add_blueComponentCount G E_r
    rw [blueComponentCount_eq] at h2
    omega
  have hge : blueForestSize G E_r ≤ blueEdgeCount T E_r := by
    rw [blueEdgeCount_eq_ncard_edgeSet_blueGraph, ← hcardF]
    exact Set.ncard_le_ncard (edgeSet_mono hF_le_blueT) (Set.toFinite _)
  have hle : blueEdgeCount T E_r ≤ blueForestSize G E_r :=
    blueEdgeCount_le_blueForestSize ⟨hTG, hTtree⟩ E_r
  exact ⟨T, ⟨hTG, hTtree⟩, le_antisymm hle hge⟩

/-- Every binary-weight minimum spanning tree of `G` contains exactly `q = redForestSize G E_r`
red edges. -/
theorem isMST_redEdgeCount_eq_redForestSize [Finite V] {G T : SimpleGraph V} {E_r : Set (Sym2 V)}
    (hT : G.IsMST (binaryWeight E_r) T) :
    redEdgeCount T E_r = redForestSize G E_r := by
  have hG : G.Connected := hT.1.2.connected.mono hT.1.1
  obtain ⟨T₀, hT₀, hq⟩ := exists_spanningTree_redEdgeCount_eq_redForestSize hG E_r
  have hge : redForestSize G E_r ≤ redEdgeCount T E_r :=
    hq ▸ (isMST_binaryWeight_iff.mp hT).2 T₀ hT₀
  exact le_antisymm (redEdgeCount_le_redForestSize hT.1 E_r) hge

/-- Every binary-weight maximum spanning tree of `G` contains exactly `q_b = blueForestSize G E_r`
blue edges. -/
theorem isMaxST_blueEdgeCount_eq_blueForestSize [Finite V] {G T : SimpleGraph V}
    {E_r : Set (Sym2 V)} (hT : IsMaxST G (binaryWeight E_r) T) :
    blueEdgeCount T E_r = blueForestSize G E_r := by
  have hG : G.Connected := hT.isSpanningTree.2.connected.mono hT.isSpanningTree.1
  obtain ⟨T₀, hT₀, hqb⟩ := exists_spanningTree_blueEdgeCount_eq_blueForestSize hG E_r
  have hge : blueForestSize G E_r ≤ blueEdgeCount T E_r :=
    hqb ▸ (isMaxST_binaryWeight_iff.mp hT).2 T₀ hT₀
  exact le_antisymm (blueEdgeCount_le_blueForestSize hT.isSpanningTree E_r) hge

/-- A spanning tree `T` of `G` is a binary-weight MST if and only if it has `redForestSize G E_r`
red edges (equivalently, `redComponentCount G E_r - 1` blue edges). -/
theorem isMST_binaryWeight_iff_redEdgeCount_eq [Finite V] {G T : SimpleGraph V}
    {E_r : Set (Sym2 V)} :
    G.IsMST (binaryWeight E_r) T ↔
      G.IsSpanningTree T ∧ redEdgeCount T E_r = redForestSize G E_r := by
  constructor
  · intro h
    exact ⟨h.1, isMST_redEdgeCount_eq_redForestSize h⟩
  · rintro ⟨hT, hred⟩
    rw [isMST_binaryWeight_iff]
    refine ⟨hT, fun T' hT' ↦ ?_⟩
    rw [hred]
    exact redEdgeCount_le_redForestSize hT' E_r

/-- A spanning tree `T` of `G` is a binary-weight MaxST if and only if it has `blueForestSize G E_r`
blue edges (equivalently, `blueComponentCount G E_r - 1` red edges). -/
theorem isMaxST_binaryWeight_iff_blueEdgeCount_eq [Finite V] {G T : SimpleGraph V}
    {E_r : Set (Sym2 V)} :
    IsMaxST G (binaryWeight E_r) T ↔
      G.IsSpanningTree T ∧ blueEdgeCount T E_r = blueForestSize G E_r := by
  constructor
  · intro h
    exact ⟨h.isSpanningTree, isMaxST_blueEdgeCount_eq_blueForestSize h⟩
  · rintro ⟨hT, hblue⟩
    rw [isMaxST_binaryWeight_iff]
    refine ⟨hT, fun T' hT' ↦ ?_⟩
    rw [hblue]
    exact blueEdgeCount_le_blueForestSize hT' E_r

end ForestSizesAndBinaryMST

end Papers.arxiv_2401_07341
