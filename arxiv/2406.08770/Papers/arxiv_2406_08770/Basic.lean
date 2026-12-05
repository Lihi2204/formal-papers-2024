module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Randy Davila, "Lower bounds for the total
   (distance) $k$-domination number of a graph", arXiv:2406.08770,
   https://arxiv.org/abs/2406.08770. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.TotalDomination.Distance

import PaperLib.Combinatorics.SimpleGraph.MetricBall
import TauCeti.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Combinatorics.SimpleGraph.Finite

/-!
# Preliminaries and Spanning-Tree Reduction for Total Distance $k$-Domination

This module formalizes the sub-total distance $k$-domination number $\mathrm{sub}_k^t(G)$ and
the two foundational results from Section 2 ("Preliminaries") of Randy Davila, *Lower bounds for
the total (distance) $k$-domination number of a graph* (`arXiv:2406.08770`), in Lean with standard
axioms:

1. **Sub-total distance $k$-domination number (`subTotalDistDomNum`)**: defined as the smallest
   prefix length $j \in \mathbb{N}$ whose descending $k$-degree prefix sum reaches $|V(G)|$,
   together with its definitional unfolding (`subTotalDistDomNum_def`), upper-bound and attainment
   properties (`subTotalDistDomNum_le_of_le_sum`, `card_le_sum_subTotalDistDomNum`,
   `subTotalDistDomNum_le_card`), and positivity on nonempty isolate-free graphs
   (`one_le_subTotalDistDomNum`).
2. **Spanning-subgraph monotonicity (`prop_basic`)**: if $H \le G$ has no isolated vertices and
   $k \ge 1$, then $\gamma_k^t(G) \le \gamma_k^t(H)$.
3. **Distance-preserving total-$k$-dominating spanning trees (`lem_spanning_tree`)**: every
   nontrivial finite connected graph $G$ admits a spanning tree $T \le G$ with
   $\gamma_k^t(T) = \gamma_k^t(G)$ for all $k \ge 1$. The proof builds a shortest-path BFS forest
   $F_0$ rooted at a minimum total distance $k$-dominating set $S$, lifts a spanning forest of an
   auxiliary isolate-free graph on $S$ to preserve mutual $k$-domination inside $S$, proves
   acyclicity of the union $F_1$, and extends $F_1$ to a spanning tree $T \le G$.

## Main declarations

- `Papers.arxiv_2406_08770.subTotalDistDomNum`
- `Papers.arxiv_2406_08770.subTotalDistDomNum_def`
- `Papers.arxiv_2406_08770.subTotalDistDomNum_le_of_le_sum`
- `Papers.arxiv_2406_08770.card_le_sum_subTotalDistDomNum`
- `Papers.arxiv_2406_08770.subTotalDistDomNum_le_card`
- `Papers.arxiv_2406_08770.one_le_subTotalDistDomNum`
- `Papers.arxiv_2406_08770.prop_basic`
- `Papers.arxiv_2406_08770.lem_spanning_tree`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2406.08770`):
- Proposition 1 (L241--246): `prop_basic`.
- Lemma 2 (L249--274): `lem_spanning_tree`.
- Section 3 definition of $\mathrm{sub}_k^t(G)$ (L298--301): `subTotalDistDomNum`.
-/

@[expose] public section

namespace Papers.arxiv_2406_08770

/-! ### 1. Sub-Total Distance $k$-Domination Number -/

section SubTotalDistDomination

/-- The **sub-total distance `k`-domination number** $\mathrm{sub}_k^t(G)$ of a finite graph
`G`, defined as the least `j : ℕ` such that the first `j` entries of
`G.sortedDistDegreeSeqDesc k` sum to at least `Fintype.card V`. -/
noncomputable def subTotalDistDomNum {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) : ℕ :=
  sInf {j : ℕ | Fintype.card V ≤
    ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ i.val < j),
      G.sortedDistDegreeSeqDesc k i}

/-- Definitional unfolding of `subTotalDistDomNum`. -/
lemma subTotalDistDomNum_def {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    subTotalDistDomNum G k =
      sInf {j : ℕ | Fintype.card V ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ i.val < j),
          G.sortedDistDegreeSeqDesc k i} :=
  rfl

/-- Any index `j` whose descending `k`-degree prefix sum reaches `Fintype.card V` bounds
`subTotalDistDomNum G k` from above. -/
lemma subTotalDistDomNum_le_of_le_sum {V : Type*} [Fintype V] {G : SimpleGraph V} {k j : ℕ}
    (hj : Fintype.card V ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ i.val < j),
        G.sortedDistDegreeSeqDesc k i) :
    subTotalDistDomNum G k ≤ j := by
  rw [subTotalDistDomNum_def]
  exact Nat.sInf_le hj

private lemma card_le_sum_filter_card_sortedDistDegreeSeqDesc {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k) (hG : G.HasNoIsolatedVertices) :
    Fintype.card V ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ i.val < Fintype.card V),
        G.sortedDistDegreeSeqDesc k i := by
  classical
  have hGk : (G.graphPower k).HasNoIsolatedVertices := hG.graphPower_of_one_le hk
  have hrel : ∀ v : V, 1 ≤ (G.graphPower k).relDegree v Finset.univ := fun v ↦ by
    obtain ⟨w, hw⟩ := hGk v
    rw [SimpleGraph.relDegree_eq_card_filter, Finset.one_le_card]
    exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩⟩
  calc
    Fintype.card V = ∑ _v : V, 1 := by simp
    _ ≤ ∑ v : V, (G.graphPower k).relDegree v Finset.univ :=
        Finset.sum_le_sum fun v _ ↦ hrel v
    _ ≤ ∑ i ∈ Finset.univ.filter
          (fun i : Fin (Fintype.card V) ↦ i.val < (Finset.univ : Finset V).card),
          G.sortedDistDegreeSeqDesc k i :=
        G.sum_relDegree_le_sum_filter_sortedDistDegreeSeqDesc k Finset.univ
    _ = ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ i.val < Fintype.card V),
          G.sortedDistDegreeSeqDesc k i := by
        simp [Finset.card_univ]

/-- For `1 ≤ k` and an isolate-free finite graph `G`, the prefix sum of the first
`subTotalDistDomNum G k` descending `k`-degrees is at least `Fintype.card V`. -/
theorem card_le_sum_subTotalDistDomNum {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hk : 1 ≤ k) (hG : G.HasNoIsolatedVertices) :
    Fintype.card V ≤
      ∑ i ∈ Finset.univ.filter
        (fun i : Fin (Fintype.card V) ↦ i.val < subTotalDistDomNum G k),
        G.sortedDistDegreeSeqDesc k i := by
  rw [subTotalDistDomNum_def]
  exact Nat.sInf_mem (s := {j : ℕ | Fintype.card V ≤
    ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ i.val < j),
      G.sortedDistDegreeSeqDesc k i})
    ⟨Fintype.card V, card_le_sum_filter_card_sortedDistDegreeSeqDesc hk hG⟩

/-- For `1 ≤ k` and an isolate-free finite graph `G`, `subTotalDistDomNum G k ≤ Fintype.card V`. -/
theorem subTotalDistDomNum_le_card {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hk : 1 ≤ k) (hG : G.HasNoIsolatedVertices) :
    subTotalDistDomNum G k ≤ Fintype.card V :=
  subTotalDistDomNum_le_of_le_sum (card_le_sum_filter_card_sortedDistDegreeSeqDesc hk hG)

/-- On a nonempty isolate-free finite graph with `1 ≤ k`, `1 ≤ subTotalDistDomNum G k`. -/
theorem one_le_subTotalDistDomNum {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    {k : ℕ} (hk : 1 ≤ k) (hG : G.HasNoIsolatedVertices) :
    1 ≤ subTotalDistDomNum G k := by
  by_contra hlt
  have h0 : subTotalDistDomNum G k = 0 := by omega
  have hle := card_le_sum_subTotalDistDomNum hk hG
  rw [h0] at hle
  simp only [Nat.not_lt_zero, Finset.filter_false, Finset.sum_empty] at hle
  exact absurd hle (not_le_of_gt Fintype.card_pos)

end SubTotalDistDomination

/-! ### 2. Spanning-Subgraph Monotonicity and Spanning-Tree Reduction -/

section SpanningTree

private lemma exists_walks_of_mem_darts {V : Type*} {G : SimpleGraph V} {x y : V}
    (p : G.Walk x y) {d : G.Dart} (hd : d ∈ p.darts) :
    ∃ (p₁ : G.Walk x d.fst) (p₂ : G.Walk d.snd y), p₁.length + 1 + p₂.length = p.length := by
  induction p with
  | nil => simp at hd
  | @cons u v w hadj q ih =>
    rw [SimpleGraph.Walk.darts_cons, List.mem_cons] at hd
    rcases hd with rfl | hdq
    · exact ⟨.nil, q, by simp [Nat.add_comm]⟩
    · obtain ⟨q₁, q₂, hlen⟩ := ih hdq
      refine ⟨.cons hadj q₁, q₂, ?_⟩
      simp only [SimpleGraph.Walk.length_cons]
      omega

private noncomputable def heightToSet {V : Type*} (G : SimpleGraph V) (S : Finset V) (v : V) :
    ℕ :=
  (G.edistToSet v (S : Set V)).toNat

private lemma heightToSet_spec {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {S : Finset V} (hSne : S.Nonempty) (v : V) :
    ∃ s ∈ S, G.edistToSet v (S : Set V) = (G.dist v s : ℕ∞) ∧
      heightToSet G S v = G.dist v s ∧ ∀ s' ∈ S, G.dist v s ≤ G.dist v s' := by
  obtain ⟨s₀, hs₀, hmin⟩ := Finset.exists_min_image S (fun s ↦ G.dist v s) hSne
  have hed : G.edistToSet v (S : Set V) = (G.dist v s₀ : ℕ∞) := by
    refine le_antisymm ?_ ?_
    · calc
        G.edistToSet v (S : Set V) ≤ G.edist v s₀ :=
          SimpleGraph.edistToSet_le_of_mem (Finset.mem_coe.mpr hs₀)
        _ = (G.dist v s₀ : ℕ∞) := ((hconn v s₀).coe_dist_eq_edist).symm
    · rw [SimpleGraph.le_edistToSet_iff]
      intro s hs
      rw [← (hconn v s).coe_dist_eq_edist]
      exact Nat.cast_le.mpr (hmin s (Finset.mem_coe.mp hs))
  refine ⟨s₀, hs₀, hed, ?_, hmin⟩
  rw [heightToSet, hed, ENat.toNat_natCast]

private lemma heightToSet_le_walk_length {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {S : Finset V} (hSne : S.Nonempty) {v s : V} (hs : s ∈ S) (p : G.Walk v s) :
    heightToSet G S v ≤ p.length := by
  obtain ⟨s₀, _, _, heq, hmin⟩ := heightToSet_spec hconn hSne v
  rw [heq]
  exact (hmin s hs).trans (SimpleGraph.dist_le p)

private lemma exists_adj_heightToSet_add_one {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {S : Finset V} (hSne : S.Nonempty) {v : V} (hv : v ∉ S) :
    ∃ u : V, G.Adj v u ∧ heightToSet G S u + 1 = heightToSet G S v := by
  obtain ⟨s₀, hs₀, _, heq, _⟩ := heightToSet_spec hconn hSne v
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist v s₀
  have hne : v ≠ s₀ := fun hvs ↦ hv (hvs ▸ hs₀)
  have hnil : ¬ p.Nil := SimpleGraph.Walk.not_nil_of_ne hne
  let u : V := p.snd
  have hadj : G.Adj v u := p.adj_snd hnil
  have hlen : p.tail.length + 1 = heightToSet G S v := by
    rw [p.length_tail_add_one hnil, hp, heq]
  have hu_le : heightToSet G S u ≤ p.tail.length :=
    heightToSet_le_walk_length hconn hSne hs₀ p.tail
  obtain ⟨s₁, hs₁, _, heq₁, _⟩ := heightToSet_spec hconn hSne u
  have hv_le : heightToSet G S v ≤ heightToSet G S u + 1 := by
    have htri := hconn.dist_triangle (u := v) (v := u) (w := s₁)
    have hduv : G.dist v u = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
    have hle1 : heightToSet G S v ≤ G.dist v s₁ := by
      obtain ⟨_, _, _, heqv, hminv⟩ := heightToSet_spec hconn hSne v
      rw [heqv]
      exact hminv s₁ hs₁
    rw [heq₁]
    omega
  exact ⟨u, hadj, by omega⟩

private noncomputable def bfsParent {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {S : Finset V} (hSne : S.Nonempty) (v : V) : V := by
  classical
  exact if hv : v ∈ S then v else Classical.choose (exists_adj_heightToSet_add_one hconn hSne hv)

private lemma bfsParent_adj {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {S : Finset V} (hSne : S.Nonempty) {v : V} (hv : v ∉ S) :
    G.Adj v (bfsParent hconn hSne v) := by
  classical
  rw [bfsParent]
  split_ifs
  exact (Classical.choose_spec (exists_adj_heightToSet_add_one hconn hSne hv)).1

private lemma heightToSet_bfsParent_add_one {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {S : Finset V} (hSne : S.Nonempty) {v : V} (hv : v ∉ S) :
    heightToSet G S (bfsParent hconn hSne v) + 1 = heightToSet G S v := by
  classical
  rw [bfsParent]
  split_ifs
  exact (Classical.choose_spec (exists_adj_heightToSet_add_one hconn hSne hv)).2

private noncomputable def bfsRoot {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {S : Finset V} (hSne : S.Nonempty) (v : V) : S := by
  classical
  exact if hv : v ∈ S then ⟨v, hv⟩ else bfsRoot hconn hSne (bfsParent hconn hSne v)
termination_by heightToSet G S v
decreasing_by
  have hdec := heightToSet_bfsParent_add_one hconn hSne hv
  omega

private lemma bfsRoot_of_mem {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {S : Finset V} (hSne : S.Nonempty) {v : V} (hv : v ∈ S) :
    bfsRoot hconn hSne v = ⟨v, hv⟩ := by
  classical
  rw [bfsRoot]
  simp [hv]

private lemma bfsRoot_of_notMem {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {S : Finset V} (hSne : S.Nonempty) {v : V} (hv : v ∉ S) :
    bfsRoot hconn hSne v = bfsRoot hconn hSne (bfsParent hconn hSne v) := by
  classical
  rw [bfsRoot]
  simp [hv]

private def bfsForest {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {S : Finset V} (hSne : S.Nonempty) : SimpleGraph V where
  Adj u v := (u ∉ S ∧ bfsParent hconn hSne u = v) ∨ (v ∉ S ∧ bfsParent hconn hSne v = u)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun v h ↦ by
    rcases h with ⟨hv, hpeq⟩ | ⟨hv, hpeq⟩
    · have hadj := bfsParent_adj hconn hSne hv
      rw [hpeq] at hadj
      exact G.loopless.irrefl v hadj
    · have hadj := bfsParent_adj hconn hSne hv
      rw [hpeq] at hadj
      exact G.loopless.irrefl v hadj⟩

private lemma bfsForest_le {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {S : Finset V} (hSne : S.Nonempty) : bfsForest hconn hSne ≤ G := by
  intro u v huv
  rcases huv with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
  · exact bfsParent_adj hconn hSne hu
  · exact (bfsParent_adj hconn hSne hv).symm

private lemma bfsForest_isAcyclic {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {S : Finset V} (hSne : S.Nonempty) : (bfsForest hconn hSne).IsAcyclic := by
  refine SimpleGraph.isAcyclic_of_forall_adj_le_eq (heightToSet G S) ?_
  intro v u w hvu hvw hu hv
  have h1 : v ∉ S ∧ bfsParent hconn hSne v = u := by
    rcases hvu with ⟨hnv, heq⟩ | ⟨hnu, heq⟩
    · exact ⟨hnv, heq⟩
    · have hadd := heightToSet_bfsParent_add_one hconn hSne hnu
      rw [heq] at hadd
      omega
  have h2 : v ∉ S ∧ bfsParent hconn hSne v = w := by
    rcases hvw with ⟨hnv, heq⟩ | ⟨hnw, heq⟩
    · exact ⟨hnv, heq⟩
    · have hadd := heightToSet_bfsParent_add_one hconn hSne hnw
      rw [heq] at hadd
      omega
  rw [← h1.2, ← h2.2]

private lemma bfsRoot_eq_of_bfsForest_adj {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {S : Finset V} (hSne : S.Nonempty) {u v : V} (hadj : (bfsForest hconn hSne).Adj u v) :
    bfsRoot hconn hSne u = bfsRoot hconn hSne v := by
  rcases hadj with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
  · exact bfsRoot_of_notMem hconn hSne hu
  · exact (bfsRoot_of_notMem hconn hSne hv).symm

private lemma bfsForest_edist_bfsRoot_le {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {S : Finset V} (hSne : S.Nonempty) (n : ℕ) :
    ∀ v : V, heightToSet G S v = n →
      (bfsForest hconn hSne).edist v (bfsRoot hconn hSne v : V) ≤ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro v hn
    by_cases hv : v ∈ S
    · rw [bfsRoot_of_mem hconn hSne hv]
      simp
    · let u := bfsParent hconn hSne v
      have hadd := heightToSet_bfsParent_add_one hconn hSne hv
      have hlt : heightToSet G S u < n := by
        change heightToSet G S (bfsParent hconn hSne v) < n
        omega
      have ihu := ih (heightToSet G S u) hlt u rfl
      have hadj : (bfsForest hconn hSne).Adj v u := Or.inl ⟨hv, rfl⟩
      have hed1 : (bfsForest hconn hSne).edist v u = 1 :=
        SimpleGraph.edist_eq_one_iff_adj.mpr hadj
      rw [bfsRoot_of_notMem hconn hSne hv]
      change (bfsForest hconn hSne).edist v (bfsRoot hconn hSne u : V) ≤ (n : ℕ∞)
      calc
        (bfsForest hconn hSne).edist v (bfsRoot hconn hSne u : V)
            ≤ (bfsForest hconn hSne).edist v u +
                (bfsForest hconn hSne).edist u (bfsRoot hconn hSne u : V) :=
              SimpleGraph.edist_triangle
        _ ≤ 1 + (heightToSet G S u : ℕ∞) := by
              rw [hed1]
              exact add_le_add le_rfl ihu
        _ = (n : ℕ∞) := by
              rw [add_comm (1 : ℕ∞)]
              exact_mod_cast hadd.trans hn

/-- Spanning-subgraph monotonicity: for `k ≥ 1`, if `H ≤ G` has no isolated vertices, then
`G.totalDistDomNum k ≤ H.totalDistDomNum k`. -/
theorem prop_basic {V : Type*} [Fintype V] {G H : SimpleGraph V} {k : ℕ}
    (hk : 1 ≤ k) (hHG : H ≤ G) (hH : H.HasNoIsolatedVertices) :
    G.totalDistDomNum k ≤ H.totalDistDomNum k :=
  SimpleGraph.totalDistDomNum_le_of_le hHG (hH.graphPower_of_one_le hk)

/-- Every nontrivial finite connected graph `G` has a spanning tree `T ≤ G` preserving its total
distance `k`-domination number for every `k ≥ 1`. -/
theorem lem_spanning_tree {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    (hconn : G.Connected) {k : ℕ} (hk : 1 ≤ k) :
    ∃ T ≤ G, T.IsTree ∧ T.totalDistDomNum k = G.totalDistDomNum k := by
  classical
  have hG_noiso : G.HasNoIsolatedVertices :=
    PaperLib.SimpleGraph.HasNoIsolatedVertices.connected hconn
  obtain ⟨S, hS_dom, hS_card⟩ :=
    SimpleGraph.exists_isTotalDistDominatingSet_card_eq_totalDistDomNum
      (hG_noiso.graphPower_of_one_le hk)
  have hS_ne : S.Nonempty := by
    obtain ⟨v⟩ := ‹Nontrivial V›.to_nonempty
    obtain ⟨u, hu, _⟩ := (SimpleGraph.isTotalDistDominatingSet_iff.mp hS_dom) v
    exact ⟨u, Finset.mem_coe.mp hu⟩
  have hh_le_k : ∀ v : V, heightToSet G S v ≤ k := fun v ↦ by
    obtain ⟨u, hu, _, hed⟩ := (SimpleGraph.isTotalDistDominatingSet_iff.mp hS_dom) v
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist v u
    have hpk : p.length ≤ k := by
      have hcoe : (p.length : ℕ∞) ≤ k := by
        rw [hp, (hconn v u).coe_dist_eq_edist]
        exact hed
      exact Nat.cast_le.mp hcoe
    exact (heightToSet_le_walk_length hconn hS_ne (Finset.mem_coe.mp hu) p).trans hpk
  let F₀ : SimpleGraph V := bfsForest hconn hS_ne
  let r : V → S := bfsRoot hconn hS_ne
  let K : SimpleGraph S := {
    Adj a b := a ≠ b ∧ ∃ u w : V, r u = a ∧ r w = b ∧ G.Adj u w ∧
      heightToSet G S u + 1 + heightToSet G S w ≤ k
    symm := ⟨fun a b ⟨hne, u, w, hu, hw, hadj, hlen⟩ ↦
      ⟨hne.symm, w, u, hw, hu, hadj.symm, by omega⟩⟩
    loopless := ⟨fun a ⟨hne, _⟩ ↦ hne rfl⟩
  }
  have hK_noiso : K.HasNoIsolatedVertices := by
    intro a
    obtain ⟨s₀, hs₀, hs₀_ne, hed⟩ :=
      (SimpleGraph.isTotalDistDominatingSet_iff.mp hS_dom) a.1
    have hs₀S : s₀ ∈ S := Finset.mem_coe.mp hs₀
    let b₀ : S := ⟨s₀, hs₀S⟩
    have hba : b₀ ≠ a := fun h ↦ hs₀_ne (congrArg Subtype.val h)
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist a.1 s₀
    have hpk : p.length ≤ k := by
      have hcoe : (p.length : ℕ∞) ≤ k := by
        rw [hp, (hconn a.1 s₀).coe_dist_eq_edist]
        exact hed
      exact Nat.cast_le.mp hcoe
    let A : Set V := {x : V | r x = a}
    have haA : a.1 ∈ A := bfsRoot_of_mem hconn hS_ne a.2
    have hs₀A : s₀ ∉ A := by
      intro hmem
      have hrb : r s₀ = b₀ := bfsRoot_of_mem hconn hS_ne hs₀S
      exact hba (hrb.symm.trans hmem)
    obtain ⟨d, hd, hdu, hdw⟩ := p.exists_boundary_dart A haA hs₀A
    obtain ⟨p₁, p₂, hlen⟩ := exists_walks_of_mem_darts p hd
    have hru : r d.fst = a := hdu
    have hrw_ne : r d.snd ≠ a := hdw
    have h1 : heightToSet G S d.fst ≤ p₁.length :=
      (heightToSet_le_walk_length hconn hS_ne a.2 p₁.reverse).trans_eq
        (SimpleGraph.Walk.length_reverse p₁)
    have h2 : heightToSet G S d.snd ≤ p₂.length :=
      heightToSet_le_walk_length hconn hS_ne hs₀S p₂
    refine ⟨r d.snd, hrw_ne.symm, d.fst, d.snd, hru, rfl, d.adj, ?_⟩
    omega
  obtain ⟨F_K, hFK_le, hFK_acyc, hFK_reach⟩ := K.exists_isAcyclic_reachable_eq_le
  have hFK_noiso : F_K.HasNoIsolatedVertices := fun a ↦ by
    obtain ⟨b, hab⟩ := hK_noiso a
    have hne : a ≠ b := hab.1
    have hreach : F_K.Reachable a b := by
      rw [hFK_reach]
      exact hab.reachable
    obtain ⟨q⟩ := hreach
    exact ⟨q.snd, q.adj_snd (SimpleGraph.Walk.not_nil_of_ne hne)⟩
  have hex_lift : ∀ e ∈ F_K.edgeSet,
      ∃ p : V × V, G.Adj p.1 p.2 ∧ Sym2.map r s(p.1, p.2) = e ∧
        heightToSet G S p.1 + 1 + heightToSet G S p.2 ≤ k := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      have hadj_K : K.Adj a b := hFK_le (F_K.mem_edgeSet.mp he)
      obtain ⟨_, u, w, hu, hw, hadj_G, hlen⟩ := hadj_K
      refine ⟨(u, w), hadj_G, ?_, hlen⟩
      simp [hu, hw]
  let liftPair (e : F_K.edgeSet) : V × V := Classical.choose (hex_lift e.1 e.2)
  let liftEdge (e : F_K.edgeSet) : Sym2 V := s((liftPair e).1, (liftPair e).2)
  let E_lift : Set (Sym2 V) := Set.range liftEdge
  have hElift_sub : E_lift ⊆ G.edgeSet := by
    rintro _ ⟨e, rfl⟩
    exact G.mem_edgeSet.mpr (Classical.choose_spec (hex_lift e.1 e.2)).1
  let F₁ : SimpleGraph V := F₀ ⊔ SimpleGraph.fromEdgeSet E_lift
  have hF₁_le : F₁ ≤ G :=
    sup_le (bfsForest_le hconn hS_ne)
      ((SimpleGraph.fromEdgeSet_le G).mpr (Set.sdiff_subset.trans hElift_sub))
  have hF₁_acyc : F₁.IsAcyclic := by
    rw [SimpleGraph.isAcyclic_iff_forall_not_isCycle]
    intro v c hc
    by_cases hno : ∀ e ∈ c.edges, e ∉ E_lift
    · have hsub₀ : ∀ e ∈ c.edges, e ∈ F₀.edgeSet := fun e he ↦ by
        have he1 : e ∈ F₁.edgeSet := c.edges_subset_edgeSet he
        have hed : F₁.edgeSet = F₀.edgeSet ∪ (SimpleGraph.fromEdgeSet E_lift).edgeSet :=
          SimpleGraph.edgeSet_sup F₀ (SimpleGraph.fromEdgeSet E_lift)
        rw [hed, SimpleGraph.edgeSet_fromEdgeSet_of_subset hElift_sub] at he1
        exact he1.resolve_right (hno e he)
      exact bfsForest_isAcyclic hconn hS_ne (c.transfer F₀ hsub₀) (hc.transfer hsub₀)
    · push Not at hno
      obtain ⟨e₀, he₀_mem, ⟨e₀_K, he₀_eq⟩⟩ := hno
      have hnbridge : ¬ F₁.IsBridge e₀ := fun hbr ↦
        (SimpleGraph.isBridge_iff_forall_cycle_notMem (c.edges_subset_edgeSet he₀_mem)).mp
          hbr c hc he₀_mem
      let u := (liftPair e₀_K).1
      let w := (liftPair e₀_K).2
      have he₀_uw : e₀ = s(u, w) := he₀_eq.symm
      rw [he₀_uw, SimpleGraph.isBridge_iff] at hnbridge
      push Not at hnbridge
      obtain ⟨q⟩ := hnbridge
      have hmap_reach : ∀ {x y : V} (q' : (F₁.deleteEdges {s(u, w)}).Walk x y),
          (F_K.deleteEdges {e₀_K.1}).Reachable (r x) (r y) := by
        intro x y q'
        induction q' with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons x z y hadj _ ih =>
          rw [SimpleGraph.deleteEdges_adj] at hadj
          rcases hadj.1 with hadj0 | hadjL
          · have hreq : r x = r z := bfsRoot_eq_of_bfsForest_adj hconn hS_ne hadj0
            rw [hreq]
            exact ih
          · rw [SimpleGraph.fromEdgeSet_adj E_lift] at hadjL
            obtain ⟨⟨e₂_K, he₂_eq⟩, _⟩ := hadjL
            have hspec₂ := Classical.choose_spec (hex_lift e₂_K.1 e₂_K.2)
            have hmap₂ : s(r x, r z) = e₂_K.1 := by
              have hsym : Sym2.map r (liftEdge e₂_K) = e₂_K.1 := hspec₂.2.1
              simpa [liftEdge, he₂_eq] using hsym
            have hadj_FK : F_K.Adj (r x) (r z) := by
              rw [← F_K.mem_edgeSet, hmap₂]
              exact e₂_K.2
            have hne_K : s(r x, r z) ≠ e₀_K.1 := by
              intro heq
              have hsub_eq : e₂_K = e₀_K := Subtype.ext (hmap₂.symm.trans heq)
              exact hadj.2 (Set.mem_singleton_iff.mpr (by rw [← he₂_eq, hsub_eq, he₀_eq, he₀_uw]))
            have hadj_del : (F_K.deleteEdges {e₀_K.1}).Adj (r x) (r z) :=
              SimpleGraph.deleteEdges_adj.mpr ⟨hadj_FK, hne_K⟩
            exact hadj_del.reachable.trans ih
      have hreach_K : (F_K.deleteEdges {e₀_K.1}).Reachable (r u) (r w) := hmap_reach q
      have hspec₀ := Classical.choose_spec (hex_lift e₀_K.1 e₀_K.2)
      have hmap₀ : s(r u, r w) = e₀_K.1 := hspec₀.2.1
      rw [← hmap₀] at hreach_K
      have hnbridge_K : ¬ F_K.IsBridge e₀_K.1 := by
        rw [← hmap₀, SimpleGraph.isBridge_iff]
        exact not_not.mpr hreach_K
      exact hnbridge_K ((SimpleGraph.isAcyclic_iff_forall_isBridge.mp hFK_acyc) e₀_K.2)
  obtain ⟨T, hF₁T, hTG, hT_tree⟩ := hconn.exists_isTree_le_of_le_of_isAcyclic hF₁_le hF₁_acyc
  refine ⟨T, hTG, hT_tree, le_antisymm ?_ ?_⟩
  · have hT_dom : T.IsTotalDistDominatingSet k (S : Set V) := by
      rw [SimpleGraph.isTotalDistDominatingSet_iff]
      intro v
      by_cases hv : v ∈ S
      · let a : S := ⟨v, hv⟩
        obtain ⟨b, hab⟩ := hFK_noiso a
        let e_K : F_K.edgeSet := ⟨s(a, b), F_K.mem_edgeSet.mpr hab⟩
        have hspec := Classical.choose_spec (hex_lift e_K.1 e_K.2)
        let u := (liftPair e_K).1
        let w := (liftPair e_K).2
        have hadj_G : G.Adj u w := hspec.1
        have hmap_e : s(r u, r w) = s(a, b) := hspec.2.1
        have hlen_uw : heightToSet G S u + 1 + heightToSet G S w ≤ k := hspec.2.2
        have hadj_L : (SimpleGraph.fromEdgeSet E_lift).Adj u w :=
          (SimpleGraph.fromEdgeSet_adj E_lift).mpr ⟨⟨e_K, rfl⟩, hadj_G.ne⟩
        have hadj_T : T.Adj u w := hF₁T (Or.inr hadj_L)
        have hed_T_uw : T.edist u w = 1 := SimpleGraph.edist_eq_one_iff_adj.mpr hadj_T
        have hed_T_u : T.edist (r u : V) u ≤ heightToSet G S u := by
          rw [SimpleGraph.edist_comm]
          exact (SimpleGraph.edist_anti (le_trans le_sup_left hF₁T)).trans
            (bfsForest_edist_bfsRoot_le hconn hS_ne _ u rfl)
        have hed_T_w : T.edist w (r w : V) ≤ heightToSet G S w :=
          (SimpleGraph.edist_anti (le_trans le_sup_left hF₁T)).trans
            (bfsForest_edist_bfsRoot_le hconn hS_ne _ w rfl)
        have hne_bv : (b : V) ≠ v := fun h ↦ hab.ne (Subtype.ext h.symm)
        refine ⟨b.1, Finset.mem_coe.mpr b.2, hne_bv, ?_⟩
        rcases Sym2.eq_iff.mp hmap_e with ⟨hru, hrw⟩ | ⟨hru, hrw⟩
        · have hv_eq : v = (r u : V) := congrArg Subtype.val hru.symm
          have hb_eq : b.1 = (r w : V) := congrArg Subtype.val hrw.symm
          rw [hv_eq, hb_eq]
          calc
            T.edist (r u : V) (r w : V)
                ≤ T.edist (r u : V) u + T.edist u (r w : V) := SimpleGraph.edist_triangle
            _ ≤ T.edist (r u : V) u + (T.edist u w + T.edist w (r w : V)) :=
                  add_le_add le_rfl SimpleGraph.edist_triangle
            _ ≤ (heightToSet G S u : ℕ∞) + (1 + (heightToSet G S w : ℕ∞)) :=
                  add_le_add hed_T_u (hed_T_uw ▸ add_le_add le_rfl hed_T_w)
            _ = ((heightToSet G S u + 1 + heightToSet G S w : ℕ) : ℕ∞) := by
                  push_cast; ring
            _ ≤ (k : ℕ∞) := Nat.cast_le.mpr hlen_uw
        · have hv_eq : v = (r w : V) := congrArg Subtype.val hrw.symm
          have hb_eq : b.1 = (r u : V) := congrArg Subtype.val hru.symm
          rw [hv_eq, hb_eq]
          have hed_T_wu : T.edist w u = 1 := by rw [SimpleGraph.edist_comm, hed_T_uw]
          have hed_T_w' : T.edist (r w : V) w ≤ heightToSet G S w := by
            rw [SimpleGraph.edist_comm]
            exact hed_T_w
          have hed_T_u' : T.edist u (r u : V) ≤ heightToSet G S u := by
            rw [SimpleGraph.edist_comm]
            exact hed_T_u
          calc
            T.edist (r w : V) (r u : V)
                ≤ T.edist (r w : V) w + T.edist w (r u : V) := SimpleGraph.edist_triangle
            _ ≤ T.edist (r w : V) w + (T.edist w u + T.edist u (r u : V)) :=
                  add_le_add le_rfl SimpleGraph.edist_triangle
            _ ≤ (heightToSet G S w : ℕ∞) + (1 + (heightToSet G S u : ℕ∞)) :=
                  add_le_add hed_T_w' (hed_T_wu ▸ add_le_add le_rfl hed_T_u')
            _ = ((heightToSet G S u + 1 + heightToSet G S w : ℕ) : ℕ∞) := by
                  push_cast; ring
            _ ≤ (k : ℕ∞) := Nat.cast_le.mpr hlen_uw
      · refine ⟨(r v : V), Finset.mem_coe.mpr (r v).2, fun heq ↦ hv (heq ▸ (r v).2), ?_⟩
        calc
          T.edist v (r v : V) ≤ F₀.edist v (r v : V) :=
            SimpleGraph.edist_anti (le_trans le_sup_left hF₁T)
          _ ≤ (heightToSet G S v : ℕ∞) := bfsForest_edist_bfsRoot_le hconn hS_ne _ v rfl
          _ ≤ (k : ℕ∞) := Nat.cast_le.mpr (hh_le_k v)
    exact (SimpleGraph.totalDistDomNum_le_of_isTotalDistDominatingSet hT_dom).trans_eq hS_card
  · exact prop_basic hk hTG
      (PaperLib.SimpleGraph.HasNoIsolatedVertices.connected hT_tree.connected)

end SpanningTree

end Papers.arxiv_2406_08770
