module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunyu Luo, Yi Zhou, Zhengren Wang, Mingyu
   Xiao, "A Faster Branching Algorithm for the Maximum $k$-Defective Clique Problem",
   arXiv:2407.16588, https://arxiv.org/abs/2407.16588. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions and Structural Properties for Maximum $k$-Defective Cliques

This module formalizes Section 2 ("Preliminary") and the structural foundation of Section 3
("An Exact Decompose-and-Branch Algorithm") of Chunyu Luo, Yi Zhou, Zhengren Wang, and Mingyu
Xiao, *A Faster Branching Algorithm for the Maximum $k$-Defective Clique Problem*
(`arXiv:2407.16588`).

## Main definitions

- `missingEdges`: the number of edges $|E(\overline{G[S]})|$ in the complement of the induced
  subgraph `G[S]`.
- `residualGap`: the integer gap $r(S) = k - |E(\overline{G[S]})| \in \mathbb{Z}$.
- `IsKDefectiveClique`: $S \subseteq V$ is a $k$-defective clique iff
  $|E(\overline{G[S]})| \le k$ (equivalently $|E(G[S])| \ge \binom{|S|}{2} - k$).
- `IsNontrivialMaxKDefectiveClique`: Definition 1 (non-trivial maximum $k$-defective clique of
  size at least $k + 2$).
- `commonNeighbors`: the common neighborhood $CN(S) = \bigcap_{u \in S} N(u)$ (equal to $V$ when
  $S = \emptyset$).
- `IsKDefectiveSet`: Definition 2 ($k$-defective set $D \subseteq V$).
- `maximalKDefectiveSet` and `cliquePart`: the canonical partition $Q = D(Q) \sqcup C(Q)$ of a
  $k$-defective clique into its unique inclusion-maximal $k$-defective set and a clique in
  $CN(D(Q))$.
- `IsFeasibleSolution` and `omegaK`: Definition 3 (general $k$-defective clique problem for an
  instance $I = (G, P, R)$ and its optimum $\omega_k(I)$).
- `vertexWeight`: the non-neighbor count $w(u) = |P| - |N(u) \cap P|$.

## Main results

- `twoHop_property`: Lemma 1 (`lemma_twohop_prop`, `main.tex:289-293`), showing every
  $k$-defective clique of size $\ge k + 2$ induces a connected subgraph of diameter at most $2$.
- `twoHop_sharpness`: sharpness example (`main.tex:295`), showing an isolated vertex together
  with a $k$-clique forms a disconnected $k$-defective clique of size $k + 1$.
- `IsKDefectiveSet.card_le_two_mul`: size bound $|D| \le 2k$ (`main.tex:314`).
- `maximalKDefectiveSet_unique_maximal` and `partition_kDefectiveClique`: uniqueness of the
  inclusion-maximal $k$-defective set $D(Q)$ and partition $Q = D(Q) \sqcup C(Q)$ with
  $C(Q) \subseteq CN(D(Q))$ (`main.tex:317-322`).
- `missingEdges_union_of_disjoint`: exact missing-edge decomposition for disjoint unions.
-/

public section

open scoped Finset

namespace Papers.arxiv_2407_16588

section VertexWeight

variable {V : Type*}

/-- The non-neighbor weight $w(u) = |P| - |N(u) \cap P|$ of a vertex `u` with respect to `P`
(`main.tex:559`). For `u ∉ P`, this counts the vertices in `P` not adjacent to `u`. -/
def vertexWeight (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset V) (u : V) : ℕ :=
  #(P.filter fun p ↦ ¬ G.Adj u p)

/-- Filter-cardinality characterization of `vertexWeight`. -/
theorem vertexWeight_eq (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset V) (u : V) :
    vertexWeight G P u = #(P.filter fun p ↦ ¬ G.Adj u p) := by
  rfl

/-- Equivalence between `vertexWeight G P u` and `|P| - |N(u) \cap P|`. -/
theorem vertexWeight_eq_card_sub_inter [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (P : Finset V) (u : V) :
    vertexWeight G P u = P.card - #(G.neighborFinset u ∩ P) := by
  unfold vertexWeight
  have hfilt : G.neighborFinset u ∩ P = P.filter (G.Adj u ·) := by
    ext p
    simp [SimpleGraph.mem_neighborFinset, and_comm]
  rw [hfilt]
  have hdisj : Disjoint (P.filter (G.Adj u ·)) (P.filter fun p ↦ ¬ G.Adj u p) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    exact (Finset.mem_filter.mp hp2).2 (Finset.mem_filter.mp hp1).2
  have hunion : P.filter (G.Adj u ·) ∪ P.filter (fun p ↦ ¬ G.Adj u p) = P := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    · intro hp
      by_cases h : G.Adj u p
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr ⟨hp, h⟩
  have hsum : #(P.filter (G.Adj u ·)) + #(P.filter fun p ↦ ¬ G.Adj u p) = P.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  omega

/-- `vertexWeight` with respect to the empty set is `0`. -/
@[simp]
theorem vertexWeight_empty (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    vertexWeight G ∅ u = 0 := by
  simp [vertexWeight]

/-- `vertexWeight G P u` is at most `P.card`. -/
theorem vertexWeight_le_card (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset V) (u : V) :
    vertexWeight G P u ≤ P.card :=
  Finset.card_filter_le P _

/-- `vertexWeight G P u = 0` iff `u` is adjacent to every vertex of `P`. -/
theorem vertexWeight_eq_zero_iff {G : SimpleGraph V} [DecidableRel G.Adj] {P : Finset V} {u : V} :
    vertexWeight G P u = 0 ↔ ∀ p ∈ P, G.Adj u p := by
  simp [vertexWeight, Finset.card_eq_zero, Finset.filter_eq_empty_iff]

/-- `vertexWeight G P u` is monotone in `P`. -/
theorem vertexWeight_mono {G : SimpleGraph V} [DecidableRel G.Adj] {P₁ P₂ : Finset V}
    (h : P₁ ⊆ P₂) (u : V) :
    vertexWeight G P₁ u ≤ vertexWeight G P₂ u :=
  Finset.card_le_card (Finset.filter_subset_filter _ h)

end VertexWeight

section MissingEdgesAndDefectiveCliques

variable {V : Type*} [DecidableEq V]

/-- The number of missing edges $|E(\overline{G[S]})|$ in the induced subgraph `G[S]`. -/
def missingEdges (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℕ :=
  #(G.induce (S : Set V))ᶜ.edgeFinset

/-- The number of edges in `G[S]` plus the number of missing edges in `G[S]` equals
$\binom{|S|}{2}$. -/
theorem card_edgeFinset_induce_add_missingEdges (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) :
    #(G.induce (S : Set V)).edgeFinset + missingEdges G S = S.card.choose 2 := by
  unfold missingEdges
  have hdisj : Disjoint (G.induce (S : Set V)).edgeFinset (G.induce (S : Set V))ᶜ.edgeFinset := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    rw [SimpleGraph.mem_edgeFinset] at he1 he2
    revert he1 he2
    induction e using Sym2.ind with
    | _ x y =>
      simp only [SimpleGraph.mem_edgeSet, SimpleGraph.compl_adj]
      intro h1 h2
      exact h2.2 h1
  have hunion : (G.induce (S : Set V)).edgeFinset ∪ (G.induce (S : Set V))ᶜ.edgeFinset =
      (⊤ : SimpleGraph (S : Set V)).edgeFinset := by
    ext e
    simp only [Finset.mem_union, SimpleGraph.mem_edgeFinset]
    induction e using Sym2.ind with
    | _ x y =>
      simp only [SimpleGraph.mem_edgeSet, SimpleGraph.compl_adj, SimpleGraph.top_adj]
      constructor
      · rintro (h | h)
        · exact h.ne
        · exact h.1
      · intro hne
        by_cases h : (G.induce (S : Set V)).Adj x y
        · exact Or.inl h
        · exact Or.inr ⟨hne, h⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
  simp

/-- Handshaking identity for missing edges: twice the number of missing edges in `G[S]` equals the
sum over `u ∈ S` of the number of distinct non-neighbors of `u` inside `S`. -/
theorem twice_missingEdges_eq_sum_nonNeighbors (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) :
    2 * missingEdges G S = ∑ u ∈ S, #(S.filter fun v ↦ v ≠ u ∧ ¬ G.Adj u v) := by
  unfold missingEdges
  rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
  rw [← Finset.sum_coe_sort S (fun u ↦ #(S.filter fun v ↦ v ≠ u ∧ ¬ G.Adj u v))]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [SimpleGraph.degree]
  refine Finset.card_bij (fun (v : (S : Set V)) _ ↦ v.1) ?_ ?_ ?_
  · intro v hv
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.compl_adj] at hv
    simp only [Finset.mem_filter, SimpleGraph.induce_adj] at hv ⊢
    exact ⟨v.2, fun h ↦ hv.1 (Subtype.ext h.symm), hv.2⟩
  · intro v₁ _ v₂ _ h
    exact Subtype.ext h
  · intro v hv
    simp only [Finset.mem_filter] at hv
    refine ⟨⟨v, hv.1⟩, ?_, rfl⟩
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.compl_adj]
    exact ⟨fun h ↦ hv.2.1 (congrArg Subtype.val h.symm), hv.2.2⟩

/-- `missingEdges` on the empty set is `0`. -/
@[simp]
theorem missingEdges_empty (G : SimpleGraph V) [DecidableRel G.Adj] :
    missingEdges G ∅ = 0 := by
  have h := twice_missingEdges_eq_sum_nonNeighbors G ∅
  simp only [Finset.sum_empty] at h
  omega

/-- `missingEdges` on a singleton is `0`. -/
@[simp]
theorem missingEdges_singleton (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    missingEdges G {u} = 0 := by
  have h := twice_missingEdges_eq_sum_nonNeighbors G {u}
  simp only [Finset.sum_singleton, Finset.filter_singleton, ne_eq, not_true_eq_false, false_and,
    ↓reduceIte, Finset.card_empty] at h
  omega

/-- `missingEdges` is monotone with respect to subset inclusion. -/
theorem missingEdges_mono {G : SimpleGraph V} [DecidableRel G.Adj] {T S : Finset V} (h : T ⊆ S) :
    missingEdges G T ≤ missingEdges G S := by
  unfold missingEdges
  let f : (T : Set V) ↪ (S : Set V) := ⟨fun x ↦ ⟨x.1, h x.2⟩, fun _ _ hxy ↦
    Subtype.ext (Subtype.mk.inj hxy)⟩
  refine Finset.card_le_card_of_injOn (Sym2.map f) ?_ ?_
  · intro e he
    rw [Finset.mem_coe, SimpleGraph.mem_edgeFinset] at he ⊢
    revert he
    induction e using Sym2.ind with
    | _ x y =>
      intro he
      change (G.induce (S : Set V))ᶜ.Adj (f x) (f y)
      simp only [SimpleGraph.mem_edgeSet, SimpleGraph.compl_adj, SimpleGraph.induce_adj] at he ⊢
      exact ⟨fun heq ↦ he.1 (f.injective heq), he.2⟩
  · intro e₁ _ e₂ _ heq
    exact Sym2.map.injective f.injective heq

/-- `missingEdges G S = 0` iff `S` is a clique in `G`. -/
theorem missingEdges_eq_zero_iff_isClique {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} :
    missingEdges G S = 0 ↔ G.IsClique (S : Set V) := by
  have h := twice_missingEdges_eq_sum_nonNeighbors G S
  constructor
  · intro h0 u hu v hv huv
    rw [h0, mul_zero] at h
    have hu0 : #(S.filter fun w ↦ w ≠ u ∧ ¬ G.Adj u w) = 0 :=
      (Finset.sum_eq_zero_iff.mp h.symm) u hu
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hu0
    by_contra hnadj
    exact hu0 hv ⟨huv.symm, hnadj⟩
  · intro hcl
    have hsum : ∑ u ∈ S, #(S.filter fun v ↦ v ≠ u ∧ ¬ G.Adj u v) = 0 := by
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v hv ⟨hne, hnadj⟩
      exact hnadj (hcl hu hv hne.symm)
    omega

/-- For an independent set `S`, the number of missing edges equals $\binom{|S|}{2}$. -/
theorem missingEdges_of_isIndepSet {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
    (hS : G.IsIndepSet (S : Set V)) :
    missingEdges G S = S.card.choose 2 := by
  have hadd := card_edgeFinset_induce_add_missingEdges G S
  have hedge : #(G.induce (S : Set V)).edgeFinset = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    revert he
    induction e using Sym2.ind with
    | _ x y =>
      simp only [SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj]
      intro hadj
      exact hS x.2 y.2 hadj.ne hadj
  omega

/-- Exact missing-edge decomposition for a disjoint union `P ∪ S`:
$|E(\overline{G[P \cup S]})| = |E(\overline{G[P]})| + \sum_{u \in S} w_P(u) +
|E(\overline{G[S]})|$. -/
theorem missingEdges_union_of_disjoint (G : SimpleGraph V) [DecidableRel G.Adj]
    {P S : Finset V} (hdisj : Disjoint P S) :
    missingEdges G (P ∪ S) =
      missingEdges G P + (∑ u ∈ S, vertexWeight G P u) + missingEdges G S := by
  have hdouble :
      2 * missingEdges G (P ∪ S) =
        2 * missingEdges G P + 2 * (∑ u ∈ S, vertexWeight G P u) + 2 * missingEdges G S := by
    rw [twice_missingEdges_eq_sum_nonNeighbors, twice_missingEdges_eq_sum_nonNeighbors,
      twice_missingEdges_eq_sum_nonNeighbors, Finset.sum_union hdisj]
    have hsplit : ∀ u : V,
        #((P ∪ S).filter fun v ↦ v ≠ u ∧ ¬ G.Adj u v) =
          #(P.filter fun v ↦ v ≠ u ∧ ¬ G.Adj u v) +
            #(S.filter fun v ↦ v ≠ u ∧ ¬ G.Adj u v) := by
      intro u
      rw [Finset.filter_union, Finset.card_union_of_disjoint]
      exact Finset.disjoint_filter_filter hdisj
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hPS :
        ∑ u ∈ P, #(S.filter fun v ↦ v ≠ u ∧ ¬ G.Adj u v) =
          ∑ u ∈ S, vertexWeight G P u := by
      have h1 : ∀ u ∈ P,
          #(S.filter fun v ↦ v ≠ u ∧ ¬ G.Adj u v) =
            ∑ v ∈ S, if ¬ G.Adj u v then 1 else 0 := by
        intro u hu
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        have hne : v ≠ u := fun h ↦ Finset.disjoint_left.mp hdisj hu (h ▸ hv)
        simp [hne]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [vertexWeight, Finset.card_filter]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      simp [G.adj_comm]
    have hSP :
        ∑ u ∈ S, #(P.filter fun v ↦ v ≠ u ∧ ¬ G.Adj u v) =
          ∑ u ∈ S, vertexWeight G P u := by
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      unfold vertexWeight
      congr 1
      ext p
      simp only [Finset.mem_filter]
      constructor
      · exact fun ⟨hp, _, hn⟩ ↦ ⟨hp, hn⟩
      · intro ⟨hp, hn⟩
        exact ⟨hp, fun h ↦ Finset.disjoint_left.mp hdisj hp (h ▸ hu), hn⟩
    rw [hPS, hSP]
    ring
  omega

/-- Inserting a vertex `v ∉ P` increases `missingEdges` by `vertexWeight G P v`. -/
theorem missingEdges_insert_of_notMem (G : SimpleGraph V) [DecidableRel G.Adj]
    {P : Finset V} {v : V} (hv : v ∉ P) :
    missingEdges G (insert v P) = missingEdges G P + vertexWeight G P v := by
  have hdisj : Disjoint P {v} := Finset.disjoint_singleton_right.mpr hv
  have hunion : insert v P = P ∪ {v} := by rw [Finset.union_comm, Finset.singleton_union]
  rw [hunion, missingEdges_union_of_disjoint G hdisj, Finset.sum_singleton,
    missingEdges_singleton, add_zero]

/-- The residual missing-edge budget $r(S) = k - |E(\overline{G[S]})| \in \mathbb{Z}$
(`main.tex:286`). -/
def residualGap (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (S : Finset V) : ℤ :=
  (k : ℤ) - (missingEdges G S : ℤ)

/-- Formula relating `residualGap` and `missingEdges`. -/
theorem residualGap_eq (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (S : Finset V) :
    residualGap G k S = (k : ℤ) - (missingEdges G S : ℤ) := by
  rfl

/-- The nonnegative truncation `(residualGap G k S).toNat` is at most `k`. -/
theorem residualGap_toNat_le (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (S : Finset V) :
    (residualGap G k S).toNat ≤ k := by
  rw [residualGap_eq]
  omega

/-- `residualGap` on the empty set equals `k`. -/
@[simp]
theorem residualGap_empty (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    residualGap G k ∅ = (k : ℤ) := by
  simp [residualGap]

/-- `residualGap` is antitone with respect to subset inclusion. -/
theorem residualGap_anti {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {T S : Finset V}
    (h : T ⊆ S) :
    residualGap G k S ≤ residualGap G k T := by
  unfold residualGap
  have hm := missingEdges_mono (G := G) h
  omega

/-- Updating `residualGap` upon inserting a fresh vertex `v ∉ P`. -/
theorem residualGap_insert_of_notMem (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    {P : Finset V} {v : V} (hv : v ∉ P) :
    residualGap G k (insert v P) = residualGap G k P - (vertexWeight G P v : ℤ) := by
  unfold residualGap
  rw [missingEdges_insert_of_notMem G hv]
  omega

/-- A vertex subset `S` is a $k$-defective clique in `G` iff `G[S]` misses at most `k` edges
(`main.tex:284`). -/
def IsKDefectiveClique (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (S : Finset V) : Prop :=
  missingEdges G S ≤ k

/-- Missing-edge characterization of `IsKDefectiveClique`. -/
theorem isKDefectiveClique_iff {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {S : Finset V} :
    IsKDefectiveClique G k S ↔ missingEdges G S ≤ k := by
  rfl

/-- Computable decidability of `IsKDefectiveClique`. -/
instance instDecidableIsKDefectiveClique (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (S : Finset V) : Decidable (IsKDefectiveClique G k S) :=
  inferInstanceAs (Decidable (missingEdges G S ≤ k))

/-- Equivalent edge-count characterization of `IsKDefectiveClique`:
$|E(G[S])| \ge \binom{|S|}{2} - k$ (expressed without $\mathbb{N}$-truncation as
$\binom{|S|}{2} \le |E(G[S])| + k$). -/
theorem isKDefectiveClique_iff_card_edges {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    {S : Finset V} :
    IsKDefectiveClique G k S ↔ S.card.choose 2 ≤ #(G.induce (S : Set V)).edgeFinset + k := by
  have h := card_edgeFinset_induce_add_missingEdges G S
  unfold IsKDefectiveClique
  omega

/-- Equivalent residual-gap characterization: `S` is a $k$-defective clique iff $r(S) \ge 0$
(`main.tex:286`). -/
theorem isKDefectiveClique_iff_residualGap_nonneg {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} {S : Finset V} :
    IsKDefectiveClique G k S ↔ 0 ≤ residualGap G k S := by
  unfold IsKDefectiveClique residualGap
  omega

/-- The empty set is a $k$-defective clique for every `k`. -/
@[simp]
theorem isKDefectiveClique_empty (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    IsKDefectiveClique G k ∅ := by
  simp [IsKDefectiveClique]

/-- A $0$-defective clique is precisely a clique (`main.tex:176`). -/
theorem isKDefectiveClique_zero_iff_isClique {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} :
    IsKDefectiveClique G 0 S ↔ G.IsClique (S : Set V) := by
  rw [IsKDefectiveClique, Nat.le_zero, missingEdges_eq_zero_iff_isClique]

/-- Hereditary property (`main.tex:285`): every subset of a $k$-defective clique is a
$k$-defective clique. -/
theorem IsKDefectiveClique.subset {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    {S T : Finset V} (hS : IsKDefectiveClique G k S) (hTS : T ⊆ S) :
    IsKDefectiveClique G k T :=
  le_trans (missingEdges_mono hTS) hS

/-- Monotonicity of `IsKDefectiveClique` in `k`. -/
theorem IsKDefectiveClique.mono_k {G : SimpleGraph V} [DecidableRel G.Adj] {k₁ k₂ : ℕ}
    {S : Finset V} (hS : IsKDefectiveClique G k₁ S) (hk : k₁ ≤ k₂) :
    IsKDefectiveClique G k₂ S :=
  le_trans hS hk

/-- Lemma 1 (Two-hop Property, `lemma_twohop_prop`, `main.tex:289-293`):
if `S` is a $k$-defective clique in `G` with $|S| \ge k + 2$, then `G[S]` is connected and the
shortest-path distance between any two vertices in `G[S]` is at most `2`. -/
theorem twoHop_property {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {S : Finset V}
    (hS : IsKDefectiveClique G k S) (hcard : k + 2 ≤ S.card) :
    (G.induce (S : Set V)).Connected ∧
      ∀ u v : (S : Set V), (G.induce (S : Set V)).edist u v ≤ 2 := by
  have htwo : ∀ u v : (S : Set V), (G.induce (S : Set V)).edist u v ≤ 2 := by
    intro u v
    by_cases huv : u = v
    · subst huv
      simp
    by_cases hadj : G.Adj u.1 v.1
    · let hwalk : (G.induce (S : Set V)).Walk u v :=
        SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil
      calc
        (G.induce (S : Set V)).edist u v ≤ (hwalk.length : ℕ∞) := SimpleGraph.edist_le hwalk
        _ = 1 := rfl
        _ ≤ 2 := by norm_num
    · have hcommon : ∃ w ∈ S, w ≠ u.1 ∧ w ≠ v.1 ∧ G.Adj u.1 w ∧ G.Adj v.1 w := by
        by_contra hno
        push Not at hno
        let rest := (S.erase u.1).erase v.1
        have hrest_card : rest.card = S.card - 2 := by
          have hv_mem : v.1 ∈ S.erase u.1 :=
            Finset.mem_erase.mpr ⟨fun h ↦ huv (Subtype.ext h.symm), v.2⟩
          rw [Finset.card_erase_of_mem hv_mem, Finset.card_erase_of_mem u.2]
          omega
        let edgeOf : V → Sym2 (S : Set V) := fun w ↦
          if hw : w ∈ S then
            if G.Adj u.1 w then s(v, ⟨w, hw⟩) else s(u, ⟨w, hw⟩)
          else s(u, v)
        let badEdges : Finset (Sym2 (S : Set V)) := insert s(u, v) (rest.image edgeOf)
        have hsub : badEdges ⊆ (G.induce (S : Set V))ᶜ.edgeFinset := by
          intro e he
          rw [SimpleGraph.mem_edgeFinset]
          simp only [badEdges, Finset.mem_insert, Finset.mem_image] at he
          rcases he with rfl | ⟨w, hw, rfl⟩
          · exact ⟨huv, hadj⟩
          · have hw' : w ∈ S ∧ w ≠ u.1 ∧ w ≠ v.1 := by
              have h1 := Finset.mem_erase.mp hw
              have h2 := Finset.mem_erase.mp h1.2
              exact ⟨h2.2, h2.1, h1.1⟩
            simp only [edgeOf, hw'.1, ↓reduceDIte]
            by_cases huw : G.Adj u.1 w
            · simp only [huw, ↓reduceIte]
              have hvw : ¬ G.Adj v.1 w := hno w hw'.1 hw'.2.1 hw'.2.2 huw
              exact ⟨fun h ↦ hw'.2.2 (congrArg Subtype.val h).symm, hvw⟩
            · simp only [huw, ↓reduceIte]
              exact ⟨fun h ↦ hw'.2.1 (congrArg Subtype.val h).symm, huw⟩
        have hnotmem : s(u, v) ∉ rest.image edgeOf := by
          intro hm
          rcases Finset.mem_image.mp hm with ⟨w, hw, heq⟩
          have hw' : w ∈ S ∧ w ≠ u.1 ∧ w ≠ v.1 := by
            have h1 := Finset.mem_erase.mp hw
            have h2 := Finset.mem_erase.mp h1.2
            exact ⟨h2.2, h2.1, h1.1⟩
          simp only [edgeOf, hw'.1, ↓reduceDIte] at heq
          split_ifs at heq with huw
          · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact huv h1.symm
            · exact hw'.2.1 (congrArg Subtype.val h2)
          · rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact hw'.2.2 (congrArg Subtype.val h2)
            · exact huv h1
        have hinj : Set.InjOn edgeOf (rest : Set V) := by
          intro w₁ hw₁ w₂ hw₂ heq
          have h1' : w₁ ∈ S ∧ w₁ ≠ u.1 ∧ w₁ ≠ v.1 := by
            have ha := Finset.mem_erase.mp hw₁
            have hb := Finset.mem_erase.mp ha.2
            exact ⟨hb.2, hb.1, ha.1⟩
          have h2' : w₂ ∈ S ∧ w₂ ≠ u.1 ∧ w₂ ≠ v.1 := by
            have ha := Finset.mem_erase.mp hw₂
            have hb := Finset.mem_erase.mp ha.2
            exact ⟨hb.2, hb.1, ha.1⟩
          simp only [edgeOf, h1'.1, h2'.1, ↓reduceDIte] at heq
          split_ifs at heq with hu1 hu2 hu2
          · rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩
            · exact congrArg Subtype.val h
            · exact absurd (congrArg Subtype.val h) h2'.2.2.symm
          · rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩
            · exact absurd h.symm huv
            · exact absurd (congrArg Subtype.val h) h2'.2.2.symm
          · rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩
            · exact absurd h huv
            · exact absurd (congrArg Subtype.val h) h2'.2.1.symm
          · rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩
            · exact congrArg Subtype.val h
            · exact absurd (congrArg Subtype.val h) h2'.2.1.symm
        have hbad_card : badEdges.card = rest.card + 1 := by
          rw [Finset.card_insert_of_notMem hnotmem, Finset.card_image_of_injOn hinj]
        have hle : badEdges.card ≤ missingEdges G S := Finset.card_le_card hsub
        unfold IsKDefectiveClique at hS
        omega
      rcases hcommon with ⟨w, hwS, _, _, huw, hvw⟩
      let w' : (S : Set V) := ⟨w, hwS⟩
      let hwalk : (G.induce (S : Set V)).Walk u v :=
        SimpleGraph.Walk.cons (v := w') huw (SimpleGraph.Walk.cons hvw.symm SimpleGraph.Walk.nil)
      calc
        (G.induce (S : Set V)).edist u v ≤ (hwalk.length : ℕ∞) := SimpleGraph.edist_le hwalk
        _ = 2 := rfl
  refine ⟨?_, htwo⟩
  have hne : Nonempty (S : Set V) := by
    have hpos : 0 < S.card := by omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
    exact ⟨⟨x, hx⟩⟩
  refine ⟨fun u v ↦ SimpleGraph.reachable_of_edist_ne_top ?_⟩
  have hle := htwo u v
  intro htop
  rw [htop] at hle
  exact absurd hle (by simp)

/-- Sharpness of Lemma 1 (`main.tex:295`): for every $k \ge 1$, the disjoint union of an isolated
vertex and a $k$-clique is a disconnected $k$-defective clique of size $k + 1$. -/
theorem twoHop_sharpness (k : ℕ) (hk : 1 ≤ k) :
    ∃ (G : SimpleGraph (Fin (k + 1))) (_ : DecidableRel G.Adj),
      IsKDefectiveClique G k Finset.univ ∧
        (Finset.univ : Finset (Fin (k + 1))).card = k + 1 ∧
        ¬ G.Connected := by
  let G : SimpleGraph (Fin (k + 1)) :=
    { Adj := fun i j ↦ i ≠ j ∧ i.val ≠ 0 ∧ j.val ≠ 0
      symm := ⟨fun _ _ ⟨hne, hi, hj⟩ ↦ ⟨hne.symm, hj, hi⟩⟩
      loopless := ⟨fun _ ⟨hne, _, _⟩ ↦ hne rfl⟩ }
  let instDec : DecidableRel G.Adj := fun i j ↦
    inferInstanceAs (Decidable (i ≠ j ∧ i.val ≠ 0 ∧ j.val ≠ 0))
  refine ⟨G, instDec, ?_, by simp, ?_⟩
  · unfold IsKDefectiveClique
    have h2 := twice_missingEdges_eq_sum_nonNeighbors G Finset.univ
    have hzero :
        #(Finset.univ.filter fun v : Fin (k + 1) ↦ v ≠ 0 ∧ ¬ G.Adj 0 v) = k := by
      have heq : (Finset.univ.filter fun v : Fin (k + 1) ↦ v ≠ 0 ∧ ¬ G.Adj 0 v) =
          Finset.univ.erase 0 := by
        ext v
        simp [G]
      rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    have hpos : ∀ u : Fin (k + 1), u ≠ 0 →
        #(Finset.univ.filter fun v : Fin (k + 1) ↦ v ≠ u ∧ ¬ G.Adj u v) = 1 := by
      intro u hu
      have heq : (Finset.univ.filter fun v : Fin (k + 1) ↦ v ≠ u ∧ ¬ G.Adj u v) = {0} := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, G]
        constructor
        · rintro ⟨hne, hnadj⟩
          by_contra hv0
          exact hnadj ⟨hne.symm, Fin.val_ne_of_ne hu, Fin.val_ne_of_ne hv0⟩
        · rintro rfl
          exact ⟨hu.symm, fun ⟨_, _, h0⟩ ↦ h0 rfl⟩
      rw [heq, Finset.card_singleton]
    have hsum :
        ∑ u : Fin (k + 1), #(Finset.univ.filter fun v : Fin (k + 1) ↦ v ≠ u ∧ ¬ G.Adj u v) =
          2 * k := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (k + 1)))]
      rw [hzero, Finset.sum_congr rfl fun u hu ↦ hpos u (Finset.mem_erase.mp hu).1]
      simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one]
      omega
    omega
  · intro hconn
    let v1 : Fin (k + 1) := ⟨1, by omega⟩
    have hne01 : (0 : Fin (k + 1)) ≠ v1 := by
      intro h
      have hv := congrArg Fin.val h
      simp [v1] at hv
    obtain ⟨w⟩ := hconn 0 v1
    have hzero_walk : ∀ {a b : Fin (k + 1)}, G.Walk a b → a = 0 → b = 0 := by
      intro a b p ha
      cases p with
      | nil => exact ha
      | cons hadj _ => exact absurd (congrArg Fin.val ha) hadj.2.1
    exact hne01 (hzero_walk w rfl).symm

/-- The canonical inclusion-maximal $k$-defective set $D(Q)$ inside `Q` (`main.tex:317-320`):
the set of vertices in `Q` that have at least one non-neighbor in `Q`. -/
def maximalKDefectiveSet (G : SimpleGraph V) [DecidableRel G.Adj] (Q : Finset V) : Finset V :=
  Q.filter fun u ↦ ∃ v ∈ Q, v ≠ u ∧ ¬ G.Adj u v

/-- The clique part $C(Q) = Q \setminus D(Q)$ of `Q` (`main.tex:318`). -/
def cliquePart (G : SimpleGraph V) [DecidableRel G.Adj] (Q : Finset V) : Finset V :=
  Q \ maximalKDefectiveSet G Q

/-- Membership characterization of `maximalKDefectiveSet`. -/
theorem mem_maximalKDefectiveSet {G : SimpleGraph V} [DecidableRel G.Adj] {Q : Finset V} {u : V} :
    u ∈ maximalKDefectiveSet G Q ↔ u ∈ Q ∧ ∃ v ∈ Q, v ≠ u ∧ ¬ G.Adj u v := by
  simp [maximalKDefectiveSet]

/-- `maximalKDefectiveSet G Q` is a subset of `Q`. -/
theorem maximalKDefectiveSet_subset (G : SimpleGraph V) [DecidableRel G.Adj] (Q : Finset V) :
    maximalKDefectiveSet G Q ⊆ Q :=
  Finset.filter_subset _ Q

/-- `maximalKDefectiveSet` of the empty set is empty. -/
@[simp]
theorem maximalKDefectiveSet_empty (G : SimpleGraph V) [DecidableRel G.Adj] :
    maximalKDefectiveSet G ∅ = ∅ := by
  simp [maximalKDefectiveSet]

/-- `maximalKDefectiveSet G Q` is empty iff `Q` is a clique (`main.tex:321`). -/
theorem maximalKDefectiveSet_eq_empty_iff_isClique {G : SimpleGraph V} [DecidableRel G.Adj]
    {Q : Finset V} :
    maximalKDefectiveSet G Q = ∅ ↔ G.IsClique (Q : Set V) := by
  rw [Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro h u hu v hv huv
    by_contra hnadj
    exact h u (mem_maximalKDefectiveSet.mpr ⟨hu, v, hv, huv.symm, hnadj⟩)
  · intro hcl u hu
    rcases mem_maximalKDefectiveSet.mp hu with ⟨huQ, v, hvQ, hne, hnadj⟩
    exact hnadj (hcl huQ hvQ hne.symm)

/-- Definition 3 (General $k$-Defective Clique Problem, `def:kdsEnum`, `main.tex:347-349`):
`Q` is a feasible solution to the instance $I = (G, P, R)$ iff `Q` is a $k$-defective clique
with $P \subseteq D(Q) \subseteq P \cup R$. -/
def IsFeasibleSolution (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (P R Q : Finset V) : Prop :=
  IsKDefectiveClique G k Q ∧
    P ⊆ maximalKDefectiveSet G Q ∧
    maximalKDefectiveSet G Q ⊆ P ∪ R

/-- Component characterization of `IsFeasibleSolution`. -/
theorem isFeasibleSolution_iff {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    {P R Q : Finset V} :
    IsFeasibleSolution G k P R Q ↔
      IsKDefectiveClique G k Q ∧
        P ⊆ maximalKDefectiveSet G Q ∧
        maximalKDefectiveSet G Q ⊆ P ∪ R := by
  rfl

/-- Computable decidability of `IsFeasibleSolution`. -/
instance instDecidableIsFeasibleSolution (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (P R Q : Finset V) : Decidable (IsFeasibleSolution G k P R Q) :=
  inferInstanceAs (Decidable (IsKDefectiveClique G k Q ∧
    P ⊆ maximalKDefectiveSet G Q ∧ maximalKDefectiveSet G Q ⊆ P ∪ R))

/-- Any feasible solution `Q` to `(G, P, R)` satisfies `P ⊆ Q`. -/
theorem IsFeasibleSolution.subset_left {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    {P R Q : Finset V} (h : IsFeasibleSolution G k P R Q) :
    P ⊆ Q :=
  Finset.Subset.trans h.2.1 (maximalKDefectiveSet_subset G Q)

/-- Definition 1 (`main.tex:298-300`): `Q` is a non-trivial maximum $k$-defective clique of `G`
if `Q` is a $k$-defective clique of size at least `k + 2` that maximizes cardinality among all
$k$-defective cliques of `G`. -/
def IsNontrivialMaxKDefectiveClique (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (Q : Finset V) : Prop :=
  IsKDefectiveClique G k Q ∧ k + 2 ≤ Q.card ∧
    ∀ S : Finset V, IsKDefectiveClique G k S → S.card ≤ Q.card

/-- Component characterization of `IsNontrivialMaxKDefectiveClique`. -/
theorem isNontrivialMaxKDefectiveClique_iff {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    {Q : Finset V} :
    IsNontrivialMaxKDefectiveClique G k Q ↔
      IsKDefectiveClique G k Q ∧ k + 2 ≤ Q.card ∧
        ∀ S : Finset V, IsKDefectiveClique G k S → S.card ≤ Q.card := by
  rfl

/-- Whether `G` admits at least one non-trivial $k$-defective clique (size $\ge k + 2$). -/
def HasNontrivialKDefectiveClique (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : Prop :=
  ∃ Q : Finset V, IsKDefectiveClique G k Q ∧ k + 2 ≤ Q.card

/-- Existential characterization of `HasNontrivialKDefectiveClique`. -/
theorem hasNontrivialKDefectiveClique_iff {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} :
    HasNontrivialKDefectiveClique G k ↔
      ∃ Q : Finset V, IsKDefectiveClique G k Q ∧ k + 2 ≤ Q.card := by
  rfl

end MissingEdgesAndDefectiveCliques

section DefectiveSetsAndInstances

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Common neighbors $CN(S) = \bigcap_{u \in S} N(u)$ (`main.tex:275`, `392`).
When $S = \emptyset$, `commonNeighbors G ∅ = Finset.univ`. -/
def commonNeighbors (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Finset V :=
  Finset.univ.filter fun v ↦ ∀ u ∈ S, G.Adj u v

/-- Membership characterization of `commonNeighbors`. -/
@[simp]
theorem mem_commonNeighbors {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {v : V} :
    v ∈ commonNeighbors G S ↔ ∀ u ∈ S, G.Adj u v := by
  simp [commonNeighbors]

/-- `commonNeighbors` of the empty set is `Finset.univ`. -/
@[simp]
theorem commonNeighbors_empty (G : SimpleGraph V) [DecidableRel G.Adj] :
    commonNeighbors G ∅ = Finset.univ := by
  ext v
  simp

/-- `commonNeighbors` of a singleton `{u}` is `G.neighborFinset u`. -/
@[simp]
theorem commonNeighbors_singleton (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    commonNeighbors G {u} = G.neighborFinset u := by
  ext v
  simp [SimpleGraph.mem_neighborFinset]

/-- `commonNeighbors` is antitone with respect to subset inclusion. -/
theorem commonNeighbors_anti {G : SimpleGraph V} [DecidableRel G.Adj] {S T : Finset V}
    (h : S ⊆ T) :
    commonNeighbors G T ⊆ commonNeighbors G S := by
  intro v hv
  rw [mem_commonNeighbors] at hv ⊢
  exact fun u hu ↦ hv u (h hu)

/-- `commonNeighbors G S` is disjoint from `S` (since graphs are loopless). -/
theorem disjoint_commonNeighbors (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    Disjoint S (commonNeighbors G S) := by
  rw [Finset.disjoint_left]
  intro u hu hcn
  exact G.loopless.irrefl u ((mem_commonNeighbors.mp hcn) u hu)

/-- Definition 2 ($k$-Defective Set, `main.tex:310-313`):
`D` is a $k$-defective set of `G` if `D` is a $k$-defective clique and every `u ∈ D` satisfies
$|N(u) \cap D| < |D| - 1$. -/
def IsKDefectiveSet (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (D : Finset V) : Prop :=
  IsKDefectiveClique G k D ∧ ∀ u ∈ D, #(G.neighborFinset u ∩ D) < D.card - 1

/-- Computable decidability of `IsKDefectiveSet`. -/
instance instDecidableIsKDefectiveSet (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (D : Finset V) : Decidable (IsKDefectiveSet G k D) :=
  inferInstanceAs
    (Decidable (IsKDefectiveClique G k D ∧ ∀ u ∈ D, #(G.neighborFinset u ∩ D) < D.card - 1))

/-- Non-adjacency characterization of `IsKDefectiveSet` (`main.tex:314`):
`D` is a $k$-defective set iff it is a $k$-defective clique in which every vertex `u ∈ D` is
non-adjacent to at least one other vertex `v ∈ D`. -/
theorem isKDefectiveSet_iff {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {D : Finset V} :
    IsKDefectiveSet G k D ↔
      IsKDefectiveClique G k D ∧ ∀ u ∈ D, ∃ v ∈ D, v ≠ u ∧ ¬ G.Adj u v := by
  unfold IsKDefectiveSet
  refine and_congr_right fun _ ↦ forall₂_congr fun u hu ↦ ?_
  have hsub : G.neighborFinset u ∩ D ⊆ D.erase u := by
    intro v hv
    rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hv
    exact Finset.mem_erase.mpr ⟨hv.1.ne.symm, hv.2⟩
  have herase : (D.erase u).card = D.card - 1 := Finset.card_erase_of_mem hu
  rw [← herase]
  constructor
  · intro hlt
    have hss : G.neighborFinset u ∩ D ⊂ D.erase u := Finset.ssubset_iff_subset_ne.mpr
      ⟨hsub, fun heq ↦ (lt_irrefl _) (heq ▸ hlt)⟩
    obtain ⟨v, hvE, hvN⟩ := Finset.exists_of_ssubset hss
    rcases Finset.mem_erase.mp hvE with ⟨hne, hvD⟩
    refine ⟨v, hvD, hne, fun hadj ↦ hvN ?_⟩
    exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G u v).mpr hadj, hvD⟩
  · rintro ⟨v, hvD, hne, hnadj⟩
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ ?_⟩)
    have hv : v ∈ G.neighborFinset u ∩ D := heq ▸ Finset.mem_erase.mpr ⟨hne, hvD⟩
    exact hnadj ((SimpleGraph.mem_neighborFinset G u v).mp (Finset.mem_inter.mp hv).1)

/-- The empty set is a $k$-defective set. -/
@[simp]
theorem isKDefectiveSet_empty (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    IsKDefectiveSet G k ∅ := by
  rw [isKDefectiveSet_iff]
  simp

/-- Size bound for $k$-defective sets (`main.tex:314`): every $k$-defective set has at most `2 * k`
vertices. -/
theorem IsKDefectiveSet.card_le_two_mul {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    {D : Finset V} (hD : IsKDefectiveSet G k D) :
    D.card ≤ 2 * k := by
  rw [isKDefectiveSet_iff] at hD
  have h2 := twice_missingEdges_eq_sum_nonNeighbors G D
  have hge : D.card ≤ ∑ u ∈ D, #(D.filter fun v ↦ v ≠ u ∧ ¬ G.Adj u v) := by
    calc
      D.card = ∑ _u ∈ D, 1 := by simp
      _ ≤ ∑ u ∈ D, #(D.filter fun v ↦ v ≠ u ∧ ¬ G.Adj u v) := by
        refine Finset.sum_le_sum fun u hu ↦ ?_
        obtain ⟨v, hvD, hne, hnadj⟩ := hD.2 u hu
        exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hvD, hne, hnadj⟩⟩
  have hmk : missingEdges G D ≤ k := hD.1
  omega

/-- For any $k$-defective clique `Q`, `maximalKDefectiveSet G Q` is a $k$-defective set. -/
theorem isKDefectiveSet_maximalKDefectiveSet {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    {Q : Finset V} (hQ : IsKDefectiveClique G k Q) :
    IsKDefectiveSet G k (maximalKDefectiveSet G Q) := by
  rw [isKDefectiveSet_iff]
  refine ⟨hQ.subset (maximalKDefectiveSet_subset G Q), fun u hu ↦ ?_⟩
  rcases mem_maximalKDefectiveSet.mp hu with ⟨huQ, v, hvQ, hne, hnadj⟩
  refine ⟨v, mem_maximalKDefectiveSet.mpr ⟨hvQ, u, huQ, hne.symm, fun h ↦ hnadj h.symm⟩,
    hne, hnadj⟩

/-- Every $k$-defective set `D ⊆ Q` is contained in `maximalKDefectiveSet G Q`. -/
theorem subset_maximalKDefectiveSet_of_isKDefectiveSet {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} {Q D : Finset V} (hD : IsKDefectiveSet G k D) (hDQ : D ⊆ Q) :
    D ⊆ maximalKDefectiveSet G Q := by
  rw [isKDefectiveSet_iff] at hD
  intro u huD
  obtain ⟨v, hvD, hne, hnadj⟩ := hD.2 u huD
  exact mem_maximalKDefectiveSet.mpr ⟨hDQ huD, v, hDQ hvD, hne, hnadj⟩

/-- Uniqueness of the inclusion-maximal $k$-defective set inside a $k$-defective clique `Q`
(`main.tex:317`): `D` is inclusion-maximal among $k$-defective sets in `Q` iff
`D = maximalKDefectiveSet G Q`. -/
theorem maximalKDefectiveSet_unique_maximal {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    {Q D : Finset V} (hQ : IsKDefectiveClique G k Q) :
    (D ⊆ Q ∧ IsKDefectiveSet G k D ∧
      ∀ D' : Finset V, D' ⊆ Q → IsKDefectiveSet G k D' → D ⊆ D' → D' = D) ↔
      D = maximalKDefectiveSet G Q := by
  constructor
  · rintro ⟨hDQ, hD, hmax⟩
    have hsub := subset_maximalKDefectiveSet_of_isKDefectiveSet hD hDQ
    exact (hmax _ (maximalKDefectiveSet_subset G Q) (isKDefectiveSet_maximalKDefectiveSet hQ)
      hsub).symm
  · rintro rfl
    refine ⟨maximalKDefectiveSet_subset G Q, isKDefectiveSet_maximalKDefectiveSet hQ,
      fun D' hD'Q hD' hsub ↦ Finset.Subset.antisymm
        (subset_maximalKDefectiveSet_of_isKDefectiveSet hD' hD'Q) hsub⟩

/-- Partition property of a $k$-defective clique (`main.tex:318-320`):
`Q` is the disjoint union of `D(Q)` and `C(Q)`, where `C(Q)` is a clique and
`C(Q) ⊆ CN(D(Q))`. -/
theorem partition_kDefectiveClique (G : SimpleGraph V) [DecidableRel G.Adj] (Q : Finset V) :
    Disjoint (maximalKDefectiveSet G Q) (cliquePart G Q) ∧
      maximalKDefectiveSet G Q ∪ cliquePart G Q = Q ∧
      G.IsClique (cliquePart G Q : Set V) ∧
      cliquePart G Q ⊆ commonNeighbors G (maximalKDefectiveSet G Q) := by
  refine ⟨Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (maximalKDefectiveSet_subset G Q),
    ?_, ?_⟩
  · intro u hu v hv huv
    rcases Finset.mem_sdiff.mp hu with ⟨huQ, huNotD⟩
    rcases Finset.mem_sdiff.mp hv with ⟨hvQ, _⟩
    by_contra hnadj
    exact huNotD (mem_maximalKDefectiveSet.mpr ⟨huQ, v, hvQ, huv.symm, hnadj⟩)
  · intro v hv
    rcases Finset.mem_sdiff.mp hv with ⟨hvQ, hvNotD⟩
    rw [mem_commonNeighbors]
    intro u huD
    have huQ := maximalKDefectiveSet_subset G Q huD
    have hne : u ≠ v := fun h ↦ hvNotD (h ▸ huD)
    by_contra hnadj
    exact hvNotD (mem_maximalKDefectiveSet.mpr ⟨hvQ, u, huQ, hne, fun h ↦ hnadj h.symm⟩)

/-- Converse of the partition property (`main.tex:343`, `356-358`):
if `D` is a $k$-defective set and `C ⊆ CN(D)` is a clique, then `D ∪ C` is a $k$-defective
clique with `D(D ∪ C) = D` and `C(D ∪ C) = C`. -/
theorem union_kDefectiveSet_clique {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    {D C : Finset V} (hD : IsKDefectiveSet G k D) (hC : G.IsClique (C : Set V))
    (hCN : C ⊆ commonNeighbors G D) :
    Disjoint D C ∧ IsKDefectiveClique G k (D ∪ C) ∧
      maximalKDefectiveSet G (D ∪ C) = D ∧ cliquePart G (D ∪ C) = C := by
  have hdisj : Disjoint D C :=
    Finset.disjoint_of_subset_right hCN (disjoint_commonNeighbors G D)
  have hw0 : ∀ u ∈ C, vertexWeight G D u = 0 := by
    intro u hu
    rw [vertexWeight_eq_zero_iff]
    intro p hp
    exact ((mem_commonNeighbors.mp (hCN hu)) p hp).symm
  have hme : missingEdges G (D ∪ C) = missingEdges G D := by
    rw [missingEdges_union_of_disjoint G hdisj, Finset.sum_eq_zero hw0,
      missingEdges_eq_zero_iff_isClique.mpr hC]
    omega
  have hQ : IsKDefectiveClique G k (D ∪ C) := by
    unfold IsKDefectiveClique
    rw [hme]
    exact hD.1
  have hDQ : maximalKDefectiveSet G (D ∪ C) = D := by
    refine Finset.Subset.antisymm ?_
      (subset_maximalKDefectiveSet_of_isKDefectiveSet hD Finset.subset_union_left)
    intro u hu
    rcases mem_maximalKDefectiveSet.mp hu with ⟨huU, v, hvU, hne, hnadj⟩
    rcases Finset.mem_union.mp huU with huD | huC
    · exact huD
    · exfalso
      rcases Finset.mem_union.mp hvU with hvD | hvC
      · exact hnadj ((mem_commonNeighbors.mp (hCN huC)) v hvD).symm
      · exact hnadj (hC huC hvC hne.symm)
  have hCQ : cliquePart G (D ∪ C) = C := by
    rw [cliquePart, hDQ, Finset.union_sdiff_cancel_left hdisj]
  exact ⟨hdisj, hQ, hDQ, hCQ⟩

/-- Sharpness remark on `main.tex:317`: single-vertex maximality
($\forall v \in Q \setminus D,\ D \cup \{v\}$ is not a $k$-defective set) is strictly weaker
than inclusion-maximality when $k \ge 2$: in $K_4$ minus two disjoint edges, $D = \{0, 1\}$
cannot be extended by any single vertex to a $2$-defective set, yet $Q \setminus D = \{2, 3\}$
is not a clique. -/
theorem singleVertexMaximal_not_unique_witness :
    ∃ (G : SimpleGraph (Fin 4)) (_ : DecidableRel G.Adj) (Q D : Finset (Fin 4)),
      IsKDefectiveClique G 2 Q ∧ D ⊆ Q ∧ IsKDefectiveSet G 2 D ∧
        (∀ v ∈ Q \ D, ¬ IsKDefectiveSet G 2 (insert v D)) ∧
        D ≠ maximalKDefectiveSet G Q ∧ ¬ G.IsClique ((Q \ D : Finset (Fin 4)) : Set (Fin 4)) := by
  let G : SimpleGraph (Fin 4) :=
    { Adj := fun i j ↦ i ≠ j ∧ ¬ ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨
        (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2))
      symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by tauto⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
  let instDec : DecidableRel G.Adj := fun i j ↦
    inferInstanceAs (Decidable (i ≠ j ∧ ¬ ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨
      (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2))))
  refine ⟨G, instDec, Finset.univ, {0, 1}, ?_, Finset.subset_univ _, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · intro v hv
    have hv' : v = 2 ∨ v = 3 := by
      revert v hv
      decide
    rcases hv' with rfl | rfl <;> decide
  · decide
  · intro hcl
    have h23 : G.Adj 2 3 := hcl (by decide) (by decide) (by decide)
    exact h23.2 (by decide)

/-- The optimal size $\omega_k(I)$ of the general $k$-defective clique problem for instance
$I = (G, P, R)$ (`main.tex:351`), equal to `0` if no feasible solution exists. -/
def omegaK (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (P R : Finset V) : ℕ :=
  (Finset.univ.filter fun Q : Finset V ↦ IsFeasibleSolution G k P R Q).sup Finset.card

/-- Every feasible solution `Q` of `(G, P, R)` has size at most `omegaK G k P R`. -/
theorem IsFeasibleSolution.card_le_omegaK {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    {P R Q : Finset V} (h : IsFeasibleSolution G k P R Q) :
    Q.card ≤ omegaK G k P R := by
  unfold omegaK
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ Q, h⟩)

/-- Whenever `0 < omegaK G k P R`, there exists a feasible solution `Q` attaining `omegaK G k P R`.
-/
theorem exists_feasible_card_eq_omegaK {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    {P R : Finset V} (hpos : 0 < omegaK G k P R) :
    ∃ Q : Finset V, IsFeasibleSolution G k P R Q ∧ Q.card = omegaK G k P R := by
  let S := Finset.univ.filter fun Q : Finset V ↦ IsFeasibleSolution G k P R Q
  have hne : S.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have h0 : omegaK G k P R = 0 := by
      unfold omegaK
      change S.sup Finset.card = 0
      rw [hempty, Finset.sup_empty]
      rfl
    omega
  obtain ⟨Q, hQS, hQmax⟩ := Finset.exists_mem_eq_sup S hne Finset.card
  exact ⟨Q, (Finset.mem_filter.mp hQS).2, hQmax.symm⟩

/-- Upper bound criterion for `omegaK`: if every feasible solution has size at most `B`, then
`omegaK G k P R ≤ B`. -/
theorem omegaK_le_of_forall {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    {P R : Finset V} {B : ℕ}
    (h : ∀ Q : Finset V, IsFeasibleSolution G k P R Q → Q.card ≤ B) :
    omegaK G k P R ≤ B := by
  unfold omegaK
  refine Finset.sup_le fun Q hQ ↦ h Q (Finset.mem_filter.mp hQ).2

/-- For the full instance `(G, ∅, Finset.univ)`, feasibility is simply `IsKDefectiveClique G k Q`.
-/
theorem isFeasibleSolution_empty_univ_iff {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    {Q : Finset V} :
    IsFeasibleSolution G k ∅ Finset.univ Q ↔ IsKDefectiveClique G k Q := by
  simp [IsFeasibleSolution]

/-- Every $k$-defective clique in `G` has cardinality at most `omegaK G k ∅ Finset.univ`. -/
theorem IsKDefectiveClique.card_le_omegaK_univ {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    {Q : Finset V} (hQ : IsKDefectiveClique G k Q) :
    Q.card ≤ omegaK G k ∅ Finset.univ :=
  (isFeasibleSolution_empty_univ_iff.mpr hQ).card_le_omegaK

/-- Any feasible solution `Q` of `(G, P, R)` satisfies `|Q| ≤ |D(Q)| + ω(G[CN(D(Q))])`
and achieves equality when choosing a maximum clique in `CN(D(Q))`. -/
theorem omegaK_eq_sup_kDefectiveSet (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (P R : Finset V) :
    omegaK G k P R =
      (Finset.univ.filter fun D : Finset V ↦
        IsKDefectiveSet G k D ∧ P ⊆ D ∧ D ⊆ P ∪ R).sup
        (fun D ↦ D.card + (G.induce (commonNeighbors G D : Set V)).cliqueNum) := by
  apply le_antisymm
  · refine omegaK_le_of_forall fun Q hQ ↦ ?_
    let D := maximalKDefectiveSet G Q
    let C := cliquePart G Q
    have hD_set : IsKDefectiveSet G k D := isKDefectiveSet_maximalKDefectiveSet hQ.1
    have hpart := partition_kDefectiveClique G Q
    have hQ_card : Q.card = D.card + C.card := by
      rw [← Finset.card_union_of_disjoint hpart.1, hpart.2.1]
    have hC_le : C.card ≤ (G.induce (commonNeighbors G D : Set V)).cliqueNum := by
      let f : {x // x ∈ C} ↪ (commonNeighbors G D : Set V) :=
        ⟨fun x ↦ ⟨x.1, hpart.2.2.2 x.2⟩, fun x y hxy ↦
          Subtype.ext (by simpa using congrArg Subtype.val hxy)⟩
      let C' : Finset (commonNeighbors G D : Set V) := C.attach.map f
      have hC'_cl : (G.induce (commonNeighbors G D : Set V)).IsClique (C' : Set _) := by
        intro a ha b hb hab
        simp only [C', f, Finset.coe_map, Set.mem_image, Finset.mem_coe, Finset.mem_attach,
          true_and, Subtype.exists] at ha hb
        rcases ha with ⟨x, hxC, rfl⟩
        rcases hb with ⟨y, hyC, rfl⟩
        exact hpart.2.2.1 hxC hyC (fun h ↦ hab (Subtype.ext h))
      have hcard' : C'.card = C.card := by simp [C']
      rw [← hcard']
      exact hC'_cl.card_le_cliqueNum
    have hD_mem : D ∈ Finset.univ.filter (fun D' : Finset V ↦
        IsKDefectiveSet G k D' ∧ P ⊆ D' ∧ D' ⊆ P ∪ R) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ D, hD_set, hQ.2.1, hQ.2.2⟩
    calc
      Q.card = D.card + C.card := hQ_card
      _ ≤ D.card + (G.induce (commonNeighbors G D : Set V)).cliqueNum := Nat.add_le_add_left hC_le _
      _ ≤ _ := Finset.le_sup (f := fun D' ↦
        D'.card + (G.induce (commonNeighbors G D' : Set V)).cliqueNum) hD_mem
  · refine Finset.sup_le fun D hDmem ↦ ?_
    rcases (Finset.mem_filter.mp hDmem).2 with ⟨hDset, hPD, hDPR⟩
    obtain ⟨C', hC'max⟩ :=
      SimpleGraph.maximumClique_exists (G := G.induce (commonNeighbors G D : Set V))
    let C : Finset V := C'.map ⟨Subtype.val, Subtype.val_injective⟩
    have hC_cl : G.IsClique (C : Set V) := by
      intro x hx y hy hxy
      simp only [C, Finset.coe_map, Set.mem_image, Finset.mem_coe,
        Function.Embedding.coeFn_mk] at hx hy
      rcases hx with ⟨a, ha, rfl⟩
      rcases hy with ⟨b, hb, rfl⟩
      exact hC'max.isClique ha hb (fun h ↦ hxy (congrArg Subtype.val h))
    have hC_CN : C ⊆ commonNeighbors G D := by
      intro x hx
      simp only [C, Finset.mem_map, Function.Embedding.coeFn_mk] at hx
      rcases hx with ⟨a, _, rfl⟩
      exact a.2
    have hu := union_kDefectiveSet_clique hDset hC_cl hC_CN
    have hfeas : IsFeasibleSolution G k P R (D ∪ C) := ⟨hu.2.1, hu.2.2.1.symm ▸ hPD,
      hu.2.2.1.symm ▸ hDPR⟩
    have hcard : (D ∪ C).card = D.card + (G.induce (commonNeighbors G D : Set V)).cliqueNum := by
      rw [Finset.card_union_of_disjoint hu.1]
      simp [C, SimpleGraph.maximumClique_card_eq_cliqueNum C' hC'max]
    rw [← hcard]
    exact hfeas.card_le_omegaK

end DefectiveSetsAndInstances

end Papers.arxiv_2407_16588
