module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dev Chheda, Ram Goel, Eddie Qiao, "Number
   of Independent Sets in Regular and Irregular Graphs: A 31 Year Journey", arXiv:2405.18815
   (v1), https://arxiv.org/abs/2405.18815. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.RegularIndependentSet.HomomorphismPartition
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite

/-!
# Shared Graph Carriers, Component Predicates, and Unbalanced $K_{a,b}$ Evaluations

Core definitions and API for formalizing `arXiv:2405.18815v1` (*Number of Independent Sets in
Regular and Irregular Graphs: A 31 Year Journey*, Chheda–Goel–Qiao 2024) on canonical
`Mathlib.Combinatorics.SimpleGraph` and `PaperLib` carriers.

## Main declarations

- **Isolated vertices & component structure**: `isolatedCount`, `isolatedCountIn`,
  `IsDisjointUnionOfCompleteBipartite`, `IsDisjointUnionOfCompleteBipartiteOrIsolated`,
  `IsDisjointUnionOfKdd`, `IsDisjointUnionOfCliques`.
- **Unbalanced $K_{a,b}$ formulas**: `degree_completeBipartiteGraph_inl`,
  `degree_completeBipartiteGraph_inr`, `biweightedIndepSum_completeBipartiteGraph_unbalanced`,
  `aeval_independencePolynomial_completeBipartiteGraph_unbalanced`,
  `merrifieldSimmonsIndex_completeBipartiteGraph_unbalanced`.

## Source correspondence

- `main.tex:38, 88-120, 135, 331-368, 461-508`: isolated vertex counts $\mathrm{iso}(G)$,
  disjoint unions of $K_{a,b}$ / $K_{d,d}$ / cliques, and $K_{a,b}$ evaluations of $P_G$ and
  $i(G)$.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Polynomial

namespace Papers.arxiv_2405_18815

open SimpleGraph PaperLib.SimpleGraph

/-! ### 1. Isolated Vertices and Component Classifications -/

section IsolatedAndComponents

variable {V W : Type*}

/-- Number $\mathrm{iso}(G)$ of isolated vertices (empty neighbor set) in a finite graph `G`. -/
noncomputable def isolatedCount [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical exact (Finset.univ.filter fun v : V ↦ G.neighborSet v = ∅).card

lemma isolatedCount_def [Fintype V] (G : SimpleGraph V) :
    isolatedCount G =
      by classical exact (Finset.univ.filter fun v : V ↦ G.neighborSet v = ∅).card := by
  rfl

lemma isolatedCount_eq_zero_iff_nonempty_neighborSet [Fintype V] (G : SimpleGraph V) :
    isolatedCount G = 0 ↔ ∀ v : V, (G.neighborSet v).Nonempty := by
  classical
  rw [isolatedCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp [Set.nonempty_iff_ne_empty]

lemma isolatedCount_eq_zero_iff [Fintype V] (G : SimpleGraph V) [G.LocallyFinite] :
    isolatedCount G = 0 ↔ ∀ v : V, 0 < G.degree v := by
  rw [isolatedCount_eq_zero_iff_nonempty_neighborSet]
  refine forall_congr' fun v ↦ ?_
  rw [← G.card_neighborFinset_eq_degree, Finset.card_pos]
  exact ⟨fun ⟨u, hu⟩ ↦ ⟨u, (mem_neighborFinset G v u).mpr hu⟩,
    fun ⟨u, hu⟩ ↦ ⟨u, (mem_neighborFinset G v u).mp hu⟩⟩

@[simp]
lemma isolatedCount_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V) :
    isolatedCount G = 0 := by
  rw [isolatedCount_eq_zero_iff_nonempty_neighborSet]
  exact isEmptyElim

lemma isolatedCount_unique [Fintype V] [Unique V] (G : SimpleGraph V) :
    isolatedCount G = 1 := by
  classical
  have hdeg : ∀ v : V, G.neighborSet v = ∅ := fun v ↦ by
    ext w
    simp only [mem_neighborSet, Set.mem_empty_iff_false, iff_false]
    intro hadj
    exact G.ne_of_adj hadj (Subsingleton.elim v w)
  have hf : Finset.univ.filter (fun v : V ↦ G.neighborSet v = ∅) = Finset.univ :=
    Finset.filter_eq_self.mpr fun v _ ↦ hdeg v
  rw [isolatedCount_def, hf, Finset.card_univ, Fintype.card_unique]

lemma isolatedCount_eq_zero_of_connected [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    isolatedCount G = 0 := by
  have _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  rw [isolatedCount_eq_zero_iff_nonempty_neighborSet]
  intro v
  obtain ⟨u, hadj⟩ := hconn.preconnected.exists_adj_of_nontrivial v
  exact ⟨u, hadj⟩

lemma degree_toSimpleGraph {G : SimpleGraph V} [G.LocallyFinite]
    (C : G.ConnectedComponent) [C.toSimpleGraph.LocallyFinite] (x : C) :
    C.toSimpleGraph.degree x = G.degree x.1 := by
  rw [← C.toSimpleGraph.card_neighborSet_eq_degree, ← G.card_neighborSet_eq_degree]
  refine Fintype.card_congr
    { toFun := fun ⟨y, hy⟩ ↦ ⟨y.1, hy⟩
      invFun := fun ⟨z, hz⟩ ↦ ⟨⟨z, C.mem_supp_of_adj_mem_supp x.2 hz⟩, hz⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

lemma natCard_neighborSet_toSimpleGraph {G : SimpleGraph V} (C : G.ConnectedComponent)
    (x : C) :
    Nat.card (C.toSimpleGraph.neighborSet x) = Nat.card (G.neighborSet x.1) :=
  Nat.card_congr
    { toFun := fun ⟨y, hy⟩ ↦ ⟨y.1, hy⟩
      invFun := fun ⟨z, hz⟩ ↦ ⟨⟨z, C.mem_supp_of_adj_mem_supp x.2 hz⟩, hz⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

lemma isolatedCount_congr_iso [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) :
    isolatedCount G = isolatedCount H := by
  classical
  rw [isolatedCount_def, isolatedCount_def]
  have hset : ∀ v : V, G.neighborSet v = ∅ ↔ H.neighborSet (e v) = ∅ := fun v ↦ by
    simp only [Set.eq_empty_iff_forall_notMem, mem_neighborSet]
    refine ⟨fun h w hw ↦ h (e.symm w) ((e.map_rel_iff).mp (by simpa using hw)),
      fun h u hu ↦ h (e u) (e.map_adj_iff.mpr hu)⟩
  refine Finset.card_bij (fun v _ ↦ e v) ?_ ?_ ?_
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    exact (hset v).mp hv
  · intro _ _ _ _ h
    exact e.injective h
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    refine ⟨e.symm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply w⟩
    exact (hset (e.symm w)).mpr (by simpa using hw)

lemma isolatedCount_bipartiteDoubleCover [Fintype V] (G : SimpleGraph V) :
    isolatedCount G.bipartiteDoubleCover = 2 * isolatedCount G := by
  classical
  rw [isolatedCount_def, isolatedCount_def]
  have hinl : ∀ v : V, G.bipartiteDoubleCover.neighborSet (.inl v) = ∅ ↔ G.neighborSet v = ∅ :=
    fun v ↦ by
      simp only [Set.eq_empty_iff_forall_notMem, mem_neighborSet]
      refine ⟨fun h u hu ↦ h (.inr u) hu, fun h x hx ↦ ?_⟩
      rcases x with u | u
      · simp at hx
      · exact h u hx
  have hinr : ∀ v : V, G.bipartiteDoubleCover.neighborSet (.inr v) = ∅ ↔ G.neighborSet v = ∅ :=
    fun v ↦ by
      simp only [Set.eq_empty_iff_forall_notMem, mem_neighborSet]
      refine ⟨fun h u hu ↦ h (.inl u) hu, fun h x hx ↦ ?_⟩
      rcases x with u | u
      · exact h u hx
      · simp at hx
  have hset : (Finset.univ.filter fun x : V ⊕ V ↦ G.bipartiteDoubleCover.neighborSet x = ∅) =
      (Finset.univ.filter fun v : V ↦ G.neighborSet v = ∅).disjSum
        (Finset.univ.filter fun v : V ↦ G.neighborSet v = ∅) := by
    ext x
    rcases x with v | v
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.inl_mem_disjSum, hinl]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.inr_mem_disjSum, hinr]
  rw [hset, Finset.card_disjSum, two_mul]

/-- Number of isolated vertices of `G` lying in a subset `S : Set V`. -/
noncomputable def isolatedCountIn [Fintype V] (G : SimpleGraph V) (S : Set V) : ℕ := by
  classical exact (Finset.univ.filter fun v : V ↦ G.neighborSet v = ∅ ∧ v ∈ S).card

lemma isolatedCountIn_def [Fintype V] (G : SimpleGraph V) (S : Set V) :
    isolatedCountIn G S =
      by classical exact (Finset.univ.filter fun v : V ↦ G.neighborSet v = ∅ ∧ v ∈ S).card := by
  rfl

lemma isolatedCountIn_add_isolatedCountIn [Fintype V] (G : SimpleGraph V) {A B : Set V}
    (hdisj : Disjoint A B) (hcov : A ∪ B = Set.univ) :
    isolatedCountIn G A + isolatedCountIn G B = isolatedCount G := by
  classical
  rw [isolatedCountIn_def, isolatedCountIn_def, isolatedCount_def, ← Finset.card_union_of_disjoint]
  · congr 1; ext v
    have hv : v ∈ A ∨ v ∈ B := (Set.mem_union v A B).mp (hcov ▸ trivial)
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  · refine Finset.disjoint_filter.mpr fun v _ hA hB ↦ Set.disjoint_left.mp hdisj hA.2 hB.2

lemma isolatedCountIn_eq_zero_of_no_iso [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    (hno : ∀ v : V, 0 < G.degree v) (S : Set V) :
    isolatedCountIn G S = 0 := by
  classical
  rw [isolatedCountIn_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro v _ h
  have hcard : 0 < Fintype.card (G.neighborSet v) := by
    rw [G.card_neighborSet_eq_degree]
    exact hno v
  obtain ⟨⟨u, hu⟩⟩ := Fintype.card_pos_iff.mp hcard
  rw [h.1] at hu
  exact hu

lemma isolatedCount_eq_sum_connectedComponent [Fintype V] (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] [∀ C : G.ConnectedComponent, Fintype C] :
    isolatedCount G = ∑ C : G.ConnectedComponent, isolatedCount C.toSimpleGraph := by
  classical
  rw [isolatedCount_def, Finset.card_filter]
  trans ∑ p : Σ C : G.ConnectedComponent, C, if G.neighborSet p.2.1 = ∅ then 1 else 0
  · exact Fintype.sum_equiv G.verticesEquivSigmaConnectedComponent _ _ (fun _ ↦ rfl)
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  rw [isolatedCount_def, Finset.card_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hiff : C.toSimpleGraph.neighborSet x = ∅ ↔ G.neighborSet x.1 = ∅ := by
    simp only [Set.eq_empty_iff_forall_notMem, mem_neighborSet]
    exact ⟨fun h z hz ↦ h ⟨z, C.mem_supp_of_adj_mem_supp x.2 hz⟩ hz, fun h y hy ↦ h y.1 hy⟩
  simp [hiff]

/-- `G` is a disjoint union of complete bipartite graphs $K_{a,b}$ ($a, b \ge 1$). -/
def IsDisjointUnionOfCompleteBipartite (G : SimpleGraph V) : Prop :=
  ∀ C : G.ConnectedComponent,
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ Nonempty (C.toSimpleGraph ≃g completeBipartiteGraph (Fin a) (Fin b))

lemma isDisjointUnionOfCompleteBipartite_def (G : SimpleGraph V) :
    IsDisjointUnionOfCompleteBipartite G =
      ∀ C : G.ConnectedComponent,
        ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
          Nonempty (C.toSimpleGraph ≃g completeBipartiteGraph (Fin a) (Fin b)) := by
  rfl

@[simp]
lemma isDisjointUnionOfCompleteBipartite_iff {G : SimpleGraph V} :
    IsDisjointUnionOfCompleteBipartite G ↔
      ∀ C : G.ConnectedComponent,
        ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
          Nonempty (C.toSimpleGraph ≃g completeBipartiteGraph (Fin a) (Fin b)) := by
  exact Iff.rfl

/-- `G` is a disjoint union of complete bipartite graphs ($a, b \ge 1$) and isolated vertices. -/
def IsDisjointUnionOfCompleteBipartiteOrIsolated (G : SimpleGraph V) : Prop :=
  ∀ C : G.ConnectedComponent,
    Subsingleton C ∨
      ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
        Nonempty (C.toSimpleGraph ≃g completeBipartiteGraph (Fin a) (Fin b))

lemma isDisjointUnionOfCompleteBipartiteOrIsolated_def (G : SimpleGraph V) :
    IsDisjointUnionOfCompleteBipartiteOrIsolated G =
      ∀ C : G.ConnectedComponent,
        Subsingleton C ∨
          ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
            Nonempty (C.toSimpleGraph ≃g completeBipartiteGraph (Fin a) (Fin b)) := by
  rfl

@[simp]
lemma isDisjointUnionOfCompleteBipartiteOrIsolated_iff {G : SimpleGraph V} :
    IsDisjointUnionOfCompleteBipartiteOrIsolated G ↔
      ∀ C : G.ConnectedComponent,
        Subsingleton C ∨
          ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
            Nonempty (C.toSimpleGraph ≃g completeBipartiteGraph (Fin a) (Fin b)) := by
  exact Iff.rfl

/-- `G` is a disjoint union of copies of $K_{d,d}$. -/
def IsDisjointUnionOfKdd (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∀ C : G.ConnectedComponent, Nonempty (C.toSimpleGraph ≃g completeBipartiteGraph (Fin d) (Fin d))

lemma isDisjointUnionOfKdd_def (G : SimpleGraph V) (d : ℕ) :
    IsDisjointUnionOfKdd G d =
      ∀ C : G.ConnectedComponent,
        Nonempty (C.toSimpleGraph ≃g completeBipartiteGraph (Fin d) (Fin d)) := by
  rfl

@[simp]
lemma isDisjointUnionOfKdd_iff {G : SimpleGraph V} {d : ℕ} :
    IsDisjointUnionOfKdd G d ↔
      ∀ C : G.ConnectedComponent,
        Nonempty (C.toSimpleGraph ≃g completeBipartiteGraph (Fin d) (Fin d)) := by
  exact Iff.rfl

/-- `G` is a disjoint union of cliques (each connected component is a clique). -/
def IsDisjointUnionOfCliques (G : SimpleGraph V) : Prop :=
  ∀ C : G.ConnectedComponent, G.IsClique C.supp

lemma isDisjointUnionOfCliques_def (G : SimpleGraph V) :
    IsDisjointUnionOfCliques G = ∀ C : G.ConnectedComponent, G.IsClique C.supp := by
  rfl

@[simp]
lemma isDisjointUnionOfCliques_iff {G : SimpleGraph V} :
    IsDisjointUnionOfCliques G ↔ ∀ C : G.ConnectedComponent, G.IsClique C.supp := by
  exact Iff.rfl

lemma isDisjointUnionOfCliques_iff_toSimpleGraph_eq_top {G : SimpleGraph V} :
    IsDisjointUnionOfCliques G ↔ ∀ C : G.ConnectedComponent, C.toSimpleGraph = ⊤ := by
  simp only [isDisjointUnionOfCliques_iff, isClique_iff, Set.Pairwise, SimpleGraph.ext_iff,
    funext_iff, eq_iff_iff]
  refine ⟨fun h C x y ↦ ⟨fun hadj ↦ C.toSimpleGraph.ne_of_adj hadj, fun hne ↦ ?_⟩,
    fun h C x hx y hy hne ↦ (h C ⟨x, hx⟩ ⟨y, hy⟩).mpr (by simpa using hne)⟩
  exact h C x.2 y.2 (by simpa using hne)

lemma isDisjointUnionOfCompleteBipartite_iff_or_iso {G : SimpleGraph V}
    [G.LocallyFinite] (hno : ∀ v : V, 0 < G.degree v) :
    IsDisjointUnionOfCompleteBipartite G ↔ IsDisjointUnionOfCompleteBipartiteOrIsolated G := by
  refine ⟨fun h C ↦ Or.inr (h C), fun h C ↦ ?_⟩
  rcases h C with hsub | hcb
  · obtain ⟨x, hx⟩ := C.nonempty_supp
    have hdeg0 : G.degree x = 0 := by
      rw [← G.card_neighborSet_eq_degree, Fintype.card_eq_zero_iff]
      exact ⟨fun ⟨y, hy⟩ ↦ C.toSimpleGraph.ne_of_adj
        (show C.toSimpleGraph.Adj ⟨x, hx⟩ ⟨y, C.mem_supp_of_adj_mem_supp hx hy⟩ from hy)
        (Subsingleton.elim _ _)⟩
    exact False.elim ((hno x).ne' hdeg0)
  · exact hcb

end IsolatedAndComponents

/-! ### 2. Unbalanced Complete Bipartite Graph $K_{a,b}$ Evaluations -/

section UnbalancedCompleteBipartite

/-- In $K_{a,b}$, every left vertex has degree `b`. -/
lemma degree_completeBipartiteGraph_inl (a b : ℕ) (i : Fin a)
    [(completeBipartiteGraph (Fin a) (Fin b)).LocallyFinite] :
    (completeBipartiteGraph (Fin a) (Fin b)).degree (Sum.inl i) = b := by
  rw [← card_neighborSet_eq_degree]
  refine (Fintype.card_congr
    { toFun := fun ⟨x, hx⟩ ↦
        match x, hx with
        | Sum.inr j, _ => j
        | Sum.inl _, hx => False.elim (by simp at hx)
      invFun := fun j ↦ ⟨Sum.inr j, by simp⟩
      left_inv := fun ⟨x, hx⟩ ↦ by rcases x with k | k <;> [exact False.elim (by simp at hx); rfl]
      right_inv := fun _ ↦ rfl }).trans (Fintype.card_fin b)

/-- In $K_{a,b}$, every right vertex has degree `a`. -/
lemma degree_completeBipartiteGraph_inr (a b : ℕ) (j : Fin b)
    [(completeBipartiteGraph (Fin a) (Fin b)).LocallyFinite] :
    (completeBipartiteGraph (Fin a) (Fin b)).degree (Sum.inr j) = a := by
  rw [← card_neighborSet_eq_degree]
  refine (Fintype.card_congr
    { toFun := fun ⟨x, hx⟩ ↦
        match x, hx with
        | Sum.inl i, _ => i
        | Sum.inr _, hx => False.elim (by simp at hx)
      invFun := fun i ↦ ⟨Sum.inl i, by simp⟩
      left_inv := fun ⟨x, hx⟩ ↦ by rcases x with k | k <;> [rfl; exact False.elim (by simp at hx)]
      right_inv := fun _ ↦ rfl }).trans (Fintype.card_fin a)

lemma isDisjointUnionOfCompleteBipartite_iff_kdd {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] {d : ℕ} (hd : 0 < d) (hreg : G.IsRegularOfDegree d) :
    IsDisjointUnionOfCompleteBipartite G ↔ IsDisjointUnionOfKdd G d := by
  classical
  constructor
  · intro h C
    obtain ⟨a, b, ha, hb, ⟨e⟩⟩ := h C
    have he_card : ∀ w : Fin a ⊕ Fin b,
        Nat.card (G.neighborSet (e.symm w).1) =
          Nat.card ((completeBipartiteGraph (Fin a) (Fin b)).neighborSet w) := fun w ↦ by
      rw [← natCard_neighborSet_toSimpleGraph C (e.symm w)]
      refine Nat.card_congr
        { toFun := fun ⟨y, hy⟩ ↦ ⟨e y, by simpa using e.map_adj_iff.mpr hy⟩
          invFun := fun ⟨z, hz⟩ ↦ ⟨e.symm z, e.map_adj_iff.mp (by simpa using hz)⟩
          left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (e.symm_apply_apply _)
          right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (e.apply_symm_apply _) }
    have had : a = d := by
      have h1 := he_card (Sum.inr ⟨0, hb⟩)
      rw [Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree, hreg,
        Nat.card_eq_fintype_card, card_neighborSet_eq_degree,
        degree_completeBipartiteGraph_inr] at h1
      exact h1.symm
    have hbd : b = d := by
      have h1 := he_card (Sum.inl ⟨0, ha⟩)
      rw [Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree, hreg,
        Nat.card_eq_fintype_card, card_neighborSet_eq_degree,
        degree_completeBipartiteGraph_inl] at h1
      exact h1.symm
    subst had hbd
    exact ⟨e⟩
  · intro h C
    exact ⟨d, d, hd, hd, h C⟩

private lemma sum_pow_card_powerset_univ (n : ℕ) (r : ℝ) :
    ∑ s ∈ (Finset.univ : Finset (Fin n)).powerset, r ^ s.card = (1 + r) ^ n := by
  rw [add_comm, add_pow]
  have hmaps : ∀ s ∈ (Finset.univ : Finset (Fin n)).powerset,
      s.card ∈ Finset.range (n + 1) := fun s _ ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (s.card_le_univ.trans_eq (Fintype.card_fin n)))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hfib : ((Finset.univ : Finset (Fin n)).powerset.filter fun s ↦ s.card = m) =
      (Finset.univ : Finset (Fin n)).powersetCard m := by
    ext s; simp [Finset.mem_powersetCard]
  have hcongr : ∑ s ∈ (Finset.univ : Finset (Fin n)).powerset.filter (fun s ↦ s.card = m),
      r ^ s.card = ∑ _s ∈ (Finset.univ : Finset (Fin n)).powersetCard m, r ^ m := by
    rw [← hfib]
    exact Finset.sum_congr rfl fun s hs ↦ by rw [(Finset.mem_filter.mp hs).2]
  rw [hcongr, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, one_pow, mul_one, mul_comm]

/-- Biweighted independent-set partition function of $K_{a,b}$:
$P_{K_{a,b}}(\lambda, \mu) = (1 + \lambda)^a + (1 + \mu)^b - 1$. -/
lemma biweightedIndepSum_completeBipartiteGraph_unbalanced (a b : ℕ) (lam mu : ℝ) :
    biweightedIndepSum (completeBipartiteGraph (Fin a) (Fin b))
        (Set.range Sum.inl) (Set.range Sum.inr) lam mu =
      (1 + lam) ^ a + (1 + mu) ^ b - 1 := by
  classical
  rw [biweightedIndepSum_def]
  let fL : Fin a ↪ Fin a ⊕ Fin b := ⟨Sum.inl, Sum.inl_injective⟩
  let fR : Fin b ↪ Fin a ⊕ Fin b := ⟨Sum.inr, Sum.inr_injective⟩
  let eL : Finset (Fin a) ↪ Finset (Fin a ⊕ Fin b) := (Finset.mapEmbedding fL).toEmbedding
  let eR : Finset (Fin b) ↪ Finset (Fin a ⊕ Fin b) := (Finset.mapEmbedding fR).toEmbedding
  let L : Finset (Finset (Fin a ⊕ Fin b)) := (Finset.univ : Finset (Fin a)).powerset.map eL
  let R : Finset (Finset (Fin a ⊕ Fin b)) := (Finset.univ : Finset (Fin b)).powerset.map eR
  have heL : ∀ A : Finset (Fin a), eL A = A.map fL := fun _ ↦ rfl
  have heR : ∀ B : Finset (Fin b), eR B = B.map fR := fun _ ↦ rfl
  have hunion : ∀ inst : DecidablePred (fun I : Finset (Fin a ⊕ Fin b) ↦
      (completeBipartiteGraph (Fin a) (Fin b)).IsIndepSet (I : Set (Fin a ⊕ Fin b))),
      @Finset.filter _ _ inst (Finset.univ : Finset (Fin a ⊕ Fin b)).powerset = L ∪ R := by
    intro inst
    ext I
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
      Finset.mem_union, L, R, Finset.mem_map, heL, heR, fL, fR]
    constructor
    · intro hI
      by_cases hleft : ∃ i : Fin a, Sum.inl i ∈ I
      · obtain ⟨i₀, hi₀⟩ := hleft
        refine Or.inl ⟨Finset.univ.filter fun i ↦ Sum.inl i ∈ I, ?_⟩
        ext x; rcases x with i | j
        · simp
        · simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Function.Embedding.coeFn_mk, reduceCtorEq, and_false, exists_false, false_iff]
          intro hj
          exact hI hi₀ hj (by simp) (by simp)
      · rw [not_exists] at hleft
        refine Or.inr ⟨Finset.univ.filter fun j ↦ Sum.inr j ∈ I, ?_⟩
        ext x; rcases x with i | j
        · simp [hleft i]
        · simp
    · rintro (⟨A, rfl⟩ | ⟨B, rfl⟩) x hx y hy _ hadj <;>
        [rcases Finset.mem_map.mp hx with ⟨i, _, rfl⟩;
         rcases Finset.mem_map.mp hx with ⟨i, _, rfl⟩] <;>
        rcases Finset.mem_map.mp hy with ⟨j, _, rfl⟩ <;> simp at hadj
  have hinter : L ∩ R = {∅} := by
    ext I
    simp only [Finset.mem_inter, Finset.mem_singleton, L, R, Finset.mem_map, Finset.mem_powerset,
      Finset.subset_univ, true_and, heL, heR, fL, fR]
    constructor
    · rintro ⟨⟨A, hA⟩, ⟨B, hB⟩⟩
      ext x; rcases x with i | j
      · have h1 : Sum.inl i ∉ B.map ⟨Sum.inr, Sum.inr_injective⟩ := by simp
        rw [hB] at h1; simpa using h1
      · have h1 : Sum.inr j ∉ A.map ⟨Sum.inl, Sum.inl_injective⟩ := by simp
        rw [hA] at h1; simpa using h1
    · rintro rfl; exact ⟨⟨∅, by simp⟩, ⟨∅, by simp⟩⟩
  let wt : Finset (Fin a ⊕ Fin b) → ℝ := fun I ↦
    lam ^ (I.filter (· ∈ Set.range Sum.inl)).card *
      mu ^ (I.filter (· ∈ Set.range Sum.inr)).card
  have hL : ∑ I ∈ L, wt I = (1 + lam) ^ a := by
    dsimp only [L]
    rw [Finset.sum_map]
    calc ∑ A ∈ (Finset.univ : Finset (Fin a)).powerset, wt (eL A)
        = ∑ A ∈ (Finset.univ : Finset (Fin a)).powerset, lam ^ A.card := by
            refine Finset.sum_congr rfl fun A _ ↦ ?_
            rw [heL]
            have hf1 : ((A.map fL).filter (· ∈ Set.range Sum.inl)).card = A.card := by
              rw [show (A.map fL).filter (· ∈ Set.range Sum.inl) = A.map fL from
                Finset.filter_eq_self.mpr fun x hx ↦ by
                  rcases Finset.mem_map.mp hx with ⟨i, _, rfl⟩; exact ⟨i, rfl⟩,
                Finset.card_map]
            have hf2 : ((A.map fL).filter (· ∈ Set.range Sum.inr)).card = 0 := by
              rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro x hx hxr
              rcases Finset.mem_map.mp hx with ⟨i, _, rfl⟩
              rcases hxr with ⟨j, hj⟩
              simp [fL] at hj
            dsimp only [wt]
            rw [hf1, hf2, pow_zero, mul_one]
      _ = (1 + lam) ^ a := sum_pow_card_powerset_univ a lam
  have hR : ∑ I ∈ R, wt I = (1 + mu) ^ b := by
    dsimp only [R]
    rw [Finset.sum_map]
    calc ∑ B ∈ (Finset.univ : Finset (Fin b)).powerset, wt (eR B)
        = ∑ B ∈ (Finset.univ : Finset (Fin b)).powerset, mu ^ B.card := by
            refine Finset.sum_congr rfl fun B _ ↦ ?_
            rw [heR]
            have hf1 : ((B.map fR).filter (· ∈ Set.range Sum.inl)).card = 0 := by
              rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro x hx hxl
              rcases Finset.mem_map.mp hx with ⟨j, _, rfl⟩
              rcases hxl with ⟨i, hi⟩
              simp [fR] at hi
            have hf2 : ((B.map fR).filter (· ∈ Set.range Sum.inr)).card = B.card := by
              rw [show (B.map fR).filter (· ∈ Set.range Sum.inr) = B.map fR from
                Finset.filter_eq_self.mpr fun x hx ↦ by
                  rcases Finset.mem_map.mp hx with ⟨j, _, rfl⟩; exact ⟨j, rfl⟩,
                Finset.card_map]
            dsimp only [wt]
            rw [hf1, hf2, pow_zero, one_mul]
      _ = (1 + mu) ^ b := sum_pow_card_powerset_univ b mu
  have hadd := Finset.sum_union_inter (s₁ := L) (s₂ := R) (f := wt)
  rw [hinter, Finset.sum_singleton, hL, hR] at hadd
  have hw0 : wt ∅ = 1 := by simp [wt]
  rw [hunion]
  convert (show ∑ I ∈ L ∪ R, wt I = (1 + lam) ^ a + (1 + mu) ^ b - 1 by linarith [hadd, hw0])

/-- Single-variable independence polynomial evaluation $P_{K_{a,b}}(\lambda) =
(1 + \lambda)^a + (1 + \lambda)^b - 1$. -/
lemma aeval_independencePolynomial_completeBipartiteGraph_unbalanced (a b : ℕ) (lam : ℝ) :
    Polynomial.aeval lam (completeBipartiteGraph (Fin a) (Fin b)).independencePolynomial =
      (1 + lam) ^ a + (1 + lam) ^ b - 1 := by
  have hdisj : Disjoint (Set.range (Sum.inl : Fin a → Fin a ⊕ Fin b))
      (Set.range (Sum.inr : Fin b → Fin a ⊕ Fin b)) := by
    rw [Set.disjoint_left]
    rintro x ⟨i, rfl⟩ ⟨j, hj⟩
    simp at hj
  have hcov : Set.range (Sum.inl : Fin a → Fin a ⊕ Fin b) ∪
      Set.range (Sum.inr : Fin b → Fin a ⊕ Fin b) = Set.univ := by
    ext x; rcases x with i | j <;> simp
  have hbw :=
    biweightedIndepSum_same_eq_aeval_independencePolynomial
      (completeBipartiteGraph (Fin a) (Fin b)) hdisj hcov lam
  rw [← hbw]
  exact biweightedIndepSum_completeBipartiteGraph_unbalanced a b lam lam

/-- Unweighted count of independent sets $i(K_{a,b}) = 2^a + 2^b - 1$. -/
lemma merrifieldSimmonsIndex_completeBipartiteGraph_unbalanced (a b : ℕ) :
    (completeBipartiteGraph (Fin a) (Fin b)).merrifieldSimmonsIndex = 2 ^ a + 2 ^ b - 1 := by
  have h := aeval_independencePolynomial_completeBipartiteGraph_unbalanced a b 1
  rw [aeval_one_independencePolynomial] at h
  have hpos : 1 ≤ 2 ^ a + 2 ^ b := le_add_of_le_of_nonneg (Nat.one_le_pow _ _ (by decide))
    (Nat.zero_le _)
  have hcast : (1 + (1 : ℝ)) ^ a + (1 + (1 : ℝ)) ^ b - 1 = ((2 ^ a + 2 ^ b - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hpos, Nat.cast_add, Nat.cast_pow, Nat.cast_pow]
    norm_num
  rw [hcast] at h
  exact_mod_cast h

end UnbalancedCompleteBipartite

end Papers.arxiv_2405_18815
