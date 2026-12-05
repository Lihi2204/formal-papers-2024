module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Michel, Alex Scott, "Lower bounds for
   graph reconstruction with maximal independent set queries", arXiv:2404.03472,
   https://arxiv.org/abs/2404.03472v1, DOI: https://doi.org/10.1016/j.tcs.2025.115121. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SetFamily.GeneralizedCoverFree
public import Papers.arxiv_2404_03472.QueryModel

/-!
# Query-Scheme Duals and Generalized Cover-Free Equivalence

This module formalizes the duality between deterministic non-adaptive maximal independent set
(MIS) query schemes and generalized $(2, r)$-cover-free set families from Section 3 of
Lukas Michel and Alex Scott, *Lower bounds for graph reconstruction with maximal independent set
queries* (`arXiv:2404.03472v1`, `main.tex`), providing:

1. **Query dual (`queryDual`)**: dual set family of vertex slices `𝒬.memSlice v`, with
   definitional and membership characterizations, cardinality bounds, and injectivity of
   `v ↦ 𝒬.memSlice v` for query schemes on `3 ≤ Fintype.card V` vertices when `1 ≤ Δ`
   (`IsMisQueryScheme.memSlice_injective`).
2. **Cover-free dual necessity (`IsMisQueryScheme.isGenCoverFree_queryDual`)**: every query scheme
   for maximum degree `1 ≤ Δ` has a `(2, 2 * Δ - 2)`-cover-free dual.
3. **Cover-free dual sufficiency (`isMisQueryScheme_of_forall_memSlice`,
   `isMisQueryScheme_of_isGenCoverFree_queryDual`, `isMisQueryScheme_of_card_queryDual_eq`)**:
   repaired converse showing that a `(2, 2 * Δ)`-cover-free dual with injective vertex slices
   yields a query scheme for maximum degree `Δ`.

## Main declarations

- `queryDual`, `queryDual_def`, `mem_queryDual`, `card_queryDual_le`,
  `card_queryDual_eq_of_injective`, `card_queryDual_eq_iff_injective`.
- `IsMisQueryScheme.memSlice_injective`, `IsMisQueryScheme.card_queryDual_eq`,
  `IsMisQueryScheme.isGenCoverFree_queryDual`.
- `isMisQueryScheme_of_forall_memSlice`, `isMisQueryScheme_of_isGenCoverFree_queryDual`,
  `isMisQueryScheme_of_card_queryDual_eq`.

## Source correspondence

From `main.tex` (`arXiv:2404.03472v1`):

- Section 3: `IsMisQueryScheme.isGenCoverFree_queryDual`,
  together with vertex-slice injectivity `IsMisQueryScheme.memSlice_injective` and
  `IsMisQueryScheme.card_queryDual_eq`.
- Section 3: repaired converse
  `isMisQueryScheme_of_forall_memSlice`, `isMisQueryScheme_of_isGenCoverFree_queryDual`, and
  `isMisQueryScheme_of_card_queryDual_eq`.

## Formalization Notes

In `\label{lem:coverfreereconstrat}`, when the dual $\mathcal{Q}^* = \{\mathcal{Q}_v : v \in V\}$
is formed as a set-valued family (`queryDual 𝒬 : Finset (Finset (Finset V))`), distinct vertices
sharing identical query slices collapse to a single element of `queryDual 𝒬` (for instance,
`𝒬 = ∅` has `queryDual ∅ = {∅}`, which is vacuously `(2, 2 * Δ)`-cover-free without separating
distinct graphs). Requiring injectivity of `v ↦ 𝒬.memSlice v` (equivalently
`(queryDual 𝒬).card = Fintype.card V`) repairs the converse; see
`Papers/arxiv_2404_03472/Errata.lean` for an explicit counterexample.
-/

public section

namespace Papers.arxiv_2404_03472

open SimpleGraph

/-! ### 1. Query Dual and Injectivity of Vertex Slices -/

section QueryDual

variable {V : Type*}

/-- The dual set family of a query family `𝒬 : Finset (Finset V)`, consisting of all distinct
vertex slices `𝒬.memSlice v = {Q ∈ 𝒬 | v ∈ Q}` as `v` ranges over `V`. -/
def queryDual [Fintype V] [DecidableEq V] (𝒬 : Finset (Finset V)) :
    Finset (Finset (Finset V)) :=
  (Finset.univ : Finset V).image fun v ↦ 𝒬.memSlice v

/-- Definitional unfolding of `queryDual`. -/
theorem queryDual_def [Fintype V] [DecidableEq V] (𝒬 : Finset (Finset V)) :
    queryDual 𝒬 = (Finset.univ : Finset V).image fun v ↦ 𝒬.memSlice v := by
  dsimp only [queryDual]

/-- Membership characterization for `queryDual`. -/
@[simp, grind =]
theorem mem_queryDual [Fintype V] [DecidableEq V] {𝒬 : Finset (Finset V)}
    {ℱ : Finset (Finset V)} :
    ℱ ∈ queryDual 𝒬 ↔ ∃ v : V, 𝒬.memSlice v = ℱ := by
  simp [queryDual_def]

/-- The dual family `queryDual 𝒬` has at most `Fintype.card V` members. -/
theorem card_queryDual_le [Fintype V] [DecidableEq V] (𝒬 : Finset (Finset V)) :
    (queryDual 𝒬).card ≤ Fintype.card V := by
  rw [queryDual_def]
  exact Finset.card_image_le.trans_eq Finset.card_univ

/-- If vertex slices `v ↦ 𝒬.memSlice v` are injective, then
`(queryDual 𝒬).card = Fintype.card V`. -/
theorem card_queryDual_eq_of_injective [Fintype V] [DecidableEq V] {𝒬 : Finset (Finset V)}
    (hinj : Function.Injective fun v : V ↦ 𝒬.memSlice v) :
    (queryDual 𝒬).card = Fintype.card V := by
  rw [queryDual_def, Finset.card_image_of_injective _ hinj, Finset.card_univ]

/-- `(queryDual 𝒬).card = Fintype.card V` holds if and only if `v ↦ 𝒬.memSlice v` is injective. -/
theorem card_queryDual_eq_iff_injective [Fintype V] [DecidableEq V] (𝒬 : Finset (Finset V)) :
    (queryDual 𝒬).card = Fintype.card V ↔ Function.Injective fun v : V ↦ 𝒬.memSlice v := by
  rw [queryDual_def, ← Finset.card_univ (α := V), Finset.card_image_iff]
  simp [Set.InjOn, Function.Injective]

private lemma singleEdge_ncard_neighborSet_le_one {u w : V} (x : V) :
    ((SimpleGraph.fromEdgeSet {s(u, w)}).neighborSet x).ncard ≤ 1 := by
  classical
  by_cases hxu : x = u
  · subst hxu
    have hsub : (SimpleGraph.fromEdgeSet {s(x, w)}).neighborSet x ⊆ {w} := by
      intro y hy
      rw [mem_neighborSet, fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hy
      rcases hy.1 with ⟨_, rfl⟩ | ⟨_, heq⟩
      · rfl
      · exact (hy.2 heq.symm).elim
    exact (Set.ncard_le_ncard hsub (Set.finite_singleton w)).trans (by simp)
  · by_cases hxw : x = w
    · subst hxw
      have hsub : (SimpleGraph.fromEdgeSet {s(u, x)}).neighborSet x ⊆ {u} := by
        intro y hy
        rw [mem_neighborSet, fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hy
        rcases hy.1 with ⟨_, heq⟩ | ⟨_, rfl⟩
        · exact (hy.2 heq.symm).elim
        · rfl
      exact (Set.ncard_le_ncard hsub (Set.finite_singleton u)).trans (by simp)
    · have hsub : (SimpleGraph.fromEdgeSet {s(u, w)}).neighborSet x ⊆ ∅ := by
        intro y hy
        rw [mem_neighborSet, fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hy
        rcases hy.1 with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact (hxu rfl).elim
        · exact (hxw rfl).elim
      exact (Set.ncard_le_ncard hsub Set.finite_empty).trans (by simp)

private lemma isMaximalIndepOn_singleEdge_self {u w : V} {Q : Finset V}
    (h : u ∉ Q ∨ w ∉ Q) :
    IsMaximalIndepOn (SimpleGraph.fromEdgeSet {s(u, w)}) (Q : Set V) (Q : Set V) := by
  refine isMaximalIndepOn_finset_iff.mpr
    ⟨Finset.Subset.rfl, ?_, fun x hx hxI ↦ (hxI hx).elim⟩
  intro a ha b hb _ hadj
  rw [fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hadj
  rcases hadj.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h.elim (fun hu ↦ hu ha) (fun hw ↦ hw hb)
  · exact h.elim (fun hu ↦ hu hb) (fun hw ↦ hw ha)

private lemma isMaximalIndepOn_singleEdge_erase [DecidableEq V] {u w : V} {Q : Finset V}
    (huQ : u ∈ Q) (hwu : w ≠ u) :
    IsMaximalIndepOn (SimpleGraph.fromEdgeSet {s(u, w)}) (Q : Set V) (Q.erase w : Set V) := by
  refine isMaximalIndepOn_finset_iff.mpr
    ⟨Finset.erase_subset w Q, ?_, fun x hx hxI ↦ ?_⟩
  · intro a ha b hb _ hadj
    rw [Finset.mem_coe, Finset.mem_erase] at ha hb
    rw [fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hadj
    rcases hadj.1 with ⟨_, rfl⟩ | ⟨rfl, _⟩
    · exact hb.1 rfl
    · exact ha.1 rfl
  · have hxw : x = w := by
      by_contra hne'
      exact hxI (Finset.mem_erase.mpr ⟨hne', hx⟩)
    subst hxw
    refine ⟨u, Finset.mem_erase.mpr ⟨Ne.symm hwu, huQ⟩, ?_⟩
    rw [fromEdgeSet_adj, Set.mem_singleton_iff]
    exact ⟨rfl, Ne.symm hwu⟩

/-- For `3 ≤ Fintype.card V` and `1 ≤ Δ`, any query scheme `𝒬` separates vertices via their dual
slices `v ↦ 𝒬.memSlice v`. -/
theorem IsMisQueryScheme.memSlice_injective [Fintype V] [DecidableEq V] {Δ : ℕ}
    {𝒬 : Finset (Finset V)} (hV : 3 ≤ Fintype.card V) (hΔ : 1 ≤ Δ)
    (h𝒬 : IsMisQueryScheme Δ 𝒬) :
    Function.Injective fun v : V ↦ 𝒬.memSlice v := by
  rw [isMisQueryScheme_def] at h𝒬
  intro u v huv
  by_contra hne
  have hlt : ({u, v} : Finset V).card < (Finset.univ : Finset V).card := by
    rw [Finset.card_univ]
    exact Finset.card_le_two.trans_lt (by omega)
  obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
  obtain ⟨hwu, hwv⟩ := hw
  let G : SimpleGraph V := SimpleGraph.fromEdgeSet {s(u, w)}
  let H : SimpleGraph V := SimpleGraph.fromEdgeSet {s(v, w)}
  have hG : ∀ x : V, (G.neighborSet x).ncard ≤ Δ := fun x ↦
    (singleEdge_ncard_neighborSet_le_one x).trans hΔ
  have hH : ∀ x : V, (H.neighborSet x).ncard ≤ Δ := fun x ↦
    (singleEdge_ncard_neighborSet_le_one x).trans hΔ
  have hGH : G ≠ H := by
    intro heq
    have hGadj : G.Adj u w := by
      rw [fromEdgeSet_adj, Set.mem_singleton_iff]
      exact ⟨rfl, Ne.symm hwu⟩
    rw [heq, fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hGadj
    rcases hGadj.1 with ⟨huv', _⟩ | ⟨huw', _⟩
    · exact hne huv'
    · exact hwu huw'.symm
  obtain ⟨Q, hQ, hsep⟩ := h𝒬 hG hH hGH
  have huvQ : u ∈ Q ↔ v ∈ Q := by
    have hmem := congrArg (fun S : Finset (Finset V) ↦ Q ∈ S) huv
    simpa [Finset.mem_memSlice, hQ] using hmem
  by_cases huQ : u ∈ Q
  · have hvQ : v ∈ Q := huvQ.mp huQ
    by_cases hwQ : w ∈ Q
    · exact hsep (Q.erase w)
        ⟨isMaximalIndepOn_singleEdge_erase huQ hwu,
          isMaximalIndepOn_singleEdge_erase hvQ hwv⟩
    · exact hsep Q
        ⟨isMaximalIndepOn_singleEdge_self (Or.inr hwQ),
          isMaximalIndepOn_singleEdge_self (Or.inr hwQ)⟩
  · have hvQ : v ∉ Q := fun h ↦ huQ (huvQ.mpr h)
    exact hsep Q
      ⟨isMaximalIndepOn_singleEdge_self (Or.inl huQ),
        isMaximalIndepOn_singleEdge_self (Or.inl hvQ)⟩

/-- For `3 ≤ Fintype.card V` and `1 ≤ Δ`, the dual of any query scheme has cardinality
`Fintype.card V`. -/
theorem IsMisQueryScheme.card_queryDual_eq [Fintype V] [DecidableEq V] {Δ : ℕ}
    {𝒬 : Finset (Finset V)} (hV : 3 ≤ Fintype.card V) (hΔ : 1 ≤ Δ)
    (h𝒬 : IsMisQueryScheme Δ 𝒬) :
    (queryDual 𝒬).card = Fintype.card V :=
  card_queryDual_eq_of_injective (h𝒬.memSlice_injective hV hΔ)

end QueryDual

/-! ### 2. Cover-Free Dual Necessity -/

section CoverFreeNecessity

variable {V : Type*}

private lemma exists_partition_le_of_le_two_mul {α : Type*} [DecidableEq α] {W : Finset α}
    {k : ℕ} (hk : W.card ≤ 2 * k) :
    ∃ W₁ W₂ : Finset α, Disjoint W₁ W₂ ∧ W₁ ∪ W₂ = W ∧ W₁.card ≤ k ∧ W₂.card ≤ k := by
  by_cases hle : W.card ≤ k
  · exact ⟨W, ∅, Finset.disjoint_empty_right W, Finset.union_empty W, hle, by simp⟩
  · obtain ⟨W₁, hW₁sub, hW₁card⟩ := Finset.exists_subset_card_eq (by omega : k ≤ W.card)
    refine ⟨W₁, W \ W₁, Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h2).2 h1,
      Finset.union_sdiff_of_subset hW₁sub, hW₁card.le, ?_⟩
    rw [Finset.card_sdiff_of_subset hW₁sub, hW₁card]
    omega

private lemma bipartiteStarGraph_adj_iff {u v : V} {W₁ W₂ : Finset V}
    (hu₁ : u ∉ W₁) (hv₂ : v ∉ W₂) {x y : V} :
    (SimpleGraph.fromEdgeSet
        ({e | ∃ w ∈ W₁, e = s(u, w)} ∪ {e | ∃ w ∈ W₂, e = s(v, w)})).Adj x y ↔
      (x = u ∧ y ∈ W₁) ∨ (y = u ∧ x ∈ W₁) ∨ (x = v ∧ y ∈ W₂) ∨ (y = v ∧ x ∈ W₂) := by
  rw [fromEdgeSet_adj]
  simp only [Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨(⟨w, hw, heq⟩ | ⟨w, hw, heq⟩), _⟩
    · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, hw⟩
      · exact Or.inr (Or.inl ⟨rfl, hw⟩)
    · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, hw⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, hw⟩))
  · rintro (⟨rfl, hy⟩ | ⟨rfl, hx⟩ | ⟨rfl, hy⟩ | ⟨rfl, hx⟩)
    · exact ⟨Or.inl ⟨y, hy, rfl⟩, fun h ↦ hu₁ (h ▸ hy)⟩
    · exact ⟨Or.inl ⟨x, hx, Sym2.eq_swap⟩, fun h ↦ hu₁ (h ▸ hx)⟩
    · exact ⟨Or.inr ⟨y, hy, rfl⟩, fun h ↦ hv₂ (h ▸ hy)⟩
    · exact ⟨Or.inr ⟨x, hx, Sym2.eq_swap⟩, fun h ↦ hv₂ (h ▸ hx)⟩

private lemma bipartiteStarGraph_ncard_neighborSet_le {u v : V} {W₁ W₂ : Finset V} {k : ℕ}
    (huv : u ≠ v) (hu₁ : u ∉ W₁) (hu₂ : u ∉ W₂) (hv₁ : v ∉ W₁) (hv₂ : v ∉ W₂)
    (hWdisj : Disjoint W₁ W₂) (hW₁card : W₁.card ≤ k) (hW₂card : W₂.card ≤ k) (x : V) :
    ((SimpleGraph.fromEdgeSet ({e | ∃ w ∈ W₁, e = s(u, w)} ∪
        {e | ∃ w ∈ W₂, e = s(v, w)})).neighborSet x).ncard ≤ k := by
  let G : SimpleGraph V :=
    SimpleGraph.fromEdgeSet ({e | ∃ w ∈ W₁, e = s(u, w)} ∪ {e | ∃ w ∈ W₂, e = s(v, w)})
  have hGadj : ∀ a b : V,
      G.Adj a b ↔ (a = u ∧ b ∈ W₁) ∨ (b = u ∧ a ∈ W₁) ∨ (a = v ∧ b ∈ W₂) ∨ (b = v ∧ a ∈ W₂) :=
    fun _ _ ↦ bipartiteStarGraph_adj_iff hu₁ hv₂
  change (G.neighborSet x).ncard ≤ k
  by_cases hxu : x = u
  · have hset : G.neighborSet u = (W₁ : Set V) := by
      ext y
      simp only [mem_neighborSet, hGadj, Finset.mem_coe]
      constructor
      · rintro (⟨_, hy⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨_, h2⟩)
        · exact hy
        · exact absurd h2 hu₁
        · exact absurd h1 huv
        · exact absurd h2 hu₂
      · intro hy
        exact Or.inl ⟨trivial, hy⟩
    rw [hxu, hset, Set.ncard_coe_finset]
    exact hW₁card
  · by_cases hxv : x = v
    · have hset : G.neighborSet v = (W₂ : Set V) := by
        ext y
        simp only [mem_neighborSet, hGadj, Finset.mem_coe]
        constructor
        · rintro (⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, hy⟩ | ⟨_, h2⟩)
          · exact absurd h1 huv.symm
          · exact absurd h2 hv₁
          · exact hy
          · exact absurd h2 hv₂
        · intro hy
          exact Or.inr (Or.inr (Or.inl ⟨trivial, hy⟩))
      rw [hxv, hset, Set.ncard_coe_finset]
      exact hW₂card
    · by_cases hx₁ : x ∈ W₁
      · have hx₂ : x ∉ W₂ := Finset.disjoint_left.mp hWdisj hx₁
        have hset : G.neighborSet x = {u} := by
          ext y
          simp only [mem_neighborSet, hGadj, Set.mem_singleton_iff]
          constructor
          · rintro (⟨h1, _⟩ | ⟨rfl, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩)
            · exact absurd h1 hxu
            · rfl
            · exact absurd h1 hxv
            · exact absurd h2 hx₂
          · rintro rfl
            exact Or.inr (Or.inl ⟨rfl, hx₁⟩)
        rw [hset, Set.ncard_singleton]
        exact (Finset.card_pos.mpr ⟨x, hx₁⟩).trans_le hW₁card
      · by_cases hx₂ : x ∈ W₂
        · have hset : G.neighborSet x = {v} := by
            ext y
            simp only [mem_neighborSet, hGadj, Set.mem_singleton_iff]
            constructor
            · rintro (⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨rfl, _⟩)
              · exact absurd h1 hxu
              · exact absurd h2 hx₁
              · exact absurd h1 hxv
              · rfl
            · rintro rfl
              exact Or.inr (Or.inr (Or.inr ⟨rfl, hx₂⟩))
          rw [hset, Set.ncard_singleton]
          exact (Finset.card_pos.mpr ⟨x, hx₂⟩).trans_le hW₂card
        · have hset : G.neighborSet x = ∅ := by
            ext y
            simp only [mem_neighborSet, hGadj, Set.mem_empty_iff_false, iff_false]
            rintro (⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨_, h2⟩)
            · exact hxu h1
            · exact hx₁ h2
            · exact hxv h1
            · exact hx₂ h2
          rw [hset, Set.ncard_empty]
          exact Nat.zero_le _

/-- For `1 ≤ Δ`, if `𝒬` is a deterministic non-adaptive query scheme for graphs of maximum degree
at most `Δ`, then `queryDual 𝒬` is `(2, 2 * Δ - 2)`-cover-free. -/
theorem IsMisQueryScheme.isGenCoverFree_queryDual [Fintype V] [DecidableEq V] {Δ : ℕ}
    {𝒬 : Finset (Finset V)} (hΔ : 1 ≤ Δ) (h𝒬 : IsMisQueryScheme Δ 𝒬) :
    (queryDual 𝒬).IsGenCoverFree 2 (2 * Δ - 2) := by
  rw [isMisQueryScheme_def] at h𝒬
  by_contra hnot
  rw [Finset.isGenCoverFree_def] at hnot
  push Not at hnot
  obtain ⟨𝒜, h𝒜mem, h𝒜card, ℬ, hℬmem, hℬcard, hnocov⟩ := hnot
  obtain ⟨A₁, A₂, hA₁₂, rfl⟩ := Finset.card_eq_two.mp h𝒜card
  obtain ⟨u, hu_eq⟩ := mem_queryDual.mp (h𝒜mem A₁ (Finset.mem_insert_self _ _))
  obtain ⟨v, hv_eq⟩ := mem_queryDual.mp
    (h𝒜mem A₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  have huv : u ≠ v := fun h ↦ hA₁₂ (by rw [← hu_eq, ← hv_eq, h])
  have hℬ_pick : ∀ B ∈ ℬ, ∃ w : V, w ≠ u ∧ w ≠ v ∧ 𝒬.memSlice w = B := by
    intro B hB
    obtain ⟨w, hw_eq⟩ := mem_queryDual.mp (hℬmem B hB).1
    have hBnot := (hℬmem B hB).2
    refine ⟨w, fun hwu ↦ hBnot ?_, fun hwv ↦ hBnot ?_, hw_eq⟩
    · rw [← hw_eq, hwu, hu_eq]
      exact Finset.mem_insert_self _ _
    · rw [← hw_eq, hwv, hv_eq]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  let W : Finset V := ℬ.attach.image fun B ↦ (hℬ_pick B.1 B.2).choose
  have hW_card : W.card ≤ 2 * Δ - 2 :=
    (Finset.card_image_le.trans (by simp [Finset.card_attach])).trans hℬcard
  have huW : u ∉ W := by
    intro hu
    obtain ⟨⟨B, hB⟩, _, hEq⟩ := Finset.mem_image.mp hu
    exact (hℬ_pick B hB).choose_spec.1 hEq
  have hvW : v ∉ W := by
    intro hv
    obtain ⟨⟨B, hB⟩, _, hEq⟩ := Finset.mem_image.mp hv
    exact (hℬ_pick B hB).choose_spec.2.1 hEq
  have hℬ_in_W : ∀ B ∈ ℬ, ∃ w ∈ W, 𝒬.memSlice w = B := by
    intro B hB
    exact ⟨(hℬ_pick B hB).choose,
      Finset.mem_image.mpr ⟨⟨B, hB⟩, Finset.mem_attach _ _, rfl⟩,
      (hℬ_pick B hB).choose_spec.2.2⟩
  obtain ⟨W₁, W₂, hWdisj, hWunion, hW₁card, hW₂card⟩ :=
    exists_partition_le_of_le_two_mul (k := Δ - 1) (by omega : W.card ≤ 2 * (Δ - 1))
  have hW₁sub : W₁ ⊆ W := hWunion ▸ Finset.subset_union_left
  have hW₂sub : W₂ ⊆ W := hWunion ▸ Finset.subset_union_right
  have hu₁ : u ∉ W₁ := fun h ↦ huW (hW₁sub h)
  have hu₂ : u ∉ W₂ := fun h ↦ huW (hW₂sub h)
  have hv₁ : v ∉ W₁ := fun h ↦ hvW (hW₁sub h)
  have hv₂ : v ∉ W₂ := fun h ↦ hvW (hW₂sub h)
  let G : SimpleGraph V :=
    SimpleGraph.fromEdgeSet ({e | ∃ w ∈ W₁, e = s(u, w)} ∪ {e | ∃ w ∈ W₂, e = s(v, w)})
  let H : SimpleGraph V := G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
  have hGadj : ∀ x y : V,
      G.Adj x y ↔ (x = u ∧ y ∈ W₁) ∨ (y = u ∧ x ∈ W₁) ∨ (x = v ∧ y ∈ W₂) ∨ (y = v ∧ x ∈ W₂) :=
    fun _ _ ↦ bipartiteStarGraph_adj_iff hu₁ hv₂
  have hG_deg : ∀ x : V, (G.neighborSet x).ncard ≤ Δ - 1 :=
    bipartiteStarGraph_ncard_neighborSet_le huv hu₁ hu₂ hv₁ hv₂ hWdisj hW₁card hW₂card
  have hG_bound : ∀ x : V, (G.neighborSet x).ncard ≤ Δ := fun x ↦
    (hG_deg x).trans (Nat.sub_le Δ 1)
  have hH_bound : ∀ x : V, (H.neighborSet x).ncard ≤ Δ := by
    intro x
    have hsub : H.neighborSet x ⊆
        if x = u then insert v (G.neighborSet u)
        else if x = v then insert u (G.neighborSet v)
        else G.neighborSet x := by
      intro y hy
      rw [mem_neighborSet] at hy
      rcases hy with hyG | hyE
      · split_ifs with hxu hxv
        · subst hxu; exact Set.mem_insert_of_mem _ hyG
        · subst hxv; exact Set.mem_insert_of_mem _ hyG
        · exact hyG
      · rw [fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hyE
        rcases hyE.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp
        · simp [huv.symm]
    have hle := Set.ncard_le_ncard hsub
    split_ifs at hle with hxu hxv
    · exact (hle.trans (Set.ncard_insert_le _ _)).trans (by have := hG_deg u; omega)
    · exact (hle.trans (Set.ncard_insert_le _ _)).trans (by have := hG_deg v; omega)
    · exact (hle.trans (hG_deg x)).trans (Nat.sub_le Δ 1)
  have hGH : G ≠ H := by
    intro heq
    have hHuv : H.Adj u v := by
      right
      rw [fromEdgeSet_adj, Set.mem_singleton_iff]
      exact ⟨rfl, huv⟩
    rw [← heq, hGadj] at hHuv
    rcases hHuv with ⟨_, hv⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hu⟩
    · exact hv₁ hv
    · exact huv.symm h
    · exact huv h
    · exact hu₂ hu
  obtain ⟨Q, hQ, hsep⟩ := h𝒬 hG_bound hH_bound hGH
  let I₀ : Finset V := (Q.erase u).erase v
  have hI₀_sub : I₀ ⊆ Q := (Finset.erase_subset v _).trans (Finset.erase_subset u Q)
  have hI₀_indep : G.IsIndepSet (I₀ : Set V) := by
    intro a ha b hb _ hadj
    rw [Finset.mem_coe, Finset.mem_erase, Finset.mem_erase] at ha hb
    rw [hGadj] at hadj
    rcases hadj with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact ha.2.1 rfl
    · exact hb.2.1 rfl
    · exact ha.1 rfl
    · exact hb.1 rfl
  obtain ⟨I, hI₀I, hIG⟩ := exists_isMaximalIndepOn_superset hI₀_sub hI₀_indep
  refine hsep I ⟨hIG, ?_⟩
  rw [isMaximalIndepOn_finset_iff] at hIG ⊢
  refine ⟨hIG.1, fun a ha b hb hab hadj ↦ ?_, fun x hxQ hxI ↦ ?_⟩
  · rcases hadj with hadjG | hadjE
    · exact hIG.2.1 ha hb hab hadjG
    · rw [fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hadjE
      have huI : u ∈ I := by
        rcases hadjE.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ha
        · exact hb
      have hvI : v ∈ I := by
        rcases hadjE.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hb
        · exact ha
      have huQ : u ∈ Q := hIG.1 huI
      have hvQ : v ∈ Q := hIG.1 hvI
      have hcovA : ∀ A ∈ ({A₁, A₂} : Finset (Finset (Finset V))), Q ∈ A := by
        intro A hA
        rcases Finset.mem_insert.mp hA with rfl | hA'
        · rw [← hu_eq]; exact Finset.mem_memSlice.mpr ⟨hQ, huQ⟩
        · rw [Finset.mem_singleton.mp hA', ← hv_eq]; exact Finset.mem_memSlice.mpr ⟨hQ, hvQ⟩
      obtain ⟨B, hB, hQB⟩ := hnocov Q hcovA
      obtain ⟨w, hwW, hwB⟩ := hℬ_in_W B hB
      have hwQ : w ∈ Q := (Finset.mem_memSlice.mp (hwB ▸ hQB)).2
      have hwu : w ≠ u := fun h ↦ huW (h ▸ hwW)
      have hwv : w ≠ v := fun h ↦ hvW (h ▸ hwW)
      have hwI : w ∈ I := hI₀I (Finset.mem_erase.mpr ⟨hwv, Finset.mem_erase.mpr ⟨hwu, hwQ⟩⟩)
      rw [← hWunion, Finset.mem_union] at hwW
      rcases hwW with hw₁ | hw₂
      · exact hIG.2.1 huI hwI hwu.symm ((hGadj u w).mpr (Or.inl ⟨rfl, hw₁⟩))
      · exact hIG.2.1 hvI hwI hwv.symm ((hGadj v w).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, hw₂⟩))))
  · obtain ⟨y, hyI, hyx⟩ := hIG.2.2 x hxQ hxI
    exact ⟨y, hyI, Or.inl hyx⟩

end CoverFreeNecessity

/-! ### 3. Cover-Free Dual Sufficiency (Repaired) -/

section CoverFreeSufficiency

private lemma isMisQueryScheme_pair_witness {V : Type*} {Δ : ℕ} {𝒬 : Finset (Finset V)}
    (h𝒬 : ∀ ⦃u v : V⦄, u ≠ v → ∀ W : Finset V, u ∉ W → v ∉ W → W.card ≤ 2 * Δ →
      ∃ Q ∈ 𝒬, u ∈ Q ∧ v ∈ Q ∧ ∀ w ∈ W, w ∉ Q)
    {G H : SimpleGraph V}
    (hH : ∀ v : V, (H.neighborSet v).ncard ≤ Δ)
    {u v : V} (huv : u ≠ v) (hGuv : G.Adj u v) (hHuv : ¬ H.Adj u v) :
    ∃ Q ∈ 𝒬, ∀ I : Finset V,
      ¬ (IsMaximalIndepOn G (Q : Set V) (I : Set V) ∧
        IsMaximalIndepOn H (Q : Set V) (I : Set V)) := by
  classical
  have hfinV : Finite V := by
    have huniv : (Set.univ : Set V) ⊆ (𝒬.biUnion id : Set V) := by
      intro x _
      by_cases hxu : x = u
      · subst hxu
        obtain ⟨Q, hQ, hxQ, _⟩ := h𝒬 huv ∅ (Finset.notMem_empty _) (Finset.notMem_empty _)
          (Nat.zero_le _)
        exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨Q, hQ, hxQ⟩)
      · obtain ⟨Q, hQ, hxQ, _⟩ := h𝒬 hxu ∅ (Finset.notMem_empty _) (Finset.notMem_empty _)
          (Nat.zero_le _)
        exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨Q, hQ, hxQ⟩)
    exact Set.finite_univ_iff.mp ((𝒬.biUnion id).finite_toSet.subset huniv)
  have _ : Fintype V := Fintype.ofFinite V
  let W : Finset V := H.neighborFinset u ∪ H.neighborFinset v
  have huW : u ∉ W := by
    simp only [W, Finset.mem_union, mem_neighborFinset, not_or]
    exact ⟨H.loopless.irrefl u, fun hvu ↦ hHuv hvu.symm⟩
  have hvW : v ∉ W := by
    simp only [W, Finset.mem_union, mem_neighborFinset, not_or]
    exact ⟨hHuv, H.loopless.irrefl v⟩
  have hWcard : W.card ≤ 2 * Δ := by
    calc
      W.card ≤ (H.neighborFinset u).card + (H.neighborFinset v).card := Finset.card_union_le _ _
      _ = (H.neighborSet u).ncard + (H.neighborSet v).ncard := by simp [ncard_neighborSet]
      _ ≤ Δ + Δ := Nat.add_le_add (hH u) (hH v)
      _ = 2 * Δ := (Nat.two_mul Δ).symm
  obtain ⟨Q, hQ, huQ, hvQ, hWout⟩ := h𝒬 huv W huW hvW hWcard
  refine ⟨Q, hQ, fun I ⟨hIG, hIH⟩ ↦ ?_⟩
  rw [isMaximalIndepOn_finset_iff] at hIG hIH
  have huI : u ∈ I := by
    by_contra huI'
    obtain ⟨w, hwI, hwu⟩ := hIH.2.2 u huQ huI'
    have hwW : w ∈ W := Finset.mem_union.mpr (Or.inl ((H.mem_neighborFinset u w).mpr hwu.symm))
    exact hWout w hwW (hIH.1 hwI)
  have hvI : v ∈ I := by
    by_contra hvI'
    obtain ⟨w, hwI, hwv⟩ := hIH.2.2 v hvQ hvI'
    have hwW : w ∈ W := Finset.mem_union.mpr (Or.inr ((H.mem_neighborFinset v w).mpr hwv.symm))
    exact hWout w hwW (hIH.1 hwI)
  exact hIG.2.1 huI hvI huv hGuv

/-- If every pair `u ≠ v` and outside set `W` of size at most `2 * Δ` is separated by some query
`Q ∈ 𝒬` containing `u, v` and disjoint from `W`, then `𝒬` is a query scheme for maximum degree
`Δ`. -/
theorem isMisQueryScheme_of_forall_memSlice {V : Type*} {Δ : ℕ} {𝒬 : Finset (Finset V)}
    (h𝒬 : ∀ ⦃u v : V⦄, u ≠ v → ∀ W : Finset V, u ∉ W → v ∉ W → W.card ≤ 2 * Δ →
      ∃ Q ∈ 𝒬, u ∈ Q ∧ v ∈ Q ∧ ∀ w ∈ W, w ∉ Q) :
    IsMisQueryScheme Δ 𝒬 := by
  rw [isMisQueryScheme_def]
  intro G H hG hH hne
  have hex : ∃ u v : V, u ≠ v ∧ ¬ (G.Adj u v ↔ H.Adj u v) := by
    by_contra hno
    push Not at hno
    apply hne
    ext u v
    by_cases huv : u = v
    · subst huv; simp
    · exact hno u v huv
  obtain ⟨u, v, huv, hadj⟩ := hex
  by_cases hGuv : G.Adj u v
  · have hHuv : ¬ H.Adj u v := fun h ↦ hadj (iff_of_true hGuv h)
    exact isMisQueryScheme_pair_witness h𝒬 hH huv hGuv hHuv
  · have hHuv : H.Adj u v := by
      by_contra hHno
      exact hadj (iff_of_false hGuv hHno)
    obtain ⟨Q, hQ, hsep⟩ := isMisQueryScheme_pair_witness h𝒬 hG huv hHuv hGuv
    exact ⟨Q, hQ, fun I ⟨hIG, hIH⟩ ↦ hsep I ⟨hIH, hIG⟩⟩

/-- If vertex slices `v ↦ 𝒬.memSlice v` are injective and `queryDual 𝒬` is
`(2, 2 * Δ)`-cover-free, then `𝒬` is a query scheme for maximum degree `Δ`. -/
theorem isMisQueryScheme_of_isGenCoverFree_queryDual {V : Type*} [Fintype V] [DecidableEq V]
    {Δ : ℕ} {𝒬 : Finset (Finset V)}
    (hinj : Function.Injective fun v : V ↦ 𝒬.memSlice v)
    (hcf : (queryDual 𝒬).IsGenCoverFree 2 (2 * Δ)) :
    IsMisQueryScheme Δ 𝒬 := by
  refine isMisQueryScheme_of_forall_memSlice fun u v huv W huW hvW hWcard ↦ ?_
  let 𝒜 : Finset (Finset (Finset V)) := {𝒬.memSlice u, 𝒬.memSlice v}
  have h𝒜_ne : 𝒬.memSlice u ≠ 𝒬.memSlice v := fun h ↦ huv (hinj h)
  have h𝒜_mem : ∀ A ∈ 𝒜, A ∈ queryDual 𝒬 := fun A hA ↦ by
    rcases Finset.mem_insert.mp hA with rfl | hA'
    · exact mem_queryDual.mpr ⟨u, rfl⟩
    · rw [Finset.mem_singleton.mp hA']; exact mem_queryDual.mpr ⟨v, rfl⟩
  have h𝒜_card : 𝒜.card = 2 := Finset.card_pair h𝒜_ne
  let ℬ : Finset (Finset (Finset V)) := W.image fun w ↦ 𝒬.memSlice w
  have hℬ_mem : ∀ B ∈ ℬ, B ∈ queryDual 𝒬 ∧ B ∉ 𝒜 := fun B hB ↦ by
    obtain ⟨w, hwW, rfl⟩ := Finset.mem_image.mp hB
    refine ⟨mem_queryDual.mpr ⟨w, rfl⟩, fun hBA ↦ ?_⟩
    rcases Finset.mem_insert.mp hBA with hwu | hBA'
    · exact huW (hinj hwu ▸ hwW)
    · exact hvW (hinj (Finset.mem_singleton.mp hBA') ▸ hwW)
  have hℬ_card : ℬ.card ≤ 2 * Δ := Finset.card_image_le.trans hWcard
  obtain ⟨Q, hQA, hQB⟩ :=
    (Finset.isGenCoverFree_def 2 (2 * Δ) (queryDual 𝒬)).mp hcf 𝒜 h𝒜_mem h𝒜_card ℬ hℬ_mem hℬ_card
  have hQu : Q ∈ 𝒬.memSlice u := hQA (𝒬.memSlice u) (Finset.mem_insert_self _ _)
  have hQv : Q ∈ 𝒬.memSlice v :=
    hQA (𝒬.memSlice v) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  rw [Finset.mem_memSlice] at hQu hQv
  refine ⟨Q, hQu.1, hQu.2, hQv.2, fun w hwW hwQ ↦ ?_⟩
  exact hQB (𝒬.memSlice w) (Finset.mem_image_of_mem _ hwW)
    (Finset.mem_memSlice.mpr ⟨hQu.1, hwQ⟩)

/-- Cardinality-equality variant of `isMisQueryScheme_of_isGenCoverFree_queryDual`: if
`(queryDual 𝒬).card = Fintype.card V` and `(queryDual 𝒬).IsGenCoverFree 2 (2 * Δ)`, then
`IsMisQueryScheme Δ 𝒬`. -/
theorem isMisQueryScheme_of_card_queryDual_eq {V : Type*} [Fintype V] [DecidableEq V]
    {Δ : ℕ} {𝒬 : Finset (Finset V)}
    (hcard : (queryDual 𝒬).card = Fintype.card V)
    (hcf : (queryDual 𝒬).IsGenCoverFree 2 (2 * Δ)) :
    IsMisQueryScheme Δ 𝒬 :=
  isMisQueryScheme_of_isGenCoverFree_queryDual
    ((card_queryDual_eq_iff_injective 𝒬).mp hcard) hcf

end CoverFreeSufficiency

end Papers.arxiv_2404_03472
