module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vadim E. Levit, Eugen Mandrescu, "On corona
   of Konig-Egervary graphs", arXiv:2411.12863, https://arxiv.org/abs/2411.12863. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.ExtremalGraphTheory.TriangleLinkGraph
public import PaperLib.Combinatorics.FailedZeroForcing.Products
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Papers.arxiv_2411_12863.Defs

/-!
# Generalized Frucht–Harary Corona Structure and Invariants

This module formalizes the generalized Frucht–Harary family corona `familyCorona`, the
single-vertex corona (cone graph) `coneGraph`, clique coronas `IsCliqueCorona`, connectivity /
bipartiteness / tree characterizations of family coronas, the independence and matching number
formulas of Levit and Mandrescu (`arXiv:2411.12863`), and the 14-vertex Figure 2 clique-corona
example `fig2G`, under standard Lean axioms.

## Main declarations

- **Family corona**: `Papers.arxiv_2411_12863.familyCorona`, `familyCorona_def`, adjacency lemmas
  `familyCorona_adj_inl_inl`, `familyCorona_adj_inl_inr`, `familyCorona_adj_inr_inl`,
  `familyCorona_adj_inr_inr_same`, `familyCorona_adj_inr_inr`,
  `instDecidableRelFamilyCoronaAdj`, `familyCoronaBaseEmbedding`, `familyCoronaFiberEmbedding`,
  `familyCoronaCongrIso`, `card_familyCorona_verts`, `familyCoronaConstIso`, and
  `IsCliqueCorona`.
- **Single-vertex corona (cone)**: `coneGraph`, `coneGraph_def`, adjacency lemmas,
  `instDecidableRelConeGraphAdj`, `coneGraphFiberEmbedding`, `coneGraphIsoFamilyCorona`,
  `coneGraphIsoCorona`, `familyCoronaConeEmbedding`, `indepNum_coneGraph`,
  `indepNum_coneGraph_of_nonempty`, `maxMatchingSize_coneGraph_eq_or_succ`,
  `maxMatchingSize_coneGraph_eq_iff`, `maxMatchingSize_coneGraph_of_lt`, and `coronaPerfectSet`.
- **Independence and matching numbers of family coronas**: `indepNum_familyCorona`,
  `maxMatchingSize_familyCorona`, `sum_maxMatchingSize_coneGraph`,
  `sum_maxMatchingSize_coneGraph_eq_add_card_filter`, `sum_maxMatchingSize_coneGraph_eq_add_sub`,
  `indepNum_corona`.
- **Structural characterizations**: `familyCorona_connected_iff`, `familyCorona_isBipartite_iff`,
  `familyCorona_isAcyclic_iff`, `familyCorona_isTree_iff`.
- **Figure 2 example**: `fig2Base`, `fig2Card`, `fig2Fibers`, `fig2G`, `card_fig2G_verts`,
  `indepNum_fig2G`, `maxMatchingSize_fig2G`, `indepNum_add_maxMatchingSize_fig2G`,
  `indepNum_add_maxMatchingSize_fig2G_lt`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2411.12863`):
- Section 1 (corona definitions, connectivity remark, clique corona, Figure 2 `\label{fig12}`, and
  single-vertex corona `v \circ X`): `familyCorona`, `familyCoronaConstIso`,
  `familyCorona_connected_iff`, `IsCliqueCorona`, `fig2G`, `coneGraph`.
- Section 2, Theorem 2.1: `indepNum_familyCorona`,
  `maxMatchingSize_familyCorona`, `sum_maxMatchingSize_coneGraph`.
- Section 2 (bipartite and tree characterizations): `familyCorona_isBipartite_iff`,
  `familyCorona_isAcyclic_iff`, `familyCorona_isTree_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_12863

open SimpleGraph

/-! ### 1. Private Combinatorial Helpers -/

section Helpers

private lemma isIndepSet_map_embedding {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) {s : Set V} (hs : G.IsIndepSet s) : H.IsIndepSet (f '' s) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne hadj
  exact hs ha hb (fun hab ↦ hne (congrArg f hab)) (f.map_adj_iff.mp hadj)

/-- Image of a matching set under a graph embedding is a matching set. -/
lemma isMatchingSet_map_embedding {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) {M : Finset (Sym2 V)} (hM : G.IsMatchingSet (M : Set (Sym2 V))) :
    H.IsMatchingSet ((M.map f.toEmbedding.sym2Map : Finset (Sym2 W)) : Set (Sym2 W)) := by
  refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ ?_⟩
  · rcases Finset.mem_map.mp (Finset.mem_coe.mp he) with ⟨e', he', rfl⟩
    exact f.map_mem_edgeSet_iff.mpr (hM.1 he')
  · rcases Finset.mem_map.mp (Finset.mem_coe.mp he₁) with ⟨a₁, ha₁, rfl⟩
    rcases Finset.mem_map.mp (Finset.mem_coe.mp he₂) with ⟨a₂, ha₂, rfl⟩
    have ha : a₁ ≠ a₂ := fun h ↦ hne (congrArg f.toEmbedding.sym2Map h)
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    rcases Sym2.mem_map.mp hz₁ with ⟨v₁, hv₁, rfl⟩
    rcases Sym2.mem_map.mp hz₂ with ⟨v₂, hv₂, heq⟩
    exact Set.disjoint_left.mp (hM.2 ha₁ ha₂ ha) hv₁ (f.injective heq ▸ hv₂)

private lemma maxMatchingSize_le_of_embedding {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H) :
    G.maxMatchingSize ≤ H.maxMatchingSize := by
  obtain ⟨M, hM, hcard⟩ := G.exists_isMatchingSet_card_eq_maxMatchingSize
  rw [← hcard, ← Finset.card_map f.toEmbedding.sym2Map]
  exact (isMatchingSet_map_embedding f hM).card_le_maxMatchingSize

private lemma card_le_maxMatchingSize_of_embedding_subset {V W : Type*} [Fintype V]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H) {M : Finset (Sym2 W)}
    (hM : H.IsMatchingSet (M : Set (Sym2 W)))
    (hrange : ∀ e ∈ M, ∀ z ∈ e, z ∈ Set.range f) : M.card ≤ G.maxMatchingSize := by
  classical
  let M' : Finset (Sym2 V) := Finset.univ.filter fun e : Sym2 V ↦ Sym2.map f.toEmbedding e ∈ M
  have hM' : G.IsMatchingSet (M' : Set (Sym2 V)) := by
    refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ ?_⟩
    · induction e using Sym2.ind with | _ a b =>
      exact f.map_adj_iff.mp (hM.1 (Finset.mem_filter.mp he).2)
    · have hne' : Sym2.map f.toEmbedding e₁ ≠ Sym2.map f.toEmbedding e₂ :=
        fun h ↦ hne (Sym2.map.injective f.toEmbedding.injective h)
      have hdisj := Set.disjoint_left.mp
        (hM.2 (Finset.mem_filter.mp he₁).2 (Finset.mem_filter.mp he₂).2 hne')
      dsimp only
      rw [Set.disjoint_left]
      exact fun x hx₁ hx₂ ↦
        hdisj (Sym2.mem_map.mpr ⟨x, hx₁, rfl⟩) (Sym2.mem_map.mpr ⟨x, hx₂, rfl⟩)
  have himg : M'.image (Sym2.map f.toEmbedding) = M := by
    ext e
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, M']
    refine ⟨fun ⟨_, he₀, h⟩ ↦ h ▸ he₀, fun heM ↦ ?_⟩
    induction e using Sym2.ind with | _ x y =>
    obtain ⟨a, ha⟩ := hrange s(x, y) heM x (Sym2.mem_mk_left _ _)
    obtain ⟨b, hb⟩ := hrange s(x, y) heM y (Sym2.mem_mk_right _ _)
    have hsym : Sym2.map f.toEmbedding s(a, b) = s(x, y) := by simp [ha, hb]
    exact ⟨s(a, b), hsym.symm ▸ heM, hsym⟩
  rw [← himg, Finset.card_image_of_injective _ (Sym2.map.injective f.toEmbedding.injective)]
  exact hM'.card_le_maxMatchingSize

private lemma card_le_one_add_card_filter_notMem_of_isMatchingSet {V : Type*}
    {G : SimpleGraph V} {M : Finset (Sym2 V)} (hM : G.IsMatchingSet (M : Set (Sym2 V))) (v : V)
    [DecidablePred fun e : Sym2 V ↦ v ∈ e] :
    M.card ≤ 1 + (M.filter fun e ↦ v ∉ e).card := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := M) (p := fun e : Sym2 V ↦ v ∈ e)
  have hle : (M.filter fun e ↦ v ∈ e).card ≤ 1 := Finset.card_le_one.mpr fun e₁ he₁ e₂ he₂ ↦
    hM.eq_of_mem (Finset.mem_filter.mp he₁).1 (Finset.mem_filter.mp he₂).1
      (Finset.mem_filter.mp he₁).2 (Finset.mem_filter.mp he₂).2
  omega

private lemma disjoint_of_disjoint_edgeMatchingVerts {V : Type*} [DecidableEq V]
    {M₁ M₂ : Finset (Sym2 V)} (h : Disjoint (edgeMatchingVerts M₁) (edgeMatchingVerts M₂)) :
    Disjoint M₁ M₂ := Finset.disjoint_left.mpr fun e he₁ he₂ ↦ by
  induction e using Sym2.ind with | _ a b =>
  exact Finset.disjoint_left.mp h
    (mem_edgeMatchingVerts_iff.mpr ⟨s(a, b), he₁, Sym2.mem_mk_left a b⟩)
    (mem_edgeMatchingVerts_iff.mpr ⟨s(a, b), he₂, Sym2.mem_mk_left a b⟩)

/-- Union of two matching sets with disjoint vertex sets is a matching set. -/
lemma isMatchingSet_union_of_disjoint_verts {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {M₁ M₂ : Finset (Sym2 V)}
    (hM₁ : G.IsMatchingSet (M₁ : Set (Sym2 V))) (hM₂ : G.IsMatchingSet (M₂ : Set (Sym2 V)))
    (hdisj : Disjoint (edgeMatchingVerts M₁) (edgeMatchingVerts M₂)) :
    G.IsMatchingSet ((M₁ ∪ M₂ : Finset (Sym2 V)) : Set (Sym2 V)) := by
  refine ⟨fun e he ↦ (Finset.mem_union.mp he).elim (fun h ↦ hM₁.1 h) (fun h ↦ hM₂.1 h), ?_⟩
  intro e₁ he₁ e₂ he₂ hne
  rcases Finset.mem_union.mp he₁ with h1 | h2 <;> rcases Finset.mem_union.mp he₂ with h1' | h2'
  · exact hM₁.2 h1 h1' hne
  · exact Set.disjoint_left.mpr fun v hv₁ hv₂ ↦ Finset.disjoint_left.mp hdisj
      (mem_edgeMatchingVerts_iff.mpr ⟨e₁, h1, hv₁⟩) (mem_edgeMatchingVerts_iff.mpr ⟨e₂, h2', hv₂⟩)
  · exact Set.disjoint_left.mpr fun v hv₁ hv₂ ↦ Finset.disjoint_left.mp hdisj
      (mem_edgeMatchingVerts_iff.mpr ⟨e₂, h1', hv₂⟩) (mem_edgeMatchingVerts_iff.mpr ⟨e₁, h2, hv₁⟩)
  · exact hM₂.2 h2 h2' hne

/-- Finite union of matching sets with pairwise disjoint vertex sets is a matching set. -/
lemma isMatchingSet_biUnion {ι V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (S : Finset ι) (N : ι → Finset (Sym2 V))
    (hN : ∀ i ∈ S, G.IsMatchingSet (N i : Set (Sym2 V)))
    (hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      Disjoint (edgeMatchingVerts (N i)) (edgeMatchingVerts (N j))) :
    G.IsMatchingSet ((S.biUnion N : Finset (Sym2 V)) : Set (Sym2 V)) := by
  refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ ?_⟩
  · rcases Finset.mem_biUnion.mp he with ⟨i, hi, hei⟩
    exact (hN i hi).1 hei
  · rcases Finset.mem_biUnion.mp he₁ with ⟨i, hi, hei₁⟩
    rcases Finset.mem_biUnion.mp he₂ with ⟨j, hj, hei₂⟩
    by_cases hij : i = j
    · subst hij; exact (hN i hi).2 hei₁ hei₂ hne
    · exact Set.disjoint_left.mpr fun v hv₁ hv₂ ↦
        Finset.disjoint_left.mp (hdisj i hi j hj hij)
          (mem_edgeMatchingVerts_iff.mpr ⟨e₁, hei₁, hv₁⟩)
          (mem_edgeMatchingVerts_iff.mpr ⟨e₂, hei₂, hv₂⟩)

/-- Maximum matching size of an edgeless finite graph is `0`. -/
lemma maxMatchingSize_bot {V : Type*} [Fintype V] :
    (⊥ : SimpleGraph V).maxMatchingSize = 0 := by
  rw [← Nat.le_zero, maxMatchingSize_le_iff]
  intro M hM
  have hM0 : M = ∅ := Finset.coe_eq_empty.mp (Set.subset_empty_iff.mp (by simpa using hM.1))
  simp [hM0]

end Helpers

/-! ### 2. Generalized Frucht–Harary Family Corona -/

section FamilyCorona

variable {V V' U : Type*} {W : V → Type*} {W' : V' → Type*}

/-- The generalized Frucht–Harary **family corona** of a base graph `H` on `V` and an indexed
family of graphs `X v` on `W v`: vertex set `V ⊕ Σ v : V, W v`, retaining `H` on the base,
each fiber `X v` on `{v} × W v`, and joining every base vertex `Sum.inl v` to every vertex in
fiber `v`. -/
def familyCorona (H : SimpleGraph V) (X : ∀ v, SimpleGraph (W v)) :
    SimpleGraph (V ⊕ Σ v : V, W v) where
  Adj
    | .inl u, .inl v => H.Adj u v
    | .inl u, .inr ⟨v, _⟩ => u = v
    | .inr ⟨u, _⟩, .inl v => u = v
    | .inr ⟨u, w₁⟩, .inr ⟨v, w₂⟩ => ∃ h : u = v, (X v).Adj (h ▸ w₁) w₂
  symm.symm
    | .inl _, .inl _ => H.adj_symm
    | .inl _, .inr ⟨_, _⟩ => Eq.symm
    | .inr ⟨_, _⟩, .inl _ => Eq.symm
    | .inr ⟨_, _⟩, .inr ⟨_, _⟩ => fun ⟨h, hadj⟩ ↦ by subst h; exact ⟨rfl, (X _).adj_symm hadj⟩
  loopless.irrefl
    | .inl u => H.loopless.irrefl u
    | .inr ⟨v, w⟩ => fun ⟨_, hadj⟩ ↦ by simp at hadj

/-- Definitional unfolding of adjacency in `familyCorona`. -/
lemma familyCorona_def (H : SimpleGraph V) (X : ∀ v, SimpleGraph (W v)) :
    (familyCorona H X).Adj = fun x y ↦ match x, y with
      | .inl u, .inl v => H.Adj u v
      | .inl u, .inr ⟨v, _⟩ => u = v
      | .inr ⟨u, _⟩, .inl v => u = v
      | .inr ⟨u, w₁⟩, .inr ⟨v, w₂⟩ => ∃ h : u = v, (X v).Adj (h ▸ w₁) w₂ := rfl

@[simp, grind =]
lemma familyCorona_adj_inl_inl {H : SimpleGraph V} {X : ∀ v, SimpleGraph (W v)} {u v : V} :
    (familyCorona H X).Adj (.inl u) (.inl v) ↔ H.Adj u v := Iff.rfl

@[simp, grind =]
lemma familyCorona_adj_inl_inr {H : SimpleGraph V} {X : ∀ v, SimpleGraph (W v)} {u : V}
    {p : Σ v : V, W v} :
    (familyCorona H X).Adj (.inl u) (.inr p) ↔ u = p.1 := by cases p; rfl

@[simp, grind =]
lemma familyCorona_adj_inr_inl {H : SimpleGraph V} {X : ∀ v, SimpleGraph (W v)}
    {p : Σ v : V, W v} {v : V} :
    (familyCorona H X).Adj (.inr p) (.inl v) ↔ p.1 = v := by cases p; rfl

@[simp, grind =]
lemma familyCorona_adj_inr_inr_same {H : SimpleGraph V} {X : ∀ v, SimpleGraph (W v)}
    {v : V} {w₁ w₂ : W v} :
    (familyCorona H X).Adj (.inr ⟨v, w₁⟩) (.inr ⟨v, w₂⟩) ↔ (X v).Adj w₁ w₂ :=
  ⟨fun ⟨_, hadj⟩ ↦ by simpa using hadj, fun hadj ↦ ⟨rfl, hadj⟩⟩

@[grind =]
lemma familyCorona_adj_inr_inr {H : SimpleGraph V} {X : ∀ v, SimpleGraph (W v)}
    {p q : Σ v : V, W v} :
    (familyCorona H X).Adj (.inr p) (.inr q) ↔
      ∃ h : p.1 = q.1, (X q.1).Adj (h ▸ p.2) q.2 := by cases p; cases q; rfl

/-- Adjacency in `familyCorona H X` is decidable when equality on `V` and component adjacencies
are decidable. -/
instance instDecidableRelFamilyCoronaAdj (H : SimpleGraph V) (X : ∀ v, SimpleGraph (W v))
    [DecidableEq V] [DecidableRel H.Adj] [∀ v, DecidableRel (X v).Adj] :
    DecidableRel (familyCorona H X).Adj
  | .inl u, .inl v => ‹DecidableRel H.Adj› u v
  | .inl u, .inr ⟨v, _⟩ => ‹DecidableEq V› u v
  | .inr ⟨u, _⟩, .inl v => ‹DecidableEq V› u v
  | .inr ⟨u, w₁⟩, .inr ⟨v, w₂⟩ =>
    if h : u = v then
      decidable_of_iff ((X v).Adj (h ▸ w₁) w₂) ⟨fun hadj ↦ ⟨h, hadj⟩, fun ⟨_, hadj⟩ ↦ hadj⟩
    else isFalse fun ⟨h', _⟩ ↦ h h'

/-- Canonical induced embedding of the base graph `H` into `familyCorona H X`. -/
def familyCoronaBaseEmbedding (H : SimpleGraph V) (X : ∀ v, SimpleGraph (W v)) :
    H ↪g familyCorona H X where
  toFun := Sum.inl
  inj' := Sum.inl_injective
  map_rel_iff' := Iff.rfl

@[simp]
lemma familyCoronaBaseEmbedding_apply (H : SimpleGraph V) (X : ∀ v, SimpleGraph (W v)) (v : V) :
    familyCoronaBaseEmbedding H X v = .inl v := rfl

/-- Canonical induced embedding of the fiber graph `X v` at vertex `v` into `familyCorona H X`. -/
def familyCoronaFiberEmbedding (H : SimpleGraph V) (X : ∀ v, SimpleGraph (W v)) (v : V) :
    X v ↪g familyCorona H X where
  toFun w := .inr ⟨v, w⟩
  inj' := by
    intro w₁ w₂ h
    simpa using Sum.inr.inj h
  map_rel_iff' := by
    intro w₁ w₂
    simp

@[simp]
lemma familyCoronaFiberEmbedding_apply (H : SimpleGraph V) (X : ∀ v, SimpleGraph (W v))
    (v : V) (w : W v) : familyCoronaFiberEmbedding H X v w = .inr ⟨v, w⟩ := rfl

/-- Congruence isomorphism `familyCorona H X ≃g familyCorona H' X'` induced by base and fiber
isomorphisms. -/
def familyCoronaCongrIso {H : SimpleGraph V} {H' : SimpleGraph V'}
    {X : ∀ v, SimpleGraph (W v)} {X' : ∀ v', SimpleGraph (W' v')}
    (eH : H ≃g H') (eX : ∀ v, X v ≃g X' (eH v)) :
    familyCorona H X ≃g familyCorona H' X' where
  toEquiv := eH.toEquiv.sumCongr (eH.toEquiv.sigmaCongr fun v ↦ (eX v).toEquiv)
  map_rel_iff' := by
    intro x y
    rcases x with u | ⟨u, w₁⟩ <;> rcases y with v | ⟨v, w₂⟩
    · simp [eH.map_adj_iff]
    · simp [Equiv.sigmaCongr, eH.injective.eq_iff]
    · simp [Equiv.sigmaCongr, eH.injective.eq_iff]
    · dsimp [Equiv.sigmaCongr]
      by_cases huv : u = v
      · subst huv; simp [(eX u).map_adj_iff]
      · simp [familyCorona_adj_inr_inr, huv, eH.injective.ne huv]

@[simp]
lemma familyCoronaCongrIso_apply_inl {H : SimpleGraph V} {H' : SimpleGraph V'}
    {X : ∀ v, SimpleGraph (W v)} {X' : ∀ v', SimpleGraph (W' v')}
    (eH : H ≃g H') (eX : ∀ v, X v ≃g X' (eH v)) (u : V) :
    familyCoronaCongrIso eH eX (.inl u) = .inl (eH u) := rfl

@[simp]
lemma familyCoronaCongrIso_apply_inr {H : SimpleGraph V} {H' : SimpleGraph V'}
    {X : ∀ v, SimpleGraph (W v)} {X' : ∀ v', SimpleGraph (W' v')}
    (eH : H ≃g H') (eX : ∀ v, X v ≃g X' (eH v)) (v : V) (w : W v) :
    familyCoronaCongrIso eH eX (.inr ⟨v, w⟩) = .inr ⟨eH v, eX v w⟩ := rfl

@[simp]
lemma familyCoronaCongrIso_symm_apply_inl {H : SimpleGraph V} {H' : SimpleGraph V'}
    {X : ∀ v, SimpleGraph (W v)} {X' : ∀ v', SimpleGraph (W' v')}
    (eH : H ≃g H') (eX : ∀ v, X v ≃g X' (eH v)) (u' : V') :
    (familyCoronaCongrIso eH eX).symm (.inl u') = .inl (eH.symm u') := rfl

/-- Number of vertices of the family corona `familyCorona H X`. -/
theorem card_familyCorona_verts [Fintype V] [∀ v, Fintype (W v)] :
    Fintype.card (V ⊕ Σ v : V, W v) = Fintype.card V + ∑ v : V, Fintype.card (W v) := by
  rw [Fintype.card_sum, Fintype.card_sigma]

/-- Canonical graph isomorphism between the constant family corona `familyCorona H (fun _ ↦ X)`
and `SimpleGraph.corona H X`. -/
def familyCoronaConstIso (H : SimpleGraph V) (X : SimpleGraph U) :
    familyCorona H (fun _ ↦ X) ≃g H.corona X where
  toEquiv := Equiv.refl V |>.sumCongr (Equiv.sigmaEquivProd V U)
  map_rel_iff' := by
    intro x y
    rcases x with u | ⟨u, w₁⟩ <;> rcases y with v | ⟨v, w₂⟩
    · simp
    · simp
    · simp
    · by_cases huv : u = v
      · subst huv; simp
      · simp [familyCorona_adj_inr_inr, huv]

@[simp]
lemma familyCoronaConstIso_apply_inl (H : SimpleGraph V) (X : SimpleGraph U) (u : V) :
    familyCoronaConstIso H X (.inl u) = .inl u := rfl

@[simp]
lemma familyCoronaConstIso_apply_inr (H : SimpleGraph V) (X : SimpleGraph U) (v : V) (w : U) :
    familyCoronaConstIso H X (.inr ⟨v, w⟩) = .inr (v, w) := rfl

@[simp]
lemma familyCoronaConstIso_symm_apply_inl (H : SimpleGraph V) (X : SimpleGraph U) (u : V) :
    (familyCoronaConstIso H X).symm (.inl u) = .inl u := rfl

@[simp]
lemma familyCoronaConstIso_symm_apply_inr (H : SimpleGraph V) (X : SimpleGraph U) (p : V × U) :
    (familyCoronaConstIso H X).symm (.inr p) = .inr ⟨p.1, p.2⟩ := rfl

/-- A family corona `H ∘ X` is a **clique corona** if every fiber graph `X v` is complete. -/
def IsCliqueCorona {V : Type*} {W : V → Type*} (X : ∀ v, SimpleGraph (W v)) : Prop :=
  ∀ v, X v = ⊤

lemma isCliqueCorona_def {V : Type*} {W : V → Type*} (X : ∀ v, SimpleGraph (W v)) :
    IsCliqueCorona X ↔ ∀ v, X v = ⊤ := Iff.rfl

@[simp, grind =]
lemma isCliqueCorona_iff {V : Type*} {W : V → Type*} {X : ∀ v, SimpleGraph (W v)} :
    IsCliqueCorona X ↔ ∀ v, X v = ⊤ := Iff.rfl

end FamilyCorona

/-! ### 3. Single-Vertex Corona (Cone Graph) and Perfect-Matching Fibers -/

section ConeGraph

variable {V U : Type*} {W : V → Type*}

/-- The single-vertex corona (cone graph) `v ∘ X` on `Unit ⊕ U`, obtained by joining a single apex
vertex `Sum.inl ()` to every vertex of `X`. -/
def coneGraph (X : SimpleGraph U) : SimpleGraph (Unit ⊕ U) where
  Adj
    | .inl _, .inl _ => False
    | .inl _, .inr _ => True
    | .inr _, .inl _ => True
    | .inr u₁, .inr u₂ => X.Adj u₁ u₂
  symm.symm
    | .inl _, .inl _ => id
    | .inl _, .inr _ => id
    | .inr _, .inl _ => id
    | .inr _, .inr _ => X.adj_symm
  loopless.irrefl
    | .inl _ => id
    | .inr u => X.loopless.irrefl u

/-- Definitional unfolding of adjacency in `coneGraph`. -/
lemma coneGraph_def (X : SimpleGraph U) :
    (coneGraph X).Adj = fun x y ↦ match x, y with
      | .inl _, .inl _ => False
      | .inl _, .inr _ => True
      | .inr _, .inl _ => True
      | .inr u₁, .inr u₂ => X.Adj u₁ u₂ := rfl

@[grind =]
lemma coneGraph_adj_inl_inl {X : SimpleGraph U} {a b : Unit} :
    (coneGraph X).Adj (.inl a) (.inl b) ↔ False := Iff.rfl

@[simp, grind =]
lemma coneGraph_adj_inl_inr {X : SimpleGraph U} {a : Unit} {u : U} :
    (coneGraph X).Adj (.inl a) (.inr u) ↔ True := Iff.rfl

@[simp, grind =]
lemma coneGraph_adj_inr_inl {X : SimpleGraph U} {u : U} {a : Unit} :
    (coneGraph X).Adj (.inr u) (.inl a) ↔ True := Iff.rfl

@[simp, grind =]
lemma coneGraph_adj_inr_inr {X : SimpleGraph U} {u₁ u₂ : U} :
    (coneGraph X).Adj (.inr u₁) (.inr u₂) ↔ X.Adj u₁ u₂ := Iff.rfl

/-- Adjacency in `coneGraph X` is decidable whenever adjacency in `X` is decidable. -/
instance instDecidableRelConeGraphAdj (X : SimpleGraph U) [DecidableRel X.Adj] :
    DecidableRel (coneGraph X).Adj
  | .inl _, .inl _ => isFalse id
  | .inl _, .inr _ => isTrue trivial
  | .inr _, .inl _ => isTrue trivial
  | .inr u₁, .inr u₂ => ‹DecidableRel X.Adj› u₁ u₂

/-- Canonical induced embedding of `X` into `coneGraph X`. -/
def coneGraphFiberEmbedding (X : SimpleGraph U) : X ↪g coneGraph X where
  toFun := Sum.inr
  inj' := Sum.inr_injective
  map_rel_iff' := Iff.rfl

@[simp]
lemma coneGraphFiberEmbedding_apply (X : SimpleGraph U) (u : U) :
    coneGraphFiberEmbedding X u = .inr u := rfl

/-- Canonical isomorphism between `coneGraph X` and
`familyCorona (⊤ : SimpleGraph Unit) (fun _ ↦ X)`. -/
def coneGraphIsoFamilyCorona (X : SimpleGraph U) :
    coneGraph X ≃g familyCorona (⊤ : SimpleGraph Unit) (fun _ ↦ X) where
  toEquiv :=
    { toFun := fun x ↦ match x with
        | .inl a => .inl a
        | .inr u => .inr ⟨(), u⟩
      invFun := fun y ↦ match y with
        | .inl a => .inl a
        | .inr ⟨_, u⟩ => .inr u
      left_inv := by rintro (⟨⟩ | u) <;> rfl
      right_inv := by rintro (⟨⟩ | ⟨⟨⟩, u⟩) <;> rfl }
  map_rel_iff' := by
    intro x y
    rcases x with ⟨⟩ | u₁ <;> rcases y with ⟨⟩ | u₂ <;> simp

@[simp]
lemma coneGraphIsoFamilyCorona_apply_inl (X : SimpleGraph U) (a : Unit) :
    coneGraphIsoFamilyCorona X (.inl a) = .inl a := rfl

@[simp]
lemma coneGraphIsoFamilyCorona_apply_inr (X : SimpleGraph U) (u : U) :
    coneGraphIsoFamilyCorona X (.inr u) = .inr ⟨(), u⟩ := rfl

@[simp]
lemma coneGraphIsoFamilyCorona_symm_apply_inl (X : SimpleGraph U) (a : Unit) :
    (coneGraphIsoFamilyCorona X).symm (.inl a) = .inl a := rfl

@[simp]
lemma coneGraphIsoFamilyCorona_symm_apply_inr (X : SimpleGraph U) (p : Σ _ : Unit, U) :
    (coneGraphIsoFamilyCorona X).symm (.inr p) = .inr p.2 := by
  rcases p with ⟨⟨⟩, u⟩; rfl

/-- Canonical isomorphism between `coneGraph X` and `(⊤ : SimpleGraph Unit).corona X`. -/
def coneGraphIsoCorona (X : SimpleGraph U) : coneGraph X ≃g (⊤ : SimpleGraph Unit).corona X :=
  (coneGraphIsoFamilyCorona X).trans (familyCoronaConstIso (⊤ : SimpleGraph Unit) X)

@[simp]
lemma coneGraphIsoCorona_apply_inl (X : SimpleGraph U) (a : Unit) :
    coneGraphIsoCorona X (.inl a) = .inl a := rfl

@[simp]
lemma coneGraphIsoCorona_apply_inr (X : SimpleGraph U) (u : U) :
    coneGraphIsoCorona X (.inr u) = .inr ((), u) := rfl

@[simp]
lemma coneGraphIsoCorona_symm_apply_inl (X : SimpleGraph U) (a : Unit) :
    (coneGraphIsoCorona X).symm (.inl a) = .inl a := rfl

@[simp]
lemma coneGraphIsoCorona_symm_apply_inr (X : SimpleGraph U) (p : Unit × U) :
    (coneGraphIsoCorona X).symm (.inr p) = .inr p.2 := by
  rcases p with ⟨⟨⟩, u⟩; rfl

/-- Canonical induced embedding of the closed star block `coneGraph (X v)` at base vertex `v`
into `familyCorona H X`. -/
def familyCoronaConeEmbedding (H : SimpleGraph V) (X : ∀ v, SimpleGraph (W v)) (v : V) :
    coneGraph (X v) ↪g familyCorona H X where
  toFun
    | .inl _ => .inl v
    | .inr w => .inr ⟨v, w⟩
  inj' := by
    intro x y h
    rcases x with ⟨⟩ | w₁ <;> rcases y with ⟨⟩ | w₂
    · rfl
    · cases h
    · cases h
    · cases h; rfl
  map_rel_iff' := by
    intro x y
    rcases x with ⟨⟩ | w₁ <;> rcases y with ⟨⟩ | w₂ <;> simp

@[simp]
lemma familyCoronaConeEmbedding_apply_inl (H : SimpleGraph V) (X : ∀ v, SimpleGraph (W v))
    (v : V) (a : Unit) : familyCoronaConeEmbedding H X v (.inl a) = .inl v := rfl

@[simp]
lemma familyCoronaConeEmbedding_apply_inr (H : SimpleGraph V) (X : ∀ v, SimpleGraph (W v))
    (v : V) (w : W v) : familyCoronaConeEmbedding H X v (.inr w) = .inr ⟨v, w⟩ := rfl

/-- Independence number of a single-vertex corona `v ∘ X`: in general `(coneGraph X).indepNum =
max 1 X.indepNum`. -/
theorem indepNum_coneGraph [Finite U] (X : SimpleGraph U) :
    (coneGraph X).indepNum = max 1 X.indepNum := by
  classical
  have : Fintype U := Fintype.ofFinite U
  refine le_antisymm ?_ (max_le ?_ ?_)
  · obtain ⟨t, ht⟩ := (coneGraph X).exists_isNIndepSet_indepNum
    rw [← ht.card_eq]
    by_cases hmem : (.inl () : Unit ⊕ U) ∈ t
    · have hsub : t ⊆ {(.inl () : Unit ⊕ U)} := fun z hz ↦ by
        rcases z with ⟨⟩ | u
        · exact Finset.mem_singleton_self _
        · exact (ht.isIndepSet hmem hz (by simp) (by simp)).elim
      exact (Finset.card_le_card hsub).trans (by simp)
    · let tU : Finset U := Finset.univ.filter fun u ↦ (.inr u : Unit ⊕ U) ∈ t
      have htU : X.IsIndepSet (tU : Set U) := fun u₁ hu₁ u₂ hu₂ hne hadj ↦
        ht.isIndepSet (Finset.mem_filter.mp hu₁).2 (Finset.mem_filter.mp hu₂).2
          (fun h ↦ hne (Sum.inr.inj h)) hadj
      have hmap : tU.map ⟨Sum.inr, Sum.inr_injective⟩ = t := by
        ext z; rcases z with ⟨⟩ | u <;> simp [tU, hmem]
      exact (by rw [← hmap, Finset.card_map] : t.card = tU.card) ▸
        htU.card_le_indepNum.trans (le_max_right _ _)
  · have h1 : (coneGraph X).IsIndepSet (({.inl ()} : Finset (Unit ⊕ U)) : Set (Unit ⊕ U)) := by
      simp [IsIndepSet]
    simpa using h1.card_le_indepNum
  · obtain ⟨s, hs⟩ := X.exists_isNIndepSet_indepNum
    have hs' : (coneGraph X).IsIndepSet
        ((s.map (coneGraphFiberEmbedding X).toEmbedding : Finset (Unit ⊕ U)) : Set (Unit ⊕ U)) := by
      simpa [Finset.coe_map] using
        isIndepSet_map_embedding (coneGraphFiberEmbedding X) hs.isIndepSet
    simpa [hs.card_eq] using hs'.card_le_indepNum

/-- When `U` is nonempty, attaching an apex vertex preserves the independence number:
`α(v ∘ X) = α(X)`. -/
theorem indepNum_coneGraph_of_nonempty [Finite U] [Nonempty U] (X : SimpleGraph U) :
    (coneGraph X).indepNum = X.indepNum := by
  rw [indepNum_coneGraph]
  have hsing : X.IsIndepSet (({Classical.arbitrary U} : Finset U) : Set U) := by simp [IsIndepSet]
  exact max_eq_right (by simpa using hsing.card_le_indepNum)

private lemma maxMatchingSize_coneGraph_le_succ [Fintype U] (X : SimpleGraph U) :
    (coneGraph X).maxMatchingSize ≤ X.maxMatchingSize + 1 := by
  classical
  obtain ⟨M, hM, hcard⟩ := (coneGraph X).exists_isMatchingSet_card_eq_maxMatchingSize
  let M' : Finset (Sym2 (Unit ⊕ U)) := M.filter fun e ↦ (.inl () : Unit ⊕ U) ∉ e
  have hM' : (coneGraph X).IsMatchingSet (M' : Set (Sym2 (Unit ⊕ U))) :=
    hM.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
  have hrange : ∀ e ∈ M', ∀ z ∈ e, z ∈ Set.range (coneGraphFiberEmbedding X) := by
    intro e he z hz
    rcases z with ⟨⟩ | u
    · exact ((Finset.mem_filter.mp he).2 hz).elim
    · exact ⟨u, rfl⟩
  have hle := card_le_one_add_card_filter_notMem_of_isMatchingSet hM (.inl ())
  have hM'_le : M'.card ≤ X.maxMatchingSize :=
    card_le_maxMatchingSize_of_embedding_subset (coneGraphFiberEmbedding X) hM' hrange
  change M.card ≤ 1 + M'.card at hle
  omega

/-- Adding a universal apex vertex does not increase matching number when `X` already has a
perfect matching (`2 * μ(X) = |V(X)|`). -/
theorem maxMatchingSize_coneGraph_eq_of_two_mul_eq [Fintype U] {X : SimpleGraph U}
    (hperf : 2 * X.maxMatchingSize = Fintype.card U) :
    (coneGraph X).maxMatchingSize = X.maxMatchingSize := by
  have hle : 2 * (coneGraph X).maxMatchingSize ≤ Fintype.card (Unit ⊕ U) :=
    (coneGraph X).two_mul_maxMatchingSize_le_card
  rw [Fintype.card_sum, Fintype.card_unique, ← hperf] at hle
  have hge := maxMatchingSize_le_of_embedding (coneGraphFiberEmbedding X)
  omega

/-- When `X` has no perfect matching (`2 * μ(X) < |V(X)|`), attaching a universal apex vertex
strictly increases the matching number by `1`. -/
theorem maxMatchingSize_coneGraph_of_lt [Fintype U] {X : SimpleGraph U}
    (hlt : 2 * X.maxMatchingSize < Fintype.card U) :
    (coneGraph X).maxMatchingSize = X.maxMatchingSize + 1 := by
  classical
  obtain ⟨M, hM, hcard⟩ := X.exists_isMatchingSet_card_eq_maxMatchingSize
  have hverts_lt : (edgeMatchingVerts M).card < (Finset.univ : Finset U).card := by
    rw [hM.card_edgeMatchingVerts, hcard, Finset.card_univ]; exact hlt
  obtain ⟨u, hu⟩ : ((Finset.univ : Finset U) \ edgeMatchingVerts M).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]; omega)
  have hu_not : u ∉ edgeMatchingVerts M := (Finset.mem_sdiff.mp hu).2
  let e₀ : Sym2 (Unit ⊕ U) := s(.inl (), .inr u)
  let M_map : Finset (Sym2 (Unit ⊕ U)) := M.map (coneGraphFiberEmbedding X).toEmbedding.sym2Map
  have hM_map : (coneGraph X).IsMatchingSet (M_map : Set (Sym2 (Unit ⊕ U))) :=
    isMatchingSet_map_embedding (coneGraphFiberEmbedding X) hM
  have hdisj : Disjoint (edgeMatchingVerts {e₀}) (edgeMatchingVerts M_map) := by
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    obtain ⟨e, he_map, hze⟩ := mem_edgeMatchingVerts_iff.mp hz₂
    obtain ⟨e', he', rfl⟩ := Finset.mem_map.mp he_map
    obtain ⟨w, hw, hzw⟩ := Sym2.mem_map.mp hze
    obtain ⟨e₁, he₁, hz_e₀⟩ := mem_edgeMatchingVerts_iff.mp hz₁
    rw [Finset.mem_singleton.mp he₁] at hz_e₀
    rcases Sym2.mem_iff.mp hz_e₀ with hcon | hcon
    · exact Sum.inr_ne_inl (hzw.trans hcon)
    · exact hu_not (mem_edgeMatchingVerts_iff.mpr ⟨e', he', Sum.inr.inj (hzw.trans hcon) ▸ hw⟩)
  have hM₁ : (coneGraph X).IsMatchingSet (({e₀} ∪ M_map : Finset (Sym2 (Unit ⊕ U))) : Set _) :=
    isMatchingSet_union_of_disjoint_verts (by simp [e₀]) hM_map hdisj
  have hge : X.maxMatchingSize + 1 ≤ (coneGraph X).maxMatchingSize := by
    have hc := hM₁.card_le_maxMatchingSize
    rw [Finset.card_union_of_disjoint (disjoint_of_disjoint_edgeMatchingVerts hdisj),
      Finset.card_singleton, Finset.card_map, hcard, add_comm] at hc
    exact hc
  exact le_antisymm (maxMatchingSize_coneGraph_le_succ X) hge

/-- A single-vertex corona `v ∘ X` preserves the matching number if and only if `X` admits a
perfect matching (`2 * μ(X) = |V(X)|`). -/
theorem maxMatchingSize_coneGraph_eq_iff [Fintype U] (X : SimpleGraph U) :
    (coneGraph X).maxMatchingSize = X.maxMatchingSize ↔
      2 * X.maxMatchingSize = Fintype.card U := by
  refine ⟨fun heq ↦ ?_, maxMatchingSize_coneGraph_eq_of_two_mul_eq⟩
  by_contra hne
  have hsucc := maxMatchingSize_coneGraph_of_lt
    (lt_of_le_of_ne X.two_mul_maxMatchingSize_le_card hne)
  omega

/-- Dichotomy for the matching number of a single-vertex corona `v ∘ X`: either `μ(v ∘ X) = μ(X)`
or `μ(v ∘ X) = μ(X) + 1`. -/
theorem maxMatchingSize_coneGraph_eq_or_succ [Fintype U] (X : SimpleGraph U) :
    (coneGraph X).maxMatchingSize = X.maxMatchingSize ∨
      (coneGraph X).maxMatchingSize = X.maxMatchingSize + 1 := by
  by_cases h : 2 * X.maxMatchingSize = Fintype.card U
  · exact Or.inl (maxMatchingSize_coneGraph_eq_of_two_mul_eq h)
  · exact Or.inr
      (maxMatchingSize_coneGraph_of_lt (lt_of_le_of_ne X.two_mul_maxMatchingSize_le_card h))

/-- Conditional formula for `(coneGraph X).maxMatchingSize`. -/
theorem maxMatchingSize_coneGraph_eq_ite [Fintype U] (X : SimpleGraph U) :
    (coneGraph X).maxMatchingSize =
      if 2 * X.maxMatchingSize = Fintype.card U
        then X.maxMatchingSize
        else X.maxMatchingSize + 1 := by
  split_ifs with h
  · exact maxMatchingSize_coneGraph_eq_of_two_mul_eq h
  · exact maxMatchingSize_coneGraph_of_lt (lt_of_le_of_ne X.two_mul_maxMatchingSize_le_card h)

/-- The set `F = {v ∈ V(H) : μ(X_v) = μ(v ∘ X_v)}` of base vertices whose attached fibers admit a
perfect matching. -/
def coronaPerfectSet {V : Type*} {W : V → Type*} [∀ v, Fintype (W v)]
    (X : ∀ v, SimpleGraph (W v)) : Set V :=
  {v : V | (X v).maxMatchingSize = (coneGraph (X v)).maxMatchingSize}

lemma coronaPerfectSet_def {V : Type*} {W : V → Type*} [∀ v, Fintype (W v)]
    (X : ∀ v, SimpleGraph (W v)) :
    coronaPerfectSet X =
      {v : V | (X v).maxMatchingSize = (coneGraph (X v)).maxMatchingSize} := rfl

/-- Membership in `coronaPerfectSet X` characterizes fibers admitting a perfect matching. -/
theorem mem_coronaPerfectSet_iff {V : Type*} {W : V → Type*} [∀ v, Fintype (W v)]
    (X : ∀ v, SimpleGraph (W v)) (v : V) :
    v ∈ coronaPerfectSet X ↔ 2 * (X v).maxMatchingSize = Fintype.card (W v) := by
  rw [coronaPerfectSet_def, Set.mem_ofPred_eq, eq_comm, maxMatchingSize_coneGraph_eq_iff]

/-- Decidability of membership in `coronaPerfectSet X` via `2 * μ(X v) = |W v|`. -/
noncomputable instance instDecidableMemCoronaPerfectSet {V : Type*} {W : V → Type*}
    [∀ v, Fintype (W v)] (X : ∀ v, SimpleGraph (W v)) (v : V) :
    Decidable (v ∈ coronaPerfectSet X) :=
  decidable_of_iff (2 * (X v).maxMatchingSize = Fintype.card (W v))
    (mem_coronaPerfectSet_iff X v).symm

end ConeGraph

/-! ### 4. Independence and Matching Numbers of Family Coronas -/

section Invariants

variable {V U : Type*} {W : V → Type*}

private def baseProj {V : Type*} {W : V → Type*} : V ⊕ (Σ v : V, W v) → V
  | .inl v => v
  | .inr ⟨v, _⟩ => v

/-- Independence number of a family corona `H ∘ X` with nonempty fibers:
`α(H ∘ X) = ∑ v, α(X_v)`. -/
theorem indepNum_familyCorona [Fintype V] [∀ v, Finite (W v)] [∀ v, Nonempty (W v)]
    (H : SimpleGraph V) (X : ∀ v, SimpleGraph (W v)) :
    (familyCorona H X).indepNum = ∑ v : V, (X v).indepNum := by
  classical
  have : ∀ v, Fintype (W v) := fun v ↦ Fintype.ofFinite (W v)
  refine le_antisymm ?_ ?_
  · obtain ⟨I, hI⟩ := (familyCorona H X).exists_isNIndepSet_indepNum
    let slice : ∀ v : V, Finset (Unit ⊕ W v) := fun v ↦
      Finset.univ.filter fun x : Unit ⊕ W v ↦ familyCoronaConeEmbedding H X v x ∈ I
    have hslice_card : ∀ v : V, (slice v).card ≤ (X v).indepNum := fun v ↦ by
      have hind : (coneGraph (X v)).IsIndepSet ((slice v : Finset (Unit ⊕ W v)) : Set _) :=
        fun x hx y hy hne hadj ↦ hI.isIndepSet (Finset.mem_filter.mp hx).2
          (Finset.mem_filter.mp hy).2 (fun h ↦ hne ((familyCoronaConeEmbedding H X v).injective h))
          ((familyCoronaConeEmbedding H X v).map_adj_iff.mpr hadj)
      simpa [indepNum_coneGraph_of_nonempty] using hind.card_le_indepNum
    have hI_eq : I = Finset.univ.biUnion
        (fun v : V ↦ (slice v).map (familyCoronaConeEmbedding H X v).toEmbedding) := by
      ext z
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_map, Finset.mem_filter,
        true_and, RelEmbedding.coe_toEmbedding, slice]
      refine ⟨fun hz ↦ ?_, fun ⟨_, _, hxI, heq⟩ ↦ heq ▸ hxI⟩
      rcases z with v | ⟨v, w⟩
      · exact ⟨v, .inl (), hz, rfl⟩
      · exact ⟨v, .inr w, hz, rfl⟩
    have hdisj : ∀ v₁ v₂ : V, v₁ ≠ v₂ →
        Disjoint ((slice v₁).map (familyCoronaConeEmbedding H X v₁).toEmbedding)
          ((slice v₂).map (familyCoronaConeEmbedding H X v₂).toEmbedding) := by
      intro v₁ v₂ hne
      rw [Finset.disjoint_left]
      intro z hz₁ hz₂
      rcases Finset.mem_map.mp hz₁ with ⟨x₁, _, rfl⟩
      rcases Finset.mem_map.mp hz₂ with ⟨x₂, _, heq⟩
      rcases x₁ with ⟨⟩ | w₁ <;> rcases x₂ with ⟨⟩ | w₂
      · exact hne (Sum.inl.inj heq).symm
      · exact Sum.inr_ne_inl heq
      · exact Sum.inl_ne_inr heq
      · exact hne (Sigma.ext_iff.mp (Sum.inr.inj heq)).1.symm
    calc
      (familyCorona H X).indepNum = I.card := hI.card_eq.symm
      _ = ∑ v : V, ((slice v).map (familyCoronaConeEmbedding H X v).toEmbedding).card := by
        rw [hI_eq, Finset.card_biUnion (fun v₁ _ v₂ _ hne ↦ hdisj v₁ v₂ hne)]
      _ = ∑ v : V, (slice v).card := Finset.sum_congr rfl fun v _ ↦ Finset.card_map _
      _ ≤ ∑ v : V, (X v).indepNum := Finset.sum_le_sum fun v _ ↦ hslice_card v
  · let pick : ∀ v : V, Finset (W v) := fun v ↦ (X v).exists_isNIndepSet_indepNum.choose
    have hpick : ∀ v : V, (X v).IsNIndepSet (X v).indepNum (pick v) :=
      fun v ↦ (X v).exists_isNIndepSet_indepNum.choose_spec
    let lift : ∀ v : V, Finset (V ⊕ Σ u : V, W u) :=
      fun v ↦ (pick v).map (familyCoronaFiberEmbedding H X v).toEmbedding
    let S : Finset (V ⊕ Σ v : V, W v) := Finset.univ.biUnion lift
    have hS : (familyCorona H X).IsIndepSet (S : Set (V ⊕ Σ v : V, W v)) := by
      intro x hx y hy hne hadj
      rcases Finset.mem_biUnion.mp hx with ⟨v₁, _, hx₁⟩
      rcases Finset.mem_biUnion.mp hy with ⟨v₂, _, hy₂⟩
      rcases Finset.mem_map.mp hx₁ with ⟨w₁, hw₁, rfl⟩
      rcases Finset.mem_map.mp hy₂ with ⟨w₂, hw₂, rfl⟩
      simp only [RelEmbedding.coe_toEmbedding, familyCoronaFiberEmbedding_apply,
        familyCorona_adj_inr_inr] at hadj
      rcases hadj with ⟨rfl, hadjX⟩
      exact (hpick v₁).isIndepSet hw₁ hw₂
        (fun h ↦ hne (congrArg (fun w : W v₁ ↦ (.inr ⟨v₁, w⟩ : V ⊕ Σ u, W u)) h)) hadjX
    have hdisj : ∀ v₁ v₂ : V, v₁ ≠ v₂ → Disjoint (lift v₁) (lift v₂) := by
      intro v₁ v₂ hne
      rw [Finset.disjoint_left]
      intro z hz₁ hz₂
      rcases Finset.mem_map.mp hz₁ with ⟨w₁, _, rfl⟩
      rcases Finset.mem_map.mp hz₂ with ⟨w₂, _, heq⟩
      exact hne (Sigma.ext_iff.mp (Sum.inr.inj heq)).1.symm
    have hS_card : S.card = ∑ v : V, (X v).indepNum := by
      rw [Finset.card_biUnion (fun a _ b _ h ↦ hdisj a b h)]
      exact Finset.sum_congr rfl fun v _ ↦ by rw [Finset.card_map, (hpick v).card_eq]
    exact hS_card ▸ hS.card_le_indepNum

private lemma exists_block_matching {V : Type*} {H : SimpleGraph V} {W : V → Type*}
    [DecidableEq V] [∀ v, DecidableEq (W v)] [∀ v, Fintype (W v)]
    (X : ∀ v, SimpleGraph (W v)) (v : V) :
    ∃ N : Finset (Sym2 (V ⊕ Σ u : V, W u)),
      (familyCorona H X).IsMatchingSet (N : Set (Sym2 (V ⊕ Σ u : V, W u))) ∧
      N.card = (coneGraph (X v)).maxMatchingSize ∧
      (∀ z ∈ edgeMatchingVerts N, baseProj z = v) ∧
      (v ∈ coronaPerfectSet X → ∀ z ∈ edgeMatchingVerts N, z ≠ .inl v) := by
  by_cases hv : v ∈ coronaPerfectSet X
  · obtain ⟨M, hM, hcard⟩ := (X v).exists_isMatchingSet_card_eq_maxMatchingSize
    let emb := familyCoronaFiberEmbedding H X v
    refine ⟨M.map emb.toEmbedding.sym2Map, isMatchingSet_map_embedding emb hM, ?_, ?_, ?_⟩
    · rw [Finset.card_map, hcard]; exact hv
    · intro z hz
      obtain ⟨e, he, hze⟩ := mem_edgeMatchingVerts_iff.mp hz
      rcases Finset.mem_map.mp he with ⟨e', _, rfl⟩
      rcases Sym2.mem_map.mp hze with ⟨w, _, rfl⟩
      rfl
    · intro _ z hz
      obtain ⟨e, he, hze⟩ := mem_edgeMatchingVerts_iff.mp hz
      rcases Finset.mem_map.mp he with ⟨e', _, rfl⟩
      rcases Sym2.mem_map.mp hze with ⟨w, _, rfl⟩
      exact Sum.inr_ne_inl
  · obtain ⟨M, hM, hcard⟩ := (coneGraph (X v)).exists_isMatchingSet_card_eq_maxMatchingSize
    let emb := familyCoronaConeEmbedding H X v
    refine ⟨M.map emb.toEmbedding.sym2Map, isMatchingSet_map_embedding emb hM,
      by rw [Finset.card_map, hcard], ?_, fun h ↦ (hv h).elim⟩
    intro z hz
    obtain ⟨e, he, hze⟩ := mem_edgeMatchingVerts_iff.mp hz
    rcases Finset.mem_map.mp he with ⟨e', _, rfl⟩
    rcases Sym2.mem_map.mp hze with ⟨x, _, rfl⟩
    rcases x with ⟨⟩ | w <;> rfl

private lemma maxMatchingSize_familyCorona_le [Fintype V] [∀ v, Fintype (W v)]
    (H : SimpleGraph V) (X : ∀ v, SimpleGraph (W v)) :
    (familyCorona H X).maxMatchingSize ≤
      (H.induce (coronaPerfectSet X)).maxMatchingSize +
        ∑ v : V, (coneGraph (X v)).maxMatchingSize := by
  classical
  obtain ⟨M, hM, hcard⟩ := (familyCorona H X).exists_isMatchingSet_card_eq_maxMatchingSize
  let isBase : Sym2 (V ⊕ Σ v : V, W v) → Prop := fun e ↦ ∀ z ∈ e, ∃ v : V, z = .inl v
  let isPerfBase : Sym2 (V ⊕ Σ v : V, W v) → Prop :=
    fun e ↦ ∀ z ∈ e, ∃ v ∈ coronaPerfectSet X, z = .inl v
  let M_F : Finset (Sym2 (V ⊕ Σ v : V, W v)) := M.filter isPerfBase
  let M_bad : Finset (Sym2 (V ⊕ Σ v : V, W v)) := M.filter fun e ↦ isBase e ∧ ¬ isPerfBase e
  let M_blk : V → Finset (Sym2 (V ⊕ Σ v : V, W v)) :=
    fun v ↦ M.filter fun e ↦ (∀ z ∈ e, baseProj z = v) ∧ ¬ isBase e
  let baseEmbed : H.induce (coronaPerfectSet X) ↪g familyCorona H X :=
    (familyCoronaBaseEmbedding H X).comp (Embedding.induce (coronaPerfectSet X))
  have hM_F_card : M_F.card ≤ (H.induce (coronaPerfectSet X)).maxMatchingSize := by
    refine card_le_maxMatchingSize_of_embedding_subset baseEmbed
      (hM.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))) fun e he z hz ↦ ?_
    obtain ⟨v, hvF, rfl⟩ := (Finset.mem_filter.mp he).2 z hz
    exact ⟨⟨v, hvF⟩, rfl⟩
  let badVerts : Finset V := Finset.univ.filter fun v : V ↦
    v ∉ coronaPerfectSet X ∧ ∃ e ∈ M_bad, (.inl v : V ⊕ Σ u, W u) ∈ e
  have hM_bad_wit : ∀ e ∈ M_bad,
      ∃ v : V, v ∉ coronaPerfectSet X ∧ (.inl v : V ⊕ Σ u, W u) ∈ e := by
    intro e he
    rcases Finset.mem_filter.mp he with ⟨_, hbase, hnot⟩
    simp only [isPerfBase, not_forall, not_exists, not_and] at hnot
    obtain ⟨z, hze, hznot⟩ := hnot
    obtain ⟨v, rfl⟩ := hbase z hze
    exact ⟨v, fun hvF ↦ hznot v hvF rfl, hze⟩
  have hM_bad_card : M_bad.card ≤ badVerts.card := by
    let φ : Sym2 (V ⊕ Σ v : V, W v) → V := fun e ↦
      if he : e ∈ M_bad then (hM_bad_wit e he).choose else baseProj e.out.1
    refine Finset.card_le_card_of_injOn φ ?_ ?_
    · intro e he
      have he' : e ∈ M_bad := he
      have hspec := (hM_bad_wit e he').choose_spec
      have hφ : φ e = (hM_bad_wit e he').choose := by dsimp [φ]; split_ifs; rfl
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hφ ▸ hspec.1, e, he', hφ ▸ hspec.2⟩
    · intro e₁ he₁ e₂ he₂ heq
      have he₁' : e₁ ∈ M_bad := he₁
      have he₂' : e₂ ∈ M_bad := he₂
      have h1 : (.inl (φ e₁) : V ⊕ Σ v, W v) ∈ e₁ := by
        dsimp [φ]; split_ifs; exact (hM_bad_wit e₁ he₁').choose_spec.2
      have h2 : (.inl (φ e₂) : V ⊕ Σ v, W v) ∈ e₂ := by
        dsimp [φ]; split_ifs; exact (hM_bad_wit e₂ he₂').choose_spec.2
      exact hM.eq_of_mem (Finset.mem_filter.mp he₁').1 (Finset.mem_filter.mp he₂').1
        h1 (heq ▸ h2)
  have hblk_card : ∀ v : V,
      (M_blk v).card + (if v ∈ badVerts then 1 else 0) ≤ (coneGraph (X v)).maxMatchingSize := by
    intro v
    have hM_blk : (familyCorona H X).IsMatchingSet (M_blk v : Set _) :=
      hM.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
    split_ifs with hvbad
    · obtain ⟨_, hvF, e_bad, he_bad, hmem_bad⟩ := Finset.mem_filter.mp hvbad
      have hrange : ∀ e ∈ M_blk v, ∀ z ∈ e,
          z ∈ Set.range (familyCoronaFiberEmbedding H X v) := by
        intro e he z hz
        have hbz : baseProj z = v := (Finset.mem_filter.mp he).2.1 z hz
        rcases z with u | ⟨u, w⟩
        · have hu : u = v := hbz
          have heq := hM.eq_of_mem (Finset.mem_filter.mp he).1
            (Finset.mem_filter.mp he_bad).1 (hu ▸ hz) hmem_bad
          exact ((Finset.mem_filter.mp he).2.2 (heq ▸ (Finset.mem_filter.mp he_bad).2.1)).elim
        · have hu : u = v := hbz; subst hu; exact ⟨w, rfl⟩
      have hcard_blk : (M_blk v).card ≤ (X v).maxMatchingSize :=
        card_le_maxMatchingSize_of_embedding_subset
          (familyCoronaFiberEmbedding H X v) hM_blk hrange
      have hlt : 2 * (X v).maxMatchingSize < Fintype.card (W v) :=
        lt_of_le_of_ne (X v).two_mul_maxMatchingSize_le_card
          (fun h ↦ hvF ((mem_coronaPerfectSet_iff X v).mpr h))
      rw [maxMatchingSize_coneGraph_of_lt hlt]
      omega
    · have hrange : ∀ e ∈ M_blk v, ∀ z ∈ e,
          z ∈ Set.range (familyCoronaConeEmbedding H X v) := by
        intro e he z hz
        have hbz : baseProj z = v := (Finset.mem_filter.mp he).2.1 z hz
        rcases z with u | ⟨u, w⟩
        · have hu : u = v := hbz; subst hu; exact ⟨.inl (), rfl⟩
        · have hu : u = v := hbz; subst hu; exact ⟨.inr w, rfl⟩
      rw [add_zero]
      exact card_le_maxMatchingSize_of_embedding_subset
        (familyCoronaConeEmbedding H X v) hM_blk hrange
  have hpart_disj1 : Disjoint M_F M_bad := Finset.disjoint_left.mpr fun e h1 h2 ↦
    (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2
  have hpart_disj2 : Disjoint (M_F ∪ M_bad) (Finset.univ.biUnion M_blk) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    rcases Finset.mem_biUnion.mp h2 with ⟨v, _, hv⟩
    have hnb : ¬ isBase e := (Finset.mem_filter.mp hv).2.2
    rcases Finset.mem_union.mp h1 with hF | hbad
    · exact hnb fun z hz ↦ let ⟨u, _, hzu⟩ := (Finset.mem_filter.mp hF).2 z hz; ⟨u, hzu⟩
    · exact hnb (Finset.mem_filter.mp hbad).2.1
  have hblk_disj : ∀ v₁ v₂ : V, v₁ ≠ v₂ → Disjoint (M_blk v₁) (M_blk v₂) := by
    intro v₁ v₂ hne
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    induction e using Sym2.ind with | _ x y =>
    exact hne (((Finset.mem_filter.mp he₁).2.1 x (Sym2.mem_mk_left _ _)).symm.trans
      ((Finset.mem_filter.mp he₂).2.1 x (Sym2.mem_mk_left _ _)))
  have hM_cov : M = M_F ∪ M_bad ∪ Finset.univ.biUnion M_blk := by
    ext e
    refine ⟨fun heM ↦ ?_, fun he ↦ ?_⟩
    · by_cases hbase : isBase e
      · by_cases hperf : isPerfBase e
        · exact Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨heM, hperf⟩))
        · exact Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨heM, hbase, hperf⟩))
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ?_)
        induction e using Sym2.ind with | _ x y =>
        have hadj : (familyCorona H X).Adj x y := hM.1 heM
        have hblock : ∃ v : V, ∀ z ∈ s(x, y), baseProj z = v := by
          rcases x with u₁ | ⟨u₁, w₁⟩ <;> rcases y with u₂ | ⟨u₂, w₂⟩
          · exact (hbase fun z hz ↦ by
              rcases Sym2.mem_iff.mp hz with rfl | rfl <;> exact ⟨_, rfl⟩).elim
          · have heq : u₁ = u₂ := familyCorona_adj_inl_inr.mp hadj
            subst heq
            exact ⟨u₁, fun z hz ↦ by rcases Sym2.mem_iff.mp hz with rfl | rfl <;> rfl⟩
          · have heq : u₁ = u₂ := familyCorona_adj_inr_inl.mp hadj
            subst heq
            exact ⟨u₁, fun z hz ↦ by rcases Sym2.mem_iff.mp hz with rfl | rfl <;> rfl⟩
          · have heq : u₁ = u₂ := (familyCorona_adj_inr_inr.mp hadj).1
            subst heq
            exact ⟨u₁, fun z hz ↦ by rcases Sym2.mem_iff.mp hz with rfl | rfl <;> rfl⟩
        obtain ⟨v, hv⟩ := hblock
        exact ⟨v, Finset.mem_univ _, Finset.mem_filter.mpr ⟨heM, hv, hbase⟩⟩
    · rcases Finset.mem_union.mp he with h1 | h2
      · rcases Finset.mem_union.mp h1 with hF | hbad
        · exact (Finset.mem_filter.mp hF).1
        · exact (Finset.mem_filter.mp hbad).1
      · rcases Finset.mem_biUnion.mp h2 with ⟨_, _, hv⟩
        exact (Finset.mem_filter.mp hv).1
  have hM_card : M.card = M_F.card + M_bad.card + ∑ v : V, (M_blk v).card := by
    rw [hM_cov, Finset.card_union_of_disjoint hpart_disj2,
      Finset.card_union_of_disjoint hpart_disj1,
      Finset.card_biUnion (fun a _ b _ h ↦ hblk_disj a b h)]
  have hsum_blk : (∑ v : V, (M_blk v).card) + badVerts.card ≤
      ∑ v : V, (coneGraph (X v)).maxMatchingSize := by
    have hbad_sum : ∑ v : V, (if v ∈ badVerts then 1 else 0) = badVerts.card := by simp
    rw [← hbad_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun v _ ↦ hblk_card v
  omega

private lemma le_maxMatchingSize_familyCorona [Fintype V] [∀ v, Fintype (W v)]
    (H : SimpleGraph V) (X : ∀ v, SimpleGraph (W v)) :
    (H.induce (coronaPerfectSet X)).maxMatchingSize +
        ∑ v : V, (coneGraph (X v)).maxMatchingSize ≤
      (familyCorona H X).maxMatchingSize := by
  classical
  obtain ⟨M_H, hM_H, hcard_H⟩ :=
    (H.induce (coronaPerfectSet X)).exists_isMatchingSet_card_eq_maxMatchingSize
  let baseEmbed : H.induce (coronaPerfectSet X) ↪g familyCorona H X :=
    (familyCoronaBaseEmbedding H X).comp (Embedding.induce (coronaPerfectSet X))
  let M₀ : Finset (Sym2 (V ⊕ Σ v : V, W v)) := M_H.map baseEmbed.toEmbedding.sym2Map
  have hM₀ : (familyCorona H X).IsMatchingSet (M₀ : Set (Sym2 (V ⊕ Σ v : V, W v))) :=
    isMatchingSet_map_embedding baseEmbed hM_H
  let pickEdgeSet : V → Finset (Sym2 (V ⊕ Σ u : V, W u)) :=
    fun v ↦ (exists_block_matching (H := H) X v).choose
  have hpick : ∀ v : V,
      (familyCorona H X).IsMatchingSet (pickEdgeSet v : Set _) ∧
      (pickEdgeSet v).card = (coneGraph (X v)).maxMatchingSize ∧
      (∀ z ∈ edgeMatchingVerts (pickEdgeSet v), baseProj z = v) ∧
      (v ∈ coronaPerfectSet X → ∀ z ∈ edgeMatchingVerts (pickEdgeSet v), z ≠ .inl v) :=
    fun v ↦ (exists_block_matching (H := H) X v).choose_spec
  have hpick_disj : ∀ v₁ v₂ : V, v₁ ≠ v₂ →
      Disjoint (edgeMatchingVerts (pickEdgeSet v₁)) (edgeMatchingVerts (pickEdgeSet v₂)) :=
    fun v₁ v₂ hne ↦ Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦
      hne (((hpick v₁).2.2.1 z hz₁).symm.trans ((hpick v₂).2.2.1 z hz₂))
  let M_fib : Finset (Sym2 (V ⊕ Σ v : V, W v)) := Finset.univ.biUnion pickEdgeSet
  have hM_fib : (familyCorona H X).IsMatchingSet (M_fib : Set (Sym2 (V ⊕ Σ v : V, W v))) :=
    isMatchingSet_biUnion Finset.univ pickEdgeSet (fun v _ ↦ (hpick v).1)
      (fun v₁ _ v₂ _ hne ↦ hpick_disj v₁ v₂ hne)
  have hM₀_disj : Disjoint (edgeMatchingVerts M₀) (edgeMatchingVerts M_fib) := by
    rw [Finset.disjoint_left]
    intro z hz₀ hz_fib
    obtain ⟨e₀, he₀, hze₀⟩ := mem_edgeMatchingVerts_iff.mp hz₀
    rcases Finset.mem_map.mp he₀ with ⟨_, _, rfl⟩
    rcases Sym2.mem_map.mp hze₀ with ⟨u, _, rfl⟩
    obtain ⟨e₁, he₁, hze₁⟩ := mem_edgeMatchingVerts_iff.mp hz_fib
    rcases Finset.mem_biUnion.mp he₁ with ⟨v, _, hev⟩
    have hmem_v : (.inl u.1 : V ⊕ Σ x, W x) ∈ edgeMatchingVerts (pickEdgeSet v) :=
      mem_edgeMatchingVerts_iff.mpr ⟨e₁, hev, hze₁⟩
    have huv : u.1 = v := (hpick v).2.2.1 _ hmem_v
    exact (hpick v).2.2.2 (huv ▸ u.2) _ hmem_v (congrArg Sum.inl huv)
  have hM_all :
      (familyCorona H X).IsMatchingSet
        ((M₀ ∪ M_fib : Finset (Sym2 (V ⊕ Σ v : V, W v))) : Set _) :=
    isMatchingSet_union_of_disjoint_verts hM₀ hM_fib hM₀_disj
  have hcard_all : (M₀ ∪ M_fib).card =
      (H.induce (coronaPerfectSet X)).maxMatchingSize +
        ∑ v : V, (coneGraph (X v)).maxMatchingSize := by
    rw [Finset.card_union_of_disjoint (disjoint_of_disjoint_edgeMatchingVerts hM₀_disj),
      Finset.card_map, hcard_H, Finset.card_biUnion (fun v₁ _ v₂ _ hne ↦
        disjoint_of_disjoint_edgeMatchingVerts (hpick_disj v₁ v₂ hne))]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun v _ ↦ (hpick v).2.1)
  exact hcard_all ▸ hM_all.card_le_maxMatchingSize

/-- Matching number of a family corona `H ∘ X`:
`μ(H ∘ X) = μ(H[F]) + ∑ v, μ(v ∘ X_v)`, where `F = coronaPerfectSet X`. -/
theorem maxMatchingSize_familyCorona [Fintype V] [∀ v, Fintype (W v)]
    (H : SimpleGraph V) (X : ∀ v, SimpleGraph (W v)) :
    (familyCorona H X).maxMatchingSize =
      (H.induce (coronaPerfectSet X)).maxMatchingSize +
        ∑ v : V, (coneGraph (X v)).maxMatchingSize :=
  le_antisymm (maxMatchingSize_familyCorona_le H X) (le_maxMatchingSize_familyCorona H X)

/-- Sum of matching numbers of the single-vertex coronas `v ∘ X_v`, expressed with subtype
cardinality `{v : V // v ∉ coronaPerfectSet X}`. -/
theorem sum_maxMatchingSize_coneGraph [Fintype V] [∀ v, Fintype (W v)]
    (X : ∀ v, SimpleGraph (W v)) :
    ∑ v : V, (coneGraph (X v)).maxMatchingSize =
      (∑ v : V, (X v).maxMatchingSize) + Fintype.card {v : V // v ∉ coronaPerfectSet X} := by
  classical
  have hterm : ∀ v : V, (coneGraph (X v)).maxMatchingSize =
      (X v).maxMatchingSize + if v ∉ coronaPerfectSet X then 1 else 0 := fun v ↦ by
    by_cases hv : v ∈ coronaPerfectSet X
    · have heq : (X v).maxMatchingSize = (coneGraph (X v)).maxMatchingSize := hv
      simp [hv, ← heq]
    · have hlt : 2 * (X v).maxMatchingSize < Fintype.card (W v) :=
        lt_of_le_of_ne (X v).two_mul_maxMatchingSize_le_card
          (fun h ↦ hv ((mem_coronaPerfectSet_iff X v).mpr h))
      rw [maxMatchingSize_coneGraph_of_lt hlt]
      simp [hv]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id]
  rw [Fintype.card_subtype]

/-- Sum of matching numbers of the single-vertex coronas `v ∘ X_v` using a filtered `Finset`. -/
theorem sum_maxMatchingSize_coneGraph_eq_add_card_filter [Fintype V] [∀ v, Fintype (W v)]
    (X : ∀ v, SimpleGraph (W v)) :
    ∑ v : V, (coneGraph (X v)).maxMatchingSize =
      (∑ v : V, (X v).maxMatchingSize) +
        (Finset.univ.filter fun v ↦ v ∉ coronaPerfectSet X).card := by
  rw [sum_maxMatchingSize_coneGraph, Fintype.card_subtype]

/-- Sum of matching numbers of the single-vertex coronas `v ∘ X_v` expressed via
`Fintype.card V - Fintype.card (coronaPerfectSet X)`. -/
theorem sum_maxMatchingSize_coneGraph_eq_add_sub [Fintype V] [∀ v, Fintype (W v)]
    (X : ∀ v, SimpleGraph (W v)) :
    ∑ v : V, (coneGraph (X v)).maxMatchingSize =
      (∑ v : V, (X v).maxMatchingSize) +
        (Fintype.card V - Fintype.card (coronaPerfectSet X)) := by
  rw [sum_maxMatchingSize_coneGraph, Fintype.card_subtype_compl]

/-- Homogeneous corona specialization of the independence number formula (`α(H ∘ X) = |V(H)| * α(X)`
when `W` is nonempty). -/
theorem indepNum_corona [Fintype V] [Finite U] [Nonempty U]
    (H : SimpleGraph V) (X : SimpleGraph U) :
    (H.corona X).indepNum = Fintype.card V * X.indepNum := by
  rw [← indepNum_congr (familyCoronaConstIso H X), indepNum_familyCorona]
  simp [Finset.sum_const, smul_eq_mul]

end Invariants

/-! ### 5. Connectivity, Bipartiteness, Acyclicity, and Trees -/

section Structural

variable {V : Type*} {W : V → Type*}

private lemma reachable_baseProj_of_walk {H : SimpleGraph V} {X : ∀ v, SimpleGraph (W v)}
    {x y : V ⊕ Σ v : V, W v} (p : (familyCorona H X).Walk x y) :
    H.Reachable (baseProj x) (baseProj y) := by
  induction p with
  | nil => exact Reachable.rfl
  | @cons a b c hadj _ ih =>
    rcases a with u₁ | ⟨u₁, w₁⟩ <;> rcases b with u₂ | ⟨u₂, w₂⟩
    · exact (Adj.reachable (familyCorona_adj_inl_inl.mp hadj)).trans ih
    · have hu : u₁ = u₂ := familyCorona_adj_inl_inr.mp hadj
      simpa [baseProj, hu] using ih
    · have hu : u₁ = u₂ := familyCorona_adj_inr_inl.mp hadj
      simpa [baseProj, hu] using ih
    · obtain ⟨hu, _⟩ := (familyCorona_adj_inr_inr).mp hadj
      have hu' : u₁ = u₂ := hu
      change H.Reachable u₁ (baseProj c)
      rw [hu']
      exact ih

/-- A family corona `H ∘ X` is connected if and only if its base graph `H` is connected. -/
theorem familyCorona_connected_iff (H : SimpleGraph V) (X : ∀ v, SimpleGraph (W v)) :
    (familyCorona H X).Connected ↔ H.Connected := by
  constructor
  · intro hC
    have hne : Nonempty V := ⟨baseProj hC.nonempty.some⟩
    exact ⟨fun u v ↦ reachable_baseProj_of_walk (hC.preconnected (.inl u) (.inl v)).some⟩
  · intro hH
    have hne : Nonempty (V ⊕ Σ v : V, W v) := ⟨.inl hH.nonempty.some⟩
    have hto : ∀ x : V ⊕ Σ v : V, W v,
        (familyCorona H X).Reachable x (.inl (baseProj x)) := fun x ↦ by
      rcases x with v | ⟨v, w⟩
      · exact Reachable.rfl
      · exact Adj.reachable (by simp : (familyCorona H X).Adj (.inr ⟨v, w⟩) (.inl v))
    refine ⟨fun x y ↦ ?_⟩
    obtain ⟨p⟩ := hH.preconnected (baseProj x) (baseProj y)
    exact ((hto x).trans ⟨p.map (familyCoronaBaseEmbedding H X).toHom⟩).trans (hto y).symm

/-- A family corona `H ∘ X` is bipartite if and only if `H` is bipartite and every fiber `X v` is
edgeless. -/
theorem familyCorona_isBipartite_iff (H : SimpleGraph V) (X : ∀ v, SimpleGraph (W v)) :
    (familyCorona H X).IsBipartite ↔ H.IsBipartite ∧ ∀ v, X v = ⊥ := by
  constructor
  · intro hbip
    refine ⟨hbip.of_hom (familyCoronaBaseEmbedding H X).toHom, fun v ↦ ?_⟩
    rw [eq_bot_iff_forall_not_adj]
    intro w₁ w₂ hadj
    obtain ⟨c⟩ := hbip
    have h01 : c (.inl v) ≠ c (.inr ⟨v, w₁⟩) := c.valid (by simp)
    have h02 : c (.inl v) ≠ c (.inr ⟨v, w₂⟩) := c.valid (by simp)
    have h12 : c (.inr ⟨v, w₁⟩) ≠ c (.inr ⟨v, w₂⟩) := c.valid (by simp [hadj])
    omega
  · rintro ⟨⟨c⟩, hX⟩
    refine ⟨Coloring.mk (fun x ↦ match x with
      | .inl v => c v
      | .inr ⟨v, _⟩ => if c v = 0 then 1 else 0) ?_⟩
    intro x y hxy
    rcases x with u₁ | ⟨u₁, w₁⟩ <;> rcases y with u₂ | ⟨u₂, w₂⟩
    · exact c.valid hxy
    · have hu : u₁ = u₂ := hxy; subst hu; dsimp only; split_ifs with h0 <;> simp [h0]
    · have hu : u₁ = u₂ := hxy; subst hu; dsimp only; split_ifs with h0
      · simp [h0]
      · exact fun h ↦ h0 h.symm
    · obtain ⟨_, hadj⟩ := (familyCorona_adj_inr_inr).mp hxy
      rw [hX u₂] at hadj; exact hadj.elim

private def walkLiftBase {V : Type*} {H : SimpleGraph V} {W : V → Type*}
    {X : ∀ v, SimpleGraph (W v)} :
    ∀ {x y : V ⊕ Σ v : V, W v} (p : (familyCorona H X).Walk x y),
      (∀ z ∈ p.support, ∃ r : V, z = .inl r) → H.Walk (baseProj x) (baseProj y)
  | _, _, .nil, _ => .nil
  | x, _, .cons (v := b) hadj q, hp =>
    match x, b, hadj, q with
    | .inl _, .inl _, hadj, q =>
      .cons (familyCorona_adj_inl_inl.mp hadj) (walkLiftBase q fun a ha ↦ hp a (by simp [ha]))
    | .inl _, .inr ⟨w, z⟩, _, q =>
      False.elim <| by
        obtain ⟨_, hx⟩ := hp (.inr ⟨w, z⟩) (List.mem_cons_of_mem _ q.start_mem_support); cases hx
    | .inr ⟨v, w⟩, _, _, _ =>
      False.elim <| by obtain ⟨_, hx⟩ := hp (.inr ⟨v, w⟩) (Walk.start_mem_support _); cases hx

private lemma walkLiftBase_support {V : Type*} {H : SimpleGraph V} {W : V → Type*}
    {X : ∀ v, SimpleGraph (W v)} {x y : V ⊕ Σ v : V, W v} (p : (familyCorona H X).Walk x y)
    (hp : ∀ z ∈ p.support, ∃ r : V, z = .inl r) :
    (walkLiftBase p hp).support.map Sum.inl = p.support := by
  induction p with
  | nil =>
    obtain ⟨u, rfl⟩ := hp _ (Walk.start_mem_support _)
    simp [walkLiftBase, baseProj]
  | @cons a b c hadj q ih =>
    obtain ⟨u, rfl⟩ := hp a (Walk.start_mem_support _)
    rcases b with w | ⟨w, zw⟩
    · have hq : ∀ z ∈ q.support, ∃ r : V, z = .inl r := fun z hz ↦ hp z (by simp [hz])
      have ih' := ih hq
      let q' : H.Walk w (baseProj c) := walkLiftBase q hq
      change (Walk.cons (familyCorona_adj_inl_inl.mp hadj) q').support.map Sum.inl =
        (Walk.cons hadj q).support
      rw [Walk.support_cons, Walk.support_cons, List.map_cons]
      exact congrArg (Sum.inl u :: ·) ih'
    · exfalso; obtain ⟨_, h⟩ := hp (.inr ⟨w, zw⟩) (List.mem_cons_of_mem _ q.start_mem_support)
      cases h

private lemma walkLiftBase_edges {V : Type*} {H : SimpleGraph V} {W : V → Type*}
    {X : ∀ v, SimpleGraph (W v)} {x y : V ⊕ Σ v : V, W v} (p : (familyCorona H X).Walk x y)
    (hp : ∀ z ∈ p.support, ∃ r : V, z = .inl r) :
    (walkLiftBase p hp).edges.map (Sym2.map Sum.inl) = p.edges := by
  induction p with
  | nil =>
    obtain ⟨u, rfl⟩ := hp _ (Walk.start_mem_support _)
    simp [walkLiftBase]
  | @cons a b c hadj q ih =>
    obtain ⟨u, rfl⟩ := hp a (Walk.start_mem_support _)
    rcases b with w | ⟨w, zw⟩
    · have hq : ∀ z ∈ q.support, ∃ r : V, z = .inl r := fun z hz ↦ hp z (by simp [hz])
      have ih' := ih hq
      let q' : H.Walk w (baseProj c) := walkLiftBase q hq
      change (Walk.cons (familyCorona_adj_inl_inl.mp hadj) q').edges.map (Sym2.map Sum.inl) =
        (Walk.cons hadj q).edges
      rw [Walk.edges_cons, Walk.edges_cons, List.map_cons]
      exact congrArg (s(Sum.inl u, Sum.inl w) :: ·) ih'
    · exfalso; obtain ⟨_, h⟩ := hp (.inr ⟨w, zw⟩) (List.mem_cons_of_mem _ q.start_mem_support)
      cases h

private lemma walkLiftBase_isCycle {V : Type*} {H : SimpleGraph V} {W : V → Type*}
    {X : ∀ v, SimpleGraph (W v)} {x : V ⊕ Σ v : V, W v} (c : (familyCorona H X).Walk x x)
    (hc : c.IsCycle) (hno : ∀ z ∈ c.support, ∃ r : V, z = .inl r) :
    (walkLiftBase c hno).IsCycle := by
  rw [Walk.isCycle_def] at hc ⊢
  have htr : (walkLiftBase c hno).IsTrail := by
    refine ⟨?_⟩
    have hnodup := hc.1.edges_nodup
    rw [← walkLiftBase_edges c hno] at hnodup
    exact List.Nodup.of_map _ hnodup
  have hne : walkLiftBase c hno ≠ .nil := by
    intro hnil
    have hs := walkLiftBase_support c hno
    rw [hnil] at hs
    rcases c with _ | ⟨hadj, q⟩
    · exact hc.2.1 rfl
    · have : 1 = (Walk.cons hadj q).support.length := by simpa using congrArg List.length hs
      simp at this
  have htail : (walkLiftBase c hno).support.tail.Nodup := by
    have hs := walkLiftBase_support c hno
    have htail_eq : ((walkLiftBase c hno).support.tail).map Sum.inl = c.support.tail := by
      rw [List.map_tail, hs]
    exact List.Nodup.of_map _ (htail_eq ▸ hc.2.2)
  exact ⟨htr, hne, htail⟩

/-- A family corona `H ∘ X` is acyclic (a forest) if and only if `H` is acyclic and every fiber
`X v` is edgeless. -/
theorem familyCorona_isAcyclic_iff (H : SimpleGraph V) (X : ∀ v, SimpleGraph (W v)) :
    (familyCorona H X).IsAcyclic ↔ H.IsAcyclic ∧ ∀ v, X v = ⊥ := by
  constructor
  · intro hacyc
    refine ⟨hacyc.embedding (familyCoronaBaseEmbedding H X), fun v ↦ ?_⟩
    rw [eq_bot_iff_forall_not_adj]
    intro w₁ w₂ hadj
    let p : (familyCorona H X).Walk (.inl v) (.inl v) :=
      .cons (by simp : (familyCorona H X).Adj (.inl v) (.inr ⟨v, w₁⟩))
        (.cons (by simp [hadj] : (familyCorona H X).Adj (.inr ⟨v, w₁⟩) (.inr ⟨v, w₂⟩))
          (.cons (by simp : (familyCorona H X).Adj (.inr ⟨v, w₂⟩) (.inl v)) .nil))
    have hp : p.IsCycle := by
      have hne : w₁ ≠ w₂ := (X v).ne_of_adj hadj
      simp [p, Walk.isCycle_def, Walk.isTrail_def, hne, Sym2.eq_swap]
    exact hacyc p hp
  · rintro ⟨hH, hX⟩ u c hc
    classical
    have hno_inr : ∀ z ∈ c.support, ∃ x : V, z = .inl x := by
      intro z hz
      rcases z with x | ⟨v, w⟩
      · exact ⟨x, rfl⟩
      · exfalso
        let c' := c.rotate (.inr ⟨v, w⟩) hz
        have hc' : c'.IsCycle := hc.rotate hz
        have hadj1 : (familyCorona H X).Adj (.inr ⟨v, w⟩) c'.snd := c'.adj_snd hc'.not_nil
        have hadj2 : (familyCorona H X).Adj c'.penultimate (.inr ⟨v, w⟩) :=
          c'.adj_penultimate hc'.not_nil
        have hsnd : c'.snd = .inl v := by
          cases h : c'.snd with
          | inl x => rw [h, familyCorona_adj_inr_inl] at hadj1; exact congrArg Sum.inl hadj1.symm
          | inr p =>
            rw [h, familyCorona_adj_inr_inr] at hadj1
            obtain ⟨_, hadjX⟩ := hadj1; rw [hX p.1] at hadjX; exact hadjX.elim
        have hpen : c'.penultimate = .inl v := by
          cases h : c'.penultimate with
          | inl x => rw [h, familyCorona_adj_inl_inr] at hadj2; exact congrArg Sum.inl hadj2
          | inr p =>
            rw [h, familyCorona_adj_inr_inr] at hadj2
            obtain ⟨_, hadjX⟩ := hadj2; rw [hX v] at hadjX; exact hadjX.elim
        exact hc'.snd_ne_penultimate (hsnd.trans hpen.symm)
    exact hH (walkLiftBase c hno_inr) (walkLiftBase_isCycle c hc hno_inr)

/-- A family corona `H ∘ X` is a tree if and only if `H` is a tree and every fiber `X v` is
edgeless. -/
theorem familyCorona_isTree_iff (H : SimpleGraph V) (X : ∀ v, SimpleGraph (W v)) :
    (familyCorona H X).IsTree ↔ H.IsTree ∧ ∀ v, X v = ⊥ := by
  simp only [isTree_iff, familyCorona_connected_iff, familyCorona_isAcyclic_iff]; tauto

end Structural

/-! ### 6. Figure 2 Clique Corona Example -/

section Figure2

/-- Base paw graph `K_3 + v_3 v_4` on `Fin 4` (`0, 1, 2` form a triangle with pendant edge
`2 - 3`). -/
def fig2Base : SimpleGraph (Fin 4) where
  Adj i j :=
    (i = 0 ∧ (j = 1 ∨ j = 2)) ∨ (i = 1 ∧ (j = 0 ∨ j = 2)) ∨
    (i = 2 ∧ (j = 0 ∨ j = 1 ∨ j = 3)) ∨ (i = 3 ∧ j = 2)
  symm.symm i j := by fin_cases i <;> fin_cases j <;> decide
  loopless.irrefl i := by fin_cases i <;> decide

/-- Decidability of adjacency in `fig2Base`. -/
instance instDecidableRelFig2BaseAdj : DecidableRel fig2Base.Adj := fun i j ↦
  inferInstanceAs <| Decidable
    ((i = 0 ∧ (j = 1 ∨ j = 2)) ∨ (i = 1 ∧ (j = 0 ∨ j = 2)) ∨
     (i = 2 ∧ (j = 0 ∨ j = 1 ∨ j = 3)) ∨ (i = 3 ∧ j = 2))

/-- Fiber vertex counts `(3, 2, 3, 2)` for `fig2Fibers`. -/
def fig2Card : Fin 4 → ℕ
  | 0 => 3
  | 1 => 2
  | 2 => 3
  | 3 => 2

/-- Fiber graphs `{K_3, K_2, K_3, 2K_1}` over `Fin 4`. -/
def fig2Fibers : ∀ i : Fin 4, SimpleGraph (Fin (fig2Card i))
  | 0 => ⊤
  | 1 => ⊤
  | 2 => ⊤
  | 3 => ⊥

/-- The 14-vertex family corona `(K_3 + v_3 v_4) ∘ {K_3, K_2, K_3, 2K_1}`. -/
def fig2G : SimpleGraph (Fin 4 ⊕ Σ i : Fin 4, Fin (fig2Card i)) :=
  familyCorona fig2Base fig2Fibers

/-- `fig2G` has `14` vertices (`4 + 3 + 2 + 3 + 2`). -/
theorem card_fig2G_verts : Fintype.card (Fin 4 ⊕ Σ i : Fin 4, Fin (fig2Card i)) = 14 := by
  rw [card_familyCorona_verts, Fintype.card_fin, Fin.sum_univ_four]
  simp only [Fintype.card_fin]
  rfl

private lemma indepNum_bot_fin {n : ℕ} : (⊥ : SimpleGraph (Fin n)).indepNum = n := by
  refine le_antisymm ?_ ?_
  · obtain ⟨s, hs⟩ := (⊥ : SimpleGraph (Fin n)).exists_isNIndepSet_indepNum
    simpa [hs.card_eq] using Finset.card_le_univ s
  · have huniv : (⊥ : SimpleGraph (Fin n)).IsIndepSet
        ((Finset.univ : Finset (Fin n)) : Set (Fin n)) := by simp [IsIndepSet, Set.Pairwise]
    simpa using huniv.card_le_indepNum

/-- Independence number of `fig2G`: `α(fig2G) = 5`. -/
theorem indepNum_fig2G : fig2G.indepNum = 5 := by
  have : ∀ i : Fin 4, Nonempty (Fin (fig2Card i)) := fun i ↦ ⟨⟨0, by fin_cases i <;> decide⟩⟩
  rw [fig2G, indepNum_familyCorona, Fin.sum_univ_four]
  change (⊤ : SimpleGraph (Fin 3)).indepNum + (⊤ : SimpleGraph (Fin 2)).indepNum +
      (⊤ : SimpleGraph (Fin 3)).indepNum + (⊥ : SimpleGraph (Fin 2)).indepNum = 5
  rw [indepNum_top_fin 3, indepNum_top_fin 2, indepNum_bot_fin]
  decide

private lemma coronaPerfectSet_fig2Fibers : coronaPerfectSet fig2Fibers = {1} := by
  ext i
  rw [mem_coronaPerfectSet_iff, Set.mem_singleton_iff]
  fin_cases i
  · change 2 * (⊤ : SimpleGraph (Fin 3)).maxMatchingSize = Fintype.card (Fin 3) ↔ _
    simp [maxMatchingSize_top]
  · change 2 * (⊤ : SimpleGraph (Fin 2)).maxMatchingSize = Fintype.card (Fin 2) ↔ _
    simp [maxMatchingSize_top]
  · change 2 * (⊤ : SimpleGraph (Fin 3)).maxMatchingSize = Fintype.card (Fin 3) ↔ _
    simp [maxMatchingSize_top]
  · change 2 * (⊥ : SimpleGraph (Fin 2)).maxMatchingSize = Fintype.card (Fin 2) ↔ _
    simp [maxMatchingSize_bot]

/-- Matching number of `fig2G`: `μ(fig2G) = 6`. -/
theorem maxMatchingSize_fig2G : fig2G.maxMatchingSize = 6 := by
  rw [fig2G, maxMatchingSize_familyCorona]
  have hbase : (fig2Base.induce (coronaPerfectSet fig2Fibers)).maxMatchingSize = 0 := by
    have hle := (fig2Base.induce (coronaPerfectSet fig2Fibers)).two_mul_maxMatchingSize_le_card
    have hcard : Fintype.card ↑(coronaPerfectSet fig2Fibers) = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨⟨1, by simp [coronaPerfectSet_fig2Fibers]⟩,
        fun ⟨x, hx⟩ ↦ Subtype.ext (by
          rw [coronaPerfectSet_fig2Fibers, Set.mem_singleton_iff] at hx
          exact hx)⟩
    omega
  rw [hbase, zero_add, Fin.sum_univ_four]
  have h0 : (coneGraph (fig2Fibers 0)).maxMatchingSize = 2 := by
    change (coneGraph (⊤ : SimpleGraph (Fin 3))).maxMatchingSize = 2
    rw [maxMatchingSize_coneGraph_of_lt (by simp [maxMatchingSize_top]), maxMatchingSize_top]
    simp
  have h1 : (coneGraph (fig2Fibers 1)).maxMatchingSize = 1 := by
    change (coneGraph (⊤ : SimpleGraph (Fin 2))).maxMatchingSize = 1
    rw [maxMatchingSize_coneGraph_eq_of_two_mul_eq (by simp [maxMatchingSize_top]),
      maxMatchingSize_top]
    simp
  have h2 : (coneGraph (fig2Fibers 2)).maxMatchingSize = 2 := by
    change (coneGraph (⊤ : SimpleGraph (Fin 3))).maxMatchingSize = 2
    rw [maxMatchingSize_coneGraph_of_lt (by simp [maxMatchingSize_top]), maxMatchingSize_top]
    simp
  have h3 : (coneGraph (fig2Fibers 3)).maxMatchingSize = 1 := by
    change (coneGraph (⊥ : SimpleGraph (Fin 2))).maxMatchingSize = 1
    rw [maxMatchingSize_coneGraph_of_lt (by simp [maxMatchingSize_bot]), maxMatchingSize_bot]
  rw [h0, h1, h2, h3]

/-- Sum of independence and matching numbers of `fig2G`: `α(fig2G) + μ(fig2G) = 11`. -/
theorem indepNum_add_maxMatchingSize_fig2G : fig2G.indepNum + fig2G.maxMatchingSize = 11 := by
  rw [indepNum_fig2G, maxMatchingSize_fig2G]

/-- Quantitative deficit witness: `α(fig2G) + μ(fig2G) < |V(fig2G)|`. -/
theorem indepNum_add_maxMatchingSize_fig2G_lt :
    fig2G.indepNum + fig2G.maxMatchingSize <
      Fintype.card (Fin 4 ⊕ Σ i : Fin 4, Fin (fig2Card i)) := by
  rw [indepNum_add_maxMatchingSize_fig2G, card_fig2G_verts]
  omega

end Figure2

end Papers.arxiv_2411_12863
