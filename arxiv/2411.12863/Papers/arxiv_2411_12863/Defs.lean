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

public import PaperLib.Combinatorics.ExtremalGraphTheory.TriangleLinkGraph
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

import PaperLib.Combinatorics.InfiniteMatching.KonigDuality
import TauCeti.Combinatorics.SimpleGraph.Sum

/-!
# Core König–Egerváry Definitions, Fundamental Inequalities, and Basic Examples

Formalization of Section 1, the complete-graph and disjoint-union remarks, the unique almost-perfect
matching decomposition, Lemma 2.9, and the Figure 1 examples
from Vadim E. Levit and Eugen Mandrescu, *On corona of König–Egerváry graphs* (`arXiv:2411.12863`),
under standard Lean axioms.

## Main declarations

- **Core invariants and matching predicates**: `indepCore`, `IsMaximumMatching`, `IsSaturatedBy`,
  `IsPerfectMatchingSet`, `HasPerfectMatching`, `IsAlmostPerfectMatchingSet`,
  `HasAlmostPerfectMatching`, `HasUniquePerfectMatching`, `HasUniqueAlmostPerfectMatching`,
  `IsMatchingCoveredEdge`, `IsMatchingCovered`, together with `_def`, `_iff`, cardinality,
  subgraph-matching bridge, and graph-isomorphism invariance lemmas.
- **Boros–Golumbic–Levit inequalities**: `indepNum_add_maxMatchingSize_le_card`,
  `card_le_indepNum_add_two_mul_maxMatchingSize`.
- **König deficiency and $k$-König–Egerváry graphs**: `konigDeficiency`,
  `indepNum_add_maxMatchingSize_add_konigDeficiency`, `IsKKonigEgervary`, `IsKonigEgervary`,
  `IsOneKonigEgervary`, and `IsBipartite.isKonigEgervary`.
- **Disjoint unions and complete graphs**: `maxMatchingSize_sum`, `konigDeficiency_sum`,
  `indepNum_top`, `maxMatchingSize_top`, `konigDeficiency_top_fin`, complete-graph classifications
  (`isKonigEgervary_top_iff`, `isOneKonigEgervary_top_iff`, `isKKonigEgervary_top_fin_five_six`,
  `isKKonigEgervary_top_fin_seven_eight`, `isKKonigEgervary_top_fin_nine_ten`).
- **Structural characterizations**: `lemma_two_nine`,
  `hasUniqueAlmostPerfectMatching_iff_exists_induce`,
  `hasUniqueAlmostPerfectMatching_iff_exists_iso_sum_unit`.
- **Figure 1 examples**: `fig1G1`, `fig1G2`, `isOneKonigEgervary_fig1G1`,
  `isOneKonigEgervary_fig1G2`, `isKonigEgervary_fig1G1_del_v1`,
  `not_isKonigEgervary_fig1G1_del_v2`, `isKonigEgervary_fig1G2_del_e2`,
  `not_isKonigEgervary_fig1G2_del_e1`.

## Source correspondence

Corresponds to `main.tex`:
- Section 1 (Introduction): core matching/independence definitions, Boros–Golumbic–Levit
  inequalities, König deficiency, $k$-König–Egerváry graphs, and Figure 1.
- Section 2 (Results): complete-graph remarks, unique almost-perfect matching decomposition, and
  `\label{lem3}`.
- Section 3 (Conclusions): $K_5$–$K_{10}$ remarks.

## Formalization Notes

None for the material in this module (`K_5`–`K_{10}` deficiency claims hold as stated).
-/

@[expose] public section

namespace Papers.arxiv_2411_12863

open SimpleGraph

/-! ### 1. Core Definitions and Basic APIs -/

section CoreDefs

variable {V W : Type*}

/-- The intersection $\mathrm{core}(G)$ of all maximum independent sets of a finite graph `G`. -/
noncomputable def indepCore [Fintype V] (G : SimpleGraph V) : Set V :=
  ⋂ s ∈ {s : Finset V | G.IsMaximumIndepSet s}, (s : Set V)

lemma indepCore_def [Fintype V] (G : SimpleGraph V) :
    indepCore G = ⋂ s ∈ {s : Finset V | G.IsMaximumIndepSet s}, (s : Set V) := rfl

@[simp, grind =]
lemma mem_indepCore_iff [Fintype V] (G : SimpleGraph V) (v : V) :
    v ∈ indepCore G ↔ ∀ s : Finset V, G.IsMaximumIndepSet s → v ∈ s := by
  simp [indepCore_def]

lemma indepCore_subset_of_isMaximumIndepSet [Fintype V] {G : SimpleGraph V} {s : Finset V}
    (hs : G.IsMaximumIndepSet s) : indepCore G ⊆ (s : Set V) :=
  fun _ hv ↦ (mem_indepCore_iff G _).mp hv s hs

/-- The independence core of a finite graph is an independent set. -/
theorem isIndepSet_indepCore [Fintype V] (G : SimpleGraph V) : G.IsIndepSet (indepCore G) := by
  obtain ⟨s, hs⟩ := G.maximumIndepSet_exists
  exact hs.isIndepSet.mono (indepCore_subset_of_isMaximumIndepSet hs)

private lemma Iso.isMaximumIndepSet_map_iff [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (s : Finset V) :
    H.IsMaximumIndepSet (s.map e.toEquiv.toEmbedding) ↔ G.IsMaximumIndepSet s := by
  rw [isMaximumIndepSet_iff, isMaximumIndepSet_iff]
  constructor
  · rintro ⟨hind, hmax⟩
    refine ⟨fun a ha b hb hab hadj ↦ ?_, fun t ht ↦ ?_⟩
    · exact hind (Finset.mem_coe.mpr (Finset.mem_map_of_mem _ ha))
        (Finset.mem_coe.mpr (Finset.mem_map_of_mem _ hb))
        (e.injective.ne hab) (e.map_adj_iff.mpr hadj)
    · have ht' : H.IsIndepSet ((t.map e.toEquiv.toEmbedding : Finset W) : Set W) := by
        intro x hx y hy hxy hadj
        rcases Finset.mem_map.mp (Finset.mem_coe.mp hx) with ⟨a, ha, rfl⟩
        rcases Finset.mem_map.mp (Finset.mem_coe.mp hy) with ⟨b, hb, rfl⟩
        exact ht ha hb (fun h ↦ hxy (congrArg e h)) (e.map_adj_iff.mp hadj)
      simpa using hmax (t.map e.toEquiv.toEmbedding) ht'
  · rintro ⟨hind, hmax⟩
    refine ⟨?_, fun t ht ↦ ?_⟩
    · intro x hx y hy hxy hadj
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hx) with ⟨a, ha, rfl⟩
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hy) with ⟨b, hb, rfl⟩
      exact hind ha hb (fun h ↦ hxy (congrArg e h)) (e.map_adj_iff.mp hadj)
    · have ht' : G.IsIndepSet ((t.map e.symm.toEquiv.toEmbedding : Finset V) : Set V) := by
        intro x hx y hy hxy hadj
        rcases Finset.mem_map.mp (Finset.mem_coe.mp hx) with ⟨a, ha, rfl⟩
        rcases Finset.mem_map.mp (Finset.mem_coe.mp hy) with ⟨b, hb, rfl⟩
        exact ht ha hb (fun h ↦ hxy (congrArg e.symm h)) (e.symm.map_adj_iff.mp hadj)
      simpa using hmax (t.map e.symm.toEquiv.toEmbedding) ht'

lemma Iso.mem_indepCore_iff [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (v : V) : e v ∈ indepCore H ↔ v ∈ indepCore G := by
  rw [Papers.arxiv_2411_12863.mem_indepCore_iff, Papers.arxiv_2411_12863.mem_indepCore_iff]
  constructor
  · intro h s hs
    have hm := h (s.map e.toEquiv.toEmbedding) ((Iso.isMaximumIndepSet_map_iff e s).mpr hs)
    rcases Finset.mem_map.mp hm with ⟨w, hw, hew⟩
    exact e.injective hew ▸ hw
  · intro h t ht
    let s := t.map e.symm.toEquiv.toEmbedding
    have hs : G.IsMaximumIndepSet s := by
      have ht' : t = s.map e.toEquiv.toEmbedding := by
        ext w
        simp only [s, Finset.mem_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
        exact ⟨fun hw ↦ ⟨e.symm w, ⟨w, hw, rfl⟩, e.apply_symm_apply w⟩,
          fun ⟨_, ⟨b, hb, hab⟩, ha⟩ ↦ by simpa [← ha, ← hab] using hb⟩
      exact (Iso.isMaximumIndepSet_map_iff e s).mp (ht' ▸ ht)
    have hv := h s hs
    simp only [s, Finset.mem_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv] at hv
    rcases hv with ⟨w, hw, hwe⟩
    simpa [← hwe] using hw

/-- `M : Finset (Sym2 V)` is a **maximum matching** of `G` if it is a matching of `G` whose
cardinality equals `G.maxMatchingSize`. -/
def IsMaximumMatching [Fintype V] (G : SimpleGraph V) (M : Finset (Sym2 V)) : Prop :=
  G.IsMatchingSet (M : Set (Sym2 V)) ∧ M.card = G.maxMatchingSize

lemma isMaximumMatching_def [Fintype V] (G : SimpleGraph V) (M : Finset (Sym2 V)) :
    IsMaximumMatching G M ↔ G.IsMatchingSet (M : Set (Sym2 V)) ∧ M.card = G.maxMatchingSize :=
  Iff.rfl

@[simp, grind =]
lemma isMaximumMatching_iff [Fintype V] (G : SimpleGraph V) (M : Finset (Sym2 V)) :
    IsMaximumMatching G M ↔ G.IsMatchingSet (M : Set (Sym2 V)) ∧ M.card = G.maxMatchingSize :=
  Iff.rfl

/-- Every finite graph admits a maximum matching. -/
lemma exists_isMaximumMatching [Fintype V] (G : SimpleGraph V) :
    ∃ M : Finset (Sym2 V), IsMaximumMatching G M :=
  G.exists_isMatchingSet_card_eq_maxMatchingSize

lemma isMaximumMatching_iff_forall_card_le [Fintype V] (G : SimpleGraph V)
    (M : Finset (Sym2 V)) :
    IsMaximumMatching G M ↔
      G.IsMatchingSet (M : Set (Sym2 V)) ∧
        ∀ N : Finset (Sym2 V), G.IsMatchingSet (N : Set (Sym2 V)) → N.card ≤ M.card := by
  rw [isMaximumMatching_iff]
  refine and_congr_right fun hM ↦ ⟨fun hcard N hN ↦ hcard ▸ hN.card_le_maxMatchingSize, ?_⟩
  intro hmax
  obtain ⟨N, hN, hNcard⟩ := G.exists_isMatchingSet_card_eq_maxMatchingSize
  exact le_antisymm hM.card_le_maxMatchingSize (hNcard ▸ hmax N hN)

/-- A vertex `v` is **saturated** by a matching `M` if `v` belongs to some edge in `M`. -/
def IsSaturatedBy (M : Finset (Sym2 V)) (v : V) : Prop :=
  ∃ e ∈ M, v ∈ e

lemma isSaturatedBy_def (M : Finset (Sym2 V)) (v : V) :
    IsSaturatedBy M v ↔ ∃ e ∈ M, v ∈ e := Iff.rfl

@[simp, grind =]
lemma isSaturatedBy_iff (M : Finset (Sym2 V)) (v : V) :
    IsSaturatedBy M v ↔ ∃ e ∈ M, v ∈ e := Iff.rfl

lemma isSaturatedBy_iff_mem_edgeMatchingVerts [DecidableEq V] (M : Finset (Sym2 V)) (v : V) :
    IsSaturatedBy M v ↔ v ∈ edgeMatchingVerts M :=
  mem_edgeMatchingVerts_iff.symm

/-- Decidability of vertex saturation by a finite matching. -/
instance decidableIsSaturatedBy [DecidableEq V] (M : Finset (Sym2 V)) (v : V) :
    Decidable (IsSaturatedBy M v) :=
  decidable_of_iff' (∃ e ∈ M, v ∈ e) (isSaturatedBy_iff M v)

/-- `M` is a **perfect matching** (as an edge finset) of `G` if `M` is a matching of `G`
saturating every vertex of `G`. -/
def IsPerfectMatchingSet (G : SimpleGraph V) (M : Finset (Sym2 V)) : Prop :=
  G.IsMatchingSet (M : Set (Sym2 V)) ∧ ∀ v : V, IsSaturatedBy M v

lemma isPerfectMatchingSet_def (G : SimpleGraph V) (M : Finset (Sym2 V)) :
    IsPerfectMatchingSet G M ↔ G.IsMatchingSet (M : Set (Sym2 V)) ∧ ∀ v : V, IsSaturatedBy M v :=
  Iff.rfl

@[simp, grind =]
lemma isPerfectMatchingSet_iff (G : SimpleGraph V) (M : Finset (Sym2 V)) :
    IsPerfectMatchingSet G M ↔ G.IsMatchingSet (M : Set (Sym2 V)) ∧ ∀ v : V, IsSaturatedBy M v :=
  Iff.rfl

/-- An edge-finset matching `M` of `G` is perfect if and only if `2 * M.card = Fintype.card V`. -/
theorem isPerfectMatchingSet_iff_card [Fintype V] (G : SimpleGraph V) (M : Finset (Sym2 V)) :
    IsPerfectMatchingSet G M ↔
      G.IsMatchingSet (M : Set (Sym2 V)) ∧ 2 * M.card = Fintype.card V := by
  classical
  rw [isPerfectMatchingSet_iff]
  refine and_congr_right fun hM ↦ ?_
  rw [← hM.card_edgeMatchingVerts]
  constructor
  · intro hsat
    have huniv : edgeMatchingVerts M = Finset.univ :=
      Finset.eq_univ_iff_forall.mpr fun v ↦
        (isSaturatedBy_iff_mem_edgeMatchingVerts M v).mp (hsat v)
    rw [huniv, Finset.card_univ]
  · intro hcard v
    have huniv : edgeMatchingVerts M = Finset.univ :=
      Finset.eq_univ_of_card (edgeMatchingVerts M) (by simpa using hcard)
    exact (isSaturatedBy_iff_mem_edgeMatchingVerts M v).mpr (huniv ▸ Finset.mem_univ v)

/-- A finite graph admits a perfect edge-finset matching if and only if it admits a Mathlib
`Subgraph.IsPerfectMatching`. -/
theorem exists_isPerfectMatchingSet_iff_exists_isPerfectMatching [Finite V] (G : SimpleGraph V) :
    (∃ M, IsPerfectMatchingSet G M) ↔ ∃ M : G.Subgraph, M.IsPerfectMatching := by
  classical
  have : Fintype V := Fintype.ofFinite V
  constructor
  · rintro ⟨M, hM, hsat⟩
    obtain ⟨S, hS, hSedge⟩ := hM.exists_subgraph_isMatching
    refine ⟨S, hS, fun v ↦ ?_⟩
    obtain ⟨e, heM, hve⟩ := hsat v
    have heS : e ∈ S.edgeSet := hSedge ▸ heM
    induction e using Sym2.ind with | _ a b =>
    have hadj : S.Adj a b := heS
    rcases Sym2.mem_iff.mp hve with rfl | rfl
    · exact S.edge_vert hadj
    · exact S.edge_vert hadj.symm
  · rintro ⟨S, hS, hspan⟩
    let M : Finset (Sym2 V) := S.edgeSet.toFinset
    have hMcoe : (M : Set (Sym2 V)) = S.edgeSet := Set.coe_toFinset _
    refine ⟨M, hMcoe ▸ hS.isMatchingSet_edgeSet, fun v ↦ ?_⟩
    obtain ⟨w, hvw, -⟩ := hS (hspan v)
    exact ⟨s(v, w), (Set.mem_toFinset).mpr hvw, Sym2.mem_mk_left v w⟩

/-- `G` **has a perfect matching** if there exists a perfect matching set of `G`. -/
def HasPerfectMatching (G : SimpleGraph V) : Prop :=
  ∃ M, IsPerfectMatchingSet G M

lemma hasPerfectMatching_def (G : SimpleGraph V) :
    HasPerfectMatching G ↔ ∃ M, IsPerfectMatchingSet G M := Iff.rfl

@[simp, grind =]
lemma hasPerfectMatching_iff (G : SimpleGraph V) :
    HasPerfectMatching G ↔ ∃ M, IsPerfectMatchingSet G M := Iff.rfl

/-- A finite graph has a perfect matching iff `2 * G.maxMatchingSize = Fintype.card V`. -/
theorem hasPerfectMatching_iff_maxMatchingSize [Fintype V] (G : SimpleGraph V) :
    HasPerfectMatching G ↔ 2 * G.maxMatchingSize = Fintype.card V := by
  rw [hasPerfectMatching_iff]
  constructor
  · rintro ⟨M, hM⟩
    rw [isPerfectMatchingSet_iff_card] at hM
    have hle : M.card ≤ G.maxMatchingSize := hM.1.card_le_maxMatchingSize
    have hle2 : 2 * G.maxMatchingSize ≤ Fintype.card V := G.two_mul_maxMatchingSize_le_card
    omega
  · intro hcard
    obtain ⟨M, hM, hMc⟩ := G.exists_isMatchingSet_card_eq_maxMatchingSize
    exact ⟨M, (isPerfectMatchingSet_iff_card G M).mpr ⟨hM, hMc.symm ▸ hcard⟩⟩

/-- `M` is an **almost perfect matching** of `G` if `M` is a matching of `G` that leaves a unique
vertex of `G` unsaturated. -/
def IsAlmostPerfectMatchingSet (G : SimpleGraph V) (M : Finset (Sym2 V)) : Prop :=
  G.IsMatchingSet (M : Set (Sym2 V)) ∧ ∃! u : V, ¬ IsSaturatedBy M u

lemma isAlmostPerfectMatchingSet_def (G : SimpleGraph V) (M : Finset (Sym2 V)) :
    IsAlmostPerfectMatchingSet G M ↔
      G.IsMatchingSet (M : Set (Sym2 V)) ∧ ∃! u : V, ¬ IsSaturatedBy M u := Iff.rfl

@[simp, grind =]
lemma isAlmostPerfectMatchingSet_iff (G : SimpleGraph V) (M : Finset (Sym2 V)) :
    IsAlmostPerfectMatchingSet G M ↔
      G.IsMatchingSet (M : Set (Sym2 V)) ∧ ∃! u : V, ¬ IsSaturatedBy M u := Iff.rfl

/-- An edge-finset matching `M` of `G` is almost perfect if and only if
`2 * M.card + 1 = Fintype.card V`. -/
theorem isAlmostPerfectMatchingSet_iff_card [Fintype V] (G : SimpleGraph V)
    (M : Finset (Sym2 V)) :
    IsAlmostPerfectMatchingSet G M ↔
      G.IsMatchingSet (M : Set (Sym2 V)) ∧ 2 * M.card + 1 = Fintype.card V := by
  classical
  rw [isAlmostPerfectMatchingSet_iff]
  refine and_congr_right fun hM ↦ ?_
  let U : Finset V := Finset.univ \ edgeMatchingVerts M
  have hU_mem : ∀ v : V, v ∈ U ↔ ¬ IsSaturatedBy M v := fun v ↦ by simp [U]
  have hU_card : U.card + 2 * M.card = Fintype.card V := by
    rw [← hM.card_edgeMatchingVerts]
    simpa [U] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (edgeMatchingVerts M))
  constructor
  · rintro ⟨u, hu, huniq⟩
    have hUeq : U = {u} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨(hU_mem u).mpr hu, fun y hy ↦ huniq y ((hU_mem y).mp hy)⟩
    rw [hUeq, Finset.card_singleton] at hU_card
    omega
  · intro hcard
    obtain ⟨u, hUeq⟩ := Finset.card_eq_one.mp (by omega : U.card = 1)
    refine ⟨u, (hU_mem u).mp (hUeq ▸ Finset.mem_singleton_self u), fun y hy ↦ ?_⟩
    have hyU : y ∈ U := (hU_mem y).mpr hy
    rw [hUeq, Finset.mem_singleton] at hyU
    exact hyU

/-- `G` **has an almost perfect matching** if there exists an almost perfect matching set of `G`. -/
def HasAlmostPerfectMatching (G : SimpleGraph V) : Prop :=
  ∃ M, IsAlmostPerfectMatchingSet G M

lemma hasAlmostPerfectMatching_def (G : SimpleGraph V) :
    HasAlmostPerfectMatching G ↔ ∃ M, IsAlmostPerfectMatchingSet G M := Iff.rfl

@[simp, grind =]
lemma hasAlmostPerfectMatching_iff (G : SimpleGraph V) :
    HasAlmostPerfectMatching G ↔ ∃ M, IsAlmostPerfectMatchingSet G M := Iff.rfl

/-- A finite graph has an almost perfect matching if and only if
`2 * G.maxMatchingSize + 1 = Fintype.card V`. -/
theorem hasAlmostPerfectMatching_iff_maxMatchingSize [Fintype V] (G : SimpleGraph V) :
    HasAlmostPerfectMatching G ↔ 2 * G.maxMatchingSize + 1 = Fintype.card V := by
  rw [hasAlmostPerfectMatching_iff]
  constructor
  · rintro ⟨M, hM⟩
    rw [isAlmostPerfectMatchingSet_iff_card] at hM
    have hle : M.card ≤ G.maxMatchingSize := hM.1.card_le_maxMatchingSize
    have hle2 : 2 * G.maxMatchingSize ≤ Fintype.card V := G.two_mul_maxMatchingSize_le_card
    omega
  · intro hcard
    obtain ⟨M, hM, hMc⟩ := G.exists_isMatchingSet_card_eq_maxMatchingSize
    exact ⟨M, (isAlmostPerfectMatchingSet_iff_card G M).mpr ⟨hM, hMc.symm ▸ hcard⟩⟩

/-- `G` **has a unique perfect matching** if there is a unique perfect matching set in `G`. -/
def HasUniquePerfectMatching (G : SimpleGraph V) : Prop :=
  ∃! M, IsPerfectMatchingSet G M

lemma hasUniquePerfectMatching_def (G : SimpleGraph V) :
    HasUniquePerfectMatching G ↔ ∃! M, IsPerfectMatchingSet G M := Iff.rfl

@[simp, grind =]
lemma hasUniquePerfectMatching_iff (G : SimpleGraph V) :
    HasUniquePerfectMatching G ↔ ∃! M, IsPerfectMatchingSet G M := Iff.rfl

private lemma existsUnique_iff_of_equiv {α β : Type*} (e : α ≃ β) {P : α → Prop} {Q : β → Prop}
    (hPQ : ∀ a, Q (e a) ↔ P a) : (∃! a, P a) ↔ (∃! b, Q b) := by
  constructor
  · rintro ⟨a, ha, huniq⟩
    refine ⟨e a, (hPQ a).mpr ha, fun b hb ↦ ?_⟩
    rw [← e.apply_symm_apply b, huniq (e.symm b) ((hPQ (e.symm b)).mp (by simpa using hb))]
  · rintro ⟨b, hb, huniq⟩
    refine ⟨e.symm b, (hPQ (e.symm b)).mp (by simpa using hb), fun a ha ↦ ?_⟩
    exact e.injective (by simpa using huniq (e a) ((hPQ a).mpr ha))

private def finset_sym2_map_equiv (e : V ≃ W) : Finset (Sym2 V) ≃ Finset (Sym2 W) where
  toFun M := M.map e.toEmbedding.sym2Map
  invFun N := N.map e.symm.toEmbedding.sym2Map
  left_inv M := by
    dsimp only
    rw [Finset.map_map]
    ext x
    simp [Sym2.map_map]
  right_inv N := by
    dsimp only
    rw [Finset.map_map]
    ext x
    simp [Sym2.map_map]

private lemma isSaturatedBy_map_iff (e : V ≃ W) (M : Finset (Sym2 V)) (v : V) :
    IsSaturatedBy (M.map e.toEmbedding.sym2Map) (e v) ↔ IsSaturatedBy M v := by
  constructor
  · rintro ⟨f, hf, hfv⟩
    rcases Finset.mem_map.mp hf with ⟨a, ha, rfl⟩
    rcases Sym2.mem_map.mp hfv with ⟨u, hu, hue⟩
    exact ⟨a, ha, (e.injective hue) ▸ hu⟩
  · rintro ⟨a, ha, hva⟩
    exact ⟨e.toEmbedding.sym2Map a, Finset.mem_map_of_mem _ ha, Sym2.mem_map.mpr ⟨v, hva, rfl⟩⟩

private lemma isPerfectMatchingSet_map_iff {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (M : Finset (Sym2 V)) :
    IsPerfectMatchingSet H (M.map e.toEquiv.toEmbedding.sym2Map) ↔ IsPerfectMatchingSet G M := by
  rw [isPerfectMatchingSet_iff, isPerfectMatchingSet_iff]
  have hmatch : H.IsMatchingSet ((M.map e.toEquiv.toEmbedding.sym2Map : Finset (Sym2 W)) :
      Set (Sym2 W)) ↔ G.IsMatchingSet (M : Set (Sym2 V)) := by
    simpa [Finset.coe_map] using e.isMatchingSet_image_iff (M : Set (Sym2 V))
  rw [hmatch]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro hsat v
    exact (isSaturatedBy_map_iff e.toEquiv M v).mp (hsat (e v))
  · intro hsat w
    rw [← e.apply_symm_apply w]
    exact (isSaturatedBy_map_iff e.toEquiv M (e.symm w)).mpr (hsat (e.symm w))

private lemma isAlmostPerfectMatchingSet_map_iff {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (M : Finset (Sym2 V)) :
    IsAlmostPerfectMatchingSet H (M.map e.toEquiv.toEmbedding.sym2Map) ↔
      IsAlmostPerfectMatchingSet G M := by
  rw [isAlmostPerfectMatchingSet_iff, isAlmostPerfectMatchingSet_iff]
  have hmatch : H.IsMatchingSet ((M.map e.toEquiv.toEmbedding.sym2Map : Finset (Sym2 W)) :
      Set (Sym2 W)) ↔ G.IsMatchingSet (M : Set (Sym2 V)) := by
    simpa [Finset.coe_map] using e.isMatchingSet_image_iff (M : Set (Sym2 V))
  rw [hmatch]
  refine and_congr_right fun _ ↦ ?_
  exact (existsUnique_iff_of_equiv e.toEquiv fun v ↦
    not_congr (isSaturatedBy_map_iff e.toEquiv M v)).symm

lemma Iso.hasPerfectMatching_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : HasPerfectMatching G ↔ HasPerfectMatching H := by
  constructor
  · rintro ⟨M, hM⟩
    exact ⟨M.map e.toEquiv.toEmbedding.sym2Map, (isPerfectMatchingSet_map_iff e M).mpr hM⟩
  · rintro ⟨N, hN⟩
    exact ⟨N.map e.symm.toEquiv.toEmbedding.sym2Map, (isPerfectMatchingSet_map_iff e.symm N).mpr hN⟩

lemma Iso.hasAlmostPerfectMatching_iff {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) : HasAlmostPerfectMatching G ↔ HasAlmostPerfectMatching H := by
  constructor
  · rintro ⟨M, hM⟩
    exact ⟨M.map e.toEquiv.toEmbedding.sym2Map, (isAlmostPerfectMatchingSet_map_iff e M).mpr hM⟩
  · rintro ⟨N, hN⟩
    exact ⟨N.map e.symm.toEquiv.toEmbedding.sym2Map,
      (isAlmostPerfectMatchingSet_map_iff e.symm N).mpr hN⟩

lemma Iso.hasUniquePerfectMatching_iff {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    HasUniquePerfectMatching G ↔ HasUniquePerfectMatching H :=
  existsUnique_iff_of_equiv (finset_sym2_map_equiv e.toEquiv) fun M ↦
    isPerfectMatchingSet_map_iff e M

/-- `G` **has a unique almost perfect matching** if there is a unique almost perfect matching set
in `G`. -/
def HasUniqueAlmostPerfectMatching (G : SimpleGraph V) : Prop :=
  ∃! M, IsAlmostPerfectMatchingSet G M

lemma hasUniqueAlmostPerfectMatching_def (G : SimpleGraph V) :
    HasUniqueAlmostPerfectMatching G ↔ ∃! M, IsAlmostPerfectMatchingSet G M := Iff.rfl

@[simp, grind =]
lemma hasUniqueAlmostPerfectMatching_iff (G : SimpleGraph V) :
    HasUniqueAlmostPerfectMatching G ↔ ∃! M, IsAlmostPerfectMatchingSet G M := Iff.rfl

lemma Iso.hasUniqueAlmostPerfectMatching_iff {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    HasUniqueAlmostPerfectMatching G ↔ HasUniqueAlmostPerfectMatching H :=
  existsUnique_iff_of_equiv (finset_sym2_map_equiv e.toEquiv) fun M ↦
    isAlmostPerfectMatchingSet_map_iff e M

/-- An edge `e` of `G` is **matching covered** if it belongs to some maximum matching of `G`. -/
def IsMatchingCoveredEdge [Fintype V] (G : SimpleGraph V) (e : Sym2 V) : Prop :=
  ∃ M, IsMaximumMatching G M ∧ e ∈ M

lemma isMatchingCoveredEdge_def [Fintype V] (G : SimpleGraph V) (e : Sym2 V) :
    IsMatchingCoveredEdge G e ↔ ∃ M, IsMaximumMatching G M ∧ e ∈ M := Iff.rfl

@[simp, grind =]
lemma isMatchingCoveredEdge_iff [Fintype V] (G : SimpleGraph V) (e : Sym2 V) :
    IsMatchingCoveredEdge G e ↔ ∃ M, IsMaximumMatching G M ∧ e ∈ M := Iff.rfl

/-- A graph `G` is **matching covered** if every edge of `G` is matching covered. -/
def IsMatchingCovered [Fintype V] (G : SimpleGraph V) : Prop :=
  ∀ e ∈ G.edgeSet, IsMatchingCoveredEdge G e

lemma isMatchingCovered_def [Fintype V] (G : SimpleGraph V) :
    IsMatchingCovered G ↔ ∀ e ∈ G.edgeSet, IsMatchingCoveredEdge G e := Iff.rfl

@[simp, grind =]
lemma isMatchingCovered_iff [Fintype V] (G : SimpleGraph V) :
    IsMatchingCovered G ↔ ∀ e ∈ G.edgeSet, IsMatchingCoveredEdge G e := Iff.rfl

end CoreDefs

/-! ### 2. Boros–Golumbic–Levit Fundamental Inequality -/

section FundamentalInequality

variable {V : Type*}

/-- **Boros–Golumbic–Levit lower bound**: for every finite graph `G`,
$\alpha(G) + \mu(G) \le |V(G)|$. -/
theorem indepNum_add_maxMatchingSize_le_card [Fintype V] (G : SimpleGraph V) :
    G.indepNum + G.maxMatchingSize ≤ Fintype.card V := by
  classical
  obtain ⟨S, hS⟩ := G.maximumIndepSet_exists
  obtain ⟨M, hM, hMcard⟩ := G.exists_isMatchingSet_card_eq_maxMatchingSize
  have hScard : S.card = G.indepNum := G.maximumIndepSet_card_eq_indepNum S hS
  have he_ge_one : ∀ e ∈ M, 1 ≤ (e.toFinset \ S).card := by
    intro e heM
    have he2 : e.toFinset.card = 2 := Sym2.card_toFinset_of_not_isDiag e (hM.not_isDiag heM)
    have hinter_le : (e.toFinset ∩ S).card ≤ 1 := by
      rw [Finset.card_le_one]; intro a ha b hb; by_contra hab
      rw [Finset.mem_inter, Sym2.mem_toFinset] at ha hb
      induction e using Sym2.ind with | _ x y =>
      have hadj : G.Adj x y := hM.1 heM
      simp only [Sym2.mem_iff] at ha hb
      rcases ha.1 with rfl | rfl <;> rcases hb.1 with rfl | rfl
      · exact hab rfl
      · exact hS.isIndepSet ha.2 hb.2 hab hadj
      · exact hS.isIndepSet ha.2 hb.2 hab hadj.symm
      · exact hab rfl
    have hsplit : (e.toFinset \ S).card + (e.toFinset ∩ S).card = e.toFinset.card :=
      Finset.card_sdiff_add_card_inter e.toFinset S
    omega
  have hdisj : Set.Pairwise (M : Set (Sym2 V)) fun e₁ e₂ ↦
      Disjoint (e₁.toFinset \ S) (e₂.toFinset \ S) := by
    intro e₁ he₁ e₂ he₂ hne
    refine Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
    rw [Finset.mem_sdiff, Sym2.mem_toFinset] at hv₁ hv₂
    exact Set.disjoint_left.mp (hM.2 he₁ he₂ hne) hv₁.1 hv₂.1
  have hM_le : M.card ≤ (Finset.univ \ S).card := by
    calc M.card = ∑ _e ∈ M, 1 := by simp
      _ ≤ ∑ e ∈ M, (e.toFinset \ S).card := Finset.sum_le_sum fun e he ↦ he_ge_one e he
      _ = (M.biUnion fun e ↦ e.toFinset \ S).card := (Finset.card_biUnion hdisj).symm
      _ ≤ (Finset.univ \ S).card := Finset.card_le_card (Finset.biUnion_subset.mpr fun e _ v hv ↦
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, (Finset.mem_sdiff.mp hv).2⟩)
  have hS_add : (Finset.univ \ S).card + S.card = Fintype.card V := by
    simpa using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
  omega

/-- **Boros–Golumbic–Levit upper bound**: for every finite graph `G`,
$|V(G)| \le \alpha(G) + 2\mu(G)$. -/
theorem card_le_indepNum_add_two_mul_maxMatchingSize [Fintype V] (G : SimpleGraph V) :
    Fintype.card V ≤ G.indepNum + 2 * G.maxMatchingSize := by
  classical
  obtain ⟨M, hM, hMcard⟩ := G.exists_isMatchingSet_card_eq_maxMatchingSize
  have hind : G.IsIndepSet (edgeMatchingVerts M : Set V)ᶜ :=
    isIndepSet_compl_edgeMatchingVerts_of_card_eq_maxMatchingSize hM hMcard
  let I : Finset V := Finset.univ \ edgeMatchingVerts M
  have hIcoe : (I : Set V) = (edgeMatchingVerts M : Set V)ᶜ := by ext v; simp [I]
  have hI_le : I.card ≤ G.indepNum := (hIcoe ▸ hind).card_le_indepNum
  have hsum : I.card + (edgeMatchingVerts M).card = Fintype.card V := by
    simpa [I] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (edgeMatchingVerts M))
  have hMvert : (edgeMatchingVerts M).card = 2 * G.maxMatchingSize := by
    rw [hM.card_edgeMatchingVerts, hMcard]
  omega

end FundamentalInequality

/-! ### 3. König Deficiency and `k`-König–Egerváry Graphs -/

section KonigDeficiency

variable {V W : Type*}

/-- The **König deficiency** $\kappa(G) = |V(G)| - (\alpha(G) + \mu(G))$ of a finite graph `G`. -/
noncomputable def konigDeficiency [Fintype V] (G : SimpleGraph V) : ℕ :=
  Fintype.card V - (G.indepNum + G.maxMatchingSize)

lemma konigDeficiency_def [Fintype V] (G : SimpleGraph V) :
    konigDeficiency G = Fintype.card V - (G.indepNum + G.maxMatchingSize) := rfl

/-- Guarded non-truncating identity $\alpha(G) + \mu(G) + \kappa(G) = |V(G)|$. -/
theorem indepNum_add_maxMatchingSize_add_konigDeficiency [Fintype V] (G : SimpleGraph V) :
    G.indepNum + G.maxMatchingSize + konigDeficiency G = Fintype.card V := by
  rw [konigDeficiency_def]; have hle := indepNum_add_maxMatchingSize_le_card G; omega

lemma konigDeficiency_le_maxMatchingSize [Fintype V] (G : SimpleGraph V) :
    konigDeficiency G ≤ G.maxMatchingSize := by
  have h1 := indepNum_add_maxMatchingSize_add_konigDeficiency G
  have h2 := card_le_indepNum_add_two_mul_maxMatchingSize G; omega

lemma Iso.konigDeficiency_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : konigDeficiency G = konigDeficiency H := by
  rw [konigDeficiency_def, konigDeficiency_def, indepNum_congr e, maxMatchingSize_congr e,
    e.card_eq]

/-- A finite graph `G` is **$k$-König–Egerváry** if its König deficiency equals `k`. -/
def IsKKonigEgervary [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  konigDeficiency G = k

lemma isKKonigEgervary_def [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    IsKKonigEgervary G k ↔ konigDeficiency G = k := Iff.rfl

@[simp, grind =]
lemma isKKonigEgervary_iff [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    IsKKonigEgervary G k ↔ konigDeficiency G = k := Iff.rfl

theorem isKKonigEgervary_iff_eq [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    IsKKonigEgervary G k ↔ G.indepNum + G.maxMatchingSize + k = Fintype.card V := by
  rw [isKKonigEgervary_iff]; have h := indepNum_add_maxMatchingSize_add_konigDeficiency G; omega

lemma Iso.isKKonigEgervary_iff [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (k : ℕ) : IsKKonigEgervary G k ↔ IsKKonigEgervary H k := by
  rw [isKKonigEgervary_def, isKKonigEgervary_def, Iso.konigDeficiency_eq e]

/-- A finite graph `G` is **König–Egerváry** if $\alpha(G) + \mu(G) = |V(G)|$. -/
def IsKonigEgervary [Fintype V] (G : SimpleGraph V) : Prop :=
  G.indepNum + G.maxMatchingSize = Fintype.card V

lemma isKonigEgervary_def [Fintype V] (G : SimpleGraph V) :
    IsKonigEgervary G ↔ G.indepNum + G.maxMatchingSize = Fintype.card V := Iff.rfl

@[simp, grind =]
lemma isKonigEgervary_iff [Fintype V] (G : SimpleGraph V) :
    IsKonigEgervary G ↔ G.indepNum + G.maxMatchingSize = Fintype.card V := Iff.rfl

theorem isKonigEgervary_iff_isKKonigEgervary_zero [Fintype V] (G : SimpleGraph V) :
    IsKonigEgervary G ↔ IsKKonigEgervary G 0 := by
  rw [isKonigEgervary_iff, isKKonigEgervary_iff_eq, add_zero]

lemma Iso.isKonigEgervary_iff [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : IsKonigEgervary G ↔ IsKonigEgervary H := by
  rw [isKonigEgervary_iff_isKKonigEgervary_zero, isKonigEgervary_iff_isKKonigEgervary_zero,
    Iso.isKKonigEgervary_iff e 0]

/-- A finite graph `G` is **$1$-König–Egerváry** if $\alpha(G) + \mu(G) + 1 = |V(G)|$. -/
def IsOneKonigEgervary [Fintype V] (G : SimpleGraph V) : Prop :=
  G.indepNum + G.maxMatchingSize + 1 = Fintype.card V

lemma isOneKonigEgervary_def [Fintype V] (G : SimpleGraph V) :
    IsOneKonigEgervary G ↔ G.indepNum + G.maxMatchingSize + 1 = Fintype.card V := Iff.rfl

@[simp, grind =]
lemma isOneKonigEgervary_iff [Fintype V] (G : SimpleGraph V) :
    IsOneKonigEgervary G ↔ G.indepNum + G.maxMatchingSize + 1 = Fintype.card V := Iff.rfl

theorem isOneKonigEgervary_iff_isKKonigEgervary_one [Fintype V] (G : SimpleGraph V) :
    IsOneKonigEgervary G ↔ IsKKonigEgervary G 1 := by
  rw [isOneKonigEgervary_iff, isKKonigEgervary_iff_eq]

theorem isOneKonigEgervary_iff_card_sub_one [Fintype V] (G : SimpleGraph V) :
    IsOneKonigEgervary G ↔
      1 ≤ Fintype.card V ∧ G.indepNum + G.maxMatchingSize = Fintype.card V - 1 := by
  rw [isOneKonigEgervary_iff]; omega

lemma Iso.isOneKonigEgervary_iff [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : IsOneKonigEgervary G ↔ IsOneKonigEgervary H := by
  rw [isOneKonigEgervary_iff_isKKonigEgervary_one, isOneKonigEgervary_iff_isKKonigEgervary_one,
    Iso.isKKonigEgervary_iff e 1]

/-- Every finite bipartite graph is a König–Egerváry graph. -/
theorem IsBipartite.isKonigEgervary [Fintype V] {G : SimpleGraph V} (hG : G.IsBipartite) :
    IsKonigEgervary G := by
  classical
  obtain ⟨M, C, hM, hC, hCM, hxor⟩ := hG.exists_isMatching_isVertexCover_of_finite
  obtain ⟨e⟩ := hM.nonempty_equiv_of_subset_verts_of_xor hCM hxor
  let Cfin : Finset V := C.toFinset
  let Mfin : Finset (Sym2 V) := M.edgeSet.toFinset
  have hCcard : Cfin.card = Mfin.card := by
    simpa [Cfin, Mfin, Fintype.card_coe] using Fintype.card_congr e
  have hMset : G.IsMatchingSet (Mfin : Set (Sym2 V)) := by
    simpa [Mfin] using hM.isMatchingSet_edgeSet
  have hMle : Mfin.card ≤ G.maxMatchingSize := hMset.card_le_maxMatchingSize
  let Ifin : Finset V := Finset.univ \ Cfin
  have hIcoe : (Ifin : Set V) = Cᶜ := by ext v; simp [Ifin, Cfin]
  have hIle : Ifin.card ≤ G.indepNum :=
    (hIcoe ▸ isIndepSet_compl_iff_isVertexCover.mpr hC).card_le_indepNum
  have hsum : Ifin.card + Cfin.card = Fintype.card V := by
    simpa [Ifin] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Cfin)
  have hle := indepNum_add_maxMatchingSize_le_card G
  rw [isKonigEgervary_iff]
  omega

/-- Every edgeless finite graph is König–Egerváry. -/
theorem isKonigEgervary_bot [Fintype V] : IsKonigEgervary (⊥ : SimpleGraph V) :=
  IsBipartite.isKonigEgervary (IsBipartite.bot V)

end KonigDeficiency

/-! ### 4. Disjoint Unions, Complete Graphs, Lemma 2.9, and Unique Almost-Perfect Matchings -/

section SumTopAndLemmas

variable {V W : Type*}

/-- The maximum matching size is additive under disjoint union of finite graphs. -/
theorem maxMatchingSize_sum [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).maxMatchingSize = G.maxMatchingSize + H.maxMatchingSize := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨M, hM, hMcard⟩ := (G ⊕g H).exists_isMatchingSet_card_eq_maxMatchingSize
    let fL : Sym2 V → Sym2 (V ⊕ W) := Sym2.map Sum.inl
    let fR : Sym2 W → Sym2 (V ⊕ W) := Sym2.map Sum.inr
    let M₁ : Finset (Sym2 V) := M.preimage fL (Sym2.map.injective Sum.inl_injective).injOn
    let M₂ : Finset (Sym2 W) := M.preimage fR (Sym2.map.injective Sum.inr_injective).injOn
    have hM₁ : G.IsMatchingSet (M₁ : Set (Sym2 V)) := by
      refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ Set.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_⟩
      · have hmem : fL e ∈ (G ⊕g H).edgeSet := hM.1 (Finset.mem_preimage.mp he)
        induction e using Sym2.ind with | _ a b => exact (sum_adj_inl (G := G) (H := H)).mp hmem
      · exact Set.disjoint_left.mp (hM.2 (Finset.mem_preimage.mp he₁)
          (Finset.mem_preimage.mp he₂) ((Sym2.map.injective Sum.inl_injective).ne hne))
          (Sym2.mem_map.mpr ⟨v, hv₁, rfl⟩) (Sym2.mem_map.mpr ⟨v, hv₂, rfl⟩)
    have hM₂ : H.IsMatchingSet (M₂ : Set (Sym2 W)) := by
      refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ Set.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_⟩
      · have hmem : fR e ∈ (G ⊕g H).edgeSet := hM.1 (Finset.mem_preimage.mp he)
        induction e using Sym2.ind with | _ a b => exact (sum_adj_inr (G := G) (H := H)).mp hmem
      · exact Set.disjoint_left.mp (hM.2 (Finset.mem_preimage.mp he₁)
          (Finset.mem_preimage.mp he₂) ((Sym2.map.injective Sum.inr_injective).ne hne))
          (Sym2.mem_map.mpr ⟨w, hw₁, rfl⟩) (Sym2.mem_map.mpr ⟨w, hw₂, rfl⟩)
    have hsub : M ⊆ M₁.image fL ∪ M₂.image fR := by
      intro e heM; have heE : e ∈ (G ⊕g H).edgeSet := hM.1 heM
      induction e using Sym2.ind with | _ x y =>
      rcases x with a | a <;> rcases y with b | b
      · exact Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨s(a, b), Finset.mem_preimage.mpr heM, rfl⟩)
      · exact absurd heE (by simp)
      · exact absurd heE (by simp)
      · exact Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨s(a, b), Finset.mem_preimage.mpr heM, rfl⟩)
    calc (G ⊕g H).maxMatchingSize = M.card := hMcard.symm
      _ ≤ (M₁.image fL ∪ M₂.image fR).card := Finset.card_le_card hsub
      _ ≤ (M₁.image fL).card + (M₂.image fR).card := Finset.card_union_le _ _
      _ ≤ M₁.card + M₂.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ ≤ G.maxMatchingSize + H.maxMatchingSize :=
        Nat.add_le_add hM₁.card_le_maxMatchingSize hM₂.card_le_maxMatchingSize
  · obtain ⟨M₁, hM₁, hM₁card⟩ := G.exists_isMatchingSet_card_eq_maxMatchingSize
    obtain ⟨M₂, hM₂, hM₂card⟩ := H.exists_isMatchingSet_card_eq_maxMatchingSize
    let embL : Sym2 V ↪ Sym2 (V ⊕ W) := ⟨Sym2.map Sum.inl, Sym2.map.injective Sum.inl_injective⟩
    let embR : Sym2 W ↪ Sym2 (V ⊕ W) := ⟨Sym2.map Sum.inr, Sym2.map.injective Sum.inr_injective⟩
    have hdisj_LR : Disjoint (M₁.map embL) (M₂.map embR) := by
      refine Finset.disjoint_left.mpr fun e h1 h2 ↦ ?_
      rcases Finset.mem_map.mp h1 with ⟨a, _, rfl⟩; rcases Finset.mem_map.mp h2 with ⟨b, _, hab⟩
      induction a using Sym2.ind; induction b using Sym2.ind
      simp only [embL, embR, Function.Embedding.coeFn_mk, Sym2.map_mk, Sym2.eq_iff] at hab
      rcases hab with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h
    let M : Finset (Sym2 (V ⊕ W)) := M₁.map embL ∪ M₂.map embR
    have hM : (G ⊕g H).IsMatchingSet (M : Set (Sym2 (V ⊕ W))) := by
      refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_⟩
      · rcases Finset.mem_union.mp (Finset.mem_coe.mp he) with h | h <;>
          rcases Finset.mem_map.mp h with ⟨a, ha, rfl⟩ <;> induction a using Sym2.ind
        · exact (sum_adj_inl (G := G) (H := H)).mpr (hM₁.1 ha)
        · exact (sum_adj_inr (G := G) (H := H)).mpr (hM₂.1 ha)
      · rcases Finset.mem_union.mp (Finset.mem_coe.mp he₁) with h1 | h1 <;>
          rcases Finset.mem_union.mp (Finset.mem_coe.mp he₂) with h2 | h2 <;>
          rcases Finset.mem_map.mp h1 with ⟨a₁, ha₁, rfl⟩ <;>
          rcases Finset.mem_map.mp h2 with ⟨a₂, ha₂, rfl⟩ <;>
          obtain ⟨v₁, hv₁, rfl⟩ := Sym2.mem_map.mp hz₁ <;>
          obtain ⟨v₂, hv₂, hv_eq⟩ := Sym2.mem_map.mp hz₂
        · exact Set.disjoint_left.mp (hM₁.2 ha₁ ha₂ fun h ↦ hne (congrArg embL h))
            hv₁ ((Sum.inl.inj hv_eq) ▸ hv₂)
        · cases hv_eq
        · cases hv_eq
        · exact Set.disjoint_left.mp (hM₂.2 ha₁ ha₂ fun h ↦ hne (congrArg embR h))
            hv₁ ((Sum.inr.inj hv_eq) ▸ hv₂)
    calc G.maxMatchingSize + H.maxMatchingSize = M₁.card + M₂.card := by rw [hM₁card, hM₂card]
      _ = M.card := by rw [Finset.card_union_of_disjoint hdisj_LR, Finset.card_map, Finset.card_map]
      _ ≤ (G ⊕g H).maxMatchingSize := hM.card_le_maxMatchingSize

/-- König deficiency is additive under disjoint union of finite graphs. -/
theorem konigDeficiency_sum [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W) :
    konigDeficiency (G ⊕g H) = konigDeficiency G + konigDeficiency H := by
  have h1 := indepNum_add_maxMatchingSize_add_konigDeficiency G
  have h2 := indepNum_add_maxMatchingSize_add_konigDeficiency H
  have h3 := indepNum_add_maxMatchingSize_add_konigDeficiency (G ⊕g H)
  rw [SimpleGraph.indepNum_sum, maxMatchingSize_sum, Fintype.card_sum] at h3; omega

theorem isKonigEgervary_sum_iff [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W) :
    IsKonigEgervary (G ⊕g H) ↔ IsKonigEgervary G ∧ IsKonigEgervary H := by
  simp only [isKonigEgervary_iff_isKKonigEgervary_zero, isKKonigEgervary_iff, konigDeficiency_sum]
  omega

/-- Independence number of a complete graph. -/
theorem indepNum_top [Fintype V] :
    (⊤ : SimpleGraph V).indepNum = if 0 < Fintype.card V then 1 else 0 := by
  classical
  split_ifs with hpos
  · refine le_antisymm ?_ ?_
    · obtain ⟨s, hs⟩ := (⊤ : SimpleGraph V).maximumIndepSet_exists
      rw [← (⊤ : SimpleGraph V).maximumIndepSet_card_eq_indepNum s hs, Finset.card_le_one]
      intro a ha b hb; by_contra hab; exact hs.isIndepSet ha hb hab hab
    · obtain ⟨v⟩ := Fintype.card_pos_iff.mp hpos
      have h1 : (⊤ : SimpleGraph V).IsIndepSet (({v} : Finset V) : Set V) := by simp [IsIndepSet]
      simpa using h1.card_le_indepNum
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp (by omega)
    rw [← cliqueNum_compl]; exact cliqueNum_of_isEmpty (⊤ : SimpleGraph V)ᶜ

/-- Independence number of `K_n` on `Fin n`. -/
theorem indepNum_top_fin (n : ℕ) :
    (⊤ : SimpleGraph (Fin n)).indepNum = if 0 < n then 1 else 0 := by
  rw [indepNum_top, Fintype.card_fin]

/-- Maximum matching size of a complete graph: $\mu(K_n) = \lfloor n / 2 \rfloor$. -/
theorem maxMatchingSize_top [Fintype V] :
    (⊤ : SimpleGraph V).maxMatchingSize = Fintype.card V / 2 := by
  classical
  refine le_antisymm (by have h := (⊤ : SimpleGraph V).two_mul_maxMatchingSize_le_card; omega) ?_
  let eIso : (⊤ : SimpleGraph V) ≃g (⊤ : SimpleGraph (Fin (Fintype.card V))) :=
    Iso.completeGraph (Fintype.equivFin V)
  rw [maxMatchingSize_congr eIso]
  let g : Fin (Fintype.card V / 2) → Sym2 (Fin (Fintype.card V)) := fun i ↦
    s(⟨2 * i.1, by omega⟩, ⟨2 * i.1 + 1, by omega⟩)
  have hg_inj : Function.Injective g := fun i j hij ↦ by
    simp only [g, Sym2.eq_iff, Fin.ext_iff] at hij
    rcases hij with ⟨h, -⟩ | ⟨h, -⟩ <;> exact Fin.ext (by omega)
  let M : Finset (Sym2 (Fin (Fintype.card V))) := Finset.univ.map ⟨g, hg_inj⟩
  have hM : (⊤ : SimpleGraph (Fin (Fintype.card V))).IsMatchingSet
      (M : Set (Sym2 (Fin (Fintype.card V)))) := by
    refine ⟨fun x hx ↦ ?_, fun x₁ hx₁ x₂ hx₂ hne ↦ Set.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_⟩
    · rcases Finset.mem_map.mp (Finset.mem_coe.mp hx) with ⟨i, _, rfl⟩; simp [g, Fin.ext_iff]
    · rcases Finset.mem_map.mp (Finset.mem_coe.mp hx₁) with ⟨i, _, rfl⟩
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hx₂) with ⟨j, _, rfl⟩
      simp only [g, SetLike.mem_coe] at hv₁ hv₂
      have hij : i = j := by
        rcases Sym2.mem_iff.mp hv₁ with h1 | h1 <;> rcases Sym2.mem_iff.mp hv₂ with h2 | h2 <;>
          exact Fin.ext (by
            have h1' := congrArg Fin.val h1; have h2' := congrArg Fin.val h2
            dsimp at h1' h2'; omega)
      exact hne (congrArg g hij)
  calc Fintype.card V / 2 = (Finset.univ : Finset (Fin (Fintype.card V / 2))).card := by simp
    _ = M.card := (Finset.card_map _).symm
    _ ≤ (⊤ : SimpleGraph (Fin (Fintype.card V))).maxMatchingSize := hM.card_le_maxMatchingSize

/-- König deficiency of a complete graph: `κ(K_n) = (n - 1) / 2`. -/
theorem konigDeficiency_top [Fintype V] :
    konigDeficiency (⊤ : SimpleGraph V) = (Fintype.card V - 1) / 2 := by
  rw [konigDeficiency_def, indepNum_top, maxMatchingSize_top]
  by_cases h : 0 < Fintype.card V
  · simp [h]; omega
  · have hc : Fintype.card V = 0 := by omega
    simp [hc]

/-- König deficiency of `K_n` on `Fin n`. -/
theorem konigDeficiency_top_fin (n : ℕ) :
    konigDeficiency (⊤ : SimpleGraph (Fin n)) = (n - 1) / 2 := by
  rw [konigDeficiency_top, Fintype.card_fin]

theorem isKonigEgervary_top_iff [Fintype V] :
    IsKonigEgervary (⊤ : SimpleGraph V) ↔ Fintype.card V ≤ 2 := by
  rw [isKonigEgervary_iff_isKKonigEgervary_zero, isKKonigEgervary_iff, konigDeficiency_top]; omega

theorem isKonigEgervary_top_fin_iff_of_pos {n : ℕ} (hn : 0 < n) :
    IsKonigEgervary (⊤ : SimpleGraph (Fin n)) ↔ n = 1 ∨ n = 2 := by
  rw [isKonigEgervary_top_iff, Fintype.card_fin]; omega

/-- The empty graph `K_0` is König–Egerváry. -/
theorem isKonigEgervary_top_fin_zero : IsKonigEgervary (⊤ : SimpleGraph (Fin 0)) := by
  rw [isKonigEgervary_top_iff, Fintype.card_fin]; omega

theorem isOneKonigEgervary_top_iff [Fintype V] :
    IsOneKonigEgervary (⊤ : SimpleGraph V) ↔ Fintype.card V = 3 ∨ Fintype.card V = 4 := by
  rw [isOneKonigEgervary_iff_isKKonigEgervary_one, isKKonigEgervary_iff, konigDeficiency_top]; omega

theorem isOneKonigEgervary_top_fin_iff (n : ℕ) :
    IsOneKonigEgervary (⊤ : SimpleGraph (Fin n)) ↔ n = 3 ∨ n = 4 := by
  rw [isOneKonigEgervary_top_iff, Fintype.card_fin]

/-- `K_5` and `K_6` are `2`-König–Egerváry. -/
theorem isKKonigEgervary_top_fin_five_six :
    IsKKonigEgervary (⊤ : SimpleGraph (Fin 5)) 2 ∧
      IsKKonigEgervary (⊤ : SimpleGraph (Fin 6)) 2 := by
  simp [isKKonigEgervary_iff, konigDeficiency_top_fin]

/-- `K_7` and `K_8` are `3`-König–Egerváry. -/
theorem isKKonigEgervary_top_fin_seven_eight :
    IsKKonigEgervary (⊤ : SimpleGraph (Fin 7)) 3 ∧
      IsKKonigEgervary (⊤ : SimpleGraph (Fin 8)) 3 := by
  simp [isKKonigEgervary_iff, konigDeficiency_top_fin]

/-- `K_9` and `K_{10}` are `4`-König–Egerváry. -/
theorem isKKonigEgervary_top_fin_nine_ten :
    IsKKonigEgervary (⊤ : SimpleGraph (Fin 9)) 4 ∧
      IsKKonigEgervary (⊤ : SimpleGraph (Fin 10)) 4 := by
  simp [isKKonigEgervary_iff, konigDeficiency_top_fin]

theorem maxMatchingSize_ge_card_sub_one_iff [Fintype V] (G : SimpleGraph V) :
    (Fintype.card V : ℤ) - 1 ≤ (G.maxMatchingSize : ℤ) ↔ G = ⊤ ∧ Fintype.card V ≤ 2 := by
  classical
  constructor
  · intro h
    have h2 : 2 * G.maxMatchingSize ≤ Fintype.card V := G.two_mul_maxMatchingSize_le_card
    have hcard : Fintype.card V ≤ 2 := by omega
    refine ⟨?_, hcard⟩
    ext u v
    refine ⟨fun huv ↦ huv.ne, fun huv ↦ ?_⟩
    have hne2 : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨u, v, huv⟩
    have hc2 : Fintype.card V = 2 := by omega
    have hmu1 : 1 ≤ G.maxMatchingSize := by omega
    obtain ⟨M, hM, hMc⟩ := G.exists_isMatchingSet_card_eq_maxMatchingSize
    obtain ⟨e, heM⟩ := Finset.card_pos.mp (hMc ▸ hmu1)
    have heE : e ∈ G.edgeSet := hM.1 heM
    induction e using Sym2.ind with | _ a b =>
    have hab : a ≠ b := heE.ne
    have hmem_pair : ∀ x : V, x = a ∨ x = b := fun x ↦ by
      by_contra hnot; push Not at hnot
      have hle : ({a, b, x} : Finset V).card ≤ Fintype.card V := Finset.card_le_univ _
      have hc3 : ({a, b, x} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hab, hnot.1.symm]),
          Finset.card_pair hnot.2.symm]
      omega
    rcases hmem_pair u with rfl | rfl <;> rcases hmem_pair v with rfl | rfl
    · exact (huv rfl).elim
    · exact heE
    · exact heE.symm
    · exact (huv rfl).elim
  · rintro ⟨rfl, hcard⟩; rw [maxMatchingSize_top]; omega

/-- A finite graph satisfies $n(G)/2 \ge \mu(G) \ge n(G) - 1$ if and only if it is isomorphic to
$K_0$, $K_1$, or $K_2$. -/
theorem lemma_two_nine [Fintype V] (G : SimpleGraph V) :
    ((Fintype.card V : ℤ) - 1 ≤ (G.maxMatchingSize : ℤ) ∧
      2 * G.maxMatchingSize ≤ Fintype.card V) ↔
      Nonempty (G ≃g (⊤ : SimpleGraph (Fin 0))) ∨
      Nonempty (G ≃g (⊤ : SimpleGraph (Fin 1))) ∨
      Nonempty (G ≃g (⊤ : SimpleGraph (Fin 2))) := by
  constructor
  · rintro ⟨h1, _⟩
    obtain ⟨rfl, hc⟩ := (maxMatchingSize_ge_card_sub_one_iff G).mp h1
    have hcases : Fintype.card V = 0 ∨ Fintype.card V = 1 ∨ Fintype.card V = 2 := by omega
    rcases hcases with h0 | h1' | h2'
    · exact Or.inl ⟨Iso.completeGraph (Fintype.equivFinOfCardEq h0)⟩
    · exact Or.inr (Or.inl ⟨Iso.completeGraph (Fintype.equivFinOfCardEq h1')⟩)
    · exact Or.inr (Or.inr ⟨Iso.completeGraph (Fintype.equivFinOfCardEq h2')⟩)
  · rintro (h | h | h) <;> obtain ⟨e⟩ := h
    · have hc : Fintype.card V = 0 := by simpa using e.card_eq
      have hm : G.maxMatchingSize = 0 := by rw [maxMatchingSize_congr e, maxMatchingSize_top]; simp
      omega
    · have hc : Fintype.card V = 1 := by simpa using e.card_eq
      have hm : G.maxMatchingSize = 0 := by rw [maxMatchingSize_congr e, maxMatchingSize_top]; simp
      omega
    · have hc : Fintype.card V = 2 := by simpa using e.card_eq
      have hm : G.maxMatchingSize = 1 := by rw [maxMatchingSize_congr e, maxMatchingSize_top]; simp
      omega

private lemma card_sdiff_singleton_add_one [Fintype V] {u : V} {s : Set V} [Fintype s]
    (hs_eq : s = ({u}ᶜ : Set V)) : Fintype.card s + 1 = Fintype.card V := by
  classical
  let e : s ⊕ Unit ≃ V :=
    { toFun := Sum.elim Subtype.val (fun _ ↦ u)
      invFun := fun x ↦ if hx : x = u then Sum.inr () else Sum.inl ⟨x, hs_eq ▸ hx⟩
      left_inv := by
        rintro (⟨x, hx⟩ | ⟨⟨⟩⟩)
        · have hne : x ≠ u := by rwa [hs_eq] at hx
          simp [hne]
        · simp
      right_inv := fun x ↦ by by_cases hx : x = u <;> simp [hx] }
  simpa using Fintype.card_congr e

private lemma isPerfectMatchingSet_induce_iff_isAlmostPerfect [Finite V] {G : SimpleGraph V}
    {u : V} {s : Set V} (hs_eq : s = ({u}ᶜ : Set V)) (N : Finset (Sym2 s)) :
    IsPerfectMatchingSet (G.induce s) N ↔
      IsAlmostPerfectMatchingSet G
        (N.map ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩) := by
  have : Fintype V := Fintype.ofFinite V
  have : Fintype s := Fintype.ofFinite s
  let emb : Sym2 s ↪ Sym2 V := ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
  have hs_card : Fintype.card s + 1 = Fintype.card V := card_sdiff_singleton_add_one hs_eq
  rw [isPerfectMatchingSet_iff_card, isAlmostPerfectMatchingSet_iff_card, Finset.card_map]
  refine and_congr ?_ (by omega)
  constructor
  · intro hN
    refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ Set.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_⟩
    · rcases Finset.mem_map.mp (Finset.mem_coe.mp he) with ⟨a, ha, rfl⟩
      induction a using Sym2.ind with | _ x y => exact hN.1 ha
    · rcases Finset.mem_map.mp (Finset.mem_coe.mp he₁) with ⟨a₁, ha₁, rfl⟩
      rcases Finset.mem_map.mp (Finset.mem_coe.mp he₂) with ⟨a₂, ha₂, rfl⟩
      obtain ⟨x₁, hx₁, rfl⟩ := Sym2.mem_map.mp hv₁
      obtain ⟨x₂, hx₂, hx_eq⟩ := Sym2.mem_map.mp hv₂
      exact Set.disjoint_left.mp (hN.2 ha₁ ha₂ fun h ↦ hne (congrArg emb h))
        hx₁ ((Subtype.ext hx_eq) ▸ hx₂)
  · intro hN
    refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_⟩
    · have heG : emb e ∈ G.edgeSet := hN.1 (Finset.mem_coe.mpr (Finset.mem_map_of_mem emb he))
      induction e using Sym2.ind with | _ x y => exact heG
    · exact Set.disjoint_left.mp
        (hN.2 (Finset.mem_coe.mpr (Finset.mem_map_of_mem emb he₁))
          (Finset.mem_coe.mpr (Finset.mem_map_of_mem emb he₂)) (emb.injective.ne hne))
        (Sym2.mem_map.mpr ⟨x, hx₁, rfl⟩) (Sym2.mem_map.mpr ⟨x, hx₂, rfl⟩)

private lemma exists_unique_isAlmostPerfectMatching_isolated [Finite V] {G : SimpleGraph V}
    (hG : HasUniqueAlmostPerfectMatching G) :
    ∃ u : V, (∀ x : V, ¬ G.Adj x u) ∧ HasUniquePerfectMatching (G.induce ({u}ᶜ : Set V)) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨M, hM, hMuniq⟩ := (hasUniqueAlmostPerfectMatching_iff G).mp hG
  obtain ⟨u, hu_unsat, _⟩ := ((isAlmostPerfectMatchingSet_iff G M).mp hM).2
  have hu_not_mem : ∀ e ∈ M, u ∉ e := fun e heM hue ↦ hu_unsat ⟨e, heM, hue⟩
  have hM_card : 2 * M.card + 1 = Fintype.card V :=
    ((isAlmostPerfectMatchingSet_iff_card G M).mp hM).2
  have hu_iso : ∀ x : V, ¬ G.Adj x u := by
    intro x hx_adj
    have hxu : x ≠ u := hx_adj.ne
    have hx_sat : IsSaturatedBy M x := by
      by_contra hx_unsat
      exact hxu (((isAlmostPerfectMatchingSet_iff G M).mp hM).2.unique hx_unsat hu_unsat)
    obtain ⟨e, heM, hxe⟩ := hx_sat
    have hux_not_mem : s(u, x) ∉ M := fun hmem ↦
      hu_not_mem s(u, x) hmem (Sym2.mem_mk_left u x)
    let M' : Finset (Sym2 V) := insert s(u, x) (M.erase e)
    have hM'set : G.IsMatchingSet (M' : Set (Sym2 V)) := by
      refine ⟨fun f hf ↦ ?_, fun f₁ hf₁ f₂ hf₂ hne ↦ Set.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_⟩
      · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hf) with rfl | hfM
        · exact hx_adj.symm
        · exact hM.1.1 (Finset.mem_erase.mp hfM).2
      · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hf₁) with rfl | hf₁M <;>
          rcases Finset.mem_insert.mp (Finset.mem_coe.mp hf₂) with rfl | hf₂M
        · exact hne rfl
        · have hf₂' := Finset.mem_erase.mp hf₂M
          rcases Sym2.mem_iff.mp hw₁ with rfl | rfl
          · exact hu_not_mem f₂ hf₂'.2 hw₂
          · exact hf₂'.1 (hM.1.eq_of_mem hf₂'.2 heM hw₂ hxe)
        · have hf₁' := Finset.mem_erase.mp hf₁M
          rcases Sym2.mem_iff.mp hw₂ with rfl | rfl
          · exact hu_not_mem f₁ hf₁'.2 hw₁
          · exact hf₁'.1 (hM.1.eq_of_mem hf₁'.2 heM hw₁ hxe)
        · exact Set.disjoint_left.mp
            (hM.1.2 (Finset.mem_erase.mp hf₁M).2 (Finset.mem_erase.mp hf₂M).2 hne) hw₁ hw₂
    have hux_not_erase : s(u, x) ∉ M.erase e := fun h ↦ hux_not_mem (Finset.mem_erase.mp h).2
    have hM'card : M'.card = M.card := by
      rw [Finset.card_insert_of_notMem hux_not_erase, Finset.card_erase_of_mem heM]
      have hpos : 0 < M.card := Finset.card_pos.mpr ⟨e, heM⟩
      omega
    have hM'_almost : IsAlmostPerfectMatchingSet G M' :=
      (isAlmostPerfectMatchingSet_iff_card G M').mpr ⟨hM'set, by rw [hM'card]; exact hM_card⟩
    exact hux_not_mem (hMuniq M' hM'_almost ▸ Finset.mem_insert_self s(u, x) (M.erase e))
  let s : Set V := {u}ᶜ
  have hs_fin : Fintype s := Fintype.ofFinite s
  let emb : Sym2 s ↪ Sym2 V := ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
  let N₀ : Finset (Sym2 s) := M.preimage emb emb.injective.injOn
  have hN₀ : N₀.map emb = M := by
    ext e
    rw [Finset.mem_map]
    refine ⟨fun ⟨a, ha, hae⟩ ↦ hae ▸ Finset.mem_preimage.mp ha, fun heM ↦ ?_⟩
    have heE : e ∈ G.edgeSet := hM.1.1 heM
    induction e using Sym2.ind with | _ a b =>
    have ha : a ∈ s := fun h ↦ hu_not_mem s(a, b) heM (h ▸ Sym2.mem_mk_left a b)
    have hb : b ∈ s := fun h ↦ hu_not_mem s(a, b) heM (h ▸ Sym2.mem_mk_right a b)
    exact ⟨s(⟨a, ha⟩, ⟨b, hb⟩), Finset.mem_preimage.mpr heM, rfl⟩
  have hmatch := fun N ↦ isPerfectMatchingSet_induce_iff_isAlmostPerfect (G := G) (u := u) rfl N
  exact ⟨u, hu_iso, N₀, (hmatch N₀).mpr (hN₀ ▸ hM), fun N hN ↦
    Finset.map_injective emb (hN₀ ▸ hMuniq (N.map emb) ((hmatch N).mp hN))⟩

private lemma hasUniqueAlmostPerfectMatching_of_induce [Finite V] {G : SimpleGraph V}
    {s : Set V} {u : V} (hus : u ∉ s) (hcov : s ∪ {u} = Set.univ)
    (hiso : ∀ x ∈ s, ¬ G.Adj x u) (hperf : HasUniquePerfectMatching (G.induce s)) :
    HasUniqueAlmostPerfectMatching G := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hs_fin : Fintype s := Fintype.ofFinite s
  have hs_eq : s = ({u}ᶜ : Set V) := by
    ext x
    exact ⟨fun hx hxu ↦ hus (hxu ▸ hx), fun hx ↦ (hcov.symm ▸ Set.mem_univ x).resolve_right hx⟩
  let emb : Sym2 s ↪ Sym2 V := ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
  have hno_u : ∀ e ∈ G.edgeSet, u ∉ e := by
    intro e he hue
    induction e using Sym2.ind with | _ a b =>
    have hadj : G.Adj a b := he
    rcases Sym2.mem_iff.mp hue with rfl | rfl
    · exact hiso b (hs_eq ▸ hadj.ne') hadj.symm
    · exact hiso a (hs_eq ▸ hadj.ne) hadj
  have hmatch := fun N ↦ isPerfectMatchingSet_induce_iff_isAlmostPerfect (G := G) hs_eq N
  obtain ⟨N₀, hN₀, hN₀uniq⟩ := (hasUniquePerfectMatching_iff (G.induce s)).mp hperf
  refine ⟨N₀.map emb, (hmatch N₀).mp hN₀, fun M hM ↦ ?_⟩
  let N : Finset (Sym2 s) := M.preimage emb emb.injective.injOn
  have hNM : N.map emb = M := by
    ext e
    rw [Finset.mem_map]
    refine ⟨fun ⟨a, ha, hae⟩ ↦ hae ▸ Finset.mem_preimage.mp ha, fun heM ↦ ?_⟩
    have heE : e ∈ G.edgeSet := hM.1.1 heM
    induction e using Sym2.ind with | _ a b =>
    have ha : a ∈ s := hs_eq ▸ fun h ↦ hno_u s(a, b) heE (h ▸ Sym2.mem_mk_left a b)
    have hb : b ∈ s := hs_eq ▸ fun h ↦ hno_u s(a, b) heE (h ▸ Sym2.mem_mk_right a b)
    exact ⟨s(⟨a, ha⟩, ⟨b, hb⟩), Finset.mem_preimage.mpr heM, rfl⟩
  rw [← hNM, hN₀uniq N ((hmatch N).mpr (hNM ▸ hM))]

/-- A finite graph has a unique almost perfect matching if and only if it has an isolated vertex
`u` whose complement induces a graph with a unique perfect matching. -/
theorem hasUniqueAlmostPerfectMatching_iff_exists_induce [Finite V] (G : SimpleGraph V) :
    HasUniqueAlmostPerfectMatching G ↔
      ∃ (s : Set V) (u : V),
        u ∉ s ∧ s ∪ {u} = Set.univ ∧ (∀ x ∈ s, ¬ G.Adj x u) ∧
          HasUniquePerfectMatching (G.induce s) := by
  constructor
  · intro hG
    obtain ⟨u, hiso, hperf⟩ := exists_unique_isAlmostPerfectMatching_isolated hG
    exact ⟨{u}ᶜ, u, fun h ↦ h rfl, by ext x; by_cases hx : x = u <;> simp [hx],
      fun x _ ↦ hiso x, hperf⟩
  · rintro ⟨s, u, hus, hcov, hiso, hperf⟩
    exact hasUniqueAlmostPerfectMatching_of_induce hus hcov hiso hperf

/-- A finite graph has a unique almost perfect matching if and only if it is isomorphic to the
disjoint union of a graph with a unique perfect matching and $K_1$. -/
theorem hasUniqueAlmostPerfectMatching_iff_exists_iso_sum_unit [Fintype V] (G : SimpleGraph V) :
    HasUniqueAlmostPerfectMatching G ↔
      ∃ (H : SimpleGraph (Fin (Fintype.card V - 1))),
        HasUniquePerfectMatching H ∧ Nonempty (G ≃g (H ⊕g (⊤ : SimpleGraph Unit))) := by
  classical
  constructor
  · intro hG
    obtain ⟨s, u, hus, hcov, hiso, hperf⟩ :=
      (hasUniqueAlmostPerfectMatching_iff_exists_induce G).mp hG
    have hs_fin : Fintype s := Fintype.ofFinite s
    have hs_eq : s = ({u}ᶜ : Set V) := by
      ext x
      exact ⟨fun hx hxu ↦ hus (hxu ▸ hx), fun hx ↦ (hcov.symm ▸ Set.mem_univ x).resolve_right hx⟩
    have hcard_add : Fintype.card s + 1 = Fintype.card V := card_sdiff_singleton_add_one hs_eq
    let e : s ≃ Fin (Fintype.card V - 1) := Fintype.equivFinOfCardEq (by omega)
    let H : SimpleGraph (Fin (Fintype.card V - 1)) := (G.induce s).comap e.symm
    have heIso : H ≃g G.induce s := Iso.comap e.symm (G.induce s)
    have hHperf : HasUniquePerfectMatching H := (Iso.hasUniquePerfectMatching_iff heIso).mpr hperf
    let eqV : V ≃ Fin (Fintype.card V - 1) ⊕ Unit :=
      { toFun := fun x ↦ if hx : x ∈ s then Sum.inl (e ⟨x, hx⟩) else Sum.inr ()
        invFun := Sum.elim (fun i ↦ (e.symm i).1) (fun _ ↦ u)
        left_inv := fun x ↦ by
          by_cases hx : x ∈ s
          · simp [hx]
          · have hxu : x = u := (hcov.symm ▸ Set.mem_univ x).resolve_left hx
            simp [hxu, hus]
        right_inv := by
          rintro (i | ⟨⟨⟩⟩)
          · simp [(e.symm i).2]
          · simp [hus] }
    let iso : G ≃g (H ⊕g (⊤ : SimpleGraph Unit)) :=
      { toEquiv := eqV
        map_rel_iff' := fun {a b} ↦ by
          dsimp only [eqV, Equiv.coe_fn_mk]
          split_ifs with ha hb hb
          · simp [H]
          · have hbu : b = u := (hcov.symm ▸ Set.mem_univ b).resolve_left hb
            simp only [sum_adj, false_iff]
            exact fun (hadj : G.Adj a b) ↦ hiso a ha (hbu ▸ hadj)
          · have hau : a = u := (hcov.symm ▸ Set.mem_univ a).resolve_left ha
            simp only [sum_adj, false_iff]
            exact fun (hadj : G.Adj a b) ↦ hiso b hb (hau ▸ hadj.symm)
          · have hau : a = u := (hcov.symm ▸ Set.mem_univ a).resolve_left ha
            have hbu : b = u := (hcov.symm ▸ Set.mem_univ b).resolve_left hb
            simp [hau, hbu] }
    exact ⟨H, hHperf, ⟨iso⟩⟩
  · rintro ⟨H, hHperf, ⟨iso⟩⟩
    rw [Iso.hasUniqueAlmostPerfectMatching_iff iso]
    let K := H ⊕g (⊤ : SimpleGraph Unit)
    let s : Set (Fin (Fintype.card V - 1) ⊕ Unit) := Set.range Sum.inl
    let u : Fin (Fintype.card V - 1) ⊕ Unit := Sum.inr ()
    have hus : u ∉ s := by rintro ⟨_, h⟩; simp [u] at h
    have hcov : s ∪ {u} = Set.univ := by
      ext (i | ⟨⟨⟩⟩)
      · exact ⟨fun _ ↦ trivial, fun _ ↦ Or.inl ⟨i, rfl⟩⟩
      · exact ⟨fun _ ↦ trivial, fun _ ↦ Or.inr rfl⟩
    have hiso : ∀ x ∈ s, ¬ K.Adj x u := by rintro _ ⟨i, rfl⟩ hadj; simp [K, u] at hadj
    have hs_fin : Fintype s := Fintype.ofFinite s
    have hspec : ∀ z : s, Sum.inl z.2.choose = z.1 := fun z ↦ z.2.choose_spec
    let eH : K.induce s ≃g H :=
      { toFun := fun x ↦ x.2.choose
        invFun := fun i ↦ ⟨Sum.inl i, i, rfl⟩
        left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext hx.choose_spec
        right_inv := fun i ↦ Sum.inl.inj (⟨i, rfl⟩ : ∃ j, Sum.inl j = Sum.inl i).choose_spec
        map_rel_iff' := fun {x y} ↦ by
          change H.Adj x.2.choose y.2.choose ↔ K.Adj x.1 y.1
          rw [← sum_adj_inl (G := H) (H := (⊤ : SimpleGraph Unit)), hspec x, hspec y] }
    have hsperf : HasUniquePerfectMatching (K.induce s) :=
      (Iso.hasUniquePerfectMatching_iff eH).mpr hHperf
    exact hasUniqueAlmostPerfectMatching_of_induce hus hcov hiso hsperf

end SumTopAndLemmas

/-! ### 5. Figure 1 Examples -/

section Figure1

/-- The 7-vertex graph consisting of path $0 - 1 - 2 - 3$ joined completely to the independent
set $\{4, 5, 6\}$. -/
def fig1G1 : SimpleGraph (Fin 7) where
  Adj u v :=
    (u.val < 4 ∧ 4 ≤ v.val) ∨ (v.val < 4 ∧ 4 ≤ u.val) ∨
      (u.val < 4 ∧ v.val < 4 ∧ (u.val + 1 = v.val ∨ v.val + 1 = u.val))
  symm.symm _ _ h := by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3 | h3⟩
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr (Or.inr ⟨h2, h1, Or.inr h3⟩)
    · exact Or.inr (Or.inr ⟨h2, h1, Or.inl h3⟩)
  loopless.irrefl _ h := by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨_, _, h3 | h3⟩ <;> omega

/-- Decidability of adjacency in `fig1G1`. -/
instance instDecidableRelFig1G1Adj : DecidableRel fig1G1.Adj := fun u v ↦
  inferInstanceAs <| Decidable
    ((u.val < 4 ∧ 4 ≤ v.val) ∨ (v.val < 4 ∧ 4 ≤ u.val) ∨
      (u.val < 4 ∧ v.val < 4 ∧ (u.val + 1 = v.val ∨ v.val + 1 = u.val)))

/-- Endpoint vertex `3` of the 4-path in `fig1G1`. -/
def fig1G1V1 : Fin 7 := 3

/-- Vertex `6` of the 3-vertex independent set in `fig1G1`. -/
def fig1G1V2 : Fin 7 := 6

/-- The 8-vertex graph formed by triangle $\{0, 1, 5\}$ joined by edge $1 - 2$ to the 5-cycle
$2 - 3 - 4 - 7 - 6 - 2$. -/
def fig1G2 : SimpleGraph (Fin 8) :=
  SimpleGraph.fromEdgeSet
    {s(0, 1), s(1, 2), s(2, 3), s(3, 4), s(0, 5), s(1, 5), s(2, 6), s(4, 7), s(6, 7)}

/-- Decidability of adjacency in `fig1G2`. -/
instance instDecidableRelFig1G2Adj : DecidableRel fig1G2.Adj := fun u v ↦ by
  dsimp only [fig1G2]; rw [fromEdgeSet_adj]; infer_instance

/-- Bridge edge `s(1, 2)` in `fig1G2`. -/
def fig1G2E1 : Sym2 (Fin 8) := s(1, 2)

/-- Edge `s(2, 3)` on the 5-cycle of `fig1G2`. -/
def fig1G2E2 : Sym2 (Fin 8) := s(2, 3)

private lemma sym2_disjoint_of_ne {α : Type*} {a b c d : α}
    (h1 : a ≠ c) (h2 : a ≠ d) (h3 : b ≠ c) (h4 : b ≠ d) :
    Disjoint (s(a, b) : Set α) (s(c, d) : Set α) := by
  rw [Set.disjoint_left]
  intro v hv₁ hv₂
  simp only [SetLike.mem_coe, Sym2.mem_iff] at hv₁ hv₂
  rcases hv₁ with rfl | rfl <;> rcases hv₂ with h | h <;> first
    | exact h1 h | exact h2 h | exact h3 h | exact h4 h

/-- Construct a matching set from a list of vertex-disjoint adjacent pairs. -/
lemma isMatchingSet_of_disjoint_list {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (es : List (V × V)) (hadj : ∀ p ∈ es, G.Adj p.1 p.2)
    (hdisj : es.Pairwise fun p q ↦ p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) :
    G.IsMatchingSet (es.map fun p ↦ s(p.1, p.2)).toFinset := by
  refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ ?_⟩
  · simp only [Finset.mem_coe, List.mem_toFinset, List.mem_map] at he
    rcases he with ⟨p, hp, rfl⟩; exact hadj p hp
  · simp only [Finset.mem_coe, List.mem_toFinset, List.mem_map] at he₁ he₂
    rcases he₁ with ⟨p, hp, rfl⟩; rcases he₂ with ⟨q, hq, rfl⟩
    by_cases hpq : p = q
    · subst hpq; exact absurd rfl hne
    · have h : p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2 := by
        induction es with
        | nil => simp at hp
        | cons a l ih =>
          rw [List.pairwise_cons] at hdisj
          rcases List.mem_cons.mp hp with rfl | hp' <;> rcases List.mem_cons.mp hq with rfl | hq'
          · exact absurd rfl hpq
          · exact hdisj.1 q hq'
          · have hr := hdisj.1 p hp'; exact ⟨hr.1.symm, hr.2.2.1.symm, hr.2.1.symm, hr.2.2.2.symm⟩
          · exact ih (fun x hx ↦ hadj x (List.mem_cons_of_mem _ hx)) hdisj.2 hp' hq'
      exact sym2_disjoint_of_ne h.1 h.2.1 h.2.2.1 h.2.2.2

private lemma card_inter_pair_le_one {α : Type*} [DecidableEq α] {S : Finset α} {a b : α}
    (hnot : ¬ (a ∈ S ∧ b ∈ S)) : (S ∩ {a, b}).card ≤ 1 := by
  rw [Finset.card_le_one]; intro x hx y hy
  simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx.2 with rfl | rfl <;> rcases hy.2 with rfl | rfl
  · rfl
  · exact absurd ⟨hx.1, hy.1⟩ hnot
  · exact absurd ⟨hy.1, hx.1⟩ hnot
  · rfl

private lemma fig1G1_indepSet_le_two_of_exists_lt_four {S : Finset (Fin 7)}
    (hS : fig1G1.IsIndepSet (S : Set (Fin 7))) (hbot : ∃ v ∈ S, v.val < 4) : S.card ≤ 2 := by
  obtain ⟨v, hvS, hv4⟩ := hbot
  have hSsub : S ⊆ {0, 1, 2, 3} := fun w hwS ↦ by
    have hw4 : w.val < 4 := by
      by_contra hwge; exact hS hvS hwS (by intro h; subst h; omega) (Or.inl ⟨hv4, by omega⟩)
    fin_cases w <;> simp at hw4 ⊢
  have hsub : S = (S ∩ {0, 1}) ∪ (S ∩ {2, 3}) := by
    ext x; exact ⟨fun hx ↦ by have hx' := hSsub hx; fin_cases x <;> simp_all,
      fun hx ↦ by rcases Finset.mem_union.mp hx with h | h <;> exact (Finset.mem_inter.mp h).1⟩
  calc S.card = ((S ∩ {0, 1}) ∪ (S ∩ {2, 3})).card := by rw [← hsub]
    _ ≤ (S ∩ {0, 1}).card + (S ∩ {2, 3}).card := Finset.card_union_le _ _
    _ ≤ 1 + 1 := Nat.add_le_add
        (card_inter_pair_le_one fun ⟨h0, h1⟩ ↦ hS h0 h1 (by decide) (by decide))
        (card_inter_pair_le_one fun ⟨h2, h3⟩ ↦ hS h2 h3 (by decide) (by decide))

private lemma fig1G1_indepNum : fig1G1.indepNum = 3 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hS⟩ := fig1G1.maximumIndepSet_exists
    rw [← fig1G1.maximumIndepSet_card_eq_indepNum S hS]
    by_cases hbot : ∃ v ∈ S, v.val < 4
    · exact (fig1G1_indepSet_le_two_of_exists_lt_four hS.isIndepSet hbot).trans (by omega)
    · push Not at hbot
      have hSsub : S ⊆ {4, 5, 6} := fun w hwS ↦ by
        have hw4 := hbot w hwS; fin_cases w <;> simp at hw4 ⊢
      exact (Finset.card_le_card hSsub).trans (by decide)
  · have hind : fig1G1.IsIndepSet (({4, 5, 6} : Finset (Fin 7)) : Set (Fin 7)) := by
      intro a ha b hb hab hadj; simp only [Finset.coe_insert, Finset.coe_singleton,
        Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        first | exact hab rfl | (revert hadj; decide)
    simpa using hind.card_le_indepNum

private lemma fig1G1_maxMatchingSize : fig1G1.maxMatchingSize = 3 := by
  refine le_antisymm (by have h := fig1G1.two_mul_maxMatchingSize_le_card; simp at h; omega) ?_
  have hM := isMatchingSet_of_disjoint_list fig1G1 [(0, 4), (1, 5), (2, 6)] (by decide) (by decide)
  have hc : ([(0, 4), (1, 5), (2, 6)].map fun p : Fin 7 × Fin 7 ↦ s(p.1, p.2)).toFinset.card = 3 :=
    by decide
  exact hc ▸ hM.card_le_maxMatchingSize

/-- The graph `fig1G1` is $1$-König–Egerváry. -/
theorem isOneKonigEgervary_fig1G1 : IsOneKonigEgervary fig1G1 := by
  rw [isOneKonigEgervary_iff, fig1G1_indepNum, fig1G1_maxMatchingSize, Fintype.card_fin]

/-- Deleting vertex `fig1G1V1` from `fig1G1` yields a König–Egerváry graph. -/
theorem isKonigEgervary_fig1G1_del_v1 :
    IsKonigEgervary (fig1G1.induce ({fig1G1V1}ᶜ : Set (Fin 7))) := by
  let H := fig1G1.induce ({fig1G1V1}ᶜ : Set (Fin 7)); change IsKonigEgervary H
  have hcard : Fintype.card ({fig1G1V1}ᶜ : Set (Fin 7)) = 6 := by decide
  have hind : 3 ≤ H.indepNum := by
    let S : Finset ({fig1G1V1}ᶜ : Set (Fin 7)) := {⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩}
    have hS : H.IsIndepSet (S : Set ({fig1G1V1}ᶜ : Set (Fin 7))) := by
      intro a ha b hb hab hadj; simp only [S, Finset.coe_insert, Finset.coe_singleton,
        Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        first | exact hab rfl | (revert hadj; decide)
    exact (by decide : S.card = 3) ▸ hS.card_le_indepNum
  have hmu : 3 ≤ H.maxMatchingSize := by
    let es : List (({fig1G1V1}ᶜ : Set (Fin 7)) × ({fig1G1V1}ᶜ : Set (Fin 7))) :=
      [(⟨0, by decide⟩, ⟨4, by decide⟩), (⟨1, by decide⟩, ⟨5, by decide⟩),
       (⟨2, by decide⟩, ⟨6, by decide⟩)]
    have hM := isMatchingSet_of_disjoint_list H es (by decide) (by decide)
    exact (by decide : (es.map fun p ↦ s(p.1, p.2)).toFinset.card = 3) ▸
      hM.card_le_maxMatchingSize
  have hle := indepNum_add_maxMatchingSize_le_card H; rw [isKonigEgervary_iff]; omega

/-- Deleting vertex `fig1G1V2` from `fig1G1` does not yield a König–Egerváry graph. -/
theorem not_isKonigEgervary_fig1G1_del_v2 :
    ¬ IsKonigEgervary (fig1G1.induce ({fig1G1V2}ᶜ : Set (Fin 7))) := by
  let H := fig1G1.induce ({fig1G1V2}ᶜ : Set (Fin 7)); change ¬ IsKonigEgervary H
  have hcard : Fintype.card ({fig1G1V2}ᶜ : Set (Fin 7)) = 6 := by decide
  have hind_le : H.indepNum ≤ 2 := by
    obtain ⟨S, hS⟩ := H.maximumIndepSet_exists
    rw [← H.maximumIndepSet_card_eq_indepNum S hS]
    let S' : Finset (Fin 7) := S.map (Function.Embedding.subtype _)
    have hS' : fig1G1.IsIndepSet (S' : Set (Fin 7)) := by
      intro a ha b hb hab hadj
      rcases Finset.mem_map.mp (Finset.mem_coe.mp ha) with ⟨a', ha', rfl⟩
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hb) with ⟨b', hb', rfl⟩
      exact hS.isIndepSet ha' hb' (fun h ↦ hab (congrArg Subtype.val h)) hadj
    have h6 : (6 : Fin 7) ∉ S' := fun h ↦ by
      rcases Finset.mem_map.mp h with ⟨⟨x, hx⟩, _, hx6⟩
      have hx' : x = 6 := hx6
      exact hx (hx'.symm ▸ rfl)
    rw [show S.card = S'.card by simp [S']]
    by_cases hbot : ∃ v ∈ S', v.val < 4
    · exact fig1G1_indepSet_le_two_of_exists_lt_four hS' hbot
    · push Not at hbot
      have hSsub : S' ⊆ {4, 5} := fun w hwS' ↦ by have hw4 := hbot w hwS'; fin_cases w <;> simp_all
      exact (Finset.card_le_card hSsub).trans (by decide)
  have hmu_le : H.maxMatchingSize ≤ 3 := by have h := H.two_mul_maxMatchingSize_le_card; omega
  rw [isKonigEgervary_iff]; omega

private lemma fig1G2_indepSet_le_three_of_le {G : SimpleGraph (Fin 8)}
    (hle : fig1G2.deleteEdges {fig1G2E1} ≤ G) {S : Finset (Fin 8)}
    (hS : G.IsIndepSet (S : Set (Fin 8))) : S.card ≤ 3 := by
  have hS' : (fig1G2.deleteEdges {fig1G2E1}).IsIndepSet (S : Set (Fin 8)) :=
    fun _ ha _ hb hab hadj ↦ hS ha hb hab (hle hadj)
  let T : Finset (Fin 8) := {0, 1, 5}; let C : Finset (Fin 8) := {2, 3, 4, 6, 7}
  have hT_card : (S ∩ T).card ≤ 1 := by
    rw [Finset.card_le_one]; intro a ha b hb; by_contra hab
    simp only [T, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha.2 with rfl | rfl | rfl <;> rcases hb.2 with rfl | rfl | rfl <;>
      first | exact hab rfl | exact hS' ha.1 hb.1 (by decide) (by decide)
  have hC_card : (S ∩ C).card ≤ 2 := by
    have h23 : ¬ ((2 : Fin 8) ∈ S ∧ (3 : Fin 8) ∈ S) := fun ⟨a, b⟩ ↦ hS' a b (by decide) (by decide)
    have h34 : ¬ ((3 : Fin 8) ∈ S ∧ (4 : Fin 8) ∈ S) := fun ⟨a, b⟩ ↦ hS' a b (by decide) (by decide)
    have h47 : ¬ ((4 : Fin 8) ∈ S ∧ (7 : Fin 8) ∈ S) := fun ⟨a, b⟩ ↦ hS' a b (by decide) (by decide)
    have h76 : ¬ ((7 : Fin 8) ∈ S ∧ (6 : Fin 8) ∈ S) := fun ⟨a, b⟩ ↦ hS' a b (by decide) (by decide)
    have h62 : ¬ ((6 : Fin 8) ∈ S ∧ (2 : Fin 8) ∈ S) := fun ⟨a, b⟩ ↦ hS' a b (by decide) (by decide)
    by_cases h2 : (2 : Fin 8) ∈ S
    · have hsub : (S ∩ C) \ {2} ⊆ S ∩ {4, 7} := by
        intro x hx; simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_singleton, C,
          Finset.mem_insert] at hx ⊢
        have h3not : (3 : Fin 8) ∉ S := fun h3 ↦ h23 ⟨h2, h3⟩
        have h6not : (6 : Fin 8) ∉ S := fun h6 ↦ h62 ⟨h6, h2⟩
        fin_cases x <;> simp_all
      have hc : ((S ∩ C) \ {2}).card ≤ 1 :=
        (Finset.card_le_card hsub).trans (card_inter_pair_le_one h47)
      have := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr
        (show (2 : Fin 8) ∈ S ∩ C from Finset.mem_inter.mpr ⟨h2, by simp [C]⟩))
      simp only [Finset.card_singleton] at this; omega
    · have hunion : S ∩ C = (S ∩ {3, 4}) ∪ (S ∩ {6, 7}) := by ext x; fin_cases x <;> simp [C, h2]
      calc (S ∩ C).card = ((S ∩ {3, 4}) ∪ (S ∩ {6, 7})).card := by rw [← hunion]
        _ ≤ (S ∩ {3, 4}).card + (S ∩ {6, 7}).card := Finset.card_union_le _ _
        _ ≤ 1 + 1 := Nat.add_le_add (card_inter_pair_le_one h34)
            (card_inter_pair_le_one fun ⟨h6, h7⟩ ↦ h76 ⟨h7, h6⟩)
  have hunion : S = (S ∩ T) ∪ (S ∩ C) := by ext x; fin_cases x <;> simp [T, C]
  calc S.card = ((S ∩ T) ∪ (S ∩ C)).card := by rw [← hunion]
    _ ≤ (S ∩ T).card + (S ∩ C).card := Finset.card_union_le _ _
    _ ≤ 1 + 2 := Nat.add_le_add hT_card hC_card

private lemma fig1G2_matching_four {G : SimpleGraph (Fin 8)}
    (hle : fig1G2.deleteEdges {fig1G2E2} ≤ G) : 4 ≤ G.maxMatchingSize := by
  let es : List (Fin 8 × Fin 8) := [(0, 5), (1, 2), (3, 4), (6, 7)]
  have hadj : ∀ p ∈ es, G.Adj p.1 p.2 := fun p hp ↦ hle (by
    rcases List.mem_cons.mp hp with rfl | hp; · decide
    · rcases List.mem_cons.mp hp with rfl | hp; · decide
      · rcases List.mem_cons.mp hp with rfl | hp; · decide
        · rcases List.mem_singleton.mp hp with rfl; decide)
  exact (by decide : (es.map fun p ↦ s(p.1, p.2)).toFinset.card = 4) ▸
    (isMatchingSet_of_disjoint_list G es hadj (by decide)).card_le_maxMatchingSize

/-- The graph `fig1G2` is $1$-König–Egerváry. -/
theorem isOneKonigEgervary_fig1G2 : IsOneKonigEgervary fig1G2 := by
  have hind_le : fig1G2.indepNum ≤ 3 := by
    obtain ⟨S, hS⟩ := fig1G2.maximumIndepSet_exists
    rw [← fig1G2.maximumIndepSet_card_eq_indepNum S hS]
    exact fig1G2_indepSet_le_three_of_le (deleteEdges_le _) hS.isIndepSet
  have hind_ge : 3 ≤ fig1G2.indepNum := by
    have hS : fig1G2.IsIndepSet (({2, 4, 5} : Finset (Fin 8)) : Set (Fin 8)) := by
      intro a ha b hb hab hadj; simp only [Finset.coe_insert, Finset.coe_singleton,
        Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        first | exact hab rfl | (revert hadj; decide)
    simpa using hS.card_le_indepNum
  have hmu_le : fig1G2.maxMatchingSize ≤ 4 := by
    have h := fig1G2.two_mul_maxMatchingSize_le_card; simp at h; omega
  have hmu_ge : 4 ≤ fig1G2.maxMatchingSize := fig1G2_matching_four (deleteEdges_le _)
  rw [isOneKonigEgervary_iff, Fintype.card_fin]; omega

/-- Deleting edge `fig1G2E2` from `fig1G2` yields a König–Egerváry graph. -/
theorem isKonigEgervary_fig1G2_del_e2 : IsKonigEgervary (fig1G2.deleteEdges {fig1G2E2}) := by
  let H := fig1G2.deleteEdges {fig1G2E2}; change IsKonigEgervary H
  have hind_ge : 4 ≤ H.indepNum := by
    have hS : H.IsIndepSet (({2, 3, 5, 7} : Finset (Fin 8)) : Set (Fin 8)) := by
      intro a ha b hb hab hadj; simp only [Finset.coe_insert, Finset.coe_singleton,
        Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
        first | exact hab rfl | (revert hadj; decide)
    simpa using hS.card_le_indepNum
  have hmu_ge : 4 ≤ H.maxMatchingSize := fig1G2_matching_four le_rfl
  have hle := indepNum_add_maxMatchingSize_le_card H
  rw [isKonigEgervary_iff, Fintype.card_fin] at *; omega

/-- Any matching subset `N ⊆ M` whose edges lie inside `S` satisfies `2 * N.card ≤ S.card`. -/
lemma card_le_of_matching_vert_subset {V : Type*} {G : SimpleGraph V}
    {M N : Finset (Sym2 V)} (hM : G.IsMatchingSet (M : Set (Sym2 V))) (hNM : N ⊆ M)
    {S : Finset V} (hNS : ∀ e ∈ N, ∀ v ∈ e, v ∈ S) : 2 * N.card ≤ S.card := by
  classical
  have hN : G.IsMatchingSet (N : Set (Sym2 V)) := hM.mono (Finset.coe_subset.mpr hNM)
  have hsub : edgeMatchingVerts N ⊆ S := fun v hv ↦ by
    obtain ⟨e, he, hve⟩ := mem_edgeMatchingVerts_iff.mp hv; exact hNS e he v hve
  exact hN.card_edgeMatchingVerts ▸ Finset.card_le_card hsub

/-- Deleting edge `fig1G2E1` from `fig1G2` does not yield a König–Egerváry graph. -/
theorem not_isKonigEgervary_fig1G2_del_e1 :
    ¬ IsKonigEgervary (fig1G2.deleteEdges {fig1G2E1}) := by
  let H := fig1G2.deleteEdges {fig1G2E1}; change ¬ IsKonigEgervary H
  have hind_le : H.indepNum ≤ 3 := by
    obtain ⟨S, hS⟩ := H.maximumIndepSet_exists
    rw [← H.maximumIndepSet_card_eq_indepNum S hS]
    exact fig1G2_indepSet_le_three_of_le le_rfl hS.isIndepSet
  have hmu_le : H.maxMatchingSize ≤ 3 := by
    obtain ⟨M, hM, hMc⟩ := H.exists_isMatchingSet_card_eq_maxMatchingSize; rw [← hMc]
    let T : Finset (Fin 8) := {0, 1, 5}; let C : Finset (Fin 8) := {2, 3, 4, 6, 7}
    let MT := M.filter fun e ↦ ∀ v ∈ e, v ∈ T
    let MC := M.filter fun e ↦ ∀ v ∈ e, v ∈ C
    have hMsub : M ⊆ MT ∪ MC := fun e heM ↦ by
      have heE : e ∈ H.edgeSet := hM.1 heM
      induction e using Sym2.ind with | _ a b =>
      have hadj : fig1G2.Adj a b ∧ s(a, b) ≠ fig1G2E1 := by
        simpa [H, deleteEdges_adj, Set.mem_singleton_iff] using heE
      have heG : s(a, b) ∈ fig1G2.edgeSet := hadj.1
      simp only [fig1G2, edgeSet_fromEdgeSet, Set.mem_sdiff, Set.mem_insert_iff,
        Set.mem_singleton_iff] at heG
      have hsub : (∀ v ∈ s(a, b), v ∈ T) ∨ (∀ v ∈ s(a, b), v ∈ C) := by
        rcases heG.1 with h | h | h | h | h | h | h | h | h
        · left; intro v hv; rw [h] at hv; rcases Sym2.mem_iff.mp hv with rfl | rfl <;> decide
        · exact absurd h hadj.2
        · right; intro v hv; rw [h] at hv; rcases Sym2.mem_iff.mp hv with rfl | rfl <;> decide
        · right; intro v hv; rw [h] at hv; rcases Sym2.mem_iff.mp hv with rfl | rfl <;> decide
        · left; intro v hv; rw [h] at hv; rcases Sym2.mem_iff.mp hv with rfl | rfl <;> decide
        · left; intro v hv; rw [h] at hv; rcases Sym2.mem_iff.mp hv with rfl | rfl <;> decide
        · right; intro v hv; rw [h] at hv; rcases Sym2.mem_iff.mp hv with rfl | rfl <;> decide
        · right; intro v hv; rw [h] at hv; rcases Sym2.mem_iff.mp hv with rfl | rfl <;> decide
        · right; intro v hv; rw [h] at hv; rcases Sym2.mem_iff.mp hv with rfl | rfl <;> decide
      exact hsub.elim (fun ht ↦ Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨heM, ht⟩))
        (fun hc ↦ Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨heM, hc⟩))
    have hMT_card : MT.card ≤ 1 := by
      have hle : 2 * MT.card ≤ T.card := card_le_of_matching_vert_subset hM
        (Finset.filter_subset _ M) fun e he ↦ (Finset.mem_filter.mp he).2
      have : T.card = 3 := by decide
      omega
    have hMC_card : MC.card ≤ 2 := by
      have hle : 2 * MC.card ≤ C.card := card_le_of_matching_vert_subset hM
        (Finset.filter_subset _ M) fun e he ↦ (Finset.mem_filter.mp he).2
      have : C.card = 5 := by decide
      omega
    calc M.card ≤ (MT ∪ MC).card := Finset.card_le_card hMsub
      _ ≤ MT.card + MC.card := Finset.card_union_le _ _
      _ ≤ 1 + 2 := Nat.add_le_add hMT_card hMC_card
  rw [isKonigEgervary_iff, Fintype.card_fin]; omega

end Figure1

end Papers.arxiv_2411_12863
