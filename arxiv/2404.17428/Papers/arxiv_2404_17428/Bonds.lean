module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Dubinsky, Kun-Mao Chao, César
   Massri, Gabriel Taubin, "Lower Bounds for the Minimum Spanning Tree Cycle Intersection
   Problem", arXiv:2404.17428, https://arxiv.org/abs/2404.17428. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_17428.Defs
public import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Fundamental Bonds and Non-Redundant Bond Sets

This module formalizes the bond and non-redundant bond results of Section 2.2 of Dubinsky, Chao,
Massri, and Taubin (`arXiv:2404.17428`) under standard Lean axioms.

## Main results

* `Papers.arxiv_2404_17428.bond_pairwise_intersect`: Lemma 1 (`lemma:bond_pairwise_intersect`,
  `main.tex:247-251`).
* `Papers.arxiv_2404_17428.cycle_edge_mem_bond_of_mem_treePath`: Lemma 2
  (`lemma:cycle_edge_every_bond`, `main.tex:262-266`).
* `Papers.arxiv_2404_17428.two_le_card_bonds_of_cycle_edge`: Corollary 3
  (`coro:cycle_edge_2_bonds`, `main.tex:274-276`).
* `Papers.arxiv_2404_17428.capGraph_le_sum_bond_choose_two`: Displayed bond overestimation
  inequality (`main.tex:288-289`).
* `Papers.arxiv_2404_17428.exists_isNonRedundantBondSet`: Existence of a non-redundant bond set
  (`main.tex:304-305`).
* `Papers.arxiv_2404_17428.nonRedundantBondSet_bound` and
  `Papers.arxiv_2404_17428.sum_choose_two_le_intersectionNumber_and_cyclomaticNumber_eq`:
  Lemma 4 (`lemma:bound`, `main.tex:307-316`).
-/

public section

namespace Papers.arxiv_2404_17428

open SimpleGraph

section BondLemmas

variable {V : Type*}

/-- Lemma 1 (`lemma:bond_pairwise_intersect`, `main.tex:247-251`): for a tree-edge `e ∈ E(T)`,
every edge in `b_e \ {e}` is a cycle-edge, and any two edges in `b_e \ {e}` determine
tree-cycles that intersect (sharing `e`). -/
theorem bond_pairwise_intersect {G T : SimpleGraph V} (hTG : T ≤ G) (hT : T.IsTree)
    {e : Sym2 V} (he : e ∈ T.edgeSet) :
    bond G T e \ {e} ⊆ G.edgeSet \ T.edgeSet ∧
      ∀ f₁ ∈ bond G T e \ {e}, ∀ f₂ ∈ bond G T e \ {e}, treeCyclesIntersect hT f₁ f₂ := by
  constructor
  · rintro f ⟨hf_bond, hne⟩
    have hfG : f ∈ G.edgeSet := bond_subset_edgeSet hf_bond
    refine ⟨hfG, fun hfT ↦ hne ?_⟩
    exact (mem_bond_of_mem_treeEdgeSet_iff hTG hT hfT).mp hf_bond
  · rintro f₁ ⟨hf₁, _⟩ f₂ ⟨hf₂, _⟩
    rw [treeCyclesIntersect_iff]
    exact ⟨e, (mem_bond_iff_mem_treeCycleEdges hT he (bond_subset_edgeSet hf₁)).mp hf₁,
      (mem_bond_iff_mem_treeCycleEdges hT he (bond_subset_edgeSet hf₂)).mp hf₂⟩

/-- Lemma 2 (`lemma:cycle_edge_every_bond`, `main.tex:262-266`): every cycle-edge `s(v, w)`
belongs to the bond `bond G T e` for every edge `e` on the unique tree path `treePath hT v w`. -/
theorem cycle_edge_mem_bond_of_mem_treePath {G T : SimpleGraph V} (hT : T.IsTree)
    {v w : V} (hf : s(v, w) ∈ G.edgeSet \ T.edgeSet)
    {e : Sym2 V} (he : e ∈ (treePath hT v w).edges) :
    s(v, w) ∈ bond G T e :=
  (mem_bond_iff_mem_treePath_edges hT).mpr ⟨hf.1, he⟩

/-- Corollary 3 (`coro:cycle_edge_2_bonds`, `main.tex:274-276`): every cycle-edge belongs to at
least two fundamental bonds. -/
theorem two_le_card_bonds_of_cycle_edge [Finite V] {G T : SimpleGraph V} (hT : T.IsTree)
    {f : Sym2 V} (hf : f ∈ G.edgeSet \ T.edgeSet) :
    2 ≤ {e ∈ T.edgeSet | f ∈ bond G T e}.ncard := by
  induction f using Sym2.ind with
  | _ v w =>
    have hGvw : G.Adj v w := hf.1
    have hTvw : ¬T.Adj v w := hf.2
    have hne : v ≠ w := G.ne_of_adj hGvw
    set p := treePath hT v w
    have hlen : 2 ≤ p.length := by
      cases hp : p with
      | nil => exact (hne rfl).elim
      | @cons _ u _ hvu p' =>
        cases hp' : p' with
        | nil => exact (hTvw hvu).elim
        | cons _ _ => simp
    have hnodup : p.edges.Nodup := (treePath_isPath hT v w).edges_nodup
    have hsub : {e : Sym2 V | e ∈ p.edges} ⊆ {e ∈ T.edgeSet | s(v, w) ∈ bond G T e} := by
      intro e he
      exact ⟨mem_edgeSet_of_mem_treePath_edges hT he,
        cycle_edge_mem_bond_of_mem_treePath hT hf he⟩
    have hcard_edges : {e : Sym2 V | e ∈ p.edges}.ncard = p.length := by
      classical
      have hfin :
          ({e : Sym2 V | e ∈ p.edges} : Set (Sym2 V)) = (p.edges.toFinset : Set (Sym2 V)) := by
        ext e
        simp
      rw [hfin, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnodup, Walk.length_edges]
    calc
      2 ≤ p.length := hlen
      _ = {e : Sym2 V | e ∈ p.edges}.ncard := hcard_edges.symm
      _ ≤ {e ∈ T.edgeSet | s(v, w) ∈ bond G T e}.ncard := Set.ncard_le_ncard hsub

/-- Displayed bond overestimation inequality (`main.tex:288-289`):
`capGraph G T hT ≤ ∑ e ∈ T.edgeFinset, ((bond G T e).ncard - 1).choose 2`. -/
theorem capGraph_le_sum_bond_choose_two [Finite V] {G T : SimpleGraph V} [Fintype T.edgeSet]
    (hTG : T ≤ G) (hT : T.IsTree) :
    capGraph G T hT ≤ ∑ e ∈ T.edgeFinset, ((bond G T e).ncard - 1).choose 2 := by
  classical
  let P : Sym2 V → Set (Sym2 (Sym2 V)) := fun e ↦
    {p | ∃ f₁ ∈ bond G T e \ {e}, ∃ f₂ ∈ bond G T e \ {e}, f₁ ≠ f₂ ∧ p = s(f₁, f₂)}
  have hsub : intersectingCyclePairs G T hT ⊆ ⋃ e ∈ (T.edgeFinset : Set (Sym2 V)), P e := by
    intro p hp
    rcases (mem_intersectingCyclePairs hT).mp hp with ⟨f₁, hf₁, f₂, hf₂, hne, hint, rfl⟩
    rw [treeCyclesIntersect_iff_exists_treeEdge hT hne hf₁.2] at hint
    rcases hint with ⟨e, heT, he1, he2⟩
    refine Set.mem_biUnion (mem_edgeFinset.mpr heT) ?_
    have hb1 : f₁ ∈ bond G T e \ {e} :=
      ⟨(mem_bond_iff_mem_treeCycleEdges hT heT hf₁.1).mpr he1, fun h ↦ hf₁.2 (h ▸ heT)⟩
    have hb2 : f₂ ∈ bond G T e \ {e} :=
      ⟨(mem_bond_iff_mem_treeCycleEdges hT heT hf₂.1).mpr he2, fun h ↦ hf₂.2 (h ▸ heT)⟩
    exact ⟨f₁, hb1, f₂, hb2, hne, rfl⟩
  have hcardP : ∀ e ∈ T.edgeFinset, (P e).ncard = ((bond G T e).ncard - 1).choose 2 := by
    intro e he
    have heT : e ∈ T.edgeSet := mem_edgeFinset.mp he
    rw [ncard_unorderedPairs_eq_choose_two (Set.toFinite _),
      Set.ncard_sdiff_singleton_of_mem (self_mem_bond hTG hT heT)]
  let IFin : Finset (Sym2 (Sym2 V)) := (Set.toFinite (intersectingCyclePairs G T hT)).toFinset
  let PFin : Sym2 V → Finset (Sym2 (Sym2 V)) := fun e ↦ (Set.toFinite (P e)).toFinset
  have hle_fin : IFin ⊆ T.edgeFinset.biUnion PFin := by
    intro p hp
    have hp' := hsub ((Set.Finite.mem_toFinset _).mp hp)
    simp only [Set.mem_iUnion, Finset.mem_coe] at hp'
    rcases hp' with ⟨e, he, hPe⟩
    exact Finset.mem_biUnion.mpr ⟨e, he, (Set.Finite.mem_toFinset _).mpr hPe⟩
  calc
    capGraph G T hT = IFin.card := by
      rw [capGraph_eq_ncard, Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
    _ ≤ (T.edgeFinset.biUnion PFin).card := Finset.card_le_card hle_fin
    _ ≤ ∑ e ∈ T.edgeFinset, (PFin e).card := Finset.card_biUnion_le
    _ = ∑ e ∈ T.edgeFinset, ((bond G T e).ncard - 1).choose 2 := by
      refine Finset.sum_congr rfl fun e he ↦ ?_
      rw [← Set.ncard_eq_toFinset_card (P e) (Set.toFinite _), hcardP e he]

/-- Existence of a non-redundant bond set for any spanning tree `T` of a finite graph `G`
(`main.tex:304-305`). -/
theorem exists_isNonRedundantBondSet [Finite V] {G T : SimpleGraph V}
    (hTG : T ≤ G) (hT : T.IsTree) :
    ∃ bHat : Sym2 V → Set (Sym2 V), IsNonRedundantBondSet G T bHat := by
  classical
  have hhas : ∀ f ∈ G.edgeSet, ∃ e ∈ T.edgeSet, f ∈ bond G T e := by
    intro f hf
    by_cases hfT : f ∈ T.edgeSet
    · exact ⟨f, hfT, self_mem_bond hTG hT hfT⟩
    · have h2 := two_le_card_bonds_of_cycle_edge hT ⟨hf, hfT⟩
      have hpos : 0 < {e ∈ T.edgeSet | f ∈ bond G T e}.ncard := by omega
      obtain ⟨e, he⟩ := Set.nonempty_of_ncard_ne_zero (Nat.ne_of_gt hpos)
      exact ⟨e, he.1, he.2⟩
  let owner : Sym2 V → Sym2 V := fun f ↦
    if hf : f ∈ G.edgeSet then (hhas f hf).choose else f
  refine ⟨fun e ↦ {f ∈ G.edgeSet | owner f = e}, ⟨?_, ?_⟩⟩
  · intro e _ f ⟨hfG, hown⟩
    have hspec := (hhas f hfG).choose_spec
    have heq : (hhas f hfG).choose = e := by simpa [owner, hfG] using hown
    rw [← heq]
    exact hspec.2
  · intro f hfG
    refine ⟨owner f, ?_, ?_⟩
    · have hspec := (hhas f hfG).choose_spec
      refine ⟨by simpa [owner, hfG] using hspec.1, hfG, rfl⟩
    · rintro e ⟨_, _, rfl⟩
      rfl

/-- In any non-redundant bond set, every tree-edge `e` belongs to `bHat e`. -/
theorem self_mem_nonRedundantBond {G T : SimpleGraph V} (hTG : T ≤ G) (hT : T.IsTree)
    {bHat : Sym2 V → Set (Sym2 V)} (hbHat : IsNonRedundantBondSet G T bHat)
    {e : Sym2 V} (he : e ∈ T.edgeSet) : e ∈ bHat e := by
  obtain ⟨e', ⟨he'T, he_mem⟩, _⟩ := hbHat.existsUnique e (edgeSet_mono hTG he)
  have he_bond : e ∈ bond G T e' := hbHat.subset_bond e' he'T he_mem
  have heq : e = e' := (mem_bond_of_mem_treeEdgeSet_iff hTG hT he).mp he_bond
  rwa [← heq] at he_mem

/-- General spanning-tree version of Lemma 4 (`lemma:bound`, `main.tex:307-316`):
for any spanning tree `T` of `G` and any non-redundant bond set `bHat`, letting
`φ_e = |bHat e| - 1`, we have `∑_{e ∈ E(T)} choose(φ_e, 2) ≤ capGraph G T hT` and
`cyclomaticNumber G = ∑_{e ∈ E(T)} φ_e`. -/
theorem nonRedundantBondSet_bound [Finite V] {G T : SimpleGraph V} [Fintype T.edgeSet]
    (hTG : T ≤ G) (hT : T.IsTree) {bHat : Sym2 V → Set (Sym2 V)}
    (hbHat : IsNonRedundantBondSet G T bHat) :
    (∑ e ∈ T.edgeFinset, ((bHat e).ncard - 1).choose 2 ≤ capGraph G T hT) ∧
      cyclomaticNumber G = ∑ e ∈ T.edgeFinset, ((bHat e).ncard - 1) := by
  classical
  have hmem_self : ∀ e ∈ T.edgeSet, e ∈ bHat e := fun _ he ↦
    self_mem_nonRedundantBond hTG hT hbHat he
  have hdiff_sub : ∀ e ∈ T.edgeSet, bHat e \ {e} ⊆ G.edgeSet \ T.edgeSet := by
    intro e he
    exact (Set.sdiff_subset_sdiff_left (hbHat.subset_bond e he)).trans
      (bond_pairwise_intersect hTG hT he).1
  let BFin : Sym2 V → Finset (Sym2 V) := fun e ↦ (Set.toFinite (bHat e \ {e})).toFinset
  have hdisj : Set.PairwiseDisjoint (T.edgeFinset : Set (Sym2 V)) BFin := by
    intro e₁ he₁ e₂ he₂ hne
    change Disjoint (BFin e₁) (BFin e₂)
    rw [Finset.disjoint_left]
    intro f hf1 hf2
    have hf1' : f ∈ bHat e₁ \ {e₁} := (Set.Finite.mem_toFinset _).mp hf1
    have hf2' : f ∈ bHat e₂ \ {e₂} := (Set.Finite.mem_toFinset _).mp hf2
    have hfG : f ∈ G.edgeSet := (hdiff_sub e₁ (mem_edgeFinset.mp he₁) hf1').1
    obtain ⟨e₀, _, huniq⟩ := hbHat.existsUnique f hfG
    have heq1 : e₁ = e₀ := huniq e₁ ⟨mem_edgeFinset.mp he₁, hf1'.1⟩
    have heq2 : e₂ = e₀ := huniq e₂ ⟨mem_edgeFinset.mp he₂, hf2'.1⟩
    exact hne (heq1.trans heq2.symm)
  constructor
  · let Q : Sym2 V → Set (Sym2 (Sym2 V)) := fun e ↦
      {p | ∃ f₁ ∈ bHat e \ {e}, ∃ f₂ ∈ bHat e \ {e}, f₁ ≠ f₂ ∧ p = s(f₁, f₂)}
    let QFin : Sym2 V → Finset (Sym2 (Sym2 V)) := fun e ↦ (Set.toFinite (Q e)).toFinset
    let IFin : Finset (Sym2 (Sym2 V)) := (Set.toFinite (intersectingCyclePairs G T hT)).toFinset
    have hQsub : ∀ e ∈ T.edgeFinset, Q e ⊆ intersectingCyclePairs G T hT := by
      rintro e he p ⟨f₁, hf1, f₂, hf2, hne, rfl⟩
      have heT : e ∈ T.edgeSet := mem_edgeFinset.mp he
      have hb1 : f₁ ∈ bond G T e \ {e} := ⟨hbHat.subset_bond e heT hf1.1, hf1.2⟩
      have hb2 : f₂ ∈ bond G T e \ {e} := ⟨hbHat.subset_bond e heT hf2.1, hf2.2⟩
      exact (mem_intersectingCyclePairs_mk hT).mpr
        ⟨hdiff_sub e heT hf1, hdiff_sub e heT hf2, hne,
          (bond_pairwise_intersect hTG hT heT).2 f₁ hb1 f₂ hb2⟩
    have hQdisj : Set.PairwiseDisjoint (T.edgeFinset : Set (Sym2 V)) QFin := by
      intro e₁ he₁ e₂ he₂ hne
      change Disjoint (QFin e₁) (QFin e₂)
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rcases (Set.Finite.mem_toFinset _).mp hp1 with ⟨f₁, hf1, _, _, _, rfl⟩
      rcases (Set.Finite.mem_toFinset _).mp hp2 with ⟨g₁, hg1, g₂, hg2, _, heq⟩
      rw [Sym2.eq_iff] at heq
      have hf1_in_2 : f₁ ∈ bHat e₂ \ {e₂} := by
        rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact hg1
        · exact hg2
      exact Finset.disjoint_left.mp (hdisj he₁ he₂ hne)
        ((Set.Finite.mem_toFinset _).mpr hf1) ((Set.Finite.mem_toFinset _).mpr hf1_in_2)
    have hbiU_sub : T.edgeFinset.biUnion QFin ⊆ IFin := by
      intro p hp
      rcases Finset.mem_biUnion.mp hp with ⟨e, he, hpe⟩
      exact (Set.Finite.mem_toFinset _).mpr (hQsub e he ((Set.Finite.mem_toFinset _).mp hpe))
    calc
      ∑ e ∈ T.edgeFinset, ((bHat e).ncard - 1).choose 2
          = ∑ e ∈ T.edgeFinset, (QFin e).card := by
            refine Finset.sum_congr rfl fun e he ↦ ?_
            have heT : e ∈ T.edgeSet := mem_edgeFinset.mp he
            rw [← Set.ncard_eq_toFinset_card (Q e) (Set.toFinite _),
              ncard_unorderedPairs_eq_choose_two (Set.toFinite _),
              Set.ncard_sdiff_singleton_of_mem (hmem_self e heT)]
      _ = (T.edgeFinset.biUnion QFin).card := (Finset.card_biUnion hQdisj).symm
      _ ≤ IFin.card := Finset.card_le_card hbiU_sub
      _ = capGraph G T hT := by
            rw [capGraph_eq_ncard, Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
  · let CFin : Finset (Sym2 V) := (Set.toFinite (G.edgeSet \ T.edgeSet)).toFinset
    have hpart : T.edgeFinset.biUnion BFin = CFin := by
      ext f
      simp only [Finset.mem_biUnion, BFin, CFin, Set.Finite.mem_toFinset]
      constructor
      · rintro ⟨e, he, hf⟩
        exact hdiff_sub e (mem_edgeFinset.mp he) hf
      · rintro ⟨hfG, hfT⟩
        obtain ⟨e, ⟨heT, hfb⟩, _⟩ := hbHat.existsUnique f hfG
        refine ⟨e, mem_edgeFinset.mpr heT, hfb, ?_⟩
        intro hfe
        exact hfT (hfe ▸ heT)
    rw [cyclomaticNumber_eq_ncard_sdiff hTG hT,
      Set.ncard_eq_toFinset_card (G.edgeSet \ T.edgeSet) (Set.toFinite _)]
    change CFin.card = ∑ e ∈ T.edgeFinset, ((bHat e).ncard - 1)
    rw [← hpart, Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have heT : e ∈ T.edgeSet := mem_edgeFinset.mp he
    rw [← Set.ncard_eq_toFinset_card (bHat e \ {e}) (Set.toFinite _),
      Set.ncard_sdiff_singleton_of_mem (hmem_self e heT)]

/-- Lemma 4 (`lemma:bound`, `main.tex:307-316`): if `T` is a solution of the MSTCI problem for `G`
and `bHat` is a non-redundant bond set, then with `φ_e = |bHat e| - 1`,
`∑_{e ∈ E(T)} choose(φ_e, 2) ≤ intersectionNumber G` and `cyclomaticNumber G = ∑_{e ∈ E(T)} φ_e`. -/
theorem sum_choose_two_le_intersectionNumber_and_cyclomaticNumber_eq
    [Finite V] {G T : SimpleGraph V} [Fintype T.edgeSet] {hT : T.IsTree}
    (hSol : IsMSTCISolution G T hT) {bHat : Sym2 V → Set (Sym2 V)}
    (hbHat : IsNonRedundantBondSet G T bHat) :
    (∑ e ∈ T.edgeFinset, ((bHat e).ncard - 1).choose 2 ≤ intersectionNumber G) ∧
      cyclomaticNumber G = ∑ e ∈ T.edgeFinset, ((bHat e).ncard - 1) := by
  rw [hSol.intersectionNumber_eq]
  exact nonRedundantBondSet_bound hSol.le hT hbHat

end BondLemmas

end Papers.arxiv_2404_17428

end
