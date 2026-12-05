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
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Combinatorics.SimpleGraph.Finite
import Papers.arxiv_2404_17428.Bonds
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Star Spanning Trees and Graphs with a Universal Vertex

This module proves unconditionally under standard Lean axioms the star spanning tree results
recalled in Section 2.2 of Dubinsky, Chao, Massri, and Taubin (`arXiv:2404.17428`):

## Main results

* `Papers.arxiv_2404_17428.capGraph_starGraph_eq_sum_choose_two`: Explicit formula for
  $\cap_G(T_s)$ in terms of vertex degrees.
* `Papers.arxiv_2404_17428.capGraph_starGraph_le`: Theorem 5 (`teo:universal_vertex`,
  `main.tex:335-341`, originally Chen et al. 2022), proved here by leaf-deletion induction and a
  bond-degree injection.
* `Papers.arxiv_2404_17428.starGraph_isMSTCISolution`: Corollary 6 (`coro:star_solves_mstci`,
  `main.tex:343-346`).
* `Papers.arxiv_2404_17428.intersectionNumber_eq_star_formula`: Lemma 7
  (`lemma:star_formula`, `main.tex:348-351`).
* `Papers.arxiv_2404_17428.exists_isUniversal_of_dense`: Dense-graph universal vertex remark
  (`main.tex:165`).
-/

public section

namespace Papers.arxiv_2404_17428

open SimpleGraph

section StarFormula

variable {V : Type*}

/-- In `starGraph v`, the unique path between two distinct non-center vertices `a, b ≠ v`
has edges `[s(a, v), s(v, b)]`. -/
private lemma treePath_starGraph_edges {v a b : V} (hav : a ≠ v) (hbv : b ≠ v) (hab : a ≠ b) :
    (treePath (isTree_starGraph v) a b).edges = [s(a, v), s(v, b)] := by
  let p : (starGraph v).Walk a b :=
    Walk.cons (starGraph_center_adj' hav.symm)
      (Walk.cons (starGraph_center_adj hbv.symm) Walk.nil)
  have hp : p.IsPath := by
    rw [Walk.isPath_def]
    simp [p, hav, hbv.symm, hab]
  rw [← treePath_eq_of_isPath (isTree_starGraph v) hp]
  rfl

/-- Characterization of `G.edgeSet \ (starGraph v).edgeSet` for a universal vertex `v`. -/
private lemma mem_sdiff_starGraph_edgeSet {G : SimpleGraph V} {v : V} {f : Sym2 V} :
    f ∈ G.edgeSet \ (starGraph v).edgeSet ↔ f ∈ G.edgeSet ∧ v ∉ f := by
  induction f using Sym2.ind with
  | _ a b =>
    simp only [Set.mem_sdiff, mem_edgeSet, starGraph_adj, Sym2.mem_iff, not_or]
    constructor
    · rintro ⟨hab, hns⟩
      refine ⟨hab, ?_, ?_⟩
      · intro h; exact hns ⟨G.ne_of_adj hab, Or.inl h.symm⟩
      · intro h; exact hns ⟨G.ne_of_adj hab, Or.inr h.symm⟩
    · rintro ⟨hab, ha, hb⟩
      exact ⟨hab, fun h ↦ by rcases h.2 with rfl | rfl <;> [exact ha rfl; exact hb rfl]⟩

/-- Two distinct cycle-edges of `starGraph v` have intersecting tree-cycles iff they share a
vertex `u ≠ v`. -/
private lemma treeCyclesIntersect_starGraph_iff {G : SimpleGraph V} {v : V}
    {f₁ f₂ : Sym2 V} (hf₁ : f₁ ∈ G.edgeSet \ (starGraph v).edgeSet)
    (hf₂ : f₂ ∈ G.edgeSet \ (starGraph v).edgeSet) (hne : f₁ ≠ f₂) :
    treeCyclesIntersect (isTree_starGraph v) f₁ f₂ ↔ ∃ u : V, u ≠ v ∧ u ∈ f₁ ∧ u ∈ f₂ := by
  rw [treeCyclesIntersect_iff_exists_treeEdge (isTree_starGraph v) hne hf₁.2]
  have hmem_star : ∀ {f : Sym2 V} (hf : f ∈ G.edgeSet \ (starGraph v).edgeSet) {u : V},
      u ≠ v → (s(v, u) ∈ treeCycleEdges (isTree_starGraph v) f ↔ u ∈ f) := by
    intro f hf u huv
    induction f using Sym2.ind with
    | _ a b =>
      have hav : a ≠ v := fun h ↦ (mem_sdiff_starGraph_edgeSet.mp hf).2 (by simp [h])
      have hbv : b ≠ v := fun h ↦ (mem_sdiff_starGraph_edgeSet.mp hf).2 (by simp [h])
      have hab : a ≠ b := G.ne_of_adj hf.1
      have heS : s(v, u) ∈ (starGraph v).edgeSet := starGraph_center_adj huv.symm
      rw [mem_treeCycleEdges_iff_mem_treePath_edges (isTree_starGraph v) heS hf.2,
        treePath_starGraph_edges hav hbv hab]
      simp only [List.mem_cons, List.not_mem_nil, or_false, Sym2.eq_iff, Sym2.mem_iff]
      constructor
      · rintro ((⟨hva, _⟩ | ⟨_, hau⟩) | (⟨_, hbu⟩ | ⟨hvb, _⟩))
        · exact (hav hva.symm).elim
        · exact Or.inl hau
        · exact Or.inr hbu
        · exact (hbv hvb.symm).elim
      · rintro (rfl | rfl) <;> simp
  constructor
  · rintro ⟨e, heS, h1, h2⟩
    induction e using Sym2.ind with
    | _ x y =>
      have hxy := starGraph_adj.mp heS
      rcases hxy.2 with rfl | rfl
      · exact ⟨y, hxy.1.symm, (hmem_star hf₁ hxy.1.symm).mp h1,
          (hmem_star hf₂ hxy.1.symm).mp h2⟩
      · rw [Sym2.eq_swap] at h1 h2
        exact ⟨x, hxy.1, (hmem_star hf₁ hxy.1).mp h1, (hmem_star hf₂ hxy.1).mp h2⟩
  · rintro ⟨u, huv, hu1, hu2⟩
    exact ⟨s(v, u), starGraph_center_adj huv.symm,
      (hmem_star hf₁ huv).mpr hu1, (hmem_star hf₂ huv).mpr hu2⟩

/-- Two distinct elements of `Sym2 V` share at most one vertex. -/
private lemma eq_of_mem_sym2_of_mem_sym2 {f₁ f₂ : Sym2 V} {u₁ u₂ : V}
    (h11 : u₁ ∈ f₁) (h21 : u₂ ∈ f₁) (h12 : u₁ ∈ f₂) (h22 : u₂ ∈ f₂) (hne : u₁ ≠ u₂) :
    f₁ = f₂ := by
  induction f₁ using Sym2.ind with
  | _ a b =>
    induction f₂ using Sym2.ind with
    | _ c d =>
      simp only [Sym2.mem_iff] at h11 h21 h12 h22
      rw [Sym2.eq_iff]
      rcases h11 with rfl | rfl <;> rcases h21 with rfl | rfl <;>
        rcases h12 with h1 | h1 <;> rcases h22 with h2 | h2 <;>
        first | exact (hne rfl).elim | exact Or.inl ⟨h1, h2⟩ | exact Or.inr ⟨h1, h2⟩ |
          exact Or.inl ⟨h2, h1⟩ | exact Or.inr ⟨h2, h1⟩ |
          exact (hne (h1.trans h2.symm)).elim

/-- Explicit degree formula for `capGraph G (starGraph v)` (`lemma:star_formula`,
`main.tex:348-351`) using `Set.ncard` without decidability assumptions. -/
theorem capGraph_starGraph_eq_sum_ncard [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {v : V} (hv : G.IsUniversal v) :
    capGraph G (starGraph v) (isTree_starGraph v) =
      ∑ u ∈ Finset.univ.erase v, ((G.neighborSet u).ncard - 1).choose 2 := by
  classical
  let B : V → Set (Sym2 V) := fun u ↦ {f ∈ G.edgeSet \ (starGraph v).edgeSet | u ∈ f}
  let P : V → Set (Sym2 (Sym2 V)) := fun u ↦
    {p | ∃ f₁ ∈ B u, ∃ f₂ ∈ B u, f₁ ≠ f₂ ∧ p = s(f₁, f₂)}
  let PFin : V → Finset (Sym2 (Sym2 V)) := fun u ↦ (Set.toFinite (P u)).toFinset
  let IFin : Finset (Sym2 (Sym2 V)) :=
    (Set.toFinite (intersectingCyclePairs G (starGraph v) (isTree_starGraph v))).toFinset
  have hBcard : ∀ u ∈ Finset.univ.erase v, (B u).ncard = (G.neighborSet u).ncard - 1 := by
    intro u hu
    have huv : u ≠ v := (Finset.mem_erase.mp hu).1
    have hvmem : v ∈ G.neighborSet u := (hv huv.symm).symm
    let emb : V → Sym2 V := fun w ↦ s(u, w)
    have hinj : Set.InjOn emb (G.neighborSet u \ {v}) := by
      intro w₁ _ w₂ _ heq
      simp only [emb, Sym2.eq_iff] at heq
      rcases heq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    have himg : emb '' (G.neighborSet u \ {v}) = B u := by
      ext f
      constructor
      · rintro ⟨w, ⟨hwadj, hwv⟩, rfl⟩
        have hwv' : w ≠ v := hwv
        refine ⟨mem_sdiff_starGraph_edgeSet.mpr ⟨hwadj, ?_⟩, Sym2.mem_mk_left u w⟩
        intro hmem
        simp only [emb, Sym2.mem_iff] at hmem
        rcases hmem with h1 | h2
        · exact huv h1.symm
        · exact hwv' h2.symm
      · rintro ⟨hf, huf⟩
        induction f using Sym2.ind with
        | _ a b =>
          have hnv := (mem_sdiff_starGraph_edgeSet.mp hf).2
          simp only [Sym2.mem_iff] at huf hnv
          rcases huf with rfl | rfl
          · exact ⟨b, ⟨hf.1, fun h ↦ hnv (Or.inr h.symm)⟩, rfl⟩
          · exact ⟨a, ⟨hf.1.symm, fun h ↦ hnv (Or.inl h.symm)⟩, Sym2.eq_swap⟩
    have hcard_img : (emb '' (G.neighborSet u \ {v})).ncard = (G.neighborSet u \ {v}).ncard := by
      have hfin := Set.toFinite (G.neighborSet u \ {v})
      have hfin' := hfin.image emb
      rw [Set.ncard_eq_toFinset_card _ hfin', Set.ncard_eq_toFinset_card _ hfin]
      have hfeq : hfin'.toFinset = hfin.toFinset.image emb := by
        ext x; simp
      rw [hfeq, Finset.card_image_of_injOn]
      intro a ha b hb h
      exact hinj (hfin.mem_toFinset.mp ha) (hfin.mem_toFinset.mp hb) h
    rw [← himg, hcard_img, Set.ncard_sdiff_singleton_of_mem hvmem]
  have hdisj : Set.PairwiseDisjoint ((Finset.univ.erase v : Finset V) : Set V) PFin := by
    intro u₁ _ u₂ _ hne
    change Disjoint (PFin u₁) (PFin u₂)
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases (Set.Finite.mem_toFinset _).mp hp1 with ⟨f₁, hf1, f₂, hf2, h12, rfl⟩
    rcases (Set.Finite.mem_toFinset _).mp hp2 with ⟨g₁, hg1, g₂, hg2, _, heq⟩
    rw [Sym2.eq_iff] at heq
    have hmem2 : u₂ ∈ f₁ ∧ u₂ ∈ f₂ := by
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hg1.2, hg2.2⟩
      · exact ⟨hg2.2, hg1.2⟩
    exact h12 (eq_of_mem_sym2_of_mem_sym2 hf1.2 hmem2.1 hf2.2 hmem2.2 hne)
  have hbiU : (Finset.univ.erase v).biUnion PFin = IFin := by
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ, and_true, PFin, IFin,
      Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨u, huv, f₁, hf1, f₂, hf2, h12, rfl⟩
      refine (mem_intersectingCyclePairs_mk (isTree_starGraph v)).mpr ⟨hf1.1, hf2.1, h12, ?_⟩
      exact (treeCyclesIntersect_starGraph_iff hf1.1 hf2.1 h12).mpr ⟨u, huv, hf1.2, hf2.2⟩
    · intro hp
      rcases (mem_intersectingCyclePairs (isTree_starGraph v)).mp hp with
        ⟨f₁, hf1, f₂, hf2, h12, hint, rfl⟩
      rcases (treeCyclesIntersect_starGraph_iff hf1 hf2 h12).mp hint with ⟨u, huv, hu1, hu2⟩
      exact ⟨u, huv, f₁, ⟨hf1, hu1⟩, f₂, ⟨hf2, hu2⟩, h12, rfl⟩
  rw [capGraph_eq_ncard, Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
  change IFin.card = _
  rw [← hbiU, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  rw [← Set.ncard_eq_toFinset_card (P u) (Set.toFinite _),
    ncard_unorderedPairs_eq_choose_two (Set.toFinite _), hBcard u hu]

/-- Explicit degree formula for `capGraph G (starGraph v)` using `G.degree`. -/
theorem capGraph_starGraph_eq_sum_choose_two [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v : V} (hv : G.IsUniversal v) :
    capGraph G (starGraph v) (isTree_starGraph v) =
      ∑ u ∈ Finset.univ.erase v, (G.degree u - 1).choose 2 := by
  rw [capGraph_starGraph_eq_sum_ncard hv]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [ncard_neighborSet]

end StarFormula

section UniversalOptimality

/-- Helper: in a duplicate-free list, `idxOf (l[i]) = i`. -/
private lemma nodup_idxOf_getElem {α : Type*} [DecidableEq α] {l : List α}
    (hnd : l.Nodup) {i : ℕ} (hi : i < l.length) : l.idxOf l[i] = i := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    cases i with
    | zero => simp
    | succ j =>
      have hj : j < t.length := Nat.lt_of_succ_lt_succ hi
      have hne : t[j] ≠ a := fun h ↦ hnd.1 (h ▸ List.getElem_mem hj)
      simp only [List.getElem_cons_succ, List.idxOf_cons_ne _ hne.symm]
      exact congrArg Nat.succ (ih hnd.2 hj)

/-- Helper: filtering a duplicate-free list preserves strict index order. -/
private lemma filter_idxOf_lt {α : Type*} [DecidableEq α] {xs : List α} {f : α → Bool}
    {a b : α} (hnd : xs.Nodup) (ha : a ∈ xs.filter f) (hb : b ∈ xs.filter f)
    (hlt : (xs.filter f).idxOf a < (xs.filter f).idxOf b) :
    xs.idxOf a < xs.idxOf b := by
  induction xs with
  | nil => simp at ha
  | cons h t ih =>
    rw [List.nodup_cons] at hnd
    by_cases hfh : f h = true
    · simp only [List.filter_cons_of_pos hfh] at ha hb hlt
      by_cases hah : a = h
      · subst hah
        have hbh : b ≠ a := by rintro rfl; exact Nat.lt_irrefl _ hlt
        rw [List.idxOf_cons_self, List.idxOf_cons_ne _ hbh.symm]
        exact Nat.zero_lt_succ _
      · have hbh : b ≠ h := by
          rintro rfl
          rw [List.idxOf_cons_self] at hlt
          exact Nat.not_lt_zero _ hlt
        rw [List.idxOf_cons_ne _ (Ne.symm hah), List.idxOf_cons_ne _ (Ne.symm hbh)] at hlt ⊢
        exact Nat.succ_lt_succ (ih hnd.2 (by simpa [hah] using ha)
          (by simpa [hbh] using hb) (Nat.lt_of_succ_lt_succ hlt))
    · simp only [List.filter_cons_of_neg (by simpa using hfh)] at ha hb hlt
      have hah : a ≠ h := fun e ↦ hnd.1 (e ▸ (List.mem_filter.mp ha).1)
      have hbh : b ≠ h := fun e ↦ hnd.1 (e ▸ (List.mem_filter.mp hb).1)
      rw [List.idxOf_cons_ne _ (Ne.symm hah), List.idxOf_cons_ne _ (Ne.symm hbh)]
      exact Nat.succ_lt_succ (ih hnd.2 ha hb hlt)

/-- Key bond-degree injection: in a finite graph `G` with universal vertex `v` and spanning tree
`T`, for any vertex `x ≠ v` with parent `q = (treePath hT x v).snd`, the fundamental bond of
`s(x, q)` contains at least `d_G(x) - 1` cycle-edges. -/
private lemma degree_sub_one_le_card_bond_sdiff {V : Type*} [Finite V]
    {G T : SimpleGraph V} (hTG : T ≤ G) (hT : T.IsTree) {v x : V}
    (hv : G.IsUniversal v) (hxv : x ≠ v) :
    let q := (treePath hT x v).snd
    T.Adj x q ∧ s(x, q) ∈ (treePath hT x v).edges ∧
      (G.neighborSet x).ncard - 1 ≤ (bond G T s(x, q) \ {s(x, q)}).ncard := by
  classical
  have hstep : ∃ (q : V) (hxq : T.Adj x q) (rest : T.Walk q v),
      treePath hT x v = Walk.cons hxq rest ∧ s(x, q) ∉ rest.edges := by
    have hp := treePath_isPath hT x v
    generalize hpath : treePath hT x v = p at hp
    cases p with
    | nil => exact (hxv rfl).elim
    | @cons _ q _ hxq rest =>
      have hnotmem : s(x, q) ∉ rest.edges := by
        have hnodup := hp.edges_nodup
        rw [Walk.edges_cons, List.nodup_cons] at hnodup
        exact hnodup.1
      exact ⟨q, hxq, rest, rfl, hnotmem⟩
  rcases hstep with ⟨q, hxq, rest, hpath_eq, hnotmem⟩
  have hq_eq : (treePath hT x v).snd = q := by rw [hpath_eq]; simp
  rw [hq_eq]
  refine ⟨hxq, ?_, ?_⟩
  · rw [hpath_eq]; simp
  · have hq_reach_v : (T.deleteEdges {s(x, q)}).Reachable q v := by
      rw [reachable_deleteEdges_iff_exists_walk]
      exact ⟨rest, hnotmem⟩
    have hcomp := deleteEdges_two_components hT hxq
    have hnot_xv : ¬(T.deleteEdges {s(x, q)}).Reachable x v := fun h ↦
      hcomp.1 (h.trans hq_reach_v.symm)
    let ψ : V → Sym2 V := fun y ↦
      if (T.deleteEdges {s(x, q)}).Reachable x y then s(v, y) else s(x, y)
    have hmaps : ψ '' (G.neighborSet x \ {q}) ⊆ bond G T s(x, q) \ {s(x, q)} := by
      rintro f ⟨y, ⟨hxy, hyq⟩, rfl⟩
      have hyx : y ≠ x := (G.ne_of_adj hxy).symm
      have hyq' : y ≠ q := hyq
      by_cases hreach : (T.deleteEdges {s(x, q)}).Reachable x y
      · simp only [ψ, hreach, ↓reduceIte]
        have hyv : y ≠ v := fun h ↦ hnot_xv (h ▸ hreach)
        have hnot_vy : ¬(T.deleteEdges {s(x, q)}).Reachable v y := fun h ↦
          hnot_xv (hreach.trans h.symm)
        refine ⟨mem_bond_mk.mpr ⟨hv hyv.symm, hnot_vy⟩, ?_⟩
        intro heq
        have heq' : s(v, y) = s(x, q) := heq
        rw [Sym2.eq_iff] at heq'
        rcases heq' with ⟨hvx, _⟩ | ⟨_, hyx'⟩
        · exact hxv hvx.symm
        · exact hyx hyx'
      · simp only [ψ, hreach, ↓reduceIte]
        refine ⟨mem_bond_mk.mpr ⟨hxy, hreach⟩, ?_⟩
        intro heq
        have heq' : s(x, y) = s(x, q) := heq
        rw [Sym2.eq_iff] at heq'
        rcases heq' with ⟨_, hyq''⟩ | ⟨_, hyx'⟩
        · exact hyq' hyq''
        · exact hyx hyx'
    have hinj : Set.InjOn ψ (G.neighborSet x \ {q}) := by
      intro y₁ hy₁ y₂ hy₂ heq
      have hy1x : y₁ ≠ x := (G.ne_of_adj hy₁.1).symm
      have hy2x : y₂ ≠ x := (G.ne_of_adj hy₂.1).symm
      by_cases h1 : (T.deleteEdges {s(x, q)}).Reachable x y₁ <;>
        by_cases h2 : (T.deleteEdges {s(x, q)}).Reachable x y₂
      · simp only [ψ, h1, h2, ↓reduceIte, Sym2.eq_iff] at heq
        rcases heq with ⟨_, h⟩ | ⟨rfl, rfl⟩ <;> [exact h; rfl]
      · simp only [ψ, h1, h2, ↓reduceIte, Sym2.eq_iff] at heq
        rcases heq with ⟨hvx, _⟩ | ⟨_, hy1x'⟩
        · exact (hxv hvx.symm).elim
        · exact (hy1x hy1x').elim
      · simp only [ψ, h1, h2, ↓reduceIte, Sym2.eq_iff] at heq
        rcases heq with ⟨hxv', _⟩ | ⟨hy2x', _⟩
        · exact (hxv hxv').elim
        · exact (hy2x hy2x'.symm).elim
      · simp only [ψ, h1, h2, ↓reduceIte, Sym2.eq_iff] at heq
        rcases heq with ⟨_, h⟩ | ⟨rfl, rfl⟩ <;> [exact h; rfl]
    have hqmem : q ∈ G.neighborSet x := hTG hxq
    have hfin := Set.toFinite (G.neighborSet x \ {q})
    have hcard_img : (ψ '' (G.neighborSet x \ {q})).ncard = (G.neighborSet x \ {q}).ncard := by
      have hfin' := hfin.image ψ
      rw [Set.ncard_eq_toFinset_card _ hfin', Set.ncard_eq_toFinset_card _ hfin]
      have hfeq : hfin'.toFinset = hfin.toFinset.image ψ := by ext f; simp
      rw [hfeq, Finset.card_image_of_injOn]
      intro a ha b hb h
      exact hinj (hfin.mem_toFinset.mp ha) (hfin.mem_toFinset.mp hb) h
    calc
      (G.neighborSet x).ncard - 1
          = (G.neighborSet x \ {q}).ncard := (Set.ncard_sdiff_singleton_of_mem hqmem).symm
      _ = (ψ '' (G.neighborSet x \ {q})).ncard := hcard_img.symm
      _ ≤ (bond G T s(x, q) \ {s(x, q)}).ncard := Set.ncard_le_ncard hmaps

/-- Prefix walk along a simple path: for any `y ∈ q.support`, there is a simple path `r` from the
start of `q` to `y` whose edges are contained in `q.edges` and whose support consists of vertices
appearing at or before `y` in `q.support`. -/
private lemma exists_prefix_walk_of_mem_support {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    {a b : V} (q : T.Walk a b) (hq : q.IsPath) {y : V} (hy : y ∈ q.support) :
    ∃ (r : T.Walk a y), r.IsPath ∧ r.edges ⊆ q.edges ∧
      ∀ x, x ∈ r.support → x ∈ q.support ∧ q.support.idxOf x ≤ q.support.idxOf y := by
  induction q with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at hy
    subst hy
    refine ⟨Walk.nil, Walk.IsPath.nil, List.Subset.refl _, fun x hx ↦ ?_⟩
    simp only [Walk.support_nil, List.mem_singleton] at hx
    subst hx
    simp
  | @cons u c b huc q' ih =>
    have hq'_path : q'.IsPath := hq.of_cons
    have hu_notmem : u ∉ q'.support := by
      have hnd := hq.support_nodup
      rw [Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1
    by_cases hyu : y = u
    · subst hyu
      refine ⟨Walk.nil, Walk.IsPath.nil, List.nil_subset _, fun x hx ↦ ?_⟩
      simp only [Walk.support_nil, List.mem_singleton] at hx
      subst hx
      simp
    · have hy' : y ∈ q'.support := by
        rw [Walk.support_cons, List.mem_cons] at hy
        exact hy.resolve_left hyu
      obtain ⟨r', hr'_path, hr'_edges, hr'_supp⟩ := ih hq'_path hy'
      refine ⟨Walk.cons huc r', ?_, ?_, ?_⟩
      · rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons]
        exact ⟨fun hu ↦ hu_notmem (hr'_supp u hu).1, hr'_path.support_nodup⟩
      · intro e he
        rw [Walk.edges_cons, List.mem_cons] at he ⊢
        rcases he with rfl | he'
        · exact Or.inl rfl
        · exact Or.inr (hr'_edges he')
      · intro x hx
        rw [Walk.support_cons, List.mem_cons] at hx ⊢
        rcases hx with rfl | hx'
        · exact ⟨Or.inl rfl, by simp⟩
        · obtain ⟨hxq', hidx⟩ := hr'_supp x hx'
          have hxu : x ≠ u := fun h ↦ hu_notmem (h ▸ hxq')
          refine ⟨Or.inr hxq', ?_⟩
          rw [List.idxOf_cons_ne _ hxu.symm, List.idxOf_cons_ne _ (Ne.symm hyu)]
          exact Nat.succ_le_succ hidx

/-- A degree-1 vertex `w` cannot appear on a simple path whose endpoints are both distinct from
`w`. -/
private lemma leaf_notMem_support_of_isPath {V : Type*} {T : SimpleGraph V} {w p u v : V}
    (hleaf : ∀ z, T.Adj w z → z = p) (q : T.Walk u v) (hq : q.IsPath)
    (hu : u ≠ w) (hv : v ≠ w) : w ∉ q.support := by
  induction q with
  | nil =>
    simp [hu.symm]
  | @cons a c b hac q' ih =>
    rw [Walk.support_cons, List.mem_cons]
    push Not
    refine ⟨hu.symm, ?_⟩
    by_cases hcw : c = w
    · subst hcw
      cases q' with
      | nil => exact (hv rfl).elim
      | @cons _ d _ hcd q'' =>
        have ha : a = p := hleaf a hac.symm
        have hd : d = p := hleaf d hcd
        have hnd := hq.support_nodup
        rw [Walk.support_cons, Walk.support_cons, List.nodup_cons] at hnd
        have : a ∈ c :: d :: q''.support.tail := by
          rw [ha, ← hd]
          exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        exact (hnd.1 (by simpa [Walk.support_cons] using this)).elim
    · exact ih hq.of_cons hcw hv

/-- Lifting a walk whose support stays in `s` to `T.induce s`. -/
private lemma exists_walk_induce {V : Type*} {T : SimpleGraph V} {s : Set V} {u v : V}
    (q : T.Walk u v) (hq : ∀ x ∈ q.support, x ∈ s) :
    ∃ (hu : u ∈ s) (hv : v ∈ s), Nonempty ((T.induce s).Walk ⟨u, hu⟩ ⟨v, hv⟩) := by
  induction q with
  | @nil u =>
    have hu : u ∈ s := hq u (by simp)
    exact ⟨hu, hu, ⟨Walk.nil⟩⟩
  | @cons a c b hac q' ih =>
    have ha : a ∈ s := hq a (by simp)
    obtain ⟨hc, hb, ⟨r'⟩⟩ := ih (fun x hx ↦ hq x (by simp [hx]))
    exact ⟨ha, hb, ⟨Walk.cons (show (T.induce s).Adj ⟨a, ha⟩ ⟨c, hc⟩ from hac) r'⟩⟩

/-- Deleting a leaf `w ≠ v` from a tree `T` produces a tree on `{x : V | x ≠ w}`. -/
private lemma isTree_induce_compl_leaf {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {v w p : V} (hvw : v ≠ w) (hleaf : ∀ z, T.Adj w z → z = p) :
    (T.induce {x : V | x ≠ w}).IsTree := by
  have : Nonempty {x : V // x ≠ w} := ⟨⟨v, hvw⟩⟩
  refine ⟨⟨fun a b ↦ ?_⟩, hT.isAcyclic.induce _⟩
  have hnotmem := leaf_notMem_support_of_isPath hleaf (treePath hT a.1 b.1)
    (treePath_isPath hT a.1 b.1) a.2 b.2
  have hsupp : ∀ x ∈ (treePath hT a.1 b.1).support, x ∈ {x : V | x ≠ w} := fun x hx hxw ↦
    hnotmem (hxw ▸ hx)
  obtain ⟨_, _, ⟨q'⟩⟩ := exists_walk_induce (treePath hT a.1 b.1) hsupp
  exact ⟨q'⟩

/-- In the tree `T' = T.induce {x | x ≠ w}` obtained by deleting a leaf `w`, the edges of
`treePath hT' a b` map bijectively under `Sym2.map Subtype.val` to the edges of
`treePath hT a.1 b.1`. -/
private lemma treePath_induce_leaf_edges {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {w : V} (hT' : (T.induce {x : V | x ≠ w}).IsTree) (a b : {x : V // x ≠ w}) :
    (treePath hT' a b).edges.map (Sym2.map Subtype.val) = (treePath hT a.1 b.1).edges := by
  let emb : (T.induce {x : V | x ≠ w}) →g T := (Embedding.induce _).toHom
  have hmap_path : ((treePath hT' a b).map emb).IsPath :=
    (treePath_isPath hT' a b).map Subtype.val_injective
  have hmap_eq : (treePath hT' a b).map emb = treePath hT a.1 b.1 :=
    treePath_eq_of_isPath hT hmap_path
  have hedges : ((treePath hT' a b).map emb).edges =
      (treePath hT' a b).edges.map (Sym2.map Subtype.val) :=
    Walk.edges_map emb (treePath hT' a b)
  rw [← hedges]
  exact congrArg Walk.edges hmap_eq

/-- From a leaf `w` with unique `T`-neighbor `p`, `treePath hT w z.1` consists of the edge
`s(w, p)` followed by the mapped `treePath hT' p' z`. -/
private lemma treePath_from_leaf_edges {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {w p : V} (hwp : T.Adj w p)
    (hT' : (T.induce {x : V | x ≠ w}).IsTree) (z : {x : V // x ≠ w}) :
    (treePath hT w z.1).edges =
      s(w, p) :: (treePath hT' ⟨p, hwp.ne.symm⟩ z).edges.map (Sym2.map Subtype.val) := by
  let emb : (T.induce {x : V | x ≠ w}) →g T := (Embedding.induce _).toHom
  let q : T.Walk p z.1 := (treePath hT' ⟨p, hwp.ne.symm⟩ z).map emb
  have hq_path : q.IsPath := (treePath_isPath hT' ⟨p, hwp.ne.symm⟩ z).map Subtype.val_injective
  have hq_supp : q.support = (treePath hT' ⟨p, hwp.ne.symm⟩ z).support.map Subtype.val :=
    Walk.support_map emb _
  have hw_notmem : w ∉ q.support := by
    rw [hq_supp, List.mem_map]
    rintro ⟨x, _, hxw⟩
    exact x.2 hxw
  have hfull_path : (Walk.cons hwp q).IsPath := by
    rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons]
    exact ⟨hw_notmem, hq_path.support_nodup⟩
  have hq_edges : q.edges = (treePath hT' ⟨p, hwp.ne.symm⟩ z).edges.map (Sym2.map Subtype.val) :=
    Walk.edges_map emb _
  rw [← treePath_eq_of_isPath hT hfull_path, Walk.edges_cons, hq_edges]

/-- Path-shift injection along `treePath hT' v' p'`: maps `A` injectively into `B` so that the
parent edge of every `x ∈ A` (rooted at `v'`) lies on `treePath hT' p' (σ x)`. -/
private lemma exists_pathShift_inj {U : Type*}
    {T' : SimpleGraph U} (hT' : T'.IsTree) {v' p' : U}
    {A B : Finset U} (hvA : v' ∉ A) (hAB : ∀ x ∈ A, x ≠ p' → x ∈ B)
    (hvB : p' ≠ v' → v' ∈ B) :
    ∃ σ : U → U,
      (∀ x ∈ A, σ x ∈ B) ∧
      Set.InjOn σ (A : Set U) ∧
      ∀ x ∈ A, s(x, (treePath hT' x v').snd) ∈ (treePath hT' p' (σ x)).edges := by
  classical
  let P : List U := (treePath hT' v' p').support
  let L : List U := P.filter (fun u ↦ decide (u ∈ A))
  have hP_nodup : P.Nodup := (treePath_isPath hT' v' p').support_nodup
  have hL_nodup : L.Nodup := hP_nodup.filter _
  have hmemL : ∀ u, u ∈ L ↔ u ∈ P ∧ u ∈ A := fun u ↦ by simp [L]
  let σ : U → U := fun u ↦
    if hu : u ∈ L then
      match hidx : L.idxOf u with
      | 0 => v'
      | i + 1 => L[i]'(by
          have hlt : L.idxOf u < L.length := List.idxOf_lt_length_iff.mpr hu
          omega)
    else u
  have hσ_mem : ∀ x ∈ A, σ x ∈ B := by
    intro x hxA
    by_cases hxL : x ∈ L
    · simp only [σ, hxL, ↓reduceDIte]
      split
      · rename_i hidx
        have hpv : p' ≠ v' := by
          rintro rfl
          have hxP : x ∈ P := ((hmemL x).mp hxL).1
          simp only [P, treePath_self, Walk.support_nil, List.mem_singleton] at hxP
          exact hvA (hxP ▸ hxA)
        exact hvB hpv
      · rename_i i hidx
        have hlt : i < L.length := by
          have := List.idxOf_lt_length_iff.mpr hxL
          omega
        have hmem_i : L[i] ∈ L := List.getElem_mem hlt
        have hiA : L[i] ∈ A := ((hmemL _).mp hmem_i).2
        have hne_p : L[i] ≠ p' := by
          intro heq
          have hP_ne : P ≠ [] := Walk.support_ne_nil _
          have hp_last : ∀ u ∈ P, P.idxOf u ≤ P.idxOf p' := by
            intro u hu
            have hlt_len : P.idxOf u < P.length := List.idxOf_lt_length_iff.mpr hu
            have hlast : P.getLast hP_ne = p' := Walk.getLast_support (treePath hT' v' p')
            have hlen_pos : 0 < P.length := List.length_pos_iff_ne_nil.mpr hP_ne
            have hget : P[P.length - 1]'(Nat.sub_lt hlen_pos Nat.one_pos) = p' := by
              rw [← List.getLast_eq_getElem hP_ne, hlast]
            have hp_idx : P.idxOf p' = P.length - 1 := by
              rw [← hget, nodup_idxOf_getElem hP_nodup]
            omega
          have hidx_L_lt : L.idxOf L[i] < L.idxOf x := by
            rw [nodup_idxOf_getElem hL_nodup hlt, hidx]
            exact Nat.lt_succ_self i
          have hP_lt := filter_idxOf_lt hP_nodup hmem_i hxL hidx_L_lt
          rw [heq] at hP_lt
          exact Nat.not_lt.mpr (hp_last x ((hmemL x).mp hxL).1) hP_lt
        exact hAB L[i] hiA hne_p
    · simp only [σ, hxL, ↓reduceDIte]
      have hxp : x ≠ p' := by
        intro hxp
        subst hxp
        have hp_mem : x ∈ P := Walk.end_mem_support (treePath hT' v' x)
        exact hxL ((hmemL x).mpr ⟨hp_mem, hxA⟩)
      exact hAB x hxA hxp
  have hσ_inj : Set.InjOn σ (A : Set U) := by
    intro x hxA y hyA heq
    by_cases hxL : x ∈ L <;> by_cases hyL : y ∈ L
    · simp only [σ, hxL, hyL, ↓reduceDIte] at heq
      split at heq <;> split at heq
      · rename_i hix hiy
        have h1 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hxL)
        have h2 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hyL)
        simp only [hix] at h1
        simp only [hiy] at h2
        exact h1.symm.trans h2
      · rename_i j hiy
        have hjlt : j < L.length := by
          have := List.idxOf_lt_length_iff.mpr hyL
          omega
        have hjA : L[j] ∈ A := ((hmemL _).mp (List.getElem_mem hjlt)).2
        exact (hvA (heq ▸ hjA)).elim
      · rename_i i hix _
        have hilt : i < L.length := by
          have := List.idxOf_lt_length_iff.mpr hxL
          omega
        have hiA : L[i] ∈ A := ((hmemL _).mp (List.getElem_mem hilt)).2
        exact (hvA (heq.symm ▸ hiA)).elim
      · rename_i i hix j hiy
        have hilt : i < L.length := by
          have := List.idxOf_lt_length_iff.mpr hxL
          omega
        have hjlt : j < L.length := by
          have := List.idxOf_lt_length_iff.mpr hyL
          omega
        have hij : i = j := by
          have := congrArg L.idxOf heq
          rwa [nodup_idxOf_getElem hL_nodup hilt, nodup_idxOf_getElem hL_nodup hjlt] at this
        subst hij
        have h1 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hxL)
        have h2 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hyL)
        simp only [hix] at h1
        simp only [hiy] at h2
        exact h1.symm.trans h2
    · simp only [σ, hxL, hyL, ↓reduceDIte] at heq
      split at heq
      · exact (hvA (heq ▸ hyA)).elim
      · rename_i i hix
        have hilt : i < L.length := by
          have := List.idxOf_lt_length_iff.mpr hxL
          omega
        exact (hyL (heq ▸ List.getElem_mem hilt)).elim
    · simp only [σ, hxL, hyL, ↓reduceDIte] at heq
      split at heq
      · exact (hvA (heq.symm ▸ hxA)).elim
      · rename_i j hiy
        have hjlt : j < L.length := by
          have := List.idxOf_lt_length_iff.mpr hyL
          omega
        exact (hxL (heq.symm ▸ List.getElem_mem hjlt)).elim
    · simp only [σ, hxL, hyL, ↓reduceDIte] at heq
      exact heq
  have hσ_edge : ∀ x ∈ A, s(x, (treePath hT' x v').snd) ∈ (treePath hT' p' (σ x)).edges := by
    intro x hxA
    have hxv : x ≠ v' := fun h ↦ hvA (h ▸ hxA)
    set qx := (treePath hT' x v').snd
    have hpar_edge : s(x, qx) ∈ (treePath hT' x v').edges := by
      generalize hpath : treePath hT' x v' = w
      cases w with
      | nil => exact (hxv rfl).elim
      | cons _ _ =>
        have : qx = (Walk.cons ‹_› ‹_›).snd := by rw [← hpath]
        rw [this]
        simp
    have hpar_edge' : s(x, qx) ∈ (treePath hT' v' x).edges :=
      (mem_edges_treePath_comm hT' x v' _).mp hpar_edge
    have hnot_vx : ¬(T'.deleteEdges {s(x, qx)}).Reachable v' x :=
      (not_reachable_deleteEdges_iff_mem_treePath_edges hT' v' x).mpr hpar_edge'
    rw [← not_reachable_deleteEdges_iff_mem_treePath_edges hT' p' (σ x)]
    by_cases hxL : x ∈ L
    · have hxP : x ∈ P := ((hmemL x).mp hxL).1
      obtain ⟨rx, hrx_path, hrx_edges, _⟩ :=
        exists_prefix_walk_of_mem_support (treePath hT' v' p') (treePath_isPath hT' v' p') hxP
      have hrx_eq : rx = treePath hT' v' x := treePath_eq_of_isPath hT' hrx_path
      have hpar_in_P : s(x, qx) ∈ (treePath hT' v' p').edges := hrx_edges (hrx_eq ▸ hpar_edge')
      have hnot_vp : ¬(T'.deleteEdges {s(x, qx)}).Reachable v' p' :=
        (not_reachable_deleteEdges_iff_mem_treePath_edges hT' v' p').mpr hpar_in_P
      have hv_reach_sig : (T'.deleteEdges {s(x, qx)}).Reachable v' (σ x) := by
        simp only [σ, hxL, ↓reduceDIte]
        split
        · exact Reachable.refl v'
        · rename_i i hix
          have hlt : i < L.length := by
            have := List.idxOf_lt_length_iff.mpr hxL
            omega
          have hiL : L[i] ∈ L := List.getElem_mem hlt
          have hiP : L[i] ∈ P := ((hmemL _).mp hiL).1
          obtain ⟨ri, hri_path, _, hri_supp⟩ :=
            exists_prefix_walk_of_mem_support (treePath hT' v' p') (treePath_isPath hT' v' p') hiP
          have hri_eq : ri = treePath hT' v' L[i] := treePath_eq_of_isPath hT' hri_path
          by_contra hnr
          have hmem_e : s(x, qx) ∈ (treePath hT' v' L[i]).edges :=
            (not_reachable_deleteEdges_iff_mem_treePath_edges hT' v' L[i]).mp hnr
          have hx_in_ri : x ∈ ri.support := by
            rw [hri_eq]
            exact Walk.fst_mem_support_of_mem_edges _ hmem_e
          have hle_P : P.idxOf x ≤ P.idxOf L[i] := (hri_supp x hx_in_ri).2
          have hidx_L : L.idxOf L[i] < L.idxOf x := by
            rw [nodup_idxOf_getElem hL_nodup hlt, hix]
            exact Nat.lt_succ_self i
          have hlt_P := filter_idxOf_lt hP_nodup hiL hxL hidx_L
          exact Nat.not_lt.mpr hle_P hlt_P
      exact fun hreach ↦ hnot_vp (hv_reach_sig.trans hreach.symm)
    · simp only [σ, hxL, ↓reduceDIte]
      have hx_notP : x ∉ P := fun h ↦ hxL ((hmemL x).mpr ⟨h, hxA⟩)
      have hv_reach_p : (T'.deleteEdges {s(x, qx)}).Reachable v' p' := by
        by_contra hnr
        have hmem := (not_reachable_deleteEdges_iff_mem_treePath_edges hT' v' p').mp hnr
        exact hx_notP (Walk.fst_mem_support_of_mem_edges _ hmem)
      exact fun hreach ↦ hnot_vx (hv_reach_p.trans hreach)
  exact ⟨σ, hσ_mem, hσ_inj, hσ_edge⟩

/-- Leaf-deletion decomposition of `capGraph G T hT` when `w` is a leaf of `T` with unique
neighbor `p`. -/
private lemma capGraph_leaf_decomp {V : Type*} [Fintype V] [DecidableEq V]
    {G T : SimpleGraph V} [DecidableRel G.Adj] (hTG : T ≤ G) (hT : T.IsTree) {w p : V}
    (hwp : T.Adj w p) (hleaf : ∀ z, T.Adj w z → z = p)
    (hT' : (T.induce {x : V | x ≠ w}).IsTree) :
    let U := {x : V // x ≠ w}
    let G' := G.induce {x : V | x ≠ w}
    let T' := T.induce {x : V | x ≠ w}
    let p' : U := ⟨p, hwp.ne.symm⟩
    let B : Finset U := Finset.univ.filter (fun z : U ↦ G.Adj w z.1 ∧ z.1 ≠ p)
    capGraph G T hT =
      capGraph G' T' hT' + ((G.neighborSet w).ncard - 1).choose 2 +
        ∑ z ∈ B,
          {f' ∈ G'.edgeSet \ T'.edgeSet |
            ∃ e' ∈ (treePath hT' p' z).edges, f' ∈ bond G' T' e' \ {e'}}.ncard := by
  classical
  intro U G' T' p' B
  let ι : U ↪ V := Function.Embedding.subtype (· ≠ w)
  let embSym : Sym2 U ↪ Sym2 V := ⟨Sym2.map ι, Sym2.map.injective ι.injective⟩
  have hemb_not_w : ∀ f' : Sym2 U, w ∉ embSym f' := by
    intro f'
    induction f' using Sym2.ind with
    | _ a b =>
      change w ∉ s(a.1, b.1)
      simp [Sym2.mem_iff, a.2.symm, b.2.symm]
  have hedge_old : ∀ f' : Sym2 U,
      f' ∈ G'.edgeSet \ T'.edgeSet ↔ embSym f' ∈ G.edgeSet \ T.edgeSet := by
    intro f'
    induction f' using Sym2.ind with
    | _ a b => rfl
  have hcyc_old : ∀ f' : Sym2 U, ∀ e' : Sym2 U,
      e' ∈ treeCycleEdges hT' f' ↔ embSym e' ∈ treeCycleEdges hT (embSym f') := by
    intro f' e'
    induction f' using Sym2.ind with
    | _ a b =>
      change e' ∈ treeCycleEdges hT' s(a, b) ↔
        Sym2.map Subtype.val e' ∈ treeCycleEdges hT s(a.1, b.1)
      rw [treeCycleEdges_mk, treeCycleEdges_mk]
      simp only [Set.mem_insert_iff, Set.mem_ofPred_eq]
      rw [← treePath_induce_leaf_edges hT hT' a b, List.mem_map]
      have hinj : Function.Injective (Sym2.map (Subtype.val : U → V)) :=
        Sym2.map.injective Subtype.val_injective
      have hpair : s(a.1, b.1) = Sym2.map Subtype.val s(a, b) := rfl
      rw [hpair, hinj.eq_iff]
      constructor
      · rintro (rfl | h)
        · exact Or.inl rfl
        · exact Or.inr ⟨e', h, rfl⟩
      · rintro (rfl | ⟨e'', he'', heq⟩)
        · exact Or.inl rfl
        · rw [← hinj heq]; exact Or.inr he''
  have hcyc_old_not_w : ∀ (f' : Sym2 U) (e : Sym2 V),
      e ∈ treeCycleEdges hT (embSym f') → w ∉ e := by
    intro f' e he
    induction f' using Sym2.ind with
    | _ a b =>
      change e ∈ treeCycleEdges hT s(a.1, b.1) at he
      rw [treeCycleEdges_mk, Set.mem_insert_iff, Set.mem_ofPred_eq] at he
      rcases he with rfl | he
      · simp [Sym2.mem_iff, a.2.symm, b.2.symm]
      · rw [← treePath_induce_leaf_edges hT hT' a b, List.mem_map] at he
        rcases he with ⟨e', _, rfl⟩
        exact hemb_not_w e'
  have hinter_old : ∀ f₁' f₂' : Sym2 U,
      treeCyclesIntersect hT' f₁' f₂' ↔ treeCyclesIntersect hT (embSym f₁') (embSym f₂') := by
    intro f₁' f₂'
    rw [treeCyclesIntersect_iff, treeCyclesIntersect_iff]
    constructor
    · rintro ⟨e', h1, h2⟩
      exact ⟨embSym e', (hcyc_old f₁' e').mp h1, (hcyc_old f₂' e').mp h2⟩
    · rintro ⟨e, h1, h2⟩
      have hw : w ∉ e := hcyc_old_not_w f₁' e h1
      induction e using Sym2.ind with
      | _ x y =>
        simp only [Sym2.mem_iff, not_or] at hw
        let e' : Sym2 U := s(⟨x, Ne.symm hw.1⟩, ⟨y, Ne.symm hw.2⟩)
        exact ⟨e', (hcyc_old f₁' e').mpr h1, (hcyc_old f₂' e').mpr h2⟩
  let OldOld : Set (Sym2 (Sym2 V)) :=
    {q ∈ intersectingCyclePairs G T hT | ∀ f ∈ q, w ∉ f}
  let NewNew : Set (Sym2 (Sym2 V)) :=
    {q ∈ intersectingCyclePairs G T hT | ∀ f ∈ q, w ∈ f}
  let NewOld : Set (Sym2 (Sym2 V)) :=
    {q ∈ intersectingCyclePairs G T hT | (∃ f ∈ q, w ∈ f) ∧ (∃ f ∈ q, w ∉ f)}
  have hpart_disj1 : Disjoint (Set.toFinite OldOld).toFinset (Set.toFinite NewNew).toFinset := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    have hq1 := (Set.Finite.mem_toFinset _).mp h1
    have hq2 := (Set.Finite.mem_toFinset _).mp h2
    induction q using Sym2.ind with
    | _ f₁ f₂ => exact hq1.2 f₁ (by simp) (hq2.2 f₁ (by simp))
  have hpart_disj2 : Disjoint ((Set.toFinite OldOld).toFinset ∪ (Set.toFinite NewNew).toFinset)
      (Set.toFinite NewOld).toFinset := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    have hq2 := (Set.Finite.mem_toFinset _).mp h2
    rcases Finset.mem_union.mp h1 with h1 | h1
    · have hq1 := (Set.Finite.mem_toFinset _).mp h1
      rcases hq2.2.1 with ⟨f, hfq, hwf⟩
      exact hq1.2 f hfq hwf
    · have hq1 := (Set.Finite.mem_toFinset _).mp h1
      rcases hq2.2.2 with ⟨f, hfq, hwf⟩
      exact hwf (hq1.2 f hfq)
  have hpart_eq : (Set.toFinite (intersectingCyclePairs G T hT)).toFinset =
      ((Set.toFinite OldOld).toFinset ∪ (Set.toFinite NewNew).toFinset) ∪
        (Set.toFinite NewOld).toFinset := by
    ext q
    simp only [Finset.mem_union, Set.Finite.mem_toFinset]
    constructor
    · intro hq
      induction q using Sym2.ind with
      | _ f₁ f₂ =>
        by_cases h1 : w ∈ f₁ <;> by_cases h2 : w ∈ f₂
        · exact Or.inl (Or.inr ⟨hq, fun f hf ↦ by
            simp only [Sym2.mem_iff] at hf; rcases hf with rfl | rfl <;> assumption⟩)
        · exact Or.inr ⟨hq, ⟨f₁, by simp, h1⟩, ⟨f₂, by simp, h2⟩⟩
        · exact Or.inr ⟨hq, ⟨f₂, by simp, h2⟩, ⟨f₁, by simp, h1⟩⟩
        · exact Or.inl (Or.inl ⟨hq, fun f hf ↦ by
            simp only [Sym2.mem_iff] at hf; rcases hf with rfl | rfl <;> assumption⟩)
    · rintro ((h | h) | h) <;> exact h.1
  have hcard_old : OldOld.ncard = capGraph G' T' hT' := by
    let F : Sym2 (Sym2 U) → Sym2 (Sym2 V) := Sym2.map embSym
    have hFinj : Function.Injective F := Sym2.map.injective embSym.injective
    have himg : F '' intersectingCyclePairs G' T' hT' = OldOld := by
      ext q
      constructor
      · rintro ⟨q', hq', rfl⟩
        rcases (mem_intersectingCyclePairs hT').mp hq' with ⟨f₁', hf1, f₂', hf2, hne, hint, rfl⟩
        refine ⟨(mem_intersectingCyclePairs_mk hT).mpr
          ⟨(hedge_old f₁').mp hf1, (hedge_old f₂').mp hf2,
            fun h ↦ hne (embSym.injective h), (hinter_old f₁' f₂').mp hint⟩, ?_⟩
        intro f hf
        change f ∈ s(embSym f₁', embSym f₂') at hf
        simp only [Sym2.mem_iff] at hf
        rcases hf with rfl | rfl
        · exact hemb_not_w f₁'
        · exact hemb_not_w f₂'
      · rintro ⟨hq, hnotw⟩
        rcases (mem_intersectingCyclePairs hT).mp hq with ⟨f₁, hf1, f₂, hf2, hne, hint, rfl⟩
        have hw1 : w ∉ f₁ := hnotw f₁ (by simp)
        have hw2 : w ∉ f₂ := hnotw f₂ (by simp)
        induction f₁ using Sym2.ind with
        | _ a₁ b₁ =>
          induction f₂ using Sym2.ind with
          | _ a₂ b₂ =>
            simp only [Sym2.mem_iff, not_or] at hw1 hw2
            let f₁' : Sym2 U := s(⟨a₁, Ne.symm hw1.1⟩, ⟨b₁, Ne.symm hw1.2⟩)
            let f₂' : Sym2 U := s(⟨a₂, Ne.symm hw2.1⟩, ⟨b₂, Ne.symm hw2.2⟩)
            refine ⟨s(f₁', f₂'), (mem_intersectingCyclePairs_mk hT').mpr
              ⟨(hedge_old f₁').mpr hf1, (hedge_old f₂').mpr hf2,
                fun h ↦ hne (congrArg embSym h), (hinter_old f₁' f₂').mpr hint⟩, rfl⟩
    rw [capGraph_eq_ncard, ← himg, Set.ncard_image_of_injective _ hFinj]
  have hcard_new : NewNew.ncard = ((G.neighborSet w).ncard - 1).choose 2 := by
    let Fnew : Set (Sym2 V) := {f ∈ G.edgeSet \ T.edgeSet | w ∈ f}
    have hFnew_eq : NewNew = {q : Sym2 (Sym2 V) |
        ∃ f₁ ∈ Fnew, ∃ f₂ ∈ Fnew, f₁ ≠ f₂ ∧ q = s(f₁, f₂)} := by
      ext q
      constructor
      · rintro ⟨hq, hw⟩
        rcases (mem_intersectingCyclePairs hT).mp hq with ⟨f₁, hf1, f₂, hf2, hne, _, rfl⟩
        exact ⟨f₁, ⟨hf1, hw f₁ (by simp)⟩, f₂, ⟨hf2, hw f₂ (by simp)⟩, hne, rfl⟩
      · rintro ⟨f₁, hf1, f₂, hf2, hne, rfl⟩
        have hwp_in : ∀ f ∈ Fnew, s(w, p) ∈ treeCycleEdges hT f := by
          intro f hf
          induction f using Sym2.ind with
          | _ a b =>
            have hwf := hf.2
            simp only [Sym2.mem_iff] at hwf
            rcases hwf with rfl | rfl
            · have hb : b ≠ w := (G.ne_of_adj hf.1.1).symm
              rw [treeCycleEdges_mk]
              refine Set.mem_insert_of_mem _ ?_
              rw [treePath_from_leaf_edges hT hwp hT' ⟨b, hb⟩]
              exact List.mem_cons_self ..
            · have ha : a ≠ w := G.ne_of_adj hf.1.1
              rw [Sym2.eq_swap, treeCycleEdges_mk]
              refine Set.mem_insert_of_mem _ ?_
              rw [treePath_from_leaf_edges hT hwp hT' ⟨a, ha⟩]
              exact List.mem_cons_self ..
        refine ⟨(mem_intersectingCyclePairs_mk hT).mpr
          ⟨hf1.1, hf2.1, hne, (treeCyclesIntersect_iff hT f₁ f₂).mpr
            ⟨s(w, p), hwp_in f₁ hf1, hwp_in f₂ hf2⟩⟩, ?_⟩
        intro f hf
        simp only [Sym2.mem_iff] at hf
        rcases hf with rfl | rfl <;> [exact hf1.2; exact hf2.2]
    have hFnew_card : Fnew.ncard = (G.neighborSet w).ncard - 1 := by
      have himg : (fun z ↦ s(w, z)) '' (G.neighborSet w \ {p}) = Fnew := by
        ext f
        constructor
        · rintro ⟨z, ⟨hwz, hzp⟩, rfl⟩
          refine ⟨⟨hwz, fun hT_adj ↦ hzp (hleaf z hT_adj)⟩, by simp⟩
        · rintro ⟨⟨hfG, hfT⟩, hwf⟩
          induction f using Sym2.ind with
          | _ a b =>
            simp only [Sym2.mem_iff] at hwf
            rcases hwf with rfl | rfl
            · exact ⟨b, ⟨hfG, fun h ↦ hfT (h ▸ hwp)⟩, rfl⟩
            · exact ⟨a, ⟨hfG.symm, fun h ↦ hfT (h ▸ hwp.symm)⟩, Sym2.eq_swap⟩
      have hinj : Function.Injective (fun z : V ↦ s(w, z)) := by
        intro z₁ z₂ h
        rw [Sym2.eq_iff] at h
        rcases h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
      rw [← himg, Set.ncard_image_of_injective _ hinj,
        Set.ncard_sdiff_singleton_of_mem (hTG hwp)]
    rw [hFnew_eq, ncard_unorderedPairs_eq_choose_two (Set.toFinite _), hFnew_card]
  have hcard_mixed : NewOld.ncard =
      ∑ z ∈ B,
        {f' ∈ G'.edgeSet \ T'.edgeSet |
          ∃ e' ∈ (treePath hT' p' z).edges, f' ∈ bond G' T' e' \ {e'}}.ncard := by
    let S : U → Set (Sym2 U) := fun z ↦
      {f' ∈ G'.edgeSet \ T'.edgeSet |
        ∃ e' ∈ (treePath hT' p' z).edges, f' ∈ bond G' T' e' \ {e'}}
    let M : U → Set (Sym2 (Sym2 V)) := fun z ↦ (fun f' ↦ s(s(w, z.1), embSym f')) '' S z
    let MFin : U → Finset (Sym2 (Sym2 V)) := fun z ↦ (Set.toFinite (M z)).toFinset
    have hM_card : ∀ z : U, (MFin z).card = (S z).ncard := by
      intro z
      rw [← Set.ncard_eq_toFinset_card (M z) (Set.toFinite _)]
      apply Set.ncard_image_of_injective
      intro f₁ f₂ heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, h⟩ | ⟨h, _⟩
      · exact embSym.injective h
      · exact (hemb_not_w f₂ (h ▸ Sym2.mem_mk_left w z.1)).elim
    have hM_disj : Set.PairwiseDisjoint (B : Set U) MFin := by
      intro z₁ _ z₂ _ hne
      change Disjoint (MFin z₁) (MFin z₂)
      rw [Finset.disjoint_left]
      intro q h1 h2
      rcases (Set.Finite.mem_toFinset _).mp h1 with ⟨f₁', _, rfl⟩
      rcases (Set.Finite.mem_toFinset _).mp h2 with ⟨f₂', _, heq⟩
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨hz, _⟩ | ⟨h, _⟩
      · rw [Sym2.eq_iff] at hz
        rcases hz with ⟨_, h⟩ | ⟨h1, _⟩
        · exact hne (Subtype.ext h.symm)
        · exact z₁.2 h1.symm
      · exact hemb_not_w f₁' (h ▸ Sym2.mem_mk_left w z₂.1)
    have hM_union : B.biUnion MFin = (Set.toFinite NewOld).toFinset := by
      ext q
      simp only [Finset.mem_biUnion, MFin, Set.Finite.mem_toFinset, B, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨z, ⟨hwz, hzp⟩, f', ⟨hf', e', he'_path, hf'_bond⟩, rfl⟩
        have hwz_edge : s(w, z.1) ∈ G.edgeSet \ T.edgeSet :=
          ⟨hwz, fun hT_adj ↦ hzp (hleaf z.1 hT_adj)⟩
        have hf'_edge : embSym f' ∈ G.edgeSet \ T.edgeSet := (hedge_old f').mp hf'
        have hne_edges : s(w, z.1) ≠ embSym f' := fun h ↦
          hemb_not_w f' (h ▸ Sym2.mem_mk_left w z.1)
        have hint : treeCyclesIntersect hT s(w, z.1) (embSym f') := by
          rw [treeCyclesIntersect_iff]
          refine ⟨embSym e', ?_, ?_⟩
          · rw [treeCycleEdges_mk]
            refine Set.mem_insert_of_mem _ ?_
            rw [treePath_from_leaf_edges hT hwp hT' z]
            exact List.mem_cons_of_mem _ (List.mem_map_of_mem he'_path)
          · have he'T : e' ∈ T'.edgeSet := mem_edgeSet_of_mem_treePath_edges hT' he'_path
            have hmem' : e' ∈ treeCycleEdges hT' f' :=
              (mem_bond_iff_mem_treeCycleEdges hT' he'T hf'.1).mp hf'_bond.1
            exact (hcyc_old f' e').mp hmem'
        exact ⟨(mem_intersectingCyclePairs_mk hT).mpr ⟨hwz_edge, hf'_edge, hne_edges, hint⟩,
          ⟨s(w, z.1), by simp, by simp⟩, ⟨embSym f', by simp, hemb_not_w f'⟩⟩
      · rintro ⟨hq, ⟨f₁, hf1q, hwf1⟩, ⟨f₂, hf2q, hwf2⟩⟩
        have hf12 : f₁ ≠ f₂ := fun h ↦ hwf2 (h ▸ hwf1)
        have hq_eq : q = s(f₁, f₂) := by
          induction q using Sym2.ind with
          | _ a b =>
            simp only [Sym2.mem_iff] at hf1q hf2q
            rcases hf1q with rfl | rfl <;> rcases hf2q with rfl | rfl
            · exact (hf12 rfl).elim
            · rfl
            · exact Sym2.eq_swap
            · exact (hf12 rfl).elim
        subst hq_eq
        rcases (mem_intersectingCyclePairs_mk hT).mp hq with ⟨hf1, hf2, hne, hint⟩
        induction f₁ using Sym2.ind with
        | _ u₁ v₁ =>
          have hz_ex : ∃ z : U, s(u₁, v₁) = s(w, z.1) := by
            simp only [Sym2.mem_iff] at hwf1
            rcases hwf1 with rfl | rfl
            · exact ⟨⟨v₁, (G.ne_of_adj hf1.1).symm⟩, rfl⟩
            · exact ⟨⟨u₁, G.ne_of_adj hf1.1⟩, Sym2.eq_swap⟩
          rcases hz_ex with ⟨z, hz_eq⟩
          rw [hz_eq] at hf1 hne hint ⊢
          induction f₂ using Sym2.ind with
          | _ u₂ v₂ =>
            simp only [Sym2.mem_iff, not_or] at hwf2
            let f' : Sym2 U := s(⟨u₂, Ne.symm hwf2.1⟩, ⟨v₂, Ne.symm hwf2.2⟩)
            have hf'_mem : f' ∈ G'.edgeSet \ T'.edgeSet := (hedge_old f').mpr hf2
            have hwz : G.Adj w z.1 := hf1.1
            have hzp : z.1 ≠ p := fun h ↦ hf1.2 (h ▸ hwp)
            rw [treeCyclesIntersect_iff_exists_treeEdge hT hne hf1.2] at hint
            rcases hint with ⟨e, heT, he1, he2⟩
            have he1_path : e ∈ (treePath hT w z.1).edges :=
              (mem_treeCycleEdges_iff_mem_treePath_edges hT heT hf1.2).mp he1
            rw [treePath_from_leaf_edges hT hwp hT' z, List.mem_cons] at he1_path
            have he_not_wp : e ≠ s(w, p) := fun h ↦
              hcyc_old_not_w f' e he2 (h ▸ Sym2.mem_mk_left w p)
            have he_map : e ∈ (treePath hT' p' z).edges.map (Sym2.map Subtype.val) :=
              he1_path.resolve_left he_not_wp
            rcases List.mem_map.mp he_map with ⟨e', he'_path, rfl⟩
            have he'T : e' ∈ T'.edgeSet := mem_edgeSet_of_mem_treePath_edges hT' he'_path
            have he'_in_f' : e' ∈ treeCycleEdges hT' f' := (hcyc_old f' e').mpr he2
            have hf'_bond : f' ∈ bond G' T' e' \ {e'} :=
              ⟨(mem_bond_iff_mem_treeCycleEdges hT' he'T hf'_mem.1).mpr he'_in_f',
                fun h ↦ hf'_mem.2 (h ▸ he'T)⟩
            exact ⟨z, ⟨hwz, hzp⟩, f', ⟨hf'_mem, e', he'_path, hf'_bond⟩, rfl⟩
    rw [Set.ncard_eq_toFinset_card NewOld (Set.toFinite _), ← hM_union,
      Finset.card_biUnion hM_disj]
    exact Finset.sum_congr rfl fun z _ ↦ hM_card z
  rw [capGraph_eq_ncard, Set.ncard_eq_toFinset_card _ (Set.toFinite _), hpart_eq,
    Finset.card_union_of_disjoint hpart_disj2, Finset.card_union_of_disjoint hpart_disj1,
    ← Set.ncard_eq_toFinset_card OldOld (Set.toFinite _),
    ← Set.ncard_eq_toFinset_card NewNew (Set.toFinite _),
    ← Set.ncard_eq_toFinset_card NewOld (Set.toFinite _),
    hcard_old, hcard_new, hcard_mixed]

/-- Leaf-deletion decomposition of `capGraph G (starGraph v)` when deleting a vertex `w ≠ v`. -/
private lemma capGraph_starGraph_leaf_decomp {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v w : V} (hv : G.IsUniversal v) (hvw : v ≠ w) :
    let U := {x : V // x ≠ w}
    let G' := G.induce {x : V | x ≠ w}
    let v' : U := ⟨v, hvw⟩
    let A : Finset U := Finset.univ.filter (fun x : U ↦ G.Adj w x.1 ∧ x.1 ≠ v)
    capGraph G (starGraph v) (isTree_starGraph v) =
      capGraph G' (starGraph v') (isTree_starGraph v') +
        ((G.neighborSet w).ncard - 1).choose 2 +
        ∑ x ∈ A, ((G'.neighborSet x).ncard - 1) := by
  intro U G' v' A
  have hv' : G'.IsUniversal v' := fun x hne ↦ hv (fun h ↦ hne (Subtype.ext h))
  rw [capGraph_starGraph_eq_sum_ncard hv, capGraph_starGraph_eq_sum_ncard hv']
  have hw_mem : w ∈ Finset.univ.erase v := Finset.mem_erase.mpr ⟨hvw.symm, Finset.mem_univ w⟩
  rw [← Finset.add_sum_erase _ _ hw_mem]
  have hbij : ∑ u ∈ (Finset.univ.erase v).erase w, ((G.neighborSet u).ncard - 1).choose 2 =
      ∑ x ∈ Finset.univ.erase v', ((G.neighborSet x.1).ncard - 1).choose 2 := by
    refine Finset.sum_bij (fun u hu ↦ ⟨u, (Finset.mem_erase.mp hu).1⟩) ?_ ?_ ?_ ?_
    · intro u hu
      exact Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
        (congrArg Subtype.val h), Finset.mem_univ _⟩
    · intro u₁ _ u₂ _ h
      exact congrArg Subtype.val h
    · intro x hx
      refine ⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_erase.mpr
        ⟨fun h ↦ (Finset.mem_erase.mp hx).1 (Subtype.ext h), Finset.mem_univ _⟩⟩, rfl⟩
    · intro _ _; rfl
  rw [hbij]
  have hdeg_rel : ∀ x : U,
      (G.neighborSet x.1).ncard =
        (G'.neighborSet x).ncard + if G.Adj w x.1 then 1 else 0 := by
    intro x
    have himg : Subtype.val '' G'.neighborSet x = G.neighborSet x.1 \ {w} := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨hz, z.2⟩
      · rintro ⟨hy, hyw⟩
        exact ⟨⟨y, hyw⟩, hy, rfl⟩
    have hcard' : (G'.neighborSet x).ncard = (G.neighborSet x.1 \ {w}).ncard := by
      rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]
    by_cases hwx : G.Adj w x.1
    · simp only [hwx, ↓reduceIte]
      rw [hcard', Set.ncard_sdiff_singleton_of_mem hwx.symm]
      have hpos : 0 < (G.neighborSet x.1).ncard :=
        (Set.ncard_pos (Set.toFinite _)).mpr ⟨w, hwx.symm⟩
      omega
    · simp only [hwx, ↓reduceIte, add_zero]
      rw [hcard', Set.sdiff_singleton_eq_self (fun (h : G.Adj x.1 w) ↦ hwx h.symm)]
  have hterm : ∀ x ∈ Finset.univ.erase v',
      ((G.neighborSet x.1).ncard - 1).choose 2 =
        ((G'.neighborSet x).ncard - 1).choose 2 +
          if x ∈ A then ((G'.neighborSet x).ncard - 1) else 0 := by
    intro x hx
    have hxv' : x.1 ≠ v := fun h ↦ (Finset.mem_erase.mp hx).1 (Subtype.ext h)
    have hpos' : 1 ≤ (G'.neighborSet x).ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨v', (hv' (Finset.mem_erase.mp hx).1.symm).symm⟩
    rw [hdeg_rel x]
    by_cases hwx : G.Adj w x.1
    · have hxA : x ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hwx, hxv'⟩
      simp only [hwx, hxA, ↓reduceIte]
      have heq : (G'.neighborSet x).ncard + 1 - 1 = ((G'.neighborSet x).ncard - 1) + 1 := by omega
      rw [heq, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    · have hxA : x ∉ A := fun h ↦ hwx (Finset.mem_filter.mp h).2.1
      simp only [hwx, hxA, ↓reduceIte, add_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  have hAsub : A ⊆ Finset.univ.erase v' := by
    intro x hx
    exact Finset.mem_erase.mpr
      ⟨fun h ↦ (Finset.mem_filter.mp hx).2.2 (congrArg Subtype.val h), Finset.mem_univ x⟩
  rw [← Finset.sum_filter]
  have hfilt : (Finset.univ.erase v').filter (fun x ↦ x ∈ A) = A := by
    ext x
    simp only [Finset.mem_filter]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hAsub h, h⟩⟩
  rw [hfilt, add_left_comm, add_assoc]
  congr 1

/-- Strong-induction worker for Theorem 5 (`teo:universal_vertex`) in a fixed universe `u`. -/
private lemma capGraph_starGraph_le_aux.{u} :
    ∀ (n : ℕ) {V : Type u} [Fintype V], Fintype.card V = n →
      ∀ {G T : SimpleGraph V} {v : V}, G.IsUniversal v → T ≤ G → ∀ (hT : T.IsTree),
        capGraph G (starGraph v) (isTree_starGraph v) ≤ capGraph G T hT := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V _ hcard G T v hv hTG hT
    classical
    by_cases hle1 : n ≤ 1
    · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (hcard.symm ▸ hle1)
      have hTeq : T = starGraph v := by
        ext a b
        have : a = b := Subsingleton.elim a b
        subst this
        simp
      subst hTeq
      exact le_refl _
    · have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨w₁, w₂, hwne, hdeg1, hdeg2⟩ := hT.exists_ne_and_degree_eq_one
      have hleaf_ex : ∃ w : V, w ≠ v ∧ T.degree w = 1 := by
        by_cases h1 : w₁ = v
        · exact ⟨w₂, h1 ▸ hwne.symm, hdeg2⟩
        · exact ⟨w₁, h1, hdeg1⟩
      rcases hleaf_ex with ⟨w, hwv, hdegw⟩
      obtain ⟨p, hwp, hleaf⟩ := (degree_eq_one_iff_existsUnique_adj (G := T) (v := w)).mp hdegw
      let U := {x : V // x ≠ w}
      let G' := G.induce {x : V | x ≠ w}
      let T' := T.induce {x : V | x ≠ w}
      let v' : U := ⟨v, hwv.symm⟩
      let p' : U := ⟨p, hwp.ne.symm⟩
      have hT' : T'.IsTree := isTree_induce_compl_leaf hT hwv.symm hleaf
      have hT'G' : T' ≤ G' := fun a b hab ↦ hTG hab
      have hv' : G'.IsUniversal v' := fun x hne ↦ hv (fun h ↦ hne (Subtype.ext h))
      have hcardU : Fintype.card U = n - 1 := by
        have h1 : Fintype.card U = Fintype.card V - 1 := by simp [U]
        omega
      have hIH : capGraph G' (starGraph v') (isTree_starGraph v') ≤ capGraph G' T' hT' :=
        ih (n - 1) (by omega) hcardU hv' hT'G' hT'
      rw [capGraph_starGraph_leaf_decomp hv hwv.symm, capGraph_leaf_decomp hTG hT hwp hleaf hT']
      let A : Finset U := Finset.univ.filter (fun x : U ↦ G.Adj w x.1 ∧ x.1 ≠ v)
      let B : Finset U := Finset.univ.filter (fun z : U ↦ G.Adj w z.1 ∧ z.1 ≠ p)
      have hvA : v' ∉ A := by simp [A, v']
      have hAB : ∀ x ∈ A, x ≠ p' → x ∈ B := by
        intro x hxA hxp
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, (Finset.mem_filter.mp hxA).2.1, ?_⟩
        intro h; exact hxp (Subtype.ext h)
      have hvB : p' ≠ v' → v' ∈ B := by
        intro hpv
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ v', (hv hwv.symm).symm, ?_⟩
        intro h; exact hpv (Subtype.ext h.symm)
      obtain ⟨σ, hσ_mem, hσ_inj, hσ_edge⟩ := exists_pathShift_inj hT' hvA hAB hvB
      have hsum_le :
          ∑ x ∈ A, ((G'.neighborSet x).ncard - 1) ≤
            ∑ z ∈ B,
              {f' ∈ G'.edgeSet \ T'.edgeSet |
                ∃ e' ∈ (treePath hT' p' z).edges, f' ∈ bond G' T' e' \ {e'}}.ncard := by
        let g : U → ℕ := fun z ↦
          {f' ∈ G'.edgeSet \ T'.edgeSet |
            ∃ e' ∈ (treePath hT' p' z).edges, f' ∈ bond G' T' e' \ {e'}}.ncard
        have hstep : ∀ x ∈ A, (G'.neighborSet x).ncard - 1 ≤ g (σ x) := by
          intro x hxA
          have hxv' : x ≠ v' := fun h ↦ hvA (h ▸ hxA)
          have hbd := degree_sub_one_le_card_bond_sdiff hT'G' hT' hv' hxv'
          have hedge_in : s(x, (treePath hT' x v').snd) ∈ (treePath hT' p' (σ x)).edges :=
            hσ_edge x hxA
          have hsub : bond G' T' s(x, (treePath hT' x v').snd) \ {s(x, (treePath hT' x v').snd)} ⊆
              {f' ∈ G'.edgeSet \ T'.edgeSet |
                ∃ e' ∈ (treePath hT' p' (σ x)).edges, f' ∈ bond G' T' e' \ {e'}} := by
            intro f' hf'
            have hcycle : f' ∈ G'.edgeSet \ T'.edgeSet :=
              (bond_pairwise_intersect hT'G' hT' hbd.1).1 hf'
            exact ⟨hcycle, s(x, (treePath hT' x v').snd), hedge_in, hf'⟩
          exact hbd.2.2.trans (Set.ncard_le_ncard hsub)
        calc
          ∑ x ∈ A, ((G'.neighborSet x).ncard - 1)
              ≤ ∑ x ∈ A, g (σ x) := Finset.sum_le_sum hstep
          _ = ∑ z ∈ A.image σ, g z := (Finset.sum_image hσ_inj).symm
          _ ≤ ∑ z ∈ B, g z := Finset.sum_le_sum_of_subset (by
                intro z hz
                rcases Finset.mem_image.mp hz with ⟨x, hxA, rfl⟩
                exact hσ_mem x hxA)
      exact Nat.add_le_add (Nat.add_le_add_right hIH _) hsum_le

/-- Theorem 5 (`teo:universal_vertex`, `main.tex:335-341`, Chen et al. 2022): if a finite graph
`G` admits a star spanning tree `starGraph v` (equivalently, `v` is a universal vertex of `G`),
then `capGraph G (starGraph v) ≤ capGraph G T` for every spanning tree `T` of `G`. -/
theorem capGraph_starGraph_le {V : Type*} [Finite V] {G T : SimpleGraph V} {v : V}
    (hv : G.IsUniversal v) (hTG : T ≤ G) (hT : T.IsTree) :
    capGraph G (starGraph v) (isTree_starGraph v) ≤ capGraph G T hT := by
  have : Fintype V := Fintype.ofFinite V
  exact capGraph_starGraph_le_aux (Fintype.card V) rfl hv hTG hT

/-- Corollary 6 (`coro:star_solves_mstci`, `main.tex:343-346`, Chen et al. 2022): if `v` is a
universal vertex of a finite graph `G`, then the star spanning tree `starGraph v` is a solution
of the MSTCI problem for `G`. -/
theorem starGraph_isMSTCISolution {V : Type*} [Finite V] {G : SimpleGraph V} {v : V}
    (hv : G.IsUniversal v) :
    IsMSTCISolution G (starGraph v) (isTree_starGraph v) :=
  ⟨starGraph_le_iff.mpr hv, fun hT hTG ↦ capGraph_starGraph_le hv hTG hT⟩

/-- Lemma 7 (`lemma:star_formula`, `main.tex:348-351`, Dubinsky et al. 2021): if `G` admits a
star spanning tree `starGraph v` centered at `v`, then
`intersectionNumber G = capGraph G (starGraph v) = ∑ u ∈ univ.erase v, choose (d(u) - 1) 2`. -/
theorem intersectionNumber_eq_star_formula {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v : V} (hv : G.IsUniversal v) :
    intersectionNumber G = capGraph G (starGraph v) (isTree_starGraph v) ∧
      capGraph G (starGraph v) (isTree_starGraph v) =
        ∑ u ∈ Finset.univ.erase v, (G.degree u - 1).choose 2 :=
  ⟨(starGraph_isMSTCISolution hv).intersectionNumber_eq,
    capGraph_starGraph_eq_sum_choose_two hv⟩

/-- `Set.ncard` variant of Lemma 7 (`lemma:star_formula`) without decidability requirements on
`G.Adj`. -/
theorem intersectionNumber_eq_star_formula_ncard {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {v : V} (hv : G.IsUniversal v) :
    intersectionNumber G =
      ∑ u ∈ Finset.univ.erase v, ((G.neighborSet u).ncard - 1).choose 2 := by
  rw [(starGraph_isMSTCISolution hv).intersectionNumber_eq, capGraph_starGraph_eq_sum_ncard hv]

/-- Dense-graph remark (`main.tex:165`): if `2 * |E(G)| > |V|^2 - 2 * |V|` (equivalently
`|E(G)| > (|V|^2 - 2 * |V|) / 2`), then `G` contains a universal vertex. -/
theorem exists_isUniversal_of_dense {V : Type*} [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] (h : Fintype.card V ^ 2 - 2 * Fintype.card V < 2 * G.edgeFinset.card) :
    ∃ v : V, G.IsUniversal v := by
  classical
  by_contra hno
  push Not at hno
  have hle : ∀ v : V, G.degree v ≤ Fintype.card V - 2 := by
    intro v
    have hlt : G.degree v < Fintype.card V - 1 := (G.degree_lt_card_sub_one v).mpr (hno v)
    omega
  have hsum : 2 * G.edgeFinset.card ≤ Fintype.card V * (Fintype.card V - 2) := by
    have hcard_eq : G.edgeFinset.card = G.edgeSet.ncard := by
      rw [← Set.ncard_coe_finset, coe_edgeFinset]
    have hhand : ∑ v : V, G.degree v = 2 * G.edgeSet.ncard := by
      rw [G.sum_degrees_eq_twice_card_edges, ← Set.ncard_coe_finset, coe_edgeFinset]
    calc
      2 * G.edgeFinset.card = 2 * G.edgeSet.ncard := by rw [hcard_eq]
      _ = ∑ v : V, G.degree v := hhand.symm
      _ ≤ ∑ _v : V, (Fintype.card V - 2) := Finset.sum_le_sum fun v _ ↦ hle v
      _ = Fintype.card V * (Fintype.card V - 2) := by simp
  have hsq : Fintype.card V * (Fintype.card V - 2) = Fintype.card V ^ 2 - 2 * Fintype.card V := by
    rw [Nat.mul_sub_left_distrib, sq, mul_comm (Fintype.card V) 2]
  omega

end UniversalOptimality

end Papers.arxiv_2404_17428

end
