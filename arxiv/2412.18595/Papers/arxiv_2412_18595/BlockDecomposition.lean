module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saman Bazargani, Therese Biedl, Prosenjit
   Bose, Anil Maheshwari, Babak Miraftab, "The basis number of 1-planar graphs",
   arXiv:2412.18595, https://arxiv.org/abs/2412.18595. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2412.18595/README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.Subdivision.Basic
public import Papers.arxiv_2412_18595.CycleBasis
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Block

import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import TauCeti.Combinatorics.Graph.Connectivity.Walk.OfSimpleGraph

/-!
# Connected-Component, Block Decomposition, and Two-Basis Permanence

This module formalizes the connected-component and block-decomposition maximum formulas for the
basis number of finite simple graphs (`Fact 1`, `ml1p.tex` L374–381) together with the
subgraph, edge-subdivision, and topological-minor permanence of `basisNumber · ≤ 2` used in
MacLane's planarity criterion (`\label{maclane}`) for `arXiv:2412.18595v1` (*The basis number of
1-planar graphs*, Sections 1–2) under standard Lean axioms:

* **Induced cycle-space extension**: `induceCycleSpaceLift` extending binary cycles of `G.induce S`
  by zero outside `S`, and `exists_isCycle_sum_of_mem_cycleSpace` decomposing cycle-space elements
  into simple-cycle indicators.
* **Component & block monotonicity**: `basisNumber_induce_connectedComponent_le` and
  `basisNumber_induce_le_of_isBlock`.
* **Exact maximum formulas (`Fact 1`)**: `basisNumber_eq_sup_connectedComponent`,
  `basisNumber_eq_sSup_isBlock`, `basisNumber_eq_sup_isBlock_finset`, and
  `basisNumber_eq_sup_filter_isBlock`.
* **Two-basis permanence**: `basisNumber_deleteEdges_singleton_le_two`,
  `basisNumber_le_two_of_le`, `basisNumber_subdivideEdge_eq`, and
  `basisNumber_le_two_of_isTopologicalMinor`.

## Source correspondence

Source file: `ml1p.tex` (`arXiv:2412.18595v1`, Sections 1–2,
Fact 1 and Lemma `\label{maclane}`).
-/

public section

open Set Function
open scoped Graph Sym2

namespace Papers.arxiv_2412_18595

section BlockAndComponentDecomposition

/-! #### 1. Induced Cycle-Space Extension and Simple-Cycle Sum Decomposition -/

private def mapInduceEdge {V : Type*} {G : SimpleGraph V} {S : Set V} [Fintype G.edgeSet]
    [Fintype (G.induce S).edgeSet] : (G.induce S).edgeFinset → G.edgeFinset
  | ⟨e, he⟩ =>
    ⟨Sym2.map Subtype.val e, G.mem_edgeFinset.mpr (by
      have heS : e ∈ (G.induce S).edgeSet := (G.induce S).mem_edgeFinset.mp he
      induction e using Sym2.ind with | _ a b => exact heS)⟩

private lemma mapInduceEdge_injective {V : Type*} {G : SimpleGraph V} {S : Set V}
    [Fintype G.edgeSet] [Fintype (G.induce S).edgeSet] :
    Injective (mapInduceEdge (G := G) (S := S)) := by
  intro e₁ e₂ h
  exact Subtype.ext (Sym2.map.injective Subtype.val_injective (congrArg Subtype.val h))

private lemma exists_mapInduceEdge_iff {V : Type*} {G : SimpleGraph V} {S : Set V}
    [Fintype G.edgeSet] [Fintype (G.induce S).edgeSet] (e : G.edgeFinset) :
    (∃ eS : (G.induce S).edgeFinset, mapInduceEdge eS = e) ↔ ∀ x ∈ e.1, x ∈ S := by
  constructor
  · rintro ⟨eS, rfl⟩ x hx
    obtain ⟨y, _, rfl⟩ := Sym2.mem_map.mp hx
    exact y.2
  · intro hS
    rcases e with ⟨e, he⟩
    have heG : e ∈ G.edgeSet := G.mem_edgeFinset.mp he
    induction e using Sym2.ind with | _ a b =>
    have ha : a ∈ S := hS a (Sym2.mem_mk_left a b)
    have hb : b ∈ S := hS b (Sym2.mem_mk_right a b)
    exact ⟨⟨s(⟨a, ha⟩, ⟨b, hb⟩), (G.induce S).mem_edgeFinset.mpr heG⟩, rfl⟩

private noncomputable def induceExtChain {V : Type*} {G : SimpleGraph V} {S : Set V}
    [Fintype G.edgeSet] [Fintype (G.induce S).edgeSet]
    (d : (G.induce S).edgeFinset → ZMod 2) (e : G.edgeFinset) : ZMod 2 := by
  classical
  exact if h : ∃ eS : (G.induce S).edgeFinset, mapInduceEdge eS = e then d h.choose else 0

private lemma induceExtChain_mapInduceEdge {V : Type*} {G : SimpleGraph V} {S : Set V}
    [Fintype G.edgeSet] [Fintype (G.induce S).edgeSet]
    (d : (G.induce S).edgeFinset → ZMod 2) (eS : (G.induce S).edgeFinset) :
    induceExtChain d (mapInduceEdge eS) = d eS := by
  classical
  dsimp [induceExtChain]
  split_ifs with hex
  · exact congrArg d (mapInduceEdge_injective hex.choose_spec)
  · exact (hex ⟨eS, rfl⟩).elim

private lemma induceExtChain_of_not_forall_mem {V : Type*} {G : SimpleGraph V} {S : Set V}
    [Fintype G.edgeSet] [Fintype (G.induce S).edgeSet]
    (d : (G.induce S).edgeFinset → ZMod 2) {e : G.edgeFinset} (hnot : ¬ ∀ x ∈ e.1, x ∈ S) :
    induceExtChain d e = 0 := by
  classical
  have hnex : ¬ ∃ eS : (G.induce S).edgeFinset, mapInduceEdge eS = e :=
    mt (exists_mapInduceEdge_iff e).mp hnot
  by_cases hex : ∃ eS : (G.induce S).edgeFinset, mapInduceEdge eS = e
  · exact (hnex hex).elim
  · simp [induceExtChain, hex]

/-- Canonical $\mathbb{F}_2$-linear extension-by-zero map from `(G.induce S).cycleSpace` into
`G.cycleSpace`. -/
noncomputable def induceCycleSpaceLift {V : Type*} [DecidableEq V] (G : SimpleGraph V) (S : Set V)
    [Fintype G.edgeSet] [Fintype (G.induce S).edgeSet] :
    (G.induce S).cycleSpace →ₗ[ZMod 2] G.cycleSpace where
  toFun d := ⟨induceExtChain d.1, by
    classical
    rw [SimpleGraph.mem_cycleSpace_iff_modTwoBoundary]
    ext v
    rw [SimpleGraph.modTwoBoundary_apply, Pi.zero_apply]
    by_cases hv : v ∈ S
    · have hsub : Finset.univ.image (mapInduceEdge (G := G) (S := S)) ⊆ Finset.univ :=
        Finset.subset_univ _
      have hzero : ∀ e ∈ (Finset.univ : Finset G.edgeFinset),
          e ∉ Finset.univ.image (mapInduceEdge (G := G) (S := S)) →
          (if v ∈ e.1 then induceExtChain d.1 e else 0) = 0 := by
        intro e _ hnot
        have hnot_all : ¬ ∀ x ∈ e.1, x ∈ S := fun hall ↦ by
          obtain ⟨eS, heq⟩ := (exists_mapInduceEdge_iff e).mpr hall
          exact hnot (Finset.mem_image.mpr ⟨eS, Finset.mem_univ _, heq⟩)
        rw [induceExtChain_of_not_forall_mem d.1 hnot_all, ite_self]
      rw [← Finset.sum_subset hsub hzero,
        Finset.sum_image (fun _ _ _ _ h ↦ mapInduceEdge_injective h)]
      have hsum : (∑ eS : (G.induce S).edgeFinset,
          if v ∈ (mapInduceEdge eS).1 then induceExtChain d.1 (mapInduceEdge eS) else 0) =
          (G.induce S).modTwoBoundary d.1 ⟨v, hv⟩ := by
        rw [SimpleGraph.modTwoBoundary_apply]
        refine Finset.sum_congr rfl fun eS _ ↦ ?_
        rw [induceExtChain_mapInduceEdge]
        have hmem_iff : v ∈ (mapInduceEdge eS).1 ↔ (⟨v, hv⟩ : S) ∈ eS.1 := by
          change v ∈ Sym2.map Subtype.val eS.1 ↔ _
          induction eS.1 using Sym2.ind with | _ a b => simp [Subtype.ext_iff]
        exact if_congr hmem_iff rfl rfl
      rw [hsum, (SimpleGraph.mem_cycleSpace_iff_modTwoBoundary d.1).mp d.2, Pi.zero_apply]
    · refine Finset.sum_eq_zero fun e _ ↦ ?_
      by_cases hve : v ∈ e.1
      · have hnot_all : ¬ ∀ x ∈ e.1, x ∈ S := fun hall ↦ hv (hall v hve)
        rw [induceExtChain_of_not_forall_mem d.1 hnot_all, ite_self]
      · simp [hve]⟩
  map_add' d₁ d₂ := by
    classical
    ext e; change induceExtChain (d₁.1 + d₂.1) e = induceExtChain d₁.1 e + induceExtChain d₂.1 e
    dsimp [induceExtChain]; split_ifs <;> simp
  map_smul' r d := by
    classical
    ext e; change induceExtChain (r • d.1) e = r • induceExtChain d.1 e
    dsimp [induceExtChain]; split_ifs <;> simp

private lemma induceCycleSpaceLift_apply_mapInduceEdge {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (S : Set V) [Fintype G.edgeSet] [Fintype (G.induce S).edgeSet]
    (d : (G.induce S).cycleSpace) (eS : (G.induce S).edgeFinset) :
    (induceCycleSpaceLift G S d).1 (mapInduceEdge eS) = d.1 eS :=
  induceExtChain_mapInduceEdge d.1 eS

private lemma induceCycleSpaceLift_apply_of_not_forall_mem {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (S : Set V) [Fintype G.edgeSet] [Fintype (G.induce S).edgeSet]
    (d : (G.induce S).cycleSpace) {e : G.edgeFinset} (hnot : ¬ ∀ x ∈ e.1, x ∈ S) :
    (induceCycleSpaceLift G S d).1 e = 0 :=
  induceExtChain_of_not_forall_mem d.1 hnot

/-- **Simple-graph Veblen cycle decomposition**: every element `c` of `G.cycleSpace` is a sum of
indicator chains of simple cycles in `G`. -/
theorem exists_isCycle_sum_of_mem_cycleSpace {V : Type*} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] (c : G.cycleSpace) :
    ∃ (m : ℕ) (u : Fin m → V) (p : ∀ r, G.Walk (u r) (u r)),
      (∀ r, (p r).IsCycle) ∧
      (∀ r, (fun e : G.edgeFinset ↦ if e.1 ∈ (p r).edges then (1 : ZMod 2) else 0) ∈
        G.cycleSpace) ∧
      c.1 = ∑ r : Fin m, fun e : G.edgeFinset ↦ if e.1 ∈ (p r).edges then 1 else 0 := by
  let d := cycleSpaceOfSimpleGraphEquiv G c
  obtain ⟨m, u, p, hp, _, hd_eq⟩ :=
    (mem_multigraphCycleSpace_iff_exists_cycle_sum (Graph.ofSimpleGraph G) d.1).mp d.2
  refine ⟨m, u, fun r ↦ (p r).toSimpleGraph,
    fun r ↦ (Graph.Walk.isCycle_toSimpleGraph_iff (p r)).mpr (hp r),
    fun r ↦ ?_, ?_⟩
  · let cr := (cycleSpaceOfSimpleGraphEquiv G).symm (multigraphClosedWalkCycle (p r))
    have hcr : cr.1 = fun e : G.edgeFinset ↦
        if e.1 ∈ (p r).toSimpleGraph.edges then (1 : ZMod 2) else 0 := by
      ext e
      rw [cycleSpaceOfSimpleGraphEquiv_symm_apply]
      change multigraphWalkChain (p r) ⟨e.1, G.mem_edgeFinset.mp e.2⟩ = _
      rw [multigraphWalkChain_apply_of_isTrail (hp r).isTrail, Graph.Walk.edges_toSimpleGraph]
    exact hcr ▸ cr.2
  · ext e
    have hval : c.1 e = d.1 ⟨e.1, G.mem_edgeFinset.mp e.2⟩ := by
      rw [← cycleSpaceOfSimpleGraphEquiv_symm_apply G d e]
      simp [d]
    rw [hval, hd_eq, Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [multigraphWalkChain_apply_of_isTrail (hp r).isTrail, Graph.Walk.edges_toSimpleGraph]

/-! #### 2. General Edge-Disjoint Cycle-Covering Decomposition Theorem -/

private lemma exists_restrict_linearMap_of_cycle_cover {V ι : Type*} [Finite V] [DecidableEq V]
    [Fintype ι] {G : SimpleGraph V} [Fintype G.edgeSet] {S : ι → Set V}
    [∀ i, Fintype (G.induce (S i)).edgeSet]
    (hcov : ∀ {u : V} (p : G.Walk u u), p.IsCycle → ∃ i : ι, ∀ x ∈ p.support, x ∈ S i)
    (hdisj : ∀ ⦃i j : ι⦄ ⦃a b : V⦄, G.Adj a b → a ∈ S i → b ∈ S i → a ∈ S j → b ∈ S j → i = j) :
    ∃ res : ∀ i : ι, G.cycleSpace →ₗ[ZMod 2] (G.induce (S i)).cycleSpace,
      (∀ (i : ι) (c : G.cycleSpace) (eS : (G.induce (S i)).edgeFinset),
        (res i c).1 eS = c.1 (mapInduceEdge eS)) ∧
      (∀ (i : ι) (d : (G.induce (S i)).cycleSpace),
        res i (induceCycleSpaceLift G (S i) d) = d) ∧
      (∀ c : G.cycleSpace,
        c = ∑ i : ι, induceCycleSpaceLift G (S i) (res i c)) := by
  classical
  have hsingle_mem : ∀ {f : G.edgeFinset → ZMod 2} (_ : f ∈ G.cycleSpace) (i₀ : ι),
      (∀ e : G.edgeFinset, f e ≠ 0 → ∀ x ∈ e.1, x ∈ S i₀) →
      ∀ i : ι, (fun eS : (G.induce (S i)).edgeFinset ↦ f (mapInduceEdge eS)) ∈
        (G.induce (S i)).cycleSpace := by
    intro f hf i₀ hsupp i
    by_cases hi : i = i₀
    · subst hi
      rw [SimpleGraph.mem_cycleSpace_iff_modTwoBoundary]
      ext ⟨v, hv⟩
      rw [SimpleGraph.modTwoBoundary_apply, Pi.zero_apply]
      have h0 : G.modTwoBoundary f v = 0 :=
        congrFun ((SimpleGraph.mem_cycleSpace_iff_modTwoBoundary f).mp hf) v
      rw [SimpleGraph.modTwoBoundary_apply] at h0
      have hsub : Finset.univ.image (mapInduceEdge (G := G) (S := S i)) ⊆ Finset.univ :=
        Finset.subset_univ _
      have hzero : ∀ e ∈ (Finset.univ : Finset G.edgeFinset),
          e ∉ Finset.univ.image (mapInduceEdge (G := G) (S := S i)) →
          (if v ∈ e.1 then f e else 0) = 0 := by
        intro e _ hnot
        have hfe0 : f e = 0 := by
          by_contra hne
          obtain ⟨eS, heq⟩ := (exists_mapInduceEdge_iff e).mpr (hsupp e hne)
          exact hnot (Finset.mem_image.mpr ⟨eS, Finset.mem_univ _, heq⟩)
        simp [hfe0]
      rw [← Finset.sum_subset hsub hzero,
        Finset.sum_image (fun _ _ _ _ h ↦ mapInduceEdge_injective h)] at h0
      refine (Finset.sum_congr rfl fun eS _ ↦ ?_).trans h0
      have hiff : (⟨v, hv⟩ : S i) ∈ eS.1 ↔ v ∈ (mapInduceEdge eS).1 := by
        rcases eS with ⟨e_val, _⟩
        change _ ↔ v ∈ Sym2.map Subtype.val e_val
        induction e_val using Sym2.ind with | _ a b => simp [Subtype.ext_iff]
      exact if_congr hiff rfl rfl
    · have hzero_i : (fun eS : (G.induce (S i)).edgeFinset ↦ f (mapInduceEdge eS)) = 0 := by
        ext eS
        rw [Pi.zero_apply]
        by_contra hne
        have hall := hsupp (mapInduceEdge eS) hne
        rcases eS with ⟨e_val, he_mem⟩
        have he_adj : e_val ∈ (G.induce (S i)).edgeSet :=
          (G.induce (S i)).mem_edgeFinset.mp he_mem
        induction e_val using Sym2.ind with | _ a b =>
        have ha₀ : a.1 ∈ S i₀ := hall a.1 (by simp [mapInduceEdge])
        have hb₀ : b.1 ∈ S i₀ := hall b.1 (by simp [mapInduceEdge])
        exact hi (hdisj he_adj a.2 b.2 ha₀ hb₀)
      rw [hzero_i]
      exact Submodule.zero_mem _
  have hmem_all : ∀ (c : G.cycleSpace) (i : ι),
      (fun eS : (G.induce (S i)).edgeFinset ↦ c.1 (mapInduceEdge eS)) ∈
        (G.induce (S i)).cycleSpace := by
    intro c i
    obtain ⟨m, u, p, hp, hp_mem, hc_eq⟩ := exists_isCycle_sum_of_mem_cycleSpace c
    choose idx hidx using fun r : Fin m ↦ hcov (p r) (hp r)
    have hsum_eq : (fun eS : (G.induce (S i)).edgeFinset ↦ c.1 (mapInduceEdge eS)) =
        ∑ r : Fin m, fun eS : (G.induce (S i)).edgeFinset ↦
          if (mapInduceEdge eS).1 ∈ (p r).edges then (1 : ZMod 2) else 0 := by
      ext eS; simp [hc_eq]
    rw [hsum_eq]
    refine Submodule.sum_mem _ fun r _ ↦ hsingle_mem (hp_mem r) (idx r)
      (fun ⟨e, _⟩ hne x hxe ↦ ?_) i
    have he_p : e ∈ (p r).edges := by by_contra hnot; simp [hnot] at hne
    induction e using Sym2.ind with | _ a b =>
    rcases Sym2.mem_iff.mp hxe with rfl | rfl
    · exact hidx r x ((p r).fst_mem_support_of_mem_edges he_p)
    · exact hidx r x ((p r).snd_mem_support_of_mem_edges he_p)
  let res : ∀ i : ι, G.cycleSpace →ₗ[ZMod 2] (G.induce (S i)).cycleSpace := fun i ↦
    { toFun := fun c ↦ ⟨fun eS ↦ c.1 (mapInduceEdge eS), hmem_all c i⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine ⟨res, fun _ _ _ ↦ rfl, fun i d ↦ ?_, fun c ↦ ?_⟩
  · ext eS
    exact induceCycleSpaceLift_apply_mapInduceEdge G (S i) d eS
  · have hsingle_sum : ∀ {f : G.edgeFinset → ZMod 2} (hf : f ∈ G.cycleSpace) (i₀ : ι),
        (∀ e : G.edgeFinset, f e ≠ 0 → ∀ x ∈ e.1, x ∈ S i₀) →
        (⟨f, hf⟩ : G.cycleSpace) =
          ∑ i : ι, induceCycleSpaceLift G (S i) (res i ⟨f, hf⟩) := by
      intro f hf i₀ hsupp
      rw [Finset.sum_eq_single i₀]
      · ext e
        by_cases hall : ∀ x ∈ e.1, x ∈ S i₀
        · obtain ⟨eS, rfl⟩ := (exists_mapInduceEdge_iff e).mpr hall
          exact (induceCycleSpaceLift_apply_mapInduceEdge G (S i₀) (res i₀ ⟨f, hf⟩) eS).symm
        · rw [induceCycleSpaceLift_apply_of_not_forall_mem G (S i₀) _ hall]
          by_contra hne
          exact hall (hsupp e hne)
      · intro j _ hji
        have h0 : res j ⟨f, hf⟩ = 0 := by
          ext eS
          change f (mapInduceEdge eS) = 0
          by_contra hne
          have hall := hsupp (mapInduceEdge eS) hne
          rcases eS with ⟨e_val, he_mem⟩
          have he_adj : e_val ∈ (G.induce (S j)).edgeSet :=
            (G.induce (S j)).mem_edgeFinset.mp he_mem
          induction e_val using Sym2.ind with | _ a b =>
          have ha₀ : a.1 ∈ S i₀ := hall a.1 (by simp [mapInduceEdge])
          have hb₀ : b.1 ∈ S i₀ := hall b.1 (by simp [mapInduceEdge])
          exact hji (hdisj he_adj a.2 b.2 ha₀ hb₀)
        rw [h0, map_zero]
      · intro hnot; exact absurd (Finset.mem_univ i₀) hnot
    obtain ⟨m, u, p, hp, hp_mem, hc_eq⟩ := exists_isCycle_sum_of_mem_cycleSpace c
    choose idx hidx using fun r : Fin m ↦ hcov (p r) (hp r)
    let cr : Fin m → G.cycleSpace := fun r ↦
      ⟨fun e ↦ if e.1 ∈ (p r).edges then 1 else 0, hp_mem r⟩
    have hc_sum : c = ∑ r : Fin m, cr r := by ext e; simp [cr, hc_eq]
    let totalMap : G.cycleSpace →ₗ[ZMod 2] G.cycleSpace :=
      ∑ i : ι, (induceCycleSpaceLift G (S i)).comp (res i)
    have htot : ∀ x : G.cycleSpace,
        ∑ i : ι, induceCycleSpaceLift G (S i) (res i x) = totalMap x := fun x ↦ by
      simp [totalMap, LinearMap.sum_apply]
    rw [htot c, hc_sum, map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← htot (cr r)]
    exact hsingle_sum (hp_mem r) (idx r) fun ⟨e, _⟩ hne x hxe ↦ by
      have he_p : e ∈ (p r).edges := by by_contra hnot; simp [hnot] at hne
      induction e using Sym2.ind with | _ a b =>
      rcases Sym2.mem_iff.mp hxe with rfl | rfl
      · exact hidx r x ((p r).fst_mem_support_of_mem_edges he_p)
      · exact hidx r x ((p r).snd_mem_support_of_mem_edges he_p)

private lemma basisNumber_induce_le_and_le_of_cycle_cover {V ι : Type*} [Finite V] [Finite ι]
    {G : SimpleGraph V} {S : ι → Set V}
    (hcov : ∀ {u : V} (p : G.Walk u u), p.IsCycle → ∃ i : ι, ∀ x ∈ p.support, x ∈ S i)
    (hdisj : ∀ ⦃i j : ι⦄ ⦃a b : V⦄, G.Adj a b → a ∈ S i → b ∈ S i → a ∈ S j → b ∈ S j → i = j) :
    (∀ i : ι, basisNumber (G.induce (S i)) ≤ basisNumber G) ∧
      ∀ k : ℕ, (∀ i : ι, basisNumber (G.induce (S i)) ≤ k) → basisNumber G ≤ k := by
  classical
  cases nonempty_fintype V
  cases nonempty_fintype ι
  obtain ⟨res, hres_apply, hres_lift, hsum_id⟩ :=
    exists_restrict_linearMap_of_cycle_cover hcov hdisj
  refine ⟨fun i ↦ ?_, fun k hk ↦ ?_⟩
  · obtain ⟨B, hB⟩ := exists_isKBasis_basisNumber G
    rw [basisNumber_le_iff_exists_isKBasis]
    let Si : Finset (G.induce (S i)).cycleSpace := B.image (res i)
    have hsp : Submodule.span (ZMod 2) (Si : Set (G.induce (S i)).cycleSpace) = ⊤ := by
      rw [eq_top_iff]
      intro d _
      have hl := hB.1.2 ▸ (Submodule.mem_top : induceCycleSpaceLift G (S i) d ∈ ⊤)
      have hmap := Submodule.mem_map_of_mem (f := res i) hl
      rw [Submodule.map_span, hres_lift] at hmap
      have himg : (Si : Set _) = res i '' (B : Set G.cycleSpace) := by simp [Si]
      rwa [himg]
    have hch : ∀ eS : (G.induce (S i)).edgeFinset, edgeCharge Si eS ≤ basisNumber G := by
      intro eS
      rw [edgeCharge_def]
      have hsub : Si.filter (fun d ↦ d.1 eS ≠ 0) ⊆
          (B.filter fun c ↦ c.1 (mapInduceEdge eS) ≠ 0).image (res i) := by
        intro d hd
        obtain ⟨hdSi, hne⟩ := Finset.mem_filter.mp hd
        obtain ⟨c, hcB, rfl⟩ := Finset.mem_image.mp hdSi
        rw [hres_apply] at hne
        exact Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨hcB, hne⟩, rfl⟩
      exact ((Finset.card_le_card hsub).trans Finset.card_image_le).trans
        (hB.2 (mapInduceEdge eS))
    obtain ⟨Bi, _, hBi⟩ := exists_isKBasis_subset hsp hch
    exact ⟨Bi, hBi⟩
  · rw [basisNumber_le_iff_exists_isKBasis]
    choose Bi hBi using fun i : ι ↦ basisNumber_le_iff_exists_isKBasis.mp (hk i)
    let Sall : Finset G.cycleSpace :=
      Finset.univ.biUnion fun i : ι ↦ (Bi i).image (induceCycleSpaceLift G (S i))
    have hsp : Submodule.span (ZMod 2) (Sall : Set G.cycleSpace) = ⊤ := by
      rw [eq_top_iff]
      intro c _
      rw [hsum_id c]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      have hmem_i : res i c ∈ Submodule.span (ZMod 2) (Bi i : Set _) := by
        rw [(hBi i).1.2]; trivial
      have hmap := Submodule.mem_map_of_mem (f := induceCycleSpaceLift G (S i)) hmem_i
      rw [Submodule.map_span] at hmap
      refine Submodule.span_mono ?_ hmap
      rintro _ ⟨d, hd, rfl⟩
      exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨d, hd, rfl⟩⟩)
    have hch : ∀ e : G.edgeFinset, edgeCharge Sall e ≤ k := by
      intro e
      rw [edgeCharge_def]
      by_cases hex : ∃ i₀ : ι, ∀ x ∈ e.1, x ∈ S i₀
      · obtain ⟨i₀, hi₀⟩ := hex
        obtain ⟨e₀, he₀⟩ := (exists_mapInduceEdge_iff e).mpr hi₀
        have hsub : Sall.filter (fun c ↦ c.1 e ≠ 0) ⊆
            ((Bi i₀).filter fun d ↦ d.1 e₀ ≠ 0).image (induceCycleSpaceLift G (S i₀)) := by
          intro c hc
          obtain ⟨hcS, hne⟩ := Finset.mem_filter.mp hc
          obtain ⟨j, _, hcj⟩ := Finset.mem_biUnion.mp hcS
          obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hcj
          by_cases hj : j = i₀
          · subst hj
            rw [← he₀, induceCycleSpaceLift_apply_mapInduceEdge] at hne
            exact Finset.mem_image.mpr ⟨d, Finset.mem_filter.mpr ⟨hd, hne⟩, rfl⟩
          · exfalso
            have hnot_j : ¬ ∀ x ∈ e.1, x ∈ S j := by
              intro hall_j
              rcases e with ⟨e_val, he_mem⟩
              have he_adj : e_val ∈ G.edgeSet := G.mem_edgeFinset.mp he_mem
              induction e_val using Sym2.ind with | _ a b =>
              exact hj (hdisj he_adj
                (hall_j a (Sym2.mem_mk_left a b)) (hall_j b (Sym2.mem_mk_right a b))
                (hi₀ a (Sym2.mem_mk_left a b)) (hi₀ b (Sym2.mem_mk_right a b)))
            exact hne (induceCycleSpaceLift_apply_of_not_forall_mem G (S j) d hnot_j)
        exact ((Finset.card_le_card hsub).trans Finset.card_image_le).trans ((hBi i₀).2 e₀)
      · push Not at hex
        have hemp : Sall.filter (fun c ↦ c.1 e ≠ 0) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro c hcS hne
          obtain ⟨j, _, hcj⟩ := Finset.mem_biUnion.mp hcS
          obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hcj
          have hnot_j : ¬ ∀ x ∈ e.1, x ∈ S j := fun hall ↦ by
            obtain ⟨x, hxe, hxnot⟩ := hex j
            exact hxnot (hall x hxe)
          exact hne (induceCycleSpaceLift_apply_of_not_forall_mem G (S j) d hnot_j)
        rw [hemp, Finset.card_empty]
        exact Nat.zero_le k
    obtain ⟨B, _, hB⟩ := exists_isKBasis_subset hsp hch
    exact ⟨B, hB⟩

/-! #### 3. Connected-Component and Block Max Formulas (`Fact 1`, `ml1p.tex` L374–381) -/

/-- Every connected component `C` of a finite simple graph `G` satisfies
`basisNumber (G.induce C.supp) ≤ basisNumber G`. -/
theorem basisNumber_induce_connectedComponent_le {V : Type*} [Finite V] (G : SimpleGraph V)
    (C : G.ConnectedComponent) :
    basisNumber (G.induce C.supp) ≤ basisNumber G := by
  classical
  exact (basisNumber_induce_le_and_le_of_cycle_cover (G := G)
    (S := fun D : G.ConnectedComponent ↦ D.supp)
    (fun {u} p _ ↦ ⟨G.connectedComponentMk u, fun x hx ↦
      SimpleGraph.ConnectedComponent.sound (p.takeUntil x hx).reachable.symm⟩)
    (fun D₁ D₂ a _ _ ha₁ _ ha₂ _ ↦ by
      have h1 : G.connectedComponentMk a = D₁ := ha₁
      have h2 : G.connectedComponentMk a = D₂ := ha₂
      exact h1.symm.trans h2)).1 C

/-- **Connected-component maximum formula for the basis number**: for any finite simple graph `G`,
`basisNumber G` equals the supremum of `basisNumber (G.induce C.supp)` over connected components
`C : G.ConnectedComponent`. -/
theorem basisNumber_eq_sup_connectedComponent {V : Type*} [Finite V] (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] :
    basisNumber G =
      Finset.univ.sup (fun C : G.ConnectedComponent ↦ basisNumber (G.induce C.supp)) := by
  classical
  apply le_antisymm
  · exact (basisNumber_induce_le_and_le_of_cycle_cover (G := G)
      (S := fun D : G.ConnectedComponent ↦ D.supp)
      (fun {u} p _ ↦ ⟨G.connectedComponentMk u, fun x hx ↦
        SimpleGraph.ConnectedComponent.sound (p.takeUntil x hx).reachable.symm⟩)
      (fun D₁ D₂ a _ _ ha₁ _ ha₂ _ ↦
        (show G.connectedComponentMk a = D₁ from ha₁).symm.trans
          (show G.connectedComponentMk a = D₂ from ha₂))).2 _
      fun C ↦ Finset.le_sup (f := fun D : G.ConnectedComponent ↦ basisNumber (G.induce D.supp))
        (Finset.mem_univ C)
  · exact Finset.sup_le fun C _ ↦ basisNumber_induce_connectedComponent_le G C

private lemma exists_isBlock_of_isCycle {V : Type*} [Finite V] {G : SimpleGraph V} {u : V}
    (p : G.Walk u u) (hp : p.IsCycle) :
    ∃ B : Set V, G.IsBlock B ∧ ∀ x ∈ p.support, x ∈ B := by
  cases p with
  | nil => exact (hp.not_nil SimpleGraph.Walk.Nil.nil).elim
  | @cons _ w _ h q =>
    have hq : q.IsPath := SimpleGraph.Walk.IsPath.mk' hp.support_nodup
    have hconn_pair : (G.induce ({u, w} : Set V)).Connected := G.induce_pair_connected_of_adj h
    have hcut_pair : ∀ v, ¬ (G.induce ({u, w} : Set V)).IsCutVertex v :=
      G.not_isCutVertex_induce_pair u w
    have hconn_union : (G.induce (({u, w} : Set V) ∪ {y | y ∈ q.support})).Connected :=
      G.induce_union_connected hconn_pair.preconnected q.connected_induce_support.preconnected
        ⟨w, Or.inr rfl, q.start_mem_support⟩
    have hcut_union : ∀ v, ¬ (G.induce (({u, w} : Set V) ∪ {y | y ∈ q.support})).IsCutVertex v :=
      hq.not_isCutVertex_induce_union_support hconn_pair hcut_pair (Or.inr rfl) (Or.inl rfl)
    obtain ⟨B, hB, hsub⟩ := G.exists_isBlock_superset hconn_union hcut_union
    refine ⟨B, hB, fun x hx ↦ hsub ?_⟩
    rcases List.mem_cons.mp hx with rfl | hxq
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr hxq

/-- Every block `B` (`G.IsBlock B`) of a finite simple graph `G` satisfies
`basisNumber (G.induce B) ≤ basisNumber G`. -/
theorem basisNumber_induce_le_of_isBlock {V : Type*} [Finite V] {G : SimpleGraph V} {B : Set V}
    (hB : G.IsBlock B) :
    basisNumber (G.induce B) ≤ basisNumber G :=
  (basisNumber_induce_le_and_le_of_cycle_cover (G := G)
    (S := fun D : {C : Set V // G.IsBlock C} ↦ D.1)
    (fun p hp ↦ let ⟨C, hC, hsub⟩ := exists_isBlock_of_isCycle p hp; ⟨⟨C, hC⟩, hsub⟩)
    (fun D₁ D₂ _ _ hab ha₁ hb₁ ha₂ hb₂ ↦
      Subtype.ext (D₁.2.eq_of_adj_mem D₂.2 hab ha₁ hb₁ ha₂ hb₂))).1 ⟨B, hB⟩

/-- Block decomposition maximum formula for the basis number: for any finite simple graph `G`,
`basisNumber G` equals the supremum of `basisNumber (G.induce B)` over all blocks `B` of `G` (with
`sSup ∅ = 0` when `V` is empty). -/
theorem basisNumber_eq_sSup_isBlock {V : Type*} [Finite V] (G : SimpleGraph V) :
    basisNumber G = sSup {k : ℕ | ∃ B : Set V, G.IsBlock B ∧ k = basisNumber (G.induce B)} := by
  let K : Set ℕ := {k : ℕ | ∃ B : Set V, G.IsBlock B ∧ k = basisNumber (G.induce B)}
  have hK_fin : K.Finite := by
    have hEq : K = Set.range (fun D : {C : Set V // G.IsBlock C} ↦ basisNumber (G.induce D.1)) := by
      ext k
      exact ⟨fun ⟨B, hB, hk⟩ ↦ ⟨⟨B, hB⟩, hk.symm⟩, fun ⟨D, hk⟩ ↦ ⟨D.1, D.2, hk.symm⟩⟩
    rw [hEq]
    exact Set.finite_range _
  change basisNumber G = sSup K
  apply le_antisymm
  · refine (basisNumber_induce_le_and_le_of_cycle_cover (G := G)
      (S := fun D : {C : Set V // G.IsBlock C} ↦ D.1)
      (fun p hp ↦ let ⟨C, hC, hsub⟩ := exists_isBlock_of_isCycle p hp; ⟨⟨C, hC⟩, hsub⟩)
      (fun D₁ D₂ _ _ hab ha₁ hb₁ ha₂ hb₂ ↦
        Subtype.ext (D₁.2.eq_of_adj_mem D₂.2 hab ha₁ hb₁ ha₂ hb₂))).2 (sSup K) fun D ↦ ?_
    exact le_csSup hK_fin.bddAbove ⟨D.1, D.2, rfl⟩
  · by_cases hne : K.Nonempty
    · exact csSup_le hne fun k ⟨B, hB, hk⟩ ↦ hk ▸ basisNumber_induce_le_of_isBlock hB
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]
      exact Nat.zero_le _

/-- `Finset.sup` formulation of block decomposition over any `Finset` indexing the blocks of `G`.
-/
theorem basisNumber_eq_sup_isBlock_finset {V : Type*} [Finite V] (G : SimpleGraph V)
    (blocks : Finset (Finset V)) (hblocks : ∀ B : Finset V, B ∈ blocks ↔ G.IsBlock (B : Set V)) :
    basisNumber G = blocks.sup (fun B ↦ basisNumber (G.induce (B : Set V))) := by
  classical
  cases nonempty_fintype V
  apply le_antisymm
  · refine (basisNumber_induce_le_and_le_of_cycle_cover (G := G)
      (S := fun D : {C : Set V // G.IsBlock C} ↦ D.1)
      (fun p hp ↦ let ⟨C, hC, hsub⟩ := exists_isBlock_of_isCycle p hp; ⟨⟨C, hC⟩, hsub⟩)
      (fun D₁ D₂ _ _ hab ha₁ hb₁ ha₂ hb₂ ↦
        Subtype.ext (D₁.2.eq_of_adj_mem D₂.2 hab ha₁ hb₁ ha₂ hb₂))).2 _ fun D ↦ ?_
    let Bfin : Finset V := D.1.toFinset
    have hcoe : (Bfin : Set V) = D.1 := Set.coe_toFinset D.1
    have hmem : Bfin ∈ blocks := (hblocks Bfin).mpr (hcoe ▸ D.2)
    have hle := Finset.le_sup (f := fun B : Finset V ↦ basisNumber (G.induce (B : Set V))) hmem
    rwa [hcoe] at hle
  · exact Finset.sup_le fun B hB ↦ basisNumber_induce_le_of_isBlock ((hblocks B).mp hB)

/-- Filtered `Finset.univ` formulation of block decomposition: `basisNumber G` is the supremum of
`basisNumber (G.induce B)` over `{B : Finset V | G.IsBlock (B : Set V)}`. -/
theorem basisNumber_eq_sup_filter_isBlock {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidablePred fun B : Finset V ↦ G.IsBlock (B : Set V)] :
    basisNumber G =
      (Finset.univ.filter fun B : Finset V ↦ G.IsBlock (B : Set V)).sup
        (fun B ↦ basisNumber (G.induce (B : Set V))) :=
  basisNumber_eq_sup_isBlock_finset G _ fun B ↦ Finset.mem_filter.trans (and_iff_right
    (Finset.mem_univ B))

end BlockAndComponentDecomposition

/-! ### 3. Two-Basis Permanence Under Subgraphs, Edge Subdivisions, and Topological Minors -/

section TwoBasisPermanence

variable {V W : Type*}

private def mapLeEdge {H G : SimpleGraph V} (hle : H ≤ G) [Fintype H.edgeSet] [Fintype G.edgeSet] :
    H.edgeFinset → G.edgeFinset
  | ⟨e, he⟩ => ⟨e, G.mem_edgeFinset.mpr (SimpleGraph.edgeSet_mono hle (H.mem_edgeFinset.mp he))⟩

private lemma mapLeEdge_injective {H G : SimpleGraph V} (hle : H ≤ G) [Fintype H.edgeSet]
    [Fintype G.edgeSet] : Injective (mapLeEdge hle) := by
  intro ⟨e₁, _⟩ ⟨e₂, _⟩ h
  exact Subtype.ext (show e₁ = e₂ from congrArg Subtype.val h)

private lemma mem_cycleSpace_deleteEdges_singleton_of_zero [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {e₀ : Sym2 V} [Fintype (G.deleteEdges {e₀}).edgeSet]
    {c : G.cycleSpace} (h0 : ∀ he₀ : e₀ ∈ G.edgeFinset, c.1 ⟨e₀, he₀⟩ = 0) :
    (fun e : (G.deleteEdges {e₀}).edgeFinset ↦
      c.1 (mapLeEdge (SimpleGraph.deleteEdges_le _) e)) ∈ (G.deleteEdges {e₀}).cycleSpace := by
  classical
  let H := G.deleteEdges {e₀}
  let hle : H ≤ G := SimpleGraph.deleteEdges_le _
  rw [SimpleGraph.mem_cycleSpace_iff_modTwoBoundary]
  ext v
  rw [SimpleGraph.modTwoBoundary_apply, Pi.zero_apply]
  have hG0 : G.modTwoBoundary c.1 v = 0 :=
    congrFun ((SimpleGraph.mem_cycleSpace_iff_modTwoBoundary c.1).mp c.2) v
  rw [SimpleGraph.modTwoBoundary_apply] at hG0
  have hsub : Finset.univ.image (mapLeEdge hle) ⊆ Finset.univ := Finset.subset_univ _
  have hzero : ∀ e ∈ (Finset.univ : Finset G.edgeFinset),
      e ∉ Finset.univ.image (mapLeEdge hle) → (if v ∈ e.1 then c.1 e else 0) = 0 := by
    intro ⟨e, he⟩ _ hnot
    by_cases heq : e = e₀
    · subst heq; simp [h0 he]
    · exfalso
      have heH : e ∈ H.edgeFinset := H.mem_edgeFinset.mpr (by
        rw [SimpleGraph.edgeSet_deleteEdges]
        exact ⟨G.mem_edgeFinset.mp he, by simpa using heq⟩)
      exact hnot (Finset.mem_image.mpr ⟨⟨e, heH⟩, Finset.mem_univ _, rfl⟩)
  rw [← Finset.sum_subset hsub hzero,
    Finset.sum_image (fun _ _ _ _ h ↦ mapLeEdge_injective hle h)] at hG0
  exact hG0

private noncomputable def deleteEdgeLift [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]
    (e₀ : Sym2 V) [Fintype (G.deleteEdges {e₀}).edgeSet] :
    (G.deleteEdges {e₀}).cycleSpace →ₗ[ZMod 2] G.cycleSpace := by
  classical
  let H := G.deleteEdges {e₀}
  let hle : H ≤ G := SimpleGraph.deleteEdges_le _
  exact
    { toFun := fun d ↦ ⟨fun e ↦ if h : e.1 ∈ H.edgeFinset then d.1 ⟨e.1, h⟩ else 0, by
        rw [SimpleGraph.mem_cycleSpace_iff_modTwoBoundary]
        ext v
        rw [SimpleGraph.modTwoBoundary_apply, Pi.zero_apply]
        have hH0 : H.modTwoBoundary d.1 v = 0 :=
          congrFun ((SimpleGraph.mem_cycleSpace_iff_modTwoBoundary d.1).mp d.2) v
        rw [SimpleGraph.modTwoBoundary_apply] at hH0
        have hsub : Finset.univ.image (mapLeEdge hle) ⊆ Finset.univ := Finset.subset_univ _
        have hzero : ∀ e ∈ (Finset.univ : Finset G.edgeFinset),
            e ∉ Finset.univ.image (mapLeEdge hle) →
            (if v ∈ e.1 then (if h : e.1 ∈ H.edgeFinset then d.1 ⟨e.1, h⟩ else 0) else 0) = 0 := by
          intro ⟨e, he⟩ _ hnot
          by_cases heH : e ∈ H.edgeFinset
          · exact (hnot (Finset.mem_image.mpr ⟨⟨e, heH⟩, Finset.mem_univ _, rfl⟩)).elim
          · simp [heH]
        rw [← Finset.sum_subset hsub hzero,
          Finset.sum_image (fun _ _ _ _ h ↦ mapLeEdge_injective hle h)]
        refine (Finset.sum_congr rfl fun eH _ ↦ ?_).trans hH0
        simp [mapLeEdge]⟩
      map_add' := fun d₁ d₂ ↦ by
        ext e
        change (if h : e.1 ∈ H.edgeFinset then (d₁.1 + d₂.1) ⟨e.1, h⟩ else 0) =
          (if h : e.1 ∈ H.edgeFinset then d₁.1 ⟨e.1, h⟩ else 0) +
            (if h : e.1 ∈ H.edgeFinset then d₂.1 ⟨e.1, h⟩ else 0)
        split_ifs <;> simp
      map_smul' := fun r d ↦ by
        ext e
        change (if h : e.1 ∈ H.edgeFinset then (r • d.1) ⟨e.1, h⟩ else 0) =
          r • (if h : e.1 ∈ H.edgeFinset then d.1 ⟨e.1, h⟩ else 0)
        split_ifs <;> simp }

private lemma deleteEdgeLift_apply_mapLeEdge [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] (e₀ : Sym2 V) [Fintype (G.deleteEdges {e₀}).edgeSet]
    (d : (G.deleteEdges {e₀}).cycleSpace) (eH : (G.deleteEdges {e₀}).edgeFinset) :
    (deleteEdgeLift e₀ d).1 (mapLeEdge (SimpleGraph.deleteEdges_le _) eH) = d.1 eH := by
  classical
  change (if h : eH.1 ∈ (G.deleteEdges {e₀}).edgeFinset then d.1 ⟨eH.1, h⟩ else 0) = d.1 eH
  exact dite_eq_left eH.2

private lemma deleteEdgeLift_apply_deleted [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {e₀ : Sym2 V} (he₀G : e₀ ∈ G.edgeFinset)
    [Fintype (G.deleteEdges {e₀}).edgeSet] (d : (G.deleteEdges {e₀}).cycleSpace) :
    (deleteEdgeLift e₀ d).1 ⟨e₀, he₀G⟩ = 0 := by
  classical
  have hnotH : e₀ ∉ (G.deleteEdges {e₀}).edgeFinset := by
    rw [(G.deleteEdges {e₀}).mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges]; simp
  change (if h : e₀ ∈ (G.deleteEdges {e₀}).edgeFinset then d.1 ⟨e₀, h⟩ else 0) = 0
  exact dite_eq_right hnotH

private lemma exists_isKBasis_two_deleteEdge_of_span [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {e₀ : Sym2 V} (he₀G : e₀ ∈ G.edgeFinset)
    [Fintype (G.deleteEdges {e₀}).edgeSet] (T : Finset G.cycleSpace)
    (hT0 : ∀ c ∈ T, c.1 ⟨e₀, he₀G⟩ = 0)
    (hTspan : ∀ d : (G.deleteEdges {e₀}).cycleSpace,
      deleteEdgeLift e₀ d ∈ Submodule.span (ZMod 2) (T : Set G.cycleSpace))
    (hTch : ∀ e : (G.deleteEdges {e₀}).edgeFinset,
      edgeCharge T (mapLeEdge (SimpleGraph.deleteEdges_le _) e) ≤ 2) :
    ∃ B' : Finset (G.deleteEdges {e₀}).cycleSpace, IsKBasis (G.deleteEdges {e₀}) 2 B' := by
  classical
  let H := G.deleteEdges {e₀}
  let hle : H ≤ G := SimpleGraph.deleteEdges_le _
  have hres_mem : ∀ c : G.cycleSpace, c.1 ⟨e₀, he₀G⟩ = 0 →
      (fun e : H.edgeFinset ↦ c.1 (mapLeEdge hle e)) ∈ H.cycleSpace :=
    fun c hc0 ↦ mem_cycleSpace_deleteEdges_singleton_of_zero fun _ ↦ hc0
  let restrict : G.cycleSpace →ₗ[ZMod 2] (H.edgeFinset → ZMod 2) :=
    { toFun := fun c e ↦ c.1 (mapLeEdge hle e)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let T_H : Finset H.cycleSpace :=
    T.attach.image fun c ↦ ⟨fun e ↦ c.1.1 (mapLeEdge hle e), hres_mem c.1 (hT0 c.1 c.2)⟩
  have hspan_H : Submodule.span (ZMod 2) (T_H : Set H.cycleSpace) = ⊤ := by
    rw [eq_top_iff]
    intro d _
    have hmem := hTspan d
    rw [Finsupp.mem_span_iff_linearCombination] at hmem
    obtain ⟨l, hl⟩ := hmem
    have hEq : d = ∑ c ∈ T.attach,
        l c • (⟨fun e ↦ c.1.1 (mapLeEdge hle e), hres_mem c.1 (hT0 c.1 c.2)⟩ : H.cycleSpace) := by
      have hres_l : restrict (deleteEdgeLift e₀ d) =
          ∑ c ∈ T.attach, l c • restrict c.1 := by
        rw [← hl, Finsupp.linearCombination_apply,
          Finsupp.sum_fintype _ _ (fun _ ↦ by simp), map_sum]
        change ∑ c : T, restrict (l c • c.1) = ∑ c ∈ T.attach, l c • restrict c.1
        rw [← Finset.sum_coe_sort_eq_attach T (fun c ↦ l c • restrict c.1)]
        refine Finset.sum_congr rfl fun c _ ↦ map_smul restrict (l c) c.1
      ext eH
      have h1 : d.1 eH = restrict (deleteEdgeLift e₀ d) eH :=
        (deleteEdgeLift_apply_mapLeEdge e₀ d eH).symm
      rw [h1, hres_l]
      have h2 : (∑ c ∈ T.attach,
          l c • (⟨fun e ↦ c.1.1 (mapLeEdge hle e), hres_mem c.1 (hT0 c.1 c.2)⟩ :
            H.cycleSpace)).1 =
          ∑ c ∈ T.attach, l c • restrict c.1 := by
        rw [show (∑ c ∈ T.attach,
            l c • (⟨fun e ↦ c.1.1 (mapLeEdge hle e), hres_mem c.1 (hT0 c.1 c.2)⟩ :
              H.cycleSpace)).1 =
          H.cycleSpace.subtype (∑ c ∈ T.attach,
            l c • (⟨fun e ↦ c.1.1 (mapLeEdge hle e), hres_mem c.1 (hT0 c.1 c.2)⟩ :
              H.cycleSpace)) from rfl, map_sum]
        refine Finset.sum_congr rfl fun c _ ↦ rfl
      rw [h2]
    rw [hEq]
    refine Submodule.sum_mem _ fun c _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨c, Finset.mem_attach _ _, rfl⟩)
  have hch_H : ∀ e : H.edgeFinset, edgeCharge T_H e ≤ 2 := by
    intro e
    refine le_trans ?_ (hTch e)
    rw [edgeCharge_def, edgeCharge_def]
    have hinj : ∀ a ∈ T_H.filter (fun c ↦ c.1 e ≠ 0),
        ∀ b ∈ T_H.filter (fun c ↦ c.1 e ≠ 0),
          deleteEdgeLift e₀ a = deleteEdgeLift e₀ b → a = b := by
      intro a _ b _ hab
      ext eH
      rw [← deleteEdgeLift_apply_mapLeEdge e₀ a eH, ← deleteEdgeLift_apply_mapLeEdge e₀ b eH, hab]
    refine Finset.card_le_card_of_injOn (deleteEdgeLift e₀) (fun c hc ↦ ?_) hinj
    obtain ⟨hcT, hne⟩ := Finset.mem_filter.mp hc
    obtain ⟨⟨x, hxT⟩, -, rfl⟩ := Finset.mem_image.mp hcT
    have hfx : deleteEdgeLift e₀
        ⟨fun e' ↦ x.1 (mapLeEdge hle e'), hres_mem x (hT0 x hxT)⟩ = x := by
      ext ⟨e', he'⟩
      by_cases he'H : e' ∈ H.edgeFinset
      · exact deleteEdgeLift_apply_mapLeEdge e₀ _ ⟨e', he'H⟩
      · have heq : e' = e₀ := by
          by_contra hne'
          exact he'H (H.mem_edgeFinset.mpr (by
            rw [SimpleGraph.edgeSet_deleteEdges]
            exact ⟨G.mem_edgeFinset.mp he', by simpa using hne'⟩))
        subst heq
        exact (deleteEdgeLift_apply_deleted he' _).trans (hT0 x hxT).symm
    rw [hfx]
    exact Finset.mem_filter.mpr ⟨hxT, hne⟩
  obtain ⟨B', -, hB'⟩ := exists_isKBasis_subset hspan_H hch_H
  exact ⟨B', hB'⟩

/-- Deleting a single edge preserves `basisNumber · ≤ 2`. -/
theorem basisNumber_deleteEdges_singleton_le_two [Finite V] {G : SimpleGraph V}
    (hb : basisNumber G ≤ 2) (e₀ : Sym2 V) :
    basisNumber (G.deleteEdges {e₀}) ≤ 2 := by
  classical
  cases nonempty_fintype V
  let H := G.deleteEdges {e₀}
  let hle : H ≤ G := SimpleGraph.deleteEdges_le _
  obtain ⟨B, hB⟩ := basisNumber_le_iff_exists_isKBasis.mp hb
  rw [basisNumber_le_iff_exists_isKBasis]
  by_cases he₀G : e₀ ∈ G.edgeFinset
  · let e₀F : G.edgeFinset := ⟨e₀, he₀G⟩
    let S : Finset G.cycleSpace := B.filter fun c ↦ c.1 e₀F ≠ 0
    have hScard : S.card ≤ 2 := hB.2 e₀F
    have hcoeff_sum : ∀ d : H.cycleSpace,
        ∃ l : B → ZMod 2, deleteEdgeLift e₀ d = ∑ x : B, l x • x.1 := by
      intro d
      have hmem : deleteEdgeLift e₀ d ∈ Submodule.span (ZMod 2) (B : Set G.cycleSpace) :=
        hB.1.2 ▸ trivial
      rw [Finsupp.mem_span_iff_linearCombination] at hmem
      obtain ⟨l, hl⟩ := hmem
      refine ⟨l, ?_⟩
      rw [← hl, Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      rfl
    have heval_sum : ∀ (l : B → ZMod 2) (e : G.edgeFinset),
        (∑ x : B, l x • x.1).1 e = ∑ x : B, l x * x.1.1 e := fun l e ↦ by
      rw [show (∑ x : B, l x • x.1).1 = G.cycleSpace.subtype (∑ x : B, l x • x.1) from rfl,
        map_sum, Finset.sum_apply]
      rfl
    rcases (show S.card = 0 ∨ S.card = 1 ∨ S.card = 2 by omega) with hS0 | hS1 | hS2
    · have hB0 : ∀ c ∈ B, c.1 e₀F = 0 := fun c hcB ↦ by
        by_contra hne
        have : c ∈ S := Finset.mem_filter.mpr ⟨hcB, hne⟩
        rw [Finset.card_eq_zero.mp hS0] at this; exact Finset.notMem_empty _ this
      exact exists_isKBasis_two_deleteEdge_of_span he₀G B hB0
        (fun _ ↦ hB.1.2 ▸ trivial) (fun e ↦ hB.2 (mapLeEdge hle e))
    · obtain ⟨b₁, hS_eq⟩ := Finset.card_eq_one.mp hS1
      have hb₁_mem : b₁ ∈ S := hS_eq.symm ▸ Finset.mem_singleton_self b₁
      have hb₁_B : b₁ ∈ B := (Finset.mem_filter.mp hb₁_mem).1
      have hb₁_ne : b₁.1 e₀F ≠ 0 := (Finset.mem_filter.mp hb₁_mem).2
      have hB0 : ∀ c ∈ B.erase b₁, c.1 e₀F = 0 := fun c hc ↦ by
        obtain ⟨hne, hcB⟩ := Finset.mem_erase.mp hc
        by_contra hc0
        have : c ∈ S := Finset.mem_filter.mpr ⟨hcB, hc0⟩
        rw [hS_eq, Finset.mem_singleton] at this
        exact hne this
      refine exists_isKBasis_two_deleteEdge_of_span he₀G (B.erase b₁) hB0 (fun d ↦ ?_)
        (fun e ↦ (edgeCharge_mono (Finset.erase_subset _ _) _).trans (hB.2 (mapLeEdge hle e)))
      obtain ⟨l, hl⟩ := hcoeff_sum d
      have hl_b₁ : l ⟨b₁, hb₁_B⟩ = 0 := by
        have hev := congrArg (fun x : G.cycleSpace ↦ x.1 e₀F) hl
        rw [deleteEdgeLift_apply_deleted he₀G d, heval_sum] at hev
        rw [Finset.sum_eq_single ⟨b₁, hb₁_B⟩ (fun x _ hx ↦ by
          have hx0 : x.1.1 e₀F = 0 :=
            hB0 x.1 (Finset.mem_erase.mpr ⟨fun h ↦ hx (Subtype.ext h), x.2⟩)
          rw [hx0, mul_zero]) (fun h ↦ (h (Finset.mem_univ _)).elim)] at hev
        exact (mul_eq_zero.mp hev.symm).resolve_right hb₁_ne
      rw [hl]
      refine Submodule.sum_mem _ fun x _ ↦ ?_
      by_cases hx : x = ⟨b₁, hb₁_B⟩
      · subst hx; simp [hl_b₁]
      · exact Submodule.smul_mem _ _ (Submodule.subset_span
          (Finset.mem_erase.mpr ⟨fun h ↦ hx (Subtype.ext h), x.2⟩))
    · obtain ⟨b₁, b₂, hb₁₂, hS_eq⟩ := Finset.card_eq_two.mp hS2
      have hb₁_S : b₁ ∈ S := hS_eq.symm ▸ by simp
      have hb₂_S : b₂ ∈ S := hS_eq.symm ▸ by simp
      have hb₁_B : b₁ ∈ B := (Finset.mem_filter.mp hb₁_S).1
      have hb₂_B : b₂ ∈ B := (Finset.mem_filter.mp hb₂_S).1
      have hz2 : ∀ x : ZMod 2, x ≠ 0 → x = 1 := fun x hx ↦ by
        fin_cases x <;> first | rfl | contradiction
      have hb₁_one : b₁.1 e₀F = 1 := hz2 _ (Finset.mem_filter.mp hb₁_S).2
      have hb₂_one : b₂.1 e₀F = 1 := hz2 _ (Finset.mem_filter.mp hb₂_S).2
      let B₀ : Finset G.cycleSpace := (B.erase b₁).erase b₂
      let T : Finset G.cycleSpace := insert (b₁ + b₂) B₀
      have hB₀0 : ∀ c ∈ B₀, c.1 e₀F = 0 := fun c hc ↦ by
        obtain ⟨h2, hc'⟩ := Finset.mem_erase.mp hc
        obtain ⟨h1, hcB⟩ := Finset.mem_erase.mp hc'
        by_contra hc0
        have : c ∈ S := Finset.mem_filter.mpr ⟨hcB, hc0⟩
        rw [hS_eq] at this
        rcases Finset.mem_insert.mp this with rfl | hmem
        · exact h1 rfl
        · exact h2 (Finset.mem_singleton.mp hmem)
      have hT0 : ∀ c ∈ T, c.1 e₀F = 0 := fun c hc ↦ by
        rcases Finset.mem_insert.mp hc with rfl | hc₀
        · change b₁.1 e₀F + b₂.1 e₀F = 0; rw [hb₁_one, hb₂_one]; decide
        · exact hB₀0 c hc₀
      refine exists_isKBasis_two_deleteEdge_of_span he₀G T hT0 (fun d ↦ ?_) (fun e ↦ ?_)
      · obtain ⟨l, hl⟩ := hcoeff_sum d
        have hne_sub : (⟨b₁, hb₁_B⟩ : B) ≠ ⟨b₂, hb₂_B⟩ := fun h ↦ hb₁₂ (congrArg Subtype.val h)
        have hl_eq : l ⟨b₁, hb₁_B⟩ = l ⟨b₂, hb₂_B⟩ := by
          have hev := congrArg (fun x : G.cycleSpace ↦ x.1 e₀F) hl
          rw [deleteEdgeLift_apply_deleted he₀G d, heval_sum] at hev
          have hpair_sub : ({⟨b₁, hb₁_B⟩, ⟨b₂, hb₂_B⟩} : Finset B) ⊆ Finset.univ :=
            Finset.subset_univ _
          have hzero_other : ∀ x ∈ (Finset.univ : Finset B),
              x ∉ ({⟨b₁, hb₁_B⟩, ⟨b₂, hb₂_B⟩} : Finset B) → l x * x.1.1 e₀F = 0 := by
            intro x _ hnot
            have hx1 : x.1 ≠ b₁ := fun h ↦ hnot (Finset.mem_insert.mpr (Or.inl (Subtype.ext h)))
            have hx2 : x.1 ≠ b₂ := fun h ↦ hnot (Finset.mem_insert.mpr
              (Or.inr (Finset.mem_singleton.mpr (Subtype.ext h))))
            rw [hB₀0 x.1 (Finset.mem_erase.mpr ⟨hx2, Finset.mem_erase.mpr ⟨hx1, x.2⟩⟩), mul_zero]
          rw [← Finset.sum_subset hpair_sub hzero_other, Finset.sum_pair hne_sub,
            hb₁_one, hb₂_one, mul_one, mul_one] at hev
          exact CharTwo.add_eq_zero.mp hev.symm
        have hsplit : ∑ x : B, l x • x.1 =
            (l ⟨b₁, hb₁_B⟩ • (b₁ + b₂)) +
              ∑ x ∈ (Finset.univ.erase ⟨b₁, hb₁_B⟩).erase ⟨b₂, hb₂_B⟩, l x • x.1 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨b₁, hb₁_B⟩ : B)),
            ← Finset.add_sum_erase _ _
              (Finset.mem_erase.mpr ⟨hne_sub.symm, Finset.mem_univ _⟩),
            ← add_assoc, ← hl_eq, ← smul_add]
        rw [hl, hsplit]
        refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span
            (Finset.mem_insert_self _ _))) (Submodule.sum_mem _ fun x hx ↦ ?_)
        obtain ⟨hx2, hx'⟩ := Finset.mem_erase.mp hx
        obtain ⟨hx1, _⟩ := Finset.mem_erase.mp hx'
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_insert_of_mem
          (Finset.mem_erase.mpr ⟨fun h ↦ hx2 (Subtype.ext h),
            Finset.mem_erase.mpr ⟨fun h ↦ hx1 (Subtype.ext h), x.2⟩⟩)))
      · let f := mapLeEdge hle e
        rw [edgeCharge_def]
        have hB₀_sub : B₀.filter (fun c ↦ c.1 f ≠ 0) ⊆ B.filter (fun c ↦ c.1 f ≠ 0) :=
          Finset.filter_subset_filter _ ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
        by_cases hsum_ne : (b₁ + b₂).1 f ≠ 0
        · have hor : b₁.1 f ≠ 0 ∨ b₂.1 f ≠ 0 := by
            by_contra hall; push Not at hall
            exact hsum_ne (by change b₁.1 f + b₂.1 f = 0; simp [hall.1, hall.2])
          have hcard_ins : (T.filter fun c ↦ c.1 f ≠ 0).card ≤
              (B₀.filter fun c ↦ c.1 f ≠ 0).card + 1 := by
            have hsub : T.filter (fun c ↦ c.1 f ≠ 0) ⊆
                insert (b₁ + b₂) (B₀.filter fun c ↦ c.1 f ≠ 0) := by
              intro c hc
              obtain ⟨hcT, hcf⟩ := Finset.mem_filter.mp hc
              rcases Finset.mem_insert.mp hcT with rfl | hc0
              · exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hc0, hcf⟩)
            exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
          rcases hor with h1 | h2
          · have hsub1 : insert b₁ (B₀.filter fun c ↦ c.1 f ≠ 0) ⊆
                B.filter fun c ↦ c.1 f ≠ 0 :=
              Finset.insert_subset (Finset.mem_filter.mpr ⟨hb₁_B, h1⟩) hB₀_sub
            have hnot1 : b₁ ∉ B₀.filter fun c ↦ c.1 f ≠ 0 := fun hm ↦
              (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hm).1).2).1 rfl
            have hleB : (B₀.filter fun c ↦ c.1 f ≠ 0).card + 1 ≤ edgeCharge B f := by
              rw [edgeCharge_def, ← Finset.card_insert_of_notMem hnot1]
              exact Finset.card_le_card hsub1
            exact hcard_ins.trans (hleB.trans (hB.2 f))
          · have hsub2 : insert b₂ (B₀.filter fun c ↦ c.1 f ≠ 0) ⊆
                B.filter fun c ↦ c.1 f ≠ 0 :=
              Finset.insert_subset (Finset.mem_filter.mpr ⟨hb₂_B, h2⟩) hB₀_sub
            have hnot2 : b₂ ∉ B₀.filter fun c ↦ c.1 f ≠ 0 := fun hm ↦
              (Finset.mem_erase.mp (Finset.mem_filter.mp hm).1).1 rfl
            have hleB : (B₀.filter fun c ↦ c.1 f ≠ 0).card + 1 ≤ edgeCharge B f := by
              rw [edgeCharge_def, ← Finset.card_insert_of_notMem hnot2]
              exact Finset.card_le_card hsub2
            exact hcard_ins.trans (hleB.trans (hB.2 f))
        · have hsub : T.filter (fun c ↦ c.1 f ≠ 0) ⊆ B₀.filter (fun c ↦ c.1 f ≠ 0) := by
            intro c hc
            obtain ⟨hcT, hcf⟩ := Finset.mem_filter.mp hc
            rcases Finset.mem_insert.mp hcT with rfl | hc0
            · exact (hsum_ne hcf).elim
            · exact Finset.mem_filter.mpr ⟨hc0, hcf⟩
          exact ((Finset.card_le_card hsub).trans (Finset.card_le_card hB₀_sub)).trans (hB.2 f)
  · have hEq : H = G := by
      ext u v
      simp only [H, SimpleGraph.deleteEdges_adj, mem_singleton_iff, and_iff_left_iff_imp]
      intro huv heq
      exact he₀G (G.mem_edgeFinset.mpr (heq ▸ huv))
    rw [← basisNumber_le_iff_exists_isKBasis, show G.deleteEdges {e₀} = G from hEq]
    exact basisNumber_le_iff_exists_isKBasis.mpr ⟨B, hB⟩

/-- Spanning-subgraph monotonicity of `basisNumber · ≤ 2`. -/
theorem basisNumber_le_two_of_le [Finite V] {H G : SimpleGraph V} (hle : H ≤ G)
    (hb : basisNumber G ≤ 2) : basisNumber H ≤ 2 := by
  classical
  cases nonempty_fintype V
  suffices h : ∀ (n : ℕ) (G' : SimpleGraph V), H ≤ G' → (G'.edgeSet \ H.edgeSet).ncard = n →
      basisNumber G' ≤ 2 → basisNumber H ≤ 2 from h _ G hle rfl hb
  intro n
  induction n with
  | zero =>
    intro G' hle' h0 hb'
    have hfin : (G'.edgeSet \ H.edgeSet).Finite := Set.toFinite _
    have hemp : G'.edgeSet \ H.edgeSet = ∅ := (Set.ncard_eq_zero hfin).mp h0
    have hEq : H = G' := by
      ext u v
      refine ⟨fun h ↦ hle' h, fun h ↦ ?_⟩
      by_contra hnot
      have hmem : s(u, v) ∈ G'.edgeSet \ H.edgeSet := ⟨h, hnot⟩
      rw [hemp] at hmem
      exact hmem
    rwa [hEq]
  | succ m ih =>
    intro G' hle' hm hb'
    have hfin : (G'.edgeSet \ H.edgeSet).Finite := Set.toFinite _
    have hne : (G'.edgeSet \ H.edgeSet).Nonempty :=
      (Set.ncard_pos hfin).mp (by omega)
    obtain ⟨e, heG', heH⟩ := hne
    have hH_le : H ≤ G'.deleteEdges {e} := fun u v huv ↦
      SimpleGraph.deleteEdges_adj.mpr ⟨hle' huv, fun heq ↦ heH (heq ▸ huv)⟩
    have hcard : ((G'.deleteEdges {e}).edgeSet \ H.edgeSet).ncard = m := by
      have hset : (G'.deleteEdges {e}).edgeSet \ H.edgeSet =
          (G'.edgeSet \ H.edgeSet) \ {e} := by
        ext x
        simp [SimpleGraph.edgeSet_deleteEdges, and_left_comm, and_comm]
      have hmem : e ∈ G'.edgeSet \ H.edgeSet := ⟨heG', heH⟩
      rw [hset, Set.ncard_sdiff_singleton_of_mem hmem]; omega
    exact ih (G'.deleteEdges {e}) hH_le hcard (basisNumber_deleteEdges_singleton_le_two hb' e)

/-! #### Cycle-Space Isomorphism for Topological Minor Subdivisions -/

private lemma exists_unique_model_edge_of_subdivision
    {H : SimpleGraph W} {G : SimpleGraph V} {f : W → V}
    (hf : Function.Injective f)
    {P : ∀ ⦃u v : W⦄, H.Adj u v → G.Walk (f u) (f v)}
    (hsym : ∀ ⦃u v : W⦄ (h : H.Adj u v), P h.symm = (P h).reverse)
    (hdisj : ∀ ⦃u₁ v₁ u₂ v₂ : W⦄ (h₁ : H.Adj u₁ v₁) (h₂ : H.Adj u₂ v₂),
      s(u₁, v₁) ≠ s(u₂, v₂) → ∀ z : V, z ∈ (P h₁).support → z ∈ (P h₂).support →
        (z = f u₁ ∨ z = f v₁) ∧ (z = f u₂ ∨ z = f v₂)) :
    let G₀ : SimpleGraph V :=
      SimpleGraph.fromEdgeSet {e | ∃ (u v : W) (h : H.Adj u v), e ∈ (P h).edges}
    G₀ ≤ G ∧
      (∀ ⦃u₁ v₁ u₂ v₂ : W⦄ (h₁ : H.Adj u₁ v₁) (h₂ : H.Adj u₂ v₂) (e : Sym2 V),
        e ∈ (P h₁).edges → e ∈ (P h₂).edges → s(u₁, v₁) = s(u₂, v₂)) ∧
      (∀ ⦃u v : W⦄ (h : H.Adj u v), (P h).edges ≠ []) ∧
      (∀ ⦃u v : W⦄ (h : H.Adj u v) (z : V), z ∈ (P h).support → z ≠ f u → z ≠ f v →
        ∀ a : V, G₀.Adj z a ↔ s(z, a) ∈ (P h).edges) := by
  let G₀ : SimpleGraph V :=
    SimpleGraph.fromEdgeSet {e | ∃ (u v : W) (h : H.Adj u v), e ∈ (P h).edges}
  have hG₀_le : G₀ ≤ G := by
    intro a b hab
    obtain ⟨⟨u, v, h, he⟩, _⟩ := hab
    exact (P h).edges_subset_edgeSet he
  have huniq : ∀ ⦃u₁ v₁ u₂ v₂ : W⦄ (h₁ : H.Adj u₁ v₁) (h₂ : H.Adj u₂ v₂) (e : Sym2 V),
      e ∈ (P h₁).edges → e ∈ (P h₂).edges → s(u₁, v₁) = s(u₂, v₂) := by
    intro u₁ v₁ u₂ v₂ h₁ h₂ e he1 he2
    by_contra hne
    induction e using Sym2.ind with | _ a b =>
    have hab_ne : a ≠ b := ((P h₁).edges_subset_edgeSet he1).ne
    have ha := hdisj h₁ h₂ hne a ((P h₁).fst_mem_support_of_mem_edges he1)
      ((P h₂).fst_mem_support_of_mem_edges he2)
    have hb := hdisj h₁ h₂ hne b ((P h₁).snd_mem_support_of_mem_edges he1)
      ((P h₂).snd_mem_support_of_mem_edges he2)
    have hset1 : ({a, b} : Set V) = {f u₁, f v₁} := by
      rcases ha.1 with rfl | rfl <;> rcases hb.1 with rfl | rfl
      · exact (hab_ne rfl).elim
      · rfl
      · exact Set.pair_comm _ _
      · exact (hab_ne rfl).elim
    have hset2 : ({a, b} : Set V) = {f u₂, f v₂} := by
      rcases ha.2 with rfl | rfl <;> rcases hb.2 with rfl | rfl
      · exact (hab_ne rfl).elim
      · rfl
      · exact Set.pair_comm _ _
      · exact (hab_ne rfl).elim
    have hEq := hset1.symm.trans hset2
    have hu1 : f u₁ ∈ ({f u₂, f v₂} : Set V) := hEq ▸ Or.inl rfl
    have hv1 : f v₁ ∈ ({f u₂, f v₂} : Set V) := hEq ▸ Or.inr rfl
    rcases hu1 with h_u1 | h_u1 <;> rcases hv1 with h_v1 | h_v1
    · exact h₁.ne (hf h_u1 |>.trans (hf h_v1).symm)
    · exact hne (by rw [hf h_u1, hf h_v1])
    · exact hne (by rw [hf h_u1, hf h_v1, Sym2.eq_swap])
    · exact h₁.ne (hf h_u1 |>.trans (hf h_v1).symm)
  have hne_edges : ∀ ⦃u v : W⦄ (h : H.Adj u v), (P h).edges ≠ [] := fun u v h ↦ by
    have hnot_nil : ¬ (P h).Nil := SimpleGraph.Walk.not_nil_of_ne (hf.ne h.ne)
    intro hemp
    have hlen : (P h).length = 0 := by rw [← SimpleGraph.Walk.length_edges, hemp]; rfl
    exact hnot_nil (SimpleGraph.Walk.length_eq_zero_iff.mp hlen)
  have hint_adj : ∀ ⦃u v : W⦄ (h : H.Adj u v) (z : V), z ∈ (P h).support → z ≠ f u → z ≠ f v →
      ∀ a : V, G₀.Adj z a ↔ s(z, a) ∈ (P h).edges := by
    intro u v h z hz hzu hzv a
    constructor
    · rintro ⟨⟨u', v', h', he'⟩, _⟩
      by_cases heq : s(u, v) = s(u', v')
      · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact he'
        · rw [hsym h, SimpleGraph.Walk.edges_reverse, List.mem_reverse] at he'; exact he'
      · have hz' : z ∈ (P h').support := (P h').fst_mem_support_of_mem_edges he'
        rcases (hdisj h h' heq z hz hz').1 with rfl | rfl
        · exact (hzu rfl).elim
        · exact (hzv rfl).elim
    · intro he
      exact ⟨⟨u, v, h, he⟩, ((P h).edges_subset_edgeSet he).ne⟩
  exact ⟨hG₀_le, huniq, hne_edges, hint_adj⟩

private lemma cycleSpace_const_on_internal_path [DecidableEq V]
    {G₀ : SimpleGraph V} [Fintype G₀.edgeSet] {u v : V} (p : G₀.Walk u v) (hp : p.IsPath)
    (hint : ∀ z ∈ p.support, z ≠ u → z ≠ v → ∀ a : V, G₀.Adj z a ↔ s(z, a) ∈ p.edges)
    (c : G₀.cycleSpace) :
    ∀ e₁ e₂ : G₀.edgeFinset, e₁.1 ∈ p.edges → e₂.1 ∈ p.edges → c.1 e₁ = c.1 e₂ := by
  classical
  have hrec : ∀ {a b : V} (q : G₀.Walk a b), q.IsPath →
      (∀ z ∈ q.support, z ≠ a → z ≠ b → ∀ w : V, G₀.Adj z w ↔ s(z, w) ∈ q.edges) →
      ∀ (e₁ e₂ : G₀.edgeFinset), e₁.1 ∈ q.edges → e₂.1 ∈ q.edges → c.1 e₁ = c.1 e₂ := by
    intro a b q hq
    induction q with
    | nil => intro _ _ _ h1; simp at h1
    | @cons x y z hxy tail ih =>
      intro hdeg
      cases tail with
      | nil =>
        intro e₁ e₂ h1 h2
        have he1 : e₁.1 = s(x, y) := by simpa using h1
        have he2 : e₂.1 = s(x, y) := by simpa using h2
        exact congrArg c.1 (Subtype.ext (he1.trans he2.symm))
      | @cons _ w _ hyw rest =>
        have htail_path : (SimpleGraph.Walk.cons hyw rest).IsPath := hq.of_cons
        have hnd := hq.support_nodup
        rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
        have hxy_ne : y ≠ x := hxy.ne.symm
        have hyz_ne : y ≠ z := by
          intro heq
          subst heq
          have hnd2 := hnd.2
          rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd2
          exact hnd2.1 rest.end_mem_support
        have hy_deg : ∀ u' : V, G₀.Adj y u' ↔ u' = x ∨ u' = w := by
          intro u'
          rw [hdeg y (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _))
            hxy_ne hyz_ne u']
          simp only [SimpleGraph.Walk.edges_cons, List.mem_cons]
          constructor
          · rintro (h1 | h2 | hmem)
            · rcases Sym2.eq_iff.mp h1 with ⟨h, _⟩ | ⟨_, h⟩
              · exact (hxy_ne h).elim
              · exact Or.inl h
            · rcases Sym2.eq_iff.mp h2 with ⟨_, h⟩ | ⟨h, _⟩
              · exact Or.inr h
              · exact (hyw.ne h).elim
            · exfalso
              have hy_rest : y ∈ rest.support := rest.fst_mem_support_of_mem_edges hmem
              have hnd2 := hnd.2
              rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd2
              exact hnd2.1 hy_rest
          · rintro (rfl | rfl)
            · exact Or.inl Sym2.eq_swap
            · exact Or.inr (Or.inl rfl)
        have hxw_ne : x ≠ w := by
          intro heq; subst heq
          exact hnd.1 (List.mem_cons_of_mem _ rest.start_mem_support)
        have hinc_set : (Finset.univ.filter fun e : G₀.edgeFinset ↦ y ∈ e.1) =
            {⟨s(x, y), G₀.mem_edgeFinset.mpr hxy⟩, ⟨s(y, w), G₀.mem_edgeFinset.mpr hyw⟩} := by
          ext ⟨e, he⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Subtype.ext_iff]
          have heG : e ∈ G₀.edgeSet := G₀.mem_edgeFinset.mp he
          induction e using Sym2.ind with | _ r s =>
          simp only [Sym2.mem_iff, Sym2.eq_iff]
          constructor
          · rintro (rfl | rfl)
            · rcases (hy_deg s).mp heG with rfl | rfl
              · exact Or.inl (Or.inr ⟨rfl, rfl⟩)
              · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
            · rcases (hy_deg r).mp heG.symm with rfl | rfl
              · exact Or.inl (Or.inl ⟨rfl, rfl⟩)
              · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
          · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)) <;> simp
        have hne_edges : (⟨s(x, y), G₀.mem_edgeFinset.mpr hxy⟩ : G₀.edgeFinset) ≠
            ⟨s(y, w), G₀.mem_edgeFinset.mpr hyw⟩ := by
          intro heq
          have := congrArg Subtype.val heq
          rcases Sym2.eq_iff.mp this with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hxy_ne h1.symm
          · exact hxw_ne h1
        have hstep_eq : c.1 ⟨s(x, y), G₀.mem_edgeFinset.mpr hxy⟩ =
            c.1 ⟨s(y, w), G₀.mem_edgeFinset.mpr hyw⟩ := by
          have h0 : G₀.modTwoBoundary c.1 y = 0 :=
            congrFun ((SimpleGraph.mem_cycleSpace_iff_modTwoBoundary c.1).mp c.2) y
          rw [SimpleGraph.modTwoBoundary_apply, ← Finset.sum_filter, hinc_set,
            Finset.sum_pair hne_edges] at h0
          exact CharTwo.add_eq_zero.mp h0
        have htail_deg : ∀ v' ∈ (SimpleGraph.Walk.cons hyw rest).support, v' ≠ y → v' ≠ z →
            ∀ u' : V, G₀.Adj v' u' ↔ s(v', u') ∈ (SimpleGraph.Walk.cons hyw rest).edges := by
          intro v' hv' hv'y hv'z u'
          have hv'x : v' ≠ x := fun h ↦ hnd.1 (h ▸ hv')
          rw [hdeg v' (List.mem_cons_of_mem _ hv') hv'x hv'z u',
            SimpleGraph.Walk.edges_cons, List.mem_cons]
          constructor
          · rintro (heq | hm)
            · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact (hv'x h1).elim
              · exact (hv'y h1).elim
            · exact hm
          · exact Or.inr
        have htail_const := ih htail_path htail_deg
        intro e₁ e₂ h1 h2
        rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at h1 h2
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact congrArg c.1 (Subtype.ext (h1.trans h2.symm))
        · have he1 : e₁ = ⟨s(x, y), G₀.mem_edgeFinset.mpr hxy⟩ := Subtype.ext h1
          rw [he1, hstep_eq]
          exact htail_const ⟨s(y, w), G₀.mem_edgeFinset.mpr hyw⟩ e₂ (by simp) h2
        · have he2 : e₂ = ⟨s(x, y), G₀.mem_edgeFinset.mpr hxy⟩ := Subtype.ext h2
          rw [he2, hstep_eq]
          exact htail_const e₁ ⟨s(y, w), G₀.mem_edgeFinset.mpr hyw⟩ h1 (by simp)
        · exact htail_const e₁ e₂ h1 h2
  exact hrec p hp hint

private lemma sum_incident_path_edges_mod_two [DecidableEq V] {G₀ : SimpleGraph V}
    [Fintype G₀.edgeSet] {x y : V} (q : G₀.Walk x y) (hq : q.IsPath) (hxy : x ≠ y) (z : V) :
    (∑ e ∈ (Finset.univ.filter fun e : G₀.edgeFinset ↦ e.1 ∈ q.edges),
      if z ∈ e.1 then (1 : ZMod 2) else 0) =
      if z = x ∨ z = y then 1 else 0 := by
  classical
  induction q with
  | nil => exact (hxy rfl).elim
  | @cons r s t hrs tail ih =>
    cases tail with
    | nil =>
      have hfilt : (Finset.univ.filter fun e : G₀.edgeFinset ↦
          e.1 ∈ (SimpleGraph.Walk.cons hrs SimpleGraph.Walk.nil).edges) =
          {⟨s(r, s), G₀.mem_edgeFinset.mpr hrs⟩} := by
        ext ⟨e, he⟩; simp [Subtype.ext_iff]
      rw [hfilt, Finset.sum_singleton]
      simp [Sym2.mem_iff]
    | @cons _ w _ hsw rest =>
      have hnd := hq.support_nodup
      rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
      have hst_ne : s ≠ t := by
        intro heq; subst heq
        have hnd2 := hnd.2
        rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd2
        exact hnd2.1 rest.end_mem_support
      have hnot_mem : (⟨s(r, s), G₀.mem_edgeFinset.mpr hrs⟩ : G₀.edgeFinset) ∉
          (Finset.univ.filter fun e : G₀.edgeFinset ↦
            e.1 ∈ (SimpleGraph.Walk.cons hsw rest).edges) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro hm
        exact hnd.1 ((SimpleGraph.Walk.cons hsw rest).fst_mem_support_of_mem_edges hm)
      have hfilt : (Finset.univ.filter fun e : G₀.edgeFinset ↦
          e.1 ∈ (SimpleGraph.Walk.cons hrs (SimpleGraph.Walk.cons hsw rest)).edges) =
          insert ⟨s(r, s), G₀.mem_edgeFinset.mpr hrs⟩
            (Finset.univ.filter fun e : G₀.edgeFinset ↦
              e.1 ∈ (SimpleGraph.Walk.cons hsw rest).edges) := by
        ext e; simp [SimpleGraph.Walk.edges_cons, Subtype.ext_iff]
      rw [hfilt, Finset.sum_insert hnot_mem, ih hq.of_cons hst_ne]
      have hrs_ne : r ≠ s := hrs.ne
      by_cases hzr : z = r
      · subst hzr; simp [hrs_ne, hxy]
      · by_cases hzs : z = s
        · rw [hzs]
          have hleft : (if s ∈ s(r, s) then (1 : ZMod 2) else 0) = 1 := by simp
          have hright : (if s = s ∨ s = t then (1 : ZMod 2) else 0) = 1 := by simp
          have hgoal : (if s = r ∨ s = t then (1 : ZMod 2) else 0) = 0 := by
            simp [hrs_ne.symm, hst_ne]
          rw [hleft, hright, hgoal]; decide
        · by_cases hzt : z = t
          · subst hzt; simp [hzr, hzs]
          · simp [hzr, hzs, hzt]

private lemma basisNumber_eq_fromEdgeSet_of_subdivision [Finite W] [Finite V]
    {H : SimpleGraph W} {G : SimpleGraph V} {f : W → V}
    (hf : Function.Injective f)
    {P : ∀ ⦃u v : W⦄, H.Adj u v → G.Walk (f u) (f v)}
    (hsym : ∀ ⦃u v : W⦄ (h : H.Adj u v), P h.symm = (P h).reverse)
    (hpath : ∀ ⦃u v : W⦄ (h : H.Adj u v), (P h).IsPath)
    (hdisj : ∀ ⦃u₁ v₁ u₂ v₂ : W⦄ (h₁ : H.Adj u₁ v₁) (h₂ : H.Adj u₂ v₂),
      s(u₁, v₁) ≠ s(u₂, v₂) → ∀ z : V, z ∈ (P h₁).support → z ∈ (P h₂).support →
        (z = f u₁ ∨ z = f v₁) ∧ (z = f u₂ ∨ z = f v₂)) :
    let G₀ : SimpleGraph V :=
      SimpleGraph.fromEdgeSet {e | ∃ (u v : W) (h : H.Adj u v), e ∈ (P h).edges}
    G₀ ≤ G ∧ basisNumber H = basisNumber G₀ := by
  classical
  cases nonempty_fintype W
  cases nonempty_fintype V
  let G₀ : SimpleGraph V :=
    SimpleGraph.fromEdgeSet {e | ∃ (u v : W) (h : H.Adj u v), e ∈ (P h).edges}
  obtain ⟨hG₀_le, huniq, hne_edges, hint_adj⟩ :=
    exists_unique_model_edge_of_subdivision hf hsym hdisj
  have hP_le : ∀ ⦃u v : W⦄ (h : H.Adj u v), ∀ e ∈ (P h).edges, e ∈ G₀.edgeSet := fun u v h e he ↦ by
    induction e using Sym2.ind with | _ a b =>
    exact ⟨⟨u, v, h, he⟩, ((P h).edges_subset_edgeSet he).ne⟩
  let P₀ : ∀ ⦃u v : W⦄ (h : H.Adj u v), G₀.Walk (f u) (f v) := fun u v h ↦
    (P h).transfer G₀ fun e he ↦ hP_le h e he
  have hP₀_edges : ∀ ⦃u v : W⦄ (h : H.Adj u v), (P₀ h).edges = (P h).edges :=
    fun _ _ _ ↦ SimpleGraph.Walk.edges_transfer _ _
  have hP₀_supp : ∀ ⦃u v : W⦄ (h : H.Adj u v), (P₀ h).support = (P h).support :=
    fun _ _ _ ↦ SimpleGraph.Walk.support_transfer _ _
  have hP₀_path : ∀ ⦃u v : W⦄ (h : H.Adj u v), (P₀ h).IsPath := fun _ _ h ↦ by
    rw [SimpleGraph.Walk.isPath_def, hP₀_supp]; exact (hpath h).support_nodup
  have hex_H : ∀ e : G₀.edgeFinset, ∃ eH : H.edgeFinset,
      ∀ ⦃u v : W⦄ (h : H.Adj u v), eH.1 = s(u, v) → e.1 ∈ (P h).edges := by
    intro ⟨e, he⟩
    have heG₀ : e ∈ G₀.edgeSet := G₀.mem_edgeFinset.mp he
    induction e using Sym2.ind with | _ a b =>
    obtain ⟨⟨u, v, h, heP⟩, _⟩ := heG₀
    refine ⟨⟨s(u, v), H.mem_edgeFinset.mpr h⟩, fun x y hxy heq ↦ ?_⟩
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact heP
    · rw [hsym h, SimpleGraph.Walk.edges_reverse, List.mem_reverse]; exact heP
  let π : G₀.edgeFinset → H.edgeFinset := fun e ↦ (hex_H e).choose
  have hπ_spec : ∀ (e : G₀.edgeFinset) ⦃u v : W⦄ (h : H.Adj u v),
      e.1 ∈ (P h).edges ↔ (π e).1 = s(u, v) := by
    intro e u v h
    constructor
    · intro heP
      have hπ_edge := (π e).2
      rcases hπ_val : (π e).1 with ⟨a, b⟩
      have hab : H.Adj a b := by have := H.mem_edgeFinset.mp hπ_edge; rwa [hπ_val] at this
      exact huniq hab h e.1 ((hex_H e).choose_spec hab hπ_val) heP
    · exact (hex_H e).choose_spec h
  have hex_rep : ∀ eH : H.edgeFinset, ∃ e₀ : G₀.edgeFinset, π e₀ = eH := by
    intro ⟨e, he⟩
    have heH : e ∈ H.edgeSet := H.mem_edgeFinset.mp he
    induction e using Sym2.ind with | _ u v =>
    obtain ⟨e₀, he₀P⟩ := List.exists_mem_of_ne_nil _ (hne_edges heH)
    refine ⟨⟨e₀, G₀.mem_edgeFinset.mpr (hP_le heH e₀ he₀P)⟩, Subtype.ext ?_⟩
    exact (hπ_spec _ heH).mp he₀P
  let rep : H.edgeFinset → G₀.edgeFinset := fun eH ↦ (hex_rep eH).choose
  have hπ_rep : ∀ eH : H.edgeFinset, π (rep eH) = eH := fun eH ↦ (hex_rep eH).choose_spec
  have hconst : ∀ (c : G₀.cycleSpace) (e : G₀.edgeFinset), c.1 e = c.1 (rep (π e)) := by
    intro c e
    have heH := (π e).2
    rcases hval : (π e).1 with ⟨u, v⟩
    have huv : H.Adj u v := by have := H.mem_edgeFinset.mp heH; rwa [hval] at this
    have he1 : e.1 ∈ (P₀ huv).edges := by rw [hP₀_edges]; exact (hπ_spec e huv).mpr hval
    have he2 : (rep (π e)).1 ∈ (P₀ huv).edges := by
      rw [hP₀_edges]; exact (hπ_spec (rep (π e)) huv).mpr (by rw [hπ_rep, hval])
    exact cycleSpace_const_on_internal_path (P₀ huv) (hP₀_path huv)
      (fun z hz hzu hzv a ↦ by
        rw [hP₀_supp] at hz; rw [hP₀_edges]; exact hint_adj huv z hz hzu hzv a)
      c e (rep (π e)) he1 he2
  have hbd_comp : ∀ (d : H.edgeFinset → ZMod 2) (z : V),
      G₀.modTwoBoundary (fun e ↦ d (π e)) z =
        if h : ∃ u : W, f u = z then H.modTwoBoundary d h.choose else 0 := by
    intro d z
    rw [SimpleGraph.modTwoBoundary_apply]
    have hfib : (∑ e : G₀.edgeFinset, if z ∈ e.1 then d (π e) else 0) =
        ∑ eH : H.edgeFinset,
          ∑ e ∈ Finset.univ.filter (fun e : G₀.edgeFinset ↦ π e = eH),
            if z ∈ e.1 then d (π e) else 0 :=
      (Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _).symm
    rw [hfib]
    have hinner : ∀ eH : H.edgeFinset,
        (∑ e ∈ Finset.univ.filter (fun e : G₀.edgeFinset ↦ π e = eH),
          if z ∈ e.1 then d (π e) else 0) =
        if (∃ u : W, f u = z ∧ u ∈ eH.1) then d eH else 0 := by
      intro ⟨eH, heH⟩
      have heH' : eH ∈ H.edgeSet := H.mem_edgeFinset.mp heH
      induction eH using Sym2.ind with | _ a b =>
      have hab : H.Adj a b := heH'
      have hfactor : (∑ e ∈ Finset.univ.filter (fun e : G₀.edgeFinset ↦
            π e = ⟨s(a, b), heH⟩), if z ∈ e.1 then d (π e) else 0) =
          (∑ e ∈ Finset.univ.filter (fun e : G₀.edgeFinset ↦
            π e = ⟨s(a, b), heH⟩), if z ∈ e.1 then (1 : ZMod 2) else 0) * d ⟨s(a, b), heH⟩ := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun e he ↦ ?_
        have hπe := (Finset.mem_filter.mp he).2
        split_ifs <;> simp [hπe]
      have hfilt_eq : (Finset.univ.filter fun e : G₀.edgeFinset ↦
          π e = ⟨s(a, b), heH⟩) =
          Finset.univ.filter fun e : G₀.edgeFinset ↦ e.1 ∈ (P₀ hab).edges := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hP₀_edges, Subtype.ext_iff]
        exact (hπ_spec e hab).symm
      rw [hfactor, hfilt_eq,
        sum_incident_path_edges_mod_two (P₀ hab) (hP₀_path hab) (hf.ne hab.ne) z]
      have hiff : (z = f a ∨ z = f b) ↔ ∃ u : W, f u = z ∧ u ∈ s(a, b) := by
        constructor
        · rintro (rfl | rfl)
          · exact ⟨a, rfl, Sym2.mem_mk_left a b⟩
          · exact ⟨b, rfl, Sym2.mem_mk_right a b⟩
        · rintro ⟨u, rfl, hu⟩
          rcases Sym2.mem_iff.mp hu with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
      rw [ite_mul, one_mul, zero_mul]
      exact if_congr hiff rfl rfl
    simp_rw [hinner]
    split_ifs with hex
    · rw [SimpleGraph.modTwoBoundary_apply]
      refine Finset.sum_congr rfl fun eH _ ↦ ?_
      have hiff : (∃ u : W, f u = z ∧ u ∈ eH.1) ↔ hex.choose ∈ eH.1 :=
        ⟨fun ⟨u, hu, hmem⟩ ↦ (hf (hu.trans hex.choose_spec.symm)) ▸ hmem,
         fun hmem ↦ ⟨hex.choose, hex.choose_spec, hmem⟩⟩
      exact if_congr hiff rfl rfl
    · refine Finset.sum_eq_zero fun eH _ ↦ ?_
      have hnot : ¬ ∃ u : W, f u = z ∧ u ∈ eH.1 := fun ⟨u, hu, _⟩ ↦ hex ⟨u, hu⟩
      simp [hnot]
  let Φ : H.cycleSpace ≃ₗ[ZMod 2] G₀.cycleSpace :=
    { toFun := fun d ↦ ⟨fun e ↦ d.1 (π e), by
        rw [SimpleGraph.mem_cycleSpace_iff_modTwoBoundary]
        ext z
        rw [hbd_comp d.1 z, Pi.zero_apply]
        split_ifs with hex
        · exact congrFun ((SimpleGraph.mem_cycleSpace_iff_modTwoBoundary d.1).mp d.2) hex.choose
        · rfl⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun c ↦ ⟨fun eH ↦ c.1 (rep eH), by
        rw [SimpleGraph.mem_cycleSpace_iff_modTwoBoundary]
        ext u
        rw [Pi.zero_apply]
        have hcomp_eq : (fun e : G₀.edgeFinset ↦ c.1 (rep (π e))) = c.1 :=
          funext fun e ↦ (hconst c e).symm
        have h0 := congrFun ((SimpleGraph.mem_cycleSpace_iff_modTwoBoundary c.1).mp c.2) (f u)
        rw [← hcomp_eq, hbd_comp (fun eH ↦ c.1 (rep eH)) (f u)] at h0
        have hex : ∃ w : W, f w = f u := ⟨u, rfl⟩
        rw [dite_eq_left hex] at h0
        have hch : hex.choose = u := hf hex.choose_spec
        rwa [hch] at h0⟩
      left_inv := fun d ↦ by ext eH; simp [hπ_rep]
      right_inv := fun c ↦ by ext e; exact (hconst c e).symm }
  have hcharge_eq : ∀ (B : Finset H.cycleSpace) (e : G₀.edgeFinset),
      edgeCharge (B.map Φ.toEquiv.toEmbedding) e = edgeCharge B (π e) := by
    intro B e
    rw [edgeCharge_def, edgeCharge_def]
    refine Finset.card_bij (fun c _ ↦ Φ.symm c) (fun c hc ↦ ?_)
      (fun _ _ _ _ h ↦ Φ.symm.injective h) (fun d hd ↦ ?_)
    · obtain ⟨hcB, hne⟩ := Finset.mem_filter.mp hc
      obtain ⟨d, hdB, hcEq⟩ := Finset.mem_map.mp hcB
      change Φ d = c at hcEq
      subst hcEq
      refine Finset.mem_filter.mpr ⟨by simpa using hdB, ?_⟩
      simpa [Φ, hπ_rep] using hne
    · obtain ⟨hdB, hne⟩ := Finset.mem_filter.mp hd
      exact ⟨Φ d, Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨d, hdB, rfl⟩, hne⟩, by simp⟩
  have hle_iff : ∀ k : ℕ, basisNumber H ≤ k ↔ basisNumber G₀ ≤ k := by
    intro k
    rw [basisNumber_le_iff_exists_isKBasis, basisNumber_le_iff_exists_isKBasis]
    have hcyc_eq : H.cyclomaticNumber = G₀.cyclomaticNumber := by
      rw [← H.finrank_cycleSpace, ← G₀.finrank_cycleSpace]
      exact Φ.finrank_eq
    constructor
    · rintro ⟨B, hB⟩
      let B' := B.map Φ.toEquiv.toEmbedding
      refine ⟨B', (isCycleBasis_iff_span_and_card G₀ B').mpr ⟨?_, ?_⟩, fun e ↦ ?_⟩
      · have himg : (B' : Set G₀.cycleSpace) = Φ '' (B : Set H.cycleSpace) := by ext y; simp [B']
        rw [himg, span_image_linearEquiv_eq_top]; exact hB.1.2
      · rw [Finset.card_map, hB.1.card_eq, hcyc_eq]
      · rw [hcharge_eq B e]; exact hB.2 (π e)
    · rintro ⟨B', hB'⟩
      let B := B'.map Φ.symm.toEquiv.toEmbedding
      have hmap : B.map Φ.toEquiv.toEmbedding = B' := by
        ext y; simp only [B, Finset.mem_map]
        refine ⟨?_, fun hy ↦ ⟨Φ.symm y, ⟨y, hy, rfl⟩, Φ.apply_symm_apply y⟩⟩
        rintro ⟨x, ⟨y', hy', hx⟩, hy⟩
        change Φ.symm y' = x at hx; change Φ x = y at hy
        rw [← hy, ← hx, Φ.apply_symm_apply]; exact hy'
      refine ⟨B, (isCycleBasis_iff_span_and_card H B).mpr ⟨?_, ?_⟩, fun eH ↦ ?_⟩
      · have himg : (B : Set H.cycleSpace) = Φ.symm '' (B' : Set G₀.cycleSpace) := by
          ext y; simp [B]
        rw [himg, span_image_linearEquiv_eq_top]; exact hB'.1.2
      · rw [Finset.card_map, hB'.1.card_eq, hcyc_eq]
      · have := hB'.2 (rep eH)
        rwa [← hmap, hcharge_eq B (rep eH), hπ_rep] at this
  exact ⟨hG₀_le, le_antisymm ((hle_iff _).mpr le_rfl) ((hle_iff _).mp le_rfl)⟩

/-- **Subdivision invariance of the basis number**: subdividing any edge of a finite simple graph
preserves `basisNumber`. -/
theorem basisNumber_subdivideEdge_eq [Finite V] {G : SimpleGraph V} {u v : V} (hadj : G.Adj u v) :
    basisNumber (G.subdivideEdge s(u, v)) = basisNumber G := by
  classical
  let G' := G.subdivideEdge s(u, v)
  let P : ∀ ⦃x y : V⦄, G.Adj x y → G'.Walk (Sum.inl x) (Sum.inl y) := fun x y hxy ↦
    if h : s(x, y) = s(u, v) then
      SimpleGraph.Walk.cons
        ((SimpleGraph.subdivideEdge_adj_inl_inr G s(u, v) x ()).mpr (h ▸ Sym2.mem_mk_left x y))
        (SimpleGraph.Walk.cons
          ((SimpleGraph.subdivideEdge_adj_inr_inl G s(u, v) () y).mpr (h ▸ Sym2.mem_mk_right x y))
          SimpleGraph.Walk.nil)
    else
      SimpleGraph.Walk.cons
        ((SimpleGraph.subdivideEdge_adj_inl_inl G s(u, v) x y).mpr ⟨hxy, h⟩) SimpleGraph.Walk.nil
  have hsym : ∀ ⦃x y : V⦄ (hxy : G.Adj x y), P hxy.symm = (P hxy).reverse := by
    intro x y hxy
    dsimp [P]
    by_cases h : s(x, y) = s(u, v)
    · have h' : s(y, x) = s(u, v) := Sym2.eq_swap.trans h
      simp [h, h']
    · have h' : s(y, x) ≠ s(u, v) := fun heq ↦ h (Sym2.eq_swap.trans heq)
      simp [h, h']
  have hpath : ∀ ⦃x y : V⦄ (hxy : G.Adj x y), (P hxy).IsPath := by
    intro x y hxy
    dsimp [P]
    split_ifs
    · rw [SimpleGraph.Walk.isPath_def]; simp [hxy.ne]
    · rw [SimpleGraph.Walk.isPath_def]; simp [hxy.ne]
  have hdisj : ∀ ⦃x₁ y₁ x₂ y₂ : V⦄ (h₁ : G.Adj x₁ y₁) (h₂ : G.Adj x₂ y₂),
      s(x₁, y₁) ≠ s(x₂, y₂) → ∀ z : V ⊕ Unit, z ∈ (P h₁).support → z ∈ (P h₂).support →
        (z = Sum.inl x₁ ∨ z = Sum.inl y₁) ∧ (z = Sum.inl x₂ ∨ z = Sum.inl y₂) := by
    intro x₁ y₁ x₂ y₂ h₁ h₂ hne z hz₁ hz₂
    dsimp [P] at hz₁ hz₂
    split_ifs at hz₁ hz₂ with he1 he2 he2
    · exact (hne (he1.trans he2.symm)).elim
    · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hz₁ hz₂
      rcases hz₂ with rfl | rfl <;>
        exact ⟨hz₁.imp id (fun h ↦ h.resolve_left (by simp)), by simp⟩
    · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hz₁ hz₂
      rcases hz₁ with rfl | rfl <;>
        exact ⟨by simp, hz₂.imp id (fun h ↦ h.resolve_left (by simp))⟩
    · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hz₁ hz₂
      exact ⟨hz₁, hz₂⟩
  obtain ⟨hG₀_le, hEq⟩ :=
    basisNumber_eq_fromEdgeSet_of_subdivision Sum.inl_injective hsym hpath hdisj
  let G₀ : SimpleGraph (V ⊕ Unit) :=
    SimpleGraph.fromEdgeSet {e | ∃ (x y : V) (hxy : G.Adj x y), e ∈ (P hxy).edges}
  have hG₀_eq : G₀ = G' := le_antisymm hG₀_le fun a b hab ↦ ⟨by
    rcases a with x | ⟨⟩ <;> rcases b with y | ⟨⟩
    · obtain ⟨hxy, hne⟩ := (SimpleGraph.subdivideEdge_adj_inl_inl G s(u, v) x y).mp hab
      exact ⟨x, y, hxy, by dsimp [P]; simp [hne]⟩
    · rcases Sym2.mem_iff.mp ((SimpleGraph.subdivideEdge_adj_inl_inr G s(u, v) x ()).mp hab) with
        rfl | rfl
      · exact ⟨x, v, hadj, by dsimp [P]; simp⟩
      · exact ⟨x, u, hadj.symm, by dsimp [P]; simp [Sym2.eq_swap]⟩
    · rcases Sym2.mem_iff.mp ((SimpleGraph.subdivideEdge_adj_inr_inl G s(u, v) () y).mp hab) with
        rfl | rfl
      · exact ⟨y, v, hadj, by dsimp [P]; simp [Sym2.eq_swap]⟩
      · exact ⟨y, u, hadj.symm, by dsimp [P]; simp [Sym2.eq_swap]⟩
    · exact (SimpleGraph.subdivideEdge_adj_inr_inr G s(u, v) () () hab).elim, hab.ne⟩
  change basisNumber G = basisNumber G₀ at hEq
  exact (hG₀_eq ▸ hEq).symm

/-- Topological-minor permanence of `basisNumber · ≤ 2`. -/
theorem basisNumber_le_two_of_isTopologicalMinor [Finite W] [Finite V] {H : SimpleGraph W}
    {G : SimpleGraph V} (hmin : SimpleGraph.IsTopologicalMinor H G) (hb : basisNumber G ≤ 2) :
    basisNumber H ≤ 2 := by
  obtain ⟨_, hf, _, hsym, hpath, _, hdisj⟩ := hmin
  obtain ⟨hG₀_le, hEq⟩ := basisNumber_eq_fromEdgeSet_of_subdivision hf hsym hpath hdisj
  exact hEq ▸ basisNumber_le_two_of_le hG₀_le hb

end TwoBasisPermanence

end Papers.arxiv_2412_18595
