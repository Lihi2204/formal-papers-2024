/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Brennan, Susan Morey, "Regular
   Edges, Matchings and Hilbert Series", arXiv:2412.10335, https://arxiv.org/abs/2412.10335,
   DOI: https://doi.org/10.1007/s10801-025-01495-3. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.ExtremalGraphTheory.TriangleLinkGraph
public import PaperLib.RingTheory.StanleyReisner.EdgeRingDim
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Combinatorics.SimpleGraph.VertexCover
public import Papers.arxiv_2412_10335.Defs

import PaperLib.Combinatorics.SimpleGraph.Kneser
import Mathlib.Combinatorics.Hall.Basic

/-!
# Property P, Well-Covered Graphs, and Descent under Edge Contraction

This module formalizes the graph-theoretic core of Brennan and Morey, *Regular Edges, Matchings
and Hilbert Series* (`arXiv:2412.10335`, DOI `10.1007/s10801-025-01495-3`), working strictly under
standard Lean axioms.

## Main results

- `IsInducedFourCycle`, `IsInducedFourCycleSet`, `LoopGraph.IsInducedFourCycleBase`,
  `hasPropertyP_iff_induced_four_cycle`, `hasPropertyP_iff_isInducedFourCycleSet`, and
  `LoopGraph.hasPropertyP_iff_induced_four_cycle`: characterization of Property $P$ via induced
  $4$-cycles for simple graphs and graphs potentially with loops (Lemma `\label{induced}` and the
  Section 4 remark).
- `isVeryWellCovered_iff_exists_matchingHasPropertyP`: Favaron–Staples characterization of finite
  very well-covered graphs via perfect matchings with Property $P$ (proved from scratch via Hall's
  marriage theorem).
- `isWellCovered_iff_exists_matchingHasPropertyP_of_bipartite`: Ravindra–Staples characterization
  of finite well-covered bipartite graphs without isolated vertices.
- `isVeryWellCovered_iff_randerath_vestergaard` and `not_randerath_vestergaard_without_isIndepSet`:
  the repaired Rautenbach–Volkmann criterion (with independence of $S$) together with the $C_4$
  counterexample to the unguarded text statement.
- `not_levit_formula_completeGraph_two`: the $K_2$ counterexample to the misquoted
  Levit–Mandrescu identity in Section 2, using `SimpleGraph.maxMatchingSize`.
- `LoopGraph.HasPropertyP.contractEdge` and `LoopGraph.HasPropertyP.polarizeEdge`: descent of
  Property $P$ to $G_e$ and $G^e$ (Lemma `\label{P descends}`).
- `LoopGraph.krullDimNat_contractEdge_of_hasPropertyP` and
  `LoopGraph.krullDimNat_polarizeEdge_of_hasPropertyP`: Krull dimension drop by $1$ under edge
  contraction along a Property-$P$ edge, and invariance under partial polarization.
-/

public section

namespace Papers.arxiv_2412_10335

open SimpleGraph

/-! ### 1. Induced 4-Cycles and Property P -/

section InducedFourCycle

variable {V : Type*}

/-- Four vertices `a, x, y, b` form an induced 4-cycle `a - x - y - b - a` in `G`. -/
def IsInducedFourCycle (G : SimpleGraph V) (a x y b : V) : Prop :=
  a ≠ x ∧ a ≠ y ∧ a ≠ b ∧ x ≠ y ∧ x ≠ b ∧ y ≠ b ∧
    G.Adj a x ∧ G.Adj x y ∧ G.Adj y b ∧ G.Adj b a ∧ ¬ G.Adj a y ∧ ¬ G.Adj x b

/-- Definitional unfolding of `IsInducedFourCycle`. -/
theorem isInducedFourCycle_def (G : SimpleGraph V) (a x y b : V) :
    IsInducedFourCycle G a x y b =
      (a ≠ x ∧ a ≠ y ∧ a ≠ b ∧ x ≠ y ∧ x ≠ b ∧ y ≠ b ∧
        G.Adj a x ∧ G.Adj x y ∧ G.Adj y b ∧ G.Adj b a ∧ ¬ G.Adj a y ∧ ¬ G.Adj x b) := by
  rfl

/-- Characterization of `IsInducedFourCycle`. -/
theorem isInducedFourCycle_iff (G : SimpleGraph V) (a x y b : V) :
    IsInducedFourCycle G a x y b ↔
      a ≠ x ∧ a ≠ y ∧ a ≠ b ∧ x ≠ y ∧ x ≠ b ∧ y ≠ b ∧
        G.Adj a x ∧ G.Adj x y ∧ G.Adj y b ∧ G.Adj b a ∧ ¬ G.Adj a y ∧ ¬ G.Adj x b := by
  rfl

/-- A subset `S ⊆ V` induces a 4-cycle in `G` if `G.induce S` is isomorphic to `cycleGraph 4`. -/
def IsInducedFourCycleSet (G : SimpleGraph V) (S : Set V) : Prop :=
  Nonempty (SimpleGraph.cycleGraph 4 ≃g G.induce S)

/-- Definitional unfolding of `IsInducedFourCycleSet`. -/
theorem isInducedFourCycleSet_def (G : SimpleGraph V) (S : Set V) :
    IsInducedFourCycleSet G S = Nonempty (SimpleGraph.cycleGraph 4 ≃g G.induce S) := by
  rfl

/-- Characterization of `IsInducedFourCycleSet`. -/
theorem isInducedFourCycleSet_iff (G : SimpleGraph V) (S : Set V) :
    IsInducedFourCycleSet G S ↔ Nonempty (SimpleGraph.cycleGraph 4 ≃g G.induce S) := by
  rfl

/-- In a graph potentially with loops, `a, x, y, b` form an induced 4-cycle (potentially with
loops) if they form an induced 4-cycle in the underlying simple graph `G.base`. -/
def LoopGraph.IsInducedFourCycleBase (G : LoopGraph V) (a x y b : V) : Prop :=
  IsInducedFourCycle G.base a x y b

/-- Definitional unfolding of `LoopGraph.IsInducedFourCycleBase`. -/
theorem LoopGraph.isInducedFourCycleBase_def (G : LoopGraph V) (a x y b : V) :
    G.IsInducedFourCycleBase a x y b = IsInducedFourCycle G.base a x y b := by
  rfl

/-- Characterization of `LoopGraph.IsInducedFourCycleBase`. -/
theorem LoopGraph.isInducedFourCycleBase_iff (G : LoopGraph V) (a x y b : V) :
    G.IsInducedFourCycleBase a x y b ↔ IsInducedFourCycle G.base a x y b := by
  rfl

private lemma cycleGraph_four_path_closes (i j k l : Fin 4)
    (hij : (SimpleGraph.cycleGraph 4).Adj i j) (hjk : (SimpleGraph.cycleGraph 4).Adj j k)
    (hkl : (SimpleGraph.cycleGraph 4).Adj k l) (hik : i ≠ k) (hlj : l ≠ j) :
    i ≠ l ∧ (SimpleGraph.cycleGraph 4).Adj l i ∧
      ¬ (SimpleGraph.cycleGraph 4).Adj i k ∧ ¬ (SimpleGraph.cycleGraph 4).Adj j l := by
  decide +revert

/-- An explicit induced 4-cycle `a - x - y - b - a` yields an isomorphism
`cycleGraph 4 ≃g G.induce {a, x, y, b}`. -/
theorem IsInducedFourCycle.isInducedFourCycleSet {G : SimpleGraph V} {a x y b : V}
    (h : IsInducedFourCycle G a x y b) :
    IsInducedFourCycleSet G ({a, x, y, b} : Set V) := by
  classical
  rcases h with ⟨hax_ne, hay_ne, hab_ne, hxy_ne, hxb_ne, hyb_ne, hax, hxy, hyb, hba, hnay, hnxb⟩
  have hnay' : ¬ G.Adj y a := fun h ↦ hnay h.symm
  have hnxb' : ¬ G.Adj b x := fun h ↦ hnxb h.symm
  let toFun : Fin 4 → ({a, x, y, b} : Set V)
    | ⟨0, _⟩ => ⟨a, by simp⟩
    | ⟨1, _⟩ => ⟨x, by simp⟩
    | ⟨2, _⟩ => ⟨y, by simp⟩
    | ⟨3, _⟩ => ⟨b, by simp⟩
  let invFun : ({a, x, y, b} : Set V) → Fin 4 := fun v ↦
    if v.1 = a then 0 else if v.1 = x then 1 else if v.1 = y then 2 else 3
  refine ⟨{
    toFun := toFun
    invFun := invFun
    left_inv := fun i ↦ by
      fin_cases i <;> simp [toFun, invFun, hax_ne.symm, hay_ne.symm, hab_ne.symm,
        hxy_ne.symm, hxb_ne.symm, hyb_ne.symm]
    right_inv := fun ⟨v, hv⟩ ↦ by
      rcases hv with rfl | rfl | rfl | rfl <;>
        simp [toFun, invFun, hax_ne.symm, hay_ne.symm, hab_ne.symm,
          hxy_ne.symm, hxb_ne.symm, hyb_ne.symm]
    map_rel_iff' := fun {i j} ↦ by
      change G.Adj (toFun i).1 (toFun j).1 ↔ (SimpleGraph.cycleGraph 4).Adj i j
      fin_cases i <;> fin_cases j <;>
        simp only [toFun, SimpleGraph.cycleGraph_adj, hax, hax.symm, hxy, hxy.symm, hyb, hyb.symm,
          hba, hba.symm, hnay, hnay', hnxb, hnxb', SimpleGraph.irrefl] <;>
        decide }⟩

/-- Along a 3-edge path `a - x - y - b` with `a ≠ y` and `b ≠ x`, `IsInducedFourCycle G a x y b`
is equivalent to `G.induce {a, x, y, b}` being isomorphic to `cycleGraph 4`. -/
theorem isInducedFourCycle_iff_isInducedFourCycleSet {G : SimpleGraph V} {a x y b : V}
    (hax : G.Adj a x) (hxy : G.Adj x y) (hyb : G.Adj y b) (hay : a ≠ y) (hbx : b ≠ x) :
    IsInducedFourCycle G a x y b ↔ IsInducedFourCycleSet G ({a, x, y, b} : Set V) := by
  refine ⟨IsInducedFourCycle.isInducedFourCycleSet, fun ⟨e⟩ ↦ ?_⟩
  let ia : Fin 4 := e.symm ⟨a, by simp⟩
  let ix : Fin 4 := e.symm ⟨x, by simp⟩
  let iy : Fin 4 := e.symm ⟨y, by simp⟩
  let ib : Fin 4 := e.symm ⟨b, by simp⟩
  have h1 : (SimpleGraph.cycleGraph 4).Adj ia ix := (e.symm.map_rel_iff).mpr hax
  have h2 : (SimpleGraph.cycleGraph 4).Adj ix iy := (e.symm.map_rel_iff).mpr hxy
  have h3 : (SimpleGraph.cycleGraph 4).Adj iy ib := (e.symm.map_rel_iff).mpr hyb
  have h4 : ia ≠ iy := fun h ↦ hay (congrArg Subtype.val (e.symm.injective h))
  have h5 : ib ≠ ix := fun h ↦ hbx (congrArg Subtype.val (e.symm.injective h))
  have ⟨hab_i, hba_i, hnay_i, hnxb_i⟩ := cycleGraph_four_path_closes ia ix iy ib h1 h2 h3 h4 h5
  refine ⟨hax.ne, hay, fun h ↦ hab_i (by simp [ia, ib, h]), hxy.ne, hbx.symm, hyb.ne,
    hax, hxy, hyb, (e.symm.map_rel_iff).mp hba_i,
    fun h ↦ hnay_i ((e.symm.map_rel_iff).mpr h),
    fun h ↦ hnxb_i ((e.symm.map_rel_iff).mpr h)⟩

/-- Induced-4-cycle characterization of Property `P`: an edge `{x, y}` of a simple graph `G` has
Property `P` iff for every `a ∈ N_G(x) \ {y}` and `b ∈ N_G(y) \ {x}`, the vertices `a, x, y, b`
form an induced 4-cycle. -/
theorem hasPropertyP_iff_induced_four_cycle (G : SimpleGraph V) {x y : V} (hxy : G.Adj x y) :
    HasPropertyP G x y ↔
      ∀ a b : V, G.Adj a x → a ≠ y → G.Adj y b → b ≠ x → IsInducedFourCycle G a x y b := by
  rw [hasPropertyP_iff]
  constructor
  · intro hP a b hax hay hyb hbx
    obtain ⟨hab_ne, hab⟩ := hP.2 hax hyb
    refine ⟨hax.ne, hay, hab_ne, hxy.ne, hbx.symm, hyb.ne, hax, hxy, hyb, hab.symm, ?_, ?_⟩
    · intro hya
      exact (hP.2 hax hya.symm).1 rfl
    · intro hxb
      exact (hP.2 hxb.symm hyb).1 rfl
  · intro h
    refine ⟨hxy, fun a b hax hyb ↦ ?_⟩
    by_cases hay : a = y
    · subst hay; exact ⟨hyb.ne, hyb⟩
    · by_cases hbx : b = x
      · subst hbx; exact ⟨hax.ne, hax⟩
      · have hcyc := h a b hax hay hyb hbx
        exact ⟨hcyc.2.2.1, hcyc.2.2.2.2.2.2.2.2.2.1.symm⟩

/-- Graph-isomorphism form of the induced-4-cycle characterization of Property `P`: an edge
`{x, y}` of `G` has Property `P` iff for every `a ∈ N_G(x) \ {y}` and `b ∈ N_G(y) \ {x}`, the
induced subgraph on `{a, x, y, b}` is isomorphic to `cycleGraph 4`. -/
theorem hasPropertyP_iff_isInducedFourCycleSet (G : SimpleGraph V) {x y : V} (hxy : G.Adj x y) :
    HasPropertyP G x y ↔
      ∀ a b : V, G.Adj a x → a ≠ y → G.Adj y b → b ≠ x →
        IsInducedFourCycleSet G ({a, x, y, b} : Set V) := by
  rw [hasPropertyP_iff_induced_four_cycle G hxy]
  refine forall₄_congr fun a b hax hay ↦ forall₂_congr fun hyb hbx ↦ ?_
  exact isInducedFourCycle_iff_isInducedFourCycleSet hax hxy hyb hay hbx

/-- Reduction of `LoopGraph.HasPropertyP` to loop-freeness at the endpoints plus `HasPropertyP`
on the underlying simple graph `G.base`. -/
theorem LoopGraph.hasPropertyP_iff_base (G : LoopGraph V) (x y : V) :
    G.HasPropertyP x y ↔
      x ∉ G.loops ∧ y ∉ G.loops ∧ Papers.arxiv_2412_10335.HasPropertyP G.base x y := by
  rw [LoopGraph.hasPropertyP_iff, Papers.arxiv_2412_10335.hasPropertyP_iff]
  constructor
  · rintro ⟨hxy, hx, hy, hP⟩
    have hne : x ≠ y := by
      rintro rfl
      exact hx ((G.adj_self_iff x).mp hxy)
    refine ⟨hx, hy, (G.adj_iff_base_adj_of_ne hne).mp hxy, fun a b hax hyb ↦ ?_⟩
    obtain ⟨hab_ne, hab⟩ :=
      hP ((G.adj_iff a x).mpr (Or.inl hax)) ((G.adj_iff y b).mpr (Or.inl hyb))
    exact ⟨hab_ne, (G.adj_iff_base_adj_of_ne hab_ne).mp hab⟩
  · rintro ⟨hx, hy, hxy, hbase⟩
    refine ⟨(G.adj_iff x y).mpr (Or.inl hxy), hx, hy, fun a b hax hyb ↦ ?_⟩
    have hax_b : G.base.Adj a x := by
      rcases (G.adj_iff a x).mp hax with h | ⟨rfl, hl⟩
      · exact h
      · exact absurd hl hx
    have hyb_b : G.base.Adj y b := by
      rcases (G.adj_iff y b).mp hyb with h | ⟨rfl, hl⟩
      · exact h
      · exact absurd hl hy
    obtain ⟨hne, hab⟩ := hbase hax_b hyb_b
    exact ⟨hne, (G.adj_iff a b).mpr (Or.inl hab)⟩

/-- Induced-4-cycle characterization of Property `P` for graphs potentially with loops: an edge
`{x, y}` has Property `P` iff neither `x` nor `y` has a loop and for every
`a ∈ N_{G.base}(x) \ {y}` and `b ∈ N_{G.base}(y) \ {x}`, the induced subgraph of `G.base` on
`{a, x, y, b}` is a 4-cycle. -/
theorem LoopGraph.hasPropertyP_iff_induced_four_cycle (G : LoopGraph V) {x y : V}
    (hxy : G.Adj x y) :
    G.HasPropertyP x y ↔
      x ∉ G.loops ∧ y ∉ G.loops ∧
        ∀ a b : V, G.base.Adj a x → a ≠ y → G.base.Adj y b → b ≠ x →
          G.IsInducedFourCycleBase a x y b := by
  rw [LoopGraph.hasPropertyP_iff_base]
  refine and_congr_right fun hx ↦ and_congr_right fun _ ↦ ?_
  have hne : x ≠ y := by
    rintro rfl
    exact hx ((G.adj_self_iff x).mp hxy)
  have hxy_b : G.base.Adj x y := (G.adj_iff_base_adj_of_ne hne).mp hxy
  exact Papers.arxiv_2412_10335.hasPropertyP_iff_induced_four_cycle G.base hxy_b

/-- Any non-loop edge `{x, y}` incident to a leaf `y` whose other endpoint `x` is loop-free
satisfies Property `P`. -/
theorem LoopGraph.hasPropertyP_of_isLeaf {G : LoopGraph V} {x y : V}
    (hy : G.IsLeaf y) (hxy : G.base.Adj x y) (hx : x ∉ G.loops) :
    G.HasPropertyP x y := by
  rw [LoopGraph.isLeaf_iff] at hy
  rw [LoopGraph.hasPropertyP_iff_base, Papers.arxiv_2412_10335.hasPropertyP_iff]
  refine ⟨hx, hy.1, hxy, fun a b hax hyb ↦ ?_⟩
  have hbx : b = x := hy.2.unique hyb hxy.symm
  subst hbx
  exact ⟨hax.ne, hax⟩

end InducedFourCycle

/-! ### 2. Well-Covered and Very Well-Covered Graphs -/

section WellCovered

variable {V : Type*}

/-- A subset `C` is a minimal vertex cover of `G` iff `Cᶜ` is a maximal independent set of `G`. -/
theorem isMinimalVertexCover_iff_maximal_isIndepSet_compl (G : SimpleGraph V) (C : Set V) :
    G.IsMinimalVertexCover C ↔ Maximal G.IsIndepSet Cᶜ := by
  rw [SimpleGraph.isMinimalVertexCover_iff]
  constructor
  · rintro ⟨hC, hmin⟩
    refine ⟨SimpleGraph.isIndepSet_compl_iff_isVertexCover.mpr hC, fun I hI hCI ↦ ?_⟩
    have hIc : G.IsVertexCover Iᶜ := by
      rwa [← SimpleGraph.isIndepSet_compl_iff_isVertexCover, compl_compl]
    have hsub : Iᶜ ⊆ C := Set.compl_subset_comm.mp hCI
    exact Set.subset_compl_comm.mp (hmin hIc hsub)
  · rintro ⟨hC, hmax⟩
    refine ⟨SimpleGraph.isIndepSet_compl_iff_isVertexCover.mp hC, fun D hD hDC ↦ ?_⟩
    have hDc : G.IsIndepSet Dᶜ := SimpleGraph.isIndepSet_compl_iff_isVertexCover.mpr hD
    have hsub : Cᶜ ⊆ Dᶜ := Set.compl_subset_compl.mpr hDC
    exact Set.compl_subset_compl.mp (hmax hDc hsub)

/-- A subset `I` is a maximal independent set of `G` iff `Iᶜ` is a minimal vertex cover of `G`. -/
theorem maximal_isIndepSet_iff_isMinimalVertexCover_compl (G : SimpleGraph V) (I : Set V) :
    Maximal G.IsIndepSet I ↔ G.IsMinimalVertexCover Iᶜ := by
  rw [isMinimalVertexCover_iff_maximal_isIndepSet_compl, compl_compl]

/-- Every independent set of a finite graph extends to a maximal independent set. -/
theorem exists_subset_maximal_isIndepSet [Finite V] {G : SimpleGraph V} {I : Set V}
    (hI : G.IsIndepSet I) :
    ∃ M : Set V, I ⊆ M ∧ Maximal G.IsIndepSet M := by
  have hcov : (LoopGraph.ofSimpleGraph G).IsVertexCover Iᶜ := by
    rw [LoopGraph.isVertexCover_ofSimpleGraph_iff, SimpleGraph.isVertexCover_compl]
    exact hI
  obtain ⟨C, hCI, hCmin⟩ := LoopGraph.exists_subset_isMinimalVertexCover hcov
  rw [LoopGraph.isMinimalVertexCover_ofSimpleGraph_iff] at hCmin
  refine ⟨Cᶜ, Set.subset_compl_comm.mp hCI, ?_⟩
  exact (isMinimalVertexCover_iff_maximal_isIndepSet_compl G C).mp hCmin

/-- A vertex cover `C` is minimal iff every vertex `v ∈ C` has at least one neighbor outside `C`.
-/
theorem isMinimalVertexCover_iff_forall_exists_adj_notMem {G : SimpleGraph V} {C : Set V}
    (hC : G.IsVertexCover C) :
    G.IsMinimalVertexCover C ↔ ∀ v ∈ C, ∃ w ∉ C, G.Adj v w := by
  rw [SimpleGraph.isMinimalVertexCover_iff]
  constructor
  · rintro ⟨_, hmin⟩ v hv
    by_contra hnone
    push Not at hnone
    have hD : G.IsVertexCover (C \ {v}) := by
      intro a b hab
      by_cases hav : a = v
      · subst hav
        refine Or.inr ⟨?_, hab.ne.symm⟩
        by_contra hbC
        exact hnone b hbC hab
      · by_cases hbv : b = v
        · subst hbv
          refine Or.inl ⟨?_, hab.ne⟩
          by_contra haC
          exact hnone a haC hab.symm
        · rcases hC hab with ha | hb
          · exact Or.inl ⟨ha, hav⟩
          · exact Or.inr ⟨hb, hbv⟩
    exact (hmin hD Set.sdiff_subset hv).2 rfl
  · intro hex
    refine ⟨hC, fun D hD hDC v hv ↦ ?_⟩
    obtain ⟨w, hwC, hvw⟩ := hex v hv
    rcases hD hvw with hvD | hwD
    · exact hvD
    · exact absurd (hDC hwD) hwC

/-- Every very well-covered graph is well-covered. -/
theorem IsVeryWellCovered.isWellCovered {G : SimpleGraph V} (h : IsVeryWellCovered G) :
    IsWellCovered G := by
  rw [isWellCovered_def]
  rw [isVeryWellCovered_def] at h
  intro C₁ C₂ hC₁ hC₂
  have h1 := h.2 hC₁
  have h2 := h.2 hC₂
  have heq : 2 * C₁.encard = 2 * C₂.encard := h1.trans h2.symm
  cases hC₁e : C₁.encard with
  | top =>
    cases hC₂e : C₂.encard with
    | top => rfl
    | coe n =>
      rw [hC₁e, hC₂e] at heq
      norm_cast at heq
  | coe m =>
    cases hC₂e : C₂.encard with
    | top =>
      rw [hC₁e, hC₂e] at heq
      norm_cast at heq
    | coe n =>
      rw [hC₁e, hC₂e] at heq
      have hmn : 2 * m = 2 * n := by exact_mod_cast heq
      exact congrArg (Nat.cast : ℕ → ℕ∞) (by omega)

/-- For a finite graph `G`, `G` is very well-covered iff it has no isolated vertices and every
maximal independent set has cardinality `|V| / 2`. -/
theorem isVeryWellCovered_iff_forall_maximal_isIndepSet [Finite V] (G : SimpleGraph V) :
    IsVeryWellCovered G ↔
      G.HasNoIsolatedVertices ∧
        ∀ ⦃I : Set V⦄, Maximal G.IsIndepSet I → 2 * I.encard = (Set.univ : Set V).encard := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hcard : ∀ S : Set V, S.encard + Sᶜ.encard = (Set.univ : Set V).encard := fun S ↦ by
    rw [← Set.encard_union_eq disjoint_compl_right, Set.union_compl_self]
  have hswap : ∀ S : Set V,
      2 * S.encard = (Set.univ : Set V).encard ↔ 2 * Sᶜ.encard = (Set.univ : Set V).encard := by
    intro S
    have hsum := hcard S
    have hS : S.encard ≠ ⊤ := Set.Finite.encard_lt_top (Set.toFinite S) |>.ne
    have hSc : Sᶜ.encard ≠ ⊤ := Set.Finite.encard_lt_top (Set.toFinite Sᶜ) |>.ne
    have hU : (Set.univ : Set V).encard ≠ ⊤ := Set.Finite.encard_lt_top (Set.toFinite _) |>.ne
    lift S.encard to ℕ using hS with a
    lift Sᶜ.encard to ℕ using hSc with b
    lift (Set.univ : Set V).encard to ℕ using hU with n
    have hsum' : a + b = n := by exact_mod_cast hsum
    constructor <;> intro h
    · have ha : 2 * a = n := by exact_mod_cast h
      exact_mod_cast (by omega : 2 * b = n)
    · have hb : 2 * b = n := by exact_mod_cast h
      exact_mod_cast (by omega : 2 * a = n)
  rw [isVeryWellCovered_def]
  refine and_congr_right fun _ ↦ ⟨fun h I hI ↦ ?_, fun h C hC ↦ ?_⟩
  · have hIc : G.IsMinimalVertexCover Iᶜ :=
      (maximal_isIndepSet_iff_isMinimalVertexCover_compl G I).mp hI
    exact (hswap I).mpr (h hIc)
  · have hCc : Maximal G.IsIndepSet Cᶜ :=
      (isMinimalVertexCover_iff_maximal_isIndepSet_compl G C).mp hC
    exact (hswap C).mpr (h hCc)

private noncomputable def matchingPartner {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsPerfectMatching) (v : V) : V :=
  (SimpleGraph.Subgraph.isPerfectMatching_iff.mp hM v).choose

private lemma matchingPartner_adj {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsPerfectMatching) (v : V) :
    M.Adj v (matchingPartner hM v) :=
  (SimpleGraph.Subgraph.isPerfectMatching_iff.mp hM v).choose_spec.1

private lemma matchingPartner_eq_of_adj {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsPerfectMatching) {v w : V} (hvw : M.Adj v w) :
    w = matchingPartner hM v :=
  (SimpleGraph.Subgraph.isPerfectMatching_iff.mp hM v).choose_spec.2 w hvw

private lemma matchingPartner_involutive {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsPerfectMatching) :
    Function.Involutive (matchingPartner hM) := fun v ↦
  (matchingPartner_eq_of_adj hM (matchingPartner_adj hM v).symm).symm

/-- If `G` admits a perfect matching with Property `P`, then `G` is very well-covered. -/
theorem MatchingHasPropertyP.isVeryWellCovered {G : SimpleGraph V} {M : G.Subgraph}
    (hM : MatchingHasPropertyP G M) :
    IsVeryWellCovered G := by
  obtain ⟨hMperf, hMP⟩ := (matchingHasPropertyP_def G M).mp hM
  let f : V → V := matchingPartner hMperf
  have hfinv : Function.Involutive f := matchingPartner_involutive hMperf
  rw [isVeryWellCovered_def]
  refine ⟨(SimpleGraph.hasNoIsolatedVertices_def G).mpr
    fun v ↦ ⟨f v, M.adj_sub (matchingPartner_adj hMperf v)⟩, fun C hC ↦ ?_⟩
  have hCcov : G.IsVertexCover C := hC.isVertexCover
  have hmem : ∀ v : V, v ∈ C ↔ f v ∉ C := by
    intro v
    have hMvf : M.Adj v (f v) := matchingPartner_adj hMperf v
    constructor
    · intro hv hfv
      obtain ⟨a, haC, hva⟩ :=
        (isMinimalVertexCover_iff_forall_exists_adj_notMem hCcov).mp hC v hv
      obtain ⟨b, hbC, hfb⟩ :=
        (isMinimalVertexCover_iff_forall_exists_adj_notMem hCcov).mp hC (f v) hfv
      have hab : G.Adj a b := (((hasPropertyP_iff G v (f v)).mp (hMP hMvf)).2 hva.symm hfb).2
      rcases hCcov hab with ha | hb
      · exact haC ha
      · exact hbC hb
    · intro hfv
      rcases hCcov (M.adj_sub hMvf) with hv | hfv'
      · exact hv
      · exact absurd hfv' hfv
  have himg : f '' C = Cᶜ := by
    ext v
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact (hmem u).mp hu
    · intro hv
      refine ⟨f v, ?_, hfinv v⟩
      exact (hmem (f v)).mpr (by rwa [hfinv v])
  have heq : C.encard = Cᶜ.encard := by
    rw [← himg, hfinv.injective.encard_image]
  calc 2 * C.encard
      = C.encard + C.encard := two_mul _
    _ = C.encard + Cᶜ.encard := by rw [heq]
    _ = (C ∪ Cᶜ).encard := (Set.encard_union_eq disjoint_compl_right).symm
    _ = (Set.univ : Set V).encard := by rw [Set.union_compl_self]

private lemma card_indepSet_lt_half_of_isPerfectMatching [Fintype V] {G : SimpleGraph V}
    {M : G.Subgraph} (hM : M.IsPerfectMatching) {x y : V} (hxy : M.Adj x y)
    {S : Finset V} (hS : G.IsIndepSet (S : Set V)) (hx : x ∉ S) (hy : y ∉ S) :
    2 * S.card + 2 ≤ Fintype.card V := by
  classical
  let f : V → V := matchingPartner hM
  have hfinv : Function.Involutive f := matchingPartner_involutive hM
  have hfx : f x = y := (matchingPartner_eq_of_adj hM hxy).symm
  have hfy : f y = x := by rw [← hfx, hfinv x]
  have hdisj1 : Disjoint S (S.image f) := by
    rw [Finset.disjoint_left]
    intro u hu hfu
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hfu
    have hadj : G.Adj v (f v) := M.adj_sub (matchingPartner_adj hM v)
    exact hS hv hu hadj.ne hadj
  have hdisj2 : Disjoint S ({x, y} : Finset V) := by
    rw [Finset.disjoint_left]
    intro u hu hxy'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxy'
    rcases hxy' with rfl | rfl
    · exact hx hu
    · exact hy hu
  have hdisj3 : Disjoint (S.image f) ({x, y} : Finset V) := by
    rw [Finset.disjoint_left]
    intro u hu hxy'
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxy'
    rcases hxy' with hvx | hvy
    · have : v = y := by rw [← hfx, ← hvx, hfinv v]
      exact hy (this ▸ hv)
    · have : v = x := by rw [← hfy, ← hvy, hfinv v]
      exact hx (this ▸ hv)
  have hcard_union :
      (S ∪ S.image f ∪ ({x, y} : Finset V)).card = 2 * S.card + 2 := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj2, hdisj3⟩),
      Finset.card_union_of_disjoint hdisj1,
      Finset.card_image_of_injective S hfinv.injective,
      Finset.card_pair (M.adj_sub hxy).ne]
    omega
  rw [← hcard_union]
  exact Finset.card_le_univ _

private lemma two_mul_card_eq_of_maximal_isIndepSet [Fintype V] {G : SimpleGraph V}
    (hVWC : IsVeryWellCovered G) {S : Finset V} (hS : Maximal G.IsIndepSet (S : Set V)) :
    2 * S.card = Fintype.card V := by
  have h := ((isVeryWellCovered_iff_forall_maximal_isIndepSet G).mp hVWC).2 hS
  rw [Set.encard_coe_eq_coe_finsetCard, Set.encard_univ, ENat.card_eq_coe_fintype_card] at h
  exact_mod_cast h

private lemma two_mul_card_le_of_isIndepSet [Fintype V] {G : SimpleGraph V}
    (hVWC : IsVeryWellCovered G) {S : Finset V} (hS : G.IsIndepSet (S : Set V)) :
    2 * S.card ≤ Fintype.card V := by
  classical
  obtain ⟨M, hSM, hMmax⟩ := exists_subset_maximal_isIndepSet hS
  have hMeq := two_mul_card_eq_of_maximal_isIndepSet hVWC
    (by simpa using hMmax : Maximal G.IsIndepSet (M.toFinset : Set V))
  have hle : S.card ≤ M.toFinset.card :=
    Finset.card_le_card fun v hv ↦ Set.mem_toFinset.mpr (hSM hv)
  omega

private lemma matchingHasPropertyP_of_isVeryWellCovered [Finite V] {G : SimpleGraph V}
    (hVWC : IsVeryWellCovered G) {M : G.Subgraph} (hM : M.IsPerfectMatching) :
    MatchingHasPropertyP G M := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rw [matchingHasPropertyP_def]
  refine ⟨hM, fun x y hxy ↦ ?_⟩
  rw [hasPropertyP_iff]
  refine ⟨M.adj_sub hxy, fun a b hax hyb ↦ ?_⟩
  have hab_ne : a ≠ b := by
    rintro rfl
    have hind : G.IsIndepSet ({a} : Set V) := by simp [SimpleGraph.IsIndepSet]
    obtain ⟨S, haS, hSmax⟩ := exists_subset_maximal_isIndepSet hind
    have ha : a ∈ S.toFinset := Set.mem_toFinset.mpr (haS rfl)
    have hxS : x ∉ S.toFinset := fun hx ↦
      hSmax.1 (Set.mem_toFinset.mp ha) (Set.mem_toFinset.mp hx) hax.ne hax
    have hyS : y ∉ S.toFinset := fun hy ↦
      hSmax.1 (Set.mem_toFinset.mp hy) (Set.mem_toFinset.mp ha) hyb.ne hyb
    have hlt := card_indepSet_lt_half_of_isPerfectMatching hM hxy
      (by simpa using hSmax.1) hxS hyS
    have heq := two_mul_card_eq_of_maximal_isIndepSet hVWC
      (S := S.toFinset) (by simpa using hSmax)
    omega
  refine ⟨hab_ne, ?_⟩
  by_contra hnab
  have hind : G.IsIndepSet ({a, b} : Set V) := by
    intro u hu v hv huv hadj
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact huv rfl
    · exact hnab hadj
    · exact hnab hadj.symm
    · exact huv rfl
  obtain ⟨S, habS, hSmax⟩ := exists_subset_maximal_isIndepSet hind
  have ha : a ∈ S.toFinset := Set.mem_toFinset.mpr (habS (Or.inl rfl))
  have hb : b ∈ S.toFinset := Set.mem_toFinset.mpr (habS (Or.inr rfl))
  have hxS : x ∉ S.toFinset := fun hx ↦
    hSmax.1 (Set.mem_toFinset.mp ha) (Set.mem_toFinset.mp hx) hax.ne hax
  have hyS : y ∉ S.toFinset := fun hy ↦
    hSmax.1 (Set.mem_toFinset.mp hy) (Set.mem_toFinset.mp hb) hyb.ne hyb
  have hlt := card_indepSet_lt_half_of_isPerfectMatching hM hxy
    (by simpa using hSmax.1) hxS hyS
  have heq := two_mul_card_eq_of_maximal_isIndepSet hVWC
    (S := S.toFinset) (by simpa using hSmax)
  omega

private lemma hall_condition_of_isVeryWellCovered [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hVWC : IsVeryWellCovered G) {I : Finset V}
    (hI : Maximal G.IsIndepSet (I : Set V)) :
    ∀ S : Finset V, S ⊆ I → S.card ≤ (S.biUnion fun v ↦ Finset.univ.filter (G.Adj v)).card := by
  classical
  have hiso : ∀ v : V, ∃ w : V, G.Adj v w :=
    (SimpleGraph.hasNoIsolatedVertices_def G).mp ((isVeryWellCovered_def G).mp hVWC).1
  intro S
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    intro hSI
    by_cases hSempty : S = ∅
    · subst hSempty; simp only [Finset.card_empty] at hn; subst hn; simp
    have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSempty
    let N : Finset V → Finset V := fun A ↦ A.biUnion fun v ↦ Finset.univ.filter (G.Adj v)
    let T : Finset V := N S
    have hTIc : Disjoint T I := by
      rw [Finset.disjoint_left]
      intro w hwT hwI
      obtain ⟨v, hvS, hvw⟩ := Finset.mem_biUnion.mp hwT
      have hadj : G.Adj v w := (Finset.mem_filter.mp hvw).2
      exact hI.1 (hSI hvS) hwI hadj.ne hadj
    have hTne : T.Nonempty := by
      obtain ⟨v₀, hv₀⟩ := hSne
      obtain ⟨w₀, hw₀⟩ := hiso v₀
      exact ⟨w₀, Finset.mem_biUnion.mpr ⟨v₀, hv₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw₀⟩⟩⟩
    let indSub : Finset (Finset V) :=
      T.powerset.filter fun U ↦ G.IsIndepSet (U : Set V)
    have hindSub_ne : indSub.Nonempty :=
      ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by simp⟩⟩
    obtain ⟨U, hUmem, hUmax⟩ := indSub.exists_max_image Finset.card hindSub_ne
    obtain ⟨hUT_p, hUind⟩ := Finset.mem_filter.mp hUmem
    have hUT : U ⊆ T := Finset.mem_powerset.mp hUT_p
    have hUne : U.Nonempty := by
      obtain ⟨t₀, ht₀⟩ := hTne
      have hsing : ({t₀} : Finset V) ∈ indSub := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr ht₀),
          ?_⟩
        simp
      have h1 : 1 ≤ U.card := by simpa using hUmax {t₀} hsing
      exact Finset.card_pos.mp (by omega)
    have hUdom : ∀ t ∈ T, t ∉ U → ∃ u ∈ U, G.Adj t u := by
      intro t htT htU
      by_contra hno
      push Not at hno
      have hins_ind : G.IsIndepSet ((insert t U : Finset V) : Set V) := by
        intro a ha b hb hab hadj
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · exact hab rfl
        · exact hno b hb hadj
        · exact hno a ha hadj.symm
        · exact hUind ha hb hab hadj
      have hins_mem : insert t U ∈ indSub :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset htT hUT), hins_ind⟩
      have hle := hUmax (insert t U) hins_mem
      rw [Finset.card_insert_of_notMem htU] at hle
      omega
    let S' : Finset V := S.filter fun v ↦ ∀ u ∈ U, ¬ G.Adj v u
    have hS'S : S' ⊆ S := Finset.filter_subset _ _
    have hS'lt : S'.card < S.card := by
      obtain ⟨u₀, hu₀⟩ := hUne
      obtain ⟨v₀, hv₀S, hv₀u₀⟩ := Finset.mem_biUnion.mp (hUT hu₀)
      have hadj : G.Adj v₀ u₀ := (Finset.mem_filter.mp hv₀u₀).2
      have hv₀not : v₀ ∉ S' := fun h ↦ (Finset.mem_filter.mp h).2 u₀ hu₀ hadj
      exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hS'S, fun heq ↦
        hv₀not (heq ▸ hv₀S)⟩)
    have hdisjUS' : Disjoint U S' :=
      hTIc.mono hUT (hS'S.trans hSI)
    have hUS'ind : G.IsIndepSet ((U ∪ S' : Finset V) : Set V) := by
      intro a ha b hb hab hadj
      simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at ha hb
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact hUind ha hb hab hadj
      · exact (Finset.mem_filter.mp hb).2 a ha hadj.symm
      · exact (Finset.mem_filter.mp ha).2 b hb hadj
      · exact hI.1 (hSI (hS'S ha)) (hSI (hS'S hb)) hab hadj
    obtain ⟨Mset, hUS'M, hMmax⟩ := exists_subset_maximal_isIndepSet hUS'ind
    let M : Finset V := Mset.toFinset
    have hMsub : U ∪ S' ⊆ M := fun v hv ↦ Set.mem_toFinset.mpr (hUS'M hv)
    have hMind : G.IsIndepSet (M : Set V) := by simpa [M] using hMmax.1
    have hMk : 2 * M.card = Fintype.card V :=
      two_mul_card_eq_of_maximal_isIndepSet hVWC (by simpa [M] using hMmax)
    let W : Finset V := M \ (U ∪ S')
    have hWcard : U.card + S'.card + W.card = M.card := by
      have h1 : W.card + (U ∪ S').card = M.card := Finset.card_sdiff_add_card_eq_card hMsub
      rw [Finset.card_union_of_disjoint hdisjUS'] at h1
      omega
    have hdisjWS : Disjoint W S := by
      rw [Finset.disjoint_left]
      intro v hvW hvS
      obtain ⟨hvM, hvnot⟩ := Finset.mem_sdiff.mp hvW
      have hvS' : v ∈ S' := Finset.mem_filter.mpr ⟨hvS, fun u hu hadj ↦
        hMind hvM (hMsub (Finset.mem_union_left _ hu)) hadj.ne hadj⟩
      exact hvnot (Finset.mem_union_right _ hvS')
    have hdisjWT : Disjoint W T := by
      rw [Finset.disjoint_left]
      intro t htW htT
      obtain ⟨htM, htnot⟩ := Finset.mem_sdiff.mp htW
      have htU : t ∉ U := fun h ↦ htnot (Finset.mem_union_left _ h)
      obtain ⟨u, huU, htu⟩ := hUdom t htT htU
      exact hMind htM (hMsub (Finset.mem_union_left _ huU)) htu.ne htu
    have hWSind : G.IsIndepSet ((W ∪ S : Finset V) : Set V) := by
      intro a ha b hb hab hadj
      simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at ha hb
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact hMind (Finset.mem_sdiff.mp ha).1 (Finset.mem_sdiff.mp hb).1 hab hadj
      · have haT : a ∈ T := Finset.mem_biUnion.mpr
          ⟨b, hb, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.symm⟩⟩
        exact Finset.disjoint_left.mp hdisjWT ha haT
      · have hbT : b ∈ T := Finset.mem_biUnion.mpr
          ⟨a, ha, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩⟩
        exact Finset.disjoint_left.mp hdisjWT hb hbT
      · exact hI.1 (hSI ha) (hSI hb) hab hadj
    have hWSle : 2 * (W ∪ S).card ≤ Fintype.card V := two_mul_card_le_of_isIndepSet hVWC hWSind
    rw [Finset.card_union_of_disjoint hdisjWS] at hWSle
    have hSle : S.card ≤ U.card + S'.card := by omega
    have hNS'sub : N S' ⊆ T \ U := by
      intro w hw
      obtain ⟨v, hvS', hvw⟩ := Finset.mem_biUnion.mp hw
      have hadj : G.Adj v w := (Finset.mem_filter.mp hvw).2
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨v, hS'S hvS', hvw⟩, fun hwU ↦ ?_⟩
      exact (Finset.mem_filter.mp hvS').2 w hwU hadj
    have hih : S'.card ≤ (N S').card := ih S'.card (by omega) S' rfl (hS'S.trans hSI)
    have hTU : (N S').card ≤ T.card - U.card := by
      have hle := Finset.card_le_card hNS'sub
      rwa [Finset.card_sdiff_of_subset hUT] at hle
    have hUleT : U.card ≤ T.card := Finset.card_le_card hUT
    change n ≤ T.card
    omega

private lemma exists_isPerfectMatching_of_isVeryWellCovered [Finite V] {G : SimpleGraph V}
    (hVWC : IsVeryWellCovered G) :
    ∃ M : G.Subgraph, M.IsPerfectMatching := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨Iset, _, hImax⟩ := exists_subset_maximal_isIndepSet
    (by simp [SimpleGraph.IsIndepSet] : G.IsIndepSet ∅)
  let I : Finset V := Iset.toFinset
  have hI : Maximal G.IsIndepSet (I : Set V) := by simpa [I] using hImax
  have hIcard : 2 * I.card = Fintype.card V := two_mul_card_eq_of_maximal_isIndepSet hVWC hI
  let t : {v : V // v ∈ (I : Set V)} → Finset {w : V // w ∈ (I : Set V)ᶜ} := fun v ↦
    Finset.univ.filter fun w ↦ G.Adj v.1 w.1
  have hhall : ∀ s : Finset {v : V // v ∈ (I : Set V)}, s.card ≤ (s.biUnion t).card := by
    intro s
    let S : Finset V := s.map (Function.Embedding.subtype _)
    have hSI : S ⊆ I := fun v hv ↦ by
      obtain ⟨⟨v', hv'⟩, _, rfl⟩ := Finset.mem_map.mp hv
      exact hv'
    have hN : S.card ≤ (S.biUnion fun v ↦ Finset.univ.filter (G.Adj v)).card :=
      hall_condition_of_isVeryWellCovered hVWC hI S hSI
    have hcardS : S.card = s.card := Finset.card_map _
    have hcardU :
        (S.biUnion fun v ↦ Finset.univ.filter (G.Adj v)).card = (s.biUnion t).card := by
      have hmap :
          (s.biUnion t).map (Function.Embedding.subtype _) =
            S.biUnion fun v ↦ Finset.univ.filter (G.Adj v) := by
        ext w
        simp only [Finset.mem_map, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
          true_and, Function.Embedding.coe_subtype, Subtype.exists, S, t]
        constructor
        · rintro ⟨w', _, ⟨v, hv, hvs, hvw⟩, rfl⟩
          exact ⟨v, ⟨v, hv, hvs, rfl⟩, hvw⟩
        · rintro ⟨v, ⟨v', hv', hv's, rfl⟩, hvw⟩
          have hwI : w ∉ (I : Set V) := fun hw ↦ hI.1 hv' hw hvw.ne hvw
          exact ⟨w, hwI, ⟨v', hv', hv's, hvw⟩, rfl⟩
      rw [← hmap, Finset.card_map]
    omega
  obtain ⟨f, hfinj, hfmem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hhall
  have hcard_eq :
      Fintype.card {v : V // v ∈ (I : Set V)} = Fintype.card {w : V // w ∈ (I : Set V)ᶜ} := by
    have h1 : Fintype.card {v : V // v ∈ (I : Set V)} = I.card := by simp
    have h2 : Fintype.card {w : V // w ∈ (I : Set V)ᶜ} = Fintype.card V - I.card := by
      simp [Set.mem_compl_iff, Fintype.card_subtype_compl]
    omega
  have hfbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, hcard_eq⟩
  let e : {v : V // v ∈ (I : Set V)} ≃ {w : V // w ∈ (I : Set V)ᶜ} := Equiv.ofBijective f hfbij
  have hadj : ∀ v : {v : V // v ∈ (I : Set V)}, G.Adj v.1 (e v).1 := fun v ↦
    (Finset.mem_filter.mp (hfmem v)).2
  obtain ⟨M, hMverts, hMmatch⟩ :=
    SimpleGraph.Subgraph.IsMatching.exists_of_disjoint_sets_of_equiv disjoint_compl_right e hadj
  refine ⟨M, hMmatch, fun v ↦ ?_⟩
  rw [hMverts, Set.union_compl_self]
  exact Set.mem_univ v

/-- Favaron–Staples characterization: a finite graph is very well-covered iff it admits a perfect
matching satisfying Property `P` (both sides imply `G.HasNoIsolatedVertices`). -/
theorem isVeryWellCovered_iff_exists_matchingHasPropertyP [Finite V] (G : SimpleGraph V) :
    IsVeryWellCovered G ↔ ∃ M : G.Subgraph, MatchingHasPropertyP G M := by
  constructor
  · intro hVWC
    obtain ⟨M, hM⟩ := exists_isPerfectMatching_of_isVeryWellCovered hVWC
    exact ⟨M, matchingHasPropertyP_of_isVeryWellCovered hVWC hM⟩
  · rintro ⟨M, hM⟩
    exact hM.isVeryWellCovered

/-- Ravindra–Staples characterization: a finite bipartite graph without isolated vertices is
well-covered iff it admits a perfect matching satisfying Property `P`. -/
theorem isWellCovered_iff_exists_matchingHasPropertyP_of_bipartite [Finite V] (G : SimpleGraph V)
    (hbip : G.Colorable 2) (hiso : G.HasNoIsolatedVertices) :
    IsWellCovered G ↔ ∃ M : G.Subgraph, MatchingHasPropertyP G M := by
  constructor
  · intro hwc
    rw [isWellCovered_def] at hwc
    obtain ⟨c⟩ := hbip
    let A : Set V := c.colorClass 0
    let B : Set V := c.colorClass 1
    have hAB : B = Aᶜ := by
      ext v
      simp only [A, B, Set.mem_compl_iff, SimpleGraph.Coloring.colorClass, Set.mem_ofPred_eq]
      generalize c v = cv
      fin_cases cv <;> simp
    have hAmax : Maximal G.IsIndepSet A := by
      refine ⟨c.isIndepSet_colorClass 0, fun S hS hAS v hvS ↦ ?_⟩
      by_contra hvA
      obtain ⟨w, hvw⟩ := (SimpleGraph.hasNoIsolatedVertices_def G).mp hiso v
      have hcw : c w = 0 := by
        have hne : c v ≠ c w := c.valid hvw
        have hv1 : c v = 1 := by
          have : v ∈ B := by rwa [hAB]
          exact this
        generalize hcw_eq : c w = cw
        fin_cases cw
        · rfl
        · exact absurd (hv1.trans hcw_eq.symm) hne
      exact hS hvS (hAS hcw) hvw.ne hvw
    have hBmax : Maximal G.IsIndepSet B := by
      refine ⟨c.isIndepSet_colorClass 1, fun S hS hBS v hvS ↦ ?_⟩
      by_contra hvB
      obtain ⟨w, hvw⟩ := (SimpleGraph.hasNoIsolatedVertices_def G).mp hiso v
      have hcw : c w = 1 := by
        have hne : c v ≠ c w := c.valid hvw
        have hv0 : c v = 0 := by
          have : v ∈ A := by
            rw [hAB] at hvB
            exact not_not.mp hvB
          exact this
        generalize hcw_eq : c w = cw
        fin_cases cw
        · exact absurd (hv0.trans hcw_eq.symm) hne
        · rfl
      exact hS hvS (hBS hcw) hvw.ne hvw
    have hAmin : G.IsMinimalVertexCover A := by
      rw [isMinimalVertexCover_iff_maximal_isIndepSet_compl, ← hAB]
      exact hBmax
    have hBmin : G.IsMinimalVertexCover B := by
      rw [isMinimalVertexCover_iff_maximal_isIndepSet_compl, hAB, compl_compl]
      exact hAmax
    have hAeqB : A.encard = B.encard := hwc hAmin hBmin
    have h2A : 2 * A.encard = (Set.univ : Set V).encard := by
      calc 2 * A.encard
          = A.encard + A.encard := two_mul _
        _ = A.encard + Aᶜ.encard := by rw [hAeqB, hAB]
        _ = (A ∪ Aᶜ).encard := (Set.encard_union_eq disjoint_compl_right).symm
        _ = (Set.univ : Set V).encard := by rw [Set.union_compl_self]
    have hVWC : IsVeryWellCovered G :=
      (isVeryWellCovered_def G).mpr ⟨hiso, fun C hC ↦ by rw [hwc hC hAmin, h2A]⟩
    exact (isVeryWellCovered_iff_exists_matchingHasPropertyP G).mp hVWC
  · rintro ⟨M, hM⟩
    exact hM.isVeryWellCovered.isWellCovered

private lemma hasPropertyP_iff_no_indep_two_cover (G : SimpleGraph V) {x y : V}
    (hxy : G.Adj x y) :
    HasPropertyP G x y ↔
      ∀ S : Set V, G.IsIndepSet S → S ⊆ ({x, y} : Set V)ᶜ → S.encard ≤ 2 →
        ¬ ({x, y} : Set V) ⊆ ⋃ s ∈ S, G.neighborSet s := by
  rw [hasPropertyP_iff]
  constructor
  · intro hP S hSind _ _ hcov
    have hx : x ∈ ⋃ s ∈ S, G.neighborSet s := hcov (Or.inl rfl)
    have hy : y ∈ ⋃ s ∈ S, G.neighborSet s := hcov (Or.inr rfl)
    obtain ⟨a, haS, hax⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨b, hbS, hby⟩ := Set.mem_iUnion₂.mp hy
    have hax' : G.Adj a x := (G.mem_neighborSet a x).mp hax
    have hby' : G.Adj b y := (G.mem_neighborSet b y).mp hby
    obtain ⟨hne, hab⟩ := hP.2 hax' hby'.symm
    exact hSind haS hbS hne hab
  · intro hcond
    refine ⟨hxy, fun a b hax hyb ↦ ?_⟩
    by_cases hay : a = y
    · subst hay; exact ⟨hyb.ne, hyb⟩
    by_cases hbx : b = x
    · subst hbx; exact ⟨hax.ne, hax⟩
    have hab_ne : a ≠ b := by
      rintro rfl
      refine hcond {a} (by simp [SimpleGraph.IsIndepSet]) ?_ (by simp) ?_
      · intro u hu
        simp only [Set.mem_singleton_iff] at hu
        subst hu
        simp [hax.ne, hay]
      · intro u hu
        rcases hu with rfl | rfl
        · exact Set.mem_iUnion₂.mpr ⟨a, rfl, hax⟩
        · exact Set.mem_iUnion₂.mpr ⟨a, rfl, hyb.symm⟩
    refine ⟨hab_ne, ?_⟩
    by_contra hnab
    have hind : G.IsIndepSet ({a, b} : Set V) := by
      intro u hu v hv huv hadj
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact huv rfl
      · exact hnab hadj
      · exact hnab hadj.symm
      · exact huv rfl
    refine hcond {a, b} hind ?_ (Set.encard_pair hab_ne).le ?_
    · intro u hu
      rcases hu with rfl | rfl
      · simp [hax.ne, hay]
      · simp [hbx, hyb.ne.symm]
    · intro u hu
      rcases hu with rfl | rfl
      · exact Set.mem_iUnion₂.mpr ⟨a, Or.inl rfl, hax⟩
      · exact Set.mem_iUnion₂.mpr ⟨b, Or.inr rfl, hyb.symm⟩

/-- Rautenbach–Volkmann characterization (repaired with the omitted independence hypothesis
`G.IsIndepSet S`): a finite graph is very well-covered iff it has a perfect matching `M` with
`2 * G.vertexCoverNum = |V|` such that no independent set `S ⊆ {x, y}ᶜ` of size at most `2`
dominates both endpoints of any matching edge `{x, y} ∈ M` (both sides imply
`G.HasNoIsolatedVertices`). -/
theorem isVeryWellCovered_iff_randerath_vestergaard [Finite V] (G : SimpleGraph V) :
    IsVeryWellCovered G ↔
      ∃ M : G.Subgraph, M.IsPerfectMatching ∧
        2 * G.vertexCoverNum = (Set.univ : Set V).encard ∧
        ∀ ⦃x y : V⦄, M.Adj x y →
          ∀ S : Set V, G.IsIndepSet S → S ⊆ ({x, y} : Set V)ᶜ → S.encard ≤ 2 →
            ¬ ({x, y} : Set V) ⊆ ⋃ s ∈ S, G.neighborSet s := by
  constructor
  · intro hVWC
    obtain ⟨M, hM⟩ := (isVeryWellCovered_iff_exists_matchingHasPropertyP G).mp hVWC
    obtain ⟨hMperf, hMP⟩ := (matchingHasPropertyP_def G M).mp hM
    obtain ⟨W, hWcard, hWcov⟩ := SimpleGraph.vertexCoverNum_exists G
    have hWcovL : (LoopGraph.ofSimpleGraph G).IsVertexCover W :=
      (LoopGraph.isVertexCover_ofSimpleGraph_iff G W).mpr hWcov
    obtain ⟨C, hCW, hCminL⟩ := LoopGraph.exists_subset_isMinimalVertexCover hWcovL
    have hCmin : G.IsMinimalVertexCover C :=
      (LoopGraph.isMinimalVertexCover_ofSimpleGraph_iff G C).mp hCminL
    have hCeq : G.vertexCoverNum = C.encard :=
      le_antisymm hCmin.isVertexCover.vertexCoverNum_le (hWcard ▸ Set.encard_le_encard hCW)
    refine ⟨M, hMperf, ?_, fun x y hxy ↦
      (hasPropertyP_iff_no_indep_two_cover G (M.adj_sub hxy)).mp (hMP hxy)⟩
    rw [hCeq]
    exact ((isVeryWellCovered_def G).mp hVWC).2 hCmin
  · rintro ⟨M, hMperf, _, hcond⟩
    exact MatchingHasPropertyP.isVeryWellCovered
      ((matchingHasPropertyP_def G M).mpr ⟨hMperf, fun x y hxy ↦
        (hasPropertyP_iff_no_indep_two_cover G (M.adj_sub hxy)).mpr (hcond hxy)⟩)

/-- Errata counterexample for the Rautenbach–Volkmann criterion as printed without `G.IsIndepSet S`:
`C_4` has no isolated vertices and is very well-covered, yet for every perfect matching `M` of
`C_4` and every matching edge `{x, y}` of `M`, the complementary pair `S = {x, y}ᶜ` (which is an
edge, hence not independent) satisfies `|S| ≤ 2` and `{x, y} ⊆ N_{C_4}(S)`. -/
theorem not_randerath_vestergaard_without_isIndepSet :
    SimpleGraph.cycleFour.HasNoIsolatedVertices ∧
    IsVeryWellCovered SimpleGraph.cycleFour ∧
    ∀ M : SimpleGraph.cycleFour.Subgraph, M.IsPerfectMatching →
      ∃ x y : Fin 4, M.Adj x y ∧
        ∃ S : Set (Fin 4), S ⊆ ({x, y} : Set (Fin 4))ᶜ ∧ S.encard ≤ 2 ∧
          ({x, y} : Set (Fin 4)) ⊆ ⋃ s ∈ S, SimpleGraph.cycleFour.neighborSet s := by
  let M₀ : SimpleGraph.cycleFour.Subgraph :=
    { verts := Set.univ
      Adj := fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)
      adj_sub := by
        intro u v h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp [SimpleGraph.cycleFour_adj]
      edge_vert := fun _ ↦ Set.mem_univ _
      symm := ⟨fun u v h ↦ by
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩ }
  have hM₀P : MatchingHasPropertyP SimpleGraph.cycleFour M₀ := by
    rw [matchingHasPropertyP_def]
    refine ⟨SimpleGraph.Subgraph.isPerfectMatching_iff.mpr fun v ↦ ?_, fun x y hxy ↦ ?_⟩
    · fin_cases v
      · exact ⟨1, by simp [M₀], fun w hw ↦ by fin_cases w <;> simp_all [M₀]⟩
      · exact ⟨0, by simp [M₀], fun w hw ↦ by fin_cases w <;> simp_all [M₀]⟩
      · exact ⟨3, by simp [M₀], fun w hw ↦ by fin_cases w <;> simp_all [M₀]⟩
      · exact ⟨2, by simp [M₀], fun w hw ↦ by fin_cases w <;> simp_all [M₀]⟩
    · rw [hasPropertyP_iff]
      refine ⟨M₀.adj_sub hxy, fun a b hax hyb ↦ ?_⟩
      fin_cases x <;> fin_cases y <;> fin_cases a <;> fin_cases b <;>
        simp_all [M₀, SimpleGraph.cycleFour_adj]
  have hVWC : IsVeryWellCovered SimpleGraph.cycleFour := hM₀P.isVeryWellCovered
  refine ⟨((isVeryWellCovered_def _).mp hVWC).1, hVWC, fun M hM ↦ ?_⟩
  obtain ⟨y, h0y, _⟩ := SimpleGraph.Subgraph.isPerfectMatching_iff.mp hM 0
  have h0y_adj : SimpleGraph.cycleFour.Adj 0 y := M.adj_sub h0y
  refine ⟨0, y, h0y, ({0, y} : Set (Fin 4))ᶜ, Set.Subset.rfl, ?_, ?_⟩
  · have hcompl : (({0, y} : Set (Fin 4))ᶜ).encard ≤ 2 := by
      have hne : (0 : Fin 4) ≠ y := h0y_adj.ne
      have hsum : ({0, y} : Set (Fin 4)).encard + (({0, y} : Set (Fin 4))ᶜ).encard = 4 := by
        rw [← Set.encard_union_eq disjoint_compl_right, Set.union_compl_self,
          Set.encard_univ, ENat.card_eq_coe_fintype_card]
        norm_num
      have hpair : ({0, y} : Set (Fin 4)).encard = 2 := Set.encard_pair hne
      rw [hpair] at hsum
      have hfin : (({0, y} : Set (Fin 4))ᶜ).encard ≠ ⊤ :=
        (Set.Finite.encard_lt_top (Set.toFinite _)).ne
      lift (({0, y} : Set (Fin 4))ᶜ).encard to ℕ using hfin with m
      have hm : 2 + m = 4 := by exact_mod_cast hsum
      exact_mod_cast (by omega : m ≤ 2)
    exact hcompl
  · fin_cases y
    · simp at h0y_adj
    · intro u hu
      rcases hu with rfl | rfl
      · exact Set.mem_iUnion₂.mpr ⟨3, by simp, by simp [SimpleGraph.cycleFour_adj]⟩
      · exact Set.mem_iUnion₂.mpr ⟨2, by simp, by simp [SimpleGraph.cycleFour_adj]⟩
    · simp [SimpleGraph.cycleFour_adj] at h0y_adj
    · intro u hu
      rcases hu with rfl | rfl
      · exact Set.mem_iUnion₂.mpr ⟨1, by simp, by simp [SimpleGraph.cycleFour_adj]⟩
      · exact Set.mem_iUnion₂.mpr ⟨2, by simp, by simp [SimpleGraph.cycleFour_adj]⟩

/-- Errata counterexample for the misquoted Levit–Mandrescu identity: on `K_2`
(`⊤ : SimpleGraph (Fin 2)`), `K_2` has no isolated vertices and is (very) well-covered, with
`|V| = 2`, `height(K_2) = 1`, `|E| = 1`, and `mat(K_2) = 1`, so `|V| - height ≠ |E| - mat`. -/
theorem not_levit_formula_completeGraph_two :
    let G : SimpleGraph (Fin 2) := ⊤
    G.HasNoIsolatedVertices ∧
    IsWellCovered G ∧
    IsVeryWellCovered G ∧
    Fintype.card (Fin 2) = 2 ∧
    G.vertexCoverNum = 1 ∧
    G.edgeFinset.card = 1 ∧
    G.maxMatchingSize = 1 ∧
    (Fintype.card (Fin 2) : ℕ∞) - G.vertexCoverNum ≠
      (G.edgeFinset.card : ℕ∞) - (G.maxMatchingSize : ℕ∞) := by
  dsimp only
  set G : SimpleGraph (Fin 2) := ⊤
  have hMP : MatchingHasPropertyP G (⊤ : G.Subgraph) := by
    rw [matchingHasPropertyP_def]
    refine ⟨SimpleGraph.Subgraph.isPerfectMatching_iff.mpr fun v ↦ ?_, fun x y hxy ↦ ?_⟩
    · fin_cases v
      · exact ⟨1, by simp [G], fun w hw ↦ by fin_cases w <;> simp_all [G]⟩
      · exact ⟨0, by simp [G], fun w hw ↦ by fin_cases w <;> simp_all [G]⟩
    · rw [hasPropertyP_iff]
      refine ⟨hxy, fun a b hax hyb ↦ ?_⟩
      fin_cases x <;> fin_cases y <;> fin_cases a <;> fin_cases b <;> simp_all [G]
  have hVWC : IsVeryWellCovered G := hMP.isVeryWellCovered
  have hvc : G.vertexCoverNum = 1 := by
    rw [SimpleGraph.vertexCoverNum_top, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    decide
  have hedge : G.edgeFinset.card = 1 := by decide
  have hmat : G.maxMatchingSize = 1 := by
    apply le_antisymm
    · rw [SimpleGraph.maxMatchingSize_le_iff]
      intro M hM
      have hsub : M ⊆ G.edgeFinset := fun e he ↦
        SimpleGraph.mem_edgeFinset.mpr (((SimpleGraph.isMatchingSet_iff G _).mp hM).1 he)
      exact (Finset.card_le_card hsub).trans hedge.le
    · have h1 : G.IsMatchingSet (({s((0 : Fin 2), (1 : Fin 2))} : Finset (Sym2 (Fin 2))) :
          Set (Sym2 (Fin 2))) := by
        rw [Finset.coe_singleton, SimpleGraph.isMatchingSet_singleton_iff]
        simp [G]
      simpa using h1.card_le_maxMatchingSize
  refine ⟨((isVeryWellCovered_def G).mp hVWC).1, hVWC.isWellCovered, hVWC, by simp,
    hvc, hedge, hmat, ?_⟩
  rw [hvc, hedge, hmat, Fintype.card_fin]
  decide

end WellCovered

/-! ### 3. Descent of Property P (Lemma `\label{P descends}`) and Krull Dimension Drop -/

section DescentAndDim

variable {V : Type*}

private lemma cycleGraph_four_disjoint_edges_cross (iu iv ix iy : Fin 4)
    (huv : (SimpleGraph.cycleGraph 4).Adj iu iv) (hxy : (SimpleGraph.cycleGraph 4).Adj ix iy)
    (hux : iu ≠ ix) (huy : iu ≠ iy) (hvx : iv ≠ ix) (hvy : iv ≠ iy) :
    ((SimpleGraph.cycleGraph 4).Adj iu ix ∧ (SimpleGraph.cycleGraph 4).Adj iv iy) ∨
      ((SimpleGraph.cycleGraph 4).Adj iu iy ∧ (SimpleGraph.cycleGraph 4).Adj iv ix) := by
  decide +revert

/-- When `{u, v}` satisfies Property `P` and `{x, y}` is a vertex-disjoint edge of `G`, the four
vertices `{u, v, x, y}` span an induced 4-cycle iff `{u, v}` and `{x, y}` are linked by a pair of
crossing edges `(G.Adj u x ∧ G.Adj v y)` or `(G.Adj u y ∧ G.Adj v x)`. -/
theorem isInducedFourCycleSet_iff_cross_adj_of_hasPropertyP {G : SimpleGraph V} {u v x y : V}
    (huv : HasPropertyP G u v) (hxy : G.Adj x y)
    (hux : u ≠ x) (huy : u ≠ y) (hvx : v ≠ x) (hvy : v ≠ y) :
    IsInducedFourCycleSet G ({u, v, x, y} : Set V) ↔
      (G.Adj u x ∧ G.Adj v y) ∨ (G.Adj u y ∧ G.Adj v x) := by
  constructor
  · rintro ⟨e⟩
    let iu : Fin 4 := e.symm ⟨u, by simp⟩
    let iv : Fin 4 := e.symm ⟨v, by simp⟩
    let ix : Fin 4 := e.symm ⟨x, by simp⟩
    let iy : Fin 4 := e.symm ⟨y, by simp⟩
    have huv_i : (SimpleGraph.cycleGraph 4).Adj iu iv :=
      (e.symm.map_rel_iff).mpr ((hasPropertyP_iff G u v).mp huv).1
    have hxy_i : (SimpleGraph.cycleGraph 4).Adj ix iy := (e.symm.map_rel_iff).mpr hxy
    have hux_i : iu ≠ ix := fun h ↦ hux (congrArg Subtype.val (e.symm.injective h))
    have huy_i : iu ≠ iy := fun h ↦ huy (congrArg Subtype.val (e.symm.injective h))
    have hvx_i : iv ≠ ix := fun h ↦ hvx (congrArg Subtype.val (e.symm.injective h))
    have hvy_i : iv ≠ iy := fun h ↦ hvy (congrArg Subtype.val (e.symm.injective h))
    rcases cycleGraph_four_disjoint_edges_cross iu iv ix iy huv_i hxy_i
        hux_i huy_i hvx_i hvy_i with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨(e.symm.map_rel_iff).mp h1, (e.symm.map_rel_iff).mp h2⟩
    · exact Or.inr ⟨(e.symm.map_rel_iff).mp h1, (e.symm.map_rel_iff).mp h2⟩
  · have huv_adj : G.Adj u v := ((hasPropertyP_iff G u v).mp huv).1
    rintro (⟨hux_a, hvy_a⟩ | ⟨huy_a, hvx_a⟩)
    · have hcyc : IsInducedFourCycle G x u v y :=
        (hasPropertyP_iff_induced_four_cycle G huv_adj).mp huv
          x y hux_a.symm hvx.symm hvy_a huy.symm
      have hset : ({x, u, v, y} : Set V) = {u, v, x, y} := by
        ext z
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp
      exact hset ▸ hcyc.isInducedFourCycleSet
    · have hcyc : IsInducedFourCycle G y u v x :=
        (hasPropertyP_iff_induced_four_cycle G huv_adj).mp huv
          y x huy_a.symm hvy.symm hvx_a hux.symm
      have hset : ({y, u, v, x} : Set V) = {u, v, x, y} := by
        ext z
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp
      exact hset ▸ hcyc.isInducedFourCycleSet

/-- Descent of Property `P` to `G_e`: if `{u, v}` has Property `P` in `G`, `u, v, x, y` are
distinct from the contracted edge endpoints, and `{u, v, x, y}` does not span an induced 4-cycle
in `G.base`, then `{u, v}` still has Property `P` in `G.contractEdge x y`. -/
theorem LoopGraph.HasPropertyP.contractEdge {G : LoopGraph V} {u v x y : V}
    (huv : G.HasPropertyP u v) (hux : u ≠ x) (huy : u ≠ y) (hvx : v ≠ x) (hvy : v ≠ y)
    (hnot4 : ¬ IsInducedFourCycleSet G.base ({u, v, x, y} : Set V)) :
    (G.contractEdge x y).HasPropertyP ⟨u, huy⟩ ⟨v, hvy⟩ := by
  have ⟨_, hu_nl, hv_nl, _⟩ := (LoopGraph.hasPropertyP_iff G u v).mp huv
  have huv_base : Papers.arxiv_2412_10335.HasPropertyP G.base u v :=
    ((LoopGraph.hasPropertyP_iff_base G u v).mp huv).2.2
  have huv_b := (Papers.arxiv_2412_10335.hasPropertyP_iff G.base u v).mp huv_base
  rw [LoopGraph.hasPropertyP_iff_base, Papers.arxiv_2412_10335.hasPropertyP_iff]
  refine ⟨?_, ?_, ?_, fun a b hau hvb ↦ ?_⟩
  · simp [hu_nl, hux]
  · simp [hv_nl, hvx]
  · exact (LoopGraph.contractEdge_base_adj_iff G x y ⟨u, huy⟩ ⟨v, hvy⟩).mpr
      ⟨huv.ne, Or.inl huv.base_adj⟩
  · rw [LoopGraph.contractEdge_base_adj_iff] at hau hvb
    have hau' : G.base.Adj a.1 u ∨ (a.1 = x ∧ G.base.Adj y u) := by
      rcases hau.2 with h | ⟨rfl, h⟩ | ⟨hux', _⟩
      · exact Or.inl h
      · exact Or.inr ⟨rfl, h.symm⟩
      · exact absurd hux' hux
    have hvb' : G.base.Adj v b.1 ∨ (b.1 = x ∧ G.base.Adj v y) := by
      rcases hvb.2 with h | ⟨hvx', _⟩ | ⟨rfl, h⟩
      · exact Or.inl h
      · exact absurd hvx' hvx
      · exact Or.inr ⟨rfl, h⟩
    rw [LoopGraph.contractEdge_base_adj_iff]
    rcases hau' with hau1 | ⟨hax, hyu⟩ <;> rcases hvb' with hvb1 | ⟨hbx, hvy1⟩
    · obtain ⟨hne, hab⟩ := huv_b.2 hau1 hvb1
      exact ⟨fun h ↦ hne (congrArg Subtype.val h), hne, Or.inl hab⟩
    · obtain ⟨_, hay⟩ := huv_b.2 hau1 hvy1
      have hne : a.1 ≠ b.1 := by
        intro heq
        rw [hbx] at heq
        have hxu : G.base.Adj x u := heq ▸ hau1
        have hxy : G.base.Adj x y := (huv_b.2 hxu hvy1).2
        exact hnot4 ((isInducedFourCycleSet_iff_cross_adj_of_hasPropertyP
          huv_base hxy hux huy hvx hvy).mpr (Or.inl ⟨hxu.symm, hvy1⟩))
      exact ⟨fun h ↦ hne (congrArg Subtype.val h), hne, Or.inr (Or.inr ⟨hbx, hay⟩)⟩
    · obtain ⟨_, hyb⟩ := huv_b.2 hyu hvb1
      have hne : a.1 ≠ b.1 := by
        intro heq
        rw [hax] at heq
        have hvx' : G.base.Adj v x := heq ▸ hvb1
        have hxy : G.base.Adj x y := (huv_b.2 hyu hvx').2.symm
        exact hnot4 ((isInducedFourCycleSet_iff_cross_adj_of_hasPropertyP
          huv_base hxy hux huy hvx hvy).mpr (Or.inr ⟨hyu.symm, hvx'⟩))
      exact ⟨fun h ↦ hne (congrArg Subtype.val h), hne, Or.inr (Or.inl ⟨hax, hyb.symm⟩)⟩
    · exact absurd rfl (huv_b.2 hyu hvy1).1

/-- Descent of Property `P` to `G^e`: under the same hypotheses, `{u, v}` also has Property `P`
in the partially polarized graph `G.polarizeEdge x y`. -/
theorem LoopGraph.HasPropertyP.polarizeEdge {G : LoopGraph V} {u v x y : V}
    (huv : G.HasPropertyP u v) (hux : u ≠ x) (huy : u ≠ y) (hvx : v ≠ x) (hvy : v ≠ y)
    (hnot4 : ¬ IsInducedFourCycleSet G.base ({u, v, x, y} : Set V)) :
    (G.polarizeEdge x y).HasPropertyP u v := by
  have ⟨_, hu_nl, hv_nl, _⟩ := (LoopGraph.hasPropertyP_iff G u v).mp huv
  have hc := huv.contractEdge hux huy hvx hvy hnot4
  have hc_base :
      Papers.arxiv_2412_10335.HasPropertyP (G.contractEdge x y).base ⟨u, huy⟩ ⟨v, hvy⟩ :=
    ((LoopGraph.hasPropertyP_iff_base _ _ _).mp hc).2.2
  have hc_b := (Papers.arxiv_2412_10335.hasPropertyP_iff _ _ _).mp hc_base
  rw [LoopGraph.hasPropertyP_iff_base, Papers.arxiv_2412_10335.hasPropertyP_iff]
  refine ⟨fun h ↦ hu_nl ((LoopGraph.mem_polarizeEdge_loops_iff G x y u).mp h).1,
    fun h ↦ hv_nl ((LoopGraph.mem_polarizeEdge_loops_iff G x y v).mp h).1,
    (LoopGraph.polarizeEdge_base_adj_iff G x y u v).mpr
      ⟨huv.ne, Or.inl ⟨huy, hvy, Or.inl huv.base_adj⟩⟩, fun a b hau hvb ↦ ?_⟩
  rw [LoopGraph.polarizeEdge_base_adj_iff] at hau hvb
  have hay : a ≠ y := by
    rcases hau.2 with ⟨ha, _, _⟩ | ⟨_, h⟩ | ⟨_, h⟩
    · exact ha
    · exact absurd h huy
    · exact absurd h hux
  have hby : b ≠ y := by
    rcases hvb.2 with ⟨_, hb, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact hb
    · exact absurd h hvx
    · exact absurd h hvy
  have hau_c : (G.contractEdge x y).base.Adj ⟨a, hay⟩ ⟨u, huy⟩ := by
    rw [LoopGraph.contractEdge_base_adj_iff]
    rcases hau.2 with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
    · exact ⟨hau.1, h⟩
    · exact absurd h huy
    · exact absurd h hux
  have hvb_c : (G.contractEdge x y).base.Adj ⟨v, hvy⟩ ⟨b, hby⟩ := by
    rw [LoopGraph.contractEdge_base_adj_iff]
    rcases hvb.2 with ⟨_, _, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact ⟨hvb.1, h⟩
    · exact absurd h hvx
    · exact absurd h hvy
  obtain ⟨hne_c, hab_c⟩ := hc_b.2 hau_c hvb_c
  rw [LoopGraph.contractEdge_base_adj_iff] at hab_c
  rw [LoopGraph.polarizeEdge_base_adj_iff]
  refine ⟨fun h ↦ hne_c (Subtype.ext h), hab_c.1, Or.inl ⟨hay, hby, hab_c.2⟩⟩

/-- Contracting an edge `{x, y}` with Property `P` decreases the combinatorial Krull dimension
`krullDimNat` by exactly `1`. -/
theorem LoopGraph.krullDimNat_contractEdge_of_hasPropertyP [Finite V] {G : LoopGraph V} {x y : V}
    (hxy : G.HasPropertyP x y) :
    (G.contractEdge x y).krullDimNat + 1 = G.krullDimNat := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have ⟨hxy_adj, hx_nl, hy_nl, _⟩ := (LoopGraph.hasPropertyP_iff G x y).mp hxy
  have hxy_b := (Papers.arxiv_2412_10335.hasPropertyP_iff G.base x y).mp
    ((LoopGraph.hasPropertyP_iff_base G x y).mp hxy).2.2
  rw [LoopGraph.krullDimNat_def, LoopGraph.krullDimNat_def]
  let H : SimpleGraph (G.loopsᶜ : Set V) := G.base.induce G.loopsᶜ
  let H' : SimpleGraph ((G.contractEdge x y).loopsᶜ : Set {v : V // v ≠ y}) :=
    (G.contractEdge x y).base.induce (G.contractEdge x y).loopsᶜ
  change H'.indepNum + 1 = H.indepNum
  have hxA : x ∈ G.loopsᶜ := hx_nl
  have hyA : y ∈ G.loopsᶜ := hy_nl
  have hxy_base : G.base.Adj x y := hxy.base_adj
  apply le_antisymm
  · obtain ⟨S, hSind, hScard⟩ := H'.exists_isNIndepSet_indepNum
    let liftEmb : ((G.contractEdge x y).loopsᶜ : Set {v : V // v ≠ y}) ↪ (G.loopsᶜ : Set V) :=
      ⟨fun u ↦ ⟨u.1.1, fun hl ↦
        u.2 ((LoopGraph.mem_contractEdge_loops_iff G x y u.1).mpr (Or.inl hl))⟩,
        fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun z : (G.loopsᶜ : Set V) ↦ z.1) h))⟩
    let S' : Finset (G.loopsᶜ : Set V) := S.map liftEmb
    have hS'card : S'.card = H'.indepNum := by rw [Finset.card_map, hScard]
    have hS'ind : H.IsIndepSet (S' : Set (G.loopsᶜ : Set V)) := by
      intro a ha b hb hab hadj
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp ha)
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hb)
      have huv_ne : u ≠ v := fun h ↦ hab (by simp [h])
      have huv_val : u.1.1 ≠ v.1.1 := fun h ↦ huv_ne (Subtype.ext (Subtype.ext h))
      exact hSind hu hv huv_ne
        ((LoopGraph.contractEdge_base_adj_iff G x y u.1 v.1).mpr ⟨huv_val, Or.inl hadj⟩)
    have hx_not : (⟨x, hxA⟩ : (G.loopsᶜ : Set V)) ∉ S' := by
      intro hmem
      obtain ⟨u, _, hu⟩ := Finset.mem_map.mp hmem
      have hux : u.1.1 = x := congrArg Subtype.val hu
      exact u.2 ((LoopGraph.mem_contractEdge_loops_iff G x y u.1).mpr
        (Or.inr ⟨hux, Or.inl hxy_adj⟩))
    have hy_not : (⟨y, hyA⟩ : (G.loopsᶜ : Set V)) ∉ S' := by
      intro hmem
      obtain ⟨u, _, hu⟩ := Finset.mem_map.mp hmem
      exact u.1.2 (congrArg Subtype.val hu)
    by_cases hax : ∃ a ∈ S', H.Adj a ⟨x, hxA⟩
    · obtain ⟨a, haS', hax_adj⟩ := hax
      have hny : ∀ b ∈ S', ¬ H.Adj ⟨y, hyA⟩ b := by
        intro b hbS' hyb_adj
        obtain ⟨hne, hab⟩ := hxy_b.2 hax_adj hyb_adj
        exact hS'ind haS' hbS' (fun h ↦ hne (congrArg Subtype.val h)) hab
      have hins : H.IsIndepSet ((insert ⟨y, hyA⟩ S' : Finset (G.loopsᶜ : Set V)) :
          Set (G.loopsᶜ : Set V)) := by
        intro u hu v hv huv hadj
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hu hv
        rcases hu with rfl | hu <;> rcases hv with rfl | hv
        · exact huv rfl
        · exact hny v hv hadj
        · exact hny u hu hadj.symm
        · exact hS'ind hu hv huv hadj
      have hle := hins.card_le_indepNum
      rw [Finset.card_insert_of_notMem hy_not, hS'card] at hle
      exact hle
    · push Not at hax
      have hins : H.IsIndepSet ((insert ⟨x, hxA⟩ S' : Finset (G.loopsᶜ : Set V)) :
          Set (G.loopsᶜ : Set V)) := by
        intro u hu v hv huv hadj
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hu hv
        rcases hu with rfl | hu <;> rcases hv with rfl | hv
        · exact huv rfl
        · exact hax v hv hadj.symm
        · exact hax u hu hadj
        · exact hS'ind hu hv huv hadj
      have hle := hins.card_le_indepNum
      rw [Finset.card_insert_of_notMem hx_not, hS'card] at hle
      exact hle
  · obtain ⟨S, hSind, hScard⟩ := H.exists_isNIndepSet_indepNum
    let S₀ : Finset (G.loopsᶜ : Set V) := S.filter fun v ↦ v.1 ≠ x ∧ v.1 ≠ y
    have hnot_both : ¬ ((⟨x, hxA⟩ : (G.loopsᶜ : Set V)) ∈ S ∧
        (⟨y, hyA⟩ : (G.loopsᶜ : Set V)) ∈ S) := by
      rintro ⟨hxS, hyS⟩
      exact hSind hxS hyS (fun h ↦ hxy.ne (congrArg Subtype.val h)) hxy_base
    have hSsub : S.card ≤ S₀.card + 1 := by
      have hdiff : S \ S₀ ⊆ ({⟨x, hxA⟩, ⟨y, hyA⟩} : Finset (G.loopsᶜ : Set V)) := by
        intro v hv
        obtain ⟨hvS, hvnot⟩ := Finset.mem_sdiff.mp hv
        simp only [S₀, Finset.mem_filter, hvS, true_and, not_and_or, not_not] at hvnot
        rcases hvnot with h | h
        · exact Finset.mem_insert.mpr (Or.inl (Subtype.ext h))
        · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Subtype.ext h)))
      have hdiff_le : (S \ S₀).card ≤ 1 := by
        by_contra hgt
        push Not at hgt
        have hpair : ({⟨x, hxA⟩, ⟨y, hyA⟩} : Finset (G.loopsᶜ : Set V)).card = 2 :=
          Finset.card_pair (fun h ↦ hxy.ne (congrArg Subtype.val h))
        have heq : S \ S₀ = {⟨x, hxA⟩, ⟨y, hyA⟩} :=
          Finset.eq_of_subset_of_card_le hdiff (by omega)
        have hxS : (⟨x, hxA⟩ : (G.loopsᶜ : Set V)) ∈ S :=
          (Finset.mem_sdiff.mp (heq ▸ Finset.mem_insert_self _ _)).1
        have hyS : (⟨y, hyA⟩ : (G.loopsᶜ : Set V)) ∈ S :=
          (Finset.mem_sdiff.mp (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).1
        exact hnot_both ⟨hxS, hyS⟩
      have hsum : (S \ S₀).card + S₀.card = S.card :=
        Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
      omega
    let S' : Finset ((G.contractEdge x y).loopsᶜ : Set {v : V // v ≠ y}) :=
      S₀.attach.map
        ⟨fun u ↦
          let hu := (Finset.mem_filter.mp u.2).2
          ⟨⟨u.1.1, hu.2⟩, fun hl ↦ by
            rcases (LoopGraph.mem_contractEdge_loops_iff G x y _).mp hl with hl | ⟨hux, _⟩
            · exact u.1.2 hl
            · exact hu.1 hux⟩,
          fun u₁ u₂ h ↦ Subtype.ext (Subtype.ext (congrArg (fun z ↦ z.1.1) h))⟩
    have hS'card : S'.card = S₀.card := by simp [S']
    have hS'ind :
        H'.IsIndepSet (S' : Set ((G.contractEdge x y).loopsᶜ : Set {v : V // v ≠ y})) := by
      intro a ha b hb hab hadj
      obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp ha)
      obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hb)
      have hu := Finset.mem_filter.mp u.2
      have hv := Finset.mem_filter.mp v.2
      have hbase : G.base.Adj u.1.1 v.1.1 := by
        rcases ((LoopGraph.contractEdge_base_adj_iff G x y _ _).mp hadj).2 with
          h | ⟨hux, _⟩ | ⟨hvx, _⟩
        · exact h
        · exact absurd hux hu.2.1
        · exact absurd hvx hv.2.1
      exact hSind hu.1 hv.1 (fun h ↦ hab (by rw [Subtype.ext h])) hbase
    have hle := hS'ind.card_le_indepNum
    omega

/-- Any finite graph with loops containing an edge with Property `P` has `1 ≤ G.krullDimNat`. -/
theorem LoopGraph.one_le_krullDimNat_of_hasPropertyP [Finite V] {G : LoopGraph V} {x y : V}
    (hxy : G.HasPropertyP x y) :
    1 ≤ G.krullDimNat := by
  have h := LoopGraph.krullDimNat_contractEdge_of_hasPropertyP hxy
  omega

/-- Partially polarizing an edge `{x, y}` with Property `P` preserves `krullDimNat`. -/
theorem LoopGraph.krullDimNat_polarizeEdge_of_hasPropertyP [Finite V] {G : LoopGraph V} {x y : V}
    (hxy : G.HasPropertyP x y) :
    (G.polarizeEdge x y).krullDimNat = G.krullDimNat := by
  have ⟨hxy_adj, hx_nl, hy_nl, _⟩ := (LoopGraph.hasPropertyP_iff G x y).mp hxy
  have hleaf : (G.polarizeEdge x y).IsLeaf y := G.isLeaf_polarizeEdge_right hxy.ne
  have hadj : (G.polarizeEdge x y).base.Adj x y :=
    (LoopGraph.polarizeEdge_base_adj_iff G x y x y).mpr ⟨hxy.ne, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  have hx : x ∉ (G.polarizeEdge x y).loops := fun h ↦
    hx_nl ((LoopGraph.mem_polarizeEdge_loops_iff G x y x).mp h).1
  have hP' : (G.polarizeEdge x y).HasPropertyP x y :=
    LoopGraph.hasPropertyP_of_isLeaf hleaf hadj hx
  have h1 := LoopGraph.krullDimNat_contractEdge_of_hasPropertyP hP'
  have h2 := LoopGraph.krullDimNat_contractEdge_of_hasPropertyP hxy
  rw [G.contractEdge_polarizeEdge hxy.ne hxy_adj hy_nl] at h1
  omega

end DescentAndDim

end Papers.arxiv_2412_10335
