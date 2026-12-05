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

public import PaperLib.Combinatorics.FrameworkGlobalRigidity.CircuitCleavage
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Data.List.TFAE
public import Mathlib.RingTheory.Regular.RegularSequence
public import Papers.arxiv_2412_10335.AssociatedPrimes
public import Papers.arxiv_2412_10335.Defs
public import Papers.arxiv_2412_10335.WellCovered

import TauCeti.RingTheory.MvPolynomial.Noetherian

/-!
# Regular Edges, Property P with Loops, and Linear Binomial Regular Elements

This module formalizes the characterization of regular edges via Property $P$ for simple graphs
and graphs potentially with loops, together with the classification of linear binomial regular
elements, following Brennan and Morey, *Regular Edges, Matchings and Hilbert Series*
(`arXiv:2412.10335`, DOI `10.1007/s10801-025-01495-3`).

## Main results

- **Regular edges of simple graphs**:
  - `not_triangle_of_isRegularEdge`: a regular edge lies in no triangle.
  - `induced_four_cycle_of_isRegularEdge`, `isInducedFourCycleSet_of_isRegularEdge`, and
    `adj_of_isRegularEdge_of_adj`: distinct neighbors of endpoints of a
    regular edge close to an induced $4$-cycle.
  - `isRegularEdge_iff_hasPropertyP`: an edge of a finite simple graph is
    regular iff it satisfies Property $P$.
  - `isRegularEdge_iff_isLeaf_of_leaf_adj`: an edge sharing a vertex with a
    leaf edge is regular iff its other endpoint is also a leaf (using `SimpleGraph.IsLeaf`).
  - `isLeaf_starGraph_some`, `isRegularEdge_starGraph`, `polarizeEdge_starGraph_eq_self`,
    `not_isWeaklyRegular_pair_starGraph`, `not_isRegular_pair_starGraph`, and
    `not_isRegularEdge_contractEdge_starGraph`: the star graph example on Mathlib's
    `SimpleGraph.starGraph (none : Option (Fin t))` showing that intersecting regular edges do not
    form a regular sequence of length $2$.
- **Property $P$ and graphs with loops**:
  - `LoopGraph.not_mem_loops_of_isRegularEdge` (valid part of `\label{regular-no-loop}`): neither
    endpoint of a regular edge carries a loop.
  - `LoopGraph.not_triangle_of_isRegularEdge`: a regular edge lies
    in no triangle.
  - `LoopGraph.induced_four_cycle_of_isRegularEdge` and `LoopGraph.adj_of_isRegularEdge_of_adj`
    (sharp repair of `\label{no-3-path-loops}`).
  - `LoopGraph.isRegularEdge_iff_hasPropertyP` (sharp repair of `\label{good=P loops}`): for a
    finite graph potentially with loops, an edge is regular iff it satisfies Property $P$, without
    any extra restriction on looped neighbors.
  - `LoopGraph.isRegularEdge_iff_isLeaf_and_not_loop`: leaf-edge
    criterion for graphs potentially with loops.
  - `loopFourCycle` and `loopFourCycle_counterexample`: a $4$-cycle with two adjacent looped
    vertices refuting the extra loop-neighbor restrictions stated in `\label{regular-no-loop}`,
    and `\label{good=P loops}`.
- **Linear binomial regular elements**:
  - `linear_binomial_regular_tfae`: seven-way characterization of
    when $x + y$ and $x - y$ are regular elements on $R / I(G)$, via `SimpleGraph.addEdge`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2412_10335

open MvPolynomial

/-! ### 1. Regular Edges of Simple Graphs -/

section SimpleRegularEdges

private lemma exists_subset_isMinimalVertexCover_simple {V : Type*} [Finite V]
    {G : SimpleGraph V} {W : Set V} (hW : G.IsVertexCover W) :
    ∃ C : Set V, C ⊆ W ∧ G.IsMinimalVertexCover C := by
  have hW' : (LoopGraph.ofSimpleGraph G).IsVertexCover W :=
    (LoopGraph.isVertexCover_ofSimpleGraph_iff G W).mpr hW
  obtain ⟨C, hCW, hCmin⟩ := LoopGraph.exists_subset_isMinimalVertexCover hW'
  exact ⟨C, hCW, (LoopGraph.isMinimalVertexCover_ofSimpleGraph_iff G C).mp hCmin⟩

/-- For a finite simple graph `G` over a field `k`, an edge `{x, y}` is regular iff `G.Adj x y`
and no minimal vertex cover of `G` contains both `x` and `y`. -/
theorem isRegularEdge_iff_forall_isMinimalVertexCover {V : Type*} (k : Type*) [Finite V] [Field k]
    (G : SimpleGraph V) (x y : V) :
    IsRegularEdge k G x y ↔
      G.Adj x y ∧ ∀ C : Set V, G.IsMinimalVertexCover C → ¬ (x ∈ C ∧ y ∈ C) := by
  rw [isRegularEdge_iff]
  refine and_congr_right fun _ ↦ ⟨fun h C hC ↦ ?_, fun h P hP ↦ ?_⟩
  · have hmem : MvPolynomial.coordVarIdeal k C ∈
        associatedPrimes (MvPolynomial V k) (G.EdgeRing k) :=
      (SimpleGraph.mem_associatedPrimes_edgeRing_iff G _).mpr ⟨C, hC, rfl⟩
    exact (mul_X_mem_coordVarIdeal_sq_iff (R := k)).not.mp (h _ hmem)
  · obtain ⟨C, hC, rfl⟩ := (SimpleGraph.mem_associatedPrimes_edgeRing_iff G P).mp hP
    exact (mul_X_mem_coordVarIdeal_sq_iff (R := k)).not.mpr (h C hC)

/-- Lemma `\label{no-triangle}`: a regular edge `{x, y}` of a finite simple graph `G` is not
contained in any triangle of `G`. -/
theorem not_triangle_of_isRegularEdge {V k : Type*} [Finite V] [Field k]
    {G : SimpleGraph V} {x y b : V} (hreg : IsRegularEdge k G x y) :
    ¬ (G.Adj x b ∧ G.Adj y b) := by
  rintro ⟨hxb, hyb⟩
  have hW : G.IsVertexCover ({b} : Set V)ᶜ := by
    intro u v huv
    by_cases hub : u = b
    · subst hub
      exact Or.inr fun hvb ↦ huv.ne hvb.symm
    · exact Or.inl hub
  obtain ⟨Q, hQW, hQmin⟩ := exists_subset_isMinimalVertexCover_simple hW
  have hbQ : b ∉ Q := fun hb ↦ hQW hb rfl
  have hxQ : x ∈ Q := (hQmin.isVertexCover hxb).resolve_right hbQ
  have hyQ : y ∈ Q := (hQmin.isVertexCover hyb).resolve_right hbQ
  exact ((isRegularEdge_iff_forall_isMinimalVertexCover k G x y).mp hreg).2 Q hQmin ⟨hxQ, hyQ⟩

/-- Lemma `\label{no-3-path}`: if `{x, y}` is a regular edge of a finite simple graph `G`, then
for any `a ∈ N_G(x) \ {y}` and `b ∈ N_G(y) \ {x}`, the vertices `a, x, y, b` form an induced
4-cycle in `G`. -/
theorem induced_four_cycle_of_isRegularEdge {V k : Type*} [Finite V] [Field k]
    {G : SimpleGraph V} {x y a b : V} (hreg : IsRegularEdge k G x y)
    (ha : a ∈ G.neighborSet x \ {y}) (hb : b ∈ G.neighborSet y \ {x}) :
    IsInducedFourCycle G a x y b := by
  have hxy : G.Adj x y := ((isRegularEdge_iff k G x y).mp hreg).1
  have hax : G.Adj a x := ha.1.symm
  have hay : a ≠ y := ha.2
  have hyb : G.Adj y b := hb.1
  have hbx : b ≠ x := hb.2
  have hab_ne : a ≠ b := by
    rintro rfl
    exact not_triangle_of_isRegularEdge hreg ⟨hax.symm, hyb⟩
  have hnay : ¬ G.Adj a y := fun h ↦
    not_triangle_of_isRegularEdge hreg ⟨hax.symm, h.symm⟩
  have hnxb : ¬ G.Adj x b := fun h ↦
    not_triangle_of_isRegularEdge hreg ⟨h, hyb⟩
  have hab : G.Adj a b := by
    by_contra hnab
    have hW : G.IsVertexCover ({a, b} : Set V)ᶜ := by
      intro u v huv
      by_cases hu : u ∈ ({a, b} : Set V)
      · refine Or.inr fun hv ↦ ?_
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact huv.ne rfl
        · exact hnab huv
        · exact hnab huv.symm
        · exact huv.ne rfl
      · exact Or.inl hu
    obtain ⟨Q, hQW, hQmin⟩ := exists_subset_isMinimalVertexCover_simple hW
    have haQ : a ∉ Q := fun ha' ↦ hQW ha' (Set.mem_insert a {b})
    have hbQ : b ∉ Q := fun hb' ↦ hQW hb' (Set.mem_insert_of_mem a (Set.mem_singleton b))
    have hxQ : x ∈ Q := (hQmin.isVertexCover hax.symm).resolve_right haQ
    have hyQ : y ∈ Q := (hQmin.isVertexCover hyb).resolve_right hbQ
    exact ((isRegularEdge_iff_forall_isMinimalVertexCover k G x y).mp hreg).2 Q hQmin ⟨hxQ, hyQ⟩
  exact (isInducedFourCycle_iff G a x y b).mpr
    ⟨hax.ne, hay, hab_ne, hxy.ne, hbx.symm, hyb.ne, hax, hxy, hyb, hab.symm, hnay, hnxb⟩

/-- Graph-isomorphism form of Lemma `\label{no-3-path}`: for any `a ∈ N_G(x) \ {y}` and
`b ∈ N_G(y) \ {x}`, the induced subgraph on `{a, x, y, b}` is isomorphic to `cycleGraph 4`. -/
theorem isInducedFourCycleSet_of_isRegularEdge {V k : Type*} [Finite V] [Field k]
    {G : SimpleGraph V} {x y a b : V} (hreg : IsRegularEdge k G x y)
    (ha : a ∈ G.neighborSet x \ {y}) (hb : b ∈ G.neighborSet y \ {x}) :
    IsInducedFourCycleSet G ({a, x, y, b} : Set V) :=
  (induced_four_cycle_of_isRegularEdge hreg ha hb).isInducedFourCycleSet

/-- Consequence of Lemma `\label{no-3-path}`: if `{x, y}` is a regular edge of a finite simple
graph `G`, and `a ∈ N_G(x)`, `b ∈ N_G(y)`, then `a ≠ b` and `G.Adj a b`. -/
theorem adj_of_isRegularEdge_of_adj {V k : Type*} [Finite V] [Field k]
    {G : SimpleGraph V} {x y a b : V} (hreg : IsRegularEdge k G x y)
    (hax : G.Adj a x) (hyb : G.Adj y b) :
    a ≠ b ∧ G.Adj a b := by
  by_cases hay : a = y
  · subst hay
    exact ⟨hyb.ne, hyb⟩
  · by_cases hbx : b = x
    · subst hbx
      exact ⟨hax.ne, hax⟩
    · have hcyc := induced_four_cycle_of_isRegularEdge hreg ⟨hax.symm, hay⟩ ⟨hyb, hbx⟩
      rw [isInducedFourCycle_iff] at hcyc
      exact ⟨hcyc.2.2.1, hcyc.2.2.2.2.2.2.2.2.2.1.symm⟩

/-- Theorem `\label{good=P}`: for a finite simple graph `G` over a field `k`, an edge `{x, y}` is
regular iff it satisfies Property `P`. -/
theorem isRegularEdge_iff_hasPropertyP {V : Type*} (k : Type*) [Finite V] [Field k]
    (G : SimpleGraph V) (x y : V) :
    IsRegularEdge k G x y ↔ HasPropertyP G x y := by
  constructor
  · intro hreg
    have hxy : G.Adj x y := ((isRegularEdge_iff k G x y).mp hreg).1
    rw [hasPropertyP_iff_induced_four_cycle G hxy]
    intro a b hax hay hyb hbx
    exact induced_four_cycle_of_isRegularEdge hreg ⟨hax.symm, hay⟩ ⟨hyb, hbx⟩
  · intro hP
    rw [hasPropertyP_iff] at hP
    rw [isRegularEdge_iff_forall_isMinimalVertexCover k G x y]
    refine ⟨hP.1, fun Q hQmin ⟨hxQ, hyQ⟩ ↦ ?_⟩
    have hQcov : G.IsVertexCover Q := hQmin.isVertexCover
    obtain ⟨a, haQ, hxa⟩ :=
      (isMinimalVertexCover_iff_forall_exists_adj_notMem hQcov).mp hQmin x hxQ
    obtain ⟨b, hbQ, hyb⟩ :=
      (isMinimalVertexCover_iff_forall_exists_adj_notMem hQcov).mp hQmin y hyQ
    have hab : G.Adj a b := (hP.2 hxa.symm hyb).2
    exact (hQcov hab).elim haQ hbQ

/-- Corollary `\label{leaf-cond}`: if `{x, y}` is an edge of a finite simple graph `G` with `y` a
leaf, then an edge `{x, z}` is regular iff `z` is a leaf. -/
theorem isRegularEdge_iff_isLeaf_of_leaf_adj {V : Type*} (k : Type*) [Finite V] [Field k]
    {G : SimpleGraph V} {x y z : V} (hxy : G.Adj x y) (hy : G.IsLeaf y) (hxz : G.Adj x z) :
    IsRegularEdge k G x z ↔ G.IsLeaf z := by
  rw [isRegularEdge_iff_hasPropertyP k G x z, hasPropertyP_iff, SimpleGraph.isLeaf_iff]
  rw [SimpleGraph.isLeaf_iff] at hy
  constructor
  · rintro ⟨_, hP⟩
    refine ⟨x, hxz.symm, fun w hzw ↦ ?_⟩
    have hyw : G.Adj y w := (hP hxy.symm hzw).2
    exact hy.unique hyw hxy.symm
  · intro hz
    refine ⟨hxz, fun a b hax hzb ↦ ?_⟩
    have hbx : b = x := hz.unique hzb hxz.symm
    subst hbx
    exact ⟨hax.ne, hax⟩

end SimpleRegularEdges

/-! ### 2. Star Graph Example -/

section StarGraphExample

/-- Every outer vertex `some i` of `SimpleGraph.starGraph (none : Option (Fin t))` is a leaf. -/
theorem isLeaf_starGraph_some (t : ℕ) (i : Fin t) :
    (SimpleGraph.starGraph (none : Option (Fin t))).IsLeaf (some i) := by
  rw [SimpleGraph.isLeaf_iff]
  refine ⟨none, by simp, fun w hw ↦ ?_⟩
  cases w with
  | none => rfl
  | some j => simp at hw

/-- Every edge `{none, some i}` of `SimpleGraph.starGraph (none : Option (Fin t))` is a regular
edge. -/
theorem isRegularEdge_starGraph (k : Type*) [Field k] (t : ℕ) (i : Fin t) :
    IsRegularEdge k (SimpleGraph.starGraph (none : Option (Fin t))) none (some i) := by
  rw [isRegularEdge_iff_hasPropertyP k, hasPropertyP_iff]
  refine ⟨by simp, fun a b ha hb ↦ ?_⟩
  cases b with
  | none => exact ⟨ha.ne, ha⟩
  | some j => simp at hb

/-- Polarizing the contracted edge `{none, some i}` of
`SimpleGraph.starGraph (none : Option (Fin t))` recovers the same star graph (corresponding to
`J^{pol} = I` in the star graph example). -/
theorem polarizeEdge_starGraph_eq_self (t : ℕ) (i : Fin t) :
    (LoopGraph.ofSimpleGraph (SimpleGraph.starGraph (none : Option (Fin t)))).polarizeEdge
        none (some i) =
      LoopGraph.ofSimpleGraph (SimpleGraph.starGraph (none : Option (Fin t))) := by
  ext a b
  · simp only [LoopGraph.polarizeEdge_base_adj_iff, LoopGraph.base_ofSimpleGraph,
      SimpleGraph.starGraph_adj]
    cases a <;> cases b <;> simp <;> tauto
  · simp

private lemma loopGraph_edgeRingVar_ne_zero {V R : Type*} [CommRing R] [Nontrivial R]
    (G : LoopGraph V) (v : V) : G.edgeRingVar R v ≠ 0 := by
  classical
  intro h0
  rw [LoopGraph.edgeRingVar_def, LoopGraph.edgeRingMk_def] at h0
  have hv : (X v : MvPolynomial V R) ∈ G.edgeIdeal R := Ideal.Quotient.eq_zero_iff_mem.mp h0
  rw [G.mem_edgeIdeal_iff R] at hv
  have hsupp : Finsupp.single v 1 ∈ (X v : MvPolynomial V R).support := by
    rw [mem_support_iff, MvPolynomial.coeff_X]
    simp
  rcases hv _ hsupp with ⟨a, b, hab, ha, hb⟩ | ⟨w, _, hw2⟩
  · have hav : a = v := by by_contra hne; rw [Finsupp.single_eq_of_ne hne] at ha; omega
    have hbv : b = v := by by_contra hne; rw [Finsupp.single_eq_of_ne hne] at hb; omega
    exact hab.ne (hav.trans hbv.symm)
  · by_cases hwv : w = v
    · subst hwv; simp at hw2
    · rw [Finsupp.single_eq_of_ne hwv] at hw2; omega

/-- No pair of linear edge sums `[x + y_i, x + y_j]` of
`SimpleGraph.starGraph (none : Option (Fin t))` forms a weakly regular sequence on its edge ring.
-/
theorem not_isWeaklyRegular_pair_starGraph (k : Type*) [Field k] {t : ℕ} (i j : Fin t) :
    let G := SimpleGraph.starGraph (none : Option (Fin t))
    ¬ RingTheory.Sequence.IsWeaklyRegular (G.EdgeRing k)
      [G.edgeRingVar k none + G.edgeRingVar k (some i),
       G.edgeRingVar k none + G.edgeRingVar k (some j)] := by
  intro G hreg
  let A := G.EdgeRing k
  let x : A := G.edgeRingVar k none
  let yi : A := G.edgeRingVar k (some i)
  let yj : A := G.edgeRingVar k (some j)
  have hsmul0 : IsSMulRegular
      (A ⧸ (Ideal.ofList ([x + yi, x + yj].take 1) • (⊤ : Submodule A A))) (x + yj) :=
    hreg.regular_mod_prev 1 (by simp)
  have hI : (Ideal.ofList ([x + yi, x + yj].take 1) • (⊤ : Submodule A A)) =
      Ideal.span {x + yi} := by
    simp [smul_eq_mul]
  rw [hI] at hsmul0
  have hxy_zero : ∀ m : Fin t, G.edgeRingVar k none * G.edgeRingVar k (some m) = 0 := fun m ↦ by
    rw [SimpleGraph.edgeRingVar_def, SimpleGraph.edgeRingVar_def, ← map_mul,
      SimpleGraph.edgeRingMk_def]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (G.mul_X_mem_edgeIdeal_of_adj k (by simp [G]))
  have hmul_eq : (x + yj) * x = (x + yi) * x := by
    have h1 : yj * x = 0 := by rw [mul_comm]; exact hxy_zero j
    have h2 : yi * x = 0 := by rw [mul_comm]; exact hxy_zero i
    rw [add_mul, add_mul, h1, h2]
  have hq0 : (x + yj) • Ideal.Quotient.mk (Ideal.span {x + yi}) x =
      (x + yj) • (0 : A ⧸ Ideal.span {x + yi}) := by
    rw [smul_zero]
    change Ideal.Quotient.mk (Ideal.span {x + yi}) ((x + yj) * x) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, hmul_eq, mul_comm]
    exact Ideal.mul_mem_left _ x (Ideal.subset_span (Set.mem_singleton _))
  have hx_mem : x ∈ Ideal.span {x + yi} := Ideal.Quotient.eq_zero_iff_mem.mp (hsmul0 hq0)
  obtain ⟨a, ha_eq⟩ := Ideal.mem_span_singleton.mp hx_mem
  let LG := LoopGraph.ofSimpleGraph G
  let e : LG.EdgeRing k ≃ₐ[k] A :=
    Ideal.quotientEquivAlgOfEq k (LoopGraph.edgeIdeal_ofSimpleGraph k G)
  have hev : ∀ v : Option (Fin t), e (LG.edgeRingVar k v) = G.edgeRingVar k v := fun v ↦ by
    rw [LoopGraph.edgeRingVar_def, LoopGraph.edgeRingMk_def, SimpleGraph.edgeRingVar_def,
      SimpleGraph.edgeRingMk_def]
    exact Ideal.quotientEquivAlgOfEq_mk k (LoopGraph.edgeIdeal_ofSimpleGraph k G) (X v)
  have hlx_eq : (LG.edgeRingVar k none + LG.edgeRingVar k (some i)) * e.symm a =
      LG.edgeRingVar k none := by
    apply e.injective
    rw [map_mul, map_add, hev, hev, AlgEquiv.apply_symm_apply]
    exact ha_eq.symm
  have hlx_span : LG.edgeRingVar k none ∈
      Ideal.span {LG.edgeRingVar k none + LG.edgeRingVar k (some i)} :=
    Ideal.mem_span_singleton.mpr ⟨e.symm a, hlx_eq.symm⟩
  have hmk0 : Ideal.Quotient.mk
      (Ideal.span {LG.edgeRingVar k none + LG.edgeRingVar k (some i)})
      (LG.edgeRingVar k none) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hlx_span
  have hne : (none : Option (Fin t)) ≠ some i := by simp
  have hadj : LG.Adj none (some i) := by simp [LG, G]
  have hvar0 : (LG.contractEdge none (some i)).edgeRingVar k ⟨none, hne⟩ = 0 := by
    rw [← LG.quotientContractEdgeEquiv_mk_var_of_ne k hne hadj hne, hmk0, map_zero]
  exact loopGraph_edgeRingVar_ne_zero (LG.contractEdge none (some i)) ⟨none, hne⟩ hvar0

/-- No pair of linear edge sums `[x + y_i, x + y_j]` of
`SimpleGraph.starGraph (none : Option (Fin t))` forms a regular sequence on its edge ring. -/
theorem not_isRegular_pair_starGraph (k : Type*) [Field k] {t : ℕ} (i j : Fin t) :
    let G := SimpleGraph.starGraph (none : Option (Fin t))
    ¬ RingTheory.Sequence.IsRegular (G.EdgeRing k)
      [G.edgeRingVar k none + G.edgeRingVar k (some i),
       G.edgeRingVar k none + G.edgeRingVar k (some j)] :=
  fun h ↦ not_isWeaklyRegular_pair_starGraph k i j h.toIsWeaklyRegular

end StarGraphExample

/-! ### 3. Property P and Graphs with Loops -/

section LoopRegularEdges

/-- First part of Lemma `\label{regular-no-loop}`: if `{x, y}` is a regular edge of a finite graph
`G` potentially with loops, then neither `x` nor `y` carries a loop. -/
theorem LoopGraph.not_mem_loops_of_isRegularEdge {V k : Type*} [Finite V] [Field k]
    {G : LoopGraph V} {x y : V} (hreg : G.IsRegularEdge k x y) :
    x ∉ G.loops ∧ y ∉ G.loops := by
  have hleft : ∀ {u v : V}, G.IsRegularEdge k u v → u ∉ G.loops := by
    intro u v huv hu
    have hsing : G.base.IsIndepSet ({u} : Set V) := by simp [SimpleGraph.IsIndepSet]
    obtain ⟨S, huS_sub, hSmax⟩ := exists_maximalIndepSet_superset hsing
    have huS : u ∈ S := huS_sub rfl
    let Q : Set V := (S ∩ G.loops) ∪ {w : V | ∃ s ∈ S, G.base.Adj w s}
    have hQ : MvPolynomial.coordVarIdeal k Q ∈
        associatedPrimes (MvPolynomial V k) (G.EdgeRing k) :=
      G.coordVarIdeal_mem_associatedPrimes_of_maximalIndepSet k hSmax
    have huQ : u ∈ Q := Or.inl ⟨huS, hu⟩
    have hvQ : v ∈ Q := by
      rcases ((G.adj_iff u v).mp ((G.isRegularEdge_iff k u v).mp huv).1) with hbase | ⟨rfl, _⟩
      · exact Or.inr ⟨u, huS, hbase.symm⟩
      · exact huQ
    exact ((G.isRegularEdge_iff_forall_coordVarIdeal k u v).mp huv).2 Q hQ ⟨huQ, hvQ⟩
  exact ⟨hleft hreg, hleft ((G.isRegularEdge_comm k x y).mp hreg)⟩

/-- Endpoints of a regular edge of a finite graph potentially with loops are distinct. -/
theorem LoopGraph.IsRegularEdge.ne {V k : Type*} [Finite V] [Field k]
    {G : LoopGraph V} {x y : V} (hreg : G.IsRegularEdge k x y) : x ≠ y := by
  rintro rfl
  have hx := (G.not_mem_loops_of_isRegularEdge hreg).1
  exact hx ((G.adj_self_iff x).mp ((G.isRegularEdge_iff k x x).mp hreg).1)

/-- Every regular edge of a finite graph potentially with loops is a non-loop edge of `G.base`. -/
theorem LoopGraph.IsRegularEdge.base_adj {V k : Type*} [Finite V] [Field k]
    {G : LoopGraph V} {x y : V} (hreg : G.IsRegularEdge k x y) : G.base.Adj x y :=
  (G.adj_iff_base_adj_of_ne hreg.ne).mp ((G.isRegularEdge_iff k x y).mp hreg).1

/-- After contracting `{none, some i}` in `SimpleGraph.starGraph (none : Option (Fin t))`, the
central vertex acquires a loop, so no remaining edge `{none, some j}` (`j ≠ i`) is regular in the
contracted graph. -/
theorem not_isRegularEdge_contractEdge_starGraph (k : Type*) [Field k] {t : ℕ} {i j : Fin t}
    (hij : i ≠ j) :
    let G := SimpleGraph.starGraph (none : Option (Fin t))
    ¬ ((LoopGraph.ofSimpleGraph G).contractEdge none (some i)).IsRegularEdge k
      ⟨none, by simp⟩ ⟨some j, by simp [hij.symm]⟩ := by
  intro G hreg
  have hloop : (⟨none, by simp⟩ : {v : Option (Fin t) // v ≠ some i}) ∈
      ((LoopGraph.ofSimpleGraph G).contractEdge none (some i)).loops :=
    LoopGraph.mem_contractEdge_loops_self _ (by simp) (by simp [G])
  exact (LoopGraph.not_mem_loops_of_isRegularEdge hreg).1 hloop

/-- Lemma `\label{no-triangle-loops}`: a regular edge `{x, y}` of a finite graph `G` potentially
with loops is not contained in any triangle of `G`. -/
theorem LoopGraph.not_triangle_of_isRegularEdge {V k : Type*} [Finite V] [Field k]
    {G : LoopGraph V} {x y b : V} (hreg : G.IsRegularEdge k x y) :
    ¬ (G.base.Adj x b ∧ G.base.Adj y b) := by
  rintro ⟨hxb, hyb⟩
  have hsing : G.base.IsIndepSet ({b} : Set V) := by simp [SimpleGraph.IsIndepSet]
  obtain ⟨S, hbS_sub, hSmax⟩ := exists_maximalIndepSet_superset hsing
  have hbS : b ∈ S := hbS_sub rfl
  let Q : Set V := (S ∩ G.loops) ∪ {w : V | ∃ s ∈ S, G.base.Adj w s}
  have hQ : MvPolynomial.coordVarIdeal k Q ∈
      associatedPrimes (MvPolynomial V k) (G.EdgeRing k) :=
    G.coordVarIdeal_mem_associatedPrimes_of_maximalIndepSet k hSmax
  exact ((G.isRegularEdge_iff_forall_coordVarIdeal k x y).mp hreg).2 Q hQ
    ⟨Or.inr ⟨b, hbS, hxb⟩, Or.inr ⟨b, hbS, hyb⟩⟩

/-- Sharp repair of Lemma `\label{no-3-path-loops}`: if `{x, y}` is a regular edge of a finite
graph `G` potentially with loops, then for any `a ∈ N_G(x) \ {y}` and `b ∈ N_G(y) \ {x}`, the
vertices `a, x, y, b` form an induced 4-cycle in `G.base` (both `a` and `b` may carry loops; see
`loopFourCycle_counterexample`). -/
theorem LoopGraph.induced_four_cycle_of_isRegularEdge {V k : Type*} [Finite V] [Field k]
    {G : LoopGraph V} {x y a b : V} (hreg : G.IsRegularEdge k x y)
    (ha : a ∈ G.neighborSet x \ {y}) (hb : b ∈ G.neighborSet y \ {x}) :
    G.IsInducedFourCycleBase a x y b := by
  obtain ⟨hx_loop, hy_loop⟩ := G.not_mem_loops_of_isRegularEdge hreg
  have hxy_b : G.base.Adj x y := hreg.base_adj
  have hax_b : G.base.Adj a x := by
    rcases (G.adj_iff a x).mp (G.mem_neighborSet.mp ha.1) with h | ⟨rfl, hl⟩
    · exact h
    · exact absurd hl hx_loop
  have hyb_b : G.base.Adj y b := by
    rcases (G.adj_iff b y).mp (G.mem_neighborSet.mp hb.1) with h | ⟨rfl, hl⟩
    · exact h.symm
    · exact absurd hl hy_loop
  have hay : a ≠ y := ha.2
  have hbx : b ≠ x := hb.2
  have hab_ne : a ≠ b := by
    rintro rfl
    exact G.not_triangle_of_isRegularEdge hreg ⟨hax_b.symm, hyb_b⟩
  have hnay : ¬ G.base.Adj a y := fun h ↦
    G.not_triangle_of_isRegularEdge hreg ⟨hax_b.symm, h.symm⟩
  have hnxb : ¬ G.base.Adj x b := fun h ↦
    G.not_triangle_of_isRegularEdge hreg ⟨h, hyb_b⟩
  have hab_b : G.base.Adj a b := by
    by_contra hnab
    have hind : G.base.IsIndepSet ({a, b} : Set V) := by
      intro u hu v hv huv hadj
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact huv rfl
      · exact hnab hadj
      · exact hnab hadj.symm
      · exact huv rfl
    obtain ⟨S, habS, hSmax⟩ := exists_maximalIndepSet_superset hind
    have haS : a ∈ S := habS (Set.mem_insert a {b})
    have hbS : b ∈ S := habS (Set.mem_insert_of_mem a (Set.mem_singleton b))
    let Q : Set V := (S ∩ G.loops) ∪ {w : V | ∃ s ∈ S, G.base.Adj w s}
    have hQ : MvPolynomial.coordVarIdeal k Q ∈
        associatedPrimes (MvPolynomial V k) (G.EdgeRing k) :=
      G.coordVarIdeal_mem_associatedPrimes_of_maximalIndepSet k hSmax
    exact ((G.isRegularEdge_iff_forall_coordVarIdeal k x y).mp hreg).2 Q hQ
      ⟨Or.inr ⟨a, haS, hax_b.symm⟩, Or.inr ⟨b, hbS, hyb_b⟩⟩
  rw [G.isInducedFourCycleBase_iff, isInducedFourCycle_iff]
  exact ⟨hax_b.ne, hay, hab_ne, hxy_b.ne, hbx.symm, hyb_b.ne,
    hax_b, hxy_b, hyb_b, hab_b.symm, hnay, hnxb⟩

/-- Consequence of Lemma `\label{no-3-path-loops}`: if `{x, y}` is a regular edge of a finite graph
`G` potentially with loops, and `G.Adj a x`, `G.Adj y b`, then `a ≠ b` and `G.Adj a b`. -/
theorem LoopGraph.adj_of_isRegularEdge_of_adj {V k : Type*} [Finite V] [Field k]
    {G : LoopGraph V} {x y a b : V} (hreg : G.IsRegularEdge k x y)
    (hax : G.Adj a x) (hyb : G.Adj y b) :
    a ≠ b ∧ G.Adj a b := by
  obtain ⟨hx_loop, hy_loop⟩ := G.not_mem_loops_of_isRegularEdge hreg
  have hax_b : G.base.Adj a x := by
    rcases (G.adj_iff a x).mp hax with h | ⟨rfl, hl⟩
    · exact h
    · exact absurd hl hx_loop
  have hyb_b : G.base.Adj y b := by
    rcases (G.adj_iff y b).mp hyb with h | ⟨rfl, hl⟩
    · exact h
    · exact absurd hl hy_loop
  by_cases hay : a = y
  · subst hay
    exact ⟨hyb_b.ne, hyb⟩
  · by_cases hbx : b = x
    · subst hbx
      exact ⟨hax_b.ne, hax⟩
    · have hcyc := G.induced_four_cycle_of_isRegularEdge hreg
        ⟨G.mem_neighborSet.mpr hax, hay⟩ ⟨G.mem_neighborSet.mpr hyb.symm, hbx⟩
      rw [G.isInducedFourCycleBase_iff, isInducedFourCycle_iff] at hcyc
      exact ⟨hcyc.2.2.1, (G.adj_iff a b).mpr (Or.inl hcyc.2.2.2.2.2.2.2.2.2.1.symm)⟩

/-- Sharp repair of Theorem `\label{good=P loops}`: for a finite graph `G` potentially with loops
over a field `k`, an edge `{x, y}` is regular iff it satisfies Property `P` (no extra condition
forbidding loops in both `N_G(x)` and `N_G(y)` is needed). -/
theorem LoopGraph.isRegularEdge_iff_hasPropertyP {V : Type*} (k : Type*) [Finite V] [Field k]
    (G : LoopGraph V) (x y : V) :
    G.IsRegularEdge k x y ↔ G.HasPropertyP x y := by
  constructor
  · intro hreg
    obtain ⟨hx_loop, hy_loop⟩ := G.not_mem_loops_of_isRegularEdge hreg
    exact (G.hasPropertyP_iff x y).mpr ⟨((G.isRegularEdge_iff k x y).mp hreg).1, hx_loop, hy_loop,
      fun _ _ hax hyb ↦ G.adj_of_isRegularEdge_of_adj hreg hax hyb⟩
  · intro hP
    rw [G.hasPropertyP_iff] at hP
    rw [G.isRegularEdge_iff_forall_coordVarIdeal k x y]
    refine ⟨hP.1, fun Q hQ ⟨hxQ, hyQ⟩ ↦ ?_⟩
    obtain ⟨Q', hQQ', S, hS, hQ'eq, _⟩ := (G.mem_associatedPrimes_edgeRing_iff _).mp hQ
    have hQeq : Q = Q' := by
      ext v
      rw [← X_mem_coordVarIdeal_iff (R := k), hQQ', X_mem_coordVarIdeal_iff]
    rw [hQeq, hQ'eq] at hxQ hyQ
    obtain ⟨a, haS, hxa⟩ : ∃ a ∈ S, G.base.Adj x a := by
      rcases hxQ with ⟨_, hxl⟩ | h
      · exact absurd hxl hP.2.1
      · exact h
    obtain ⟨b, hbS, hyb⟩ : ∃ b ∈ S, G.base.Adj y b := by
      rcases hyQ with ⟨_, hyl⟩ | h
      · exact absurd hyl hP.2.2.1
      · exact h
    have ⟨hab_ne, hab⟩ :=
      hP.2.2.2 ((G.adj_iff a x).mpr (Or.inl hxa.symm)) ((G.adj_iff y b).mpr (Or.inl hyb))
    exact hS haS hbS hab_ne ((G.adj_iff_base_adj_of_ne hab_ne).mp hab)

/-- Corollary `\label{leaf-cond loops}`: if `{x, y}` is an edge of a finite graph `G` potentially
with loops with `y` a leaf, then an edge `{x, z}` is regular iff `z` is a leaf and `x ∉ G.loops`.
-/
theorem LoopGraph.isRegularEdge_iff_isLeaf_and_not_loop {V : Type*} (k : Type*) [Finite V]
    [Field k] {G : LoopGraph V} {x y z : V} (hxy : G.Adj x y) (hy : G.IsLeaf y) (hxz : G.Adj x z) :
    G.IsRegularEdge k x z ↔ G.IsLeaf z ∧ x ∉ G.loops := by
  rw [G.isRegularEdge_iff_hasPropertyP k x z]
  constructor
  · intro hP
    have hxz_b : G.base.Adj x z := hP.base_adj
    rw [G.hasPropertyP_iff] at hP
    rw [G.isLeaf_iff] at hy ⊢
    have hxy_b : G.base.Adj x y := by
      rcases (G.adj_iff x y).mp hxy with h | ⟨rfl, hl⟩
      · exact h
      · exact absurd hl hy.1
    refine ⟨⟨hP.2.2.1, x, hxz_b.symm, fun w hzw ↦ ?_⟩, hP.2.1⟩
    obtain ⟨hyw_ne, hyw⟩ := hP.2.2.2 hxy.symm ((G.adj_iff z w).mpr (Or.inl hzw))
    exact hy.2.unique ((G.adj_iff_base_adj_of_ne hyw_ne).mp hyw) hxy_b.symm
  · rintro ⟨hz, hx⟩
    have hxz_b : G.base.Adj x z := by
      rcases (G.adj_iff x z).mp hxz with h | ⟨rfl, hl⟩
      · exact h
      · exact absurd hl hx
    exact G.hasPropertyP_of_isLeaf hz hxz_b hx

end LoopRegularEdges

/-! ### 4. Counterexample to the Loop-Neighbor Condition -/

section LoopCounterexample

/-- A 4-cycle `0 - 1 - 2 - 3 - 0` with loops at the two adjacent vertices `0` and `3`. -/
def loopFourCycle : LoopGraph (Fin 4) where
  base := SimpleGraph.cycleGraph 4
  loops := {0, 3}

/-- Definitional unfolding of `loopFourCycle`. -/
theorem loopFourCycle_def :
    loopFourCycle = ⟨SimpleGraph.cycleGraph 4, {0, 3}⟩ := by
  rfl

/-- The underlying simple graph of `loopFourCycle` is `cycleGraph 4`. -/
@[simp]
theorem base_loopFourCycle : loopFourCycle.base = SimpleGraph.cycleGraph 4 := by
  rfl

/-- The looped vertices of `loopFourCycle` are `{0, 3}`. -/
@[simp]
theorem loops_loopFourCycle : loopFourCycle.loops = ({0, 3} : Set (Fin 4)) := by
  rfl

/-- Counterexample refuting the extra loop-neighbor restrictions in Lemmas `\label{regular-no-loop}`
and `\label{no-3-path-loops}` and the forward direction of Theorem `\label{good=P loops}`: in
`loopFourCycle`, `{1, 2}` is a regular edge (over any field `k`) satisfying Property `P`, and
`0, 1, 2, 3` form an induced 4-cycle in the underlying simple graph, yet both `0 ∈ N(1)` and
`3 ∈ N(2)` carry loops. -/
theorem loopFourCycle_counterexample (k : Type*) [Field k] :
    loopFourCycle.Adj 1 2 ∧
      loopFourCycle.IsRegularEdge k 1 2 ∧
      loopFourCycle.HasPropertyP 1 2 ∧
      loopFourCycle.IsInducedFourCycleBase 0 1 2 3 ∧
      (0 ∈ loopFourCycle.neighborSet 1 ∧ 0 ∈ loopFourCycle.loops) ∧
      (3 ∈ loopFourCycle.neighborSet 2 ∧ 3 ∈ loopFourCycle.loops) := by
  have h12 : loopFourCycle.Adj 1 2 := by
    rw [LoopGraph.adj_iff, base_loopFourCycle]
    left
    decide
  have hP : loopFourCycle.HasPropertyP 1 2 := by
    rw [LoopGraph.hasPropertyP_iff_base, base_loopFourCycle, loops_loopFourCycle, hasPropertyP_iff]
    refine ⟨by decide, by decide, by decide, fun a b ha hb ↦ ?_⟩
    revert ha hb
    fin_cases a <;> fin_cases b <;> decide
  have hreg : loopFourCycle.IsRegularEdge k 1 2 :=
    (loopFourCycle.isRegularEdge_iff_hasPropertyP k 1 2).mpr hP
  have h01 : 0 ∈ loopFourCycle.neighborSet 1 := by
    rw [LoopGraph.mem_neighborSet, LoopGraph.adj_iff, base_loopFourCycle]
    left
    decide
  have h32 : 3 ∈ loopFourCycle.neighborSet 2 := by
    rw [LoopGraph.mem_neighborSet, LoopGraph.adj_iff, base_loopFourCycle]
    left
    decide
  have hcyc : loopFourCycle.IsInducedFourCycleBase 0 1 2 3 :=
    loopFourCycle.induced_four_cycle_of_isRegularEdge hreg ⟨h01, by decide⟩ ⟨h32, by decide⟩
  exact ⟨h12, hreg, hP, hcyc, ⟨h01, Set.mem_insert 0 {3}⟩,
    ⟨h32, Set.mem_insert_of_mem 0 (Set.mem_singleton 3)⟩⟩

end LoopCounterexample

/-! ### 5. Linear Binomial Regular Elements -/

section LinearBinomialRegular

/-- For distinct vertices `x ≠ y`, `x` and `y` are adjacent in `G.addEdge x y`. -/
private lemma addEdge_adj_self_pair {V : Type*} (G : SimpleGraph V) {x y : V} (hxy : x ≠ y) :
    (G.addEdge x y).Adj x y :=
  (SimpleGraph.addEdge_adj G x y x y).mpr (Or.inr ⟨hxy, rfl⟩)

/-- A set `C` is a vertex cover of `G.addEdge x y` (with `x ≠ y`) iff `C` is a vertex cover of `G`
containing `x` or `y`. -/
theorem isVertexCover_addEdge_iff {V : Type*} (G : SimpleGraph V) {x y : V} (hxy : x ≠ y)
    (C : Set V) :
    (G.addEdge x y).IsVertexCover C ↔ G.IsVertexCover C ∧ (x ∈ C ∨ y ∈ C) := by
  constructor
  · intro hC
    exact ⟨fun _ _ huv ↦ hC (SimpleGraph.le_addEdge G x y huv), hC (addEdge_adj_self_pair G hxy)⟩
  · rintro ⟨hC, hxyC⟩ u v huv
    rcases (SimpleGraph.addEdge_adj G x y u v).mp huv with h | ⟨_, heq⟩
    · exact hC h
    · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hxyC
      · exact hxyC.symm

private lemma isSMulRegular_simple_edgeRingMk_iff {V k : Type*} [Finite V] [Field k]
    (G : SimpleGraph V) (f : MvPolynomial V k) :
    IsSMulRegular (G.EdgeRing k) (G.edgeRingMk k f) ↔
      ∀ P ∈ associatedPrimes (MvPolynomial V k) (G.EdgeRing k), f ∉ P := by
  have : IsNoetherianRing (MvPolynomial V k) :=
    MvPolynomial.isNoetherianRing_iff.mpr ⟨inferInstance, inferInstance⟩
  have heq : (fun z : G.EdgeRing k ↦ G.edgeRingMk k f • z) = (fun z : G.EdgeRing k ↦ f • z) := by
    funext z
    rw [SimpleGraph.edgeRingMk_def]
    induction z using Submodule.Quotient.induction_on with | _ p => rfl
  have hsmul : IsSMulRegular (G.EdgeRing k) (G.edgeRingMk k f) ↔ IsSMulRegular (G.EdgeRing k) f :=
    by simp only [IsSMulRegular, heq]
  rw [hsmul]
  have hbi := biUnion_associatedPrimes_eq_compl_regular (R := MvPolynomial V k) (M := G.EdgeRing k)
  have hmem : (∃ P ∈ associatedPrimes (MvPolynomial V k) (G.EdgeRing k), f ∈ P) ↔
      ¬ IsSMulRegular (G.EdgeRing k) f := by
    have h := Set.ext_iff.mp hbi f
    simpa only [Set.mem_iUnion, SetLike.mem_coe, exists_prop, Set.mem_compl_iff,
      Set.mem_ofPred_eq] using h
  rw [← not_iff_not, not_not] at hmem
  simpa only [not_exists, not_and] using hmem.symm

/-- Theorem `\label{binomial regular}`: characterization of linear binomial regular elements
`x + y` and `x - y` on `G.EdgeRing k` for distinct vertices `x ≠ y` (in particular when
`¬ G.Adj x y`), via the augmented graph `Ghat = G.addEdge x y`. -/
theorem linear_binomial_regular_tfae {V : Type*} (k : Type*) [Finite V] [Field k]
    (G : SimpleGraph V) {x y : V} (hxy : x ≠ y) :
    let Ghat := G.addEdge x y
    List.TFAE
      [ HasPropertyP Ghat x y,
        IsSMulRegular (G.EdgeRing k) (G.edgeRingVar k x + G.edgeRingVar k y) ∧
          IsSMulRegular (G.EdgeRing k) (G.edgeRingVar k x - G.edgeRingVar k y),
        IsSMulRegular (Ghat.EdgeRing k) (Ghat.edgeRingVar k x + Ghat.edgeRingVar k y) ∧
          IsSMulRegular (Ghat.EdgeRing k) (Ghat.edgeRingVar k x - Ghat.edgeRingVar k y),
        ∀ Q ∈ associatedPrimes (MvPolynomial V k) (G.EdgeRing k),
          (X x : MvPolynomial V k) * X y ∉ Q ^ 2,
        ∀ Q ∈ associatedPrimes (MvPolynomial V k) (Ghat.EdgeRing k),
          (X x : MvPolynomial V k) * X y ∉ Q ^ 2,
        ∀ C : Set V, G.IsMinimalVertexCover C → ¬ (x ∈ C ∧ y ∈ C),
        ∀ C : Set V, Ghat.IsMinimalVertexCover C → ¬ (x ∈ C ∧ y ∈ C) ] := by
  intro Ghat
  have hadj : Ghat.Adj x y := addEdge_adj_self_pair G hxy
  have h26 :
      (IsSMulRegular (G.EdgeRing k) (G.edgeRingVar k x + G.edgeRingVar k y) ∧
          IsSMulRegular (G.EdgeRing k) (G.edgeRingVar k x - G.edgeRingVar k y)) ↔
        ∀ C : Set V, G.IsMinimalVertexCover C → ¬ (x ∈ C ∧ y ∈ C) := by
    have hadd : IsSMulRegular (G.EdgeRing k) (G.edgeRingVar k x + G.edgeRingVar k y) ↔
        ∀ C : Set V, G.IsMinimalVertexCover C → ¬ (x ∈ C ∧ y ∈ C) := by
      rw [SimpleGraph.edgeRingVar_def, SimpleGraph.edgeRingVar_def, ← map_add,
        isSMulRegular_simple_edgeRingMk_iff]
      refine ⟨fun h C hC ↦ ?_, fun h P hP ↦ ?_⟩
      · have hmem : MvPolynomial.coordVarIdeal k C ∈
            associatedPrimes (MvPolynomial V k) (G.EdgeRing k) :=
          (SimpleGraph.mem_associatedPrimes_edgeRing_iff G _).mpr ⟨C, hC, rfl⟩
        exact (X_add_X_mem_coordVarIdeal_iff hxy).not.mp (h _ hmem)
      · obtain ⟨C, hC, rfl⟩ := (SimpleGraph.mem_associatedPrimes_edgeRing_iff G P).mp hP
        exact (X_add_X_mem_coordVarIdeal_iff hxy).not.mpr (h C hC)
    have hsub : IsSMulRegular (G.EdgeRing k) (G.edgeRingVar k x - G.edgeRingVar k y) ↔
        ∀ C : Set V, G.IsMinimalVertexCover C → ¬ (x ∈ C ∧ y ∈ C) := by
      rw [SimpleGraph.edgeRingVar_def, SimpleGraph.edgeRingVar_def, ← map_sub,
        isSMulRegular_simple_edgeRingMk_iff]
      refine ⟨fun h C hC ↦ ?_, fun h P hP ↦ ?_⟩
      · have hmem : MvPolynomial.coordVarIdeal k C ∈
            associatedPrimes (MvPolynomial V k) (G.EdgeRing k) :=
          (SimpleGraph.mem_associatedPrimes_edgeRing_iff G _).mpr ⟨C, hC, rfl⟩
        exact (X_sub_X_mem_coordVarIdeal_iff hxy).not.mp (h _ hmem)
      · obtain ⟨C, hC, rfl⟩ := (SimpleGraph.mem_associatedPrimes_edgeRing_iff G P).mp hP
        exact (X_sub_X_mem_coordVarIdeal_iff hxy).not.mpr (h C hC)
    rw [hadd, hsub, and_self]
  have h46 :
      (∀ Q ∈ associatedPrimes (MvPolynomial V k) (G.EdgeRing k),
          (X x : MvPolynomial V k) * X y ∉ Q ^ 2) ↔
        ∀ C : Set V, G.IsMinimalVertexCover C → ¬ (x ∈ C ∧ y ∈ C) := by
    refine ⟨fun h C hC ↦ ?_, fun h P hP ↦ ?_⟩
    · have hmem : MvPolynomial.coordVarIdeal k C ∈
          associatedPrimes (MvPolynomial V k) (G.EdgeRing k) :=
        (SimpleGraph.mem_associatedPrimes_edgeRing_iff G _).mpr ⟨C, hC, rfl⟩
      exact (mul_X_mem_coordVarIdeal_sq_iff (R := k)).not.mp (h _ hmem)
    · obtain ⟨C, hC, rfl⟩ := (SimpleGraph.mem_associatedPrimes_edgeRing_iff G P).mp hP
      exact (mul_X_mem_coordVarIdeal_sq_iff (R := k)).not.mpr (h C hC)
  have h1r : HasPropertyP Ghat x y ↔ IsRegularEdge k Ghat x y :=
    (isRegularEdge_iff_hasPropertyP k Ghat x y).symm
  have hr3 : IsRegularEdge k Ghat x y ↔
      (IsSMulRegular (Ghat.EdgeRing k) (Ghat.edgeRingVar k x + Ghat.edgeRingVar k y) ∧
        IsSMulRegular (Ghat.EdgeRing k) (Ghat.edgeRingVar k x - Ghat.edgeRingVar k y)) := by
    have ht := isRegularEdge_tfae k Ghat hadj
    exact ⟨fun h ↦ ⟨(ht.out 1 2).mp h, (ht.out 1 3).mp h⟩, fun h ↦ (ht.out 1 2).mpr h.1⟩
  have hr5 : IsRegularEdge k Ghat x y ↔
      ∀ Q ∈ associatedPrimes (MvPolynomial V k) (Ghat.EdgeRing k),
        (X x : MvPolynomial V k) * X y ∉ Q ^ 2 := by
    rw [isRegularEdge_iff, and_iff_right hadj]
  have hr7 : IsRegularEdge k Ghat x y ↔
      ∀ C : Set V, Ghat.IsMinimalVertexCover C → ¬ (x ∈ C ∧ y ∈ C) := by
    rw [isRegularEdge_iff_forall_isMinimalVertexCover, and_iff_right hadj]
  have h67 :
      (∀ C : Set V, G.IsMinimalVertexCover C → ¬ (x ∈ C ∧ y ∈ C)) ↔
        ∀ C : Set V, Ghat.IsMinimalVertexCover C → ¬ (x ∈ C ∧ y ∈ C) := by
    constructor
    · intro hG X hX ⟨hxX, hyX⟩
      have hX_G : G.IsVertexCover X := ((isVertexCover_addEdge_iff G hxy X).mp hX.isVertexCover).1
      obtain ⟨Y, hYX, hYmin⟩ := exists_subset_isMinimalVertexCover_simple hX_G
      have hnot : ¬ (x ∈ Y ∧ y ∈ Y) := hG Y hYmin
      by_cases hxY : x ∈ Y
      · have hyY : y ∉ Y := fun hy ↦ hnot ⟨hxY, hy⟩
        have hcov : Ghat.IsVertexCover (insert x Y) :=
          (isVertexCover_addEdge_iff G hxy _).mpr
            ⟨hYmin.isVertexCover.subset (Set.subset_insert x Y), Or.inl (Set.mem_insert x Y)⟩
        have hsub : insert x Y ⊆ X := Set.insert_subset hxX hYX
        have hXsub : X ⊆ insert x Y := ((SimpleGraph.isMinimalVertexCover_iff).mp hX).2 hcov hsub
        rcases hXsub hyX with rfl | hy'
        · exact hxy rfl
        · exact hyY hy'
      · have hcov : Ghat.IsVertexCover (insert y Y) :=
          (isVertexCover_addEdge_iff G hxy _).mpr
            ⟨hYmin.isVertexCover.subset (Set.subset_insert y Y), Or.inr (Set.mem_insert y Y)⟩
        have hsub : insert y Y ⊆ X := Set.insert_subset hyX hYX
        have hXsub : X ⊆ insert y Y := ((SimpleGraph.isMinimalVertexCover_iff).mp hX).2 hcov hsub
        rcases hXsub hxX with hEq | hx'
        · exact hxy hEq
        · exact hxY hx'
    · intro hGhat Z hZ ⟨hxZ, hyZ⟩
      have hZ_Ghat : Ghat.IsVertexCover Z :=
        (isVertexCover_addEdge_iff G hxy Z).mpr ⟨hZ.isVertexCover, Or.inl hxZ⟩
      obtain ⟨Y, hYZ, hYmin⟩ := exists_subset_isMinimalVertexCover_simple hZ_Ghat
      have hY_G : G.IsVertexCover Y :=
        ((isVertexCover_addEdge_iff G hxy Y).mp hYmin.isVertexCover).1
      have hZsub : Z ⊆ Y := ((SimpleGraph.isMinimalVertexCover_iff).mp hZ).2 hY_G hYZ
      exact hGhat Y hYmin ⟨hZsub hxZ, hZsub hyZ⟩
  tfae_have 1 ↔ 3 := h1r.trans hr3
  tfae_have 1 ↔ 5 := h1r.trans hr5
  tfae_have 1 ↔ 7 := h1r.trans hr7
  tfae_have 2 ↔ 6 := h26
  tfae_have 4 ↔ 6 := h46
  tfae_have 6 ↔ 7 := h67
  tfae_finish

end LinearBinomialRegular

end Papers.arxiv_2412_10335
