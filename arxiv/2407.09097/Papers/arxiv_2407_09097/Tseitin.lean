module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moritz Lichter, Benedikt Pago, "Limitations
   of Affine Integer Relaxations for Solving Constraint Satisfaction Problems",
   arXiv:2407.09097, https://arxiv.org/abs/2407.09097. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_09097.Defs
public import Papers.arxiv_2407_09097.Expanders
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tseitin Equations and Robustly Consistent Assignments (Section 4.2, Core Theory)

This module formalizes the foundational theory of group Tseitin systems `G(H, Γ, λ)` over
finite Abelian groups `Γ` and `2`-connected graphs `G` satisfying `IsClosedWithSlack G c slack`:
- Orientations `GraphOrientation G`, boundary edges `outEdges`/`inEdges`/`bdryEdges`, incidence
  signs `incSign`, boundary products `bdryProd`, and the telescoping identity
  `prod_bdryProd_singleton`.
- The ternary coset-CSP encoding `tseitinStruct H Γ λ` on `G.edgeSet` and its global solvability
  criterion `tseitin_inCSP_iff` (`InCSP ↔ ∏ v, λ v = 1`).
- **Definition 4.6**: `ℓ`-consistent (`IsEllConsistent`) and robustly consistent
  (`IsRobustlyConsistent`) partial assignments.
- The giant-component characterization (`exists_giantComponent_of_isClosedWithSlack`,
  `isRobustlyConsistent_iff_nonGiant`) and uniform `1`-edge extension counting theorem
  (`card_robustlyConsistent_extensions`), yielding direct zero-axiom proofs of Lemmas 4.4–4.6 of
  [Berkholz–Grohe 2017] for weakly `c`-closed graphs.
-/

public section

namespace Papers.arxiv_2407_09097

open FirstOrder Language Structure Finset SimpleGraph

/-! ### Graph Orientations, Boundaries, and Telescoping -/

/-- An orientation `H` of a simple graph `G`: a choice of `tail e` and `head e` for every edge
`e ∈ E(G)` such that `s(tail e, head e) = e`. -/
@[ext]
structure GraphOrientation {V : Type*} (G : SimpleGraph V) where
  /-- Tail endpoint of a directed edge. -/
  tail : G.edgeSet → V
  /-- Head endpoint of a directed edge. -/
  head : G.edgeSet → V
  /-- The underlying undirected edge of `(tail e, head e)` is `e`. -/
  mk_eq : ∀ e : G.edgeSet, s(tail e, head e) = e.1

/-- The tail and head of any oriented edge in a simple graph are distinct. -/
theorem GraphOrientation.tail_ne_head {V : Type*} {G : SimpleGraph V}
    (H : GraphOrientation G) (e : G.edgeSet) : H.tail e ≠ H.head e := by
  have hadj : G.Adj (H.tail e) (H.head e) := by
    have hmem : s(H.tail e, H.head e) ∈ G.edgeSet := H.mk_eq e ▸ e.2
    exact G.mem_edgeSet.mp hmem
  exact G.ne_of_adj hadj

/-- The tail and head of any oriented edge are adjacent in `G`. -/
theorem GraphOrientation.adj_tail_head {V : Type*} {G : SimpleGraph V}
    (H : GraphOrientation G) (e : G.edgeSet) : G.Adj (H.tail e) (H.head e) := by
  have hmem : s(H.tail e, H.head e) ∈ G.edgeSet := H.mk_eq e ▸ e.2
  exact G.mem_edgeSet.mp hmem

/-- Every simple graph admits an orientation. -/
theorem exists_graphOrientation {V : Type*} (G : SimpleGraph V) :
    Nonempty (GraphOrientation G) := by
  have hex : ∀ e : G.edgeSet, ∃ p : V × V, s(p.1, p.2) = e.1 := fun e ↦ by
    refine Sym2.ind (fun u v ↦ ⟨(u, v), rfl⟩) e.1
  choose p hp using hex
  exact ⟨{ tail := fun e ↦ (p e).1, head := fun e ↦ (p e).2, mk_eq := hp }⟩

/-- Finite set of edges of `G` incident to a vertex `v`. -/
noncomputable def incEdgeFinset {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) :
    Finset G.edgeSet :=
  let _ : DecidableEq V := Classical.decEq V
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  Finset.univ.filter fun e : G.edgeSet ↦ v ∈ e.1

/-- Membership in `incEdgeFinset G v`. -/
@[simp]
theorem mem_incEdgeFinset {V : Type*} [Fintype V] {G : SimpleGraph V} {v : V} {e : G.edgeSet} :
    e ∈ incEdgeFinset G v ↔ v ∈ e.1 := by
  classical
  simp [incEdgeFinset]

/-- Cardinality of `incEdgeFinset G v` equals `G.degree v`. -/
theorem card_incEdgeFinset {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) :
    let _ : DecidableRel G.Adj := Classical.decRel G.Adj
    (incEdgeFinset G v).card = G.degree v := by
  classical
  dsimp only
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  rw [← G.card_incidenceFinset_eq_degree v]
  refine Finset.card_bij (fun (e : G.edgeSet) _ ↦ e.1) ?_ ?_ ?_
  · intro e he
    exact SimpleGraph.mem_incidenceFinset.mpr ⟨e.2, mem_incEdgeFinset.mp he⟩
  · intro e₁ _ e₂ _ h
    exact Subtype.ext h
  · intro e he
    obtain ⟨heE, hv⟩ := SimpleGraph.mem_incidenceFinset.mp he
    exact ⟨⟨e, heE⟩, mem_incEdgeFinset.mpr hv, rfl⟩

/-- Out-boundary `δ_+(W)`: edges leaving `W` (`tail ∈ W`, `head ∉ W`). -/
noncomputable def outEdges {V : Type*} [Fintype V] {G : SimpleGraph V}
    (H : GraphOrientation G) (W : Finset V) : Finset G.edgeSet :=
  let _ : DecidableEq V := Classical.decEq V
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  Finset.univ.filter fun e ↦ H.tail e ∈ W ∧ H.head e ∉ W

/-- In-boundary `δ_-(W)`: edges entering `W` (`tail ∉ W`, `head ∈ W`). -/
noncomputable def inEdges {V : Type*} [Fintype V] {G : SimpleGraph V}
    (H : GraphOrientation G) (W : Finset V) : Finset G.edgeSet :=
  let _ : DecidableEq V := Classical.decEq V
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  Finset.univ.filter fun e ↦ H.tail e ∉ W ∧ H.head e ∈ W

/-- Total boundary `δ(W) = δ_+(W) ∪ δ_-(W)`. -/
noncomputable def bdryEdges {V : Type*} [Fintype V] {G : SimpleGraph V}
    (H : GraphOrientation G) (W : Finset V) : Finset G.edgeSet :=
  let _ : DecidableEq V := Classical.decEq V
  outEdges H W ∪ inEdges H W

/-- Membership in `outEdges H W`. -/
@[simp]
theorem mem_outEdges {V : Type*} [Fintype V] {G : SimpleGraph V}
    {H : GraphOrientation G} {W : Finset V} {e : G.edgeSet} :
    e ∈ outEdges H W ↔ H.tail e ∈ W ∧ H.head e ∉ W := by
  classical
  simp [outEdges]

/-- Membership in `inEdges H W`. -/
@[simp]
theorem mem_inEdges {V : Type*} [Fintype V] {G : SimpleGraph V}
    {H : GraphOrientation G} {W : Finset V} {e : G.edgeSet} :
    e ∈ inEdges H W ↔ H.tail e ∉ W ∧ H.head e ∈ W := by
  classical
  simp [inEdges]

/-- Membership in `bdryEdges H W`. -/
theorem mem_bdryEdges {V : Type*} [Fintype V] {G : SimpleGraph V}
    {H : GraphOrientation G} {W : Finset V} {e : G.edgeSet} :
    e ∈ bdryEdges H W ↔ (H.tail e ∈ W ∧ H.head e ∉ W) ∨ (H.tail e ∉ W ∧ H.head e ∈ W) := by
  classical
  simp [bdryEdges]

/-- `bdryEdges H {v}` coincides with `incEdgeFinset G v`. -/
theorem bdryEdges_singleton {V : Type*} [Fintype V] {G : SimpleGraph V}
    (H : GraphOrientation G) (v : V) : bdryEdges H {v} = incEdgeFinset G v := by
  ext e
  rw [mem_bdryEdges, mem_incEdgeFinset, ← H.mk_eq e, Sym2.mem_iff]
  simp only [Finset.mem_singleton]
  have hne := H.tail_ne_head e
  constructor
  · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
    · exact Or.inl h1.symm
    · exact Or.inr h2.symm
  · rintro (rfl | rfl)
    · exact Or.inl ⟨rfl, hne.symm⟩
    · exact Or.inr ⟨hne, rfl⟩

/-- Signed incidence coefficient of vertex `v` at oriented edge `e`: `+1` if `v = tail e`,
`-1` if `v = head e`, and `0` otherwise. -/
noncomputable def incSign {V : Type*} {G : SimpleGraph V}
    (H : GraphOrientation G) (v : V) (e : G.edgeSet) : ℤ :=
  let _ : DecidableEq V := Classical.decEq V
  if H.tail e = v then 1 else if H.head e = v then -1 else 0

/-- `incSign H v e` at the tail of `e` is `1`. -/
theorem incSign_tail {V : Type*} {G : SimpleGraph V}
    (H : GraphOrientation G) (e : G.edgeSet) : incSign H (H.tail e) e = 1 := by
  classical
  simp [incSign]

/-- `incSign H v e` at the head of `e` is `-1`. -/
theorem incSign_head {V : Type*} {G : SimpleGraph V}
    (H : GraphOrientation G) (e : G.edgeSet) : incSign H (H.head e) e = -1 := by
  classical
  simp [incSign, H.tail_ne_head e]

/-- `incSign H v e = 0` when `v` is neither the tail nor the head of `e`. -/
theorem incSign_of_not_mem {V : Type*} {G : SimpleGraph V}
    (H : GraphOrientation G) {v : V} {e : G.edgeSet} (hv : v ∉ e.1) : incSign H v e = 0 := by
  classical
  rw [← H.mk_eq e, Sym2.mem_iff] at hv
  push Not at hv
  simp [incSign, Ne.symm hv.1, Ne.symm hv.2]

/-- Boundary product `∏_{e ∈ δ_+(W)} y e * (∏_{e ∈ δ_-(W)} y e)⁻¹` in a commutative group `Γ`. -/
noncomputable def bdryProd {V Γ : Type*} [Fintype V] [CommGroup Γ] {G : SimpleGraph V}
    (H : GraphOrientation G) (W : Finset V) (y : G.edgeSet → Γ) : Γ :=
  (∏ e ∈ outEdges H W, y e) * (∏ e ∈ inEdges H W, y e)⁻¹

/-- `bdryProd` expressed as a product over all edges with exponents `0, ±1`. -/
theorem bdryProd_eq_prod_zpow {V Γ : Type*} [Fintype V] [CommGroup Γ] {G : SimpleGraph V}
    (H : GraphOrientation G) (W : Finset V) (y : G.edgeSet → Γ) :
    let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
    let _ : DecidableEq V := Classical.decEq V
    bdryProd H W y =
      ∏ e : G.edgeSet, y e ^ ((if H.tail e ∈ W then (1 : ℤ) else 0) -
        (if H.head e ∈ W then (1 : ℤ) else 0)) := by
  classical
  dsimp only
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  have hdisj : Disjoint (outEdges H W) (inEdges H W) := by
    rw [Finset.disjoint_left]
    intro e ho hi
    exact (mem_inEdges.mp hi).1 (mem_outEdges.mp ho).1
  rw [bdryProd, ← Finset.prod_inv_distrib]
  have h1 : ∏ e ∈ outEdges H W, y e =
      ∏ e ∈ outEdges H W, y e ^ ((if H.tail e ∈ W then (1 : ℤ) else 0) -
        (if H.head e ∈ W then (1 : ℤ) else 0)) := by
    refine Finset.prod_congr rfl fun e he ↦ ?_
    obtain ⟨ht, hh⟩ := mem_outEdges.mp he
    simp [ht, hh]
  have h2 : ∏ e ∈ inEdges H W, (y e)⁻¹ =
      ∏ e ∈ inEdges H W, y e ^ ((if H.tail e ∈ W then (1 : ℤ) else 0) -
        (if H.head e ∈ W then (1 : ℤ) else 0)) := by
    refine Finset.prod_congr rfl fun e he ↦ ?_
    obtain ⟨ht, hh⟩ := mem_inEdges.mp he
    simp [ht, hh]
  rw [h1, h2, ← Finset.prod_union hdisj]
  refine Finset.prod_subset (Finset.subset_univ _) fun e _ he ↦ ?_
  rw [Finset.mem_union, mem_outEdges, mem_inEdges] at he
  by_cases ht : H.tail e ∈ W <;> by_cases hh : H.head e ∈ W <;> simp_all

/-- At a singleton `{v}`, `bdryProd H {v} y = ∏ e, y e ^ incSign H v e`. -/
theorem bdryProd_singleton_eq_prod_incSign {V Γ : Type*} [Fintype V] [CommGroup Γ]
    {G : SimpleGraph V} (H : GraphOrientation G) (v : V) (y : G.edgeSet → Γ) :
    let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
    bdryProd H {v} y = ∏ e : G.edgeSet, y e ^ incSign H v e := by
  classical
  dsimp only
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  rw [bdryProd_eq_prod_zpow]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  congr 1
  have hne := H.tail_ne_head e
  by_cases ht : H.tail e = v
  · subst ht; simp [incSign, hne.symm]
  · by_cases hh : H.head e = v
    · subst hh; simp [incSign, hne]
    · simp [incSign, ht, hh]

/-- At a singleton `{v}`, `bdryProd H {v} y = ∏ e ∈ incEdgeFinset G v, y e ^ incSign H v e`. -/
theorem bdryProd_singleton_eq_incEdge_prod {V Γ : Type*} [Fintype V] [CommGroup Γ]
    {G : SimpleGraph V} (H : GraphOrientation G) (v : V) (y : G.edgeSet → Γ) :
    bdryProd H {v} y = ∏ e ∈ incEdgeFinset G v, y e ^ incSign H v e := by
  classical
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  rw [bdryProd_singleton_eq_prod_incSign]
  symm
  refine Finset.prod_subset (Finset.subset_univ _) fun e _ he ↦ ?_
  rw [incSign_of_not_mem H (mt mem_incEdgeFinset.mpr he), zpow_zero]

private theorem prod_zpow_eq_zpow_sum {α Γ : Type*} [CommGroup Γ] (s : Finset α) (g : Γ)
    (f : α → ℤ) : ∏ a ∈ s, g ^ f a = g ^ (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add]

/-- **Fundamental Boundary Telescoping Identity**: the product of singleton divergences over any
vertex subset `W` equals the boundary product `bdryProd H W y`. -/
theorem prod_bdryProd_singleton {V Γ : Type*} [Fintype V] [CommGroup Γ] {G : SimpleGraph V}
    (H : GraphOrientation G) (W : Finset V) (y : G.edgeSet → Γ) :
    ∏ v ∈ W, bdryProd H {v} y = bdryProd H W y := by
  classical
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  simp_rw [bdryProd_singleton_eq_prod_incSign]
  rw [Finset.prod_comm, bdryProd_eq_prod_zpow]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  rw [prod_zpow_eq_zpow_sum]
  congr 1
  have hsplit : ∀ v : V,
      incSign H v e = (if H.tail e = v then (1 : ℤ) else 0) -
        (if H.head e = v then (1 : ℤ) else 0) := by
    intro v
    have hne := H.tail_ne_head e
    by_cases ht : H.tail e = v
    · subst ht; simp [incSign, hne.symm]
    · by_cases hh : H.head e = v
      · subst hh; simp [incSign, hne]
      · simp [incSign, ht, hh]
  simp_rw [hsplit]
  rw [Finset.sum_sub_distrib]
  simp [eq_comm]

/-- `bdryProd H ∅ y = 1`. -/
@[simp]
theorem bdryProd_empty {V Γ : Type*} [Fintype V] [CommGroup Γ] {G : SimpleGraph V}
    (H : GraphOrientation G) (y : G.edgeSet → Γ) : bdryProd H ∅ y = 1 := by
  rw [← prod_bdryProd_singleton, Finset.prod_empty]

/-- `bdryProd H Finset.univ y = 1` (global boundary is empty). -/
@[simp]
theorem bdryProd_univ {V Γ : Type*} [Fintype V] [CommGroup Γ] {G : SimpleGraph V}
    (H : GraphOrientation G) (y : G.edgeSet → Γ) : bdryProd H Finset.univ y = 1 := by
  classical
  have ho : outEdges H Finset.univ = ∅ := by ext e; simp
  have hi : inEdges H Finset.univ = ∅ := by ext e; simp
  simp [bdryProd, ho, hi]

/-- `bdryProd` is multiplicative under disjoint unions of vertex sets. -/
theorem bdryProd_union_disjoint {V Γ : Type*} [Fintype V] [DecidableEq V] [CommGroup Γ]
    {G : SimpleGraph V} (H : GraphOrientation G) {W₁ W₂ : Finset V} (h : Disjoint W₁ W₂)
    (y : G.edgeSet → Γ) :
    bdryProd H (W₁ ∪ W₂) y = bdryProd H W₁ y * bdryProd H W₂ y := by
  rw [← prod_bdryProd_singleton, Finset.prod_union h, prod_bdryProd_singleton,
    prod_bdryProd_singleton]

/-- `bdryProd` is multiplicative in the edge assignment `y`. -/
theorem bdryProd_mul {V Γ : Type*} [Fintype V] [CommGroup Γ] {G : SimpleGraph V}
    (H : GraphOrientation G) (W : Finset V) (y₁ y₂ : G.edgeSet → Γ) :
    bdryProd H W (fun e ↦ y₁ e * y₂ e) = bdryProd H W y₁ * bdryProd H W y₂ := by
  simp only [bdryProd, Finset.prod_mul_distrib, mul_inv]
  ac_rfl

/-- `bdryProd` of the constant `1` assignment is `1`. -/
@[simp]
theorem bdryProd_one {V Γ : Type*} [Fintype V] [CommGroup Γ] {G : SimpleGraph V}
    (H : GraphOrientation G) (W : Finset V) : bdryProd H W (fun _ ↦ (1 : Γ)) = 1 := by
  simp [bdryProd]

/-- `bdryProd` commutes with finite products of edge assignments. -/
theorem bdryProd_finset_prod {V Γ ι : Type*} [Fintype V] [CommGroup Γ] {G : SimpleGraph V}
    (H : GraphOrientation G) (W : Finset V) (s : Finset ι) (y : ι → G.edgeSet → Γ) :
    bdryProd H W (fun e ↦ ∏ i ∈ s, y i e) = ∏ i ∈ s, bdryProd H W (y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    rw [bdryProd_mul, ih]

/-- `bdryProd H W y` depends only on the values of `y` on `bdryEdges H W`. -/
theorem bdryProd_congr {V Γ : Type*} [Fintype V] [CommGroup Γ] {G : SimpleGraph V}
    (H : GraphOrientation G) (W : Finset V) {y₁ y₂ : G.edgeSet → Γ}
    (h : ∀ e ∈ bdryEdges H W, y₁ e = y₂ e) : bdryProd H W y₁ = bdryProd H W y₂ := by
  classical
  simp only [bdryProd]
  congr 1
  · exact Finset.prod_congr rfl fun e he ↦ h e (Finset.mem_union_left _ he)
  · congr 1
    exact Finset.prod_congr rfl fun e he ↦ h e (Finset.mem_union_right _ he)

/-- Extending a partial assignment `f : X → Γ` by `1` outside `X`. -/
noncomputable def extendOne {α Γ : Type*} [One Γ] (X : Finset α) (f : X → Γ) : α → Γ :=
  let _ : DecidableEq α := Classical.decEq α
  fun e ↦ if h : e ∈ X then f ⟨e, h⟩ else 1

/-- Evaluation of `extendOne X f` on `e ∈ X`. -/
theorem extendOne_of_mem {α Γ : Type*} [One Γ] {X : Finset α} (f : X → Γ) {e : α} (he : e ∈ X) :
    extendOne X f e = f ⟨e, he⟩ := by
  classical
  exact dite_eq_left_of_eq_true (eq_true he)

/-- Evaluation of `extendOne X f` on `e ∉ X`. -/
theorem extendOne_of_not_mem {α Γ : Type*} [One Γ] {X : Finset α} (f : X → Γ) {e : α}
    (he : e ∉ X) : extendOne X f e = 1 := by
  classical
  exact dite_eq_right_of_eq_false (eq_false he)

/-- Flow pushing `γ` along a single edge `(u, w)` (in `G.Adj u w`). -/
private noncomputable def edgeFlow {V Γ : Type*} [CommGroup Γ] {G : SimpleGraph V}
    (H : GraphOrientation G) {u w : V} (hadj : G.Adj u w) (γ : Γ) : G.edgeSet → Γ :=
  let _ : DecidableEq V := Classical.decEq V
  let e₀ : G.edgeSet := ⟨s(u, w), G.mem_edgeSet.mpr hadj⟩
  fun e ↦ if e = e₀ then γ ^ incSign H u e₀ else 1

private theorem bdryProd_singleton_edgeFlow {V Γ : Type*} [Fintype V] [CommGroup Γ]
    {G : SimpleGraph V} (H : GraphOrientation G) {u w : V} (hadj : G.Adj u w) (γ : Γ) (x : V) :
    let _ : DecidableEq V := Classical.decEq V
    bdryProd H {x} (edgeFlow H hadj γ) = (if x = u then γ else 1) * (if x = w then γ⁻¹ else 1) := by
  classical
  dsimp only
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  let e₀ : G.edgeSet := ⟨s(u, w), G.mem_edgeSet.mpr hadj⟩
  rw [bdryProd_singleton_eq_prod_incSign]
  have hprod : ∏ e : G.edgeSet, edgeFlow H hadj γ e ^ incSign H x e =
      (γ ^ incSign H u e₀) ^ incSign H x e₀ := by
    rw [Finset.prod_eq_single e₀]
    · simp [edgeFlow, e₀]
    · intro e _ hne
      simp [edgeFlow, e₀, hne]
    · intro h; exact absurd (Finset.mem_univ e₀) h
  rw [hprod, ← zpow_mul]
  have hne : u ≠ w := G.ne_of_adj hadj
  have hmem : s(H.tail e₀, H.head e₀) = s(u, w) := H.mk_eq e₀
  rcases Sym2.eq_iff.mp hmem with ⟨ht, hh⟩ | ⟨ht, hh⟩
  · have hsu : incSign H u e₀ = 1 := by rw [← ht]; exact incSign_tail H e₀
    rw [hsu, one_mul]
    by_cases hxu : x = u
    · subst hxu
      have hx : incSign H x e₀ = 1 := hsu
      simp [hx, hne]
    · by_cases hxw : x = w
      · subst hxw
        have hx : incSign H x e₀ = -1 := by rw [← hh]; exact incSign_head H e₀
        simp [hx, hne.symm]
      · have hnot : x ∉ e₀.1 := by simp [e₀, hxu, hxw]
        simp [incSign_of_not_mem H hnot, hxu, hxw]
  · have hsu : incSign H u e₀ = -1 := by rw [← hh]; exact incSign_head H e₀
    rw [hsu]
    by_cases hxu : x = u
    · subst hxu
      have hx : incSign H x e₀ = -1 := hsu
      simp [hx, hne]
    · by_cases hxw : x = w
      · subst hxw
        have hx : incSign H x e₀ = 1 := by rw [← ht]; exact incSign_tail H e₀
        simp [hx, hne.symm]
      · have hnot : x ∉ e₀.1 := by simp [e₀, hxu, hxw]
        simp [incSign_of_not_mem H hnot, hxu, hxw]

/-- Flow pushing `γ` along a walk `p : G.Walk u w` from `u` to `w`. -/
private noncomputable def walkFlow {V Γ : Type*} [CommGroup Γ] {G : SimpleGraph V}
    (H : GraphOrientation G) : ∀ {u w : V}, G.Walk u w → Γ → G.edgeSet → Γ
  | _, _, .nil, _ => fun _ ↦ 1
  | _, _, .cons hadj p, γ => fun e ↦ edgeFlow H hadj γ e * walkFlow H p γ e

private theorem bdryProd_singleton_walkFlow {V Γ : Type*} [Fintype V] [CommGroup Γ]
    {G : SimpleGraph V} (H : GraphOrientation G) {u w : V} (p : G.Walk u w) (γ : Γ) (x : V) :
    let _ : DecidableEq V := Classical.decEq V
    bdryProd H {x} (walkFlow H p γ) = (if x = u then γ else 1) * (if x = w then γ⁻¹ else 1) := by
  classical
  induction p with
  | nil =>
    simp only [walkFlow, bdryProd_one]
    split_ifs <;> simp
  | @cons a b c hadj p ih =>
    simp only [walkFlow]
    rw [bdryProd_mul, bdryProd_singleton_edgeFlow, ih]
    by_cases hxa : x = a <;> by_cases hxb : x = b <;> by_cases hxc : x = c <;> simp_all

/-! ### Tseitin Coset-CSP Structure `G(H, Γ, λ)` and Global Solvability -/

/-- Fixed enumeration `Fin (incEdgeFinset G v).card → G.edgeSet` of edges incident to `v`. -/
noncomputable def incEdgeTuple {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) :
    Fin (incEdgeFinset G v).card → G.edgeSet :=
  fun i ↦ ((incEdgeFinset G v).equivFin.symm i).1

/-- Every entry of `incEdgeTuple G v` lies in `incEdgeFinset G v`. -/
theorem incEdgeTuple_mem {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V)
    (i : Fin (incEdgeFinset G v).card) : incEdgeTuple G v i ∈ incEdgeFinset G v :=
  ((incEdgeFinset G v).equivFin.symm i).2

private theorem incEdgeTuple_bijective {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) :
    Function.Bijective (fun i : Fin (incEdgeFinset G v).card ↦
      (⟨incEdgeTuple G v i, incEdgeTuple_mem G v i⟩ : incEdgeFinset G v)) :=
  (incEdgeFinset G v).equivFin.symm.bijective

/-- Every vertex equation `{a | ∏ i, a i ^ incSign H v (t i) = c}` (with `k ≥ 1` and all `t i`
incident to `v`) is a right coset of a subgroup of `Fin k → Γ`. -/
theorem isRightCoset_tseitinEq {V Γ : Type*} [CommGroup Γ] {G : SimpleGraph V}
    (H : GraphOrientation G) (v : V) {k : ℕ} (hk : 1 ≤ k) (t : Fin k → G.edgeSet)
    (ht : ∀ i, v ∈ (t i).1) (c : Γ) :
    IsRightCoset {a : Fin k → Γ | ∏ i : Fin k, a i ^ incSign H v (t i) = c} := by
  classical
  let φ : (Fin k → Γ) →* Γ :=
    { toFun := fun a ↦ ∏ i : Fin k, a i ^ incSign H v (t i)
      map_one' := by simp
      map_mul' := fun a b ↦ by simp [mul_zpow, Finset.prod_mul_distrib] }
  have hs0 : incSign H v (t ⟨0, hk⟩) = 1 ∨ incSign H v (t ⟨0, hk⟩) = -1 := by
    have hv := ht ⟨0, hk⟩
    rw [← H.mk_eq (t ⟨0, hk⟩), Sym2.mem_iff] at hv
    rcases hv with rfl | rfl
    · exact Or.inl (incSign_tail H _)
    · exact Or.inr (incSign_head H _)
  let δ : Fin k → Γ := fun i ↦ if i = ⟨0, hk⟩ then c ^ incSign H v (t ⟨0, hk⟩) else 1
  have hφδ : φ δ = c := by
    change ∏ i : Fin k, δ i ^ incSign H v (t i) = c
    rw [Finset.prod_eq_single ⟨0, hk⟩]
    · simp only [δ, ↓reduceIte, ← zpow_mul]
      rcases hs0 with h1 | h1 <;> simp [h1]
    · intro i _ hne; simp [δ, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  refine isRightCoset_iff.mpr ⟨φ.ker, δ, ?_⟩
  ext a
  simp only [Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe, MonoidHom.mem_ker]
  constructor
  · intro ha
    refine ⟨a * δ⁻¹, ?_, by simp [mul_assoc]⟩
    change φ (a * δ⁻¹) = 1
    rw [map_mul, map_inv, hφδ]
    change (∏ i, a i ^ incSign H v (t i)) * c⁻¹ = 1
    rw [ha, mul_inv_cancel]
  · rintro ⟨d, hd, rfl⟩
    change φ (d * δ) = c
    rw [map_mul, hd, one_mul, hφδ]

/-- The ternary `Γ`-coset-CSP structure `G(H, Γ, lam)` on variable set `G.edgeSet` encoding the
Tseitin equations `∏_{e ∈ δ_+(v)} y_e * (∏_{e ∈ δ_-(v)} y_e)⁻¹ = lam v` for all vertices `v` of
degree `1 ≤ deg(v) ≤ 3` (Section 4.2). -/
@[instance_reducible, expose]
noncomputable def tseitinStruct {V Γ : Type*} [Fintype V] [CommGroup Γ] {G : SimpleGraph V}
    (H : GraphOrientation G) (lam : V → Γ) : (CosetLang Γ 3).Structure G.edgeSet where
  funMap fn := isEmptyElim fn
  RelMap {k} R t :=
    ∃ (v : V) (hk : (incEdgeFinset G v).card = k),
      t = (fun i : Fin k ↦ incEdgeTuple G v (finCongr hk.symm i)) ∧
      R.1 = {a : Fin k → Γ | ∏ i : Fin k, a i ^ incSign H v (t i) = lam v}

/-- Characterization of partial homomorphisms `X → Γ` of `tseitinStruct H lam` on a graph whose
vertex degrees all lie in `[1, 3]`: `f` is a partial homomorphism iff `f` satisfies every single-
vertex equation `C({v})` with `δ(v) ⊆ X`. -/
theorem partialHom_tseitin_iff {V Γ : Type*} [Fintype V] [CommGroup Γ] {G : SimpleGraph V}
    (H : GraphOrientation G) (lam : V → Γ)
    (hdeg : let _ : DecidableRel G.Adj := Classical.decRel G.Adj
      ∀ v : V, 1 ≤ G.degree v ∧ G.degree v ≤ 3)
    {X : Finset G.edgeSet} (f : X → Γ) :
    let _ : (CosetLang Γ 3).Structure G.edgeSet := tseitinStruct H lam
    let _ : (CosetLang Γ 3).Structure Γ := cosetTemplate Γ 3
    (∀ {k : ℕ} (R : (CosetLang Γ 3).Relations k) (t : Fin k → X),
        RelMap (M := G.edgeSet) R (fun i ↦ (t i).1) → RelMap (M := Γ) R (f ∘ t)) ↔
      ∀ v : V, bdryEdges H {v} ⊆ X → bdryProd H {v} (extendOne X f) = lam v := by
  classical
  let _ : (CosetLang Γ 3).Structure G.edgeSet := tseitinStruct H lam
  let _ : (CosetLang Γ 3).Structure Γ := cosetTemplate Γ 3
  have hprod_eq : ∀ (v : V) {k : ℕ} (hk : (incEdgeFinset G v).card = k) (t : Fin k → X),
      (fun i ↦ (t i).1) = (fun i ↦ incEdgeTuple G v (finCongr hk.symm i)) →
      ∏ i : Fin k, f (t i) ^ incSign H v (t i).1 = bdryProd H {v} (extendOne X f) := by
    intro v k hk t ht
    rw [bdryProd_singleton_eq_incEdge_prod]
    symm
    refine Finset.prod_bij (fun e he ↦ finCongr hk ((incEdgeFinset G v).equivFin ⟨e, he⟩))
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro e₁ he₁ e₂ he₂ h
      have h' := (incEdgeFinset G v).equivFin.injective ((finCongr hk).injective h)
      exact congrArg Subtype.val h'
    · intro i _
      let e := incEdgeTuple G v (finCongr hk.symm i)
      have he : e ∈ incEdgeFinset G v := ((incEdgeFinset G v).equivFin.symm (finCongr hk.symm i)).2
      refine ⟨e, he, ?_⟩
      change finCongr hk ((incEdgeFinset G v).equivFin
        ((incEdgeFinset G v).equivFin.symm (finCongr hk.symm i))) = i
      simp
    · intro e he
      let i := finCongr hk ((incEdgeFinset G v).equivFin ⟨e, he⟩)
      have hti : (t i).1 = e := by
        have h1 := congrFun ht i
        simpa [i, incEdgeTuple] using h1
      have heX : e ∈ X := hti ▸ (t i).2
      rw [extendOne_of_mem f heX]
      have hsub : (⟨e, heX⟩ : X) = t i := Subtype.ext hti.symm
      rw [hsub, hti]
  constructor
  · intro hhom v hvX
    rw [bdryEdges_singleton] at hvX
    have hd := hdeg v
    have hcard : (incEdgeFinset G v).card = G.degree v := card_incEdgeFinset G v
    let k := (incEdgeFinset G v).card
    have hk1 : 1 ≤ k := by rw [show k = G.degree v from hcard]; exact hd.1
    have hk3 : k ≤ 3 := by rw [show k = G.degree v from hcard]; exact hd.2
    let t : Fin k → X := fun i ↦
      ⟨incEdgeTuple G v i, hvX ((incEdgeFinset G v).equivFin.symm i).2⟩
    have ht_mem : ∀ i, v ∈ (t i).1.1 := fun i ↦
      mem_incEdgeFinset.mp ((incEdgeFinset G v).equivFin.symm i).2
    let S : Set (Fin k → Γ) := {a | ∏ i, a i ^ incSign H v (t i).1 = lam v}
    let R : (CosetLang Γ 3).Relations k :=
      ⟨S, hk1, hk3, isRightCoset_tseitinEq H v hk1 (fun i ↦ (t i).1) ht_mem (lam v)⟩
    have hrel : RelMap (M := G.edgeSet) R (fun i ↦ (t i).1) := ⟨v, rfl, rfl, rfl⟩
    have hres : (f ∘ t) ∈ S := hhom R t hrel
    rw [← hprod_eq v rfl t rfl]
    exact hres
  · intro hbdry k R t hrel
    rcases hrel with ⟨v, hk, ht, hR⟩
    have hvX : bdryEdges H {v} ⊆ X := by
      rw [bdryEdges_singleton]
      intro e he
      let i := finCongr hk ((incEdgeFinset G v).equivFin ⟨e, he⟩)
      have hti : (t i).1 = e := by
        have h1 := congrFun ht i
        simpa [i, incEdgeTuple] using h1
      exact hti ▸ (t i).2
    change (f ∘ t) ∈ R.1
    rw [hR]
    change ∏ i : Fin k, f (t i) ^ incSign H v (t i).1 = lam v
    rw [hprod_eq v hk t ht]
    exact hbdry v hvX

/-- Global solvability criterion for Tseitin systems (Section 4.2, [Berkholz–Grohe 2017]):
a connected Tseitin system `G(H, Γ, lam)` (with `1 ≤ deg(v) ≤ 3` for all `v`) is satisfiable if
and only if `∏_{v ∈ V} lam(v) = 1`. -/
theorem tseitin_inCSP_iff {V Γ : Type*} [Fintype V] [CommGroup Γ] {G : SimpleGraph V}
    (H : GraphOrientation G) (lam : V → Γ) (hconn : G.Connected)
    (hdeg : let _ : DecidableRel G.Adj := Classical.decRel G.Adj
      ∀ v : V, 1 ≤ G.degree v ∧ G.degree v ≤ 3) :
    let _ : (CosetLang Γ 3).Structure G.edgeSet := tseitinStruct H lam
    let _ : (CosetLang Γ 3).Structure Γ := cosetTemplate Γ 3
    InCSP (CosetLang Γ 3) Γ G.edgeSet ↔ ∏ v : V, lam v = 1 := by
  classical
  dsimp only
  let _ : (CosetLang Γ 3).Structure G.edgeSet := tseitinStruct H lam
  let _ : (CosetLang Γ 3).Structure Γ := cosetTemplate Γ 3
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  rw [inCSP_iff]
  constructor
  · rintro ⟨f⟩
    let pf : PartialHom (CosetLang Γ 3) (B := G.edgeSet) (A := Γ) Finset.univ :=
      PartialHom.ofHom f Finset.univ
    have hsat := (partialHom_tseitin_iff H lam hdeg (X := Finset.univ) pf).mp pf.map_rel'
    have hext : extendOne Finset.univ pf = f :=
      funext fun e ↦ extendOne_of_mem pf (Finset.mem_univ e)
    have hall : ∀ v : V, bdryProd H {v} f = lam v := fun v ↦ by
      rw [← hext]; exact hsat v (Finset.subset_univ _)
    calc ∏ v : V, lam v = ∏ v : V, bdryProd H {v} f := Finset.prod_congr rfl fun v _ ↦ (hall v).symm
      _ = bdryProd H Finset.univ f := prod_bdryProd_singleton H Finset.univ f
      _ = 1 := bdryProd_univ H f
  · intro hprod
    obtain ⟨v₀⟩ := hconn.nonempty
    have hwalk : ∀ v : V, Nonempty (G.Walk v v₀) := fun v ↦ hconn v v₀
    let p : ∀ v : V, G.Walk v v₀ := fun v ↦ (hwalk v).some
    let y : G.edgeSet → Γ := fun e ↦ ∏ v : V, walkFlow H (p v) (lam v) e
    have hy : ∀ x : V, bdryProd H {x} y = lam x := by
      intro x
      change bdryProd H {x} (fun e ↦ ∏ v ∈ Finset.univ, walkFlow H (p v) (lam v) e) = lam x
      rw [bdryProd_finset_prod]
      simp_rw [bdryProd_singleton_walkFlow]
      rw [Finset.prod_mul_distrib]
      have h1 : ∏ v : V, (if x = v then lam v else 1) = lam x := by
        rw [Finset.prod_eq_single x]
        · simp
        · intro v _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ x) h
      have h2 : ∏ v : V, (if x = v₀ then (lam v)⁻¹ else 1) = 1 := by
        by_cases hx : x = v₀
        · simp only [hx, ↓reduceIte, Finset.prod_inv_distrib, hprod, inv_one]
        · simp [hx]
      rw [h1, h2, mul_one]
    let f : Finset.univ → Γ := fun e ↦ y e.1
    have hext : extendOne Finset.univ f = y := funext fun e ↦ extendOne_of_mem f (Finset.mem_univ e)
    have hrel : ∀ {k : ℕ} (R : (CosetLang Γ 3).Relations k) (t : Fin k → Finset.univ),
        RelMap (M := G.edgeSet) R (fun i ↦ (t i).1) → RelMap (M := Γ) R (f ∘ t) :=
      (partialHom_tseitin_iff H lam hdeg (X := Finset.univ) f).mpr fun v _ ↦ by
        rw [hext]; exact hy v
    exact ⟨{ toFun := y
             map_fun' := fun fn ↦ isEmptyElim fn
             map_rel' := fun R t ht ↦ hrel R (fun i ↦ ⟨t i, Finset.mem_univ _⟩) ht }⟩

/-! ### Definition 4.6: `ℓ`-Consistent and Robustly Consistent Partial Assignments -/

/-- **Definition 4.6 (part 1)**: A partial assignment `f : X → Γ` for `G(H, Γ, lam)` is
`ℓ`-consistent if it satisfies `C(W)` for every `W ⊆ V` with `|W| ≤ ℓ` and `δ(W) ⊆ X`. -/
def IsEllConsistent {V Γ : Type*} [Fintype V] [CommGroup Γ] {G : SimpleGraph V}
    (H : GraphOrientation G) (lam : V → Γ) (ℓ : ℕ) {X : Finset G.edgeSet} (f : X → Γ) : Prop :=
  ∀ W : Finset V, W.card ≤ ℓ → bdryEdges H W ⊆ X →
    bdryProd H W (extendOne X f) = ∏ v ∈ W, lam v

/-- Unfolding lemma for `IsEllConsistent`. -/
theorem isEllConsistent_iff {V Γ : Type*} [Fintype V] [CommGroup Γ] {G : SimpleGraph V}
    {H : GraphOrientation G} {lam : V → Γ} {ℓ : ℕ} {X : Finset G.edgeSet} {f : X → Γ} :
    IsEllConsistent H lam ℓ f ↔
      ∀ W : Finset V, W.card ≤ ℓ → bdryEdges H W ⊆ X →
        bdryProd H W (extendOne X f) = ∏ v ∈ W, lam v := Iff.rfl

/-- **Definition 4.6 (part 2)**: A partial assignment `f : X → Γ` is **robustly consistent** if
it is `(n / 3)`-consistent, where `n = |V(G)|`. -/
def IsRobustlyConsistent {V Γ : Type*} [Fintype V] [CommGroup Γ] {G : SimpleGraph V}
    (H : GraphOrientation G) (lam : V → Γ) {X : Finset G.edgeSet} (f : X → Γ) : Prop :=
  IsEllConsistent H lam (Fintype.card V / 3) f

/-- Unfolding lemma for `IsRobustlyConsistent`. -/
theorem isRobustlyConsistent_iff {V Γ : Type*} [Fintype V] [CommGroup Γ] {G : SimpleGraph V}
    {H : GraphOrientation G} {lam : V → Γ} {X : Finset G.edgeSet} {f : X → Γ} :
    IsRobustlyConsistent H lam f ↔
      ∀ W : Finset V, W.card ≤ Fintype.card V / 3 → bdryEdges H W ⊆ X →
        bdryProd H W (extendOne X f) = ∏ v ∈ W, lam v := Iff.rfl

/-- Down-closure of `IsEllConsistent` under restriction to subsets `Y ⊆ X`. -/
theorem IsEllConsistent.restrict {V Γ : Type*} [Fintype V] [CommGroup Γ] {G : SimpleGraph V}
    {H : GraphOrientation G} {lam : V → Γ} {ℓ : ℕ} {X Y : Finset G.edgeSet} (hYX : Y ⊆ X)
    {f : X → Γ} (hf : IsEllConsistent H lam ℓ f) :
    IsEllConsistent H lam ℓ (fun e : Y ↦ f ⟨e.1, hYX e.2⟩) := by
  intro W hW hWY
  have hcongr : bdryProd H W (extendOne Y (fun e : Y ↦ f ⟨e.1, hYX e.2⟩)) =
      bdryProd H W (extendOne X f) := by
    refine bdryProd_congr H W fun e he ↦ ?_
    rw [extendOne_of_mem _ (hWY he), extendOne_of_mem _ (hYX (hWY he))]
  rw [hcongr]
  exact hf W hW (hWY.trans hYX)

/-- Down-closure of `IsRobustlyConsistent`. -/
theorem IsRobustlyConsistent.restrict {V Γ : Type*} [Fintype V] [CommGroup Γ] {G : SimpleGraph V}
    {H : GraphOrientation G} {lam : V → Γ} {X Y : Finset G.edgeSet} (hYX : Y ⊆ X)
    {f : X → Γ} (hf : IsRobustlyConsistent H lam f) :
    IsRobustlyConsistent H lam (fun e : Y ↦ f ⟨e.1, hYX e.2⟩) :=
  IsEllConsistent.restrict hYX hf

/-- Every robustly consistent assignment on a graph with `|V| ≥ 3` and vertex degrees in `[1, 3]`
is a partial homomorphism of `tseitinStruct H lam`. -/
noncomputable def partialHomOfRobustlyConsistent {V Γ : Type*} [Fintype V] [CommGroup Γ]
    {G : SimpleGraph V} (H : GraphOrientation G) (lam : V → Γ) (hn : 3 ≤ Fintype.card V)
    (hdeg : let _ : DecidableRel G.Adj := Classical.decRel G.Adj
      ∀ v : V, 1 ≤ G.degree v ∧ G.degree v ≤ 3)
    {X : Finset G.edgeSet} (f : X → Γ) (hf : IsRobustlyConsistent H lam f) :
    let _ : (CosetLang Γ 3).Structure G.edgeSet := tseitinStruct H lam
    let _ : (CosetLang Γ 3).Structure Γ := cosetTemplate Γ 3
    PartialHom (CosetLang Γ 3) (B := G.edgeSet) (A := Γ) X :=
  let _ : (CosetLang Γ 3).Structure G.edgeSet := tseitinStruct H lam
  let _ : (CosetLang Γ 3).Structure Γ := cosetTemplate Γ 3
  { toFun := f
    map_rel' := (partialHom_tseitin_iff H lam hdeg f).mpr fun v hvX ↦ by
      have h1 : ({v} : Finset V).card ≤ Fintype.card V / 3 := by simp; omega
      simpa using hf {v} h1 hvX }

/-- Underlying function of `partialHomOfRobustlyConsistent` is `f`. -/
@[simp]
theorem partialHomOfRobustlyConsistent_toFun {V Γ : Type*} [Fintype V] [CommGroup Γ]
    {G : SimpleGraph V} (H : GraphOrientation G) (lam : V → Γ) (hn : 3 ≤ Fintype.card V)
    (hdeg : let _ : DecidableRel G.Adj := Classical.decRel G.Adj
      ∀ v : V, 1 ≤ G.degree v ∧ G.degree v ≤ 3)
    {X : Finset G.edgeSet} (f : X → Γ) (hf : IsRobustlyConsistent H lam f) :
    (partialHomOfRobustlyConsistent H lam hn hdeg f hf : X → Γ) = f := by
  unfold partialHomOfRobustlyConsistent
  rfl

/-- On a connected graph with `|V| ≥ 3`, the empty assignment is robustly consistent. -/
theorem isRobustlyConsistent_empty {V Γ : Type*} [Fintype V] [CommGroup Γ] {G : SimpleGraph V}
    (H : GraphOrientation G) (lam : V → Γ) (hconn : G.Connected) (hn : 3 ≤ Fintype.card V) :
    IsRobustlyConsistent H lam (X := (∅ : Finset G.edgeSet))
      (fun e ↦ (Finset.notMem_empty _ e.2).elim) := by
  intro W hW hbdry
  have hWemp : W = ∅ := by
    by_contra hne
    obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hnotUniv : W ≠ Finset.univ := by
      intro hU
      have hcard : W.card = Fintype.card V := by rw [hU, Finset.card_univ]
      omega
    obtain ⟨w, hw⟩ : ∃ w : V, w ∉ W := by
      by_contra hall
      push Not at hall
      exact hnotUniv (Finset.eq_univ_iff_forall.mpr hall)
    have hreach : ∀ {a c : V}, G.Walk a c → a ∈ W → c ∈ W := by
      intro a c p
      induction p with
      | nil => intro ha; exact ha
      | @cons a b _ hadj _ ih =>
        intro haW
        apply ih
        by_contra hbW
        let e : G.edgeSet := ⟨s(a, b), G.mem_edgeSet.mpr hadj⟩
        have heB : e ∈ bdryEdges H W := by
          rw [mem_bdryEdges]
          rcases Sym2.eq_iff.mp (H.mk_eq e) with ⟨ht, hh⟩ | ⟨ht, hh⟩
          · exact Or.inl ⟨ht ▸ haW, hh ▸ hbW⟩
          · exact Or.inr ⟨ht ▸ hbW, hh ▸ haW⟩
        exact Finset.notMem_empty e (hbdry heB)
    exact hw (hreach (hconn u w).some hu)
  subst hWemp
  simp

/-! ### Giant Component and Exact Characterization of Robust Consistency -/

/-- The subgraph of `G` obtained by deleting an edge set `X : Finset G.edgeSet`. -/
def delGraph {V : Type*} (G : SimpleGraph V) (X : Finset G.edgeSet) : SimpleGraph V :=
  G.deleteEdges (Subtype.val '' (X : Set G.edgeSet))

/-- Adjacency characterization in `delGraph G X`. -/
theorem delGraph_adj {V : Type*} {G : SimpleGraph V} {X : Finset G.edgeSet} {u v : V} :
    (delGraph G X).Adj u v ↔
      ∃ hadj : G.Adj u v, (⟨s(u, v), G.mem_edgeSet.mpr hadj⟩ : G.edgeSet) ∉ X := by
  simp only [delGraph, SimpleGraph.deleteEdges_adj, Set.mem_image, Finset.mem_coe]
  constructor
  · rintro ⟨hadj, hnot⟩
    exact ⟨hadj, fun hX ↦ hnot ⟨⟨s(u, v), G.mem_edgeSet.mpr hadj⟩, hX, rfl⟩⟩
  · rintro ⟨hadj, hnot⟩
    refine ⟨hadj, ?_⟩
    rintro ⟨e, heX, heq⟩
    have : e = ⟨s(u, v), G.mem_edgeSet.mpr hadj⟩ := Subtype.ext heq
    exact hnot (this ▸ heX)

/-- Connected component of vertex `v` in `delGraph G X` as a `Finset V`. -/
noncomputable def delComp {V : Type*} [Fintype V] (G : SimpleGraph V) (X : Finset G.edgeSet)
    (v : V) : Finset V :=
  let _ : DecidablePred (fun w : V ↦ (delGraph G X).Reachable v w) := Classical.decPred _
  Finset.univ.filter fun w ↦ (delGraph G X).Reachable v w

/-- Membership in `delComp G X v`. -/
@[simp]
theorem mem_delComp {V : Type*} [Fintype V] {G : SimpleGraph V} {X : Finset G.edgeSet} {v w : V} :
    w ∈ delComp G X v ↔ (delGraph G X).Reachable v w := by
  classical
  simp [delComp]

/-- `v ∈ delComp G X v`. -/
theorem self_mem_delComp {V : Type*} [Fintype V] (G : SimpleGraph V) (X : Finset G.edgeSet)
    (v : V) : v ∈ delComp G X v :=
  mem_delComp.mpr (SimpleGraph.Reachable.refl v)

/-- Two components `delComp G X u` and `delComp G X v` are equal iff `u` and `v` are reachable in
`delGraph G X`. -/
theorem delComp_eq_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {X : Finset G.edgeSet}
    {u v : V} : delComp G X u = delComp G X v ↔ (delGraph G X).Reachable u v := by
  constructor
  · intro h
    have hv : v ∈ delComp G X u := h ▸ self_mem_delComp G X v
    exact mem_delComp.mp hv
  · intro h
    ext w
    simp only [mem_delComp]
    exact ⟨fun huw ↦ h.symm.trans huw, fun hvw ↦ h.trans hvw⟩

/-- Distinct components `delComp G X u ≠ delComp G X v` are disjoint. -/
theorem disjoint_delComp_of_ne {V : Type*} [Fintype V] {G : SimpleGraph V} {X : Finset G.edgeSet}
    {u v : V} (h : delComp G X u ≠ delComp G X v) : Disjoint (delComp G X u) (delComp G X v) := by
  rw [Finset.disjoint_left]
  intro w hwu hwv
  exact h (delComp_eq_iff.mpr ((mem_delComp.mp hwu).trans (mem_delComp.mp hwv).symm))

/-- The boundary of any connected component of `delGraph G X` is contained in `X`. -/
theorem bdryEdges_delComp_subset {V : Type*} [Fintype V] {G : SimpleGraph V}
    (H : GraphOrientation G) (X : Finset G.edgeSet) (v : V) :
    bdryEdges H (delComp G X v) ⊆ X := by
  intro e he
  by_contra heX
  have hadj : (delGraph G X).Adj (H.tail e) (H.head e) := by
    rw [delGraph_adj]
    refine ⟨H.adj_tail_head e, ?_⟩
    have heq : (⟨s(H.tail e, H.head e), G.mem_edgeSet.mpr (H.adj_tail_head e)⟩ :
        G.edgeSet) = e := Subtype.ext (H.mk_eq e)
    rwa [heq]
  rcases (mem_bdryEdges).mp he with ⟨ht, hh⟩ | ⟨ht, hh⟩
  · exact hh (mem_delComp.mpr ((mem_delComp.mp ht).trans hadj.reachable))
  · exact ht (mem_delComp.mpr ((mem_delComp.mp hh).trans hadj.symm.reachable))

/-- In any `2`-vertex-connected graph `G`, every vertex has degree at least `2`. -/
theorem two_le_degree_of_isVertexConnected_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) (v : V) :
    let _ : DecidableRel G.Adj := Classical.decRel G.Adj
    2 ≤ G.degree v := by
  classical
  dsimp only
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  have hcard : 3 ≤ Fintype.card V := by
    have h := (SimpleGraph.isVertexConnected_iff.mp h2).1
    rw [ENat.card_eq_coe_fintype_card] at h
    exact_mod_cast h
  by_contra hlt
  have hle : G.degree v ≤ 1 := by omega
  have hcardN : (G.neighborFinset v).card ≤ 1 := by rwa [SimpleGraph.card_neighborFinset_eq_degree]
  let S : Set V := (G.neighborFinset v : Set V)
  have hS : S.encard < 2 := by
    rw [Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast (show (G.neighborFinset v).card < 2 by omega)
  have hconn := (SimpleGraph.isVertexConnected_iff.mp h2).2 hS
  have hvS : v ∈ Sᶜ := fun h ↦ G.loopless.irrefl v ((G.mem_neighborFinset v _).mp h)
  have hex : ∃ w : V, w ≠ v ∧ w ∉ G.neighborFinset v := by
    have hsub : (insert v (G.neighborFinset v)).card ≤ 2 := by
      have := Finset.card_insert_le v (G.neighborFinset v)
      omega
    have hne : insert v (G.neighborFinset v) ≠ Finset.univ := by
      intro hU
      have := congrArg Finset.card hU
      rw [Finset.card_univ] at this
      omega
    obtain ⟨w, hw⟩ : ∃ w : V, w ∉ insert v (G.neighborFinset v) := by
      by_contra hall
      push Not at hall
      exact hne (Finset.eq_univ_iff_forall.mpr hall)
    rw [Finset.mem_insert, not_or] at hw
    exact ⟨w, hw.1, hw.2⟩
  obtain ⟨w, hne, hwS⟩ := hex
  have hwalk := (hconn ⟨v, hvS⟩ ⟨w, hwS⟩).some
  cases hwalk with
  | nil => exact hne rfl
  | @cons _ u _ hadj _ => exact u.2 ((G.mem_neighborFinset v _).mpr hadj)

/-- Handshaking bound on `2`-connected graphs: if `Xhat ⊆ G.edgeFinset` leaves a vertex set `B`
covering all edges of `G.deleteEdges Xhat`, then `|V \ B| ≤ |Xhat|`. -/
theorem card_compl_le_of_cover {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) {Xhat : Finset (Sym2 V)} {B : Finset V}
    (hcov : ∀ u v : V, (G.deleteEdges (Xhat : Set (Sym2 V))).Adj u v → u ∈ B ∧ v ∈ B) :
    (Finset.univ \ B).card ≤ Xhat.card := by
  classical
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  have hdeg : ∀ v ∈ Finset.univ \ B, 2 ≤ G.degree v := fun v _ ↦
    two_le_degree_of_isVertexConnected_two h2 v
  have hsum_deg : 2 * (Finset.univ \ B).card ≤ ∑ v ∈ Finset.univ \ B, G.degree v := by
    calc 2 * (Finset.univ \ B).card = ∑ _v ∈ Finset.univ \ B, 2 := by simp [mul_comm]
      _ ≤ ∑ v ∈ Finset.univ \ B, G.degree v := Finset.sum_le_sum hdeg
  have hinc_sub : ∀ v ∈ Finset.univ \ B, G.incidenceFinset v ⊆ Xhat := by
    intro v hv e he
    have hvB : v ∉ B := (Finset.mem_sdiff.mp hv).2
    obtain ⟨heE, hve⟩ := SimpleGraph.mem_incidenceFinset.mp he
    by_contra heX
    obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp hve
    have hadjG : G.Adj v w := G.mem_edgeSet.mp (hw ▸ heE)
    have hadjD : (G.deleteEdges (Xhat : Set (Sym2 V))).Adj v w :=
      SimpleGraph.deleteEdges_adj.mpr ⟨hadjG, hw ▸ heX⟩
    exact hvB (hcov v w hadjD).1
  have hsum_inc : ∑ v ∈ Finset.univ \ B, G.degree v ≤ 2 * Xhat.card := by
    simp_rw [← G.card_incidenceFinset_eq_degree]
    calc ∑ v ∈ Finset.univ \ B, (G.incidenceFinset v).card
        ≤ ∑ v ∈ Finset.univ \ B, (Xhat.filter (fun e ↦ v ∈ e)).card := by
          refine Finset.sum_le_sum fun v hv ↦ Finset.card_le_card fun e he ↦
            Finset.mem_filter.mpr ⟨hinc_sub v hv he, (SimpleGraph.mem_incidenceFinset.mp he).2⟩
      _ = ∑ e ∈ Xhat, ((Finset.univ \ B).filter (fun v ↦ v ∈ e)).card := by
          simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
          exact Finset.sum_comm
      _ ≤ ∑ _e ∈ Xhat, 2 := by
          refine Finset.sum_le_sum fun e _ ↦ ?_
          refine Sym2.ind (fun a b ↦ ?_) e
          calc ((Finset.univ \ B).filter (fun v ↦ v ∈ s(a, b))).card
              ≤ ({a, b} : Finset V).card := Finset.card_le_card fun v hv ↦ by
                have hm := (Finset.mem_filter.mp hv).2
                rw [Sym2.mem_iff] at hm
                simp [hm]
            _ ≤ 2 := Finset.card_le_two
      _ = 2 * Xhat.card := by simp [mul_comm]
  omega

/-- **Giant-Component Lemma**: If `G` is `2`-connected and satisfies `IsClosedWithSlack G c slack`,
and `c * |X| + slack < |V| / 3`, then `delGraph G X` has a giant connected component `K₀` with
`|V \ K₀| < |V| / 3` (and hence `|V| / 3 < |K₀|`). -/
theorem exists_giantComponent_of_isClosedWithSlack {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (h2 : G.IsVertexConnected 2) {c slack : ℝ}
    (hclosed : IsClosedWithSlack G c slack)
    (X : Finset G.edgeSet) (hsmall : c * (X.card : ℝ) + slack < ((Fintype.card V / 3 : ℕ) : ℝ)) :
    ∃ v₀ : V, (Finset.univ \ delComp G X v₀).card < Fintype.card V / 3 ∧
      Fintype.card V / 3 < (delComp G X v₀).card := by
  classical
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  let Xsym : Finset (Sym2 V) := X.image Subtype.val
  have hXsym_sub : Xsym ⊆ G.edgeFinset := by
    intro e he
    obtain ⟨e', _, rfl⟩ := Finset.mem_image.mp he
    exact SimpleGraph.mem_edgeFinset.mpr e'.2
  have hXsym_card : Xsym.card = X.card := Finset.card_image_of_injective X Subtype.val_injective
  obtain ⟨Xhat, hX_sub, hXhat_sub, hXhat_card, hleaves⟩ :=
    (isClosedWithSlack_iff.mp hclosed) Xsym hXsym_sub
  have hXhat_lt : Xhat.card < Fintype.card V / 3 := by
    have hlt : (Xhat.card : ℝ) < ((Fintype.card V / 3 : ℕ) : ℝ) := by
      rw [hXsym_card] at hXhat_card
      linarith
    exact_mod_cast hlt
  have hE_ge_V : Fintype.card V ≤ G.edgeFinset.card := by
    have hsum := G.sum_degrees_eq_twice_card_edges
    have hdeg : 2 * Fintype.card V ≤ ∑ v : V, G.degree v := by
      calc 2 * Fintype.card V = ∑ _v : V, 2 := by simp [mul_comm]
        _ ≤ ∑ v : V, G.degree v := Finset.sum_le_sum fun v _ ↦
            two_le_degree_of_isVertexConnected_two h2 v
    omega
  rcases leavesEmptyOrTwoConnected_iff.mp hleaves with hemp | ⟨B, hB_ne, hB_2conn, hB_cov⟩
  · exfalso
    have hsub : G.edgeFinset ⊆ Xhat := by
      intro e he
      by_contra hnot
      have hnotmem := Finset.eq_empty_iff_forall_notMem.mp hemp e
      exact hnotmem ((@Finset.mem_sdiff _ (@Sym2.instDecidableEq V (Classical.decEq V))
        G.edgeFinset Xhat e).mpr ⟨he, hnot⟩)
    have hle := Finset.card_le_card hsub
    omega
  · obtain ⟨v₀, hv₀⟩ := hB_ne
    have hB_sub : B ⊆ delComp G X v₀ := by
      intro w hw
      rw [mem_delComp]
      have hconnB := (SimpleGraph.isVertexConnected_iff.mp hB_2conn).2 (s := ∅) (by simp)
      have hwalk := (hconnB ⟨⟨v₀, hv₀⟩, by simp⟩ ⟨⟨w, hw⟩, by simp⟩).some
      have hmap : ∀ {a b : ((∅ : Set (B : Set V))ᶜ : Set (B : Set V))},
          (((G.deleteEdges (Xhat : Set (Sym2 V))).induce (B : Set V)).induce (∅ : Set _ )ᶜ).Walk
            a b → (delGraph G X).Reachable a.1.1 b.1.1 := by
        intro a b p
        induction p with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons x y z hadj _ ih =>
          have hdel := SimpleGraph.deleteEdges_adj.mp hadj
          have hxy : (delGraph G X).Adj x.1.1 y.1.1 := by
            refine SimpleGraph.deleteEdges_adj.mpr ⟨hdel.1, ?_⟩
            rintro ⟨e', he', heq⟩
            exact hdel.2 (hX_sub (Finset.mem_image.mpr ⟨e', he', heq⟩))
          exact hxy.reachable.trans ih
      exact hmap hwalk
    have hcompl_le : (Finset.univ \ delComp G X v₀).card ≤ Xhat.card :=
      (Finset.card_le_card (Finset.sdiff_subset_sdiff Subset.rfl hB_sub)).trans
        (card_compl_le_of_cover h2 hB_cov)
    have hcompl_lt : (Finset.univ \ delComp G X v₀).card < Fintype.card V / 3 :=
      lt_of_le_of_lt hcompl_le hXhat_lt
    have hsum_card : (Finset.univ \ delComp G X v₀).card + (delComp G X v₀).card =
        Fintype.card V := by
      rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ]
    refine ⟨v₀, hcompl_lt, ?_⟩
    omega

/-- Any vertex set `W` with `bdryEdges H W ⊆ X` is closed under adjacency in `delGraph G X`, hence
is a union of connected components of `delGraph G X`. -/
theorem delComp_subset_of_bdry_subset {V : Type*} [Fintype V] {G : SimpleGraph V}
    (H : GraphOrientation G) {X : Finset G.edgeSet} {W : Finset V} (hbdry : bdryEdges H W ⊆ X)
    {v : V} (hv : v ∈ W) : delComp G X v ⊆ W := by
  intro w hw
  have hwalk := (mem_delComp.mp hw).some
  have hstep : ∀ {a b : V}, (delGraph G X).Walk a b → a ∈ W → b ∈ W := by
    intro a b p
    induction p with
    | nil => intro ha; exact ha
    | @cons x y _ hadj _ ih =>
      intro hx
      apply ih
      by_contra hy
      obtain ⟨hadjG, hnotX⟩ := delGraph_adj.mp hadj
      let e : G.edgeSet := ⟨s(x, y), G.mem_edgeSet.mpr hadjG⟩
      have heB : e ∈ bdryEdges H W := by
        rw [mem_bdryEdges]
        rcases Sym2.eq_iff.mp (H.mk_eq e) with ⟨ht, hh⟩ | ⟨ht, hh⟩
        · exact Or.inl ⟨ht ▸ hx, hh ▸ hy⟩
        · exact Or.inr ⟨ht ▸ hy, hh ▸ hx⟩
      exact hnotX (hbdry heB)
  exact hstep hwalk hv

/-- **Exact Small-Component Characterization of Robust Consistency**:
Whenever `delGraph G X` has a giant component `delComp G X v₀` with
`|V \ delComp G X v₀| ≤ |V| / 3 < |delComp G X v₀|`, a partial assignment `f : X → Γ` is robustly
consistent if and only if it satisfies `C(K)` for every non-giant component `K = delComp G X v`
(`v ∉ delComp G X v₀`). -/
theorem isRobustlyConsistent_iff_nonGiant {V Γ : Type*} [Fintype V] [DecidableEq V] [CommGroup Γ]
    {G : SimpleGraph V} (H : GraphOrientation G) (lam : V → Γ) {X : Finset G.edgeSet}
    {v₀ : V} (hcompl : (Finset.univ \ delComp G X v₀).card ≤ Fintype.card V / 3)
    (hgiant : Fintype.card V / 3 < (delComp G X v₀).card) (f : X → Γ) :
    IsRobustlyConsistent H lam f ↔
      ∀ v : V, v ∉ delComp G X v₀ →
        bdryProd H (delComp G X v) (extendOne X f) = ∏ w ∈ delComp G X v, lam w := by
  classical
  constructor
  · intro hf v hv
    have hsub : delComp G X v ⊆ Finset.univ \ delComp G X v₀ := by
      intro w hw
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, fun hw0 ↦ hv ?_⟩
      exact mem_delComp.mpr ((mem_delComp.mp hw0).trans (mem_delComp.mp hw).symm)
    have hcard : (delComp G X v).card ≤ Fintype.card V / 3 :=
      (Finset.card_le_card hsub).trans hcompl
    exact hf (delComp G X v) hcard (bdryEdges_delComp_subset H X v)
  · intro hcomp W hW hbdry
    let comps : Finset (Finset V) := W.image (delComp G X)
    have hW_eq : W = comps.biUnion id := by
      ext u
      simp only [comps, Finset.mem_biUnion, Finset.mem_image, id_eq]
      constructor
      · intro hu
        exact ⟨delComp G X u, ⟨u, hu, rfl⟩, self_mem_delComp G X u⟩
      · rintro ⟨K, ⟨v, hv, rfl⟩, huK⟩
        exact delComp_subset_of_bdry_subset H hbdry hv huK
    have hdisj : Set.PairwiseDisjoint (comps : Set (Finset V)) id := by
      intro K₁ hK₁ K₂ hK₂ hne
      obtain ⟨v₁, _, rfl⟩ := Finset.mem_image.mp hK₁
      obtain ⟨v₂, _, rfl⟩ := Finset.mem_image.mp hK₂
      exact disjoint_delComp_of_ne hne
    rw [hW_eq, ← prod_bdryProd_singleton, Finset.prod_biUnion hdisj, Finset.prod_biUnion hdisj]
    refine Finset.prod_congr rfl fun K hK ↦ ?_
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hK
    have hvnot : v ∉ delComp G X v₀ := by
      intro hv0
      have hsub : delComp G X v₀ ⊆ W := by
        rw [delComp_eq_iff.mpr (mem_delComp.mp hv0)]
        exact delComp_subset_of_bdry_subset H hbdry hv
      have := Finset.card_le_card hsub
      omega
    rw [prod_bdryProd_singleton]
    exact hcomp v hvnot

/-! ### Uniform 1-Edge Extension and Counting (Berkholz–Grohe Lemmas 4.4–4.6) -/

/-- The `1`-edge extension of `f : X → Γ` to `insert e X` assigning `γ` to `e`. -/
def extendEdge {α Γ : Type*} [DecidableEq α] {X : Finset α} (e : α) (f : X → Γ) (γ : Γ) :
    ↥(insert e X) → Γ :=
  fun x ↦ if hx : x.1 = e then γ else f ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hx⟩

/-- Value of `extendEdge` at the inserted edge `e`. -/
@[simp]
theorem extendEdge_self {α Γ : Type*} [DecidableEq α] {X : Finset α} (e : α) (f : X → Γ) (γ : Γ)
    (h : e ∈ insert e X := Finset.mem_insert_self e X) :
    extendEdge e f γ ⟨e, h⟩ = γ := by
  unfold extendEdge; simp

/-- Value of `extendEdge` at an existing edge `x ≠ e`. -/
@[simp]
theorem extendEdge_of_ne {α Γ : Type*} [DecidableEq α] {X : Finset α} {e : α} (f : X → Γ) (γ : Γ)
    {x : α} (hx : x ∈ insert e X) (hne : x ≠ e) :
    extendEdge e f γ ⟨x, hx⟩ = f ⟨x, (Finset.mem_insert.mp hx).resolve_left hne⟩ := by
  unfold extendEdge; simp [hne]

private theorem extendOne_extendEdge {α Γ : Type*} [DecidableEq α] [One Γ] {X : Finset α}
    {e : α} (he : e ∉ X) (f : X → Γ) (γ : Γ) (x : α) :
    extendOne (insert e X) (extendEdge e f γ) x = if x = e then γ else extendOne X f x := by
  by_cases hxe : x = e
  · subst hxe
    rw [extendOne_of_mem _ (Finset.mem_insert_self x X)]
    simp [extendEdge]
  · simp only [hxe, ↓reduceIte]
    by_cases hxX : x ∈ X
    · rw [extendOne_of_mem _ (Finset.mem_insert_of_mem hxX), extendOne_of_mem _ hxX]
      simp [extendEdge, hxe]
    · rw [extendOne_of_not_mem _ (by simp [hxe, hxX]), extendOne_of_not_mem _ hxX]

/-- How `bdryProd H W` changes when `extendOne X f` is extended at `e ∉ X` by `γ`. -/
private theorem bdryProd_extendEdge {V Γ : Type*} [Fintype V] [DecidableEq V] [CommGroup Γ]
    {G : SimpleGraph V} (H : GraphOrientation G) (W : Finset V) {X : Finset G.edgeSet}
    {e : G.edgeSet} (he : e ∉ X) (f : X → Γ) (γ : Γ) :
    bdryProd H W (extendOne (insert e X) (extendEdge e f γ)) =
      bdryProd H W (extendOne X f) *
        (if H.tail e ∈ W ∧ H.head e ∉ W then γ
         else if H.tail e ∉ W ∧ H.head e ∈ W then γ⁻¹ else 1) := by
  classical
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  let δ : G.edgeSet → Γ := fun x ↦ if x = e then γ else 1
  have hfun : extendOne (insert e X) (extendEdge e f γ) = fun x ↦ extendOne X f x * δ x := by
    funext x
    rw [extendOne_extendEdge he f γ x]
    by_cases hxe : x = e
    · subst hxe; simp [δ, extendOne_of_not_mem f he]
    · simp [δ, hxe]
  rw [hfun, bdryProd_mul]
  congr 1
  rw [bdryProd_eq_prod_zpow]
  rw [Finset.prod_eq_single e]
  · simp only [δ, ↓reduceIte]
    by_cases ht : H.tail e ∈ W <;> by_cases hh : H.head e ∈ W <;> simp [ht, hh]
  · intro x _ hne; simp [δ, hne]
  · intro h; exact absurd (Finset.mem_univ e) h

/-- Splitting of connected components when deleting a single edge `e = s(u, w)` from `delGraph G X`:
every vertex reachable from `x` in `delGraph G X` is reachable from `x`, `u`, or `w` in
`delGraph G (insert e X)`. -/
private theorem reachable_insert_cases {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {X : Finset G.edgeSet} (e : G.edgeSet) {u w : V} (he : s(u, w) = e.1) {x y : V}
    (hxy : (delGraph G X).Reachable x y) :
    (delGraph G (insert e X)).Reachable x y ∨
      ((delGraph G (insert e X)).Reachable x u ∧ (delGraph G (insert e X)).Reachable w y) ∨
      ((delGraph G (insert e X)).Reachable x w ∧ (delGraph G (insert e X)).Reachable u y) := by
  obtain ⟨p⟩ := hxy
  induction p with
  | nil => exact Or.inl (SimpleGraph.Reachable.refl _)
  | @cons a b c hadj _ ih =>
    obtain ⟨hadjG, hnotX⟩ := delGraph_adj.mp hadj
    by_cases hab : s(a, b) = e.1
    · have hab_uw : (a = u ∧ b = w) ∨ (a = w ∧ b = u) := Sym2.eq_iff.mp (hab.trans he.symm)
      rcases hab_uw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases ih with h1 | ⟨_, h2⟩ | ⟨_, h2⟩
        · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl a, h1⟩)
        · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl a, h2⟩)
        · exact Or.inl h2
      · rcases ih with h1 | ⟨_, h2⟩ | ⟨_, h2⟩
        · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.refl a, h1⟩)
        · exact Or.inl h2
        · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.refl a, h2⟩)
    · have hab' : (delGraph G (insert e X)).Adj a b := by
        rw [delGraph_adj]
        refine ⟨hadjG, fun hmem ↦ ?_⟩
        rcases Finset.mem_insert.mp hmem with heq | hX
        · exact hab (congrArg Subtype.val heq)
        · exact hnotX hX
      rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl (hab'.reachable.trans h1)
      · exact Or.inr (Or.inl ⟨hab'.reachable.trans h1, h2⟩)
      · exact Or.inr (Or.inr ⟨hab'.reachable.trans h1, h2⟩)

/-- **Uniform `1`-Edge Extension Counting Theorem** (generalizing Lemmas 4.4–4.6 of
[Berkholz–Grohe 2017] to arbitrary giant-component contexts):
Suppose `e ∉ X` and `delGraph G (insert e X)` has a giant component `delComp G (insert e X) v₀`
with `|V \ delComp G (insert e X) v₀| ≤ |V| / 3 < |delComp G (insert e X) v₀|`.
Then for EVERY robustly consistent `f : X → Γ`:
- If `H.tail e` and `H.head e` are still reachable in `delGraph G (insert e X)`, EVERY `γ : Γ`
  gives a robustly consistent extension of `f` to `insert e X` (count `= |Γ|`).
- Otherwise (`e` is a bridge of `delGraph G X`), there is a UNIQUE `γ : Γ` giving a robustly
  consistent extension of `f` to `insert e X` (count `= 1`). -/
theorem card_robustlyConsistent_extensions {V Γ : Type*} [Fintype V] [DecidableEq V] [Fintype Γ]
    [CommGroup Γ] {G : SimpleGraph V} (H : GraphOrientation G) (lam : V → Γ)
    {X : Finset G.edgeSet} {e : G.edgeSet} (he : e ∉ X)
    {v₀ : V}
    (hcompl : (Finset.univ \ delComp G (insert e X) v₀).card ≤ Fintype.card V / 3)
    (hgiant : Fintype.card V / 3 < (delComp G (insert e X) v₀).card)
    {f : X → Γ} (hf : IsRobustlyConsistent H lam f) :
    let _ : DecidablePred (fun γ : Γ ↦ IsRobustlyConsistent H lam (extendEdge e f γ)) :=
      Classical.decPred _
    let _ : Decidable ((delGraph G (insert e X)).Reachable (H.tail e) (H.head e)) :=
      Classical.dec _
    (Finset.univ.filter (fun γ : Γ ↦ IsRobustlyConsistent H lam (extendEdge e f γ))).card =
      if (delGraph G (insert e X)).Reachable (H.tail e) (H.head e) then Fintype.card Γ else 1 := by
  classical
  dsimp only
  let X' := insert e X
  let u := H.tail e
  let w := H.head e
  have hsub_K0 : delComp G X' v₀ ⊆ delComp G X v₀ := by
    intro x hx
    rw [mem_delComp] at hx ⊢
    exact hx.mono (SimpleGraph.deleteEdges_anti (by
      rintro a ⟨e', he', rfl⟩; exact ⟨e', Finset.mem_insert_of_mem he', rfl⟩))
  have hcompl0 : (Finset.univ \ delComp G X v₀).card ≤ Fintype.card V / 3 :=
    (Finset.card_le_card (Finset.sdiff_subset_sdiff Subset.rfl hsub_K0)).trans hcompl
  have hgiant0 : Fintype.card V / 3 < (delComp G X v₀).card :=
    lt_of_lt_of_le hgiant (Finset.card_le_card hsub_K0)
  have hf_ng := (isRobustlyConsistent_iff_nonGiant H lam hcompl0 hgiant0 f).mp hf
  have hreach_mono : ∀ {a b : V}, (delGraph G X').Reachable a b → (delGraph G X).Reachable a b :=
    fun h ↦ h.mono (SimpleGraph.deleteEdges_anti (by
      rintro a ⟨e', he', rfl⟩; exact ⟨e', Finset.mem_insert_of_mem he', rfl⟩))
  split_ifs with hbr
  · have hcomp_eq : ∀ v : V, delComp G (insert e X) v = delComp G X v := by
      intro v
      ext x
      simp only [mem_delComp]
      refine ⟨hreach_mono, fun hvx ↦ ?_⟩
      rcases reachable_insert_cases e (H.mk_eq e) hvx with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h1
      · exact (h1.trans hbr).trans h2
      · exact (h1.trans hbr.symm).trans h2
    have hall : ∀ γ : Γ, IsRobustlyConsistent H lam (extendEdge e f γ) := by
      intro γ
      rw [isRobustlyConsistent_iff_nonGiant H lam hcompl hgiant]
      intro v hv
      rw [hcomp_eq v]
      rw [hcomp_eq v₀] at hv
      rw [bdryProd_extendEdge H _ he f γ]
      have hsame : (u ∈ delComp G X v ↔ w ∈ delComp G X v) := by
        simp only [mem_delComp]
        exact ⟨fun hu ↦ hu.trans (hreach_mono hbr), fun hw ↦ hw.trans (hreach_mono hbr.symm)⟩
      have h1 : ¬ (u ∈ delComp G X v ∧ w ∉ delComp G X v) := fun ⟨hu, hw⟩ ↦ hw (hsame.mp hu)
      have h2 : ¬ (u ∉ delComp G X v ∧ w ∈ delComp G X v) := fun ⟨hu, hw⟩ ↦ hu (hsame.mpr hw)
      simp only [u, w] at h1 h2
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1), ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
        mul_one]
      exact hf_ng v hv
    have hfilt : Finset.univ.filter (fun γ : Γ ↦ IsRobustlyConsistent H lam (extendEdge e f γ)) =
        Finset.univ := Finset.filter_eq_self.mpr fun γ _ ↦ hall γ
    rw [hfilt, Finset.card_univ]
  · have huw_X : (delGraph G X).Reachable u w := by
      have hadj : (delGraph G X).Adj u w := by
        rw [delGraph_adj]
        refine ⟨H.adj_tail_head e, ?_⟩
        have heq : (⟨s(u, w), G.mem_edgeSet.mpr (H.adj_tail_head e)⟩ : G.edgeSet) = e :=
          Subtype.ext (H.mk_eq e)
        rwa [heq]
      exact hadj.reachable
    -- Every component of `G \ X` other than `delComp G X u` is unchanged in `G \ X'`.
    have hcomp_other :
        ∀ v : V, ¬ (delGraph G X).Reachable u v → delComp G X' v = delComp G X v := by
      intro v hnu
      ext x
      simp only [mem_delComp]
      refine ⟨hreach_mono, fun hvx ↦ ?_⟩
      rcases reachable_insert_cases e (H.mk_eq e) hvx with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
      · exact h1
      · exact False.elim (hnu (hreach_mono h1).symm)
      · exact False.elim (hnu (huw_X.trans (hreach_mono h1).symm))
    -- `delComp G X u` splits into the disjoint union `delComp G X' u ∪ delComp G X' w`.
    have hdisj_uw : Disjoint (delComp G X' u) (delComp G X' w) :=
      disjoint_delComp_of_ne (fun h ↦ hbr (delComp_eq_iff.mp h))
    have hsplit : delComp G X u = delComp G X' u ∪ delComp G X' w := by
      ext x
      simp only [Finset.mem_union, mem_delComp]
      constructor
      · intro hux
        rcases reachable_insert_cases e (H.mk_eq e) hux with h1 | ⟨_, h2⟩ | ⟨h1, _⟩
        · exact Or.inl h1
        · exact Or.inr h2
        · exact False.elim (hbr h1)
      · rintro (hux | hwx)
        · exact hreach_mono hux
        · exact huw_X.trans (hreach_mono hwx)
    -- Every `v ∉ delComp G X' v₀` with `v ∉ delComp G X u` is unaffected by `γ`.
    have hother_sat : ∀ (γ : Γ) (v : V), v ∉ delComp G X' v₀ → ¬ (delGraph G X).Reachable u v →
        bdryProd H (delComp G X' v) (extendOne X' (extendEdge e f γ)) =
          ∏ x ∈ delComp G X' v, lam x := by
      intro γ v hv hnu
      rw [hcomp_other v hnu]
      have hu_not : u ∉ delComp G X v := fun h ↦ hnu (mem_delComp.mp h).symm
      have hw_not : w ∉ delComp G X v := fun h ↦ hnu (huw_X.trans (mem_delComp.mp h).symm)
      rw [bdryProd_extendEdge H _ he f γ]
      simp only [u, w] at hu_not hw_not
      have h1 : ¬ (H.tail e ∈ delComp G X v ∧ H.head e ∉ delComp G X v) := fun h ↦ hu_not h.1
      have h2 : ¬ (H.tail e ∉ delComp G X v ∧ H.head e ∈ delComp G X v) := fun h ↦ hw_not h.2
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1), ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
        mul_one]
      have hv0 : v ∉ delComp G X v₀ := by
        intro hv0
        have hv0' : (delGraph G X).Reachable v₀ v := mem_delComp.mp hv0
        have hv0u : ¬ (delGraph G X).Reachable u v₀ := fun h ↦ hnu (h.trans hv0')
        have hcomp_v0 : delComp G X' v₀ = delComp G X v₀ := hcomp_other v₀ hv0u
        exact hv (hcomp_v0 ▸ hv0)
      exact hf_ng v hv0
    -- Helper: `bdryProd` on `delComp G X' u` multiplies by `γ`, on `delComp G X' w` by `γ⁻¹`.
    have hbdry_u : ∀ γ : Γ, bdryProd H (delComp G X' u) (extendOne X' (extendEdge e f γ)) =
        bdryProd H (delComp G X' u) (extendOne X f) * γ := by
      intro γ
      rw [bdryProd_extendEdge H _ he f γ]
      have hu_in : H.tail e ∈ delComp G X' u := self_mem_delComp G X' u
      have hw_out : H.head e ∉ delComp G X' u := fun h ↦ hbr (mem_delComp.mp h)
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hu_in, hw_out⟩ h)]
    have hbdry_w : ∀ γ : Γ, bdryProd H (delComp G X' w) (extendOne X' (extendEdge e f γ)) =
        bdryProd H (delComp G X' w) (extendOne X f) * γ⁻¹ := by
      intro γ
      rw [bdryProd_extendEdge H _ he f γ]
      have hu_out : H.tail e ∉ delComp G X' w := fun h ↦ hbr (mem_delComp.mp h).symm
      have hw_in : H.head e ∈ delComp G X' w := self_mem_delComp G X' w
      have h1 : ¬ (H.tail e ∈ delComp G X' w ∧ H.head e ∉ delComp G X' w) := fun h ↦ hu_out h.1
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
        ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hu_out, hw_in⟩ h)]
    -- Split by whether `u` lies in the giant component `delComp G X v₀`.
    by_cases hu_giant : u ∈ delComp G X v₀
    · -- `delComp G X v₀ = delComp G X u = delComp G X' u ∪ delComp G X' w`.
      have hv0_mem : v₀ ∈ delComp G X' u ∪ delComp G X' w := by
        rw [← hsplit, mem_delComp]
        exact (mem_delComp.mp hu_giant).symm
      rcases Finset.mem_union.mp hv0_mem with hv0u | hv0w
      · -- `delComp G X' v₀ = delComp G X' u`, so `delComp G X' w` is the unique new non-giant!
        have hK0_eq : delComp G X' v₀ = delComp G X' u :=
          delComp_eq_iff.mpr (mem_delComp.mp hv0u).symm
        let γ₀ : Γ := (∏ x ∈ delComp G X' w, lam x)⁻¹ * bdryProd H (delComp G X' w) (extendOne X f)
        have huniq : ∀ γ : Γ, IsRobustlyConsistent H lam (extendEdge e f γ) ↔ γ = γ₀ := by
          intro γ
          rw [isRobustlyConsistent_iff_nonGiant H lam hcompl hgiant]
          constructor
          · intro hsat
            have hw_not : w ∉ delComp G X' v₀ := by
              rw [hK0_eq]; exact fun h ↦ hbr (mem_delComp.mp h)
            have hw_eq := hsat w hw_not
            rw [hbdry_w] at hw_eq
            have hinv : γ⁻¹ = (bdryProd H (delComp G X' w) (extendOne X f))⁻¹ *
                ∏ x ∈ delComp G X' w, lam x := eq_inv_mul_of_mul_eq hw_eq
            have hγ := congrArg Inv.inv hinv
            simp only [inv_inv, mul_inv_rev] at hγ
            exact hγ
          · rintro rfl v hv
            by_cases hvu : (delGraph G X).Reachable u v
            · have hv_mem : v ∈ delComp G X' u ∪ delComp G X' w := by
                rw [← hsplit]; exact mem_delComp.mpr hvu
              rcases Finset.mem_union.mp hv_mem with h1 | h2
              · exact False.elim (hv (hK0_eq.symm ▸ h1))
              · have hveq : delComp G X' v = delComp G X' w :=
                  delComp_eq_iff.mpr (mem_delComp.mp h2).symm
                rw [hveq, hbdry_w]
                simp [γ₀]
            · exact hother_sat γ₀ v hv hvu
        have hfilt : Finset.univ.filter
            (fun γ : Γ ↦ IsRobustlyConsistent H lam (extendEdge e f γ)) = {γ₀} := by
          ext γ; simp [huniq]
        rw [hfilt, Finset.card_singleton]
      · -- `delComp G X' v₀ = delComp G X' w`, so `delComp G X' u` is the unique new non-giant!
        have hK0_eq : delComp G X' v₀ = delComp G X' w :=
          delComp_eq_iff.mpr (mem_delComp.mp hv0w).symm
        let γ₀ : Γ := (bdryProd H (delComp G X' u) (extendOne X f))⁻¹ * ∏ x ∈ delComp G X' u, lam x
        have huniq : ∀ γ : Γ, IsRobustlyConsistent H lam (extendEdge e f γ) ↔ γ = γ₀ := by
          intro γ
          rw [isRobustlyConsistent_iff_nonGiant H lam hcompl hgiant]
          constructor
          · intro hsat
            have hu_not : u ∉ delComp G X' v₀ := by
              rw [hK0_eq]; exact fun h ↦ hbr (mem_delComp.mp h).symm
            have hu_eq := hsat u hu_not
            rw [hbdry_u] at hu_eq
            exact eq_inv_mul_of_mul_eq hu_eq
          · rintro rfl v hv
            by_cases hvu : (delGraph G X).Reachable u v
            · have hv_mem : v ∈ delComp G X' u ∪ delComp G X' w := by
                rw [← hsplit]; exact mem_delComp.mpr hvu
              rcases Finset.mem_union.mp hv_mem with h1 | h2
              · have hveq : delComp G X' v = delComp G X' u :=
                  delComp_eq_iff.mpr (mem_delComp.mp h1).symm
                rw [hveq, hbdry_u]
                simp [γ₀]
              · exact False.elim (hv (hK0_eq.symm ▸ h2))
            · exact hother_sat γ₀ v hv hvu
        have hfilt : Finset.univ.filter
            (fun γ : Γ ↦ IsRobustlyConsistent H lam (extendEdge e f γ)) = {γ₀} := by
          ext γ; simp [huniq]
        rw [hfilt, Finset.card_singleton]
    · -- `u ∉ delComp G X v₀`, so `delComp G X u` is already non-giant and satisfies `C(...)`.
      have hsat_C : bdryProd H (delComp G X u) (extendOne X f) = ∏ x ∈ delComp G X u, lam x :=
        hf_ng u hu_giant
      have hprod_split :
          bdryProd H (delComp G X' u) (extendOne X f) *
            bdryProd H (delComp G X' w) (extendOne X f) =
          (∏ x ∈ delComp G X' u, lam x) * (∏ x ∈ delComp G X' w, lam x) := by
        rw [← bdryProd_union_disjoint H hdisj_uw, ← Finset.prod_union hdisj_uw, ← hsplit]
        exact hsat_C
      have hu_not0 : u ∉ delComp G X' v₀ := fun h ↦ hu_giant (hsub_K0 h)
      let γ₀ : Γ := (bdryProd H (delComp G X' u) (extendOne X f))⁻¹ * ∏ x ∈ delComp G X' u, lam x
      have huniq : ∀ γ : Γ, IsRobustlyConsistent H lam (extendEdge e f γ) ↔ γ = γ₀ := by
        intro γ
        rw [isRobustlyConsistent_iff_nonGiant H lam hcompl hgiant]
        constructor
        · intro hsat
          have hu_eq := hsat u hu_not0
          rw [hbdry_u] at hu_eq
          exact eq_inv_mul_of_mul_eq hu_eq
        · rintro rfl v hv
          by_cases hvu : (delGraph G X).Reachable u v
          · have hv_mem : v ∈ delComp G X' u ∪ delComp G X' w := by
              rw [← hsplit]; exact mem_delComp.mpr hvu
            rcases Finset.mem_union.mp hv_mem with h1 | h2
            · have hveq : delComp G X' v = delComp G X' u :=
                delComp_eq_iff.mpr (mem_delComp.mp h1).symm
              rw [hveq, hbdry_u]
              simp [γ₀]
            · have hveq : delComp G X' v = delComp G X' w :=
                delComp_eq_iff.mpr (mem_delComp.mp h2).symm
              rw [hveq, hbdry_w]
              have hinv_u : bdryProd H (delComp G X' u) (extendOne X f) * γ₀ =
                  ∏ x ∈ delComp G X' u, lam x := by simp [γ₀]
              have hmul : (bdryProd H (delComp G X' u) (extendOne X f) * γ₀) *
                  (bdryProd H (delComp G X' w) (extendOne X f) * γ₀⁻¹) =
                  (∏ x ∈ delComp G X' u, lam x) * (∏ x ∈ delComp G X' w, lam x) := by
                calc (bdryProd H (delComp G X' u) (extendOne X f) * γ₀) *
                      (bdryProd H (delComp G X' w) (extendOne X f) * γ₀⁻¹)
                    = bdryProd H (delComp G X' u) (extendOne X f) *
                        bdryProd H (delComp G X' w) (extendOne X f) * (γ₀ * γ₀⁻¹) := by ac_rfl
                  _ = bdryProd H (delComp G X' u) (extendOne X f) *
                        bdryProd H (delComp G X' w) (extendOne X f) := by simp
                  _ = (∏ x ∈ delComp G X' u, lam x) * (∏ x ∈ delComp G X' w, lam x) := hprod_split
              rw [hinv_u] at hmul
              exact mul_left_cancel hmul
          · exact hother_sat γ₀ v hv hvu
      have hfilt : Finset.univ.filter
          (fun γ : Γ ↦ IsRobustlyConsistent H lam (extendEdge e f γ)) = {γ₀} := by
        ext γ; simp [huniq]
      rw [hfilt, Finset.card_singleton]

/-- Immediate corollary: every robustly consistent assignment `f : X → Γ` extends to `insert e X`
whenever `insert e X` leaves a giant component of size `> |V| / 3` (complement `≤ |V| / 3`). -/
theorem exists_robustlyConsistent_extension {V Γ : Type*} [Fintype V] [DecidableEq V] [Finite Γ]
    [CommGroup Γ] {G : SimpleGraph V} (H : GraphOrientation G) (lam : V → Γ)
    {X : Finset G.edgeSet} {e : G.edgeSet} (he : e ∉ X)
    {v₀ : V}
    (hcompl : (Finset.univ \ delComp G (insert e X) v₀).card ≤ Fintype.card V / 3)
    (hgiant : Fintype.card V / 3 < (delComp G (insert e X) v₀).card)
    {f : X → Γ} (hf : IsRobustlyConsistent H lam f) :
    ∃ g : ↥(insert e X) → Γ,
      IsRobustlyConsistent H lam g ∧
      (fun x : X ↦ g ⟨x.1, Finset.mem_insert_of_mem x.2⟩) = f := by
  classical
  let _ : Fintype Γ := Fintype.ofFinite Γ
  have hcard := card_robustlyConsistent_extensions H lam he hcompl hgiant hf
  have hpos : 0 < (Finset.univ.filter (fun γ : Γ ↦
      IsRobustlyConsistent H lam (extendEdge e f γ))).card := by
    rw [hcard]
    split_ifs
    · exact Fintype.card_pos
    · omega
  obtain ⟨γ, hγ⟩ := Finset.card_pos.mp hpos
  refine ⟨extendEdge e f γ, (Finset.mem_filter.mp hγ).2, funext fun x ↦ ?_⟩
  have hne : x.1 ≠ e := fun h ↦ he (h ▸ x.2)
  exact dite_eq_right_of_eq_false (eq_false hne)

/-- Extension from `Y ⊆ X` to `X` whenever `X` still leaves a giant component in `delGraph G X`
(used for Lemma 4.7, Lemma 4.8, and Lemma 4.11). -/
theorem exists_robustlyConsistent_extension_subset {V Γ : Type*} [Fintype V] [DecidableEq V]
    [Finite Γ] [CommGroup Γ] {G : SimpleGraph V} (H : GraphOrientation G) (lam : V → Γ)
    {Y X : Finset G.edgeSet} (hYX : Y ⊆ X) {v₀ : V}
    (hcompl : (Finset.univ \ delComp G X v₀).card ≤ Fintype.card V / 3)
    (hgiant : Fintype.card V / 3 < (delComp G X v₀).card)
    {f : Y → Γ} (hf : IsRobustlyConsistent H lam f) :
    ∃ g : X → Γ, IsRobustlyConsistent H lam g ∧ (fun x : Y ↦ g ⟨x.1, hYX x.2⟩) = f := by
  classical
  suffices h : ∀ (d : ℕ) (Y : Finset G.edgeSet) (hYX : Y ⊆ X) (_ : (X \ Y).card = d)
      (f : Y → Γ), IsRobustlyConsistent H lam f →
      ∃ g : X → Γ, IsRobustlyConsistent H lam g ∧ (fun x : Y ↦ g ⟨x.1, hYX x.2⟩) = f from
    h (X \ Y).card Y hYX rfl f hf
  intro d
  induction d with
  | zero =>
    intro Y hYX hd f hf
    have hEq : Y = X := Finset.Subset.antisymm hYX
      (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hd))
    subst hEq; exact ⟨f, hf, rfl⟩
  | succ d ih =>
    intro Y hYX hd f hf
    obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < (X \ Y).card)
    have heX : e ∈ X := (Finset.mem_sdiff.mp he).1
    have heY : e ∉ Y := (Finset.mem_sdiff.mp he).2
    have hY'X : insert e Y ⊆ X := Finset.insert_subset heX hYX
    have hsub_K : delComp G X v₀ ⊆ delComp G (insert e Y) v₀ := by
      intro x hx
      rw [mem_delComp] at hx ⊢
      exact hx.mono (SimpleGraph.deleteEdges_anti (by
        rintro a ⟨e', he', rfl⟩; exact ⟨e', hY'X he', rfl⟩))
    have hcompl' : (Finset.univ \ delComp G (insert e Y) v₀).card ≤ Fintype.card V / 3 :=
      (Finset.card_le_card (Finset.sdiff_subset_sdiff Subset.rfl hsub_K)).trans hcompl
    have hgiant' : Fintype.card V / 3 < (delComp G (insert e Y) v₀).card :=
      lt_of_lt_of_le hgiant (Finset.card_le_card hsub_K)
    obtain ⟨f', hf', hres'⟩ := exists_robustlyConsistent_extension H lam heY hcompl' hgiant' hf
    have hd' : (X \ insert e Y).card = d := by
      have hEq : X \ insert e Y = (X \ Y).erase e := by ext x; simp; tauto
      rw [hEq, Finset.card_erase_of_mem he, hd]; rfl
    obtain ⟨g, hg, hres⟩ := ih (insert e Y) hY'X hd' f' hf'
    exact ⟨g, hg, funext fun x ↦ (congrFun hres ⟨x.1, Finset.mem_insert_of_mem x.2⟩).trans
      (congrFun hres' x)⟩

end Papers.arxiv_2407_09097
