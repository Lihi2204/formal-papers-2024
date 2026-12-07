module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diane Castonguay, Elisângela S. Dias,
   Fernanda N. Mesquita, Julliano R. Nascimento, "Computing a 3-role assignment is
   polynomial-time solvable on complementary prisms", arXiv:2402.06068 (v1),
   https://arxiv.org/abs/2402.06068v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2402_06068.Defs

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.FinCases

/-!
# Complementary Prisms Without a 3-Role Assignment

Formalizes the structural graph-class predicates for complete bipartite components and star unions
together with the impossibility results showing which complementary prisms do not admit a
3-role assignment, under standard Lean axioms.

## Main declarations

* `IsCompleteBipartiteGraph`, `IsStarGraph`, `EveryNontrivialComponentCompleteBipartite`,
  `EveryComponentStar`, `IsIsolatedPlusStar`, `IsK2PlusStar`, `IsTwoStarsGeTwo`
* `not_hasKRoleAssignment_three_complete`, `not_hasKRoleAssignment_three_bot`
* `not_hasKRoleAssignment_three_of_isolated_completeBipartite`
* `not_hasKRoleAssignment_three_copiesK2`
* `not_hasKRoleAssignment_three_of_stars_ge_two`

## Source correspondence

Corresponds to `prisma_polinimial-dmtcs.tex` (`arXiv:2402.06068v1`,
Section 3, Lemmas 3.1, 3.2, 3.3, and 3.4).
-/

public section

namespace Papers.arxiv_2402_06068

open SimpleGraph

/-! ### 1. Graph-Class Predicates and Structural Equivalences -/

section GraphClasses

/-- `G` is isomorphic to a complete bipartite graph `K_{n,m}` with `n, m ≥ 1`. -/
@[expose] def IsCompleteBipartiteGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ n m : ℕ, 1 ≤ n ∧ 1 ≤ m ∧ Nonempty (G ≃g completeBipartiteGraph (Fin n) (Fin m))

theorem isCompleteBipartiteGraph_def {V : Type*} (G : SimpleGraph V) :
    IsCompleteBipartiteGraph G =
      ∃ n m : ℕ, 1 ≤ n ∧ 1 ≤ m ∧ Nonempty (G ≃g completeBipartiteGraph (Fin n) (Fin m)) := rfl

@[simp, grind =]
theorem isCompleteBipartiteGraph_iff {V : Type*} {G : SimpleGraph V} :
    IsCompleteBipartiteGraph G ↔
      ∃ n m : ℕ, 1 ≤ n ∧ 1 ≤ m ∧ Nonempty (G ≃g completeBipartiteGraph (Fin n) (Fin m)) :=
  Iff.rfl

/-- `G` is isomorphic to a star graph `K_{1,m}` with `m ≥ 1`. -/
@[expose] def IsStarGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ m : ℕ, 1 ≤ m ∧ Nonempty (G ≃g completeBipartiteGraph (Fin 1) (Fin m))

theorem isStarGraph_def {V : Type*} (G : SimpleGraph V) :
    IsStarGraph G =
      ∃ m : ℕ, 1 ≤ m ∧ Nonempty (G ≃g completeBipartiteGraph (Fin 1) (Fin m)) := rfl

@[simp, grind =]
theorem isStarGraph_iff {V : Type*} {G : SimpleGraph V} :
    IsStarGraph G ↔
      ∃ m : ℕ, 1 ≤ m ∧ Nonempty (G ≃g completeBipartiteGraph (Fin 1) (Fin m)) := Iff.rfl

/-- Every nontrivial connected component of `G` is isomorphic to `K_{n,m}` with `n, m ≥ 1`. -/
@[expose] def EveryNontrivialComponentCompleteBipartite {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ C : G.ConnectedComponent, Nontrivial C → IsCompleteBipartiteGraph C.toSimpleGraph

theorem everyNontrivialComponentCompleteBipartite_def {V : Type*} (G : SimpleGraph V) :
    EveryNontrivialComponentCompleteBipartite G =
      ∀ C : G.ConnectedComponent, Nontrivial C → IsCompleteBipartiteGraph C.toSimpleGraph := rfl

@[simp, grind =]
theorem everyNontrivialComponentCompleteBipartite_iff {V : Type*} {G : SimpleGraph V} :
    EveryNontrivialComponentCompleteBipartite G ↔
      ∀ C : G.ConnectedComponent, Nontrivial C → IsCompleteBipartiteGraph C.toSimpleGraph :=
  Iff.rfl

/-- Every connected component of `G` is isomorphic to a star graph `K_{1,m}` with `m ≥ 1`. -/
@[expose] def EveryComponentStar {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ C : G.ConnectedComponent, IsStarGraph C.toSimpleGraph

theorem everyComponentStar_def {V : Type*} (G : SimpleGraph V) :
    EveryComponentStar G = ∀ C : G.ConnectedComponent, IsStarGraph C.toSimpleGraph := rfl

@[simp, grind =]
theorem everyComponentStar_iff {V : Type*} {G : SimpleGraph V} :
    EveryComponentStar G ↔ ∀ C : G.ConnectedComponent, IsStarGraph C.toSimpleGraph := Iff.rfl

/-- `G` is isomorphic to `K₁ ⊕g K_{1,m}` with `m ≥ 1`. -/
@[expose] def IsIsolatedPlusStar {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ m : ℕ, 1 ≤ m ∧
    Nonempty (G ≃g completeGraph (Fin 1) ⊕g completeBipartiteGraph (Fin 1) (Fin m))

theorem isIsolatedPlusStar_def {V : Type*} (G : SimpleGraph V) :
    IsIsolatedPlusStar G = ∃ m : ℕ, 1 ≤ m ∧
      Nonempty (G ≃g completeGraph (Fin 1) ⊕g completeBipartiteGraph (Fin 1) (Fin m)) := rfl

@[simp, grind =]
theorem isIsolatedPlusStar_iff {V : Type*} {G : SimpleGraph V} :
    IsIsolatedPlusStar G ↔ ∃ m : ℕ, 1 ≤ m ∧
      Nonempty (G ≃g completeGraph (Fin 1) ⊕g completeBipartiteGraph (Fin 1) (Fin m)) := Iff.rfl

/-- `G` is isomorphic to `K₂ ⊕g K_{1,m}` with `m ≥ 2`. -/
@[expose] def IsK2PlusStar {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ m : ℕ, 2 ≤ m ∧
    Nonempty (G ≃g completeGraph (Fin 2) ⊕g completeBipartiteGraph (Fin 1) (Fin m))

theorem isK2PlusStar_def {V : Type*} (G : SimpleGraph V) :
    IsK2PlusStar G = ∃ m : ℕ, 2 ≤ m ∧
      Nonempty (G ≃g completeGraph (Fin 2) ⊕g completeBipartiteGraph (Fin 1) (Fin m)) := rfl

@[simp, grind =]
theorem isK2PlusStar_iff {V : Type*} {G : SimpleGraph V} :
    IsK2PlusStar G ↔ ∃ m : ℕ, 2 ≤ m ∧
      Nonempty (G ≃g completeGraph (Fin 2) ⊕g completeBipartiteGraph (Fin 1) (Fin m)) := Iff.rfl

/-- `G` is isomorphic to `K_{1,m₁} ⊕g K_{1,m₂}` with `m₁, m₂ ≥ 2`. -/
@[expose] def IsTwoStarsGeTwo {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ m₁ m₂ : ℕ, 2 ≤ m₁ ∧ 2 ≤ m₂ ∧
    Nonempty (G ≃g completeBipartiteGraph (Fin 1) (Fin m₁) ⊕g
      completeBipartiteGraph (Fin 1) (Fin m₂))

theorem isTwoStarsGeTwo_def {V : Type*} (G : SimpleGraph V) :
    IsTwoStarsGeTwo G = ∃ m₁ m₂ : ℕ, 2 ≤ m₁ ∧ 2 ≤ m₂ ∧
      Nonempty (G ≃g completeBipartiteGraph (Fin 1) (Fin m₁) ⊕g
        completeBipartiteGraph (Fin 1) (Fin m₂)) := rfl

@[simp, grind =]
theorem isTwoStarsGeTwo_iff {V : Type*} {G : SimpleGraph V} :
    IsTwoStarsGeTwo G ↔ ∃ m₁ m₂ : ℕ, 2 ≤ m₁ ∧ 2 ≤ m₂ ∧
      Nonempty (G ≃g completeBipartiteGraph (Fin 1) (Fin m₁) ⊕g
        completeBipartiteGraph (Fin 1) (Fin m₂)) := Iff.rfl

/-- Every star graph `K_{1,m}` (`m ≥ 1`) is a complete bipartite graph. -/
theorem IsStarGraph.isCompleteBipartiteGraph {V : Type*} {G : SimpleGraph V}
    (h : IsStarGraph G) : IsCompleteBipartiteGraph G :=
  let ⟨m, hm, ⟨e⟩⟩ := h; ⟨1, m, le_rfl, hm, ⟨e⟩⟩

/-- Canonical isomorphism between `completeBipartiteGraph (Fin 1) (Fin m)` and
`starGraph (0 : Fin (m + 1))`. -/
def completeBipartiteFinOneIsoStar (m : ℕ) :
    completeBipartiteGraph (Fin 1) (Fin m) ≃g starGraph (0 : Fin (m + 1)) where
  toEquiv :=
    { toFun := Sum.elim (fun _ ↦ 0) Fin.succ
      invFun := Fin.cases (.inl 0) .inr
      left_inv := by
        rintro (x | i)
        · exact congrArg Sum.inl (Subsingleton.elim 0 x)
        · exact Fin.cases_succ i
      right_inv := fun x ↦ by refine Fin.cases ?_ ?_ x <;> simp }
  map_rel_iff' {x y} := by
    rcases x with x | x <;> rcases y with y | y
    · have : x = y := Subsingleton.elim x y
      subst this; simp
    · simp [starGraph_adj, (Fin.succ_ne_zero y).symm]
    · simp [starGraph_adj, Fin.succ_ne_zero x]
    · simp [starGraph_adj, Fin.succ_ne_zero x, Fin.succ_ne_zero y]

/-- `IsStarGraph G` holds iff `G` is isomorphic to `starGraph (0 : Fin (m + 1))` with `1 ≤ m`. -/
theorem isStarGraph_iff_starGraph {V : Type*} {G : SimpleGraph V} :
    IsStarGraph G ↔ ∃ m : ℕ, 1 ≤ m ∧ Nonempty (G ≃g starGraph (0 : Fin (m + 1))) :=
  exists_congr fun m ↦ and_congr_right fun _ ↦
    ⟨fun ⟨e⟩ ↦ ⟨e.trans (completeBipartiteFinOneIsoStar m)⟩,
      fun ⟨e⟩ ↦ ⟨e.trans (completeBipartiteFinOneIsoStar m).symm⟩⟩

/-- On a finite vertex type, `IsStarGraph G` holds iff `V` is nontrivial and `G = starGraph r`. -/
theorem isStarGraph_iff_exists_eq_starGraph {V : Type*} [Finite V] {G : SimpleGraph V} :
    IsStarGraph G ↔ Nontrivial V ∧ ∃ r : V, G = starGraph r := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [isStarGraph_iff_starGraph]
  constructor
  · rintro ⟨m, hm, ⟨e⟩⟩
    refine ⟨⟨e.symm 0, e.symm (Fin.succ ⟨0, hm⟩), e.symm.injective.ne (Fin.succ_ne_zero _).symm⟩,
      e.symm 0, ?_⟩
    have he0 : ∀ z : V, e z = 0 ↔ z = e.symm 0 :=
      fun z ↦ ⟨fun h ↦ by simpa using congrArg e.symm h, fun h ↦ by subst h; simp⟩
    ext x y
    rw [← e.map_adj_iff]
    simp only [starGraph_adj, ne_eq, e.injective.eq_iff, he0]
  · rintro ⟨hnt, r, rfl⟩
    have hcard : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff_nontrivial.mpr hnt
    refine ⟨Fintype.card V - 1, by omega, ?_⟩
    have hcard_eq : Fintype.card V = Fintype.card V - 1 + 1 := by omega
    let e₀ : V ≃ Fin (Fintype.card V - 1 + 1) := Fintype.equivFinOfCardEq hcard_eq
    let e : V ≃ Fin (Fintype.card V - 1 + 1) := e₀.trans (Equiv.swap (e₀ r) 0)
    have her : e r = 0 := by simp [e]
    refine ⟨⟨e, fun {x y} ↦ ?_⟩⟩
    rw [← her]; simp [starGraph_adj, e.injective.eq_iff]

/-- Graph isomorphism lifts to an isomorphism between corresponding connected components. -/
def isoConnectedComponentToSimpleGraph {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (C : G.ConnectedComponent) :
    C.toSimpleGraph ≃g (φ.connectedComponentEquiv C).toSimpleGraph where
  toEquiv := ConnectedComponent.isoEquivSupp φ C
  map_rel_iff' {x y} := by
    simp only [ConnectedComponent.isoEquivSupp, Equiv.coe_fn_mk]
    exact φ.map_adj_iff

theorem isCompleteBipartiteGraph_iff_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : IsCompleteBipartiteGraph G ↔ IsCompleteBipartiteGraph H :=
  exists_congr fun _ ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun ⟨f⟩ ↦ ⟨e.symm.trans f⟩, fun ⟨f⟩ ↦ ⟨e.trans f⟩⟩

theorem isStarGraph_iff_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : IsStarGraph G ↔ IsStarGraph H :=
  exists_congr fun _ ↦ and_congr_right fun _ ↦
    ⟨fun ⟨f⟩ ↦ ⟨e.symm.trans f⟩, fun ⟨f⟩ ↦ ⟨e.trans f⟩⟩

theorem everyNontrivialComponentCompleteBipartite_iff_of_iso {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    EveryNontrivialComponentCompleteBipartite G ↔ EveryNontrivialComponentCompleteBipartite H := by
  constructor
  · intro h C' hnt'
    have hnt : Nontrivial (e.symm.connectedComponentEquiv C') :=
      (ConnectedComponent.isoEquivSupp e.symm C').symm.nontrivial
    exact (isCompleteBipartiteGraph_iff_of_iso
      (isoConnectedComponentToSimpleGraph e.symm C')).mpr (h _ hnt)
  · intro h C hnt
    have hnt' : Nontrivial (e.connectedComponentEquiv C) :=
      (ConnectedComponent.isoEquivSupp e C).symm.nontrivial
    exact (isCompleteBipartiteGraph_iff_of_iso
      (isoConnectedComponentToSimpleGraph e C)).mpr (h _ hnt')

theorem everyComponentStar_iff_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : EveryComponentStar G ↔ EveryComponentStar H := by
  refine ⟨fun h C' ↦ (isStarGraph_iff_of_iso
      (isoConnectedComponentToSimpleGraph e.symm C')).mpr (h _),
    fun h C ↦ (isStarGraph_iff_of_iso (isoConnectedComponentToSimpleGraph e C)).mpr (h _)⟩

theorem isIsolatedPlusStar_iff_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : IsIsolatedPlusStar G ↔ IsIsolatedPlusStar H :=
  exists_congr fun _ ↦ and_congr_right fun _ ↦
    ⟨fun ⟨f⟩ ↦ ⟨e.symm.trans f⟩, fun ⟨f⟩ ↦ ⟨e.trans f⟩⟩

theorem isK2PlusStar_iff_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : IsK2PlusStar G ↔ IsK2PlusStar H :=
  exists_congr fun _ ↦ and_congr_right fun _ ↦
    ⟨fun ⟨f⟩ ↦ ⟨e.symm.trans f⟩, fun ⟨f⟩ ↦ ⟨e.trans f⟩⟩

theorem isTwoStarsGeTwo_iff_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : IsTwoStarsGeTwo G ↔ IsTwoStarsGeTwo H :=
  exists_congr fun _ ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun ⟨f⟩ ↦ ⟨e.symm.trans f⟩, fun ⟨f⟩ ↦ ⟨e.trans f⟩⟩

/-- When `G` has exactly two connected components `C₁ ≠ C₂`, `G` is isomorphic to
`C₁.toSimpleGraph ⊕g C₂.toSimpleGraph`. -/
noncomputable def isoSumOfTwoComponents {V : Type*} {G : SimpleGraph V}
    {C₁ C₂ : G.ConnectedComponent} (hne : C₁ ≠ C₂)
    (hall : ∀ C : G.ConnectedComponent, C = C₁ ∨ C = C₂) :
    G ≃g C₁.toSimpleGraph ⊕g C₂.toSimpleGraph := by
  let f : C₁ ⊕ C₂ → V := Sum.elim Subtype.val Subtype.val
  have hdisj : ∀ (x : C₁) (y : C₂), x.1 ≠ y.1 := fun x y hxy ↦
    hne (ConnectedComponent.eq_of_common_vertex x.2 (hxy ▸ y.2))
  have hinj : Function.Injective f := by
    rintro (x | x) (y | y) hxy
    · exact congrArg Sum.inl (Subtype.ext hxy)
    · exact False.elim (hdisj x y hxy)
    · exact False.elim (hdisj y x hxy.symm)
    · exact congrArg Sum.inr (Subtype.ext hxy)
  have hsurj : Function.Surjective f := fun v ↦ by
    rcases hall (G.connectedComponentMk v) with h1 | h2
    · exact ⟨.inl ⟨v, h1⟩, rfl⟩
    · exact ⟨.inr ⟨v, h2⟩, rfl⟩
  refine RelIso.symm ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, fun {a b} ↦ ?_⟩
  change G.Adj (f a) (f b) ↔ (C₁.toSimpleGraph ⊕g C₂.toSimpleGraph).Adj a b
  rcases a with x | x <;> rcases b with y | y
  · rw [sum_adj_inl]; exact (C₁.toSimpleGraph_adj x.2 y.2).symm
  · exact ⟨fun hadj ↦ False.elim (hne (ConnectedComponent.eq_of_common_vertex
      (C₁.mem_supp_of_adj_mem_supp x.2 hadj) y.2)),
      fun h ↦ False.elim (not_adj_sum_inl_inr x y h)⟩
  · exact ⟨fun hadj ↦ False.elim (hne (ConnectedComponent.eq_of_common_vertex
      (C₁.mem_supp_of_adj_mem_supp y.2 hadj.symm) x.2)),
      fun h ↦ False.elim (not_adj_sum_inl_inr y x h.symm)⟩
  · rw [sum_adj_inr]; exact (C₂.toSimpleGraph_adj x.2 y.2).symm

end GraphClasses

/-! ### 2. Role-Assignment Obstruction Helpers -/

section ObstructionHelpers

private lemma fin3_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by fin_cases x <;> simp

private lemma fin3_ne_one {x : Fin 3} (h : x ≠ 1) : x = 0 ∨ x = 2 := by fin_cases x <;> simp_all

private lemma role_adj {U W : Type*} {H : SimpleGraph U} {R : LoopedGraph W}
    {p : U → W} (hp : IsRoleAssignment H R p) {u v : U} (huv : H.Adj u v) :
    R.Adj (p u) (p v) :=
  (isRoleAssignment_iff_forall.mp hp).2.1 u v huv

private lemma role_exists_adj {U W : Type*} {H : SimpleGraph U} {R : LoopedGraph W}
    {p : U → W} (hp : IsRoleAssignment H R p) (v : U) {r w : W}
    (hpv : p v = r) (hr : R.Adj r w) : ∃ u : U, H.Adj v u ∧ p u = w :=
  (isRoleAssignment_iff_forall.mp hp).2.2 v w (by rw [hpv]; exact hr)

private lemma prism_exists_inl_adj {V : Type*} {G : SimpleGraph V} {R : LoopedGraph (Fin 3)}
    {p : V ⊕ V → Fin 3} (hp : IsRoleAssignment (complementaryPrism G) R p)
    {x : V} {r w : Fin 3} (hpx : p (.inl x) = r) (hr : R.Adj r w) (hnr : p (.inr x) ≠ w) :
    ∃ y : V, G.Adj x y ∧ p (.inl y) = w := by
  obtain ⟨z, hadj, hpz⟩ := role_exists_adj hp (.inl x) hpx hr
  rcases z with y | y
  · exact ⟨y, hadj, hpz⟩
  · have hxy : x = y := hadj
    exact False.elim (hnr (hxy ▸ hpz))

private lemma prism_exists_inr_adj {V : Type*} {G : SimpleGraph V} {R : LoopedGraph (Fin 3)}
    {p : V ⊕ V → Fin 3} (hp : IsRoleAssignment (complementaryPrism G) R p)
    {x : V} {r w : Fin 3} (hpx : p (.inr x) = r) (hr : R.Adj r w) (hnl : p (.inl x) ≠ w) :
    ∃ y : V, Gᶜ.Adj x y ∧ p (.inr y) = w := by
  obtain ⟨z, hadj, hpz⟩ := role_exists_adj hp (.inr x) hpx hr
  rcases z with y | y
  · have hxy : x = y := hadj
    exact False.elim (hnl (hxy ▸ hpz))
  · exact ⟨y, hadj, hpz⟩

private lemma prism_leaf_inr_eq {V : Type*} {G : SimpleGraph V} {R : LoopedGraph (Fin 3)}
    {p : V ⊕ V → Fin 3} (hp : IsRoleAssignment (complementaryPrism G) R p)
    {v u : V} (hleaf : ∀ y : V, G.Adj v y → y = u) {r w : Fin 3}
    (hpv : p (.inl v) = r) (hr : R.Adj r w) (hpu : p (.inl u) ≠ w) : p (.inr v) = w := by
  obtain ⟨z, hadj, hpz⟩ := role_exists_adj hp (.inl v) hpv hr
  rcases z with y | y
  · exact False.elim (hpu (hleaf y hadj ▸ hpz))
  · have hvy : v = y := hadj
    exact hvy ▸ hpz

private lemma prism_leaf_center_eq {V : Type*} {G : SimpleGraph V} {R : LoopedGraph (Fin 3)}
    {p : V ⊕ V → Fin 3} (hp : IsRoleAssignment (complementaryPrism G) R p)
    {v u : V} (hleaf : ∀ y : V, G.Adj v y → y = u) {r w : Fin 3}
    (hpv : p (.inl v) = r) (hr : R.Adj r w) (hnr : p (.inr v) ≠ w) : p (.inl u) = w := by
  obtain ⟨y, hadj, hpy⟩ := prism_exists_inl_adj hp hpv hr hnr
  exact hleaf y hadj ▸ hpy

private def swapZeroTwoIso {R : LoopedGraph (Fin 3)}
    (hR : R = roleGraph3₁ ∨ R = roleGraph3₃ ∨ R = roleGraph3₅) : R.Iso R where
  toEquiv := Equiv.swap 0 2
  map_rel_iff' {u v} := by
    rcases hR with rfl | rfl | rfl <;>
      (simp only [roleGraph3₁_adj, roleGraph3₃_adj, roleGraph3₅_adj]; revert u v; decide)

/-- If `complementaryPrism G` admits a 3-role assignment and has a vertex `z` whose neighborhood
is `{z'}`, then it admits an `R`-role assignment `p` onto one of `roleGraph3₁ .. roleGraph3₄`
with `p z = 0` and `p z' = 1`. -/
private lemma exists_role_zero_of_unique_neighbor {V : Type*} {G : SimpleGraph V}
    (h : HasKRoleAssignment (complementaryPrism G) 3)
    {z z' : V ⊕ V} (hz : (complementaryPrism G).neighborSet z = {z'}) :
    ∃ R : LoopedGraph (Fin 3),
      (R = roleGraph3₁ ∨ R = roleGraph3₂ ∨ R = roleGraph3₃ ∨ R = roleGraph3₄) ∧
      ∃ p : V ⊕ V → Fin 3, IsRoleAssignment (complementaryPrism G) R p ∧
        p z = 0 ∧ p z' = 1 := by
  have hne : Nonempty V := Sum.recOn z (⟨·⟩) (⟨·⟩)
  have huniq_adj : ∀ R : LoopedGraph (Fin 3), ∀ p : V ⊕ V → Fin 3,
      IsRoleAssignment (complementaryPrism G) R p →
      ∀ w : Fin 3, R.Adj (p z) w ↔ w = p z' := by
    intro R p hp w
    have hN := (isRoleAssignment_iff.mp hp).2 z
    rw [hz, Set.image_singleton] at hN
    rw [← mem_loopedNeighborSet_iff, ← hN, Set.mem_singleton_iff]
  have hno_two : ∀ R : LoopedGraph (Fin 3), ∀ p : V ⊕ V → Fin 3,
      IsRoleAssignment (complementaryPrism G) R p →
      (∀ r : Fin 3, ∃ a b : Fin 3, a ≠ b ∧ R.Adj r a ∧ R.Adj r b) → False := by
    intro R p hp htwo
    obtain ⟨a, b, hab, ha, hb⟩ := htwo (p z)
    exact hab (((huniq_adj R p hp a).mp ha).trans ((huniq_adj R p hp b).mp hb).symm)
  rcases (@hasKRoleAssignment_three_prism_iff_canonical V hne G).mp h with
    ⟨p, hp⟩ | ⟨p, hp⟩ | ⟨p, hp⟩ | ⟨p, hp⟩ | ⟨p, hp⟩ |
    ⟨p, hp⟩ | ⟨p, hp⟩ | ⟨p, hp⟩ | ⟨p, hp⟩ | ⟨p, hp⟩
  · have h1 := huniq_adj roleGraph3₁ p hp
    have hnot1 : p z ≠ 1 := fun heq ↦ absurd
      (((h1 0).mp (by rw [heq, roleGraph3₁_adj]; decide)).trans
        ((h1 2).mp (by rw [heq, roleGraph3₁_adj]; decide)).symm) (by decide)
    rcases fin3_ne_one hnot1 with hp0 | hp2
    · exact ⟨roleGraph3₁, Or.inl rfl, p, hp, hp0,
        ((h1 1).mp (by rw [hp0, roleGraph3₁_adj]; decide)).symm⟩
    · let iso := swapZeroTwoIso (R := roleGraph3₁) (Or.inl rfl)
      have hz'1 : p z' = 1 := ((h1 1).mp (by rw [hp2, roleGraph3₁_adj]; decide)).symm
      exact ⟨roleGraph3₁, Or.inl rfl, iso ∘ p, hp.comp_iso SimpleGraph.Iso.refl iso,
        by simp [iso, swapZeroTwoIso, hp2],
        by change (Equiv.swap (0 : Fin 3) 2) (p z') = 1; rw [hz'1]; decide⟩
  · have h1 := huniq_adj roleGraph3₂ p hp
    have hp0 : p z = 0 := by
      by_contra hne0
      have htwo : ∀ r : Fin 3, r ≠ 0 → ∃ a b : Fin 3, a ≠ b ∧ roleGraph3₂.Adj r a ∧
          roleGraph3₂.Adj r b := by simp only [roleGraph3₂_adj]; decide
      obtain ⟨a, b, hab, ha, hb⟩ := htwo (p z) hne0
      exact hab (((h1 a).mp ha).trans ((h1 b).mp hb).symm)
    exact ⟨roleGraph3₂, Or.inr (Or.inl rfl), p, hp, hp0,
      ((h1 1).mp (by rw [hp0, roleGraph3₂_adj]; decide)).symm⟩
  · have h1 := huniq_adj roleGraph3₃ p hp
    have hnot1 : p z ≠ 1 := fun heq ↦ absurd
      (((h1 0).mp (by rw [heq, roleGraph3₃_adj]; decide)).trans
        ((h1 2).mp (by rw [heq, roleGraph3₃_adj]; decide)).symm) (by decide)
    rcases fin3_ne_one hnot1 with hp0 | hp2
    · exact ⟨roleGraph3₃, Or.inr (Or.inr (Or.inl rfl)), p, hp, hp0,
        ((h1 1).mp (by rw [hp0, roleGraph3₃_adj]; decide)).symm⟩
    · let iso := swapZeroTwoIso (R := roleGraph3₃) (Or.inr (Or.inl rfl))
      have hz'1 : p z' = 1 := ((h1 1).mp (by rw [hp2, roleGraph3₃_adj]; decide)).symm
      exact ⟨roleGraph3₃, Or.inr (Or.inr (Or.inl rfl)), iso ∘ p,
        hp.comp_iso SimpleGraph.Iso.refl iso,
        by simp [iso, swapZeroTwoIso, hp2],
        by change (Equiv.swap (0 : Fin 3) 2) (p z') = 1; rw [hz'1]; decide⟩
  · have h1 := huniq_adj roleGraph3₄ p hp
    have hp0 : p z = 0 := by
      by_contra hne0
      have htwo : ∀ r : Fin 3, r ≠ 0 → ∃ a b : Fin 3, a ≠ b ∧ roleGraph3₄.Adj r a ∧
          roleGraph3₄.Adj r b := by simp only [roleGraph3₄_adj]; decide
      obtain ⟨a, b, hab, ha, hb⟩ := htwo (p z) hne0
      exact hab (((h1 a).mp ha).trans ((h1 b).mp hb).symm)
    exact ⟨roleGraph3₄, Or.inr (Or.inr (Or.inr rfl)), p, hp, hp0,
      ((h1 1).mp (by rw [hp0, roleGraph3₄_adj]; decide)).symm⟩
  · exact False.elim (hno_two roleGraph3₅ p hp (by simp only [roleGraph3₅_adj]; decide))
  · exact False.elim (hno_two roleGraph3₆ p hp (by simp only [roleGraph3₆_adj]; decide))
  · exact False.elim (hno_two roleGraph3₇ p hp (by simp only [roleGraph3₇_adj]; decide))
  · exact False.elim (hno_two roleGraph3₈ p hp (by simp only [roleGraph3₈_adj]; decide))
  · exact False.elim (hno_two roleGraph3₉ p hp (by simp only [roleGraph3₉_adj]; decide))
  · exact False.elim (hno_two roleGraph3₁₀ p hp (by simp only [roleGraph3₁₀_adj]; decide))

private lemma role_one_to_four_props {R : LoopedGraph (Fin 3)}
    (hR : R = roleGraph3₁ ∨ R = roleGraph3₂ ∨ R = roleGraph3₃ ∨ R = roleGraph3₄) :
    (∀ w : Fin 3, R.Adj 0 w ↔ w = 1) ∧ R.Adj 1 0 ∧ R.Adj 1 2 ∧ R.Adj 2 1 ∧ ¬ R.Adj 0 2 ∧
      ¬ R.Adj 2 0 := by
  rcases hR with rfl | rfl | rfl | rfl <;>
    (simp only [roleGraph3₁_adj, roleGraph3₂_adj, roleGraph3₃_adj, roleGraph3₄_adj]; decide)

/-- If a vertex `z` of `complementaryPrism G` has singleton neighborhood `{z'}` and `R` has
`R.Adj 1 0` and `R.Adj 1 2`, then `p z ≠ 1` and `p z' = 1`. -/
private lemma singleton_neighbor_role_eq_one {V : Type*} {G : SimpleGraph V}
    {R : LoopedGraph (Fin 3)} {p : V ⊕ V → Fin 3}
    (hp : IsRoleAssignment (complementaryPrism G) R p)
    (h10 : R.Adj 1 0) (h12 : R.Adj 1 2) {z z' : V ⊕ V}
    (hz : (complementaryPrism G).neighborSet z = {z'}) : p z' = 1 := by
  have hN := (isRoleAssignment_iff.mp hp).2 z
  rw [hz, Set.image_singleton] at hN
  have hnot1 : p z ≠ 1 := fun heq ↦ by
    have ha : (0 : Fin 3) ∈ ({p z'} : Set (Fin 3)) := by
      rw [hN, heq, mem_loopedNeighborSet_iff]; exact h10
    have hb : (2 : Fin 3) ∈ ({p z'} : Set (Fin 3)) := by
      rw [hN, heq, mem_loopedNeighborSet_iff]; exact h12
    exact absurd ((Set.mem_singleton_iff.mp ha).trans (Set.mem_singleton_iff.mp hb).symm)
      (by decide)
  have hr1 : R.Adj (p z) 1 := by
    rcases fin3_ne_one hnot1 with hp0 | hp2
    · rw [hp0]; exact R.adj_symm h10
    · rw [hp2]; exact R.adj_symm h12
  have hmem : (1 : Fin 3) ∈ ({p z'} : Set (Fin 3)) := by
    rw [hN, mem_loopedNeighborSet_iff]; exact hr1
  exact (Set.mem_singleton_iff.mp hmem).symm

/-- A 4-clique in `H` rules out any loopless 3-vertex role graph `R` by pigeonhole. -/
private lemma not_loopless_of_four_clique {U : Type*} {H : SimpleGraph U}
    {R : LoopedGraph (Fin 3)} {p : U → Fin 3} (hp : IsRoleAssignment H R p)
    (hloopless : ∀ w : Fin 3, ¬ R.Adj w w) (f : Fin 4 → U)
    (hclique : ∀ i j : Fin 4, i ≠ j → H.Adj (f i) (f j)) : False := by
  have hcard : Fintype.card (Fin 3) < Fintype.card (Fin 4) := by decide
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun k ↦ p (f k)) hcard
  have hadj : R.Adj (p (f i)) (p (f j)) := role_adj hp (hclique i j hij)
  rw [heq] at hadj
  exact hloopless (p (f j)) hadj

/-- In any canonical role assignment on `complementaryPrism G` (`u₀ : V`), some `.inl` vertex
receives role `1`. -/
private lemma exists_inl_eq_one {V : Type*} {G : SimpleGraph V} {R : LoopedGraph (Fin 3)}
    {p : V ⊕ V → Fin 3} (hp : IsRoleAssignment (complementaryPrism G) R p)
    (h10 : R.Adj 1 0) (h12 : R.Adj 1 2) (u₀ : V) : ∃ z : V, p (.inl z) = 1 := by
  by_contra hnone; push Not at hnone
  have hinr1 : ∀ x : V, p (.inr x) = 1 := fun x ↦ by
    have hr1 : R.Adj (p (.inl x)) 1 := by
      rcases fin3_ne_one (hnone x) with h0 | h2
      · rw [h0]; exact R.adj_symm h10
      · rw [h2]; exact R.adj_symm h12
    obtain ⟨q, hq_adj, hq_role⟩ := role_exists_adj hp (.inl x) rfl hr1
    rcases q with y | y
    · exact False.elim (hnone y hq_role)
    · have hxy : x = y := hq_adj
      exact hxy ▸ hq_role
  obtain ⟨y₀, _, hy₀⟩ := prism_exists_inr_adj hp (hinr1 u₀) h10
    (fun h0 ↦ by
      obtain ⟨y₂, _, hy₂⟩ := prism_exists_inr_adj hp (hinr1 u₀) h12 (by rw [h0]; decide)
      exact absurd ((hinr1 y₂).symm.trans hy₂) (by decide))
  exact absurd ((hinr1 y₀).symm.trans hy₀) (by decide)

/-- When role `1` has a self-loop, no vertex of `G` with at most one neighbor can receive role `1`
on the `.inl` side of `complementaryPrism G`. -/
private lemma inl_ne_one_of_loop_one {V : Type*} {G : SimpleGraph V} {R : LoopedGraph (Fin 3)}
    {p : V ⊕ V → Fin 3} (hp : IsRoleAssignment (complementaryPrism G) R p)
    (h10 : R.Adj 1 0) (h11 : R.Adj 1 1) (h12 : R.Adj 1 2)
    {x c : V} (hx : ∀ y : V, G.Adj x y → y = c) : p (.inl x) ≠ 1 := by
  intro hp1
  have hget : ∀ r : Fin 3, R.Adj 1 r → r = p (.inl c) ∨ r = p (.inr x) := fun r hr ↦ by
    obtain ⟨z, hadj, hpz⟩ := role_exists_adj hp (.inl x) hp1 hr
    rcases z with y | y
    · exact Or.inl (hpz.symm.trans (congrArg (p ∘ Sum.inl) (hx y hadj)))
    · have hxy : x = y := hadj
      exact Or.inr (hpz.symm.trans (congrArg (p ∘ Sum.inr) hxy.symm))
  have hfalse : ∀ a b : Fin 3, (0 = a ∨ 0 = b) → (1 = a ∨ 1 = b) → (2 = a ∨ 2 = b) → False := by
    decide
  exact hfalse (p (.inl c)) (p (.inr x)) (hget 0 h10) (hget 1 h11) (hget 2 h12)

end ObstructionHelpers

/-! ### 3. Complete and Empty Graphs (Lemma 3.1) -/

section CompleteAndBot

/-- The complementary prism of a complete graph `K_n` with `n ≥ 2` does not admit a 3-role
assignment. -/
theorem not_hasKRoleAssignment_three_complete {V : Type*} [Fintype V]
    (hcard : 2 ≤ Fintype.card V) :
    ¬ HasKRoleAssignment (complementaryPrism (⊤ : SimpleGraph V)) 3 := by
  intro h
  obtain ⟨u₀⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hnr_singleton : ∀ x : V,
      (complementaryPrism (⊤ : SimpleGraph V)).neighborSet (.inr x) = {.inl x} := fun x ↦ by
    ext (y | y) <;> simp [SimpleGraph.mem_neighborSet, eq_comm]
  obtain ⟨R, hR, p, hp, _, _⟩ := exists_role_zero_of_unique_neighbor h (hnr_singleton u₀)
  obtain ⟨_, h10, h12, _, _, _⟩ := role_one_to_four_props hR
  have hinl_eq_one : ∀ x : V, p (.inl x) = 1 := fun x ↦
    singleton_neighbor_role_eq_one hp h10 h12 (hnr_singleton x)
  obtain ⟨z, hz⟩ := (isRoleAssignment_iff.mp hp).1 2
  rcases z with v | v
  · exact absurd (hinl_eq_one v) (by rw [hz]; decide)
  · obtain ⟨w, _, hpw⟩ :=
      prism_exists_inl_adj hp (hinl_eq_one v) h10 (by rw [hz]; decide)
    exact absurd (hinl_eq_one w) (by rw [hpw]; decide)

/-- The complementary prism of an edgeless graph `\overline{K_n}` with `n ≥ 2` does not admit a
3-role assignment. -/
theorem not_hasKRoleAssignment_three_bot {V : Type*} [Fintype V]
    (hcard : 2 ≤ Fintype.card V) :
    ¬ HasKRoleAssignment (complementaryPrism (⊥ : SimpleGraph V)) 3 := by
  have hcompl : (⊤ : SimpleGraph V)ᶜ = ⊥ := compl_top
  rw [← hcompl, hasKRoleAssignment_compl_prism_iff]
  exact not_hasKRoleAssignment_three_complete hcard

end CompleteAndBot

/-! ### 4. Bipartite Graphs With Isolated Vertices (Lemma 3.2) -/

section IsolatedCompleteBipartite

private lemma not_adj_of_bipartite_path_two {V : Type*} {G : SimpleGraph V}
    (hbip : G.IsBipartite) {u v w : V} (huv : G.Adj u v) (hvw : G.Adj v w) : ¬ G.Adj w u := by
  obtain ⟨c⟩ := hbip
  intro hwu
  have h1 := c.valid huv
  have h2 := c.valid hvw
  have h3 := c.valid hwu
  rcases c u with ⟨a, ha⟩; rcases c v with ⟨b, hb⟩; rcases c w with ⟨d, hd⟩
  simp only [ne_eq, Fin.ext_iff] at h1 h2 h3
  omega

/-- In a graph whose nontrivial connected components are complete bipartite, any two neighbors of
a common vertex have identical neighborhoods. -/
private lemma neighborSet_eq_of_adj_adj_of_completeBipartite {V : Type*} {G : SimpleGraph V}
    (hcomp : EveryNontrivialComponentCompleteBipartite G)
    {x y z : V} (hxy : G.Adj x y) (hxz : G.Adj x z) :
    G.neighborSet y = G.neighborSet z := by
  have hsub : ∀ {a b : V}, G.Adj x a → G.Adj x b → G.neighborSet a ⊆ G.neighborSet b := by
    intro a b hxa hxb t hat
    let C := G.connectedComponentMk x
    have hx : x ∈ C := ConnectedComponent.connectedComponentMk_mem
    have ha : a ∈ C := C.mem_supp_of_adj_mem_supp hx hxa
    have hb : b ∈ C := C.mem_supp_of_adj_mem_supp hx hxb
    have ht : t ∈ C := C.mem_supp_of_adj_mem_supp ha hat
    have hnt : Nontrivial C := ⟨⟨x, hx⟩, ⟨a, ha⟩, fun h ↦ G.ne_of_adj hxa (congrArg Subtype.val h)⟩
    obtain ⟨n, m, _, _, ⟨e⟩⟩ := hcomp C hnt
    have h1 := e.map_adj_iff.mpr (show C.toSimpleGraph.Adj ⟨x, hx⟩ ⟨a, ha⟩ from hxa)
    have h2 := e.map_adj_iff.mpr (show C.toSimpleGraph.Adj ⟨x, hx⟩ ⟨b, hb⟩ from hxb)
    have h3 := e.map_adj_iff.mpr (show C.toSimpleGraph.Adj ⟨a, ha⟩ ⟨t, ht⟩ from hat)
    have h4 : (completeBipartiteGraph (Fin n) (Fin m)).Adj (e ⟨b, hb⟩) (e ⟨t, ht⟩) := by
      rcases ex : e ⟨x, hx⟩ with ix | ix <;> rcases ea : e ⟨a, ha⟩ with ia | ia <;>
        rcases eb : e ⟨b, hb⟩ with ib | ib <;> rcases et : e ⟨t, ht⟩ with it | it <;>
        simp_all [completeBipartiteGraph_adj]
    exact e.map_adj_iff.mp h4
  exact Set.Subset.antisymm (hsub hxy hxz) (hsub hxz hxy)

/-- If `a` is isolated in a finite bipartite graph `G`, `G.Adj u v`, and `¬ IsIsolatedPlusStar G`,
then there exists `x ∉ {a, v}` non-adjacent to `v`. -/
private lemma exists_nonadj_outside_pair_of_not_isolatedPlusStar {V : Type*} [Finite V]
    {G : SimpleGraph V} (hbip : G.IsBipartite) {a u v : V} (ha : G.IsIsolated a)
    (huv : G.Adj u v) (hnex : ¬ IsIsolatedPlusStar G) :
    ∃ x : V, x ≠ a ∧ x ≠ v ∧ ¬ G.Adj v x := by
  by_contra hnone; push Not at hnone
  apply hnex
  have hva : v ≠ a := fun h ↦ ha u (h ▸ huv.symm)
  let C₁ := G.connectedComponentMk a
  let C₂ := G.connectedComponentMk v
  have ha1 : a ∈ C₁ := ConnectedComponent.connectedComponentMk_mem
  have hv2 : v ∈ C₂ := ConnectedComponent.connectedComponentMk_mem
  have hc1_eq : ∀ x ∈ C₁, x = a := fun x hx ↦ by
    by_contra hxa
    obtain ⟨w, haw⟩ := (C₁.reachable_of_mem_supp ha1 hx).nonempty_neighborSet_left (Ne.symm hxa)
    exact ha w haw
  have hne_comp : C₁ ≠ C₂ := fun heq ↦ hva (hc1_eq v (heq ▸ hv2))
  have hall_comp : ∀ C : G.ConnectedComponent, C = C₁ ∨ C = C₂ := fun C ↦ by
    obtain ⟨x, rfl⟩ := C.exists_rep
    by_cases hxa : x = a
    · exact Or.inl (congrArg G.connectedComponentMk hxa)
    · right
      by_cases hxv : x = v
      · exact congrArg G.connectedComponentMk hxv
      · exact (ConnectedComponent.connectedComponentMk_eq_of_adj (hnone x hxa hxv)).symm
  have hiso1 : C₁.toSimpleGraph ≃g completeGraph (Fin 1) :=
    { toEquiv :=
        { toFun := fun _ ↦ 0
          invFun := fun _ ↦ ⟨a, ha1⟩
          left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (hc1_eq x hx).symm
          right_inv := fun i ↦ Subsingleton.elim _ i }
      map_rel_iff' := fun {x y} ↦ by
        have : x = y := Subtype.ext ((hc1_eq x.1 x.2).trans (hc1_eq y.1 y.2).symm)
        subst this; simp }
  have hc2_star : C₂.toSimpleGraph = starGraph ⟨v, hv2⟩ := by
    ext ⟨x, hx⟩ ⟨y, hy⟩
    simp only [ConnectedComponent.toSimpleGraph_adj, starGraph_adj, ne_eq, Subtype.mk.injEq]
    have hxa : x ≠ a := fun h ↦ hne_comp (ConnectedComponent.eq_of_common_vertex (h ▸ ha1) hx)
    have hya : y ≠ a := fun h ↦ hne_comp (ConnectedComponent.eq_of_common_vertex (h ▸ ha1) hy)
    refine ⟨fun hxy ↦ ⟨G.ne_of_adj hxy, ?_⟩, ?_⟩
    · by_contra hnv; push Not at hnv
      exact not_adj_of_bipartite_path_two hbip
        (hnone x hxa hnv.1).symm (hnone y hya hnv.2) hxy.symm
    · rintro ⟨hxy, rfl | rfl⟩
      · exact hnone y hya (Ne.symm hxy)
      · exact (hnone x hxa hxy).symm
  have hu2 : u ∈ C₂ := C₂.mem_supp_of_adj_mem_supp hv2 huv.symm
  have hnt2 : Nontrivial C₂ :=
    ⟨⟨u, hu2⟩, ⟨v, hv2⟩, fun h ↦ G.ne_of_adj huv (congrArg Subtype.val h)⟩
  obtain ⟨m, hm, ⟨hiso2⟩⟩ :=
    isStarGraph_iff_exists_eq_starGraph.mpr ⟨hnt2, ⟨v, hv2⟩, hc2_star⟩
  exact ⟨m, hm, ⟨(isoSumOfTwoComponents hne_comp hall_comp).trans (Iso.sumCongr hiso1 hiso2)⟩⟩

/-- Let `G` be a finite bipartite graph with isolated vertices, not isomorphic to `K₁ ⊕g K_{1,m}`
(`m ≥ 1`). If every nontrivial connected component of `G` is complete bipartite, then the
complementary prism of `G` does not admit a 3-role assignment. -/
theorem not_hasKRoleAssignment_three_of_isolated_completeBipartite {V : Type*} [Finite V]
    {G : SimpleGraph V} (hbip : G.IsBipartite) (hiso : ∃ a : V, G.IsIsolated a)
    (hnex : ¬ IsIsolatedPlusStar G)
    (hcomp : EveryNontrivialComponentCompleteBipartite G) :
    ¬ HasKRoleAssignment (complementaryPrism G) 3 := by
  intro h
  obtain ⟨a, ha⟩ := hiso
  have hiso_nbhd : ∀ x : V, G.IsIsolated x →
      (complementaryPrism G).neighborSet (.inl x) = {.inr x} := fun x hx ↦ by
    ext (y | y) <;> simp [SimpleGraph.mem_neighborSet, hx y, eq_comm]
  obtain ⟨R, hR, p, hp, hpa_inl, hpa_inr⟩ :=
    exists_role_zero_of_unique_neighbor h (hiso_nbhd a ha)
  obtain ⟨h0_iff, h10, h12, h21, hnot02, hnot20⟩ := role_one_to_four_props hR
  have hiso_inr_one : ∀ x : V, G.IsIsolated x → p (.inr x) = 1 := fun x hx ↦
    singleton_neighbor_role_eq_one hp h10 h12 (hiso_nbhd x hx)
  obtain ⟨u, _, hpu_inr⟩ :=
    prism_exists_inr_adj hp hpa_inr h12 (by rw [hpa_inl]; decide)
  have hnot_one_two : ∀ y : V, p (.inl y) = 1 → p (.inr y) ≠ 2 := by
    intro y hpy_inl hpy_inr
    obtain ⟨v, hyv, hpv_inl⟩ :=
      prism_exists_inl_adj hp hpy_inl h10 (by rw [hpy_inr]; decide)
    have hpv_nbhd1 : ∀ q : V ⊕ V, (complementaryPrism G).Adj (.inl v) q → p q = 1 := fun q hq ↦
      (h0_iff (p q)).mp (by have := role_adj hp hq; rwa [hpv_inl] at this)
    have hpv_inr : p (.inr v) = 1 :=
      hpv_nbhd1 (.inr v) ((complementaryPrism_adj_inl_inr G v v).mpr rfl)
    have hva : a ≠ v := fun heq ↦ ha y (heq ▸ hyv.symm)
    have h11 : R.Adj 1 1 := by
      simpa [hpa_inr, hpv_inr] using
        role_adj hp ((complementaryPrism_adj_inr_inr G a v).mpr ⟨hva, ha v⟩)
    obtain ⟨w, hyw, hpw_inl⟩ :=
      prism_exists_inl_adj hp hpy_inl h11 (by rw [hpy_inr]; decide)
    have hN_wv : G.neighborSet w = G.neighborSet v :=
      neighborSet_eq_of_adj_adj_of_completeBipartite hcomp hyw hyv
    obtain ⟨t₀, hwt₀, ht₀0⟩ := prism_exists_inl_adj hp hpw_inl h10 (fun hpw0 ↦ by
      obtain ⟨t₂, hwt₂, ht₂2⟩ := prism_exists_inl_adj hp hpw_inl h12 (by rw [hpw0]; decide)
      have hvt₂ : G.Adj v t₂ := by
        have : t₂ ∈ G.neighborSet w := hwt₂; rwa [hN_wv] at this
      exact absurd ((hpv_nbhd1 (.inl t₂) hvt₂).symm.trans ht₂2) (by decide))
    have hvt₀ : G.Adj v t₀ := by
      have : t₀ ∈ G.neighborSet w := hwt₀; rwa [hN_wv] at this
    exact absurd ((hpv_nbhd1 (.inl t₀) hvt₀).symm.trans ht₀0) (by decide)
  have hpu_inl : p (.inl u) = 2 := by
    have hadj_uu : R.Adj (p (.inl u)) 2 := by
      simpa [hpu_inr] using role_adj hp ((complementaryPrism_adj_inl_inr G u u).mpr rfl)
    rcases fin3_cases (p (.inl u)) with h0 | h1 | h2
    · exact False.elim (hnot02 (h0 ▸ hadj_uu))
    · exact False.elim (hnot_one_two u h1 hpu_inr)
    · exact h2
  obtain ⟨v, huv, hpv_inl⟩ :=
    prism_exists_inl_adj hp hpu_inl h21 (by rw [hpu_inr]; decide)
  have hpv_inr_ne2 : p (.inr v) ≠ 2 := hnot_one_two v hpv_inl
  rcases fin3_cases (p (.inr v)) with hpv_inr0 | hpv_inr1 | hpv_inr2
  · obtain ⟨x, hxa, hxv, hnvx⟩ :=
      exists_nonadj_outside_pair_of_not_isolatedPlusStar hbip ha huv hnex
    have hpx_inr : p (.inr x) = 1 := (h0_iff (p (.inr x))).mp <| by
      simpa [hpv_inr0] using role_adj hp
        ((complementaryPrism_adj_inr_inr G v x).mpr ⟨hxv.symm, hnvx⟩)
    have h11 : R.Adj 1 1 := by
      simpa [hpa_inr, hpx_inr] using role_adj hp
        ((complementaryPrism_adj_inr_inr G a x).mpr ⟨hxa.symm, ha x⟩)
    obtain ⟨w, hvw, hpw_inl⟩ :=
      prism_exists_inl_adj hp hpv_inl h11 (by rw [hpv_inr0]; decide)
    have hN_wu : G.neighborSet w = G.neighborSet u :=
      neighborSet_eq_of_adj_adj_of_completeBipartite hcomp hvw huv.symm
    obtain ⟨q, hq_adj, hq_role⟩ := role_exists_adj hp (.inl w) hpw_inl h10
    rcases q with t | t
    · have hut : G.Adj u t := by
        have : t ∈ G.neighborSet w := hq_adj; rwa [hN_wu] at this
      exact hnot20 <| by
        simpa [hpu_inl, hq_role] using
          role_adj hp ((complementaryPrism_adj_inl_inl G u t).mpr hut)
    · have hwt : w = t := hq_adj
      subst hwt
      have hwu_ne : w ≠ u := fun heq ↦ by
        rw [heq, hpu_inl] at hpw_inl; exact absurd hpw_inl (by decide)
      exact hnot02 <| by
        simpa [hq_role, hpu_inr] using role_adj hp
          ((complementaryPrism_adj_inr_inr G w u).mpr
            ⟨hwu_ne, not_adj_of_bipartite_path_two hbip huv hvw⟩)
  · obtain ⟨w, ⟨_, _⟩, hpw_inr⟩ :=
      prism_exists_inr_adj hp hpv_inr1 h10 (by rw [hpv_inl]; decide)
    have hpw_nbhd1 : ∀ q : V ⊕ V, (complementaryPrism G).Adj (.inr w) q → p q = 1 := fun q hq ↦
      (h0_iff (p q)).mp (by have := role_adj hp hq; rwa [hpw_inr] at this)
    have hpw_inl : p (.inl w) = 1 :=
      hpw_nbhd1 (.inl w) ((complementaryPrism_adj_inr_inl G w w).mpr rfl)
    have huw : G.Adj u w := by
      by_contra hnuw
      have hwu_ne : w ≠ u := fun heq ↦ by
        rw [heq, hpu_inl] at hpw_inl; exact absurd hpw_inl (by decide)
      have hpu1 : p (.inr u) = 1 := hpw_nbhd1 (.inr u)
        ((complementaryPrism_adj_inr_inr G w u).mpr ⟨hwu_ne, fun h ↦ hnuw h.symm⟩)
      exact absurd (hpu1.symm.trans hpu_inr) (by decide)
    have hN_vw : G.neighborSet v = G.neighborSet w :=
      neighborSet_eq_of_adj_adj_of_completeBipartite hcomp huv huw
    obtain ⟨t, hvt_c, hpt⟩ :=
      prism_exists_inr_adj hp hpv_inr1 h12 (by rw [hpv_inl]; decide)
    by_cases htw : t = w
    · subst htw; exact absurd (hpw_inr.symm.trans hpt) (by decide)
    · have hnwt : ¬ G.Adj w t := fun hwt_adj ↦ hvt_c.2 (by
        have : t ∈ G.neighborSet w := hwt_adj; rwa [← hN_vw] at this)
      have hpt1 : p (.inr t) = 1 := hpw_nbhd1 (.inr t)
        ((complementaryPrism_adj_inr_inr G w t).mpr ⟨Ne.symm htw, hnwt⟩)
      exact absurd (hpt1.symm.trans hpt) (by decide)
  · exact hpv_inr_ne2 hpv_inr2

end IsolatedCompleteBipartite

/-! ### 5. Unions of At Least Four Copies of `K₂` (Lemma 3.3) -/

section CopiesK2

private def mateK2 {t : ℕ} (x : Fin t × Fin 2) : Fin t × Fin 2 :=
  (x.1, if x.2 = 0 then 1 else 0)

private lemma copiesK2_adj_iff_mate {t : ℕ} (x y : Fin t × Fin 2) :
    (copiesK2 t).Adj x y ↔ y = mateK2 x := by
  rcases x with ⟨i, b⟩; rcases y with ⟨j, c⟩
  simp only [copiesK2_adj, mateK2, Prod.mk.injEq]
  fin_cases b <;> fin_cases c <;> simp [eq_comm]

/-- The complementary prism of `K_2^t` (`copiesK2 t`) with `t ≥ 4` does not admit a 3-role
assignment. -/
theorem not_hasKRoleAssignment_three_copiesK2 {t : ℕ} (ht : 4 ≤ t) :
    ¬ HasKRoleAssignment (complementaryPrism (copiesK2 t)) 3 := by
  intro h
  let i₀ : Fin t := ⟨0, by omega⟩
  let i₁ : Fin t := ⟨1, by omega⟩
  let i₂ : Fin t := ⟨2, by omega⟩
  let i₃ : Fin t := ⟨3, by omega⟩
  have hne : Nonempty (Fin t × Fin 2) := ⟨(i₀, 0)⟩
  have hno_loop_one : ∀ R : LoopedGraph (Fin 3),
      R.Adj 1 0 → R.Adj 1 1 → R.Adj 1 2 →
      ¬ HasRoleAssignment (complementaryPrism (copiesK2 t)) R := by
    rintro R h10 h11 h12 ⟨p, hp⟩
    obtain ⟨z, hpz⟩ := exists_inl_eq_one hp h10 h12 (i₀, 0)
    exact inl_ne_one_of_loop_one hp h10 h11 h12
      (fun y hy ↦ (copiesK2_adj_iff_mate z y).mp hy) hpz
  let f4 : Fin 4 → (Fin t × Fin 2) ⊕ (Fin t × Fin 2)
    | 0 => .inr (i₀, 0) | 1 => .inr (i₁, 0) | 2 => .inr (i₂, 0) | 3 => .inr (i₃, 0)
  have hf4_clique : ∀ a b : Fin 4, a ≠ b →
      (complementaryPrism (copiesK2 t)).Adj (f4 a) (f4 b) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;>
      simp_all [f4, i₀, i₁, i₂, i₃, complementaryPrism_adj_inr_inr, copiesK2_adj]
  have hrefute_pair_two : ∀ R : LoopedGraph (Fin 3),
      (R = roleGraph3₂ ∨ R = roleGraph3₅) →
      ∀ p : (Fin t × Fin 2) ⊕ (Fin t × Fin 2) → Fin 3,
      IsRoleAssignment (complementaryPrism (copiesK2 t)) R p →
      ∀ j : Fin t, p (.inr (j, 0)) = 2 → p (.inr (j, 1)) = 2 → False := by
    intro R hR25 p hp j hj0 hj1
    have hprops : R.Adj 1 0 ∧ R.Adj 2 1 ∧ ¬ R.Adj 0 2 := by
      rcases hR25 with rfl | rfl <;> (simp only [roleGraph3₂_adj, roleGraph3₅_adj]; decide)
    have hinl_ne0 : ∀ c : Fin 2, p (.inl (j, c)) ≠ 0 := fun c hc0 ↦ by
      have hrc : p (.inr (j, c)) = 2 := by fin_cases c <;> assumption
      exact hprops.2.2 <| by
        simpa [hc0, hrc] using
          role_adj hp ((complementaryPrism_adj_inl_inr _ (j, c) (j, c)).mpr rfl)
    have hinl_ne1 : ∀ c : Fin 2, p (.inl (j, c)) ≠ 1 := fun c hc1 ↦ by
      have hrc : p (.inr (j, c)) = 2 := by fin_cases c <;> assumption
      have hmate0 : p (.inl (mateK2 (j, c))) = 0 := prism_leaf_center_eq hp
        (fun y hy ↦ (copiesK2_adj_iff_mate (j, c) y).mp hy) hc1 hprops.1
        (by rw [hrc]; decide)
      exact hinl_ne0 (if c = 0 then 1 else 0) hmate0
    have h2 : ∀ c : Fin 2, p (.inl (j, c)) = 2 := fun c ↦ by
      rcases fin3_cases (p (.inl (j, c))) with h0 | h1 | h2
      · exact False.elim (hinl_ne0 c h0)
      · exact False.elim (hinl_ne1 c h1)
      · exact h2
    have hv1 : p (.inl (j, 1)) = 1 := by
      simpa [mateK2] using prism_leaf_center_eq hp
        (fun y hy ↦ (copiesK2_adj_iff_mate (j, 0) y).mp hy) (h2 0) hprops.2.1
        (by rw [hj0]; decide)
    exact hinl_ne1 1 hv1
  have hex_other : ∀ a b : Fin t, ∃ c : Fin t, c ≠ a ∧ c ≠ b := fun a b ↦ by
    by_cases h0 : i₀ ≠ a ∧ i₀ ≠ b
    · exact ⟨i₀, h0⟩
    · by_cases h1 : i₁ ≠ a ∧ i₁ ≠ b
      · exact ⟨i₁, h1⟩
      · refine ⟨i₂, ?_, ?_⟩ <;> (simp only [i₀, i₁, i₂, ne_eq, Fin.ext_iff] at *; omega)
  rcases (@hasKRoleAssignment_three_prism_iff_canonical _ hne (copiesK2 t)).mp h with
    ⟨p, hp⟩ | ⟨p, hp⟩ | hp3 | hp4 | ⟨p, hp⟩ | hp6 | ⟨p, hp⟩ | hp8 | hp9 | hp10
  · exact not_loopless_of_four_clique hp (by simp [roleGraph3₁_adj]) f4 hf4_clique
  · have h0_iff : ∀ w : Fin 3, roleGraph3₂.Adj 0 w ↔ w = 1 := by
      simp only [roleGraph3₂_adj]; decide
    have hinr_ne0 : ∀ x : Fin t × Fin 2, p (.inr x) ≠ 0 := fun x hx0 ↦ by
      obtain ⟨j₁, hj₁x, _⟩ := hex_other x.1 x.1
      obtain ⟨j₂, hj₂x, hj₂₁⟩ := hex_other x.1 j₁
      have h1 : ∀ j : Fin t, j ≠ x.1 → p (.inr (j, 0)) = 1 := fun j hj ↦ (h0_iff _).mp <| by
        simpa [hx0] using role_adj hp ((complementaryPrism_adj_inr_inr _ x (j, 0)).mpr
          ⟨fun heq ↦ hj (congrArg Prod.fst heq).symm, by simp [copiesK2_adj, Ne.symm hj]⟩)
      have hadj11 : roleGraph3₂.Adj 1 1 := by
        simpa [h1 j₁ hj₁x, h1 j₂ hj₂x] using role_adj hp
          ((complementaryPrism_adj_inr_inr _ (j₁, 0) (j₂, 0)).mpr
            ⟨fun heq ↦ hj₂₁ (congrArg Prod.fst heq).symm,
              by simp [copiesK2_adj, Ne.symm hj₂₁]⟩)
      exact absurd hadj11 (by simp [roleGraph3₂_adj])
    obtain ⟨z₀, hz₀⟩ := (isRoleAssignment_iff.mp hp).1 0
    rcases z₀ with x₁ | x₁
    · have hp_inr_x1 : p (.inr x₁) = 1 := (h0_iff _).mp <| by
        simpa [hz₀] using role_adj hp ((complementaryPrism_adj_inl_inr _ x₁ x₁).mpr rfl)
      obtain ⟨j, hjx, _⟩ := hex_other x₁.1 x₁.1
      have hj_two : ∀ c : Fin 2, p (.inr (j, c)) = 2 := fun c ↦ by
        have hadj : roleGraph3₂.Adj 1 (p (.inr (j, c))) := by
          simpa [hp_inr_x1] using role_adj hp
            ((complementaryPrism_adj_inr_inr _ x₁ (j, c)).mpr
              ⟨fun heq ↦ hjx (congrArg Prod.fst heq).symm,
                by simp [copiesK2_adj, Ne.symm hjx]⟩)
        have h02 : ∀ w : Fin 3, roleGraph3₂.Adj 1 w → w = 0 ∨ w = 2 := by
          simp only [roleGraph3₂_adj]; decide
        exact (h02 _ hadj).resolve_left (hinr_ne0 (j, c))
      exact hrefute_pair_two roleGraph3₂ (Or.inl rfl) p hp j (hj_two 0) (hj_two 1)
    · exact hinr_ne0 x₁ hz₀
  · exact hno_loop_one roleGraph3₃ (by simp [roleGraph3₃_adj]) (by simp [roleGraph3₃_adj])
      (by simp [roleGraph3₃_adj]) hp3
  · exact hno_loop_one roleGraph3₄ (by simp [roleGraph3₄_adj]) (by simp [roleGraph3₄_adj])
      (by simp [roleGraph3₄_adj]) hp4
  · have hno_inl_zero : ∀ q : (Fin t × Fin 2) ⊕ (Fin t × Fin 2) → Fin 3,
        IsRoleAssignment (complementaryPrism (copiesK2 t)) roleGraph3₅ q →
        ∀ x₁ : Fin t × Fin 2, q (.inl x₁) ≠ 0 := by
      intro q hq x₁ hx₁0
      have h0_mem : ∀ w : Fin 3, roleGraph3₅.Adj 0 w → w = 0 ∨ w = 1 := by
        simp only [roleGraph3₅_adj]; decide
      have h01 : roleGraph3₅.Adj 0 1 := by simp [roleGraph3₅_adj]
      have h12 : roleGraph3₅.Adj 1 2 := by simp [roleGraph3₅_adj]
      have hadj_x1 : roleGraph3₅.Adj 0 (q (.inr x₁)) := by
        simpa [hx₁0] using role_adj hq ((complementaryPrism_adj_inl_inr _ x₁ x₁).mpr rfl)
      rcases h0_mem _ hadj_x1 with hqx_inr0 | hqx_inr1
      · have hy₁_role : q (.inl (mateK2 x₁)) = 1 := prism_leaf_center_eq hq
          (fun y hy ↦ (copiesK2_adj_iff_mate x₁ y).mp hy) hx₁0 h01 (by rw [hqx_inr0]; decide)
        have hmate_mate : ∀ y, (copiesK2 t).Adj (mateK2 x₁) y → y = x₁ := fun y hy ↦ by
          have h1 := (copiesK2_adj_iff_mate (mateK2 x₁) y).mp hy
          rcases x₁ with ⟨i, b⟩; fin_cases b <;> simpa [mateK2] using h1
        have hy₁_inr : q (.inr (mateK2 x₁)) = 2 :=
          prism_leaf_inr_eq hq hmate_mate hy₁_role h12 (by rw [hx₁0]; decide)
        obtain ⟨j₁, hj₁x, _⟩ := hex_other x₁.1 x₁.1
        obtain ⟨j₂, hj₂x, hj₂₁⟩ := hex_other x₁.1 j₁
        have hj_one : ∀ j : Fin t, j ≠ x₁.1 → q (.inr (j, 0)) = 1 := fun j hj ↦ by
          have hadj0 : roleGraph3₅.Adj 0 (q (.inr (j, 0))) := by
            simpa [hqx_inr0] using role_adj hq ((complementaryPrism_adj_inr_inr _ x₁ (j, 0)).mpr
              ⟨fun heq ↦ hj (congrArg Prod.fst heq).symm,
                by simp [copiesK2_adj, Ne.symm hj]⟩)
          have hadj2 : roleGraph3₅.Adj 2 (q (.inr (j, 0))) := by
            simpa [hy₁_inr] using role_adj hq
              ((complementaryPrism_adj_inr_inr _ (mateK2 x₁) (j, 0)).mpr
                ⟨fun heq ↦ hj (congrArg Prod.fst heq).symm,
                  by simp [mateK2, copiesK2_adj, Ne.symm hj]⟩)
          have hinter : ∀ w : Fin 3, roleGraph3₅.Adj 0 w → roleGraph3₅.Adj 2 w → w = 1 := by
            simp only [roleGraph3₅_adj]; decide
          exact hinter _ hadj0 hadj2
        have hadj11 : roleGraph3₅.Adj 1 1 := by
          simpa [hj_one j₁ hj₁x, hj_one j₂ hj₂x] using role_adj hq
            ((complementaryPrism_adj_inr_inr _ (j₁, 0) (j₂, 0)).mpr
              ⟨fun heq ↦ hj₂₁ (congrArg Prod.fst heq).symm,
                by simp [copiesK2_adj, Ne.symm hj₂₁]⟩)
        exact absurd hadj11 (by simp [roleGraph3₅_adj])
      · obtain ⟨x₂, hx₂_c, hqx2⟩ :=
          prism_exists_inr_adj hq hqx_inr1 h12 (by rw [hx₁0]; decide)
        have hx12 : x₁.1 ≠ x₂.1 := fun heq ↦ by
          by_cases h2 : x₁.2 = x₂.2
          · exact hx₂_c.1 (Prod.ext heq h2)
          · exact hx₂_c.2 ⟨heq, h2⟩
        obtain ⟨j₃, hj₃1, hj₃2⟩ := hex_other x₁.1 x₂.1
        have hj3_two : ∀ c : Fin 2, q (.inr (j₃, c)) = 2 := fun c ↦ by
          have hadj1 : roleGraph3₅.Adj 1 (q (.inr (j₃, c))) := by
            simpa [hqx_inr1] using role_adj hq ((complementaryPrism_adj_inr_inr _ x₁ (j₃, c)).mpr
              ⟨fun heq ↦ hj₃1 (congrArg Prod.fst heq).symm,
                by simp [copiesK2_adj, Ne.symm hj₃1]⟩)
          have hadj2 : roleGraph3₅.Adj 2 (q (.inr (j₃, c))) := by
            simpa [hqx2] using role_adj hq ((complementaryPrism_adj_inr_inr _ x₂ (j₃, c)).mpr
              ⟨fun heq ↦ hj₃2 (congrArg Prod.fst heq).symm,
                by simp [copiesK2_adj, Ne.symm hj₃2]⟩)
          have hinter : ∀ w : Fin 3, roleGraph3₅.Adj 1 w → roleGraph3₅.Adj 2 w → w = 2 := by
            simp only [roleGraph3₅_adj]; decide
          exact hinter _ hadj1 hadj2
        exact hrefute_pair_two roleGraph3₅ (Or.inr rfl) q hq j₃ (hj3_two 0) (hj3_two 1)
    have hinl_eq1 : ∀ x : Fin t × Fin 2, p (.inl x) = 1 := fun x ↦ by
      rcases fin3_cases (p (.inl x)) with h0 | h1 | h2
      · exact False.elim (hno_inl_zero p hp x h0)
      · exact h1
      · let iso := swapZeroTwoIso (R := roleGraph3₅) (Or.inr (Or.inr rfl))
        exact False.elim (hno_inl_zero (iso ∘ p) (hp.comp_iso SimpleGraph.Iso.refl iso) x
          (by simp [iso, swapZeroTwoIso, h2]))
    have hadj11 : roleGraph3₅.Adj 1 1 := by
      simpa [hinl_eq1 (i₀, 0), hinl_eq1 (i₀, 1)] using role_adj hp
        ((complementaryPrism_adj_inl_inl _ (i₀, 0) (i₀, 1)).mpr (by simp [copiesK2_adj]))
    exact absurd hadj11 (by simp [roleGraph3₅_adj])
  · exact hno_loop_one roleGraph3₆ (by simp [roleGraph3₆_adj]) (by simp [roleGraph3₆_adj])
      (by simp [roleGraph3₆_adj]) hp6
  · exact not_loopless_of_four_clique hp (by simp [roleGraph3₇_adj]) f4 hf4_clique
  · exact hno_loop_one roleGraph3₈ (by simp [roleGraph3₈_adj]) (by simp [roleGraph3₈_adj])
      (by simp [roleGraph3₈_adj]) hp8
  · exact hno_loop_one roleGraph3₉ (by simp [roleGraph3₉_adj]) (by simp [roleGraph3₉_adj])
      (by simp [roleGraph3₉_adj]) hp9
  · exact hno_loop_one roleGraph3₁₀ (by simp [roleGraph3₁₀_adj]) (by simp [roleGraph3₁₀_adj])
      (by simp [roleGraph3₁₀_adj]) hp10

end CopiesK2

/-! ### 6. Disjoint Unions of Star Graphs (Lemma 3.4) -/

section StarUnions

private lemma star_component_center_of_two_le_degree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hstars : EveryComponentStar G) {u : V} (hu : 2 ≤ G.degree u) :
    let C := G.connectedComponentMk u
    C.toSimpleGraph = starGraph ⟨u, ConnectedComponent.connectedComponentMk_mem⟩ ∧
      ∃ v w : V, v ≠ w ∧ G.Adj u v ∧ G.Adj u w := by
  intro C
  have huC : u ∈ C := ConnectedComponent.connectedComponentMk_mem
  obtain ⟨_, r, hr⟩ := isStarGraph_iff_exists_eq_starGraph.mp (hstars C)
  have hcard : 1 < (G.neighborFinset u).card := by
    rw [card_neighborFinset_eq_degree]; omega
  obtain ⟨v, hv, w, hw, hvw⟩ := Finset.one_lt_card.mp hcard
  have huv : G.Adj u v := (mem_neighborFinset G u v).mp hv
  have huw : G.Adj u w := (mem_neighborFinset G u w).mp hw
  have hvC : v ∈ C := C.mem_supp_of_adj_mem_supp huC huv
  have hwC : w ∈ C := C.mem_supp_of_adj_mem_supp huC huw
  have hur : (⟨u, huC⟩ : C) = r := by
    by_contra hne
    have hadj_v : (starGraph r).Adj ⟨u, huC⟩ ⟨v, hvC⟩ := by
      rw [← hr, ConnectedComponent.toSimpleGraph_adj]; exact huv
    have hadj_w : (starGraph r).Adj ⟨u, huC⟩ ⟨w, hwC⟩ := by
      rw [← hr, ConnectedComponent.toSimpleGraph_adj]; exact huw
    rw [starGraph_adj] at hadj_v hadj_w
    exact hvw (congrArg Subtype.val ((hadj_v.2.resolve_left hne).trans
      (hadj_w.2.resolve_left hne).symm))
  exact ⟨hur ▸ hr, v, w, hvw, huv, huw⟩

private lemma star_component_leaf_unique_neighbor {V : Type*} {G : SimpleGraph V}
    {C : G.ConnectedComponent} {r : C} (hr : C.toSimpleGraph = starGraph r)
    {x : V} (hxC : x ∈ C) (hxr : x ≠ r.1) {y : V} (hxy : G.Adj x y) : y = r.1 := by
  have hyC : y ∈ C := C.mem_supp_of_adj_mem_supp hxC hxy
  have hadj : (starGraph r).Adj ⟨x, hxC⟩ ⟨y, hyC⟩ := by
    rw [← hr, ConnectedComponent.toSimpleGraph_adj]; exact hxy
  rw [starGraph_adj] at hadj
  exact congrArg Subtype.val (hadj.2.resolve_left fun h ↦ hxr (congrArg Subtype.val h))

/-- In a finite graph with at least two connected components, all of which are stars, if `G` is
not isomorphic to `K₂ ⊕g K_{1,m}` (`¬ IsK2PlusStar G`) and `u₁` has degree at least `2`, then
there is a complement edge `Gᶜ.Adj x y` outside `G.connectedComponentMk u₁`. -/
private lemma exists_compl_adj_outside_star_ge_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hstars : EveryComponentStar G) {u₁ : V} (hu₁ : 2 ≤ G.degree u₁)
    (htwo_comp : ∃ D₁ D₂ : G.ConnectedComponent, D₁ ≠ D₂) (hnex : ¬ IsK2PlusStar G) :
    ∃ x y : V, x ∉ G.connectedComponentMk u₁ ∧ y ∉ G.connectedComponentMk u₁ ∧ Gᶜ.Adj x y := by
  obtain ⟨_, v, w, hvw, huv, huw⟩ := star_component_center_of_two_le_degree hstars hu₁
  classical
  let C₁ := G.connectedComponentMk u₁
  obtain ⟨D₁, D₂, hD12⟩ := htwo_comp
  obtain ⟨C₂, hC21⟩ : ∃ C₂ : G.ConnectedComponent, C₂ ≠ C₁ :=
    if h1 : D₁ = C₁ then ⟨D₂, h1 ▸ hD12.symm⟩ else ⟨D₁, h1⟩
  by_contra hnone; push Not at hnone
  apply hnex
  have hall_comp : ∀ C : G.ConnectedComponent, C = C₂ ∨ C = C₁ := fun C ↦ by
    by_cases hC1 : C = C₁
    · exact Or.inr hC1
    · left
      by_cases hC2 : C = C₂
      · exact hC2
      · obtain ⟨x, hx⟩ := C.nonempty_supp
        obtain ⟨y, hy⟩ := C₂.nonempty_supp
        have hx1 : x ∉ C₁ := fun hx1 ↦ hC1 (ConnectedComponent.eq_of_common_vertex hx hx1)
        have hy1 : y ∉ C₁ := fun hy1 ↦ hC21 (ConnectedComponent.eq_of_common_vertex hy hy1)
        exact False.elim (hnone x y hx1 hy1
          ⟨fun hxy ↦ hC2 (ConnectedComponent.eq_of_common_vertex hx (hxy ▸ hy)),
            fun hadj ↦ hC2 (ConnectedComponent.eq_of_common_vertex
              (C.mem_supp_of_adj_mem_supp hx hadj) hy)⟩)
  have hiso_sum : G ≃g C₂.toSimpleGraph ⊕g C₁.toSimpleGraph :=
    isoSumOfTwoComponents hC21 hall_comp
  have hc2_clique : ∀ x y : C₂, x ≠ y → C₂.toSimpleGraph.Adj x y := fun ⟨x, hx⟩ ⟨y, hy⟩ hxy ↦ by
    rw [ConnectedComponent.toSimpleGraph_adj]
    have hx1 : x ∉ C₁ := fun hx1 ↦ hC21 (ConnectedComponent.eq_of_common_vertex hx hx1)
    have hy1 : y ∉ C₁ := fun hy1 ↦ hC21 (ConnectedComponent.eq_of_common_vertex hy hy1)
    by_contra hnadj
    exact hnone x y hx1 hy1 ⟨fun h ↦ hxy (Subtype.ext h), hnadj⟩
  obtain ⟨m₂, hm₂, ⟨e₂⟩⟩ := hstars C₂
  have hm₂_eq1 : m₂ = 1 := by
    by_contra hm₂_ne1
    let a : Fin 1 ⊕ Fin m₂ := .inr ⟨0, by omega⟩
    let b : Fin 1 ⊕ Fin m₂ := .inr ⟨1, by omega⟩
    have hadj_bip : (completeBipartiteGraph (Fin 1) (Fin m₂)).Adj a b := by
      simpa using e₂.map_adj_iff.mpr (hc2_clique _ _ (e₂.symm.injective.ne (by simp [a, b])))
    simp [a, b] at hadj_bip
  subst hm₂_eq1
  have hiso_k2 : completeBipartiteGraph (Fin 1) (Fin 1) ≃g completeGraph (Fin 2) :=
    (completeBipartiteFinOneIsoStar 1).trans ⟨Equiv.refl (Fin 2), fun {a b} ↦ by revert a b; decide⟩
  obtain ⟨m₁, _, ⟨e₁⟩⟩ := hstars C₁
  have hm₁_ge2 : 2 ≤ m₁ := by
    have huC1 : u₁ ∈ C₁ := ConnectedComponent.connectedComponentMk_mem
    have hvC1 : v ∈ C₁ := C₁.mem_supp_of_adj_mem_supp huC1 huv
    have hwC1 : w ∈ C₁ := C₁.mem_supp_of_adj_mem_supp huC1 huw
    have hc3 : ({⟨u₁, huC1⟩, ⟨v, hvC1⟩, ⟨w, hwC1⟩} : Finset C₁).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [Subtype.ext_iff, hvw]
      · simp [Subtype.ext_iff, G.ne_of_adj huv, G.ne_of_adj huw]
    have hle : ({⟨u₁, huC1⟩, ⟨v, hvC1⟩, ⟨w, hwC1⟩} : Finset C₁).card ≤ Fintype.card C₁ :=
      Finset.card_le_univ _
    have hcard_eq : Fintype.card C₁ = 1 + m₁ := by simpa using Fintype.card_congr e₁.toEquiv
    omega
  exact ⟨m₁, hm₁_ge2, ⟨hiso_sum.trans (Iso.sumCongr (e₂.trans hiso_k2) e₁)⟩⟩

/-- Let `G` be a finite graph without isolated vertices whose connected components are all stars
`K_{1,m_i}` (`m_i ≥ 1`), with at least two connected components and at least one vertex of degree
at least `2`. If `G` is not isomorphic to `K₂ ⊕g K_{1,m}` (`m ≥ 2`), then the complementary prism
of `G` does not admit a 3-role assignment. -/
theorem not_hasKRoleAssignment_three_of_stars_ge_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hnoiso : ∀ v : V, ¬ G.IsIsolated v) (hstars : EveryComponentStar G)
    (hge2 : ∃ u : V, 2 ≤ G.degree u)
    (htwo_comp : ∃ C₁ C₂ : G.ConnectedComponent, C₁ ≠ C₂)
    (hnex : ¬ IsK2PlusStar G) :
    ¬ HasKRoleAssignment (complementaryPrism G) 3 := by
  intro h
  obtain ⟨u₁, hu₁_deg⟩ := hge2
  let C₁ := G.connectedComponentMk u₁
  obtain ⟨hC1_star, v₁, w₁, hvw₁, huv₁, huw₁⟩ :=
    star_component_center_of_two_le_degree hstars hu₁_deg
  obtain ⟨x_out, y_out, hx_out, hy_out, hxy_out⟩ :=
    exists_compl_adj_outside_star_ge_two hstars hu₁_deg htwo_comp hnex
  classical
  have hne : Nonempty V := ⟨u₁⟩
  have hex_adj : ∀ v : V, ∃ w : V, G.Adj v w := fun v ↦ by
    by_contra hnone; push Not at hnone; exact hnoiso v hnone
  -- Refute every canonical role graph with `R.Adj 1 1`.
  have hno_loop_one : ∀ R : LoopedGraph (Fin 3),
      R.Adj 1 0 → R.Adj 1 1 → R.Adj 1 2 →
      ¬ HasRoleAssignment (complementaryPrism G) R := by
    rintro R h10 h11 h12 ⟨p, hp⟩
    obtain ⟨u, hpu_inl⟩ := exists_inl_eq_one hp h10 h12 u₁
    have hu_deg2 : 2 ≤ G.degree u := by
      by_contra hlt
      obtain ⟨c, huc⟩ := hex_adj u
      have huniq : ∀ y : V, G.Adj u y → y = c := fun y huy ↦ by
        by_contra hyc
        have hle : ({y, c} : Finset V).card ≤ (G.neighborFinset u).card :=
          Finset.card_le_card fun z hz ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rw [mem_neighborFinset]; rcases hz with rfl | rfl <;> assumption
        rw [Finset.card_pair hyc, card_neighborFinset_eq_degree] at hle; omega
      exact inl_ne_one_of_loop_one hp h10 h11 h12 huniq hpu_inl
    let Cu := G.connectedComponentMk u
    have huCu : u ∈ Cu := ConnectedComponent.connectedComponentMk_mem
    obtain ⟨hCu_star, _⟩ := star_component_center_of_two_le_degree hstars hu_deg2
    have hleaf_u : ∀ z : V, G.Adj u z → ∀ y : V, G.Adj z y → y = u := fun z huz y hzy ↦
      star_component_leaf_unique_neighbor hCu_star (Cu.mem_supp_of_adj_mem_supp huCu huz)
        (G.ne_of_adj huz).symm hzy
    have hpu_inr : p (.inr u) = 1 := by
      by_contra hne1
      obtain ⟨z, huz, hpz1⟩ := prism_exists_inl_adj hp hpu_inl h11 hne1
      exact inl_ne_one_of_loop_one hp h10 h11 h12 (hleaf_u z huz) hpz1
    obtain ⟨v, huv, hpv_inl⟩ := prism_exists_inl_adj hp hpu_inl h10 (by rw [hpu_inr]; decide)
    obtain ⟨w, huw, hpw_inl⟩ := prism_exists_inl_adj hp hpu_inl h12 (by rw [hpu_inr]; decide)
    have hinr_u_nbhd : ∀ z : V, Gᶜ.Adj u z → z ∉ Cu := fun z hadj hzCu ↦ by
      have hadj_star : (starGraph (⟨u, huCu⟩ : Cu)).Adj ⟨u, huCu⟩ ⟨z, hzCu⟩ :=
        starGraph_adj.mpr ⟨Subtype.coe_ne_coe.mp hadj.1, Or.inl rfl⟩
      rw [← hCu_star, ConnectedComponent.toSimpleGraph_adj] at hadj_star
      exact hadj.2 hadj_star
    by_cases h02 : R.Adj 0 2
    · have hpv_inr : p (.inr v) = 2 :=
        prism_leaf_inr_eq hp (hleaf_u v huv) hpv_inl h02 (by rw [hpu_inl]; decide)
      have hnot00 : ¬ R.Adj 0 0 := fun h00 ↦ absurd
        (prism_leaf_inr_eq hp (hleaf_u v huv) hpv_inl h00 (by rw [hpu_inl]; decide))
        (by rw [hpv_inr]; decide)
      have hpw_inr : p (.inr w) = 0 := prism_leaf_inr_eq hp (hleaf_u w huw) hpw_inl
        (R.adj_symm h02) (by rw [hpu_inl]; decide)
      obtain ⟨z, hzu_c, hpz0⟩ := prism_exists_inr_adj hp hpu_inr h10 (by rw [hpu_inl]; decide)
      have hz_out : z ∉ Cu := hinr_u_nbhd z hzu_c
      have hwCu : w ∈ Cu := Cu.mem_supp_of_adj_mem_supp huCu huw
      exact hnot00 <| by
        simpa [hpw_inr, hpz0] using role_adj hp
          ((complementaryPrism_adj_inr_inr G w z).mpr
            ⟨fun heq ↦ hz_out (heq ▸ hwCu),
              fun hadj ↦ hz_out (Cu.mem_supp_of_adj_mem_supp hwCu hadj)⟩)
    · obtain ⟨x₂, _, hpx₂_inr⟩ := prism_exists_inr_adj hp hpu_inr h10 (by rw [hpu_inl]; decide)
      obtain ⟨x₃, _, hpx₃_inr⟩ := prism_exists_inr_adj hp hpu_inr h12 (by rw [hpu_inl]; decide)
      have hx23_adj : G.Adj x₂ x₃ := by
        by_contra hnadj
        have hne23 : x₂ ≠ x₃ := fun heq ↦ by
          rw [heq, hpx₃_inr] at hpx₂_inr; exact absurd hpx₂_inr (by decide)
        exact h02 <| by
          simpa [hpx₂_inr, hpx₃_inr] using role_adj hp
            ((complementaryPrism_adj_inr_inr G x₂ x₃).mpr ⟨hne23, hnadj⟩)
      let C₂ := G.connectedComponentMk x₂
      obtain ⟨_, r₂, hr₂⟩ := isStarGraph_iff_exists_eq_starGraph.mp (hstars C₂)
      have hx₂C2 : x₂ ∈ C₂ := ConnectedComponent.connectedComponentMk_mem
      have hx₃C2 : x₃ ∈ C₂ := C₂.mem_supp_of_adj_mem_supp hx₂C2 hx23_adj
      have hadj_star2 : (starGraph r₂).Adj ⟨x₂, hx₂C2⟩ ⟨x₃, hx₃C2⟩ := by
        rw [← hr₂, ConnectedComponent.toSimpleGraph_adj]; exact hx23_adj
      obtain ⟨l₂, hl₂C2, hl₂_ne, hroles_cl⟩ : ∃ l₂ : V, l₂ ∈ C₂ ∧ l₂ ≠ r₂.1 ∧
          (p (.inr r₂.1) = 0 ∧ p (.inr l₂) = 2 ∨ p (.inr r₂.1) = 2 ∧ p (.inr l₂) = 0) := by
        rcases (starGraph_adj.mp hadj_star2).2 with hr_x2 | hr_x3
        · have heq : x₂ = r₂.1 := congrArg Subtype.val hr_x2
          exact ⟨x₃, hx₃C2, fun h ↦ G.ne_of_adj hx23_adj (heq.trans h.symm),
            Or.inl ⟨heq ▸ hpx₂_inr, hpx₃_inr⟩⟩
        · have heq : x₃ = r₂.1 := congrArg Subtype.val hr_x3
          exact ⟨x₂, hx₂C2, fun h ↦ G.ne_of_adj hx23_adj (h.trans heq.symm),
            Or.inr ⟨heq ▸ hpx₃_inr, hpx₂_inr⟩⟩
      have hleaf_l2 : ∀ y : V, G.Adj l₂ y → y = r₂.1 := fun y hly ↦
        star_component_leaf_unique_neighbor hr₂ hl₂C2 hl₂_ne hly
      have hpl₂_ne1 : p (.inl l₂) ≠ 1 := inl_ne_one_of_loop_one hp h10 h11 h12 hleaf_l2
      have hpl₂_eq : p (.inl l₂) = p (.inr l₂) := by
        have hadj_ll := role_adj hp ((complementaryPrism_adj_inl_inr G l₂ l₂).mpr rfl)
        rcases fin3_ne_one hpl₂_ne1 with hl0 | hl2 <;> rcases hroles_cl with ⟨_, hr2⟩ | ⟨_, hr0⟩
        · exact False.elim (h02 (by rwa [hl0, hr2] at hadj_ll))
        · exact hl0.trans hr0.symm
        · exact hl2.trans hr2.symm
        · exact False.elim (h02 (R.adj_symm (by rwa [hl2, hr0] at hadj_ll)))
      have hrl₂_adj1 : R.Adj (p (.inl l₂)) 1 := by
        rw [hpl₂_eq]
        rcases hroles_cl with ⟨_, hr2⟩ | ⟨_, hr0⟩
        · rw [hr2]; exact R.adj_symm h12
        · rw [hr0]; exact R.adj_symm h10
      have hpr₂_inl : p (.inl r₂.1) = 1 :=
        prism_leaf_center_eq hp hleaf_l2 rfl hrl₂_adj1 (fun h1 ↦ hpl₂_ne1 (hpl₂_eq.trans h1))
      have hpr₂_inr_ne1 : p (.inr r₂.1) ≠ 1 := by
        rcases hroles_cl with ⟨hr0, _⟩ | ⟨hr2, _⟩
        · rw [hr0]; decide
        · rw [hr2]; decide
      obtain ⟨z, hrz, hpz1⟩ := prism_exists_inl_adj hp hpr₂_inl h11 hpr₂_inr_ne1
      exact inl_ne_one_of_loop_one hp h10 h11 h12
        (fun y hzy ↦ star_component_leaf_unique_neighbor hr₂
          (C₂.mem_supp_of_adj_mem_supp r₂.2 hrz) (G.ne_of_adj hrz).symm hzy) hpz1
  have hu₁C1 : u₁ ∈ C₁ := ConnectedComponent.connectedComponentMk_mem
  have hv₁C1 : v₁ ∈ C₁ := C₁.mem_supp_of_adj_mem_supp hu₁C1 huv₁
  have hw₁C1 : w₁ ∈ C₁ := C₁.mem_supp_of_adj_mem_supp hu₁C1 huw₁
  have hleaf_c1 : ∀ z : V, G.Adj u₁ z → ∀ y : V, G.Adj z y → y = u₁ := fun z huz y hzy ↦
    star_component_leaf_unique_neighbor hC1_star (C₁.mem_supp_of_adj_mem_supp hu₁C1 huz)
      (G.ne_of_adj huz).symm hzy
  have hnadj_vw₁ : ¬ G.Adj v₁ w₁ := fun hadj ↦ G.ne_of_adj huw₁ (hleaf_c1 v₁ huv₁ w₁ hadj).symm
  have hcompl_out : ∀ {a z : V}, a ∈ C₁ → z ∉ C₁ → (complementaryPrism G).Adj (.inr a) (.inr z) :=
    fun haC1 hz_out ↦ (complementaryPrism_adj_inr_inr G _ _).mpr
      ⟨fun heq ↦ hz_out (heq ▸ haC1), fun hadj ↦ hz_out (C₁.mem_supp_of_adj_mem_supp haC1 hadj)⟩
  let f4 : Fin 4 → V ⊕ V
    | 0 => .inr v₁ | 1 => .inr w₁ | 2 => .inr x_out | 3 => .inr y_out
  have hf4_clique : ∀ a b : Fin 4, a ≠ b → (complementaryPrism G).Adj (f4 a) (f4 b) := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · exact absurd rfl hab
    · exact (complementaryPrism_adj_inr_inr G v₁ w₁).mpr ⟨hvw₁, hnadj_vw₁⟩
    · exact hcompl_out hv₁C1 hx_out
    · exact hcompl_out hv₁C1 hy_out
    · exact ((complementaryPrism_adj_inr_inr G v₁ w₁).mpr ⟨hvw₁, hnadj_vw₁⟩).symm
    · exact absurd rfl hab
    · exact hcompl_out hw₁C1 hx_out
    · exact hcompl_out hw₁C1 hy_out
    · exact (hcompl_out hv₁C1 hx_out).symm
    · exact (hcompl_out hw₁C1 hx_out).symm
    · exact absurd rfl hab
    · exact (complementaryPrism_adj_inr_inr G x_out y_out).mpr hxy_out
    · exact (hcompl_out hv₁C1 hy_out).symm
    · exact (hcompl_out hw₁C1 hy_out).symm
    · exact (complementaryPrism_adj_inr_inr G y_out x_out).mpr hxy_out.symm
    · exact absurd rfl hab
  let C₂ := G.connectedComponentMk x_out
  have hC21 : C₂ ≠ C₁ := fun heq ↦ hx_out (by
    have hmem : x_out ∈ C₂ := ConnectedComponent.connectedComponentMk_mem
    rwa [heq] at hmem)
  have hrefute_pair_02 : ∀ R : LoopedGraph (Fin 3), (R = roleGraph3₂ ∨ R = roleGraph3₅) →
      ∀ p : V ⊕ V → Fin 3, IsRoleAssignment (complementaryPrism G) R p →
      ∀ a b : V, a ∈ C₁ → b ∈ C₁ → p (.inr a) = 0 → p (.inr b) = 2 → False := by
    intro R hR25 p hp a b haC1 hbC1 ha0 hb2
    have hinter : ∀ w : Fin 3, R.Adj 0 w → R.Adj 2 w → w = 1 := by
      rcases hR25 with rfl | rfl <;> (simp only [roleGraph3₂_adj, roleGraph3₅_adj]; decide)
    have hnot11 : ¬ R.Adj 1 1 := by
      rcases hR25 with rfl | rfl <;> simp [roleGraph3₂_adj, roleGraph3₅_adj]
    have h1 : ∀ z : V, z ∉ C₁ → p (.inr z) = 1 := fun z hz ↦ hinter _
      (by simpa [ha0] using role_adj hp (hcompl_out haC1 hz))
      (by simpa [hb2] using role_adj hp (hcompl_out hbC1 hz))
    exact hnot11 <| by
      simpa [h1 x_out hx_out, h1 y_out hy_out] using
        role_adj hp ((complementaryPrism_adj_inr_inr G x_out y_out).mpr hxy_out)
  have hrefute_pair_12 : ∀ R : LoopedGraph (Fin 3), (R = roleGraph3₂ ∨ R = roleGraph3₅) →
      ∀ p : V ⊕ V → Fin 3, IsRoleAssignment (complementaryPrism G) R p →
      ∀ a b : V, a ∈ C₁ → b ∈ C₁ → p (.inr a) = 1 → p (.inr b) = 2 → False := by
    intro R hR25 p hp a b haC1 hbC1 ha1 hb2
    have hprops : R.Adj 1 0 ∧ R.Adj 2 1 ∧ ¬ R.Adj 0 2 := by
      rcases hR25 with rfl | rfl <;> (simp only [roleGraph3₂_adj, roleGraph3₅_adj]; decide)
    have hinter : ∀ w : Fin 3, R.Adj 1 w → R.Adj 2 w → w = 2 := by
      rcases hR25 with rfl | rfl <;> (simp only [roleGraph3₂_adj, roleGraph3₅_adj]; decide)
    have hall2 : ∀ z ∈ C₂, p (.inr z) = 2 := fun z hzC2 ↦ by
      have hz_out : z ∉ C₁ := fun hz1 ↦ hC21 (ConnectedComponent.eq_of_common_vertex hzC2 hz1)
      exact hinter _ (by simpa [ha1] using role_adj hp (hcompl_out haC1 hz_out))
        (by simpa [hb2] using role_adj hp (hcompl_out hbC1 hz_out))
    obtain ⟨⟨a₂, b₂, hab₂⟩, r₂, hr₂⟩ := isStarGraph_iff_exists_eq_starGraph.mp (hstars C₂)
    obtain ⟨⟨l₂, hl₂C2⟩, hl₂_sub⟩ : ∃ l : C₂, l ≠ r₂ :=
      if har : a₂ = r₂ then ⟨b₂, har ▸ hab₂.symm⟩ else ⟨a₂, har⟩
    have hleaf_l2 : ∀ y : V, G.Adj l₂ y → y = r₂.1 := fun y hly ↦
      star_component_leaf_unique_neighbor hr₂ hl₂C2 (fun h ↦ hl₂_sub (Subtype.ext h)) hly
    have hpl_inr := hall2 l₂ hl₂C2
    have hpr_inr := hall2 r₂.1 r₂.2
    rcases fin3_cases (p (.inl l₂)) with hpl0 | hpl1 | hpl2
    · exact hprops.2.2 <| by
        simpa [hpl0, hpl_inr] using role_adj hp ((complementaryPrism_adj_inl_inr G l₂ l₂).mpr rfl)
    · have hpr0 := prism_leaf_center_eq hp hleaf_l2 hpl1 hprops.1 (by rw [hpl_inr]; decide)
      exact hprops.2.2 <| by
        simpa [hpr0, hpr_inr] using
          role_adj hp ((complementaryPrism_adj_inl_inr G r₂.1 r₂.1).mpr rfl)
    · have hpr1 := prism_leaf_center_eq hp hleaf_l2 hpl2 hprops.2.1 (by rw [hpl_inr]; decide)
      obtain ⟨w, hrz_w, hpw0⟩ := prism_exists_inl_adj hp hpr1 hprops.1 (by rw [hpr_inr]; decide)
      exact hprops.2.2 <| by
        simpa [hpw0, hall2 w (C₂.mem_supp_of_adj_mem_supp r₂.2 hrz_w)] using
          role_adj hp ((complementaryPrism_adj_inl_inr G w w).mpr rfl)
  have hrefute_u1_zero : ∀ R : LoopedGraph (Fin 3), (R = roleGraph3₂ ∨ R = roleGraph3₅) →
      ∀ p : V ⊕ V → Fin 3, IsRoleAssignment (complementaryPrism G) R p →
      p (.inl u₁) = 0 → False := by
    intro R hR25 p hp hpu1_0
    have hprops : R.Adj 0 1 ∧ R.Adj 1 2 ∧ ¬ R.Adj 1 1 ∧
        (∀ w : Fin 3, R.Adj 0 w → w = 0 ∨ w = 1) := by
      rcases hR25 with rfl | rfl <;> (simp only [roleGraph3₂_adj, roleGraph3₅_adj]; decide)
    have hadj_u1 : R.Adj 0 (p (.inr u₁)) := by
      simpa [hpu1_0] using role_adj hp ((complementaryPrism_adj_inl_inr G u₁ u₁).mpr rfl)
    rcases hprops.2.2.2 _ hadj_u1 with hinr0 | hinr1
    · obtain ⟨v, huv, hpv1⟩ := prism_exists_inl_adj hp hpu1_0 hprops.1 (by rw [hinr0]; decide)
      have hpv_inr2 := prism_leaf_inr_eq hp (hleaf_c1 v huv) hpv1 hprops.2.1
        (by rw [hpu1_0]; decide)
      exact hrefute_pair_02 R hR25 p hp u₁ v hu₁C1 (C₁.mem_supp_of_adj_mem_supp hu₁C1 huv)
        hinr0 hpv_inr2
    · have hleaf_01 : ∀ z : V, G.Adj u₁ z → p (.inl z) = 0 ∨ p (.inl z) = 1 := fun z huz ↦
        hprops.2.2.2 _ <| by
          simpa [hpu1_0] using role_adj hp ((complementaryPrism_adj_inl_inl G u₁ z).mpr huz)
      obtain ⟨z, huz, hpz1⟩ : ∃ z : V, G.Adj u₁ z ∧ p (.inl z) = 1 := by
        rcases hleaf_01 v₁ huv₁ with hv0 | hv1
        · rcases hleaf_01 w₁ huw₁ with hw0 | hw1
          · have hv_inr1 := prism_leaf_inr_eq hp (hleaf_c1 v₁ huv₁) hv0 hprops.1
              (by rw [hpu1_0]; decide)
            have hw_inr1 := prism_leaf_inr_eq hp (hleaf_c1 w₁ huw₁) hw0 hprops.1
              (by rw [hpu1_0]; decide)
            refine False.elim (hprops.2.2.1 ?_)
            simpa [hv_inr1, hw_inr1] using
              role_adj hp ((complementaryPrism_adj_inr_inr G v₁ w₁).mpr ⟨hvw₁, hnadj_vw₁⟩)
          · exact ⟨w₁, huw₁, hw1⟩
        · exact ⟨v₁, huv₁, hv1⟩
      have hpz_inr2 := prism_leaf_inr_eq hp (hleaf_c1 z huz) hpz1 hprops.2.1
        (by rw [hpu1_0]; decide)
      exact hrefute_pair_12 R hR25 p hp u₁ z hu₁C1 (C₁.mem_supp_of_adj_mem_supp hu₁C1 huz)
        hinr1 hpz_inr2
  have hrefute_u1_one : ∀ R : LoopedGraph (Fin 3), (R = roleGraph3₂ ∨ R = roleGraph3₅) →
      ∀ p : V ⊕ V → Fin 3, IsRoleAssignment (complementaryPrism G) R p →
      p (.inl u₁) = 1 → False := by
    intro R hR25 p hp hpu1_1
    have hprops : R.Adj 1 0 ∧ R.Adj 1 2 ∧ R.Adj 2 2 ∧ ¬ R.Adj 1 1 ∧
        (∀ w : Fin 3, R.Adj 1 w → w = 0 ∨ w = 2) := by
      rcases hR25 with rfl | rfl <;> (simp only [roleGraph3₂_adj, roleGraph3₅_adj]; decide)
    have hadj_u1 : R.Adj 1 (p (.inr u₁)) := by
      simpa [hpu1_1] using role_adj hp ((complementaryPrism_adj_inl_inr G u₁ u₁).mpr rfl)
    rcases hprops.2.2.2.2 _ hadj_u1 with hinr0 | hinr2
    · obtain ⟨w, huw, hpw2⟩ := prism_exists_inl_adj hp hpu1_1 hprops.2.1 (by rw [hinr0]; decide)
      have hpw_inr2 := prism_leaf_inr_eq hp (hleaf_c1 w huw) hpw2 hprops.2.2.1
        (by rw [hpu1_1]; decide)
      exact hrefute_pair_02 R hR25 p hp u₁ w hu₁C1 (C₁.mem_supp_of_adj_mem_supp hu₁C1 huw)
        hinr0 hpw_inr2
    · obtain ⟨v, huv, hpv0⟩ := prism_exists_inl_adj hp hpu1_1 hprops.1 (by rw [hinr2]; decide)
      have hvC1 : v ∈ C₁ := C₁.mem_supp_of_adj_mem_supp hu₁C1 huv
      rcases hR25 with rfl | rfl
      · have h0_iff : ∀ q : Fin 3, roleGraph3₂.Adj 0 q ↔ q = 1 := by
          simp only [roleGraph3₂_adj]; decide
        have hpv_inr1 : p (.inr v) = 1 := (h0_iff _).mp <| by
          simpa [hpv0] using role_adj hp ((complementaryPrism_adj_inl_inr G v v).mpr rfl)
        obtain ⟨w, huw, hvw_ne⟩ : ∃ w : V, G.Adj u₁ w ∧ v ≠ w :=
          if hvv1 : v = v₁ then ⟨w₁, huw₁, hvv1 ▸ hvw₁⟩ else ⟨v₁, huv₁, hvv1⟩
        have hnadj_vw : ¬ G.Adj v w := fun hadj ↦ G.ne_of_adj huw (hleaf_c1 v huv w hadj).symm
        have hadj_uw : roleGraph3₂.Adj 1 (p (.inl w)) := by
          simpa [hpu1_1] using role_adj hp ((complementaryPrism_adj_inl_inl G u₁ w).mpr huw)
        rcases hprops.2.2.2.2 _ hadj_uw with hpw0 | hpw2
        · have hpw_inr1 : p (.inr w) = 1 := (h0_iff _).mp <| by
            simpa [hpw0] using role_adj hp ((complementaryPrism_adj_inl_inr G w w).mpr rfl)
          exact hprops.2.2.2.1 <| by
            simpa [hpv_inr1, hpw_inr1] using
              role_adj hp ((complementaryPrism_adj_inr_inr G v w).mpr ⟨hvw_ne, hnadj_vw⟩)
        · have hpw_inr2 := prism_leaf_inr_eq hp (hleaf_c1 w huw) hpw2 hprops.2.2.1
            (by rw [hpu1_1]; decide)
          exact hrefute_pair_12 roleGraph3₂ (Or.inl rfl) p hp v w hvC1
            (C₁.mem_supp_of_adj_mem_supp hu₁C1 huw) hpv_inr1 hpw_inr2
      · have h00 : roleGraph3₅.Adj 0 0 := by simp [roleGraph3₅_adj]
        have hpv_inr0 := prism_leaf_inr_eq hp (hleaf_c1 v huv) hpv0 h00 (by rw [hpu1_1]; decide)
        exact hrefute_pair_02 roleGraph3₅ (Or.inr rfl) p hp v u₁ hvC1 hu₁C1 hpv_inr0 hinr2
  rcases (@hasKRoleAssignment_three_prism_iff_canonical V hne G).mp h with
    ⟨p, hp⟩ | ⟨p, hp⟩ | hp3 | hp4 | ⟨p, hp⟩ | hp6 | ⟨p, hp⟩ | hp8 | hp9 | hp10
  · exact not_loopless_of_four_clique hp (by simp [roleGraph3₁_adj]) f4 hf4_clique
  · rcases fin3_cases (p (.inl u₁)) with h0 | h1 | h2
    · exact hrefute_u1_zero roleGraph3₂ (Or.inl rfl) p hp h0
    · exact hrefute_u1_one roleGraph3₂ (Or.inl rfl) p hp h1
    · have h2_sub : ∀ w : Fin 3, roleGraph3₂.Adj 2 w → w = 1 ∨ w = 2 := by
        simp only [roleGraph3₂_adj]; decide
      have h21 : roleGraph3₂.Adj 2 1 := by simp [roleGraph3₂_adj]
      have h10 : roleGraph3₂.Adj 1 0 := by simp [roleGraph3₂_adj]
      have hadj_u1 : roleGraph3₂.Adj 2 (p (.inr u₁)) := by
        simpa [h2] using role_adj hp ((complementaryPrism_adj_inl_inr G u₁ u₁).mpr rfl)
      rcases h2_sub _ hadj_u1 with hinr1 | hinr2
      · have hleaf_12 : ∀ z : V, G.Adj u₁ z → p (.inl z) = 1 ∨ p (.inl z) = 2 := fun z huz ↦
          h2_sub _ <| by
            simpa [h2] using role_adj hp ((complementaryPrism_adj_inl_inl G u₁ z).mpr huz)
        obtain ⟨z, huz, hpz1⟩ : ∃ z : V, G.Adj u₁ z ∧ p (.inl z) = 1 := by
          rcases hleaf_12 v₁ huv₁ with hv1 | hv2
          · exact ⟨v₁, huv₁, hv1⟩
          · rcases hleaf_12 w₁ huw₁ with hw1 | hw2
            · exact ⟨w₁, huw₁, hw1⟩
            · have hv_inr1 := prism_leaf_inr_eq hp (hleaf_c1 v₁ huv₁) hv2 h21
                (by rw [h2]; decide)
              have hw_inr1 := prism_leaf_inr_eq hp (hleaf_c1 w₁ huw₁) hw2 h21
                (by rw [h2]; decide)
              have hadj11 : roleGraph3₂.Adj 1 1 := by
                simpa [hv_inr1, hw_inr1] using
                  role_adj hp ((complementaryPrism_adj_inr_inr G v₁ w₁).mpr ⟨hvw₁, hnadj_vw₁⟩)
              exact False.elim (by simp [roleGraph3₂_adj] at hadj11)
        have hpz_inr0 := prism_leaf_inr_eq hp (hleaf_c1 z huz) hpz1 h10 (by rw [h2]; decide)
        have hzC1 : z ∈ C₁ := C₁.mem_supp_of_adj_mem_supp hu₁C1 huz
        have hadj1 : roleGraph3₂.Adj 1 (p (.inr x_out)) := by
          simpa [hinr1] using role_adj hp (hcompl_out hu₁C1 hx_out)
        have hadj0 : roleGraph3₂.Adj 0 (p (.inr x_out)) := by
          simpa [hpz_inr0] using role_adj hp (hcompl_out hzC1 hx_out)
        have hempty : ∀ w : Fin 3, roleGraph3₂.Adj 1 w → roleGraph3₂.Adj 0 w → False := by
          simp only [roleGraph3₂_adj]; decide
        exact hempty _ hadj1 hadj0
      · obtain ⟨v, huv, hpv1⟩ := prism_exists_inl_adj hp h2 h21 (by rw [hinr2]; decide)
        have hpv_inr0 := prism_leaf_inr_eq hp (hleaf_c1 v huv) hpv1 h10 (by rw [h2]; decide)
        exact hrefute_pair_02 roleGraph3₂ (Or.inl rfl) p hp v u₁
          (C₁.mem_supp_of_adj_mem_supp hu₁C1 huv) hu₁C1 hpv_inr0 hinr2
  · exact hno_loop_one roleGraph3₃ (by simp [roleGraph3₃_adj]) (by simp [roleGraph3₃_adj])
      (by simp [roleGraph3₃_adj]) hp3
  · exact hno_loop_one roleGraph3₄ (by simp [roleGraph3₄_adj]) (by simp [roleGraph3₄_adj])
      (by simp [roleGraph3₄_adj]) hp4
  · rcases fin3_cases (p (.inl u₁)) with h0 | h1 | h2
    · exact hrefute_u1_zero roleGraph3₅ (Or.inr rfl) p hp h0
    · exact hrefute_u1_one roleGraph3₅ (Or.inr rfl) p hp h1
    · let iso := swapZeroTwoIso (R := roleGraph3₅) (Or.inr (Or.inr rfl))
      exact hrefute_u1_zero roleGraph3₅ (Or.inr rfl) (iso ∘ p)
        (hp.comp_iso SimpleGraph.Iso.refl iso) (by simp [iso, swapZeroTwoIso, h2])
  · exact hno_loop_one roleGraph3₆ (by simp [roleGraph3₆_adj]) (by simp [roleGraph3₆_adj])
      (by simp [roleGraph3₆_adj]) hp6
  · exact not_loopless_of_four_clique hp (by simp [roleGraph3₇_adj]) f4 hf4_clique
  · exact hno_loop_one roleGraph3₈ (by simp [roleGraph3₈_adj]) (by simp [roleGraph3₈_adj])
      (by simp [roleGraph3₈_adj]) hp8
  · exact hno_loop_one roleGraph3₉ (by simp [roleGraph3₉_adj]) (by simp [roleGraph3₉_adj])
      (by simp [roleGraph3₉_adj]) hp9
  · exact hno_loop_one roleGraph3₁₀ (by simp [roleGraph3₁₀_adj]) (by simp [roleGraph3₁₀_adj])
      (by simp [roleGraph3₁₀_adj]) hp10

end StarUnions

end Papers.arxiv_2402_06068
