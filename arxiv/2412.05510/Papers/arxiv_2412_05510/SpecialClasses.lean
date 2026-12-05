module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Diogo Kendy Matsumoto,
"Travel groupoids on complete multipartite graphs", arXiv:2412.05510v1,
https://arxiv.org/abs/2412.05510v1 (published in Bull. Iran. Math. Soc. 51 (2025)).
Original paper copyright (c) 2024 Diogo Kendy Matsumoto, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original author is implied. See README.md. -/

public import PaperLib.Combinatorics.SpectralGraph.SpectralTuran
public import PaperLib.Combinatorics.TravelGroupoid.Basic
public import PaperLib.Combinatorics.VertexSpan.Metric

/-!
# Travel Groupoids on Complete Graphs, Complete Bipartite Graphs, and Star Graphs

This module formalizes Section 4 of Diogo Kendy Matsumoto, *Travel groupoids on complete
multipartite graphs* (`arXiv:2412.05510v1`), characterizing travel groupoids on special classes of
complete multipartite graphs and establishing the maximal associative subgroupoid exchange
characterization of complete multipartite travel graphs:

1. **Complete graphs and associativity**: a magma `(V, *)` is a travel groupoid whose associated
   graph `SimpleGraph.travelGraph V` is complete (`⊤`) if and only if `u * v = v` for all
   `u, v : V`, if and only if `(V, *)` is an associative travel groupoid
   (`tfae_travelGraph_eq_top`).
2. **Subgroupoids and cliques**: every `Subsemigroup` of a travel groupoid is again a travel
   groupoid (`Subsemigroup.instIsTravelGroupoid`) whose associated graph is the induced subgraph on
   its carrier (`SimpleGraph.travelGraph_subsemigroup`), yielding explicit equivalences between
   (all, or nonempty) associative `Subsemigroup`s and (all, or nonempty) cliques of the associated
   graph (`SimpleGraph.assocSubsemigroupEquivClique`,
   `SimpleGraph.nonemptyAssocSubsemigroupEquivClique`).
3. **Associative subgroupoids of complete multipartite travel groupoids**: any travel groupoid on a
   complete multipartite graph with `l` nonempty parts possesses an associative subgroupoid of
   cardinality `l`
   (`SimpleGraph.TravelGroupoidOn.exists_assoc_subsemigroup_card_completeMultipartiteGraphFin`).
4. **Maximal associative subgroupoid exchange characterization**: for any nonempty travel groupoid
   `(V, *)` (without finiteness hypotheses), `SimpleGraph.travelGraph V` is complete multipartite
   if and only if for every maximal associative subgroupoid `W` and every `v ∈ Set.univ \ W`,
   there exists `w ∈ W` such that `(W \ {w}) ∪ {v}` is a maximal associative subgroupoid
   (`SimpleGraph.isCompleteMultipartite_travelGraph_iff_maximal_assoc_exchange`).
5. **Condition `(tcb)` and complete bipartite graphs**: on a nontrivial travel groupoid `(V, *)`,
   `SimpleGraph.travelGraph V` is complete bipartite if and only if `IsTcb V` holds
   (`SimpleGraph.isCompleteBipartite_travelGraph_iff_isTcb`), with sharpness of `[Nontrivial V]`
   witnessed on `Fin 1`.
6. **Left units and star graphs**: left units `IsLeftUnit e` correspond to universal vertices in
   `SimpleGraph.travelGraph V` (`SimpleGraph.isLeftUnit_iff_isUniversal`), and on a nontrivial
   travel groupoid `(V, *)`, `SimpleGraph.travelGraph V` is a star graph if and only if `IsTcb V`
   holds and `V` admits a left unit
   (`SimpleGraph.isStar_travelGraph_iff_isTcb_and_exists_isLeftUnit`), supplemented by concrete
   witnesses on $K_{1, 3}$, $K_{2, 2}$, and $K_3$.

## Main declarations

- `tfae_travelGraph_eq_top`, `isTravelGroupoid_and_travelGraph_eq_top_iff`,
  `forall_mul_eq_right_iff_isTravelGroupoid_and_associative`,
  `SimpleGraph.travelGraph_eq_top_iff_associative`.
- `Subsemigroup.instIsTravelGroupoid`, `SimpleGraph.travelGraph_subsemigroup`,
  `SimpleGraph.IsClique.mul_mem_of_travelGraph_eq`, `SimpleGraph.assocSubsemigroupEquivClique`,
  `SimpleGraph.nonemptyAssocSubsemigroupEquivClique`.
- `IsAssocSubgroupoid`, `isAssocSubgroupoid_iff_isClique`,
  `maximal_isAssocSubgroupoid_iff_maximal_isClique`,
  `SimpleGraph.TravelGroupoidOn.exists_assoc_subsemigroup_card_completeMultipartiteGraphFin`,
  `SimpleGraph.TravelGroupoidOn.exists_finset_card_isAssocSubgroupoid_completeMultipartiteGraphFin`,
  `SimpleGraph.TravelGroupoidOn.exists_assoc_subsemigroup_card_completeMultipartiteGraph`.
- `SimpleGraph.isCompleteMultipartite_travelGraph_iff_maximal_assoc_exchange`,
  `SimpleGraph.TravelGroupoidOn.isCompleteMultipartite_iff_maximal_assoc_exchange`.
- `IsTcb`, `SimpleGraph.TravelGroupoidOn.IsTcb`,
  `SimpleGraph.isCompleteBipartite_travelGraph_iff_isTcb`,
  `SimpleGraph.exists_isTcb_and_not_isCompleteBipartite_fin1`.
- `IsLeftUnit`, `SimpleGraph.TravelGroupoidOn.IsLeftUnit`,
  `SimpleGraph.isLeftUnit_iff_isUniversal`,
  `SimpleGraph.isStar_travelGraph_iff_isTcb_and_exists_isLeftUnit`,
  `SimpleGraph.starFourTravelGroupoid`, `SimpleGraph.k22TravelGroupoid`.

## Source correspondence

Corresponds to Section 4 (lines 587–770) of `main.tex`
(`arXiv:2412.05510v1`):
- Theorem 4.1 (complete graphs and associativity, lines 591–620): `tfae_travelGraph_eq_top`,
  `isTravelGroupoid_and_travelGraph_eq_top_iff`,
  `forall_mul_eq_right_iff_isTravelGroupoid_and_associative`,
  `SimpleGraph.travelGraph_eq_top_iff_forall_mul_eq_right`,
  `SimpleGraph.travelGraph_eq_top_iff_associative`.
- Subgroupoid inheritance & Corollary 4.2 (associative subgroupoid–clique correspondence,
  lines 623–631): `Subsemigroup.instIsTravelGroupoid`, `SimpleGraph.travelGraph_subsemigroup`,
  `SimpleGraph.IsClique.mul_mem_of_travelGraph_eq`, `SimpleGraph.assocSubsemigroupEquivClique`,
  `SimpleGraph.nonemptyAssocSubsemigroupEquivClique`.
- Corollary 4.3 (lines 633–635):
  `SimpleGraph.TravelGroupoidOn.exists_assoc_subsemigroup_card_completeMultipartiteGraphFin`,
  `SimpleGraph.TravelGroupoidOn.exists_finset_card_isAssocSubgroupoid_completeMultipartiteGraphFin`,
  `SimpleGraph.TravelGroupoidOn.exists_assoc_subsemigroup_card_completeMultipartiteGraph`.
- Theorem 4.4 (lines 640–706): `IsAssocSubgroupoid`, `isAssocSubgroupoid_iff_isClique`,
  `maximal_isAssocSubgroupoid_iff_maximal_isClique`,
  `Subsemigroup.maximal_associative_iff_maximal_isAssocSubgroupoid`,
  `SimpleGraph.isCompleteMultipartite_travelGraph_iff_maximal_assoc_exchange`,
  `SimpleGraph.TravelGroupoidOn.isCompleteMultipartite_iff_maximal_assoc_exchange`.
- Condition `(tcb)` & Theorem 4.5 (lines 713–747): `IsTcb`, `SimpleGraph.TravelGroupoidOn.IsTcb`,
  `SimpleGraph.isCompleteBipartite_travelGraph_iff_isTcb`,
  `SimpleGraph.exists_isTcb_and_not_isCompleteBipartite_fin1`.
- Definition 4.6 & Theorem 4.7 (lines 750–770): `IsLeftUnit`,
  `SimpleGraph.TravelGroupoidOn.IsLeftUnit`, `SimpleGraph.isLeftUnit_iff_isUniversal`,
  `SimpleGraph.isStar_travelGraph_iff_isTcb_and_exists_isLeftUnit`,
  `SimpleGraph.starFourTravelGroupoid`, `SimpleGraph.k22TravelGroupoid`.

-/

@[expose] public section

namespace Papers.arxiv_2412_05510

open _root_.SimpleGraph

/-! ### 1. Complete Graphs, Right-Zero Multiplication, and Associativity -/

section CompleteGraph
variable {V : Type*} [Mul V]

/-- A magma `(V, *)` is a travel groupoid whose associated graph `SimpleGraph.travelGraph V` is
complete (`⊤`) if and only if `u * v = v` holds for all `u, v : V`. -/
theorem isTravelGroupoid_and_travelGraph_eq_top_iff :
    (IsTravelGroupoid V ∧ SimpleGraph.travelGraph V = ⊤) ↔ ∀ u v : V, u * v = v := by
  refine ⟨fun ⟨htg, htop⟩ u v ↦ ?_, fun h ↦ ?_⟩
  · obtain rfl | hne := eq_or_ne u v
    · exact @IsTravelGroupoid.mul_self V _ htg u
    · have hadj : (SimpleGraph.travelGraph V).Adj u v := htop ▸ (SimpleGraph.top_adj u v).2 hne
      exact ((@SimpleGraph.travelGraph_adj V _ htg u v).mp hadj).2
  · have htg : IsTravelGroupoid V :=
      { mul_mul_self := fun u v ↦ h (u * v) u
        eq_of_mul_mul_right := fun {u v} hv ↦ ((h (u * v) v).symm.trans hv).symm }
    refine ⟨htg, ?_⟩
    ext u v
    rw [@SimpleGraph.travelGraph_adj V _ htg, SimpleGraph.top_adj]
    exact and_iff_left (h u v)

/-- Right-zero multiplication `∀ u v : V, u * v = v` holds in a magma `(V, *)` if and only if
`(V, *)` is an associative travel groupoid. -/
theorem forall_mul_eq_right_iff_isTravelGroupoid_and_associative :
    (∀ u v : V, u * v = v) ↔ (IsTravelGroupoid V ∧ Std.Associative (· * · : V → V → V)) := by
  refine ⟨fun h ↦ ⟨(isTravelGroupoid_and_travelGraph_eq_top_iff.mpr h).1,
      ⟨fun u v w ↦ by rw [h, h, h]⟩⟩, fun ⟨htg, hassoc⟩ u v ↦ ?_⟩
  have hstep : v * (u * v) = v :=
    (hassoc.assoc v u v).symm.trans (@IsTravelGroupoid.mul_mul_self V _ htg v u)
  exact ((@IsTravelGroupoid.mul_eq_left_iff V _ htg v (u * v)).mp hstep).symm

/-- A magma `(V, *)` is a travel groupoid on the complete graph `⊤` if and only if it is an
associative travel groupoid. -/
theorem isTravelGroupoid_and_travelGraph_eq_top_iff_associative :
    (IsTravelGroupoid V ∧ SimpleGraph.travelGraph V = ⊤) ↔
      (IsTravelGroupoid V ∧ Std.Associative (· * · : V → V → V)) :=
  isTravelGroupoid_and_travelGraph_eq_top_iff.trans
    forall_mul_eq_right_iff_isTravelGroupoid_and_associative

/-- Three-way equivalence for a magma `(V, *)`: `(1)` travel groupoid on `⊤`, `(2)` right-zero
multiplication `u * v = v`, and `(3)` associative travel groupoid. -/
theorem tfae_travelGraph_eq_top :
    List.TFAE [IsTravelGroupoid V ∧ SimpleGraph.travelGraph V = ⊤, ∀ u v : V, u * v = v,
      IsTravelGroupoid V ∧ Std.Associative (· * · : V → V → V)] := by
  tfae_have 1 ↔ 2 := isTravelGroupoid_and_travelGraph_eq_top_iff
  tfae_have 2 ↔ 3 := forall_mul_eq_right_iff_isTravelGroupoid_and_associative
  tfae_finish

end CompleteGraph

namespace SimpleGraph

section CompleteGraphTravelGroupoid
variable {V : Type*} [Mul V] [IsTravelGroupoid V]

/-- For a travel groupoid `(V, *)`, its associated graph is complete (`⊤`) if and only if
`u * v = v` holds for all `u, v : V`. -/
theorem travelGraph_eq_top_iff_forall_mul_eq_right :
    travelGraph V = ⊤ ↔ ∀ u v : V, u * v = v :=
  (and_iff_right ‹IsTravelGroupoid V›).symm.trans isTravelGroupoid_and_travelGraph_eq_top_iff

/-- For a travel groupoid `(V, *)`, its associated graph is complete (`⊤`) if and only if `*` is
associative on `V`. -/
theorem travelGraph_eq_top_iff_associative :
    travelGraph V = ⊤ ↔ Std.Associative (· * · : V → V → V) := by
  rw [travelGraph_eq_top_iff_forall_mul_eq_right,
    forall_mul_eq_right_iff_isTravelGroupoid_and_associative, and_iff_right ‹IsTravelGroupoid V›]

end CompleteGraphTravelGroupoid

namespace TravelGroupoidOn

/-- For `T : G.TravelGroupoidOn`, `G = ⊤` holds if and only if `T u v = v` for all `u, v : V`. -/
theorem eq_top_iff_forall_apply_eq_right {V : Type*} {G : SimpleGraph V}
    (T : G.TravelGroupoidOn) : G = ⊤ ↔ ∀ u v : V, T u v = v := by
  have h := @travelGraph_eq_top_iff_forall_mul_eq_right V T.toMul T.toMul_isTravelGroupoid
  rwa [T.travelGraph_toMul] at h

/-- For `T : G.TravelGroupoidOn`, `G = ⊤` holds if and only if `T` is associative. -/
theorem eq_top_iff_associative {V : Type*} {G : SimpleGraph V}
    (T : G.TravelGroupoidOn) : G = ⊤ ↔ Std.Associative (T : V → V → V) := by
  have h := @travelGraph_eq_top_iff_associative V T.toMul T.toMul_isTravelGroupoid
  rwa [T.travelGraph_toMul] at h

end TravelGroupoidOn
end SimpleGraph

/-! ### 2. Subgroupoids and Equivalence Between Associative Subgroupoids and Cliques -/

/-- Every `*`-closed subset (`Subsemigroup`) of a travel groupoid inherits a travel groupoid
structure. -/
instance Subsemigroup.instIsTravelGroupoid {V : Type*} [Mul V] [IsTravelGroupoid V]
    (W : Subsemigroup V) : IsTravelGroupoid W where
  mul_mul_self u v := Subtype.ext (IsTravelGroupoid.mul_mul_self u.1 v.1)
  eq_of_mul_mul_right h :=
    Subtype.ext (IsTravelGroupoid.eq_of_mul_mul_right (congrArg Subtype.val h))

namespace SimpleGraph

section SubgroupoidClique

variable {V : Type*} [Mul V] [IsTravelGroupoid V]

/-- The associated travel graph of a subgroupoid `W : Subsemigroup V` equals the subgraph of
`SimpleGraph.travelGraph V` induced on `(W : Set V)`. -/
theorem travelGraph_subsemigroup (W : Subsemigroup V) :
    travelGraph W = (travelGraph V).induce (W : Set V) := by
  ext ⟨u, hu⟩ ⟨v, hv⟩
  simp [Subtype.ext_iff]

/-- In a travel groupoid `(V, *)` on `G` (`hG : G = SimpleGraph.travelGraph V`), any two elements
`u, v` of a clique `s` satisfy `u * v = v`. -/
theorem IsClique.mul_eq_right_of_travelGraph_eq {G : SimpleGraph V} (hG : G = travelGraph V)
    {s : Set V} (hs : G.IsClique s) {u v : V} (hu : u ∈ s) (hv : v ∈ s) : u * v = v := by
  obtain rfl | hne := eq_or_ne u v
  · exact IsTravelGroupoid.mul_self u
  · have hadj : (travelGraph V).Adj u v := hG ▸ hs hu hv hne
    exact (travelGraph_adj.mp hadj).2

/-- Every clique `s` of `G` (`hG : G = SimpleGraph.travelGraph V`) is closed under `*`. -/
theorem IsClique.mul_mem_of_travelGraph_eq {G : SimpleGraph V} (hG : G = travelGraph V)
    {s : Set V} (hs : G.IsClique s) {u v : V} (hu : u ∈ s) (hv : v ∈ s) : u * v ∈ s := by
  rw [IsClique.mul_eq_right_of_travelGraph_eq hG hs hu hv]
  exact hv

/-- A subgroupoid `W : Subsemigroup V` of a travel groupoid `(V, *)` on `G`
(`hG : G = SimpleGraph.travelGraph V`) is associative if and only if `(W : Set V)` is a clique of
`G`. -/
theorem associative_subsemigroup_iff_isClique {G : SimpleGraph V} (hG : G = travelGraph V)
    (W : Subsemigroup V) :
    Std.Associative (· * · : W → W → W) ↔ G.IsClique (W : Set V) := by
  subst hG
  rw [← travelGraph_eq_top_iff_associative, travelGraph_subsemigroup, induce_eq_top]

@[simp]
theorem associative_subsemigroup_iff_isClique_travelGraph (W : Subsemigroup V) :
    Std.Associative (· * · : W → W → W) ↔ (travelGraph V).IsClique (W : Set V) :=
  associative_subsemigroup_iff_isClique rfl W

/-- Explicit bijection between associative subgroupoids (`Subsemigroup V`) of a travel groupoid on
`G` (`hG : G = SimpleGraph.travelGraph V`) and cliques of `G`. -/
def assocSubsemigroupEquivClique {G : SimpleGraph V} (hG : G = travelGraph V) :
    { W : Subsemigroup V // Std.Associative (· * · : W → W → W) } ≃
      { s : Set V // G.IsClique s } where
  toFun W := ⟨(W.1 : Set V), (associative_subsemigroup_iff_isClique hG W.1).mp W.2⟩
  invFun s :=
    ⟨⟨s.1, fun hu hv ↦ IsClique.mul_mem_of_travelGraph_eq hG s.2 hu hv⟩,
      (associative_subsemigroup_iff_isClique hG _).mpr s.2⟩
  left_inv _ := Subtype.ext (Subsemigroup.ext fun _ ↦ Iff.rfl)
  right_inv _ := Subtype.ext rfl

@[simp]
theorem assocSubsemigroupEquivClique_apply {G : SimpleGraph V} (hG : G = travelGraph V)
    (W : { W : Subsemigroup V // Std.Associative (· * · : W → W → W) }) :
    ((assocSubsemigroupEquivClique hG W) : Set V) = (W.1 : Set V) := rfl

@[simp]
theorem assocSubsemigroupEquivClique_symm_apply {G : SimpleGraph V} (hG : G = travelGraph V)
    (s : { s : Set V // G.IsClique s }) :
    (((assocSubsemigroupEquivClique hG).symm s : Subsemigroup V) : Set V) = s.1 := rfl

/-- Explicit bijection between nonempty associative subgroupoids (`Subsemigroup V`) of a travel
groupoid on `G` (`hG : G = SimpleGraph.travelGraph V`) and nonempty cliques of `G`. -/
def nonemptyAssocSubsemigroupEquivClique {G : SimpleGraph V} (hG : G = travelGraph V) :
    { W : Subsemigroup V // (W : Set V).Nonempty ∧ Std.Associative (· * · : W → W → W) } ≃
      { s : Set V // s.Nonempty ∧ G.IsClique s } where
  toFun W := ⟨(W.1 : Set V), W.2.1, (associative_subsemigroup_iff_isClique hG W.1).mp W.2.2⟩
  invFun s :=
    ⟨⟨s.1, fun hu hv ↦ IsClique.mul_mem_of_travelGraph_eq hG s.2.2 hu hv⟩,
      s.2.1, (associative_subsemigroup_iff_isClique hG _).mpr s.2.2⟩
  left_inv _ := Subtype.ext (Subsemigroup.ext fun _ ↦ Iff.rfl)
  right_inv _ := Subtype.ext rfl

@[simp]
theorem nonemptyAssocSubsemigroupEquivClique_apply {G : SimpleGraph V} (hG : G = travelGraph V)
    (W : { W : Subsemigroup V // (W : Set V).Nonempty ∧ Std.Associative (· * · : W → W → W) }) :
    ((nonemptyAssocSubsemigroupEquivClique hG W) : Set V) = (W.1 : Set V) := rfl

@[simp]
theorem nonemptyAssocSubsemigroupEquivClique_symm_apply {G : SimpleGraph V}
    (hG : G = travelGraph V) (s : { s : Set V // s.Nonempty ∧ G.IsClique s }) :
    (((nonemptyAssocSubsemigroupEquivClique hG).symm s : Subsemigroup V) : Set V) = s.1 := rfl

end SubgroupoidClique

end SimpleGraph

/-! ### 3. Set-Level Associative Subgroupoids and Complete Multipartite Transversals -/

/-- A subset `W : Set V` of a magma `(V, *)` is an **associative subgroupoid** if `W` is closed
under `*` and `*` is associative on `W`. -/
def IsAssocSubgroupoid {V : Type*} [Mul V] (W : Set V) : Prop :=
  (∀ ⦃x⦄, x ∈ W → ∀ ⦃y⦄, y ∈ W → x * y ∈ W) ∧
    (∀ ⦃x⦄, x ∈ W → ∀ ⦃y⦄, y ∈ W → ∀ ⦃z⦄, z ∈ W → (x * y) * z = x * (y * z))

/-- Definitional expansion of `IsAssocSubgroupoid`. -/
theorem isAssocSubgroupoid_def {V : Type*} [Mul V] (W : Set V) :
    IsAssocSubgroupoid W =
      ((∀ ⦃x⦄, x ∈ W → ∀ ⦃y⦄, y ∈ W → x * y ∈ W) ∧
        (∀ ⦃x⦄, x ∈ W → ∀ ⦃y⦄, y ∈ W → ∀ ⦃z⦄, z ∈ W → (x * y) * z = x * (y * z))) := rfl

@[simp, grind =]
theorem isAssocSubgroupoid_iff {V : Type*} [Mul V] {W : Set V} :
    IsAssocSubgroupoid W ↔
      (∀ ⦃x⦄, x ∈ W → ∀ ⦃y⦄, y ∈ W → x * y ∈ W) ∧
        (∀ ⦃x⦄, x ∈ W → ∀ ⦃y⦄, y ∈ W → ∀ ⦃z⦄, z ∈ W → (x * y) * z = x * (y * z)) := Iff.rfl

/-- In a travel groupoid `(V, *)`, a subset `W : Set V` is an associative subgroupoid if and only if
`W` is a clique in `SimpleGraph.travelGraph V`. -/
theorem isAssocSubgroupoid_iff_isClique {V : Type*} [Mul V] [IsTravelGroupoid V] {W : Set V} :
    IsAssocSubgroupoid W ↔ (SimpleGraph.travelGraph V).IsClique W := by
  refine ⟨fun ⟨hmul, hassoc⟩ ↦ ?_, fun hcl ↦ ?_⟩
  · let S : Subsemigroup V := ⟨W, fun hx hy ↦ hmul hx hy⟩
    have has : Std.Associative (· * · : S → S → S) :=
      ⟨fun a b c ↦ Subtype.ext (hassoc a.2 b.2 c.2)⟩
    exact (SimpleGraph.associative_subsemigroup_iff_isClique_travelGraph S).mp has
  · let S := (SimpleGraph.assocSubsemigroupEquivClique (G := SimpleGraph.travelGraph V) rfl).symm
      ⟨W, hcl⟩
    refine ⟨fun x hx y hy ↦ SimpleGraph.IsClique.mul_mem_of_travelGraph_eq rfl hcl hx hy,
      fun x hx y hy z hz ↦ ?_⟩
    exact congrArg Subtype.val (S.2.assoc ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩)

/-- Maximality of `W : Set V` among associative subgroupoids is equivalent to maximality of `W`
among cliques of `SimpleGraph.travelGraph V`. -/
theorem maximal_isAssocSubgroupoid_iff_maximal_isClique {V : Type*} [Mul V] [IsTravelGroupoid V]
    {W : Set V} :
    Maximal IsAssocSubgroupoid W ↔ Maximal (SimpleGraph.travelGraph V).IsClique W := by
  simp only [Maximal, isAssocSubgroupoid_iff_isClique]

/-- A `Subsemigroup` of a magma `(V, *)` is maximal among associative `Subsemigroup`s if and only
if its carrier set is maximal among subsets satisfying `IsAssocSubgroupoid`. -/
theorem Subsemigroup.maximal_associative_iff_maximal_isAssocSubgroupoid {V : Type*} [Mul V]
    (W : Subsemigroup V) :
    Maximal (fun S : Subsemigroup V ↦ Std.Associative (· * · : S → S → S)) W ↔
      Maximal IsAssocSubgroupoid (W : Set V) := by
  refine ⟨fun ⟨has, hmax⟩ ↦ ?_, fun ⟨⟨_, hassoc⟩, hmax⟩ ↦ ?_⟩
  · refine ⟨⟨fun _ hx _ hy ↦ W.mul_mem hx hy,
        fun x hx y hy z hz ↦ congrArg Subtype.val (has.assoc ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩)⟩,
      fun T ⟨hmulT, hassocT⟩ hWT ↦ ?_⟩
    let S : Subsemigroup V := ⟨T, fun hx hy ↦ hmulT hx hy⟩
    have hasS : Std.Associative (· * · : S → S → S) :=
      ⟨fun a b c ↦ Subtype.ext (hassocT a.2 b.2 c.2)⟩
    exact hmax hasS hWT
  · refine ⟨⟨fun a b c ↦ Subtype.ext (hassoc a.2 b.2 c.2)⟩, fun S hasS hWS ↦ ?_⟩
    exact hmax ⟨fun _ hx _ hy ↦ S.mul_mem hx hy,
      fun x hx y hy z hz ↦ congrArg Subtype.val (hasS.assoc ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩)⟩ hWS

/-- In a travel groupoid `(V, *)`, a `Subsemigroup` is maximal among associative `Subsemigroup`s if
and only if its carrier is a maximal clique of `SimpleGraph.travelGraph V`. -/
theorem Subsemigroup.maximal_associative_iff_maximal_isClique {V : Type*} [Mul V]
    [IsTravelGroupoid V] (W : Subsemigroup V) :
    Maximal (fun S : Subsemigroup V ↦ Std.Associative (· * · : S → S → S)) W ↔
      Maximal (SimpleGraph.travelGraph V).IsClique (W : Set V) :=
  (Subsemigroup.maximal_associative_iff_maximal_isAssocSubgroupoid W).trans
    maximal_isAssocSubgroupoid_iff_maximal_isClique

namespace SimpleGraph
namespace TravelGroupoidOn

/-- Bundled associative-subgroupoid predicate for a subset `W : Set V` under
`T : G.TravelGroupoidOn`. -/
def IsAssocSubgroupoid {V : Type*} {G : SimpleGraph V} (T : G.TravelGroupoidOn) (W : Set V) :
    Prop := @Papers.arxiv_2412_05510.IsAssocSubgroupoid V T.toMul W

section AssocSubgroupoidAPI
variable {V : Type*} {G : SimpleGraph V} (T : G.TravelGroupoidOn)

/-- Definitional expansion of `TravelGroupoidOn.IsAssocSubgroupoid`. -/
theorem isAssocSubgroupoid_def (W : Set V) :
    IsAssocSubgroupoid T W = @Papers.arxiv_2412_05510.IsAssocSubgroupoid V T.toMul W := rfl

@[simp, grind =]
theorem isAssocSubgroupoid_iff {W : Set V} :
    IsAssocSubgroupoid T W ↔
      (∀ ⦃x⦄, x ∈ W → ∀ ⦃y⦄, y ∈ W → T x y ∈ W) ∧
        (∀ ⦃x⦄, x ∈ W → ∀ ⦃y⦄, y ∈ W → ∀ ⦃z⦄, z ∈ W → T (T x y) z = T x (T y z)) := Iff.rfl

/-- Under `T : G.TravelGroupoidOn`, `W` is an associative subgroupoid if and only if `W` is a
clique of `G`. -/
theorem isAssocSubgroupoid_iff_isClique {W : Set V} :
    IsAssocSubgroupoid T W ↔ G.IsClique W := by
  rw [isAssocSubgroupoid_def,
    @Papers.arxiv_2412_05510.isAssocSubgroupoid_iff_isClique V T.toMul T.toMul_isTravelGroupoid,
    T.travelGraph_toMul]

end AssocSubgroupoidAPI
end TravelGroupoidOn

/-- Any travel groupoid `(Σ i, P i, *)` whose associated graph is `completeMultipartiteGraph P` on
finitely many nonempty parts `P : ι → Type*` has an associative `Subsemigroup` of cardinality
`Fintype.card ι`. -/
theorem exists_assoc_subsemigroup_card_of_travelGraph_eq_completeMultipartiteGraph
    {ι : Type*} [Fintype ι] {P : ι → Type*} (hP : ∀ i : ι, Nonempty (P i))
    [Mul (Σ i, P i)] [IsTravelGroupoid (Σ i, P i)]
    (hG : travelGraph (Σ i, P i) = completeMultipartiteGraph P) :
    ∃ W : Subsemigroup (Σ i, P i),
      Std.Associative (· * · : W → W → W) ∧ Nat.card W = Fintype.card ι := by
  let f : ∀ i : ι, P i := fun i ↦ (hP i).some
  have hinj : Function.Injective (fun i : ι ↦ (⟨i, f i⟩ : Σ j, P j)) :=
    fun _ _ h ↦ (Sigma.mk.inj_iff.mp h).1
  let s : Set (Σ i, P i) := Set.range (fun i : ι ↦ (⟨i, f i⟩ : Σ j, P j))
  have hs : (completeMultipartiteGraph P).IsClique s := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    exact fun hij ↦ hne (congrArg (fun k ↦ (⟨k, f k⟩ : Σ k, P k)) hij)
  let W := (assocSubsemigroupEquivClique hG.symm).symm ⟨s, hs⟩
  refine ⟨W.1, W.2, ?_⟩
  have e : ι ≃ W.1 := Equiv.ofInjective (fun i : ι ↦ (⟨i, f i⟩ : Σ j, P j)) hinj
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card]

/-- Any travel groupoid whose associated graph is `completeMultipartiteGraphFin n` with `l`
nonempty parts (`∀ i, 0 < n i`) has an associative `Subsemigroup` of cardinality `l`. -/
theorem exists_assoc_subsemigroup_card_of_travelGraph_eq_completeMultipartiteGraphFin
    {l : ℕ} {n : Fin l → ℕ} (hn : ∀ i : Fin l, 0 < n i)
    [Mul (Σ i, Fin (n i))] [IsTravelGroupoid (Σ i, Fin (n i))]
    (hG : travelGraph (Σ i, Fin (n i)) = completeMultipartiteGraphFin n) :
    ∃ W : Subsemigroup (Σ i, Fin (n i)),
      Std.Associative (· * · : W → W → W) ∧ Nat.card W = l := by
  have hP : ∀ i : Fin l, Nonempty (Fin (n i)) := fun i ↦ ⟨⟨0, hn i⟩⟩
  obtain ⟨W, has, hcard⟩ :=
    exists_assoc_subsemigroup_card_of_travelGraph_eq_completeMultipartiteGraph hP hG
  exact ⟨W, has, hcard.trans (Fintype.card_fin l)⟩

namespace TravelGroupoidOn

/-- Any bundled travel groupoid `T` on `completeMultipartiteGraph P` over finitely many nonempty
parts `P : ι → Type*` has an associative `Subsemigroup` of cardinality `Fintype.card ι`. -/
theorem exists_assoc_subsemigroup_card_completeMultipartiteGraph
    {ι : Type*} [Fintype ι] {P : ι → Type*} (hP : ∀ i : ι, Nonempty (P i))
    (T : (completeMultipartiteGraph P).TravelGroupoidOn) :
    ∃ W : @Subsemigroup (Σ i, P i) T.toMul,
      @Std.Associative W
        (@MulMemClass.mul (Σ i, P i) (@Subsemigroup (Σ i, P i) T.toMul) T.toMul _ _ W).mul ∧
      Nat.card W = Fintype.card ι :=
  @exists_assoc_subsemigroup_card_of_travelGraph_eq_completeMultipartiteGraph
    ι _ P hP T.toMul T.toMul_isTravelGroupoid T.travelGraph_toMul

/-- Any bundled travel groupoid `T` on `completeMultipartiteGraphFin n` with `l` nonempty parts
(`∀ i, 0 < n i`) has an associative `Subsemigroup` of cardinality `l`. -/
theorem exists_assoc_subsemigroup_card_completeMultipartiteGraphFin
    {l : ℕ} {n : Fin l → ℕ} (hn : ∀ i : Fin l, 0 < n i)
    (T : (completeMultipartiteGraphFin n).TravelGroupoidOn) :
    ∃ W : @Subsemigroup (Σ i : Fin l, Fin (n i)) T.toMul,
      @Std.Associative W
        (@MulMemClass.mul (Σ i : Fin l, Fin (n i))
          (@Subsemigroup (Σ i : Fin l, Fin (n i)) T.toMul) T.toMul _ _ W).mul ∧
      Nat.card W = l :=
  @exists_assoc_subsemigroup_card_of_travelGraph_eq_completeMultipartiteGraphFin
    l n hn T.toMul T.toMul_isTravelGroupoid T.travelGraph_toMul

/-- Explicit `Finset` form: any bundled travel groupoid `T` on `completeMultipartiteGraphFin n`
with `l` nonempty parts (`∀ i, 0 < n i`) admits a `Finset` `W` of cardinality `l` that forms an
associative subgroupoid under `T`. -/
theorem exists_finset_card_isAssocSubgroupoid_completeMultipartiteGraphFin
    {l : ℕ} {n : Fin l → ℕ} (hn : ∀ i : Fin l, 0 < n i)
    (T : (completeMultipartiteGraphFin n).TravelGroupoidOn) :
    ∃ W : Finset (Σ i : Fin l, Fin (n i)),
      W.card = l ∧ TravelGroupoidOn.IsAssocSubgroupoid T (W : Set (Σ i : Fin l, Fin (n i))) := by
  let emb : Fin l ↪ Σ i : Fin l, Fin (n i) :=
    ⟨fun i ↦ ⟨i, ⟨0, hn i⟩⟩, fun _ _ h ↦ (Sigma.mk.inj_iff.mp h).1⟩
  refine ⟨Finset.univ.map emb, by simp, ?_⟩
  rw [TravelGroupoidOn.isAssocSubgroupoid_iff_isClique T]
  rintro x hx y hy hne
  simp only [Finset.coe_map, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx hy
  rcases hx with ⟨i, rfl⟩; rcases hy with ⟨j, rfl⟩
  exact fun hij ↦ hne (congrArg emb hij)

end TravelGroupoidOn
end SimpleGraph

/-! ### 4. Maximal Associative Subgroupoid Exchange Characterization -/

namespace SimpleGraph

private lemma maximal_isClique_iff_forall_insert {V : Type*} {G : SimpleGraph V} {W : Set V} :
    Maximal G.IsClique W ↔ G.IsClique W ∧ ∀ x ∉ W, ∃ y ∈ W, ¬ G.Adj x y := by
  rw [Set.maximal_iff_forall_insert (fun _ _ ht hst ↦ ht.subset hst)]
  refine and_congr_right fun hW ↦ forall₂_congr fun x hx ↦ ?_
  rw [G.isClique_insert_of_notMem hx, and_iff_right hW]; push Not; rfl

private lemma exists_not_adj_of_maximal_isClique {V : Type*} {G : SimpleGraph V} {W : Set V}
    (hW : Maximal G.IsClique W) (x : V) : ∃ y ∈ W, ¬ G.Adj x y := by
  by_cases hx : x ∈ W
  · exact ⟨x, hx, G.loopless.irrefl x⟩
  · exact (maximal_isClique_iff_forall_insert.mp hW).2 x hx

private lemma eq_of_not_adj_of_isCompleteMultipartite {V : Type*} {G : SimpleGraph V}
    (hcm : G.IsCompleteMultipartite) {W : Set V} (hW : G.IsClique W) {x y₁ y₂ : V}
    (hy₁ : y₁ ∈ W) (hy₂ : y₂ ∈ W) (hn₁ : ¬ G.Adj x y₁) (hn₂ : ¬ G.Adj x y₂) : y₁ = y₂ := by
  by_contra hne
  exact hcm.trans y₁ x y₂ (fun h ↦ hn₁ h.symm) hn₂ (hW hy₁ hy₂ hne)

private lemma isCompleteMultipartite_imp_maximal_isClique_exchange {V : Type*} {G : SimpleGraph V}
    (hcm : G.IsCompleteMultipartite) :
    ∀ W : Set V, Maximal G.IsClique W →
      ∀ v ∈ Set.univ \ W, ∃ w ∈ W, Maximal G.IsClique ((W \ {w}) ∪ {v}) := by
  intro W hW v ⟨_, hv⟩
  obtain ⟨w, hwW, hnvw⟩ := exists_not_adj_of_maximal_isClique hW v
  refine ⟨w, hwW, maximal_isClique_iff_forall_insert.mpr ⟨?_, fun x _ ↦ ?_⟩⟩
  · have hv' : v ∉ W \ {w} := fun h ↦ hv h.1
    have heq : (W \ {w}) ∪ {v} = insert v (W \ {w}) := by aesop
    rw [heq, G.isClique_insert_of_notMem hv']
    refine ⟨hW.prop.subset Set.sdiff_subset, fun u ⟨huW, huw⟩ ↦ ?_⟩
    by_contra hnvu
    exact huw (eq_of_not_adj_of_isCompleteMultipartite hcm hW.prop huW hwW hnvu hnvw)
  · obtain ⟨y, hyW, hnxy⟩ := exists_not_adj_of_maximal_isClique hW x
    obtain rfl | hyw := eq_or_ne y w
    · exact ⟨v, Or.inr rfl, hcm.trans x y v hnxy (fun h ↦ hnvw h.symm)⟩
    · exact ⟨y, Or.inl ⟨hyW, hyw⟩, hnxy⟩

private lemma exists_maximal_isClique {V : Type*} [Nonempty V] (G : SimpleGraph V) :
    ∃ W : Set V, Maximal G.IsClique W := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨W, -, hW⟩ := zorn_subset_nonempty { s : Set V | G.IsClique s }
    (fun c hcs hc _ ↦ ⟨⋃₀ c, (G.isClique_sUnion hc.directedOn).mpr fun s hs ↦ hcs hs,
      fun _ ↦ Set.subset_sUnion_of_mem⟩) {v₀} (G.isClique_singleton v₀)
  exact ⟨W, hW⟩

private lemma eq_of_maximal_isClique_exchange {V : Type*} {G : SimpleGraph V} {W : Set V}
    (hW : Maximal G.IsClique W) {v w₁ w₂ : V} (hv : v ∉ W) (hw₁ : w₁ ∈ W)
    (h₁ : Maximal G.IsClique ((W \ {w₁}) ∪ {v}))
    (h₂ : Maximal G.IsClique ((W \ {w₂}) ∪ {v})) : w₁ = w₂ := by
  by_contra hne
  refine hv (hW.mem_of_prop_insert ((G.isClique_insert_of_notMem hv).mpr ⟨hW.prop, fun u huW ↦ ?_⟩))
  have hvu : v ≠ u := fun h ↦ hv (h ▸ huW)
  obtain rfl | huw₁ := eq_or_ne u w₁
  · exact h₂.prop (Or.inr rfl) (Or.inl ⟨hw₁, hne⟩) hvu
  · exact h₁.prop (Or.inr rfl) (Or.inl ⟨huW, huw₁⟩) hvu

private lemma maximal_isClique_exchange_imp_isCompleteMultipartite {V : Type*} [Nonempty V]
    {G : SimpleGraph V}
    (hexch : ∀ W : Set V, Maximal G.IsClique W →
      ∀ v ∈ Set.univ \ W, ∃ w ∈ W, Maximal G.IsClique ((W \ {w}) ∪ {v})) :
    G.IsCompleteMultipartite := by
  classical
  obtain ⟨W, hW⟩ := exists_maximal_isClique G
  let φ : V → V := fun x ↦
    if hx : x ∈ W then x else Classical.choose (hexch W hW x ⟨Set.mem_univ x, hx⟩)
  have hφ_mem : ∀ x : V, φ x ∈ W := fun x ↦ by
    by_cases hx : x ∈ W
    · simp [φ, hx]
    · simp only [φ, hx, ↓reduceDIte]
      exact (Classical.choose_spec (hexch W hW x ⟨Set.mem_univ x, hx⟩)).1
  have hφ_max : ∀ x : V, Maximal G.IsClique ((W \ {φ x}) ∪ {x}) := fun x ↦ by
    by_cases hx : x ∈ W
    · have hset : (W \ {x}) ∪ {x} = W := by aesop
      simpa [φ, hx, hset] using hW
    · simp only [φ, hx, ↓reduceDIte]
      exact (Classical.choose_spec (hexch W hW x ⟨Set.mem_univ x, hx⟩)).2
  have hφ_uniq : ∀ (x : V), ∀ w ∈ W, Maximal G.IsClique ((W \ {w}) ∪ {x}) → w = φ x := by
    intro x w hwW hmax
    by_cases hx : x ∈ W
    · simp only [φ, hx, ↓reduceDIte]; by_contra hne
      have hset : (W \ {w}) ∪ {x} = W \ {w} := by aesop
      exact (hset ▸ hmax).not_ssuperset hW.prop ⟨Set.sdiff_subset, fun hsub ↦ (hsub hwW).2 rfl⟩
    · exact eq_of_maximal_isClique_exchange hW hx hwW hmax (hφ_max x)
  have hnot_mem_diff : ∀ x : V, x ∉ W \ {φ x} := fun x hx ↦ hx.2 (by simp [φ, hx.1])
  have hadj_iff : ∀ x y : V, G.Adj x y ↔ φ x ≠ φ y := fun x y ↦ ⟨fun hadj heq ↦ by
      let w := φ x
      have hwy : φ y = w := heq.symm
      have hW₁ : Maximal G.IsClique ((W \ {w}) ∪ {x}) := hφ_max x
      have hW₂ : Maximal G.IsClique ((W \ {w}) ∪ {y}) := hwy ▸ hφ_max y
      have hy_not_diff : y ∉ W \ {w} := hwy ▸ hnot_mem_diff y
      have hy_not_W₁ : y ∉ (W \ {w}) ∪ {x} := fun h ↦
        h.elim hy_not_diff (fun hyx ↦ hadj.ne hyx.symm)
      refine hy_not_W₁ (hW₁.mem_of_prop_insert
        ((G.isClique_insert_of_notMem hy_not_W₁).mpr ⟨hW₁.prop, ?_⟩))
      rintro z (hz | rfl)
      · exact hW₂.prop (Or.inr rfl) (Or.inl hz) (fun hzy ↦ hy_not_diff (hzy ▸ hz))
      · exact hadj.symm, fun hne ↦ by
      have hxy : x ≠ y := fun h ↦ hne (congrArg φ h)
      let W₁ := (W \ {φ x}) ∪ {x}
      have hW₁ : Maximal G.IsClique W₁ := hφ_max x
      by_cases hyW₁ : y ∈ W₁
      · exact hW₁.prop (Or.inr rfl) hyW₁ hxy
      · obtain ⟨z, _, hW'⟩ := hexch W₁ hW₁ y ⟨Set.mem_univ y, hyW₁⟩
        have hzx : z ≠ x := by
          rintro rfl
          have hz_not : z ∉ W \ {φ z} := hnot_mem_diff z
          have hdiff : W₁ \ {z} = W \ {φ z} := Set.ext fun t ↦ by
            simp only [W₁, Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff]
            exact ⟨fun ⟨ht, htz⟩ ↦ ht.resolve_right htz,
              fun ht ↦ ⟨Or.inl ht, fun htz ↦ hz_not (htz ▸ ht)⟩⟩
          exact hne (hφ_uniq y (φ z) (hφ_mem z) (hdiff ▸ hW'))
        exact hW'.prop (Or.inl ⟨Or.inr rfl, hzx.symm⟩) (Or.inr rfl) hxy⟩
  refine ⟨fun u v w huv hvw huw ↦ ((hadj_iff u w).mp huw)
    ((not_ne_iff.mp (mt (hadj_iff u v).mpr huv)).trans
      (not_ne_iff.mp (mt (hadj_iff v w).mpr hvw)))⟩

/-- For any nonempty travel groupoid `(V, *)` (without finiteness assumptions), the associated
graph `SimpleGraph.travelGraph V` is complete multipartite if and only if every maximal associative
subgroupoid `W : Set V` satisfies the single-element exchange property for every
`v ∈ Set.univ \ W`. -/
theorem isCompleteMultipartite_travelGraph_iff_maximal_assoc_exchange
    {V : Type*} [Nonempty V] [Mul V] [IsTravelGroupoid V] :
    (travelGraph V).IsCompleteMultipartite ↔
      ∀ W : Set V, Maximal IsAssocSubgroupoid W →
        ∀ v ∈ (Set.univ \ W), ∃ w ∈ W, Maximal IsAssocSubgroupoid ((W \ {w}) ∪ {v}) := by
  simp_rw [maximal_isAssocSubgroupoid_iff_maximal_isClique]
  exact ⟨isCompleteMultipartite_imp_maximal_isClique_exchange,
    maximal_isClique_exchange_imp_isCompleteMultipartite⟩

namespace TravelGroupoidOn

/-- Bundled form of the maximal associative subgroupoid exchange characterization: for any
nonempty vertex type `V` and `T : G.TravelGroupoidOn`, `G` is complete multipartite if and only if
every `T`-maximal associative subgroupoid `W` admits single-vertex exchange for all
`v ∈ Set.univ \ W`. -/
theorem isCompleteMultipartite_iff_maximal_assoc_exchange
    {V : Type*} [Nonempty V] {G : SimpleGraph V} (T : G.TravelGroupoidOn) :
    G.IsCompleteMultipartite ↔
      ∀ W : Set V, Maximal (TravelGroupoidOn.IsAssocSubgroupoid T) W →
        ∀ v ∈ (Set.univ \ W), ∃ w ∈ W,
          Maximal (TravelGroupoidOn.IsAssocSubgroupoid T) ((W \ {w}) ∪ {v}) := by
  have h := @isCompleteMultipartite_travelGraph_iff_maximal_assoc_exchange
    V _ T.toMul T.toMul_isTravelGroupoid
  rwa [T.travelGraph_toMul] at h

end TravelGroupoidOn
end SimpleGraph

/-! ### 5. Condition `(tcb)` and Travel Groupoids on Complete Bipartite Graphs -/

/-- Condition `(tcb)` on a magma `(V, *)`: for all pairwise distinct `u, v, w : V` satisfying
`v * w = w`, exactly one (`Xor`) of `v * u = u` and `w * u = u` holds. -/
def IsTcb (V : Type*) [Mul V] : Prop :=
  ∀ ⦃u v w : V⦄, u ≠ v → u ≠ w → v ≠ w → v * w = w → Xor (v * u = u) (w * u = u)

/-- Definitional expansion of `IsTcb`. -/
theorem isTcb_def (V : Type*) [Mul V] :
    IsTcb V = (∀ ⦃u v w : V⦄, u ≠ v → u ≠ w → v ≠ w → v * w = w → Xor (v * u = u) (w * u = u)) :=
  rfl

@[simp, grind =]
theorem isTcb_iff (V : Type*) [Mul V] :
    IsTcb V ↔ ∀ ⦃u v w : V⦄, u ≠ v → u ≠ w → v ≠ w → v * w = w → Xor (v * u = u) (w * u = u) :=
  Iff.rfl

namespace SimpleGraph
namespace TravelGroupoidOn

/-- Bundled `(tcb)` predicate on `T : G.TravelGroupoidOn`. -/
def IsTcb {V : Type*} {G : SimpleGraph V} (T : G.TravelGroupoidOn) : Prop :=
  @Papers.arxiv_2412_05510.IsTcb V T.toMul

/-- Definitional expansion of `TravelGroupoidOn.IsTcb`. -/
theorem isTcb_def {V : Type*} {G : SimpleGraph V} (T : G.TravelGroupoidOn) :
    IsTcb T = @Papers.arxiv_2412_05510.IsTcb V T.toMul := rfl

@[simp, grind =]
theorem isTcb_iff {V : Type*} {G : SimpleGraph V} (T : G.TravelGroupoidOn) :
    IsTcb T ↔ ∀ ⦃u v w : V⦄, u ≠ v → u ≠ w → v ≠ w → T v w = w → Xor (T v u = u) (T w u = u) :=
  Iff.rfl

end TravelGroupoidOn

private lemma isCompleteBipartite_iff_cm_cf3_ne_bot {V : Type*} {G : SimpleGraph V} :
    G.IsCompleteBipartite ↔ G.IsCompleteMultipartite ∧ G.CliqueFree 3 ∧ G ≠ ⊥ := by
  refine ⟨fun hcb ↦ ⟨hcb.isCompleteMultipartite, hcb.cliqueFree_three, ?_⟩,
    fun ⟨hcm, hcf, hne⟩ ↦ ?_⟩
  · rcases (isCompleteBipartite_iff G).mp hcb with ⟨A, B, ⟨a, ha⟩, ⟨b, hb⟩, -, -, hadj⟩
    exact ne_bot_iff_exists_adj.mpr ⟨a, b, (hadj a b).mpr (Or.inl ⟨ha, hb⟩)⟩
  · classical
    obtain ⟨a, b, hab⟩ := ne_bot_iff_exists_adj.mp hne
    let A : Set V := { x : V | ¬ G.Adj x a }
    let B : Set V := { x : V | ¬ G.Adj x b }
    have hdisj : Disjoint A B := Set.disjoint_left.mpr fun x hxa hxb ↦
      hcm.trans a x b (fun hax ↦ hxa hax.symm) hxb hab
    have hunion : A ∪ B = Set.univ := Set.ext fun x ↦ by
      simp only [Set.mem_union, Set.mem_univ, iff_true]
      by_contra! hboth
      exact hcf {x, a, b} (is3Clique_triple_iff.mpr ⟨not_not.mp hboth.1, not_not.mp hboth.2, hab⟩)
    have hindA : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v := fun u hu v hv ↦
      hcm.trans u a v hu (fun hav ↦ hv hav.symm)
    have hindB : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v := fun u hu v hv ↦
      hcm.trans u b v hu (fun hbv ↦ hv hbv.symm)
    have hcross : ∀ u ∈ A, ∀ v ∈ B, G.Adj u v := fun u hu v hv ↦ by
      by_contra hnuv
      exact Set.disjoint_left.mp hdisj (hcm.trans v u a (fun hvu ↦ hnuv hvu.symm) hu) hv
    refine (isCompleteBipartite_iff G).mpr ⟨A, B, ⟨a, G.loopless.irrefl a⟩,
      ⟨b, G.loopless.irrefl b⟩, hdisj, hunion, fun u v ↦ ⟨fun huv ↦ ?_, ?_⟩⟩
    · rcases (hunion ▸ Set.mem_univ u : u ∈ A ∪ B) with huA | huB <;>
        rcases (hunion ▸ Set.mem_univ v : v ∈ A ∪ B) with hvA | hvB
      exacts [(hindA u huA v hvA huv).elim, Or.inl ⟨huA, hvB⟩, Or.inr ⟨huB, hvA⟩,
        (hindB u huB v hvB huv).elim]
    · rintro (⟨huA, hvB⟩ | ⟨huB, hvA⟩)
      exacts [hcross u huA v hvB, (hcross v hvA u huB).symm]

private lemma isCompleteMultipartite_and_cliqueFree_three_travelGraph_iff_isTcb
    {V : Type*} [Mul V] [IsTravelGroupoid V] :
    ((travelGraph V).IsCompleteMultipartite ∧ (travelGraph V).CliqueFree 3) ↔ IsTcb V := by
  classical
  refine ⟨fun ⟨hcm, hcf⟩ u v w huv huw hvw hvw_eq ↦ ?_, fun htcb ↦ ⟨?_, ?_⟩⟩
  · have hadj_vw : (travelGraph V).Adj v w := travelGraph_adj.mpr ⟨hvw, hvw_eq⟩
    have hvu_iff : v * u = u ↔ (travelGraph V).Adj v u :=
      (and_iff_right huv.symm).symm.trans travelGraph_adj.symm
    have hwu_iff : w * u = u ↔ (travelGraph V).Adj w u :=
      (and_iff_right huw.symm).symm.trans travelGraph_adj.symm
    rw [hvu_iff, hwu_iff, xor_iff_or_and_not_and]
    refine ⟨?_, fun ⟨hvu, hwu⟩ ↦
      hcf {v, w, u} (is3Clique_triple_iff.mpr ⟨hadj_vw, hvu, hwu⟩)⟩
    by_contra! hnot
    exact hcm.trans v u w hnot.1 (fun huw_adj ↦ hnot.2 huw_adj.symm) hadj_vw
  · refine ⟨fun x y z hnxy hnyz hadj_xz ↦ ?_⟩
    have hyx : y ≠ x := by rintro rfl; exact hnyz hadj_xz
    have hyz : y ≠ z := by rintro rfl; exact hnxy hadj_xz
    rcases htcb hyx hyz hadj_xz.ne (travelGraph_adj.mp hadj_xz).2 with ⟨hxy_eq, -⟩ | ⟨hzy_eq, -⟩
    · exact hnxy (travelGraph_adj.mpr ⟨hyx.symm, hxy_eq⟩)
    · exact hnyz (travelGraph_adj.mpr ⟨hyz.symm, hzy_eq⟩).symm
  · intro s hs
    obtain ⟨u, v, w, huv, huw, hvw, -⟩ := is3Clique_iff.mp hs
    rcases htcb huv.ne huw.ne hvw.ne (travelGraph_adj.mp hvw).2 with ⟨-, hnwu⟩ | ⟨-, hnvu⟩
    · exact hnwu (travelGraph_adj.mp huw.symm).2
    · exact hnvu (travelGraph_adj.mp huv.symm).2

/-- For a travel groupoid `(V, *)` on a nontrivial carrier (`|V| > 1`), the associated graph
`SimpleGraph.travelGraph V` is complete bipartite if and only if `(V, *)` satisfies `IsTcb V`. -/
theorem isCompleteBipartite_travelGraph_iff_isTcb
    {V : Type*} [Mul V] [IsTravelGroupoid V] [Nontrivial V] :
    (travelGraph V).IsCompleteBipartite ↔ IsTcb V := by
  rw [isCompleteBipartite_iff_cm_cf3_ne_bot, and_iff_left (travelGraph_ne_bot_of_nontrivial V),
    isCompleteMultipartite_and_cliqueFree_three_travelGraph_iff_isTcb]

namespace TravelGroupoidOn

/-- Bundled form: for a nontrivial vertex type `V` and `T : G.TravelGroupoidOn`, `G` is complete
bipartite if and only if `T.IsTcb` holds. -/
theorem isCompleteBipartite_iff_isTcb
    {V : Type*} [Nontrivial V] {G : SimpleGraph V} (T : G.TravelGroupoidOn) :
    G.IsCompleteBipartite ↔ TravelGroupoidOn.IsTcb T := by
  have h := @isCompleteBipartite_travelGraph_iff_isTcb V T.toMul T.toMul_isTravelGroupoid _
  rwa [T.travelGraph_toMul] at h

end TravelGroupoidOn
end SimpleGraph

/-- The singleton magma `Fin 1` is a travel groupoid. -/
instance instIsTravelGroupoidFin1 : IsTravelGroupoid (Fin 1) where
  mul_mul_self _ _ := Subsingleton.elim _ _
  eq_of_mul_mul_right _ := Subsingleton.elim _ _

/-- Condition `(tcb)` holds vacuously on `Fin 1`. -/
theorem isTcb_fin1 : IsTcb (Fin 1) := fun _ _ _ huv ↦ (huv (Subsingleton.elim _ _)).elim

namespace SimpleGraph

/-- The associated travel graph on `Fin 1` is not complete bipartite, since a complete bipartite
graph requires two disjoint nonempty vertex parts. -/
theorem not_isCompleteBipartite_travelGraph_fin1 :
    ¬ (travelGraph (Fin 1)).IsCompleteBipartite := fun hcb ↦ by
  rcases (isCompleteBipartite_iff (travelGraph (Fin 1))).mp hcb with
    ⟨A, B, ⟨a, ha⟩, ⟨b, hb⟩, hdisj, -, -⟩
  exact Set.disjoint_left.mp hdisj ha (Subsingleton.elim b a ▸ hb)

/-- Sharpness of `[Nontrivial V]` (`|V| > 1`) in
`SimpleGraph.isCompleteBipartite_travelGraph_iff_isTcb`: `Fin 1` is a travel groupoid satisfying
`IsTcb (Fin 1)` whose associated graph is not complete bipartite. -/
theorem exists_isTcb_and_not_isCompleteBipartite_fin1 :
    IsTravelGroupoid (Fin 1) ∧ IsTcb (Fin 1) ∧ ¬ (travelGraph (Fin 1)).IsCompleteBipartite :=
  ⟨inferInstance, isTcb_fin1, not_isCompleteBipartite_travelGraph_fin1⟩

end SimpleGraph

/-! ### 6. Left Units, Travel Groupoids on Star Graphs, and Concrete Separation Witnesses -/

/-- An element `e : V` of a magma `(V, *)` is a **left unit** if `e * v = v` for every `v : V`. -/
def IsLeftUnit {V : Type*} [Mul V] (e : V) : Prop := ∀ v : V, e * v = v

/-- Definitional expansion of `IsLeftUnit`. -/
theorem isLeftUnit_def {V : Type*} [Mul V] (e : V) : IsLeftUnit e = (∀ v : V, e * v = v) := rfl

@[simp, grind =]
theorem isLeftUnit_iff {V : Type*} [Mul V] {e : V} : IsLeftUnit e ↔ ∀ v : V, e * v = v := Iff.rfl

namespace SimpleGraph

/-- In a travel groupoid `(V, *)`, an element `e : V` is a left unit if and only if `e` is a
universal vertex of `SimpleGraph.travelGraph V` (adjacent to all `v ≠ e`). -/
theorem isLeftUnit_iff_isUniversal {V : Type*} [Mul V] [IsTravelGroupoid V] {e : V} :
    IsLeftUnit e ↔ (travelGraph V).IsUniversal e := by
  refine ⟨fun he w hne ↦ travelGraph_adj.mpr ⟨hne, he w⟩, fun hu v ↦ ?_⟩
  obtain rfl | hne := eq_or_ne e v
  · exact IsTravelGroupoid.mul_self e
  · exact (travelGraph_adj.mp (hu hne)).2

namespace TravelGroupoidOn

/-- Bundled left-unit predicate for `e : V` under `T : G.TravelGroupoidOn`. -/
def IsLeftUnit {V : Type*} {G : SimpleGraph V} (T : G.TravelGroupoidOn) (e : V) : Prop :=
  @Papers.arxiv_2412_05510.IsLeftUnit V T.toMul e

/-- Definitional expansion of `TravelGroupoidOn.IsLeftUnit`. -/
theorem isLeftUnit_def {V : Type*} {G : SimpleGraph V} (T : G.TravelGroupoidOn) (e : V) :
    IsLeftUnit T e = @Papers.arxiv_2412_05510.IsLeftUnit V T.toMul e := rfl

@[simp, grind =]
theorem isLeftUnit_iff {V : Type*} {G : SimpleGraph V} (T : G.TravelGroupoidOn) {e : V} :
    IsLeftUnit T e ↔ ∀ v : V, T e v = v := Iff.rfl

/-- Under `T : G.TravelGroupoidOn`, `e` is a left unit if and only if `e` is a universal vertex of
`G`. -/
theorem isLeftUnit_iff_isUniversal {V : Type*} {G : SimpleGraph V} (T : G.TravelGroupoidOn)
    {e : V} : IsLeftUnit T e ↔ G.IsUniversal e := by
  rw [isLeftUnit_def, @SimpleGraph.isLeftUnit_iff_isUniversal V T.toMul T.toMul_isTravelGroupoid,
    T.travelGraph_toMul]

end TravelGroupoidOn

private lemma isCompleteBipartite_starGraph_of_nontrivial {V : Type*} [Nontrivial V] (r : V) :
    (starGraph r).IsCompleteBipartite := by
  obtain ⟨u, hur⟩ := exists_ne r
  refine (isCompleteBipartite_iff (starGraph r)).mpr
    ⟨{r}, {r}ᶜ, ⟨r, rfl⟩, ⟨u, hur⟩, disjoint_compl_right,
      Set.union_compl_self {r}, fun x y ↦ ?_⟩
  rw [starGraph_adj]
  grind

/-- For a travel groupoid `(V, *)` on a nontrivial carrier (`|V| > 1`), the associated graph
`SimpleGraph.travelGraph V` is a star graph (`SimpleGraph.IsStar`) if and only if `(V, *)`
satisfies `IsTcb V` and possesses a left unit `e : V`. -/
theorem isStar_travelGraph_iff_isTcb_and_exists_isLeftUnit
    {V : Type*} [Mul V] [IsTravelGroupoid V] [Nontrivial V] :
    (travelGraph V).IsStar ↔ IsTcb V ∧ ∃ e : V, IsLeftUnit e := by
  rw [isStar_iff]
  refine ⟨fun ⟨r, hr⟩ ↦ ?_, fun ⟨htcb, e, he⟩ ↦ ?_⟩
  · have hcb : (travelGraph V).IsCompleteBipartite :=
      hr ▸ isCompleteBipartite_starGraph_of_nontrivial r
    have huniv : (travelGraph V).IsUniversal r := hr ▸ isUniversal_starGraph_self
    exact ⟨isCompleteBipartite_travelGraph_iff_isTcb.mp hcb,
      r, isLeftUnit_iff_isUniversal.mpr huniv⟩
  · have hcf : (travelGraph V).CliqueFree 3 :=
      (isCompleteBipartite_travelGraph_iff_isTcb.mpr htcb).cliqueFree_three
    have huniv : (travelGraph V).IsUniversal e := isLeftUnit_iff_isUniversal.mp he
    exact ⟨e, eq_starGraph_of_isUniversal_of_cliqueFree_three huniv hcf⟩

namespace TravelGroupoidOn

/-- Bundled form: for a nontrivial vertex type `V` and `T : G.TravelGroupoidOn`, `G` is a star
graph if and only if `T.IsTcb` holds and `T` admits a left unit. -/
theorem isStar_iff_isTcb_and_exists_isLeftUnit
    {V : Type*} [Nontrivial V] {G : SimpleGraph V} (T : G.TravelGroupoidOn) :
    G.IsStar ↔ TravelGroupoidOn.IsTcb T ∧ ∃ e : V, TravelGroupoidOn.IsLeftUnit T e := by
  have h := @isStar_travelGraph_iff_isTcb_and_exists_isLeftUnit V T.toMul T.toMul_isTravelGroupoid _
  rwa [T.travelGraph_toMul] at h

end TravelGroupoidOn

/-! ### 7. Concrete Non-Vacuity and Separation Witnesses -/

/-- Canonical travel groupoid on the 4-vertex star graph `starGraph (0 : Fin 4)` ($K_{1, 3}$):
distinct non-center leaves step first to the center `0`, while `0` steps directly to every
destination. -/
def starFourTravelGroupoid : (starGraph (0 : Fin 4)).TravelGroupoidOn where
  op u v := if u = v then u else if u = 0 then v else 0
  op_op_self := by decide
  eq_of_op_op_right {u v} := by revert u v; decide
  adj_iff {u v} := by revert u v; decide

@[simp]
theorem starFourTravelGroupoid_apply (u v : Fin 4) :
    starFourTravelGroupoid u v = if u = v then u else if u = 0 then v else 0 := rfl

/-- `starFourTravelGroupoid` on $K_{1, 3}$ satisfies condition `(tcb)`. -/
theorem isTcb_starFourTravelGroupoid : TravelGroupoidOn.IsTcb starFourTravelGroupoid :=
  (TravelGroupoidOn.isCompleteBipartite_iff_isTcb starFourTravelGroupoid).mp
    (isCompleteBipartite_starGraph_of_nontrivial (0 : Fin 4))

/-- In `starFourTravelGroupoid` on $K_{1, 3}$, `0` is the unique left unit. -/
theorem isLeftUnit_starFourTravelGroupoid_iff (e : Fin 4) :
    TravelGroupoidOn.IsLeftUnit starFourTravelGroupoid e ↔ e = 0 := by
  rw [TravelGroupoidOn.isLeftUnit_iff]; revert e; decide

/-- Concrete intended-domain witness on `Fin 4` ($K_{1, 3}$): `starFourTravelGroupoid` jointly
satisfies `[Nontrivial (Fin 4)]`, `IsTcb`, and `∃ e, IsLeftUnit e` on a star graph. -/
theorem exists_isTcb_and_isLeftUnit_starGraph_fin4 :
    ∃ T : (starGraph (0 : Fin 4)).TravelGroupoidOn,
      (starGraph (0 : Fin 4)).IsStar ∧
        TravelGroupoidOn.IsTcb T ∧ TravelGroupoidOn.IsLeftUnit T 0 :=
  ⟨starFourTravelGroupoid, isStar_starGraph 0, isTcb_starFourTravelGroupoid,
    (isLeftUnit_starFourTravelGroupoid_iff 0).mpr rfl⟩

/-- Canonical travel groupoid on `completeBipartiteGraph (Fin 2) (Fin 2)` ($K_{2, 2}$): opposite
parts step directly to the destination, while distinct vertices in the same part step to index `0`
of the opposite part. -/
def k22TravelGroupoid : (completeBipartiteGraph (Fin 2) (Fin 2)).TravelGroupoidOn where
  op u v :=
    match u, v with
    | .inl i, .inl j => if i = j then .inl i else .inr 0
    | .inl _, .inr j => .inr j
    | .inr _, .inl j => .inl j
    | .inr i, .inr j => if i = j then .inr i else .inl 0
  op_op_self := by decide
  eq_of_op_op_right {u v} := by revert u v; decide
  adj_iff {u v} hne := by
    rcases u with i | i <;> rcases v with j | j
    · simp [show i ≠ j from fun h ↦ hne (congrArg Sum.inl h)]
    · simp
    · simp
    · simp [show i ≠ j from fun h ↦ hne (congrArg Sum.inr h)]

@[simp]
theorem k22TravelGroupoid_apply (u v : Fin 2 ⊕ Fin 2) :
    k22TravelGroupoid u v =
      match u, v with
      | .inl i, .inl j => if i = j then .inl i else .inr 0
      | .inl _, .inr j => .inr j
      | .inr _, .inl j => .inl j
      | .inr i, .inr j => if i = j then .inr i else .inl 0 := rfl

/-- `k22TravelGroupoid` on $K_{2, 2}$ satisfies condition `(tcb)`. -/
theorem isTcb_k22TravelGroupoid : TravelGroupoidOn.IsTcb k22TravelGroupoid :=
  (TravelGroupoidOn.isCompleteBipartite_iff_isTcb k22TravelGroupoid).mp
    isCompleteBipartite_completeBipartiteGraph

/-- `k22TravelGroupoid` on $K_{2, 2}$ has no left unit, since neither side is a singleton. -/
theorem not_isLeftUnit_k22TravelGroupoid (e : Fin 2 ⊕ Fin 2) :
    ¬ TravelGroupoidOn.IsLeftUnit k22TravelGroupoid e := by
  rw [TravelGroupoidOn.isLeftUnit_iff]; revert e; decide

/-- `completeBipartiteGraph (Fin 2) (Fin 2)` ($K_{2, 2}$) is complete bipartite but not a star
graph, confirming that `∃ e, IsLeftUnit e` cannot be omitted in the star characterization. -/
theorem not_isStar_completeBipartiteGraph_fin2 :
    ¬ (completeBipartiteGraph (Fin 2) (Fin 2)).IsStar := by
  rw [TravelGroupoidOn.isStar_iff_isTcb_and_exists_isLeftUnit k22TravelGroupoid]
  exact fun ⟨_, e, he⟩ ↦ not_isLeftUnit_k22TravelGroupoid e he

/-- Concrete separation witness on $K_{2, 2}$: `k22TravelGroupoid` satisfies `IsTcb` on a complete
bipartite graph while admitting no left unit and having a non-star underlying graph. -/
theorem exists_isTcb_and_not_exists_isLeftUnit_k22 :
    ∃ T : (completeBipartiteGraph (Fin 2) (Fin 2)).TravelGroupoidOn,
      TravelGroupoidOn.IsTcb T ∧ (¬ ∃ e, TravelGroupoidOn.IsLeftUnit T e) ∧
        ¬ (completeBipartiteGraph (Fin 2) (Fin 2)).IsStar :=
  ⟨k22TravelGroupoid, isTcb_k22TravelGroupoid,
    fun ⟨e, he⟩ ↦ not_isLeftUnit_k22TravelGroupoid e he,
    not_isStar_completeBipartiteGraph_fin2⟩

/-- Every vertex is a left unit in the right-zero travel groupoid `TravelGroupoidOn.top V` on
`⊤`. -/
theorem TravelGroupoidOn.isLeftUnit_top {V : Type*} (e : V) :
    TravelGroupoidOn.IsLeftUnit (TravelGroupoidOn.top V) e := fun _ ↦ rfl

/-- The right-zero travel groupoid on `⊤ : SimpleGraph (Fin 3)` ($K_3$) fails `(tcb)` despite
every vertex being a left unit, confirming that `IsTcb` cannot be omitted in the star
characterization. -/
theorem not_isTcb_top_fin3 : ¬ TravelGroupoidOn.IsTcb (TravelGroupoidOn.top (Fin 3)) := by
  intro htcb
  have hxor := htcb (u := 0) (v := 1) (w := 2) (by decide) (by decide) (by decide) rfl
  simp [Xor] at hxor

/-- `⊤ : SimpleGraph (Fin 3)` ($K_3$) is not a star graph. -/
theorem not_isStar_top_fin3 : ¬ (⊤ : SimpleGraph (Fin 3)).IsStar := by
  rw [TravelGroupoidOn.isStar_iff_isTcb_and_exists_isLeftUnit (TravelGroupoidOn.top (Fin 3))]
  exact fun ⟨htcb, _⟩ ↦ not_isTcb_top_fin3 htcb

end SimpleGraph

end Papers.arxiv_2412_05510
