module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serhii Bardyla, Branislav Novotný, Jaroslav
   Šupina, "Local and global properties of spaces of minimal usco maps", arXiv:2408.07409v1,
   https://arxiv.org/abs/2408.07409, DOI: https://doi.org/10.1016/j.jmaa.2025.129472. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Semicontinuity.Defs
public import Mathlib.Topology.Separation.Hausdorff

import Mathlib.Order.Zorn
import Mathlib.Topology.Semicontinuity.Hemicontinuity

/-!
# USCO and Minimal USCO Multifunctions

This module develops the general-topological theory of upper semicontinuous compact-valued (USCO)
and minimal USCO multifunctions `F : X → Set Y`, together with graph closures in `X × Y`, closedness
of USCO graphs into Hausdorff codomains, Kuratowski--Zorn existence of minimal USCO submaps, and
Christensen's open-set minimality criterion.

## Main declarations

- `Papers.arxiv_2408_07409.multifunGraph`, `Papers.arxiv_2408_07409.graphClosure`,
  `Papers.arxiv_2408_07409.partialGraph`, `Papers.arxiv_2408_07409.graphClosureOn`: graphs and
  ambient graph closures in `X × Y` for multifunctions `F : X → Set Y` and partially defined
  functions `f : A → Y`.
- `Papers.arxiv_2408_07409.upperHemicontinuous_iff_exists_isOpen`: open-neighborhood
  characterization of `UpperHemicontinuous`.
- `Papers.arxiv_2408_07409.IsUsco`,
  `Papers.arxiv_2408_07409.IsUsco.isClosed_multifunGraph`,
  `Papers.arxiv_2408_07409.IsUsco.of_le_of_isClosed_multifunGraph`,
  `Papers.arxiv_2408_07409.IsUsco.isCompact_biUnion`: USCO multifunctions, closedness of their
  graphs into Hausdorff codomains, closed-graph submap inheritance, and compact-set preservation.
- `Papers.arxiv_2408_07409.IsMinimalUsco`,
  `Papers.arxiv_2408_07409.IsUsco.exists_minimalUsco_le`,
  `Papers.arxiv_2408_07409.isMinimalUsco_iff_forall_isOpen`,
  `Papers.arxiv_2408_07409.IsMinimalUsco.exists_isOpen_subset_of_inter_nonempty`: minimal USCO
  multifunctions, Kuratowski--Zorn existence under `[T2Space Y]`, and Christensen's open-set
  minimality criterion.

## Source correspondence

- `main.tex` (`arXiv:2408.07409v1`), Section 2:
  - Lines 114--118 (graphs and graph closures): `multifunGraph`, `graphClosure`, `partialGraph`,
    `graphClosureOn`.
  - Lines 122--128 (upper semicontinuous, USCO, and minimal USCO maps, Kuratowski--Zorn existence):
    `upperHemicontinuous_iff_exists_isOpen`, `IsUsco`, `IsMinimalUsco`,
    `IsUsco.exists_minimalUsco_le`, `isMinimalUsco_iff_forall_isOpen`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_07409

open Set Filter Topology

/-! ### Multifunctions, graphs, and graph closures -/

section Graphs

variable {X Y : Type*}

/-- The graph `{(x, y) ∈ X × Y | y ∈ F x}` of a set-valued map `F : X → Set Y`. -/
def multifunGraph (F : X → Set Y) : Set (X × Y) :=
  {p : X × Y | p.2 ∈ F p.1}

/-- Definitional unfolding of `multifunGraph`. -/
theorem multifunGraph_def (F : X → Set Y) :
    multifunGraph F = {p : X × Y | p.2 ∈ F p.1} := by
  rfl

@[simp, grind =]
theorem mem_multifunGraph {F : X → Set Y} {p : X × Y} :
    p ∈ multifunGraph F ↔ p.2 ∈ F p.1 := by
  rfl

/-- Pointwise inclusion of multifunctions corresponds to inclusion of their graphs. -/
theorem multifunGraph_mono {F G : X → Set Y} (h : ∀ x, F x ⊆ G x) :
    multifunGraph F ⊆ multifunGraph G := fun p hp ↦ by
  rw [mem_multifunGraph] at hp ⊢
  exact h p.1 hp

/-- The graph `{(x, y) ∈ X × Y | ∃ hx : x ∈ A, f ⟨x, hx⟩ = y}` of a partially defined function
`f : A → Y` inside the ambient product `X × Y`. -/
def partialGraph (A : Set X) (f : A → Y) : Set (X × Y) :=
  {p : X × Y | ∃ hx : p.1 ∈ A, f ⟨p.1, hx⟩ = p.2}

/-- Definitional unfolding of `partialGraph`. -/
theorem partialGraph_def (A : Set X) (f : A → Y) :
    partialGraph A f = {p : X × Y | ∃ hx : p.1 ∈ A, f ⟨p.1, hx⟩ = p.2} := by
  rfl

@[simp, grind =]
theorem mem_partialGraph {A : Set X} {f : A → Y} {p : X × Y} :
    p ∈ partialGraph A f ↔ ∃ hx : p.1 ∈ A, f ⟨p.1, hx⟩ = p.2 := by
  rfl

variable [TopologicalSpace X] [TopologicalSpace Y]

/-- The multifunction assigning to each `x : X` the vertical slice
`{y : Y | (x, y) ∈ closure (multifunGraph F)}` of the closure of the graph of `F` in `X × Y`. -/
def graphClosure (F : X → Set Y) : X → Set Y :=
  fun x ↦ {y : Y | (x, y) ∈ closure (multifunGraph F)}

/-- Definitional unfolding of `graphClosure`. -/
theorem graphClosure_def (F : X → Set Y) :
    graphClosure F = fun x ↦ {y : Y | (x, y) ∈ closure (multifunGraph F)} := by
  rfl

@[simp, grind =]
theorem mem_graphClosure {F : X → Set Y} {x : X} {y : Y} :
    y ∈ graphClosure F x ↔ (x, y) ∈ closure (multifunGraph F) := by
  rfl

@[simp]
theorem multifunGraph_graphClosure (F : X → Set Y) :
    multifunGraph (graphClosure F) = closure (multifunGraph F) := by
  rfl

/-- Every multifunction is pointwise contained in its graph closure. -/
theorem subset_graphClosure (F : X → Set Y) (x : X) :
    F x ⊆ graphClosure F x := fun y hy ↦ by
  rw [mem_graphClosure]
  exact subset_closure hy

/-- The multifunction assigning to each `x : X` the vertical slice
`{y : Y | (x, y) ∈ closure (partialGraph A f)}` of the closure in `X × Y` of the graph of a
partially defined function `f : A → Y`. -/
def graphClosureOn (A : Set X) (f : A → Y) : X → Set Y :=
  fun x ↦ {y : Y | (x, y) ∈ closure (partialGraph A f)}

/-- Definitional unfolding of `graphClosureOn`. -/
theorem graphClosureOn_def (A : Set X) (f : A → Y) :
    graphClosureOn A f = fun x ↦ {y : Y | (x, y) ∈ closure (partialGraph A f)} := by
  rfl

@[simp, grind =]
theorem mem_graphClosureOn {A : Set X} {f : A → Y} {x : X} {y : Y} :
    y ∈ graphClosureOn A f x ↔ (x, y) ∈ closure (partialGraph A f) := by
  rfl

@[simp]
theorem multifunGraph_graphClosureOn (A : Set X) (f : A → Y) :
    multifunGraph (graphClosureOn A f) = closure (partialGraph A f) := by
  rfl

/-- The graph of `graphClosureOn A f` is closed in `X × Y`. -/
theorem isClosed_multifunGraph_graphClosureOn (A : Set X) (f : A → Y) :
    IsClosed (multifunGraph (graphClosureOn A f)) := by
  rw [multifunGraph_graphClosureOn]
  exact isClosed_closure

/-- Every vertical fiber `graphClosureOn A f x` is closed in `Y`. -/
theorem isClosed_graphClosureOn (A : Set X) (f : A → Y) (x : X) :
    IsClosed (graphClosureOn A f x) := by
  rw [graphClosureOn_def]
  exact isClosed_closure.preimage (.prodMk_right x)

/-- At every point `x : A` of the domain of `f`, the value `f x` belongs to
`graphClosureOn A f x`. -/
theorem apply_mem_graphClosureOn {A : Set X} (f : A → Y) (x : A) :
    f x ∈ graphClosureOn A f x.1 := by
  rw [mem_graphClosureOn]
  exact subset_closure ⟨x.2, rfl⟩

end Graphs

/-! ### Upper semicontinuous, USCO, and minimal USCO multifunctions -/

section Usco

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A multifunction `F : X → Set Y` is upper hemicontinuous if and only if for every `x : X` and
every open set `V` containing `F x`, there exists an open neighborhood `U` of `x` whose image
`⋃ x' ∈ U, F x'` is contained in `V`. -/
theorem upperHemicontinuous_iff_exists_isOpen {F : X → Set Y} :
    UpperHemicontinuous F ↔
      ∀ x : X, ∀ V : Set Y, IsOpen V → F x ⊆ V →
        ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ (⋃ x' ∈ U, F x') ⊆ V := by
  simp only [upperHemicontinuous_iff_forall_isOpen, eventually_nhds_iff, iUnion₂_subset_iff]
  exact forall₄_congr fun _ _ _ _ ↦ exists_congr fun _ ↦
    ⟨fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₂, h₃, h₁⟩, fun ⟨h₂, h₃, h₁⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

/-- A multifunction `F : X → Set Y` is USCO if it is upper hemicontinuous and `F x` is nonempty and
compact for every `x : X`. -/
def IsUsco (F : X → Set Y) : Prop :=
  UpperHemicontinuous F ∧ ∀ x : X, (F x).Nonempty ∧ IsCompact (F x)

/-- Definitional unfolding of `IsUsco`. -/
theorem isUsco_def (F : X → Set Y) :
    IsUsco F = (UpperHemicontinuous F ∧ ∀ x : X, (F x).Nonempty ∧ IsCompact (F x)) := by
  rfl

@[simp, grind =]
theorem isUsco_iff {F : X → Set Y} :
    IsUsco F ↔ UpperHemicontinuous F ∧ ∀ x : X, (F x).Nonempty ∧ IsCompact (F x) := by
  rfl

/-- An USCO multifunction is upper hemicontinuous. -/
theorem IsUsco.upperHemicontinuous {F : X → Set Y} (hF : IsUsco F) :
    UpperHemicontinuous F :=
  (isUsco_iff.mp hF).1

/-- Every value `F x` of an USCO multifunction is nonempty. -/
theorem IsUsco.nonempty {F : X → Set Y} (hF : IsUsco F) (x : X) :
    (F x).Nonempty :=
  ((isUsco_iff.mp hF).2 x).1

/-- Every value `F x` of an USCO multifunction is compact. -/
theorem IsUsco.isCompact {F : X → Set Y} (hF : IsUsco F) (x : X) :
    IsCompact (F x) :=
  ((isUsco_iff.mp hF).2 x).2

/-- Any nonempty-valued multifunction `G` pointwise contained in an USCO multifunction `F` and
having a closed graph in `X × Y` is itself USCO. -/
theorem IsUsco.of_le_of_isClosed_multifunGraph {F G : X → Set Y}
    (hF : IsUsco F) (hle : ∀ x, G x ⊆ F x) (hne : ∀ x, (G x).Nonempty)
    (hclosed : IsClosed (multifunGraph G)) :
    IsUsco G := by
  refine isUsco_iff.mpr ⟨upperHemicontinuous_iff_exists_isOpen.mpr fun x V hV hGV ↦ ?_,
    fun x ↦ ⟨hne x, ?_⟩⟩
  · have htube : ({x} : Set X) ×ˢ (F x \ V) ⊆ (multifunGraph G)ᶜ := by
      rintro ⟨x', y⟩ ⟨rfl : x' = x, -, hyV⟩ hyG
      exact hyV (hGV hyG)
    obtain ⟨U₁, W, hU₁, hW, hxU₁, hFW, hdisj⟩ :=
      generalized_tube_lemma isCompact_singleton ((hF.isCompact x).diff hV)
        hclosed.isOpen_compl htube
    have hFV : F x ⊆ V ∪ W := fun y hyF ↦
      by_cases Or.inl fun hyV ↦ Or.inr (hFW ⟨hyF, hyV⟩)
    obtain ⟨U₀, hU₀, hxU₀, hFU₀⟩ :=
      upperHemicontinuous_iff_exists_isOpen.mp hF.upperHemicontinuous x (V ∪ W) (hV.union hW) hFV
    refine ⟨U₀ ∩ U₁, hU₀.inter hU₁, ⟨hxU₀, singleton_subset_iff.mp hxU₁⟩, ?_⟩
    rw [iUnion₂_subset_iff]
    rintro x' ⟨hx'₀, hx'₁⟩ y hyG
    have hyVW : y ∈ V ∪ W := iUnion₂_subset_iff.mp hFU₀ x' hx'₀ (hle x' hyG)
    exact hyVW.resolve_right fun hyW ↦ hdisj ⟨hx'₁, hyW⟩ (show (x', y) ∈ multifunGraph G from hyG)
  · exact (hF.isCompact x).of_isClosed_subset (hclosed.preimage (.prodMk_right x)) (hle x)

/-- An USCO multifunction maps every compact subset `K ⊆ X` to a compact image `⋃ x ∈ K, F x`. -/
theorem IsUsco.isCompact_biUnion {F : X → Set Y} (hF : IsUsco F) {K : Set X} (hK : IsCompact K) :
    IsCompact (⋃ x ∈ K, F x) := by
  rw [isCompact_iff_finite_subcover]
  intro ι U hUo hcov
  classical
  let V : Finset ι → Set X := fun s ↦ F ⁻¹' Iic (⋃ i ∈ s, U i)
  have hVo : ∀ s, IsOpen (V s) := fun s ↦
    upperHemicontinuous_iff_isOpen_preimage_Iic.mp hF.upperHemicontinuous _
      (isOpen_biUnion fun i _ ↦ hUo i)
  have hKV : K ⊆ ⋃ s : Finset ι, V s := by
    intro x hxK
    have hFx : F x ⊆ ⋃ i, U i :=
      (subset_biUnion_of_mem (u := F) hxK).trans hcov
    obtain ⟨s, hs⟩ := (hF.isCompact x).elim_finite_subcover U hUo hFx
    exact mem_iUnion.mpr ⟨s, hs⟩
  have hdir : Directed (· ⊆ ·) V := fun s₁ s₂ ↦
    ⟨s₁ ∪ s₂,
      fun x hx ↦ hx.trans (biUnion_subset_biUnion_left Finset.subset_union_left),
      fun x hx ↦ hx.trans (biUnion_subset_biUnion_left Finset.subset_union_right)⟩
  obtain ⟨s, hs⟩ := hK.elim_directed_cover V hVo hKV hdir
  exact ⟨s, iUnion₂_subset fun x hxK ↦ hs hxK⟩

/-- A multifunction `F : X → Set Y` is minimal USCO if it is minimal with respect to pointwise
inclusion among all USCO multifunctions from `X` to `Y`. -/
def IsMinimalUsco (F : X → Set Y) : Prop :=
  Minimal IsUsco F

/-- Definitional unfolding of `IsMinimalUsco`. -/
theorem isMinimalUsco_def (F : X → Set Y) :
    IsMinimalUsco F = Minimal IsUsco F := by
  rfl

/-- Logical unfolding equivalence for `IsMinimalUsco`. -/
theorem isMinimalUsco_iff {F : X → Set Y} :
    IsMinimalUsco F ↔ IsUsco F ∧ ∀ ⦃G : X → Set Y⦄, IsUsco G → (∀ x, G x ⊆ F x) → G = F := by
  rw [isMinimalUsco_def, minimal_iff]
  exact and_congr_right' <| forall₂_congr fun G _ ↦
    ⟨fun h hle ↦ (h hle).symm, fun h hle ↦ (h hle).symm⟩

/-- Every minimal USCO multifunction is USCO. -/
theorem IsMinimalUsco.isUsco {F : X → Set Y} (hF : IsMinimalUsco F) :
    IsUsco F :=
  (isMinimalUsco_iff.mp hF).1

/-- Any USCO multifunction pointwise contained in a minimal USCO multifunction equals it. -/
theorem IsMinimalUsco.eq_of_le {F G : X → Set Y} (hF : IsMinimalUsco F)
    (hG : IsUsco G) (hle : ∀ x, G x ⊆ F x) :
    G = F :=
  (isMinimalUsco_iff.mp hF).2 hG hle

end Usco

section UscoT2

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]

/-- Every USCO multifunction into a Hausdorff space has a closed graph in `X × Y`. -/
theorem IsUsco.isClosed_multifunGraph {F : X → Set Y} (hF : IsUsco F) :
    IsClosed (multifunGraph F) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  rintro ⟨x, y⟩ hyF
  obtain ⟨V₁, V₂, hV₁, hV₂, hFV₁, hyV₂, hdisj⟩ :=
    SeparatedNhds.of_isCompact_isCompact (hF.isCompact x) isCompact_singleton
      (disjoint_singleton_right.mpr hyF)
  obtain ⟨U, hU, hxU, hFU⟩ :=
    upperHemicontinuous_iff_exists_isOpen.mp hF.upperHemicontinuous x V₁ hV₁ hFV₁
  refine ⟨U ×ˢ V₂, ?_, hU.prod hV₂, hxU, singleton_subset_iff.mp hyV₂⟩
  rintro ⟨x', y'⟩ ⟨hx'U, hy'V₂⟩ hy'F
  exact disjoint_left.mp hdisj (iUnion₂_subset_iff.mp hFU x' hx'U hy'F) hy'V₂

/-- The graph closure of an USCO multifunction into a Hausdorff space equals itself. -/
theorem IsUsco.graphClosure_eq {F : X → Set Y} (hF : IsUsco F) :
    graphClosure F = F := by
  ext x y
  simp [hF.isClosed_multifunGraph.closure_eq]

/-- Every USCO multifunction into a Hausdorff space contains a minimal USCO multifunction. -/
theorem IsUsco.exists_minimalUsco_le {F : X → Set Y} (hF : IsUsco F) :
    ∃ G : X → Set Y, IsMinimalUsco G ∧ ∀ x, G x ⊆ F x := by
  have hzorn := zorn_ge_nonempty₀ {G : X → Set Y | IsUsco G} ?_ F hF
  · obtain ⟨G, hGF, hGmin⟩ := hzorn
    exact ⟨G, hGmin, hGF⟩
  · intro c hc hchain G₀ hG₀
    let L : X → Set Y := fun x ↦ ⋂ H : c, H.1 x
    have hne_c : Nonempty c := ⟨⟨G₀, hG₀⟩⟩
    have hL_closed : IsClosed (multifunGraph L) := by
      have hgraph : multifunGraph L = ⋂ H : c, multifunGraph H.1 := by
        ext p
        simp [L]
      rw [hgraph]
      exact isClosed_iInter fun H ↦ (hc H.2).isClosed_multifunGraph
    have hL_ne : ∀ x, (L x).Nonempty := fun x ↦ by
      refine @IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
        Y _ c hne_c (fun H ↦ H.1 x) ?_ (fun H ↦ (hc H.2).nonempty x)
        (fun H ↦ (hc H.2).isCompact x) (fun H ↦ ((hc H.2).isCompact x).isClosed)
      intro H₁ H₂
      rcases hchain.total H₁.2 H₂.2 with hle | hle
      · exact ⟨H₂, fun y hy ↦ hle x hy, Subset.rfl⟩
      · exact ⟨H₁, Subset.rfl, fun y hy ↦ hle x hy⟩
    have hL_usco : IsUsco L :=
      (hc hG₀).of_le_of_isClosed_multifunGraph
        (fun x ↦ iInter_subset (fun H : c ↦ H.1 x) ⟨G₀, hG₀⟩) hL_ne hL_closed
    exact ⟨L, hL_usco, fun H hH x ↦ iInter_subset (fun K : c ↦ K.1 x) ⟨H, hH⟩⟩

/-- Christensen's minimality criterion: an USCO multifunction `F : X → Set Y` into a Hausdorff
space is minimal USCO if and only if for every open `U ⊆ X` and open `W ⊆ Y` such that `F x` meets
`W` at some `x ∈ U`, there exists `x' ∈ U` with `F x' ⊆ W`. -/
theorem isMinimalUsco_iff_forall_isOpen {F : X → Set Y} :
    IsMinimalUsco F ↔
      IsUsco F ∧ ∀ (U : Set X) (W : Set Y), IsOpen U → IsOpen W →
        (∃ x ∈ U, (F x ∩ W).Nonempty) → ∃ x' ∈ U, F x' ⊆ W := by
  constructor
  · intro hF
    refine ⟨hF.isUsco, fun U W hU hW ⟨x₀, hx₀U, y₀, hy₀F, hy₀W⟩ ↦ ?_⟩
    by_contra! hnot
    let G : X → Set Y := fun x ↦ {y ∈ F x | x ∈ U → y ∉ W}
    have hG_closed : IsClosed (multifunGraph G) := by
      have hgraph : multifunGraph G = multifunGraph F \ (U ×ˢ W) := by
        ext ⟨x, y⟩
        simp only [G, mem_multifunGraph, mem_ofPred_eq, Set.mem_sdiff, mem_prod, not_and]
      rw [hgraph]
      exact hF.isUsco.isClosed_multifunGraph.sdiff (hU.prod hW)
    have hG_ne : ∀ x, (G x).Nonempty := fun x ↦ by
      by_cases hxU : x ∈ U
      · obtain ⟨y, hyF, hyW⟩ := not_subset.mp (hnot x hxU)
        exact ⟨y, hyF, fun _ ↦ hyW⟩
      · obtain ⟨y, hyF⟩ := hF.isUsco.nonempty x
        exact ⟨y, hyF, fun h ↦ (hxU h).elim⟩
    have hG_usco : IsUsco G :=
      hF.isUsco.of_le_of_isClosed_multifunGraph (fun _ _ hy ↦ hy.1) hG_ne hG_closed
    have hGF : G = F := hF.eq_of_le hG_usco (fun _ _ hy ↦ hy.1)
    have hy₀G : y₀ ∈ G x₀ := hGF.symm ▸ hy₀F
    exact hy₀G.2 hx₀U hy₀W
  · rintro ⟨hF, hcrit⟩
    rw [isMinimalUsco_iff]
    refine ⟨hF, fun G hG hle ↦ ?_⟩
    ext x₀ y₀
    refine ⟨fun hy₀ ↦ hle x₀ hy₀, fun hy₀F ↦ ?_⟩
    by_contra hy₀G
    obtain ⟨V, W, hV, hW, hGV, hy₀W, hdisj⟩ :=
      SeparatedNhds.of_isCompact_isCompact (hG.isCompact x₀) isCompact_singleton
        (disjoint_singleton_right.mpr hy₀G)
    obtain ⟨U, hU, hx₀U, hGU⟩ :=
      upperHemicontinuous_iff_exists_isOpen.mp hG.upperHemicontinuous x₀ V hV hGV
    obtain ⟨x', hx'U, hFx'W⟩ :=
      hcrit U W hU hW ⟨x₀, hx₀U, y₀, hy₀F, singleton_subset_iff.mp hy₀W⟩
    obtain ⟨z, hzG⟩ := hG.nonempty x'
    exact disjoint_left.mp hdisj
      (iUnion₂_subset_iff.mp hGU x' hx'U hzG) (hFx'W (hle x' hzG))

/-- If `F : X → Set Y` is minimal USCO into a Hausdorff space and `F x` meets an open set `W ⊆ Y`
at some point `x` of an open set `U ⊆ X`, then there exists a nonempty open set `G ⊆ U` on which
`F` takes values inside `W`. -/
theorem IsMinimalUsco.exists_isOpen_subset_of_inter_nonempty {F : X → Set Y}
    (hF : IsMinimalUsco F) {U : Set X} {W : Set Y} (hU : IsOpen U) (hW : IsOpen W)
    (hne : ∃ x ∈ U, (F x ∩ W).Nonempty) :
    ∃ G : Set X, IsOpen G ∧ G.Nonempty ∧ G ⊆ U ∧ ∀ z ∈ G, F z ⊆ W := by
  obtain ⟨x', hx'U, hFx'W⟩ := (isMinimalUsco_iff_forall_isOpen.mp hF).2 U W hU hW hne
  obtain ⟨O, hO, hx'O, hFO⟩ :=
    upperHemicontinuous_iff_exists_isOpen.mp hF.isUsco.upperHemicontinuous x' W hW hFx'W
  exact ⟨U ∩ O, hU.inter hO, ⟨x', hx'U, hx'O⟩, inter_subset_left,
    fun z hz ↦ iUnion₂_subset_iff.mp hFO z hz.2⟩

end UscoT2

attribute [nolint defsWithUnderscore] multifunGraph partialGraph graphClosure graphClosureOn
  IsUsco IsMinimalUsco

end Papers.arxiv_2408_07409
