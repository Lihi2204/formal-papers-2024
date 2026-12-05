module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valery Isaev, "A Constructive Approach to
   Complete Spaces", arXiv:2412.20835 (v1), https://arxiv.org/abs/2412.20835. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Instances.Rat
public import Mathlib.Topology.Separation.Regular
public import Mathlib.Topology.UniformSpace.Basic

/-!
# Cover Space Foundations and Induced Topology

This module formalizes the foundational definitions, examples, and topological properties of
precover spaces, cover spaces, uniform cover structures, and precover subbases and bases under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2412.20835».SetsOverlap`, `Papers.«arxiv-2412.20835».IsSetCover`,
  `Papers.«arxiv-2412.20835».Refines`: set intersection, set-covering, and cover refinement
  predicates.
- `Papers.«arxiv-2412.20835».TopRatherBelow`, `Papers.«arxiv-2412.20835».IsTopRegular`,
  `Papers.«arxiv-2412.20835».isTopRegular_iff_regularSpace`: the topological rather-below relation
  and equivalence between cover-theoretic topological regularity and Mathlib's `RegularSpace`.
- `Papers.«arxiv-2412.20835».PrecoverSpace`, `Papers.«arxiv-2412.20835».CoverSpace`,
  `Papers.«arxiv-2412.20835».IsCauchyCover`, `Papers.«arxiv-2412.20835».CoverRatherBelow`:
  precover spaces, cover spaces, Cauchy covers, and the cover-space rather-below relation.
- `Papers.«arxiv-2412.20835».CoverSpace.indiscrete`,
  `Papers.«arxiv-2412.20835».CoverSpace.discrete`, `Papers.«arxiv-2412.20835».CoverSpace.ofTop`,
  `Papers.«arxiv-2412.20835».CoverSpace.toTopologicalSpace`: indiscrete, discrete, and
  regular-topological cover structures $T(X)$, together with the induced regular topology $S(X)$
  and type wrappers `IndiscreteCover`, `DiscreteCover`, `TopCover`, and `CoverTop`.
- `Papers.«arxiv-2412.20835».UniformCoverStructure`, `Papers.«arxiv-2412.20835».precoverClosure`,
  `Papers.«arxiv-2412.20835».PrecoverBase`, `Papers.«arxiv-2412.20835».CoverSpace.ofUniformSpace`,
  `Papers.«arxiv-2412.20835».CoverSpace.ofPseudoMetric`: uniform cover structures, generated
  precover closures, regular precover bases, and induced uniform and metric cover spaces
  (instantiated on `ℚ`, `ℝ`, and `EuclideanSpace ℝ (Fin n)`).

## Source correspondence

Corresponds to Section 2 (`\label{sec:top}`, lines 125–424 of `cover-spaces.tex`):
- Basic set-cover definitions and topological regularity: lines 128–136.
- Cover spaces and Cauchy covers (`\axitem{CT}`, `\axitem{CE}`, `\axitem{CG}`, `\axitem{CR}`):
  lines 139–157.
- Basic properties of rather-below (`\label{prop:rb-props}`): lines 161–175.
- Indiscrete, discrete, and regular topological cover spaces $T(X)$: lines 177–192.
- Induced cover topology $S(X)$ (`\label{defn:cover-topology}` and examples): lines 196–228.
- Interior characterization (`\label{lem:int-char}`), interior covers (`\label{prop:cover-int}`),
  coincidence of topological concepts (`\label{prop:top-neighborhood}`), point interpolation
  (`\label{lem:rb-point}`), regularity of $S(X)$ (`\label{prop:top-regular}`), and closure
  properties (`\label{prop:rb-closure}`): lines 232–315.
- Uniform cover spaces (`\axitem{UE}`, `\axitem{UI}`, `\axitem{UU}`), precover spaces, subbases,
  filter intersection under closure (`\label{lem:closure-filter}`), regularity extension
  (`\label{lem:subbase-regular}`), regular bases (`\axitem{BT}`, `\axitem{BE}`, `\axitem{BI}`,
  `\axitem{BR}`), and uniform/metric cover spaces: lines 317–424.
-/

@[expose] public section

namespace Papers.arxiv_2412_20835

open Filter Set Topology
open scoped Uniformity SetRel

universe u

/-! ### Set covers, refinements, and topological rather-below -/

/-- Two subsets `U` and `V` of `X` overlap (intersect) if they share a common element. -/
def SetsOverlap {X : Type u} (U V : Set X) : Prop := (U ∩ V).Nonempty

theorem setsOverlap_def {X : Type u} (U V : Set X) :
    SetsOverlap U V = (U ∩ V).Nonempty := rfl

/-- Unfolding characterization of `SetsOverlap` in terms of a shared witness. -/
@[simp, grind =]
theorem setsOverlap_iff {X : Type u} {U V : Set X} :
    SetsOverlap U V ↔ ∃ x : X, x ∈ U ∧ x ∈ V := Iff.rfl

/-- Set overlap is symmetric. -/
theorem SetsOverlap.symm {X : Type u} {U V : Set X} (h : SetsOverlap U V) : SetsOverlap V U :=
  let ⟨x, hxU, hxV⟩ := h; ⟨x, hxV, hxU⟩

/-- Symmetry equivalence for `SetsOverlap`. -/
theorem setsOverlap_comm {X : Type u} {U V : Set X} : SetsOverlap U V ↔ SetsOverlap V U :=
  ⟨SetsOverlap.symm, SetsOverlap.symm⟩

/-- Set overlap is monotone in both arguments. -/
theorem SetsOverlap.mono {X : Type u} {U U' V V' : Set X} (hU : U ⊆ U') (hV : V ⊆ V')
    (h : SetsOverlap U V) : SetsOverlap U' V' :=
  let ⟨x, hxU, hxV⟩ := h; ⟨x, hU hxU, hV hxV⟩

/-- Set overlap is monotone in the left argument. -/
theorem SetsOverlap.mono_left {X : Type u} {U U' V : Set X} (hU : U ⊆ U')
    (h : SetsOverlap U V) : SetsOverlap U' V := h.mono hU Subset.rfl

/-- Set overlap is monotone in the right argument. -/
theorem SetsOverlap.mono_right {X : Type u} {U V V' : Set X} (hV : V ⊆ V')
    (h : SetsOverlap U V) : SetsOverlap U V' := h.mono Subset.rfl hV

/-- Overlap with a singleton reduces to set membership. -/
theorem setsOverlap_singleton_right {X : Type u} {U : Set X} {x : X} :
    SetsOverlap U {x} ↔ x ∈ U := by simp [SetsOverlap]

/-- Overlap of a singleton on the left reduces to set membership. -/
theorem setsOverlap_singleton_left {X : Type u} {U : Set X} {x : X} :
    SetsOverlap {x} U ↔ x ∈ U := by simp [SetsOverlap]

/-- No set overlaps the empty set on the right. -/
theorem not_setsOverlap_empty_right {X : Type u} (U : Set X) : ¬ SetsOverlap U ∅ := by
  simp [SetsOverlap]

/-- The empty set does not overlap any set on the left. -/
theorem not_setsOverlap_empty_left {X : Type u} (U : Set X) : ¬ SetsOverlap ∅ U := by
  simp [SetsOverlap]

/-- Overlap is equivalent to non-disjointness. -/
theorem setsOverlap_iff_not_disjoint {X : Type u} {U V : Set X} :
    SetsOverlap U V ↔ ¬ Disjoint U V := Set.not_disjoint_iff_nonempty_inter.symm

/-- A collection `C` of subsets of `X` is a cover of `X` if its union is `Set.univ`. -/
def IsSetCover {X : Type u} (C : Set (Set X)) : Prop := ⋃₀ C = Set.univ

theorem isSetCover_def {X : Type u} (C : Set (Set X)) :
    IsSetCover C = (⋃₀ C = Set.univ) := rfl

/-- Pointwise characterization of a set cover. -/
@[simp, grind =]
theorem isSetCover_iff {X : Type u} {C : Set (Set X)} :
    IsSetCover C ↔ ∀ x : X, ∃ U ∈ C, x ∈ U := by simp [IsSetCover, Set.eq_univ_iff_forall]

/-- Every point of `X` belongs to some member of a set cover `C`. -/
theorem mem_sUnion_of_isSetCover {X : Type u} {C : Set (Set X)} (hC : IsSetCover C) (x : X) :
    ∃ U ∈ C, x ∈ U := isSetCover_iff.mp hC x

/-- The singleton collection `{Set.univ}` covers `X`. -/
theorem isSetCover_singleton_univ (X : Type u) : IsSetCover ({Set.univ} : Set (Set X)) := by simp

/-- Any collection containing `Set.univ` covers `X`. -/
theorem isSetCover_of_univ_mem {X : Type u} {C : Set (Set X)} (h : Set.univ ∈ C) :
    IsSetCover C := isSetCover_iff.mpr fun _ => ⟨Set.univ, h, trivial⟩

/-- A collection `C` refines `D` if every element of `C` is contained in some element of `D`. -/
def Refines {X : Type u} (C D : Set (Set X)) : Prop :=
  ∀ ⦃U : Set X⦄, U ∈ C → ∃ V ∈ D, U ⊆ V

theorem refines_def {X : Type u} (C D : Set (Set X)) :
    Refines C D = (∀ ⦃U : Set X⦄, U ∈ C → ∃ V ∈ D, U ⊆ V) := rfl

/-- Unfolding equivalence for `Refines`. -/
theorem refines_iff {X : Type u} {C D : Set (Set X)} :
    Refines C D ↔ ∀ U ∈ C, ∃ V ∈ D, U ⊆ V := Iff.rfl

/-- Cover refinement is reflexive. -/
@[refl]
theorem Refines.refl {X : Type u} (C : Set (Set X)) : Refines C C :=
  fun U hU => ⟨U, hU, Subset.rfl⟩

/-- Cover refinement is transitive. -/
theorem Refines.trans {X : Type u} {C D E : Set (Set X)}
    (hCD : Refines C D) (hDE : Refines D E) : Refines C E := by
  intro U hU; obtain ⟨V, hV, hUV⟩ := hCD hU
  obtain ⟨W, hW, hVW⟩ := hDE hV; exact ⟨W, hW, hUV.trans hVW⟩

/-- Subset inclusion of collections implies cover refinement. -/
theorem Refines.of_subset {X : Type u} {C D : Set (Set X)} (h : C ⊆ D) : Refines C D :=
  fun U hU => ⟨U, h hU, Subset.rfl⟩

/-- Every collection refines `{Set.univ}`. -/
@[simp]
theorem refines_singleton_univ {X : Type u} (C : Set (Set X)) :
    Refines C {Set.univ} := fun _ _ => ⟨Set.univ, rfl, subset_univ _⟩

/-- If `C` covers `X` and `C` refines `D`, then `D` also covers `X`. -/
theorem IsSetCover.of_refines {X : Type u} {C D : Set (Set X)}
    (hC : IsSetCover C) (hCD : Refines C D) : IsSetCover D := by
  rw [isSetCover_iff] at hC ⊢; intro x
  obtain ⟨U, hU, hxU⟩ := hC x; obtain ⟨V, hV, hUV⟩ := hCD hU; exact ⟨V, hV, hUV hxU⟩

/-- If `C` covers `X` and `C ⊆ D`, then `D` covers `X`. -/
theorem IsSetCover.mono {X : Type u} {C D : Set (Set X)}
    (hC : IsSetCover C) (hCD : C ⊆ D) : IsSetCover D := hC.of_refines (Refines.of_subset hCD)

/-- In a topological space `X`, `V` is topologically rather below `U` if `X` is covered by open
sets `W` satisfying `SetsOverlap W V → W ⊆ U`. -/
def TopRatherBelow {X : Type u} [TopologicalSpace X] (V U : Set X) : Prop :=
  IsSetCover {W : Set X | IsOpen W ∧ (SetsOverlap W V → W ⊆ U)}

theorem topRatherBelow_def {X : Type u} [TopologicalSpace X] (V U : Set X) :
    TopRatherBelow V U = IsSetCover {W : Set X | IsOpen W ∧ (SetsOverlap W V → W ⊆ U)} := rfl

/-- Pointwise characterization of `TopRatherBelow`. -/
theorem topRatherBelow_iff {X : Type u} [TopologicalSpace X] {V U : Set X} :
    TopRatherBelow V U ↔
      ∀ x : X, ∃ W : Set X, (IsOpen W ∧ (SetsOverlap W V → W ⊆ U)) ∧ x ∈ W := isSetCover_iff

/-- Characterization of `TopRatherBelow V U` via `closure V ⊆ interior U`. -/
theorem topRatherBelow_iff_closure_subset_interior {X : Type u} [TopologicalSpace X]
    {V U : Set X} : TopRatherBelow V U ↔ closure V ⊆ interior U := by
  rw [topRatherBelow_iff]; constructor
  · intro h x hxcl; obtain ⟨W, ⟨hWo, hWimp⟩, hxW⟩ := h x
    exact mem_interior.mpr ⟨W, hWimp (mem_closure_iff.mp hxcl W hWo hxW), hWo, hxW⟩
  · intro h x; by_cases hxcl : x ∈ closure V
    · exact ⟨interior U, ⟨isOpen_interior, fun _ => interior_subset⟩, h hxcl⟩
    · refine ⟨(closure V)ᶜ, ⟨isClosed_closure.isOpen_compl, fun hover => ?_⟩, hxcl⟩
      obtain ⟨y, hyc, hyV⟩ := hover; exact False.elim (hyc (subset_closure hyV))

/-- Monotonicity of `TopRatherBelow` in both arguments. -/
theorem TopRatherBelow.mono {X : Type u} [TopologicalSpace X] {V' V U U' : Set X}
    (hV : V' ⊆ V) (h : TopRatherBelow V U) (hU : U ⊆ U') : TopRatherBelow V' U' := by
  rw [topRatherBelow_iff_closure_subset_interior] at h ⊢
  exact (closure_mono hV).trans (h.trans (interior_mono hU))

/-- A topological space is regular in the cover-theoretic sense if every open set `U` equals the
union of all open sets `V` that are topologically rather below `U`. -/
def IsTopRegular (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ U : Set X, IsOpen U → U = ⋃₀ {V : Set X | IsOpen V ∧ TopRatherBelow V U}

theorem isTopRegular_def (X : Type u) [TopologicalSpace X] :
    IsTopRegular X =
      (∀ U : Set X, IsOpen U → U = ⋃₀ {V : Set X | IsOpen V ∧ TopRatherBelow V U}) := rfl

/-- Pointwise characterization of `IsTopRegular`. -/
theorem isTopRegular_iff {X : Type u} [TopologicalSpace X] :
    IsTopRegular X ↔
      ∀ U : Set X, IsOpen U → ∀ x ∈ U, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ TopRatherBelow V U := by
  constructor
  · intro h U hU x hxU; obtain ⟨V, ⟨hVo, hVrb⟩, hxV⟩ := h U hU ▸ hxU; exact ⟨V, hVo, hxV, hVrb⟩
  · intro h U hU; ext x; constructor
    · intro hxU; obtain ⟨V, hVo, hxV, hVrb⟩ := h U hU x hxU; exact ⟨V, ⟨hVo, hVrb⟩, hxV⟩
    · rintro ⟨V, ⟨_, hVrb⟩, hxV⟩
      obtain ⟨W, ⟨_, hWimp⟩, hxW⟩ := topRatherBelow_iff.mp hVrb x
      exact hWimp ⟨x, hxW, hxV⟩ hxW

/-- Cover-theoretic topological regularity is equivalent to Mathlib's `RegularSpace`. -/
theorem isTopRegular_iff_regularSpace {X : Type u} [TopologicalSpace X] :
    IsTopRegular X ↔ RegularSpace X := by
  rw [isTopRegular_iff]; constructor
  · intro h
    refine RegularSpace.of_exists_mem_nhds_isClosed_subset fun x s hs => ?_
    obtain ⟨U, hUs, hUo, hxU⟩ := mem_nhds_iff.mp hs
    obtain ⟨V, hVo, hxV, hVrb⟩ := h U hUo x hxU
    have hcl : closure V ⊆ U :=
      (topRatherBelow_iff_closure_subset_interior.mp hVrb).trans interior_subset
    exact ⟨closure V, mem_of_superset (hVo.mem_nhds hxV) subset_closure,
      isClosed_closure, hcl.trans hUs⟩
  · intro _ U hUo x hxU
    obtain ⟨t, ht, htc, htU⟩ := exists_mem_nhds_isClosed_subset (hUo.mem_nhds hxU)
    obtain ⟨V, hVt, hVo, hxV⟩ := mem_nhds_iff.mp ht
    refine ⟨V, hVo, hxV, topRatherBelow_iff_closure_subset_interior.mpr ?_⟩
    rw [hUo.interior_eq]; exact (closure_minimal hVt htc).trans htU

/-! ### Precover spaces, cover spaces, and the rather-below relation -/

/-- A precover space is a type `X` equipped with a collection of covers closed under the trivial
cover `{Set.univ}`, cover refinement, and dependent pairwise intersection over a cover. -/
@[ext]
class PrecoverSpace (X : Type u) where
  /-- The designated collection of Cauchy covers of `X`. -/
  cauchyCovers : Set (Set (Set X))
  /-- Every Cauchy cover covers `X`. -/
  isSetCover_of_mem : ∀ ⦃C : Set (Set X)⦄, C ∈ cauchyCovers → IsSetCover C
  /-- The trivial cover `{Set.univ}` is a Cauchy cover. -/
  univ_singleton_mem : ({Set.univ} : Set (Set X)) ∈ cauchyCovers
  /-- Any collection refined by a Cauchy cover is a Cauchy cover. -/
  mem_of_refines : ∀ ⦃C D : Set (Set X)⦄, C ∈ cauchyCovers → Refines C D → D ∈ cauchyCovers
  /-- Dependent pairwise intersections of Cauchy covers indexed by a Cauchy cover form a Cauchy
  cover. -/
  inter_mem : ∀ ⦃C : Set (Set X)⦄ (D : Set X → Set (Set X)),
    C ∈ cauchyCovers → (∀ U ∈ C, D U ∈ cauchyCovers) →
      {W : Set X | ∃ U ∈ C, ∃ V ∈ D U, W = U ∩ V} ∈ cauchyCovers

/-- Predicate asserting that `C` is a Cauchy cover of the precover space `X`. -/
def IsCauchyCover {X : Type u} [PrecoverSpace X] (C : Set (Set X)) : Prop :=
  C ∈ PrecoverSpace.cauchyCovers

theorem isCauchyCover_def {X : Type u} [PrecoverSpace X] (C : Set (Set X)) :
    IsCauchyCover C = (C ∈ PrecoverSpace.cauchyCovers) := rfl

/-- Unfolding equivalence for `IsCauchyCover`. -/
@[simp, grind =]
theorem mem_cauchyCovers_iff {X : Type u} [PrecoverSpace X] {C : Set (Set X)} :
    C ∈ PrecoverSpace.cauchyCovers ↔ IsCauchyCover C := Iff.rfl

/-- Every Cauchy cover is a set cover of `X`. -/
theorem IsCauchyCover.isSetCover {X : Type u} [PrecoverSpace X] {C : Set (Set X)}
    (hC : IsCauchyCover C) : IsSetCover C := PrecoverSpace.isSetCover_of_mem hC

/-- Every point of `X` belongs to some set in a Cauchy cover `C`. -/
theorem IsCauchyCover.exists_mem {X : Type u} [PrecoverSpace X] {C : Set (Set X)}
    (hC : IsCauchyCover C) (x : X) : ∃ U ∈ C, x ∈ U := mem_sUnion_of_isSetCover hC.isSetCover x

/-- The singleton collection `{Set.univ}` is a Cauchy cover. -/
@[simp]
theorem isCauchyCover_singleton_univ (X : Type u) [PrecoverSpace X] :
    IsCauchyCover ({Set.univ} : Set (Set X)) := PrecoverSpace.univ_singleton_mem

/-- Any collection containing `Set.univ` is a Cauchy cover. -/
theorem isCauchyCover_of_univ_mem {X : Type u} [PrecoverSpace X] {C : Set (Set X)}
    (h : Set.univ ∈ C) : IsCauchyCover C :=
  PrecoverSpace.mem_of_refines (isCauchyCover_singleton_univ X) fun _ hU => by
    rw [mem_singleton_iff] at hU; exact ⟨Set.univ, h, hU.le⟩

/-- Refinement preserves Cauchy covers. -/
theorem IsCauchyCover.of_refines {X : Type u} [PrecoverSpace X] {C D : Set (Set X)}
    (hC : IsCauchyCover C) (hCD : Refines C D) : IsCauchyCover D :=
  PrecoverSpace.mem_of_refines hC hCD

/-- Superset inclusion preserves Cauchy covers. -/
theorem IsCauchyCover.mono {X : Type u} [PrecoverSpace X] {C D : Set (Set X)}
    (hC : IsCauchyCover C) (hCD : C ⊆ D) : IsCauchyCover D :=
  hC.of_refines (Refines.of_subset hCD)

/-- Dependent intersection of Cauchy covers over a Cauchy cover is a Cauchy cover. -/
theorem IsCauchyCover.inter_dep {X : Type u} [PrecoverSpace X] {C : Set (Set X)}
    {D : Set X → Set (Set X)} (hC : IsCauchyCover C) (hD : ∀ U ∈ C, IsCauchyCover (D U)) :
    IsCauchyCover {W : Set X | ∃ U ∈ C, ∃ V ∈ D U, W = U ∩ V} :=
  PrecoverSpace.inter_mem D hC hD

/-- Pairwise intersections of two Cauchy covers form a Cauchy cover. -/
theorem IsCauchyCover.inter {X : Type u} [PrecoverSpace X] {C D : Set (Set X)}
    (hC : IsCauchyCover C) (hD : IsCauchyCover D) :
    IsCauchyCover {W : Set X | ∃ U ∈ C, ∃ V ∈ D, W = U ∩ V} := hC.inter_dep fun _ _ => hD

/-- In a precover space `X`, `V` is rather below `U` if the collection of subsets `W` satisfying
`SetsOverlap W V → W ⊆ U` is a Cauchy cover. -/
def CoverRatherBelow {X : Type u} [PrecoverSpace X] (V U : Set X) : Prop :=
  IsCauchyCover {W : Set X | SetsOverlap W V → W ⊆ U}

theorem coverRatherBelow_def {X : Type u} [PrecoverSpace X] (V U : Set X) :
    CoverRatherBelow V U = IsCauchyCover {W : Set X | SetsOverlap W V → W ⊆ U} := rfl

/-- Unfolding equivalence for `CoverRatherBelow`. -/
theorem coverRatherBelow_iff {X : Type u} [PrecoverSpace X] {V U : Set X} :
    CoverRatherBelow V U ↔ IsCauchyCover {W : Set X | SetsOverlap W V → W ⊆ U} := Iff.rfl

/-- Classical characterization of `CoverRatherBelow V U` via the two-element cover `{Vᶜ, U}`. -/
theorem coverRatherBelow_iff_pair_compl_mem {X : Type u} [PrecoverSpace X] {V U : Set X} :
    CoverRatherBelow V U ↔ IsCauchyCover {Vᶜ, U} := by
  constructor
  · intro h; refine h.of_refines fun W hW => ?_
    by_cases hover : SetsOverlap W V
    · exact ⟨U, Or.inr rfl, hW hover⟩
    · refine ⟨Vᶜ, Or.inl rfl, fun x hxW hxV => hover ⟨x, hxW, hxV⟩⟩
  · intro h; refine h.mono fun W hW => ?_; rcases hW with rfl | rfl
    · rintro ⟨x, hxc, hxV⟩; exact False.elim (hxc hxV)
    · exact fun _ => Subset.rfl

/-- A cover space is a precover space satisfying the regularity axiom: every Cauchy cover is
refined by Cauchy-rather-below shrinkings. -/
class CoverSpace (X : Type u) extends PrecoverSpace X where
  /-- For every Cauchy cover `C`, the subsets rather below some member of `C` form a Cauchy
  cover. -/
  ratherBelow_mem : ∀ ⦃C : Set (Set X)⦄,
    C ∈ cauchyCovers → {V : Set X | ∃ U ∈ C, CoverRatherBelow V U} ∈ cauchyCovers

/-- Extensionality of `CoverSpace` structures by their collections of Cauchy covers. -/
@[ext]
theorem CoverSpace.ext {X : Type u} {c₁ c₂ : CoverSpace X}
    (h : c₁.cauchyCovers = c₂.cauchyCovers) : c₁ = c₂ := by
  cases c₁ with | mk p₁ => cases c₂ with | mk p₂ => congr; exact PrecoverSpace.ext h

/-- In a cover space, the rather-below shrinkings of a Cauchy cover form a Cauchy cover. -/
theorem IsCauchyCover.ratherBelow {X : Type u} [CoverSpace X] {C : Set (Set X)}
    (hC : IsCauchyCover C) : IsCauchyCover {V : Set X | ∃ U ∈ C, CoverRatherBelow V U} :=
  CoverSpace.ratherBelow_mem hC

/-- If `V` is rather below `U`, then `V ⊆ U`. -/
theorem CoverRatherBelow.subset {X : Type u} [PrecoverSpace X] {V U : Set X}
    (h : CoverRatherBelow V U) : V ⊆ U := by
  intro x hxV; obtain ⟨W, hW, hxW⟩ := h.exists_mem x; exact hW ⟨x, hxW, hxV⟩ hxW

/-- Monotonicity of `CoverRatherBelow` under shrinking on the left and enlarging on the right. -/
theorem CoverRatherBelow.mono {X : Type u} [PrecoverSpace X] {V' V U U' : Set X}
    (hV : V' ⊆ V) (h : CoverRatherBelow V U) (hU : U ⊆ U') : CoverRatherBelow V' U' :=
  IsCauchyCover.mono h fun _ hW hover => (hW (hover.mono_right hV)).trans hU

/-- Left anti-monotonicity of `CoverRatherBelow`. -/
theorem CoverRatherBelow.mono_left {X : Type u} [PrecoverSpace X] {V' V U : Set X}
    (hV : V' ⊆ V) (h : CoverRatherBelow V U) : CoverRatherBelow V' U := h.mono hV Subset.rfl

/-- Right monotonicity of `CoverRatherBelow`. -/
theorem CoverRatherBelow.mono_right {X : Type u} [PrecoverSpace X] {V U U' : Set X}
    (h : CoverRatherBelow V U) (hU : U ⊆ U') : CoverRatherBelow V U' := h.mono Subset.rfl hU

/-- `CoverRatherBelow` is closed under pairwise intersections. -/
theorem CoverRatherBelow.inter {X : Type u} [PrecoverSpace X] {V V' U U' : Set X}
    (h : CoverRatherBelow V U) (h' : CoverRatherBelow V' U') :
    CoverRatherBelow (V ∩ V') (U ∩ U') := by
  refine (IsCauchyCover.inter h h').of_refines ?_
  rintro _ ⟨W, hW, W', hW', rfl⟩; refine ⟨W ∩ W', fun hover => ?_, Subset.rfl⟩
  obtain ⟨x, ⟨hxW, hxW'⟩, hxV, hxV'⟩ := hover
  exact subset_inter
    (inter_subset_left.trans (hW ⟨x, hxW, hxV⟩))
    (inter_subset_right.trans (hW' ⟨x, hxW', hxV'⟩))

/-- Every subset is rather below `Set.univ`. -/
@[simp]
theorem CoverRatherBelow.univ_right {X : Type u} [PrecoverSpace X] (V : Set X) :
    CoverRatherBelow V Set.univ := isCauchyCover_of_univ_mem fun _ => subset_univ _

/-- The empty set is rather below every subset. -/
@[simp]
theorem CoverRatherBelow.empty_left {X : Type u} [PrecoverSpace X] (U : Set X) :
    CoverRatherBelow ∅ U :=
  isCauchyCover_of_univ_mem fun hover => False.elim (not_setsOverlap_empty_right _ hover)

/-! ### Core examples: indiscrete, discrete, and regular topological cover spaces -/

/-- The indiscrete precover space structure on `X`, whose Cauchy covers are all collections
containing `Set.univ`. -/
@[instance_reducible]
def PrecoverSpace.indiscrete (X : Type u) : PrecoverSpace X where
  cauchyCovers := {C : Set (Set X) | Set.univ ∈ C}
  isSetCover_of_mem _ hC := isSetCover_of_univ_mem hC
  univ_singleton_mem := rfl
  mem_of_refines _ _ hC hCD := by
    obtain ⟨V, hV, hUV⟩ := hCD hC; rwa [univ_subset_iff.mp hUV] at hV
  inter_mem _ D hC hD := ⟨Set.univ, hC, Set.univ, hD Set.univ hC, (univ_inter _).symm⟩

/-- The indiscrete cover space structure on `X`, whose Cauchy covers are all collections containing
`Set.univ`. -/
@[instance_reducible]
def CoverSpace.indiscrete (X : Type u) : CoverSpace X where
  __ := PrecoverSpace.indiscrete X
  ratherBelow_mem _ hC := ⟨Set.univ, hC, fun _ => subset_univ _⟩

/-- The indiscrete precover structure is minimal among all precover structures on `X`. -/
theorem PrecoverSpace.indiscrete_le (X : Type u) (inst : PrecoverSpace X) :
    (PrecoverSpace.indiscrete X).cauchyCovers ⊆ inst.cauchyCovers :=
  fun _ hC => @isCauchyCover_of_univ_mem X inst _ hC

/-- The indiscrete cover structure is minimal among all cover structures on `X`. -/
theorem CoverSpace.indiscrete_le (X : Type u) (inst : CoverSpace X) :
    (CoverSpace.indiscrete X).cauchyCovers ⊆ inst.cauchyCovers :=
  PrecoverSpace.indiscrete_le X inst.toPrecoverSpace

/-- Type wrapper equipping `X` with the indiscrete cover space structure. -/
def IndiscreteCover (X : Type u) : Type u := X

/-- Equivalence between `X` and `IndiscreteCover X`. -/
def IndiscreteCover.of (X : Type u) : X ≃ IndiscreteCover X := Equiv.refl X

instance (X : Type u) : CoverSpace (IndiscreteCover X) := CoverSpace.indiscrete (IndiscreteCover X)

/-- Characterization of Cauchy covers in `IndiscreteCover X`. -/
@[simp]
theorem IndiscreteCover.isCauchyCover_iff {X : Type u} {C : Set (Set (IndiscreteCover X))} :
    IsCauchyCover C ↔ Set.univ ∈ C := Iff.rfl

/-- The discrete precover space structure on `X`, in which every set cover is Cauchy. -/
@[instance_reducible]
def PrecoverSpace.discrete (X : Type u) : PrecoverSpace X where
  cauchyCovers := {C : Set (Set X) | IsSetCover C}
  isSetCover_of_mem _ hC := hC
  univ_singleton_mem := isSetCover_singleton_univ X
  mem_of_refines _ _ hC hCD := IsSetCover.of_refines hC hCD
  inter_mem _ D hC hD := by
    rw [mem_ofPred_eq, isSetCover_iff]; intro x
    obtain ⟨U, hU, hxU⟩ := mem_sUnion_of_isSetCover hC x
    obtain ⟨V, hV, hxV⟩ := mem_sUnion_of_isSetCover (hD U hU) x
    exact ⟨U ∩ V, ⟨U, hU, V, hV, rfl⟩, hxU, hxV⟩

/-- The discrete cover space structure on `X`, in which every set cover is Cauchy. -/
@[instance_reducible]
def CoverSpace.discrete (X : Type u) : CoverSpace X where
  __ := PrecoverSpace.discrete X
  ratherBelow_mem C hC := by
    change IsSetCover {V : Set X | ∃ U ∈ C, @CoverRatherBelow X (PrecoverSpace.discrete X) V U}
    rw [isSetCover_iff]; intro x
    obtain ⟨U, hU, hxU⟩ := mem_sUnion_of_isSetCover hC x; refine ⟨U, ⟨U, hU, ?_⟩, hxU⟩
    change IsSetCover {W : Set X | SetsOverlap W U → W ⊆ U}; rw [isSetCover_iff]; intro y
    by_cases hy : y ∈ U
    · exact ⟨U, fun _ => Subset.rfl, hy⟩
    · exact ⟨Uᶜ, fun ⟨z, hzc, hzU⟩ => False.elim (hzc hzU), hy⟩

/-- The discrete precover structure is maximal among all precover structures on `X`. -/
theorem PrecoverSpace.le_discrete (X : Type u) (inst : PrecoverSpace X) :
    inst.cauchyCovers ⊆ (PrecoverSpace.discrete X).cauchyCovers :=
  fun _ hC => inst.isSetCover_of_mem hC

/-- The discrete cover structure is maximal among all cover structures on `X`. -/
theorem CoverSpace.le_discrete (X : Type u) (inst : CoverSpace X) :
    inst.cauchyCovers ⊆ (CoverSpace.discrete X).cauchyCovers :=
  PrecoverSpace.le_discrete X inst.toPrecoverSpace

/-- Type wrapper equipping `X` with the discrete cover space structure. -/
def DiscreteCover (X : Type u) : Type u := X

/-- Equivalence between `X` and `DiscreteCover X`. -/
def DiscreteCover.of (X : Type u) : X ≃ DiscreteCover X := Equiv.refl X

instance (X : Type u) : CoverSpace (DiscreteCover X) := CoverSpace.discrete (DiscreteCover X)

/-- Characterization of Cauchy covers in `DiscreteCover X`. -/
@[simp]
theorem DiscreteCover.isCauchyCover_iff {X : Type u} {C : Set (Set (DiscreteCover X))} :
    IsCauchyCover C ↔ IsSetCover C := Iff.rfl

/-- The precover space structure on a topological space `X`, where a cover is Cauchy if and only if
it contains a neighborhood of every point. -/
@[instance_reducible]
def PrecoverSpace.ofTop (X : Type u) [TopologicalSpace X] : PrecoverSpace X where
  cauchyCovers := {C : Set (Set X) | ∀ x : X, ∃ U ∈ C, U ∈ 𝓝 x}
  isSetCover_of_mem _ hC := isSetCover_iff.mpr fun x =>
    let ⟨U, hU, hxU⟩ := hC x; ⟨U, hU, mem_of_mem_nhds hxU⟩
  univ_singleton_mem _ := ⟨Set.univ, rfl, univ_mem⟩
  mem_of_refines _ _ hC hCD x := by
    obtain ⟨U, hU, hxU⟩ := hC x; obtain ⟨V, hV, hUV⟩ := hCD hU
    exact ⟨V, hV, mem_of_superset hxU hUV⟩
  inter_mem _ D hC hD x := by
    obtain ⟨U, hU, hxU⟩ := hC x; obtain ⟨V, hV, hxV⟩ := hD U hU x
    exact ⟨U ∩ V, ⟨U, hU, V, hV, rfl⟩, Filter.inter_mem hxU hxV⟩

/-- In `PrecoverSpace.ofTop X`, the cover rather-below relation coincides with `TopRatherBelow`. -/
theorem coverRatherBelow_ofTop_iff {X : Type u} [TopologicalSpace X] {V U : Set X} :
    @CoverRatherBelow X (PrecoverSpace.ofTop X) V U ↔ TopRatherBelow V U := by
  rw [topRatherBelow_iff]
  change (∀ x : X, ∃ W : Set X, (SetsOverlap W V → W ⊆ U) ∧ W ∈ 𝓝 x) ↔ _; constructor
  · intro h x; obtain ⟨W, hWimp, hWnhds⟩ := h x
    obtain ⟨O, hOW, hOo, hxO⟩ := mem_nhds_iff.mp hWnhds
    exact ⟨O, ⟨hOo, fun hover => hOW.trans (hWimp (hover.mono_left hOW))⟩, hxO⟩
  · intro h x; obtain ⟨W, ⟨hWo, hWimp⟩, hxW⟩ := h x; exact ⟨W, hWimp, hWo.mem_nhds hxW⟩

/-- Cover space structure $T(X)$ induced by a topological space satisfying `IsTopRegular X`. -/
@[instance_reducible]
def CoverSpace.ofIsTopRegular (X : Type u) [TopologicalSpace X] (hreg : IsTopRegular X) :
    CoverSpace X where
  __ := PrecoverSpace.ofTop X
  ratherBelow_mem C hC x := by
    obtain ⟨U, hU, hUnhds⟩ := hC x; obtain ⟨O, hOU, hOo, hxO⟩ := mem_nhds_iff.mp hUnhds
    obtain ⟨V, hVo, hxV, hVrb⟩ := isTopRegular_iff.mp hreg O hOo x hxO
    have hVrb' : @CoverRatherBelow X (PrecoverSpace.ofTop X) V U :=
      @CoverRatherBelow.mono_right X (PrecoverSpace.ofTop X) V O U
        (coverRatherBelow_ofTop_iff.mpr hVrb) hOU
    exact ⟨V, ⟨U, hU, hVrb'⟩, hVo.mem_nhds hxV⟩

/-- Cover space structure $T(X)$ induced by a regular topological space `X`. -/
@[instance_reducible]
noncomputable def CoverSpace.ofTop (X : Type u) [TopologicalSpace X] [RegularSpace X] :
    CoverSpace X :=
  CoverSpace.ofIsTopRegular X (isTopRegular_iff_regularSpace.mpr inferInstance)

/-- Type wrapper $T(X)$ equipping a topological space `X` with its neighborhood precover (and, when
regular, cover) structure. -/
def TopCover (X : Type u) : Type u := X

/-- Equivalence between `X` and `TopCover X`. -/
def TopCover.of (X : Type u) : X ≃ TopCover X := Equiv.refl X

instance (X : Type u) [t : TopologicalSpace X] : TopologicalSpace (TopCover X) := t
instance (X : Type u) [t : TopologicalSpace X] : PrecoverSpace (TopCover X) :=
  @PrecoverSpace.ofTop X t
noncomputable instance (X : Type u) [t : TopologicalSpace X] [r : RegularSpace X] :
    CoverSpace (TopCover X) := @CoverSpace.ofTop X t r

/-- Characterization of Cauchy covers in `TopCover X`. -/
@[simp]
theorem TopCover.isCauchyCover_iff {X : Type u} [TopologicalSpace X]
    {C : Set (Set (TopCover X))} :
    IsCauchyCover C ↔ ∀ x : TopCover X, ∃ U ∈ C, U ∈ 𝓝 x := Iff.rfl

/-- Equivalence of `CoverRatherBelow` on `TopCover X` and `TopRatherBelow` on `X`. -/
@[simp]
theorem TopCover.coverRatherBelow_iff {X : Type u} [TopologicalSpace X] {V U : Set (TopCover X)} :
    CoverRatherBelow V U ↔ TopRatherBelow V U := coverRatherBelow_ofTop_iff

/-! ### Induced cover topology $S(X)$ and topological properties -/

/-- A subset `U` is a cover neighborhood of `x` if `{x}` is rather below `U`. -/
def IsCoverNhds {X : Type u} [PrecoverSpace X] (x : X) (U : Set X) : Prop :=
  CoverRatherBelow {x} U

theorem isCoverNhds_def {X : Type u} [PrecoverSpace X] (x : X) (U : Set X) :
    IsCoverNhds x U = CoverRatherBelow {x} U := rfl

/-- Unfolding characterization of `IsCoverNhds` via Cauchy covers. -/
theorem isCoverNhds_iff {X : Type u} [PrecoverSpace X] {x : X} {U : Set X} :
    IsCoverNhds x U ↔ IsCauchyCover {W : Set X | x ∈ W → W ⊆ U} := by
  simp [IsCoverNhds, CoverRatherBelow]

/-- Every cover neighborhood of `x` contains `x`. -/
theorem IsCoverNhds.mem {X : Type u} [PrecoverSpace X] {x : X} {U : Set X}
    (h : IsCoverNhds x U) : x ∈ U := CoverRatherBelow.subset h (mem_singleton x)

/-- Cover neighborhoods are upward-closed. -/
theorem IsCoverNhds.mono {X : Type u} [PrecoverSpace X] {x : X} {U V : Set X}
    (h : IsCoverNhds x U) (hUV : U ⊆ V) : IsCoverNhds x V := CoverRatherBelow.mono_right h hUV

/-- `Set.univ` is a cover neighborhood of every point. -/
@[simp]
theorem IsCoverNhds.univ {X : Type u} [PrecoverSpace X] (x : X) :
    IsCoverNhds x Set.univ := CoverRatherBelow.univ_right {x}

/-- Cover neighborhoods of `x` are closed under binary intersection. -/
theorem IsCoverNhds.inter {X : Type u} [PrecoverSpace X] {x : X} {U V : Set X}
    (hU : IsCoverNhds x U) (hV : IsCoverNhds x V) : IsCoverNhds x (U ∩ V) := by
  rw [isCoverNhds_def, ← inter_self ({x} : Set X)]; exact CoverRatherBelow.inter hU hV

/-- A subset `U` is open in the cover topology if it is a cover neighborhood of each of its
points. -/
def IsCoverOpen {X : Type u} [PrecoverSpace X] (U : Set X) : Prop := ∀ x ∈ U, IsCoverNhds x U

theorem isCoverOpen_def {X : Type u} [PrecoverSpace X] (U : Set X) :
    IsCoverOpen U = (∀ x ∈ U, IsCoverNhds x U) := rfl

/-- Unfolding equivalence for `IsCoverOpen`. -/
theorem isCoverOpen_iff {X : Type u} [PrecoverSpace X] {U : Set X} :
    IsCoverOpen U ↔ ∀ x ∈ U, CoverRatherBelow {x} U := Iff.rfl

/-- A point `x` is a cover limit point of `U` if every cover neighborhood of `x` overlaps `U`. -/
def IsCoverLimitPt {X : Type u} [PrecoverSpace X] (U : Set X) (x : X) : Prop :=
  ∀ V : Set X, IsCoverNhds x V → SetsOverlap V U

theorem isCoverLimitPt_def {X : Type u} [PrecoverSpace X] (U : Set X) (x : X) :
    IsCoverLimitPt U x = (∀ V : Set X, IsCoverNhds x V → SetsOverlap V U) := rfl

/-- A subset `U` is closed in the cover topology if it contains all of its cover limit points. -/
def IsCoverClosed {X : Type u} [PrecoverSpace X] (U : Set X) : Prop :=
  ∀ x : X, IsCoverLimitPt U x → x ∈ U

theorem isCoverClosed_def {X : Type u} [PrecoverSpace X] (U : Set X) :
    IsCoverClosed U = (∀ x : X, IsCoverLimitPt U x → x ∈ U) := rfl

/-- The cover closure of `U` is the set of all cover limit points of `U`. -/
def coverClosure {X : Type u} [PrecoverSpace X] (U : Set X) : Set X :=
  {x : X | IsCoverLimitPt U x}

theorem coverClosure_def {X : Type u} [PrecoverSpace X] (U : Set X) :
    coverClosure U = {x : X | IsCoverLimitPt U x} := rfl

/-- Membership in `coverClosure U` is equivalent to `IsCoverLimitPt U`. -/
@[simp, grind =]
theorem mem_coverClosure_iff {X : Type u} [PrecoverSpace X] {U : Set X} {x : X} :
    x ∈ coverClosure U ↔ IsCoverLimitPt U x := Iff.rfl

/-- Every subset is contained in its cover closure. -/
theorem subset_coverClosure {X : Type u} [PrecoverSpace X] (U : Set X) :
    U ⊆ coverClosure U := fun x hxU _ hV => ⟨x, hV.mem, hxU⟩

/-- A subset `D` is dense in a precover space if every point is a cover limit point of `D`. -/
def IsCoverDense {X : Type u} [PrecoverSpace X] (D : Set X) : Prop := ∀ x : X, IsCoverLimitPt D x

theorem isCoverDense_def {X : Type u} [PrecoverSpace X] (D : Set X) :
    IsCoverDense D = (∀ x : X, IsCoverLimitPt D x) := rfl

/-- `Set.univ` is open in the cover topology. -/
@[simp]
theorem isCoverOpen_univ (X : Type u) [PrecoverSpace X] : IsCoverOpen (Set.univ : Set X) :=
  fun x _ => IsCoverNhds.univ x

/-- The empty set is open in the cover topology. -/
@[simp]
theorem isCoverOpen_empty (X : Type u) [PrecoverSpace X] : IsCoverOpen (∅ : Set X) :=
  fun _ hx => False.elim hx

/-- Binary intersections of cover-open sets are cover-open. -/
theorem IsCoverOpen.inter {X : Type u} [PrecoverSpace X] {U V : Set X}
    (hU : IsCoverOpen U) (hV : IsCoverOpen V) : IsCoverOpen (U ∩ V) :=
  fun x ⟨hxU, hxV⟩ => (hU x hxU).inter (hV x hxV)

/-- Arbitrary unions of cover-open sets are cover-open. -/
theorem isCoverOpen_sUnion {X : Type u} [PrecoverSpace X] {S : Set (Set X)}
    (hS : ∀ U ∈ S, IsCoverOpen U) : IsCoverOpen (⋃₀ S) := by
  rintro x ⟨U, hUS, hxU⟩; exact (hS U hUS x hxU).mono (subset_sUnion_of_mem hUS)

/-- The topological space structure $S(X)$ induced by a precover space structure on `X`. -/
@[instance_reducible]
def PrecoverSpace.toTopologicalSpace (X : Type u) [PrecoverSpace X] : TopologicalSpace X where
  IsOpen := IsCoverOpen
  isOpen_univ := isCoverOpen_univ X
  isOpen_inter _ _ := IsCoverOpen.inter
  isOpen_sUnion _ := isCoverOpen_sUnion

/-- Alias for the topological space structure $S(X)$ induced by a precover or cover space `X`. -/
abbrev CoverSpace.toTopologicalSpace (X : Type u) [PrecoverSpace X] : TopologicalSpace X :=
  PrecoverSpace.toTopologicalSpace X

/-- Open sets of `CoverSpace.toTopologicalSpace X` are precisely `IsCoverOpen` sets. -/
theorem isOpen_toTopologicalSpace_iff {X : Type u} [PrecoverSpace X] {U : Set X} :
    @IsOpen X (CoverSpace.toTopologicalSpace X) U ↔ IsCoverOpen U := Iff.rfl

/-- Type wrapper $S(X)$ equipping a precover or cover space `X` with its induced topology. -/
def CoverTop (X : Type u) : Type u := X

/-- Equivalence between `X` and `CoverTop X`. -/
def CoverTop.of (X : Type u) : X ≃ CoverTop X := Equiv.refl X

instance (X : Type u) [inst : PrecoverSpace X] : PrecoverSpace (CoverTop X) := inst
instance (X : Type u) [inst : CoverSpace X] : CoverSpace (CoverTop X) := inst
instance (X : Type u) [inst : PrecoverSpace X] : TopologicalSpace (CoverTop X) :=
  @CoverSpace.toTopologicalSpace X inst

/-- Open sets in `CoverTop X` are precisely `IsCoverOpen` sets on `X`. -/
@[simp]
theorem CoverTop.isOpen_iff {X : Type u} [PrecoverSpace X] {U : Set (CoverTop X)} :
    IsOpen U ↔ @IsCoverOpen X ‹_› U := Iff.rfl

/-- The interior of `U` with respect to the induced topology $S(X)$. -/
def coverInterior {X : Type u} [PrecoverSpace X] (U : Set X) : Set X :=
  @interior X (CoverSpace.toTopologicalSpace X) U

theorem coverInterior_def {X : Type u} [PrecoverSpace X] (U : Set X) :
    coverInterior U = @interior X (CoverSpace.toTopologicalSpace X) U := rfl

/-! ### Examples of induced topologies $S(X)$ -/

/-- In an indiscrete cover space, `U` is a cover neighborhood of `x` if and only if
`U = Set.univ`. -/
@[simp]
theorem IndiscreteCover.isCoverNhds_iff {X : Type u} {x : IndiscreteCover X}
    {U : Set (IndiscreteCover X)} :
    IsCoverNhds x U ↔ U = Set.univ := by
  change Set.univ ∈ {W : Set (IndiscreteCover X) | SetsOverlap W {x} → W ⊆ U} ↔ U = Set.univ
  rw [mem_ofPred_eq]
  exact ⟨fun h => univ_subset_iff.mp (h ⟨x, trivial, rfl⟩), by rintro rfl _; exact Subset.rfl⟩

/-- In an indiscrete cover space, `U` is cover-open if and only if `U.Nonempty → U = Set.univ`. -/
theorem IndiscreteCover.isCoverOpen_iff {X : Type u} {U : Set (IndiscreteCover X)} :
    IsCoverOpen U ↔ (U.Nonempty → U = Set.univ) := by
  rw [isCoverOpen_def]; simp only [IndiscreteCover.isCoverNhds_iff]
  exact ⟨fun h ⟨x, hx⟩ => h x hx, fun h x hx => h ⟨x, hx⟩⟩

/-- The topology induced by the indiscrete cover space on `X` is Mathlib's indiscrete topology
`⊤`. -/
theorem CoverSpace.toTopologicalSpace_indiscrete (X : Type u) :
    @CoverSpace.toTopologicalSpace X (CoverSpace.indiscrete X).toPrecoverSpace = ⊤ := by
  ext U; rw [TopologicalSpace.isOpen_top_iff]
  change @IsCoverOpen (IndiscreteCover X) _ U ↔ U = ∅ ∨ U = Set.univ
  rw [@IndiscreteCover.isCoverOpen_iff X U, ← Set.not_nonempty_iff_eq_empty]; tauto

instance (X : Type u) : IndiscreteTopology (CoverTop (IndiscreteCover X)) :=
  @IndiscreteTopology.mk (CoverTop (IndiscreteCover X)) _
    (CoverSpace.toTopologicalSpace_indiscrete X)

/-- In a discrete cover space, `U` is a cover neighborhood of `x` if and only if `x ∈ U`. -/
@[simp]
theorem DiscreteCover.isCoverNhds_iff {X : Type u} {x : DiscreteCover X}
    {U : Set (DiscreteCover X)} :
    IsCoverNhds x U ↔ x ∈ U := by
  constructor
  · exact IsCoverNhds.mem
  · intro hxU
    change IsSetCover {W : Set (DiscreteCover X) | SetsOverlap W {x} → W ⊆ U}
    rw [isSetCover_iff]; intro y; by_cases hy : y = x
    · subst hy; exact ⟨{y}, fun _ => singleton_subset_iff.mpr hxU, mem_singleton y⟩
    · exact ⟨{x}ᶜ, fun ⟨z, hzc, hz⟩ => False.elim (hzc hz), hy⟩

/-- Every subset of a discrete cover space is cover-open. -/
@[simp]
theorem DiscreteCover.isCoverOpen_iff {X : Type u} {U : Set (DiscreteCover X)} :
    IsCoverOpen U ↔ True := by simp [IsCoverOpen]

/-- The topology induced by the discrete cover space on `X` is Mathlib's discrete topology `⊥`. -/
theorem CoverSpace.toTopologicalSpace_discrete (X : Type u) :
    @CoverSpace.toTopologicalSpace X (CoverSpace.discrete X).toPrecoverSpace = ⊥ := by
  ext U; change @IsCoverOpen (DiscreteCover X) _ U ↔ @IsOpen X ⊥ U
  have _ : @DiscreteTopology X ⊥ := discreteTopology_bot X
  rw [@DiscreteCover.isCoverOpen_iff X U]
  exact ⟨fun _ => @isOpen_discrete X ⊥ ‹_› U, fun _ => trivial⟩

instance (X : Type u) : DiscreteTopology (CoverTop (DiscreteCover X)) :=
  @DiscreteTopology.mk (CoverTop (DiscreteCover X)) _
    (CoverSpace.toTopologicalSpace_discrete X)

/-- In $T(X)$ for a regular topological space `X`, cover neighborhoods coincide with topological
neighborhoods. -/
theorem isCoverNhds_ofTop_iff_mem_nhds {X : Type u} [TopologicalSpace X] [RegularSpace X]
    {x : X} {U : Set X} :
    @IsCoverNhds X (PrecoverSpace.ofTop X) x U ↔ U ∈ 𝓝 x := by
  change @CoverRatherBelow X (PrecoverSpace.ofTop X) {x} U ↔ U ∈ 𝓝 x
  rw [coverRatherBelow_ofTop_iff, topRatherBelow_iff_closure_subset_interior]; constructor
  · intro h; exact mem_interior_iff_mem_nhds.mp (h (subset_closure (mem_singleton x)))
  · intro hU; rw [← mem_interior_iff_mem_nhds] at hU
    obtain ⟨V, _, hxV, hVrb⟩ :=
      isTopRegular_iff.mp (isTopRegular_iff_regularSpace.mpr inferInstance)
        (interior U) isOpen_interior x hU
    have hVcl : closure V ⊆ interior U := by
      simpa only [interior_interior] using topRatherBelow_iff_closure_subset_interior.mp hVrb
    exact (closure_mono (singleton_subset_iff.mpr hxV)).trans hVcl

/-- Wrapper form of `isCoverNhds_ofTop_iff_mem_nhds` on `TopCover X`. -/
@[simp]
theorem TopCover.isCoverNhds_iff_mem_nhds {X : Type u} [t : TopologicalSpace X]
    [r : RegularSpace X] {x : TopCover X} {U : Set (TopCover X)} :
    IsCoverNhds x U ↔ U ∈ 𝓝 x := @isCoverNhds_ofTop_iff_mem_nhds X t r x U

/-- For a regular topological space `X`, the induced topology $S(T(X))$ coincides with the
original topology of `X`. -/
theorem CoverSpace.toTopologicalSpace_ofTop (X : Type u) [t : TopologicalSpace X]
    [RegularSpace X] :
    @CoverSpace.toTopologicalSpace X (CoverSpace.ofTop X).toPrecoverSpace = t := by
  ext U
  have h1 : @IsOpen X (@CoverSpace.toTopologicalSpace X (CoverSpace.ofTop X).toPrecoverSpace) U ↔
      @IsCoverOpen X (PrecoverSpace.ofTop X) U := Iff.rfl
  rw [h1, @isCoverOpen_def X (PrecoverSpace.ofTop X), @isOpen_iff_mem_nhds X t]
  exact forall₂_congr fun _ _ => isCoverNhds_ofTop_iff_mem_nhds

/-! ### Interior, neighborhood, regularity, and closure properties of $S(X)$ -/

/-- In a cover space `X`, the interior of `U` in $S(X)$ equals `{x | CoverRatherBelow {x} U}`. -/
theorem coverInterior_eq {X : Type u} [CoverSpace X] (U : Set X) :
    coverInterior U = {x : X | CoverRatherBelow {x} U} := by
  let t : TopologicalSpace X := CoverSpace.toTopologicalSpace X; ext x; constructor
  · intro hx; obtain ⟨V, hVU, hVo, hxV⟩ := (@mem_interior X t x U).mp hx; exact (hVo x hxV).mono hVU
  · intro hx; let U' : Set X := {y : X | CoverRatherBelow {y} U}
    have hU'sub : U' ⊆ U := fun y hy => IsCoverNhds.mem hy
    have hU'open : @IsOpen X t U' := by
      intro y hy; rw [isCoverNhds_iff]
      refine (isCoverNhds_iff.mp hy).ratherBelow.of_refines ?_
      rintro W' ⟨W, hW, hW'W⟩; refine ⟨W', fun hyW' z hzW' => ?_, Subset.rfl⟩
      exact hW'W.mono (singleton_subset_iff.mpr hzW') (hW (hW'W.subset hyW'))
    exact (@mem_interior X t x U).mpr ⟨U', hU'sub, hU'open, hx⟩

/-- Pointwise membership in `coverInterior U` is equivalent to `IsCoverNhds x U`. -/
@[simp]
theorem mem_coverInterior_iff {X : Type u} [CoverSpace X] {U : Set X} {x : X} :
    x ∈ coverInterior U ↔ IsCoverNhds x U := by rw [coverInterior_eq]; rfl

/-- If `V` is rather below `U` in a cover space, then `V ⊆ coverInterior U`. -/
theorem CoverRatherBelow.subset_coverInterior {X : Type u} [CoverSpace X] {V U : Set X}
    (h : CoverRatherBelow V U) : V ⊆ coverInterior U := by
  rw [coverInterior_eq]; intro x hxV; exact h.mono_left (singleton_subset_iff.mpr hxV)

/-- If `C` is a Cauchy cover of a cover space, then the collection of interiors of sets in `C` is
also a Cauchy cover. -/
theorem IsCauchyCover.coverInterior_image {X : Type u} [CoverSpace X] {C : Set (Set X)}
    (hC : IsCauchyCover C) : IsCauchyCover (coverInterior '' C) := by
  refine hC.ratherBelow.of_refines ?_
  rintro V ⟨U, hUC, hVU⟩
  exact ⟨coverInterior U, mem_image_of_mem coverInterior hUC, hVU.subset_coverInterior⟩

/-- In a cover space `X`, cover neighborhoods coincide with topological neighborhoods in $S(X)$. -/
theorem isCoverNhds_iff_mem_nhds {X : Type u} [CoverSpace X] {x : X} {U : Set X} :
    IsCoverNhds x U ↔ U ∈ @nhds X (CoverSpace.toTopologicalSpace X) x := by
  let t : TopologicalSpace X := CoverSpace.toTopologicalSpace X
  rw [← @mem_interior_iff_mem_nhds X t x U, ← coverInterior_def, mem_coverInterior_iff]

/-- Wrapper form of `isCoverNhds_iff_mem_nhds` on `CoverTop X`. -/
@[simp]
theorem CoverTop.mem_nhds_iff {X : Type u} [CoverSpace X] {x : CoverTop X}
    {U : Set (CoverTop X)} : U ∈ 𝓝 x ↔ IsCoverNhds x U := isCoverNhds_iff_mem_nhds.symm

/-- In a cover space `X`, cover limit points coincide with points in the topological closure in
$S(X)$. -/
theorem isCoverLimitPt_iff_mem_closure {X : Type u} [CoverSpace X] {U : Set X} {x : X} :
    IsCoverLimitPt U x ↔ x ∈ @closure X (CoverSpace.toTopologicalSpace X) U := by
  let t : TopologicalSpace X := CoverSpace.toTopologicalSpace X; rw [@mem_closure_iff_nhds X t]
  exact ⟨fun h V hV => h V (isCoverNhds_iff_mem_nhds.mpr hV),
    fun h V hV => h V (isCoverNhds_iff_mem_nhds.mp hV)⟩

/-- In a cover space `X`, `coverClosure U` equals the topological closure of `U` in $S(X)$. -/
theorem coverClosure_eq_closure {X : Type u} [CoverSpace X] (U : Set X) :
    coverClosure U = @closure X (CoverSpace.toTopologicalSpace X) U :=
  Set.ext fun _ => isCoverLimitPt_iff_mem_closure

/-- In a cover space `X`, `IsCoverClosed U` coincides with `@IsClosed X S(X) U`. -/
theorem isCoverClosed_iff_isClosed {X : Type u} [CoverSpace X] {U : Set X} :
    IsCoverClosed U ↔ @IsClosed X (CoverSpace.toTopologicalSpace X) U := by
  let t : TopologicalSpace X := CoverSpace.toTopologicalSpace X
  rw [isCoverClosed_def, ← @closure_subset_iff_isClosed X t]
  change (∀ x : X, IsCoverLimitPt U x → x ∈ U) ↔ _
  simp_rw [isCoverLimitPt_iff_mem_closure]; rfl

/-- In a cover space `X`, `IsCoverDense D` coincides with `@Dense X S(X) D`. -/
theorem isCoverDense_iff_dense {X : Type u} [CoverSpace X] {D : Set X} :
    IsCoverDense D ↔ @Dense X (CoverSpace.toTopologicalSpace X) D := by
  let t : TopologicalSpace X := CoverSpace.toTopologicalSpace X
  rw [isCoverDense_def, @dense_iff_closure_eq X t, Set.eq_univ_iff_forall]
  exact forall_congr' fun _ => isCoverLimitPt_iff_mem_closure

/-- Point interpolation for cover neighborhoods: if `U` is a cover neighborhood of `x`, there
exists a cover neighborhood `V` of `x` such that `CoverRatherBelow V U`. -/
theorem IsCoverNhds.exists_coverRatherBelow {X : Type u} [CoverSpace X] {x : X} {U : Set X}
    (hU : IsCoverNhds x U) : ∃ V : Set X, IsCoverNhds x V ∧ CoverRatherBelow V U := by
  have h2 : IsCauchyCover {V' : Set X | ∃ V : Set X,
      (∃ W : Set X, (x ∈ W → W ⊆ U) ∧ CoverRatherBelow V W) ∧ CoverRatherBelow V' V} :=
    (isCoverNhds_iff.mp hU).ratherBelow.ratherBelow
  obtain ⟨V', ⟨V, ⟨W, hWU, hVW⟩, hV'V⟩, hxV'⟩ := h2.exists_mem x
  exact ⟨V, hV'V.mono_left (singleton_subset_iff.mpr hxV'),
    hVW.mono_right (hWU (hVW.subset (hV'V.subset hxV')))⟩

/-- If `V` is rather below `U` in a cover space `X`, then `V` is topologically rather below `U` in
$S(X)$. -/
theorem CoverRatherBelow.topRatherBelow {X : Type u} [CoverSpace X] {V U : Set X}
    (h : CoverRatherBelow V U) :
    @TopRatherBelow X (CoverSpace.toTopologicalSpace X) V U := by
  let t : TopologicalSpace X := CoverSpace.toTopologicalSpace X
  rw [@topRatherBelow_iff X t]; intro x
  obtain ⟨O, ⟨W, hW, rfl⟩, hxO⟩ := h.coverInterior_image.exists_mem x
  have hsub : coverInterior W ⊆ W := @interior_subset X t W
  refine ⟨coverInterior W, ⟨@isOpen_interior X t W, fun hover => ?_⟩, hxO⟩
  exact hsub.trans (hW (hover.mono_left hsub))

/-- For every cover space `X`, the induced topological space $S(X)$ satisfies `IsTopRegular`. -/
theorem isTopRegular_coverTop (X : Type u) [CoverSpace X] : IsTopRegular (CoverTop X) := by
  rw [isTopRegular_iff]; intro U hUo x hxU
  obtain ⟨V, hVx, hVU⟩ := (hUo x hxU).exists_coverRatherBelow
  refine ⟨coverInterior V, @isOpen_interior (CoverTop X) _ V, mem_coverInterior_iff.mpr hVx, ?_⟩
  exact TopRatherBelow.mono (X := CoverTop X) (@interior_subset (CoverTop X) _ V)
    hVU.topRatherBelow Subset.rfl

/-- For every cover space `X`, the induced topological space $S(X)$ (`CoverTop X`) is regular. -/
instance (X : Type u) [CoverSpace X] : RegularSpace (CoverTop X) :=
  isTopRegular_iff_regularSpace.mp (isTopRegular_coverTop X)

/-- If `V` is rather below `U` in a cover space `X`, then `coverClosure V` is rather below
`coverInterior U`. -/
theorem CoverRatherBelow.coverClosure_coverInterior {X : Type u} [CoverSpace X] {V U : Set X}
    (h : CoverRatherBelow V U) : CoverRatherBelow (coverClosure V) (coverInterior U) := by
  let t : TopologicalSpace X := CoverSpace.toTopologicalSpace X
  refine h.ratherBelow.coverInterior_image.of_refines ?_
  rintro O ⟨W', ⟨W, hWimp, hW'W⟩, rfl⟩
  refine ⟨coverInterior W', fun hover => ?_, Subset.rfl⟩
  obtain ⟨x, hxO, hxlim⟩ := hover
  obtain ⟨y, hyO, hyV⟩ := hxlim (coverInterior W') ((@isOpen_interior X t W') x hxO)
  have hWU : W ⊆ U := hWimp ⟨y, hW'W.subset (@interior_subset X t W' y hyO), hyV⟩
  exact (@interior_subset X t W').trans ((hW'W.mono_right hWU).subset_coverInterior)

/-- If `V` is rather below `U` in a cover space `X`, then `U` is a cover neighborhood of every
cover limit point of `V`. -/
theorem CoverRatherBelow.isCoverNhds_of_isCoverLimitPt {X : Type u} [CoverSpace X] {V U : Set X}
    (h : CoverRatherBelow V U) {x : X} (hx : IsCoverLimitPt V x) : IsCoverNhds x U :=
  mem_coverInterior_iff.mp (h.coverClosure_coverInterior.subset hx)

/-- If `V` is rather below `U` in a cover space `X`, then `coverClosure V ⊆ U`. -/
theorem CoverRatherBelow.coverClosure_subset {X : Type u} [CoverSpace X] {V U : Set X}
    (h : CoverRatherBelow V U) : coverClosure V ⊆ U :=
  fun _ hx => (h.isCoverNhds_of_isCoverLimitPt hx).mem

/-! ### Uniform cover structures, subbases, bases, and metric cover spaces -/

/-- Cover-theoretic presentation of a uniform structure on `X`, consisting of uniform covers closed
under `{Set.univ}`, refinement, pairwise intersection, and star-refinement. -/
@[ext]
structure UniformCoverStructure (X : Type u) where
  /-- The collection of uniform covers of `X`. -/
  uniformCovers : Set (Set (Set X))
  /-- Every uniform cover is a set cover of `X`. -/
  isSetCover_of_mem : ∀ ⦃C : Set (Set X)⦄, C ∈ uniformCovers → IsSetCover C
  /-- The trivial cover `{Set.univ}` is a uniform cover. -/
  univ_singleton_mem : ({Set.univ} : Set (Set X)) ∈ uniformCovers
  /-- Any collection refined by a uniform cover is a uniform cover. -/
  mem_of_refines : ∀ ⦃C D : Set (Set X)⦄, C ∈ uniformCovers → Refines C D → D ∈ uniformCovers
  /-- Pairwise intersections of two uniform covers form a uniform cover. -/
  inter_mem_of_mem : ∀ ⦃C D : Set (Set X)⦄, C ∈ uniformCovers → D ∈ uniformCovers →
    {W : Set X | ∃ U ∈ C, ∃ V ∈ D, W = U ∩ V} ∈ uniformCovers
  /-- Star-refinement axiom: every uniform cover `C` admits a uniform cover `D` such that for each
  `V ∈ D`, the star of `V` in `D` is contained in some member `U ∈ C`. -/
  exists_star_refinement : ∀ ⦃C : Set (Set X)⦄, C ∈ uniformCovers →
    ∃ D ∈ uniformCovers, ∀ V ∈ D, ∃ U ∈ C, ∀ W ∈ D, SetsOverlap W V → W ⊆ U

instance (X : Type u) : SetLike (UniformCoverStructure X) (Set (Set X)) where
  coe := UniformCoverStructure.uniformCovers
  coe_injective _ _ := UniformCoverStructure.ext

/-- Membership unfolding for `UniformCoverStructure`. -/
@[simp]
theorem UniformCoverStructure.mem_iff {X : Type u} {U : UniformCoverStructure X}
    {C : Set (Set X)} : C ∈ U ↔ C ∈ U.uniformCovers := Iff.rfl

/-- Canonical `UniformCoverStructure` induced by a Mathlib `UniformSpace X`: a cover is uniform if
it is refined by `{y | (x, y) ∈ s}` as `x` ranges over `X`, for some entourage `s ∈ 𝓤 X`. -/
def UniformCoverStructure.ofUniformSpace (X : Type u) [UniformSpace X] :
    UniformCoverStructure X where
  uniformCovers := {C : Set (Set X) |
    ∃ s ∈ 𝓤 X, Refines (Set.range fun x : X => {y : X | (x, y) ∈ s}) C}
  isSetCover_of_mem C := by
    rintro ⟨s, hs, href⟩
    refine (isSetCover_iff.mpr fun x => ?_).of_refines href
    exact ⟨{y : X | (x, y) ∈ s}, mem_range_self x, refl_mem_uniformity hs⟩
  univ_singleton_mem := ⟨Set.univ, univ_mem, refines_singleton_univ _⟩
  mem_of_refines _ _ := fun ⟨s, hs, hCD⟩ hDE => ⟨s, hs, hCD.trans hDE⟩
  inter_mem_of_mem C D := by
    rintro ⟨s, hs, hsC⟩ ⟨t, ht, htD⟩
    refine ⟨s ∩ t, inter_mem hs ht, ?_⟩
    rintro _ ⟨x, rfl⟩
    obtain ⟨U, hU, hUs⟩ := hsC (mem_range_self x)
    obtain ⟨V, hV, hVt⟩ := htD (mem_range_self x)
    exact ⟨U ∩ V, ⟨U, hU, V, hV, rfl⟩,
      subset_inter (fun _ hy => hUs hy.1) (fun _ hy => hVt hy.2)⟩
  exists_star_refinement C := by
    rintro ⟨s, hs, hsC⟩
    obtain ⟨t, ht, htsymm, htt⟩ := comp_comp_symm_mem_uniformity_sets hs
    let D : Set (Set X) := Set.range fun x : X => {y : X | (x, y) ∈ t}
    refine ⟨D, ⟨t, ht, Refines.refl D⟩, ?_⟩
    rintro _ ⟨x, rfl⟩
    obtain ⟨U, hU, hUs⟩ := hsC (mem_range_self x)
    refine ⟨U, hU, ?_⟩
    rintro _ ⟨z, rfl⟩ ⟨w, hzw, hxw⟩ y hzy
    exact hUs (htt ⟨z, ⟨w, hxw, htsymm.symm z w hzw⟩, hzy⟩)

/-- Canonical `UniformCoverStructure` induced by a `PseudoMetricSpace X`: a cover is uniform if it
is refined by open `ε`-balls `{Metric.ball x ε | x : X}` for some `ε > 0`. -/
def UniformCoverStructure.ofPseudoMetricSpace (X : Type u) [PseudoMetricSpace X] :
    UniformCoverStructure X where
  uniformCovers := {C : Set (Set X) |
    ∃ ε > (0 : ℝ), Refines (Set.range fun x : X => Metric.ball x ε) C}
  isSetCover_of_mem C := by
    rintro ⟨ε, hε, href⟩
    refine (isSetCover_iff.mpr fun x => ?_).of_refines href
    exact ⟨Metric.ball x ε, mem_range_self x, Metric.mem_ball_self hε⟩
  univ_singleton_mem := ⟨1, zero_lt_one, refines_singleton_univ _⟩
  mem_of_refines _ _ := fun ⟨ε, hε, hCD⟩ hDE => ⟨ε, hε, hCD.trans hDE⟩
  inter_mem_of_mem C D := by
    rintro ⟨ε₁, hε₁, hC⟩ ⟨ε₂, hε₂, hD⟩
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, ?_⟩
    rintro _ ⟨x, rfl⟩
    obtain ⟨U, hU, hUsub⟩ := hC (mem_range_self x)
    obtain ⟨V, hV, hVsub⟩ := hD (mem_range_self x)
    exact ⟨U ∩ V, ⟨U, hU, V, hV, rfl⟩, subset_inter
      ((Metric.ball_subset_ball (min_le_left _ _)).trans hUsub)
      ((Metric.ball_subset_ball (min_le_right _ _)).trans hVsub)⟩
  exists_star_refinement C := by
    rintro ⟨ε, hε, hC⟩
    let D : Set (Set X) := Set.range fun x : X => Metric.ball x (ε / 3)
    refine ⟨D, ⟨ε / 3, by linarith, Refines.refl D⟩, ?_⟩
    rintro _ ⟨x, rfl⟩
    obtain ⟨U, hU, hUsub⟩ := hC (mem_range_self x)
    refine ⟨U, hU, ?_⟩
    rintro _ ⟨z, rfl⟩ ⟨w, hzw, hxw⟩ y hzy
    apply hUsub
    rw [Metric.mem_ball] at hzw hxw hzy ⊢
    calc dist y x ≤ dist y z + dist z w + dist w x := dist_triangle4 y z w x
      _ = dist y z + dist w z + dist w x := by rw [dist_comm z w]
      _ < ε / 3 + ε / 3 + ε / 3 := by linarith
      _ = ε := by ring

/-- On any `PseudoMetricSpace`, `UniformCoverStructure.ofPseudoMetricSpace` coincides with
`UniformCoverStructure.ofUniformSpace`. -/
theorem UniformCoverStructure.ofPseudoMetricSpace_eq_ofUniformSpace (X : Type u)
    [PseudoMetricSpace X] :
    UniformCoverStructure.ofPseudoMetricSpace X = UniformCoverStructure.ofUniformSpace X := by
  ext C
  change (∃ ε > (0 : ℝ), Refines (Set.range fun x : X => Metric.ball x ε) C) ↔
    ∃ s ∈ 𝓤 X, Refines (Set.range fun x : X => {y : X | (x, y) ∈ s}) C
  constructor
  · rintro ⟨ε, hε, hC⟩
    refine ⟨{p : X × X | dist p.1 p.2 < ε}, Metric.dist_mem_uniformity hε, ?_⟩
    rintro _ ⟨x, rfl⟩
    obtain ⟨U, hU, hUsub⟩ := hC (mem_range_self x)
    refine ⟨U, hU, fun y hy => hUsub ?_⟩
    simpa [Metric.mem_ball, dist_comm] using hy
  · rintro ⟨s, hs, hC⟩
    obtain ⟨ε, hε, hεs⟩ := Metric.mem_uniformity_dist.mp hs
    refine ⟨ε, hε, ?_⟩
    rintro _ ⟨x, rfl⟩
    obtain ⟨U, hU, hUsub⟩ := hC (mem_range_self x)
    refine ⟨U, hU, fun y hy => hUsub (hεs ?_)⟩
    simpa [Metric.mem_ball, dist_comm] using hy

/-- A collection `B` of collections of subsets of `X` is a subbase for a precover structure if
every member of `B` is a cover of `X`. -/
def IsPrecoverSubbase {X : Type u} (B : Set (Set (Set X))) : Prop :=
  ∀ ⦃C : Set (Set X)⦄, C ∈ B → IsSetCover C

theorem isPrecoverSubbase_def {X : Type u} (B : Set (Set (Set X))) :
    IsPrecoverSubbase B = (∀ ⦃C : Set (Set X)⦄, C ∈ B → IsSetCover C) := rfl

/-- Inductive closure of a collection `B` of covers under the precover axioms `(CT)`, `(CE)`, and
`(CG)`. -/
inductive PrecoverClosure {X : Type u} (B : Set (Set (Set X))) : Set (Set X) → Prop
  /-- Every generator in `B` belongs to the closure. -/
  | of_mem ⦃C : Set (Set X)⦄ : C ∈ B → PrecoverClosure B C
  /-- The trivial cover `{Set.univ}` belongs to the closure. -/
  | univ_singleton : PrecoverClosure B {Set.univ}
  /-- The closure is upward-closed under cover refinement. -/
  | of_refines ⦃C D : Set (Set X)⦄ : PrecoverClosure B C → Refines C D → PrecoverClosure B D
  /-- The closure is closed under dependent pairwise intersections. -/
  | inter ⦃C : Set (Set X)⦄ (D : Set X → Set (Set X)) :
      PrecoverClosure B C → (∀ U ∈ C, PrecoverClosure B (D U)) →
      PrecoverClosure B {W : Set X | ∃ U ∈ C, ∃ V ∈ D U, W = U ∩ V}

/-- The set $\overline{B}$ of covers generated from `B` under `(CT)`, `(CE)`, and `(CG)`. -/
def precoverClosure {X : Type u} (B : Set (Set (Set X))) : Set (Set (Set X)) :=
  {C : Set (Set X) | PrecoverClosure B C}

theorem precoverClosure_def {X : Type u} (B : Set (Set (Set X))) :
    precoverClosure B = {C : Set (Set X) | PrecoverClosure B C} := rfl

/-- Membership in `precoverClosure B` is equivalent to `PrecoverClosure B`. -/
@[simp, grind =]
theorem mem_precoverClosure_iff {X : Type u} {B : Set (Set (Set X))} {C : Set (Set X)} :
    C ∈ precoverClosure B ↔ PrecoverClosure B C := Iff.rfl

/-- Every subbase is contained in its `precoverClosure`. -/
theorem subset_precoverClosure {X : Type u} (B : Set (Set (Set X))) :
    B ⊆ precoverClosure B := fun _ h => PrecoverClosure.of_mem h

/-- If a filter `F` on `X` meets every cover in `B`, then `F` meets every cover in
`precoverClosure B`. -/
theorem precoverClosure_filter_nonempty {X : Type u} {B : Set (Set (Set X))} {F : Filter X}
    (hF : ∀ C ∈ B, (F.sets ∩ C).Nonempty) :
    ∀ C ∈ precoverClosure B, (F.sets ∩ C).Nonempty := by
  intro C hC
  induction hC with
  | of_mem hCB => exact hF _ hCB
  | univ_singleton => exact ⟨Set.univ, univ_mem, rfl⟩
  | of_refines _ hCD ih =>
    obtain ⟨U, hUF, hUC⟩ := ih
    obtain ⟨V, hVD, hUV⟩ := hCD hUC
    exact ⟨V, mem_of_superset hUF hUV, hVD⟩
  | inter D _ _ ihC ihD =>
    obtain ⟨U, hUF, hUC⟩ := ihC
    obtain ⟨V, hVF, hVD⟩ := ihD U hUC
    exact ⟨U ∩ V, inter_mem hUF hVF, ⟨U, hUC, V, hVD, rfl⟩⟩

/-- Every member of `precoverClosure B` is a cover of `X` whenever `B` is a precover subbase. -/
theorem IsPrecoverSubbase.isSetCover_of_mem_precoverClosure {X : Type u}
    {B : Set (Set (Set X))} (hB : IsPrecoverSubbase B) {C : Set (Set X)}
    (hC : C ∈ precoverClosure B) : IsSetCover C := by
  rw [isSetCover_iff]
  intro x
  have hpur : ∀ D ∈ B, ((pure x : Filter X).sets ∩ D).Nonempty := by
    intro D hD
    obtain ⟨U, hUD, hxU⟩ := mem_sUnion_of_isSetCover (hB hD) x
    exact ⟨U, hxU, hUD⟩
  obtain ⟨U, hxU, hUC⟩ := precoverClosure_filter_nonempty hpur C hC
  exact ⟨U, hUC, hxU⟩

/-- Minimal precover space structure generated by a precover subbase `B`. -/
@[instance_reducible]
def PrecoverSpace.ofSubbase {X : Type u} (B : Set (Set (Set X))) (hB : IsPrecoverSubbase B) :
    PrecoverSpace X where
  cauchyCovers := precoverClosure B
  isSetCover_of_mem _ hC := hB.isSetCover_of_mem_precoverClosure hC
  univ_singleton_mem := PrecoverClosure.univ_singleton
  mem_of_refines _ _ hC hCD := PrecoverClosure.of_refines hC hCD
  inter_mem := PrecoverClosure.inter

/-- Minimality of `PrecoverSpace.ofSubbase`: any precover space containing `B` contains
`precoverClosure B`. -/
theorem precoverClosure_subset_cauchyCovers {X : Type u} (inst : PrecoverSpace X)
    {B : Set (Set (Set X))} (hB : B ⊆ inst.cauchyCovers) :
    precoverClosure B ⊆ inst.cauchyCovers := by
  intro C hC
  induction hC with
  | of_mem hCB => exact hB hCB
  | univ_singleton => exact inst.univ_singleton_mem
  | of_refines _ hCD ih => exact inst.mem_of_refines ih hCD
  | inter D _ _ ihC ihD => exact inst.inter_mem D ihC ihD

/-- Extension of regularity from a subbase `B` to `precoverClosure B` for any binary relation `r`
on subsets satisfying `r Set.univ Set.univ`, right upward-closure, and intersection stability. -/
theorem precoverClosure_regular_of_subbase {X : Type u} {B : Set (Set (Set X))}
    {r : Set X → Set X → Prop}
    (huniv : r Set.univ Set.univ)
    (hmono_right : ∀ ⦃W V U : Set X⦄, r W V → V ⊆ U → r W U)
    (hinter : ∀ ⦃V V' U U' : Set X⦄, r V U → r V' U' → r (V ∩ V') (U ∩ U'))
    (hB : ∀ C ∈ B, {V : Set X | ∃ U ∈ C, r V U} ∈ precoverClosure B) :
    ∀ C ∈ precoverClosure B, {V : Set X | ∃ U ∈ C, r V U} ∈ precoverClosure B := by
  intro C hC
  induction hC with
  | of_mem hCB => exact hB _ hCB
  | univ_singleton =>
    refine PrecoverClosure.of_refines PrecoverClosure.univ_singleton ?_
    rintro _ rfl
    exact ⟨Set.univ, ⟨Set.univ, rfl, huniv⟩, Subset.rfl⟩
  | of_refines _ hCD ih =>
    refine PrecoverClosure.of_refines ih ?_
    rintro V ⟨U, hUC, hVU⟩
    obtain ⟨U', hU'D, hUU'⟩ := hCD hUC
    exact ⟨V, ⟨U', hU'D, hmono_right hVU hUU'⟩, Subset.rfl⟩
  | @inter D E hD _ ihD ihE =>
    let D' : Set (Set X) := {U' : Set X | ∃ U ∈ D, r U' U}
    let E' : Set X → Set (Set X) := fun U' =>
      {V' : Set X | ∃ U ∈ D, ∃ V ∈ E U, r V' V ∧ r U' U}
    have hE' : ∀ U' ∈ D', E' U' ∈ precoverClosure B := by
      rintro U' ⟨U, hUD, hU'U⟩
      refine PrecoverClosure.of_refines (ihE U hUD) ?_
      rintro V' ⟨V, hVE, hV'V⟩
      exact ⟨V', ⟨U, hUD, V, hVE, hV'V, hU'U⟩, Subset.rfl⟩
    refine PrecoverClosure.of_refines (PrecoverClosure.inter E' ihD hE') ?_
    rintro _ ⟨U', _, V', ⟨U, hUD, V, hVE, hV'V, hU'U⟩, rfl⟩
    exact ⟨U' ∩ V', ⟨U ∩ V, ⟨U, hUD, V, hVE, rfl⟩, hinter hU'U hV'V⟩, Subset.rfl⟩

/-- A base for a precover space structure on `X` is a collection of covers containing `{Set.univ}`
and closed under cover refinement and pairwise intersections. -/
@[ext]
structure PrecoverBase (X : Type u) where
  /-- The underlying family of basic covers. -/
  covers : Set (Set (Set X))
  /-- Every cover in the base is a set cover of `X`. -/
  isSetCover_of_mem : ∀ ⦃C : Set (Set X)⦄, C ∈ covers → IsSetCover C
  /-- `(BT)` The trivial cover `{Set.univ}` belongs to the base. -/
  univ_singleton_mem : ({Set.univ} : Set (Set X)) ∈ covers
  /-- `(BE)` The base is closed under cover refinement. -/
  mem_of_refines : ∀ ⦃C D : Set (Set X)⦄, C ∈ covers → Refines C D → D ∈ covers
  /-- `(BI)` The base is closed under pairwise intersections of covers. -/
  inter_mem_of_mem : ∀ ⦃C D : Set (Set X)⦄, C ∈ covers → D ∈ covers →
    {W : Set X | ∃ U ∈ C, ∃ V ∈ D, W = U ∩ V} ∈ covers

instance (X : Type u) : SetLike (PrecoverBase X) (Set (Set X)) where
  coe := PrecoverBase.covers
  coe_injective _ _ := PrecoverBase.ext

/-- Membership unfolding for `PrecoverBase`. -/
@[simp]
theorem PrecoverBase.mem_iff {X : Type u} {B : PrecoverBase X} {C : Set (Set X)} :
    C ∈ B ↔ C ∈ B.covers := Iff.rfl

/-- Every `PrecoverBase` is a precover subbase. -/
theorem PrecoverBase.isPrecoverSubbase {X : Type u} (B : PrecoverBase X) :
    IsPrecoverSubbase (B : Set (Set (Set X))) := B.isSetCover_of_mem

/-- The `B`-rather-below relation $V \prec_B U$, asserting `{W | SetsOverlap W V → W ⊆ U} ∈ B`. -/
def PrecoverBase.RatherBelow {X : Type u} (B : PrecoverBase X) (V U : Set X) : Prop :=
  {W : Set X | SetsOverlap W V → W ⊆ U} ∈ B

theorem PrecoverBase.ratherBelow_def {X : Type u} (B : PrecoverBase X) (V U : Set X) :
    B.RatherBelow V U = ({W : Set X | SetsOverlap W V → W ⊆ U} ∈ B) := rfl

/-- `Set.univ` is `B`-rather-below `Set.univ`. -/
theorem PrecoverBase.RatherBelow.univ {X : Type u} (B : PrecoverBase X) :
    B.RatherBelow Set.univ Set.univ := by
  refine B.mem_of_refines B.univ_singleton_mem ?_
  rintro _ rfl
  exact ⟨Set.univ, fun _ => subset_univ _, Subset.rfl⟩

/-- `PrecoverBase.RatherBelow` is monotone under shrinking on the left and enlarging on the
right. -/
theorem PrecoverBase.RatherBelow.mono {X : Type u} {B : PrecoverBase X} {V' V U U' : Set X}
    (hV : V' ⊆ V) (h : B.RatherBelow V U) (hU : U ⊆ U') : B.RatherBelow V' U' :=
  B.mem_of_refines h fun W hW => ⟨W, fun hover => (hW (hover.mono_right hV)).trans hU, Subset.rfl⟩

/-- `PrecoverBase.RatherBelow` is closed under pairwise intersections. -/
theorem PrecoverBase.RatherBelow.inter {X : Type u} {B : PrecoverBase X} {V V' U U' : Set X}
    (h : B.RatherBelow V U) (h' : B.RatherBelow V' U') :
    B.RatherBelow (V ∩ V') (U ∩ U') := by
  refine B.mem_of_refines (B.inter_mem_of_mem h h') ?_
  rintro _ ⟨W, hW, W', hW', rfl⟩
  refine ⟨W ∩ W', fun hover => ?_, Subset.rfl⟩
  obtain ⟨x, ⟨hxW, hxW'⟩, hxV, hxV'⟩ := hover
  exact subset_inter
    (inter_subset_left.trans (hW ⟨x, hxW, hxV⟩))
    (inter_subset_right.trans (hW' ⟨x, hxW', hxV'⟩))

/-- Every `B`-rather-below pair is cover-rather-below in `PrecoverSpace.ofSubbase B`. -/
theorem PrecoverBase.RatherBelow.coverRatherBelow {X : Type u} {B : PrecoverBase X}
    {V U : Set X} (h : B.RatherBelow V U) :
    @CoverRatherBelow X (PrecoverSpace.ofSubbase B B.isPrecoverSubbase) V U :=
  PrecoverClosure.of_mem h

/-- A `PrecoverBase` is regular (`(BR)`) if every basic cover is refined in `precoverClosure B` by
`B`-rather-below shrinkings. -/
def PrecoverBase.IsRegular {X : Type u} (B : PrecoverBase X) : Prop :=
  ∀ ⦃C : Set (Set X)⦄, C ∈ B →
    {V : Set X | ∃ U ∈ C, B.RatherBelow V U} ∈ precoverClosure (B : Set (Set (Set X)))

theorem PrecoverBase.isRegular_def {X : Type u} (B : PrecoverBase X) :
    B.IsRegular = ∀ ⦃C : Set (Set X)⦄, C ∈ B →
      {V : Set X | ∃ U ∈ C, B.RatherBelow V U} ∈ precoverClosure (B : Set (Set (Set X))) := rfl

/-- Strong regularity of the precover space generated by a regular `PrecoverBase`: for every cover
`C ∈ precoverClosure B`, the `B`-rather-below shrinkings of `C` also lie in `precoverClosure B`. -/
theorem PrecoverBase.IsRegular.ratherBelow_mem_precoverClosure {X : Type u} {B : PrecoverBase X}
    (hB : B.IsRegular) {C : Set (Set X)} (hC : C ∈ precoverClosure (B : Set (Set (Set X)))) :
    {V : Set X | ∃ U ∈ C, B.RatherBelow V U} ∈ precoverClosure (B : Set (Set (Set X))) :=
  precoverClosure_regular_of_subbase (PrecoverBase.RatherBelow.univ B)
    (fun _ _ _ hWV hVU => hWV.mono Subset.rfl hVU)
    (fun _ _ _ _ => PrecoverBase.RatherBelow.inter)
    (fun _ hCB => hB hCB) C hC

/-- The `CoverSpace` generated by a regular `PrecoverBase`. -/
@[instance_reducible]
def PrecoverBase.toCoverSpace {X : Type u} (B : PrecoverBase X) (hB : B.IsRegular) :
    CoverSpace X where
  __ := PrecoverSpace.ofSubbase B B.isPrecoverSubbase
  ratherBelow_mem _ hC := by
    refine PrecoverClosure.of_refines (hB.ratherBelow_mem_precoverClosure hC) ?_
    rintro V ⟨U, hUC, hVU⟩
    exact ⟨V, ⟨U, hUC, hVU.coverRatherBelow⟩, Subset.rfl⟩

/-- The collection of all Cauchy covers of a cover space `X` forms a `PrecoverBase`. -/
def CoverSpace.toPrecoverBase (X : Type u) [CoverSpace X] : PrecoverBase X where
  covers := PrecoverSpace.cauchyCovers
  isSetCover_of_mem _ := IsCauchyCover.isSetCover
  univ_singleton_mem := isCauchyCover_singleton_univ X
  mem_of_refines _ _ := IsCauchyCover.of_refines
  inter_mem_of_mem _ _ := IsCauchyCover.inter

/-- The `precoverClosure` of `CoverSpace.toPrecoverBase X` equals `PrecoverSpace.cauchyCovers`. -/
@[simp]
theorem CoverSpace.precoverClosure_toPrecoverBase (X : Type u) [inst : CoverSpace X] :
    precoverClosure (CoverSpace.toPrecoverBase X : Set (Set (Set X))) = inst.cauchyCovers :=
  Subset.antisymm
    (precoverClosure_subset_cauchyCovers inst.toPrecoverSpace Subset.rfl)
    (subset_precoverClosure _)

/-- The `PrecoverBase` of all Cauchy covers of a cover space is regular. -/
theorem CoverSpace.isRegular_toPrecoverBase (X : Type u) [CoverSpace X] :
    (CoverSpace.toPrecoverBase X).IsRegular :=
  fun _ hC => PrecoverClosure.of_mem (IsCauchyCover.ratherBelow hC)

/-- Every `UniformCoverStructure` defines a `PrecoverBase`. -/
def UniformCoverStructure.toPrecoverBase {X : Type u} (U : UniformCoverStructure X) :
    PrecoverBase X where
  covers := U.uniformCovers
  isSetCover_of_mem := U.isSetCover_of_mem
  univ_singleton_mem := U.univ_singleton_mem
  mem_of_refines := U.mem_of_refines
  inter_mem_of_mem := U.inter_mem_of_mem

/-- The `PrecoverBase` of uniform covers of a `UniformCoverStructure` is regular (`(BR)` follows
from `(UU)`). -/
theorem UniformCoverStructure.isRegular_toPrecoverBase {X : Type u}
    (U : UniformCoverStructure X) : U.toPrecoverBase.IsRegular := by
  intro C hC
  obtain ⟨D, hDU, hstar⟩ := U.exists_star_refinement hC
  refine PrecoverClosure.of_refines (PrecoverClosure.of_mem hDU) ?_
  intro V hVD
  obtain ⟨U₀, hU₀C, hVU₀⟩ := hstar V hVD
  refine ⟨V, ⟨U₀, hU₀C, ?_⟩, Subset.rfl⟩
  exact U.mem_of_refines hDU fun W hWD => ⟨W, hVU₀ W hWD, Subset.rfl⟩

/-- The `CoverSpace` generated by a `UniformCoverStructure`. -/
@[instance_reducible]
def UniformCoverStructure.toCoverSpace {X : Type u} (U : UniformCoverStructure X) :
    CoverSpace X :=
  U.toPrecoverBase.toCoverSpace U.isRegular_toPrecoverBase

/-- Canonical `CoverSpace` structure induced by a `UniformSpace X`. -/
@[instance_reducible]
def CoverSpace.ofUniformSpace (X : Type u) [UniformSpace X] : CoverSpace X :=
  (UniformCoverStructure.ofUniformSpace X).toCoverSpace

/-- Type wrapper equipping a `UniformSpace X` with its canonical uniform cover space structure. -/
def UniformCover (X : Type u) : Type u := X

/-- Equivalence between `X` and `UniformCover X`. -/
def UniformCover.of (X : Type u) : X ≃ UniformCover X := Equiv.refl X

instance (X : Type u) [u : UniformSpace X] : UniformSpace (UniformCover X) := u

instance (X : Type u) [u : UniformSpace X] : CoverSpace (UniformCover X) :=
  @CoverSpace.ofUniformSpace X u

/-- Canonical `CoverSpace` structure induced by a `PseudoMetricSpace X`. -/
@[instance_reducible]
def CoverSpace.ofPseudoMetric (X : Type u) [PseudoMetricSpace X] : CoverSpace X :=
  (UniformCoverStructure.ofPseudoMetricSpace X).toCoverSpace

/-- On any `PseudoMetricSpace`, `CoverSpace.ofPseudoMetric` coincides with
`CoverSpace.ofUniformSpace`. -/
theorem CoverSpace.ofPseudoMetric_eq_ofUniformSpace (X : Type u) [PseudoMetricSpace X] :
    CoverSpace.ofPseudoMetric X = CoverSpace.ofUniformSpace X := by
  apply CoverSpace.ext
  change precoverClosure (UniformCoverStructure.ofPseudoMetricSpace X).uniformCovers =
    precoverClosure (UniformCoverStructure.ofUniformSpace X).uniformCovers
  rw [UniformCoverStructure.ofPseudoMetricSpace_eq_ofUniformSpace]

/-- Type wrapper equipping a (pseudo)metric space `X` with its canonical metric cover space
structure. -/
def MetricCover (X : Type u) : Type u := X

/-- Equivalence between `X` and `MetricCover X`. -/
def MetricCover.of (X : Type u) : X ≃ MetricCover X := Equiv.refl X

instance (X : Type u) [m : PseudoMetricSpace X] : PseudoMetricSpace (MetricCover X) := m

instance (X : Type u) [m : MetricSpace X] : MetricSpace (MetricCover X) := m

instance (X : Type u) [m : PseudoMetricSpace X] : CoverSpace (MetricCover X) :=
  @CoverSpace.ofPseudoMetric X m

/-- Every Cauchy cover in `CoverSpace.ofUniformSpace X` contains a uniform neighborhood of each
point. -/
theorem UniformSpace.exists_mem_nhds_of_isCauchyCover {X : Type u} [UniformSpace X]
    {C : Set (Set X)} (hC : @IsCauchyCover X (CoverSpace.ofUniformSpace X).toPrecoverSpace C)
    (x : X) : ∃ U ∈ C, U ∈ 𝓝 x := by
  have hbase : ∀ D ∈ (UniformCoverStructure.ofUniformSpace X).uniformCovers,
      ((𝓝 x).sets ∩ D).Nonempty := by
    rintro D ⟨s, hs, href⟩
    obtain ⟨U, hUD, hUs⟩ := href (mem_range_self x)
    have hnhds : {y : X | (x, y) ∈ s} ∈ 𝓝 x := by
      rw [nhds_eq_comap_uniformity]
      exact ⟨s, hs, Subset.rfl⟩
    exact ⟨U, mem_of_superset hnhds hUs, hUD⟩
  obtain ⟨U, hUnhds, hUC⟩ := precoverClosure_filter_nonempty hbase C hC
  exact ⟨U, hUC, hUnhds⟩

/-- The topology $S(X)$ induced by `CoverSpace.ofUniformSpace X` coincides with the uniform space
topology of `X`. -/
theorem CoverSpace.toTopologicalSpace_ofUniformSpace (X : Type u) [u : UniformSpace X] :
    @CoverSpace.toTopologicalSpace X (CoverSpace.ofUniformSpace X).toPrecoverSpace =
      u.toTopologicalSpace := by
  ext U
  let p := (CoverSpace.ofUniformSpace X).toPrecoverSpace
  have h1 : @IsOpen X (@CoverSpace.toTopologicalSpace X p) U ↔ @IsCoverOpen X p U := Iff.rfl
  rw [h1, @isCoverOpen_def X p, @isOpen_iff_mem_nhds X u.toTopologicalSpace]
  refine forall₂_congr fun x _ => ?_
  rw [@isCoverNhds_iff X p]
  constructor
  · intro hcov
    obtain ⟨W, hWU, hWnhds⟩ := UniformSpace.exists_mem_nhds_of_isCauchyCover hcov x
    exact mem_of_superset hWnhds (hWU (mem_of_mem_nhds hWnhds))
  · intro hUnhds
    rw [nhds_eq_comap_uniformity] at hUnhds
    obtain ⟨s, hs, hsU⟩ := hUnhds
    obtain ⟨t, ht, htsymm, htt⟩ := comp_symm_mem_uniformity_sets hs
    refine PrecoverClosure.of_mem ⟨t, ht, ?_⟩
    rintro _ ⟨z, rfl⟩
    refine ⟨{y : X | (z, y) ∈ t}, fun hzx y hzy => ?_, Subset.rfl⟩
    apply hsU
    change (x, y) ∈ s
    exact htt ⟨z, htsymm.symm z x hzx, hzy⟩

/-- The topology $S(X)$ induced by `CoverSpace.ofPseudoMetric X` coincides with the metric space
topology of `X`. -/
theorem CoverSpace.toTopologicalSpace_ofPseudoMetric (X : Type u) [m : PseudoMetricSpace X] :
    @CoverSpace.toTopologicalSpace X (CoverSpace.ofPseudoMetric X).toPrecoverSpace =
      m.toUniformSpace.toTopologicalSpace := by
  rw [CoverSpace.ofPseudoMetric_eq_ofUniformSpace, CoverSpace.toTopologicalSpace_ofUniformSpace]

/-- Canonical metric cover space structure on `ℚ`. -/
instance : CoverSpace ℚ := CoverSpace.ofPseudoMetric ℚ

/-- Canonical metric cover space structure on `ℝ`. -/
instance : CoverSpace ℝ := CoverSpace.ofPseudoMetric ℝ

/-- Canonical metric cover space structure on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable instance (n : ℕ) : CoverSpace (EuclideanSpace ℝ (Fin n)) :=
  CoverSpace.ofPseudoMetric (EuclideanSpace ℝ (Fin n))

end Papers.arxiv_2412_20835
