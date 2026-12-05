module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas H. R. de Souza, "Spaces where all
   bijections are morphisms", arXiv:2401.04381 (arXiv:2401.04381v1),
   https://arxiv.org/abs/2401.04381. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.MeasurableSpace.CountableCocountable
public import PaperLib.Topology.Cardinal.Tightness
public import Mathlib.SetTheory.Cardinal.Aleph
public import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal

import Mathlib.SetTheory.Cardinal.Regular

/-!
# Cocardinal Topological and Measurable Spaces: Definitions, Function Sets, and Cofinality Bounds

This module formalizes the foundational definitions, function-set carriers, shared cardinal and
set-bijection infrastructure, special cases, and admissibility / cofinality sharpness results for
Lucas H. R. de Souza, *"Spaces where all bijections are morphisms"* (`arXiv:2401.04381v1`), under
standard Lean axioms.

Given a type $X$, we formalize the endomorphism and automorphism carriers $\mathrm{bij}(X)$
(`bijSet`), $\mathrm{Map}(X, X)$ (`mapEndoSet`), $\mathrm{Homeo}(X)$ (`homeoSet`),
$\mathcal{C}(X, X)$ (`continuousEndoSet`), $\mathrm{Iso}(X)$ (`measurableIsoSet` via
`IsMeasurableIso`), and $\mathrm{Mor}(X, X)$ (`measurableEndoSet`). We then formalize co-$\kappa$
topologies (`IsCoCardinalTopology`, `coCardinalTopology`), cocardinal topological spaces
(`IsCocardinalTopologicalSpace`), $\kappa$-co-$\kappa$ $\sigma$-algebras
(`IsCoCardinalMeasurableSpace`, `coCardinalMeasurableSpace`), and cocardinal measurable spaces
(`IsCocardinalMeasurableSpace`), together with their identifications with the indiscrete, discrete,
cofinite, cocountable, and countable-cocountable structures and sharp cardinal / cofinality
obstructions.

## Main declarations

- `Papers.arxiv_2401_04381.bijSet`, `Papers.arxiv_2401_04381.mapEndoSet`,
  `Papers.arxiv_2401_04381.homeoSet`, `Papers.arxiv_2401_04381.continuousEndoSet`,
  `Papers.arxiv_2401_04381.IsMeasurableIso`, `Papers.arxiv_2401_04381.measurableIsoSet`,
  `Papers.arxiv_2401_04381.measurableEndoSet`: function-set carriers and measurable isomorphism
  predicate for endomorphisms and bijections on topological and measurable spaces.
- `Papers.arxiv_2401_04381.card_compl_eq_self_of_lt`,
  `Papers.arxiv_2401_04381.card_compl_eq_of_card_eq_of_lt`,
  `Papers.arxiv_2401_04381.exists_equiv_image_eq_of_card_eq_and_compl_card_eq`,
  `Papers.arxiv_2401_04381.exists_subset_card_eq_of_le`,
  `Papers.arxiv_2401_04381.exists_disjoint_union_eq_and_card_eq_of_aleph0_le`: shared cardinal
  complement identities, subset extraction, infinite-set halving, and set-stabilizing bijections.
- `Papers.arxiv_2401_04381.IsCoCardinalTopology`,
  `Papers.arxiv_2401_04381.IsCocardinalTopologicalSpace`,
  `Papers.arxiv_2401_04381.coCardinalTopology`,
  `Papers.arxiv_2401_04381.isCocardinalTopologicalSpace_iff_exists_eq_coCardinalTopology`:
  co-$\kappa$ topologies, cocardinal topological spaces, and equivalence with admissible parameters
  $\kappa = 1$ or $\aleph_0 \le \kappa$.
- `Papers.arxiv_2401_04381.coCardinalTopology_one_eq_top`,
  `Papers.arxiv_2401_04381.isCoCardinalTopology_one_iff_indiscreteTopology`,
  `Papers.arxiv_2401_04381.coCardinalTopology_eq_bot_of_card_lt`,
  `Papers.arxiv_2401_04381.discreteTopology_of_isCoCardinalTopology_of_card_lt`,
  `Papers.arxiv_2401_04381.isCoCardinalTopology_cofiniteTopology`,
  `Papers.arxiv_2401_04381.coCardinalTopology_succ_aleph0_eq_cocountableTopology`,
  `Papers.arxiv_2401_04381.not_inter_closed_coCardinalOpen_of_one_lt_lt_aleph0`: special cases of
  co-$\kappa$ topologies and failure of finite-intersection closure when $1 < \kappa < \aleph_0$
  and $\kappa < \#X$.
- `Papers.arxiv_2401_04381.IsCoCardinalMeasurableSpace`,
  `Papers.arxiv_2401_04381.IsCocardinalMeasurableSpace`,
  `Papers.arxiv_2401_04381.coCardinalMeasurableSpace`,
  `Papers.arxiv_2401_04381.isCocardinalMeasurableSpace_iff_exists_eq_coCardinalMeasurableSpace`:
  $\kappa$-co-$\kappa$ $\sigma$-algebras, cocardinal measurable spaces, and equivalence with
  admissible parameters $\kappa = 1$ or $\aleph_0 < \mathrm{cof}(\kappa)$.
- `Papers.arxiv_2401_04381.coCardinalMeasurableSpace_one_eq_bot`,
  `Papers.arxiv_2401_04381.isCoCardinalMeasurableSpace_one_iff_eq_bot`,
  `Papers.arxiv_2401_04381.coCardinalMeasurableSpace_eq_top_of_card_lt`,
  `Papers.arxiv_2401_04381.eq_top_of_isCoCardinalMeasurableSpace_of_card_lt`,
  `Papers.arxiv_2401_04381.coCardinalMeasurableSpace_succ_aleph0_eq_countableCocountable`,
  `Papers.arxiv_2401_04381.exists_not_iUnion_coCardinal_of_cof_le_aleph0`,
  `Papers.arxiv_2401_04381.exists_not_iUnion_coCardinal_aleph_omega`,
  `Papers.arxiv_2401_04381.not_isCoCardinalMeasurableSpace_aleph_omega`,
  `Papers.arxiv_2401_04381.not_isCoCardinalMeasurableSpace_of_one_lt_le_aleph0`: special cases of
  $\kappa$-co-$\kappa$ $\sigma$-algebras and failure of countable-union closure when
  $1 < \kappa \le \aleph_0$ on infinite spaces or when $\aleph_0 < \kappa \le \#X$ has countable
  cofinality (in particular at $\kappa = \aleph_\omega$).

## Source correspondence

In `main.tex` (`arXiv:2401.04381v1`):

- Section 1, function-set notation (`Homeo(X)`, `bij(X)`, `\mathcal{C}(X, X)`, `Map(X, X)`,
  `Iso(X)`, `Mor(X, X)`): `bijSet`, `mapEndoSet`, `homeoSet`, `continuousEndoSet`,
  `IsMeasurableIso`, `measurableIsoSet`, `measurableEndoSet`.
- Section 1, Definition 1 and following remarks (co-$\kappa$ topology, cocardinal topological
  spaces, $1 < \kappa < \aleph_0$ non-topology remark, cofinite, cocountable, trivial, and discrete
  special cases): `IsCoCardinalTopology`, `IsCocardinalTopologicalSpace`, `coCardinalTopology`,
  `isCocardinalTopologicalSpace_iff_exists_eq_coCardinalTopology`, `coCardinalTopology_one_eq_top`,
  `isCoCardinalTopology_one_iff_indiscreteTopology`, `coCardinalTopology_eq_bot_of_card_lt`,
  `discreteTopology_of_isCoCardinalTopology_of_card_lt`,
  `IndiscreteTopology.isCocardinalTopologicalSpace`,
  `DiscreteTopology.isCocardinalTopologicalSpace`, `isCoCardinalTopology_cofiniteTopology`,
  `coCardinalTopology_succ_aleph0_eq_cocountableTopology`,
  `isCoCardinalTopology_cocountableTopology`,
  `not_inter_closed_coCardinalOpen_of_one_lt_lt_aleph0`,
  `not_isCoCardinalTopology_of_one_lt_lt_aleph0`.
- Section 1, Definition 2 and following remarks ($\kappa$-co-$\kappa$ $\sigma$-algebra, cocardinal
  measurable spaces, $1 < \kappa \le \aleph_0$ remark, countable-cocountable, trivial, and discrete
  special cases, together with cofinality sharpness): `IsCoCardinalMeasurableSpace`,
  `IsCocardinalMeasurableSpace`, `coCardinalMeasurableSpace`,
  `isCocardinalMeasurableSpace_iff_exists_eq_coCardinalMeasurableSpace`,
  `coCardinalMeasurableSpace_one_eq_bot`, `isCoCardinalMeasurableSpace_one_iff_eq_bot`,
  `coCardinalMeasurableSpace_eq_top_of_card_lt`,
  `eq_top_of_isCoCardinalMeasurableSpace_of_card_lt`, `isCocardinalMeasurableSpace_bot`,
  `isCocardinalMeasurableSpace_top`, `aleph0_lt_cof_ord_succ_aleph0`,
  `coCardinalMeasurableSpace_succ_aleph0_eq_countableCocountable`,
  `isCoCardinalMeasurableSpace_countableCocountable`,
  `exists_not_iUnion_coCardinal_of_cof_le_aleph0`,
  `not_isCoCardinalMeasurableSpace_of_cof_le_aleph0`,
  `exists_not_iUnion_coCardinal_aleph_omega`, `not_isCoCardinalMeasurableSpace_aleph_omega`,
  `not_isCoCardinalMeasurableSpace_of_one_lt_le_aleph0`.
- Sections 2 and 3, shared cardinal and set-bijection arguments (Lemmas 1–6):
  `card_compl_eq_self_of_lt`, `card_compl_eq_of_card_eq_of_lt`,
  `exists_equiv_image_eq_of_card_eq_and_compl_card_eq`, `exists_subset_card_eq_of_le`,
  `exists_disjoint_union_eq_and_card_eq_of_aleph0_le`.
-/

public section

open Cardinal Set
open scoped Topology MeasureTheory

namespace Papers.arxiv_2401_04381

universe u v

/-! ### Function-set carriers -/

section FunctionSets

/-- The set $\mathrm{bij}(X)$ of all bijective self-maps $f : X \to X$. -/
def bijSet (X : Type u) : Set (X → X) :=
  {f : X → X | Function.Bijective f}

theorem bijSet_def (X : Type u) : bijSet X = {f : X → X | Function.Bijective f} := by
  rfl

@[simp, grind =]
lemma mem_bijSet_iff {X : Type u} {f : X → X} : f ∈ bijSet X ↔ Function.Bijective f := by
  rfl

/-- The set $\mathrm{Map}(X, X)$ of all self-maps $f : X \to X$. -/
def mapEndoSet (X : Type u) : Set (X → X) :=
  Set.univ

theorem mapEndoSet_def (X : Type u) : mapEndoSet X = Set.univ := by
  rfl

/-- `mapEndoSet X` coincides with the universal set of maps $X \to X$. -/
theorem mapEndoSet_eq_univ (X : Type u) : mapEndoSet X = Set.univ := by
  rfl

@[simp]
lemma mem_mapEndoSet {X : Type u} (f : X → X) : f ∈ mapEndoSet X :=
  trivial

@[grind =]
lemma mem_mapEndoSet_iff {X : Type u} {f : X → X} : f ∈ mapEndoSet X ↔ True := by
  rfl

/-- The set $\mathrm{Homeo}(X)$ of all self-homeomorphisms of a topological space $X$, represented
as maps $f : X \to X$ satisfying `IsHomeomorph f`. -/
def homeoSet (X : Type u) [TopologicalSpace X] : Set (X → X) :=
  {f : X → X | IsHomeomorph f}

theorem homeoSet_def (X : Type u) [TopologicalSpace X] :
    homeoSet X = {f : X → X | IsHomeomorph f} := by
  rfl

@[simp, grind =]
lemma mem_homeoSet_iff {X : Type u} [TopologicalSpace X] {f : X → X} :
    f ∈ homeoSet X ↔ IsHomeomorph f := by
  rfl

/-- `homeoSet X` is the range of the coercion from bundled self-homeomorphisms `X ≃ₜ X` to
`X → X`. -/
theorem homeoSet_eq_range_homeomorph (X : Type u) [TopologicalSpace X] :
    homeoSet X = Set.range ((⇑) : (X ≃ₜ X) → (X → X)) := by
  ext f
  rw [mem_homeoSet_iff, Set.mem_range]
  refine ⟨fun hf ↦ ⟨hf.homeomorph, ?_⟩, ?_⟩
  · ext x
    exact IsHomeomorph.homeomorph_apply f hf x
  · rintro ⟨e, rfl⟩
    exact e.isHomeomorph

/-- Every self-homeomorphism of $X$ is a bijection. -/
theorem homeoSet_subset_bijSet (X : Type u) [TopologicalSpace X] :
    homeoSet X ⊆ bijSet X :=
  fun _ hf ↦ hf.bijective

/-- `homeoSet X = bijSet X` holds if and only if every bijection $f : X \to X$ is a
homeomorphism. -/
theorem homeoSet_eq_bijSet_iff {X : Type u} [TopologicalSpace X] :
    homeoSet X = bijSet X ↔ ∀ f : X → X, Function.Bijective f → IsHomeomorph f := by
  refine ⟨fun h f hf ↦ ?_, fun h ↦ Set.Subset.antisymm (homeoSet_subset_bijSet X) fun f hf ↦ h f hf⟩
  have hmem : f ∈ homeoSet X := h.symm ▸ hf
  exact hmem

/-- The set $\mathcal{C}(X, X)$ of all continuous self-maps $f : X \to X$ on a topological space
$X$. -/
def continuousEndoSet (X : Type u) [TopologicalSpace X] : Set (X → X) :=
  {f : X → X | Continuous f}

theorem continuousEndoSet_def (X : Type u) [TopologicalSpace X] :
    continuousEndoSet X = {f : X → X | Continuous f} := by
  rfl

@[simp, grind =]
lemma mem_continuousEndoSet_iff {X : Type u} [TopologicalSpace X] {f : X → X} :
    f ∈ continuousEndoSet X ↔ Continuous f := by
  rfl

/-- `continuousEndoSet X = mapEndoSet X` holds if and only if every self-map $f : X \to X$ is
continuous. -/
theorem continuousEndoSet_eq_mapEndoSet_iff_forall {X : Type u} [TopologicalSpace X] :
    continuousEndoSet X = mapEndoSet X ↔ ∀ f : X → X, Continuous f := by
  rw [Set.ext_iff]
  simp

/-- Predicate stating that a map $f : X \to Y$ between measurable spaces is a measurable
isomorphism, i.e., $f$ is measurable and admits a measurable two-sided inverse $g : Y \to X$. -/
def IsMeasurableIso {X : Type u} {Y : Type v} [MeasurableSpace X] [MeasurableSpace Y]
    (f : X → Y) : Prop :=
  ∃ g : Y → X, Measurable f ∧ Measurable g ∧ Function.LeftInverse g f ∧ Function.RightInverse g f

theorem isMeasurableIso_def {X : Type u} {Y : Type v} [MeasurableSpace X] [MeasurableSpace Y]
    (f : X → Y) :
    IsMeasurableIso f = (∃ g : Y → X,
      Measurable f ∧ Measurable g ∧ Function.LeftInverse g f ∧ Function.RightInverse g f) := by
  rfl

theorem isMeasurableIso_iff {X : Type u} {Y : Type v} [MeasurableSpace X] [MeasurableSpace Y]
    {f : X → Y} :
    IsMeasurableIso f ↔ ∃ g : Y → X,
      Measurable f ∧ Measurable g ∧ Function.LeftInverse g f ∧ Function.RightInverse g f := by
  rfl

/-- Every measurable isomorphism is measurable. -/
theorem IsMeasurableIso.measurable {X : Type u} {Y : Type v} [MeasurableSpace X]
    [MeasurableSpace Y] {f : X → Y} (hf : IsMeasurableIso f) : Measurable f :=
  let ⟨_, hfm, _, _, _⟩ := hf
  hfm

/-- Every measurable isomorphism is bijective. -/
theorem IsMeasurableIso.bijective {X : Type u} {Y : Type v} [MeasurableSpace X]
    [MeasurableSpace Y] {f : X → Y} (hf : IsMeasurableIso f) : Function.Bijective f :=
  let ⟨_, _, _, hleft, hright⟩ := hf
  ⟨hleft.injective, hright.surjective⟩

/-- Bundled measurable equivalence `X ≃ᵐ Y` associated to a proof `hf : IsMeasurableIso f`. -/
noncomputable def IsMeasurableIso.measurableEquiv {X : Type u} {Y : Type v} [MeasurableSpace X]
    [MeasurableSpace Y] {f : X → Y} (hf : IsMeasurableIso f) : X ≃ᵐ Y where
  toEquiv :=
    { toFun := f
      invFun := hf.choose
      left_inv := hf.choose_spec.2.2.1
      right_inv := hf.choose_spec.2.2.2 }
  measurable_toFun := hf.choose_spec.1
  measurable_invFun := hf.choose_spec.2.1

@[simp, grind =]
lemma IsMeasurableIso.coe_measurableEquiv {X : Type u} {Y : Type v} [MeasurableSpace X]
    [MeasurableSpace Y] {f : X → Y} (hf : IsMeasurableIso f) :
    (hf.measurableEquiv : X → Y) = f := by
  rfl

/-- Every bundled measurable equivalence `e : X ≃ᵐ Y` satisfies `IsMeasurableIso`. -/
theorem MeasurableEquiv.isMeasurableIso {X : Type u} {Y : Type v} [MeasurableSpace X]
    [MeasurableSpace Y] (e : X ≃ᵐ Y) : IsMeasurableIso (e : X → Y) :=
  ⟨e.symm, e.measurable, e.symm.measurable, e.left_inv, e.right_inv⟩

/-- A map $f : X \to Y$ satisfies `IsMeasurableIso f` if and only if it lies in the range of the
coercion from `X ≃ᵐ Y` to `X → Y`. -/
@[grind =]
theorem isMeasurableIso_iff_mem_range_measurableEquiv {X : Type u} {Y : Type v}
    [MeasurableSpace X] [MeasurableSpace Y] {f : X → Y} :
    IsMeasurableIso f ↔ f ∈ Set.range ((⇑) : (X ≃ᵐ Y) → (X → Y)) := by
  rw [Set.mem_range]
  exact ⟨fun hf ↦ ⟨hf.measurableEquiv, hf.coe_measurableEquiv⟩,
    by rintro ⟨e, rfl⟩; exact MeasurableEquiv.isMeasurableIso e⟩

/-- The set $\mathrm{Iso}(X)$ of all measurable self-bijections of $X$ with measurable inverse. -/
def measurableIsoSet (X : Type u) [MeasurableSpace X] : Set (X → X) :=
  {f : X → X | IsMeasurableIso f}

theorem measurableIsoSet_def (X : Type u) [MeasurableSpace X] :
    measurableIsoSet X = {f : X → X | IsMeasurableIso f} := by
  rfl

@[simp, grind =]
lemma mem_measurableIsoSet_iff {X : Type u} [MeasurableSpace X] {f : X → X} :
    f ∈ measurableIsoSet X ↔ IsMeasurableIso f := by
  rfl

/-- `measurableIsoSet X` coincides with the range of the coercion from `X ≃ᵐ X` to `X → X`. -/
theorem measurableIsoSet_eq_range_measurableEquiv (X : Type u) [MeasurableSpace X] :
    measurableIsoSet X = Set.range ((⇑) : (X ≃ᵐ X) → (X → X)) := by
  ext f
  rw [mem_measurableIsoSet_iff, isMeasurableIso_iff_mem_range_measurableEquiv]

/-- Every measurable automorphism in `measurableIsoSet X` is a bijection. -/
theorem measurableIsoSet_subset_bijSet (X : Type u) [MeasurableSpace X] :
    measurableIsoSet X ⊆ bijSet X :=
  fun _ hf ↦ hf.bijective

/-- `measurableIsoSet X = bijSet X` holds if and only if every bijection $f : X \to X$ has a
measurable two-sided inverse (and is itself measurable). -/
theorem measurableIsoSet_eq_bijSet_iff {X : Type u} [MeasurableSpace X] :
    measurableIsoSet X = bijSet X ↔ ∀ f : X → X, Function.Bijective f → IsMeasurableIso f := by
  refine ⟨fun h f hf ↦ ?_,
    fun h ↦ Set.Subset.antisymm (measurableIsoSet_subset_bijSet X) fun f hf ↦ h f hf⟩
  have hmem : f ∈ measurableIsoSet X := h.symm ▸ hf
  exact hmem

/-- The set $\mathrm{Mor}(X, X)$ of all measurable self-maps $f : X \to X$ on a measurable space
$X$. -/
def measurableEndoSet (X : Type u) [MeasurableSpace X] : Set (X → X) :=
  {f : X → X | Measurable f}

theorem measurableEndoSet_def (X : Type u) [MeasurableSpace X] :
    measurableEndoSet X = {f : X → X | Measurable f} := by
  rfl

@[simp, grind =]
lemma mem_measurableEndoSet_iff {X : Type u} [MeasurableSpace X] {f : X → X} :
    f ∈ measurableEndoSet X ↔ Measurable f := by
  rfl

/-- `measurableEndoSet X = mapEndoSet X` holds if and only if every self-map $f : X \to X$ is
measurable. -/
theorem measurableEndoSet_eq_mapEndoSet_iff_forall {X : Type u} [MeasurableSpace X] :
    measurableEndoSet X = mapEndoSet X ↔ ∀ f : X → X, Measurable f := by
  rw [Set.ext_iff]
  simp

end FunctionSets

/-! ### Shared cardinal and set-bijection infrastructure -/

section CardinalInfrastructure

/-- On an infinite type $X$, any subset $F \subseteq X$ with $\#F < \#X$ has complement of
cardinality $\#(X \setminus F) = \#X$. -/
theorem card_compl_eq_self_of_lt {X : Type u} [Infinite X] {F : Set X} (hFX : #F < #X) :
    #(Fᶜ : Set X) = #X :=
  Cardinal.mk_compl_of_infinite F hFX

/-- For any type $X$ (finite or infinite) and subsets $F, F' \subseteq X$ with $\#F < \#X$ and
$\#F = \#F'$, their complements have equal cardinality $\#(X \setminus F) = \#(X \setminus F')$. -/
theorem card_compl_eq_of_card_eq_of_lt {X : Type u} {F F' : Set X} (hFX : #F < #X)
    (hFF' : #F = #F') : #(Fᶜ : Set X) = #(F'ᶜ : Set X) := by
  rcases finite_or_infinite X with _ | _
  · exact Cardinal.mk_compl_eq_mk_compl_finite_same hFF'
  · exact Cardinal.mk_compl_eq_mk_compl_infinite hFX (hFF' ▸ hFX)

/-- Given subsets $F, F' \subseteq X$ with $\#F = \#F'$ and
$\#(X \setminus F) = \#(X \setminus F')$, there exists a bijection $e : X \simeq X$ mapping $F$
onto $F'$ and pulling $F'$ back to $F$. -/
theorem exists_equiv_image_eq_of_card_eq_and_compl_card_eq {X : Type u} {F F' : Set X}
    (h1 : #F = #F') (h2 : #(Fᶜ : Set X) = #(F'ᶜ : Set X)) :
    ∃ e : X ≃ X, e '' F = F' ∧ e ⁻¹' F' = F := by
  classical
  obtain ⟨e₁⟩ := Cardinal.eq.mp h1
  obtain ⟨e₂⟩ := Cardinal.eq.mp h2
  let e : X ≃ X :=
    (Equiv.Set.sumCompl F).symm.trans ((Equiv.sumCongr e₁ e₂).trans (Equiv.Set.sumCompl F'))
  have hpre : e ⁻¹' F' = F := by
    ext x
    simp only [Set.mem_preimage]
    by_cases hx : x ∈ F
    · simp only [e, Equiv.trans_apply, Equiv.Set.sumCompl_symm_apply_of_mem hx,
        Equiv.sumCongr_apply, Sum.map_inl, Equiv.Set.sumCompl_apply_inl, Subtype.coe_prop, hx]
    · have hxc : (e₂ ⟨x, hx⟩ : X) ∉ F' := (e₂ ⟨x, hx⟩).2
      simp only [e, Equiv.trans_apply, Equiv.Set.sumCompl_symm_apply_of_notMem hx,
        Equiv.sumCongr_apply, Sum.map_inr, Equiv.Set.sumCompl_apply_inr, hxc, hx]
  exact ⟨e, by rw [← hpre, e.image_preimage], hpre⟩

/-- Every subset $F \subseteq X$ with $\kappa \le \#F$ contains a subset $G \subseteq F$ of
cardinality $\#G = \kappa$. -/
theorem exists_subset_card_eq_of_le {X : Type u} {F : Set X} {κ : Cardinal.{u}} (hκ : κ ≤ #F) :
    ∃ G : Set X, G ⊆ F ∧ #G = κ :=
  Cardinal.le_mk_iff_exists_subset.mp hκ

/-- Every infinite subset $S \subseteq X$ (with $\aleph_0 \le \#S$) splits into two disjoint subsets
$U, V \subseteq X$ satisfying $U \cup V = S$ and $\#U = \#V = \#S$. -/
theorem exists_disjoint_union_eq_and_card_eq_of_aleph0_le {X : Type u} {S : Set X}
    (hS : Cardinal.aleph0 ≤ #S) :
    ∃ U V : Set X, Disjoint U V ∧ U ∪ V = S ∧ #U = #S ∧ #V = #S := by
  have hcard : #(↥S × Bool) = #S := by
    rw [Cardinal.mk_prod, Cardinal.lift_uzero, Cardinal.mk_bool, Cardinal.lift_ofNat,
      Cardinal.mul_eq_left hS (Cardinal.ofNat_le_aleph0.trans hS) two_ne_zero]
  obtain ⟨e⟩ := Cardinal.eq.mp hcard
  let f₁ : ↥S → X := fun s ↦ (e (s, true) : X)
  let f₂ : ↥S → X := fun s ↦ (e (s, false) : X)
  have hf₁ : Function.Injective f₁ := fun s₁ s₂ h ↦
    congrArg Prod.fst (e.injective (Subtype.ext h))
  have hf₂ : Function.Injective f₂ := fun s₁ s₂ h ↦
    congrArg Prod.fst (e.injective (Subtype.ext h))
  refine ⟨Set.range f₁, Set.range f₂, ?_, ?_, Cardinal.mk_range_eq f₁ hf₁,
    Cardinal.mk_range_eq f₂ hf₂⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨s₁, rfl⟩ ⟨s₂, hs₂⟩
    exact Bool.false_ne_true (congrArg Prod.snd (e.injective (Subtype.ext hs₂)))
  · ext x
    simp only [Set.mem_union, Set.mem_range]
    refine ⟨?_, fun hx ↦ ?_⟩
    · rintro (⟨s, rfl⟩ | ⟨s, rfl⟩) <;> exact (e _).2
    · rcases heq_pair : e.symm ⟨x, hx⟩ with ⟨s, b⟩
      have heq : e (s, b) = ⟨x, hx⟩ := by
        rw [← heq_pair]
        exact e.apply_symm_apply ⟨x, hx⟩
      cases b
      · exact Or.inr ⟨s, congrArg Subtype.val heq⟩
      · exact Or.inl ⟨s, congrArg Subtype.val heq⟩

end CardinalInfrastructure

/-! ### Co-$\kappa$ topologies and cocardinal topological spaces -/

section CocardinalTopology

private lemma card_lt_one_iff_eq_empty {X : Type u} {S : Set X} : #S < 1 ↔ S = ∅ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  by_contra hne
  rcases Set.nonempty_iff_ne_empty.mpr hne with ⟨x, hx⟩
  exact not_lt_of_ge (Cardinal.one_le_iff_ne_zero.mpr (Cardinal.mk_ne_zero_iff.mpr ⟨⟨x, hx⟩⟩)) h

private lemma card_compl_lt_one_iff_eq_univ {X : Type u} {S : Set X} :
    #(Sᶜ : Set X) < 1 ↔ S = Set.univ := by
  rw [card_lt_one_iff_eq_empty, Set.compl_empty_iff]

/-- Predicate stating that the ambient topology on $X$ is the co-$\kappa$ topology, whose open sets
are the empty set and the subsets $U \subseteq X$ with $\#(X \setminus U) < \kappa$. -/
def IsCoCardinalTopology (X : Type u) [TopologicalSpace X] (κ : Cardinal.{u}) : Prop :=
  ∀ U : Set X, IsOpen U ↔ U = ∅ ∨ #(Uᶜ : Set X) < κ

theorem isCoCardinalTopology_def (X : Type u) [TopologicalSpace X] (κ : Cardinal.{u}) :
    IsCoCardinalTopology X κ = (∀ U : Set X, IsOpen U ↔ U = ∅ ∨ #(Uᶜ : Set X) < κ) := by
  rfl

theorem isCoCardinalTopology_iff {X : Type u} [TopologicalSpace X] {κ : Cardinal.{u}} :
    IsCoCardinalTopology X κ ↔ ∀ U : Set X, IsOpen U ↔ U = ∅ ∨ #(Uᶜ : Set X) < κ := by
  rfl

/-- Open-set characterization in a space carrying the co-$\kappa$ topology. -/
theorem IsCoCardinalTopology.isOpen_iff {X : Type u} [TopologicalSpace X] {κ : Cardinal.{u}}
    (h : IsCoCardinalTopology X κ) {U : Set X} :
    IsOpen U ↔ U = ∅ ∨ #(Uᶜ : Set X) < κ :=
  h U

/-- Closed-set characterization in a space carrying the co-$\kappa$ topology: $F \subseteq X$ is
closed if and only if $F = X$ or $\#F < \kappa$. -/
theorem IsCoCardinalTopology.isClosed_iff {X : Type u} [TopologicalSpace X] {κ : Cardinal.{u}}
    (h : IsCoCardinalTopology X κ) {F : Set X} :
    IsClosed F ↔ F = Set.univ ∨ #F < κ := by
  rw [← isOpen_compl_iff, h.isOpen_iff, compl_compl, Set.compl_empty_iff]

/-- A topological space $X$ is *cocardinal* if its topology is the co-$\kappa$ topology for some
cardinal $\kappa$. -/
def IsCocardinalTopologicalSpace (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ κ : Cardinal.{u}, IsCoCardinalTopology X κ

theorem isCocardinalTopologicalSpace_def (X : Type u) [TopologicalSpace X] :
    IsCocardinalTopologicalSpace X = ∃ κ : Cardinal.{u}, IsCoCardinalTopology X κ := by
  rfl

theorem isCocardinalTopologicalSpace_iff {X : Type u} [TopologicalSpace X] :
    IsCocardinalTopologicalSpace X ↔ ∃ κ : Cardinal.{u}, IsCoCardinalTopology X κ := by
  rfl

/-- Explicit construction of the co-$\kappa$ topology on $X$ for any cardinal $\kappa$ satisfying
$\kappa = 1$ or $\aleph_0 \le \kappa$. -/
@[instance_reducible]
def coCardinalTopology (X : Type u) (κ : Cardinal.{u})
    (hκ : κ = 1 ∨ Cardinal.aleph0 ≤ κ) : TopologicalSpace X where
  IsOpen U := U = ∅ ∨ #(Uᶜ : Set X) < κ
  isOpen_univ := by
    refine Or.inr ?_
    rcases hκ with rfl | hinf
    · simp
    · simpa using Cardinal.aleph0_pos.trans_le hinf
  isOpen_inter := by
    rintro s t (rfl | hs) (rfl | ht)
    · exact Or.inl (Set.inter_self ∅)
    · exact Or.inl (Set.empty_inter t)
    · exact Or.inl (Set.inter_empty s)
    · refine Or.inr ?_
      rw [Set.compl_inter]
      rcases hκ with rfl | hinf
      · rw [card_lt_one_iff_eq_empty] at hs ht ⊢
        rw [hs, ht, Set.union_self]
      · exact (Cardinal.mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt hinf hs ht)
  isOpen_sUnion S hS := by
    by_cases hemp : ⋃₀ S = ∅
    · exact Or.inl hemp
    · rcases Set.nonempty_iff_ne_empty.mpr hemp with ⟨x, hx⟩
      rcases Set.mem_sUnion.mp hx with ⟨t, htS, hxt⟩
      rcases hS t htS with rfl | htc
      · exact False.elim hxt
      · exact Or.inr ((Cardinal.mk_le_mk_of_subset
          (Set.compl_subset_compl.mpr (Set.subset_sUnion_of_mem htS))).trans_lt htc)

@[simp]
lemma isOpen_coCardinalTopology_iff {X : Type u} {κ : Cardinal.{u}}
    {hκ : κ = 1 ∨ Cardinal.aleph0 ≤ κ} {U : Set X} :
    IsOpen[coCardinalTopology X κ hκ] U ↔ U = ∅ ∨ #(Uᶜ : Set X) < κ := by
  rfl

@[simp]
lemma isClosed_coCardinalTopology_iff {X : Type u} {κ : Cardinal.{u}}
    {hκ : κ = 1 ∨ Cardinal.aleph0 ≤ κ} {F : Set X} :
    IsClosed[coCardinalTopology X κ hκ] F ↔ F = Set.univ ∨ #F < κ := by
  let : TopologicalSpace X := coCardinalTopology X κ hκ
  rw [← isOpen_compl_iff, isOpen_coCardinalTopology_iff, compl_compl, Set.compl_empty_iff]

/-- The constructed space `coCardinalTopology X κ hκ` satisfies `IsCoCardinalTopology X κ`. -/
theorem isCoCardinalTopology_coCardinalTopology (X : Type u) (κ : Cardinal.{u})
    (hκ : κ = 1 ∨ Cardinal.aleph0 ≤ κ) :
    @IsCoCardinalTopology X (coCardinalTopology X κ hκ) κ := by
  intro _
  rfl

/-- The constructed space `coCardinalTopology X κ hκ` is cocardinal. -/
theorem isCocardinalTopologicalSpace_coCardinalTopology (X : Type u) (κ : Cardinal.{u})
    (hκ : κ = 1 ∨ Cardinal.aleph0 ≤ κ) :
    @IsCocardinalTopologicalSpace X (coCardinalTopology X κ hκ) :=
  ⟨κ, isCoCardinalTopology_coCardinalTopology X κ hκ⟩

/-- The co-$1$ topology on $X$ is the indiscrete (trivial) topology `⊤`. -/
theorem coCardinalTopology_one_eq_top (X : Type u) :
    coCardinalTopology X 1 (.inl rfl) = ⊤ := by
  ext U
  rw [isOpen_coCardinalTopology_iff, TopologicalSpace.isOpen_top_iff, card_compl_lt_one_iff_eq_univ]

/-- A topological space $X$ has the co-$1$ topology if and only if it carries the indiscrete
topology. -/
theorem isCoCardinalTopology_one_iff_indiscreteTopology {X : Type u} [τ : TopologicalSpace X] :
    IsCoCardinalTopology X 1 ↔ IndiscreteTopology X := by
  rw [indiscreteTopology_iff, ← coCardinalTopology_one_eq_top X, TopologicalSpace.ext_iff]
  rfl

/-- When $\#X < \kappa$, `coCardinalTopology X κ hκ` is the discrete topology `⊥`. -/
theorem coCardinalTopology_eq_bot_of_card_lt {X : Type u} {κ : Cardinal.{u}}
    {hκ : κ = 1 ∨ Cardinal.aleph0 ≤ κ} (hXκ : #X < κ) :
    coCardinalTopology X κ hκ = ⊥ := by
  refine bot_unique fun U _ ↦ ?_
  exact Or.inr ((Cardinal.mk_set_le Uᶜ).trans_lt hXκ)

/-- Any topological space carrying the co-$\kappa$ topology with $\#X < \kappa$ is discrete. -/
theorem discreteTopology_of_isCoCardinalTopology_of_card_lt {X : Type u} [TopologicalSpace X]
    {κ : Cardinal.{u}} (hXκ : #X < κ) (h : IsCoCardinalTopology X κ) :
    DiscreteTopology X := by
  rw [discreteTopology_iff_forall_isOpen]
  intro U
  exact (h U).mpr (Or.inr ((Cardinal.mk_set_le Uᶜ).trans_lt hXκ))

/-- Every indiscrete topological space is cocardinal (witnessed by $\kappa = 1$). -/
theorem IndiscreteTopology.isCocardinalTopologicalSpace {X : Type u} [TopologicalSpace X]
    [IndiscreteTopology X] : IsCocardinalTopologicalSpace X :=
  ⟨1, isCoCardinalTopology_one_iff_indiscreteTopology.mpr inferInstance⟩

/-- Every discrete topological space is cocardinal (witnessed by any cardinal strictly exceeding
$\#X$). -/
theorem DiscreteTopology.isCocardinalTopologicalSpace {X : Type u} [TopologicalSpace X]
    [DiscreteTopology X] : IsCocardinalTopologicalSpace X := by
  refine ⟨Order.succ #X, fun U ↦ ?_⟩
  simp only [isOpen_discrete, true_iff]
  exact Or.inr ((Cardinal.mk_set_le Uᶜ).trans_lt (Order.lt_succ #X))

/-- The cofinite topology `CofiniteTopology X` is the co-$\aleph_0$ topology. -/
theorem isCoCardinalTopology_cofiniteTopology (X : Type u) :
    IsCoCardinalTopology (CofiniteTopology X) Cardinal.aleph0 := by
  intro U
  rw [CofiniteTopology.isOpen_iff', Cardinal.lt_aleph0_iff_set_finite]

/-- The co-$\aleph_0^+$ topology coincides with the cocountable topology
`TopologicalSpace.cocountableTopology X`. -/
theorem coCardinalTopology_succ_aleph0_eq_cocountableTopology (X : Type u) :
    coCardinalTopology X (Order.succ Cardinal.aleph0) (.inr (Order.lt_succ Cardinal.aleph0).le) =
      TopologicalSpace.cocountableTopology X := by
  ext U
  rw [isOpen_coCardinalTopology_iff, TopologicalSpace.isOpen_cocountableTopology_iff,
    Order.lt_succ_iff, Cardinal.le_aleph0_iff_set_countable]

/-- `TopologicalSpace.cocountableTopology X` satisfies `IsCoCardinalTopology` for
$\kappa = \aleph_0^+$. -/
theorem isCoCardinalTopology_cocountableTopology (X : Type u) :
    @IsCoCardinalTopology X (TopologicalSpace.cocountableTopology X)
      (Order.succ Cardinal.aleph0) := by
  rw [← coCardinalTopology_succ_aleph0_eq_cocountableTopology X]
  exact isCoCardinalTopology_coCardinalTopology X (Order.succ Cardinal.aleph0)
    (.inr (Order.lt_succ Cardinal.aleph0).le)

/-- When $1 < \kappa < \aleph_0$ and $\kappa < \#X$, the family of subsets $U \subseteq X$ with
$U = \emptyset$ or $\#(X \setminus U) < \kappa$ is not closed under binary intersections. -/
theorem not_inter_closed_coCardinalOpen_of_one_lt_lt_aleph0 {X : Type u} {κ : Cardinal.{u}}
    (h1 : 1 < κ) (hfin : κ < Cardinal.aleph0) (hX : κ < #X) :
    ∃ U V : Set X,
      (U = ∅ ∨ #(Uᶜ : Set X) < κ) ∧ (V = ∅ ∨ #(Vᶜ : Set X) < κ) ∧
        ¬ (U ∩ V = ∅ ∨ #((U ∩ V)ᶜ : Set X) < κ) := by
  obtain ⟨n, rfl⟩ := Cardinal.lt_aleph0.mp hfin
  have hn1 : 1 < n := by exact_mod_cast h1
  have hle : Cardinal.lift.{u, 0} #(Fin (n + 1)) ≤ Cardinal.lift.{0, u} #X := by
    have hsucc : Order.succ (n : Cardinal.{u}) ≤ #X := Order.succ_le_of_lt hX
    rw [Cardinal.succ_natCast, ← Nat.cast_add_one] at hsucc
    simpa using hsucc
  obtain ⟨g⟩ := Cardinal.lift_mk_le'.mp hle
  let fA : Fin (n - 1) → X := fun i ↦ g ⟨i.val, by omega⟩
  have hfA : Function.Injective fA := fun i j hij ↦ by
    have hval : (⟨i.val, by omega⟩ : Fin (n + 1)) = ⟨j.val, by omega⟩ := g.injective hij
    exact Fin.ext (Fin.mk.inj hval)
  let A : Set X := Set.range fA
  let B : Set X := {g ⟨n - 1, by omega⟩}
  refine ⟨Aᶜ, Bᶜ, Or.inr ?_, Or.inr ?_, ?_⟩
  · have hAcard : Cardinal.lift.{0, u} #A = Cardinal.lift.{u, 0} #(Fin (n - 1)) :=
      Cardinal.mk_range_eq_of_injective hfA
    simp only [Cardinal.lift_uzero, Cardinal.mk_fintype, Fintype.card_fin,
      Cardinal.lift_natCast] at hAcard
    rw [compl_compl, hAcard, Nat.cast_lt]
    omega
  · rw [compl_compl]
    change #({g ⟨n - 1, by omega⟩} : Set X) < (n : Cardinal.{u})
    rw [Cardinal.mk_singleton]
    exact h1
  · rintro (hemp | hlt)
    · have hxA : g ⟨n, by omega⟩ ∉ A := by
        rintro ⟨i, hi⟩
        have hval := Fin.mk.inj (g.injective hi)
        omega
      have hxB : g ⟨n, by omega⟩ ∉ B := by
        intro hi
        have hval := Fin.mk.inj (g.injective (Set.mem_singleton_iff.mp hi))
        omega
      have hx : g ⟨n, by omega⟩ ∈ Aᶜ ∩ Bᶜ := ⟨hxA, hxB⟩
      rw [hemp] at hx
      exact hx
    · rw [Set.compl_inter, compl_compl, compl_compl] at hlt
      let h : ULift.{u} (Fin n) → ↥(A ∪ B) := fun j ↦
        ⟨g ⟨j.down.val, by omega⟩, by
          by_cases hj : j.down.val < n - 1
          · exact Or.inl ⟨⟨j.down.val, hj⟩, rfl⟩
          · have hjeq : j.down.val = n - 1 := by omega
            refine Or.inr (Set.mem_singleton_iff.mpr (congrArg g (Fin.ext hjeq)))⟩
      have hh : Function.Injective h := fun i j hij ↦ by
        have hval := Fin.mk.inj (g.injective (congrArg Subtype.val hij))
        exact ULift.ext (Fin.ext hval)
      have hge : (n : Cardinal.{u}) ≤ #(A ∪ B : Set X) := by
        simpa using Cardinal.mk_le_of_injective hh
      exact not_lt_of_ge hge hlt

/-- No topological space $X$ satisfies `IsCoCardinalTopology X κ` when $1 < \kappa < \aleph_0$ and
$\kappa < \#X$. -/
theorem not_isCoCardinalTopology_of_one_lt_lt_aleph0 {X : Type u} [TopologicalSpace X]
    {κ : Cardinal.{u}} (h1 : 1 < κ) (hfin : κ < Cardinal.aleph0) (hX : κ < #X) :
    ¬ IsCoCardinalTopology X κ := by
  intro h
  obtain ⟨U, V, hU, hV, hUV⟩ := not_inter_closed_coCardinalOpen_of_one_lt_lt_aleph0 h1 hfin hX
  exact hUV ((h (U ∩ V)).mp (((h U).mpr hU).inter ((h V).mpr hV)))

/-- A topological space $(X, \tau)$ is cocardinal if and only if $\tau$ equals
`coCardinalTopology X κ hκ` for some admissible parameter $\kappa = 1$ or $\aleph_0 \le \kappa$. -/
theorem isCocardinalTopologicalSpace_iff_exists_eq_coCardinalTopology
    (X : Type u) [τ : TopologicalSpace X] :
    IsCocardinalTopologicalSpace X ↔
      ∃ (κ : Cardinal.{u}) (hκ : κ = 1 ∨ Cardinal.aleph0 ≤ κ),
        τ = coCardinalTopology X κ hκ := by
  refine ⟨?_, ?_⟩
  · rintro ⟨κ, h⟩
    rcases lt_trichotomy κ 1 with hlt1 | rfl | hgt1
    · have hκ0 : κ = 0 := by_contra fun h0 ↦ not_lt_of_ge (Cardinal.one_le_iff_ne_zero.mpr h0) hlt1
      have huniv : (Set.univ : Set X) = ∅ := by
        rcases (h Set.univ).mp isOpen_univ with hemp | hneg
        · exact hemp
        · rw [hκ0] at hneg
          exact False.elim (not_lt_of_ge zero_le hneg)
      refine ⟨1, .inl rfl, TopologicalSpace.ext ?_⟩
      ext U
      have hU : U = ∅ := Set.eq_empty_of_subset (Set.subset_univ U) huniv
      subst hU
      simp
    · exact ⟨1, .inl rfl, TopologicalSpace.ext (funext fun U ↦ propext (h U))⟩
    · rcases lt_or_ge κ Cardinal.aleph0 with hfin | hinf
      · rcases lt_or_ge κ #X with hκX | hXκ
        · exact False.elim (not_isCoCardinalTopology_of_one_lt_lt_aleph0 hgt1 hfin hκX h)
        · have hXfin : #X < Cardinal.aleph0 := hXκ.trans_lt hfin
          refine ⟨Cardinal.aleph0, .inr le_rfl, ?_⟩
          have hbot : τ = ⊥ := by
            refine bot_unique fun U _ ↦ (h U).mpr ?_
            by_cases hemp : U = ∅
            · exact Or.inl hemp
            · refine Or.inr ?_
              rcases Set.nonempty_iff_ne_empty.mpr hemp with ⟨x, hx⟩
              obtain ⟨a, ha⟩ := Cardinal.lt_aleph0.mp ((Cardinal.mk_set_le U).trans_lt hXfin)
              obtain ⟨b, hb⟩ := Cardinal.lt_aleph0.mp ((Cardinal.mk_set_le Uᶜ).trans_lt hXfin)
              obtain ⟨c, hc⟩ := Cardinal.lt_aleph0.mp hXfin
              have habc : a + b = c := by
                have hsum := Cardinal.mk_sum_compl U
                rw [ha, hb, hc, ← Nat.cast_add] at hsum
                exact Nat.cast_injective hsum
              have ha1 : 1 ≤ a := by
                have h1a : (1 : Cardinal.{u}) ≤ (a : Cardinal.{u}) :=
                  ha ▸ Cardinal.one_le_iff_ne_zero.mpr (Cardinal.mk_ne_zero_iff.mpr ⟨⟨x, hx⟩⟩)
                exact_mod_cast h1a
              have hbc : (b : Cardinal.{u}) < (c : Cardinal.{u}) := by
                exact_mod_cast (by omega : b < c)
              exact (hb.trans_lt (hc ▸ hbc)).trans_le hXκ
          rw [hbot, (coCardinalTopology_eq_bot_of_card_lt (hκ := .inr le_rfl) hXfin).symm]
      · exact ⟨κ, .inr hinf, TopologicalSpace.ext (funext fun U ↦ propext (h U))⟩
  · rintro ⟨κ, hκ, rfl⟩
    exact isCocardinalTopologicalSpace_coCardinalTopology X κ hκ

end CocardinalTopology

/-! ### $\kappa$-co-$\kappa$ $\sigma$-algebras and cocardinal measurable spaces -/

section CocardinalMeasurableSpace

/-- Predicate stating that the ambient $\sigma$-algebra on $X$ is the $\kappa$-co-$\kappa$
$\sigma$-algebra, whose measurable sets are those $M \subseteq X$ with $\#M < \kappa$ or
$\#(X \setminus M) < \kappa$. -/
def IsCoCardinalMeasurableSpace (X : Type u) [MeasurableSpace X] (κ : Cardinal.{u}) : Prop :=
  ∀ M : Set X, MeasurableSet M ↔ #M < κ ∨ #(Mᶜ : Set X) < κ

theorem isCoCardinalMeasurableSpace_def (X : Type u) [MeasurableSpace X] (κ : Cardinal.{u}) :
    IsCoCardinalMeasurableSpace X κ =
      (∀ M : Set X, MeasurableSet M ↔ #M < κ ∨ #(Mᶜ : Set X) < κ) := by
  rfl

theorem isCoCardinalMeasurableSpace_iff {X : Type u} [MeasurableSpace X] {κ : Cardinal.{u}} :
    IsCoCardinalMeasurableSpace X κ ↔
      ∀ M : Set X, MeasurableSet M ↔ #M < κ ∨ #(Mᶜ : Set X) < κ := by
  rfl

/-- Measurable-set characterization in a space carrying the $\kappa$-co-$\kappa$
$\sigma$-algebra. -/
theorem IsCoCardinalMeasurableSpace.measurableSet_iff {X : Type u} [MeasurableSpace X]
    {κ : Cardinal.{u}} (h : IsCoCardinalMeasurableSpace X κ) {M : Set X} :
    MeasurableSet M ↔ #M < κ ∨ #(Mᶜ : Set X) < κ :=
  h M

/-- A measurable space $X$ is *cocardinal* if its $\sigma$-algebra is the $\kappa$-co-$\kappa$
$\sigma$-algebra for some cardinal $\kappa$. -/
def IsCocardinalMeasurableSpace (X : Type u) [MeasurableSpace X] : Prop :=
  ∃ κ : Cardinal.{u}, IsCoCardinalMeasurableSpace X κ

theorem isCocardinalMeasurableSpace_def (X : Type u) [MeasurableSpace X] :
    IsCocardinalMeasurableSpace X = ∃ κ : Cardinal.{u}, IsCoCardinalMeasurableSpace X κ := by
  rfl

theorem isCocardinalMeasurableSpace_iff {X : Type u} [MeasurableSpace X] :
    IsCocardinalMeasurableSpace X ↔ ∃ κ : Cardinal.{u}, IsCoCardinalMeasurableSpace X κ := by
  rfl

/-- Explicit construction of the $\kappa$-co-$\kappa$ $\sigma$-algebra on $X$ for any cardinal
$\kappa$ satisfying $\kappa = 1$ or $\aleph_0 < \mathrm{cof}(\kappa)$. -/
@[instance_reducible]
def coCardinalMeasurableSpace (X : Type u) (κ : Cardinal.{u})
    (hκ : κ = 1 ∨ Cardinal.aleph0 < κ.ord.cof) : MeasurableSpace X where
  MeasurableSet' M := #M < κ ∨ #(Mᶜ : Set X) < κ
  measurableSet_empty := by
    refine Or.inl ?_
    rcases hκ with rfl | hcof
    · simp
    · simpa using (Cardinal.aleph0_pos.trans hcof).trans_le (Ordinal.cof_ord_le κ)
  measurableSet_compl M hM := by
    rcases hM with hM | hMc
    · exact Or.inr (by simpa using hM)
    · exact Or.inl hMc
  measurableSet_iUnion f hf := by
    by_cases hall : ∀ i : ℕ, #(f i) < κ
    · refine Or.inl ?_
      rcases hκ with rfl | hcof
      · rw [card_lt_one_iff_eq_empty]
        ext x
        simp only [Set.mem_iUnion, Set.mem_empty_iff_false, iff_false, not_exists]
        intro i hxi
        have hemp : f i = ∅ := card_lt_one_iff_eq_empty.mp (hall i)
        rw [hemp] at hxi
        exact hxi
      · rw [← Set.sUnion_range]
        have hScnt : #(Set.range f) ≤ Cardinal.aleph0 :=
          Cardinal.le_aleph0_iff_set_countable.mpr (Set.countable_range f)
        have hScof : #(Set.range f) < κ.ord.cof := hScnt.trans_lt hcof
        have hκinf : Cardinal.aleph0 ≤ κ := (hcof.trans_le (Ordinal.cof_ord_le κ)).le
        have hSκ : #(Set.range f) < κ := hScof.trans_le (Ordinal.cof_ord_le κ)
        refine (Cardinal.mk_sUnion_le (Set.range f)).trans_lt ?_
        refine Cardinal.mul_lt_of_lt hκinf hSκ ?_
        refine Cardinal.iSup_lt_of_lt_cof_ord hScof ?_
        rintro ⟨_, ⟨i, rfl⟩⟩
        exact hall i
    · push Not at hall
      rcases hall with ⟨i, hi⟩
      have hic : #((f i)ᶜ : Set X) < κ := (hf i).resolve_left (not_lt_of_ge hi)
      exact Or.inr ((Cardinal.mk_le_mk_of_subset
        (Set.compl_subset_compl.mpr (Set.subset_iUnion f i))).trans_lt hic)

@[simp]
lemma measurableSet_coCardinalMeasurableSpace_iff {X : Type u} {κ : Cardinal.{u}}
    {hκ : κ = 1 ∨ Cardinal.aleph0 < κ.ord.cof} {M : Set X} :
    MeasurableSet[coCardinalMeasurableSpace X κ hκ] M ↔ #M < κ ∨ #(Mᶜ : Set X) < κ := by
  rfl

/-- `coCardinalMeasurableSpace X κ hκ` satisfies `IsCoCardinalMeasurableSpace X κ`. -/
theorem isCoCardinalMeasurableSpace_coCardinalMeasurableSpace (X : Type u) (κ : Cardinal.{u})
    (hκ : κ = 1 ∨ Cardinal.aleph0 < κ.ord.cof) :
    @IsCoCardinalMeasurableSpace X (coCardinalMeasurableSpace X κ hκ) κ := by
  intro _
  rfl

/-- `coCardinalMeasurableSpace X κ hκ` is cocardinal. -/
theorem isCocardinalMeasurableSpace_coCardinalMeasurableSpace (X : Type u) (κ : Cardinal.{u})
    (hκ : κ = 1 ∨ Cardinal.aleph0 < κ.ord.cof) :
    @IsCocardinalMeasurableSpace X (coCardinalMeasurableSpace X κ hκ) :=
  ⟨κ, isCoCardinalMeasurableSpace_coCardinalMeasurableSpace X κ hκ⟩

/-- The $1$-co-$1$ $\sigma$-algebra on $X$ is the trivial (indiscrete) $\sigma$-algebra `⊥`. -/
theorem coCardinalMeasurableSpace_one_eq_bot (X : Type u) :
    coCardinalMeasurableSpace X 1 (.inl rfl) = ⊥ := by
  ext M
  rw [measurableSet_coCardinalMeasurableSpace_iff, MeasurableSpace.measurableSet_bot_iff,
    card_lt_one_iff_eq_empty, card_compl_lt_one_iff_eq_univ]

/-- A measurable space $(X, m)$ has the $1$-co-$1$ $\sigma$-algebra if and only if $m = \bot$. -/
theorem isCoCardinalMeasurableSpace_one_iff_eq_bot {X : Type u} [m : MeasurableSpace X] :
    IsCoCardinalMeasurableSpace X 1 ↔ m = ⊥ := by
  rw [← coCardinalMeasurableSpace_one_eq_bot X, MeasurableSpace.ext_iff]
  exact forall_congr' fun M ↦ Iff.rfl

/-- When $\#X < \kappa$, `coCardinalMeasurableSpace X κ hκ` is the discrete $\sigma$-algebra
`⊤`. -/
theorem coCardinalMeasurableSpace_eq_top_of_card_lt {X : Type u} {κ : Cardinal.{u}}
    {hκ : κ = 1 ∨ Cardinal.aleph0 < κ.ord.cof} (hXκ : #X < κ) :
    coCardinalMeasurableSpace X κ hκ = ⊤ := by
  refine top_unique fun M _ ↦ ?_
  exact Or.inl ((Cardinal.mk_set_le M).trans_lt hXκ)

/-- Any measurable space carrying the $\kappa$-co-$\kappa$ $\sigma$-algebra with $\#X < \kappa$
equals the discrete $\sigma$-algebra `⊤`. -/
theorem eq_top_of_isCoCardinalMeasurableSpace_of_card_lt {X : Type u} [m : MeasurableSpace X]
    {κ : Cardinal.{u}} (hXκ : #X < κ) (h : IsCoCardinalMeasurableSpace X κ) : m = ⊤ := by
  refine top_unique fun M _ ↦ ?_
  exact (h M).mpr (Or.inl ((Cardinal.mk_set_le M).trans_lt hXκ))

/-- The trivial $\sigma$-algebra `⊥` on $X$ is cocardinal (witnessed by $\kappa = 1$). -/
theorem isCocardinalMeasurableSpace_bot (X : Type u) :
    @IsCocardinalMeasurableSpace X ⊥ :=
  ⟨1, @isCoCardinalMeasurableSpace_one_iff_eq_bot X ⊥ |>.mpr rfl⟩

/-- The discrete $\sigma$-algebra `⊤` on $X$ is cocardinal (witnessed by any cardinal strictly
exceeding $\#X$). -/
theorem isCocardinalMeasurableSpace_top (X : Type u) :
    @IsCocardinalMeasurableSpace X ⊤ := by
  refine ⟨Order.succ #X, fun M ↦ ?_⟩
  simp only [MeasurableSpace.measurableSet_top, true_iff]
  exact Or.inl ((Cardinal.mk_set_le M).trans_lt (Order.lt_succ #X))

/-- The successor cardinal $\aleph_0^+$ has cofinality strictly greater than $\aleph_0$. -/
theorem aleph0_lt_cof_ord_succ_aleph0 :
    Cardinal.aleph0 < (Order.succ Cardinal.aleph0).ord.cof := by
  rw [(Cardinal.isRegular_succ (le_refl Cardinal.aleph0)).cof_ord]
  exact Order.lt_succ Cardinal.aleph0

/-- The $\aleph_0^+$-co-$\aleph_0^+$ $\sigma$-algebra coincides with the countable-cocountable
$\sigma$-algebra `MeasurableSpace.countableCocountable X`. -/
theorem coCardinalMeasurableSpace_succ_aleph0_eq_countableCocountable (X : Type u) :
    coCardinalMeasurableSpace X (Order.succ Cardinal.aleph0)
      (.inr aleph0_lt_cof_ord_succ_aleph0) = MeasurableSpace.countableCocountable X := by
  ext M
  rw [measurableSet_coCardinalMeasurableSpace_iff,
    MeasurableSpace.measurableSet_countableCocountable_iff, Order.lt_succ_iff, Order.lt_succ_iff,
    Cardinal.le_aleph0_iff_set_countable, Cardinal.le_aleph0_iff_set_countable]

/-- `MeasurableSpace.countableCocountable X` satisfies `IsCoCardinalMeasurableSpace` for
$\kappa = \aleph_0^+$. -/
theorem isCoCardinalMeasurableSpace_countableCocountable (X : Type u) :
    @IsCoCardinalMeasurableSpace X (MeasurableSpace.countableCocountable X)
      (Order.succ Cardinal.aleph0) := by
  rw [← coCardinalMeasurableSpace_succ_aleph0_eq_countableCocountable X]
  exact isCoCardinalMeasurableSpace_coCardinalMeasurableSpace X (Order.succ Cardinal.aleph0)
    (.inr aleph0_lt_cof_ord_succ_aleph0)

/-- Cofinality obstruction for $\kappa$-co-$\kappa$ families: if $\aleph_0 < \kappa \le \#X$ and
$\mathrm{cof}(\kappa) \le \aleph_0$, there exists a sequence $A : \mathbb{N} \to \mathcal{P}(X)$
with $\#(A_n) < \kappa$ for every $n$ whose countable union $\bigcup_n A_n$ satisfies neither
$\#(\bigcup_n A_n) < \kappa$ nor $\#(X \setminus \bigcup_n A_n) < \kappa$. -/
theorem exists_not_iUnion_coCardinal_of_cof_le_aleph0 {X : Type u} {κ : Cardinal.{u}}
    (hℵ₀ : Cardinal.aleph0 < κ) (hκX : κ ≤ #X) (hcof : κ.ord.cof ≤ Cardinal.aleph0) :
    ∃ A : ℕ → Set X,
      (∀ n : ℕ, #(A n) < κ ∨ #((A n)ᶜ : Set X) < κ) ∧
        ¬ (#(⋃ n : ℕ, A n) < κ ∨ #((⋃ n : ℕ, A n)ᶜ : Set X) < κ) := by
  have hκuniv : κ ≤ #(Set.univ : Set X) := by simpa using hκX
  obtain ⟨S, -, hS⟩ := exists_subset_card_eq_of_le hκuniv
  obtain ⟨U, V, hUVdisj, -, hU, hV⟩ :=
    exists_disjoint_union_eq_and_card_eq_of_aleph0_le (hS ▸ hℵ₀.le)
  rw [hS] at hU hV
  obtain ⟨_, _, hUord⟩ := Cardinal.exists_ord_eq_type_lt ↥U
  have : NoMaxOrder ↥U := by
    rw [← Ordinal.isSuccPrelimit_type_lt_iff, ← hUord, hU]
    exact (Cardinal.isSuccLimit_ord hℵ₀.le).isSuccPrelimit
  obtain ⟨s, hs, hs'⟩ := Ordinal.exists_ord_cof_eq ↥U
  have hs_card : #s = κ.ord.cof := by
    rw [← Ordinal.card_type (· < ·), hs', Cardinal.card_ord, ← Ordinal.cof_type, ← hUord, hU]
  have hUne : Nonempty ↥U :=
    Cardinal.mk_ne_zero_iff.mp (hU ▸ (Cardinal.aleph0_pos.trans hℵ₀).ne')
  obtain ⟨u₀⟩ := hUne
  obtain ⟨y₀, hy₀s, -⟩ := hs u₀
  have : Nonempty s := ⟨⟨y₀, hy₀s⟩⟩
  have : Countable s := Cardinal.mk_le_aleph0_iff.mp (hs_card ▸ hcof)
  obtain ⟨g, hg⟩ := exists_surjective_nat s
  let A : ℕ → Set X := fun n ↦ Subtype.val '' (Set.Iio (g n).1 : Set ↥U)
  have hA_card : ∀ n : ℕ, #(A n) < κ := fun n ↦ by
    rw [Cardinal.mk_image_eq Subtype.val_injective, ← hU]
    exact Cardinal.mk_Iio_lt (g n).1 hUord
  have hA_union : (⋃ n : ℕ, A n) = U := by
    have hiU : (⋃ n : ℕ, (Set.Iio (g n).1 : Set ↥U)) = Set.univ := by
      rw [hg.iUnion_comp (fun y : s ↦ (Set.Iio y.1 : Set ↥U)),
        Set.iUnion_coe_set s (fun i ↦ (Set.Iio i : Set ↥U))]
      exact isCofinal_iff_iUnion_Iio_eq_univ.mp hs
    rw [← Set.image_iUnion, hiU, Set.image_univ, Subtype.range_coe]
  refine ⟨A, fun n ↦ Or.inl (hA_card n), ?_⟩
  rw [hA_union, hU]
  rintro (hlt | hclt)
  · exact lt_irrefl κ hlt
  · have hVU : V ⊆ Uᶜ := Set.disjoint_left.mp hUVdisj.symm
    exact not_lt_of_ge (hV ▸ Cardinal.mk_le_mk_of_subset hVU) hclt

/-- No measurable space $(X, m)$ satisfies `IsCoCardinalMeasurableSpace X κ` when
$\aleph_0 < \kappa \le \#X$ and $\mathrm{cof}(\kappa) \le \aleph_0$. -/
theorem not_isCoCardinalMeasurableSpace_of_cof_le_aleph0 {X : Type u} [MeasurableSpace X]
    {κ : Cardinal.{u}} (hℵ₀ : Cardinal.aleph0 < κ) (hκX : κ ≤ #X)
    (hcof : κ.ord.cof ≤ Cardinal.aleph0) :
    ¬ IsCoCardinalMeasurableSpace X κ := by
  intro h
  obtain ⟨A, hA, hnot⟩ := exists_not_iUnion_coCardinal_of_cof_le_aleph0 hℵ₀ hκX hcof
  exact hnot ((h (⋃ n : ℕ, A n)).mp (MeasurableSet.iUnion fun n ↦ (h (A n)).mpr (hA n)))

/-- Sharpness counterexample at the singular uncountable cardinal $\kappa = \aleph_\omega$: on
$X = \kappa.\mathrm{out}$ (so $\#X = \aleph_\omega$ and $\aleph_0 < \kappa$), there exists a
sequence $A : \mathbb{N} \to \mathcal{P}(X)$ in the $\kappa$-co-$\kappa$ family whose countable
union lies outside the $\kappa$-co-$\kappa$ family. -/
theorem exists_not_iUnion_coCardinal_aleph_omega :
    Cardinal.aleph0 < Cardinal.aleph.{u} Ordinal.omega0 ∧
      ∃ A : ℕ → Set (Cardinal.aleph.{u} Ordinal.omega0).out,
        (∀ n : ℕ, #(A n) < Cardinal.aleph.{u} Ordinal.omega0 ∨
          #((A n)ᶜ : Set (Cardinal.aleph.{u} Ordinal.omega0).out) <
            Cardinal.aleph.{u} Ordinal.omega0) ∧
        ¬ (#(⋃ n : ℕ, A n) < Cardinal.aleph.{u} Ordinal.omega0 ∨
          #((⋃ n : ℕ, A n)ᶜ : Set (Cardinal.aleph.{u} Ordinal.omega0).out) <
            Cardinal.aleph.{u} Ordinal.omega0) := by
  have hlt : Cardinal.aleph0 < Cardinal.aleph.{u} Ordinal.omega0 := by
    rw [← Cardinal.aleph_zero]
    exact Cardinal.aleph_lt_aleph.mpr Ordinal.omega0_pos
  have hcof : (Cardinal.aleph.{u} Ordinal.omega0).ord.cof ≤ Cardinal.aleph0 := by
    rw [Cardinal.ord_aleph, Ordinal.cof_omega Ordinal.isSuccLimit_omega0, Ordinal.cof_omega0]
  exact ⟨hlt, exists_not_iUnion_coCardinal_of_cof_le_aleph0 hlt (by simp) hcof⟩

/-- On $X = (\aleph_\omega).\mathrm{out}$, no $\sigma$-algebra realizes the
$\aleph_\omega$-co-$\aleph_\omega$ family. -/
theorem not_isCoCardinalMeasurableSpace_aleph_omega
    [MeasurableSpace (Cardinal.aleph.{u} Ordinal.omega0).out] :
    ¬ IsCoCardinalMeasurableSpace (Cardinal.aleph.{u} Ordinal.omega0).out
        (Cardinal.aleph.{u} Ordinal.omega0) := by
  obtain ⟨hlt, A, hA, hnot⟩ := exists_not_iUnion_coCardinal_aleph_omega.{u}
  intro h
  exact hnot ((h (⋃ n : ℕ, A n)).mp (MeasurableSet.iUnion fun n ↦ (h (A n)).mpr (hA n)))

/-- On any infinite type $X$, no $\sigma$-algebra realizes the $\kappa$-co-$\kappa$ family when
$1 < \kappa \le \aleph_0$. -/
theorem not_isCoCardinalMeasurableSpace_of_one_lt_le_aleph0 {X : Type u} [Infinite X]
    [MeasurableSpace X] {κ : Cardinal.{u}} (h1 : 1 < κ) (hle : κ ≤ Cardinal.aleph0) :
    ¬ IsCoCardinalMeasurableSpace X κ := by
  intro h
  have : MeasurableSingletonClass X :=
    ⟨fun x ↦ (h {x}).mpr (Or.inl (by simpa using h1))⟩
  let e := Infinite.natEmbedding X
  let fEven : ULift.{u} ℕ → X := fun n ↦ e (2 * n.down)
  let fOdd : ULift.{u} ℕ → X := fun n ↦ e (2 * n.down + 1)
  have hfEven : Function.Injective fEven := fun a b hab ↦
    ULift.ext (by have := e.injective hab; omega)
  have hfOdd : Function.Injective fOdd := fun a b hab ↦
    ULift.ext (by have := e.injective hab; omega)
  let E : Set X := Set.range fEven
  have hE_cnt : E.Countable := by
    have : E = Set.range (fun n : ℕ ↦ e (2 * n)) := by
      ext x
      simp [E, fEven]
    rw [this]
    exact Set.countable_range _
  have hE_meas : MeasurableSet E := hE_cnt.measurableSet
  rcases (h E).mp hE_meas with hlt | hclt
  · have hE_card : #E = Cardinal.aleph0 := by
      rw [Cardinal.mk_range_eq fEven hfEven]
      simp
    exact not_lt_of_ge (hE_card ▸ hle) hlt
  · have hsub : Set.range fOdd ⊆ Eᶜ := by
      rintro _ ⟨m, rfl⟩ ⟨n, hmn⟩
      have := e.injective hmn
      omega
    have hOdd_card : #(Set.range fOdd) = Cardinal.aleph0 := by
      rw [Cardinal.mk_range_eq fOdd hfOdd]
      simp
    exact not_lt_of_ge (hle.trans (hOdd_card ▸ Cardinal.mk_le_mk_of_subset hsub)) hclt

/-- A measurable space $(X, m)$ is cocardinal if and only if $m$ equals
`coCardinalMeasurableSpace X κ hκ` for some admissible parameter $\kappa = 1$ or
$\aleph_0 < \mathrm{cof}(\kappa)$. -/
theorem isCocardinalMeasurableSpace_iff_exists_eq_coCardinalMeasurableSpace
    (X : Type u) [m : MeasurableSpace X] :
    IsCocardinalMeasurableSpace X ↔
      ∃ (κ : Cardinal.{u}) (hκ : κ = 1 ∨ Cardinal.aleph0 < κ.ord.cof),
        m = coCardinalMeasurableSpace X κ hκ := by
  refine ⟨?_, ?_⟩
  · rintro ⟨κ, h⟩
    rcases lt_trichotomy κ 1 with hlt1 | rfl | hgt1
    · have hκ0 : κ = 0 := by_contra fun h0 ↦ not_lt_of_ge (Cardinal.one_le_iff_ne_zero.mpr h0) hlt1
      rcases (h ∅).mp MeasurableSet.empty with hneg | hneg <;>
        (rw [hκ0] at hneg; exact False.elim (not_lt_of_ge zero_le hneg))
    · exact ⟨1, .inl rfl, MeasurableSpace.ext fun M ↦ h M⟩
    · have htop_witness : m = ⊤ →
          ∃ (κ' : Cardinal.{u}) (hκ' : κ' = 1 ∨ Cardinal.aleph0 < κ'.ord.cof),
            m = coCardinalMeasurableSpace X κ' hκ' := fun hm ↦ by
        let κ' : Cardinal.{u} := Order.succ (max Cardinal.aleph0 #X)
        have hreg : Cardinal.IsRegular κ' := Cardinal.isRegular_succ (le_max_left _ _)
        have hcof' : Cardinal.aleph0 < κ'.ord.cof := by
          rw [hreg.cof_ord]
          exact (le_max_left Cardinal.aleph0 #X).trans_lt (Order.lt_succ _)
        have hXκ' : #X < κ' := (le_max_right Cardinal.aleph0 #X).trans_lt (Order.lt_succ _)
        exact ⟨κ', .inr hcof', hm.trans (coCardinalMeasurableSpace_eq_top_of_card_lt hXκ').symm⟩
      rcases lt_or_ge #X κ with hXκ | hκX
      · exact htop_witness (eq_top_of_isCoCardinalMeasurableSpace_of_card_lt hXκ h)
      · rcases le_or_gt κ Cardinal.aleph0 with hle | hℵ₀
        · rcases finite_or_infinite X with hfin | hinf
          · have : MeasurableSingletonClass X :=
              ⟨fun x ↦ (h {x}).mpr (Or.inl (by simpa using hgt1))⟩
            have hmtop : m = ⊤ := top_unique fun M _ ↦ M.toFinite.measurableSet
            exact htop_witness hmtop
          · exact False.elim (not_isCoCardinalMeasurableSpace_of_one_lt_le_aleph0 hgt1 hle h)
        · rcases le_or_gt κ.ord.cof Cardinal.aleph0 with hcof_le | hcof_gt
          · exact False.elim
              (not_isCoCardinalMeasurableSpace_of_cof_le_aleph0 hℵ₀ hκX hcof_le h)
          · exact ⟨κ, .inr hcof_gt, MeasurableSpace.ext fun M ↦ h M⟩
  · rintro ⟨κ, hκ, rfl⟩
    exact isCocardinalMeasurableSpace_coCardinalMeasurableSpace X κ hκ

end CocardinalMeasurableSpace

end Papers.arxiv_2401_04381
