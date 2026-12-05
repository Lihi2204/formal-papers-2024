module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kuznetsov Evgeny, "Etale algebras over
   finite Heyting algebras", arXiv:2410.23442 (v1), https://arxiv.org/abs/2410.23442. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.NonClassical.EsakiaCategory
public import PaperLib.Order.BooleanAlgebra.StoneCategory
public import PaperLib.Order.Heyting.RegularSubalgebra
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
public import Mathlib.Data.List.TFAE
public import Mathlib.Topology.IsLocalHomeomorph
public import Mathlib.Topology.Order.UpperLowerSetTopology

/-!
# Foundational Categories and Morphisms for Étale Heyting Algebras

This module formalizes the foundational topological, order-topological, algebraic, and categorical
definitions and lemmas from Kuznetsov Evgeny, *Étale algebras over finite Heyting algebras*,
`arXiv:2410.23442v1`, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 1.1 (`main.tex` lines 122–230)**:
  zero-dimensional spaces (`IsZeroDimensional`), Stone spaces (`IsStoneSpace`,
  `isStoneSpace_iff_compact_t2_totallyDisconnected`), Stone duality (`StoneCat`, `stoneDuality`),
  categorical dual equivalences (`DualEquivalence`, `esakiaDualityEquiv`), principal upsets and
  downsets (`\label{upset-definition}`: `principalUpset`, `principalDownset`,
  `isLeast_principalUpset`, `isLeast_principalDownset`, with Alexandroff upset/downset topologies
  given by Mathlib's `Topology.upperSet` and `Topology.lowerSet`), closedness of principal upsets
  and downsets in Priestley spaces (`\label{esakia_space_pointed_upset_is_closed}`:
  `isClosed_principalUpset_and_principalDownset`), Stone-space properties of Priestley spaces
  (`priestleySpace_t2_and_isZeroDimensional`, `priestleySpace_isStoneSpace`,
  `priestleyToProfinite`), finiteness preservation under Esakia duality
  (`esakiaSpace_finite_iff_clopenUpperSet_finite`,
  `heytingAlgebra_finite_iff_heytingSpectrum_finite`), and $p$-morphisms and strict $p$-morphisms
  (`\label{monotone-function-definition}`, `\label{pMorphismDefinition}`: `HasBackCondition`,
  `IsPMorphism`, `IsStrictPMorphism`, and the cancellation lemma `IsStrictPMorphism.of_comp` at
  `main.tex:309`).
- **Section 2.1 (`main.tex` lines 241–301)**:
  direct/inverse image adjunction (`galoisConnection_image_preimage`), local homeomorphisms
  (`\label{localHomeomorphismDefinition}`: `isLocalHomeomorph_iff_exists_open_homeomorph`),
  complement-image lemma (`\label{bijection-lemma}`: `image_compl_eq_of_bijective`), continuous
  inverse characterization (`\label{continuous-inverse-lemma}`:
  `continuous_symm_tfae_of_bijective`), compact-to-Hausdorff closed-map and homeomorphism lemmas
  (`\label{closed-function-lemma}`: `isClosedMap_of_continuous_compact_t2`,
  `homeomorphOfContinuousBijective`, `isHomeomorph_of_continuous_bijective`), and slice/coslice
  categories (`CosliceCat`, `SliceCat` via `CategoryTheory.Under` and `CategoryTheory.Over`).
- **Section 2.2, Section 3, and Section 4.0 (`main.tex` lines 305–310, 378–420)**:
  the slice category `EsakiaLocalHomeoOver X` ($\mathbf{LH}_{\mathbf{E}}/X$) of strict Esakia
  morphisms over an Esakia space $X$, the category `HeytingAlgUnder H` ($\mathbf{Alg}(H)$), étale
  Heyting $H$-homomorphisms (`IsEtaleHeytingHom`, `InductiveEtaleHeytingHom`, Tarski $\mathrm{HSP}$
  closure rules and equivalence `isEtaleHeytingHom_iff_inductiveEtaleHeytingHom`), the category
  `EtaleHeytingAlg H` ($\mathbf{\acute{E}t}(H)$) with initial object `EtaleHeytingAlg.initialObj`,
  the étale axiom $(\acute{E}t)_H$ (`ValidatesEtaleAxiom`) and its equational category
  `EtaleAxiomAlg H` ($\mathcal{V}_{(\acute{E}t)_H}$), copresheaf categories (`CopresheafCat`), and
  poset categories (`\label{poset-category}`: `IsPosetCategory`).
-/

public section

namespace Papers.arxiv_2410_23442

open CategoryTheory
open scoped symmDiff Topology

universe u v u₁ v₁ u₂ v₂

/-! ### Section 1.1: Stone spaces, Priestley spaces, Esakia duality, and strict $p$-morphisms -/

/-- A topological space is zero-dimensional if its clopen subsets form a topological basis. -/
def IsZeroDimensional (X : Type*) [TopologicalSpace X] : Prop :=
  TopologicalSpace.IsTopologicalBasis {U : Set X | IsClopen U}

theorem isZeroDimensional_def (X : Type*) [TopologicalSpace X] :
    IsZeroDimensional X = TopologicalSpace.IsTopologicalBasis {U : Set X | IsClopen U} := by rfl
@[simp, grind =] theorem isZeroDimensional_iff {X : Type*} [TopologicalSpace X] :
    IsZeroDimensional X ↔ TopologicalSpace.IsTopologicalBasis {U : Set X | IsClopen U} := by rfl

/-- A topological space is a Stone space if it is compact, Hausdorff, and zero-dimensional. -/
def IsStoneSpace (X : Type*) [TopologicalSpace X] : Prop :=
  CompactSpace X ∧ T2Space X ∧ IsZeroDimensional X

theorem isStoneSpace_def (X : Type*) [TopologicalSpace X] :
    IsStoneSpace X = (CompactSpace X ∧ T2Space X ∧ IsZeroDimensional X) := by rfl
@[simp, grind =] theorem isStoneSpace_iff {X : Type*} [TopologicalSpace X] :
    IsStoneSpace X ↔ CompactSpace X ∧ T2Space X ∧ IsZeroDimensional X := by rfl

/-- A topological space is a Stone space (compact, Hausdorff, zero-dimensional) if and only if it
is compact, Hausdorff, and totally disconnected. -/
theorem isStoneSpace_iff_compact_t2_totallyDisconnected {X : Type*} [TopologicalSpace X] :
    IsStoneSpace X ↔ CompactSpace X ∧ T2Space X ∧ TotallyDisconnectedSpace X := by
  rw [isStoneSpace_iff, isZeroDimensional_iff]
  refine ⟨fun ⟨hK, hT2, hB⟩ ↦ ?_, fun ⟨hK, hT2, hTD⟩ ↦ ⟨hK, hT2, ?_⟩⟩
  · have hTS : TotallySeparatedSpace X :=
      totallySeparatedSpace_iff_exists_isClopen.mpr fun x y hxy ↦ by
        obtain ⟨U, hUcl, hxU, hUy⟩ :=
          hB.exists_subset_of_mem_open (show x ∈ ({y}ᶜ : Set X) from hxy) isOpen_compl_singleton
        exact ⟨U, hUcl, hxU, fun hyU ↦ hUy hyU rfl⟩
    exact ⟨hK, hT2, inferInstance⟩
  · have hTS : TotallySeparatedSpace X :=
      totallyDisconnectedSpace_iff_totallySeparatedSpace.mp hTD
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
      (fun U hU ↦ hU.isOpen) (fun x U hxU hU ↦ ?_)
    let K : Set X := Uᶜ
    have hKc : IsCompact K := hU.isClosed_compl.isCompact
    have hsep : ∀ y : K, ∃ C : Set X, IsClopen C ∧ x ∈ C ∧ y.1 ∈ Cᶜ := fun y ↦
      totallySeparatedSpace_iff_exists_isClopen.mp hTS (fun h ↦ y.2 (h ▸ hxU))
    choose C hC_clopen hxC hyC using hsep
    obtain ⟨s, hs⟩ := hKc.elim_finite_subcover (fun y : K ↦ (C y)ᶜ)
      (fun y ↦ (hC_clopen y).compl.isOpen)
      (fun y hy ↦ Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hyC ⟨y, hy⟩⟩)
    refine ⟨⋂ y ∈ s, C y, isClopen_biInter_finset fun y _ ↦ hC_clopen y,
      Set.mem_iInter₂.mpr fun y _ ↦ hxC y, fun z hz ↦ ?_⟩
    by_contra hzU
    obtain ⟨y, hys, hzy⟩ := Set.mem_iUnion₂.mp (hs hzU)
    exact hzy (Set.mem_iInter₂.mp hz y hys)

/-- The category of Stone spaces and continuous maps, identified with `Profinite`. -/
abbrev StoneCat := Profinite

/-- Stone duality between Boolean algebras and Stone spaces. -/
noncomputable def stoneDuality : BoolAlg.{u}ᵒᵖ ≌ Profinite.{u} := BoolAlg.stoneDualityEquivalence

theorem stoneDuality_def : stoneDuality.{u} = BoolAlg.stoneDualityEquivalence.{u} := by rfl

/-- A dual equivalence between categories `A` and `B` is an equivalence `Aᵒᵖ ≌ B`. -/
abbrev DualEquivalence (A : Type u₁) [Category.{v₁} A] (B : Type u₂) [Category.{v₂} B] := Aᵒᵖ ≌ B

/-- Esakia duality between Heyting algebras and Esakia spaces as a `DualEquivalence`. -/
noncomputable def esakiaDualityEquiv : DualEquivalence HeytAlg.{u} EsakiaCat.{u} := esakiaDuality

theorem esakiaDualityEquiv_def : esakiaDualityEquiv.{u} = esakiaDuality.{u} := by rfl

/-- The principal upset ${\uparrow}x = \{x' \mid x \le x'\}$ generated by $x$. -/
def principalUpset {X : Type*} [Preorder X] (x : X) : Set X := Set.Ici x

theorem principalUpset_def {X : Type*} [Preorder X] (x : X) :
    principalUpset x = Set.Ici x := by rfl
@[simp, grind =] theorem principalUpset_eq_Ici {X : Type*} [Preorder X] (x : X) :
    principalUpset x = Set.Ici x := by rfl

/-- The principal downset ${\downarrow}x = \{x' \mid x' \le x\}$ generated by $x$. -/
def principalDownset {X : Type*} [Preorder X] (x : X) : Set X := Set.Iic x

theorem principalDownset_def {X : Type*} [Preorder X] (x : X) :
    principalDownset x = Set.Iic x := by rfl
@[simp, grind =] theorem principalDownset_eq_Iic {X : Type*} [Preorder X] (x : X) :
    principalDownset x = Set.Iic x := by rfl

/-- The principal upset ${\uparrow}x$ is the least upset containing $x$. -/
theorem isLeast_principalUpset {X : Type*} [Preorder X] (x : X) :
    IsLeast {A : Set X | IsUpperSet A ∧ x ∈ A} (principalUpset x) := by
  rw [principalUpset_eq_Ici]
  exact ⟨⟨IsUpperSet.Ici x, Set.mem_Ici.mpr le_rfl⟩, fun _ ⟨hA, hx⟩ _ hy ↦ hA hy hx⟩

/-- The principal downset ${\downarrow}x$ is the least downset containing $x$. -/
theorem isLeast_principalDownset {X : Type*} [Preorder X] (x : X) :
    IsLeast {A : Set X | IsLowerSet A ∧ x ∈ A} (principalDownset x) := by
  rw [principalDownset_eq_Iic]
  exact ⟨⟨IsLowerSet.Iic x, Set.mem_Iic.mpr le_rfl⟩, fun _ ⟨hA, hx⟩ _ hy ↦ hA hy hx⟩

/-- In a Priestley space, every principal upset ${\uparrow}x$ and principal downset
${\downarrow}x$ is closed. -/
theorem isClosed_principalUpset_and_principalDownset {X : Type*} [Preorder X] [TopologicalSpace X]
    [PriestleySpace X] (x : X) : IsClosed (Set.Ici x) ∧ IsClosed (Set.Iic x) :=
  ⟨PriestleySpace.isClosed_Ici x, PriestleySpace.isClosed_Iic x⟩

/-- Every partially ordered Priestley space is totally disconnected. -/
theorem priestleySpace_totallyDisconnectedSpace {X : Type*} [PartialOrder X] [TopologicalSpace X]
    [PriestleySpace X] : TotallyDisconnectedSpace X := by
  have hTS : TotallySeparatedSpace X :=
    totallySeparatedSpace_iff_exists_isClopen.mpr fun x y hxy ↦ by
      by_cases hle : x ≤ y
      · obtain ⟨U, hUcl, _, hyU, hxU⟩ :=
          PriestleySpace.priestley (fun h : y ≤ x ↦ hxy (le_antisymm hle h))
        exact ⟨Uᶜ, hUcl.compl, hxU, Set.not_notMem.mpr hyU⟩
      · obtain ⟨U, hUcl, _, hxU, hyU⟩ := PriestleySpace.priestley hle
        exact ⟨U, hUcl, hxU, hyU⟩
  infer_instance

/-- Every compact partially ordered Priestley space is a Stone space. -/
theorem priestleySpace_isStoneSpace {X : Type*} [PartialOrder X] [TopologicalSpace X]
    [CompactSpace X] [PriestleySpace X] : IsStoneSpace X :=
  isStoneSpace_iff_compact_t2_totallyDisconnected.mpr
    ⟨inferInstance, inferInstance, priestleySpace_totallyDisconnectedSpace⟩

/-- Every compact partially ordered Priestley space is Hausdorff and zero-dimensional. -/
theorem priestleySpace_t2_and_isZeroDimensional {X : Type*} [PartialOrder X] [TopologicalSpace X]
    [CompactSpace X] [PriestleySpace X] : T2Space X ∧ IsZeroDimensional X :=
  (isStoneSpace_iff.mp priestleySpace_isStoneSpace).2

/-- Underlying profinite (Stone) space of a compact partially ordered Priestley space. -/
def priestleyToProfinite (X : Type u) [PartialOrder X] [TopologicalSpace X] [CompactSpace X]
    [PriestleySpace X] : Profinite.{u} :=
  have := priestleySpace_totallyDisconnectedSpace (X := X)
  Profinite.of X

@[simp, grind =] theorem coe_priestleyToProfinite (X : Type u) [PartialOrder X]
    [TopologicalSpace X] [CompactSpace X] [PriestleySpace X] :
    (priestleyToProfinite X : Type u) = X := by rfl

/-- A Heyting algebra $H$ is finite if and only if its Esakia dual space `HeytingSpectrum H` is
finite. -/
theorem heytingAlgebra_finite_iff_heytingSpectrum_finite (H : Type*) [HeytingAlgebra H] :
    Finite H ↔ Finite (HeytingSpectrum H) := by
  refine ⟨fun _ ↦ Finite.of_injective _ (HeytingSpectrum.indicator_injective (H := H)), fun _ ↦ ?_⟩
  have : Finite (ClopenUpperSet (HeytingSpectrum H)) :=
    Finite.of_injective _ (SetLike.coe_injective (A := ClopenUpperSet (HeytingSpectrum H)))
  exact Finite.of_equiv _ (HeytingSpectrum.clopenUpperSetEquiv H).toEquiv.symm

/-- A compact partially ordered Esakia space $X$ is finite if and only if its dual Heyting algebra
`ClopenUpperSet X` is finite. -/
theorem esakiaSpace_finite_iff_clopenUpperSet_finite (X : Type*) [PartialOrder X]
    [TopologicalSpace X] [CompactSpace X] [EsakiaSpace X] :
    Finite X ↔ Finite (ClopenUpperSet X) := by
  refine ⟨fun _ ↦ Finite.of_injective _ (SetLike.coe_injective (A := ClopenUpperSet X)),
    fun h ↦ ?_⟩
  have : Finite (HeytingSpectrum (ClopenUpperSet X)) :=
    (heytingAlgebra_finite_iff_heytingSpectrum_finite (ClopenUpperSet X)).mp h
  exact Finite.of_equiv _ (EsakiaSpace.evalOrderIso X).toEquiv.symm

section PMorphisms

variable {X Y Z : Type*} [Preorder X] [Preorder Y] [Preorder Z]

/-- The back condition of a $p$-morphism: whenever $f(x) \le y$, there exists $x' \ge x$ such
that $f(x') = y$. -/
def HasBackCondition (f : X → Y) : Prop := ∀ ⦃x : X⦄ ⦃y : Y⦄, f x ≤ y → ∃ x' : X, x ≤ x' ∧ f x' = y

theorem hasBackCondition_def (f : X → Y) :
    HasBackCondition f = (∀ ⦃x : X⦄ ⦃y : Y⦄, f x ≤ y → ∃ x' : X, x ≤ x' ∧ f x' = y) := by rfl
@[simp, grind =] theorem hasBackCondition_iff {f : X → Y} :
    HasBackCondition f ↔ ∀ ⦃x : X⦄ ⦃y : Y⦄, f x ≤ y → ∃ x' : X, x ≤ x' ∧ f x' = y := by rfl

/-- A map between preordered sets is a $p$-morphism if it is order-preserving and satisfies the
back condition. -/
def IsPMorphism (f : X → Y) : Prop := Monotone f ∧ HasBackCondition f

theorem isPMorphism_def (f : X → Y) : IsPMorphism f = (Monotone f ∧ HasBackCondition f) := by rfl
@[simp, grind =] theorem isPMorphism_iff {f : X → Y} :
    IsPMorphism f ↔ Monotone f ∧ HasBackCondition f := by rfl
theorem IsPMorphism.monotone {f : X → Y} (hf : IsPMorphism f) : Monotone f := hf.1
theorem IsPMorphism.hasBackCondition {f : X → Y} (hf : IsPMorphism f) : HasBackCondition f := hf.2

/-- Every bundled `EsakiaHom` is a $p$-morphism. -/
theorem EsakiaHom.isPMorphism [TopologicalSpace X] [TopologicalSpace Y] (f : EsakiaHom X Y) :
    IsPMorphism f := ⟨f.monotone', fun _ _ h ↦ exists_map_eq_of_map_le f h⟩

/-- Bundling a continuous $p$-morphism as an `EsakiaHom`. -/
def EsakiaHom.ofIsPMorphism [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
    (hc : Continuous f) (hp : IsPMorphism f) : EsakiaHom X Y where
  toFun := f; monotone' := hp.1; continuous_toFun := hc; exists_map_eq_of_map_le' := hp.2

theorem EsakiaHom.coe_ofIsPMorphism [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
    (hc : Continuous f) (hp : IsPMorphism f) : ⇑(EsakiaHom.ofIsPMorphism hc hp) = f := by rfl
@[simp, grind =] theorem EsakiaHom.ofIsPMorphism_apply [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hc : Continuous f) (hp : IsPMorphism f) (x : X) :
    EsakiaHom.ofIsPMorphism hc hp x = f x := by rfl

/-- A map between preordered sets is a strict $p$-morphism if it is order-preserving and for every
$f(x) \le y$ there exists a unique $x' \ge x$ with $f(x') = y$. -/
def IsStrictPMorphism (f : X → Y) : Prop :=
  Monotone f ∧ ∀ ⦃x : X⦄ ⦃y : Y⦄, f x ≤ y → ∃! x' : X, x ≤ x' ∧ f x' = y

theorem isStrictPMorphism_def (f : X → Y) :
    IsStrictPMorphism f =
      (Monotone f ∧ ∀ ⦃x : X⦄ ⦃y : Y⦄, f x ≤ y → ∃! x' : X, x ≤ x' ∧ f x' = y) := by rfl
@[simp, grind =] theorem isStrictPMorphism_iff {f : X → Y} :
    IsStrictPMorphism f ↔
      Monotone f ∧ ∀ ⦃x : X⦄ ⦃y : Y⦄, f x ≤ y → ∃! x' : X, x ≤ x' ∧ f x' = y := by rfl
theorem IsStrictPMorphism.monotone {f : X → Y} (hf : IsStrictPMorphism f) : Monotone f := hf.1
theorem IsStrictPMorphism.isPMorphism {f : X → Y} (hf : IsStrictPMorphism f) : IsPMorphism f :=
  ⟨hf.1, fun _ _ h ↦ (hf.2 h).exists⟩

/-- A strict $p$-morphism is injective on every principal upset ${\uparrow}x$. -/
theorem IsStrictPMorphism.eq_of_le_of_map_eq {f : X → Y} (hf : IsStrictPMorphism f)
    {x x₁ x₂ : X} (hx₁ : x ≤ x₁) (hx₂ : x ≤ x₂) (heq : f x₁ = f x₂) : x₁ = x₂ := by
  obtain ⟨x', -, huniq⟩ := hf.2 (hf.1 hx₁)
  exact (huniq x₁ ⟨hx₁, rfl⟩).trans (huniq x₂ ⟨hx₂, heq.symm⟩).symm

/-- A map is a strict $p$-morphism if and only if it is a $p$-morphism that is injective on every
principal upset ${\uparrow}x$. -/
theorem isStrictPMorphism_iff_isPMorphism_and_injOn_Ici {f : X → Y} :
    IsStrictPMorphism f ↔ IsPMorphism f ∧ ∀ x : X, Set.InjOn f (Set.Ici x) := by
  refine ⟨fun hf ↦ ⟨hf.isPMorphism, fun x _ hx₁ _ hx₂ heq ↦ hf.eq_of_le_of_map_eq hx₁ hx₂ heq⟩,
    fun ⟨⟨hmono, hback⟩, hinj⟩ ↦ ⟨hmono, fun x y hle ↦ ?_⟩⟩
  obtain ⟨x', hx', hfx'⟩ := hback hle
  exact ⟨x', ⟨hx', hfx'⟩, fun x'' ⟨hx'', hfx''⟩ ↦ hinj x hx'' hx' (hfx''.trans hfx'.symm)⟩

/-- The identity map on any preordered set is a strict $p$-morphism. -/
theorem isStrictPMorphism_id : IsStrictPMorphism (id : X → X) :=
  ⟨monotone_id, fun _ y hy ↦ ⟨y, ⟨hy, rfl⟩, fun _ ⟨_, h⟩ ↦ h⟩⟩

/-- Strict $p$-morphisms are closed under composition. -/
theorem IsStrictPMorphism.comp {g : Y → Z} {f : X → Y} (hg : IsStrictPMorphism g)
    (hf : IsStrictPMorphism f) : IsStrictPMorphism (g ∘ f) := by
  refine ⟨hg.1.comp hf.1, fun x z hle ↦ ?_⟩
  obtain ⟨y, ⟨hy, hgy⟩, hy_uniq⟩ := hg.2 hle
  obtain ⟨x', ⟨hx', hfx'⟩, hx'_uniq⟩ := hf.2 hy
  refine ⟨x', ⟨hx', by simp [hfx', hgy]⟩, fun x'' ⟨hx'', hgfx''⟩ ↦ ?_⟩
  exact hx'_uniq x'' ⟨hx'', hy_uniq (f x'') ⟨hf.1 hx'', hgfx''⟩⟩

end PMorphisms

/-- Cancellation property of strict $p$-morphisms: if $f : Y \to X$ and $f' : Y' \to X$ are strict
$p$-morphisms and $g : Y \to Y'$ is an order-preserving map satisfying $f' \circ g = f$, then $g$
is also a strict $p$-morphism. -/
theorem IsStrictPMorphism.of_comp {X Y Y' : Type*} [Preorder X] [Preorder Y] [Preorder Y']
    {f : Y → X} {f' : Y' → X} {g : Y → Y'} (hf : IsStrictPMorphism f)
    (hf' : IsStrictPMorphism f') (hg : Monotone g) (hcomp : ∀ y, f' (g y) = f y) :
    IsStrictPMorphism g := by
  refine ⟨hg, fun y y' hgy ↦ ?_⟩
  have hfy : f y ≤ f' y' := by rw [← hcomp y]; exact hf'.1 hgy
  obtain ⟨y₁, ⟨hy₁, hfy₁⟩, hy₁_uniq⟩ := hf.2 hfy
  have hgy₁ : g y₁ = y' := hf'.eq_of_le_of_map_eq (hg hy₁) hgy (by rw [hcomp y₁, hfy₁])
  exact ⟨y₁, ⟨hy₁, hgy₁⟩, fun y₂ ⟨hy₂, hgy₂⟩ ↦ hy₁_uniq y₂ ⟨hy₂, by rw [← hcomp y₂, hgy₂]⟩⟩

/-! ### Section 2.1: Local homeomorphisms of topological spaces -/

/-- Direct image $f_*$ and inverse image $f^*$ form a Galois connection between powersets. -/
theorem galoisConnection_image_preimage {X' X : Type*} (f : X' → X) :
    GaloisConnection (Set.image f) (Set.preimage f) := Set.image_preimage

/-- A map $f : X' \to X$ is a local homeomorphism if and only if every $x \in X'$ has an open
neighborhood $U \subseteq X'$ with open image $f(U) \subseteq X$ such that $f$ restricts to a
homeomorphism $U \simeq_{\mathrm{t}} f(U)$. -/
theorem isLocalHomeomorph_iff_exists_open_homeomorph {X' X : Type*} [TopologicalSpace X']
    [TopologicalSpace X] {f : X' → X} :
    IsLocalHomeomorph f ↔
      ∀ x : X', ∃ U : Set X', x ∈ U ∧ IsOpen U ∧ IsOpen (f '' U) ∧
        ∃ e : U ≃ₜ f '' U, ∀ u : U, (e u : X) = f u.1 := by
  refine ⟨fun hf x ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨e, hx, rfl⟩ := hf x
    have himg : e '' e.source = e.target := e.image_source_eq_target
    exact ⟨e.source, hx, e.open_source, himg ▸ e.open_target,
      e.toHomeomorphSourceTarget.trans (Homeomorph.setCongr himg.symm), fun _ ↦ rfl⟩
  · rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
    intro x
    obtain ⟨U, hxU, hU, hfU, e, he⟩ := h x
    have hrestrict : U.domRestrict f = Subtype.val ∘ e := funext fun u ↦ (he u).symm
    exact ⟨U, hU.mem_nhds hxU, hrestrict ▸ hfU.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding⟩

/-- For a bijection $f : X' \to X$, direct image commutes with set complement:
$f(X' \setminus S) = X \setminus f(S)$. -/
theorem image_compl_eq_of_bijective {X' X : Type*} {f : X' → X} (hf : Function.Bijective f)
    (S : Set X') : f '' Sᶜ = (f '' S)ᶜ := Set.image_compl_eq hf

/-- For a bijection $f : X' \to X$ between topological spaces, continuity of $f^{-1}$, openness of
$f$, and closedness of $f$ are equivalent. -/
theorem continuous_symm_tfae_of_bijective {X' X : Type*} [TopologicalSpace X']
    [TopologicalSpace X] {f : X' → X} (hf : Function.Bijective f) :
    List.TFAE [Continuous (Equiv.ofBijective f hf).symm, IsOpenMap f, IsClosedMap f] := by
  let e := Equiv.ofBijective f hf
  have hpre (S : Set X') : e.symm ⁻¹' S = f '' S := by
    ext y
    refine ⟨fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩, fun ⟨x, hx, hfx⟩ ↦ ?_⟩
    have hex : e.symm (f x) = x := e.symm_apply_apply x
    change e.symm y ∈ S; rwa [← hfx, hex]
  tfae_have 1 → 2 := fun hc U hU ↦ by rw [← hpre U]; exact hU.preimage hc
  tfae_have 2 → 3 := fun ho F hF ↦ by
    rw [← isOpen_compl_iff, ← image_compl_eq_of_bijective hf F]; exact ho Fᶜ hF.isOpen_compl
  tfae_have 3 → 1 := fun hcl ↦ continuous_iff_isClosed.mpr fun F hF ↦ by
    rw [hpre F]; exact hcl F hF
  tfae_finish

/-- Every continuous map from a compact topological space to a Hausdorff space is a closed map. -/
theorem isClosedMap_of_continuous_compact_t2 {X' X : Type*} [TopologicalSpace X']
    [TopologicalSpace X] [CompactSpace X'] [T2Space X] {f : X' → X} (hf : Continuous f) :
    IsClosedMap f := hf.isClosedMap

/-- Every continuous bijection from a compact space to a Hausdorff space is a homeomorphism. -/
noncomputable def homeomorphOfContinuousBijective {X' X : Type*} [TopologicalSpace X']
    [TopologicalSpace X] [CompactSpace X'] [T2Space X] {f : X' → X} (hf : Continuous f)
    (hbij : Function.Bijective f) : X' ≃ₜ X where
  toEquiv := Equiv.ofBijective f hbij
  continuous_toFun := hf
  continuous_invFun :=
    ((continuous_symm_tfae_of_bijective hbij).out 3 1).mp (isClosedMap_of_continuous_compact_t2 hf)

theorem homeomorphOfContinuousBijective_def {X' X : Type*} [TopologicalSpace X']
    [TopologicalSpace X] [CompactSpace X'] [T2Space X] {f : X' → X} (hf : Continuous f)
    (hbij : Function.Bijective f) : ⇑(homeomorphOfContinuousBijective hf hbij) = f := by rfl
@[simp, grind =] theorem homeomorphOfContinuousBijective_apply {X' X : Type*}
    [TopologicalSpace X'] [TopologicalSpace X] [CompactSpace X'] [T2Space X] {f : X' → X}
    (hf : Continuous f) (hbij : Function.Bijective f) (x : X') :
    homeomorphOfContinuousBijective hf hbij x = f x := by rfl
theorem isHomeomorph_of_continuous_bijective {X' X : Type*} [TopologicalSpace X']
    [TopologicalSpace X] [CompactSpace X'] [T2Space X] {f : X' → X} (hf : Continuous f)
    (hbij : Function.Bijective f) : IsHomeomorph f :=
  (homeomorphOfContinuousBijective hf hbij).isHomeomorph

/-- The category $X / \mathbf{C}$ of objects under $X$ (`CategoryTheory.Under X`). -/
abbrev CosliceCat {C : Type u₁} [Category.{v₁} C] (X : C) := CategoryTheory.Under X

/-- The category $\mathbf{C} / X$ of objects over $X$ (`CategoryTheory.Over X`). -/
abbrev SliceCat {C : Type u₁} [Category.{v₁} C] (X : C) := CategoryTheory.Over X

/-! ### Section 2.2: The category $\mathbf{LH}_{\mathbf{E}}/X$ of Esakia local homeomorphisms -/

/-- An object of the category $\mathbf{LH}_{\mathbf{E}}/X$ of Esakia local homeomorphisms over an
Esakia space $X$: an Esakia morphism $f : Y \to X$ whose underlying map is a strict
$p$-morphism. -/
@[ext]
structure EsakiaLocalHomeoOver (X : EsakiaCat.{u}) where
  /-- Domain Esakia space $Y$. -/
  dom : EsakiaCat.{u}
  /-- Structure morphism $f : Y \to X$ in `EsakiaCat`. -/
  hom : dom ⟶ X
  /-- Strictness of the underlying $p$-morphism. -/
  strict : IsStrictPMorphism hom

namespace EsakiaLocalHomeoOver

variable {X : EsakiaCat.{u}}

/-- A morphism in $\mathbf{LH}_{\mathbf{E}}/X$ between strict Esakia morphisms over $X$: an Esakia
morphism between their domains forming a commutative triangle over $X$. -/
@[ext]
structure Hom (A B : EsakiaLocalHomeoOver X) where
  /-- Underlying morphism in `EsakiaCat` between domains. -/
  left : A.dom ⟶ B.dom
  /-- Commutativity of the triangle over $X$. -/
  w : left ≫ B.hom = A.hom := by cat_disch

attribute [reassoc (attr := simp)] Hom.w
scoped[Papers.arxiv_2410_23442] attribute [grind =] EsakiaLocalHomeoOver.Hom.w

variable (X) in
/-- Category instance on `EsakiaLocalHomeoOver X` ($\mathbf{LH}_{\mathbf{E}}/X$). -/
instance instCategory : Category (EsakiaLocalHomeoOver X) where
  Hom := Hom; id A := { left := 𝟙 A.dom }; comp f g := { left := f.left ≫ g.left }

@[ext] theorem hom_ext {A B : EsakiaLocalHomeoOver X} {f g : A ⟶ B} (h : f.left = g.left) :
    f = g := Hom.ext h
@[simp, grind =] theorem id_left (A : EsakiaLocalHomeoOver X) :
    (𝟙 A : A ⟶ A).left = 𝟙 A.dom := by rfl
@[simp, grind =] theorem comp_left {A B C : EsakiaLocalHomeoOver X} (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).left = f.left ≫ g.left := by rfl

/-- Constructing an isomorphism in `EsakiaLocalHomeoOver X` from an isomorphism of domains
commuting with the structure morphisms over $X$. -/
def Iso.mk {A B : EsakiaLocalHomeoOver X} (e : A.dom ≅ B.dom)
    (hw : e.hom ≫ B.hom = A.hom := by cat_disch) : A ≅ B where
  hom := { left := e.hom, w := hw }
  inv := { left := e.inv, w := by rw [← hw, ← Category.assoc, e.inv_hom_id, Category.id_comp] }

@[simp, grind =] theorem Iso.mk_hom_left {A B : EsakiaLocalHomeoOver X} (e : A.dom ≅ B.dom)
    (hw : e.hom ≫ B.hom = A.hom) : (Iso.mk e hw).hom.left = e.hom := by rfl
@[simp, grind =] theorem Iso.mk_inv_left {A B : EsakiaLocalHomeoOver X} (e : A.dom ≅ B.dom)
    (hw : e.hom ≫ B.hom = A.hom) : (Iso.mk e hw).inv.left = e.inv := by rfl

variable (X) in
/-- Forgetful inclusion functor from `EsakiaLocalHomeoOver X` into the slice category `Over X`. -/
@[expose] def toOver : EsakiaLocalHomeoOver X ⥤ Over X where
  obj A := Over.mk A.hom; map f := Over.homMk f.left f.w

@[simp, grind =] theorem toOver_obj_left (A : EsakiaLocalHomeoOver X) :
    ((toOver X).obj A).left = A.dom := rfl
@[simp, grind =] theorem toOver_obj_hom (A : EsakiaLocalHomeoOver X) :
    ((toOver X).obj A).hom = A.hom := rfl
@[simp, grind =] theorem toOver_map_left {A B : EsakiaLocalHomeoOver X} (f : A ⟶ B) :
    ((toOver X).map f).left = f.left := rfl

section ToOverInstances

variable (X)

/-- `EsakiaLocalHomeoOver X` embeds fully and faithfully into `Over X`. -/
def toOverFullyFaithful : (toOver X).FullyFaithful where
  preimage f := { left := f.left, w := Over.w f }

/-- Fullness of `EsakiaLocalHomeoOver.toOver X`. -/
instance instFullToOver : (toOver X).Full := (toOverFullyFaithful X).full

/-- Faithfulness of `EsakiaLocalHomeoOver.toOver X`. -/
instance instFaithfulToOver : (toOver X).Faithful := (toOverFullyFaithful X).faithful

end ToOverInstances

/-- Any continuous order-preserving map $g : A.\mathrm{dom} \to B.\mathrm{dom}$ commuting with the
strict structure maps to $X$ is automatically a strict $p$-morphism. -/
theorem isStrictPMorphism_of_continuousOrderHom {A B : EsakiaLocalHomeoOver X}
    (g : A.dom →Co B.dom) (hcomp : ∀ y : A.dom, B.hom (g y) = A.hom y) : IsStrictPMorphism g :=
  IsStrictPMorphism.of_comp A.strict B.strict g.monotone' hcomp

/-- Lifting a continuous order-preserving map $g : A.\mathrm{dom} \to B.\mathrm{dom}$ commuting
with the structure maps over $X$ to a morphism $A \longrightarrow B$ in `EsakiaLocalHomeoOver X`
(whose underlying domain map is automatically an Esakia strict $p$-morphism). -/
def homOfContinuousOrderHom {A B : EsakiaLocalHomeoOver X} (g : A.dom →Co B.dom)
    (hcomp : ∀ y : A.dom, B.hom (g y) = A.hom y) : A ⟶ B where
  left := EsakiaCat.ofHom (EsakiaHom.ofIsPMorphism (map_continuous g)
    (isStrictPMorphism_of_continuousOrderHom g hcomp).isPMorphism)
  w := EsakiaCat.ext fun y ↦ by simp [EsakiaCat.hom_comp, hcomp y]

theorem homOfContinuousOrderHom_left {A B : EsakiaLocalHomeoOver X} (g : A.dom →Co B.dom)
    (hcomp : ∀ y : A.dom, B.hom (g y) = A.hom y) :
    (homOfContinuousOrderHom g hcomp).left = EsakiaCat.ofHom (EsakiaHom.ofIsPMorphism
      (map_continuous g) (isStrictPMorphism_of_continuousOrderHom g hcomp).isPMorphism) := by rfl
@[simp, grind =] theorem homOfContinuousOrderHom_left_apply {A B : EsakiaLocalHomeoOver X}
    (g : A.dom →Co B.dom) (hcomp : ∀ y : A.dom, B.hom (g y) = A.hom y) (y : A.dom) :
    (homOfContinuousOrderHom g hcomp).left y = g y := by
  rw [homOfContinuousOrderHom_left, EsakiaCat.ofHom_apply, EsakiaHom.ofIsPMorphism_apply]

end EsakiaLocalHomeoOver

/-! ### Section 3: Étale Heyting $H$-algebras and Tarski $\mathrm{HSP}(1_H)$ closure -/

/-- The coslice category $\mathbf{Alg}(H) = H / \mathbf{HeytAlg}$ of Heyting $H$-algebras. -/
abbrev HeytingAlgUnder (H : Type u) [HeytingAlgebra H] := Under (HeytAlg.of H)

/-- Every order isomorphism between Heyting algebras is a Heyting algebra homomorphism. -/
def orderIsoToHeytingHom {H₁ H₂ : Type*} [HeytingAlgebra H₁] [HeytingAlgebra H₂] (e : H₁ ≃o H₂) :
    HeytingHom H₁ H₂ :=
  HeytingHom.ofIsHeytingHom <| HeytingAlgebra.isHeytingHom_iff.mpr
    ⟨e.map_top, e.map_bot, e.map_inf, e.map_sup, fun x y ↦ by
      apply le_antisymm
      · rw [le_himp_iff, ← e.map_inf]; exact e.monotone himp_inf_le
      · rw [← e.symm_apply_le, le_himp_iff, ← e.le_iff_le, e.map_inf, e.apply_symm_apply]
        exact himp_inf_le⟩

theorem coe_orderIsoToHeytingHom {H₁ H₂ : Type*} [HeytingAlgebra H₁] [HeytingAlgebra H₂]
    (e : H₁ ≃o H₂) : ⇑(orderIsoToHeytingHom e) = ⇑e := HeytingHom.coe_ofIsHeytingHom _
@[simp, grind =] theorem orderIsoToHeytingHom_apply {H₁ H₂ : Type*} [HeytingAlgebra H₁]
    [HeytingAlgebra H₂] (e : H₁ ≃o H₂) (x : H₁) : orderIsoToHeytingHom e x = e x := by
  rw [coe_orderIsoToHeytingHom]

/-- A Heyting algebra homomorphism $c : H \to A$ is étale (belongs to $\mathrm{HSP}(1_H)$ in
$\mathbf{Alg}(H)$) if $A$ is a surjective Heyting homomorphic image of an $H$-subalgebra of a
power $H^\iota$ containing the constant diagonal image of $H$. -/
def IsEtaleHeytingHom {H : Type u} [HeytingAlgebra H] {A : Type u} [HeytingAlgebra A]
    (c : HeytingHom H A) : Prop :=
  ∃ (ι : Type u) (S : HeytingSubalgebra (ι → H)) (hdiag : ∀ h : H, Function.const ι h ∈ S)
    (q : HeytingHom S A),
    Function.Surjective q ∧ ∀ h : H, q ⟨Function.const ι h, hdiag h⟩ = c h

theorem isEtaleHeytingHom_def {H : Type u} [HeytingAlgebra H] {A : Type u} [HeytingAlgebra A]
    (c : HeytingHom H A) :
    IsEtaleHeytingHom c =
      ∃ (ι : Type u) (S : HeytingSubalgebra (ι → H)) (hdiag : ∀ h : H, Function.const ι h ∈ S)
        (q : HeytingHom S A),
        Function.Surjective q ∧ ∀ h : H, q ⟨Function.const ι h, hdiag h⟩ = c h := by rfl
theorem isEtaleHeytingHom_iff {H : Type u} [HeytingAlgebra H] {A : Type u} [HeytingAlgebra A]
    {c : HeytingHom H A} :
    IsEtaleHeytingHom c ↔
      ∃ (ι : Type u) (S : HeytingSubalgebra (ι → H)) (hdiag : ∀ h : H, Function.const ι h ∈ S)
        (q : HeytingHom S A),
        Function.Surjective q ∧ ∀ h : H, q ⟨Function.const ι h, hdiag h⟩ = c h := by rfl

/-- The identity Heyting algebra homomorphism $1_H : H \to H$ is étale. -/
theorem isEtaleHeytingHom_id (H : Type u) [HeytingAlgebra H] :
    IsEtaleHeytingHom (HeytingHom.id H) :=
  ⟨PUnit.{u + 1}, ⊤, fun _ ↦ HeytingSubalgebra.mem_top _,
    (HeytingHom.eval (fun _ : PUnit.{u + 1} ↦ H) PUnit.unit).comp (HeytingSubalgebra.subtype ⊤),
    fun h ↦ ⟨⟨Function.const _ h, HeytingSubalgebra.mem_top _⟩, rfl⟩, fun _ ↦ rfl⟩

/-- Étale Heyting $H$-algebras are closed under arbitrary products ($\mathrm{P}$). -/
theorem IsEtaleHeytingHom.pi {H : Type u} [HeytingAlgebra H] {ι : Type u} {A : ι → Type u}
    [∀ i, HeytingAlgebra (A i)] {c : ∀ i, HeytingHom H (A i)}
    (hc : ∀ i, IsEtaleHeytingHom (c i)) : IsEtaleHeytingHom (HeytingHom.pi c) := by
  choose J S hdiag q hq_surj hq_diag using hc
  let Ι : Type u := Σ i : ι, J i
  let T : HeytingSubalgebra (Ι → H) :=
    HeytingSubalgebra.ofSet {f : Ι → H | ∀ i : ι, (fun j : J i ↦ f ⟨i, j⟩) ∈ S i} <|
      isHeytingSubalgebra_iff.mpr
        ⟨fun i ↦ (S i).top_mem, fun i ↦ (S i).bot_mem,
          fun _ _ ha hb i ↦ (S i).sup_mem (ha i) (hb i),
          fun _ _ ha hb i ↦ (S i).inf_mem (ha i) (hb i),
          fun _ _ ha hb i ↦ (S i).himp_mem (ha i) (hb i)⟩
  have hdiagT (h : H) : Function.const Ι h ∈ T :=
    (HeytingSubalgebra.mem_ofSet _).mpr fun i ↦ hdiag i h
  let projT (i : ι) : HeytingHom T (S i) :=
    HeytingHom.ofIsHeytingHom
      (f := fun t ↦ ⟨fun j ↦ t.1 ⟨i, j⟩, ((HeytingSubalgebra.mem_ofSet _).mp t.2) i⟩) <|
      HeytingAlgebra.isHeytingHom_iff.mpr
        ⟨Subtype.ext rfl, Subtype.ext rfl, fun _ _ ↦ Subtype.ext rfl,
          fun _ _ ↦ Subtype.ext rfl, fun _ _ ↦ Subtype.ext rfl⟩
  let Q : HeytingHom T (∀ i, A i) := HeytingHom.pi fun i ↦ (q i).comp (projT i)
  refine ⟨Ι, T, hdiagT, Q, fun a ↦ ?_, fun h ↦ ?_⟩
  · choose s hs using fun i ↦ hq_surj i (a i)
    refine ⟨⟨fun p ↦ (s p.1 : J p.1 → H) p.2,
      (HeytingSubalgebra.mem_ofSet _).mpr fun i ↦ (s i).2⟩, funext fun i ↦ ?_⟩
    simpa [Q, projT, HeytingHom.coe_ofIsHeytingHom] using hs i
  · ext i
    change q i (projT i ⟨Function.const Ι h, hdiagT h⟩) = c i h
    have hproj : projT i ⟨Function.const Ι h, hdiagT h⟩ = ⟨Function.const (J i) h, hdiag i h⟩ := by
      ext j; simp [projT, HeytingHom.coe_ofIsHeytingHom]
    rw [hproj, hq_diag i h]

/-- Étale Heyting $H$-algebras are closed under $H$-subalgebras ($\mathrm{S}$). -/
theorem IsEtaleHeytingHom.of_injective {H A B : Type u} [HeytingAlgebra H] [HeytingAlgebra A]
    [HeytingAlgebra B] {cA : HeytingHom H A} {cB : HeytingHom H B} (hcB : IsEtaleHeytingHom cB)
    (e : HeytingHom A B) (he : Function.Injective e) (hcomp : e.comp cA = cB) :
    IsEtaleHeytingHom cA := by
  classical
  obtain ⟨ι, S, hdiag, q, hq_surj, hq_diag⟩ := hcB
  have hS' : IsHeytingSubalgebra {f : ι → H | ∃ hf : f ∈ S, ∃ a : A, e a = q ⟨f, hf⟩} :=
    isHeytingSubalgebra_iff.mpr
      ⟨⟨S.top_mem, ⊤, by rw [map_top, show (⟨⊤, S.top_mem⟩ : S) = ⊤ from rfl, map_top]⟩,
        ⟨S.bot_mem, ⊥, by rw [map_bot, show (⟨⊥, S.bot_mem⟩ : S) = ⊥ from rfl, map_bot]⟩,
        fun _ _ ⟨hf₁, a₁, ha₁⟩ ⟨hf₂, a₂, ha₂⟩ ↦
          ⟨S.sup_mem hf₁ hf₂, a₁ ⊔ a₂, by rw [map_sup, ha₁, ha₂, ← map_sup]; rfl⟩,
        fun _ _ ⟨hf₁, a₁, ha₁⟩ ⟨hf₂, a₂, ha₂⟩ ↦
          ⟨S.inf_mem hf₁ hf₂, a₁ ⊓ a₂, by rw [map_inf, ha₁, ha₂, ← map_inf]; rfl⟩,
        fun _ _ ⟨hf₁, a₁, ha₁⟩ ⟨hf₂, a₂, ha₂⟩ ↦
          ⟨S.himp_mem hf₁ hf₂, a₁ ⇨ a₂, by rw [map_himp, ha₁, ha₂, ← map_himp]; rfl⟩⟩
  let S' : HeytingSubalgebra (ι → H) := HeytingSubalgebra.ofSet _ hS'
  have hmemS' (s' : S') : ∃ hf : s'.1 ∈ S, ∃ a : A, e a = q ⟨s'.1, hf⟩ :=
    (HeytingSubalgebra.mem_ofSet hS').mp s'.2
  have hdiag' (h : H) : Function.const ι h ∈ S' :=
    (HeytingSubalgebra.mem_ofSet hS').mpr ⟨hdiag h, cA h, by rw [hq_diag h, ← hcomp]; rfl⟩
  let qA_fun : S' → A := fun s' ↦ (hmemS' s').2.choose
  have hqA_spec (s' : S') : e (qA_fun s') = q ⟨s'.1, (hmemS' s').1⟩ := (hmemS' s').2.choose_spec
  have hqA_hom : HeytingAlgebra.IsHeytingHom qA_fun := by
    rw [HeytingAlgebra.isHeytingHom_iff]
    refine ⟨he ?_, he ?_, fun x y ↦ he ?_, fun x y ↦ he ?_, fun x y ↦ he ?_⟩
    · rw [hqA_spec ⊤, map_top, show (⟨(⊤ : S').1, (hmemS' ⊤).1⟩ : S) = ⊤ from rfl, map_top]
    · rw [hqA_spec ⊥, map_bot, show (⟨(⊥ : S').1, (hmemS' ⊥).1⟩ : S) = ⊥ from rfl, map_bot]
    · rw [hqA_spec (x ⊓ y), map_inf, hqA_spec x, hqA_spec y, ← map_inf]; rfl
    · rw [hqA_spec (x ⊔ y), map_sup, hqA_spec x, hqA_spec y, ← map_sup]; rfl
    · rw [hqA_spec (x ⇨ y), map_himp, hqA_spec x, hqA_spec y, ← map_himp]; rfl
  let qA : HeytingHom S' A := HeytingHom.ofIsHeytingHom hqA_hom
  refine ⟨ι, S', hdiag', qA, fun a ↦ ?_, fun h ↦ he ?_⟩
  · obtain ⟨s, hs⟩ := hq_surj (e a)
    refine ⟨⟨s.1, (HeytingSubalgebra.mem_ofSet hS').mpr ⟨s.2, a, hs.symm⟩⟩, he ?_⟩
    simpa [qA, HeytingHom.coe_ofIsHeytingHom] using (hqA_spec _).trans hs
  · simpa [qA, HeytingHom.coe_ofIsHeytingHom] using
      (hqA_spec _).trans ((hq_diag h).trans (congr_fun (congr_arg DFunLike.coe hcomp.symm) h))

/-- Étale Heyting $H$-algebras are closed under surjective $H$-homomorphic images
($\mathrm{H}$). -/
theorem IsEtaleHeytingHom.of_surjective {H A B : Type u} [HeytingAlgebra H] [HeytingAlgebra A]
    [HeytingAlgebra B] {cB : HeytingHom H B} {cA : HeytingHom H A} (hcB : IsEtaleHeytingHom cB)
    (q : HeytingHom B A) (hq : Function.Surjective q) (hcomp : q.comp cB = cA) :
    IsEtaleHeytingHom cA := by
  obtain ⟨ι, S, hdiag, qB, hqB_surj, hqB_diag⟩ := hcB
  refine ⟨ι, S, hdiag, q.comp qB, hq.comp hqB_surj, fun h ↦ ?_⟩
  rw [HeytingHom.comp_apply, hqB_diag h, ← hcomp, HeytingHom.comp_apply]

/-- Étale Heyting homomorphisms are invariant under order isomorphisms of the base Heyting algebra
$H$. -/
theorem IsEtaleHeytingHom.congr_base {H H' A : Type u} [HeytingAlgebra H] [HeytingAlgebra H']
    [HeytingAlgebra A] (e : H ≃o H') {c : HeytingHom H A} (hc : IsEtaleHeytingHom c) :
    IsEtaleHeytingHom (c.comp (orderIsoToHeytingHom e.symm)) := by
  obtain ⟨ι, S, hdiag, q, hq_surj, hq_diag⟩ := hc
  let piSymm : HeytingHom (ι → H') (ι → H) :=
    HeytingHom.pi fun i ↦ (orderIsoToHeytingHom e.symm).comp (HeytingHom.eval _ i)
  let S' : HeytingSubalgebra (ι → H') := S.comap piSymm
  have hpiSymm_apply (f : ι → H') (i : ι) : piSymm f i = e.symm (f i) := by simp [piSymm]
  have hdiag' (h' : H') : Function.const ι h' ∈ S' := by
    have heq : piSymm (Function.const ι h') = Function.const ι (e.symm h') :=
      funext fun i ↦ hpiSymm_apply _ i
    change piSymm (Function.const ι h') ∈ S; rw [heq]; exact hdiag (e.symm h')
  let res : HeytingHom S' S :=
    HeytingHom.ofIsHeytingHom (f := fun s' ↦ ⟨piSymm s'.1, s'.2⟩) <|
      HeytingAlgebra.isHeytingHom_iff.mpr
        ⟨Subtype.ext (map_top piSymm), Subtype.ext (map_bot piSymm),
          fun x y ↦ Subtype.ext (map_inf piSymm x.1 y.1),
          fun x y ↦ Subtype.ext (map_sup piSymm x.1 y.1),
          fun x y ↦ Subtype.ext (map_himp piSymm x.1 y.1)⟩
  have hres_surj : Function.Surjective res := fun s ↦ by
    have heq : piSymm (fun i ↦ e (s.1 i)) = s.1 :=
      funext fun i ↦ (hpiSymm_apply _ i).trans (e.symm_apply_apply (s.1 i))
    refine ⟨⟨fun i ↦ e (s.1 i), ?_⟩, ?_⟩
    · change piSymm (fun i ↦ e (s.1 i)) ∈ S; rw [heq]; exact s.2
    · simpa [res, HeytingHom.coe_ofIsHeytingHom] using Subtype.ext heq
  refine ⟨ι, S', hdiag', q.comp res, hq_surj.comp hres_surj, fun h' ↦ ?_⟩
  have heq : (⟨piSymm (Function.const ι h'), hdiag' h'⟩ : S) =
      ⟨Function.const ι (e.symm h'), hdiag (e.symm h')⟩ :=
    Subtype.ext (funext fun i ↦ hpiSymm_apply _ i)
  simpa [res, HeytingHom.coe_ofIsHeytingHom, heq] using hq_diag (e.symm h')

/-- Smallest class of Heyting $H$-algebras containing $1_H$ and closed under products
($\mathrm{P}$), $H$-subalgebras ($\mathrm{S}$), and surjective $H$-homomorphic images
($\mathrm{H}$). -/
inductive InductiveEtaleHeytingHom {H : Type u} [HeytingAlgebra H] :
    ∀ {A : Type u} [HeytingAlgebra A], HeytingHom H A → Prop
  | id : InductiveEtaleHeytingHom (HeytingHom.id H)
  | pi {ι : Type u} {A : ι → Type u} [∀ i, HeytingAlgebra (A i)] {c : ∀ i, HeytingHom H (A i)} :
      (∀ i, InductiveEtaleHeytingHom (c i)) → InductiveEtaleHeytingHom (HeytingHom.pi c)
  | subalgebra {A B : Type u} [HeytingAlgebra A] [HeytingAlgebra B]
      {cA : HeytingHom H A} {cB : HeytingHom H B} (e : HeytingHom A B) :
      Function.Injective e → e.comp cA = cB →
      InductiveEtaleHeytingHom cB → InductiveEtaleHeytingHom cA
  | quotient {A B : Type u} [HeytingAlgebra A] [HeytingAlgebra B]
      {cB : HeytingHom H B} {cA : HeytingHom H A} (q : HeytingHom B A) :
      Function.Surjective q → q.comp cB = cA →
      InductiveEtaleHeytingHom cB → InductiveEtaleHeytingHom cA

/-- Tarski's $\mathrm{HSP}$ theorem for étale Heyting $H$-algebras: a Heyting $H$-algebra belongs
to the smallest subcategory of $\mathbf{Alg}(H)$ containing $1_H$ and closed under products,
subalgebras, and homomorphic images if and only if it belongs to $\mathrm{HSP}(1_H)$
(`IsEtaleHeytingHom`). -/
theorem isEtaleHeytingHom_iff_inductiveEtaleHeytingHom {H A : Type u} [HeytingAlgebra H]
    [HeytingAlgebra A] (c : HeytingHom H A) :
    IsEtaleHeytingHom c ↔ InductiveEtaleHeytingHom c := by
  refine ⟨fun ⟨ι, S, hdiag, q, hq_surj, hq_diag⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hpi : InductiveEtaleHeytingHom (HeytingHom.pi fun _ : ι ↦ HeytingHom.id H) :=
      .pi fun _ ↦ .id
    let cS : HeytingHom H S :=
      HeytingHom.ofIsHeytingHom (f := fun h ↦ ⟨Function.const ι h, hdiag h⟩) <|
        HeytingAlgebra.isHeytingHom_iff.mpr
          ⟨Subtype.ext rfl, Subtype.ext rfl, fun _ _ ↦ Subtype.ext rfl,
            fun _ _ ↦ Subtype.ext rfl, fun _ _ ↦ Subtype.ext rfl⟩
    have hsub : InductiveEtaleHeytingHom cS := .subalgebra S.subtype S.subtype_injective
      (by ext h i; simp [cS, HeytingHom.coe_ofIsHeytingHom]) hpi
    exact .quotient q hq_surj
      (by ext h; simpa [cS, HeytingHom.coe_ofIsHeytingHom] using hq_diag h) hsub
  · induction h with
    | id => exact isEtaleHeytingHom_id H
    | pi _ ih => exact IsEtaleHeytingHom.pi ih
    | subalgebra e he hcomp _ ih => exact ih.of_injective e he hcomp
    | quotient q hq hcomp _ ih => exact ih.of_surjective q hq hcomp

/-- An object of the category $\mathbf{\acute{E}t}(H)$ of étale Heyting $H$-algebras. -/
@[ext]
structure EtaleHeytingAlg (H : Type u) [HeytingAlgebra H] where
  /-- Underlying Heyting algebra $A$. -/
  alg : HeytAlg.{u}
  /-- Structure morphism $c : H \to A$ in `HeytAlg`. -/
  hom : HeytAlg.of H ⟶ alg
  /-- Étaleness ($c \in \mathrm{HSP}(1_H)$). -/
  etale : IsEtaleHeytingHom hom.hom

namespace EtaleHeytingAlg

variable {H : Type u} [HeytingAlgebra H]

/-- A morphism in $\mathbf{\acute{E}t}(H)$: a Heyting algebra homomorphism commuting with the
$H$-algebra structure morphisms. -/
@[ext]
structure Hom (A B : EtaleHeytingAlg H) where
  /-- Underlying morphism in `HeytAlg`. -/
  right : A.alg ⟶ B.alg
  /-- Preservation of constants from $H$. -/
  w : A.hom ≫ right = B.hom := by cat_disch

attribute [reassoc (attr := simp)] Hom.w
scoped[Papers.arxiv_2410_23442] attribute [grind =] EtaleHeytingAlg.Hom.w

variable (H) in
/-- Category instance on `EtaleHeytingAlg H` ($\mathbf{\acute{E}t}(H)$). -/
instance instCategory : Category (EtaleHeytingAlg H) where
  Hom := Hom; id A := { right := 𝟙 A.alg }; comp f g := { right := f.right ≫ g.right }

@[ext] theorem hom_ext {A B : EtaleHeytingAlg H} {f g : A ⟶ B} (h : f.right = g.right) :
    f = g := Hom.ext h
@[simp, grind =] theorem id_right (A : EtaleHeytingAlg H) : (𝟙 A : A ⟶ A).right = 𝟙 A.alg := by rfl
@[simp, grind =] theorem comp_right {A B C : EtaleHeytingAlg H} (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).right = f.right ≫ g.right := by rfl

/-- Constructing an isomorphism in `EtaleHeytingAlg H` from an isomorphism of underlying Heyting
algebras commuting with the $H$-structure morphisms. -/
def Iso.mk {A B : EtaleHeytingAlg H} (e : A.alg ≅ B.alg)
    (hw : A.hom ≫ e.hom = B.hom := by cat_disch) : A ≅ B where
  hom := { right := e.hom, w := hw }
  inv := { right := e.inv, w := by rw [← hw, Category.assoc, e.hom_inv_id, Category.comp_id] }

@[simp, grind =] theorem Iso.mk_hom_right {A B : EtaleHeytingAlg H} (e : A.alg ≅ B.alg)
    (hw : A.hom ≫ e.hom = B.hom) : (Iso.mk e hw).hom.right = e.hom := by rfl
@[simp, grind =] theorem Iso.mk_inv_right {A B : EtaleHeytingAlg H} (e : A.alg ≅ B.alg)
    (hw : A.hom ≫ e.hom = B.hom) : (Iso.mk e hw).inv.right = e.inv := by rfl

variable (H) in
/-- Full subcategory inclusion functor $\mathbf{\acute{E}t}(H) \hookrightarrow \mathbf{Alg}(H)$. -/
@[expose] def toUnder : EtaleHeytingAlg H ⥤ Under (HeytAlg.of H) where
  obj A := Under.mk A.hom; map f := Under.homMk f.right f.w

@[simp, grind =] theorem toUnder_obj_right (A : EtaleHeytingAlg H) :
    ((toUnder H).obj A).right = A.alg := rfl
@[simp, grind =] theorem toUnder_obj_hom (A : EtaleHeytingAlg H) :
    ((toUnder H).obj A).hom = A.hom := rfl
@[simp, grind =] theorem toUnder_map_right {A B : EtaleHeytingAlg H} (f : A ⟶ B) :
    ((toUnder H).map f).right = f.right := rfl

section ToUnderAndInitial

variable (H)

/-- `EtaleHeytingAlg H` embeds fully and faithfully into `Under (HeytAlg.of H)`. -/
def toUnderFullyFaithful : (toUnder H).FullyFaithful where
  preimage f := { right := f.right, w := Under.w f }

/-- Fullness of `EtaleHeytingAlg.toUnder H`. -/
instance instFullToUnder : (toUnder H).Full := (toUnderFullyFaithful H).full

/-- Faithfulness of `EtaleHeytingAlg.toUnder H`. -/
instance instFaithfulToUnder : (toUnder H).Faithful := (toUnderFullyFaithful H).faithful

/-- The canonical étale $H$-algebra $1_H : H \to H$. -/
@[expose] def initialObj : EtaleHeytingAlg H :=
  ⟨HeytAlg.of H, 𝟙 (HeytAlg.of H), isEtaleHeytingHom_id H⟩

@[simp, grind =] theorem initialObj_alg : (initialObj H).alg = HeytAlg.of H := rfl
@[simp, grind =] theorem initialObj_hom : (initialObj H).hom = 𝟙 (HeytAlg.of H) := rfl

/-- The identity $H$-algebra $1_H$ is initial in $\mathbf{\acute{E}t}(H)$. -/
def isInitialInitialObj : Limits.IsInitial (initialObj H) :=
  Limits.IsInitial.ofUniqueHom
    (fun A ↦ { right := A.hom, w := Category.id_comp A.hom })
    (fun _ m ↦ hom_ext ((Category.id_comp m.right).symm.trans m.w))

end ToUnderAndInitial

end EtaleHeytingAlg

/-! ### Section 4.0: Copresheaves, poset categories, and the étale axiom $(\acute{E}t)_H$ -/

/-- The category $\mathbf{C}^{\mathbf{D}}$ of $\mathbf{C}$-valued (co)presheaves on $\mathbf{D}$. -/
abbrev CopresheafCat (D : Type u₁) [Category.{v₁} D] (C : Type u₂) [Category.{v₂} C] := D ⥤ C

/-- A category $\mathbf{C}$ is a poset category if there is at most one morphism between any two
objects (`Quiver.IsThin C`). -/
def IsPosetCategory (C : Type u) [Category.{v} C] : Prop := Quiver.IsThin C

theorem isPosetCategory_def (C : Type u) [Category.{v} C] :
    IsPosetCategory C = Quiver.IsThin C := by rfl
@[simp, grind =] theorem isPosetCategory_iff (C : Type u) [Category.{v} C] :
    IsPosetCategory C ↔ Quiver.IsThin C := by rfl
theorem isPosetCategory_of_preorder (X : Type u) [Preorder X] : IsPosetCategory X := by
  rw [isPosetCategory_iff]; infer_instance

/-- A Heyting $H$-algebra $c : H \to A$ validates the étale axiom $(\acute{E}t)_H$ if
$\bigvee_{h \in H} (x \Leftrightarrow c_h) = 1$ holds in $A$ for every $x \in A$, formulated for
general (not necessarily complete) Heyting algebras via `IsLUB`. -/
def ValidatesEtaleAxiom {H : Type*} [HeytingAlgebra H] {A : Type*} [HeytingAlgebra A]
    (c : HeytingHom H A) : Prop :=
  ∀ x : A, IsLUB (Set.range fun h : H ↦ x ⇔ c h) (⊤ : A)

theorem validatesEtaleAxiom_def {H : Type*} [HeytingAlgebra H] {A : Type*} [HeytingAlgebra A]
    (c : HeytingHom H A) :
    ValidatesEtaleAxiom c = ∀ x : A, IsLUB (Set.range fun h : H ↦ x ⇔ c h) (⊤ : A) := by rfl
theorem validatesEtaleAxiom_iff {H : Type*} [HeytingAlgebra H] {A : Type*} [HeytingAlgebra A]
    {c : HeytingHom H A} :
    ValidatesEtaleAxiom c ↔ ∀ x : A, IsLUB (Set.range fun h : H ↦ x ⇔ c h) (⊤ : A) := by rfl

/-- Over a finite Heyting algebra $H$, $c : H \to A$ validates $(\acute{E}t)_H$ if and only if
$\bigvee_{h \in H} (x \Leftrightarrow c(h)) = \top$ as a finite join in $A$ for all $x \in A$. -/
@[simp, grind =] theorem validatesEtaleAxiom_iff_finset_sup {H A : Type*} [HeytingAlgebra H]
    [Fintype H] [HeytingAlgebra A] (c : HeytingHom H A) :
    ValidatesEtaleAxiom c ↔ ∀ x : A, Finset.univ.sup (fun h : H ↦ x ⇔ c h) = ⊤ := by
  rw [validatesEtaleAxiom_iff]
  refine forall_congr' fun x ↦ ?_
  rw [IsLUB, IsLeast, upperBounds]
  refine ⟨fun ⟨_, hle⟩ ↦ top_le_iff.mp (hle ?_), fun hsup ↦ ⟨fun _ _ ↦ le_top, fun b hb ↦ ?_⟩⟩
  · rintro _ ⟨h, rfl⟩; exact Finset.le_sup (f := fun h : H ↦ x ⇔ c h) (Finset.mem_univ h)
  · rw [← hsup]; exact Finset.sup_le fun h _ ↦ hb ⟨h, rfl⟩

/-- When the codomain Heyting algebra $A$ is complete (`Order.Frame A`), $c : H \to A$ validates
$(\acute{E}t)_H$ if and only if $(\bigsqcup_{h \in H} (x \Leftrightarrow c(h))) = \top$ for all
$x \in A$. -/
theorem validatesEtaleAxiom_iff_iSup {H A : Type*} [HeytingAlgebra H] [Order.Frame A]
    (c : HeytingHom H A) :
    ValidatesEtaleAxiom c ↔ ∀ x : A, (⨆ h : H, x ⇔ c h) = ⊤ := by
  rw [validatesEtaleAxiom_iff]
  refine forall_congr' fun x ↦ ?_
  rw [IsLUB, IsLeast, upperBounds]
  refine ⟨fun ⟨_, hle⟩ ↦ top_le_iff.mp (hle ?_), fun hsup ↦ ⟨fun _ _ ↦ le_top, fun b hb ↦ ?_⟩⟩
  · rintro _ ⟨h, rfl⟩; exact le_iSup (fun h : H ↦ x ⇔ c h) h
  · rw [← hsup]; exact iSup_le fun h ↦ hb ⟨h, rfl⟩

/-- An object of the equational subcategory $\mathcal{V}_{(\acute{E}t)_H}$ of Heyting $H$-algebras
validating the étale axiom $(\acute{E}t)_H$. -/
@[ext]
structure EtaleAxiomAlg (H : Type u) [HeytingAlgebra H] where
  /-- Underlying Heyting algebra $A$. -/
  alg : HeytAlg.{u}
  /-- Structure morphism $c : H \to A$ in `HeytAlg`. -/
  hom : HeytAlg.of H ⟶ alg
  /-- Validation of the étale axiom $(\acute{E}t)_H$. -/
  valid : ValidatesEtaleAxiom hom.hom

namespace EtaleAxiomAlg

variable {H : Type u} [HeytingAlgebra H]

/-- A morphism in $\mathcal{V}_{(\acute{E}t)_H}$: a Heyting algebra homomorphism commuting with the
$H$-algebra structure morphisms. -/
@[ext]
structure Hom (A B : EtaleAxiomAlg H) where
  /-- Underlying morphism in `HeytAlg`. -/
  right : A.alg ⟶ B.alg
  /-- Preservation of constants from $H$. -/
  w : A.hom ≫ right = B.hom := by cat_disch

attribute [reassoc (attr := simp)] Hom.w
scoped[Papers.arxiv_2410_23442] attribute [grind =] EtaleAxiomAlg.Hom.w

variable (H) in
/-- Category instance on `EtaleAxiomAlg H` ($\mathcal{V}_{(\acute{E}t)_H}$). -/
instance instCategory : Category (EtaleAxiomAlg H) where
  Hom := Hom; id A := { right := 𝟙 A.alg }; comp f g := { right := f.right ≫ g.right }

@[ext] theorem hom_ext {A B : EtaleAxiomAlg H} {f g : A ⟶ B} (h : f.right = g.right) :
    f = g := Hom.ext h
@[simp, grind =] theorem id_right (A : EtaleAxiomAlg H) : (𝟙 A : A ⟶ A).right = 𝟙 A.alg := by rfl
@[simp, grind =] theorem comp_right {A B C : EtaleAxiomAlg H} (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).right = f.right ≫ g.right := by rfl

/-- Constructing an isomorphism in `EtaleAxiomAlg H` from an isomorphism of underlying Heyting
algebras commuting with the $H$-structure morphisms. -/
def Iso.mk {A B : EtaleAxiomAlg H} (e : A.alg ≅ B.alg)
    (hw : A.hom ≫ e.hom = B.hom := by cat_disch) : A ≅ B where
  hom := { right := e.hom, w := hw }
  inv := { right := e.inv, w := by rw [← hw, Category.assoc, e.hom_inv_id, Category.comp_id] }

@[simp, grind =] theorem Iso.mk_hom_right {A B : EtaleAxiomAlg H} (e : A.alg ≅ B.alg)
    (hw : A.hom ≫ e.hom = B.hom) : (Iso.mk e hw).hom.right = e.hom := by rfl
@[simp, grind =] theorem Iso.mk_inv_right {A B : EtaleAxiomAlg H} (e : A.alg ≅ B.alg)
    (hw : A.hom ≫ e.hom = B.hom) : (Iso.mk e hw).inv.right = e.inv := by rfl

variable (H) in
/-- Full subcategory inclusion functor
$\mathcal{V}_{(\acute{E}t)_H} \hookrightarrow \mathbf{Alg}(H)$. -/
@[expose] def toUnder : EtaleAxiomAlg H ⥤ Under (HeytAlg.of H) where
  obj A := Under.mk A.hom; map f := Under.homMk f.right f.w

@[simp, grind =] theorem toUnder_obj_right (A : EtaleAxiomAlg H) :
    ((toUnder H).obj A).right = A.alg := rfl
@[simp, grind =] theorem toUnder_obj_hom (A : EtaleAxiomAlg H) :
    ((toUnder H).obj A).hom = A.hom := rfl
@[simp, grind =] theorem toUnder_map_right {A B : EtaleAxiomAlg H} (f : A ⟶ B) :
    ((toUnder H).map f).right = f.right := rfl

section ToUnderInstances

variable (H)

/-- `EtaleAxiomAlg H` embeds fully and faithfully into `Under (HeytAlg.of H)`. -/
def toUnderFullyFaithful : (toUnder H).FullyFaithful where
  preimage f := { right := f.right, w := Under.w f }

/-- Fullness of `EtaleAxiomAlg.toUnder H`. -/
instance instFullToUnder : (toUnder H).Full := (toUnderFullyFaithful H).full

/-- Faithfulness of `EtaleAxiomAlg.toUnder H`. -/
instance instFaithfulToUnder : (toUnder H).Faithful := (toUnderFullyFaithful H).faithful

end ToUnderInstances

end EtaleAxiomAlg

end Papers.arxiv_2410_23442
