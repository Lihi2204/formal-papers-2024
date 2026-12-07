module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adittya Chaudhuri, Ralf Köhl, Olaf
   Wolkenhauer, "A mathematical framework to study organising principles in graphical
   representations of biochemical processes", arXiv:2410.18024 (v2),
   https://arxiv.org/abs/2410.18024v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.HigherDimensional.StructuredCospan
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Papers.arxiv_2410_18024.ProcessNetwork

/-!
# Process Networks with Interfaces as Structured Cospans

This module formalizes the core definitions and categorical theorems of Subsection 4.2 of
Chaudhuri, Köhl, and Wolkenhauer, *A mathematical framework to study organising principles in
graphical representations of biochemical processes* (`arXiv:2410.18024v2`), under standard Lean
axioms. Concrete examples (Examples 4.10 and 4.15–4.19, and Section 2 Figures 2, 3, and 6) live in
`Papers.arxiv_2410_18024.OpenProcessExamples`.

## Main declarations

* `Papers.arxiv_2410_18024.cospanLeftLeg`, `Papers.arxiv_2410_18024.cospanRightLeg`:
  Paper-level leg accessors $\mathcal{I} : L(a) \to x$ and $\mathcal{O} : L(b) \to x$ for
  `CategoryTheory.StructuredCospan`.
* `Papers.arxiv_2410_18024.emptySpeciesProcessNetwork`,
  `Papers.arxiv_2410_18024.interfaceFunctor`, `Papers.arxiv_2410_18024.finInterfaceFunctor`:
  The edgeless process network $(E, \emptyset, \{\emptyset_{\mathbb{B}[E]}\}_n)$ and the full and
  faithful interface functor $L : \mathbf{Set} \to \mathbf{Process}_n$ (and its finite variant).
* `Papers.arxiv_2410_18024.OpenProcessNetwork`,
  `Papers.arxiv_2410_18024.FinOpenProcessNetwork`,
  `Papers.arxiv_2410_18024.OpenProcessNetwork.ofMaps`,
  `Papers.arxiv_2410_18024.OpenProcessNetwork.homFromInterfaceEquiv`: Open $n$-legged process
  networks $(\mathcal{B}, X, Y, \mathcal{I}, \mathcal{O})$ modeled as $L$-structured cospans.
* `Papers.arxiv_2410_18024.entityFunctor`,
  `Papers.arxiv_2410_18024.interfaceEntityAdjunction`,
  `Papers.arxiv_2410_18024.instIsLeftAdjointInterfaceFunctor`,
  `Papers.arxiv_2410_18024.instPreservesFiniteColimitsInterfaceFunctor`: The entity forgetful
  functor $R : \mathbf{Process}_n \to \mathbf{Set}$ and the adjunction $L \dashv R$.
* `Papers.arxiv_2410_18024.OpenProcessDouble`,
  `Papers.arxiv_2410_18024.instPseudoDoubleCategoryOpenProcessDouble`,
  `Papers.arxiv_2410_18024.instSymmetricMonoidalDoubleCategoryOpenProcessDouble`,
  `Papers.arxiv_2410_18024.OpenProcessIsoDouble`,
  `Papers.arxiv_2410_18024.FinOpenProcessDouble`: The symmetric monoidal double category
  $\mathrm{Open}_{\mathrm{Double}}(\mathbf{Process}_n)$ of open process networks, its strict
  isomorphism-class double category, and its finite-set counterpart.
* `Papers.arxiv_2410_18024.InterfaceEntityPushout`,
  `Papers.arxiv_2410_18024.explicitInterfacePushout`,
  `Papers.arxiv_2410_18024.isColimitExplicitInterfacePushoutCocone`,
  `Papers.arxiv_2410_18024.explicitInterfacePushoutIso`,
  `Papers.arxiv_2410_18024.OpenProcessNetwork.explicitComp`,
  `Papers.arxiv_2410_18024.OpenProcessNetwork.explicitTensor`: Explicit pushouts of process
  networks along interfaces and concrete composition and monoidal product operations.

## Source correspondence

* Definition 4.7 ↔
  `CategoryTheory.StructuredCospan`, `cospanLeftLeg`, `cospanRightLeg`
* Lemma 4.8 ↔
  `emptySpeciesProcessNetwork`, `interfaceFunctor`, `finInterfaceFunctor`,
  `instFullInterfaceFunctor`, `instFaithfulInterfaceFunctor`
* Definition 4.9 ↔
  `OpenProcessNetwork`, `FinOpenProcessNetwork`, `OpenProcessNetwork.ofMaps`,
  `OpenProcessNetwork.homFromInterfaceEquiv`
* Lemma 4.12 ↔
  `entityFunctor`, `interfaceEntityAdjunction`, `instIsLeftAdjointInterfaceFunctor`,
  `instPreservesFiniteColimitsInterfaceFunctor`, `finInterfaceEntityAdjunction`
* Theorem 4.13 ↔
  `OpenProcessDouble`, `instPseudoDoubleCategoryOpenProcessDouble`,
  `instSymmetricMonoidalDoubleCategoryOpenProcessDouble`, `OpenProcessIsoDouble`,
  `FinOpenProcessDouble`, `openProcessDouble_vComp_eq`, `openProcessDouble_hComp_apex`,
  `openProcessDouble_hCompSq_hom`, `openProcessDouble_vCompSq_hom`,
  `openProcessDouble_tensorObj_as`, `openProcessDouble_tensorHom`,
  `openProcessDouble_tensorPro_apex`, `openProcessDouble_tensorSq_hom`,
  `openProcessDouble_interchange`
* Lemma 4.14 ↔
  `InterfaceEntityPushout`, `explicitInterfacePushout`, `explicitInterfacePushoutInl`,
  `explicitInterfacePushoutInr`, `isColimitExplicitInterfacePushoutCocone`,
  `isPushout_explicitInterfacePushout`, `explicitInterfacePushoutIso`,
  `OpenProcessNetwork.explicitComp`, `OpenProcessNetwork.hCompApexIsoExplicitComp`
-/

@[expose] public section

namespace Papers.arxiv_2410_18024

open CategoryTheory CategoryTheory.Limits PaperLib.CategoryTheory

universe w w' u v u₁ u₂ v₁ v₂

/-! ### 1. Structured Cospans and the Interface Functor `L : Set ⥤ Process_n` -/

/-- The left leg `ℐ : L(a) ⟶ x` of a structured cospan `M : StructuredCospan L a b`. -/
abbrev cospanLeftLeg {C : Type u₁} [Category.{v₁} C] {X : Type u₂} [Category.{v₂} X]
    {L : C ⥤ X} {a b : C} (M : StructuredCospan L a b) : L.obj a ⟶ M.apex := M.inl

/-- The right leg `𝒪 : L(b) ⟶ x` of a structured cospan `M : StructuredCospan L a b`. -/
abbrev cospanRightLeg {C : Type u₁} [Category.{v₁} C] {X : Type u₂} [Category.{v₂} X]
    {L : C ⥤ X} {a b : C} (M : StructuredCospan L a b) : L.obj b ⟶ M.apex := M.inr

/-- The canonical unique map `∅_{𝔹[E]} : ∅ → 𝔹[E]` from the empty process species type
`PEmpty` to the free Boolean monoid `𝔹[E]`. -/
abbrev emptySpeciesLeg (E : Type u) : PEmpty.{u + 1} → BoolFreeMonoid E := PEmpty.elim

/-- Uniqueness of the map `∅_{𝔹[E]} : ∅ → 𝔹[E]`. -/
theorem emptySpeciesLeg_unique (E : Type u) (f : PEmpty.{u + 1} → BoolFreeMonoid E) :
    f = emptySpeciesLeg E := by funext b; exact PEmpty.elim b

/-- The edgeless `n`-legged process network `(E, ∅, {∅_{𝔹[E]}, ..., ∅_{𝔹[E]}})` on an entity set
`E : Type u` with empty process species set `PEmpty`. -/
abbrev emptySpeciesProcessNetwork (n : ℕ) (E : Type u) : ProcessNetwork.{u} n where
  E := E
  B := PEmpty.{u + 1}
  leg _ := emptySpeciesLeg E

@[simp] theorem emptySpeciesProcessNetwork_E (n : ℕ) (E : Type u) :
    (emptySpeciesProcessNetwork n E).E = E := rfl

@[simp] theorem emptySpeciesProcessNetwork_B (n : ℕ) (E : Type u) :
    (emptySpeciesProcessNetwork n E).B = PEmpty.{u + 1} := rfl

@[simp] theorem emptySpeciesProcessNetwork_leg (n : ℕ) (E : Type u) (i : Fin n) :
    (emptySpeciesProcessNetwork n E).leg i = emptySpeciesLeg E := rfl

/-- The interface functor `L : Set ⥤ Process_n` sending a set `E` to
`(E, ∅, {∅_{𝔹[E]}, ..., ∅_{𝔹[E]}})` and a function `α : E → E'` to `(α, ∅)`. -/
abbrev interfaceFunctor (n : ℕ) : Type u ⥤ ProcessNetwork.{u} n where
  obj E := emptySpeciesProcessNetwork n E
  map α := { entityMap := α, speciesMap := PEmpty.elim, comm := fun _ b ↦ PEmpty.elim b }
  map_id _ := ProcessNetwork.hom_ext rfl (by funext b; exact PEmpty.elim b)
  map_comp _ _ := ProcessNetwork.hom_ext rfl (by funext b; exact PEmpty.elim b)

@[simp] theorem interfaceFunctor_obj (n : ℕ) (E : Type u) :
    (interfaceFunctor.{u} n).obj E = emptySpeciesProcessNetwork n E := rfl
@[simp] theorem interfaceFunctor_map_entityMap (n : ℕ) {E E' : Type u} (α : E ⟶ E') :
    ((interfaceFunctor.{u} n).map α).entityMap = α := rfl
@[simp] theorem interfaceFunctor_map_speciesMap (n : ℕ) {E E' : Type u} (α : E ⟶ E') :
    ((interfaceFunctor.{u} n).map α).speciesMap = PEmpty.elim := rfl

/-- The interface functor `L : Set ⥤ Process_n` is full. -/
instance instFullInterfaceFunctor (n : ℕ) : (interfaceFunctor.{u} n).Full where
  map_surjective {X Y} F :=
    ⟨↾F.entityMap, ProcessNetwork.hom_ext rfl (by funext b; exact PEmpty.elim b)⟩

/-- The interface functor `L : Set ⥤ Process_n` is faithful. -/
instance instFaithfulInterfaceFunctor (n : ℕ) : (interfaceFunctor.{u} n).Faithful where
  map_injective {X Y} f g hfg := by
    apply ConcreteCategory.hom_ext; intro x
    exact congr_fun (congr_arg ProcessNetwork.Hom.entityMap hfg) x

/-- The finite-carrier edgeless `n`-legged process network `(E, ∅, {∅_{𝔹[E]}}_n)` for
`E : FintypeCat`. -/
noncomputable abbrev finEmptySpeciesProcessNetwork (n : ℕ) (E : FintypeCat.{u}) :
    FinProcessNetwork.{u} n where
  E := E
  B := FintypeCat.of PEmpty.{u + 1}
  leg _ b := PEmpty.elim b

/-- The finite-set interface functor `L_fin : FinSet ⥤ FinProcess_n` on `FintypeCat`. -/
noncomputable abbrev finInterfaceFunctor (n : ℕ) : FintypeCat.{u} ⥤ FinProcessNetwork.{u} n where
  obj E := finEmptySpeciesProcessNetwork n E
  map α := { entityMap := α, speciesMap := PEmpty.elim, comm := fun _ b ↦ PEmpty.elim b }
  map_id _ := ProcessNetwork.hom_ext rfl (by funext b; exact PEmpty.elim b)
  map_comp _ _ := ProcessNetwork.hom_ext rfl (by funext b; exact PEmpty.elim b)

instance instFullFinInterfaceFunctor (n : ℕ) : (finInterfaceFunctor.{u} n).Full where
  map_surjective {X Y} F :=
    ⟨FintypeCat.homMk F.entityMap, ProcessNetwork.hom_ext rfl (by funext b; exact PEmpty.elim b)⟩

instance instFaithfulFinInterfaceFunctor (n : ℕ) : (finInterfaceFunctor.{u} n).Faithful where
  map_injective {X Y} f g hfg := by
    apply FintypeCat.hom_ext; intro x
    exact congr_fun (congr_arg ProcessNetwork.Hom.entityMap hfg) x

/-! ### 2. Open Process Networks and Example 4.10 (Figure 13) -/

/-- An open `n`-legged process network (or process network with an interface) from a set `X` to a
set `Y` is a structured cospan `L(X) ⟶ ℬ ⟵ L(Y)` in `Process_n`, denoted `(ℬ, X, Y, ℐ, 𝒪)`. -/
abbrev OpenProcessNetwork (n : ℕ) (X Y : Type u) : Type (u + 1) :=
  StructuredCospan (interfaceFunctor.{u} n) X Y

/-- A finite-carrier open `n`-legged process network from `X : FintypeCat` to `Y : FintypeCat`. -/
abbrev FinOpenProcessNetwork (n : ℕ) (X Y : FintypeCat.{u}) : Type (u + 1) :=
  StructuredCospan (finInterfaceFunctor.{u} n) X Y

namespace OpenProcessNetwork

variable {n : ℕ} {X Y Z X' Y' Z' : Type u}

/-- Construct a morphism `L(X) ⟶ P` in `Process_n` from an entity map `f : X → P.E`. -/
abbrev homFromInterface (P : ProcessNetwork.{u} n) (f : X → P.E) :
    (interfaceFunctor.{u} n).obj X ⟶ P where
  entityMap := f
  speciesMap := PEmpty.elim
  comm _ b := PEmpty.elim b

@[simp] theorem homFromInterface_entityMap (P : ProcessNetwork.{u} n) (f : X → P.E) :
    (homFromInterface P f).entityMap = f := rfl

@[simp] theorem homFromInterface_comp {P Q : ProcessNetwork.{u} n} (f : X → P.E) (G : P ⟶ Q) :
    homFromInterface P f ≫ G = homFromInterface Q (G.entityMap ∘ f) := by
  ext x
  · rfl
  · exact PEmpty.elim x

@[simp] theorem interfaceFunctor_map_comp_homFromInterface (P : ProcessNetwork.{u} n)
    (u : X' ⟶ X) (f : X → P.E) :
    (interfaceFunctor.{u} n).map u ≫ homFromInterface P f =
      homFromInterface P (fun x' ↦ f (u x')) := by
  ext x
  · rfl
  · exact PEmpty.elim x

/-- The canonical bijection `Hom_{Process_n}(L(X), P) ≃ (X → P.E)` arising from the fact that
`PEmpty` is initial in `Type u`. -/
def homFromInterfaceEquiv (X : Type u) (P : ProcessNetwork.{u} n) :
    ((interfaceFunctor.{u} n).obj X ⟶ P) ≃ (X → P.E) where
  toFun F := F.entityMap
  invFun f := homFromInterface P f
  left_inv F := by
    ext x
    · rfl
    · exact PEmpty.elim x
  right_inv _ := rfl

@[simp] theorem homFromInterfaceEquiv_apply (X : Type u) (P : ProcessNetwork.{u} n)
    (F : (interfaceFunctor.{u} n).obj X ⟶ P) :
    homFromInterfaceEquiv X P F = F.entityMap := rfl

@[simp] theorem homFromInterfaceEquiv_symm_apply (X : Type u) (P : ProcessNetwork.{u} n)
    (f : X → P.E) :
    (homFromInterfaceEquiv X P).symm f = homFromInterface P f := rfl

/-- Construct an open process network `(ℬ, X, Y, ℐ, 𝒪)` from an `n`-legged process network `P`
and interface maps `I : X → P.E` and `O : Y → P.E`. -/
abbrev ofMaps (P : ProcessNetwork.{u} n) (I : X → P.E) (O : Y → P.E) :
    OpenProcessNetwork.{u} n X Y where
  apex := P
  inl := homFromInterface P I
  inr := homFromInterface P O

/-- The underlying apex process network `ℬ` of an open process network `(ℬ, X, Y, ℐ, 𝒪)`. -/
abbrev network (M : OpenProcessNetwork.{u} n X Y) : ProcessNetwork.{u} n := M.apex

/-- The left interface morphism `ℐ : L(X) ⟶ ℬ` of an open process network `(ℬ, X, Y, ℐ, 𝒪)`. -/
abbrev leftInterface (M : OpenProcessNetwork.{u} n X Y) :
    (interfaceFunctor.{u} n).obj X ⟶ M.network := M.inl

/-- The right interface morphism `𝒪 : L(Y) ⟶ ℬ` of an open process network `(ℬ, X, Y, ℐ, 𝒪)`. -/
abbrev rightInterface (M : OpenProcessNetwork.{u} n X Y) :
    (interfaceFunctor.{u} n).obj Y ⟶ M.network := M.inr

/-- The underlying left interface function `X → ℬ.E` of an open process network. -/
abbrev leftEntityMap (M : OpenProcessNetwork.{u} n X Y) : X → M.network.E := M.inl.entityMap

/-- The underlying right interface function `Y → ℬ.E` of an open process network. -/
abbrev rightEntityMap (M : OpenProcessNetwork.{u} n X Y) : Y → M.network.E := M.inr.entityMap

@[simp] theorem ofMaps_network (P : ProcessNetwork.{u} n) (I : X → P.E) (O : Y → P.E) :
    (ofMaps P I O).network = P := rfl
@[simp] theorem ofMaps_apex (P : ProcessNetwork.{u} n) (I : X → P.E) (O : Y → P.E) :
    (ofMaps P I O).apex = P := rfl
@[simp] theorem ofMaps_leftInterface (P : ProcessNetwork.{u} n) (I : X → P.E) (O : Y → P.E) :
    (ofMaps P I O).leftInterface = homFromInterface P I := rfl
@[simp] theorem ofMaps_rightInterface (P : ProcessNetwork.{u} n) (I : X → P.E) (O : Y → P.E) :
    (ofMaps P I O).rightInterface = homFromInterface P O := rfl
@[simp] theorem ofMaps_leftEntityMap (P : ProcessNetwork.{u} n) (I : X → P.E) (O : Y → P.E) :
    (ofMaps P I O).leftEntityMap = I := rfl
@[simp] theorem ofMaps_rightEntityMap (P : ProcessNetwork.{u} n) (I : X → P.E) (O : Y → P.E) :
    (ofMaps P I O).rightEntityMap = O := rfl

end OpenProcessNetwork


/-! ### 3. Right Adjoint `R : Process_n ⥤ Set` of `L` (Lemma 4.12) -/

/-- The underlying-entity forgetful functor `R : Process_n ⥤ Set` sending `(E, B, {l_i}_n)` to `E`
and `(α, β)` to `α`. -/
abbrev entityFunctor (n : ℕ) : ProcessNetwork.{u} n ⥤ Type u where
  obj P := P.E
  map F := ↾F.entityMap
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp] theorem entityFunctor_obj (n : ℕ) (P : ProcessNetwork.{u} n) :
    (entityFunctor.{u} n).obj P = P.E := rfl
@[simp] theorem entityFunctor_map (n : ℕ) {P Q : ProcessNetwork.{u} n} (F : P ⟶ Q) :
    (entityFunctor.{u} n).map F = ↾F.entityMap := rfl

/-- The adjunction `L ⊣ R` between the interface functor `L : Set ⥤ Process_n` and the entity
forgetful functor `R : Process_n ⥤ Set`. -/
noncomputable def interfaceEntityAdjunction (n : ℕ) :
    interfaceFunctor.{u} n ⊣ entityFunctor.{u} n :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X P ↦
        { toFun := fun F ↦ ↾F.entityMap
          invFun := fun f ↦ OpenProcessNetwork.homFromInterface P f
          left_inv := fun F ↦ by
            ext x
            · rfl
            · exact PEmpty.elim x
          right_inv := fun _ ↦ by apply ConcreteCategory.hom_ext; intro _; rfl }
      homEquiv_naturality_left_symm := fun _ _ ↦ by
        ext x
        · rfl
        · exact PEmpty.elim x
      homEquiv_naturality_right := fun _ _ ↦ by apply ConcreteCategory.hom_ext; intro _; rfl }

/-- For each `n ∈ ℕ`, the interface functor `L : Set ⥤ Process_n` is a left adjoint. -/
instance instIsLeftAdjointInterfaceFunctor (n : ℕ) :
    (interfaceFunctor.{u} n).IsLeftAdjoint :=
  ⟨entityFunctor.{u} n, ⟨interfaceEntityAdjunction.{u} n⟩⟩

/-- For each `n ∈ ℕ`, the functor `L : Set ⥤ Process_n` has a right adjoint. -/
theorem interfaceFunctor_hasRightAdjoint (n : ℕ) :
    ∃ R : ProcessNetwork.{u} n ⥤ Type u, Nonempty (interfaceFunctor.{u} n ⊣ R) :=
  ⟨entityFunctor.{u} n, ⟨interfaceEntityAdjunction.{u} n⟩⟩

/-- As a left adjoint, `interfaceFunctor n` preserves all colimits of any size. -/
noncomputable instance instPreservesColimitsOfSizeInterfaceFunctor (n : ℕ) :
    PreservesColimitsOfSize.{w, w'} (interfaceFunctor.{u} n) :=
  (interfaceEntityAdjunction.{u} n).leftAdjoint_preservesColimits

/-- As a left adjoint, `interfaceFunctor n` preserves finite colimits. -/
noncomputable instance instPreservesFiniteColimitsInterfaceFunctor (n : ℕ) :
    PreservesFiniteColimits (interfaceFunctor.{u} n) := inferInstance

/-- The underlying-entity forgetful functor `R_fin : FinProcess_n ⥤ FinSet` on `FintypeCat`. -/
abbrev finEntityFunctor (n : ℕ) : FinProcessNetwork.{u} n ⥤ FintypeCat.{u} where
  obj P := P.E
  map F := FintypeCat.homMk F.entityMap
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The finite-carrier adjunction `L_fin ⊣ R_fin` between `finInterfaceFunctor n` and
`finEntityFunctor n`. -/
noncomputable def finInterfaceEntityAdjunction (n : ℕ) :
    finInterfaceFunctor.{u} n ⊣ finEntityFunctor.{u} n :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X P ↦
        { toFun := fun F ↦ FintypeCat.homMk F.entityMap
          invFun := fun f ↦
            { entityMap := f, speciesMap := PEmpty.elim, comm := fun _ b ↦ PEmpty.elim b }
          left_inv := fun F ↦ by
            apply ProcessNetwork.hom_ext
            · rfl
            · funext b; exact PEmpty.elim b
          right_inv := fun _ ↦ by apply FintypeCat.hom_ext; intro _; rfl }
      homEquiv_naturality_left_symm := fun _ _ ↦ by
        apply ProcessNetwork.hom_ext
        · rfl
        · funext b; exact PEmpty.elim b
      homEquiv_naturality_right := fun _ _ ↦ by apply FintypeCat.hom_ext; intro _; rfl }

instance instIsLeftAdjointFinInterfaceFunctor (n : ℕ) :
    (finInterfaceFunctor.{u} n).IsLeftAdjoint :=
  ⟨finEntityFunctor.{u} n, ⟨finInterfaceEntityAdjunction.{u} n⟩⟩

noncomputable instance instPreservesColimitsOfSizeFinInterfaceFunctor (n : ℕ) :
    PreservesColimitsOfSize.{w, w'} (finInterfaceFunctor.{u} n) :=
  (finInterfaceEntityAdjunction.{u} n).leftAdjoint_preservesColimits

noncomputable instance instPreservesFiniteColimitsFinInterfaceFunctor (n : ℕ) :
    PreservesFiniteColimits (finInterfaceFunctor.{u} n) := inferInstance

/-! ### 4. The Symmetric Monoidal Double Category `Open_Double(Process_n)` (Theorem 4.13) -/

/-- The double category `Open_Double(Process_n)` whose objects are sets (`Type u`), vertical
1-morphisms are functions, horizontal 1-cells are open `n`-legged process networks, and 2-morphisms
are commuting cospan diagrams in `Process_n`. -/
abbrev OpenProcessDouble (n : ℕ) : Type (u + 1) :=
  StructuredCospanDouble (interfaceFunctor.{u} n)

/-- Pseudo double category structure on `Open_Double(Process_n)`. -/
noncomputable instance instPseudoDoubleCategoryOpenProcessDouble (n : ℕ) :
    PseudoDoubleCategory.{u, u, u + 1} (OpenProcessDouble.{u} n) :=
  StructuredCospanDouble.instPseudoDoubleCategory (interfaceFunctor.{u} n)

/-- Symmetric monoidal double category structure on `Open_Double(Process_n)`, derived from the
finite cocompleteness of `Process_n` and the fact that `interfaceFunctor n` has a right adjoint. -/
noncomputable instance instSymmetricMonoidalDoubleCategoryOpenProcessDouble (n : ℕ) :
    SymmetricMonoidalDoubleCategory.{u, u, u + 1} (OpenProcessDouble.{u} n) :=
  StructuredCospanDouble.symmetricMonoidalOfIsLeftAdjoint (interfaceFunctor.{u} n)

/-- The strict double category `Open_IsoDouble(Process_n)` whose horizontal 1-cells are
apex-isomorphism classes of open `n`-legged process networks. -/
abbrev OpenProcessIsoDouble (n : ℕ) : Type (u + 1) :=
  StructuredCospanIsoDouble (interfaceFunctor.{u} n)

/-- Strict double category structure on `Open_IsoDouble(Process_n)`. -/
noncomputable instance instStrictDoubleCategoryOpenProcessIsoDouble (n : ℕ) :
    StrictDoubleCategory.{0, u, u + 1} (OpenProcessIsoDouble.{u} n) :=
  StructuredCospanIsoDouble.instStrictDoubleCategory (interfaceFunctor.{u} n)

/-- The finite-set counterpart `Open_Double(FinProcess_n)` whose objects are finite sets in
`FintypeCat`, vertical 1-morphisms are functions between finite sets, and horizontal 1-cells are
finite open `n`-legged process networks. -/
abbrev FinOpenProcessDouble (n : ℕ) : Type (u + 1) :=
  StructuredCospanDouble (finInterfaceFunctor.{u} n)

noncomputable instance instPseudoDoubleCategoryFinOpenProcessDouble (n : ℕ) :
    PseudoDoubleCategory.{u, u, u + 1} (FinOpenProcessDouble.{u} n) :=
  StructuredCospanDouble.instPseudoDoubleCategory (finInterfaceFunctor.{u} n)

noncomputable instance instSymmetricMonoidalDoubleCategoryFinOpenProcessDouble (n : ℕ) :
    SymmetricMonoidalDoubleCategory.{u, u, u + 1} (FinOpenProcessDouble.{u} n) :=
  StructuredCospanDouble.symmetricMonoidalOfIsLeftAdjoint (finInterfaceFunctor.{u} n)

namespace OpenProcessNetwork

variable {n : ℕ} {X Y Z X' Y' Z' X'' Y'' : Type u}

/-- A 2-morphism in `Open_Double(Process_n)` from an open process network `M = (ℬ, X, Y, ℐ, 𝒪)` to
`M' = (ℬ', X', Y', ℐ', 𝒪')` over vertical functions `f : X ⟶ X'` and `g : Y ⟶ Y'` is a process
network morphism `η : ℬ ⟶ ℬ'` such that `ℐ ≫ η = L(f) ≫ ℐ'` and `𝒪 ≫ η = L(g) ≫ 𝒪'`. -/
abbrev TwoMorphism (M : OpenProcessNetwork.{u} n X Y) (f : X ⟶ X') (g : Y ⟶ Y')
    (M' : OpenProcessNetwork.{u} n X' Y') : Type u :=
  StructuredCospan.Sq M f g M'

namespace TwoMorphism

/-- Construct a 2-morphism `(f, η, g)` between open process networks `M` and `M'` from the
pointwise interface compatibility conditions
`η.entityMap (M.leftEntityMap x) = M'.leftEntityMap (f x)` and
`η.entityMap (M.rightEntityMap y) = M'.rightEntityMap (g y)`. -/
def ofMaps {M : OpenProcessNetwork.{u} n X Y} {M' : OpenProcessNetwork.{u} n X' Y'}
    (f : X → X') (g : Y → Y') (η : M.network ⟶ M'.network)
    (hI : ∀ x : X, η.entityMap (M.leftEntityMap x) = M'.leftEntityMap (f x))
    (hO : ∀ y : Y, η.entityMap (M.rightEntityMap y) = M'.rightEntityMap (g y)) :
    TwoMorphism M (↾f) (↾g) M' where
  hom := η
  w_inl := by
    ext x
    · exact hI x
    · exact PEmpty.elim x
  w_inr := by
    ext y
    · exact hO y
    · exact PEmpty.elim y

@[simp] theorem ofMaps_hom {M : OpenProcessNetwork.{u} n X Y}
    {M' : OpenProcessNetwork.{u} n X' Y'} (f : X → X') (g : Y → Y') (η : M.network ⟶ M'.network)
    (hI : ∀ x : X, η.entityMap (M.leftEntityMap x) = M'.leftEntityMap (f x))
    (hO : ∀ y : Y, η.entityMap (M.rightEntityMap y) = M'.rightEntityMap (g y)) :
    (ofMaps f g η hI hO).hom = η := rfl

end TwoMorphism

end OpenProcessNetwork

section Theorem413Verification

variable (n : ℕ) {X Y Z X' Y' Z' X'' Y'' : Type u}

/-- In `Open_Double(Process_n)`, horizontal 1-cells from `X` to `Y` are open process networks
`OpenProcessNetwork n X Y`. -/
theorem openProcessDouble_pro_eq (X Y : Type u) :
    PseudoDoubleCategory.Pro (D := OpenProcessDouble.{u} n) (.mk X) (.mk Y) =
      OpenProcessNetwork.{u} n X Y := rfl

/-- In `Open_Double(Process_n)`, 2-morphisms are commuting cospan triples
`OpenProcessNetwork.TwoMorphism M f g M'`. -/
theorem openProcessDouble_sq_eq (M : OpenProcessNetwork.{u} n X Y) (f : X ⟶ X') (g : Y ⟶ Y')
    (M' : OpenProcessNetwork.{u} n X' Y') :
    PseudoDoubleCategory.Sq (D := OpenProcessDouble.{u} n) (a := .mk X) (b := .mk Y)
      (a' := .mk X') (b' := .mk Y') M f g M' =
      OpenProcessNetwork.TwoMorphism M f g M' := rfl

/-- Vertical composition of 1-morphisms in `Open_Double(Process_n)` is standard function
composition in `Set`. -/
theorem openProcessDouble_vComp_eq (f : X ⟶ X') (f' : X' ⟶ X'') :
    CategoryStruct.comp (obj := OpenProcessDouble.{u} n) (X := .mk X) (Y := .mk X')
      (Z := .mk X'') f f' = (f ≫ f' : X ⟶ X'') := rfl

/-- Horizontal composition of open process networks `M : L(X) ⟶ ℬ ⟵ L(Y)` and
`N : L(Y) ⟶ 𝒜 ⟵ L(Z)` in `Open_Double(Process_n)` has apex given by the pushout `ℬ +_{L(Y)} 𝒜` in
`Process_n`. -/
theorem openProcessDouble_hComp_apex (M : OpenProcessNetwork.{u} n X Y)
    (N : OpenProcessNetwork.{u} n Y Z) :
    (PseudoDoubleCategory.hComp (D := OpenProcessDouble.{u} n)
      (a := .mk X) (b := .mk Y) (c := .mk Z) M N).apex = pushout M.inr N.inl := rfl

/-- Horizontal composition of 2-morphisms `α₁` and `α₂` in `Open_Double(Process_n)` is given by
the universal pushout morphism `η₁ +_{L(g)} η₂` on the pushout process networks. -/
theorem openProcessDouble_hCompSq_hom {M : OpenProcessNetwork.{u} n X Y}
    {N : OpenProcessNetwork.{u} n Y Z} {M' : OpenProcessNetwork.{u} n X' Y'}
    {N' : OpenProcessNetwork.{u} n Y' Z'} {f : X ⟶ X'} {g : Y ⟶ Y'} {h : Z ⟶ Z'}
    (α₁ : OpenProcessNetwork.TwoMorphism M f g M')
    (α₂ : OpenProcessNetwork.TwoMorphism N g h N') :
    (PseudoDoubleCategory.hCompSq (D := OpenProcessDouble.{u} n)
      (a := .mk X) (b := .mk Y) (c := .mk Z) (a' := .mk X') (b' := .mk Y') (c' := .mk Z')
      α₁ α₂).hom =
      pushout.desc (α₁.hom ≫ pushout.inl M'.inr N'.inl)
        (α₂.hom ≫ pushout.inr M'.inr N'.inl)
        (by rw [α₁.w_inr_assoc, pushout.condition, ← Category.assoc, ← α₂.w_inl, Category.assoc]) :=
  rfl

/-- Vertical composition of 2-morphisms `(f, η, g)` and `(f', η', g')` in
`Open_Double(Process_n)` has apex morphism `η ≫ η'`. -/
theorem openProcessDouble_vCompSq_hom {M : OpenProcessNetwork.{u} n X Y}
    {M' : OpenProcessNetwork.{u} n X' Y'} {M'' : OpenProcessNetwork.{u} n X'' Y''}
    {f : X ⟶ X'} {g : Y ⟶ Y'} {f' : X' ⟶ X''} {g' : Y' ⟶ Y''}
    (α : OpenProcessNetwork.TwoMorphism M f g M')
    (β : OpenProcessNetwork.TwoMorphism M' f' g' M'') :
    (PseudoDoubleCategory.vCompSq (D := OpenProcessDouble.{u} n)
      (a := .mk X) (b := .mk Y) (a' := .mk X') (b' := .mk Y') (a'' := .mk X'') (b'' := .mk Y'')
      α β).hom = α.hom ≫ β.hom := rfl

/-- The monoidal product of two objects `X₁` and `X₂` in `Open_Double(Process_n)` is their
coproduct `X₁ ⨿ X₂` in `Set`. -/
theorem openProcessDouble_tensorObj_as (X₁ X₂ : Type u) :
    (SymmetricMonoidalDoubleCategory.tensorObj (D := OpenProcessDouble.{u} n)
      (.mk X₁) (.mk X₂)).as = (X₁ ⨿ X₂) := rfl

/-- The monoidal product of two vertical 1-morphisms `f₁ : X₁ ⟶ Y₁` and `f₂ : X₂ ⟶ Y₂` in
`Open_Double(Process_n)` is `coprod.map f₁ f₂`. -/
theorem openProcessDouble_tensorHom {X₁ Y₁ X₂ Y₂ : Type u} (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) :
    SymmetricMonoidalDoubleCategory.tensorHom (D := OpenProcessDouble.{u} n)
      (a₁ := .mk X₁) (a₁' := .mk Y₁) (a₂ := .mk X₂) (a₂' := .mk Y₂) f₁ f₂ =
      coprod.map f₁ f₂ := rfl

/-- The monoidal product of two horizontal 1-cells `M₁` and `M₂` in `Open_Double(Process_n)` has
apex `M₁.apex ⨿ M₂.apex` in `Process_n`. -/
theorem openProcessDouble_tensorPro_apex {X₁ Y₁ X₂ Y₂ : Type u}
    (M₁ : OpenProcessNetwork.{u} n X₁ Y₁) (M₂ : OpenProcessNetwork.{u} n X₂ Y₂) :
    (SymmetricMonoidalDoubleCategory.tensorPro (D := OpenProcessDouble.{u} n)
      (a₁ := .mk X₁) (b₁ := .mk Y₁) (a₂ := .mk X₂) (b₂ := .mk Y₂) M₁ M₂).apex =
      (M₁.apex ⨿ M₂.apex) := rfl

/-- The monoidal product of two 2-morphisms `α₁` and `α₂` in `Open_Double(Process_n)` has apex
morphism `coprod.map α₁.hom α₂.hom`. -/
theorem openProcessDouble_tensorSq_hom {X₁ Y₁ X₁' Y₁' X₂ Y₂ X₂' Y₂' : Type u}
    {M₁ : OpenProcessNetwork.{u} n X₁ Y₁} {M₁' : OpenProcessNetwork.{u} n X₁' Y₁'}
    {M₂ : OpenProcessNetwork.{u} n X₂ Y₂} {M₂' : OpenProcessNetwork.{u} n X₂' Y₂'}
    {f₁ : X₁ ⟶ X₁'} {g₁ : Y₁ ⟶ Y₁'} {f₂ : X₂ ⟶ X₂'} {g₂ : Y₂ ⟶ Y₂'}
    (α₁ : OpenProcessNetwork.TwoMorphism M₁ f₁ g₁ M₁')
    (α₂ : OpenProcessNetwork.TwoMorphism M₂ f₂ g₂ M₂') :
    (SymmetricMonoidalDoubleCategory.tensorSq (D := OpenProcessDouble.{u} n)
      (a₁ := .mk X₁) (b₁ := .mk Y₁) (a₁' := .mk X₁') (b₁' := .mk Y₁')
      (a₂ := .mk X₂) (b₂ := .mk Y₂) (a₂' := .mk X₂') (b₂' := .mk Y₂') α₁ α₂).hom =
      coprod.map α₁.hom α₂.hom := rfl

/-- The monoidal unit in `Open_Double(Process_n)` is the initial object `⊥_ (Type u)`. -/
theorem openProcessDouble_tensorUnit_as :
    (SymmetricMonoidalDoubleCategory.tensorUnit (D := OpenProcessDouble.{u} n)).as =
      (⊥_ (Type u)) := rfl

/-- The symmetry braiding on objects in `Open_Double(Process_n)` is the canonical coproduct
braiding `X₁ ⨿ X₂ ≅ X₂ ⨿ X₁`. -/
theorem openProcessDouble_braiding_hom (X₁ X₂ : Type u) :
    (SymmetricMonoidalDoubleCategory.braiding (D := OpenProcessDouble.{u} n)
      (.mk X₁) (.mk X₂)).hom = (coprod.braiding X₁ X₂).hom := rfl

/-- The middle-four interchange law in `Open_Double(Process_n)`: horizontal composition of vertical
composites of 2-morphisms agrees with the vertical composite of their horizontal composites,
expressing compatibility between compositionality and iterated zooming-out/zooming-in. -/
theorem openProcessDouble_interchange {X₀ Y₀ Z₀ X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Type u}
    {M₀ : OpenProcessNetwork.{u} n X₀ Y₀} {M₁ : OpenProcessNetwork.{u} n X₁ Y₁}
    {M₂ : OpenProcessNetwork.{u} n X₂ Y₂}
    {N₀ : OpenProcessNetwork.{u} n Y₀ Z₀} {N₁ : OpenProcessNetwork.{u} n Y₁ Z₁}
    {N₂ : OpenProcessNetwork.{u} n Y₂ Z₂}
    {u₁ : X₀ ⟶ X₁} {v₁ : Y₀ ⟶ Y₁} {w₁ : Z₀ ⟶ Z₁}
    {u₂ : X₁ ⟶ X₂} {v₂ : Y₁ ⟶ Y₂} {w₂ : Z₁ ⟶ Z₂}
    (α₁ : OpenProcessNetwork.TwoMorphism M₀ u₁ v₁ M₁)
    (α₂ : OpenProcessNetwork.TwoMorphism M₁ u₂ v₂ M₂)
    (γ₁ : OpenProcessNetwork.TwoMorphism N₀ v₁ w₁ N₁)
    (γ₂ : OpenProcessNetwork.TwoMorphism N₁ v₂ w₂ N₂) :
    (α₁.vComp α₂).hComp (γ₁.vComp γ₂) = (α₁.hComp γ₁).vComp (α₂.hComp γ₂) :=
  PseudoDoubleCategory.interchange (D := OpenProcessDouble.{u} n)
    (a₀ := .mk X₀) (b₀ := .mk Y₀) (c₀ := .mk Z₀)
    (a₁ := .mk X₁) (b₁ := .mk Y₁) (c₁ := .mk Z₁)
    (a₂ := .mk X₂) (b₂ := .mk Y₂) (c₂ := .mk Z₂) α₁ α₂ γ₁ γ₂

end Theorem413Verification

/-! ### 5. Explicit Pushouts of Process Networks Along Interfaces (Lemma 4.14) -/

/-- The relation on `E₁ ⊕ E₂` identifying `Sum.inl (O₁ y)` with `Sum.inr (I₂ y)` for each interface
element `y : Y`. -/
inductive InterfaceEntityRel {E₁ E₂ Y : Type u} (O₁ : Y → E₁) (I₂ : Y → E₂) :
    E₁ ⊕ E₂ → E₁ ⊕ E₂ → Prop
  | glue (y : Y) : InterfaceEntityRel O₁ I₂ (Sum.inl (O₁ y)) (Sum.inr (I₂ y))

/-- The explicit pushout entity set `E₁ +_{O₁, Y, I₂} E₂` obtained by taking the quotient of
`E₁ ⊕ E₂` by `InterfaceEntityRel O₁ I₂`. -/
def InterfaceEntityPushout {E₁ E₂ Y : Type u} (O₁ : Y → E₁) (I₂ : Y → E₂) : Type u :=
  Quot (InterfaceEntityRel O₁ I₂)

namespace InterfaceEntityPushout

variable {E₁ E₂ Y Q : Type u} {O₁ : Y → E₁} {I₂ : Y → E₂}

/-- The left canonical map `j₁ : E₁ → E₁ +_{O₁, Y, I₂} E₂`, `x ↦ [(x, E₁)]`. -/
def j₁ (e₁ : E₁) : InterfaceEntityPushout O₁ I₂ := Quot.mk _ (Sum.inl e₁)

/-- The right canonical map `j₂ : E₂ → E₁ +_{O₁, Y, I₂} E₂`, `x ↦ [(x, E₂)]`. -/
def j₂ (e₂ : E₂) : InterfaceEntityPushout O₁ I₂ := Quot.mk _ (Sum.inr e₂)

/-- For every `y : Y`, the interface entities `O₁ y` and `I₂ y` are identified in
`InterfaceEntityPushout O₁ I₂`. -/
theorem j₁_eq_j₂ (y : Y) : j₁ (O₁ := O₁) (I₂ := I₂) (O₁ y) = j₂ (I₂ y) :=
  Quot.sound (InterfaceEntityRel.glue y)

theorem j₁_comp_eq_j₂_comp :
    (j₁ (O₁ := O₁) (I₂ := I₂)) ∘ O₁ = (j₂ (O₁ := O₁) (I₂ := I₂)) ∘ I₂ := by
  funext y; exact j₁_eq_j₂ y

/-- Universal descender on `InterfaceEntityPushout O₁ I₂` induced by maps `f₁ : E₁ → Q` and
`f₂ : E₂ → Q` agreeing on `Y`. -/
def desc (f₁ : E₁ → Q) (f₂ : E₂ → Q) (h : ∀ y : Y, f₁ (O₁ y) = f₂ (I₂ y)) :
    InterfaceEntityPushout O₁ I₂ → Q :=
  Quot.lift (Sum.elim f₁ f₂) (by rintro _ _ ⟨y⟩; exact h y)

@[simp] theorem desc_j₁ (f₁ : E₁ → Q) (f₂ : E₂ → Q) (h : ∀ y : Y, f₁ (O₁ y) = f₂ (I₂ y))
    (e₁ : E₁) : desc f₁ f₂ h (j₁ e₁) = f₁ e₁ := rfl

@[simp] theorem desc_j₂ (f₁ : E₁ → Q) (f₂ : E₂ → Q) (h : ∀ y : Y, f₁ (O₁ y) = f₂ (I₂ y))
    (e₂ : E₂) : desc f₁ f₂ h (j₂ e₂) = f₂ e₂ := rfl

@[simp] theorem desc_comp_j₁ (f₁ : E₁ → Q) (f₂ : E₂ → Q) (h : ∀ y : Y, f₁ (O₁ y) = f₂ (I₂ y)) :
    desc f₁ f₂ h ∘ j₁ = f₁ := rfl

@[simp] theorem desc_comp_j₂ (f₁ : E₁ → Q) (f₂ : E₂ → Q) (h : ∀ y : Y, f₁ (O₁ y) = f₂ (I₂ y)) :
    desc f₁ f₂ h ∘ j₂ = f₂ := rfl

/-- Two functions out of `InterfaceEntityPushout O₁ I₂` are equal if they agree on `j₁` and `j₂`. -/
theorem hom_ext {g₁ g₂ : InterfaceEntityPushout O₁ I₂ → Q}
    (h₁ : ∀ e₁ : E₁, g₁ (j₁ e₁) = g₂ (j₁ e₁))
    (h₂ : ∀ e₂ : E₂, g₁ (j₂ e₂) = g₂ (j₂ e₂)) : g₁ = g₂ := by
  funext x
  refine Quot.inductionOn x ?_
  rintro (e₁ | e₂)
  · exact h₁ e₁
  · exact h₂ e₂

end InterfaceEntityPushout

section ExplicitInterfacePushout

variable {n : ℕ} {Y : Type u} {P₁ P₂ : ProcessNetwork.{u} n}

/-- The explicit pushout process network `ℬ₁ +_{𝒪₁, L(Y), ℐ₂} ℬ₂ = (E, B, {l_i}_n)` of two
process networks `P₁` and `P₂` along interface morphisms `O₁ : L(Y) ⟶ P₁` and `I₂ : L(Y) ⟶ P₂`,
with:
* `E = P₁.E +_{O₁, Y, I₂} P₂.E`,
* `B = P₁.B ⊕ P₂.B`,
* `l_i(Sum.inl b₁) = 𝔹[j₁](P₁.leg i b₁)` and `l_i(Sum.inr b₂) = 𝔹[j₂](P₂.leg i b₂)`. -/
noncomputable abbrev explicitInterfacePushout (O₁ : (interfaceFunctor.{u} n).obj Y ⟶ P₁)
    (I₂ : (interfaceFunctor.{u} n).obj Y ⟶ P₂) : ProcessNetwork.{u} n where
  E := InterfaceEntityPushout O₁.entityMap I₂.entityMap
  B := P₁.B ⊕ P₂.B
  leg i := Sum.elim
    (fun b₁ ↦ BoolFreeMonoid.map InterfaceEntityPushout.j₁ (P₁.leg i b₁))
    (fun b₂ ↦ BoolFreeMonoid.map InterfaceEntityPushout.j₂ (P₂.leg i b₂))

@[simp] theorem explicitInterfacePushout_leg_inl (O₁ : (interfaceFunctor.{u} n).obj Y ⟶ P₁)
    (I₂ : (interfaceFunctor.{u} n).obj Y ⟶ P₂) (i : Fin n) (b₁ : P₁.B) :
    (explicitInterfacePushout O₁ I₂).leg i (Sum.inl b₁) =
      BoolFreeMonoid.map InterfaceEntityPushout.j₁ (P₁.leg i b₁) := rfl

@[simp] theorem explicitInterfacePushout_leg_inr (O₁ : (interfaceFunctor.{u} n).obj Y ⟶ P₁)
    (I₂ : (interfaceFunctor.{u} n).obj Y ⟶ P₂) (i : Fin n) (b₂ : P₂.B) :
    (explicitInterfacePushout O₁ I₂).leg i (Sum.inr b₂) =
      BoolFreeMonoid.map InterfaceEntityPushout.j₂ (P₂.leg i b₂) := rfl

/-- The left canonical pushout morphism `π₁ : P₁ ⟶ explicitInterfacePushout O₁ I₂`. -/
noncomputable abbrev explicitInterfacePushoutInl (O₁ : (interfaceFunctor.{u} n).obj Y ⟶ P₁)
    (I₂ : (interfaceFunctor.{u} n).obj Y ⟶ P₂) : P₁ ⟶ explicitInterfacePushout O₁ I₂ where
  entityMap := InterfaceEntityPushout.j₁
  speciesMap := Sum.inl
  comm _ _ := rfl

/-- The right canonical pushout morphism `π₂ : P₂ ⟶ explicitInterfacePushout O₁ I₂`. -/
noncomputable abbrev explicitInterfacePushoutInr (O₁ : (interfaceFunctor.{u} n).obj Y ⟶ P₁)
    (I₂ : (interfaceFunctor.{u} n).obj Y ⟶ P₂) : P₂ ⟶ explicitInterfacePushout O₁ I₂ where
  entityMap := InterfaceEntityPushout.j₂
  speciesMap := Sum.inr
  comm _ _ := rfl

/-- The pushout square `O₁ ≫ explicitInterfacePushoutInl O₁ I₂ =
I₂ ≫ explicitInterfacePushoutInr O₁ I₂` commutes in `Process_n`. -/
theorem explicitInterfacePushout_condition (O₁ : (interfaceFunctor.{u} n).obj Y ⟶ P₁)
    (I₂ : (interfaceFunctor.{u} n).obj Y ⟶ P₂) :
    O₁ ≫ explicitInterfacePushoutInl O₁ I₂ = I₂ ≫ explicitInterfacePushoutInr O₁ I₂ := by
  ext y
  · exact InterfaceEntityPushout.j₁_eq_j₂ y
  · exact PEmpty.elim y

/-- The universal descender `θ : explicitInterfacePushout O₁ I₂ ⟶ Q` for any process network `Q`
and morphisms `f₁ : P₁ ⟶ Q`, `f₂ : P₂ ⟶ Q` satisfying `O₁ ≫ f₁ = I₂ ≫ f₂`. -/
noncomputable abbrev explicitInterfacePushoutDesc {Q : ProcessNetwork.{u} n}
    (O₁ : (interfaceFunctor.{u} n).obj Y ⟶ P₁) (I₂ : (interfaceFunctor.{u} n).obj Y ⟶ P₂)
    (f₁ : P₁ ⟶ Q) (f₂ : P₂ ⟶ Q) (h : O₁ ≫ f₁ = I₂ ≫ f₂) :
    explicitInterfacePushout O₁ I₂ ⟶ Q where
  entityMap := InterfaceEntityPushout.desc f₁.entityMap f₂.entityMap
    (fun y ↦ congr_fun (congr_arg ProcessNetwork.Hom.entityMap h) y)
  speciesMap := Sum.elim f₁.speciesMap f₂.speciesMap
  comm i b := by
    cases b with
    | inl b₁ =>
      erw [← BoolFreeMonoid.map_comp]
      exact f₁.comm i b₁
    | inr b₂ =>
      erw [← BoolFreeMonoid.map_comp]
      exact f₂.comm i b₂

@[simp] theorem explicitInterfacePushoutInl_desc {Q : ProcessNetwork.{u} n}
    (O₁ : (interfaceFunctor.{u} n).obj Y ⟶ P₁) (I₂ : (interfaceFunctor.{u} n).obj Y ⟶ P₂)
    (f₁ : P₁ ⟶ Q) (f₂ : P₂ ⟶ Q) (h : O₁ ≫ f₁ = I₂ ≫ f₂) :
    explicitInterfacePushoutInl O₁ I₂ ≫ explicitInterfacePushoutDesc O₁ I₂ f₁ f₂ h = f₁ := by
  ext x <;> rfl

@[simp] theorem explicitInterfacePushoutInr_desc {Q : ProcessNetwork.{u} n}
    (O₁ : (interfaceFunctor.{u} n).obj Y ⟶ P₁) (I₂ : (interfaceFunctor.{u} n).obj Y ⟶ P₂)
    (f₁ : P₁ ⟶ Q) (f₂ : P₂ ⟶ Q) (h : O₁ ≫ f₁ = I₂ ≫ f₂) :
    explicitInterfacePushoutInr O₁ I₂ ≫ explicitInterfacePushoutDesc O₁ I₂ f₁ f₂ h = f₂ := by
  ext x <;> rfl

/-- Two morphisms out of `explicitInterfacePushout O₁ I₂` are equal whenever their precompositions
with `explicitInterfacePushoutInl` and `explicitInterfacePushoutInr` agree. -/
theorem explicitInterfacePushout_hom_ext {Q : ProcessNetwork.{u} n}
    {O₁ : (interfaceFunctor.{u} n).obj Y ⟶ P₁} {I₂ : (interfaceFunctor.{u} n).obj Y ⟶ P₂}
    {m₁ m₂ : explicitInterfacePushout O₁ I₂ ⟶ Q}
    (h₁ : explicitInterfacePushoutInl O₁ I₂ ≫ m₁ = explicitInterfacePushoutInl O₁ I₂ ≫ m₂)
    (h₂ : explicitInterfacePushoutInr O₁ I₂ ≫ m₁ = explicitInterfacePushoutInr O₁ I₂ ≫ m₂) :
    m₁ = m₂ := by
  refine ProcessNetwork.hom_ext ?_ ?_
  · exact InterfaceEntityPushout.hom_ext
      (fun e₁ ↦ congr_fun (congr_arg ProcessNetwork.Hom.entityMap h₁) e₁)
      (fun e₂ ↦ congr_fun (congr_arg ProcessNetwork.Hom.entityMap h₂) e₂)
  · funext b; rcases b with b₁ | b₂
    · exact congr_fun (congr_arg ProcessNetwork.Hom.speciesMap h₁) b₁
    · exact congr_fun (congr_arg ProcessNetwork.Hom.speciesMap h₂) b₂

/-- The pushout cocone `(explicitInterfacePushout O₁ I₂, π₁, π₂)` is a colimit cocone in
`Process_n`. -/
noncomputable def isColimitExplicitInterfacePushoutCocone
    (O₁ : (interfaceFunctor.{u} n).obj Y ⟶ P₁) (I₂ : (interfaceFunctor.{u} n).obj Y ⟶ P₂) :
    IsColimit (PushoutCocone.mk (explicitInterfacePushoutInl O₁ I₂)
      (explicitInterfacePushoutInr O₁ I₂) (explicitInterfacePushout_condition O₁ I₂)) :=
  PushoutCocone.IsColimit.mk _
    (fun s ↦ explicitInterfacePushoutDesc O₁ I₂ s.inl s.inr s.condition)
    (fun s ↦ explicitInterfacePushoutInl_desc O₁ I₂ s.inl s.inr s.condition)
    (fun s ↦ explicitInterfacePushoutInr_desc O₁ I₂ s.inl s.inr s.condition)
    (fun s _ hm₁ hm₂ ↦ explicitInterfacePushout_hom_ext
      (hm₁.trans (explicitInterfacePushoutInl_desc O₁ I₂ s.inl s.inr s.condition).symm)
      (hm₂.trans (explicitInterfacePushoutInr_desc O₁ I₂ s.inl s.inr s.condition).symm))

/-- The square formed by `O₁`, `I₂`, `explicitInterfacePushoutInl O₁ I₂`, and
`explicitInterfacePushoutInr O₁ I₂` is a pushout square in `Process_n`. -/
theorem isPushout_explicitInterfacePushout (O₁ : (interfaceFunctor.{u} n).obj Y ⟶ P₁)
    (I₂ : (interfaceFunctor.{u} n).obj Y ⟶ P₂) :
    IsPushout O₁ I₂ (explicitInterfacePushoutInl O₁ I₂) (explicitInterfacePushoutInr O₁ I₂) :=
  IsPushout.of_isColimit (isColimitExplicitInterfacePushoutCocone O₁ I₂)

/-- The canonical isomorphism `pushout O₁ I₂ ≅ explicitInterfacePushout O₁ I₂` in `Process_n`
identifying the categorical pushout with the explicit construction of Lemma 4.14. -/
noncomputable def explicitInterfacePushoutIso (O₁ : (interfaceFunctor.{u} n).obj Y ⟶ P₁)
    (I₂ : (interfaceFunctor.{u} n).obj Y ⟶ P₂) :
    pushout O₁ I₂ ≅ explicitInterfacePushout O₁ I₂ :=
  colimit.isoColimitCocone ⟨_, isColimitExplicitInterfacePushoutCocone O₁ I₂⟩

@[reassoc (attr := simp)]
theorem inl_explicitInterfacePushoutIso_hom (O₁ : (interfaceFunctor.{u} n).obj Y ⟶ P₁)
    (I₂ : (interfaceFunctor.{u} n).obj Y ⟶ P₂) :
    pushout.inl O₁ I₂ ≫ (explicitInterfacePushoutIso O₁ I₂).hom =
      explicitInterfacePushoutInl O₁ I₂ :=
  colimit.isoColimitCocone_ι_hom _ WalkingSpan.left

@[reassoc (attr := simp)]
theorem inr_explicitInterfacePushoutIso_hom (O₁ : (interfaceFunctor.{u} n).obj Y ⟶ P₁)
    (I₂ : (interfaceFunctor.{u} n).obj Y ⟶ P₂) :
    pushout.inr O₁ I₂ ≫ (explicitInterfacePushoutIso O₁ I₂).hom =
      explicitInterfacePushoutInr O₁ I₂ :=
  colimit.isoColimitCocone_ι_hom _ WalkingSpan.right

@[reassoc (attr := simp)]
theorem inl_explicitInterfacePushoutIso_inv (O₁ : (interfaceFunctor.{u} n).obj Y ⟶ P₁)
    (I₂ : (interfaceFunctor.{u} n).obj Y ⟶ P₂) :
    explicitInterfacePushoutInl O₁ I₂ ≫ (explicitInterfacePushoutIso O₁ I₂).inv =
      pushout.inl O₁ I₂ :=
  colimit.isoColimitCocone_ι_inv ⟨_, isColimitExplicitInterfacePushoutCocone O₁ I₂⟩
    WalkingSpan.left

@[reassoc (attr := simp)]
theorem inr_explicitInterfacePushoutIso_inv (O₁ : (interfaceFunctor.{u} n).obj Y ⟶ P₁)
    (I₂ : (interfaceFunctor.{u} n).obj Y ⟶ P₂) :
    explicitInterfacePushoutInr O₁ I₂ ≫ (explicitInterfacePushoutIso O₁ I₂).inv =
      pushout.inr O₁ I₂ :=
  colimit.isoColimitCocone_ι_inv ⟨_, isColimitExplicitInterfacePushoutCocone O₁ I₂⟩
    WalkingSpan.right

end ExplicitInterfacePushout

namespace OpenProcessNetwork

variable {n : ℕ} {X Y Z X' Y' Z' X₁ Y₁ X₂ Y₂ : Type u}

/-- Explicit horizontal composition `M.explicitComp N` of two open process networks
`M = (ℬ₁, X, Y, ℐ₁, 𝒪₁)` and `N = (ℬ₂, Y, Z, ℐ₂, 𝒪₂)` computed via `explicitInterfacePushout`. -/
noncomputable abbrev explicitComp (M : OpenProcessNetwork.{u} n X Y)
    (N : OpenProcessNetwork.{u} n Y Z) : OpenProcessNetwork.{u} n X Z where
  apex := explicitInterfacePushout M.inr N.inl
  inl := M.inl ≫ explicitInterfacePushoutInl M.inr N.inl
  inr := N.inr ≫ explicitInterfacePushoutInr M.inr N.inl

/-- The canonical `ApexIso` between the categorical horizontal composite `M.hComp N` and the
explicit horizontal composite `M.explicitComp N`. -/
noncomputable def hCompApexIsoExplicitComp (M : OpenProcessNetwork.{u} n X Y)
    (N : OpenProcessNetwork.{u} n Y Z) :
    StructuredCospan.ApexIso (M.hComp N) (M.explicitComp N) where
  iso := explicitInterfacePushoutIso M.inr N.inl
  w_inl := by simp
  w_inr := by simp

/-- Explicit monoidal product `M₁.explicitTensor M₂` of two open process networks
`M₁ = (ℬ₁, X₁, Y₁, ℐ₁, 𝒪₁)` and `M₂ = (ℬ₂, X₂, Y₂, ℐ₂, 𝒪₂)` computed via the explicit disjoint
union `ProcessNetwork.coprod` over `X₁ ⊕ X₂` and `Y₁ ⊕ Y₂`. -/
noncomputable abbrev explicitTensor (M₁ : OpenProcessNetwork.{u} n X₁ Y₁)
    (M₂ : OpenProcessNetwork.{u} n X₂ Y₂) :
    OpenProcessNetwork.{u} n (X₁ ⊕ X₂) (Y₁ ⊕ Y₂) :=
  ofMaps (ProcessNetwork.coprod M₁.network M₂.network)
    (Sum.elim (Sum.inl ∘ M₁.leftEntityMap) (Sum.inr ∘ M₂.leftEntityMap))
    (Sum.elim (Sum.inl ∘ M₁.rightEntityMap) (Sum.inr ∘ M₂.rightEntityMap))

/-- Explicit horizontal composition of two 2-morphisms `α₁ : M ⟹ M'` and `α₂ : N ⟹ N'` sharing a
middle vertical map `g : Y ⟶ Y'`, acting on `explicitComp`. -/
noncomputable abbrev TwoMorphism.explicitHComp {M : OpenProcessNetwork.{u} n X Y}
    {N : OpenProcessNetwork.{u} n Y Z} {M' : OpenProcessNetwork.{u} n X' Y'}
    {N' : OpenProcessNetwork.{u} n Y' Z'} {f : X ⟶ X'} {g : Y ⟶ Y'} {h : Z ⟶ Z'}
    (α₁ : TwoMorphism M f g M') (α₂ : TwoMorphism N g h N') :
    TwoMorphism (M.explicitComp N) f h (M'.explicitComp N') where
  hom := explicitInterfacePushoutDesc M.inr N.inl
    (α₁.hom ≫ explicitInterfacePushoutInl M'.inr N'.inl)
    (α₂.hom ≫ explicitInterfacePushoutInr M'.inr N'.inl)
    (by
      rw [α₁.w_inr_assoc, explicitInterfacePushout_condition, ← Category.assoc, ← α₂.w_inl,
        Category.assoc])
  w_inl := by
    rw [Category.assoc, explicitInterfacePushoutInl_desc, ← Category.assoc, α₁.w_inl,
      Category.assoc]
  w_inr := by
    rw [Category.assoc, explicitInterfacePushoutInr_desc, ← Category.assoc, α₂.w_inr,
      Category.assoc]

end OpenProcessNetwork


end Papers.arxiv_2410_18024
