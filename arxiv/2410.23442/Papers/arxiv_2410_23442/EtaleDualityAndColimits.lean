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

public import PaperLib.Logic.NonClassical.PriestleyDuality
public import Papers.arxiv_2410_23442.OrderedLocalHomeo
public import Papers.arxiv_2410_23442.StonePresheaves
public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Opposites
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
public import Mathlib.CategoryTheory.Limits.Shapes.Images
public import Mathlib.CategoryTheory.CommSq
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Limits.Types.Images
public import Mathlib.Topology.Category.Profinite.Limits

/-!
# Étale Duality, Stone Copresheaves, Finite Limits, and Finite Colimits

This module formalizes Section 4.2 (`main.tex` lines 538–673,
completing Figure 1 at lines 426–452 and formalizing Figure 2 at lines 642–660) of Kuznetsov
Evgeny, *Étale algebras over finite Heyting algebras*, `arXiv:2410.23442v1`, under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Subfunctors, categorical images, and clopen subpresheaves (`main.tex` lines 540–549,
  569–572)**: subfunctors (`Subfunctor`), universal epi-mono categorical image factorizations
  (`IsCategoricalImageFactorization`) and their set-theoretic realization in `Type u`
  (`setImage_isCategoricalImageFactorization`), and clopen subpresheaves (`ClopenSubpresheaf`) of
  a Stone copresheaf $F : X \to \mathbf{S}$ together with the order isomorphism
  `clopenUpperSetGrothendieckOrderIsoClopenSubpresheaf` identifying clopen upsets of $\int F$ with
  clopen subpresheaves of $F$.
- **Étaleness of Grothendieck projections and the Figure 1 equivalence cycle
  (`\label{StonePresheavesOnSierpinskiToEtaleVariety}`, `main.tex` lines 426–452, 551–600)**:
  surjectivity and étaleness of restriction to principal upsets ${\uparrow}x$ in a finite Esakia
  space (`isEtaleHeytingHom_comap_Ici_finite`), evaluation morphisms `(m_{x,\xi})_E` and `m_{x,\xi}`
  (`grothendieckSectionEsakiaHom`, `grothendieckEvalHom`), injectivity of the product evaluation
  map and étaleness of $\pi_F^* : H_X \to H(\int F)$ (`isEtaleHeytingHom_grothendieckProj`),
  equivalence of `IsEtaleHeytingHom` and `ValidatesEtaleAxiom` over finite $H$
  (`isEtaleHeytingHom_iff_validatesEtaleAxiom`), equivalence $\mathbf{\acute{E}t}(H) \simeq
  \mathcal{V}_{(\acute{E}t)_H}$ (`etaleEquivAxiomAlg`), and dual equivalences of
  $\mathbf{\acute{E}t}(H)$ with $\mathbf{S}^{X_H}$ and $\mathbf{LH}_{\mathbf{E}}/X_H$
  (`stonePresheafDualEquivEtaleHeytingAlgOfEsakia`, `stonePresheafDualEquivEtaleHeytingAlg`,
  `esakiaLocalHomeoDualEquivEtaleHeytingAlgOfEsakia`, `esakiaLocalHomeoDualEquivEtaleHeytingAlg`).
- **Finite limits in $\mathbf{LH}_{\mathbf{E}}/X$ and finite colimits in $\mathbf{\acute{E}t}(H)$
  (`\label{pushout-corrolary}`,
  `main.tex` lines 604–672 and Figure 2)**: full and faithful forgetful functors to Priestley and
  ordered topological spaces over $X$ (`esakiaLocalHomeoToOverPriestley`,
  `esakiaLocalHomeoToOverPartOrdTop`), preservation of terminal objects and pullbacks (`Figure 2`)
  and hence all finite limits (`instPreservesFiniteLimitsEsakiaLocalHomeoToOverPriestley`,
  `instPreservesFiniteLimitsEsakiaLocalHomeoToOverPartOrdTop`), preservation of finite colimits
  by $\mathbf{\acute{E}t}(H) \to H / \mathbf{BddDistLat}$
  (`instPreservesFiniteColimitsEtaleToUnderBddDistLat`) and connected finite colimits in
  $\mathbf{BddDistLat}$ (`instPreservesConnectedFiniteColimitsEtaleToBddDistLat`), and computation
  of binary coproducts in $\mathbf{\acute{E}t}(H)$ as pushouts in $\mathbf{BddDistLat}$
  (`etaleCoprodIsPushoutInBddDistLat`, `etaleCoprodBddDistLatIsoPushout`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_23442

open CategoryTheory
open scoped BddDistLat EsakiaIso PriestleySpace Topology

universe u v₁ u₁ v₂ u₂

/-! ### Subfunctors, categorical images, and clopen subpresheaves -/

/-- A subfunctor (or subpresheaf) of a functor $G : \mathbf{D} \to \mathbf{C}$ consists of a
functor $F : \mathbf{D} \to \mathbf{C}$ together with a natural transformation $i : F \to G$ whose
components $i_A : F(A) \to G(A)$ are monomorphisms. -/
@[ext]
structure Subfunctor {D : Type u₁} [Category.{v₁} D] {C : Type u₂} [Category.{v₂} C]
    (G : D ⥤ C) where
  /-- The underlying functor $F : \mathbf{D} \to \mathbf{C}$. -/
  functor : D ⥤ C
  /-- The natural inclusion transformation $i : F \to G$. -/
  incl : functor ⟶ G
  /-- Componentwise monomorphicity of $i_A : F(A) \to G(A)$. -/
  mono_app : ∀ A : D, Mono (incl.app A)

instance Subfunctor.instMonoApp {D : Type u₁} [Category.{v₁} D] {C : Type u₂} [Category.{v₂} C]
    {G : D ⥤ C} (S : Subfunctor G) (A : D) : Mono (S.incl.app A) :=
  S.mono_app A

/-- A categorical image factorization of a morphism $f : A \to B$ in a category $\mathbf{C}$ into
an epimorphism $e : A \to I$ followed by a monomorphism $m : I \to B$, universal among all
epi-mono factorizations of $f$. -/
def IsCategoricalImageFactorization {C : Type u₁} [Category.{v₁} C] {A B I : C}
    (f : A ⟶ B) (e : A ⟶ I) (m : I ⟶ B) : Prop :=
  Epi e ∧ Mono m ∧ e ≫ m = f ∧
    ∀ ⦃I' : C⦄ (e' : A ⟶ I') (m' : I' ⟶ B),
      Epi e' → Mono m' → e' ≫ m' = f → ∃! u : I ⟶ I', u ≫ m' = m

theorem isCategoricalImageFactorization_def {C : Type u₁} [Category.{v₁} C] {A B I : C}
    (f : A ⟶ B) (e : A ⟶ I) (m : I ⟶ B) :
    IsCategoricalImageFactorization f e m =
      (Epi e ∧ Mono m ∧ e ≫ m = f ∧
        ∀ ⦃I' : C⦄ (e' : A ⟶ I') (m' : I' ⟶ B),
          Epi e' → Mono m' → e' ≫ m' = f → ∃! u : I ⟶ I', u ≫ m' = m) := by rfl

@[simp, grind =] theorem isCategoricalImageFactorization_iff {C : Type u₁} [Category.{v₁} C]
    {A B I : C} {f : A ⟶ B} {e : A ⟶ I} {m : I ⟶ B} :
    IsCategoricalImageFactorization f e m ↔
      Epi e ∧ Mono m ∧ e ≫ m = f ∧
        ∀ ⦃I' : C⦄ (e' : A ⟶ I') (m' : I' ⟶ B),
          Epi e' → Mono m' → e' ≫ m' = f → ∃! u : I ⟶ I', u ≫ m' = m := by rfl

/-- Any Mathlib `Limits.MonoFactorisation` whose first factor `F.e` is an epimorphism and which
satisfies `Limits.IsImage` forms a categorical image factorization. -/
theorem IsCategoricalImageFactorization.of_isImage {C : Type u₁} [Category.{v₁} C] {A B : C}
    {f : A ⟶ B} (F : Limits.MonoFactorisation f) [Epi F.e] (hF : Limits.IsImage F) :
    IsCategoricalImageFactorization f F.e F.m := by
  rw [isCategoricalImageFactorization_iff]
  refine ⟨inferInstance, F.m_mono, F.fac, fun I' e' m' _ hm' hfac ↦ ?_⟩
  let F' : Limits.MonoFactorisation f :=
    { I := I', m := m', m_mono := hm', e := e', fac := hfac }
  refine ⟨hF.lift F', hF.lift_fac F', fun u hu ↦ ?_⟩
  exact (cancel_mono m').mp (hu.trans (hF.lift_fac F').symm)

/-- In `Type u`, the set-theoretic range factorization $A \to \mathrm{range}(f) \hookrightarrow B$
is the universal categorical image factorization of $f : A \to B$. -/
theorem setImage_isCategoricalImageFactorization {A B : Type u} (f : A ⟶ B) :
    IsCategoricalImageFactorization f (TypeCat.ofHom (Set.rangeFactorization f))
      (TypeCat.ofHom Subtype.val) := by
  have : Epi (Limits.Types.monoFactorisation f).e :=
    (epi_iff_surjective _).mpr fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩
  exact IsCategoricalImageFactorization.of_isImage (Limits.Types.monoFactorisation f)
    (Limits.Types.isImage f)

/-- A clopen subpresheaf (clopen subfunctor) of a Stone copresheaf $F : X \to \mathbf{S}$ assigns
to each $x \in X$ a clopen subset $U(x) \subseteq F(x)$ closed under the transition maps
$F(x \le y)$. -/
@[ext]
structure ClopenSubpresheaf {X : EsakiaCat.{u}} (F : X ⥤ Profinite.{u}) where
  /-- Clopen subset of each Stone fiber $F(x)$. -/
  clopen : ∀ x : X, TopologicalSpace.Clopens (F.obj x)
  /-- Subfunctoriality along morphisms $x \le y$ in $X$. -/
  maps_to : ∀ ⦃x y : X⦄ (h : x ≤ y) (ξ : F.obj x), ξ ∈ clopen x → F.map (homOfLE h) ξ ∈ clopen y

namespace ClopenSubpresheaf

variable {X : EsakiaCat.{u}} {F : X ⥤ Profinite.{u}}

/-- Componentwise inclusion partial order on `ClopenSubpresheaf F`. -/
instance instPartialOrder : PartialOrder (ClopenSubpresheaf F) where
  le U V := ∀ x : X, U.clopen x ≤ V.clopen x
  le_refl _ _ := le_rfl
  le_trans _ _ _ h₁ h₂ x := (h₁ x).trans (h₂ x)
  le_antisymm _ _ h₁ h₂ := ClopenSubpresheaf.ext (funext fun x ↦ le_antisymm (h₁ x) (h₂ x))

theorem le_def {U V : ClopenSubpresheaf F} :
    (U ≤ V) = ∀ x : X, U.clopen x ≤ V.clopen x := by rfl

@[simp, grind =] theorem le_iff {U V : ClopenSubpresheaf F} :
    U ≤ V ↔ ∀ x : X, U.clopen x ≤ V.clopen x := by rfl

/-- Underlying Stone copresheaf $X \to \mathbf{S}$ of a clopen subpresheaf $U$ of $F$. -/
@[expose] def toFunctor (U : ClopenSubpresheaf F) : X ⥤ Profinite.{u} where
  obj x :=
    have : CompactSpace (U.clopen x : Set (F.obj x)) :=
      isCompact_iff_compactSpace.mp (U.clopen x).isClopen.isClosed.isCompact
    Profinite.of (U.clopen x : Set (F.obj x))
  map {x y} u :=
    have : CompactSpace (U.clopen x : Set (F.obj x)) :=
      isCompact_iff_compactSpace.mp (U.clopen x).isClopen.isClosed.isCompact
    have : CompactSpace (U.clopen y : Set (F.obj y)) :=
      isCompact_iff_compactSpace.mp (U.clopen y).isClopen.isClosed.isCompact
    CompHausLike.ofHom _
      ⟨fun p ↦ ⟨F.map u p.1, U.maps_to (leOfHom u) p.1 p.2⟩,
        ((F.map u).hom.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩
  map_id x := by ext p; change (F.map (𝟙 x)) p.1 = p.1; simp
  map_comp {x y z} u v := by ext p; change (F.map (u ≫ v)) p.1 = (F.map v) ((F.map u) p.1); simp

@[simp, grind =] theorem coe_toFunctor_obj (U : ClopenSubpresheaf F) (x : X) :
    (U.toFunctor.obj x : Type u) = (U.clopen x : Set (F.obj x)) := by rfl

/-- Bundled `Subfunctor F` realized by a clopen subpresheaf $U$ of $F$. -/
@[expose] def toSubfunctor (U : ClopenSubpresheaf F) : Subfunctor F where
  functor := U.toFunctor
  incl :=
    { app x :=
        have : CompactSpace (U.clopen x : Set (F.obj x)) :=
          isCompact_iff_compactSpace.mp (U.clopen x).isClopen.isClosed.isCompact
        CompHausLike.ofHom _ ⟨Subtype.val, continuous_subtype_val⟩
      naturality {x y} f := by ext p; rfl }
  mono_app _ := (CompHausLike.mono_iff_injective _).mpr Subtype.val_injective

@[simp, grind =] theorem toSubfunctor_functor (U : ClopenSubpresheaf F) :
    U.toSubfunctor.functor = U.toFunctor := by rfl

@[simp, grind =] theorem toSubfunctor_incl_app_apply (U : ClopenSubpresheaf F) (x : X)
    (p : U.toSubfunctor.functor.obj x) :
    U.toSubfunctor.incl.app x p = p.1 := by rfl

end ClopenSubpresheaf

/-- Order isomorphism between clopen upsets of the Grothendieck space $\int F$ and clopen
subpresheaves of $F \in \mathbf{S}^X$. -/
def clopenUpperSetGrothendieckOrderIsoClopenSubpresheaf {X : EsakiaCat.{u}}
    (F : X ⥤ Profinite.{u}) :
    ClopenUpperSet (GrothendieckSpace F) ≃o ClopenSubpresheaf F where
  toFun W :=
    { clopen x := ⟨GrothendieckSpace.mkFiber F x ⁻¹' (W : Set (GrothendieckSpace F)),
        (GrothendieckSpace.isClopen_iff.mp W.isClopen) x⟩
      maps_to {_ _} h _ hξ := W.upper (GrothendieckSpace.le_iff.mpr ⟨h, rfl⟩) hξ }
  invFun U :=
    ClopenUpperSet.ofIsClopen
      {p : GrothendieckSpace F | p.snd ∈ U.clopen p.fst}
      (GrothendieckSpace.isClopen_iff.mpr fun x ↦ (U.clopen x).isClopen)
      (fun p q hpq hp ↦ by
        obtain ⟨h, hmap⟩ := GrothendieckSpace.le_iff.mp hpq
        change q.snd ∈ U.clopen q.fst
        rw [← hmap]
        exact U.maps_to h p.snd hp)
  left_inv W := SetLike.ext fun _ ↦ ClopenUpperSet.mem_ofIsClopen_iff
  right_inv _ := by ext; rfl
  map_rel_iff' {W₁ W₂} := by
    rw [ClopenSubpresheaf.le_iff]
    exact ⟨fun h p hp ↦ h p.fst hp, fun h _ _ hξ ↦ h hξ⟩

@[simp, grind =] theorem mem_clopenUpperSetGrothendieckOrderIso_clopen_iff {X : EsakiaCat.{u}}
    (F : X ⥤ Profinite.{u}) (W : ClopenUpperSet (GrothendieckSpace F)) (x : X) (ξ : F.obj x) :
    ξ ∈ ((clopenUpperSetGrothendieckOrderIsoClopenSubpresheaf F W).clopen x) ↔
      GrothendieckSpace.mkFiber F x ξ ∈ W :=
  Iff.rfl

@[simp, grind =] theorem mem_clopenUpperSetGrothendieckOrderIso_symm_iff {X : EsakiaCat.{u}}
    (F : X ⥤ Profinite.{u}) (U : ClopenSubpresheaf F) (p : GrothendieckSpace F) :
    p ∈ (clopenUpperSetGrothendieckOrderIsoClopenSubpresheaf F).symm U ↔
      p.snd ∈ U.clopen p.fst := by
  change p ∈ ClopenUpperSet.ofIsClopen _ _ _ ↔ _
  exact ClopenUpperSet.mem_ofIsClopen_iff

/-! ### Proposition 4.9 and the Figure 1 equivalence cycle -/

/-- Over a finite Esakia space $X$, the algebra of clopen upsets of any principal upset
${\uparrow}x$ is order-isomorphic to the upset algebra $\mathbf{Up}({\uparrow}x)$
(`OrderDual (UpperSet (Set.Ici x))`). -/
def clopenUpperSetIciOrderIsoUpperSet (X : EsakiaCat.{u}) [Finite X] (x : X) :
    ClopenUpperSet (Set.Ici x) ≃o OrderDual (UpperSet (Set.Ici x)) where
  toFun U := OrderDual.toDual ⟨(U : Set (Set.Ici x)), U.upper⟩
  invFun W :=
    have : DiscreteTopology X := discreteTopology_of_finite_priestley X
    ClopenUpperSet.ofIsClopen ((OrderDual.ofDual W : UpperSet (Set.Ici x)) : Set (Set.Ici x))
      (isClopen_discrete _) (OrderDual.ofDual W).upper
  left_inv U := SetLike.ext fun _ ↦ ClopenUpperSet.mem_ofIsClopen_iff
  right_inv W := OrderDual.ofDual.injective <| SetLike.ext fun y ↦ by
    have : DiscreteTopology X := discreteTopology_of_finite_priestley X
    change y ∈ (ClopenUpperSet.ofIsClopen
      ((OrderDual.ofDual W : UpperSet (Set.Ici x)) : Set (Set.Ici x))
      (isClopen_discrete _) (OrderDual.ofDual W).upper) ↔
      y ∈ (OrderDual.ofDual W : UpperSet (Set.Ici x))
    exact ClopenUpperSet.mem_ofIsClopen_iff
  map_rel_iff' {_ _} := Iff.rfl

@[simp, grind =] theorem mem_ofDual_clopenUpperSetIciOrderIsoUpperSet_iff (X : EsakiaCat.{u})
    [Finite X] (x : X) (U : ClopenUpperSet (Set.Ici x)) (y : Set.Ici x) :
    y ∈ (OrderDual.ofDual (clopenUpperSetIciOrderIsoUpperSet X x U) : UpperSet (Set.Ici x)) ↔
      y ∈ U := by
  rfl

/-- Over a finite Esakia space $X$, the restriction Heyting homomorphism
$H_X \to H_{{\uparrow}x}$ induced by the inclusion ${\uparrow}x \hookrightarrow X$ is
surjective. -/
theorem surjective_comapHeytingHom_subtype_Ici (X : EsakiaCat.{u}) [Finite X] (x : X) :
    Function.Surjective (EsakiaHom.subtypeOfIsUpperSet (IsUpperSet.Ici x)).comapHeytingHom := by
  have : DiscreteTopology X := discreteTopology_of_finite_priestley X
  intro U
  let ι := EsakiaHom.subtypeOfIsUpperSet (IsUpperSet.Ici x)
  let V : ClopenUpperSet X :=
    ClopenUpperSet.ofIsClopen (ι '' (U : Set (Set.Ici x))) (isClopen_discrete _)
      (ι.image_isUpperSet U.upper)
  refine ⟨V, SetLike.ext fun y ↦ ?_⟩
  rw [EsakiaHom.mem_comapHeytingHom_iff, ClopenUpperSet.mem_ofIsClopen_iff]
  exact ⟨fun ⟨z, hzU, hzy⟩ ↦ Subtype.val_injective hzy ▸ hzU, fun hyU ↦ ⟨y, hyU, rfl⟩⟩

/-- Over a finite Esakia space $X$, for every $x \in X$, the restriction Heyting homomorphism
$H_X \to H_{{\uparrow}x}$ belongs to the étale variety $\mathbf{\acute{E}t}(H_X)$. -/
theorem isEtaleHeytingHom_comap_Ici_finite (X : EsakiaCat.{u}) [Finite X] (x : X) :
    IsEtaleHeytingHom (EsakiaHom.subtypeOfIsUpperSet (IsUpperSet.Ici x)).comapHeytingHom :=
  IsEtaleHeytingHom.of_surjective (isEtaleHeytingHom_id (ClopenUpperSet X))
    (EsakiaHom.subtypeOfIsUpperSet (IsUpperSet.Ici x)).comapHeytingHom
    (surjective_comapHeytingHom_subtype_Ici X x) rfl

/-- Esakia section morphism $(m_{x,\xi})_{\mathbf{E}} : {\uparrow}x \to \int F$ sending
$y \ge x$ to $(y, F(x \le y)(\xi))$. -/
def grothendieckSectionEsakiaHom {X : EsakiaCat.{u}} (F : X ⥤ Profinite.{u}) [Finite X]
    (x : X) (ξ : F.obj x) : EsakiaHom (Set.Ici x) (GrothendieckSpace F) where
  toFun y := GrothendieckSpace.mkFiber F y.1 (F.map (homOfLE (Set.mem_Ici.mp y.2)) ξ)
  monotone' {y₁ y₂} hy := by
    rw [GrothendieckSpace.le_iff]
    refine ⟨hy, ?_⟩
    have hcomp : homOfLE (Set.mem_Ici.mp y₁.2) ≫ homOfLE hy = homOfLE (Set.mem_Ici.mp y₂.2) := rfl
    change (F.map (homOfLE hy)) (F.map (homOfLE (Set.mem_Ici.mp y₁.2)) ξ) =
      F.map (homOfLE (Set.mem_Ici.mp y₂.2)) ξ
    rw [← hcomp, F.map_comp]
    rfl
  continuous_toFun := by
    have : DiscreteTopology X := discreteTopology_of_finite_priestley X
    exact continuous_of_discreteTopology
  exists_map_eq_of_map_le' {y q} hle := by
    rcases q with ⟨z, ζ⟩
    obtain ⟨hyz, hmap⟩ := GrothendieckSpace.le_iff.mp hle
    dsimp only [GrothendieckSpace.mkFiber_fst, GrothendieckSpace.mkFiber_snd] at hyz hmap
    have hxz : x ≤ z := (Set.mem_Ici.mp y.2).trans hyz
    refine ⟨⟨z, Set.mem_Ici.mpr hxz⟩, hyz, ?_⟩
    have hcomp : homOfLE (Set.mem_Ici.mp y.2) ≫ homOfLE hyz = homOfLE hxz := rfl
    have hval : F.map (homOfLE hxz) ξ = ζ := by
      rw [← hcomp, F.map_comp]
      exact hmap
    exact congrArg (GrothendieckSpace.mkFiber F z) hval

theorem grothendieckSectionEsakiaHom_def {X : EsakiaCat.{u}} (F : X ⥤ Profinite.{u}) [Finite X]
    (x : X) (ξ : F.obj x) (y : Set.Ici x) :
    grothendieckSectionEsakiaHom F x ξ y =
      GrothendieckSpace.mkFiber F y.1 (F.map (homOfLE (Set.mem_Ici.mp y.2)) ξ) := by rfl

@[simp, grind =] theorem grothendieckSectionEsakiaHom_apply {X : EsakiaCat.{u}}
    (F : X ⥤ Profinite.{u}) [Finite X] (x : X) (ξ : F.obj x) (y : Set.Ici x) :
    grothendieckSectionEsakiaHom F x ξ y =
      GrothendieckSpace.mkFiber F y.1 (F.map (homOfLE (Set.mem_Ici.mp y.2)) ξ) := by rfl

/-- `grothendieckSectionEsakiaHom F x ξ` is a section of `GrothendieckSpace.projEsakiaHom F`
over the principal upset inclusion ${\uparrow}x \hookrightarrow X$. -/
@[simp, grind =] theorem projEsakiaHom_comp_grothendieckSectionEsakiaHom {X : EsakiaCat.{u}}
    (F : X ⥤ Profinite.{u}) [Finite X] (x : X) (ξ : F.obj x) :
    (GrothendieckSpace.projEsakiaHom F).comp (grothendieckSectionEsakiaHom F x ξ) =
      EsakiaHom.subtypeOfIsUpperSet (IsUpperSet.Ici x) := by
  ext y
  change GrothendieckSpace.projEsakiaHom F (grothendieckSectionEsakiaHom F x ξ y) = y.1
  simp

/-- Pointwise agreement of `grothendieckSectionEsakiaHom F x ξ` with the local inverse section
`IsStrictPMorphism.sectionEsakiaHomIci` of $\pi_F : \int F \to X$ at $(x, \xi)$
(`main.tex` line 595). -/
theorem grothendieckSectionEsakiaHom_apply_eq_sectionEsakiaHomIci {X : EsakiaCat.{u}}
    (F : X ⥤ Profinite.{u}) [Finite X] (x : X) (ξ : F.obj x) (y : Set.Ici x) :
    grothendieckSectionEsakiaHom F x ξ y =
      (GrothendieckSpace.isStrictPMorphism_proj F).sectionEsakiaHomIci
        (GrothendieckSpace.continuous_proj F) (GrothendieckSpace.mkFiber F x ξ)
        ⟨y.1, Set.mem_Ici.mpr ((GrothendieckSpace.proj_apply F _).trans_le
          (Set.mem_Ici.mp y.2))⟩ := by
  symm
  rw [sectionEsakiaHomIci_eq_iff]
  exact ⟨GrothendieckSpace.le_iff.mpr ⟨Set.mem_Ici.mp y.2, rfl⟩,
    GrothendieckSpace.proj_apply F _⟩

/-- Dual evaluation Heyting homomorphism $m_{x,\xi} : H(\int F) \to H_{{\uparrow}x}$ induced by
`grothendieckSectionEsakiaHom F x ξ` (`main.tex` line 573). -/
def grothendieckEvalHom {X : EsakiaCat.{u}} (F : X ⥤ Profinite.{u}) [Finite X]
    (x : X) (ξ : F.obj x) :
    HeytingHom (ClopenUpperSet (GrothendieckSpace F)) (ClopenUpperSet (Set.Ici x)) :=
  (grothendieckSectionEsakiaHom F x ξ).comapHeytingHom

theorem grothendieckEvalHom_def {X : EsakiaCat.{u}} (F : X ⥤ Profinite.{u}) [Finite X]
    (x : X) (ξ : F.obj x) :
    grothendieckEvalHom F x ξ = (grothendieckSectionEsakiaHom F x ξ).comapHeytingHom := by rfl

@[simp, grind =] theorem mem_grothendieckEvalHom_iff {X : EsakiaCat.{u}}
    (F : X ⥤ Profinite.{u}) [Finite X] (x : X) (ξ : F.obj x)
    (U : ClopenUpperSet (GrothendieckSpace F)) (y : Set.Ici x) :
    y ∈ grothendieckEvalHom F x ξ U ↔
      GrothendieckSpace.mkFiber F y.1 (F.map (homOfLE (Set.mem_Ici.mp y.2)) ξ) ∈ U :=
  EsakiaHom.mem_comapHeytingHom_iff

/-- Product evaluation Heyting homomorphism
$H(\int F) \to \prod_{(x, \xi) \in \int F} H_{{\uparrow}x}$ (`main.tex` line 575). -/
def grothendieckEvalPiHom {X : EsakiaCat.{u}} (F : X ⥤ Profinite.{u}) [Finite X] :
    HeytingHom (ClopenUpperSet (GrothendieckSpace F))
      (∀ p : GrothendieckSpace F, ClopenUpperSet (Set.Ici p.fst)) :=
  HeytingHom.pi fun p ↦ grothendieckEvalHom F p.fst p.snd

theorem grothendieckEvalPiHom_def {X : EsakiaCat.{u}} (F : X ⥤ Profinite.{u}) [Finite X] :
    grothendieckEvalPiHom F = HeytingHom.pi fun p ↦ grothendieckEvalHom F p.fst p.snd := by rfl

@[simp, grind =] theorem grothendieckEvalPiHom_apply {X : EsakiaCat.{u}}
    (F : X ⥤ Profinite.{u}) [Finite X] (U : ClopenUpperSet (GrothendieckSpace F))
    (p : GrothendieckSpace F) :
    grothendieckEvalPiHom F U p = grothendieckEvalHom F p.fst p.snd U := by rfl

/-- Injectivity of the product evaluation homomorphism `grothendieckEvalPiHom F`. -/
theorem grothendieckEvalPiHom_injective {X : EsakiaCat.{u}} (F : X ⥤ Profinite.{u})
    [Finite X] :
    Function.Injective (grothendieckEvalPiHom F) := by
  intro U V hUV
  refine SetLike.ext fun p ↦ ?_
  have hp_eq : grothendieckEvalPiHom F U p = grothendieckEvalPiHom F V p := by rw [hUV]
  let p₀ : Set.Ici p.fst := ⟨p.fst, Set.mem_Ici.mpr le_rfl⟩
  have hp := SetLike.ext_iff.mp hp_eq p₀
  rw [grothendieckEvalPiHom_apply, grothendieckEvalPiHom_apply,
    mem_grothendieckEvalHom_iff, mem_grothendieckEvalHom_iff] at hp
  have hid : GrothendieckSpace.mkFiber F p.fst
      (F.map (homOfLE (Set.mem_Ici.mp p₀.2)) p.snd) = p := by
    rcases p with ⟨x, ξ⟩
    change GrothendieckSpace.mk x ((F.map (𝟙 x)) ξ) = GrothendieckSpace.mk x ξ
    simp
  rwa [hid] at hp

/-- For a Stone copresheaf $F : X \to \mathbf{S}$ over a finite Esakia space $X$, the Esakia dual
$\pi_F^* : H_X \to H(\int F)$ of the Grothendieck projection $\pi_F : \int F \to X$ belongs to
$\mathbf{\acute{E}t}(H_X)$. -/
theorem isEtaleHeytingHom_grothendieckProj {X : EsakiaCat.{u}} (F : X ⥤ Profinite.{u})
    [Finite X] :
    IsEtaleHeytingHom (GrothendieckSpace.projEsakiaHom F).comapHeytingHom := by
  have hpi : IsEtaleHeytingHom (HeytingHom.pi fun p : GrothendieckSpace F ↦
      (EsakiaHom.subtypeOfIsUpperSet (IsUpperSet.Ici p.fst)).comapHeytingHom) :=
    IsEtaleHeytingHom.pi fun p ↦ isEtaleHeytingHom_comap_Ici_finite X p.fst
  refine hpi.of_injective (grothendieckEvalPiHom F) (grothendieckEvalPiHom_injective F) ?_
  ext U p : 2
  change grothendieckEvalHom F p.fst p.snd ((GrothendieckSpace.projEsakiaHom F).comapHeytingHom U) =
    (EsakiaHom.subtypeOfIsUpperSet (IsUpperSet.Ici p.fst)).comapHeytingHom U
  rw [grothendieckEvalHom_def, ← HeytingHom.comp_apply, ← EsakiaHom.comapHeytingHom_comp,
    projEsakiaHom_comp_grothendieckSectionEsakiaHom]

/-- Every strict Esakia morphism $A : Y \to X$ over a finite Esakia space $X$ induces an étale
Heyting homomorphism $A^* : H_X \to H_Y$. -/
theorem EsakiaLocalHomeoOver.isEtaleHeytingHom_comap {X : EsakiaCat.{u}}
    (A : EsakiaLocalHomeoOver X) [Finite X] :
    IsEtaleHeytingHom A.hom.hom.comapHeytingHom := by
  let F := (esakiaToStonePresheaf X).obj A
  let B : EsakiaLocalHomeoOver X :=
    (esakiaLocalHomeoEquivStonePresheaf X).inverse.obj
      ((esakiaLocalHomeoEquivStonePresheaf X).functor.obj A)
  have hB : B = (stonePresheafToEsakia X).obj F := by
    dsimp only [B, F]
    rw [esakiaLocalHomeoEquivStonePresheaf_functor, esakiaLocalHomeoEquivStonePresheaf_inverse]
  let e : A ≅ (stonePresheafToEsakia X).obj F :=
    ((esakiaLocalHomeoEquivStonePresheaf X).unitIso.app A).trans (eqToIso hB)
  let q : HeytingHom (ClopenUpperSet (GrothendieckSpace F)) (ClopenUpperSet A.dom) :=
    e.hom.left.hom.comapHeytingHom
  have hq_surj : Function.Surjective q := fun U ↦ by
    refine ⟨e.inv.left.hom.comapHeytingHom U, ?_⟩
    have hinv : e.hom.left ≫ e.inv.left = 𝟙 A.dom := by
      rw [← EsakiaLocalHomeoOver.comp_left, e.hom_inv_id, EsakiaLocalHomeoOver.id_left]
    change (e.hom.left.hom.comapHeytingHom.comp e.inv.left.hom.comapHeytingHom) U = U
    rw [← EsakiaHom.comapHeytingHom_comp, ← EsakiaCat.hom_comp, hinv]
    exact DFunLike.congr_fun EsakiaHom.comapHeytingHom_id U
  have hcomp : q.comp (GrothendieckSpace.projEsakiaHom F).comapHeytingHom =
      A.hom.hom.comapHeytingHom := by
    change e.hom.left.hom.comapHeytingHom.comp
      (((stonePresheafToEsakia X).obj F).hom.hom).comapHeytingHom = A.hom.hom.comapHeytingHom
    rw [← EsakiaHom.comapHeytingHom_comp]
    exact congrArg EsakiaHom.comapHeytingHom (congrArg EsakiaCat.Hom.hom e.hom.w)
  exact (isEtaleHeytingHom_grothendieckProj F).of_surjective q hq_surj hcomp

/-- Over a finite Heyting algebra $H$, a Heyting $H$-algebra $c : H \to A$ belongs to the étale
variety $\mathbf{\acute{E}t}(H)$ if and only if it validates the étale identity
$(\acute{E}t)_H$. -/
theorem isEtaleHeytingHom_iff_validatesEtaleAxiom {H A : Type u} [HeytingAlgebra H] [Finite H]
    [HeytingAlgebra A] (c : HeytingHom H A) :
    IsEtaleHeytingHom c ↔ ValidatesEtaleAxiom c := by
  refine ⟨fun hc ↦ hc.validatesEtaleAxiom, fun hc ↦ ?_⟩
  let X_H : EsakiaCat.{u} := EsakiaCat.of (HeytingSpectrum H)
  have : Finite X_H := (heytingAlgebra_finite_iff_heytingSpectrum_finite H).mp ‹_›
  let eH : H ≃o ClopenUpperSet X_H := HeytingSpectrum.clopenUpperSetEquiv H
  let c' : HeytingHom (ClopenUpperSet X_H) A := c.comp (orderIsoToHeytingHom eH.symm)
  let B : EtaleAxiomAlg (ClopenUpperSet X_H) := ⟨HeytAlg.of A, HeytAlg.ofHom c', hc.congr_base eH⟩
  let L : EsakiaLocalHomeoOver X_H :=
    ⟨EsakiaCat.of (HeytingSpectrum B.alg), EsakiaCat.ofHom B.baseEsakiaHom,
      B.isStrictPMorphism_baseEsakiaHom⟩
  have hL : IsEtaleHeytingHom B.baseEsakiaHom.comapHeytingHom := L.isEtaleHeytingHom_comap
  let eA : A ≃o ClopenUpperSet (HeytingSpectrum A) := HeytingSpectrum.clopenUpperSetEquiv A
  have hc' : IsEtaleHeytingHom c' := by
    refine hL.of_surjective (orderIsoToHeytingHom eA.symm)
      (fun a ↦ ⟨eA a, by simp⟩) ?_
    ext U
    rw [HeytingHom.comp_apply, B.comapHeytingHom_baseEsakiaHom, HeytingHom.comp_apply,
      orderIsoToHeytingHom_apply, orderIsoToHeytingHom_apply, eA.symm_apply_apply]
    rfl
  have hcongr := hc'.congr_base eH.symm
  have heq : c'.comp (orderIsoToHeytingHom eH.symm.symm) = c := by
    ext h
    simp [c']
  rwa [heq] at hcongr

/-- Inverse functor $\mathcal{V}_{(\acute{E}t)_H} \to \mathbf{\acute{E}t}(H)$ over a finite
Heyting algebra $H$. -/
@[expose] def axiomToEtaleFunctor (H : Type u) [HeytingAlgebra H] [Finite H] :
    EtaleAxiomAlg H ⥤ EtaleHeytingAlg H where
  obj B := ⟨B.alg, B.hom, (isEtaleHeytingHom_iff_validatesEtaleAxiom B.hom.hom).mpr B.valid⟩
  map f := ⟨f.right, f.w⟩

theorem axiomToEtaleFunctor_obj {H : Type u} [HeytingAlgebra H] [Finite H] (B : EtaleAxiomAlg H) :
    (axiomToEtaleFunctor H).obj B =
      ⟨B.alg, B.hom, (isEtaleHeytingHom_iff_validatesEtaleAxiom B.hom.hom).mpr B.valid⟩ := by rfl

@[simp, grind =] theorem axiomToEtaleFunctor_obj_alg {H : Type u} [HeytingAlgebra H] [Finite H]
    (B : EtaleAxiomAlg H) : ((axiomToEtaleFunctor H).obj B).alg = B.alg := by rfl

@[simp, grind =] theorem axiomToEtaleFunctor_obj_hom {H : Type u} [HeytingAlgebra H] [Finite H]
    (B : EtaleAxiomAlg H) : ((axiomToEtaleFunctor H).obj B).hom = B.hom := by rfl

@[simp, grind =] theorem axiomToEtaleFunctor_map_right {H : Type u} [HeytingAlgebra H] [Finite H]
    {A B : EtaleAxiomAlg H} (f : A ⟶ B) :
    ((axiomToEtaleFunctor H).map f).right = f.right := by rfl

/-- Equivalence of categories $\mathbf{\acute{E}t}(H) \simeq \mathcal{V}_{(\acute{E}t)_H}$ for a
finite Heyting algebra $H$, completing the algebraic equivalence in Figure 1. -/
noncomputable def etaleEquivAxiomAlg (H : Type u) [HeytingAlgebra H] [Finite H] :
    EtaleHeytingAlg H ≌ EtaleAxiomAlg H where
  functor := etaleToAxiomFunctor H
  inverse := axiomToEtaleFunctor H
  unitIso := Iso.refl _
  counitIso := Iso.refl _

@[simp, grind =] theorem etaleEquivAxiomAlg_functor (H : Type u) [HeytingAlgebra H] [Finite H] :
    (etaleEquivAxiomAlg H).functor = etaleToAxiomFunctor H := by rfl

@[simp, grind =] theorem etaleEquivAxiomAlg_inverse (H : Type u) [HeytingAlgebra H] [Finite H] :
    (etaleEquivAxiomAlg H).inverse = axiomToEtaleFunctor H := by rfl

/-- Base-change functor $\mathbf{\acute{E}t}(H) \to \mathbf{\acute{E}t}(H')$ along an order
isomorphism $H \simeq_{\mathrm{o}} H'$. -/
@[expose] def EtaleHeytingAlg.congrBaseFunctor {H H' : Type u} [HeytingAlgebra H]
    [HeytingAlgebra H'] (e : H ≃o H') : EtaleHeytingAlg H ⥤ EtaleHeytingAlg H' where
  obj A := ⟨A.alg, HeytAlg.ofHom (orderIsoToHeytingHom e.symm) ≫ A.hom, A.etale.congr_base e⟩
  map f := ⟨f.right, by rw [Category.assoc, f.w]⟩

@[simp, grind =] theorem EtaleHeytingAlg.congrBaseFunctor_obj_alg {H H' : Type u}
    [HeytingAlgebra H] [HeytingAlgebra H'] (e : H ≃o H') (A : EtaleHeytingAlg H) :
    ((EtaleHeytingAlg.congrBaseFunctor e).obj A).alg = A.alg := by rfl

@[simp, grind =] theorem EtaleHeytingAlg.congrBaseFunctor_obj_hom {H H' : Type u}
    [HeytingAlgebra H] [HeytingAlgebra H'] (e : H ≃o H') (A : EtaleHeytingAlg H) :
    ((EtaleHeytingAlg.congrBaseFunctor e).obj A).hom =
      HeytAlg.ofHom (orderIsoToHeytingHom e.symm) ≫ A.hom := by rfl

@[simp, grind =] theorem EtaleHeytingAlg.congrBaseFunctor_map_right {H H' : Type u}
    [HeytingAlgebra H] [HeytingAlgebra H'] (e : H ≃o H') {A B : EtaleHeytingAlg H} (f : A ⟶ B) :
    ((EtaleHeytingAlg.congrBaseFunctor e).map f).right = f.right := by rfl

private lemma ofHom_orderIso_symm_comp {H H' : Type u} [HeytingAlgebra H] [HeytingAlgebra H']
    (e : H ≃o H') (f : H' ≃o H) (hf : ∀ x, e (f x) = x) :
    HeytAlg.ofHom (orderIsoToHeytingHom f) ≫ HeytAlg.ofHom (orderIsoToHeytingHom e) =
      𝟙 (HeytAlg.of H') := by
  ext x; change orderIsoToHeytingHom e (orderIsoToHeytingHom f x) = x; simp [hf]

private lemma congrBase_w_left {H H' : Type u} [HeytingAlgebra H] [HeytingAlgebra H']
    {A : HeytAlg.{u}} (e : H ≃o H') (f : H' ≃o H) (hf : ∀ x, e (f x) = x)
    (c : HeytAlg.of H' ⟶ A) :
    c ≫ 𝟙 A = HeytAlg.ofHom (orderIsoToHeytingHom f) ≫
      HeytAlg.ofHom (orderIsoToHeytingHom e) ≫ c := by
  rw [Category.comp_id, ← Category.assoc, ofHom_orderIso_symm_comp e f hf, Category.id_comp]

/-- Equivalence of étale Heyting algebra categories $\mathbf{\acute{E}t}(H) \simeq
\mathbf{\acute{E}t}(H')$ induced by an order isomorphism $H \simeq_{\mathrm{o}} H'$. -/
def EtaleHeytingAlg.congrBase {H H' : Type u} [HeytingAlgebra H] [HeytingAlgebra H']
    (e : H ≃o H') : EtaleHeytingAlg H ≌ EtaleHeytingAlg H' where
  functor := EtaleHeytingAlg.congrBaseFunctor e
  inverse := EtaleHeytingAlg.congrBaseFunctor e.symm
  unitIso := NatIso.ofComponents (fun A ↦
    { hom := { right := 𝟙 A.alg, w := congrBase_w_left e.symm e e.symm_apply_apply A.hom }
      inv := { right := 𝟙 A.alg, w := (congrBase_w_left e.symm e e.symm_apply_apply A.hom).symm }
      hom_inv_id := EtaleHeytingAlg.hom_ext (Category.comp_id _)
      inv_hom_id := EtaleHeytingAlg.hom_ext (Category.comp_id _) })
    (fun f ↦ EtaleHeytingAlg.hom_ext <| by
      change f.right ≫ 𝟙 _ = 𝟙 _ ≫ f.right; rw [Category.comp_id, Category.id_comp])
  counitIso := NatIso.ofComponents (fun B ↦
    { hom := { right := 𝟙 B.alg, w := (congrBase_w_left e e.symm e.apply_symm_apply B.hom).symm }
      inv := { right := 𝟙 B.alg, w := congrBase_w_left e e.symm e.apply_symm_apply B.hom }
      hom_inv_id := EtaleHeytingAlg.hom_ext (Category.comp_id _)
      inv_hom_id := EtaleHeytingAlg.hom_ext (Category.comp_id _) })
    (fun g ↦ EtaleHeytingAlg.hom_ext <| by
      change g.right ≫ 𝟙 _ = 𝟙 _ ≫ g.right; rw [Category.comp_id, Category.id_comp])
  functor_unitIso_comp _ := EtaleHeytingAlg.hom_ext (Category.comp_id _)

@[simp, grind =] theorem EtaleHeytingAlg.congrBase_functor {H H' : Type u}
    [HeytingAlgebra H] [HeytingAlgebra H'] (e : H ≃o H') :
    (EtaleHeytingAlg.congrBase e).functor = EtaleHeytingAlg.congrBaseFunctor e := by rfl

/-- Dual equivalence between $\mathbf{LH}_{\mathbf{E}}/X$ and $\mathbf{\acute{E}t}(H_X)$ for a
finite Esakia space $X$. -/
noncomputable def esakiaLocalHomeoDualEquivEtaleHeytingAlgOfEsakia (X : EsakiaCat.{u}) [Finite X] :
    (EsakiaLocalHomeoOver X)ᵒᵖ ≌ EtaleHeytingAlg (ClopenUpperSet X) :=
  have : Finite (ClopenUpperSet X) := (esakiaSpace_finite_iff_clopenUpperSet_finite X).mp ‹_›
  (esakiaLocalHomeoDualEquivAxiomAlg X).trans (etaleEquivAxiomAlg (ClopenUpperSet X)).symm

/-- Dual equivalence between $\mathbf{LH}_{\mathbf{E}}/X_H$ and $\mathbf{\acute{E}t}(H)$ for a
finite Heyting algebra $H$, where $X_H = \mathrm{Spec}(H)$ is the Esakia dual space of $H$. -/
noncomputable def esakiaLocalHomeoDualEquivEtaleHeytingAlg (H : Type u) [HeytingAlgebra H]
    [Finite H] :
    (EsakiaLocalHomeoOver (EsakiaCat.of (HeytingSpectrum H)))ᵒᵖ ≌ EtaleHeytingAlg H :=
  have : Finite (EsakiaCat.of (HeytingSpectrum H)) :=
    (heytingAlgebra_finite_iff_heytingSpectrum_finite H).mp ‹_›
  (esakiaLocalHomeoDualEquivEtaleHeytingAlgOfEsakia (EsakiaCat.of (HeytingSpectrum H))).trans
    (EtaleHeytingAlg.congrBase (HeytingSpectrum.clopenUpperSetEquiv H).symm)

/-- Contravariant Grothendieck-dual functor $(\mathbf{S}^X)^{\mathrm{op}} \to
\mathbf{\acute{E}t}(H_X)$ sending $F$ to $\pi_F^* : H_X \to H(\int F)$ (`Figure 1` bottom
arrow). -/
@[expose] def stonePresheafToEtaleHeytingAlgOfEsakia (X : EsakiaCat.{u}) [Finite X] :
    (X ⥤ Profinite.{u})ᵒᵖ ⥤ EtaleHeytingAlg (ClopenUpperSet X) where
  obj F :=
    { alg := HeytAlg.of (ClopenUpperSet (GrothendieckSpace F.unop))
      hom := HeytAlg.ofHom (GrothendieckSpace.projEsakiaHom F.unop).comapHeytingHom
      etale := isEtaleHeytingHom_grothendieckProj F.unop }
  map {F₁ F₂} γ :=
    { right := HeytAlg.ofHom (GrothendieckSpace.mapEsakiaHom γ.unop).comapHeytingHom
      w := HeytAlg.hom_ext <| by
        rw [HeytAlg.hom_comp, HeytAlg.hom_ofHom, HeytAlg.hom_ofHom, HeytAlg.hom_ofHom,
          ← EsakiaHom.comapHeytingHom_comp]
        exact congrArg EsakiaHom.comapHeytingHom <| EsakiaHom.ext fun p ↦ by
          change GrothendieckSpace.projEsakiaHom F₁.unop
            (GrothendieckSpace.mapEsakiaHom γ.unop p) = GrothendieckSpace.projEsakiaHom F₂.unop p
          simp }
  map_id F := EtaleHeytingAlg.hom_ext <| HeytAlg.hom_ext <| by
    have hid : GrothendieckSpace.mapEsakiaHom (𝟙 F.unop) = EsakiaHom.id _ :=
      EsakiaHom.ext fun p ↦ by
        rw [GrothendieckSpace.mapEsakiaHom_apply]
        exact congrArg (GrothendieckSpace.mk p.1) (by change (𝟙 (F.unop.obj p.1)) p.2 = p.2; simp)
    change HeytAlg.Hom.hom (HeytAlg.ofHom _) = HeytAlg.Hom.hom (𝟙 (HeytAlg.of _))
    rw [HeytAlg.hom_ofHom, HeytAlg.hom_id, show (𝟙 F).unop = 𝟙 F.unop from rfl, hid,
      EsakiaHom.comapHeytingHom_id]
  map_comp {F₁ F₂ F₃} f g := EtaleHeytingAlg.hom_ext <| HeytAlg.hom_ext <| by
    have hcomp : GrothendieckSpace.mapEsakiaHom (g.unop ≫ f.unop) =
        (GrothendieckSpace.mapEsakiaHom f.unop).comp (GrothendieckSpace.mapEsakiaHom g.unop) :=
      EsakiaHom.ext fun p ↦ by
        simp only [GrothendieckSpace.mapEsakiaHom_apply, EsakiaHom.comp_apply]
        exact congrArg (GrothendieckSpace.mk p.1)
          (by change (g.unop.app p.1 ≫ f.unop.app p.1) p.2 = f.unop.app p.1 (g.unop.app p.1 p.2)
              rfl)
    change HeytAlg.Hom.hom (HeytAlg.ofHom _) = HeytAlg.Hom.hom (HeytAlg.ofHom _ ≫ HeytAlg.ofHom _)
    rw [HeytAlg.hom_comp, HeytAlg.hom_ofHom, HeytAlg.hom_ofHom, HeytAlg.hom_ofHom,
      ← EsakiaHom.comapHeytingHom_comp, show (f ≫ g).unop = g.unop ≫ f.unop from rfl, hcomp]

@[simp, grind =] theorem stonePresheafToEtaleHeytingAlgOfEsakia_obj_alg
    (X : EsakiaCat.{u}) [Finite X] (F : X ⥤ Profinite.{u}) :
    ((stonePresheafToEtaleHeytingAlgOfEsakia X).obj (Opposite.op F)).alg =
      HeytAlg.of (ClopenUpperSet (GrothendieckSpace F)) := by rfl

@[simp, grind =] theorem stonePresheafToEtaleHeytingAlgOfEsakia_obj_hom
    (X : EsakiaCat.{u}) [Finite X] (F : X ⥤ Profinite.{u}) :
    ((stonePresheafToEtaleHeytingAlgOfEsakia X).obj (Opposite.op F)).hom =
      HeytAlg.ofHom (GrothendieckSpace.projEsakiaHom F).comapHeytingHom := by rfl

@[simp, grind =] theorem stonePresheafToEtaleHeytingAlgOfEsakia_map_right
    (X : EsakiaCat.{u}) [Finite X] {F₁ F₂ : (X ⥤ Profinite.{u})ᵒᵖ} (γ : F₁ ⟶ F₂) :
    ((stonePresheafToEtaleHeytingAlgOfEsakia X).map γ).right =
      HeytAlg.ofHom (GrothendieckSpace.mapEsakiaHom γ.unop).comapHeytingHom := by rfl

/-- Proposition 4.9 (spatial base form): for a finite Esakia space $X$, the category
$\mathbf{S}^X$ of Stone copresheaves on $X$ is dually equivalent to the étale variety
$\mathbf{\acute{E}t}(H_X)$. -/
noncomputable def stonePresheafDualEquivEtaleHeytingAlgOfEsakia (X : EsakiaCat.{u}) [Finite X] :
    (X ⥤ Profinite.{u})ᵒᵖ ≌ EtaleHeytingAlg (ClopenUpperSet X) :=
  ((esakiaLocalHomeoEquivStonePresheaf X).symm.op.trans
    (esakiaLocalHomeoDualEquivEtaleHeytingAlgOfEsakia X))

@[simp] theorem stonePresheafDualEquivEtaleHeytingAlgOfEsakia_functor_obj_alg
    (X : EsakiaCat.{u}) [Finite X] (F : X ⥤ Profinite.{u}) :
    ((stonePresheafDualEquivEtaleHeytingAlgOfEsakia X).functor.obj (Opposite.op F)).alg =
      HeytAlg.of (ClopenUpperSet (GrothendieckSpace F)) := by
  have : Finite (ClopenUpperSet X) := (esakiaSpace_finite_iff_clopenUpperSet_finite X).mp ‹_›
  dsimp [stonePresheafDualEquivEtaleHeytingAlgOfEsakia,
    esakiaLocalHomeoDualEquivEtaleHeytingAlgOfEsakia]
  rw [esakiaLocalHomeoEquivStonePresheaf_inverse,
    esakiaLocalHomeoDualEquivAxiomAlg_functor, etaleEquivAxiomAlg_inverse]; rfl

/-- Proposition 4.9 (algebraic base form): for a finite Heyting algebra $H$, the category
$\mathbf{S}^{X_H}$ of Stone copresheaves on its Esakia dual $X_H = \mathrm{Spec}(H)$ is dually
equivalent to the étale variety $\mathbf{\acute{E}t}(H)$. -/
noncomputable def stonePresheafDualEquivEtaleHeytingAlg (H : Type u) [HeytingAlgebra H] [Finite H] :
    (HeytingSpectrum H ⥤ Profinite.{u})ᵒᵖ ≌ EtaleHeytingAlg H :=
  have : Finite (EsakiaCat.of (HeytingSpectrum H)) :=
    (heytingAlgebra_finite_iff_heytingSpectrum_finite H).mp ‹_›
  (stonePresheafDualEquivEtaleHeytingAlgOfEsakia (EsakiaCat.of (HeytingSpectrum H))).trans
    (EtaleHeytingAlg.congrBase (HeytingSpectrum.clopenUpperSetEquiv H).symm)

/-! ### Lemma 4.11, Corollary 4.10, and Corollary 4.12: Finite limits and finite colimits -/

/-- Forgetful functor $\mathbf{LH}_{\mathbf{E}}/X \hookrightarrow \mathbf{Priestley}/X$ into
Priestley spaces and continuous order-preserving maps over $X$. -/
@[expose] def esakiaLocalHomeoToOverPriestley (X : EsakiaCat.{u}) :
    EsakiaLocalHomeoOver X ⥤ Over (EsakiaCat.toPriestleyCat.obj X) where
  obj A := Over.mk (EsakiaCat.toPriestleyCat.map A.hom)
  map f := Over.homMk (EsakiaCat.toPriestleyCat.map f.left) (by
    change EsakiaCat.toPriestleyCat.map f.left ≫ EsakiaCat.toPriestleyCat.map _ =
      EsakiaCat.toPriestleyCat.map _
    rw [← EsakiaCat.toPriestleyCat.map_comp, f.w])

@[simp, grind =] theorem esakiaLocalHomeoToOverPriestley_obj_left (X : EsakiaCat.{u})
    (A : EsakiaLocalHomeoOver X) :
    ((esakiaLocalHomeoToOverPriestley X).obj A).left = EsakiaCat.toPriestleyCat.obj A.dom := rfl

@[simp, grind =] theorem esakiaLocalHomeoToOverPriestley_obj_hom (X : EsakiaCat.{u})
    (A : EsakiaLocalHomeoOver X) :
    ((esakiaLocalHomeoToOverPriestley X).obj A).hom = EsakiaCat.toPriestleyCat.map A.hom := rfl

@[simp, grind =] theorem esakiaLocalHomeoToOverPriestley_map_left (X : EsakiaCat.{u})
    {A B : EsakiaLocalHomeoOver X} (f : A ⟶ B) :
    ((esakiaLocalHomeoToOverPriestley X).map f).left = EsakiaCat.toPriestleyCat.map f.left := rfl

/-- Fullness and faithfulness of `esakiaLocalHomeoToOverPriestley X`. -/
def esakiaLocalHomeoToOverPriestleyFullyFaithful (X : EsakiaCat.{u}) :
    (esakiaLocalHomeoToOverPriestley X).FullyFaithful where
  preimage {A B} f :=
    EsakiaLocalHomeoOver.homOfContinuousOrderHom f.left.hom fun y ↦
      congrArg (fun g : Order.PriestleyCat.of A.dom ⟶ EsakiaCat.toPriestleyCat.obj X ↦ g y)
        (Over.w f)
  map_preimage {A B} f := by
    ext x
    exact EsakiaLocalHomeoOver.homOfContinuousOrderHom_left_apply _ _ x
  preimage_map {A B} f := by
    ext x
    exact EsakiaLocalHomeoOver.homOfContinuousOrderHom_left_apply _ _ x

/-- Fullness of `esakiaLocalHomeoToOverPriestley X`. -/
instance instFullEsakiaLocalHomeoToOverPriestley (X : EsakiaCat.{u}) :
    (esakiaLocalHomeoToOverPriestley X).Full :=
  (esakiaLocalHomeoToOverPriestleyFullyFaithful X).full

/-- Faithfulness of `esakiaLocalHomeoToOverPriestley X`. -/
instance instFaithfulEsakiaLocalHomeoToOverPriestley (X : EsakiaCat.{u}) :
    (esakiaLocalHomeoToOverPriestley X).Faithful :=
  (esakiaLocalHomeoToOverPriestleyFullyFaithful X).faithful

/-- Forgetful functor $\mathbf{LH}_{\mathbf{E}}/X \hookrightarrow \mathbf{PartOrdTop}/X$ into
ordered topological spaces and continuous order-preserving maps over $X$. -/
@[expose] def esakiaLocalHomeoToOverPartOrdTop (X : EsakiaCat.{u}) :
    EsakiaLocalHomeoOver X ⥤ Over (Order.PriestleyCat.toPartOrdTopCat.obj
      (EsakiaCat.toPriestleyCat.obj X)) :=
  esakiaLocalHomeoToOverPriestley X ⋙ Over.post Order.PriestleyCat.toPartOrdTopCat

/-- Fullness and faithfulness of `esakiaLocalHomeoToOverPartOrdTop X`. -/
def esakiaLocalHomeoToOverPartOrdTopFullyFaithful (X : EsakiaCat.{u}) :
    (esakiaLocalHomeoToOverPartOrdTop X).FullyFaithful :=
  (esakiaLocalHomeoToOverPriestleyFullyFaithful X).comp
    (Order.PriestleyCat.toPartOrdTopCatFullSubcategory.over _)

/-- Fullness of `esakiaLocalHomeoToOverPartOrdTop X`. -/
instance instFullEsakiaLocalHomeoToOverPartOrdTop (X : EsakiaCat.{u}) :
    (esakiaLocalHomeoToOverPartOrdTop X).Full :=
  (esakiaLocalHomeoToOverPartOrdTopFullyFaithful X).full

/-- Faithfulness of `esakiaLocalHomeoToOverPartOrdTop X`. -/
instance instFaithfulEsakiaLocalHomeoToOverPartOrdTop (X : EsakiaCat.{u}) :
    (esakiaLocalHomeoToOverPartOrdTop X).Faithful :=
  (esakiaLocalHomeoToOverPartOrdTopFullyFaithful X).faithful

section LimitsInEsakiaLocalHomeoOver

/-- Over a finite Esakia space $X$, $\mathbf{LH}_{\mathbf{E}}/X$ has all small limits, transported
from `X ⥤ Profinite.{u}` via `esakiaLocalHomeoEquivStonePresheaf X`. -/
noncomputable instance instHasLimitsEsakiaLocalHomeoOver (X : EsakiaCat.{u}) [Finite X] :
    Limits.HasLimits (EsakiaLocalHomeoOver X) :=
  ⟨fun _ _ ↦ Adjunction.hasLimitsOfShape_of_equivalence
    (esakiaLocalHomeoEquivStonePresheaf X).functor⟩

/-- Over a finite Esakia space $X$, $\mathbf{LH}_{\mathbf{E}}/X$ has all finite limits. -/
noncomputable instance instHasFiniteLimitsEsakiaLocalHomeoOver (X : EsakiaCat.{u}) [Finite X] :
    Limits.HasFiniteLimits (EsakiaLocalHomeoOver X) :=
  ⟨fun _ _ _ ↦ inferInstance⟩

/-- Terminal object $\mathrm{id}_X : X \to X$ in $\mathbf{LH}_{\mathbf{E}}/X$. -/
@[expose] def EsakiaLocalHomeoOver.terminalObj (X : EsakiaCat.{u}) :
    EsakiaLocalHomeoOver X where
  dom := X
  hom := 𝟙 X
  strict := isStrictPMorphism_id

@[simp, grind =] theorem EsakiaLocalHomeoOver.terminalObj_dom (X : EsakiaCat.{u}) :
    (EsakiaLocalHomeoOver.terminalObj X).dom = X := by rfl

@[simp, grind =] theorem EsakiaLocalHomeoOver.terminalObj_hom (X : EsakiaCat.{u}) :
    (EsakiaLocalHomeoOver.terminalObj X).hom = 𝟙 X := by rfl

/-- `EsakiaLocalHomeoOver.terminalObj X` is terminal in $\mathbf{LH}_{\mathbf{E}}/X$. -/
def EsakiaLocalHomeoOver.isTerminalTerminalObj (X : EsakiaCat.{u}) :
    Limits.IsTerminal (EsakiaLocalHomeoOver.terminalObj X) :=
  Limits.IsTerminal.ofUniqueHom (fun A ↦ { left := A.hom, w := Category.comp_id A.hom })
    (fun _ m ↦ EsakiaLocalHomeoOver.hom_ext <| (Category.comp_id m.left).symm.trans m.w)

/-- The image of `EsakiaLocalHomeoOver.terminalObj X` under `esakiaLocalHomeoToOverPriestley X` is
terminal in `Over (EsakiaCat.toPriestleyCat.obj X)`. -/
def isTerminalMapTerminalObjOverPriestley (X : EsakiaCat.{u}) :
    Limits.IsTerminal
      ((esakiaLocalHomeoToOverPriestley X).obj (EsakiaLocalHomeoOver.terminalObj X)) :=
  Limits.IsTerminal.ofUniqueHom
    (fun B ↦ Over.homMk B.hom ((Category.comp_id B.hom).trans
      (congrArg (B.hom ≫ ·) (EsakiaCat.toPriestleyCat.map_id X).symm)))
    (fun _ m ↦ Over.OverMorphism.ext <| (Category.comp_id m.left).symm.trans
      ((congrArg (m.left ≫ ·) (EsakiaCat.toPriestleyCat.map_id X)).symm.trans (Over.w m)))

/-- `esakiaLocalHomeoToOverPriestley X` preserves terminal objects (empty limits). -/
noncomputable instance instPreservesTerminalEsakiaLocalHomeoToOverPriestley (X : EsakiaCat.{u}) :
    Limits.PreservesLimitsOfShape (Discrete.{0} PEmpty) (esakiaLocalHomeoToOverPriestley X) :=
  have : Limits.PreservesLimit (Functor.empty (EsakiaLocalHomeoOver X))
      (esakiaLocalHomeoToOverPriestley X) :=
    Limits.preservesLimit_of_preserves_limit_cone
      (EsakiaLocalHomeoOver.isTerminalTerminalObj X)
      ((Limits.isLimitMapConeEmptyConeEquiv (esakiaLocalHomeoToOverPriestley X)
        (EsakiaLocalHomeoOver.terminalObj X)).symm (isTerminalMapTerminalObjOverPriestley X))
  Limits.preservesLimitsOfShape_pempty_of_preservesTerminal (esakiaLocalHomeoToOverPriestley X)

/-- Explicit fiber-product subtype $P = \{(y_2, y_3) \in Y_2 \times Y_3 \mid \alpha(y_2) =
\beta(y_3)\}$ for a cospan $\alpha : Y_2 \to Y_1 \leftarrow Y_3 : \beta$ in
$\mathbf{LH}_{\mathbf{E}}/X$ (`Figure 2`). -/
private def PullbackCarrier {X : EsakiaCat.{u}} {Y₁ Y₂ Y₃ : EsakiaLocalHomeoOver X}
    (α : Y₂ ⟶ Y₁) (β : Y₃ ⟶ Y₁) : Type u :=
  {p : Y₂.dom × Y₃.dom // α.left p.1 = β.left p.2}

private instance instTopologicalSpacePullbackCarrier {X : EsakiaCat.{u}}
    {Y₁ Y₂ Y₃ : EsakiaLocalHomeoOver X} (α : Y₂ ⟶ Y₁) (β : Y₃ ⟶ Y₁) :
    TopologicalSpace (PullbackCarrier α β) := instTopologicalSpaceSubtype

private instance instPartialOrderPullbackCarrier {X : EsakiaCat.{u}}
    {Y₁ Y₂ Y₃ : EsakiaLocalHomeoOver X} (α : Y₂ ⟶ Y₁) (β : Y₃ ⟶ Y₁) :
    PartialOrder (PullbackCarrier α β) := Subtype.partialOrder _

private lemma isClosed_pullbackCarrier {X : EsakiaCat.{u}}
    {Y₁ Y₂ Y₃ : EsakiaLocalHomeoOver X} (α : Y₂ ⟶ Y₁) (β : Y₃ ⟶ Y₁) :
    IsClosed {p : Y₂.dom × Y₃.dom | α.left p.1 = β.left p.2} := by
  have : T2Space Y₁.dom := (priestleySpace_t2_and_isZeroDimensional (X := Y₁.dom)).1
  exact isClosed_eq ((map_continuous α.left.hom).comp continuous_fst)
    ((map_continuous β.left.hom).comp continuous_snd)

private instance instCompactSpacePullbackCarrier {X : EsakiaCat.{u}}
    {Y₁ Y₂ Y₃ : EsakiaLocalHomeoOver X} (α : Y₂ ⟶ Y₁) (β : Y₃ ⟶ Y₁) :
    CompactSpace (PullbackCarrier α β) :=
  isCompact_iff_compactSpace.mp (isClosed_pullbackCarrier α β).isCompact

private instance instT2SpacePullbackCarrier {X : EsakiaCat.{u}}
    {Y₁ Y₂ Y₃ : EsakiaLocalHomeoOver X} (α : Y₂ ⟶ Y₁) (β : Y₃ ⟶ Y₁) :
    T2Space (PullbackCarrier α β) :=
  have : T2Space Y₂.dom := (priestleySpace_t2_and_isZeroDimensional (X := Y₂.dom)).1
  have : T2Space Y₃.dom := (priestleySpace_t2_and_isZeroDimensional (X := Y₃.dom)).1
  inferInstanceAs (T2Space {p : Y₂.dom × Y₃.dom // α.left p.1 = β.left p.2})

private lemma priestleySpace_pullbackCarrier {X : EsakiaCat.{u}}
    {Y₁ Y₂ Y₃ : EsakiaLocalHomeoOver X} (α : Y₂ ⟶ Y₁) (β : Y₃ ⟶ Y₁) :
    PriestleySpace (PullbackCarrier α β) where
  priestley {p q} hnot := by
    by_cases h1 : p.1.1 ≤ q.1.1
    · have h2 : ¬ p.1.2 ≤ q.1.2 := fun h2 ↦ hnot (Subtype.mk_le_mk.mpr ⟨h1, h2⟩)
      obtain ⟨U, hUcl, hUup, hpU, hqU⟩ := exists_isClopen_upper_of_not_le h2
      exact ⟨(fun r : PullbackCarrier α β ↦ r.1.2) ⁻¹' U,
        hUcl.preimage (continuous_snd.comp continuous_subtype_val),
        hUup.preimage fun _ _ h ↦ (Prod.mk_le_mk.mp h).2, hpU, hqU⟩
    · obtain ⟨U, hUcl, hUup, hpU, hqU⟩ := exists_isClopen_upper_of_not_le h1
      exact ⟨(fun r : PullbackCarrier α β ↦ r.1.1) ⁻¹' U,
        hUcl.preimage (continuous_fst.comp continuous_subtype_val),
        hUup.preimage fun _ _ h ↦ (Prod.mk_le_mk.mp h).1, hpU, hqU⟩

private abbrev PullbackFiber {X : EsakiaCat.{u}} [Finite X]
    {Y₁ Y₂ Y₃ : EsakiaLocalHomeoOver X} (α : Y₂ ⟶ Y₁) (β : Y₃ ⟶ Y₁) (x : X) : Type u :=
  {q : Y₂.fiberProfinite x × Y₃.fiberProfinite x // α.left q.1.1 = β.left q.2.1}

private lemma isClosed_pullbackFiber {X : EsakiaCat.{u}} [Finite X]
    {Y₁ Y₂ Y₃ : EsakiaLocalHomeoOver X} (α : Y₂ ⟶ Y₁) (β : Y₃ ⟶ Y₁) (x : X) :
    IsClosed {q : Y₂.fiberProfinite x × Y₃.fiberProfinite x | α.left q.1.1 = β.left q.2.1} := by
  have : T2Space Y₁.dom := (priestleySpace_t2_and_isZeroDimensional (X := Y₁.dom)).1
  exact isClosed_eq
    ((map_continuous α.left.hom).comp (continuous_subtype_val.comp continuous_fst))
    ((map_continuous β.left.hom).comp (continuous_subtype_val.comp continuous_snd))

private instance instCompactSpacePullbackFiber {X : EsakiaCat.{u}} [Finite X]
    {Y₁ Y₂ Y₃ : EsakiaLocalHomeoOver X} (α : Y₂ ⟶ Y₁) (β : Y₃ ⟶ Y₁) (x : X) :
    CompactSpace (PullbackFiber α β x) :=
  isCompact_iff_compactSpace.mp (isClosed_pullbackFiber α β x).isCompact

private noncomputable def pointwisePullbackPresheaf {X : EsakiaCat.{u}} [Finite X]
    {Y₁ Y₂ Y₃ : EsakiaLocalHomeoOver X} (α : Y₂ ⟶ Y₁) (β : Y₃ ⟶ Y₁) :
    X ⥤ Profinite.{u} where
  obj x := Profinite.of (PullbackFiber α β x)
  map {x y} u :=
    let cval : Continuous (fun q : PullbackFiber α β x ↦ q.1) := continuous_subtype_val
    let c1 : Continuous (fun q : PullbackFiber α β x ↦ Y₂.fiberLift (leOfHom u) q.1.1) :=
      (Y₂.continuous_fiberLift (leOfHom u)).comp (continuous_fst.comp cval)
    let c2 : Continuous (fun q : PullbackFiber α β x ↦ Y₃.fiberLift (leOfHom u) q.1.2) :=
      (Y₃.continuous_fiberLift (leOfHom u)).comp (continuous_snd.comp cval)
    let hmem : ∀ q : PullbackFiber α β x,
        α.left (Y₂.fiberLift (leOfHom u) q.1.1).1 =
          β.left (Y₃.fiberLift (leOfHom u) q.1.2).1 := fun q ↦ by
      have h1 : Y₁.hom (α.left (Y₂.fiberLift (leOfHom u) q.1.1).1) = y :=
        (congrArg (fun k ↦ k (Y₂.fiberLift (leOfHom u) q.1.1).1) α.w).trans
          (Y₂.fiberLift_hom (leOfHom u) q.1.1)
      have h2 : Y₁.hom (β.left (Y₃.fiberLift (leOfHom u) q.1.2).1) = y :=
        (congrArg (fun k ↦ k (Y₃.fiberLift (leOfHom u) q.1.2).1) β.w).trans
          (Y₃.fiberLift_hom (leOfHom u) q.1.2)
      exact Y₁.strict.eq_of_le_of_map_eq (α.left.hom.monotone' (Y₂.fiberLift_le (leOfHom u) q.1.1))
        ((congrArg (· ≤ _) q.2).mpr (β.left.hom.monotone' (Y₃.fiberLift_le (leOfHom u) q.1.2)))
        (h1.trans h2.symm)
    CompHausLike.ofHom _
      ⟨fun q ↦ ⟨(Y₂.fiberLift (leOfHom u) q.1.1, Y₃.fiberLift (leOfHom u) q.1.2), hmem q⟩,
        (c1.prodMk c2).subtype_mk hmem⟩
  map_id x := by ext q <;> [exact Y₂.fiberLift_rfl q.1.1; exact Y₃.fiberLift_rfl q.1.2]
  map_comp {x y z} u v := by
    ext q <;> [exact (Y₂.fiberLift_trans (leOfHom u) (leOfHom v) q.1.1).symm;
      exact (Y₃.fiberLift_trans (leOfHom u) (leOfHom v) q.1.2).symm]

private noncomputable def grothendieckPullbackPriestleyIso {X : EsakiaCat.{u}} [Finite X]
    {Y₁ Y₂ Y₃ : EsakiaLocalHomeoOver X} (α : Y₂ ⟶ Y₁) (β : Y₃ ⟶ Y₁) :
    GrothendieckSpace (pointwisePullbackPresheaf α β) ≃ₚ PullbackCarrier α β := by
  let G := pointwisePullbackPresheaf α β
  let toFun : GrothendieckSpace G → PullbackCarrier α β :=
    fun p ↦ ⟨(p.snd.1.1.1, p.snd.1.2.1), p.snd.2⟩
  let invFun : PullbackCarrier α β → GrothendieckSpace G := fun p ↦
    ⟨Y₂.hom p.1.1, ⟨(⟨p.1.1, rfl⟩, ⟨p.1.2,
      ((congrArg (fun k ↦ k p.1.2) β.w).symm.trans (congrArg Y₁.hom p.2.symm)).trans
        (congrArg (fun k ↦ k p.1.1) α.w)⟩), p.2⟩⟩
  have hleft : Function.LeftInverse invFun toFun := by
    rintro ⟨x, ⟨⟨⟨y₂, hy₂⟩, ⟨y₃, hy₃⟩⟩, heq⟩⟩; dsimp [toFun, invFun]; subst hy₂; rfl
  have hright : Function.RightInverse invFun toFun := fun _ ↦ Subtype.ext rfl
  have hcont_to : Continuous toFun :=
    (GrothendieckSpace.continuous_iff (F := G)).mpr fun x ↦ by
      let cval : Continuous (fun q : G.obj x ↦ (q : PullbackFiber α β x).1) :=
        continuous_subtype_val
      exact ((continuous_subtype_val.comp (continuous_fst.comp cval)).prodMk
        (continuous_subtype_val.comp (continuous_snd.comp cval))).subtype_mk _
  let homeo := homeomorphOfContinuousBijective hcont_to ⟨hleft.injective, hright.surjective⟩
  have hcont_inv : Continuous invFun := by
    have hfn : invFun = homeo.symm := funext fun p ↦ by
      apply hleft.injective
      rw [hright p, ← homeomorphOfContinuousBijective_apply hcont_to
        ⟨hleft.injective, hright.surjective⟩]
      exact (homeo.apply_symm_apply p).symm
    exact hfn ▸ homeo.continuous_invFun
  exact
    { toEquiv := { toFun := toFun, invFun := invFun, left_inv := hleft, right_inv := hright }
      map_rel_iff' := fun {p q} ↦ by
        rw [GrothendieckSpace.le_iff]
        refine ⟨fun hpq ↦ ?_, fun ⟨h, hmap⟩ ↦ ?_⟩
        · have hpq' := Prod.mk_le_mk.mp hpq
          have hfst : p.fst ≤ q.fst :=
            (p.snd.1.1.2.symm.trans_le (Y₂.hom.hom.monotone' hpq'.1)).trans_eq q.snd.1.1.2
          exact ⟨hfst, Subtype.ext (Prod.ext ((Y₂.fiberLift_eq_iff hfst _ _).mpr hpq'.1)
            ((Y₃.fiberLift_eq_iff hfst _ _).mpr hpq'.2))⟩
        · have hmap' : (G.map (homOfLE h) p.snd).1 = q.snd.1 := congrArg Subtype.val hmap
          exact Subtype.mk_le_mk.mpr <| Prod.mk_le_mk.mpr
            ⟨(Y₂.fiberLift_eq_iff h _ _).mp (Subtype.ext (congrArg (·.1.1) hmap')),
              (Y₃.fiberLift_eq_iff h _ _).mp (Subtype.ext (congrArg (·.2.1) hmap'))⟩
      continuous_toFun := hcont_to, continuous_invFun := hcont_inv }

private lemma grothendieckPullbackPriestleyIso_apply_fst_fst {X : EsakiaCat.{u}} [Finite X]
    {Y₁ Y₂ Y₃ : EsakiaLocalHomeoOver X} (α : Y₂ ⟶ Y₁) (β : Y₃ ⟶ Y₁)
    (q : GrothendieckSpace (pointwisePullbackPresheaf α β)) :
    Y₂.hom (grothendieckPullbackPriestleyIso α β q).1.1 = q.fst := q.snd.1.1.2

private lemma esakiaSpace_pullbackCarrier {X : EsakiaCat.{u}} [Finite X]
    {Y₁ Y₂ Y₃ : EsakiaLocalHomeoOver X} (α : Y₂ ⟶ Y₁) (β : Y₃ ⟶ Y₁) :
    EsakiaSpace (PullbackCarrier α β) :=
  let _ : PriestleySpace (PullbackCarrier α β) := priestleySpace_pullbackCarrier α β
  { isClopen_lowerClosure := fun {s} hs ↦ by
      let G := pointwisePullbackPresheaf α β
      let e := grothendieckPullbackPriestleyIso α β
      have hlow_pre : IsClopen (lowerClosure (e.toHomeomorph ⁻¹' s) : Set (GrothendieckSpace G)) :=
        EsakiaSpace.isClopen_lowerClosure_of_isClopen (hs.preimage e.toHomeomorph.continuous)
      have himg : (lowerClosure s : Set (PullbackCarrier α β)) =
          e.toHomeomorph.symm ⁻¹' (lowerClosure (e.toHomeomorph ⁻¹' s)) := by
        ext p; simp only [Set.mem_preimage, SetLike.mem_coe, mem_lowerClosure]
        refine ⟨fun ⟨q, hqs, hpq⟩ ↦ ⟨e.toHomeomorph.symm q, by simpa [e] using hqs,
          e.toOrderIso.le_iff_le.mp (by simpa [e] using hpq)⟩,
          fun ⟨r, hrs, hpr⟩ ↦ ⟨e.toHomeomorph r, hrs, by simpa [e] using e.toOrderIso.monotone hpr⟩⟩
      rw [himg]; exact hlow_pre.preimage e.toHomeomorph.symm.continuous }

/-- Pullback object $P = Y_2 \times_{Y_1} Y_3$ in $\mathbf{LH}_{\mathbf{E}}/X$ (`Figure 2`). -/
private noncomputable def pullbackObj {X : EsakiaCat.{u}} [Finite X]
    {Y₁ Y₂ Y₃ : EsakiaLocalHomeoOver X} (α : Y₂ ⟶ Y₁) (β : Y₃ ⟶ Y₁) :
    EsakiaLocalHomeoOver X :=
  let _ : EsakiaSpace (PullbackCarrier α β) := esakiaSpace_pullbackCarrier α β
  let G := pointwisePullbackPresheaf α β
  let e := grothendieckPullbackPriestleyIso α β
  let toX : PullbackCarrier α β → X := fun p ↦ Y₂.hom p.1.1
  have hcomp : toX ∘ ⇑e = GrothendieckSpace.proj G := funext fun p ↦
    (grothendieckPullbackPriestleyIso_apply_fst_fst α β p).trans
      (GrothendieckSpace.proj_apply G p).symm
  have hstrict : IsStrictPMorphism toX := by
    have hcomp2 : toX = GrothendieckSpace.proj G ∘ ⇑e.symm := funext fun p ↦ by
      simpa [e] using congrFun hcomp (e.symm p)
    rw [hcomp2]
    exact (GrothendieckSpace.isStrictPMorphism_proj G).comp (isStrictPMorphism_iff.mpr
      ⟨fun _ _ h ↦ e.symm.map_le_map_iff.mpr h, fun {a b} hab ↦
        ⟨e b, ⟨e.symm.map_le_map_iff.mp (by rw [e.symm_apply_apply]; exact hab),
          e.symm_apply_apply _⟩, fun x ⟨_, hc⟩ ↦ by rw [← hc, e.apply_symm_apply]⟩⟩)
  { dom := EsakiaCat.of (PullbackCarrier α β)
    hom := EsakiaCat.ofHom
      { toFun := toX, monotone' := hstrict.monotone
        continuous_toFun :=
          (map_continuous Y₂.hom.hom).comp (continuous_fst.comp continuous_subtype_val)
        exists_map_eq_of_map_le' := hasBackCondition_iff.mp hstrict.isPMorphism.hasBackCondition }
    strict := hstrict }

/-- First pullback projection $P \to Y_2$ in $\mathbf{LH}_{\mathbf{E}}/X$ (`Figure 2`). -/
private noncomputable def pullbackFst {X : EsakiaCat.{u}} [Finite X]
    {Y₁ Y₂ Y₃ : EsakiaLocalHomeoOver X} (α : Y₂ ⟶ Y₁) (β : Y₃ ⟶ Y₁) :
    pullbackObj α β ⟶ Y₂ :=
  let _ : EsakiaSpace (PullbackCarrier α β) := esakiaSpace_pullbackCarrier α β
  EsakiaLocalHomeoOver.homOfContinuousOrderHom
    ⟨⟨fun (p : PullbackCarrier α β) ↦ p.1.1, fun _ _ h ↦ (Prod.mk_le_mk.mp h).1⟩,
      continuous_fst.comp continuous_subtype_val⟩ (fun _ ↦ rfl)

private lemma pullbackFst_left_apply {X : EsakiaCat.{u}} [Finite X]
    {Y₁ Y₂ Y₃ : EsakiaLocalHomeoOver X} (α : Y₂ ⟶ Y₁) (β : Y₃ ⟶ Y₁)
    (p : (pullbackObj α β).dom) :
    (pullbackFst α β).left p = (p : PullbackCarrier α β).1.1 :=
  EsakiaLocalHomeoOver.homOfContinuousOrderHom_left_apply _ _ p

/-- Second pullback projection $P \to Y_3$ in $\mathbf{LH}_{\mathbf{E}}/X$ (`Figure 2`). -/
private noncomputable def pullbackSnd {X : EsakiaCat.{u}} [Finite X]
    {Y₁ Y₂ Y₃ : EsakiaLocalHomeoOver X} (α : Y₂ ⟶ Y₁) (β : Y₃ ⟶ Y₁) :
    pullbackObj α β ⟶ Y₃ :=
  let _ : EsakiaSpace (PullbackCarrier α β) := esakiaSpace_pullbackCarrier α β
  EsakiaLocalHomeoOver.homOfContinuousOrderHom
    ⟨⟨fun (p : PullbackCarrier α β) ↦ p.1.2, fun _ _ h ↦ (Prod.mk_le_mk.mp h).2⟩,
      continuous_snd.comp continuous_subtype_val⟩
    (fun (p : PullbackCarrier α β) ↦
      ((congrArg (fun k ↦ k p.1.2) β.w).symm.trans (congrArg Y₁.hom p.2.symm)).trans
        (congrArg (fun k ↦ k p.1.1) α.w))

private lemma pullbackSnd_left_apply {X : EsakiaCat.{u}} [Finite X]
    {Y₁ Y₂ Y₃ : EsakiaLocalHomeoOver X} (α : Y₂ ⟶ Y₁) (β : Y₃ ⟶ Y₁)
    (p : (pullbackObj α β).dom) :
    (pullbackSnd α β).left p = (p : PullbackCarrier α β).1.2 :=
  EsakiaLocalHomeoOver.homOfContinuousOrderHom_left_apply _ _ p

private lemma pullbackSq_w {X : EsakiaCat.{u}} [Finite X]
    {Y₁ Y₂ Y₃ : EsakiaLocalHomeoOver X} (α : Y₂ ⟶ Y₁) (β : Y₃ ⟶ Y₁) :
    pullbackFst α β ≫ α = pullbackSnd α β ≫ β := by
  apply EsakiaLocalHomeoOver.hom_ext; apply EsakiaCat.ext; intro p
  let p' : PullbackCarrier α β := p
  change α.left ((pullbackFst α β).left p) = β.left ((pullbackSnd α β).left p)
  rw [pullbackFst_left_apply, pullbackSnd_left_apply]; exact p'.2

private noncomputable def pullbackCone {X : EsakiaCat.{u}} [Finite X]
    {Y₁ Y₂ Y₃ : EsakiaLocalHomeoOver X} (α : Y₂ ⟶ Y₁) (β : Y₃ ⟶ Y₁) :
    Limits.PullbackCone α β :=
  Limits.PullbackCone.mk (pullbackFst α β) (pullbackSnd α β) (pullbackSq_w α β)

private noncomputable def pullbackLift {X : EsakiaCat.{u}} [Finite X]
    {Y₁ Y₂ Y₃ : EsakiaLocalHomeoOver X} (α : Y₂ ⟶ Y₁) (β : Y₃ ⟶ Y₁)
    (s : Limits.PullbackCone α β) : s.pt ⟶ pullbackObj α β :=
  let _ : EsakiaSpace (PullbackCarrier α β) := esakiaSpace_pullbackCarrier α β
  EsakiaLocalHomeoOver.homOfContinuousOrderHom
    ⟨⟨fun z ↦ (⟨(s.fst.left z, s.snd.left z), by
        have hs := congrArg (fun g : s.pt ⟶ Y₁ ↦ g.left z) s.condition
        simpa [EsakiaLocalHomeoOver.comp_left, EsakiaCat.hom_comp] using hs⟩ :
        PullbackCarrier α β),
      fun _ _ h ↦ Subtype.mk_le_mk.mpr <|
        Prod.mk_le_mk.mpr ⟨s.fst.left.hom.monotone' h, s.snd.left.hom.monotone' h⟩⟩,
      ((map_continuous s.fst.left.hom).prodMk (map_continuous s.snd.left.hom)).subtype_mk _⟩
    (fun z ↦ congrArg (fun k ↦ k z) s.fst.w)

private lemma pullbackLift_left_apply {X : EsakiaCat.{u}} [Finite X]
    {Y₁ Y₂ Y₃ : EsakiaLocalHomeoOver X} (α : Y₂ ⟶ Y₁) (β : Y₃ ⟶ Y₁)
    (s : Limits.PullbackCone α β) (z : s.pt.dom) :
    ((pullbackLift α β s).left z : PullbackCarrier α β) =
      ⟨(s.fst.left z, s.snd.left z), by
        have hs := congrArg (fun g : s.pt ⟶ Y₁ ↦ g.left z) s.condition
        simpa [EsakiaLocalHomeoOver.comp_left, EsakiaCat.hom_comp] using hs⟩ :=
  EsakiaLocalHomeoOver.homOfContinuousOrderHom_left_apply _ _ z

private noncomputable def isLimitPullbackCone {X : EsakiaCat.{u}} [Finite X]
    {Y₁ Y₂ Y₃ : EsakiaLocalHomeoOver X} (α : Y₂ ⟶ Y₁) (β : Y₃ ⟶ Y₁) :
    Limits.IsLimit (pullbackCone α β) :=
  Limits.PullbackCone.IsLimit.mk (pullbackSq_w α β) (pullbackLift α β)
    (fun s ↦ EsakiaLocalHomeoOver.hom_ext <| EsakiaCat.ext fun z ↦
      (pullbackFst_left_apply α β _).trans (congrArg (·.1.1) (pullbackLift_left_apply α β s z)))
    (fun s ↦ EsakiaLocalHomeoOver.hom_ext <| EsakiaCat.ext fun z ↦
      (pullbackSnd_left_apply α β _).trans (congrArg (·.1.2) (pullbackLift_left_apply α β s z)))
    (fun s m hm₁ hm₂ ↦ EsakiaLocalHomeoOver.hom_ext <| EsakiaCat.ext fun z ↦ by
      rw [pullbackLift_left_apply]
      exact Subtype.ext (Prod.ext
        ((pullbackFst_left_apply α β (m.left z)).symm.trans
          (congrArg (fun g : s.pt ⟶ Y₂ ↦ g.left z) hm₁))
        ((pullbackSnd_left_apply α β (m.left z)).symm.trans
          (congrArg (fun g : s.pt ⟶ Y₃ ↦ g.left z) hm₂))))

private lemma pullbackCone_condition_overPriestley {X : EsakiaCat.{u}}
    {Y₁ Y₂ Y₃ : EsakiaLocalHomeoOver X} (α : Y₂ ⟶ Y₁) (β : Y₃ ⟶ Y₁)
    (s : Limits.PullbackCone ((esakiaLocalHomeoToOverPriestley X).map α)
      ((esakiaLocalHomeoToOverPriestley X).map β)) (z : s.pt.left) :
    α.left (s.fst.left z) = β.left (s.snd.left z) := by
  have hs := congrArg (fun g : s.pt ⟶ (esakiaLocalHomeoToOverPriestley X).obj Y₁ ↦ g.left z)
    s.condition
  rwa [Over.comp_left, Over.comp_left, esakiaLocalHomeoToOverPriestley_map_left,
    esakiaLocalHomeoToOverPriestley_map_left] at hs

private noncomputable def pullbackLiftOverPriestley {X : EsakiaCat.{u}} [Finite X]
    {Y₁ Y₂ Y₃ : EsakiaLocalHomeoOver X} (α : Y₂ ⟶ Y₁) (β : Y₃ ⟶ Y₁)
    (s : Limits.PullbackCone ((esakiaLocalHomeoToOverPriestley X).map α)
      ((esakiaLocalHomeoToOverPriestley X).map β)) :
    s.pt ⟶ (esakiaLocalHomeoToOverPriestley X).obj (pullbackObj α β) :=
  let _ : PriestleySpace (PullbackCarrier α β) := priestleySpace_pullbackCarrier α β
  Over.homMk (Order.PriestleyCat.ofHom
    ⟨⟨fun z ↦ (⟨(s.fst.left z, s.snd.left z),
        pullbackCone_condition_overPriestley α β s z⟩ : PullbackCarrier α β),
      fun _ _ h ↦ Subtype.mk_le_mk.mpr <|
        Prod.mk_le_mk.mpr ⟨s.fst.left.hom.monotone' h, s.snd.left.hom.monotone' h⟩⟩,
      ((map_continuous s.fst.left.hom).prodMk (map_continuous s.snd.left.hom)).subtype_mk _⟩)
    (by ext z; exact congrArg (fun k ↦ k z) (Over.w s.fst))

private lemma pullbackLiftOverPriestley_left_apply {X : EsakiaCat.{u}} [Finite X]
    {Y₁ Y₂ Y₃ : EsakiaLocalHomeoOver X} (α : Y₂ ⟶ Y₁) (β : Y₃ ⟶ Y₁)
    (s : Limits.PullbackCone ((esakiaLocalHomeoToOverPriestley X).map α)
      ((esakiaLocalHomeoToOverPriestley X).map β)) (z : s.pt.left) :
    (((pullbackLiftOverPriestley α β s).left z :
      ((esakiaLocalHomeoToOverPriestley X).obj (pullbackObj α β)).left) : PullbackCarrier α β) =
      ⟨(s.fst.left z, s.snd.left z), pullbackCone_condition_overPriestley α β s z⟩ := rfl

private noncomputable def isLimitMapPullbackConeOverPriestley {X : EsakiaCat.{u}} [Finite X]
    {Y₁ Y₂ Y₃ : EsakiaLocalHomeoOver X} (α : Y₂ ⟶ Y₁) (β : Y₃ ⟶ Y₁) :
    Limits.IsLimit ((esakiaLocalHomeoToOverPriestley X).mapCone (pullbackCone α β)) :=
  (Limits.PullbackCone.isLimitMapConeEquiv (pullbackCone α β)
    (esakiaLocalHomeoToOverPriestley X)).symm <| Limits.PullbackCone.IsLimit.mk
      ((pullbackCone α β).map (esakiaLocalHomeoToOverPriestley X)).condition
      (pullbackLiftOverPriestley α β)
      (fun s ↦ by
        ext z
        change (pullbackFst α β).left ((pullbackLiftOverPriestley α β s).left z) = s.fst.left z
        exact (pullbackFst_left_apply α β _).trans
          (congrArg (·.1.1) (pullbackLiftOverPriestley_left_apply α β s z)))
      (fun s ↦ by
        ext z
        change (pullbackSnd α β).left ((pullbackLiftOverPriestley α β s).left z) = s.snd.left z
        exact (pullbackSnd_left_apply α β _).trans
          (congrArg (·.1.2) (pullbackLiftOverPriestley_left_apply α β s z)))
      (fun s m hm₁ hm₂ ↦ by
        ext z
        change (m.left z : PullbackCarrier α β) = (pullbackLiftOverPriestley α β s).left z
        rw [pullbackLiftOverPriestley_left_apply]
        exact Subtype.ext (Prod.ext
          ((pullbackFst_left_apply α β (m.left z)).symm.trans
            (congrArg (fun g : s.pt ⟶ (esakiaLocalHomeoToOverPriestley X).obj Y₂ ↦ g.left z) hm₁))
          ((pullbackSnd_left_apply α β (m.left z)).symm.trans
            (congrArg (fun g : s.pt ⟶ (esakiaLocalHomeoToOverPriestley X).obj Y₃ ↦ g.left z)
              hm₂))))

/-- `esakiaLocalHomeoToOverPriestley X` preserves pullbacks for finite Esakia spaces $X$
(`Figure 2`). -/
noncomputable instance instPreservesPullbacksEsakiaLocalHomeoToOverPriestley (X : EsakiaCat.{u})
    [Finite X] :
    Limits.PreservesLimitsOfShape Limits.WalkingCospan (esakiaLocalHomeoToOverPriestley X) where
  preservesLimit {K} :=
    have := Limits.preservesLimit_of_preserves_limit_cone
      (isLimitPullbackCone (K.map Limits.WalkingCospan.Hom.inl)
        (K.map Limits.WalkingCospan.Hom.inr))
      (isLimitMapPullbackConeOverPriestley (K.map Limits.WalkingCospan.Hom.inl)
        (K.map Limits.WalkingCospan.Hom.inr))
    Limits.preservesLimit_of_iso_diagram (esakiaLocalHomeoToOverPriestley X)
      (Limits.diagramIsoCospan K).symm

/-- **Lemma 4.11**: For a finite Esakia space $X$, the forgetful
functor $\mathbf{LH}_{\mathbf{E}}/X \hookrightarrow \mathbf{Priestley}/X$ preserves all finite
limits. -/
noncomputable instance instPreservesFiniteLimitsEsakiaLocalHomeoToOverPriestley (X : EsakiaCat.{u})
    [Finite X] : Limits.PreservesFiniteLimits (esakiaLocalHomeoToOverPriestley X) :=
  Limits.preservesFiniteLimits_of_preservesTerminal_and_pullbacks
    (esakiaLocalHomeoToOverPriestley X)

private noncomputable instance instPreservesTerminalOverPostToPartOrdTop
    (X : Order.PriestleyCat.{u}) :
    Limits.PreservesLimitsOfShape (Discrete.{0} PEmpty)
      (Over.post Order.PriestleyCat.toPartOrdTopCat.{u} (X := X)) :=
  have hterm : Limits.IsTerminal
      ((Over.post Order.PriestleyCat.toPartOrdTopCat.{u} (X := X)).obj (Over.mk (𝟙 X))) :=
    Limits.IsTerminal.ofIso Over.mkIdTerminal
      (Over.isoMk (Iso.refl _) <| (Category.id_comp _).trans <| by
        change Order.PriestleyCat.toPartOrdTopCat.map (𝟙 X) = 𝟙 _
        exact Order.PriestleyCat.toPartOrdTopCat.map_id X)
  have hcone : Limits.IsLimit ((Over.post Order.PriestleyCat.toPartOrdTopCat.{u} (X := X)).mapCone
      (Limits.asEmptyCone (Over.mk (𝟙 X)))) :=
    (Limits.isLimitMapConeEmptyConeEquiv
      (Over.post Order.PriestleyCat.toPartOrdTopCat.{u} (X := X)) (Over.mk (𝟙 X))).symm hterm
  have : Limits.PreservesLimit (Functor.empty (Over X))
      (Over.post Order.PriestleyCat.toPartOrdTopCat.{u} (X := X)) :=
    Limits.preservesLimit_of_preserves_limit_cone Over.mkIdTerminal hcone
  Limits.preservesLimitsOfShape_pempty_of_preservesTerminal _

private noncomputable instance instPreservesPullbacksOverPostToPartOrdTop
    (X : Order.PriestleyCat.{u}) :
    Limits.PreservesLimitsOfShape Limits.WalkingCospan
      (Over.post Order.PriestleyCat.toPartOrdTopCat.{u} (X := X)) :=
  let F := Over.post Order.PriestleyCat.toPartOrdTopCat.{u} (X := X)
  let G := Over.forget (Order.PriestleyCat.toPartOrdTopCat.{u}.obj X)
  have _ : Limits.PreservesLimitsOfShape Limits.WalkingCospan (F ⋙ G) :=
    Limits.preservesLimitsOfShape_of_natIso
      (eqToIso (Over.post_forget_eq_forget_comp Order.PriestleyCat.toPartOrdTopCat.{u} X)).symm
  Limits.preservesLimitsOfShape_of_reflects_of_preserves F G

/-- **Lemma 4.11 (`\label{finite-limits-lemma}`, ordered-topological form)**: For a finite Esakia
space $X$, the forgetful functor $\mathbf{LH}_{\mathbf{E}}/X \hookrightarrow
\mathbf{PartOrdTop}/X$ into ordered topological spaces over $X$ preserves all finite limits. -/
noncomputable instance instPreservesFiniteLimitsEsakiaLocalHomeoToOverPartOrdTop (X : EsakiaCat.{u})
    [Finite X] : Limits.PreservesFiniteLimits (esakiaLocalHomeoToOverPartOrdTop X) :=
  have : Limits.PreservesFiniteLimits
      (Over.post Order.PriestleyCat.toPartOrdTopCat.{u} (X := EsakiaCat.toPriestleyCat.obj X)) :=
    Limits.preservesFiniteLimits_of_preservesTerminal_and_pullbacks _
  Limits.comp_preservesFiniteLimits (esakiaLocalHomeoToOverPriestley X)
    (Over.post Order.PriestleyCat.toPartOrdTopCat.{u})

end LimitsInEsakiaLocalHomeoOver

section ColimitsInEtaleHeytingAlg

/-- Over a finite Heyting algebra $H$, $\mathbf{\acute{E}t}(H)$ has all small colimits,
transported from small limits in $\mathbf{LH}_{\mathbf{E}}/X_H$ across
`esakiaLocalHomeoDualEquivEtaleHeytingAlg H`. -/
noncomputable instance instHasColimitsEtaleHeytingAlg (H : Type u) [HeytingAlgebra H] [Finite H] :
    Limits.HasColimits (EtaleHeytingAlg H) := by
  have : Finite (EsakiaCat.of (HeytingSpectrum H)) :=
    (heytingAlgebra_finite_iff_heytingSpectrum_finite H).mp ‹_›
  have : Limits.HasLimits (EtaleHeytingAlg H)ᵒᵖ :=
    ⟨fun _ _ ↦ Adjunction.hasLimitsOfShape_of_equivalence
      (esakiaLocalHomeoDualEquivEtaleHeytingAlg H).rightOp.inverse⟩
  exact Limits.hasColimits_of_hasLimits_op

/-- Over a finite Heyting algebra $H$, $\mathbf{\acute{E}t}(H)$ has all finite colimits. -/
noncomputable instance instHasFiniteColimitsEtaleHeytingAlg (H : Type u) [HeytingAlgebra H]
    [Finite H] : Limits.HasFiniteColimits (EtaleHeytingAlg H) := ⟨fun _ _ _ ↦ inferInstance⟩

/-- Forgetful functor $\mathbf{\acute{E}t}(H) \to H / \mathbf{BddDistLat}$ into bounded
distributive $H$-algebras. -/
@[expose] def etaleToUnderBddDistLat (H : Type u) [HeytingAlgebra H] :
    EtaleHeytingAlg H ⥤ Under (BddDistLat.of H) :=
  EtaleHeytingAlg.toUnder H ⋙ Under.post HeytAlg.toBddDistLat

@[simp, grind =] theorem etaleToUnderBddDistLat_obj_right (H : Type u) [HeytingAlgebra H]
    (A : EtaleHeytingAlg H) :
    ((etaleToUnderBddDistLat H).obj A).right = HeytAlg.toBddDistLat.obj A.alg := rfl

@[simp, grind =] theorem etaleToUnderBddDistLat_obj_hom (H : Type u) [HeytingAlgebra H]
    (A : EtaleHeytingAlg H) :
    ((etaleToUnderBddDistLat H).obj A).hom = HeytAlg.toBddDistLat.map A.hom := rfl

@[simp, grind =] theorem etaleToUnderBddDistLat_map_right (H : Type u) [HeytingAlgebra H]
    {A B : EtaleHeytingAlg H} (f : A ⟶ B) :
    ((etaleToUnderBddDistLat H).map f).right = HeytAlg.toBddDistLat.map f.right := rfl

/-- Forgetful functor $\mathbf{\acute{E}t}(H) \to \mathbf{BddDistLat}$ forgetting the Heyting
implication and $H$-algebra structure. -/
@[expose] def etaleToBddDistLat (H : Type u) [HeytingAlgebra H] :
    EtaleHeytingAlg H ⥤ BddDistLat.{u} :=
  etaleToUnderBddDistLat H ⋙ Under.forget (BddDistLat.of H)

@[simp, grind =] theorem etaleToBddDistLat_obj (H : Type u) [HeytingAlgebra H]
    (A : EtaleHeytingAlg H) : (etaleToBddDistLat H).obj A = HeytAlg.toBddDistLat.obj A.alg := rfl

@[simp, grind =] theorem etaleToBddDistLat_map (H : Type u) [HeytingAlgebra H]
    {A B : EtaleHeytingAlg H} (f : A ⟶ B) :
    (etaleToBddDistLat H).map f = HeytAlg.toBddDistLat.map f.right := rfl

private noncomputable def overPriestleyEquivUnderBddDistLatOp (H : Type u) [HeytingAlgebra H] :
    Over (EsakiaCat.toPriestleyCat.obj (EsakiaCat.of (HeytingSpectrum H))) ≌
      (Under (BddDistLat.of H))ᵒᵖ :=
  let X_H : EsakiaCat.{u} := EsakiaCat.of (HeytingSpectrum H)
  let e1 := Over.postEquiv (EsakiaCat.toPriestleyCat.obj X_H) BddDistLat.priestleyDuality.symm
  let b : BddDistLat.priestleyDuality.symm.functor.obj (EsakiaCat.toPriestleyCat.obj X_H) ≅
      Opposite.op (BddDistLat.of H) :=
    eqToIso (by rw [Equivalence.symm_functor, BddDistLat.priestleyDuality_inverse]; rfl) ≪≫
      EsakiaCat.toPriestleyCatCompToBddDistLatIso.app X_H ≪≫
      (BddDistLat.Iso.mk (HeytingSpectrum.clopenUpperSetEquiv H)).op
  (e1.trans (Over.mapIso b)).trans (Over.opEquivOpUnder (BddDistLat.of H))

private lemma esakiaLocalHomeoDual_under_right (H : Type u) [HeytingAlgebra H] [Finite H]
    (A : EsakiaLocalHomeoOver (EsakiaCat.of (HeytingSpectrum H))) :
    ((etaleToUnderBddDistLat H).op.obj
        ((esakiaLocalHomeoDualEquivEtaleHeytingAlg H).rightOp.functor.obj A)).unop.right =
      BddDistLat.of (ClopenUpperSet A.dom) := by
  have : Finite (EsakiaCat.of (HeytingSpectrum H)) :=
    (heytingAlgebra_finite_iff_heytingSpectrum_finite H).mp ‹_›
  have : Finite (ClopenUpperSet (HeytingSpectrum H)) :=
    (esakiaSpace_finite_iff_clopenUpperSet_finite (EsakiaCat.of (HeytingSpectrum H))).mp ‹_›
  dsimp only [Functor.op_obj, etaleToUnderBddDistLat_obj_right, Equivalence.rightOp, Equivalence.op,
    opOpEquivalence, esakiaLocalHomeoDualEquivEtaleHeytingAlg,
    esakiaLocalHomeoDualEquivEtaleHeytingAlgOfEsakia, Equivalence.trans_functor, Functor.comp_obj,
    Equivalence.symm_functor]
  rw [EtaleHeytingAlg.congrBase_functor, EtaleHeytingAlg.congrBaseFunctor_obj_alg,
    etaleEquivAxiomAlg_inverse, axiomToEtaleFunctor_obj_alg,
    esakiaLocalHomeoDualEquivAxiomAlg_functor, esakiaLocalHomeoToAxiomAlg_obj_alg]; rfl

private lemma overPriestley_under_right (H : Type u) [HeytingAlgebra H]
    (A : EsakiaLocalHomeoOver (EsakiaCat.of (HeytingSpectrum H))) :
    ((overPriestleyEquivUnderBddDistLatOp H).functor.obj
        ((esakiaLocalHomeoToOverPriestley (EsakiaCat.of (HeytingSpectrum H))).obj A)).unop.right =
      BddDistLat.of (ClopenUpperSet A.dom) := by
  dsimp only [overPriestleyEquivUnderBddDistLatOp, Equivalence.trans_functor, Functor.comp_obj,
    Over.opEquivOpUnder_functor_obj, Over.mapIso_functor, Over.postEquiv_functor, Over.post_obj,
    Over.map_obj_left, Under.mk_right, esakiaLocalHomeoToOverPriestley_obj_left]
  change (BddDistLat.priestleyDuality.symm.functor.obj (EsakiaCat.toPriestleyCat.obj A.dom)).unop =
    _
  rw [Equivalence.symm_functor, BddDistLat.priestleyDuality_inverse,
    Order.PriestleyCat.toBddDistLat_obj]; rfl

private lemma under_hom_heq (H : Type u) [HeytingAlgebra H] [Finite H]
    (A : EsakiaLocalHomeoOver (EsakiaCat.of (HeytingSpectrum H))) :
    HEq
      ((overPriestleyEquivUnderBddDistLatOp H).functor.obj
          ((esakiaLocalHomeoToOverPriestley (EsakiaCat.of (HeytingSpectrum H))).obj A)).unop.hom
      ((etaleToUnderBddDistLat H).op.obj
          ((esakiaLocalHomeoDualEquivEtaleHeytingAlg H).rightOp.functor.obj A)).unop.hom := by
  have : Finite (EsakiaCat.of (HeytingSpectrum H)) :=
    (heytingAlgebra_finite_iff_heytingSpectrum_finite H).mp ‹_›
  have : Finite (ClopenUpperSet (HeytingSpectrum H)) :=
    (esakiaSpace_finite_iff_clopenUpperSet_finite (EsakiaCat.of (HeytingSpectrum H))).mp ‹_›
  let m := (BddDistLat.Iso.mk (α := BddDistLat.of H)
    (β := BddDistLat.of (ClopenUpperSet (HeytingSpectrum H)))
    (HeytingSpectrum.clopenUpperSetEquiv H)).hom
  let c := BddDistLat.ofHom (ClopenUpperSet.comap A.hom.hom.toContinuousOrderHom)
  have hl : HEq ((etaleToUnderBddDistLat H).op.obj
      ((esakiaLocalHomeoDualEquivEtaleHeytingAlg H).rightOp.functor.obj A)).unop.hom (m ≫ c) := by
    have h1 : HEq ((etaleToUnderBddDistLat H).op.obj
        ((esakiaLocalHomeoDualEquivEtaleHeytingAlg H).rightOp.functor.obj A)).unop.hom
        (HeytAlg.toBddDistLat.map (HeytAlg.ofHom (orderIsoToHeytingHom
          (HeytingSpectrum.clopenUpperSetEquiv H).symm.symm) ≫
          HeytAlg.ofHom A.hom.hom.comapHeytingHom)) := by
      dsimp only [Functor.op_obj, etaleToUnderBddDistLat_obj_hom, Equivalence.rightOp,
        Equivalence.op, opOpEquivalence, esakiaLocalHomeoDualEquivEtaleHeytingAlg,
        esakiaLocalHomeoDualEquivEtaleHeytingAlgOfEsakia, Equivalence.trans_functor,
        Functor.comp_obj, Equivalence.symm_functor, Opposite.unop_op]
      rw [EtaleHeytingAlg.congrBase_functor, EtaleHeytingAlg.congrBaseFunctor_obj_hom,
        etaleEquivAxiomAlg_inverse, axiomToEtaleFunctor_obj_hom,
        esakiaLocalHomeoDualEquivAxiomAlg_functor, esakiaLocalHomeoToAxiomAlg_obj_hom]; rfl
    refine h1.trans (heq_of_eq (BddDistLat.ext fun (x : H) ↦ ?_))
    change A.hom.hom.comapHeytingHom (orderIsoToHeytingHom
      (HeytingSpectrum.clopenUpperSetEquiv H).symm.symm x) =
      ClopenUpperSet.comap A.hom.hom.toContinuousOrderHom
        ((HeytingSpectrum.clopenUpperSetEquiv H) x)
    rw [orderIsoToHeytingHom_apply]; rfl
  have hr : HEq ((overPriestleyEquivUnderBddDistLatOp H).functor.obj
      ((esakiaLocalHomeoToOverPriestley (EsakiaCat.of (HeytingSpectrum H))).obj A)).unop.hom
      (m ≫ c) := by
    dsimp only [overPriestleyEquivUnderBddDistLatOp, Equivalence.trans_functor, Functor.comp_obj]
    rw [Over.opEquivOpUnder_functor_obj, Over.mapIso_functor, Over.postEquiv_functor]
    simp only [Under.mk_hom, Over.map_obj_hom, Over.post_obj, Over.mk_hom,
      esakiaLocalHomeoToOverPriestley_obj_hom, Iso.trans_hom, Iso.op_hom, unop_comp, eqToIso.hom,
      eqToHom_unop, Quiver.Hom.unop_op, Category.assoc]
    let g : BddDistLat.of (ClopenUpperSet (HeytingSpectrum H)) ⟶
        (BddDistLat.priestleyDuality.symm.functor.obj
          (EsakiaCat.toPriestleyCat.obj (EsakiaCat.of (HeytingSpectrum H)))).unop :=
      (EsakiaCat.toPriestleyCatCompToBddDistLatIso.app
        (EsakiaCat.of (HeytingSpectrum H))).hom.unop ≫
        eqToHom (by rw [Equivalence.symm_functor, BddDistLat.priestleyDuality_inverse]; rfl)
    have hg : HEq g (𝟙 (BddDistLat.of (ClopenUpperSet (HeytingSpectrum H)))) := by
      dsimp only [g]; rw [Iso.app_hom, EsakiaCat.toPriestleyCatCompToBddDistLatIso_hom_app]
      exact (comp_eqToHom_heq _ _).trans HEq.rfl
    have hm : HEq (BddDistLat.priestleyDuality.symm.functor.map
        (EsakiaCat.toPriestleyCat.map A.hom)).unop c := by
      rw [Equivalence.symm_functor, BddDistLat.priestleyDuality_inverse,
        Order.PriestleyCat.toBddDistLat_map]; rfl
    have hY : (BddDistLat.priestleyDuality.symm.functor.obj
        (EsakiaCat.toPriestleyCat.obj (EsakiaCat.of (HeytingSpectrum H)))).unop =
        BddDistLat.of (ClopenUpperSet (HeytingSpectrum H)) := by
      rw [Equivalence.symm_functor, BddDistLat.priestleyDuality_inverse,
        Order.PriestleyCat.toBddDistLat_obj]; rfl
    have hZ : (BddDistLat.priestleyDuality.symm.functor.obj
        (EsakiaCat.toPriestleyCat.obj A.dom)).unop = BddDistLat.of (ClopenUpperSet A.dom) := by
      rw [Equivalence.symm_functor, BddDistLat.priestleyDuality_inverse,
        Order.PriestleyCat.toBddDistLat_obj]; rfl
    exact (HEq.rfl : HEq (m ≫ g ≫ _) (m ≫ _)).trans <| by
      have aux : ∀ {X Y₁ Y₂ Z₁ Z₂ : BddDistLat.{u}} (hY : Y₁ = Y₂) (hZ : Z₁ = Z₂)
          (f' : X ⟶ Y₂) (g' : Y₂ ⟶ Y₁) (k : Y₁ ⟶ Z₁) (k' : Y₂ ⟶ Z₂), HEq g' (𝟙 Y₂) → HEq k k' →
          HEq (f' ≫ g' ≫ k) (f' ≫ k') := fun hY hZ _ _ _ _ hg' hk' ↦ by
        subst hY hZ; cases eq_of_heq hg'; cases eq_of_heq hk'; simp
      exact aux hY hZ m g _ _ hg hm
  exact hr.trans hl.symm

private noncomputable def esakiaLocalHomeoToOverPriestleyCompApp (H : Type u) [HeytingAlgebra H]
    [Finite H] (A : EsakiaLocalHomeoOver (EsakiaCat.of (HeytingSpectrum H))) :
    ((etaleToUnderBddDistLat H).op.obj
        ((esakiaLocalHomeoDualEquivEtaleHeytingAlg H).rightOp.functor.obj A)) ≅
      ((overPriestleyEquivUnderBddDistLatOp H).functor.obj
        ((esakiaLocalHomeoToOverPriestley (EsakiaCat.of (HeytingSpectrum H))).obj A)) :=
  (Under.isoMk
    (eqToIso ((overPriestley_under_right H A).trans (esakiaLocalHomeoDual_under_right H A).symm))
    (by
      have aux : ∀ {A₁ A₂ : BddDistLat.{u}} (hA : A₁ = A₂) (p₁ : BddDistLat.of H ⟶ A₁)
          (p₂ : BddDistLat.of H ⟶ A₂), HEq p₁ p₂ → p₁ ≫ eqToHom hA = p₂ :=
        fun hA _ _ hp ↦ by subst hA; cases eq_of_heq hp; simp
      exact aux ((overPriestley_under_right H A).trans (esakiaLocalHomeoDual_under_right H A).symm)
        _ _ (under_hom_heq H A))).op

private noncomputable def esakiaLocalHomeoToOverPriestleyCompIso (H : Type u) [HeytingAlgebra H]
    [Finite H] :
    (esakiaLocalHomeoDualEquivEtaleHeytingAlg H).rightOp.functor ⋙
        (etaleToUnderBddDistLat H).op ≅
      esakiaLocalHomeoToOverPriestley (EsakiaCat.of (HeytingSpectrum H)) ⋙
        (overPriestleyEquivUnderBddDistLatOp H).functor :=
  NatIso.ofComponents (esakiaLocalHomeoToOverPriestleyCompApp H) fun {A₁ A₂} f ↦ by
    have : Finite (EsakiaCat.of (HeytingSpectrum H)) :=
      (heytingAlgebra_finite_iff_heytingSpectrum_finite H).mp ‹_›
    have : Finite (ClopenUpperSet (HeytingSpectrum H)) :=
      (esakiaSpace_finite_iff_clopenUpperSet_finite (EsakiaCat.of (HeytingSpectrum H))).mp ‹_›
    apply Quiver.Hom.unop_inj; apply Under.UnderMorphism.ext
    simp only [Functor.comp_map, Functor.op_map, Quiver.Hom.unop_op, unop_comp, Under.comp_right]
    have hcomp : ∀ A : EsakiaLocalHomeoOver (EsakiaCat.of (HeytingSpectrum H)),
        (esakiaLocalHomeoToOverPriestleyCompApp H A).hom.unop.right = eqToHom
          ((overPriestley_under_right H A).trans (esakiaLocalHomeoDual_under_right H A).symm) :=
      fun _ ↦ rfl
    rw [hcomp A₂, hcomp A₁]
    have h1 : HEq ((etaleToUnderBddDistLat H).op.map
        ((esakiaLocalHomeoDualEquivEtaleHeytingAlg H).rightOp.functor.map f)).unop.right
        (BddDistLat.ofHom (ClopenUpperSet.comap f.left.hom.toContinuousOrderHom)) := by
      dsimp only [Functor.op_map, Quiver.Hom.unop_op, etaleToUnderBddDistLat_map_right,
        Equivalence.rightOp, Equivalence.op, opOpEquivalence,
        esakiaLocalHomeoDualEquivEtaleHeytingAlg,
        esakiaLocalHomeoDualEquivEtaleHeytingAlgOfEsakia, Equivalence.trans_functor,
        Functor.comp_map, Equivalence.symm_functor, Quiver.Hom.op_unop]
      rw [EtaleHeytingAlg.congrBase_functor, EtaleHeytingAlg.congrBaseFunctor_map_right,
        etaleEquivAxiomAlg_inverse, axiomToEtaleFunctor_map_right,
        esakiaLocalHomeoDualEquivAxiomAlg_functor, esakiaLocalHomeoToAxiomAlg_map_right]; rfl
    have h2 : HEq ((overPriestleyEquivUnderBddDistLatOp H).functor.map
        ((esakiaLocalHomeoToOverPriestley (EsakiaCat.of (HeytingSpectrum H))).map f)).unop.right
        (BddDistLat.ofHom (ClopenUpperSet.comap f.left.hom.toContinuousOrderHom)) := by
      have hrm : HEq ((overPriestleyEquivUnderBddDistLatOp H).functor.map
          ((esakiaLocalHomeoToOverPriestley (EsakiaCat.of (HeytingSpectrum H))).map f)).unop.right
          (BddDistLat.priestleyDuality.symm.functor.map
            (EsakiaCat.toPriestleyCat.map f.left)).unop := HEq.rfl
      refine hrm.trans ?_
      rw [Equivalence.symm_functor, BddDistLat.priestleyDuality_inverse,
        Order.PriestleyCat.toBddDistLat_map]; rfl
    have aux : ∀ {X₁ X₂ Y₁ Y₂ : BddDistLat.{u}} (hX : X₁ = X₂) (hY : Y₁ = Y₂)
        (g₁ : X₁ ⟶ Y₁) (g₂ : X₂ ⟶ Y₂), HEq g₁ g₂ → eqToHom hX ≫ g₂ = g₁ ≫ eqToHom hY :=
      fun hX hY _ _ hg ↦ by subst hX hY; cases eq_of_heq hg; simp
    exact aux _ _ _ _ (h2.trans h1.symm)

/-- **Corollary 4.12**: For a finite Heyting algebra $H$, the
forgetful functor $\mathbf{\acute{E}t}(H) \to H / \mathbf{BddDistLat}$ preserves all finite
colimits. -/
noncomputable instance instPreservesFiniteColimitsEtaleToUnderBddDistLat (H : Type u)
    [HeytingAlgebra H] [Finite H] :
    Limits.PreservesFiniteColimits (etaleToUnderBddDistLat H) := by
  let X_H : EsakiaCat.{u} := EsakiaCat.of (HeytingSpectrum H)
  have : Finite X_H := (heytingAlgebra_finite_iff_heytingSpectrum_finite H).mp ‹_›
  let e := (esakiaLocalHomeoDualEquivEtaleHeytingAlg H).rightOp
  have : Limits.PreservesFiniteLimits
      (esakiaLocalHomeoToOverPriestley X_H ⋙ (overPriestleyEquivUnderBddDistLatOp H).functor) :=
    Limits.comp_preservesFiniteLimits _ _
  have : Limits.PreservesFiniteLimits (e.functor ⋙ (etaleToUnderBddDistLat H).op) :=
    Limits.preservesFiniteLimits_of_natIso (esakiaLocalHomeoToOverPriestleyCompIso H).symm
  have : Limits.PreservesFiniteLimits (e.inverse ⋙ e.functor ⋙ (etaleToUnderBddDistLat H).op) :=
    Limits.comp_preservesFiniteLimits _ _
  have : Limits.PreservesFiniteLimits (etaleToUnderBddDistLat H).op :=
    Limits.preservesFiniteLimits_of_natIso (e.invFunIdAssoc (etaleToUnderBddDistLat H).op)
  exact Limits.preservesFiniteColimits_of_op (etaleToUnderBddDistLat H)

/-- For a finite Heyting algebra $H$ and any nonempty connected finite diagram $J$, the forgetful
functor $\mathbf{\acute{E}t}(H) \to \mathbf{BddDistLat}$ preserves all $J$-shaped colimits. -/
noncomputable instance instPreservesConnectedFiniteColimitsEtaleToBddDistLat (H : Type u)
    [HeytingAlgebra H] [Finite H] (J : Type) [SmallCategory J] [FinCategory J]
    [IsConnected J] :
    Limits.PreservesColimitsOfShape J (etaleToBddDistLat H) :=
  have : Limits.PreservesColimitsOfShape J (etaleToUnderBddDistLat H) := inferInstance
  have : Limits.PreservesColimitsOfShape J (Under.forget (BddDistLat.of H)) := inferInstance
  Limits.comp_preservesColimitsOfShape (etaleToUnderBddDistLat H) (Under.forget (BddDistLat.of H))

/-- **Corollary 4.10**: For a finite Heyting algebra $H$ and two
étale Heyting $H$-algebras $c_i : H \to A_i$ ($i = 1, 2$), their binary coproduct in
$\mathbf{\acute{E}t}(H)$ forms a pushout square in `BddDistLat`. -/
theorem etaleCoprodIsPushoutInBddDistLat {H : Type u} [HeytingAlgebra H] [Finite H]
    (A₁ A₂ : EtaleHeytingAlg H) :
    IsPushout (HeytAlg.toBddDistLat.map A₁.hom) (HeytAlg.toBddDistLat.map A₂.hom)
      (HeytAlg.toBddDistLat.map (Limits.coprod.inl : A₁ ⟶ A₁ ⨿ A₂).right)
      (HeytAlg.toBddDistLat.map (Limits.coprod.inr : A₂ ⟶ A₁ ⨿ A₂).right) :=
  IsPushout.of_isColimit <| Limits.IsColimit.pushoutCoconeEquivBinaryCofanInverse <|
    Limits.mapIsColimitOfPreservesOfIsColimit (etaleToUnderBddDistLat H)
      (Limits.coprod.inl : A₁ ⟶ A₁ ⨿ A₂) (Limits.coprod.inr : A₂ ⟶ A₁ ⨿ A₂)
      (Limits.coprodIsCoprod A₁ A₂)

/-- **Corollary 4.10 (`\label{pushout-corrolary}`, isomorphism form)**: For a finite Heyting
algebra $H$ and two étale Heyting $H$-algebras $A_1, A_2$, the underlying bounded distributive
lattice of their coproduct $A_1 \amalg A_2$ in $\mathbf{\acute{E}t}(H)$ is isomorphic to the
pushout $A_1 \otimes_H A_2$ in `BddDistLat`. -/
noncomputable def etaleCoprodBddDistLatIsoPushout {H : Type u} [HeytingAlgebra H] [Finite H]
    (A₁ A₂ : EtaleHeytingAlg H) :
    HeytAlg.toBddDistLat.obj (A₁ ⨿ A₂).alg ≅
      Limits.pushout (HeytAlg.toBddDistLat.map A₁.hom) (HeytAlg.toBddDistLat.map A₂.hom) :=
  (etaleCoprodIsPushoutInBddDistLat A₁ A₂).isoPushout

end ColimitsInEtaleHeytingAlg

end Papers.arxiv_2410_23442
