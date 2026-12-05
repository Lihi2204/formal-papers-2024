module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Abbadini, Dirk Hofmann,
   "Barr-coexactness for metric compact Hausdorff spaces", arXiv:2408.07039,
   https://arxiv.org/abs/2408.07039, DOI: https://doi.org/10.70930/tac/9suljz7r. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_07039.Defs
public import PaperLib.CategoryTheory.RegularCategory.ConcreteCategory.TopologicalFunctor
public import PaperLib.CategoryTheory.MorphismProperty.OrthogonalFactorization
public import Mathlib.CategoryTheory.Adjunction.Reflective
public import Mathlib.CategoryTheory.Limits.HasLimits
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.CategoryTheory.Monad.Limits
public import Mathlib.Topology.Category.CompHaus.Limits

/-!
# Categorical Structure of Metric Compact Hausdorff Spaces

This module formalizes the categorical and topological properties of metric compact Hausdorff
spaces from Section 2 of Abbadini–Hofmann (*Barr-coexactness for metric compact Hausdorff
spaces*, arXiv:2408.07039):

* Closed subspaces of `MetCHSep` (`MetCHSep.closedSubspace`).
* Theorem 2.5 (`d:thm:1`): `MetCH.toCompHausFunctor` is a topological functor; `MetCH` is complete
  and cocomplete; `MetCHSep` is reflective in `MetCH` and hence complete and cocomplete; explicit
  limits with the sup-metric, explicit equalizers, and explicit binary coproducts.
* Theorem 2.6 (`d:thm:2`): `(surjective morphisms, embeddings)` is an orthogonal factorization
  system on `MetCHSep`.
* Example 2.2: `[0, ∞]` with `d(u, v) = v - u` as a `MetCHSep` object whose symmetrically induced
  topology has `∞` isolated and is not compact.
* Proposition 2.10 (`d:prop:1`): characterization of when a separated metric symmetrically induces
  a compact Hausdorff topology via continuity into the lower topology (and Euclidean continuity for
  finite-valued metrics).
* Remarks 2.7 (`d:rem:2`) and 2.8 (`d:rem:1`): right adjoints to `PosComp ⥤ MetCHSep` and
  `SymMetCHSep ⥤ MetCHSep`.
-/

public section

namespace Papers.arxiv_2408_07039

open CategoryTheory CategoryTheory.Limits PaperLib.CategoryTheory Topology Set Filter
open scoped ENNReal

universe u

/-! ### Closed subspaces of `MetCHSep` -/

namespace MetCHSep

/-- A closed subset `A` of `X : MetCHSep` equipped with the subspace topology and restricted
metric. -/
@[expose] def closedSubspace (X : MetCHSep.{u}) (A : Set X) (hA : IsClosed A) : MetCHSep.{u} :=
  let _ : CompactSpace A := isCompact_iff_compactSpace.mp hA.isCompact
  { toCompHaus := CompHaus.of A
    dist := fun a b => X.dist a.1 b.1
    dist_self := fun a => X.dist_self a.1
    dist_triangle := fun a b c => X.dist_triangle a.1 b.1 c.1
    continuous_dist :=
      X.continuous_dist.comp (continuous_subtype_val.prodMap continuous_subtype_val)
    separated := fun a b h1 h2 => Subtype.ext (X.separated a.1 b.1 h1 h2) }

/-- The distance on a closed subspace is the restricted distance. -/
@[simp]
theorem closedSubspace_dist (X : MetCHSep.{u}) (A : Set X) (hA : IsClosed A)
    (a b : closedSubspace X A hA) :
    (closedSubspace X A hA).dist a b = X.dist a.1 b.1 := by rfl

/-- The canonical inclusion morphism from a closed subspace `A ⊆ X` into `X`. -/
def closedSubspaceIncl (X : MetCHSep.{u}) (A : Set X) (hA : IsClosed A) :
    closedSubspace X A hA ⟶ X where
  toFun := Subtype.val
  continuous_toFun := continuous_subtype_val
  nonexpansive _ _ := le_rfl

/-- Application of `closedSubspaceIncl`. -/
@[simp]
theorem closedSubspaceIncl_apply (X : MetCHSep.{u}) (A : Set X) (hA : IsClosed A)
    (a : closedSubspace X A hA) :
    closedSubspaceIncl X A hA a = a.1 := by rfl

/-- Every closed subspace inclusion is an embedding in `MetCHSep`. -/
theorem isEmbedding_closedSubspaceIncl (X : MetCHSep.{u}) (A : Set X) (hA : IsClosed A) :
    IsEmbedding (closedSubspaceIncl X A hA) :=
  isEmbedding_of_dist_eq fun _ _ => rfl

/-- Factorization of a morphism `f : Y ⟶ X` landing in a closed subset `A ⊆ X` through
`closedSubspace X A hA`. -/
def closedSubspaceLift {X Y : MetCHSep.{u}} (A : Set X) (hA : IsClosed A) (f : Y ⟶ X)
    (hf : ∀ y : Y, f y ∈ A) : Y ⟶ closedSubspace X A hA where
  toFun y := ⟨f y, hf y⟩
  continuous_toFun := f.continuous.subtype_mk hf
  nonexpansive y₁ y₂ := f.dist_le y₁ y₂

/-- Application of `closedSubspaceLift`. -/
@[simp]
theorem closedSubspaceLift_apply {X Y : MetCHSep.{u}} (A : Set X) (hA : IsClosed A) (f : Y ⟶ X)
    (hf : ∀ y : Y, f y ∈ A) (y : Y) :
    (closedSubspaceLift A hA f hf y).1 = f y := by rfl

/-- Composing `closedSubspaceLift` with `closedSubspaceIncl` recovers `f`. -/
@[simp]
theorem closedSubspaceLift_comp_incl {X Y : MetCHSep.{u}} (A : Set X) (hA : IsClosed A)
    (f : Y ⟶ X) (hf : ∀ y : Y, f y ∈ A) :
    closedSubspaceLift A hA f hf ≫ closedSubspaceIncl X A hA = f :=
  Hom.ext fun _ => rfl

end MetCHSep

/-! ### Theorem 2.5 (`d:thm:1`): Topological functor, reflectivity, limits, and coproducts -/

namespace MetCH

/-- Helper: supremum of a family of upper-continuous Lawvere metrics pulled back along continuous
maps is again a `MetCH` structure on `x`. -/
private noncomputable def supMetricObj {ι : Sort*} {x : CompHaus.{u}} {B : ι → MetCH.{u}}
    (f : ∀ i : ι, x ⟶ (B i).toCompHaus) : MetCH.{u} where
  toCompHaus := x
  dist a b := ⨆ i : ι, (B i).dist (f i a) (f i b)
  dist_self a := le_antisymm (iSup_le fun i => by rw [(B i).dist_self]) bot_le
  dist_triangle a b c :=
    iSup_le fun i => le_trans ((B i).dist_triangle (f i a) (f i b) (f i c))
      (add_le_add (le_iSup (fun j => (B j).dist (f j a) (f j b)) i)
        (le_iSup (fun j => (B j).dist (f j b) (f j c)) i))
  continuous_dist := by
    rw [continuous_toUpper_iff_isClosed_sublevel]
    intro v
    have heq : {p : x × x | (⨆ i : ι, (B i).dist (f i p.1) (f i p.2)) ≤ v} =
        ⋂ i : ι, {p : x × x | (B i).dist (f i p.1) (f i p.2) ≤ v} := by
      ext ⟨a, b⟩
      simp only [mem_ofPred_eq, iSup_le_iff, mem_iInter]
    rw [heq]
    exact isClosed_iInter fun i =>
      ((B i).isClosed_dist_le v).preimage
        ((f i).hom.hom.continuous.prodMap (f i).hom.hom.continuous)

/-- Theorem 2.5 (`d:thm:1`, first part): the forgetful functor `MetCH ⥤ CompHaus` is a
topological functor. -/
theorem toCompHausFunctor_isTopologicalFunctor :
    IsTopologicalFunctor MetCH.toCompHausFunctor.{u} where
  toFaithful := inferInstance
  exists_unique_initialSourceLift := by
    intro ι x B f
    constructor
    · let A₀ : MetCH.{u} := supMetricObj f
      let a : ∀ i : ι, A₀ ⟶ B i := fun i =>
        { toFun := f i
          continuous_toFun := (f i).hom.hom.continuous
          nonexpansive := fun p q => le_iSup (fun j => (B j).dist (f j p) (f j q)) i }
      have he : toCompHausFunctor.obj A₀ = x := rfl
      refine ⟨A₀, he, a, ?_⟩
      rw [isInitialSourceLift_iff, isSourceLifting_iff]
      refine ⟨fun i => ?_, fun C g => ?_⟩
      · exact ConcreteCategory.hom_ext _ _ fun _ => rfl
      · constructor
        · rintro ⟨h, hh⟩ i
          exact ⟨h ≫ a i, by rw [Functor.map_comp, hh]⟩
        · intro hw
          have hne : ∀ p q : C, A₀.dist (g p) (g q) ≤ C.dist p q := by
            intro p q
            refine iSup_le fun i => ?_
            obtain ⟨w, hwi⟩ := hw i
            have hwp : w p = f i (g p) := ConcreteCategory.congr_hom hwi p
            have hwq : w q = f i (g q) := ConcreteCategory.congr_hom hwi q
            change (B i).dist (f i (g p)) (f i (g q)) ≤ C.dist p q
            rw [← hwp, ← hwq]
            exact w.dist_le p q
          exact ⟨⟨g, g.hom.hom.continuous, hne⟩, ConcreteCategory.hom_ext _ _ fun _ => rfl⟩
    · intro A₁ A₂ e₁ e₂ a₁ a₂ h₁ h₂
      obtain ⟨X₁, d₁, hs₁, ht₁, hc₁⟩ := A₁
      obtain ⟨X₂, d₂, hs₂, ht₂, hc₂⟩ := A₂
      change X₁ = x at e₁
      change X₂ = x at e₂
      subst e₁
      cases e₂
      let φ := IsInitialSourceLift.isoOfIsInitialSourceLift h₁ h₂
      have hhom : toCompHausFunctor.map φ.hom = 𝟙 X₁ :=
        (IsInitialSourceLift.map_isoOfIsInitialSourceLift_hom h₁ h₂).trans (eqToHom_refl _ _)
      have hinv : toCompHausFunctor.map φ.inv = 𝟙 X₁ :=
        (IsInitialSourceLift.map_isoOfIsInitialSourceLift_inv h₁ h₂).trans (eqToHom_refl _ _)
      have hhom_id : ∀ p : X₁, φ.hom p = p := fun p => ConcreteCategory.congr_hom hhom p
      have hinv_id : ∀ p : X₁, φ.inv p = p := fun p => ConcreteCategory.congr_hom hinv p
      have hd : d₁ = d₂ := by
        funext p q
        refine le_antisymm ?_ ?_
        · have h := φ.inv.dist_le p q
          simpa [hinv_id p, hinv_id q] using h
        · have h := φ.hom.dist_le p q
          simpa [hhom_id p, hhom_id q] using h
      subst hd
      rfl

/-- Theorem 2.5 (`d:thm:1`): `MetCH` is complete. -/
instance hasLimits : HasLimits MetCH.{u} :=
  have := MetCH.toCompHausFunctor_isTopologicalFunctor.{u}
  IsTopologicalFunctor.hasLimitsOfSize MetCH.toCompHausFunctor.{u}

/-- Theorem 2.5 (`d:thm:1`): `MetCH` is cocomplete. -/
instance hasColimits : HasColimits MetCH.{u} :=
  have := MetCH.toCompHausFunctor_isTopologicalFunctor.{u}
  IsTopologicalFunctor.hasColimitsOfSize MetCH.toCompHausFunctor.{u}

end MetCH

namespace MetCHSep

/-- The separation-reflection functor `MetCH ⥤ MetCHSep` (Theorem 2.5, `d:thm:1`). -/
def reflector : MetCH.{u} ⥤ MetCHSep.{u} where
  obj X := X.sepQuot
  map {X Y} f := MetCH.sepQuotLift (f ≫ Y.sepQuotProj)
  map_id X := by
    refine (MetCH.sepQuotLift_unique (𝟙 X ≫ X.sepQuotProj) (𝟙 X.sepQuot) fun x => ?_).symm
    rfl
  map_comp {X Y Z} f g := by
    refine (MetCH.sepQuotLift_unique ((f ≫ g) ≫ Z.sepQuotProj)
      (MetCH.sepQuotLift (f ≫ Y.sepQuotProj) ≫ MetCH.sepQuotLift (g ≫ Z.sepQuotProj))
      fun x => ?_).symm
    simp only [comp_apply, MetCH.sepQuotLift_proj, MetCH.comp_apply]

/-- Object action of `MetCHSep.reflector`. -/
@[simp]
theorem reflector_obj (X : MetCH.{u}) : reflector.obj X = X.sepQuot := by rfl

/-- The reflection adjunction `MetCHSep.reflector ⊣ MetCHSep.toMetCHFunctor` (Theorem 2.5). -/
def reflectorAdjunction : reflector.{u} ⊣ toMetCHFunctor.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X Y =>
        { toFun := fun g => X.sepQuotProj ≫ toMetCHFunctor.map g
          invFun := fun f => MetCH.sepQuotLift f
          left_inv := fun g => (MetCH.sepQuotLift_unique _ g fun _ => rfl).symm
          right_inv := fun f => MetCH.Hom.ext fun x => by
            change MetCH.sepQuotLift f (X.sepQuotProj x) = f x
            exact MetCH.sepQuotLift_proj f x }
      homEquiv_naturality_left_symm := fun {X' X Y} f g => by
        refine Hom.ext fun q => ?_
        obtain ⟨x, rfl⟩ := X'.sepQuotProj_surjective q
        let g' : X ⟶ Y.toMetCH := g
        change MetCH.sepQuotLift (f ≫ g') (X'.sepQuotProj x) =
          MetCH.sepQuotLift g' (MetCH.sepQuotLift (f ≫ X.sepQuotProj) (X'.sepQuotProj x))
        rw [MetCH.sepQuotLift_proj, MetCH.sepQuotLift_proj, MetCH.comp_apply,
          MetCH.comp_apply, MetCH.sepQuotLift_proj]
      homEquiv_naturality_right := fun {X Y Y'} f g => MetCH.Hom.ext fun _ => rfl }

/-- Theorem 2.5 (`d:thm:1`): `MetCHSep` is a reflective full subcategory of `MetCH`. -/
instance reflective : Reflective toMetCHFunctor.{u} where
  L := reflector.{u}
  adj := reflectorAdjunction.{u}

/-- Theorem 2.5 (`d:thm:1`): `MetCHSep` is complete. -/
instance hasLimits : HasLimits MetCHSep.{u} :=
  hasLimits_of_reflective toMetCHFunctor.{u}

/-- Theorem 2.5 (`d:thm:1`): `MetCHSep` is cocomplete. -/
instance hasColimits : HasColimits MetCHSep.{u} :=
  hasColimits_of_reflective toMetCHFunctor.{u}

/-! #### Explicit limits in `MetCHSep` with the sup-metric (Theorem 2.5 (1)) -/

/-- Helper: two points of a `CompHaus.limitCone` with equal projections are equal. -/
private theorem compHaus_limitCone_pt_ext {J : Type u} [SmallCategory J] (F : J ⥤ CompHaus.{u})
    {x y : (CompHaus.limitCone F).pt}
    (h : ∀ i : J, (CompHaus.limitCone F).π.app i x = (CompHaus.limitCone F).π.app i y) :
    x = y :=
  Subtype.ext (funext fun i => h i)

/-- The limit object of a diagram `D : J ⥤ MetCHSep` on the `CompHaus` limit equipped with the
sup-metric (Theorem 2.5 (1)). -/
private noncomputable def limitObj {J : Type u} [SmallCategory J] (D : J ⥤ MetCHSep.{u}) :
    MetCHSep.{u} :=
  let cCH := CompHaus.limitCone (D ⋙ toCompHausFunctor)
  { toCompHaus := cCH.pt
    dist := fun x y => ⨆ i : J, (D.obj i).dist (cCH.π.app i x) (cCH.π.app i y)
    dist_self := fun x =>
      le_antisymm (iSup_le fun i => le_of_eq ((D.obj i).dist_self (cCH.π.app i x))) bot_le
    dist_triangle := fun x y z =>
      iSup_le fun i => le_trans ((D.obj i).dist_triangle (cCH.π.app i x) (cCH.π.app i y)
          (cCH.π.app i z))
        (add_le_add (le_iSup (fun j => (D.obj j).dist (cCH.π.app j x) (cCH.π.app j y)) i)
          (le_iSup (fun j => (D.obj j).dist (cCH.π.app j y) (cCH.π.app j z)) i))
    continuous_dist := by
      rw [continuous_toUpper_iff_isClosed_sublevel]
      intro v
      have heq : {p : cCH.pt × cCH.pt |
          (⨆ i : J, (D.obj i).dist (cCH.π.app i p.1) (cCH.π.app i p.2)) ≤ v} =
          ⋂ i : J, {p : cCH.pt × cCH.pt |
            (D.obj i).dist (cCH.π.app i p.1) (cCH.π.app i p.2) ≤ v} := by
        ext ⟨a, b⟩
        simp only [mem_ofPred_eq, iSup_le_iff, mem_iInter]
      rw [heq]
      exact isClosed_iInter fun i =>
        ((D.obj i).isClosed_dist_le v).preimage
          ((cCH.π.app i).hom.hom.continuous.prodMap (cCH.π.app i).hom.hom.continuous)
    separated := fun x y hxy hyx =>
      compHaus_limitCone_pt_ext (D ⋙ toCompHausFunctor) fun i => by
        have h1 : (D.obj i).dist (cCH.π.app i x) (cCH.π.app i y) = 0 :=
          le_antisymm (le_trans (le_iSup (fun j => (D.obj j).dist (cCH.π.app j x)
            (cCH.π.app j y)) i) (le_of_eq hxy)) bot_le
        have h2 : (D.obj i).dist (cCH.π.app i y) (cCH.π.app i x) = 0 :=
          le_antisymm (le_trans (le_iSup (fun j => (D.obj j).dist (cCH.π.app j y)
            (cCH.π.app j x)) i) (le_of_eq hyx)) bot_le
        exact (D.obj i).separated _ _ h1 h2 }

/-- Theorem 2.5 (1) (`d:thm:1`): explicit limit cone in `MetCHSep` on the `CompHaus` limit
equipped with the sup-metric. -/
noncomputable def limitCone {J : Type u} [SmallCategory J] (D : J ⥤ MetCHSep.{u}) : Cone D where
  pt := limitObj D
  π :=
    { app := fun i =>
        { toFun := (CompHaus.limitCone (D ⋙ toCompHausFunctor)).π.app i
          continuous_toFun :=
            ((CompHaus.limitCone (D ⋙ toCompHausFunctor)).π.app i).hom.hom.continuous
          nonexpansive := fun x y =>
            le_iSup (fun j => (D.obj j).dist
              ((CompHaus.limitCone (D ⋙ toCompHausFunctor)).π.app j x)
              ((CompHaus.limitCone (D ⋙ toCompHausFunctor)).π.app j y)) i }
      naturality := fun {i j} f => Hom.ext fun x => by
        have hnat := (CompHaus.limitCone (D ⋙ toCompHausFunctor)).π.naturality f
        have hx := ConcreteCategory.congr_hom hnat x
        simp only [Functor.const_obj_obj, Functor.comp_obj, Functor.const_obj_map,
          Functor.comp_map, Category.id_comp] at hx
        exact hx }

/-- Theorem 2.5 (1): the metric on `MetCHSep.limitCone D` is the sup-metric. -/
theorem limitCone_dist {J : Type u} [SmallCategory J] (D : J ⥤ MetCHSep.{u})
    (x y : (limitCone D).pt) :
    (limitCone D).pt.dist x y =
      ⨆ i : J, (D.obj i).dist ((limitCone D).π.app i x) ((limitCone D).π.app i y) := by rfl

/-- Theorem 2.5 (1): `MetCHSep.limitCone D` is a limit cone in `MetCHSep`. -/
noncomputable def limitConeIsLimit {J : Type u} [SmallCategory J] (D : J ⥤ MetCHSep.{u}) :
    IsLimit (limitCone D) where
  lift s :=
    let sCH := toCompHausFunctor.mapCone s
    let lCH := (CompHaus.limitConeIsLimit (D ⋙ toCompHausFunctor)).lift sCH
    { toFun := lCH
      continuous_toFun := lCH.hom.hom.continuous
      nonexpansive := fun a b => by
        refine iSup_le fun i => ?_
        have hfac := (CompHaus.limitConeIsLimit (D ⋙ toCompHausFunctor)).fac sCH i
        have ha : (CompHaus.limitCone (D ⋙ toCompHausFunctor)).π.app i (lCH a) = s.π.app i a :=
          ConcreteCategory.congr_hom hfac a
        have hb : (CompHaus.limitCone (D ⋙ toCompHausFunctor)).π.app i (lCH b) = s.π.app i b :=
          ConcreteCategory.congr_hom hfac b
        rw [ha, hb]
        exact (s.π.app i).dist_le a b }
  fac s i := Hom.ext fun a => by
    have hfac := (CompHaus.limitConeIsLimit (D ⋙ toCompHausFunctor)).fac
      (toCompHausFunctor.mapCone s) i
    exact ConcreteCategory.congr_hom hfac a
  uniq s m hm := Hom.ext fun a => by
    have huniq := (CompHaus.limitConeIsLimit (D ⋙ toCompHausFunctor)).uniq
      (toCompHausFunctor.mapCone s) (toCompHausFunctor.map m) fun i =>
        ConcreteCategory.hom_ext _ _ fun x =>
          congrArg (fun k : s.pt ⟶ D.obj i => k x) (hm i)
    exact ConcreteCategory.congr_hom huniq a

/-! #### Explicit equalizers in `MetCHSep` -/

/-- The explicit equalizer subspace `{x : X | f x = g x}` of two parallel morphisms in
`MetCHSep`. -/
@[expose] def equalizerSubspace {X Y : MetCHSep.{u}} (f g : X ⟶ Y) : MetCHSep.{u} :=
  X.closedSubspace {x : X | f x = g x} (isClosed_eq f.continuous g.continuous)

/-- The canonical inclusion `equalizerSubspace f g ⟶ X`. -/
def equalizerSubspaceIncl {X Y : MetCHSep.{u}} (f g : X ⟶ Y) :
    equalizerSubspace f g ⟶ X :=
  X.closedSubspaceIncl {x : X | f x = g x} (isClosed_eq f.continuous g.continuous)

/-- Application of `equalizerSubspaceIncl`. -/
@[simp]
theorem equalizerSubspaceIncl_apply {X Y : MetCHSep.{u}} (f g : X ⟶ Y)
    (a : equalizerSubspace f g) :
    equalizerSubspaceIncl f g a = a.1 := by rfl

/-- `equalizerSubspaceIncl f g` equalizes `f` and `g`. -/
theorem equalizerSubspace_condition {X Y : MetCHSep.{u}} (f g : X ⟶ Y) :
    equalizerSubspaceIncl f g ≫ f = equalizerSubspaceIncl f g ≫ g :=
  Hom.ext fun a => a.2

/-- The equalizer fork for `f, g : X ⟶ Y` given by `equalizerSubspace f g`. -/
def equalizerSubspaceFork {X Y : MetCHSep.{u}} (f g : X ⟶ Y) : Fork f g :=
  Fork.ofι (equalizerSubspaceIncl f g) (equalizerSubspace_condition f g)

/-- `equalizerSubspaceFork f g` is a limit fork (equalizer) in `MetCHSep`. -/
def equalizerSubspaceIsLimit {X Y : MetCHSep.{u}} (f g : X ⟶ Y) :
    IsLimit (equalizerSubspaceFork f g) :=
  Fork.IsLimit.mk (equalizerSubspaceFork f g)
    (fun s => X.closedSubspaceLift {x : X | f x = g x} (isClosed_eq f.continuous g.continuous)
      s.ι (fun z => by
        have h := congrArg (fun k : s.pt ⟶ Y => k z) s.condition
        simpa using h))
    (fun s => X.closedSubspaceLift_comp_incl _ _ _ _)
    (fun s m hm => Hom.ext fun z => Subtype.ext (by
      have h := congrArg (fun k : s.pt ⟶ X => k z) hm
      exact h))

/-! #### Explicit binary coproducts in `MetCHSep` (Theorem 2.5 (2)) -/

/-- The coproduct metric on `X₁ ⊕ X₂` (Theorem 2.5 (2), `d:thm:1`). -/
@[expose] def coprodDist (X₁ X₂ : MetCHSep.{u}) : (X₁ ⊕ X₂) → (X₁ ⊕ X₂) → ℝ≥0∞
  | Sum.inl x, Sum.inl y => X₁.dist x y
  | Sum.inr x, Sum.inr y => X₂.dist x y
  | Sum.inl _, Sum.inr _ => ⊤
  | Sum.inr _, Sum.inl _ => ⊤

/-- The explicit binary coproduct object `X₁ ⊕ X₂` in `MetCHSep` (Theorem 2.5 (2)). -/
@[expose] def coprodObj (X₁ X₂ : MetCHSep.{u}) : MetCHSep.{u} where
  toCompHaus := CompHaus.of (X₁ ⊕ X₂)
  dist := coprodDist X₁ X₂
  dist_self
    | Sum.inl x => X₁.dist_self x
    | Sum.inr x => X₂.dist_self x
  dist_triangle
    | Sum.inl x, Sum.inl y, Sum.inl z => X₁.dist_triangle x y z
    | Sum.inr x, Sum.inr y, Sum.inr z => X₂.dist_triangle x y z
    | Sum.inl _, Sum.inr _, _ => by simp [coprodDist]
    | Sum.inr _, Sum.inl _, _ => by simp [coprodDist]
    | Sum.inl _, Sum.inl _, Sum.inr _ => by simp [coprodDist]
    | Sum.inr _, Sum.inr _, Sum.inl _ => by simp [coprodDist]
  continuous_dist := by
    rw [continuous_toUpper_iff_isClosed_sublevel]
    intro v
    by_cases hv : v = ⊤
    · subst hv
      simp
    · have h1 : IsClosed ((Prod.map Sum.inl Sum.inl : X₁ × X₁ → (X₁ ⊕ X₂) × (X₁ ⊕ X₂)) ''
          {p : X₁ × X₁ | X₁.dist p.1 p.2 ≤ v}) :=
        ((X₁.isClosed_dist_le v).isCompact.image
          (continuous_inl.prodMap continuous_inl)).isClosed
      have h2 : IsClosed ((Prod.map Sum.inr Sum.inr : X₂ × X₂ → (X₁ ⊕ X₂) × (X₁ ⊕ X₂)) ''
          {p : X₂ × X₂ | X₂.dist p.1 p.2 ≤ v}) :=
        ((X₂.isClosed_dist_le v).isCompact.image
          (continuous_inr.prodMap continuous_inr)).isClosed
      have heq : {p : (X₁ ⊕ X₂) × (X₁ ⊕ X₂) | coprodDist X₁ X₂ p.1 p.2 ≤ v} =
          (Prod.map Sum.inl Sum.inl '' {p : X₁ × X₁ | X₁.dist p.1 p.2 ≤ v}) ∪
          (Prod.map Sum.inr Sum.inr '' {p : X₂ × X₂ | X₂.dist p.1 p.2 ≤ v}) := by
        ext ⟨z₁, z₂⟩
        cases z₁ <;> cases z₂ <;> simp [coprodDist, hv]
      rw [heq]
      exact h1.union h2
  separated
    | Sum.inl x, Sum.inl y, h1, h2 => congrArg Sum.inl (X₁.separated x y h1 h2)
    | Sum.inr x, Sum.inr y, h1, h2 => congrArg Sum.inr (X₂.separated x y h1 h2)
    | Sum.inl _, Sum.inr _, h1, _ => absurd h1 ENNReal.top_ne_zero
    | Sum.inr _, Sum.inl _, h1, _ => absurd h1 ENNReal.top_ne_zero

/-- Distance on `coprodObj X₁ X₂` between two `Sum.inl` points. -/
@[simp]
theorem coprodObj_dist_inl_inl (X₁ X₂ : MetCHSep.{u}) (x y : X₁) :
    (coprodObj X₁ X₂).dist (Sum.inl x) (Sum.inl y) = X₁.dist x y := by rfl

/-- Distance on `coprodObj X₁ X₂` between two `Sum.inr` points. -/
@[simp]
theorem coprodObj_dist_inr_inr (X₁ X₂ : MetCHSep.{u}) (x y : X₂) :
    (coprodObj X₁ X₂).dist (Sum.inr x) (Sum.inr y) = X₂.dist x y := by rfl

/-- Distance on `coprodObj X₁ X₂` from `Sum.inl` to `Sum.inr` is `⊤`. -/
@[simp]
theorem coprodObj_dist_inl_inr (X₁ X₂ : MetCHSep.{u}) (x : X₁) (y : X₂) :
    (coprodObj X₁ X₂).dist (Sum.inl x) (Sum.inr y) = ⊤ := by rfl

/-- Distance on `coprodObj X₁ X₂` from `Sum.inr` to `Sum.inl` is `⊤`. -/
@[simp]
theorem coprodObj_dist_inr_inl (X₁ X₂ : MetCHSep.{u}) (x : X₂) (y : X₁) :
    (coprodObj X₁ X₂).dist (Sum.inr x) (Sum.inl y) = ⊤ := by rfl

/-- The left coproduct injection `X₁ ⟶ coprodObj X₁ X₂`. -/
def coprodInl (X₁ X₂ : MetCHSep.{u}) : X₁ ⟶ coprodObj X₁ X₂ where
  toFun := Sum.inl
  continuous_toFun := continuous_inl
  nonexpansive _ _ := le_rfl

/-- The right coproduct injection `X₂ ⟶ coprodObj X₁ X₂`. -/
def coprodInr (X₁ X₂ : MetCHSep.{u}) : X₂ ⟶ coprodObj X₁ X₂ where
  toFun := Sum.inr
  continuous_toFun := continuous_inr
  nonexpansive _ _ := le_rfl

/-- Application of `coprodInl`. -/
@[simp]
theorem coprodInl_apply (X₁ X₂ : MetCHSep.{u}) (x : X₁) :
    coprodInl X₁ X₂ x = Sum.inl x := by rfl

/-- Application of `coprodInr`. -/
@[simp]
theorem coprodInr_apply (X₁ X₂ : MetCHSep.{u}) (x : X₂) :
    coprodInr X₁ X₂ x = Sum.inr x := by rfl

/-- The copairing morphism `coprodObj X₁ X₂ ⟶ Y` induced by `f₁ : X₁ ⟶ Y` and `f₂ : X₂ ⟶ Y`. -/
def coprodDesc {X₁ X₂ Y : MetCHSep.{u}} (f₁ : X₁ ⟶ Y) (f₂ : X₂ ⟶ Y) :
    coprodObj X₁ X₂ ⟶ Y where
  toFun := Sum.elim f₁ f₂
  continuous_toFun := f₁.continuous.sumElim f₂.continuous
  nonexpansive
    | Sum.inl x, Sum.inl y => f₁.dist_le x y
    | Sum.inr x, Sum.inr y => f₂.dist_le x y
    | Sum.inl _, Sum.inr _ => le_top
    | Sum.inr _, Sum.inl _ => le_top

/-- Application of `coprodDesc` on `Sum.inl`. -/
@[simp]
theorem coprodDesc_apply_inl {X₁ X₂ Y : MetCHSep.{u}} (f₁ : X₁ ⟶ Y) (f₂ : X₂ ⟶ Y) (x : X₁) :
    coprodDesc f₁ f₂ (Sum.inl x) = f₁ x := by rfl

/-- Application of `coprodDesc` on `Sum.inr`. -/
@[simp]
theorem coprodDesc_apply_inr {X₁ X₂ Y : MetCHSep.{u}} (f₁ : X₁ ⟶ Y) (f₂ : X₂ ⟶ Y) (x : X₂) :
    coprodDesc f₁ f₂ (Sum.inr x) = f₂ x := by rfl

/-- Composing `coprodInl` with `coprodDesc` recovers `f₁`. -/
@[simp]
theorem coprodDesc_inl {X₁ X₂ Y : MetCHSep.{u}} (f₁ : X₁ ⟶ Y) (f₂ : X₂ ⟶ Y) :
    coprodInl X₁ X₂ ≫ coprodDesc f₁ f₂ = f₁ :=
  Hom.ext fun _ => rfl

/-- Composing `coprodInr` with `coprodDesc` recovers `f₂`. -/
@[simp]
theorem coprodDesc_inr {X₁ X₂ Y : MetCHSep.{u}} (f₁ : X₁ ⟶ Y) (f₂ : X₂ ⟶ Y) :
    coprodInr X₁ X₂ ≫ coprodDesc f₁ f₂ = f₂ :=
  Hom.ext fun _ => rfl

/-- Theorem 2.5 (2) (`d:thm:1`): `coprodObj X₁ X₂` with `coprodInl` and `coprodInr` is a binary
coproduct in `MetCHSep`. -/
def binaryCofanIsColimit (X₁ X₂ : MetCHSep.{u}) :
    IsColimit (BinaryCofan.mk (coprodInl X₁ X₂) (coprodInr X₁ X₂)) :=
  BinaryCofan.IsColimit.mk _
    (fun {T} f₁ f₂ => coprodDesc f₁ f₂)
    (fun f₁ f₂ => coprodDesc_inl f₁ f₂)
    (fun f₁ f₂ => coprodDesc_inr f₁ f₂)
    (fun {T} f₁ f₂ m hm₁ hm₂ => Hom.ext fun z => by
      cases z with
      | inl x =>
        have h := congrArg (fun k : X₁ ⟶ T => k x) hm₁
        simp only [comp_apply] at h
        rw [coprodDesc_apply_inl]
        exact h
      | inr x =>
        have h := congrArg (fun k : X₂ ⟶ T => k x) hm₂
        simp only [comp_apply] at h
        rw [coprodDesc_apply_inr]
        exact h)

/-! ### Theorem 2.6 (`d:thm:2`): Orthogonal factorization system `(surjections, embeddings)` -/

/-- The image of a morphism `f : X ⟶ Y` as a closed subspace of `Y`. -/
@[expose] def imageSubspace {X Y : MetCHSep.{u}} (f : X ⟶ Y) : MetCHSep.{u} :=
  Y.closedSubspace (Set.range f) (isCompact_range f.continuous).isClosed

/-- The surjective factor `X ⟶ imageSubspace f` of a morphism `f : X ⟶ Y`. -/
def imageProj {X Y : MetCHSep.{u}} (f : X ⟶ Y) : X ⟶ imageSubspace f :=
  Y.closedSubspaceLift (Set.range f) (isCompact_range f.continuous).isClosed f
    (fun x => ⟨x, rfl⟩)

/-- The embedding factor `imageSubspace f ⟶ Y` of a morphism `f : X ⟶ Y`. -/
def imageIncl {X Y : MetCHSep.{u}} (f : X ⟶ Y) : imageSubspace f ⟶ Y :=
  Y.closedSubspaceIncl (Set.range f) (isCompact_range f.continuous).isClosed

/-- `f` factors as `imageProj f ≫ imageIncl f`. -/
@[simp]
theorem imageProj_comp_imageIncl {X Y : MetCHSep.{u}} (f : X ⟶ Y) :
    imageProj f ≫ imageIncl f = f :=
  Hom.ext fun _ => rfl

/-- `imageProj f` is surjective. -/
theorem surjective_imageProj {X Y : MetCHSep.{u}} (f : X ⟶ Y) :
    Function.Surjective (imageProj f) := by
  rintro ⟨_, x, rfl⟩
  exact ⟨x, Subtype.ext rfl⟩

/-- `imageIncl f` is an embedding. -/
theorem isEmbedding_imageIncl {X Y : MetCHSep.{u}} (f : X ⟶ Y) :
    IsEmbedding (imageIncl f) :=
  Y.isEmbedding_closedSubspaceIncl (Set.range f) (isCompact_range f.continuous).isClosed

/-- Diagonal fill-in property: every surjective morphism in `MetCHSep` has the unique left lifting
property against every embedding. -/
theorem hasUniqueLiftingProperty_of_surjective_of_isEmbedding
    {A B X Y : MetCHSep.{u}} (i : A ⟶ B) (p : X ⟶ Y)
    (hi : Function.Surjective i) (hp : IsEmbedding p) :
    HasUniqueLiftingProperty i p := by
  have hp_dist : ∀ x₁ x₂ : X, Y.dist (p x₁) (p x₂) = X.dist x₁ x₂ :=
    isEmbedding_iff_dist_eq.mp hp
  have hp_inj : Function.Injective p := fun x₁ x₂ h =>
    X.separated x₁ x₂
      (by rw [← hp_dist x₁ x₂, h, Y.dist_self])
      (by rw [← hp_dist x₂ x₁, h, Y.dist_self])
  rw [hasUniqueLiftingProperty_iff]
  intro f g hsq
  have hsq_pt : ∀ a : A, p (f a) = g (i a) := fun a => by
    have h := congrArg (fun k : A ⟶ Y => k a) hsq
    simpa using h
  let lFun : B → X := fun b => f (hi b).choose
  have hlp : ∀ b : B, p (lFun b) = g b := fun b => by
    dsimp only [lFun]
    rw [hsq_pt, (hi b).choose_spec]
  have hli : ∀ a : A, lFun (i a) = f a := fun a =>
    hp_inj (by rw [hlp (i a), hsq_pt a])
  have hp_ind : IsInducing p := (p.continuous.isClosedEmbedding hp_inj).isInducing
  have hl_cont : Continuous lFun := by
    rw [hp_ind.continuous_iff]
    have hcomp : (p : X → Y) ∘ lFun = g := funext hlp
    rw [hcomp]
    exact g.continuous
  have hl_ne : ∀ b₁ b₂ : B, X.dist (lFun b₁) (lFun b₂) ≤ B.dist b₁ b₂ := fun b₁ b₂ => by
    rw [← hp_dist (lFun b₁) (lFun b₂), hlp b₁, hlp b₂]
    exact g.dist_le b₁ b₂
  let l : B ⟶ X := ⟨lFun, hl_cont, hl_ne⟩
  refine ⟨l, ⟨Hom.ext hli, Hom.ext hlp⟩, fun l' ⟨_, hl'p⟩ => Hom.ext fun b => hp_inj ?_⟩
  have h1 := congrArg (fun k : B ⟶ Y => k b) hl'p
  simp only [comp_apply] at h1
  rw [h1, ← hlp b]
  rfl

/-- Theorem 2.6 (`d:thm:2`): `(surjective morphisms, embeddings)` is an orthogonal factorization
system in `MetCHSep`. -/
theorem isOrthogonalFactorization_surjective_embedding :
    MorphismProperty.IsOrthogonalFactorization surjectiveMorphism.{u} embeddingMorphism.{u} := by
  have _ : MorphismProperty.HasFactorization surjectiveMorphism.{u} embeddingMorphism.{u} :=
    ⟨fun f => ⟨{ Z := imageSubspace f
                 i := imageProj f
                 p := imageIncl f
                 fac := imageProj_comp_imageIncl f
                 hi := (surjectiveMorphism_iff _).mpr (surjective_imageProj f)
                 hp := (embeddingMorphism_iff _).mpr (isEmbedding_imageIncl f) }⟩⟩
  have _ : surjectiveMorphism.{u}.IsStableUnderComposition :=
    ⟨fun f g hf hg => (surjectiveMorphism_iff (f ≫ g)).mpr
      (((surjectiveMorphism_iff g).mp hg).comp ((surjectiveMorphism_iff f).mp hf))⟩
  have _ : embeddingMorphism.{u}.IsStableUnderComposition :=
    ⟨fun f g hf hg => (embeddingMorphism_iff (f ≫ g)).mpr (isEmbedding_of_dist_eq fun x y => by
      have hf' := isEmbedding_iff_dist_eq.mp ((embeddingMorphism_iff f).mp hf)
      have hg' := isEmbedding_iff_dist_eq.mp ((embeddingMorphism_iff g).mp hg)
      rw [comp_apply, comp_apply, hg', hf'])⟩
  refine MorphismProperty.IsOrthogonalFactorization.of_isomorphisms_le
    surjectiveMorphism.{u} embeddingMorphism.{u} ?_ ?_ ?_
  · intro X Y f hf
    rw [surjectiveMorphism_iff]
    intro y
    refine ⟨(inv f) y, ?_⟩
    have h := congrArg (fun k : Y ⟶ Y => k y) (IsIso.inv_hom_id f)
    simp only [comp_apply, id_apply] at h
    exact h
  · intro X Y f hf
    exact (embeddingMorphism_iff f).mpr ((isIso_iff_isSurjective_and_isEmbedding f).mp hf).2
  · intro A B X Y i p hi hp
    exact hasUniqueLiftingProperty_of_surjective_of_isEmbedding i p
      ((surjectiveMorphism_iff i).mp hi) ((embeddingMorphism_iff p).mp hp)

end MetCHSep

/-! ### Proposition 2.10 (`d:prop:1`) and Example 2.2: Symmetrically induced topology -/

/-- The topology symmetrically induced by a Lawvere metric `d : X → X → ℝ≥0∞` (Section 2):
generated by the right open balls `{x | d x₀ x < u}` and left open balls `{x | d x x₀ < u}`. -/
@[instance_reducible]
def symmInducedTopology {X : Type*} (d : X → X → ℝ≥0∞) : TopologicalSpace X :=
  TopologicalSpace.generateFrom
    ({S : Set X | ∃ (x₀ : X) (u : ℝ≥0∞), S = {x | d x₀ x < u}} ∪
     {S : Set X | ∃ (x₀ : X) (u : ℝ≥0∞), S = {x | d x x₀ < u}})

/-- Every right open ball `{x | d x₀ x < u}` is open in `symmInducedTopology d`. -/
theorem isOpen_rightBall_symmInducedTopology {X : Type*} (d : X → X → ℝ≥0∞)
    (x₀ : X) (u : ℝ≥0∞) :
    @IsOpen X (symmInducedTopology d) {x | d x₀ x < u} :=
  TopologicalSpace.isOpen_generateFrom_of_mem (Or.inl ⟨x₀, u, rfl⟩)

/-- Every left open ball `{x | d x x₀ < u}` is open in `symmInducedTopology d`. -/
theorem isOpen_leftBall_symmInducedTopology {X : Type*} (d : X → X → ℝ≥0∞)
    (x₀ : X) (u : ℝ≥0∞) :
    @IsOpen X (symmInducedTopology d) {x | d x x₀ < u} :=
  TopologicalSpace.isOpen_generateFrom_of_mem (Or.inr ⟨x₀, u, rfl⟩)

/-- Helper: strict addition inequality in `ℝ≥0∞`. -/
private theorem ennreal_add_lt_add_of_lt {a b u₁ u₂ : ℝ≥0∞} (h₁ : a < u₁) (h₂ : b < u₂) :
    a + b < u₁ + u₂ := by
  have ha : a ≠ ⊤ := ne_top_of_lt h₁
  have hb : b ≠ ⊤ := ne_top_of_lt h₂
  by_cases hu : u₁ + u₂ = ⊤
  · rw [hu]
    exact ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr ha, lt_top_iff_ne_top.mpr hb⟩
  · exact ENNReal.add_lt_add h₁ h₂

/-- Helper: given `0 < a` in `ℝ≥0∞`, there exists `r > 0` with `r + r ≤ a`. -/
private theorem exists_pos_add_self_le {a : ℝ≥0∞} (ha : 0 < a) :
    ∃ r : ℝ≥0∞, 0 < r ∧ r + r ≤ a := by
  by_cases htop : a = ⊤
  · refine ⟨1, zero_lt_one, ?_⟩
    rw [htop]
    exact le_top
  · refine ⟨a / 2, ENNReal.div_pos (ne_of_gt ha) (by norm_num), ?_⟩
    rw [ENNReal.add_halves]

/-- The symmetrically induced topology of a separated Lawvere metric is Hausdorff. -/
theorem t2Space_symmInducedTopology {X : Type*} (d : X → X → ℝ≥0∞)
    (hself : ∀ x, d x x = 0)
    (htri : ∀ x y z, d x z ≤ d x y + d y z)
    (hsep : ∀ x y, d x y = 0 → d y x = 0 → x = y) :
    @T2Space X (symmInducedTopology d) := by
  let _ : TopologicalSpace X := symmInducedTopology d
  refine ⟨fun x y hne => ?_⟩
  have hpos : 0 < d x y ∨ 0 < d y x := by
    by_contra h
    push Not at h
    exact hne (hsep x y (le_antisymm h.1 bot_le) (le_antisymm h.2 bot_le))
  rcases hpos with hxy | hyx
  · obtain ⟨r, hr0, hrr⟩ := exists_pos_add_self_le hxy
    refine ⟨{z | d x z < r}, {z | d z y < r},
      isOpen_rightBall_symmInducedTopology d x r,
      isOpen_leftBall_symmInducedTopology d y r,
      by simp [hself x, hr0], by simp [hself y, hr0], ?_⟩
    rw [Set.disjoint_left]
    intro z hxz hzy
    have hlt : d x y < d x y :=
      lt_of_le_of_lt (htri x z y) (lt_of_lt_of_le (ennreal_add_lt_add_of_lt hxz hzy) hrr)
    exact lt_irrefl _ hlt
  · obtain ⟨r, hr0, hrr⟩ := exists_pos_add_self_le hyx
    refine ⟨{z | d z x < r}, {z | d y z < r},
      isOpen_leftBall_symmInducedTopology d x r,
      isOpen_rightBall_symmInducedTopology d y r,
      by simp [hself x, hr0], by simp [hself y, hr0], ?_⟩
    rw [Set.disjoint_left]
    intro z hzx hyz
    have hlt : d y x < d y x :=
      lt_of_le_of_lt (htri y z x) (lt_of_lt_of_le (ennreal_add_lt_add_of_lt hyz hzx) hrr)
    exact lt_irrefl _ hlt

/-- Proposition 2.10 (`d:prop:1`, first part): a separated metric `d` on a compact Hausdorff space
`X` symmetrically induces the topology of `X` if and only if `d : X × X → [0, ∞]` is continuous
with respect to the lower topology on `[0, ∞]`. -/
theorem symmInducedTopology_eq_iff_continuous_withLower
    {X : Type*} [tX : TopologicalSpace X] [CompactSpace X]
    (d : X → X → ℝ≥0∞)
    (hself : ∀ x, d x x = 0)
    (htri : ∀ x y z, d x z ≤ d x y + d y z)
    (hsep : ∀ x y, d x y = 0 → d y x = 0 → x = y) :
    symmInducedTopology d = tX ↔
      Continuous (fun p : X × X => WithLower.toLower (d p.1 p.2)) := by
  constructor
  · intro heq
    rw [continuous_toLower_iff_isOpen_lt]
    intro u
    rw [isOpen_iff_forall_mem_open]
    rintro ⟨x, y⟩ hxy
    have hxy' : d x y < u := hxy
    have hsplit : ∃ u₁ u₂ : ℝ≥0∞, 0 < u₁ ∧ d x y < u₂ ∧ u₁ + u₂ ≤ u := by
      by_cases hu : u = ⊤
      · subst hu
        exact ⟨1, ⊤, zero_lt_one, hxy', le_top⟩
      · obtain ⟨u₂, h1, h2⟩ := exists_between hxy'
        refine ⟨u - u₂, u₂, tsub_pos_of_lt h2, h1, ?_⟩
        rw [tsub_add_cancel_of_le (le_of_lt h2)]
    obtain ⟨u₁, u₂, hu₁, hu₂, hsum⟩ := hsplit
    have hU₁ : IsOpen {a : X | d a x < u₁} := by
      rw [← heq]
      exact isOpen_leftBall_symmInducedTopology d x u₁
    have hU₂ : IsOpen {b : X | d x b < u₂} := by
      rw [← heq]
      exact isOpen_rightBall_symmInducedTopology d x u₂
    refine ⟨{a : X | d a x < u₁} ×ˢ {b : X | d x b < u₂}, ?_, hU₁.prod hU₂,
      ⟨by simpa [hself x] using hu₁, hu₂⟩⟩
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    exact lt_of_le_of_lt (htri a x b) (lt_of_lt_of_le (ennreal_add_lt_add_of_lt ha hb) hsum)
  · intro hcont
    rw [continuous_toLower_iff_isOpen_lt] at hcont
    have hid_cont : @Continuous X X tX (symmInducedTopology d) id := by
      refine (@continuous_generateFrom_iff X X id tX _).mpr ?_
      rintro S (⟨x₀, u, rfl⟩ | ⟨x₀, u, rfl⟩)
      · exact (hcont u).preimage (Continuous.prodMk_right x₀)
      · exact (hcont u).preimage (Continuous.prodMk_left x₀)
    have ht2 : @T2Space X (symmInducedTopology d) :=
      t2Space_symmInducedTopology d hself htri hsep
    let hhomeo : @Homeomorph X X tX (symmInducedTopology d) :=
      @Continuous.homeoOfEquivCompactToT2 X X tX (symmInducedTopology d) _ ht2 (Equiv.refl X)
        hid_cont
    refine TopologicalSpace.ext (funext fun s => propext ?_)
    exact (@Homeomorph.isOpen_preimage X X tX (symmInducedTopology d) hhomeo s).symm

/-- Proposition 2.10 (`d:prop:1`, second part): for a separated metric compact Hausdorff space `X`
whose metric does not attain `∞`, `X.dist` symmetrically induces the topology of `X` if and only
if `X.dist` is continuous with respect to the Euclidean topology on `[0, ∞)`. -/
theorem symmInducedTopology_eq_iff_continuous_toReal (X : MetCHSep.{u})
    (hfin : ∀ x y : X, X.dist x y ≠ ⊤) :
    symmInducedTopology X.dist = (inferInstance : TopologicalSpace X) ↔
      Continuous (fun p : X × X => (X.dist p.1 p.2).toReal) := by
  rw [symmInducedTopology_eq_iff_continuous_withLower X.dist X.dist_self X.dist_triangle
    X.separated]
  rw [continuous_toLower_iff_isOpen_lt]
  constructor
  · intro hlt
    have hlsc := lowerSemicontinuous_iff_isOpen_preimage.mp X.lowerSemicontinuous_dist
    rw [OrderTopology.topology_eq_generate_intervals (α := ℝ), continuous_generateFrom_iff]
    rintro s ⟨r, rfl | rfl⟩
    · by_cases hr : r < 0
      · have heq : (fun p : X × X => (X.dist p.1 p.2).toReal) ⁻¹' Ioi r = Set.univ := by
          ext p
          simp only [mem_preimage, mem_Ioi, mem_univ, iff_true]
          exact lt_of_lt_of_le hr ENNReal.toReal_nonneg
        rw [heq]
        exact isOpen_univ
      · push Not at hr
        have heq : (fun p : X × X => (X.dist p.1 p.2).toReal) ⁻¹' Ioi r =
            {p : X × X | ENNReal.ofReal r < X.dist p.1 p.2} := by
          ext ⟨x, y⟩
          simp only [mem_preimage, mem_Ioi, mem_ofPred_eq]
          rw [← ENNReal.ofReal_lt_iff_lt_toReal hr (hfin x y)]
        rw [heq]
        exact hlsc (ENNReal.ofReal r)
    · by_cases hr : r ≤ 0
      · have heq : (fun p : X × X => (X.dist p.1 p.2).toReal) ⁻¹' Iio r = ∅ := by
          ext p
          simp only [mem_preimage, mem_Iio, mem_empty_iff_false, iff_false, not_lt]
          exact le_trans hr ENNReal.toReal_nonneg
        rw [heq]
        exact isOpen_empty
      · push Not at hr
        have heq : (fun p : X × X => (X.dist p.1 p.2).toReal) ⁻¹' Iio r =
            {p : X × X | X.dist p.1 p.2 < ENNReal.ofReal r} := by
          ext ⟨x, y⟩
          simp only [mem_preimage, mem_Iio, mem_ofPred_eq]
          rw [ENNReal.lt_ofReal_iff_toReal_lt (hfin x y)]
        rw [heq]
        exact hlt (ENNReal.ofReal r)
  · intro hcont u
    by_cases hu : u = ⊤
    · subst hu
      have heq : {p : X × X | X.dist p.1 p.2 < ⊤} = Set.univ := by
        ext ⟨x, y⟩
        simp [lt_top_iff_ne_top, hfin x y]
      rw [heq]
      exact isOpen_univ
    · have heq : {p : X × X | X.dist p.1 p.2 < u} =
          (fun p : X × X => (X.dist p.1 p.2).toReal) ⁻¹' Iio u.toReal := by
        ext ⟨x, y⟩
        simp only [mem_ofPred_eq, mem_preimage, mem_Iio]
        exact (ENNReal.toReal_lt_toReal (hfin x y) hu).symm
      rw [heq]
      exact isOpen_Iio.preimage hcont

/-- Example 2.2: the extended half-line `[0, ∞]` with its Lawson/order compact Hausdorff topology
and the Lawvere metric `d(u, v) = v - u`. -/
@[expose] def ennrealLawvereSpace : MetCHSep.{0} where
  toCompHaus := CompHaus.of ℝ≥0∞
  dist u v := v - u
  dist_self u := tsub_self u
  dist_triangle u v w := by
    rw [tsub_le_iff_right]
    calc w ≤ w - v + v := le_tsub_add
      _ ≤ w - v + (v - u + u) := add_le_add_right le_tsub_add _
      _ = (v - u) + (w - v) + u := by ac_rfl
  continuous_dist := by
    rw [continuous_toUpper_iff_isClosed_sublevel]
    intro c
    have heq : {p : ℝ≥0∞ × ℝ≥0∞ | p.2 - p.1 ≤ c} = {p : ℝ≥0∞ × ℝ≥0∞ | p.2 ≤ c + p.1} := by
      ext ⟨u, v⟩
      simp only [mem_ofPred_eq, tsub_le_iff_right]
    rw [heq]
    exact isClosed_le continuous_snd (continuous_const.add continuous_fst)
  separated u v h1 h2 :=
    le_antisymm (tsub_eq_zero_iff_le.mp h2) (tsub_eq_zero_iff_le.mp h1)

/-- Distance on `ennrealLawvereSpace` is `v - u`. -/
@[simp]
theorem ennrealLawvereSpace_dist (u v : ℝ≥0∞) :
    ennrealLawvereSpace.dist u v = v - u := by rfl

/-- Example 2.2: `∞` is an isolated point in the symmetrically induced topology of
`ennrealLawvereSpace`. -/
theorem isOpen_singleton_top_ennrealSymmTopology :
    @IsOpen ℝ≥0∞ (symmInducedTopology ennrealLawvereSpace.dist) {⊤} := by
  have heq : ({⊤} : Set ℝ≥0∞) =
      {v : ℝ≥0∞ | ennrealLawvereSpace.dist v (⊤ : ℝ≥0∞) < 1} := by
    ext v
    simp only [mem_singleton_iff, mem_ofPred_eq]
    change v = ⊤ ↔ (⊤ : ℝ≥0∞) - v < 1
    by_cases hv : v = ⊤
    · subst hv; simp
    · simp [hv, ENNReal.top_sub hv]
  rw [heq]
  exact isOpen_leftBall_symmInducedTopology ennrealLawvereSpace.dist (⊤ : ℝ≥0∞) 1

/-- Example 2.2: the symmetrically induced topology on `[0, ∞]` for `d(u, v) = v - u` is not
compact. -/
theorem not_compactSpace_ennrealSymmTopology :
    ¬ @CompactSpace ℝ≥0∞ (symmInducedTopology ennrealLawvereSpace.dist) := by
  intro hcomp
  let _ : TopologicalSpace ℝ≥0∞ := symmInducedTopology ennrealLawvereSpace.dist
  let U : Option ℕ → Set ℝ≥0∞
    | none => {⊤}
    | some n => {v : ℝ≥0∞ | ennrealLawvereSpace.dist (0 : ℝ≥0∞) v < (n : ℝ≥0∞)}
  have hU_open : ∀ i : Option ℕ, IsOpen (U i) := by
    rintro (_ | n)
    · exact isOpen_singleton_top_ennrealSymmTopology
    · exact isOpen_rightBall_symmInducedTopology ennrealLawvereSpace.dist (0 : ℝ≥0∞) (n : ℝ≥0∞)
  have hcover : (Set.univ : Set ℝ≥0∞) ⊆ ⋃ i : Option ℕ, U i := by
    intro v _
    by_cases hv : v = ⊤
    · exact mem_iUnion.mpr ⟨none, hv⟩
    · obtain ⟨n, hn⟩ := exists_nat_gt v.toReal
      refine mem_iUnion.mpr ⟨some n, ?_⟩
      change ennrealLawvereSpace.dist (0 : ℝ≥0∞) v < (n : ℝ≥0∞)
      change v - 0 < (n : ℝ≥0∞)
      rw [tsub_zero]
      have hne : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top n
      rw [← ENNReal.toReal_lt_toReal hv hne, ENNReal.toReal_natCast]
      exact hn
  obtain ⟨t, ht⟩ := hcomp.isCompact_univ.elim_finite_subcover U hU_open hcover
  let N : ℕ := t.sup (fun o => o.getD 0)
  have hmem := ht (mem_univ (N : ℝ≥0∞))
  simp only [mem_iUnion, exists_prop] at hmem
  rcases hmem with ⟨_ | n, hnt, hNv⟩
  · exact ENNReal.natCast_ne_top N (mem_singleton_iff.mp hNv)
  · change ennrealLawvereSpace.dist (0 : ℝ≥0∞) (N : ℝ≥0∞) < (n : ℝ≥0∞) at hNv
    change (N : ℝ≥0∞) - 0 < (n : ℝ≥0∞) at hNv
    rw [tsub_zero, Nat.cast_lt] at hNv
    have hn_le : n ≤ N := Finset.le_sup (f := fun o : Option ℕ => o.getD 0) hnt
    exact not_lt_of_ge hn_le hNv

/-! ### Remarks 2.7 (`d:rem:2`) & 2.8 (`d:rem:1`): Right adjoints for `PosComp` and `SymMetCHSep` -/

namespace PosComp

/-- The compact ordered space associated to `X : MetCHSep` with order `x ≤ y ↔ d(x, y) = 0`
(Remark 2.7, `d:rem:2`). -/
@[expose] def rightAdjointObj (X : MetCHSep.{u}) : PosComp.{u} :=
  let _ : PartialOrder X.toCompHaus :=
    { le := fun x y => X.dist x y = 0
      le_refl := fun x => X.dist_self x
      le_trans := fun x y z h1 h2 =>
        le_antisymm (le_trans (X.dist_triangle x y z) (by rw [h1, h2, add_zero])) bot_le
      le_antisymm := fun x y h1 h2 => X.separated x y h1 h2 }
  let _ : OrderClosedTopology X.toCompHaus :=
    ⟨by
      convert X.isClosed_dist_le 0 using 1
      ext ⟨x, y⟩
      change X.dist x y = 0 ↔ X.dist x y ≤ 0
      exact le_zero_iff.symm⟩
  { toCompHaus := X.toCompHaus }

/-- Remark 2.7 (`d:rem:2`): the right adjoint `MetCHSep ⥤ PosComp` sending `(X, d)` to `X`
ordered by `x ≤ y ↔ d(x, y) = 0`. -/
@[expose] def rightAdjointFunctor : MetCHSep.{u} ⥤ PosComp.{u} where
  obj := rightAdjointObj
  map f :=
    { toFun := f.toFun
      continuous_toFun := f.continuous_toFun
      monotone_toFun := fun x y hxy =>
        le_antisymm (le_trans (f.dist_le x y) (le_of_eq hxy)) bot_le }
  map_id _ := Hom.ext fun _ => rfl
  map_comp _ _ := Hom.ext fun _ => rfl

/-- Characterization of the order on `PosComp.rightAdjointFunctor.obj X`. -/
@[simp]
theorem rightAdjointFunctor_obj_le_iff (X : MetCHSep.{u})
    (x y : rightAdjointFunctor.obj X) :
    x ≤ y ↔ X.dist x y = 0 := by rfl

/-- Remark 2.7 (`d:rem:2`): `PosComp.toMetCHSepFunctor ⊣ PosComp.rightAdjointFunctor`. -/
noncomputable def adjunction : toMetCHSepFunctor.{u} ⊣ rightAdjointFunctor.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun P X =>
        { toFun := fun f =>
            { toFun := f.toFun
              continuous_toFun := f.continuous_toFun
              monotone_toFun := fun x y hxy => by
                have hle : X.dist (f x) (f y) ≤ P.orderDist x y := f.dist_le x y
                rw [(P.orderDist_eq_zero_iff x y).mpr hxy] at hle
                exact le_antisymm hle bot_le }
          invFun := fun g =>
            { toFun := g.toFun
              continuous_toFun := g.continuous_toFun
              nonexpansive := fun x y => by
                let x' : P := x
                let y' : P := y
                change X.dist (g x') (g y') ≤ P.orderDist x' y'
                by_cases h : x' ≤ y'
                · have h0 : X.dist (g x') (g y') = 0 := g.monotone h
                  rw [h0]
                  exact bot_le
                · rw [(P.orderDist_eq_top_iff x' y').mpr h]
                  exact le_top }
          left_inv := fun _ => MetCHSep.Hom.ext fun _ => rfl
          right_inv := fun _ => Hom.ext fun _ => rfl }
      homEquiv_naturality_left_symm := fun _ _ => MetCHSep.Hom.ext fun _ => rfl
      homEquiv_naturality_right := fun _ _ => Hom.ext fun _ => rfl }

end PosComp

namespace SymMetCHSep

/-- The symmetrization of `X : MetCHSep` with metric `d_s(x, y) = max (d x y) (d y x)`
(Remark 2.8, `d:rem:1`). -/
@[expose] def symmetriseObj (X : MetCHSep.{u}) : SymMetCHSep.{u} where
  toCompHaus := X.toCompHaus
  dist x y := max (X.dist x y) (X.dist y x)
  dist_self x := by simp [X.dist_self]
  dist_triangle x y z :=
    max_le
      (le_trans (X.dist_triangle x y z) (add_le_add (le_max_left _ _) (le_max_left _ _)))
      (le_trans (X.dist_triangle z y x) (by
        rw [add_comm]
        exact add_le_add (le_max_right _ _) (le_max_right _ _)))
  continuous_dist := by
    rw [continuous_toUpper_iff_isClosed_sublevel]
    intro v
    have heq : {p : X × X | max (X.dist p.1 p.2) (X.dist p.2 p.1) ≤ v} =
        {p : X × X | X.dist p.1 p.2 ≤ v} ∩ {p : X × X | X.dist p.2 p.1 ≤ v} := by
      ext ⟨x, y⟩
      simp only [mem_ofPred_eq, max_le_iff, mem_inter_iff]
    rw [heq]
    exact (X.isClosed_dist_le v).inter ((X.isClosed_dist_le v).preimage continuous_swap)
  separated x y h1 _ :=
    X.separated x y
      (le_antisymm (le_trans (le_max_left _ _) (le_of_eq h1)) bot_le)
      (le_antisymm (le_trans (le_max_right _ _) (le_of_eq h1)) bot_le)
  dist_comm x y := max_comm _ _

/-- Remark 2.8 (`d:rem:1`): the symmetrization functor `MetCHSep ⥤ SymMetCHSep` equipping `X`
with `d_s(x, y) = max (d x y) (d y x)`. -/
@[expose] def symmetriseFunctor : MetCHSep.{u} ⥤ SymMetCHSep.{u} where
  obj := symmetriseObj
  map f :=
    { toFun := f.toFun
      continuous_toFun := f.continuous_toFun
      nonexpansive := fun x y => max_le_max (f.dist_le x y) (f.dist_le y x) }
  map_id _ := Hom.ext fun _ => rfl
  map_comp _ _ := Hom.ext fun _ => rfl

/-- Distance on `SymMetCHSep.symmetriseFunctor.obj X`. -/
@[simp]
theorem symmetriseFunctor_obj_dist (X : MetCHSep.{u})
    (x y : symmetriseFunctor.obj X) :
    (symmetriseFunctor.obj X).dist x y = max (X.dist x y) (X.dist y x) := by rfl

/-- Remark 2.8 (`d:rem:1`): `SymMetCHSep.toMetCHSepFunctor ⊣ SymMetCHSep.symmetriseFunctor`. -/
def adjunction : toMetCHSepFunctor.{u} ⊣ symmetriseFunctor.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun S X =>
        { toFun := fun f =>
            { toFun := f.toFun
              continuous_toFun := f.continuous_toFun
              nonexpansive := fun x y =>
                max_le (f.dist_le x y) (by rw [S.dist_comm x y]; exact f.dist_le y x) }
          invFun := fun g =>
            { toFun := g.toFun
              continuous_toFun := g.continuous_toFun
              nonexpansive := fun x y => le_trans (le_max_left _ _) (g.dist_le x y) }
          left_inv := fun _ => MetCHSep.Hom.ext fun _ => rfl
          right_inv := fun _ => Hom.ext fun _ => rfl }
      homEquiv_naturality_left_symm := fun _ _ => MetCHSep.Hom.ext fun _ => rfl
      homEquiv_naturality_right := fun _ _ => Hom.ext fun _ => rfl }

end SymMetCHSep

end Papers.arxiv_2408_07039
