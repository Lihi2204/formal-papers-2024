module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Calin Tataru, "Partial orders are the free
   conservative cocompletion of total orders", arXiv:2404.12924,
   https://arxiv.org/abs/2404.12924, DOI: https://doi.org/10.70930/tac/10wg15rg. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.Functor.Dense
public import PaperLib.CategoryTheory.Limits.ConservativeCocompletion
public import PaperLib.Order.Category.PosetColimit
public import PaperLib.Order.Extension.OrderIntersection
public import Mathlib.AlgebraicTopology.SimplicialSet.Basic

import Mathlib.AlgebraicTopology.SimplexCategory.ToMkOne
import Mathlib.CategoryTheory.ConcreteCategory.Elementwise
import Mathlib.CategoryTheory.Limits.Preserves.Ulift
import Mathlib.CategoryTheory.Limits.Shapes.Terminal

/-!
# Free Conservative Cocompletion Preliminaries for Posets and Total Orders

Formalizes Sections 1 and 2 of Calin Tataru's paper *"Partial orders are the free conservative
cocompletion of total orders"* (`arXiv:2404.12924`, `Posets.tex` lines 1–227), inside
`namespace Papers.arxiv_2404_12924`:

1. **Order categories and simplex inclusions**: the canonical embeddings
   `simplexToLinOrd.{u} : SimplexCategory ⥤ LinOrd.{u}`,
   `linOrdToPartOrd.{u} : LinOrd.{u} ⥤ PartOrd.{u}`,
   `nonemptyFinLinOrdToPartOrd.{u} : NonemptyFinLinOrd.{u} ⥤ PartOrd.{u}`, and Mathlib's
   `SimplexCategory.toPartOrd.{u} : SimplexCategory ⥤ PartOrd.{u}`, together with scoped full and
   faithful instances and compatibility with `SimplexCategory.skeletalFunctor`.
2. **Non-cocompleteness and non-initiality of `SimplexCategory`**: explicit proofs that
   `SimplexCategory` lacks binary coproducts (`simplex_not_hasBinaryCoproduct_zero_zero`,
   `simplex_not_hasColimits`) and has no initial object (`simplex_not_hasInitial`), so any diagram
   admitting a colimit in `SimplexCategory` has a nonempty indexing category
   (`simplex_nonempty_of_isColimit`).
3. **Density of the Yoneda embedding (`Posets.tex` lines 224–227)**: explicit identification of the
   restricted Yoneda nerve of `yoneda` with the identity functor (`yonedaRestrictedYonedaIso`) and
   density (`yoneda_isDense`).
4. **Universe-lifting colimit preservation for `PartOrd`**: `PartOrd.uliftFunctor.{w', u}`
   preserves all colimits of shape `J` with `[Small.{u} J]` via
   `PartOrd.jointly_surjective_of_isColimit`.

## Main declarations

- `Papers.arxiv_2404_12924.linOrdToPartOrd`,
  `Papers.arxiv_2404_12924.nonemptyFinLinOrdToPartOrd`,
  `Papers.arxiv_2404_12924.simplexToLinOrd`: canonical inclusions between `Δ`, `Tos`, and `Pos`.
- `Papers.arxiv_2404_12924.toLinOrdCompToPartOrdIso`,
  `Papers.arxiv_2404_12924.skeletalFunctorCompToPartOrdIso`: factorizations of
  `SimplexCategory.toPartOrd`.
- `Papers.arxiv_2404_12924.simplex_not_hasBinaryCoproduct_zero_zero`,
  `Papers.arxiv_2404_12924.simplex_not_hasColimits`,
  `Papers.arxiv_2404_12924.simplex_not_hasInitial`,
  `Papers.arxiv_2404_12924.simplex_nonempty_of_isColimit`: non-cocompleteness and non-initiality
  of `SimplexCategory`.
- `Papers.arxiv_2404_12924.yonedaRestrictedYonedaIso`,
  `Papers.arxiv_2404_12924.yoneda_isDense`: density of the Yoneda embedding.
- `Papers.arxiv_2404_12924.instPreservesColimitsOfShapePartOrdUliftFunctor`,
  `Papers.arxiv_2404_12924.instPreservesColimitsOfSizePartOrdUliftFunctor`: small-colimit
  preservation by `PartOrd.uliftFunctor`.

## Source correspondence

Corresponds to Sections 1–2 of `Posets.tex` (`arXiv:2404.12924`):
- `\label{def:cocompletion}`: `CategoryTheory.Limits.IsFreeConservativeCocompletionFor`,
  `CategoryTheory.Functor.IsCocontinuousExtension`.
- `\label{prop:cocompletion}`:
  `CategoryTheory.Presheaf.isFreeConservativeCocompletionFor_continuousYoneda`,
  `Presheaf.ColimitCoconeFamily.isFreeConservativeCocompletionFor_of_eq_isContinuous`.
- `\label{prop:dense}`: `CategoryTheory.Functor.isDense_iff_full_and_faithful_restrictedYoneda`,
  `CategoryTheory.Functor.isDense_iff_fullyFaithful_restrictedYoneda'`.
- Example (`Posets.tex` lines 224–227): `yonedaRestrictedYonedaIso`, `yoneda_isDense`.
- Section 2 definitions and properties: `simplexToLinOrd`, `linOrdToPartOrd`,
  `SimplexCategory.toPartOrd`, `PartOrd.hasColimits`, `simplex_not_hasBinaryCoproduct_zero_zero`,
  `simplex_not_hasColimits`, `Order.le_iff_forall_linearOrder_extension`,
  `PartOrd.le_iff_forall_linOrd_hom`.

## Formalization Notes

Two typographical index transpositions appear in the skeletal simplicial identities in Section 2
(`Posets.tex` lines 137 and 139); compiling counterexamples and sharp statements are recorded in
`MainTheorem.lean` and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2404_12924

open CategoryTheory CategoryTheory.Limits Opposite

open scoped Simplicial

universe w' w v u

section PartOrdColimitsScope

/-- Scoped colimit-of-shape instance for `PartOrd.{u}` from `PartOrd.hasColimitsOfShape`. -/
scoped instance instHasColimitsOfShapePartOrd (J : Type w) [Category.{v} J] [Small.{u} J] :
    HasColimitsOfShape J PartOrd.{u} :=
  PartOrd.hasColimitsOfShape J

/-- Scoped colimit-of-size instance for `PartOrd.{u}` from `PartOrd.hasColimitsOfSize`. -/
scoped instance instHasColimitsOfSizePartOrd [UnivLE.{w, u}] :
    HasColimitsOfSize.{v, w} PartOrd.{u} :=
  PartOrd.hasColimitsOfSize

/-- Scoped small-cocompleteness instance for `PartOrd.{u}` from `PartOrd.hasColimits`. -/
scoped instance instHasColimitsPartOrd : HasColimits PartOrd.{u} :=
  PartOrd.hasColimits

end PartOrdColimitsScope

section Inclusions

/-- Canonical inclusion functor from linear orders `LinOrd.{u}` to partial orders `PartOrd.{u}`. -/
@[expose, simps obj map]
def linOrdToPartOrd : LinOrd.{u} ⥤ PartOrd.{u} where
  obj L := PartOrd.of L
  map f := PartOrd.ofHom f.hom

/-- `linOrdToPartOrd` is full. -/
scoped instance instFullLinOrdToPartOrd : (linOrdToPartOrd.{u}).Full where
  map_surjective f := ⟨LinOrd.ofHom f.hom, rfl⟩

/-- `linOrdToPartOrd` is faithful. -/
scoped instance instFaithfulLinOrdToPartOrd : (linOrdToPartOrd.{u}).Faithful where
  map_injective h := LinOrd.hom_ext (congrArg PartOrd.Hom.hom h)

/-- Canonical inclusion functor from nonempty finite linear orders `NonemptyFinLinOrd.{u}` to
partial orders `PartOrd.{u}`. -/
@[expose, simps obj map]
def nonemptyFinLinOrdToPartOrd : NonemptyFinLinOrd.{u} ⥤ PartOrd.{u} where
  obj X := PartOrd.of X
  map f := PartOrd.ofHom f.hom.hom

/-- `nonemptyFinLinOrdToPartOrd` is full. -/
scoped instance instFullNonemptyFinLinOrdToPartOrd :
    (nonemptyFinLinOrdToPartOrd.{u}).Full where
  map_surjective f := ⟨NonemptyFinLinOrd.ofHom f.hom, rfl⟩

/-- `nonemptyFinLinOrdToPartOrd` is faithful. -/
scoped instance instFaithfulNonemptyFinLinOrdToPartOrd :
    (nonemptyFinLinOrdToPartOrd.{u}).Faithful where
  map_injective h := NonemptyFinLinOrd.hom_ext (congrArg PartOrd.Hom.hom h)

/-- Canonical inclusion functor from the skeletal simplex category `SimplexCategory` to
`LinOrd.{u}`, sending `⦋n⦌` to `ULift.{u} (Fin (n + 1))`. -/
@[expose, simps obj map]
def simplexToLinOrd : SimplexCategory ⥤ LinOrd.{u} where
  obj n := LinOrd.of (ULift.{u} (Fin (n.len + 1)))
  map f := LinOrd.ofHom ⟨fun x ↦ ULift.up (f x.down), fun _ _ h ↦ f.toOrderHom.monotone h⟩

/-- `simplexToLinOrd` is full. -/
scoped instance instFullSimplexToLinOrd : simplexToLinOrd.{u}.Full where
  map_surjective f :=
    ⟨SimplexCategory.Hom.mk ⟨fun i ↦ (f (ULift.up i)).down, fun _ _ h ↦ f.hom.monotone h⟩, by
      ext x
      rfl⟩

/-- `simplexToLinOrd` is faithful. -/
scoped instance instFaithfulSimplexToLinOrd : simplexToLinOrd.{u}.Faithful where
  map_injective h := SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦
    Fin.ext (congrArg (fun x ↦ x.down.val) (ConcreteCategory.congr_hom h (ULift.up i)))))

/-- Factorization of `SimplexCategory.toPartOrd.{u}` through `simplexToLinOrd.{u}` and
`linOrdToPartOrd.{u}`. -/
@[expose]
def toLinOrdCompToPartOrdIso :
    simplexToLinOrd.{u} ⋙ linOrdToPartOrd.{u} ≅ SimplexCategory.toPartOrd.{u} :=
  NatIso.ofComponents (fun _ ↦ PartOrd.Iso.mk (OrderIso.refl _)) fun _ ↦ by
    ext x
    rfl

/-- `SimplexCategory.toPartOrd.{u}` is full. -/
scoped instance instFullSimplexToPartOrd : SimplexCategory.toPartOrd.{u}.Full :=
  Functor.Full.of_iso toLinOrdCompToPartOrdIso.{u}

/-- `SimplexCategory.toPartOrd.{u}` is faithful. -/
scoped instance instFaithfulSimplexToPartOrd : SimplexCategory.toPartOrd.{u}.Faithful :=
  Functor.Faithful.of_iso toLinOrdCompToPartOrdIso.{u}

/-- Compatibility between `SimplexCategory.skeletalFunctor ⋙ nonemptyFinLinOrdToPartOrd.{0}`
and `SimplexCategory.toPartOrd.{0}`. -/
@[expose]
def skeletalFunctorCompToPartOrdIso :
    SimplexCategory.skeletalFunctor ⋙ nonemptyFinLinOrdToPartOrd.{0} ≅
      SimplexCategory.toPartOrd.{0} :=
  NatIso.ofComponents
    (fun X ↦ PartOrd.Iso.mk ⟨Equiv.ulift.symm, fun {_ _} ↦ Iff.rfl⟩)
    fun _ ↦ by
      ext x
      rfl

end Inclusions

section SimplexNonCocompleteness

/-- The terminal simplex `⦋0⦌` has no binary coproduct with itself in `SimplexCategory`. -/
theorem simplex_not_hasBinaryCoproduct_zero_zero : ¬ HasBinaryCoproduct ⦋0⦌ ⦋0⦌ := by
  intro h
  let c : BinaryCofan ⦋0⦌ ⦋0⦌ := colimit.cocone (pair ⦋0⦌ ⦋0⦌)
  let hc : IsColimit c := colimit.isColimit (pair ⦋0⦌ ⦋0⦌)
  let c01 : BinaryCofan ⦋0⦌ ⦋0⦌ :=
    BinaryCofan.mk (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)
  let c10 : BinaryCofan ⦋0⦌ ⦋0⦌ :=
    BinaryCofan.mk (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
  let u01 : c.pt ⟶ ⦋1⦌ := hc.desc c01
  let u10 : c.pt ⟶ ⦋1⦌ := hc.desc c10
  have hu01l : (c.inl ≫ u01).toOrderHom 0 = (0 : Fin 2) :=
    congrArg (fun f : ⦋0⦌ ⟶ ⦋1⦌ ↦ f.toOrderHom 0) (hc.fac c01 ⟨WalkingPair.left⟩)
  have hu01r : (c.inr ≫ u01).toOrderHom 0 = (1 : Fin 2) :=
    congrArg (fun f : ⦋0⦌ ⟶ ⦋1⦌ ↦ f.toOrderHom 0) (hc.fac c01 ⟨WalkingPair.right⟩)
  have hu10l : (c.inl ≫ u10).toOrderHom 0 = (1 : Fin 2) :=
    congrArg (fun f : ⦋0⦌ ⟶ ⦋1⦌ ↦ f.toOrderHom 0) (hc.fac c10 ⟨WalkingPair.left⟩)
  have hu10r : (c.inr ≫ u10).toOrderHom 0 = (0 : Fin 2) :=
    congrArg (fun f : ⦋0⦌ ⟶ ⦋1⦌ ↦ f.toOrderHom 0) (hc.fac c10 ⟨WalkingPair.right⟩)
  let a : Fin (c.pt.len + 1) := c.inl.toOrderHom 0
  let b : Fin (c.pt.len + 1) := c.inr.toOrderHom 0
  rcases le_total a b with hab | hba
  · have hmono : u10.toOrderHom a ≤ u10.toOrderHom b := u10.toOrderHom.monotone hab
    change (c.inl ≫ u10).toOrderHom 0 ≤ (c.inr ≫ u10).toOrderHom 0 at hmono
    rw [hu10l, hu10r] at hmono
    exact absurd hmono (by decide)
  · have hmono : u01.toOrderHom b ≤ u01.toOrderHom a := u01.toOrderHom.monotone hba
    change (c.inr ≫ u01).toOrderHom 0 ≤ (c.inl ≫ u01).toOrderHom 0 at hmono
    rw [hu01r, hu01l] at hmono
    exact absurd hmono (by decide)

/-- `SimplexCategory` is not cocomplete. -/
theorem simplex_not_hasColimits : ¬ HasColimits SimplexCategory :=
  fun _ ↦ simplex_not_hasBinaryCoproduct_zero_zero inferInstance

/-- `SimplexCategory` has no initial object. -/
theorem simplex_not_hasInitial : ¬ HasInitial SimplexCategory := by
  intro h
  let I : SimplexCategory := ⊥_ SimplexCategory
  have huniq : (SimplexCategory.const I ⦋1⦌ 0) = SimplexCategory.const I ⦋1⦌ 1 :=
    initial.hom_ext _ _
  have heval := congrArg (fun f : I ⟶ ⦋1⦌ ↦ f.toOrderHom 0) huniq
  simp only [SimplexCategory.const_apply] at heval
  exact Fin.zero_ne_one heval

/-- Any diagram `D : J ⥤ SimplexCategory` admitting a colimit cocone has a nonempty indexing
category `J`. -/
theorem simplex_nonempty_of_isColimit {J : Type w} [Category.{v} J] {D : J ⥤ SimplexCategory}
    {c : Cocone D} (hc : IsColimit c) : Nonempty J := by
  by_contra hemp
  rw [not_nonempty_iff] at hemp
  have hinit : IsInitial c.pt :=
    IsInitial.ofUniqueHom (fun Y ↦ hc.desc ⟨Y, ⟨fun j ↦ isEmptyElim j, fun j ↦ isEmptyElim j⟩⟩)
      fun Y m ↦ hc.uniq ⟨Y, ⟨fun j ↦ isEmptyElim j, fun j ↦ isEmptyElim j⟩⟩ m fun j ↦
        isEmptyElim j
  exact simplex_not_hasInitial hinit.hasInitial

end SimplexNonCocompleteness

section YonedaDensityExample

/-- **Example (`Posets.tex` lines 224–227)**: the restricted Yoneda nerve of the Yoneda embedding
`yoneda : C ⥤ Cᵒᵖ ⥤ Type u` is naturally isomorphic to the identity functor on `Cᵒᵖ ⥤ Type u`. -/
def yonedaRestrictedYonedaIso (C : Type u) [SmallCategory C] :
    Presheaf.restrictedYoneda (CategoryTheory.yoneda (C := C)) ≅ 𝟭 (Cᵒᵖ ⥤ Type u) :=
  NatIso.ofComponents
    (fun P ↦ NatIso.ofComponents
      (fun X ↦ Equiv.toIso yonedaEquiv)
      fun {X Y} f ↦ by
        ext η
        dsimp
        exact (yonedaEquiv_naturality' η f).symm)
    fun {P Q} α ↦ by
      ext X η
      dsimp
      exact yonedaEquiv_comp η α

/-- **Example (`Posets.tex` lines 224–227)**: the Yoneda embedding `yoneda : C ⥤ Cᵒᵖ ⥤ Type u`
is dense for every small category `C`. -/
theorem yoneda_isDense (C : Type u) [SmallCategory C] :
    (CategoryTheory.yoneda (C := C)).IsDense :=
  Functor.IsDense.of_fullyFaithful_restrictedYoneda'
    ((Functor.FullyFaithful.id _).ofIso (yonedaRestrictedYonedaIso C).symm)

end YonedaDensityExample

section PartOrdUlift

/-- `PartOrd.uliftFunctor.{w', u} : PartOrd.{u} ⥤ PartOrd.{max u w'}` preserves colimits of
every shape `J` with `[Small.{u} J]`. -/
scoped instance instPreservesColimitsOfShapePartOrdUliftFunctor (J : Type w) [Category.{v} J]
    [Small.{u} J] :
    PreservesColimitsOfShape J PartOrd.uliftFunctor.{w', u} where
  preservesColimit {D} :=
    { preserves := fun {c} hc ↦ by
        let eJ : J ≃ Shrink.{u} J := equivShrink J
        let T : Type u := Σ j : Shrink.{u} J, D.obj (eJ.symm j)
        let toT (j : J) (x : D.obj j) : T :=
          ⟨eJ j, D.map (eqToHom (eJ.symm_apply_apply j).symm) x⟩
        let Φ (s : Cocone (D ⋙ PartOrd.uliftFunctor.{w', u})) : T → s.pt :=
          fun p ↦ s.ι.app (eJ.symm p.1) (ULift.up p.2)
        have hΦ (s : Cocone (D ⋙ PartOrd.uliftFunctor.{w', u})) (j : J) (x : D.obj j) :
            Φ s (toT j x) = s.ι.app j (ULift.up x) :=
          ConcreteCategory.congr_hom (s.w (eqToHom (eJ.symm_apply_apply j).symm)) (ULift.up x)
        let instPre (s : Cocone (D ⋙ PartOrd.uliftFunctor.{w', u})) : Preorder T :=
          Preorder.lift (Φ s)
        let Q (s : Cocone (D ⋙ PartOrd.uliftFunctor.{w', u})) : PartOrd.{u} :=
          @PartOrd.of (Antisymmetrization T (instPre s).le) _
        let cQ (s : Cocone (D ⋙ PartOrd.uliftFunctor.{w', u})) : Cocone D :=
          { pt := Q s
            ι :=
              { app j := PartOrd.ofHom
                  { toFun := fun x ↦ toAntisymmetrization (instPre s).le (toT j x)
                    monotone' := fun a b hab ↦ by
                      change Φ s (toT j a) ≤ Φ s (toT j b)
                      rw [hΦ, hΦ]
                      exact (s.ι.app j).hom.monotone (ULift.up_le.mpr hab) }
                naturality {j₁ j₂} f := by
                  ext x
                  dsimp
                  refine Quotient.sound ⟨?_, ?_⟩
                  · change Φ s (toT j₂ (D.map f x)) ≤ Φ s (toT j₁ x)
                    rw [hΦ, hΦ]
                    have hw := ConcreteCategory.congr_hom (s.w f) (ULift.up x)
                    exact hw.le
                  · change Φ s (toT j₁ x) ≤ Φ s (toT j₂ (D.map f x))
                    rw [hΦ, hΦ]
                    have hw := ConcreteCategory.congr_hom (s.w f) (ULift.up x)
                    exact hw.symm.le } }
        let descQ (s : Cocone (D ⋙ PartOrd.uliftFunctor.{w', u})) : Q s →o s.pt :=
          { toFun := fun q ↦ Quotient.liftOn' q (Φ s) fun a b hab ↦ le_antisymm hab.1 hab.2
            monotone' := fun q₁ q₂ hq ↦
              Quotient.inductionOn₂' q₁ q₂ (fun _ _ h ↦ h) hq }
        refine ⟨
          { desc := fun s ↦ PartOrd.ofHom
              { toFun := fun x ↦ descQ s (hc.desc (cQ s) x.down)
                monotone' := fun _ _ hab ↦
                  (descQ s).monotone ((hc.desc (cQ s)).hom.monotone hab) }
            fac := fun s j ↦ by
              ext ⟨x⟩
              have hfac := ConcreteCategory.congr_hom (hc.fac (cQ s) j) x
              simp only [PartOrd.comp_apply] at hfac
              have hcon := ConcreteCategory.congr_hom
                (s.w (eqToHom (eJ.symm_apply_apply j).symm)) (ULift.up x)
              change descQ s (hc.desc (cQ s) (c.ι.app j x)) = _
              rw [hfac]
              exact hcon
            uniq := fun s m hm ↦ by
              ext ⟨z⟩
              obtain ⟨j, x, rfl⟩ := PartOrd.jointly_surjective_of_isColimit hc z
              have hm1 := ConcreteCategory.congr_hom (hm j) (ULift.up x)
              change m (ULift.up (c.ι.app j x)) = s.ι.app j (ULift.up x) at hm1
              have hfac := ConcreteCategory.congr_hom (hc.fac (cQ s) j) x
              simp only [PartOrd.comp_apply] at hfac
              have hcon := ConcreteCategory.congr_hom
                (s.w (eqToHom (eJ.symm_apply_apply j).symm)) (ULift.up x)
              change m (ULift.up (c.ι.app j x)) = descQ s (hc.desc (cQ s) (c.ι.app j x))
              rw [hm1, hfac]
              exact hcon.symm }⟩ }

/-- `PartOrd.uliftFunctor.{w', u}` preserves all colimits of size `{v, w}` when `[UnivLE.{w, u}]`.
-/
scoped instance instPreservesColimitsOfSizePartOrdUliftFunctor [UnivLE.{w, u}] :
    PreservesColimitsOfSize.{v, w} PartOrd.uliftFunctor.{w', u} where
  preservesColimitsOfShape := instPreservesColimitsOfShapePartOrdUliftFunctor.{w', w, v, u} _

end PartOrdUlift

end Papers.arxiv_2404_12924
