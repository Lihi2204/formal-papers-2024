module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Paré, "Taut functors and the
   difference operator", arXiv:2407.21129, https://arxiv.org/abs/2407.21129, DOI:
   https://doi.org/10.70930/tac/6c9naj3e. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.SingleObj
public import Papers.arxiv_2407_21129.ConfluentCategories
public import Papers.arxiv_2407_21129.TautFunctors

import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Confluent Colimits, Group Quotients, and Coproducts of Taut Functors

Formalization of the remaining colimit, group-quotient, coproduct, and connected-sum decomposition
results of Section 1.3 (`Section1.tex`, lines 758–935 and
1002–1009) of Robert Paré, *Taut functors and the difference operator* (`arXiv:2407.21129`).

## Main declarations

* **Confluence and tautness of `colim`**:
  - `instIsTautColim`, `isTaut_colim_iff_isConfluent`.
* **Pointwise confluent colimits of taut functors and taut natural transformations**:
  - `isTaut_of_isColimit_evaluation`,
    `isTaut_colimMap_of_isColimit_evaluation`,
    `isTaut_colimit`, `isTaut_colimMap`,
    `isTaut_colimit_map`,
    `instIsClosedUnderColimitsOfShapeTaut`,
    `exists_not_isTaut_colimMap_without_preservesMonomorphisms`.
* **Codiagonals and taut cocones**:
  - `isCartesianNatTrans_codiag_const_colimit`,
    `isTaut_codiag_const_colimit`,
    `isTaut_colimit_desc_of_cocone`,
    `isTaut_colimit_desc_tautFunctorCat`.
* **Closure of `TautFunctorCat` under confluent colimits**:
  - `isTaut_colimit_ι_of_isConfluent`,
    `exists_not_isTaut_colimit_ι_without_preservesMonomorphisms`,
    `instCreatesColimitsOfShapeTautFunctorCatForget`,
    `instHasColimitsOfShapeTautFunctorCat`,
    `preservesColimitsOfShape_tautFunctorCat_forget`.
* **Filtered colimits and group-action quotients**:
  - `isTaut_colimit_of_isFilteredOrEmpty`,
    `isTaut_colimit_ι_of_isFilteredOrEmpty`,
    `hasColimitsOfShape_tautFunctorCat_of_isFilteredOrEmpty`.
  - `isTaut_colimit_singleObj`, `isTaut_colimit_ι_singleObj`,
    `singleObjFunctorOfAction`, `groupQuotientFunctor`,
    `groupQuotientProj`, `isTaut_groupQuotientFunctor`,
    `instIsTautGroupQuotientFunctor`, `isTaut_groupQuotientProj`,
    `autHomOfMulAction`, `mulActionOfAut`,
    `groupQuotientEquiv`, `groupQuotientObjEquiv`.
* **Coproducts and connected taut decomposition**:
  - `isCartesianNatTrans_sigma_ι`, `isTaut_sigma_ι`,
    `isTaut_sigma_iff`, `isCartesianNatTrans_coprod_inl`,
    `isCartesianNatTrans_coprod_inr`, `isTaut_coprod_inl`,
    `isTaut_coprod_inr`, `isTaut_coprod_iff`.
  - `isCartesianNatTrans_fiberSubfunctor_ι`,
    `isTaut_fiberSubfunctor_ι`, `isTaut_fiberSubfunctor`,
    `instIsTautFiberSubfunctor`, `taut_sumDecomp_connected`,
    `exists_iso_sigma_connected_isTaut`.

## Source correspondence

* `Section1.tex` (Section 1.3, lines 758–935 and 1002–1009):
  - Remark at line 758: `instIsTautColim`,
    `isTaut_colim_iff_isConfluent`.
  - `\label{Prop-ColimTaut}`: `isTaut_of_isColimit_evaluation`,
    `isTaut_colimMap_of_isColimit_evaluation`,
    `isTaut_colimit`, `isTaut_colimMap`,
    `isTaut_colimit_map`,
    `instIsClosedUnderColimitsOfShapeTaut`.
  - `\label{Prop-TautColim}`: `isCartesianNatTrans_codiag_const_colimit`,
    `isTaut_codiag_const_colimit`,
    `isTaut_colimit_desc_of_cocone`,
    `isTaut_colimit_desc_tautFunctorCat`.
  - `\label{Prop-TautCl}`: `isTaut_colimit_ι_of_isConfluent`,
    `instCreatesColimitsOfShapeTautFunctorCatForget`,
    `instHasColimitsOfShapeTautFunctorCat`,
    `preservesColimitsOfShape_tautFunctorCat_forget`.
  - `\label{Cor-FiltTaut}`: `isTaut_colimit_of_isFilteredOrEmpty`,
    `isTaut_colimit_ι_of_isFilteredOrEmpty`,
    `hasColimitsOfShape_tautFunctorCat_of_isFilteredOrEmpty`.
  - `\label{Cor-GrQuoTaut}`: `isTaut_colimit_singleObj`,
    `isTaut_colimit_ι_singleObj`, `singleObjFunctorOfAction`,
    `groupQuotientFunctor`, `groupQuotientProj`,
    `isTaut_groupQuotientFunctor`, `isTaut_groupQuotientProj`,
    `groupQuotientEquiv`, `groupQuotientObjEquiv`.
  - `\label{Prop-CoprodTaut}`: `isTaut_sigma_ι`, `isTaut_sigma_iff`,
    `isTaut_coprod_inl`, `isTaut_coprod_inr`,
    `isTaut_coprod_iff`.
  - `\label{Cor-SumDecomp}`: `isTaut_fiberSubfunctor_ι`,
    `isTaut_fiberSubfunctor`, `taut_sumDecomp_connected`,
    `exists_iso_sigma_connected_isTaut`.

## Formalization Notes

* **Typographical note on `\label{Prop-ColimTaut}` (`arXiv:2407.21129`, `Section1.tex`,
  line 775)**: The second sentence prints $\Taut_{\mathrm{full}}(\mathbf{A}, \mathbf{B})$ in place
  of $\Taut_{\mathrm{full}}(\mathbf{A}, \mathbf{Set})$, whereas the first sentence (line 773) and
  the proof (lines 784–786) explicitly work in $\mathbf{Set}$. Also, in `\label{Prop-TautColim}`
  (lines 797–806), `isTaut_colimit_desc_of_cocone` holds without requiring `F` or `Φ.obj i` to be
  taut.
-/

@[expose] public section

namespace Papers.arxiv_2407_21129

open CategoryTheory CategoryTheory.Category CategoryTheory.Functor CategoryTheory.Limits

section ColimTautRemark

universe w w' u

/-- Over a confluent category `I` whose colimits exist in `Type u`, the colimit functor
`colim : (I ⥤ Type u) ⥤ Type u` is taut. -/
instance instIsTautColim {I : Type w} [Category.{w'} I] [IsConfluent I]
    [HasColimitsOfShape I (Type u)] : IsTaut (colim : (I ⥤ Type u) ⥤ Type u) where
  map_isPullback h := IsConfluent.preserves_inverseImage_colim h

/-- For a small category `I`, the colimit functor `colim : (I ⥤ Type u) ⥤ Type u` is taut if and
only if `I` is confluent. -/
theorem isTaut_colim_iff_isConfluent (I : Type u) [SmallCategory I] :
    IsTaut (colim : (I ⥤ Type u) ⥤ Type u) ↔ IsConfluent I := by
  rw [isTaut_iff, isConfluent_iff_colim_preserves_inverseImage]

end ColimTautRemark

section ConfluentColimitsOfTaut

universe w w' v₁ u₁ u

private lemma isColimit_ι_eq_of_injective {I : Type w} [Category.{w'} I] [IsConfluent I]
    {D₁ D₂ : I ⥤ Type u} {α : D₁ ⟶ D₂} (hinj : ∀ i : I, Function.Injective (α.app i))
    {c₁ : Cocone D₁} {c₂ : Cocone D₂} (hc₂ : IsColimit c₂) {α₀ : c₁.pt ⟶ c₂.pt}
    (hα : ∀ i, c₁.ι.app i ≫ α₀ = α.app i ≫ c₂.ι.app i)
    {i₁ i₂ : I} {x₁ : D₁.obj i₁} {x₂ : D₁.obj i₂}
    (h : α₀ (c₁.ι.app i₁ x₁) = α₀ (c₁.ι.app i₂ x₂)) :
    c₁.ι.app i₁ x₁ = c₁.ι.app i₂ x₂ := by
  have hEq : c₂.ι.app i₁ (α.app i₁ x₁) = c₂.ι.app i₂ (α.app i₂ x₂) := by
    have h₁ := ConcreteCategory.congr_hom (hα i₁) x₁
    have h₂ := ConcreteCategory.congr_hom (hα i₂) x₂
    simp only [types_comp_apply] at h₁ h₂
    exact h₁.symm.trans (h.trans h₂)
  obtain ⟨j, β₁, β₂, hβ⟩ := (IsConfluent.isColimit_eq_iff hc₂ _ _).1 hEq
  have hx : D₁.map β₁ x₁ = D₁.map β₂ x₂ := hinj j
    ((NatTrans.naturality_apply α β₁ x₁).trans (hβ.trans (NatTrans.naturality_apply α β₂ x₂).symm))
  calc
    c₁.ι.app i₁ x₁ = c₁.ι.app j (D₁.map β₁ x₁) := (ConcreteCategory.congr_hom (c₁.w β₁) x₁).symm
    _ = c₁.ι.app j (D₁.map β₂ x₂) := by rw [hx]
    _ = c₁.ι.app i₂ x₂ := ConcreteCategory.congr_hom (c₁.w β₂) x₂

private lemma isPullback_of_isColimit_of_isPullback
    {I : Type w} [Category.{w'} I] [IsConfluent I]
    {D₁ D₂ D₃ D₄ : I ⥤ Type u} {fst : D₁ ⟶ D₂} {snd : D₁ ⟶ D₃} {f : D₂ ⟶ D₄} {g : D₃ ⟶ D₄}
    (hpb : ∀ i : I, IsPullback (fst.app i) (snd.app i) (f.app i) (g.app i))
    (hinj : (∀ i : I, Function.Injective (fst.app i)) ∨
      (∀ i : I, Function.Injective (snd.app i)))
    {c₁ : Cocone D₁} {c₂ : Cocone D₂} {c₃ : Cocone D₃} {c₄ : Cocone D₄}
    (hc₁ : IsColimit c₁) (hc₂ : IsColimit c₂) (hc₃ : IsColimit c₃) (hc₄ : IsColimit c₄)
    {fst₀ : c₁.pt ⟶ c₂.pt} {snd₀ : c₁.pt ⟶ c₃.pt} {f₀ : c₂.pt ⟶ c₄.pt} {g₀ : c₃.pt ⟶ c₄.pt}
    (hfst : ∀ i, c₁.ι.app i ≫ fst₀ = fst.app i ≫ c₂.ι.app i)
    (hsnd : ∀ i, c₁.ι.app i ≫ snd₀ = snd.app i ≫ c₃.ι.app i)
    (hf : ∀ i, c₂.ι.app i ≫ f₀ = f.app i ≫ c₄.ι.app i)
    (hg : ∀ i, c₃.ι.app i ≫ g₀ = g.app i ≫ c₄.ι.app i) :
    IsPullback fst₀ snd₀ f₀ g₀ := by
  have hw : fst₀ ≫ f₀ = snd₀ ≫ g₀ := hc₁.hom_ext fun i ↦ by
    rw [← assoc, hfst, assoc, hf, ← assoc, (hpb i).w, assoc, ← hg, ← assoc, ← hsnd, assoc]
  rw [Types.isPullback_iff]
  refine ⟨hw, ?_, ?_⟩
  · intro u₁ u₂ ⟨hu₁, hu₂⟩
    obtain ⟨i₁, x₁, rfl⟩ := Types.jointly_surjective_of_isColimit hc₁ u₁
    obtain ⟨i₂, x₂, rfl⟩ := Types.jointly_surjective_of_isColimit hc₁ u₂
    rcases hinj with hfstInj | hsndInj
    · exact isColimit_ι_eq_of_injective hfstInj hc₂ hfst hu₁
    · exact isColimit_ι_eq_of_injective hsndInj hc₃ hsnd hu₂
  · intro v w hvw
    obtain ⟨i₁, y, rfl⟩ := Types.jointly_surjective_of_isColimit hc₂ v
    obtain ⟨i₂, z, rfl⟩ := Types.jointly_surjective_of_isColimit hc₃ w
    have hEq : c₄.ι.app i₁ (f.app i₁ y) = c₄.ι.app i₂ (g.app i₂ z) := by
      have h₁ := ConcreteCategory.congr_hom (hf i₁) y
      have h₂ := ConcreteCategory.congr_hom (hg i₂) z
      simp only [types_comp_apply] at h₁ h₂
      exact h₁.symm.trans (hvw.trans h₂)
    obtain ⟨j, β₁, β₂, hβ⟩ := (IsConfluent.isColimit_eq_iff hc₄ _ _).1 hEq
    obtain ⟨x, hx₁, hx₂⟩ := Types.exists_of_isPullback (hpb j) (D₂.map β₁ y) (D₃.map β₂ z)
      ((NatTrans.naturality_apply f β₁ y).trans
        (hβ.trans (NatTrans.naturality_apply g β₂ z).symm))
    refine ⟨c₁.ι.app j x, ?_, ?_⟩
    · exact (ConcreteCategory.congr_hom (hfst j) x).trans
        ((congrArg (c₂.ι.app j) hx₁).trans (ConcreteCategory.congr_hom (c₂.w β₁) y))
    · exact (ConcreteCategory.congr_hom (hsnd j) x).trans
        ((congrArg (c₃.ι.app j) hx₂).trans (ConcreteCategory.congr_hom (c₃.w β₂) z))

variable {I : Type w} [Category.{w'} I] {A : Type u₁} [Category.{v₁} A]

/-- Any cocone over a confluent diagram of taut functors `A ⥤ Type u` that is pointwise colimiting
in `Type u` has a taut cocone point. -/
theorem isTaut_of_isColimit_evaluation [IsConfluent I] {Φ : I ⥤ (A ⥤ Type u)} (c : Cocone Φ)
    (hc : ∀ X : A, IsColimit (((evaluation A (Type u)).obj X).mapCocone c))
    (hΦ : ∀ i : I, IsTaut (Φ.obj i)) : IsTaut c.pt where
  map_isPullback {P X Y Z fst snd f g} _ hp := by
    have hmono : Mono fst := hp.mono_fst_of_mono
    have hpb (i : I) : IsPullback ((Φ.obj i).map fst) ((Φ.obj i).map snd)
        ((Φ.obj i).map f) ((Φ.obj i).map g) :=
      have : IsTaut (Φ.obj i) := hΦ i; IsTaut.map_isPullback hp
    have hinj (i : I) : Function.Injective ((Φ.obj i).map fst) :=
      have : IsTaut (Φ.obj i) := hΦ i; injective_of_mono ((Φ.obj i).map fst)
    exact isPullback_of_isColimit_of_isPullback
      (fst := whiskerLeft Φ ((evaluation A (Type u)).map fst))
      (snd := whiskerLeft Φ ((evaluation A (Type u)).map snd))
      (f := whiskerLeft Φ ((evaluation A (Type u)).map f))
      (g := whiskerLeft Φ ((evaluation A (Type u)).map g))
      hpb (Or.inl hinj) (hc P) (hc X) (hc Y) (hc Z)
      (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp)

/-- Any natural transformation between pointwise colimiting cocones over confluent diagrams of
monomorphism-preserving functors `A ⥤ Type u` induced by levelwise taut transformations is taut. -/
theorem isTaut_colimMap_of_isColimit_evaluation [IsConfluent I] {Φ Ψ : I ⥤ (A ⥤ Type u)}
    [∀ i : I, (Φ.obj i).PreservesMonomorphisms] (t : Φ ⟶ Ψ)
    (cΦ : Cocone Φ) (cΨ : Cocone Ψ)
    (hcΦ : ∀ X : A, IsColimit (((evaluation A (Type u)).obj X).mapCocone cΦ))
    (hcΨ : ∀ X : A, IsColimit (((evaluation A (Type u)).obj X).mapCocone cΨ))
    (m : cΦ.pt ⟶ cΨ.pt) (hm : ∀ i : I, cΦ.ι.app i ≫ m = t.app i ≫ cΨ.ι.app i)
    (ht : ∀ i : I, IsTautNatTrans (t.app i)) : IsTautNatTrans m := by
  rw [isTautNatTrans_iff]
  intro X Y k _
  exact isPullback_of_isColimit_of_isPullback
    (fst := whiskerRight t ((evaluation A (Type u)).obj X))
    (snd := whiskerLeft Φ ((evaluation A (Type u)).map k))
    (f := whiskerLeft Ψ ((evaluation A (Type u)).map k))
    (g := whiskerRight t ((evaluation A (Type u)).obj Y))
    (fun i ↦ (ht i).isPullback k) (Or.inr fun i ↦ injective_of_mono ((Φ.obj i).map k))
    (hcΦ X) (hcΨ X) (hcΦ Y) (hcΨ Y)
    (fun i ↦ congr_app (hm i) X) (fun _ ↦ by simp) (fun _ ↦ by simp)
    (fun i ↦ congr_app (hm i) Y)

/-- If `Type u` has `I`-colimits and `I` is confluent, the colimit of a diagram of taut functors
`A ⥤ Type u` is taut. -/
theorem isTaut_colimit [IsConfluent I] [HasColimitsOfShape I (Type u)]
    (Φ : I ⥤ (A ⥤ Type u)) (hΦ : ∀ i : I, IsTaut (Φ.obj i)) : IsTaut (colimit Φ) :=
  isTaut_of_isColimit_evaluation (colimit.cocone Φ)
    (fun X ↦ isColimitOfPreserves ((evaluation A (Type u)).obj X) (colimit.isColimit Φ)) hΦ

/-- The property of being a taut functor `A ⥤ Type u` is closed under confluent colimits. -/
instance instIsClosedUnderColimitsOfShapeTaut [IsConfluent I] [HasColimitsOfShape I (Type u)] :
    ObjectProperty.IsClosedUnderColimitsOfShape (fun F : A ⥤ Type u ↦ IsTaut F) I :=
  ObjectProperty.IsClosedUnderColimitsOfShape.mk' fun _ ⟨Φ, hΦ⟩ ↦ isTaut_colimit Φ hΦ

/-- If `I` is confluent, `Type u` has `I`-colimits, each `Φ.obj i` preserves monomorphisms, and
each component `t.app i` is taut, then `colimMap t : colimit Φ ⟶ colimit Ψ` is taut. -/
theorem isTaut_colimMap [IsConfluent I] [HasColimitsOfShape I (Type u)]
    {Φ Ψ : I ⥤ (A ⥤ Type u)} [∀ i : I, (Φ.obj i).PreservesMonomorphisms] (t : Φ ⟶ Ψ)
    (ht : ∀ i : I, IsTautNatTrans (t.app i)) : IsTautNatTrans (colimMap t) :=
  isTaut_colimMap_of_isColimit_evaluation t (colimit.cocone Φ) (colimit.cocone Ψ)
    (fun X ↦ isColimitOfPreserves ((evaluation A (Type u)).obj X) (colimit.isColimit Φ))
    (fun X ↦ isColimitOfPreserves ((evaluation A (Type u)).obj X) (colimit.isColimit Ψ))
    (colimMap t) (fun i ↦ ι_colimMap t i) ht

/-- Functorial form of `isTaut_colimMap`: `colim.map t` is taut when `I` is confluent and each
`Φ.obj i` preserves monomorphisms. -/
theorem isTaut_colimit_map [IsConfluent I] [HasColimitsOfShape I (Type u)]
    {Φ Ψ : I ⥤ (A ⥤ Type u)} [∀ i : I, (Φ.obj i).PreservesMonomorphisms] (t : Φ ⟶ Ψ)
    (ht : ∀ i : I, IsTautNatTrans (t.app i)) : IsTautNatTrans (colim.map t) :=
  isTaut_colimMap t ht

end ConfluentColimitsOfTaut

section TautCocones

universe w w' v₁ u₁ u

private lemma eqvGen_nonempty_hom_of_colimitTypeRel
    {I : Type w} [Category.{w'} I] {G : I ⥤ Type u} {p q : Σ i : I, G.obj i}
    (h : Relation.EqvGen G.ColimitTypeRel p q) :
    Relation.EqvGen (fun i j : I ↦ Nonempty (i ⟶ j)) p.1 q.1 := by
  induction h with
  | rel _ _ hrel => obtain ⟨u, _⟩ := hrel; exact .rel _ _ ⟨u⟩
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

private lemma const_colimit_ι_eq_of_eqvGen
    {I : Type w} [Category.{w'} I] {A : Type u₁} [Category.{v₁} A]
    [HasColimitsOfShape I (Type u)] (F : A ⥤ Type u) (X : A) (x : F.obj X)
    {i₁ i₂ : I} (h : Relation.EqvGen (fun i j : I ↦ Nonempty (i ⟶ j)) i₁ i₂) :
    (colimit.ι ((Functor.const I).obj F) i₁).app X x =
      (colimit.ι ((Functor.const I).obj F) i₂).app X x := by
  induction h with
  | rel _ _ hu =>
    obtain ⟨u⟩ := hu
    simpa using (ConcreteCategory.congr_hom
      (congr_app (colimit.w ((Functor.const I).obj F) u) X) x).symm
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

variable {I : Type w} [Category.{w'} I] {A : Type u₁} [Category.{v₁} A]

/-- For any category `I` whose colimits exist in `Type u` and any functor `F : A ⥤ Type u`, the
canonical codiagonal `colimit ((Functor.const I).obj F) ⟶ F` is a cartesian natural
transformation. -/
theorem isCartesianNatTrans_codiag_const_colimit [HasColimitsOfShape I (Type u)]
    (F : A ⥤ Type u) :
    IsCartesianNatTrans (colimit.desc ((Functor.const I).obj F) ⟨F, 𝟙 _⟩) := by
  rw [isCartesianNatTrans_iff]
  intro A₀ A' f
  let codiag := colimit.desc ((Functor.const I).obj F) ⟨F, 𝟙 _⟩
  let hcA₀ := isColimitOfPreserves ((evaluation A (Type u)).obj A₀)
    (colimit.isColimit ((Functor.const I).obj F))
  let hcA' := isColimitOfPreserves ((evaluation A (Type u)).obj A')
    (colimit.isColimit ((Functor.const I).obj F))
  refine (Types.isPullback_iff _ _ _ _).2 ⟨(codiag.naturality f).symm, ?_, ?_⟩
  · intro u₁ u₂ ⟨hu₁, hu₂⟩
    obtain ⟨i₁, x₁, rfl⟩ := Types.jointly_surjective_of_isColimit hcA₀ u₁
    obtain ⟨i₂, x₂, rfl⟩ := Types.jointly_surjective_of_isColimit hcA₀ u₂
    have hdesc₁ : codiag.app A₀ ((colimit.ι ((Functor.const I).obj F) i₁).app A₀ x₁) = x₁ :=
      ConcreteCategory.congr_hom
        (congr_app (colimit.ι_desc (⟨F, 𝟙 _⟩ : Cocone ((Functor.const I).obj F)) i₁) A₀) x₁
    have hdesc₂ : codiag.app A₀ ((colimit.ι ((Functor.const I).obj F) i₂).app A₀ x₂) = x₂ :=
      ConcreteCategory.congr_hom
        (congr_app (colimit.ι_desc (⟨F, 𝟙 _⟩ : Cocone ((Functor.const I).obj F)) i₂) A₀) x₂
    have hx : x₁ = x₂ := hdesc₁.symm.trans (hu₁.trans hdesc₂)
    subst hx
    have hmap₁ := NatTrans.naturality_apply (colimit.ι ((Functor.const I).obj F) i₁) f x₁
    have hmap₂ := NatTrans.naturality_apply (colimit.ι ((Functor.const I).obj F) i₂) f x₁
    have hEqA' :
        (((evaluation A (Type u)).obj A').mapCocone
            (colimit.cocone ((Functor.const I).obj F))).ι.app i₁ (F.map f x₁) =
          (((evaluation A (Type u)).obj A').mapCocone
            (colimit.cocone ((Functor.const I).obj F))).ι.app i₂ (F.map f x₁) :=
      hmap₁.trans (hu₂.trans hmap₂.symm)
    let G := (Functor.const I).obj F ⋙ (evaluation A (Type u)).obj A'
    have hcTypes : (G.coconeTypesEquiv.symm (((evaluation A (Type u)).obj A').mapCocone
        (colimit.cocone ((Functor.const I).obj F)))).IsColimit :=
      (Types.isColimit_iff_coconeTypesIsColimit _).1 ⟨hcA'⟩
    have hColimEq : G.ιColimitType i₁ (F.map f x₁) = G.ιColimitType i₂ (F.map f x₁) := by
      rw [← hcTypes.equiv_symm_ι_apply, ← hcTypes.equiv_symm_ι_apply]
      exact congrArg hcTypes.equiv.symm hEqA'
    exact const_colimit_ι_eq_of_eqvGen F A₀ x₁
      (eqvGen_nonempty_hom_of_colimitTypeRel
        ((Functor.ιColimitType_eq_iff (F := G) _ _).1 hColimEq))
  · intro v u hvu
    obtain ⟨i, y, rfl⟩ := Types.jointly_surjective_of_isColimit hcA' u
    have hdesc : codiag.app A' ((colimit.ι ((Functor.const I).obj F) i).app A' y) = y :=
      ConcreteCategory.congr_hom
        (congr_app (colimit.ι_desc (⟨F, 𝟙 _⟩ : Cocone ((Functor.const I).obj F)) i) A') y
    refine ⟨(colimit.ι ((Functor.const I).obj F) i).app A₀ v,
      ConcreteCategory.congr_hom
        (congr_app (colimit.ι_desc (⟨F, 𝟙 _⟩ : Cocone ((Functor.const I).obj F)) i) A₀) v, ?_⟩
    exact (NatTrans.naturality_apply (colimit.ι ((Functor.const I).obj F) i) f v).symm.trans
      (congrArg ((colimit.ι ((Functor.const I).obj F) i).app A') (hvu.trans hdesc))

/-- For any category `I` whose colimits exist in `Type u` and any functor `F : A ⥤ Type u`, the
canonical codiagonal `colimit ((Functor.const I).obj F) ⟶ F` is taut. -/
theorem isTaut_codiag_const_colimit [HasColimitsOfShape I (Type u)] (F : A ⥤ Type u) :
    IsTautNatTrans (colimit.desc ((Functor.const I).obj F) ⟨F, 𝟙 _⟩) :=
  IsTautNatTrans.of_isCartesianNatTrans (isCartesianNatTrans_codiag_const_colimit F)

/-- Over a confluent category `I`, if `c : Cocone Φ` is a cocone in `A ⥤ Type u` whose legs
`c.ι.app i` are all taut, then the induced morphism `colimit.desc Φ c : colimit Φ ⟶ c.pt` is
taut. -/
theorem isTaut_colimit_desc_of_cocone [IsConfluent I] [HasColimitsOfShape I (Type u)]
    {Φ : I ⥤ (A ⥤ Type u)} (c : Cocone Φ) (hc : ∀ i : I, IsTautNatTrans (c.ι.app i)) :
    IsTautNatTrans (colimit.desc Φ c) := by
  rw [isTautNatTrans_iff]
  intro A₀ A' m _
  let γ := colimit.desc Φ c
  let hcA₀ := isColimitOfPreserves ((evaluation A (Type u)).obj A₀) (colimit.isColimit Φ)
  let hcA' := isColimitOfPreserves ((evaluation A (Type u)).obj A') (colimit.isColimit Φ)
  refine (Types.isPullback_iff _ _ _ _).2 ⟨(γ.naturality m).symm, ?_, ?_⟩
  · intro u₁ u₂ ⟨hu₁, hu₂⟩
    obtain ⟨i₁, x₁, rfl⟩ := Types.jointly_surjective_of_isColimit hcA₀ u₁
    obtain ⟨i₂, x₂, rfl⟩ := Types.jointly_surjective_of_isColimit hcA₀ u₂
    have hEqA' :
        (((evaluation A (Type u)).obj A').mapCocone (colimit.cocone Φ)).ι.app i₁
            ((Φ.obj i₁).map m x₁) =
          (((evaluation A (Type u)).obj A').mapCocone (colimit.cocone Φ)).ι.app i₂
            ((Φ.obj i₂).map m x₂) :=
      (NatTrans.naturality_apply (colimit.ι Φ i₁) m x₁).trans
        (hu₂.trans (NatTrans.naturality_apply (colimit.ι Φ i₂) m x₂).symm)
    obtain ⟨j, β₁, β₂, hβ⟩ := (IsConfluent.isColimit_eq_iff hcA' _ _).1 hEqA'
    have hmEq : (Φ.obj j).map m ((Φ.map β₁).app A₀ x₁) =
        (Φ.obj j).map m ((Φ.map β₂).app A₀ x₂) :=
      (NatTrans.naturality_apply (Φ.map β₁) m x₁).symm.trans
        (hβ.trans (NatTrans.naturality_apply (Φ.map β₂) m x₂))
    have hdesc₁ : (c.ι.app j).app A₀ ((Φ.map β₁).app A₀ x₁) =
        γ.app A₀ ((colimit.ι Φ i₁).app A₀ x₁) :=
      (ConcreteCategory.congr_hom (congr_app (c.w β₁) A₀) x₁).trans
        (ConcreteCategory.congr_hom (congr_app (colimit.ι_desc c i₁) A₀) x₁).symm
    have hdesc₂ : (c.ι.app j).app A₀ ((Φ.map β₂).app A₀ x₂) =
        γ.app A₀ ((colimit.ι Φ i₂).app A₀ x₂) :=
      (ConcreteCategory.congr_hom (congr_app (c.w β₂) A₀) x₂).trans
        (ConcreteCategory.congr_hom (congr_app (colimit.ι_desc c i₂) A₀) x₂).symm
    have hy : (Φ.map β₁).app A₀ x₁ = (Φ.map β₂).app A₀ x₂ :=
      Types.ext_of_isPullback ((hc j).isPullback m) (hdesc₁.trans (hu₁.trans hdesc₂.symm)) hmEq
    calc
      (colimit.ι Φ i₁).app A₀ x₁ = (colimit.ι Φ j).app A₀ ((Φ.map β₁).app A₀ x₁) :=
        (ConcreteCategory.congr_hom (congr_app (colimit.w Φ β₁) A₀) x₁).symm
      _ = (colimit.ι Φ j).app A₀ ((Φ.map β₂).app A₀ x₂) := by rw [hy]
      _ = (colimit.ι Φ i₂).app A₀ x₂ :=
        ConcreteCategory.congr_hom (congr_app (colimit.w Φ β₂) A₀) x₂
  · intro v u hvu
    obtain ⟨i, x, rfl⟩ := Types.jointly_surjective_of_isColimit hcA' u
    obtain ⟨x₀, hx₀₁, hx₀₂⟩ := Types.exists_of_isPullback ((hc i).isPullback m) v x
      (hvu.trans (ConcreteCategory.congr_hom (congr_app (colimit.ι_desc c i) A') x))
    refine ⟨(colimit.ι Φ i).app A₀ x₀,
      (ConcreteCategory.congr_hom (congr_app (colimit.ι_desc c i) A₀) x₀).trans hx₀₁, ?_⟩
    exact (NatTrans.naturality_apply (colimit.ι Φ i) m x₀).symm.trans
      (congrArg ((colimit.ι Φ i).app A') hx₀₂)

/-- Specialization of `isTaut_colimit_desc_of_cocone` to diagrams in `TautFunctorCat A (Type u)`. -/
theorem isTaut_colimit_desc_tautFunctorCat [IsConfluent I] [HasColimitsOfShape I (Type u)]
    (Φ : I ⥤ TautFunctorCat A (Type u)) (c : Cocone Φ) :
    IsTautNatTrans (colimit.desc (Φ ⋙ TautFunctorCat.forget) (TautFunctorCat.forget.mapCocone c)) :=
  isTaut_colimit_desc_of_cocone (TautFunctorCat.forget.mapCocone c) fun i ↦ (c.ι.app i).2

end TautCocones

section ConfluentColimitClosure

universe w w' v₁ u₁ u

variable {I : Type w} [Category.{w'} I] {A : Type u₁} [Category.{v₁} A]

/-- Over a confluent category `I`, if every transition transformation `Φ.map f` of a diagram
`Φ : I ⥤ (A ⥤ Type u)` is taut and `Φ.obj i₀` preserves monomorphisms, then the colimit
injection `colimit.ι Φ i₀` is taut. -/
theorem isTaut_colimit_ι_of_isConfluent [IsConfluent I] [HasColimitsOfShape I (Type u)]
    (Φ : I ⥤ (A ⥤ Type u)) (hΦmap : ∀ ⦃i j : I⦄ (f : i ⟶ j), IsTautNatTrans (Φ.map f)) (i₀ : I)
    [(Φ.obj i₀).PreservesMonomorphisms] : IsTautNatTrans (colimit.ι Φ i₀) := by
  rw [isTautNatTrans_iff]
  intro A₀ A₁ m _
  let hcA₀ := isColimitOfPreserves ((evaluation A (Type u)).obj A₀) (colimit.isColimit Φ)
  let hcA₁ := isColimitOfPreserves ((evaluation A (Type u)).obj A₁) (colimit.isColimit Φ)
  refine (Types.isPullback_iff _ _ _ _).2 ⟨((colimit.ι Φ i₀).naturality m).symm, ?_, ?_⟩
  · intro x₁ x₂ ⟨_, hx⟩
    exact injective_of_mono ((Φ.obj i₀).map m) hx
  · intro z x₀ hzx
    obtain ⟨i, y₀, rfl⟩ := Types.jointly_surjective_of_isColimit hcA₀ z
    have hEqA₁ :
        (((evaluation A (Type u)).obj A₁).mapCocone (colimit.cocone Φ)).ι.app i₀ x₀ =
          (((evaluation A (Type u)).obj A₁).mapCocone (colimit.cocone Φ)).ι.app i
            ((Φ.obj i).map m y₀) :=
      hzx.symm.trans (NatTrans.naturality_apply (colimit.ι Φ i) m y₀).symm
    obtain ⟨j, β, β', hβ⟩ := (IsConfluent.isColimit_eq_iff hcA₁ _ _).1 hEqA₁
    obtain ⟨w₀, hw₀₁, hw₀₂⟩ := Types.exists_of_isPullback ((hΦmap β).isPullback m)
      ((Φ.map β').app A₀ y₀) x₀ ((NatTrans.naturality_apply (Φ.map β') m y₀).symm.trans hβ.symm)
    refine ⟨w₀, ?_, hw₀₂⟩
    calc
      (colimit.ι Φ i₀).app A₀ w₀ = (colimit.ι Φ j).app A₀ ((Φ.map β).app A₀ w₀) :=
        (ConcreteCategory.congr_hom (congr_app (colimit.w Φ β) A₀) w₀).symm
      _ = (colimit.ι Φ j).app A₀ ((Φ.map β').app A₀ y₀) := by rw [hw₀₁]
      _ = (colimit.ι Φ i).app A₀ y₀ :=
        ConcreteCategory.congr_hom (congr_app (colimit.w Φ β') A₀) y₀

/-- Under `[IsConfluent I]` and `[HasColimitsOfShape I (Type u)]`, the forgetful functor
`TautFunctorCat.forget : TautFunctorCat A (Type u) ⥤ (A ⥤ Type u)` creates `I`-colimits. -/
noncomputable instance instCreatesColimitsOfShapeTautFunctorCatForget
    [IsConfluent I] [HasColimitsOfShape I (Type u)] :
    CreatesColimitsOfShape I
      (TautFunctorCat.forget : TautFunctorCat A (Type u) ⥤ (A ⥤ Type u)) where
  CreatesColimit {D} :=
    createsColimitOfReflectsIso' (colimit.isColimit (D ⋙ TautFunctorCat.forget))
      { liftedCocone :=
          { pt := ⟨colimit (D ⋙ TautFunctorCat.forget),
              isTaut_colimit (D ⋙ TautFunctorCat.forget) fun i ↦ (D.obj i).2⟩
            ι :=
              { app := fun i ↦
                  have : IsTaut ((D ⋙ TautFunctorCat.forget).obj i) := (D.obj i).2
                  ⟨colimit.ι (D ⋙ TautFunctorCat.forget) i,
                    isTaut_colimit_ι_of_isConfluent (D ⋙ TautFunctorCat.forget)
                      (fun _ _ f ↦ (D.map f).2) i⟩
                naturality := fun _ _ f ↦ Subtype.ext
                  ((colimit.w (D ⋙ TautFunctorCat.forget) f).trans (Category.comp_id _).symm) } }
        validLift := Iso.refl _
        makesColimit :=
          { desc := fun s ↦
              ⟨colimit.desc (D ⋙ TautFunctorCat.forget) (TautFunctorCat.forget.mapCocone s),
                isTaut_colimit_desc_tautFunctorCat D s⟩
            fac := fun s j ↦ Subtype.ext (colimit.ι_desc (TautFunctorCat.forget.mapCocone s) j)
            uniq := fun s _ hm ↦ Subtype.ext (colimit.hom_ext fun j ↦
              (congrArg Subtype.val (hm j)).trans
                (colimit.ι_desc (TautFunctorCat.forget.mapCocone s) j).symm) } }

/-- Under `[IsConfluent I]` and `[HasColimitsOfShape I (Type u)]`, `TautFunctorCat A (Type u)` has
all `I`-colimits. -/
instance instHasColimitsOfShapeTautFunctorCat
    [IsConfluent I] [HasColimitsOfShape I (Type u)] :
    HasColimitsOfShape I (TautFunctorCat A (Type u)) :=
  hasColimitsOfShape_of_hasColimitsOfShape_createsColimitsOfShape TautFunctorCat.forget

/-- Under `[IsConfluent I]` and `[HasColimitsOfShape I (Type u)]`, `TautFunctorCat.forget`
preserves `I`-colimits. -/
theorem preservesColimitsOfShape_tautFunctorCat_forget
    [IsConfluent I] [HasColimitsOfShape I (Type u)] :
    PreservesColimitsOfShape I
      (TautFunctorCat.forget : TautFunctorCat A (Type u) ⥤ (A ⥤ Type u)) :=
  inferInstance

end ConfluentColimitClosure

section FilteredColimits

universe w w' v₁ u₁ u

variable {I : Type w} [Category.{w'} I] {A : Type u₁} [Category.{v₁} A]

/-- Filtered (or empty) colimits of taut functors `A ⥤ Type u` are taut. -/
theorem isTaut_colimit_of_isFilteredOrEmpty [IsFilteredOrEmpty I]
    [HasColimitsOfShape I (Type u)] (Φ : I ⥤ (A ⥤ Type u))
    (hΦ : ∀ i : I, IsTaut (Φ.obj i)) : IsTaut (colimit Φ) := by
  have := isConfluent_of_isFilteredOrEmpty I
  exact isTaut_colimit Φ hΦ

/-- Colimit injections of a filtered (or empty) diagram with taut transition maps are taut at any
object preserving monomorphisms. -/
theorem isTaut_colimit_ι_of_isFilteredOrEmpty [IsFilteredOrEmpty I]
    [HasColimitsOfShape I (Type u)] (Φ : I ⥤ (A ⥤ Type u))
    (hΦmap : ∀ ⦃i j : I⦄ (f : i ⟶ j), IsTautNatTrans (Φ.map f)) (i₀ : I)
    [(Φ.obj i₀).PreservesMonomorphisms] : IsTautNatTrans (colimit.ι Φ i₀) := by
  have := isConfluent_of_isFilteredOrEmpty I
  exact isTaut_colimit_ι_of_isConfluent Φ hΦmap i₀

/-- `TautFunctorCat A (Type u)` has all colimits of filtered (or empty) shapes whose colimits exist
in `Type u`. -/
theorem hasColimitsOfShape_tautFunctorCat_of_isFilteredOrEmpty [IsFilteredOrEmpty I]
    [HasColimitsOfShape I (Type u)] :
    HasColimitsOfShape I (TautFunctorCat A (Type u)) := by
  have := isConfluent_of_isFilteredOrEmpty I
  infer_instance

end FilteredColimits

section GroupQuotients

universe w v₁ u₁ u

variable {G : Type w} [Group G] {A : Type u₁} [Category.{v₁} A]

/-- For a group `G` and any diagram `Φ : SingleObj G ⥤ (A ⥤ Type u)` whose underlying functor
`Φ.obj (SingleObj.star G)` is taut, the colimit `colimit Φ` is taut. -/
theorem isTaut_colimit_singleObj (Φ : SingleObj G ⥤ (A ⥤ Type u))
    (hΦ : IsTaut (Φ.obj (SingleObj.star G))) : IsTaut (colimit Φ) := by
  have := isConfluent_of_groupoid (SingleObj G)
  exact isTaut_colimit Φ fun x ↦ by rwa [Subsingleton.elim x (SingleObj.star G)]

/-- For a group `G` and a diagram `Φ : SingleObj G ⥤ (A ⥤ Type u)` whose underlying functor
preserves monomorphisms, the colimit projection `colimit.ι Φ x` is taut. -/
theorem isTaut_colimit_ι_singleObj (Φ : SingleObj G ⥤ (A ⥤ Type u))
    [(Φ.obj (SingleObj.star G)).PreservesMonomorphisms] (x : SingleObj G) :
    IsTautNatTrans (colimit.ι Φ x) := by
  have := isConfluent_of_groupoid (SingleObj G)
  have hpx : (Φ.obj x).PreservesMonomorphisms := by
    rwa [Subsingleton.elim x (SingleObj.star G)]
  exact isTaut_colimit_ι_of_isConfluent Φ
    (fun _ _ f ↦ IsTautNatTrans.of_isIso (Φ.map f)) x

/-- The diagram `SingleObj G ⥤ (A ⥤ Type u)` associated to a group action `ρ : G →* Aut F` of `G`
by natural automorphisms on `F : A ⥤ Type u`. -/
def singleObjFunctorOfAction (F : A ⥤ Type u) (ρ : G →* Aut F) : SingleObj G ⥤ (A ⥤ Type u) :=
  SingleObj.functor (Aut.toEnd.comp ρ)

/-- Explicit definition of `singleObjFunctorOfAction`. -/
theorem singleObjFunctorOfAction_def (F : A ⥤ Type u) (ρ : G →* Aut F) :
    singleObjFunctorOfAction F ρ = SingleObj.functor (Aut.toEnd.comp ρ) := rfl

@[simp] lemma singleObjFunctorOfAction_obj (F : A ⥤ Type u) (ρ : G →* Aut F) (x : SingleObj G) :
    (singleObjFunctorOfAction F ρ).obj x = F := by rfl

@[simp] lemma singleObjFunctorOfAction_map (F : A ⥤ Type u) (ρ : G →* Aut F)
    {x y : SingleObj G} (g : x ⟶ y) :
    (singleObjFunctorOfAction F ρ).map g = (ρ g).asIso.hom := by rfl

/-- The quotient functor `F / G : A ⥤ Type u` of `F : A ⥤ Type u` by a group action
`ρ : G →* Aut F`, defined as the colimit of `singleObjFunctorOfAction F ρ`. -/
noncomputable def groupQuotientFunctor (F : A ⥤ Type u) (ρ : G →* Aut F) : A ⥤ Type u :=
  colimit (singleObjFunctorOfAction F ρ)

/-- Explicit definition of `groupQuotientFunctor`. -/
theorem groupQuotientFunctor_def (F : A ⥤ Type u) (ρ : G →* Aut F) :
    groupQuotientFunctor F ρ = colimit (singleObjFunctorOfAction F ρ) := rfl

/-- The canonical quotient natural transformation `F ⟶ groupQuotientFunctor F ρ`. -/
noncomputable def groupQuotientProj (F : A ⥤ Type u) (ρ : G →* Aut F) :
    F ⟶ groupQuotientFunctor F ρ :=
  colimit.ι (singleObjFunctorOfAction F ρ) (SingleObj.star G)

/-- Explicit definition of `groupQuotientProj`. -/
theorem groupQuotientProj_def (F : A ⥤ Type u) (ρ : G →* Aut F) :
    groupQuotientProj F ρ = colimit.ι (singleObjFunctorOfAction F ρ) (SingleObj.star G) := rfl

/-- `groupQuotientProj F ρ` coequalizes the action of every `g : G`. -/
@[reassoc] theorem aut_hom_comp_groupQuotientProj (F : A ⥤ Type u) (ρ : G →* Aut F) (g : G) :
    (ρ g).asIso.hom ≫ groupQuotientProj F ρ = groupQuotientProj F ρ :=
  colimit.w (singleObjFunctorOfAction F ρ) (g : SingleObj.star G ⟶ SingleObj.star G)

/-- Pointwise invariance of `groupQuotientProj F ρ` under `ρ g`. -/
@[simp] lemma groupQuotientProj_aut_apply (F : A ⥤ Type u) (ρ : G →* Aut F) (g : G) (X : A)
    (x : F.obj X) :
    (groupQuotientProj F ρ).app X ((ρ g).asIso.hom.app X x) = (groupQuotientProj F ρ).app X x :=
  ConcreteCategory.congr_hom (congr_app (aut_hom_comp_groupQuotientProj F ρ g) X) x

/-- The quotient of a taut functor `F : A ⥤ Type u` by a group action `ρ : G →* Aut F` is taut. -/
theorem isTaut_groupQuotientFunctor (F : A ⥤ Type u) [IsTaut F] (ρ : G →* Aut F) :
    IsTaut (groupQuotientFunctor F ρ) :=
  isTaut_colimit_singleObj (singleObjFunctorOfAction F ρ) ‹IsTaut F›

/-- Tautness instance for `groupQuotientFunctor F ρ`. -/
instance instIsTautGroupQuotientFunctor (F : A ⥤ Type u) [IsTaut F] (ρ : G →* Aut F) :
    IsTaut (groupQuotientFunctor F ρ) := isTaut_groupQuotientFunctor F ρ

/-- The canonical projection `F ⟶ groupQuotientFunctor F ρ` is taut whenever `F` preserves
monomorphisms (in particular whenever `F` is taut). -/
theorem isTaut_groupQuotientProj (F : A ⥤ Type u) [F.PreservesMonomorphisms] (ρ : G →* Aut F) :
    IsTautNatTrans (groupQuotientProj F ρ) := by
  have : ((singleObjFunctorOfAction F ρ).obj (SingleObj.star G)).PreservesMonomorphisms :=
    ‹F.PreservesMonomorphisms›
  exact isTaut_colimit_ι_singleObj (singleObjFunctorOfAction F ρ) (SingleObj.star G)

/-- Bundle a natural family of `G`-actions on `F.obj X` (`X : A`) as a group homomorphism
`G →* Aut F`. -/
def autHomOfMulAction (F : A ⥤ Type u) [∀ X : A, MulAction G (F.obj X)]
    (hsmul : ∀ ⦃X Y : A⦄ (f : X ⟶ Y) (g : G) (x : F.obj X), F.map f (g • x) = g • F.map f x) :
    G →* Aut F where
  toFun g := Aut.of
    { hom := { app := fun _ ↦ ↾(g • ·), naturality := fun _ _ f ↦ by ext x; simp [hsmul f g x] }
      inv := { app := fun _ ↦ ↾(g⁻¹ • ·), naturality := fun _ _ f ↦ by ext x; simp [hsmul f g⁻¹ x] }
      hom_inv_id := by ext X x; simp [inv_smul_smul]
      inv_hom_id := by ext X x; simp [smul_inv_smul] }
  map_one' := by ext X x; simp [one_smul]
  map_mul' g h := by ext X x; simp [mul_smul]

@[simp] lemma autHomOfMulAction_apply_hom_app (F : A ⥤ Type u) [∀ X : A, MulAction G (F.obj X)]
    (hsmul : ∀ ⦃X Y : A⦄ (f : X ⟶ Y) (g : G) (x : F.obj X), F.map f (g • x) = g • F.map f x)
    (g : G) (X : A) (x : F.obj X) :
    (autHomOfMulAction F hsmul g).asIso.hom.app X x = g • x := by simp [autHomOfMulAction]

@[simp] lemma autHomOfMulAction_apply_inv_app (F : A ⥤ Type u) [∀ X : A, MulAction G (F.obj X)]
    (hsmul : ∀ ⦃X Y : A⦄ (f : X ⟶ Y) (g : G) (x : F.obj X), F.map f (g • x) = g • F.map f x)
    (g : G) (X : A) (x : F.obj X) :
    (autHomOfMulAction F hsmul g).asIso.inv.app X x = g⁻¹ • x := by simp [autHomOfMulAction]

/-- The pointwise left `G`-action on `F.obj X` induced by `ρ : G →* Aut F`. -/
@[instance_reducible]
def mulActionOfAut (F : A ⥤ Type u) (ρ : G →* Aut F) (X : A) : MulAction G (F.obj X) where
  smul g x := (ρ g).asIso.hom.app X x
  one_smul x := ConcreteCategory.congr_hom
    (congr_app (congrArg (Iso.hom ∘ Aut.asIso) ρ.map_one) X) x
  mul_smul g h x := ConcreteCategory.congr_hom
    (congr_app (congrArg (Iso.hom ∘ Aut.asIso) (ρ.map_mul g h)) X) x

/-- Explicit evaluation of `mulActionOfAut`. -/
lemma mulActionOfAut_smul (F : A ⥤ Type u) (ρ : G →* Aut F) (X : A) (g : G) (x : F.obj X) :
    @SMul.smul G (F.obj X) (mulActionOfAut F ρ X).toSMul g x = (ρ g).asIso.hom.app X x := rfl

/-- Pointwise equivalence between the orbit quotient `Quotient (MulAction.orbitRel G (F.obj X))`
and `(groupQuotientFunctor F ρ).obj X` for any `MulAction G (F.obj X)` compatible with `ρ`. -/
noncomputable def groupQuotientEquiv (F : A ⥤ Type u) (ρ : G →* Aut F) (X : A)
    [MulAction G (F.obj X)] (hρ : ∀ (g : G) (x : F.obj X), (ρ g).asIso.hom.app X x = g • x) :
    Quotient (MulAction.orbitRel G (F.obj X)) ≃ (groupQuotientFunctor F ρ).obj X :=
  let hcX := isColimitOfPreserves ((evaluation A (Type u)).obj X)
    (colimit.isColimit (singleObjFunctorOfAction F ρ))
  let s : Cocone (singleObjFunctorOfAction F ρ ⋙ (evaluation A (Type u)).obj X) :=
    { pt := Quotient (MulAction.orbitRel G (F.obj X))
      ι := { app := fun _ ↦ ↾Quotient.mk (MulAction.orbitRel G (F.obj X))
             naturality := fun _ _ g ↦ by
               ext x
               change Quotient.mk (MulAction.orbitRel G (F.obj X))
                 ((ρ g).asIso.hom.app X x) = Quotient.mk (MulAction.orbitRel G (F.obj X)) x
               rw [hρ g x]; exact MulAction.orbitRel.Quotient.quotient_smul_eq } }
  { toFun := Quotient.lift ((groupQuotientProj F ρ).app X) fun a b hab ↦ by
      obtain ⟨g, rfl⟩ := hab
      change (groupQuotientProj F ρ).app X (g • b) = (groupQuotientProj F ρ).app X b
      rw [← hρ g b]; exact groupQuotientProj_aut_apply F ρ g X b
    invFun := hcX.desc s
    left_inv := Quotient.ind fun x ↦ ConcreteCategory.congr_hom (hcX.fac s (SingleObj.star G)) x
    right_inv := fun z ↦ by
      obtain ⟨u, x, rfl⟩ := Types.jointly_surjective_of_isColimit hcX z
      rw [Subsingleton.elim u (SingleObj.star G)]
      have hfac : hcX.desc s (((evaluation A (Type u)).obj X).mapCocone
          (colimit.cocone (singleObjFunctorOfAction F ρ)) |>.ι.app (SingleObj.star G) x) = ⟦x⟧ :=
        ConcreteCategory.congr_hom (hcX.fac s (SingleObj.star G)) x
      exact (congrArg (Quotient.lift ((groupQuotientProj F ρ).app X) _) hfac).trans rfl }

@[simp] lemma groupQuotientEquiv_mk (F : A ⥤ Type u) (ρ : G →* Aut F) (X : A)
    [MulAction G (F.obj X)] (hρ : ∀ (g : G) (x : F.obj X), (ρ g).asIso.hom.app X x = g • x)
    (x : F.obj X) : groupQuotientEquiv F ρ X hρ ⟦x⟧ = (groupQuotientProj F ρ).app X x := by rfl

@[simp] lemma groupQuotientEquiv_symm_proj (F : A ⥤ Type u) (ρ : G →* Aut F) (X : A)
    [MulAction G (F.obj X)] (hρ : ∀ (g : G) (x : F.obj X), (ρ g).asIso.hom.app X x = g • x)
    (x : F.obj X) :
    (groupQuotientEquiv F ρ X hρ).symm ((groupQuotientProj F ρ).app X x) = ⟦x⟧ := by
  rw [← groupQuotientEquiv_mk F ρ X hρ x, Equiv.symm_apply_apply]

/-- Naturality of `groupQuotientEquiv` with respect to morphisms `f : X ⟶ Y` in `A`. -/
lemma groupQuotientEquiv_naturality (F : A ⥤ Type u) (ρ : G →* Aut F) {X Y : A} (f : X ⟶ Y)
    [MulAction G (F.obj X)] [MulAction G (F.obj Y)]
    (hρX : ∀ (g : G) (x : F.obj X), (ρ g).asIso.hom.app X x = g • x)
    (hρY : ∀ (g : G) (y : F.obj Y), (ρ g).asIso.hom.app Y y = g • y) (x : F.obj X) :
    (groupQuotientFunctor F ρ).map f (groupQuotientEquiv F ρ X hρX ⟦x⟧) =
      groupQuotientEquiv F ρ Y hρY ⟦F.map f x⟧ := by
  rw [groupQuotientEquiv_mk, groupQuotientEquiv_mk]
  exact (NatTrans.naturality_apply (groupQuotientProj F ρ) f x).symm

/-- Pointwise orbit-quotient equivalence for `groupQuotientFunctor F ρ` equipped directly with
`mulActionOfAut F ρ X`. -/
noncomputable def groupQuotientObjEquiv (F : A ⥤ Type u) (ρ : G →* Aut F) (X : A) :
    @Quotient (F.obj X) (@MulAction.orbitRel G (F.obj X) _ (mulActionOfAut F ρ X)) ≃
      (groupQuotientFunctor F ρ).obj X :=
  @groupQuotientEquiv G _ A _ F ρ X (mulActionOfAut F ρ X) fun _ _ ↦ rfl

@[simp] lemma groupQuotientObjEquiv_mk (F : A ⥤ Type u) (ρ : G →* Aut F) (X : A) (x : F.obj X) :
    groupQuotientObjEquiv F ρ X
        (@Quotient.mk (F.obj X) (@MulAction.orbitRel G (F.obj X) _ (mulActionOfAut F ρ X)) x) =
      (groupQuotientProj F ρ).app X x := by rfl

@[simp] lemma groupQuotientObjEquiv_symm_proj (F : A ⥤ Type u) (ρ : G →* Aut F) (X : A)
    (x : F.obj X) :
    (groupQuotientObjEquiv F ρ X).symm ((groupQuotientProj F ρ).app X x) =
      @Quotient.mk (F.obj X) (@MulAction.orbitRel G (F.obj X) _ (mulActionOfAut F ρ X)) x := by
  rw [← groupQuotientObjEquiv_mk F ρ X x, Equiv.symm_apply_apply]

end GroupQuotients

section CounterexamplesSharpness

private noncomputable abbrev cexBoolDomG : Bool ⥤ Type 0 where
  obj b := Bool.casesOn b Bool PUnit
  map {a b} h := match a, b with
    | false, false => 𝟙 _ | false, true => ↾fun _ ↦ PUnit.unit | true, true => 𝟙 _
    | true, false => False.elim (absurd (leOfHom h) (by decide))
  map_id a := by cases a <;> rfl
  map_comp {a b c} f g := by match a, b, c with
    | false, false, false | false, false, true | false, true, true | true, true, true => rfl
    | true, false, _ => exact False.elim (absurd (leOfHom f) (by decide))
    | false, true, false => exact False.elim (absurd (leOfHom g) (by decide))

private noncomputable abbrev cexBoolAutG : Equiv.Perm Bool →* Aut cexBoolDomG where
  toFun σ := Aut.of
    { hom := { app := fun b ↦ match b with | false => ↾fun z ↦ σ z | true => 𝟙 _
               naturality := fun a b f ↦ by
                 cases a <;> cases b <;>
                   first | rfl | exact False.elim (absurd (leOfHom f) (by decide)) }
      inv := { app := fun b ↦ match b with | false => ↾fun z ↦ σ⁻¹ z | true => 𝟙 _
               naturality := fun a b f ↦ by
                 cases a <;> cases b <;>
                   first | rfl | exact False.elim (absurd (leOfHom f) (by decide)) }
      hom_inv_id := by ext b z; cases b <;> simp
      inv_hom_id := by ext b z; cases b <;> simp }
  map_one' := by ext b z; cases b <;> simp
  map_mul' _ _ := by ext b z; cases b <;> simp

/-- Hypothesis-sharpness benchmark for `isTaut_colimMap`: over the confluent groupoid
`SingleObj (Equiv.Perm Bool)`, there exist diagrams `Φ, Ψ` of non-monomorphism-preserving functors
`Bool ⥤ Type 0` and a levelwise taut natural transformation `t : Φ ⟶ Ψ` whose induced colimit
morphism `colimMap t` is not taut. -/
theorem exists_not_isTaut_colimMap_without_preservesMonomorphisms :
    ∃ (Φ Ψ : SingleObj (Equiv.Perm Bool) ⥤ (Bool ⥤ Type 0)) (t : Φ ⟶ Ψ),
      (∀ i, IsTautNatTrans (t.app i)) ∧ ¬ IsTautNatTrans (colimMap t) := by
  let domF : Bool ⥤ Type 0 :=
    { obj := fun b ↦ Bool.casesOn b (Bool × Bool) Bool
      map := fun {a b} h ↦ match a, b with
        | false, false => 𝟙 _ | false, true => ↾_root_.Prod.snd | true, true => 𝟙 _
        | true, false => False.elim (absurd (leOfHom h) (by decide))
      map_id := fun a ↦ by cases a <;> rfl
      map_comp := fun {a b c} f g ↦ by match a, b, c with
        | false, false, false | false, false, true | false, true, true | true, true, true => rfl
        | true, false, _ => exact False.elim (absurd (leOfHom f) (by decide))
        | false, true, false => exact False.elim (absurd (leOfHom g) (by decide)) }
  let ρF : Equiv.Perm Bool →* Aut domF :=
    { toFun := fun σ ↦ Aut.of
        { hom := { app := fun b ↦ match b with
                     | false => ↾fun p ↦ (σ p.1, σ p.2) | true => ↾fun z ↦ σ z
                   naturality := fun a b f ↦ by
                     cases a <;> cases b <;>
                       first | rfl | exact False.elim (absurd (leOfHom f) (by decide)) }
          inv := { app := fun b ↦ match b with
                     | false => ↾fun p ↦ (σ⁻¹ p.1, σ⁻¹ p.2) | true => ↾fun z ↦ σ⁻¹ z
                   naturality := fun a b f ↦ by
                     cases a <;> cases b <;>
                       first | rfl | exact False.elim (absurd (leOfHom f) (by decide)) }
          hom_inv_id := by ext b z; cases b <;> simp
          inv_hom_id := by ext b z; cases b <;> simp }
      map_one' := by ext b z; cases b <;> simp
      map_mul' := fun _ _ ↦ by ext b z; cases b <;> simp }
  let Φ := singleObjFunctorOfAction domF ρF
  let Ψ := singleObjFunctorOfAction cexBoolDomG cexBoolAutG
  let α : domF ⟶ cexBoolDomG :=
    { app := fun b ↦ match b with | false => ↾_root_.Prod.fst | true => ↾fun _ ↦ PUnit.unit
      naturality := fun a b f ↦ by
        cases a <;> cases b <;>
          first | rfl | exact False.elim (absurd (leOfHom f) (by decide)) }
  let t : Φ ⟶ Ψ := SingleObj.natTrans α fun _ ↦ by ext b z; cases b <;> rfl
  refine ⟨Φ, Ψ, t, fun _ ↦ ?_, fun ht ↦ ?_⟩
  · rw [isTautNatTrans_iff]
    intro a b m _
    cases a <;> cases b
    · rw [Subsingleton.elim m (𝟙 false)]; exact IsPullback.of_vert_isIso ⟨by simp⟩
    · exact (Types.isPullback_iff _ _ _ _).2
        ⟨rfl, fun _ _ ⟨h₁, h₂⟩ ↦ Prod.ext h₁ h₂, fun x y _ ↦ ⟨(x, y), rfl, rfl⟩⟩
    · exact False.elim (absurd (leOfHom m) (by decide))
    · rw [Subsingleton.elim m (𝟙 true)]; exact IsPullback.of_vert_isIso ⟨by simp⟩
  · have hconf := isConfluent_of_groupoid (SingleObj (Equiv.Perm Bool))
    let m : false ⟶ true := homOfLE (by decide)
    let p₁ : domF.obj false := (true, true)
    let p₂ : domF.obj false := (true, false)
    let u₁ := (groupQuotientProj domF ρF).app false p₁
    let u₂ := (groupQuotientProj domF ρF).app false p₂
    have h₁ : (colimMap t).app false u₁ = (colimMap t).app false u₂ :=
      (ConcreteCategory.congr_hom (congr_app
        (ι_colimMap t (SingleObj.star (Equiv.Perm Bool))) false) p₁).trans
        (ConcreteCategory.congr_hom (congr_app
          (ι_colimMap t (SingleObj.star (Equiv.Perm Bool))) false) p₂).symm
    have h₂ : (colimit Φ).map m u₁ = (colimit Φ).map m u₂ := by
      have hL := (NatTrans.naturality_apply (groupQuotientProj domF ρF) m p₁).symm
      have hR := (NatTrans.naturality_apply (groupQuotientProj domF ρF) m p₂).symm
      have hSwap := groupQuotientProj_aut_apply domF ρF (Equiv.swap true false) true
        (true : domF.obj true)
      have hSwap' : (groupQuotientProj domF ρF).app true (false : domF.obj true) =
          (groupQuotientProj domF ρF).app true (true : domF.obj true) := by
        simpa [ρF] using hSwap
      exact hL.trans (hSwap'.symm.trans hR.symm)
    have hEq : u₁ = u₂ := Types.ext_of_isPullback (ht.isPullback m) h₁ h₂
    let hcFalse := isColimitOfPreserves ((evaluation Bool (Type 0)).obj false) (colimit.isColimit Φ)
    obtain ⟨w, σ₁, σ₂, hσ⟩ := (IsConfluent.isColimit_eq_iff hcFalse p₁ p₂).1 hEq
    have hw : w = SingleObj.star (Equiv.Perm Bool) := Subsingleton.elim _ _
    subst hw
    let π₁ : Equiv.Perm Bool := Quiver.SingleObj.toHom.symm σ₁
    let π₂ : Equiv.Perm Bool := Quiver.SingleObj.toHom.symm σ₂
    have hσ' : (π₁ true, π₁ true) = (π₂ true, π₂ false) := hσ
    exact Bool.false_ne_true (π₂.injective
      ((congrArg _root_.Prod.fst hσ').symm.trans (congrArg _root_.Prod.snd hσ'))).symm

/-- Hypothesis-sharpness benchmark for `isTaut_colimit_ι_of_isConfluent`: without
`[(Φ.obj i₀).PreservesMonomorphisms]`, a colimit injection over a confluent groupoid with levelwise
isomorphic (hence taut) transition maps need not be taut. -/
theorem exists_not_isTaut_colimit_ι_without_preservesMonomorphisms :
    ∃ (Φ : SingleObj (Equiv.Perm Bool) ⥤ (Bool ⥤ Type 0)) (i₀ : SingleObj (Equiv.Perm Bool)),
      (∀ ⦃i j⦄ (f : i ⟶ j), IsTautNatTrans (Φ.map f)) ∧ ¬ IsTautNatTrans (colimit.ι Φ i₀) := by
  let Φ := singleObjFunctorOfAction cexBoolDomG cexBoolAutG
  refine ⟨Φ, SingleObj.star (Equiv.Perm Bool), fun _ _ f ↦ IsTautNatTrans.of_isIso (Φ.map f),
    fun ht ↦ ?_⟩
  let m : false ⟶ true := homOfLE (by decide)
  have hSwap := groupQuotientProj_aut_apply cexBoolDomG cexBoolAutG (Equiv.swap true false) false
    (true : cexBoolDomG.obj false)
  have h₁ : (groupQuotientProj cexBoolDomG cexBoolAutG).app false (true : cexBoolDomG.obj false) =
      (groupQuotientProj cexBoolDomG cexBoolAutG).app false (false : cexBoolDomG.obj false) := by
    simpa using hSwap.symm
  have h₂ : cexBoolDomG.map m (true : cexBoolDomG.obj false) =
      cexBoolDomG.map m (false : cexBoolDomG.obj false) := rfl
  exact Bool.false_ne_true (Types.ext_of_isPullback (ht.isPullback m) h₁ h₂).symm

end CounterexamplesSharpness

section CoproductsOfTaut

universe w v₁ u₁ u

variable {A : Type u₁} [Category.{v₁} A]

private lemma isCartesianNatTrans_colimit_ι_discrete {ι : Type w}
    [HasColimitsOfShape (Discrete ι) (Type u)] (Φ : Discrete ι ⥤ (A ⥤ Type u))
    (i : Discrete ι) : IsCartesianNatTrans (colimit.ι Φ i) := by
  rcases i with ⟨i⟩
  rw [isCartesianNatTrans_iff]
  intro X Y f
  let hcX := isColimitOfPreserves ((evaluation A (Type u)).obj X) (colimit.isColimit Φ)
  let hcY := isColimitOfPreserves ((evaluation A (Type u)).obj Y) (colimit.isColimit Φ)
  refine (Types.isPullback_iff _ _ _ _).2
    ⟨((colimit.ι Φ (Discrete.mk i)).naturality f).symm, ?_, ?_⟩
  · intro x₁ x₂ ⟨hx, _⟩
    obtain ⟨k, β₁, β₂, hβ⟩ := (IsConfluent.isColimit_eq_iff hcX x₁ x₂).1 hx
    rcases k with ⟨k⟩
    have h₁ : i = k := Discrete.eq_of_hom β₁
    subst h₁
    rw [Subsingleton.elim β₁ (𝟙 (Discrete.mk i)), Subsingleton.elim β₂ (𝟙 (Discrete.mk i))] at hβ
    simpa using hβ
  · intro z y hzy
    obtain ⟨j, x, rfl⟩ := Types.jointly_surjective_of_isColimit hcX z
    rcases j with ⟨j⟩
    have hEqY :
        (((evaluation A (Type u)).obj Y).mapCocone (colimit.cocone Φ)).ι.app (Discrete.mk j)
            ((Φ.obj (Discrete.mk j)).map f x) =
          (((evaluation A (Type u)).obj Y).mapCocone (colimit.cocone Φ)).ι.app (Discrete.mk i) y :=
      (NatTrans.naturality_apply (colimit.ι Φ (Discrete.mk j)) f x).trans hzy
    obtain ⟨k, β₁, β₂, hβ⟩ := (IsConfluent.isColimit_eq_iff hcY _ _).1 hEqY
    rcases k with ⟨k⟩
    have hj : j = k := Discrete.eq_of_hom β₁
    have hi : i = k := Discrete.eq_of_hom β₂
    subst hj hi
    rw [Subsingleton.elim β₁ (𝟙 _), Subsingleton.elim β₂ (𝟙 _)] at hβ
    refine ⟨x, rfl, ?_⟩
    simpa using hβ

/-- Every coproduct injection `Sigma.ι F i : F i ⟶ ∐ F` in `A ⥤ Type u` is a cartesian natural
transformation, without any hypothesis on the summands `F j`. -/
theorem isCartesianNatTrans_sigma_ι {ι : Type w} [HasColimitsOfShape (Discrete ι) (Type u)]
    (F : ι → A ⥤ Type u) (i : ι) : IsCartesianNatTrans (Sigma.ι F i) :=
  isCartesianNatTrans_colimit_ι_discrete (Discrete.functor F) ⟨i⟩

/-- Every coproduct injection `Sigma.ι F i : F i ⟶ ∐ F` in `A ⥤ Type u` is taut. -/
theorem isTaut_sigma_ι {ι : Type w} [HasColimitsOfShape (Discrete ι) (Type u)]
    (F : ι → A ⥤ Type u) (i : ι) : IsTautNatTrans (Sigma.ι F i) :=
  IsTautNatTrans.of_isCartesianNatTrans (isCartesianNatTrans_sigma_ι F i)

/-- A coproduct `∐ F` of functors `A ⥤ Type u` is taut if and only if every summand `F i` is
taut. -/
theorem isTaut_sigma_iff {ι : Type w} [HasColimitsOfShape (Discrete ι) (Type u)]
    (F : ι → A ⥤ Type u) : IsTaut (∐ F) ↔ ∀ i : ι, IsTaut (F i) :=
  ⟨fun _ i ↦ IsTaut.of_natTrans (Sigma.ι F i) (isTaut_sigma_ι F i),
    fun h ↦ isTaut_colimit (Discrete.functor F) fun ⟨i⟩ ↦ h i⟩

/-- The left binary coproduct injection `coprod.inl : F ⟶ F ⨿ G` in `A ⥤ Type u` is cartesian. -/
theorem isCartesianNatTrans_coprod_inl (F G : A ⥤ Type u) :
    IsCartesianNatTrans (coprod.inl : F ⟶ F ⨿ G) :=
  isCartesianNatTrans_colimit_ι_discrete (pair F G) ⟨WalkingPair.left⟩

/-- The right binary coproduct injection `coprod.inr : G ⟶ F ⨿ G` in `A ⥤ Type u` is cartesian. -/
theorem isCartesianNatTrans_coprod_inr (F G : A ⥤ Type u) :
    IsCartesianNatTrans (coprod.inr : G ⟶ F ⨿ G) :=
  isCartesianNatTrans_colimit_ι_discrete (pair F G) ⟨WalkingPair.right⟩

/-- The left binary coproduct injection `coprod.inl : F ⟶ F ⨿ G` in `A ⥤ Type u` is taut. -/
theorem isTaut_coprod_inl (F G : A ⥤ Type u) : IsTautNatTrans (coprod.inl : F ⟶ F ⨿ G) :=
  IsTautNatTrans.of_isCartesianNatTrans (isCartesianNatTrans_coprod_inl F G)

/-- The right binary coproduct injection `coprod.inr : G ⟶ F ⨿ G` in `A ⥤ Type u` is taut. -/
theorem isTaut_coprod_inr (F G : A ⥤ Type u) : IsTautNatTrans (coprod.inr : G ⟶ F ⨿ G) :=
  IsTautNatTrans.of_isCartesianNatTrans (isCartesianNatTrans_coprod_inr F G)

/-- A binary coproduct `F ⨿ G` in `A ⥤ Type u` is taut if and only if both `F` and `G` are taut. -/
theorem isTaut_coprod_iff (F G : A ⥤ Type u) : IsTaut (F ⨿ G) ↔ IsTaut F ∧ IsTaut G :=
  ⟨fun _ ↦ ⟨IsTaut.of_natTrans coprod.inl (isTaut_coprod_inl F G),
      IsTaut.of_natTrans coprod.inr (isTaut_coprod_inr F G)⟩,
    fun ⟨hF, hG⟩ ↦ isTaut_colimit (pair F G) (by rintro ⟨_ | _⟩; exacts [hF, hG])⟩

end CoproductsOfTaut

section ConnectedTautDecomposition

universe v₁ u₁ u

variable {A : Type u₁} [Category.{v₁} A] [HasTerminal A]

/-- For any functor `F : A ⥤ Type u` on a category `A` with a terminal object, each fiber
subfunctor inclusion `(fiberSubfunctor F i).ι` is a cartesian natural transformation. -/
theorem isCartesianNatTrans_fiberSubfunctor_ι (F : A ⥤ Type u) (i : F.obj (⊤_ A)) :
    IsCartesianNatTrans (fiberSubfunctor F i).ι := by
  rw [← ι_sumDecompIso_inv F i]
  exact (isCartesianNatTrans_sigma_ι (fun j : F.obj (⊤_ A) ↦ (fiberSubfunctor F j).toFunctor)
    i).comp (IsCartesianNatTrans.of_isIso _)

/-- For any functor `F : A ⥤ Type u` on a category `A` with a terminal object, each fiber
subfunctor inclusion `(fiberSubfunctor F i).ι` is taut. -/
theorem isTaut_fiberSubfunctor_ι (F : A ⥤ Type u) (i : F.obj (⊤_ A)) :
    IsTautNatTrans (fiberSubfunctor F i).ι :=
  IsTautNatTrans.of_isCartesianNatTrans (isCartesianNatTrans_fiberSubfunctor_ι F i)

/-- Every fiber subfunctor `(fiberSubfunctor F i).toFunctor` of a taut functor `F : A ⥤ Type u` on
a category `A` with a terminal object is taut. -/
theorem isTaut_fiberSubfunctor (F : A ⥤ Type u) [IsTaut F] (i : F.obj (⊤_ A)) :
    IsTaut (fiberSubfunctor F i).toFunctor :=
  IsTaut.of_natTrans (fiberSubfunctor F i).ι (isTaut_fiberSubfunctor_ι F i)

/-- Tautness instance for `(fiberSubfunctor F i).toFunctor`. -/
instance instIsTautFiberSubfunctor (F : A ⥤ Type u) [IsTaut F] (i : F.obj (⊤_ A)) :
    IsTaut (fiberSubfunctor F i).toFunctor :=
  isTaut_fiberSubfunctor F i

/-- On a category `A` with a terminal object, every taut functor `F : A ⥤ Type u` decomposes via
`sumDecompIso F` as the coproduct over `F.obj (⊤_ A)` of its fiber subfunctors, each of which is
both connected and taut. -/
theorem taut_sumDecomp_connected (F : A ⥤ Type u) [IsTaut F] :
    (∀ i : F.obj (⊤_ A),
      IsConnectedTypes (fiberSubfunctor F i).toFunctor ∧
        IsTaut (fiberSubfunctor F i).toFunctor) ∧
      Nonempty (F ≅ ∐ fun i : F.obj (⊤_ A) ↦ (fiberSubfunctor F i).toFunctor) :=
  ⟨fun i ↦ ⟨isConnectedTypes_fiberSubfunctor F i, isTaut_fiberSubfunctor F i⟩, ⟨sumDecompIso F⟩⟩

/-- Every taut functor `F : A ⥤ Type u` on a category `A` with a terminal object is naturally
isomorphic to a coproduct of connected taut functors. -/
theorem exists_iso_sigma_connected_isTaut (F : A ⥤ Type u) [IsTaut F] :
    ∃ (ι : Type u) (G : ι → A ⥤ Type u),
      (∀ i : ι, IsConnectedTypes (G i) ∧ IsTaut (G i)) ∧ Nonempty (F ≅ ∐ G) :=
  ⟨F.obj (⊤_ A), fun i ↦ (fiberSubfunctor F i).toFunctor,
    (taut_sumDecomp_connected F).1, (taut_sumDecomp_connected F).2⟩

end ConnectedTautDecomposition

end Papers.arxiv_2407_21129
