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
public import Papers.arxiv_2408_07039.CategoryStructure
public import Papers.arxiv_2408_07039.Pushouts
public import Mathlib.CategoryTheory.RegularCategory.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.RegularMono
import Mathlib.CategoryTheory.Limits.Opposites

/-!
# Coregularity of Separated Metric Compact Hausdorff Spaces

This module formalizes the second half of Section 4 of Abbadini–Hofmann (*Barr-coexactness for
metric compact Hausdorff spaces*, arXiv:2408.07039) under standard Lean axioms:

* **Proposition 4.5 (`p:rmono=emb`)**: a morphism in `MetCHSep` is a regular monomorphism if and
  only if it is an embedding (`isRegularMono_iff_isEmbedding`).
* **Proposition 4.6 (`p:epi=surj`)**: a morphism in `MetCHSep` is an epimorphism if and only if
  it is surjective (`epi_iff_surjective`).
* **Corollary 4.7 (`c:pushout-reg-mono-is-reg-mono`)**: in `MetCHSep`, the pushout of a regular
  monomorphism along any morphism is a regular monomorphism (`isRegularMono_of_isPushout`).
* **Theorem 4.8 (`t:regular`)**: the opposite category `MetCHSepᵒᵖ` is regular
  (`regular_metCHSep_op`).
-/

public section

namespace Papers.arxiv_2408_07039

open CategoryTheory CategoryTheory.Limits
open scoped ENNReal

universe u

/-! ### Proposition 4.5 (`p:rmono=emb`): Regular monomorphisms coincide with embeddings -/

/-- An isomorphism in `MetCHSep` preserves distances. -/
private theorem dist_eq_of_iso {X Y : MetCHSep.{u}} (e : X ≅ Y) (x₁ x₂ : X) :
    Y.dist (e.hom x₁) (e.hom x₂) = X.dist x₁ x₂ := by
  refine le_antisymm (e.hom.dist_le x₁ x₂) ?_
  have h1 : e.inv (e.hom x₁) = x₁ := congrArg (fun k : X ⟶ X => k x₁) e.hom_inv_id
  have h2 : e.inv (e.hom x₂) = x₂ := congrArg (fun k : X ⟶ X => k x₂) e.hom_inv_id
  calc X.dist x₁ x₂ = X.dist (e.inv (e.hom x₁)) (e.inv (e.hom x₂)) := by rw [h1, h2]
    _ ≤ Y.dist (e.hom x₁) (e.hom x₂) := e.inv.dist_le _ _

/-- Proposition 4.5 (`p:rmono=emb`): a morphism in `MetCHSep` is a regular monomorphism if and
only if it is an embedding. -/
theorem isRegularMono_iff_isEmbedding {X Y : MetCHSep.{u}} (f : X ⟶ Y) :
    IsRegularMono f ↔ MetCHSep.IsEmbedding f := by
  constructor
  · intro hf
    let rm : RegularMono f := IsRegularMono.getStruct f
    let A : Set Y := {y : Y | rm.left y = rm.right y}
    have hA : IsClosed A := isClosed_eq rm.left.continuous rm.right.continuous
    let inc : Y.closedSubspace A hA ⟶ Y := Y.closedSubspaceIncl A hA
    have hinc_w : inc ≫ rm.left = inc ≫ rm.right :=
      MetCHSep.Hom.ext fun a => by
        change rm.left (Y.closedSubspaceIncl A hA a) = rm.right (Y.closedSubspaceIncl A hA a)
        rw [Y.closedSubspaceIncl_apply A hA a]
        exact a.2
    let toSub : X ⟶ Y.closedSubspace A hA :=
      Y.closedSubspaceLift A hA f fun x =>
        congrArg (fun k : X ⟶ rm.Z => k x) rm.w
    let fromSub : Y.closedSubspace A hA ⟶ X := Fork.IsLimit.lift rm.isLimit inc hinc_w
    have hto : toSub ≫ inc = f := Y.closedSubspaceLift_comp_incl A hA f _
    have hfrom : fromSub ≫ f = inc := Fork.IsLimit.lift_ι rm.isLimit
    have hhom_inv : toSub ≫ fromSub = 𝟙 X := by
      refine rm.isLimit.hom_ext fun j => ?_
      cases j with
      | zero =>
        change (toSub ≫ fromSub) ≫ f = 𝟙 X ≫ f
        rw [Category.assoc, hfrom, hto, Category.id_comp]
      | one =>
        change (toSub ≫ fromSub) ≫ (f ≫ rm.left) = 𝟙 X ≫ (f ≫ rm.left)
        rw [← Category.assoc, Category.assoc toSub fromSub f, hfrom, hto, Category.id_comp]
    have hinv_hom : fromSub ≫ toSub = 𝟙 (Y.closedSubspace A hA) := by
      refine MetCHSep.Hom.ext fun a => Subtype.ext ?_
      rw [← Y.closedSubspaceIncl_apply A hA ((fromSub ≫ toSub) a),
        ← Y.closedSubspaceIncl_apply A hA ((𝟙 (Y.closedSubspace A hA)) a)]
      have hcomp : (fromSub ≫ toSub) ≫ inc = inc := by
        rw [Category.assoc, hto, hfrom]
      exact congrArg (fun k : Y.closedSubspace A hA ⟶ Y => k a) hcomp
    let e : X ≅ Y.closedSubspace A hA :=
      { hom := toSub, inv := fromSub, hom_inv_id := hhom_inv, inv_hom_id := hinv_hom }
    refine MetCHSep.isEmbedding_of_dist_eq fun x₁ x₂ => ?_
    have h1 : f x₁ = inc (e.hom x₁) := (congrArg (fun k : X ⟶ Y => k x₁) hto).symm
    have h2 : f x₂ = inc (e.hom x₂) := (congrArg (fun k : X ⟶ Y => k x₂) hto).symm
    rw [h1, h2]
    have hinc : MetCHSep.IsEmbedding inc := MetCHSep.isEmbedding_closedSubspaceIncl Y A hA
    rw [MetCHSep.isEmbedding_iff_dist_eq.mp hinc, dist_eq_of_iso e]
  · intro hf
    have hpo : IsPushout f f (pushoutInl f hf f) (pushoutInr f hf f) :=
      isPushout_pushoutObj f hf f
    have hpb : IsPullback f f (pushoutInl f hf f) (pushoutInr f hf f) :=
      isPullback_of_isPushout_embeddings hf hf hpo
    have hw : f ≫ pushoutInl f hf f = f ≫ pushoutInr f hf f := hpo.w
    refine ⟨⟨{
      Z := pushoutObj f hf f
      left := pushoutInl f hf f
      right := pushoutInr f hf f
      w := hw
      isLimit := Fork.IsLimit.mk _
        (fun s => hpb.lift s.ι s.ι s.condition)
        (fun s => hpb.lift_fst s.ι s.ι s.condition)
        (fun s m hm => hpb.hom_ext
          (by rw [hpb.lift_fst]; exact hm)
          (by rw [hpb.lift_snd]; exact hm)) }⟩⟩

/-! ### Proposition 4.6 (`p:epi=surj`): Epimorphisms coincide with surjections -/

/-- A morphism that is both an epimorphism and a regular monomorphism is an isomorphism. -/
private theorem isIso_of_epi_of_isRegularMono {C : Type*} [Category C] {X Y : C} (f : X ⟶ Y)
    [Epi f] [IsRegularMono f] : IsIso f := by
  let rm : RegularMono f := IsRegularMono.getStruct f
  have hlr : rm.left = rm.right := (cancel_epi f).mp rm.w
  let s : Y ⟶ X := Fork.IsLimit.lift rm.isLimit (𝟙 Y)
    (by rw [Category.id_comp, Category.id_comp, hlr])
  have hsf : s ≫ f = 𝟙 Y := Fork.IsLimit.lift_ι rm.isLimit
  have hfs : f ≫ s = 𝟙 X :=
    (cancel_mono f).mp (by rw [Category.assoc, hsf, Category.comp_id, Category.id_comp])
  exact ⟨⟨s, hfs, hsf⟩⟩

/-- Proposition 4.6 (`p:epi=surj`): a morphism in `MetCHSep` is an epimorphism if and only if it
is surjective. -/
theorem epi_iff_surjective {X Y : MetCHSep.{u}} (f : X ⟶ Y) :
    Epi f ↔ Function.Surjective f := by
  constructor
  · intro hEpi
    have hfac : MetCHSep.imageProj f ≫ MetCHSep.imageIncl f = f :=
      MetCHSep.imageProj_comp_imageIncl f
    have : Epi (MetCHSep.imageIncl f) := by
      have : Epi (MetCHSep.imageProj f ≫ MetCHSep.imageIncl f) := hfac.symm ▸ hEpi
      exact epi_of_epi (MetCHSep.imageProj f) (MetCHSep.imageIncl f)
    have : IsRegularMono (MetCHSep.imageIncl f) :=
      (isRegularMono_iff_isEmbedding _).mpr (MetCHSep.isEmbedding_imageIncl f)
    have hIso : IsIso (MetCHSep.imageIncl f) := isIso_of_epi_of_isRegularMono _
    have hSurjInc : Function.Surjective (MetCHSep.imageIncl f) := fun y =>
      ⟨inv (MetCHSep.imageIncl f) y, by
        have h := congrArg (fun k : Y ⟶ Y => k y) (IsIso.inv_hom_id (MetCHSep.imageIncl f))
        exact h⟩
    have hSurjProj : Function.Surjective (MetCHSep.imageProj f) :=
      MetCHSep.surjective_imageProj f
    intro y
    obtain ⟨z, hz⟩ := hSurjInc y
    obtain ⟨x, hx⟩ := hSurjProj z
    refine ⟨x, ?_⟩
    have hfx : f x = MetCHSep.imageIncl f (MetCHSep.imageProj f x) :=
      (congrArg (fun k : X ⟶ Y => k x) hfac).symm
    rw [hfx, hx, hz]
  · intro hSurj
    refine ⟨fun {Z} g₁ g₂ h => MetCHSep.Hom.ext fun y => ?_⟩
    obtain ⟨x, rfl⟩ := hSurj y
    exact congrArg (fun k : X ⟶ Z => k x) h

/-! ### Corollary 4.7 (`c:pushout-reg-mono-is-reg-mono`): Pushouts preserve regular monos -/

/-- Corollary 4.7 (`c:pushout-reg-mono-is-reg-mono`): in `MetCHSep`, the pushout of a regular
monomorphism `i : A ⟶ X` along any morphism `f : A ⟶ B` is a regular monomorphism. -/
theorem isRegularMono_of_isPushout {A X B P : MetCHSep.{u}} {i : A ⟶ X} {f : A ⟶ B}
    {j : B ⟶ P} {g : X ⟶ P} [hi : IsRegularMono i] (hP : IsPushout f i j g) :
    IsRegularMono j :=
  (isRegularMono_iff_isEmbedding j).mpr
    (isEmbedding_of_isPushout ((isRegularMono_iff_isEmbedding i).mp hi) hP)

/-- Symmetric form of Corollary 4.7 (`c:pushout-reg-mono-is-reg-mono`): in a pushout square
`IsPushout i f g j`, if `i` is a regular monomorphism then `j` is a regular monomorphism. -/
theorem isRegularMono_of_isPushout_right {A X B P : MetCHSep.{u}} {i : A ⟶ X} {f : A ⟶ B}
    {g : X ⟶ P} {j : B ⟶ P} [hi : IsRegularMono i] (hP : IsPushout i f g j) :
    IsRegularMono j :=
  isRegularMono_of_isPushout (hi := hi) hP.flip

/-! ### Theorem 4.8 (`t:regular`): `MetCHSepᵒᵖ` is a regular category -/

/-- Theorem 4.8 (`t:regular`): the opposite category `MetCHSepᵒᵖ` is regular (i.e. `MetCHSep` is
coregular). -/
instance regular_metCHSep_op : Regular MetCHSep.{u}ᵒᵖ :=
  have : HasLimits MetCHSep.{u}ᵒᵖ := hasLimits_op_of_hasColimits
  have : HasColimits MetCHSep.{u}ᵒᵖ := hasColimits_op_of_hasLimits
  { toHasFiniteLimits := inferInstance
    hasCoequalizer_of_isKernelPair := fun _ => inferInstance
    regularEpiIsStableUnderBaseChange :=
      { of_isPullback := fun hpb hg => by
          have hg' : IsRegularEpi _ := hg
          have : IsRegularMono _ := (isRegularMono_unop_iff_isRegularEpi _).mpr hg'
          have hpo := hpb.unop
          have hreg : IsRegularMono _ := isRegularMono_of_isPushout hpo
          exact (isRegularMono_unop_iff_isRegularEpi _).mp hreg } }

end Papers.arxiv_2408_07039
