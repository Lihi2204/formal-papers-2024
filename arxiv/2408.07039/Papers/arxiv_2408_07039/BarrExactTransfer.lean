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
public import PaperLib.CategoryTheory.RegularCategory.SemiAbelian
public import Mathlib.Order.Category.Preord
import Mathlib.CategoryTheory.Adjunction.Opposites

/-!
# Barr-Exactness Transfer, Left Adjoints, and Non-Coexactness of Preorders

This module formalizes three ingredients from Abbadini–Hofmann (*Barr-coexactness for metric
compact Hausdorff spaces*, arXiv:2408.07039) under standard Lean axioms:

* **General Barr-exactness transfer (Section 6)**: if `J : E ⥤ F` is fully faithful and admits
  both a left adjoint `L ⊣ J` and a right adjoint `J ⊣ R`, then Barr-exactness of `F` transfers
  to `E` (`isBarrExact_of_fullyFaithful_left_right_adjoint`). Dually, Barr-coexactness transfers
  along any fully faithful inclusion with both adjoints
  (`isBarrExact_op_of_fullyFaithful_left_right_adjoint`).
* **Explicit left adjoints (Remarks 2.7 and 2.8)**: constructive left adjoints
  `SymMetCHSep.leftAdjointFunctor ⊣ SymMetCHSep.toMetCHSepFunctor` and
  `PosComp.leftAdjointFunctor ⊣ PosComp.toMetCHSepFunctor` via suprema of continuous submetrics.
* **Preorders are not Barr-coexact (Example 5.17)**: the two inclusions from a singleton preorder
  into the indiscrete two-element preorder form an internal equivalence relation in `Preordᵒᵖ`
  which is not a kernel pair (`not_isBarrExact_preord_op`).
-/

public section

namespace Papers.arxiv_2408_07039

open CategoryTheory CategoryTheory.Limits Topology Set Filter
open scoped ENNReal

universe u v u₁ u₂ v₁ v₂

/-! ### Part 1: Barr-exactness transfer along a fully faithful functor with both adjoints -/

section BarrExactTransfer

variable {E : Type u₁} [Category.{v₁} E] {F : Type u₂} [Category.{v₂} F]

/-- A right adjoint preserves pullback squares. -/
private theorem isPullback_map_of_isRightAdjoint {J : E ⥤ F} {L : F ⥤ E} (adjL : L ⊣ J)
    {P X Y Z : E} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback fst snd f g) :
    IsPullback (J.map fst) (J.map snd) (J.map f) (J.map g) := by
  have hw : J.map fst ≫ J.map f = J.map snd ≫ J.map g := by
    simp only [← J.map_comp, h.w]
  refine IsPullback.of_isLimit (c := PullbackCone.mk (J.map fst) (J.map snd) hw) ?_
  refine PullbackCone.IsLimit.mk hw
    (fun s => adjL.homEquiv s.pt P (h.lift
      ((adjL.homEquiv s.pt X).symm s.fst)
      ((adjL.homEquiv s.pt Y).symm s.snd)
      (by
        rw [← adjL.homEquiv_naturality_right_symm, ← adjL.homEquiv_naturality_right_symm,
          s.condition])))
    (fun s => by
      rw [← adjL.homEquiv_naturality_right, h.lift_fst, Equiv.apply_symm_apply])
    (fun s => by
      rw [← adjL.homEquiv_naturality_right, h.lift_snd, Equiv.apply_symm_apply])
    (fun s m hm₁ hm₂ => by
      apply (adjL.homEquiv s.pt P).symm.injective
      rw [Equiv.symm_apply_apply]
      refine h.hom_ext ?_ ?_
      · rw [h.lift_fst, ← adjL.homEquiv_naturality_right_symm, hm₁]
      · rw [h.lift_snd, ← adjL.homEquiv_naturality_right_symm, hm₂])

/-- A fully faithful functor reflects pullback squares. -/
private theorem isPullback_of_map_fullyFaithful (J : E ⥤ F) [J.Full] [J.Faithful]
    {P X Y Z : E} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback (J.map fst) (J.map snd) (J.map f) (J.map g)) :
    IsPullback fst snd f g := by
  have hw : fst ≫ f = snd ≫ g := J.map_injective (by simpa only [J.map_comp] using h.w)
  refine IsPullback.of_isLimit (c := PullbackCone.mk fst snd hw) ?_
  refine PullbackCone.IsLimit.mk hw
    (fun s => J.preimage (h.lift (J.map s.fst) (J.map s.snd)
      (by simp only [← J.map_comp, s.condition])))
    (fun s => J.map_injective (by simp only [J.map_comp, J.map_preimage, h.lift_fst]))
    (fun s => J.map_injective (by simp only [J.map_comp, J.map_preimage, h.lift_snd]))
    (fun s m hm₁ hm₂ => J.map_injective (by
      rw [J.map_preimage]
      refine h.hom_ext ?_ ?_
      · rw [h.lift_fst, ← J.map_comp, hm₁]
      · rw [h.lift_snd, ← J.map_comp, hm₂]))

/-- A left adjoint preserves coequalizer coforks. -/
private noncomputable def isColimit_map_cofork_of_isLeftAdjoint {J : E ⥤ F} {R : F ⥤ E}
    (adjR : J ⊣ R) {Z X Q : E} {g₁ g₂ : Z ⟶ X} {q : X ⟶ Q} {w : g₁ ≫ q = g₂ ≫ q}
    (hc : IsColimit (Cofork.ofπ q w)) :
    IsColimit (Cofork.ofπ (f := J.map g₁) (g := J.map g₂) (J.map q)
      (by rw [← J.map_comp, ← J.map_comp, w])) :=
  Cofork.IsColimit.mk _
    (fun s =>
      have hcond : g₁ ≫ adjR.homEquiv X s.pt s.π = g₂ ≫ adjR.homEquiv X s.pt s.π := by
        rw [← adjR.homEquiv_naturality_left, ← adjR.homEquiv_naturality_left, s.condition]
      (adjR.homEquiv Q s.pt).symm (hc.desc (Cofork.ofπ (adjR.homEquiv X s.pt s.π) hcond)))
    (fun s => by
      have hcond : g₁ ≫ adjR.homEquiv X s.pt s.π = g₂ ≫ adjR.homEquiv X s.pt s.π := by
        rw [← adjR.homEquiv_naturality_left, ← adjR.homEquiv_naturality_left, s.condition]
      change J.map q ≫
        (adjR.homEquiv Q s.pt).symm (hc.desc (Cofork.ofπ (adjR.homEquiv X s.pt s.π) hcond)) = s.π
      rw [← adjR.homEquiv_naturality_left_symm]
      have hdesc : q ≫ hc.desc (Cofork.ofπ (adjR.homEquiv X s.pt s.π) hcond) =
          adjR.homEquiv X s.pt s.π := Cofork.IsColimit.π_desc hc
      rw [hdesc, Equiv.symm_apply_apply])
    (fun s m hm => by
      have hcond : g₁ ≫ adjR.homEquiv X s.pt s.π = g₂ ≫ adjR.homEquiv X s.pt s.π := by
        rw [← adjR.homEquiv_naturality_left, ← adjR.homEquiv_naturality_left, s.condition]
      apply (adjR.homEquiv Q s.pt).injective
      rw [Equiv.apply_symm_apply]
      refine Cofork.IsColimit.hom_ext hc ?_
      change q ≫ adjR.homEquiv Q s.pt m =
        q ≫ hc.desc (Cofork.ofπ (adjR.homEquiv X s.pt s.π) hcond)
      have hdesc : q ≫ hc.desc (Cofork.ofπ (adjR.homEquiv X s.pt s.π) hcond) =
          adjR.homEquiv X s.pt s.π := Cofork.IsColimit.π_desc hc
      rw [hdesc, ← adjR.homEquiv_naturality_left]
      exact congrArg (adjR.homEquiv X s.pt) hm)

/-- A fully faithful functor reflects coequalizer coforks. -/
private noncomputable def isColimit_cofork_of_map_fullyFaithful (J : E ⥤ F) [J.Full] [J.Faithful]
    {Z X Q : E} {g₁ g₂ : Z ⟶ X} {q : X ⟶ Q} {w : g₁ ≫ q = g₂ ≫ q}
    (hc : IsColimit (Cofork.ofπ (f := J.map g₁) (g := J.map g₂) (J.map q)
      (by rw [← J.map_comp, ← J.map_comp, w]))) :
    IsColimit (Cofork.ofπ q w) :=
  Cofork.IsColimit.mk _
    (fun s => J.preimage (hc.desc (Cofork.ofπ (f := J.map g₁) (g := J.map g₂) (J.map s.π)
      (by rw [← J.map_comp, ← J.map_comp, s.condition]))))
    (fun s => J.map_injective (by
      change J.map (q ≫ J.preimage (hc.desc (Cofork.ofπ (f := J.map g₁) (g := J.map g₂)
        (J.map s.π) _))) = J.map s.π
      rw [J.map_comp, J.map_preimage]
      exact Cofork.IsColimit.π_desc hc))
    (fun s m hm => J.map_injective (by
      rw [J.map_preimage]
      refine Cofork.IsColimit.hom_ext hc ?_
      change J.map q ≫ J.map m =
        J.map q ≫ hc.desc (Cofork.ofπ (f := J.map g₁) (g := J.map g₂) (J.map s.π) _)
      have hdesc : J.map q ≫ hc.desc (Cofork.ofπ (f := J.map g₁) (g := J.map g₂) (J.map s.π)
          (by rw [← J.map_comp, ← J.map_comp, s.condition])) = J.map s.π :=
        Cofork.IsColimit.π_desc hc
      rw [hdesc, ← J.map_comp]
      exact congrArg J.map hm))

/-- If `L ⊣ J` with `J` fully faithful, then each counit component `adjL.counit.app A` is an
isomorphism. -/
private theorem isIso_counit_app_of_full_faithful {J : E ⥤ F} [J.Full] [J.Faithful]
    {L : F ⥤ E} (adjL : L ⊣ J) (A : E) :
    IsIso (adjL.counit.app A) := by
  let uA : A ⟶ L.obj (J.obj A) := J.preimage (adjL.unit.app (J.obj A))
  refine ⟨⟨uA, ?_, ?_⟩⟩
  · apply (adjL.homEquiv (J.obj A) (L.obj (J.obj A))).injective
    change adjL.unit.app (J.obj A) ≫ J.map (adjL.counit.app A ≫ uA) =
      adjL.unit.app (J.obj A) ≫ J.map (𝟙 (L.obj (J.obj A)))
    rw [J.map_comp, J.map_id, ← Category.assoc, adjL.right_triangle_components]
    simp [uA]
  · apply J.map_injective
    change J.map (uA ≫ adjL.counit.app A) = J.map (𝟙 A)
    rw [J.map_comp, J.map_id, J.map_preimage, adjL.right_triangle_components]

/-- If `L ⊣ J` with `J` fully faithful and `(J.map g₁, J.map g₂)` has a coequalizer in `F`,
then `(g₁, g₂)` has a coequalizer in `E`. -/
private theorem hasCoequalizer_of_hasCoequalizer_map {J : E ⥤ F} [J.Full] [J.Faithful]
    {L : F ⥤ E} (adjL : L ⊣ J) {Z X : E} (g₁ g₂ : Z ⟶ X)
    [HasCoequalizer (J.map g₁) (J.map g₂)] :
    HasCoequalizer g₁ g₂ := by
  have : ∀ A : E, IsIso (adjL.counit.app A) := isIso_counit_app_of_full_faithful adjL
  let q : J.obj X ⟶ coequalizer (J.map g₁) (J.map g₂) := coequalizer.π (J.map g₁) (J.map g₂)
  let hc : IsColimit (Cofork.ofπ q (coequalizer.condition (J.map g₁) (J.map g₂))) :=
    coequalizerIsCoequalizer (J.map g₁) (J.map g₂)
  let q' : X ⟶ L.obj (coequalizer (J.map g₁) (J.map g₂)) :=
    inv (adjL.counit.app X) ≫ L.map q
  have hnat (u : Z ⟶ X) : u ≫ inv (adjL.counit.app X) =
      inv (adjL.counit.app Z) ≫ L.map (J.map u) := by
    rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
    exact (adjL.counit.naturality u).symm
  have hw' : g₁ ≫ q' = g₂ ≫ q' := by
    dsimp only [q']
    rw [← Category.assoc, hnat g₁, Category.assoc, ← L.map_comp,
      coequalizer.condition (J.map g₁) (J.map g₂), L.map_comp, ← Category.assoc, ← hnat g₂,
      Category.assoc]
  have hc' : IsColimit (Cofork.ofπ q' hw') := by
    refine Cofork.IsColimit.mk _
      (fun s => (adjL.homEquiv _ s.pt).symm (hc.desc (Cofork.ofπ (f := J.map g₁) (g := J.map g₂)
        (J.map s.π) (by rw [← J.map_comp, ← J.map_comp, s.condition]))))
      (fun s => ?_)
      (fun s m hm => ?_)
    · change (inv (adjL.counit.app X) ≫ L.map q) ≫
        (adjL.homEquiv _ s.pt).symm (hc.desc (Cofork.ofπ (f := J.map g₁) (g := J.map g₂)
          (J.map s.π) (by rw [← J.map_comp, ← J.map_comp, s.condition]))) = s.π
      rw [Category.assoc, Adjunction.homEquiv_symm_apply, ← L.map_comp_assoc]
      have hdesc : q ≫ hc.desc (Cofork.ofπ (f := J.map g₁) (g := J.map g₂) (J.map s.π)
          (by rw [← J.map_comp, ← J.map_comp, s.condition])) = J.map s.π :=
        Cofork.IsColimit.π_desc hc
      rw [hdesc]
      change inv (adjL.counit.app X) ≫ (J ⋙ L).map s.π ≫ adjL.counit.app s.pt = s.π
      rw [adjL.counit.naturality s.π]
      simp
    · apply (adjL.homEquiv _ s.pt).injective
      rw [Equiv.apply_symm_apply]
      refine Cofork.IsColimit.hom_ext hc ?_
      change q ≫ adjL.homEquiv _ s.pt m =
        q ≫ hc.desc (Cofork.ofπ (f := J.map g₁) (g := J.map g₂) (J.map s.π)
          (by rw [← J.map_comp, ← J.map_comp, s.condition]))
      have hdesc : q ≫ hc.desc (Cofork.ofπ (f := J.map g₁) (g := J.map g₂) (J.map s.π)
          (by rw [← J.map_comp, ← J.map_comp, s.condition])) = J.map s.π :=
        Cofork.IsColimit.π_desc hc
      rw [hdesc, ← adjL.homEquiv_naturality_left]
      have hm' : L.map q ≫ m = adjL.counit.app X ≫ s.π := by
        have h1 : adjL.counit.app X ≫ (q' ≫ m) = adjL.counit.app X ≫ s.π :=
          congrArg (adjL.counit.app X ≫ ·) hm
        simpa only [q', Category.assoc, IsIso.hom_inv_id_assoc] using h1
      rw [hm', Adjunction.homEquiv_apply, J.map_comp, ← Category.assoc,
        adjL.right_triangle_components, Category.id_comp]
  exact HasColimit.mk ⟨Cofork.ofπ q' hw', hc'⟩

/-- Every regular epimorphism is a coequalizer of any of its kernel pairs. -/
private noncomputable def isColimit_cofork_of_isRegularEpi_of_isKernelPair
    {C : Type u} [Category.{v} C] {Z X Y : C} {f : X ⟶ Y} {p₁ p₂ : Z ⟶ X}
    [hf : IsRegularEpi f] (hk : IsKernelPair f p₁ p₂) :
    IsColimit (Cofork.ofπ f hk.w) := by
  let re : RegularEpi f := IsRegularEpi.getStruct f
  have : Epi f := re.epi
  refine Cofork.IsColimit.mk _
    (fun s => re.isColimit.desc (Cofork.ofπ s.π (by
      let l : re.W ⟶ Z := hk.lift re.left re.right re.w
      calc re.left ≫ s.π = (l ≫ p₁) ≫ s.π := by rw [hk.lift_fst]
        _ = l ≫ (p₁ ≫ s.π) := Category.assoc _ _ _
        _ = l ≫ (p₂ ≫ s.π) := by rw [s.condition]
        _ = (l ≫ p₂) ≫ s.π := (Category.assoc _ _ _).symm
        _ = re.right ≫ s.π := by rw [hk.lift_snd])))
    (fun s => Cofork.IsColimit.π_desc re.isColimit)
    (fun s m hm => by
      have hdesc : f ≫ re.isColimit.desc (Cofork.ofπ s.π (by
          let l : re.W ⟶ Z := hk.lift re.left re.right re.w
          calc re.left ≫ s.π = (l ≫ p₁) ≫ s.π := by rw [hk.lift_fst]
            _ = l ≫ (p₁ ≫ s.π) := Category.assoc _ _ _
            _ = l ≫ (p₂ ≫ s.π) := by rw [s.condition]
            _ = (l ≫ p₂) ≫ s.π := (Category.assoc _ _ _).symm
            _ = re.right ≫ s.π := by rw [hk.lift_snd])) = s.π :=
        Cofork.IsColimit.π_desc re.isColimit
      exact (cancel_epi f).mp (hm.trans hdesc.symm))

/-- If `(u, v)` is a kernel pair of `f` and `q` is a coequalizer of `(u, v)`, then `(u, v)` is
also a kernel pair of `q`. -/
private theorem isKernelPair_of_isColimit_cofork_of_isKernelPair
    {C : Type u} [Category.{v} C] {R X Y Q : C} {u v : R ⟶ X} {f : X ⟶ Y} {q : X ⟶ Q}
    (hk : IsKernelPair f u v) {w : u ≫ q = v ≫ q} (hq : IsColimit (Cofork.ofπ q w)) :
    IsKernelPair q u v := by
  let m : Q ⟶ Y := hq.desc (Cofork.ofπ f hk.w)
  have hqm : q ≫ m = f := Cofork.IsColimit.π_desc hq
  refine IsPullback.of_isLimit (c := PullbackCone.mk u v w) ?_
  refine PullbackCone.IsLimit.mk w
    (fun s => hk.lift s.fst s.snd (by
      calc s.fst ≫ f = s.fst ≫ (q ≫ m) := by rw [hqm]
        _ = (s.fst ≫ q) ≫ m := (Category.assoc _ _ _).symm
        _ = (s.snd ≫ q) ≫ m := by rw [s.condition]
        _ = s.snd ≫ (q ≫ m) := Category.assoc _ _ _
        _ = s.snd ≫ f := by rw [hqm]))
    (fun s => hk.lift_fst _ _ _)
    (fun s => hk.lift_snd _ _ _)
    (fun s l hl₁ hl₂ => hk.hom_ext
      (hl₁.trans (hk.lift_fst _ _ _).symm)
      (hl₂.trans (hk.lift_snd _ _ _).symm))

/-- A right adjoint preserves internal equivalence relations. -/
private theorem isInternalEqRel_map_of_isRightAdjoint {J : E ⥤ F} {L : F ⥤ E} (adjL : L ⊣ J)
    {R X : E} {r₁ r₂ : R ⟶ X} (h : IsInternalEqRel r₁ r₂) :
    IsInternalEqRel (J.map r₁) (J.map r₂) := by
  rw [isInternalEqRel_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro W u v h₁ h₂
    apply (adjL.homEquiv W R).symm.injective
    refine h.hom_ext ?_ ?_
    · rw [← adjL.homEquiv_naturality_right_symm, ← adjL.homEquiv_naturality_right_symm, h₁]
    · rw [← adjL.homEquiv_naturality_right_symm, ← adjL.homEquiv_naturality_right_symm, h₂]
  · obtain ⟨δ, hδ₁, hδ₂⟩ := h.refl
    exact ⟨J.map δ, by simp [← J.map_comp, hδ₁], by simp [← J.map_comp, hδ₂]⟩
  · obtain ⟨σ, hσ₁, hσ₂⟩ := h.symm
    exact ⟨J.map σ, by simp [← J.map_comp, hσ₁], by simp [← J.map_comp, hσ₂]⟩
  · intro W a b hab
    have hab' : (adjL.homEquiv W R).symm a ≫ r₂ = (adjL.homEquiv W R).symm b ≫ r₁ := by
      rw [← adjL.homEquiv_naturality_right_symm, ← adjL.homEquiv_naturality_right_symm, hab]
    obtain ⟨c', hc₁, hc₂⟩ := h.trans _ _ hab'
    refine ⟨adjL.homEquiv W R c', ?_, ?_⟩
    · rw [← adjL.homEquiv_naturality_right, hc₁, ← adjL.homEquiv_naturality_right_symm,
        Equiv.apply_symm_apply]
    · rw [← adjL.homEquiv_naturality_right, hc₂, ← adjL.homEquiv_naturality_right_symm,
        Equiv.apply_symm_apply]

/-- Transfer of Barr-exactness along a fully faithful functor with both a left adjoint and a
right adjoint. -/
theorem isBarrExact_of_fullyFaithful_left_right_adjoint
    (J : E ⥤ F) [J.Full] [J.Faithful]
    {L R : F ⥤ E} (adjL : L ⊣ J) (adjR : J ⊣ R) (hF : IsBarrExact F) :
    IsBarrExact E := by
  have hRegF : Regular F := hF.regular
  have : HasFiniteLimits F := hRegF.toHasFiniteLimits
  have : Reflective J := ⟨L, adjL⟩
  have hFinLimE : HasFiniteLimits E :=
    ⟨fun K _ _ => hasLimitsOfShape_of_reflective J⟩
  have hMapRegEpi : ∀ {X Y : E} (f : X ⟶ Y), IsRegularEpi f → IsRegularEpi (J.map f) := by
    intro X Y f hf
    let re : RegularEpi f := IsRegularEpi.getStruct f
    refine ⟨⟨{
      W := J.obj re.W
      left := J.map re.left
      right := J.map re.right
      w := by simp only [← J.map_comp, re.w]
      isColimit := isColimit_map_cofork_of_isLeftAdjoint adjR re.isColimit }⟩⟩
  have hReflectRegEpi : ∀ {X Y : E} (f : X ⟶ Y), IsRegularEpi (J.map f) → IsRegularEpi f := by
    intro X Y f hf
    have hkE : IsKernelPair f (pullback.fst f f) (pullback.snd f f) := IsKernelPair.of_hasPullback f
    have hkF : IsKernelPair (J.map f) (J.map (pullback.fst f f)) (J.map (pullback.snd f f)) :=
      isPullback_map_of_isRightAdjoint adjL hkE
    have hcoeqF : IsColimit (Cofork.ofπ (J.map f) hkF.w) :=
      isColimit_cofork_of_isRegularEpi_of_isKernelPair hkF
    have hcoeqE : IsColimit (Cofork.ofπ f hkE.w) :=
      isColimit_cofork_of_map_fullyFaithful J hcoeqF
    exact ⟨⟨{
      W := pullback f f
      left := pullback.fst f f
      right := pullback.snd f f
      w := hkE.w
      isColimit := hcoeqE }⟩⟩
  have hRegE : Regular E :=
    { toHasFiniteLimits := hFinLimE
      hasCoequalizer_of_isKernelPair := fun {X Y Z} {f} {g₁ g₂} hk => by
        have hkF : IsKernelPair (J.map f) (J.map g₁) (J.map g₂) :=
          isPullback_map_of_isRightAdjoint adjL hk
        have : HasCoequalizer (J.map g₁) (J.map g₂) := hRegF.hasCoequalizer_of_isKernelPair hkF
        exact hasCoequalizer_of_hasCoequalizer_map adjL g₁ g₂
      regularEpiIsStableUnderBaseChange :=
        { of_isPullback := fun hpb hf => by
            have hf' : IsRegularEpi _ := hf
            have hpbF := isPullback_map_of_isRightAdjoint adjL hpb
            have hRegF_fst : IsRegularEpi _ :=
              hRegF.regularEpiIsStableUnderBaseChange.of_isPullback hpbF (hMapRegEpi _ hf')
            exact hReflectRegEpi _ hRegF_fst } }
  rw [isBarrExact_iff]
  refine ⟨⟨hRegE⟩, ?_⟩
  intro R₀ X r₁ r₂ hrel
  have hrelF : IsInternalEqRel (J.map r₁) (J.map r₂) :=
    isInternalEqRel_map_of_isRightAdjoint adjL hrel
  obtain ⟨Y, f, hkpF⟩ := hF.exists_isKernelPair hrelF
  have : HasCoequalizer (J.map r₁) (J.map r₂) := hRegF.hasCoequalizer_of_isKernelPair hkpF
  have : HasCoequalizer r₁ r₂ := hasCoequalizer_of_hasCoequalizer_map adjL r₁ r₂
  let q : X ⟶ coequalizer r₁ r₂ := coequalizer.π r₁ r₂
  have hcoeqE : IsColimit (Cofork.ofπ q (coequalizer.condition r₁ r₂)) :=
    coequalizerIsCoequalizer r₁ r₂
  have hcoeqF : IsColimit (Cofork.ofπ (f := J.map r₁) (g := J.map r₂) (J.map q)
      (by rw [← J.map_comp, ← J.map_comp, coequalizer.condition r₁ r₂])) :=
    isColimit_map_cofork_of_isLeftAdjoint adjR hcoeqE
  have hkpFq : IsKernelPair (J.map q) (J.map r₁) (J.map r₂) :=
    isKernelPair_of_isColimit_cofork_of_isKernelPair hkpF hcoeqF
  exact ⟨coequalizer r₁ r₂, q, isPullback_of_map_fullyFaithful J hkpFq⟩

/-- Dual transfer of Barr-coexactness along a fully faithful functor with both a left adjoint and
a right adjoint. -/
theorem isBarrExact_op_of_fullyFaithful_left_right_adjoint
    {D : Type u₁} [Category.{v₁} D] {C : Type u₂} [Category.{v₂} C]
    (I : D ⥤ C) [I.Full] [I.Faithful]
    {L R : C ⥤ D} (adjL : L ⊣ I) (adjR : I ⊣ R) (hC : IsBarrExact Cᵒᵖ) :
    IsBarrExact Dᵒᵖ :=
  isBarrExact_of_fullyFaithful_left_right_adjoint I.op adjR.op adjL.op hC

end BarrExactTransfer

/-! ### Part 2A: Explicit left adjoint for `SymMetCHSep ↪ MetCHSep` -/

namespace SymMetCHSep

/-- The subtype of continuous symmetric Lawvere submetrics on a `MetCHSep` space `X`. -/
private abbrev SymSubmetric (X : MetCHSep.{u}) :=
  { d' : X → X → ℝ≥0∞ //
    (∀ a, d' a a = 0) ∧
    (∀ a b c, d' a c ≤ d' a b + d' b c) ∧
    (∀ a b, d' a b = d' b a) ∧
    (∀ a b, d' a b ≤ X.dist a b) ∧
    Continuous (fun p : X × X => WithUpper.toUpper (d' p.1 p.2)) }

/-- The pointwise supremum of all continuous symmetric Lawvere submetrics below `X.dist`. -/
noncomputable def leftAdjointDist (X : MetCHSep.{u}) (x y : X) : ℝ≥0∞ :=
  ⨆ d' : SymSubmetric X, d'.1 x y

/-- Zero self-distance for `SymMetCHSep.leftAdjointDist`. -/
theorem leftAdjointDist_self (X : MetCHSep.{u}) (x : X) :
    leftAdjointDist X x x = 0 :=
  le_antisymm (iSup_le fun d' => le_of_eq (d'.2.1 x)) bot_le

/-- Triangle inequality for `SymMetCHSep.leftAdjointDist`. -/
theorem leftAdjointDist_triangle (X : MetCHSep.{u}) (x y z : X) :
    leftAdjointDist X x z ≤ leftAdjointDist X x y + leftAdjointDist X y z :=
  iSup_le fun d' =>
    le_trans (d'.2.2.1 x y z)
      (add_le_add (le_iSup (fun e : SymSubmetric X => e.1 x y) d')
        (le_iSup (fun e : SymSubmetric X => e.1 y z) d'))

/-- Symmetry of `SymMetCHSep.leftAdjointDist`. -/
theorem leftAdjointDist_comm (X : MetCHSep.{u}) (x y : X) :
    leftAdjointDist X x y = leftAdjointDist X y x :=
  iSup_congr fun d' => d'.2.2.2.1 x y

/-- `SymMetCHSep.leftAdjointDist` is bounded above by `X.dist`. -/
theorem leftAdjointDist_le (X : MetCHSep.{u}) (x y : X) :
    leftAdjointDist X x y ≤ X.dist x y :=
  iSup_le fun d' => d'.2.2.2.2.1 x y

/-- Upper-topology continuity of `SymMetCHSep.leftAdjointDist`. -/
theorem continuous_leftAdjointDist (X : MetCHSep.{u}) :
    Continuous (fun p : X × X => WithUpper.toUpper (leftAdjointDist X p.1 p.2)) := by
  rw [continuous_toUpper_iff_isClosed_sublevel]
  intro w
  have heq : {p : X × X | leftAdjointDist X p.1 p.2 ≤ w} =
      ⋂ d' : SymSubmetric X, {p : X × X | d'.1 p.1 p.2 ≤ w} := by
    ext ⟨a, b⟩
    simp only [leftAdjointDist, mem_ofPred_eq, iSup_le_iff, mem_iInter]
  rw [heq]
  exact isClosed_iInter fun d' =>
    continuous_toUpper_iff_isClosed_sublevel.mp d'.2.2.2.2.2 w

/-- Every morphism `f : X ⟶ S.toMetCHSep` into a symmetric space pulls back a submetric below
`leftAdjointDist X`. -/
private theorem dist_map_le_leftAdjointDist {X : MetCHSep.{u}} {S : SymMetCHSep.{u}}
    (f : X ⟶ S.toMetCHSep) (x y : X) :
    S.dist (f x) (f y) ≤ leftAdjointDist X x y := by
  let d' : SymSubmetric X :=
    ⟨fun a b => S.dist (f a) (f b),
      fun a => S.dist_self (f a),
      fun a b c => S.dist_triangle (f a) (f b) (f c),
      fun a b => S.dist_comm (f a) (f b),
      fun a b => f.dist_le a b,
      S.continuous_dist.comp (f.continuous.prodMap f.continuous)⟩
  exact le_iSup (fun e : SymSubmetric X => e.1 x y) d'

/-- The intermediate `MetCH` object `(X, leftAdjointDist X)`. -/
private noncomputable def leftAdjointMetCH (X : MetCHSep.{u}) : MetCH.{u} where
  toCompHaus := X.toCompHaus
  dist := leftAdjointDist X
  dist_self := leftAdjointDist_self X
  dist_triangle := leftAdjointDist_triangle X
  continuous_dist := continuous_leftAdjointDist X

/-- The left adjoint object in `SymMetCHSep` associated to `X : MetCHSep`, obtained by taking the
separation quotient of `(X, leftAdjointDist X)`. -/
noncomputable def leftAdjointObj (X : MetCHSep.{u}) : SymMetCHSep.{u} where
  toMetCHSep := (leftAdjointMetCH X).sepQuot
  dist_comm q₁ q₂ := by
    obtain ⟨x, rfl⟩ := (leftAdjointMetCH X).sepQuotProj_surjective q₁
    obtain ⟨y, rfl⟩ := (leftAdjointMetCH X).sepQuotProj_surjective q₂
    rw [MetCH.sepQuot_dist_proj, MetCH.sepQuot_dist_proj]
    exact leftAdjointDist_comm X x y

/-- The canonical unit morphism `X ⟶ (leftAdjointObj X).toMetCHSep`. -/
private noncomputable def leftAdjointUnit (X : MetCHSep.{u}) :
    X ⟶ toMetCHSepFunctor.obj (leftAdjointObj X) where
  toFun := (leftAdjointMetCH X).sepQuotProj
  continuous_toFun := (leftAdjointMetCH X).sepQuotProj.continuous
  nonexpansive x y := by
    let x' : leftAdjointMetCH X := x
    let y' : leftAdjointMetCH X := y
    exact (MetCH.sepQuot_dist_proj (leftAdjointMetCH X) x' y').le.trans (leftAdjointDist_le X x y)

/-- Surjectivity of `leftAdjointUnit X`. -/
private theorem leftAdjointUnit_surjective (X : MetCHSep.{u}) :
    Function.Surjective (leftAdjointUnit X) :=
  (leftAdjointMetCH X).sepQuotProj_surjective

/-- Universal factorization of a morphism `f : X ⟶ S.toMetCHSep` through `leftAdjointObj X`. -/
private noncomputable def leftAdjointLift {X : MetCHSep.{u}} {S : SymMetCHSep.{u}}
    (f : X ⟶ toMetCHSepFunctor.obj S) : leftAdjointObj X ⟶ S :=
  let f' : leftAdjointMetCH X ⟶ S.toMetCHSep.toMetCH :=
    { toFun := f.toFun
      continuous_toFun := f.continuous_toFun
      nonexpansive := dist_map_le_leftAdjointDist f }
  let g : (leftAdjointMetCH X).sepQuot ⟶ S.toMetCHSep := MetCH.sepQuotLift f'
  { toFun := g.toFun
    continuous_toFun := g.continuous_toFun
    nonexpansive := g.nonexpansive }

/-- Computation of `leftAdjointLift` along `leftAdjointUnit`. -/
private theorem leftAdjointLift_comp_unit {X : MetCHSep.{u}} {S : SymMetCHSep.{u}}
    (f : X ⟶ toMetCHSepFunctor.obj S) :
    leftAdjointUnit X ≫ toMetCHSepFunctor.map (leftAdjointLift f) = f :=
  MetCHSep.Hom.ext fun x => by
    let f' : leftAdjointMetCH X ⟶ S.toMetCHSep.toMetCH :=
      { toFun := f.toFun
        continuous_toFun := f.continuous_toFun
        nonexpansive := dist_map_le_leftAdjointDist f }
    let x' : leftAdjointMetCH X := x
    change MetCH.sepQuotLift f' ((leftAdjointMetCH X).sepQuotProj x') = f' x'
    exact MetCH.sepQuotLift_proj f' x'

/-- Uniqueness of `leftAdjointLift`. -/
private theorem leftAdjointLift_unique {X : MetCHSep.{u}} {S : SymMetCHSep.{u}}
    (f : X ⟶ toMetCHSepFunctor.obj S) (g : leftAdjointObj X ⟶ S)
    (hg : leftAdjointUnit X ≫ toMetCHSepFunctor.map g = f) :
    g = leftAdjointLift f := by
  refine Hom.ext fun q => ?_
  obtain ⟨x, rfl⟩ := leftAdjointUnit_surjective X q
  have h1 := congrArg (fun k : X ⟶ toMetCHSepFunctor.obj S => k x) hg
  have h2 := congrArg (fun k : X ⟶ toMetCHSepFunctor.obj S => k x) (leftAdjointLift_comp_unit f)
  exact h1.trans h2.symm

/-- The left adjoint functor `MetCHSep ⥤ SymMetCHSep` to `SymMetCHSep.toMetCHSepFunctor`. -/
noncomputable def leftAdjointFunctor : MetCHSep.{u} ⥤ SymMetCHSep.{u} where
  obj := leftAdjointObj
  map {X Y} g := leftAdjointLift (g ≫ leftAdjointUnit Y)
  map_id X := (leftAdjointLift_unique _ (𝟙 (leftAdjointObj X)) (MetCHSep.Hom.ext fun _ => rfl)).symm
  map_comp {X Y Z} f g := by
    refine (leftAdjointLift_unique _ (leftAdjointLift (f ≫ leftAdjointUnit Y) ≫
      leftAdjointLift (g ≫ leftAdjointUnit Z)) ?_).symm
    rw [Functor.map_comp, ← Category.assoc, leftAdjointLift_comp_unit, Category.assoc,
      leftAdjointLift_comp_unit, Category.assoc]

/-- Object action of `SymMetCHSep.leftAdjointFunctor`. -/
@[simp]
theorem leftAdjointFunctor_obj (X : MetCHSep.{u}) :
    leftAdjointFunctor.obj X = leftAdjointObj X := by rfl

/-- The left adjunction `SymMetCHSep.leftAdjointFunctor ⊣ SymMetCHSep.toMetCHSepFunctor`. -/
noncomputable def leftAdjunction : leftAdjointFunctor.{u} ⊣ toMetCHSepFunctor.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X S =>
        { toFun := fun g => leftAdjointUnit X ≫ toMetCHSepFunctor.map g
          invFun := fun f => leftAdjointLift f
          left_inv := fun g => (leftAdjointLift_unique _ g rfl).symm
          right_inv := fun f => leftAdjointLift_comp_unit f }
      homEquiv_naturality_left_symm := fun {X' X S} f g => by
        refine (leftAdjointLift_unique _ (leftAdjointFunctor.map f ≫ leftAdjointLift g) ?_).symm
        change leftAdjointUnit X' ≫
          toMetCHSepFunctor.map (leftAdjointLift (f ≫ leftAdjointUnit X) ≫ leftAdjointLift g) =
          f ≫ g
        rw [Functor.map_comp, ← Category.assoc, leftAdjointLift_comp_unit, Category.assoc,
          leftAdjointLift_comp_unit]
      homEquiv_naturality_right := fun _ _ => MetCHSep.Hom.ext fun _ => rfl }

end SymMetCHSep

/-! ### Part 2B: Explicit left adjoint for `PosComp ↪ MetCHSep` -/

namespace PosComp

/-- The subtype of continuous `{0, ∞}`-valued Lawvere submetrics on a `MetCHSep` space `X`. -/
private abbrev OrdSubmetric (X : MetCHSep.{u}) :=
  { d' : X → X → ℝ≥0∞ //
    (∀ a, d' a a = 0) ∧
    (∀ a b c, d' a c ≤ d' a b + d' b c) ∧
    (∀ a b, d' a b = 0 ∨ d' a b = ⊤) ∧
    (∀ a b, d' a b ≤ X.dist a b) ∧
    Continuous (fun p : X × X => WithUpper.toUpper (d' p.1 p.2)) }

/-- The pointwise supremum of all continuous `{0, ∞}`-valued Lawvere submetrics below `X.dist`. -/
noncomputable def ordHullDist (X : MetCHSep.{u}) (x y : X) : ℝ≥0∞ :=
  ⨆ d' : OrdSubmetric X, d'.1 x y

/-- Zero self-distance for `PosComp.ordHullDist`. -/
theorem ordHullDist_self (X : MetCHSep.{u}) (x : X) :
    ordHullDist X x x = 0 :=
  le_antisymm (iSup_le fun d' => le_of_eq (d'.2.1 x)) bot_le

/-- Triangle inequality for `PosComp.ordHullDist`. -/
theorem ordHullDist_triangle (X : MetCHSep.{u}) (x y z : X) :
    ordHullDist X x z ≤ ordHullDist X x y + ordHullDist X y z :=
  iSup_le fun d' =>
    le_trans (d'.2.2.1 x y z)
      (add_le_add (le_iSup (fun e : OrdSubmetric X => e.1 x y) d')
        (le_iSup (fun e : OrdSubmetric X => e.1 y z) d'))

/-- `PosComp.ordHullDist` only takes values in `{0, ∞}`. -/
theorem ordHullDist_eq_zero_or_top (X : MetCHSep.{u}) (x y : X) :
    ordHullDist X x y = 0 ∨ ordHullDist X x y = ⊤ := by
  by_cases h : ordHullDist X x y = 0
  · exact Or.inl h
  · right
    have hpos : (0 : ℝ≥0∞) < ⨆ d' : OrdSubmetric X, d'.1 x y := pos_iff_ne_zero.mpr h
    obtain ⟨d', hd'⟩ := lt_iSup_iff.mp hpos
    rcases d'.2.2.2.1 x y with h0 | htop
    · exact absurd h0 (ne_of_gt hd')
    · exact top_unique (htop ▸ le_iSup (fun e : OrdSubmetric X => e.1 x y) d')

/-- `PosComp.ordHullDist` is bounded above by `X.dist`. -/
theorem ordHullDist_le (X : MetCHSep.{u}) (x y : X) :
    ordHullDist X x y ≤ X.dist x y :=
  iSup_le fun d' => d'.2.2.2.2.1 x y

/-- Upper-topology continuity of `PosComp.ordHullDist`. -/
theorem continuous_ordHullDist (X : MetCHSep.{u}) :
    Continuous (fun p : X × X => WithUpper.toUpper (ordHullDist X p.1 p.2)) := by
  rw [continuous_toUpper_iff_isClosed_sublevel]
  intro w
  have heq : {p : X × X | ordHullDist X p.1 p.2 ≤ w} =
      ⋂ d' : OrdSubmetric X, {p : X × X | d'.1 p.1 p.2 ≤ w} := by
    ext ⟨a, b⟩
    simp only [ordHullDist, mem_ofPred_eq, iSup_le_iff, mem_iInter]
  rw [heq]
  exact isClosed_iInter fun d' =>
    continuous_toUpper_iff_isClosed_sublevel.mp d'.2.2.2.2.2 w

/-- Every morphism `f : X ⟶ toMetCHSepFunctor.obj P` into a compact ordered space pulls back a
`{0, ∞}`-valued submetric below `ordHullDist X`. -/
private theorem orderDist_map_le_ordHullDist {X : MetCHSep.{u}} {P : PosComp.{u}}
    (f : X ⟶ toMetCHSepFunctor.obj P) (x y : X) :
    P.orderDist (f x) (f y) ≤ ordHullDist X x y := by
  let d' : OrdSubmetric X :=
    ⟨fun a b => P.orderDist (f a) (f b),
      fun a => (P.orderDist_eq_zero_iff (f a) (f a)).mpr le_rfl,
      fun a b c => (toMetCHSepFunctor.obj P).dist_triangle (f a) (f b) (f c),
      fun a b => by
        let pa : P := f a
        let pb : P := f b
        by_cases h : pa ≤ pb
        · exact Or.inl ((P.orderDist_eq_zero_iff pa pb).mpr h)
        · exact Or.inr ((P.orderDist_eq_top_iff pa pb).mpr h),
      fun a b => f.dist_le a b,
      (toMetCHSepFunctor.obj P).continuous_dist.comp (f.continuous.prodMap f.continuous)⟩
  exact le_iSup (fun e : OrdSubmetric X => e.1 x y) d'

/-- The intermediate `MetCH` object `(X, ordHullDist X)`. -/
private noncomputable def ordHullMetCH (X : MetCHSep.{u}) : MetCH.{u} where
  toCompHaus := X.toCompHaus
  dist := ordHullDist X
  dist_self := ordHullDist_self X
  dist_triangle := ordHullDist_triangle X
  continuous_dist := continuous_ordHullDist X

/-- The left adjoint object in `PosComp` associated to `X : MetCHSep`, obtained by equipping the
separation quotient of `(X, ordHullDist X)` with the order `q₁ ≤ q₂ ↔ d(q₁, q₂) = 0`. -/
noncomputable def leftAdjointObj (X : MetCHSep.{u}) : PosComp.{u} :=
  rightAdjointObj (ordHullMetCH X).sepQuot

/-- The order-metric on `leftAdjointObj X` agrees with the quotient metric of `ordHullMetCH X`. -/
private theorem leftAdjointObj_orderDist_eq (X : MetCHSep.{u})
    (q₁ q₂ : leftAdjointObj X) :
    (leftAdjointObj X).orderDist q₁ q₂ = (ordHullMetCH X).sepQuot.dist q₁ q₂ := by
  obtain ⟨x, rfl⟩ := (ordHullMetCH X).sepQuotProj_surjective q₁
  obtain ⟨y, rfl⟩ := (ordHullMetCH X).sepQuotProj_surjective q₂
  rw [MetCH.sepQuot_dist_proj]
  change (leftAdjointObj X).orderDist _ _ = ordHullDist X x y
  rcases ordHullDist_eq_zero_or_top X x y with h0 | htop
  · rw [h0]
    exact ((leftAdjointObj X).orderDist_eq_zero_iff _ _).mpr (by
      change (ordHullMetCH X).sepQuot.dist ((ordHullMetCH X).sepQuotProj x)
        ((ordHullMetCH X).sepQuotProj y) = 0
      rw [MetCH.sepQuot_dist_proj]
      exact h0)
  · rw [htop]
    exact ((leftAdjointObj X).orderDist_eq_top_iff _ _).mpr (by
      intro hle
      have h0 : (ordHullMetCH X).sepQuot.dist ((ordHullMetCH X).sepQuotProj x)
          ((ordHullMetCH X).sepQuotProj y) = 0 := hle
      rw [MetCH.sepQuot_dist_proj] at h0
      exact ENNReal.top_ne_zero (htop.symm.trans h0))

/-- The canonical unit morphism `X ⟶ toMetCHSepFunctor.obj (leftAdjointObj X)`. -/
private noncomputable def leftAdjointUnit (X : MetCHSep.{u}) :
    X ⟶ toMetCHSepFunctor.obj (leftAdjointObj X) where
  toFun := (ordHullMetCH X).sepQuotProj
  continuous_toFun := (ordHullMetCH X).sepQuotProj.continuous
  nonexpansive x y := by
    let x' : ordHullMetCH X := x
    let y' : ordHullMetCH X := y
    have h1 : (leftAdjointObj X).orderDist ((ordHullMetCH X).sepQuotProj x')
        ((ordHullMetCH X).sepQuotProj y') =
        (ordHullMetCH X).sepQuot.dist ((ordHullMetCH X).sepQuotProj x')
          ((ordHullMetCH X).sepQuotProj y') :=
      leftAdjointObj_orderDist_eq X _ _
    have h2 : (ordHullMetCH X).sepQuot.dist ((ordHullMetCH X).sepQuotProj x')
        ((ordHullMetCH X).sepQuotProj y') = ordHullDist X x y :=
      MetCH.sepQuot_dist_proj (ordHullMetCH X) x' y'
    exact (h1.trans h2).le.trans (ordHullDist_le X x y)

/-- Surjectivity of `leftAdjointUnit X`. -/
private theorem leftAdjointUnit_surjective (X : MetCHSep.{u}) :
    Function.Surjective (leftAdjointUnit X) :=
  (ordHullMetCH X).sepQuotProj_surjective

/-- Universal factorization of a morphism `f : X ⟶ toMetCHSepFunctor.obj P` through
`leftAdjointObj X`. -/
private noncomputable def leftAdjointLift {X : MetCHSep.{u}} {P : PosComp.{u}}
    (f : X ⟶ toMetCHSepFunctor.obj P) : leftAdjointObj X ⟶ P :=
  let f' : ordHullMetCH X ⟶ (toMetCHSepFunctor.obj P).toMetCH :=
    { toFun := f.toFun
      continuous_toFun := f.continuous_toFun
      nonexpansive := orderDist_map_le_ordHullDist f }
  let g : (ordHullMetCH X).sepQuot ⟶ toMetCHSepFunctor.obj P := MetCH.sepQuotLift f'
  { toFun := g.toFun
    continuous_toFun := g.continuous_toFun
    monotone_toFun := fun q₁ q₂ hle => by
      have h0 : (ordHullMetCH X).sepQuot.dist q₁ q₂ = 0 := hle
      have hne : P.orderDist (g q₁) (g q₂) ≤ (ordHullMetCH X).sepQuot.dist q₁ q₂ := g.dist_le q₁ q₂
      rw [h0, le_zero_iff] at hne
      exact (P.orderDist_eq_zero_iff (g q₁) (g q₂)).mp hne }

/-- Computation of `leftAdjointLift` along `leftAdjointUnit`. -/
private theorem leftAdjointLift_comp_unit {X : MetCHSep.{u}} {P : PosComp.{u}}
    (f : X ⟶ toMetCHSepFunctor.obj P) :
    leftAdjointUnit X ≫ toMetCHSepFunctor.map (leftAdjointLift f) = f :=
  MetCHSep.Hom.ext fun x => by
    let f' : ordHullMetCH X ⟶ (toMetCHSepFunctor.obj P).toMetCH :=
      { toFun := f.toFun
        continuous_toFun := f.continuous_toFun
        nonexpansive := orderDist_map_le_ordHullDist f }
    let x' : ordHullMetCH X := x
    change MetCH.sepQuotLift f' ((ordHullMetCH X).sepQuotProj x') = f' x'
    exact MetCH.sepQuotLift_proj f' x'

/-- Uniqueness of `leftAdjointLift`. -/
private theorem leftAdjointLift_unique {X : MetCHSep.{u}} {P : PosComp.{u}}
    (f : X ⟶ toMetCHSepFunctor.obj P) (g : leftAdjointObj X ⟶ P)
    (hg : leftAdjointUnit X ≫ toMetCHSepFunctor.map g = f) :
    g = leftAdjointLift f := by
  refine Hom.ext fun q => ?_
  obtain ⟨x, rfl⟩ := leftAdjointUnit_surjective X q
  have h1 := congrArg (fun k : X ⟶ toMetCHSepFunctor.obj P => k x) hg
  have h2 := congrArg (fun k : X ⟶ toMetCHSepFunctor.obj P => k x) (leftAdjointLift_comp_unit f)
  exact h1.trans h2.symm

/-- The left adjoint functor `MetCHSep ⥤ PosComp` to `PosComp.toMetCHSepFunctor`. -/
noncomputable def leftAdjointFunctor : MetCHSep.{u} ⥤ PosComp.{u} where
  obj := leftAdjointObj
  map {X Y} g := leftAdjointLift (g ≫ leftAdjointUnit Y)
  map_id X := (leftAdjointLift_unique _ (𝟙 (leftAdjointObj X)) (MetCHSep.Hom.ext fun _ => rfl)).symm
  map_comp {X Y Z} f g := by
    refine (leftAdjointLift_unique _ (leftAdjointLift (f ≫ leftAdjointUnit Y) ≫
      leftAdjointLift (g ≫ leftAdjointUnit Z)) ?_).symm
    rw [Functor.map_comp, ← Category.assoc, leftAdjointLift_comp_unit, Category.assoc,
      leftAdjointLift_comp_unit, Category.assoc]

/-- Object action of `PosComp.leftAdjointFunctor`. -/
@[simp]
theorem leftAdjointFunctor_obj (X : MetCHSep.{u}) :
    leftAdjointFunctor.obj X = leftAdjointObj X := by rfl

/-- The left adjunction `PosComp.leftAdjointFunctor ⊣ PosComp.toMetCHSepFunctor`. -/
noncomputable def leftAdjunction : leftAdjointFunctor.{u} ⊣ toMetCHSepFunctor.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X P =>
        { toFun := fun g => leftAdjointUnit X ≫ toMetCHSepFunctor.map g
          invFun := fun f => leftAdjointLift f
          left_inv := fun g => (leftAdjointLift_unique _ g rfl).symm
          right_inv := fun f => leftAdjointLift_comp_unit f }
      homEquiv_naturality_left_symm := fun {X' X P} f g => by
        refine (leftAdjointLift_unique _ (leftAdjointFunctor.map f ≫ leftAdjointLift g) ?_).symm
        change leftAdjointUnit X' ≫
          toMetCHSepFunctor.map (leftAdjointLift (f ≫ leftAdjointUnit X) ≫ leftAdjointLift g) =
          f ≫ g
        rw [Functor.map_comp, ← Category.assoc, leftAdjointLift_comp_unit, Category.assoc,
          leftAdjointLift_comp_unit]
      homEquiv_naturality_right := fun _ _ => MetCHSep.Hom.ext fun _ => rfl }

end PosComp

/-! ### Part 3: Preorders are not Barr-coexact (Example 5.17) -/

/-- Two-element type equipped with the indiscrete preorder (`x ≤ y` for all `x, y`). -/
inductive IndiscreteTwo : Type u
  /-- First element. -/
  | a
  /-- Second element. -/
  | b

/-- Indiscrete preorder on `IndiscreteTwo` (`x ≤ y` for all `x, y`). -/
instance : Preorder IndiscreteTwo.{u} where
  le _ _ := True
  lt _ _ := False
  le_refl _ := trivial
  le_trans _ _ _ _ _ := trivial
  lt_iff_le_not_ge _ _ := by simp

/-- Two-element type equipped with the discrete preorder (`x ≤ y ↔ x = y`). -/
inductive DiscreteTwo : Type u
  /-- First element. -/
  | a
  /-- Second element. -/
  | b

/-- Discrete preorder on `DiscreteTwo` (`x ≤ y ↔ x = y`). -/
instance : Preorder DiscreteTwo.{u} where
  le x y := x = y
  lt _ _ := False
  le_refl _ := rfl
  le_trans _ _ _ := Eq.trans
  lt_iff_le_not_ge x y := by
    simp only [false_iff, not_and, not_not]
    rintro rfl
    rfl

/-- The singleton preordered set in `Preord`. -/
@[expose] def PUnitPreord : Preord.{u} := Preord.of PUnit.{u + 1}

/-- The indiscrete two-element preordered set (`a ≤ b` and `b ≤ a`) in `Preord`. -/
@[expose] def IndiscreteTwoPreord : Preord.{u} := Preord.of IndiscreteTwo.{u}

/-- The discrete two-element preordered set (`a ≤ b ↔ a = b`) in `Preord`. -/
@[expose] def DiscreteTwoPreord : Preord.{u} := Preord.of DiscreteTwo.{u}

/-- The two inclusions of the singleton into the indiscrete two-element preorder. -/
private def preordIncl (x : IndiscreteTwo.{u}) : PUnitPreord.{u} ⟶ IndiscreteTwoPreord.{u} :=
  ConcreteCategory.ofHom (C := Preord)
    { toFun := fun _ => x
      monotone' := fun _ _ _ => trivial }

/-- The two inclusions of the singleton into the discrete two-element preorder. -/
private def discreteIncl (x : DiscreteTwo.{u}) : PUnitPreord.{u} ⟶ DiscreteTwoPreord.{u} :=
  ConcreteCategory.ofHom (C := Preord)
    { toFun := fun _ => x
      monotone' := fun _ _ _ => rfl }

/-- The two inclusions `PUnitPreord ⟶ IndiscreteTwoPreord` form an internal equivalence relation
in `Preordᵒᵖ`. -/
private theorem isInternalEqRel_preordIncl_op :
    IsInternalEqRel (preordIncl.{u} .a).op (preordIncl.{u} .b).op := by
  rw [isInternalEqRel_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro W u v ha hb
    apply Quiver.Hom.unop_inj
    refine Preord.ext fun x => ?_
    have ha' : preordIncl.{u} .a ≫ u.unop = preordIncl.{u} .a ≫ v.unop :=
      congrArg Quiver.Hom.unop ha
    have hb' : preordIncl.{u} .b ≫ u.unop = preordIncl.{u} .b ≫ v.unop :=
      congrArg Quiver.Hom.unop hb
    cases x with
    | a => exact ConcreteCategory.congr_hom ha' PUnit.unit
    | b => exact ConcreteCategory.congr_hom hb' PUnit.unit
  · let δ : IndiscreteTwoPreord.{u} ⟶ PUnitPreord.{u} :=
      ConcreteCategory.ofHom (C := Preord)
        { toFun := fun _ => PUnit.unit
          monotone' := fun _ _ _ => le_rfl }
    refine ⟨δ.op, ?_, ?_⟩
    · apply Quiver.Hom.unop_inj
      exact Preord.ext fun _ => rfl
    · apply Quiver.Hom.unop_inj
      exact Preord.ext fun _ => rfl
  · let σ : IndiscreteTwoPreord.{u} ⟶ IndiscreteTwoPreord.{u} :=
      ConcreteCategory.ofHom (C := Preord)
        { toFun := fun x => match x with | .a => .b | .b => .a
          monotone' := fun _ _ _ => trivial }
    refine ⟨σ.op, ?_, ?_⟩
    · apply Quiver.Hom.unop_inj
      exact Preord.ext fun _ => rfl
    · apply Quiver.Hom.unop_inj
      exact Preord.ext fun _ => rfl
  · intro W a b hab
    have hab' : preordIncl.{u} .b ≫ a.unop = preordIncl.{u} .a ≫ b.unop :=
      congrArg Quiver.Hom.unop hab
    have hmid : a.unop IndiscreteTwo.b = b.unop IndiscreteTwo.a :=
      ConcreteCategory.congr_hom hab' PUnit.unit
    let c₀ : IndiscreteTwoPreord.{u} ⟶ W.unop :=
      ConcreteCategory.ofHom (C := Preord)
        { toFun := fun x =>
            match x with
            | .a => a.unop IndiscreteTwo.a
            | .b => b.unop IndiscreteTwo.b
          monotone' := fun x y _ => by
            cases x <;> cases y
            · exact le_rfl
            · calc a.unop IndiscreteTwo.a
                  ≤ a.unop IndiscreteTwo.b := a.unop.hom.monotone trivial
                _ = b.unop IndiscreteTwo.a := hmid
                _ ≤ b.unop IndiscreteTwo.b := b.unop.hom.monotone trivial
            · calc b.unop IndiscreteTwo.b
                  ≤ b.unop IndiscreteTwo.a := b.unop.hom.monotone trivial
                _ = a.unop IndiscreteTwo.b := hmid.symm
                _ ≤ a.unop IndiscreteTwo.a := a.unop.hom.monotone trivial
            · exact le_rfl }
    refine ⟨c₀.op, ?_, ?_⟩
    · apply Quiver.Hom.unop_inj
      exact Preord.ext fun _ => rfl
    · apply Quiver.Hom.unop_inj
      exact Preord.ext fun _ => rfl

/-- The category `Preord` of preordered sets and monotone maps is not Barr-coexact. -/
theorem not_isBarrExact_preord_op : ¬ IsBarrExact Preord.{u}ᵒᵖ := by
  intro hEx
  obtain ⟨Y, f, hkp⟩ := hEx.exists_isKernelPair isInternalEqRel_preordIncl_op.{u}
  have hf_eq : f.unop ≫ preordIncl.{u} .a = f.unop ≫ preordIncl.{u} .b :=
    congrArg Quiver.Hom.unop hkp.w
  have hY_empty : ∀ y : Y.unop, False := fun y => by
    have h := ConcreteCategory.congr_hom hf_eq y
    exact IndiscreteTwo.noConfusion h
  have hcomp_disc : (discreteIncl.{u} .a).op ≫ f = (discreteIncl.{u} .b).op ≫ f := by
    apply Quiver.Hom.unop_inj
    exact Preord.ext fun y => False.elim (hY_empty y)
  let h : Opposite.op DiscreteTwoPreord.{u} ⟶ Opposite.op IndiscreteTwoPreord.{u} :=
    hkp.lift (discreteIncl.{u} .a).op (discreteIncl.{u} .b).op hcomp_disc
  have h0 : preordIncl.{u} .a ≫ h.unop = discreteIncl.{u} .a :=
    congrArg Quiver.Hom.unop (hkp.lift_fst _ _ hcomp_disc)
  have h1 : preordIncl.{u} .b ≫ h.unop = discreteIncl.{u} .b :=
    congrArg Quiver.Hom.unop (hkp.lift_snd _ _ hcomp_disc)
  have hf0 : h.unop IndiscreteTwo.a = DiscreteTwo.a :=
    ConcreteCategory.congr_hom h0 PUnit.unit
  have hf1 : h.unop IndiscreteTwo.b = DiscreteTwo.b :=
    ConcreteCategory.congr_hom h1 PUnit.unit
  have hle : h.unop IndiscreteTwo.a ≤ h.unop IndiscreteTwo.b :=
    h.unop.hom.monotone trivial
  rw [hf0, hf1] at hle
  exact DiscreteTwo.noConfusion hle

end Papers.arxiv_2408_07039
