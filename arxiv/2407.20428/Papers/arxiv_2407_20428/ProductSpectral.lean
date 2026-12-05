module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wee Liang Gan, Khoa Ta, "Bounding
   regularity of $FI^m$-modules", arXiv:2407.20428, https://arxiv.org/abs/2407.20428. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Homology.SpectralSequence.Basic
public import Mathlib.Algebra.Homology.SpectralSequence.ComplexShape
public import Papers.arxiv_2407_20428.AcyclicResolutions
public import Papers.arxiv_2407_20428.CategoryModules
public import Papers.arxiv_2407_20428.FIMModules
public import Papers.arxiv_2407_20428.GrothendieckSpectral
public import Papers.arxiv_2407_20428.ProductModules

import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finsupp.Basic

/-!
# Product-Category Spectral Sequences, Equivalence Transport, and Restriction of `K_1 V`

This module formalizes Theorem 2.4 and Lemma 3.1 of Gan and Ta (`gt-v2_4.tex`, lines 324–352 and
404–451),
together with equivalence transport of `CMod` homology and `FIM (m + 1)` restriction and coordinate
permutation functors needed for the main regularity proof.

## Main declarations

* `prodSpectralSeqI`, `prodSpectralSeqII`, `prodSpectralSeqI_pageTwoIso`,
  `prodSpectralSeqII_pageTwoIso`, `prodSpectralSeqI_filtrationTopIso`,
  `prodSpectralSeqII_filtrationTopIso`, `prodSpectralSeqI_filtrationGradedIso`,
  `prodSpectralSeqII_filtrationGradedIso`: the two convergent first-quadrant spectral sequences
  of Theorem 2.4 for modules over a product `A × B` of directed skeletal small categories.
* `prodEdgeEpi₁`, `isZero_cHomology_obj_of_forall_verHomology_horHomology`,
  `isZero_cHomology_obj_of_forall_horHomology_verHomology`: the degree-1 edge epimorphism and
  pointwise vanishing transfer corollaries of Theorem 2.4.
* `whiskeringLeft_cHomology_iso`, `fimPermPullback`, `fimDeg_fimPermPullback`,
  `homDeg_fimPermPullback`, `fimReg_fimPermPullback`, `kerShift_fimPermPullback_iso`,
  `kerShift_swap_iso`: transport of `CMod` homology along category equivalences and coordinate
  permutation invariance for `FIM m`-modules.
* `fimToProd`, `fimRestrictRight`, `fimRestrictLeft`, `isFreeInDegLE_fimRestrictRight`,
  `isFreeInDegLE_fimRestrictLeft`, `isPresentedInDegLE_fimRestrictRight`,
  `isPresentedInDegLE_fimRestrictLeft`, `fimRestrictRight_verHomology_iso`,
  `fimRestrictLeft_horHomology_iso`: `FIM (m + 1)` splitting and restriction functors and their
  interaction with generation, presentation, and homology.
* `horSubmodule_fimToProd_kerShift_eq_bot`, `horHomologyZero_fimToProd_kerShift_iso`,
  `verHomologyZero_fimToProd_kerShift_iso`, `homDeg_zero_fimRestrictRight_kerShift_le`,
  `homDeg_one_fimRestrictRight_kerShift_le`: Lemma 3.1 and Equations (3.1)–(3.2).

## Source correspondence

* Section 2.3 (Theorem 2.4) of `gt-v2_4.tex`: `prodSpectralSeqI`, `prodSpectralSeqII`, and their
  page-2, filtration, edge-epimorphism, and vanishing-transfer results.
* Section 3.1 (Lemma 3.1, Eq. (3.1)–(3.2)) of `gt-v2_4.tex`:
  `horHomologyZero_fimToProd_kerShift_iso`, `verHomologyZero_fimToProd_kerShift_iso`,
  `homDeg_zero_fimRestrictRight_kerShift_le`, `homDeg_one_fimRestrictRight_kerShift_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

open CategoryTheory Limits

namespace Papers.arxiv_2407_20428

section ProductSpectralSequences

universe u v

variable {k : Type u} [CommRing k]
variable {A : Type v} [SmallCategory A] {B : Type v} [SmallCategory B]

private lemma horHomologyZero_isFAcyclic_ver [IsDirectedCat A]
    (P : CMod k (A × B)) [Projective P] :
    IsFAcyclic (verHomologyZero (k := k) (A := A) (B := B))
      ((horHomologyZero (k := k) (A := A) (B := B)).obj P) :=
  (isFAcyclic_iff _ _).2 fun q ↦
    isZero_verHomology_succ_horHomologyZero_of_projective P q

private lemma verHomologyZero_isFAcyclic_hor [IsDirectedCat B]
    (P : CMod k (A × B)) [Projective P] :
    IsFAcyclic (horHomologyZero (k := k) (A := A) (B := B))
      ((verHomologyZero (k := k) (A := A) (B := B)).obj P) :=
  (isFAcyclic_iff _ _).2 fun q ↦
    isZero_horHomology_succ_verHomologyZero_of_projective P q

/-- First convergent first-quadrant product spectral sequence:
`{}^{I}E^2_{p,q} = H^\ver_p(H^\hor_q(V)) \Rightarrow H^{A \times B}_{p+q}(V)`. -/
def prodSpectralSeqI (V : CMod k (A × B)) :
    SpectralSequence (CMod k (A × B)) (fun r ↦ ComplexShape.up' (-r, r - 1)) 2 :=
  grothendieckSpectralSequence
    (horHomologyZero (k := k) (A := A) (B := B))
    (verHomologyZero (k := k) (A := A) (B := B)) V

/-- The `E²`-page of `prodSpectralSeqI V` vanishes outside the first quadrant. -/
theorem isZero_prodSpectralSeqI_pageTwo_of_neg (V : CMod k (A × B)) (p q : ℤ)
    (h : p < 0 ∨ q < 0) :
    IsZero (((prodSpectralSeqI V).page 2 le_rfl).X (p, q)) :=
  isZero_grothendieckPageTwo_of_neg
    (horHomologyZero (k := k) (A := A) (B := B))
    (verHomologyZero (k := k) (A := A) (B := B)) V p q h

/-- Identification of the `E²`-page of `prodSpectralSeqI V` with
`H^\ver_p(H^\hor_q(V))`. -/
def prodSpectralSeqI_pageTwoIso (V : CMod k (A × B)) (p q : ℕ) :
    ((prodSpectralSeqI V).page 2 le_rfl).X (p, q) ≅
      (verHomology (k := k) (A := A) (B := B) p).obj
        ((horHomology (k := k) (A := A) (B := B) q).obj V) :=
  grothendieckPageTwoIso
    (horHomologyZero (k := k) (A := A) (B := B))
    (verHomologyZero (k := k) (A := A) (B := B)) V p q

/-- Exhaustion of the abutment filtration for `prodSpectralSeqI V`:
`F_{n+1} \cong H^{A \times B}_n(V)`. -/
def prodSpectralSeqI_filtrationTopIso [IsDirectedCat A] (V : CMod k (A × B)) (n : ℕ) :
    grothendieckFiltration
      (horHomologyZero (k := k) (A := A) (B := B))
      (verHomologyZero (k := k) (A := A) (B := B)) V n ((n : ℤ) + 1) ≅
      (cHomology (k := k) (C := A × B) n).obj V :=
  grothendieckFiltrationTopIso
    (horHomologyZero (k := k) (A := A) (B := B))
    (verHomologyZero (k := k) (A := A) (B := B))
    (fun P _ ↦ horHomologyZero_isFAcyclic_ver P) V n ≪≫
    (natIsoLeftDerived (verCompHorHomologyZeroIso (k := k) (A := A) (B := B)) n).app V

/-- Graded pieces of the abutment filtration for `prodSpectralSeqI V`: for stabilized pages `r`,
`{}^{I}E^r_{s, n-s} \cong F_{s+1} / F_s`. -/
def prodSpectralSeqI_filtrationGradedIso (V : CMod k (A × B)) (n s : ℕ) (hs : s ≤ n)
    (r : ℤ) (hr : 2 ≤ r) (hr₁ : (s : ℤ) + 1 ≤ r) (hr₂ : ((n - s : ℕ) : ℤ) + 2 ≤ r) :
    ((prodSpectralSeqI V).page r hr).X (s, ((n - s : ℕ) : ℤ)) ≅
      cokernel (grothendieckFiltrationMap
        (horHomologyZero (k := k) (A := A) (B := B))
        (verHomologyZero (k := k) (A := A) (B := B)) V n s) :=
  grothendieckFiltrationGradedIso
    (horHomologyZero (k := k) (A := A) (B := B))
    (verHomologyZero (k := k) (A := A) (B := B)) V n s hs r hr hr₁ hr₂

/-- Second convergent first-quadrant product spectral sequence:
`{}^{II}E^2_{p,q} = H^\hor_p(H^\ver_q(V)) \Rightarrow H^{A \times B}_{p+q}(V)`. -/
def prodSpectralSeqII (V : CMod k (A × B)) :
    SpectralSequence (CMod k (A × B)) (fun r ↦ ComplexShape.up' (-r, r - 1)) 2 :=
  grothendieckSpectralSequence
    (verHomologyZero (k := k) (A := A) (B := B))
    (horHomologyZero (k := k) (A := A) (B := B)) V

/-- The `E²`-page of `prodSpectralSeqII V` vanishes outside the first quadrant. -/
theorem isZero_prodSpectralSeqII_pageTwo_of_neg (V : CMod k (A × B)) (p q : ℤ)
    (h : p < 0 ∨ q < 0) :
    IsZero (((prodSpectralSeqII V).page 2 le_rfl).X (p, q)) :=
  isZero_grothendieckPageTwo_of_neg
    (verHomologyZero (k := k) (A := A) (B := B))
    (horHomologyZero (k := k) (A := A) (B := B)) V p q h

/-- Identification of the `E²`-page of `prodSpectralSeqII V` with
`H^\hor_p(H^\ver_q(V))`. -/
def prodSpectralSeqII_pageTwoIso (V : CMod k (A × B)) (p q : ℕ) :
    ((prodSpectralSeqII V).page 2 le_rfl).X (p, q) ≅
      (horHomology (k := k) (A := A) (B := B) p).obj
        ((verHomology (k := k) (A := A) (B := B) q).obj V) :=
  grothendieckPageTwoIso
    (verHomologyZero (k := k) (A := A) (B := B))
    (horHomologyZero (k := k) (A := A) (B := B)) V p q

/-- Exhaustion of the abutment filtration for `prodSpectralSeqII V`:
`F_{n+1} \cong H^{A \times B}_n(V)`. -/
def prodSpectralSeqII_filtrationTopIso [IsDirectedCat B] (V : CMod k (A × B)) (n : ℕ) :
    grothendieckFiltration
      (verHomologyZero (k := k) (A := A) (B := B))
      (horHomologyZero (k := k) (A := A) (B := B)) V n ((n : ℤ) + 1) ≅
      (cHomology (k := k) (C := A × B) n).obj V :=
  grothendieckFiltrationTopIso
    (verHomologyZero (k := k) (A := A) (B := B))
    (horHomologyZero (k := k) (A := A) (B := B))
    (fun P _ ↦ verHomologyZero_isFAcyclic_hor P) V n ≪≫
    (natIsoLeftDerived (horCompVerHomologyZeroIso (k := k) (A := A) (B := B)) n).app V

/-- Graded pieces of the abutment filtration for `prodSpectralSeqII V`: for stabilized pages `r`,
`{}^{II}E^r_{s, n-s} \cong F_{s+1} / F_s`. -/
def prodSpectralSeqII_filtrationGradedIso (V : CMod k (A × B)) (n s : ℕ) (hs : s ≤ n)
    (r : ℤ) (hr : 2 ≤ r) (hr₁ : (s : ℤ) + 1 ≤ r) (hr₂ : ((n - s : ℕ) : ℤ) + 2 ≤ r) :
    ((prodSpectralSeqII V).page r hr).X (s, ((n - s : ℕ) : ℤ)) ≅
      cokernel (grothendieckFiltrationMap
        (verHomologyZero (k := k) (A := A) (B := B))
        (horHomologyZero (k := k) (A := A) (B := B)) V n s) :=
  grothendieckFiltrationGradedIso
    (verHomologyZero (k := k) (A := A) (B := B))
    (horHomologyZero (k := k) (A := A) (B := B)) V n s hs r hr hr₁ hr₂

/-- Degree-1 edge epimorphism `H^{A \times B}_1(V) \twoheadrightarrow H^\ver_1(H^\hor_0(V))`
from the first product spectral sequence. -/
def prodEdgeEpi₁ [IsDirectedCat A] (V : CMod k (A × B)) :
    (cHomology (k := k) (C := A × B) 1).obj V ⟶
      (verHomology (k := k) (A := A) (B := B) 1).obj
        ((horHomologyZero (k := k) (A := A) (B := B)).obj V) :=
  ((natIsoLeftDerived (verCompHorHomologyZeroIso (k := k) (A := A) (B := B)) 1).app V).inv ≫
    grothendieckEdgeEpi₁
      (horHomologyZero (k := k) (A := A) (B := B))
      (verHomologyZero (k := k) (A := A) (B := B))
      (fun P _ ↦ horHomologyZero_isFAcyclic_ver P) V

instance instEpiProdEdgeEpi₁ [IsDirectedCat A] (V : CMod k (A × B)) : Epi (prodEdgeEpi₁ V) := by
  let e := (natIsoLeftDerived
    (verCompHorHomologyZeroIso (k := k) (A := A) (B := B)) 1).app V
  have : IsIso e.inv := e.isIso_inv
  have : Epi e.inv := IsIso.epi_of_iso e.inv
  exact epi_comp e.inv (grothendieckEdgeEpi₁ _ _ _ V)

/-- Pointwise vanishing transfer from the first product spectral sequence: if
`(H^\ver_p(H^\hor_q(V)))_{(X,Y)} = 0` for all `p + q = n`, then
`(H^{A \times B}_n(V))_{(X,Y)} = 0`. -/
theorem isZero_cHomology_obj_of_forall_verHomology_horHomology [IsDirectedCat A]
    (V : CMod k (A × B)) (n : ℕ) (X : A) (Y : B)
    (h : ∀ p q : ℕ, p + q = n →
      IsZero (((verHomology (k := k) (A := A) (B := B) p).obj
        ((horHomology (k := k) (A := A) (B := B) q).obj V)).obj (X, Y))) :
    IsZero (((cHomology (k := k) (C := A × B) n).obj V).obj (X, Y)) := by
  let E := (evaluation (A × B) (ModuleCat.{max u v} k)).obj (X, Y)
  have hcomp : IsZero (E.obj
      (((horHomologyZero (k := k) (A := A) (B := B) ⋙
        verHomologyZero (k := k) (A := A) (B := B)).leftDerived n).obj V)) :=
    isZero_map_leftDerived_comp_of_exact
      (horHomologyZero (k := k) (A := A) (B := B))
      (verHomologyZero (k := k) (A := A) (B := B)) E
      (fun P _ ↦ horHomologyZero_isFAcyclic_ver P) V n h
  exact hcomp.of_iso
    (E.mapIso ((natIsoLeftDerived
      (verCompHorHomologyZeroIso (k := k) (A := A) (B := B)) n).app V)).symm

/-- Pointwise vanishing transfer from the second product spectral sequence: if
`(H^\hor_p(H^\ver_q(V)))_{(X,Y)} = 0` for all `p + q = n`, then
`(H^{A \times B}_n(V))_{(X,Y)} = 0`. -/
theorem isZero_cHomology_obj_of_forall_horHomology_verHomology [IsDirectedCat B]
    (V : CMod k (A × B)) (n : ℕ) (X : A) (Y : B)
    (h : ∀ p q : ℕ, p + q = n →
      IsZero (((horHomology (k := k) (A := A) (B := B) p).obj
        ((verHomology (k := k) (A := A) (B := B) q).obj V)).obj (X, Y))) :
    IsZero (((cHomology (k := k) (C := A × B) n).obj V).obj (X, Y)) := by
  let E := (evaluation (A × B) (ModuleCat.{max u v} k)).obj (X, Y)
  have hcomp : IsZero (E.obj
      (((verHomologyZero (k := k) (A := A) (B := B) ⋙
        horHomologyZero (k := k) (A := A) (B := B)).leftDerived n).obj V)) :=
    isZero_map_leftDerived_comp_of_exact
      (verHomologyZero (k := k) (A := A) (B := B))
      (horHomologyZero (k := k) (A := A) (B := B)) E
      (fun P _ ↦ verHomologyZero_isFAcyclic_hor P) V n h
  exact hcomp.of_iso
    (E.mapIso ((natIsoLeftDerived
      (horCompVerHomologyZeroIso (k := k) (A := A) (B := B)) n).app V)).symm

end ProductSpectralSequences

section EquivalenceTransport

universe u v

variable {k : Type u} [CommRing k]
variable {C : Type v} [SmallCategory C] {D : Type v} [SmallCategory D]

private theorem homRel_equiv_iff (e : C ≌ D) {X Y : C} :
    homRel (e.functor.obj X) (e.functor.obj Y) ↔ homRel X Y :=
  ⟨fun ⟨g⟩ ↦ ⟨(e.unitIso.app X).hom ≫ e.inverse.map g ≫ (e.unitIso.app Y).inv⟩,
   fun ⟨f⟩ ↦ ⟨e.functor.map f⟩⟩

private theorem homStrictRel_equiv_iff (e : C ≌ D) {X Y : C} :
    homStrictRel (e.functor.obj X) (e.functor.obj Y) ↔ homStrictRel X Y :=
  and_congr (homRel_equiv_iff e) (not_congr (homRel_equiv_iff e))

/-- Pullback of a principal projective module along a category equivalence `e : C ≌ D`:
`e.functor ⋙ M^D(W) ≅ M^C(e.inverse.obj W)`. -/
def whiskeringLeft_principalProj_iso (e : C ≌ D) (W : D) :
    ((Functor.whiskeringLeft C D (ModuleCat.{max u v} k)).obj e.functor).obj
      (principalProj (k := k) W) ≅
      principalProj (k := k) (e.inverse.obj W) := by
  let adj := e.symm.toAdjunction
  let eqv (X : C) : (W ⟶ e.functor.obj X) ≃ (e.inverse.obj W ⟶ X) :=
    (adj.homEquiv W X).symm
  refine NatIso.ofComponents
    (fun X ↦
      { hom := ModuleCat.ofHom (Finsupp.lmapDomain k k (eqv X))
        inv := ModuleCat.ofHom (Finsupp.lmapDomain k k (eqv X).symm)
        hom_inv_id := ModuleCat.hom_ext <| Finsupp.lhom_ext' fun f ↦
          LinearMap.ext_ring <| by
            change Finsupp.mapDomain (eqv X).symm
              (Finsupp.mapDomain (eqv X) (Finsupp.single f (1 : k))) = Finsupp.single f (1 : k)
            rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single, Equiv.symm_apply_apply]
        inv_hom_id := ModuleCat.hom_ext <| Finsupp.lhom_ext' fun f ↦
          LinearMap.ext_ring <| by
            change Finsupp.mapDomain (eqv X)
              (Finsupp.mapDomain (eqv X).symm (Finsupp.single f (1 : k))) =
                Finsupp.single f (1 : k)
            rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single, Equiv.apply_symm_apply] })
    (fun {X Y} g ↦ ModuleCat.hom_ext <| Finsupp.lhom_ext' fun f ↦ LinearMap.ext_ring <| by
      have hnat : eqv Y (f ≫ e.functor.map g) = eqv X f ≫ g := by
        apply (adj.homEquiv W Y).injective
        simp only [eqv, Equiv.apply_symm_apply, adj.homEquiv_naturality_right]
        rfl
      change Finsupp.mapDomain (eqv Y) (((principalProj (k := k) W).map (e.functor.map g)).hom
        (Finsupp.single f (1 : k))) =
        ((principalProj (k := k) (e.inverse.obj W)).map g).hom
          (Finsupp.mapDomain (eqv X) (Finsupp.single f (1 : k)))
      rw [principalProj_map_single, Finsupp.mapDomain_single, Finsupp.mapDomain_single,
        principalProj_map_single, hnat])

/-- Pullback along a category equivalence preserves projective modules. -/
private theorem projective_whiskeringLeftEquiv (e : C ≌ D) (P : CMod k D) [Projective P] :
    Projective (((Functor.whiskeringLeft C D (ModuleCat.{max u v} k)).obj e.functor).obj P) := by
  let F := (Functor.whiskeringLeft C D (ModuleCat.{max u v} k)).obj e.functor
  let G := (Functor.whiskeringLeft D C (ModuleCat.{max u v} k)).obj e.inverse
  let E : CMod k D ≌ CMod k C :=
    { functor := F
      inverse := G
      unitIso := NatIso.ofComponents
        (fun V ↦ NatIso.ofComponents (fun Y ↦ V.mapIso (e.counitIso.app Y).symm)
          (fun {Y₁ Y₂} g ↦ by
            simp only [Functor.id_obj, Functor.comp_obj, Functor.whiskeringLeft_obj_obj,
              Functor.mapIso_symm, Iso.symm_hom, Functor.mapIso_inv, Functor.comp_map,
              ← V.map_comp, F, G]
            exact congrArg V.map (e.counitIso.inv.naturality g)))
        (fun {U V} α ↦ NatTrans.ext <| funext fun Y ↦ by
          dsimp [F, G]; exact (α.naturality (e.counitIso.inv.app Y)).symm)
      counitIso := NatIso.ofComponents
        (fun W ↦ NatIso.ofComponents (fun X ↦ W.mapIso (e.unitIso.app X).symm)
          (fun {X₁ X₂} f ↦ by
            simp only [Functor.comp_obj, Functor.whiskeringLeft_obj_obj, Functor.id_obj,
              Functor.mapIso_symm, Iso.symm_hom, Functor.mapIso_inv, Functor.comp_map,
              ← W.map_comp, F, G]
            exact congrArg W.map (e.unitIso.inv.naturality f)))
        (fun {U V} β ↦ NatTrans.ext <| funext fun X ↦ by
          dsimp [F, G]; exact (β.naturality (e.unitIso.inv.app X)).symm)
      functor_unitIso_comp := fun V ↦ NatTrans.ext <| funext fun X ↦ by
        dsimp [F, G]
        rw [← V.map_comp]
        have hc : e.counitIso.inv.app (e.functor.obj X) ≫ e.functor.map (e.unitIso.inv.app X) =
            𝟙 (e.functor.obj X) := by
          have hinv : e.counitIso.inv.app (e.functor.obj X) =
              e.functor.map (e.unitIso.hom.app X) := by
            rw [← cancel_mono (e.counitIso.hom.app (e.functor.obj X)), Iso.inv_hom_id_app]
            exact (e.functor_unitIso_comp X).symm
          rw [hinv, ← e.functor.map_comp, Iso.hom_inv_id_app, e.functor.map_id]; rfl
        rw [hc, V.map_id] }
  refine ⟨fun {X Y} f g hg ↦ ?_⟩
  have hGg : Epi (G.map g) := inferInstance
  obtain ⟨h, hh⟩ := Projective.factors ((E.unitIso.app P).hom ≫ G.map f) (G.map g)
  refine ⟨F.map h ≫ (E.counitIso.app X).hom, ?_⟩
  have hnat_g : F.map (G.map g) ≫ (E.counitIso.app Y).hom = (E.counitIso.app X).hom ≫ g :=
    E.counitIso.hom.naturality g
  have hnat_f : F.map (G.map f) ≫ (E.counitIso.app Y).hom = (E.counitIso.app (F.obj P)).hom ≫ f :=
    E.counitIso.hom.naturality f
  have htri : F.map (E.unitIso.app P).hom ≫ (E.counitIso.app (F.obj P)).hom = 𝟙 (F.obj P) :=
    E.functor_unitIso_comp P
  rw [Category.assoc, ← hnat_g, ← Category.assoc, ← F.map_comp, hh, F.map_comp, Category.assoc,
    hnat_f, ← Category.assoc, htri, Category.id_comp]

private theorem tildeSubmodule_whiskeringLeft_equiv
    (e : C ≌ D) (V : CMod k D) (X : C) :
    tildeSubmodule V (e.functor.obj X) =
      tildeSubmodule
        (((Functor.whiskeringLeft C D (ModuleCat.{max u v} k)).obj e.functor).obj V) X := by
  let F := (Functor.whiskeringLeft C D (ModuleCat.{max u v} k)).obj e.functor
  refine le_antisymm ?_ ?_
  · rw [tildeSubmodule_le_iff]
    intro Z hZX g v
    let W : C := e.inverse.obj Z
    have hWX_D : homStrictRel (e.functor.obj W) (e.functor.obj X) :=
      homStrictRel_of_homRel_of_homStrictRel ⟨(e.counitIso.app Z).hom⟩ hZX
    have hWX : homStrictRel W X := (homStrictRel_equiv_iff e).1 hWX_D
    let f : W ⟶ X := e.functor.preimage ((e.counitIso.app Z).hom ≫ g)
    have hf : e.functor.map f = (e.counitIso.app Z).hom ≫ g := e.functor.map_preimage _
    have hv : (V.map g).hom v =
        ((F.obj V).map f).hom ((V.map (e.counitIso.app Z).inv).hom v) := by
      change (V.map g).hom v =
        (V.map (e.functor.map f)).hom ((V.map (e.counitIso.app Z).inv).hom v)
      rw [hf]
      have hc := DFunLike.congr_fun
        (congrArg ModuleCat.Hom.hom
          (V.map_comp (e.counitIso.app Z).inv ((e.counitIso.app Z).hom ≫ g))) v
      simp only [Iso.inv_hom_id_assoc, ModuleCat.hom_comp, LinearMap.comp_apply] at hc
      exact hc
    rw [hv]
    exact map_mem_tildeSubmodule (F.obj V) hWX f _
  · rw [tildeSubmodule_le_iff]
    intro W hWX f v
    exact map_mem_tildeSubmodule V ((homStrictRel_equiv_iff e).2 hWX) (e.functor.map f) v

/-- Degree-zero `CMod` homology commutes with pullback along a category equivalence `e : C ≌ D`. -/
def cHomologyZeroCompWhiskeringLeftIso (e : C ≌ D) :
    cHomologyZero (k := k) (C := D) ⋙
        (Functor.whiskeringLeft C D (ModuleCat.{max u v} k)).obj e.functor ≅
      (Functor.whiskeringLeft C D (ModuleCat.{max u v} k)).obj e.functor ⋙
        cHomologyZero (k := k) (C := C) :=
  NatIso.ofComponents
    (fun V ↦
      NatIso.ofComponents
        (fun X ↦
          (Submodule.quotEquivOfEq (tildeSubmodule V (e.functor.obj X))
            (tildeSubmodule
              (((Functor.whiskeringLeft C D (ModuleCat.{max u v} k)).obj e.functor).obj V) X)
            (tildeSubmodule_whiskeringLeft_equiv e V X)).toModuleIso)
        (fun {X₁ X₂} f ↦ ModuleCat.hom_ext <| LinearMap.ext fun q ↦ by
          obtain ⟨_, rfl⟩ := Submodule.Quotient.mk_surjective _ q; rfl))
    (fun {U V} α ↦ NatTrans.ext <| funext fun X ↦ ModuleCat.hom_ext <| LinearMap.ext fun q ↦ by
      obtain ⟨_, rfl⟩ := Submodule.Quotient.mk_surjective _ q; rfl)

/-- For every `i : ℕ`, `CMod` homology commutes with pullback along a category equivalence
`e : C ≌ D`: `e^*(H^D_i(V)) \cong H^C_i(e^* V)`. -/
def whiskeringLeft_cHomology_iso (e : C ≌ D) (i : ℕ) :
    cHomology (k := k) (C := D) i ⋙
        (Functor.whiskeringLeft C D (ModuleCat.{max u v} k)).obj e.functor ≅
      (Functor.whiskeringLeft C D (ModuleCat.{max u v} k)).obj e.functor ⋙
        cHomology (k := k) (C := C) i :=
  let F := (Functor.whiskeringLeft C D (ModuleCat.{max u v} k)).obj e.functor
  have : F.PreservesHomology := Functor.preservesHomology_of_preservesEpis_and_kernels F
  (leftDerivedCompExactIso (cHomologyZero (k := k) (C := D)) F i).symm ≪≫
    natIsoLeftDerived (cHomologyZeroCompWhiskeringLeftIso (k := k) e) i ≪≫
    leftDerivedExactCompIso F (cHomologyZero (k := k) (C := C))
      (fun P _ ↦ projective_whiskeringLeftEquiv e P) i

end EquivalenceTransport

section FIMPermutationAndRestrictions

universe u

variable {k : Type u} [CommRing k]

private theorem fi_homStrictRel_iff (a b : FI) : homStrictRel a b ↔ a.val < b.val := by
  constructor
  · intro h
    obtain ⟨f⟩ := h.1
    have hle : a.val ≤ b.val := FI.val_le_of_hom f
    have hne : a.val ≠ b.val := fun heq ↦ ne_of_homStrictRel h (FI.ext heq)
    omega
  · intro hlt
    exact homStrictRel_of_hom_ne ⟨Fin.castLEEmb (le_of_lt hlt)⟩ fun h ↦ by
      have : a.val = b.val := congrArg FI.val h; omega

private theorem withTop_eq_of_le_coe_iff {a b : WithTop ℤ}
    (ha : ((-1 : ℤ) : WithTop ℤ) ≤ a) (hb : ((-1 : ℤ) : WithTop ℤ) ≤ b)
    (h : ∀ c : ℤ, -1 ≤ c → (a ≤ (c : WithTop ℤ) ↔ b ≤ (c : WithTop ℤ))) : a = b := by
  cases a with
  | top =>
    cases b with
    | top => rfl
    | coe y =>
      have hy : -1 ≤ y := WithTop.coe_le_coe.1 hb
      exact (WithTop.not_top_le_coe y ((h y hy).2 le_rfl)).elim
  | coe x =>
    have hx : -1 ≤ x := WithTop.coe_le_coe.1 ha
    cases b with
    | top =>
      exact (WithTop.not_top_le_coe x ((h x hx).1 le_rfl)).elim
    | coe y =>
      have hy : -1 ≤ y := WithTop.coe_le_coe.1 hb
      exact congrArg (fun z : ℤ ↦ (z : WithTop ℤ))
        (le_antisymm (WithTop.coe_le_coe.1 ((h y hy).2 le_rfl))
          (WithTop.coe_le_coe.1 ((h x hx).1 le_rfl)))

/-- Coordinate-permutation pullback functor `CMod k (FIM m) ⥤ CMod k (FIM m)` induced by
`σ : Equiv.Perm (Fin m)`. -/
@[expose] def fimPermPullback {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    CMod k (FIM m) ⥤ CMod k (FIM m) :=
  (Functor.whiskeringLeft (FIM m) (FIM m) (ModuleCat.{u} k)).obj (fimPermFunctor σ)

instance instAdditiveFimPermPullback {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    (fimPermPullback (k := k) σ).Additive :=
  inferInstanceAs ((Functor.whiskeringLeft _ _ _).obj (fimPermFunctor σ)).Additive

instance instPreservesFiniteLimitsFimPermPullback {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    PreservesFiniteLimits (fimPermPullback (k := k) σ) :=
  inferInstanceAs (PreservesFiniteLimits ((Functor.whiskeringLeft _ _ _).obj (fimPermFunctor σ)))

instance instPreservesFiniteColimitsFimPermPullback {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    PreservesFiniteColimits (fimPermPullback (k := k) σ) :=
  inferInstanceAs (PreservesFiniteColimits ((Functor.whiskeringLeft _ _ _).obj (fimPermFunctor σ)))

instance instPreservesHomologyFimPermPullback {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    (fimPermPullback (k := k) σ).PreservesHomology :=
  Functor.preservesHomology_of_preservesEpis_and_kernels _

@[simp] theorem fimPermPullback_obj_obj {m : ℕ} (σ : Equiv.Perm (Fin m)) (V : CMod k (FIM m))
    (a : FIM m) : ((fimPermPullback σ).obj V).obj a = V.obj ⟨fun i ↦ a.val (σ i)⟩ := rfl

/-- `fimPermPullback σ` commutes with `cHomology i`. -/
def fimPermPullback_cHomology_iso {m : ℕ} (σ : Equiv.Perm (Fin m)) (i : ℕ) :
    cHomology (k := k) (C := FIM m) i ⋙ fimPermPullback (k := k) σ ≅
      fimPermPullback (k := k) σ ⋙ cHomology (k := k) (C := FIM m) i :=
  whiskeringLeft_cHomology_iso (k := k) (fimPermEquiv σ) i

/-- `fimDeg` is invariant under coordinate permutation. -/
theorem fimDeg_fimPermPullback {m : ℕ} (σ : Equiv.Perm (Fin m)) (V : CMod k (FIM m)) :
    fimDeg ((fimPermPullback σ).obj V) = fimDeg V := by
  refine withTop_eq_of_le_coe_iff (neg_one_le_fimDeg _) (neg_one_le_fimDeg _) fun d hd ↦ ?_
  rw [fimDeg_le_coe_iff _ hd, fimDeg_le_coe_iff _ hd]
  constructor
  · intro h n hn
    have hpre : ((fimPermFunctor σ).obj ((fimPermFunctor σ.symm).obj n)) = n :=
      FIM.ext <| funext fun i ↦ congrArg n.val (σ.symm_apply_apply i)
    have hwt : fimWeight ((fimPermFunctor σ.symm).obj n) = fimWeight n :=
      fimWeight_fimPermFunctor_obj σ.symm n
    have hz := h ((fimPermFunctor σ.symm).obj n) (by rw [hwt]; exact hn)
    change IsZero (V.obj ((fimPermFunctor σ).obj ((fimPermFunctor σ.symm).obj n))) at hz
    rwa [hpre] at hz
  · intro h n hn
    change IsZero (V.obj ((fimPermFunctor σ).obj n))
    exact h ((fimPermFunctor σ).obj n) (by rw [fimWeight_fimPermFunctor_obj]; exact hn)

/-- `homDeg` is invariant under coordinate permutation. -/
theorem homDeg_fimPermPullback {m : ℕ} (σ : Equiv.Perm (Fin m)) (V : CMod k (FIM m)) (i : ℕ) :
    homDeg ((fimPermPullback σ).obj V) i = homDeg V i :=
  calc homDeg ((fimPermPullback σ).obj V) i
      = fimDeg ((fimPermPullback σ).obj ((cHomology (k := k) (C := FIM m) i).obj V)) :=
        fimDeg_of_iso ((fimPermPullback_cHomology_iso σ i).app V).symm
    _ = homDeg V i := fimDeg_fimPermPullback σ _

/-- `fimReg` is invariant under coordinate permutation. -/
theorem fimReg_fimPermPullback {m : ℕ} (σ : Equiv.Perm (Fin m)) (V : CMod k (FIM m)) :
    fimReg ((fimPermPullback σ).obj V) = fimReg V := by
  refine withTop_eq_of_le_coe_iff (neg_one_le_fimReg _) (neg_one_le_fimReg _) fun c hc ↦ ?_
  simp only [fimReg_le_coe_iff _ hc, homDeg_fimPermPullback]

/-- `fimPermPullback σ` preserves free `FIM m`-modules generated in degree `≤ d`. -/
theorem isFreeInDegLE_fimPermPullback {m : ℕ} (σ : Equiv.Perm (Fin m))
    {P : CMod k (FIM m)} {d : ℤ} (hP : IsFreeInDegLE P d) :
    IsFreeInDegLE ((fimPermPullback σ).obj P) d := by
  obtain ⟨hd, J, w, hw, ⟨e⟩⟩ := hP
  have : PreservesColimitsOfShape (Discrete J) (fimPermPullback (k := k) σ) :=
    whiskeringLeft_preservesColimitsOfShape (D := ModuleCat.{u} k) (Discrete J) (fimPermFunctor σ)
  have e₁ : (fimPermPullback σ).obj P ≅
      ∐ fun j : J ↦ (fimPermPullback σ).obj (principalProj (k := k) (w j)) :=
    (fimPermPullback σ).mapIso e ≪≫
      PreservesCoproduct.iso (fimPermPullback σ) (fun j : J ↦ principalProj (k := k) (w j))
  have e₂ : (∐ fun j : J ↦ (fimPermPullback σ).obj (principalProj (k := k) (w j))) ≅
      ∐ fun j : J ↦ principalProj (k := k) ((fimPermEquiv σ).inverse.obj (w j)) :=
    Sigma.mapIso fun j ↦ whiskeringLeft_principalProj_iso (fimPermEquiv σ) (w j)
  exact IsFreeInDegLE.of_iso_sigma hd (fun j ↦ (fimPermEquiv σ).inverse.obj (w j))
    (fun j ↦ by
      have hwt : fimWeight ((fimPermEquiv σ).inverse.obj (w j)) = fimWeight (w j) :=
        fimWeight_fimPermFunctor_obj σ.symm (w j)
      rw [hwt]; exact hw j)
    (e₁ ≪≫ e₂)

/-- `fimPermPullback σ` preserves generation in degree `≤ d`. -/
theorem isGeneratedInDegLE_fimPermPullback {m : ℕ} (σ : Equiv.Perm (Fin m))
    {V : CMod k (FIM m)} {d : ℤ} (hV : IsGeneratedInDegLE V d) :
    IsGeneratedInDegLE ((fimPermPullback σ).obj V) d := by
  change homDeg ((fimPermPullback σ).obj V) 0 ≤ (d : WithTop ℤ)
  rw [homDeg_fimPermPullback]
  exact hV

/-- `fimPermPullback σ` preserves presentation in degrees `(d, r)`. -/
theorem isPresentedInDegLE_fimPermPullback {m : ℕ} (σ : Equiv.Perm (Fin m))
    {V : CMod k (FIM m)} {d r : ℤ} (hV : IsPresentedInDegLE V d r) :
    IsPresentedInDegLE ((fimPermPullback σ).obj V) d r := by
  obtain ⟨S, rfl, hS, hP, hK⟩ := hV
  have := hS.mono_f
  have := hS.epi_g
  have : Mono ((fimPermPullback σ).map S.f) := Functor.map_mono (fimPermPullback σ) S.f
  have : Epi ((fimPermPullback σ).map S.g) := Functor.map_epi (fimPermPullback σ) S.g
  exact ⟨(fimPermPullback σ).mapShortComplex.obj S, rfl, hS.map (fimPermPullback σ),
    isFreeInDegLE_fimPermPullback σ hP, isGeneratedInDegLE_fimPermPullback σ hK⟩

private def fimCongrIso' {m : ℕ} {a b : FIM m} (h : ∀ i, a.val i = b.val i) : a ≅ b :=
  ⟨⟨fun i ↦ (finCongr (h i)).toEmbedding⟩, ⟨fun i ↦ (finCongr (h i)).symm.toEmbedding⟩,
    FIM.hom_ext fun _ _ ↦ Fin.ext rfl, FIM.hom_ext fun _ _ ↦ Fin.ext rfl⟩

private theorem fimPermIota_val {m : ℕ} (σ : Equiv.Perm (Fin m)) (i : Fin m) (a : FIM m)
    (j : Fin m) :
    ((iota (σ i) ⋙ fimPermFunctor σ).obj a).val j =
      ((fimPermFunctor σ ⋙ iota i).obj a).val j := by
  change (fimAddBasis (σ i) a).val (σ j) = (fimAddBasis i ((fimPermFunctor σ).obj a)).val j
  by_cases hj : j = i
  · subst hj
    rw [fimAddBasis_val_self, fimAddBasis_val_self]; rfl
  · have hσ : σ j ≠ σ i := fun h ↦ hj (σ.injective h)
    rw [fimAddBasis_val_ne hσ, fimAddBasis_val_ne hj]; rfl

private def fimPermIotaIso {m : ℕ} (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    iota (σ i) ⋙ fimPermFunctor σ ≅ fimPermFunctor σ ⋙ iota i :=
  NatIso.ofComponents
    (fun a ↦ fimCongrIso' (fimPermIota_val σ i a))
    (fun {a b} f ↦ FIM.hom_ext fun j x ↦ Fin.ext <| by
      change (((fimPermFunctor σ).map ((iota (σ i)).map f)).coord j x).val =
        (((iota i).map ((fimPermFunctor σ).map f)).coord j
          ((fimCongrIso' (fimPermIota_val σ i a)).hom.coord j x)).val
      by_cases hj : j = i
      · subst hj
        let x' : Fin (((iota (σ j)).obj a).val (σ j)) := x
        have h1 := iota_map_coord_self_val (σ j) f x'
        have h2 := iota_map_coord_self_val j ((fimPermFunctor σ).map f)
          ((fimCongrIso' (fimPermIota_val σ j a)).hom.coord j x)
        change (((iota (σ j)).map f).coord (σ j) x').val = _
        rw [h1, h2]
        exact congrArg (fun y ↦ (embLiftZero (f.coord (σ j)) y).val) (Fin.ext rfl)
      · have hσ : σ j ≠ σ i := fun h ↦ hj (σ.injective h)
        let x' : Fin (((iota (σ i)).obj a).val (σ j)) := x
        have h1 := iota_map_coord_ne_val hσ f x'
        have h2 := iota_map_coord_ne_val hj ((fimPermFunctor σ).map f)
          ((fimCongrIso' (fimPermIota_val σ i a)).hom.coord j x)
        change (((iota (σ i)).map f).coord (σ j) x').val = _
        rw [h1, h2]
        exact congrArg (fun y ↦ (f.coord (σ j) y).val) (Fin.ext rfl))

private theorem varpi_fimPermIotaIso {m : ℕ} (σ : Equiv.Perm (Fin m)) (i : Fin m) (a : FIM m) :
    (fimPermFunctor σ).map (varpi (σ i) a) ≫ (fimPermIotaIso σ i).hom.app a =
      varpi i ((fimPermFunctor σ).obj a) :=
  FIM.hom_ext fun j x ↦ Fin.ext <| by
    change (((fimPermFunctor σ).map (varpi (σ i) a)).coord j x).val =
      ((varpi i ((fimPermFunctor σ).obj a)).coord j x).val
    let x' : Fin (a.val (σ j)) := x
    by_cases hj : j = i
    · subst hj
      change ((varpi (σ j) a).coord (σ j) x').val = _
      rw [varpi_coord_self_val, varpi_coord_self_val]
    · have hσ : σ j ≠ σ i := fun h ↦ hj (σ.injective h)
      change ((varpi (σ i) a).coord (σ j) x').val = _
      rw [varpi_coord_ne_val hσ, varpi_coord_ne_val hj]

/-- Coordinate permutation conjugates `K_i` to `K_{σ i}`:
`K_{σ i}(σ^* V) \cong σ^*(K_i V)`. -/
def kerShift_fimPermPullback_iso {m : ℕ} (σ : Equiv.Perm (Fin m)) (i : Fin m)
    (V : CMod k (FIM m)) :
    (kerShift (k := k) (σ i)).obj ((fimPermPullback σ).obj V) ≅
      (fimPermPullback σ).obj ((kerShift (k := k) i).obj V) := by
  let eShift : (shiftFunctor (k := k) (σ i)).obj ((fimPermPullback σ).obj V) ≅
      (fimPermPullback σ).obj ((shiftFunctor (k := k) i).obj V) :=
    NatIso.ofComponents
      (fun a ↦ V.mapIso ((fimPermIotaIso σ i).app a))
      (fun {a b} f ↦ by
        change V.map ((iota (σ i) ⋙ fimPermFunctor σ).map f) ≫
            V.map ((fimPermIotaIso σ i).hom.app b) =
          V.map ((fimPermIotaIso σ i).hom.app a) ≫
            V.map ((fimPermFunctor σ ⋙ iota i).map f)
        rw [← V.map_comp, ← V.map_comp]
        exact congrArg V.map ((fimPermIotaIso σ i).hom.naturality f))
  have hsq : (shiftNat (k := k) (σ i)).app ((fimPermPullback σ).obj V) ≫ eShift.hom =
      (fimPermPullback σ).map ((shiftNat (k := k) i).app V) :=
    NatTrans.ext <| funext fun a ↦ by
      change V.map ((fimPermFunctor σ).map (varpi (σ i) a)) ≫
          V.map ((fimPermIotaIso σ i).hom.app a) =
        V.map (varpi i ((fimPermFunctor σ).obj a))
      rw [← V.map_comp, varpi_fimPermIotaIso]
  have hker₁ : kernel ((shiftNat (k := k) (σ i)).app ((fimPermPullback σ).obj V)) ≅
      kernel ((fimPermPullback σ).map ((shiftNat (k := k) i).app V)) :=
    kernel.mapIso _ _ (Iso.refl _) eShift (by simpa using hsq)
  exact hker₁ ≪≫ (PreservesKernel.iso (fimPermPullback σ) ((shiftNat (k := k) i).app V)).symm

/-- Transposing coordinates `0` and `i` identifies `K_0((swap 0 i)^* V)` with
`(swap 0 i)^*(K_i V)`. -/
def kerShift_swap_iso {m : ℕ} (i : Fin (m + 1)) (V : CMod k (FIM (m + 1))) :
    (kerShift (k := k) (0 : Fin (m + 1))).obj
        ((fimPermPullback (Equiv.swap (0 : Fin (m + 1)) i)).obj V) ≅
      (fimPermPullback (Equiv.swap (0 : Fin (m + 1)) i)).obj ((kerShift (k := k) i).obj V) := by
  have h0 : Equiv.swap (0 : Fin (m + 1)) i i = 0 := Equiv.swap_apply_right 0 i
  exact (eqToIso (by rw [h0])) ≪≫
    kerShift_fimPermPullback_iso (Equiv.swap (0 : Fin (m + 1)) i) i V

/-- Regularity of `K_i V` equals regularity of `K_0((swap 0 i)^* V)`. -/
theorem fimReg_kerShift_eq_swap_zero {m : ℕ} (i : Fin (m + 1)) (V : CMod k (FIM (m + 1))) :
    fimReg ((kerShift (k := k) i).obj V) =
      fimReg ((kerShift (k := k) (0 : Fin (m + 1))).obj
        ((fimPermPullback (Equiv.swap (0 : Fin (m + 1)) i)).obj V)) := by
  rw [← fimReg_fimPermPullback (Equiv.swap (0 : Fin (m + 1)) i),
    fimReg_of_iso (kerShift_swap_iso i V)]

/-- Splitting functor `CMod k (FIM (m + 1)) ⥤ CMod k (FI × FIM m)` obtained by pulling back along
the canonical equivalence `FI × FIM m ⥤ FIM (m + 1)`. -/
@[expose] def fimToProd {m : ℕ} : CMod k (FIM (m + 1)) ⥤ CMod k (FI × FIM m) :=
  (Functor.whiskeringLeft (FI × FIM m) (FIM (m + 1)) (ModuleCat.{u} k)).obj
    (fimSuccEquivProd m).inverse

instance instAdditiveFimToProd {m : ℕ} : (fimToProd (k := k) (m := m)).Additive :=
  inferInstanceAs ((Functor.whiskeringLeft _ _ _).obj (fimSuccEquivProd m).inverse).Additive

instance instPreservesFiniteLimitsFimToProd {m : ℕ} :
    PreservesFiniteLimits (fimToProd (k := k) (m := m)) :=
  inferInstanceAs (PreservesFiniteLimits
    ((Functor.whiskeringLeft _ _ _).obj (fimSuccEquivProd m).inverse))

instance instPreservesFiniteColimitsFimToProd {m : ℕ} :
    PreservesFiniteColimits (fimToProd (k := k) (m := m)) :=
  inferInstanceAs (PreservesFiniteColimits
    ((Functor.whiskeringLeft _ _ _).obj (fimSuccEquivProd m).inverse))

instance instPreservesHomologyFimToProd {m : ℕ} :
    (fimToProd (k := k) (m := m)).PreservesHomology :=
  Functor.preservesHomology_of_preservesEpis_and_kernels _

@[simp] theorem fimToProd_obj_obj {m : ℕ} (V : CMod k (FIM (m + 1))) (p : FI × FIM m) :
    ((fimToProd (k := k)).obj V).obj p = V.obj ⟨Fin.cons p.1.val p.2.val⟩ := rfl

/-- `fimToProd` commutes with `cHomology i`. -/
def fimToProd_cHomology_iso {m : ℕ} (i : ℕ) :
    cHomology (k := k) (C := FIM (m + 1)) i ⋙ fimToProd (k := k) (m := m) ≅
      fimToProd (k := k) (m := m) ⋙ cHomology (k := k) (C := FI × FIM m) i :=
  whiskeringLeft_cHomology_iso (k := k) (fimSuccEquivProd m).symm i

/-- Every object `n : FIM (m + 1)` splits as `Fin.cons (n.val 0) (fun j ↦ n.val j.succ)`. -/
theorem fim_eq_cons {m : ℕ} (n : FIM (m + 1)) :
    (⟨Fin.cons (n.val 0) (fun j ↦ n.val j.succ)⟩ : FIM (m + 1)) = n :=
  FIM.ext <| funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i

/-- Pointwise vanishing transfer on `FIM (m + 1)` from the first product spectral sequence. -/
theorem isZero_cHomology_fim_of_forall_verHomology_horHomology {m : ℕ}
    (V : CMod k (FIM (m + 1))) (i : ℕ) (n : FIM (m + 1))
    (h : ∀ p q : ℕ, p + q = i →
      IsZero (((verHomology (k := k) (A := FI) (B := FIM m) p).obj
        ((horHomology (k := k) (A := FI) (B := FIM m) q).obj (fimToProd.obj V))).obj
        (⟨n.val 0⟩, ⟨fun j ↦ n.val j.succ⟩))) :
    IsZero (((cHomology (k := k) (C := FIM (m + 1)) i).obj V).obj n) := by
  have hz := isZero_cHomology_obj_of_forall_verHomology_horHomology
    (fimToProd.obj V) i ⟨n.val 0⟩ ⟨fun j ↦ n.val j.succ⟩ h
  have hz' : IsZero ((fimToProd.obj ((cHomology (k := k) (C := FIM (m + 1)) i).obj V)).obj
      (⟨n.val 0⟩, ⟨fun j ↦ n.val j.succ⟩)) :=
    hz.of_iso (((fimToProd_cHomology_iso (k := k) i).app V).app
      (⟨n.val 0⟩, ⟨fun j ↦ n.val j.succ⟩))
  simpa only [fimToProd_obj_obj, fim_eq_cons] using hz'

/-- Pointwise vanishing transfer on `FIM (m + 1)` from the second product spectral sequence. -/
theorem isZero_cHomology_fim_of_forall_horHomology_verHomology {m : ℕ}
    (V : CMod k (FIM (m + 1))) (i : ℕ) (n : FIM (m + 1))
    (h : ∀ p q : ℕ, p + q = i →
      IsZero (((horHomology (k := k) (A := FI) (B := FIM m) p).obj
        ((verHomology (k := k) (A := FI) (B := FIM m) q).obj (fimToProd.obj V))).obj
        (⟨n.val 0⟩, ⟨fun j ↦ n.val j.succ⟩))) :
    IsZero (((cHomology (k := k) (C := FIM (m + 1)) i).obj V).obj n) := by
  have hz := isZero_cHomology_obj_of_forall_horHomology_verHomology
    (fimToProd.obj V) i ⟨n.val 0⟩ ⟨fun j ↦ n.val j.succ⟩ h
  have hz' : IsZero ((fimToProd.obj ((cHomology (k := k) (C := FIM (m + 1)) i).obj V)).obj
      (⟨n.val 0⟩, ⟨fun j ↦ n.val j.succ⟩)) :=
    hz.of_iso (((fimToProd_cHomology_iso (k := k) i).app V).app
      (⟨n.val 0⟩, ⟨fun j ↦ n.val j.succ⟩))
  simpa only [fimToProd_obj_obj, fim_eq_cons] using hz'

/-- Restriction of an `FIM (m + 1)`-module to the last `m` coordinates at first coordinate `x`:
`V ↦ V_{(x, -)}`. -/
@[expose] def fimRestrictRight {m : ℕ} (x : ℕ) : CMod k (FIM (m + 1)) ⥤ CMod k (FIM m) :=
  fimToProd (k := k) ⋙ restrictRight (k := k) (A := FI) (B := FIM m) ⟨x⟩

/-- Restriction of an `FIM (m + 1)`-module to the first coordinate at tail coordinates `y`:
`V ↦ V_{(-, y)}`. -/
@[expose] def fimRestrictLeft {m : ℕ} (y : FIM m) : CMod k (FIM (m + 1)) ⥤ CMod k (FIM 1) :=
  fimToProd (k := k) ⋙ restrictLeft (k := k) (A := FI) (B := FIM m) y ⋙
    (Functor.whiskeringLeft (FIM 1) FI (ModuleCat.{u} k)).obj fimOneEquivFI.functor

instance instAdditiveFimRestrictRight {m : ℕ} (x : ℕ) :
    (fimRestrictRight (k := k) (m := m) x).Additive :=
  inferInstanceAs (fimToProd ⋙ restrictRight ⟨x⟩).Additive

instance instPreservesFiniteLimitsFimRestrictRight {m : ℕ} (x : ℕ) :
    PreservesFiniteLimits (fimRestrictRight (k := k) (m := m) x) :=
  Limits.comp_preservesFiniteLimits _ _

instance instPreservesFiniteColimitsFimRestrictRight {m : ℕ} (x : ℕ) :
    PreservesFiniteColimits (fimRestrictRight (k := k) (m := m) x) :=
  Limits.comp_preservesFiniteColimits _ _

instance instPreservesHomologyFimRestrictRight {m : ℕ} (x : ℕ) :
    (fimRestrictRight (k := k) (m := m) x).PreservesHomology :=
  Functor.preservesHomology_of_preservesEpis_and_kernels _

instance instAdditiveFimRestrictLeft {m : ℕ} (y : FIM m) :
    (fimRestrictLeft (k := k) y).Additive :=
  inferInstanceAs (fimToProd ⋙ restrictLeft y ⋙
    (Functor.whiskeringLeft (FIM 1) FI (ModuleCat.{u} k)).obj fimOneEquivFI.functor).Additive

instance instPreservesFiniteLimitsFimRestrictLeft {m : ℕ} (y : FIM m) :
    PreservesFiniteLimits (fimRestrictLeft (k := k) y) := by
  have : PreservesFiniteLimits (restrictLeft (k := k) (A := FI) (B := FIM m) y ⋙
      (Functor.whiskeringLeft (FIM 1) FI (ModuleCat.{u} k)).obj fimOneEquivFI.functor) :=
    Limits.comp_preservesFiniteLimits _ _
  exact Limits.comp_preservesFiniteLimits (fimToProd (k := k)) _

instance instPreservesFiniteColimitsFimRestrictLeft {m : ℕ} (y : FIM m) :
    PreservesFiniteColimits (fimRestrictLeft (k := k) y) := by
  have : PreservesFiniteColimits (restrictLeft (k := k) (A := FI) (B := FIM m) y ⋙
      (Functor.whiskeringLeft (FIM 1) FI (ModuleCat.{u} k)).obj fimOneEquivFI.functor) :=
    Limits.comp_preservesFiniteColimits _ _
  exact Limits.comp_preservesFiniteColimits (fimToProd (k := k)) _

instance instPreservesHomologyFimRestrictLeft {m : ℕ} (y : FIM m) :
    (fimRestrictLeft (k := k) y).PreservesHomology :=
  Functor.preservesHomology_of_preservesEpis_and_kernels _

@[simp] theorem fimRestrictRight_obj_obj {m : ℕ} (x : ℕ) (V : CMod k (FIM (m + 1))) (y : FIM m) :
    ((fimRestrictRight x).obj V).obj y = V.obj ⟨Fin.cons x y.val⟩ := rfl

@[simp] theorem fimRestrictLeft_obj_obj {m : ℕ} (y : FIM m) (V : CMod k (FIM (m + 1)))
    (a : FIM 1) : ((fimRestrictLeft y).obj V).obj a = V.obj ⟨Fin.cons (a.val 0) y.val⟩ := rfl

private theorem fimWeight_cons {m : ℕ} (x : ℕ) (y : FIM m) :
    fimWeight (⟨Fin.cons x y.val⟩ : FIM (m + 1)) = x + fimWeight y := by
  change (∑ i : Fin (m + 1), Fin.cons x y.val i) = x + ∑ j : Fin m, y.val j
  rw [Fin.sum_univ_succ]; rfl

/-- Restriction `V ↦ V_{(x, -)}` preserves free `FIM`-modules generated in degree `≤ d`. -/
theorem isFreeInDegLE_fimRestrictRight {m : ℕ} (x : ℕ) {P : CMod k (FIM (m + 1))} {d : ℤ}
    (hP : IsFreeInDegLE P d) : IsFreeInDegLE ((fimRestrictRight x).obj P) d := by
  obtain ⟨hd, J, w, hw, ⟨e⟩⟩ := hP
  have hpres₁ : PreservesColimitsOfShape (Discrete J) (fimToProd (k := k) (m := m)) :=
    whiskeringLeft_preservesColimitsOfShape (D := ModuleCat.{u} k) (Discrete J)
      (fimSuccEquivProd m).inverse
  have hpres₂ : PreservesColimitsOfShape (Discrete J)
      (restrictRight (k := k) (A := FI) (B := FIM m) ⟨x⟩) :=
    whiskeringLeft_preservesColimitsOfShape (D := ModuleCat.{u} k) (Discrete J)
      (inclRight (A := FI) (B := FIM m) ⟨x⟩)
  have : PreservesColimitsOfShape (Discrete J) (fimRestrictRight (k := k) (m := m) x) :=
    Limits.comp_preservesColimitsOfShape (fimToProd (k := k)) (restrictRight (k := k) ⟨x⟩)
  have eP : (fimRestrictRight x).obj P ≅
      ∐ fun j : J ↦ (fimRestrictRight x).obj (principalProj (k := k) (w j)) :=
    (fimRestrictRight x).mapIso e ≪≫
      PreservesCoproduct.iso (fimRestrictRight x) (fun j : J ↦ principalProj (k := k) (w j))
  refine IsFreeInDegLE.of_iso eP.symm (IsFreeInDegLE.sigma hd _ fun j ↦ ?_)
  let w₀ : FI := ⟨(w j).val 0⟩
  let w' : FIM m := ⟨fun t ↦ (w j).val t.succ⟩
  have e_pr : (fimRestrictRight x).obj (principalProj (k := k) (w j)) ≅
      ∐ fun _ : (w₀ ⟶ (⟨x⟩ : FI)) ↦ principalProj (k := k) w' :=
    (restrictRight (k := k) (⟨x⟩ : FI)).mapIso
        (whiskeringLeft_principalProj_iso (fimSuccEquivProd m).symm (w j)) ≪≫
      restrictRightPrincipalProjIso (k := k) w₀ w' ⟨x⟩
  have hwt : (fimWeight w' : ℤ) ≤ d := by
    have hsum : fimWeight (w j) = (w j).val 0 + fimWeight w' := by
      change (∑ t : Fin (m + 1), (w j).val t) = (w j).val 0 + ∑ t : Fin m, (w j).val t.succ
      exact Fin.sum_univ_succ (w j).val
    have := hw j
    omega
  exact IsFreeInDegLE.of_iso_sigma (k := k) hd (fun _ : (w₀ ⟶ (⟨x⟩ : FI)) ↦ w') (fun _ ↦ hwt) e_pr

/-- Restriction `V ↦ V_{(-, y)}` preserves free `FIM`-modules generated in degree `≤ d`. -/
theorem isFreeInDegLE_fimRestrictLeft {m : ℕ} (y : FIM m) {P : CMod k (FIM (m + 1))} {d : ℤ}
    (hP : IsFreeInDegLE P d) : IsFreeInDegLE ((fimRestrictLeft y).obj P) d := by
  obtain ⟨hd, J, w, hw, ⟨e⟩⟩ := hP
  let W₁ := (Functor.whiskeringLeft (FIM 1) FI (ModuleCat.{u} k)).obj fimOneEquivFI.functor
  have : PreservesColimitsOfShape (Discrete J) (fimToProd (k := k) (m := m)) :=
    whiskeringLeft_preservesColimitsOfShape (D := ModuleCat.{u} k) (Discrete J)
      (fimSuccEquivProd m).inverse
  have : PreservesColimitsOfShape (Discrete J)
      (restrictLeft (k := k) (A := FI) (B := FIM m) y) :=
    whiskeringLeft_preservesColimitsOfShape (D := ModuleCat.{u} k) (Discrete J) (inclLeft y)
  have : PreservesColimitsOfShape (Discrete J) W₁ :=
    whiskeringLeft_preservesColimitsOfShape (D := ModuleCat.{u} k) (Discrete J)
      fimOneEquivFI.functor
  have : PreservesColimitsOfShape (Discrete J)
      (restrictLeft (k := k) (A := FI) (B := FIM m) y ⋙ W₁) :=
    Limits.comp_preservesColimitsOfShape (restrictLeft (k := k) y) W₁
  have : PreservesColimitsOfShape (Discrete J) (fimRestrictLeft (k := k) y) :=
    Limits.comp_preservesColimitsOfShape (fimToProd (k := k)) _
  have eP : (fimRestrictLeft y).obj P ≅
      ∐ fun j : J ↦ (fimRestrictLeft y).obj (principalProj (k := k) (w j)) :=
    (fimRestrictLeft y).mapIso e ≪≫
      PreservesCoproduct.iso (fimRestrictLeft y) (fun j : J ↦ principalProj (k := k) (w j))
  refine IsFreeInDegLE.of_iso eP.symm (IsFreeInDegLE.sigma hd _ fun j ↦ ?_)
  let w₀ : FI := ⟨(w j).val 0⟩
  let w' : FIM m := ⟨fun t ↦ (w j).val t.succ⟩
  have : PreservesColimitsOfShape (Discrete (w' ⟶ y)) W₁ :=
    whiskeringLeft_preservesColimitsOfShape (D := ModuleCat.{u} k) (Discrete (w' ⟶ y))
      fimOneEquivFI.functor
  have e_pr : (fimRestrictLeft y).obj (principalProj (k := k) (w j)) ≅
      ∐ fun _ : (w' ⟶ y) ↦ principalProj (k := k) (fimOneEquivFI.inverse.obj w₀) :=
    W₁.mapIso ((restrictLeft (k := k) y).mapIso
        (whiskeringLeft_principalProj_iso (fimSuccEquivProd m).symm (w j)) ≪≫
      restrictLeftPrincipalProjIso (k := k) w₀ w' y) ≪≫
    PreservesCoproduct.iso W₁ (fun _ : (w' ⟶ y) ↦ principalProj (k := k) w₀) ≪≫
    Sigma.mapIso (fun _ ↦ whiskeringLeft_principalProj_iso fimOneEquivFI w₀)
  have hwt : (fimWeight (fimOneEquivFI.inverse.obj w₀) : ℤ) ≤ d := by
    have hsum : fimWeight (w j) = (w j).val 0 + fimWeight w' := by
      change (∑ t : Fin (m + 1), (w j).val t) = (w j).val 0 + ∑ t : Fin m, (w j).val t.succ
      exact Fin.sum_univ_succ (w j).val
    have h1 : fimWeight (fimOneEquivFI.inverse.obj w₀) = (w j).val 0 := by
      change (∑ _ : Fin 1, (w j).val 0) = (w j).val 0
      simp
    have := hw j
    omega
  exact IsFreeInDegLE.of_iso_sigma (k := k) hd (fun _ : (w' ⟶ y) ↦ fimOneEquivFI.inverse.obj w₀)
    (fun _ ↦ hwt) e_pr

/-- Restriction `V ↦ V_{(x, -)}` preserves generation in degree `≤ d`. -/
theorem isGeneratedInDegLE_fimRestrictRight {m : ℕ} (x : ℕ) {V : CMod k (FIM (m + 1))} {d : ℤ}
    (hV : IsGeneratedInDegLE V d) : IsGeneratedInDegLE ((fimRestrictRight x).obj V) d := by
  obtain ⟨P, hP, π, _⟩ := (isGeneratedInDegLE_iff_exists_free_epi V d).1 hV
  exact (isGeneratedInDegLE_iff_exists_free_epi _ d).2
    ⟨(fimRestrictRight x).obj P, isFreeInDegLE_fimRestrictRight x hP,
      (fimRestrictRight x).map π, inferInstance⟩

/-- Restriction `V ↦ V_{(-, y)}` preserves generation in degree `≤ d`. -/
theorem isGeneratedInDegLE_fimRestrictLeft {m : ℕ} (y : FIM m) {V : CMod k (FIM (m + 1))} {d : ℤ}
    (hV : IsGeneratedInDegLE V d) : IsGeneratedInDegLE ((fimRestrictLeft y).obj V) d := by
  obtain ⟨P, hP, π, _⟩ := (isGeneratedInDegLE_iff_exists_free_epi V d).1 hV
  exact (isGeneratedInDegLE_iff_exists_free_epi _ d).2
    ⟨(fimRestrictLeft y).obj P, isFreeInDegLE_fimRestrictLeft y hP,
      (fimRestrictLeft y).map π, inferInstance⟩

/-- Restriction `V ↦ V_{(x, -)}` preserves presentation in degrees `(d, r)`. -/
theorem isPresentedInDegLE_fimRestrictRight {m : ℕ} (x : ℕ) {V : CMod k (FIM (m + 1))} {d r : ℤ}
    (hV : IsPresentedInDegLE V d r) : IsPresentedInDegLE ((fimRestrictRight x).obj V) d r := by
  obtain ⟨S, rfl, hS, hP, hK⟩ := hV
  have := hS.mono_f
  have := hS.epi_g
  have : Mono ((fimRestrictRight x).map S.f) := Functor.map_mono (fimRestrictRight x) S.f
  have : Epi ((fimRestrictRight x).map S.g) := Functor.map_epi (fimRestrictRight x) S.g
  exact ⟨(fimRestrictRight x).mapShortComplex.obj S, rfl, hS.map (fimRestrictRight x),
    isFreeInDegLE_fimRestrictRight x hP, isGeneratedInDegLE_fimRestrictRight x hK⟩

/-- Restriction `V ↦ V_{(-, y)}` preserves presentation in degrees `(d, r)`. -/
theorem isPresentedInDegLE_fimRestrictLeft {m : ℕ} (y : FIM m) {V : CMod k (FIM (m + 1))} {d r : ℤ}
    (hV : IsPresentedInDegLE V d r) : IsPresentedInDegLE ((fimRestrictLeft y).obj V) d r := by
  obtain ⟨S, rfl, hS, hP, hK⟩ := hV
  have := hS.mono_f
  have := hS.epi_g
  have : Mono ((fimRestrictLeft y).map S.f) := Functor.map_mono (fimRestrictLeft y) S.f
  have : Epi ((fimRestrictLeft y).map S.g) := Functor.map_epi (fimRestrictLeft y) S.g
  exact ⟨(fimRestrictLeft y).mapShortComplex.obj S, rfl, hS.map (fimRestrictLeft y),
    isFreeInDegLE_fimRestrictLeft y hP, isGeneratedInDegLE_fimRestrictLeft y hK⟩

/-- Commutation of vertical homology with `fimRestrictRight`:
`(H^\ver_i(V))_{(x, -)} \cong H^{\mathrm{FI}^m}_i(V_{(x, -)})`. -/
def fimRestrictRight_verHomology_iso {m : ℕ} (x : ℕ) (i : ℕ) (V : CMod k (FIM (m + 1))) :
    (restrictRight (k := k) (A := FI) (B := FIM m) ⟨x⟩).obj
        ((verHomology (k := k) (A := FI) (B := FIM m) i).obj (fimToProd.obj V)) ≅
      (cHomology (k := k) (C := FIM m) i).obj ((fimRestrictRight x).obj V) :=
  (restrictRightVerHomologyIso (k := k) (A := FI) (B := FIM m) ⟨x⟩ i).app (fimToProd.obj V)

/-- Commutation of horizontal homology with `fimRestrictLeft`:
`(H^\hor_i(V))_{(-, y)} \cong H^{\mathrm{FI}^1}_i(V_{(-, y)})`. -/
def fimRestrictLeft_horHomology_iso {m : ℕ} (y : FIM m) (i : ℕ) (V : CMod k (FIM (m + 1))) :
    ((Functor.whiskeringLeft (FIM 1) FI (ModuleCat.{u} k)).obj fimOneEquivFI.functor).obj
        ((restrictLeft (k := k) (A := FI) (B := FIM m) y).obj
          ((horHomology (k := k) (A := FI) (B := FIM m) i).obj (fimToProd.obj V))) ≅
      (cHomology (k := k) (C := FIM 1) i).obj ((fimRestrictLeft y).obj V) :=
  let W₁ := (Functor.whiskeringLeft (FIM 1) FI (ModuleCat.{u} k)).obj fimOneEquivFI.functor
  W₁.mapIso ((restrictLeftHorHomologyIso (k := k) (A := FI) (B := FIM m) y i).app
      (fimToProd.obj V)) ≪≫
    (whiskeringLeft_cHomology_iso (k := k) fimOneEquivFI i).app
      ((restrictLeft (k := k) y).obj (fimToProd.obj V))

/-- Degree bound under restriction `W ↦ W_{(x, -)}`:
`\deg(W_{(x, -)}) \le \max(-1, \deg(W) - x)`. -/
theorem fimDeg_fimRestrictRight_le {m : ℕ} (x : ℕ) (W : CMod k (FIM (m + 1))) :
    fimDeg ((fimRestrictRight x).obj W) ≤
      max ((-1 : ℤ) : WithTop ℤ) (fimDeg W + ((-(x : ℤ) : ℤ) : WithTop ℤ)) := by
  cases hW : fimDeg W with
  | top =>
    simp
  | coe d =>
    have hd : -1 ≤ d := WithTop.coe_le_coe.1 (hW ▸ neg_one_le_fimDeg W)
    have hcast :
        max ((-1 : ℤ) : WithTop ℤ) ((d : WithTop ℤ) + ((-(x : ℤ) : ℤ) : WithTop ℤ)) =
          ((max (-1 : ℤ) (d - (x : ℤ)) : ℤ) : WithTop ℤ) := by
      rw [← WithTop.coe_add, ← WithTop.coe_max, ← sub_eq_add_neg]
    rw [hcast, fimDeg_le_coe_iff _ (le_max_left _ _)]
    intro y hy
    have hWle : fimDeg W ≤ (d : WithTop ℤ) := le_of_eq hW
    rw [fimDeg_le_coe_iff W hd] at hWle
    rw [fimRestrictRight_obj_obj]
    exact hWle ⟨Fin.cons x y.val⟩ (by rw [fimWeight_cons]; omega)

end FIMPermutationAndRestrictions

section RestrictionOfKerShift

universe u

variable {k : Type u} [CommRing k]

/-- The horizontal submodule of `K_1 V` (viewed as an `FI × FIM m`-module) vanishes identically. -/
theorem horSubmodule_fimToProd_kerShift_eq_bot {m : ℕ} (V : CMod k (FIM (m + 1)))
    (p : FI × FIM m) :
    horSubmodule (fimToProd.obj ((kerShift (k := k) (0 : Fin (m + 1))).obj V)) p = ⊥ := by
  rw [eq_bot_iff, horSubmodule_le_iff]
  intro W hW f v
  have hlt : W.val < p.1.val := (fi_homStrictRel_iff W p.1).1 hW
  let g : ((fimSuccEquivProd m).inverse.obj (W, p.2)) ⟶
      ((fimSuccEquivProd m).inverse.obj p) :=
    (fimSuccEquivProd m).inverse.map (Prod.mkHom f (𝟙 p.2))
  exact kerShift_map_eq_zero_of_lt (0 : Fin (m + 1)) V g hlt v

/-- Natural isomorphism `H^\hor_0(K_1 V) \cong K_1 V` for any `FI^{m+1}`-module `V`. -/
def horHomologyZero_fimToProd_kerShift_iso {m : ℕ} (V : CMod k (FIM (m + 1))) :
    (horHomologyZero (k := k) (A := FI) (B := FIM m)).obj
        (fimToProd.obj ((kerShift (k := k) (0 : Fin (m + 1))).obj V)) ≅
      fimToProd.obj ((kerShift (k := k) (0 : Fin (m + 1))).obj V) :=
  let K := fimToProd.obj ((kerShift (k := k) (0 : Fin (m + 1))).obj V)
  NatIso.ofComponents
    (fun p ↦ (Submodule.quotEquivOfEqBot (horSubmodule K p)
      (horSubmodule_fimToProd_kerShift_eq_bot V p)).toModuleIso)
    (fun {p q} gh ↦ ModuleCat.hom_ext <| LinearMap.ext fun r ↦ by
      obtain ⟨_, rfl⟩ := Submodule.Quotient.mk_surjective _ r
      rfl)

/-- Natural isomorphism `H^\ver_0(K_1 V) \cong H^{\mathrm{FI}^{m+1}}_0(K_1 V)`. -/
def verHomologyZero_fimToProd_kerShift_iso {m : ℕ} (V : CMod k (FIM (m + 1))) :
    (verHomologyZero (k := k) (A := FI) (B := FIM m)).obj
        (fimToProd.obj ((kerShift (k := k) (0 : Fin (m + 1))).obj V)) ≅
      (cHomologyZero (k := k) (C := FI × FIM m)).obj
        (fimToProd.obj ((kerShift (k := k) (0 : Fin (m + 1))).obj V)) :=
  (verHomologyZero (k := k) (A := FI) (B := FIM m)).mapIso
      (horHomologyZero_fimToProd_kerShift_iso V).symm ≪≫
    (verCompHorHomologyZeroIso (k := k) (A := FI) (B := FIM m)).app
      (fimToProd.obj ((kerShift (k := k) (0 : Fin (m + 1))).obj V))

/-- Degree-0 homological bound for the right restriction of `K_1 V`:
`t_0((K_1 V)_{(x, -)}) \le \max(-1, t_0(K_1 V) - x)`. -/
theorem homDeg_zero_fimRestrictRight_kerShift_le {m : ℕ} (x : ℕ) (V : CMod k (FIM (m + 1))) :
    homDeg ((fimRestrictRight x).obj ((kerShift (k := k) (0 : Fin (m + 1))).obj V)) 0 ≤
      max ((-1 : ℤ) : WithTop ℤ)
        (homDeg ((kerShift (k := k) (0 : Fin (m + 1))).obj V) 0 +
          ((-(x : ℤ) : ℤ) : WithTop ℤ)) := by
  let K := (kerShift (k := k) (0 : Fin (m + 1))).obj V
  have e : (cHomology (k := k) (C := FIM m) 0).obj ((fimRestrictRight x).obj K) ≅
      (fimRestrictRight x).obj ((cHomologyZero (k := k) (C := FIM (m + 1))).obj K) :=
    (fimRestrictRight_verHomology_iso x 0 K).symm ≪≫
      (restrictRight (k := k) (⟨x⟩ : FI)).mapIso
        ((verHomologyZeroIso (k := k) (A := FI) (B := FIM m)).app (fimToProd.obj K) ≪≫
          verHomologyZero_fimToProd_kerShift_iso V ≪≫
          ((cHomologyZeroCompWhiskeringLeftIso (k := k) (fimSuccEquivProd m).symm).app K).symm)
  calc homDeg ((fimRestrictRight x).obj K) 0
      = fimDeg ((fimRestrictRight x).obj ((cHomologyZero (k := k) (C := FIM (m + 1))).obj K)) :=
        fimDeg_of_iso e
    _ ≤ max ((-1 : ℤ) : WithTop ℤ)
          (fimDeg ((cHomologyZero (k := k) (C := FIM (m + 1))).obj K) +
            ((-(x : ℤ) : ℤ) : WithTop ℤ)) :=
        fimDeg_fimRestrictRight_le x ((cHomologyZero (k := k) (C := FIM (m + 1))).obj K)
    _ = max ((-1 : ℤ) : WithTop ℤ) (homDeg K 0 + ((-(x : ℤ) : ℤ) : WithTop ℤ)) := by
        rw [homDeg_zero_eq]

/-- Degree-1 homological bound for the right restriction of `K_1 V`:
`t_1((K_1 V)_{(x, -)}) \le \max(-1, t_1(K_1 V) - x)`. -/
theorem homDeg_one_fimRestrictRight_kerShift_le {m : ℕ} (x : ℕ) (V : CMod k (FIM (m + 1))) :
    homDeg ((fimRestrictRight x).obj ((kerShift (k := k) (0 : Fin (m + 1))).obj V)) 1 ≤
      max ((-1 : ℤ) : WithTop ℤ)
        (homDeg ((kerShift (k := k) (0 : Fin (m + 1))).obj V) 1 +
          ((-(x : ℤ) : ℤ) : WithTop ℤ)) := by
  let K := (kerShift (k := k) (0 : Fin (m + 1))).obj V
  let e : (cHomology (k := k) (C := FIM m) 1).obj ((fimRestrictRight x).obj K) ≅
      (restrictRight (k := k) (A := FI) (B := FIM m) ⟨x⟩).obj
        ((verHomology (k := k) (A := FI) (B := FIM m) 1).obj
          ((horHomologyZero (k := k) (A := FI) (B := FIM m)).obj (fimToProd.obj K))) :=
    (fimRestrictRight_verHomology_iso x 1 K).symm ≪≫
      (restrictRight (k := k) (⟨x⟩ : FI)).mapIso
        ((verHomology (k := k) (A := FI) (B := FIM m) 1).mapIso
          (horHomologyZero_fimToProd_kerShift_iso V).symm)
  let π₀ : fimToProd.obj ((cHomology (k := k) (C := FIM (m + 1)) 1).obj K) ⟶
      (verHomology (k := k) (A := FI) (B := FIM m) 1).obj
        ((horHomologyZero (k := k) (A := FI) (B := FIM m)).obj (fimToProd.obj K)) :=
    ((fimToProd_cHomology_iso (k := k) 1).app K).hom ≫ prodEdgeEpi₁ (fimToProd.obj K)
  have : IsIso ((fimToProd_cHomology_iso (k := k) 1).app K).hom := Iso.isIso_hom _
  have : Epi ((fimToProd_cHomology_iso (k := k) 1).app K).hom := IsIso.epi_of_iso _
  have : Epi π₀ := epi_comp _ _
  let π : (fimRestrictRight x).obj ((cHomology (k := k) (C := FIM (m + 1)) 1).obj K) ⟶
      (restrictRight (k := k) (A := FI) (B := FIM m) ⟨x⟩).obj
        ((verHomology (k := k) (A := FI) (B := FIM m) 1).obj
          ((horHomologyZero (k := k) (A := FI) (B := FIM m)).obj (fimToProd.obj K))) :=
    (restrictRight (k := k) (⟨x⟩ : FI)).map π₀
  have : Epi π := Functor.map_epi (restrictRight (k := k) (⟨x⟩ : FI)) π₀
  calc homDeg ((fimRestrictRight x).obj K) 1
      = fimDeg ((restrictRight (k := k) (A := FI) (B := FIM m) ⟨x⟩).obj
          ((verHomology (k := k) (A := FI) (B := FIM m) 1).obj
            ((horHomologyZero (k := k) (A := FI) (B := FIM m)).obj (fimToProd.obj K)))) :=
        fimDeg_of_iso e
    _ ≤ fimDeg ((fimRestrictRight x).obj ((cHomology (k := k) (C := FIM (m + 1)) 1).obj K)) :=
        fimDeg_le_of_epi π
    _ ≤ max ((-1 : ℤ) : WithTop ℤ) (homDeg K 1 + ((-(x : ℤ) : ℤ) : WithTop ℤ)) :=
        fimDeg_fimRestrictRight_le x ((cHomology (k := k) (C := FIM (m + 1)) 1).obj K)

end RestrictionOfKerShift

end Papers.arxiv_2407_20428

end
