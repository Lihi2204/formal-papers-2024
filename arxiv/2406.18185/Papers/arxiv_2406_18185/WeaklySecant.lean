module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Schenzel, "A note on Deligne's
   formula", arXiv:2406.18185, https://arxiv.org/abs/2406.18185, DOI:
   https://doi.org/10.1016/j.jpaa.2024.107754. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Homology.Emmanouil
public import Mathlib.Algebra.Module.Injective
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.List.TFAE
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Noetherian.Defs
public import Papers.arxiv_2406_18185.CechComplex
public import Papers.arxiv_2406_18185.KoszulSystem

import PaperLib.RingTheory.CohenMacaulay.Koszul.CoefficientComplex.LongExact
import PaperLib.RingTheory.KoszulComplex.SelfDuality
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.RingTheory.Noetherian.Basic
import TauCeti.Algebra.Homology.HomologicalComplex.Basic
import TauCeti.RingTheory.KoszulComplex.Regular

/-!
# Weakly Pro-Regular and Weakly Secant Sequences

This module formalizes Section 2 ((A)–(B), (i)–(v)) and the
Noetherian weakly pro-regularity theorem (Introduction and (B)) from Peter Schenzel,
*A note on Deligne's formula* (`arXiv:2406.18185`) under standard Lean axioms. The counterexample
showing that weakly secant does not imply weakly pro-regular lives in
`Papers.arxiv_2406_18185.WeaklySecantCounterexample`.

## Main declarations

* `Papers.arxiv_2406_18185.IsWeaklyProRegularOn`, `Papers.arxiv_2406_18185.IsWeaklyProRegular`,
  `Papers.arxiv_2406_18185.IsWeaklySecant`,
  `Papers.arxiv_2406_18185.IsWeaklyProRegular.isWeaklySecant`: definitions of `M`-weakly
  pro-regular, weakly pro-regular, and weakly secant sequences ((A)–(B)).
* `Papers.arxiv_2406_18185.koszulHomologyTowerFlatIso`,
  `Papers.arxiv_2406_18185.IsWeaklySecant.isProZero_of_flat`,
  `Papers.arxiv_2406_18185.IsWeaklySecant.subsingleton_koszulCohomologyDirectLimit_of_injective`,
  `Papers.arxiv_2406_18185.IsWeaklySecant.subsingleton_cechCohomology_one_of_injective`,
  `Papers.arxiv_2406_18185.weaklySecant_tfae`: five-way characterization of weakly secant
  sequences ((i)–(v)).
* `Papers.arxiv_2406_18185.isWeaklyProRegularOn_of_isNoetherian`,
  `Papers.arxiv_2406_18185.isWeaklyProRegular_of_isNoetherianRing`,
  `Papers.arxiv_2406_18185.isWeaklySecant_of_isNoetherianRing`: every finite tuple in a ring is
  weakly pro-regular on every Noetherian module (in particular on any Noetherian ring).

## Source correspondence

In `arx-del.tex` (`arXiv:2406.18185`):

* Introduction (lines 225–226) and Section 2 (B) (line 311):
  `isWeaklyProRegularOn_of_isNoetherian`, `isWeaklyProRegular_of_isNoetherianRing`,
  `isWeaklySecant_of_isNoetherianRing`.
* Section 2 (A)–(B) (lines 300–312): `IsWeaklyProRegularOn`, `IsWeaklyProRegular`,
  `IsWeaklySecant`, `IsWeaklyProRegular.isWeaklySecant`.
* Section 2 (i)–(v) (lines 318–336): `weaklySecant_tfae` and its companion
  equivalences and forward implications.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2406_18185

open CategoryTheory Opposite Limits PaperLib TauCeti TensorProduct

universe u v

/-! ### Auxiliary Tower-Isomorphism Lemmas -/

section TowerHelpers

variable {R : Type u} [Ring R]

private theorem isProZero_of_iso {F G : ModuleTower.{v} R} (e : F ≅ G) (hF : F.IsProZero) :
    G.IsProZero := by
  rw [ModuleTower.isProZero_iff_exists_transitionOfLE_eq_zero] at hF ⊢
  intro n
  obtain ⟨m, hnm, hm⟩ := hF n
  refine ⟨m, hnm, ?_⟩
  have hcomp : G.transitionOfLE hnm ∘ₗ (e.hom.app (op m)).hom = 0 := by
    rw [← ModuleTower.app_comp_transitionOfLE e.hom hnm, hm, LinearMap.comp_zero]
  have hinv : (e.hom.app (op m)).hom ∘ₗ (e.inv.app (op m)).hom = LinearMap.id :=
    congrArg (fun φ : G ⟶ G ↦ (φ.app (op m)).hom) e.inv_hom_id
  calc
    G.transitionOfLE hnm = G.transitionOfLE hnm ∘ₗ LinearMap.id := by simp
    _ = (G.transitionOfLE hnm ∘ₗ (e.hom.app (op m)).hom) ∘ₗ (e.inv.app (op m)).hom := by
      rw [← hinv, LinearMap.comp_assoc]
    _ = 0 := by rw [hcomp, LinearMap.zero_comp]

private theorem isProZero_iff_of_iso {F G : ModuleTower.{v} R} (e : F ≅ G) :
    F.IsProZero ↔ G.IsProZero :=
  ⟨isProZero_of_iso e, isProZero_of_iso e.symm⟩

private theorem lim_eq_bot_iff_of_iso {F G : ModuleTower.{v} R} (e : F ≅ G) :
    F.lim = ⊥ ↔ G.lim = ⊥ := by
  rw [← Submodule.subsingleton_iff_eq_bot, ← Submodule.subsingleton_iff_eq_bot]
  exact (ModuleTower.limEquivOfIso e).toEquiv.subsingleton_congr

private theorem subsingleton_limOne_iff_of_iso {F G : ModuleTower.{v} R} (e : F ≅ G) :
    Subsingleton F.limOne ↔ Subsingleton G.limOne :=
  (ModuleTower.limOneEquivOfIso e).toEquiv.subsingleton_congr

end TowerHelpers

/-! ### Definition  (A)–(B) -/

section Definitions

variable {R : Type u} [CommRing R] {k : ℕ}

/-- A finite sequence `x : Fin k → R` is `M`-weakly pro-regular if the Koszul homology inverse
system `{H_i(x^(n); M)}_{n ≥ 1}` is pro-zero for every positive degree `i > 0`. -/
def IsWeaklyProRegularOn (x : Fin k → R) (M : Type v) [AddCommGroup M] [Module R M] : Prop :=
  ∀ i : ℕ, 0 < i → (koszulHomologyTower x M i).IsProZero

/-- Definitional expansion of `IsWeaklyProRegularOn`. -/
theorem isWeaklyProRegularOn_def (x : Fin k → R) (M : Type v) [AddCommGroup M] [Module R M] :
    IsWeaklyProRegularOn x M = ∀ i : ℕ, 0 < i → (koszulHomologyTower x M i).IsProZero := by
  rfl

@[simp]
theorem isWeaklyProRegularOn_iff (x : Fin k → R) (M : Type v) [AddCommGroup M] [Module R M] :
    IsWeaklyProRegularOn x M ↔ ∀ i : ℕ, 0 < i → (koszulHomologyTower x M i).IsProZero := by
  rfl

/-- Equivalence between `M`-weakly pro-regularity for `n ≥ 1` and for `n ≥ 0`. -/
theorem isWeaklyProRegularOn_iff_zero (x : Fin k → R) (M : Type v) [AddCommGroup M] [Module R M] :
    IsWeaklyProRegularOn x M ↔ ∀ i : ℕ, 0 < i → (koszulHomologyTowerZero x M i).IsProZero := by
  rw [isWeaklyProRegularOn_iff]
  exact forall₂_congr fun _ hi ↦ koszulHomologyTower_isProZero_iff_zero x M hi

/-- A finite sequence `x : Fin k → R` is weakly pro-regular if it is `R`-weakly pro-regular. -/
def IsWeaklyProRegular (x : Fin k → R) : Prop :=
  IsWeaklyProRegularOn x R

/-- Definitional expansion of `IsWeaklyProRegular`. -/
theorem isWeaklyProRegular_def (x : Fin k → R) :
    IsWeaklyProRegular x = IsWeaklyProRegularOn x R := by
  rfl

@[simp]
theorem isWeaklyProRegular_iff (x : Fin k → R) :
    IsWeaklyProRegular x ↔ ∀ i : ℕ, 0 < i → (koszulHomologyTower x R i).IsProZero := by
  rfl

/-- Characterization of weak pro-regularity via the ring-coefficient Koszul homology towers. -/
theorem isWeaklyProRegular_iff_ring (x : Fin k → R) :
    IsWeaklyProRegular x ↔ ∀ i : ℕ, 0 < i → (koszulRingHomologyTower x i).IsProZero := by
  rw [isWeaklyProRegular_iff]
  exact forall₂_congr fun i _ ↦ isProZero_iff_of_iso (koszulHomologyTowerUnitIso x i)

/-- A finite sequence `x : Fin k → R` is weakly secant if the inverse system
`{H_1(x^(n); R)}_{n ≥ 1}` is pro-zero. -/
def IsWeaklySecant (x : Fin k → R) : Prop :=
  (koszulRingHomologyTower x 1).IsProZero

/-- Definitional expansion of `IsWeaklySecant`. -/
theorem isWeaklySecant_def (x : Fin k → R) :
    IsWeaklySecant x = (koszulRingHomologyTower x 1).IsProZero := by
  rfl

@[simp]
theorem isWeaklySecant_iff (x : Fin k → R) :
    IsWeaklySecant x ↔ (koszulRingHomologyTower x 1).IsProZero := by
  rfl

/-- Characterization of weak secancy via the module-coefficient tower `koszulHomologyTower`. -/
theorem isWeaklySecant_iff_module (x : Fin k → R) :
    IsWeaklySecant x ↔ (koszulHomologyTower x R 1).IsProZero :=
  (isProZero_iff_of_iso (koszulHomologyTowerUnitIso x 1)).symm

/-- Every weakly pro-regular sequence is weakly secant. -/
theorem IsWeaklyProRegular.isWeaklySecant {x : Fin k → R} (hx : IsWeaklyProRegular x) :
    IsWeaklySecant x :=
  (isWeaklyProRegular_iff_ring x).mp hx 1 Nat.one_pos

end Definitions

/-! ### Flat Base Change and Exactness of Tensoring -/

section FlatBaseChange

variable {R : Type u} [CommRing R]

private def rTensorFunctor (F : Type v) [AddCommGroup F] [Module R F] :
    ModuleCat.{u} R ⥤ ModuleCat.{max u v} R where
  obj X := ModuleCat.of R (X ⊗[R] F)
  map f := ModuleCat.ofHom (f.hom.rTensor F)
  map_id _ := by
    apply ModuleCat.hom_ext
    refine TensorProduct.ext' fun _ _ ↦ rfl
  map_comp f g := by
    apply ModuleCat.hom_ext
    exact LinearMap.rTensor_comp F g.hom f.hom

private instance instAdditiveRTensorFunctor (F : Type v) [AddCommGroup F] [Module R F] :
    (rTensorFunctor.{u, v} (R := R) F).Additive where
  map_add {X Y} f g := by
    apply ModuleCat.hom_ext
    exact LinearMap.rTensor_add F f.hom g.hom

private instance instPreservesHomologyRTensorFunctor (F : Type v) [AddCommGroup F] [Module R F]
    [Module.Flat R F] :
    (rTensorFunctor.{u, v} (R := R) F).PreservesHomology := by
  refine Functor.preservesHomology_of_map_exact (rTensorFunctor.{u, v} (R := R) F) fun S hS ↦ ?_
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at hS ⊢
  exact Module.Flat.rTensor_exact F hS

private def koszulModuleComplexIsoRTensorMap {M : Type u} [AddCommGroup M] [Module R M]
    (φ : Module.Dual R M) (F : Type v) [AddCommGroup F] [Module R F] :
    koszulModuleComplex φ F ≅
      ((rTensorFunctor.{u, v} (R := R) F).mapHomologicalComplex (ComplexShape.down ℕ)).obj
        (koszulComplex φ) :=
  HomologicalComplex.Hom.isoOfComponents (fun _ ↦ Iso.refl _) fun p q hpq ↦ by
    cases hpq
    change 𝟙 _ ≫ ModuleCat.ofHom (LinearMap.rTensor F ((koszulComplex φ).d (q + 1) q).hom) =
      (koszulModuleComplex φ F).d (q + 1) q ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id, koszulComplex_d, koszulModuleComplex_d,
      koszulModuleDifferential_def]
    rfl

private theorem koszulModuleTransition_comp_isoRTensor {k : ℕ} (x : Fin k → R) (F : Type v)
    [AddCommGroup F] [Module R F] {n m : ℕ} (h : n ≤ m) :
    koszulModuleTransition x F h ≫
        (koszulModuleComplexIsoRTensorMap (Fintype.linearCombination R (powSeq x n)) F).hom =
      (koszulModuleComplexIsoRTensorMap (Fintype.linearCombination R (powSeq x m)) F).hom ≫
        ((rTensorFunctor.{u, v} (R := R) F).mapHomologicalComplex (ComplexShape.down ℕ)).map
          (koszulRingTransition x h) := by
  ext p : 1
  change (koszulModuleTransition x F h).f p ≫ 𝟙 _ =
    𝟙 _ ≫ ModuleCat.ofHom (LinearMap.rTensor F ((koszulRingTransition x h).f p).hom)
  rw [Category.comp_id, Category.id_comp, koszulModuleTransition_def, koszulRingTransition_def,
    koszulModuleComplex.mapLeft_f, koszulComplex.map_f]
  rfl

private def koszulHomologyFlatIso {k : ℕ} (x : Fin k → R) (F : Type v) [AddCommGroup F]
    [Module R F] [Module.Flat R F] (i n : ℕ) :
    (koszulModuleComplex (Fintype.linearCombination R (powSeq x n)) F).homology i ≅
      ModuleCat.of R (((koszulComplex (Fintype.linearCombination R (powSeq x n))).homology i) ⊗[R]
        F) :=
  (HomologicalComplex.homologyFunctor (ModuleCat.{max u v} R) (ComplexShape.down ℕ) i).mapIso
      (koszulModuleComplexIsoRTensorMap (Fintype.linearCombination R (powSeq x n)) F) ≪≫
    ((rTensorFunctor.{u, v} (R := R) F).mapHomologicalComplexCompHomologyFunctorIso
      (ComplexShape.down ℕ) i).app (koszulComplex (Fintype.linearCombination R (powSeq x n)))

private theorem koszulHomologyFlatIso_naturality {k : ℕ} (x : Fin k → R) (F : Type v)
    [AddCommGroup F] [Module R F] [Module.Flat R F] (i : ℕ) {n m : ℕ} (h : n ≤ m) :
    HomologicalComplex.homologyMap (koszulModuleTransition x F h) i ≫
        (koszulHomologyFlatIso x F i n).hom =
      (koszulHomologyFlatIso x F i m).hom ≫
        ModuleCat.ofHom
          ((HomologicalComplex.homologyMap (koszulRingTransition x h) i).hom.rTensor F) := by
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{max u v} R) (ComplexShape.down ℕ) i
  let H_ring := HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.down ℕ) i
  let η := (rTensorFunctor.{u, v} (R := R) F).mapHomologicalComplexCompHomologyFunctorIso
    (ComplexShape.down ℕ) i
  let φn := Fintype.linearCombination R (powSeq x n)
  let φm := Fintype.linearCombination R (powSeq x m)
  have h1 : H.map (koszulModuleTransition x F h) ≫
      H.map (koszulModuleComplexIsoRTensorMap φn F).hom =
      H.map (koszulModuleComplexIsoRTensorMap φm F).hom ≫
      H.map (((rTensorFunctor.{u, v} (R := R) F).mapHomologicalComplex (ComplexShape.down ℕ)).map
        (koszulRingTransition x h)) := by
    rw [← H.map_comp, ← H.map_comp, koszulModuleTransition_comp_isoRTensor]
  have h2 := η.hom.naturality (koszulRingTransition x h)
  change H.map (koszulModuleTransition x F h) ≫
      (H.map (koszulModuleComplexIsoRTensorMap φn F).hom ≫ η.hom.app (koszulComplex φn)) =
    (H.map (koszulModuleComplexIsoRTensorMap φm F).hom ≫ η.hom.app (koszulComplex φm)) ≫
      (rTensorFunctor.{u, v} (R := R) F).map (H_ring.map (koszulRingTransition x h))
  rw [← Category.assoc, h1, Category.assoc]
  have h2' : H.map (((rTensorFunctor.{u, v} (R := R) F).mapHomologicalComplex
        (ComplexShape.down ℕ)).map (koszulRingTransition x h)) ≫ η.hom.app (koszulComplex φn) =
      η.hom.app (koszulComplex φm) ≫
        (rTensorFunctor.{u, v} (R := R) F).map (H_ring.map (koszulRingTransition x h)) := h2
  rw [h2', ← Category.assoc]

/-- Natural isomorphism of module towers
`koszulHomologyTower x F i ≅ (koszulRingHomologyTower x i).lTensor F` for any flat `R`-module
`F : Type u`. -/
def koszulHomologyTowerFlatIso {k : ℕ} (x : Fin k → R) (F : Type u) [AddCommGroup F]
    [Module R F] [Module.Flat R F] (i : ℕ) :
    koszulHomologyTower x F i ≅ (koszulRingHomologyTower x i).lTensor F :=
  NatIso.ofComponents
    (fun n ↦
      koszulHomologyFlatIso x F i (n.unop + 1) ≪≫
        (TensorProduct.comm R
          ((koszulComplex (Fintype.linearCombination R (powSeq x (n.unop + 1)))).homology i)
          F).toModuleIso)
    fun {m n} f ↦ by
      have hle : n.unop + 1 ≤ m.unop + 1 := Nat.add_le_add_right (leOfHom f.unop) 1
      change HomologicalComplex.homologyMap (koszulModuleTransition x F hle) i ≫
          ((koszulHomologyFlatIso x F i (n.unop + 1)).hom ≫
            (TensorProduct.comm R _ F).toModuleIso.hom) =
        ((koszulHomologyFlatIso x F i (m.unop + 1)).hom ≫
          (TensorProduct.comm R _ F).toModuleIso.hom) ≫
          ModuleCat.ofHom
            ((HomologicalComplex.homologyMap (koszulRingTransition x hle) i).hom.lTensor F)
      rw [← Category.assoc, koszulHomologyFlatIso_naturality, Category.assoc, Category.assoc]
      congr 1
      apply ModuleCat.hom_ext
      exact TensorProduct.ext' fun _ _ ↦ rfl

/-- If `x` is weakly secant, then `{H_1(x^(n); F)}_{n ≥ 1}` is pro-zero for every flat `R`-module
`F : Type v` (universe-polymorphic forward direction `(i) → (ii)` of Lemma ). -/
theorem IsWeaklySecant.isProZero_of_flat {k : ℕ} {x : Fin k → R} (hx : IsWeaklySecant x)
    (F : Type v) [AddCommGroup F] [Module R F] [Module.Flat R F] :
    (koszulHomologyTower x F 1).IsProZero := by
  rw [isWeaklySecant_iff, ModuleTower.isProZero_iff_exists_transitionOfLE_eq_zero] at hx
  rw [ModuleTower.isProZero_iff_exists_transitionOfLE_eq_zero]
  intro n
  obtain ⟨m, hnm, hm⟩ := hx n
  refine ⟨m, hnm, ?_⟩
  rw [koszulRingHomologyTower_transitionOfLE] at hm
  rw [koszulHomologyTower_transitionOfLE]
  have hm' : (HomologicalComplex.homologyMap
      (koszulRingTransition x (Nat.add_le_add_right hnm 1)) 1).hom = 0 := hm
  have hzero : HomologicalComplex.homologyMap
      (koszulModuleTransition x F (Nat.add_le_add_right hnm 1)) 1 ≫
      (koszulHomologyFlatIso x F 1 (n + 1)).hom = 0 := by
    rw [koszulHomologyFlatIso_naturality, hm', LinearMap.rTensor_zero]
    apply ModuleCat.hom_ext
    ext z
    simp
  have hmap : HomologicalComplex.homologyMap
      (koszulModuleTransition x F (Nat.add_le_add_right hnm 1)) 1 = 0 :=
    (cancel_mono (koszulHomologyFlatIso x F 1 (n + 1)).hom).mp (by simpa using hzero)
  rw [hmap]
  rfl

end FlatBaseChange

/-! ### Injective Duality Between Koszul Homology and Cohomology -/

section InjectiveDuality

variable {R : Type u} [CommRing R]

private def linearYonedaXToHom (K : ChainComplex (ModuleCat.{u} R) ℕ) (I : Type u)
    [AddCommGroup I] [Module R I] (i : ℕ)
    (f : ((K.linearYonedaObj R (ModuleCat.of R I)).X i : Type u)) :
    (K.sc i).X₂ ⟶ ModuleCat.of R I :=
  f

private theorem linearYonedaXToHom_add (K : ChainComplex (ModuleCat.{u} R) ℕ) (I : Type u)
    [AddCommGroup I] [Module R I] (i : ℕ)
    (f g : ((K.linearYonedaObj R (ModuleCat.of R I)).X i : Type u)) :
    linearYonedaXToHom K I i (f + g) = linearYonedaXToHom K I i f + linearYonedaXToHom K I i g :=
  rfl

private theorem linearYonedaXToHom_smul (K : ChainComplex (ModuleCat.{u} R) ℕ) (I : Type u)
    [AddCommGroup I] [Module R I] (i : ℕ) (r : R)
    (f : ((K.linearYonedaObj R (ModuleCat.of R I)).X i : Type u)) :
    linearYonedaXToHom K I i (r • f) = r • linearYonedaXToHom K I i f :=
  rfl

private def linearYonedaCycleToCycles (K : ChainComplex (ModuleCat.{u} R) ℕ) (I : Type u)
    [AddCommGroup I] [Module R I] (i : ℕ)
    (c : ((K.linearYonedaObj R (ModuleCat.of R I)).cycles i : Type u)) :
    (K.sc i).cycles ⟶ ModuleCat.of R I :=
  (K.sc i).iCycles ≫
    linearYonedaXToHom K I i ((K.linearYonedaObj R (ModuleCat.of R I)).iCycles i c)

private theorem toCycles_comp_linearYonedaCycleToCycles
    (K : ChainComplex (ModuleCat.{u} R) ℕ) (I : Type u) [AddCommGroup I] [Module R I] (i : ℕ)
    (c : ((K.linearYonedaObj R (ModuleCat.of R I)).cycles i : Type u)) :
    (K.sc i).toCycles ≫ linearYonedaCycleToCycles K I i c = 0 := by
  dsimp only [linearYonedaCycleToCycles]
  rw [← Category.assoc, ShortComplex.toCycles_i]
  exact TauCeti.ChainComplex.d_comp_linearYonedaObj_iCycles (X := K) (k := R)
    (Y := ModuleCat.of R I) i ((ComplexShape.down ℕ).prev i) c

private def cohomologyToHomOnCycles (K : ChainComplex (ModuleCat.{u} R) ℕ) (I : Type u)
    [AddCommGroup I] [Module R I] (i : ℕ) :
    ((K.linearYonedaObj R (ModuleCat.of R I)).cycles i : Type u) →ₗ[R]
      ((K.homology i : Type u) →ₗ[R] I) where
  toFun c :=
    ((K.sc i).descHomology (linearYonedaCycleToCycles K I i c)
      (toCycles_comp_linearYonedaCycleToCycles K I i c)).hom
  map_add' c₁ c₂ := by
    have hcat : (K.sc i).descHomology (linearYonedaCycleToCycles K I i (c₁ + c₂))
        (toCycles_comp_linearYonedaCycleToCycles K I i (c₁ + c₂)) =
        (K.sc i).descHomology (linearYonedaCycleToCycles K I i c₁)
          (toCycles_comp_linearYonedaCycleToCycles K I i c₁) +
        (K.sc i).descHomology (linearYonedaCycleToCycles K I i c₂)
          (toCycles_comp_linearYonedaCycleToCycles K I i c₂) := by
      refine (cancel_epi (K.sc i).homologyπ).mp ?_
      rw [Preadditive.comp_add, ShortComplex.π_descHomology, ShortComplex.π_descHomology,
        ShortComplex.π_descHomology]
      dsimp only [linearYonedaCycleToCycles]
      rw [← Preadditive.comp_add, ← linearYonedaXToHom_add]
      congr 2
      exact map_add ((K.linearYonedaObj R (ModuleCat.of R I)).iCycles i).hom c₁ c₂
    exact congrArg ModuleCat.Hom.hom hcat
  map_smul' r c := by
    rw [RingHom.id_apply]
    have hcat : (K.sc i).descHomology (linearYonedaCycleToCycles K I i (r • c))
        (toCycles_comp_linearYonedaCycleToCycles K I i (r • c)) =
        r • (K.sc i).descHomology (linearYonedaCycleToCycles K I i c)
          (toCycles_comp_linearYonedaCycleToCycles K I i c) := by
      refine (cancel_epi (K.sc i).homologyπ).mp ?_
      rw [Linear.comp_smul, ShortComplex.π_descHomology, ShortComplex.π_descHomology]
      dsimp only [linearYonedaCycleToCycles]
      rw [← Linear.comp_smul, ← linearYonedaXToHom_smul]
      congr 2
      exact map_smul ((K.linearYonedaObj R (ModuleCat.of R I)).iCycles i).hom r c
    exact congrArg ModuleCat.Hom.hom hcat

private theorem toCycles_comp_cohomologyToHomOnCycles (K : ChainComplex (ModuleCat.{u} R) ℕ)
    (I : Type u) [AddCommGroup I] [Module R I] (i : ℕ) :
    ((K.linearYonedaObj R (ModuleCat.of R I)).sc i).toCycles ≫
      ModuleCat.ofHom (cohomologyToHomOnCycles K I i) = 0 := by
  let L := K.linearYonedaObj R (ModuleCat.of R I)
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun g ↦ ?_
  have hcat : (K.sc i).descHomology (linearYonedaCycleToCycles K I i ((L.sc i).toCycles g))
      (toCycles_comp_linearYonedaCycleToCycles K I i ((L.sc i).toCycles g)) = 0 := by
    refine (cancel_epi (K.sc i).homologyπ).mp ?_
    rw [comp_zero, ShortComplex.π_descHomology]
    dsimp only [linearYonedaCycleToCycles, linearYonedaXToHom]
    let g' : K.X ((ComplexShape.up ℕ).prev i) ⟶ ModuleCat.of R I := g
    have hgi := TauCeti.ChainComplex.linearYonedaObj_iCycles_toCycles_apply (X := K) (k := R)
      (Y := ModuleCat.of R I) ((ComplexShape.up ℕ).prev i) i g'
    change K.iCycles i ≫ (L.iCycles i (L.toCycles ((ComplexShape.up ℕ).prev i) i g') :
      K.X i ⟶ ModuleCat.of R I) = 0
    rw [hgi, ← Category.assoc, HomologicalComplex.iCycles_d, zero_comp]
  exact congrArg ModuleCat.Hom.hom hcat

private def cohomologyToHom (K : ChainComplex (ModuleCat.{u} R) ℕ) (I : Type u) [AddCommGroup I]
    [Module R I] (i : ℕ) :
    ((K.linearYonedaObj R (ModuleCat.of R I)).homology i : Type u) →ₗ[R]
      ((K.homology i : Type u) →ₗ[R] I) :=
  (((K.linearYonedaObj R (ModuleCat.of R I)).sc i).descHomology
    (ModuleCat.ofHom (cohomologyToHomOnCycles K I i))
    (toCycles_comp_cohomologyToHomOnCycles K I i)).hom

private theorem cohomologyToHom_homologyπ_apply (K : ChainComplex (ModuleCat.{u} R) ℕ)
    (I : Type u) [AddCommGroup I] [Module R I] (i : ℕ)
    (c : ((K.linearYonedaObj R (ModuleCat.of R I)).cycles i : Type u))
    (z : (K.cycles i : Type u)) :
    cohomologyToHom K I i ((K.linearYonedaObj R (ModuleCat.of R I)).homologyπ i c)
        (K.homologyπ i z) =
      (((K.linearYonedaObj R (ModuleCat.of R I)).iCycles i c : K.X i ⟶ ModuleCat.of R I).hom)
        (K.iCycles i z) := by
  let L := K.linearYonedaObj R (ModuleCat.of R I)
  have h1 : cohomologyToHom K I i (L.homologyπ i c) = cohomologyToHomOnCycles K I i c :=
    congrArg (fun φ : (L.sc i).cycles ⟶ ModuleCat.of R ((K.homology i : Type u) →ₗ[R] I) ↦
      φ.hom c)
      (ShortComplex.π_descHomology (L.sc i) (ModuleCat.ofHom (cohomologyToHomOnCycles K I i))
        (toCycles_comp_cohomologyToHomOnCycles K I i))
  rw [h1]
  exact congrArg (fun φ : (K.sc i).cycles ⟶ ModuleCat.of R I ↦ φ.hom z)
    (ShortComplex.π_descHomology (K.sc i) (linearYonedaCycleToCycles K I i c)
      (toCycles_comp_linearYonedaCycleToCycles K I i c))

private theorem cohomologyToHom_naturality {K' K : ChainComplex (ModuleCat.{u} R) ℕ}
    (α : K' ⟶ K) (I : Type u) [AddCommGroup I] [Module R I] (i : ℕ)
    (h : ((K.linearYonedaObj R (ModuleCat.of R I)).homology i : Type u)) :
    cohomologyToHom K' I i
        ((HomologicalComplex.homologyMap
          (K := K.linearYonedaObj R (ModuleCat.of R I))
          (L := K'.linearYonedaObj R (ModuleCat.of R I))
          ((TauCeti.ChainComplex.linearYonedaFunctor R (ModuleCat.of R I)).map α.op) i).hom h) =
      (cohomologyToHom K I i h).comp (HomologicalComplex.homologyMap α i).hom := by
  obtain ⟨c, rfl⟩ := (ModuleCat.epi_iff_surjective
    ((K.linearYonedaObj R (ModuleCat.of R I)).homologyπ i)).mp inferInstance h
  ext z
  obtain ⟨z', rfl⟩ := (ModuleCat.epi_iff_surjective (K'.homologyπ i)).mp inferInstance z
  rw [LinearMap.comp_apply]
  have hmap := TauCeti.ChainComplex.homologyMap_linearYonedaFunctor_map_homologyπ_apply
    (X := K) (X' := K') (k := R) (Y := ModuleCat.of R I) α i c
  have hmap' : (HomologicalComplex.homologyMap α i).hom (K'.homologyπ i z') =
      K.homologyπ i (HomologicalComplex.cyclesMap α i z') :=
    congrArg (fun φ : K'.cycles i ⟶ K.homology i ↦ φ.hom z')
      (HomologicalComplex.homologyπ_naturality α i)
  rw [hmap, hmap', cohomologyToHom_homologyπ_apply, cohomologyToHom_homologyπ_apply]
  have hic := TauCeti.ChainComplex.iCycles_cyclesMap_linearYonedaFunctor_map_apply
    (X := K) (X' := K') (k := R) (Y := ModuleCat.of R I) α i c
  have hic' : K.iCycles i (HomologicalComplex.cyclesMap α i z') =
      (α.f i).hom (K'.iCycles i z') :=
    congrArg (fun φ : K'.cycles i ⟶ K.X i ↦ φ.hom z')
      (HomologicalComplex.cyclesMap_i α i)
  rw [hic, hic']
  rfl

private theorem cohomologyToHom_injective_of_injective (K : ChainComplex (ModuleCat.{u} R) ℕ)
    (I : Type u) [AddCommGroup I] [Module R I] [Module.Injective R I] (j : ℕ) :
    Function.Injective (cohomologyToHom K I (j + 1)) := by
  let L := K.linearYonedaObj R (ModuleCat.of R I)
  rw [injective_iff_map_eq_zero]
  intro h hh
  obtain ⟨c, rfl⟩ := (ModuleCat.epi_iff_surjective (L.homologyπ (j + 1))).mp inferInstance h
  let f : K.X (j + 1) ⟶ ModuleCat.of R I := L.iCycles (j + 1) c
  have hker : LinearMap.ker (K.d (j + 1) j).hom ≤ LinearMap.ker f.hom := by
    intro v hv
    have hex : (ShortComplex.mk (K.iCycles (j + 1)) (K.d (j + 1) j)
        (HomologicalComplex.iCycles_d K (j + 1) j)).Exact :=
      ShortComplex.exact_of_f_is_kernel _ (K.cyclesIsKernel (j + 1) j (by simp))
    obtain ⟨z, rfl⟩ := (ShortComplex.moduleCat_exact_iff _).mp hex v hv
    have h0 := LinearMap.congr_fun hh (K.homologyπ (j + 1) z)
    rwa [cohomologyToHom_homologyπ_apply] at h0
  let qbar : (K.X (j + 1) ⧸ LinearMap.ker (K.d (j + 1) j).hom) →ₗ[R] I :=
    Submodule.liftQ (LinearMap.ker (K.d (j + 1) j).hom) f.hom hker
  let qrange : LinearMap.range (K.d (j + 1) j).hom →ₗ[R] I :=
    qbar.comp (K.d (j + 1) j).hom.quotKerEquivRange.symm.toLinearMap
  obtain ⟨g, hg⟩ := Module.Injective.out (LinearMap.range (K.d (j + 1) j).hom).subtype
    (Submodule.injective_subtype _) qrange
  have hdg : K.d (j + 1) j ≫ ModuleCat.ofHom g = f := by
    apply ModuleCat.hom_ext
    ext v
    have h1 := hg ⟨(K.d (j + 1) j).hom v, LinearMap.mem_range_self _ v⟩
    change g ((K.d (j + 1) j).hom v) = qbar ((K.d (j + 1) j).hom.quotKerEquivRange.symm
      ⟨(K.d (j + 1) j).hom v, LinearMap.mem_range_self _ v⟩) at h1
    rw [LinearMap.quotKerEquivRange_symm_apply_image] at h1
    exact h1
  let gX : L.X j := ModuleCat.ofHom g
  have hc_eq : L.toCycles j (j + 1) gX = c := by
    apply (ModuleCat.mono_iff_injective (L.iCycles (j + 1))).mp inferInstance
    change (K.linearYonedaObj R (ModuleCat.of R I)).iCycles (j + 1)
      ((K.linearYonedaObj R (ModuleCat.of R I)).toCycles j (j + 1) gX) = f
    rw [TauCeti.ChainComplex.linearYonedaObj_iCycles_toCycles_apply (X := K) (k := R)
      (Y := ModuleCat.of R I) j (j + 1) gX]
    exact hdg
  rw [← hc_eq]
  exact TauCeti.ChainComplex.linearYonedaObj_homologyπ_toCycles_apply (X := K) (k := R)
    (Y := ModuleCat.of R I) j (j + 1) gX

private theorem cohomologyToHom_surjective_of_injective (K : ChainComplex (ModuleCat.{u} R) ℕ)
    (I : Type u) [AddCommGroup I] [Module R I] [Module.Injective R I] (i : ℕ) :
    Function.Surjective (cohomologyToHom K I i) := by
  let L := K.linearYonedaObj R (ModuleCat.of R I)
  intro φ
  have hinj : Function.Injective (K.iCycles i).hom :=
    (ModuleCat.mono_iff_injective (K.iCycles i)).mp inferInstance
  obtain ⟨f, hf⟩ := Module.Injective.out (K.iCycles i).hom hinj (φ.comp (K.homologyπ i).hom)
  have hdf : K.d (i + 1) i ≫ ModuleCat.ofHom f = 0 := by
    apply ModuleCat.hom_ext
    ext x
    change f ((K.d (i + 1) i).hom x) = 0
    have h1 : (K.d (i + 1) i).hom x = (K.iCycles i).hom (K.toCycles (i + 1) i x) :=
      congrArg (fun ψ : K.X (i + 1) ⟶ K.X i ↦ ψ.hom x)
        (HomologicalComplex.toCycles_i K (i + 1) i).symm
    rw [h1, hf]
    change φ ((K.toCycles (i + 1) i ≫ K.homologyπ i).hom x) = 0
    rw [HomologicalComplex.toCycles_comp_homologyπ]
    exact map_zero φ
  let fX : L.X i := ModuleCat.ofHom f
  have hex : (ShortComplex.mk (L.iCycles i) (L.d i (i + 1))
      (HomologicalComplex.iCycles_d L i (i + 1))).Exact :=
    ShortComplex.exact_of_f_is_kernel _ (L.cyclesIsKernel i (i + 1) (by simp))
  obtain ⟨c, hc⟩ := (ShortComplex.moduleCat_exact_iff _).mp hex fX hdf
  refine ⟨L.homologyπ i c, ?_⟩
  ext x
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ i)).mp inferInstance x
  rw [cohomologyToHom_homologyπ_apply]
  have hc' : (L.iCycles i c : K.X i ⟶ ModuleCat.of R I) = ModuleCat.ofHom f := hc
  rw [hc']
  exact hf z

/-- If `x` is weakly secant, then `\varinjlim_{n ≥ 1} H^1(x^(n); I) = 0` for every injective
`R`-module `I` (forward direction `(i) → (iii)` of Lemma ). -/
theorem IsWeaklySecant.subsingleton_koszulCohomologyDirectLimit_of_injective {k : ℕ}
    {x : Fin k → R} (hx : IsWeaklySecant x) (I : Type u) [AddCommGroup I] [Module R I]
    [Module.Injective R I] :
    Subsingleton (koszulCohomologyDirectLimit x I 1) := by
  rw [isWeaklySecant_iff, ModuleTower.isProZero_iff_exists_transitionOfLE_eq_zero] at hx
  refine subsingleton_of_forall_eq 0 fun w ↦ ?_
  obtain ⟨n, z, rfl⟩ := koszulCohomologyDirectLimit_exists_of x I 1 w
  obtain ⟨m, hnm, hm⟩ := hx n
  rw [koszulRingHomologyTower_transitionOfLE] at hm
  rw [koszulCohomologyDirectLimitOf_eq_zero_iff]
  refine ⟨m, hnm, ?_⟩
  have hzero : (HomologicalComplex.homologyMap
      (K := (koszulComplex (Fintype.linearCombination R (powSeq x (n + 1)))).linearYonedaObj R
        (ModuleCat.of R I))
      (L := (koszulComplex (Fintype.linearCombination R (powSeq x (m + 1)))).linearYonedaObj R
        (ModuleCat.of R I))
      ((TauCeti.ChainComplex.linearYonedaFunctor R (ModuleCat.of R I)).map
        (koszulRingTransition x (Nat.add_le_add_right hnm 1)).op) 1).hom z = 0 := by
    apply cohomologyToHom_injective_of_injective
      (koszulComplex (Fintype.linearCombination R (powSeq x (m + 1)))) I 0
    have hnat := cohomologyToHom_naturality (koszulRingTransition x (Nat.add_le_add_right hnm 1))
      I 1 z
    have hm' : (HomologicalComplex.homologyMap
        (koszulRingTransition x (Nat.add_le_add_right hnm 1)) 1).hom = 0 := hm
    rw [hm', LinearMap.comp_zero] at hnat
    exact hnat.trans (map_zero _).symm
  exact hzero

/-- If `x` is weakly secant, then `\check{H}^1_x(I) = 0` for every injective `R`-module `I`
(forward direction `(i) → (iv)` of Lemma ). -/
theorem IsWeaklySecant.subsingleton_cechCohomology_one_of_injective {k : ℕ} {x : Fin k → R}
    (hx : IsWeaklySecant x) (I : Type u) [AddCommGroup I] [Module R I] [Module.Injective R I] :
    Subsingleton (cechCohomology x I 1) :=
  (koszulCohomologyDirectLimitEquivCech x I 1).toEquiv.subsingleton_congr.mp
    (hx.subsingleton_koszulCohomologyDirectLimit_of_injective I)

/-- Reverse direction `(iii) → (i)` of Lemma : if
`\varinjlim_{n ≥ 1} H^1(x^(n); I) = 0` for every injective `R`-module `I : Type u`, then `x` is
weakly secant. -/
theorem isWeaklySecant_of_forall_injective_koszulCohomologyDirectLimit {k : ℕ} {x : Fin k → R}
    (h : ∀ (I : Type u) [AddCommGroup I] [Module R I] [Module.Injective R I],
      Subsingleton (koszulCohomologyDirectLimit x I 1)) :
    IsWeaklySecant x := by
  rw [isWeaklySecant_iff, ModuleTower.isProZero_iff_exists_transitionOfLE_eq_zero]
  intro n
  let Kₙ := koszulComplex (Fintype.linearCombination R (powSeq x (n + 1)))
  let Iobj : ModuleCat.{u} R := Injective.under (Kₙ.homology 1)
  have hI_cat : CategoryTheory.Injective (ModuleCat.of R (Iobj : Type u)) :=
    inferInstanceAs (CategoryTheory.Injective Iobj)
  have hI_mod : Module.Injective R (Iobj : Type u) :=
    Module.injective_module_of_injective_object R (Iobj : Type u)
  let ι : Kₙ.homology 1 ⟶ Iobj := Injective.ι (Kₙ.homology 1)
  have hinj : Function.Injective ι.hom := (ModuleCat.mono_iff_injective ι).mp inferInstance
  obtain ⟨z, hz⟩ := cohomologyToHom_surjective_of_injective Kₙ (Iobj : Type u) 1 ι.hom
  have : Subsingleton (koszulCohomologyDirectLimit x (Iobj : Type u) 1) := h (Iobj : Type u)
  obtain ⟨m, hnm, hm⟩ := (koszulCohomologyDirectLimitOf_eq_zero_iff x (Iobj : Type u) 1 n z).mp
    (Subsingleton.elim _ _)
  refine ⟨m, hnm, ?_⟩
  rw [koszulRingHomologyTower_transitionOfLE]
  have hnat := cohomologyToHom_naturality (koszulRingTransition x (Nat.add_le_add_right hnm 1))
    (Iobj : Type u) 1 z
  rw [hz] at hnat
  have hm' : (HomologicalComplex.homologyMap
      (K := Kₙ.linearYonedaObj R (ModuleCat.of R (Iobj : Type u)))
      (L := (koszulComplex (Fintype.linearCombination R (powSeq x (m + 1)))).linearYonedaObj R
        (ModuleCat.of R (Iobj : Type u)))
      ((TauCeti.ChainComplex.linearYonedaFunctor R (ModuleCat.of R (Iobj : Type u))).map
        (koszulRingTransition x (Nat.add_le_add_right hnm 1)).op) 1).hom z = 0 := hm
  have hzero : cohomologyToHom (koszulComplex (Fintype.linearCombination R (powSeq x (m + 1))))
      (Iobj : Type u) 1
      ((HomologicalComplex.homologyMap
        (K := Kₙ.linearYonedaObj R (ModuleCat.of R (Iobj : Type u)))
        (L := (koszulComplex (Fintype.linearCombination R (powSeq x (m + 1)))).linearYonedaObj R
          (ModuleCat.of R (Iobj : Type u)))
        ((TauCeti.ChainComplex.linearYonedaFunctor R (ModuleCat.of R (Iobj : Type u))).map
          (koszulRingTransition x (Nat.add_le_add_right hnm 1)).op) 1).hom z) = 0 := by
    rw [hm', map_zero]
  have hcomp : ι.hom.comp
      (HomologicalComplex.homologyMap
        (koszulRingTransition x (Nat.add_le_add_right hnm 1)) 1).hom = 0 :=
    hnat.symm.trans hzero
  change (HomologicalComplex.homologyMap
      (koszulRingTransition x (Nat.add_le_add_right hnm 1)) 1).hom = 0
  ext a
  apply hinj
  have ha := LinearMap.congr_fun hcomp a
  rw [LinearMap.zero_apply, map_zero]
  exact ha

end InjectiveDuality

/-! ### Lemma  (i)–(v) TFAE -/

section WeaklySecantTFAE

variable {R : Type u} [CommRing R] {k : ℕ}

/-- Equivalence `(i) ↔ (ii)` of Lemma . -/
theorem isWeaklySecant_iff_forall_flat (x : Fin k → R) :
    IsWeaklySecant x ↔
      ∀ (F : Type u) [AddCommGroup F] [Module R F] [Module.Flat R F],
        (koszulHomologyTower x F 1).IsProZero :=
  ⟨fun hx F _ _ _ ↦ hx.isProZero_of_flat F, fun h ↦ (isWeaklySecant_iff_module x).mpr (h R)⟩

/-- Equivalence `(i) ↔ (iii)` of Lemma . -/
theorem isWeaklySecant_iff_forall_injective_koszulCohomologyDirectLimit (x : Fin k → R) :
    IsWeaklySecant x ↔
      ∀ (I : Type u) [AddCommGroup I] [Module R I] [Module.Injective R I],
        Subsingleton (koszulCohomologyDirectLimit x I 1) :=
  ⟨fun hx I _ _ _ ↦ hx.subsingleton_koszulCohomologyDirectLimit_of_injective I,
    isWeaklySecant_of_forall_injective_koszulCohomologyDirectLimit⟩

/-- Equivalence `(i) ↔ (iv)` of Lemma . -/
theorem isWeaklySecant_iff_forall_injective_cechCohomology (x : Fin k → R) :
    IsWeaklySecant x ↔
      ∀ (I : Type u) [AddCommGroup I] [Module R I] [Module.Injective R I],
        Subsingleton (cechCohomology x I 1) := by
  rw [isWeaklySecant_iff_forall_injective_koszulCohomologyDirectLimit]
  exact forall_congr' fun I ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
    (koszulCohomologyDirectLimitEquivCech x I 1).toEquiv.subsingleton_congr

/-- Equivalence `(i) ↔ (v)` of Lemma  via Emmanouil's theorem. -/
theorem isWeaklySecant_iff_lim_and_limOne_polynomial (x : Fin k → R) :
    IsWeaklySecant x ↔
      (koszulHomologyTower x (Polynomial R) 1).lim = ⊥ ∧
        Subsingleton (koszulHomologyTower x (Polynomial R) 1).limOne := by
  have : Module.Flat R (Polynomial R) := Module.Flat.of_free (M := Polynomial R)
  have hiso := koszulHomologyTowerFlatIso x (Polynomial R) 1
  rw [lim_eq_bot_iff_of_iso hiso, subsingleton_limOne_iff_of_iso hiso,
    ← PaperLib.ModuleTower.isProZero_iff_lim_and_limOne_lTensor_polynomial, isWeaklySecant_iff]

/-- **Lemma **: Five-way characterization of weakly secant sequences. -/
theorem weaklySecant_tfae (x : Fin k → R) :
    List.TFAE
      [ IsWeaklySecant x,
        ∀ (F : Type u) [AddCommGroup F] [Module R F] [Module.Flat R F],
          (koszulHomologyTower x F 1).IsProZero,
        ∀ (I : Type u) [AddCommGroup I] [Module R I] [Module.Injective R I],
          Subsingleton (koszulCohomologyDirectLimit x I 1),
        ∀ (I : Type u) [AddCommGroup I] [Module R I] [Module.Injective R I],
          Subsingleton (cechCohomology x I 1),
        (koszulHomologyTower x (Polynomial R) 1).lim = ⊥ ∧
          Subsingleton (koszulHomologyTower x (Polynomial R) 1).limOne ] := by
  tfae_have 1 ↔ 2 := isWeaklySecant_iff_forall_flat x
  tfae_have 1 ↔ 3 := isWeaklySecant_iff_forall_injective_koszulCohomologyDirectLimit x
  tfae_have 1 ↔ 4 := isWeaklySecant_iff_forall_injective_cechCohomology x
  tfae_have 1 ↔ 5 := isWeaklySecant_iff_lim_and_limOne_polynomial x
  tfae_finish

end WeaklySecantTFAE

/-! ### Weakly Pro-Regularity for Noetherian Modules and Rings -/

section NoetherianWeaklyProRegular

variable {R : Type u} [CommRing R]

private theorem koszulHomologyMap_eq_zero_iff {M : Type u} [AddCommGroup M] [Module R M]
    {N : Type v} [AddCommGroup N] [Module R N]
    {φ ψ : Module.Dual R M} (g : M →ₗ[R] M) (hg : ψ ∘ₗ g = φ) (p : ℕ) :
    (HomologicalComplex.homologyMap (koszulModuleComplex.mapLeft g hg N) (p + 1)).hom = 0 ↔
      ∀ z : ⋀[R]^(p + 1) M ⊗[R] N, koszulModuleDifferential φ N p z = 0 →
        LinearMap.rTensor N (exteriorPower.map (p + 1) g) z ∈
          LinearMap.range (koszulModuleDifferential ψ N (p + 1)) := by
  let K := koszulModuleComplex φ N
  let L := koszulModuleComplex ψ N
  let α := koszulModuleComplex.mapLeft g hg N
  have hker_K : ∀ z : ⋀[R]^(p + 1) M ⊗[R] N,
      koszulModuleDifferential φ N p z = 0 ↔
        ∃ c : (K.cycles (p + 1) : Type (max u v)), K.iCycles (p + 1) c = z := by
    intro z
    have hex : (ShortComplex.mk (K.iCycles (p + 1)) (K.d (p + 1) p)
        (HomologicalComplex.iCycles_d K (p + 1) p)).Exact :=
      ShortComplex.exact_of_f_is_kernel _ (K.cyclesIsKernel (p + 1) p (by simp))
    refine ⟨fun hz ↦ (ShortComplex.moduleCat_exact_iff _).mp hex z
      ((koszulModuleComplex_d_apply φ N p z).trans hz), ?_⟩
    rintro ⟨c, rfl⟩
    have hd : (K.d (p + 1) p).hom (K.iCycles (p + 1) c) = 0 :=
      congrArg (fun φ' : K.cycles (p + 1) ⟶ K.X p ↦ φ'.hom c)
        (HomologicalComplex.iCycles_d K (p + 1) p)
    exact (koszulModuleComplex_d_apply φ N p (K.iCycles (p + 1) c)).symm.trans hd
  have hbd_L : ∀ c : (L.cycles (p + 1) : Type (max u v)),
      L.homologyπ (p + 1) c = 0 ↔
        (L.iCycles (p + 1) c : ⋀[R]^(p + 1) M ⊗[R] N) ∈
          LinearMap.range (koszulModuleDifferential ψ N (p + 1)) := by
    intro c
    have hex : (ShortComplex.mk (L.toCycles (p + 2) (p + 1)) (L.homologyπ (p + 1))
        (HomologicalComplex.toCycles_comp_homologyπ L (p + 2) (p + 1))).Exact :=
      ShortComplex.exact_of_g_is_cokernel _ (L.homologyIsCokernel (p + 2) (p + 1) (by simp))
    constructor
    · intro hc
      obtain ⟨w, hw⟩ := (ShortComplex.moduleCat_exact_iff _).mp hex c hc
      refine ⟨w, ?_⟩
      rw [← koszulModuleComplex_d_apply ψ N (p + 1) w,
        ← HomologicalComplex.toCycles_i L (p + 2) (p + 1)]
      exact congrArg (L.iCycles (p + 1)).hom hw
    · rintro ⟨w, hw⟩
      have hw' : L.toCycles (p + 2) (p + 1) w = c := by
        apply (ModuleCat.mono_iff_injective (L.iCycles (p + 1))).mp inferInstance
        change (L.toCycles (p + 2) (p + 1) ≫ L.iCycles (p + 1)).hom w = L.iCycles (p + 1) c
        rw [HomologicalComplex.toCycles_i, koszulModuleComplex_d_apply]
        exact hw
      rw [← hw']
      exact congrArg (fun φ' : L.X (p + 2) ⟶ L.homology (p + 1) ↦ φ'.hom w)
        (HomologicalComplex.toCycles_comp_homologyπ L (p + 2) (p + 1))
  have hic_eq : ∀ c : (K.cycles (p + 1) : Type (max u v)),
      L.iCycles (p + 1) (HomologicalComplex.cyclesMap α (p + 1) c) =
        LinearMap.rTensor N (exteriorPower.map (p + 1) g) (K.iCycles (p + 1) c) := by
    intro c
    have hi := congrArg (fun φ' : K.cycles (p + 1) ⟶ L.X (p + 1) ↦ φ'.hom c)
      (HomologicalComplex.cyclesMap_i α (p + 1))
    change L.iCycles (p + 1) (HomologicalComplex.cyclesMap α (p + 1) c) =
      (α.f (p + 1)).hom (K.iCycles (p + 1) c) at hi
    rw [hi, show α = koszulModuleComplex.mapLeft g hg N from rfl, koszulModuleComplex.mapLeft_f]
    rfl
  constructor
  · intro h0 z hz
    obtain ⟨c, rfl⟩ := (hker_K z).mp hz
    have hmap := congrArg (fun φ' : K.cycles (p + 1) ⟶ L.homology (p + 1) ↦ φ'.hom c)
      (HomologicalComplex.homologyπ_naturality α (p + 1))
    have hc0 : L.homologyπ (p + 1) (HomologicalComplex.cyclesMap α (p + 1) c) = 0 := by
      change (HomologicalComplex.homologyMap α (p + 1)).hom (K.homologyπ (p + 1) c) =
        L.homologyπ (p + 1) (HomologicalComplex.cyclesMap α (p + 1) c) at hmap
      rw [← hmap, h0]
      rfl
    rw [← hic_eq c]
    exact (hbd_L _).mp hc0
  · intro h
    have hcat : HomologicalComplex.homologyMap α (p + 1) = 0 := by
      refine (cancel_epi (K.homologyπ (p + 1))).mp ?_
      rw [comp_zero]
      apply ModuleCat.hom_ext
      ext c
      have hmap := congrArg (fun φ' : K.cycles (p + 1) ⟶ L.homology (p + 1) ↦ φ'.hom c)
        (HomologicalComplex.homologyπ_naturality α (p + 1))
      change (HomologicalComplex.homologyMap α (p + 1)).hom (K.homologyπ (p + 1) c) =
        L.homologyπ (p + 1) (HomologicalComplex.cyclesMap α (p + 1) c) at hmap
      change (HomologicalComplex.homologyMap α (p + 1)).hom (K.homologyπ (p + 1) c) = 0
      rw [hmap, hbd_L, hic_eq]
      exact h (K.iCycles (p + 1) c) ((hker_K _).mpr ⟨c, rfl⟩)
    rw [hcat]
    rfl

private def coprodProj₁ {M : Type u} [AddCommGroup M] [Module R M] (N : Type v) [AddCommGroup N]
    [Module R N] (p : ℕ) :
    ⋀[R]^p (M × R) ⊗[R] N →ₗ[R] ⋀[R]^p M ⊗[R] N :=
  LinearMap.rTensor N (exteriorPower.map p (LinearMap.fst R M R))

private def coprodProj₂ {M : Type u} [AddCommGroup M] [Module R M] (N : Type v) [AddCommGroup N]
    [Module R N] (p : ℕ) :
    ⋀[R]^(p + 1) (M × R) ⊗[R] N →ₗ[R] ⋀[R]^p M ⊗[R] N :=
  LinearMap.rTensor N
    (exteriorPower.map p (LinearMap.fst R M R) ∘ₗ koszulDifferential (LinearMap.snd R M R) p)

private def coprodInl {M : Type u} [AddCommGroup M] [Module R M] (N : Type v) [AddCommGroup N]
    [Module R N] (p : ℕ) :
    ⋀[R]^p M ⊗[R] N →ₗ[R] ⋀[R]^p (M × R) ⊗[R] N :=
  LinearMap.rTensor N (exteriorPower.map p (LinearMap.inl R M R))

private def coprodWedgeInr {M : Type u} [AddCommGroup M] [Module R M] (N : Type v) [AddCommGroup N]
    [Module R N] (p : ℕ) :
    ⋀[R]^p M ⊗[R] N →ₗ[R] ⋀[R]^(p + 1) (M × R) ⊗[R] N :=
  LinearMap.rTensor N
    (ExteriorAlgebra.wedgeLeft (LinearMap.inr R M R 1) p ∘ₗ
      exteriorPower.map p (LinearMap.inl R M R))

private theorem coprod_decomp {M : Type u} [AddCommGroup M] [Module R M] (N : Type v)
    [AddCommGroup N] [Module R N] (p : ℕ) (z : ⋀[R]^(p + 1) (M × R) ⊗[R] N) :
    coprodInl N (p + 1) (coprodProj₁ N (p + 1) z) +
      coprodWedgeInr N p (coprodProj₂ N p z) = z := by
  have hlin : exteriorPower.map (p + 1) (LinearMap.inl R M R) ∘ₗ
        exteriorPower.map (p + 1) (LinearMap.fst R M R) +
      (ExteriorAlgebra.wedgeLeft (LinearMap.inr R M R 1) p ∘ₗ
        exteriorPower.map p (LinearMap.inl R M R)) ∘ₗ
        (exteriorPower.map p (LinearMap.fst R M R) ∘ₗ koszulDifferential (LinearMap.snd R M R) p) =
      LinearMap.id := by
    refine LinearMap.ext fun a ↦ Subtype.ext ?_
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, Submodule.coe_add,
      exteriorPower.coe_map, ExteriorAlgebra.coe_wedgeLeft_apply, coe_koszulDifferential_apply]
    conv_rhs => rw [← ExteriorAlgebra.map_inl_map_fst_add_ι_inr_mul_contractLeft_snd
      (a : ExteriorAlgebra R (M × R))]
  have hr := congrArg (LinearMap.rTensor N) hlin
  rw [LinearMap.rTensor_add, LinearMap.rTensor_id,
    LinearMap.rTensor_comp N (exteriorPower.map (p + 1) (LinearMap.inl R M R))
      (exteriorPower.map (p + 1) (LinearMap.fst R M R)),
    LinearMap.rTensor_comp N
      (ExteriorAlgebra.wedgeLeft (LinearMap.inr R M R 1) p ∘ₗ
        exteriorPower.map p (LinearMap.inl R M R))
      (exteriorPower.map p (LinearMap.fst R M R) ∘ₗ
        koszulDifferential (LinearMap.snd R M R) p)] at hr
  exact LinearMap.congr_fun hr z

private theorem coprodProj₁_diff {M : Type u} [AddCommGroup M] [Module R M] (φ : Module.Dual R M)
    (y : R) (N : Type v) [AddCommGroup N] [Module R N] (p : ℕ)
    (z : ⋀[R]^(p + 1) (M × R) ⊗[R] N) :
    coprodProj₁ N p (koszulModuleDifferential (φ.coprod (LinearMap.toSpanSingleton R R y)) N p z) =
      koszulModuleDifferential φ N p (coprodProj₁ N (p + 1) z) + y • coprodProj₂ N p z := by
  have hlin : exteriorPower.map p (LinearMap.fst R M R) ∘ₗ
        koszulDifferential (φ.coprod (LinearMap.toSpanSingleton R R y)) p =
      koszulDifferential φ p ∘ₗ exteriorPower.map (p + 1) (LinearMap.fst R M R) +
      y • (exteriorPower.map p (LinearMap.fst R M R) ∘ₗ
        koszulDifferential (LinearMap.snd R M R) p) :=
    LinearMap.ext fun a ↦ map_fst_koszulDifferential_coprod φ y p a
  have hr := congrArg (LinearMap.rTensor N) hlin
  rw [LinearMap.rTensor_comp N (exteriorPower.map p (LinearMap.fst R M R))
      (koszulDifferential (φ.coprod (LinearMap.toSpanSingleton R R y)) p),
    LinearMap.rTensor_add,
    LinearMap.rTensor_comp N (koszulDifferential φ p)
      (exteriorPower.map (p + 1) (LinearMap.fst R M R)),
    LinearMap.rTensor_smul] at hr
  simpa [coprodProj₁, coprodProj₂, koszulModuleDifferential_def] using LinearMap.congr_fun hr z

private theorem coprodProj₂_diff {M : Type u} [AddCommGroup M] [Module R M] (φ : Module.Dual R M)
    (y : R) (N : Type v) [AddCommGroup N] [Module R N] (p : ℕ)
    (z : ⋀[R]^(p + 2) (M × R) ⊗[R] N) :
    coprodProj₂ N p
        (koszulModuleDifferential (φ.coprod (LinearMap.toSpanSingleton R R y)) N (p + 1) z) =
      -koszulModuleDifferential φ N p (coprodProj₂ N (p + 1) z) := by
  have hlin : (exteriorPower.map p (LinearMap.fst R M R) ∘ₗ
        koszulDifferential (LinearMap.snd R M R) p) ∘ₗ
        koszulDifferential (φ.coprod (LinearMap.toSpanSingleton R R y)) (p + 1) =
      -(koszulDifferential φ p ∘ₗ (exteriorPower.map (p + 1) (LinearMap.fst R M R) ∘ₗ
        koszulDifferential (LinearMap.snd R M R) (p + 1))) := by
    refine LinearMap.ext fun a ↦ Subtype.ext ?_
    have h := ExteriorAlgebra.contractLeft_map_fst_contractLeft_snd φ y (a : ExteriorAlgebra R _)
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, Submodule.coe_neg, exteriorPower.coe_map,
      coe_koszulDifferential_apply]
    rw [h, neg_neg]
  have hr := congrArg (LinearMap.rTensor N) hlin
  rw [LinearMap.rTensor_comp N
      (exteriorPower.map p (LinearMap.fst R M R) ∘ₗ koszulDifferential (LinearMap.snd R M R) p)
      (koszulDifferential (φ.coprod (LinearMap.toSpanSingleton R R y)) (p + 1)),
    LinearMap.rTensor_neg,
    LinearMap.rTensor_comp N (koszulDifferential φ p)
      (exteriorPower.map (p + 1) (LinearMap.fst R M R) ∘ₗ
        koszulDifferential (LinearMap.snd R M R) (p + 1))] at hr
  rw [koszulModuleDifferential_def, koszulModuleDifferential_def]
  exact LinearMap.congr_fun hr z

private theorem diff_coprodWedgeInr {M : Type u} [AddCommGroup M] [Module R M]
    (φ : Module.Dual R M) (y : R) (N : Type v) [AddCommGroup N] [Module R N] (p : ℕ)
    (c : ⋀[R]^(p + 1) M ⊗[R] N) :
    koszulModuleDifferential (φ.coprod (LinearMap.toSpanSingleton R R y)) N (p + 1)
        (coprodWedgeInr N (p + 1) c) =
      y • coprodInl N (p + 1) c - coprodWedgeInr N p (koszulModuleDifferential φ N p c) := by
  have hlin : koszulDifferential (φ.coprod (LinearMap.toSpanSingleton R R y)) (p + 1) ∘ₗ
        (ExteriorAlgebra.wedgeLeft (LinearMap.inr R M R 1) (p + 1) ∘ₗ
          exteriorPower.map (p + 1) (LinearMap.inl R M R)) =
      y • exteriorPower.map (p + 1) (LinearMap.inl R M R) -
      (ExteriorAlgebra.wedgeLeft (LinearMap.inr R M R 1) p ∘ₗ
        exteriorPower.map p (LinearMap.inl R M R)) ∘ₗ koszulDifferential φ p := by
    refine LinearMap.ext fun a ↦ Subtype.ext ?_
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply, Submodule.coe_sub,
      Submodule.coe_smul, exteriorPower.coe_map, ExteriorAlgebra.coe_wedgeLeft_apply,
      coe_koszulDifferential_apply, ExteriorAlgebra.contractLeft_coprod_ι_inr_mul,
      ExteriorAlgebra.contractLeft_coprod_map_inl]
  have hr := congrArg (LinearMap.rTensor N) hlin
  rw [LinearMap.rTensor_comp N
      (koszulDifferential (φ.coprod (LinearMap.toSpanSingleton R R y)) (p + 1))
      (ExteriorAlgebra.wedgeLeft (LinearMap.inr R M R 1) (p + 1) ∘ₗ
        exteriorPower.map (p + 1) (LinearMap.inl R M R)),
    LinearMap.rTensor_sub, LinearMap.rTensor_smul,
    LinearMap.rTensor_comp N
      (ExteriorAlgebra.wedgeLeft (LinearMap.inr R M R 1) p ∘ₗ
        exteriorPower.map p (LinearMap.inl R M R))
      (koszulDifferential φ p)] at hr
  rw [koszulModuleDifferential_def, koszulModuleDifferential_def]
  exact LinearMap.congr_fun hr c

private theorem diff_coprodInl {M : Type u} [AddCommGroup M] [Module R M] (φ : Module.Dual R M)
    (y : R) (N : Type v) [AddCommGroup N] [Module R N] (p : ℕ) (v : ⋀[R]^(p + 1) M ⊗[R] N) :
    koszulModuleDifferential (φ.coprod (LinearMap.toSpanSingleton R R y)) N p
        (coprodInl N (p + 1) v) =
      coprodInl N p (koszulModuleDifferential φ N p v) := by
  have hcomp : (φ.coprod (LinearMap.toSpanSingleton R R y)) ∘ₗ LinearMap.inl R M R = φ := by
    ext m; simp
  simp only [coprodInl, koszulModuleDifferential_map_left, hcomp]

private theorem coprodProj₂_prodMap {M : Type u} [AddCommGroup M] [Module R M] (N : Type v)
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] M) (c : R) (p : ℕ)
    (z : ⋀[R]^(p + 1) (M × R) ⊗[R] N) :
    coprodProj₂ N p
        (LinearMap.rTensor N
          (exteriorPower.map (p + 1) (f.prodMap (LinearMap.toSpanSingleton R R c))) z) =
      c • LinearMap.rTensor N (exteriorPower.map p f) (coprodProj₂ N p z) := by
  have hsnd : (LinearMap.snd R M R) ∘ₗ (f.prodMap (LinearMap.toSpanSingleton R R c)) =
      c • LinearMap.snd R M R := LinearMap.ext fun ⟨_, _⟩ ↦ by simp [mul_comm]
  have hlin : (exteriorPower.map p (LinearMap.fst R M R) ∘ₗ
        koszulDifferential (LinearMap.snd R M R) p) ∘ₗ
        exteriorPower.map (p + 1) (f.prodMap (LinearMap.toSpanSingleton R R c)) =
      c • (exteriorPower.map p f ∘ₗ (exteriorPower.map p (LinearMap.fst R M R) ∘ₗ
        koszulDifferential (LinearMap.snd R M R) p)) := by
    rw [LinearMap.comp_assoc, koszulDifferential_comp_map _ hsnd p, ← LinearMap.comp_assoc,
      ← exteriorPower.map_comp]
    have hf : LinearMap.fst R M R ∘ₗ f.prodMap (LinearMap.toSpanSingleton R R c) =
        f ∘ₗ LinearMap.fst R M R := LinearMap.ext fun ⟨_, _⟩ ↦ rfl
    rw [hf, exteriorPower.map_comp]
    refine LinearMap.ext fun a ↦ Subtype.ext ?_
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, Submodule.coe_smul,
      exteriorPower.coe_map, coe_koszulDifferential_apply, map_smul]
  have hr := congrArg (LinearMap.rTensor N) hlin
  rw [LinearMap.rTensor_comp N
      (exteriorPower.map p (LinearMap.fst R M R) ∘ₗ koszulDifferential (LinearMap.snd R M R) p)
      (exteriorPower.map (p + 1) (f.prodMap (LinearMap.toSpanSingleton R R c))),
    LinearMap.rTensor_smul,
    LinearMap.rTensor_comp N (exteriorPower.map p f)
      (exteriorPower.map p (LinearMap.fst R M R) ∘ₗ
        koszulDifferential (LinearMap.snd R M R) p)] at hr
  exact LinearMap.congr_fun hr z

private theorem prodMap_coprodInl {M : Type u} [AddCommGroup M] [Module R M] (N : Type v)
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] M) (c : R) (p : ℕ) (u : ⋀[R]^p M ⊗[R] N) :
    LinearMap.rTensor N (exteriorPower.map p (f.prodMap (LinearMap.toSpanSingleton R R c)))
        (coprodInl N p u) =
      coprodInl N p (LinearMap.rTensor N (exteriorPower.map p f) u) := by
  have hlin : exteriorPower.map p (f.prodMap (LinearMap.toSpanSingleton R R c)) ∘ₗ
        exteriorPower.map p (LinearMap.inl R M R) =
      exteriorPower.map p (LinearMap.inl R M R) ∘ₗ exteriorPower.map p f := by
    rw [← exteriorPower.map_comp, ← exteriorPower.map_comp]
    congr 1
    exact LinearMap.ext fun _ ↦ by simp
  have hr := congrArg (LinearMap.rTensor N) hlin
  rw [LinearMap.rTensor_comp, LinearMap.rTensor_comp] at hr
  exact LinearMap.congr_fun hr u

private def finSuccSplitEquiv (k : ℕ) : (Fin (k + 1) → R) ≃ₗ[R] (Fin k → R) × R where
  toFun v := (fun j ↦ v j.castSucc, v (Fin.last k))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p := Fin.snoc p.1 p.2
  left_inv v := funext fun i ↦ Fin.lastCases (by simp) (fun j ↦ by simp) i
  right_inv p := by ext j <;> simp

private theorem finSuccSplitEquiv_comp_linearCombination {k : ℕ} (x : Fin (k + 1) → R) (n : ℕ) :
    ((Fintype.linearCombination R (powSeq (Fin.init x) n)).coprod
        (LinearMap.toSpanSingleton R R (x (Fin.last k) ^ n))) ∘ₗ (finSuccSplitEquiv (R := R) k) =
      Fintype.linearCombination R (powSeq x n) := by
  ext v
  simp [finSuccSplitEquiv, Fintype.linearCombination_apply, Fin.sum_univ_castSucc, Fin.init,
    mul_comm]

private theorem finSuccSplitEquiv_comp_powTransition {k : ℕ} (x : Fin (k + 1) → R) {n m : ℕ}
    (h : n ≤ m) :
    ((powTransitionLinearMap (Fin.init x) h).prodMap
        (LinearMap.toSpanSingleton R R (x (Fin.last k) ^ (m - n)))) ∘ₗ
        (finSuccSplitEquiv (R := R) k).toLinearMap =
      (finSuccSplitEquiv (R := R) k).toLinearMap ∘ₗ powTransitionLinearMap x h := by
  refine LinearMap.ext fun v ↦ Prod.ext (funext fun j ↦ ?_) ?_
  · simp [finSuccSplitEquiv, Fin.init]
  · simp [finSuccSplitEquiv, mul_comm]

private theorem exists_smul_pow_stabilize_of_isNoetherian {M : Type v} [AddCommGroup M]
    [Module R M] [IsNoetherian R M] (N : Submodule R M) (y : R) :
    ∃ t : ℕ, ∀ r : ℕ, ∀ a : M, y ^ (t + r) • a ∈ N → y ^ t • a ∈ N := by
  let K : ℕ →o Submodule R M :=
    { toFun := fun r ↦ N.comap (LinearMap.lsmul R M (y ^ r))
      monotone' := fun r₁ r₂ hr a ha ↦ by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr
        change y ^ (r₁ + d) • a ∈ N
        rw [pow_add, mul_comm, mul_smul]
        exact N.smul_mem (y ^ d) ha }
  obtain ⟨t, ht⟩ := monotone_stabilizes_iff_noetherian.mpr ‹IsNoetherian R M› K
  exact ⟨t, fun r a ha ↦ by
    have hmem : a ∈ K (t + r) := ha
    rwa [← ht (t + r) (Nat.le_add_right t r)] at hmem⟩

private theorem isWeaklyProRegularOn_succ_step_zero {k : ℕ} {M : Type v} [AddCommGroup M]
    [Module R M] [IsNoetherian R M] (x' : Fin k → R) (y : R) (p₀ : ℕ) :
    ∃ (m : ℕ) (hp₀m : p₀ ≤ m),
      ∀ z : ⋀[R]^1 ((Fin k → R) × R) ⊗[R] M,
        koszulModuleDifferential
          ((Fintype.linearCombination R (powSeq x' m)).coprod
            (LinearMap.toSpanSingleton R R (y ^ m))) M 0 z = 0 →
        coprodProj₂ M 0
          (LinearMap.rTensor M
            (exteriorPower.map 1
              ((powTransitionLinearMap x' hp₀m).prodMap
                (LinearMap.toSpanSingleton R R (y ^ (m - p₀))))) z) ∈
          LinearMap.range
            (koszulModuleDifferential (Fintype.linearCombination R (powSeq x' p₀)) M 0) := by
  let φ : ℕ → Module.Dual R (Fin k → R) := fun r ↦ Fintype.linearCombination R (powSeq x' r)
  let e₀ : ⋀[R]^0 (Fin k → R) ⊗[R] M ≃ₗ[R] M :=
    (TensorProduct.congr (exteriorPower.zeroEquiv R (Fin k → R)) (LinearEquiv.refl R M)).trans
      (TensorProduct.lid R M)
  have he₀_range (r : ℕ) :
      (LinearMap.range (koszulModuleDifferential (φ r) M 0)).map e₀.toLinearMap =
        Ideal.span (Set.range (powSeq x' r)) • (⊤ : Submodule R M) := by
    have h1 := PaperLib.map_range_koszulModuleDifferential_zero (φ r) M
    rwa [Fintype.range_linearCombination R (powSeq x' r)] at h1
  obtain ⟨t, ht⟩ := exists_smul_pow_stabilize_of_isNoetherian
    (Ideal.span (Set.range (powSeq x' p₀)) • (⊤ : Submodule R M)) y
  refine ⟨p₀ + t, Nat.le_add_right p₀ t, fun z hz ↦ ?_⟩
  rw [coprodProj₂_prodMap]
  have hproj1 := coprodProj₁_diff (φ (p₀ + t)) (y ^ (p₀ + t)) M 0 z
  rw [hz, map_zero] at hproj1
  have hym : y ^ (p₀ + t) • coprodProj₂ M 0 z ∈
      LinearMap.range (koszulModuleDifferential (φ (p₀ + t)) M 0) :=
    ⟨-coprodProj₁ M (0 + 1) z, by
      rw [map_neg (koszulModuleDifferential (φ (p₀ + t)) M 0), neg_eq_iff_add_eq_zero]
      exact hproj1.symm⟩
  have hmem_m : y ^ (p₀ + t) • e₀ (coprodProj₂ M 0 z) ∈
      Ideal.span (Set.range (powSeq x' (p₀ + t))) • (⊤ : Submodule R M) := by
    rw [← map_smul, ← he₀_range (p₀ + t)]
    exact Submodule.mem_map_of_mem hym
  have hle_span : Ideal.span (Set.range (powSeq x' (p₀ + t))) ≤
      Ideal.span (Set.range (powSeq x' p₀)) := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    simp only [powSeq_apply, pow_add]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨j, powSeq_apply x' p₀ j⟩)
  have hmem_t : y ^ t • e₀ (coprodProj₂ M 0 z) ∈
      Ideal.span (Set.range (powSeq x' p₀)) • (⊤ : Submodule R M) :=
    ht p₀ _ (by rw [add_comm]; exact Submodule.smul_mono hle_span le_rfl hmem_m)
  have hr0 : LinearMap.rTensor M
      (exteriorPower.map 0 (powTransitionLinearMap x' (Nat.le_add_right p₀ t)))
      (coprodProj₂ M 0 z) = coprodProj₂ M 0 z := by
    have h0 : exteriorPower.map 0 (powTransitionLinearMap x' (Nat.le_add_right p₀ t)) =
        LinearMap.id := by
      refine LinearMap.ext fun a ↦ ?_
      obtain ⟨r, rfl⟩ := (exteriorPower.zeroEquiv R (Fin k → R)).symm.surjective a
      rw [exteriorPower.zeroEquiv_symm_apply, map_smul, exteriorPower.map_apply_ιMulti,
        LinearMap.id_apply]
      congr 2
      funext i
      exact i.elim0
    rw [h0, LinearMap.rTensor_id, LinearMap.id_apply]
  rw [hr0, Nat.add_sub_cancel_left]
  rw [← he₀_range p₀] at hmem_t
  obtain ⟨u, hu, hueq⟩ := hmem_t
  rw [← map_smul] at hueq
  rwa [← e₀.injective hueq]

/-- **Noetherian modules are weakly pro-regular**: for any Noetherian `R`-module `M` and any finite
tuple `x : Fin k → R`, the sequence `x` is `M`-weakly pro-regular. -/
theorem isWeaklyProRegularOn_of_isNoetherian {k : ℕ} {M : Type v} [AddCommGroup M] [Module R M]
    [IsNoetherian R M] (x : Fin k → R) :
    IsWeaklyProRegularOn x M := by
  induction k with
  | zero =>
    intro i hi
    rw [ModuleTower.isProZero_iff_exists_transitionOfLE_eq_zero]
    intro n
    refine ⟨n, le_rfl, ?_⟩
    have : Subsingleton ((koszulHomologyTower x M i).obj (op n)) :=
      TauCeti.koszulModuleComplex.subsingleton_homology_fin_of_lt (powSeq x (n + 1)) M hi
    exact Subsingleton.elim _ _
  | succ k ih =>
    let x' : Fin k → R := Fin.init x
    let y : R := x (Fin.last k)
    have hx' : IsWeaklyProRegularOn x' M := ih x'
    intro i hi
    obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
    rw [koszulHomologyTower_isProZero_iff]
    intro n hn
    obtain ⟨p₀, hnp₀, hp₀⟩ :=
      (koszulHomologyTower_isProZero_iff x' M (p + 1)).mp (hx' (p + 1) (Nat.succ_pos p)) n hn
    rw [koszulModuleTransition_def, koszulHomologyMap_eq_zero_iff] at hp₀
    let φ : ℕ → Module.Dual R (Fin k → R) := fun r ↦ Fintype.linearCombination R (powSeq x' r)
    let ψ : ℕ → Module.Dual R ((Fin k → R) × R) :=
      fun r ↦ (φ r).coprod (LinearMap.toSpanSingleton R R (y ^ r))
    let g : ∀ {a b : ℕ}, a ≤ b → ((Fin k → R) × R) →ₗ[R] ((Fin k → R) × R) :=
      fun {a b} h ↦ (powTransitionLinearMap x' h).prodMap
        (LinearMap.toSpanSingleton R R (y ^ (b - a)))
    have hstep : ∃ (m : ℕ) (hp₀m : p₀ ≤ m),
        ∀ z : ⋀[R]^(p + 1) ((Fin k → R) × R) ⊗[R] M,
          koszulModuleDifferential (ψ m) M p z = 0 →
          coprodProj₂ M p (LinearMap.rTensor M (exteriorPower.map (p + 1) (g hp₀m)) z) ∈
            LinearMap.range (koszulModuleDifferential (φ p₀) M p) := by
      cases p with
      | zero => exact isWeaklyProRegularOn_succ_step_zero x' y p₀
      | succ q =>
        obtain ⟨m, hp₀m, hm⟩ := (koszulHomologyTower_isProZero_iff x' M (q + 1)).mp
          (hx' (q + 1) (Nat.succ_pos q)) p₀ (le_trans hn hnp₀)
        rw [koszulModuleTransition_def, koszulHomologyMap_eq_zero_iff] at hm
        refine ⟨m, hp₀m, fun z hz ↦ ?_⟩
        rw [coprodProj₂_prodMap]
        have hcyc : koszulModuleDifferential (φ m) M q (coprodProj₂ M (q + 1) z) = 0 := by
          have h2 := coprodProj₂_diff (φ m) (y ^ m) M q z
          rw [hz, map_zero] at h2
          exact (neg_eq_zero
            (a := koszulModuleDifferential (φ m) M q (coprodProj₂ M (q + 1) z))).mp h2.symm
        exact Submodule.smul_mem _ _ (hm _ hcyc)
    obtain ⟨m, hp₀m, hstep⟩ := hstep
    refine ⟨m, hnp₀.trans hp₀m, ?_⟩
    rw [koszulModuleTransition_def, koszulHomologyMap_eq_zero_iff]
    intro z hz
    let e := finSuccSplitEquiv (R := R) k
    have he_n : ψ n ∘ₗ e.toLinearMap = Fintype.linearCombination R (powSeq x n) :=
      finSuccSplitEquiv_comp_linearCombination x n
    have he_m : ψ m ∘ₗ e.toLinearMap = Fintype.linearCombination R (powSeq x m) :=
      finSuccSplitEquiv_comp_linearCombination x m
    let z' : ⋀[R]^(p + 1) ((Fin k → R) × R) ⊗[R] M :=
      LinearMap.rTensor M (exteriorPower.map (p + 1) e.toLinearMap) z
    have hz' : koszulModuleDifferential (ψ m) M p z' = 0 := by
      simp only [z', koszulModuleDifferential_map_left, he_m, hz, map_zero]
    let w : ⋀[R]^(p + 1) ((Fin k → R) × R) ⊗[R] M :=
      LinearMap.rTensor M (exteriorPower.map (p + 1) (g hp₀m)) z'
    have hψ_comp : ∀ {a b : ℕ} (hab : a ≤ b), ψ a ∘ₗ g hab = ψ b := fun {a b} hab ↦
      LinearMap.ext fun ⟨v, r⟩ ↦ by
        simp only [LinearMap.comp_apply, LinearMap.coprod_apply, LinearMap.prodMap_apply,
          LinearMap.toSpanSingleton_apply, smul_eq_mul, ψ, φ, g]
        congr 1
        · exact LinearMap.congr_fun (linearCombination_powSeq_comp_powTransition x' hab) v
        · calc
            r * y ^ (b - a) * y ^ a = r * (y ^ (b - a) * y ^ a) := by ring
            _ = r * y ^ b := by rw [← pow_add, Nat.sub_add_cancel hab]
    have hw_cyc : koszulModuleDifferential (ψ p₀) M p w = 0 := by
      simp only [w, koszulModuleDifferential_map_left, hψ_comp hp₀m, hz', map_zero]
    obtain ⟨c, hc⟩ := hstep z' hz'
    let u : ⋀[R]^(p + 1) (Fin k → R) ⊗[R] M := coprodProj₁ M (p + 1) w + y ^ p₀ • c
    have hu_cyc : koszulModuleDifferential (φ p₀) M p u = 0 := by
      rw [map_add, map_smul, hc, ← coprodProj₁_diff (φ p₀) (y ^ p₀) M p w, hw_cyc, map_zero]
    obtain ⟨v, hv⟩ := hp₀ u hu_cyc
    have hw_eq : w + koszulModuleDifferential (ψ p₀) M (p + 1) (coprodWedgeInr M (p + 1) c) =
        coprodInl M (p + 1) u := by
      rw [diff_coprodWedgeInr, hc, map_add, map_smul]
      conv_lhs => rw [← coprod_decomp M p w]
      abel
    let Tnp₀ := LinearMap.rTensor M (exteriorPower.map (p + 1) (g hnp₀))
    let Tnp₀_hi := LinearMap.rTensor M (exteriorPower.map (p + 2) (g hnp₀))
    have hT_comp : LinearMap.rTensor M (exteriorPower.map (p + 1) (g (hnp₀.trans hp₀m))) z' =
        Tnp₀ w := by
      have hgcomp : g hnp₀ ∘ₗ g hp₀m = g (hnp₀.trans hp₀m) :=
        LinearMap.ext fun ⟨a, r⟩ ↦ Prod.ext
          (LinearMap.congr_fun (powTransitionLinearMap_comp x' hnp₀ hp₀m) a) (by
            simp only [LinearMap.comp_apply, LinearMap.prodMap_apply,
              LinearMap.toSpanSingleton_apply, smul_eq_mul, g]
            have hsub : p₀ - n + (m - p₀) = m - n := by omega
            calc
              r * y ^ (m - p₀) * y ^ (p₀ - n) = r * (y ^ (p₀ - n) * y ^ (m - p₀)) := by ring
              _ = r * y ^ (m - n) := by rw [← pow_add, hsub])
      simp only [Tnp₀, w, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp,
        ← exteriorPower.map_comp, hgcomp]
    let pre : ⋀[R]^(p + 2) ((Fin k → R) × R) ⊗[R] M :=
      coprodInl M (p + 2) v - Tnp₀_hi (coprodWedgeInr M (p + 1) c)
    have hT_bd : Tnp₀ w = koszulModuleDifferential (ψ n) M (p + 1) pre := by
      have h1 : Tnp₀ w + Tnp₀ (koszulModuleDifferential (ψ p₀) M (p + 1)
          (coprodWedgeInr M (p + 1) c)) = Tnp₀ (coprodInl M (p + 1) u) := by
        rw [← map_add, hw_eq]
      have h2 : koszulModuleDifferential (ψ n) M (p + 1) (Tnp₀_hi (coprodWedgeInr M (p + 1) c)) =
          Tnp₀ (koszulModuleDifferential (ψ p₀) M (p + 1) (coprodWedgeInr M (p + 1) c)) := by
        simp only [Tnp₀, Tnp₀_hi, koszulModuleDifferential_map_left, hψ_comp hnp₀]
      have h3 : Tnp₀ (coprodInl M (p + 1) u) =
          koszulModuleDifferential (ψ n) M (p + 1) (coprodInl M (p + 2) v) := by
        rw [prodMap_coprodInl, ← hv, diff_coprodInl]
      dsimp only [pre]
      rw [map_sub, h2]
      exact eq_sub_of_add_eq (h1.trans h3)
    have hcomm : LinearMap.rTensor M (exteriorPower.map (p + 1) (g (hnp₀.trans hp₀m))) z' =
        LinearMap.rTensor M (exteriorPower.map (p + 1) e.toLinearMap)
          (LinearMap.rTensor M (exteriorPower.map (p + 1) (powTransitionLinearMap x
            (hnp₀.trans hp₀m))) z) := by
      simp only [z', ← LinearMap.comp_apply, ← LinearMap.rTensor_comp, ← exteriorPower.map_comp]
      rw [finSuccSplitEquiv_comp_powTransition x (hnp₀.trans hp₀m)]
    have he_inv : Fintype.linearCombination R (powSeq x n) ∘ₗ e.symm.toLinearMap = ψ n := by
      rw [← he_n, LinearMap.comp_assoc, e.comp_symm, LinearMap.comp_id]
    refine ⟨LinearMap.rTensor M (exteriorPower.map (p + 2) e.symm.toLinearMap) pre, ?_⟩
    rw [koszulModuleDifferential_map_left, he_inv, ← hT_bd, ← hT_comp, hcomm]
    simp only [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, ← exteriorPower.map_comp,
      ← LinearMap.comp_assoc, e.symm_comp, LinearMap.id_comp]

/-- Over a Noetherian ring `R`, every finite sequence `x : Fin k → R` is weakly pro-regular. -/
theorem isWeaklyProRegular_of_isNoetherianRing [IsNoetherianRing R] {k : ℕ} (x : Fin k → R) :
    IsWeaklyProRegular x :=
  isWeaklyProRegularOn_of_isNoetherian x

/-- Over a Noetherian ring `R`, every finite sequence `x : Fin k → R` is weakly secant. -/
theorem isWeaklySecant_of_isNoetherianRing [IsNoetherianRing R] {k : ℕ} (x : Fin k → R) :
    IsWeaklySecant x :=
  (isWeaklyProRegular_of_isNoetherianRing x).isWeaklySecant

end NoetherianWeaklyProRegular

end Papers.arxiv_2406_18185
