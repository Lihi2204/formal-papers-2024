module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reid Barton, "A short proof of the
   Frobenius property for generic fibrations", arXiv:2402.04227,
   https://arxiv.org/abs/2402.04227, DOI: https://doi.org/10.1017/S0960129525000106. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.ModelCategory.Proper.Basic
public import PaperLib.CategoryTheory.HigherToposAlgebra.ModelEquivalence.KanQuillen
public import PaperLib.CategoryTheory.Closed.LocallyCartesianClosed.Presheaf
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
public import Mathlib.AlgebraicTopology.SimplicialSet.Horn
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
public import Mathlib.CategoryTheory.Monoidal.PushoutProduct
public import Mathlib.CategoryTheory.SingleObj
public import Papers.arxiv_2402_04227.Frobenius
public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Factorization
public import TauCeti.AlgebraicTopology.SimplicialSet.WeakEquivalence

import PaperLib.CategoryTheory.HigherToposAlgebra.MinimalFibration
import PaperLib.CategoryTheory.HigherToposAlgebra.ModelEquivalence.KanColimits
import TauCeti.AlgebraicTopology.SimplicialSet.RealizationPiZero
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.AlgebraicTopology.SimplicialSet.Nonempty
import Mathlib.CategoryTheory.LiftingProperties.PushoutProduct
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Limits.Types.Pushouts
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.PushoutProduct
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Groupoid

/-!
# Generic Fibrations, Right Properness, and Frobenius in Simplicial Sets

Formalization of the simplicial-set instantiation, right properness of
the Kan-Quillen model structure, the Frobenius property for Kan fibrations, the counterexample for
`0`-biased (left) fibrations, and a joint non-vacuity witness from Reid Barton, *"A short proof of
the Frobenius property for generic fibrations"* (`arXiv:2402.04227`).

## Main declarations

- `Papers.arxiv_2402_04227.instPullbackPreservesFiniteColimitsSSet`,
  `Papers.arxiv_2402_04227.instInitialMorphismsInMonomorphismsSSet`: verification of standing
  hypotheses `(H1)`-`(H3)` for `(SSet.{u}, MorphismProperty.monomorphisms SSet.{u})`.
- `Papers.arxiv_2402_04227.ptEndpoint`, `Papers.arxiv_2402_04227.openPrismIncl`,
  `Papers.arxiv_2402_04227.openPrisms`,
  `Papers.arxiv_2402_04227.openPrisms_rlp_eq_fibrations`,
  `Papers.arxiv_2402_04227.anodyneExtensions_gtcMap_of_mono`,
  `Papers.arxiv_2402_04227.genericFibrations_sset_eq_fibrations`,
  `Papers.arxiv_2402_04227.isGenericFibration_sset_iff_fibration`,
  `Papers.arxiv_2402_04227.genericTrivialCofibrations_sset_eq_trivialCofibrations`: open prism
  inclusions generate Kan fibrations, all generating trivial cofibrations are anodyne, and generic
  fibrations in `(SSet.{u}, monomorphisms, Δ[1])` coincide with Kan fibrations.
- `Papers.arxiv_2402_04227.sset_trivialCofibration_pullback_of_fibration`,
  `Papers.arxiv_2402_04227.sset_isRightProper`,
  `Papers.arxiv_2402_04227.sset_frobenius_property`,
  `Papers.arxiv_2402_04227.sset_frobenius_property_rightAdjoint`: right properness and the
  Frobenius property for Kan fibrations in `SSet.{u}`.
- `Papers.arxiv_2402_04227.biasedFibrations_sset_ptZero_eq_leftFibrations`,
  `Papers.arxiv_2402_04227.biasedTrivialCofibrations_sset_ptZero_eq_leftAnodyneExtensions`,
  `Papers.arxiv_2402_04227.biased_frobenius_counterexample`: `ptEndpoint 0`-biased fibrations
  are Joyal's left fibrations (`0`-biased trivial cofibrations are left anodyne extensions), and
  fail the Frobenius property.
- `Papers.arxiv_2402_04227.sset_joint_frobenius_witness`: joint non-vacuity witness on
  `nerve (SingleObj (Multiplicative (ULift.{u} ℤ)))`.

## Source correspondence

Formalizes `frob.tex` lines 337-403 and
743-801 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_04227

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open PaperLib.CategoryTheory
open Simplicial
open scoped SSet.modelCategoryQuillen Simplicial MonoidalCategory Papers.arxiv_2402_04227

universe u

section StandingHypothesesSSet

/-- Simplicial sets satisfy standing hypothesis `(H1)`: pullback functors between slice categories
preserve finite colimits. -/
scoped instance instPullbackPreservesFiniteColimitsSSet :
    PullbackPreservesFiniteColimits SSet.{u} where
  preservesFiniteColimits_pullback _ _ f := PaperLib.SSet.preservesFiniteColimits_pullback f

private lemma isEmpty_of_isInitial_sSet {X : SSet.{u}} (hX : IsInitial X)
    (d : SimplexCategoryᵒᵖ) :
    IsEmpty (X.obj d) :=
  ⟨fun x ↦ ((hX.to ((Functor.const SimplexCategoryᵒᵖ).obj PEmpty.{u + 1})).app d x).elim⟩

/-- Simplicial sets with monomorphisms as cofibrations satisfy standing hypothesis `(H3)`: every
morphism out of an initial object is a monomorphism. -/
scoped instance instInitialMorphismsInMonomorphismsSSet :
    InitialMorphismsIn (MorphismProperty.monomorphisms SSet.{u}) where
  mem_of_isInitial X _ hX f := by
    rw [MorphismProperty.monomorphisms.iff, NatTrans.mono_iff_mono_app]
    intro d
    have hE : IsEmpty (X.obj d) := isEmpty_of_isInitial_sSet hX d
    rw [mono_iff_injective]
    intro x
    exact hE.elim x

end StandingHypothesesSSet

section OpenPrismsAndKanFibrations

/-- The endpoint inclusion `ε : Δ[0] ⟶ Δ[1]` for `ε ∈ Fin 2`. -/
noncomputable def ptEndpoint (ε : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1] :=
  SSet.const (SSet.stdSimplex.obj₀Equiv.symm ε)

/-- Definitional formula for `ptEndpoint`. -/
theorem ptEndpoint_def (ε : Fin 2) :
    ptEndpoint.{u} ε = SSet.const (SSet.stdSimplex.obj₀Equiv.symm ε) := by
  rfl

/-- Evaluating `ptEndpoint ε` on any `d`-simplex yields constant value `ε`. -/
@[simp]
lemma ptEndpoint_app_apply (ε : Fin 2) {d : ℕ} (x : (Δ[0] : SSet.{u}) _⦋d⦌)
    (j : Fin (d + 1)) :
    ((ptEndpoint.{u} ε).app (Opposite.op ⦋d⦌) x) j = ε := by
  rw [ptEndpoint_def]
  rfl

/-- The open prism inclusion `j_{n, ε} : Δ[n] ⨿_{∂Δ[n]} (∂Δ[n] ⨯ Δ[1]) ⟶ Δ[n] ⨯ Δ[1]`
expressed as the generating trivial cofibration `gtcMap ∂Δ[n].ι (const ε)`. -/
noncomputable def openPrismIncl (n : ℕ) (ε : Fin 2) :
    pushout (∂Δ[n].ι : (∂Δ[n] : SSet.{u}) ⟶ Δ[n])
      (prod.lift (𝟙 (∂Δ[n] : SSet.{u}))
        (∂Δ[n].ι ≫ SSet.stdSimplex.isTerminalObj₀.from Δ[n] ≫ ptEndpoint ε)) ⟶
      (Δ[n] : SSet.{u}) ⨯ Δ[1] :=
  gtcMap (∂Δ[n].ι : (∂Δ[n] : SSet.{u}) ⟶ Δ[n])
    (SSet.stdSimplex.isTerminalObj₀.from Δ[n] ≫ ptEndpoint ε)

/-- Definitional formula for `openPrismIncl`. -/
theorem openPrismIncl_def (n : ℕ) (ε : Fin 2) :
    openPrismIncl.{u} n ε =
      gtcMap (∂Δ[n].ι : (∂Δ[n] : SSet.{u}) ⟶ Δ[n])
        (SSet.stdSimplex.isTerminalObj₀.from Δ[n] ≫ ptEndpoint ε) := by
  rfl

/-- The class of open prism inclusions `{openPrismIncl n ε | n : ℕ, ε : Fin 2}` in `SSet.{u}`. -/
inductive openPrisms : MorphismProperty SSet.{u} where
  /-- Every `openPrismIncl n ε` is an open prism inclusion. -/
  | mk (n : ℕ) (ε : Fin 2) : openPrisms (openPrismIncl n ε)

/-- Every open prism inclusion is a generating trivial cofibration for
`(monomorphisms SSet.{u}, Δ[1])`. -/
theorem openPrisms_le_generatingTrivialCofibrations :
    openPrisms.{u} ≤
      generatingTrivialCofibrations (MorphismProperty.monomorphisms SSet.{u}) Δ[1] := by
  intro A B u hu
  cases hu with
  | mk n ε =>
    rw [openPrismIncl_def]
    exact generatingTrivialCofibrations.mk _ (MorphismProperty.monomorphisms.infer_property _) _

/-- Each open prism inclusion `openPrismIncl n ε` is arrow-isomorphic to the pushout-product
`∂Δ[n].ι □ ptEndpoint ε`. -/
noncomputable def openPrismIsoPushoutProduct (n : ℕ) (ε : Fin 2) :
    Arrow.mk (openPrismIncl.{u} n ε) ≅ Arrow.mk ∂Δ[n].ι □ Arrow.mk (ptEndpoint ε) :=
  (biasedPushoutProductIsoGtcMap SSet.stdSimplex.isTerminalObj₀ ∂Δ[n].ι (ptEndpoint ε)).symm.trans
    (biasedPushoutProductIsoPushoutProduct ∂Δ[n].ι (ptEndpoint ε))

/-- Each endpoint inclusion `ptEndpoint ε : Δ[0] ⟶ Δ[1]` is an anodyne extension. -/
theorem anodyneExtensions_ptEndpoint (ε : Fin 2) :
    SSet.anodyneExtensions.{u} (ptEndpoint ε) := by
  rw [ptEndpoint_def, ← SSet.hornOneIsoStdSimplexZero_inv_ι ε]
  exact SSet.anodyneExtensions.comp_mem _ _
    (SSet.anodyneExtensions.of_isIso _) (SSet.anodyneExtensions.horn_ι (n := 1) ε)

/-- Every open prism inclusion is an anodyne extension. -/
theorem openPrisms_le_anodyneExtensions :
    openPrisms.{u} ≤ SSet.anodyneExtensions.{u} := by
  intro A B u hu
  cases hu with
  | mk n ε =>
    let sq := Functor.PushoutObjObj.ofHasPushout (MonoidalCategory.curriedTensor SSet.{u})
      ∂Δ[n].ι (ptEndpoint.{u} ε)
    have hsq : SSet.anodyneExtensions.{u} sq.ι :=
      SSet.anodyneExtensions_pushoutObjObjι sq (anodyneExtensions_ptEndpoint ε)
    exact (SSet.anodyneExtensions.arrow_mk_iso_iff (openPrismIsoPushoutProduct n ε)).mpr hsq

private noncomputable def hornRetractProdMapZero {m : ℕ} (k : Fin (m + 2)) :
    (Δ[m + 1] : SSet.{u}) ⨯ Δ[1] ⟶ Δ[m + 1] where
  app d := ↾fun p ↦
    let p1 : (Δ[m + 1] : SSet.{u}).obj d :=
      (prod.fst : (Δ[m + 1] : SSet.{u}) ⨯ Δ[1] ⟶ Δ[m + 1]).app d p
    let p2 : (Δ[1] : SSet.{u}).obj d :=
      (prod.snd : (Δ[m + 1] : SSet.{u}) ⨯ Δ[1] ⟶ Δ[1]).app d p
    SSet.stdSimplex.objMk
      ⟨fun j ↦ if SSet.stdSimplex.asOrderHom p2 j = 0 then
          min (SSet.stdSimplex.asOrderHom p1 j) k
        else SSet.stdSimplex.asOrderHom p1 j,
        fun j₁ j₂ hj ↦ by
          dsimp only
          have h1 : SSet.stdSimplex.asOrderHom p1 j₁ ≤ SSet.stdSimplex.asOrderHom p1 j₂ :=
            (SSet.stdSimplex.asOrderHom p1).monotone hj
          have h2 : SSet.stdSimplex.asOrderHom p2 j₁ ≤ SSet.stdSimplex.asOrderHom p2 j₂ :=
            (SSet.stdSimplex.asOrderHom p2).monotone hj
          split_ifs with ha hb hb
          · exact min_le_min h1 le_rfl
          · exact (min_le_left _ _).trans h1
          · exact absurd (Fin.le_zero_iff.mp (hb ▸ h2)) ha
          · exact h1⟩
  naturality d d' φ := by
    induction d using Opposite.rec with | op d =>
    induction d using SimplexCategory.rec with | _ d =>
    induction d' using Opposite.rec with | op d' =>
    induction d' using SimplexCategory.rec with | _ d' =>
    apply ConcreteCategory.hom_ext
    intro p
    apply SSet.stdSimplex.ext
    intro j
    have h1 : ((prod.fst : (Δ[m + 1] : SSet.{u}) ⨯ Δ[1] ⟶ Δ[m + 1]).app (Opposite.op ⦋d'⦌)
        (((Δ[m + 1] : SSet.{u}) ⨯ Δ[1]).map φ p)) =
        (Δ[m + 1] : SSet.{u}).map φ
          ((prod.fst : (Δ[m + 1] : SSet.{u}) ⨯ Δ[1] ⟶ Δ[m + 1]).app (Opposite.op ⦋d⦌) p) :=
      ConcreteCategory.congr_hom
        ((prod.fst : (Δ[m + 1] : SSet.{u}) ⨯ Δ[1] ⟶ Δ[m + 1]).naturality φ) p
    have h2 : ((prod.snd : (Δ[m + 1] : SSet.{u}) ⨯ Δ[1] ⟶ Δ[1]).app (Opposite.op ⦋d'⦌)
        (((Δ[m + 1] : SSet.{u}) ⨯ Δ[1]).map φ p)) =
        (Δ[1] : SSet.{u}).map φ
          ((prod.snd : (Δ[m + 1] : SSet.{u}) ⨯ Δ[1] ⟶ Δ[1]).app (Opposite.op ⦋d⦌) p) :=
      ConcreteCategory.congr_hom
        ((prod.snd : (Δ[m + 1] : SSet.{u}) ⨯ Δ[1] ⟶ Δ[1]).naturality φ) p
    rw [types_comp_apply, types_comp_apply, TypeCat.ofHom_apply, TypeCat.ofHom_apply,
      SSet.stdSimplex.objMk_apply]
    dsimp only
    rw [h1, h2]
    rfl

private lemma hornRetractProdMapZero_app_apply {m d : ℕ} (k : Fin (m + 2))
    (p : ((Δ[m + 1] : SSet.{u}) ⨯ Δ[1]) _⦋d⦌) (j : Fin (d + 1)) :
    ((hornRetractProdMapZero.{u} k).app (Opposite.op ⦋d⦌) p) j =
      if ((prod.snd : (Δ[m + 1] : SSet.{u}) ⨯ Δ[1] ⟶ Δ[1]).app (Opposite.op ⦋d⦌) p) j = 0 then
        min (((prod.fst : (Δ[m + 1] : SSet.{u}) ⨯ Δ[1] ⟶ Δ[m + 1]).app (Opposite.op ⦋d⦌) p) j)
          k
      else
        ((prod.fst : (Δ[m + 1] : SSet.{u}) ⨯ Δ[1] ⟶ Δ[m + 1]).app (Opposite.op ⦋d⦌) p) j :=
  rfl

private noncomputable def hornRetractProdMapOne {m : ℕ} (k : Fin (m + 2)) :
    (Δ[m + 1] : SSet.{u}) ⨯ Δ[1] ⟶ Δ[m + 1] where
  app d := ↾fun p ↦
    let p1 : (Δ[m + 1] : SSet.{u}).obj d :=
      (prod.fst : (Δ[m + 1] : SSet.{u}) ⨯ Δ[1] ⟶ Δ[m + 1]).app d p
    let p2 : (Δ[1] : SSet.{u}).obj d :=
      (prod.snd : (Δ[m + 1] : SSet.{u}) ⨯ Δ[1] ⟶ Δ[1]).app d p
    SSet.stdSimplex.objMk
      ⟨fun j ↦ if SSet.stdSimplex.asOrderHom p2 j = 1 then
          max (SSet.stdSimplex.asOrderHom p1 j) k
        else SSet.stdSimplex.asOrderHom p1 j,
        fun j₁ j₂ hj ↦ by
          dsimp only
          have h1 : SSet.stdSimplex.asOrderHom p1 j₁ ≤ SSet.stdSimplex.asOrderHom p1 j₂ :=
            (SSet.stdSimplex.asOrderHom p1).monotone hj
          have h2 : SSet.stdSimplex.asOrderHom p2 j₁ ≤ SSet.stdSimplex.asOrderHom p2 j₂ :=
            (SSet.stdSimplex.asOrderHom p2).monotone hj
          split_ifs with ha hb hb
          · exact max_le_max h1 le_rfl
          · exfalso
            have hle : (1 : Fin 2) ≤ SSet.stdSimplex.asOrderHom p2 j₂ := ha ▸ h2
            exact hb (le_antisymm (Fin.le_last _) hle)
          · exact h1.trans (le_max_left _ _)
          · exact h1⟩
  naturality d d' φ := by
    induction d using Opposite.rec with | op d =>
    induction d using SimplexCategory.rec with | _ d =>
    induction d' using Opposite.rec with | op d' =>
    induction d' using SimplexCategory.rec with | _ d' =>
    apply ConcreteCategory.hom_ext
    intro p
    apply SSet.stdSimplex.ext
    intro j
    have h1 : ((prod.fst : (Δ[m + 1] : SSet.{u}) ⨯ Δ[1] ⟶ Δ[m + 1]).app (Opposite.op ⦋d'⦌)
        (((Δ[m + 1] : SSet.{u}) ⨯ Δ[1]).map φ p)) =
        (Δ[m + 1] : SSet.{u}).map φ
          ((prod.fst : (Δ[m + 1] : SSet.{u}) ⨯ Δ[1] ⟶ Δ[m + 1]).app (Opposite.op ⦋d⦌) p) :=
      ConcreteCategory.congr_hom
        ((prod.fst : (Δ[m + 1] : SSet.{u}) ⨯ Δ[1] ⟶ Δ[m + 1]).naturality φ) p
    have h2 : ((prod.snd : (Δ[m + 1] : SSet.{u}) ⨯ Δ[1] ⟶ Δ[1]).app (Opposite.op ⦋d'⦌)
        (((Δ[m + 1] : SSet.{u}) ⨯ Δ[1]).map φ p)) =
        (Δ[1] : SSet.{u}).map φ
          ((prod.snd : (Δ[m + 1] : SSet.{u}) ⨯ Δ[1] ⟶ Δ[1]).app (Opposite.op ⦋d⦌) p) :=
      ConcreteCategory.congr_hom
        ((prod.snd : (Δ[m + 1] : SSet.{u}) ⨯ Δ[1] ⟶ Δ[1]).naturality φ) p
    rw [types_comp_apply, types_comp_apply, TypeCat.ofHom_apply, TypeCat.ofHom_apply,
      SSet.stdSimplex.objMk_apply]
    dsimp only
    rw [h1, h2]
    rfl

private lemma hornRetractProdMapOne_app_apply {m d : ℕ} (k : Fin (m + 2))
    (p : ((Δ[m + 1] : SSet.{u}) ⨯ Δ[1]) _⦋d⦌) (j : Fin (d + 1)) :
    ((hornRetractProdMapOne.{u} k).app (Opposite.op ⦋d⦌) p) j =
      if ((prod.snd : (Δ[m + 1] : SSet.{u}) ⨯ Δ[1] ⟶ Δ[1]).app (Opposite.op ⦋d⦌) p) j = 1 then
        max (((prod.fst : (Δ[m + 1] : SSet.{u}) ⨯ Δ[1] ⟶ Δ[m + 1]).app (Opposite.op ⦋d⦌) p) j)
          k
      else
        ((prod.fst : (Δ[m + 1] : SSet.{u}) ⨯ Δ[1] ⟶ Δ[m + 1]).app (Opposite.op ⦋d⦌) p) j :=
  rfl

private lemma lift_ptOne_hornRetractProdMapZero {m : ℕ} (k : Fin (m + 2)) :
    prod.lift (𝟙 (Δ[m + 1] : SSet.{u}))
        (SSet.stdSimplex.isTerminalObj₀.from Δ[m + 1] ≫ ptEndpoint.{u} 1) ≫
      hornRetractProdMapZero.{u} k = 𝟙 Δ[m + 1] := by
  apply NatTrans.ext'
  funext d
  induction d using Opposite.rec with | op d =>
  induction d using SimplexCategory.rec with | _ d =>
  apply ConcreteCategory.hom_ext
  intro x
  apply SSet.stdSimplex.ext
  intro j
  rw [SSet.comp_app, types_comp_apply, hornRetractProdMapZero_app_apply]
  have h1 : ((prod.fst : (Δ[m + 1] : SSet.{u}) ⨯ Δ[1] ⟶ Δ[m + 1]).app (Opposite.op ⦋d⦌)
      ((prod.lift (𝟙 (Δ[m + 1] : SSet.{u}))
        (SSet.stdSimplex.isTerminalObj₀.from Δ[m + 1] ≫ ptEndpoint.{u} 1)).app
        (Opposite.op ⦋d⦌) x)) = x := by
    rw [← types_comp_apply, ← SSet.comp_app, prod.lift_fst]
    rfl
  have h2 : ((prod.snd : (Δ[m + 1] : SSet.{u}) ⨯ Δ[1] ⟶ Δ[1]).app (Opposite.op ⦋d⦌)
      ((prod.lift (𝟙 (Δ[m + 1] : SSet.{u}))
        (SSet.stdSimplex.isTerminalObj₀.from Δ[m + 1] ≫ ptEndpoint.{u} 1)).app
        (Opposite.op ⦋d⦌) x)) j = (1 : Fin 2) := by
    rw [← types_comp_apply, ← SSet.comp_app, prod.lift_snd, SSet.comp_app, types_comp_apply,
      ptEndpoint_app_apply]
  rw [h1, h2]
  simp

private lemma lift_ptZero_hornRetractProdMapOne {m : ℕ} (k : Fin (m + 2)) :
    prod.lift (𝟙 (Δ[m + 1] : SSet.{u}))
        (SSet.stdSimplex.isTerminalObj₀.from Δ[m + 1] ≫ ptEndpoint.{u} 0) ≫
      hornRetractProdMapOne.{u} k = 𝟙 Δ[m + 1] := by
  apply NatTrans.ext'
  funext d
  induction d using Opposite.rec with | op d =>
  induction d using SimplexCategory.rec with | _ d =>
  apply ConcreteCategory.hom_ext
  intro x
  apply SSet.stdSimplex.ext
  intro j
  rw [SSet.comp_app, types_comp_apply, hornRetractProdMapOne_app_apply]
  have h1 : ((prod.fst : (Δ[m + 1] : SSet.{u}) ⨯ Δ[1] ⟶ Δ[m + 1]).app (Opposite.op ⦋d⦌)
      ((prod.lift (𝟙 (Δ[m + 1] : SSet.{u}))
        (SSet.stdSimplex.isTerminalObj₀.from Δ[m + 1] ≫ ptEndpoint.{u} 0)).app
        (Opposite.op ⦋d⦌) x)) = x := by
    rw [← types_comp_apply, ← SSet.comp_app, prod.lift_fst]
    rfl
  have h2 : ((prod.snd : (Δ[m + 1] : SSet.{u}) ⨯ Δ[1] ⟶ Δ[1]).app (Opposite.op ⦋d⦌)
      ((prod.lift (𝟙 (Δ[m + 1] : SSet.{u}))
        (SSet.stdSimplex.isTerminalObj₀.from Δ[m + 1] ≫ ptEndpoint.{u} 0)).app
        (Opposite.op ⦋d⦌) x)) j = (0 : Fin 2) := by
    rw [← types_comp_apply, ← SSet.comp_app, prod.lift_snd, SSet.comp_app, types_comp_apply,
      ptEndpoint_app_apply]
  rw [h1, h2]
  simp

/-- For every `k < Fin.last (m + 1)`, the horn inclusion `Λ[m + 1, k].ι` is a retract of the
pushout-product `Λ[m + 1, k].ι □ ptEndpoint 0`. -/
lemma retractArrow_horn_pushoutProduct_ptZero {m : ℕ} (k : Fin (m + 2))
    (hk : k < Fin.last (m + 1)) :
    Nonempty (RetractArrow Λ[m + 1, k].ι
      (Arrow.mk Λ[m + 1, k].ι □ Arrow.mk (ptEndpoint.{u} 0)).hom) := by
  let ρ := hornRetractProdMapZero.{u} k
  let s₁ : (Δ[m + 1] : SSet.{u}) ⟶ Δ[m + 1] ⨯ Δ[1] :=
    prod.lift (𝟙 (Δ[m + 1] : SSet.{u}))
      (SSet.stdSimplex.isTerminalObj₀.from Δ[m + 1] ≫ ptEndpoint.{u} 1)
  let r_inl : (Δ[m + 1] : SSet.{u}) ⨯ Δ[0] ⟶ Λ[m + 1, k] :=
    SSet.Subcomplex.lift (prod.map (𝟙 (Δ[m + 1] : SSet.{u})) (ptEndpoint.{u} 0) ≫ ρ) (by
      rintro ⟨⟨d⟩⟩ _ ⟨p, rfl⟩
      rw [SSet.mem_horn_iff_notMem_range]
      refine ⟨Fin.last (m + 1), hk.ne', ?_⟩
      rintro ⟨a, ha⟩
      change ((prod.map (𝟙 (Δ[m + 1] : SSet.{u})) (ptEndpoint.{u} 0) ≫ ρ).app
        (Opposite.op ⦋d⦌) p) a = Fin.last (m + 1) at ha
      rw [SSet.comp_app, types_comp_apply, hornRetractProdMapZero_app_apply] at ha
      have hsnd : ((prod.snd : (Δ[m + 1] : SSet.{u}) ⨯ Δ[1] ⟶ Δ[1]).app (Opposite.op ⦋d⦌)
          ((prod.map (𝟙 (Δ[m + 1] : SSet.{u})) (ptEndpoint.{u} 0)).app
            (Opposite.op ⦋d⦌) p)) a = (0 : Fin 2) := by
        rw [← types_comp_apply, ← SSet.comp_app, prod.map_snd, SSet.comp_app, types_comp_apply,
          ptEndpoint_app_apply]
      rw [hsnd, ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl))] at ha
      exact hk.not_ge (ha ▸ min_le_right _ k))
  let r_inr : (Λ[m + 1, k] : SSet.{u}) ⨯ Δ[1] ⟶ Λ[m + 1, k] :=
    SSet.Subcomplex.lift (prod.map Λ[m + 1, k].ι (𝟙 (Δ[1] : SSet.{u})) ≫ ρ) (by
      rintro ⟨⟨d⟩⟩ _ ⟨p, rfl⟩
      let x := (prod.fst : (Λ[m + 1, k] : SSet.{u}) ⨯ Δ[1] ⟶ Λ[m + 1, k]).app
        (Opposite.op ⦋d⦌) p
      have hx := x.2
      rw [SSet.mem_horn_iff_notMem_range] at hx ⊢
      obtain ⟨j₀, hj₀, hnot⟩ := hx
      refine ⟨j₀, hj₀, ?_⟩
      rintro ⟨a, ha⟩
      change ((prod.map Λ[m + 1, k].ι (𝟙 (Δ[1] : SSet.{u})) ≫ ρ).app
        (Opposite.op ⦋d⦌) p) a = j₀ at ha
      rw [SSet.comp_app, types_comp_apply, hornRetractProdMapZero_app_apply] at ha
      have hfst : ((prod.fst : (Δ[m + 1] : SSet.{u}) ⨯ Δ[1] ⟶ Δ[m + 1]).app (Opposite.op ⦋d⦌)
          ((prod.map Λ[m + 1, k].ι (𝟙 (Δ[1] : SSet.{u}))).app (Opposite.op ⦋d⦌) p)) =
          Λ[m + 1, k].ι.app (Opposite.op ⦋d⦌) x := by
        rw [← types_comp_apply, ← SSet.comp_app, prod.map_fst, SSet.comp_app, types_comp_apply]
      rw [hfst] at ha
      split_ifs at ha with ht
      · rcases min_choice
            ((Λ[m + 1, k].ι.app (Opposite.op ⦋d⦌) x : (Δ[m + 1] : SSet.{u}) _⦋d⦌) a) k with
            hmin | hmin
        · exact hnot ⟨a, hmin ▸ ha⟩
        · exact hj₀ (ha.symm.trans hmin)
      · exact hnot ⟨a, ha⟩)
  have hr_comm : prod.map Λ[m + 1, k].ι (𝟙 (Δ[0] : SSet.{u})) ≫ r_inl =
      prod.map (𝟙 (Λ[m + 1, k] : SSet.{u})) (ptEndpoint.{u} 0) ≫ r_inr := by
    rw [← cancel_mono Λ[m + 1, k].ι, Category.assoc, Category.assoc,
      SSet.Subcomplex.lift_ι, SSet.Subcomplex.lift_ι, ← Category.assoc, ← Category.assoc]
    congr 1
    ext <;> simp
  let r_left := pushout.desc r_inl r_inr hr_comm
  have hr_w : r_left ≫ Λ[m + 1, k].ι =
      biasedPushoutProduct Λ[m + 1, k].ι (ptEndpoint.{u} 0) ≫ ρ := by
    apply pushout.hom_ext
    · rw [← Category.assoc, pushout.inl_desc, SSet.Subcomplex.lift_ι,
        ← Category.assoc, inl_biasedPushoutProduct]
    · rw [← Category.assoc, pushout.inr_desc, SSet.Subcomplex.lift_ι,
        ← Category.assoc, inr_biasedPushoutProduct]
  let i_left : (Λ[m + 1, k] : SSet.{u}) ⟶
      pushout (prod.map Λ[m + 1, k].ι (𝟙 (Δ[0] : SSet.{u})))
        (prod.map (𝟙 (Λ[m + 1, k] : SSet.{u})) (ptEndpoint.{u} 0)) :=
    prod.lift (𝟙 (Λ[m + 1, k] : SSet.{u}))
        (SSet.stdSimplex.isTerminalObj₀.from _ ≫ ptEndpoint.{u} 1) ≫
      pushout.inr _ _
  have hi_w : i_left ≫ biasedPushoutProduct Λ[m + 1, k].ι (ptEndpoint.{u} 0) =
      Λ[m + 1, k].ι ≫ s₁ := by
    dsimp [i_left, s₁]
    rw [Category.assoc, inr_biasedPushoutProduct]
    apply prod.hom_ext
    · simp
    · simp only [Category.assoc, prod.lift_snd, prod.map_snd, Category.comp_id]
      rw [← Category.assoc]
      exact congrArg (· ≫ ptEndpoint.{u} 1) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  have hret_left : i_left ≫ r_left = 𝟙 (Λ[m + 1, k] : SSet.{u}) := by
    rw [← cancel_mono Λ[m + 1, k].ι, Category.assoc, hr_w, ← Category.assoc, hi_w,
      Category.assoc, lift_ptOne_hornRetractProdMapZero, Category.comp_id, Category.id_comp]
  have hret_biased : RetractArrow Λ[m + 1, k].ι
      (biasedPushoutProduct Λ[m + 1, k].ι (ptEndpoint.{u} 0)) :=
    { i := Arrow.homMk i_left s₁ hi_w
      r := Arrow.homMk r_left ρ hr_w
      retract := Arrow.hom_ext _ _ hret_left (lift_ptOne_hornRetractProdMapZero k) }
  exact ⟨hret_biased.trans
    (Retract.ofIso (biasedPushoutProductIsoPushoutProduct Λ[m + 1, k].ι (ptEndpoint.{u} 0)))⟩

/-- For every `0 < k`, the horn inclusion `Λ[m + 1, k].ι` is a retract of the pushout-product
`Λ[m + 1, k].ι □ ptEndpoint 1`. -/
lemma retractArrow_horn_pushoutProduct_ptOne {m : ℕ} (k : Fin (m + 2)) (hk : 0 < k) :
    Nonempty (RetractArrow Λ[m + 1, k].ι
      (Arrow.mk Λ[m + 1, k].ι □ Arrow.mk (ptEndpoint.{u} 1)).hom) := by
  let ρ := hornRetractProdMapOne.{u} k
  let s₀ : (Δ[m + 1] : SSet.{u}) ⟶ Δ[m + 1] ⨯ Δ[1] :=
    prod.lift (𝟙 (Δ[m + 1] : SSet.{u}))
      (SSet.stdSimplex.isTerminalObj₀.from Δ[m + 1] ≫ ptEndpoint.{u} 0)
  let r_inl : (Δ[m + 1] : SSet.{u}) ⨯ Δ[0] ⟶ Λ[m + 1, k] :=
    SSet.Subcomplex.lift (prod.map (𝟙 (Δ[m + 1] : SSet.{u})) (ptEndpoint.{u} 1) ≫ ρ) (by
      rintro ⟨⟨d⟩⟩ _ ⟨p, rfl⟩
      rw [SSet.mem_horn_iff_notMem_range]
      refine ⟨0, hk.ne, ?_⟩
      rintro ⟨a, ha⟩
      change ((prod.map (𝟙 (Δ[m + 1] : SSet.{u})) (ptEndpoint.{u} 1) ≫ ρ).app
        (Opposite.op ⦋d⦌) p) a = 0 at ha
      rw [SSet.comp_app, types_comp_apply, hornRetractProdMapOne_app_apply] at ha
      have hsnd : ((prod.snd : (Δ[m + 1] : SSet.{u}) ⨯ Δ[1] ⟶ Δ[1]).app (Opposite.op ⦋d⦌)
          ((prod.map (𝟙 (Δ[m + 1] : SSet.{u})) (ptEndpoint.{u} 1)).app
            (Opposite.op ⦋d⦌) p)) a = (1 : Fin 2) := by
        rw [← types_comp_apply, ← SSet.comp_app, prod.map_snd, SSet.comp_app, types_comp_apply,
          ptEndpoint_app_apply]
      rw [hsnd, ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl))] at ha
      exact hk.not_ge (ha ▸ le_max_right _ k))
  let r_inr : (Λ[m + 1, k] : SSet.{u}) ⨯ Δ[1] ⟶ Λ[m + 1, k] :=
    SSet.Subcomplex.lift (prod.map Λ[m + 1, k].ι (𝟙 (Δ[1] : SSet.{u})) ≫ ρ) (by
      rintro ⟨⟨d⟩⟩ _ ⟨p, rfl⟩
      let x := (prod.fst : (Λ[m + 1, k] : SSet.{u}) ⨯ Δ[1] ⟶ Λ[m + 1, k]).app
        (Opposite.op ⦋d⦌) p
      have hx := x.2
      rw [SSet.mem_horn_iff_notMem_range] at hx ⊢
      obtain ⟨j₀, hj₀, hnot⟩ := hx
      refine ⟨j₀, hj₀, ?_⟩
      rintro ⟨a, ha⟩
      change ((prod.map Λ[m + 1, k].ι (𝟙 (Δ[1] : SSet.{u})) ≫ ρ).app
        (Opposite.op ⦋d⦌) p) a = j₀ at ha
      rw [SSet.comp_app, types_comp_apply, hornRetractProdMapOne_app_apply] at ha
      have hfst : ((prod.fst : (Δ[m + 1] : SSet.{u}) ⨯ Δ[1] ⟶ Δ[m + 1]).app (Opposite.op ⦋d⦌)
          ((prod.map Λ[m + 1, k].ι (𝟙 (Δ[1] : SSet.{u}))).app (Opposite.op ⦋d⦌) p)) =
          Λ[m + 1, k].ι.app (Opposite.op ⦋d⦌) x := by
        rw [← types_comp_apply, ← SSet.comp_app, prod.map_fst, SSet.comp_app, types_comp_apply]
      rw [hfst] at ha
      split_ifs at ha with ht
      · rcases max_choice
            ((Λ[m + 1, k].ι.app (Opposite.op ⦋d⦌) x : (Δ[m + 1] : SSet.{u}) _⦋d⦌) a) k with
            hmax | hmax
        · exact hnot ⟨a, hmax ▸ ha⟩
        · exact hj₀ (ha.symm.trans hmax)
      · exact hnot ⟨a, ha⟩)
  have hr_comm : prod.map Λ[m + 1, k].ι (𝟙 (Δ[0] : SSet.{u})) ≫ r_inl =
      prod.map (𝟙 (Λ[m + 1, k] : SSet.{u})) (ptEndpoint.{u} 1) ≫ r_inr := by
    rw [← cancel_mono Λ[m + 1, k].ι, Category.assoc, Category.assoc,
      SSet.Subcomplex.lift_ι, SSet.Subcomplex.lift_ι, ← Category.assoc, ← Category.assoc]
    congr 1
    ext <;> simp
  let r_left := pushout.desc r_inl r_inr hr_comm
  have hr_w : r_left ≫ Λ[m + 1, k].ι =
      biasedPushoutProduct Λ[m + 1, k].ι (ptEndpoint.{u} 1) ≫ ρ := by
    apply pushout.hom_ext
    · rw [← Category.assoc, pushout.inl_desc, SSet.Subcomplex.lift_ι,
        ← Category.assoc, inl_biasedPushoutProduct]
    · rw [← Category.assoc, pushout.inr_desc, SSet.Subcomplex.lift_ι,
        ← Category.assoc, inr_biasedPushoutProduct]
  let i_left : (Λ[m + 1, k] : SSet.{u}) ⟶
      pushout (prod.map Λ[m + 1, k].ι (𝟙 (Δ[0] : SSet.{u})))
        (prod.map (𝟙 (Λ[m + 1, k] : SSet.{u})) (ptEndpoint.{u} 1)) :=
    prod.lift (𝟙 (Λ[m + 1, k] : SSet.{u}))
        (SSet.stdSimplex.isTerminalObj₀.from _ ≫ ptEndpoint.{u} 0) ≫
      pushout.inr _ _
  have hi_w : i_left ≫ biasedPushoutProduct Λ[m + 1, k].ι (ptEndpoint.{u} 1) =
      Λ[m + 1, k].ι ≫ s₀ := by
    dsimp [i_left, s₀]
    rw [Category.assoc, inr_biasedPushoutProduct]
    apply prod.hom_ext
    · simp
    · simp only [Category.assoc, prod.lift_snd, prod.map_snd, Category.comp_id]
      rw [← Category.assoc]
      exact congrArg (· ≫ ptEndpoint.{u} 0) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  have hret_left : i_left ≫ r_left = 𝟙 (Λ[m + 1, k] : SSet.{u}) := by
    rw [← cancel_mono Λ[m + 1, k].ι, Category.assoc, hr_w, ← Category.assoc, hi_w,
      Category.assoc, lift_ptZero_hornRetractProdMapOne, Category.comp_id, Category.id_comp]
  have hret_biased : RetractArrow Λ[m + 1, k].ι
      (biasedPushoutProduct Λ[m + 1, k].ι (ptEndpoint.{u} 1)) :=
    { i := Arrow.homMk i_left s₀ hi_w
      r := Arrow.homMk r_left ρ hr_w
      retract := Arrow.hom_ext _ _ hret_left (lift_ptZero_hornRetractProdMapOne k) }
  exact ⟨hret_biased.trans
    (Retract.ofIso (biasedPushoutProductIsoPushoutProduct Λ[m + 1, k].ι (ptEndpoint.{u} 1)))⟩

/-- The open prism inclusions generate Kan fibrations: a morphism has the right lifting property
with respect to `openPrisms` iff it is a Kan fibration. -/
theorem openPrisms_rlp_eq_fibrations :
    openPrisms.{u}.rlp = HomotopicalAlgebra.fibrations SSet.{u} := by
  refine le_antisymm ?_ ?_
  · intro E B p hp
    rw [SSet.modelCategoryQuillen.fibrations_eq]
    intro A B' u hu
    simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hu
    obtain ⟨m, ⟨k⟩⟩ := hu
    have hq : ∀ (ε : Fin 2),
        (MorphismProperty.monomorphisms SSet.{u}).rlp
          ((.op (Arrow.mk (ptEndpoint.{u} ε))) ⋔ Arrow.mk p).hom := by
      intro ε
      rw [SSet.rlp_monomorphisms]
      rintro _ _ _ ⟨n⟩
      rw [← MonoidalCategory.Arrow.PushoutProduct.hasLiftingProperty_mk_iff']
      have := hp _ (openPrisms.mk n ε)
      exact HasLiftingProperty.of_arrow_iso_left (openPrismIsoPushoutProduct n ε) p
    have hlift_eps : ∀ (ε : Fin 2),
        HasLiftingProperty (Arrow.mk Λ[m + 1, k].ι □ Arrow.mk (ptEndpoint.{u} ε)).hom p := by
      intro ε
      rw [MonoidalCategory.Arrow.PushoutProduct.hasLiftingProperty_mk_iff']
      exact hq ε _ (MorphismProperty.monomorphisms.infer_property _)
    by_cases hk : k < Fin.last (m + 1)
    · obtain ⟨hret⟩ := retractArrow_horn_pushoutProduct_ptZero k hk
      have := hlift_eps 0
      exact hret.leftLiftingProperty p
    · have hkpos : 0 < k := by
        rcases Fin.eq_or_lt_of_le (Fin.le_last k) with hlast | hlt
        · rw [hlast]
          exact Fin.mk_lt_mk.mpr (Nat.zero_lt_succ m)
        · exact absurd hlt hk
      obtain ⟨hret⟩ := retractArrow_horn_pushoutProduct_ptOne k hkpos
      have := hlift_eps 1
      exact hret.leftLiftingProperty p
  · intro E B p hp A B' u hu
    exact openPrisms_le_anodyneExtensions u hu p hp

/-- For any monomorphism `c : C' ⟶ Z` and `i : Z ⟶ Δ[1]`, `gtcMap c i` is a monomorphism. -/
theorem mono_gtcMap_of_mono {C' Z : SSet.{u}} {c : C' ⟶ Z} (hc : Mono c) (i : Z ⟶ Δ[1]) :
    Mono (gtcMap c i) := by
  rw [NatTrans.mono_iff_mono_app]
  intro m
  let E : SSet.{u} ⥤ Type u := (evaluation SimplexCategoryᵒᵖ (Type u)).obj m
  have hpo : IsPushout (E.map (prod.lift (𝟙 C') (c ≫ i))) (E.map c)
      (E.map (pushout.inr c (prod.lift (𝟙 C') (c ≫ i))))
      (E.map (pushout.inl c (prod.lift (𝟙 C') (c ≫ i)))) :=
    (IsPushout.of_hasPushout c (prod.lift (𝟙 C') (c ≫ i))).flip.map E
  have hpb : IsPullback (E.map (prod.lift (𝟙 C') (c ≫ i))) (E.map c)
      (E.map (prod.map c (𝟙 Δ[1]))) (E.map (prod.lift (𝟙 Z) i)) :=
    (isPullback_gtcSquare c i).map E
  have hmono_prod : Mono (prod.map c (𝟙 (Δ[1] : SSet.{u}))) :=
    (IsPullback.of_prod_fst_with_id c Δ[1]).mono_snd_of_mono
  have hmono_graph : Mono (E.map (prod.lift (𝟙 Z) i)) := by
    have := mono_graph i
    infer_instance
  refine Types.mono_of_isPushout_of_isPullback hpo hpb
    (by
      change E.map (pushout.inr c (prod.lift (𝟙 C') (c ≫ i)) ≫ gtcMap c i) = _
      rw [inr_gtcMap])
    (by
      change E.map (pushout.inl c (prod.lift (𝟙 C') (c ≫ i)) ≫ gtcMap c i) = _
      rw [inl_gtcMap])
    ?_
  intro x y _ _ heq
  exact (mono_iff_injective (E.map (prod.lift (𝟙 Z) i))).mp hmono_graph heq

/-- Every graph morphism `⟨1, j⟩ : X ⟶ X ⨯ Δ[1]` is a Kan-Quillen weak equivalence. -/
theorem weakEquivalence_prod_lift_id {X : SSet.{u}} (j : X ⟶ Δ[1]) :
    HomotopicalAlgebra.WeakEquivalence (prod.lift (𝟙 X) j) := by
  let e : (X : SSet.{u}) ⊗ Δ[1] ≅ X ⨯ Δ[1] :=
    ((limit.isLimit (pair X (Δ[1] : SSet.{u}))).conePointUniqueUpToIso
      (CartesianMonoidalCategory.tensorProductIsBinaryProduct X (Δ[1] : SSet.{u}))).symm
  have he_fst : e.hom ≫ prod.fst = CartesianMonoidalCategory.fst X (Δ[1] : SSet.{u}) :=
    (limit.isLimit (pair X (Δ[1] : SSet.{u}))).conePointUniqueUpToIso_inv_comp
      (CartesianMonoidalCategory.tensorProductIsBinaryProduct X (Δ[1] : SSet.{u}))
      ⟨WalkingPair.left⟩
  have hi₀_we : HomotopicalAlgebra.WeakEquivalence (SSet.ι₀ : X ⟶ X ⊗ Δ[1]) := by
    have htc : HomotopicalAlgebra.trivialCofibrations SSet.{u} (SSet.ι₀ : X ⟶ X ⊗ Δ[1]) := by
      rw [SSet.modelCategoryQuillen.trivialCofibrations_eq_anodyneExtensions]
      exact SSet.anodyneExtensions_ι₀ X
    exact (HomotopicalAlgebra.mem_trivialCofibrations_iff _).mp htc |>.2
  have hfst_tensor_we :
      HomotopicalAlgebra.WeakEquivalence (CartesianMonoidalCategory.fst X (Δ[1] : SSet.{u})) := by
    have hcomp : SSet.ι₀ ≫ CartesianMonoidalCategory.fst X (Δ[1] : SSet.{u}) = 𝟙 X :=
      SSet.ι₀_fst X
    have hid : HomotopicalAlgebra.WeakEquivalence
        (SSet.ι₀ ≫ CartesianMonoidalCategory.fst X (Δ[1] : SSet.{u})) := by
      rw [hcomp]
      infer_instance
    exact (HomotopicalAlgebra.weakEquivalence_iff _).mpr
      ((HomotopicalAlgebra.weakEquivalences SSet.{u}).of_precomp SSet.ι₀
        (CartesianMonoidalCategory.fst X (Δ[1] : SSet.{u}))
        (HomotopicalAlgebra.mem_weakEquivalences SSet.ι₀)
        (HomotopicalAlgebra.mem_weakEquivalences _))
  have hfst_we : HomotopicalAlgebra.WeakEquivalence (prod.fst : X ⨯ Δ[1] ⟶ X) := by
    have hfac : (prod.fst : X ⨯ Δ[1] ⟶ X) =
        e.inv ≫ CartesianMonoidalCategory.fst X (Δ[1] : SSet.{u}) := by
      rw [← he_fst, Iso.inv_hom_id_assoc]
    rw [hfac]
    infer_instance
  have hid : HomotopicalAlgebra.WeakEquivalence (prod.lift (𝟙 X) j ≫ prod.fst) := by
    rw [prod.lift_fst]
    infer_instance
  exact (HomotopicalAlgebra.weakEquivalence_iff _).mpr
    ((HomotopicalAlgebra.weakEquivalences SSet.{u}).of_postcomp (prod.lift (𝟙 X) j)
      (prod.fst : X ⨯ Δ[1] ⟶ X)
      (HomotopicalAlgebra.mem_weakEquivalences _)
      (HomotopicalAlgebra.mem_weakEquivalences _))

/-- For any monomorphism `c : C' ⟶ Z` and `i : Z ⟶ Δ[1]`, `gtcMap c i` is a Kan-Quillen weak
equivalence. -/
theorem weakEquivalence_gtcMap_of_mono {C' Z : SSet.{u}} {c : C' ⟶ Z} (hc : Mono c)
    (i : Z ⟶ Δ[1]) :
    HomotopicalAlgebra.WeakEquivalence (gtcMap c i) := by
  have hcof : HomotopicalAlgebra.Cofibration c :=
    SSet.modelCategoryQuillen.cofibration_of_mono c
  have hw : HomotopicalAlgebra.WeakEquivalence (prod.lift (𝟙 C') (c ≫ i)) :=
    weakEquivalence_prod_lift_id (c ≫ i)
  have hinl : HomotopicalAlgebra.WeakEquivalence
      (pushout.inl c (prod.lift (𝟙 C') (c ≫ i))) :=
    HomotopicalAlgebra.weakEquivalence_of_isPushout
      (IsPushout.of_hasPushout c (prod.lift (𝟙 C') (c ≫ i)))
  have hcomp : HomotopicalAlgebra.WeakEquivalence
      (pushout.inl c (prod.lift (𝟙 C') (c ≫ i)) ≫ gtcMap c i) := by
    rw [inl_gtcMap]
    exact weakEquivalence_prod_lift_id i
  exact (HomotopicalAlgebra.weakEquivalence_iff _).mpr
    ((HomotopicalAlgebra.weakEquivalences SSet.{u}).of_precomp
      (pushout.inl c (prod.lift (𝟙 C') (c ≫ i))) (gtcMap c i)
      (HomotopicalAlgebra.mem_weakEquivalences _)
      (HomotopicalAlgebra.mem_weakEquivalences _))

/-- For any monomorphism `c : C' ⟶ Z` and `i : Z ⟶ Δ[1]`, `gtcMap c i` is an anodyne
extension. -/
theorem anodyneExtensions_gtcMap_of_mono {C' Z : SSet.{u}} {c : C' ⟶ Z} (hc : Mono c)
    (i : Z ⟶ Δ[1]) :
    SSet.anodyneExtensions.{u} (gtcMap c i) := by
  rw [← SSet.modelCategoryQuillen.trivialCofibrations_eq_anodyneExtensions,
    HomotopicalAlgebra.mem_trivialCofibrations_iff]
  have hmono : Mono (gtcMap c i) := mono_gtcMap_of_mono hc i
  exact ⟨SSet.modelCategoryQuillen.cofibration_of_mono (gtcMap c i),
    weakEquivalence_gtcMap_of_mono hc i⟩

/-- Generic fibrations in `SSet.{u}` with monomorphisms as cofibrations and `Δ[1]` as interval
object coincide with Kan fibrations. -/
theorem genericFibrations_sset_eq_fibrations :
    genericFibrations (MorphismProperty.monomorphisms SSet.{u}) Δ[1] =
      HomotopicalAlgebra.fibrations SSet.{u} := by
  refine le_antisymm ?_ ?_
  · rw [genericFibrations_def, ← openPrisms_rlp_eq_fibrations]
    exact MorphismProperty.antitone_rlp openPrisms_le_generatingTrivialCofibrations
  · intro E B p hp
    rw [genericFibrations_iff_gtcMap]
    intro C' Z c hc i
    have hmono : Mono c := (MorphismProperty.monomorphisms.iff c).mp hc
    exact anodyneExtensions_gtcMap_of_mono hmono i p hp

/-- A morphism of simplicial sets is a generic fibration for `(monomorphisms SSet.{u}, Δ[1])`
iff it is a Kan fibration. -/
theorem isGenericFibration_sset_iff_fibration {E B : SSet.{u}} (p : E ⟶ B) :
    IsGenericFibration (MorphismProperty.monomorphisms SSet.{u}) Δ[1] p ↔
      HomotopicalAlgebra.Fibration p := by
  rw [isGenericFibration_iff, genericFibrations_sset_eq_fibrations,
    HomotopicalAlgebra.fibration_iff]

/-- Generic trivial cofibrations in `SSet.{u}` for `(monomorphisms SSet.{u}, Δ[1])` coincide
with Kan-Quillen trivial cofibrations. -/
theorem genericTrivialCofibrations_sset_eq_trivialCofibrations :
    genericTrivialCofibrations (MorphismProperty.monomorphisms SSet.{u}) Δ[1] =
      HomotopicalAlgebra.trivialCofibrations SSet.{u} := by
  rw [genericTrivialCofibrations_def, genericFibrations_sset_eq_fibrations,
    SSet.modelCategoryQuillen.trivialCofibrations_eq_anodyneExtensions]
  rfl

end OpenPrismsAndKanFibrations

section RightPropernessAndFrobeniusSSet

/-- The pullback of a Kan-Quillen trivial cofibration along a Kan fibration is a trivial
cofibration. -/
theorem sset_trivialCofibration_pullback_of_fibration
    {A B E A' : SSet.{u}} {u : A ⟶ B} {p : E ⟶ B} {u' : A' ⟶ E} {p_A : A' ⟶ A}
    (sq : IsPullback u' p_A p u)
    (hu : HomotopicalAlgebra.trivialCofibrations SSet.{u} u)
    [HomotopicalAlgebra.Fibration p] :
    HomotopicalAlgebra.trivialCofibrations SSet.{u} u' := by
  have hp : IsGenericFibration (MorphismProperty.monomorphisms SSet.{u}) Δ[1] p :=
    (isGenericFibration_sset_iff_fibration p).mpr inferInstance
  have hu' : genericTrivialCofibrations (MorphismProperty.monomorphisms SSet.{u}) Δ[1] u := by
    rwa [genericTrivialCofibrations_sset_eq_trivialCofibrations]
  rw [← genericTrivialCofibrations_sset_eq_trivialCofibrations]
  let _ : ChosenPullbacks SSet.{u} := PaperLib.SSet.chosenPullbacks
  exact pullback_genericTrivialCofibration_of_isPullback PaperLib.SSet.isLocallyCartesianClosed
    (MorphismProperty.monomorphisms SSet.{u}) sq hu'

/-- The Kan-Quillen model category structure on `SSet.{u}` is right proper: base changes of weak
equivalences along Kan fibrations are weak equivalences. -/
theorem sset_isRightProper : HomotopicalAlgebra.IsRightProper SSet.{u} := by
  rw [HomotopicalAlgebra.isRightProper_iff_baseChange_trivialCofibration]
  intro P X Y Z w' p' p w hp hc hw sq
  have htc : HomotopicalAlgebra.trivialCofibrations SSet.{u} w :=
    (HomotopicalAlgebra.mem_trivialCofibrations_iff w).mpr ⟨hc, hw⟩
  have htc' : HomotopicalAlgebra.trivialCofibrations SSet.{u} w' :=
    sset_trivialCofibration_pullback_of_fibration sq htc
  exact ((HomotopicalAlgebra.mem_trivialCofibrations_iff w').mp htc').2

/-- Frobenius property for Kan fibrations in `SSet.{u}` using the explicit presheaf pushforward
`FunctorToTypes.overPushforward p`. -/
theorem sset_frobenius_property {X Y Y' : SSet.{u}} {f : X ⟶ Y} {p : Y ⟶ Y'}
    [HomotopicalAlgebra.Fibration f] [HomotopicalAlgebra.Fibration p] :
    HomotopicalAlgebra.Fibration
      ((FunctorToTypes.overPushforward p).obj (Over.mk f)).hom := by
  have hf : IsGenericFibration (MorphismProperty.monomorphisms SSet.{u}) Δ[1] f :=
    (isGenericFibration_sset_iff_fibration f).mpr inferInstance
  have hp : IsGenericFibration (MorphismProperty.monomorphisms SSet.{u}) Δ[1] p :=
    (isGenericFibration_sset_iff_fibration p).mpr inferInstance
  have hpush : IsGenericFibration (MorphismProperty.monomorphisms SSet.{u}) Δ[1]
      ((FunctorToTypes.overPushforward p).obj (Over.mk f)).hom :=
    pushforward_isGenericFibration (MorphismProperty.monomorphisms SSet.{u})
      (FunctorToTypes.overPullbackPushforwardAdj p)
  exact (isGenericFibration_sset_iff_fibration _).mp hpush

/-- Frobenius property for Kan fibrations in `SSet.{u}` via `(Over.pullback p).rightAdjoint`. -/
theorem sset_frobenius_property_rightAdjoint {X Y Y' : SSet.{u}} {f : X ⟶ Y} {p : Y ⟶ Y'}
    [HomotopicalAlgebra.Fibration f] [HomotopicalAlgebra.Fibration p] :
    have : (Over.pullback p).IsLeftAdjoint :=
      ⟨FunctorToTypes.overPushforward p, ⟨FunctorToTypes.overPullbackPushforwardAdj p⟩⟩
    HomotopicalAlgebra.Fibration (((Over.pullback p).rightAdjoint).obj (Over.mk f)).hom := by
  let _ : ChosenPullbacks SSet.{u} := PaperLib.SSet.chosenPullbacks
  have hf : IsGenericFibration (MorphismProperty.monomorphisms SSet.{u}) Δ[1] f :=
    (isGenericFibration_sset_iff_fibration f).mpr inferInstance
  have hp : IsGenericFibration (MorphismProperty.monomorphisms SSet.{u}) Δ[1] p :=
    (isGenericFibration_sset_iff_fibration p).mpr inferInstance
  exact (isGenericFibration_sset_iff_fibration _).mp
    (frobenius_of_isLocallyCartesianClosed PaperLib.SSet.isLocallyCartesianClosed
      (MorphismProperty.monomorphisms SSet.{u}))

end RightPropernessAndFrobeniusSSet

section BiasedFibrationsCounterexample

/-- The `0`-endpoint inclusion `ptEndpoint 0 : Δ[0] ⟶ Δ[1]` is left anodyne. -/
theorem leftAnodyneExtensions_ptEndpoint_zero :
    SSet.leftAnodyneExtensions.{u} (ptEndpoint 0) := by
  rw [ptEndpoint_def, ← SSet.hornOneIsoStdSimplexZero_inv_ι 0]
  exact SSet.leftAnodyneExtensions.comp_mem _ _
    (SSet.leftAnodyneExtensions.of_isIso _)
    (SSet.leftAnodyneExtensions.horn_ι (n := 1) (i := (0 : Fin 2)) (by decide))

/-- The `(ptEndpoint 0)`-biased fibrations in `SSet.{u}` with respect to monomorphisms are
precisely Joyal's left fibrations. -/
theorem biasedFibrations_sset_ptZero_eq_leftFibrations :
    biasedFibrations (MorphismProperty.monomorphisms SSet.{u}) (ptEndpoint.{u} 0) =
      SSet.leftFibrations.{u} := by
  refine le_antisymm ?_ ?_
  · intro E B p hp
    rw [← SSet.leftFibration_iff, SSet.leftFibration_iff_hasLiftingProperty]
    intro n i hi
    obtain _ | m := n
    · fin_cases i
      exact absurd hi (Fin.not_lt_zero _)
    · obtain ⟨hret⟩ := retractArrow_horn_pushoutProduct_ptZero i hi
      have hpush : HasLiftingProperty
          (biasedPushoutProduct Λ[m + 1, i].ι (ptEndpoint.{u} 0)) p :=
        (biasedFibrations_iff_biasedPushoutProduct _ _ p).mp hp _
          (MorphismProperty.monomorphisms.infer_property _)
      have hbox : HasLiftingProperty
          (Arrow.mk Λ[m + 1, i].ι □ Arrow.mk (ptEndpoint.{u} 0)).hom p :=
        HasLiftingProperty.of_arrow_iso_left
          (biasedPushoutProductIsoPushoutProduct Λ[m + 1, i].ι (ptEndpoint.{u} 0)) p
      exact hret.leftLiftingProperty p
  · intro E B p hp
    have : SSet.LeftFibration p := ⟨hp⟩
    rw [biasedFibrations_iff_biasedPushoutProduct]
    intro C' Z c hc
    have : Mono c := (MorphismProperty.monomorphisms.iff c).mp hc
    have hbox : HasLiftingProperty
        (Arrow.mk c □ Arrow.mk (ptEndpoint.{u} 0)).hom p :=
      (SSet.leftAnodyneExtensions_pushoutObjObjι
        (Functor.PushoutObjObj.ofHasPushout (MonoidalCategory.curriedTensor SSet.{u})
          c (ptEndpoint.{u} 0))
        leftAnodyneExtensions_ptEndpoint_zero).hasLiftingProperty p
    exact HasLiftingProperty.of_arrow_iso_left (hip := hbox)
      (biasedPushoutProductIsoPushoutProduct c (ptEndpoint.{u} 0)).symm p

/-- Characterization of `IsBiasedFibration` at `ptEndpoint 0` as `SSet.LeftFibration`. -/
lemma isBiasedFibration_sset_ptZero_iff_leftFibration {E B : SSet.{u}} (p : E ⟶ B) :
    IsBiasedFibration (MorphismProperty.monomorphisms SSet.{u}) (ptEndpoint.{u} 0) p ↔
      SSet.LeftFibration p := by
  rw [isBiasedFibration_iff, biasedFibrations_sset_ptZero_eq_leftFibrations,
    SSet.leftFibration_iff]

/-- The `(ptEndpoint 0)`-biased trivial cofibrations in `SSet.{u}` with respect to monomorphisms
coincide with Joyal's left anodyne extensions. -/
theorem biasedTrivialCofibrations_sset_ptZero_eq_leftAnodyneExtensions :
    biasedTrivialCofibrations (MorphismProperty.monomorphisms SSet.{u}) (ptEndpoint.{u} 0) =
      SSet.leftAnodyneExtensions.{u} := by
  rw [biasedTrivialCofibrations_eq_llp, biasedFibrations_sset_ptZero_eq_leftFibrations,
    ← SSet.leftAnodyneExtensions_eq_llp]

/-- The `1`-endpoint inclusion `ptEndpoint 1 : Δ[0] ⟶ Δ[1]` is a left fibration. -/
theorem leftFibration_ptEndpoint_one :
    SSet.LeftFibration (ptEndpoint.{u} 1) := by
  rw [SSet.leftFibration_iff_hasLiftingProperty]
  intro n i hi
  obtain _ | m := n
  · fin_cases i
    exact absurd hi (Fin.not_lt_zero _)
  · refine ⟨fun {t b} sq ↦ ?_⟩
    let l : (Δ[m + 1] : SSet.{u}) ⟶ Δ[0] := SSet.stdSimplex.isTerminalObj₀.from Δ[m + 1]
    have hfac_left : Λ[m + 1, i].ι ≫ l = t := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    have hvertex : ∀ (v : Fin (m + 2)),
        SSet.stdSimplex.obj₀Equiv.{u}.symm v ∈
          (SSet.horn.{u} (m + 1) i).obj (Opposite.op ⦋0⦌) →
        (SSet.yonedaEquiv b) v = 1 := by
      intro v hv
      let xv : (Λ[m + 1, i] : SSet.{u}) _⦋0⦌ := ⟨SSet.stdSimplex.obj₀Equiv.{u}.symm v, hv⟩
      have hw := ConcreteCategory.congr_hom
        (congrArg (fun (φ : (Λ[m + 1, i] : SSet.{u}) ⟶ Δ[1]) ↦ φ.app (Opposite.op ⦋0⦌)) sq.w)
        xv
      have hval := congrArg (fun s : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ s 0) hw
      have hlhs : ((t ≫ ptEndpoint.{u} 1).app (Opposite.op ⦋0⦌) xv) 0 = (1 : Fin 2) := by
        rw [SSet.comp_app, types_comp_apply, ptEndpoint_app_apply]
      have hrhs : ((Λ[m + 1, i].ι ≫ b).app (Opposite.op ⦋0⦌) xv) 0 =
          (SSet.yonedaEquiv b) v := by
        rw [SSet.comp_app, types_comp_apply]
        have hb : b = SSet.yonedaEquiv.symm (SSet.yonedaEquiv b) :=
          (Equiv.symm_apply_apply SSet.yonedaEquiv b).symm
        conv_lhs => rw [hb]
        change (SSet.yonedaEquiv.symm (SSet.yonedaEquiv b)).app (Opposite.op ⦋0⦌)
            (SSet.stdSimplex.obj₀Equiv.{u}.symm v) 0 = _
        rw [SSet.yonedaEquiv_symm_app]
        rfl
      rw [hlhs, hrhs] at hval
      exact hval.symm
    have hfac_right : l ≫ ptEndpoint.{u} 1 = b := by
      apply SSet.yonedaEquiv.injective
      apply SSet.stdSimplex.ext
      intro j
      have hl : (SSet.yonedaEquiv (l ≫ ptEndpoint.{u} 1)) j = (1 : Fin 2) := by
        rw [SSet.yonedaEquiv_comp, ptEndpoint_app_apply]
      rw [hl]
      obtain _ | m' := m
      · have hi0 : i = 0 := by
          fin_cases i
          · rfl
          · exact absurd hi (lt_irrefl _)
        subst hi0
        have hv0 : SSet.stdSimplex.obj₀Equiv.{u}.symm (0 : Fin 2) ∈
            (SSet.horn.{u} 1 (0 : Fin 2)).obj (Opposite.op ⦋0⦌) := by
          rw [SSet.mem_horn_iff_notMem_range]
          refine ⟨1, by decide, ?_⟩
          rintro ⟨a, ha⟩
          change (0 : Fin 2) = 1 at ha
          cases ha
        have hb0 : (SSet.yonedaEquiv b) 0 = 1 := hvertex 0 hv0
        have hle : (1 : Fin 2) ≤ (SSet.yonedaEquiv b) j :=
          hb0 ▸ SSet.stdSimplex.monotone_apply (SSet.yonedaEquiv b) (Fin.zero_le j)
        exact (le_antisymm (Fin.le_last _) hle).symm
      · have hvj : SSet.stdSimplex.obj₀Equiv.{u}.symm j ∈
            (SSet.horn.{u} (m' + 2) i).obj (Opposite.op ⦋0⦌) := by
          rw [SSet.horn_obj_zero]
          trivial
        exact (hvertex j hvj).symm
    exact ⟨⟨{ l := l, fac_left := hfac_left, fac_right := hfac_right }⟩⟩

/-- The pullback of `ptEndpoint 0` and `ptEndpoint 1` has no `0`-simplices. -/
theorem isEmpty_pullback_ptZero_ptOne :
    IsEmpty ((pullback (ptEndpoint.{u} 0) (ptEndpoint 1)) _⦋0⦌) := by
  refine ⟨fun x ↦ ?_⟩
  have hcond := congrArg
    (fun (φ : pullback (ptEndpoint.{u} 0) (ptEndpoint.{u} 1) ⟶ Δ[1]) ↦
      φ.app (Opposite.op ⦋0⦌) x)
    (pullback.condition (f := ptEndpoint.{u} 0) (g := ptEndpoint.{u} 1))
  have hval := congrArg (fun s : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ s 0) hcond
  simp only [SSet.comp_app, types_comp_apply, ptEndpoint_app_apply] at hval
  cases hval

/-- The pullback projection `pullback.snd (ptEndpoint 0) (ptEndpoint 1)` is not a Kan-Quillen weak
equivalence. -/
theorem not_weakEquivalence_pullback_snd_ptZero_ptOne :
    ¬ HomotopicalAlgebra.WeakEquivalence (pullback.snd (ptEndpoint.{u} 0) (ptEndpoint 1)) := by
  intro hwe
  have := hwe
  obtain ⟨a, _⟩ := (SSet.bijective_mapπ₀_of_weakEquivalence
    (pullback.snd (ptEndpoint.{u} 0) (ptEndpoint 1))).2
    (SSet.π₀.mk (SSet.stdSimplex.obj₀Equiv.symm 0))
  obtain ⟨x, _⟩ := SSet.π₀.mk_surjective a
  exact isEmpty_pullback_ptZero_ptOne.false x

/-- The pullback projection `pullback.snd (ptEndpoint 0) (ptEndpoint 1)` is not a left anodyne
extension. -/
theorem not_leftAnodyneExtensions_pullback_snd_ptZero_ptOne :
    ¬ SSet.leftAnodyneExtensions (pullback.snd (ptEndpoint.{u} 0) (ptEndpoint 1)) := by
  intro hla
  have han : SSet.anodyneExtensions (pullback.snd (ptEndpoint.{u} 0) (ptEndpoint 1)) :=
    SSet.leftAnodyneExtensions_le_anodyneExtensions _ hla
  rw [← SSet.modelCategoryQuillen.trivialCofibrations_eq_anodyneExtensions,
    HomotopicalAlgebra.mem_trivialCofibrations_iff] at han
  exact not_weakEquivalence_pullback_snd_ptZero_ptOne han.2

/-- The initial morphism `⊥_ SSet.{u} ⟶ Δ[0]` is a left fibration. -/
theorem leftFibration_initial_to_stdSimplexZero :
    SSet.LeftFibration (initial.to (Δ[0] : SSet.{u})) := by
  rw [SSet.leftFibration_iff_hasLiftingProperty]
  intro n i hi
  obtain _ | m := n
  · fin_cases i
    exact absurd hi (Fin.not_lt_zero _)
  · refine ⟨fun {t b} _ ↦ ?_⟩
    exfalso
    let v : (Λ[m + 1, i] : SSet.{u}) _⦋0⦌ :=
      ⟨SSet.stdSimplex.obj₀Equiv.symm i, by
        rw [SSet.mem_horn_iff_notMem_range]
        refine ⟨if i = 0 then 1 else 0, by split_ifs with h <;> simp [h, Ne.symm], ?_⟩
        rintro ⟨a, ha⟩
        change i = _ at ha
        split_ifs at ha with h
        · exact one_ne_zero (h ▸ ha).symm
        · exact h ha⟩
    let e : (⊥_ SSet.{u}).obj (Opposite.op ⦋0⦌) := t.app (Opposite.op ⦋0⦌) v
    exact (isEmpty_of_isInitial_sSet.{u} (initialIsInitial (C := SSet.{u}))
      (Opposite.op ⦋0⦌)).elim e

/-- The pushforward of `⊥_ SSet.{u} ⟶ Δ[0]` along the left fibration `ptEndpoint 1 : Δ[0] ⟶ Δ[1]`
is not a left fibration. -/
theorem not_leftFibration_pushforward_initial_to_stdSimplexZero :
    ¬ SSet.LeftFibration
      ((FunctorToTypes.overPushforward (ptEndpoint.{u} 1)).obj
        (Over.mk (initial.to (Δ[0] : SSet.{u})))).hom := by
  intro hlf
  let Y : Over (Δ[0] : SSet.{u}) := Over.mk (initial.to (Δ[0] : SSet.{u}))
  let P := pullback (ptEndpoint.{u} 0) (ptEndpoint.{u} 1)
  have hP_empty : ¬ P.Nonempty := fun ⟨x⟩ ↦ isEmpty_pullback_ptZero_ptOne.false x
  let hP_init : IsInitial P := SSet.isInitialOfNotNonempty hP_empty
  let h₀ : (Over.pullback (ptEndpoint.{u} 1)).obj (Over.mk (ptEndpoint.{u} 0)) ⟶ Y :=
    Over.homMk (hP_init.to (⊥_ SSet.{u})) (hP_init.hom_ext _ _)
  let adj := FunctorToTypes.overPullbackPushforwardAdj (ptEndpoint.{u} 1)
  let g₀ : Over.mk (ptEndpoint.{u} 0) ⟶
      (FunctorToTypes.overPushforward (ptEndpoint.{u} 1)).obj Y :=
    adj.homEquiv (Over.mk (ptEndpoint.{u} 0)) Y h₀
  have hlift : HasLiftingProperty (ptEndpoint.{u} 0)
      ((FunctorToTypes.overPushforward (ptEndpoint.{u} 1)).obj Y).hom :=
    leftAnodyneExtensions_ptEndpoint_zero.hasLiftingProperty _
  let sq : CommSq g₀.left (ptEndpoint.{u} 0)
      ((FunctorToTypes.overPushforward (ptEndpoint.{u} 1)).obj Y).hom (𝟙 Δ[1]) :=
    ⟨by simp [Over.w g₀]⟩
  let g : Over.mk (𝟙 (Δ[1] : SSet.{u})) ⟶
      (FunctorToTypes.overPushforward (ptEndpoint.{u} 1)).obj Y :=
    Over.homMk sq.lift sq.fac_right
  let h : (Over.pullback (ptEndpoint.{u} 1)).obj (Over.mk (𝟙 (Δ[1] : SSet.{u}))) ⟶ Y :=
    (adj.homEquiv (Over.mk (𝟙 (Δ[1] : SSet.{u}))) Y).symm g
  have hiso : IsIso (pullback.snd (𝟙 (Δ[1] : SSet.{u})) (ptEndpoint.{u} 1)) :=
    (IsPullback.of_hasPullback (𝟙 (Δ[1] : SSet.{u})) (ptEndpoint.{u} 1)).isIso_snd_of_isIso
  let k : (Δ[0] : SSet.{u}) ⟶ ⊥_ SSet.{u} :=
    inv (pullback.snd (𝟙 (Δ[1] : SSet.{u})) (ptEndpoint.{u} 1)) ≫ h.left
  let e : (⊥_ SSet.{u}).obj (Opposite.op ⦋0⦌) :=
    k.app (Opposite.op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)
  exact (isEmpty_of_isInitial_sSet.{u} (initialIsInitial (C := SSet.{u}))
    (Opposite.op ⦋0⦌)).elim e

/-- Explicit counterexample showing that `(ptEndpoint 0)`-biased fibrations (left fibrations) fail
the Frobenius property: both `f : ⊥_ SSet.{u} ⟶ Δ[0]` and `q = ptEndpoint 1 : Δ[0] ⟶ Δ[1]` are
`ptEndpoint 0`-biased fibrations, yet `q_* f` is not. -/
theorem biased_frobenius_counterexample :
    let f : (⊥_ SSet.{u}) ⟶ Δ[0] := initial.to (Δ[0] : SSet.{u})
    let q : (Δ[0] : SSet.{u}) ⟶ Δ[1] := ptEndpoint.{u} 1
    IsBiasedFibration (MorphismProperty.monomorphisms SSet.{u}) (ptEndpoint.{u} 0) f ∧
      IsBiasedFibration (MorphismProperty.monomorphisms SSet.{u}) (ptEndpoint.{u} 0) q ∧
      ¬ IsBiasedFibration (MorphismProperty.monomorphisms SSet.{u}) (ptEndpoint.{u} 0)
        ((FunctorToTypes.overPushforward q).obj (Over.mk f)).hom := by
  intro f q
  refine ⟨(isBiasedFibration_sset_ptZero_iff_leftFibration f).mpr
      leftFibration_initial_to_stdSimplexZero,
    (isBiasedFibration_sset_ptZero_iff_leftFibration q).mpr leftFibration_ptEndpoint_one, ?_⟩
  rw [isBiasedFibration_sset_ptZero_iff_leftFibration]
  exact not_leftFibration_pushforward_initial_to_stdSimplexZero

end BiasedFibrationsCounterexample

section JointNonVacuityWitness

/-- Joint non-vacuity witness on `SSet.{u}`: `(H1)`-`(H3)` hold, `p : nerve G ⟶ Δ[0]` and
`f = prod.fst : nerve G ⨯ nerve G ⟶ nerve G` (with `G = SingleObj (Multiplicative (ULift.{u} ℤ))`)
are non-isomorphism generic fibrations, and their pushforward `p_* f` is also a non-isomorphism
generic fibration. -/
theorem sset_joint_frobenius_witness :
    let G := SingleObj (Multiplicative (ULift.{u} ℤ))
    let p : nerve G ⟶ Δ[0] := SSet.stdSimplex.isTerminalObj₀.from (nerve G)
    let f : nerve G ⨯ nerve G ⟶ nerve G := prod.fst
    PullbackPreservesFiniteColimits SSet.{u} ∧
      (MorphismProperty.monomorphisms SSet.{u}).IsStableUnderBaseChange ∧
      InitialMorphismsIn (MorphismProperty.monomorphisms SSet.{u}) ∧
      IsGenericFibration (MorphismProperty.monomorphisms SSet.{u}) Δ[1] p ∧
      IsGenericFibration (MorphismProperty.monomorphisms SSet.{u}) Δ[1] f ∧
      ¬ IsIso p ∧
      ¬ IsIso f ∧
      IsGenericFibration (MorphismProperty.monomorphisms SSet.{u}) Δ[1]
        ((FunctorToTypes.overPushforward p).obj (Over.mk f)).hom ∧
      ¬ IsIso ((FunctorToTypes.overPushforward p).obj (Over.mk f)).hom := by
  intro G p f
  have hkan : SSet.KanComplex (nerve G) := CategoryTheory.nerve.kanComplex
  have hp_fib : HomotopicalAlgebra.Fibration p :=
    (HomotopicalAlgebra.isFibrant_iff_of_isTerminal p SSet.stdSimplex.isTerminalObj₀).mp hkan
  have hf_fib : HomotopicalAlgebra.Fibration f := inferInstance
  have hp_gen : IsGenericFibration (MorphismProperty.monomorphisms SSet.{u}) Δ[1] p :=
    (isGenericFibration_sset_iff_fibration p).mpr hp_fib
  have hf_gen : IsGenericFibration (MorphismProperty.monomorphisms SSet.{u}) Δ[1] f :=
    (isGenericFibration_sset_iff_fibration f).mpr hf_fib
  have hpush_gen : IsGenericFibration (MorphismProperty.monomorphisms SSet.{u}) Δ[1]
      ((FunctorToTypes.overPushforward p).obj (Over.mk f)).hom :=
    pushforward_isGenericFibration (MorphismProperty.monomorphisms SSet.{u})
      (FunctorToTypes.overPullbackPushforwardAdj p)
  let star : G := SingleObj.star (Multiplicative (ULift.{u} ℤ))
  let x₀ : (nerve G) _⦋1⦌ := ComposableArrows.mk₁ (𝟙 star)
  let x₁ : (nerve G) _⦋1⦌ :=
    ComposableArrows.mk₁
      (SingleObj.toEnd (Multiplicative (ULift.{u} ℤ)) (Multiplicative.ofAdd ⟨(1 : ℤ)⟩)).asHom
  have hx_ne : x₀ ≠ x₁ := by
    intro h
    have hmap := congrArg (fun c : ComposableArrows G 1 ↦
      (c.map' 0 1 : Multiplicative (ULift.{u} ℤ))) h
    change (1 : Multiplicative (ULift.{u} ℤ)) = Multiplicative.ofAdd ⟨(1 : ℤ)⟩ at hmap
    have hval := congrArg (fun y : Multiplicative (ULift.{u} ℤ) ↦ y.toAdd.down) hmap
    exact (by decide : (0 : ℤ) ≠ 1) hval
  have hp_notIso : ¬ IsIso p := by
    intro hIso
    have hmono : Mono (p.app (Opposite.op ⦋1⦌)) := inferInstance
    have heq : p.app (Opposite.op ⦋1⦌) x₀ = p.app (Opposite.op ⦋1⦌) x₁ :=
      SSet.stdSimplex.ext _ _ fun _ ↦ Subsingleton.elim (α := Fin 1) _ _
    exact hx_ne ((mono_iff_injective (p.app (Opposite.op ⦋1⦌))).mp hmono heq)
  have hf_notIso : ¬ IsIso f := by
    intro hIso
    let u₀ : Δ[1] ⟶ nerve G := SSet.yonedaEquiv.symm x₀
    let u₁ : Δ[1] ⟶ nerve G := SSet.yonedaEquiv.symm x₁
    have hu_ne : u₀ ≠ u₁ := fun h ↦ hx_ne (SSet.yonedaEquiv.symm.injective h)
    have hlift_eq : prod.lift u₀ u₀ ≫ f = prod.lift u₀ u₁ ≫ f := by
      simp [f]
    have hmono : Mono f := inferInstance
    have hpair := hmono.right_cancellation _ _ hlift_eq
    exact hu_ne (by simpa using congrArg (· ≫ prod.snd) hpair)
  have hpush_notIso : ¬ IsIso ((FunctorToTypes.overPushforward p).obj (Over.mk f)).hom := by
    intro hIso
    let φ₀ : nerve G ⟶ nerve G ⨯ nerve G := prod.lift (𝟙 (nerve G)) (𝟙 (nerve G))
    let φ₁ : nerve G ⟶ nerve G ⨯ nerve G :=
      prod.lift (𝟙 (nerve G)) (SSet.const (ComposableArrows.mk₀ star))
    let s₀ : ((FunctorToTypes.overPushforward p).obj (Over.mk f)).left _⦋0⦌ :=
      { base := SSet.stdSimplex.obj₀Equiv.symm 0
        sec := fun {d'} _ x _ ↦ φ₀.app d' x
        hom_sec := fun {d'} _ x _ ↦ by
          change (φ₀ ≫ f).app d' x = x
          simp [φ₀, f]
        naturality := fun {d' d''} _ β x _ ↦ by
          exact (ConcreteCategory.congr_hom (φ₀.naturality β) x).symm }
    let s₁ : ((FunctorToTypes.overPushforward p).obj (Over.mk f)).left _⦋0⦌ :=
      { base := SSet.stdSimplex.obj₀Equiv.symm 0
        sec := fun {d'} _ x _ ↦ φ₁.app d' x
        hom_sec := fun {d'} _ x _ ↦ by
          change (φ₁ ≫ f).app d' x = x
          simp [φ₁, f]
        naturality := fun {d' d''} _ β x _ ↦ by
          exact (ConcreteCategory.congr_hom (φ₁.naturality β) x).symm }
    have hs_eq : ((FunctorToTypes.overPushforward p).obj (Over.mk f)).hom.app (Opposite.op ⦋0⦌)
        s₀ =
        ((FunctorToTypes.overPushforward p).obj (Over.mk f)).hom.app (Opposite.op ⦋0⦌) s₁ :=
      rfl
    have hmono : Mono
        (((FunctorToTypes.overPushforward p).obj (Over.mk f)).hom.app (Opposite.op ⦋0⦌)) :=
      inferInstance
    have hs01 : s₀ = s₁ := (mono_iff_injective _).mp hmono hs_eq
    let α : Opposite.op ⦋0⦌ ⟶ Opposite.op ⦋1⦌ :=
      (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
    have hp_cond : ∀ s : FunctorToTypes.OverPushforwardObj p (Over.mk f) (Opposite.op ⦋0⦌),
        p.app (Opposite.op ⦋1⦌) x₁ = Δ[0].map α s.base := fun _ ↦
      SSet.stdSimplex.ext _ _ fun _ ↦ Subsingleton.elim (α := Fin 1) _ _
    have hsec := congrArg (fun s : FunctorToTypes.OverPushforwardObj p (Over.mk f)
        (Opposite.op ⦋0⦌) ↦
        (prod.snd : nerve G ⨯ nerve G ⟶ nerve G).app (Opposite.op ⦋1⦌)
          (s.sec α x₁ (hp_cond s))) hs01
    have hval0 : (prod.snd : nerve G ⨯ nerve G ⟶ nerve G).app (Opposite.op ⦋1⦌)
        (s₀.sec α x₁ (hp_cond s₀)) = x₁ := by
      change (φ₀ ≫ prod.snd).app (Opposite.op ⦋1⦌) x₁ = x₁
      simp [φ₀]
    have hval1 : (prod.snd : nerve G ⨯ nerve G ⟶ nerve G).app (Opposite.op ⦋1⦌)
        (s₁.sec α x₁ (hp_cond s₁)) = x₀ := by
      change (φ₁ ≫ prod.snd).app (Opposite.op ⦋1⦌) x₁ = x₀
      simp only [φ₁, prod.lift_snd]
      exact CategoryTheory.nerve.σ₀_mk₀_eq star
    rw [hval0, hval1] at hsec
    exact hx_ne hsec.symm
  exact ⟨instPullbackPreservesFiniteColimitsSSet, inferInstance,
    instInitialMorphismsInMonomorphismsSSet, hp_gen, hf_gen, hp_notIso, hf_notIso,
    hpush_gen, hpush_notIso⟩

end JointNonVacuityWitness

end Papers.arxiv_2402_04227
