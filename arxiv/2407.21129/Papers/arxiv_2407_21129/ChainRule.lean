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

public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
public import Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes
public import Papers.arxiv_2407_21129.DifferenceOperator
public import Papers.arxiv_2407_21129.ReducedPowers

import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.NatTrans
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The Lax Chain Rule for Taut Functors

Formalization of Section 3.3, Part 1 (`Section3.tex`,
lines 549–1164) of Robert Paré, *Taut functors and the difference operator* (`arXiv:2407.21129`):
failure of the naive chain rule on `sqFunctor` (`deltaSqEquiv`, `natCard_delta_comp_sq`,
`natCard_naiveChainRule_sq`, `not_iso_delta_comp_sq`), the chain rule comparison
`chainRuleTrans` (`\label{Thm-ChainRule}`, `mono_chainRuleTrans`,
`isTautNatTrans_chainRuleTrans`), the unrestricted map `fullChainRuleTrans` and its failure to be
monic or taut (`not_mono_fullChainRuleTrans_id`, `not_isTautNatTrans_fullChainRuleTrans_id`),
naturality (`\label{Thm-ChainRuleNat}`, `chainRuleTrans_naturality`), associativity and unit laws
(`\label{Thm-ChainRuleAssoc}`, `chainRuleTrans_assoc`, `chainRuleTrans_id_right`,
`chainRuleTrans_id_left`), and non-existence of a natural splitting
(`no_natural_retraction_chainRuleTrans_in_G`, `no_natural_retraction_chainRuleTrans`).

## Formalization Notes
- Minor diagram-label typo in `\label{Thm-ChainRuleNat}` (`Section3.tex`, line 851): the left
  vertical arrow is printed as $(\Delta u) \circ F \times \Delta t$, while the proof text
  (lines 868, 877–896) explicitly identifies it as the horizontal composition
  $(\Delta u \circ t) \times \Delta t$ (`Limits.prod.map (t ◫ deltaMap u hu) (deltaMap t ht)`).
-/

@[expose] public section

namespace Papers.arxiv_2407_21129

open CategoryTheory CategoryTheory.Category CategoryTheory.Functor CategoryTheory.Limits

section NaiveChainRuleFailure

universe u

/-- The squaring endofunctor `X ↦ X × X` on `Type u`. -/
def sqFunctor : Type u ⥤ Type u where
  obj X := X × X
  map f := ↾Prod.map f f
/-- Object evaluation of `sqFunctor`. -/
@[simp] lemma sqFunctor_obj (X : Type u) : sqFunctor.obj X = (X × X) := rfl
/-- Morphism evaluation of `sqFunctor`. -/
lemma sqFunctor_map_apply {X Y : Type u} (f : X ⟶ Y) (p : X × X) :
    sqFunctor.map f p = (f p.1, f p.2) := rfl

/-- Natural isomorphism identifying `sqFunctor` with `powerFunctor (ULift Bool)`. -/
def sqFunctorIsoPower : sqFunctor.{u} ≅ powerFunctor.{u, u} (ULift.{u} Bool) :=
  NatIso.ofComponents
    (fun X ↦ ({ toFun := fun p b ↦ Bool.casesOn b.down p.1 p.2
                invFun := fun φ ↦ (φ (ULift.up false), φ (ULift.up true))
                left_inv := fun _ ↦ rfl
                right_inv := fun φ ↦ funext fun ⟨b⟩ ↦ by cases b <;> rfl } :
      X × X ≃ (ULift.{u} Bool → X)).toIso)
    fun _ ↦ by ext ⟨_, _⟩; funext ⟨b⟩; cases b <;> rfl
/-- The squaring functor `sqFunctor` is taut. -/
theorem isTaut_sqFunctor : IsTaut sqFunctor.{u} := IsTaut.of_iso sqFunctorIsoPower.{u}
/-- Typeclass instance witnessing that `sqFunctor` is taut. -/
instance instIsTautSqFunctor : IsTaut sqFunctor.{u} := isTaut_sqFunctor

/-- Explicit decomposition `Δ[X²] ≃ (X ⊕ X) ⊕ 1` (`2 X + 1`). -/
def deltaSqEquiv (X : Type u) : (delta sqFunctor.{u}).obj X ≃ (X ⊕ X) ⊕ PUnit.{u + 1} where
  toFun
    | ⟨(.inl x, .inr _), _⟩ => .inl (.inl x) | ⟨(.inr _, .inl x), _⟩ => .inl (.inr x)
    | ⟨(.inr _, .inr _), _⟩ => .inr PUnit.unit
    | ⟨(.inl x, .inl y), hz⟩ => False.elim (hz ⟨(x, y), rfl⟩)
  invFun
    | .inl (.inl x) => ⟨(.inl x, .inr PUnit.unit), by rintro ⟨⟨_, _⟩, h⟩; cases h⟩
    | .inl (.inr x) => ⟨(.inr PUnit.unit, .inl x), by rintro ⟨⟨_, _⟩, h⟩; cases h⟩
    | .inr _ => ⟨(.inr PUnit.unit, .inr PUnit.unit), by rintro ⟨⟨_, _⟩, h⟩; cases h⟩
  left_inv
    | ⟨(.inl x, .inl y), hz⟩ => False.elim (hz ⟨(x, y), rfl⟩)
    | ⟨(.inl _, .inr _), _⟩ => rfl | ⟨(.inr _, .inl _), _⟩ => rfl | ⟨(.inr _, .inr _), _⟩ => rfl
  right_inv | .inl (.inl _) => rfl | .inl (.inr _) => rfl | .inr _ => rfl

/-- Cardinality formula `|Δ[X²]| = 2 |X| + 1` for finite `X`. -/
theorem natCard_delta_sq (X : Type u) [Finite X] :
    Nat.card ((delta sqFunctor.{u}).obj X) = 2 * Nat.card X + 1 := by
  classical
  cases nonempty_fintype X
  rw [Nat.card_congr (deltaSqEquiv X), Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_sum, Fintype.card_sum, Fintype.card_punit]; ring

/-- Polynomial cardinality formula `|Δ[(X²)²]| = 4 |X|³ + 6 |X|² + 4 |X| + 1` for finite `X`
(`Section3.tex`, line 563). -/
theorem natCard_delta_comp_sq (X : Type u) [Finite X] :
    Nat.card ((delta (sqFunctor.{u} ⋙ sqFunctor.{u})).obj X) =
      4 * Nat.card X ^ 3 + 6 * Nat.card X ^ 2 + 4 * Nat.card X + 1 := by
  classical
  cases nonempty_fintype X
  have eSum : ((X × X) × (X × X)) ⊕ (delta (sqFunctor.{u} ⋙ sqFunctor.{u})).obj X ≃
      (((X ⊕ PUnit.{u + 1}) × (X ⊕ PUnit.{u + 1})) ×
        ((X ⊕ PUnit.{u + 1}) × (X ⊕ PUnit.{u + 1}))) :=
    (FunctorToTypes.binaryCoproductEquiv
      (sqFunctor.{u} ⋙ sqFunctor.{u}) (delta (sqFunctor.{u} ⋙ sqFunctor.{u})) X).symm.trans
      ((deltaAddSelfIso (sqFunctor.{u} ⋙ sqFunctor.{u})).app X).toEquiv
  let : Fintype ((delta (sqFunctor.{u} ⋙ sqFunctor.{u})).obj X) :=
    Fintype.ofInjective (fun z ↦ eSum (.inr z)) (eSum.injective.comp Sum.inr_injective)
  have hcard := Fintype.card_congr eSum
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_prod, Fintype.card_sum, Fintype.card_punit] at hcard
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  set n := Fintype.card X
  have hexp : (n + 1) * (n + 1) * ((n + 1) * (n + 1)) =
      n * n * (n * n) + (4 * n ^ 3 + 6 * n ^ 2 + 4 * n + 1) := by ring
  omega

/-- Polynomial cardinality formula
`|(Δ[X²] ∘ X²) × Δ[X²]| = 4 |X|³ + 2 |X|² + 2 |X| + 1` for finite `X`
(`Section3.tex`, lines 567–568). -/
theorem natCard_naiveChainRule_sq (X : Type u) [Finite X] :
    Nat.card (((sqFunctor.{u} ⋙ delta sqFunctor.{u}) ⨯ delta sqFunctor.{u}).obj X) =
      4 * Nat.card X ^ 3 + 2 * Nat.card X ^ 2 + 2 * Nat.card X + 1 := by
  rw [Nat.card_congr (FunctorToTypes.binaryProductEquiv _ _ X), Nat.card_prod]
  change Nat.card ((delta sqFunctor.{u}).obj (X × X)) *
      Nat.card ((delta sqFunctor.{u}).obj X) = _
  rw [natCard_delta_sq (X × X), natCard_delta_sq X, Nat.card_prod]; ring

/-- Failure of the naive chain rule isomorphism for `F(X) = G(X) = X²`:
`Δ[G ∘ F]` is not naturally isomorphic to `(Δ[G] ∘ F) × Δ[F]` (`Section3.tex`, lines 556–570). -/
theorem not_iso_delta_comp_sq :
    IsEmpty (delta (sqFunctor.{u} ⋙ sqFunctor.{u}) ≅
      (sqFunctor.{u} ⋙ delta sqFunctor.{u}) ⨯ delta sqFunctor.{u}) := by
  refine ⟨fun e ↦ ?_⟩
  have hEq := Nat.card_congr (e.app PUnit.{u + 1}).toEquiv
  have h1 : Nat.card PUnit.{u + 1} = 1 :=
    Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩
  rw [natCard_delta_comp_sq PUnit.{u + 1}, natCard_naiveChainRule_sq PUnit.{u + 1}, h1] at hEq
  omega

end NaiveChainRuleFailure

section ChainRuleConstruction

universe u

/-- Auxiliary copairing `φ_x = [F j_A, x] : F A ⊕ PUnit ⟶ F (A ⊕ PUnit)` associated to an element
`x : F.obj (A ⊕ PUnit)` (`Section3.tex`, line 601). -/
def chainRuleAuxMap (F : Type u ⥤ Type u) (A : Type u) (x : F.obj (shiftFunctor.obj A)) :
    shiftFunctor.obj (F.obj A) ⟶ F.obj (shiftFunctor.obj A) :=
  ↾fun | .inl u => F.map (shiftInclusion.app A) u | .inr _ => x
/-- Action of `chainRuleAuxMap` on the left summand `F.obj A`. -/
lemma chainRuleAuxMap_inl (F : Type u ⥤ Type u) (A : Type u)
    (x : F.obj (shiftFunctor.obj A)) (u : F.obj A) :
    chainRuleAuxMap F A x (.inl u) = F.map (shiftInclusion.app A) u := rfl
/-- Action of `chainRuleAuxMap` on the right summand `PUnit`. -/
lemma chainRuleAuxMap_inr (F : Type u ⥤ Type u) (A : Type u)
    (x : F.obj (shiftFunctor.obj A)) (u : PUnit.{u + 1}) :
    chainRuleAuxMap F A x (.inr u) = x := rfl
/-- Precomposing `chainRuleAuxMap F A x` with `shiftInclusion.app (F.obj A)` recovers `F j_A`. -/
@[reassoc] lemma shiftInclusion_comp_chainRuleAuxMap (F : Type u ⥤ Type u)
    (A : Type u) (x : F.obj (shiftFunctor.obj A)) :
    shiftInclusion.app (F.obj A) ≫ chainRuleAuxMap F A x = F.map (shiftInclusion.app A) := rfl

/-- Naturality square (diagram (4) of `Section3.tex`, line 718) relating `chainRuleAuxMap` along
any morphism `f : A ⟶ B`. -/
@[reassoc] lemma shiftFunctor_map_comp_chainRuleAuxMap (F : Type u ⥤ Type u) {A B : Type u}
    (f : A ⟶ B) (x : F.obj (shiftFunctor.obj A)) :
    shiftFunctor.map (F.map f) ≫ chainRuleAuxMap F B (F.map (shiftFunctor.map f) x) =
      chainRuleAuxMap F A x ≫ F.map (shiftFunctor.map f) := by
  ext (u | ⟨⟩)
  · change F.map (shiftInclusion.app B) (F.map f u) =
      F.map (shiftFunctor.map f) (F.map (shiftInclusion.app A) u)
    have hn : f ≫ shiftInclusion.app B = shiftInclusion.app A ≫ shiftFunctor.map f := rfl
    rw [← F.map_comp_apply, ← F.map_comp_apply, hn]
  · rfl

/-- Compatibility of `chainRuleAuxMap` with any natural transformation `t : F ⟶ F'`
(`Section3.tex`, lines 928–936). -/
@[reassoc] lemma shiftFunctor_map_app_comp_chainRuleAuxMap {F F' : Type u ⥤ Type u} (t : F ⟶ F')
    (A : Type u) (x : F.obj (shiftFunctor.obj A)) :
    shiftFunctor.map (t.app A) ≫ chainRuleAuxMap F' A (t.app (shiftFunctor.obj A) x) =
      chainRuleAuxMap F A x ≫ t.app (shiftFunctor.obj A) := by
  ext (u | ⟨⟩); exacts [(NatTrans.naturality_apply t (shiftInclusion.app A) u).symm, rfl]

/-- Composition law `φ_y ≫ G(φ_x) = φ_{G(φ_x)(y)}` for `chainRuleAuxMap`
(`Section3.tex`, lines 1031–1053). -/
@[reassoc] lemma chainRuleAuxMap_comp (F G : Type u ⥤ Type u) (A : Type u)
    (x : F.obj (shiftFunctor.obj A)) (y : G.obj (shiftFunctor.obj (F.obj A))) :
    chainRuleAuxMap G (F.obj A) y ≫ G.map (chainRuleAuxMap F A x) =
      chainRuleAuxMap (F ⋙ G) A (G.map (chainRuleAuxMap F A x) y) := by
  ext (z | ⟨⟩)
  · change G.map (chainRuleAuxMap F A x) (G.map (shiftInclusion.app (F.obj A)) z) =
      G.map (F.map (shiftInclusion.app A)) z
    rw [← G.map_comp_apply, shiftInclusion_comp_chainRuleAuxMap]
  · rfl

/-- When `F` is taut and `x ∈ (delta F).obj A`, `chainRuleAuxMap F A x.1` is injective. -/
theorem injective_chainRuleAuxMap (F : Type u ⥤ Type u) [IsTaut F] (A : Type u)
    (x : (delta F).obj A) : Function.Injective (chainRuleAuxMap F A x.1) := by
  rintro (u | ⟨⟩) (v | ⟨⟩) h
  · exact congrArg Sum.inl (injective_of_mono (F.map (shiftInclusion.app A)) h)
  · exact False.elim (x.2 ⟨u, h⟩)
  · exact False.elim (x.2 ⟨v, h.symm⟩)
  · rfl
/-- Typeclass instance witnessing that `chainRuleAuxMap F A x.1` is a monomorphism. -/
instance mono_chainRuleAuxMap (F : Type u ⥤ Type u) [IsTaut F] (A : Type u)
    (x : (delta F).obj A) : Mono (chainRuleAuxMap F A x.1) :=
  (ofHom_mono_iff_injective _).2 (injective_chainRuleAuxMap F A x)

/-- First pullback square in `\label{Thm-ChainRule}` (`Section3.tex`, lines 606–612):
`j_{FA}` and `𝟙 (FA)` form the pullback of `φ_x` and `F j_A`. -/
theorem isPullback_chainRuleAuxMap (F : Type u ⥤ Type u) [IsTaut F] (A : Type u)
    (x : (delta F).obj A) :
    IsPullback (shiftInclusion.app (F.obj A)) (𝟙 (F.obj A))
      (chainRuleAuxMap F A x.1) (F.map (shiftInclusion.app A)) := by
  rw [Types.isPullback_iff]; refine ⟨rfl, fun _ _ ⟨_, h⟩ ↦ h, fun s a hsa ↦ ?_⟩
  rcases s with u | ⟨⟩
  · exact ⟨u, rfl, injective_of_mono (F.map (shiftInclusion.app A)) hsa⟩
  · exact False.elim (x.2 ⟨a, hsa.symm⟩)

/-- Restriction `γ_x(A) : (delta G).obj (F.obj A) ⟶ (delta (F ⋙ G)).obj A` of `G(φ_x)`
(`Section3.tex`, lines 622–632). -/
def chainRuleFiberMap (F G : Type u ⥤ Type u) [IsTaut F] [IsTaut G] (A : Type u)
    (x : (delta F).obj A) : (delta G).obj (F.obj A) ⟶ (delta (F ⋙ G)).obj A :=
  ↾fun y ↦ ⟨G.map (chainRuleAuxMap F A x.1) y.1, fun ⟨z, hz⟩ ↦ by
    have : Mono (F.map (shiftInclusion.app A)) := inferInstance
    have hGpb0 := IsTaut.map_isPullback (F := G) (isPullback_chainRuleAuxMap F A x)
    obtain ⟨w, hw₁, _⟩ := Types.exists_of_isPullback hGpb0 y.1 z hz.symm
    exact y.2 ⟨w, hw₁⟩⟩
/-- Underlying value of `chainRuleFiberMap`. -/
lemma chainRuleFiberMap_val (F G : Type u ⥤ Type u) [IsTaut F] [IsTaut G] (A : Type u)
    (x : (delta F).obj A) (y : (delta G).obj (F.obj A)) :
    (chainRuleFiberMap F G A x y).1 = G.map (chainRuleAuxMap F A x.1) y.1 := rfl

/-- Pullback square for `γ_x` (`Section3.tex`, lines 626–632). -/
theorem isPullback_chainRuleFiberMap (F G : Type u ⥤ Type u) [IsTaut F] [IsTaut G] (A : Type u)
    (x : (delta F).obj A) :
    IsPullback (chainRuleFiberMap F G A x) ((deltaι G).app (F.obj A))
      ((deltaι (F ⋙ G)).app A) (G.map (chainRuleAuxMap F A x.1)) := by
  rw [Types.isPullback_iff]; refine ⟨rfl, fun _ _ ⟨_, h⟩ ↦ Subtype.ext h, fun u v huv ↦ ?_⟩
  have hv : v ∉ Set.range (G.map (shiftInclusion.app (F.obj A))) := by
    rintro ⟨w, rfl⟩; apply u.2; refine ⟨w, ?_⟩
    have hcomp : G.map (chainRuleAuxMap F A x.1) (G.map (shiftInclusion.app (F.obj A)) w) =
        (F ⋙ G).map (shiftInclusion.app A) w := by
      change (G.map (shiftInclusion.app (F.obj A)) ≫ G.map (chainRuleAuxMap F A x.1)) w = _
      rw [← G.map_comp, shiftInclusion_comp_chainRuleAuxMap]; rfl
    exact hcomp.symm.trans huv.symm
  exact ⟨⟨v, hv⟩, Subtype.ext huv.symm, rfl⟩

/-- Explicit `Prod`-level component `(y, x) ↦ G(φ_x)(y)` of the chain rule transformation at `A`. -/
def chainRuleApp (F G : Type u ⥤ Type u) [IsTaut F] [IsTaut G] (A : Type u)
    (p : (delta G).obj (F.obj A) × (delta F).obj A) : (delta (F ⋙ G)).obj A :=
  chainRuleFiberMap F G A p.2 p.1
/-- Underlying value of `chainRuleApp`. -/
@[simp] lemma chainRuleApp_val (F G : Type u ⥤ Type u) [IsTaut F] [IsTaut G] (A : Type u)
    (p : (delta G).obj (F.obj A) × (delta F).obj A) :
    (chainRuleApp F G A p).1 = G.map (chainRuleAuxMap F A p.2.1) p.1.1 := rfl
/-- Naturality of `chainRuleApp` with respect to any map `f : A ⟶ B`. -/
theorem chainRuleApp_naturality (F G : Type u ⥤ Type u) [IsTaut F] [IsTaut G] {A B : Type u}
    (f : A ⟶ B) (y : (delta G).obj (F.obj A)) (x : (delta F).obj A) :
    (delta (F ⋙ G)).map f (chainRuleApp F G A (y, x)) =
      chainRuleApp F G B ((delta G).map (F.map f) y, (delta F).map f x) := by
  apply delta_ext
  change G.map (F.map (shiftFunctor.map f)) (G.map (chainRuleAuxMap F A x.1) y.1) =
    G.map (chainRuleAuxMap F B (F.map (shiftFunctor.map f) x.1))
      (G.map (shiftFunctor.map (F.map f)) y.1)
  rw [← G.map_comp_apply, ← G.map_comp_apply, shiftFunctor_map_comp_chainRuleAuxMap]

/-- The chain rule natural transformation `γ_{G,F} : (F ⋙ delta G) ⨯ delta F ⟶ delta (F ⋙ G)`
for taut endofunctors `F, G : Type u ⥤ Type u` (`\label{Thm-ChainRule}`, `Section3.tex`,
lines 581–593). -/
noncomputable def chainRuleTrans (F G : Type u ⥤ Type u) [IsTaut F] [IsTaut G] :
    (F ⋙ delta G) ⨯ delta F ⟶ delta (F ⋙ G) where
  app A := ↾fun p ↦ chainRuleApp F G A
    ((Limits.prod.fst : (F ⋙ delta G) ⨯ delta F ⟶ F ⋙ delta G).app A p,
     (Limits.prod.snd : (F ⋙ delta G) ⨯ delta F ⟶ delta F).app A p)
  naturality {A B} f := by
    apply ConcreteCategory.hom_ext; intro p
    let fstProj : (F ⋙ delta G) ⨯ delta F ⟶ F ⋙ delta G := Limits.prod.fst
    let sndProj : (F ⋙ delta G) ⨯ delta F ⟶ delta F := Limits.prod.snd
    change chainRuleApp F G B
        (fstProj.app B (((F ⋙ delta G) ⨯ delta F).map f p),
         sndProj.app B (((F ⋙ delta G) ⨯ delta F).map f p)) =
      (delta (F ⋙ G)).map f (chainRuleApp F G A (fstProj.app A p, sndProj.app A p))
    rw [NatTrans.naturality_apply fstProj f p, NatTrans.naturality_apply sndProj f p]
    exact (chainRuleApp_naturality F G f _ _).symm
/-- Evaluation of `chainRuleTrans` on `FunctorToTypes.prodMk y x`. -/
lemma chainRuleTrans_app_prodMk (F G : Type u ⥤ Type u) [IsTaut F] [IsTaut G]
    (A : Type u) (y : (F ⋙ delta G).obj A) (x : (delta F).obj A) :
    (chainRuleTrans F G).app A (FunctorToTypes.prodMk y x) = chainRuleApp F G A (y, x) := by
  change chainRuleApp F G A
    ((Limits.prod.fst : (F ⋙ delta G) ⨯ delta F ⟶ F ⋙ delta G).app A (FunctorToTypes.prodMk y x),
     (Limits.prod.snd : (F ⋙ delta G) ⨯ delta F ⟶ delta F).app A (FunctorToTypes.prodMk y x)) = _
  rw [FunctorToTypes.prodMk_fst, FunctorToTypes.prodMk_snd]
/-- Underlying value of `(chainRuleTrans F G).app A p`. -/
lemma chainRuleTrans_app_val (F G : Type u ⥤ Type u) [IsTaut F] [IsTaut G]
    (A : Type u) (p : ((F ⋙ delta G) ⨯ delta F).obj A) :
    ((chainRuleTrans F G).app A p).1 =
      G.map (chainRuleAuxMap F A
        ((Limits.prod.snd : (F ⋙ delta G) ⨯ delta F ⟶ delta F).app A p).1)
        ((Limits.prod.fst : (F ⋙ delta G) ⨯ delta F ⟶ F ⋙ delta G).app A p).1 := rfl

private lemma isPullback_chainRuleAuxMap_of_ne (F : Type u ⥤ Type u) [IsTaut F] (A : Type u)
    {x₁ x₂ : (delta F).obj A} (hne : x₁ ≠ x₂) :
    IsPullback (shiftInclusion.app (F.obj A)) (shiftInclusion.app (F.obj A))
      (chainRuleAuxMap F A x₁.1) (chainRuleAuxMap F A x₂.1) := by
  rw [Types.isPullback_iff]
  refine ⟨rfl, fun _ _ ⟨h, _⟩ ↦ Sum.inl_injective h, fun s₁ s₂ hs ↦ ?_⟩
  rcases s₁ with u₁ | ⟨⟩ <;> rcases s₂ with u₂ | ⟨⟩
  · exact ⟨u₁, rfl, congrArg Sum.inl (injective_of_mono (F.map (shiftInclusion.app A)) hs)⟩
  · exact False.elim (x₂.2 ⟨u₁, hs⟩)
  · exact False.elim (x₁.2 ⟨u₂, hs.symm⟩)
  · exact False.elim (hne (delta_ext hs))

/-- Componentwise injectivity of `chainRuleApp` (`Section3.tex`, lines 753–817). -/
theorem injective_chainRuleApp (F G : Type u ⥤ Type u) [IsTaut F] [IsTaut G] (A : Type u) :
    Function.Injective (chainRuleApp F G A) := by
  rintro ⟨y₁, x₁⟩ ⟨y₂, x₂⟩ h
  have hval : G.map (chainRuleAuxMap F A x₁.1) y₁.1 = G.map (chainRuleAuxMap F A x₂.1) y₂.1 :=
    congrArg Subtype.val h
  have hx : x₁ = x₂ := by
    by_contra hne
    obtain ⟨w, hw, _⟩ := Types.exists_of_isPullback
      (IsTaut.map_isPullback (F := G) (isPullback_chainRuleAuxMap_of_ne F A hne)) y₁.1 y₂.1 hval
    exact y₁.2 ⟨w, hw⟩
  subst hx
  exact Prod.ext (delta_ext (injective_of_mono (G.map (chainRuleAuxMap F A x₁.1)) hval)) rfl

/-- The chain rule transformation `chainRuleTrans F G` is a monomorphism in `Type u ⥤ Type u`
(`\label{Thm-ChainRule}`, `Section3.tex`, line 591). -/
theorem mono_chainRuleTrans (F G : Type u ⥤ Type u) [IsTaut F] [IsTaut G] :
    Mono (chainRuleTrans F G) := by
  have : ∀ A : Type u, Mono ((chainRuleTrans F G).app A) := fun A ↦
    (ofHom_mono_iff_injective _).2 fun p₁ p₂ hp ↦ by
      obtain ⟨⟨y₁, x₁⟩, rfl⟩ :=
        (FunctorToTypes.binaryProductEquiv (F ⋙ delta G) (delta F) A).symm.surjective p₁
      obtain ⟨⟨y₂, x₂⟩, rfl⟩ :=
        (FunctorToTypes.binaryProductEquiv (F ⋙ delta G) (delta F) A).symm.surjective p₂
      change (chainRuleTrans F G).app A (FunctorToTypes.prodMk y₁ x₁) =
        (chainRuleTrans F G).app A (FunctorToTypes.prodMk y₂ x₂) at hp
      rw [chainRuleTrans_app_prodMk, chainRuleTrans_app_prodMk] at hp
      exact congrArg (FunctorToTypes.binaryProductEquiv (F ⋙ delta G) (delta F) A).symm
        (injective_chainRuleApp F G A hp)
  exact NatTrans.mono_of_mono_app (chainRuleTrans F G)
/-- Typeclass instance witnessing that `chainRuleTrans F G` is monic. -/
instance instMonoChainRuleTrans (F G : Type u ⥤ Type u) [IsTaut F] [IsTaut G] :
    Mono (chainRuleTrans F G) := mono_chainRuleTrans F G

private lemma isPullback_disjoint_fiber (F : Type u ⥤ Type u) [IsTaut F] {A B : Type u}
    (m : A ⟶ B) {x' : (delta F).obj B}
    (hx' : x'.1 ∉ Set.range (F.map (shiftFunctor.map m))) :
    IsPullback (F.map (shiftInclusion.app A)) (F.map m ≫ shiftInclusion.app (F.obj B))
      (F.map (shiftFunctor.map m)) (chainRuleAuxMap F B x'.1) := by
  rw [Types.isPullback_iff]; refine ⟨?_, fun _ _ ⟨h, _⟩ ↦
    injective_of_mono (F.map (shiftInclusion.app A)) h, fun v s hvs ↦ ?_⟩
  · ext a; change F.map (shiftFunctor.map m) (F.map (shiftInclusion.app A) a) =
      F.map (shiftInclusion.app B) (F.map m a)
    have hn : shiftInclusion.app A ≫ shiftFunctor.map m = m ≫ shiftInclusion.app B := rfl
    rw [← F.map_comp_apply, ← F.map_comp_apply, hn]
  · rcases s with b | ⟨⟩
    · obtain ⟨a, ha₁, ha₂⟩ := Types.exists_of_isPullback
        ((isCartesianNatTrans_shiftInclusionRight F).isPullback m) v b hvs
      exact ⟨a, ha₁, congrArg Sum.inl ha₂⟩
    · exact False.elim (hx' ⟨v, hvs⟩)

private lemma isPullback_diagram_four (F : Type u ⥤ Type u) [IsTaut F] {A B : Type u}
    (m : A ⟶ B) [Mono m] (x : (delta F).obj A) :
    IsPullback (shiftFunctor.map (F.map m)) (chainRuleAuxMap F A x.1)
      (chainRuleAuxMap F B ((delta F).map m x).1) (F.map (shiftFunctor.map m)) := by
  have : Mono (shiftFunctor.map m) := (ofHom_mono_iff_injective _).2
    (Sum.map_injective.2 ⟨injective_of_mono m, Function.injective_id⟩)
  rw [Types.isPullback_iff]; refine ⟨shiftFunctor_map_comp_chainRuleAuxMap F m x.1,
    fun s₁ s₂ ⟨h, _⟩ ↦ Sum.map_injective.2 ⟨injective_of_mono (F.map m), Function.injective_id⟩ h,
    fun s v hsv ↦ ?_⟩
  rcases s with b | ⟨⟩
  · obtain ⟨a, ha₁, ha₂⟩ := Types.exists_of_isPullback
      ((isCartesianNatTrans_shiftInclusionRight F).isPullback m) v b hsv.symm
    exact ⟨.inl a, congrArg Sum.inl ha₂, ha₁⟩
  · exact ⟨.inr PUnit.unit, rfl, (injective_of_mono (F.map (shiftFunctor.map m)) hsv.symm).symm⟩

/-- The chain rule transformation `chainRuleTrans F G` is taut (`\label{Thm-ChainRule}`,
`Section3.tex`, lines 590–591 and 746–751). -/
theorem isTautNatTrans_chainRuleTrans (F G : Type u ⥤ Type u) [IsTaut F] [IsTaut G] :
    IsTautNatTrans (chainRuleTrans F G) := by
  rw [isTautNatTrans_iff]; intro A B m hm; let Dom := (F ⋙ delta G) ⨯ delta F
  rw [Types.isPullback_iff]; refine ⟨((chainRuleTrans F G).naturality m).symm,
    fun _ _ ⟨_, h⟩ ↦ injective_of_mono (Dom.map m) h, fun u pB hEq ↦ ?_⟩
  obtain ⟨⟨yB, xB⟩, rfl⟩ :=
    (FunctorToTypes.binaryProductEquiv (F ⋙ delta G) (delta F) B).symm.surjective pB
  change (delta (F ⋙ G)).map m u =
    (chainRuleTrans F G).app B (FunctorToTypes.prodMk yB xB) at hEq
  rw [chainRuleTrans_app_prodMk] at hEq
  have hval : (F ⋙ G).map (shiftFunctor.map m) u.1 = G.map (chainRuleAuxMap F B xB.1) yB.1 :=
    congrArg Subtype.val hEq
  have hxB_mem : xB.1 ∈ Set.range (F.map (shiftFunctor.map m)) := by
    by_contra hxB_not
    obtain ⟨w, hw, _⟩ := Types.exists_of_isPullback
      (IsTaut.map_isPullback (F := G) (isPullback_disjoint_fiber F m hxB_not)) u.1 yB.1 hval
    exact u.2 ⟨w, hw⟩
  obtain ⟨x₀, hx₀⟩ := hxB_mem
  have hx₀_delta : x₀ ∉ Set.range (F.map (shiftInclusion.app A)) := by
    rintro ⟨a, rfl⟩; apply xB.2; refine ⟨F.map m a, ?_⟩
    have hn : m ≫ shiftInclusion.app B = shiftInclusion.app A ≫ shiftFunctor.map m := rfl
    rw [← F.map_comp_apply, hn, F.map_comp_apply, hx₀]
  let xA : (delta F).obj A := ⟨x₀, hx₀_delta⟩
  have hxAB : xB = (delta F).map m xA := (delta_ext hx₀).symm; subst hxAB
  have : Mono (shiftFunctor.map m) := (ofHom_mono_iff_injective _).2
    (Sum.map_injective.2 ⟨injective_of_mono m, Function.injective_id⟩)
  obtain ⟨y₀, hy₀_map, hy₀_u⟩ := Types.exists_of_isPullback
    (IsTaut.map_isPullback (F := G) (isPullback_diagram_four F m xA)) yB.1 u.1 hval.symm
  have hy₀_delta : y₀ ∉ Set.range (G.map (shiftInclusion.app (F.obj A))) := by
    rintro ⟨z, rfl⟩; apply yB.2; refine ⟨G.map (F.map m) z, ?_⟩
    have hn : F.map m ≫ shiftInclusion.app (F.obj B) =
        shiftInclusion.app (F.obj A) ≫ shiftFunctor.map (F.map m) := rfl
    rw [← G.map_comp_apply, hn, G.map_comp_apply, hy₀_map]
  let yA : (F ⋙ delta G).obj A := ⟨y₀, hy₀_delta⟩
  let pA : Dom.obj A := FunctorToTypes.prodMk yA xA
  refine ⟨pA, by rw [chainRuleTrans_app_prodMk]; exact delta_ext hy₀_u, ?_⟩
  change Dom.map m pA = FunctorToTypes.prodMk yB ((delta F).map m xA)
  apply FunctorToTypes.prod_ext'
  · rw [FunctorToTypes.prodMk_fst]
    exact (NatTrans.naturality_apply (Limits.prod.fst : Dom ⟶ F ⋙ delta G) m pA).trans
      ((congrArg ((F ⋙ delta G).map m) (FunctorToTypes.prodMk_fst yA xA)).trans
        (delta_ext hy₀_map))
  · rw [FunctorToTypes.prodMk_snd]
    exact (NatTrans.naturality_apply (Limits.prod.snd : Dom ⟶ delta F) m pA).trans
      (congrArg ((delta F).map m) (FunctorToTypes.prodMk_snd yA xA))

/-- The unrestricted "full `γ`" transformation
`(F ⋙ shiftFunctor ⋙ G) ⨯ (shiftFunctor ⋙ F) ⟶ shiftFunctor ⋙ (F ⋙ G)` defined on all of
`G(FA + 1) × F(A + 1)` (`Section3.tex`, lines 822–832). -/
noncomputable def fullChainRuleTrans (F G : Type u ⥤ Type u) :
    (F ⋙ shiftFunctor ⋙ G) ⨯ (shiftFunctor ⋙ F) ⟶ shiftFunctor ⋙ (F ⋙ G) where
  app A := ↾fun p ↦ G.map (chainRuleAuxMap F A
    ((Limits.prod.snd : (F ⋙ shiftFunctor ⋙ G) ⨯ (shiftFunctor ⋙ F) ⟶ shiftFunctor ⋙ F).app A p))
    ((Limits.prod.fst :
      (F ⋙ shiftFunctor ⋙ G) ⨯ (shiftFunctor ⋙ F) ⟶ F ⋙ shiftFunctor ⋙ G).app A p)
  naturality {A B} f := by
    apply ConcreteCategory.hom_ext; intro p
    let Dom := (F ⋙ shiftFunctor ⋙ G) ⨯ (shiftFunctor ⋙ F)
    let fstProj : Dom ⟶ F ⋙ shiftFunctor ⋙ G := Limits.prod.fst
    let sndProj : Dom ⟶ shiftFunctor ⋙ F := Limits.prod.snd
    change G.map (chainRuleAuxMap F B (sndProj.app B (Dom.map f p)))
        (fstProj.app B (Dom.map f p)) =
      G.map (F.map (shiftFunctor.map f))
        (G.map (chainRuleAuxMap F A (sndProj.app A p)) (fstProj.app A p))
    rw [NatTrans.naturality_apply fstProj f p, NatTrans.naturality_apply sndProj f p]
    change G.map (chainRuleAuxMap F B (F.map (shiftFunctor.map f) (sndProj.app A p)))
        (G.map (shiftFunctor.map (F.map f)) (fstProj.app A p)) = _
    rw [← G.map_comp_apply, ← G.map_comp_apply, shiftFunctor_map_comp_chainRuleAuxMap]
/-- Evaluation of `fullChainRuleTrans` on `FunctorToTypes.prodMk`. -/
lemma fullChainRuleTrans_app_prodMk (F G : Type u ⥤ Type u) (A : Type u)
    (y : (F ⋙ shiftFunctor ⋙ G).obj A) (x : (shiftFunctor ⋙ F).obj A) :
    (fullChainRuleTrans F G).app A (FunctorToTypes.prodMk y x) =
      G.map (chainRuleAuxMap F A x) y := by
  change G.map (chainRuleAuxMap F A
    ((Limits.prod.snd : _ ⟶ shiftFunctor ⋙ F).app A (FunctorToTypes.prodMk y x)))
    ((Limits.prod.fst : _ ⟶ F ⋙ shiftFunctor ⋙ G).app A (FunctorToTypes.prodMk y x)) = _
  rw [FunctorToTypes.prodMk_fst, FunctorToTypes.prodMk_snd]

/-- The unrestricted transformation `fullChainRuleTrans` fails to be monic even for
`F = G = 𝟭 (Type u)` (`Section3.tex`, line 828). -/
theorem not_mono_fullChainRuleTrans_id :
    ¬ Mono (fullChainRuleTrans (𝟭 (Type u)) (𝟭 (Type u))) := by
  intro hm
  let F₁ : Type u ⥤ Type u := 𝟭 (Type u) ⋙ shiftFunctor ⋙ 𝟭 (Type u)
  let F₂ : Type u ⥤ Type u := shiftFunctor ⋙ 𝟭 (Type u)
  let y₀ : F₁.obj PUnit.{u + 1} := .inl PUnit.unit
  let x₁ : F₂.obj PUnit.{u + 1} := .inl PUnit.unit; let x₂ : F₂.obj PUnit.{u + 1} := .inr PUnit.unit
  let p₁ : (F₁ ⨯ F₂).obj PUnit.{u + 1} := FunctorToTypes.prodMk y₀ x₁
  let p₂ : (F₁ ⨯ F₂).obj PUnit.{u + 1} := FunctorToTypes.prodMk y₀ x₂
  have hEq : (fullChainRuleTrans (𝟭 (Type u)) (𝟭 (Type u))).app PUnit.{u + 1} p₁ =
      (fullChainRuleTrans (𝟭 (Type u)) (𝟭 (Type u))).app PUnit.{u + 1} p₂ := by
    change (fullChainRuleTrans (𝟭 (Type u)) (𝟭 (Type u))).app PUnit.{u + 1}
        (FunctorToTypes.prodMk y₀ x₁) =
      (fullChainRuleTrans (𝟭 (Type u)) (𝟭 (Type u))).app PUnit.{u + 1}
        (FunctorToTypes.prodMk y₀ x₂)
    rw [fullChainRuleTrans_app_prodMk, fullChainRuleTrans_app_prodMk]; rfl
  have hp : p₁ = p₂ :=
    injective_of_mono ((fullChainRuleTrans (𝟭 (Type u)) (𝟭 (Type u))).app PUnit.{u + 1}) hEq
  have hsnd := congrArg ((Limits.prod.snd : F₁ ⨯ F₂ ⟶ F₂).app PUnit.{u + 1}) hp
  exact Sum.inl_ne_inr ((FunctorToTypes.prodMk_snd y₀ x₁).symm.trans
    (hsnd.trans (FunctorToTypes.prodMk_snd y₀ x₂)))

/-- The unrestricted transformation `fullChainRuleTrans` fails to be taut even for
`F = G = 𝟭 (Type u)` (`Section3.tex`, line 828). -/
theorem not_isTautNatTrans_fullChainRuleTrans_id :
    ¬ IsTautNatTrans (fullChainRuleTrans (𝟭 (Type u)) (𝟭 (Type u))) := by
  intro ht; let m : PUnit.{u + 1} ⟶ ULift.{u} Bool := ↾fun _ ↦ ULift.up true
  have : Mono m := (ofHom_mono_iff_injective _).2 fun _ _ _ ↦ rfl
  let F₁ : Type u ⥤ Type u := 𝟭 (Type u) ⋙ shiftFunctor ⋙ 𝟭 (Type u)
  let F₂ : Type u ⥤ Type u := shiftFunctor ⋙ 𝟭 (Type u)
  let yB : F₁.obj (ULift.{u} Bool) := .inl (ULift.up true)
  let xB : F₂.obj (ULift.{u} Bool) := .inl (ULift.up false)
  let pB : (F₁ ⨯ F₂).obj (ULift.{u} Bool) := FunctorToTypes.prodMk yB xB
  let uA : (shiftFunctor ⋙ (𝟭 (Type u) ⋙ 𝟭 (Type u))).obj PUnit.{u + 1} := .inl PUnit.unit
  have hcomm : (shiftFunctor ⋙ (𝟭 (Type u) ⋙ 𝟭 (Type u))).map m uA =
      (fullChainRuleTrans (𝟭 (Type u)) (𝟭 (Type u))).app (ULift.{u} Bool) pB := by
    change Sum.inl (ULift.up true) =
      (fullChainRuleTrans (𝟭 (Type u)) (𝟭 (Type u))).app (ULift.{u} Bool)
        (FunctorToTypes.prodMk yB xB)
    rw [fullChainRuleTrans_app_prodMk]; rfl
  obtain ⟨pA, _, hpA_map⟩ := Types.exists_of_isPullback (ht.isPullback m) uA pB hcomm
  have hsnd := congrArg ((Limits.prod.snd : F₁ ⨯ F₂ ⟶ F₂).app (ULift.{u} Bool)) hpA_map
  have hnat := NatTrans.naturality_apply (Limits.prod.snd : F₁ ⨯ F₂ ⟶ F₂) m pA
  have himg : F₂.map m ((Limits.prod.snd : F₁ ⨯ F₂ ⟶ F₂).app PUnit.{u + 1} pA) = xB :=
    hnat.symm.trans (hsnd.trans (FunctorToTypes.prodMk_snd yB xB))
  rcases hq : (Limits.prod.snd : F₁ ⨯ F₂ ⟶ F₂).app PUnit.{u + 1} pA with ⟨⟩ | ⟨⟩
  · rw [hq] at himg; change Sum.inl (ULift.up true) = Sum.inl (ULift.up false) at himg
    exact Bool.noConfusion (congrArg ULift.down (Sum.inl.inj himg))
  · rw [hq] at himg; exact Sum.inr_ne_inl himg

end ChainRuleConstruction

section NaturalityAndCoherence

universe u

private lemma app_congr_elem {F G : Type u ⥤ Type u} {α β : F ⟶ G} (h : α = β)
    (A : Type u) (p : F.obj A) : α.app A p = β.app A p := by rw [h]

private lemma prod_map_prodMk {F₁ F₂ G₁ G₂ : Type u ⥤ Type u} (α : F₁ ⟶ F₂) (β : G₁ ⟶ G₂)
    (A : Type u) (y : F₁.obj A) (x : G₁.obj A) :
    (Limits.prod.map α β).app A (FunctorToTypes.prodMk y x) =
      FunctorToTypes.prodMk (α.app A y) (β.app A x) := by
  let p₀ : (F₁ ⨯ G₁).obj A := FunctorToTypes.prodMk y x
  apply FunctorToTypes.prod_ext'
  · rw [FunctorToTypes.prodMk_fst]; exact (app_congr_elem (Limits.prod.map_fst α β) A p₀).trans
      (by change α.app A ((Limits.prod.fst : F₁ ⨯ G₁ ⟶ F₁).app A p₀) = _; simp [p₀])
  · rw [FunctorToTypes.prodMk_snd]; exact (app_congr_elem (Limits.prod.map_snd α β) A p₀).trans
      (by change β.app A ((Limits.prod.snd : F₁ ⨯ G₁ ⟶ G₁).app A p₀) = _; simp [p₀])

/-- Naturality of `chainRuleApp` in `F` and `G` along taut natural transformations `t : F ⟶ F'`
and `u : G ⟶ G'` (`\label{Thm-ChainRuleNat}`, `Section3.tex`, lines 839–938). -/
theorem chainRuleApp_naturality_taut {F F' G G' : Type u ⥤ Type u}
    [IsTaut F] [IsTaut F'] [IsTaut G] [IsTaut G']
    {t : F ⟶ F'} {u : G ⟶ G'} (ht : IsTautNatTrans t) (hu : IsTautNatTrans u)
    (A : Type u) (y : (delta G).obj (F.obj A)) (x : (delta F).obj A) :
    chainRuleApp F' G' A ((t ◫ deltaMap u hu).app A y, (deltaMap t ht).app A x) =
      (deltaMap (t ◫ u) (ht.hcomp hu)).app A (chainRuleApp F G A (y, x)) := by
  apply delta_ext
  have hy : ((t ◫ deltaMap u hu).app A y).1 =
      u.app (shiftFunctor.obj (F'.obj A)) (G.map (shiftFunctor.map (t.app A)) y.1) := by
    rw [NatTrans.hcomp_app]
    exact (NatTrans.naturality_apply u (shiftFunctor.map (t.app A)) y.1).symm
  have hRHS : ((deltaMap (t ◫ u) (ht.hcomp hu)).app A (chainRuleApp F G A (y, x))).1 =
      u.app (F'.obj (shiftFunctor.obj A))
        (G.map (t.app (shiftFunctor.obj A)) (G.map (chainRuleAuxMap F A x.1) y.1)) := by
    rw [deltaMap_app_val, NatTrans.hcomp_app]
    exact (NatTrans.naturality_apply u (t.app (shiftFunctor.obj A)) _).symm
  rw [chainRuleApp_val, hy, hRHS]
  change G'.map (chainRuleAuxMap F' A (t.app (shiftFunctor.obj A) x.1))
      (u.app (shiftFunctor.obj (F'.obj A)) (G.map (shiftFunctor.map (t.app A)) y.1)) = _
  rw [← NatTrans.naturality_apply u (chainRuleAuxMap F' A (t.app (shiftFunctor.obj A) x.1)),
    ← G.map_comp_apply, shiftFunctor_map_app_comp_chainRuleAuxMap, G.map_comp_apply]

/-- Naturality of `chainRuleTrans` with respect to taut natural transformations `t : F ⟶ F'`
and `u : G ⟶ G'` (`\label{Thm-ChainRuleNat}`, `Section3.tex`, lines 839–857). -/
@[reassoc] theorem chainRuleTrans_naturality {F F' G G' : Type u ⥤ Type u}
    [IsTaut F] [IsTaut F'] [IsTaut G] [IsTaut G']
    {t : F ⟶ F'} {u : G ⟶ G'} (ht : IsTautNatTrans t) (hu : IsTautNatTrans u) :
    Limits.prod.map (t ◫ deltaMap u hu) (deltaMap t ht) ≫ chainRuleTrans F' G' =
      chainRuleTrans F G ≫ deltaMap (t ◫ u) (ht.hcomp hu) := by
  ext A : 2; apply ConcreteCategory.hom_ext; intro p
  obtain ⟨⟨y, x⟩, rfl⟩ :=
    (FunctorToTypes.binaryProductEquiv (F ⋙ delta G) (delta F) A).symm.surjective p
  change (chainRuleTrans F' G').app A
      ((Limits.prod.map (t ◫ deltaMap u hu) (deltaMap t ht)).app A (FunctorToTypes.prodMk y x)) =
    (deltaMap (t ◫ u) (ht.hcomp hu)).app A
      ((chainRuleTrans F G).app A (FunctorToTypes.prodMk y x))
  rw [prod_map_prodMk, chainRuleTrans_app_prodMk, chainRuleTrans_app_prodMk]
  exact chainRuleApp_naturality_taut ht hu A y x

/-- Elementwise associativity of `chainRuleApp` for taut endofunctors `F, G, H`
(`\label{Thm-ChainRuleAssoc}`(1), `Section3.tex`, lines 995–1054). -/
theorem chainRuleApp_assoc (F G H : Type u ⥤ Type u) [IsTaut F] [IsTaut G] [IsTaut H]
    (A : Type u) (z : (delta H).obj (G.obj (F.obj A)))
    (y : (delta G).obj (F.obj A)) (x : (delta F).obj A) :
    chainRuleApp (F ⋙ G) H A (z, chainRuleApp F G A (y, x)) =
      chainRuleApp F (G ⋙ H) A (chainRuleApp G H (F.obj A) (z, y), x) := by
  apply delta_ext
  change H.map (chainRuleAuxMap (F ⋙ G) A (G.map (chainRuleAuxMap F A x.1) y.1)) z.1 =
    H.map (G.map (chainRuleAuxMap F A x.1)) (H.map (chainRuleAuxMap G (F.obj A) y.1) z.1)
  rw [← H.map_comp_apply, chainRuleAuxMap_comp]

/-- Categorical associativity law for `chainRuleTrans` (`\label{Thm-ChainRuleAssoc}`(1),
`Section3.tex`, lines 954–967). -/
theorem chainRuleTrans_assoc (F G H : Type u ⥤ Type u) [IsTaut F] [IsTaut G] [IsTaut H] :
    Limits.prod.map (𝟙 ((F ⋙ G) ⋙ delta H)) (chainRuleTrans F G) ≫ chainRuleTrans (F ⋙ G) H =
      (Limits.prod.associator ((F ⋙ G) ⋙ delta H) (F ⋙ delta G) (delta F)).inv ≫
        Limits.prod.map
          ((PreservesLimitPair.iso ((whiskeringLeft (Type u) (Type u) (Type u)).obj F)
            (G ⋙ delta H) (delta G)).inv ≫ whiskerLeft F (chainRuleTrans G H))
          (𝟙 (delta F)) ≫
        chainRuleTrans F (G ⋙ H) := by
  let W := (whiskeringLeft (Type u) (Type u) (Type u)).obj F
  let isoW := PreservesLimitPair.iso W (G ⋙ delta H) (delta G)
  let P₁ : Type u ⥤ Type u := (F ⋙ G) ⋙ delta H; let P₂ : Type u ⥤ Type u := F ⋙ delta G
  let P₃ : Type u ⥤ Type u := delta F
  ext A : 2; apply ConcreteCategory.hom_ext; intro p
  obtain ⟨⟨z, q⟩, rfl⟩ := (FunctorToTypes.binaryProductEquiv P₁ (P₂ ⨯ P₃) A).symm.surjective p
  obtain ⟨⟨y, x⟩, rfl⟩ := (FunctorToTypes.binaryProductEquiv P₂ P₃ A).symm.surjective q
  change (chainRuleTrans (F ⋙ G) H).app A
      ((Limits.prod.map (𝟙 P₁) (chainRuleTrans F G)).app A
        (FunctorToTypes.prodMk z (FunctorToTypes.prodMk y x))) =
    (chainRuleTrans F (G ⋙ H)).app A
      ((Limits.prod.map (isoW.inv ≫ whiskerLeft F (chainRuleTrans G H)) (𝟙 P₃)).app A
        ((Limits.prod.associator P₁ P₂ P₃).inv.app A
          (FunctorToTypes.prodMk z (FunctorToTypes.prodMk y x))))
  have hAssoc : (Limits.prod.associator P₁ P₂ P₃).inv.app A
      (FunctorToTypes.prodMk (F := P₁) (G := P₂ ⨯ P₃) z
        (FunctorToTypes.prodMk (F := P₂) (G := P₃) y x)) =
      FunctorToTypes.prodMk (FunctorToTypes.prodMk z y) x := by
    let p₀ : (P₁ ⨯ (P₂ ⨯ P₃)).obj A := FunctorToTypes.prodMk z (FunctorToTypes.prodMk y x)
    apply FunctorToTypes.prod_ext'
    · apply FunctorToTypes.prod_ext'
      · have e1 : (Limits.prod.associator P₁ P₂ P₃).inv ≫ Limits.prod.fst ≫ Limits.prod.fst =
            Limits.prod.fst := by simp [Limits.prod.associator_inv]
        rw [FunctorToTypes.prodMk_fst, FunctorToTypes.prodMk_fst]
        exact (app_congr_elem e1 A p₀).trans (FunctorToTypes.prodMk_fst z _)
      · have e2 : (Limits.prod.associator P₁ P₂ P₃).inv ≫ Limits.prod.fst ≫ Limits.prod.snd =
            Limits.prod.snd ≫ Limits.prod.fst := by simp [Limits.prod.associator_inv]
        rw [FunctorToTypes.prodMk_fst, FunctorToTypes.prodMk_snd]
        exact (app_congr_elem e2 A p₀).trans (by
          change (Limits.prod.fst : P₂ ⨯ P₃ ⟶ P₂).app A
            ((Limits.prod.snd : P₁ ⨯ (P₂ ⨯ P₃) ⟶ P₂ ⨯ P₃).app A p₀) = y; simp [p₀])
    · have e3 : (Limits.prod.associator P₁ P₂ P₃).inv ≫ Limits.prod.snd =
          Limits.prod.snd ≫ Limits.prod.snd := by simp [Limits.prod.associator_inv]
      rw [FunctorToTypes.prodMk_snd]; exact (app_congr_elem e3 A p₀).trans (by
        change (Limits.prod.snd : P₂ ⨯ P₃ ⟶ P₃).app A
          ((Limits.prod.snd : P₁ ⨯ (P₂ ⨯ P₃) ⟶ P₂ ⨯ P₃).app A p₀) = x; simp [p₀])
  have hisoW : isoW.inv.app A (FunctorToTypes.prodMk (F := P₁) (G := P₂) z y) =
      FunctorToTypes.prodMk (F := G ⋙ delta H) (G := delta G) (a := F.obj A) z y := by
    let q₀ : (P₁ ⨯ P₂).obj A := FunctorToTypes.prodMk z y
    apply FunctorToTypes.prod_ext'
    · have e1 : isoW.inv ≫ W.map Limits.prod.fst = Limits.prod.fst :=
        (Iso.inv_comp_eq isoW).2 (prodComparison_fst W (G ⋙ delta H) (delta G)).symm
      rw [FunctorToTypes.prodMk_fst]; exact (app_congr_elem e1 A q₀).trans (by simp [q₀])
    · have e2 : isoW.inv ≫ W.map Limits.prod.snd = Limits.prod.snd :=
        (Iso.inv_comp_eq isoW).2 (prodComparison_snd W (G ⋙ delta H) (delta G)).symm
      rw [FunctorToTypes.prodMk_snd]; exact (app_congr_elem e2 A q₀).trans (by simp [q₀])
  rw [prod_map_prodMk, chainRuleTrans_app_prodMk, chainRuleTrans_app_prodMk,
    hAssoc, prod_map_prodMk, chainRuleTrans_app_prodMk]
  have hw : (isoW.inv ≫ whiskerLeft F (chainRuleTrans G H)).app A
        (FunctorToTypes.prodMk (F := P₁) (G := P₂) z y) =
      chainRuleApp G H (F.obj A) (z, y) := by
    change (chainRuleTrans G H).app (F.obj A) (isoW.inv.app A (FunctorToTypes.prodMk z y)) = _
    rw [hisoW, chainRuleTrans_app_prodMk]
  rw [hw]; exact chainRuleApp_assoc F G H A z y x

/-- Elementwise unit law `γ_{Id, F}(y, x) = x` (`\label{Thm-ChainRuleAssoc}`(2), `Section3.tex`,
lines 970–977 and 1061–1073). -/
@[simp] theorem chainRuleApp_id_right (F : Type u ⥤ Type u) [IsTaut F] (A : Type u)
    (y : (delta (𝟭 (Type u))).obj (F.obj A)) (x : (delta F).obj A) :
    chainRuleApp F (𝟭 (Type u)) A (y, x) = x := by
  apply delta_ext; rcases y with ⟨u | ⟨⟩, hy⟩; exacts [False.elim (hy ⟨u, rfl⟩), rfl]
/-- Categorical unit law `chainRuleTrans F (𝟭 (Type u)) = prod.snd`
(`\label{Thm-ChainRuleAssoc}`(2), `Section3.tex`, lines 970–977). -/
@[simp] theorem chainRuleTrans_id_right (F : Type u ⥤ Type u) [IsTaut F] :
    chainRuleTrans F (𝟭 (Type u)) =
      (Limits.prod.snd : (F ⋙ delta (𝟭 (Type u))) ⨯ delta F ⟶ delta F) := by
  ext A : 2; apply ConcreteCategory.hom_ext; intro p
  obtain ⟨⟨y, x⟩, rfl⟩ :=
    (FunctorToTypes.binaryProductEquiv (F ⋙ delta (𝟭 (Type u))) (delta F) A).symm.surjective p
  change (chainRuleTrans F (𝟭 (Type u))).app A (FunctorToTypes.prodMk y x) =
    (Limits.prod.snd : (F ⋙ delta (𝟭 (Type u))) ⨯ delta F ⟶ delta F).app A
      (FunctorToTypes.prodMk y x)
  rw [chainRuleTrans_app_prodMk, chainRuleApp_id_right, FunctorToTypes.prodMk_snd]

/-- Elementwise unit law `γ_{F, Id}(y, x) = y` (`\label{Thm-ChainRuleAssoc}`(3), `Section3.tex`,
lines 980–987 and 1075–1090). -/
@[simp] theorem chainRuleApp_id_left (F : Type u ⥤ Type u) [IsTaut F] (A : Type u)
    (y : (delta F).obj A) (x : (delta (𝟭 (Type u))).obj A) :
    chainRuleApp (𝟭 (Type u)) F A (y, x) = y := by
  apply delta_ext; rcases x with ⟨a | ⟨⟩, hx⟩
  · exact False.elim (hx ⟨a, rfl⟩)
  · have hid : chainRuleAuxMap (𝟭 (Type u)) A (.inr PUnit.unit) = 𝟙 (shiftFunctor.obj A) := by
      ext (b | ⟨⟩) <;> rfl
    exact (congrArg (fun φ ↦ F.map φ y.1) hid).trans
      (ConcreteCategory.congr_hom (F.map_id (shiftFunctor.obj A)) y.1)
/-- Categorical unit law `chainRuleTrans (𝟭 (Type u)) F = prod.fst`
(`\label{Thm-ChainRuleAssoc}`(3), `Section3.tex`, lines 980–987). -/
@[simp] theorem chainRuleTrans_id_left (F : Type u ⥤ Type u) [IsTaut F] :
    chainRuleTrans (𝟭 (Type u)) F =
      (Limits.prod.fst : (𝟭 (Type u) ⋙ delta F) ⨯ delta (𝟭 (Type u)) ⟶ delta F) := by
  ext A : 2; apply ConcreteCategory.hom_ext; intro p
  obtain ⟨⟨y, x⟩, rfl⟩ :=
    (FunctorToTypes.binaryProductEquiv (𝟭 (Type u) ⋙ delta F)
      (delta (𝟭 (Type u))) A).symm.surjective p
  change (chainRuleTrans (𝟭 (Type u)) F).app A (FunctorToTypes.prodMk y x) =
    (Limits.prod.fst : (𝟭 (Type u) ⋙ delta F) ⨯ delta (𝟭 (Type u)) ⟶ delta F).app A
      (FunctorToTypes.prodMk y x)
  rw [chainRuleTrans_app_prodMk, chainRuleApp_id_left, FunctorToTypes.prodMk_fst]

end NaturalityAndCoherence

section NoNaturalSplitting

universe u

private def fin3PermAut (π : Equiv.Perm (Fin 3)) :
    powerFunctor.{0, u} (Fin 3) ≅ powerFunctor.{0, u} (Fin 3) where
  hom := { app := fun _ ↦ ↾fun ψ k ↦ ψ (π k) }
  inv := { app := fun _ ↦ ↾fun ψ k ↦ ψ (π.symm k) }
  hom_inv_id := by ext X ψ; funext k; change ψ (π (π.symm k)) = ψ k; simp
  inv_hom_id := by ext X ψ; funext k; change ψ (π.symm (π k)) = ψ k; simp

private def divPow2Mixed {X : Type u} (x : X) : (delta (dividedPowerFunctor.{u} 2)).obj X :=
  ⟨Quotient.mk _ ![.inl x, .inr PUnit.unit], fun ⟨q₀, hφ⟩ ↦ Quotient.inductionOn' q₀ (fun φ hφ ↦ by
    obtain ⟨τ, hτ⟩ := (dividedPowerFunctor_mk_eq_iff (Sum.inl ∘ φ) ![.inl x, .inr PUnit.unit]).1 hφ
    exact Sum.inl_ne_inr (congrFun hτ 1)) hφ⟩

private lemma divPow2Mixed_inj {X : Type u} {x y : X}
    (h : divPow2Mixed x = divPow2Mixed y) : x = y := by
  obtain ⟨τ, hτ⟩ := (dividedPowerFunctor_mk_eq_iff
    ![(.inl x : X ⊕ PUnit.{u + 1}), .inr PUnit.unit] ![.inl y, .inr PUnit.unit]).1
    (congrArg Subtype.val h)
  have h0 := congrFun hτ 0
  match hτ0 : τ 0 with
  | ⟨0, _⟩ => rw [hτ0] at h0; exact Sum.inl.inj h0
  | ⟨1, _⟩ => rw [hτ0] at h0; exact False.elim (Sum.inr_ne_inl h0)

private lemma eq_divPow2Mixed_or_all_inr {X : Type u}
    (w : (delta (dividedPowerFunctor.{u} 2)).obj X) :
    (∃ x : X, w = divPow2Mixed x) ∨
      w.1 = Quotient.mk _ ![(.inr PUnit.unit : X ⊕ PUnit.{u + 1}), .inr PUnit.unit] := by
  rcases w with ⟨q, hq⟩; refine Quotient.inductionOn' q (fun φ hq ↦ ?_) hq
  rcases h0 : φ 0 with x₀ | ⟨⟩ <;> rcases h1 : φ 1 with x₁ | ⟨⟩
  · exact False.elim (hq ⟨Quotient.mk _ ![x₀, x₁], (dividedPowerFunctor_mk_eq_iff
      (Sum.inl ∘ ![x₀, x₁]) φ).2 ⟨1, funext fun i ↦ by fin_cases i <;> simp [h0, h1]⟩⟩)
  · exact Or.inl ⟨x₀, delta_ext ((dividedPowerFunctor_mk_eq_iff _ _).2
      ⟨1, funext fun i ↦ by fin_cases i <;> simp [h0, h1]⟩)⟩
  · exact Or.inl ⟨x₁, delta_ext ((dividedPowerFunctor_mk_eq_iff _ _).2
      ⟨Equiv.swap 0 1, funext fun i ↦ by fin_cases i <;> simp [h0, h1]⟩)⟩
  · exact Or.inr ((dividedPowerFunctor_mk_eq_iff _ _).2
      ⟨1, funext fun i ↦ by fin_cases i <;> simp [h0, h1]⟩)

/-- Even for fixed `F = dividedPowerFunctor 2`, there is no family of retractions of
`chainRuleTrans F G` natural in taut endofunctors `G` along taut transformations
(`Section3.tex`, lines 1140–1163). -/
theorem no_natural_retraction_chainRuleTrans_in_G :
    ¬ ∃ σ : ∀ (G : Type u ⥤ Type u) [IsTaut G],
        delta (dividedPowerFunctor.{u} 2 ⋙ G) ⟶
          (dividedPowerFunctor.{u} 2 ⋙ delta G) ⨯ delta (dividedPowerFunctor.{u} 2),
      (∀ (G : Type u ⥤ Type u) [IsTaut G],
        chainRuleTrans (dividedPowerFunctor.{u} 2) G ≫ σ G = 𝟙 _) ∧
      (∀ {G G' : Type u ⥤ Type u} [IsTaut G] [IsTaut G'] (u : G ⟶ G') (hu : IsTautNatTrans u),
        deltaMap (𝟙 (dividedPowerFunctor.{u} 2) ◫ u)
            ((isTautNatTrans_id _).hcomp hu) ≫ σ G' =
          σ G ≫ Limits.prod.map (𝟙 (dividedPowerFunctor.{u} 2) ◫ deltaMap u hu)
            (𝟙 (delta (dividedPowerFunctor.{u} 2)))) := by
  rintro ⟨σ, hret, hnatG⟩
  let F := dividedPowerFunctor.{u} 2; let G := powerFunctor.{0, u} (Fin 3)
  let X := ULift.{u} (Fin 3); let d (k : Fin 3) : (delta F).obj X := divPow2Mixed (ULift.up k)
  let z : (delta (F ⋙ G)).obj X :=
    ⟨fun k ↦ (d k).1, fun ⟨ψ, hψ⟩ ↦ (d 0).2 ⟨ψ 0, congrFun hψ 0⟩⟩
  let sndProj : (F ⋙ delta G) ⨯ delta F ⟶ delta F := Limits.prod.snd
  let w : (delta F).obj X := sndProj.app X ((σ G).app X z)
  have hw_not_inr :
      w.1 ≠ Quotient.mk _ ![(.inr PUnit.unit : X ⊕ PUnit.{u + 1}), .inr PUnit.unit] := by
    intro hstar; let g : X ⟶ X := ↾fun _ ↦ ULift.up 0
    let yStar : (F ⋙ delta G).obj X :=
      ⟨fun _ ↦ .inr PUnit.unit, fun ⟨ψ, hψ⟩ ↦ Sum.inl_ne_inr (congrFun hψ 0)⟩
    have hgz : (delta (F ⋙ G)).map g z = chainRuleApp F G X (yStar, d 0) :=
      delta_ext (funext fun k ↦ (dividedPowerFunctor_mk_eq_iff _ _).2
        ⟨1, funext fun i ↦ by fin_cases i <;> rfl⟩)
    have h1 := NatTrans.naturality_apply (σ G ≫ sndProj) g z
    change sndProj.app X ((σ G).app X ((delta (F ⋙ G)).map g z)) = (delta F).map g w at h1
    let p₀ : ((F ⋙ delta G) ⨯ delta F).obj X := FunctorToTypes.prodMk yStar (d 0)
    have hret0 : (σ G).app X ((chainRuleTrans F G).app X p₀) = p₀ := app_congr_elem (hret G) X p₀
    rw [hgz, ← chainRuleTrans_app_prodMk, hret0, FunctorToTypes.prodMk_snd] at h1
    have hmapStar : ((delta F).map g w).1 =
        Quotient.mk _ ![(.inr PUnit.unit : X ⊕ PUnit.{u + 1}), .inr PUnit.unit] := by
      change F.map (shiftFunctor.map g) w.1 = _; rw [hstar]
      exact (dividedPowerFunctor_mk_eq_iff _ _).2 ⟨1, funext fun i ↦ by fin_cases i <;> rfl⟩
    obtain ⟨τ, hτ⟩ := (dividedPowerFunctor_mk_eq_iff _ _).1
      (hmapStar ▸ congrArg Subtype.val h1.symm)
    have hτ0 := congrFun hτ 0
    match h0 : τ 0 with
    | ⟨0, _⟩ => rw [h0] at hτ0; exact Sum.inr_ne_inl hτ0
    | ⟨1, _⟩ => rw [h0] at hτ0; exact Sum.inr_ne_inl hτ0
  obtain ⟨⟨k₀⟩, hk₀⟩ := (eq_divPow2Mixed_or_all_inr w).resolve_right hw_not_inr
  let π : Equiv.Perm (Fin 3) := Equiv.swap k₀ (k₀ + 1)
  let fπ : X ⟶ X := ↾fun x ↦ ULift.up (π x.down); let uπ : G ⟶ G := (fin3PermAut π).hom
  have huπ : IsTautNatTrans uπ := IsTautNatTrans.of_isIso uπ
  let zπ : (delta (F ⋙ G)).obj X :=
    ⟨fun k ↦ (d (π k)).1, fun ⟨ψ, hψ⟩ ↦ (d (π 0)).2 ⟨ψ 0, congrFun hψ 0⟩⟩
  have hz_fπ : (delta (F ⋙ G)).map fπ z = zπ :=
    delta_ext (funext fun k ↦ (dividedPowerFunctor_mk_eq_iff _ _).2
      ⟨1, funext fun i ↦ by fin_cases i <;> rfl⟩)
  have hz_uπ : (deltaMap (𝟙 F ◫ uπ) ((isTautNatTrans_id F).hcomp huπ)).app X z = zπ := by
    apply delta_ext; rw [deltaMap_app_val, NatTrans.hcomp_app]; funext k
    change F.map (𝟙 _) (d (π k)).1 = (d (π k)).1; rw [F.map_id]; rfl
  have hway1 : sndProj.app X ((σ G).app X zπ) = w := by
    rw [← hz_uπ]
    have hmap_snd : Limits.prod.map (𝟙 F ◫ deltaMap uπ huπ) (𝟙 (delta F)) ≫ sndProj = sndProj := by
      simp [sndProj]
    exact (congrArg (sndProj.app X) (app_congr_elem (hnatG uπ huπ) X z)).trans
      (app_congr_elem hmap_snd X ((σ G).app X z))
  have hway2 : sndProj.app X ((σ G).app X zπ) = (delta F).map fπ w := by
    rw [← hz_fπ]; exact NatTrans.naturality_apply (σ G ≫ sndProj) fπ z
  have hfix : (delta F).map fπ (divPow2Mixed (ULift.up k₀)) = divPow2Mixed (ULift.up k₀) := by
    rw [← hk₀]; exact hway2.symm.trans hway1
  have hmap_k0 : (delta F).map fπ (divPow2Mixed (ULift.up k₀)) =
      divPow2Mixed (ULift.up (π k₀)) :=
    delta_ext ((dividedPowerFunctor_mk_eq_iff _ _).2 ⟨1, funext fun i ↦ by fin_cases i <;> rfl⟩)
  have hswap : Equiv.swap k₀ (k₀ + 1) k₀ = k₀ :=
    ULift.up.inj (divPow2Mixed_inj (hmap_k0.symm.trans hfix))
  rw [Equiv.swap_apply_left] at hswap; fin_cases k₀ <;> revert hswap <;> decide

/-- Global non-splitting theorem (`Section3.tex`, lines 1162–1163): there is no family of
retractions of `chainRuleTrans F G` natural in taut endofunctors `F` and `G`. -/
theorem no_natural_retraction_chainRuleTrans :
    ¬ ∃ σ : ∀ (F G : Type u ⥤ Type u) [IsTaut F] [IsTaut G],
        delta (F ⋙ G) ⟶ (F ⋙ delta G) ⨯ delta F,
      (∀ (F G : Type u ⥤ Type u) [IsTaut F] [IsTaut G],
        chainRuleTrans F G ≫ σ F G = 𝟙 _) ∧
      (∀ {F F' G G' : Type u ⥤ Type u} [IsTaut F] [IsTaut F'] [IsTaut G] [IsTaut G']
          (t : F ⟶ F') (ht : IsTautNatTrans t) (u : G ⟶ G') (hu : IsTautNatTrans u),
        deltaMap (t ◫ u) (ht.hcomp hu) ≫ σ F' G' =
          σ F G ≫ Limits.prod.map (t ◫ deltaMap u hu) (deltaMap t ht)) := by
  rintro ⟨σ, hret, hnat⟩
  refine no_natural_retraction_chainRuleTrans_in_G.{u}
    ⟨fun G _ ↦ σ (dividedPowerFunctor.{u} 2) G, fun G _ ↦ hret (dividedPowerFunctor.{u} 2) G,
     fun {G G'} _ _ u hu ↦ ?_⟩
  simpa [deltaMap_id] using hnat (𝟙 (dividedPowerFunctor.{u} 2)) (isTautNatTrans_id _) u hu

end NoNaturalSplitting

end Papers.arxiv_2407_21129
