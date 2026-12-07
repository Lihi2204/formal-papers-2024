module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose Luis Castiglioni, Rodolfo
   Ertola-Biraben, "Assume-guarantee contract algebras are dp-algebras", arXiv:2402.12514 (v3),
   https://arxiv.org/abs/2402.12514. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Adjunction.Basic
public import Papers.arxiv_2402_12514.CategoricalEquivalence

/-!
# Augmented Stone Algebras, Heyting Structure on Contracts, and Adjunctions

This module formalizes Section 6 (`\label{FS}`, `AGCs_are_dps.tex:656-679`,
*A comparison with recent work*) of Castiglioni and Ertola-Biraben,
*Assume-guarantee contract algebras are dp-algebras* (`arXiv:2402.12514v3`):

1. **Heyting algebra structure on contract algebras and 3dp- and c3dp-algebras**:
   `ContractAlgebra.instHeytingAlgebra` with Heyting implication
   `(a, b) ⇨ (c, d) = ((c ⊓ aᶜ) ⊔ (b ⊓ dᶜ), bᶜ ⊔ d)` and complement `(a, b)ᶜ = (b, bᶜ)`,
   satisfying Stone's equation `cᶜ ⊔ cᶜᶜ = ⊤` and having `ContractAlgebra.center = (⊤, ⊤)` as its
   minimum dense element (`cᶜᶜ = ⊤ ↔ ContractAlgebra.center ≤ c`), together with the canonical
   Heyting algebra structure `ThreeValuedDPAlgebra.toHeytingAlgebra` on any 3dp- or c3dp-algebra.
2. **Augmented Stone algebras (`AugmentedStoneAlgebra`)**:
   bounded distributive lattices with a meet-pseudocomplement `pneg` satisfying Stone's equation
   `¬a ⊔ ¬¬a = ⊤` and a minimum dense element `center` (`¬center = ⊥` and
   `¬¬a = ⊤ → center ≤ a`), together with the canonical forgetful instance
   `C3DPAlgebra.toAugmentedStoneAlgebra`.
3. **The Boolean algebras `Clos A` and `AugLowerIdeal A` (`A⁺ = [γ)`) and their isomorphism**:
   the Stonean skeleton `Clos A = {a ∈ A | ¬¬a = a}` of complemented elements
   (`AugmentedStoneAlgebra.mem_clos_iff_isCompl`), the principal lower ideal
   `AugLowerIdeal A = {a ∈ A | a ≤ γ}` with Boolean complement `Na = ¬a ⊓ γ`, and the Boolean
   order isomorphism `augLowerIdealOrderIsoClos : AugLowerIdeal A ≃o Clos A` sending `a ↦ ¬¬a` with
   inverse `b ↦ b ⊓ γ`.
4. **The category `AugStoneAlg`, functors `𝒞`, `( )⁺`, `Clos`, `U`, and adjunctions**:
   the bundled category `AugStoneAlg`, the functors `augContractFunctor` (`𝒞 : BoolAlg ⥤
   AugStoneAlg`), `augLowerIdealFunctor` (`( )⁺ : AugStoneAlg ⥤ BoolAlg`), `closFunctor`
   (`Clos : AugStoneAlg ⥤ BoolAlg`), and `forgetToAugStoneFunctor` (`U : C3DPAlg ⥤ AugStoneAlg`),
   the natural isomorphism `augLowerIdealFunctorIsoClosFunctor : ( )⁺ ≅ Clos`, the adjunctions
   `augContractAdjLowerIdeal : 𝒞 ⊣ ( )⁺` and `augContractAdjClos : 𝒞 ⊣ Clos`, the commutative
   diagram `augContractFunctor_eq` (`𝒞 = C ⋙ U`) and `forgetToAugStoneNatIso` (`U ≅ ( )⁻ ⋙ 𝒞`),
   and the composite adjunctions `forgetToAugStoneAdjLowerIdeal : U ⊣ ( )⁺ ⋙ C` and
   `forgetToAugStoneAdjClos : U ⊣ Clos ⋙ C`.

## Main declarations

- `Papers.«arxiv-2402.12514».ContractAlgebra.instHeytingAlgebra`,
  `Papers.«arxiv-2402.12514».ContractAlgebra.compl_sup_compl_compl`,
  `Papers.«arxiv-2402.12514».ContractAlgebra.compl_compl_eq_top_iff`,
  `Papers.«arxiv-2402.12514».ThreeValuedDPAlgebra.toHeytingAlgebra`: Stone Heyting algebra
  structure and minimum dense element `(⊤, ⊤)` on `ContractAlgebra B` and any 3dp-algebra.
- `Papers.«arxiv-2402.12514».AugmentedStoneAlgebra`,
  `Papers.«arxiv-2402.12514».C3DPAlgebra.toAugmentedStoneAlgebra`,
  `Papers.«arxiv-2402.12514».ContractAlgebra.instAugmentedStoneAlgebra`,
  `Papers.«arxiv-2402.12514».nontrivial_augmentedStoneAlgebra_contractAlgebra_bool`: augmented Stone
  algebras and non-vacuity witness.
- `Papers.«arxiv-2402.12514».Clos`, `Papers.«arxiv-2402.12514».Clos.instBooleanAlgebra`,
  `Papers.«arxiv-2402.12514».AugLowerIdeal`,
  `Papers.«arxiv-2402.12514».AugLowerIdeal.instBooleanAlgebra`,
  `Papers.«arxiv-2402.12514».augLowerIdealOrderIsoClos`: `Clos(A)`, `A⁺ = [γ)`, and `A⁺ ≃o Clos(A)`.
- `Papers.«arxiv-2402.12514».AugStoneHom`, `Papers.«arxiv-2402.12514».AugStoneAlg`,
  `Papers.«arxiv-2402.12514».augContractFunctor`, `Papers.«arxiv-2402.12514».augLowerIdealFunctor`,
  `Papers.«arxiv-2402.12514».closFunctor`, `Papers.«arxiv-2402.12514».forgetToAugStoneFunctor`,
  `Papers.«arxiv-2402.12514».augLowerIdealFunctorIsoClosFunctor`,
  `Papers.«arxiv-2402.12514».augContractAdjLowerIdeal`,
  `Papers.«arxiv-2402.12514».augContractAdjClos`,
  `Papers.«arxiv-2402.12514».augContractFunctor_eq`,
  `Papers.«arxiv-2402.12514».forgetToAugStoneNatIso`,
  `Papers.«arxiv-2402.12514».lowerIdealAdjContract`,
  `Papers.«arxiv-2402.12514».forgetToAugStoneAdjLowerIdeal`,
  `Papers.«arxiv-2402.12514».forgetToAugStoneAdjClos`: category, functors, and adjunctions.

## Source correspondence

- Heyting structure on `C(B)` and c3dp-algebras (`AGCs_are_dps.tex:658, 667`):
  `ContractAlgebra.himp`, `ContractAlgebra.instHeytingAlgebra`,
  `ContractAlgebra.compl_sup_compl_compl`, `ContractAlgebra.compl_compl_eq_top_iff`,
  `ThreeValuedDPAlgebra.toHeytingAlgebra`.
- Augmented Stone algebras `aS` (`AGCs_are_dps.tex:658-660`):
  `AugmentedStoneAlgebra`, `AugmentedStoneAlgebra.IsDense`,
  `AugmentedStoneAlgebra.isDense_iff_center_le`, `C3DPAlgebra.toAugmentedStoneAlgebra`,
  `ContractAlgebra.instAugmentedStoneAlgebra`,
  `nontrivial_augmentedStoneAlgebra_contractAlgebra_bool`.
- `Clos(A)`, `[γ) = A⁺`, and `A⁺ ≃o Clos(A)` (`AGCs_are_dps.tex:661-664`):
  `AugmentedStoneAlgebra.mem_clos_iff_isCompl`, `Clos`, `Clos.instBooleanAlgebra`,
  `AugLowerIdeal`, `AugLowerIdeal.instBooleanAlgebra`, `augLowerIdealOrderIsoClos`.
- Functors `𝒞`, `Clos`, `( )⁺`, `U`, commutative diagram, and adjunctions
  (`AGCs_are_dps.tex:660-678`):
  `AugStoneHom`, `AugStoneAlg`, `augContractFunctor`, `augLowerIdealFunctor`, `closFunctor`,
  `forgetToAugStoneFunctor`, `augLowerIdealFunctorIsoClosFunctor`, `augContractAdjLowerIdeal`,
  `augContractAdjClos`, `augContractFunctor_eq`, `forgetToAugStoneNatIso`,
  `lowerIdealAdjContract`, `forgetToAugStoneAdjLowerIdeal`, `forgetToAugStoneAdjClos`.
-/

@[expose] public section

namespace Papers.arxiv_2402_12514

open CategoryTheory

universe u v w

/-! ### Heyting Algebra Structure on Contract Algebras and 3dp- and c3dp-Algebras -/

namespace ContractAlgebra

variable {B : Type u} [BooleanAlgebra B]

/-- Heyting implication `(a, b) ⇨ (c, d) = ((c ⊓ aᶜ) ⊔ (b ⊓ dᶜ), bᶜ ⊔ d)` on
`ContractAlgebra B`. -/
def himp (c₁ c₂ : ContractAlgebra B) : ContractAlgebra B where
  assumption := (c₂.assumption ⊓ c₁.assumptionᶜ) ⊔ (c₁.guarantee ⊓ c₂.guaranteeᶜ)
  guarantee := c₁.guaranteeᶜ ⊔ c₂.guarantee
  sup_eq_top := by
    have hcompl : (c₁.guaranteeᶜ ⊔ c₂.guarantee)ᶜ = c₁.guarantee ⊓ c₂.guaranteeᶜ := by
      rw [compl_sup, compl_compl]
    rw [sup_assoc, ← hcompl, compl_sup_eq_top, sup_top_eq]

instance instHImp : HImp (ContractAlgebra B) := ⟨himp⟩
instance instCompl : Compl (ContractAlgebra B) := ⟨pneg⟩

@[simp, grind =] theorem himp_assumption (c₁ c₂ : ContractAlgebra B) :
    (c₁ ⇨ c₂).assumption = (c₂.assumption ⊓ c₁.assumptionᶜ) ⊔ (c₁.guarantee ⊓ c₂.guaranteeᶜ) := rfl
@[simp, grind =] theorem himp_guarantee (c₁ c₂ : ContractAlgebra B) :
    (c₁ ⇨ c₂).guarantee = c₁.guaranteeᶜ ⊔ c₂.guarantee := rfl
@[simp, grind =] theorem compl_eq_pneg (c : ContractAlgebra B) : cᶜ = c.pneg := rfl

/-- Defining adjunction `c₁ ≤ c₂ ⇨ c₃ ↔ c₁ ⊓ c₂ ≤ c₃` for Heyting implication on `C(B)`. -/
theorem le_himp_iff (c₁ c₂ c₃ : ContractAlgebra B) : c₁ ≤ c₂ ⇨ c₃ ↔ c₁ ⊓ c₂ ≤ c₃ := by
  rw [le_iff, le_iff]
  simp only [himp_assumption, himp_guarantee, inf_assumption, inf_guarantee]
  constructor
  · rintro ⟨ha, hg⟩
    refine ⟨?_, ?_⟩
    · calc
        c₃.assumption = (c₃.assumption ⊓ c₂.assumptionᶜ) ⊔ (c₃.assumption ⊓ c₂.assumption) := by
          rw [← inf_sup_left, compl_sup_eq_top, inf_top_eq]
        _ ≤ c₁.assumption ⊔ c₂.assumption := sup_le_sup (le_sup_left.trans ha) inf_le_right
    · calc
        c₁.guarantee ⊓ c₂.guarantee ≤ (c₂.guaranteeᶜ ⊔ c₃.guarantee) ⊓ c₂.guarantee :=
          inf_le_inf_right _ hg
        _ = (c₂.guaranteeᶜ ⊓ c₂.guarantee) ⊔ (c₃.guarantee ⊓ c₂.guarantee) := inf_sup_right _ _ _
        _ ≤ c₃.guarantee := by rw [compl_inf_eq_bot, bot_sup_eq]; exact inf_le_left
  · rintro ⟨ha, hg⟩
    have hg' : c₁.guarantee ≤ c₂.guaranteeᶜ ⊔ c₃.guarantee := by
      calc
        c₁.guarantee = (c₁.guarantee ⊓ c₂.guaranteeᶜ) ⊔ (c₁.guarantee ⊓ c₂.guarantee) := by
          rw [← inf_sup_left, compl_sup_eq_top, inf_top_eq]
        _ ≤ c₂.guaranteeᶜ ⊔ c₃.guarantee := sup_le_sup inf_le_right hg
    refine ⟨sup_le ?_ ?_, hg'⟩
    · calc
        c₃.assumption ⊓ c₂.assumptionᶜ ≤ (c₁.assumption ⊔ c₂.assumption) ⊓ c₂.assumptionᶜ :=
          inf_le_inf_right _ ha
        _ = (c₁.assumption ⊓ c₂.assumptionᶜ) ⊔ (c₂.assumption ⊓ c₂.assumptionᶜ) :=
          inf_sup_right _ _ _
        _ ≤ c₁.assumption := by rw [inf_compl_eq_bot, sup_bot_eq]; exact inf_le_left
    · have h := compl_le_compl hg'
      rw [compl_sup, compl_compl] at h
      exact h.trans c₁.compl_guarantee_le_assumption

theorem himp_bot (c : ContractAlgebra B) : c ⇨ ⊥ = cᶜ := by
  ext
  · change (⊤ ⊓ c.assumptionᶜ) ⊔ (c.guarantee ⊓ ⊥ᶜ) = c.guarantee
    rw [top_inf_eq, compl_bot, inf_top_eq, sup_eq_right]; exact c.compl_assumption_le_guarantee
  · exact sup_bot_eq _

/-- For any Boolean algebra `B`, `ContractAlgebra B` is a Heyting algebra with implication
`(a, b) ⇨ (c, d) = ((c ⊓ aᶜ) ⊔ (b ⊓ dᶜ), bᶜ ⊔ d)` and pseudocomplement `(a, b)ᶜ = (b, bᶜ)`. -/
instance instHeytingAlgebra : HeytingAlgebra (ContractAlgebra B) where
  himp := himp
  le_himp_iff := le_himp_iff
  compl := pneg
  himp_bot := himp_bot

/-- `ContractAlgebra B` is a Stone Heyting algebra: `cᶜ ⊔ cᶜᶜ = ⊤` for every contract `c`. -/
@[grind =] theorem compl_sup_compl_compl (c : ContractAlgebra B) : cᶜ ⊔ cᶜᶜ = ⊤ :=
  DoubleStoneAlgebra.pcompl_sup_pcompl_pcompl c

/-- In `ContractAlgebra B`, an element `c` is dense (`cᶜᶜ = ⊤`) if and only if
`ContractAlgebra.center ≤ c`, showing that `center = (⊤, ⊤)` is the minimum dense element. -/
theorem compl_compl_eq_top_iff (c : ContractAlgebra B) :
    cᶜᶜ = ⊤ ↔ (center : ContractAlgebra B) ≤ c := by
  rw [ContractAlgebra.ext_iff, le_iff]; simp

end ContractAlgebra

namespace ThreeValuedDPAlgebra

variable {A : Type u} [ThreeValuedDPAlgebra A]
open DoubleStoneAlgebra

/-- Explicit Heyting implication `a ⇨ b = (b ⊔ Da) ⊓ (¬a ⊔ ¬¬b)` in any three-valued dp-algebra. -/
def himp (a b : A) : A := (b ⊔ dpcompl a) ⊓ (pcompl a ⊔ pcompl (pcompl b))

/-- Defining adjunction `c ≤ a ⇨ b ↔ c ⊓ a ≤ b` for `ThreeValuedDPAlgebra.himp`. -/
theorem le_himp_iff (c a b : A) : c ≤ himp a b ↔ c ⊓ a ≤ b := by
  unfold himp
  constructor
  · intro h
    have h₁ : c ⊓ a ≤ b ⊔ (a ⊓ dpcompl a) := by
      calc
        c ⊓ a ≤ (b ⊔ dpcompl a) ⊓ a := inf_le_inf_right a (h.trans inf_le_left)
        _ = (b ⊓ a) ⊔ (dpcompl a ⊓ a) := inf_sup_right _ _ _
        _ ≤ b ⊔ (a ⊓ dpcompl a) := by
          rw [inf_comm (dpcompl a) a]; exact sup_le_sup_right inf_le_left _
    have h₂ : c ⊓ a ≤ pcompl (pcompl b) := by
      calc
        c ⊓ a ≤ (pcompl a ⊔ pcompl (pcompl b)) ⊓ a := inf_le_inf_right a (h.trans inf_le_right)
        _ = (pcompl a ⊓ a) ⊔ (pcompl (pcompl b) ⊓ a) := inf_sup_right _ _ _
        _ ≤ pcompl (pcompl b) := by rw [pcompl_inf_eq_bot, bot_sup_eq]; exact inf_le_left
    have h₃ : (a ⊓ dpcompl a) ⊓ pcompl (pcompl b) ≤ b := by
      calc
        (a ⊓ dpcompl a) ⊓ pcompl (pcompl b) ≤ (b ⊔ pcompl b) ⊓ pcompl (pcompl b) :=
          inf_le_inf_right _ (RegularDoubleStoneAlgebra.inf_dpcompl_le_sup_pcompl a b)
        _ = (b ⊓ pcompl (pcompl b)) ⊔ (pcompl b ⊓ pcompl (pcompl b)) := inf_sup_right _ _ _
        _ ≤ b := by rw [inf_pcompl_eq_bot, sup_bot_eq]; exact inf_le_left
    calc
      c ⊓ a ≤ (b ⊔ (a ⊓ dpcompl a)) ⊓ pcompl (pcompl b) := le_inf h₁ h₂
      _ = (b ⊓ pcompl (pcompl b)) ⊔ ((a ⊓ dpcompl a) ⊓ pcompl (pcompl b)) := inf_sup_right _ _ _
      _ ≤ b := sup_le inf_le_left h₃
  · intro h
    refine le_inf ?_ ?_
    · calc
        c ≤ (c ⊔ dpcompl a) ⊓ (a ⊔ dpcompl a) := by
          rw [sup_dpcompl_eq_top, inf_top_eq]; exact le_sup_left
        _ = (c ⊓ a) ⊔ dpcompl a := (sup_inf_right _ _ _).symm
        _ ≤ b ⊔ dpcompl a := sup_le_sup_right h _
    · have hpp : pcompl (pcompl c) ⊓ pcompl (pcompl a) ≤ pcompl (pcompl b) := by
        rw [← pcompl_pcompl_inf]; exact pcompl_antitone (pcompl_antitone h)
      calc
        c ≤ (pcompl a ⊔ pcompl (pcompl c)) ⊓ (pcompl a ⊔ pcompl (pcompl a)) := by
          rw [pcompl_sup_pcompl_pcompl, inf_top_eq]; exact (le_pcompl_pcompl c).trans le_sup_right
        _ = pcompl a ⊔ (pcompl (pcompl c) ⊓ pcompl (pcompl a)) := (sup_inf_left _ _ _).symm
        _ ≤ pcompl a ⊔ pcompl (pcompl b) := sup_le_sup_left hpp _

/-- Every three-valued dp-algebra (and in particular every c3dp-algebra) has an underlying
Heyting algebra structure with implication `a ⇨ b = (b ⊔ Da) ⊓ (¬a ⊔ ¬¬b)` and pseudocomplement
`¬a`. -/
@[instance_reducible]
def toHeytingAlgebra : HeytingAlgebra A where
  himp := himp
  le_himp_iff := le_himp_iff
  compl := pcompl
  himp_bot a := by
    unfold himp
    rw [bot_sup_eq, pcompl_bot, pcompl_top, sup_bot_eq, inf_eq_right]
    calc
      pcompl a = pcompl a ⊓ (a ⊔ dpcompl a) := by rw [sup_dpcompl_eq_top, inf_top_eq]
      _ = (pcompl a ⊓ a) ⊔ (pcompl a ⊓ dpcompl a) := inf_sup_left _ _ _
      _ ≤ dpcompl a := by rw [pcompl_inf_eq_bot, bot_sup_eq]; exact inf_le_right

end ThreeValuedDPAlgebra

/-! ### Augmented Stone Algebras -/

/-- An augmented Stone algebra is a bounded distributive lattice `(A, ⊓, ⊔, ⊥, ⊤)` equipped with a
meet-pseudocomplement `pneg` (`¬a`) satisfying Stone's equation `¬a ⊔ ¬¬a = ⊤` and a minimum dense
element `center` (`γ` or `e`) satisfying `¬center = ⊥` and `¬¬a = ⊤ → center ≤ a`. -/
@[ext]
class AugmentedStoneAlgebra (A : Type u) extends DistribLattice A, BoundedOrder A where
  /-- Meet-pseudocomplement `¬a`: the greatest `b` such that `a ⊓ b = ⊥`. -/
  pneg : A → A
  /-- Minimum dense element `center` (`γ` or `e`). -/
  center : A
  /-- Defining adjunction of the meet-pseudocomplement: `a ⊓ b = ⊥ ↔ b ≤ ¬a`. -/
  inf_eq_bot_iff_le_pneg : ∀ a b : A, a ⊓ b = ⊥ ↔ b ≤ pneg a
  /-- Stone equation: `¬a ⊔ ¬¬a = ⊤`. -/
  stone : ∀ a : A, pneg a ⊔ pneg (pneg a) = ⊤
  /-- The constant `center` is dense (`¬center = ⊥`). -/
  pneg_center : pneg center = ⊥
  /-- Minimality of `center` among dense elements: if `¬¬a = ⊤`, then `center ≤ a`. -/
  center_le_of_isDense : ∀ a : A, pneg (pneg a) = ⊤ → center ≤ a

namespace AugmentedStoneAlgebra

variable {A : Type u} [AugmentedStoneAlgebra A]

attribute [local simp, local grind =] AugmentedStoneAlgebra.stone AugmentedStoneAlgebra.pneg_center

@[simp, grind =] theorem inf_pneg_self (a : A) : a ⊓ pneg a = ⊥ :=
  (inf_eq_bot_iff_le_pneg a (pneg a)).mpr le_rfl
@[simp, grind =] theorem pneg_inf_self (a : A) : pneg a ⊓ a = ⊥ := by rw [inf_comm, inf_pneg_self]
theorem le_pneg_iff_inf_eq_bot {a b : A} : b ≤ pneg a ↔ a ⊓ b = ⊥ :=
  (inf_eq_bot_iff_le_pneg a b).symm
theorem le_pneg_comm {a b : A} : a ≤ pneg b ↔ b ≤ pneg a := by
  rw [le_pneg_iff_inf_eq_bot, inf_comm, le_pneg_iff_inf_eq_bot]
theorem le_pneg_pneg (a : A) : a ≤ pneg (pneg a) := le_pneg_comm.mp le_rfl
theorem pneg_antitone : Antitone (pneg : A → A) :=
  fun _ _ hab ↦ le_pneg_comm.mp (hab.trans (le_pneg_pneg _))
@[simp, grind =] theorem pneg_bot : pneg (⊥ : A) = ⊤ :=
  top_unique ((inf_eq_bot_iff_le_pneg ⊥ ⊤).mp (bot_inf_eq ⊤))
@[simp, grind =] theorem pneg_top : pneg (⊤ : A) = ⊥ :=
  (top_inf_eq (pneg ⊤)).symm.trans (inf_pneg_self ⊤)
@[simp, grind =] theorem pneg_pneg_pneg (a : A) : pneg (pneg (pneg a)) = pneg a :=
  le_antisymm (pneg_antitone (le_pneg_pneg a)) (le_pneg_pneg (pneg a))
@[grind =] theorem pneg_pneg_center : pneg (pneg (center : A)) = ⊤ := by
  rw [pneg_center, pneg_bot]
@[simp, grind =] theorem pneg_pneg_sup_pneg (a : A) : pneg (pneg a) ⊔ pneg a = ⊤ := by
  rw [sup_comm, stone]

/-- First De Morgan law for the meet-pseudocomplement: `¬(a ⊔ b) = ¬a ⊓ ¬b`. -/
theorem pneg_sup (a b : A) : pneg (a ⊔ b) = pneg a ⊓ pneg b := by
  refine le_antisymm (le_inf (pneg_antitone le_sup_left) (pneg_antitone le_sup_right)) ?_
  rw [le_pneg_iff_inf_eq_bot, inf_sup_right, ← le_bot_iff]
  exact sup_le ((inf_le_inf_left a inf_le_left).trans_eq (inf_pneg_self a))
    ((inf_le_inf_left b inf_le_right).trans_eq (inf_pneg_self b))

/-- Second De Morgan law in an augmented Stone algebra: `¬(a ⊓ b) = ¬a ⊔ ¬b`. -/
theorem pneg_inf (a b : A) : pneg (a ⊓ b) = pneg a ⊔ pneg b := by
  refine le_antisymm ?_ (sup_le (pneg_antitone inf_le_left) (pneg_antitone inf_le_right))
  have h1 : a ⊓ (b ⊓ pneg (a ⊓ b)) = ⊥ := by rw [← inf_assoc, inf_pneg_self]
  have h2 : b ⊓ pneg (a ⊓ b) ≤ pneg a := (inf_eq_bot_iff_le_pneg a _).mp h1
  have h3 : b ⊓ (pneg (a ⊓ b) ⊓ pneg (pneg a)) = ⊥ := by
    rw [← le_bot_iff, ← inf_assoc]
    exact (inf_le_inf_right _ h2).trans (inf_pneg_self (pneg a)).le
  have h4 : pneg (a ⊓ b) ⊓ pneg (pneg a) ≤ pneg b := (inf_eq_bot_iff_le_pneg b _).mp h3
  calc
    pneg (a ⊓ b) = pneg (a ⊓ b) ⊓ (pneg a ⊔ pneg (pneg a)) := by rw [stone, inf_top_eq]
    _ = (pneg (a ⊓ b) ⊓ pneg a) ⊔ (pneg (a ⊓ b) ⊓ pneg (pneg a)) := inf_sup_left _ _ _
    _ ≤ pneg a ⊔ pneg b := sup_le_sup inf_le_right h4

/-- Double meet-pseudocomplement distributes over meet: `¬¬(a ⊓ b) = ¬¬a ⊓ ¬¬b`. -/
theorem pneg_pneg_inf (a b : A) : pneg (pneg (a ⊓ b)) = pneg (pneg a) ⊓ pneg (pneg b) := by
  rw [pneg_inf, pneg_sup]

/-- Double meet-pseudocomplement distributes over join: `¬¬(a ⊔ b) = ¬¬a ⊔ ¬¬b`. -/
theorem pneg_pneg_sup (a b : A) : pneg (pneg (a ⊔ b)) = pneg (pneg a) ⊔ pneg (pneg b) := by
  rw [pneg_sup, pneg_inf]

/-- An element `a` of an augmented Stone algebra is dense if `¬¬a = ⊤`. -/
def IsDense (a : A) : Prop := pneg (pneg a) = ⊤

/-- An element `a` is dense if and only if `¬a = ⊥`. -/
theorem isDense_iff_pneg_eq_bot {a : A} : IsDense a ↔ pneg a = ⊥ := by
  unfold IsDense
  exact ⟨fun h ↦ by rw [← pneg_pneg_pneg a, h, pneg_top], fun h ↦ by rw [h, pneg_bot]⟩

/-- The constant `center` is dense. -/
theorem isDense_center : IsDense (center : A) := pneg_pneg_center

/-- An element `a` is dense if and only if `center ≤ a`. -/
theorem isDense_iff_center_le {a : A} : IsDense a ↔ (center : A) ≤ a := by
  refine ⟨center_le_of_isDense a, fun h ↦ ?_⟩
  rw [isDense_iff_pneg_eq_bot, ← le_bot_iff, ← pneg_center (A := A)]; exact pneg_antitone h

/-- For every `a : A`, `a ⊔ ¬a` is dense. -/
theorem isDense_sup_pneg (a : A) : IsDense (a ⊔ pneg a) := by
  rw [isDense_iff_pneg_eq_bot, pneg_sup, inf_pneg_self]

/-- In any augmented Stone algebra, `center ≤ a ⊔ ¬a` for every `a : A`. -/
theorem center_le_sup_pneg (a : A) : (center : A) ≤ a ⊔ pneg a :=
  isDense_iff_center_le.mp (isDense_sup_pneg a)

/-- In any augmented Stone algebra, `¬(a ⊓ center) = ¬a` for every `a : A`. -/
@[simp, grind =] theorem pneg_inf_center (a : A) : pneg (a ⊓ (center : A)) = pneg a := by
  rw [pneg_inf, pneg_center, sup_bot_eq]

/-- In any augmented Stone algebra, `¬¬a ⊓ center = a ⊓ center` for every `a : A`. -/
@[simp, grind =] theorem pneg_pneg_inf_center (a : A) :
    pneg (pneg a) ⊓ (center : A) = a ⊓ (center : A) := by
  refine le_antisymm (le_inf ?_ inf_le_right) (inf_le_inf_right _ (le_pneg_pneg a))
  calc
    pneg (pneg a) ⊓ (center : A) ≤ pneg (pneg a) ⊓ (a ⊔ pneg a) :=
      inf_le_inf_left _ (center_le_sup_pneg a)
    _ = (pneg (pneg a) ⊓ a) ⊔ (pneg (pneg a) ⊓ pneg a) := inf_sup_left _ _ _
    _ ≤ a := by rw [pneg_inf_self, sup_bot_eq]; exact inf_le_right

/-- An element `a` of an augmented Stone algebra satisfies `¬¬a = a` if and only if `a` is
complemented in `A`. -/
theorem mem_clos_iff_isCompl (a : A) :
    pneg (pneg a) = a ↔ ∃ b : A, a ⊓ b = ⊥ ∧ a ⊔ b = ⊤ := by
  refine ⟨fun h ↦ ⟨pneg a, inf_pneg_self a, by rw [← h, stone]⟩, ?_⟩
  rintro ⟨b, hinf, hsup⟩
  have hb : b ≤ pneg a := (inf_eq_bot_iff_le_pneg a b).mp hinf
  refine le_antisymm ?_ (le_pneg_pneg a)
  calc
    pneg (pneg a) = pneg (pneg a) ⊓ (a ⊔ b) := by rw [hsup, inf_top_eq]
    _ = (pneg (pneg a) ⊓ a) ⊔ (pneg (pneg a) ⊓ b) := inf_sup_left _ _ _
    _ ≤ a ⊔ (pneg (pneg a) ⊓ pneg a) := sup_le_sup inf_le_right (inf_le_inf_left _ hb)
    _ = a := by rw [pneg_inf_self, sup_bot_eq]

end AugmentedStoneAlgebra

/-- Every c3dp-algebra has an underlying augmented Stone algebra structure by forgetting
`dpcompl`. -/
instance C3DPAlgebra.toAugmentedStoneAlgebra {A : Type u} [C3DPAlgebra A] :
    AugmentedStoneAlgebra A where
  pneg := DoubleStoneAlgebra.pcompl
  center := C3DPAlgebra.center
  inf_eq_bot_iff_le_pneg a b := by
    rw [inf_comm]
    exact (DoubleStoneAlgebra.le_pcompl_iff a b).symm
  stone := DoubleStoneAlgebra.pcompl_sup_pcompl_pcompl
  pneg_center := C3DPAlgebra.pcompl_center
  center_le_of_isDense a ha := by
    have hpa : DoubleStoneAlgebra.pcompl a = ⊥ := by
      rw [← DoubleStoneAlgebra.pcompl_pcompl_pcompl a, ha, DoubleStoneAlgebra.pcompl_top]
    simpa [hpa] using C3DPAlgebra.center_le_sup_pcompl a

/-- For any Boolean algebra `B`, `ContractAlgebra B` is an augmented Stone algebra. -/
abbrev ContractAlgebra.instAugmentedStoneAlgebra {B : Type u} [BooleanAlgebra B] :
    AugmentedStoneAlgebra (ContractAlgebra B) := inferInstance

/-- Non-vacuity witness: `ContractAlgebra Bool` is a nontrivial augmented Stone algebra
(`⊥ ≠ ⊤`, with `⊥ < center < ⊤`). -/
theorem nontrivial_augmentedStoneAlgebra_contractAlgebra_bool :
    Nontrivial (ContractAlgebra Bool) :=
  let _ : AugmentedStoneAlgebra (ContractAlgebra Bool) :=
    ContractAlgebra.instAugmentedStoneAlgebra
  ⟨⟨⊥, ⊤, by decide⟩⟩

/-! ### The Two Boolean Algebras `Clos A` and `AugLowerIdeal A` (`A⁺ = [γ)`) -/

/-- The Stonean subalgebra `Clos(A) = {a ∈ A | ¬¬a = a}` of complemented elements of `A`. -/
def Clos (A : Type u) [AugmentedStoneAlgebra A] : Type u :=
  {a : A // AugmentedStoneAlgebra.pneg (AugmentedStoneAlgebra.pneg a) = a}

namespace Clos

variable {A : Type u} [AugmentedStoneAlgebra A]
open AugmentedStoneAlgebra

@[ext] lemma ext {x y : Clos A} (h : x.1 = y.1) : x = y := Subtype.ext h
instance instPartialOrder : PartialOrder (Clos A) :=
  inferInstanceAs (PartialOrder {a : A // pneg (pneg a) = a})
@[simp, grind =] lemma le_iff (x y : Clos A) : x ≤ y ↔ x.1 ≤ y.1 := Iff.rfl
instance instMax : Max (Clos A) where max x y := ⟨x.1 ⊔ y.1, by rw [pneg_pneg_sup, x.2, y.2]⟩
instance instMin : Min (Clos A) where min x y := ⟨x.1 ⊓ y.1, by rw [pneg_pneg_inf, x.2, y.2]⟩
instance instBot : Bot (Clos A) where bot := ⟨⊥, by rw [pneg_bot, pneg_top]⟩
instance instTop : Top (Clos A) where top := ⟨⊤, by rw [pneg_top, pneg_bot]⟩
instance instCompl : Compl (Clos A) where compl x := ⟨pneg x.1, pneg_pneg_pneg x.1⟩

instance instDistribLattice : DistribLattice (Clos A) where
  sup := Max.max
  inf := Min.min
  le_sup_left _ _ := le_sup_left
  le_sup_right _ _ := le_sup_right
  sup_le _ _ _ := sup_le
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ := le_inf
  le_sup_inf _ _ _ := le_sup_inf

instance instBoundedOrder : BoundedOrder (Clos A) where
  le_top _ := le_top
  bot_le _ := bot_le

@[simp, grind =] lemma coe_sup (x y : Clos A) : (x ⊔ y : Clos A).1 = x.1 ⊔ y.1 := rfl
@[simp, grind =] lemma coe_inf (x y : Clos A) : (x ⊓ y : Clos A).1 = x.1 ⊓ y.1 := rfl
@[simp, grind =] lemma coe_bot : (⊥ : Clos A).1 = ⊥ := rfl
@[simp, grind =] lemma coe_top : (⊤ : Clos A).1 = ⊤ := rfl
@[simp, grind =] lemma coe_compl (x : Clos A) : (xᶜ : Clos A).1 = pneg x.1 := rfl

/-- The Stonean subalgebra `Clos(A)` of an augmented Stone algebra `A` is a Boolean algebra. -/
instance instBooleanAlgebra : BooleanAlgebra (Clos A) where
  __ := instBoundedOrder
  inf_compl_le_bot x := by change x.1 ⊓ pneg x.1 ≤ ⊥; rw [inf_pneg_self]
  top_le_sup_compl x := by
    change (⊤ : A) ≤ x.1 ⊔ pneg x.1
    exact ((pneg_pneg_sup_pneg x.1).symm.trans (by rw [x.2])).le

end Clos

/-- The principal lower ideal `A⁺ = [γ) = {a ∈ A | a ≤ center}` of an augmented Stone
algebra `A`. -/
def AugLowerIdeal (A : Type u) [AugmentedStoneAlgebra A] : Type u :=
  {a : A // a ≤ AugmentedStoneAlgebra.center}

namespace AugLowerIdeal

variable {A : Type u} [AugmentedStoneAlgebra A]
open AugmentedStoneAlgebra

@[ext] lemma ext {x y : AugLowerIdeal A} (h : x.1 = y.1) : x = y := Subtype.ext h
instance instPartialOrder : PartialOrder (AugLowerIdeal A) :=
  inferInstanceAs (PartialOrder {a : A // a ≤ center})
@[simp, grind =] lemma le_iff (x y : AugLowerIdeal A) : x ≤ y ↔ x.1 ≤ y.1 := Iff.rfl
instance instMax : Max (AugLowerIdeal A) where max x y := ⟨x.1 ⊔ y.1, sup_le x.2 y.2⟩
instance instMin : Min (AugLowerIdeal A) where min x y := ⟨x.1 ⊓ y.1, inf_le_left.trans x.2⟩
instance instBot : Bot (AugLowerIdeal A) where bot := ⟨⊥, bot_le⟩
instance instTop : Top (AugLowerIdeal A) where top := ⟨center, le_rfl⟩

/-- The unary Boolean complement operation `Na = ¬a ⊓ γ` on `A⁺ = [γ)`. -/
def neg (x : AugLowerIdeal A) : AugLowerIdeal A := ⟨pneg x.1 ⊓ center, inf_le_right⟩
instance instCompl : Compl (AugLowerIdeal A) := ⟨neg⟩

instance instDistribLattice : DistribLattice (AugLowerIdeal A) where
  sup := Max.max
  inf := Min.min
  le_sup_left _ _ := le_sup_left
  le_sup_right _ _ := le_sup_right
  sup_le _ _ _ := sup_le
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ := le_inf
  le_sup_inf _ _ _ := le_sup_inf

instance instBoundedOrder : BoundedOrder (AugLowerIdeal A) where
  le_top x := x.2
  bot_le _ := bot_le

@[simp, grind =] lemma coe_sup (x y : AugLowerIdeal A) :
    (x ⊔ y : AugLowerIdeal A).1 = x.1 ⊔ y.1 := rfl
@[simp, grind =] lemma coe_inf (x y : AugLowerIdeal A) :
    (x ⊓ y : AugLowerIdeal A).1 = x.1 ⊓ y.1 := rfl
@[simp, grind =] lemma coe_bot : (⊥ : AugLowerIdeal A).1 = ⊥ := rfl
@[simp, grind =] lemma coe_top : (⊤ : AugLowerIdeal A).1 = center := rfl
@[simp, grind =] lemma coe_neg (x : AugLowerIdeal A) : x.neg.1 = pneg x.1 ⊓ center := rfl
@[simp, grind =] lemma coe_compl (x : AugLowerIdeal A) :
    (xᶜ : AugLowerIdeal A).1 = pneg x.1 ⊓ center := rfl

/-- The lower ideal `A⁺ = [γ) = {a ∈ A | a ≤ γ}` of an augmented Stone algebra `A` is a Boolean
algebra with top `γ` and complement `Na = ¬a ⊓ γ`. -/
instance instBooleanAlgebra : BooleanAlgebra (AugLowerIdeal A) where
  __ := instBoundedOrder
  inf_compl_le_bot x := by
    change x.1 ⊓ (pneg x.1 ⊓ center) ≤ ⊥; rw [← inf_assoc, inf_pneg_self, bot_inf_eq]
  top_le_sup_compl x := by
    change (center : A) ≤ x.1 ⊔ (pneg x.1 ⊓ center)
    rw [sup_inf_left, sup_eq_right.mpr x.2]; exact le_inf (center_le_sup_pneg x.1) le_rfl

end AugLowerIdeal

/-- In any augmented Stone algebra `A`, the Boolean lattice `A⁺ = [γ)` (`AugLowerIdeal A`) is
isomorphic to `Clos(A)` via `a ↦ ¬¬a` with inverse `b ↦ b ⊓ γ`. -/
def augLowerIdealOrderIsoClos (A : Type u) [AugmentedStoneAlgebra A] :
    AugLowerIdeal A ≃o Clos A where
  toFun a := ⟨AugmentedStoneAlgebra.pneg (AugmentedStoneAlgebra.pneg a.1),
    AugmentedStoneAlgebra.pneg_pneg_pneg (AugmentedStoneAlgebra.pneg a.1)⟩
  invFun b := ⟨b.1 ⊓ AugmentedStoneAlgebra.center, inf_le_right⟩
  left_inv a := Subtype.ext <| by
    change AugmentedStoneAlgebra.pneg (AugmentedStoneAlgebra.pneg a.1) ⊓
      AugmentedStoneAlgebra.center = a.1
    rw [AugmentedStoneAlgebra.pneg_pneg_inf_center, inf_eq_left.mpr a.2]
  right_inv b := Subtype.ext <| by
    change AugmentedStoneAlgebra.pneg
      (AugmentedStoneAlgebra.pneg (b.1 ⊓ AugmentedStoneAlgebra.center)) = b.1
    rw [AugmentedStoneAlgebra.pneg_inf_center, b.2]
  map_rel_iff' {a₁ a₂} := by
    change AugmentedStoneAlgebra.pneg (AugmentedStoneAlgebra.pneg a₁.1) ≤
      AugmentedStoneAlgebra.pneg (AugmentedStoneAlgebra.pneg a₂.1) ↔ a₁.1 ≤ a₂.1
    refine ⟨fun h ↦ ?_, fun h ↦
      AugmentedStoneAlgebra.pneg_antitone (AugmentedStoneAlgebra.pneg_antitone h)⟩
    have hinf := inf_le_inf_right (AugmentedStoneAlgebra.center : A) h
    rwa [AugmentedStoneAlgebra.pneg_pneg_inf_center, AugmentedStoneAlgebra.pneg_pneg_inf_center,
      inf_eq_left.mpr a₁.2, inf_eq_left.mpr a₂.2] at hinf

@[simp, grind =] theorem augLowerIdealOrderIsoClos_apply_coe {A : Type u} [AugmentedStoneAlgebra A]
    (a : AugLowerIdeal A) :
    (augLowerIdealOrderIsoClos A a).1 =
      AugmentedStoneAlgebra.pneg (AugmentedStoneAlgebra.pneg a.1) := rfl
@[simp, grind =] theorem augLowerIdealOrderIsoClos_symm_apply_coe {A : Type u}
    [AugmentedStoneAlgebra A] (b : Clos A) :
    ((augLowerIdealOrderIsoClos A).symm b).1 = b.1 ⊓ AugmentedStoneAlgebra.center := rfl

/-! ### Category `AugStoneAlg`, Functors `𝒞`, `( )⁺`, `Clos`, `U`, and Adjunctions -/

/-- A homomorphism of augmented Stone algebras preserves meet (`⊓`), join (`⊔`),
meet-pseudocomplement (`pneg`), bottom (`⊥`), the minimum dense element (`center`), and
top (`⊤`). -/
structure AugStoneHom (A₁ : Type u) (A₂ : Type v)
    [AugmentedStoneAlgebra A₁] [AugmentedStoneAlgebra A₂] where
  /-- The underlying function of an augmented Stone algebra homomorphism. -/
  toFun : A₁ → A₂
  /-- Preservation of meet (`⊓`). -/
  map_inf' : ∀ a b : A₁, toFun (a ⊓ b) = toFun a ⊓ toFun b
  /-- Preservation of join (`⊔`). -/
  map_sup' : ∀ a b : A₁, toFun (a ⊔ b) = toFun a ⊔ toFun b
  /-- Preservation of meet-pseudocomplement (`pneg`). -/
  map_pneg' : ∀ a : A₁,
    toFun (AugmentedStoneAlgebra.pneg a) = AugmentedStoneAlgebra.pneg (toFun a)
  /-- Preservation of bottom (`⊥`). -/
  map_bot' : toFun ⊥ = ⊥
  /-- Preservation of the minimum dense constant (`center`). -/
  map_center' : toFun AugmentedStoneAlgebra.center = AugmentedStoneAlgebra.center
  /-- Preservation of top (`⊤`). -/
  map_top' : toFun ⊤ = ⊤

namespace AugStoneHom

variable {A₁ : Type u} {A₂ : Type v} {A₃ : Type w}
variable [AugmentedStoneAlgebra A₁] [AugmentedStoneAlgebra A₂] [AugmentedStoneAlgebra A₃]

instance instFunLike : FunLike (AugStoneHom A₁ A₂) A₁ A₂ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

@[ext] theorem ext {f g : AugStoneHom A₁ A₂} (h : ∀ a : A₁, f a = g a) : f = g :=
  DFunLike.ext f g h
@[simp, grind =] theorem toFun_eq_coe (f : AugStoneHom A₁ A₂) : f.toFun = f := rfl
@[simp, grind =] theorem map_inf (f : AugStoneHom A₁ A₂) (a b : A₁) :
    f (a ⊓ b) = f a ⊓ f b := f.map_inf' a b
@[simp, grind =] theorem map_sup (f : AugStoneHom A₁ A₂) (a b : A₁) :
    f (a ⊔ b) = f a ⊔ f b := f.map_sup' a b
@[simp, grind =] theorem map_pneg (f : AugStoneHom A₁ A₂) (a : A₁) :
    f (AugmentedStoneAlgebra.pneg a) = AugmentedStoneAlgebra.pneg (f a) := f.map_pneg' a
@[simp, grind =] theorem map_bot (f : AugStoneHom A₁ A₂) : f ⊥ = ⊥ := f.map_bot'
@[simp, grind =] theorem map_center (f : AugStoneHom A₁ A₂) :
    f AugmentedStoneAlgebra.center = AugmentedStoneAlgebra.center := f.map_center'
@[simp, grind =] theorem map_top (f : AugStoneHom A₁ A₂) : f ⊤ = ⊤ := f.map_top'

/-- Every augmented Stone algebra homomorphism is monotone. -/
theorem monotone (f : AugStoneHom A₁ A₂) : Monotone f := by
  intro a b hab; rw [← sup_eq_right] at hab ⊢; rw [← f.map_sup, hab]

/-- The identity augmented Stone algebra homomorphism on `A`. -/
def id (A : Type u) [AugmentedStoneAlgebra A] : AugStoneHom A A :=
  ⟨_root_.id, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl, rfl, rfl, rfl⟩

@[simp, grind =] theorem id_apply (a : A₁) : AugStoneHom.id A₁ a = a := rfl

/-- Composition of augmented Stone algebra homomorphisms. -/
def comp (g : AugStoneHom A₂ A₃) (f : AugStoneHom A₁ A₂) : AugStoneHom A₁ A₃ :=
  ⟨fun a ↦ g (f a), by simp, by simp, by simp, by simp, by simp, by simp⟩

@[simp, grind =] theorem comp_apply (g : AugStoneHom A₂ A₃) (f : AugStoneHom A₁ A₂) (a : A₁) :
    g.comp f a = g (f a) := rfl

/-- Restrict an `AugStoneHom` to a Boolean algebra homomorphism on `AugLowerIdeal`. -/
def augLowerIdealMap (g : AugStoneHom A₁ A₂) :
    BoundedLatticeHom (AugLowerIdeal A₁) (AugLowerIdeal A₂) where
  toFun x := ⟨g x.1, (g.monotone x.2).trans g.map_center.le⟩
  map_sup' x y := Subtype.ext (g.map_sup x.1 y.1)
  map_inf' x y := Subtype.ext (g.map_inf x.1 y.1)
  map_top' := Subtype.ext g.map_center
  map_bot' := Subtype.ext g.map_bot

/-- Restrict an `AugStoneHom` to a Boolean algebra homomorphism on `Clos`. -/
def closMap (g : AugStoneHom A₁ A₂) : BoundedLatticeHom (Clos A₁) (Clos A₂) where
  toFun x := ⟨g x.1, by rw [← g.map_pneg, ← g.map_pneg, x.2]⟩
  map_sup' x y := Subtype.ext (g.map_sup x.1 y.1)
  map_inf' x y := Subtype.ext (g.map_inf x.1 y.1)
  map_top' := Subtype.ext g.map_top
  map_bot' := Subtype.ext g.map_bot

end AugStoneHom

/-- Forget the preservation of `dneg` to view a `C3DPHom` as an `AugStoneHom`. -/
def C3DPHom.toAugStoneHom {A₁ A₂ : Type u} [C3DPAlgebra A₁] [C3DPAlgebra A₂]
    (f : C3DPHom A₁ A₂) : AugStoneHom A₁ A₂ :=
  ⟨f, f.map_inf, f.map_sup, f.map_pneg, f.map_bot, f.map_center, f.map_top⟩

/-- The bundled category `aS` (`AugStoneAlg`) of augmented Stone algebras. -/
structure AugStoneAlg : Type (u + 1) where
  /-- Construct a bundled `AugStoneAlg` from a carrier type and `AugmentedStoneAlgebra`
  instance. -/
  of ::
  /-- The underlying carrier type. -/
  carrier : Type u
  /-- The `AugmentedStoneAlgebra` structure on `carrier`. -/
  [str : AugmentedStoneAlgebra carrier]

namespace AugStoneAlg

instance instAugmentedStoneAlgebra (X : AugStoneAlg.{u}) : AugmentedStoneAlgebra X.carrier :=
  X.str

instance instCoeSort : CoeSort AugStoneAlg.{u} (Type u) := ⟨AugStoneAlg.carrier⟩
@[simp] theorem coe_of (A : Type u) [AugmentedStoneAlgebra A] :
    (AugStoneAlg.of A : Type u) = A := rfl

instance instLargeCategory : LargeCategory AugStoneAlg.{u} where
  Hom X Y := AugStoneHom X Y
  id X := AugStoneHom.id X
  comp f g := AugStoneHom.comp g f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

instance instFunLikeHom (X Y : AugStoneAlg.{u}) : FunLike (X ⟶ Y) X Y := AugStoneHom.instFunLike
@[ext] lemma hom_ext {X Y : AugStoneAlg.{u}} {f g : X ⟶ Y} (h : ∀ x : X, f x = g x) : f = g :=
  AugStoneHom.ext h

/-- Typecheck an `AugStoneHom` as a morphism in `AugStoneAlg`. -/
abbrev ofHom {X Y : Type u} [AugmentedStoneAlgebra X] [AugmentedStoneAlgebra Y]
    (f : AugStoneHom X Y) : of X ⟶ of Y := f

end AugStoneAlg

/-- The forgetful functor `U : C3DPAlg ⥤ AugStoneAlg` forgetting `dneg`. -/
def forgetToAugStoneFunctor : C3DPAlg.{u} ⥤ AugStoneAlg.{u} where
  obj A := AugStoneAlg.of A
  map f := AugStoneAlg.ofHom f.toAugStoneHom
  map_id _ := by ext _; rfl
  map_comp _ _ := by ext _; rfl

/-- The contract functor `𝒞 : BoolAlg ⥤ AugStoneAlg` sending `B` to `ContractAlgebra B`. -/
def augContractFunctor : BoolAlg.{u} ⥤ AugStoneAlg.{u} where
  obj B := AugStoneAlg.of (ContractAlgebra B)
  map f := AugStoneAlg.ofHom (ContractAlgebra.mapHom f.hom).toAugStoneHom
  map_id _ := by ext _ <;> rfl
  map_comp _ _ := by ext _ <;> rfl

/-- The lower-ideal functor `( )⁺ : AugStoneAlg ⥤ BoolAlg` sending `A` to `A⁺ = [γ)`. -/
def augLowerIdealFunctor : AugStoneAlg.{u} ⥤ BoolAlg.{u} where
  obj A := BoolAlg.of (AugLowerIdeal A)
  map g := BoolAlg.ofHom g.augLowerIdealMap
  map_id _ := by ext _; rfl
  map_comp _ _ := by ext _; rfl

/-- The complemented-skeleton functor `Clos : AugStoneAlg ⥤ BoolAlg` sending `A` to `Clos(A)`. -/
def closFunctor : AugStoneAlg.{u} ⥤ BoolAlg.{u} where
  obj A := BoolAlg.of (Clos A)
  map g := BoolAlg.ofHom g.closMap
  map_id _ := by ext _; rfl
  map_comp _ _ := by ext _; rfl

/-- Natural isomorphism `( )⁺ ≅ Clos` between `augLowerIdealFunctor` and `closFunctor`. -/
def augLowerIdealFunctorIsoClosFunctor : augLowerIdealFunctor.{u} ≅ closFunctor.{u} :=
  NatIso.ofComponents (fun A ↦ BoolAlg.Iso.mk (augLowerIdealOrderIsoClos A))
    (fun g ↦ by
      ext a
      exact Subtype.ext
        ((g.map_pneg _).trans (congrArg AugmentedStoneAlgebra.pneg (g.map_pneg _))).symm)

/-- For any augmented Stone algebra `A`, the counit map `ε_A : C(A⁺) → A` defined by
`ε_A(a, b) = ¬a ⊔ b` is an augmented Stone algebra homomorphism. -/
def augContractCounitHom (A : Type u) [AugmentedStoneAlgebra A] :
    AugStoneHom (ContractAlgebra (AugLowerIdeal A)) A where
  toFun c := AugmentedStoneAlgebra.pneg c.assumption.1 ⊔ c.guarantee.1
  map_inf' c₁ c₂ := by
    have hcross (c c' : ContractAlgebra (AugLowerIdeal A)) :
        AugmentedStoneAlgebra.pneg c.assumption.1 ⊓ c'.guarantee.1 ≤
          c.guarantee.1 ⊓ c'.guarantee.1 := by
      have hab : c.assumption.1 ⊔ c.guarantee.1 = AugmentedStoneAlgebra.center :=
        congrArg Subtype.val c.sup_eq_top
      have hle : AugmentedStoneAlgebra.pneg c.assumption.1 ⊓ AugmentedStoneAlgebra.center ≤
          c.guarantee.1 := by
        calc
          AugmentedStoneAlgebra.pneg c.assumption.1 ⊓ AugmentedStoneAlgebra.center
            = AugmentedStoneAlgebra.pneg c.assumption.1 ⊓ (c.assumption.1 ⊔ c.guarantee.1) :=
              congrArg (AugmentedStoneAlgebra.pneg c.assumption.1 ⊓ ·) hab.symm
          _ = (AugmentedStoneAlgebra.pneg c.assumption.1 ⊓ c.assumption.1) ⊔
                (AugmentedStoneAlgebra.pneg c.assumption.1 ⊓ c.guarantee.1) := inf_sup_left _ _ _
          _ ≤ c.guarantee.1 := by
              rw [AugmentedStoneAlgebra.pneg_inf_self, bot_sup_eq]; exact inf_le_right
      calc
        AugmentedStoneAlgebra.pneg c.assumption.1 ⊓ c'.guarantee.1
          ≤ (AugmentedStoneAlgebra.pneg c.assumption.1 ⊓ AugmentedStoneAlgebra.center) ⊓
              c'.guarantee.1 := by
            rw [inf_assoc]; exact inf_le_inf_left _ (le_inf c'.guarantee.2 le_rfl)
        _ ≤ c.guarantee.1 ⊓ c'.guarantee.1 := inf_le_inf_right _ hle
    change AugmentedStoneAlgebra.pneg (c₁.assumption.1 ⊔ c₂.assumption.1) ⊔
      (c₁.guarantee.1 ⊓ c₂.guarantee.1) =
      (AugmentedStoneAlgebra.pneg c₁.assumption.1 ⊔ c₁.guarantee.1) ⊓
      (AugmentedStoneAlgebra.pneg c₂.assumption.1 ⊔ c₂.guarantee.1)
    rw [AugmentedStoneAlgebra.pneg_sup]
    refine le_antisymm
      (sup_le (le_inf (le_sup_of_le_left inf_le_left) (le_sup_of_le_left inf_le_right))
        (le_inf (le_sup_of_le_right inf_le_left) (le_sup_of_le_right inf_le_right))) ?_
    rw [inf_sup_left, inf_sup_right, inf_sup_right]
    refine sup_le (sup_le le_sup_left ?_)
      (sup_le ((hcross c₁ c₂).trans le_sup_right) le_sup_right)
    rw [inf_comm, inf_comm c₁.guarantee.1 c₂.guarantee.1]; exact (hcross c₂ c₁).trans le_sup_right
  map_sup' c₁ c₂ := by
    change AugmentedStoneAlgebra.pneg (c₁.assumption.1 ⊓ c₂.assumption.1) ⊔
      (c₁.guarantee.1 ⊔ c₂.guarantee.1) =
      (AugmentedStoneAlgebra.pneg c₁.assumption.1 ⊔ c₁.guarantee.1) ⊔
      (AugmentedStoneAlgebra.pneg c₂.assumption.1 ⊔ c₂.guarantee.1)
    rw [AugmentedStoneAlgebra.pneg_inf]; ac_rfl
  map_pneg' c := by
    have hab : c.assumption.1 ⊔ c.guarantee.1 = AugmentedStoneAlgebra.center :=
      congrArg Subtype.val c.sup_eq_top
    have hdisj : AugmentedStoneAlgebra.pneg c.assumption.1 ⊓
        AugmentedStoneAlgebra.pneg c.guarantee.1 = ⊥ := by
      rw [← AugmentedStoneAlgebra.pneg_sup, hab, AugmentedStoneAlgebra.pneg_center]
    have hle : AugmentedStoneAlgebra.pneg c.guarantee.1 ≤
        AugmentedStoneAlgebra.pneg (AugmentedStoneAlgebra.pneg c.assumption.1) :=
      (AugmentedStoneAlgebra.inf_eq_bot_iff_le_pneg _ _).mp hdisj
    change AugmentedStoneAlgebra.pneg c.guarantee.1 ⊔
      (AugmentedStoneAlgebra.pneg c.guarantee.1 ⊓ AugmentedStoneAlgebra.center) =
      AugmentedStoneAlgebra.pneg (AugmentedStoneAlgebra.pneg c.assumption.1 ⊔ c.guarantee.1)
    rw [sup_inf_self, AugmentedStoneAlgebra.pneg_sup, inf_eq_right.mpr hle]
  map_bot' := by
    change AugmentedStoneAlgebra.pneg AugmentedStoneAlgebra.center ⊔ ⊥ = ⊥
    rw [AugmentedStoneAlgebra.pneg_center, bot_sup_eq]
  map_center' := by
    change AugmentedStoneAlgebra.pneg AugmentedStoneAlgebra.center ⊔
      AugmentedStoneAlgebra.center = AugmentedStoneAlgebra.center
    rw [AugmentedStoneAlgebra.pneg_center, bot_sup_eq]
  map_top' := by
    change AugmentedStoneAlgebra.pneg (⊥ : A) ⊔ AugmentedStoneAlgebra.center = ⊤
    rw [AugmentedStoneAlgebra.pneg_bot, top_sup_eq]

/-- The functor `𝒞 : BoolAlg ⥤ AugStoneAlg` is left adjoint to `( )⁺ : AugStoneAlg ⥤ BoolAlg`
(`𝒞 ⊣ ( )⁺`). -/
def augContractAdjLowerIdeal : augContractFunctor.{u} ⊣ augLowerIdealFunctor.{u} where
  unit :=
    { app B := (BoolAlg.Iso.mk (booleanAlgebraOrderIsoLowerIdealContractAlgebra B)).hom
      naturality _ _ f := by
        ext x; exact Subtype.ext (ContractAlgebra.ext (map_top f.hom).symm rfl) }
  counit :=
    { app A := AugStoneAlg.ofHom (augContractCounitHom A)
      naturality _ _ g := by
        ext c
        exact ((AugStoneHom.map_sup g _ _).trans
          (congrArg (· ⊔ g c.guarantee.1) (AugStoneHom.map_pneg g _))).symm }
  left_triangle_components B := by
    ext c
    exact ContractAlgebra.ext (inf_top_eq _) (sup_eq_right.mpr c.compl_assumption_le_guarantee)
  right_triangle_components A := by
    ext x; refine Subtype.ext ?_
    change AugmentedStoneAlgebra.pneg AugmentedStoneAlgebra.center ⊔ x.1 = x.1
    rw [AugmentedStoneAlgebra.pneg_center, bot_sup_eq]

/-- The functor `𝒞 : BoolAlg ⥤ AugStoneAlg` is left adjoint to `Clos : AugStoneAlg ⥤ BoolAlg`
(`𝒞 ⊣ Clos`). -/
noncomputable def augContractAdjClos : augContractFunctor.{u} ⊣ closFunctor.{u} :=
  augContractAdjLowerIdeal.ofNatIsoRight augLowerIdealFunctorIsoClosFunctor

/-- Commutativity of the upper triangle `𝒞 = C ⋙ U`. -/
theorem augContractFunctor_eq :
    augContractFunctor.{u} = contractAlgFunctor.{u} ⋙ forgetToAugStoneFunctor.{u} := rfl

/-- Commutativity of the comparison diagram `U ≅ ( )⁻ ⋙ 𝒞` up to natural isomorphism. -/
def forgetToAugStoneNatIso :
    forgetToAugStoneFunctor.{u} ≅ lowerIdealFunctor.{u} ⋙ augContractFunctor.{u} :=
  (Functor.leftUnitor forgetToAugStoneFunctor).symm ≪≫
    Functor.isoWhiskerRight boolAlgC3DPAlgCounitIso.symm forgetToAugStoneFunctor

/-- Commutativity of the right triangle `U ⋙ ( )⁺ ≅ ( )⁻` of the Section 6 comparison diagram. -/
def forgetToAugStoneCompLowerIdealIso :
    forgetToAugStoneFunctor.{u} ⋙ augLowerIdealFunctor.{u} ≅ lowerIdealFunctor.{u} :=
  NatIso.ofComponents (fun A ↦ BoolAlg.Iso.mk (OrderIso.refl (LowerIdeal A)))
    (fun _ ↦ by ext _; rfl)

/-- Natural isomorphism `C ∘ ( )⁺ ≅ C ∘ Clos` (written `( )⁺ ⋙ C ≅ Clos ⋙ C` in diagrammatic
order) from `AGCs_are_dps.tex:678`. -/
def augLowerIdealCompContractIsoClosCompContract :
    augLowerIdealFunctor.{u} ⋙ contractAlgFunctor.{u} ≅
      closFunctor.{u} ⋙ contractAlgFunctor.{u} :=
  Functor.isoWhiskerRight augLowerIdealFunctorIsoClosFunctor contractAlgFunctor

/-- Since `C` and `( )⁻` form an equivalence `BoolAlg ≌ C3DPAlg`, `( )⁻` is left adjoint to `C`
(`( )⁻ ⊣ C`). -/
noncomputable def lowerIdealAdjContract : lowerIdealFunctor.{u} ⊣ contractAlgFunctor.{u} :=
  boolAlgEquivC3DPAlg.symm.toAdjunction

/-- The forgetful functor `U : C3DPAlg ⥤ AugStoneAlg` is left adjoint to `( )⁺ ⋙ C`
(`U ⊣ C ∘ ( )⁺`). -/
noncomputable def forgetToAugStoneAdjLowerIdeal :
    forgetToAugStoneFunctor.{u} ⊣ augLowerIdealFunctor.{u} ⋙ contractAlgFunctor.{u} :=
  (lowerIdealAdjContract.comp augContractAdjLowerIdeal).ofNatIsoLeft forgetToAugStoneNatIso.symm

/-- The forgetful functor `U : C3DPAlg ⥤ AugStoneAlg` is left adjoint to `Clos ⋙ C`
(`U ⊣ C ∘ Clos`). -/
noncomputable def forgetToAugStoneAdjClos :
    forgetToAugStoneFunctor.{u} ⊣ closFunctor.{u} ⋙ contractAlgFunctor.{u} :=
  (lowerIdealAdjContract.comp augContractAdjClos).ofNatIsoLeft forgetToAugStoneNatIso.symm

end Papers.arxiv_2402_12514
