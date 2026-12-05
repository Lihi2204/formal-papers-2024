module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Celani, Rafał Gruszczyński, Paula
   Menchón, "Conditional algebras", arXiv:2404.13480, https://arxiv.org/abs/2404.13480.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_13480.Basic
public import Papers.arxiv_2404_13480.Witnesses

import Mathlib.Tactic.FinCases

/-!
# Subvarieties of Conditional Algebras and Separating Poset Models

This module formalizes the equational subvarieties of conditional algebras, their inclusion poset,
and concrete finite separating conditional algebras:

1. **Subvarieties and poset inclusions**: defines `IsPseudoSubordinationAlgebra` ($\mathsf{PSB}$),
   `IsPseudoContactAlgebra` ($\mathsf{PsC}$), `IsStrictImplicationAlgebra` ($\mathsf{SIA}$), and
   `IsSymmStrictImplicationAlgebra` ($\mathsf{S^2IA}$); proves that contraposition together with
   join-additivity in the antecedent entails the strict-implication transitivity law; and
   establishes $\mathsf{S^2IA} = \mathsf{SIA} \cap \mathsf{PsC}$.
2. **Finite separating models**: lifts point-to-point ternary relations via
   `TFrame.ternaryHybridRel` and constructs concrete finite conditional algebras witnessing every
   strict inclusion in the subvariety lattice as well as the irreversibility of `(C6) → (C8)`
   within $\mathsf{PSB}$.

## Main declarations

- `Papers.arxiv_2404_13480.IsPseudoSubordinationAlgebra`, `sup_condi_eq_inf_condi`,
  `IsPseudoContactAlgebra`, `IsStrictImplicationAlgebra`, `IsSymmStrictImplicationAlgebra`,
  `top_condi_compl_sup_inf_condi_le_of_c3_star_c6`,
  `IsSymmStrictImplicationAlgebra.toIsPseudoContactAlgebra`,
  `IsSymmStrictImplicationAlgebra.toIsStrictImplicationAlgebra`,
  `isSymmStrictImplicationAlgebra_iff`
- `TFrame.ternaryHybridRel`, `TFrame.mem_fullTCondi_ternaryHybridRel_iff`,
  `TFrame.instIsPseudoSubordinationAlgebraComplexTernary`
- `TrivialCondAlgebra.not_isPseudoSubordinationAlgebra`,
  `not_isPseudoSubordinationAlgebra_trivialCondAlgebra_bool`,
  `PsbOnlyAlgebra`, `psbOnlyAlgebra_separation`,
  `SiaNotPsCAlgebra`, `not_isPseudoContactAlgebra_siaNotPsC`,
  `not_isSymmStrictImplicationAlgebra_siaNotPsC`, `exists_psb_c8_not_c6`,
  `PsCNotSiaAlgebra`, `not_isStrictImplicationAlgebra_pscNotSia`,
  `not_isSymmStrictImplicationAlgebra_pscNotSia`,
  `SymmSiaAlgebra`, `symmSiaAlgebra_witness`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2404.13480`, 2025-02-27),
Section 9 (`\label{sec:subvarieties}`, lines 1411–1480):

- Conditions `(C1*)`, `(C3*)`, `(C4)`–`(C8)`
  (`\label{C4}`–`\label{C8}`), subvarieties $\mathsf{PSB}$, $\mathsf{PsC}$, $\mathsf{SIA}$,
  $\mathsf{S^2IA}$, Figure 1, and line 1469 (`\eqref{C6}` entails `\eqref{C8}` in $\mathsf{PSB}$
  while the converse fails): `IsPseudoSubordinationAlgebra`, `IsPseudoContactAlgebra`,
  `IsStrictImplicationAlgebra`, `IsSymmStrictImplicationAlgebra`,
  `top_condi_compl_sup_inf_condi_le_of_c3_star_c6`, `isSymmStrictImplicationAlgebra_iff`,
  `not_isPseudoSubordinationAlgebra_trivialCondAlgebra_bool`, `PsbOnlyAlgebra`,
  `SiaNotPsCAlgebra`, `exists_psb_c8_not_c6`, `PsCNotSiaAlgebra`, `SymmSiaAlgebra`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2404_13480

open scoped ConditionalAlgebra

/-! ### Subvarieties of conditional algebras and lattice inclusions -/

/-- A pseudo-subordination algebra ($\mathsf{PSB}$) is a conditional algebra satisfying
`⊥ ▷ a = ⊤` and `(a ▷ c) ⊓ (b ▷ c) ≤ (a ⊔ b) ▷ c`. -/
class IsPseudoSubordinationAlgebra (A : Type*) [ConditionalAlgebra A] : Prop where
  /-- Vacuous truth at bottom antecedent: `⊥ ▷ a = ⊤`. -/
  bot_condi (a : A) : (⊥ : A) ▷ a = ⊤
  /-- Join-to-meet supermultiplicativity in the antecedent: `(a ▷ c) ⊓ (b ▷ c) ≤ (a ⊔ b) ▷ c`. -/
  inf_condi_le_sup_condi (a b c : A) : (a ▷ c) ⊓ (b ▷ c) ≤ (a ⊔ b) ▷ c

attribute [simp, grind =] IsPseudoSubordinationAlgebra.bot_condi

/-- In any pseudo-subordination algebra, `▷` converts binary joins in the left argument into
binary meets: `(a ⊔ b) ▷ c = (a ▷ c) ⊓ (b ▷ c)`. -/
@[simp, grind =]
theorem sup_condi_eq_inf_condi {A : Type*} [ConditionalAlgebra A] [IsPseudoSubordinationAlgebra A]
    (a b c : A) : (a ⊔ b) ▷ c = (a ▷ c) ⊓ (b ▷ c) :=
  le_antisymm (ConditionalAlgebra.sup_condi_le a b c)
    (IsPseudoSubordinationAlgebra.inf_condi_le_sup_condi a b c)

/-- A pseudo-contact algebra ($\mathsf{PsC}$) is a pseudo-subordination algebra satisfying
modus ponens `a ⊓ (a ▷ b) ≤ b` and contraposition `a ▷ b ≤ bᶜ ▷ aᶜ`. -/
class IsPseudoContactAlgebra (A : Type*) [ConditionalAlgebra A] : Prop
    extends IsPseudoSubordinationAlgebra A where
  /-- Conditional detachment: `a ⊓ (a ▷ b) ≤ b`. -/
  inf_condi_le (a b : A) : a ⊓ (a ▷ b) ≤ b
  /-- Contraposition of the conditional: `a ▷ b ≤ bᶜ ▷ aᶜ`. -/
  condi_le_compl_condi_compl (a b : A) : a ▷ b ≤ bᶜ ▷ aᶜ

/-- A strict-implication algebra ($\mathsf{SIA}$) is a pseudo-subordination algebra satisfying
positive and negative conditional introspection, detachment, and strict-implication transitivity. -/
class IsStrictImplicationAlgebra (A : Type*) [ConditionalAlgebra A] : Prop
    extends IsPseudoSubordinationAlgebra A where
  /-- Positive conditional introspection: `a ▷ b ≤ c ▷ (a ▷ b)`. -/
  condi_le_condi_self (a b c : A) : a ▷ b ≤ c ▷ (a ▷ b)
  /-- Conditional detachment: `a ⊓ (a ▷ b) ≤ b`. -/
  inf_condi_le (a b : A) : a ⊓ (a ▷ b) ≤ b
  /-- Negative conditional introspection: `(a ▷ b)ᶜ ≤ c ▷ (a ▷ b)ᶜ`. -/
  compl_condi_le_condi_compl_condi (a b c : A) : (a ▷ b)ᶜ ≤ c ▷ (a ▷ b)ᶜ
  /-- Strict-implication transitivity: `(⊤ ▷ (aᶜ ⊔ b)) ⊓ (b ▷ c) ≤ a ▷ c`. -/
  top_condi_compl_sup_inf_condi_le (a b c : A) : (⊤ ▷ (aᶜ ⊔ b)) ⊓ (b ▷ c) ≤ a ▷ c

/-- A symmetric strict-implication algebra ($\mathsf{S^2IA}$) is a pseudo-subordination algebra
satisfying positive and negative conditional introspection, detachment, and contraposition. -/
class IsSymmStrictImplicationAlgebra (A : Type*) [ConditionalAlgebra A] : Prop
    extends IsPseudoSubordinationAlgebra A where
  /-- Positive conditional introspection: `a ▷ b ≤ c ▷ (a ▷ b)`. -/
  condi_le_condi_self (a b c : A) : a ▷ b ≤ c ▷ (a ▷ b)
  /-- Conditional detachment: `a ⊓ (a ▷ b) ≤ b`. -/
  inf_condi_le (a b : A) : a ⊓ (a ▷ b) ≤ b
  /-- Contraposition of the conditional: `a ▷ b ≤ bᶜ ▷ aᶜ`. -/
  condi_le_compl_condi_compl (a b : A) : a ▷ b ≤ bᶜ ▷ aᶜ
  /-- Negative conditional introspection: `(a ▷ b)ᶜ ≤ c ▷ (a ▷ b)ᶜ`. -/
  compl_condi_le_condi_compl_condi (a b c : A) : (a ▷ b)ᶜ ≤ c ▷ (a ▷ b)ᶜ

/-- In any conditional algebra, antecedent join-supermultiplicativity
`(a ▷ c) ⊓ (b ▷ c) ≤ (a ⊔ b) ▷ c` and contraposition `a ▷ b ≤ bᶜ ▷ aᶜ` entail
`(⊤ ▷ (aᶜ ⊔ b)) ⊓ (b ▷ c) ≤ a ▷ c`. -/
theorem top_condi_compl_sup_inf_condi_le_of_c3_star_c6 {A : Type*} [ConditionalAlgebra A]
    (hc3 : ∀ a b c : A, (a ▷ c) ⊓ (b ▷ c) ≤ (a ⊔ b) ▷ c)
    (hc6 : ∀ a b : A, a ▷ b ≤ bᶜ ▷ aᶜ) (a b c : A) :
    (⊤ ▷ (aᶜ ⊔ b)) ⊓ (b ▷ c) ≤ a ▷ c := by
  have h₁ : ⊤ ▷ (aᶜ ⊔ b) ≤ (a ⊓ bᶜ) ▷ c := by
    calc ⊤ ▷ (aᶜ ⊔ b) ≤ (aᶜ ⊔ b)ᶜ ▷ (⊤ : A)ᶜ := hc6 ⊤ (aᶜ ⊔ b)
      _ = (a ⊓ bᶜ) ▷ ⊥ := by rw [compl_sup, compl_compl, compl_top]
      _ ≤ (a ⊓ bᶜ) ▷ c := ConditionalAlgebra.condi_mono_right bot_le
  have h₂ : b ▷ c ≤ (a ⊓ b) ▷ c := ConditionalAlgebra.condi_anti_left inf_le_right
  have hsup : (a ⊓ bᶜ) ⊔ (a ⊓ b) = a := by
    rw [← inf_sup_left, compl_sup_eq_top, inf_top_eq]
  exact (inf_le_inf h₁ h₂).trans ((hc3 (a ⊓ bᶜ) (a ⊓ b) c).trans_eq (by rw [hsup]))

/-- Every symmetric strict-implication algebra is a pseudo-contact algebra. -/
instance IsSymmStrictImplicationAlgebra.toIsPseudoContactAlgebra {A : Type*} [ConditionalAlgebra A]
    [IsSymmStrictImplicationAlgebra A] : IsPseudoContactAlgebra A where
  inf_condi_le := IsSymmStrictImplicationAlgebra.inf_condi_le
  condi_le_compl_condi_compl := IsSymmStrictImplicationAlgebra.condi_le_compl_condi_compl

/-- Every symmetric strict-implication algebra is a strict-implication algebra. -/
instance IsSymmStrictImplicationAlgebra.toIsStrictImplicationAlgebra {A : Type*}
    [ConditionalAlgebra A] [IsSymmStrictImplicationAlgebra A] :
    IsStrictImplicationAlgebra A where
  condi_le_condi_self := IsSymmStrictImplicationAlgebra.condi_le_condi_self
  inf_condi_le := IsSymmStrictImplicationAlgebra.inf_condi_le
  compl_condi_le_condi_compl_condi :=
    IsSymmStrictImplicationAlgebra.compl_condi_le_condi_compl_condi
  top_condi_compl_sup_inf_condi_le :=
    top_condi_compl_sup_inf_condi_le_of_c3_star_c6
      IsPseudoSubordinationAlgebra.inf_condi_le_sup_condi
      IsSymmStrictImplicationAlgebra.condi_le_compl_condi_compl

/-- A conditional algebra is a symmetric strict-implication algebra if and only if it is both a
strict-implication algebra and a pseudo-contact algebra. -/
theorem isSymmStrictImplicationAlgebra_iff (A : Type*) [ConditionalAlgebra A] :
    IsSymmStrictImplicationAlgebra A ↔
      IsStrictImplicationAlgebra A ∧ IsPseudoContactAlgebra A :=
  ⟨fun _ ↦ ⟨inferInstance, inferInstance⟩,
    fun ⟨h₁, h₂⟩ ↦
      { toIsPseudoSubordinationAlgebra := h₁.toIsPseudoSubordinationAlgebra
        condi_le_condi_self := h₁.condi_le_condi_self
        inf_condi_le := h₁.inf_condi_le
        condi_le_compl_condi_compl := h₂.condi_le_compl_condi_compl
        compl_condi_le_condi_compl_condi := h₁.compl_condi_le_condi_compl_condi }⟩

/-! ### Finite separating conditional algebras for the subvariety poset -/

/-- Lift a point-to-point ternary relation `S : X → X → X → Prop` to a ternary hybrid relation
`(x, Y, y) ↦ ∃ z ∈ Y, S x z y`. -/
def TFrame.ternaryHybridRel {X : Type*} (S : X → X → X → Prop) (x : X) (Y : Set X) (y : X) :
    Prop :=
  ∃ z ∈ Y, S x z y

/-- Definitional unfolding of `TFrame.ternaryHybridRel`. -/
lemma TFrame.ternaryHybridRel_def {X : Type*} (S : X → X → X → Prop) (x : X) (Y : Set X) (y : X) :
    TFrame.ternaryHybridRel S x Y y = ∃ z ∈ Y, S x z y := rfl

/-- Pointwise characterization of `TFrame.ternaryHybridRel`. -/
@[simp, grind =]
lemma TFrame.ternaryHybridRel_iff {X : Type*} {S : X → X → X → Prop} {x y : X} {Y : Set X} :
    TFrame.ternaryHybridRel S x Y y ↔ ∃ z ∈ Y, S x z y := Iff.rfl

/-- Pointwise evaluation of `TFrame.fullTCondi (TFrame.ternaryHybridRel S)` reduces to universal
quantification over points of the antecedent set. -/
@[grind =]
theorem TFrame.mem_fullTCondi_ternaryHybridRel_iff {X : Type*} {S : X → X → X → Prop}
    {U V : Set X} {x : X} :
    x ∈ TFrame.fullTCondi (TFrame.ternaryHybridRel S) U V ↔
      ∀ z ∈ U, ∀ y, S x z y → y ∈ V :=
  ⟨fun h z hz y hS ↦ h {z} (Set.singleton_subset_iff.mpr hz) y ⟨z, rfl, hS⟩,
    fun h _ hZU y ⟨z, hzZ, hS⟩ ↦ h z (hZU hzZ) y hS⟩

/-- Every full complex algebra induced by `TFrame.ternaryHybridRel S` is a pseudo-subordination
algebra. -/
instance TFrame.instIsPseudoSubordinationAlgebraComplexTernary {X : Type*}
    (S : X → X → X → Prop) :
    IsPseudoSubordinationAlgebra (TFrame.ComplexAlgebra (TFrame.ternaryHybridRel S)) where
  bot_condi a := by
    apply TFrame.ComplexAlgebra.ext
    intro x
    change x ∈ TFrame.fullTCondi (TFrame.ternaryHybridRel S) ∅ _ ↔ True
    simp
  inf_condi_le_sup_condi a b c x hx := by
    change x ∈ TFrame.fullTCondi (TFrame.ternaryHybridRel S)
      (TFrame.ComplexAlgebra.ofSet.symm a ∪ TFrame.ComplexAlgebra.ofSet.symm b)
      (TFrame.ComplexAlgebra.ofSet.symm c)
    have hxa : x ∈ TFrame.fullTCondi (TFrame.ternaryHybridRel S)
        (TFrame.ComplexAlgebra.ofSet.symm a) (TFrame.ComplexAlgebra.ofSet.symm c) := hx.1
    have hxb : x ∈ TFrame.fullTCondi (TFrame.ternaryHybridRel S)
        (TFrame.ComplexAlgebra.ofSet.symm b) (TFrame.ComplexAlgebra.ofSet.symm c) := hx.2
    rw [TFrame.mem_fullTCondi_ternaryHybridRel_iff] at hxa hxb ⊢
    rintro z (hza | hzb) y hS
    · exact hxa z hza y hS
    · exact hxb z hzb y hS

/-- No nontrivial `TrivialCondAlgebra A` is a pseudo-subordination algebra, since
`⊥ ▷ ⊥ = ⊥ ≠ ⊤`. -/
theorem TrivialCondAlgebra.not_isPseudoSubordinationAlgebra (A : Type*) [BooleanAlgebra A]
    [Nontrivial A] : ¬ IsPseudoSubordinationAlgebra (TrivialCondAlgebra A) := fun h ↦ by
  have hbot : ((⊥ : TrivialCondAlgebra A) ▷ ⊥) = ⊤ := h.bot_condi ⊥
  rw [TrivialCondAlgebra.condi_eq] at hbot
  exact bot_ne_top hbot

/-- Concrete separation between conditional algebras and pseudo-subordination algebras:
`TrivialCondAlgebra Bool` is a conditional algebra that is not a pseudo-subordination algebra. -/
theorem not_isPseudoSubordinationAlgebra_trivialCondAlgebra_bool :
    ¬ IsPseudoSubordinationAlgebra (TrivialCondAlgebra Bool) :=
  TrivialCondAlgebra.not_isPseudoSubordinationAlgebra Bool

/-- Ternary relation on `Bool` witnessing an algebra in $\mathsf{PSB}$ outside both
$\mathsf{SIA}$ and $\mathsf{PsC}$: `S x z y ↔ z = false ∧ y = false`. -/
def psbOnlyRel (_x z y : Bool) : Prop := z = false ∧ y = false

/-- Four-element complex conditional algebra on `Bool` generated by `psbOnlyRel`. -/
abbrev PsbOnlyAlgebra : Type := TFrame.ComplexAlgebra (TFrame.ternaryHybridRel psbOnlyRel)

/-- `PsbOnlyAlgebra` belongs to $\mathsf{PSB}$ but satisfies neither $\mathsf{SIA}$ nor
$\mathsf{PsC}$, because detachment fails at `{true} ▷ ∅`. -/
theorem psbOnlyAlgebra_separation :
    IsPseudoSubordinationAlgebra PsbOnlyAlgebra ∧
      ¬ IsStrictImplicationAlgebra PsbOnlyAlgebra ∧
      ¬ IsPseudoContactAlgebra PsbOnlyAlgebra := by
  have hfail : ¬ ∀ a b : PsbOnlyAlgebra, a ⊓ (a ▷ b) ≤ b := by
    intro hc5
    let a : PsbOnlyAlgebra := TFrame.ComplexAlgebra.ofSet {true}
    let b : PsbOnlyAlgebra := TFrame.ComplexAlgebra.ofSet ∅
    have htrue_condi : true ∈ a ▷ b := by
      change true ∈ TFrame.fullTCondi (TFrame.ternaryHybridRel psbOnlyRel) {true} ∅
      rw [TFrame.mem_fullTCondi_ternaryHybridRel_iff]
      rintro z rfl _ ⟨hz, _⟩
      exact Bool.false_ne_true hz.symm
    exact hc5 a b ⟨rfl, htrue_condi⟩
  exact ⟨inferInstance, fun h ↦ hfail h.inf_condi_le, fun h ↦ hfail h.inf_condi_le⟩

/-- Ternary relation on `Bool` witnessing an algebra in $\mathsf{SIA} \setminus \mathsf{PsC}$:
`S x z y ↔ z ≤ y`. -/
def siaNotPsCRel (_x z y : Bool) : Prop := z ≤ y

/-- Four-element complex conditional algebra on `Bool` generated by `siaNotPsCRel`. -/
abbrev SiaNotPsCAlgebra : Type := TFrame.ComplexAlgebra (TFrame.ternaryHybridRel siaNotPsCRel)

/-- `SiaNotPsCAlgebra` is a strict-implication algebra. -/
instance instIsStrictImplicationAlgebraSiaNotPsC :
    IsStrictImplicationAlgebra SiaNotPsCAlgebra where
  condi_le_condi_self a b c x hxa := by
    change x ∈ TFrame.fullTCondi (TFrame.ternaryHybridRel siaNotPsCRel) _ _
    rw [TFrame.mem_fullTCondi_ternaryHybridRel_iff]
    intro _ _ y _
    change y ∈ TFrame.fullTCondi (TFrame.ternaryHybridRel siaNotPsCRel) _ _
    rw [TFrame.mem_fullTCondi_ternaryHybridRel_iff]
    have hx' : x ∈ TFrame.fullTCondi (TFrame.ternaryHybridRel siaNotPsCRel)
        (TFrame.ComplexAlgebra.ofSet.symm a) (TFrame.ComplexAlgebra.ofSet.symm b) := hxa
    rw [TFrame.mem_fullTCondi_ternaryHybridRel_iff] at hx'
    exact fun z hz w hzw ↦ hx' z hz w hzw
  inf_condi_le a b x hx := by
    rcases hx with ⟨hxa, hxab⟩
    have hx' : x ∈ TFrame.fullTCondi (TFrame.ternaryHybridRel siaNotPsCRel)
        (TFrame.ComplexAlgebra.ofSet.symm a) (TFrame.ComplexAlgebra.ofSet.symm b) := hxab
    rw [TFrame.mem_fullTCondi_ternaryHybridRel_iff] at hx'
    exact hx' x hxa x le_rfl
  compl_condi_le_condi_compl_condi a b c x hxnot := by
    change x ∈ TFrame.fullTCondi (TFrame.ternaryHybridRel siaNotPsCRel) _ _
    rw [TFrame.mem_fullTCondi_ternaryHybridRel_iff]
    intro _ _ y _ hyab
    apply hxnot
    change x ∈ TFrame.fullTCondi (TFrame.ternaryHybridRel siaNotPsCRel) _ _
    have hy' : y ∈ TFrame.fullTCondi (TFrame.ternaryHybridRel siaNotPsCRel)
        (TFrame.ComplexAlgebra.ofSet.symm a) (TFrame.ComplexAlgebra.ofSet.symm b) := hyab
    rw [TFrame.mem_fullTCondi_ternaryHybridRel_iff] at hy' ⊢
    exact fun z hz w hzw ↦ hy' z hz w hzw
  top_condi_compl_sup_inf_condi_le a b c x hx := by
    rcases hx with ⟨hxtop, hxbc⟩
    change x ∈ TFrame.fullTCondi (TFrame.ternaryHybridRel siaNotPsCRel) _ _
    rw [TFrame.mem_fullTCondi_ternaryHybridRel_iff]
    intro z hza y hzy
    have htop' : x ∈ TFrame.fullTCondi (TFrame.ternaryHybridRel siaNotPsCRel) Set.univ
        ((TFrame.ComplexAlgebra.ofSet.symm a)ᶜ ∪ TFrame.ComplexAlgebra.ofSet.symm b) := hxtop
    have hbc' : x ∈ TFrame.fullTCondi (TFrame.ternaryHybridRel siaNotPsCRel)
        (TFrame.ComplexAlgebra.ofSet.symm b) (TFrame.ComplexAlgebra.ofSet.symm c) := hxbc
    rw [TFrame.mem_fullTCondi_ternaryHybridRel_iff] at htop' hbc'
    have hzb : z ∈ TFrame.ComplexAlgebra.ofSet.symm b :=
      (htop' z trivial z le_rfl).resolve_left fun hna ↦ hna hza
    exact hbc' z hzb y hzy

/-- `SiaNotPsCAlgebra` fails contraposition (`{true} ▷ {true} = ⊤` while `{false} ▷ {false} ≠ ⊤`),
and hence belongs to neither $\mathsf{PsC}$ nor $\mathsf{S^2IA}$. -/
theorem not_isPseudoContactAlgebra_siaNotPsC : ¬ IsPseudoContactAlgebra SiaNotPsCAlgebra := by
  intro h
  let a : SiaNotPsCAlgebra := TFrame.ComplexAlgebra.ofSet {true}
  have htop : true ∈ a ▷ a := by
    change true ∈ TFrame.fullTCondi (TFrame.ternaryHybridRel siaNotPsCRel) {true} {true}
    rw [TFrame.mem_fullTCondi_ternaryHybridRel_iff]
    rintro z rfl y (hzy : true ≤ y)
    exact eq_top_iff.mpr hzy
  have hcompl := h.condi_le_compl_condi_compl a a htop
  change true ∈ TFrame.fullTCondi (TFrame.ternaryHybridRel siaNotPsCRel) ({true} : Set Bool)ᶜ
    ({true} : Set Bool)ᶜ at hcompl
  rw [TFrame.mem_fullTCondi_ternaryHybridRel_iff] at hcompl
  have hfalse : false ∈ ({true} : Set Bool)ᶜ := by simp
  exact hcompl false hfalse true (Bool.false_le true) rfl

/-- `SiaNotPsCAlgebra` is not a symmetric strict-implication algebra. -/
theorem not_isSymmStrictImplicationAlgebra_siaNotPsC :
    ¬ IsSymmStrictImplicationAlgebra SiaNotPsCAlgebra :=
  fun _ ↦ not_isPseudoContactAlgebra_siaNotPsC inferInstance

/-- Strictness of the dependency between contraposition and strict-implication transitivity in
$\mathsf{PSB}$: `SiaNotPsCAlgebra` is a nontrivial pseudo-subordination algebra satisfying
`(⊤ ▷ (aᶜ ⊔ b)) ⊓ (b ▷ c) ≤ a ▷ c` for all `a, b, c`, while failing `a ▷ b ≤ bᶜ ▷ aᶜ`. -/
theorem exists_psb_c8_not_c6 :
    Nontrivial SiaNotPsCAlgebra ∧
      IsPseudoSubordinationAlgebra SiaNotPsCAlgebra ∧
      (∀ a b c : SiaNotPsCAlgebra, (⊤ ▷ (aᶜ ⊔ b)) ⊓ (b ▷ c) ≤ a ▷ c) ∧
      ¬ ∀ a b : SiaNotPsCAlgebra, a ▷ b ≤ bᶜ ▷ aᶜ :=
  ⟨inferInstance, inferInstance, IsStrictImplicationAlgebra.top_condi_compl_sup_inf_condi_le,
    fun hc6 ↦ not_isPseudoContactAlgebra_siaNotPsC
      { inf_condi_le := IsStrictImplicationAlgebra.inf_condi_le
        condi_le_compl_condi_compl := hc6 }⟩

/-- Ternary relation on `Fin 3` witnessing an algebra in $\mathsf{PsC} \setminus \mathsf{SIA}$. -/
def pscNotSiaRel (x z y : Fin 3) : Prop :=
  if x = 0 then (z = 0 ∧ y = 0) ∨ (z = 1 ∧ y = 1)
  else if x = 1 then True
  else z = 2 ∧ y = 2

/-- Eight-element complex conditional algebra on `Fin 3` generated by `pscNotSiaRel`. -/
abbrev PsCNotSiaAlgebra : Type := TFrame.ComplexAlgebra (TFrame.ternaryHybridRel pscNotSiaRel)

/-- `PsCNotSiaAlgebra` is a pseudo-contact algebra. -/
instance instIsPseudoContactAlgebraPsCNotSia : IsPseudoContactAlgebra PsCNotSiaAlgebra where
  inf_condi_le a b x hx := by
    rcases hx with ⟨hxa, hxab⟩
    have hx' : x ∈ TFrame.fullTCondi (TFrame.ternaryHybridRel pscNotSiaRel)
        (TFrame.ComplexAlgebra.ofSet.symm a) (TFrame.ComplexAlgebra.ofSet.symm b) := hxab
    rw [TFrame.mem_fullTCondi_ternaryHybridRel_iff] at hx'
    refine hx' x hxa x ?_
    fin_cases x <;> simp [pscNotSiaRel]
  condi_le_compl_condi_compl a b x hxab := by
    change x ∈ TFrame.fullTCondi (TFrame.ternaryHybridRel pscNotSiaRel) _ _
    rw [TFrame.mem_fullTCondi_ternaryHybridRel_iff]
    intro y hyb z hS hyza
    have hx' : x ∈ TFrame.fullTCondi (TFrame.ternaryHybridRel pscNotSiaRel)
        (TFrame.ComplexAlgebra.ofSet.symm a) (TFrame.ComplexAlgebra.ofSet.symm b) := hxab
    rw [TFrame.mem_fullTCondi_ternaryHybridRel_iff] at hx'
    have hsym : pscNotSiaRel x z y := by
      simp only [pscNotSiaRel] at hS ⊢
      split_ifs at hS ⊢ <;> tauto
    exact hyb (hx' z hyza y hsym)

/-- `PsCNotSiaAlgebra` fails positive conditional introspection (`0 ∈ {2} ▷ ∅` while
`0 ∉ {1} ▷ ({2} ▷ ∅)`), and hence belongs to neither $\mathsf{SIA}$ nor $\mathsf{S^2IA}$. -/
theorem not_isStrictImplicationAlgebra_pscNotSia :
    ¬ IsStrictImplicationAlgebra PsCNotSiaAlgebra := by
  intro h
  let a : PsCNotSiaAlgebra := TFrame.ComplexAlgebra.ofSet {2}
  let b : PsCNotSiaAlgebra := TFrame.ComplexAlgebra.ofSet ∅
  let c : PsCNotSiaAlgebra := TFrame.ComplexAlgebra.ofSet {1}
  have h0 : (0 : Fin 3) ∈ a ▷ b := by
    change (0 : Fin 3) ∈ TFrame.fullTCondi (TFrame.ternaryHybridRel pscNotSiaRel) {2} ∅
    rw [TFrame.mem_fullTCondi_ternaryHybridRel_iff]
    rintro z rfl _ hS
    simp [pscNotSiaRel] at hS
  have h0c := h.condi_le_condi_self a b c h0
  change (0 : Fin 3) ∈ TFrame.fullTCondi (TFrame.ternaryHybridRel pscNotSiaRel) {1} _ at h0c
  rw [TFrame.mem_fullTCondi_ternaryHybridRel_iff] at h0c
  have h1 : (1 : Fin 3) ∈ a ▷ b := h0c 1 rfl 1 (by simp [pscNotSiaRel])
  change (1 : Fin 3) ∈ TFrame.fullTCondi (TFrame.ternaryHybridRel pscNotSiaRel) {2} ∅ at h1
  rw [TFrame.mem_fullTCondi_ternaryHybridRel_iff] at h1
  exact h1 2 rfl 2 (by simp [pscNotSiaRel])

/-- `PsCNotSiaAlgebra` is not a symmetric strict-implication algebra. -/
theorem not_isSymmStrictImplicationAlgebra_pscNotSia :
    ¬ IsSymmStrictImplicationAlgebra PsCNotSiaAlgebra :=
  fun _ ↦ not_isStrictImplicationAlgebra_pscNotSia inferInstance

/-- Diagonal ternary relation on `Bool` (`S x z y ↔ z = y`) generating a nontrivial four-element
symmetric strict-implication algebra. -/
def symmSiaRel (_x z y : Bool) : Prop := z = y

/-- Four-element complex conditional algebra on `Bool` generated by `symmSiaRel`. -/
abbrev SymmSiaAlgebra : Type := TFrame.ComplexAlgebra (TFrame.ternaryHybridRel symmSiaRel)

/-- `SymmSiaAlgebra` is a symmetric strict-implication algebra. -/
instance instIsSymmStrictImplicationAlgebraSymmSia :
    IsSymmStrictImplicationAlgebra SymmSiaAlgebra where
  condi_le_condi_self a b c x hxa := by
    change x ∈ TFrame.fullTCondi (TFrame.ternaryHybridRel symmSiaRel) _ _
    rw [TFrame.mem_fullTCondi_ternaryHybridRel_iff]
    intro _ _ y _
    change y ∈ TFrame.fullTCondi (TFrame.ternaryHybridRel symmSiaRel) _ _
    have hx' : x ∈ TFrame.fullTCondi (TFrame.ternaryHybridRel symmSiaRel)
        (TFrame.ComplexAlgebra.ofSet.symm a) (TFrame.ComplexAlgebra.ofSet.symm b) := hxa
    rw [TFrame.mem_fullTCondi_ternaryHybridRel_iff] at hx' ⊢
    exact fun z hz w hzw ↦ hx' z hz w hzw
  inf_condi_le a b x hx := by
    rcases hx with ⟨hxa, hxab⟩
    have hx' : x ∈ TFrame.fullTCondi (TFrame.ternaryHybridRel symmSiaRel)
        (TFrame.ComplexAlgebra.ofSet.symm a) (TFrame.ComplexAlgebra.ofSet.symm b) := hxab
    rw [TFrame.mem_fullTCondi_ternaryHybridRel_iff] at hx'
    exact hx' x hxa x rfl
  condi_le_compl_condi_compl a b x hxab := by
    change x ∈ TFrame.fullTCondi (TFrame.ternaryHybridRel symmSiaRel) _ _
    rw [TFrame.mem_fullTCondi_ternaryHybridRel_iff]
    intro y hyb z (hzy : y = z) hza
    have hx' : x ∈ TFrame.fullTCondi (TFrame.ternaryHybridRel symmSiaRel)
        (TFrame.ComplexAlgebra.ofSet.symm a) (TFrame.ComplexAlgebra.ofSet.symm b) := hxab
    rw [TFrame.mem_fullTCondi_ternaryHybridRel_iff] at hx'
    exact hyb (hx' z hza y hzy.symm)
  compl_condi_le_condi_compl_condi a b c x hxnot := by
    change x ∈ TFrame.fullTCondi (TFrame.ternaryHybridRel symmSiaRel) _ _
    rw [TFrame.mem_fullTCondi_ternaryHybridRel_iff]
    intro _ _ y _ hyab
    apply hxnot
    change x ∈ TFrame.fullTCondi (TFrame.ternaryHybridRel symmSiaRel) _ _
    have hy' : y ∈ TFrame.fullTCondi (TFrame.ternaryHybridRel symmSiaRel)
        (TFrame.ComplexAlgebra.ofSet.symm a) (TFrame.ComplexAlgebra.ofSet.symm b) := hyab
    rw [TFrame.mem_fullTCondi_ternaryHybridRel_iff] at hy' ⊢
    exact fun z hz w hzw ↦ hy' z hz w hzw

/-- Non-degeneracy witness for `SymmSiaAlgebra`: it is a nontrivial symmetric strict-implication
algebra with `{true} ≠ ⊥`, `{true} ≠ ⊤`, and `{true} ▷ {false} = ⊥`. -/
theorem symmSiaAlgebra_witness :
    Nontrivial SymmSiaAlgebra ∧
      IsSymmStrictImplicationAlgebra SymmSiaAlgebra ∧
      (TFrame.ComplexAlgebra.ofSet {true} : SymmSiaAlgebra) ≠ ⊥ ∧
      (TFrame.ComplexAlgebra.ofSet {true} : SymmSiaAlgebra) ≠ ⊤ ∧
      (TFrame.ComplexAlgebra.ofSet {true} : SymmSiaAlgebra) ▷
        TFrame.ComplexAlgebra.ofSet {false} = ⊥ := by
  refine ⟨inferInstance, inferInstance, ?_, ?_, ?_⟩
  · intro h
    have hmem : true ∈ (⊥ : SymmSiaAlgebra) := h ▸ rfl
    exact hmem
  · intro h
    have hmem : false ∈ (TFrame.ComplexAlgebra.ofSet {true} : SymmSiaAlgebra) := h.symm ▸ trivial
    exact Bool.false_ne_true hmem
  · apply TFrame.ComplexAlgebra.ext
    intro x
    change x ∈ TFrame.fullTCondi (TFrame.ternaryHybridRel symmSiaRel) {true} {false} ↔ False
    rw [TFrame.mem_fullTCondi_ternaryHybridRel_iff]
    exact ⟨fun h ↦ Bool.false_ne_true (h true rfl true rfl).symm, False.elim⟩

end Papers.arxiv_2404_13480
