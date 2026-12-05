module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Carr, Nicholas Leisegang, Thomas
   Meyer, Sebastian Rudolph, "Non-monotonic Extensions to Formal Concept Analysis via Object
   Preferences", arXiv:2410.04184, https://arxiv.org/abs/2410.04184. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Concept
import Mathlib.Order.Minimal

/-!
# Core Definitions for Non-monotonic Extensions to Formal Concept Analysis

This module defines the mathematical objects of *Non-monotonic Extensions to Formal Concept
Analysis via Object Preferences* (`arXiv:2410.04184`, Sections 2–5), reusing Mathlib's
`Mathlib.Order.Concept` (`upperPolar`, `lowerPolar`, `extentClosure`, `intentClosure`, `Concept`)
and `Mathlib.Order.Minimal` (`Minimal`).

## Main definitions

* `FormalContext` (Definition 1, `def:formal-context`): a triple `(G, M, I)`.
* `FormalContext.objDeriv`, `FormalContext.attrDeriv`, `FormalContext.extentClosureOp`,
  `FormalContext.intentClosureOp` (Definition 2, `definition: derivation operators`): direct
  aliases to `upperPolar`, `lowerPolar`, `extentClosure`, and `intentClosure`.
* `FormalContext.FormalConcept` (Definition 3, `def:formal-concept`): `Concept G M K.incidence`.
* `FormalContext.impRespectedBy`, `FormalContext.RespectsImp` (Definition 4,
  `def:classical implications`) and `FormalContext.negImpRespectedBy`,
  `FormalContext.RespectsNegImp` (Definition 11, `def: negation in implication`).
* `LogicalConsequence` (Definition 5), `ClassicalEntailment` (Definition 6),
  `consequenceClosureOp` (Tarskian consequence operator), and `IsRationalConsequence`
  (Definition 7, `definition: rational consequence`).
* `ExtendedFormalContext` (Definition 8, `definition-extended_context`): a formal context equipped
  with a partial order on objects.
* `ExtendedFormalContext.minDeriv` (Definition 9, `definition: minimised derivation`) and
  `ExtendedFormalContext.minReturn` (minimised-return operator).
* `ExtendedFormalContext.RespectsNonMonCond` (Definition 10, `def non-monotonic conditional`) and
  `ExtendedFormalContext.RespectsNegNonMonCond` (Definition 12,
  `def: negation in preferential implcation`).
* `ExtendedFormalContext.IsModular`: modularity (ranked / strict weak order) condition on the
  object preference relation.
* `ExtendedFormalContext.IsCumulativeAttrConsequence` and
  `ExtendedFormalContext.IsRationalAttrConsequenceStar`: attribute-logic KLM postulate bundles
  (Section 4.3, `main.tex:362-366`).
* `ExtendedFormalContext.typicalConceptOf`, `ExtendedFormalContext.typicalConcepts`
  (Definition 13, `typical concept 1`), `ExtendedFormalContext.typicalMap`,
  `ExtendedFormalContext.typicalMapSubtype` (Definition 14, `map`), and
  `ExtendedFormalContext.IsValidOrder` (Definition 15, `def:valid-order`).
-/

public section

namespace Papers.arxiv_2410_04184

/-! ### Section 2: Formal Concept Analysis -/

/-- A formal context `(G, M, I)` consisting of a set of objects `G`, a set of attributes `M`,
and an incidence relation `I ⊆ G × M` (Definition 1, `def:formal-context`). In the paper,
finiteness and nonemptiness of `G` and `M` are standing assumptions, supplied via `[Finite G]`,
`[Nonempty G]`, `[Finite M]`, `[Nonempty M]` where needed. -/
@[ext]
structure FormalContext (G M : Type*) where
  /-- The incidence relation: `incidence g m` means object `g` has attribute `m`. -/
  incidence : G → M → Prop

namespace FormalContext

variable {G M : Type*} (K : FormalContext G M)

/-- The object-to-attribute derivation operator `A' := {m ∈ M | ∀ g ∈ A, (g, m) ∈ I}`
(Definition 2, `definition: derivation operators`). -/
abbrev objDeriv (A : Set G) : Set M :=
  upperPolar K.incidence A

/-- Membership in `K.objDeriv A`: `m ∈ A'` iff every `g ∈ A` has attribute `m`. -/
theorem mem_objDeriv_iff {A : Set G} {m : M} :
    m ∈ K.objDeriv A ↔ ∀ ⦃g⦄, g ∈ A → K.incidence g m :=
  mem_upperPolar_iff

/-- The attribute-to-object derivation operator `B' := {g ∈ G | ∀ m ∈ B, (g, m) ∈ I}`
(Definition 2, `definition: derivation operators`). -/
abbrev attrDeriv (B : Set M) : Set G :=
  lowerPolar K.incidence B

/-- Membership in `K.attrDeriv B`: `g ∈ B'` iff `g` has every attribute `m ∈ B`. -/
theorem mem_attrDeriv_iff {B : Set M} {g : G} :
    g ∈ K.attrDeriv B ↔ ∀ ⦃m⦄, m ∈ B → K.incidence g m :=
  mem_lowerPolar_iff

/-- The attribute derivation of the empty set is all objects: `∅' = G`. -/
theorem attrDeriv_empty : K.attrDeriv ∅ = Set.univ :=
  lowerPolar_empty K.incidence

/-- Indexed bi-union law for attribute derivation: `(⋃ i, ⋃ j, f i j)' = ⋂ i, ⋂ j, (f i j)'`. -/
theorem attrDeriv_iUnion₂ {ι : Sort*} {κ : ι → Sort*} (f : ∀ i, κ i → Set M) :
    K.attrDeriv (⋃ i, ⋃ j, f i j) = ⋂ i, ⋂ j, K.attrDeriv (f i j) :=
  lowerPolar_iUnion₂ K.incidence f

/-- The double-derivation closure operator `A ↦ A''` on object sets
(Definition 2, `definition: derivation operators`). -/
abbrev extentClosureOp : ClosureOperator (Set G) :=
  extentClosure K.incidence

/-- The double-derivation closure operator `B ↦ B''` on attribute sets
(Definition 2, `definition: derivation operators`). -/
abbrev intentClosureOp : ClosureOperator (Set M) :=
  intentClosure K.incidence

/-- The type of formal concepts `𝔅(𝕂)` of a formal context `K`
(Definition 3, `def:formal-concept`), inheriting the complete concept lattice from
`Mathlib.Order.Concept`. -/
abbrev FormalConcept : Type _ :=
  Concept G M K.incidence

/-- The attribute derivation of a formal concept's intent is its extent. -/
theorem attrDeriv_intent (c : K.FormalConcept) : K.attrDeriv c.intent = c.extent :=
  c.lowerPolar_intent

/-- The attribute set `C ⊆ M` respects the classical implication `A → B` iff `A ⊄ C` or `B ⊆ C`
(Definition 4, `def:classical implications`). -/
def impRespectedBy (C A B : Set M) : Prop :=
  A ⊆ C → B ⊆ C

/-- Characterization of `impRespectedBy` in disjunctive form `A ⊄ C ∨ B ⊆ C`. -/
theorem impRespectedBy_iff_not_subset_or_subset {C A B : Set M} :
    impRespectedBy C A B ↔ ¬ A ⊆ C ∨ B ⊆ C := by
  exact imp_iff_not_or

/-- A formal context `K` respects the classical implication `A → B` (`𝕂 ⊨ A → B`) iff every object
intent `{g}'` respects `A → B` (Definition 4, `def:classical implications`). -/
def RespectsImp (A B : Set M) : Prop :=
  ∀ g : G, impRespectedBy (K.objDeriv {g}) A B

/-- Semantic characterization of `K.RespectsImp A B` via object intents. -/
theorem respectsImp_iff {A B : Set M} :
    K.RespectsImp A B ↔ ∀ g : G, impRespectedBy (K.objDeriv {g}) A B := by
  rfl

/-- Equivalence between the object-level definition of `𝕂 ⊨ A → B` and inclusion of object
derivations `A' ⊆ B'` (`main.tex:173`). -/
theorem respectsImp_iff_attrDeriv_subset {A B : Set M} :
    K.RespectsImp A B ↔ K.attrDeriv A ⊆ K.attrDeriv B := by
  constructor
  · intro h g hg
    have hA : A ⊆ K.objDeriv {g} := fun m hm ↦ (mem_upperPolar_singleton _).2 (hg hm)
    have hB : B ⊆ K.objDeriv {g} := h g hA
    exact fun m hm ↦ (mem_upperPolar_singleton _).1 (hB hm)
  · intro h g hA m hm
    have hgA : g ∈ K.attrDeriv A := fun a ha ↦ (mem_upperPolar_singleton _).1 (hA ha)
    exact (mem_upperPolar_singleton _).2 (h hgA hm)

/-- Equivalence between `𝕂 ⊨ A → B` and `B ⊆ A''` (`main.tex:173`). -/
theorem respectsImp_iff_subset_intentClosure {A B : Set M} :
    K.RespectsImp A B ↔ B ⊆ K.objDeriv (K.attrDeriv A) :=
  K.respectsImp_iff_attrDeriv_subset.trans subset_upperPolar_iff_subset_lowerPolar.symm

/-- Two attribute sets `A, B ⊆ M` are semantically equivalent in `K` iff `A' = B'`
(Section 4.3, `main.tex:347`). -/
def AttrEquiv (A B : Set M) : Prop :=
  K.attrDeriv A = K.attrDeriv B

/-- Characterization of `K.AttrEquiv A B` as equality of attribute derivations `A' = B'`. -/
theorem attrEquiv_iff_attrDeriv_eq {A B : Set M} :
    K.AttrEquiv A B ↔ K.attrDeriv A = K.attrDeriv B := by
  rfl

/-- Semantic equivalence `A' = B'` is equivalent to mutual classical implication
`𝕂 ⊨ A → B` and `𝕂 ⊨ B → A`. -/
theorem attrEquiv_iff_respectsImp {A B : Set M} :
    K.AttrEquiv A B ↔ K.RespectsImp A B ∧ K.RespectsImp B A := by
  rw [AttrEquiv, Set.Subset.antisymm_iff, K.respectsImp_iff_attrDeriv_subset,
    K.respectsImp_iff_attrDeriv_subset]

/-- The attribute set `C ⊆ M` respects the negated implication `A → ¬B` iff `A ⊄ C` or `B ⊄ C`
(Definition 11, `def: negation in implication`). -/
def negImpRespectedBy (C A B : Set M) : Prop :=
  ¬ A ⊆ C ∨ ¬ B ⊆ C

/-- Characterization of `negImpRespectedBy`. -/
theorem negImpRespectedBy_iff {C A B : Set M} :
    negImpRespectedBy C A B ↔ ¬ A ⊆ C ∨ ¬ B ⊆ C := by
  rfl

/-- A formal context `K` respects the negated classical implication `A → ¬B` (`𝕂 ⊨ A → ¬B`) iff
every object intent `{g}'` respects `A → ¬B` (Definition 11, `def: negation in implication`). -/
def RespectsNegImp (A B : Set M) : Prop :=
  ∀ g : G, negImpRespectedBy (K.objDeriv {g}) A B

/-- Equivalence between `𝕂 ⊨ A → ¬B` and `A' ∩ B' = ∅`
(Definition 11, `def: negation in implication`, `main.tex:352`). -/
theorem respectsNegImp_iff_inter_eq_empty {A B : Set M} :
    K.RespectsNegImp A B ↔ K.attrDeriv A ∩ K.attrDeriv B = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  constructor
  · intro h g ⟨hgA, hgB⟩
    rcases h g with hA | hB
    · exact hA fun m hm ↦ (mem_upperPolar_singleton _).2 (hgA hm)
    · exact hB fun m hm ↦ (mem_upperPolar_singleton _).2 (hgB hm)
  · intro h g
    by_cases hA : A ⊆ K.objDeriv {g}
    · right
      intro hB
      exact h g ⟨fun m hm ↦ (mem_upperPolar_singleton _).1 (hA hm),
        fun m hm ↦ (mem_upperPolar_singleton _).1 (hB hm)⟩
    · exact Or.inl hA

/-- Object-level relation between `A → B` and `A → ¬B`: if `C` fails to respect `A → B`, then `C`
respects `A → ¬B` (`main.tex:360`). -/
theorem negImpRespectedBy_of_not_impRespectedBy {C A B : Set M}
    (h : ¬ impRespectedBy C A B) : negImpRespectedBy C A B := by
  simp only [impRespectedBy, Classical.not_imp] at h
  exact Or.inr h.2

end FormalContext

/-! ### Section 3: Logical Consequence and Rational Consequence Relations -/

section LogicalConsequence

variable {U L : Type*} (sat : U → L → Prop)

/-- Model-theoretic logical consequence `α ⊨ β`: every valuation satisfying `α` also satisfies `β`
(Definition 5, `definition: logical consequence`, `main.tex:182-185`). -/
def LogicalConsequence (α β : L) : Prop :=
  ∀ u : U, sat u α → sat u β

/-- Semantic characterization of `LogicalConsequence`. -/
theorem logicalConsequence_iff {α β : L} :
    LogicalConsequence sat α β ↔ ∀ u : U, sat u α → sat u β := by
  rfl

/-- Classical entailment `KB ⊨ α`: every valuation satisfying all sentences in `KB` satisfies `α`
(Definition 6, `definition: classical entailment`, `main.tex:189-192`). -/
def ClassicalEntailment (KB : Set L) (α : L) : Prop :=
  ∀ u : U, (∀ φ ∈ KB, sat u φ) → sat u α

/-- Semantic characterization of `ClassicalEntailment`. -/
theorem classicalEntailment_iff {KB : Set L} {α : L} :
    ClassicalEntailment sat KB α ↔ ∀ u : U, (∀ φ ∈ KB, sat u φ) → sat u α := by
  rfl

/-- Logical consequence is reflexive: `α ⊨ α`. -/
theorem logicalConsequence_refl (α : L) : LogicalConsequence sat α α :=
  fun _ h ↦ h

/-- Classical entailment generalizes logical consequence (`main.tex:187`):
`α ⊨ β` iff `{α} ⊨ β`. -/
theorem logicalConsequence_iff_classicalEntailment_singleton {α β : L} :
    LogicalConsequence sat α β ↔ ClassicalEntailment sat {α} β := by
  constructor
  · intro h u hu
    exact h u (hu α rfl)
  · intro h u hu
    exact h u fun φ hφ ↦ (Set.mem_singleton_iff.1 hφ) ▸ hu

/-- The Tarskian consequence operator `Cn(KB) := {α | KB ⊨ α}` as a `ClosureOperator (Set L)`,
satisfying monotonicity, inclusion (extensivity), and idempotence (`main.tex:194-201`). -/
def consequenceClosureOp : ClosureOperator (Set L) :=
  ClosureOperator.mk'
    (fun KB ↦ {α | ClassicalEntailment sat KB α})
    (fun _ _ hSub _ hα u hu ↦ hα u fun φ hφ ↦ hu φ (hSub hφ))
    (fun _ _ hα _ hu ↦ hu _ hα)
    (fun _ _ hα u hu ↦ hα u fun _ hφ ↦ hφ u hu)

/-- Membership in `consequenceClosureOp sat KB` is classical entailment from `KB`. -/
theorem mem_consequenceClosureOp_iff {KB : Set L} {α : L} :
    α ∈ consequenceClosureOp sat KB ↔ ClassicalEntailment sat KB α :=
  Iff.rfl

/-- General KLM rational consequence relation over a Boolean algebra of sentences `F` equipped
with a classical satisfaction relation `sat : U → F → Prop` respecting Boolean operations
(Definition 7, `definition: rational consequence`, `main.tex:232-259`). -/
structure IsRationalConsequence {F : Type*} [BooleanAlgebra F]
    (models : F → F → Prop) (twiddle : F → F → Prop) : Prop where
  /-- Reflexivity: `A |~ A`. -/
  refl : ∀ A, twiddle A A
  /-- Left Logical Equivalence (LLE): from `⊨ A ↔ B` and `A |~ C`, infer `B |~ C`. -/
  lle : ∀ {A B C}, models A B → models B A → twiddle A C → twiddle B C
  /-- Right Weakening (RW): from `⊨ A → B` and `C |~ A`, infer `C |~ B`. -/
  rw : ∀ {A B C}, models A B → twiddle C A → twiddle C B
  /-- Cut: from `A ∧ B |~ C` and `A |~ B`, infer `A |~ C`. -/
  cut : ∀ {A B C}, twiddle (A ⊓ B) C → twiddle A B → twiddle A C
  /-- Or: from `A |~ C` and `B |~ C`, infer `A ∨ B |~ C`. -/
  or_rule : ∀ {A B C}, twiddle A C → twiddle B C → twiddle (A ⊔ B) C
  /-- And: from `A |~ B` and `A |~ C`, infer `A |~ B ∧ C`. -/
  and_rule : ∀ {A B C}, twiddle A B → twiddle A C → twiddle A (B ⊓ C)
  /-- Cautious Monotonicity (CM): from `A |~ B` and `A |~ C`, infer `A ∧ B |~ C`. -/
  cm : ∀ {A B C}, twiddle A B → twiddle A C → twiddle (A ⊓ B) C
  /-- Rational Monotonicity (RM): from `A |~ B` and `A |/~ ¬C`, infer `A ∧ C |~ B`. -/
  rm : ∀ {A B C}, twiddle A B → ¬ twiddle A Cᶜ → twiddle (A ⊓ C) B

end LogicalConsequence

/-! ### Section 4: Extended Formal Contexts, Minimisation, and Non-monotonic Conditionals -/

/-- An extended formal context `𝕂^⪯ = (G, M, I, ⪯)` adds a partial order `⪯` on the set of
objects `G` (Definition 8, `definition-extended_context`, `main.tex:272-275`). Here `order.le g h`
means `g` is more preferred (more typical) than `h`. -/
@[ext]
structure ExtendedFormalContext (G M : Type*) extends FormalContext G M where
  /-- Preference partial order on objects (`g ⪯ h` means `g` is more typical than `h`). -/
  order : PartialOrder G

namespace ExtendedFormalContext

variable {G M : Type*} (K : ExtendedFormalContext G M)

/-- The minimised derivation `B̲' := {g ∈ B' | ¬ ∃ h ∈ B', h ≺ g}` of an attribute set `B ⊆ M`
(Definition 9, `definition: minimised derivation`, `main.tex:283-287`). -/
def minDeriv (B : Set M) : Set G :=
  {g | @Minimal G K.order.toLE (· ∈ K.attrDeriv B) g}

/-- Membership characterization of the minimised derivation `B̲'`
(Definition 9, `definition: minimised derivation`, `main.tex:286`). -/
theorem mem_minDeriv_iff {B : Set M} {g : G} :
    g ∈ K.minDeriv B ↔ g ∈ K.attrDeriv B ∧ ∀ h ∈ K.attrDeriv B, ¬ K.order.lt h g := by
  let _ : PartialOrder G := K.order
  change Minimal (· ∈ K.attrDeriv B) g ↔ _
  rw [minimal_iff_forall_lt]
  exact ⟨fun ⟨hg, hmin⟩ ↦ ⟨hg, fun h hh hlt ↦ hmin hlt hh⟩,
    fun ⟨hg, hmin⟩ ↦ ⟨hg, fun h hlt hh ↦ hmin h hh hlt⟩⟩

/-- The minimised derivation is a subset of the classical attribute derivation: `B̲' ⊆ B'`. -/
theorem minDeriv_subset_attrDeriv (B : Set M) : K.minDeriv B ⊆ K.attrDeriv B :=
  fun _ hg ↦ (K.mem_minDeriv_iff.1 hg).1

/-- The minimised-return operator `B ↦ (B̲')'` on attribute sets (`main.tex:291`). -/
abbrev minReturn (B : Set M) : Set M :=
  K.objDeriv (K.minDeriv B)

/-- Membership in `(B̲')'` holds iff every minimal object with attributes `B` has attribute `m`. -/
theorem mem_minReturn_iff {B : Set M} {m : M} :
    m ∈ K.minReturn B ↔ ∀ g ∈ K.minDeriv B, K.incidence g m :=
  Iff.rfl

/-- An extended formal context `K` respects the non-monotonic conditional `A ⇝ B`
(`𝕂^⪯ ⊨ A ⇝ B`) iff `B ⊆ (A̲')'` (Definition 10, `def non-monotonic conditional`,
`main.tex:312-315`). -/
def RespectsNonMonCond (A B : Set M) : Prop :=
  B ⊆ K.minReturn A

/-- Characterization of `K.RespectsNonMonCond A B` as `B ⊆ (A̲')'`. -/
theorem respectsNonMonCond_iff_subset_minReturn {A B : Set M} :
    K.RespectsNonMonCond A B ↔ B ⊆ K.minReturn A := by
  rfl

/-- Equivalence between `𝕂^⪯ ⊨ A ⇝ B` (`B ⊆ (A̲')'`) and `A̲' ⊆ B'`
(Definition 10, `def non-monotonic conditional`, `main.tex:314`). -/
theorem respectsNonMonCond_iff_minDeriv_subset {A B : Set M} :
    K.RespectsNonMonCond A B ↔ K.minDeriv A ⊆ K.attrDeriv B :=
  subset_upperPolar_iff_subset_lowerPolar

/-- An extended formal context `K` respects the negated non-monotonic conditional `A ⇝ ¬B`
(`𝕂^⪯ ⊨ A ⇝ ¬B`) iff for every `g ∈ A̲'`, `B ⊄ {g}'`
(Definition 12, `def: negation in preferential implcation`, `main.tex:355-358`). -/
def RespectsNegNonMonCond (A B : Set M) : Prop :=
  ∀ g ∈ K.minDeriv A, ¬ B ⊆ K.objDeriv {g}

/-- Characterization of `K.RespectsNegNonMonCond A B` via minimal object intents. -/
theorem respectsNegNonMonCond_iff {A B : Set M} :
    K.RespectsNegNonMonCond A B ↔ ∀ g ∈ K.minDeriv A, ¬ B ⊆ K.objDeriv {g} := by
  rfl

/-- Equivalence between `𝕂^⪯ ⊨ A ⇝ ¬B` and `A̲' ∩ B' = ∅`
(Definition 12, `def: negation in preferential implcation`, `main.tex:357`). -/
theorem respectsNegNonMonCond_iff_inter_eq_empty {A B : Set M} :
    K.RespectsNegNonMonCond A B ↔ K.minDeriv A ∩ K.attrDeriv B = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  constructor
  · intro h g ⟨hgMin, hgB⟩
    exact h g hgMin fun m hm ↦ (mem_upperPolar_singleton _).2 (hgB hm)
  · intro h g hgMin hB
    exact h g ⟨hgMin, fun m hm ↦ (mem_upperPolar_singleton _).1 (hB hm)⟩

/-- Modularity (ranked / strict weak order property) of the object preference order:
`x ≺ y → ∀ z, x ≺ z ∨ z ≺ y`. This is the exact Lehmann–Magidor condition required for
Rational Monotonicity. -/
def IsModular : Prop :=
  ∀ x y z : G, K.order.lt x y → K.order.lt x z ∨ K.order.lt z y

/-- Characterization of modularity of the object preference order. -/
theorem isModular_iff :
    K.IsModular ↔ ∀ x y z : G, K.order.lt x y → K.order.lt x z ∨ K.order.lt z y := by
  rfl

/-- Attribute-logic cumulative consequence relation (with And): satisfies Reflexivity, LLE
(under semantic equivalence `A' = B'`), RW, Cut, And, and Cautious Monotonicity
(Section 4.3, `main.tex:362-366`). -/
structure IsCumulativeAttrConsequence (F : FormalContext G M)
    (rel : Set M → Set M → Prop) : Prop where
  /-- Reflexivity: `A ⇝ A`. -/
  refl : ∀ A, rel A A
  /-- Left Logical Equivalence: from `A' = B'` and `A ⇝ C`, infer `B ⇝ C`. -/
  lle : ∀ {A B C}, F.AttrEquiv A B → rel A C → rel B C
  /-- Right Weakening: from `𝕂 ⊨ A → B` and `C ⇝ A`, infer `C ⇝ B`. -/
  rw : ∀ {A B C}, F.RespectsImp A B → rel C A → rel C B
  /-- Cut: from `A ∪ B ⇝ C` and `A ⇝ B`, infer `A ⇝ C`. -/
  cut : ∀ {A B C}, rel (A ∪ B) C → rel A B → rel A C
  /-- And: from `A ⇝ B` and `A ⇝ C`, infer `A ⇝ B ∪ C`. -/
  and_rule : ∀ {A B C}, rel A B → rel A C → rel A (B ∪ C)
  /-- Cautious Monotonicity: from `A ⇝ B` and `A ⇝ C`, infer `A ∪ B ⇝ C`. -/
  cm : ∀ {A B C}, rel A B → rel A C → rel (A ∪ B) C

/-- Attribute-logic rational consequence relation* (omitting `Or`): a cumulative consequence
relation (with `And`) that also satisfies Rational Monotonicity
(Section 4.3, `main.tex:362-366`). -/
structure IsRationalAttrConsequenceStar (F : FormalContext G M)
    (rel negRel : Set M → Set M → Prop) : Prop extends
    IsCumulativeAttrConsequence F rel where
  /-- Rational Monotonicity: from `A ⇝ B` and `¬(A ⇝ ¬C)`, infer `A ∪ C ⇝ B`. -/
  rm : ∀ {A B C}, rel A B → ¬ negRel A C → rel (A ∪ C) B

/-! ### Section 5: Typical Concepts and Valid Partial Orders -/

/-- The typical concept `((A̲')'', (A̲')')` generated by an attribute set `A ⊆ M`
(Definition 13, `typical concept 1`, `main.tex:379-382`). -/
def typicalConceptOf (A : Set M) : K.FormalConcept :=
  Concept.ofObjects K.incidence (K.minDeriv A)

/-- The extent of `K.typicalConceptOf A` is `(A̲')''`. -/
theorem extent_typicalConceptOf (A : Set M) :
    (K.typicalConceptOf A).extent = K.attrDeriv (K.minReturn A) := by
  rfl

/-- The intent of `K.typicalConceptOf A` is `(A̲')'`. -/
theorem intent_typicalConceptOf (A : Set M) :
    (K.typicalConceptOf A).intent = K.minReturn A := by
  rfl

/-- The set `𝔗(𝕂^⪯)` of all typical concepts of `K`
(Definition 13, `typical concept 1`, `main.tex:379-382`). -/
def typicalConcepts : Set K.FormalConcept :=
  Set.range K.typicalConceptOf

/-- A concept `c` is typical iff it equals `((A̲')'', (A̲')')` for some `A ⊆ M`. -/
theorem mem_typicalConcepts_iff {c : K.FormalConcept} :
    c ∈ K.typicalConcepts ↔ ∃ A : Set M, K.typicalConceptOf A = c := by
  rfl

/-- The typicality map `φ : 𝔅(𝕂) → 𝔅(𝕂)` sending `(A, B)` to `((B̲')'', (B̲')')`
(Definition 14, `map`, `main.tex:388-394`). Its range is `K.typicalConcepts`. -/
def typicalMap (c : K.FormalConcept) : K.FormalConcept :=
  K.typicalConceptOf c.intent

/-- The extent of `φ(A, B)` is `(B̲')''`. -/
theorem extent_typicalMap (c : K.FormalConcept) :
    (K.typicalMap c).extent = K.attrDeriv (K.minReturn c.intent) := by
  rfl

/-- The intent of `φ(A, B)` is `(B̲')'`. -/
theorem intent_typicalMap (c : K.FormalConcept) :
    (K.typicalMap c).intent = K.minReturn c.intent := by
  rfl

/-- The typicality map `φ : 𝔅(𝕂) → 𝔗(𝕂^⪯)` valued in the subtype of typical concepts
(Definition 14, `map`, `main.tex:388-394`). -/
def typicalMapSubtype (c : K.FormalConcept) : K.typicalConcepts :=
  ⟨K.typicalMap c, ⟨c.intent, rfl⟩⟩

/-- Coercion of `typicalMapSubtype` back to `K.FormalConcept` equals `typicalMap`. -/
@[simp]
theorem coe_typicalMapSubtype (c : K.FormalConcept) :
    (K.typicalMapSubtype c : K.FormalConcept) = K.typicalMap c := by
  rfl

/-- A partial order on objects is *valid* iff `A̲' = (A̲')''` for every attribute set `A ⊆ M`
(Definition 15, `def:valid-order`, `main.tex:510-512`). -/
def IsValidOrder : Prop :=
  ∀ A : Set M, K.minDeriv A = K.attrDeriv (K.minReturn A)

/-- Characterization of valid partial orders via `A̲' = (A̲')''`. -/
theorem isValidOrder_iff :
    K.IsValidOrder ↔ ∀ A : Set M, K.minDeriv A = K.attrDeriv (K.minReturn A) := by
  rfl

/-- Validity of the object partial order is equivalent to every minimised derivation `A̲'` being
a formal extent of `K`. -/
theorem isValidOrder_iff_isExtent :
    K.IsValidOrder ↔ ∀ A : Set M, Order.IsExtent K.incidence (K.minDeriv A) := by
  constructor
  · intro h A
    exact Order.isExtent_iff.2 (h A).symm
  · intro h A
    exact (Order.isExtent_iff.1 (h A)).symm

end ExtendedFormalContext

end Papers.arxiv_2410_04184

end
