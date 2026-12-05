module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ineke van der Berg, Andrea De Domenico, Giuseppe Greco, Krishna B. Manoorkar, Alessandra
Palmigiano, and Mattia Panettiere, "Labelled calculi for the logics of rough concepts",
arXiv:2401.10143 (v1), https://arxiv.org/abs/2401.10143v1. Original paper copyright (c) 2024 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2401_10143.BasicLogic
public import Mathlib.Order.Concept

/-!
# Enriched Formal Contexts and Relational Semantics

Relational semantics for the non-distributive modal logic $\mathbf{L}$ over enriched formal
contexts $\mathbb{F} = (A, X, I, R_\Box, R_\Diamond, R_{\rhd})$.

## Main declarations

- Polar identities (`upperPolar_anti_subset`, `lowerPolar_anti_subset`,
  `subset_lowerPolar_iff_subset_upperPolar`, `subset_lowerPolar_upperPolar_self`,
  `subset_upperPolar_lowerPolar_self`, `upperPolar_lowerPolar_upperPolar_eq`,
  `lowerPolar_upperPolar_lowerPolar_eq`, `lowerPolar_sUnion_eq_biInter`,
  `upperPolar_sUnion_eq_biInter`), relational composition (`Papers.arxiv_2401_10143.relComp`),
  $I$-compatibility (`IsICompatAX`, `IsICompatXA`, `IsICompatAA`), and $I$-composition (`iCompAX`,
  `iCompXA`).
- `Papers.arxiv_2401_10143.EnrichedContext`: enriched formal $\mathcal{L}$-contexts with dual
  relations `J`, `RBlackDia`, `RBlackBox`, `RBlackRhd`, concept valuation `EnrichedContext.eval`,
  forcing `EnrichedContext.Forces`, co-forcing `EnrichedContext.CoForces`, model validity
  `EnrichedContext.ValidInModel`, and frame validity `EnrichedContext.ValidOnFrame`.

## Source correspondence

- `main.tex`, `arXiv:2401.10143v1`:
  - `\label{eq:def;round brackets}`: Mathlib `upperPolar`, `lowerPolar`.
  - `\label{lemma: basic}`: `upperPolar_anti_subset`, `lowerPolar_anti_subset`,
    `subset_lowerPolar_iff_subset_upperPolar`, `subset_lowerPolar_upperPolar_self`,
    `subset_upperPolar_lowerPolar_self`, `upperPolar_lowerPolar_upperPolar_eq`,
    `lowerPolar_upperPolar_lowerPolar_eq`, `lowerPolar_sUnion_eq_biInter`,
    `upperPolar_sUnion_eq_biInter`.
  - `\label{ssec:relsem}`: `relComp`, `IsICompatAX`, `IsICompatXA`, `IsICompatAA`, `iCompAX`,
    `iCompXA`, `EnrichedContext`, `EnrichedContext.eval`, `EnrichedContext.Forces`,
    `EnrichedContext.CoForces`, `EnrichedContext.ValidInModel`, `EnrichedContext.ValidOnFrame`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_10143

universe u v w

section PolarAndRelations

variable {U : Type u} {V : Type v} {W : Type w}
variable {A : Type u} {X : Type v}

/-- Antitonicity of `upperPolar` with respect to subset inclusion. -/
theorem upperPolar_anti_subset (T : U → V → Prop) {X₁ X₂ : Set U} (h : X₁ ⊆ X₂) :
    upperPolar T X₂ ⊆ upperPolar T X₁ :=
  upperPolar_anti T h

/-- Antitonicity of `lowerPolar` with respect to subset inclusion. -/
theorem lowerPolar_anti_subset (T : U → V → Prop) {Y₁ Y₂ : Set V} (h : Y₁ ⊆ Y₂) :
    lowerPolar T Y₂ ⊆ lowerPolar T Y₁ :=
  lowerPolar_anti T h

/-- Galois connection equivalence between `lowerPolar` and `upperPolar`. -/
theorem subset_lowerPolar_iff_subset_upperPolar (T : U → V → Prop) (U' : Set U) (V' : Set V) :
    U' ⊆ lowerPolar T V' ↔ V' ⊆ upperPolar T U' :=
  subset_upperPolar_iff_subset_lowerPolar.symm

/-- Every subset is contained in the lower polar of its upper polar. -/
theorem subset_lowerPolar_upperPolar_self (T : U → V → Prop) (U' : Set U) :
    U' ⊆ lowerPolar T (upperPolar T U') :=
  subset_lowerPolar_upperPolar T U'

/-- Every subset is contained in the upper polar of its lower polar. -/
theorem subset_upperPolar_lowerPolar_self (T : U → V → Prop) (V' : Set V) :
    V' ⊆ upperPolar T (lowerPolar T V') :=
  subset_upperPolar_lowerPolar T V'

/-- Triple application `upperPolar ∘ lowerPolar ∘ upperPolar` stabilizes to `upperPolar`. -/
theorem upperPolar_lowerPolar_upperPolar_eq (T : U → V → Prop) (U' : Set U) :
    upperPolar T (lowerPolar T (upperPolar T U')) = upperPolar T U' :=
  upperPolar_lowerPolar_upperPolar T U'

/-- Triple application `lowerPolar ∘ upperPolar ∘ lowerPolar` stabilizes to `lowerPolar`. -/
theorem lowerPolar_upperPolar_lowerPolar_eq (T : U → V → Prop) (V' : Set V) :
    lowerPolar T (upperPolar T (lowerPolar T V')) = lowerPolar T V' :=
  lowerPolar_upperPolar_lowerPolar T V'

/-- `lowerPolar` sends arbitrary unions of families of sets to intersections. -/
theorem lowerPolar_sUnion_eq_biInter (T : U → V → Prop) (Vfam : Set (Set V)) :
    lowerPolar T (⋃₀ Vfam) = ⋂ V' ∈ Vfam, lowerPolar T V' := by
  ext u
  simp only [mem_lowerPolar_iff, Set.mem_sUnion, Set.mem_iInter]
  exact ⟨fun h V' hV' _ hv ↦ h ⟨V', hV', hv⟩, fun h _ ⟨V', hV', hv⟩ ↦ h V' hV' hv⟩

/-- `upperPolar` sends arbitrary unions of families of sets to intersections. -/
theorem upperPolar_sUnion_eq_biInter (T : U → V → Prop) (Ufam : Set (Set U)) :
    upperPolar T (⋃₀ Ufam) = ⋂ U' ∈ Ufam, upperPolar T U' :=
  lowerPolar_sUnion_eq_biInter (Function.swap T) Ufam

/-- Universal composition `R ; S` of two binary relations, defined by
`∀ v, S v w → R u v` (equivalently `u ∈ lowerPolar R (lowerPolar S {w})`). -/
def relComp (R : U → V → Prop) (S : V → W → Prop) (u : U) (w : W) : Prop :=
  ∀ v, S v w → R u v

/-- Definitional expansion of `relComp`. -/
lemma relComp_def (R : U → V → Prop) (S : V → W → Prop) (u : U) (w : W) :
    relComp R S u w = ∀ v, S v w → R u v := rfl

@[simp, grind =]
theorem relComp_iff {R : U → V → Prop} {S : V → W → Prop} {u : U} {w : W} :
    relComp R S u w ↔ ∀ v, S v w → R u v := Iff.rfl

/-- Characterization of `relComp R S u w` as membership in `lowerPolar R (lowerPolar S {w})`. -/
theorem relComp_iff_mem_lowerPolar {R : U → V → Prop} {S : V → W → Prop} {u : U} {w : W} :
    relComp R S u w ↔ u ∈ lowerPolar R (lowerPolar S {w}) := by
  simp [relComp_iff, mem_lowerPolar_iff]

private lemma lowerPolar_eq_biInter_singleton (R : U → V → Prop) (t : Set V) :
    lowerPolar R t = ⋂ v ∈ t, lowerPolar R {v} := by
  ext u
  simp [mem_lowerPolar_iff]

private lemma upperPolar_eq_biInter_singleton (R : U → V → Prop) (s : Set U) :
    upperPolar R s = ⋂ u ∈ s, upperPolar R {u} :=
  lowerPolar_eq_biInter_singleton (Function.swap R) s

/-- $I$-compatibility of a relation `R : A → X → Prop` with respect to an incidence `I : A → X →
Prop`: every singleton lower polar of `R` is an $I$-extent and every singleton upper polar of `R`
is an $I$-intent. -/
def IsICompatAX (I R : A → X → Prop) : Prop :=
  (∀ x, Order.IsExtent I (lowerPolar R {x})) ∧ (∀ a, Order.IsIntent I (upperPolar R {a}))

/-- Definitional expansion of `IsICompatAX`. -/
lemma isICompatAX_def (I R : A → X → Prop) :
    IsICompatAX I R =
      ((∀ x, Order.IsExtent I (lowerPolar R {x})) ∧ (∀ a, Order.IsIntent I (upperPolar R {a}))) :=
  rfl

@[simp, grind =]
theorem isICompatAX_iff {I R : A → X → Prop} :
    IsICompatAX I R ↔
      (∀ x, Order.IsExtent I (lowerPolar R {x})) ∧ (∀ a, Order.IsIntent I (upperPolar R {a})) :=
  Iff.rfl

/-- $I$-compatibility of a relation `R : X → A → Prop` with respect to an incidence `I : A → X →
Prop`: every singleton lower polar of `R` is an $I$-intent and every singleton upper polar of `R`
is an $I$-extent. -/
def IsICompatXA (I : A → X → Prop) (R : X → A → Prop) : Prop :=
  (∀ a, Order.IsIntent I (lowerPolar R {a})) ∧ (∀ x, Order.IsExtent I (upperPolar R {x}))

/-- Definitional expansion of `IsICompatXA`. -/
lemma isICompatXA_def (I : A → X → Prop) (R : X → A → Prop) :
    IsICompatXA I R =
      ((∀ a, Order.IsIntent I (lowerPolar R {a})) ∧ (∀ x, Order.IsExtent I (upperPolar R {x}))) :=
  rfl

@[simp, grind =]
theorem isICompatXA_iff {I : A → X → Prop} {R : X → A → Prop} :
    IsICompatXA I R ↔
      (∀ a, Order.IsIntent I (lowerPolar R {a})) ∧ (∀ x, Order.IsExtent I (upperPolar R {x})) :=
  Iff.rfl

/-- $I$-compatibility of an object relation `R : A → A → Prop` with respect to an incidence
`I : A → X → Prop`: every singleton lower and upper polar of `R` is an $I$-extent. -/
def IsICompatAA (I : A → X → Prop) (R : A → A → Prop) : Prop :=
  (∀ b, Order.IsExtent I (lowerPolar R {b})) ∧ (∀ a, Order.IsExtent I (upperPolar R {a}))

/-- Definitional expansion of `IsICompatAA`. -/
lemma isICompatAA_def (I : A → X → Prop) (R : A → A → Prop) :
    IsICompatAA I R =
      ((∀ b, Order.IsExtent I (lowerPolar R {b})) ∧ (∀ a, Order.IsExtent I (upperPolar R {a}))) :=
  rfl

@[simp, grind =]
theorem isICompatAA_iff {I : A → X → Prop} {R : A → A → Prop} :
    IsICompatAA I R ↔
      (∀ b, Order.IsExtent I (lowerPolar R {b})) ∧ (∀ a, Order.IsExtent I (upperPolar R {a})) :=
  Iff.rfl

/-- Any incidence `I` is $I$-compatible with itself. -/
theorem isICompatAX_self (I : A → X → Prop) : IsICompatAX I I :=
  ⟨fun _ ↦ Order.isExtent_lowerPolar, fun _ ↦ Order.isIntent_upperPolar⟩

/-- The converse `Function.swap I` of any incidence `I` is $I$-compatible. -/
theorem isICompatXA_swap_self (I : A → X → Prop) : IsICompatXA I (Function.swap I) :=
  ⟨fun _ ↦ Order.isIntent_upperPolar, fun _ ↦ Order.isExtent_lowerPolar⟩

/-- Swapping `R : A → X → Prop` turns `IsICompatAX` into `IsICompatXA`. -/
theorem isICompatXA_swap_iff {I R : A → X → Prop} :
    IsICompatXA I (Function.swap R) ↔ IsICompatAX I R :=
  and_comm

/-- Swapping `R : X → A → Prop` turns `IsICompatXA` into `IsICompatAX`. -/
theorem isICompatAX_swap_iff {I : A → X → Prop} {R : X → A → Prop} :
    IsICompatAX I (Function.swap R) ↔ IsICompatXA I R :=
  and_comm

/-- Swapping `R : A → A → Prop` preserves `IsICompatAA`. -/
theorem isICompatAA_swap_iff {I : A → X → Prop} {R : A → A → Prop} :
    IsICompatAA I (Function.swap R) ↔ IsICompatAA I R :=
  and_comm

/-- For an $I$-compatible relation `R : A → X → Prop`, `lowerPolar R t` is an $I$-extent for every
set `t : Set X`. -/
theorem IsICompatAX.isExtent_lowerPolar {I R : A → X → Prop} (h : IsICompatAX I R) (t : Set X) :
    Order.IsExtent I (lowerPolar R t) := by
  rw [lowerPolar_eq_biInter_singleton]
  exact Order.IsExtent.iInter₂ _ fun x _ ↦ h.1 x

/-- For an $I$-compatible relation `R : A → X → Prop`, `upperPolar R s` is an $I$-intent for every
set `s : Set A`. -/
theorem IsICompatAX.isIntent_upperPolar {I R : A → X → Prop} (h : IsICompatAX I R) (s : Set A) :
    Order.IsIntent I (upperPolar R s) := by
  rw [upperPolar_eq_biInter_singleton]
  exact Order.IsIntent.iInter₂ _ fun a _ ↦ h.2 a

/-- For an $I$-compatible relation `R : X → A → Prop`, `lowerPolar R s` is an $I$-intent for every
set `s : Set A`. -/
theorem IsICompatXA.isIntent_lowerPolar {I : A → X → Prop} {R : X → A → Prop}
    (h : IsICompatXA I R) (s : Set A) :
    Order.IsIntent I (lowerPolar R s) := by
  rw [lowerPolar_eq_biInter_singleton]
  exact Order.IsIntent.iInter₂ _ fun a _ ↦ h.1 a

/-- For an $I$-compatible relation `R : X → A → Prop`, `upperPolar R t` is an $I$-extent for every
set `t : Set X`. -/
theorem IsICompatXA.isExtent_upperPolar {I : A → X → Prop} {R : X → A → Prop}
    (h : IsICompatXA I R) (t : Set X) :
    Order.IsExtent I (upperPolar R t) := by
  rw [upperPolar_eq_biInter_singleton]
  exact Order.IsExtent.iInter₂ _ fun x _ ↦ h.2 x

/-- For an $I$-compatible relation `R : A → A → Prop`, `lowerPolar R s` is an $I$-extent for every
set `s : Set A`. -/
theorem IsICompatAA.isExtent_lowerPolar {I : A → X → Prop} {R : A → A → Prop}
    (h : IsICompatAA I R) (s : Set A) :
    Order.IsExtent I (lowerPolar R s) := by
  rw [lowerPolar_eq_biInter_singleton]
  exact Order.IsExtent.iInter₂ _ fun b _ ↦ h.1 b

/-- For an $I$-compatible relation `R : A → A → Prop`, `upperPolar R s` is an $I$-extent for every
set `s : Set A`. -/
theorem IsICompatAA.isExtent_upperPolar {I : A → X → Prop} {R : A → A → Prop}
    (h : IsICompatAA I R) (s : Set A) :
    Order.IsExtent I (upperPolar R s) := by
  rw [upperPolar_eq_biInter_singleton]
  exact Order.IsExtent.iInter₂ _ fun a _ ↦ h.2 a

/-- $I$-composition of two relations `R S : A → X → Prop`, defined by
`a ∈ lowerPolar R (upperPolar I (lowerPolar S {x}))`. -/
def iCompAX (I R S : A → X → Prop) (a : A) (x : X) : Prop :=
  a ∈ lowerPolar R (upperPolar I (lowerPolar S {x}))

/-- Definitional expansion of `iCompAX`. -/
lemma iCompAX_def (I R S : A → X → Prop) (a : A) (x : X) :
    iCompAX I R S a x = (a ∈ lowerPolar R (upperPolar I (lowerPolar S {x}))) := rfl

@[simp, grind =]
theorem iCompAX_iff {I R S : A → X → Prop} {a : A} {x : X} :
    iCompAX I R S a x ↔ a ∈ lowerPolar R (upperPolar I (lowerPolar S {x})) := Iff.rfl

/-- Characterization of `iCompAX` in terms of `relComp` and `Function.swap I`. -/
theorem iCompAX_eq_relComp {I R S : A → X → Prop} {a : A} {x : X} :
    iCompAX I R S a x ↔ relComp R (relComp (Function.swap I) S) a x := by
  simp [iCompAX_iff, relComp_iff, mem_lowerPolar_iff, mem_upperPolar_iff]

/-- $I$-composition of two relations `R S : X → A → Prop`, defined by
`x ∈ lowerPolar R (lowerPolar I (lowerPolar S {a}))`. -/
def iCompXA (I : A → X → Prop) (R S : X → A → Prop) (x : X) (a : A) : Prop :=
  x ∈ lowerPolar R (lowerPolar I (lowerPolar S {a}))

/-- Definitional expansion of `iCompXA`. -/
lemma iCompXA_def (I : A → X → Prop) (R S : X → A → Prop) (x : X) (a : A) :
    iCompXA I R S x a = (x ∈ lowerPolar R (lowerPolar I (lowerPolar S {a}))) := rfl

@[simp, grind =]
theorem iCompXA_iff {I : A → X → Prop} {R S : X → A → Prop} {x : X} {a : A} :
    iCompXA I R S x a ↔ x ∈ lowerPolar R (lowerPolar I (lowerPolar S {a})) := Iff.rfl

/-- Characterization of `iCompXA` in terms of `relComp` and `I`. -/
theorem iCompXA_eq_relComp {I : A → X → Prop} {R S : X → A → Prop} {x : X} {a : A} :
    iCompXA I R S x a ↔ relComp R (relComp I S) x a := by
  simp [iCompXA_iff, relComp_iff, mem_lowerPolar_iff]

end PolarAndRelations

section EnrichedContextAndSemantics

/-- An enriched formal $\mathcal{L}$-context $\mathbb{F} = (A, X, I, R_\Box, R_\Diamond,
R_{\rhd})$ consisting of a polarity $(A, X, I)$ and three $I$-compatible modal relations. -/
@[ext]
structure EnrichedContext (A : Type u) (X : Type v) where
  /-- Incidence relation between objects `A` and features `X`. -/
  I : A → X → Prop
  /-- Accessibility relation `RBox : A → X → Prop` interpreting $\Box$. -/
  RBox : A → X → Prop
  /-- Accessibility relation `RDia : X → A → Prop` interpreting $\Diamond$. -/
  RDia : X → A → Prop
  /-- Accessibility relation `RRhd : A → A → Prop` interpreting ${\rhd}$. -/
  RRhd : A → A → Prop
  /-- $I$-compatibility of `RBox`. -/
  rBox_compat : IsICompatAX I RBox
  /-- $I$-compatibility of `RDia`. -/
  rDia_compat : IsICompatXA I RDia
  /-- $I$-compatibility of `RRhd`. -/
  rRhd_compat : IsICompatAA I RRhd

namespace EnrichedContext

variable {A : Type u} {X : Type v} {PropVar : Type w}

/-- The dual incidence relation $J \subseteq X \times A$ defined by `x J a ↔ a I x`. -/
def J (F : EnrichedContext A X) : X → A → Prop := Function.swap F.I

/-- Definitional expansion of `EnrichedContext.J`. -/
lemma j_def (F : EnrichedContext A X) : F.J = Function.swap F.I := rfl

@[simp, grind =]
theorem j_iff {F : EnrichedContext A X} {x : X} {a : A} : F.J x a ↔ F.I a x := Iff.rfl

/-- The converse relation $R_{\Diamondblack} \subseteq X \times A$ of `F.RBox`. -/
def RBlackDia (F : EnrichedContext A X) : X → A → Prop := Function.swap F.RBox

/-- Definitional expansion of `EnrichedContext.RBlackDia`. -/
lemma rBlackDia_def (F : EnrichedContext A X) : F.RBlackDia = Function.swap F.RBox := rfl

@[simp, grind =]
theorem rBlackDia_iff {F : EnrichedContext A X} {x : X} {a : A} :
    F.RBlackDia x a ↔ F.RBox a x := Iff.rfl

/-- The converse relation $R_\blacksquare \subseteq A \times X$ of `F.RDia`. -/
def RBlackBox (F : EnrichedContext A X) : A → X → Prop := Function.swap F.RDia

/-- Definitional expansion of `EnrichedContext.RBlackBox`. -/
lemma rBlackBox_def (F : EnrichedContext A X) : F.RBlackBox = Function.swap F.RDia := rfl

@[simp, grind =]
theorem rBlackBox_iff {F : EnrichedContext A X} {a : A} {x : X} :
    F.RBlackBox a x ↔ F.RDia x a := Iff.rfl

/-- The converse relation $R_\blacktriangleright \subseteq A \times A$ of `F.RRhd`. -/
def RBlackRhd (F : EnrichedContext A X) : A → A → Prop := Function.swap F.RRhd

/-- Definitional expansion of `EnrichedContext.RBlackRhd`. -/
lemma rBlackRhd_def (F : EnrichedContext A X) : F.RBlackRhd = Function.swap F.RRhd := rfl

@[simp, grind =]
theorem rBlackRhd_iff {F : EnrichedContext A X} {a b : A} :
    F.RBlackRhd a b ↔ F.RRhd b a := Iff.rfl

/-- The converse relation `F.RBlackDia` is $I$-compatible. -/
theorem rBlackDia_compat (F : EnrichedContext A X) : IsICompatXA F.I F.RBlackDia :=
  isICompatXA_swap_iff.mpr F.rBox_compat

/-- The converse relation `F.RBlackBox` is $I$-compatible. -/
theorem rBlackBox_compat (F : EnrichedContext A X) : IsICompatAX F.I F.RBlackBox :=
  isICompatAX_swap_iff.mpr F.rDia_compat

/-- The converse relation `F.RBlackRhd` is $I$-compatible. -/
theorem rBlackRhd_compat (F : EnrichedContext A X) : IsICompatAA F.I F.RBlackRhd :=
  isICompatAA_swap_iff.mpr F.rRhd_compat

/-- Homomorphic interpretation of $\mathcal{L}$-formulas in the concept lattice `Concept A X F.I`
under a valuation `V : PropVar → Concept A X F.I`. -/
def eval (F : EnrichedContext A X) (V : PropVar → Concept A X F.I) :
    Formula PropVar → Concept A X F.I
  | .bot => ⊥
  | .top => ⊤
  | .var p => V p
  | .and φ ψ => F.eval V φ ⊓ F.eval V ψ
  | .or φ ψ => F.eval V φ ⊔ F.eval V ψ
  | .box φ => Concept.ofIsExtent F.I _ (F.rBox_compat.isExtent_lowerPolar (F.eval V φ).intent)
  | .dia φ => Concept.ofIsIntent F.I _ (F.rDia_compat.isIntent_lowerPolar (F.eval V φ).extent)
  | .rhd φ => Concept.ofIsExtent F.I _ (F.rRhd_compat.isExtent_lowerPolar (F.eval V φ).extent)

/-- Structural match expansion of `EnrichedContext.eval`. -/
lemma eval_def (F : EnrichedContext A X) (V : PropVar → Concept A X F.I) (φ : Formula PropVar) :
    F.eval V φ = match φ with
      | .bot => ⊥
      | .top => ⊤
      | .var p => V p
      | .and ψ χ => F.eval V ψ ⊓ F.eval V χ
      | .or ψ χ => F.eval V ψ ⊔ F.eval V χ
      | .box ψ => Concept.ofIsExtent F.I _ (F.rBox_compat.isExtent_lowerPolar (F.eval V ψ).intent)
      | .dia ψ => Concept.ofIsIntent F.I _ (F.rDia_compat.isIntent_lowerPolar (F.eval V ψ).extent)
      | .rhd ψ =>
          Concept.ofIsExtent F.I _ (F.rRhd_compat.isExtent_lowerPolar (F.eval V ψ).extent) := by
  cases φ <;> rfl

@[simp, grind =]
theorem eval_bot (F : EnrichedContext A X) (V : PropVar → Concept A X F.I) :
    F.eval V .bot = ⊥ := rfl

@[simp, grind =]
theorem eval_top (F : EnrichedContext A X) (V : PropVar → Concept A X F.I) :
    F.eval V .top = ⊤ := rfl

@[simp, grind =]
theorem eval_var (F : EnrichedContext A X) (V : PropVar → Concept A X F.I) (p : PropVar) :
    F.eval V (.var p) = V p := rfl

@[simp, grind =]
theorem eval_and (F : EnrichedContext A X) (V : PropVar → Concept A X F.I)
    (φ ψ : Formula PropVar) :
    F.eval V (φ.and ψ) = F.eval V φ ⊓ F.eval V ψ := rfl

@[simp, grind =]
theorem eval_or (F : EnrichedContext A X) (V : PropVar → Concept A X F.I)
    (φ ψ : Formula PropVar) :
    F.eval V (φ.or ψ) = F.eval V φ ⊔ F.eval V ψ := rfl

@[simp, grind =]
theorem eval_box (F : EnrichedContext A X) (V : PropVar → Concept A X F.I)
    (φ : Formula PropVar) :
    F.eval V φ.box =
      Concept.ofIsExtent F.I _ (F.rBox_compat.isExtent_lowerPolar (F.eval V φ).intent) := rfl

@[simp, grind =]
theorem eval_dia (F : EnrichedContext A X) (V : PropVar → Concept A X F.I)
    (φ : Formula PropVar) :
    F.eval V φ.dia =
      Concept.ofIsIntent F.I _ (F.rDia_compat.isIntent_lowerPolar (F.eval V φ).extent) := rfl

@[simp, grind =]
theorem eval_rhd (F : EnrichedContext A X) (V : PropVar → Concept A X F.I)
    (φ : Formula PropVar) :
    F.eval V φ.rhd =
      Concept.ofIsExtent F.I _ (F.rRhd_compat.isExtent_lowerPolar (F.eval V φ).extent) := rfl

/-- Object forcing relation `(F, V), a ⊩ φ`, defined as membership `a ∈ (F.eval V φ).extent`. -/
def Forces (F : EnrichedContext A X) (V : PropVar → Concept A X F.I) (a : A)
    (φ : Formula PropVar) : Prop :=
  a ∈ (F.eval V φ).extent

/-- Definitional expansion of `EnrichedContext.Forces`. -/
lemma forces_def (F : EnrichedContext A X) (V : PropVar → Concept A X F.I) (a : A)
    (φ : Formula PropVar) :
    F.Forces V a φ = (a ∈ (F.eval V φ).extent) := rfl

theorem forces_iff {F : EnrichedContext A X} {V : PropVar → Concept A X F.I} {a : A}
    {φ : Formula PropVar} :
    F.Forces V a φ ↔ a ∈ (F.eval V φ).extent := Iff.rfl

/-- Feature co-forcing relation `(F, V), x ≻ φ`, defined as membership
`x ∈ (F.eval V φ).intent`. -/
def CoForces (F : EnrichedContext A X) (V : PropVar → Concept A X F.I) (x : X)
    (φ : Formula PropVar) : Prop :=
  x ∈ (F.eval V φ).intent

/-- Definitional expansion of `EnrichedContext.CoForces`. -/
lemma coForces_def (F : EnrichedContext A X) (V : PropVar → Concept A X F.I) (x : X)
    (φ : Formula PropVar) :
    F.CoForces V x φ = (x ∈ (F.eval V φ).intent) := rfl

theorem coForces_iff {F : EnrichedContext A X} {V : PropVar → Concept A X F.I} {x : X}
    {φ : Formula PropVar} :
    F.CoForces V x φ ↔ x ∈ (F.eval V φ).intent := Iff.rfl

section ForcingClauses

variable {F : EnrichedContext A X} {V : PropVar → Concept A X F.I} {a : A} {x : X}
variable {p : PropVar} {φ ψ : Formula PropVar}

@[simp, grind =]
theorem forces_var : F.Forces V a (.var p) ↔ a ∈ (V p).extent := Iff.rfl

@[simp, grind =]
theorem coForces_var : F.CoForces V x (.var p) ↔ x ∈ (V p).intent := Iff.rfl

@[simp]
theorem forces_top (F : EnrichedContext A X) (V : PropVar → Concept A X F.I) (a : A) :
    F.Forces V a .top :=
  trivial

@[simp, grind =]
theorem coForces_top : F.CoForces V x .top ↔ ∀ a, F.I a x := by
  simp [coForces_iff, mem_upperPolar_iff]

@[simp]
theorem coForces_bot (F : EnrichedContext A X) (V : PropVar → Concept A X F.I) (x : X) :
    F.CoForces V x .bot :=
  trivial

@[simp, grind =]
theorem forces_bot : F.Forces V a .bot ↔ ∀ x, F.I a x := by
  simp [forces_iff, mem_lowerPolar_iff]

@[simp, grind =]
theorem forces_and : F.Forces V a (φ.and ψ) ↔ F.Forces V a φ ∧ F.Forces V a ψ := Iff.rfl

/-- Co-forcing clause for conjunction: `x` co-forces `φ ∧ ψ` iff every object forcing `φ ∧ ψ`
is `I`-related to `x`. -/
theorem coForces_and : F.CoForces V x (φ.and ψ) ↔ ∀ a, F.Forces V a (φ.and ψ) → F.I a x := by
  simp [coForces_iff, forces_iff, mem_upperPolar_iff]

@[simp, grind =]
theorem coForces_or : F.CoForces V x (φ.or ψ) ↔ F.CoForces V x φ ∧ F.CoForces V x ψ := Iff.rfl

/-- Forcing clause for disjunction: `a` forces `φ ∨ ψ` iff every feature co-forcing `φ ∨ ψ`
is `I`-related to `a`. -/
theorem forces_or : F.Forces V a (φ.or ψ) ↔ ∀ x, F.CoForces V x (φ.or ψ) → F.I a x := by
  simp [forces_iff, coForces_iff, mem_lowerPolar_iff]

@[simp, grind =]
theorem forces_box : F.Forces V a φ.box ↔ ∀ x, F.CoForces V x φ → F.RBox a x := by
  simp [forces_iff, coForces_iff, mem_lowerPolar_iff]

/-- Co-forcing clause for $\Box$: `x` co-forces $\Box \varphi$ iff every object forcing
$\Box \varphi$ is `I`-related to `x`. -/
theorem coForces_box : F.CoForces V x φ.box ↔ ∀ a, F.Forces V a φ.box → F.I a x := by
  simp [coForces_iff, forces_iff, mem_upperPolar_iff]

@[simp, grind =]
theorem coForces_dia : F.CoForces V x φ.dia ↔ ∀ a, F.Forces V a φ → F.RDia x a := by
  simp [coForces_iff, forces_iff, mem_lowerPolar_iff]

/-- Forcing clause for $\Diamond$: `a` forces $\Diamond \varphi$ iff every feature co-forcing
$\Diamond \varphi$ is `I`-related to `a`. -/
theorem forces_dia : F.Forces V a φ.dia ↔ ∀ x, F.CoForces V x φ.dia → F.I a x := by
  simp [forces_iff, coForces_iff, mem_lowerPolar_iff]

@[simp, grind =]
theorem forces_rhd : F.Forces V a φ.rhd ↔ ∀ b, F.Forces V b φ → F.RRhd a b := by
  simp [forces_iff, mem_lowerPolar_iff]

/-- Co-forcing clause for ${\rhd}$: `x` co-forces ${\rhd} \varphi$ iff every object forcing
${\rhd} \varphi$ is `I`-related to `x`. -/
theorem coForces_rhd : F.CoForces V x φ.rhd ↔ ∀ a, F.Forces V a φ.rhd → F.I a x := by
  simp [coForces_iff, forces_iff, mem_upperPolar_iff]

end ForcingClauses

/-- Simultaneous syntactic substitution `φ.substAll σ` evaluates to evaluating `φ` under the
pulled-back valuation `fun p ↦ F.eval V (σ p)`. -/
@[simp, grind =]
theorem eval_substAll (F : EnrichedContext A X) (V : PropVar → Concept A X F.I)
    (σ : PropVar → Formula PropVar) (φ : Formula PropVar) :
    F.eval V (φ.substAll σ) = F.eval (fun p ↦ F.eval V (σ p)) φ := by
  induction φ <;> simp_all

/-- Single-variable syntactic substitution `φ.subst p χ` evaluates to evaluating `φ` under the
updated valuation replacing `p` with `F.eval V χ`. -/
@[simp, grind =]
theorem eval_subst (F : EnrichedContext A X) (V : PropVar → Concept A X F.I)
    (φ : Formula PropVar) (p : PropVar) (χ : Formula PropVar) :
    F.eval V (φ.subst p χ) =
      F.eval (by classical exact Function.update V p (F.eval V χ)) φ := by
  rw [Formula.subst_def, eval_substAll]
  congr 1
  funext q
  classical
  by_cases hq : q = p
  · subst hq; simp
  · simp [hq]

/-- Model validity `(F, V) ⊨ φ ⊢ ψ`, defined as `F.eval V φ ≤ F.eval V ψ` in the concept lattice.
-/
def ValidInModel (F : EnrichedContext A X) (V : PropVar → Concept A X F.I)
    (φ ψ : Formula PropVar) : Prop :=
  F.eval V φ ≤ F.eval V ψ

/-- Definitional expansion of `EnrichedContext.ValidInModel`. -/
lemma validInModel_def (F : EnrichedContext A X) (V : PropVar → Concept A X F.I)
    (φ ψ : Formula PropVar) :
    F.ValidInModel V φ ψ = (F.eval V φ ≤ F.eval V ψ) := rfl

theorem validInModel_iff {F : EnrichedContext A X} {V : PropVar → Concept A X F.I}
    {φ ψ : Formula PropVar} :
    F.ValidInModel V φ ψ ↔ F.eval V φ ≤ F.eval V ψ := Iff.rfl

/-- Model validity `F.ValidInModel V φ ψ` holds iff `(F.eval V φ).extent ⊆ (F.eval V ψ).extent`.
-/
theorem validInModel_iff_extent_subset {F : EnrichedContext A X} {V : PropVar → Concept A X F.I}
    {φ ψ : Formula PropVar} :
    F.ValidInModel V φ ψ ↔ (F.eval V φ).extent ⊆ (F.eval V ψ).extent := Iff.rfl

/-- Model validity `F.ValidInModel V φ ψ` holds iff `(F.eval V ψ).intent ⊆ (F.eval V φ).intent`.
-/
theorem validInModel_iff_intent_subset {F : EnrichedContext A X} {V : PropVar → Concept A X F.I}
    {φ ψ : Formula PropVar} :
    F.ValidInModel V φ ψ ↔ (F.eval V ψ).intent ⊆ (F.eval V φ).intent :=
  Concept.intent_subset_intent_iff.symm

/-- Model validity `F.ValidInModel V φ ψ` holds iff forcing `φ` implies forcing `ψ` at all
objects. -/
theorem validInModel_iff_forces {F : EnrichedContext A X} {V : PropVar → Concept A X F.I}
    {φ ψ : Formula PropVar} :
    F.ValidInModel V φ ψ ↔ ∀ a, F.Forces V a φ → F.Forces V a ψ := Iff.rfl

/-- Model validity `F.ValidInModel V φ ψ` holds iff co-forcing `ψ` implies co-forcing `φ` at all
features. -/
theorem validInModel_iff_coForces {F : EnrichedContext A X} {V : PropVar → Concept A X F.I}
    {φ ψ : Formula PropVar} :
    F.ValidInModel V φ ψ ↔ ∀ x, F.CoForces V x ψ → F.CoForces V x φ :=
  Concept.intent_subset_intent_iff.symm

/-- Frame validity `F ⊨ φ ⊢ ψ`: `F.ValidInModel V φ ψ` for every valuation `V`. -/
def ValidOnFrame (F : EnrichedContext A X) (φ ψ : Formula PropVar) : Prop :=
  ∀ V : PropVar → Concept A X F.I, F.ValidInModel V φ ψ

/-- Definitional expansion of `EnrichedContext.ValidOnFrame`. -/
lemma validOnFrame_def (F : EnrichedContext A X) (φ ψ : Formula PropVar) :
    F.ValidOnFrame φ ψ = ∀ V : PropVar → Concept A X F.I, F.ValidInModel V φ ψ := rfl

@[simp, grind =]
theorem validOnFrame_iff {F : EnrichedContext A X} {φ ψ : Formula PropVar} :
    F.ValidOnFrame φ ψ ↔ ∀ V : PropVar → Concept A X F.I, F.ValidInModel V φ ψ := Iff.rfl

end EnrichedContext

end EnrichedContextAndSemantics

end Papers.arxiv_2401_10143
