module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pietro Sabelli, "A topological reading of
   inductive and coinductive definitions in Dependent Type Theory", arXiv:2404.03494,
   https://arxiv.org/abs/2404.03494. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.FixedPoints

/-!
# Extensional Inductive and Coinductive Predicates in the Minimalist Foundation

This module formalizes Section 3.1 of Pietro Sabelli, *A topological reading of
inductive and coinductive definitions in Dependent Type Theory* (`arXiv:2404.03494`), developing
rule sets (axiom sets), derivability and confutability operators, closed and consistent predicates,
extensional inductive and coinductive predicates, classical complement duality, impredicative
topos encodings, and externalized introduction/elimination rules.

## Main declarations

- `Papers.arxiv_2404_03494.RuleSet`: rule/axiom set `(I, C)` over a carrier `A`.
- `Papers.arxiv_2404_03494.RuleSet.derSet`, `Papers.arxiv_2404_03494.RuleSet.confSet`,
  `Papers.arxiv_2404_03494.RuleSet.derHom`, `Papers.arxiv_2404_03494.RuleSet.confHom`:
  derivability and confutability endomorphisms on `Set A`.
- `Papers.arxiv_2404_03494.RuleSet.IsClosed`, `Papers.arxiv_2404_03494.RuleSet.IsConsistent`:
  closed and consistent predicates with iterated monotonicity chains.
- `Papers.arxiv_2404_03494.RuleSet.eInd`, `Papers.arxiv_2404_03494.RuleSet.eCoInd`:
  extensional inductive and coinductive predicates, fixed-point properties, and Knaster–Tarski
  identifications with `OrderHom.lfp` and `OrderHom.gfp`.
- `Papers.arxiv_2404_03494.RuleSet.compl_eInd`, `Papers.arxiv_2404_03494.RuleSet.compl_eCoInd`,
  `Papers.arxiv_2404_03494.RuleSet.eInd_eq_sInter_isClosed`,
  `Papers.arxiv_2404_03494.RuleSet.eCoInd_eq_sUnion_isConsistent`: classical complement duality
  and impredicative encodings.
- `Papers.arxiv_2404_03494.RuleSet.isClosed_iff_external`,
  `Papers.arxiv_2404_03494.RuleSet.least_isClosed_iff_external`,
  `Papers.arxiv_2404_03494.RuleSet.isConsistent_iff_external`,
  `Papers.arxiv_2404_03494.RuleSet.greatest_isConsistent_iff_external`: equivalences between
  internal (`Der`/`Conf`) and externalized rules.

## Source correspondence

- `main.tex` (Section 3.1):
  - Definition 1 (`RuleSet`), Definition 2 (`derSet`, `confSet`), Definition 3 (`IsClosed`,
    `IsConsistent`), rules `\textsf{F-Ind}`/`\textsf{I-Ind}`/`\textsf{E-Ind}` and
    `\textsf{F-CoInd}`/`\textsf{E-CoInd}`/`\textsf{I-CoInd}` (`eInd`, `eCoInd`, `derSet_eInd`,
    `confSet_eCoInd`).
  - Remark 1: `compl_derSet`, `compl_confSet`, `compl_eInd`, `compl_eCoInd`,
    `eInd_eq_sInter_isClosed`, `eCoInd_eq_sUnion_isConsistent`.
  - Lemma 1: `isClosed_iff_external`, `least_isClosed_iff_external`,
    `isConsistent_iff_external`, `greatest_isConsistent_iff_external`.

## Formalization Notes

None.
-/

@[expose] public section

universe u v

namespace Papers.arxiv_2404_03494

/-- A rule set (or axiom set) `(I, C)` over a carrier `A`, consisting of an indexing family
`I : A → Type v` of rules for each conclusion `x : A` and a premise subset `C x y : Set A` for
each rule `y : I x`. -/
@[ext]
structure RuleSet (A : Type u) where
  /-- Indexing family of rules `I(x)` with conclusion `x : A`. -/
  I : A → Type v
  /-- Premise subset `C(x, y) ⊆ A` associated to conclusion `x : A` and rule `y : I(x)`. -/
  C : ∀ x : A, I x → Set A

namespace RuleSet

section Operators

variable {A : Type u} (R : RuleSet.{u, v} A)

/-- Single-step derivability operator `Der_{I,C}(P)` on subsets `P : Set A`: `x ∈ Der_{I,C}(P)`
holds iff there exists a rule `y : I x` all of whose premises `z ∈ C x y` lie in `P`. -/
def derSet (P : Set A) : Set A :=
  {x | ∃ y : R.I x, ∀ z ∈ R.C x y, z ∈ P}

/-- Single-step confutability operator `Conf_{I,C}(P)` on subsets `P : Set A`:
`x ∈ Conf_{I,C}(P)` holds iff every rule `y : I x` has at least one premise `z ∈ C x y` in `P`. -/
def confSet (P : Set A) : Set A :=
  {x | ∀ y : R.I x, ∃ z ∈ R.C x y, z ∈ P}

/-- Definitional unfolding lemma for `RuleSet.derSet`. -/
theorem derSet_def (P : Set A) :
    R.derSet P = {x | ∃ y : R.I x, ∀ z ∈ R.C x y, z ∈ P} :=
  rfl

/-- Definitional unfolding lemma for `RuleSet.confSet`. -/
theorem confSet_def (P : Set A) :
    R.confSet P = {x | ∀ y : R.I x, ∃ z ∈ R.C x y, z ∈ P} :=
  rfl

@[simp, grind =]
theorem mem_derSet {P : Set A} {x : A} :
    x ∈ R.derSet P ↔ ∃ y : R.I x, ∀ z ∈ R.C x y, z ∈ P :=
  Iff.rfl

@[simp, grind =]
theorem mem_confSet {P : Set A} {x : A} :
    x ∈ R.confSet P ↔ ∀ y : R.I x, ∃ z ∈ R.C x y, z ∈ P :=
  Iff.rfl

/-- Monotonicity of `derSet` with respect to subset inclusion. -/
theorem derSet_mono {P Q : Set A} (hPQ : P ⊆ Q) : R.derSet P ⊆ R.derSet Q := by
  intro x ⟨y, hy⟩
  exact ⟨y, fun z hz ↦ hPQ (hy z hz)⟩

/-- Monotonicity of `confSet` with respect to subset inclusion. -/
theorem confSet_mono {P Q : Set A} (hPQ : P ⊆ Q) : R.confSet P ⊆ R.confSet Q := by
  intro x hx y
  obtain ⟨z, hzC, hzP⟩ := hx y
  exact ⟨z, hzC, hPQ hzP⟩

/-- The derivability operator bundled as an order endomorphism `Set A →o Set A`. -/
def derHom : Set A →o Set A where
  toFun := R.derSet
  monotone' _ _ hPQ := R.derSet_mono hPQ

/-- The confutability operator bundled as an order endomorphism `Set A →o Set A`. -/
def confHom : Set A →o Set A where
  toFun := R.confSet
  monotone' _ _ hPQ := R.confSet_mono hPQ

@[simp, grind =]
theorem derHom_apply (P : Set A) : R.derHom P = R.derSet P :=
  rfl

@[simp, grind =]
theorem confHom_apply (P : Set A) : R.confHom P = R.confSet P :=
  rfl

/-- A predicate `P : Set A` is closed with respect to `R` if `Der_{I,C}(P) ⊆ P`. -/
def IsClosed (P : Set A) : Prop :=
  R.derSet P ⊆ P

/-- A predicate `P : Set A` is consistent with respect to `R` if `P ⊆ Conf_{I,C}(P)`. -/
def IsConsistent (P : Set A) : Prop :=
  P ⊆ R.confSet P

/-- Characterization of `R.IsClosed P`. -/
theorem isClosed_iff {P : Set A} : R.IsClosed P ↔ R.derSet P ⊆ P :=
  Iff.rfl

/-- Characterization of `R.IsConsistent P`. -/
theorem isConsistent_iff {P : Set A} : R.IsConsistent P ↔ P ⊆ R.confSet P :=
  Iff.rfl

/-- Iterated derivability along a closed predicate forms a descending chain
`Der^{n+1}(P) ⊆ Der^n(P)`. -/
theorem IsClosed.iterate_succ_le {P : Set A} (hP : R.IsClosed P) (n : ℕ) :
    (R.derHom^[n + 1]) P ⊆ (R.derHom^[n]) P := by
  induction n with
  | zero => exact hP
  | succ n ih =>
    simpa only [Function.iterate_succ_apply', derHom_apply] using R.derSet_mono ih

/-- Iterated confutability along a consistent predicate forms an ascending chain
`Conf^n(P) ⊆ Conf^{n+1}(P)`. -/
theorem IsConsistent.le_iterate_succ {P : Set A} (hP : R.IsConsistent P) (n : ℕ) :
    (R.confHom^[n]) P ⊆ (R.confHom^[n + 1]) P := by
  induction n with
  | zero => exact hP
  | succ n ih =>
    simpa only [Function.iterate_succ_apply', confHom_apply] using R.confSet_mono ih

end Operators

section IndCoInd

variable {A : Type u} (R : RuleSet.{u, v} A)

/-- Inductive membership predicate for `R`: `EIndMem R a` holds iff `a` can be derived in finitely
many steps from the rules of `R`. -/
inductive EIndMem : A → Prop where
  | intro (a : A) (i : R.I a) (h : ∀ x ∈ R.C a i, EIndMem x) : EIndMem a

/-- Extensional inductive predicate `Ind_{I,C} : Set A` generated by the rule set `R`. -/
def eInd : Set A :=
  {a | EIndMem R a}

/-- Extensional coinductive predicate `CoInd_{I,C} : Set A` generated by the rule set `R`,
defined as the greatest fixed point of `confHom`. -/
def eCoInd : Set A :=
  R.confHom.gfp

/-- Introduction rule `\textsf{I-Ind}`: `eInd` is closed under `derSet`. -/
theorem eInd_isClosed : R.IsClosed R.eInd := by
  intro a ⟨i, hi⟩
  exact EIndMem.intro a i hi

/-- Elimination rule `\textsf{E-Ind}`: `eInd` is contained in every closed predicate `P`. -/
theorem eInd_le_of_isClosed {P : Set A} (hP : R.IsClosed P) : R.eInd ⊆ P := by
  intro a ha
  induction ha with
  | intro x i _ ih =>
    exact hP ⟨i, ih⟩

/-- Fixed-point equation `Der_{I,C}(Ind_{I,C}) = Ind_{I,C}` for the inductive predicate. -/
@[simp]
theorem derSet_eInd : R.derSet R.eInd = R.eInd :=
  Set.Subset.antisymm R.eInd_isClosed (R.eInd_le_of_isClosed (R.derSet_mono R.eInd_isClosed))

/-- Identification of `eInd` with the Knaster–Tarski least fixed point `derHom.lfp`. -/
theorem eInd_eq_lfp : R.eInd = R.derHom.lfp := by
  apply Set.Subset.antisymm
  · exact R.eInd_le_of_isClosed R.derHom.map_lfp.le
  · exact R.derHom.lfp_le R.eInd_isClosed

/-- Elimination rule `\textsf{E-CoInd}`: `eCoInd` is consistent with respect to `confSet`. -/
theorem eCoInd_isConsistent : R.IsConsistent R.eCoInd :=
  R.confHom.isGreatest_gfp_le.1

/-- Introduction rule `\textsf{I-CoInd}`: every consistent predicate `P` is contained in
`eCoInd`. -/
theorem le_eCoInd_of_isConsistent {P : Set A} (hP : R.IsConsistent P) : P ⊆ R.eCoInd :=
  R.confHom.le_gfp hP

/-- Fixed-point equation `Conf_{I,C}(CoInd_{I,C}) = CoInd_{I,C}` for the coinductive predicate. -/
@[simp]
theorem confSet_eCoInd : R.confSet R.eCoInd = R.eCoInd :=
  R.confHom.map_gfp

end IndCoInd

section ClassicalAndImpredicative

variable {A : Type u} (R : RuleSet.{u, v} A)

/-- Classical duality between derivability and confutability under complementation:
`(Der_{I,C}(P))ᶜ = Conf_{I,C}(Pᶜ)`. -/
theorem compl_derSet (P : Set A) : (R.derSet P)ᶜ = R.confSet Pᶜ := by
  ext x
  simp only [Set.mem_compl_iff, mem_derSet, mem_confSet, not_exists, not_forall, exists_prop]

/-- Classical duality between confutability and derivability under complementation:
`(Conf_{I,C}(P))ᶜ = Der_{I,C}(Pᶜ)`. -/
theorem compl_confSet (P : Set A) : (R.confSet P)ᶜ = R.derSet Pᶜ := by
  ext x
  simp only [Set.mem_compl_iff, mem_confSet, mem_derSet, not_forall, not_exists, not_and]

/-- Under classical negation, a complement predicate `Pᶜ` is closed iff `P` is consistent. -/
theorem isClosed_compl_iff (P : Set A) : R.IsClosed Pᶜ ↔ R.IsConsistent P := by
  constructor
  · intro hP
    have h1 : (R.confSet P)ᶜ ⊆ Pᶜ := R.compl_confSet P ▸ hP
    exact Set.compl_subset_compl.mp h1
  · intro hP
    rw [IsClosed, ← R.compl_confSet]
    exact Set.compl_subset_compl.mpr hP

/-- Under classical negation, a complement predicate `Pᶜ` is consistent iff `P` is closed. -/
theorem isConsistent_compl_iff (P : Set A) : R.IsConsistent Pᶜ ↔ R.IsClosed P := by
  constructor
  · intro hP
    have h1 : Pᶜ ⊆ (R.derSet P)ᶜ := R.compl_derSet P ▸ hP
    exact Set.compl_subset_compl.mp h1
  · intro hP
    rw [IsConsistent, ← R.compl_derSet]
    exact Set.compl_subset_compl.mpr hP

/-- Classical duality between extensional inductive and coinductive predicates:
`(Ind_{I,C})ᶜ = CoInd_{I,C}`. -/
theorem compl_eInd : (R.eInd)ᶜ = R.eCoInd := by
  apply Set.Subset.antisymm
  · exact R.le_eCoInd_of_isConsistent ((R.isConsistent_compl_iff R.eInd).mpr R.eInd_isClosed)
  · have hclosed : R.IsClosed (R.eCoInd)ᶜ :=
      (R.isClosed_compl_iff R.eCoInd).mpr R.eCoInd_isConsistent
    exact Set.subset_compl_comm.mp (R.eInd_le_of_isClosed hclosed)

/-- Classical duality between extensional coinductive and inductive predicates:
`(CoInd_{I,C})ᶜ = Ind_{I,C}`. -/
theorem compl_eCoInd : (R.eCoInd)ᶜ = R.eInd := by
  rw [← R.compl_eInd, compl_compl]

/-- Impredicative characterization of `eInd` as the intersection of all closed predicates. -/
theorem eInd_eq_sInter_isClosed :
    R.eInd = {x | ∀ P : Set A, R.IsClosed P → x ∈ P} := by
  ext x
  refine ⟨fun hx P hP ↦ R.eInd_le_of_isClosed hP hx, fun hx ↦ hx R.eInd R.eInd_isClosed⟩

/-- Impredicative characterization of `eCoInd` as the union of all consistent predicates. -/
theorem eCoInd_eq_sUnion_isConsistent :
    R.eCoInd = {x | ∃ P : Set A, R.IsConsistent P ∧ x ∈ P} := by
  ext x
  refine ⟨fun hx ↦ ⟨R.eCoInd, R.eCoInd_isConsistent, hx⟩, ?_⟩
  rintro ⟨P, hP, hxP⟩
  exact R.le_eCoInd_of_isConsistent hP hxP

end ClassicalAndImpredicative

section ExternalRules

variable {A : Type u} (R : RuleSet.{u, v} A)

/-- Equivalence between internal closedness `\textsf{I-Ind}` (`Der_{I,C}(Q) ⊆ Q`) and the
externalized introduction rule `\textsf{I-Ind}'`. -/
theorem isClosed_iff_external (Q : Set A) :
    R.IsClosed Q ↔ ∀ (a : A) (i : R.I a), (∀ x ∈ R.C a i, x ∈ Q) → a ∈ Q := by
  constructor
  · intro hQ a i hC
    exact hQ ⟨i, hC⟩
  · rintro hQ a ⟨i, hC⟩
    exact hQ a i hC

/-- Equivalence between the internal elimination schema `\textsf{E-Ind}` and the externalized
elimination rule `\textsf{E-Ind}'`. -/
theorem least_isClosed_iff_external (Q : Set A) :
    (∀ P : Set A, R.IsClosed P → Q ⊆ P) ↔
      ∀ P : Set A,
        (∀ (x : A) (y : R.I x), (∀ z ∈ R.C x y, z ∈ P) → x ∈ P) →
        ∀ a ∈ Q, a ∈ P := by
  constructor
  · intro hQ P hP a ha
    exact hQ P ((R.isClosed_iff_external P).mpr hP) ha
  · intro hQ P hP a ha
    exact hQ P ((R.isClosed_iff_external P).mp hP) a ha

/-- Equivalence between internal consistency `\textsf{E-CoInd}` (`Q ⊆ Conf_{I,C}(Q)`) and the
externalized elimination rule `\textsf{E-CoInd}'`. -/
theorem isConsistent_iff_external (Q : Set A) :
    R.IsConsistent Q ↔ ∀ (a : A) (i : R.I a), a ∈ Q → ∃ x ∈ R.C a i, x ∈ Q := by
  constructor
  · intro hQ a i ha
    exact hQ ha i
  · intro hQ a ha i
    exact hQ a i ha

/-- Equivalence between the internal coinduction schema `\textsf{I-CoInd}` and the externalized
coinduction rule `\textsf{I-CoInd}'`. -/
theorem greatest_isConsistent_iff_external (Q : Set A) :
    (∀ P : Set A, R.IsConsistent P → P ⊆ Q) ↔
      ∀ P : Set A,
        (∀ (x : A) (y : R.I x), x ∈ P → ∃ z ∈ R.C x y, z ∈ P) →
        ∀ a ∈ P, a ∈ Q := by
  constructor
  · intro hQ P hP a ha
    exact hQ P ((R.isConsistent_iff_external P).mpr hP) ha
  · intro hQ P hP a ha
    exact hQ P ((R.isConsistent_iff_external P).mp hP) a ha

end ExternalRules

end RuleSet

end Papers.arxiv_2404_03494
