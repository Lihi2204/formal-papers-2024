module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timo Eckhardt, David J. Pym,
   "Base-extension Semantics for Modal Logic", arXiv:2401.13597 (v2),
   https://arxiv.org/abs/2401.13597. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_13597.ClassicalRules
public import PaperLib.Logic.ProofTheory.SequentCalculus.Defs
public import Mathlib.Order.Zorn

import Mathlib.Tactic.Push
import Mathlib.Tactic.Tauto

/-!
# Classical Base-Extension Semantics

Formalization of classical propositional base-extension semantics under standard Lean axioms,
following Sandqvist and Makinson as presented in Section 2 of Eckhardt and Pym,
*Base-extension Semantics for Modal Logic* (`arXiv:2401.13597v2`).

Propositional formulas reuse `PropForm At` (`var`, `bot`, `imp`), on which validity at a base
(`ClassicalValidAt`), consequence (`ClassicalEntailsAt`), global validity (`ClassicalValid`),
consistency (`IsConsistent`), and maximal consistency (`IsMaxConsistent`) are defined and analyzed
via canonical valuation bases (`maxBase`).

## Main declarations

- `Papers.arxiv_2401_13597.ClassicalValidAt`, `Papers.arxiv_2401_13597.ClassicalEntailsAt`,
  `Papers.arxiv_2401_13597.ClassicalValid`, `Papers.arxiv_2401_13597.IsInconsistent`,
  `Papers.arxiv_2401_13597.IsConsistent`: classical base-extension satisfaction, hypothetical
  entailment, validity, and consistency, together with semantic counterexamples motivating the
  clauses for $\bot$ and $\lor$.
- `Papers.arxiv_2401_13597.ClassicalValidAt.mono`,
  `Papers.arxiv_2401_13597.ClassicalEntailsAt.mono`,
  `Papers.arxiv_2401_13597.ClassicalValidAt.of_isInconsistent`: base-extension monotonicity and
  ex falso quodlibet on inconsistent bases.
- `Papers.arxiv_2401_13597.IsMaxConsistent`, `Papers.arxiv_2401_13597.maxBase`,
  `Papers.arxiv_2401_13597.IsMaxConsistent.classicalValidAt_imp_iff`,
  `Papers.arxiv_2401_13597.exists_isMaxConsistent_superset_not_classicalValidAt`,
  `Papers.arxiv_2401_13597.IsUniqueMaxSuperset`,
  `Papers.arxiv_2401_13597.classicalValidAt_iff_of_isUniqueMaxSuperset`: maximally-consistent
  bases, representation via `maxBase`, classical truth-functional behavior of $\bot$ and $\to$,
  refutation-preserving maximal extension, and equivalence of validity with a unique maximal
  consistent superset.

## Source correspondence

- `modalPTS.tex` (`\label{Sec:Classical}`, lines 139–271): section
  overview.
- `modalPTS.tex` (`\label{def:classicalLanguage}`, lines 156–162):
  reuses `PropForm` (`var`, `bot`, `imp`) and derived connectives `PropForm.neg`, `PropForm.or`,
  `PropForm.and` from `PaperLib.Logic.ProofTheory.SequentCalculus.Defs`.
- `modalPTS.tex` (`\label{satisfaction}`, lines 166–182):
  `ClassicalValidAt`, `ClassicalEntailsAt`, `ClassicalValid`, `IsInconsistent`, `IsConsistent`,
  `classicalValidAt_imp_iff_entailsAt`, `isInconsistent_iff`, `isConsistent_iff`.
- `modalPTS.tex` (remarks on $\bot$, $\neg$, and $\lor$,
  lines 184–193): `AltBotNeverValidAt`, `not_altBotNeverValidAt_empty_dne`,
  `not_classicalValidAt_empty_var`, `not_classicalValidAt_empty_neg_var`,
  `not_forall_superset_classicalValidAt_var_or_neg`, `classicalValidAt_empty_var_or_neg`,
  `classicalValid_dne`.
- `modalPTS.tex` (`\label{ClassicalMonotonicity}`, lines 196–199):
  `ClassicalValidAt.mono`, `ClassicalEntailsAt.mono`, `classicalEntailsAt_empty_iff`,
  `ClassicalValidAt.of_isInconsistent`.
- `modalPTS.tex` (`\label{MaxConDef}`, lines 208–212):
  `IsMaxConsistent`, `isMaxConsistent_iff_eq_of_isConsistent`, `isInconsistent_of_ssubset`,
  `maxBase`, `baseClosure_maxBase`, `isMaxConsistent_maxBase`,
  `eq_maxBase_baseClosure_of_isMaxConsistent`, `maxBase_injective`,
  `not_finite_of_isMaxConsistent`.
- `modalPTS.tex` (`\label{ClassicalBehaviour}`, lines 217–225):
  `IsMaxConsistent.not_classicalValidAt_bot`, `IsMaxConsistent.classicalValidAt_imp_iff`,
  `IsMaxConsistent.classicalValidAt_neg_iff`, `IsMaxConsistent.classicalValidAt_or_iff`,
  `IsMaxConsistent.classicalValidAt_and_iff`.
- `modalPTS.tex` (`\label{MaxCon}`, lines 231–244):
  `exists_isMaxConsistent_superset_not_mem_baseClosure`,
  `IsConsistent.exists_isMaxConsistent_superset`,
  `exists_isMaxConsistent_superset_not_classicalValidAt`.
- `modalPTS.tex` (`\label{AlmostMaxCon}`, lines 248–266):
  `IsUniqueMaxSuperset`, `IsMaxConsistent.isUniqueMaxSuperset_self`,
  `IsUniqueMaxSuperset.of_subset`, `subset_of_isConsistent_of_isUniqueMaxSuperset`,
  `classicalValidAt_iff_of_isUniqueMaxSuperset`, `exists_strict_isUniqueMaxSuperset_nat`.

## Formalization Notes

None.
-/

@[expose] public section

universe u

namespace Papers.arxiv_2401_13597

/-! ### Classical Validity, Entailment, Consistency, and Connective Remarks -/

/-- Classical base-extension satisfaction $\Vdash_{\mathscr{B}} \varphi$ of a propositional formula
`φ : PropForm At` at a base `B : Base At`. -/
def ClassicalValidAt {At : Type u} (B : Base At) : PropForm At → Prop
  | .var p => p ∈ baseClosure B
  | .bot => ∀ p : At, p ∈ baseClosure B
  | .imp φ ψ => ∀ C : Base At, B ⊆ C → ClassicalValidAt C φ → ClassicalValidAt C ψ

/-- Hypothetical classical base-extension consequence $\Gamma \Vdash_{\mathscr{B}} \varphi$:
at every superset base `C ⊇ B` satisfying all formulas in `Γ`, `φ` also holds. -/
def ClassicalEntailsAt {At : Type u} (B : Base At) (Γ : Set (PropForm At)) (φ : PropForm At) :
    Prop :=
  ∀ C : Base At, B ⊆ C → (∀ ψ ∈ Γ, ClassicalValidAt C ψ) → ClassicalValidAt C φ

/-- Global classical base-extension validity: `φ` holds at every base `B : Base At`. -/
def ClassicalValid {At : Type u} (φ : PropForm At) : Prop :=
  ∀ B : Base At, ClassicalValidAt B φ

/-- A base `B` is inconsistent iff $\Vdash_{\mathscr{B}} \bot$ holds. -/
def IsInconsistent {At : Type u} (B : Base At) : Prop :=
  ClassicalValidAt B .bot

/-- A base `B` is consistent iff $\nVdash_{\mathscr{B}} \bot$ holds. -/
def IsConsistent {At : Type u} (B : Base At) : Prop :=
  ¬ ClassicalValidAt B .bot

/-- Satisfaction clause for atomic formulas:
$\Vdash_{\mathscr{B}} p \iff p \in \overline{\mathscr{B}}$. -/
@[simp, grind =]
theorem classicalValidAt_var {At : Type u} {B : Base At} {p : At} :
    ClassicalValidAt B (.var p) ↔ p ∈ baseClosure B := Iff.rfl

/-- Satisfaction clause for $\bot$:
$\Vdash_{\mathscr{B}} \bot \iff \forall p,\, p \in \overline{\mathscr{B}}$. -/
@[simp, grind =]
theorem classicalValidAt_bot {At : Type u} {B : Base At} :
    ClassicalValidAt B .bot ↔ ∀ p : At, p ∈ baseClosure B := Iff.rfl

/-- Satisfaction clause for $\varphi \to \psi$ via base extensions `C ⊇ B`. -/
@[simp, grind =]
theorem classicalValidAt_imp {At : Type u} {B : Base At} {φ ψ : PropForm At} :
    ClassicalValidAt B (φ.imp ψ) ↔
      ∀ C : Base At, B ⊆ C → ClassicalValidAt C φ → ClassicalValidAt C ψ := Iff.rfl

/-- Definitional expansion of `ClassicalEntailsAt`. -/
lemma classicalEntailsAt_def {At : Type u} (B : Base At) (Γ : Set (PropForm At))
    (φ : PropForm At) :
    ClassicalEntailsAt B Γ φ =
      ∀ C : Base At, B ⊆ C → (∀ ψ ∈ Γ, ClassicalValidAt C ψ) → ClassicalValidAt C φ := rfl

/-- Unfolding equivalence for `ClassicalEntailsAt`. -/
theorem classicalEntailsAt_iff {At : Type u} {B : Base At} {Γ : Set (PropForm At)}
    {φ : PropForm At} :
    ClassicalEntailsAt B Γ φ ↔
      ∀ C : Base At, B ⊆ C → (∀ ψ ∈ Γ, ClassicalValidAt C ψ) → ClassicalValidAt C φ := Iff.rfl

/-- Equivalence between implication validity $\Vdash_{\mathscr{B}} \varphi \to \psi$ and singleton
entailment $\{\varphi\} \Vdash_{\mathscr{B}} \psi$. -/
theorem classicalValidAt_imp_iff_entailsAt {At : Type u} {B : Base At} {φ ψ : PropForm At} :
    ClassicalValidAt B (φ.imp ψ) ↔ ClassicalEntailsAt B {φ} ψ := by
  simp [ClassicalEntailsAt]

/-- Definitional expansion of `ClassicalValid`. -/
lemma classicalValid_def {At : Type u} (φ : PropForm At) :
    ClassicalValid φ = ∀ B : Base At, ClassicalValidAt B φ := rfl

/-- Characterization of `ClassicalValid`. -/
@[simp, grind =]
theorem classicalValid_iff {At : Type u} {φ : PropForm At} :
    ClassicalValid φ ↔ ∀ B : Base At, ClassicalValidAt B φ := Iff.rfl

/-- Definitional expansion of `IsInconsistent`. -/
lemma isInconsistent_def {At : Type u} (B : Base At) :
    IsInconsistent B = ClassicalValidAt B .bot := rfl

/-- Definitional expansion of `IsConsistent`. -/
lemma isConsistent_def {At : Type u} (B : Base At) :
    IsConsistent B = ¬ ClassicalValidAt B .bot := rfl

/-- A base `B` is inconsistent iff its closure `baseClosure B` is all of `At`. -/
theorem isInconsistent_iff {At : Type u} {B : Base At} :
    IsInconsistent B ↔ baseClosure B = Set.univ := by
  simp [IsInconsistent, Set.eq_univ_iff_forall]

/-- A base `B` is consistent iff some basic sentence does not belong to `baseClosure B`. -/
theorem isConsistent_iff {At : Type u} {B : Base At} :
    IsConsistent B ↔ ∃ p : At, p ∉ baseClosure B := by
  simp [IsConsistent]

/-- A base `B` is consistent iff `baseClosure B ≠ Set.univ`. -/
theorem isConsistent_iff_baseClosure_ne_univ {At : Type u} {B : Base At} :
    IsConsistent B ↔ baseClosure B ≠ Set.univ := by
  rw [IsConsistent, ← isInconsistent_def, isInconsistent_iff]

/-- Negation of `IsInconsistent` is `IsConsistent`. -/
@[simp, grind =]
theorem not_isInconsistent_iff_isConsistent {At : Type u} {B : Base At} :
    ¬ IsInconsistent B ↔ IsConsistent B := Iff.rfl

/-- Negation of `IsConsistent` is `IsInconsistent`. -/
@[simp, grind =]
theorem not_isConsistent_iff_isInconsistent {At : Type u} {B : Base At} :
    ¬ IsConsistent B ↔ IsInconsistent B :=
  Classical.not_not

/-- Over any nonempty basic language, the empty base is consistent. -/
@[simp]
theorem isConsistent_empty {At : Type u} [Nonempty At] : IsConsistent (∅ : Base At) := by
  obtain ⟨p⟩ := ‹Nonempty At›
  exact isConsistent_iff.mpr ⟨p, by simp⟩

/-- The universal base `Set.univ` is inconsistent. -/
@[simp]
theorem isInconsistent_univ {At : Type u} : IsInconsistent (Set.univ : Base At) := by
  rw [isInconsistent_iff, baseClosure_univ]

/-- Inconsistency is upward closed under base inclusion. -/
theorem IsInconsistent.mono {At : Type u} {B C : Base At} (hBC : B ⊆ C)
    (hB : IsInconsistent B) : IsInconsistent C :=
  fun p ↦ baseClosure_mono hBC (hB p)

/-- Consistency is downward closed under base inclusion. -/
theorem IsConsistent.mono {At : Type u} {B C : Base At} (hBC : B ⊆ C)
    (hC : IsConsistent C) : IsConsistent B :=
  fun hB ↦ hC (IsInconsistent.mono hBC hB)

/-- Alternative satisfaction relation in which $\bot$ is never satisfied at any base, formalizing
Makinson's counterexample showing why classical base-extension semantics cannot evaluate $\bot$ as
universally unsatisfied. -/
def AltBotNeverValidAt {At : Type u} (B : Base At) : PropForm At → Prop
  | .var p => p ∈ baseClosure B
  | .bot => False
  | .imp φ ψ => ∀ C : Base At, B ⊆ C → AltBotNeverValidAt C φ → AltBotNeverValidAt C ψ

/-- Atomic clause for `AltBotNeverValidAt`. -/
@[simp, grind =]
theorem altBotNeverValidAt_var {At : Type u} {B : Base At} {p : At} :
    AltBotNeverValidAt B (.var p) ↔ p ∈ baseClosure B := Iff.rfl

/-- Falsum clause for `AltBotNeverValidAt`. -/
@[simp, grind =]
theorem altBotNeverValidAt_bot {At : Type u} {B : Base At} :
    AltBotNeverValidAt B .bot ↔ False := Iff.rfl

/-- Implication clause for `AltBotNeverValidAt`. -/
@[simp, grind =]
theorem altBotNeverValidAt_imp {At : Type u} {B : Base At} {φ ψ : PropForm At} :
    AltBotNeverValidAt B (φ.imp ψ) ↔
      ∀ C : Base At, B ⊆ C → AltBotNeverValidAt C φ → AltBotNeverValidAt C ψ := Iff.rfl

/-- Under `AltBotNeverValidAt`, no base satisfies $p \to \bot$ because `Set.univ` extends every
base and satisfies `p` without satisfying $\bot$. -/
theorem not_altBotNeverValidAt_neg_var {At : Type u} (B : Base At) (p : At) :
    ¬ AltBotNeverValidAt B (PropForm.var p).neg := by
  intro h
  exact h Set.univ (Set.subset_univ B) (by simp)

/-- Under `AltBotNeverValidAt`, $(p \to \bot) \to \bot$ holds vacuously at the empty base. -/
theorem altBotNeverValidAt_empty_double_neg_var {At : Type u} (p : At) :
    AltBotNeverValidAt (∅ : Base At) (PropForm.var p).neg.neg :=
  fun C _ hneg ↦ False.elim (not_altBotNeverValidAt_neg_var C p hneg)

/-- Makinson's counterexample: under `AltBotNeverValidAt`, double-negation elimination
$((p \to \bot) \to \bot) \to p$ fails at the empty base for every atom `p`. -/
theorem not_altBotNeverValidAt_empty_dne {At : Type u} (p : At) :
    ¬ AltBotNeverValidAt (∅ : Base At) (((PropForm.var p).neg.neg).imp (.var p)) := by
  intro hdne
  have hp : AltBotNeverValidAt (∅ : Base At) (.var p) :=
    hdne ∅ Set.Subset.rfl (altBotNeverValidAt_empty_double_neg_var p)
  simp at hp

/-- At the empty base, no atomic formula `var p` is classically valid. -/
theorem not_classicalValidAt_empty_var {At : Type u} (p : At) :
    ¬ ClassicalValidAt (∅ : Base At) (.var p) := by
  simp

/-- Closure of the singleton axiom base `{BaseRule.ofAxiom p}` is `{p}`. -/
@[simp, grind =]
theorem baseClosure_singleton_ofAxiom {At : Type u} (p : At) :
    baseClosure ({BaseRule.ofAxiom p} : Base At) = {p} := by
  apply Set.Subset.antisymm
  · refine baseClosure_minimal ?_
    intro r hr _
    rw [Set.mem_singleton_iff.mp hr]
    exact Set.mem_singleton p
  · exact Set.singleton_subset_iff.mpr (mem_baseClosure_of_ofAxiom (Set.mem_singleton _))

/-- Over a nontrivial basic language (`[Nontrivial At]`), `(var p).imp .bot` fails at the empty
base because adjoining `BaseRule.ofAxiom p` satisfies `var p` while omitting any distinct atom. -/
theorem not_classicalValidAt_empty_neg_var {At : Type u} [Nontrivial At] (p : At) :
    ¬ ClassicalValidAt (∅ : Base At) ((PropForm.var p).imp .bot) := by
  obtain ⟨q, hqp⟩ := exists_ne p
  intro hneg
  have hbot : ClassicalValidAt ({BaseRule.ofAxiom p} : Base At) .bot :=
    hneg {BaseRule.ofAxiom p} (Set.empty_subset _) (by simp)
  have hq : q ∈ baseClosure ({BaseRule.ofAxiom p} : Base At) := hbot q
  rw [baseClosure_singleton_ofAxiom, Set.mem_singleton_iff] at hq
  exact hqp hq

/-- Over a nontrivial basic language, neither `var p` nor `(var p).neg` holds at `∅`, so a naive
pointwise disjunction clause would invalidate excluded middle at `∅`. -/
theorem not_classicalValidAt_empty_var_or_neg {At : Type u} [Nontrivial At] (p : At) :
    ¬ (ClassicalValidAt (∅ : Base At) (.var p) ∨
        ClassicalValidAt (∅ : Base At) (PropForm.var p).neg) := by
  rintro (hp | hneg)
  · exact not_classicalValidAt_empty_var p hp
  · exact not_classicalValidAt_empty_neg_var p hneg

/-- Over a nontrivial basic language, the hypothetical disjunction clause
`∀ C ⊇ ∅, ClassicalValidAt C (var p) ∨ ClassicalValidAt C (var p).neg` also fails at `C = ∅`. -/
theorem not_forall_superset_classicalValidAt_var_or_neg {At : Type u} [Nontrivial At] (p : At) :
    ¬ ∀ C : Base At, (∅ : Base At) ⊆ C →
      ClassicalValidAt C (.var p) ∨ ClassicalValidAt C (PropForm.var p).neg :=
  fun h ↦ not_classicalValidAt_empty_var_or_neg p (h ∅ Set.Subset.rfl)

/-- For the defined classical disjunction `φ.or ψ = (φ → ⊥) → ψ`, the law of excluded middle
`φ.or φ.neg` is classically valid at all bases. -/
theorem classicalValid_or_neg {At : Type u} (φ : PropForm At) :
    ClassicalValid (φ.or φ.neg) :=
  fun _ _ _ h ↦ h

/-- In particular, `(var p).or (var p).neg` holds at the empty base `∅` under
`ClassicalValidAt`. -/
theorem classicalValidAt_empty_var_or_neg {At : Type u} (p : At) :
    ClassicalValidAt (∅ : Base At) ((PropForm.var p).or (PropForm.var p).neg) :=
  classicalValid_or_neg (.var p) ∅

/-! ### Base-Extension Monotonicity and Ex Falso Quodlibet -/

/-- Base-extension monotonicity for formulas: if $\Vdash_{\mathscr{B}} \varphi$ and
$\mathscr{B} \subseteq \mathscr{C}$, then $\Vdash_{\mathscr{C}} \varphi$. -/
theorem ClassicalValidAt.mono {At : Type u} {B C : Base At} {φ : PropForm At}
    (h : ClassicalValidAt B φ) (hBC : B ⊆ C) : ClassicalValidAt C φ := by
  induction φ generalizing B C with
  | var p => exact baseClosure_mono hBC h
  | bot => exact fun p ↦ baseClosure_mono hBC (h p)
  | imp ψ χ _ _ => exact fun D hCD hψ ↦ h D (hBC.trans hCD) hψ

/-- Base-extension monotonicity for hypothetical consequence: if
$\Gamma \Vdash_{\mathscr{B}} \varphi$ and $\mathscr{B} \subseteq \mathscr{C}$, then
$\Gamma \Vdash_{\mathscr{C}} \varphi$. -/
theorem ClassicalEntailsAt.mono {At : Type u} {B C : Base At} {Γ : Set (PropForm At)}
    {φ : PropForm At} (h : ClassicalEntailsAt B Γ φ) (hBC : B ⊆ C) :
    ClassicalEntailsAt C Γ φ :=
  fun D hCD hΓ ↦ h D (hBC.trans hCD) hΓ

/-- Consequence from the empty hypothesis set coincides with formula satisfaction at `B`. -/
@[simp, grind =]
theorem classicalEntailsAt_empty_iff {At : Type u} {B : Base At} {φ : PropForm At} :
    ClassicalEntailsAt B ∅ φ ↔ ClassicalValidAt B φ :=
  ⟨fun h ↦ h B Set.Subset.rfl (fun _ hmem ↦ False.elim hmem),
    fun h _ hBC _ ↦ h.mono hBC⟩

/-- Ex falso quodlibet on inconsistent bases: every formula `φ` holds at an inconsistent base
`B`. -/
theorem ClassicalValidAt.of_isInconsistent {At : Type u} {B : Base At}
    (hB : IsInconsistent B) (φ : PropForm At) : ClassicalValidAt B φ := by
  induction φ generalizing B with
  | var p => exact hB p
  | bot => exact hB
  | imp _ _ _ ihχ => exact fun C hBC _ ↦ ihχ (IsInconsistent.mono hBC hB)

/-! ### Maximally-Consistent Bases and Canonical Valuation Bases -/

/-- A base `B` is maximally-consistent iff it is consistent and for every base rule `δ`, either
`δ ∈ B` or `insert δ B` is inconsistent. -/
def IsMaxConsistent {At : Type u} (B : Base At) : Prop :=
  IsConsistent B ∧ ∀ δ : BaseRule At, δ ∈ B ∨ IsInconsistent (insert δ B)

/-- Definitional expansion of `IsMaxConsistent`. -/
lemma isMaxConsistent_def {At : Type u} (B : Base At) :
    IsMaxConsistent B = (IsConsistent B ∧ ∀ δ : BaseRule At, δ ∈ B ∨ IsInconsistent (insert δ B)) :=
  rfl

/-- Characterization of `IsMaxConsistent`. -/
@[simp, grind =]
theorem isMaxConsistent_iff {At : Type u} {B : Base At} :
    IsMaxConsistent B ↔ IsConsistent B ∧ ∀ δ : BaseRule At, δ ∈ B ∨ IsInconsistent (insert δ B) :=
  Iff.rfl

/-- Every maximally-consistent base is consistent. -/
theorem IsMaxConsistent.isConsistent {At : Type u} {B : Base At} (hB : IsMaxConsistent B) :
    IsConsistent B := hB.1

/-- Dichotomy for rules over a maximally-consistent base `B`: every rule either belongs to `B` or
renders `insert δ B` inconsistent. -/
theorem IsMaxConsistent.mem_or_isInconsistent_insert {At : Type u} {B : Base At}
    (hB : IsMaxConsistent B) (δ : BaseRule At) :
    δ ∈ B ∨ IsInconsistent (insert δ B) := hB.2 δ

/-- Any consistent superset `C ⊇ B` of a maximally-consistent base `B` equals `B`. -/
theorem IsMaxConsistent.eq_of_subset_of_isConsistent {At : Type u} {B C : Base At}
    (hB : IsMaxConsistent B) (hBC : B ⊆ C) (hC : IsConsistent C) : C = B := by
  refine Set.Subset.antisymm (fun δ hδC ↦ ?_) hBC
  rcases hB.2 δ with hδB | hins
  · exact hδB
  · exact False.elim (hC (IsInconsistent.mono (Set.insert_subset hδC hBC) hins))

/-- `IsMaxConsistent B` is equivalent to consistency of `B` together with maximality among all
consistent bases under set inclusion. -/
theorem isMaxConsistent_iff_eq_of_isConsistent {At : Type u} {B : Base At} :
    IsMaxConsistent B ↔ IsConsistent B ∧ ∀ C : Base At, B ⊆ C → IsConsistent C → C = B := by
  constructor
  · exact fun hB ↦ ⟨hB.1, fun _ hBC hC ↦ hB.eq_of_subset_of_isConsistent hBC hC⟩
  · rintro ⟨hB, hmax⟩
    refine ⟨hB, fun δ ↦ ?_⟩
    by_cases hcons : IsConsistent (insert δ B)
    · left
      have heq := hmax (insert δ B) (Set.subset_insert δ B) hcons
      rw [← heq]
      exact Set.mem_insert δ B
    · exact Or.inr (not_isConsistent_iff_isInconsistent.mp hcons)

/-- Every strict superset `C ⊃ B` of a maximally-consistent base `B` is inconsistent. -/
theorem isInconsistent_of_ssubset {At : Type u} {B C : Base At}
    (hB : IsMaxConsistent B) (hBC : B ⊂ C) : IsInconsistent C := by
  rw [← not_isConsistent_iff_isInconsistent]
  intro hC
  exact hBC.ne (hB.eq_of_subset_of_isConsistent hBC.subset hC).symm

/-- Canonical base associated to an atomic truth set `T : Set At`, consisting of all base rules
that preserve membership in `T`. -/
def maxBase {At : Type u} (T : Set At) : Base At :=
  {r : BaseRule At | (r.premises : Set At) ⊆ T → r.conclusion ∈ T}

/-- Definitional expansion of `maxBase`. -/
lemma maxBase_def {At : Type u} (T : Set At) :
    maxBase T = {r : BaseRule At | (r.premises : Set At) ⊆ T → r.conclusion ∈ T} := rfl

/-- Membership characterization for `maxBase T`. -/
@[simp, grind =]
theorem mem_maxBase_iff {At : Type u} {T : Set At} {r : BaseRule At} :
    r ∈ maxBase T ↔ ((r.premises : Set At) ⊆ T → r.conclusion ∈ T) := Iff.rfl

/-- A base `B` is contained in `maxBase T` iff `T` is closed under `B`. -/
theorem subset_maxBase_iff_isClosedUnder {At : Type u} {B : Base At} {T : Set At} :
    B ⊆ maxBase T ↔ IsClosedUnder B T := Iff.rfl

/-- Every base `B` is contained in `maxBase (baseClosure B)`. -/
theorem subset_maxBase_baseClosure {At : Type u} (B : Base At) :
    B ⊆ maxBase (baseClosure B) :=
  isClosedUnder_baseClosure B

/-- The closure of `maxBase T` recovers `T` identically. -/
@[simp, grind =]
theorem baseClosure_maxBase {At : Type u} (T : Set At) : baseClosure (maxBase T) = T := by
  apply Set.Subset.antisymm
  · exact baseClosure_minimal (fun _ hr ↦ hr)
  · intro p hp
    exact mem_baseClosure_of_ofAxiom (mem_maxBase_iff.mpr fun _ ↦ hp)

/-- `maxBase T` is consistent iff `T ≠ Set.univ`. -/
theorem isConsistent_maxBase_iff {At : Type u} {T : Set At} :
    IsConsistent (maxBase T) ↔ T ≠ Set.univ := by
  rw [isConsistent_iff_baseClosure_ne_univ, baseClosure_maxBase]

/-- For every proper subset `T ≠ Set.univ` of `At`, `maxBase T` is maximally-consistent. -/
theorem isMaxConsistent_maxBase {At : Type u} {T : Set At} (hT : T ≠ Set.univ) :
    IsMaxConsistent (maxBase T) := by
  refine ⟨isConsistent_maxBase_iff.mpr hT, fun δ ↦ ?_⟩
  by_cases hδ : δ ∈ maxBase T
  · exact Or.inl hδ
  · right
    rw [mem_maxBase_iff] at hδ
    push Not at hδ
    rcases hδ with ⟨hprem, hconc⟩
    have hT_sub : T ⊆ baseClosure (insert δ (maxBase T)) := by
      simpa only [baseClosure_maxBase] using baseClosure_mono (Set.subset_insert δ (maxBase T))
    have hδ_mem : δ.conclusion ∈ baseClosure (insert δ (maxBase T)) :=
      mem_baseClosure_of_rule (Set.mem_insert δ _) (hprem.trans hT_sub)
    intro p
    have hsingle : BaseRule.ofSingle δ.conclusion p ∈ maxBase T := by
      rw [mem_maxBase_iff]
      intro hsub
      exact False.elim (hconc (hsub (by simp)))
    exact mem_baseClosure_of_rule (Set.mem_insert_of_mem δ hsingle) (by simpa using hδ_mem)

/-- Every maximally-consistent base `B` is uniquely determined by its atomic closure via
`B = maxBase (baseClosure B)`. -/
theorem eq_maxBase_baseClosure_of_isMaxConsistent {At : Type u} {B : Base At}
    (hB : IsMaxConsistent B) : B = maxBase (baseClosure B) := by
  have hT : baseClosure B ≠ Set.univ :=
    isConsistent_iff_baseClosure_ne_univ.mp hB.isConsistent
  exact (hB.eq_of_subset_of_isConsistent (subset_maxBase_baseClosure B)
    (isConsistent_maxBase_iff.mpr hT)).symm

/-- `maxBase` is injective on subsets of `At`. -/
theorem maxBase_injective {At : Type u} : Function.Injective (maxBase (At := At)) := by
  intro T₁ T₂ h
  have hcl := congrArg baseClosure h
  simpa only [baseClosure_maxBase] using hcl

/-- Over an infinite basic language, no maximally-consistent base is finite. -/
theorem not_finite_of_isMaxConsistent {At : Type u} [Infinite At] {B : Base At}
    (hB : IsMaxConsistent B) : ¬ B.Finite := by
  obtain ⟨p₀, hp₀⟩ := isConsistent_iff.mp hB.isConsistent
  have hsub : Set.range (BaseRule.ofSingle p₀) ⊆ B := by
    rw [eq_maxBase_baseClosure_of_isMaxConsistent hB]
    rintro _ ⟨q, rfl⟩
    rw [mem_maxBase_iff]
    intro hprem
    exact False.elim (hp₀ (hprem (by simp)))
  have hinf : (Set.range (BaseRule.ofSingle p₀)).Infinite :=
    Set.infinite_range_of_injective (BaseRule.ofSingle_right_injective p₀)
  exact hinf.mono hsub

/-! ### Classical Connective Behavior, Maximal Extension, and Unique Maximal Supersets -/

/-- At any maximally-consistent base `B`, $\bot$ is not valid. -/
theorem IsMaxConsistent.not_classicalValidAt_bot {At : Type u} {B : Base At}
    (hB : IsMaxConsistent B) : ¬ ClassicalValidAt B .bot :=
  hB.1

/-- At any maximally-consistent base `B`, implication behaves truth-functionally:
$\Vdash_{\mathscr{B}} \varphi \to \psi$ holds iff either $\nVdash_{\mathscr{B}} \varphi$ or
$\Vdash_{\mathscr{B}} \psi$. -/
theorem IsMaxConsistent.classicalValidAt_imp_iff {At : Type u} {B : Base At}
    (hB : IsMaxConsistent B) (φ ψ : PropForm At) :
    ClassicalValidAt B (φ.imp ψ) ↔ (¬ ClassicalValidAt B φ ∨ ClassicalValidAt B ψ) := by
  constructor
  · intro himp
    by_cases hφ : ClassicalValidAt B φ
    · exact Or.inr (himp B Set.Subset.rfl hφ)
    · exact Or.inl hφ
  · intro h C hBC hCφ
    by_cases hC : IsConsistent C
    · have heq : C = B := hB.eq_of_subset_of_isConsistent hBC hC
      subst heq
      rcases h with hnotφ | hBψ
      · exact False.elim (hnotφ hCφ)
      · exact hBψ
    · exact ClassicalValidAt.of_isInconsistent (not_isConsistent_iff_isInconsistent.mp hC) ψ

/-- At any maximally-consistent base `B`, negation behaves truth-functionally:
$\Vdash_{\mathscr{B}} \neg \varphi \iff \nVdash_{\mathscr{B}} \varphi$. -/
theorem IsMaxConsistent.classicalValidAt_neg_iff {At : Type u} {B : Base At}
    (hB : IsMaxConsistent B) (φ : PropForm At) :
    ClassicalValidAt B φ.neg ↔ ¬ ClassicalValidAt B φ := by
  rw [PropForm.neg_def, hB.classicalValidAt_imp_iff, or_iff_left hB.not_classicalValidAt_bot]

/-- At any maximally-consistent base `B`, defined disjunction behaves truth-functionally:
$\Vdash_{\mathscr{B}} \varphi \lor \psi \iff
\Vdash_{\mathscr{B}} \varphi \lor \Vdash_{\mathscr{B}} \psi$. -/
theorem IsMaxConsistent.classicalValidAt_or_iff {At : Type u} {B : Base At}
    (hB : IsMaxConsistent B) (φ ψ : PropForm At) :
    ClassicalValidAt B (φ.or ψ) ↔ (ClassicalValidAt B φ ∨ ClassicalValidAt B ψ) := by
  rw [PropForm.or_def, hB.classicalValidAt_imp_iff, ← PropForm.neg_def,
    hB.classicalValidAt_neg_iff, Classical.not_not]

/-- At any maximally-consistent base `B`, defined conjunction behaves truth-functionally:
$\Vdash_{\mathscr{B}} \varphi \land \psi \iff
\Vdash_{\mathscr{B}} \varphi \land \Vdash_{\mathscr{B}} \psi$. -/
theorem IsMaxConsistent.classicalValidAt_and_iff {At : Type u} {B : Base At}
    (hB : IsMaxConsistent B) (φ ψ : PropForm At) :
    ClassicalValidAt B (φ.and ψ) ↔ (ClassicalValidAt B φ ∧ ClassicalValidAt B ψ) := by
  rw [PropForm.and_def, ← PropForm.neg_def, hB.classicalValidAt_neg_iff,
    hB.classicalValidAt_imp_iff, ← PropForm.neg_def, hB.classicalValidAt_neg_iff]
  tauto

/-- Lindenbaum extension avoiding an unprovable atom: if `p ∉ baseClosure B`, then `B` extends to
a maximally-consistent base `B_star ⊇ B` with `p ∉ baseClosure B_star` (proved via Zorn's Lemma). -/
theorem exists_isMaxConsistent_superset_not_mem_baseClosure {At : Type u} {B : Base At} {p : At}
    (hp : p ∉ baseClosure B) :
    ∃ B_star : Base At, B ⊆ B_star ∧ IsMaxConsistent B_star ∧ p ∉ baseClosure B_star := by
  let ℱ : Set (Base At) := {C : Base At | B ⊆ C ∧ p ∉ baseClosure C}
  have hchain : ∀ 𝒞 ⊆ ℱ, IsChain (· ⊆ ·) 𝒞 → 𝒞.Nonempty → ∃ ub ∈ ℱ, ∀ C ∈ 𝒞, C ⊆ ub := by
    intro 𝒞 h𝒞ℱ h𝒞 ⟨C₀, hC₀⟩
    refine ⟨⋃₀ 𝒞, ⟨(h𝒞ℱ hC₀).1.trans (Set.subset_sUnion_of_mem hC₀), ?_⟩,
      fun C hC ↦ Set.subset_sUnion_of_mem hC⟩
    rw [baseClosure_sUnion_chain h𝒞, Set.mem_iUnion₂]
    rintro ⟨C, hC, hpC⟩
    exact (h𝒞ℱ hC).2 hpC
  obtain ⟨B_star, hBB, hmax⟩ := zorn_subset_nonempty ℱ hchain B ⟨Set.Subset.rfl, hp⟩
  have hp_star : p ∉ baseClosure B_star := hmax.prop.2
  have hsingle : ∀ q : At, BaseRule.ofSingle p q ∈ B_star := by
    intro q
    let C' : Base At := insert (BaseRule.ofSingle p q) B_star
    have hclosed : IsClosedUnder C' (baseClosure B_star) := by
      intro r hr hprem
      rcases Set.mem_insert_iff.mp hr with rfl | hrB
      · exact False.elim (hp_star (hprem (by simp)))
      · exact isClosedUnder_baseClosure B_star r hrB hprem
    have hpC' : p ∉ baseClosure C' :=
      fun hp' ↦ hp_star (baseClosure_minimal hclosed hp')
    have heq : B_star = C' :=
      hmax.eq_of_le ⟨hBB.trans (Set.subset_insert _ _), hpC'⟩ (Set.subset_insert _ _)
    rw [heq]
    exact Set.mem_insert _ _
  refine ⟨B_star, hBB, ⟨isConsistent_iff.mpr ⟨p, hp_star⟩, fun δ ↦ ?_⟩, hp_star⟩
  by_cases hδ : δ ∈ B_star
  · exact Or.inl hδ
  · right
    have hp_ins : p ∈ baseClosure (insert δ B_star) := by
      by_contra hp_not
      have heq : B_star = insert δ B_star :=
        hmax.eq_of_le ⟨hBB.trans (Set.subset_insert _ _), hp_not⟩ (Set.subset_insert _ _)
      exact hδ (heq ▸ Set.mem_insert δ B_star)
    exact fun q ↦ mem_baseClosure_of_rule (Set.mem_insert_of_mem δ (hsingle q))
      (by simpa using hp_ins)

/-- Every consistent base extends to a maximally-consistent superset base. -/
theorem IsConsistent.exists_isMaxConsistent_superset {At : Type u} {B : Base At}
    (hB : IsConsistent B) :
    ∃ B_star : Base At, B ⊆ B_star ∧ IsMaxConsistent B_star := by
  obtain ⟨p, hp⟩ := isConsistent_iff.mp hB
  obtain ⟨B_star, hBB, hmax, _⟩ := exists_isMaxConsistent_superset_not_mem_baseClosure hp
  exact ⟨B_star, hBB, hmax⟩

/-- Refutation-preserving maximal extension: if $\nVdash_{\mathscr{B}} \varphi$, then there exists
a maximally-consistent base $\mathscr{B}^* \supseteq \mathscr{B}$ with
$\nVdash_{\mathscr{B}^*} \varphi$. -/
theorem exists_isMaxConsistent_superset_not_classicalValidAt {At : Type u} {B : Base At}
    {φ : PropForm At} (hφ : ¬ ClassicalValidAt B φ) :
    ∃ B_star : Base At, B ⊆ B_star ∧ IsMaxConsistent B_star ∧ ¬ ClassicalValidAt B_star φ := by
  induction φ generalizing B with
  | var p =>
    simp only [classicalValidAt_var] at hφ ⊢
    exact exists_isMaxConsistent_superset_not_mem_baseClosure hφ
  | bot =>
    obtain ⟨B_star, hBB, hmax⟩ := IsConsistent.exists_isMaxConsistent_superset hφ
    exact ⟨B_star, hBB, hmax, hmax.not_classicalValidAt_bot⟩
  | imp ψ χ _ ihχ =>
    rw [classicalValidAt_imp] at hφ
    push Not at hφ
    obtain ⟨C, hBC, hCψ, hCχ⟩ := hφ
    obtain ⟨B_star, hCB, hmax, hnotχ⟩ := ihχ hCχ
    refine ⟨B_star, hBC.trans hCB, hmax, ?_⟩
    rw [hmax.classicalValidAt_imp_iff]
    push Not
    exact ⟨hCψ.mono hCB, hnotχ⟩

/-- A propositional formula is classically valid at all bases iff it holds at every
maximally-consistent base. -/
theorem classicalValid_iff_forall_isMaxConsistent {At : Type u} {φ : PropForm At} :
    ClassicalValid φ ↔ ∀ B : Base At, IsMaxConsistent B → ClassicalValidAt B φ := by
  constructor
  · exact fun h B _ ↦ h B
  · intro h B
    by_contra hnot
    obtain ⟨B_star, _, hmax, hnot_star⟩ :=
      exists_isMaxConsistent_superset_not_classicalValidAt hnot
    exact hnot_star (h B_star hmax)

/-- Double-negation elimination $((φ \to \bot) \to \bot) \to φ$ holds at all bases in classical
base-extension semantics, contrasting with `not_altBotNeverValidAt_empty_dne`. -/
theorem classicalValid_dne {At : Type u} (φ : PropForm At) :
    ClassicalValid (φ.neg.neg.imp φ) := by
  rw [classicalValid_iff_forall_isMaxConsistent]
  intro B hB
  rw [hB.classicalValidAt_imp_iff, hB.classicalValidAt_neg_iff, hB.classicalValidAt_neg_iff]
  tauto

/-- Peirce's law $((φ \to ψ) \to φ) \to φ$ holds at all bases in classical base-extension
semantics. -/
theorem classicalValid_peirce {At : Type u} (φ ψ : PropForm At) :
    ClassicalValid (((φ.imp ψ).imp φ).imp φ) := by
  rw [classicalValid_iff_forall_isMaxConsistent]
  intro B hB
  simp only [hB.classicalValidAt_imp_iff]
  tauto

/-- `C` is the unique maximally-consistent superset of `B` if `C` is maximally-consistent,
`B ⊆ C`, and every maximally-consistent superset `D ⊇ B` equals `C`. -/
def IsUniqueMaxSuperset {At : Type u} (C B : Base At) : Prop :=
  IsMaxConsistent C ∧ B ⊆ C ∧ ∀ D : Base At, IsMaxConsistent D → B ⊆ D → D = C

/-- Definitional expansion of `IsUniqueMaxSuperset`. -/
lemma isUniqueMaxSuperset_def {At : Type u} (C B : Base At) :
    IsUniqueMaxSuperset C B =
      (IsMaxConsistent C ∧ B ⊆ C ∧ ∀ D : Base At, IsMaxConsistent D → B ⊆ D → D = C) := rfl

/-- Characterization of `IsUniqueMaxSuperset`. -/
@[simp, grind =]
theorem isUniqueMaxSuperset_iff {At : Type u} {C B : Base At} :
    IsUniqueMaxSuperset C B ↔
      IsMaxConsistent C ∧ B ⊆ C ∧ ∀ D : Base At, IsMaxConsistent D → B ⊆ D → D = C := Iff.rfl

/-- Every maximally-consistent base `C` is its own unique maximally-consistent superset. -/
theorem IsMaxConsistent.isUniqueMaxSuperset_self {At : Type u} {C : Base At}
    (hC : IsMaxConsistent C) : IsUniqueMaxSuperset C C :=
  ⟨hC, Set.Subset.rfl, fun _ hD hCD ↦ hC.eq_of_subset_of_isConsistent hCD hD.isConsistent⟩

/-- Any intermediate base `B'` with `B ⊆ B' ⊆ C` inherits `C` as its unique maximally-consistent
superset. -/
theorem IsUniqueMaxSuperset.of_subset {At : Type u} {C B B' : Base At}
    (h : IsUniqueMaxSuperset C B) (hBB' : B ⊆ B') (hB'C : B' ⊆ C) :
    IsUniqueMaxSuperset C B' :=
  ⟨h.1, hB'C, fun D hD hB'D ↦ h.2.2 D hD (hBB'.trans hB'D)⟩

/-- If `C` is the unique maximally-consistent superset of `B`, then every consistent superset
`D ⊇ B` is contained in `C`. -/
theorem subset_of_isConsistent_of_isUniqueMaxSuperset {At : Type u} {C B D : Base At}
    (hC : IsUniqueMaxSuperset C B) (hBD : B ⊆ D) (hD : IsConsistent D) : D ⊆ C := by
  obtain ⟨M, hDM, hM⟩ := hD.exists_isMaxConsistent_superset
  have hMC : M = C := hC.2.2 M hM (hBD.trans hDM)
  exact hMC ▸ hDM

/-- If `C` is the unique maximally-consistent superset of `B`, then `B` and `C` satisfy the exact
same propositional formulas: $\Vdash_{\mathscr{B}} \varphi \iff \Vdash_{\mathscr{C}} \varphi$. -/
theorem classicalValidAt_iff_of_isUniqueMaxSuperset {At : Type u} {B C : Base At}
    (hC : IsUniqueMaxSuperset C B) (φ : PropForm At) :
    ClassicalValidAt B φ ↔ ClassicalValidAt C φ := by
  constructor
  · exact fun hB ↦ hB.mono hC.2.1
  · intro hCφ
    by_contra hnotB
    obtain ⟨D, hBD, hD, hnotD⟩ := exists_isMaxConsistent_superset_not_classicalValidAt hnotB
    have hDC : D = C := hC.2.2 D hD hBD
    exact hnotD (hDC ▸ hCφ)

/-- Concrete non-vacuity witness over the countably infinite basic language `ℕ`: there exists a
non-maximal base `B ⊂ C` admitting `C` as its unique maximally-consistent superset. -/
theorem exists_strict_isUniqueMaxSuperset_nat :
    ∃ B C : Base ℕ, B ⊂ C ∧ IsUniqueMaxSuperset C B := by
  let T : Set ℕ := {n : ℕ | 0 < n}
  let B : Base ℕ := (BaseRule.ofAxiom '' T) ∪ Set.range (BaseRule.ofSingle 0)
  have hT : T ≠ Set.univ := fun h ↦ by
    have h0 : (0 : ℕ) ∈ T := h ▸ trivial
    exact Nat.lt_irrefl 0 h0
  have hBC : B ⊆ maxBase T := by
    rintro r (⟨n, hn, rfl⟩ | ⟨n, rfl⟩)
    · exact mem_maxBase_iff.mpr fun _ ↦ hn
    · refine mem_maxBase_iff.mpr fun hsub ↦ ?_
      have h0 : (0 : ℕ) ∈ T := hsub (by simp)
      exact False.elim (Nat.lt_irrefl 0 h0)
  have hstrict : B ⊂ maxBase T := by
    refine Set.ssubset_iff_subset_ne.mpr ⟨hBC, fun heq ↦ ?_⟩
    let r₀ : BaseRule ℕ := ⟨{1, 2}, 3⟩
    have hr₀ : r₀ ∈ maxBase T := mem_maxBase_iff.mpr fun _ ↦ Nat.zero_lt_succ 2
    rw [← heq] at hr₀
    rcases hr₀ with ⟨n, _, hax⟩ | ⟨n, hsg⟩
    · have hp : (∅ : Finset ℕ) = {1, 2} := congrArg BaseRule.premises hax
      have h1 : (1 : ℕ) ∈ (∅ : Finset ℕ) := hp ▸ by simp
      exact absurd h1 (Finset.notMem_empty 1)
    · have hp : ({0} : Finset ℕ) = {1, 2} := congrArg BaseRule.premises hsg
      have h1 : (1 : ℕ) ∈ ({0} : Finset ℕ) := hp ▸ by simp
      simp at h1
  refine ⟨B, maxBase T, hstrict, isMaxConsistent_maxBase hT, hBC, fun D hD hBD ↦ ?_⟩
  rw [eq_maxBase_baseClosure_of_isMaxConsistent hD]
  congr 1
  apply Set.Subset.antisymm
  · intro n hn
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · exfalso
      refine hD.isConsistent (fun m ↦ ?_)
      have hrule : BaseRule.ofSingle 0 m ∈ D := hBD (Or.inr ⟨m, rfl⟩)
      exact mem_baseClosure_of_rule hrule (by simpa using hn)
    · exact hpos
  · intro n hn
    exact mem_baseClosure_of_ofAxiom (hBD (Or.inl ⟨n, hn, rfl⟩))

end Papers.arxiv_2401_13597
