module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walter Carnielli, Lorenzzo Frade, Abilio
   Rodrigues, "Analytic proofs for logics of evidence and truth", arXiv:2412.10588,
   https://arxiv.org/abs/2412.10588. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_10588.Semantics
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Defs

import Mathlib.Data.Finset.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic

/-!
# Analytic Tableau System for $LET_F$

This module formalizes the signed analytic tableau proof system for the logic of evidence and truth
$LET_F$, including signed formulas, the thirteen non-branching and branching expansion rules,
branch closure, non-redundant rule applicability, tableau trees, termination and closure
predicates, tableau provability, pruning and compactness of tableau proofs, and syntactic
redundancy of the rule concluding $1(\bullet A)$ from $0(\circ A)$.

## Main declarations

- `SignedFormula`, `SignedFormula.formula`, `SignedFormula.sign`, `SignedFormula.instInhabited`,
  `addSigned`: signed formulas `1(F)` and `0(F)` and branch extension.
- `LinearRule`, `BranchRule`: the eight linear rules (Rules 1, 4, 6, 7, 9, 10, 12, 13) and five
  branching rules (Rules 2, 3, 5, 8, 11) of the $LET_F$ tableau calculus.
- `BranchClosed`, `LinearApplicable`, `BranchApplicable`, `HasApplicableRule`: branch closure and
  non-redundant rule applicability.
- `Tableau`, `Tableau.IsClosed`, `Tableau.IsTerminated`, `Tableau.IsClosed.isTerminated`,
  `Tableau.branches`, `Tableau.depth`, `initialSet`, `TableauProves`: tableau derivation trees,
  branch/depth/finiteness properties, and syntactic provability $\Gamma \vdash A$.
- `exists_isClosed_tableau_of_subset`, `exists_finset_isClosed_tableau`,
  `tableauProves_iff_exists_finset_subset`, `tableauProves_iff_exists_finite_subset`:
  generalized contraction/monotonicity, pruning of closed tableaux, and syntactic compactness.
- `LinearRuleWithR`, `TableauWithR`, `TableauProvesWithR`,
  `exists_isClosed_tableau_of_isClosed_tableauWithR`, `tableauProvesWithR_iff_tableauProves`:
  elimination of the redundant rule $0(\circ A) \mapsto 1(\bullet A)$.

## Source correspondence

- `letf.tableaux.final.tex`:
  - Section 3, `\label{tab:regras-tablos}`: `LinearRule`, `BranchRule`.
  - Section 3, rule R discussion (lines 496–504): `LinearRuleWithR`, `TableauWithR`,
    `exists_isClosed_tableau_of_isClosed_tableauWithR`, `tableauProvesWithR_iff_tableauProves`.
  - Section 3, `\label{varios}` items (1)–(5): `Tableau`, `BranchClosed`, `Tableau.IsClosed`,
    `Tableau.IsTerminated`, `Tableau.IsClosed.isTerminated`, `exists_finset_isClosed_tableau`,
    `initialSet`, `TableauProves`.
  - Section 3, `\label{compactness}`: `tableauProves_iff_exists_finset_subset`,
    `tableauProves_iff_exists_finite_subset`.

## Formalization Notes

None in the section formalized here.
-/

@[expose] public section

namespace Papers.arxiv_2412_10588

universe u

section SignedFormulas

/-- A signed formula `1(F)` (`SignedFormula.one F`) or `0(F)` (`SignedFormula.zero F`) in the
analytic tableau system for $LET_F$. -/
inductive SignedFormula (α : Type u) : Type u
  /-- Positive signed formula `1(F)`. -/
  | one (F : Formula α) : SignedFormula α
  /-- Negative signed formula `0(F)`. -/
  | zero (F : Formula α) : SignedFormula α
  deriving DecidableEq

/-- Default signed formula `1(default)` when the atom type `α` is inhabited. -/
instance SignedFormula.instInhabited (α : Type u) [Inhabited α] : Inhabited (SignedFormula α) :=
  ⟨.one default⟩

namespace SignedFormula

variable {α : Type u}

/-- Underlying formula of a signed formula. -/
def formula : SignedFormula α → Formula α
  | .one F => F
  | .zero F => F

/-- Definitional expansion of `SignedFormula.formula`. -/
lemma formula_def (x : SignedFormula α) :
    x.formula = match x with
      | .one F => F
      | .zero F => F := by
  cases x <;> rfl

/-- Underlying formula of `1(F)` is `F`. -/
@[simp, grind =] theorem formula_one (F : Formula α) : (one F).formula = F := rfl

/-- Underlying formula of `0(F)` is `F`. -/
@[simp, grind =] theorem formula_zero (F : Formula α) : (zero F).formula = F := rfl

/-- Sign of a signed formula: `true` for `1(F)` and `false` for `0(F)`. -/
def sign : SignedFormula α → Bool
  | .one _ => true
  | .zero _ => false

/-- Definitional expansion of `SignedFormula.sign`. -/
lemma sign_def (x : SignedFormula α) :
    x.sign = match x with
      | .one _ => true
      | .zero _ => false := by
  cases x <;> rfl

/-- Sign of `1(F)` is `true`. -/
@[simp, grind =] theorem sign_one (F : Formula α) : (one F).sign = true := rfl

/-- Sign of `0(F)` is `false`. -/
@[simp, grind =] theorem sign_zero (F : Formula α) : (zero F).sign = false := rfl

end SignedFormula

/-- Extend a branch `b` by adding all signed formulas in the list `xs`. -/
def addSigned {α : Type u} (b : Set (SignedFormula α)) (xs : List (SignedFormula α)) :
    Set (SignedFormula α) :=
  b ∪ {x | x ∈ xs}

/-- Definitional expansion of `addSigned`. -/
lemma addSigned_def {α : Type u} (b : Set (SignedFormula α)) (xs : List (SignedFormula α)) :
    addSigned b xs = b ∪ {x | x ∈ xs} := rfl

/-- Characterization of membership in `addSigned b xs`. -/
@[simp, grind =] theorem mem_addSigned_iff {α : Type u} (x : SignedFormula α)
    (b : Set (SignedFormula α)) (xs : List (SignedFormula α)) :
    x ∈ addSigned b xs ↔ x ∈ b ∨ x ∈ xs := Iff.rfl

/-- Every branch is a subset of its extension `addSigned b xs`. -/
theorem subset_addSigned {α : Type u} (b : Set (SignedFormula α))
    (xs : List (SignedFormula α)) :
    b ⊆ addSigned b xs :=
  fun _ hx ↦ Or.inl hx

/-- Monotonicity of `addSigned` with respect to set inclusion on branches. -/
theorem addSigned_mono {α : Type u} {b b' : Set (SignedFormula α)} (hsub : b ⊆ b')
    (xs : List (SignedFormula α)) :
    addSigned b xs ⊆ addSigned b' xs :=
  fun _ hx ↦ hx.elim (fun hb ↦ Or.inl (hsub hb)) Or.inr

/-- If `b ⊆ b'` and every element of `xs` already belongs to `b'`, then `addSigned b xs ⊆ b'`. -/
theorem addSigned_subset_of_forall {α : Type u} {b b' : Set (SignedFormula α)}
    {xs : List (SignedFormula α)} (hsub : b ⊆ b') (hxs : ∀ x ∈ xs, x ∈ b') :
    addSigned b xs ⊆ b' :=
  fun x hx ↦ hx.elim (fun hb ↦ hsub hb) (fun hmem ↦ hxs x hmem)

/-- Extending a branch by the empty list leaves it unchanged. -/
@[simp, grind =] theorem addSigned_nil {α : Type u} (b : Set (SignedFormula α)) :
    addSigned b [] = b := by
  ext x
  simp

/-- Extending a branch sequentially by `xs` and `ys` equals extending by `xs ++ ys`. -/
theorem addSigned_addSigned {α : Type u} (b : Set (SignedFormula α))
    (xs ys : List (SignedFormula α)) :
    addSigned (addSigned b xs) ys = addSigned b (xs ++ ys) := by
  ext x
  simp [or_assoc]

end SignedFormulas

section Rules

/-- Non-branching (linear) tableau expansion rules for $LET_F$. -/
inductive LinearRule (α : Type u) : Type u
  /-- `1(A ∧ B)` produces `1(A)` and `1(B)`. -/
  | rule1 (A B : Formula α) : LinearRule α
  /-- `0(¬(A ∧ B))` produces `0(¬A)` and `0(¬B)`. -/
  | rule4 (A B : Formula α) : LinearRule α
  /-- `0(A ∨ B)` produces `0(A)` and `0(B)`. -/
  | rule6 (A B : Formula α) : LinearRule α
  /-- `1(¬(A ∨ B))` produces `1(¬A)` and `1(¬B)`. -/
  | rule7 (A B : Formula α) : LinearRule α
  /-- `1(¬¬A)` produces `1(A)`. -/
  | rule9 (A : Formula α) : LinearRule α
  /-- `0(¬¬A)` produces `0(A)`. -/
  | rule10 (A : Formula α) : LinearRule α
  /-- `1(•A)` produces `0(◦A)`. -/
  | rule12 (A : Formula α) : LinearRule α
  /-- `0(•A)` produces `1(◦A)`. -/
  | rule13 (A : Formula α) : LinearRule α
  deriving DecidableEq

namespace LinearRule

variable {α : Type u}

/-- Premise signed formula of a linear tableau rule. -/
def premise : LinearRule α → SignedFormula α
  | .rule1 A B => .one (.and A B)
  | .rule4 A B => .zero (.neg (.and A B))
  | .rule6 A B => .zero (.or A B)
  | .rule7 A B => .one (.neg (.or A B))
  | .rule9 A => .one (.neg (.neg A))
  | .rule10 A => .zero (.neg (.neg A))
  | .rule12 A => .one (.incon A)
  | .rule13 A => .zero (.incon A)

/-- Definitional expansion of `LinearRule.premise`. -/
lemma premise_def (r : LinearRule α) :
    r.premise = match r with
      | .rule1 A B => .one (.and A B)
      | .rule4 A B => .zero (.neg (.and A B))
      | .rule6 A B => .zero (.or A B)
      | .rule7 A B => .one (.neg (.or A B))
      | .rule9 A => .one (.neg (.neg A))
      | .rule10 A => .zero (.neg (.neg A))
      | .rule12 A => .one (.incon A)
      | .rule13 A => .zero (.incon A) := by
  cases r <;> rfl

/-- Premise of the positive conjunction rule. -/
@[simp, grind =] theorem premise_rule1 (A B : Formula α) :
    (rule1 A B).premise = .one (.and A B) := rfl

/-- Premise of the negative negated-conjunction rule. -/
@[simp, grind =] theorem premise_rule4 (A B : Formula α) :
    (rule4 A B).premise = .zero (.neg (.and A B)) := rfl

/-- Premise of the negative disjunction rule. -/
@[simp, grind =] theorem premise_rule6 (A B : Formula α) :
    (rule6 A B).premise = .zero (.or A B) := rfl

/-- Premise of the positive negated-disjunction rule. -/
@[simp, grind =] theorem premise_rule7 (A B : Formula α) :
    (rule7 A B).premise = .one (.neg (.or A B)) := rfl

/-- Premise of the positive double-negation rule. -/
@[simp, grind =] theorem premise_rule9 (A : Formula α) :
    (rule9 A).premise = .one (.neg (.neg A)) := rfl

/-- Premise of the negative double-negation rule. -/
@[simp, grind =] theorem premise_rule10 (A : Formula α) :
    (rule10 A).premise = .zero (.neg (.neg A)) := rfl

/-- Premise of the positive non-classicality rule. -/
@[simp, grind =] theorem premise_rule12 (A : Formula α) :
    (rule12 A).premise = .one (.incon A) := rfl

/-- Premise of the negative non-classicality rule. -/
@[simp, grind =] theorem premise_rule13 (A : Formula α) :
    (rule13 A).premise = .zero (.incon A) := rfl

/-- Conclusion signed formulas produced by a linear tableau rule. -/
def conclusions : LinearRule α → List (SignedFormula α)
  | .rule1 A B => [.one A, .one B]
  | .rule4 A B => [.zero (.neg A), .zero (.neg B)]
  | .rule6 A B => [.zero A, .zero B]
  | .rule7 A B => [.one (.neg A), .one (.neg B)]
  | .rule9 A => [.one A]
  | .rule10 A => [.zero A]
  | .rule12 A => [.zero (.cons A)]
  | .rule13 A => [.one (.cons A)]

/-- Definitional expansion of `LinearRule.conclusions`. -/
lemma conclusions_def (r : LinearRule α) :
    r.conclusions = match r with
      | .rule1 A B => [.one A, .one B]
      | .rule4 A B => [.zero (.neg A), .zero (.neg B)]
      | .rule6 A B => [.zero A, .zero B]
      | .rule7 A B => [.one (.neg A), .one (.neg B)]
      | .rule9 A => [.one A]
      | .rule10 A => [.zero A]
      | .rule12 A => [.zero (.cons A)]
      | .rule13 A => [.one (.cons A)] := by
  cases r <;> rfl

/-- Conclusions of the positive conjunction rule. -/
@[simp, grind =] theorem conclusions_rule1 (A B : Formula α) :
    (rule1 A B).conclusions = [.one A, .one B] := rfl

/-- Conclusions of the negative negated-conjunction rule. -/
@[simp, grind =] theorem conclusions_rule4 (A B : Formula α) :
    (rule4 A B).conclusions = [.zero (.neg A), .zero (.neg B)] := rfl

/-- Conclusions of the negative disjunction rule. -/
@[simp, grind =] theorem conclusions_rule6 (A B : Formula α) :
    (rule6 A B).conclusions = [.zero A, .zero B] := rfl

/-- Conclusions of the positive negated-disjunction rule. -/
@[simp, grind =] theorem conclusions_rule7 (A B : Formula α) :
    (rule7 A B).conclusions = [.one (.neg A), .one (.neg B)] := rfl

/-- Conclusions of the positive double-negation rule. -/
@[simp, grind =] theorem conclusions_rule9 (A : Formula α) :
    (rule9 A).conclusions = [.one A] := rfl

/-- Conclusions of the negative double-negation rule. -/
@[simp, grind =] theorem conclusions_rule10 (A : Formula α) :
    (rule10 A).conclusions = [.zero A] := rfl

/-- Conclusions of the positive non-classicality rule. -/
@[simp, grind =] theorem conclusions_rule12 (A : Formula α) :
    (rule12 A).conclusions = [.zero (.cons A)] := rfl

/-- Conclusions of the negative non-classicality rule. -/
@[simp, grind =] theorem conclusions_rule13 (A : Formula α) :
    (rule13 A).conclusions = [.one (.cons A)] := rfl

/-- Every linear rule adds at most two signed formulas. -/
theorem conclusions_length_le_two (r : LinearRule α) : r.conclusions.length ≤ 2 := by
  cases r <;> simp

/-- Every conclusion of a linear rule has strictly smaller formula complexity than its premise. -/
theorem complexity_lt_of_mem_conclusions (r : LinearRule α) {x : SignedFormula α}
    (hx : x ∈ r.conclusions) :
    x.formula.complexity < r.premise.formula.complexity := by
  cases r with
  | rule1 A B =>
    simp only [conclusions_rule1, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> simp <;> omega
  | rule4 A B =>
    simp only [conclusions_rule4, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> simp <;> omega
  | rule6 A B =>
    simp only [conclusions_rule6, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> simp <;> omega
  | rule7 A B =>
    simp only [conclusions_rule7, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> simp <;> omega
  | rule9 A =>
    simp only [conclusions_rule9, List.mem_singleton] at hx
    subst hx; simp; omega
  | rule10 A =>
    simp only [conclusions_rule10, List.mem_singleton] at hx
    subst hx; simp; omega
  | rule12 A =>
    simp only [conclusions_rule12, List.mem_singleton] at hx
    subst hx; simp
  | rule13 A =>
    simp only [conclusions_rule13, List.mem_singleton] at hx
    subst hx; simp

end LinearRule

/-- Branching tableau expansion rules for $LET_F$. -/
inductive BranchRule (α : Type u) : Type u
  /-- `0(A ∧ B)` branches to `0(A)` and `0(B)`. -/
  | rule2 (A B : Formula α) : BranchRule α
  /-- `1(¬(A ∧ B))` branches to `1(¬A)` and `1(¬B)`. -/
  | rule3 (A B : Formula α) : BranchRule α
  /-- `1(A ∨ B)` branches to `1(A)` and `1(B)`. -/
  | rule5 (A B : Formula α) : BranchRule α
  /-- `0(¬(A ∨ B))` branches to `0(¬A)` and `0(¬B)`. -/
  | rule8 (A B : Formula α) : BranchRule α
  /-- `1(◦A)` branches to `1(A), 0(¬A)` and `0(A), 1(¬A)`. -/
  | rule11 (A : Formula α) : BranchRule α
  deriving DecidableEq

namespace BranchRule

variable {α : Type u}

/-- Premise signed formula of a branching tableau rule. -/
def premise : BranchRule α → SignedFormula α
  | .rule2 A B => .zero (.and A B)
  | .rule3 A B => .one (.neg (.and A B))
  | .rule5 A B => .one (.or A B)
  | .rule8 A B => .zero (.neg (.or A B))
  | .rule11 A => .one (.cons A)

/-- Definitional expansion of `BranchRule.premise`. -/
lemma premise_def (r : BranchRule α) :
    r.premise = match r with
      | .rule2 A B => .zero (.and A B)
      | .rule3 A B => .one (.neg (.and A B))
      | .rule5 A B => .one (.or A B)
      | .rule8 A B => .zero (.neg (.or A B))
      | .rule11 A => .one (.cons A) := by
  cases r <;> rfl

/-- Premise of the negative conjunction rule. -/
@[simp, grind =] theorem premise_rule2 (A B : Formula α) :
    (rule2 A B).premise = .zero (.and A B) := rfl

/-- Premise of the positive negated-conjunction rule. -/
@[simp, grind =] theorem premise_rule3 (A B : Formula α) :
    (rule3 A B).premise = .one (.neg (.and A B)) := rfl

/-- Premise of the positive disjunction rule. -/
@[simp, grind =] theorem premise_rule5 (A B : Formula α) :
    (rule5 A B).premise = .one (.or A B) := rfl

/-- Premise of the negative negated-disjunction rule. -/
@[simp, grind =] theorem premise_rule8 (A B : Formula α) :
    (rule8 A B).premise = .zero (.neg (.or A B)) := rfl

/-- Premise of the positive classicality rule. -/
@[simp, grind =] theorem premise_rule11 (A : Formula α) :
    (rule11 A).premise = .one (.cons A) := rfl

/-- Signed formulas added on the left branch of a branching rule. -/
def leftConclusions : BranchRule α → List (SignedFormula α)
  | .rule2 A _ => [.zero A]
  | .rule3 A _ => [.one (.neg A)]
  | .rule5 A _ => [.one A]
  | .rule8 A _ => [.zero (.neg A)]
  | .rule11 A => [.one A, .zero (.neg A)]

/-- Definitional expansion of `BranchRule.leftConclusions`. -/
lemma leftConclusions_def (r : BranchRule α) :
    r.leftConclusions = match r with
      | .rule2 A _ => [.zero A]
      | .rule3 A _ => [.one (.neg A)]
      | .rule5 A _ => [.one A]
      | .rule8 A _ => [.zero (.neg A)]
      | .rule11 A => [.one A, .zero (.neg A)] := by
  cases r <;> rfl

/-- Left conclusions of the negative conjunction rule. -/
@[simp, grind =] theorem leftConclusions_rule2 (A B : Formula α) :
    (rule2 A B).leftConclusions = [.zero A] := rfl

/-- Left conclusions of the positive negated-conjunction rule. -/
@[simp, grind =] theorem leftConclusions_rule3 (A B : Formula α) :
    (rule3 A B).leftConclusions = [.one (.neg A)] := rfl

/-- Left conclusions of the positive disjunction rule. -/
@[simp, grind =] theorem leftConclusions_rule5 (A B : Formula α) :
    (rule5 A B).leftConclusions = [.one A] := rfl

/-- Left conclusions of the negative negated-disjunction rule. -/
@[simp, grind =] theorem leftConclusions_rule8 (A B : Formula α) :
    (rule8 A B).leftConclusions = [.zero (.neg A)] := rfl

/-- Left conclusions of the positive classicality rule. -/
@[simp, grind =] theorem leftConclusions_rule11 (A : Formula α) :
    (rule11 A).leftConclusions = [.one A, .zero (.neg A)] := rfl

/-- Signed formulas added on the right branch of a branching rule. -/
def rightConclusions : BranchRule α → List (SignedFormula α)
  | .rule2 _ B => [.zero B]
  | .rule3 _ B => [.one (.neg B)]
  | .rule5 _ B => [.one B]
  | .rule8 _ B => [.zero (.neg B)]
  | .rule11 A => [.zero A, .one (.neg A)]

/-- Definitional expansion of `BranchRule.rightConclusions`. -/
lemma rightConclusions_def (r : BranchRule α) :
    r.rightConclusions = match r with
      | .rule2 _ B => [.zero B]
      | .rule3 _ B => [.one (.neg B)]
      | .rule5 _ B => [.one B]
      | .rule8 _ B => [.zero (.neg B)]
      | .rule11 A => [.zero A, .one (.neg A)] := by
  cases r <;> rfl

/-- Right conclusions of the negative conjunction rule. -/
@[simp, grind =] theorem rightConclusions_rule2 (A B : Formula α) :
    (rule2 A B).rightConclusions = [.zero B] := rfl

/-- Right conclusions of the positive negated-conjunction rule. -/
@[simp, grind =] theorem rightConclusions_rule3 (A B : Formula α) :
    (rule3 A B).rightConclusions = [.one (.neg B)] := rfl

/-- Right conclusions of the positive disjunction rule. -/
@[simp, grind =] theorem rightConclusions_rule5 (A B : Formula α) :
    (rule5 A B).rightConclusions = [.one B] := rfl

/-- Right conclusions of the negative negated-disjunction rule. -/
@[simp, grind =] theorem rightConclusions_rule8 (A B : Formula α) :
    (rule8 A B).rightConclusions = [.zero (.neg B)] := rfl

/-- Right conclusions of the positive classicality rule. -/
@[simp, grind =] theorem rightConclusions_rule11 (A : Formula α) :
    (rule11 A).rightConclusions = [.zero A, .one (.neg A)] := rfl

/-- Every branching rule adds at most two signed formulas on the left branch. -/
theorem leftConclusions_length_le_two (r : BranchRule α) :
    r.leftConclusions.length ≤ 2 := by
  cases r <;> simp

/-- Every branching rule adds at most two signed formulas on the right branch. -/
theorem rightConclusions_length_le_two (r : BranchRule α) :
    r.rightConclusions.length ≤ 2 := by
  cases r <;> simp

/-- Every left conclusion of a branching rule has strictly smaller formula complexity than its
premise. -/
theorem complexity_lt_of_mem_leftConclusions (r : BranchRule α) {x : SignedFormula α}
    (hx : x ∈ r.leftConclusions) :
    x.formula.complexity < r.premise.formula.complexity := by
  cases r with
  | rule2 A B =>
    simp only [leftConclusions_rule2, List.mem_singleton] at hx
    subst hx; simp; omega
  | rule3 A B =>
    simp only [leftConclusions_rule3, List.mem_singleton] at hx
    subst hx; simp; omega
  | rule5 A B =>
    simp only [leftConclusions_rule5, List.mem_singleton] at hx
    subst hx; simp; omega
  | rule8 A B =>
    simp only [leftConclusions_rule8, List.mem_singleton] at hx
    subst hx; simp; omega
  | rule11 A =>
    simp only [leftConclusions_rule11, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> simp

/-- Every right conclusion of a branching rule has strictly smaller formula complexity than its
premise. -/
theorem complexity_lt_of_mem_rightConclusions (r : BranchRule α) {x : SignedFormula α}
    (hx : x ∈ r.rightConclusions) :
    x.formula.complexity < r.premise.formula.complexity := by
  cases r with
  | rule2 A B =>
    simp only [rightConclusions_rule2, List.mem_singleton] at hx
    subst hx; simp; omega
  | rule3 A B =>
    simp only [rightConclusions_rule3, List.mem_singleton] at hx
    subst hx; simp; omega
  | rule5 A B =>
    simp only [rightConclusions_rule5, List.mem_singleton] at hx
    subst hx; simp; omega
  | rule8 A B =>
    simp only [rightConclusions_rule8, List.mem_singleton] at hx
    subst hx; simp; omega
  | rule11 A =>
    simp only [rightConclusions_rule11, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> simp

end BranchRule

end Rules

section Tableaux

variable {α : Type u}

/-- A branch `b` is **closed** if it contains a contradictory pair `1(F)` and `0(F)` for some
formula `F`. -/
def BranchClosed (b : Set (SignedFormula α)) : Prop :=
  ∃ F : Formula α, .one F ∈ b ∧ .zero F ∈ b

/-- Definitional expansion of `BranchClosed`. -/
lemma branchClosed_def (b : Set (SignedFormula α)) :
    BranchClosed b = (∃ F : Formula α, .one F ∈ b ∧ .zero F ∈ b) := rfl

/-- Characterization of `BranchClosed`. -/
@[simp, grind =] theorem branchClosed_iff {b : Set (SignedFormula α)} :
    BranchClosed b ↔ ∃ F : Formula α, .one F ∈ b ∧ .zero F ∈ b := Iff.rfl

/-- Branch closure is monotone under branch inclusion. -/
theorem BranchClosed.mono {b b' : Set (SignedFormula α)} (hsub : b ⊆ b')
    (h : BranchClosed b) : BranchClosed b' := by
  rcases h with ⟨F, h1, h0⟩
  exact ⟨F, hsub h1, hsub h0⟩

/-- A linear rule `r` is **applicable** to a branch `b` when `b` is open, contains the premise of
`r`, and lacks at least one conclusion of `r`. -/
def LinearApplicable (r : LinearRule α) (b : Set (SignedFormula α)) : Prop :=
  ¬ BranchClosed b ∧ r.premise ∈ b ∧ ∃ x ∈ r.conclusions, x ∉ b

/-- Definitional expansion of `LinearApplicable`. -/
lemma linearApplicable_def (r : LinearRule α) (b : Set (SignedFormula α)) :
    LinearApplicable r b =
      (¬ BranchClosed b ∧ r.premise ∈ b ∧ ∃ x ∈ r.conclusions, x ∉ b) := rfl

/-- Characterization of `LinearApplicable`. -/
@[simp, grind =] theorem linearApplicable_iff {r : LinearRule α} {b : Set (SignedFormula α)} :
    LinearApplicable r b ↔
      ¬ BranchClosed b ∧ r.premise ∈ b ∧ ∃ x ∈ r.conclusions, x ∉ b := Iff.rfl

/-- A branching rule `r` is **applicable** to a branch `b` when `b` is open, contains the premise
of `r`, and neither child branch is already contained in `b`. -/
def BranchApplicable (r : BranchRule α) (b : Set (SignedFormula α)) : Prop :=
  ¬ BranchClosed b ∧ r.premise ∈ b ∧
    (∃ x ∈ r.leftConclusions, x ∉ b) ∧ (∃ x ∈ r.rightConclusions, x ∉ b)

/-- Definitional expansion of `BranchApplicable`. -/
lemma branchApplicable_def (r : BranchRule α) (b : Set (SignedFormula α)) :
    BranchApplicable r b =
      (¬ BranchClosed b ∧ r.premise ∈ b ∧
        (∃ x ∈ r.leftConclusions, x ∉ b) ∧ (∃ x ∈ r.rightConclusions, x ∉ b)) := rfl

/-- Characterization of `BranchApplicable`. -/
@[simp, grind =] theorem branchApplicable_iff {r : BranchRule α} {b : Set (SignedFormula α)} :
    BranchApplicable r b ↔
      ¬ BranchClosed b ∧ r.premise ∈ b ∧
        (∃ x ∈ r.leftConclusions, x ∉ b) ∧ (∃ x ∈ r.rightConclusions, x ∉ b) := Iff.rfl

/-- A branch `b` has an **applicable rule** if some linear or branching rule is applicable to it. -/
def HasApplicableRule (b : Set (SignedFormula α)) : Prop :=
  (∃ r : LinearRule α, LinearApplicable r b) ∨
    (∃ r : BranchRule α, BranchApplicable r b)

/-- Definitional expansion of `HasApplicableRule`. -/
lemma hasApplicableRule_def (b : Set (SignedFormula α)) :
    HasApplicableRule b =
      ((∃ r : LinearRule α, LinearApplicable r b) ∨
        (∃ r : BranchRule α, BranchApplicable r b)) := rfl

/-- Characterization of `HasApplicableRule`. -/
@[simp, grind =] theorem hasApplicableRule_iff {b : Set (SignedFormula α)} :
    HasApplicableRule b ↔
      (∃ r : LinearRule α, LinearApplicable r b) ∨
        (∃ r : BranchRule α, BranchApplicable r b) := Iff.rfl

/-- On an open branch with no applicable rule, every linear rule whose premise is on the branch
already has all its conclusions on the branch. -/
theorem forall_mem_conclusions_of_not_hasApplicableRule {b : Set (SignedFormula α)}
    (hopen : ¬ BranchClosed b) (hterm : ¬ HasApplicableRule b) {r : LinearRule α}
    (hprem : r.premise ∈ b) : ∀ x ∈ r.conclusions, x ∈ b := by
  by_contra h
  push Not at h
  exact hterm (.inl ⟨r, hopen, hprem, h⟩)

/-- On an open branch with no applicable rule, every branching rule whose premise is on the
branch already has all conclusions of at least one of its two branches on `b`. -/
theorem forall_mem_left_or_right_of_not_hasApplicableRule {b : Set (SignedFormula α)}
    (hopen : ¬ BranchClosed b) (hterm : ¬ HasApplicableRule b) {r : BranchRule α}
    (hprem : r.premise ∈ b) :
    (∀ x ∈ r.leftConclusions, x ∈ b) ∨ (∀ x ∈ r.rightConclusions, x ∈ b) := by
  by_contra h
  push Not at h
  exact hterm (.inr ⟨r, hopen, hprem, h.1, h.2⟩)

/-- Analytic tableau derivation tree rooted at a set `b` of signed formulas. -/
inductive Tableau : Set (SignedFormula α) → Type u
  /-- Leaf node representing a branch `b` with no further expansion. -/
  | leaf (b : Set (SignedFormula α)) : Tableau b
  /-- Non-redundant application of a linear rule `r` to a premise in `b`. -/
  | linear {b : Set (SignedFormula α)} (r : LinearRule α)
      (hprem : r.premise ∈ b) (hnew : ∃ x ∈ r.conclusions, x ∉ b)
      (next : Tableau (addSigned b r.conclusions)) : Tableau b
  /-- Non-redundant application of a branching rule `r` to a premise in `b`. -/
  | branch {b : Set (SignedFormula α)} (r : BranchRule α)
      (hprem : r.premise ∈ b)
      (hleft : ∃ x ∈ r.leftConclusions, x ∉ b)
      (hright : ∃ x ∈ r.rightConclusions, x ∉ b)
      (left : Tableau (addSigned b r.leftConclusions))
      (right : Tableau (addSigned b r.rightConclusions)) : Tableau b

namespace Tableau

/-- A tableau is **closed** if every leaf branch is closed. -/
def IsClosed {b : Set (SignedFormula α)} : Tableau b → Prop
  | .leaf b => BranchClosed b
  | .linear _ _ _ next => next.IsClosed
  | .branch _ _ _ _ left right => left.IsClosed ∧ right.IsClosed

/-- Definitional expansion of `Tableau.IsClosed`. -/
lemma isClosed_def {b : Set (SignedFormula α)} (T : Tableau b) :
    T.IsClosed = match T with
      | .leaf b => BranchClosed b
      | .linear _ _ _ next => next.IsClosed
      | .branch _ _ _ _ left right => left.IsClosed ∧ right.IsClosed := by
  cases T <;> rfl

/-- A leaf tableau is closed if and only if its branch is closed. -/
@[simp, grind =] theorem isClosed_leaf (b : Set (SignedFormula α)) :
    (leaf b).IsClosed ↔ BranchClosed b := Iff.rfl

/-- A linear-step tableau is closed if and only if its continuation is closed. -/
@[simp, grind =] theorem isClosed_linear {b : Set (SignedFormula α)} (r : LinearRule α)
    (hprem : r.premise ∈ b) (hnew : ∃ x ∈ r.conclusions, x ∉ b)
    (next : Tableau (addSigned b r.conclusions)) :
    (linear r hprem hnew next).IsClosed ↔ next.IsClosed := Iff.rfl

/-- A branching tableau is closed if and only if both subtableaux are closed. -/
@[simp, grind =] theorem isClosed_branch {b : Set (SignedFormula α)} (r : BranchRule α)
    (hprem : r.premise ∈ b)
    (hleft : ∃ x ∈ r.leftConclusions, x ∉ b)
    (hright : ∃ x ∈ r.rightConclusions, x ∉ b)
    (left : Tableau (addSigned b r.leftConclusions))
    (right : Tableau (addSigned b r.rightConclusions)) :
    (branch r hprem hleft hright left right).IsClosed ↔ left.IsClosed ∧ right.IsClosed :=
  Iff.rfl

/-- A tableau is **terminated** if every open leaf branch has no applicable rule. -/
def IsTerminated {b : Set (SignedFormula α)} : Tableau b → Prop
  | .leaf b => BranchClosed b ∨ ¬ HasApplicableRule b
  | .linear _ _ _ next => next.IsTerminated
  | .branch _ _ _ _ left right => left.IsTerminated ∧ right.IsTerminated

/-- Definitional expansion of `Tableau.IsTerminated`. -/
lemma isTerminated_def {b : Set (SignedFormula α)} (T : Tableau b) :
    T.IsTerminated = match T with
      | .leaf b => BranchClosed b ∨ ¬ HasApplicableRule b
      | .linear _ _ _ next => next.IsTerminated
      | .branch _ _ _ _ left right => left.IsTerminated ∧ right.IsTerminated := by
  cases T <;> rfl

/-- A leaf tableau is terminated if and only if its branch is closed or has no applicable rule. -/
@[simp, grind =] theorem isTerminated_leaf (b : Set (SignedFormula α)) :
    (leaf b).IsTerminated ↔ BranchClosed b ∨ ¬ HasApplicableRule b := Iff.rfl

/-- A linear-step tableau is terminated if and only if its continuation is terminated. -/
@[simp, grind =] theorem isTerminated_linear {b : Set (SignedFormula α)} (r : LinearRule α)
    (hprem : r.premise ∈ b) (hnew : ∃ x ∈ r.conclusions, x ∉ b)
    (next : Tableau (addSigned b r.conclusions)) :
    (linear r hprem hnew next).IsTerminated ↔ next.IsTerminated := Iff.rfl

/-- A branching tableau is terminated if and only if both subtableaux are terminated. -/
@[simp, grind =] theorem isTerminated_branch {b : Set (SignedFormula α)} (r : BranchRule α)
    (hprem : r.premise ∈ b)
    (hleft : ∃ x ∈ r.leftConclusions, x ∉ b)
    (hright : ∃ x ∈ r.rightConclusions, x ∉ b)
    (left : Tableau (addSigned b r.leftConclusions))
    (right : Tableau (addSigned b r.rightConclusions)) :
    (branch r hprem hleft hright left right).IsTerminated ↔
      left.IsTerminated ∧ right.IsTerminated :=
  Iff.rfl

/-- Every closed tableau is terminated. -/
theorem IsClosed.isTerminated {b : Set (SignedFormula α)} :
    ∀ {T : Tableau b}, T.IsClosed → T.IsTerminated
  | .leaf _, h => Or.inl h
  | .linear _ _ _ next, h => IsClosed.isTerminated (T := next) h
  | .branch _ _ _ _ left right, h =>
      ⟨IsClosed.isTerminated (T := left) h.1, IsClosed.isTerminated (T := right) h.2⟩

/-- Finite list of all leaf branches of a tableau. -/
def branches {b : Set (SignedFormula α)} : Tableau b → List (Set (SignedFormula α))
  | .leaf b => [b]
  | .linear _ _ _ next => next.branches
  | .branch _ _ _ _ left right => left.branches ++ right.branches

/-- Definitional expansion of `Tableau.branches`. -/
lemma branches_def {b : Set (SignedFormula α)} (T : Tableau b) :
    T.branches = match T with
      | .leaf b => [b]
      | .linear _ _ _ next => next.branches
      | .branch _ _ _ _ left right => left.branches ++ right.branches := by
  cases T <;> rfl

/-- Leaf branches of a leaf tableau. -/
@[simp, grind =] theorem branches_leaf (b : Set (SignedFormula α)) :
    (leaf b).branches = [b] := rfl

/-- Leaf branches of a linear-step tableau. -/
@[simp, grind =] theorem branches_linear {b : Set (SignedFormula α)} (r : LinearRule α)
    (hprem : r.premise ∈ b) (hnew : ∃ x ∈ r.conclusions, x ∉ b)
    (next : Tableau (addSigned b r.conclusions)) :
    (linear r hprem hnew next).branches = next.branches := rfl

/-- Leaf branches of a branching tableau. -/
@[simp, grind =] theorem branches_branch {b : Set (SignedFormula α)} (r : BranchRule α)
    (hprem : r.premise ∈ b)
    (hleft : ∃ x ∈ r.leftConclusions, x ∉ b)
    (hright : ∃ x ∈ r.rightConclusions, x ∉ b)
    (left : Tableau (addSigned b r.leftConclusions))
    (right : Tableau (addSigned b r.rightConclusions)) :
    (branch r hprem hleft hright left right).branches = left.branches ++ right.branches := rfl

/-- Every tableau has a nonempty list of leaf branches. -/
theorem branches_ne_nil {b : Set (SignedFormula α)} (T : Tableau b) : T.branches ≠ [] := by
  induction T with
  | leaf _ => simp
  | linear _ _ _ _ ih => exact ih
  | branch _ _ _ _ _ _ ihl _ =>
    intro h
    exact ihl (List.append_eq_nil_iff.mp h).1

/-- Every leaf branch of a tableau `T : Tableau b` contains the root set `b`. -/
theorem subset_of_mem_branches {b : Set (SignedFormula α)} :
    ∀ {T : Tableau b} {b' : Set (SignedFormula α)}, b' ∈ T.branches → b ⊆ b'
  | .leaf _, _, hb' => by
    simp only [branches_leaf, List.mem_singleton] at hb'
    exact hb' ▸ Set.Subset.rfl
  | .linear r _ _ next, _, hb' =>
    (subset_addSigned b r.conclusions).trans (subset_of_mem_branches hb')
  | .branch r _ _ _ left right, _, hb' => by
    simp only [branches_branch, List.mem_append] at hb'
    rcases hb' with hl | hr
    · exact (subset_addSigned b r.leftConclusions).trans (subset_of_mem_branches hl)
    · exact (subset_addSigned b r.rightConclusions).trans (subset_of_mem_branches hr)

/-- A tableau is closed if and only if every branch in `T.branches` is closed. -/
theorem isClosed_iff_forall_mem_branches {b : Set (SignedFormula α)} :
    ∀ (T : Tableau b), T.IsClosed ↔ ∀ b' ∈ T.branches, BranchClosed b'
  | .leaf b => by simp
  | .linear r hprem hnew next => by
    simp only [isClosed_linear, branches_linear]
    exact isClosed_iff_forall_mem_branches next
  | .branch r hprem hleft hright left right => by
    simp only [isClosed_branch, branches_branch, List.mem_append]
    rw [isClosed_iff_forall_mem_branches left, isClosed_iff_forall_mem_branches right]
    constructor
    · rintro ⟨hl, hr⟩ b' (hb' | hb')
      · exact hl b' hb'
      · exact hr b' hb'
    · intro h
      exact ⟨fun b' hb' ↦ h b' (Or.inl hb'), fun b' hb' ↦ h b' (Or.inr hb')⟩

/-- A tableau is terminated if and only if every branch in `T.branches` is closed or has no
applicable rule. -/
theorem isTerminated_iff_forall_mem_branches {b : Set (SignedFormula α)} :
    ∀ (T : Tableau b),
      T.IsTerminated ↔ ∀ b' ∈ T.branches, BranchClosed b' ∨ ¬ HasApplicableRule b'
  | .leaf b => by simp
  | .linear r hprem hnew next => by
    simp only [isTerminated_linear, branches_linear]
    exact isTerminated_iff_forall_mem_branches next
  | .branch r hprem hleft hright left right => by
    simp only [isTerminated_branch, branches_branch, List.mem_append]
    rw [isTerminated_iff_forall_mem_branches left, isTerminated_iff_forall_mem_branches right]
    constructor
    · rintro ⟨hl, hr⟩ b' (hb' | hb')
      · exact hl b' hb'
      · exact hr b' hb'
    · intro h
      exact ⟨fun b' hb' ↦ h b' (Or.inl hb'), fun b' hb' ↦ h b' (Or.inr hb')⟩

/-- Every non-closed tableau has at least one open leaf branch. -/
theorem exists_open_branch_of_not_isClosed {b : Set (SignedFormula α)} {T : Tableau b}
    (hopen : ¬ T.IsClosed) : ∃ b' ∈ T.branches, ¬ BranchClosed b' := by
  rw [isClosed_iff_forall_mem_branches] at hopen
  push Not at hopen
  exact hopen

/-- Every non-closed terminated tableau has an open leaf branch with no applicable rule. -/
theorem exists_open_terminated_branch {b : Set (SignedFormula α)} {T : Tableau b}
    (hterm : T.IsTerminated) (hopen : ¬ T.IsClosed) :
    ∃ b' ∈ T.branches, ¬ BranchClosed b' ∧ ¬ HasApplicableRule b' := by
  obtain ⟨b', hb'mem, hb'open⟩ := exists_open_branch_of_not_isClosed hopen
  have hdisj := (isTerminated_iff_forall_mem_branches T).mp hterm b' hb'mem
  exact ⟨b', hb'mem, hb'open, hdisj.resolve_left hb'open⟩

/-- Maximum branch depth (number of rule applications along the longest branch) of a tableau. -/
def depth {b : Set (SignedFormula α)} : Tableau b → ℕ
  | .leaf _ => 0
  | .linear _ _ _ next => next.depth + 1
  | .branch _ _ _ _ left right => max left.depth right.depth + 1

/-- Definitional expansion of `Tableau.depth`. -/
lemma depth_def {b : Set (SignedFormula α)} (T : Tableau b) :
    T.depth = match T with
      | .leaf _ => 0
      | .linear _ _ _ next => next.depth + 1
      | .branch _ _ _ _ left right => max left.depth right.depth + 1 := by
  cases T <;> rfl

/-- Depth of a leaf tableau is `0`. -/
@[simp, grind =] theorem depth_leaf (b : Set (SignedFormula α)) : (leaf b).depth = 0 := rfl

/-- Depth of a linear-step tableau. -/
@[simp, grind =] theorem depth_linear {b : Set (SignedFormula α)} (r : LinearRule α)
    (hprem : r.premise ∈ b) (hnew : ∃ x ∈ r.conclusions, x ∉ b)
    (next : Tableau (addSigned b r.conclusions)) :
    (linear r hprem hnew next).depth = next.depth + 1 := rfl

/-- Depth of a branching tableau. -/
@[simp, grind =] theorem depth_branch {b : Set (SignedFormula α)} (r : BranchRule α)
    (hprem : r.premise ∈ b)
    (hleft : ∃ x ∈ r.leftConclusions, x ∉ b)
    (hright : ∃ x ∈ r.rightConclusions, x ∉ b)
    (left : Tableau (addSigned b r.leftConclusions))
    (right : Tableau (addSigned b r.rightConclusions)) :
    (branch r hprem hleft hright left right).depth = max left.depth right.depth + 1 := rfl

/-- The number of leaf branches of a tableau is bounded by `2 ^ T.depth`. -/
theorem branches_length_le_two_pow_depth {b : Set (SignedFormula α)} :
    ∀ (T : Tableau b), T.branches.length ≤ 2 ^ T.depth
  | .leaf _ => by simp
  | .linear _ _ _ next => by
    simp only [branches_linear, depth_linear, Nat.pow_succ]
    have ih := branches_length_le_two_pow_depth next
    omega
  | .branch _ _ _ _ left right => by
    simp only [branches_branch, List.length_append, depth_branch, Nat.pow_succ]
    have ihl := branches_length_le_two_pow_depth left
    have ihr := branches_length_le_two_pow_depth right
    have hpowl : 2 ^ left.depth ≤ 2 ^ max left.depth right.depth :=
      Nat.pow_le_pow_right (by decide) (le_max_left _ _)
    have hpowr : 2 ^ right.depth ≤ 2 ^ max left.depth right.depth :=
      Nat.pow_le_pow_right (by decide) (le_max_right _ _)
    omega

/-- Every leaf branch of `T : Tableau b` is obtained by extending `b` with a list of at most
`2 * T.depth` signed formulas. -/
theorem exists_list_addSigned_of_mem_branches {b : Set (SignedFormula α)} :
    ∀ {T : Tableau b} {b' : Set (SignedFormula α)}, b' ∈ T.branches →
      ∃ xs : List (SignedFormula α), xs.length ≤ 2 * T.depth ∧ b' = addSigned b xs
  | .leaf b, b', hb' => by
    simp only [branches_leaf, List.mem_singleton] at hb'
    subst hb'
    exact ⟨[], by simp⟩
  | .linear r _ _ next, b', hb' => by
    simp only [branches_linear] at hb'
    obtain ⟨xs, hlen, rfl⟩ := exists_list_addSigned_of_mem_branches hb'
    refine ⟨r.conclusions ++ xs, ?_, addSigned_addSigned b r.conclusions xs⟩
    have hr := r.conclusions_length_le_two
    simp only [depth_linear, List.length_append]
    omega
  | .branch r _ _ _ left right, b', hb' => by
    simp only [branches_branch, List.mem_append] at hb'
    rcases hb' with hl | hr
    · obtain ⟨xs, hlen, rfl⟩ := exists_list_addSigned_of_mem_branches hl
      refine ⟨r.leftConclusions ++ xs, ?_, addSigned_addSigned b r.leftConclusions xs⟩
      have hc := r.leftConclusions_length_le_two
      simp only [depth_branch, List.length_append]
      have hmax : left.depth ≤ max left.depth right.depth := le_max_left _ _
      omega
    · obtain ⟨xs, hlen, rfl⟩ := exists_list_addSigned_of_mem_branches hr
      refine ⟨r.rightConclusions ++ xs, ?_, addSigned_addSigned b r.rightConclusions xs⟩
      have hc := r.rightConclusions_length_le_two
      simp only [depth_branch, List.length_append]
      have hmax : right.depth ≤ max left.depth right.depth := le_max_right _ _
      omega

/-- Every leaf branch of `T : Tableau b` is the union of `b` and a finite set of cardinality at
most `2 * T.depth`. -/
theorem exists_finset_union_of_mem_branches {b : Set (SignedFormula α)} {T : Tableau b}
    {b' : Set (SignedFormula α)} (hb' : b' ∈ T.branches) :
    ∃ Δ : Finset (SignedFormula α),
      Δ.card ≤ 2 * T.depth ∧ b' = b ∪ (Δ : Set (SignedFormula α)) := by
  classical
  obtain ⟨xs, hlen, rfl⟩ := exists_list_addSigned_of_mem_branches hb'
  refine ⟨xs.toFinset, (xs.toFinset_card_le).trans hlen, ?_⟩
  ext x
  simp

/-- If the root branch `b` is finite, then every leaf branch of any tableau `T : Tableau b` is
finite. -/
theorem finite_of_mem_branches {b : Set (SignedFormula α)} (hb : b.Finite) {T : Tableau b}
    {b' : Set (SignedFormula α)} (hb' : b' ∈ T.branches) : b'.Finite := by
  obtain ⟨Δ, _, rfl⟩ := exists_finset_union_of_mem_branches hb'
  exact hb.union Δ.finite_toSet

end Tableau

/-- Initial signed formula set `{0(A)} ∪ {1(B) | B ∈ Γ}` for testing `Γ ⊢ A`. -/
def initialSet (Γ : Set (Formula α)) (A : Formula α) : Set (SignedFormula α) :=
  {.zero A} ∪ {x | ∃ B ∈ Γ, x = .one B}

/-- Definitional expansion of `initialSet`. -/
lemma initialSet_def (Γ : Set (Formula α)) (A : Formula α) :
    initialSet Γ A = {.zero A} ∪ {x | ∃ B ∈ Γ, x = .one B} := rfl

/-- Characterization of membership in `initialSet Γ A`. -/
@[simp, grind =] theorem mem_initialSet_iff {Γ : Set (Formula α)} {A : Formula α}
    {x : SignedFormula α} :
    x ∈ initialSet Γ A ↔ x = .zero A ∨ ∃ B ∈ Γ, x = .one B := by
  simp [initialSet]

/-- `0(A)` belongs to `initialSet Γ A`. -/
theorem zero_mem_initialSet (Γ : Set (Formula α)) (A : Formula α) :
    .zero A ∈ initialSet Γ A := by
  simp

/-- Characterization of negative signed formulas in `initialSet Γ A`. -/
theorem zero_mem_initialSet_iff {Γ : Set (Formula α)} {A B : Formula α} :
    .zero B ∈ initialSet Γ A ↔ B = A := by
  simp

/-- Characterization of positive signed formulas in `initialSet Γ A`. -/
theorem one_mem_initialSet_iff {Γ : Set (Formula α)} {A B : Formula α} :
    .one B ∈ initialSet Γ A ↔ B ∈ Γ := by
  simp

/-- Monotonicity of `initialSet` in the premise set `Γ`. -/
theorem initialSet_mono {Γ Δ : Set (Formula α)} (hsub : Γ ⊆ Δ) (A : Formula α) :
    initialSet Γ A ⊆ initialSet Δ A := by
  intro x hx
  simp only [mem_initialSet_iff] at hx ⊢
  rcases hx with rfl | ⟨B, hB, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨B, hsub hB, rfl⟩

/-- Initial set with empty premises is the singleton `{0(A)}`. -/
@[simp, grind =] theorem initialSet_empty (A : Formula α) :
    initialSet (∅ : Set (Formula α)) A = {.zero A} := by
  ext x
  simp

/-- If `Γ` is finite, then `initialSet Γ A` is finite. -/
theorem initialSet_finite {Γ : Set (Formula α)} (hΓ : Γ.Finite) (A : Formula α) :
    (initialSet Γ A).Finite := by
  have himg : {x : SignedFormula α | ∃ B ∈ Γ, x = .one B} = SignedFormula.one '' Γ := by
    ext x
    simp [eq_comm]
  rw [initialSet_def, himg]
  exact (Set.finite_singleton _).union (hΓ.image SignedFormula.one)

/-- **Tableau provability** $\Gamma \vdash A$: there exists a closed tableau rooted at
`initialSet Γ A`. -/
def TableauProves (Γ : Set (Formula α)) (A : Formula α) : Prop :=
  ∃ T : Tableau (initialSet Γ A), T.IsClosed

/-- Definitional expansion of `TableauProves`. -/
lemma tableauProves_def (Γ : Set (Formula α)) (A : Formula α) :
    TableauProves Γ A = (∃ T : Tableau (initialSet Γ A), T.IsClosed) := rfl

/-- Characterization of `TableauProves`. -/
@[simp, grind =] theorem tableauProves_iff {Γ : Set (Formula α)} {A : Formula α} :
    TableauProves Γ A ↔ ∃ T : Tableau (initialSet Γ A), T.IsClosed := Iff.rfl

end Tableaux

section Compactness

variable {α : Type u}

/-- Generalized monotonicity (contraction) for closed tableaux: if `b ⊆ b'` and `T : Tableau b` is
closed, then there exists a closed tableau `T' : Tableau b'`. -/
theorem exists_isClosed_tableau_of_subset {b b' : Set (SignedFormula α)}
    (hsub : b ⊆ b') (T : Tableau b) (hT : T.IsClosed) :
    ∃ T' : Tableau b', T'.IsClosed := by
  classical
  cases T with
  | leaf _ =>
    exact ⟨.leaf b', hT.mono hsub⟩
  | linear r hprem _ next =>
    by_cases hall : ∀ x ∈ r.conclusions, x ∈ b'
    · exact exists_isClosed_tableau_of_subset (addSigned_subset_of_forall hsub hall) next hT
    · push Not at hall
      obtain ⟨next', hnext'⟩ :=
        exists_isClosed_tableau_of_subset (addSigned_mono hsub r.conclusions) next hT
      exact ⟨.linear r (hsub hprem) hall next', hnext'⟩
  | branch r hprem _ _ left right =>
    by_cases hL : ∀ x ∈ r.leftConclusions, x ∈ b'
    · exact exists_isClosed_tableau_of_subset (addSigned_subset_of_forall hsub hL) left hT.1
    · push Not at hL
      by_cases hR : ∀ x ∈ r.rightConclusions, x ∈ b'
      · exact exists_isClosed_tableau_of_subset (addSigned_subset_of_forall hsub hR) right hT.2
      · push Not at hR
        obtain ⟨left', hl'⟩ :=
          exists_isClosed_tableau_of_subset (addSigned_mono hsub r.leftConclusions) left hT.1
        obtain ⟨right', hr'⟩ :=
          exists_isClosed_tableau_of_subset (addSigned_mono hsub r.rightConclusions) right hT.2
        exact ⟨.branch r (hsub hprem) hL hR left' right', hl', hr'⟩

/-- Monotonicity of tableau provability with respect to premise inclusion. -/
theorem tableauProves_mono {Γ Δ : Set (Formula α)} (hsub : Γ ⊆ Δ) {A : Formula α}
    (h : TableauProves Γ A) : TableauProves Δ A := by
  obtain ⟨T, hT⟩ := h
  exact exists_isClosed_tableau_of_subset (initialSet_mono hsub A) T hT

/-- **Pruning** of closed tableaux: every closed tableau `T : Tableau b` can be pruned to a closed
tableau rooted at a finite subset `Δ₀ ⊆ b`. -/
theorem exists_finset_isClosed_tableau {b : Set (SignedFormula α)} (T : Tableau b)
    (hT : T.IsClosed) :
    ∃ Δ₀ : Finset (SignedFormula α), (Δ₀ : Set (SignedFormula α)) ⊆ b ∧
      ∃ T₀ : Tableau (Δ₀ : Set (SignedFormula α)), T₀.IsClosed := by
  classical
  cases T with
  | leaf _ =>
    rcases hT with ⟨F, h1, h0⟩
    refine ⟨{.one F, .zero F}, ?_, .leaf _, ?_⟩
    · intro x hx
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl <;> assumption
    · exact ⟨F, by simp, by simp⟩
  | linear r hprem _ next =>
    obtain ⟨Δ₀, hsub, T₀, hT₀⟩ := exists_finset_isClosed_tableau next hT
    let Δ₁ : Finset (SignedFormula α) := insert r.premise (Δ₀.filter (· ∉ r.conclusions))
    have hsub₁ : (Δ₁ : Set (SignedFormula α)) ⊆ b := by
      intro x hx
      simp only [Δ₁, Finset.coe_insert, Finset.coe_filter, Set.mem_insert_iff,
        Set.mem_ofPred_eq] at hx
      rcases hx with rfl | ⟨hxΔ, hnotin⟩
      · exact hprem
      · exact (hsub hxΔ).resolve_right hnotin
    have hΔ₀_sub : (Δ₀ : Set (SignedFormula α)) ⊆ addSigned (Δ₁ : Set (SignedFormula α))
        r.conclusions := by
      intro x hx
      by_cases hmem : x ∈ r.conclusions
      · exact Or.inr hmem
      · exact Or.inl (by simp [Δ₁, Finset.mem_coe.mp hx, hmem])
    refine ⟨Δ₁, hsub₁, ?_⟩
    by_cases hall : ∀ x ∈ r.conclusions, x ∈ (Δ₁ : Set (SignedFormula α))
    · exact exists_isClosed_tableau_of_subset
        (hΔ₀_sub.trans (addSigned_subset_of_forall Set.Subset.rfl hall)) T₀ hT₀
    · push Not at hall
      obtain ⟨T₁, hT₁⟩ := exists_isClosed_tableau_of_subset hΔ₀_sub T₀ hT₀
      have hprem₁ : r.premise ∈ (Δ₁ : Set (SignedFormula α)) := by simp [Δ₁]
      exact ⟨.linear r hprem₁ hall T₁, hT₁⟩
  | branch r hprem _ _ left right =>
    obtain ⟨ΔL, hsubL, TL, hTL⟩ := exists_finset_isClosed_tableau left hT.1
    obtain ⟨ΔR, hsubR, TR, hTR⟩ := exists_finset_isClosed_tableau right hT.2
    let Δ₁ : Finset (SignedFormula α) :=
      insert r.premise (ΔL.filter (· ∉ r.leftConclusions) ∪ ΔR.filter (· ∉ r.rightConclusions))
    have hsub₁ : (Δ₁ : Set (SignedFormula α)) ⊆ b := by
      intro x hx
      simp only [Δ₁, Finset.coe_insert, Finset.coe_union, Finset.coe_filter, Set.mem_insert_iff,
        Set.mem_union, Set.mem_ofPred_eq] at hx
      rcases hx with rfl | ⟨hxL, hnotL⟩ | ⟨hxR, hnotR⟩
      · exact hprem
      · exact (hsubL hxL).resolve_right hnotL
      · exact (hsubR hxR).resolve_right hnotR
    have hΔL_sub : (ΔL : Set (SignedFormula α)) ⊆ addSigned (Δ₁ : Set (SignedFormula α))
        r.leftConclusions := by
      intro x hx
      by_cases hmem : x ∈ r.leftConclusions
      · exact Or.inr hmem
      · exact Or.inl (by simp [Δ₁, Finset.mem_coe.mp hx, hmem])
    have hΔR_sub : (ΔR : Set (SignedFormula α)) ⊆ addSigned (Δ₁ : Set (SignedFormula α))
        r.rightConclusions := by
      intro x hx
      by_cases hmem : x ∈ r.rightConclusions
      · exact Or.inr hmem
      · exact Or.inl (by simp [Δ₁, Finset.mem_coe.mp hx, hmem])
    refine ⟨Δ₁, hsub₁, ?_⟩
    by_cases hL : ∀ x ∈ r.leftConclusions, x ∈ (Δ₁ : Set (SignedFormula α))
    · exact exists_isClosed_tableau_of_subset
        (hΔL_sub.trans (addSigned_subset_of_forall Set.Subset.rfl hL)) TL hTL
    · push Not at hL
      by_cases hR : ∀ x ∈ r.rightConclusions, x ∈ (Δ₁ : Set (SignedFormula α))
      · exact exists_isClosed_tableau_of_subset
          (hΔR_sub.trans (addSigned_subset_of_forall Set.Subset.rfl hR)) TR hTR
      · push Not at hR
        obtain ⟨TL', hTL'⟩ := exists_isClosed_tableau_of_subset hΔL_sub TL hTL
        obtain ⟨TR', hTR'⟩ := exists_isClosed_tableau_of_subset hΔR_sub TR hTR
        have hprem₁ : r.premise ∈ (Δ₁ : Set (SignedFormula α)) := by simp [Δ₁]
        exact ⟨.branch r hprem₁ hL hR TL' TR', ⟨hTL', hTR'⟩⟩

/-- **Compactness of tableau proofs** (finset form): `Γ ⊢ A` if and only if `Γ₀ ⊢ A` for some
finite subset `Γ₀ : Finset (Formula α)` of `Γ`. -/
theorem tableauProves_iff_exists_finset_subset {Γ : Set (Formula α)} {A : Formula α} :
    TableauProves Γ A ↔
      ∃ Γ₀ : Finset (Formula α), (Γ₀ : Set (Formula α)) ⊆ Γ ∧
        TableauProves (Γ₀ : Set (Formula α)) A := by
  constructor
  · intro h
    classical
    obtain ⟨T, hT⟩ := h
    obtain ⟨Δ₀, hsub, T₀, hT₀⟩ := exists_finset_isClosed_tableau T hT
    let S : Set (Formula α) := {B : Formula α | .one B ∈ Δ₀}
    have hSfin : S.Finite :=
      (Δ₀.finite_toSet.image SignedFormula.formula).subset fun B hB ↦ ⟨.one B, hB, rfl⟩
    let Γ₀ : Finset (Formula α) := hSfin.toFinset
    refine ⟨Γ₀, ?_, ?_⟩
    · intro B hB
      have hB' : .one B ∈ (Δ₀ : Set (SignedFormula α)) :=
        hSfin.mem_toFinset.mp (Finset.mem_coe.mp hB)
      exact one_mem_initialSet_iff.mp (hsub hB')
    · have hΔ₀_sub : (Δ₀ : Set (SignedFormula α)) ⊆
          initialSet (Γ₀ : Set (Formula α)) A := by
        intro x hx
        have hxinit := hsub hx
        simp only [mem_initialSet_iff] at hxinit ⊢
        rcases hxinit with rfl | ⟨B, _, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨B, Finset.mem_coe.mpr (hSfin.mem_toFinset.mpr hx), rfl⟩
      exact exists_isClosed_tableau_of_subset hΔ₀_sub T₀ hT₀
  · rintro ⟨Γ₀, hsub, hΓ₀⟩
    exact tableauProves_mono hsub hΓ₀

/-- **Compactness of tableau proofs** (set-finite form): `Γ ⊢ A` if and only if `Γ₀ ⊢ A` for some
finite subset `Γ₀ ⊆ Γ`. -/
theorem tableauProves_iff_exists_finite_subset {Γ : Set (Formula α)} {A : Formula α} :
    TableauProves Γ A ↔
      ∃ Γ₀ : Set (Formula α), Γ₀.Finite ∧ Γ₀ ⊆ Γ ∧ TableauProves Γ₀ A := by
  rw [tableauProves_iff_exists_finset_subset]
  constructor
  · rintro ⟨Γ₀, hsub, hΓ₀⟩
    exact ⟨↑Γ₀, Γ₀.finite_toSet, hsub, hΓ₀⟩
  · rintro ⟨Γ₀, hfin, hsub, hΓ₀⟩
    obtain ⟨Γ₀', rfl⟩ := hfin.exists_finset_coe
    exact ⟨Γ₀', hsub, hΓ₀⟩

end Compactness

section RuleR

variable {α : Type u}

/-- Linear tableau rules extended with the redundant rule concluding `1(•A)` from `0(◦A)`. -/
inductive LinearRuleWithR (α : Type u) : Type u
  /-- Any standard linear tableau rule. -/
  | ofLinear (r : LinearRule α) : LinearRuleWithR α
  /-- Extended rule: `0(◦A)` yields `1(•A)`. -/
  | ruleR (A : Formula α) : LinearRuleWithR α
  deriving DecidableEq

namespace LinearRuleWithR

/-- Premise signed formula of an extended linear tableau rule. -/
def premise : LinearRuleWithR α → SignedFormula α
  | .ofLinear r => r.premise
  | .ruleR A => .zero (.cons A)

/-- Definitional expansion of `LinearRuleWithR.premise`. -/
lemma premise_def (r : LinearRuleWithR α) :
    r.premise = match r with
      | .ofLinear r => r.premise
      | .ruleR A => .zero (.cons A) := by
  cases r <;> rfl

/-- Premise of a standard linear rule lifted to `LinearRuleWithR`. -/
@[simp, grind =] theorem premise_ofLinear (r : LinearRule α) :
    (ofLinear r).premise = r.premise := rfl

/-- Premise of the extended rule `ruleR A` is `0(◦A)`. -/
@[simp, grind =] theorem premise_ruleR (A : Formula α) :
    (ruleR A).premise = .zero (.cons A) := rfl

/-- Conclusions produced by an extended linear tableau rule. -/
def conclusions : LinearRuleWithR α → List (SignedFormula α)
  | .ofLinear r => r.conclusions
  | .ruleR A => [.one (.incon A)]

/-- Definitional expansion of `LinearRuleWithR.conclusions`. -/
lemma conclusions_def (r : LinearRuleWithR α) :
    r.conclusions = match r with
      | .ofLinear r => r.conclusions
      | .ruleR A => [.one (.incon A)] := by
  cases r <;> rfl

/-- Conclusions of a standard linear rule lifted to `LinearRuleWithR`. -/
@[simp, grind =] theorem conclusions_ofLinear (r : LinearRule α) :
    (ofLinear r).conclusions = r.conclusions := rfl

/-- Conclusion of the extended rule `ruleR A` is `[1(•A)]`. -/
@[simp, grind =] theorem conclusions_ruleR (A : Formula α) :
    (ruleR A).conclusions = [.one (.incon A)] := rfl

end LinearRuleWithR

/-- Tableau derivation trees allowing the extended rule concluding `1(•A)` from `0(◦A)`. -/
inductive TableauWithR : Set (SignedFormula α) → Type u
  /-- Leaf node representing a branch `b` with no further expansion. -/
  | leaf (b : Set (SignedFormula α)) : TableauWithR b
  /-- Non-redundant application of an extended linear rule `r`. -/
  | linear {b : Set (SignedFormula α)} (r : LinearRuleWithR α)
      (hprem : r.premise ∈ b) (hnew : ∃ x ∈ r.conclusions, x ∉ b)
      (next : TableauWithR (addSigned b r.conclusions)) : TableauWithR b
  /-- Non-redundant application of a branching rule `r`. -/
  | branch {b : Set (SignedFormula α)} (r : BranchRule α)
      (hprem : r.premise ∈ b)
      (hleft : ∃ x ∈ r.leftConclusions, x ∉ b)
      (hright : ∃ x ∈ r.rightConclusions, x ∉ b)
      (left : TableauWithR (addSigned b r.leftConclusions))
      (right : TableauWithR (addSigned b r.rightConclusions)) : TableauWithR b

namespace TableauWithR

/-- Convenience constructor applying the extended rule `0(◦A) ↦ 1(•A)`. -/
def ruleR {b : Set (SignedFormula α)} (A : Formula α) (hprem : .zero (.cons A) ∈ b)
    (hnew : .one (.incon A) ∉ b) (next : TableauWithR (addSigned b [.one (.incon A)])) :
    TableauWithR b :=
  .linear (.ruleR A) hprem ⟨.one (.incon A), by simp, hnew⟩ next

/-- An extended tableau is closed if every leaf branch is closed. -/
def IsClosed {b : Set (SignedFormula α)} : TableauWithR b → Prop
  | .leaf b => BranchClosed b
  | .linear _ _ _ next => next.IsClosed
  | .branch _ _ _ _ left right => left.IsClosed ∧ right.IsClosed

/-- Definitional expansion of `TableauWithR.IsClosed`. -/
lemma isClosed_def {b : Set (SignedFormula α)} (T : TableauWithR b) :
    T.IsClosed = match T with
      | .leaf b => BranchClosed b
      | .linear _ _ _ next => next.IsClosed
      | .branch _ _ _ _ left right => left.IsClosed ∧ right.IsClosed := by
  cases T <;> rfl

/-- A leaf extended tableau is closed if and only if its branch is closed. -/
@[simp, grind =] theorem isClosed_leaf (b : Set (SignedFormula α)) :
    (leaf b).IsClosed ↔ BranchClosed b := Iff.rfl

/-- A linear-step extended tableau is closed if and only if its continuation is closed. -/
@[simp, grind =] theorem isClosed_linear {b : Set (SignedFormula α)} (r : LinearRuleWithR α)
    (hprem : r.premise ∈ b) (hnew : ∃ x ∈ r.conclusions, x ∉ b)
    (next : TableauWithR (addSigned b r.conclusions)) :
    (linear r hprem hnew next).IsClosed ↔ next.IsClosed := Iff.rfl

/-- A branching extended tableau is closed if and only if both subtableaux are closed. -/
@[simp, grind =] theorem isClosed_branch {b : Set (SignedFormula α)} (r : BranchRule α)
    (hprem : r.premise ∈ b)
    (hleft : ∃ x ∈ r.leftConclusions, x ∉ b)
    (hright : ∃ x ∈ r.rightConclusions, x ∉ b)
    (left : TableauWithR (addSigned b r.leftConclusions))
    (right : TableauWithR (addSigned b r.rightConclusions)) :
    (branch r hprem hleft hright left right).IsClosed ↔ left.IsClosed ∧ right.IsClosed :=
  Iff.rfl

end TableauWithR

/-- Embed a standard tableau into `TableauWithR`. -/
def Tableau.toTableauWithR {b : Set (SignedFormula α)} : Tableau b → TableauWithR b
  | .leaf b => .leaf b
  | .linear r hprem hnew next => .linear (.ofLinear r) hprem hnew next.toTableauWithR
  | .branch r hprem hleft hright left right =>
      .branch r hprem hleft hright left.toTableauWithR right.toTableauWithR

/-- Closure is preserved and reflected by embedding `Tableau` into `TableauWithR`. -/
@[simp, grind =] theorem isClosed_toTableauWithR_iff {b : Set (SignedFormula α)} :
    ∀ (T : Tableau b), T.toTableauWithR.IsClosed ↔ T.IsClosed
  | .leaf _ => Iff.rfl
  | .linear _ _ _ next => isClosed_toTableauWithR_iff next
  | .branch _ _ _ _ left right => by
    simp only [Tableau.toTableauWithR, TableauWithR.isClosed_branch, Tableau.isClosed_branch,
      isClosed_toTableauWithR_iff left, isClosed_toTableauWithR_iff right]

/-- Provability in the extended tableau system with the rule `0(◦A) ↦ 1(•A)`. -/
def TableauProvesWithR (Γ : Set (Formula α)) (A : Formula α) : Prop :=
  ∃ T : TableauWithR (initialSet Γ A), T.IsClosed

/-- Definitional expansion of `TableauProvesWithR`. -/
lemma tableauProvesWithR_def (Γ : Set (Formula α)) (A : Formula α) :
    TableauProvesWithR Γ A = (∃ T : TableauWithR (initialSet Γ A), T.IsClosed) := rfl

/-- Characterization of `TableauProvesWithR`. -/
@[simp, grind =] theorem tableauProvesWithR_iff {Γ : Set (Formula α)} {A : Formula α} :
    TableauProvesWithR Γ A ↔ ∃ T : TableauWithR (initialSet Γ A), T.IsClosed := Iff.rfl

private theorem addSigned_subset_insert_of_subset_insert {b b' : Set (SignedFormula α)}
    {z : SignedFormula α} (hsub : b ⊆ insert z b') (xs : List (SignedFormula α)) :
    addSigned b xs ⊆ insert z (addSigned b' xs) := by
  intro x hx
  rcases hx with hb | hxs
  · rcases hsub hb with rfl | hb'
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Or.inl hb')
  · exact Set.mem_insert_of_mem _ (Or.inr hxs)

private theorem elim_one_incon_of_zero_cons {A : Formula α} {b b' : Set (SignedFormula α)}
    (hsub : b ⊆ insert (.one (.incon A)) b') (hcons : .zero (.cons A) ∈ b')
    (T : Tableau b) (hT : T.IsClosed) :
    ∃ T' : Tableau b', T'.IsClosed := by
  classical
  cases T with
  | leaf _ =>
    rcases hT with ⟨F, h1, h0⟩
    have h0' : .zero F ∈ b' := by
      rcases hsub h0 with heq | hmem
      · cases heq
      · exact hmem
    rcases hsub h1 with heq | h1'
    · cases heq
      by_cases hc : .one (.cons A) ∈ b'
      · exact ⟨.leaf b', ⟨.cons A, hc, hcons⟩⟩
      · refine ⟨.linear (.rule13 A) h0' ⟨.one (.cons A), by simp, hc⟩ (.leaf _), ?_⟩
        exact ⟨.cons A, by simp, Or.inl hcons⟩
    · exact ⟨.leaf b', ⟨F, h1', h0'⟩⟩
  | linear r hprem _ next =>
    rcases hsub hprem with heq | hprem'
    · have hconcs : r.conclusions = [.zero (.cons A)] := by
        cases r with
        | rule12 B =>
          simp only [LinearRule.premise_rule12, SignedFormula.one.injEq,
            Formula.incon.injEq] at heq
          subst heq
          rfl
        | rule1 _ _ | rule4 _ _ | rule6 _ _ | rule7 _ _ | rule9 _ | rule10 _ | rule13 _ =>
          simp at heq
      have hnextSub : addSigned b r.conclusions ⊆ insert (.one (.incon A)) b' := by
        intro x hx
        rw [mem_addSigned_iff] at hx
        rcases hx with hb | hcon
        · exact hsub hb
        · rw [hconcs, List.mem_singleton] at hcon
          subst hcon
          exact Set.mem_insert_of_mem _ hcons
      exact elim_one_incon_of_zero_cons hnextSub hcons next hT
    · by_cases hall : ∀ x ∈ r.conclusions, x ∈ b'
      · have hnextSub : addSigned b r.conclusions ⊆ insert (.one (.incon A)) b' := by
          intro x hx
          rcases hx with hb | hcon
          · exact hsub hb
          · exact Set.mem_insert_of_mem _ (hall x hcon)
        exact elim_one_incon_of_zero_cons hnextSub hcons next hT
      · push Not at hall
        obtain ⟨next', hnext'⟩ := elim_one_incon_of_zero_cons
          (addSigned_subset_insert_of_subset_insert hsub r.conclusions)
          (subset_addSigned b' r.conclusions hcons) next hT
        exact ⟨.linear r hprem' hall next', hnext'⟩
  | branch r hprem _ _ left right =>
    have hprem' : r.premise ∈ b' := by
      rcases hsub hprem with heq | hmem
      · cases r <;> simp at heq
      · exact hmem
    by_cases hL : ∀ x ∈ r.leftConclusions, x ∈ b'
    · have hlSub : addSigned b r.leftConclusions ⊆ insert (.one (.incon A)) b' := by
        intro x hx
        rcases hx with hb | hcon
        · exact hsub hb
        · exact Set.mem_insert_of_mem _ (hL x hcon)
      exact elim_one_incon_of_zero_cons hlSub hcons left hT.1
    · push Not at hL
      by_cases hR : ∀ x ∈ r.rightConclusions, x ∈ b'
      · have hrSub : addSigned b r.rightConclusions ⊆ insert (.one (.incon A)) b' := by
          intro x hx
          rcases hx with hb | hcon
          · exact hsub hb
          · exact Set.mem_insert_of_mem _ (hR x hcon)
        exact elim_one_incon_of_zero_cons hrSub hcons right hT.2
      · push Not at hR
        obtain ⟨left', hl'⟩ := elim_one_incon_of_zero_cons
          (addSigned_subset_insert_of_subset_insert hsub r.leftConclusions)
          (subset_addSigned b' r.leftConclusions hcons) left hT.1
        obtain ⟨right', hr'⟩ := elim_one_incon_of_zero_cons
          (addSigned_subset_insert_of_subset_insert hsub r.rightConclusions)
          (subset_addSigned b' r.rightConclusions hcons) right hT.2
        exact ⟨.branch r hprem' hL hR left' right', hl', hr'⟩

private theorem exists_isClosed_tableau_of_isClosed_tableauWithR_aux :
    ∀ {b : Set (SignedFormula α)} (T : TableauWithR b),
      T.IsClosed → ∃ T' : Tableau b, T'.IsClosed
  | b, .leaf _, hT => ⟨.leaf b, hT⟩
  | _, .linear (.ofLinear r) hprem hnew next, hT => by
    obtain ⟨next', hnext'⟩ := exists_isClosed_tableau_of_isClosed_tableauWithR_aux next hT
    exact ⟨.linear r hprem hnew next', hnext'⟩
  | b, .linear (.ruleR A) hprem _ next, hT => by
    obtain ⟨next', hnext'⟩ := exists_isClosed_tableau_of_isClosed_tableauWithR_aux next hT
    have hsub : addSigned b (LinearRuleWithR.ruleR A).conclusions ⊆
        insert (.one (.incon A)) b := by
      intro x hx
      rw [mem_addSigned_iff] at hx
      rcases hx with hb | hcon
      · exact Set.mem_insert_of_mem _ hb
      · simp only [LinearRuleWithR.conclusions_ruleR, List.mem_singleton] at hcon
        subst hcon
        exact Set.mem_insert _ _
    exact elim_one_incon_of_zero_cons hsub hprem next' hnext'
  | _, .branch r hprem hleft hright left right, hT => by
    obtain ⟨left', hl'⟩ := exists_isClosed_tableau_of_isClosed_tableauWithR_aux left hT.1
    obtain ⟨right', hr'⟩ := exists_isClosed_tableau_of_isClosed_tableauWithR_aux right hT.2
    exact ⟨.branch r hprem hleft hright left' right', hl', hr'⟩

/-- Redundancy of the rule `0(◦A) ↦ 1(•A)`: every closed extended tableau `TableauWithR b` can be
translated into a closed standard tableau `Tableau b` without that rule. -/
theorem exists_isClosed_tableau_of_isClosed_tableauWithR {b : Set (SignedFormula α)}
    (T : TableauWithR b) (hT : T.IsClosed) :
    ∃ T' : Tableau b, T'.IsClosed :=
  exists_isClosed_tableau_of_isClosed_tableauWithR_aux T hT

/-- Provability in `TableauWithR` coincides with provability in the standard tableau system. -/
theorem tableauProvesWithR_iff_tableauProves {Γ : Set (Formula α)} {A : Formula α} :
    TableauProvesWithR Γ A ↔ TableauProves Γ A := by
  constructor
  · rintro ⟨T, hT⟩
    exact exists_isClosed_tableau_of_isClosed_tableauWithR T hT
  · rintro ⟨T, hT⟩
    exact ⟨T.toTableauWithR, (isClosed_toTableauWithR_iff T).mpr hT⟩

end RuleR

end Papers.arxiv_2412_10588
