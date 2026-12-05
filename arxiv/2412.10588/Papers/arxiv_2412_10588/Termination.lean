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

public import Papers.arxiv_2412_10588.Tableau
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Set.Finite.Basic

import Mathlib.Data.Finset.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Order.WellFounded

/-!
# Termination and Soundness for $LET_F$ Tableaux

This module formalizes generalized subformulas, termination of analytic tableaux on finite initial
branches (together with an explicit infinite-premise counterexample to unrestricted termination),
branch satisfiability, preservation of satisfiability under all thirteen tableau rules, and
soundness of the $LET_F$ tableau calculus with respect to its valuation semantics.

## Main declarations

- `Formula.IsSubformula`, `Formula.IsProperSubformula`, `Formula.IsGenSubformula`,
  `Formula.IsReflGenSubformula`, `Formula.genSubfList`, `Formula.genSubformulas`,
  `signedGenClosure`: standard and generalized subformula relations, strict complexity decrease,
  and finite closure bounds.
- `BranchStep`, `wellFounded_revBranchStep_of_finite`, `Tableau.depth_le_of_finite`,
  `Tableau.Extends`, `exists_isTerminated_extension_of_finite`,
  `exists_isTerminated_tableau_of_finite`, `exists_isTerminated_tableau_initialSet`:
  termination, depth bounds, and well-foundedness of non-redundant expansion on finite branches.
- `infiniteBranchPremises`, `not_exists_isTerminated_tableau_infinite`,
  `exists_infinite_branchStep_chain`:
  counterexamples showing that unrestricted termination fails on infinite premise sets.
- `BranchSatisfiedBy`, `BranchSatisfiable`, `LinearRule.branchSatisfiedBy_addSigned`,
  `BranchRule.branchSatisfiedBy_addSigned`, `Tableau.exists_branchSatisfiedBy_mem_branches`,
  `soundness`: branch satisfiability preservation and soundness
  $\Gamma \vdash A \implies \Gamma \vDash A$.

## Source correspondence

- `letf.tableaux.final.tex`:
  - Section 4.1, `\label{terminates}`: `wellFounded_revBranchStep_of_finite`,
    `Tableau.depth_le_of_finite`, `exists_isTerminated_tableau_of_finite`, and infinite-premise
    counterexamples `not_exists_isTerminated_tableau_infinite`, `exists_infinite_branchStep_chain`.
  - Section 4.1, `\label{letf.sat.branch}`: `BranchSatisfiedBy`, `BranchSatisfiable`,
    `not_branchSatisfiable_of_branchClosed`.
  - Section 4.1, `\label{lema-ramos-correcao}`: `LinearRule.branchSatisfiedBy_addSigned`,
    `LinearRule.preserves_branchSatisfiable`, `BranchRule.branchSatisfiedBy_addSigned`,
    `BranchRule.preserves_branchSatisfiable`.
  - Section 4.1, Soundness theorem: `soundness`, `not_tableauProves_of_not_semanticEntails`.
  - Section 4.3, `\label{gen.subf}`: `Formula.IsSubformula`, `Formula.IsProperSubformula`,
    `Formula.IsGenSubformula`, `Formula.IsGenSubformula.complexity_lt`, `Formula.genSubformulas`.

## Formalization Notes

- In `letf.tableaux.final.tex`, the
  termination theorem states without a finiteness restriction that every $LET_F$-tableau
  terminates after finitely many steps. Over an infinite premise set such as
  `infiniteBranchPremises`, no tableau rooted at `initialSet infiniteBranchPremises (.atom 0)`
  is terminated (`not_exists_isTerminated_tableau_infinite`), and there is an infinite chain of
  non-redundant rule applications (`exists_infinite_branchStep_chain`). Termination holds for all
  finite initial branches (`exists_isTerminated_tableau_of_finite`, `Tableau.depth_le_of_finite`).
-/

@[expose] public section

namespace Papers.arxiv_2412_10588

universe u

section GeneralizedSubformulas

namespace Formula

variable {α : Type u}

/-- Standard reflexive-transitive subformula relation `IsSubformula B A`, meaning `B` is a
subformula of `A` in the usual sense. -/
inductive IsSubformula : Formula α → Formula α → Prop
  /-- Every formula is a subformula of itself. -/
  | refl (A : Formula α) : IsSubformula A A
  /-- A subformula of `A` is a subformula of `◦ A`. -/
  | cons {B A : Formula α} : IsSubformula B A → IsSubformula B (.cons A)
  /-- A subformula of `A` is a subformula of `• A`. -/
  | incon {B A : Formula α} : IsSubformula B A → IsSubformula B (.incon A)
  /-- A subformula of `A` is a subformula of `¬ A`. -/
  | neg {B A : Formula α} : IsSubformula B A → IsSubformula B (.neg A)
  /-- A subformula of `A` is a subformula of `A ∧ C`. -/
  | and_left {B A C : Formula α} : IsSubformula B A → IsSubformula B (.and A C)
  /-- A subformula of `C` is a subformula of `A ∧ C`. -/
  | and_right {B A C : Formula α} : IsSubformula B C → IsSubformula B (.and A C)
  /-- A subformula of `A` is a subformula of `A ∨ C`. -/
  | or_left {B A C : Formula α} : IsSubformula B A → IsSubformula B (.or A C)
  /-- A subformula of `C` is a subformula of `A ∨ C`. -/
  | or_right {B A C : Formula α} : IsSubformula B C → IsSubformula B (.or A C)

/-- Transitivity of the standard subformula relation. -/
theorem IsSubformula.trans {C B A : Formula α} (hCB : IsSubformula C B)
    (hBA : IsSubformula B A) : IsSubformula C A := by
  induction hBA with
  | refl => exact hCB
  | cons _ ih => exact .cons ih
  | incon _ ih => exact .incon ih
  | neg _ ih => exact .neg ih
  | and_left _ ih => exact .and_left ih
  | and_right _ ih => exact .and_right ih
  | or_left _ ih => exact .or_left ih
  | or_right _ ih => exact .or_right ih

/-- Every subformula has complexity less than or equal to that of the ambient formula. -/
theorem IsSubformula.complexity_le {B A : Formula α} (h : IsSubformula B A) :
    B.complexity ≤ A.complexity := by
  induction h with
  | refl => exact le_rfl
  | cons _ ih => simp only [complexity_cons]; omega
  | incon _ ih => simp only [complexity_incon]; omega
  | neg _ ih => simp only [complexity_neg]; omega
  | and_left _ ih => simp only [complexity_and]; omega
  | and_right _ ih => simp only [complexity_and]; omega
  | or_left _ ih => simp only [complexity_or]; omega
  | or_right _ ih => simp only [complexity_or]; omega

/-- Characterization of subformulas of an atom. -/
@[simp, grind =] theorem isSubformula_atom_iff {B : Formula α} {p : α} :
    IsSubformula B (.atom p) ↔ B = .atom p := by
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    exact .refl _

/-- Characterization of subformulas of `◦ A`. -/
@[simp, grind =] theorem isSubformula_cons_iff {B A : Formula α} :
    IsSubformula B (.cons A) ↔ B = .cons A ∨ IsSubformula B A := by
  constructor
  · intro h
    cases h with
    | refl => exact Or.inl rfl
    | cons h' => exact Or.inr h'
  · rintro (rfl | h)
    · exact .refl _
    · exact .cons h

/-- Characterization of subformulas of `• A`. -/
@[simp, grind =] theorem isSubformula_incon_iff {B A : Formula α} :
    IsSubformula B (.incon A) ↔ B = .incon A ∨ IsSubformula B A := by
  constructor
  · intro h
    cases h with
    | refl => exact Or.inl rfl
    | incon h' => exact Or.inr h'
  · rintro (rfl | h)
    · exact .refl _
    · exact .incon h

/-- Characterization of subformulas of `¬ A`. -/
@[simp, grind =] theorem isSubformula_neg_iff {B A : Formula α} :
    IsSubformula B (.neg A) ↔ B = .neg A ∨ IsSubformula B A := by
  constructor
  · intro h
    cases h with
    | refl => exact Or.inl rfl
    | neg h' => exact Or.inr h'
  · rintro (rfl | h)
    · exact .refl _
    · exact .neg h

/-- Characterization of subformulas of `A ∧ C`. -/
@[simp, grind =] theorem isSubformula_and_iff {B A C : Formula α} :
    IsSubformula B (.and A C) ↔ B = .and A C ∨ IsSubformula B A ∨ IsSubformula B C := by
  constructor
  · intro h
    cases h with
    | refl => exact Or.inl rfl
    | and_left h' => exact Or.inr (Or.inl h')
    | and_right h' => exact Or.inr (Or.inr h')
  · rintro (rfl | h | h)
    · exact .refl _
    · exact .and_left h
    · exact .and_right h

/-- Characterization of subformulas of `A ∨ C`. -/
@[simp, grind =] theorem isSubformula_or_iff {B A C : Formula α} :
    IsSubformula B (.or A C) ↔ B = .or A C ∨ IsSubformula B A ∨ IsSubformula B C := by
  constructor
  · intro h
    cases h with
    | refl => exact Or.inl rfl
    | or_left h' => exact Or.inr (Or.inl h')
    | or_right h' => exact Or.inr (Or.inr h')
  · rintro (rfl | h | h)
    · exact .refl _
    · exact .or_left h
    · exact .or_right h

/-- Proper (immediate) subformula relation: `B` is a subformula of `A` and `B ≠ A`. -/
def IsProperSubformula (B A : Formula α) : Prop :=
  IsSubformula B A ∧ B ≠ A

/-- Definitional expansion of `Formula.IsProperSubformula`. -/
lemma isProperSubformula_def (B A : Formula α) :
    IsProperSubformula B A = (IsSubformula B A ∧ B ≠ A) := rfl

/-- Characterization of `Formula.IsProperSubformula`. -/
@[simp, grind =] theorem isProperSubformula_iff {B A : Formula α} :
    IsProperSubformula B A ↔ IsSubformula B A ∧ B ≠ A := Iff.rfl

/-- Every proper subformula has strictly smaller complexity than the ambient formula. -/
theorem IsProperSubformula.complexity_lt {B A : Formula α} (h : IsProperSubformula B A) :
    B.complexity < A.complexity := by
  rcases h with ⟨hsub, hne⟩
  cases hsub with
  | refl => exact absurd rfl hne
  | cons h' => have := h'.complexity_le; simp only [complexity_cons]; omega
  | incon h' => have := h'.complexity_le; simp only [complexity_incon]; omega
  | neg h' => have := h'.complexity_le; simp only [complexity_neg]; omega
  | and_left h' => have := h'.complexity_le; simp only [complexity_and]; omega
  | and_right h' => have := h'.complexity_le; simp only [complexity_and]; omega
  | or_left h' => have := h'.complexity_le; simp only [complexity_or]; omega
  | or_right h' => have := h'.complexity_le; simp only [complexity_or]; omega

/-- Generalized subformula relation `IsGenSubformula B A` for $LET_F$. -/
inductive IsGenSubformula : Formula α → Formula α → Prop
  /-- Any proper (immediate) subformula is a generalized subformula. -/
  | of_proper {B A : Formula α} : IsProperSubformula B A → IsGenSubformula B A
  /-- `¬ A` is a generalized subformula of `¬ (A ∧ B)`. -/
  | neg_and_left (A B : Formula α) : IsGenSubformula (.neg A) (.neg (.and A B))
  /-- `¬ B` is a generalized subformula of `¬ (A ∧ B)`. -/
  | neg_and_right (A B : Formula α) : IsGenSubformula (.neg B) (.neg (.and A B))
  /-- `¬ A` is a generalized subformula of `¬ (A ∨ B)`. -/
  | neg_or_left (A B : Formula α) : IsGenSubformula (.neg A) (.neg (.or A B))
  /-- `¬ B` is a generalized subformula of `¬ (A ∨ B)`. -/
  | neg_or_right (A B : Formula α) : IsGenSubformula (.neg B) (.neg (.or A B))
  /-- `¬ A` is a generalized subformula of `◦ A`. -/
  | neg_of_cons (A : Formula α) : IsGenSubformula (.neg A) (.cons A)
  /-- `◦ A` is a generalized subformula of `• A`. -/
  | cons_of_incon (A : Formula α) : IsGenSubformula (.cons A) (.incon A)
  /-- Transitivity of generalized subformulas. -/
  | trans {C B A : Formula α} :
      IsGenSubformula C B → IsGenSubformula B A → IsGenSubformula C A

/-- `A` is a generalized subformula of `◦ A`. -/
theorem isGenSubformula_of_cons (A : Formula α) : IsGenSubformula A (.cons A) :=
  .of_proper ⟨.cons (.refl A), fun heq ↦ by
    have hcomp := congrArg complexity heq
    simp only [complexity_cons] at hcomp
    omega⟩

/-- `A` is a generalized subformula of `• A`. -/
theorem isGenSubformula_of_incon (A : Formula α) : IsGenSubformula A (.incon A) :=
  .of_proper ⟨.incon (.refl A), fun heq ↦ by
    have hcomp := congrArg complexity heq
    simp only [complexity_incon] at hcomp
    omega⟩

/-- `¬ A` is a generalized subformula of `• A`. -/
theorem neg_isGenSubformula_incon (A : Formula α) : IsGenSubformula (.neg A) (.incon A) :=
  .trans (.neg_of_cons A) (.cons_of_incon A)

/-- Every generalized subformula has strictly smaller complexity than the ambient formula. -/
theorem IsGenSubformula.complexity_lt {B A : Formula α} (h : IsGenSubformula B A) :
    B.complexity < A.complexity := by
  induction h with
  | of_proper h' => exact h'.complexity_lt
  | neg_and_left A B => simp only [complexity_neg, complexity_and]; omega
  | neg_and_right A B => simp only [complexity_neg, complexity_and]; omega
  | neg_or_left A B => simp only [complexity_neg, complexity_or]; omega
  | neg_or_right A B => simp only [complexity_neg, complexity_or]; omega
  | neg_of_cons A => simp only [complexity_neg, complexity_cons]; omega
  | cons_of_incon A => simp only [complexity_cons, complexity_incon]; omega
  | trans _ _ ih1 ih2 => exact Nat.lt_trans ih1 ih2

/-- A generalized subformula is always distinct from the ambient formula. -/
theorem IsGenSubformula.ne {B A : Formula α} (h : IsGenSubformula B A) : B ≠ A := by
  intro heq
  have hlt := h.complexity_lt
  rw [heq] at hlt
  exact Nat.lt_irrefl _ hlt

/-- Reflexive generalized subformula relation: `B = A` or `B` is a generalized subformula of `A`. -/
def IsReflGenSubformula (B A : Formula α) : Prop :=
  B = A ∨ IsGenSubformula B A

/-- Definitional expansion of `Formula.IsReflGenSubformula`. -/
lemma isReflGenSubformula_def (B A : Formula α) :
    IsReflGenSubformula B A = (B = A ∨ IsGenSubformula B A) := rfl

/-- Characterization of `Formula.IsReflGenSubformula`. -/
@[simp, grind =] theorem isReflGenSubformula_iff {B A : Formula α} :
    IsReflGenSubformula B A ↔ B = A ∨ IsGenSubformula B A := Iff.rfl

/-- Reflexivity of `Formula.IsReflGenSubformula`. -/
theorem IsReflGenSubformula.refl (A : Formula α) : IsReflGenSubformula A A := Or.inl rfl

/-- Any generalized subformula is a reflexive generalized subformula. -/
theorem IsReflGenSubformula.of_isGenSubformula {B A : Formula α} (h : IsGenSubformula B A) :
    IsReflGenSubformula B A := Or.inr h

/-- Transitivity of `Formula.IsReflGenSubformula`. -/
theorem IsReflGenSubformula.trans {C B A : Formula α} (hCB : IsReflGenSubformula C B)
    (hBA : IsReflGenSubformula B A) : IsReflGenSubformula C A := by
  rcases hCB with rfl | hCB'
  · exact hBA
  · rcases hBA with rfl | hBA'
    · exact Or.inr hCB'
    · exact Or.inr (.trans hCB' hBA')

/-- Every reflexive generalized subformula has complexity at most that of `A`. -/
theorem IsReflGenSubformula.complexity_le {B A : Formula α} (h : IsReflGenSubformula B A) :
    B.complexity ≤ A.complexity := by
  rcases h with rfl | h'
  · exact le_rfl
  · exact Nat.le_of_lt h'.complexity_lt

/-- Immediate generalized subformula children of a formula `F`. -/
def genChildren : Formula α → List (Formula α)
  | .atom _ => []
  | .cons A => [A, .neg A]
  | .incon A => [A, .cons A]
  | .and A B => [A, B]
  | .or A B => [A, B]
  | .neg (.and A B) => [.and A B, .neg A, .neg B]
  | .neg (.or A B) => [.or A B, .neg A, .neg B]
  | .neg A => [A]

/-- Definitional expansion of `Formula.genChildren`. -/
lemma genChildren_def (F : Formula α) :
    F.genChildren = match F with
      | .atom _ => []
      | .cons A => [A, .neg A]
      | .incon A => [A, .cons A]
      | .and A B => [A, B]
      | .or A B => [A, B]
      | .neg (.and A B) => [.and A B, .neg A, .neg B]
      | .neg (.or A B) => [.or A B, .neg A, .neg B]
      | .neg A => [A] := by
  cases F with
  | atom _ | cons _ | incon _ | and _ _ | or _ _ => rfl
  | neg A => cases A <;> rfl

/-- Every immediate generalized child has strictly smaller complexity than `F`. -/
theorem complexity_lt_of_mem_genChildren {F X : Formula α} (h : X ∈ F.genChildren) :
    X.complexity < F.complexity := by
  cases F with
  | atom _ => simp [genChildren_def] at h
  | cons A =>
      simp only [genChildren_def, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> simp
  | incon A =>
      simp only [genChildren_def, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> simp
  | and A B =>
      simp only [genChildren_def, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> simp <;> omega
  | or A B =>
      simp only [genChildren_def, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> simp <;> omega
  | neg A =>
      cases A with
      | and B C | or B C =>
          simp only [genChildren_def, List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl | rfl <;> simp <;> omega
      | atom _ | cons _ | incon _ | neg _ =>
          simp only [genChildren_def, List.mem_singleton] at h
          subst h; simp

/-- Every immediate generalized child is a generalized subformula of `F`. -/
theorem isGenSubformula_of_mem_genChildren {F X : Formula α} (h : X ∈ F.genChildren) :
    IsGenSubformula X F := by
  have hlt := complexity_lt_of_mem_genChildren h
  have hne : X ≠ F := fun heq ↦ by rw [heq] at hlt; exact Nat.lt_irrefl _ hlt
  cases F with
  | atom _ => simp [genChildren_def] at h
  | cons A =>
      simp only [genChildren_def, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact isGenSubformula_of_cons X
      · exact .neg_of_cons A
  | incon A =>
      simp only [genChildren_def, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact isGenSubformula_of_incon X
      · exact .cons_of_incon A
  | and A B =>
      simp only [genChildren_def, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact .of_proper ⟨.and_left (.refl _), hne⟩
      · exact .of_proper ⟨.and_right (.refl _), hne⟩
  | or A B =>
      simp only [genChildren_def, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact .of_proper ⟨.or_left (.refl _), hne⟩
      · exact .of_proper ⟨.or_right (.refl _), hne⟩
  | neg A =>
      cases A with
      | and B C =>
          simp only [genChildren_def, List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl | rfl
          · exact .of_proper ⟨.neg (.refl _), hne⟩
          · exact .neg_and_left B C
          · exact .neg_and_right B C
      | or B C =>
          simp only [genChildren_def, List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl | rfl
          · exact .of_proper ⟨.neg (.refl _), hne⟩
          · exact .neg_or_left B C
          · exact .neg_or_right B C
      | atom _ | cons _ | incon _ | neg _ =>
          simp only [genChildren_def, List.mem_singleton] at h
          subst h; exact .of_proper ⟨.neg (.refl _), hne⟩

/-- List enumerating all reflexive generalized subformulas of `F`. -/
def genSubfList (F : Formula α) : List (Formula α) :=
  F :: F.genChildren.attach.flatMap fun ⟨X, hX⟩ ↦
    have : X.complexity < F.complexity := complexity_lt_of_mem_genChildren hX
    genSubfList X
termination_by F.complexity

private theorem list_flatMap_attach {β γ : Type u} (l : List β) (f : β → List γ) :
    (l.attach.flatMap fun x ↦ f x.1) = l.flatMap f := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.attach_cons, List.flatMap_cons, List.flatMap_map, ih]

/-- Recursive equation for `Formula.genSubfList`. -/
lemma genSubfList_def (F : Formula α) :
    F.genSubfList = F :: F.genChildren.flatMap genSubfList := by
  rw [genSubfList]; congr 1; exact list_flatMap_attach F.genChildren genSubfList

private theorem mem_genSubfList_unfold {F B : Formula α} :
    B ∈ F.genSubfList ↔ B = F ∨ ∃ X ∈ F.genChildren, B ∈ X.genSubfList := by
  rw [genSubfList_def, List.mem_cons, List.mem_flatMap]

private theorem self_mem_genSubfList (F : Formula α) : F ∈ F.genSubfList :=
  mem_genSubfList_unfold.mpr (Or.inl rfl)

private theorem mem_genSubfList_of_child {F X B : Formula α} (hX : X ∈ F.genChildren)
    (hB : B ∈ X.genSubfList) : B ∈ F.genSubfList :=
  mem_genSubfList_unfold.mpr (Or.inr ⟨X, hX, hB⟩)

private theorem mem_genSubfList_of_isSubformula :
    ∀ {B A : Formula α}, IsSubformula B A → B ∈ A.genSubfList
  | _, _, .refl _ => self_mem_genSubfList _
  | _, _, .cons h =>
      mem_genSubfList_of_child (by simp [genChildren_def]) (mem_genSubfList_of_isSubformula h)
  | _, _, .incon h =>
      mem_genSubfList_of_child (by simp [genChildren_def]) (mem_genSubfList_of_isSubformula h)
  | _, .neg A', .neg h =>
      mem_genSubfList_of_child (by cases A' <;> simp [genChildren_def])
        (mem_genSubfList_of_isSubformula h)
  | _, _, .and_left h =>
      mem_genSubfList_of_child (by simp [genChildren_def]) (mem_genSubfList_of_isSubformula h)
  | _, _, .and_right h =>
      mem_genSubfList_of_child (by simp [genChildren_def]) (mem_genSubfList_of_isSubformula h)
  | _, _, .or_left h =>
      mem_genSubfList_of_child (by simp [genChildren_def]) (mem_genSubfList_of_isSubformula h)
  | _, _, .or_right h =>
      mem_genSubfList_of_child (by simp [genChildren_def]) (mem_genSubfList_of_isSubformula h)

private theorem mem_genSubfList_trans_aux (n : ℕ) :
    ∀ (A : Formula α), A.complexity ≤ n →
      ∀ {B C : Formula α}, C ∈ B.genSubfList → B ∈ A.genSubfList → C ∈ A.genSubfList := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro A hcomp B C hCB hBA
      rcases mem_genSubfList_unfold.mp hBA with rfl | ⟨X, hXA, hBX⟩
      · exact hCB
      · have hlt := complexity_lt_of_mem_genChildren hXA
        exact mem_genSubfList_of_child hXA (ih X.complexity (by omega) X le_rfl hCB hBX)

private theorem isReflGenSubformula_of_mem_genSubfList_aux (n : ℕ) :
    ∀ (A : Formula α), A.complexity ≤ n →
      ∀ {B : Formula α}, B ∈ A.genSubfList → IsReflGenSubformula B A := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro A hcomp B hB
      rcases mem_genSubfList_unfold.mp hB with rfl | ⟨X, hXA, hBX⟩
      · exact Or.inl rfl
      · have hlt := complexity_lt_of_mem_genChildren hXA
        exact IsReflGenSubformula.trans (ih X.complexity (by omega) X le_rfl hBX)
          (Or.inr (isGenSubformula_of_mem_genChildren hXA))

/-- Exact characterization of `Formula.genSubfList`: `B ∈ A.genSubfList` if and only if `B` is
`A` or a generalized subformula of `A`. -/
@[simp, grind =] theorem mem_genSubfList_iff {B A : Formula α} :
    B ∈ A.genSubfList ↔ IsReflGenSubformula B A := by
  constructor
  · exact fun h ↦ isReflGenSubformula_of_mem_genSubfList_aux _ _ le_rfl h
  · rintro (rfl | h)
    · exact self_mem_genSubfList _
    · induction h with
      | of_proper h' => exact mem_genSubfList_of_isSubformula h'.1
      | neg_and_left X Y =>
          exact mem_genSubfList_of_child (by simp [genChildren_def]) (self_mem_genSubfList _)
      | neg_and_right X Y =>
          exact mem_genSubfList_of_child (by simp [genChildren_def]) (self_mem_genSubfList _)
      | neg_or_left X Y =>
          exact mem_genSubfList_of_child (by simp [genChildren_def]) (self_mem_genSubfList _)
      | neg_or_right X Y =>
          exact mem_genSubfList_of_child (by simp [genChildren_def]) (self_mem_genSubfList _)
      | neg_of_cons X =>
          exact mem_genSubfList_of_child (by simp [genChildren_def]) (self_mem_genSubfList _)
      | cons_of_incon X =>
          exact mem_genSubfList_of_child (by simp [genChildren_def]) (self_mem_genSubfList _)
      | trans _ _ ihCB ihBA =>
          exact mem_genSubfList_trans_aux _ _ le_rfl ihCB ihBA

/-- Finite set of all reflexive generalized subformulas of `F`. -/
def genSubformulas [DecidableEq α] (F : Formula α) : Finset (Formula α) :=
  F.genSubfList.toFinset

/-- Definitional expansion of `Formula.genSubformulas`. -/
lemma genSubformulas_def [DecidableEq α] (F : Formula α) :
    F.genSubformulas = F.genSubfList.toFinset := rfl

/-- Exact characterization of `Formula.genSubformulas`: `B ∈ A.genSubformulas` if and only if
`B` is `A` or a generalized subformula of `A`. -/
@[simp, grind =] theorem mem_genSubformulas_iff [DecidableEq α] {B A : Formula α} :
    B ∈ A.genSubformulas ↔ IsReflGenSubformula B A := by
  rw [genSubformulas_def, List.mem_toFinset, mem_genSubfList_iff]

/-- Characterization of generalized subformulas via `Finset.erase`. -/
theorem isGenSubformula_iff_mem_erase_genSubformulas [DecidableEq α] {B A : Formula α} :
    IsGenSubformula B A ↔ B ∈ A.genSubformulas.erase A := by
  rw [Finset.mem_erase, mem_genSubformulas_iff, isReflGenSubformula_iff]
  constructor
  · intro h
    exact ⟨h.ne, Or.inr h⟩
  · rintro ⟨hne, rfl | h⟩
    · exact absurd rfl hne
    · exact h

/-- Every formula has only finitely many reflexive generalized subformulas. -/
theorem finite_isReflGenSubformula (A : Formula α) :
    {B : Formula α | IsReflGenSubformula B A}.Finite := by
  refine A.genSubfList.finite_toSet.subset fun B hB ↦ ?_
  rw [Set.mem_ofPred_eq] at hB ⊢
  exact mem_genSubfList_iff.mpr hB

/-- Every formula has only finitely many generalized subformulas. -/
theorem finite_isGenSubformula (A : Formula α) :
    {B : Formula α | IsGenSubformula B A}.Finite :=
  (finite_isReflGenSubformula A).subset fun _ h ↦ Or.inr h

end Formula

variable {α : Type u}

private theorem isGenSubformula_of_sub_lt {B A : Formula α} (hsub : Formula.IsSubformula B A)
    (hlt : B.complexity < A.complexity) : Formula.IsGenSubformula B A :=
  .of_proper ⟨hsub, fun heq ↦ by rw [heq] at hlt; exact Nat.lt_irrefl _ hlt⟩

/-- Every conclusion of a linear tableau rule has a formula that is a generalized subformula of
the premise's formula. -/
theorem LinearRule.isGenSubformula_of_mem_conclusions (r : LinearRule α) {x : SignedFormula α}
    (hx : x ∈ r.conclusions) :
    x.formula.IsGenSubformula r.premise.formula := by
  cases r with
  | rule1 A B =>
      simp only [LinearRule.conclusions_rule1, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact isGenSubformula_of_sub_lt (.and_left (.refl A)) (by simp; omega)
      · exact isGenSubformula_of_sub_lt (.and_right (.refl B)) (by simp; omega)
  | rule4 A B =>
      simp only [LinearRule.conclusions_rule4, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact .neg_and_left A B
      · exact .neg_and_right A B
  | rule6 A B =>
      simp only [LinearRule.conclusions_rule6, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact isGenSubformula_of_sub_lt (.or_left (.refl A)) (by simp; omega)
      · exact isGenSubformula_of_sub_lt (.or_right (.refl B)) (by simp; omega)
  | rule7 A B =>
      simp only [LinearRule.conclusions_rule7, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact .neg_or_left A B
      · exact .neg_or_right A B
  | rule9 A =>
      simp only [LinearRule.conclusions_rule9, List.mem_singleton] at hx
      subst hx; exact isGenSubformula_of_sub_lt (.neg (.neg (.refl A))) (by simp; omega)
  | rule10 A =>
      simp only [LinearRule.conclusions_rule10, List.mem_singleton] at hx
      subst hx; exact isGenSubformula_of_sub_lt (.neg (.neg (.refl A))) (by simp; omega)
  | rule12 A =>
      simp only [LinearRule.conclusions_rule12, List.mem_singleton] at hx
      subst hx; exact .cons_of_incon A
  | rule13 A =>
      simp only [LinearRule.conclusions_rule13, List.mem_singleton] at hx
      subst hx; exact .cons_of_incon A

/-- Every left conclusion of a branching tableau rule has a formula that is a generalized
subformula of the premise's formula. -/
theorem BranchRule.isGenSubformula_of_mem_leftConclusions (r : BranchRule α)
    {x : SignedFormula α} (hx : x ∈ r.leftConclusions) :
    x.formula.IsGenSubformula r.premise.formula := by
  cases r with
  | rule2 A B =>
      simp only [BranchRule.leftConclusions_rule2, List.mem_singleton] at hx
      subst hx; exact isGenSubformula_of_sub_lt (.and_left (.refl A)) (by simp; omega)
  | rule3 A B =>
      simp only [BranchRule.leftConclusions_rule3, List.mem_singleton] at hx
      subst hx; exact .neg_and_left A B
  | rule5 A B =>
      simp only [BranchRule.leftConclusions_rule5, List.mem_singleton] at hx
      subst hx; exact isGenSubformula_of_sub_lt (.or_left (.refl A)) (by simp; omega)
  | rule8 A B =>
      simp only [BranchRule.leftConclusions_rule8, List.mem_singleton] at hx
      subst hx; exact .neg_or_left A B
  | rule11 A =>
      simp only [BranchRule.leftConclusions_rule11, List.mem_cons, List.not_mem_nil,
        or_false] at hx
      rcases hx with rfl | rfl
      · exact Formula.isGenSubformula_of_cons A
      · exact .neg_of_cons A

/-- Every right conclusion of a branching tableau rule has a formula that is a generalized
subformula of the premise's formula. -/
theorem BranchRule.isGenSubformula_of_mem_rightConclusions (r : BranchRule α)
    {x : SignedFormula α} (hx : x ∈ r.rightConclusions) :
    x.formula.IsGenSubformula r.premise.formula := by
  cases r with
  | rule2 A B =>
      simp only [BranchRule.rightConclusions_rule2, List.mem_singleton] at hx
      subst hx; exact isGenSubformula_of_sub_lt (.and_right (.refl B)) (by simp; omega)
  | rule3 A B =>
      simp only [BranchRule.rightConclusions_rule3, List.mem_singleton] at hx
      subst hx; exact .neg_and_right A B
  | rule5 A B =>
      simp only [BranchRule.rightConclusions_rule5, List.mem_singleton] at hx
      subst hx; exact isGenSubformula_of_sub_lt (.or_right (.refl B)) (by simp; omega)
  | rule8 A B =>
      simp only [BranchRule.rightConclusions_rule8, List.mem_singleton] at hx
      subst hx; exact .neg_or_right A B
  | rule11 A =>
      simp only [BranchRule.rightConclusions_rule11, List.mem_cons, List.not_mem_nil,
        or_false] at hx
      rcases hx with rfl | rfl
      · exact Formula.isGenSubformula_of_cons A
      · exact .neg_of_cons A

/-- Closure of a set `b` of signed formulas under signed reflexive generalized subformulas. -/
def signedGenClosure (b : Set (SignedFormula α)) : Set (SignedFormula α) :=
  {x : SignedFormula α | ∃ y ∈ b, x.formula.IsReflGenSubformula y.formula}

/-- Definitional expansion of `signedGenClosure`. -/
lemma signedGenClosure_def (b : Set (SignedFormula α)) :
    signedGenClosure b =
      {x : SignedFormula α | ∃ y ∈ b, x.formula.IsReflGenSubformula y.formula} := rfl

/-- Characterization of membership in `signedGenClosure b`. -/
@[simp, grind =] theorem mem_signedGenClosure_iff {b : Set (SignedFormula α)}
    {x : SignedFormula α} :
    x ∈ signedGenClosure b ↔ ∃ y ∈ b, x.formula.IsReflGenSubformula y.formula := Iff.rfl

/-- Every set of signed formulas is contained in its generalized subformula closure. -/
theorem subset_signedGenClosure (b : Set (SignedFormula α)) : b ⊆ signedGenClosure b :=
  fun x hx ↦ ⟨x, hx, Formula.IsReflGenSubformula.refl _⟩

/-- Monotonicity of `signedGenClosure` under set inclusion. -/
theorem signedGenClosure_mono {b b' : Set (SignedFormula α)} (hsub : b ⊆ b') :
    signedGenClosure b ⊆ signedGenClosure b' := by
  rintro x ⟨y, hy, hxy⟩
  exact ⟨y, hsub hy, hxy⟩

/-- Finite signed generalized subformula closure of a finite set `Δ : Finset (SignedFormula α)`. -/
def signedGenFinset [DecidableEq α] (Δ : Finset (SignedFormula α)) :
    Finset (SignedFormula α) :=
  (Δ.biUnion fun y ↦ y.formula.genSubformulas).biUnion fun F ↦ {.one F, .zero F}

/-- Definitional expansion of `signedGenFinset`. -/
lemma signedGenFinset_def [DecidableEq α] (Δ : Finset (SignedFormula α)) :
    signedGenFinset Δ =
      (Δ.biUnion fun y ↦ y.formula.genSubformulas).biUnion fun F ↦ {.one F, .zero F} := rfl

/-- Characterization of membership in `signedGenFinset`. -/
@[simp, grind =] theorem mem_signedGenFinset_iff [DecidableEq α]
    {Δ : Finset (SignedFormula α)} {x : SignedFormula α} :
    x ∈ signedGenFinset Δ ↔ x ∈ signedGenClosure (Δ : Set (SignedFormula α)) := by
  simp only [signedGenFinset_def, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton,
    Formula.mem_genSubformulas_iff, mem_signedGenClosure_iff, Finset.mem_coe]
  constructor
  · rintro ⟨F, ⟨y, hy, hFy⟩, rfl | rfl⟩
    · exact ⟨y, hy, hFy⟩
    · exact ⟨y, hy, hFy⟩
  · rintro ⟨y, hy, hxy⟩
    refine ⟨x.formula, ⟨y, hy, hxy⟩, ?_⟩
    cases x <;> simp

/-- The generalized subformula closure of a finite set of signed formulas is finite. -/
theorem signedGenClosure_finite {b : Set (SignedFormula α)} (hb : b.Finite) :
    (signedGenClosure b).Finite := by
  classical
  obtain ⟨Δ, rfl⟩ := hb.exists_finset_coe
  refine (signedGenFinset Δ).finite_toSet.subset fun x hx ↦ ?_
  exact Finset.mem_coe.mpr (mem_signedGenFinset_iff.mpr hx)

/-- Applying a linear rule to a branch inside `signedGenClosure b₀` stays in
`signedGenClosure b₀`. -/
theorem addSigned_linear_subset_signedGenClosure {b₀ b : Set (SignedFormula α)}
    (hsub : b ⊆ signedGenClosure b₀) {r : LinearRule α} (hprem : r.premise ∈ b) :
    addSigned b r.conclusions ⊆ signedGenClosure b₀ := by
  intro x hx
  rcases hx with hb | hcon
  · exact hsub hb
  · obtain ⟨y, hy, hpy⟩ := hsub hprem
    exact ⟨y, hy, (Formula.IsReflGenSubformula.of_isGenSubformula
      (r.isGenSubformula_of_mem_conclusions hcon)).trans hpy⟩

/-- Applying the left branch of a branching rule inside `signedGenClosure b₀` stays in
`signedGenClosure b₀`. -/
theorem addSigned_branch_left_subset_signedGenClosure {b₀ b : Set (SignedFormula α)}
    (hsub : b ⊆ signedGenClosure b₀) {r : BranchRule α} (hprem : r.premise ∈ b) :
    addSigned b r.leftConclusions ⊆ signedGenClosure b₀ := by
  intro x hx
  rcases hx with hb | hcon
  · exact hsub hb
  · obtain ⟨y, hy, hpy⟩ := hsub hprem
    exact ⟨y, hy, (Formula.IsReflGenSubformula.of_isGenSubformula
      (r.isGenSubformula_of_mem_leftConclusions hcon)).trans hpy⟩

/-- Applying the right branch of a branching rule inside `signedGenClosure b₀` stays in
`signedGenClosure b₀`. -/
theorem addSigned_branch_right_subset_signedGenClosure {b₀ b : Set (SignedFormula α)}
    (hsub : b ⊆ signedGenClosure b₀) {r : BranchRule α} (hprem : r.premise ∈ b) :
    addSigned b r.rightConclusions ⊆ signedGenClosure b₀ := by
  intro x hx
  rcases hx with hb | hcon
  · exact hsub hb
  · obtain ⟨y, hy, hpy⟩ := hsub hprem
    exact ⟨y, hy, (Formula.IsReflGenSubformula.of_isGenSubformula
      (r.isGenSubformula_of_mem_rightConclusions hcon)).trans hpy⟩

private theorem tableau_mem_branches_subset_signedGenClosure {b₀ b : Set (SignedFormula α)}
    (hsub : b ⊆ signedGenClosure b₀) :
    ∀ {T : Tableau b} {b' : Set (SignedFormula α)}, b' ∈ T.branches → b' ⊆ signedGenClosure b₀
  | .leaf _, _, hb' => by
      simp only [Tableau.branches_leaf, List.mem_singleton] at hb'
      exact hb' ▸ hsub
  | .linear _ hprem _ next, _, hb' =>
      tableau_mem_branches_subset_signedGenClosure
        (addSigned_linear_subset_signedGenClosure hsub hprem) hb'
  | .branch _ hprem _ _ left right, _, hb' => by
      simp only [Tableau.branches_branch, List.mem_append] at hb'
      rcases hb' with hl | hr
      · exact tableau_mem_branches_subset_signedGenClosure
          (addSigned_branch_left_subset_signedGenClosure hsub hprem) hl
      · exact tableau_mem_branches_subset_signedGenClosure
          (addSigned_branch_right_subset_signedGenClosure hsub hprem) hr

/-- Every leaf branch of any tableau `T : Tableau b` is contained in `signedGenClosure b`. -/
theorem Tableau.subset_signedGenClosure_of_mem_branches {b : Set (SignedFormula α)}
    {T : Tableau b} {b' : Set (SignedFormula α)} (hb' : b' ∈ T.branches) :
    b' ⊆ signedGenClosure b :=
  tableau_mem_branches_subset_signedGenClosure (subset_signedGenClosure b) hb'

end GeneralizedSubformulas

section Termination

variable {α : Type u}

/-- Single non-redundant expansion step from a branch `b₁` to a child branch `b₂`. -/
def BranchStep (b₁ b₂ : Set (SignedFormula α)) : Prop :=
  (∃ r : LinearRule α, LinearApplicable r b₁ ∧ b₂ = addSigned b₁ r.conclusions) ∨
    (∃ r : BranchRule α, BranchApplicable r b₁ ∧
      (b₂ = addSigned b₁ r.leftConclusions ∨ b₂ = addSigned b₁ r.rightConclusions))

/-- Definitional expansion of `BranchStep`. -/
lemma branchStep_def (b₁ b₂ : Set (SignedFormula α)) :
    BranchStep b₁ b₂ =
      ((∃ r : LinearRule α, LinearApplicable r b₁ ∧ b₂ = addSigned b₁ r.conclusions) ∨
        (∃ r : BranchRule α, BranchApplicable r b₁ ∧
          (b₂ = addSigned b₁ r.leftConclusions ∨ b₂ = addSigned b₁ r.rightConclusions))) := rfl

/-- Characterization of `BranchStep`. -/
@[simp, grind =] theorem branchStep_iff {b₁ b₂ : Set (SignedFormula α)} :
    BranchStep b₁ b₂ ↔
      (∃ r : LinearRule α, LinearApplicable r b₁ ∧ b₂ = addSigned b₁ r.conclusions) ∨
        (∃ r : BranchRule α, BranchApplicable r b₁ ∧
          (b₂ = addSigned b₁ r.leftConclusions ∨ b₂ = addSigned b₁ r.rightConclusions)) :=
  Iff.rfl

/-- Every non-redundant branch step strictly enlarges the branch. -/
theorem BranchStep.ssubset {b₁ b₂ : Set (SignedFormula α)} (h : BranchStep b₁ b₂) : b₁ ⊂ b₂ := by
  rcases h with ⟨r, happ, rfl⟩ | ⟨r, happ, rfl | rfl⟩
  · refine ⟨subset_addSigned b₁ r.conclusions, fun hsub ↦ ?_⟩
    obtain ⟨x, hxcon, hxnot⟩ := happ.2.2
    exact hxnot (hsub (Or.inr hxcon))
  · refine ⟨subset_addSigned b₁ r.leftConclusions, fun hsub ↦ ?_⟩
    obtain ⟨x, hxcon, hxnot⟩ := happ.2.2.1
    exact hxnot (hsub (Or.inr hxcon))
  · refine ⟨subset_addSigned b₁ r.rightConclusions, fun hsub ↦ ?_⟩
    obtain ⟨x, hxcon, hxnot⟩ := happ.2.2.2
    exact hxnot (hsub (Or.inr hxcon))

/-- Branch steps preserve containment in `signedGenClosure b₀`. -/
theorem BranchStep.subset_signedGenClosure {b₀ b₁ b₂ : Set (SignedFormula α)}
    (hsub : b₁ ⊆ signedGenClosure b₀) (h : BranchStep b₁ b₂) :
    b₂ ⊆ signedGenClosure b₀ := by
  rcases h with ⟨r, happ, rfl⟩ | ⟨r, happ, rfl | rfl⟩
  · exact addSigned_linear_subset_signedGenClosure hsub happ.2.1
  · exact addSigned_branch_left_subset_signedGenClosure hsub happ.2.1
  · exact addSigned_branch_right_subset_signedGenClosure hsub happ.2.1

private theorem card_filter_lt_of_ssubset {U : Finset (SignedFormula α)}
    {b₁ b₂ : Set (SignedFormula α)} [DecidablePred (· ∉ b₁)] [DecidablePred (· ∉ b₂)]
    (hsub : b₁ ⊆ b₂) (hb₂U : b₂ ⊆ (U : Set (SignedFormula α)))
    {x : SignedFormula α} (hxb₂ : x ∈ b₂) (hxb₁ : x ∉ b₁) :
    (U.filter (· ∉ b₂)).card < (U.filter (· ∉ b₁)).card := by
  refine Finset.card_lt_card (Finset.ssubset_def.mpr ⟨?_, fun hsub' ↦ ?_⟩)
  · intro y hy
    simp only [Finset.mem_filter] at hy ⊢
    exact ⟨hy.1, fun hyb₁ ↦ hy.2 (hsub hyb₁)⟩
  · have hmem : x ∈ U.filter (· ∉ b₁) := by
      simp only [Finset.mem_filter]
      exact ⟨Finset.mem_coe.mp (hb₂U hxb₂), hxb₁⟩
    have hnot : x ∈ U.filter (· ∉ b₂) := hsub' hmem
    simp only [Finset.mem_filter] at hnot
    exact hnot.2 hxb₂

/-- Well-foundedness of non-redundant tableau expansion steps on any finite initial branch `b₀`:
no infinite sequence of rule applications can start from a finite branch. -/
theorem wellFounded_revBranchStep_of_finite {b₀ : Set (SignedFormula α)} (hb₀ : b₀.Finite) :
    WellFounded (fun x y : {b : Set (SignedFormula α) // b ⊆ signedGenClosure b₀} ↦
      BranchStep y.1 x.1) := by
  classical
  let U : Finset (SignedFormula α) := Set.Finite.toFinset (signedGenClosure_finite hb₀)
  refine Subrelation.wf (r := InvImage (· < ·)
    (fun b : {b : Set (SignedFormula α) // b ⊆ signedGenClosure b₀} ↦
      (U.filter (· ∉ b.1)).card)) ?_ (InvImage.wf _ Nat.lt_wfRel.wf)
  intro x y hstep
  obtain ⟨hsub, _⟩ := hstep.ssubset
  have hxU : x.1 ⊆ (U : Set (SignedFormula α)) := fun w hw ↦
    Finset.mem_coe.mpr ((signedGenClosure_finite hb₀).mem_toFinset.mpr (x.2 hw))
  rcases hstep with ⟨r, happ, hEq⟩ | ⟨r, happ, hEq | hEq⟩
  · obtain ⟨z, hzcon, hznot⟩ := happ.2.2
    exact card_filter_lt_of_ssubset hsub hxU (hEq ▸ Or.inr hzcon) hznot
  · obtain ⟨z, hzcon, hznot⟩ := happ.2.2.1
    exact card_filter_lt_of_ssubset hsub hxU (hEq ▸ Or.inr hzcon) hznot
  · obtain ⟨z, hzcon, hznot⟩ := happ.2.2.2
    exact card_filter_lt_of_ssubset hsub hxU (hEq ▸ Or.inr hzcon) hznot

private theorem tableau_depth_le_card_filter {b₀ : Set (SignedFormula α)}
    (U : Finset (SignedFormula α)) (hU : signedGenClosure b₀ ⊆ (U : Set (SignedFormula α))) :
    ∀ {b : Set (SignedFormula α)} (T : Tableau b), b ⊆ signedGenClosure b₀ →
      ∀ [DecidablePred (· ∉ b)], T.depth ≤ (U.filter (· ∉ b)).card := by
  intro b T
  induction T with
  | leaf _ => intro _ _; exact Nat.zero_le _
  | @linear b r hprem hnew next ih =>
      intro hsub decB
      have hnextSub := addSigned_linear_subset_signedGenClosure hsub hprem
      obtain ⟨x, hxcon, hxnot⟩ := hnew
      let decNext : DecidablePred (· ∉ addSigned b r.conclusions) := Classical.decPred _
      have hlt : (@Finset.filter _ (· ∉ addSigned b r.conclusions) decNext U).card <
          (U.filter (· ∉ b)).card :=
        card_filter_lt_of_ssubset (subset_addSigned b r.conclusions) (hnextSub.trans hU)
          (Or.inr hxcon) hxnot
      have ih' := @ih hnextSub decNext
      simp only [Tableau.depth_linear]; omega
  | @branch b r hprem hleft hright left right ihl ihr =>
      intro hsub decB
      have hlSub := addSigned_branch_left_subset_signedGenClosure hsub hprem
      have hrSub := addSigned_branch_right_subset_signedGenClosure hsub hprem
      obtain ⟨xl, hxlcon, hxlnot⟩ := hleft
      obtain ⟨xr, hxrcon, hxrnot⟩ := hright
      let decL : DecidablePred (· ∉ addSigned b r.leftConclusions) := Classical.decPred _
      let decR : DecidablePred (· ∉ addSigned b r.rightConclusions) := Classical.decPred _
      have hltl : (@Finset.filter _ (· ∉ addSigned b r.leftConclusions) decL U).card <
          (U.filter (· ∉ b)).card :=
        card_filter_lt_of_ssubset (subset_addSigned b r.leftConclusions) (hlSub.trans hU)
          (Or.inr hxlcon) hxlnot
      have hltr : (@Finset.filter _ (· ∉ addSigned b r.rightConclusions) decR U).card <
          (U.filter (· ∉ b)).card :=
        card_filter_lt_of_ssubset (subset_addSigned b r.rightConclusions) (hrSub.trans hU)
          (Or.inr hxrcon) hxrnot
      have ihl' := @ihl hlSub decL
      have ihr' := @ihr hrSub decR
      simp only [Tableau.depth_branch]; omega

/-- Uniform upper bound on the depth of any tableau `T : Tableau b` over a finite root branch
`b`. -/
theorem Tableau.depth_le_of_finite {b : Set (SignedFormula α)} (hb : b.Finite) (T : Tableau b) :
    T.depth ≤ (Set.Finite.toFinset (signedGenClosure_finite hb)).card := by
  classical
  let U : Finset (SignedFormula α) := Set.Finite.toFinset (signedGenClosure_finite hb)
  have hU : signedGenClosure b ⊆ (U : Set (SignedFormula α)) := fun x hx ↦
    Finset.mem_coe.mpr ((signedGenClosure_finite hb).mem_toFinset.mpr hx)
  exact (tableau_depth_le_card_filter U hU T (subset_signedGenClosure b)).trans
    (Finset.card_filter_le _ _)

/-- Uniform upper bound on the depth of any tableau for `initialSet Γ A` when `Γ` is finite. -/
theorem Tableau.depth_le_initialSet {Γ : Set (Formula α)} (hΓ : Γ.Finite) (A : Formula α)
    (T : Tableau (initialSet Γ A)) :
    T.depth ≤ (Set.Finite.toFinset (signedGenClosure_finite (initialSet_finite hΓ A))).card :=
  T.depth_le_of_finite (initialSet_finite hΓ A)

/-- Extension relation `Tableau.Extends T T'` meaning `T'` is obtained from `T` by expanding zero
or more leaf branches. -/
inductive Tableau.Extends : ∀ {b : Set (SignedFormula α)}, Tableau b → Tableau b → Prop
  /-- Any tableau extends a leaf at the same root branch. -/
  | leaf {b : Set (SignedFormula α)} (T' : Tableau b) : Tableau.Extends (.leaf b) T'
  /-- Congruence under a linear rule step. -/
  | linear {b : Set (SignedFormula α)} (r : LinearRule α)
      (hprem : r.premise ∈ b) (hnew : ∃ x ∈ r.conclusions, x ∉ b)
      {next next' : Tableau (addSigned b r.conclusions)} :
      Tableau.Extends next next' →
      Tableau.Extends (.linear r hprem hnew next) (.linear r hprem hnew next')
  /-- Congruence under a branching rule step. -/
  | branch {b : Set (SignedFormula α)} (r : BranchRule α)
      (hprem : r.premise ∈ b)
      (hleft : ∃ x ∈ r.leftConclusions, x ∉ b)
      (hright : ∃ x ∈ r.rightConclusions, x ∉ b)
      {left left' : Tableau (addSigned b r.leftConclusions)}
      {right right' : Tableau (addSigned b r.rightConclusions)} :
      Tableau.Extends left left' → Tableau.Extends right right' →
      Tableau.Extends (.branch r hprem hleft hright left right)
        (.branch r hprem hleft hright left' right')

/-- Reflexivity of `Tableau.Extends`. -/
theorem Tableau.Extends.refl :
    ∀ {b : Set (SignedFormula α)} (T : Tableau b), Tableau.Extends T T
  | _, .leaf _ => .leaf _
  | _, .linear r hprem hnew next => .linear r hprem hnew (refl next)
  | _, .branch r hprem hleft hright left right =>
      .branch r hprem hleft hright (refl left) (refl right)

/-- Extending a closed tableau preserves closure. -/
theorem Tableau.Extends.isClosed {b : Set (SignedFormula α)} {T T' : Tableau b}
    (h : Tableau.Extends T T') (hT : T.IsClosed) : T'.IsClosed := by
  induction h with
  | leaf T' =>
      exact (Tableau.isClosed_iff_forall_mem_branches T').mpr fun _ hb' ↦
        hT.mono (Tableau.subset_of_mem_branches hb')
  | linear _ _ _ _ ih => exact ih hT
  | branch _ _ _ _ _ _ ihl ihr => exact ⟨ihl hT.1, ihr hT.2⟩

private theorem exists_isTerminated_of_subset_signedGenClosure {b₀ : Set (SignedFormula α)}
    (hb₀ : b₀.Finite) :
    ∀ (b : {b : Set (SignedFormula α) // b ⊆ signedGenClosure b₀}),
      ∃ T : Tableau b.1, T.IsTerminated := by
  intro b
  refine (wellFounded_revBranchStep_of_finite hb₀).induction
    (C := fun b ↦ ∃ T : Tableau b.1, T.IsTerminated) b ?_
  rintro ⟨b, hsub⟩ ih
  classical
  by_cases hdone : BranchClosed b ∨ ¬ HasApplicableRule b
  · exact ⟨.leaf b, hdone⟩
  · push Not at hdone
    rcases hdone with ⟨hopen, happ⟩
    rcases happ with ⟨r, _, hprem, hnew⟩ | ⟨r, _, hprem, hleft, hright⟩
    · have hnextSub := addSigned_linear_subset_signedGenClosure hsub hprem
      have hstep : BranchStep b (addSigned b r.conclusions) :=
        .inl ⟨r, ⟨hopen, hprem, hnew⟩, rfl⟩
      obtain ⟨next, hnext⟩ := ih ⟨addSigned b r.conclusions, hnextSub⟩ hstep
      exact ⟨.linear r hprem hnew next, hnext⟩
    · have hlSub := addSigned_branch_left_subset_signedGenClosure hsub hprem
      have hrSub := addSigned_branch_right_subset_signedGenClosure hsub hprem
      have hstepl : BranchStep b (addSigned b r.leftConclusions) :=
        .inr ⟨r, ⟨hopen, hprem, hleft, hright⟩, Or.inl rfl⟩
      have hstepr : BranchStep b (addSigned b r.rightConclusions) :=
        .inr ⟨r, ⟨hopen, hprem, hleft, hright⟩, Or.inr rfl⟩
      obtain ⟨left, hleftT⟩ := ih ⟨addSigned b r.leftConclusions, hlSub⟩ hstepl
      obtain ⟨right, hrightT⟩ := ih ⟨addSigned b r.rightConclusions, hrSub⟩ hstepr
      exact ⟨.branch r hprem hleft hright left right, hleftT, hrightT⟩

private theorem exists_isTerminated_extension_aux {b₀ : Set (SignedFormula α)} (hb₀ : b₀.Finite) :
    ∀ {b : Set (SignedFormula α)}, b ⊆ signedGenClosure b₀ →
      ∀ (T : Tableau b), ∃ T' : Tableau b, T.Extends T' ∧ T'.IsTerminated
  | b, hsub, .leaf _ => by
      obtain ⟨T', hT'⟩ := exists_isTerminated_of_subset_signedGenClosure hb₀ ⟨b, hsub⟩
      exact ⟨T', .leaf T', hT'⟩
  | _, hsub, .linear r hprem hnew next => by
      obtain ⟨next', hext, hterm⟩ := exists_isTerminated_extension_aux hb₀
        (addSigned_linear_subset_signedGenClosure hsub hprem) next
      exact ⟨.linear r hprem hnew next', .linear r hprem hnew hext, hterm⟩
  | _, hsub, .branch r hprem hleft hright left right => by
      obtain ⟨left', hextl, hterml⟩ := exists_isTerminated_extension_aux hb₀
        (addSigned_branch_left_subset_signedGenClosure hsub hprem) left
      obtain ⟨right', hextr, htermr⟩ := exists_isTerminated_extension_aux hb₀
        (addSigned_branch_right_subset_signedGenClosure hsub hprem) right
      exact ⟨.branch r hprem hleft hright left' right',
        .branch r hprem hleft hright hextl hextr, hterml, htermr⟩

/-- Every tableau over a finite root branch can be extended to a terminated tableau. -/
theorem exists_isTerminated_extension_of_finite {b : Set (SignedFormula α)} (hb : b.Finite)
    (T : Tableau b) :
    ∃ T' : Tableau b, T.Extends T' ∧ T'.IsTerminated :=
  exists_isTerminated_extension_aux hb (subset_signedGenClosure b) T

/-- Every finite branch admits a terminated tableau. -/
theorem exists_isTerminated_tableau_of_finite {b : Set (SignedFormula α)} (hb : b.Finite) :
    ∃ T : Tableau b, T.IsTerminated :=
  exists_isTerminated_of_subset_signedGenClosure hb ⟨b, subset_signedGenClosure b⟩

/-- Every finite premise set `Γ` and conclusion `A` admit a terminated tableau rooted at
`initialSet Γ A`. -/
theorem exists_isTerminated_tableau_initialSet {Γ : Set (Formula α)} (hΓ : Γ.Finite)
    (A : Formula α) :
    ∃ T : Tableau (initialSet Γ A), T.IsTerminated :=
  exists_isTerminated_tableau_of_finite (initialSet_finite hΓ A)

/-- Infinite premise set `{p_{i+1} ∧ p_{i+1} | i ∈ ℕ}` witnessing failure of unrestricted
termination when the initial branch is infinite. -/
def infiniteBranchPremises : Set (Formula ℕ) :=
  {F : Formula ℕ | ∃ i : ℕ, F = (Formula.atom (i + 1)).and (Formula.atom (i + 1))}

/-- Definitional expansion of `infiniteBranchPremises`. -/
lemma infiniteBranchPremises_def :
    infiniteBranchPremises =
      {F : Formula ℕ | ∃ i : ℕ, F = (Formula.atom (i + 1)).and (Formula.atom (i + 1))} := rfl

/-- Characterization of membership in `infiniteBranchPremises`. -/
@[simp, grind =] theorem mem_infiniteBranchPremises_iff {F : Formula ℕ} :
    F ∈ infiniteBranchPremises ↔
      ∃ i : ℕ, F = (Formula.atom (i + 1)).and (Formula.atom (i + 1)) := Iff.rfl

private def InfInv (x : SignedFormula ℕ) : Prop :=
  x = .zero (.atom 0) ∨
    ∃ i : ℕ, x = .one ((Formula.atom (i + 1)).and (Formula.atom (i + 1))) ∨
      x = .one (.atom (i + 1))

private theorem infInv_initialSet :
    ∀ x ∈ initialSet infiniteBranchPremises (.atom 0), InfInv x := by
  intro x hx
  simp only [mem_initialSet_iff, mem_infiniteBranchPremises_iff] at hx
  rcases hx with rfl | ⟨B, ⟨i, rfl⟩, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨i, Or.inl rfl⟩

private theorem infInv_mem_branches :
    ∀ {b : Set (SignedFormula ℕ)}, (∀ x ∈ b, InfInv x) →
      ∀ {T : Tableau b} {b' : Set (SignedFormula ℕ)}, b' ∈ T.branches →
        ∀ x ∈ b', InfInv x
  | _, hb, .leaf _, _, hb' => by
      simp only [Tableau.branches_leaf, List.mem_singleton] at hb'
      exact hb' ▸ hb
  | _, hb, .linear r hprem _ next, _, hb' => by
      simp only [Tableau.branches_linear] at hb'
      refine infInv_mem_branches ?_ hb'
      intro x hx
      rw [mem_addSigned_iff] at hx
      rcases hx with hxb | hxcon
      · exact hb x hxb
      · have hpinv := hb r.premise hprem
        cases r with
        | rule1 A B =>
            simp only [LinearRule.premise_rule1, InfInv, SignedFormula.one.injEq,
              Formula.and.injEq, reduceCtorEq, false_or] at hpinv
            rcases hpinv with ⟨i, ⟨rfl, rfl⟩ | heq⟩
            · simp only [LinearRule.conclusions_rule1, List.mem_cons, List.not_mem_nil,
                or_false] at hxcon
              rcases hxcon with rfl | rfl <;> exact Or.inr ⟨i, Or.inr rfl⟩
            · cases heq
        | rule4 _ _ | rule6 _ _ | rule7 _ _ | rule9 _ | rule10 _ | rule12 _ | rule13 _ =>
            rcases hpinv with h0 | ⟨i, h1 | h2⟩
            · simp at h0
            · simp at h1
            · simp at h2
  | _, hb, .branch r hprem _ _ _ _, _, _ => by
      exfalso
      have hpinv := hb r.premise hprem
      cases r <;>
        · rcases hpinv with h0 | ⟨i, h1 | h2⟩
          · simp at h0
          · simp at h1
          · simp at h2

private theorem not_branchClosed_of_infInv {b : Set (SignedFormula ℕ)} (hb : ∀ x ∈ b, InfInv x) :
    ¬ BranchClosed b := by
  rintro ⟨F, h1, h0⟩
  rcases hb (.zero F) h0 with h0z | ⟨i, h01 | h02⟩
  · cases h0z
    rcases hb (.one (.atom 0)) h1 with h1z | ⟨j, h11 | h12⟩
    · cases h1z
    · cases h11
    · simp only [SignedFormula.one.injEq, Formula.atom.injEq] at h12
      omega
  · cases h01
  · cases h02

/-- No tableau rooted at `initialSet infiniteBranchPremises (.atom 0)` is terminated. -/
theorem not_isTerminated_of_initialSet_infiniteBranchPremises
    (T : Tableau (initialSet infiniteBranchPremises (.atom 0))) :
    ¬ T.IsTerminated := by
  intro hterm
  obtain ⟨b', hb'mem⟩ := List.exists_mem_of_ne_nil T.branches T.branches_ne_nil
  have hb'inv : ∀ x ∈ b', InfInv x := infInv_mem_branches infInv_initialSet hb'mem
  have hopen : ¬ BranchClosed b' := not_branchClosed_of_infInv hb'inv
  have hnoapp : ¬ HasApplicableRule b' :=
    ((Tableau.isTerminated_iff_forall_mem_branches T).mp hterm b' hb'mem).resolve_left hopen
  obtain ⟨Δ, _, hb'eq⟩ := Tableau.exists_finset_union_of_mem_branches hb'mem
  have hinf : (Set.range fun i : ℕ ↦ SignedFormula.one (.atom (i + 1))).Infinite :=
    Set.infinite_range_of_injective fun i j hij ↦ by
      simp only [SignedFormula.one.injEq, Formula.atom.injEq] at hij
      omega
  obtain ⟨z, ⟨i, rfl⟩, hzΔ⟩ := hinf.exists_notMem_finset Δ
  have hznot : .one (.atom (i + 1)) ∉ b' := by
    rw [hb'eq]
    rintro (hzinit | hzfin)
    · simp only [mem_initialSet_iff, mem_infiniteBranchPremises_iff,
        reduceCtorEq, false_or] at hzinit
      rcases hzinit with ⟨B, ⟨j, rfl⟩, hEq⟩
      cases hEq
    · exact hzΔ (Finset.mem_coe.mp hzfin)
  let r : LinearRule ℕ := .rule1 (.atom (i + 1)) (.atom (i + 1))
  have happ : LinearApplicable r b' := by
    refine ⟨hopen, ?_, .one (.atom (i + 1)), by simp [r], hznot⟩
    rw [hb'eq]
    exact Or.inl (one_mem_initialSet_iff.mpr ⟨i, rfl⟩)
  exact hnoapp (.inl ⟨r, happ⟩)

/-- Counterexample showing that unrestricted termination fails when infinite initial sets are
allowed: there exist `Γ` and `A` with no terminated tableau for `initialSet Γ A`. -/
theorem not_exists_isTerminated_tableau_infinite :
    ∃ (Γ : Set (Formula ℕ)) (A : Formula ℕ), ¬ ∃ T : Tableau (initialSet Γ A), T.IsTerminated :=
  ⟨infiniteBranchPremises, .atom 0,
    fun ⟨T, hT⟩ ↦ not_isTerminated_of_initialSet_infiniteBranchPremises T hT⟩

/-- Existence of an infinite sequence of non-redundant linear rule applications starting from
`initialSet infiniteBranchPremises (.atom 0)`. -/
theorem exists_infinite_branchStep_chain :
    ∃ b : ℕ → Set (SignedFormula ℕ),
      b 0 = initialSet infiniteBranchPremises (.atom 0) ∧
      ∀ n : ℕ, BranchStep (b n) (b (n + 1)) := by
  let b : ℕ → Set (SignedFormula ℕ) := fun n ↦
    initialSet infiniteBranchPremises (.atom 0) ∪
      {x : SignedFormula ℕ | ∃ k < n, x = .one (.atom (k + 1))}
  refine ⟨b, ?_, fun n ↦ ?_⟩
  · ext x
    simp [b]
  · have hinv : ∀ x ∈ b n, InfInv x := by
      intro x hx
      rcases hx with hxinit | ⟨k, _, rfl⟩
      · exact infInv_initialSet x hxinit
      · exact Or.inr ⟨k, Or.inr rfl⟩
    have hopen : ¬ BranchClosed (b n) := not_branchClosed_of_infInv hinv
    let r : LinearRule ℕ := .rule1 (.atom (n + 1)) (.atom (n + 1))
    have hprem : r.premise ∈ b n := Or.inl (one_mem_initialSet_iff.mpr ⟨n, rfl⟩)
    have hnew : ∃ x ∈ r.conclusions, x ∉ b n := by
      refine ⟨.one (.atom (n + 1)), by simp [r], ?_⟩
      rintro (hxinit | ⟨k, hk, hEq⟩)
      · simp only [mem_initialSet_iff, mem_infiniteBranchPremises_iff,
          reduceCtorEq, false_or] at hxinit
        rcases hxinit with ⟨B, ⟨j, rfl⟩, hEq⟩
        cases hEq
      · simp only [SignedFormula.one.injEq, Formula.atom.injEq] at hEq
        omega
    have hstepEq : b (n + 1) = addSigned (b n) r.conclusions := by
      ext x
      simp only [b, Set.mem_union, Set.mem_ofPred_eq, mem_addSigned_iff, r,
        LinearRule.conclusions_rule1, List.mem_cons, List.not_mem_nil, or_false, or_self]
      constructor
      · rintro (hxinit | ⟨k, hk, rfl⟩)
        · exact Or.inl (Or.inl hxinit)
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
          · exact Or.inl (Or.inr ⟨k, hlt, rfl⟩)
          · exact Or.inr rfl
      · rintro ((hxinit | ⟨k, hk, rfl⟩) | rfl)
        · exact Or.inl hxinit
        · exact Or.inr ⟨k, Nat.lt_succ_of_lt hk, rfl⟩
        · exact Or.inr ⟨n, Nat.lt_succ_self n, rfl⟩
    exact .inl ⟨r, ⟨hopen, hprem, hnew⟩, hstepEq⟩

end Termination

section Soundness

variable {α : Type u}

/-- Valuation `v` **satisfies** a branch `b` if `v` is a $LET_F$-valuation mapping every `1(F) ∈ b`
to `true` and every `0(F) ∈ b` to `false`. -/
def BranchSatisfiedBy (v : Formula α → Bool) (b : Set (SignedFormula α)) : Prop :=
  IsLETFValuation v ∧ (∀ F : Formula α, .one F ∈ b → v F = true) ∧
    (∀ F : Formula α, .zero F ∈ b → v F = false)

/-- Definitional expansion of `BranchSatisfiedBy`. -/
lemma branchSatisfiedBy_def (v : Formula α → Bool) (b : Set (SignedFormula α)) :
    BranchSatisfiedBy v b =
      (IsLETFValuation v ∧ (∀ F : Formula α, .one F ∈ b → v F = true) ∧
        (∀ F : Formula α, .zero F ∈ b → v F = false)) := rfl

/-- Characterization of `BranchSatisfiedBy`. -/
@[simp, grind =] theorem branchSatisfiedBy_iff {v : Formula α → Bool}
    {b : Set (SignedFormula α)} :
    BranchSatisfiedBy v b ↔
      IsLETFValuation v ∧ (∀ F : Formula α, .one F ∈ b → v F = true) ∧
        (∀ F : Formula α, .zero F ∈ b → v F = false) := Iff.rfl

/-- Uniform signed-formula characterization of `BranchSatisfiedBy`. -/
theorem branchSatisfiedBy_iff_forall {v : Formula α → Bool} {b : Set (SignedFormula α)} :
    BranchSatisfiedBy v b ↔ IsLETFValuation v ∧ ∀ x ∈ b, v x.formula = x.sign := by
  constructor
  · rintro ⟨hv, h1, h0⟩
    refine ⟨hv, fun x hx ↦ ?_⟩
    cases x with
    | one F => exact h1 F hx
    | zero F => exact h0 F hx
  · rintro ⟨hv, hall⟩
    exact ⟨hv, fun F hF ↦ hall (.one F) hF, fun F hF ↦ hall (.zero F) hF⟩

/-- Extracting `IsLETFValuation v` from `BranchSatisfiedBy v b`. -/
theorem BranchSatisfiedBy.isLETFValuation {v : Formula α → Bool} {b : Set (SignedFormula α)}
    (h : BranchSatisfiedBy v b) : IsLETFValuation v := h.1

/-- Antitonicity of `BranchSatisfiedBy` with respect to branch inclusion. -/
theorem BranchSatisfiedBy.mono {v : Formula α → Bool} {b b' : Set (SignedFormula α)}
    (hsub : b ⊆ b') (h : BranchSatisfiedBy v b') : BranchSatisfiedBy v b :=
  ⟨h.1, fun F hF ↦ h.2.1 F (hsub hF), fun F hF ↦ h.2.2 F (hsub hF)⟩

/-- Characterization of `BranchSatisfiedBy` on an extended branch `addSigned b xs`. -/
theorem BranchSatisfiedBy.addSigned_iff {v : Formula α → Bool} {b : Set (SignedFormula α)}
    {xs : List (SignedFormula α)} :
    BranchSatisfiedBy v (addSigned b xs) ↔
      BranchSatisfiedBy v b ∧ ∀ x ∈ xs, v x.formula = x.sign := by
  rw [branchSatisfiedBy_iff_forall, branchSatisfiedBy_iff_forall]
  constructor
  · rintro ⟨hv, hall⟩
    exact ⟨⟨hv, fun x hx ↦ hall x (Or.inl hx)⟩, fun x hx ↦ hall x (Or.inr hx)⟩
  · rintro ⟨⟨hv, hb⟩, hxs⟩
    refine ⟨hv, fun x hx ↦ ?_⟩
    rcases hx with hxb | hxxs
    · exact hb x hxb
    · exact hxs x hxxs

/-- A closed branch cannot be satisfied by any valuation. -/
theorem not_branchSatisfiedBy_of_branchClosed {v : Formula α → Bool} {b : Set (SignedFormula α)}
    (hcl : BranchClosed b) : ¬ BranchSatisfiedBy v b := by
  rintro ⟨_, h1, h0⟩
  rcases hcl with ⟨F, hF1, hF0⟩
  have ht := h1 F hF1
  have hf := h0 F hF0
  rw [ht] at hf
  exact Bool.true_eq_false_eq_False hf

/-- Characterization of `BranchSatisfiedBy` on `initialSet Γ A`. -/
theorem branchSatisfiedBy_initialSet_iff {v : Formula α → Bool} {Γ : Set (Formula α)}
    {A : Formula α} :
    BranchSatisfiedBy v (initialSet Γ A) ↔
      IsLETFValuation v ∧ (∀ B ∈ Γ, v B = true) ∧ v A = false := by
  constructor
  · rintro ⟨hv, h1, h0⟩
    refine ⟨hv, fun B hB ↦ h1 B (one_mem_initialSet_iff.mpr hB),
      h0 A (zero_mem_initialSet Γ A)⟩
  · rintro ⟨hv, hΓ, hA⟩
    refine ⟨hv, fun F hF ↦ hΓ F (one_mem_initialSet_iff.mp hF), fun F hF ↦ ?_⟩
    rw [zero_mem_initialSet_iff.mp hF, hA]

/-- A branch `b` is **$LET_F$-satisfiable** if there exists a $LET_F$-valuation satisfying it. -/
def BranchSatisfiable (b : Set (SignedFormula α)) : Prop :=
  ∃ v : Formula α → Bool, BranchSatisfiedBy v b

/-- Definitional expansion of `BranchSatisfiable`. -/
lemma branchSatisfiable_def (b : Set (SignedFormula α)) :
    BranchSatisfiable b = (∃ v : Formula α → Bool, BranchSatisfiedBy v b) := rfl

/-- Characterization of `BranchSatisfiable`. -/
@[simp, grind =] theorem branchSatisfiable_iff {b : Set (SignedFormula α)} :
    BranchSatisfiable b ↔ ∃ v : Formula α → Bool, BranchSatisfiedBy v b := Iff.rfl

/-- Antitonicity of `BranchSatisfiable` with respect to branch inclusion. -/
theorem BranchSatisfiable.mono {b b' : Set (SignedFormula α)} (hsub : b ⊆ b')
    (h : BranchSatisfiable b') : BranchSatisfiable b := by
  obtain ⟨v, hv⟩ := h
  exact ⟨v, hv.mono hsub⟩

/-- No closed branch is $LET_F$-satisfiable. -/
theorem not_branchSatisfiable_of_branchClosed {b : Set (SignedFormula α)} (hcl : BranchClosed b) :
    ¬ BranchSatisfiable b := by
  rintro ⟨v, hv⟩
  exact not_branchSatisfiedBy_of_branchClosed hcl hv

/-- `initialSet Γ A` is unsatisfiable if and only if `Γ ⊨ A`. -/
theorem not_branchSatisfiable_initialSet_iff {Γ : Set (Formula α)} {A : Formula α} :
    ¬ BranchSatisfiable (initialSet Γ A) ↔ SemanticEntails Γ A := by
  constructor
  · intro h v hv hvΓ
    by_contra hne
    have hfalse : v A = false := by
      cases hA : v A
      · rfl
      · exact absurd hA hne
    exact h ⟨v, branchSatisfiedBy_initialSet_iff.mpr ⟨hv, hvΓ, hfalse⟩⟩
  · rintro h ⟨v, hv⟩
    rw [branchSatisfiedBy_initialSet_iff] at hv
    have htrue := h v hv.1 hv.2.1
    rw [htrue] at hv
    exact Bool.true_eq_false_eq_False hv.2.2

/-- Every non-branching rule preserves satisfaction by a valuation `v`. -/
theorem LinearRule.branchSatisfiedBy_addSigned (r : LinearRule α) {v : Formula α → Bool}
    {b : Set (SignedFormula α)} (hb : BranchSatisfiedBy v b) (hprem : r.premise ∈ b) :
    BranchSatisfiedBy v (addSigned b r.conclusions) := by
  rw [BranchSatisfiedBy.addSigned_iff]
  refine ⟨hb, fun x hx ↦ ?_⟩
  rcases hb with ⟨hv, h1, h0⟩
  cases r with
  | rule1 A B =>
      have hAB := (hv.and_iff A B).mp (h1 _ hprem)
      simp only [LinearRule.conclusions_rule1, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> simp [hAB]
  | rule4 A B =>
      have hAB := h0 _ hprem
      rw [hv.neg_and_eq, Bool.or_eq_false_iff] at hAB
      simp only [LinearRule.conclusions_rule4, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> simp [hAB]
  | rule6 A B =>
      have hAB := h0 _ hprem
      rw [hv.or_eq, Bool.or_eq_false_iff] at hAB
      simp only [LinearRule.conclusions_rule6, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> simp [hAB]
  | rule7 A B =>
      have hAB := (hv.neg_or_iff A B).mp (h1 _ hprem)
      simp only [LinearRule.conclusions_rule7, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> simp [hAB]
  | rule9 A =>
      have hA := (hv.neg_neg_iff A).mpr (h1 _ hprem)
      simp only [LinearRule.conclusions_rule9, List.mem_singleton] at hx; subst hx; exact hA
  | rule10 A =>
      have hA := h0 _ hprem; rw [hv.neg_neg_eq] at hA
      simp only [LinearRule.conclusions_rule10, List.mem_singleton] at hx; subst hx; exact hA
  | rule12 A =>
      have hA := (hv.incon_iff A).mp (h1 _ hprem)
      simp only [LinearRule.conclusions_rule12, List.mem_singleton] at hx; subst hx; exact hA
  | rule13 A =>
      have hA := h0 _ hprem; rw [hv.incon_eq, Bool.not_eq_false'] at hA
      simp only [LinearRule.conclusions_rule13, List.mem_singleton] at hx; subst hx; exact hA

/-- Applying a non-branching rule to a $LET_F$-satisfiable branch yields a $LET_F$-satisfiable
branch. -/
theorem LinearRule.preserves_branchSatisfiable (r : LinearRule α) {b : Set (SignedFormula α)}
    (hb : BranchSatisfiable b) (hprem : r.premise ∈ b) :
    BranchSatisfiable (addSigned b r.conclusions) := by
  obtain ⟨v, hv⟩ := hb
  exact ⟨v, r.branchSatisfiedBy_addSigned hv hprem⟩

/-- Every branching rule preserves satisfaction by a valuation `v` on at least one of its two
child branches. -/
theorem BranchRule.branchSatisfiedBy_addSigned (r : BranchRule α) {v : Formula α → Bool}
    {b : Set (SignedFormula α)} (hb : BranchSatisfiedBy v b) (hprem : r.premise ∈ b) :
    BranchSatisfiedBy v (addSigned b r.leftConclusions) ∨
      BranchSatisfiedBy v (addSigned b r.rightConclusions) := by
  rw [BranchSatisfiedBy.addSigned_iff, BranchSatisfiedBy.addSigned_iff]
  rcases hb with ⟨hv, h1, h0⟩
  have hsat : BranchSatisfiedBy v b := ⟨hv, h1, h0⟩
  cases r with
  | rule2 A B =>
      have hAB := h0 _ hprem; rw [hv.and_eq, Bool.and_eq_false_iff] at hAB
      rcases hAB with hA | hB
      · refine Or.inl ⟨hsat, fun x hx ↦ ?_⟩
        simp only [BranchRule.leftConclusions_rule2, List.mem_singleton] at hx
        subst hx; exact hA
      · refine Or.inr ⟨hsat, fun x hx ↦ ?_⟩
        simp only [BranchRule.rightConclusions_rule2, List.mem_singleton] at hx
        subst hx; exact hB
  | rule3 A B =>
      have hAB := (hv.neg_and_iff A B).mp (h1 _ hprem)
      rcases hAB with hnA | hnB
      · refine Or.inl ⟨hsat, fun x hx ↦ ?_⟩
        simp only [BranchRule.leftConclusions_rule3, List.mem_singleton] at hx
        subst hx; exact hnA
      · refine Or.inr ⟨hsat, fun x hx ↦ ?_⟩
        simp only [BranchRule.rightConclusions_rule3, List.mem_singleton] at hx
        subst hx; exact hnB
  | rule5 A B =>
      have hAB := (hv.or_iff A B).mp (h1 _ hprem)
      rcases hAB with hA | hB
      · refine Or.inl ⟨hsat, fun x hx ↦ ?_⟩
        simp only [BranchRule.leftConclusions_rule5, List.mem_singleton] at hx
        subst hx; exact hA
      · refine Or.inr ⟨hsat, fun x hx ↦ ?_⟩
        simp only [BranchRule.rightConclusions_rule5, List.mem_singleton] at hx
        subst hx; exact hB
  | rule8 A B =>
      have hAB := h0 _ hprem; rw [hv.neg_or_eq, Bool.and_eq_false_iff] at hAB
      rcases hAB with hnA | hnB
      · refine Or.inl ⟨hsat, fun x hx ↦ ?_⟩
        simp only [BranchRule.leftConclusions_rule8, List.mem_singleton] at hx
        subst hx; exact hnA
      · refine Or.inr ⟨hsat, fun x hx ↦ ?_⟩
        simp only [BranchRule.rightConclusions_rule8, List.mem_singleton] at hx
        subst hx; exact hnB
  | rule11 A =>
      have hc := hv.cons_imp (h1 _ hprem)
      cases hA : v A
      · refine Or.inr ⟨hsat, fun x hx ↦ ?_⟩
        simp only [BranchRule.rightConclusions_rule11, List.mem_cons, List.not_mem_nil,
          or_false] at hx
        rcases hx with rfl | rfl <;> simp [hc, hA]
      · refine Or.inl ⟨hsat, fun x hx ↦ ?_⟩
        simp only [BranchRule.leftConclusions_rule11, List.mem_cons, List.not_mem_nil,
          or_false] at hx
        rcases hx with rfl | rfl <;> simp [hc, hA]

/-- Applying a branching rule to a $LET_F$-satisfiable branch yields at least one
$LET_F$-satisfiable child branch. -/
theorem BranchRule.preserves_branchSatisfiable (r : BranchRule α) {b : Set (SignedFormula α)}
    (hb : BranchSatisfiable b) (hprem : r.premise ∈ b) :
    BranchSatisfiable (addSigned b r.leftConclusions) ∨
      BranchSatisfiable (addSigned b r.rightConclusions) := by
  obtain ⟨v, hv⟩ := hb
  rcases r.branchSatisfiedBy_addSigned hv hprem with hl | hr
  · exact Or.inl ⟨v, hl⟩
  · exact Or.inr ⟨v, hr⟩

/-- If a valuation `v` satisfies the root branch `b`, then `v` satisfies at least one leaf branch
of any tableau `T : Tableau b`. -/
theorem Tableau.exists_branchSatisfiedBy_mem_branches {v : Formula α → Bool} :
    ∀ {b : Set (SignedFormula α)} (T : Tableau b), BranchSatisfiedBy v b →
      ∃ b' ∈ T.branches, BranchSatisfiedBy v b'
  | _, .leaf b, hb => ⟨b, by simp, hb⟩
  | _, .linear r hprem _ next, hb =>
      exists_branchSatisfiedBy_mem_branches next (r.branchSatisfiedBy_addSigned hb hprem)
  | _, .branch r hprem _ _ left right, hb => by
      rcases r.branchSatisfiedBy_addSigned hb hprem with hl | hr
      · obtain ⟨b', hb'mem, hb'sat⟩ := exists_branchSatisfiedBy_mem_branches left hl
        exact ⟨b', by simp [hb'mem], hb'sat⟩
      · obtain ⟨b', hb'mem, hb'sat⟩ := exists_branchSatisfiedBy_mem_branches right hr
        exact ⟨b', by simp [hb'mem], hb'sat⟩

/-- If the root branch `b` is $LET_F$-satisfiable, then every tableau `T : Tableau b` has at
least one $LET_F$-satisfiable leaf branch. -/
theorem Tableau.exists_branchSatisfiable_mem_branches {b : Set (SignedFormula α)} (T : Tableau b)
    (hb : BranchSatisfiable b) :
    ∃ b' ∈ T.branches, BranchSatisfiable b' := by
  obtain ⟨v, hv⟩ := hb
  obtain ⟨b', hb'mem, hb'sat⟩ := T.exists_branchSatisfiedBy_mem_branches hv
  exact ⟨b', hb'mem, ⟨v, hb'sat⟩⟩

/-- No tableau rooted at a $LET_F$-satisfiable branch can be closed. -/
theorem Tableau.not_isClosed_of_branchSatisfiable {b : Set (SignedFormula α)} (T : Tableau b)
    (hb : BranchSatisfiable b) : ¬ T.IsClosed := by
  intro hclosed
  obtain ⟨b', hb'mem, hb'sat⟩ := T.exists_branchSatisfiable_mem_branches hb
  have hcl := (Tableau.isClosed_iff_forall_mem_branches T).mp hclosed b' hb'mem
  exact not_branchSatisfiable_of_branchClosed hcl hb'sat

/-- **Soundness** of the $LET_F$ tableau system: if `Γ ⊢ A`, then `Γ ⊨ A`. -/
theorem soundness {Γ : Set (Formula α)} {A : Formula α} (h : TableauProves Γ A) :
    SemanticEntails Γ A := by
  obtain ⟨T, hT⟩ := h
  rw [← not_branchSatisfiable_initialSet_iff]
  intro hsat
  exact T.not_isClosed_of_branchSatisfiable hsat hT

/-- Contrapositive formulation of soundness: any semantic counterexample precludes a closed
tableau proof. -/
theorem not_tableauProves_of_not_semanticEntails {Γ : Set (Formula α)} {A : Formula α}
    (h : ¬ SemanticEntails Γ A) : ¬ TableauProves Γ A :=
  fun hp ↦ h (soundness hp)

end Soundness

end Papers.arxiv_2412_10588
