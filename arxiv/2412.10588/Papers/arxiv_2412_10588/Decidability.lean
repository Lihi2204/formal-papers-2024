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

public import Papers.arxiv_2412_10588.Completeness

import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Dedup

/-!
# Decidability of $LET_F$ via Analytic Tableaux

This module formalizes the decidability theorem for $LET_F$ via a computable, terminating, sound,
and complete analytic tableau decision procedure.

## Main declarations

- `SignedFormula.IsIrreducible`, `SignedFormula.decidablePred_isIrreducible`,
  `SignedFormula.not_isIrreducible_iff_exists_premise`,
  `SignedFormula.isIrreducible_of_mem_open_terminated`: characterization of irreducible signed
  formulas as precisely the non-premises of the thirteen tableau rules.
- `ruleOfSigned`, `ruleOfSigned_eq_none_iff`, `ruleOfSigned_eq_some_inl_iff`,
  `ruleOfSigned_eq_some_inr_iff`: computable dispatch of signed formulas to their unique rules.
- `hasClosedPair`, `findApplicableRule`, `searchTableauClosed`: computable list-based tableau
  search terminating on `(signedGenFinset b₀.toFinset \ b.toFinset).card`, yielding either a
  closed tableau or an open terminated tableau.
- `initialList`, `decideTableau`, `decideTableau_eq_true_iff_tableauProves`,
  `decideTableau_eq_true_iff_semanticEntails`: computable decision procedure for finite sequents.
- `decidable_tableauProves_list`, `decidable_semanticEntails_list`,
  `decidable_tableauProves_empty`, `decidable_semanticEntails_empty`,
  `decidable_tableauProves_finset`, `decidable_semanticEntails_finset`,
  `decidable_tableauProves_of_finite`, `decidable_semanticEntails_of_finite`:
  `Decidable` instances and finite decidability theorems.

## Source correspondence

- `letf.tableaux.final.tex`:
  - Section 4.3, `\label{gen.subf}` and lines 989–992:
    `SignedFormula.IsIrreducible`, `SignedFormula.not_isIrreducible_iff_exists_premise`,
    `SignedFormula.isIrreducible_of_mem_open_terminated`, `ruleOfSigned`.
  - Section 4.3, Theorem 16 (Decidability, lines 977–998): `searchTableauClosed`,
    `decideTableau`, `decideTableau_eq_true_iff_tableauProves`,
    `decideTableau_eq_true_iff_semanticEntails`, and the `Decidable` instances.

## Formalization Notes

None in the section formalized here.
-/

public section

namespace Papers.arxiv_2412_10588

universe u

section IrreducibleFormulas

namespace SignedFormula

variable {α : Type u}

/-- Irreducible signed formulas for which no $LET_F$ tableau rule applies: literals `1`/`0(l)`,
`0(◦ A)`, `1`/`0(¬ ◦ A)`, and `1`/`0(¬ • A)`. -/
def IsIrreducible : SignedFormula α → Prop
  | .one (.atom _) | .zero (.atom _) | .one (.neg (.atom _)) | .zero (.neg (.atom _))
  | .zero (.cons _) | .one (.neg (.cons _)) | .zero (.neg (.cons _))
  | .one (.neg (.incon _)) | .zero (.neg (.incon _)) => True
  | _ => False

/-- Definitional expansion of `SignedFormula.IsIrreducible`. -/
lemma isIrreducible_def (x : SignedFormula α) :
    x.IsIrreducible = match x with
      | .one (.atom _) | .zero (.atom _) | .one (.neg (.atom _)) | .zero (.neg (.atom _))
      | .zero (.cons _) | .one (.neg (.cons _)) | .zero (.neg (.cons _))
      | .one (.neg (.incon _)) | .zero (.neg (.incon _)) => True
      | _ => False := by
  cases x with
  | one F | zero F => cases F with | neg A => cases A <;> rfl | _ => rfl

/-- Characterization of irreducible signed formulas. -/
@[simp, grind =] theorem isIrreducible_iff {x : SignedFormula α} :
    x.IsIrreducible ↔
      x.formula.IsLiteral ∨ (∃ A, x = .zero (.cons A)) ∨
      (∃ A, x.formula = .neg (.cons A)) ∨ (∃ A, x.formula = .neg (.incon A)) := by
  rw [isIrreducible_def]
  cases x with
  | one F | zero F => cases F with | neg A => cases A <;> simp | _ => simp

/-- Computable decidability of `SignedFormula.IsIrreducible`. -/
instance decidablePred_isIrreducible : DecidablePred (IsIrreducible (α := α)) := fun x ↦
  match x with
  | .one (.atom _) | .zero (.atom _) | .one (.neg (.atom _)) | .zero (.neg (.atom _)) =>
      isTrue (isIrreducible_iff.mpr (Or.inl (by simp)))
  | .zero (.cons A) => isTrue (isIrreducible_iff.mpr (Or.inr (Or.inl ⟨A, rfl⟩)))
  | .one (.neg (.cons A)) | .zero (.neg (.cons A)) =>
      isTrue (isIrreducible_iff.mpr (Or.inr (Or.inr (Or.inl ⟨A, rfl⟩))))
  | .one (.neg (.incon A)) | .zero (.neg (.incon A)) =>
      isTrue (isIrreducible_iff.mpr (Or.inr (Or.inr (Or.inr ⟨A, rfl⟩))))
  | .one (.cons _) | .one (.incon _) | .zero (.incon _)
  | .one (.and _ _) | .zero (.and _ _) | .one (.or _ _) | .zero (.or _ _)
  | .one (.neg (.and _ _)) | .zero (.neg (.and _ _))
  | .one (.neg (.or _ _)) | .zero (.neg (.or _ _))
  | .one (.neg (.neg _)) | .zero (.neg (.neg _)) => isFalse (fun h ↦ by simp at h)

end SignedFormula

section RuleLookup

variable {α : Type u}

/-- Unique linear or branching tableau rule whose premise is `x`, or `none` if irreducible. -/
def ruleOfSigned : SignedFormula α → Option (Sum (LinearRule α) (BranchRule α))
  | .one (.and A B) => some (.inl (.rule1 A B))
  | .zero (.and A B) => some (.inr (.rule2 A B))
  | .one (.neg (.and A B)) => some (.inr (.rule3 A B))
  | .zero (.neg (.and A B)) => some (.inl (.rule4 A B))
  | .one (.or A B) => some (.inr (.rule5 A B))
  | .zero (.or A B) => some (.inl (.rule6 A B))
  | .one (.neg (.or A B)) => some (.inl (.rule7 A B))
  | .zero (.neg (.or A B)) => some (.inr (.rule8 A B))
  | .one (.neg (.neg A)) => some (.inl (.rule9 A))
  | .zero (.neg (.neg A)) => some (.inl (.rule10 A))
  | .one (.cons A) => some (.inr (.rule11 A))
  | .one (.incon A) => some (.inl (.rule12 A))
  | .zero (.incon A) => some (.inl (.rule13 A))
  | _ => none

/-- Definitional expansion of `ruleOfSigned`. -/
lemma ruleOfSigned_def (x : SignedFormula α) :
    ruleOfSigned x = match x with
      | .one (.and A B) => some (.inl (.rule1 A B))
      | .zero (.and A B) => some (.inr (.rule2 A B))
      | .one (.neg (.and A B)) => some (.inr (.rule3 A B))
      | .zero (.neg (.and A B)) => some (.inl (.rule4 A B))
      | .one (.or A B) => some (.inr (.rule5 A B))
      | .zero (.or A B) => some (.inl (.rule6 A B))
      | .one (.neg (.or A B)) => some (.inl (.rule7 A B))
      | .zero (.neg (.or A B)) => some (.inr (.rule8 A B))
      | .one (.neg (.neg A)) => some (.inl (.rule9 A))
      | .zero (.neg (.neg A)) => some (.inl (.rule10 A))
      | .one (.cons A) => some (.inr (.rule11 A))
      | .one (.incon A) => some (.inl (.rule12 A))
      | .zero (.incon A) => some (.inl (.rule13 A))
      | _ => none := by
  cases x with
  | one F | zero F => cases F with | neg A => cases A <;> rfl | _ => rfl

/-- Applying `ruleOfSigned` to the premise of a linear rule recovers that rule. -/
@[simp, grind =] theorem ruleOfSigned_linear_premise (r : LinearRule α) :
    ruleOfSigned r.premise = some (.inl r) := by cases r <;> rfl

/-- Applying `ruleOfSigned` to the premise of a branching rule recovers that rule. -/
@[simp, grind =] theorem ruleOfSigned_branch_premise (r : BranchRule α) :
    ruleOfSigned r.premise = some (.inr r) := by cases r <;> rfl

/-- `ruleOfSigned x` returns `none` if and only if `x` is irreducible. -/
theorem ruleOfSigned_eq_none_iff {x : SignedFormula α} :
    ruleOfSigned x = none ↔ x.IsIrreducible := by
  rw [ruleOfSigned_def]
  cases x with
  | one F | zero F => cases F with | neg A => cases A <;> simp | _ => simp

private theorem ruleOfSigned_eq_some_imp {x : SignedFormula α}
    {v : Sum (LinearRule α) (BranchRule α)} (h : ruleOfSigned x = some v) :
    Sum.elim LinearRule.premise BranchRule.premise v = x := by
  rw [ruleOfSigned_def] at h
  cases x with
  | one F | zero F => cases F with
    | neg A => cases A <;> cases h <;> rfl
    | _ => first | (cases h; done) | (cases h; rfl)

/-- `ruleOfSigned x` returns `some (.inl r)` if and only if `r.premise = x`. -/
theorem ruleOfSigned_eq_some_inl_iff {x : SignedFormula α} {r : LinearRule α} :
    ruleOfSigned x = some (.inl r) ↔ r.premise = x :=
  ⟨fun h ↦ ruleOfSigned_eq_some_imp h, fun h ↦ h ▸ ruleOfSigned_linear_premise r⟩

/-- `ruleOfSigned x` returns `some (.inr r)` if and only if `r.premise = x`. -/
theorem ruleOfSigned_eq_some_inr_iff {x : SignedFormula α} {r : BranchRule α} :
    ruleOfSigned x = some (.inr r) ↔ r.premise = x :=
  ⟨fun h ↦ ruleOfSigned_eq_some_imp h, fun h ↦ h ▸ ruleOfSigned_branch_premise r⟩

end RuleLookup

namespace SignedFormula

variable {α : Type u}

/-- A signed formula fails to be irreducible iff it is the premise of some tableau rule. -/
theorem not_isIrreducible_iff_exists_premise {x : SignedFormula α} :
    ¬ x.IsIrreducible ↔
      (∃ r : LinearRule α, r.premise = x) ∨ (∃ r : BranchRule α, r.premise = x) := by
  rw [← ruleOfSigned_eq_none_iff]
  cases h : ruleOfSigned x with
  | none =>
    simp only [not_true_eq_false, false_iff, not_or, not_exists,
      ← ruleOfSigned_eq_some_inl_iff, ← ruleOfSigned_eq_some_inr_iff, h]
    exact ⟨fun _ hr ↦ False.elim (by cases hr), fun _ hr ↦ False.elim (by cases hr)⟩
  | some v =>
    simp only [reduceCtorEq, not_false_eq_true, true_iff]
    cases v with
    | inl r => exact Or.inl ⟨r, ruleOfSigned_eq_some_inl_iff.mp h⟩
    | inr r => exact Or.inr ⟨r, ruleOfSigned_eq_some_inr_iff.mp h⟩

/-- A signed formula is irreducible iff it is not the premise of any tableau rule. -/
theorem isIrreducible_iff_forall_ne_premise {x : SignedFormula α} :
    x.IsIrreducible ↔
      (∀ r : LinearRule α, r.premise ≠ x) ∧ (∀ r : BranchRule α, r.premise ≠ x) := by
  rw [← not_not (a := x.IsIrreducible), not_isIrreducible_iff_exists_premise]; push Not; rfl

/-- On an open terminated branch `b`, if `x ∈ b` is not irreducible, then its linear conclusions
or all conclusions of at least one branch of its branching rule already lie in `b`. -/
theorem isIrreducible_of_mem_open_terminated {b : Set (SignedFormula α)}
    (hopen : ¬ BranchClosed b) (hterm : ¬ HasApplicableRule b)
    {x : SignedFormula α} (hx : x ∈ b) (hnx : ¬ x.IsIrreducible) :
    (∃ r : LinearRule α, r.premise = x ∧ ∀ y ∈ r.conclusions, y ∈ b) ∨
    (∃ r : BranchRule α, r.premise = x ∧
      ((∀ y ∈ r.leftConclusions, y ∈ b) ∨ (∀ y ∈ r.rightConclusions, y ∈ b))) := by
  rcases not_isIrreducible_iff_exists_premise.mp hnx with ⟨r, hr⟩ | ⟨r, hr⟩
  · exact Or.inl ⟨r, hr, forall_mem_conclusions_of_not_hasApplicableRule hopen hterm (hr ▸ hx)⟩
  · exact Or.inr
      ⟨r, hr, forall_mem_left_or_right_of_not_hasApplicableRule hopen hterm (hr ▸ hx)⟩

/-- On an open terminated branch `b`, every non-irreducible `x ∈ b` has a strictly
smaller-complexity member `y ∈ b`. -/
theorem exists_mem_complexity_lt_of_open_terminated {b : Set (SignedFormula α)}
    (hopen : ¬ BranchClosed b) (hterm : ¬ HasApplicableRule b)
    {x : SignedFormula α} (hx : x ∈ b) (hnx : ¬ x.IsIrreducible) :
    ∃ y ∈ b, y.formula.complexity < x.formula.complexity := by
  rcases isIrreducible_of_mem_open_terminated hopen hterm hx hnx with
    ⟨r, rfl, hall⟩ | ⟨r, rfl, hL | hR⟩
  · obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil r.conclusions (by cases r <;> simp)
    exact ⟨y, hall y hy, r.complexity_lt_of_mem_conclusions hy⟩
  · obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil r.leftConclusions (by cases r <;> simp)
    exact ⟨y, hL y hy, r.complexity_lt_of_mem_leftConclusions hy⟩
  · obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil r.rightConclusions (by cases r <;> simp)
    exact ⟨y, hR y hy, r.complexity_lt_of_mem_rightConclusions hy⟩

end SignedFormula

end IrreducibleFormulas

section ComputableSearch

variable {α : Type u}

/-- Computable test checking whether `b` contains a contradictory pair `1(F)` and `0(F)`. -/
def hasClosedPair [DecidableEq α] (b : List (SignedFormula α)) : Bool :=
  b.any fun x ↦ match x with
    | .one F => b.any fun y ↦ decide (y = .zero F)
    | .zero _ => false

/-- Definitional expansion of `hasClosedPair`. -/
lemma hasClosedPair_def [DecidableEq α] (b : List (SignedFormula α)) :
    hasClosedPair b = b.any (fun x ↦ match x with
      | .one F => b.any fun y ↦ decide (y = .zero F)
      | .zero _ => false) := by rfl

/-- `hasClosedPair b = true` characterizes closure of `{x | x ∈ b}`. -/
@[simp, grind =] theorem hasClosedPair_eq_true_iff [DecidableEq α] (b : List (SignedFormula α)) :
    hasClosedPair b = true ↔ BranchClosed {x | x ∈ b} := by
  rw [hasClosedPair_def, List.any_eq_true, branchClosed_iff]
  constructor
  · rintro ⟨x, hx, hm⟩
    cases x with
    | one F => obtain ⟨y, hy, hEq⟩ := List.any_eq_true.mp hm
               exact ⟨F, hx, (decide_eq_true_eq.mp hEq) ▸ hy⟩
    | zero _ => cases hm
  · rintro ⟨F, h1, h0⟩
    exact ⟨.one F, h1, List.any_eq_true.mpr ⟨.zero F, h0, decide_eq_true rfl⟩⟩

/-- `hasClosedPair b = false` characterizes openness of `{x | x ∈ b}`. -/
@[simp, grind =] theorem hasClosedPair_eq_false_iff [DecidableEq α] (b : List (SignedFormula α)) :
    hasClosedPair b = false ↔ ¬ BranchClosed {x | x ∈ b} := by
  rw [Bool.eq_false_iff, ne_eq, hasClosedPair_eq_true_iff]

/-- Computably find an applicable linear or branching tableau rule on `b` (preferring linear
rules). -/
def findApplicableRule [DecidableEq α] (b : List (SignedFormula α)) :
    Option (Sum (LinearRule α) (BranchRule α)) :=
  match b.findSome? (fun x ↦ match ruleOfSigned x with
    | some (.inl r) => if r.conclusions.any (fun y ↦ decide (y ∉ b)) then some r else none
    | _ => none) with
  | some r => some (.inl r)
  | none => (b.findSome? (fun x ↦ match ruleOfSigned x with
      | some (.inr r) =>
          if r.leftConclusions.any (fun y ↦ decide (y ∉ b)) &&
             r.rightConclusions.any (fun y ↦ decide (y ∉ b)) then some r else none
      | _ => none)).map .inr

/-- Definitional expansion of `findApplicableRule`. -/
lemma findApplicableRule_def [DecidableEq α] (b : List (SignedFormula α)) :
    findApplicableRule b =
      match b.findSome? (fun x ↦ match ruleOfSigned x with
        | some (.inl r) => if r.conclusions.any (fun y ↦ decide (y ∉ b)) then some r else none
        | _ => none) with
      | some r => some (.inl r)
      | none => (b.findSome? (fun x ↦ match ruleOfSigned x with
          | some (.inr r) =>
              if r.leftConclusions.any (fun y ↦ decide (y ∉ b)) &&
                 r.rightConclusions.any (fun y ↦ decide (y ∉ b)) then some r else none
          | _ => none)).map .inr := by rfl

/-- Soundness of `findApplicableRule` returning a linear rule. -/
theorem findApplicableRule_eq_some_inl [DecidableEq α] {b : List (SignedFormula α)}
    {r : LinearRule α} (h : findApplicableRule b = some (.inl r)) :
    r.premise ∈ b ∧ ∃ y ∈ r.conclusions, y ∉ b := by
  rw [findApplicableRule_def] at h
  split at h
  · rename_i r' hlin; cases h
    obtain ⟨l₁, x, l₂, heq, hfx, _⟩ := List.findSome?_eq_some_iff.mp hlin
    have hx : x ∈ b := heq ▸ by simp
    cases hros : ruleOfSigned x with
    | none => rw [hros] at hfx; cases hfx
    | some v => cases v with
      | inr _ => rw [hros] at hfx; cases hfx
      | inl _ =>
        rw [hros] at hfx; dsimp only at hfx; split_ifs at hfx with hcon; cases hfx
        obtain ⟨y, hy, hyn⟩ := List.any_eq_true.mp hcon
        exact ⟨(ruleOfSigned_eq_some_inl_iff.mp hros) ▸ hx, y, hy, decide_eq_true_eq.mp hyn⟩
  · obtain ⟨_, _, hcon⟩ := Option.map_eq_some_iff.mp h; cases hcon

/-- Soundness of `findApplicableRule` returning a branching rule. -/
theorem findApplicableRule_eq_some_inr [DecidableEq α] {b : List (SignedFormula α)}
    {r : BranchRule α} (h : findApplicableRule b = some (.inr r)) :
    r.premise ∈ b ∧ (∃ y ∈ r.leftConclusions, y ∉ b) ∧
      (∃ y ∈ r.rightConclusions, y ∉ b) := by
  rw [findApplicableRule_def] at h
  split at h
  · cases h
  · simp only [Option.map_eq_some_iff, Sum.inr.injEq, exists_eq_right] at h
    obtain ⟨l₁, x, l₂, heq, hfx, _⟩ := List.findSome?_eq_some_iff.mp h
    have hx : x ∈ b := heq ▸ by simp
    cases hros : ruleOfSigned x with
    | none => rw [hros] at hfx; cases hfx
    | some v => cases v with
      | inl _ => rw [hros] at hfx; cases hfx
      | inr _ =>
        rw [hros] at hfx; dsimp only at hfx; split_ifs at hfx with hcon; cases hfx
        rw [Bool.and_eq_true, List.any_eq_true, List.any_eq_true] at hcon
        rcases hcon with ⟨⟨yl, hyl, hyln⟩, ⟨yr, hyr, hyrn⟩⟩
        exact ⟨(ruleOfSigned_eq_some_inr_iff.mp hros) ▸ hx,
          ⟨yl, hyl, decide_eq_true_eq.mp hyln⟩, ⟨yr, hyr, decide_eq_true_eq.mp hyrn⟩⟩

/-- Completeness of `findApplicableRule`: if it returns `none`, no rule is applicable to
`{x | x ∈ b}`. -/
theorem not_hasApplicableRule_of_findApplicableRule_eq_none [DecidableEq α]
    {b : List (SignedFormula α)} (h : findApplicableRule b = none) :
    ¬ HasApplicableRule {x | x ∈ b} := by
  rw [findApplicableRule_def] at h
  split at h
  · cases h
  · rename_i hlin
    simp only [Option.map_eq_none_iff, List.findSome?_eq_none_iff] at h
    rw [List.findSome?_eq_none_iff] at hlin
    rw [hasApplicableRule_iff]
    rintro (⟨r, hr⟩ | ⟨r, hr⟩)
    · rw [linearApplicable_iff] at hr; rcases hr with ⟨_, hprem, y, hycon, hyn⟩
      have hnone := hlin r.premise hprem
      rw [ruleOfSigned_linear_premise r] at hnone; dsimp only at hnone
      split_ifs at hnone with hany
      exact absurd (List.any_eq_true.mpr ⟨y, hycon, decide_eq_true hyn⟩) hany
    · rw [branchApplicable_iff] at hr
      rcases hr with ⟨_, hprem, ⟨yl, hyl, hyln⟩, ⟨yr, hyr, hyrn⟩⟩
      have hnone := h r.premise hprem
      rw [ruleOfSigned_branch_premise r] at hnone; dsimp only at hnone
      split_ifs at hnone with hboth
      rw [Bool.and_eq_true] at hboth
      exact hboth ⟨List.any_eq_true.mpr ⟨yl, hyl, decide_eq_true hyln⟩,
        List.any_eq_true.mpr ⟨yr, hyr, decide_eq_true hyrn⟩⟩

private theorem setOf_append_eq_addSigned (b xs : List (SignedFormula α)) :
    {x | x ∈ b ++ xs} = addSigned {x | x ∈ b} xs := by ext x; simp [mem_addSigned_iff]

/-- Appending conclusions of a found linear rule preserves containment in `signedGenClosure`. -/
theorem subset_signedGenClosure_append_linear [DecidableEq α]
    {b₀ b : List (SignedFormula α)} {r : LinearRule α}
    (hb : {x | x ∈ b} ⊆ signedGenClosure {x | x ∈ b₀})
    (hrule : findApplicableRule b = some (.inl r)) :
    {x | x ∈ b ++ r.conclusions} ⊆ signedGenClosure {x | x ∈ b₀} :=
  setOf_append_eq_addSigned b _ ▸
    addSigned_linear_subset_signedGenClosure hb (findApplicableRule_eq_some_inl hrule).1

/-- Appending left conclusions of a found branching rule preserves containment in
`signedGenClosure`. -/
theorem subset_signedGenClosure_append_left [DecidableEq α]
    {b₀ b : List (SignedFormula α)} {r : BranchRule α}
    (hb : {x | x ∈ b} ⊆ signedGenClosure {x | x ∈ b₀})
    (hrule : findApplicableRule b = some (.inr r)) :
    {x | x ∈ b ++ r.leftConclusions} ⊆ signedGenClosure {x | x ∈ b₀} :=
  setOf_append_eq_addSigned b _ ▸
    addSigned_branch_left_subset_signedGenClosure hb (findApplicableRule_eq_some_inr hrule).1

/-- Appending right conclusions of a found branching rule preserves containment in
`signedGenClosure`. -/
theorem subset_signedGenClosure_append_right [DecidableEq α]
    {b₀ b : List (SignedFormula α)} {r : BranchRule α}
    (hb : {x | x ∈ b} ⊆ signedGenClosure {x | x ∈ b₀})
    (hrule : findApplicableRule b = some (.inr r)) :
    {x | x ∈ b ++ r.rightConclusions} ⊆ signedGenClosure {x | x ∈ b₀} :=
  setOf_append_eq_addSigned b _ ▸
    addSigned_branch_right_subset_signedGenClosure hb (findApplicableRule_eq_some_inr hrule).1

private theorem card_sdiff_append_lt [DecidableEq α] {b₀ b xs : List (SignedFormula α)}
    (hbnext : {x | x ∈ b ++ xs} ⊆ signedGenClosure {x | x ∈ b₀})
    (hnew : ∃ y ∈ xs, y ∉ b) :
    (signedGenFinset b₀.toFinset \ (b ++ xs).toFinset).card <
      (signedGenFinset b₀.toFinset \ b.toFinset).card := by
  rcases hnew with ⟨y, hyxs, hyb⟩
  have hsub : {x | x ∈ b₀} = (b₀.toFinset : Set (SignedFormula α)) := by ext z; simp
  have hyU : y ∈ signedGenFinset b₀.toFinset :=
    mem_signedGenFinset_iff.mpr (hsub ▸ hbnext (List.mem_append.mpr (Or.inr hyxs)))
  refine Finset.card_lt_card (Finset.ssubset_def.mpr ⟨fun z hz ↦ ?_, fun hsub' ↦ ?_⟩)
  · simp only [Finset.mem_sdiff, List.mem_toFinset, List.mem_append, not_or] at hz ⊢
    exact ⟨hz.1, hz.2.1⟩
  · have hynot := hsub' (Finset.mem_sdiff.mpr ⟨hyU, by simp [hyb]⟩)
    simp only [Finset.mem_sdiff, List.mem_toFinset, List.mem_append] at hynot
    exact hynot.2 (Or.inr hyxs)

/-- Computable analytic tableau search starting from branch list `b` inside the generalized
subformula closure of `b₀`, terminating by well-founded recursion on
`(signedGenFinset b₀.toFinset \ b.toFinset).card`. -/
def searchTableauClosed [DecidableEq α] (b₀ b : List (SignedFormula α))
    (hb : {x | x ∈ b} ⊆ signedGenClosure {x | x ∈ b₀}) : Bool :=
  if hasClosedPair b then true
  else match hrule : findApplicableRule b with
    | none => false
    | some (.inl r) =>
        searchTableauClosed b₀ (b ++ r.conclusions)
          (subset_signedGenClosure_append_linear hb hrule)
    | some (.inr r) =>
        searchTableauClosed b₀ (b ++ r.leftConclusions)
          (subset_signedGenClosure_append_left hb hrule) &&
        searchTableauClosed b₀ (b ++ r.rightConclusions)
          (subset_signedGenClosure_append_right hb hrule)
termination_by (signedGenFinset b₀.toFinset \ b.toFinset).card
decreasing_by
  · exact card_sdiff_append_lt (subset_signedGenClosure_append_linear hb hrule)
      (findApplicableRule_eq_some_inl hrule).2
  · exact card_sdiff_append_lt (subset_signedGenClosure_append_left hb hrule)
      (findApplicableRule_eq_some_inr hrule).2.1
  · exact card_sdiff_append_lt (subset_signedGenClosure_append_right hb hrule)
      (findApplicableRule_eq_some_inr hrule).2.2

/-- When `b` contains a closed pair, `searchTableauClosed` returns `true`. -/
theorem searchTableauClosed_of_hasClosedPair [DecidableEq α] {b₀ b : List (SignedFormula α)}
    (hb : {x | x ∈ b} ⊆ signedGenClosure {x | x ∈ b₀}) (hcl : hasClosedPair b = true) :
    searchTableauClosed b₀ b hb = true := by rw [searchTableauClosed]; simp [hcl]

/-- When `b` is open and has no applicable rule, `searchTableauClosed` returns `false`. -/
theorem searchTableauClosed_of_findApplicableRule_none [DecidableEq α]
    {b₀ b : List (SignedFormula α)} (hb : {x | x ∈ b} ⊆ signedGenClosure {x | x ∈ b₀})
    (hopen : hasClosedPair b = false) (hrule : findApplicableRule b = none) :
    searchTableauClosed b₀ b hb = false := by
  rw [searchTableauClosed]; simp only [hopen, Bool.false_eq_true, ↓reduceIte]
  split
  · rfl
  all_goals (rename_i heq; rw [hrule] at heq; cases heq)

/-- Unfolding equation for `searchTableauClosed` at a linear rule step. -/
theorem searchTableauClosed_of_findApplicableRule_inl [DecidableEq α]
    {b₀ b : List (SignedFormula α)} (hb : {x | x ∈ b} ⊆ signedGenClosure {x | x ∈ b₀})
    (hopen : hasClosedPair b = false) {r : LinearRule α}
    (hrule : findApplicableRule b = some (.inl r)) :
    searchTableauClosed b₀ b hb =
      searchTableauClosed b₀ (b ++ r.conclusions)
        (subset_signedGenClosure_append_linear hb hrule) := by
  rw [searchTableauClosed]; simp only [hopen, Bool.false_eq_true, ↓reduceIte]
  split <;> (rename_i heq; rw [hrule] at heq; cases heq)
  rfl

/-- Unfolding equation for `searchTableauClosed` at a branching rule step. -/
theorem searchTableauClosed_of_findApplicableRule_inr [DecidableEq α]
    {b₀ b : List (SignedFormula α)} (hb : {x | x ∈ b} ⊆ signedGenClosure {x | x ∈ b₀})
    (hopen : hasClosedPair b = false) {r : BranchRule α}
    (hrule : findApplicableRule b = some (.inr r)) :
    searchTableauClosed b₀ b hb =
      (searchTableauClosed b₀ (b ++ r.leftConclusions)
        (subset_signedGenClosure_append_left hb hrule) &&
       searchTableauClosed b₀ (b ++ r.rightConclusions)
        (subset_signedGenClosure_append_right hb hrule)) := by
  rw [searchTableauClosed]; simp only [hopen, Bool.false_eq_true, ↓reduceIte]
  split <;> (rename_i heq; rw [hrule] at heq; cases heq)
  rfl

private theorem exists_tableau_cast {P : ∀ {s}, Tableau s → Prop}
    {b₁ b₂ : Set (SignedFormula α)} (h : b₁ = b₂) :
    (∃ T : Tableau b₁, P T) → ∃ T : Tableau b₂, P T := by subst h; exact id

private theorem cast_step [DecidableEq α] {b₀ b xs : List (SignedFormula α)}
    {hsub : {x | x ∈ b ++ xs} ⊆ signedGenClosure {x | x ∈ b₀}}
    (ih : (searchTableauClosed b₀ (b ++ xs) hsub = true →
        ∃ T : Tableau {x | x ∈ b ++ xs}, T.IsClosed) ∧
      (searchTableauClosed b₀ (b ++ xs) hsub = false →
        ∃ T : Tableau {x | x ∈ b ++ xs}, T.IsTerminated ∧ ¬ T.IsClosed)) :
    (searchTableauClosed b₀ (b ++ xs) hsub = true →
        ∃ T : Tableau (addSigned {x | x ∈ b} xs), T.IsClosed) ∧
      (searchTableauClosed b₀ (b ++ xs) hsub = false →
        ∃ T : Tableau (addSigned {x | x ∈ b} xs), T.IsTerminated ∧ ¬ T.IsClosed) ∧
      ∃ T : Tableau (addSigned {x | x ∈ b} xs), T.IsTerminated := by
  have h1 := exists_tableau_cast (P := Tableau.IsClosed) (setOf_append_eq_addSigned b xs)
  have h2 := exists_tableau_cast (P := fun T ↦ T.IsTerminated ∧ ¬ T.IsClosed)
    (setOf_append_eq_addSigned b xs)
  refine ⟨fun ht ↦ h1 (ih.1 ht), fun hf ↦ h2 (ih.2 hf), ?_⟩
  cases hs : searchTableauClosed b₀ (b ++ xs) hsub with
  | true => obtain ⟨T, hT⟩ := h1 (ih.1 hs); exact ⟨T, hT.isTerminated⟩
  | false => obtain ⟨T, ht, _⟩ := h2 (ih.2 hs); exact ⟨T, ht⟩

private theorem searchTableauClosed_spec_aux [DecidableEq α]
    (b₀ : List (SignedFormula α)) (n : ℕ) :
    ∀ (b : List (SignedFormula α)) (hb : {x | x ∈ b} ⊆ signedGenClosure {x | x ∈ b₀}),
      (signedGenFinset b₀.toFinset \ b.toFinset).card ≤ n →
      (searchTableauClosed b₀ b hb = true → ∃ T : Tableau {x | x ∈ b}, T.IsClosed) ∧
      (searchTableauClosed b₀ b hb = false →
        ∃ T : Tableau {x | x ∈ b}, T.IsTerminated ∧ ¬ T.IsClosed) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro b hb hcard
    cases hcl : hasClosedPair b with
    | true =>
      refine ⟨fun _ ↦ ⟨.leaf _, (hasClosedPair_eq_true_iff b).mp hcl⟩, fun hres ↦ ?_⟩
      rw [searchTableauClosed_of_hasClosedPair hb hcl] at hres; cases hres
    | false =>
      have hopen : ¬ BranchClosed {x | x ∈ b} := (hasClosedPair_eq_false_iff b).mp hcl
      cases hrule : findApplicableRule b with
      | none =>
        refine ⟨fun hres ↦ ?_, fun _ ↦ ⟨.leaf _, ?_, ?_⟩⟩
        · rw [searchTableauClosed_of_findApplicableRule_none hb hcl hrule] at hres; cases hres
        · rw [Tableau.isTerminated_leaf]
          exact Or.inr (not_hasApplicableRule_of_findApplicableRule_eq_none hrule)
        · rwa [Tableau.isClosed_leaf]
      | some v => cases v with
        | inl r =>
          have hpn := findApplicableRule_eq_some_inl hrule
          have hsub := subset_signedGenClosure_append_linear hb hrule
          have hStep := cast_step (ih _ (lt_of_lt_of_le (card_sdiff_append_lt hsub hpn.2) hcard)
            (b ++ r.conclusions) hsub le_rfl)
          rw [searchTableauClosed_of_findApplicableRule_inl hb hcl hrule]
          refine ⟨fun hres ↦ ?_, fun hres ↦ ?_⟩
          · obtain ⟨next, hn⟩ := hStep.1 hres; exact ⟨.linear r hpn.1 hpn.2 next, hn⟩
          · obtain ⟨next, ht, hn⟩ := hStep.2.1 hres; exact ⟨.linear r hpn.1 hpn.2 next, ht, hn⟩
        | inr r =>
          have hpn := findApplicableRule_eq_some_inr hrule
          have hsubL := subset_signedGenClosure_append_left hb hrule
          have hsubR := subset_signedGenClosure_append_right hb hrule
          have hL := cast_step (ih _ (lt_of_lt_of_le (card_sdiff_append_lt hsubL hpn.2.1) hcard)
            (b ++ r.leftConclusions) hsubL le_rfl)
          have hR := cast_step (ih _ (lt_of_lt_of_le (card_sdiff_append_lt hsubR hpn.2.2) hcard)
            (b ++ r.rightConclusions) hsubR le_rfl)
          rw [searchTableauClosed_of_findApplicableRule_inr hb hcl hrule]
          refine ⟨fun hres ↦ ?_, fun hres ↦ ?_⟩
          · rw [Bool.and_eq_true] at hres
            obtain ⟨left, hl⟩ := hL.1 hres.1; obtain ⟨right, hr⟩ := hR.1 hres.2
            exact ⟨.branch r hpn.1 hpn.2.1 hpn.2.2 left right, hl, hr⟩
          · rw [Bool.and_eq_false_iff] at hres
            rcases hres with hLf | hRf
            · obtain ⟨left, htL, hnL⟩ := hL.2.1 hLf; obtain ⟨right, htR⟩ := hR.2.2
              exact ⟨.branch r hpn.1 hpn.2.1 hpn.2.2 left right, ⟨htL, htR⟩,
                fun ⟨hl, _⟩ ↦ hnL hl⟩
            · obtain ⟨right, htR, hnR⟩ := hR.2.1 hRf; obtain ⟨left, htL⟩ := hL.2.2
              exact ⟨.branch r hpn.1 hpn.2.1 hpn.2.2 left right, ⟨htL, htR⟩,
                fun ⟨_, hr⟩ ↦ hnR hr⟩

/-- Soundness of `searchTableauClosed`: whenever `searchTableauClosed b₀ b hb = true`, the branch
`{x | x ∈ b}` admits a closed tableau. -/
theorem tableau_isClosed_of_searchTableauClosed_eq_true [DecidableEq α]
    (b₀ b : List (SignedFormula α)) (hb : {x | x ∈ b} ⊆ signedGenClosure {x | x ∈ b₀})
    (hres : searchTableauClosed b₀ b hb = true) :
    ∃ T : Tableau {x | x ∈ b}, T.IsClosed :=
  (searchTableauClosed_spec_aux b₀ _ b hb le_rfl).1 hres

/-- Counterexample termination for `searchTableauClosed`: whenever
`searchTableauClosed b₀ b hb = false`, `{x | x ∈ b}` admits an open terminated tableau. -/
theorem exists_isTerminated_not_isClosed_of_searchTableauClosed_eq_false [DecidableEq α]
    (b₀ b : List (SignedFormula α)) (hb : {x | x ∈ b} ⊆ signedGenClosure {x | x ∈ b₀})
    (hres : searchTableauClosed b₀ b hb = false) :
    ∃ T : Tableau {x | x ∈ b}, T.IsTerminated ∧ ¬ T.IsClosed :=
  (searchTableauClosed_spec_aux b₀ _ b hb le_rfl).2 hres

private theorem not_isClosed_of_isTerminated_not_isClosed {b : Set (SignedFormula α)}
    {T T' : Tableau b} (hT : T.IsClosed) (hterm : T'.IsTerminated) (hnotcl : ¬ T'.IsClosed) :
    False := by
  obtain ⟨b', hb'mem, hb'open, hb'noapp⟩ := T'.exists_open_terminated_branch hterm hnotcl
  exact T.not_isClosed_of_branchSatisfiable
    ((branchSatisfiable_of_open_terminated hb'open hb'noapp).mono
      (Tableau.subset_of_mem_branches hb'mem)) hT

/-- Exact equivalence between `searchTableauClosed b₀ b hb = true` and the existence of a closed
tableau rooted at `{x | x ∈ b}`. -/
theorem searchTableauClosed_eq_true_iff [DecidableEq α] (b₀ b : List (SignedFormula α))
    (hb : {x | x ∈ b} ⊆ signedGenClosure {x | x ∈ b₀}) :
    searchTableauClosed b₀ b hb = true ↔ ∃ T : Tableau {x | x ∈ b}, T.IsClosed := by
  refine ⟨tableau_isClosed_of_searchTableauClosed_eq_true b₀ b hb, fun ⟨T, hT⟩ ↦ ?_⟩
  by_contra hne
  obtain ⟨T', hterm, hnotcl⟩ := exists_isTerminated_not_isClosed_of_searchTableauClosed_eq_false
    b₀ b hb (Bool.eq_false_iff.mpr hne)
  exact not_isClosed_of_isTerminated_not_isClosed hT hterm hnotcl

/-- Exact equivalence between `searchTableauClosed b₀ b hb = false` and the existence of an open
terminated tableau rooted at `{x | x ∈ b}`. -/
theorem searchTableauClosed_eq_false_iff [DecidableEq α] (b₀ b : List (SignedFormula α))
    (hb : {x | x ∈ b} ⊆ signedGenClosure {x | x ∈ b₀}) :
    searchTableauClosed b₀ b hb = false ↔
      ∃ T : Tableau {x | x ∈ b}, T.IsTerminated ∧ ¬ T.IsClosed := by
  refine ⟨exists_isTerminated_not_isClosed_of_searchTableauClosed_eq_false b₀ b hb,
    fun ⟨T', hterm, hnotcl⟩ ↦ ?_⟩
  rw [Bool.eq_false_iff, ne_eq, searchTableauClosed_eq_true_iff]
  exact fun ⟨T, hT⟩ ↦ not_isClosed_of_isTerminated_not_isClosed hT hterm hnotcl

end ComputableSearch

section DecisionProcedure

variable {α : Type u}

/-- Initial list of signed formulas `[0(A)] ++ [1(B) | B ∈ Γ]` representing `initialSet Γ A`. -/
def initialList (Γ : List (Formula α)) (A : Formula α) : List (SignedFormula α) :=
  .zero A :: Γ.map SignedFormula.one

/-- Definitional expansion of `initialList`. -/
lemma initialList_def (Γ : List (Formula α)) (A : Formula α) :
    initialList Γ A = .zero A :: Γ.map SignedFormula.one := by rfl

/-- Characterization of membership in `initialList Γ A`. -/
@[simp, grind =] theorem mem_initialList_iff {Γ : List (Formula α)} {A : Formula α}
    {x : SignedFormula α} : x ∈ initialList Γ A ↔ x = .zero A ∨ ∃ B ∈ Γ, x = .one B := by
  rw [initialList_def, List.mem_cons, List.mem_map]; simp only [eq_comm]

/-- The underlying set of `initialList Γ A` equals `initialSet {B | B ∈ Γ} A`. -/
theorem setOf_initialList_eq (Γ : List (Formula α)) (A : Formula α) :
    {x | x ∈ initialList Γ A} = initialSet {B | B ∈ Γ} A := by
  ext x; simp [mem_initialSet_iff, mem_initialList_iff]

/-- Computable tableau decision procedure for $LET_F$: returns `true` iff `Γ ⊢ A` (`Γ ⊨ A`). -/
def decideTableau [DecidableEq α] (Γ : List (Formula α)) (A : Formula α) : Bool :=
  searchTableauClosed (initialList Γ A) (initialList Γ A) (subset_signedGenClosure _)

/-- Definitional expansion of `decideTableau`. -/
lemma decideTableau_def [DecidableEq α] (Γ : List (Formula α)) (A : Formula α) :
    decideTableau Γ A = searchTableauClosed (initialList Γ A)
      (initialList Γ A) (subset_signedGenClosure _) := by rfl

/-- Soundness and completeness of `decideTableau` with respect to `TableauProves`. -/
theorem decideTableau_eq_true_iff_tableauProves [DecidableEq α]
    (Γ : List (Formula α)) (A : Formula α) :
    decideTableau Γ A = true ↔ TableauProves {B | B ∈ Γ} A := by
  rw [decideTableau_def, searchTableauClosed_eq_true_iff, tableauProves_iff]
  exact ⟨exists_tableau_cast (P := Tableau.IsClosed) (setOf_initialList_eq Γ A),
    exists_tableau_cast (P := Tableau.IsClosed) (setOf_initialList_eq Γ A).symm⟩

/-- Refutation equivalence for `decideTableau` with respect to `TableauProves`. -/
theorem decideTableau_eq_false_iff_not_tableauProves [DecidableEq α]
    (Γ : List (Formula α)) (A : Formula α) :
    decideTableau Γ A = false ↔ ¬ TableauProves {B | B ∈ Γ} A := by
  rw [Bool.eq_false_iff, ne_eq, decideTableau_eq_true_iff_tableauProves]

/-- Soundness and completeness of `decideTableau` with respect to `SemanticEntails`. -/
theorem decideTableau_eq_true_iff_semanticEntails [DecidableEq α]
    (Γ : List (Formula α)) (A : Formula α) :
    decideTableau Γ A = true ↔ SemanticEntails {B | B ∈ Γ} A := by
  rw [decideTableau_eq_true_iff_tableauProves, tableauProves_iff_semanticEntails]

/-- Refutation equivalence for `decideTableau` with respect to `SemanticEntails`. -/
theorem decideTableau_eq_false_iff_not_semanticEntails [DecidableEq α]
    (Γ : List (Formula α)) (A : Formula α) :
    decideTableau Γ A = false ↔ ¬ SemanticEntails {B | B ∈ Γ} A := by
  rw [Bool.eq_false_iff, ne_eq, decideTableau_eq_true_iff_semanticEntails]

/-- Computable `Decidable` instance for tableau provability from a list of premises. -/
instance decidable_tableauProves_list [DecidableEq α] (Γ : List (Formula α)) (A : Formula α) :
    Decidable (TableauProves {B | B ∈ Γ} A) :=
  decidable_of_iff (decideTableau Γ A = true) (decideTableau_eq_true_iff_tableauProves Γ A)

/-- Computable `Decidable` instance for semantic consequence from a list of premises. -/
instance decidable_semanticEntails_list [DecidableEq α] (Γ : List (Formula α)) (A : Formula α) :
    Decidable (SemanticEntails {B | B ∈ Γ} A) :=
  decidable_of_iff (decideTableau Γ A = true) (decideTableau_eq_true_iff_semanticEntails Γ A)

private theorem setOf_nil_eq_empty :
    ({B : Formula α | B ∈ ([] : List (Formula α))} : Set (Formula α)) = ∅ := by ext B; simp

/-- Computable `Decidable` instance for tableau validity (`∅ ⊢ A`). -/
instance decidable_tableauProves_empty [DecidableEq α] (A : Formula α) :
    Decidable (TableauProves (∅ : Set (Formula α)) A) :=
  decidable_of_iff (decideTableau ([] : List (Formula α)) A = true)
    (by rw [decideTableau_eq_true_iff_tableauProves, setOf_nil_eq_empty])

/-- Computable `Decidable` instance for semantic validity (`∅ ⊨ A`). -/
instance decidable_semanticEntails_empty [DecidableEq α] (A : Formula α) :
    Decidable (SemanticEntails (∅ : Set (Formula α)) A) :=
  decidable_of_iff (decideTableau ([] : List (Formula α)) A = true)
    (by rw [decideTableau_eq_true_iff_semanticEntails, setOf_nil_eq_empty])

end DecisionProcedure

section FinsetDecidability

variable {α : Type u}

private theorem setOf_toList_eq_coe (Γ : Finset (Formula α)) :
    {B | B ∈ Γ.toList} = (Γ : Set (Formula α)) := by ext B; simp

/-- Any finite set `Γ : Finset (Formula α)` is represented by a list `L` on which `decideTableau`
decides `TableauProves (Γ : Set (Formula α)) A`. -/
theorem exists_list_decideTableau_iff_tableauProves [DecidableEq α]
    (Γ : Finset (Formula α)) (A : Formula α) :
    ∃ L : List (Formula α), {B | B ∈ L} = (Γ : Set (Formula α)) ∧
      (decideTableau L A = true ↔ TableauProves (Γ : Set (Formula α)) A) :=
  ⟨Γ.toList, setOf_toList_eq_coe Γ,
    by rw [decideTableau_eq_true_iff_tableauProves, setOf_toList_eq_coe]⟩

/-- Noncomputable `Decidable` instance for tableau provability from a `Finset` of premises via
`Finset.toList` and `decideTableau`. -/
noncomputable instance decidable_tableauProves_finset [DecidableEq α]
    (Γ : Finset (Formula α)) (A : Formula α) :
    Decidable (TableauProves (Γ : Set (Formula α)) A) :=
  decidable_of_iff (decideTableau Γ.toList A = true)
    (by rw [decideTableau_eq_true_iff_tableauProves, setOf_toList_eq_coe])

/-- Noncomputable `Decidable` instance for semantic consequence from a `Finset` of premises via
`Finset.toList` and `decideTableau`. -/
noncomputable instance decidable_semanticEntails_finset [DecidableEq α]
    (Γ : Finset (Formula α)) (A : Formula α) :
    Decidable (SemanticEntails (Γ : Set (Formula α)) A) :=
  decidable_of_iff (decideTableau Γ.toList A = true)
    (by rw [decideTableau_eq_true_iff_semanticEntails, setOf_toList_eq_coe])

/-- Decidability of tableau provability `Γ ⊢ A` for any finite premise set `Γ`. -/
theorem decidable_tableauProves_of_finite {Γ : Set (Formula α)}
    (hΓ : Γ.Finite) (A : Formula α) : Nonempty (Decidable (TableauProves Γ A)) := by
  classical
  rcases hΓ.exists_finset_coe with ⟨Δ, rfl⟩; exact ⟨inferInstance⟩

/-- Decidability of semantic consequence `Γ ⊨ A` for any finite premise set `Γ`. -/
theorem decidable_semanticEntails_of_finite {Γ : Set (Formula α)}
    (hΓ : Γ.Finite) (A : Formula α) : Nonempty (Decidable (SemanticEntails Γ A)) := by
  classical
  rcases hΓ.exists_finset_coe with ⟨Δ, rfl⟩; exact ⟨inferInstance⟩

end FinsetDecidability

end Papers.arxiv_2412_10588
