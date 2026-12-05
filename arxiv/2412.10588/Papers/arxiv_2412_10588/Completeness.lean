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

public import Papers.arxiv_2412_10588.Termination

/-!
# Completeness of Analytic Tableaux for $LET_F$

This module formalizes the completeness theorem for the signed analytic tableau system of the
logic of evidence and truth $LET_F$, together with the induced semi-valuation on an open
terminated branch, the induced $LET_F$-valuation constructed by structural induction on formula
complexity, and the remark explaining why triples $\{1(F), 1(\neg F), 1(\circ F)\}$ need not be
added as an extra branch-closure condition.

## Main declarations

- `not_branchSatisfiable_of_one_neg_cons`, `not_one_neg_cons_of_open_terminated`,
  `isClosed_rule11_of_one_neg`, `exists_isClosed_tableau_rule11_of_one_neg_cons`:
  unsatisfiability of $\{1(F), 1(\neg F), 1(\circ F)\}$ and automatic closure of both branches of
  Rule 11 when $1(F)$ and $1(\neg F)$ are present.
- `inducedSemiValuation`, `inducedSemiValuation_def`: semi-valuation induced by a branch on
  literals, classicality/non-classicality formulas, and their weak negations.
- `inducedValuation`, `inducedValuation_def`, `isLETFValuation_inducedValuation`,
  `inducedValuation_eq_true_of_one_mem`, `inducedValuation_eq_false_of_zero_mem`,
  `inducedValuation_branchSatisfiedBy`, `exists_branchSatisfiedBy_of_open_terminated`,
  `branchSatisfiable_of_open_terminated`: valuation induced by an open terminated branch.
- `completeness_of_finite`, `completeness`, `not_semanticEntails_of_not_tableauProves`,
  `tableauProves_iff_semanticEntails`, `not_tableauProves_iff_branchSatisfiable_initialSet`:
  strong completeness and equivalence between tableau provability $\Gamma \vdash A$ and semantic
  consequence $\Gamma \vDash A$.

## Source correspondence

- `letf.tableaux.final.tex`:
  - Section 4.1, lines 674–678: `not_branchSatisfiable_of_one_neg_cons`,
    `not_one_neg_cons_of_open_terminated`, `isClosed_rule11_of_one_neg`,
    `exists_isClosed_tableau_rule11_of_one_neg_cons`.
  - Section 4.2, `\label{semi.val}`: `inducedSemiValuation` and its
    clause evaluation lemmas.
  - Section 4.2, `\label{induced.val}`: `inducedValuation`, `isLETFValuation_inducedValuation`,
    `inducedValuation_eq_true_of_one_mem`, `inducedValuation_eq_false_of_zero_mem`,
    `inducedValuation_branchSatisfiedBy`, `exists_branchSatisfiedBy_of_open_terminated`.
  - Section 4.2, `\label{completeness.th}`: `completeness_of_finite`, `completeness`,
    `not_semanticEntails_of_not_tableauProves`, `tableauProves_iff_semanticEntails`.
-/

public section

namespace Papers.arxiv_2412_10588

universe u

section ConsistencyRemark

variable {α : Type u}

/-- A branch containing `1(F)`, `1(¬ F)`, and `1(◦ F)` cannot be $LET_F$-satisfiable. -/
theorem not_branchSatisfiable_of_one_neg_cons {b : Set (SignedFormula α)} {F : Formula α}
    (hF : .one F ∈ b) (hnF : .one (.neg F) ∈ b) (hcF : .one (.cons F) ∈ b) :
    ¬ BranchSatisfiable b := by
  rintro ⟨v, hsat⟩
  rcases branchSatisfiedBy_iff.mp hsat with ⟨hv, h1, _⟩
  have heq := hv.cons_imp (h1 _ hcF)
  rw [h1 _ hF, h1 _ hnF] at heq
  exact absurd heq (by decide)

/-- An open terminated branch cannot simultaneously contain `1(F)`, `1(¬ F)`, and `1(◦ F)`. -/
theorem not_one_neg_cons_of_open_terminated {b : Set (SignedFormula α)}
    (hopen : ¬ BranchClosed b) (hterm : ¬ HasApplicableRule b) {F : Formula α} :
    ¬ (.one F ∈ b ∧ .one (.neg F) ∈ b ∧ .one (.cons F) ∈ b) := by
  rintro ⟨hF, hnF, hcF⟩
  have hprem : (BranchRule.rule11 F).premise ∈ b := by
    simpa only [BranchRule.premise_rule11] using hcF
  rcases forall_mem_left_or_right_of_not_hasApplicableRule hopen hterm hprem with hleft | hright
  · have hz : .zero (.neg F) ∈ b := hleft (.zero (.neg F)) (by simp)
    exact hopen (branchClosed_iff.mpr ⟨.neg F, hnF, hz⟩)
  · have hz : .zero F ∈ b := hright (.zero F) (by simp)
    exact hopen (branchClosed_iff.mpr ⟨F, hF, hz⟩)

/-- Whenever `1(F)` and `1(¬ F)` belong to a branch `b`, both child branches produced by Rule 11
for `F` are closed. -/
theorem isClosed_rule11_of_one_neg {b : Set (SignedFormula α)} {F : Formula α}
    (hF : .one F ∈ b) (hnF : .one (.neg F) ∈ b) :
    BranchClosed (addSigned b (BranchRule.rule11 F).leftConclusions) ∧
      BranchClosed (addSigned b (BranchRule.rule11 F).rightConclusions) := by
  refine ⟨branchClosed_iff.mpr ⟨.neg F, ?_, ?_⟩, branchClosed_iff.mpr ⟨F, ?_, ?_⟩⟩
  · exact subset_addSigned b _ hnF
  · exact (mem_addSigned_iff _ _ _).mpr (Or.inr (by simp))
  · exact subset_addSigned b _ hF
  · exact (mem_addSigned_iff _ _ _).mpr (Or.inr (by simp))

/-- Any branch containing `1(F)`, `1(¬ F)`, and `1(◦ F)` admits a closed tableau (via Rule 11 if
not already closed). -/
theorem exists_isClosed_tableau_rule11_of_one_neg_cons {b : Set (SignedFormula α)}
    {F : Formula α} (hF : .one F ∈ b) (hnF : .one (.neg F) ∈ b)
    (hcF : .one (.cons F) ∈ b) :
    ∃ T : Tableau b, T.IsClosed := by
  by_cases hcl : BranchClosed b
  · exact ⟨.leaf b, hcl⟩
  · have hnz : .zero (.neg F) ∉ b := fun h ↦ hcl (branchClosed_iff.mpr ⟨.neg F, hnF, h⟩)
    have hfz : .zero F ∉ b := fun h ↦ hcl (branchClosed_iff.mpr ⟨F, hF, h⟩)
    have hprem : (BranchRule.rule11 F).premise ∈ b := by
      simpa only [BranchRule.premise_rule11] using hcF
    have hleft : ∃ x ∈ (BranchRule.rule11 F).leftConclusions, x ∉ b :=
      ⟨.zero (.neg F), by simp, hnz⟩
    have hright : ∃ x ∈ (BranchRule.rule11 F).rightConclusions, x ∉ b :=
      ⟨.zero F, by simp, hfz⟩
    have hboth := isClosed_rule11_of_one_neg hF hnF
    refine ⟨.branch (.rule11 F) hprem hleft hright (.leaf _) (.leaf _), ?_⟩
    rw [Tableau.isClosed_branch, Tableau.isClosed_leaf, Tableau.isClosed_leaf]
    exact hboth

end ConsistencyRemark

section InducedSemiValuation

variable {α : Type u}

/-- **Semi-valuation induced by a branch `b`**: assigns `true` to literals `l` with `1(l) ∈ b`
and `false` otherwise, sets `s(◦ A) = true` and `s(• A) = false` iff `1(◦ A) ∈ b`, and sets
`s(¬ ◦ A) = true` iff `1(¬ ◦ A) ∈ b` and `s(¬ • A) = true` iff `1(¬ • A) ∈ b`. -/
noncomputable def inducedSemiValuation (b : Set (SignedFormula α)) : Formula α → Bool
  | .atom p => @decide (.one (.atom p) ∈ b) (Classical.propDecidable _)
  | .cons A => @decide (.one (.cons A) ∈ b) (Classical.propDecidable _)
  | .incon A => !(@decide (.one (.cons A) ∈ b) (Classical.propDecidable _))
  | .neg (.atom p) => @decide (.one (.neg (.atom p)) ∈ b) (Classical.propDecidable _)
  | .neg (.cons A) => @decide (.one (.neg (.cons A)) ∈ b) (Classical.propDecidable _)
  | .neg (.incon A) => @decide (.one (.neg (.incon A)) ∈ b) (Classical.propDecidable _)
  | _ => false

/-- Definitional expansion of `inducedSemiValuation`. -/
lemma inducedSemiValuation_def (b : Set (SignedFormula α)) (F : Formula α) :
    inducedSemiValuation b F = match F with
      | .atom p => @decide (.one (.atom p) ∈ b) (Classical.propDecidable _)
      | .cons A => @decide (.one (.cons A) ∈ b) (Classical.propDecidable _)
      | .incon A => !(@decide (.one (.cons A) ∈ b) (Classical.propDecidable _))
      | .neg (.atom p) => @decide (.one (.neg (.atom p)) ∈ b) (Classical.propDecidable _)
      | .neg (.cons A) => @decide (.one (.neg (.cons A)) ∈ b) (Classical.propDecidable _)
      | .neg (.incon A) => @decide (.one (.neg (.incon A)) ∈ b) (Classical.propDecidable _)
      | _ => false := by
  cases F with
  | atom _ | cons _ | incon _ | and _ _ | or _ _ => rfl
  | neg A => cases A <;> rfl

/-- Evaluation of `inducedSemiValuation` on an atomic formula `p`. -/
@[simp, grind =] theorem inducedSemiValuation_atom (b : Set (SignedFormula α)) (p : α) :
    inducedSemiValuation b (.atom p) =
      @decide (.one (.atom p) ∈ b) (Classical.propDecidable _) := by
  rfl

/-- Evaluation of `inducedSemiValuation` on a negated atom `¬ p`. -/
@[simp, grind =] theorem inducedSemiValuation_neg_atom (b : Set (SignedFormula α)) (p : α) :
    inducedSemiValuation b (.neg (.atom p)) =
      @decide (.one (.neg (.atom p)) ∈ b) (Classical.propDecidable _) := by
  rfl

/-- Evaluation of `inducedSemiValuation` on `◦ A`. -/
@[simp, grind =] theorem inducedSemiValuation_cons (b : Set (SignedFormula α)) (A : Formula α) :
    inducedSemiValuation b (.cons A) =
      @decide (.one (.cons A) ∈ b) (Classical.propDecidable _) := by
  rfl

/-- Evaluation of `inducedSemiValuation` on `• A`. -/
@[simp, grind =] theorem inducedSemiValuation_incon (b : Set (SignedFormula α)) (A : Formula α) :
    inducedSemiValuation b (.incon A) =
      !(@decide (.one (.cons A) ∈ b) (Classical.propDecidable _)) := by
  rfl

/-- Evaluation of `inducedSemiValuation` on `¬ ◦ A`. -/
@[simp, grind =] theorem inducedSemiValuation_neg_cons (b : Set (SignedFormula α))
    (A : Formula α) :
    inducedSemiValuation b (.neg (.cons A)) =
      @decide (.one (.neg (.cons A)) ∈ b) (Classical.propDecidable _) := by
  rfl

/-- Evaluation of `inducedSemiValuation` on `¬ • A`. -/
@[simp, grind =] theorem inducedSemiValuation_neg_incon (b : Set (SignedFormula α))
    (A : Formula α) :
    inducedSemiValuation b (.neg (.incon A)) =
      @decide (.one (.neg (.incon A)) ∈ b) (Classical.propDecidable _) := by
  rfl

/-- Evaluation of `inducedSemiValuation` on a conjunction (default `false`). -/
@[simp, grind =] theorem inducedSemiValuation_and (b : Set (SignedFormula α))
    (A B : Formula α) : inducedSemiValuation b (.and A B) = false := by rfl

/-- Evaluation of `inducedSemiValuation` on a disjunction (default `false`). -/
@[simp, grind =] theorem inducedSemiValuation_or (b : Set (SignedFormula α))
    (A B : Formula α) : inducedSemiValuation b (.or A B) = false := by rfl

/-- Evaluation of `inducedSemiValuation` on `¬ (A ∧ B)` (default `false`). -/
@[simp, grind =] theorem inducedSemiValuation_neg_and (b : Set (SignedFormula α))
    (A B : Formula α) : inducedSemiValuation b (.neg (.and A B)) = false := by rfl

/-- Evaluation of `inducedSemiValuation` on `¬ (A ∨ B)` (default `false`). -/
@[simp, grind =] theorem inducedSemiValuation_neg_or (b : Set (SignedFormula α))
    (A B : Formula α) : inducedSemiValuation b (.neg (.or A B)) = false := by rfl

/-- Evaluation of `inducedSemiValuation` on `¬ ¬ A` (default `false`). -/
@[simp, grind =] theorem inducedSemiValuation_neg_neg (b : Set (SignedFormula α))
    (A : Formula α) : inducedSemiValuation b (.neg (.neg A)) = false := by rfl

/-- On any literal `l`, `inducedSemiValuation b l` decides `1(l) ∈ b`. -/
theorem inducedSemiValuation_eq_decide_of_isLiteral {b : Set (SignedFormula α)} {l : Formula α}
    (hl : l.IsLiteral) :
    inducedSemiValuation b l = @decide (.one l ∈ b) (Classical.propDecidable _) := by
  rcases Formula.isLiteral_iff.mp hl with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · exact inducedSemiValuation_atom b p
  · exact inducedSemiValuation_neg_atom b p

/-- Clause 1 of the induced semi-valuation: for literal `l` with `1(l) ∈ b`, `s(l) = 1`. -/
theorem inducedSemiValuation_eq_true_of_isLiteral {b : Set (SignedFormula α)} {l : Formula α}
    (hl : l.IsLiteral) (hmem : .one l ∈ b) :
    inducedSemiValuation b l = true := by
  classical
  rw [inducedSemiValuation_eq_decide_of_isLiteral hl, decide_eq_true hmem]

/-- Clause 2 of the induced semi-valuation: for literal `l` with `1(l) ∉ b`, `s(l) = 0`. -/
theorem inducedSemiValuation_eq_false_of_isLiteral {b : Set (SignedFormula α)} {l : Formula α}
    (hl : l.IsLiteral) (hnot : .one l ∉ b) :
    inducedSemiValuation b l = false := by
  classical
  rw [inducedSemiValuation_eq_decide_of_isLiteral hl, decide_eq_false hnot]

/-- Clause 3 of the induced semi-valuation: if `1(◦ A) ∈ b`, `s(◦ A) = 1` and `s(• A) = 0`. -/
theorem inducedSemiValuation_cons_incon_of_mem {b : Set (SignedFormula α)} {A : Formula α}
    (hmem : .one (.cons A) ∈ b) :
    inducedSemiValuation b (.cons A) = true ∧ inducedSemiValuation b (.incon A) = false := by
  simp [hmem]

/-- Clause 4 of the induced semi-valuation: if `1(◦ A) ∉ b`, `s(◦ A) = 0` and `s(• A) = 1`. -/
theorem inducedSemiValuation_cons_incon_of_notMem {b : Set (SignedFormula α)} {A : Formula α}
    (hnot : .one (.cons A) ∉ b) :
    inducedSemiValuation b (.cons A) = false ∧ inducedSemiValuation b (.incon A) = true := by
  simp [hnot]

/-- Clause 5 of the induced semi-valuation: `s(¬ ◦ A) = 1 ↔ 1(¬ ◦ A) ∈ b`. -/
theorem inducedSemiValuation_neg_cons_eq_true_iff {b : Set (SignedFormula α)} {A : Formula α} :
    inducedSemiValuation b (.neg (.cons A)) = true ↔ .one (.neg (.cons A)) ∈ b := by
  simp

/-- Clause 6 of the induced semi-valuation: `s(¬ • A) = 1 ↔ 1(¬ • A) ∈ b`. -/
theorem inducedSemiValuation_neg_incon_eq_true_iff {b : Set (SignedFormula α)} {A : Formula α} :
    inducedSemiValuation b (.neg (.incon A)) = true ↔ .one (.neg (.incon A)) ∈ b := by
  simp

end InducedSemiValuation

section InducedValuation

variable {α : Type u}

/-- **$LET_F$-valuation induced by a branch `b`**: extends `inducedSemiValuation b` across all
compound formulas by structural recursion on complexity via `mkLETFValuation`. -/
noncomputable def inducedValuation (b : Set (SignedFormula α)) : Formula α → Bool :=
  mkLETFValuation
    (fun p ↦ inducedSemiValuation b (.atom p))
    (fun p ↦ inducedSemiValuation b (.neg (.atom p)))
    (fun A ↦ inducedSemiValuation b (.cons A))
    (fun A ↦ inducedSemiValuation b (.neg (.cons A)))
    (fun A ↦ inducedSemiValuation b (.neg (.incon A)))

/-- Definitional expansion of `inducedValuation`. -/
lemma inducedValuation_def (b : Set (SignedFormula α)) :
    inducedValuation b =
      mkLETFValuation
        (fun p ↦ inducedSemiValuation b (.atom p))
        (fun p ↦ inducedSemiValuation b (.neg (.atom p)))
        (fun A ↦ inducedSemiValuation b (.cons A))
        (fun A ↦ inducedSemiValuation b (.neg (.cons A)))
        (fun A ↦ inducedSemiValuation b (.neg (.incon A))) := by
  rfl

/-- For every branch `b`, `inducedValuation b` is a valid $LET_F$-valuation. -/
theorem isLETFValuation_inducedValuation (b : Set (SignedFormula α)) :
    IsLETFValuation (inducedValuation b) := by
  rw [inducedValuation_def]
  exact isLETFValuation_mkLETFValuation _ _ _ _ _

/-- Evaluation of `inducedValuation` on an atom `p`. -/
@[simp, grind =] theorem inducedValuation_atom (b : Set (SignedFormula α)) (p : α) :
    inducedValuation b (.atom p) =
      @decide (.one (.atom p) ∈ b) (Classical.propDecidable _) := by
  rw [inducedValuation_def, mkLETFValuation_atom, inducedSemiValuation_atom]

/-- Evaluation of `inducedValuation` on a negated atom `¬ p`. -/
@[simp, grind =] theorem inducedValuation_neg_atom (b : Set (SignedFormula α)) (p : α) :
    inducedValuation b (.neg (.atom p)) =
      @decide (.one (.neg (.atom p)) ∈ b) (Classical.propDecidable _) := by
  rw [inducedValuation_def, mkLETFValuation_neg_atom, inducedSemiValuation_neg_atom]

/-- Evaluation of `inducedValuation` on `¬ ◦ A`. -/
@[simp, grind =] theorem inducedValuation_neg_cons (b : Set (SignedFormula α)) (A : Formula α) :
    inducedValuation b (.neg (.cons A)) =
      @decide (.one (.neg (.cons A)) ∈ b) (Classical.propDecidable _) := by
  rw [inducedValuation_def, mkLETFValuation_neg_cons, inducedSemiValuation_neg_cons]

/-- Evaluation of `inducedValuation` on `¬ • A`. -/
@[simp, grind =] theorem inducedValuation_neg_incon (b : Set (SignedFormula α)) (A : Formula α) :
    inducedValuation b (.neg (.incon A)) =
      @decide (.one (.neg (.incon A)) ∈ b) (Classical.propDecidable _) := by
  rw [inducedValuation_def, mkLETFValuation_neg_incon, inducedSemiValuation_neg_incon]

/-- Evaluation of `inducedValuation` on a conjunction `A ∧ B`. -/
@[simp, grind =] theorem inducedValuation_and (b : Set (SignedFormula α)) (A B : Formula α) :
    inducedValuation b (.and A B) = (inducedValuation b A && inducedValuation b B) :=
  (isLETFValuation_inducedValuation b).and_eq A B

/-- Evaluation of `inducedValuation` on a disjunction `A ∨ B`. -/
@[simp, grind =] theorem inducedValuation_or (b : Set (SignedFormula α)) (A B : Formula α) :
    inducedValuation b (.or A B) = (inducedValuation b A || inducedValuation b B) :=
  (isLETFValuation_inducedValuation b).or_eq A B

/-- Evaluation of `inducedValuation` on `¬ (A ∧ B)`. -/
@[simp, grind =] theorem inducedValuation_neg_and (b : Set (SignedFormula α))
    (A B : Formula α) :
    inducedValuation b (.neg (.and A B)) =
      (inducedValuation b (.neg A) || inducedValuation b (.neg B)) :=
  (isLETFValuation_inducedValuation b).neg_and_eq A B

/-- Evaluation of `inducedValuation` on `¬ (A ∨ B)`. -/
@[simp, grind =] theorem inducedValuation_neg_or (b : Set (SignedFormula α))
    (A B : Formula α) :
    inducedValuation b (.neg (.or A B)) =
      (inducedValuation b (.neg A) && inducedValuation b (.neg B)) :=
  (isLETFValuation_inducedValuation b).neg_or_eq A B

/-- Evaluation of `inducedValuation` on `¬ ¬ A`. -/
@[simp, grind =] theorem inducedValuation_neg_neg (b : Set (SignedFormula α)) (A : Formula α) :
    inducedValuation b (.neg (.neg A)) = inducedValuation b A :=
  (isLETFValuation_inducedValuation b).neg_neg_eq A

/-- Evaluation of `inducedValuation` on `• A` in terms of `◦ A`. -/
@[simp, grind =] theorem inducedValuation_incon_apply (b : Set (SignedFormula α))
    (A : Formula α) :
    inducedValuation b (.incon A) = !(inducedValuation b (.cons A)) :=
  (isLETFValuation_inducedValuation b).incon_eq A

/-- Raw recursive equation for `inducedValuation` on `◦ A`. -/
theorem inducedValuation_cons_apply (b : Set (SignedFormula α)) (A : Formula α) :
    inducedValuation b (.cons A) =
      (@decide (.one (.cons A) ∈ b) (Classical.propDecidable _) &&
        (inducedValuation b A != inducedValuation b (.neg A))) := by
  rw [inducedValuation_def, mkLETFValuation_cons, inducedSemiValuation_cons]

/-- On any literal `l`, `inducedValuation b l` agrees with `inducedSemiValuation b l`. -/
theorem inducedValuation_eq_inducedSemiValuation_of_isLiteral {b : Set (SignedFormula α)}
    {l : Formula α} (hl : l.IsLiteral) :
    inducedValuation b l = inducedSemiValuation b l := by
  rcases Formula.isLiteral_iff.mp hl with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · simp
  · simp

private theorem inducedValuation_mem_aux {b : Set (SignedFormula α)}
    (hopen : ¬ BranchClosed b) (hterm : ¬ HasApplicableRule b) :
    ∀ (n : ℕ) (F : Formula α), F.complexity ≤ n →
      (.one F ∈ b → inducedValuation b F = true) ∧
      (.zero F ∈ b → inducedValuation b F = false) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro F hcomp
    cases F with
    | atom p =>
      constructor
      · intro h1; simp [h1]
      · intro h0
        have hnot : .one (.atom p) ∉ b :=
          fun h1 ↦ hopen (branchClosed_iff.mpr ⟨.atom p, h1, h0⟩)
        simp [hnot]
    | and A B =>
      simp only [Formula.complexity_and] at hcomp
      have ihA := ih A.complexity (by omega) A le_rfl
      have ihB := ih B.complexity (by omega) B le_rfl
      constructor
      · intro h1
        have hprem : (LinearRule.rule1 A B).premise ∈ b := by
          simpa only [LinearRule.premise_rule1] using h1
        have hall := forall_mem_conclusions_of_not_hasApplicableRule hopen hterm hprem
        have h1A := ihA.1 (hall (.one A) (by simp))
        have h1B := ihB.1 (hall (.one B) (by simp))
        simp [h1A, h1B]
      · intro h0
        have hprem : (BranchRule.rule2 A B).premise ∈ b := by
          simpa only [BranchRule.premise_rule2] using h0
        rcases forall_mem_left_or_right_of_not_hasApplicableRule hopen hterm hprem with hL | hR
        · have h0A := ihA.2 (hL (.zero A) (by simp))
          simp [h0A]
        · have h0B := ihB.2 (hR (.zero B) (by simp))
          simp [h0B]
    | or A B =>
      simp only [Formula.complexity_or] at hcomp
      have ihA := ih A.complexity (by omega) A le_rfl
      have ihB := ih B.complexity (by omega) B le_rfl
      constructor
      · intro h1
        have hprem : (BranchRule.rule5 A B).premise ∈ b := by
          simpa only [BranchRule.premise_rule5] using h1
        rcases forall_mem_left_or_right_of_not_hasApplicableRule hopen hterm hprem with hL | hR
        · have h1A := ihA.1 (hL (.one A) (by simp))
          simp [h1A]
        · have h1B := ihB.1 (hR (.one B) (by simp))
          simp [h1B]
      · intro h0
        have hprem : (LinearRule.rule6 A B).premise ∈ b := by
          simpa only [LinearRule.premise_rule6] using h0
        have hall := forall_mem_conclusions_of_not_hasApplicableRule hopen hterm hprem
        have h0A := ihA.2 (hall (.zero A) (by simp))
        have h0B := ihB.2 (hall (.zero B) (by simp))
        simp [h0A, h0B]
    | cons A =>
      simp only [Formula.complexity_cons] at hcomp
      have ihA := ih A.complexity (by omega) A le_rfl
      have ihnA := ih A.neg.complexity (by simp only [Formula.complexity_neg]; omega) A.neg le_rfl
      constructor
      · intro h1
        have hprem : (BranchRule.rule11 A).premise ∈ b := by
          simpa only [BranchRule.premise_rule11] using h1
        have hne : inducedValuation b A ≠ inducedValuation b (.neg A) := by
          rcases forall_mem_left_or_right_of_not_hasApplicableRule hopen hterm hprem with hL | hR
          · have h1A := ihA.1 (hL (.one A) (by simp))
            have h0nA := ihnA.2 (hL (.zero (.neg A)) (by simp))
            rw [h1A, h0nA]
            decide
          · have h0A := ihA.2 (hR (.zero A) (by simp))
            have h1nA := ihnA.1 (hR (.one (.neg A)) (by simp))
            rw [h0A, h1nA]
            decide
        rw [inducedValuation_cons_apply, decide_eq_true h1, bne_iff_ne.mpr hne, Bool.true_and]
      · intro h0
        have hnot : .one (.cons A) ∉ b :=
          fun h1 ↦ hopen (branchClosed_iff.mpr ⟨.cons A, h1, h0⟩)
        rw [inducedValuation_cons_apply, decide_eq_false hnot, Bool.false_and]
    | incon A =>
      simp only [Formula.complexity_incon] at hcomp
      have ihC := ih A.cons.complexity (by simp only [Formula.complexity_cons]; omega)
        A.cons le_rfl
      constructor
      · intro h1
        have hprem : (LinearRule.rule12 A).premise ∈ b := by
          simpa only [LinearRule.premise_rule12] using h1
        have hall := forall_mem_conclusions_of_not_hasApplicableRule hopen hterm hprem
        have h0C := ihC.2 (hall (.zero (.cons A)) (by simp))
        simp [h0C]
      · intro h0
        have hprem : (LinearRule.rule13 A).premise ∈ b := by
          simpa only [LinearRule.premise_rule13] using h0
        have hall := forall_mem_conclusions_of_not_hasApplicableRule hopen hterm hprem
        have h1C := ihC.1 (hall (.one (.cons A)) (by simp))
        simp [h1C]
    | neg A =>
      cases A with
      | atom p =>
        constructor
        · intro h1; simp [h1]
        · intro h0
          have hnot : .one (.neg (.atom p)) ∉ b :=
            fun h1 ↦ hopen (branchClosed_iff.mpr ⟨.neg (.atom p), h1, h0⟩)
          simp [hnot]
      | and B C =>
        simp only [Formula.complexity_neg, Formula.complexity_and] at hcomp
        have ihnB := ih B.neg.complexity (by simp only [Formula.complexity_neg]; omega)
          B.neg le_rfl
        have ihnC := ih C.neg.complexity (by simp only [Formula.complexity_neg]; omega)
          C.neg le_rfl
        constructor
        · intro h1
          have hprem : (BranchRule.rule3 B C).premise ∈ b := by
            simpa only [BranchRule.premise_rule3] using h1
          rcases forall_mem_left_or_right_of_not_hasApplicableRule hopen hterm hprem with hL | hR
          · have h1nB := ihnB.1 (hL (.one (.neg B)) (by simp))
            simp [h1nB]
          · have h1nC := ihnC.1 (hR (.one (.neg C)) (by simp))
            simp [h1nC]
        · intro h0
          have hprem : (LinearRule.rule4 B C).premise ∈ b := by
            simpa only [LinearRule.premise_rule4] using h0
          have hall := forall_mem_conclusions_of_not_hasApplicableRule hopen hterm hprem
          have h0nB := ihnB.2 (hall (.zero (.neg B)) (by simp))
          have h0nC := ihnC.2 (hall (.zero (.neg C)) (by simp))
          simp [h0nB, h0nC]
      | or B C =>
        simp only [Formula.complexity_neg, Formula.complexity_or] at hcomp
        have ihnB := ih B.neg.complexity (by simp only [Formula.complexity_neg]; omega)
          B.neg le_rfl
        have ihnC := ih C.neg.complexity (by simp only [Formula.complexity_neg]; omega)
          C.neg le_rfl
        constructor
        · intro h1
          have hprem : (LinearRule.rule7 B C).premise ∈ b := by
            simpa only [LinearRule.premise_rule7] using h1
          have hall := forall_mem_conclusions_of_not_hasApplicableRule hopen hterm hprem
          have h1nB := ihnB.1 (hall (.one (.neg B)) (by simp))
          have h1nC := ihnC.1 (hall (.one (.neg C)) (by simp))
          simp [h1nB, h1nC]
        · intro h0
          have hprem : (BranchRule.rule8 B C).premise ∈ b := by
            simpa only [BranchRule.premise_rule8] using h0
          rcases forall_mem_left_or_right_of_not_hasApplicableRule hopen hterm hprem with hL | hR
          · have h0nB := ihnB.2 (hL (.zero (.neg B)) (by simp))
            simp [h0nB]
          · have h0nC := ihnC.2 (hR (.zero (.neg C)) (by simp))
            simp [h0nC]
      | neg B =>
        simp only [Formula.complexity_neg] at hcomp
        have ihB := ih B.complexity (by omega) B le_rfl
        constructor
        · intro h1
          have hprem : (LinearRule.rule9 B).premise ∈ b := by
            simpa only [LinearRule.premise_rule9] using h1
          have hall := forall_mem_conclusions_of_not_hasApplicableRule hopen hterm hprem
          have h1B := ihB.1 (hall (.one B) (by simp))
          simp [h1B]
        · intro h0
          have hprem : (LinearRule.rule10 B).premise ∈ b := by
            simpa only [LinearRule.premise_rule10] using h0
          have hall := forall_mem_conclusions_of_not_hasApplicableRule hopen hterm hprem
          have h0B := ihB.2 (hall (.zero B) (by simp))
          simp [h0B]
      | cons B =>
        constructor
        · intro h1; simp [h1]
        · intro h0
          have hnot : .one (.neg (.cons B)) ∉ b :=
            fun h1 ↦ hopen (branchClosed_iff.mpr ⟨.neg (.cons B), h1, h0⟩)
          simp [hnot]
      | incon B =>
        constructor
        · intro h1; simp [h1]
        · intro h0
          have hnot : .one (.neg (.incon B)) ∉ b :=
            fun h1 ↦ hopen (branchClosed_iff.mpr ⟨.neg (.incon B), h1, h0⟩)
          simp [hnot]

/-- On an open terminated branch `b`, if `1(F) ∈ b`, then `inducedValuation b F = true`. -/
theorem inducedValuation_eq_true_of_one_mem {b : Set (SignedFormula α)}
    (hopen : ¬ BranchClosed b) (hterm : ¬ HasApplicableRule b) {F : Formula α}
    (h1 : .one F ∈ b) :
    inducedValuation b F = true :=
  (inducedValuation_mem_aux hopen hterm F.complexity F le_rfl).1 h1

/-- On an open terminated branch `b`, if `0(F) ∈ b`, then `inducedValuation b F = false`. -/
theorem inducedValuation_eq_false_of_zero_mem {b : Set (SignedFormula α)}
    (hopen : ¬ BranchClosed b) (hterm : ¬ HasApplicableRule b) {F : Formula α}
    (h0 : .zero F ∈ b) :
    inducedValuation b F = false :=
  (inducedValuation_mem_aux hopen hterm F.complexity F le_rfl).2 h0

/-- On an open terminated branch `b`, `inducedValuation b (◦ A) = decide (1(◦ A) ∈ b)`. -/
theorem inducedValuation_cons {b : Set (SignedFormula α)}
    (hopen : ¬ BranchClosed b) (hterm : ¬ HasApplicableRule b) (A : Formula α) :
    inducedValuation b (.cons A) =
      @decide (.one (.cons A) ∈ b) (Classical.propDecidable _) := by
  classical
  by_cases h1 : .one (.cons A) ∈ b
  · rw [inducedValuation_eq_true_of_one_mem hopen hterm h1, decide_eq_true h1]
  · rw [inducedValuation_cons_apply, decide_eq_false h1, Bool.false_and]

/-- On an open terminated branch `b`, `inducedValuation b (◦ A) = true ↔ 1(◦ A) ∈ b`. -/
theorem inducedValuation_cons_eq_true_iff {b : Set (SignedFormula α)}
    (hopen : ¬ BranchClosed b) (hterm : ¬ HasApplicableRule b) (A : Formula α) :
    inducedValuation b (.cons A) = true ↔ .one (.cons A) ∈ b := by
  classical
  rw [inducedValuation_cons hopen hterm A, decide_eq_true_eq]

/-- On an open terminated branch `b`, `inducedValuation b (• A) = !decide (1(◦ A) ∈ b)`. -/
theorem inducedValuation_incon {b : Set (SignedFormula α)}
    (hopen : ¬ BranchClosed b) (hterm : ¬ HasApplicableRule b) (A : Formula α) :
    inducedValuation b (.incon A) =
      !(@decide (.one (.cons A) ∈ b) (Classical.propDecidable _)) := by
  rw [inducedValuation_incon_apply, inducedValuation_cons hopen hterm A]

/-- On an open terminated branch `b`, `inducedValuation b (• A) = true ↔ 1(◦ A) ∉ b`. -/
theorem inducedValuation_incon_eq_true_iff {b : Set (SignedFormula α)}
    (hopen : ¬ BranchClosed b) (hterm : ¬ HasApplicableRule b) (A : Formula α) :
    inducedValuation b (.incon A) = true ↔ .one (.cons A) ∉ b := by
  classical
  rw [inducedValuation_incon hopen hterm A, Bool.not_eq_true', decide_eq_false_iff_not]

/-- Every open terminated branch `b` is satisfied by `inducedValuation b`. -/
theorem inducedValuation_branchSatisfiedBy {b : Set (SignedFormula α)}
    (hopen : ¬ BranchClosed b) (hterm : ¬ HasApplicableRule b) :
    BranchSatisfiedBy (inducedValuation b) b :=
  branchSatisfiedBy_iff.mpr
    ⟨isLETFValuation_inducedValuation b,
      fun _ h1 ↦ inducedValuation_eq_true_of_one_mem hopen hterm h1,
      fun _ h0 ↦ inducedValuation_eq_false_of_zero_mem hopen hterm h0⟩

/-- Existence of a $LET_F$-valuation satisfying any open terminated branch `b`. -/
theorem exists_branchSatisfiedBy_of_open_terminated {b : Set (SignedFormula α)}
    (hopen : ¬ BranchClosed b) (hterm : ¬ HasApplicableRule b) :
    ∃ v : Formula α → Bool, BranchSatisfiedBy v b :=
  ⟨inducedValuation b, inducedValuation_branchSatisfiedBy hopen hterm⟩

/-- Every open terminated branch is $LET_F$-satisfiable. -/
theorem branchSatisfiable_of_open_terminated {b : Set (SignedFormula α)}
    (hopen : ¬ BranchClosed b) (hterm : ¬ HasApplicableRule b) :
    BranchSatisfiable b :=
  branchSatisfiable_iff.mpr (exists_branchSatisfiedBy_of_open_terminated hopen hterm)

end InducedValuation

section Completeness

variable {α : Type u}

/-- **Finite completeness** of $LET_F$-tableaux: if `Γ` is finite and `Γ ⊨ A`, then `Γ ⊢ A`. -/
theorem completeness_of_finite {Γ : Set (Formula α)} (hΓ : Γ.Finite) {A : Formula α}
    (h : SemanticEntails Γ A) : TableauProves Γ A := by
  by_contra hnot
  obtain ⟨T, hterm⟩ := exists_isTerminated_tableau_initialSet hΓ A
  have hnotcl : ¬ T.IsClosed := fun hcl ↦ hnot (tableauProves_iff.mpr ⟨T, hcl⟩)
  obtain ⟨b, hbmem, hopen, hnoapp⟩ := T.exists_open_terminated_branch hterm hnotcl
  have hsat : BranchSatisfiedBy (inducedValuation b) (initialSet Γ A) :=
    (inducedValuation_branchSatisfiedBy hopen hnoapp).mono (Tableau.subset_of_mem_branches hbmem)
  rcases branchSatisfiedBy_initialSet_iff.mp hsat with ⟨hv, hvΓ, hvA⟩
  have htrue : inducedValuation b A = true := h (inducedValuation b) hv hvΓ
  rw [htrue] at hvA
  exact Bool.true_eq_false_eq_False hvA

/-- **Strong completeness** of $LET_F$-tableaux: for any set of premises `Γ` and formula `A`, if
`Γ ⊨ A`, then `Γ ⊢ A`. -/
theorem completeness {Γ : Set (Formula α)} {A : Formula α} (h : SemanticEntails Γ A) :
    TableauProves Γ A := by
  obtain ⟨Δ, hsub, hΔ⟩ := semanticEntails_iff_exists_finset_subset.mp h
  exact tableauProves_mono hsub (completeness_of_finite Δ.finite_toSet hΔ)

/-- Contrapositive formulation of completeness: any unprovable sequent has a semantic
counterexample. -/
theorem not_semanticEntails_of_not_tableauProves {Γ : Set (Formula α)} {A : Formula α}
    (h : ¬ TableauProves Γ A) : ¬ SemanticEntails Γ A :=
  fun hs ↦ h (completeness hs)

/-- **Soundness and completeness** of $LET_F$-tableaux: `Γ ⊢ A` if and only if `Γ ⊨ A`. -/
theorem tableauProves_iff_semanticEntails {Γ : Set (Formula α)} {A : Formula α} :
    TableauProves Γ A ↔ SemanticEntails Γ A :=
  ⟨soundness, completeness⟩

/-- Unprovability characterization: `Γ ⊬ A` if and only if `initialSet Γ A` is
$LET_F$-satisfiable. -/
theorem not_tableauProves_iff_branchSatisfiable_initialSet {Γ : Set (Formula α)}
    {A : Formula α} :
    ¬ TableauProves Γ A ↔ BranchSatisfiable (initialSet Γ A) := by
  rw [tableauProves_iff_semanticEntails, ← not_branchSatisfiable_initialSet_iff, not_not]

end Completeness

end Papers.arxiv_2412_10588
