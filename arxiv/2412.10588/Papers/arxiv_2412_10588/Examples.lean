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

import Mathlib.Data.Set.Basic

/-!
# Worked Examples and Derived Properties of $LET_F$ Tableaux

This module formalizes the syntactic and semantic examples for the logic of evidence and truth
$LET_F$, together with classical propagation over $\{ \neg, \land, \lor \}$ (Fact 31 of
Rodrigues, Bueno-Soler, and Carnielli, 2020). All results are proved under standard Lean axioms.

## Main declarations

- `tableauProves_cons_incon`, `tableauProves_or_cons_incon`, `tableauProves_cons_and_neg`,
  `not_tableauProves_and_neg_atom`, `tableauProves_cons_or_neg`, `not_tableauProves_or_neg_atom`,
  `tableauProves_or_neg_incon`, `tableauProves_and_neg_incon`,
  `not_tableauProves_cons_or_neg_cons`, `not_tableauProves_cons_neg_cons_atom`:
  introductory inferential laws and non-provability examples.
- `botAtTableau`, `tableauProves_botAt`, `not_tableauProves_imp_atom`, `modusPonensTableau`,
  `tableauProves_cons_modusPonens`, `orConsInconTableau`: bottom particle, modus ponens recovery,
  and proofs by cases.
- `not_tableauProves_neg_cons_incon`, `not_tableauProves_incon_neg_cons`,
  `not_tableauProves_cons_neg_incon`, `not_tableauProves_neg_incon_cons`: non-equivalence of
  `¬ ◦ A` with `• A` and of `◦ A` with `¬ • A`.
- `tableauProves_sneg_explosion`, `tableauProves_or_wapprox`, `tableauProves_sneg_neg`,
  `tableauProves_neg_wapprox`, `not_tableauProves_wapprox_wapprox`, `not_tableauProves_sneg_or`:
  positive laws and double-negation / De Morgan failures for quasi-negations `∼` and `≈`.
- `Formula.IsClassicalFree`, `Formula.OccursAtom`,
  `isLETFValuation_classical_of_isClassicalFree`: classical propagation over `{¬, ∧, ∨}`.

## Source correspondence

- `letf.tableaux.final.tex`:
  - Section 1, items (1)–(6): `tableauProves_cons_incon`, `tableauProves_or_cons_incon`,
    `tableauProves_cons_and_neg`, `not_tableauProves_and_neg_atom`, `tableauProves_cons_or_neg`,
    `not_tableauProves_or_neg_atom`, `tableauProves_or_neg_incon`, `tableauProves_and_neg_incon`.
  - Section 3 (lines 526–528): `not_tableauProves_cons_or_neg_cons`,
    `not_tableauProves_cons_neg_cons_atom`.
  - Section 5:
    - Bottom particle (lines 1008–1088): `botAtTableau`, `isClosed_botAtTableau`,
      `tableauProves_botAt`, `semanticEntails_botAt`.
    - Recovering modus ponens (lines 1092–1156): `not_semanticEntails_imp_atom`,
      `not_tableauProves_imp_atom`, `modusPonensTableau`, `isClosed_modusPonensTableau`,
      `tableauProves_cons_modusPonens`, `semanticEntails_cons_modusPonens`.
    - Proofs by cases (`\label{ccc}`, lines 1165–1220): `orConsInconTableau`,
      `isClosed_orConsInconTableau`, `not_semanticEntails_cons_or_neg_cons`,
      `not_tableauProves_cons_or_neg_cons`.
    - Non-equivalence of `¬ ◦` and `•` (lines 1226–1261): `not_tableauProves_neg_cons_incon`,
      `not_tableauProves_incon_neg_cons`, `not_tableauProves_cons_neg_incon`,
      `not_tableauProves_neg_incon_cons`.
    - Quasi-negations (lines 1264–1376): `tableauProves_sneg_explosion`,
      `tableauProves_or_wapprox`, `tableauProves_sneg_neg`, `tableauProves_neg_wapprox`,
      `not_tableauProves_wapprox_wapprox`, `not_tableauProves_sneg_or`, and accompanying
      double-negation / De Morgan counterexamples.
    - Behavior of `◦` and `•` (`\label{ex.x}`, lines 1395–1451):
      `tableauProves_and_neg_incon_atom`, `not_tableauProves_incon_and_neg_atom`,
      `tableauProves_cons_or_neg_atom`, `not_tableauProves_or_neg_cons_atom`.
    - Propagation of classicality (lines 1454–1503): `not_tableauProves_cons_and`,
      `not_tableauProves_cons_neg`, `not_tableauProves_cons_or`,
      `not_branchSatisfiable_cons_and_neg`, `tableauProves_cons_and_neg_pair`,
      `Formula.IsClassicalFree`, `Formula.OccursAtom`,
      `isLETFValuation_classical_of_isClassicalFree`.

## Formalization Notes

None in the sections formalized here.
-/

public section

namespace Papers.arxiv_2412_10588

universe u

section Helpers

variable {α : Type u}

private theorem ne_of_complexity_lt {A B : Formula α} (h : A.complexity < B.complexity) :
    A ≠ B := fun heq ↦ by rw [heq] at h; exact Nat.lt_irrefl _ h

private theorem not_entails_mk {Γ : Set (Formula α)} {A : Formula α}
    (va vna : α → Bool) (fc vnc vni : Formula α → Bool)
    (hΓ : ∀ B ∈ Γ, mkLETFValuation va vna fc vnc vni B = true)
    (hA : mkLETFValuation va vna fc vnc vni A = false) :
    ¬ SemanticEntails Γ A :=
  fun h ↦ Bool.false_eq_true_eq_False (hA ▸ h _ (isLETFValuation_mkLETFValuation _ _ _ _ _) hΓ)

private theorem exists_closed_leaf {b : Set (SignedFormula α)} (F : Formula α)
    (h1 : .one F ∈ b) (h0 : .zero F ∈ b) : ∃ T : Tableau b, T.IsClosed :=
  ⟨.leaf b, (branchClosed_iff (b := b)).mpr ⟨F, h1, h0⟩⟩

private theorem exists_closed_of_linear {b : Set (SignedFormula α)} (r : LinearRule α)
    (hprem : r.premise ∈ b) (hnext : ∃ T : Tableau (addSigned b r.conclusions), T.IsClosed) :
    ∃ T : Tableau b, T.IsClosed := by
  classical
  obtain ⟨T, hT⟩ := hnext
  by_cases hall : ∀ x ∈ r.conclusions, x ∈ b
  · exact exists_isClosed_tableau_of_subset
      (addSigned_subset_of_forall Set.Subset.rfl hall) T hT
  · push Not at hall; exact ⟨.linear r hprem hall T, hT⟩

private theorem exists_closed_of_branch {b : Set (SignedFormula α)} (r : BranchRule α)
    (hprem : r.premise ∈ b)
    (hl : ∃ T : Tableau (addSigned b r.leftConclusions), T.IsClosed)
    (hr : ∃ T : Tableau (addSigned b r.rightConclusions), T.IsClosed) :
    ∃ T : Tableau b, T.IsClosed := by
  classical
  obtain ⟨TL, hTL⟩ := hl; obtain ⟨TR, hTR⟩ := hr
  by_cases hL : ∀ x ∈ r.leftConclusions, x ∈ b
  · exact exists_isClosed_tableau_of_subset
      (addSigned_subset_of_forall Set.Subset.rfl hL) TL hTL
  · push Not at hL
    by_cases hR : ∀ x ∈ r.rightConclusions, x ∈ b
    · exact exists_isClosed_tableau_of_subset
        (addSigned_subset_of_forall Set.Subset.rfl hR) TR hTR
    · push Not at hR; exact ⟨.branch r hprem hL hR TL TR, hTL, hTR⟩

private theorem classicalFlipVal_neg_eq {A : Formula α} {vnc vni : Formula α → Bool}
    (hnc : ∀ B : Formula α, B.complexity < A.complexity → vnc B = false)
    (hni : ∀ B : Formula α, B.complexity < A.complexity → vni B = true) :
    ∀ {F : Formula α}, F.complexity ≤ A.complexity →
      mkLETFValuation (fun _ ↦ true) (fun _ ↦ false) (fun _ ↦ true) vnc vni (.neg F) =
      !(mkLETFValuation (fun _ ↦ true) (fun _ ↦ false) (fun _ ↦ true) vnc vni F) := by
  intro F
  induction F with
  | atom _ => intro _; simp
  | and B C ihB ihC =>
    intro hFA; simp only [Formula.complexity_and] at hFA
    simp only [mkLETFValuation_neg_and, mkLETFValuation_and]
    rw [ihB (by omega), ihC (by omega), ← Bool.not_and]
  | or B C ihB ihC =>
    intro hFA; simp only [Formula.complexity_or] at hFA
    simp only [mkLETFValuation_neg_or, mkLETFValuation_or]
    rw [ihB (by omega), ihC (by omega), ← Bool.not_or]
  | neg B ihB =>
    intro hFA; simp only [Formula.complexity_neg] at hFA
    rw [mkLETFValuation_neg_neg, ihB (by omega), Bool.not_not]
  | cons B ihB =>
    intro hFA; simp only [Formula.complexity_cons] at hFA
    have hBA : B.complexity < A.complexity := by omega
    have hne : mkLETFValuation (fun _ ↦ true) (fun _ ↦ false) (fun _ ↦ true) vnc vni B ≠
        mkLETFValuation (fun _ ↦ true) (fun _ ↦ false) (fun _ ↦ true) vnc vni (.neg B) := by
      rw [ihB hBA.le]
      cases mkLETFValuation (fun _ ↦ true) (fun _ ↦ false) (fun _ ↦ true) vnc vni B <;> decide
    rw [mkLETFValuation_neg_cons, mkLETFValuation_cons_of_ne _ _ _ _ _ hne, hnc B hBA]; rfl
  | incon B ihB =>
    intro hFA; simp only [Formula.complexity_incon] at hFA
    have hBA : B.complexity < A.complexity := by omega
    have hne : mkLETFValuation (fun _ ↦ true) (fun _ ↦ false) (fun _ ↦ true) vnc vni B ≠
        mkLETFValuation (fun _ ↦ true) (fun _ ↦ false) (fun _ ↦ true) vnc vni (.neg B) := by
      rw [ihB hBA.le]
      cases mkLETFValuation (fun _ ↦ true) (fun _ ↦ false) (fun _ ↦ true) vnc vni B <;> decide
    rw [mkLETFValuation_neg_incon, mkLETFValuation_incon,
      mkLETFValuation_cons_of_ne _ _ _ _ _ hne, hni B hBA]; rfl

end Helpers

section SectionOneAndThree

variable {α : Type u}

/-- Gentle explosion for `◦` and `•`: `◦ A, • A ⊢ B`. -/
theorem tableauProves_cons_incon (A B : Formula α) :
    TableauProves ({A.cons, A.incon} : Set (Formula α)) B := by
  rw [tableauProves_iff]
  exact exists_closed_of_linear (.rule12 A) (by simp)
    (exists_closed_leaf A.cons (by simp) (by simp))

/-- Exhaustiveness of `◦` and `•`: `⊢ ◦ A ∨ • A`. -/
theorem tableauProves_or_cons_incon (A : Formula α) :
    TableauProves (∅ : Set (Formula α)) (A.cons.or A.incon) := by
  rw [tableauProves_iff]
  refine exists_closed_of_linear (.rule6 A.cons A.incon) (by simp)
    (exists_closed_of_linear (.rule13 A) (by simp)
      (exists_closed_leaf A.cons (by simp) (by simp)))

/-- Gentle explosion principle: `◦ A, A, ¬ A ⊢ B`. -/
theorem tableauProves_cons_and_neg (A B : Formula α) :
    TableauProves ({A.cons, A, A.neg} : Set (Formula α)) B := by
  rw [tableauProves_iff]
  exact exists_closed_of_branch (.rule11 A) (by simp)
    (exists_closed_leaf A.neg (by simp) (by simp)) (exists_closed_leaf A (by simp) (by simp))

/-- Failure of unrestricted explosion on atoms: `p, ¬ p ⊭ q` when `p ≠ q`. -/
theorem not_semanticEntails_and_neg_atom {p q : α} (hpq : p ≠ q) :
    ¬ SemanticEntails ({Formula.atom p, (Formula.atom p).neg} : Set (Formula α)) (.atom q) := by
  classical
  exact not_entails_mk (fun a ↦ decide (a = p)) (fun a ↦ decide (a = p))
    (fun _ ↦ false) (fun _ ↦ false) (fun _ ↦ false)
    (fun _ hB ↦ by rcases hB with rfl | rfl <;> simp) (by simp [hpq.symm])

/-- Failure of unrestricted explosion on atoms in tableaux: `p, ¬ p ⊬ q` when `p ≠ q`. -/
theorem not_tableauProves_and_neg_atom {p q : α} (hpq : p ≠ q) :
    ¬ TableauProves ({Formula.atom p, (Formula.atom p).neg} : Set (Formula α)) (.atom q) :=
  not_tableauProves_of_not_semanticEntails (not_semanticEntails_and_neg_atom hpq)

/-- Gentle excluded middle: `◦ A ⊢ A ∨ ¬ A`. -/
theorem tableauProves_cons_or_neg (A : Formula α) :
    TableauProves ({A.cons} : Set (Formula α)) (A.or A.neg) := by
  rw [tableauProves_iff]
  refine exists_closed_of_linear (.rule6 A A.neg) (by simp) ?_
  exact exists_closed_of_branch (.rule11 A) (by simp)
    (exists_closed_leaf A (by simp) (by simp)) (exists_closed_leaf A.neg (by simp) (by simp))

/-- Failure of excluded middle on atoms: `⊭ p ∨ ¬ p`. -/
theorem not_semanticEntails_or_neg_atom (p : α) :
    ¬ SemanticEntails (∅ : Set (Formula α)) ((Formula.atom p).or (Formula.atom p).neg) := by
  intro h
  have hv := h (quasiMatrixVal 0) (isLETFValuation_quasiMatrixVal 0) (fun _ hB ↦ absurd hB id)
  rw [quasiMatrixVal_or_atom_neg] at hv; exact Bool.false_eq_true_eq_False hv

/-- Failure of excluded middle on atoms in tableaux: `⊬ p ∨ ¬ p`. -/
theorem not_tableauProves_or_neg_atom (p : α) :
    ¬ TableauProves (∅ : Set (Formula α)) ((Formula.atom p).or (Formula.atom p).neg) :=
  not_tableauProves_of_not_semanticEntails (not_semanticEntails_or_neg_atom p)

/-- Dual gentle explosion: `⊢ (A ∨ ¬ A) ∨ • A`. -/
theorem tableauProves_or_neg_incon (A : Formula α) :
    TableauProves (∅ : Set (Formula α)) ((A.or A.neg).or A.incon) := by
  rw [tableauProves_iff]
  refine exists_closed_of_linear (.rule6 (A.or A.neg) A.incon) (by simp) ?_
  refine exists_closed_of_linear (.rule6 A A.neg) (by simp) ?_
  refine exists_closed_of_linear (.rule13 A) (by simp) ?_
  exact exists_closed_of_branch (.rule11 A) (by simp)
    (exists_closed_leaf A (by simp) (by simp)) (exists_closed_leaf A.neg (by simp) (by simp))

/-- Dual gentle excluded middle: `A, ¬ A ⊢ • A`. -/
theorem tableauProves_and_neg_incon (A : Formula α) :
    TableauProves ({A, A.neg} : Set (Formula α)) A.incon := by
  rw [tableauProves_iff]
  refine exists_closed_of_linear (.rule13 A) (by simp) ?_
  exact exists_closed_of_branch (.rule11 A) (by simp)
    (exists_closed_leaf A.neg (by simp) (by simp)) (exists_closed_leaf A (by simp) (by simp))

/-- Failure of excluded middle for `◦ A`: `⊭ ◦ A ∨ ¬ ◦ A` for every formula `A`. -/
theorem not_semanticEntails_cons_or_neg_cons (A : Formula α) :
    ¬ SemanticEntails (∅ : Set (Formula α)) (A.cons.or A.cons.neg) :=
  not_entails_mk (fun _ ↦ false) (fun _ ↦ false) (fun _ ↦ false) (fun _ ↦ false)
    (fun _ ↦ false) (fun _ hB ↦ absurd hB id) (by simp)

/-- Failure of excluded middle for `◦ A` in tableaux: `⊬ ◦ A ∨ ¬ ◦ A` for every `A`. -/
theorem not_tableauProves_cons_or_neg_cons (A : Formula α) :
    ¬ TableauProves (∅ : Set (Formula α)) (A.cons.or A.cons.neg) :=
  not_tableauProves_of_not_semanticEntails (not_semanticEntails_cons_or_neg_cons A)

/-- Non-explosion of `◦ p` and `¬ ◦ p`: `◦ p, ¬ ◦ p ⊭ q`, witnessed by `quasiMatrixVal 5`. -/
theorem not_semanticEntails_cons_neg_cons_atom (p q : α) :
    ¬ SemanticEntails ({(Formula.atom p).cons, (Formula.atom p).cons.neg} : Set (Formula α))
      (.atom q) := by
  intro h
  have hv := h (quasiMatrixVal 5) (isLETFValuation_quasiMatrixVal 5) fun _ hB ↦ by
    rcases hB with rfl | rfl <;> simp [quasiMatrixVal_cons_atom, quasiMatrixVal_neg_cons_atom]
  rw [quasiMatrixVal_atom] at hv; exact Bool.false_eq_true_eq_False hv

/-- Non-explosion of `◦ p` and `¬ ◦ p` in tableaux: `◦ p, ¬ ◦ p ⊬ q`. -/
theorem not_tableauProves_cons_neg_cons_atom (p q : α) :
    ¬ TableauProves ({(Formula.atom p).cons, (Formula.atom p).cons.neg} : Set (Formula α))
      (.atom q) :=
  not_tableauProves_of_not_semanticEntails (not_semanticEntails_cons_neg_cons_atom p q)

end SectionOneAndThree

section Example17And18And19

variable {α : Type u}

/-- Explicit closed tableau proving bottom-particle explosion `(p ∧ ¬ p) ∧ ◦ p ⊢ B`. -/
noncomputable def botAtTableau (p : α) (B : Formula α) :
    Tableau (initialSet {Formula.botAt p} B) := by
  classical
  let b₀ := initialSet {Formula.botAt p} B
  have hprem₀ : (LinearRule.rule1 ((Formula.atom p).and (Formula.atom p).neg)
      (Formula.atom p).cons).premise ∈ b₀ := by
    rw [LinearRule.premise_rule1, ← Formula.botAt_eq]; exact one_mem_initialSet_iff.mpr rfl
  have hnew₀ : ∃ x ∈ (LinearRule.rule1 ((Formula.atom p).and (Formula.atom p).neg)
      (Formula.atom p).cons).conclusions, x ∉ b₀ := by
    refine ⟨.one ((Formula.atom p).and (Formula.atom p).neg), by simp, fun hmem ↦ ?_⟩
    rw [mem_initialSet_iff] at hmem; rcases hmem with h0 | ⟨C, hC, hEq⟩
    · cases h0
    · rw [Set.mem_singleton_iff] at hC; subst hC
      exact absurd (SignedFormula.one.inj hEq)
        (ne_of_complexity_lt (by rw [Formula.botAt_eq]; simp))
  let b₁ := addSigned b₀ (LinearRule.rule1 ((Formula.atom p).and (Formula.atom p).neg)
    (Formula.atom p).cons).conclusions
  have hprem₁ : (LinearRule.rule1 (Formula.atom p) (Formula.atom p).neg).premise ∈ b₁ := by
    rw [LinearRule.premise_rule1]; exact Or.inr List.mem_cons_self
  have hnew₁ : ∃ x ∈ (LinearRule.rule1 (Formula.atom p) (Formula.atom p).neg).conclusions,
      x ∉ b₁ := by
    refine ⟨.one (.atom p), by simp, fun hmem ↦ ?_⟩
    simp only [b₁, b₀, mem_addSigned_iff, LinearRule.conclusions_rule1, List.mem_cons,
      List.not_mem_nil, or_false, mem_initialSet_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with (h0 | ⟨C, rfl, hEq⟩) | (hEq | hEq)
    · cases h0
    · exact absurd (SignedFormula.one.inj hEq)
        (ne_of_complexity_lt (by rw [Formula.botAt_eq]; simp))
    · exact absurd (SignedFormula.one.inj hEq) (ne_of_complexity_lt (by simp))
    · cases hEq
  let b₂ := addSigned b₁ (LinearRule.rule1 (Formula.atom p) (Formula.atom p).neg).conclusions
  refine .linear _ hprem₀ hnew₀ (.linear _ hprem₁ hnew₁ ?_)
  by_cases hcl : BranchClosed b₂
  · exact .leaf b₂
  · have hprem₂ : (BranchRule.rule11 (Formula.atom p)).premise ∈ b₂ := by
      rw [BranchRule.premise_rule11]
      exact Or.inl (Or.inr (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)))
    have hleft₂ : ∃ x ∈ (BranchRule.rule11 (Formula.atom p)).leftConclusions, x ∉ b₂ :=
      ⟨.zero (Formula.atom p).neg, by simp, fun hmem ↦ hcl ⟨(Formula.atom p).neg,
        Or.inr (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)), hmem⟩⟩
    have hright₂ : ∃ x ∈ (BranchRule.rule11 (Formula.atom p)).rightConclusions, x ∉ b₂ :=
      ⟨.zero (Formula.atom p), by simp, fun hmem ↦ hcl ⟨Formula.atom p,
        Or.inr List.mem_cons_self, hmem⟩⟩
    exact .branch _ hprem₂ hleft₂ hright₂ (.leaf _) (.leaf _)

/-- `botAtTableau p B` is closed for every `p` and `B`. -/
theorem isClosed_botAtTableau (p : α) (B : Formula α) : (botAtTableau p B).IsClosed := by
  classical
  dsimp only [botAtTableau]; simp only [Tableau.isClosed_linear]
  split_ifs with hcl
  · exact hcl
  · simp only [Tableau.isClosed_branch, Tableau.isClosed_leaf]
    exact ⟨⟨(Formula.atom p).neg, by simp, by simp⟩, ⟨Formula.atom p, by simp, by simp⟩⟩

/-- Syntactic bottom-particle explosion `botAt p ⊢ B`. -/
theorem tableauProves_botAt (p : α) (B : Formula α) :
    TableauProves ({Formula.botAt p} : Set (Formula α)) B :=
  ⟨botAtTableau p B, isClosed_botAtTableau p B⟩

/-- Semantic bottom-particle explosion `botAt p ⊨ B`. -/
theorem semanticEntails_botAt (p : α) (B : Formula α) :
    SemanticEntails ({Formula.botAt p} : Set (Formula α)) B :=
  soundness (tableauProves_botAt p B)

/-- Failure of disjunctive syllogism and modus ponens `p, ¬ p ∨ q ⊭ q` (`p ≠ q`),
matching the open-branch countervaluation `v(p) = v(¬ p) = 1`, `v(q) = 0`. -/
theorem not_semanticEntails_imp_atom {p q : α} (hpq : p ≠ q) :
    ¬ SemanticEntails ({Formula.atom p, (Formula.atom p).imp (.atom q)} : Set (Formula α))
      (.atom q) := by
  classical
  exact not_entails_mk (fun a ↦ decide (a = p)) (fun a ↦ decide (a = p))
    (fun _ ↦ false) (fun _ ↦ false) (fun _ ↦ false)
    (fun _ hB ↦ by rcases hB with rfl | rfl <;> simp [Formula.imp_eq]) (by simp [hpq.symm])

/-- Failure of modus ponens `p, ¬ p ∨ q ⊬ q` when `p ≠ q`. -/
theorem not_tableauProves_imp_atom {p q : α} (hpq : p ≠ q) :
    ¬ TableauProves ({Formula.atom p, (Formula.atom p).imp (.atom q)} : Set (Formula α))
      (.atom q) :=
  not_tableauProves_of_not_semanticEntails (not_semanticEntails_imp_atom hpq)

/-- Explicit closed tableau recovering modus ponens under classicality:
`◦ A, A, A → B ⊢ B`. -/
noncomputable def modusPonensTableau (A B : Formula α) :
    Tableau (initialSet {A.cons, A, A.imp B} B) := by
  classical
  let b₀ := initialSet {A.cons, A, A.imp B} B
  by_cases hcl₀ : BranchClosed b₀
  · exact .leaf b₀
  · have hprem₀ : (BranchRule.rule5 A.neg B).premise ∈ b₀ := by
      rw [BranchRule.premise_rule5, ← Formula.imp_eq]
      exact one_mem_initialSet_iff.mpr (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
    have hleft₀ : ∃ x ∈ (BranchRule.rule5 A.neg B).leftConclusions, x ∉ b₀ := by
      refine ⟨.one A.neg, by simp, fun hmem ↦ ?_⟩
      rw [mem_initialSet_iff] at hmem; rcases hmem with h0 | ⟨C, hC, hEq⟩
      · cases h0
      · rcases hC with rfl | rfl | rfl
        · exact absurd (SignedFormula.one.inj hEq) (ne_of_complexity_lt (by simp))
        · exact absurd (SignedFormula.one.inj hEq).symm (ne_of_complexity_lt (by simp))
        · exact absurd (SignedFormula.one.inj hEq)
            (ne_of_complexity_lt (by rw [Formula.imp_eq]; simp; omega))
    have hright₀ : ∃ x ∈ (BranchRule.rule5 A.neg B).rightConclusions, x ∉ b₀ :=
      ⟨.one B, by simp, fun hmem ↦ hcl₀ ⟨B, hmem, zero_mem_initialSet _ B⟩⟩
    let b₁ := addSigned b₀ (BranchRule.rule5 A.neg B).leftConclusions
    refine .branch _ hprem₀ hleft₀ hright₀ ?_ (.leaf _)
    by_cases hcl₁ : BranchClosed b₁
    · exact .leaf b₁
    · have hprem₁ : (BranchRule.rule11 A).premise ∈ b₁ := by
        rw [BranchRule.premise_rule11]
        exact Or.inl (one_mem_initialSet_iff.mpr (Set.mem_insert _ _))
      have hleft₁ : ∃ x ∈ (BranchRule.rule11 A).leftConclusions, x ∉ b₁ :=
        ⟨.zero A.neg, by simp, fun hmem ↦ hcl₁ ⟨A.neg, Or.inr (List.mem_singleton.mpr rfl), hmem⟩⟩
      have hright₁ : ∃ x ∈ (BranchRule.rule11 A).rightConclusions, x ∉ b₁ :=
        ⟨.zero A, by simp, fun hmem ↦ hcl₁ ⟨A,
          Or.inl (one_mem_initialSet_iff.mpr (Set.mem_insert_of_mem _ (Set.mem_insert _ _))),
          hmem⟩⟩
      exact .branch _ hprem₁ hleft₁ hright₁ (.leaf _) (.leaf _)

/-- `modusPonensTableau A B` is closed for every `A` and `B`. -/
theorem isClosed_modusPonensTableau (A B : Formula α) : (modusPonensTableau A B).IsClosed := by
  classical
  dsimp only [modusPonensTableau]; split_ifs with hcl₀ hcl₁
  · exact hcl₀
  · rw [Tableau.isClosed_branch, Tableau.isClosed_leaf]; exact ⟨hcl₁, ⟨B, by simp, by simp⟩⟩
  · simp only [Tableau.isClosed_branch, Tableau.isClosed_leaf]
    exact ⟨⟨⟨A.neg, by simp, by simp⟩, ⟨A, by simp, by simp⟩⟩, ⟨B, by simp, by simp⟩⟩

/-- Syntactic modus ponens for classical antecedents: `◦ A, A, A → B ⊢ B`. -/
theorem tableauProves_cons_modusPonens (A B : Formula α) :
    TableauProves ({A.cons, A, A.imp B} : Set (Formula α)) B :=
  ⟨modusPonensTableau A B, isClosed_modusPonensTableau A B⟩

/-- Semantic modus ponens for classical antecedents: `◦ A, A, A → B ⊨ B`. -/
theorem semanticEntails_cons_modusPonens (A B : Formula α) :
    SemanticEntails ({A.cons, A, A.imp B} : Set (Formula α)) B :=
  soundness (tableauProves_cons_modusPonens A B)

/-- Explicit closed tableau proving `⊢ ◦ A ∨ • A`. -/
def orConsInconTableau (A : Formula α) :
    Tableau (initialSet (∅ : Set (Formula α)) (A.cons.or A.incon)) :=
  .linear (.rule6 A.cons A.incon)
    (by rw [LinearRule.premise_rule6]; exact zero_mem_initialSet _ _)
    ⟨.zero A.cons, by simp, fun hmem ↦ by
      simp only [initialSet_empty, Set.mem_singleton_iff, SignedFormula.zero.injEq] at hmem
      exact absurd hmem (ne_of_complexity_lt (by simp; omega))⟩
    (.linear (.rule13 A)
      (by rw [LinearRule.premise_rule13]; exact Or.inr (List.mem_cons_of_mem _ (by simp)))
      ⟨.one A.cons, by simp, fun hmem ↦ by
        simp only [initialSet_empty, mem_addSigned_iff, Set.mem_singleton_iff,
          LinearRule.conclusions_rule6, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h0 | (h0 | h0) <;> cases h0⟩
      (.leaf _))

/-- `orConsInconTableau A` is closed for every formula `A`. -/
theorem isClosed_orConsInconTableau (A : Formula α) : (orConsInconTableau A).IsClosed := by
  rw [orConsInconTableau]; simp only [Tableau.isClosed_linear, Tableau.isClosed_leaf]
  exact ⟨A.cons, by simp, by simp⟩

end Example17And18And19

section Example20And21

variable {α : Type u}

/-- Non-entailment `¬ ◦ A ⊭ • A` for every formula `A`. -/
theorem not_semanticEntails_neg_cons_incon (A : Formula α) :
    ¬ SemanticEntails ({A.cons.neg} : Set (Formula α)) A.incon := by
  classical
  let v := mkLETFValuation (fun _ ↦ true) (fun _ ↦ false) (fun _ ↦ true)
    (fun B ↦ decide (B = A)) (fun _ ↦ true)
  have hne : v A ≠ v (.neg A) := by
    have heq := classicalFlipVal_neg_eq
      (fun _ hBA ↦ decide_eq_false (ne_of_complexity_lt hBA)) (fun _ _ ↦ rfl) (F := A) le_rfl
    change v (.neg A) = !(v A) at heq; rw [heq]; cases v A <;> decide
  exact not_entails_mk (fun _ ↦ true) (fun _ ↦ false) (fun _ ↦ true)
    (fun B ↦ decide (B = A)) (fun _ ↦ true)
    (fun _ hB ↦ by rw [Set.mem_singleton_iff.mp hB]; simp)
    (by rw [mkLETFValuation_incon, mkLETFValuation_cons_of_ne _ _ _ _ _ hne]; rfl)

/-- Non-provability `¬ ◦ A ⊬ • A` for every formula `A`. -/
theorem not_tableauProves_neg_cons_incon (A : Formula α) :
    ¬ TableauProves ({A.cons.neg} : Set (Formula α)) A.incon :=
  not_tableauProves_of_not_semanticEntails (not_semanticEntails_neg_cons_incon A)

/-- Non-entailment `• A ⊭ ¬ ◦ A` for every formula `A`. -/
theorem not_semanticEntails_incon_neg_cons (A : Formula α) :
    ¬ SemanticEntails ({A.incon} : Set (Formula α)) A.cons.neg :=
  not_entails_mk (fun _ ↦ false) (fun _ ↦ false) (fun _ ↦ false) (fun _ ↦ false)
    (fun _ ↦ false) (fun _ hB ↦ by rw [Set.mem_singleton_iff.mp hB]; simp) (by simp)

/-- Non-provability `• A ⊬ ¬ ◦ A` for every formula `A`. -/
theorem not_tableauProves_incon_neg_cons (A : Formula α) :
    ¬ TableauProves ({A.incon} : Set (Formula α)) A.cons.neg :=
  not_tableauProves_of_not_semanticEntails (not_semanticEntails_incon_neg_cons A)

/-- Non-entailment `◦ A ⊭ ¬ • A` for every formula `A`. -/
theorem not_semanticEntails_cons_neg_incon (A : Formula α) :
    ¬ SemanticEntails ({A.cons} : Set (Formula α)) A.incon.neg := by
  classical
  let v := mkLETFValuation (fun _ ↦ true) (fun _ ↦ false) (fun _ ↦ true)
    (fun _ ↦ false) (fun B ↦ decide (B ≠ A))
  have hne : v A ≠ v (.neg A) := by
    have heq := classicalFlipVal_neg_eq (fun _ _ ↦ rfl)
      (fun _ hBA ↦ decide_eq_true (ne_of_complexity_lt hBA)) (F := A) le_rfl
    change v (.neg A) = !(v A) at heq; rw [heq]; cases v A <;> decide
  exact not_entails_mk (fun _ ↦ true) (fun _ ↦ false) (fun _ ↦ true)
    (fun _ ↦ false) (fun B ↦ decide (B ≠ A))
    (fun _ hB ↦ by
      rw [Set.mem_singleton_iff.mp hB]; exact mkLETFValuation_cons_of_ne _ _ _ _ _ hne)
    (by simp)

/-- Non-provability `◦ A ⊬ ¬ • A` for every formula `A`. -/
theorem not_tableauProves_cons_neg_incon (A : Formula α) :
    ¬ TableauProves ({A.cons} : Set (Formula α)) A.incon.neg :=
  not_tableauProves_of_not_semanticEntails (not_semanticEntails_cons_neg_incon A)

/-- Non-entailment `¬ • A ⊭ ◦ A` for every formula `A`. -/
theorem not_semanticEntails_neg_incon_cons (A : Formula α) :
    ¬ SemanticEntails ({A.incon.neg} : Set (Formula α)) A.cons :=
  not_entails_mk (fun _ ↦ false) (fun _ ↦ false) (fun _ ↦ false) (fun _ ↦ false)
    (fun _ ↦ true) (fun _ hB ↦ by rw [Set.mem_singleton_iff.mp hB]; simp) (by simp)

/-- Non-provability `¬ • A ⊬ ◦ A` for every formula `A`. -/
theorem not_tableauProves_neg_incon_cons (A : Formula α) :
    ¬ TableauProves ({A.incon.neg} : Set (Formula α)) A.cons :=
  not_tableauProves_of_not_semanticEntails (not_semanticEntails_neg_incon_cons A)

/-- Syntactic explosion for supplementing quasi-negation: `A, ∼ A ⊢ B`. -/
theorem tableauProves_sneg_explosion (A B : Formula α) :
    TableauProves ({A, A.sneg} : Set (Formula α)) B := by
  rw [tableauProves_iff]
  refine exists_closed_of_linear (.rule1 A.cons A.neg)
    (by rw [LinearRule.premise_rule1, ← Formula.sneg_eq]; simp) ?_
  exact exists_closed_of_branch (.rule11 A) (by simp)
    (exists_closed_leaf A.neg (by simp) (by simp)) (exists_closed_leaf A (by simp) (by simp))

/-- Semantic explosion for supplementing quasi-negation: `A, ∼ A ⊨ B`. -/
theorem semanticEntails_sneg_explosion (A B : Formula α) :
    SemanticEntails ({A, A.sneg} : Set (Formula α)) B :=
  soundness (tableauProves_sneg_explosion A B)

/-- Syntactic excluded middle for complementing quasi-negation: `⊢ A ∨ ≈ A`. -/
theorem tableauProves_or_wapprox (A : Formula α) :
    TableauProves (∅ : Set (Formula α)) (A.or A.wapprox) := by
  rw [tableauProves_iff]
  refine exists_closed_of_linear (.rule6 A A.wapprox) (by simp) ?_
  refine exists_closed_of_linear (.rule6 A.incon A.neg)
    (by rw [LinearRule.premise_rule6, ← Formula.wapprox_eq]; simp) ?_
  refine exists_closed_of_linear (.rule13 A) (by simp) ?_
  exact exists_closed_of_branch (.rule11 A) (by simp)
    (exists_closed_leaf A (by simp) (by simp)) (exists_closed_leaf A.neg (by simp) (by simp))

/-- Semantic excluded middle for complementing quasi-negation: `⊨ A ∨ ≈ A`. -/
theorem semanticEntails_or_wapprox (A : Formula α) :
    SemanticEntails (∅ : Set (Formula α)) (A.or A.wapprox) :=
  soundness (tableauProves_or_wapprox A)

/-- Weakening from supplementing quasi-negation to weak negation: `∼ A ⊢ ¬ A`. -/
theorem tableauProves_sneg_neg (A : Formula α) :
    TableauProves ({A.sneg} : Set (Formula α)) A.neg := by
  rw [tableauProves_iff]
  exact exists_closed_of_linear (.rule1 A.cons A.neg)
    (by rw [LinearRule.premise_rule1, ← Formula.sneg_eq]; simp)
    (exists_closed_leaf A.neg (by simp) (by simp))

/-- Semantic weakening from supplementing quasi-negation to weak negation: `∼ A ⊨ ¬ A`. -/
theorem semanticEntails_sneg_neg (A : Formula α) :
    SemanticEntails ({A.sneg} : Set (Formula α)) A.neg :=
  soundness (tableauProves_sneg_neg A)

/-- Weakening from weak negation to complementing quasi-negation: `¬ A ⊢ ≈ A`. -/
theorem tableauProves_neg_wapprox (A : Formula α) :
    TableauProves ({A.neg} : Set (Formula α)) A.wapprox := by
  rw [tableauProves_iff]
  exact exists_closed_of_linear (.rule6 A.incon A.neg)
    (by rw [LinearRule.premise_rule6, ← Formula.wapprox_eq]; simp)
    (exists_closed_leaf A.neg (by simp) (by simp))

/-- Semantic weakening from weak negation to complementing quasi-negation: `¬ A ⊨ ≈ A`. -/
theorem semanticEntails_neg_wapprox (A : Formula α) :
    SemanticEntails ({A.neg} : Set (Formula α)) A.wapprox :=
  soundness (tableauProves_neg_wapprox A)

/-- Failure of double-negation introduction for `≈`: `p ⊭ ≈ ≈ p`. -/
theorem not_semanticEntails_wapprox_wapprox (p : α) :
    ¬ SemanticEntails ({Formula.atom p} : Set (Formula α)) (Formula.atom p).wapprox.wapprox := by
  classical
  let fc : Formula α → Bool := fun B ↦ decide (B = (Formula.atom p).wapprox)
  let v := mkLETFValuation (fun _ ↦ true) (fun _ ↦ false) fc (fun _ ↦ false) (fun _ ↦ false)
  have hnw : v (.neg (Formula.atom p).wapprox) = false := by rw [Formula.wapprox_eq]; simp [v]
  have hne' : v (Formula.atom p).wapprox ≠ v (.neg (Formula.atom p).wapprox) := by
    rw [Formula.wapprox_eq]; simp [v, fc]
  have hc : v (.cons (Formula.atom p).wapprox) = true :=
    (mkLETFValuation_cons_of_ne _ _ _ _ _ hne').trans (by simp [fc])
  exact not_entails_mk (fun _ ↦ true) (fun _ ↦ false) fc (fun _ ↦ false) (fun _ ↦ false)
    (fun _ hB ↦ by rw [Set.mem_singleton_iff.mp hB]; simp)
    (by
      rw [(isLETFValuation_mkLETFValuation _ _ _ _ _).wapprox_eq]
      change (!(v (.cons (Formula.atom p).wapprox)) || v (.neg (Formula.atom p).wapprox)) = false
      rw [hc, hnw]; rfl)

/-- Failure of double-negation introduction for `≈` in tableaux: `p ⊬ ≈ ≈ p`. -/
theorem not_tableauProves_wapprox_wapprox (p : α) :
    ¬ TableauProves ({Formula.atom p} : Set (Formula α)) (Formula.atom p).wapprox.wapprox :=
  not_tableauProves_of_not_semanticEntails (not_semanticEntails_wapprox_wapprox p)

/-- Failure of double-negation elimination for `≈`: `≈ ≈ p ⊭ p`. -/
theorem not_semanticEntails_wapprox_wapprox_elim (p : α) :
    ¬ SemanticEntails ({(Formula.atom p).wapprox.wapprox} : Set (Formula α)) (.atom p) :=
  not_entails_mk (fun _ ↦ false) (fun _ ↦ false) (fun _ ↦ false) (fun _ ↦ false)
    (fun _ ↦ false) (fun _ hB ↦ by rw [Set.mem_singleton_iff.mp hB, Formula.wapprox_eq]; simp)
    (by simp)

/-- Failure of double-negation elimination for `≈` in tableaux: `≈ ≈ p ⊬ p`. -/
theorem not_tableauProves_wapprox_wapprox_elim (p : α) :
    ¬ TableauProves ({(Formula.atom p).wapprox.wapprox} : Set (Formula α)) (.atom p) :=
  not_tableauProves_of_not_semanticEntails (not_semanticEntails_wapprox_wapprox_elim p)

/-- Failure of double-negation introduction for `∼`: `p ⊭ ∼ ∼ p`. -/
theorem not_semanticEntails_sneg_sneg (p : α) :
    ¬ SemanticEntails ({Formula.atom p} : Set (Formula α)) (Formula.atom p).sneg.sneg :=
  not_entails_mk (fun _ ↦ true) (fun _ ↦ false) (fun _ ↦ false) (fun _ ↦ false)
    (fun _ ↦ false) (fun _ hB ↦ by rw [Set.mem_singleton_iff.mp hB]; simp)
    (by rw [(isLETFValuation_mkLETFValuation _ _ _ _ _).sneg_eq]; simp)

/-- Failure of double-negation introduction for `∼` in tableaux: `p ⊬ ∼ ∼ p`. -/
theorem not_tableauProves_sneg_sneg (p : α) :
    ¬ TableauProves ({Formula.atom p} : Set (Formula α)) (Formula.atom p).sneg.sneg :=
  not_tableauProves_of_not_semanticEntails (not_semanticEntails_sneg_sneg p)

/-- Failure of double-negation elimination for `∼`: `∼ ∼ p ⊭ p`. -/
theorem not_semanticEntails_sneg_sneg_elim (p : α) :
    ¬ SemanticEntails ({(Formula.atom p).sneg.sneg} : Set (Formula α)) (.atom p) := by
  classical
  let fc : Formula α → Bool := fun B ↦ decide (B = (Formula.atom p).sneg)
  let v := mkLETFValuation (fun _ ↦ false) (fun _ ↦ false) fc (fun _ ↦ true) (fun _ ↦ false)
  have hns : v (.neg (Formula.atom p).sneg) = true := by rw [Formula.sneg_eq]; simp [v]
  have hne' : v (Formula.atom p).sneg ≠ v (.neg (Formula.atom p).sneg) := by
    rw [Formula.sneg_eq]; simp [v, fc]
  have hcs : v (.cons (Formula.atom p).sneg) = true :=
    (mkLETFValuation_cons_of_ne _ _ _ _ _ hne').trans (by simp [fc])
  exact not_entails_mk (fun _ ↦ false) (fun _ ↦ false) fc (fun _ ↦ true) (fun _ ↦ false)
    (fun _ hB ↦ by
      rw [Set.mem_singleton_iff.mp hB, (isLETFValuation_mkLETFValuation _ _ _ _ _).sneg_eq]
      exact Bool.and_eq_true_iff.mpr ⟨hcs, hns⟩)
    (by simp)

/-- Failure of double-negation elimination for `∼` in tableaux: `∼ ∼ p ⊬ p`. -/
theorem not_tableauProves_sneg_sneg_elim (p : α) :
    ¬ TableauProves ({(Formula.atom p).sneg.sneg} : Set (Formula α)) (.atom p) :=
  not_tableauProves_of_not_semanticEntails (not_semanticEntails_sneg_sneg_elim p)

/-- Failure of De Morgan law for `∼` over `∨`: `∼(p ∨ q) ⊭ ∼ p ∧ ∼ q`. -/
theorem not_semanticEntails_sneg_or (p q : α) :
    ¬ SemanticEntails ({((Formula.atom p).or (.atom q)).sneg} : Set (Formula α))
      ((Formula.atom p).sneg.and (Formula.atom q).sneg) := by
  classical
  exact not_entails_mk (fun _ ↦ false) (fun _ ↦ true)
    (fun B ↦ decide (B = (Formula.atom p).or (.atom q))) (fun _ ↦ false) (fun _ ↦ false)
    (fun _ hB ↦ by rw [Set.mem_singleton_iff.mp hB, Formula.sneg_eq]; simp)
    (by simp [Formula.sneg_eq])

/-- Failure of De Morgan law for `∼` over `∨` in tableaux: `∼(p ∨ q) ⊬ ∼ p ∧ ∼ q`. -/
theorem not_tableauProves_sneg_or (p q : α) :
    ¬ TableauProves ({((Formula.atom p).or (.atom q)).sneg} : Set (Formula α))
      ((Formula.atom p).sneg.and (Formula.atom q).sneg) :=
  not_tableauProves_of_not_semanticEntails (not_semanticEntails_sneg_or p q)

/-- Failure of De Morgan law for `∼` over `∧`: `∼(p ∧ q) ⊭ ∼ p ∨ ∼ q`. -/
theorem not_semanticEntails_sneg_and (p q : α) :
    ¬ SemanticEntails ({((Formula.atom p).and (.atom q)).sneg} : Set (Formula α))
      ((Formula.atom p).sneg.or (Formula.atom q).sneg) := by
  classical
  exact not_entails_mk (fun _ ↦ false) (fun _ ↦ true)
    (fun B ↦ decide (B = (Formula.atom p).and (.atom q))) (fun _ ↦ false) (fun _ ↦ false)
    (fun _ hB ↦ by rw [Set.mem_singleton_iff.mp hB, Formula.sneg_eq]; simp)
    (by simp [Formula.sneg_eq])

/-- Failure of De Morgan law for `∼` over `∧` in tableaux: `∼(p ∧ q) ⊬ ∼ p ∨ ∼ q`. -/
theorem not_tableauProves_sneg_and (p q : α) :
    ¬ TableauProves ({((Formula.atom p).and (.atom q)).sneg} : Set (Formula α))
      ((Formula.atom p).sneg.or (Formula.atom q).sneg) :=
  not_tableauProves_of_not_semanticEntails (not_semanticEntails_sneg_and p q)

/-- Failure of De Morgan law for `≈` over `∧`: `≈(p ∧ q) ⊭ ≈ p ∨ ≈ q`. -/
theorem not_semanticEntails_wapprox_and (p q : α) :
    ¬ SemanticEntails ({((Formula.atom p).and (.atom q)).wapprox} : Set (Formula α))
      ((Formula.atom p).wapprox.or (Formula.atom q).wapprox) := by
  classical
  exact not_entails_mk (fun _ ↦ true) (fun _ ↦ false)
    (fun B ↦ decide (B ≠ (Formula.atom p).and (.atom q))) (fun _ ↦ false) (fun _ ↦ false)
    (fun _ hB ↦ by rw [Set.mem_singleton_iff.mp hB, Formula.wapprox_eq]; simp)
    (by simp [Formula.wapprox_eq])

/-- Failure of De Morgan law for `≈` over `∧` in tableaux: `≈(p ∧ q) ⊬ ≈ p ∨ ≈ q`. -/
theorem not_tableauProves_wapprox_and (p q : α) :
    ¬ TableauProves ({((Formula.atom p).and (.atom q)).wapprox} : Set (Formula α))
      ((Formula.atom p).wapprox.or (Formula.atom q).wapprox) :=
  not_tableauProves_of_not_semanticEntails (not_semanticEntails_wapprox_and p q)

/-- Failure of De Morgan law for `≈` over `∨`: `≈(p ∨ q) ⊭ ≈ p ∧ ≈ q`. -/
theorem not_semanticEntails_wapprox_or (p q : α) :
    ¬ SemanticEntails ({((Formula.atom p).or (.atom q)).wapprox} : Set (Formula α))
      ((Formula.atom p).wapprox.and (Formula.atom q).wapprox) := by
  classical
  exact not_entails_mk (fun _ ↦ true) (fun _ ↦ false)
    (fun B ↦ decide (B ≠ (Formula.atom p).or (.atom q))) (fun _ ↦ false) (fun _ ↦ false)
    (fun _ hB ↦ by rw [Set.mem_singleton_iff.mp hB, Formula.wapprox_eq]; simp)
    (by simp [Formula.wapprox_eq])

/-- Failure of De Morgan law for `≈` over `∨` in tableaux: `≈(p ∨ q) ⊬ ≈ p ∧ ≈ q`. -/
theorem not_tableauProves_wapprox_or (p q : α) :
    ¬ TableauProves ({((Formula.atom p).or (.atom q)).wapprox} : Set (Formula α))
      ((Formula.atom p).wapprox.and (Formula.atom q).wapprox) :=
  not_tableauProves_of_not_semanticEntails (not_semanticEntails_wapprox_or p q)

end Example20And21

section Example22And23

variable {α : Type u}

/-- Syntactic derivability of non-classicality from contradiction on atoms: `p, ¬ p ⊢ • p`. -/
theorem tableauProves_and_neg_incon_atom (p : α) :
    TableauProves ({Formula.atom p, (Formula.atom p).neg} : Set (Formula α))
      (Formula.atom p).incon :=
  tableauProves_and_neg_incon (.atom p)

/-- Failure of `• p` to entail `p ∧ ¬ p`, witnessed by `v₁` (`quasiMatrixVal 0`). -/
theorem not_semanticEntails_incon_and_neg_atom (p : α) :
    ¬ SemanticEntails ({(Formula.atom p).incon} : Set (Formula α))
      ((Formula.atom p).and (Formula.atom p).neg) := by
  intro h
  have hv := h (quasiMatrixVal 0) (isLETFValuation_quasiMatrixVal 0) fun _ hB ↦ by
    rw [Set.mem_singleton_iff.mp hB, (isLETFValuation_quasiMatrixVal 0).incon_eq,
      quasiMatrixVal_cons_atom]; rfl
  rw [(isLETFValuation_quasiMatrixVal 0).and_eq, quasiMatrixVal_atom] at hv
  exact Bool.false_eq_true_eq_False hv

/-- Non-provability `• p ⊬ p ∧ ¬ p`. -/
theorem not_tableauProves_incon_and_neg_atom (p : α) :
    ¬ TableauProves ({(Formula.atom p).incon} : Set (Formula α))
      ((Formula.atom p).and (Formula.atom p).neg) :=
  not_tableauProves_of_not_semanticEntails (not_semanticEntails_incon_and_neg_atom p)

/-- Gentle excluded middle on an atom: `◦ p ⊢ p ∨ ¬ p`. -/
theorem tableauProves_cons_or_neg_atom (p : α) :
    TableauProves ({(Formula.atom p).cons} : Set (Formula α))
      ((Formula.atom p).or (Formula.atom p).neg) :=
  tableauProves_cons_or_neg (.atom p)

/-- Failure of excluded middle for `p` to yield `◦ p` in tableaux: `p ∨ ¬ p ⊬ ◦ p`. -/
theorem not_tableauProves_or_neg_cons_atom (p : α) :
    ¬ TableauProves ({(Formula.atom p).or (Formula.atom p).neg} : Set (Formula α))
      (Formula.atom p).cons :=
  not_tableauProves_of_not_semanticEntails (not_semanticEntails_or_neg_cons_atom p)

/-- Non-propagation of classicality over conjunction: `◦ p, ◦ q ⊭ ◦(p ∧ q)`. -/
theorem not_semanticEntails_cons_and (p q : α) :
    ¬ SemanticEntails ({(Formula.atom p).cons, (Formula.atom q).cons} : Set (Formula α))
      ((Formula.atom p).and (.atom q)).cons := by
  classical
  exact not_entails_mk (fun _ ↦ true) (fun _ ↦ false)
    (fun B ↦ decide (B = .atom p ∨ B = .atom q)) (fun _ ↦ false) (fun _ ↦ false)
    (fun _ hB ↦ by rcases hB with rfl | rfl <;> simp) (by simp)

/-- Non-propagation of classicality over conjunction in tableaux: `◦ p, ◦ q ⊬ ◦(p ∧ q)`. -/
theorem not_tableauProves_cons_and (p q : α) :
    ¬ TableauProves ({(Formula.atom p).cons, (Formula.atom q).cons} : Set (Formula α))
      ((Formula.atom p).and (.atom q)).cons :=
  not_tableauProves_of_not_semanticEntails (not_semanticEntails_cons_and p q)

/-- Non-propagation of classicality over weak negation: `◦ p ⊭ ◦(¬ p)`. -/
theorem not_semanticEntails_cons_neg (p : α) :
    ¬ SemanticEntails ({(Formula.atom p).cons} : Set (Formula α))
      (Formula.atom p).neg.cons := by
  classical
  exact not_entails_mk (fun _ ↦ true) (fun _ ↦ false)
    (fun B ↦ decide (B = .atom p)) (fun _ ↦ false) (fun _ ↦ false)
    (fun _ hB ↦ by rw [Set.mem_singleton_iff.mp hB]; simp) (by simp)

/-- Non-propagation of classicality over weak negation in tableaux: `◦ p ⊬ ◦(¬ p)`. -/
theorem not_tableauProves_cons_neg (p : α) :
    ¬ TableauProves ({(Formula.atom p).cons} : Set (Formula α))
      (Formula.atom p).neg.cons :=
  not_tableauProves_of_not_semanticEntails (not_semanticEntails_cons_neg p)

/-- Non-propagation of classicality over disjunction: `◦ p, ◦ q ⊭ ◦(p ∨ q)`. -/
theorem not_semanticEntails_cons_or (p q : α) :
    ¬ SemanticEntails ({(Formula.atom p).cons, (Formula.atom q).cons} : Set (Formula α))
      ((Formula.atom p).or (.atom q)).cons := by
  classical
  exact not_entails_mk (fun _ ↦ true) (fun _ ↦ false)
    (fun B ↦ decide (B = .atom p ∨ B = .atom q)) (fun _ ↦ false) (fun _ ↦ false)
    (fun _ hB ↦ by rcases hB with rfl | rfl <;> simp) (by simp)

/-- Non-propagation of classicality over disjunction in tableaux: `◦ p, ◦ q ⊬ ◦(p ∨ q)`. -/
theorem not_tableauProves_cons_or (p q : α) :
    ¬ TableauProves ({(Formula.atom p).cons, (Formula.atom q).cons} : Set (Formula α))
      ((Formula.atom p).or (.atom q)).cons :=
  not_tableauProves_of_not_semanticEntails (not_semanticEntails_cons_or p q)

private theorem exists_closed_cons_and_neg_branch (p q : α) :
    ∃ T : Tableau ({.one (Formula.atom p).cons, .one (Formula.atom q).cons,
      .one ((Formula.atom p).and (.atom q)),
      .one ((Formula.atom p).and (.atom q)).neg} : Set (SignedFormula α)), T.IsClosed := by
  refine exists_closed_of_linear (.rule1 (.atom p) (.atom q)) (by simp) ?_
  refine exists_closed_of_branch (.rule3 (.atom p) (.atom q)) (by simp) ?_ ?_
  · exact exists_closed_of_branch (.rule11 (.atom p)) (by simp)
      (exists_closed_leaf (F := (Formula.atom p).neg) (by simp) (by simp))
      (exists_closed_leaf (F := Formula.atom p) (by simp) (by simp))
  · exact exists_closed_of_branch (.rule11 (.atom q)) (by simp)
      (exists_closed_leaf (F := (Formula.atom q).neg) (by simp) (by simp))
      (exists_closed_leaf (F := Formula.atom q) (by simp) (by simp))

/-- Unsatisfiability of `{◦ p, ◦ q, p ∧ q, ¬(p ∧ q)}` in $LET_F$. -/
theorem not_branchSatisfiable_cons_and_neg (p q : α) :
    ¬ BranchSatisfiable ({.one (Formula.atom p).cons, .one (Formula.atom q).cons,
      .one ((Formula.atom p).and (.atom q)),
      .one ((Formula.atom p).and (.atom q)).neg} : Set (SignedFormula α)) := by
  intro hsat; obtain ⟨T, hT⟩ := exists_closed_cons_and_neg_branch p q
  exact T.not_isClosed_of_branchSatisfiable hsat hT

/-- Derivability from `{◦ p, ◦ q, p ∧ q, ¬(p ∧ q)} ⊢ B` for every formula `B`. -/
theorem tableauProves_cons_and_neg_pair (p q : α) (B : Formula α) :
    TableauProves ({(Formula.atom p).cons, (Formula.atom q).cons,
      (Formula.atom p).and (.atom q), ((Formula.atom p).and (.atom q)).neg} : Set (Formula α))
      B := by
  rw [tableauProves_iff]
  obtain ⟨T, hT⟩ := exists_closed_cons_and_neg_branch p q
  exact exists_isClosed_tableau_of_subset
    (fun _ hx ↦ by rcases hx with rfl | rfl | rfl | rfl <;> simp) T hT

namespace Formula

/-- Predicate expressing that `A` is formed purely over `{¬, ∧, ∨}` with no `◦` or `•`. -/
def IsClassicalFree : Formula α → Prop
  | .atom _ => True
  | .cons _ => False
  | .incon _ => False
  | .neg A => A.IsClassicalFree
  | .and A B => A.IsClassicalFree ∧ B.IsClassicalFree
  | .or A B => A.IsClassicalFree ∧ B.IsClassicalFree

/-- Definitional expansion of `Formula.IsClassicalFree`. -/
lemma isClassicalFree_def (A : Formula α) :
    A.IsClassicalFree = match A with
      | .atom _ => True
      | .cons _ => False
      | .incon _ => False
      | .neg A => A.IsClassicalFree
      | .and A B => A.IsClassicalFree ∧ B.IsClassicalFree
      | .or A B => A.IsClassicalFree ∧ B.IsClassicalFree := by cases A <;> rfl

/-- An atom is classical-free. -/
@[simp, grind =] theorem isClassicalFree_atom (p : α) :
    (atom p).IsClassicalFree ↔ True := Iff.rfl

/-- `◦ A` is not classical-free. -/
@[simp, grind =] theorem isClassicalFree_cons (A : Formula α) :
    (cons A).IsClassicalFree ↔ False := Iff.rfl

/-- `• A` is not classical-free. -/
@[simp, grind =] theorem isClassicalFree_incon (A : Formula α) :
    (incon A).IsClassicalFree ↔ False := Iff.rfl

/-- `¬ A` is classical-free iff `A` is classical-free. -/
@[simp, grind =] theorem isClassicalFree_neg (A : Formula α) :
    (neg A).IsClassicalFree ↔ A.IsClassicalFree := Iff.rfl

/-- `A ∧ B` is classical-free iff both `A` and `B` are classical-free. -/
@[simp, grind =] theorem isClassicalFree_and (A B : Formula α) :
    (and A B).IsClassicalFree ↔ A.IsClassicalFree ∧ B.IsClassicalFree := Iff.rfl

/-- `A ∨ B` is classical-free iff both `A` and `B` are classical-free. -/
@[simp, grind =] theorem isClassicalFree_or (A B : Formula α) :
    (or A B).IsClassicalFree ↔ A.IsClassicalFree ∧ B.IsClassicalFree := Iff.rfl

/-- Predicate expressing that atom `p` occurs in formula `A`. -/
def OccursAtom (p : α) : Formula α → Prop
  | .atom q => p = q
  | .cons A => OccursAtom p A
  | .incon A => OccursAtom p A
  | .neg A => OccursAtom p A
  | .and A B => OccursAtom p A ∨ OccursAtom p B
  | .or A B => OccursAtom p A ∨ OccursAtom p B

/-- Definitional expansion of `Formula.OccursAtom`. -/
lemma occursAtom_def (p : α) (A : Formula α) :
    OccursAtom p A = match A with
      | .atom q => p = q
      | .cons A => OccursAtom p A
      | .incon A => OccursAtom p A
      | .neg A => OccursAtom p A
      | .and A B => OccursAtom p A ∨ OccursAtom p B
      | .or A B => OccursAtom p A ∨ OccursAtom p B := by cases A <;> rfl

/-- Atom `p` occurs in `atom q` iff `p = q`. -/
@[simp, grind =] theorem occursAtom_atom (p q : α) :
    OccursAtom p (atom q) ↔ p = q := Iff.rfl

/-- Atom `p` occurs in `◦ A` iff it occurs in `A`. -/
@[simp, grind =] theorem occursAtom_cons (p : α) (A : Formula α) :
    OccursAtom p (cons A) ↔ OccursAtom p A := Iff.rfl

/-- Atom `p` occurs in `• A` iff it occurs in `A`. -/
@[simp, grind =] theorem occursAtom_incon (p : α) (A : Formula α) :
    OccursAtom p (incon A) ↔ OccursAtom p A := Iff.rfl

/-- Atom `p` occurs in `¬ A` iff it occurs in `A`. -/
@[simp, grind =] theorem occursAtom_neg (p : α) (A : Formula α) :
    OccursAtom p (neg A) ↔ OccursAtom p A := Iff.rfl

/-- Atom `p` occurs in `A ∧ B` iff it occurs in `A` or `B`. -/
@[simp, grind =] theorem occursAtom_and (p : α) (A B : Formula α) :
    OccursAtom p (and A B) ↔ OccursAtom p A ∨ OccursAtom p B := Iff.rfl

/-- Atom `p` occurs in `A ∨ B` iff it occurs in `A` or `B`. -/
@[simp, grind =] theorem occursAtom_or (p : α) (A B : Formula α) :
    OccursAtom p (or A B) ↔ OccursAtom p A ∨ OccursAtom p B := Iff.rfl

end Formula

/-- Classical propagation over `{¬, ∧, ∨}`: if `v` is a $LET_F$-valuation satisfying `◦ p` for
every atom `p` occurring in a `{¬, ∧, ∨}`-formula `A`, then `v (¬ A) = !(v A)`. -/
theorem isLETFValuation_classical_of_isClassicalFree {v : Formula α → Bool}
    (hv : IsLETFValuation v) {A : Formula α} (hfree : A.IsClassicalFree)
    (hcons : ∀ p : α, Formula.OccursAtom p A → v (.cons (.atom p)) = true) :
    v (.neg A) = !(v A) := by
  induction A with
  | atom q => exact hv.cons_imp (hcons q rfl)
  | cons _ | incon _ => exact absurd hfree id
  | neg B ih => rw [hv.neg_neg_eq, ih hfree hcons, Bool.not_not]
  | and B C ihB ihC =>
    rw [Formula.isClassicalFree_and] at hfree
    rw [hv.neg_and_eq, hv.and_eq, ihB hfree.1 fun p hp ↦ hcons p (Or.inl hp),
      ihC hfree.2 fun p hp ↦ hcons p (Or.inr hp), ← Bool.not_and]
  | or B C ihB ihC =>
    rw [Formula.isClassicalFree_or] at hfree
    rw [hv.neg_or_eq, hv.or_eq, ihB hfree.1 fun p hp ↦ hcons p (Or.inl hp),
      ihC hfree.2 fun p hp ↦ hcons p (Or.inr hp), ← Bool.not_or]

/-- Classical excluded middle propagates to `{¬, ∧, ∨}`-formulas with classical atoms in `S`. -/
theorem semanticEntails_classical_em_of_isClassicalFree {S : Set α} {A : Formula α}
    (hfree : A.IsClassicalFree) (hsupp : ∀ p : α, Formula.OccursAtom p A → p ∈ S) :
    SemanticEntails ((fun p ↦ (Formula.atom p).cons) '' S) (A.or A.neg) := by
  intro v hv hvΓ
  have hcl := isLETFValuation_classical_of_isClassicalFree hv hfree fun p hp ↦
    hvΓ _ ⟨p, hsupp p hp, rfl⟩
  rw [hv.or_eq, hcl]; cases v A <;> simp

/-- Classical explosion propagates to `{¬, ∧, ∨}`-formulas with classical atoms in `S`. -/
theorem semanticEntails_classical_explosion_of_isClassicalFree {S : Set α} {A B : Formula α}
    (hfree : A.IsClassicalFree) (hsupp : ∀ p : α, Formula.OccursAtom p A → p ∈ S) :
    SemanticEntails ((fun p ↦ (Formula.atom p).cons) '' S ∪ {A, A.neg}) B := by
  intro v hv hvΓ
  have hcl := isLETFValuation_classical_of_isClassicalFree hv hfree fun p hp ↦
    hvΓ _ (Or.inl ⟨p, hsupp p hp, rfl⟩)
  rw [hvΓ A (Or.inr (Set.mem_insert _ _)),
    hvΓ A.neg (Or.inr (Set.mem_insert_of_mem _ (Set.mem_singleton _)))] at hcl
  exact absurd hcl (by decide)

end Example22And23

end Papers.arxiv_2412_10588
