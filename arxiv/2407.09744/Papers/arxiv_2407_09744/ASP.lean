module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohimenul Kabir, Kuldeep S Meel, "On Lower
   Bounding Minimal Model Count", arXiv:2407.09744, https://arxiv.org/abs/2407.09744. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_09744.MinimalModel
public import Mathlib.Data.Finset.Powerset

/-!
# Answer Set Programming and Disjunctive Logic Program Reduction

This module formalizes disjunctive Answer Set Programming (ASP), the Gelfond–Lifschitz reduct,
answer sets, and the clause-to-rule transformation `dlp F` (`DLP(F)`) from Kabir and Meel,
*On Lower Bounding Minimal Model Count* (`arXiv:2407.09744`), Section 2 (`main.tex:240-263`)
and Appendix A (`main.tex:749-768`).

## Main definitions

* `Papers.arxiv_2407_09744.AspRule`, `Papers.arxiv_2407_09744.AspProgram`: propositional
  disjunctive logic program rules (`head`, `posBody`, `negBody`) and programs.
* `Papers.arxiv_2407_09744.AspProgram.reduct`: the Gelfond–Lifschitz reduct `P^M`
  (`main.tex:255`).
* `Papers.arxiv_2407_09744.AspProgram.IsAnswerSet`,
  `Papers.arxiv_2407_09744.AspProgram.answerSets`: answer sets `AS(P)` (`main.tex:256-257`).
* `Papers.arxiv_2407_09744.clauseToRule`, `Papers.arxiv_2407_09744.dlp`: transformation
  `DLP(F)` mapping a CNF formula to a negation-free disjunctive logic program (`main.tex:260-262`).

## Main results

* `Papers.arxiv_2407_09744.dlp_atoms`: `atoms(DLP(F)) = Var(F)`.
* `Papers.arxiv_2407_09744.dlp_reduct`: `DLP(F)^M = DLP(F)` (no default negation).
* `Papers.arxiv_2407_09744.mem_minModels_iff_mem_answerSets_dlp`: Appendix Lemma
  (`main.tex:749-751`), establishing `σ ∈ MinModels(F) ↔ trueVars F σ ∈ AS(DLP(F))`.
* `Papers.arxiv_2407_09744.minModelsEquivAnswerSetsDlp`,
  `Papers.arxiv_2407_09744.card_minModels_eq_card_answerSets_dlp`: one-to-one correspondence
  and cardinality equality between `MinModels(F)` and `AS(DLP(F))`.
-/

public section

namespace Papers.arxiv_2407_09744

open Cslib.Logic.PL

variable {V : Type*} [DecidableEq V]

/-! ### Disjunctive Answer Set Programs -/

/-- A propositional ASP rule `a₁ ∨ ⋯ ∨ aₖ ← b₁, …, bₘ, not c₁, …, not cₙ` (`main.tex:244`),
represented by its head atoms, positive body atoms, and negative body atoms. -/
@[ext]
structure AspRule (V : Type*) where
  /-- Head atoms `Head(r)`. -/
  head : Finset V
  /-- Positive body atoms `Body⁺(r)`. -/
  posBody : Finset V
  /-- Negative body atoms `Body⁻(r)`. -/
  negBody : Finset V
  deriving DecidableEq

/-- All atoms appearing in a rule `r`. -/
def AspRule.atoms (r : AspRule V) : Finset V :=
  r.head ∪ r.posBody ∪ r.negBody

/-- A rule is a constraint when its head is empty (`main.tex:250`). -/
def AspRule.IsConstraint (r : AspRule V) : Prop :=
  r.head = ∅

/-- An interpretation `M` satisfies a rule `r` (`M ⊨ r`, `main.tex:254`) when
`(Head(r) ∪ Body⁻(r)) ∩ M ≠ ∅` or `Body⁺(r) \ M ≠ ∅`. -/
@[expose] def AspRule.Satisfies (M : Finset V) (r : AspRule V) : Prop :=
  ((r.head ∪ r.negBody) ∩ M).Nonempty ∨ (r.posBody \ M).Nonempty

/-- Decidability of rule satisfaction. -/
instance instDecidableAspRuleSatisfies (M : Finset V) (r : AspRule V) :
    Decidable (r.Satisfies M) :=
  inferInstanceAs (Decidable (((r.head ∪ r.negBody) ∩ M).Nonempty ∨ (r.posBody \ M).Nonempty))

/-- A propositional answer set program is a list of rules (`Rules(P)`, `main.tex:247`). -/
abbrev AspProgram (V : Type*) := List (AspRule V)

/-- The set of atoms occurring in an ASP program (`atoms(P)`, `main.tex:247`). -/
def AspProgram.atoms (P : AspProgram V) : Finset V :=
  P.foldr (fun r acc ↦ r.atoms ∪ acc) ∅

/-- Membership in `P.atoms`. -/
theorem AspProgram.mem_atoms_iff {P : AspProgram V} {v : V} :
    v ∈ P.atoms ↔ ∃ r ∈ P, v ∈ r.atoms := by
  induction P with
  | nil => simp [AspProgram.atoms]
  | cons r rs ih =>
    simp only [AspProgram.atoms, List.foldr_cons, Finset.mem_union, List.mem_cons,
      exists_eq_or_imp]
    exact or_congr_right ih

/-- A program is disjunctive if some rule has at least two head atoms (`main.tex:251`). -/
def AspProgram.IsDisjunctive (P : AspProgram V) : Prop :=
  ∃ r ∈ P, 2 ≤ r.head.card

omit [DecidableEq V] in
/-- Characterization of `AspProgram.IsDisjunctive`. -/
theorem AspProgram.isDisjunctive_iff {P : AspProgram V} :
    P.IsDisjunctive ↔ ∃ r ∈ P, 2 ≤ r.head.card := by
  rfl

/-- An interpretation `M` satisfies every rule of `P`. -/
@[expose] def AspProgram.Satisfies (M : Finset V) (P : AspProgram V) : Prop :=
  ∀ r ∈ P, r.Satisfies M

/-- Decidability of program rule-satisfaction. -/
instance instDecidableAspProgramSatisfies (M : Finset V) (P : AspProgram V) :
    Decidable (P.Satisfies M) :=
  inferInstanceAs (Decidable (∀ r ∈ P, r.Satisfies M))

/-- An interpretation `M` over `atoms(P)` is a model of `P` (`M ⊨ P`, `main.tex:254`). -/
@[expose] def AspProgram.IsModel (P : AspProgram V) (M : Finset V) : Prop :=
  M ⊆ P.atoms ∧ P.Satisfies M

/-- Decidability of `AspProgram.IsModel`. -/
instance instDecidableAspProgramIsModel (P : AspProgram V) (M : Finset V) :
    Decidable (P.IsModel M) :=
  inferInstanceAs (Decidable (M ⊆ P.atoms ∧ P.Satisfies M))

/-- The Gelfond–Lifschitz reduct `P^M` (`main.tex:255`): keep rules whose negative body is
disjoint from `M`, and drop their negative body. -/
def AspProgram.reduct (P : AspProgram V) (M : Finset V) : AspProgram V :=
  (P.filter fun r ↦ decide (Disjoint r.negBody M)).map fun r ↦ ⟨r.head, r.posBody, ∅⟩

/-- An interpretation `M` is an answer set of `P` (`main.tex:256`) if `M` is a model of `P`
and no strict subset `M' ⊂ M` satisfies the Gelfond–Lifschitz reduct `P^M`. -/
@[expose] def AspProgram.IsAnswerSet (P : AspProgram V) (M : Finset V) : Prop :=
  P.IsModel M ∧ ∀ M' ∈ M.powerset, M' ≠ M → ¬ (P.reduct M).Satisfies M'

/-- Decidability of `AspProgram.IsAnswerSet`. -/
instance instDecidableAspProgramIsAnswerSet (P : AspProgram V) (M : Finset V) :
    Decidable (P.IsAnswerSet M) :=
  inferInstanceAs (Decidable (P.IsModel M ∧
    ∀ M' ∈ M.powerset, M' ≠ M → ¬ (P.reduct M).Satisfies M'))

/-- Characterization of `IsAnswerSet` using strict subset `M' ⊂ M` (`main.tex:256`). -/
theorem AspProgram.isAnswerSet_iff {P : AspProgram V} {M : Finset V} :
    P.IsAnswerSet M ↔ P.IsModel M ∧ ∀ M' : Finset V, M' ⊂ M → ¬ (P.reduct M).Satisfies M' := by
  simp only [AspProgram.IsAnswerSet, Finset.mem_powerset, Finset.ssubset_iff_subset_ne, and_imp]

/-- The finite set of answer sets of `P` (`AS(P)`, `main.tex:257`). -/
def AspProgram.answerSets (P : AspProgram V) : Finset (Finset V) :=
  P.atoms.powerset.filter (fun M ↦ P.IsAnswerSet M)

/-- Membership in `P.answerSets`. -/
theorem AspProgram.mem_answerSets_iff {P : AspProgram V} {M : Finset V} :
    M ∈ P.answerSets ↔ P.IsAnswerSet M := by
  simp only [AspProgram.answerSets, Finset.mem_filter, Finset.mem_powerset, and_iff_right_iff_imp]
  exact fun h ↦ h.1.1

/-! ### Transformation `DLP(F)` and Appendix Lemma (`main.tex:749-768`) -/

/-- Transform a CNF clause `c` into a negation-free disjunctive ASP rule (`main.tex:260-261`):
positive literals form the head and negative literals form the positive body. -/
def clauseToRule (c : Clause V) : AspRule V where
  head := ((c.filter fun l ↦ l.2 == true).map Prod.fst).toFinset
  posBody := ((c.filter fun l ↦ l.2 == false).map Prod.fst).toFinset
  negBody := ∅

/-- Transform a CNF formula `F` into a disjunctive logic program `DLP(F)` (`main.tex:260-262`). -/
def dlp (F : CNF V) : AspProgram V :=
  F.map clauseToRule

/-- Every clause of `F` translates to a rule in `DLP(F)`. -/
theorem clauseToRule_mem_dlp {F : CNF V} {c : Clause V} (hc : c ∈ F) :
    clauseToRule c ∈ dlp F :=
  List.mem_map.mpr ⟨c, hc, rfl⟩

/-- Membership in the head of `clauseToRule c`. -/
theorem mem_head_clauseToRule {c : Clause V} {v : V} :
    v ∈ (clauseToRule c).head ↔ (v, true) ∈ c := by
  simp only [clauseToRule, List.mem_toFinset, List.mem_map, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨⟨u, b⟩, ⟨hu, rfl⟩, rfl⟩
    exact hu
  · intro hv
    exact ⟨(v, true), ⟨hv, rfl⟩, rfl⟩

/-- Membership in the positive body of `clauseToRule c`. -/
theorem mem_posBody_clauseToRule {c : Clause V} {v : V} :
    v ∈ (clauseToRule c).posBody ↔ (v, false) ∈ c := by
  simp only [clauseToRule, List.mem_toFinset, List.mem_map, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨⟨u, b⟩, ⟨hu, rfl⟩, rfl⟩
    exact hu
  · intro hv
    exact ⟨(v, false), ⟨hv, rfl⟩, rfl⟩

/-- `clauseToRule c` has empty negative body. -/
@[simp] theorem negBody_clauseToRule (c : Clause V) : (clauseToRule c).negBody = ∅ := by
  rfl

/-- The atoms of `DLP(F)` coincide with the variables of `F`. -/
theorem dlp_atoms (F : CNF V) : (dlp F).atoms = F.vars.toFinset := by
  ext v
  simp only [AspProgram.mem_atoms_iff, dlp, List.mem_map, List.mem_toFinset, CNF.mem_vars]
  constructor
  · rintro ⟨_, ⟨c, hc, rfl⟩, hv⟩
    simp only [AspRule.atoms, negBody_clauseToRule, Finset.union_empty, Finset.mem_union,
      mem_head_clauseToRule, mem_posBody_clauseToRule] at hv
    rcases hv with hpos | hneg
    · exact ⟨c, hc, true, hpos⟩
    · exact ⟨c, hc, false, hneg⟩
  · rintro ⟨c, hc, b, hb⟩
    refine ⟨clauseToRule c, ⟨c, hc, rfl⟩, ?_⟩
    simp only [AspRule.atoms, negBody_clauseToRule, Finset.union_empty, Finset.mem_union,
      mem_head_clauseToRule, mem_posBody_clauseToRule]
    cases b
    · exact Or.inr hb
    · exact Or.inl hb

/-- Because `DLP(F)` contains no default negation, its Gelfond–Lifschitz reduct with respect to
any interpretation `M` equals `DLP(F)` itself (`main.tex:759-761`). -/
@[simp] theorem dlp_reduct (F : CNF V) (M : Finset V) : (dlp F).reduct M = dlp F := by
  unfold AspProgram.reduct dlp
  induction F with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons, List.filter_cons, negBody_clauseToRule, Finset.disjoint_empty_left,
      decide_true, List.map_cons]
    exact congrArg (List.cons (clauseToRule c)) ih

/-- An interpretation `M` satisfies `clauseToRule c` if and only if its indicator assignment
satisfies `c`. -/
theorem clauseToRule_satisfies_iff (c : Clause V) (M : Finset V) :
    (clauseToRule c).Satisfies M ↔ c.eval (fun v ↦ decide (v ∈ M)) = true := by
  simp only [AspRule.Satisfies, negBody_clauseToRule, Finset.union_empty, Clause.eval_eq_true_iff]
  constructor
  · rintro (⟨v, hv⟩ | ⟨v, hv⟩)
    · rw [Finset.mem_inter, mem_head_clauseToRule] at hv
      exact ⟨(v, true), hv.1, decide_eq_true hv.2⟩
    · rw [Finset.mem_sdiff, mem_posBody_clauseToRule] at hv
      exact ⟨(v, false), hv.1, decide_eq_false hv.2⟩
  · rintro ⟨⟨v, b⟩, hl, hval⟩
    cases b
    · refine Or.inr ⟨v, Finset.mem_sdiff.mpr ⟨mem_posBody_clauseToRule.mpr hl, ?_⟩⟩
      exact of_decide_eq_false hval
    · refine Or.inl ⟨v, Finset.mem_inter.mpr ⟨mem_head_clauseToRule.mpr hl, ?_⟩⟩
      exact of_decide_eq_true hval

/-- An interpretation `M` satisfies all rules of `DLP(F)` if and only if its indicator assignment
satisfies `F`. -/
theorem dlp_satisfies_iff (F : CNF V) (M : Finset V) :
    (dlp F).Satisfies M ↔ F.eval (fun v ↦ decide (v ∈ M)) = true := by
  simp only [AspProgram.Satisfies, dlp, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, CNF.eval_eq_true_iff]
  exact forall₂_congr fun c _ ↦ clauseToRule_satisfies_iff c M

/-- **Appendix Lemma** (`main.tex:749-751`, announced at `main.tex:262`): an assignment `σ` over
`Var(F)` is a minimal model of `F` if and only if its set of true variables `trueVars F σ` is an
answer set of `DLP(F)`. -/
theorem mem_minModels_iff_mem_answerSets_dlp {F : CNF V} {σ : F.vars.toFinset → Bool} :
    σ ∈ minModels F ↔ trueVars F σ ∈ (dlp F).answerSets := by
  rw [mem_minModels_iff, AspProgram.mem_answerSets_iff, AspProgram.isAnswerSet_iff,
    AspProgram.IsModel, dlp_atoms, dlp_reduct, dlp_satisfies_iff]
  have hsub : trueVars F σ ⊆ F.vars.toFinset := trueVars_subset_vars F σ
  have heval : IsModel F σ ↔ F.eval (fun v ↦ decide (v ∈ trueVars F σ)) = true := by
    rw [isModel_iff, eval_extendAssignment_eq_eval_trueVars]
  constructor
  · rintro ⟨hσ, hmin⟩
    refine ⟨⟨hsub, heval.mp hσ⟩, fun M' hssub hM' ↦ ?_⟩
    have hM'sub : M' ⊆ F.vars.toFinset := hssub.subset.trans hsub
    have hM'mod : IsModel F (ofTrueVars F M') := by
      rw [isModel_iff, extendAssignment_ofTrueVars hM'sub]
      exact (dlp_satisfies_iff F M').mp hM'
    have hle : ofTrueVars F M' ≤ σ := by
      rw [← trueVars_subset_iff, trueVars_ofTrueVars hM'sub]
      exact hssub.subset
    have heq := hmin (ofTrueVars F M') hM'mod hle
    have hMeq : M' = trueVars F σ := by
      rw [← trueVars_ofTrueVars hM'sub, heq]
    exact hssub.ne hMeq
  · rintro ⟨⟨-, hσeval⟩, hmin⟩
    refine ⟨heval.mpr hσeval, fun σ' hσ' hle ↦ ?_⟩
    by_contra hne
    have hssub : trueVars F σ' ⊂ trueVars F σ :=
      trueVars_ssubset_iff.mpr (lt_of_le_of_ne hle hne)
    apply hmin (trueVars F σ') hssub
    rw [dlp_satisfies_iff, ← eval_extendAssignment_eq_eval_trueVars]
    exact hσ'

/-- Characterization of `AS(DLP(F))` directly in terms of `minModels F`. -/
theorem mem_answerSets_dlp_iff {F : CNF V} {M : Finset V} :
    M ∈ (dlp F).answerSets ↔ M ⊆ F.vars.toFinset ∧ ofTrueVars F M ∈ minModels F := by
  constructor
  · intro hM
    have hsub : M ⊆ F.vars.toFinset := by
      rw [← dlp_atoms]
      exact (AspProgram.mem_answerSets_iff.mp hM).1.1
    refine ⟨hsub, ?_⟩
    rw [mem_minModels_iff_mem_answerSets_dlp, trueVars_ofTrueVars hsub]
    exact hM
  · rintro ⟨hsub, hmin⟩
    rw [mem_minModels_iff_mem_answerSets_dlp, trueVars_ofTrueVars hsub] at hmin
    exact hmin

/-- Explicit bijection between `MinModels(F)` and `AS(DLP(F))` (`main.tex:262`, `749-751`). -/
def minModelsEquivAnswerSetsDlp (F : CNF V) :
    {σ : F.vars.toFinset → Bool // σ ∈ minModels F} ≃
    {M : Finset V // M ∈ (dlp F).answerSets} where
  toFun σ := ⟨trueVars F σ.1, mem_minModels_iff_mem_answerSets_dlp.mp σ.2⟩
  invFun M := ⟨ofTrueVars F M.1, (mem_answerSets_dlp_iff.mp M.2).2⟩
  left_inv σ := Subtype.ext (ofTrueVars_trueVars F σ.1)
  right_inv M := Subtype.ext (trueVars_ofTrueVars (mem_answerSets_dlp_iff.mp M.2).1)

/-- `F` and `DLP(F)` have the exact same number of minimal models / answer sets. -/
theorem card_minModels_eq_card_answerSets_dlp (F : CNF V) :
    (minModels F).card = (dlp F).answerSets.card := by
  simpa only [Fintype.card_coe] using Fintype.card_congr (minModelsEquivAnswerSetsDlp F)

end Papers.arxiv_2407_09744
