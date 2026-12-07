module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander V. Gheorghiu, David J. Pym,
   "Semantic Foundations of Reductive Reasoning", arXiv:2412.14758,
   https://arxiv.org/abs/2412.14758. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.ProofTheory.HilbertCompleteness
public import Papers.arxiv_2412_14758.Denotational

/-!
# Tactical Semantics of Reductive Reasoning

Formalization of reduction-operator compositions (tacticals) and Milner's theory of tactical proof
as a proof-theoretic semantics for reduction operators (Sections 4.1 and 4.2) from Gheorghiu and
Pym, *"Semantic Foundations of Reductive Reasoning"* (`arXiv:2412.14758`,
`main.tex`). All declarations reside inside
`namespace Papers.arxiv_2412_14758`. In the definition of `ListRedOp.IsValid`, the procedure
membership binder quantifies over `π ∈ P` (written `\pi \in \propto` for `\pi \in \Pi` in the
compiled source); in the Alice–Bob wait-procedure illustration, waiting for arrivals at 11:57
(`717`) and 11:53 (`713`) yields `max 717 713 = 717 < 720`.

## Main declarations

- **List-valued reduction operators, procedures, and tactics**:
  `ListRedOp`, `ListRedOp.dom`, `Procedure`, `Procedure.dom`, `Tactic`, `Tactic.toListRedOp`,
  `Tactic.IsValid`, `ListRedOp.IsValid`, `Tactic.IsValid.toListRedOp_isValid`,
  `exists_isValid_listRedOp_not_liftable_to_validTactic`,
  `ListRedOp.IsValid.exists_valid_tactic_univ`.
- **Reduction-operator compositions (tacticals)**:
  `RedOpComposition`, `RedOpComposition.IsValid`, `listMapOption`, `evalProcedureChunks`,
  `procedureCompose`, `IsClosedUnderCompose`, `listRedOpSeq`, `tacticThen`,
  `tacticThen_toListRedOp`, `tacticThen_isValid`, `listRedOpSeq_isValid`, `seqComposition`,
  `seqComposition_isValid`, `exists_not_isValid_redOpComposition`.
- **Alice and Bob arrival-time event model**:
  `AliceBobEvent`, `AliceBobAchievesAt`, `AliceBobAchieves`, `waitProcedure`,
  `aliceBobListRedOp`, `aliceBobTactic`, `aliceBob_event_1153_achieves`,
  `aliceBob_wait_1157_1153`, `aliceBobTactic_isValidAt_iff`, `aliceBobTactic_isValid`,
  `aliceBobListRedOp_isValid`, `aliceBobEvening_not_isValid_causal`,
  `aliceBobEvening_not_isValid`.
- **Milner's proof-search machine and propositional instantiation**:
  `TarskianConsequence`, `TarskianConsequence.cut_list`, `GenSequent`, `genSequentPropFormEquiv`,
  `MilnerEvent`, `MilnerAchieves`, `IsAdmissibleRule`, `milnerProcedureOfAdmissible`,
  `milnerAdmissibleProcedures`, `milner_isValid_tactic_of_admissible`,
  `milner_admissible_of_isValid_listRedOp`, `milner_admissible_of_isValid_tactic`,
  `milner_isValid_listRedOp_iff_admissible`, `milner_exists_valid_tactic_iff_admissible`,
  `lkConsequence`, `lkConsequence_proves_iff_sequentValid`, `impRightListRedOp`, `impRightTactic`,
  `impRightTactic_isValid`, `axHeadListRedOp`, `impRight_seq_axHead_isValid`,
  `impRight_seq_axHead_closes_refl`, `unsoundDropPremiseOp`, `unsoundDropPremiseOp_not_isValid`.

## Source correspondence

- `main.tex` (Section 4.1,
  Compositions):
  `ListRedOp`, `RedOpComposition`, `RedOpComposition.IsValid`, `listRedOpSeq`, `tacticThen`,
  `tacticThen_isValid`, `listRedOpSeq_isValid`, `seqComposition`, `seqComposition_isValid`,
  `exists_not_isValid_redOpComposition`.
- `main.tex` (Section 4.2, Definitions of Tactic,
  Validity for Tactics, and Validity for Reduction Operators):
  `Procedure`, `Tactic`, `Tactic.toListRedOp`, `Tactic.IsValid`, `ListRedOp.IsValid`,
  `Tactic.IsValid.toListRedOp_isValid`, `exists_isValid_listRedOp_not_liftable_to_validTactic`,
  `ListRedOp.IsValid.exists_valid_tactic_univ`.
- `main.tex` (Examples 14–15 and Section 4.2 wait-procedure
  and evening-deadline examples):
  `AliceBobEvent`, `AliceBobAchievesAt`, `AliceBobAchieves`, `waitProcedure`,
  `aliceBobListRedOp`, `aliceBobTactic`, `aliceBob_event_1153_achieves`,
  `aliceBob_wait_1157_1153`, `aliceBobTactic_isValidAt_iff`, `aliceBobTactic_isValid`,
  `aliceBobListRedOp_isValid`, `aliceBobEvening_not_isValid_causal`,
  `aliceBobEvening_not_isValid`.
- `main.tex` (Example 19, Milner's
  Proof-search Machine):
  `TarskianConsequence`, `GenSequent`, `genSequentPropFormEquiv`, `MilnerEvent`, `MilnerAchieves`,
  `IsAdmissibleRule`, `milnerProcedureOfAdmissible`, `milnerAdmissibleProcedures`,
  `milner_isValid_tactic_of_admissible`, `milner_admissible_of_isValid_listRedOp`,
  `milner_admissible_of_isValid_tactic`, `milner_isValid_listRedOp_iff_admissible`,
  `milner_exists_valid_tactic_iff_admissible`, `lkConsequence`, `impRightTactic_isValid`,
  `impRight_seq_axHead_isValid`, `unsoundDropPremiseOp_not_isValid`.

## Formalization Notes

None.
-/

public section

universe u v

namespace Papers.arxiv_2412_14758

/-! ### List-Valued Reduction Operators, Procedures, and Tactics -/

section TacticalCore

/-- A list-valued reduction operator on `Goals` is a partial map `Goals ⇀ List Goals`
assigning a putative goal to an ordered list of sufficient subgoals. -/
abbrev ListRedOp (Goals : Type u) : Type u := Goals → Option (List Goals)

/-- A Milner procedure on `Events` is a partial map `List Events ⇀ Events` combining events
achieving subgoals into an event achieving the parent goal. -/
abbrev Procedure (Events : Type v) : Type v := List Events → Option Events

/-- A Milner tactic over goals `Goals`, events `Events`, and procedure set `P` is a partial map
`Goals ⇀ List Goals × P`, pairing each generated subgoal list with a justifying procedure. -/
abbrev Tactic (Goals : Type u) (Events : Type v) (P : Set (Procedure Events)) :
    Type (max u v) :=
  Goals → Option (List Goals × {π // π ∈ P})

variable {Goals : Type u} {Events : Type v} {P : Set (Procedure Events)}

/-- Domain of applicability of a list-valued reduction operator `ρ`. -/
@[expose]
def ListRedOp.dom (ρ : ListRedOp Goals) : Set Goals := {G | (ρ G).isSome}

/-- Definitional expansion of `ListRedOp.dom`. -/
lemma ListRedOp.dom_def (ρ : ListRedOp Goals) : ρ.dom = {G | (ρ G).isSome} := rfl

/-- Membership characterization for `ListRedOp.dom`. -/
@[simp, grind =] theorem ListRedOp.mem_dom_iff {ρ : ListRedOp Goals} {G : Goals} :
    G ∈ ρ.dom ↔ ∃ subgoals, ρ G = some subgoals := by
  simp [ListRedOp.dom, Option.isSome_iff_exists]

/-- Domain of applicability of a procedure `π`. -/
@[expose]
def Procedure.dom (π : Procedure Events) : Set (List Events) := {es | (π es).isSome}

/-- Definitional expansion of `Procedure.dom`. -/
lemma Procedure.dom_def (π : Procedure Events) : π.dom = {es | (π es).isSome} := rfl

/-- Membership characterization for `Procedure.dom`. -/
@[simp, grind =] theorem Procedure.mem_dom_iff {π : Procedure Events} {es : List Events} :
    es ∈ π.dom ↔ ∃ e, π es = some e := by
  simp [Procedure.dom, Option.isSome_iff_exists]

/-- Underlying list-valued reduction operator obtained by forgetting the justifying procedure
of a tactic `τ`. -/
@[expose]
def Tactic.toListRedOp (τ : Tactic Goals Events P) : ListRedOp Goals :=
  fun G ↦ (τ G).map Prod.fst

/-- Definitional expansion of `Tactic.toListRedOp`. -/
lemma Tactic.toListRedOp_def (τ : Tactic Goals Events P) :
    τ.toListRedOp = fun G ↦ (τ G).map Prod.fst := rfl

/-- Pointwise evaluation of `Tactic.toListRedOp`. -/
@[simp, grind =] theorem Tactic.toListRedOp_apply (τ : Tactic Goals Events P) (G : Goals) :
    τ.toListRedOp G = (τ G).map Prod.fst := rfl

/-- Characterization of `τ.toListRedOp G = some subgoals` in terms of `τ G`. -/
theorem Tactic.toListRedOp_eq_some_iff {τ : Tactic Goals Events P} {G : Goals}
    {subgoals : List Goals} :
    τ.toListRedOp G = some subgoals ↔ ∃ π : {π // π ∈ P}, τ G = some (subgoals, π) := by
  constructor
  · intro h
    rw [Tactic.toListRedOp_apply, Option.map_eq_some_iff] at h
    rcases h with ⟨⟨gs, π⟩, hτG, rfl⟩
    exact ⟨π, hτG⟩
  · rintro ⟨π, hτG⟩
    simp [hτG]

/-- Characterization of `τ.toListRedOp G = none` in terms of `τ G`. -/
theorem Tactic.toListRedOp_eq_none_iff {τ : Tactic Goals Events P} {G : Goals} :
    τ.toListRedOp G = none ↔ τ G = none := by
  simp

/-- Validity for tactics (Milner): whenever `τ G = some (subgoals, π)` and `es` achieves
`subgoals` elementwise, the chosen procedure `π.1` produces an event `e` achieving `G`. -/
@[expose]
def Tactic.IsValid (Achieves : Goals → Events → Prop) (τ : Tactic Goals Events P) : Prop :=
  ∀ G subgoals π, τ G = some (subgoals, π) →
    ∀ es : List Events, List.Forall₂ Achieves subgoals es →
      ∃ e : Events, π.1 es = some e ∧ Achieves G e

/-- Definitional expansion of `Tactic.IsValid`. -/
lemma Tactic.isValid_def (Achieves : Goals → Events → Prop) (τ : Tactic Goals Events P) :
    Tactic.IsValid Achieves τ =
      (∀ G subgoals π, τ G = some (subgoals, π) →
        ∀ es : List Events, List.Forall₂ Achieves subgoals es →
          ∃ e : Events, π.1 es = some e ∧ Achieves G e) := rfl

/-- Characterization of `Tactic.IsValid`. -/
@[simp, grind =] theorem Tactic.isValid_iff {Achieves : Goals → Events → Prop}
    {τ : Tactic Goals Events P} :
    Tactic.IsValid Achieves τ ↔
      ∀ G subgoals π, τ G = some (subgoals, π) →
        ∀ es : List Events, List.Forall₂ Achieves subgoals es →
          ∃ e : Events, π.1 es = some e ∧ Achieves G e := Iff.rfl

/-- Validity for list-valued reduction operators: whenever `ρ G = some subgoals` and `es` achieves
`subgoals` elementwise, there exists a procedure `π ∈ P` producing an event `e` achieving `G`. -/
@[expose]
def ListRedOp.IsValid (Achieves : Goals → Events → Prop) (P : Set (Procedure Events))
    (ρ : ListRedOp Goals) : Prop :=
  ∀ G subgoals, ρ G = some subgoals →
    ∀ es : List Events, List.Forall₂ Achieves subgoals es →
      ∃ π ∈ P, ∃ e : Events, π es = some e ∧ Achieves G e

/-- Definitional expansion of `ListRedOp.IsValid`. -/
lemma ListRedOp.isValid_def (Achieves : Goals → Events → Prop) (P : Set (Procedure Events))
    (ρ : ListRedOp Goals) :
    ListRedOp.IsValid Achieves P ρ =
      (∀ G subgoals, ρ G = some subgoals →
        ∀ es : List Events, List.Forall₂ Achieves subgoals es →
          ∃ π ∈ P, ∃ e : Events, π es = some e ∧ Achieves G e) := rfl

/-- Characterization of `ListRedOp.IsValid`. -/
@[simp, grind =] theorem ListRedOp.isValid_iff {Achieves : Goals → Events → Prop}
    {P : Set (Procedure Events)} {ρ : ListRedOp Goals} :
    ListRedOp.IsValid Achieves P ρ ↔
      ∀ G subgoals, ρ G = some subgoals →
        ∀ es : List Events, List.Forall₂ Achieves subgoals es →
          ∃ π ∈ P, ∃ e : Events, π es = some e ∧ Achieves G e := Iff.rfl

/-- Monotonicity of `ListRedOp.IsValid` with respect to enlargement of the procedure set `P`. -/
theorem ListRedOp.IsValid.mono {Achieves : Goals → Events → Prop}
    {P₁ P₂ : Set (Procedure Events)} (hP : P₁ ⊆ P₂) {ρ : ListRedOp Goals}
    (hρ : ListRedOp.IsValid Achieves P₁ ρ) :
    ListRedOp.IsValid Achieves P₂ ρ := by
  intro G subgoals hG es hes
  rcases hρ G subgoals hG es hes with ⟨π, hπ, e, hπe, hGe⟩
  exact ⟨π, hP hπ, e, hπe, hGe⟩

/-- Every valid tactic induces a valid underlying list-valued reduction operator. -/
theorem Tactic.IsValid.toListRedOp_isValid {Achieves : Goals → Events → Prop}
    {τ : Tactic Goals Events P} (hτ : Tactic.IsValid Achieves τ) :
    ListRedOp.IsValid Achieves P τ.toListRedOp := by
  intro G subgoals hG es hes
  rcases (Tactic.toListRedOp_eq_some_iff).1 hG with ⟨π, hτG⟩
  exact ⟨π.1, π.2, hτ G subgoals π hτG es hes⟩

/-- Sharpness witness: `ListRedOp.IsValid` (where `∃ π ∈ P` lies inside `∀ es`) is strictly weaker
than lifting to a uniform valid tactic `τ` with `τ.toListRedOp = ρ` when `P` contains
input-dependent procedures. -/
theorem exists_isValid_listRedOp_not_liftable_to_validTactic :
    ∃ (Achieves : Bool → Bool → Prop) (P : Set (Procedure Bool)) (ρ : ListRedOp Bool),
      ListRedOp.IsValid Achieves P ρ ∧
        ¬ ∃ τ : Tactic Bool Bool P, τ.toListRedOp = ρ ∧ Tactic.IsValid Achieves τ := by
  let Achieves : Bool → Bool → Prop := fun g e ↦ g = true ∨ e = true
  let πFalse : Procedure Bool := fun es ↦ if es = [false] then some true else none
  let πTrue : Procedure Bool := fun es ↦ if es = [true] then some true else none
  let P : Set (Procedure Bool) := {πFalse, πTrue}
  let ρ : ListRedOp Bool := fun g ↦ if g = false then some [true] else none
  refine ⟨Achieves, P, ρ, ?_, ?_⟩
  · intro G subgoals hG es hes
    cases G with
    | true => simp [ρ] at hG
    | false =>
      simp only [ρ, ↓reduceIte, Option.some.injEq] at hG
      subst hG
      cases hes with
      | @cons _ e _ _ _ hnil =>
        cases hnil
        cases e with
        | false => exact ⟨πFalse, Or.inl rfl, true, by simp [πFalse], Or.inr rfl⟩
        | true => exact ⟨πTrue, Or.inr rfl, true, by simp [πTrue], Or.inr rfl⟩
  · rintro ⟨τ, hto, hvalid⟩
    have hρfalse : τ.toListRedOp false = some [true] := by rw [hto]; rfl
    rcases (Tactic.toListRedOp_eq_some_iff).1 hρfalse with ⟨π, hτfalse⟩
    rcases π.2 with hπ | hπ
    · have hes : List.Forall₂ Achieves [true] [true] := .cons (Or.inl rfl) .nil
      rcases hvalid false [true] π hτfalse [true] hes with ⟨e, he, _⟩
      rw [hπ] at he; simp [πFalse] at he
    · have hes : List.Forall₂ Achieves [true] [false] := .cons (Or.inl rfl) .nil
      rcases hvalid false [true] π hτfalse [false] hes with ⟨e, he, _⟩
      rw [hπ] at he; simp [πTrue] at he

/-- When all procedures are permitted (`P = Set.univ`), every valid reduction operator lifts to a
valid tactic with the same underlying reduction operator. -/
theorem ListRedOp.IsValid.exists_valid_tactic_univ {Achieves : Goals → Events → Prop}
    {ρ : ListRedOp Goals} (hρ : ListRedOp.IsValid Achieves Set.univ ρ) :
    ∃ τ : Tactic Goals Events Set.univ,
      τ.toListRedOp = ρ ∧ Tactic.IsValid Achieves τ := by
  classical
  let τ : Tactic Goals Events Set.univ := fun G ↦
    match hG : ρ G with
    | none => none
    | some subgoals =>
      let π : Procedure Events := fun es ↦
        if hes : List.Forall₂ Achieves subgoals es then
          some (hρ G subgoals hG es hes).choose_spec.2.choose
        else none
      some (subgoals, ⟨π, Set.mem_univ _⟩)
  refine ⟨τ, ?_, ?_⟩
  · funext G
    simp only [Tactic.toListRedOp_apply, τ]
    split <;> simp_all
  · intro G subgoals π hτG es hes
    simp only [τ] at hτG
    split at hτG
    · cases hτG
    · rename_i subgoals' hG
      simp only [Option.some.injEq, Prod.mk.injEq] at hτG
      rcases hτG with ⟨rfl, rfl⟩
      refine ⟨(hρ G subgoals' hG es hes).choose_spec.2.choose, ?_,
        (hρ G subgoals' hG es hes).choose_spec.2.choose_spec.2⟩
      simp [hes]

end TacticalCore

/-! ### Reduction-Operator Compositions (Tacticals) -/

section Compositions

/-- An `n`-ary composition (tactical) on list-valued reduction operators is a partial map
`(Fin n → ListRedOp Goals) ⇀ ListRedOp Goals`. -/
abbrev RedOpComposition (Goals : Type u) (n : ℕ) : Type u :=
  (Fin n → ListRedOp Goals) → Option (ListRedOp Goals)

variable {Goals : Type u} {Events : Type v} {P : Set (Procedure Events)}

/-- Validity of an `n`-ary reduction-operator composition with respect to `Achieves` and `P`:
whenever all `n` input reduction operators are valid and the composition yields `some ρ`, the
output reduction operator `ρ` is valid. -/
@[expose]
def RedOpComposition.IsValid {n : ℕ} (Achieves : Goals → Events → Prop)
    (P : Set (Procedure Events)) (comp : RedOpComposition Goals n) : Prop :=
  ∀ (ρs : Fin n → ListRedOp Goals) (ρ : ListRedOp Goals),
    (∀ i : Fin n, ListRedOp.IsValid Achieves P (ρs i)) →
    comp ρs = some ρ →
    ListRedOp.IsValid Achieves P ρ

/-- Definitional expansion of `RedOpComposition.IsValid`. -/
lemma RedOpComposition.isValid_def {n : ℕ} (Achieves : Goals → Events → Prop)
    (P : Set (Procedure Events)) (comp : RedOpComposition Goals n) :
    RedOpComposition.IsValid Achieves P comp =
      (∀ (ρs : Fin n → ListRedOp Goals) (ρ : ListRedOp Goals),
        (∀ i : Fin n, ListRedOp.IsValid Achieves P (ρs i)) →
        comp ρs = some ρ →
        ListRedOp.IsValid Achieves P ρ) := rfl

/-- Characterization of `RedOpComposition.IsValid`. -/
@[simp, grind =] theorem RedOpComposition.isValid_iff {n : ℕ} {Achieves : Goals → Events → Prop}
    {P : Set (Procedure Events)} {comp : RedOpComposition Goals n} :
    RedOpComposition.IsValid Achieves P comp ↔
      ∀ (ρs : Fin n → ListRedOp Goals) (ρ : ListRedOp Goals),
        (∀ i : Fin n, ListRedOp.IsValid Achieves P (ρs i)) →
        comp ρs = some ρ →
        ListRedOp.IsValid Achieves P ρ := Iff.rfl

/-- Traversal of a list under a partial map `f : α → Option β`, succeeding precisely when `f`
succeeds on every element of the list. -/
@[expose]
def listMapOption {α : Type u} {β : Type v} (f : α → Option β) : List α → Option (List β)
  | [] => some []
  | a :: as =>
    match f a, listMapOption f as with
    | some b, some bs => some (b :: bs)
    | _, _ => none

/-- Evaluation of `listMapOption` on the empty list. -/
@[simp, grind =] theorem listMapOption_nil {α : Type u} {β : Type v} (f : α → Option β) :
    listMapOption f [] = some [] := rfl

/-- Evaluation of `listMapOption` on a cons list. -/
lemma listMapOption_cons {α : Type u} {β : Type v} (f : α → Option β) (a : α) (as : List α) :
    listMapOption f (a :: as) =
      match f a, listMapOption f as with
      | some b, some bs => some (b :: bs)
      | _, _ => none := rfl

/-- `listMapOption f as = some bs` iff `f` maps `as` to `bs` elementwise. -/
theorem listMapOption_eq_some_iff {α : Type u} {β : Type v} {f : α → Option β}
    {as : List α} {bs : List β} :
    listMapOption f as = some bs ↔ List.Forall₂ (fun a b ↦ f a = some b) as bs := by
  induction as generalizing bs with
  | nil =>
    simp only [listMapOption_nil, Option.some.injEq, List.forall₂_nil_left_iff]
    exact eq_comm
  | cons a as ih =>
    constructor
    · intro h
      rw [listMapOption_cons] at h
      cases hfa : f a with
      | none => simp [hfa] at h
      | some b =>
        cases hrest : listMapOption f as with
        | none => simp [hfa, hrest] at h
        | some bs' =>
          simp only [hfa, hrest, Option.some.injEq] at h
          subst h
          exact .cons hfa (ih.1 hrest)
    · intro h
      cases h with
      | cons hfa hrest => rw [listMapOption_cons, hfa, ih.2 hrest]

private theorem listMapOption_map_fst (τ : Tactic Goals Events P) (gs : List Goals) :
    listMapOption τ.toListRedOp gs = (listMapOption τ gs).map (List.map Prod.fst) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [listMapOption_cons, listMapOption_cons, Tactic.toListRedOp_apply, ih]
    cases hτg : τ g <;> cases hrest : listMapOption τ gs <;> rfl

/-- Applies a list of `(arity, procedure)` chunks to consecutive slices of an event list,
returning `some` iff every slice matches its arity, every procedure succeeds, and no trailing
events remain. -/
@[expose]
def evalProcedureChunks : List (ℕ × Procedure Events) → List Events → Option (List Events)
  | [], [] => some []
  | [], _ :: _ => none
  | (n, π) :: rest, es =>
    if n ≤ es.length then
      match π (es.take n), evalProcedureChunks rest (es.drop n) with
      | some e, some es' => some (e :: es')
      | _, _ => none
    else none

/-- Evaluation of `evalProcedureChunks` on empty chunks and empty events. -/
@[simp, grind =] theorem evalProcedureChunks_nil_nil :
    evalProcedureChunks ([] : List (ℕ × Procedure Events)) [] = some [] := rfl

/-- Evaluation of `evalProcedureChunks` on empty chunks and nonempty events. -/
@[simp, grind =] theorem evalProcedureChunks_nil_cons (e : Events) (es : List Events) :
    evalProcedureChunks ([] : List (ℕ × Procedure Events)) (e :: es) = none := rfl

/-- Evaluation of `evalProcedureChunks` on a cons chunk list. -/
lemma evalProcedureChunks_cons (n : ℕ) (π : Procedure Events)
    (rest : List (ℕ × Procedure Events)) (es : List Events) :
    evalProcedureChunks ((n, π) :: rest) es =
      if n ≤ es.length then
        match π (es.take n), evalProcedureChunks rest (es.drop n) with
        | some e, some es' => some (e :: es')
        | _, _ => none
      else none := rfl

/-- Sequential composition of an outer procedure `π₁` with a list of `(arity, inner procedure)`
chunks: partitions the input events according to the chunk arities, runs each inner procedure on
its slice, and feeds the resulting events to `π₁`. -/
@[expose]
def procedureCompose (π₁ : Procedure Events) (chunks : List (ℕ × Procedure Events)) :
    Procedure Events :=
  fun es ↦ (evalProcedureChunks chunks es).bind π₁

/-- Definitional expansion of `procedureCompose`. -/
lemma procedureCompose_def (π₁ : Procedure Events) (chunks : List (ℕ × Procedure Events)) :
    procedureCompose π₁ chunks = fun es ↦ (evalProcedureChunks chunks es).bind π₁ := rfl

/-- Pointwise evaluation of `procedureCompose`. -/
@[simp, grind =] theorem procedureCompose_apply (π₁ : Procedure Events)
    (chunks : List (ℕ × Procedure Events)) (es : List Events) :
    procedureCompose π₁ chunks es = (evalProcedureChunks chunks es).bind π₁ := rfl

/-- Closure of a procedure set `P` under sequential composition `procedureCompose`. -/
@[expose]
def IsClosedUnderCompose (P : Set (Procedure Events)) : Prop :=
  ∀ π₁ ∈ P, ∀ chunks : List (ℕ × Procedure Events),
    (∀ c ∈ chunks, c.2 ∈ P) → procedureCompose π₁ chunks ∈ P

/-- Definitional expansion of `IsClosedUnderCompose`. -/
lemma isClosedUnderCompose_def (P : Set (Procedure Events)) :
    IsClosedUnderCompose P =
      (∀ π₁ ∈ P, ∀ chunks : List (ℕ × Procedure Events),
        (∀ c ∈ chunks, c.2 ∈ P) → procedureCompose π₁ chunks ∈ P) := rfl

/-- Characterization of `IsClosedUnderCompose`. -/
@[simp, grind =] theorem isClosedUnderCompose_iff {P : Set (Procedure Events)} :
    IsClosedUnderCompose P ↔
      ∀ π₁ ∈ P, ∀ chunks : List (ℕ × Procedure Events),
        (∀ c ∈ chunks, c.2 ∈ P) → procedureCompose π₁ chunks ∈ P := Iff.rfl

/-- The full set of all procedures `Set.univ` is closed under `procedureCompose`. -/
theorem isClosedUnderCompose_univ :
    IsClosedUnderCompose (Set.univ : Set (Procedure Events)) :=
  fun _ _ _ _ ↦ Set.mem_univ _

private theorem forall₂_append_split {α : Type u} {β : Type v} {R : α → β → Prop}
    {l₁ l₂ : List α} {es : List β} (h : List.Forall₂ R (l₁ ++ l₂) es) :
    l₁.length ≤ es.length ∧
      List.Forall₂ R l₁ (es.take l₁.length) ∧
      List.Forall₂ R l₂ (es.drop l₁.length) := by
  induction l₁ generalizing es with
  | nil => exact ⟨Nat.zero_le _, .nil, by simpa using h⟩
  | cons a l₁ ih =>
    cases h with
    | cons hab hrest =>
      rcases ih hrest with ⟨hlen, htake, hdrop⟩
      exact ⟨Nat.succ_le_succ hlen, .cons hab htake, hdrop⟩

/-- Sequential composition of two list-valued reduction operators: applies `ρ₁` to `G` and then
applies `ρ₂` to every resulting subgoal, flattening all generated subgoal lists. -/
@[expose]
def listRedOpSeq (ρ₁ ρ₂ : ListRedOp Goals) : ListRedOp Goals :=
  fun G ↦
    match ρ₁ G with
    | none => none
    | some gs =>
      match listMapOption ρ₂ gs with
      | none => none
      | some gss => some gss.flatten

/-- Definitional expansion of `listRedOpSeq`. -/
lemma listRedOpSeq_def (ρ₁ ρ₂ : ListRedOp Goals) (G : Goals) :
    listRedOpSeq ρ₁ ρ₂ G =
      match ρ₁ G with
      | none => none
      | some gs =>
        match listMapOption ρ₂ gs with
        | none => none
        | some gss => some gss.flatten := rfl

/-- Sequential composition (`then` tactical) of two tactics `τ₁` and `τ₂` over a procedure set `P`
closed under `procedureCompose`. -/
@[expose]
def tacticThen (hP : IsClosedUnderCompose P) (τ₁ τ₂ : Tactic Goals Events P) :
    Tactic Goals Events P :=
  fun G ↦
    match τ₁ G with
    | none => none
    | some (gs, π₁) =>
      match listMapOption τ₂ gs with
      | none => none
      | some pairs =>
        some ((pairs.map Prod.fst).flatten,
          ⟨procedureCompose π₁.1 (pairs.map (fun p ↦ (p.1.length, p.2.1))),
            hP π₁.1 π₁.2 _ (fun c hc ↦ by
              rcases List.mem_map.1 hc with ⟨p, _, rfl⟩
              exact p.2.2)⟩)

/-- Definitional expansion of `tacticThen`. -/
lemma tacticThen_def (hP : IsClosedUnderCompose P) (τ₁ τ₂ : Tactic Goals Events P) (G : Goals) :
    tacticThen hP τ₁ τ₂ G =
      match τ₁ G with
      | none => none
      | some (gs, π₁) =>
        match listMapOption τ₂ gs with
        | none => none
        | some pairs =>
          some ((pairs.map Prod.fst).flatten,
            ⟨procedureCompose π₁.1 (pairs.map (fun p ↦ (p.1.length, p.2.1))),
              hP π₁.1 π₁.2 _ (fun c hc ↦ by
                rcases List.mem_map.1 hc with ⟨p, _, rfl⟩
                exact p.2.2)⟩) := rfl

/-- The underlying reduction operator of `tacticThen hP τ₁ τ₂` coincides with
`listRedOpSeq τ₁.toListRedOp τ₂.toListRedOp`. -/
theorem tacticThen_toListRedOp (hP : IsClosedUnderCompose P) (τ₁ τ₂ : Tactic Goals Events P) :
    (tacticThen hP τ₁ τ₂).toListRedOp = listRedOpSeq τ₁.toListRedOp τ₂.toListRedOp := by
  funext G
  simp only [Tactic.toListRedOp_apply, tacticThen_def, listRedOpSeq_def]
  cases h1 : τ₁ G with
  | none => rfl
  | some p =>
    rcases p with ⟨gs, π₁⟩
    simp only [Option.map_some, listMapOption_map_fst]
    cases h2 : listMapOption τ₂ gs <;> rfl

private theorem evalProcedureChunks_of_tactic_forall₂ {Achieves : Goals → Events → Prop}
    {τ₂ : Tactic Goals Events P} (hτ₂ : Tactic.IsValid Achieves τ₂)
    {gs : List Goals} {pairs : List (List Goals × {π // π ∈ P})}
    (hmap : List.Forall₂ (fun g p ↦ τ₂ g = some p) gs pairs) :
    ∀ {es : List Events}, List.Forall₂ Achieves (pairs.map Prod.fst).flatten es →
      ∃ esMid : List Events,
        evalProcedureChunks (pairs.map (fun p ↦ (p.1.length, p.2.1))) es = some esMid ∧
        List.Forall₂ Achieves gs esMid := by
  induction hmap with
  | nil =>
    intro es hes
    cases hes
    exact ⟨[], rfl, .nil⟩
  | @cons g p gs pairs hτ₂g _ ih =>
    intro es hes
    rcases p with ⟨subg, π₂⟩
    simp only [List.map_cons, List.flatten_cons] at hes ⊢
    rcases forall₂_append_split hes with ⟨hlen, htake, hdrop⟩
    rcases hτ₂ g subg π₂ hτ₂g (es.take subg.length) htake with ⟨e, hπ₂e, hge⟩
    rcases ih hdrop with ⟨esMid, heval, hgsMid⟩
    refine ⟨e :: esMid, ?_, .cons hge hgsMid⟩
    simp [evalProcedureChunks_cons, hlen, hπ₂e, heval]

/-- Sequential tactic composition `tacticThen` preserves tactic validity. -/
theorem tacticThen_isValid {Achieves : Goals → Events → Prop} (hP : IsClosedUnderCompose P)
    {τ₁ τ₂ : Tactic Goals Events P} (hτ₁ : Tactic.IsValid Achieves τ₁)
    (hτ₂ : Tactic.IsValid Achieves τ₂) :
    Tactic.IsValid Achieves (tacticThen hP τ₁ τ₂) := by
  intro G subgoals π hG es hes
  rw [tacticThen_def] at hG
  cases h1 : τ₁ G with
  | none => simp [h1] at hG
  | some p₁ =>
    rcases p₁ with ⟨gs, π₁⟩
    simp only [h1] at hG
    cases h2 : listMapOption τ₂ gs with
    | none => simp [h2] at hG
    | some pairs =>
      simp only [h2, Option.some.injEq, Prod.mk.injEq] at hG
      rcases hG with ⟨rfl, rfl⟩
      have hmap : List.Forall₂ (fun g p ↦ τ₂ g = some p) gs pairs :=
        (listMapOption_eq_some_iff).1 h2
      rcases evalProcedureChunks_of_tactic_forall₂ hτ₂ hmap hes with ⟨esMid, heval, hgsMid⟩
      rcases hτ₁ G gs π₁ h1 esMid hgsMid with ⟨eOut, hπ₁e, hGe⟩
      exact ⟨eOut, by simp [heval, hπ₁e], hGe⟩

private theorem evalProcedureChunks_of_listRedOp_forall₂ {Achieves : Goals → Events → Prop}
    {ρ₂ : ListRedOp Goals} (hρ₂ : ListRedOp.IsValid Achieves P ρ₂)
    {gs : List Goals} {gss : List (List Goals)}
    (hmap : List.Forall₂ (fun g subg ↦ ρ₂ g = some subg) gs gss) :
    ∀ {es : List Events}, List.Forall₂ Achieves gss.flatten es →
      ∃ chunks : List (ℕ × Procedure Events), (∀ c ∈ chunks, c.2 ∈ P) ∧
        ∃ esMid : List Events,
          evalProcedureChunks chunks es = some esMid ∧
          List.Forall₂ Achieves gs esMid := by
  induction hmap with
  | nil =>
    intro es hes
    cases hes
    exact ⟨[], (fun _ hc ↦ nomatch hc), [], rfl, .nil⟩
  | @cons g subg gs gss hρ₂g _ ih =>
    intro es hes
    simp only [List.flatten_cons] at hes
    rcases forall₂_append_split hes with ⟨hlen, htake, hdrop⟩
    rcases hρ₂ g subg hρ₂g (es.take subg.length) htake with ⟨π₂, hπ₂P, e, hπ₂e, hge⟩
    rcases ih hdrop with ⟨chunks, hchunks, esMid, heval, hgsMid⟩
    refine ⟨(subg.length, π₂) :: chunks, ?_, e :: esMid, ?_, .cons hge hgsMid⟩
    · intro c hc
      rcases List.mem_cons.1 hc with rfl | hmem
      · exact hπ₂P
      · exact hchunks c hmem
    · simp [evalProcedureChunks_cons, hlen, hπ₂e, heval]

/-- Sequential composition `listRedOpSeq` preserves reduction-operator validity whenever `P` is
closed under `procedureCompose`. -/
theorem listRedOpSeq_isValid {Achieves : Goals → Events → Prop} (hP : IsClosedUnderCompose P)
    {ρ₁ ρ₂ : ListRedOp Goals} (hρ₁ : ListRedOp.IsValid Achieves P ρ₁)
    (hρ₂ : ListRedOp.IsValid Achieves P ρ₂) :
    ListRedOp.IsValid Achieves P (listRedOpSeq ρ₁ ρ₂) := by
  intro G subgoals hG es hes
  rw [listRedOpSeq_def] at hG
  cases h1 : ρ₁ G with
  | none => simp [h1] at hG
  | some gs =>
    simp only [h1] at hG
    cases h2 : listMapOption ρ₂ gs with
    | none => simp [h2] at hG
    | some gss =>
      simp only [h2, Option.some.injEq] at hG
      subst hG
      have hmap : List.Forall₂ (fun g subg ↦ ρ₂ g = some subg) gs gss :=
        (listMapOption_eq_some_iff).1 h2
      rcases evalProcedureChunks_of_listRedOp_forall₂ hρ₂ hmap hes with
        ⟨chunks, hchunks, esMid, heval, hgsMid⟩
      rcases hρ₁ G gs h1 esMid hgsMid with ⟨π₁, hπ₁P, eOut, hπ₁e, hGe⟩
      exact ⟨procedureCompose π₁ chunks, hP π₁ hπ₁P chunks hchunks, eOut,
        by simp [heval, hπ₁e], hGe⟩

/-- Binary sequential composition packaged as a `RedOpComposition Goals 2`. -/
@[expose]
def seqComposition (Goals : Type u) : RedOpComposition Goals 2 :=
  fun ρs ↦ some (listRedOpSeq (ρs 0) (ρs 1))

/-- Definitional expansion of `seqComposition`. -/
lemma seqComposition_def (Goals : Type u) (ρs : Fin 2 → ListRedOp Goals) :
    seqComposition Goals ρs = some (listRedOpSeq (ρs 0) (ρs 1)) := rfl

/-- `seqComposition` is a valid binary reduction-operator composition whenever `P` is closed under
`procedureCompose`. -/
theorem seqComposition_isValid {Achieves : Goals → Events → Prop} (hP : IsClosedUnderCompose P) :
    RedOpComposition.IsValid Achieves P (seqComposition Goals) := by
  intro ρs ρ hvalid hcomp
  rw [seqComposition_def, Option.some.injEq] at hcomp
  subst hcomp
  exact listRedOpSeq_isValid hP (hvalid 0) (hvalid 1)

/-- Negative witness: a unary composition that ignores its input and maps every goal to `[]` is
invalid whenever some goal has no achieving event. -/
theorem exists_not_isValid_redOpComposition :
    ∃ (Achieves : Bool → Bool → Prop) (P : Set (Procedure Bool))
      (comp : RedOpComposition Bool 1),
      ¬ RedOpComposition.IsValid Achieves P comp := by
  let Achieves : Bool → Bool → Prop := fun g _ ↦ g = true
  let comp : RedOpComposition Bool 1 := fun _ ↦ some (fun _ ↦ some [])
  refine ⟨Achieves, Set.univ, comp, fun hvalid ↦ ?_⟩
  have hnone : ∀ i : Fin 1, ListRedOp.IsValid Achieves Set.univ (fun _ ↦ none) := by
    intro _ _ _ h
    cases h
  have hbad := hvalid (fun _ _ ↦ none) (fun _ ↦ some []) hnone rfl
  rcases hbad false [] rfl [] .nil with ⟨_, _, _, _, hfalse⟩
  exact Bool.noConfusion hfalse

end Compositions

/-! ### Alice and Bob Arrival-Time Event Model -/

section AliceBobExample

/-- Concrete timestamped events (measured in minutes after midnight on Saturday) for the
Alice–Bob meeting example. -/
inductive AliceBobEvent : Type
  /-- Alice and Bob meet under the clock at Waterloo Station at minute `t`. -/
  | met (t : ℕ) : AliceBobEvent
  /-- Alice arrives under the clock at Waterloo Station at minute `t`. -/
  | aliceArrived (t : ℕ) : AliceBobEvent
  /-- Bob arrives under the clock at Waterloo Station at minute `t`. -/
  | bobArrived (t : ℕ) : AliceBobEvent
  deriving DecidableEq

/-- `AliceBobEvent` is inhabited by `AliceBobEvent.met 0`. -/
instance : Inhabited AliceBobEvent := ⟨.met 0⟩

/-- Deadline-parameterized achievement relation on `AliceBobGoal`: meeting must happen strictly
before `meetBefore` minutes, while Alice's and Bob's arrivals must happen strictly before
`arriveBefore` minutes. -/
@[expose]
def AliceBobAchievesAt (meetBefore arriveBefore : ℕ) : AliceBobGoal → AliceBobEvent → Prop
  | .meet, .met t => t < meetBefore
  | .aliceArrives, .aliceArrived t => t < arriveBefore
  | .bobArrives, .bobArrived t => t < arriveBefore
  | _, _ => False

/-- Characterization of `AliceBobAchievesAt` on `AliceBobGoal.meet`. -/
@[simp, grind =] theorem aliceBobAchievesAt_meet (m a : ℕ) (e : AliceBobEvent) :
    AliceBobAchievesAt m a .meet e ↔ ∃ t < m, e = .met t := by
  cases e <;> simp [AliceBobAchievesAt]

/-- Characterization of `AliceBobAchievesAt` on `AliceBobGoal.aliceArrives`. -/
@[simp, grind =] theorem aliceBobAchievesAt_aliceArrives (m a : ℕ) (e : AliceBobEvent) :
    AliceBobAchievesAt m a .aliceArrives e ↔ ∃ t < a, e = .aliceArrived t := by
  cases e <;> simp [AliceBobAchievesAt]

/-- Characterization of `AliceBobAchievesAt` on `AliceBobGoal.bobArrives`. -/
@[simp, grind =] theorem aliceBobAchievesAt_bobArrives (m a : ℕ) (e : AliceBobEvent) :
    AliceBobAchievesAt m a .bobArrives e ↔ ∃ t < a, e = .bobArrived t := by
  cases e <;> simp [AliceBobAchievesAt]

/-- Achievement relation for the Alice–Bob before-noon scenario (noon = `720` minutes after
midnight). -/
@[expose]
def AliceBobAchieves (g : AliceBobGoal) (e : AliceBobEvent) : Prop :=
  AliceBobAchievesAt 720 720 g e

/-- Definitional expansion of `AliceBobAchieves`. -/
lemma aliceBobAchieves_def (g : AliceBobGoal) (e : AliceBobEvent) :
    AliceBobAchieves g e = AliceBobAchievesAt 720 720 g e := rfl

/-- Characterization of `AliceBobAchieves` on `AliceBobGoal.meet`. -/
@[simp, grind =] theorem aliceBobAchieves_meet (e : AliceBobEvent) :
    AliceBobAchieves .meet e ↔ ∃ t < 720, e = .met t :=
  aliceBobAchievesAt_meet 720 720 e

/-- Characterization of `AliceBobAchieves` on `AliceBobGoal.aliceArrives`. -/
@[simp, grind =] theorem aliceBobAchieves_aliceArrives (e : AliceBobEvent) :
    AliceBobAchieves .aliceArrives e ↔ ∃ t < 720, e = .aliceArrived t :=
  aliceBobAchievesAt_aliceArrives 720 720 e

/-- Characterization of `AliceBobAchieves` on `AliceBobGoal.bobArrives`. -/
@[simp, grind =] theorem aliceBobAchieves_bobArrives (e : AliceBobEvent) :
    AliceBobAchieves .bobArrives e ↔ ∃ t < 720, e = .bobArrived t :=
  aliceBobAchievesAt_bobArrives 720 720 e

/-- The *wait* procedure: given Alice arriving at minute `t₁` and Bob arriving at minute `t₂`,
they wait for each other and meet at minute `max t₁ t₂`. -/
@[expose]
def waitProcedure : Procedure AliceBobEvent
  | [.aliceArrived t₁, .bobArrived t₂] => some (.met (max t₁ t₂))
  | _ => none

/-- Evaluation of `waitProcedure` on matching Alice and Bob arrival events. -/
@[simp, grind =] theorem waitProcedure_arrived (t₁ t₂ : ℕ) :
    waitProcedure [.aliceArrived t₁, .bobArrived t₂] = some (.met (max t₁ t₂)) := rfl

/-- List-valued reduction operator for the Alice–Bob meeting plan:
`meet ↦ [aliceArrives, bobArrives]`. -/
@[expose]
def aliceBobListRedOp : ListRedOp AliceBobGoal
  | .meet => some [.aliceArrives, .bobArrives]
  | .aliceArrives | .bobArrives => none

/-- Evaluation of `aliceBobListRedOp` at `AliceBobGoal.meet`. -/
@[simp, grind =] theorem aliceBobListRedOp_meet :
    aliceBobListRedOp .meet = some [.aliceArrives, .bobArrives] := rfl

/-- Evaluation of `aliceBobListRedOp` at `AliceBobGoal.aliceArrives`. -/
@[simp, grind =] theorem aliceBobListRedOp_aliceArrives :
    aliceBobListRedOp .aliceArrives = none := rfl

/-- Evaluation of `aliceBobListRedOp` at `AliceBobGoal.bobArrives`. -/
@[simp, grind =] theorem aliceBobListRedOp_bobArrives :
    aliceBobListRedOp .bobArrives = none := rfl

/-- Tactic pairing `aliceBobListRedOp` with the justifying `waitProcedure`. -/
@[expose]
def aliceBobTactic : Tactic AliceBobGoal AliceBobEvent {waitProcedure}
  | .meet => some ([.aliceArrives, .bobArrives], ⟨waitProcedure, Set.mem_singleton _⟩)
  | .aliceArrives | .bobArrives => none

/-- Evaluation of `aliceBobTactic` at `AliceBobGoal.meet`. -/
@[simp, grind =] theorem aliceBobTactic_meet :
    aliceBobTactic .meet =
      some ([.aliceArrives, .bobArrives], ⟨waitProcedure, Set.mem_singleton _⟩) := rfl

/-- Evaluation of `aliceBobTactic` at `AliceBobGoal.aliceArrives`. -/
@[simp, grind =] theorem aliceBobTactic_aliceArrives :
    aliceBobTactic .aliceArrives = none := rfl

/-- Evaluation of `aliceBobTactic` at `AliceBobGoal.bobArrives`. -/
@[simp, grind =] theorem aliceBobTactic_bobArrives :
    aliceBobTactic .bobArrives = none := rfl

/-- The underlying reduction operator of `aliceBobTactic` is `aliceBobListRedOp`. -/
theorem aliceBobTactic_toListRedOp : aliceBobTactic.toListRedOp = aliceBobListRedOp := by
  funext g
  cases g <;> rfl

/-- Concrete event witness: meeting under the clock at 11:53 (`713` minutes) achieves the
before-noon meeting goal. -/
theorem aliceBob_event_1153_achieves : AliceBobAchieves .meet (.met 713) := by simp

/-- Concrete wait-procedure witness: Alice arriving at 11:57 (`717`) and Bob arriving at 11:53
(`713`) achieve their respective before-noon subgoals, and `waitProcedure` combines them into a
meeting at 11:57 (`717 < 720`) achieving `AliceBobGoal.meet`. -/
theorem aliceBob_wait_1157_1153 :
    AliceBobAchieves .aliceArrives (.aliceArrived 717) ∧
      AliceBobAchieves .bobArrives (.bobArrived 713) ∧
      waitProcedure [.aliceArrived 717, .bobArrived 713] = some (.met 717) ∧
      AliceBobAchieves .meet (.met 717) := by
  simp

/-- Exact deadline characterization for `aliceBobTactic`: it is valid for `AliceBobAchievesAt m a`
if and only if the subgoal arrival deadline `a` does not exceed the meeting deadline `m`. -/
theorem aliceBobTactic_isValidAt_iff (m a : ℕ) :
    Tactic.IsValid (AliceBobAchievesAt m a) aliceBobTactic ↔ a ≤ m := by
  constructor
  · intro hvalid
    by_contra hlt
    have hma : m < a := Nat.lt_of_not_ge hlt
    have hes : List.Forall₂ (AliceBobAchievesAt m a) [.aliceArrives, .bobArrives]
        [.aliceArrived m, .bobArrived m] := by
      refine .cons ?_ (.cons ?_ .nil)
      · exact (aliceBobAchievesAt_aliceArrives m a _).2 ⟨m, hma, rfl⟩
      · exact (aliceBobAchievesAt_bobArrives m a _).2 ⟨m, hma, rfl⟩
    rcases hvalid .meet [.aliceArrives, .bobArrives] ⟨waitProcedure, Set.mem_singleton _⟩
      aliceBobTactic_meet [.aliceArrived m, .bobArrived m] hes with ⟨e, he, hmeet⟩
    simp only [waitProcedure_arrived, max_self, Option.some.injEq] at he
    subst he
    rcases (aliceBobAchievesAt_meet m a _).1 hmeet with ⟨t, htm, ht⟩
    cases ht
    exact Nat.lt_irrefl m htm
  · intro ham G subgoals π hG es hes
    cases G with
    | aliceArrives | bobArrives => simp at hG
    | meet =>
      simp only [aliceBobTactic_meet, Option.some.injEq, Prod.mk.injEq] at hG
      rcases hG with ⟨rfl, rfl⟩
      cases hes with
      | cons h1 hrest =>
        cases hrest with
        | cons h2 hnil =>
          cases hnil
          rcases (aliceBobAchievesAt_aliceArrives m a _).1 h1 with ⟨t₁, ht₁, rfl⟩
          rcases (aliceBobAchievesAt_bobArrives m a _).1 h2 with ⟨t₂, ht₂, rfl⟩
          exact ⟨.met (max t₁ t₂), rfl, (aliceBobAchievesAt_meet m a _).2
            ⟨max t₁ t₂, lt_of_lt_of_le (max_lt ht₁ ht₂) ham, rfl⟩⟩

/-- Positive witness: `aliceBobTactic` is valid for the before-noon achievement relation
`AliceBobAchieves`. -/
theorem aliceBobTactic_isValid : Tactic.IsValid AliceBobAchieves aliceBobTactic :=
  (aliceBobTactic_isValidAt_iff 720 720).2 (Nat.le_refl 720)

/-- Positive witness: `aliceBobListRedOp` is valid with respect to `AliceBobAchieves` and
`{waitProcedure}`. -/
theorem aliceBobListRedOp_isValid :
    ListRedOp.IsValid AliceBobAchieves {waitProcedure} aliceBobListRedOp := by
  rw [← aliceBobTactic_toListRedOp]
  exact aliceBobTactic_isValid.toListRedOp_isValid

/-- General negative witness for the evening subgoal deadline (`1080` = 18:00): `aliceBobListRedOp`
is invalid for `AliceBobAchievesAt 720 1080` over any set `P` of causal procedures (procedures that
cannot schedule a meeting earlier than `max t₁ t₂`). -/
theorem aliceBobEvening_not_isValid_causal {P : Set (Procedure AliceBobEvent)}
    (hcausal : ∀ π ∈ P, ∀ t₁ t₂ t : ℕ,
      π [.aliceArrived t₁, .bobArrived t₂] = some (.met t) → max t₁ t₂ ≤ t) :
    ¬ ListRedOp.IsValid (AliceBobAchievesAt 720 1080) P aliceBobListRedOp := by
  intro hvalid
  have hes : List.Forall₂ (AliceBobAchievesAt 720 1080) [.aliceArrives, .bobArrives]
      [.aliceArrived 720, .bobArrived 720] := by
    refine .cons ?_ (.cons ?_ .nil) <;> simp
  rcases hvalid .meet [.aliceArrives, .bobArrives] aliceBobListRedOp_meet
    [.aliceArrived 720, .bobArrived 720] hes with ⟨π, hπP, e, hπe, hmeet⟩
  rcases (aliceBobAchievesAt_meet 720 1080 e).1 hmeet with ⟨t, ht720, rfl⟩
  have hle : max 720 720 ≤ t := hcausal π hπP 720 720 t hπe
  omega

/-- Negative witness (Milner's noon-vs-evening example): replacing noon (`720`) by evening (`1080`)
in the arrival subgoals renders `aliceBobListRedOp` invalid over `{waitProcedure}`. -/
theorem aliceBobEvening_not_isValid :
    ¬ ListRedOp.IsValid (AliceBobAchievesAt 720 1080) {waitProcedure} aliceBobListRedOp := by
  apply aliceBobEvening_not_isValid_causal
  intro π hπ t₁ t₂ t h
  rw [Set.mem_singleton_iff.1 hπ] at h
  simp only [waitProcedure_arrived, Option.some.injEq, AliceBobEvent.met.injEq] at h
  omega

end AliceBobExample

/-! ### Milner's Proof-Search Machine and Propositional Logic Instantiation -/

section MilnerProofSearch

/-- A Tarskian consequence relation on lists of formulas over `Form`, specified as a set of
derivable pairs `(Γ, φ)` satisfying reflexivity, monotonicity (weakening, contraction, exchange),
and cut (transitivity). -/
structure TarskianConsequence (Form : Type u) : Type u where
  /-- Set of derivable pairs `(Γ, φ)` representing $\Gamma \vdash \varphi$. -/
  consequence : Set (List Form × Form)
  /-- Reflexivity: every assumption `φ ∈ Γ` is a consequence of `Γ`. -/
  refl : ∀ {Γ : List Form} {φ : Form}, φ ∈ Γ → (Γ, φ) ∈ consequence
  /-- Monotonicity: if every formula of `Δ` occurs in `Γ`, then every consequence of `Δ` is a
  consequence of `Γ`. -/
  mono : ∀ {Δ Γ : List Form} {φ : Form},
    (∀ x ∈ Δ, x ∈ Γ) → (Δ, φ) ∈ consequence → (Γ, φ) ∈ consequence
  /-- Cut: if `Γ` proves `φ` and `φ :: Γ` proves `ψ`, then `Γ` proves `ψ`. -/
  cut : ∀ {Γ : List Form} {φ ψ : Form},
    (Γ, φ) ∈ consequence → (φ :: Γ, ψ) ∈ consequence → (Γ, ψ) ∈ consequence

/-- Consequence relation `C.proves Γ φ` ($\Gamma \vdash \varphi$). -/
@[expose]
def TarskianConsequence.proves {Form : Type u} (C : TarskianConsequence Form)
    (Γ : List Form) (φ : Form) : Prop :=
  (Γ, φ) ∈ C.consequence

/-- Extensionality for `TarskianConsequence`: two Tarskian consequence relations with the same
provable pairs are equal. -/
@[ext]
theorem TarskianConsequence.ext {Form : Type u} {C₁ C₂ : TarskianConsequence Form}
    (h : ∀ Γ φ, C₁.proves Γ φ ↔ C₂.proves Γ φ) : C₁ = C₂ := by
  rcases C₁ with ⟨c₁, _, _, _⟩
  rcases C₂ with ⟨c₂, _, _, _⟩
  congr 1
  ext ⟨Γ, φ⟩
  exact h Γ φ

/-- Single-succedent sequent `Γ ⊢ φ` over an arbitrary formula type `Form`. -/
@[ext]
structure GenSequent (Form : Type u) : Type u where
  /-- Antecedent list of formulas `Γ`. -/
  antecedent : List Form
  /-- Single succedent formula `φ`. -/
  succedent : Form
  deriving DecidableEq

/-- `GenSequent Form` is inhabited whenever `Form` is inhabited. -/
instance {Form : Type u} [Inhabited Form] : Inhabited (GenSequent Form) := ⟨⟨[], default⟩⟩

/-- Canonical equivalence between `GenSequent (PropForm α)` and `LJSequent α`. -/
@[expose]
def genSequentPropFormEquiv (α : Type u) : GenSequent (PropForm α) ≃ LJSequent α where
  toFun s := ⟨s.antecedent, s.succedent⟩
  invFun s := ⟨s.antecedent, s.succedent⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Forward action of `genSequentPropFormEquiv`. -/
@[simp, grind =] theorem genSequentPropFormEquiv_apply {α : Type u}
    (s : GenSequent (PropForm α)) :
    genSequentPropFormEquiv α s = ⟨s.antecedent, s.succedent⟩ := rfl

/-- Inverse action of `genSequentPropFormEquiv`. -/
@[simp, grind =] theorem genSequentPropFormEquiv_symm_apply {α : Type u} (s : LJSequent α) :
    (genSequentPropFormEquiv α).symm s = ⟨s.antecedent, s.succedent⟩ := rfl

section MilnerAbstract

variable {Form : Type u}

private theorem TarskianConsequence.cut_append (C : TarskianConsequence Form) {Γ : List Form} :
    ∀ {Δ : List Form} {ψ : Form},
      (∀ x ∈ Δ, C.proves Γ x) → C.proves (Δ ++ Γ) ψ → C.proves Γ ψ
  | [], _, _, h => h
  | φ :: Δ, _, hΔ, h =>
    have hφ : C.proves (Δ ++ Γ) φ :=
      C.mono (fun _ hx ↦ List.mem_append_right Δ hx) (hΔ φ List.mem_cons_self)
    C.cut_append (fun x hx ↦ hΔ x (List.mem_cons_of_mem φ hx)) (C.cut hφ h)

/-- General list-transitivity (multi-cut) for a Tarskian consequence relation `C`: if `Γ` proves
every formula in `Δ` and `Δ` proves `ψ`, then `Γ` proves `ψ`. -/
theorem TarskianConsequence.cut_list (C : TarskianConsequence Form)
    {Γ Δ : List Form} {ψ : Form} (hΔ : ∀ x ∈ Δ, C.proves Γ x) (hψ : C.proves Δ ψ) :
    C.proves Γ ψ :=
  C.cut_append hΔ (C.mono (fun _ hx ↦ List.mem_append_left Γ hx) hψ)

/-- Events in Milner's proof-search machine for a Tarskian consequence relation `C`: provable
sequents `Δ ⊢ ψ`. -/
abbrev MilnerEvent (C : TarskianConsequence Form) : Type u :=
  { s : GenSequent Form // C.proves s.antecedent s.succedent }

/-- Achievement relation in Milner's proof-search machine: a provable sequent `e = (Δ ⊢ ψ)`
achieves a goal sequent `g = (Γ ⊢ φ)` iff `φ = ψ` and every formula of `Δ` occurs in `Γ`. -/
@[expose]
def MilnerAchieves (C : TarskianConsequence Form) (g : GenSequent Form)
    (e : MilnerEvent C) : Prop :=
  g.succedent = e.1.succedent ∧ ∀ x ∈ e.1.antecedent, x ∈ g.antecedent

/-- Definitional expansion of `MilnerAchieves`. -/
lemma milnerAchieves_def (C : TarskianConsequence Form) (g : GenSequent Form)
    (e : MilnerEvent C) :
    MilnerAchieves C g e =
      (g.succedent = e.1.succedent ∧ ∀ x ∈ e.1.antecedent, x ∈ g.antecedent) := rfl

/-- Characterization of `MilnerAchieves`. -/
@[simp, grind =] theorem milnerAchieves_iff {C : TarskianConsequence Form}
    {g : GenSequent Form} {e : MilnerEvent C} :
    MilnerAchieves C g e ↔
      g.succedent = e.1.succedent ∧ ∀ x ∈ e.1.antecedent, x ∈ g.antecedent := Iff.rfl

/-- Any goal achieved by a `MilnerEvent C` is provable in `C` by monotonicity. -/
theorem MilnerAchieves.proves {C : TarskianConsequence Form} {g : GenSequent Form}
    {e : MilnerEvent C} (h : MilnerAchieves C g e) :
    C.proves g.antecedent g.succedent := by
  rw [h.1]
  exact C.mono h.2 e.2

/-- Every provable sequent achieves itself as a `MilnerEvent C`. -/
theorem milnerAchieves_self {C : TarskianConsequence Form} {g : GenSequent Form}
    (hg : C.proves g.antecedent g.succedent) :
    MilnerAchieves C g ⟨g, hg⟩ :=
  ⟨rfl, fun _ hx ↦ hx⟩

/-- Admissibility of a rule with premises `subgoals` and conclusion `goal` in `C`: provability of
all premises implies provability of the conclusion. -/
@[expose]
def IsAdmissibleRule (C : TarskianConsequence Form) (subgoals : List (GenSequent Form))
    (goal : GenSequent Form) : Prop :=
  (∀ g ∈ subgoals, C.proves g.antecedent g.succedent) → C.proves goal.antecedent goal.succedent

/-- Definitional expansion of `IsAdmissibleRule`. -/
lemma isAdmissibleRule_def (C : TarskianConsequence Form) (subgoals : List (GenSequent Form))
    (goal : GenSequent Form) :
    IsAdmissibleRule C subgoals goal =
      ((∀ g ∈ subgoals, C.proves g.antecedent g.succedent) →
        C.proves goal.antecedent goal.succedent) := rfl

/-- Characterization of `IsAdmissibleRule`. -/
@[simp, grind =] theorem isAdmissibleRule_iff {C : TarskianConsequence Form}
    {subgoals : List (GenSequent Form)} {goal : GenSequent Form} :
    IsAdmissibleRule C subgoals goal ↔
      ((∀ g ∈ subgoals, C.proves g.antecedent g.succedent) →
        C.proves goal.antecedent goal.succedent) := Iff.rfl

/-- If `es` achieves `subgoals` elementwise under `MilnerAchieves C`, then every subgoal in
`subgoals` is provable in `C`. -/
theorem proves_of_forall₂_milnerAchieves {C : TarskianConsequence Form}
    {subgoals : List (GenSequent Form)} {es : List (MilnerEvent C)}
    (h : List.Forall₂ (MilnerAchieves C) subgoals es) :
    ∀ g ∈ subgoals, C.proves g.antecedent g.succedent := by
  induction h with
  | nil => intro _ hg; nomatch hg
  | cons hge _ ih =>
    intro g hg
    rcases List.mem_cons.1 hg with rfl | hmem
    · exact hge.proves
    · exact ih g hmem

/-- Procedure on `MilnerEvent C` justifying an admissible rule `subgoals / goal`: whenever the
input events `es` achieve `subgoals` elementwise, uses monotonicity of `C` and admissibility to
produce the provable conclusion event `⟨goal, _⟩`. -/
@[expose]
noncomputable def milnerProcedureOfAdmissible (C : TarskianConsequence Form)
    (subgoals : List (GenSequent Form)) (goal : GenSequent Form)
    (hadm : IsAdmissibleRule C subgoals goal) : Procedure (MilnerEvent C) :=
  fun es ↦ by
    classical
    exact if h : List.Forall₂ (MilnerAchieves C) subgoals es then
      some ⟨goal, hadm (proves_of_forall₂_milnerAchieves h)⟩
    else none

/-- Evaluation of `milnerProcedureOfAdmissible` when `es` achieves `subgoals`. -/
theorem milnerProcedureOfAdmissible_of_forall₂ {C : TarskianConsequence Form}
    {subgoals : List (GenSequent Form)} {goal : GenSequent Form}
    (hadm : IsAdmissibleRule C subgoals goal) {es : List (MilnerEvent C)}
    (h : List.Forall₂ (MilnerAchieves C) subgoals es) :
    milnerProcedureOfAdmissible C subgoals goal hadm es =
      some ⟨goal, hadm (proves_of_forall₂_milnerAchieves h)⟩ := by
  classical
  simp [milnerProcedureOfAdmissible, h]

/-- Evaluation of `milnerProcedureOfAdmissible` when `es` fails to achieve `subgoals`. -/
theorem milnerProcedureOfAdmissible_of_not_forall₂ {C : TarskianConsequence Form}
    {subgoals : List (GenSequent Form)} {goal : GenSequent Form}
    (hadm : IsAdmissibleRule C subgoals goal) {es : List (MilnerEvent C)}
    (h : ¬ List.Forall₂ (MilnerAchieves C) subgoals es) :
    milnerProcedureOfAdmissible C subgoals goal hadm es = none := by
  classical
  simp [milnerProcedureOfAdmissible, h]

/-- Set of all Milner procedures realized by admissible rules of `C`. -/
@[expose]
def milnerAdmissibleProcedures (C : TarskianConsequence Form) :
    Set (Procedure (MilnerEvent C)) :=
  {π | ∃ (subgoals : List (GenSequent Form)) (goal : GenSequent Form)
    (hadm : IsAdmissibleRule C subgoals goal),
    π = milnerProcedureOfAdmissible C subgoals goal hadm}

/-- Definitional expansion of `milnerAdmissibleProcedures`. -/
lemma milnerAdmissibleProcedures_def (C : TarskianConsequence Form) :
    milnerAdmissibleProcedures C =
      {π | ∃ (subgoals : List (GenSequent Form)) (goal : GenSequent Form)
        (hadm : IsAdmissibleRule C subgoals goal),
        π = milnerProcedureOfAdmissible C subgoals goal hadm} := rfl

/-- Membership characterization for `milnerAdmissibleProcedures`. -/
@[simp, grind =] theorem mem_milnerAdmissibleProcedures_iff {C : TarskianConsequence Form}
    {π : Procedure (MilnerEvent C)} :
    π ∈ milnerAdmissibleProcedures C ↔
      ∃ (subgoals : List (GenSequent Form)) (goal : GenSequent Form)
        (hadm : IsAdmissibleRule C subgoals goal),
        π = milnerProcedureOfAdmissible C subgoals goal hadm := Iff.rfl

/-- Sufficiency of admissible rules for tactic validity in Milner's proof-search machine: if every
step `τ G = some (subgoals, π)` uses `milnerProcedureOfAdmissible` for an admissible rule
`subgoals / G`, then `τ` is valid for `MilnerAchieves C`. -/
theorem milner_isValid_tactic_of_admissible {C : TarskianConsequence Form}
    {P : Set (Procedure (MilnerEvent C))} {τ : Tactic (GenSequent Form) (MilnerEvent C) P}
    (hτ : ∀ G subgoals π, τ G = some (subgoals, π) →
      ∃ hadm : IsAdmissibleRule C subgoals G,
        π.1 = milnerProcedureOfAdmissible C subgoals G hadm) :
    Tactic.IsValid (MilnerAchieves C) τ := by
  intro G subgoals π hG es hes
  rcases hτ G subgoals π hG with ⟨hadm, hπ⟩
  rw [hπ]
  exact ⟨⟨G, hadm (proves_of_forall₂_milnerAchieves hes)⟩,
    milnerProcedureOfAdmissible_of_forall₂ hadm hes, milnerAchieves_self _⟩

private theorem exists_milnerEvents_of_forall_proves {C : TarskianConsequence Form} :
    ∀ {subgoals : List (GenSequent Form)},
      (∀ g ∈ subgoals, C.proves g.antecedent g.succedent) →
      ∃ es : List (MilnerEvent C), List.Forall₂ (MilnerAchieves C) subgoals es
  | [], _ => ⟨[], .nil⟩
  | g :: _, h =>
    let ⟨es, hes⟩ := exists_milnerEvents_of_forall_proves
      (fun x hx ↦ h x (List.mem_cons_of_mem g hx))
    ⟨⟨g, h g List.mem_cons_self⟩ :: es, .cons (milnerAchieves_self _) hes⟩

/-- Necessity of admissibility in Milner's proof-search machine: for any procedure set `P` and any
valid reduction operator `ρ` with respect to `MilnerAchieves C`, every reduction `ρ G = some
subgoals` represents an admissible rule `IsAdmissibleRule C subgoals G`. -/
theorem milner_admissible_of_isValid_listRedOp {C : TarskianConsequence Form}
    {P : Set (Procedure (MilnerEvent C))} {ρ : ListRedOp (GenSequent Form)}
    (hρ : ListRedOp.IsValid (MilnerAchieves C) P ρ)
    {G : GenSequent Form} {subgoals : List (GenSequent Form)} (hG : ρ G = some subgoals) :
    IsAdmissibleRule C subgoals G := by
  intro hsub
  rcases exists_milnerEvents_of_forall_proves hsub with ⟨es, hes⟩
  rcases hρ G subgoals hG es hes with ⟨_, _, e, _, hGe⟩
  exact hGe.proves

/-- Every valid tactic in Milner's proof-search machine emits only admissible rules of `C`. -/
theorem milner_admissible_of_isValid_tactic {C : TarskianConsequence Form}
    {P : Set (Procedure (MilnerEvent C))} {τ : Tactic (GenSequent Form) (MilnerEvent C) P}
    (hτ : Tactic.IsValid (MilnerAchieves C) τ)
    {G : GenSequent Form} {subgoals : List (GenSequent Form)} {π : {π // π ∈ P}}
    (hG : τ G = some (subgoals, π)) :
    IsAdmissibleRule C subgoals G :=
  milner_admissible_of_isValid_listRedOp hτ.toListRedOp_isValid
    ((Tactic.toListRedOp_eq_some_iff).2 ⟨π, hG⟩)

/-- Exact characterization of reduction-operator validity in Milner's proof-search machine:
whenever `P` contains `milnerAdmissibleProcedures C`, a reduction operator `ρ` is valid iff every
reduction `ρ G = some subgoals` is an admissible rule of `C`. -/
theorem milner_isValid_listRedOp_iff_admissible {C : TarskianConsequence Form}
    {P : Set (Procedure (MilnerEvent C))} (hP : milnerAdmissibleProcedures C ⊆ P)
    {ρ : ListRedOp (GenSequent Form)} :
    ListRedOp.IsValid (MilnerAchieves C) P ρ ↔
      ∀ G subgoals, ρ G = some subgoals → IsAdmissibleRule C subgoals G := by
  constructor
  · intro hρ G subgoals hG
    exact milner_admissible_of_isValid_listRedOp hρ hG
  · intro hadm G subgoals hG es hes
    have hrule : IsAdmissibleRule C subgoals G := hadm G subgoals hG
    refine ⟨milnerProcedureOfAdmissible C subgoals G hrule,
      hP ⟨subgoals, G, hrule, rfl⟩,
      ⟨G, hrule (proves_of_forall₂_milnerAchieves hes)⟩,
      milnerProcedureOfAdmissible_of_forall₂ hrule hes, milnerAchieves_self _⟩

/-- Exact characterization of tactic liftability in Milner's proof-search machine: whenever `P`
contains `milnerAdmissibleProcedures C`, a reduction operator `ρ` lifts to a valid tactic `τ`
with `τ.toListRedOp = ρ` iff every reduction of `ρ` is an admissible rule of `C`. -/
theorem milner_exists_valid_tactic_iff_admissible {C : TarskianConsequence Form}
    {P : Set (Procedure (MilnerEvent C))} (hP : milnerAdmissibleProcedures C ⊆ P)
    {ρ : ListRedOp (GenSequent Form)} :
    (∃ τ : Tactic (GenSequent Form) (MilnerEvent C) P,
      τ.toListRedOp = ρ ∧ Tactic.IsValid (MilnerAchieves C) τ) ↔
      ∀ G subgoals, ρ G = some subgoals → IsAdmissibleRule C subgoals G := by
  constructor
  · rintro ⟨τ, hto, hvalid⟩ G subgoals hG
    exact milner_admissible_of_isValid_listRedOp (hto ▸ hvalid.toListRedOp_isValid) hG
  · intro hadm
    let τ : Tactic (GenSequent Form) (MilnerEvent C) P := fun G ↦
      match hG : ρ G with
      | none => none
      | some subgoals =>
        some (subgoals, ⟨milnerProcedureOfAdmissible C subgoals G (hadm G subgoals hG),
          hP ⟨subgoals, G, hadm G subgoals hG, rfl⟩⟩)
    refine ⟨τ, ?_, milner_isValid_tactic_of_admissible ?_⟩
    · funext G
      simp only [Tactic.toListRedOp_apply, τ]
      split <;> simp_all
    · intro G subgoals π hτG
      simp only [τ] at hτG
      split at hτG
      · cases hτG
      · rename_i subgoals' hG
        simp only [Option.some.injEq, Prod.mk.injEq] at hτG
        rcases hτG with ⟨rfl, rfl⟩
        exact ⟨hadm G subgoals' hG, rfl⟩

end MilnerAbstract

/-! #### Intended-Domain Instantiation: Classical Propositional Logic (`PropForm α`) -/

section PropFormInstantiation

variable {α : Type u}

/-- Tarskian consequence relation on propositional formulas `PropForm α` given by provability in
Gentzen's classical sequent calculus $\mathfrak{LK}$ (`PropForm.LKProves Γ [φ]`). -/
@[expose]
def lkConsequence (α : Type u) : TarskianConsequence (PropForm α) where
  consequence := { p | PropForm.LKProves p.1 [p.2] }
  refl h := (PropForm.lkProves_iff_g3Proves _ _).2 ⟨G3Deriv.id _ h List.mem_cons_self⟩
  mono hsub h := by
    rcases (PropForm.lkProves_iff_g3Proves _ _).1 h with ⟨d⟩
    exact (PropForm.lkProves_iff_g3Proves _ _).2 ⟨d.weaken hsub (fun _ hy ↦ hy)⟩
  cut h₁ h₂ := by
    rcases (PropForm.lkProves_iff).1 h₁ with ⟨d₁⟩
    rcases (PropForm.lkProves_iff).1 h₂ with ⟨d₂⟩
    exact (PropForm.lkProves_iff).2 ⟨.cut _ (Δ₁ := []) (Δ₂ := [_]) d₁ d₂⟩

/-- Definitional expansion of `(lkConsequence α).proves`. -/
lemma lkConsequence_proves_def (Γ : List (PropForm α)) (φ : PropForm α) :
    (lkConsequence α).proves Γ φ = PropForm.LKProves Γ [φ] := rfl

/-- Characterization of `(lkConsequence α).proves`. -/
@[simp, grind =] theorem lkConsequence_proves_iff {Γ : List (PropForm α)} {φ : PropForm α} :
    (lkConsequence α).proves Γ φ ↔ PropForm.LKProves Γ [φ] := Iff.rfl

/-- Semantic characterization of `lkConsequence α` via Boolean sequent validity
(`PropForm.SequentValid`). -/
theorem lkConsequence_proves_iff_sequentValid {Γ : List (PropForm α)} {φ : PropForm α} :
    (lkConsequence α).proves Γ φ ↔ PropForm.SequentValid Γ [φ] :=
  (PropForm.lkProves_singleton_tfae Γ φ).out 1 5

/-- Admissibility of right-implication introduction `(φ :: Γ ⊢ ψ) / (Γ ⊢ φ ⊃ ψ)` in
`lkConsequence α`. -/
theorem isAdmissibleRule_impRight (Γ : List (PropForm α)) (φ ψ : PropForm α) :
    IsAdmissibleRule (lkConsequence α) [⟨φ :: Γ, ψ⟩] ⟨Γ, φ.imp ψ⟩ := by
  intro hsub
  have hprem : PropForm.LKProves (φ :: Γ) [ψ] := hsub ⟨φ :: Γ, ψ⟩ List.mem_cons_self
  rcases (PropForm.lkProves_iff).1 hprem with ⟨d⟩
  exact (PropForm.lkProves_iff).2 ⟨.impR φ ψ d⟩

/-- List-valued reduction operator for right-implication introduction on `GenSequent (PropForm α)`:
reduces `Γ ⊢ φ ⊃ ψ` to `[(φ :: Γ) ⊢ ψ]`. -/
@[expose]
def impRightListRedOp (α : Type u) : ListRedOp (GenSequent (PropForm α))
  | ⟨Γ, .imp φ ψ⟩ => some [⟨φ :: Γ, ψ⟩]
  | ⟨_, .var _⟩ | ⟨_, .bot⟩ => none

/-- Evaluation of `impRightListRedOp` on an implication succedent. -/
@[simp, grind =] theorem impRightListRedOp_imp (Γ : List (PropForm α)) (φ ψ : PropForm α) :
    impRightListRedOp α ⟨Γ, φ.imp ψ⟩ = some [⟨φ :: Γ, ψ⟩] := rfl

/-- Evaluation of `impRightListRedOp` on an atomic succedent. -/
@[simp, grind =] theorem impRightListRedOp_var (Γ : List (PropForm α)) (a : α) :
    impRightListRedOp α ⟨Γ, .var a⟩ = none := rfl

/-- Evaluation of `impRightListRedOp` on a falsum succedent. -/
@[simp, grind =] theorem impRightListRedOp_bot (Γ : List (PropForm α)) :
    impRightListRedOp α ⟨Γ, .bot⟩ = none := rfl

/-- Milner tactic implementing right-implication introduction on `lkConsequence α`. -/
@[expose]
noncomputable def impRightTactic (α : Type u) :
    Tactic (GenSequent (PropForm α)) (MilnerEvent (lkConsequence α))
      (milnerAdmissibleProcedures (lkConsequence α))
  | ⟨Γ, .imp φ ψ⟩ =>
    some ([⟨φ :: Γ, ψ⟩],
      ⟨milnerProcedureOfAdmissible (lkConsequence α) [⟨φ :: Γ, ψ⟩] ⟨Γ, φ.imp ψ⟩
          (isAdmissibleRule_impRight Γ φ ψ),
        ⟨[⟨φ :: Γ, ψ⟩], ⟨Γ, φ.imp ψ⟩, isAdmissibleRule_impRight Γ φ ψ, rfl⟩⟩)
  | ⟨_, .var _⟩ | ⟨_, .bot⟩ => none

/-- The underlying reduction operator of `impRightTactic α` is `impRightListRedOp α`. -/
theorem impRightTactic_toListRedOp (α : Type u) :
    (impRightTactic α).toListRedOp = impRightListRedOp α := by
  funext s
  rcases s with ⟨Γ, φ⟩
  cases φ <;> rfl

/-- Positive intended-domain witness: `impRightTactic α` is a valid tactic in Milner's proof-search
machine for `lkConsequence α`. -/
theorem impRightTactic_isValid (α : Type u) :
    Tactic.IsValid (MilnerAchieves (lkConsequence α)) (impRightTactic α) := by
  apply milner_isValid_tactic_of_admissible
  intro G subgoals π hG
  rcases G with ⟨Γ, χ⟩
  cases χ with
  | var _ | bot => simp [impRightTactic] at hG
  | imp φ ψ =>
    simp only [impRightTactic, Option.some.injEq, Prod.mk.injEq] at hG
    rcases hG with ⟨rfl, rfl⟩
    exact ⟨isAdmissibleRule_impRight Γ φ ψ, rfl⟩

/-- List-valued head-identity reduction operator on `GenSequent (PropForm α)`: closes
`(φ :: Γ) ⊢ φ` to `[]`. -/
@[expose]
def axHeadListRedOp (α : Type u) [DecidableEq α] : ListRedOp (GenSequent (PropForm α))
  | ⟨φ :: _, ψ⟩ => if φ = ψ then some [] else none
  | ⟨[], _⟩ => none

/-- Evaluation of `axHeadListRedOp` on a nonempty antecedent. -/
@[simp, grind =] theorem axHeadListRedOp_cons [DecidableEq α] (φ ψ : PropForm α)
    (Γ : List (PropForm α)) :
    axHeadListRedOp α ⟨φ :: Γ, ψ⟩ = if φ = ψ then some [] else none := rfl

/-- Evaluation of `axHeadListRedOp` on an empty antecedent. -/
@[simp, grind =] theorem axHeadListRedOp_nil [DecidableEq α] (ψ : PropForm α) :
    axHeadListRedOp α ⟨[], ψ⟩ = none := rfl

/-- Validity of `axHeadListRedOp α` in Milner's proof-search machine for `lkConsequence α`. -/
theorem axHeadListRedOp_isValid (α : Type u) [DecidableEq α] :
    ListRedOp.IsValid (MilnerAchieves (lkConsequence α)) Set.univ (axHeadListRedOp α) := by
  rw [milner_isValid_listRedOp_iff_admissible (Set.subset_univ _)]
  intro G subgoals hG _
  rcases G with ⟨Γ, ψ⟩
  cases Γ with
  | nil => simp at hG
  | cons φ Γ' =>
    simp only [axHeadListRedOp_cons] at hG
    split_ifs at hG with heq
    · subst heq
      exact (lkConsequence α).refl List.mem_cons_self

/-- Positive composition witness on genuine propositional logic: sequentially composing
`impRightListRedOp α` with `axHeadListRedOp α` yields a valid reduction operator for
`lkConsequence α`. -/
theorem impRight_seq_axHead_isValid (α : Type u) [DecidableEq α] :
    ListRedOp.IsValid (MilnerAchieves (lkConsequence α)) Set.univ
      (listRedOpSeq (impRightListRedOp α) (axHeadListRedOp α)) := by
  have h1 : ListRedOp.IsValid (MilnerAchieves (lkConsequence α)) Set.univ (impRightListRedOp α) :=
    (impRightTactic_toListRedOp α ▸ (impRightTactic_isValid α).toListRedOp_isValid).mono
      (Set.subset_univ _)
  exact listRedOpSeq_isValid isClosedUnderCompose_univ h1 (axHeadListRedOp_isValid α)

/-- Action of `listRedOpSeq (impRightListRedOp α) (axHeadListRedOp α)` on any reflexive
implication `[] ⊢ φ ⊃ φ`: reduces directly to the empty subgoal list `[]`. -/
theorem impRight_seq_axHead_closes_refl [DecidableEq α] (φ : PropForm α) :
    listRedOpSeq (impRightListRedOp α) (axHeadListRedOp α) ⟨[], φ.imp φ⟩ = some [] := by
  simp [listRedOpSeq_def, listMapOption_cons]

/-- Concrete unsound reduction operator on `GenSequent (PropForm ℕ)`: reduces the unprovable
sequent `[p₀] ⊢ p₁` to the tautologous sequent `[p₀] ⊢ p₀`. -/
@[expose]
def unsoundDropPremiseOp : ListRedOp (GenSequent (PropForm ℕ)) :=
  fun s ↦ if s = ⟨[.var 0], .var 1⟩ then some [⟨[.var 0], .var 0⟩] else none

/-- Evaluation of `unsoundDropPremiseOp` on `[p₀] ⊢ p₁`. -/
@[simp, grind =] theorem unsoundDropPremiseOp_var0_var1 :
    unsoundDropPremiseOp ⟨[.var 0], .var 1⟩ = some [⟨[.var 0], .var 0⟩] := by
  simp [unsoundDropPremiseOp]

/-- Negative intended-domain witness: `unsoundDropPremiseOp` is invalid in Milner's proof-search
machine for `lkConsequence ℕ` over *every* procedure set `P` (even `Set.univ`), because
`([p₀] ⊢ p₀) / ([p₀] ⊢ p₁)` is not admissible in classical propositional logic. -/
theorem unsoundDropPremiseOp_not_isValid (P : Set (Procedure (MilnerEvent (lkConsequence ℕ)))) :
    ¬ ListRedOp.IsValid (MilnerAchieves (lkConsequence ℕ)) P unsoundDropPremiseOp := by
  intro hvalid
  have hadm : IsAdmissibleRule (lkConsequence ℕ)
      [⟨[.var 0], .var 0⟩] ⟨[.var 0], .var 1⟩ :=
    milner_admissible_of_isValid_listRedOp hvalid unsoundDropPremiseOp_var0_var1
  have hproves : (lkConsequence ℕ).proves [.var 0] (.var 1) :=
    hadm (fun g hg ↦ by
      rw [List.mem_singleton.1 hg]
      exact (lkConsequence ℕ).refl List.mem_cons_self)
  have hsem : PropForm.SequentValid [.var 0] [.var 1] :=
    lkConsequence_proves_iff_sequentValid.1 hproves
  rcases (PropForm.sequentValid_iff).1 hsem (fun n ↦ decide (n = 0)) (fun φ hφ ↦ by
    rw [List.mem_singleton.1 hφ, PropForm.eval_var]
    rfl) with ⟨ψ, hψ, hψtrue⟩
  rw [List.mem_singleton.1 hψ, PropForm.eval_var] at hψtrue
  exact Bool.noConfusion hψtrue

end PropFormInstantiation

end MilnerProofSearch

end Papers.arxiv_2412_14758
