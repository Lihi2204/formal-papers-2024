module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: František Mráz, Friedrich Otto, "Repetitive
   Finite Automata With Translucent Letters", arXiv:2409.06975,
   https://arxiv.org/abs/2409.06975, DOI: https://doi.org/10.4204/EPTCS.407.11. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Computability.DFA
public import Mathlib.Computability.Language
public import Mathlib.Computability.NFA
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Logic.Relation

import Mathlib.Data.Fintype.Card

/-!
# Finite Automata with Translucent Letters: Definitions and Core Semantics

This module formalizes the five automaton models from Section 1 of František Mráz and
Friedrich Otto, *Repetitive Finite Automata With Translucent Letters* (`arXiv:2409.06975`).

## Main definitions

* `Papers.arxiv_2409_06975.NFAwtl` (Definition `DefNFAwtl1`): nondeterministic and
  deterministic (`NFAwtl.IsDeterministic`) finite automata with translucent letters.
* `Papers.arxiv_2409_06975.RNFAwtl` (Definition `DefRNFAwtl`): repetitive nondeterministic
  and deterministic (`RNFAwtl.IsDeterministic`) finite automata with translucent letters.
* `Papers.arxiv_2409_06975.NRNRNFAwtl` (Definition `DefNonret`): non-repetitive
  non-returning finite automata with translucent letters.
* `Papers.arxiv_2409_06975.NRNFAwtl` (Definition `DefnrDFAwtl`): non-returning finite
  automata with translucent letters.
* `Papers.arxiv_2409_06975.NROWJFA` (Definition `DefNROWJFA`): (nondeterministic) right
  one-way jumping finite automata.

## Main results

* Unique first-non-translucent-letter decomposition (`split_translucent_unique`).
* Determinism of single-step relations and cycle non-acceptance for deterministic models.
* Reindexing invariance of accepted languages under state equivalences.
-/

public section

namespace Papers.arxiv_2409_06975

universe u v w

/-! ### Translucent-prefix splitting lemmas -/

/-- The unique split of a word at its first non-translucent letter: if two decompositions
`u₁ ++ a₁ :: v₁ = u₂ ++ a₂ :: v₂` both have prefixes in `τ` and pivot letters outside `τ`, then
the decompositions coincide. -/
theorem split_translucent_unique {α : Type u} {τ : Set α} {u₁ u₂ v₁ v₂ : List α} {a₁ a₂ : α}
    (heq : u₁ ++ a₁ :: v₁ = u₂ ++ a₂ :: v₂)
    (hu₁ : ∀ x ∈ u₁, x ∈ τ) (ha₁ : a₁ ∉ τ)
    (hu₂ : ∀ x ∈ u₂, x ∈ τ) (ha₂ : a₂ ∉ τ) :
    u₁ = u₂ ∧ a₁ = a₂ ∧ v₁ = v₂ := by
  induction u₁ generalizing u₂ with
  | nil =>
    cases u₂ with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at heq
      exact ⟨rfl, heq.1, heq.2⟩
    | cons b u₂' =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      exact absurd (heq.1 ▸ hu₂ b List.mem_cons_self) ha₁
  | cons b u₁' ih =>
    cases u₂ with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      exact absurd (heq.1.symm ▸ hu₁ b List.mem_cons_self) ha₂
    | cons c u₂' =>
      simp only [List.cons_append, List.cons.injEq] at heq
      have ⟨h1, h2, h3⟩ := ih heq.2
        (fun x hx => hu₁ x (List.mem_cons_of_mem _ hx))
        (fun x hx => hu₂ x (List.mem_cons_of_mem _ hx))
      exact ⟨by rw [heq.1, h1], h2, h3⟩

/-- Every word either consists solely of letters in `τ` or splits at its first letter outside
`τ`. -/
theorem exists_split_or_all_mem {α : Type u} (τ : Set α) (w : List α) :
    (∀ x ∈ w, x ∈ τ) ∨ ∃ u a v, w = u ++ a :: v ∧ (∀ x ∈ u, x ∈ τ) ∧ a ∉ τ := by
  induction w with
  | nil => exact Or.inl (fun _ h => nomatch h)
  | cons c ws ih =>
    by_cases hc : c ∈ τ
    · rcases ih with hall | ⟨u, a, v, rfl, hu, ha⟩
      · exact Or.inl fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hws
          · exact hc
          · exact hall x hws
      · exact Or.inr ⟨c :: u, a, v, rfl, fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hxu
          · exact hc
          · exact hu x hxu, ha⟩
    · exact Or.inr ⟨[], c, ws, rfl, (fun _ h => nomatch h), hc⟩

/-- A word containing a letter outside `τ` does not consist solely of letters in `τ`. -/
theorem not_all_mem_of_split {α : Type u} {τ : Set α} {u v : List α} {a : α}
    (ha : a ∉ τ) : ¬ ∀ x ∈ u ++ a :: v, x ∈ τ :=
  fun hall => ha (hall a (by simp))

/-- Transport reflexive-transitive reachability along a bijection on configurations that preserves
and reflects single steps. -/
private theorem steps_equiv_iff {C₁ : Type u} {C₂ : Type v}
    {R₁ : C₁ → C₁ → Prop} {R₂ : C₂ → C₂ → Prop} (e : C₁ ≃ C₂)
    (hstep : ∀ x y, R₂ (e x) (e y) ↔ R₁ x y) (x y : C₁) :
    Relation.ReflTransGen R₂ (e x) (e y) ↔ Relation.ReflTransGen R₁ x y := by
  constructor
  · intro h
    have hmap : ∀ a b, Relation.ReflTransGen R₂ a b →
        Relation.ReflTransGen R₁ (e.symm a) (e.symm b) := by
      intro a b hab
      induction hab with
      | refl => exact .refl
      | @tail u' v' _ hs ih =>
        have hs' : R₂ (e (e.symm u')) (e (e.symm v')) := by simpa using hs
        exact ih.tail ((hstep _ _).mp hs')
    simpa using hmap _ _ h
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ hs ih => exact ih.tail ((hstep _ _).mpr hs)

/-- A functional step relation that loops from `c` back to `c` in `≥ 1` steps cannot reach any
terminal state with no outgoing transitions. -/
private theorem not_steps_of_cycle {C : Type u} {R : C → C → Prop}
    (hdet : ∀ {x y₁ y₂}, R x y₁ → R x y₂ → y₁ = y₂)
    {c t : C} (ht : ∀ z, ¬ R t z)
    (hcyc : Relation.TransGen R c c) : ¬ Relation.ReflTransGen R c t := by
  intro hacc
  have hpres : ∀ {x y}, Relation.TransGen R x x → R x y → Relation.TransGen R y y := by
    intro x y hxx hxy
    cases hxx using Relation.TransGen.head_induction_on with
    | single h1 =>
      rw [hdet hxy h1]
      exact .single h1
    | head h1 hrest =>
      rw [hdet hxy h1]
      exact hrest.tail h1
  have hsteps : ∀ {x y}, Relation.TransGen R x x → Relation.ReflTransGen R x y →
      Relation.TransGen R y y := by
    intro x y hxx hxy
    induction hxy with
    | refl => exact hxx
    | tail _ hs ih => exact hpres ih hs
  cases hsteps hcyc hacc using Relation.TransGen.head_induction_on with
  | single h => exact ht _ h
  | head h _ => exact ht _ h

/-! ### Shared configuration and end-of-tape action types -/

/-- Outcome of an end-of-tape transition `δ(q, ◁) ∈ P(Q) ∪ {Accept}` in an `RNFAwtl` or
`NRNFAwtl` (Definition `DefRNFAwtl`). -/
inductive EndAction (Q : Type v) : Type v where
  /-- Transition to any state in `S` (rejecting when `S = ∅`). -/
  | states (S : Set Q)
  /-- Halt and accept. -/
  | accept

/-- Map an `EndAction` along a function between state types. -/
@[expose] def EndAction.map {Q : Type v} {Q' : Type w} (f : Q → Q') :
    EndAction Q → EndAction Q'
  | .states S => .states (f '' S)
  | .accept => .accept

@[simp]
theorem EndAction.map_states {Q : Type v} {Q' : Type w} (f : Q → Q') (S : Set Q) :
    EndAction.map f (.states S) = .states (f '' S) := rfl

@[simp]
theorem EndAction.map_accept {Q : Type v} {Q' : Type w} (f : Q → Q') :
    EndAction.map f .accept = .accept := rfl

private inductive StepOutcome (α : Type u) (Q : Type v) : Type (max u v) where
  | read (u : List α) (a : α) (v : List α) (q' : Q)
  | reject
  | accept
  | repeatEnd (q' : Q)

private inductive GenStep {α : Type u} {Q : Type v}
    (τ : Set α) (step : α → Set Q) (endStep : EndAction Q) (w : List α) :
    StepOutcome α Q → Prop where
  | read {u v : List α} {a : α} {q' : Q}
      (hw : w = u ++ a :: v) (hu : ∀ x ∈ u, x ∈ τ) (ha : a ∉ τ) (hq' : q' ∈ step a) :
      GenStep τ step endStep w (.read u a v q')
  | rejectLetter {u v : List α} {a : α}
      (hw : w = u ++ a :: v) (hu : ∀ x ∈ u, x ∈ τ) (ha : a ∉ τ) (hstep : step a = ∅) :
      GenStep τ step endStep w .reject
  | accept (hw : ∀ x ∈ w, x ∈ τ) (hend : endStep = .accept) :
      GenStep τ step endStep w .accept
  | rejectEnd (hw : ∀ x ∈ w, x ∈ τ) (hend : endStep = .states ∅) :
      GenStep τ step endStep w .reject
  | repeatEnd {S : Set Q} {q' : Q}
      (hw : ∀ x ∈ w, x ∈ τ) (hend : endStep = .states S) (hq' : q' ∈ S) :
      GenStep τ step endStep w (.repeatEnd q')

private theorem GenStep.deterministic {α : Type u} {Q : Type v}
    {τ : Set α} {step : α → Set Q} {endStep : EndAction Q} {w : List α}
    (hstep : ∀ a, (step a).Subsingleton)
    (hend : ∀ S, endStep = .states S → S.Subsingleton)
    {r₁ r₂ : StepOutcome α Q}
    (h₁ : GenStep τ step endStep w r₁) (h₂ : GenStep τ step endStep w r₂) : r₁ = r₂ := by
  cases h₁ with
  | read hw₁ hu₁ ha₁ hq₁ =>
    cases h₂ with
    | read hw₂ hu₂ ha₂ hq₂ =>
      obtain ⟨rfl, rfl, rfl⟩ := split_translucent_unique (hw₁.symm.trans hw₂) hu₁ ha₁ hu₂ ha₂
      rw [hstep _ hq₁ hq₂]
    | rejectLetter hw₂ hu₂ ha₂ he =>
      obtain ⟨rfl, rfl, rfl⟩ := split_translucent_unique (hw₁.symm.trans hw₂) hu₁ ha₁ hu₂ ha₂
      rw [he] at hq₁; exact hq₁.elim
    | accept hw _ | rejectEnd hw _ | repeatEnd hw _ _ =>
      rw [hw₁] at hw; exact absurd hw (not_all_mem_of_split ha₁)
  | rejectLetter hw₁ hu₁ ha₁ he₁ =>
    cases h₂ with
    | read hw₂ hu₂ ha₂ hq₂ =>
      obtain ⟨rfl, rfl, rfl⟩ := split_translucent_unique (hw₁.symm.trans hw₂) hu₁ ha₁ hu₂ ha₂
      rw [he₁] at hq₂; exact hq₂.elim
    | rejectLetter _ _ _ _ | rejectEnd _ _ => rfl
    | accept hw _ | repeatEnd hw _ _ =>
      rw [hw₁] at hw; exact absurd hw (not_all_mem_of_split ha₁)
  | accept hw₁ he₁ =>
    cases h₂ with
    | read hw₂ _ ha₂ _ | rejectLetter hw₂ _ ha₂ _ =>
      rw [hw₂] at hw₁; exact absurd hw₁ (not_all_mem_of_split ha₂)
    | accept _ _ => rfl
    | rejectEnd _ he₂ | repeatEnd _ he₂ _ => rw [he₁] at he₂; cases he₂
  | rejectEnd hw₁ he₁ =>
    cases h₂ with
    | read hw₂ _ ha₂ _ => rw [hw₂] at hw₁; exact absurd hw₁ (not_all_mem_of_split ha₂)
    | rejectLetter _ _ _ _ | rejectEnd _ _ => rfl
    | accept _ he₂ => rw [he₁] at he₂; cases he₂
    | repeatEnd _ he₂ hq₂ => rw [he₁] at he₂; cases he₂; exact hq₂.elim
  | repeatEnd hw₁ he₁ hq₁ =>
    cases h₂ with
    | read hw₂ _ ha₂ _ | rejectLetter hw₂ _ ha₂ _ =>
      rw [hw₂] at hw₁; exact absurd hw₁ (not_all_mem_of_split ha₂)
    | accept _ he₂ => rw [he₁] at he₂; cases he₂
    | rejectEnd _ he₂ => rw [he₁] at he₂; cases he₂; exact hq₁.elim
    | repeatEnd _ he₂ hq₂ =>
      rw [he₁] at he₂; cases he₂; rw [hend _ he₁ hq₁ hq₂]

/-- Configuration of a returning finite automaton with translucent letters (`NFAwtl` or
`RNFAwtl`): either `q w ◁`, `Accept`, or `Reject`. -/
inductive Config (α : Type u) (Q : Type v) : Type (max u v) where
  /-- Active configuration `q w ◁` with state `q` and remaining tape `w`. -/
  | running (q : Q) (w : List α)
  /-- Accepting halting configuration. -/
  | accept
  /-- Rejecting halting configuration. -/
  | reject

/-- Equivalence on `Config` induced by a state equivalence `e : Q ≃ Q'`. -/
def Config.equiv {α : Type u} {Q : Type v} {Q' : Type w} (e : Q ≃ Q') :
    Config α Q ≃ Config α Q' where
  toFun
    | .running q w => .running (e q) w
    | .accept => .accept
    | .reject => .reject
  invFun
    | .running q' w => .running (e.symm q') w
    | .accept => .accept
    | .reject => .reject
  left_inv c := by cases c <;> simp
  right_inv c := by cases c <;> simp

/-- Configuration of a non-returning finite automaton with translucent letters (`NRNRNFAwtl` or
`NRNFAwtl`): either `x q w ◁`, `Accept`, or `Reject`. -/
inductive NRConfig (α : Type u) (Q : Type v) : Type (max u v) where
  /-- Active configuration `x q w ◁` with prefix `x` left of the head, state `q`, and suffix `w`
  at and to the right of the head. -/
  | running (x : List α) (q : Q) (w : List α)
  /-- Accepting halting configuration. -/
  | accept
  /-- Rejecting halting configuration. -/
  | reject

/-- Equivalence on `NRConfig` induced by a state equivalence `e : Q ≃ Q'`. -/
def NRConfig.equiv {α : Type u} {Q : Type v} {Q' : Type w} (e : Q ≃ Q') :
    NRConfig α Q ≃ NRConfig α Q' where
  toFun
    | .running x q w => .running x (e q) w
    | .accept => .accept
    | .reject => .reject
  invFun
    | .running x q' w => .running x (e.symm q') w
    | .accept => .accept
    | .reject => .reject
  left_inv c := by cases c <;> simp
  right_inv c := by cases c <;> simp

/-! ### Definition 1 (`DefNFAwtl1`): NFAwtl and DFAwtl -/

/-- A nondeterministic finite automaton with translucent letters (`NFAwtl`, Definition
`DefNFAwtl1`). The sentinel `◁ ∉ α` is represented structurally in `Config`. -/
@[ext]
structure NFAwtl (α : Type u) (Q : Type v) : Type (max u v) where
  /-- Translucency mapping `τ : Q → P(α)`. -/
  tau : Q → Set α
  /-- Set of initial states `I ⊆ Q`. -/
  start : Set Q
  /-- Set of final states `F ⊆ Q`. -/
  accept : Set Q
  /-- Transition relation `δ : Q × α → P(Q)`. -/
  step : Q → α → Set Q
  /-- Requirement that translucent letters have empty transitions: `a ∈ τ(q) → δ(q, a) = ∅`. -/
  step_eq_empty_of_mem_tau : ∀ q a, a ∈ tau q → step q a = ∅

namespace NFAwtl

variable {α : Type u} {Q : Type v} {Q' : Type w}

/-- An `NFAwtl` is deterministic (`DFAwtl`, Definition `DefNFAwtl1`) if `|I| = 1` and
`|δ(q, a)| ≤ 1` for all `q` and `a`. -/
structure IsDeterministic (A : NFAwtl α Q) : Prop where
  /-- Unique initial state (`|I| = 1`). -/
  start_singleton : ∃ q₀, A.start = {q₀}
  /-- At most one successor per state-letter pair (`|δ(q, a)| ≤ 1`). -/
  step_subsingleton : ∀ q a, (A.step q a).Subsingleton

/-- Characterization of `NFAwtl.IsDeterministic`. -/
theorem isDeterministic_iff (A : NFAwtl α Q) :
    A.IsDeterministic ↔ (∃ q₀, A.start = {q₀}) ∧ ∀ q a, (A.step q a).Subsingleton :=
  ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

/-- Single-step computation relation `⊢_A` of an `NFAwtl` (Definition `DefNFAwtl1`). -/
inductive Step (A : NFAwtl α Q) : Config α Q → Config α Q → Prop where
  /-- Read and delete the first non-translucent letter `a` and transition to `q' ∈ δ(q, a)`. -/
  | read {q q' : Q} {w u v : List α} {a : α} (hw : w = u ++ a :: v)
      (hu : ∀ x ∈ u, x ∈ A.tau q) (ha : a ∉ A.tau q) (hq' : q' ∈ A.step q a) :
      Step A (.running q w) (.running q' (u ++ v))
  /-- Reject when the first non-translucent letter `a` has no outgoing transition. -/
  | rejectLetter {q : Q} {w u v : List α} {a : α} (hw : w = u ++ a :: v)
      (hu : ∀ x ∈ u, x ∈ A.tau q) (ha : a ∉ A.tau q) (hstep : A.step q a = ∅) :
      Step A (.running q w) .reject
  /-- Accept when all remaining letters are translucent and `q ∈ F`. -/
  | accept {q : Q} {w : List α} (hw : ∀ x ∈ w, x ∈ A.tau q) (hf : q ∈ A.accept) :
      Step A (.running q w) .accept
  /-- Reject when all remaining letters are translucent and `q ∉ F`. -/
  | rejectEnd {q : Q} {w : List α} (hw : ∀ x ∈ w, x ∈ A.tau q) (hf : q ∉ A.accept) :
      Step A (.running q w) .reject

/-- Multi-step computation relation `⊢_A^*` of an `NFAwtl`. -/
abbrev Steps (A : NFAwtl α Q) : Config α Q → Config α Q → Prop :=
  Relation.ReflTransGen A.Step

/-- Language `L(A)` accepted by an `NFAwtl` (Definition `DefNFAwtl1`). -/
def language (A : NFAwtl α Q) : Language α :=
  {w | ∃ q₀ ∈ A.start, A.Steps (.running q₀ w) .accept}

/-- Membership in `A.language`. -/
theorem mem_language_iff (A : NFAwtl α Q) (w : List α) :
    w ∈ A.language ↔ ∃ q₀ ∈ A.start, A.Steps (.running q₀ w) .accept := Iff.rfl

/-- No step leaves the accepting configuration. -/
theorem not_step_accept (A : NFAwtl α Q) (c : Config α Q) : ¬ A.Step .accept c := by
  intro h; cases h

/-- No step leaves the rejecting configuration. -/
theorem not_step_reject (A : NFAwtl α Q) (c : Config α Q) : ¬ A.Step .reject c := by
  intro h; cases h

/-- A rejecting configuration cannot reach acceptance. -/
theorem not_steps_reject_accept (A : NFAwtl α Q) : ¬ A.Steps .reject .accept := by
  intro h
  cases h using Relation.ReflTransGen.head_induction_on with
  | head hstep _ => exact A.not_step_reject _ hstep

/-- A deterministic `NFAwtl` has a functional single-step relation. -/
theorem Step.deterministic {A : NFAwtl α Q} (hdet : A.IsDeterministic)
    {c c₁ c₂ : Config α Q} (h₁ : A.Step c c₁) (h₂ : A.Step c c₂) : c₁ = c₂ := by
  classical
  cases c with
  | accept => exact (A.not_step_accept _ h₁).elim
  | reject => exact (A.not_step_reject _ h₁).elim
  | running q w =>
    let ea : EndAction Q := if q ∈ A.accept then .accept else .states ∅
    have toGen : ∀ {c'}, A.Step (.running q w) c' →
        ∃ r, GenStep (A.tau q) (A.step q) ea w r ∧
          c' = match r with
            | .read u _ v q' => .running q' (u ++ v)
            | .reject => .reject
            | .accept => .accept
            | .repeatEnd q' => .running q' w := by
      intro c' h
      cases h with
      | read hw hu ha hq => exact ⟨_, .read hw hu ha hq, rfl⟩
      | rejectLetter hw hu ha hs => exact ⟨_, .rejectLetter hw hu ha hs, rfl⟩
      | accept hw hf => exact ⟨_, .accept hw (by simp [ea, hf]), rfl⟩
      | rejectEnd hw hf => exact ⟨_, .rejectEnd hw (by simp [ea, hf]), rfl⟩
    obtain ⟨r₁, hg₁, hc₁⟩ := toGen h₁
    obtain ⟨r₂, hg₂, hc₂⟩ := toGen h₂
    have he : ∀ S, ea = .states S → S.Subsingleton := by
      intro S hS; simp only [ea] at hS; split_ifs at hS
      cases hS; exact Set.subsingleton_empty
    have hr := GenStep.deterministic (hdet.2 q) he hg₁ hg₂
    rw [hc₁, hc₂, hr]

/-- In a deterministic `NFAwtl`, if `c ⊢ c'`, then `c` reaches `accept` iff `c'` reaches
`accept`. -/
theorem steps_accept_iff_of_step {A : NFAwtl α Q} (hdet : A.IsDeterministic)
    {c c' : Config α Q} (hstep : A.Step c c') :
    A.Steps c .accept ↔ A.Steps c' .accept := by
  constructor
  · intro h
    cases h using Relation.ReflTransGen.head_induction_on with
    | refl => exact absurd hstep (A.not_step_accept _)
    | head h1 hrest =>
      rw [hstep.deterministic hdet h1]
      exact hrest
  · exact Relation.ReflTransGen.head hstep

/-- In a deterministic `NFAwtl`, if `c ⊢^* c'`, then `c` reaches `accept` iff `c'` reaches
`accept`. -/
theorem steps_accept_iff_of_steps {A : NFAwtl α Q} (hdet : A.IsDeterministic)
    {c c' : Config α Q} (hsteps : A.Steps c c') :
    A.Steps c .accept ↔ A.Steps c' .accept := by
  induction hsteps with
  | refl => exact Iff.rfl
  | tail _ hstep ih => exact ih.trans (steps_accept_iff_of_step hdet hstep)

/-- Reindex the state set of an `NFAwtl` along an equivalence `e : Q ≃ Q'`. -/
def reindex (A : NFAwtl α Q) (e : Q ≃ Q') : NFAwtl α Q' where
  tau q' := A.tau (e.symm q')
  start := e '' A.start
  accept := e '' A.accept
  step q' a := e '' A.step (e.symm q') a
  step_eq_empty_of_mem_tau q' a ha := by
    rw [A.step_eq_empty_of_mem_tau (e.symm q') a ha, Set.image_empty]

private theorem step_reindex_iff (A : NFAwtl α Q) (e : Q ≃ Q') (c₁ c₂ : Config α Q) :
    (A.reindex e).Step (Config.equiv e c₁) (Config.equiv e c₂) ↔ A.Step c₁ c₂ := by
  constructor
  · intro h
    cases c₁ with
    | accept => cases h
    | reject => cases h
    | running q w =>
      cases c₂ with
      | running q₂ w₂ =>
        cases h with
        | read hw hu ha hq' =>
          simp only [reindex, Equiv.symm_apply_apply, Set.mem_image] at hu ha hq'
          obtain ⟨p, hp, hpe⟩ := hq'
          cases e.injective hpe
          exact .read hw hu ha hp
      | accept =>
        cases h with
        | accept hw hf =>
          simp only [reindex, Equiv.symm_apply_apply, Set.mem_image] at hw hf
          obtain ⟨p, hp, hpe⟩ := hf
          cases e.injective hpe
          exact .accept hw hp
      | reject =>
        cases h with
        | rejectLetter hw hu ha hstep =>
          simp only [reindex, Equiv.symm_apply_apply, Set.image_eq_empty] at hu ha hstep
          exact .rejectLetter hw hu ha hstep
        | rejectEnd hw hf =>
          simp only [reindex, Equiv.symm_apply_apply, Set.mem_image] at hw hf
          exact .rejectEnd hw (fun hq => hf ⟨q, hq, rfl⟩)
  · intro h
    cases h with
    | read hw hu ha hq' =>
      exact .read hw (by simpa [reindex] using hu) (by simpa [reindex] using ha)
        ⟨_, by simpa [reindex] using hq', rfl⟩
    | rejectLetter hw hu ha hstep =>
      exact .rejectLetter hw (by simpa [reindex] using hu) (by simpa [reindex] using ha)
        (by simp [reindex, hstep])
    | accept hw hf =>
      exact .accept (by simpa [reindex] using hw) ⟨_, hf, rfl⟩
    | rejectEnd hw hf =>
      exact .rejectEnd (by simpa [reindex] using hw)
        (by rintro ⟨p, hp, hpe⟩; exact hf (e.injective hpe ▸ hp))

/-- Reindexing preserves the accepted language of an `NFAwtl`. -/
theorem reindex_language (A : NFAwtl α Q) (e : Q ≃ Q') :
    (A.reindex e).language = A.language := by
  ext w
  simp only [mem_language_iff]
  constructor
  · rintro ⟨q₀', ⟨q₀, hq₀, rfl⟩, hsteps⟩
    exact ⟨q₀, hq₀, (steps_equiv_iff (Config.equiv e) (step_reindex_iff A e)
      (.running q₀ w) .accept).mp hsteps⟩
  · rintro ⟨q₀, hq₀, hsteps⟩
    exact ⟨e q₀, ⟨q₀, hq₀, rfl⟩, (steps_equiv_iff (Config.equiv e) (step_reindex_iff A e)
      (.running q₀ w) .accept).mpr hsteps⟩

/-- Reindexing preserves determinism of an `NFAwtl`. -/
theorem reindex_isDeterministic {A : NFAwtl α Q} (hdet : A.IsDeterministic) (e : Q ≃ Q') :
    (A.reindex e).IsDeterministic := by
  refine ⟨?_, ?_⟩
  · obtain ⟨q₀, hq₀⟩ := hdet.1
    exact ⟨e q₀, by simp [reindex, hq₀]⟩
  · intro q' a x hx y hy
    obtain ⟨p₁, hp₁, rfl⟩ := hx
    obtain ⟨p₂, hp₂, rfl⟩ := hy
    rw [hdet.2 _ _ hp₁ hp₂]

end NFAwtl

/-- Class `L(NFAwtl)` of languages over `α` accepted by finite `NFAwtl`s. -/
def IsNFAwtlLang {α : Type u} (L : Language α) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (A : NFAwtl α Q), A.language = L

/-- Characterization of `IsNFAwtlLang`. -/
theorem isNFAwtlLang_iff {α : Type u} (L : Language α) :
    IsNFAwtlLang L ↔ ∃ (Q : Type) (_ : Fintype Q) (A : NFAwtl α Q), A.language = L := Iff.rfl

/-- Class `L(DFAwtl)` of languages over `α` accepted by finite `DFAwtl`s. -/
def IsDFAwtlLang {α : Type u} (L : Language α) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (A : NFAwtl α Q), A.IsDeterministic ∧ A.language = L

/-- Characterization of `IsDFAwtlLang`. -/
theorem isDFAwtlLang_iff {α : Type u} (L : Language α) :
    IsDFAwtlLang L ↔
      ∃ (Q : Type) (_ : Fintype Q) (A : NFAwtl α Q), A.IsDeterministic ∧ A.language = L := Iff.rfl

/-- Construct `IsNFAwtlLang` from a finite state type in any universe. -/
theorem isNFAwtlLang_of_finite {α : Type u} {Q : Type v} [Finite Q]
    (A : NFAwtl α Q) : IsNFAwtlLang A.language := by
  classical
  have : Fintype Q := Fintype.ofFinite Q
  exact ⟨Fin (Fintype.card Q), inferInstance, A.reindex (Fintype.equivFin Q),
    A.reindex_language _⟩

/-- Construct `IsDFAwtlLang` from a deterministic `NFAwtl` on a finite state type in any
universe. -/
theorem isDFAwtlLang_of_finite {α : Type u} {Q : Type v} [Finite Q]
    (A : NFAwtl α Q) (hdet : A.IsDeterministic) : IsDFAwtlLang A.language := by
  classical
  have : Fintype Q := Fintype.ofFinite Q
  exact ⟨Fin (Fintype.card Q), inferInstance, A.reindex (Fintype.equivFin Q),
    A.reindex_isDeterministic hdet _, A.reindex_language _⟩

/-! ### Definition 2 (`DefRNFAwtl`): RNFAwtl and RDFAwtl -/

/-- A repetitive nondeterministic finite automaton with translucent letters (`RNFAwtl`,
Definition `DefRNFAwtl`). -/
@[ext]
structure RNFAwtl (α : Type u) (Q : Type v) : Type (max u v) where
  /-- Translucency mapping `τ : Q → P(α)`. -/
  tau : Q → Set α
  /-- Set of initial states `I ⊆ Q`. -/
  start : Set Q
  /-- Letter transition relation `δ : Q × α → P(Q)`. -/
  step : Q → α → Set Q
  /-- Sentinel transition `δ(q, ◁) ∈ P(Q) ∪ {Accept}`. -/
  endStep : Q → EndAction Q
  /-- Requirement that translucent letters have empty transitions: `a ∈ τ(q) → δ(q, a) = ∅`. -/
  step_eq_empty_of_mem_tau : ∀ q a, a ∈ tau q → step q a = ∅

namespace RNFAwtl

variable {α : Type u} {Q : Type v} {Q' : Type w}

/-- An `RNFAwtl` is deterministic (`RDFAwtl`, Definition `DefRNFAwtl`) if `|I| = 1`,
`|δ(q, a)| ≤ 1` for all `q, a`, and whenever `δ(q, ◁) = S ⊆ Q`, `|S| ≤ 1`. -/
structure IsDeterministic (A : RNFAwtl α Q) : Prop where
  /-- Unique initial state (`|I| = 1`). -/
  start_singleton : ∃ q₀, A.start = {q₀}
  /-- At most one successor per state-letter pair (`|δ(q, a)| ≤ 1`). -/
  step_subsingleton : ∀ q a, (A.step q a).Subsingleton
  /-- At most one continuing sentinel state (`|δ(q, ◁)| ≤ 1` when `δ(q, ◁) ⊆ Q`). -/
  endStep_subsingleton : ∀ q S, A.endStep q = .states S → S.Subsingleton

/-- Characterization of `RNFAwtl.IsDeterministic`. -/
theorem isDeterministic_iff (A : RNFAwtl α Q) :
    A.IsDeterministic ↔
      (∃ q₀, A.start = {q₀}) ∧
      (∀ q a, (A.step q a).Subsingleton) ∧
      (∀ q S, A.endStep q = .states S → S.Subsingleton) :=
  ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

/-- Single-step computation relation `⊢_A` of an `RNFAwtl` (Definition `DefRNFAwtl`). -/
inductive Step (A : RNFAwtl α Q) : Config α Q → Config α Q → Prop where
  /-- Read and delete the first non-translucent letter `a` and transition to `q' ∈ δ(q, a)`. -/
  | read {q q' : Q} {w u v : List α} {a : α} (hw : w = u ++ a :: v)
      (hu : ∀ x ∈ u, x ∈ A.tau q) (ha : a ∉ A.tau q) (hq' : q' ∈ A.step q a) :
      Step A (.running q w) (.running q' (u ++ v))
  /-- Reject when the first non-translucent letter `a` has no outgoing transition. -/
  | rejectLetter {q : Q} {w u v : List α} {a : α} (hw : w = u ++ a :: v)
      (hu : ∀ x ∈ u, x ∈ A.tau q) (ha : a ∉ A.tau q) (hstep : A.step q a = ∅) :
      Step A (.running q w) .reject
  /-- Accept when all remaining letters are translucent and `δ(q, ◁) = Accept`. -/
  | accept {q : Q} {w : List α} (hw : ∀ x ∈ w, x ∈ A.tau q)
      (hend : A.endStep q = .accept) :
      Step A (.running q w) .accept
  /-- Reject when all remaining letters are translucent and `δ(q, ◁) = ∅`. -/
  | rejectEnd {q : Q} {w : List α} (hw : ∀ x ∈ w, x ∈ A.tau q)
      (hend : A.endStep q = .states ∅) :
      Step A (.running q w) .reject
  /-- Change state to `q' ∈ δ(q, ◁)` and restart from the left end without deleting letters. -/
  | repeatEnd {q q' : Q} {w : List α} {S : Set Q} (hw : ∀ x ∈ w, x ∈ A.tau q)
      (hend : A.endStep q = .states S) (hq' : q' ∈ S) :
      Step A (.running q w) (.running q' w)

/-- Multi-step computation relation `⊢_A^*` of an `RNFAwtl`. -/
abbrev Steps (A : RNFAwtl α Q) : Config α Q → Config α Q → Prop :=
  Relation.ReflTransGen A.Step

/-- Language `L(A)` accepted by an `RNFAwtl` (Definition `DefRNFAwtl`). -/
def language (A : RNFAwtl α Q) : Language α :=
  {w | ∃ q₀ ∈ A.start, A.Steps (.running q₀ w) .accept}

/-- Membership in `A.language`. -/
theorem mem_language_iff (A : RNFAwtl α Q) (w : List α) :
    w ∈ A.language ↔ ∃ q₀ ∈ A.start, A.Steps (.running q₀ w) .accept := Iff.rfl

/-- No step leaves the accepting configuration. -/
theorem not_step_accept (A : RNFAwtl α Q) (c : Config α Q) : ¬ A.Step .accept c := by
  intro h; cases h

/-- No step leaves the rejecting configuration. -/
theorem not_step_reject (A : RNFAwtl α Q) (c : Config α Q) : ¬ A.Step .reject c := by
  intro h; cases h

/-- A rejecting configuration cannot reach acceptance. -/
theorem not_steps_reject_accept (A : RNFAwtl α Q) : ¬ A.Steps .reject .accept := by
  intro h
  cases h using Relation.ReflTransGen.head_induction_on with
  | head hstep _ => exact A.not_step_reject _ hstep

/-- Every active configuration of an `RNFAwtl` has at least one outgoing step. -/
theorem exists_step_running (A : RNFAwtl α Q) (q : Q) (w : List α) :
    ∃ c, A.Step (.running q w) c := by
  rcases exists_split_or_all_mem (A.tau q) w with hw | ⟨u, a, v, hw, hu, ha⟩
  · cases hend : A.endStep q with
    | accept => exact ⟨.accept, .accept hw hend⟩
    | states S =>
      rcases Set.eq_empty_or_nonempty S with rfl | ⟨q', hq'⟩
      · exact ⟨.reject, .rejectEnd hw hend⟩
      · exact ⟨.running q' w, .repeatEnd hw hend hq'⟩
  · rcases Set.eq_empty_or_nonempty (A.step q a) with hstep | ⟨q', hq'⟩
    · exact ⟨.reject, .rejectLetter hw hu ha hstep⟩
    · exact ⟨.running q' (u ++ v), .read hw hu ha hq'⟩

/-- A deterministic `RNFAwtl` has a functional single-step relation. -/
theorem Step.deterministic {A : RNFAwtl α Q} (hdet : A.IsDeterministic)
    {c c₁ c₂ : Config α Q} (h₁ : A.Step c c₁) (h₂ : A.Step c c₂) : c₁ = c₂ := by
  cases c with
  | accept => exact (A.not_step_accept _ h₁).elim
  | reject => exact (A.not_step_reject _ h₁).elim
  | running q w =>
    have toGen : ∀ {c'}, A.Step (.running q w) c' →
        ∃ r, GenStep (A.tau q) (A.step q) (A.endStep q) w r ∧
          c' = match r with
            | .read u _ v q' => .running q' (u ++ v)
            | .reject => .reject
            | .accept => .accept
            | .repeatEnd q' => .running q' w := by
      intro c' h
      cases h with
      | read hw hu ha hq => exact ⟨_, .read hw hu ha hq, rfl⟩
      | rejectLetter hw hu ha hs => exact ⟨_, .rejectLetter hw hu ha hs, rfl⟩
      | accept hw he => exact ⟨_, .accept hw he, rfl⟩
      | rejectEnd hw he => exact ⟨_, .rejectEnd hw he, rfl⟩
      | repeatEnd hw he hq => exact ⟨_, .repeatEnd hw he hq, rfl⟩
    obtain ⟨r₁, hg₁, hc₁⟩ := toGen h₁
    obtain ⟨r₂, hg₂, hc₂⟩ := toGen h₂
    rw [hc₁, hc₂, GenStep.deterministic (hdet.step_subsingleton q) (hdet.endStep_subsingleton q)
      hg₁ hg₂]

/-- In a deterministic `RNFAwtl`, if `c ⊢ c'`, then `c` reaches `accept` iff `c'` reaches
`accept`. -/
theorem steps_accept_iff_of_step {A : RNFAwtl α Q} (hdet : A.IsDeterministic)
    {c c' : Config α Q} (hstep : A.Step c c') :
    A.Steps c .accept ↔ A.Steps c' .accept := by
  constructor
  · intro h
    cases h using Relation.ReflTransGen.head_induction_on with
    | refl => exact absurd hstep (A.not_step_accept _)
    | head h1 hrest =>
      rw [hstep.deterministic hdet h1]
      exact hrest
  · exact Relation.ReflTransGen.head hstep

/-- In a deterministic `RNFAwtl`, if `c ⊢^* c'`, then `c` reaches `accept` iff `c'` reaches
`accept`. -/
theorem steps_accept_iff_of_steps {A : RNFAwtl α Q} (hdet : A.IsDeterministic)
    {c c' : Config α Q} (hsteps : A.Steps c c') :
    A.Steps c .accept ↔ A.Steps c' .accept := by
  induction hsteps with
  | refl => exact Iff.rfl
  | tail _ hstep ih => exact ih.trans (steps_accept_iff_of_step hdet hstep)

/-- A deterministic `RNFAwtl` that takes a positive-length cycle from `c` back to `c` can never
reach `accept` from `c`. -/
theorem not_steps_accept_of_cycle {A : RNFAwtl α Q} (hdet : A.IsDeterministic)
    {c : Config α Q} (hcyc : Relation.TransGen A.Step c c) : ¬ A.Steps c .accept :=
  not_steps_of_cycle (fun h₁ h₂ => h₁.deterministic hdet h₂) (A.not_step_accept) hcyc

/-- Reindex the state set of an `RNFAwtl` along an equivalence `e : Q ≃ Q'`. -/
def reindex (A : RNFAwtl α Q) (e : Q ≃ Q') : RNFAwtl α Q' where
  tau q' := A.tau (e.symm q')
  start := e '' A.start
  step q' a := e '' A.step (e.symm q') a
  endStep q' := EndAction.map e (A.endStep (e.symm q'))
  step_eq_empty_of_mem_tau q' a ha := by
    rw [A.step_eq_empty_of_mem_tau (e.symm q') a ha, Set.image_empty]

private theorem step_reindex_iff (A : RNFAwtl α Q) (e : Q ≃ Q') (c₁ c₂ : Config α Q) :
    (A.reindex e).Step (Config.equiv e c₁) (Config.equiv e c₂) ↔ A.Step c₁ c₂ := by
  constructor
  · intro h
    cases c₁ with
    | accept => cases h
    | reject => cases h
    | running q w =>
      cases c₂ with
      | running q₂ w₂ =>
        cases h with
        | read hw hu ha hq' =>
          simp only [reindex, Equiv.symm_apply_apply, Set.mem_image] at hu ha hq'
          obtain ⟨p, hp, hpe⟩ := hq'
          cases e.injective hpe
          exact .read hw hu ha hp
        | repeatEnd hw hend hq' =>
          simp only [reindex, Equiv.symm_apply_apply] at hw hend
          cases hend₀ : A.endStep q with
          | accept => rw [hend₀] at hend; cases hend
          | states S =>
            rw [hend₀, EndAction.map_states] at hend
            cases hend
            obtain ⟨p, hp, hpe⟩ := hq'
            cases e.injective hpe
            exact .repeatEnd hw hend₀ hp
      | accept =>
        cases h with
        | accept hw hend =>
          simp only [reindex, Equiv.symm_apply_apply] at hw hend
          cases hend₀ : A.endStep q with
          | accept => exact .accept hw hend₀
          | states S => rw [hend₀] at hend; cases hend
      | reject =>
        cases h with
        | rejectLetter hw hu ha hstep =>
          simp only [reindex, Equiv.symm_apply_apply, Set.image_eq_empty] at hu ha hstep
          exact .rejectLetter hw hu ha hstep
        | rejectEnd hw hend =>
          simp only [reindex, Equiv.symm_apply_apply] at hw hend
          cases hend₀ : A.endStep q with
          | accept => rw [hend₀] at hend; cases hend
          | states S =>
            rw [hend₀, EndAction.map_states] at hend
            have hS : S = ∅ := Set.image_eq_empty.mp (EndAction.states.inj hend)
            subst hS
            exact .rejectEnd hw hend₀
  · intro h
    cases h with
    | read hw hu ha hq' =>
      exact .read hw (by simpa [reindex] using hu) (by simpa [reindex] using ha)
        ⟨_, by simpa [reindex] using hq', rfl⟩
    | rejectLetter hw hu ha hstep =>
      exact .rejectLetter hw (by simpa [reindex] using hu) (by simpa [reindex] using ha)
        (by simp [reindex, hstep])
    | accept hw hend =>
      exact .accept (by simpa [reindex] using hw) (by simp [reindex, hend])
    | rejectEnd hw hend =>
      exact .rejectEnd (by simpa [reindex] using hw) (by simp [reindex, hend])
    | repeatEnd hw hend hq' =>
      exact .repeatEnd (S := e '' _) (by simpa [reindex] using hw) (by simp [reindex, hend])
        ⟨_, hq', rfl⟩

/-- Reindexing preserves the accepted language of an `RNFAwtl`. -/
theorem reindex_language (A : RNFAwtl α Q) (e : Q ≃ Q') :
    (A.reindex e).language = A.language := by
  ext w
  simp only [mem_language_iff]
  constructor
  · rintro ⟨q₀', ⟨q₀, hq₀, rfl⟩, hsteps⟩
    exact ⟨q₀, hq₀, (steps_equiv_iff (Config.equiv e) (step_reindex_iff A e)
      (.running q₀ w) .accept).mp hsteps⟩
  · rintro ⟨q₀, hq₀, hsteps⟩
    exact ⟨e q₀, ⟨q₀, hq₀, rfl⟩, (steps_equiv_iff (Config.equiv e) (step_reindex_iff A e)
      (.running q₀ w) .accept).mpr hsteps⟩

/-- Reindexing preserves determinism of an `RNFAwtl`. -/
theorem reindex_isDeterministic {A : RNFAwtl α Q} (hdet : A.IsDeterministic) (e : Q ≃ Q') :
    (A.reindex e).IsDeterministic := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨q₀, hq₀⟩ := hdet.1
    exact ⟨e q₀, by simp [reindex, hq₀]⟩
  · intro q' a x hx y hy
    obtain ⟨p₁, hp₁, rfl⟩ := hx
    obtain ⟨p₂, hp₂, rfl⟩ := hy
    rw [hdet.step_subsingleton _ _ hp₁ hp₂]
  · intro q' S hend x hx y hy
    simp only [reindex] at hend
    cases hend₀ : A.endStep (e.symm q') with
    | accept => rw [hend₀] at hend; cases hend
    | states S₀ =>
      rw [hend₀, EndAction.map_states] at hend
      cases hend
      obtain ⟨p₁, hp₁, rfl⟩ := hx
      obtain ⟨p₂, hp₂, rfl⟩ := hy
      rw [hdet.endStep_subsingleton _ _ hend₀ hp₁ hp₂]

end RNFAwtl

/-- Class `L(RNFAwtl)` of languages over `α` accepted by finite `RNFAwtl`s. -/
def IsRNFAwtlLang {α : Type u} (L : Language α) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (A : RNFAwtl α Q), A.language = L

/-- Characterization of `IsRNFAwtlLang`. -/
theorem isRNFAwtlLang_iff {α : Type u} (L : Language α) :
    IsRNFAwtlLang L ↔ ∃ (Q : Type) (_ : Fintype Q) (A : RNFAwtl α Q), A.language = L := Iff.rfl

/-- Class `L(RDFAwtl)` of languages over `α` accepted by finite `RDFAwtl`s. -/
def IsRDFAwtlLang {α : Type u} (L : Language α) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (A : RNFAwtl α Q), A.IsDeterministic ∧ A.language = L

/-- Characterization of `IsRDFAwtlLang`. -/
theorem isRDFAwtlLang_iff {α : Type u} (L : Language α) :
    IsRDFAwtlLang L ↔
      ∃ (Q : Type) (_ : Fintype Q) (A : RNFAwtl α Q), A.IsDeterministic ∧ A.language = L := Iff.rfl

/-- Construct `IsRNFAwtlLang` from a finite state type in any universe. -/
theorem isRNFAwtlLang_of_finite {α : Type u} {Q : Type v} [Finite Q]
    (A : RNFAwtl α Q) : IsRNFAwtlLang A.language := by
  classical
  have : Fintype Q := Fintype.ofFinite Q
  exact ⟨Fin (Fintype.card Q), inferInstance, A.reindex (Fintype.equivFin Q),
    A.reindex_language _⟩

/-- Construct `IsRDFAwtlLang` from a deterministic `RNFAwtl` on a finite state type in any
universe. -/
theorem isRDFAwtlLang_of_finite {α : Type u} {Q : Type v} [Finite Q]
    (A : RNFAwtl α Q) (hdet : A.IsDeterministic) : IsRDFAwtlLang A.language := by
  classical
  have : Fintype Q := Fintype.ofFinite Q
  exact ⟨Fin (Fintype.card Q), inferInstance, A.reindex (Fintype.equivFin Q),
    A.reindex_isDeterministic hdet _, A.reindex_language _⟩

/-! ### Definition 5 (`DefNonret`): nr-nr-NFAwtl and nr-nr-DFAwtl -/

/-- A non-repetitive non-returning finite automaton with translucent letters (`nr-nr-NFAwtl`,
Definition `DefNonret`). It has the same tuple components as an `NFAwtl` with a non-returning
single-step relation. -/
@[ext]
structure NRNRNFAwtl (α : Type u) (Q : Type v) : Type (max u v) extends NFAwtl α Q

namespace NRNRNFAwtl

variable {α : Type u} {Q : Type v}

/-- Determinism (`nr-nr-DFAwtl`, Definition `DefNonret`). -/
abbrev IsDeterministic (A : NRNRNFAwtl α Q) : Prop :=
  A.toNFAwtl.IsDeterministic

/-- Characterization of `NRNRNFAwtl.IsDeterministic`. -/
theorem isDeterministic_iff (A : NRNRNFAwtl α Q) :
    A.IsDeterministic ↔ (∃ q₀, A.start = {q₀}) ∧ ∀ q a, (A.step q a).Subsingleton :=
  A.toNFAwtl.isDeterministic_iff

/-- Single-step computation relation `⊢_A` of an `nr-nr-NFAwtl` (Definition `DefNonret`). -/
inductive Step (A : NRNRNFAwtl α Q) : NRConfig α Q → NRConfig α Q → Prop where
  /-- Read and delete the first non-translucent letter right of the head without returning. -/
  | read {q q' : Q} {x w u v : List α} {a : α} (hw : w = u ++ a :: v)
      (hu : ∀ c ∈ u, c ∈ A.tau q) (ha : a ∉ A.tau q) (hq' : q' ∈ A.step q a) :
      Step A (.running x q w) (.running (x ++ u) q' v)
  /-- Reject when the first non-translucent letter right of the head has no transition. -/
  | rejectLetter {q : Q} {x w u v : List α} {a : α} (hw : w = u ++ a :: v)
      (hu : ∀ c ∈ u, c ∈ A.tau q) (ha : a ∉ A.tau q) (hstep : A.step q a = ∅) :
      Step A (.running x q w) .reject
  /-- Accept when all letters right of the head are translucent and `q ∈ F`. -/
  | accept {q : Q} {x w : List α} (hw : ∀ c ∈ w, c ∈ A.tau q) (hf : q ∈ A.accept) :
      Step A (.running x q w) .accept
  /-- Reject when all letters right of the head are translucent and `q ∉ F`. -/
  | rejectEnd {q : Q} {x w : List α} (hw : ∀ c ∈ w, c ∈ A.tau q) (hf : q ∉ A.accept) :
      Step A (.running x q w) .reject

/-- Multi-step computation relation `⊢_A^*` of an `nr-nr-NFAwtl`. -/
abbrev Steps (A : NRNRNFAwtl α Q) : NRConfig α Q → NRConfig α Q → Prop :=
  Relation.ReflTransGen A.Step

/-- Language `L(A)` accepted by an `nr-nr-NFAwtl` (Definition `DefNonret`). -/
def language (A : NRNRNFAwtl α Q) : Language α :=
  {w | ∃ q₀ ∈ A.start, A.Steps (.running [] q₀ w) .accept}

/-- Membership in `A.language`. -/
theorem mem_language_iff (A : NRNRNFAwtl α Q) (w : List α) :
    w ∈ A.language ↔ ∃ q₀ ∈ A.start, A.Steps (.running [] q₀ w) .accept := Iff.rfl

end NRNRNFAwtl

/-- Class `L(nr-nr-NFAwtl)` of languages over `α` accepted by finite `nr-nr-NFAwtl`s. -/
def IsNRNRNFAwtlLang {α : Type u} (L : Language α) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (A : NRNRNFAwtl α Q), A.language = L

/-- Characterization of `IsNRNRNFAwtlLang`. -/
theorem isNRNRNFAwtlLang_iff {α : Type u} (L : Language α) :
    IsNRNRNFAwtlLang L ↔
      ∃ (Q : Type) (_ : Fintype Q) (A : NRNRNFAwtl α Q), A.language = L := Iff.rfl

/-- Class `L(nr-nr-DFAwtl)` of languages over `α` accepted by finite `nr-nr-DFAwtl`s. -/
def IsNRNRDFAwtlLang {α : Type u} (L : Language α) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (A : NRNRNFAwtl α Q), A.IsDeterministic ∧ A.language = L

/-- Characterization of `IsNRNRDFAwtlLang`. -/
theorem isNRNRDFAwtlLang_iff {α : Type u} (L : Language α) :
    IsNRNRDFAwtlLang L ↔
      ∃ (Q : Type) (_ : Fintype Q) (A : NRNRNFAwtl α Q),
        A.IsDeterministic ∧ A.language = L := Iff.rfl

/-! ### Definition 7 (`DefnrDFAwtl`): nr-NFAwtl and nr-DFAwtl -/

/-- A non-returning finite automaton with translucent letters (`nr-NFAwtl`, Definition
`DefnrDFAwtl`). It is both non-returning and repetitive. -/
@[ext]
structure NRNFAwtl (α : Type u) (Q : Type v) : Type (max u v) extends RNFAwtl α Q

namespace NRNFAwtl

variable {α : Type u} {Q : Type v} {Q' : Type w}

/-- Determinism (`nr-DFAwtl`, Definition `DefnrDFAwtl`). -/
abbrev IsDeterministic (A : NRNFAwtl α Q) : Prop :=
  A.toRNFAwtl.IsDeterministic

/-- Characterization of `NRNFAwtl.IsDeterministic`. -/
theorem isDeterministic_iff (A : NRNFAwtl α Q) :
    A.IsDeterministic ↔
      (∃ q₀, A.start = {q₀}) ∧
      (∀ q a, (A.step q a).Subsingleton) ∧
      (∀ q S, A.endStep q = .states S → S.Subsingleton) :=
  A.toRNFAwtl.isDeterministic_iff

/-- Single-step computation relation `⊢_A` of an `nr-NFAwtl` (Definition `DefnrDFAwtl`). -/
inductive Step (A : NRNFAwtl α Q) : NRConfig α Q → NRConfig α Q → Prop where
  /-- Read and delete the first non-translucent letter right of the head without returning. -/
  | read {q q' : Q} {x w u v : List α} {a : α} (hw : w = u ++ a :: v)
      (hu : ∀ c ∈ u, c ∈ A.tau q) (ha : a ∉ A.tau q) (hq' : q' ∈ A.step q a) :
      Step A (.running x q w) (.running (x ++ u) q' v)
  /-- Reject when the first non-translucent letter right of the head has no transition. -/
  | rejectLetter {q : Q} {x w u v : List α} {a : α} (hw : w = u ++ a :: v)
      (hu : ∀ c ∈ u, c ∈ A.tau q) (ha : a ∉ A.tau q) (hstep : A.step q a = ∅) :
      Step A (.running x q w) .reject
  /-- Accept when all letters right of the head are translucent and `δ(q, ◁) = Accept`. -/
  | accept {q : Q} {x w : List α} (hw : ∀ c ∈ w, c ∈ A.tau q)
      (hend : A.endStep q = .accept) :
      Step A (.running x q w) .accept
  /-- Reject when all letters right of the head are translucent and `δ(q, ◁) = ∅`. -/
  | rejectEnd {q : Q} {x w : List α} (hw : ∀ c ∈ w, c ∈ A.tau q)
      (hend : A.endStep q = .states ∅) :
      Step A (.running x q w) .reject
  /-- Return head to the left end of `x ++ w` in state `q' ∈ δ(q, ◁)`. -/
  | repeatEnd {q q' : Q} {x w : List α} {S : Set Q} (hw : ∀ c ∈ w, c ∈ A.tau q)
      (hend : A.endStep q = .states S) (hq' : q' ∈ S) :
      Step A (.running x q w) (.running [] q' (x ++ w))

/-- Multi-step computation relation `⊢_A^*` of an `nr-NFAwtl`. -/
abbrev Steps (A : NRNFAwtl α Q) : NRConfig α Q → NRConfig α Q → Prop :=
  Relation.ReflTransGen A.Step

/-- Language `L(A)` accepted by an `nr-NFAwtl` (Definition `DefnrDFAwtl`). -/
def language (A : NRNFAwtl α Q) : Language α :=
  {w | ∃ q₀ ∈ A.start, A.Steps (.running [] q₀ w) .accept}

/-- Membership in `A.language`. -/
theorem mem_language_iff (A : NRNFAwtl α Q) (w : List α) :
    w ∈ A.language ↔ ∃ q₀ ∈ A.start, A.Steps (.running [] q₀ w) .accept := Iff.rfl

/-- No step leaves the accepting configuration. -/
theorem not_step_accept (A : NRNFAwtl α Q) (c : NRConfig α Q) : ¬ A.Step .accept c := by
  intro h; cases h

/-- No step leaves the rejecting configuration. -/
theorem not_step_reject (A : NRNFAwtl α Q) (c : NRConfig α Q) : ¬ A.Step .reject c := by
  intro h; cases h

/-- A rejecting configuration cannot reach acceptance. -/
theorem not_steps_reject_accept (A : NRNFAwtl α Q) : ¬ A.Steps .reject .accept := by
  intro h
  cases h using Relation.ReflTransGen.head_induction_on with
  | head hstep _ => exact A.not_step_reject _ hstep

/-- A deterministic `nr-NFAwtl` has a functional single-step relation. -/
theorem Step.deterministic {A : NRNFAwtl α Q} (hdet : A.IsDeterministic)
    {c c₁ c₂ : NRConfig α Q} (h₁ : A.Step c c₁) (h₂ : A.Step c c₂) : c₁ = c₂ := by
  cases c with
  | accept => exact (A.not_step_accept _ h₁).elim
  | reject => exact (A.not_step_reject _ h₁).elim
  | running x q w =>
    have toGen : ∀ {c'}, A.Step (.running x q w) c' →
        ∃ r, GenStep (A.tau q) (A.step q) (A.endStep q) w r ∧
          c' = match r with
            | .read u _ v q' => .running (x ++ u) q' v
            | .reject => .reject
            | .accept => .accept
            | .repeatEnd q' => .running [] q' (x ++ w) := by
      intro c' h
      cases h with
      | read hw hu ha hq => exact ⟨_, .read hw hu ha hq, rfl⟩
      | rejectLetter hw hu ha hs => exact ⟨_, .rejectLetter hw hu ha hs, rfl⟩
      | accept hw he => exact ⟨_, .accept hw he, rfl⟩
      | rejectEnd hw he => exact ⟨_, .rejectEnd hw he, rfl⟩
      | repeatEnd hw he hq => exact ⟨_, .repeatEnd hw he hq, rfl⟩
    obtain ⟨r₁, hg₁, hc₁⟩ := toGen h₁
    obtain ⟨r₂, hg₂, hc₂⟩ := toGen h₂
    rw [hc₁, hc₂, GenStep.deterministic (hdet.step_subsingleton q) (hdet.endStep_subsingleton q)
      hg₁ hg₂]

/-- In a deterministic `nr-NFAwtl`, if `c ⊢ c'`, then `c` reaches `accept` iff `c'` reaches
`accept`. -/
theorem steps_accept_iff_of_step {A : NRNFAwtl α Q} (hdet : A.IsDeterministic)
    {c c' : NRConfig α Q} (hstep : A.Step c c') :
    A.Steps c .accept ↔ A.Steps c' .accept := by
  constructor
  · intro h
    cases h using Relation.ReflTransGen.head_induction_on with
    | refl => exact absurd hstep (A.not_step_accept _)
    | head h1 hrest =>
      rw [hstep.deterministic hdet h1]
      exact hrest
  · exact Relation.ReflTransGen.head hstep

/-- In a deterministic `nr-NFAwtl`, if `c ⊢^* c'`, then `c` reaches `accept` iff `c'` reaches
`accept`. -/
theorem steps_accept_iff_of_steps {A : NRNFAwtl α Q} (hdet : A.IsDeterministic)
    {c c' : NRConfig α Q} (hsteps : A.Steps c c') :
    A.Steps c .accept ↔ A.Steps c' .accept := by
  induction hsteps with
  | refl => exact Iff.rfl
  | tail _ hstep ih => exact ih.trans (steps_accept_iff_of_step hdet hstep)

/-- A deterministic `nr-NFAwtl` that takes a positive-length cycle from `c` back to `c` can never
reach `accept` from `c`. -/
theorem not_steps_accept_of_cycle {A : NRNFAwtl α Q} (hdet : A.IsDeterministic)
    {c : NRConfig α Q} (hcyc : Relation.TransGen A.Step c c) : ¬ A.Steps c .accept :=
  not_steps_of_cycle (fun h₁ h₂ => h₁.deterministic hdet h₂) (A.not_step_accept) hcyc

/-- Reindex the state set of an `nr-NFAwtl` along an equivalence `e : Q ≃ Q'`. -/
def reindex (A : NRNFAwtl α Q) (e : Q ≃ Q') : NRNFAwtl α Q' :=
  ⟨A.toRNFAwtl.reindex e⟩

private theorem step_reindex_iff (A : NRNFAwtl α Q) (e : Q ≃ Q') (c₁ c₂ : NRConfig α Q) :
    (A.reindex e).Step (NRConfig.equiv e c₁) (NRConfig.equiv e c₂) ↔ A.Step c₁ c₂ := by
  constructor
  · intro h
    cases c₁ with
    | accept => cases h
    | reject => cases h
    | running x q w =>
      cases c₂ with
      | running x₂ q₂ w₂ =>
        cases h with
        | read hw hu ha hq' =>
          simp only [reindex, RNFAwtl.reindex, Equiv.symm_apply_apply, Set.mem_image] at hu ha hq'
          obtain ⟨p, hp, hpe⟩ := hq'
          cases e.injective hpe
          exact .read hw hu ha hp
        | repeatEnd hw hend hq' =>
          simp only [reindex, RNFAwtl.reindex, Equiv.symm_apply_apply] at hw hend
          cases hend₀ : A.endStep q with
          | accept => rw [hend₀] at hend; cases hend
          | states S =>
            rw [hend₀, EndAction.map_states] at hend
            cases hend
            obtain ⟨p, hp, hpe⟩ := hq'
            cases e.injective hpe
            exact .repeatEnd hw hend₀ hp
      | accept =>
        cases h with
        | accept hw hend =>
          simp only [reindex, RNFAwtl.reindex, Equiv.symm_apply_apply] at hw hend
          cases hend₀ : A.endStep q with
          | accept => exact .accept hw hend₀
          | states S => rw [hend₀] at hend; cases hend
      | reject =>
        cases h with
        | rejectLetter hw hu ha hstep =>
          simp only [reindex, RNFAwtl.reindex, Equiv.symm_apply_apply,
            Set.image_eq_empty] at hu ha hstep
          exact .rejectLetter hw hu ha hstep
        | rejectEnd hw hend =>
          simp only [reindex, RNFAwtl.reindex, Equiv.symm_apply_apply] at hw hend
          cases hend₀ : A.endStep q with
          | accept => rw [hend₀] at hend; cases hend
          | states S =>
            rw [hend₀, EndAction.map_states] at hend
            have hS : S = ∅ := Set.image_eq_empty.mp (EndAction.states.inj hend)
            subst hS
            exact .rejectEnd hw hend₀
  · intro h
    cases h with
    | read hw hu ha hq' =>
      exact .read hw (by simpa [reindex, RNFAwtl.reindex] using hu)
        (by simpa [reindex, RNFAwtl.reindex] using ha)
        ⟨_, by simpa [reindex, RNFAwtl.reindex] using hq', rfl⟩
    | rejectLetter hw hu ha hstep =>
      exact .rejectLetter hw (by simpa [reindex, RNFAwtl.reindex] using hu)
        (by simpa [reindex, RNFAwtl.reindex] using ha)
        (by simp [reindex, RNFAwtl.reindex, hstep])
    | accept hw hend =>
      exact .accept (by simpa [reindex, RNFAwtl.reindex] using hw)
        (by simp [reindex, RNFAwtl.reindex, hend])
    | rejectEnd hw hend =>
      exact .rejectEnd (by simpa [reindex, RNFAwtl.reindex] using hw)
        (by simp [reindex, RNFAwtl.reindex, hend])
    | repeatEnd hw hend hq' =>
      exact .repeatEnd (S := e '' _) (by simpa [reindex, RNFAwtl.reindex] using hw)
        (by simp [reindex, RNFAwtl.reindex, hend]) ⟨_, hq', rfl⟩

/-- Reindexing preserves the accepted language of an `nr-NFAwtl`. -/
theorem reindex_language (A : NRNFAwtl α Q) (e : Q ≃ Q') :
    (A.reindex e).language = A.language := by
  ext w
  simp only [mem_language_iff]
  constructor
  · rintro ⟨q₀', ⟨q₀, hq₀, rfl⟩, hsteps⟩
    exact ⟨q₀, hq₀, (steps_equiv_iff (NRConfig.equiv e) (step_reindex_iff A e)
      (.running [] q₀ w) .accept).mp hsteps⟩
  · rintro ⟨q₀, hq₀, hsteps⟩
    exact ⟨e q₀, ⟨q₀, hq₀, rfl⟩, (steps_equiv_iff (NRConfig.equiv e) (step_reindex_iff A e)
      (.running [] q₀ w) .accept).mpr hsteps⟩

/-- Reindexing preserves determinism of an `nr-NFAwtl`. -/
theorem reindex_isDeterministic {A : NRNFAwtl α Q} (hdet : A.IsDeterministic) (e : Q ≃ Q') :
    (A.reindex e).IsDeterministic :=
  A.toRNFAwtl.reindex_isDeterministic hdet e

end NRNFAwtl

/-- Class `L(nr-NFAwtl)` of languages over `α` accepted by finite `nr-NFAwtl`s. -/
def IsNRNFAwtlLang {α : Type u} (L : Language α) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (A : NRNFAwtl α Q), A.language = L

/-- Characterization of `IsNRNFAwtlLang`. -/
theorem isNRNFAwtlLang_iff {α : Type u} (L : Language α) :
    IsNRNFAwtlLang L ↔ ∃ (Q : Type) (_ : Fintype Q) (A : NRNFAwtl α Q), A.language = L := Iff.rfl

/-- Class `L(nr-DFAwtl)` of languages over `α` accepted by finite `nr-DFAwtl`s. -/
def IsNRDFAwtlLang {α : Type u} (L : Language α) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (A : NRNFAwtl α Q), A.IsDeterministic ∧ A.language = L

/-- Characterization of `IsNRDFAwtlLang`. -/
theorem isNRDFAwtlLang_iff {α : Type u} (L : Language α) :
    IsNRDFAwtlLang L ↔
      ∃ (Q : Type) (_ : Fintype Q) (A : NRNFAwtl α Q), A.IsDeterministic ∧ A.language = L := Iff.rfl

/-- Construct `IsNRNFAwtlLang` from a finite state type in any universe. -/
theorem isNRNFAwtlLang_of_finite {α : Type u} {Q : Type v} [Finite Q]
    (A : NRNFAwtl α Q) : IsNRNFAwtlLang A.language := by
  classical
  have : Fintype Q := Fintype.ofFinite Q
  exact ⟨Fin (Fintype.card Q), inferInstance, A.reindex (Fintype.equivFin Q),
    A.reindex_language _⟩

/-- Construct `IsNRDFAwtlLang` from a deterministic `nr-NFAwtl` on a finite state type in any
universe. -/
theorem isNRDFAwtlLang_of_finite {α : Type u} {Q : Type v} [Finite Q]
    (A : NRNFAwtl α Q) (hdet : A.IsDeterministic) : IsNRDFAwtlLang A.language := by
  classical
  have : Fintype Q := Fintype.ofFinite Q
  exact ⟨Fin (Fintype.card Q), inferInstance, A.reindex (Fintype.equivFin Q),
    A.reindex_isDeterministic hdet _, A.reindex_language _⟩

/-! ### Definition 8 (`DefNROWJFA`): NROWJFA and ROWJFA -/

/-- A nondeterministic right one-way jumping finite automaton (`NROWJFA`, Definition
`DefNROWJFA`). -/
@[ext]
structure NROWJFA (α : Type u) (Q : Type v) : Type (max u v) where
  /-- Set of initial states `I ⊆ Q`. -/
  start : Set Q
  /-- Set of final states `F ⊆ Q`. -/
  accept : Set Q
  /-- Transition relation `δ : Q × α → P(Q)`. -/
  step : Q → α → Set Q

namespace NROWJFA

variable {α : Type u} {Q : Type v} {Q' : Type w}

/-- The set `Σ_q = {a ∈ α | δ(q, a) ≠ ∅}` of letters readable in state `q`. -/
def readable (J : NROWJFA α Q) (q : Q) : Set α :=
  {a | (J.step q a).Nonempty}

/-- Characterization of `J.readable q`. -/
theorem mem_readable_iff (J : NROWJFA α Q) (q : Q) (a : α) :
    a ∈ J.readable q ↔ (J.step q a).Nonempty := Iff.rfl

/-- Determinism (`ROWJFA`, Definition `DefNROWJFA`). -/
structure IsDeterministic (J : NROWJFA α Q) : Prop where
  /-- Unique initial state (`|I| = 1`). -/
  start_singleton : ∃ q₀, J.start = {q₀}
  /-- At most one successor per state-letter pair (`|δ(q, a)| ≤ 1`). -/
  step_subsingleton : ∀ q a, (J.step q a).Subsingleton

/-- Characterization of `NROWJFA.IsDeterministic`. -/
theorem isDeterministic_iff (J : NROWJFA α Q) :
    J.IsDeterministic ↔ (∃ q₀, J.start = {q₀}) ∧ ∀ q a, (J.step q a).Subsingleton :=
  ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

/-- Single-step right one-way jumping relation `↻_J` on `Q × List α` (Definition
`DefNROWJFA`). -/
inductive Step (J : NROWJFA α Q) : (Q × List α) → (Q × List α) → Prop where
  /-- Skip `x ∈ (α \ Σ_q)*`, read and delete `a`, and cyclically shift `x` to the end. -/
  | jump {q q' : Q} {w x y : List α} {a : α} (hw : w = x ++ a :: y)
      (hx : ∀ c ∈ x, c ∉ J.readable q) (hq' : q' ∈ J.step q a) :
      Step J (q, w) (q', y ++ x)

/-- Multi-step right one-way jumping computation relation `↻_J^*`. -/
abbrev Steps (J : NROWJFA α Q) : (Q × List α) → (Q × List α) → Prop :=
  Relation.ReflTransGen J.Step

/-- Language `L(J)` accepted by an `NROWJFA` (Definition `DefNROWJFA`). -/
def language (J : NROWJFA α Q) : Language α :=
  {w | ∃ q₀ ∈ J.start, ∃ qf ∈ J.accept, J.Steps (q₀, w) (qf, [])}

/-- Membership in `J.language`. -/
theorem mem_language_iff (J : NROWJFA α Q) (w : List α) :
    w ∈ J.language ↔ ∃ q₀ ∈ J.start, ∃ qf ∈ J.accept, J.Steps (q₀, w) (qf, []) := Iff.rfl

/-- Every step of an `NROWJFA` strictly decreases the word length by `1`. -/
theorem Step.length_eq {J : NROWJFA α Q} {c₁ c₂ : Q × List α} (h : J.Step c₁ c₂) :
    c₁.2.length = c₂.2.length + 1 := by
  cases h with
  | jump hw _ _ =>
    rw [hw]
    simp only [List.length_append, List.length_cons]
    omega

/-- Reindex the state set of an `NROWJFA` along an equivalence `e : Q ≃ Q'`. -/
def reindex (J : NROWJFA α Q) (e : Q ≃ Q') : NROWJFA α Q' where
  start := e '' J.start
  accept := e '' J.accept
  step q' a := e '' J.step (e.symm q') a

/-- Reindexing preserves the accepted language of an `NROWJFA`. -/
theorem reindex_language (J : NROWJFA α Q) (e : Q ≃ Q') :
    (J.reindex e).language = J.language := by
  have hread : ∀ q a, a ∈ (J.reindex e).readable (e q) ↔ a ∈ J.readable q := by
    intro q a
    simp [readable, reindex]
  have hstep : ∀ c₁ c₂ : Q × List α,
      (J.reindex e).Step (Equiv.prodCongr e (Equiv.refl (List α)) c₁)
        (Equiv.prodCongr e (Equiv.refl (List α)) c₂) ↔ J.Step c₁ c₂ := by
    rintro ⟨q₁, w₁⟩ ⟨q₂, w₂⟩
    simp only [Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map_apply]
    constructor
    · intro h
      cases h with
      | jump hw hx hq' =>
        simp only [reindex, Equiv.symm_apply_apply, Set.mem_image] at hq'
        obtain ⟨p, hp, hpe⟩ := hq'
        cases e.injective hpe
        exact .jump hw (fun c hc => (hread q₁ c).not.mp (hx c hc)) hp
    · intro h
      cases h with
      | jump hw hx hq' =>
        exact .jump hw (fun c hc => (hread q₁ c).not.mpr (hx c hc))
          ⟨q₂, by simpa [reindex] using hq', rfl⟩
  ext w
  simp only [mem_language_iff]
  constructor
  · rintro ⟨q₀', ⟨q₀, hq₀, rfl⟩, qf', ⟨qf, hqf, rfl⟩, hsteps⟩
    exact ⟨q₀, hq₀, qf, hqf,
      (steps_equiv_iff (Equiv.prodCongr e (Equiv.refl (List α))) hstep (q₀, w) (qf, [])).mp
        hsteps⟩
  · rintro ⟨q₀, hq₀, qf, hqf, hsteps⟩
    exact ⟨e q₀, ⟨q₀, hq₀, rfl⟩, e qf, ⟨qf, hqf, rfl⟩,
      (steps_equiv_iff (Equiv.prodCongr e (Equiv.refl (List α))) hstep (q₀, w) (qf, [])).mpr
        hsteps⟩

/-- Reindexing preserves determinism of an `NROWJFA`. -/
theorem reindex_isDeterministic {J : NROWJFA α Q} (hdet : J.IsDeterministic) (e : Q ≃ Q') :
    (J.reindex e).IsDeterministic := by
  refine ⟨?_, ?_⟩
  · obtain ⟨q₀, hq₀⟩ := hdet.1
    exact ⟨e q₀, by simp [reindex, hq₀]⟩
  · intro q' a x hx y hy
    obtain ⟨p₁, hp₁, rfl⟩ := hx
    obtain ⟨p₂, hp₂, rfl⟩ := hy
    rw [hdet.2 _ _ hp₁ hp₂]

end NROWJFA

/-- Class `L(NROWJFA)` of languages over `α` accepted by finite `NROWJFA`s. -/
def IsNROWJFALang {α : Type u} (L : Language α) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (J : NROWJFA α Q), J.language = L

/-- Characterization of `IsNROWJFALang`. -/
theorem isNROWJFALang_iff {α : Type u} (L : Language α) :
    IsNROWJFALang L ↔ ∃ (Q : Type) (_ : Fintype Q) (J : NROWJFA α Q), J.language = L := Iff.rfl

/-- Class `L(ROWJFA)` of languages over `α` accepted by finite `ROWJFA`s. -/
def IsROWJFALang {α : Type u} (L : Language α) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (J : NROWJFA α Q), J.IsDeterministic ∧ J.language = L

/-- Characterization of `IsROWJFALang`. -/
theorem isROWJFALang_iff {α : Type u} (L : Language α) :
    IsROWJFALang L ↔
      ∃ (Q : Type) (_ : Fintype Q) (J : NROWJFA α Q), J.IsDeterministic ∧ J.language = L := Iff.rfl

/-- Construct `IsNROWJFALang` from a finite state type in any universe. -/
theorem isNROWJFALang_of_finite {α : Type u} {Q : Type v} [Finite Q]
    (J : NROWJFA α Q) : IsNROWJFALang J.language := by
  classical
  have : Fintype Q := Fintype.ofFinite Q
  exact ⟨Fin (Fintype.card Q), inferInstance, J.reindex (Fintype.equivFin Q),
    J.reindex_language _⟩

/-- Construct `IsROWJFALang` from a deterministic `NROWJFA` on a finite state type in any
universe. -/
theorem isROWJFALang_of_finite {α : Type u} {Q : Type v} [Finite Q]
    (J : NROWJFA α Q) (hdet : J.IsDeterministic) : IsROWJFALang J.language := by
  classical
  have : Fintype Q := Fintype.ofFinite Q
  exact ⟨Fin (Fintype.card Q), inferInstance, J.reindex (Fintype.equivFin Q),
    J.reindex_isDeterministic hdet _, J.reindex_language _⟩

end Papers.arxiv_2409_06975

end
