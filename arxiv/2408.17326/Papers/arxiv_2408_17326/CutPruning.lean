module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Norouzifar, Marcus Dees, Wil van der
   Aalst, "Imposing Rules in Process Discovery: an Inductive Mining Approach", arXiv:2408.17326,
   https://arxiv.org/abs/2408.17326. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_17326.Rules

import Cslib.Computability.Languages.Language
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Common

/-!
# Soundness and Completeness of Candidate Cut Pruning (Tables 1 and 2)

Formalizes Section 5.2 (Candidate Cuts Pruning, Tables 1 and 2, lines 261–380) of
Ali Norouzifar, Marcus Dees, and Wil van der Aalst,
*Imposing Rules in Process Discovery: an Inductive Mining Approach* (`arXiv:2408.17326`).

## Main results

- Individual violation theorems matching every bullet point of Section 5.2 (for `at-most`,
  `existence`, `response`, `precedence`, `co-existence`, `not-co-existence`, `not-succession`,
  and `responded-existence`).
- Exact semantic-versus-table characterizations for all eight templates:
  - `Papers.arxiv_2408_17326.cutViolates_atMost_iff` (Table 1, row 1)
  - `Papers.arxiv_2408_17326.cutViolates_existence_iff` (Table 1, row 2)
  - `Papers.arxiv_2408_17326.cutViolates_response_iff` (Table 2, row 1)
  - `Papers.arxiv_2408_17326.cutViolates_precedence_iff` (Table 2, row 2)
  - `Papers.arxiv_2408_17326.cutViolates_coExistence_iff` (Table 2, row 3)
  - `Papers.arxiv_2408_17326.cutViolates_notCoExistence_iff` (Table 2, row 4)
  - `Papers.arxiv_2408_17326.cutViolates_notSuccession_iff` (Table 2, row 5)
  - `Papers.arxiv_2408_17326.cutViolates_respondedExistence_iff` (Table 2, row 6)
- `Papers.arxiv_2408_17326.cutViolates_iff_cutTableRejects`: master theorem proving exact
  equivalence between semantic constraint violation `c ⊭ r` (Definition 4) and the pruning
  tables (Tables 1 and 2) across all 112 cells.
- `Papers.arxiv_2408_17326.pruneCuts_eq_tablePruneCuts`: equivalence between semantic
  candidate cut pruning and computable table-driven pruning.
-/

public section

namespace Papers.arxiv_2408_17326

universe u

/-! ### Reusable Witness Helpers -/

private theorem not_mem_trace_of_treesOver {α : Type u} {s : Finset α} {M : ProcessTree α}
    (hM : M ∈ ProcessTree.treesOver (s : Set α)) {σ : List α} (hσ : σ ∈ M.language)
    {x : α} (hx : x ∉ s) : x ∉ σ := by
  intro hmem
  have hact : x ∈ M.activities := ProcessTree.mem_activities_of_mem_language hσ hmem
  rw [ProcessTree.mem_treesOver] at hM
  rw [hM, Finset.mem_coe] at hact
  exact hx hact

private theorem exists_trace_of_treesOver {α : Type u} {s : Finset α} {M : ProcessTree α}
    (hM : M ∈ ProcessTree.treesOver (s : Set α)) {x : α} (hx : x ∈ s) :
    ∃ σ ∈ M.language, x ∈ σ := by
  rw [ProcessTree.mem_treesOver] at hM
  apply ProcessTree.exists_trace_mem_of_mem_activities
  rw [hM, Finset.mem_coe]
  exact hx

private theorem not_cutViolates_of_witness {α : Type u} {c : BinaryCut α} {r : DeclareRule α}
    {M₁ M₂ : ProcessTree α}
    (hM₁ : M₁ ∈ ProcessTree.treesOver (c.left : Set α))
    (hM₂ : M₂ ∈ ProcessTree.treesOver (c.right : Set α))
    (hsat : ∀ σ ∈ (ProcessTree.binary c.op M₁ M₂).language, r.Satisfies σ) :
    ¬ CutViolates c r := by
  intro hviol
  rw [cutViolates_iff] at hviol
  rcases hviol (ProcessTree.binary c.op M₁ M₂)
    (BinaryCut.mem_treesOfCut.mpr ⟨M₁, hM₁, M₂, hM₂, rfl⟩) with ⟨σ, hσ, hns⟩
  exact hns (hsat σ hσ)

private theorem cutViolates_of_op {α : Type u} {c : BinaryCut α} {op : Operator}
    {r : DeclareRule α} (hop : c.op = op)
    (h : ∀ (M₁ M₂ : ProcessTree α),
      M₁ ∈ ProcessTree.treesOver (c.left : Set α) →
      M₂ ∈ ProcessTree.treesOver (c.right : Set α) →
      ∃ σ ∈ (ProcessTree.binary op M₁ M₂).language, ¬ r.Satisfies σ) :
    CutViolates c r := by
  rw [cutViolates_iff]
  intro M hM
  rw [BinaryCut.mem_treesOfCut] at hM
  rcases hM with ⟨M₁, hM₁, M₂, hM₂, rfl⟩
  rw [hop]
  exact h M₁ M₂ hM₁ hM₂

/-! ### 1. `at-most(a)` (Section 5.2, lines 266–270 & Table 1, row 1) -/

/-- Section 5.2, `at-most(a)`: `(↺, Σ₁, Σ₂) ⊭ at-most(a)` whenever `a ∈ Σ₁` or `a ∈ Σ₂`. -/
theorem cutViolates_atMost_of_loop {α : Type u} {c : BinaryCut α} {a : α}
    (hop : c.op = .loop) (ha : a ∈ c.alphabet) :
    CutViolates c (.atMost a) := by
  refine cutViolates_of_op hop fun M₁ M₂ hM₁ hM₂ => ?_
  rw [BinaryCut.mem_alphabet_iff] at ha
  rcases ha with ha₁ | ha₂
  · rcases exists_trace_of_treesOver hM₁ ha₁ with ⟨σ₁, hσ₁, haσ₁⟩
    rcases M₂.exists_mem_language with ⟨σ₂, hσ₂⟩
    refine ⟨(σ₁ ++ σ₂) ++ σ₁, ProcessTree.mem_language_binary_loop_one hσ₁ hσ₂ hσ₁, ?_⟩
    exact DeclareRule.not_satisfies_atMost_append (List.mem_append_left σ₂ haσ₁) haσ₁
  · rcases M₁.exists_mem_language with ⟨σ₁, hσ₁⟩
    rcases exists_trace_of_treesOver hM₂ ha₂ with ⟨σ₂, hσ₂, haσ₂⟩
    refine ⟨σ₁ ++ σ₂ ++ σ₁ ++ σ₂ ++ σ₁,
      ProcessTree.mem_language_binary_loop_two hσ₁ hσ₂ hσ₁ hσ₂ hσ₁, ?_⟩
    have heq : σ₁ ++ σ₂ ++ σ₁ ++ σ₂ ++ σ₁ = (σ₁ ++ σ₂) ++ (σ₁ ++ σ₂ ++ σ₁) := by
      simp [List.append_assoc]
    rw [heq]
    exact DeclareRule.not_satisfies_atMost_append (List.mem_append_right σ₁ haσ₂)
      (List.mem_append_left σ₁ (List.mem_append_right σ₁ haσ₂))

/-- Exact characterization of `at-most(a)` (Table 1, row 1). -/
theorem cutViolates_atMost_iff {α : Type u} {c : BinaryCut α} {a : α}
    (ha : a ∈ c.alphabet) :
    CutViolates c (.atMost a) ↔ c.op = .loop := by
  constructor
  · intro hviol
    by_contra hne
    obtain ⟨M₁, hM₁, hlen₁⟩ := ProcessTree.exists_xor_tree_over c.left
    obtain ⟨M₂, hM₂, hlen₂⟩ := ProcessTree.exists_xor_tree_over c.right
    apply not_cutViolates_of_witness hM₁ hM₂ _ hviol
    rw [BinaryCut.mem_alphabet_iff] at ha
    cases hop : c.op with
    | loop => exact absurd hop hne
    | seq =>
      intro σ hσ
      rw [ProcessTree.language_binary_seq, Language.mem_mul] at hσ
      rcases hσ with ⟨u, hu, v, hv, rfl⟩
      rcases ha with ha₁ | ha₂
      · exact DeclareRule.satisfies_atMost_of_interleaving_absent (isInterleaving_append u v)
          (DeclareRule.satisfies_atMost_of_length_le_one (hlen₁ u hu) a)
          (not_mem_trace_of_treesOver hM₂ hv (c.not_mem_right_of_mem_left ha₁))
      · exact DeclareRule.satisfies_atMost_of_interleaving_absent (isInterleaving_append_right v u)
          (DeclareRule.satisfies_atMost_of_length_le_one (hlen₂ v hv) a)
          (not_mem_trace_of_treesOver hM₁ hu (c.not_mem_left_of_mem_right ha₂))
    | xor =>
      intro σ hσ
      rw [ProcessTree.language_binary_xor, Language.mem_add] at hσ
      rcases hσ with hu | hv
      · exact DeclareRule.satisfies_atMost_of_length_le_one (hlen₁ σ hu) a
      · exact DeclareRule.satisfies_atMost_of_length_le_one (hlen₂ σ hv) a
    | par =>
      intro σ hσ
      rw [ProcessTree.language_binary_par, mem_shuffleLang] at hσ
      rcases hσ with ⟨u, hu, v, hv, hint⟩
      rcases ha with ha₁ | ha₂
      · exact DeclareRule.satisfies_atMost_of_interleaving_absent hint
          (DeclareRule.satisfies_atMost_of_length_le_one (hlen₁ u hu) a)
          (not_mem_trace_of_treesOver hM₂ hv (c.not_mem_right_of_mem_left ha₁))
      · exact DeclareRule.satisfies_atMost_of_interleaving_absent hint.symm
          (DeclareRule.satisfies_atMost_of_length_le_one (hlen₂ v hv) a)
          (not_mem_trace_of_treesOver hM₁ hu (c.not_mem_left_of_mem_right ha₂))
  · intro hop
    exact cutViolates_atMost_of_loop hop ha

/-! ### 2. `existence(a)` (Section 5.2, lines 317–322 & Table 1, row 2) -/

/-- Section 5.2, `existence(a)` bullet 1: `(×, Σ₁, Σ₂) ⊭ existence(a)` if `a ∈ Σ₁` or `a ∈ Σ₂`. -/
theorem cutViolates_existence_of_xor {α : Type u} {c : BinaryCut α} {a : α}
    (hop : c.op = .xor) (ha : a ∈ c.alphabet) :
    CutViolates c (.existence a) := by
  refine cutViolates_of_op hop fun M₁ M₂ hM₁ hM₂ => ?_
  rw [BinaryCut.mem_alphabet_iff] at ha
  rcases ha with ha₁ | ha₂
  · rcases M₂.exists_mem_language with ⟨σ₂, hσ₂⟩
    exact ⟨σ₂, ProcessTree.mem_language_binary_xor_right hσ₂, by
      rw [DeclareRule.satisfies_existence_iff]
      exact not_mem_trace_of_treesOver hM₂ hσ₂ (c.not_mem_right_of_mem_left ha₁)⟩
  · rcases M₁.exists_mem_language with ⟨σ₁, hσ₁⟩
    exact ⟨σ₁, ProcessTree.mem_language_binary_xor_left hσ₁, by
      rw [DeclareRule.satisfies_existence_iff]
      exact not_mem_trace_of_treesOver hM₁ hσ₁ (c.not_mem_left_of_mem_right ha₂)⟩

/-- Section 5.2, `existence(a)` bullet 2: `(↺, Σ₁, Σ₂) ⊭ existence(a)` if `a ∈ Σ₂`. -/
theorem cutViolates_existence_of_loop_right {α : Type u} {c : BinaryCut α} {a : α}
    (hop : c.op = .loop) (ha : a ∈ c.right) :
    CutViolates c (.existence a) := by
  rw [cutViolates_iff]
  intro M hM
  rw [BinaryCut.mem_treesOfCut] at hM
  rcases hM with ⟨M₁, hM₁, M₂, _, rfl⟩
  rw [hop]
  rcases M₁.exists_mem_language with ⟨σ₁, hσ₁⟩
  exact ⟨σ₁, ProcessTree.mem_language_binary_loop_zero hσ₁, by
    rw [DeclareRule.satisfies_existence_iff]
    exact not_mem_trace_of_treesOver hM₁ hσ₁ (c.not_mem_left_of_mem_right ha)⟩

/-- Exact characterization of `existence(a)` (Table 1, row 2). -/
theorem cutViolates_existence_iff {α : Type u} {c : BinaryCut α} {a : α}
    (ha : a ∈ c.alphabet) :
    CutViolates c (.existence a) ↔ c.op = .xor ∨ (c.op = .loop ∧ a ∈ c.right) := by
  constructor
  · intro hviol
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hne_xor, hnot_loop⟩
    obtain ⟨l₁, _, hmem₁, hM₁, hlang₁⟩ := ProcessTree.exists_seq_tree_over c.left
    obtain ⟨l₂, _, hmem₂, hM₂, hlang₂⟩ := ProcessTree.exists_seq_tree_over c.right
    apply not_cutViolates_of_witness hM₁ hM₂ _ hviol
    rw [BinaryCut.mem_alphabet_iff] at ha
    cases hop : c.op with
    | xor => exact absurd hop hne_xor
    | seq =>
      intro σ hσ
      rw [DeclareRule.satisfies_existence_iff]
      rw [ProcessTree.language_binary_seq, hlang₁, hlang₂, Language.mem_mul] at hσ
      rcases hσ with ⟨u, hu, v, hv, rfl⟩
      rw [Language.mem_singleton] at hu hv
      rw [hu, hv]
      rcases ha with ha₁ | ha₂
      · exact List.mem_append_left l₂ ((hmem₁ a).mpr ha₁)
      · exact List.mem_append_right l₁ ((hmem₂ a).mpr ha₂)
    | par =>
      intro σ hσ
      rw [DeclareRule.satisfies_existence_iff]
      rw [ProcessTree.language_binary_par, hlang₁, hlang₂, mem_shuffleLang] at hσ
      rcases hσ with ⟨_, hu, _, hv, hint⟩
      rw [Language.mem_singleton] at hu hv
      subst hu hv
      rw [hint.mem_iff]
      rcases ha with ha₁ | ha₂
      · exact Or.inl ((hmem₁ a).mpr ha₁)
      · exact Or.inr ((hmem₂ a).mpr ha₂)
    | loop =>
      have ha₁ : a ∈ c.left := ha.resolve_right (hnot_loop hop)
      intro σ hσ
      rw [DeclareRule.satisfies_existence_iff]
      rw [ProcessTree.language_binary_loop, hlang₁, Language.mem_mul] at hσ
      rcases hσ with ⟨_, hu, v, _, rfl⟩
      rw [Language.mem_singleton] at hu
      subst hu
      exact List.mem_append_left v ((hmem₁ a).mpr ha₁)
  · rintro (hxor | ⟨hloop, ha₂⟩)
    · exact cutViolates_existence_of_xor hxor ha
    · exact cutViolates_existence_of_loop_right hloop ha₂

/-! ### 3. `response(a, b)` (Section 5.2, lines 326–333 & Table 2, row 1) -/

/-- Section 5.2, `response(a, b)` bullet 1: `(×, Σ₁, Σ₂) ⊭ response(a, b)` when `a` and `b` lie
in opposite partitions. -/
theorem cutViolates_response_of_xor {α : Type u} {c : BinaryCut α} {a b : α}
    (hop : c.op = .xor)
    (hsplit : (a ∈ c.left ∧ b ∈ c.right) ∨ (a ∈ c.right ∧ b ∈ c.left)) :
    CutViolates c (.response a b) := by
  refine cutViolates_of_op hop fun M₁ M₂ hM₁ hM₂ => ?_
  rcases hsplit with ⟨ha₁, hb₂⟩ | ⟨ha₂, hb₁⟩
  · rcases exists_trace_of_treesOver hM₁ ha₁ with ⟨σ₁, hσ₁, haσ₁⟩
    have hbnot : b ∉ σ₁ := not_mem_trace_of_treesOver hM₁ hσ₁ (c.not_mem_left_of_mem_right hb₂)
    refine ⟨σ₁, ProcessTree.mem_language_binary_xor_left hσ₁, ?_⟩
    simpa using DeclareRule.not_satisfies_response_append_absent (u := []) haσ₁ hbnot
  · rcases exists_trace_of_treesOver hM₂ ha₂ with ⟨σ₂, hσ₂, haσ₂⟩
    have hbnot : b ∉ σ₂ := not_mem_trace_of_treesOver hM₂ hσ₂ (c.not_mem_right_of_mem_left hb₁)
    refine ⟨σ₂, ProcessTree.mem_language_binary_xor_right hσ₂, ?_⟩
    simpa using DeclareRule.not_satisfies_response_append_absent (u := []) haσ₂ hbnot

/-- Section 5.2, `response(a, b)` bullet 2: `(∧, Σ₁, Σ₂) ⊭ response(a, b)` when `a` and `b` lie
in opposite partitions. -/
theorem cutViolates_response_of_par {α : Type u} {c : BinaryCut α} {a b : α}
    (hop : c.op = .par)
    (hsplit : (a ∈ c.left ∧ b ∈ c.right) ∨ (a ∈ c.right ∧ b ∈ c.left)) :
    CutViolates c (.response a b) := by
  refine cutViolates_of_op hop fun M₁ M₂ hM₁ hM₂ => ?_
  rcases hsplit with ⟨ha₁, hb₂⟩ | ⟨ha₂, hb₁⟩
  · rcases exists_trace_of_treesOver hM₁ ha₁ with ⟨σ₁, hσ₁, haσ₁⟩
    rcases M₂.exists_mem_language with ⟨σ₂, hσ₂⟩
    have hbnot : b ∉ σ₁ := not_mem_trace_of_treesOver hM₁ hσ₁ (c.not_mem_left_of_mem_right hb₂)
    exact ⟨σ₂ ++ σ₁,
      ProcessTree.mem_language_binary_par hσ₁ hσ₂ (isInterleaving_append_right σ₁ σ₂),
      DeclareRule.not_satisfies_response_append_absent haσ₁ hbnot⟩
  · rcases M₁.exists_mem_language with ⟨σ₁, hσ₁⟩
    rcases exists_trace_of_treesOver hM₂ ha₂ with ⟨σ₂, hσ₂, haσ₂⟩
    have hbnot : b ∉ σ₂ := not_mem_trace_of_treesOver hM₂ hσ₂ (c.not_mem_right_of_mem_left hb₁)
    exact ⟨σ₁ ++ σ₂, ProcessTree.mem_language_binary_par hσ₁ hσ₂ (isInterleaving_append σ₁ σ₂),
      DeclareRule.not_satisfies_response_append_absent haσ₂ hbnot⟩

/-- Section 5.2, `response(a, b)` bullet 3: `(↺, Σ₁, Σ₂) ⊭ response(a, b)` if `a ∈ Σ₁` and
`b ∈ Σ₂`. -/
theorem cutViolates_response_of_loop {α : Type u} {c : BinaryCut α} {a b : α}
    (hop : c.op = .loop) (ha : a ∈ c.left) (hb : b ∈ c.right) :
    CutViolates c (.response a b) := by
  rw [cutViolates_iff]
  intro M hM
  rw [BinaryCut.mem_treesOfCut] at hM
  rcases hM with ⟨M₁, hM₁, M₂, _, rfl⟩
  rw [hop]
  rcases exists_trace_of_treesOver hM₁ ha with ⟨σ₁, hσ₁, haσ₁⟩
  have hbnot : b ∉ σ₁ := not_mem_trace_of_treesOver hM₁ hσ₁ (c.not_mem_left_of_mem_right hb)
  refine ⟨σ₁, ProcessTree.mem_language_binary_loop_zero hσ₁, ?_⟩
  simpa using DeclareRule.not_satisfies_response_append_absent (u := []) haσ₁ hbnot

/-- Section 5.2, `response(a, b)` bullet 4: `(→, Σ₁, Σ₂) ⊭ response(a, b)` if `b ∈ Σ₁` and
`a ∈ Σ₂`. -/
theorem cutViolates_response_of_seq {α : Type u} {c : BinaryCut α} {a b : α}
    (hop : c.op = .seq) (ha : a ∈ c.right) (hb : b ∈ c.left) :
    CutViolates c (.response a b) := by
  rw [cutViolates_iff]
  intro M hM
  rw [BinaryCut.mem_treesOfCut] at hM
  rcases hM with ⟨M₁, _, M₂, hM₂, rfl⟩
  rw [hop]
  rcases M₁.exists_mem_language with ⟨σ₁, hσ₁⟩
  rcases exists_trace_of_treesOver hM₂ ha with ⟨σ₂, hσ₂, haσ₂⟩
  have hbnot : b ∉ σ₂ := not_mem_trace_of_treesOver hM₂ hσ₂ (c.not_mem_right_of_mem_left hb)
  exact ⟨σ₁ ++ σ₂, ProcessTree.mem_language_binary_seq hσ₁ hσ₂,
    DeclareRule.not_satisfies_response_append_absent haσ₂ hbnot⟩

private theorem satisfies_binary_singleton_of_closure {α : Type u} {op : Operator}
    {M₁ M₂ : ProcessTree α} {l₁ l₂ : List α} {P : List α → Prop}
    (hlang₁ : M₁.language = {l₁}) (hlang₂ : M₂.language = {l₂})
    (hP₁ : P l₁) (hP₂ : P l₂)
    (happ : ∀ u v, P u → P v → P (u ++ v))
    (hflat : ∀ L : List (List α), (∀ y ∈ L, P y) → P L.flatten)
    (hint : ∀ w, IsInterleaving l₁ l₂ w → P w) :
    ∀ σ ∈ (ProcessTree.binary op M₁ M₂).language, P σ := by
  cases op with
  | seq =>
    intro σ hσ
    rw [ProcessTree.language_binary_seq, hlang₁, hlang₂, Language.mem_mul] at hσ
    rcases hσ with ⟨u, hu, v, hv, rfl⟩
    rw [Language.mem_singleton] at hu hv
    rw [hu, hv]
    exact happ l₁ l₂ hP₁ hP₂
  | xor =>
    intro σ hσ
    rw [ProcessTree.language_binary_xor, hlang₁, hlang₂, Language.mem_add] at hσ
    rcases hσ with hu | hv
    · rw [Language.mem_singleton] at hu; exact hu ▸ hP₁
    · rw [Language.mem_singleton] at hv; exact hv ▸ hP₂
  | par =>
    intro σ hσ
    rw [ProcessTree.language_binary_par, hlang₁, hlang₂, mem_shuffleLang] at hσ
    rcases hσ with ⟨_, hu, _, hv, h⟩
    rw [Language.mem_singleton] at hu hv
    subst hu hv
    exact hint σ h
  | loop =>
    intro σ hσ
    rw [ProcessTree.language_binary_loop, hlang₁, hlang₂, Language.mem_mul] at hσ
    rcases hσ with ⟨u, hu, v, hv, rfl⟩
    rw [Language.mem_singleton] at hu
    rw [hu]
    apply happ l₁ v hP₁
    rw [Language.mem_kstar] at hv
    rcases hv with ⟨L, rfl, hL⟩
    apply hflat
    intro y hy
    have hmul := hL y hy
    rw [Language.mem_mul] at hmul
    rcases hmul with ⟨u₂, h2, u₁, h1, rfl⟩
    rw [Language.mem_singleton] at h2 h1
    rw [h2, h1]
    exact happ l₂ l₁ hP₂ hP₁

private theorem not_cutViolates_response_same_side {α : Type u} {c : BinaryCut α} {a b : α}
    (hsame : (a ∈ c.left ∧ b ∈ c.left) ∨ (a ∈ c.right ∧ b ∈ c.right)) (hab : a ≠ b) :
    ¬ CutViolates c (.response a b) := by
  rcases hsame with ⟨ha₁, hb₁⟩ | ⟨ha₂, hb₂⟩
  · obtain ⟨l₁, hnd₁, _, hM₁, hlang₁, rest, rfl⟩ :=
      ProcessTree.exists_ordered_seq_tree_over c.left ha₁ hb₁ hab
    obtain ⟨l₂, _, _, hM₂, hlang₂⟩ := ProcessTree.exists_seq_tree_over c.right
    have ha₂ : a ∉ l₂ := not_mem_trace_of_treesOver hM₂
      (by rw [hlang₂]; exact (Language.mem_singleton _ _).mpr rfl)
      (c.not_mem_right_of_mem_left ha₁)
    have hsat₁ := DeclareRule.satisfies_response_of_ordered_list hnd₁
    exact not_cutViolates_of_witness hM₁ hM₂
      (satisfies_binary_singleton_of_closure hlang₁ hlang₂ hsat₁
        (DeclareRule.satisfies_response_of_absent_a ha₂)
        (fun _ _ => DeclareRule.satisfies_response_append)
        (fun _ => DeclareRule.satisfies_response_flatten)
        (fun _ h => DeclareRule.satisfies_response_of_interleaving_left h hsat₁ ha₂))
  · obtain ⟨l₁, _, _, hM₁, hlang₁⟩ := ProcessTree.exists_seq_tree_over c.left
    obtain ⟨l₂, hnd₂, _, hM₂, hlang₂, rest, rfl⟩ :=
      ProcessTree.exists_ordered_seq_tree_over c.right ha₂ hb₂ hab
    have ha₁ : a ∉ l₁ := not_mem_trace_of_treesOver hM₁
      (by rw [hlang₁]; exact (Language.mem_singleton _ _).mpr rfl)
      (c.not_mem_left_of_mem_right ha₂)
    have hsat₂ := DeclareRule.satisfies_response_of_ordered_list hnd₂
    exact not_cutViolates_of_witness hM₁ hM₂
      (satisfies_binary_singleton_of_closure hlang₁ hlang₂
        (DeclareRule.satisfies_response_of_absent_a ha₁) hsat₂
        (fun _ _ => DeclareRule.satisfies_response_append)
        (fun _ => DeclareRule.satisfies_response_flatten)
        (fun _ h => DeclareRule.satisfies_response_of_interleaving_left h.symm hsat₂ ha₁))

/-- Exact characterization of `response(a, b)` (Table 2, row 1). -/
theorem cutViolates_response_iff {α : Type u} {c : BinaryCut α} {a b : α}
    (ha : a ∈ c.alphabet) (hb : b ∈ c.alphabet) (hab : a ≠ b) :
    CutViolates c (.response a b) ↔ CutTableRejects c (.response a b) := by
  rw [cutTableRejects_response_iff]
  constructor
  · intro hviol
    by_contra hnot
    rw [BinaryCut.mem_alphabet_iff] at ha hb
    rcases ha with ha₁ | ha₂ <;> rcases hb with hb₁ | hb₂
    · exact not_cutViolates_response_same_side (Or.inl ⟨ha₁, hb₁⟩) hab hviol
    · cases hop : c.op with
      | seq =>
        obtain ⟨l₁, _, _, hM₁, hlang₁⟩ := ProcessTree.exists_seq_tree_over c.left
        obtain ⟨l₂, _, hmem₂, hM₂, hlang₂⟩ := ProcessTree.exists_seq_tree_over c.right
        apply not_cutViolates_of_witness hM₁ hM₂ _ hviol
        rw [hop]
        intro σ hσ
        rw [ProcessTree.language_binary_seq, hlang₁, hlang₂, Language.mem_mul] at hσ
        rcases hσ with ⟨_, hu, _, hv, rfl⟩
        rw [Language.mem_singleton] at hu hv
        subst hu hv
        exact DeclareRule.satisfies_response_append_of_mem_right ((hmem₂ b).mpr hb₂)
          (not_mem_trace_of_treesOver hM₂
            (by rw [hlang₂]; exact (Language.mem_singleton _ _).mpr rfl)
            (c.not_mem_right_of_mem_left ha₁))
      | xor => exact hnot (Or.inr (Or.inl ⟨hop, Or.inl ⟨ha₁, hb₂⟩⟩))
      | par => exact hnot (Or.inr (Or.inr (Or.inl ⟨hop, Or.inl ⟨ha₁, hb₂⟩⟩)))
      | loop => exact hnot (Or.inr (Or.inr (Or.inr ⟨hop, ha₁, hb₂⟩)))
    · cases hop : c.op with
      | seq => exact hnot (Or.inl ⟨hop, ha₂, hb₁⟩)
      | xor => exact hnot (Or.inr (Or.inl ⟨hop, Or.inr ⟨ha₂, hb₁⟩⟩))
      | par => exact hnot (Or.inr (Or.inr (Or.inl ⟨hop, Or.inr ⟨ha₂, hb₁⟩⟩)))
      | loop =>
        obtain ⟨l₁, _, hmem₁, hM₁, hlang₁⟩ := ProcessTree.exists_seq_tree_over c.left
        obtain ⟨l₂, _, _, hM₂, hlang₂⟩ := ProcessTree.exists_seq_tree_over c.right
        have ha₁ : a ∉ l₁ := not_mem_trace_of_treesOver hM₁
          (by rw [hlang₁]; exact (Language.mem_singleton _ _).mpr rfl)
          (c.not_mem_left_of_mem_right ha₂)
        apply not_cutViolates_of_witness hM₁ hM₂ _ hviol
        rw [hop]
        intro σ hσ
        rw [ProcessTree.language_binary_loop, hlang₁, hlang₂, Language.mem_mul] at hσ
        rcases hσ with ⟨_, hu, v, hv, rfl⟩
        rw [Language.mem_singleton] at hu
        subst hu
        apply DeclareRule.satisfies_response_append (DeclareRule.satisfies_response_of_absent_a ha₁)
        rw [Language.mem_kstar] at hv
        rcases hv with ⟨L, rfl, hL⟩
        apply DeclareRule.satisfies_response_flatten
        intro y hy
        have hmul := hL y hy
        rw [Language.mem_mul] at hmul
        rcases hmul with ⟨_, h2, _, h1, rfl⟩
        rw [Language.mem_singleton] at h2 h1
        subst h2 h1
        exact DeclareRule.satisfies_response_append_of_mem_right ((hmem₁ b).mpr hb₁) ha₁
    · exact not_cutViolates_response_same_side (Or.inr ⟨ha₂, hb₂⟩) hab hviol
  · rintro (⟨hseq, ha₂, hb₁⟩ | ⟨hxor, hsp⟩ | ⟨hpar, hsp⟩ | ⟨hloop, ha₁, hb₂⟩)
    · exact cutViolates_response_of_seq hseq ha₂ hb₁
    · exact cutViolates_response_of_xor hxor hsp
    · exact cutViolates_response_of_par hpar hsp
    · exact cutViolates_response_of_loop hloop ha₁ hb₂

/-! ### 4. `precedence(a, b)` (Section 5.2, lines 336–343 & Table 2, row 2) -/

/-- Section 5.2, `precedence(a, b)` bullet 1: `(×, Σ₁, Σ₂) ⊭ precedence(a, b)` when `a` and `b`
lie in opposite partitions. -/
theorem cutViolates_precedence_of_xor {α : Type u} {c : BinaryCut α} {a b : α}
    (hop : c.op = .xor)
    (hsplit : (a ∈ c.left ∧ b ∈ c.right) ∨ (a ∈ c.right ∧ b ∈ c.left)) :
    CutViolates c (.precedence a b) := by
  refine cutViolates_of_op hop fun M₁ M₂ hM₁ hM₂ => ?_
  rcases hsplit with ⟨ha₁, hb₂⟩ | ⟨ha₂, hb₁⟩
  · rcases exists_trace_of_treesOver hM₂ hb₂ with ⟨σ₂, hσ₂, hbσ₂⟩
    have hanot : a ∉ σ₂ := not_mem_trace_of_treesOver hM₂ hσ₂ (c.not_mem_right_of_mem_left ha₁)
    refine ⟨σ₂, ProcessTree.mem_language_binary_xor_right hσ₂, ?_⟩
    simpa using DeclareRule.not_satisfies_precedence_append_absent (v := []) hbσ₂ hanot
  · rcases exists_trace_of_treesOver hM₁ hb₁ with ⟨σ₁, hσ₁, hbσ₁⟩
    have hanot : a ∉ σ₁ := not_mem_trace_of_treesOver hM₁ hσ₁ (c.not_mem_left_of_mem_right ha₂)
    refine ⟨σ₁, ProcessTree.mem_language_binary_xor_left hσ₁, ?_⟩
    simpa using DeclareRule.not_satisfies_precedence_append_absent (v := []) hbσ₁ hanot

/-- Section 5.2, `precedence(a, b)` bullet 2: `(∧, Σ₁, Σ₂) ⊭ precedence(a, b)` when `a` and `b`
lie in opposite partitions. -/
theorem cutViolates_precedence_of_par {α : Type u} {c : BinaryCut α} {a b : α}
    (hop : c.op = .par)
    (hsplit : (a ∈ c.left ∧ b ∈ c.right) ∨ (a ∈ c.right ∧ b ∈ c.left)) :
    CutViolates c (.precedence a b) := by
  refine cutViolates_of_op hop fun M₁ M₂ hM₁ hM₂ => ?_
  rcases hsplit with ⟨ha₁, hb₂⟩ | ⟨ha₂, hb₁⟩
  · rcases M₁.exists_mem_language with ⟨σ₁, hσ₁⟩
    rcases exists_trace_of_treesOver hM₂ hb₂ with ⟨σ₂, hσ₂, hbσ₂⟩
    have hanot : a ∉ σ₂ := not_mem_trace_of_treesOver hM₂ hσ₂ (c.not_mem_right_of_mem_left ha₁)
    exact ⟨σ₂ ++ σ₁,
      ProcessTree.mem_language_binary_par hσ₁ hσ₂ (isInterleaving_append_right σ₁ σ₂),
      DeclareRule.not_satisfies_precedence_append_absent hbσ₂ hanot⟩
  · rcases exists_trace_of_treesOver hM₁ hb₁ with ⟨σ₁, hσ₁, hbσ₁⟩
    rcases M₂.exists_mem_language with ⟨σ₂, hσ₂⟩
    have hanot : a ∉ σ₁ := not_mem_trace_of_treesOver hM₁ hσ₁ (c.not_mem_left_of_mem_right ha₂)
    exact ⟨σ₁ ++ σ₂, ProcessTree.mem_language_binary_par hσ₁ hσ₂ (isInterleaving_append σ₁ σ₂),
      DeclareRule.not_satisfies_precedence_append_absent hbσ₁ hanot⟩

/-- Section 5.2, `precedence(a, b)` bullet 3: `(↺, Σ₁, Σ₂) ⊭ precedence(a, b)` if `b ∈ Σ₁` and
`a ∈ Σ₂`. -/
theorem cutViolates_precedence_of_loop {α : Type u} {c : BinaryCut α} {a b : α}
    (hop : c.op = .loop) (ha : a ∈ c.right) (hb : b ∈ c.left) :
    CutViolates c (.precedence a b) := by
  rw [cutViolates_iff]
  intro M hM
  rw [BinaryCut.mem_treesOfCut] at hM
  rcases hM with ⟨M₁, hM₁, _, _, rfl⟩
  rw [hop]
  rcases exists_trace_of_treesOver hM₁ hb with ⟨σ₁, hσ₁, hbσ₁⟩
  have hanot : a ∉ σ₁ := not_mem_trace_of_treesOver hM₁ hσ₁ (c.not_mem_left_of_mem_right ha)
  refine ⟨σ₁, ProcessTree.mem_language_binary_loop_zero hσ₁, ?_⟩
  simpa using DeclareRule.not_satisfies_precedence_append_absent (v := []) hbσ₁ hanot

/-- Section 5.2, `precedence(a, b)` bullet 4: `(→, Σ₁, Σ₂) ⊭ precedence(a, b)` if `b ∈ Σ₁` and
`a ∈ Σ₂`. -/
theorem cutViolates_precedence_of_seq {α : Type u} {c : BinaryCut α} {a b : α}
    (hop : c.op = .seq) (ha : a ∈ c.right) (hb : b ∈ c.left) :
    CutViolates c (.precedence a b) := by
  rw [cutViolates_iff]
  intro M hM
  rw [BinaryCut.mem_treesOfCut] at hM
  rcases hM with ⟨M₁, hM₁, M₂, _, rfl⟩
  rw [hop]
  rcases exists_trace_of_treesOver hM₁ hb with ⟨σ₁, hσ₁, hbσ₁⟩
  rcases M₂.exists_mem_language with ⟨σ₂, hσ₂⟩
  have hanot : a ∉ σ₁ := not_mem_trace_of_treesOver hM₁ hσ₁ (c.not_mem_left_of_mem_right ha)
  exact ⟨σ₁ ++ σ₂, ProcessTree.mem_language_binary_seq hσ₁ hσ₂,
    DeclareRule.not_satisfies_precedence_append_absent hbσ₁ hanot⟩

private theorem not_cutViolates_precedence_same_side {α : Type u} {c : BinaryCut α} {a b : α}
    (hsame : (a ∈ c.left ∧ b ∈ c.left) ∨ (a ∈ c.right ∧ b ∈ c.right)) (hab : a ≠ b) :
    ¬ CutViolates c (.precedence a b) := by
  rcases hsame with ⟨ha₁, hb₁⟩ | ⟨ha₂, hb₂⟩
  · obtain ⟨l₁, hnd₁, _, hM₁, hlang₁, rest, rfl⟩ :=
      ProcessTree.exists_ordered_seq_tree_over c.left ha₁ hb₁ hab
    obtain ⟨l₂, _, _, hM₂, hlang₂⟩ := ProcessTree.exists_seq_tree_over c.right
    have hb₂ : b ∉ l₂ := not_mem_trace_of_treesOver hM₂
      (by rw [hlang₂]; exact (Language.mem_singleton _ _).mpr rfl)
      (c.not_mem_right_of_mem_left hb₁)
    have hsat₁ := DeclareRule.satisfies_precedence_of_ordered_list hnd₁
    exact not_cutViolates_of_witness hM₁ hM₂
      (satisfies_binary_singleton_of_closure hlang₁ hlang₂ hsat₁
        (DeclareRule.satisfies_precedence_of_absent_b hb₂)
        (fun _ _ => DeclareRule.satisfies_precedence_append)
        (fun _ => DeclareRule.satisfies_precedence_flatten)
        (fun _ h => DeclareRule.satisfies_precedence_of_interleaving_left h hsat₁ hb₂))
  · obtain ⟨l₁, _, _, hM₁, hlang₁⟩ := ProcessTree.exists_seq_tree_over c.left
    obtain ⟨l₂, hnd₂, _, hM₂, hlang₂, rest, rfl⟩ :=
      ProcessTree.exists_ordered_seq_tree_over c.right ha₂ hb₂ hab
    have hb₁ : b ∉ l₁ := not_mem_trace_of_treesOver hM₁
      (by rw [hlang₁]; exact (Language.mem_singleton _ _).mpr rfl)
      (c.not_mem_left_of_mem_right hb₂)
    have hsat₂ := DeclareRule.satisfies_precedence_of_ordered_list hnd₂
    exact not_cutViolates_of_witness hM₁ hM₂
      (satisfies_binary_singleton_of_closure hlang₁ hlang₂
        (DeclareRule.satisfies_precedence_of_absent_b hb₁) hsat₂
        (fun _ _ => DeclareRule.satisfies_precedence_append)
        (fun _ => DeclareRule.satisfies_precedence_flatten)
        (fun _ h => DeclareRule.satisfies_precedence_of_interleaving_left h.symm hsat₂ hb₁))

/-- Exact characterization of `precedence(a, b)` (Table 2, row 2). -/
theorem cutViolates_precedence_iff {α : Type u} {c : BinaryCut α} {a b : α}
    (ha : a ∈ c.alphabet) (hb : b ∈ c.alphabet) (hab : a ≠ b) :
    CutViolates c (.precedence a b) ↔ CutTableRejects c (.precedence a b) := by
  rw [cutTableRejects_precedence_iff]
  constructor
  · intro hviol
    by_contra hnot
    rw [BinaryCut.mem_alphabet_iff] at ha hb
    rcases ha with ha₁ | ha₂ <;> rcases hb with hb₁ | hb₂
    · exact not_cutViolates_precedence_same_side (Or.inl ⟨ha₁, hb₁⟩) hab hviol
    · cases hop : c.op with
      | seq =>
        obtain ⟨l₁, _, hmem₁, hM₁, hlang₁⟩ := ProcessTree.exists_seq_tree_over c.left
        obtain ⟨l₂, _, _, hM₂, hlang₂⟩ := ProcessTree.exists_seq_tree_over c.right
        apply not_cutViolates_of_witness hM₁ hM₂ _ hviol
        rw [hop]
        intro σ hσ
        rw [ProcessTree.language_binary_seq, hlang₁, hlang₂, Language.mem_mul] at hσ
        rcases hσ with ⟨_, hu, _, hv, rfl⟩
        rw [Language.mem_singleton] at hu hv
        subst hu hv
        exact DeclareRule.satisfies_precedence_append_of_mem_left ((hmem₁ a).mpr ha₁)
          (not_mem_trace_of_treesOver hM₁
            (by rw [hlang₁]; exact (Language.mem_singleton _ _).mpr rfl)
            (c.not_mem_left_of_mem_right hb₂))
      | xor => exact hnot (Or.inr (Or.inl ⟨hop, Or.inl ⟨ha₁, hb₂⟩⟩))
      | par => exact hnot (Or.inr (Or.inr (Or.inl ⟨hop, Or.inl ⟨ha₁, hb₂⟩⟩)))
      | loop =>
        obtain ⟨l₁, _, hmem₁, hM₁, hlang₁⟩ := ProcessTree.exists_seq_tree_over c.left
        obtain ⟨l₂, _, _, hM₂, hlang₂⟩ := ProcessTree.exists_seq_tree_over c.right
        have hb₁ : b ∉ l₁ := not_mem_trace_of_treesOver hM₁
          (by rw [hlang₁]; exact (Language.mem_singleton _ _).mpr rfl)
          (c.not_mem_left_of_mem_right hb₂)
        apply not_cutViolates_of_witness hM₁ hM₂ _ hviol
        rw [hop]
        intro σ hσ
        rw [ProcessTree.language_binary_loop, hlang₁, hlang₂, Language.mem_mul] at hσ
        rcases hσ with ⟨_, hu, v, _, rfl⟩
        rw [Language.mem_singleton] at hu
        subst hu
        exact DeclareRule.satisfies_precedence_append_of_mem_left ((hmem₁ a).mpr ha₁) hb₁
    · cases hop : c.op with
      | seq => exact hnot (Or.inl ⟨hop, ha₂, hb₁⟩)
      | xor => exact hnot (Or.inr (Or.inl ⟨hop, Or.inr ⟨ha₂, hb₁⟩⟩))
      | par => exact hnot (Or.inr (Or.inr (Or.inl ⟨hop, Or.inr ⟨ha₂, hb₁⟩⟩)))
      | loop => exact hnot (Or.inr (Or.inr (Or.inr ⟨hop, ha₂, hb₁⟩)))
    · exact not_cutViolates_precedence_same_side (Or.inr ⟨ha₂, hb₂⟩) hab hviol
  · rintro (⟨hseq, ha₂, hb₁⟩ | ⟨hxor, hsp⟩ | ⟨hpar, hsp⟩ | ⟨hloop, ha₂, hb₁⟩)
    · exact cutViolates_precedence_of_seq hseq ha₂ hb₁
    · exact cutViolates_precedence_of_xor hxor hsp
    · exact cutViolates_precedence_of_par hpar hsp
    · exact cutViolates_precedence_of_loop hloop ha₂ hb₁

/-! ### 5. `co-existence(a, b)` (Section 5.2, lines 346–351 & Table 2, row 3) -/

/-- Section 5.2, `co-existence(a, b)` bullet 1: `(×, Σ₁, Σ₂) ⊭ co-existence(a, b)` when `a` and
`b` lie in opposite partitions. -/
theorem cutViolates_coExistence_of_xor {α : Type u} {c : BinaryCut α} {a b : α}
    (hop : c.op = .xor)
    (hsplit : (a ∈ c.left ∧ b ∈ c.right) ∨ (a ∈ c.right ∧ b ∈ c.left)) :
    CutViolates c (.coExistence a b) := by
  refine cutViolates_of_op hop fun M₁ M₂ hM₁ hM₂ => ?_
  rcases hsplit with ⟨ha₁, hb₂⟩ | ⟨ha₂, hb₁⟩
  · rcases exists_trace_of_treesOver hM₁ ha₁ with ⟨σ₁, hσ₁, haσ₁⟩
    have hbnot : b ∉ σ₁ := not_mem_trace_of_treesOver hM₁ hσ₁ (c.not_mem_left_of_mem_right hb₂)
    exact ⟨σ₁, ProcessTree.mem_language_binary_xor_left hσ₁,
      fun h => hbnot ((DeclareRule.satisfies_coExistence_iff.mp h).mp haσ₁)⟩
  · rcases exists_trace_of_treesOver hM₂ ha₂ with ⟨σ₂, hσ₂, haσ₂⟩
    have hbnot : b ∉ σ₂ := not_mem_trace_of_treesOver hM₂ hσ₂ (c.not_mem_right_of_mem_left hb₁)
    exact ⟨σ₂, ProcessTree.mem_language_binary_xor_right hσ₂,
      fun h => hbnot ((DeclareRule.satisfies_coExistence_iff.mp h).mp haσ₂)⟩

/-- Section 5.2, `co-existence(a, b)` bullet 2: `(↺, Σ₁, Σ₂) ⊭ co-existence(a, b)` when `a` and
`b` lie in opposite partitions. -/
theorem cutViolates_coExistence_of_loop {α : Type u} {c : BinaryCut α} {a b : α}
    (hop : c.op = .loop)
    (hsplit : (a ∈ c.left ∧ b ∈ c.right) ∨ (a ∈ c.right ∧ b ∈ c.left)) :
    CutViolates c (.coExistence a b) := by
  rw [cutViolates_iff]
  intro M hM
  rw [BinaryCut.mem_treesOfCut] at hM
  rcases hM with ⟨M₁, hM₁, _, _, rfl⟩
  rw [hop]
  rcases hsplit with ⟨ha₁, hb₂⟩ | ⟨ha₂, hb₁⟩
  · rcases exists_trace_of_treesOver hM₁ ha₁ with ⟨σ₁, hσ₁, haσ₁⟩
    have hbnot : b ∉ σ₁ := not_mem_trace_of_treesOver hM₁ hσ₁ (c.not_mem_left_of_mem_right hb₂)
    exact ⟨σ₁, ProcessTree.mem_language_binary_loop_zero hσ₁,
      fun h => hbnot ((DeclareRule.satisfies_coExistence_iff.mp h).mp haσ₁)⟩
  · rcases exists_trace_of_treesOver hM₁ hb₁ with ⟨σ₁, hσ₁, hbσ₁⟩
    have hanot : a ∉ σ₁ := not_mem_trace_of_treesOver hM₁ hσ₁ (c.not_mem_left_of_mem_right ha₂)
    exact ⟨σ₁, ProcessTree.mem_language_binary_loop_zero hσ₁,
      fun h => hanot ((DeclareRule.satisfies_coExistence_iff.mp h).mpr hbσ₁)⟩

/-- Exact characterization of `co-existence(a, b)` (Table 2, row 3). -/
theorem cutViolates_coExistence_iff {α : Type u} {c : BinaryCut α} {a b : α}
    (ha : a ∈ c.alphabet) (hb : b ∈ c.alphabet) :
    CutViolates c (.coExistence a b) ↔ CutTableRejects c (.coExistence a b) := by
  rw [cutTableRejects_coExistence_iff]
  constructor
  · intro hviol
    by_contra hnot
    obtain ⟨l₁, _, hmem₁, hM₁, hlang₁⟩ := ProcessTree.exists_seq_tree_over c.left
    obtain ⟨l₂, _, hmem₂, hM₂, hlang₂⟩ := ProcessTree.exists_seq_tree_over c.right
    apply not_cutViolates_of_witness hM₁ hM₂ _ hviol
    rw [BinaryCut.mem_alphabet_iff] at ha hb
    cases hop : c.op with
    | seq =>
      intro σ hσ
      rw [DeclareRule.satisfies_coExistence_iff]
      rw [ProcessTree.language_binary_seq, hlang₁, hlang₂, Language.mem_mul] at hσ
      rcases hσ with ⟨u, hu, v, hv, rfl⟩
      rw [Language.mem_singleton] at hu hv
      rw [hu, hv]
      have ha' : a ∈ l₁ ++ l₂ := by
        rcases ha with ha₁ | ha₂
        · exact List.mem_append_left l₂ ((hmem₁ a).mpr ha₁)
        · exact List.mem_append_right l₁ ((hmem₂ a).mpr ha₂)
      have hb' : b ∈ l₁ ++ l₂ := by
        rcases hb with hb₁ | hb₂
        · exact List.mem_append_left l₂ ((hmem₁ b).mpr hb₁)
        · exact List.mem_append_right l₁ ((hmem₂ b).mpr hb₂)
      exact iff_of_true ha' hb'
    | par =>
      intro σ hσ
      rw [DeclareRule.satisfies_coExistence_iff]
      rw [ProcessTree.language_binary_par, hlang₁, hlang₂, mem_shuffleLang] at hσ
      rcases hσ with ⟨_, hu, _, hv, hint⟩
      rw [Language.mem_singleton] at hu hv
      subst hu hv
      have ha' : a ∈ σ := by
        rw [hint.mem_iff]
        rcases ha with ha₁ | ha₂
        · exact Or.inl ((hmem₁ a).mpr ha₁)
        · exact Or.inr ((hmem₂ a).mpr ha₂)
      have hb' : b ∈ σ := by
        rw [hint.mem_iff]
        rcases hb with hb₁ | hb₂
        · exact Or.inl ((hmem₁ b).mpr hb₁)
        · exact Or.inr ((hmem₂ b).mpr hb₂)
      exact iff_of_true ha' hb'
    | xor =>
      rcases ha with ha₁ | ha₂ <;> rcases hb with hb₁ | hb₂
      · intro σ hσ
        rw [DeclareRule.satisfies_coExistence_iff]
        rw [ProcessTree.language_binary_xor, hlang₁, hlang₂, Language.mem_add] at hσ
        rcases hσ with hu | hv
        · rw [Language.mem_singleton] at hu; subst hu
          exact iff_of_true ((hmem₁ a).mpr ha₁) ((hmem₁ b).mpr hb₁)
        · rw [Language.mem_singleton] at hv; subst hv
          exact iff_of_false
            (not_mem_trace_of_treesOver hM₂
              (by rw [hlang₂]; exact (Language.mem_singleton _ _).mpr rfl)
              (c.not_mem_right_of_mem_left ha₁))
            (not_mem_trace_of_treesOver hM₂
              (by rw [hlang₂]; exact (Language.mem_singleton _ _).mpr rfl)
              (c.not_mem_right_of_mem_left hb₁))
      · exact absurd ⟨Or.inl hop, Or.inl ⟨ha₁, hb₂⟩⟩ hnot
      · exact absurd ⟨Or.inl hop, Or.inr ⟨ha₂, hb₁⟩⟩ hnot
      · intro σ hσ
        rw [DeclareRule.satisfies_coExistence_iff]
        rw [ProcessTree.language_binary_xor, hlang₁, hlang₂, Language.mem_add] at hσ
        rcases hσ with hu | hv
        · rw [Language.mem_singleton] at hu; subst hu
          exact iff_of_false
            (not_mem_trace_of_treesOver hM₁
              (by rw [hlang₁]; exact (Language.mem_singleton _ _).mpr rfl)
              (c.not_mem_left_of_mem_right ha₂))
            (not_mem_trace_of_treesOver hM₁
              (by rw [hlang₁]; exact (Language.mem_singleton _ _).mpr rfl)
              (c.not_mem_left_of_mem_right hb₂))
        · rw [Language.mem_singleton] at hv; subst hv
          exact iff_of_true ((hmem₂ a).mpr ha₂) ((hmem₂ b).mpr hb₂)
    | loop =>
      rcases ha with ha₁ | ha₂ <;> rcases hb with hb₁ | hb₂
      · intro σ hσ
        rw [DeclareRule.satisfies_coExistence_iff]
        rw [ProcessTree.language_binary_loop, hlang₁, Language.mem_mul] at hσ
        rcases hσ with ⟨_, hu, v, _, rfl⟩
        rw [Language.mem_singleton] at hu; subst hu
        exact iff_of_true (List.mem_append_left v ((hmem₁ a).mpr ha₁))
          (List.mem_append_left v ((hmem₁ b).mpr hb₁))
      · exact absurd ⟨Or.inr hop, Or.inl ⟨ha₁, hb₂⟩⟩ hnot
      · exact absurd ⟨Or.inr hop, Or.inr ⟨ha₂, hb₁⟩⟩ hnot
      · intro σ hσ
        rw [DeclareRule.satisfies_coExistence_iff]
        rw [ProcessTree.language_binary_loop, hlang₁, hlang₂, Language.mem_mul] at hσ
        rcases hσ with ⟨u, hu, v, hv, rfl⟩
        rw [Language.mem_singleton] at hu
        rw [hu]
        have ha₁ : a ∉ l₁ := not_mem_trace_of_treesOver hM₁
          (by rw [hlang₁]; exact (Language.mem_singleton _ _).mpr rfl)
          (c.not_mem_left_of_mem_right ha₂)
        have hb₁ : b ∉ l₁ := not_mem_trace_of_treesOver hM₁
          (by rw [hlang₁]; exact (Language.mem_singleton _ _).mpr rfl)
          (c.not_mem_left_of_mem_right hb₂)
        rw [Language.mem_kstar] at hv
        rcases hv with ⟨L, rfl, hL⟩
        cases L with
        | nil =>
          simp only [List.flatten_nil, List.append_nil]
          exact iff_of_false ha₁ hb₁
        | cons y ys =>
          have hmul := hL y List.mem_cons_self
          rw [Language.mem_mul] at hmul
          rcases hmul with ⟨_, h2, _, h1, rfl⟩
          rw [Language.mem_singleton] at h2 h1
          subst h2 h1
          exact iff_of_true (by simp [(hmem₂ a).mpr ha₂]) (by simp [(hmem₂ b).mpr hb₂])
  · rintro ⟨hxor | hloop, hsp⟩
    · exact cutViolates_coExistence_of_xor hxor hsp
    · exact cutViolates_coExistence_of_loop hloop hsp

/-! ### 6. `not-co-existence(a, b)` (Section 5.2, lines 354–360 & Table 2, row 4) -/

/-- Section 5.2, `not-co-existence(a, b)` bullet 1: `(∧, Σ₁, Σ₂) ⊭ not-co-existence(a, b)` when
`a` and `b` lie in opposite partitions. -/
theorem cutViolates_notCoExistence_of_par {α : Type u} {c : BinaryCut α} {a b : α}
    (hop : c.op = .par)
    (hsplit : (a ∈ c.left ∧ b ∈ c.right) ∨ (a ∈ c.right ∧ b ∈ c.left)) :
    CutViolates c (.notCoExistence a b) := by
  refine cutViolates_of_op hop fun M₁ M₂ hM₁ hM₂ => ?_
  rcases hsplit with ⟨ha₁, hb₂⟩ | ⟨ha₂, hb₁⟩
  · rcases exists_trace_of_treesOver hM₁ ha₁ with ⟨σ₁, hσ₁, haσ₁⟩
    rcases exists_trace_of_treesOver hM₂ hb₂ with ⟨σ₂, hσ₂, hbσ₂⟩
    exact ⟨σ₁ ++ σ₂, ProcessTree.mem_language_binary_par hσ₁ hσ₂ (isInterleaving_append σ₁ σ₂),
      fun h => (DeclareRule.satisfies_notCoExistence_iff.mp h)
        ⟨List.mem_append_left σ₂ haσ₁, List.mem_append_right σ₁ hbσ₂⟩⟩
  · rcases exists_trace_of_treesOver hM₁ hb₁ with ⟨σ₁, hσ₁, hbσ₁⟩
    rcases exists_trace_of_treesOver hM₂ ha₂ with ⟨σ₂, hσ₂, haσ₂⟩
    exact ⟨σ₁ ++ σ₂, ProcessTree.mem_language_binary_par hσ₁ hσ₂ (isInterleaving_append σ₁ σ₂),
      fun h => (DeclareRule.satisfies_notCoExistence_iff.mp h)
        ⟨List.mem_append_right σ₁ haσ₂, List.mem_append_left σ₂ hbσ₁⟩⟩

/-- Section 5.2, `not-co-existence(a, b)` bullet 2: `(↺, Σ₁, Σ₂) ⊭ not-co-existence(a, b)`
whenever `a, b ∈ Σ₁ ∪ Σ₂`. -/
theorem cutViolates_notCoExistence_of_loop {α : Type u} {c : BinaryCut α} {a b : α}
    (hop : c.op = .loop) (ha : a ∈ c.alphabet) (hb : b ∈ c.alphabet) :
    CutViolates c (.notCoExistence a b) := by
  refine cutViolates_of_op hop fun M₁ M₂ hM₁ hM₂ => ?_
  rw [BinaryCut.mem_alphabet_iff] at ha hb
  rcases ha with ha₁ | ha₂ <;> rcases hb with hb₁ | hb₂
  · rcases exists_trace_of_treesOver hM₁ ha₁ with ⟨σ₁a, hσ₁a, haσ⟩
    rcases exists_trace_of_treesOver hM₁ hb₁ with ⟨σ₁b, hσ₁b, hbσ⟩
    rcases M₂.exists_mem_language with ⟨σ₂, hσ₂⟩
    exact ⟨σ₁a ++ σ₂ ++ σ₁b, ProcessTree.mem_language_binary_loop_one hσ₁a hσ₂ hσ₁b,
      fun h => (DeclareRule.satisfies_notCoExistence_iff.mp h) ⟨by simp [haσ], by simp [hbσ]⟩⟩
  · rcases exists_trace_of_treesOver hM₁ ha₁ with ⟨σ₁, hσ₁, haσ⟩
    rcases exists_trace_of_treesOver hM₂ hb₂ with ⟨σ₂, hσ₂, hbσ⟩
    exact ⟨σ₁ ++ σ₂ ++ σ₁, ProcessTree.mem_language_binary_loop_one hσ₁ hσ₂ hσ₁,
      fun h => (DeclareRule.satisfies_notCoExistence_iff.mp h) ⟨by simp [haσ], by simp [hbσ]⟩⟩
  · rcases exists_trace_of_treesOver hM₁ hb₁ with ⟨σ₁, hσ₁, hbσ⟩
    rcases exists_trace_of_treesOver hM₂ ha₂ with ⟨σ₂, hσ₂, haσ⟩
    exact ⟨σ₁ ++ σ₂ ++ σ₁, ProcessTree.mem_language_binary_loop_one hσ₁ hσ₂ hσ₁,
      fun h => (DeclareRule.satisfies_notCoExistence_iff.mp h) ⟨by simp [haσ], by simp [hbσ]⟩⟩
  · rcases M₁.exists_mem_language with ⟨σ₁, hσ₁⟩
    rcases exists_trace_of_treesOver hM₂ ha₂ with ⟨σ₂a, hσ₂a, haσ⟩
    rcases exists_trace_of_treesOver hM₂ hb₂ with ⟨σ₂b, hσ₂b, hbσ⟩
    exact ⟨σ₁ ++ σ₂a ++ σ₁ ++ σ₂b ++ σ₁,
      ProcessTree.mem_language_binary_loop_two hσ₁ hσ₂a hσ₁ hσ₂b hσ₁,
      fun h => (DeclareRule.satisfies_notCoExistence_iff.mp h) ⟨by simp [haσ], by simp [hbσ]⟩⟩

/-- Section 5.2, `not-co-existence(a, b)` bullet 3: `(→, Σ₁, Σ₂) ⊭ not-co-existence(a, b)` when
`a` and `b` lie in opposite partitions. -/
theorem cutViolates_notCoExistence_of_seq {α : Type u} {c : BinaryCut α} {a b : α}
    (hop : c.op = .seq)
    (hsplit : (a ∈ c.left ∧ b ∈ c.right) ∨ (a ∈ c.right ∧ b ∈ c.left)) :
    CutViolates c (.notCoExistence a b) := by
  refine cutViolates_of_op hop fun M₁ M₂ hM₁ hM₂ => ?_
  rcases hsplit with ⟨ha₁, hb₂⟩ | ⟨ha₂, hb₁⟩
  · rcases exists_trace_of_treesOver hM₁ ha₁ with ⟨σ₁, hσ₁, haσ₁⟩
    rcases exists_trace_of_treesOver hM₂ hb₂ with ⟨σ₂, hσ₂, hbσ₂⟩
    exact ⟨σ₁ ++ σ₂, ProcessTree.mem_language_binary_seq hσ₁ hσ₂,
      fun h => (DeclareRule.satisfies_notCoExistence_iff.mp h)
        ⟨List.mem_append_left σ₂ haσ₁, List.mem_append_right σ₁ hbσ₂⟩⟩
  · rcases exists_trace_of_treesOver hM₁ hb₁ with ⟨σ₁, hσ₁, hbσ₁⟩
    rcases exists_trace_of_treesOver hM₂ ha₂ with ⟨σ₂, hσ₂, haσ₂⟩
    exact ⟨σ₁ ++ σ₂, ProcessTree.mem_language_binary_seq hσ₁ hσ₂,
      fun h => (DeclareRule.satisfies_notCoExistence_iff.mp h)
        ⟨List.mem_append_right σ₁ haσ₂, List.mem_append_left σ₂ hbσ₁⟩⟩

/-- Exact characterization of `not-co-existence(a, b)` (Table 2, row 4). -/
theorem cutViolates_notCoExistence_iff {α : Type u} {c : BinaryCut α} {a b : α}
    (ha : a ∈ c.alphabet) (hb : b ∈ c.alphabet) (hab : a ≠ b) :
    CutViolates c (.notCoExistence a b) ↔ CutTableRejects c (.notCoExistence a b) := by
  rw [cutTableRejects_notCoExistence_iff]
  constructor
  · intro hviol
    by_contra hnot
    obtain ⟨M₁, hM₁, hlen₁⟩ := ProcessTree.exists_xor_tree_over c.left
    obtain ⟨M₂, hM₂, hlen₂⟩ := ProcessTree.exists_xor_tree_over c.right
    apply not_cutViolates_of_witness hM₁ hM₂ _ hviol
    have ha_or : a ∈ c.left ∨ a ∈ c.right := BinaryCut.mem_alphabet_iff.mp ha
    have hb_or : b ∈ c.left ∨ b ∈ c.right := BinaryCut.mem_alphabet_iff.mp hb
    cases hop : c.op with
    | loop => exact absurd ⟨⟨ha, hb⟩, Or.inl hop⟩ hnot
    | xor =>
      intro σ hσ
      rw [ProcessTree.language_binary_xor, Language.mem_add] at hσ
      rcases hσ with hu | hv
      · exact DeclareRule.satisfies_notCoExistence_of_length_le_one (hlen₁ σ hu) hab
      · exact DeclareRule.satisfies_notCoExistence_of_length_le_one (hlen₂ σ hv) hab
    | seq =>
      rcases ha_or with ha₁ | ha₂ <;> rcases hb_or with hb₁ | hb₂
      · intro σ hσ
        rw [ProcessTree.language_binary_seq, Language.mem_mul] at hσ
        rcases hσ with ⟨u, hu, v, hv, rfl⟩
        rw [DeclareRule.satisfies_notCoExistence_iff]
        rintro ⟨ha', hb'⟩
        exact (DeclareRule.satisfies_notCoExistence_iff.mp
          (DeclareRule.satisfies_notCoExistence_of_length_le_one (hlen₁ u hu) hab))
          ⟨(List.mem_append.mp ha').resolve_right
            (not_mem_trace_of_treesOver hM₂ hv (c.not_mem_right_of_mem_left ha₁)),
           (List.mem_append.mp hb').resolve_right
            (not_mem_trace_of_treesOver hM₂ hv (c.not_mem_right_of_mem_left hb₁))⟩
      · exact absurd ⟨⟨ha, hb⟩, Or.inr ⟨Or.inl hop, Or.inl ⟨ha₁, hb₂⟩⟩⟩ hnot
      · exact absurd ⟨⟨ha, hb⟩, Or.inr ⟨Or.inl hop, Or.inr ⟨ha₂, hb₁⟩⟩⟩ hnot
      · intro σ hσ
        rw [ProcessTree.language_binary_seq, Language.mem_mul] at hσ
        rcases hσ with ⟨u, hu, v, hv, rfl⟩
        rw [DeclareRule.satisfies_notCoExistence_iff]
        rintro ⟨ha', hb'⟩
        exact (DeclareRule.satisfies_notCoExistence_iff.mp
          (DeclareRule.satisfies_notCoExistence_of_length_le_one (hlen₂ v hv) hab))
          ⟨(List.mem_append.mp ha').resolve_left
            (not_mem_trace_of_treesOver hM₁ hu (c.not_mem_left_of_mem_right ha₂)),
           (List.mem_append.mp hb').resolve_left
            (not_mem_trace_of_treesOver hM₁ hu (c.not_mem_left_of_mem_right hb₂))⟩
    | par =>
      rcases ha_or with ha₁ | ha₂ <;> rcases hb_or with hb₁ | hb₂
      · intro σ hσ
        rw [ProcessTree.language_binary_par, mem_shuffleLang] at hσ
        rcases hσ with ⟨u, hu, v, hv, hint⟩
        rw [DeclareRule.satisfies_notCoExistence_iff]
        rintro ⟨ha', hb'⟩
        exact (DeclareRule.satisfies_notCoExistence_iff.mp
          (DeclareRule.satisfies_notCoExistence_of_length_le_one (hlen₁ u hu) hab))
          ⟨((hint.mem_iff a).mp ha').resolve_right
            (not_mem_trace_of_treesOver hM₂ hv (c.not_mem_right_of_mem_left ha₁)),
           ((hint.mem_iff b).mp hb').resolve_right
            (not_mem_trace_of_treesOver hM₂ hv (c.not_mem_right_of_mem_left hb₁))⟩
      · exact absurd ⟨⟨ha, hb⟩, Or.inr ⟨Or.inr hop, Or.inl ⟨ha₁, hb₂⟩⟩⟩ hnot
      · exact absurd ⟨⟨ha, hb⟩, Or.inr ⟨Or.inr hop, Or.inr ⟨ha₂, hb₁⟩⟩⟩ hnot
      · intro σ hσ
        rw [ProcessTree.language_binary_par, mem_shuffleLang] at hσ
        rcases hσ with ⟨u, hu, v, hv, hint⟩
        rw [DeclareRule.satisfies_notCoExistence_iff]
        rintro ⟨ha', hb'⟩
        exact (DeclareRule.satisfies_notCoExistence_iff.mp
          (DeclareRule.satisfies_notCoExistence_of_length_le_one (hlen₂ v hv) hab))
          ⟨((hint.mem_iff a).mp ha').resolve_left
            (not_mem_trace_of_treesOver hM₁ hu (c.not_mem_left_of_mem_right ha₂)),
           ((hint.mem_iff b).mp hb').resolve_left
            (not_mem_trace_of_treesOver hM₁ hu (c.not_mem_left_of_mem_right hb₂))⟩
  · rintro ⟨⟨ha', hb'⟩, hloop | ⟨hseq | hpar, hsp⟩⟩
    · exact cutViolates_notCoExistence_of_loop hloop ha' hb'
    · exact cutViolates_notCoExistence_of_seq hseq hsp
    · exact cutViolates_notCoExistence_of_par hpar hsp

/-! ### 7. `not-succession(a, b)` (Section 5.2, lines 363–373 & Table 2, row 5) -/

/-- Section 5.2, `not-succession(a, b)` bullet 1: `(∧, Σ₁, Σ₂) ⊭ not-succession(a, b)` when `a`
and `b` lie in opposite partitions. -/
theorem cutViolates_notSuccession_of_par {α : Type u} {c : BinaryCut α} {a b : α}
    (hop : c.op = .par)
    (hsplit : (a ∈ c.left ∧ b ∈ c.right) ∨ (a ∈ c.right ∧ b ∈ c.left)) :
    CutViolates c (.notSuccession a b) := by
  refine cutViolates_of_op hop fun M₁ M₂ hM₁ hM₂ => ?_
  rcases hsplit with ⟨ha₁, hb₂⟩ | ⟨ha₂, hb₁⟩
  · rcases exists_trace_of_treesOver hM₁ ha₁ with ⟨σ₁, hσ₁, haσ₁⟩
    rcases exists_trace_of_treesOver hM₂ hb₂ with ⟨σ₂, hσ₂, hbσ₂⟩
    exact ⟨σ₁ ++ σ₂, ProcessTree.mem_language_binary_par hσ₁ hσ₂ (isInterleaving_append σ₁ σ₂),
      DeclareRule.not_satisfies_notSuccession_append haσ₁ hbσ₂⟩
  · rcases exists_trace_of_treesOver hM₁ hb₁ with ⟨σ₁, hσ₁, hbσ₁⟩
    rcases exists_trace_of_treesOver hM₂ ha₂ with ⟨σ₂, hσ₂, haσ₂⟩
    exact ⟨σ₂ ++ σ₁,
      ProcessTree.mem_language_binary_par hσ₁ hσ₂ (isInterleaving_append_right σ₁ σ₂),
      DeclareRule.not_satisfies_notSuccession_append haσ₂ hbσ₁⟩

/-- Section 5.2, `not-succession(a, b)` bullet 2: `(↺, Σ₁, Σ₂) ⊭ not-succession(a, b)` whenever
`{a, b} ⊆ Σ₁ ∪ Σ₂`. -/
theorem cutViolates_notSuccession_of_loop {α : Type u} {c : BinaryCut α} {a b : α}
    (hop : c.op = .loop) (ha : a ∈ c.alphabet) (hb : b ∈ c.alphabet) :
    CutViolates c (.notSuccession a b) := by
  refine cutViolates_of_op hop fun M₁ M₂ hM₁ hM₂ => ?_
  rw [BinaryCut.mem_alphabet_iff] at ha hb
  rcases ha with ha₁ | ha₂ <;> rcases hb with hb₁ | hb₂
  · rcases exists_trace_of_treesOver hM₁ ha₁ with ⟨σ₁a, hσ₁a, haσ⟩
    rcases exists_trace_of_treesOver hM₁ hb₁ with ⟨σ₁b, hσ₁b, hbσ⟩
    rcases M₂.exists_mem_language with ⟨σ₂, hσ₂⟩
    refine ⟨(σ₁a ++ σ₂) ++ σ₁b, ProcessTree.mem_language_binary_loop_one hσ₁a hσ₂ hσ₁b, ?_⟩
    exact DeclareRule.not_satisfies_notSuccession_append (List.mem_append_left σ₂ haσ) hbσ
  · rcases exists_trace_of_treesOver hM₁ ha₁ with ⟨σ₁, hσ₁, haσ⟩
    rcases exists_trace_of_treesOver hM₂ hb₂ with ⟨σ₂, hσ₂, hbσ⟩
    refine ⟨σ₁ ++ σ₂ ++ σ₁, ProcessTree.mem_language_binary_loop_one hσ₁ hσ₂ hσ₁, ?_⟩
    have heq : σ₁ ++ σ₂ ++ σ₁ = σ₁ ++ (σ₂ ++ σ₁) := by simp [List.append_assoc]
    rw [heq]
    exact DeclareRule.not_satisfies_notSuccession_append haσ (List.mem_append_left σ₁ hbσ)
  · rcases exists_trace_of_treesOver hM₁ hb₁ with ⟨σ₁, hσ₁, hbσ⟩
    rcases exists_trace_of_treesOver hM₂ ha₂ with ⟨σ₂, hσ₂, haσ⟩
    refine ⟨(σ₁ ++ σ₂) ++ σ₁, ProcessTree.mem_language_binary_loop_one hσ₁ hσ₂ hσ₁, ?_⟩
    exact DeclareRule.not_satisfies_notSuccession_append (List.mem_append_right σ₁ haσ) hbσ
  · rcases M₁.exists_mem_language with ⟨σ₁, hσ₁⟩
    rcases exists_trace_of_treesOver hM₂ ha₂ with ⟨σ₂a, hσ₂a, haσ⟩
    rcases exists_trace_of_treesOver hM₂ hb₂ with ⟨σ₂b, hσ₂b, hbσ⟩
    refine ⟨σ₁ ++ σ₂a ++ σ₁ ++ σ₂b ++ σ₁,
      ProcessTree.mem_language_binary_loop_two hσ₁ hσ₂a hσ₁ hσ₂b hσ₁, ?_⟩
    have heq : σ₁ ++ σ₂a ++ σ₁ ++ σ₂b ++ σ₁ = (σ₁ ++ σ₂a) ++ (σ₁ ++ σ₂b ++ σ₁) := by
      simp [List.append_assoc]
    rw [heq]
    exact DeclareRule.not_satisfies_notSuccession_append (List.mem_append_right σ₁ haσ)
      (List.mem_append_left σ₁ (List.mem_append_right σ₁ hbσ))

/-- Section 5.2, `not-succession(a, b)` bullet 3: `(→, Σ₁, Σ₂) ⊭ not-succession(a, b)` if
`a ∈ Σ₁` and `b ∈ Σ₂`. -/
theorem cutViolates_notSuccession_of_seq {α : Type u} {c : BinaryCut α} {a b : α}
    (hop : c.op = .seq) (ha : a ∈ c.left) (hb : b ∈ c.right) :
    CutViolates c (.notSuccession a b) := by
  refine cutViolates_of_op hop fun M₁ M₂ hM₁ hM₂ => ?_
  rcases exists_trace_of_treesOver hM₁ ha with ⟨σ₁, hσ₁, haσ₁⟩
  rcases exists_trace_of_treesOver hM₂ hb with ⟨σ₂, hσ₂, hbσ₂⟩
  exact ⟨σ₁ ++ σ₂, ProcessTree.mem_language_binary_seq hσ₁ hσ₂,
    DeclareRule.not_satisfies_notSuccession_append haσ₁ hbσ₂⟩

/-- Exact characterization of `not-succession(a, b)` (Table 2, row 5). -/
theorem cutViolates_notSuccession_iff {α : Type u} {c : BinaryCut α} {a b : α}
    (ha : a ∈ c.alphabet) (hb : b ∈ c.alphabet) :
    CutViolates c (.notSuccession a b) ↔ CutTableRejects c (.notSuccession a b) := by
  rw [cutTableRejects_notSuccession_iff]
  constructor
  · intro hviol
    by_contra hnot
    obtain ⟨M₁, hM₁, hlen₁⟩ := ProcessTree.exists_xor_tree_over c.left
    obtain ⟨M₂, hM₂, hlen₂⟩ := ProcessTree.exists_xor_tree_over c.right
    apply not_cutViolates_of_witness hM₁ hM₂ _ hviol
    have ha_or : a ∈ c.left ∨ a ∈ c.right := BinaryCut.mem_alphabet_iff.mp ha
    have hb_or : b ∈ c.left ∨ b ∈ c.right := BinaryCut.mem_alphabet_iff.mp hb
    cases hop : c.op with
    | loop => exact absurd ⟨⟨ha, hb⟩, Or.inl hop⟩ hnot
    | xor =>
      intro σ hσ
      rw [ProcessTree.language_binary_xor, Language.mem_add] at hσ
      rcases hσ with hu | hv
      · exact DeclareRule.satisfies_notSuccession_of_length_le_one (hlen₁ σ hu) a b
      · exact DeclareRule.satisfies_notSuccession_of_length_le_one (hlen₂ σ hv) a b
    | seq =>
      rcases ha_or with ha₁ | ha₂ <;> rcases hb_or with hb₁ | hb₂
      · intro σ hσ
        rw [ProcessTree.language_binary_seq, Language.mem_mul] at hσ
        rcases hσ with ⟨u, hu, v, hv, rfl⟩
        exact DeclareRule.satisfies_notSuccession_of_interleaving_absent (isInterleaving_append u v)
          (DeclareRule.satisfies_notSuccession_of_length_le_one (hlen₁ u hu) a b)
          (not_mem_trace_of_treesOver hM₂ hv (c.not_mem_right_of_mem_left ha₁))
          (not_mem_trace_of_treesOver hM₂ hv (c.not_mem_right_of_mem_left hb₁))
      · exact absurd ⟨⟨ha, hb⟩, Or.inr (Or.inl ⟨hop, ha₁, hb₂⟩)⟩ hnot
      · intro σ hσ
        rw [ProcessTree.language_binary_seq, Language.mem_mul] at hσ
        rcases hσ with ⟨u, hu, v, hv, rfl⟩
        exact DeclareRule.satisfies_notSuccession_append_of_absent
          (not_mem_trace_of_treesOver hM₁ hu (c.not_mem_left_of_mem_right ha₂))
          (not_mem_trace_of_treesOver hM₂ hv (c.not_mem_right_of_mem_left hb₁))
      · intro σ hσ
        rw [ProcessTree.language_binary_seq, Language.mem_mul] at hσ
        rcases hσ with ⟨u, hu, v, hv, rfl⟩
        exact DeclareRule.satisfies_notSuccession_of_interleaving_absent
          (isInterleaving_append_right v u)
          (DeclareRule.satisfies_notSuccession_of_length_le_one (hlen₂ v hv) a b)
          (not_mem_trace_of_treesOver hM₁ hu (c.not_mem_left_of_mem_right ha₂))
          (not_mem_trace_of_treesOver hM₁ hu (c.not_mem_left_of_mem_right hb₂))
    | par =>
      rcases ha_or with ha₁ | ha₂ <;> rcases hb_or with hb₁ | hb₂
      · intro σ hσ
        rw [ProcessTree.language_binary_par, mem_shuffleLang] at hσ
        rcases hσ with ⟨u, hu, v, hv, hint⟩
        exact DeclareRule.satisfies_notSuccession_of_interleaving_absent hint
          (DeclareRule.satisfies_notSuccession_of_length_le_one (hlen₁ u hu) a b)
          (not_mem_trace_of_treesOver hM₂ hv (c.not_mem_right_of_mem_left ha₁))
          (not_mem_trace_of_treesOver hM₂ hv (c.not_mem_right_of_mem_left hb₁))
      · exact absurd ⟨⟨ha, hb⟩, Or.inr (Or.inr ⟨hop, Or.inl ⟨ha₁, hb₂⟩⟩)⟩ hnot
      · exact absurd ⟨⟨ha, hb⟩, Or.inr (Or.inr ⟨hop, Or.inr ⟨ha₂, hb₁⟩⟩)⟩ hnot
      · intro σ hσ
        rw [ProcessTree.language_binary_par, mem_shuffleLang] at hσ
        rcases hσ with ⟨u, hu, v, hv, hint⟩
        exact DeclareRule.satisfies_notSuccession_of_interleaving_absent hint.symm
          (DeclareRule.satisfies_notSuccession_of_length_le_one (hlen₂ v hv) a b)
          (not_mem_trace_of_treesOver hM₁ hu (c.not_mem_left_of_mem_right ha₂))
          (not_mem_trace_of_treesOver hM₁ hu (c.not_mem_left_of_mem_right hb₂))
  · rintro ⟨⟨ha', hb'⟩, hloop | ⟨hseq, ha₁, hb₂⟩ | ⟨hpar, hsp⟩⟩
    · exact cutViolates_notSuccession_of_loop hloop ha' hb'
    · exact cutViolates_notSuccession_of_seq hseq ha₁ hb₂
    · exact cutViolates_notSuccession_of_par hpar hsp

/-! ### 8. `responded-existence(a, b)` (Section 5.2, lines 375–379 & Table 2, row 6) -/

/-- Section 5.2, `responded-existence(a, b)` bullet 1: `(×, Σ₁, Σ₂) ⊭ responded-existence(a, b)`
when `a` and `b` lie in opposite partitions. -/
theorem cutViolates_respondedExistence_of_xor {α : Type u} {c : BinaryCut α} {a b : α}
    (hop : c.op = .xor)
    (hsplit : (a ∈ c.left ∧ b ∈ c.right) ∨ (a ∈ c.right ∧ b ∈ c.left)) :
    CutViolates c (.respondedExistence a b) := by
  refine cutViolates_of_op hop fun M₁ M₂ hM₁ hM₂ => ?_
  rcases hsplit with ⟨ha₁, hb₂⟩ | ⟨ha₂, hb₁⟩
  · rcases exists_trace_of_treesOver hM₁ ha₁ with ⟨σ₁, hσ₁, haσ₁⟩
    have hbnot : b ∉ σ₁ := not_mem_trace_of_treesOver hM₁ hσ₁ (c.not_mem_left_of_mem_right hb₂)
    exact ⟨σ₁, ProcessTree.mem_language_binary_xor_left hσ₁,
      fun h => hbnot ((DeclareRule.satisfies_respondedExistence_iff.mp h) haσ₁)⟩
  · rcases exists_trace_of_treesOver hM₂ ha₂ with ⟨σ₂, hσ₂, haσ₂⟩
    have hbnot : b ∉ σ₂ := not_mem_trace_of_treesOver hM₂ hσ₂ (c.not_mem_right_of_mem_left hb₁)
    exact ⟨σ₂, ProcessTree.mem_language_binary_xor_right hσ₂,
      fun h => hbnot ((DeclareRule.satisfies_respondedExistence_iff.mp h) haσ₂)⟩

/-- Section 5.2, `responded-existence(a, b)` bullet 2: `(↺, Σ₁, Σ₂) ⊭ responded-existence(a, b)`
if `a ∈ Σ₁` and `b ∈ Σ₂`. -/
theorem cutViolates_respondedExistence_of_loop {α : Type u} {c : BinaryCut α} {a b : α}
    (hop : c.op = .loop) (ha : a ∈ c.left) (hb : b ∈ c.right) :
    CutViolates c (.respondedExistence a b) := by
  rw [cutViolates_iff]
  intro M hM
  rw [BinaryCut.mem_treesOfCut] at hM
  rcases hM with ⟨M₁, hM₁, _, _, rfl⟩
  rw [hop]
  rcases exists_trace_of_treesOver hM₁ ha with ⟨σ₁, hσ₁, haσ₁⟩
  have hbnot : b ∉ σ₁ := not_mem_trace_of_treesOver hM₁ hσ₁ (c.not_mem_left_of_mem_right hb)
  exact ⟨σ₁, ProcessTree.mem_language_binary_loop_zero hσ₁,
    fun h => hbnot ((DeclareRule.satisfies_respondedExistence_iff.mp h) haσ₁)⟩

/-- Exact characterization of `responded-existence(a, b)` (Table 2, row 6). -/
theorem cutViolates_respondedExistence_iff {α : Type u} {c : BinaryCut α} {a b : α}
    (ha : a ∈ c.alphabet) (hb : b ∈ c.alphabet) :
    CutViolates c (.respondedExistence a b) ↔ CutTableRejects c (.respondedExistence a b) := by
  rw [cutTableRejects_respondedExistence_iff]
  constructor
  · intro hviol
    by_contra hnot
    obtain ⟨l₁, _, hmem₁, hM₁, hlang₁⟩ := ProcessTree.exists_seq_tree_over c.left
    obtain ⟨l₂, _, hmem₂, hM₂, hlang₂⟩ := ProcessTree.exists_seq_tree_over c.right
    apply not_cutViolates_of_witness hM₁ hM₂ _ hviol
    rw [BinaryCut.mem_alphabet_iff] at ha hb
    cases hop : c.op with
    | seq =>
      intro σ hσ
      rw [DeclareRule.satisfies_respondedExistence_iff]
      intro _
      rw [ProcessTree.language_binary_seq, hlang₁, hlang₂, Language.mem_mul] at hσ
      rcases hσ with ⟨u, hu, v, hv, rfl⟩
      rw [Language.mem_singleton] at hu hv
      rw [hu, hv]
      rcases hb with hb₁ | hb₂
      · exact List.mem_append_left l₂ ((hmem₁ b).mpr hb₁)
      · exact List.mem_append_right l₁ ((hmem₂ b).mpr hb₂)
    | par =>
      intro σ hσ
      rw [DeclareRule.satisfies_respondedExistence_iff]
      intro _
      rw [ProcessTree.language_binary_par, hlang₁, hlang₂, mem_shuffleLang] at hσ
      rcases hσ with ⟨_, hu, _, hv, hint⟩
      rw [Language.mem_singleton] at hu hv
      subst hu hv
      rw [hint.mem_iff]
      rcases hb with hb₁ | hb₂
      · exact Or.inl ((hmem₁ b).mpr hb₁)
      · exact Or.inr ((hmem₂ b).mpr hb₂)
    | xor =>
      rcases ha with ha₁ | ha₂ <;> rcases hb with hb₁ | hb₂
      · intro σ hσ
        rw [DeclareRule.satisfies_respondedExistence_iff]
        intro haσ
        rw [ProcessTree.language_binary_xor, hlang₁, hlang₂, Language.mem_add] at hσ
        rcases hσ with hu | hv
        · rw [Language.mem_singleton] at hu; subst hu
          exact (hmem₁ b).mpr hb₁
        · rw [Language.mem_singleton] at hv; subst hv
          exact absurd haσ (not_mem_trace_of_treesOver hM₂
            (by rw [hlang₂]; exact (Language.mem_singleton _ _).mpr rfl)
            (c.not_mem_right_of_mem_left ha₁))
      · exact absurd (Or.inl ⟨hop, Or.inl ⟨ha₁, hb₂⟩⟩) hnot
      · exact absurd (Or.inl ⟨hop, Or.inr ⟨ha₂, hb₁⟩⟩) hnot
      · intro σ hσ
        rw [DeclareRule.satisfies_respondedExistence_iff]
        intro haσ
        rw [ProcessTree.language_binary_xor, hlang₁, hlang₂, Language.mem_add] at hσ
        rcases hσ with hu | hv
        · rw [Language.mem_singleton] at hu; subst hu
          exact absurd haσ (not_mem_trace_of_treesOver hM₁
            (by rw [hlang₁]; exact (Language.mem_singleton _ _).mpr rfl)
            (c.not_mem_left_of_mem_right ha₂))
        · rw [Language.mem_singleton] at hv; subst hv
          exact (hmem₂ b).mpr hb₂
    | loop =>
      rcases ha with ha₁ | ha₂ <;> rcases hb with hb₁ | hb₂
      · intro σ hσ
        rw [DeclareRule.satisfies_respondedExistence_iff]
        intro _
        rw [ProcessTree.language_binary_loop, hlang₁, Language.mem_mul] at hσ
        rcases hσ with ⟨_, hu, v, _, rfl⟩
        rw [Language.mem_singleton] at hu; subst hu
        exact List.mem_append_left v ((hmem₁ b).mpr hb₁)
      · exact absurd (Or.inr ⟨hop, ha₁, hb₂⟩) hnot
      · intro σ hσ
        rw [DeclareRule.satisfies_respondedExistence_iff]
        intro _
        rw [ProcessTree.language_binary_loop, hlang₁, Language.mem_mul] at hσ
        rcases hσ with ⟨_, hu, v, _, rfl⟩
        rw [Language.mem_singleton] at hu; subst hu
        exact List.mem_append_left v ((hmem₁ b).mpr hb₁)
      · intro σ hσ
        rw [DeclareRule.satisfies_respondedExistence_iff]
        intro haσ
        rw [ProcessTree.language_binary_loop, hlang₁, hlang₂, Language.mem_mul] at hσ
        rcases hσ with ⟨u, hu, v, hv, rfl⟩
        rw [Language.mem_singleton] at hu
        rw [hu] at haσ ⊢
        have ha₁ : a ∉ l₁ := not_mem_trace_of_treesOver hM₁
          (by rw [hlang₁]; exact (Language.mem_singleton _ _).mpr rfl)
          (c.not_mem_left_of_mem_right ha₂)
        rw [Language.mem_kstar] at hv
        rcases hv with ⟨L, rfl, hL⟩
        cases L with
        | nil =>
          simp only [List.flatten_nil, List.append_nil] at haσ
          exact absurd haσ ha₁
        | cons y ys =>
          have hmul := hL y List.mem_cons_self
          rw [Language.mem_mul] at hmul
          rcases hmul with ⟨_, h2, _, h1, rfl⟩
          rw [Language.mem_singleton] at h2 h1
          subst h2 h1
          simp [(hmem₂ b).mpr hb₂]
  · rintro (⟨hxor, hsp⟩ | ⟨hloop, ha₁, hb₂⟩)
    · exact cutViolates_respondedExistence_of_xor hxor hsp
    · exact cutViolates_respondedExistence_of_loop hloop ha₁ hb₂

/-! ### Master Soundness & Completeness Theorem for Tables 1 and 2 -/

/-- **Master Cut-Pruning Theorem (Tables 1 and 2, Section 5.2)**:
For every binary cut `c` and every active Declare rule `r` (with `r.activities ⊆ c.alphabet` and
distinct parameters for 2-activity rules), semantic constraint violation `CutViolates c r` holds
if and only if `CutTableRejects c r` marks the cell red in Table 1 or Table 2. -/
theorem cutViolates_iff_cutTableRejects {α : Type u} {c : BinaryCut α} {r : DeclareRule α}
    (hact : r.activities ⊆ c.alphabet) (hdist : r.DistinctParams) :
    CutViolates c r ↔ CutTableRejects c r := by
  cases r with
  | atMost a =>
    rw [DeclareRule.activities_atMost] at hact
    have ha : a ∈ c.alphabet := hact (Set.mem_singleton a)
    rw [cutTableRejects_atMost_iff]
    simp only [ha, true_and]
    exact cutViolates_atMost_iff ha
  | existence a =>
    rw [DeclareRule.activities_existence] at hact
    have ha : a ∈ c.alphabet := hact (Set.mem_singleton a)
    rw [cutTableRejects_existence_iff]
    simp only [ha, true_and]
    exact cutViolates_existence_iff ha
  | response a b =>
    rw [DeclareRule.activities_response] at hact
    rw [DeclareRule.distinctParams_response] at hdist
    exact cutViolates_response_iff (hact (Or.inl rfl)) (hact (Or.inr rfl)) hdist
  | precedence a b =>
    rw [DeclareRule.activities_precedence] at hact
    rw [DeclareRule.distinctParams_precedence] at hdist
    exact cutViolates_precedence_iff (hact (Or.inl rfl)) (hact (Or.inr rfl)) hdist
  | coExistence a b =>
    rw [DeclareRule.activities_coExistence] at hact
    exact cutViolates_coExistence_iff (hact (Or.inl rfl)) (hact (Or.inr rfl))
  | notCoExistence a b =>
    rw [DeclareRule.activities_notCoExistence] at hact
    rw [DeclareRule.distinctParams_notCoExistence] at hdist
    exact cutViolates_notCoExistence_iff (hact (Or.inl rfl)) (hact (Or.inr rfl)) hdist
  | notSuccession a b =>
    rw [DeclareRule.activities_notSuccession] at hact
    exact cutViolates_notSuccession_iff (hact (Or.inl rfl)) (hact (Or.inr rfl))
  | respondedExistence a b =>
    rw [DeclareRule.activities_respondedExistence] at hact
    exact cutViolates_respondedExistence_iff (hact (Or.inl rfl)) (hact (Or.inr rfl))

/-- Semantic candidate cut pruning (`pruneCuts`) agrees identically with the computable table
decision procedure `cutTableRejectsBool` whenever all rules in `R` have distinct parameters. -/
theorem pruneCuts_eq_tablePruneCuts {α : Type u} [DecidableEq α]
    (C : Set (BinaryCut α)) (R : Set (DeclareRule α))
    (hdist : ∀ r ∈ R, r.DistinctParams) :
    pruneCuts C R =
      {c ∈ C | ∀ r ∈ R, r.activities ⊆ c.alphabet → cutTableRejectsBool c r = false} := by
  ext c
  rw [mem_pruneCuts]
  simp only [Set.mem_ofPred_eq, and_congr_right_iff]
  intro _
  constructor <;> intro h r hr hact
  · have hnv := h r hr hact
    rw [cutViolates_iff_cutTableRejects hact (hdist r hr)] at hnv
    rw [← cutTableRejectsBool_eq_true_iff] at hnv
    cases hval : cutTableRejectsBool c r
    · rfl
    · exact absurd hval hnv
  · rw [cutViolates_iff_cutTableRejects hact (hdist r hr), ← cutTableRejectsBool_eq_true_iff]
    rw [h r hr hact]
    simp

end Papers.arxiv_2408_17326

end
