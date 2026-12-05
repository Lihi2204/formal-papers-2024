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

public import Papers.arxiv_2408_17326.CutPruning

import Cslib.Computability.Languages.Language
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Common

/-!
# Strict IMr Guarantees (Section 7, Open Challenges)

Formalizes the eight behavioral guarantees stated in Section 7 (lines 538–545) of
Ali Norouzifar, Marcus Dees, and Wil van der Aalst,
*Imposing Rules in Process Discovery: an Inductive Mining Approach* (`arXiv:2408.17326`)
for process trees discovered by the strict version of `IMr`, in which every recursive binary cut
survives rule-based pruning.

## Main definitions

- `Papers.arxiv_2408_17326.BaseCaseTree`, `Papers.arxiv_2408_17326.NonLoopingBaseCase`,
  `Papers.arxiv_2408_17326.MandatoryBaseCase`: standard single-activity and silent base cases
  of inductive mining.
- `Papers.arxiv_2408_17326.StrictIMrTreeWith`, `Papers.arxiv_2408_17326.StrictIMrTree`:
  inductive characterization of process trees whose binary cuts all survive strict rule pruning
  against a rule set `R`.
- `Papers.arxiv_2408_17326.ExistencePossible`, `Papers.arxiv_2408_17326.ResponsePossible`,
  `Papers.arxiv_2408_17326.PrecedencePossible`: modal trace-language possibility guarantees
  corresponding to Section 7, lines 539–541.

## Main results

- `Papers.arxiv_2408_17326.strictIMr_atMost` and
  `Papers.arxiv_2408_17326.strictIMr_atMost_of_nonLooping`: guarantee for `at-most(a)` (line 538).
- `Papers.arxiv_2408_17326.strictIMr_existence_possible` and
  `Papers.arxiv_2408_17326.strictIMr_existence_mandatory`: guarantees for `existence(a)`
  (line 539).
- `Papers.arxiv_2408_17326.strictIMr_response_possible`: guarantee for `response(a, b)`
  (line 540).
- `Papers.arxiv_2408_17326.strictIMr_precedence_possible`: guarantee for `precedence(a, b)`
  (line 541).
- `Papers.arxiv_2408_17326.strictIMr_coExistence_possible`: guarantee for `co-existence(a, b)`
  (line 542).
- `Papers.arxiv_2408_17326.strictIMr_notCoExistence`: guarantee for `not-co-existence(a, b)`
  (line 543).
- `Papers.arxiv_2408_17326.strictIMr_notSuccession`: guarantee for `not-succession(a, b)`
  (line 544).
- `Papers.arxiv_2408_17326.strictIMr_respondedExistence_possible`: guarantee for
  `responded-existence(a, b)` (line 545).
-/

public section

namespace Papers.arxiv_2408_17326

universe u

/-! ### Base Cases and Strict IMr Trees -/

/-- Standard empty and single-activity base cases produced by `checkBaseCase` in inductive
mining (`τ`, `a`, `×(a, τ)`, `↺(a, τ)`, `×(↺(a, τ), τ)`). -/
inductive BaseCaseTree {α : Type u} : ProcessTree α → Prop
  | tau : BaseCaseTree .tau
  | leaf (a : α) : BaseCaseTree (.leaf a)
  | optional (a : α) : BaseCaseTree (.binary .xor (.leaf a) .tau)
  | loop (a : α) : BaseCaseTree (.binary .loop (.leaf a) .tau)
  | optionalLoop (a : α) : BaseCaseTree (.binary .xor (.binary .loop (.leaf a) .tau) .tau)

/-- Non-looping single-activity base cases (`τ`, `a`, `×(a, τ)`), where each activity occurs at
most once per execution of the base case. -/
inductive NonLoopingBaseCase {α : Type u} : ProcessTree α → Prop
  | tau : NonLoopingBaseCase .tau
  | leaf (a : α) : NonLoopingBaseCase (.leaf a)
  | optional (a : α) : NonLoopingBaseCase (.binary .xor (.leaf a) .tau)

/-- Mandatory (non-optional) single-activity base cases (`τ`, `a`, `↺(a, τ)`), where any activity
present in the base case occurs in every trace of that base case. -/
inductive MandatoryBaseCase {α : Type u} : ProcessTree α → Prop
  | tau : MandatoryBaseCase .tau
  | leaf (a : α) : MandatoryBaseCase (.leaf a)
  | loop (a : α) : MandatoryBaseCase (.binary .loop (.leaf a) .tau)

/-- Every `NonLoopingBaseCase` is a `BaseCaseTree`. -/
theorem NonLoopingBaseCase.toBaseCaseTree {α : Type u} {M : ProcessTree α}
    (h : NonLoopingBaseCase M) : BaseCaseTree M := by
  cases h with
  | tau => exact .tau
  | leaf a => exact .leaf a
  | optional a => exact .optional a

/-- Every `MandatoryBaseCase` is a `BaseCaseTree`. -/
theorem MandatoryBaseCase.toBaseCaseTree {α : Type u} {M : ProcessTree α}
    (h : MandatoryBaseCase M) : BaseCaseTree M := by
  cases h with
  | tau => exact .tau
  | leaf a => exact .leaf a
  | loop a => exact .loop a

/-- Every `BaseCaseTree` has at most one activity in its alphabet. -/
theorem BaseCaseTree.activities_subsingleton {α : Type u} {M : ProcessTree α}
    (h : BaseCaseTree M) : M.activities.Subsingleton := by
  cases h <;> simp

/-- Process trees built recursively from base cases satisfying `Base` and disjoint binary cuts
that survive strict pruning against rule set `R` (Section 5 Algorithm 1 & Section 7 line 538). -/
inductive StrictIMrTreeWith {α : Type u} (Base : ProcessTree α → Prop)
    (R : Set (DeclareRule α)) : ProcessTree α → Prop
  | base {M : ProcessTree α} (hb : Base M) : StrictIMrTreeWith Base R M
  | cut (c : BinaryCut α) {M₁ M₂ : ProcessTree α}
      (hM₁ : M₁ ∈ ProcessTree.treesOver (c.left : Set α))
      (hM₂ : M₂ ∈ ProcessTree.treesOver (c.right : Set α))
      (hallow : ∀ r ∈ R, r.activities ⊆ c.alphabet → ¬ CutViolates c r)
      (h₁ : StrictIMrTreeWith Base R M₁)
      (h₂ : StrictIMrTreeWith Base R M₂) :
      StrictIMrTreeWith Base R (ProcessTree.binary c.op M₁ M₂)

/-- Process trees discovered by strict IMr under the full set of standard IM/IMbi base cases. -/
public abbrev StrictIMrTree {α : Type u} (R : Set (DeclareRule α))
    (M : ProcessTree α) : Prop :=
  StrictIMrTreeWith BaseCaseTree R M

/-- Monotonicity of `StrictIMrTreeWith` in the base-case class. -/
theorem StrictIMrTreeWith.mono_base {α : Type u} {B₁ B₂ : ProcessTree α → Prop}
    {R : Set (DeclareRule α)} {M : ProcessTree α} (hsub : ∀ T, B₁ T → B₂ T)
    (hM : StrictIMrTreeWith B₁ R M) : StrictIMrTreeWith B₂ R M := by
  induction hM with
  | base hb => exact .base (hsub _ hb)
  | cut c hM₁ hM₂ hallow _ _ ih₁ ih₂ => exact .cut c hM₁ hM₂ hallow ih₁ ih₂

/-! ### Modal Trace-Language Predicates (Section 7, lines 539–541) -/

/-- `ExistencePossible M a`: in every trace `σ ∈ φ(M)`, either `a` already occurs in `σ`, or
`a` can be inserted into `σ` (taking the `a`-branch of its optional base case) to produce a valid
trace in `φ(M)` ("in all traces, `a` can occur", line 539). -/
def ExistencePossible {α : Type u} (M : ProcessTree α) (a : α) : Prop :=
  ∀ σ ∈ M.language, a ∈ σ ∨ ∃ p s : List α, σ = p ++ s ∧ p ++ [a] ++ s ∈ M.language

/-- `ResponsePossible M a b`: whenever `a` occurs at position `i` of a trace `σ ∈ φ(M)`, the
prefix `σ.take (i + 1)` extends to a trace in `φ(M)` where `b` occurs after position `i`
("each time `a` occurs, `b` can occur after it", line 540). -/
def ResponsePossible {α : Type u} (M : ProcessTree α) (a b : α) : Prop :=
  ∀ σ ∈ M.language, ∀ (i : ℕ) (hi : i < σ.length), σ[i] = a →
    ∃ u : List α, σ.take (i + 1) ++ u ∈ M.language ∧ b ∈ u

/-- `PrecedencePossible M a b`: whenever `b` occurs at position `j` of a trace `σ ∈ φ(M)`, the
suffix `σ.drop j` can be preceded by a prefix containing `a` to form a trace in `φ(M)`
("each time `b` occurs, it is possible that `a` occurred before it", line 541). -/
def PrecedencePossible {α : Type u} (M : ProcessTree α) (a b : α) : Prop :=
  ∀ σ ∈ M.language, ∀ (j : ℕ) (hj : j < σ.length), σ[j] = b →
    ∃ p : List α, p ++ σ.drop j ∈ M.language ∧ a ∈ p

/-- Characterization of `ExistencePossible`. -/
theorem existencePossible_iff {α : Type u} {M : ProcessTree α} {a : α} :
    ExistencePossible M a ↔
      ∀ σ ∈ M.language, a ∈ σ ∨ ∃ p s : List α, σ = p ++ s ∧ p ++ [a] ++ s ∈ M.language := by
  rfl

/-- Characterization of `ResponsePossible`. -/
theorem responsePossible_iff {α : Type u} {M : ProcessTree α} {a b : α} :
    ResponsePossible M a b ↔
      ∀ σ ∈ M.language, ∀ (i : ℕ) (hi : i < σ.length), σ[i] = a →
        ∃ u : List α, σ.take (i + 1) ++ u ∈ M.language ∧ b ∈ u := by
  rfl

/-- Characterization of `PrecedencePossible`. -/
theorem precedencePossible_iff {α : Type u} {M : ProcessTree α} {a b : α} :
    PrecedencePossible M a b ↔
      ∀ σ ∈ M.language, ∀ (j : ℕ) (hj : j < σ.length), σ[j] = b →
        ∃ p : List α, p ++ σ.drop j ∈ M.language ∧ a ∈ p := by
  rfl

/-! ### Internal Induction Helpers for Loops and Interleavings -/

private theorem activities_binary_eq_alphabet {α : Type u} {c : BinaryCut α}
    {M₁ M₂ : ProcessTree α}
    (hM₁ : M₁ ∈ ProcessTree.treesOver (c.left : Set α))
    (hM₂ : M₂ ∈ ProcessTree.treesOver (c.right : Set α)) :
    (ProcessTree.binary c.op M₁ M₂).activities = c.alphabet := by
  ext x
  rw [ProcessTree.activities_binary, ProcessTree.mem_treesOver.mp hM₁,
    ProcessTree.mem_treesOver.mp hM₂, Set.mem_union, Finset.mem_coe, Finset.mem_coe,
    BinaryCut.mem_alphabet_iff]

private inductive InBinaryLoop {α : Type u} (L₁ L₂ : Language α) : List α → Prop
  | base {σ₁ : List α} (h₁ : σ₁ ∈ L₁) : InBinaryLoop L₁ L₂ σ₁
  | step {σ₁ σ₂ rest : List α} (h₁ : σ₁ ∈ L₁) (h₂ : σ₂ ∈ L₂)
      (hrest : InBinaryLoop L₁ L₂ rest) : InBinaryLoop L₁ L₂ (σ₁ ++ σ₂ ++ rest)

private theorem inBinaryLoop_of_kstar {α : Type u} {L₁ L₂ : Language α}
    {σ₁ : List α} (h₁ : σ₁ ∈ L₁) {L : List (List α)}
    (hL : ∀ y ∈ L, y ∈ L₂ * L₁) :
    InBinaryLoop L₁ L₂ (σ₁ ++ L.flatten) := by
  induction L generalizing σ₁ with
  | nil =>
    simp only [List.flatten_nil, List.append_nil]
    exact .base h₁
  | cons y ys ih =>
    have hy := hL y List.mem_cons_self
    rw [Language.mem_mul] at hy
    rcases hy with ⟨σ₂, hσ₂, σ₁', hσ₁', rfl⟩
    simp only [List.flatten_cons]
    have hrest := ih hσ₁' (fun z hz => hL z (List.mem_cons_of_mem _ hz))
    have hassoc : σ₁ ++ (σ₂ ++ σ₁' ++ ys.flatten) = σ₁ ++ σ₂ ++ (σ₁' ++ ys.flatten) := by
      simp [List.append_assoc]
    rw [hassoc]
    exact .step h₁ hσ₂ hrest

private theorem inBinaryLoop_to_mem {α : Type u} {L₁ L₂ : Language α} {σ : List α}
    (h : InBinaryLoop L₁ L₂ σ) : σ ∈ L₁ * KStar.kstar (L₂ * L₁) := by
  induction h with
  | base h₁ =>
    rw [Language.mem_mul]
    exact ⟨_, h₁, [], Language.nil_mem_kstar _, List.append_nil _⟩
  | @step σ₁ σ₂ rest h₁ h₂ _ ih =>
    rw [Language.mem_mul] at ih ⊢
    rcases ih with ⟨σ₁', hσ₁', v, hv, rfl⟩
    rw [Language.mem_kstar] at hv
    rcases hv with ⟨L, rfl, hL⟩
    refine ⟨σ₁, h₁, (σ₂ ++ σ₁') ++ L.flatten, ?_, by simp [List.append_assoc]⟩
    rw [Language.mem_kstar]
    refine ⟨(σ₂ ++ σ₁') :: L, by simp, ?_⟩
    intro y hy
    simp only [List.mem_cons] at hy
    rcases hy with rfl | hyL
    · exact Language.append_mem_mul h₂ hσ₁'
    · exact hL y hyL

private theorem mem_binary_loop_iff {α : Type u} {M₁ M₂ : ProcessTree α} {σ : List α} :
    σ ∈ (ProcessTree.binary .loop M₁ M₂).language ↔
      InBinaryLoop M₁.language M₂.language σ := by
  rw [ProcessTree.language_binary_loop]
  constructor
  · intro h
    rw [Language.mem_mul] at h
    rcases h with ⟨σ₁, h₁, v, hv, rfl⟩
    rw [Language.mem_kstar] at hv
    rcases hv with ⟨L, rfl, hL⟩
    exact inBinaryLoop_of_kstar h₁ hL
  · exact inBinaryLoop_to_mem

private theorem not_mem_of_not_mem_treesOver {α : Type u} {s : Finset α} {M : ProcessTree α}
    (hM : M ∈ ProcessTree.treesOver (s : Set α)) {σ : List α} (hσ : σ ∈ M.language)
    {x : α} (hx : x ∉ s) : x ∉ σ := by
  intro hmem
  have hact := ProcessTree.mem_activities_of_mem_language hσ hmem
  rw [ProcessTree.mem_treesOver] at hM
  rw [hM, Finset.mem_coe] at hact
  exact hx hact

private theorem exists_mem_of_treesOver {α : Type u} {s : Finset α} {M : ProcessTree α}
    (hM : M ∈ ProcessTree.treesOver (s : Set α)) {x : α} (hx : x ∈ s) :
    ∃ σ ∈ M.language, x ∈ σ := by
  rw [ProcessTree.mem_treesOver] at hM
  apply ProcessTree.exists_trace_mem_of_mem_activities
  rw [hM, Finset.mem_coe]
  exact hx

private theorem isInterleaving_insert_left {α : Type u} {a : α} {p₁ s₁ v w : List α}
    (h : IsInterleaving (p₁ ++ s₁) v w) :
    ∃ p s : List α, w = p ++ s ∧ IsInterleaving (p₁ ++ [a] ++ s₁) v (p ++ [a] ++ s) := by
  generalize hu : p₁ ++ s₁ = u at h
  induction h generalizing p₁ with
  | nil_nil =>
    have hp : p₁ = [] := by cases p₁ <;> simp at hu; rfl
    have hs : s₁ = [] := by subst hp; simpa using hu.symm
    subst hp hs
    exact ⟨[], [], rfl, .cons_left a .nil_nil⟩
  | @cons_left c u' v' w' h' ih =>
    cases p₁ with
    | nil =>
      simp only [List.nil_append] at hu
      subst hu
      exact ⟨[], c :: w', rfl, .cons_left a (.cons_left c h')⟩
    | cons x p₁' =>
      simp only [List.cons_append, List.cons.injEq] at hu
      rcases hu with ⟨rfl, rfl⟩
      rcases ih rfl with ⟨p, s, rfl, hres⟩
      exact ⟨x :: p, s, rfl, .cons_left x hres⟩
  | @cons_right d u' v' w' h' ih =>
    rcases ih hu with ⟨p, s, rfl, hres⟩
    exact ⟨d :: p, s, rfl, .cons_right d hres⟩

private theorem isInterleaving_split_at_left {α : Type u} {a : α} {u v w : List α}
    (h : IsInterleaving u v w) (hav : a ∉ v) {i : ℕ} (hi : i < w.length) (hwa : w[i] = a) :
    ∃ (k : ℕ) (hk : k < u.length), u[k] = a ∧
      ∃ v₁ v₂, v = v₁ ++ v₂ ∧
        IsInterleaving (u.take k) v₁ (w.take i) ∧
        IsInterleaving (u.drop (k + 1)) v₂ (w.drop (i + 1)) := by
  induction h generalizing i with
  | nil_nil => simp at hi
  | @cons_left c u' v' w' h' ih =>
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero] at hwa
      exact ⟨0, by simp, hwa, [], v', rfl, .nil_nil, h'⟩
    | succ i' =>
      simp only [List.getElem_cons_succ] at hwa
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi
      rcases ih hav hi hwa with ⟨k, hk, huk, v₁, v₂, rfl, hpre, hsuf⟩
      exact ⟨k + 1, by simp [hk], by simpa using huk, v₁, v₂, rfl,
        .cons_left c hpre, hsuf⟩
  | @cons_right d u' v' w' h' ih =>
    have hda : d ≠ a := fun hEq => hav (hEq ▸ List.mem_cons_self)
    have hav' : a ∉ v' := fun hm => hav (List.mem_cons_of_mem d hm)
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero] at hwa
      exact absurd hwa hda
    | succ i' =>
      simp only [List.getElem_cons_succ] at hwa
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi
      rcases ih hav' hi hwa with ⟨k, hk, huk, v₁, v₂, rfl, hpre, hsuf⟩
      exact ⟨k, hk, huk, d :: v₁, v₂, rfl, .cons_right d hpre, hsuf⟩

private theorem take_succ_eq_append_singleton {α : Type u} {l : List α} {i : ℕ}
    (hi : i < l.length) : l.take (i + 1) = l.take i ++ [l[i]] := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i' =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi
      rw [List.take_succ_cons, List.take_succ_cons, List.getElem_cons_succ, ih hi, List.cons_append]

private theorem drop_eq_cons_drop_succ {α : Type u} {l : List α} {i : ℕ}
    (hi : i < l.length) : l.drop i = l[i] :: l.drop (i + 1) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i' =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi
      rw [List.drop_succ_cons, List.drop_succ_cons, List.getElem_cons_succ, ih hi]

private theorem take_append_of_le {α : Type u} {u v : List α} {n : ℕ} (h : n ≤ u.length) :
    (u ++ v).take n = u.take n := by
  rw [List.take_append, Nat.sub_eq_zero_of_le h, List.take_zero, List.append_nil]

private theorem drop_append_of_le {α : Type u} {u v : List α} {n : ℕ} (h : n ≤ u.length) :
    (u ++ v).drop n = u.drop n ++ v := by
  rw [List.drop_append, Nat.sub_eq_zero_of_le h, List.drop_zero]

private theorem drop_append_of_ge {α : Type u} {u v : List α} {n : ℕ} (h : u.length ≤ n) :
    (u ++ v).drop n = v.drop (n - u.length) := by
  rw [List.drop_append, List.drop_eq_nil_of_le h, List.nil_append]

private theorem take_append_of_ge {α : Type u} {u v : List α} {n : ℕ} (h : u.length ≤ n) :
    (u ++ v).take n = u ++ v.take (n - u.length) := by
  rw [List.take_append, List.take_of_length_le h]

private theorem exists_mem_of_subtrace {α : Type u} {M₁ M₂ : ProcessTree α} {op : Operator}
    {σ₁ : List α} (h₁ : σ₁ ∈ M₁.language) :
    ∃ σ ∈ (ProcessTree.binary op M₁ M₂).language, ∀ x ∈ σ₁, x ∈ σ := by
  rcases M₂.exists_mem_language with ⟨σ₂, h₂⟩
  cases op with
  | seq =>
    exact ⟨σ₁ ++ σ₂, ProcessTree.mem_language_binary_seq h₁ h₂, fun x hx =>
      List.mem_append_left σ₂ hx⟩
  | xor => exact ⟨σ₁, ProcessTree.mem_language_binary_xor_left h₁, fun _ hx => hx⟩
  | par =>
    exact ⟨σ₁ ++ σ₂, ProcessTree.mem_language_binary_par h₁ h₂ (isInterleaving_append σ₁ σ₂),
      fun x hx => List.mem_append_left σ₂ hx⟩
  | loop => exact ⟨σ₁, ProcessTree.mem_language_binary_loop_zero h₁, fun _ hx => hx⟩

private theorem exists_mem_of_subtrace_right {α : Type u} {M₁ M₂ : ProcessTree α} {op : Operator}
    {σ₂ : List α} (h₂ : σ₂ ∈ M₂.language) :
    ∃ σ ∈ (ProcessTree.binary op M₁ M₂).language, ∀ x ∈ σ₂, x ∈ σ := by
  rcases M₁.exists_mem_language with ⟨σ₁, h₁⟩
  cases op with
  | seq =>
    exact ⟨σ₁ ++ σ₂, ProcessTree.mem_language_binary_seq h₁ h₂, fun x hx =>
      List.mem_append_right σ₁ hx⟩
  | xor => exact ⟨σ₂, ProcessTree.mem_language_binary_xor_right h₂, fun _ hx => hx⟩
  | par =>
    exact ⟨σ₁ ++ σ₂, ProcessTree.mem_language_binary_par h₁ h₂ (isInterleaving_append σ₁ σ₂),
      fun x hx => List.mem_append_right σ₁ hx⟩
  | loop =>
    exact ⟨σ₁ ++ σ₂ ++ σ₁, ProcessTree.mem_language_binary_loop_one h₁ h₂ h₁,
      fun x hx => by simp [hx]⟩

/-! ### Guarantee 1: `at-most(a)` (Section 7, line 538) -/

/-- Every non-looping base case satisfies `at-most(a)` on all traces. -/
theorem NonLoopingBaseCase.satisfies_atMost {α : Type u} {M : ProcessTree α}
    (hb : NonLoopingBaseCase M) (a : α) :
    ∀ σ ∈ M.language, (DeclareRule.atMost a).Satisfies σ := by
  cases hb with
  | tau =>
    intro σ hσ
    rw [ProcessTree.language_tau, Language.mem_one] at hσ
    subst hσ
    exact DeclareRule.satisfies_atMost_of_length_le_one (by simp) a
  | leaf b =>
    intro σ hσ
    rw [ProcessTree.language_leaf, Language.mem_singleton] at hσ
    subst hσ
    exact DeclareRule.satisfies_atMost_of_length_le_one (by simp) a
  | optional b =>
    intro σ hσ
    rw [ProcessTree.language_binary_xor, ProcessTree.language_leaf, ProcessTree.language_tau,
      Language.mem_add, Language.mem_singleton, Language.mem_one] at hσ
    rcases hσ with rfl | rfl <;>
      exact DeclareRule.satisfies_atMost_of_length_le_one (by simp) a

/-- **Section 7 Guarantee 1 (`at-most(a)`)**: in every strict-IMr tree for a rule set `R`
containing `at-most(a)` whose base cases satisfy `at-most(a)`, every trace contains `a` at most
once. -/
theorem strictIMr_atMost {α : Type u} {R : Set (DeclareRule α)} {a : α} {M : ProcessTree α}
    (hM : StrictIMrTreeWith
      (fun B => BaseCaseTree B ∧ ∀ σ ∈ B.language, (DeclareRule.atMost a).Satisfies σ) R M)
    (hr : DeclareRule.atMost a ∈ R) :
    ∀ σ ∈ M.language, (DeclareRule.atMost a).Satisfies σ := by
  induction hM with
  | base hb => exact hb.2
  | cut c hM₁ hM₂ hallow _ _ ih₁ ih₂ =>
    by_cases ha : a ∈ c.alphabet
    · have hnv := hallow (.atMost a) hr
        (by rw [DeclareRule.activities_atMost]; exact Set.singleton_subset_iff.mpr ha)
      have hne_loop : c.op ≠ .loop := fun hloop => hnv ((cutViolates_atMost_iff ha).mpr hloop)
      rw [BinaryCut.mem_alphabet_iff] at ha
      cases hop : c.op with
      | loop => exact absurd hop hne_loop
      | seq =>
        intro σ hσ
        rw [ProcessTree.language_binary_seq, Language.mem_mul] at hσ
        rcases hσ with ⟨u, hu, v, hv, rfl⟩
        rcases ha with ha₁ | ha₂
        · exact DeclareRule.satisfies_atMost_of_interleaving_absent (isInterleaving_append u v)
            (ih₁ u hu) (not_mem_of_not_mem_treesOver hM₂ hv (c.not_mem_right_of_mem_left ha₁))
        · exact DeclareRule.satisfies_atMost_of_interleaving_absent
            (isInterleaving_append_right v u) (ih₂ v hv)
            (not_mem_of_not_mem_treesOver hM₁ hu (c.not_mem_left_of_mem_right ha₂))
      | xor =>
        intro σ hσ
        rw [ProcessTree.language_binary_xor, Language.mem_add] at hσ
        rcases hσ with hu | hv
        · exact ih₁ σ hu
        · exact ih₂ σ hv
      | par =>
        intro σ hσ
        rw [ProcessTree.language_binary_par, mem_shuffleLang] at hσ
        rcases hσ with ⟨u, hu, v, hv, hint⟩
        rcases ha with ha₁ | ha₂
        · exact DeclareRule.satisfies_atMost_of_interleaving_absent hint (ih₁ u hu)
            (not_mem_of_not_mem_treesOver hM₂ hv (c.not_mem_right_of_mem_left ha₁))
        · exact DeclareRule.satisfies_atMost_of_interleaving_absent hint.symm (ih₂ v hv)
            (not_mem_of_not_mem_treesOver hM₁ hu (c.not_mem_left_of_mem_right ha₂))
    · intro σ hσ
      apply DeclareRule.satisfies_atMost_of_absent
      intro haσ
      have hact := ProcessTree.mem_activities_of_mem_language hσ haσ
      rw [activities_binary_eq_alphabet hM₁ hM₂] at hact
      exact ha hact

/-- Corollary of Guarantee 1 for `NonLoopingBaseCase`. -/
theorem strictIMr_atMost_of_nonLooping {α : Type u} {R : Set (DeclareRule α)} {a : α}
    {M : ProcessTree α} (hM : StrictIMrTreeWith NonLoopingBaseCase R M)
    (hr : DeclareRule.atMost a ∈ R) :
    ∀ σ ∈ M.language, (DeclareRule.atMost a).Satisfies σ :=
  strictIMr_atMost
    (hM.mono_base (fun _ hb => ⟨hb.toBaseCaseTree, hb.satisfies_atMost a⟩)) hr

/-! ### Guarantee 2: `existence(a)` (Section 7, line 539) -/

private theorem BaseCaseTree.existencePossible {α : Type u} {M : ProcessTree α}
    (hb : BaseCaseTree M) {a : α} (ha : a ∈ M.activities) :
    ExistencePossible M a := by
  cases hb with
  | tau => simp at ha
  | leaf b =>
    simp only [ProcessTree.activities_leaf, Set.mem_singleton_iff] at ha
    subst ha
    intro σ hσ
    rw [ProcessTree.language_leaf, Language.mem_singleton] at hσ
    subst hσ
    exact Or.inl List.mem_cons_self
  | optional b =>
    simp only [ProcessTree.activities_binary, ProcessTree.activities_leaf,
      ProcessTree.activities_tau, Set.union_empty, Set.mem_singleton_iff] at ha
    subst ha
    intro σ hσ
    rw [ProcessTree.language_binary_xor, ProcessTree.language_leaf, ProcessTree.language_tau,
      Language.mem_add, Language.mem_singleton, Language.mem_one] at hσ
    rcases hσ with rfl | rfl
    · exact Or.inl List.mem_cons_self
    · refine Or.inr ⟨[], [], rfl, ?_⟩
      simp only [List.nil_append, List.append_nil]
      exact ProcessTree.mem_language_binary_xor_left
        (by rw [ProcessTree.language_leaf, Language.mem_singleton])
  | loop b =>
    simp only [ProcessTree.activities_binary, ProcessTree.activities_leaf,
      ProcessTree.activities_tau, Set.union_empty, Set.mem_singleton_iff] at ha
    subst ha
    intro σ hσ
    rw [ProcessTree.language_binary_loop, ProcessTree.language_leaf, Language.mem_mul] at hσ
    rcases hσ with ⟨u, hu, _, _, rfl⟩
    rw [Language.mem_singleton] at hu
    subst hu
    exact Or.inl List.mem_cons_self
  | optionalLoop b =>
    simp only [ProcessTree.activities_binary, ProcessTree.activities_leaf,
      ProcessTree.activities_tau, Set.union_empty, Set.mem_singleton_iff] at ha
    subst ha
    intro σ hσ
    rw [ProcessTree.language_binary_xor, ProcessTree.language_tau, Language.mem_add,
      Language.mem_one] at hσ
    rcases hσ with hloop | rfl
    · rw [ProcessTree.language_binary_loop, ProcessTree.language_leaf, Language.mem_mul] at hloop
      rcases hloop with ⟨u, hu, _, _, rfl⟩
      rw [Language.mem_singleton] at hu
      subst hu
      exact Or.inl List.mem_cons_self
    · refine Or.inr ⟨[], [], rfl, ?_⟩
      simp only [List.nil_append, List.append_nil]
      exact ProcessTree.mem_language_binary_xor_left
        (ProcessTree.mem_language_binary_loop_zero
          (by rw [ProcessTree.language_leaf, Language.mem_singleton]))

/-- **Section 7 Guarantee 2 (`existence(a)`, possibility form)**: in every strict-IMr tree for a
rule set `R` containing `existence(a)` with `a ∈ M.activities`, in every trace `σ ∈ φ(M)`, `a`
can occur (either `a ∈ σ` or `a` can be inserted into `σ` to yield a trace in `φ(M)`). -/
theorem strictIMr_existence_possible {α : Type u} {R : Set (DeclareRule α)} {a : α}
    {M : ProcessTree α} (hM : StrictIMrTree R M) (hr : DeclareRule.existence a ∈ R)
    (ha : a ∈ M.activities) : ExistencePossible M a := by
  induction hM with
  | base hb => exact hb.existencePossible ha
  | cut c hM₁ hM₂ hallow _ _ ih₁ ih₂ =>
    have ha_c : a ∈ c.alphabet := by rwa [activities_binary_eq_alphabet hM₁ hM₂] at ha
    have hnv := hallow (.existence a) hr
      (by rw [DeclareRule.activities_existence]; exact Set.singleton_subset_iff.mpr ha_c)
    rw [cutViolates_existence_iff ha_c] at hnv
    push Not at hnv
    rcases hnv with ⟨hne_xor, hnot_loop_r⟩
    cases hop : c.op with
    | xor => exact absurd hop hne_xor
    | seq =>
      intro σ hσ
      rw [ProcessTree.language_binary_seq, Language.mem_mul] at hσ
      rcases hσ with ⟨u, hu, v, hv, rfl⟩
      rcases BinaryCut.mem_alphabet_iff.mp ha_c with ha₁ | ha₂
      · rcases ih₁ (by rw [ProcessTree.mem_treesOver.mp hM₁]; exact ha₁) u hu with
          hmem | ⟨p, s, rfl, hins⟩
        · exact Or.inl (List.mem_append_left v hmem)
        · exact Or.inr ⟨p, s ++ v, by simp [List.append_assoc], by
            simpa [List.append_assoc] using ProcessTree.mem_language_binary_seq hins hv⟩
      · rcases ih₂ (by rw [ProcessTree.mem_treesOver.mp hM₂]; exact ha₂) v hv with
          hmem | ⟨p, s, rfl, hins⟩
        · exact Or.inl (List.mem_append_right u hmem)
        · exact Or.inr ⟨u ++ p, s, by simp [List.append_assoc], by
            simpa [List.append_assoc] using ProcessTree.mem_language_binary_seq hu hins⟩
    | par =>
      intro σ hσ
      rw [ProcessTree.language_binary_par, mem_shuffleLang] at hσ
      rcases hσ with ⟨u, hu, v, hv, hint⟩
      rcases BinaryCut.mem_alphabet_iff.mp ha_c with ha₁ | ha₂
      · rcases ih₁ (by rw [ProcessTree.mem_treesOver.mp hM₁]; exact ha₁) u hu with
          hmem | ⟨p₁, s₁, rfl, hins⟩
        · exact Or.inl ((hint.mem_iff a).mpr (Or.inl hmem))
        · rcases isInterleaving_insert_left (a := a) hint with ⟨p, s, rfl, hint'⟩
          exact Or.inr ⟨p, s, rfl, ProcessTree.mem_language_binary_par hins hv hint'⟩
      · rcases ih₂ (by rw [ProcessTree.mem_treesOver.mp hM₂]; exact ha₂) v hv with
          hmem | ⟨p₂, s₂, rfl, hins⟩
        · exact Or.inl ((hint.mem_iff a).mpr (Or.inr hmem))
        · rcases isInterleaving_insert_left (a := a) hint.symm with ⟨p, s, rfl, hint'⟩
          exact Or.inr ⟨p, s, rfl, ProcessTree.mem_language_binary_par hu hins hint'.symm⟩
    | loop =>
      have ha₁ : a ∈ c.left := (BinaryCut.mem_alphabet_iff.mp ha_c).resolve_right (hnot_loop_r hop)
      intro σ hσ
      rw [ProcessTree.language_binary_loop, Language.mem_mul] at hσ
      rcases hσ with ⟨u, hu, v, hv, rfl⟩
      rcases ih₁ (by rw [ProcessTree.mem_treesOver.mp hM₁]; exact ha₁) u hu with
        hmem | ⟨p, s, rfl, hins⟩
      · exact Or.inl (List.mem_append_left v hmem)
      · refine Or.inr ⟨p, s ++ v, by simp [List.append_assoc], ?_⟩
        rw [ProcessTree.language_binary_loop, Language.mem_mul]
        exact ⟨p ++ [a] ++ s, hins, v, hv, by simp [List.append_assoc]⟩

/-- **Section 7 Guarantee 2 (`existence(a)`, mandatory-base-case form)**: when base cases are
non-optional (`MandatoryBaseCase`), `a` occurs in every trace of `M`. -/
theorem strictIMr_existence_mandatory {α : Type u} {R : Set (DeclareRule α)} {a : α}
    {M : ProcessTree α} (hM : StrictIMrTreeWith MandatoryBaseCase R M)
    (hr : DeclareRule.existence a ∈ R) (ha : a ∈ M.activities) :
    ∀ σ ∈ M.language, (DeclareRule.existence a).Satisfies σ := by
  induction hM with
  | base hb =>
    cases hb with
    | tau => simp at ha
    | leaf b =>
      simp only [ProcessTree.activities_leaf, Set.mem_singleton_iff] at ha
      subst ha
      intro σ hσ
      rw [ProcessTree.language_leaf, Language.mem_singleton] at hσ
      subst hσ
      exact DeclareRule.satisfies_existence_iff.mpr List.mem_cons_self
    | loop b =>
      simp only [ProcessTree.activities_binary, ProcessTree.activities_leaf,
        ProcessTree.activities_tau, Set.union_empty, Set.mem_singleton_iff] at ha
      subst ha
      intro σ hσ
      rw [ProcessTree.language_binary_loop, ProcessTree.language_leaf, Language.mem_mul] at hσ
      rcases hσ with ⟨u, hu, _, _, rfl⟩
      rw [Language.mem_singleton] at hu
      subst hu
      exact DeclareRule.satisfies_existence_iff.mpr List.mem_cons_self
  | cut c hM₁ hM₂ hallow _ _ ih₁ ih₂ =>
    have ha_c : a ∈ c.alphabet := by rwa [activities_binary_eq_alphabet hM₁ hM₂] at ha
    have hnv := hallow (.existence a) hr
      (by rw [DeclareRule.activities_existence]; exact Set.singleton_subset_iff.mpr ha_c)
    rw [cutViolates_existence_iff ha_c] at hnv
    push Not at hnv
    rcases hnv with ⟨hne_xor, hnot_loop_r⟩
    cases hop : c.op with
    | xor => exact absurd hop hne_xor
    | seq =>
      intro σ hσ
      rw [DeclareRule.satisfies_existence_iff]
      rw [ProcessTree.language_binary_seq, Language.mem_mul] at hσ
      rcases hσ with ⟨u, hu, v, hv, rfl⟩
      rcases BinaryCut.mem_alphabet_iff.mp ha_c with ha₁ | ha₂
      · exact List.mem_append_left v (DeclareRule.satisfies_existence_iff.mp
          (ih₁ (by rw [ProcessTree.mem_treesOver.mp hM₁]; exact ha₁) u hu))
      · exact List.mem_append_right u (DeclareRule.satisfies_existence_iff.mp
          (ih₂ (by rw [ProcessTree.mem_treesOver.mp hM₂]; exact ha₂) v hv))
    | par =>
      intro σ hσ
      rw [DeclareRule.satisfies_existence_iff]
      rw [ProcessTree.language_binary_par, mem_shuffleLang] at hσ
      rcases hσ with ⟨u, hu, v, hv, hint⟩
      rw [hint.mem_iff]
      rcases BinaryCut.mem_alphabet_iff.mp ha_c with ha₁ | ha₂
      · exact Or.inl (DeclareRule.satisfies_existence_iff.mp
          (ih₁ (by rw [ProcessTree.mem_treesOver.mp hM₁]; exact ha₁) u hu))
      · exact Or.inr (DeclareRule.satisfies_existence_iff.mp
          (ih₂ (by rw [ProcessTree.mem_treesOver.mp hM₂]; exact ha₂) v hv))
    | loop =>
      have ha₁ : a ∈ c.left := (BinaryCut.mem_alphabet_iff.mp ha_c).resolve_right (hnot_loop_r hop)
      intro σ hσ
      rw [DeclareRule.satisfies_existence_iff]
      rw [ProcessTree.language_binary_loop, Language.mem_mul] at hσ
      rcases hσ with ⟨u, hu, v, _, rfl⟩
      exact List.mem_append_left v (DeclareRule.satisfies_existence_iff.mp
        (ih₁ (by rw [ProcessTree.mem_treesOver.mp hM₁]; exact ha₁) u hu))

/-! ### Preservation Lemmas for `ResponsePossible` and `PrecedencePossible` -/

private theorem responsePossible_loop_rest_step {α : Type u} {M₁ M₂ : ProcessTree α}
    {a b : α} {σ₁ σ₂ rest : List α} {i : ℕ}
    (h₁ : σ₁ ∈ M₁.language) (h₂ : σ₂ ∈ M₂.language)
    (ih : ∀ (k : ℕ) (hk : k < rest.length), rest[k] = a →
      ∃ u : List α, rest.take (k + 1) ++ u ∈ (ProcessTree.binary .loop M₁ M₂).language ∧ b ∈ u)
    (hi : i < (σ₁ ++ σ₂ ++ rest).length) (hge₂ : (σ₁ ++ σ₂).length ≤ i)
    (hia : (σ₁ ++ σ₂ ++ rest)[i] = a) :
    ∃ u : List α,
      (σ₁ ++ σ₂ ++ rest).take (i + 1) ++ u ∈ (ProcessTree.binary .loop M₁ M₂).language ∧
      b ∈ u := by
  have hlt_r : i - (σ₁ ++ σ₂).length < rest.length := by
    rw [List.length_append] at hi; omega
  rw [List.getElem_append_right hge₂] at hia
  rcases ih (i - (σ₁ ++ σ₂).length) hlt_r hia with ⟨u', hu', hbu'⟩
  refine ⟨u', ?_, hbu'⟩
  rw [take_append_of_ge (by omega), List.append_assoc]
  have hsub : i + 1 - (σ₁ ++ σ₂).length = i - (σ₁ ++ σ₂).length + 1 := by omega
  rw [hsub, mem_binary_loop_iff]
  rw [mem_binary_loop_iff] at hu'
  exact .step h₁ h₂ hu'

private theorem precedencePossible_loop_rest_step {α : Type u} {M₁ M₂ : ProcessTree α}
    {a b : α} {σ₁ σ₂ rest : List α} {j : ℕ}
    (ih : ∀ (k : ℕ) (hk : k < rest.length), rest[k] = b →
      ∃ p : List α, p ++ rest.drop k ∈ (ProcessTree.binary .loop M₁ M₂).language ∧ a ∈ p)
    (hj : j < (σ₁ ++ σ₂ ++ rest).length) (hge₂ : (σ₁ ++ σ₂).length ≤ j)
    (hjb : (σ₁ ++ σ₂ ++ rest)[j] = b) :
    ∃ p : List α,
      p ++ (σ₁ ++ σ₂ ++ rest).drop j ∈ (ProcessTree.binary .loop M₁ M₂).language ∧
      a ∈ p := by
  have hlt_r : j - (σ₁ ++ σ₂).length < rest.length := by
    rw [List.length_append] at hj; omega
  rw [List.getElem_append_right hge₂] at hjb
  rcases ih (j - (σ₁ ++ σ₂).length) hlt_r hjb with ⟨p, hp, hap⟩
  exact ⟨p, by rw [drop_append_of_ge hge₂]; exact hp, hap⟩

private theorem responsePossible_lift_same_left {α : Type u} {op : Operator}
    {M₁ M₂ : ProcessTree α} {a b : α}
    (ha₂ : a ∉ M₂.activities) (ih₁ : ResponsePossible M₁ a b) :
    ResponsePossible (ProcessTree.binary op M₁ M₂) a b := by
  have hnot₂ : ∀ v ∈ M₂.language, a ∉ v := fun v hv ham =>
    ha₂ (ProcessTree.mem_activities_of_mem_language hv ham)
  cases op with
  | seq =>
    intro σ hσ i hi hia
    rw [ProcessTree.language_binary_seq, Language.mem_mul] at hσ
    rcases hσ with ⟨u, hu, v, hv, rfl⟩
    have hiu : i < u.length := by
      by_contra hge
      have hge' : u.length ≤ i := Nat.le_of_not_lt hge
      have hiv : i - u.length < v.length := by simp at hi; omega
      rw [List.getElem_append_right hge'] at hia
      exact hnot₂ v hv (hia ▸ List.getElem_mem hiv)
    rw [List.getElem_append_left hiu] at hia
    rcases ih₁ u hu i hiu hia with ⟨u', hu', hbu'⟩
    refine ⟨u' ++ v, ?_, List.mem_append_left v hbu'⟩
    rw [take_append_of_le (Nat.succ_le_of_lt hiu), ← List.append_assoc]
    exact ProcessTree.mem_language_binary_seq hu' hv
  | xor =>
    intro σ hσ i hi hia
    rw [ProcessTree.language_binary_xor, Language.mem_add] at hσ
    rcases hσ with hu | hv
    · rcases ih₁ σ hu i hi hia with ⟨u', hu', hbu'⟩
      exact ⟨u', ProcessTree.mem_language_binary_xor_left hu', hbu'⟩
    · exact absurd (hia ▸ List.getElem_mem hi) (hnot₂ σ hv)
  | par =>
    intro σ hσ i hi hia
    rw [ProcessTree.language_binary_par, mem_shuffleLang] at hσ
    rcases hσ with ⟨u, hu, v, hv, hint⟩
    rcases isInterleaving_split_at_left hint (hnot₂ v hv) hi hia with
      ⟨k, hk, huk, v₁, v₂, rfl, hpre, _⟩
    rcases ih₁ u hu k hk huk with ⟨u', hu', hbu'⟩
    refine ⟨u' ++ v₂, ?_, List.mem_append_left v₂ hbu'⟩
    have hpre' : IsInterleaving (u.take (k + 1)) v₁ (σ.take (i + 1)) := by
      rw [take_succ_eq_append_singleton hk, take_succ_eq_append_singleton hi, huk, hia]
      simpa using hpre.append (.cons_left a .nil_nil)
    exact ProcessTree.mem_language_binary_par hu' hv
      (hpre'.append (isInterleaving_append u' v₂))
  | loop =>
    intro σ hσ
    rw [mem_binary_loop_iff] at hσ
    induction hσ with
    | base h₁ =>
      intro i hi hia
      rcases ih₁ _ h₁ i hi hia with ⟨u', hu', hbu'⟩
      exact ⟨u', ProcessTree.mem_language_binary_loop_zero hu', hbu'⟩
    | @step σ₁ σ₂ rest h₁ h₂ _ ih =>
      intro i hi hia
      by_cases hi₁ : i < σ₁.length
      · have hi₁₂ : i < (σ₁ ++ σ₂).length := by rw [List.length_append]; omega
        rw [List.getElem_append_left hi₁₂, List.getElem_append_left hi₁] at hia
        rcases ih₁ σ₁ h₁ i hi₁ hia with ⟨u', hu', hbu'⟩
        refine ⟨u', ?_, hbu'⟩
        rw [take_append_of_le (Nat.succ_le_of_lt hi₁₂), take_append_of_le (Nat.succ_le_of_lt hi₁)]
        exact ProcessTree.mem_language_binary_loop_zero hu'
      · have hge₁ : σ₁.length ≤ i := Nat.le_of_not_lt hi₁
        by_cases hi₂ : i < (σ₁ ++ σ₂).length
        · rw [List.getElem_append_left hi₂, List.getElem_append_right hge₁] at hia
          have hlt₂ : i - σ₁.length < σ₂.length := by rw [List.length_append] at hi₂; omega
          exact absurd (hia ▸ List.getElem_mem hlt₂) (hnot₂ σ₂ h₂)
        · have hge₂ : (σ₁ ++ σ₂).length ≤ i := Nat.le_of_not_lt hi₂
          exact responsePossible_loop_rest_step h₁ h₂ ih hi hge₂ hia

private theorem responsePossible_lift_same_right {α : Type u} {op : Operator}
    {M₁ M₂ : ProcessTree α} {a b : α}
    (ha₁ : a ∉ M₁.activities) (ih₂ : ResponsePossible M₂ a b) :
    ResponsePossible (ProcessTree.binary op M₁ M₂) a b := by
  have hnot₁ : ∀ u ∈ M₁.language, a ∉ u := fun u hu ham =>
    ha₁ (ProcessTree.mem_activities_of_mem_language hu ham)
  cases op with
  | seq =>
    intro σ hσ i hi hia
    rw [ProcessTree.language_binary_seq, Language.mem_mul] at hσ
    rcases hσ with ⟨u, hu, v, hv, rfl⟩
    have hge : u.length ≤ i := by
      by_contra hlt
      have hiu : i < u.length := Nat.lt_of_not_le hlt
      rw [List.getElem_append_left hiu] at hia
      exact hnot₁ u hu (hia ▸ List.getElem_mem hiu)
    have hiv : i - u.length < v.length := by simp at hi; omega
    rw [List.getElem_append_right hge] at hia
    rcases ih₂ v hv (i - u.length) hiv hia with ⟨u', hu', hbu'⟩
    refine ⟨u', ?_, hbu'⟩
    rw [take_append_of_ge (by omega), List.append_assoc]
    have hsub : i + 1 - u.length = i - u.length + 1 := by omega
    rw [hsub]
    exact ProcessTree.mem_language_binary_seq hu hu'
  | xor =>
    intro σ hσ i hi hia
    rw [ProcessTree.language_binary_xor, Language.mem_add] at hσ
    rcases hσ with hu | hv
    · exact absurd (hia ▸ List.getElem_mem hi) (hnot₁ σ hu)
    · rcases ih₂ σ hv i hi hia with ⟨u', hu', hbu'⟩
      exact ⟨u', ProcessTree.mem_language_binary_xor_right hu', hbu'⟩
  | par =>
    intro σ hσ i hi hia
    rw [ProcessTree.language_binary_par, mem_shuffleLang] at hσ
    rcases hσ with ⟨u, hu, v, hv, hint⟩
    rcases isInterleaving_split_at_left hint.symm (hnot₁ u hu) hi hia with
      ⟨k, hk, hvk, u₁, u₂, rfl, hpre, _⟩
    rcases ih₂ v hv k hk hvk with ⟨v', hv', hbv'⟩
    refine ⟨v' ++ u₂, ?_, List.mem_append_left u₂ hbv'⟩
    have hpre' : IsInterleaving (v.take (k + 1)) u₁ (σ.take (i + 1)) := by
      rw [take_succ_eq_append_singleton hk, take_succ_eq_append_singleton hi, hvk, hia]
      simpa using hpre.append (.cons_left a .nil_nil)
    exact ProcessTree.mem_language_binary_par hu hv'
      (hpre'.append (isInterleaving_append v' u₂)).symm
  | loop =>
    intro σ hσ
    rw [mem_binary_loop_iff] at hσ
    induction hσ with
    | base h₁ =>
      intro i hi hia
      exact absurd (hia ▸ List.getElem_mem hi) (hnot₁ _ h₁)
    | @step σ₁ σ₂ rest h₁ h₂ _ ih =>
      intro i hi hia
      by_cases hi₁ : i < σ₁.length
      · have hi₁₂ : i < (σ₁ ++ σ₂).length := by rw [List.length_append]; omega
        rw [List.getElem_append_left hi₁₂, List.getElem_append_left hi₁] at hia
        exact absurd (hia ▸ List.getElem_mem hi₁) (hnot₁ σ₁ h₁)
      · have hge₁ : σ₁.length ≤ i := Nat.le_of_not_lt hi₁
        by_cases hi₂ : i < (σ₁ ++ σ₂).length
        · have hlt₂ : i - σ₁.length < σ₂.length := by rw [List.length_append] at hi₂; omega
          rw [List.getElem_append_left hi₂, List.getElem_append_right hge₁] at hia
          rcases ih₂ σ₂ h₂ (i - σ₁.length) hlt₂ hia with ⟨u₂, hu₂, hbu₂⟩
          rcases M₁.exists_mem_language with ⟨σ₁', h₁'⟩
          refine ⟨u₂ ++ σ₁', ?_, List.mem_append_left σ₁' hbu₂⟩
          rw [take_append_of_le (Nat.succ_le_of_lt hi₂), take_append_of_ge (by omega)]
          have hsub : i + 1 - σ₁.length = i - σ₁.length + 1 := by omega
          rw [hsub]
          have hassoc : σ₁ ++ σ₂.take (i - σ₁.length + 1) ++ (u₂ ++ σ₁') =
              σ₁ ++ (σ₂.take (i - σ₁.length + 1) ++ u₂) ++ σ₁' := by simp [List.append_assoc]
          rw [hassoc]
          exact ProcessTree.mem_language_binary_loop_one h₁ hu₂ h₁'
        · have hge₂ : (σ₁ ++ σ₂).length ≤ i := Nat.le_of_not_lt hi₂
          exact responsePossible_loop_rest_step h₁ h₂ ih hi hge₂ hia

private theorem precedencePossible_lift_same_left {α : Type u} {op : Operator}
    {M₁ M₂ : ProcessTree α} {a b : α}
    (hb₂ : b ∉ M₂.activities) (ih₁ : PrecedencePossible M₁ a b) :
    PrecedencePossible (ProcessTree.binary op M₁ M₂) a b := by
  have hnot₂ : ∀ v ∈ M₂.language, b ∉ v := fun v hv hbm =>
    hb₂ (ProcessTree.mem_activities_of_mem_language hv hbm)
  cases op with
  | seq =>
    intro σ hσ j hj hjb
    rw [ProcessTree.language_binary_seq, Language.mem_mul] at hσ
    rcases hσ with ⟨u, hu, v, hv, rfl⟩
    have hju : j < u.length := by
      by_contra hge
      have hge' : u.length ≤ j := Nat.le_of_not_lt hge
      have hjv : j - u.length < v.length := by simp at hj; omega
      rw [List.getElem_append_right hge'] at hjb
      exact hnot₂ v hv (hjb ▸ List.getElem_mem hjv)
    rw [List.getElem_append_left hju] at hjb
    rcases ih₁ u hu j hju hjb with ⟨p₁, hp₁, hap₁⟩
    refine ⟨p₁, ?_, hap₁⟩
    rw [drop_append_of_le (Nat.le_of_lt hju), ← List.append_assoc]
    exact ProcessTree.mem_language_binary_seq hp₁ hv
  | xor =>
    intro σ hσ j hj hjb
    rw [ProcessTree.language_binary_xor, Language.mem_add] at hσ
    rcases hσ with hu | hv
    · rcases ih₁ σ hu j hj hjb with ⟨p₁, hp₁, hap₁⟩
      exact ⟨p₁, ProcessTree.mem_language_binary_xor_left hp₁, hap₁⟩
    · exact absurd (hjb ▸ List.getElem_mem hj) (hnot₂ σ hv)
  | par =>
    intro σ hσ j hj hjb
    rw [ProcessTree.language_binary_par, mem_shuffleLang] at hσ
    rcases hσ with ⟨u, hu, v, hv, hint⟩
    rcases isInterleaving_split_at_left hint (hnot₂ v hv) hj hjb with
      ⟨k, hk, huk, v₁, v₂, rfl, _, hsuf⟩
    rcases ih₁ u hu k hk huk with ⟨p₁, hp₁, hap₁⟩
    refine ⟨v₁ ++ p₁, ?_, List.mem_append_right v₁ hap₁⟩
    have hsuf' : IsInterleaving (u.drop k) v₂ (σ.drop j) := by
      rw [drop_eq_cons_drop_succ hk, drop_eq_cons_drop_succ hj, huk, hjb]
      exact .cons_left b hsuf
    exact ProcessTree.mem_language_binary_par hp₁ hv
      ((isInterleaving_append_right p₁ v₁).append hsuf')
  | loop =>
    intro σ hσ
    rw [mem_binary_loop_iff] at hσ
    induction hσ with
    | base h₁ =>
      intro j hj hjb
      rcases ih₁ _ h₁ j hj hjb with ⟨p₁, hp₁, hap₁⟩
      exact ⟨p₁, ProcessTree.mem_language_binary_loop_zero hp₁, hap₁⟩
    | @step σ₁ σ₂ rest h₁ h₂ hrest ih =>
      intro j hj hjb
      by_cases hj₁ : j < σ₁.length
      · have hj₁₂ : j < (σ₁ ++ σ₂).length := by rw [List.length_append]; omega
        rw [List.getElem_append_left hj₁₂, List.getElem_append_left hj₁] at hjb
        rcases ih₁ σ₁ h₁ j hj₁ hjb with ⟨p₁, hp₁, hap₁⟩
        refine ⟨p₁, ?_, hap₁⟩
        rw [drop_append_of_le (Nat.le_of_lt hj₁₂), drop_append_of_le (Nat.le_of_lt hj₁),
          mem_binary_loop_iff]
        have hassoc : p₁ ++ (σ₁.drop j ++ σ₂ ++ rest) = (p₁ ++ σ₁.drop j) ++ σ₂ ++ rest := by
          simp [List.append_assoc]
        rw [hassoc]
        exact .step hp₁ h₂ hrest
      · have hge₁ : σ₁.length ≤ j := Nat.le_of_not_lt hj₁
        by_cases hj₂ : j < (σ₁ ++ σ₂).length
        · have hlt₂ : j - σ₁.length < σ₂.length := by rw [List.length_append] at hj₂; omega
          rw [List.getElem_append_left hj₂, List.getElem_append_right hge₁] at hjb
          exact absurd (hjb ▸ List.getElem_mem hlt₂) (hnot₂ σ₂ h₂)
        · have hge₂ : (σ₁ ++ σ₂).length ≤ j := Nat.le_of_not_lt hj₂
          exact precedencePossible_loop_rest_step ih hj hge₂ hjb

private theorem precedencePossible_lift_same_right {α : Type u} {op : Operator}
    {M₁ M₂ : ProcessTree α} {a b : α}
    (hb₁ : b ∉ M₁.activities) (ih₂ : PrecedencePossible M₂ a b) :
    PrecedencePossible (ProcessTree.binary op M₁ M₂) a b := by
  have hnot₁ : ∀ u ∈ M₁.language, b ∉ u := fun u hu hbm =>
    hb₁ (ProcessTree.mem_activities_of_mem_language hu hbm)
  cases op with
  | seq =>
    intro σ hσ j hj hjb
    rw [ProcessTree.language_binary_seq, Language.mem_mul] at hσ
    rcases hσ with ⟨u, hu, v, hv, rfl⟩
    have hge : u.length ≤ j := by
      by_contra hlt
      have hju : j < u.length := Nat.lt_of_not_le hlt
      rw [List.getElem_append_left hju] at hjb
      exact hnot₁ u hu (hjb ▸ List.getElem_mem hju)
    have hjv : j - u.length < v.length := by simp at hj; omega
    rw [List.getElem_append_right hge] at hjb
    rcases ih₂ v hv (j - u.length) hjv hjb with ⟨p₂, hp₂, hap₂⟩
    refine ⟨u ++ p₂, ?_, List.mem_append_right u hap₂⟩
    rw [drop_append_of_ge hge, List.append_assoc]
    exact ProcessTree.mem_language_binary_seq hu hp₂
  | xor =>
    intro σ hσ j hj hjb
    rw [ProcessTree.language_binary_xor, Language.mem_add] at hσ
    rcases hσ with hu | hv
    · exact absurd (hjb ▸ List.getElem_mem hj) (hnot₁ σ hu)
    · rcases ih₂ σ hv j hj hjb with ⟨p₂, hp₂, hap₂⟩
      exact ⟨p₂, ProcessTree.mem_language_binary_xor_right hp₂, hap₂⟩
  | par =>
    intro σ hσ j hj hjb
    rw [ProcessTree.language_binary_par, mem_shuffleLang] at hσ
    rcases hσ with ⟨u, hu, v, hv, hint⟩
    rcases isInterleaving_split_at_left hint.symm (hnot₁ u hu) hj hjb with
      ⟨k, hk, hvk, u₁, u₂, rfl, _, hsuf⟩
    rcases ih₂ v hv k hk hvk with ⟨p₂, hp₂, hap₂⟩
    refine ⟨u₁ ++ p₂, ?_, List.mem_append_right u₁ hap₂⟩
    have hsuf' : IsInterleaving (v.drop k) u₂ (σ.drop j) := by
      rw [drop_eq_cons_drop_succ hk, drop_eq_cons_drop_succ hj, hvk, hjb]
      exact .cons_left b hsuf
    exact ProcessTree.mem_language_binary_par hu hp₂
      ((isInterleaving_append_right p₂ u₁).append hsuf').symm
  | loop =>
    intro σ hσ
    rw [mem_binary_loop_iff] at hσ
    induction hσ with
    | base h₁ =>
      intro j hj hjb
      exact absurd (hjb ▸ List.getElem_mem hj) (hnot₁ _ h₁)
    | @step σ₁ σ₂ rest h₁ h₂ hrest ih =>
      intro j hj hjb
      by_cases hj₁ : j < σ₁.length
      · have hj₁₂ : j < (σ₁ ++ σ₂).length := by rw [List.length_append]; omega
        rw [List.getElem_append_left hj₁₂, List.getElem_append_left hj₁] at hjb
        exact absurd (hjb ▸ List.getElem_mem hj₁) (hnot₁ σ₁ h₁)
      · have hge₁ : σ₁.length ≤ j := Nat.le_of_not_lt hj₁
        by_cases hj₂ : j < (σ₁ ++ σ₂).length
        · have hlt₂ : j - σ₁.length < σ₂.length := by rw [List.length_append] at hj₂; omega
          rw [List.getElem_append_left hj₂, List.getElem_append_right hge₁] at hjb
          rcases ih₂ σ₂ h₂ (j - σ₁.length) hlt₂ hjb with ⟨p₂, hp₂, hap₂⟩
          refine ⟨σ₁ ++ p₂, ?_, List.mem_append_right σ₁ hap₂⟩
          rw [drop_append_of_le (Nat.le_of_lt hj₂), drop_append_of_ge hge₁, mem_binary_loop_iff]
          have hassoc : (σ₁ ++ p₂) ++ (σ₂.drop (j - σ₁.length) ++ rest) =
              σ₁ ++ (p₂ ++ σ₂.drop (j - σ₁.length)) ++ rest := by simp [List.append_assoc]
          rw [hassoc]
          exact .step h₁ hp₂ hrest
        · have hge₂ : (σ₁ ++ σ₂).length ≤ j := Nat.le_of_not_lt hj₂
          exact precedencePossible_loop_rest_step ih hj hge₂ hjb

private theorem responsePossible_of_seq_split {α : Type u} {M₁ M₂ : ProcessTree α} {a b : α}
    (ha₂ : a ∉ M₂.activities) (hb₂ : b ∈ M₂.activities) :
    ResponsePossible (ProcessTree.binary .seq M₁ M₂) a b := by
  intro σ hσ i hi hia
  rw [ProcessTree.language_binary_seq, Language.mem_mul] at hσ
  rcases hσ with ⟨u, hu, v, hv, rfl⟩
  have hiu : i < u.length := by
    by_contra hge
    have hge' : u.length ≤ i := Nat.le_of_not_lt hge
    have hiv : i - u.length < v.length := by simp at hi; omega
    rw [List.getElem_append_right hge'] at hia
    exact ha₂ (ProcessTree.mem_activities_of_mem_language hv (hia ▸ List.getElem_mem hiv))
  rcases ProcessTree.exists_trace_mem_of_mem_activities hb₂ with ⟨v', hv', hbv'⟩
  refine ⟨u.drop (i + 1) ++ v', ?_, List.mem_append_right _ hbv'⟩
  rw [take_append_of_le (Nat.succ_le_of_lt hiu), ← List.append_assoc, List.take_append_drop]
  exact ProcessTree.mem_language_binary_seq hu hv'

private theorem responsePossible_of_loop_split {α : Type u} {M₁ M₂ : ProcessTree α} {a b : α}
    (ha₁ : a ∉ M₁.activities) (hb₁ : b ∈ M₁.activities) :
    ResponsePossible (ProcessTree.binary .loop M₁ M₂) a b := by
  intro σ hσ
  rw [mem_binary_loop_iff] at hσ
  induction hσ with
  | base h₁ =>
    intro i hi hia
    exact absurd (ProcessTree.mem_activities_of_mem_language h₁ (hia ▸ List.getElem_mem hi)) ha₁
  | @step σ₁ σ₂ rest h₁ h₂ _ ih =>
    intro i hi hia
    by_cases hi₁ : i < σ₁.length
    · have hi₁₂ : i < (σ₁ ++ σ₂).length := by rw [List.length_append]; omega
      rw [List.getElem_append_left hi₁₂, List.getElem_append_left hi₁] at hia
      exact absurd (ProcessTree.mem_activities_of_mem_language h₁ (hia ▸ List.getElem_mem hi₁)) ha₁
    · have hge₁ : σ₁.length ≤ i := Nat.le_of_not_lt hi₁
      by_cases hi₂ : i < (σ₁ ++ σ₂).length
      · rcases ProcessTree.exists_trace_mem_of_mem_activities hb₁ with ⟨σ₁', h₁', hb₁'⟩
        refine ⟨σ₂.drop (i + 1 - σ₁.length) ++ σ₁', ?_, List.mem_append_right _ hb₁'⟩
        rw [take_append_of_le (Nat.succ_le_of_lt hi₂), take_append_of_ge (by omega)]
        have hassoc : σ₁ ++ σ₂.take (i + 1 - σ₁.length) ++
            (σ₂.drop (i + 1 - σ₁.length) ++ σ₁') = σ₁ ++ σ₂ ++ σ₁' := by
          rw [List.append_assoc, ← List.append_assoc (σ₂.take _), List.take_append_drop,
            ← List.append_assoc]
        rw [hassoc]
        exact ProcessTree.mem_language_binary_loop_one h₁ h₂ h₁'
      · have hge₂ : (σ₁ ++ σ₂).length ≤ i := Nat.le_of_not_lt hi₂
        exact responsePossible_loop_rest_step h₁ h₂ ih hi hge₂ hia

private theorem precedencePossible_of_seq_split {α : Type u} {M₁ M₂ : ProcessTree α} {a b : α}
    (hb₁ : b ∉ M₁.activities) (ha₁ : a ∈ M₁.activities) :
    PrecedencePossible (ProcessTree.binary .seq M₁ M₂) a b := by
  intro σ hσ j hj hjb
  rw [ProcessTree.language_binary_seq, Language.mem_mul] at hσ
  rcases hσ with ⟨u, hu, v, hv, rfl⟩
  have hge : u.length ≤ j := by
    by_contra hlt
    have hju : j < u.length := Nat.lt_of_not_le hlt
    rw [List.getElem_append_left hju] at hjb
    exact hb₁ (ProcessTree.mem_activities_of_mem_language hu (hjb ▸ List.getElem_mem hju))
  rcases ProcessTree.exists_trace_mem_of_mem_activities ha₁ with ⟨u', hu', hau'⟩
  refine ⟨u' ++ v.take (j - u.length), ?_, List.mem_append_left _ hau'⟩
  rw [drop_append_of_ge hge, List.append_assoc, List.take_append_drop]
  exact ProcessTree.mem_language_binary_seq hu' hv

private theorem precedencePossible_of_loop_split {α : Type u} {M₁ M₂ : ProcessTree α} {a b : α}
    (hb₁ : b ∉ M₁.activities) (ha₁ : a ∈ M₁.activities) :
    PrecedencePossible (ProcessTree.binary .loop M₁ M₂) a b := by
  intro σ hσ
  rw [mem_binary_loop_iff] at hσ
  induction hσ with
  | base h₁ =>
    intro j hj hjb
    exact absurd (ProcessTree.mem_activities_of_mem_language h₁ (hjb ▸ List.getElem_mem hj)) hb₁
  | @step σ₁ σ₂ rest h₁ h₂ hrest ih =>
    intro j hj hjb
    by_cases hj₁ : j < σ₁.length
    · have hj₁₂ : j < (σ₁ ++ σ₂).length := by rw [List.length_append]; omega
      rw [List.getElem_append_left hj₁₂, List.getElem_append_left hj₁] at hjb
      exact absurd (ProcessTree.mem_activities_of_mem_language h₁ (hjb ▸ List.getElem_mem hj₁)) hb₁
    · have hge₁ : σ₁.length ≤ j := Nat.le_of_not_lt hj₁
      by_cases hj₂ : j < (σ₁ ++ σ₂).length
      · rcases ProcessTree.exists_trace_mem_of_mem_activities ha₁ with ⟨σ₁', h₁', ha₁'⟩
        refine ⟨σ₁' ++ σ₂.take (j - σ₁.length), ?_, List.mem_append_left _ ha₁'⟩
        rw [drop_append_of_le (Nat.le_of_lt hj₂), drop_append_of_ge hge₁, mem_binary_loop_iff]
        have hassoc : (σ₁' ++ σ₂.take (j - σ₁.length)) ++ (σ₂.drop (j - σ₁.length) ++ rest) =
            σ₁' ++ σ₂ ++ rest := by
          rw [List.append_assoc, ← List.append_assoc (σ₂.take _), List.take_append_drop,
            ← List.append_assoc]
        rw [hassoc]
        exact .step h₁' h₂ hrest
      · have hge₂ : (σ₁ ++ σ₂).length ≤ j := Nat.le_of_not_lt hj₂
        exact precedencePossible_loop_rest_step ih hj hge₂ hjb

/-! ### Guarantee 3: `response(a, b)` (Section 7, line 540) -/

/-- **Section 7 Guarantee 3 (`response(a, b)`)**: in every strict-IMr tree `M` for `R` containing
`response(a, b)` (`a ≠ b`, with `b ∈ M.activities` whenever `a ∈ M.activities`), each time `a`
occurs in a trace of `M`, `b` can occur after it along a continuation in `φ(M)`. -/
theorem strictIMr_response_possible {α : Type u} {R : Set (DeclareRule α)} {a b : α}
    {M : ProcessTree α} (hM : StrictIMrTree R M) (hr : DeclareRule.response a b ∈ R)
    (hab : a ≠ b) (himp : a ∈ M.activities → b ∈ M.activities) :
    ResponsePossible M a b := by
  induction hM with
  | base hb =>
    intro σ hσ i hi hia
    have haM := ProcessTree.mem_activities_of_mem_language hσ (hia ▸ List.getElem_mem hi)
    exact absurd (hb.activities_subsingleton haM (himp haM)) hab
  | cut c hM₁ hM₂ hallow _ _ ih₁ ih₂ =>
    by_cases ha : a ∈ c.alphabet
    · have hb : b ∈ c.alphabet := by
        rw [← activities_binary_eq_alphabet hM₁ hM₂] at ha ⊢
        exact himp ha
      have hact : (DeclareRule.response a b).activities ⊆ c.alphabet := by
        rw [DeclareRule.activities_response]
        intro x hx; rcases hx with rfl | rfl <;> assumption
      have hnv := hallow (.response a b) hr hact
      rw [cutViolates_response_iff ha hb hab, cutTableRejects_response_iff] at hnv
      rcases BinaryCut.mem_alphabet_iff.mp ha with ha₁ | ha₂ <;>
        rcases BinaryCut.mem_alphabet_iff.mp hb with hb₁ | hb₂
      · exact responsePossible_lift_same_left
          (by rw [ProcessTree.mem_treesOver.mp hM₂]; exact c.not_mem_right_of_mem_left ha₁)
          (ih₁ (fun _ => by rw [ProcessTree.mem_treesOver.mp hM₁]; exact hb₁))
      · cases hop : c.op with
        | seq =>
          exact responsePossible_of_seq_split
            (by rw [ProcessTree.mem_treesOver.mp hM₂]; exact c.not_mem_right_of_mem_left ha₁)
            (by rw [ProcessTree.mem_treesOver.mp hM₂]; exact hb₂)
        | xor => exact absurd (Or.inr (Or.inl ⟨hop, Or.inl ⟨ha₁, hb₂⟩⟩)) hnv
        | par => exact absurd (Or.inr (Or.inr (Or.inl ⟨hop, Or.inl ⟨ha₁, hb₂⟩⟩))) hnv
        | loop => exact absurd (Or.inr (Or.inr (Or.inr ⟨hop, ha₁, hb₂⟩))) hnv
      · cases hop : c.op with
        | seq => exact absurd (Or.inl ⟨hop, ha₂, hb₁⟩) hnv
        | xor => exact absurd (Or.inr (Or.inl ⟨hop, Or.inr ⟨ha₂, hb₁⟩⟩)) hnv
        | par => exact absurd (Or.inr (Or.inr (Or.inl ⟨hop, Or.inr ⟨ha₂, hb₁⟩⟩))) hnv
        | loop =>
          exact responsePossible_of_loop_split
            (by rw [ProcessTree.mem_treesOver.mp hM₁]; exact c.not_mem_left_of_mem_right ha₂)
            (by rw [ProcessTree.mem_treesOver.mp hM₁]; exact hb₁)
      · exact responsePossible_lift_same_right
          (by rw [ProcessTree.mem_treesOver.mp hM₁]; exact c.not_mem_left_of_mem_right ha₂)
          (ih₂ (fun _ => by rw [ProcessTree.mem_treesOver.mp hM₂]; exact hb₂))
    · intro σ hσ i hi hia
      have haM := ProcessTree.mem_activities_of_mem_language hσ (hia ▸ List.getElem_mem hi)
      rw [activities_binary_eq_alphabet hM₁ hM₂] at haM
      exact absurd haM ha

/-! ### Guarantee 4: `precedence(a, b)` (Section 7, line 541) -/

/-- **Section 7 Guarantee 4 (`precedence(a, b)`)**: in every strict-IMr tree `M` for `R` containing
`precedence(a, b)` (`a ≠ b`, with `a ∈ M.activities` whenever `b ∈ M.activities`), each time `b`
occurs in a trace of `M`, it is possible that `a` occurred before it along a valid trace in
`φ(M)`. -/
theorem strictIMr_precedence_possible {α : Type u} {R : Set (DeclareRule α)} {a b : α}
    {M : ProcessTree α} (hM : StrictIMrTree R M) (hr : DeclareRule.precedence a b ∈ R)
    (hab : a ≠ b) (himp : b ∈ M.activities → a ∈ M.activities) :
    PrecedencePossible M a b := by
  induction hM with
  | base hb =>
    intro σ hσ j hj hjb
    have hbM := ProcessTree.mem_activities_of_mem_language hσ (hjb ▸ List.getElem_mem hj)
    exact absurd (hb.activities_subsingleton (himp hbM) hbM) hab
  | cut c hM₁ hM₂ hallow _ _ ih₁ ih₂ =>
    by_cases hb : b ∈ c.alphabet
    · have ha : a ∈ c.alphabet := by
        rw [← activities_binary_eq_alphabet hM₁ hM₂] at hb ⊢
        exact himp hb
      have hact : (DeclareRule.precedence a b).activities ⊆ c.alphabet := by
        rw [DeclareRule.activities_precedence]
        intro x hx; rcases hx with rfl | rfl <;> assumption
      have hnv := hallow (.precedence a b) hr hact
      rw [cutViolates_precedence_iff ha hb hab, cutTableRejects_precedence_iff] at hnv
      rcases BinaryCut.mem_alphabet_iff.mp ha with ha₁ | ha₂ <;>
        rcases BinaryCut.mem_alphabet_iff.mp hb with hb₁ | hb₂
      · exact precedencePossible_lift_same_left
          (by rw [ProcessTree.mem_treesOver.mp hM₂]; exact c.not_mem_right_of_mem_left hb₁)
          (ih₁ (fun _ => by rw [ProcessTree.mem_treesOver.mp hM₁]; exact ha₁))
      · cases hop : c.op with
        | seq =>
          exact precedencePossible_of_seq_split
            (by rw [ProcessTree.mem_treesOver.mp hM₁]; exact c.not_mem_left_of_mem_right hb₂)
            (by rw [ProcessTree.mem_treesOver.mp hM₁]; exact ha₁)
        | xor => exact absurd (Or.inr (Or.inl ⟨hop, Or.inl ⟨ha₁, hb₂⟩⟩)) hnv
        | par => exact absurd (Or.inr (Or.inr (Or.inl ⟨hop, Or.inl ⟨ha₁, hb₂⟩⟩))) hnv
        | loop =>
          exact precedencePossible_of_loop_split
            (by rw [ProcessTree.mem_treesOver.mp hM₁]; exact c.not_mem_left_of_mem_right hb₂)
            (by rw [ProcessTree.mem_treesOver.mp hM₁]; exact ha₁)
      · cases hop : c.op with
        | seq => exact absurd (Or.inl ⟨hop, ha₂, hb₁⟩) hnv
        | xor => exact absurd (Or.inr (Or.inl ⟨hop, Or.inr ⟨ha₂, hb₁⟩⟩)) hnv
        | par => exact absurd (Or.inr (Or.inr (Or.inl ⟨hop, Or.inr ⟨ha₂, hb₁⟩⟩))) hnv
        | loop => exact absurd (Or.inr (Or.inr (Or.inr ⟨hop, ha₂, hb₁⟩))) hnv
      · exact precedencePossible_lift_same_right
          (by rw [ProcessTree.mem_treesOver.mp hM₁]; exact c.not_mem_left_of_mem_right hb₂)
          (ih₂ (fun _ => by rw [ProcessTree.mem_treesOver.mp hM₂]; exact ha₂))
    · intro σ hσ j hj hjb
      have hbM := ProcessTree.mem_activities_of_mem_language hσ (hjb ▸ List.getElem_mem hj)
      rw [activities_binary_eq_alphabet hM₁ hM₂] at hbM
      exact absurd hbM hb

/-! ### Guarantee 5: `co-existence(a, b)` (Section 7, line 542) -/

/-- **Section 7 Guarantee 5 (`co-existence(a, b)`)**: in every strict-IMr tree `M` for `R`
containing `co-existence(a, b)` with `a, b ∈ M.activities`, `a` and `b` can occur together in a
trace of `M`. -/
theorem strictIMr_coExistence_possible {α : Type u} {R : Set (DeclareRule α)} {a b : α}
    {M : ProcessTree α} (hM : StrictIMrTree R M) (hr : DeclareRule.coExistence a b ∈ R)
    (ha : a ∈ M.activities) (hb : b ∈ M.activities) :
    ∃ σ ∈ M.language, a ∈ σ ∧ b ∈ σ := by
  by_cases hab : a = b
  · subst hab
    rcases ProcessTree.exists_trace_mem_of_mem_activities ha with ⟨σ, hσ, haσ⟩
    exact ⟨σ, hσ, haσ, haσ⟩
  · induction hM with
    | base hbase => exact absurd (hbase.activities_subsingleton ha hb) hab
    | cut c hM₁ hM₂ hallow _ _ ih₁ ih₂ =>
      have ha_c : a ∈ c.alphabet := by rwa [activities_binary_eq_alphabet hM₁ hM₂] at ha
      have hb_c : b ∈ c.alphabet := by rwa [activities_binary_eq_alphabet hM₁ hM₂] at hb
      have hact : (DeclareRule.coExistence a b).activities ⊆ c.alphabet := by
        rw [DeclareRule.activities_coExistence]
        intro x hx; rcases hx with rfl | rfl <;> assumption
      have hnv := hallow (.coExistence a b) hr hact
      rw [cutViolates_coExistence_iff ha_c hb_c, cutTableRejects_coExistence_iff] at hnv
      rcases BinaryCut.mem_alphabet_iff.mp ha_c with ha₁ | ha₂ <;>
        rcases BinaryCut.mem_alphabet_iff.mp hb_c with hb₁ | hb₂
      · rcases ih₁ (by rw [ProcessTree.mem_treesOver.mp hM₁]; exact ha₁)
          (by rw [ProcessTree.mem_treesOver.mp hM₁]; exact hb₁) with ⟨σ₁, hσ₁, haσ, hbσ⟩
        rcases exists_mem_of_subtrace (op := c.op) (M₂ := _) hσ₁ with ⟨σ, hσ, hsub⟩
        exact ⟨σ, hσ, hsub a haσ, hsub b hbσ⟩
      · cases hop : c.op with
        | xor => exact absurd ⟨Or.inl hop, Or.inl ⟨ha₁, hb₂⟩⟩ hnv
        | loop => exact absurd ⟨Or.inr hop, Or.inl ⟨ha₁, hb₂⟩⟩ hnv
        | seq =>
          rcases exists_mem_of_treesOver hM₁ ha₁ with ⟨σ₁, hσ₁, haσ⟩
          rcases exists_mem_of_treesOver hM₂ hb₂ with ⟨σ₂, hσ₂, hbσ⟩
          exact ⟨σ₁ ++ σ₂, ProcessTree.mem_language_binary_seq hσ₁ hσ₂,
            List.mem_append_left σ₂ haσ, List.mem_append_right σ₁ hbσ⟩
        | par =>
          rcases exists_mem_of_treesOver hM₁ ha₁ with ⟨σ₁, hσ₁, haσ⟩
          rcases exists_mem_of_treesOver hM₂ hb₂ with ⟨σ₂, hσ₂, hbσ⟩
          exact ⟨σ₁ ++ σ₂,
            ProcessTree.mem_language_binary_par hσ₁ hσ₂ (isInterleaving_append σ₁ σ₂),
            List.mem_append_left σ₂ haσ, List.mem_append_right σ₁ hbσ⟩
      · cases hop : c.op with
        | xor => exact absurd ⟨Or.inl hop, Or.inr ⟨ha₂, hb₁⟩⟩ hnv
        | loop => exact absurd ⟨Or.inr hop, Or.inr ⟨ha₂, hb₁⟩⟩ hnv
        | seq =>
          rcases exists_mem_of_treesOver hM₁ hb₁ with ⟨σ₁, hσ₁, hbσ⟩
          rcases exists_mem_of_treesOver hM₂ ha₂ with ⟨σ₂, hσ₂, haσ⟩
          exact ⟨σ₁ ++ σ₂, ProcessTree.mem_language_binary_seq hσ₁ hσ₂,
            List.mem_append_right σ₁ haσ, List.mem_append_left σ₂ hbσ⟩
        | par =>
          rcases exists_mem_of_treesOver hM₁ hb₁ with ⟨σ₁, hσ₁, hbσ⟩
          rcases exists_mem_of_treesOver hM₂ ha₂ with ⟨σ₂, hσ₂, haσ⟩
          exact ⟨σ₁ ++ σ₂,
            ProcessTree.mem_language_binary_par hσ₁ hσ₂ (isInterleaving_append σ₁ σ₂),
            List.mem_append_right σ₁ haσ, List.mem_append_left σ₂ hbσ⟩
      · rcases ih₂ (by rw [ProcessTree.mem_treesOver.mp hM₂]; exact ha₂)
          (by rw [ProcessTree.mem_treesOver.mp hM₂]; exact hb₂) with ⟨σ₂, hσ₂, haσ, hbσ⟩
        rcases exists_mem_of_subtrace_right (op := c.op) (M₁ := _) hσ₂ with ⟨σ, hσ, hsub⟩
        exact ⟨σ, hσ, hsub a haσ, hsub b hbσ⟩

/-! ### Guarantee 6: `not-co-existence(a, b)` (Section 7, line 543) -/

/-- **Section 7 Guarantee 6 (`not-co-existence(a, b)`)**: in every strict-IMr tree `M` for `R`
containing `not-co-existence(a, b)` (`a ≠ b`), `a` and `b` never occur together in any trace of
`M` (full trace-level satisfaction). -/
theorem strictIMr_notCoExistence {α : Type u} {R : Set (DeclareRule α)} {a b : α}
    {M : ProcessTree α} (hM : StrictIMrTree R M) (hr : DeclareRule.notCoExistence a b ∈ R)
    (hab : a ≠ b) :
    ∀ σ ∈ M.language, (DeclareRule.notCoExistence a b).Satisfies σ := by
  induction hM with
  | base hbase =>
    intro σ hσ
    rw [DeclareRule.satisfies_notCoExistence_iff]
    rintro ⟨haσ, hbσ⟩
    exact hab (hbase.activities_subsingleton
      (ProcessTree.mem_activities_of_mem_language hσ haσ)
      (ProcessTree.mem_activities_of_mem_language hσ hbσ))
  | cut c hM₁ hM₂ hallow _ _ ih₁ ih₂ =>
    by_cases hboth : a ∈ c.alphabet ∧ b ∈ c.alphabet
    · rcases hboth with ⟨ha, hb⟩
      have hact : (DeclareRule.notCoExistence a b).activities ⊆ c.alphabet := by
        rw [DeclareRule.activities_notCoExistence]
        intro x hx; rcases hx with rfl | rfl <;> assumption
      have hnv := hallow (.notCoExistence a b) hr hact
      rw [cutViolates_notCoExistence_iff ha hb hab, cutTableRejects_notCoExistence_iff] at hnv
      cases hop : c.op with
      | loop => exact absurd ⟨⟨ha, hb⟩, Or.inl hop⟩ hnv
      | xor =>
        intro σ hσ
        rw [ProcessTree.language_binary_xor, Language.mem_add] at hσ
        rcases hσ with hu | hv
        · exact ih₁ σ hu
        · exact ih₂ σ hv
      | seq =>
        rcases BinaryCut.mem_alphabet_iff.mp ha with ha₁ | ha₂ <;>
          rcases BinaryCut.mem_alphabet_iff.mp hb with hb₁ | hb₂
        · intro σ hσ
          rw [DeclareRule.satisfies_notCoExistence_iff]
          rw [ProcessTree.language_binary_seq, Language.mem_mul] at hσ
          rcases hσ with ⟨u, hu, v, hv, rfl⟩
          rintro ⟨ha', hb'⟩
          exact (DeclareRule.satisfies_notCoExistence_iff.mp (ih₁ u hu))
            ⟨(List.mem_append.mp ha').resolve_right
              (not_mem_of_not_mem_treesOver hM₂ hv (c.not_mem_right_of_mem_left ha₁)),
             (List.mem_append.mp hb').resolve_right
              (not_mem_of_not_mem_treesOver hM₂ hv (c.not_mem_right_of_mem_left hb₁))⟩
        · exact absurd ⟨⟨ha, hb⟩, Or.inr ⟨Or.inl hop, Or.inl ⟨ha₁, hb₂⟩⟩⟩ hnv
        · exact absurd ⟨⟨ha, hb⟩, Or.inr ⟨Or.inl hop, Or.inr ⟨ha₂, hb₁⟩⟩⟩ hnv
        · intro σ hσ
          rw [DeclareRule.satisfies_notCoExistence_iff]
          rw [ProcessTree.language_binary_seq, Language.mem_mul] at hσ
          rcases hσ with ⟨u, hu, v, hv, rfl⟩
          rintro ⟨ha', hb'⟩
          exact (DeclareRule.satisfies_notCoExistence_iff.mp (ih₂ v hv))
            ⟨(List.mem_append.mp ha').resolve_left
              (not_mem_of_not_mem_treesOver hM₁ hu (c.not_mem_left_of_mem_right ha₂)),
             (List.mem_append.mp hb').resolve_left
              (not_mem_of_not_mem_treesOver hM₁ hu (c.not_mem_left_of_mem_right hb₂))⟩
      | par =>
        rcases BinaryCut.mem_alphabet_iff.mp ha with ha₁ | ha₂ <;>
          rcases BinaryCut.mem_alphabet_iff.mp hb with hb₁ | hb₂
        · intro σ hσ
          rw [DeclareRule.satisfies_notCoExistence_iff]
          rw [ProcessTree.language_binary_par, mem_shuffleLang] at hσ
          rcases hσ with ⟨u, hu, v, hv, hint⟩
          rintro ⟨ha', hb'⟩
          exact (DeclareRule.satisfies_notCoExistence_iff.mp (ih₁ u hu))
            ⟨((hint.mem_iff a).mp ha').resolve_right
              (not_mem_of_not_mem_treesOver hM₂ hv (c.not_mem_right_of_mem_left ha₁)),
             ((hint.mem_iff b).mp hb').resolve_right
              (not_mem_of_not_mem_treesOver hM₂ hv (c.not_mem_right_of_mem_left hb₁))⟩
        · exact absurd ⟨⟨ha, hb⟩, Or.inr ⟨Or.inr hop, Or.inl ⟨ha₁, hb₂⟩⟩⟩ hnv
        · exact absurd ⟨⟨ha, hb⟩, Or.inr ⟨Or.inr hop, Or.inr ⟨ha₂, hb₁⟩⟩⟩ hnv
        · intro σ hσ
          rw [DeclareRule.satisfies_notCoExistence_iff]
          rw [ProcessTree.language_binary_par, mem_shuffleLang] at hσ
          rcases hσ with ⟨u, hu, v, hv, hint⟩
          rintro ⟨ha', hb'⟩
          exact (DeclareRule.satisfies_notCoExistence_iff.mp (ih₂ v hv))
            ⟨((hint.mem_iff a).mp ha').resolve_left
              (not_mem_of_not_mem_treesOver hM₁ hu (c.not_mem_left_of_mem_right ha₂)),
             ((hint.mem_iff b).mp hb').resolve_left
              (not_mem_of_not_mem_treesOver hM₁ hu (c.not_mem_left_of_mem_right hb₂))⟩
    · intro σ hσ
      rw [DeclareRule.satisfies_notCoExistence_iff]
      rintro ⟨haσ, hbσ⟩
      have haM := ProcessTree.mem_activities_of_mem_language hσ haσ
      have hbM := ProcessTree.mem_activities_of_mem_language hσ hbσ
      rw [activities_binary_eq_alphabet hM₁ hM₂] at haM hbM
      exact hboth ⟨haM, hbM⟩

/-! ### Guarantee 7: `not-succession(a, b)` (Section 7, line 544) -/

/-- **Section 7 Guarantee 7 (`not-succession(a, b)`)**: in every strict-IMr tree `M` for `R`
containing `not-succession(a, b)` (`a ≠ b`), `b` can never occur after `a` in any trace of `M`
(full trace-level satisfaction). -/
theorem strictIMr_notSuccession {α : Type u} {R : Set (DeclareRule α)} {a b : α}
    {M : ProcessTree α} (hM : StrictIMrTree R M) (hr : DeclareRule.notSuccession a b ∈ R)
    (hab : a ≠ b) :
    ∀ σ ∈ M.language, (DeclareRule.notSuccession a b).Satisfies σ := by
  induction hM with
  | base hbase =>
    intro σ hσ
    rw [DeclareRule.satisfies_notSuccession_iff]
    intro i j hi hj _ hia hjb
    exact hab (hbase.activities_subsingleton
      (ProcessTree.mem_activities_of_mem_language hσ (hia ▸ List.getElem_mem hi))
      (ProcessTree.mem_activities_of_mem_language hσ (hjb ▸ List.getElem_mem hj)))
  | cut c hM₁ hM₂ hallow _ _ ih₁ ih₂ =>
    by_cases hboth : a ∈ c.alphabet ∧ b ∈ c.alphabet
    · rcases hboth with ⟨ha, hb⟩
      have hact : (DeclareRule.notSuccession a b).activities ⊆ c.alphabet := by
        rw [DeclareRule.activities_notSuccession]
        intro x hx; rcases hx with rfl | rfl <;> assumption
      have hnv := hallow (.notSuccession a b) hr hact
      rw [cutViolates_notSuccession_iff ha hb, cutTableRejects_notSuccession_iff] at hnv
      cases hop : c.op with
      | loop => exact absurd ⟨⟨ha, hb⟩, Or.inl hop⟩ hnv
      | xor =>
        intro σ hσ
        rw [ProcessTree.language_binary_xor, Language.mem_add] at hσ
        rcases hσ with hu | hv
        · exact ih₁ σ hu
        · exact ih₂ σ hv
      | seq =>
        rcases BinaryCut.mem_alphabet_iff.mp ha with ha₁ | ha₂ <;>
          rcases BinaryCut.mem_alphabet_iff.mp hb with hb₁ | hb₂
        · intro σ hσ
          rw [ProcessTree.language_binary_seq, Language.mem_mul] at hσ
          rcases hσ with ⟨u, hu, v, hv, rfl⟩
          exact DeclareRule.satisfies_notSuccession_of_interleaving_absent
            (isInterleaving_append u v) (ih₁ u hu)
            (not_mem_of_not_mem_treesOver hM₂ hv (c.not_mem_right_of_mem_left ha₁))
            (not_mem_of_not_mem_treesOver hM₂ hv (c.not_mem_right_of_mem_left hb₁))
        · exact absurd ⟨⟨ha, hb⟩, Or.inr (Or.inl ⟨hop, ha₁, hb₂⟩)⟩ hnv
        · intro σ hσ
          rw [ProcessTree.language_binary_seq, Language.mem_mul] at hσ
          rcases hσ with ⟨u, hu, v, hv, rfl⟩
          exact DeclareRule.satisfies_notSuccession_append_of_absent
            (not_mem_of_not_mem_treesOver hM₁ hu (c.not_mem_left_of_mem_right ha₂))
            (not_mem_of_not_mem_treesOver hM₂ hv (c.not_mem_right_of_mem_left hb₁))
        · intro σ hσ
          rw [ProcessTree.language_binary_seq, Language.mem_mul] at hσ
          rcases hσ with ⟨u, hu, v, hv, rfl⟩
          exact DeclareRule.satisfies_notSuccession_of_interleaving_absent
            (isInterleaving_append_right v u) (ih₂ v hv)
            (not_mem_of_not_mem_treesOver hM₁ hu (c.not_mem_left_of_mem_right ha₂))
            (not_mem_of_not_mem_treesOver hM₁ hu (c.not_mem_left_of_mem_right hb₂))
      | par =>
        rcases BinaryCut.mem_alphabet_iff.mp ha with ha₁ | ha₂ <;>
          rcases BinaryCut.mem_alphabet_iff.mp hb with hb₁ | hb₂
        · intro σ hσ
          rw [ProcessTree.language_binary_par, mem_shuffleLang] at hσ
          rcases hσ with ⟨u, hu, v, hv, hint⟩
          exact DeclareRule.satisfies_notSuccession_of_interleaving_absent hint (ih₁ u hu)
            (not_mem_of_not_mem_treesOver hM₂ hv (c.not_mem_right_of_mem_left ha₁))
            (not_mem_of_not_mem_treesOver hM₂ hv (c.not_mem_right_of_mem_left hb₁))
        · exact absurd ⟨⟨ha, hb⟩, Or.inr (Or.inr ⟨hop, Or.inl ⟨ha₁, hb₂⟩⟩)⟩ hnv
        · exact absurd ⟨⟨ha, hb⟩, Or.inr (Or.inr ⟨hop, Or.inr ⟨ha₂, hb₁⟩⟩)⟩ hnv
        · intro σ hσ
          rw [ProcessTree.language_binary_par, mem_shuffleLang] at hσ
          rcases hσ with ⟨u, hu, v, hv, hint⟩
          exact DeclareRule.satisfies_notSuccession_of_interleaving_absent hint.symm (ih₂ v hv)
            (not_mem_of_not_mem_treesOver hM₁ hu (c.not_mem_left_of_mem_right ha₂))
            (not_mem_of_not_mem_treesOver hM₁ hu (c.not_mem_left_of_mem_right hb₂))
    · intro σ hσ
      rw [DeclareRule.satisfies_notSuccession_iff]
      intro i j hi hj _ hia hjb
      have haM := ProcessTree.mem_activities_of_mem_language hσ (hia ▸ List.getElem_mem hi)
      have hbM := ProcessTree.mem_activities_of_mem_language hσ (hjb ▸ List.getElem_mem hj)
      rw [activities_binary_eq_alphabet hM₁ hM₂] at haM hbM
      exact hboth ⟨haM, hbM⟩

/-! ### Guarantee 8: `responded-existence(a, b)` (Section 7, line 545) -/

/-- **Section 7 Guarantee 8 (`responded-existence(a, b)`)**: in every strict-IMr tree `M` for `R`
containing `responded-existence(a, b)` (with `b ∈ M.activities` whenever `a ∈ M.activities`), if
`a` occurs in a trace of `M`, then `b` can occur together with `a` in a trace of `M`. -/
theorem strictIMr_respondedExistence_possible {α : Type u} {R : Set (DeclareRule α)} {a b : α}
    {M : ProcessTree α} (hM : StrictIMrTree R M) (hr : DeclareRule.respondedExistence a b ∈ R)
    (himp : a ∈ M.activities → b ∈ M.activities) :
    ∀ σ ∈ M.language, a ∈ σ → ∃ σ' ∈ M.language, a ∈ σ' ∧ b ∈ σ' := by
  by_cases hab : a = b
  · subst hab
    intro σ hσ haσ
    exact ⟨σ, hσ, haσ, haσ⟩
  · induction hM with
    | base hbase =>
      intro σ hσ haσ
      have haM := ProcessTree.mem_activities_of_mem_language hσ haσ
      exact absurd (hbase.activities_subsingleton haM (himp haM)) hab
    | cut c hM₁ hM₂ hallow _ _ ih₁ ih₂ =>
      intro σ hσ haσ
      have haM := ProcessTree.mem_activities_of_mem_language hσ haσ
      have hbM := himp haM
      have ha_c : a ∈ c.alphabet := by rwa [activities_binary_eq_alphabet hM₁ hM₂] at haM
      have hb_c : b ∈ c.alphabet := by rwa [activities_binary_eq_alphabet hM₁ hM₂] at hbM
      have hact : (DeclareRule.respondedExistence a b).activities ⊆ c.alphabet := by
        rw [DeclareRule.activities_respondedExistence]
        intro x hx; rcases hx with rfl | rfl <;> assumption
      have hnv := hallow (.respondedExistence a b) hr hact
      rw [cutViolates_respondedExistence_iff ha_c hb_c,
        cutTableRejects_respondedExistence_iff] at hnv
      rcases BinaryCut.mem_alphabet_iff.mp ha_c with ha₁ | ha₂ <;>
        rcases BinaryCut.mem_alphabet_iff.mp hb_c with hb₁ | hb₂
      · rcases exists_mem_of_treesOver hM₁ ha₁ with ⟨σ₁, hσ₁, haσ₁⟩
        rcases ih₁ (fun _ => by rw [ProcessTree.mem_treesOver.mp hM₁]; exact hb₁)
          σ₁ hσ₁ haσ₁ with ⟨σ₁', hσ₁', ha', hb'⟩
        rcases exists_mem_of_subtrace (op := c.op) (M₂ := _) hσ₁' with ⟨τ, hτ, hsub⟩
        exact ⟨τ, hτ, hsub a ha', hsub b hb'⟩
      · cases hop : c.op with
        | xor => exact absurd (Or.inl ⟨hop, Or.inl ⟨ha₁, hb₂⟩⟩) hnv
        | loop => exact absurd (Or.inr ⟨hop, ha₁, hb₂⟩) hnv
        | seq =>
          rcases exists_mem_of_treesOver hM₁ ha₁ with ⟨σ₁, hσ₁, haσ₁⟩
          rcases exists_mem_of_treesOver hM₂ hb₂ with ⟨σ₂, hσ₂, hbσ₂⟩
          exact ⟨σ₁ ++ σ₂, ProcessTree.mem_language_binary_seq hσ₁ hσ₂,
            List.mem_append_left σ₂ haσ₁, List.mem_append_right σ₁ hbσ₂⟩
        | par =>
          rcases exists_mem_of_treesOver hM₁ ha₁ with ⟨σ₁, hσ₁, haσ₁⟩
          rcases exists_mem_of_treesOver hM₂ hb₂ with ⟨σ₂, hσ₂, hbσ₂⟩
          exact ⟨σ₁ ++ σ₂,
            ProcessTree.mem_language_binary_par hσ₁ hσ₂ (isInterleaving_append σ₁ σ₂),
            List.mem_append_left σ₂ haσ₁, List.mem_append_right σ₁ hbσ₂⟩
      · cases hop : c.op with
        | xor => exact absurd (Or.inl ⟨hop, Or.inr ⟨ha₂, hb₁⟩⟩) hnv
        | seq =>
          rcases exists_mem_of_treesOver hM₁ hb₁ with ⟨σ₁, hσ₁, hbσ₁⟩
          rcases exists_mem_of_treesOver hM₂ ha₂ with ⟨σ₂, hσ₂, haσ₂⟩
          exact ⟨σ₁ ++ σ₂, ProcessTree.mem_language_binary_seq hσ₁ hσ₂,
            List.mem_append_right σ₁ haσ₂, List.mem_append_left σ₂ hbσ₁⟩
        | par =>
          rcases exists_mem_of_treesOver hM₁ hb₁ with ⟨σ₁, hσ₁, hbσ₁⟩
          rcases exists_mem_of_treesOver hM₂ ha₂ with ⟨σ₂, hσ₂, haσ₂⟩
          exact ⟨σ₁ ++ σ₂,
            ProcessTree.mem_language_binary_par hσ₁ hσ₂ (isInterleaving_append σ₁ σ₂),
            List.mem_append_right σ₁ haσ₂, List.mem_append_left σ₂ hbσ₁⟩
        | loop =>
          rcases exists_mem_of_treesOver hM₁ hb₁ with ⟨σ₁, hσ₁, hbσ₁⟩
          rcases exists_mem_of_treesOver hM₂ ha₂ with ⟨σ₂, hσ₂, haσ₂⟩
          exact ⟨σ₁ ++ σ₂ ++ σ₁, ProcessTree.mem_language_binary_loop_one hσ₁ hσ₂ hσ₁,
            by simp [haσ₂], by simp [hbσ₁]⟩
      · rcases exists_mem_of_treesOver hM₂ ha₂ with ⟨σ₂, hσ₂, haσ₂⟩
        rcases ih₂ (fun _ => by rw [ProcessTree.mem_treesOver.mp hM₂]; exact hb₂)
          σ₂ hσ₂ haσ₂ with ⟨σ₂', hσ₂', ha', hb'⟩
        rcases exists_mem_of_subtrace_right (op := c.op) (M₁ := _) hσ₂' with ⟨τ, hτ, hsub⟩
        exact ⟨τ, hτ, hsub a ha', hsub b hb'⟩

end Papers.arxiv_2408_17326

end
