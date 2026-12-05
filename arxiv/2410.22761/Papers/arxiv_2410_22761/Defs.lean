module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R Keerthan, B Srivathsan, R Venkatesh,
   Sagar Verma, "Deterministic Suffix-reading Automata", arXiv:2410.22761,
   https://arxiv.org/abs/2410.22761. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Computability.DFA
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.List.Infix
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deterministic Suffix-reading Automata: Core Definitions and Semantics

This module formalizes the foundational automata models and size measures of
`arXiv:2410.22761` (*Deterministic Suffix-reading Automata*, Sections 2, 3, and 6):

- Complete DFAs (`Mathlib.Computability.DFA`), trim (partial) DFAs (`TrimDFA`), and
  deterministic generalized automata (`DGA`), together with their total size measures
  (number of states + number of transitions + sum of transition label lengths).
- Deterministic suffix-reading automata (`DSA`, Definition 1 / `def:suff-reading-aut`),
  their outgoing label sets `DSA.out`, moves (`DSA.IsMove`, Definition 2 / `def:DSA-moves`),
  runs and accepted languages (`DSA.RunFrom`, `DSA.accepts`, Definition 3), and
  well-formed DSAs (`DSA.IsWellFormed`, Definition 12 / `def:well-formed-dsa`).
- Existence and uniqueness of DSA runs on every input word, the canonical embedding
  `DSA.ofDFA` of complete DFAs into DSAs, and the language-preserving pruning
  `DSA.toWellFormed` onto well-formed DSAs.
-/

public section

namespace Papers.arxiv_2410_22761

universe u v w

/-! ### List suffix and prefix helpers -/

/-- Two suffixes of the same list with `l₁.length ≤ l₂.length` satisfy `l₁ <:+ l₂`. -/
theorem isSuffix_of_isSuffix_of_length_le {α : Type u} {l₁ l₂ w : List α}
    (h₁ : l₁ <:+ w) (h₂ : l₂ <:+ w) (hlen : l₁.length ≤ l₂.length) : l₁ <:+ l₂ := by
  obtain ⟨p₁, hp₁⟩ := h₁
  obtain ⟨p₂, hp₂⟩ := h₂
  have hrev : l₁.reverse <+: l₂.reverse := by
    have hr₁ : l₁.reverse <+: w.reverse := ⟨p₁.reverse, by rw [← List.reverse_append, hp₁]⟩
    have hr₂ : l₂.reverse <+: w.reverse := ⟨p₂.reverse, by rw [← List.reverse_append, hp₂]⟩
    rcases List.prefix_or_prefix_of_prefix hr₁ hr₂ with h | h
    · exact h
    · have heq : l₂.reverse.length = l₁.reverse.length :=
        le_antisymm (by simpa using h.length_le) (by simpa using hlen)
      rw [h.eq_of_length heq]
  obtain ⟨q, hq⟩ := hrev
  refine ⟨q.reverse, ?_⟩
  have := congrArg List.reverse hq
  simpa using this

/-- Two suffixes of the same list having equal length are equal. -/
theorem eq_of_isSuffix_of_length_eq {α : Type u} {l₁ l₂ w : List α}
    (h₁ : l₁ <:+ w) (h₂ : l₂ <:+ w) (hlen : l₁.length = l₂.length) : l₁ = l₂ :=
  (isSuffix_of_isSuffix_of_length_le h₁ h₂ hlen.le).eq_of_length hlen

/-- If `l₁ <:+ l₂` and `l₁ ≠ l₂`, then `l₁.length < l₂.length`. -/
theorem length_lt_of_isSuffix_ne {α : Type u} {l₁ l₂ : List α}
    (hsuf : l₁ <:+ l₂) (hne : l₁ ≠ l₂) : l₁.length < l₂.length :=
  lt_of_le_of_ne hsuf.length_le fun h => hne (hsuf.eq_of_length h)

/-- If `p <+: l` and `p ≠ l`, then `p.length < l.length`. -/
theorem length_lt_of_isPrefix_ne {α : Type u} {p l : List α}
    (hpre : p <+: l) (hne : p ≠ l) : p.length < l.length :=
  lt_of_le_of_ne hpre.length_le fun h => hne (hpre.eq_of_length h)

/-- A suffix `l` of `w₁ ++ w₂` with `l.length ≤ w₂.length` is a suffix of `w₂`. -/
theorem isSuffix_of_isSuffix_append_of_length_le {α : Type u} {l w₁ w₂ : List α}
    (hsuf : l <:+ w₁ ++ w₂) (hlen : l.length ≤ w₂.length) : l <:+ w₂ :=
  isSuffix_of_isSuffix_of_length_le hsuf (List.suffix_append w₁ w₂) hlen

/-- A suffix `l` of `w₁ ++ w₂` with `w₂.length < l.length` splits as `v ++ w₂` where `v` is a
nonempty suffix of `w₁` and a proper prefix of `l`. -/
theorem exists_split_of_isSuffix_append_of_length_gt {α : Type u} {l w₁ w₂ : List α}
    (hsuf : l <:+ w₁ ++ w₂) (hgt : w₂.length < l.length) :
    ∃ v : List α, v ≠ [] ∧ l = v ++ w₂ ∧ v <:+ w₁ := by
  have hw₂ : w₂ <:+ l :=
    isSuffix_of_isSuffix_of_length_le (List.suffix_append w₁ w₂) hsuf hgt.le
  obtain ⟨v, rfl⟩ := hw₂
  have hvne : v ≠ [] := by
    intro h
    simp [h] at hgt
  obtain ⟨p, hp⟩ := hsuf
  have hpw₁ : p ++ v = w₁ := by
    have : (p ++ v) ++ w₂ = w₁ ++ w₂ := by simpa [List.append_assoc] using hp
    exact List.append_cancel_right this
  exact ⟨v, hvne, rfl, p, hpw₁⟩

/-! ### Complete DFA size, Trim DFAs, and DGAs -/

/-- Total size of a complete DFA `M`: number of states plus number of transitions plus sum of
transition label lengths, equal to `|Q| + |Q|·|Σ| + |Q|·|Σ|`. -/
def completeDFASize {α : Type u} {σ : Type v} [Fintype α] [Fintype σ] (_M : DFA α σ) : ℕ :=
  Fintype.card σ + Fintype.card σ * Fintype.card α + Fintype.card σ * Fintype.card α

/-- Closed-form identity `|M| = |Q| · (1 + 2·|Σ|)` for a complete DFA `M`. -/
theorem completeDFASize_eq {α : Type u} {σ : Type v} [Fintype α] [Fintype σ] (M : DFA α σ) :
    completeDFASize M = Fintype.card σ * (1 + 2 * Fintype.card α) := by
  unfold completeDFASize
  ring

theorem completeDFASize_eq_sum {α : Type u} {σ : Type v} [Fintype α] [Fintype σ] (M : DFA α σ) :
    completeDFASize M =
      Fintype.card σ + Fintype.card σ * Fintype.card α + Fintype.card σ * Fintype.card α := by
  rfl

/-- A trim (partial) deterministic finite automaton (Section 2). -/
@[ext]
structure TrimDFA (α : Type u) (σ : Type v) where
  /-- Partial transition function `δ : Q × Σ ⇀ Q`. -/
  step : σ → α → Option σ
  /-- Initial state. -/
  start : σ
  /-- Set of accepting states. -/
  accept : Set σ

namespace TrimDFA

variable {α : Type u} {σ : Type v} {σ' : Type w}

/-- Evaluate a trim DFA starting from state `s` on word `w`, returning `none` if the run aborts. -/
def evalFrom (M : TrimDFA α σ) : σ → List α → Option σ
  | s, [] => some s
  | s, a :: w => (M.step s a).bind fun s' => M.evalFrom s' w

@[simp]
theorem evalFrom_nil (M : TrimDFA α σ) (s : σ) : M.evalFrom s [] = some s := by
  rfl

@[simp]
theorem evalFrom_cons (M : TrimDFA α σ) (s : σ) (a : α) (w : List α) :
    M.evalFrom s (a :: w) = (M.step s a).bind fun s' => M.evalFrom s' w := by
  rfl

/-- Evaluate a trim DFA from its start state. -/
def eval (M : TrimDFA α σ) (w : List α) : Option σ :=
  M.evalFrom M.start w

theorem eval_eq (M : TrimDFA α σ) (w : List α) : M.eval w = M.evalFrom M.start w := by
  rfl

/-- Evaluating a concatenated word in a trim DFA composes `evalFrom`. -/
theorem evalFrom_append (M : TrimDFA α σ) (s : σ) (u v : List α) :
    M.evalFrom s (u ++ v) = (M.evalFrom s u).bind fun s' => M.evalFrom s' v := by
  induction u generalizing s with
  | nil => simp
  | cons a u ih =>
    simp only [List.cons_append, evalFrom_cons]
    cases M.step s a with
    | none => rfl
    | some s' => exact ih s'

/-- Language accepted by a trim DFA. -/
def accepts (M : TrimDFA α σ) : Language α :=
  { w | ∃ q ∈ M.accept, M.eval w = some q }

theorem mem_accepts (M : TrimDFA α σ) (w : List α) :
    w ∈ M.accepts ↔ ∃ q ∈ M.accept, M.eval w = some q :=
  Iff.rfl

/-- Number of defined transitions of a trim DFA. -/
def edgeCount [Fintype α] [Fintype σ] (M : TrimDFA α σ) : ℕ :=
  (Finset.univ.filter fun p : σ × α => (M.step p.1 p.2).isSome).card

theorem edgeCount_eq [Fintype α] [Fintype σ] (M : TrimDFA α σ) :
    M.edgeCount = (Finset.univ.filter fun p : σ × α => (M.step p.1 p.2).isSome).card := by
  rfl

/-- Total size of a trim DFA: states + defined edges + label lengths (each label has length 1). -/
def size [Fintype α] [Fintype σ] (M : TrimDFA α σ) : ℕ :=
  Fintype.card σ + M.edgeCount + M.edgeCount

theorem size_eq [Fintype α] [Fintype σ] (M : TrimDFA α σ) :
    M.size = Fintype.card σ + M.edgeCount + M.edgeCount := by
  rfl

/-- Reindex the state space of a trim DFA along an equivalence. -/
def reindex (e : σ ≃ σ') (M : TrimDFA α σ) : TrimDFA α σ' where
  step s a := (M.step (e.symm s) a).map e
  start := e M.start
  accept := e.symm ⁻¹' M.accept

theorem evalFrom_reindex (e : σ ≃ σ') (M : TrimDFA α σ) (s : σ') (w : List α) :
    (M.reindex e).evalFrom s w = (M.evalFrom (e.symm s) w).map e := by
  induction w generalizing s with
  | nil => simp [reindex]
  | cons a w ih =>
    rw [evalFrom_cons, evalFrom_cons]
    have hstep : (M.reindex e).step s a = (M.step (e.symm s) a).map e := rfl
    rw [hstep]
    cases h : M.step (e.symm s) a with
    | none => rfl
    | some s₁ =>
      simp only [Option.map_some, Option.bind_some]
      rw [ih (e s₁), Equiv.symm_apply_apply]

theorem accepts_reindex (e : σ ≃ σ') (M : TrimDFA α σ) :
    (M.reindex e).accepts = M.accepts := by
  ext w
  rw [mem_accepts, mem_accepts, eval, eval]
  have hstart : (M.reindex e).start = e M.start := rfl
  have hacc : ∀ q, q ∈ (M.reindex e).accept ↔ e.symm q ∈ M.accept := fun _ => Iff.rfl
  rw [hstart, evalFrom_reindex, Equiv.symm_apply_apply]
  constructor
  · rintro ⟨q, hq, h⟩
    cases he : M.evalFrom M.start w with
    | none => simp [he] at h
    | some r =>
      simp only [he, Option.map_some, Option.some.injEq] at h
      subst h
      exact ⟨r, by simpa using (hacc (e r)).mp hq, rfl⟩
  · rintro ⟨r, hr, h⟩
    exact ⟨e r, (hacc (e r)).mpr (by simpa using hr), by simp [h]⟩

theorem size_reindex [Fintype α] [Fintype σ] [Fintype σ'] (e : σ ≃ σ') (M : TrimDFA α σ) :
    (M.reindex e).size = M.size := by
  have hcard : Fintype.card σ' = Fintype.card σ := Fintype.card_congr e.symm
  have hedge : (M.reindex e).edgeCount = M.edgeCount := by
    unfold edgeCount
    refine Finset.card_bij (fun p _ => (e.symm p.1, p.2)) ?_ ?_ ?_
    · intro ⟨s, a⟩ hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, reindex, Option.isSome_map] at hp ⊢
      exact hp
    · intro ⟨s₁, a₁⟩ _ ⟨s₂, a₂⟩ _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (e.symm.injective h.1) h.2
    · intro ⟨s, a⟩ hp
      refine ⟨(e s, a), ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, reindex, Equiv.symm_apply_apply,
        Option.isSome_map] at hp ⊢
      exact hp
  simp only [size, hcard, hedge]

end TrimDFA

/-- A Deterministic Generalized Automaton (DGA), Section 2. -/
@[ext]
structure DGA (α : Type u) (σ : Type v) where
  /-- Initial state. -/
  start : σ
  /-- Accepting states. -/
  accept : Set σ
  /-- Finite set of transitions `(q, α, q')` with `α ∈ Σ⁺`. -/
  transitions : Finset (σ × List α × σ)
  /-- Every transition label is nonempty. -/
  nonempty_label : ∀ t ∈ transitions, t.2.1 ≠ []
  /-- Outgoing labels from each state form a prefix-free set and uniquely determine the target. -/
  prefix_free : ∀ q l₁ q₁ l₂ q₂,
    (q, l₁, q₁) ∈ transitions → (q, l₂, q₂) ∈ transitions → l₁ <+: l₂ → l₁ = l₂ ∧ q₁ = q₂

namespace DGA

variable {α : Type u} {σ : Type v} {σ' : Type w}

/-- Inductive run relation for a DGA: `H.RunFrom q w q'` holds iff `w` decomposes along edges
from `q` to `q'`. -/
inductive RunFrom (H : DGA α σ) : σ → List α → σ → Prop
  | nil (q : σ) : RunFrom H q [] q
  | cons {q q₁ q₂ : σ} {l w : List α}
      (ht : (q, l, q₁) ∈ H.transitions) (hrest : RunFrom H q₁ w q₂) :
      RunFrom H q (l ++ w) q₂

/-- Language accepted by a DGA. -/
def accepts (H : DGA α σ) : Language α :=
  { w | ∃ q ∈ H.accept, H.RunFrom H.start w q }

theorem mem_accepts (H : DGA α σ) (w : List α) :
    w ∈ H.accepts ↔ ∃ q ∈ H.accept, H.RunFrom H.start w q :=
  Iff.rfl

/-- Total size of a DGA: states + transitions + sum of transition label lengths. -/
def size [Fintype σ] (H : DGA α σ) : ℕ :=
  Fintype.card σ + H.transitions.card + H.transitions.sum (fun t => t.2.1.length)

theorem size_eq [Fintype σ] (H : DGA α σ) :
    H.size = Fintype.card σ + H.transitions.card + H.transitions.sum (fun t => t.2.1.length) := by
  rfl

/-- Reindex the state space of a DGA along an equivalence. -/
def reindex [DecidableEq α] [DecidableEq σ'] (e : σ ≃ σ') (H : DGA α σ) : DGA α σ' where
  start := e H.start
  accept := e.symm ⁻¹' H.accept
  transitions := H.transitions.image fun t => (e t.1, t.2.1, e t.2.2)
  nonempty_label := by
    intro t ht
    obtain ⟨t₀, ht₀, rfl⟩ := Finset.mem_image.mp ht
    exact H.nonempty_label t₀ ht₀
  prefix_free := by
    intro q l₁ q₁ l₂ q₂ h₁ h₂ hpre
    obtain ⟨⟨a₁, m₁, b₁⟩, hm₁, he₁⟩ := Finset.mem_image.mp h₁
    obtain ⟨⟨a₂, m₂, b₂⟩, hm₂, he₂⟩ := Finset.mem_image.mp h₂
    simp only [Prod.mk.injEq] at he₁ he₂
    rcases he₁ with ⟨hq₁, hl₁, hq₁'⟩
    rcases he₂ with ⟨hq₂, hl₂, hq₂'⟩
    subst hq₁ hl₁ hq₁' hl₂ hq₂'
    have ha' : a₂ = a₁ := e.injective hq₂
    subst ha'
    obtain ⟨hl, hb⟩ := H.prefix_free _ _ _ _ _ hm₁ hm₂ hpre
    exact ⟨hl, congrArg e hb⟩

theorem runFrom_reindex [DecidableEq α] [DecidableEq σ'] (e : σ ≃ σ') (H : DGA α σ)
    (q q' : σ) (w : List α) :
    (H.reindex e).RunFrom (e q) w (e q') ↔ H.RunFrom q w q' := by
  constructor
  · intro h
    generalize hs : e q = s at h
    generalize ht : e q' = t at h
    induction h generalizing q q' with
    | nil r =>
      have : q = q' := e.injective (hs.trans ht.symm)
      subst this
      exact RunFrom.nil q
    | @cons r₁ r₂ r₃ l u htr _ ih =>
      obtain ⟨⟨a, m, b⟩, hm, he⟩ := Finset.mem_image.mp htr
      simp only [Prod.mk.injEq] at he
      rcases he with ⟨h1, rfl, h3⟩
      have hqa : q = a := e.injective (hs.trans h1.symm)
      subst hqa
      exact RunFrom.cons hm (ih b q' h3 ht)
  · intro h
    induction h with
    | nil q => exact RunFrom.nil (e q)
    | cons ht _ ih =>
      exact RunFrom.cons (Finset.mem_image.mpr ⟨(_, _, _), ht, rfl⟩) ih

theorem accepts_reindex [DecidableEq α] [DecidableEq σ'] (e : σ ≃ σ') (H : DGA α σ) :
    (H.reindex e).accepts = H.accepts := by
  ext w
  rw [mem_accepts, mem_accepts]
  have hstart : (H.reindex e).start = e H.start := rfl
  have hacc : ∀ q, q ∈ (H.reindex e).accept ↔ e.symm q ∈ H.accept := fun _ => Iff.rfl
  rw [hstart]
  constructor
  · rintro ⟨q, hq, hrun⟩
    refine ⟨e.symm q, (hacc q).mp hq, ?_⟩
    have hrun' : (H.reindex e).RunFrom (e H.start) w (e (e.symm q)) := by simpa using hrun
    exact (runFrom_reindex e H H.start (e.symm q) w).mp hrun'
  · rintro ⟨q, hq, hrun⟩
    exact ⟨e q, (hacc (e q)).mpr (by simpa using hq), (runFrom_reindex e H H.start q w).mpr hrun⟩

theorem size_reindex [Fintype σ] [Fintype σ'] [DecidableEq α] [DecidableEq σ']
    (e : σ ≃ σ') (H : DGA α σ) :
    (H.reindex e).size = H.size := by
  have hinj : Function.Injective (fun t : σ × List α × σ => (e t.1, t.2.1, e t.2.2)) := by
    intro ⟨a₁, l₁, b₁⟩ ⟨a₂, l₂, b₂⟩ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (e.injective h.1) (Prod.ext h.2.1 (e.injective h.2.2))
  simp only [size, reindex, Fintype.card_congr e.symm, Finset.card_image_of_injective _ hinj,
    Finset.sum_image (fun _ _ _ _ h => hinj h)]

end DGA

/-- Embed any trim DFA into a DGA with identical language and total size. -/
def TrimDFA.toDGA {α : Type u} {σ : Type v} [Fintype α] [Fintype σ]
    [DecidableEq α] [DecidableEq σ] (M : TrimDFA α σ) : DGA α σ where
  start := M.start
  accept := M.accept
  transitions :=
    ((Finset.univ.filter fun p : σ × α => (M.step p.1 p.2).isSome).attach).image fun p =>
      (p.1.1, [p.1.2], (M.step p.1.1 p.1.2).get (by exact (Finset.mem_filter.mp p.2).2))
  nonempty_label := by
    intro t ht
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp ht
    simp
  prefix_free := by
    intro q l₁ q₁ l₂ q₂ h₁ h₂ hpre
    obtain ⟨⟨⟨s₁, a₁⟩, hp₁⟩, _, he₁⟩ := Finset.mem_image.mp h₁
    obtain ⟨⟨⟨s₂, a₂⟩, hp₂⟩, _, he₂⟩ := Finset.mem_image.mp h₂
    simp only [Prod.mk.injEq] at he₁ he₂
    rcases he₁ with ⟨rfl, rfl, rfl⟩
    rcases he₂ with ⟨rfl, rfl, rfl⟩
    have ha : a₁ = a₂ := by simpa using hpre
    subst ha
    exact ⟨rfl, rfl⟩

theorem TrimDFA.mem_transitions_toDGA {α : Type u} {σ : Type v} [Fintype α] [Fintype σ]
    [DecidableEq α] [DecidableEq σ] (M : TrimDFA α σ) {q q' : σ} {l : List α} :
    (q, l, q') ∈ M.toDGA.transitions ↔ ∃ a : α, l = [a] ∧ M.step q a = some q' := by
  simp only [toDGA, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
    Finset.mem_filter, Finset.mem_univ, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨s, a, hs, rfl, rfl, rfl⟩
    exact ⟨a, rfl, (Option.some_get hs).symm⟩
  · rintro ⟨a, rfl, hstep⟩
    refine ⟨q, a, by simp [hstep], rfl, rfl, ?_⟩
    simp [hstep]

theorem TrimDFA.toDGA_accepts {α : Type u} {σ : Type v} [Fintype α] [Fintype σ]
    [DecidableEq α] [DecidableEq σ] (M : TrimDFA α σ) :
    M.toDGA.accepts = M.accepts := by
  have hrun : ∀ (q q' : σ) (w : List α), M.toDGA.RunFrom q w q' ↔ M.evalFrom q w = some q' := by
    intro q q' w
    induction w generalizing q with
    | nil =>
      constructor
      · intro h
        generalize hu : ([] : List α) = u at h
        cases h with
        | nil => rfl
        | cons ht _ =>
          obtain ⟨a, ha, _⟩ := (M.mem_transitions_toDGA).mp ht
          simp [ha] at hu
      · intro h
        have : q = q' := Option.some.inj h
        subst this
        exact DGA.RunFrom.nil q
    | cons a w ih =>
      constructor
      · intro h
        generalize hu : a :: w = u at h
        cases h with
        | nil => simp at hu
        | @cons _ q₁ _ l v ht hrest =>
          obtain ⟨b, rfl, hstep⟩ := (M.mem_transitions_toDGA).mp ht
          simp only [List.singleton_append, List.cons.injEq] at hu
          rcases hu with ⟨rfl, rfl⟩
          simp only [List.singleton_append, evalFrom_cons, hstep, Option.bind_some]
          exact (ih q₁).mp hrest
      · intro h
        simp only [evalFrom_cons] at h
        cases hstep : M.step q a with
        | none => simp [hstep] at h
        | some q₁ =>
          simp only [hstep, Option.bind_some] at h
          have ht : (q, [a], q₁) ∈ M.toDGA.transitions :=
            (M.mem_transitions_toDGA).mpr ⟨a, rfl, hstep⟩
          exact DGA.RunFrom.cons ht ((ih q₁).mpr h)
  ext w
  rw [DGA.mem_accepts, TrimDFA.mem_accepts, TrimDFA.eval]
  have hstart : M.toDGA.start = M.start := rfl
  have hacc : M.toDGA.accept = M.accept := rfl
  rw [hstart, hacc]
  exact exists_congr fun q => and_congr_right fun _ => hrun M.start q w

theorem TrimDFA.toDGA_size {α : Type u} {σ : Type v} [Fintype α] [Fintype σ]
    [DecidableEq α] [DecidableEq σ] (M : TrimDFA α σ) :
    M.toDGA.size = M.size := by
  let S := Finset.univ.filter fun p : σ × α => (M.step p.1 p.2).isSome
  let f : { p // p ∈ S } → σ × List α × σ :=
    fun p => (p.1.1, [p.1.2], (M.step p.1.1 p.1.2).get (by exact (Finset.mem_filter.mp p.2).2))
  have hf : Function.Injective f := by
    intro ⟨⟨s₁, a₁⟩, h₁⟩ ⟨⟨s₂, a₂⟩, h₂⟩ h
    simp only [f, Prod.mk.injEq, List.cons.injEq, and_true] at h
    exact Subtype.ext (Prod.ext h.1 h.2.1)
  have hcard : M.toDGA.transitions.card = M.edgeCount := by
    have htr : M.toDGA.transitions = S.attach.image f := rfl
    have hec : M.edgeCount = S.card := rfl
    rw [htr, hec, Finset.card_image_of_injective _ hf, Finset.card_attach]
  have hsum : M.toDGA.transitions.sum (fun t => t.2.1.length) = M.edgeCount := by
    have htr : M.toDGA.transitions = S.attach.image f := rfl
    have hec : M.edgeCount = S.card := rfl
    rw [htr, hec, Finset.sum_image (fun _ _ _ _ h => hf h)]
    simp [f]
  simp only [DGA.size, TrimDFA.size, hcard, hsum]

/-! ### Deterministic Suffix-reading Automata (Definitions 1, 2, 3, and 12) -/

/-- A Deterministic Suffix-reading Automaton (DSA), Definition 1 (`def:suff-reading-aut`). -/
@[ext]
structure DSA (α : Type u) (σ : Type v) where
  /-- Initial state `q^{init}`. -/
  start : σ
  /-- Accepting states `F`. -/
  accept : Set σ
  /-- Finite set of transitions `Δ ⊆ Q × Σ⁺ × Q`. -/
  transitions : Finset (σ × List α × σ)
  /-- Every transition label belongs to `Σ⁺` (is nonempty). -/
  nonempty_label : ∀ t ∈ transitions, t.2.1 ≠ []
  /-- Determinism: no state has two outgoing transitions with the same label. -/
  deterministic : ∀ q l q₁ q₂,
    (q, l, q₁) ∈ transitions → (q, l, q₂) ∈ transitions → q₁ = q₂

namespace DSA

variable {α : Type u} {σ : Type v} {σ' : Type w}

/-- Outgoing transition labels `Out(q)` at state `q` (Definition 1). -/
def out [DecidableEq α] [DecidableEq σ] (A : DSA α σ) (q : σ) : Finset (List α) :=
  (A.transitions.filter fun t => t.1 = q).image fun t => t.2.1

theorem mem_out [DecidableEq α] [DecidableEq σ] (A : DSA α σ) {q : σ} {l : List α} :
    l ∈ A.out q ↔ ∃ q', (q, l, q') ∈ A.transitions := by
  simp only [out, Finset.mem_image, Finset.mem_filter, Prod.exists]
  constructor
  · rintro ⟨a, m, b, ⟨hmem, rfl⟩, rfl⟩
    exact ⟨b, hmem⟩
  · rintro ⟨q', hmem⟩
    exact ⟨q, l, q', ⟨hmem, rfl⟩, rfl⟩

/-- Sum of lengths `|Out(q)| := ∑_{α ∈ Out(q)} |α|` of outgoing labels from `q` (Definition 1). -/
def outSize [DecidableEq α] [DecidableEq σ] (A : DSA α σ) (q : σ) : ℕ :=
  (A.out q).sum List.length

theorem outSize_eq [DecidableEq α] [DecidableEq σ] (A : DSA α σ) (q : σ) :
    A.outSize q = (A.out q).sum List.length := by
  rfl

/-- Total size `|A|` of a DSA: `|Q| + |Δ| + ∑_{(q, α, q') ∈ Δ} |α|` (Definition 1). -/
def size [Fintype σ] (A : DSA α σ) : ℕ :=
  Fintype.card σ + A.transitions.card + A.transitions.sum (fun t => t.2.1.length)

theorem size_eq [Fintype σ] (A : DSA α σ) :
    A.size = Fintype.card σ + A.transitions.card + A.transitions.sum (fun t => t.2.1.length) := by
  rfl

/-- The total label length over `Δ` equals `∑_{q ∈ Q} |Out(q)|`, matching Definition 1 verbatim. -/
theorem sum_label_length_eq_sum_outSize [Fintype σ] [DecidableEq α] [DecidableEq σ]
    (A : DSA α σ) :
    A.transitions.sum (fun t => t.2.1.length) = ∑ q : σ, A.outSize q := by
  have hpart : A.transitions.sum (fun t => t.2.1.length) =
      ∑ q : σ, (A.transitions.filter fun t => t.1 = q).sum (fun t => t.2.1.length) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
  rw [hpart]
  refine Finset.sum_congr rfl fun q _ => ?_
  unfold outSize out
  rw [Finset.sum_image]
  intro ⟨a₁, l₁, b₁⟩ h₁ ⟨a₂, l₂, b₂⟩ h₂ hle
  simp only [Finset.mem_coe, Finset.mem_filter] at h₁ h₂
  rcases h₁ with ⟨hm₁, rfl⟩
  rcases h₂ with ⟨hm₂, rfl⟩
  dsimp only at hle
  subst hle
  exact Prod.ext rfl (Prod.ext rfl (A.deterministic _ _ _ _ hm₁ hm₂))

/-- Total size `|A|` equals `|Q| + |Δ| + ∑_{q ∈ Q} |Out(q)|` (Definition 1). -/
theorem size_eq_sum_outSize [Fintype σ] [DecidableEq α] [DecidableEq σ] (A : DSA α σ) :
    A.size = Fintype.card σ + A.transitions.card + ∑ q : σ, A.outSize q := by
  rw [size, sum_label_length_eq_sum_outSize]

/-- A move `q --[l / w]--> q'` of a DSA (Definition 2 / `def:DSA-moves`):
`t = (q, l, q') ∈ Δ`, `l` is the longest word in `Out(q)` that is a suffix of `w`, and no proper
prefix of `w` has any label in `Out(q)` as a suffix. -/
def IsMove (A : DSA α σ) (q : σ) (l w : List α) (q' : σ) : Prop :=
  (q, l, q') ∈ A.transitions ∧
  l <:+ w ∧
  (∀ l' q'', (q, l', q'') ∈ A.transitions → l' <:+ w → l'.length ≤ l.length) ∧
  (∀ u, u <+: w → u ≠ w → ∀ l' q'', (q, l', q'') ∈ A.transitions → ¬ l' <:+ u)

theorem isMove_iff {A : DSA α σ} {q q' : σ} {l w : List α} :
    A.IsMove q l w q' ↔
      (q, l, q') ∈ A.transitions ∧
      l <:+ w ∧
      (∀ l' q'', (q, l', q'') ∈ A.transitions → l' <:+ w → l'.length ≤ l.length) ∧
      (∀ u, u <+: w → u ≠ w → ∀ l' q'', (q, l', q'') ∈ A.transitions → ¬ l' <:+ u) :=
  Iff.rfl

theorem IsMove.mem_transitions {A : DSA α σ} {q q' : σ} {l w : List α} (h : A.IsMove q l w q') :
    (q, l, q') ∈ A.transitions := h.1

theorem IsMove.isSuffix {A : DSA α σ} {q q' : σ} {l w : List α} (h : A.IsMove q l w q') :
    l <:+ w := h.2.1

theorem IsMove.longest {A : DSA α σ} {q q' : σ} {l w : List α} (h : A.IsMove q l w q') :
    ∀ l' q'', (q, l', q'') ∈ A.transitions → l' <:+ w → l'.length ≤ l.length := h.2.2.1

theorem IsMove.no_proper_prefix {A : DSA α σ} {q q' : σ} {l w : List α} (h : A.IsMove q l w q') :
    ∀ u, u <+: w → u ≠ w → ∀ l' q'', (q, l', q'') ∈ A.transitions → ¬ l' <:+ u := h.2.2.2

theorem IsMove.word_ne_nil {A : DSA α σ} {q q' : σ} {l w : List α}
    (h : A.IsMove q l w q') : w ≠ [] := by
  intro hw
  subst hw
  have := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h.2.1.length_le)
  exact A.nonempty_label _ h.1 this

/-- No prefix of `w` contains any outgoing label from `q` as a suffix (`q --w-->` in Def. 3). -/
def NoMovePrefix (A : DSA α σ) (q : σ) (w : List α) : Prop :=
  ∀ u, u <+: w → ∀ l q', (q, l, q') ∈ A.transitions → ¬ l <:+ u

theorem noMovePrefix_iff {A : DSA α σ} {q : σ} {w : List α} :
    A.NoMovePrefix q w ↔ ∀ u, u <+: w → ∀ l q', (q, l, q') ∈ A.transitions → ¬ l <:+ u :=
  Iff.rfl

theorem noMovePrefix_nil (A : DSA α σ) (q : σ) : A.NoMovePrefix q [] := by
  intro u hu l q' ht hsuf
  have hu' : u = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hu.length_le)
  subst hu'
  have hl' : l = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hsuf.length_le)
  exact A.nonempty_label _ ht hl'

/-- If `w₁` and `w₂` are both prefixes of the same word and both trigger moves from `q`, then
the consumed words, matching labels, and target states all coincide. -/
theorem IsMove.eq_of_prefix_same {A : DSA α σ} {q q₁ q₂ : σ} {l₁ l₂ w₁ w₂ w : List α}
    (h₁ : A.IsMove q l₁ w₁ q₁) (h₂ : A.IsMove q l₂ w₂ q₂)
    (hp₁ : w₁ <+: w) (hp₂ : w₂ <+: w) : w₁ = w₂ ∧ l₁ = l₂ ∧ q₁ = q₂ := by
  have hw : w₁ = w₂ := by
    rcases List.prefix_or_prefix_of_prefix hp₁ hp₂ with h12 | h21
    · by_contra hne
      exact h₂.2.2.2 w₁ h12 hne l₁ q₁ h₁.1 h₁.2.1
    · by_contra hne
      exact h₁.2.2.2 w₂ h21 (Ne.symm hne) l₂ q₂ h₂.1 h₂.2.1
  subst hw
  have hl : l₁ = l₂ :=
    eq_of_isSuffix_of_length_eq h₁.2.1 h₂.2.1
      (le_antisymm (h₂.2.2.1 l₁ q₁ h₁.1 h₁.2.1) (h₁.2.2.1 l₂ q₂ h₂.1 h₂.2.1))
  subst hl
  exact ⟨rfl, rfl, A.deterministic q l₁ q₁ q₂ h₁.1 h₂.1⟩

/-- If some prefix of `w` has a suffix in `Out(q)`, then there exists a move from `q` consuming a
prefix `u` of `w`. -/
theorem exists_isMove_prefix_of_not_noMovePrefix (A : DSA α σ) {q : σ} {w : List α}
    (h : ¬ A.NoMovePrefix q w) :
    ∃ u v l q', w = u ++ v ∧ A.IsMove q l u q' := by
  classical
  have hex : ∃ n : ℕ, ∃ u, u <+: w ∧ u.length = n ∧
      ∃ l q', (q, l, q') ∈ A.transitions ∧ l <:+ u := by
    unfold NoMovePrefix at h
    push Not at h
    obtain ⟨u, hu, l, q', ht, hsuf⟩ := h
    exact ⟨u.length, u, hu, rfl, l, q', ht, hsuf⟩
  obtain ⟨u, hu, hulen, l₀, q₀, ht₀, hsuf₀⟩ := Nat.find_spec hex
  have hmin : ∀ u', u' <+: u → u' ≠ u → ∀ l' q'', (q, l', q'') ∈ A.transitions → ¬ l' <:+ u' := by
    intro u' hu' hne l' q'' ht' hsuf'
    have hlt : u'.length < Nat.find hex := hulen ▸ length_lt_of_isPrefix_ne hu' hne
    exact Nat.find_min hex hlt ⟨u', hu'.trans hu, rfl, l', q'', ht', hsuf'⟩
  let S : Finset (σ × List α × σ) :=
    A.transitions.filter fun t => t.1 = q ∧ t.2.1 <:+ u
  have hSne : S.Nonempty := ⟨(q, l₀, q₀), Finset.mem_filter.mpr ⟨ht₀, rfl, hsuf₀⟩⟩
  obtain ⟨⟨q_m, l, q'⟩, hmem, hmax⟩ := S.exists_max_image (fun t => t.2.1.length) hSne
  simp only [S, Finset.mem_filter] at hmem
  rcases hmem with ⟨ht, hqm, hsuf⟩
  subst hqm
  obtain ⟨v, hv⟩ := hu
  refine ⟨u, v, l, q', hv.symm, ht, hsuf, ?_, hmin⟩
  intro l' q'' ht' hsuf'
  exact hmax (q_m, l', q'') (Finset.mem_filter.mpr ⟨ht', rfl, hsuf'⟩)

/-- `NoMovePrefix A q w` holds iff no prefix of `w` triggers a move from `q`. -/
theorem noMovePrefix_iff_no_move (A : DSA α σ) (q : σ) (w : List α) :
    A.NoMovePrefix q w ↔ ∀ u, u <+: w → ∀ l q', ¬ A.IsMove q l u q' := by
  constructor
  · intro h u hu l q' hmove
    exact h u hu l q' hmove.1 hmove.2.1
  · intro h
    by_contra hnot
    obtain ⟨u, v, l, q', rfl, hmove⟩ := A.exists_isMove_prefix_of_not_noMovePrefix hnot
    exact h u (List.prefix_append u v) l q' hmove

/-- A run of a DSA `A` starting from state `q` on word `w`, reaching state `q'` with unconsumed
dangling suffix `rem` (Definition 3). -/
inductive RunFrom (A : DSA α σ) : σ → List α → σ → List α → Prop
  | stop (q : σ) (rem : List α) (h : A.NoMovePrefix q rem) : RunFrom A q rem q rem
  | step {q q₁ q₂ : σ} {l w₁ w₂ rem : List α}
      (hmove : A.IsMove q l w₁ q₁) (hrest : RunFrom A q₁ w₂ q₂ rem) :
      RunFrom A q (w₁ ++ w₂) q₂ rem

/-- Existence of a DSA run from any state on any word. -/
theorem exists_runFrom (A : DSA α σ) (q : σ) (w : List α) :
    ∃ q' rem, A.RunFrom q w q' rem := by
  induction hlen : w.length using Nat.strong_induction_on generalizing q w with
  | _ n ih =>
    by_cases h : A.NoMovePrefix q w
    · exact ⟨q, w, RunFrom.stop q w h⟩
    · obtain ⟨u, v, l, q₁, rfl, hmove⟩ := A.exists_isMove_prefix_of_not_noMovePrefix h
      have hvlt : v.length < n := by
        have hpos : 0 < u.length := List.length_pos_of_ne_nil hmove.word_ne_nil
        simp only [List.length_append] at hlen
        omega
      obtain ⟨q', rem, hrest⟩ := ih v.length hvlt q₁ v rfl
      exact ⟨q', rem, RunFrom.step hmove hrest⟩

/-- Uniqueness of the endpoint and dangling suffix of a DSA run (Definition 3). -/
theorem RunFrom.unique {A : DSA α σ} {q q₁ q₂ : σ} {w rem₁ rem₂ : List α}
    (h₁ : A.RunFrom q w q₁ rem₁) (h₂ : A.RunFrom q w q₂ rem₂) :
    q₁ = q₂ ∧ rem₁ = rem₂ := by
  induction h₁ generalizing q₂ rem₂ with
  | stop q rem hno =>
    cases h₂ with
    | stop _ _ _ => exact ⟨rfl, rfl⟩
    | @step _ _ _ l w₁ w₂ _ hmove _ =>
      exfalso
      exact hno w₁ (List.prefix_append w₁ w₂) l _ hmove.1 hmove.2.1
  | @step q q_mid q₁ l w₁ w₂ rem₁ hmove _ ih =>
    generalize hu : w₁ ++ w₂ = u at h₂
    cases h₂ with
    | stop _ _ hno =>
      exfalso
      exact hno w₁ (hu ▸ List.prefix_append w₁ w₂) l q_mid hmove.1 hmove.2.1
    | @step _ q_mid' _ l' w₁' w₂' rem₂ hmove' hrest' =>
      obtain ⟨hw, -, hq⟩ := hmove.eq_of_prefix_same hmove'
        (List.prefix_append w₁ w₂) (hu ▸ List.prefix_append w₁' w₂')
      subst hw
      subst hq
      have hw₂ : w₂ = w₂' := List.append_cancel_left hu
      subst hw₂
      exact ih hrest'

/-- Every word has a unique run endpoint and dangling suffix from any state (Section 3). -/
theorem exists_unique_runFrom (A : DSA α σ) (q : σ) (w : List α) :
    ∃! p : σ × List α, A.RunFrom q w p.1 p.2 := by
  obtain ⟨q', rem, hrun⟩ := A.exists_runFrom q w
  exact ⟨(q', rem), hrun, fun ⟨q₂, rem₂⟩ h₂ => Prod.ext (hrun.unique h₂).1.symm
    (hrun.unique h₂).2.symm⟩

/-- Language accepted by a DSA starting from state `q` (accepting run with empty dangling suffix).
-/
def acceptsFrom (A : DSA α σ) (q : σ) : Language α :=
  { w | ∃ q' ∈ A.accept, A.RunFrom q w q' [] }

/-- Language `L(A)` accepted by a DSA `A` (Definition 3). -/
def accepts (A : DSA α σ) : Language α :=
  A.acceptsFrom A.start

theorem accepts_eq_acceptsFrom (A : DSA α σ) : A.accepts = A.acceptsFrom A.start := by
  rfl

theorem mem_acceptsFrom (A : DSA α σ) (q : σ) (w : List α) :
    w ∈ A.acceptsFrom q ↔ ∃ q' ∈ A.accept, A.RunFrom q w q' [] :=
  Iff.rfl

theorem mem_accepts (A : DSA α σ) (w : List α) :
    w ∈ A.accepts ↔ ∃ q' ∈ A.accept, A.RunFrom A.start w q' [] :=
  Iff.rfl

theorem nil_mem_acceptsFrom_iff (A : DSA α σ) (q : σ) :
    [] ∈ A.acceptsFrom q ↔ q ∈ A.accept := by
  constructor
  · rintro ⟨q', hq', hrun⟩
    have := (RunFrom.stop q [] (A.noMovePrefix_nil q)).unique hrun
    exact this.1 ▸ hq'
  · intro hq
    exact ⟨q, hq, RunFrom.stop q [] (A.noMovePrefix_nil q)⟩

theorem acceptsFrom_step_iff {A : DSA α σ} {q q₁ : σ} {l w₁ w₂ : List α}
    (hmove : A.IsMove q l w₁ q₁) :
    w₁ ++ w₂ ∈ A.acceptsFrom q ↔ w₂ ∈ A.acceptsFrom q₁ := by
  constructor
  · rintro ⟨q', hq', hrun⟩
    obtain ⟨q₂, rem, hrest⟩ := A.exists_runFrom q₁ w₂
    obtain ⟨rfl, rfl⟩ := (RunFrom.step hmove hrest).unique hrun
    exact ⟨q₂, hq', hrest⟩
  · rintro ⟨q', hq', hrest⟩
    exact ⟨q', hq', RunFrom.step hmove hrest⟩

/-- A DSA is well-formed (Definition 12 / `def:well-formed-dsa`) if for every state `q`, no
outgoing label `α ∈ Out(q)` is a suffix of a proper prefix of another outgoing label
`β ∈ Out(q)`. -/
def IsWellFormed (A : DSA α σ) : Prop :=
  ∀ q l₁ q₁ l₂ q₂,
    (q, l₁, q₁) ∈ A.transitions → (q, l₂, q₂) ∈ A.transitions →
    ∀ p, p <+: l₂ → p ≠ l₂ → ¬ l₁ <:+ p

theorem isWellFormed_iff {A : DSA α σ} :
    A.IsWellFormed ↔
      ∀ q l₁ q₁ l₂ q₂,
        (q, l₁, q₁) ∈ A.transitions → (q, l₂, q₂) ∈ A.transitions →
        ∀ p, p <+: l₂ → p ≠ l₂ → ¬ l₁ <:+ p :=
  Iff.rfl

/-- Reindex the state space of a DSA along an equivalence. -/
def reindex [DecidableEq α] [DecidableEq σ'] (e : σ ≃ σ') (A : DSA α σ) : DSA α σ' where
  start := e A.start
  accept := e.symm ⁻¹' A.accept
  transitions := A.transitions.image fun t => (e t.1, t.2.1, e t.2.2)
  nonempty_label := by
    intro t ht
    obtain ⟨t₀, ht₀, rfl⟩ := Finset.mem_image.mp ht
    exact A.nonempty_label t₀ ht₀
  deterministic := by
    intro q l q₁ q₂ h₁ h₂
    obtain ⟨⟨a₁, m₁, b₁⟩, hm₁, he₁⟩ := Finset.mem_image.mp h₁
    obtain ⟨⟨a₂, m₂, b₂⟩, hm₂, he₂⟩ := Finset.mem_image.mp h₂
    simp only [Prod.mk.injEq] at he₁ he₂
    rcases he₁ with ⟨hq₁, hl₁, hq₁'⟩
    rcases he₂ with ⟨hq₂, hl₂, hq₂'⟩
    subst hq₁ hl₁ hq₁' hq₂'
    have ha' : a₂ = a₁ := e.injective hq₂
    subst ha'
    subst hl₂
    exact congrArg e (A.deterministic _ _ _ _ hm₁ hm₂)

theorem mem_transitions_reindex [DecidableEq α] [DecidableEq σ'] (e : σ ≃ σ') (A : DSA α σ)
    {q q' : σ} {l : List α} :
    (e q, l, e q') ∈ (A.reindex e).transitions ↔ (q, l, q') ∈ A.transitions := by
  simp only [reindex, Finset.mem_image, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨a, m, b, hm, h1, rfl, h3⟩
    have := e.injective h1
    have := e.injective h3
    subst_vars
    exact hm
  · intro h
    exact ⟨q, l, q', h, rfl, rfl, rfl⟩

theorem isMove_reindex [DecidableEq α] [DecidableEq σ'] (e : σ ≃ σ') (A : DSA α σ)
    {q q' : σ} {l w : List α} :
    (A.reindex e).IsMove (e q) l w (e q') ↔ A.IsMove q l w q' := by
  unfold IsMove
  rw [mem_transitions_reindex]
  constructor
  · rintro ⟨ht, hsuf, hmax, hpre⟩
    refine ⟨ht, hsuf, ?_, ?_⟩
    · intro l' q'' ht' hsuf'
      exact hmax l' (e q'') ((mem_transitions_reindex e A).mpr ht') hsuf'
    · intro u hu hne l' q'' ht'
      exact hpre u hu hne l' (e q'') ((mem_transitions_reindex e A).mpr ht')
  · rintro ⟨ht, hsuf, hmax, hpre⟩
    refine ⟨ht, hsuf, ?_, ?_⟩
    · intro l' q'' ht' hsuf'
      have ht'' : (q, l', e.symm q'') ∈ A.transitions := by
        rw [← mem_transitions_reindex e A, Equiv.apply_symm_apply]
        exact ht'
      exact hmax l' (e.symm q'') ht'' hsuf'
    · intro u hu hne l' q'' ht'
      have ht'' : (q, l', e.symm q'') ∈ A.transitions := by
        rw [← mem_transitions_reindex e A, Equiv.apply_symm_apply]
        exact ht'
      exact hpre u hu hne l' (e.symm q'') ht''

theorem runFrom_reindex [DecidableEq α] [DecidableEq σ'] (e : σ ≃ σ') (A : DSA α σ)
    {q q' : σ} {w rem : List α} :
    (A.reindex e).RunFrom (e q) w (e q') rem ↔ A.RunFrom q w q' rem := by
  constructor
  · intro h
    generalize hs : e q = s at h
    generalize ht : e q' = t at h
    induction h generalizing q q' with
    | stop r rem hno =>
      have : q = q' := e.injective (hs.trans ht.symm)
      subst this
      refine RunFrom.stop q rem fun u hu l q'' ht' => ?_
      exact hno u hu l (e q'') (hs ▸ (mem_transitions_reindex e A).mpr ht')
    | @step r₁ r₂ r₃ l w₁ w₂ rem hmove _ ih =>
      have hmove' : A.IsMove q l w₁ (e.symm r₂) := by
        rw [← isMove_reindex e A, Equiv.apply_symm_apply, hs]
        exact hmove
      exact RunFrom.step hmove' (ih (Equiv.apply_symm_apply e r₂) ht)
  · intro h
    induction h with
    | stop q rem hno =>
      refine RunFrom.stop (e q) rem fun u hu l q'' ht' => ?_
      have ht'' : (q, l, e.symm q'') ∈ A.transitions := by
        rw [← mem_transitions_reindex e A, Equiv.apply_symm_apply]
        exact ht'
      exact hno u hu l (e.symm q'') ht''
    | step hmove _ ih =>
      exact RunFrom.step ((isMove_reindex e A).mpr hmove) ih

theorem reindex_start [DecidableEq α] [DecidableEq σ'] (e : σ ≃ σ') (A : DSA α σ) :
    (A.reindex e).start = e A.start := by
  rfl

theorem mem_reindex_accept [DecidableEq α] [DecidableEq σ'] (e : σ ≃ σ') (A : DSA α σ)
    (q : σ') :
    q ∈ (A.reindex e).accept ↔ e.symm q ∈ A.accept :=
  Iff.rfl

theorem mem_reindex_accept_apply [DecidableEq α] [DecidableEq σ'] (e : σ ≃ σ') (A : DSA α σ)
    (q : σ) :
    e q ∈ (A.reindex e).accept ↔ q ∈ A.accept := by
  rw [mem_reindex_accept, Equiv.symm_apply_apply]

theorem accepts_reindex [DecidableEq α] [DecidableEq σ'] (e : σ ≃ σ') (A : DSA α σ) :
    (A.reindex e).accepts = A.accepts := by
  ext w
  rw [mem_accepts, mem_accepts]
  have hstart : (A.reindex e).start = e A.start := rfl
  have hacc : ∀ q, q ∈ (A.reindex e).accept ↔ e.symm q ∈ A.accept := fun _ => Iff.rfl
  rw [hstart]
  constructor
  · rintro ⟨q, hq, hrun⟩
    refine ⟨e.symm q, (hacc q).mp hq, ?_⟩
    exact (runFrom_reindex e A).mp (by simpa using hrun)
  · rintro ⟨q, hq, hrun⟩
    exact ⟨e q, (hacc (e q)).mpr (by simpa using hq), (runFrom_reindex e A).mpr hrun⟩

theorem size_reindex [Fintype σ] [Fintype σ'] [DecidableEq α] [DecidableEq σ']
    (e : σ ≃ σ') (A : DSA α σ) :
    (A.reindex e).size = A.size := by
  have hinj : Function.Injective (fun t : σ × List α × σ => (e t.1, t.2.1, e t.2.2)) := by
    intro ⟨a₁, l₁, b₁⟩ ⟨a₂, l₂, b₂⟩ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (e.injective h.1) (Prod.ext h.2.1 (e.injective h.2.2))
  simp only [size, reindex, Fintype.card_congr e.symm, Finset.card_image_of_injective _ hinj,
    Finset.sum_image (fun _ _ _ _ h => hinj h)]

theorem isWellFormed_reindex [DecidableEq α] [DecidableEq σ'] (e : σ ≃ σ') (A : DSA α σ) :
    (A.reindex e).IsWellFormed ↔ A.IsWellFormed := by
  constructor
  · intro h q l₁ q₁ l₂ q₂ h₁ h₂ p hp hne
    exact h (e q) l₁ (e q₁) l₂ (e q₂)
      ((mem_transitions_reindex e A).mpr h₁) ((mem_transitions_reindex e A).mpr h₂) p hp hne
  · intro h q l₁ q₁ l₂ q₂ h₁ h₂ p hp hne
    have h₁' : (e.symm q, l₁, e.symm q₁) ∈ A.transitions := by
      rw [← mem_transitions_reindex e A]; simpa using h₁
    have h₂' : (e.symm q, l₂, e.symm q₂) ∈ A.transitions := by
      rw [← mem_transitions_reindex e A]; simpa using h₂
    exact h (e.symm q) l₁ (e.symm q₁) l₂ (e.symm q₂) h₁' h₂' p hp hne

/-! ### Complete DFA as an equivalent DSA (Section 4) -/

/-- View a complete DFA `M` as a DSA with `Out(q) = {[a] | a ∈ Σ}` for every state `q`. -/
def ofDFA [Fintype α] [Fintype σ] [DecidableEq α] [DecidableEq σ] (M : DFA α σ) : DSA α σ where
  start := M.start
  accept := M.accept
  transitions := Finset.univ.image fun p : σ × α => (p.1, [p.2], M.step p.1 p.2)
  nonempty_label := by
    intro t ht
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp ht
    simp
  deterministic := by
    intro q l q₁ q₂ h₁ h₂
    obtain ⟨⟨s₁, a₁⟩, _, he₁⟩ := Finset.mem_image.mp h₁
    obtain ⟨⟨s₂, a₂⟩, _, he₂⟩ := Finset.mem_image.mp h₂
    simp only [Prod.mk.injEq] at he₁ he₂
    rcases he₁ with ⟨hs₁, hl₁, hq₁⟩
    rcases he₂ with ⟨hs₂, hl₂, hq₂⟩
    subst hs₁ hl₁ hq₁ hs₂ hq₂
    have ha : a₂ = a₁ := (List.cons.inj hl₂).1
    subst ha
    rfl

theorem mem_transitions_ofDFA [Fintype α] [Fintype σ] [DecidableEq α] [DecidableEq σ]
    (M : DFA α σ) {q q' : σ} {l : List α} :
    (q, l, q') ∈ (ofDFA M).transitions ↔ ∃ a : α, l = [a] ∧ M.step q a = q' := by
  simp only [ofDFA, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨s, a, rfl, rfl, rfl⟩
    exact ⟨a, rfl, rfl⟩
  · rintro ⟨a, rfl, rfl⟩
    exact ⟨q, a, rfl, rfl, rfl⟩

theorem ofDFA_isMove_singleton [Fintype α] [Fintype σ] [DecidableEq α] [DecidableEq σ]
    (M : DFA α σ) (q : σ) (a : α) :
    (ofDFA M).IsMove q [a] [a] (M.step q a) := by
  refine ⟨(mem_transitions_ofDFA M).mpr ⟨a, rfl, rfl⟩, List.suffix_refl _, ?_, ?_⟩
  · intro l' q'' ht' _
    obtain ⟨b, rfl, _⟩ := (mem_transitions_ofDFA M).mp ht'
    simp
  · intro u hu hne l' q'' ht' hsuf
    have hu0 : u = [] := by
      have := length_lt_of_isPrefix_ne hu hne
      simp only [List.length_singleton] at this
      exact List.eq_nil_of_length_eq_zero (by omega)
    subst hu0
    exact (ofDFA M).nonempty_label _ ht'
      (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hsuf.length_le))

/-- Every complete DFA is language-equivalent to its embedded DSA `DSA.ofDFA M` (Section 4). -/
theorem ofDFA_accepts [Fintype α] [Fintype σ] [DecidableEq α] [DecidableEq σ] (M : DFA α σ) :
    (ofDFA M).accepts = M.accepts := by
  have hrun : ∀ (q : σ) (w : List α), (ofDFA M).RunFrom q w (M.evalFrom q w) [] := by
    intro q w
    induction w generalizing q with
    | nil => exact RunFrom.stop q [] ((ofDFA M).noMovePrefix_nil q)
    | cons a w ih =>
      exact RunFrom.step (ofDFA_isMove_singleton M q a) (ih (M.step q a))
  ext w
  simp only [mem_accepts, DFA.mem_accepts, DFA.eval]
  constructor
  · rintro ⟨q', hq', h⟩
    have := (hrun M.start w).unique h
    exact this.1 ▸ hq'
  · intro h
    exact ⟨M.evalFrom M.start w, h, hrun M.start w⟩

/-- The DSA `DSA.ofDFA M` has the exact same total size as the complete DFA `M`. -/
theorem ofDFA_size [Fintype α] [Fintype σ] [DecidableEq α] [DecidableEq σ] (M : DFA α σ) :
    (ofDFA M).size = completeDFASize M := by
  have hinj : Function.Injective (fun p : σ × α => (p.1, [p.2], M.step p.1 p.2)) := by
    intro ⟨s₁, a₁⟩ ⟨s₂, a₂⟩ h
    simp only [Prod.mk.injEq, List.cons.injEq, and_true] at h
    exact Prod.ext h.1 h.2.1
  simp only [size, ofDFA, completeDFASize, Finset.card_image_of_injective _ hinj,
    Finset.card_univ, Fintype.card_prod, Finset.sum_image (fun _ _ _ _ h => hinj h),
    List.length_singleton, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_id]

/-! ### Pruning non-well-formed transitions (Section 6) -/

/-- Remove every transition `(q, l₂, q₂)` whose label `l₂` has a proper prefix ending in some
outgoing label from `q`. Such transitions can never fire in any move, so pruning yields a
well-formed DSA with identical language and at most the same size. -/
noncomputable def toWellFormed (A : DSA α σ) : DSA α σ := by
  classical
  exact
    { start := A.start
      accept := A.accept
      transitions := A.transitions.filter fun t =>
        ¬ ∃ l₁ q₁, (t.1, l₁, q₁) ∈ A.transitions ∧ ∃ p, p <+: t.2.1 ∧ p ≠ t.2.1 ∧ l₁ <:+ p
      nonempty_label := fun t ht => A.nonempty_label t (Finset.mem_filter.mp ht).1
      deterministic := fun q l q₁ q₂ h₁ h₂ =>
        A.deterministic q l q₁ q₂ (Finset.mem_filter.mp h₁).1 (Finset.mem_filter.mp h₂).1 }

theorem mem_transitions_toWellFormed (A : DSA α σ) {q q' : σ} {l : List α} :
    (q, l, q') ∈ A.toWellFormed.transitions ↔
      (q, l, q') ∈ A.transitions ∧
        ¬ ∃ l₁ q₁, (q, l₁, q₁) ∈ A.transitions ∧ ∃ p, p <+: l ∧ p ≠ l ∧ l₁ <:+ p := by
  classical
  simp [toWellFormed]

/-- `A.toWellFormed` is always well-formed. -/
theorem isWellFormed_toWellFormed (A : DSA α σ) : A.toWellFormed.IsWellFormed := by
  intro q l₁ q₁ l₂ q₂ h₁ h₂ p hp hne hsuf
  have h₁' := ((mem_transitions_toWellFormed A).mp h₁).1
  have h₂' := ((mem_transitions_toWellFormed A).mp h₂).2
  exact h₂' ⟨l₁, q₁, h₁', p, hp, hne, hsuf⟩

/-- Every move of `A` uses a transition surviving in `A.toWellFormed`. -/
theorem isMove_iff_toWellFormed (A : DSA α σ) {q q' : σ} {l w : List α} :
    A.IsMove q l w q' ↔ A.toWellFormed.IsMove q l w q' := by
  classical
  constructor
  · rintro ⟨ht, hsuf, hmax, hpre⟩
    have htsurv : (q, l, q') ∈ A.toWellFormed.transitions := by
      rw [mem_transitions_toWellFormed]
      refine ⟨ht, ?_⟩
      rintro ⟨l₁, q₁, ht₁, p, hp, hne, hsuf₁⟩
      obtain ⟨x, rfl⟩ := hsuf
      obtain ⟨y, hy⟩ := hp
      have hxp_pre : x ++ p <+: x ++ l := by
        refine ⟨y, ?_⟩
        rw [List.append_assoc, hy]
      have hxp_ne : x ++ p ≠ x ++ l := by
        intro h
        exact hne (List.append_cancel_left h)
      have hl₁_suf : l₁ <:+ x ++ p := hsuf₁.trans (List.suffix_append x p)
      exact hpre (x ++ p) hxp_pre hxp_ne l₁ q₁ ht₁ hl₁_suf
    refine ⟨htsurv, hsuf, ?_, ?_⟩
    · intro l' q'' ht' hsuf'
      exact hmax l' q'' ((mem_transitions_toWellFormed A).mp ht').1 hsuf'
    · intro u hu hne l' q'' ht'
      exact hpre u hu hne l' q'' ((mem_transitions_toWellFormed A).mp ht').1
  · rintro ⟨ht, hsuf, hmax, hpre⟩
    have htA := ((mem_transitions_toWellFormed A).mp ht).1
    have hnoA : ∀ u, u <+: w → u ≠ w → ∀ l' q'', (q, l', q'') ∈ A.transitions → ¬ l' <:+ u := by
      intro u hu hne l' q'' ht' hsuf'
      have hex : ∃ n : ℕ, ∃ l₀ q₀, (q, l₀, q₀) ∈ A.transitions ∧ l₀.length = n ∧
          ∃ u₀, u₀ <+: w ∧ u₀ ≠ w ∧ l₀ <:+ u₀ :=
        ⟨l'.length, l', q'', ht', rfl, u, hu, hne, hsuf'⟩
      obtain ⟨l₀, q₀, ht₀, hlen₀, u₀, hu₀, hne₀, hsuf₀⟩ := Nat.find_spec hex
      have hsurv₀ : (q, l₀, q₀) ∈ A.toWellFormed.transitions := by
        rw [mem_transitions_toWellFormed]
        refine ⟨ht₀, ?_⟩
        rintro ⟨l₁, q₁, ht₁, p, hp, hpne, hsuf₁⟩
        obtain ⟨x, rfl⟩ := hsuf₀
        have ⟨y, hy⟩ := hp
        have hxp_pre : x ++ p <+: w :=
          List.IsPrefix.trans ⟨y, by rw [List.append_assoc, hy]⟩ hu₀
        have hxp_ne : x ++ p ≠ w := by
          intro h
          have hlt : (x ++ p).length < (x ++ l₀).length := by
            simp only [List.length_append]
            have := length_lt_of_isPrefix_ne hp hpne
            omega
          have hle : (x ++ l₀).length ≤ w.length := hu₀.length_le
          rw [h] at hlt
          omega
        have hl₁_lt : l₁.length < Nat.find hex := by
          have h1 : l₁.length ≤ p.length := hsuf₁.length_le
          have h2 : p.length < l₀.length := length_lt_of_isPrefix_ne hp hpne
          omega
        exact Nat.find_min hex hl₁_lt
          ⟨l₁, q₁, ht₁, rfl, x ++ p, hxp_pre, hxp_ne, hsuf₁.trans (List.suffix_append x p)⟩
      exact hpre u₀ hu₀ hne₀ l₀ q₀ hsurv₀ hsuf₀
    refine ⟨htA, hsuf, ?_, hnoA⟩
    intro l' q'' ht' hsuf'
    by_cases hsurv' : (q, l', q'') ∈ A.toWellFormed.transitions
    · exact hmax l' q'' hsurv' hsuf'
    · exfalso
      rw [mem_transitions_toWellFormed] at hsurv'
      push Not at hsurv'
      obtain ⟨l₁, q₁, ht₁, p, hp, hpne, hsuf₁⟩ := hsurv' ht'
      obtain ⟨x, rfl⟩ := hsuf'
      obtain ⟨y, hy⟩ := hp
      have hxp_pre : x ++ p <+: x ++ l' := ⟨y, by rw [List.append_assoc, hy]⟩
      have hxp_ne : x ++ p ≠ x ++ l' := fun h => hpne (List.append_cancel_left h)
      exact hnoA (x ++ p) hxp_pre hxp_ne l₁ q₁ ht₁ (hsuf₁.trans (List.suffix_append x p))

/-- Pruning to a well-formed DSA preserves the accepted language. -/
theorem accepts_toWellFormed (A : DSA α σ) : A.toWellFormed.accepts = A.accepts := by
  have hrun : ∀ q q' w rem, A.toWellFormed.RunFrom q w q' rem ↔ A.RunFrom q w q' rem := by
    intro q q' w rem
    constructor
    · intro h
      induction h with
      | stop q rem hno =>
        refine RunFrom.stop q rem ?_
        rw [noMovePrefix_iff_no_move] at hno ⊢
        intro u hu l q'' hmove
        exact hno u hu l q'' ((isMove_iff_toWellFormed A).mp hmove)
      | step hmove _ ih =>
        exact RunFrom.step ((isMove_iff_toWellFormed A).mpr hmove) ih
    · intro h
      induction h with
      | stop q rem hno =>
        refine RunFrom.stop q rem ?_
        rw [noMovePrefix_iff_no_move] at hno ⊢
        intro u hu l q'' hmove
        exact hno u hu l q'' ((isMove_iff_toWellFormed A).mpr hmove)
      | step hmove _ ih =>
        exact RunFrom.step ((isMove_iff_toWellFormed A).mp hmove) ih
  ext w
  rw [mem_accepts, mem_accepts]
  have hstart : A.toWellFormed.start = A.start := rfl
  have hacc : A.toWellFormed.accept = A.accept := rfl
  rw [hstart, hacc]
  exact exists_congr fun q' => and_congr_right fun _ => hrun A.start q' w []

/-- Pruning to a well-formed DSA does not increase total size. -/
theorem size_toWellFormed_le [Fintype σ] (A : DSA α σ) : A.toWellFormed.size ≤ A.size := by
  classical
  have hsub : A.toWellFormed.transitions ⊆ A.transitions := by
    intro t ht
    exact ((mem_transitions_toWellFormed A).mp ht).1
  unfold size
  have hc : A.toWellFormed.transitions.card ≤ A.transitions.card := Finset.card_le_card hsub
  have hs : A.toWellFormed.transitions.sum (fun t => t.2.1.length) ≤
      A.transitions.sum (fun t => t.2.1.length) :=
    Finset.sum_le_sum_of_subset hsub
  omega

/-- Strictly smaller size when pruning a non-well-formed DSA (Section 6). -/
theorem size_toWellFormed_lt_of_not_isWellFormed [Fintype σ] {A : DSA α σ}
    (h : ¬ A.IsWellFormed) : A.toWellFormed.size < A.size := by
  classical
  have hsub : A.toWellFormed.transitions ⊆ A.transitions := fun t ht =>
    ((mem_transitions_toWellFormed A).mp ht).1
  have hssub : A.toWellFormed.transitions ⊂ A.transitions := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, ?_⟩
    intro heq
    have hwf : A.IsWellFormed := by
      intro q l₁ q₁ l₂ q₂ h₁ h₂ p hp hne
      exact A.isWellFormed_toWellFormed q l₁ q₁ l₂ q₂ (heq.symm ▸ h₁) (heq.symm ▸ h₂) p hp hne
    exact h hwf
  unfold size
  have hc : A.toWellFormed.transitions.card < A.transitions.card := Finset.card_lt_card hssub
  have hs : A.toWellFormed.transitions.sum (fun t => t.2.1.length) ≤
      A.transitions.sum (fun t => t.2.1.length) :=
    Finset.sum_le_sum_of_subset hsub
  omega

end DSA

/-! ### Minimal automaton size measures (Theorem 1 / `thm:comparing-dsa-with-dfa-dga`) -/

/-- Minimal total size `n_F^{cmp}` of a complete DFA accepting `L`. -/
noncomputable def minCompleteDFASize {α : Type u} [Fintype α] (L : Language α) : ℕ :=
  sInf { n : ℕ | ∃ (σ : Type) (_ : Fintype σ) (M : DFA α σ),
    M.accepts = L ∧ completeDFASize M = n }

/-- Minimal total size `n_F^{trim}` of a trim DFA accepting `L`. -/
noncomputable def minTrimDFASize {α : Type u} [Fintype α] (L : Language α) : ℕ :=
  sInf { n : ℕ | ∃ (σ : Type) (_ : Fintype σ) (M : TrimDFA α σ),
    M.accepts = L ∧ M.size = n }

/-- Minimal total size `n_G^{trim}` of a trim DGA accepting `L`. -/
noncomputable def minTrimDGASize {α : Type u} (L : Language α) : ℕ :=
  sInf { n : ℕ | ∃ (σ : Type) (_ : Fintype σ) (H : DGA α σ),
    H.accepts = L ∧ H.size = n }

/-- Minimal total size `n_S` of a DSA accepting `L`. -/
noncomputable def minDSASize {α : Type u} (L : Language α) : ℕ :=
  sInf { n : ℕ | ∃ (σ : Type) (_ : Fintype σ) (A : DSA α σ),
    A.accepts = L ∧ A.size = n }

/-- Any complete DFA for `L` in any universe gives an upper bound on `minCompleteDFASize L`. -/
theorem minCompleteDFASize_le {α : Type u} {σ : Type v} [Fintype α] [Fintype σ]
    {L : Language α} (M : DFA α σ) (h : M.accepts = L) :
    minCompleteDFASize L ≤ completeDFASize M := by
  let e : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  refine Nat.sInf_le ⟨Fin (Fintype.card σ), inferInstance, M.reindex e, ?_, ?_⟩
  · rw [DFA.accepts_reindex, h]
  · simp [completeDFASize]

/-- Any trim DFA for `L` in any universe gives an upper bound on `minTrimDFASize L`. -/
theorem minTrimDFASize_le {α : Type u} {σ : Type v} [Fintype α] [Fintype σ]
    {L : Language α} (M : TrimDFA α σ) (h : M.accepts = L) :
    minTrimDFASize L ≤ M.size := by
  let e : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  exact Nat.sInf_le ⟨Fin (Fintype.card σ), inferInstance, M.reindex e,
    by rw [TrimDFA.accepts_reindex, h], M.size_reindex e⟩

/-- Any DGA for `L` in any universe gives an upper bound on `minTrimDGASize L`. -/
theorem minTrimDGASize_le {α : Type u} {σ : Type v} [Fintype σ]
    {L : Language α} (H : DGA α σ) (h : H.accepts = L) :
    minTrimDGASize L ≤ H.size := by
  classical
  let e : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  exact Nat.sInf_le ⟨Fin (Fintype.card σ), inferInstance, H.reindex e,
    by rw [DGA.accepts_reindex, h], H.size_reindex e⟩

/-- Any DSA for `L` in any universe gives an upper bound on `minDSASize L`. -/
theorem minDSASize_le {α : Type u} {σ : Type v} [Fintype σ]
    {L : Language α} (A : DSA α σ) (h : A.accepts = L) :
    minDSASize L ≤ A.size := by
  classical
  let e : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  exact Nat.sInf_le ⟨Fin (Fintype.card σ), inferInstance, A.reindex e,
    by rw [DSA.accepts_reindex, h], A.size_reindex e⟩

/-- Every regular language attains `minCompleteDFASize L` at some finite complete DFA. -/
theorem exists_minCompleteDFA {α : Type u} [Fintype α] {L : Language α} (hL : L.IsRegular) :
    ∃ (σ : Type) (_ : Fintype σ) (M : DFA α σ),
      M.accepts = L ∧ completeDFASize M = minCompleteDFASize L := by
  obtain ⟨σ, hfin, M, hM⟩ := Language.isRegular_iff.mp hL
  have hne : { n : ℕ | ∃ (σ : Type) (_ : Fintype σ) (M : DFA α σ),
      M.accepts = L ∧ completeDFASize M = n }.Nonempty :=
    ⟨completeDFASize M, σ, hfin, M, hM, rfl⟩
  exact Nat.sInf_mem hne

/-- Every regular language attains `minDSASize L` at some finite DSA. -/
theorem exists_minDSA {α : Type u} [Finite α] {L : Language α} (hL : L.IsRegular) :
    ∃ (σ : Type) (_ : Fintype σ) (A : DSA α σ),
      A.accepts = L ∧ A.size = minDSASize L := by
  classical
  have : Fintype α := Fintype.ofFinite α
  obtain ⟨σ, hfin, M, hM⟩ := Language.isRegular_iff.mp hL
  have hne : { n : ℕ | ∃ (σ : Type) (_ : Fintype σ) (A : DSA α σ),
      A.accepts = L ∧ A.size = n }.Nonempty :=
    ⟨(DSA.ofDFA M).size, σ, hfin, DSA.ofDFA M, by rw [DSA.ofDFA_accepts, hM], rfl⟩
  exact Nat.sInf_mem hne

/-- Every regular language attains `minTrimDFASize L` at some finite trim DFA. -/
theorem exists_minTrimDFA {α : Type u} [Fintype α] {L : Language α} (hL : L.IsRegular) :
    ∃ (σ : Type) (_ : Fintype σ) (M : TrimDFA α σ),
      M.accepts = L ∧ M.size = minTrimDFASize L := by
  obtain ⟨σ, hfin, M, hM⟩ := Language.isRegular_iff.mp hL
  let M' : TrimDFA α σ := ⟨fun s a => some (M.step s a), M.start, M.accept⟩
  have hM' : M'.accepts = L := by
    have hev : ∀ s w, M'.evalFrom s w = some (M.evalFrom s w) := by
      intro s w
      induction w generalizing s with
      | nil => rfl
      | cons a w ih => exact ih (M.step s a)
    ext w
    rw [TrimDFA.mem_accepts, TrimDFA.eval, ← hM, DFA.mem_accepts, DFA.eval]
    have hs : M'.start = M.start := rfl
    have ha : M'.accept = M.accept := rfl
    rw [hs, ha, hev]
    simp
  have hne : { n : ℕ | ∃ (σ : Type) (_ : Fintype σ) (M : TrimDFA α σ),
      M.accepts = L ∧ M.size = n }.Nonempty :=
    ⟨M'.size, σ, hfin, M', hM', rfl⟩
  exact Nat.sInf_mem hne

/-- Every regular language attains `minTrimDGASize L` at some finite DGA. -/
theorem exists_minTrimDGA {α : Type u} [Finite α] {L : Language α} (hL : L.IsRegular) :
    ∃ (σ : Type) (_ : Fintype σ) (H : DGA α σ),
      H.accepts = L ∧ H.size = minTrimDGASize L := by
  classical
  have : Fintype α := Fintype.ofFinite α
  obtain ⟨σ, hfin, M, hM, _⟩ := exists_minTrimDFA hL
  have hne : { n : ℕ | ∃ (σ : Type) (_ : Fintype σ) (H : DGA α σ),
      H.accepts = L ∧ H.size = n }.Nonempty :=
    ⟨M.toDGA.size, σ, hfin, M.toDGA, by rw [M.toDGA_accepts, hM], rfl⟩
  exact Nat.sInf_mem hne

end Papers.arxiv_2410_22761
