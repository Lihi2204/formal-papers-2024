module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hielke Walinga, Robert Baumgartner, Sicco
   Verwer, "Database-assisted automata learning", arXiv:2406.07208,
   https://arxiv.org/abs/2406.07208. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Languages.MyhillNerode
public import Mathlib.Computability.DFA
public import Mathlib.Data.Finset.Basic
public import TauCeti.Computability.DFAO
import Mathlib.Data.Finset.Union
import Mathlib.Data.List.Infix

/-!
# Core Definitions for Database-Assisted Automata Learning (DAALder)

This module formalizes the foundational objects of Walinga, Baumgartner, and Verwer,
*Database-assisted automata learning* (arXiv:2406.07208):

* Trace databases (`TraceDB`) storing labeled execution traces `(w, y)` of a deterministic
  finite-state automaton (`Mathlib.Computability.DFA`) or Moore machine (`TauCeti.DFAO`);
* Database queries (Section 2.1 and Appendix A.2): `membershipQuery`, bounded `prefixQuery`,
  and `unboundedPrefixQuery`, including the subsumption theorem that `PrefixQuery(t, |t| + 1, 1)`
  recovers membership queries;
* Observation trees / prefix tree acceptors (`ObsTree`), prefix-closed node sets (`ObsTree.nodes`),
  pairwise state consistency (`ObsTree.Consistent`, corresponding to `CheckConsistency` in
  Algorithm 1) and apartness (`ObsTree.Apart`), soundness with respect to `TauCeti.DFAO` and
  `Cslib`'s Myhill–Nerode congruence (`Language.NerodeCongruence`), and the direct database
  prefix-query consistency test noted in Section 6.

## Main definitions

* `Papers.arxiv_2406_07208.LabeledTrace`: an input trace together with its output label.
* `Papers.arxiv_2406_07208.TraceDB`: an ordered database table of labeled traces.
* `Papers.arxiv_2406_07208.TraceDB.prefixQuery`: formal semantics of `PrefixQuery(t, n, k)`
  from Section 2.1 and Appendix A.2.
* `Papers.arxiv_2406_07208.ObsTree`: a finite functional set of observed labeled traces
  forming an observation tree (PTA).
* `Papers.arxiv_2406_07208.ObsTree.Consistent` / `ObsTree.Apart`: pairwise state consistency
  (`CheckConsistency`) and apartness on an observation tree.

## Main results

* `Papers.arxiv_2406_07208.TraceDB.prefixQuery_subsumes_membershipQuery_some` and
  `prefixQuery_subsumes_membershipQuery_none`: `PrefixQuery(t, |t| + 1, 1)` subsumes
  membership queries.
* `Papers.arxiv_2406_07208.ObsTree.consistent_of_eval_eq`, `eval_ne_of_apart`, and
  `not_nerodeCongruence_of_apart`: soundness of pairwise consistency and apartness with respect
  to `TauCeti.DFAO` and `Cslib`'s `Language.NerodeCongruence`.
* `Papers.arxiv_2406_07208.TraceDB.prefixConsistent_iff_obsTree_consistent`: equivalence between
  comparing database prefix queries (Section 6) and observation-tree consistency.
-/

public section

universe u v w

namespace Papers.arxiv_2406_07208

/-- A labeled trace `(word, output)` consisting of an input sequence and its observed output
symbol (Section 2.1, Algorithm 1 input). -/
@[ext]
structure LabeledTrace (α : Type u) (Δ : Type v) where
  /-- The input word (trace) over alphabet `α`. -/
  word : List α
  /-- The observed output label in `Δ`. -/
  output : Δ
  deriving DecidableEq

/-- A database table storing an ordered list of labeled traces (Section 2.1 and Appendix A.2).
Keeping rows as a `List` faithfully reflects that `LIMIT k` prefix queries depend on database
index ordering (Appendix A.2). -/
@[ext]
structure TraceDB (α : Type u) (Δ : Type v) where
  /-- Ordered rows stored in the trace table. -/
  rows : List (LabeledTrace α Δ)

namespace TraceDB

variable {α : Type u} {σ : Type w} {Δ : Type v}

/-- A trace database `D` is consistent with a deterministic automaton with output `M` when every
row's label matches the output reached by `M` on that trace. -/
def ConsistentWith (D : TraceDB α Δ) (M : TauCeti.DFAO α σ Δ) : Prop :=
  ∀ tr ∈ D.rows, M.output (M.eval tr.word) = tr.output

/-- A Boolean-labeled trace database `D` is consistent with a `Mathlib.Computability.DFA` `M`
when every row's Boolean label agrees with acceptance in `M`. -/
def ConsistentWithDFA (D : TraceDB α Bool) (M : DFA α σ) : Prop :=
  ∀ tr ∈ D.rows, (tr.word ∈ M.accepts ↔ tr.output = true)

/-- A trace database is functional (deterministic) if identical input traces always carry the same
output label. -/
def IsFunctional (D : TraceDB α Δ) : Prop :=
  ∀ tr₁ ∈ D.rows, ∀ tr₂ ∈ D.rows, tr₁.word = tr₂.word → tr₁.output = tr₂.output

theorem consistentWith_iff {D : TraceDB α Δ} {M : TauCeti.DFAO α σ Δ} :
    D.ConsistentWith M ↔ ∀ tr ∈ D.rows, M.output (M.eval tr.word) = tr.output :=
  Iff.rfl

theorem consistentWithDFA_iff {D : TraceDB α Bool} {M : DFA α σ} :
    D.ConsistentWithDFA M ↔ ∀ tr ∈ D.rows, (tr.word ∈ M.accepts ↔ tr.output = true) :=
  Iff.rfl

theorem isFunctional_iff {D : TraceDB α Δ} :
    D.IsFunctional ↔
      ∀ tr₁ ∈ D.rows, ∀ tr₂ ∈ D.rows, tr₁.word = tr₂.word → tr₁.output = tr₂.output :=
  Iff.rfl

/-- Any database generated by a deterministic automaton with output is functional. -/
theorem isFunctional_of_consistentWith {D : TraceDB α Δ} {M : TauCeti.DFAO α σ Δ}
    (h : D.ConsistentWith M) : D.IsFunctional := by
  intro tr₁ h₁ tr₂ h₂ hw
  rw [← h tr₁ h₁, ← h tr₂ h₂, hw]

/-- Consistency with a `Bool`-output `TauCeti.DFAO` coincides with DFA consistency for
`M.toDFA {true}`. -/
theorem consistentWith_iff_consistentWithDFA {D : TraceDB α Bool} {M : TauCeti.DFAO α σ Bool} :
    D.ConsistentWith M ↔ D.ConsistentWithDFA (M.toDFA {true}) := by
  constructor
  · intro h tr htr
    rw [TauCeti.DFAO.mem_accepts_toDFA, Set.mem_singleton_iff, h tr htr]
  · intro h tr htr
    have htr' := h tr htr
    rw [TauCeti.DFAO.mem_accepts_toDFA, Set.mem_singleton_iff] at htr'
    cases ho : tr.output
    · cases hm : M.output (M.eval tr.word)
      · rfl
      · exact absurd (htr'.mp hm) (by simp [ho])
    · exact htr'.mpr ho

/-- Incomplete-teacher membership query on database `D` (Section 2.1): returns the output label
of trace `t` if present in `D`, and `none` otherwise. -/
def membershipQuery [DecidableEq α] (D : TraceDB α Δ) (t : List α) : Option Δ :=
  (D.rows.find? (fun tr => decide (tr.word = t))).map LabeledTrace.output

/-- Formal semantics of `PrefixQuery(t, n, k)` (Section 2.1 and Appendix A.2, Snippet 1):
`SELECT * FROM table WHERE trace LIKE t || '%' AND LENGTH(trace) < n LIMIT k`. -/
def prefixQuery [DecidableEq α] (D : TraceDB α Δ) (t : List α) (n k : ℕ) :
    List (LabeledTrace α Δ) :=
  (D.rows.filter (fun tr => decide (t <+: tr.word ∧ tr.word.length < n))).take k

theorem prefixQuery_eq_take_filter [DecidableEq α] (D : TraceDB α Δ) (t : List α) (n k : ℕ) :
    D.prefixQuery t n k =
      (D.rows.filter (fun tr => decide (t <+: tr.word ∧ tr.word.length < n))).take k := by
  rfl

/-- Unbounded-length variant of `PrefixQuery` used in the experiments where `n` is omitted
(Appendix A.2). -/
def unboundedPrefixQuery [DecidableEq α] (D : TraceDB α Δ) (t : List α) (k : ℕ) :
    List (LabeledTrace α Δ) :=
  (D.rows.filter (fun tr => decide (t <+: tr.word))).take k

/-- All traces in `D` having `t` as a prefix (the full prefix query without length/limit caps). -/
def allPrefixTraces [DecidableEq α] (D : TraceDB α Δ) (t : List α) : List (LabeledTrace α Δ) :=
  D.rows.filter (fun tr => decide (t <+: tr.word))

theorem membershipQuery_eq_none_iff [DecidableEq α] {D : TraceDB α Δ} {t : List α} :
    D.membershipQuery t = none ↔ ∀ tr ∈ D.rows, tr.word ≠ t := by
  unfold membershipQuery
  simp [List.find?_eq_none]

theorem membershipQuery_eq_some_iff [DecidableEq α] {D : TraceDB α Δ} (hD : D.IsFunctional)
    {t : List α} {y : Δ} :
    D.membershipQuery t = some y ↔ ⟨t, y⟩ ∈ D.rows := by
  unfold membershipQuery
  constructor
  · intro h
    rcases Option.map_eq_some_iff.mp h with ⟨tr, hfind, rfl⟩
    have hmem : tr ∈ D.rows := List.mem_of_find?_eq_some hfind
    have hpred : tr.word = t := by simpa using List.find?_some hfind
    cases tr
    simp only at hpred ⊢
    subst hpred
    exact hmem
  · intro hmem
    have hex : ∃ tr ∈ D.rows, decide (tr.word = t) = true := ⟨⟨t, y⟩, hmem, by simp⟩
    rcases List.find?_isSome.mpr hex |> Option.isSome_iff_exists.mp with ⟨tr, hfind⟩
    have htr_mem : tr ∈ D.rows := List.mem_of_find?_eq_some hfind
    have htr_w : tr.word = t := by simpa using List.find?_some hfind
    have htr_o : tr.output = y := hD tr htr_mem ⟨t, y⟩ hmem htr_w
    simp [hfind, htr_o]

/-- Every trace returned by `prefixQuery D t n k` belongs to `D`, has `t` as a prefix, and has
length strictly less than `n`. -/
theorem mem_prefixQuery_sound [DecidableEq α] {D : TraceDB α Δ} {t : List α} {n k : ℕ}
    {tr : LabeledTrace α Δ} (h : tr ∈ D.prefixQuery t n k) :
    tr ∈ D.rows ∧ t <+: tr.word ∧ tr.word.length < n := by
  unfold prefixQuery at h
  have hfilt : tr ∈ D.rows.filter (fun tr => decide (t <+: tr.word ∧ tr.word.length < n)) :=
    List.mem_of_mem_take h
  rw [List.mem_filter] at hfilt
  exact ⟨hfilt.1, of_decide_eq_true hfilt.2⟩

/-- `prefixQuery D t n k` returns at most `k` traces. -/
theorem prefixQuery_length_le_limit [DecidableEq α] (D : TraceDB α Δ) (t : List α) (n k : ℕ) :
    (D.prefixQuery t n k).length ≤ k := by
  unfold prefixQuery
  exact List.length_take_le k _

/-- `prefixQuery D t n k` returns at most `D.rows.length` traces. -/
theorem prefixQuery_length_le_rows [DecidableEq α] (D : TraceDB α Δ) (t : List α) (n k : ℕ) :
    (D.prefixQuery t n k).length ≤ D.rows.length := by
  unfold prefixQuery
  exact (List.length_take_le' k _).trans (List.length_filter_le _ _)

/-- When `k` is at least the table size, `prefixQuery D t n k` returns every matching trace. -/
theorem mem_prefixQuery_iff_of_rows_le [DecidableEq α] {D : TraceDB α Δ} {t : List α} {n k : ℕ}
    (hk : D.rows.length ≤ k) {tr : LabeledTrace α Δ} :
    tr ∈ D.prefixQuery t n k ↔ tr ∈ D.rows ∧ t <+: tr.word ∧ tr.word.length < n := by
  unfold prefixQuery
  have hle : (D.rows.filter (fun tr => decide (t <+: tr.word ∧ tr.word.length < n))).length ≤ k :=
    (List.length_filter_le _ _).trans hk
  rw [List.take_of_length_le hle, List.mem_filter]
  simp

/-- Increasing the limit parameter `k` extends the returned list of traces as a prefix. -/
theorem prefixQuery_isPrefix_of_limit_le [DecidableEq α] (D : TraceDB α Δ) (t : List α) (n : ℕ)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    D.prefixQuery t n k₁ <+: D.prefixQuery t n k₂ := by
  unfold prefixQuery
  have htake : ∀ (l : List (LabeledTrace α Δ)), l.take k₁ <+: l.take k₂ := by
    intro l
    have hmin : min k₁ k₂ = k₁ := Nat.min_eq_left hk
    rw [← hmin, ← List.take_take]
    exact List.take_prefix k₁ (l.take k₂)
  exact htake _

/-- Increasing the depth bound `n` only adds matching rows when no limit truncation occurs. -/
theorem prefixQuery_mono_depth [DecidableEq α] {D : TraceDB α Δ} {t : List α} {n₁ n₂ k : ℕ}
    (hn : n₁ ≤ n₂) (hk : D.rows.length ≤ k) {tr : LabeledTrace α Δ}
    (h : tr ∈ D.prefixQuery t n₁ k) :
    tr ∈ D.prefixQuery t n₂ k := by
  rw [mem_prefixQuery_iff_of_rows_le hk] at h ⊢
  exact ⟨h.1, h.2.1, Nat.lt_of_lt_of_le h.2.2 hn⟩

/-- If all traces in `D` have length `< n`, then `unboundedPrefixQuery` coincides with
`prefixQuery`. -/
theorem unboundedPrefixQuery_eq_prefixQuery [DecidableEq α] {D : TraceDB α Δ} {t : List α}
    {n k : ℕ} (hlen : ∀ tr ∈ D.rows, tr.word.length < n) :
    D.unboundedPrefixQuery t k = D.prefixQuery t n k := by
  unfold unboundedPrefixQuery prefixQuery
  congr 1
  apply List.filter_congr
  intro tr htr
  simp [hlen tr htr]

/-- Membership-query subsumption (Section 2.1): `PrefixQuery(t, |t| + 1, 1)` returns a singleton
containing the first row matching `t` whenever `membershipQuery D t = some y`. -/
theorem prefixQuery_subsumes_membershipQuery_some [DecidableEq α] {D : TraceDB α Δ} {t : List α}
    {y : Δ} (h : D.membershipQuery t = some y) :
    ∃ tr : LabeledTrace α Δ,
      D.prefixQuery t (t.length + 1) 1 = [tr] ∧ tr.word = t ∧ tr.output = y := by
  have hpred :
      (fun tr : LabeledTrace α Δ => decide (t <+: tr.word ∧ tr.word.length < t.length + 1)) =
        (fun tr : LabeledTrace α Δ => decide (tr.word = t)) := by
    funext tr
    apply decide_eq_decide.mpr
    constructor
    · rintro ⟨⟨s, hs⟩, hlen⟩
      have hs0 : s.length = 0 := by
        rw [← hs, List.length_append] at hlen
        omega
      rw [List.length_eq_zero_iff.mp hs0, List.append_nil] at hs
      exact hs.symm
    · intro hw
      subst hw
      exact ⟨List.prefix_refl _, Nat.lt_succ_self _⟩
  unfold membershipQuery at h
  rcases Option.map_eq_some_iff.mp h with ⟨tr, hfind, hout⟩
  have hfilt :
      ∀ rows : List (LabeledTrace α Δ),
        rows.find? (fun tr => decide (tr.word = t)) = some tr →
        (rows.filter (fun tr => decide (tr.word = t))).take 1 = [tr] := by
    intro rows
    induction rows with
    | nil => intro hf; simp at hf
    | cons hd tl ih =>
      intro hf
      simp only [List.find?_cons] at hf
      cases hp : decide (hd.word = t)
      · rw [hp] at hf
        simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte]
        exact ih hf
      · rw [hp] at hf
        injection hf with htr
        subst htr
        simp [hp]
  refine ⟨tr, ?_, by simpa using List.find?_some hfind, hout⟩
  unfold prefixQuery
  rw [hpred, hfilt D.rows hfind]

/-- `PrefixQuery(t, |t| + 1, 1)` returns the empty list if and only if `membershipQuery D t = none`.
-/
theorem prefixQuery_subsumes_membershipQuery_none [DecidableEq α] {D : TraceDB α Δ} {t : List α} :
    D.prefixQuery t (t.length + 1) 1 = [] ↔ D.membershipQuery t = none := by
  constructor
  · intro hempty
    rw [membershipQuery_eq_none_iff]
    intro tr htr hw
    have hfilt_ne :
        D.rows.filter (fun tr => decide (t <+: tr.word ∧ tr.word.length < t.length + 1)) ≠ [] := by
      intro hnil
      have hmem : tr ∈
          D.rows.filter (fun tr => decide (t <+: tr.word ∧ tr.word.length < t.length + 1)) := by
        rw [List.mem_filter]
        refine ⟨htr, decide_eq_true ⟨?_, ?_⟩⟩
        · rw [hw]
        · rw [hw]; exact Nat.lt_succ_self _
      rw [hnil] at hmem
      simp at hmem
    unfold prefixQuery at hempty
    cases hf : D.rows.filter (fun tr => decide (t <+: tr.word ∧ tr.word.length < t.length + 1))
    · exact hfilt_ne hf
    · rw [hf] at hempty
      simp at hempty
  · intro hnone
    rw [membershipQuery_eq_none_iff] at hnone
    unfold prefixQuery
    have hnil :
        D.rows.filter (fun tr => decide (t <+: tr.word ∧ tr.word.length < t.length + 1)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro tr htr hdec
      rcases of_decide_eq_true hdec with ⟨⟨s, hs⟩, hlen⟩
      have hs0 : s.length = 0 := by
        rw [← hs, List.length_append] at hlen
        omega
      rw [List.length_eq_zero_iff.mp hs0, List.append_nil] at hs
      exact hnone tr htr hs.symm
    rw [hnil]
    rfl

/-- Every trace returned by `prefixQuery` agrees with any automaton `M` consistent with `D`. -/
theorem prefixQuery_consistentWith [DecidableEq α] {D : TraceDB α Δ} {M : TauCeti.DFAO α σ Δ}
    (hD : D.ConsistentWith M) {t : List α} {n k : ℕ} {tr : LabeledTrace α Δ}
    (htr : tr ∈ D.prefixQuery t n k) :
    M.output (M.eval tr.word) = tr.output :=
  hD tr (mem_prefixQuery_sound htr).1

theorem mem_allPrefixTraces_iff [DecidableEq α] {D : TraceDB α Δ} {t : List α}
    {tr : LabeledTrace α Δ} :
    tr ∈ D.allPrefixTraces t ↔ tr ∈ D.rows ∧ t <+: tr.word := by
  unfold allPrefixTraces
  simp [List.mem_filter]

/-- Direct database prefix-query consistency test (Section 6): two access traces `p` and `q` are
prefix-consistent in `D` when comparing their full prefix queries yields no common suffix with
conflicting output labels. -/
def prefixConsistent [DecidableEq α] (D : TraceDB α Δ) (p q : List α) : Prop :=
  ∀ t₁ ∈ D.allPrefixTraces p, ∀ t₂ ∈ D.allPrefixTraces q,
    t₁.word.drop p.length = t₂.word.drop q.length → t₁.output = t₂.output

theorem prefixConsistent_iff [DecidableEq α] {D : TraceDB α Δ} {p q : List α} :
    D.prefixConsistent p q ↔
      ∀ t₁ ∈ D.allPrefixTraces p, ∀ t₂ ∈ D.allPrefixTraces q,
        t₁.word.drop p.length = t₂.word.drop q.length → t₁.output = t₂.output :=
  Iff.rfl

end TraceDB

/-- An observation tree (prefix tree acceptor, PTA) represented canonically by its finite
functional set of observed labeled traces (Section 1 and Section 2.2). -/
@[ext]
structure ObsTree (α : Type u) (Δ : Type v) where
  /-- Observed labeled traces currently stored in the tree. -/
  traces : Finset (LabeledTrace α Δ)
  /-- Determinism: each observed input word carries a unique output label. -/
  functional : ∀ t₁ ∈ traces, ∀ t₂ ∈ traces, t₁.word = t₂.word → t₁.output = t₂.output

namespace ObsTree

variable {α : Type u} {σ : Type w} {Δ : Type v}

/-- The empty observation tree containing no observed traces (only the root node `[]`). -/
def empty : ObsTree α Δ where
  traces := ∅
  functional := by intro _ h; simp at h

@[simp]
theorem empty_traces : (empty : ObsTree α Δ).traces = ∅ := by
  rfl

/-- Convert a functional trace database into an observation tree. -/
def ofTraceDB [DecidableEq α] [DecidableEq Δ] (D : TraceDB α Δ) (hD : D.IsFunctional) :
    ObsTree α Δ where
  traces := D.rows.toFinset
  functional := by
    intro t₁ h₁ t₂ h₂ hw
    exact hD t₁ (List.mem_toFinset.mp h₁) t₂ (List.mem_toFinset.mp h₂) hw

@[simp]
theorem mem_ofTraceDB_traces [DecidableEq α] [DecidableEq Δ] {D : TraceDB α Δ}
    (hD : D.IsFunctional) {tr : LabeledTrace α Δ} :
    tr ∈ (ofTraceDB D hD).traces ↔ tr ∈ D.rows := by
  simp [ofTraceDB]

/-- Insert a batch of traces (for example from `PrefixQuery` or `ProcessCounterExample`) into an
observation tree, preserving determinism. -/
def insertTraces [DecidableEq α] [DecidableEq Δ] (T : ObsTree α Δ)
    (xs : List (LabeledTrace α Δ))
    (hcompat : ∀ t₁ ∈ T.traces ∪ xs.toFinset, ∀ t₂ ∈ T.traces ∪ xs.toFinset,
      t₁.word = t₂.word → t₁.output = t₂.output) :
    ObsTree α Δ where
  traces := T.traces ∪ xs.toFinset
  functional := hcompat

@[simp]
theorem insertTraces_traces [DecidableEq α] [DecidableEq Δ] (T : ObsTree α Δ)
    (xs : List (LabeledTrace α Δ)) (hcompat) :
    (T.insertTraces xs hcompat).traces = T.traces ∪ xs.toFinset := by
  rfl

theorem subset_insertTraces [DecidableEq α] [DecidableEq Δ] (T : ObsTree α Δ)
    (xs : List (LabeledTrace α Δ)) (hcompat) :
    T.traces ⊆ (T.insertTraces xs hcompat).traces :=
  Finset.subset_union_left

private def obsSubtype [DecidableEq α] (T : ObsTree α Δ) (w : List α) :
    { o : Option Δ // ∀ y : Δ, o = some y ↔ ⟨w, y⟩ ∈ T.traces } :=
  have hsub : ∀ s : Multiset (LabeledTrace α Δ),
      Subsingleton { o : Option Δ // ∀ y : Δ, o = some y ↔ ⟨w, y⟩ ∈ s } := fun s =>
    ⟨fun ⟨o₁, h₁⟩ ⟨o₂, h₂⟩ => by
      apply Subtype.ext
      cases o₁ with
      | none =>
        cases o₂ with
        | none => rfl
        | some y => exact absurd ((h₁ y).mpr ((h₂ y).mp rfl)) (by simp)
      | some y₁ =>
        cases o₂ with
        | none => exact absurd ((h₂ y₁).mpr ((h₁ y₁).mp rfl)) (by simp)
        | some y₂ => exact (h₁ y₂).mpr ((h₂ y₂).mp rfl)⟩
  @Quot.recOnSubsingleton _ _
    (fun s : Multiset (LabeledTrace α Δ) =>
      (∀ t₁ ∈ s, ∀ t₂ ∈ s, t₁.word = t₂.word → t₁.output = t₂.output) →
      { o : Option Δ // ∀ y : Δ, o = some y ↔ ⟨w, y⟩ ∈ s })
    (fun a => ⟨fun f g => funext fun h => (hsub (Quot.mk _ a)).elim (f h) (g h)⟩)
    T.traces.1
    (fun l hfunc =>
      ⟨(l.find? (fun tr => decide (tr.word = w))).map LabeledTrace.output, fun y => by
        constructor
        · intro h
          rcases Option.map_eq_some_iff.mp h with ⟨tr, hfind, rfl⟩
          have hmem : tr ∈ l := List.mem_of_find?_eq_some hfind
          have hw : tr.word = w := by simpa using List.find?_some hfind
          cases tr
          simp only at hw ⊢
          subst hw
          exact hmem
        · intro hmem
          have hex : ∃ tr ∈ l, decide (tr.word = w) = true := ⟨⟨w, y⟩, hmem, by simp⟩
          rcases Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex) with ⟨tr, hfind⟩
          have htr_mem : tr ∈ l := List.mem_of_find?_eq_some hfind
          have htr_w : tr.word = w := by simpa using List.find?_some hfind
          have htr_o : tr.output = y := hfunc tr htr_mem ⟨w, y⟩ hmem htr_w
          simp [hfind, htr_o]⟩)
    T.functional

/-- Computable lookup of the observed output label for word `w` in `T`, returning `none` if `w`
has not been observed. -/
def obs [DecidableEq α] (T : ObsTree α Δ) (w : List α) : Option Δ :=
  (obsSubtype T w).1

/-- `T.obs w = some y` if and only if the labeled trace `⟨w, y⟩` is stored in `T.traces`. -/
theorem obs_eq_some_iff [DecidableEq α] {T : ObsTree α Δ} {w : List α} {y : Δ} :
    T.obs w = some y ↔ ⟨w, y⟩ ∈ T.traces :=
  (obsSubtype T w).2 y

theorem obs_eq_none_iff [DecidableEq α] {T : ObsTree α Δ} {w : List α} :
    T.obs w = none ↔ ∀ y : Δ, ⟨w, y⟩ ∉ T.traces := by
  constructor
  · intro h y hmem
    have hs := obs_eq_some_iff.mpr hmem
    rw [h] at hs
    simp at hs
  · intro h
    cases ho : T.obs w with
    | none => rfl
    | some y => exact absurd (obs_eq_some_iff.mp ho) (h y)

/-- The finite set of prefix-tree nodes of `T`: the root `[]` together with every prefix of
every observed trace in `T`. -/
def nodes [DecidableEq α] (T : ObsTree α Δ) : Finset (List α) :=
  insert [] (T.traces.biUnion (fun tr => tr.word.inits.toFinset))

@[simp]
theorem nil_mem_nodes [DecidableEq α] (T : ObsTree α Δ) : [] ∈ T.nodes :=
  Finset.mem_insert_self [] _

theorem mem_nodes_iff [DecidableEq α] {T : ObsTree α Δ} {u : List α} :
    u ∈ T.nodes ↔ u = [] ∨ ∃ tr ∈ T.traces, u <+: tr.word := by
  unfold nodes
  simp [Finset.mem_insert, Finset.mem_biUnion, List.mem_inits]

/-- Every prefix of a node in `T.nodes` is again a node in `T.nodes`. -/
theorem nodes_prefix_closed [DecidableEq α] {T : ObsTree α Δ} {u v : List α}
    (huv : u <+: v) (hv : v ∈ T.nodes) : u ∈ T.nodes := by
  rw [mem_nodes_iff] at hv ⊢
  rcases hv with rfl | ⟨tr, htr, hvw⟩
  · left
    exact List.prefix_nil.mp huv
  · right
    exact ⟨tr, htr, huv.trans hvw⟩

theorem word_mem_nodes_of_mem_traces [DecidableEq α] {T : ObsTree α Δ} {tr : LabeledTrace α Δ}
    (htr : tr ∈ T.traces) : tr.word ∈ T.nodes :=
  mem_nodes_iff.mpr (Or.inr ⟨tr, htr, List.prefix_refl _⟩)

theorem nodes_mono [DecidableEq α] {T₁ T₂ : ObsTree α Δ} (hsub : T₁.traces ⊆ T₂.traces) :
    T₁.nodes ⊆ T₂.nodes := by
  intro u hu
  rw [mem_nodes_iff] at hu ⊢
  rcases hu with rfl | ⟨tr, htr, hpref⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨tr, hsub htr, hpref⟩

/-- An observation tree `T` is consistent with a `TauCeti.DFAO` `M` when every observed trace
matches `M`'s output. -/
def ConsistentWith (T : ObsTree α Δ) (M : TauCeti.DFAO α σ Δ) : Prop :=
  ∀ tr ∈ T.traces, M.output (M.eval tr.word) = tr.output

/-- An observation tree `T` with Boolean outputs is consistent with a `Mathlib.Computability.DFA`
`M` when every observed trace agrees with `M.accepts`. -/
def ConsistentWithDFA (T : ObsTree α Bool) (M : DFA α σ) : Prop :=
  ∀ tr ∈ T.traces, (tr.word ∈ M.accepts ↔ tr.output = true)

theorem consistentWith_iff {T : ObsTree α Δ} {M : TauCeti.DFAO α σ Δ} :
    T.ConsistentWith M ↔ ∀ tr ∈ T.traces, M.output (M.eval tr.word) = tr.output :=
  Iff.rfl

theorem consistentWithDFA_iff {T : ObsTree α Bool} {M : DFA α σ} :
    T.ConsistentWithDFA M ↔ ∀ tr ∈ T.traces, (tr.word ∈ M.accepts ↔ tr.output = true) :=
  Iff.rfl

theorem consistentWith_iff_consistentWithDFA {T : ObsTree α Bool} {M : TauCeti.DFAO α σ Bool} :
    T.ConsistentWith M ↔ T.ConsistentWithDFA (M.toDFA {true}) := by
  constructor
  · intro h tr htr
    rw [TauCeti.DFAO.mem_accepts_toDFA, Set.mem_singleton_iff, h tr htr]
  · intro h tr htr
    have htr' := h tr htr
    rw [TauCeti.DFAO.mem_accepts_toDFA, Set.mem_singleton_iff] at htr'
    cases ho : tr.output
    · cases hm : M.output (M.eval tr.word)
      · rfl
      · exact absurd (htr'.mp hm) (by simp [ho])
    · exact htr'.mpr ho

theorem consistentWith_ofTraceDB [DecidableEq α] [DecidableEq Δ] {D : TraceDB α Δ}
    {M : TauCeti.DFAO α σ Δ} (hD : D.ConsistentWith M) :
    (ofTraceDB D (TraceDB.isFunctional_of_consistentWith hD)).ConsistentWith M := by
  intro tr htr
  exact hD tr ((mem_ofTraceDB_traces _).mp htr)

theorem consistentWith_of_subset {T₁ T₂ : ObsTree α Δ} {M : TauCeti.DFAO α σ Δ}
    (hsub : T₁.traces ⊆ T₂.traces) (h₂ : T₂.ConsistentWith M) : T₁.ConsistentWith M :=
  fun tr htr => h₂ tr (hsub htr)

/-- Pairwise state consistency `CheckConsistency(p, q)` (Algorithm 1, line 268): two access traces
`p` and `q` are consistent in `T` when no suffix `w` produces conflicting observed outputs from
`p` and `q`. -/
def Consistent (T : ObsTree α Δ) (p q : List α) : Prop :=
  ∀ w : List α, ∀ y₁ y₂ : Δ,
    ⟨p ++ w, y₁⟩ ∈ T.traces → ⟨q ++ w, y₂⟩ ∈ T.traces → y₁ = y₂

/-- Pairwise state apartness (`p # q` in the $L^\#$ / red-blue framework): there exists a
distinguishing suffix `w` witnessing distinct observed outputs from `p` and `q`. -/
def Apart (T : ObsTree α Δ) (p q : List α) : Prop :=
  ∃ w : List α, ∃ y₁ y₂ : Δ,
    ⟨p ++ w, y₁⟩ ∈ T.traces ∧ ⟨q ++ w, y₂⟩ ∈ T.traces ∧ y₁ ≠ y₂

theorem apart_iff {T : ObsTree α Δ} {p q : List α} :
    T.Apart p q ↔
      ∃ w : List α, ∃ y₁ y₂ : Δ,
        ⟨p ++ w, y₁⟩ ∈ T.traces ∧ ⟨q ++ w, y₂⟩ ∈ T.traces ∧ y₁ ≠ y₂ :=
  Iff.rfl

theorem consistent_iff_obs [DecidableEq α] {T : ObsTree α Δ} {p q : List α} :
    T.Consistent p q ↔
      ∀ w : List α, ∀ y₁ y₂ : Δ, T.obs (p ++ w) = some y₁ → T.obs (q ++ w) = some y₂ → y₁ = y₂ := by
  constructor
  · intro h w y₁ y₂ h₁ h₂
    exact h w y₁ y₂ (obs_eq_some_iff.mp h₁) (obs_eq_some_iff.mp h₂)
  · intro h w y₁ y₂ h₁ h₂
    exact h w y₁ y₂ (obs_eq_some_iff.mpr h₁) (obs_eq_some_iff.mpr h₂)

theorem apart_iff_not_consistent {T : ObsTree α Δ} {p q : List α} :
    T.Apart p q ↔ ¬ T.Consistent p q := by
  unfold Apart Consistent
  push Not
  rfl

/-- Finite characterization of `ObsTree.Consistent` over the finite set `T.traces`, yielding a
computable decision procedure for `CheckConsistency(p, q)`. -/
theorem consistent_iff_finset {T : ObsTree α Δ} {p q : List α} :
    T.Consistent p q ↔
      ∀ t₁ ∈ T.traces, ∀ t₂ ∈ T.traces,
        p <+: t₁.word → q <+: t₂.word →
          t₁.word.drop p.length = t₂.word.drop q.length → t₁.output = t₂.output := by
  constructor
  · intro h t₁ h₁ t₂ h₂ hp hq hdrop
    rcases hp with ⟨w₁, hw₁⟩
    rcases hq with ⟨w₂, hw₂⟩
    have hw : w₁ = w₂ := by
      have h1 : t₁.word.drop p.length = w₁ := by rw [← hw₁]; simp
      have h2 : t₂.word.drop q.length = w₂ := by rw [← hw₂]; simp
      rw [← h1, ← h2, hdrop]
    subst hw
    have h₁' : ⟨p ++ w₁, t₁.output⟩ ∈ T.traces := by
      cases t₁; simp only at hw₁ h₁ ⊢; rw [hw₁]; exact h₁
    have h₂' : ⟨q ++ w₁, t₂.output⟩ ∈ T.traces := by
      cases t₂; simp only at hw₂ h₂ ⊢; rw [hw₂]; exact h₂
    exact h w₁ t₁.output t₂.output h₁' h₂'
  · intro h w y₁ y₂ h₁ h₂
    have hp : p <+: p ++ w := List.prefix_append p w
    have hq : q <+: q ++ w := List.prefix_append q w
    have hdrop : (p ++ w).drop p.length = (q ++ w).drop q.length := by simp
    exact h ⟨p ++ w, y₁⟩ h₁ ⟨q ++ w, y₂⟩ h₂ hp hq hdrop

/-- Computable decidability of `CheckConsistency(p, q)` on any observation tree. -/
instance instDecidableConsistent [DecidableEq α] [DecidableEq Δ] (T : ObsTree α Δ)
    (p q : List α) : Decidable (T.Consistent p q) :=
  decidable_of_iff _ consistent_iff_finset.symm

/-- Computable decidability of pairwise apartness `ObsTree.Apart`. -/
instance instDecidableApart [DecidableEq α] [DecidableEq Δ] (T : ObsTree α Δ)
    (p q : List α) : Decidable (T.Apart p q) :=
  decidable_of_iff (¬ T.Consistent p q) apart_iff_not_consistent.symm

theorem consistent_refl (T : ObsTree α Δ) (p : List α) : T.Consistent p p := by
  intro w y₁ y₂ h₁ h₂
  exact T.functional ⟨p ++ w, y₁⟩ h₁ ⟨p ++ w, y₂⟩ h₂ rfl

theorem consistent_symm {T : ObsTree α Δ} {p q : List α} (h : T.Consistent p q) :
    T.Consistent q p :=
  fun w y₁ y₂ h₁ h₂ => (h w y₂ y₁ h₂ h₁).symm

theorem apart_symm {T : ObsTree α Δ} {p q : List α} (h : T.Apart p q) : T.Apart q p := by
  rcases h with ⟨w, y₁, y₂, h₁, h₂, hne⟩
  exact ⟨w, y₂, y₁, h₂, h₁, hne.symm⟩

theorem apart_irrefl (T : ObsTree α Δ) (p : List α) : ¬ T.Apart p p := by
  rw [apart_iff_not_consistent]
  exact not_not.mpr (T.consistent_refl p)

/-- Adding more traces to an observation tree (via `PrefixQuery` or counterexamples) can only
eliminate spurious consistent pairs, never make apart states consistent. -/
theorem consistent_antitone {T₁ T₂ : ObsTree α Δ} (hsub : T₁.traces ⊆ T₂.traces) {p q : List α}
    (h : T₂.Consistent p q) : T₁.Consistent p q :=
  fun w y₁ y₂ h₁ h₂ => h w y₁ y₂ (hsub h₁) (hsub h₂)

/-- Apartness is monotone under growing the observation tree. -/
theorem apart_mono {T₁ T₂ : ObsTree α Δ} (hsub : T₁.traces ⊆ T₂.traces) {p q : List α}
    (h : T₁.Apart p q) : T₂.Apart p q := by
  rcases h with ⟨w, y₁, y₂, h₁, h₂, hne⟩
  exact ⟨w, y₁, y₂, hsub h₁, hsub h₂, hne⟩

/-- Soundness of pairwise consistency: if `T` is consistent with `M` and `p`, `q` reach the same
state in `M`, then `p` and `q` are consistent in `T`. -/
theorem consistent_of_eval_eq {T : ObsTree α Δ} {M : TauCeti.DFAO α σ Δ}
    (hT : T.ConsistentWith M) {p q : List α} (heq : M.eval p = M.eval q) :
    T.Consistent p q := by
  intro w y₁ y₂ h₁ h₂
  have hy₁ : M.output (M.eval (p ++ w)) = y₁ := hT ⟨p ++ w, y₁⟩ h₁
  have hy₂ : M.output (M.eval (q ++ w)) = y₂ := hT ⟨q ++ w, y₂⟩ h₂
  rw [← hy₁, ← hy₂, TauCeti.DFAO.eval_append, TauCeti.DFAO.eval_append, heq]

/-- Soundness of apartness: if `p` and `q` are apart in an observation tree consistent with `M`,
then `p` and `q` reach distinct states in `M`. -/
theorem eval_ne_of_apart {T : ObsTree α Δ} {M : TauCeti.DFAO α σ Δ}
    (hT : T.ConsistentWith M) {p q : List α} (hapart : T.Apart p q) :
    M.eval p ≠ M.eval q := by
  intro heq
  exact (apart_iff_not_consistent.mp hapart) (consistent_of_eval_eq hT heq)

/-- Myhill–Nerode soundness (bridging to `Cslib.Computability.Languages.MyhillNerode`): if `p` and
`q` are apart in a Boolean observation tree consistent with `M : DFA α σ`, then `p` and `q` are
inequivalent under the Nerode right congruence of `M.accepts`. -/
theorem not_nerodeCongruence_of_apart {α : Type} {T : ObsTree α Bool} {M : DFA α σ}
    (hT : T.ConsistentWithDFA M) {p q : List α} (hapart : T.Apart p q) :
    ¬ (M.accepts.NerodeCongruence).r p q := by
  rcases hapart with ⟨w, y₁, y₂, h₁, h₂, hne⟩
  intro hcong
  have hiff : p ++ w ∈ M.accepts ↔ q ++ w ∈ M.accepts := hcong w
  have hy₁ : p ++ w ∈ M.accepts ↔ y₁ = true := hT ⟨p ++ w, y₁⟩ h₁
  have hy₂ : q ++ w ∈ M.accepts ↔ y₂ = true := hT ⟨q ++ w, y₂⟩ h₂
  have hbool : y₁ = true ↔ y₂ = true := hy₁.symm.trans (hiff.trans hy₂)
  cases y₁ <;> cases y₂ <;> simp_all

end ObsTree

namespace TraceDB

variable {α : Type u} {Δ : Type v}

/-- Equivalence of the direct database prefix-query consistency test (Section 6) with
observation-tree pairwise consistency `ObsTree.Consistent`. -/
theorem prefixConsistent_iff_obsTree_consistent [DecidableEq α] [DecidableEq Δ]
    {D : TraceDB α Δ} (hD : D.IsFunctional) (p q : List α) :
    D.prefixConsistent p q ↔ (ObsTree.ofTraceDB D hD).Consistent p q := by
  rw [prefixConsistent_iff, ObsTree.consistent_iff_finset]
  constructor
  · intro h t₁ h₁ t₂ h₂ hp hq hdrop
    exact h t₁ (mem_allPrefixTraces_iff.mpr ⟨(ObsTree.mem_ofTraceDB_traces hD).mp h₁, hp⟩)
      t₂ (mem_allPrefixTraces_iff.mpr ⟨(ObsTree.mem_ofTraceDB_traces hD).mp h₂, hq⟩) hdrop
  · intro h t₁ h₁ t₂ h₂ hdrop
    rcases mem_allPrefixTraces_iff.mp h₁ with ⟨hm₁, hp⟩
    rcases mem_allPrefixTraces_iff.mp h₂ with ⟨hm₂, hq⟩
    exact h t₁ ((ObsTree.mem_ofTraceDB_traces hD).mpr hm₁)
      t₂ ((ObsTree.mem_ofTraceDB_traces hD).mpr hm₂) hp hq hdrop

end TraceDB

end Papers.arxiv_2406_07208

end
