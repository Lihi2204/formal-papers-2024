module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina Chiarelli, Clément Dallard, Andreas
   Darmann, Stefan Lendl, Martin Milanič, Peter Muršič, Ulrich Pferschy, "Allocation of
   Indivisible Items with a Common Preference Graph: Minimizing Total Dissatisfaction",
   arXiv:2402.00921, https://arxiv.org/abs/2402.00921. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_00921.Defs
public import Papers.arxiv_2402_00921.Preliminaries
public import Papers.arxiv_2402_00921.OutTree
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# `s,t`-Series-Parallel Digraphs: Structure, Closure, and Recurrence Counterexamples

Foundational definitions, structural predecessor characterizations, closure properties, and
verified counterexamples to the literal Claim 1 and Claim 2 recurrence formulas in the proof of
**Theorem `thm:series-parallel`** (Section 5 of `arXiv:2402.00921`).

## Main definitions

* `Papers.arxiv_2402_00921.SPTree`: inductive decomposition trees (`edge`, `series`, `parallel`),
  with vertex count `SPTree.numVerts`, canonical digraph `SPTree.toDigraph` on `Fin T.numVerts`,
  source `SPTree.source = 0`, and sink `SPTree.sink = numVerts - 1`.
* `Papers.arxiv_2402_00921.IsSTSeriesParallel`: predicate stating that a digraph `G` with
  terminals `s, t` is isomorphic to `T.toDigraph` for some `T : SPTree`.

## Main results

* `Papers.arxiv_2402_00921.SPTree.isDAG`, `SPTree.source_dominates`, `SPTree.dominates_sink`:
  acyclicity and terminal reachability of every `s,t`-series-parallel digraph.
* `Papers.arxiv_2402_00921.isSTSeriesParallel_edge`, `isSTSeriesParallel_series`,
  `isSTSeriesParallel_parallel`: closure under the three defining operations (`main.tex`
  lines 1101–1106).
* `Papers.arxiv_2402_00921.series_paper_formula_counterexample` and
  `Papers.arxiv_2402_00921.parallel_paper_formula_counterexample`: verified counterexamples to
  the literal recurrence formulas in Claims 1 and 2 (`main.tex` lines 1130–1132 and 1154–1156);
  repaired recurrences and full Theorem 14 proof live in `SeriesParallel.lean`.

## References

* N. Chiarelli, C. Dallard, A. Darmann, S. Lendl, M. Milanič, P. Muršič, U. Pferschy,
  *Allocation of Indivisible Items with a Common Preference Graph: Minimizing Total
  Dissatisfaction*, arXiv:2402.00921, Section 5.
-/

namespace Papers.arxiv_2402_00921

open Relation

public section

/-! ### Decomposition trees for `s,t`-series-parallel digraphs -/

/-- Decomposition tree for an `s,t`-series-parallel digraph (`main.tex` Section 5). -/
inductive SPTree : Type
  | edge : SPTree
  | series : SPTree → SPTree → SPTree
  | parallel : SPTree → SPTree → SPTree
  deriving DecidableEq, Repr

namespace SPTree

/-- Number of vertices of the `s,t`-series-parallel digraph described by `T`. -/
@[expose] def numVerts : SPTree → ℕ
  | .edge => 2
  | .series T₁ T₂ => T₁.numVerts + T₂.numVerts - 1
  | .parallel T₁ T₂ => T₁.numVerts + T₂.numVerts - 2

theorem numVerts_edge : SPTree.edge.numVerts = 2 := rfl

theorem numVerts_series (T₁ T₂ : SPTree) :
    (T₁.series T₂).numVerts = T₁.numVerts + T₂.numVerts - 1 := rfl

theorem numVerts_parallel (T₁ T₂ : SPTree) :
    (T₁.parallel T₂).numVerts = T₁.numVerts + T₂.numVerts - 2 := rfl

theorem two_le_numVerts : ∀ T : SPTree, 2 ≤ T.numVerts
  | .edge => le_rfl
  | .series T₁ T₂ => by
    have h1 := two_le_numVerts T₁
    have h2 := two_le_numVerts T₂
    simp only [numVerts]; omega
  | .parallel T₁ T₂ => by
    have h1 := two_le_numVerts T₁
    have h2 := two_le_numVerts T₂
    simp only [numVerts]; omega

/-- Unique source vertex (`0`) of `T.toDigraph`. -/
@[expose] def source (T : SPTree) : Fin T.numVerts :=
  ⟨0, by have := T.two_le_numVerts; omega⟩

/-- Unique sink vertex (`numVerts - 1`) of `T.toDigraph`. -/
@[expose] def sink (T : SPTree) : Fin T.numVerts :=
  ⟨T.numVerts - 1, by have := T.two_le_numVerts; omega⟩

theorem source_val (T : SPTree) : T.source.val = 0 := rfl

theorem sink_val (T : SPTree) : T.sink.val = T.numVerts - 1 := rfl

theorem sink_ne_source (T : SPTree) : T.sink ≠ T.source := by
  intro h
  have hv := congrArg Fin.val h
  rw [sink_val, source_val] at hv
  have := T.two_le_numVerts
  omega

/-- Left inclusion `V(T₁) ↪ V(T₁ ∘ T₂)` for series composition. -/
@[expose] def seriesLeft (T₁ T₂ : SPTree) (u : Fin T₁.numVerts) :
    Fin (T₁.series T₂).numVerts :=
  ⟨u.val, by have := T₁.two_le_numVerts; have := T₂.two_le_numVerts; simp only [numVerts]; omega⟩

/-- Right inclusion `V(T₂) ↪ V(T₁ ∘ T₂)` for series composition, identifying `t₁ = s₂`. -/
@[expose] def seriesRight (T₁ T₂ : SPTree) (u : Fin T₂.numVerts) :
    Fin (T₁.series T₂).numVerts :=
  ⟨T₁.numVerts - 1 + u.val, by
    have := T₁.two_le_numVerts; have := T₂.two_le_numVerts; simp only [numVerts]; omega⟩

/-- Left inclusion `V(T₁) ↪ V(T₁ ∥ T₂)` for parallel composition, preserving `source` and `sink`. -/
@[expose] def parLeft (T₁ T₂ : SPTree) (u : Fin T₁.numVerts) :
    Fin (T₁.parallel T₂).numVerts :=
  if u.val < T₁.numVerts - 1 then
    ⟨u.val, by have := T₁.two_le_numVerts; have := T₂.two_le_numVerts; simp only [numVerts]; omega⟩
  else
    (T₁.parallel T₂).sink

/-- Right inclusion `V(T₂) ↪ V(T₁ ∥ T₂)` for parallel composition, identifying `s₁ = s₂` and
`t₁ = t₂`. -/
@[expose] def parRight (T₁ T₂ : SPTree) (u : Fin T₂.numVerts) :
    Fin (T₁.parallel T₂).numVerts :=
  if u.val = 0 then
    (T₁.parallel T₂).source
  else if u.val = T₂.numVerts - 1 then
    (T₁.parallel T₂).sink
  else
    ⟨T₁.numVerts - 2 + u.val, by
      have := T₁.two_le_numVerts; have := T₂.two_le_numVerts; simp only [numVerts]; omega⟩

theorem seriesLeft_val (T₁ T₂ : SPTree) (u : Fin T₁.numVerts) :
    (seriesLeft T₁ T₂ u).val = u.val := rfl

theorem seriesRight_val (T₁ T₂ : SPTree) (u : Fin T₂.numVerts) :
    (seriesRight T₁ T₂ u).val = T₁.numVerts - 1 + u.val := rfl

theorem parLeft_val (T₁ T₂ : SPTree) (u : Fin T₁.numVerts) :
    (parLeft T₁ T₂ u).val =
      if u.val < T₁.numVerts - 1 then u.val else T₁.numVerts + T₂.numVerts - 3 := by
  have h1 := T₁.two_le_numVerts
  have h2 := T₂.two_le_numVerts
  unfold parLeft
  split_ifs
  · rfl
  · simp only [sink_val, numVerts]; omega

theorem parRight_val (T₁ T₂ : SPTree) (u : Fin T₂.numVerts) :
    (parRight T₁ T₂ u).val =
      if u.val = 0 then 0
      else if u.val = T₂.numVerts - 1 then T₁.numVerts + T₂.numVerts - 3
      else T₁.numVerts - 2 + u.val := by
  have h1 := T₁.two_le_numVerts
  have h2 := T₂.two_le_numVerts
  unfold parRight
  split_ifs
  · rfl
  · simp only [sink_val, numVerts]; omega
  · rfl

theorem seriesLeft_strictMono (T₁ T₂ : SPTree) : StrictMono (seriesLeft T₁ T₂) := by
  intro a b hab; exact hab

theorem seriesRight_strictMono (T₁ T₂ : SPTree) : StrictMono (seriesRight T₁ T₂) := by
  intro a b hab
  change (seriesRight T₁ T₂ a).val < (seriesRight T₁ T₂ b).val
  rw [seriesRight_val, seriesRight_val]
  have : a.val < b.val := hab
  omega

theorem parLeft_strictMono (T₁ T₂ : SPTree) : StrictMono (parLeft T₁ T₂) := by
  intro a b hab
  have h1 := T₁.two_le_numVerts
  have h2 := T₂.two_le_numVerts
  have ha := a.isLt
  have hb := b.isLt
  have hlt : a.val < b.val := hab
  change (parLeft T₁ T₂ a).val < (parLeft T₁ T₂ b).val
  rw [parLeft_val, parLeft_val]
  split_ifs <;> omega

theorem parRight_strictMono (T₁ T₂ : SPTree) : StrictMono (parRight T₁ T₂) := by
  intro a b hab
  have h1 := T₁.two_le_numVerts
  have h2 := T₂.two_le_numVerts
  have ha := a.isLt
  have hb := b.isLt
  have hlt : a.val < b.val := hab
  change (parRight T₁ T₂ a).val < (parRight T₁ T₂ b).val
  rw [parRight_val, parRight_val]
  split_ifs <;> omega

theorem seriesLeft_injective (T₁ T₂ : SPTree) : Function.Injective (seriesLeft T₁ T₂) :=
  (seriesLeft_strictMono T₁ T₂).injective

theorem seriesRight_injective (T₁ T₂ : SPTree) : Function.Injective (seriesRight T₁ T₂) :=
  (seriesRight_strictMono T₁ T₂).injective

theorem parLeft_injective (T₁ T₂ : SPTree) : Function.Injective (parLeft T₁ T₂) :=
  (parLeft_strictMono T₁ T₂).injective

theorem parRight_injective (T₁ T₂ : SPTree) : Function.Injective (parRight T₁ T₂) :=
  (parRight_strictMono T₁ T₂).injective

theorem seriesLeft_eq_seriesRight_iff (T₁ T₂ : SPTree) (a : Fin T₁.numVerts)
    (b : Fin T₂.numVerts) :
    seriesLeft T₁ T₂ a = seriesRight T₁ T₂ b ↔ a = T₁.sink ∧ b = T₂.source := by
  have ha := a.isLt
  simp only [Fin.ext_iff, seriesLeft_val, seriesRight_val, sink_val, source_val]
  omega

theorem parLeft_eq_parRight_iff (T₁ T₂ : SPTree) (a : Fin T₁.numVerts) (b : Fin T₂.numVerts) :
    parLeft T₁ T₂ a = parRight T₁ T₂ b ↔
      (a = T₁.source ∧ b = T₂.source) ∨ (a = T₁.sink ∧ b = T₂.sink) := by
  have h1 := T₁.two_le_numVerts
  have h2 := T₂.two_le_numVerts
  have ha := a.isLt
  have hb := b.isLt
  simp only [Fin.ext_iff, parLeft_val, parRight_val, source_val, sink_val]
  split_ifs <;> omega

/-- Canonical `s,t`-series-parallel digraph on `Fin T.numVerts` associated with `T`. -/
def toDigraph : (T : SPTree) → Digraph (Fin T.numVerts)
  | .edge => ⟨fun u v => u.val = 0 ∧ v.val = 1⟩
  | .series T₁ T₂ =>
    ⟨fun u v =>
      (∃ u₁ v₁, seriesLeft T₁ T₂ u₁ = u ∧ seriesLeft T₁ T₂ v₁ = v ∧ T₁.toDigraph.Adj u₁ v₁) ∨
      (∃ u₂ v₂, seriesRight T₁ T₂ u₂ = u ∧ seriesRight T₁ T₂ v₂ = v ∧ T₂.toDigraph.Adj u₂ v₂)⟩
  | .parallel T₁ T₂ =>
    ⟨fun u v =>
      (∃ u₁ v₁, parLeft T₁ T₂ u₁ = u ∧ parLeft T₁ T₂ v₁ = v ∧ T₁.toDigraph.Adj u₁ v₁) ∨
      (∃ u₂ v₂, parRight T₁ T₂ u₂ = u ∧ parRight T₁ T₂ v₂ = v ∧ T₂.toDigraph.Adj u₂ v₂)⟩

theorem edge_adj_iff (u v : Fin SPTree.edge.numVerts) :
    SPTree.edge.toDigraph.Adj u v ↔ u.val = 0 ∧ v.val = 1 := Iff.rfl

theorem series_adj_iff (T₁ T₂ : SPTree) (u v : Fin (T₁.series T₂).numVerts) :
    (T₁.series T₂).toDigraph.Adj u v ↔
      (∃ u₁ v₁, seriesLeft T₁ T₂ u₁ = u ∧ seriesLeft T₁ T₂ v₁ = v ∧ T₁.toDigraph.Adj u₁ v₁) ∨
      (∃ u₂ v₂, seriesRight T₁ T₂ u₂ = u ∧ seriesRight T₁ T₂ v₂ = v ∧ T₂.toDigraph.Adj u₂ v₂) :=
  Iff.rfl

theorem parallel_adj_iff (T₁ T₂ : SPTree) (u v : Fin (T₁.parallel T₂).numVerts) :
    (T₁.parallel T₂).toDigraph.Adj u v ↔
      (∃ u₁ v₁, parLeft T₁ T₂ u₁ = u ∧ parLeft T₁ T₂ v₁ = v ∧ T₁.toDigraph.Adj u₁ v₁) ∨
      (∃ u₂ v₂, parRight T₁ T₂ u₂ = u ∧ parRight T₁ T₂ v₂ = v ∧ T₂.toDigraph.Adj u₂ v₂) :=
  Iff.rfl

/-- Every arc in `T.toDigraph` is strictly increasing with respect to the canonical vertex index. -/
theorem adj_lt : ∀ {T : SPTree} {u v : Fin T.numVerts}, T.toDigraph.Adj u v → u.val < v.val
  | .edge, _, _, ⟨h1, h2⟩ => by omega
  | .series T₁ T₂, _, _, h => by
    rcases h with ⟨u₁, v₁, rfl, rfl, hadj⟩ | ⟨u₂, v₂, rfl, rfl, hadj⟩
    · exact seriesLeft_strictMono T₁ T₂ (adj_lt hadj)
    · exact seriesRight_strictMono T₁ T₂ (adj_lt hadj)
  | .parallel T₁ T₂, _, _, h => by
    rcases h with ⟨u₁, v₁, rfl, rfl, hadj⟩ | ⟨u₂, v₂, rfl, rfl, hadj⟩
    · exact parLeft_strictMono T₁ T₂ (adj_lt hadj)
    · exact parRight_strictMono T₁ T₂ (adj_lt hadj)

theorem transGen_lt {T : SPTree} {u v : Fin T.numVerts}
    (h : TransGen T.toDigraph.Adj u v) : u.val < v.val := by
  induction h with
  | single e => exact adj_lt e
  | tail _ e ih => exact lt_trans ih (adj_lt e)

/-- Every `s,t`-series-parallel digraph is acyclic. -/
theorem isDAG (T : SPTree) : IsDAG T.toDigraph := by
  rw [isDAG_iff]
  intro v hv
  exact Nat.lt_irrefl v.val (transGen_lt hv)

theorem not_adj_source (T : SPTree) (u : Fin T.numVerts) : ¬ T.toDigraph.Adj u T.source := by
  intro h
  have hlt := adj_lt h
  rw [source_val] at hlt
  omega

theorem not_adj_sink (T : SPTree) (v : Fin T.numVerts) : ¬ T.toDigraph.Adj T.sink v := by
  intro h
  have hlt := adj_lt h
  have hv := v.isLt
  rw [sink_val] at hlt
  omega

theorem reflTransGen_seriesLeft {T₁ T₂ : SPTree} {u v : Fin T₁.numVerts}
    (h : ReflTransGen T₁.toDigraph.Adj u v) :
    ReflTransGen (T₁.series T₂).toDigraph.Adj (seriesLeft T₁ T₂ u) (seriesLeft T₁ T₂ v) := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ e ih => exact ReflTransGen.tail ih (Or.inl ⟨_, _, rfl, rfl, e⟩)

theorem reflTransGen_seriesRight {T₁ T₂ : SPTree} {u v : Fin T₂.numVerts}
    (h : ReflTransGen T₂.toDigraph.Adj u v) :
    ReflTransGen (T₁.series T₂).toDigraph.Adj (seriesRight T₁ T₂ u) (seriesRight T₁ T₂ v) := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ e ih => exact ReflTransGen.tail ih (Or.inr ⟨_, _, rfl, rfl, e⟩)

theorem reflTransGen_parLeft {T₁ T₂ : SPTree} {u v : Fin T₁.numVerts}
    (h : ReflTransGen T₁.toDigraph.Adj u v) :
    ReflTransGen (T₁.parallel T₂).toDigraph.Adj (parLeft T₁ T₂ u) (parLeft T₁ T₂ v) := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ e ih => exact ReflTransGen.tail ih (Or.inl ⟨_, _, rfl, rfl, e⟩)

theorem reflTransGen_parRight {T₁ T₂ : SPTree} {u v : Fin T₂.numVerts}
    (h : ReflTransGen T₂.toDigraph.Adj u v) :
    ReflTransGen (T₁.parallel T₂).toDigraph.Adj (parRight T₁ T₂ u) (parRight T₁ T₂ v) := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ e ih => exact ReflTransGen.tail ih (Or.inr ⟨_, _, rfl, rfl, e⟩)

theorem source_dominates : ∀ (T : SPTree) (v : Fin T.numVerts),
    ReflTransGen T.toDigraph.Adj T.source v
  | .edge, v => by
    fin_cases v
    · exact ReflTransGen.refl
    · exact ReflTransGen.single ⟨rfl, rfl⟩
  | .series T₁ T₂, v => by
    have h1 := T₁.two_le_numVerts
    have h2 := T₂.two_le_numVerts
    have hv := v.isLt
    simp only [numVerts] at hv
    by_cases hlt : v.val < T₁.numVerts
    · have hsrc : (T₁.series T₂).source = seriesLeft T₁ T₂ T₁.source := Fin.ext rfl
      have hv_eq : v = seriesLeft T₁ T₂ ⟨v.val, hlt⟩ := Fin.ext rfl
      rw [hsrc, hv_eq]
      exact reflTransGen_seriesLeft (source_dominates T₁ ⟨v.val, hlt⟩)
    · have hsrc : (T₁.series T₂).source = seriesLeft T₁ T₂ T₁.source := Fin.ext rfl
      have hmid : seriesLeft T₁ T₂ T₁.sink = seriesRight T₁ T₂ T₂.source :=
        Fin.ext (by rw [seriesLeft_val, seriesRight_val, sink_val, source_val]; omega)
      have hv_eq : v = seriesRight T₁ T₂ ⟨v.val - (T₁.numVerts - 1), by omega⟩ :=
        Fin.ext (by rw [seriesRight_val]; dsimp only; omega)
      rw [hsrc, hv_eq]
      exact (reflTransGen_seriesLeft (source_dominates T₁ T₁.sink)).trans
        (hmid ▸ reflTransGen_seriesRight
          (source_dominates T₂ ⟨v.val - (T₁.numVerts - 1), by omega⟩))
  | .parallel T₁ T₂, v => by
    have h1 := T₁.two_le_numVerts
    have h2 := T₂.two_le_numVerts
    have hv := v.isLt
    simp only [numVerts] at hv
    by_cases hlt : v.val < T₁.numVerts - 1
    · have hsrc : (T₁.parallel T₂).source = parLeft T₁ T₂ T₁.source :=
        Fin.ext (by rw [source_val, parLeft_val, source_val]; split_ifs <;> omega)
      have hv_eq : v = parLeft T₁ T₂ ⟨v.val, by omega⟩ :=
        Fin.ext (by rw [parLeft_val]; dsimp only; simp [hlt])
      rw [hsrc, hv_eq]
      exact reflTransGen_parLeft (source_dominates T₁ ⟨v.val, by omega⟩)
    · by_cases hsink : v.val = T₁.numVerts + T₂.numVerts - 3
      · have hsrc : (T₁.parallel T₂).source = parLeft T₁ T₂ T₁.source :=
          Fin.ext (by rw [source_val, parLeft_val, source_val]; split_ifs <;> omega)
        have hv_eq : v = parLeft T₁ T₂ T₁.sink :=
          Fin.ext (by rw [parLeft_val, sink_val]; simp [hsink])
        rw [hsrc, hv_eq]
        exact reflTransGen_parLeft (source_dominates T₁ T₁.sink)
      · have hsrc : (T₁.parallel T₂).source = parRight T₁ T₂ T₂.source :=
          Fin.ext (by rw [source_val, parRight_val, source_val]; simp)
        have hv_eq : v = parRight T₁ T₂ ⟨v.val - (T₁.numVerts - 2), by omega⟩ :=
          Fin.ext (by rw [parRight_val]; dsimp only; split_ifs <;> omega)
        rw [hsrc, hv_eq]
        exact reflTransGen_parRight (source_dominates T₂ ⟨v.val - (T₁.numVerts - 2), by omega⟩)

theorem dominates_sink : ∀ (T : SPTree) (v : Fin T.numVerts),
    ReflTransGen T.toDigraph.Adj v T.sink
  | .edge, v => by
    fin_cases v
    · exact ReflTransGen.single ⟨rfl, rfl⟩
    · exact ReflTransGen.refl
  | .series T₁ T₂, v => by
    have h1 := T₁.two_le_numVerts
    have h2 := T₂.two_le_numVerts
    have hv := v.isLt
    simp only [numVerts] at hv
    have hsnk : (T₁.series T₂).sink = seriesRight T₁ T₂ T₂.sink :=
      Fin.ext (by rw [sink_val, seriesRight_val, sink_val, numVerts]; omega)
    by_cases hlt : v.val < T₁.numVerts
    · have hmid : seriesLeft T₁ T₂ T₁.sink = seriesRight T₁ T₂ T₂.source :=
        Fin.ext (by rw [seriesLeft_val, seriesRight_val, sink_val, source_val]; omega)
      have hv_eq : v = seriesLeft T₁ T₂ ⟨v.val, hlt⟩ := Fin.ext rfl
      rw [hsnk, hv_eq]
      exact (reflTransGen_seriesLeft (dominates_sink T₁ ⟨v.val, hlt⟩)).trans
        (hmid ▸ reflTransGen_seriesRight (dominates_sink T₂ T₂.source))
    · have hv_eq : v = seriesRight T₁ T₂ ⟨v.val - (T₁.numVerts - 1), by omega⟩ :=
        Fin.ext (by rw [seriesRight_val]; dsimp only; omega)
      rw [hsnk, hv_eq]
      exact reflTransGen_seriesRight (dominates_sink T₂ ⟨v.val - (T₁.numVerts - 1), by omega⟩)
  | .parallel T₁ T₂, v => by
    have h1 := T₁.two_le_numVerts
    have h2 := T₂.two_le_numVerts
    have hv := v.isLt
    simp only [numVerts] at hv
    by_cases hlt : v.val < T₁.numVerts - 1
    · have hsnk : (T₁.parallel T₂).sink = parLeft T₁ T₂ T₁.sink :=
        Fin.ext (by rw [sink_val, parLeft_val, sink_val, numVerts]; split_ifs <;> omega)
      have hv_eq : v = parLeft T₁ T₂ ⟨v.val, by omega⟩ :=
        Fin.ext (by rw [parLeft_val]; dsimp only; simp [hlt])
      rw [hsnk, hv_eq]
      exact reflTransGen_parLeft (dominates_sink T₁ ⟨v.val, by omega⟩)
    · by_cases hsink : v.val = T₁.numVerts + T₂.numVerts - 3
      · have hv_eq : v = (T₁.parallel T₂).sink :=
          Fin.ext (by rw [sink_val]; simp only [numVerts]; omega)
        exact hv_eq ▸ ReflTransGen.refl
      · have hsnk : (T₁.parallel T₂).sink = parRight T₁ T₂ T₂.sink :=
          Fin.ext (by
            rw [sink_val, parRight_val, sink_val]
            simp only [numVerts]
            split_ifs <;> omega)
        have hv_eq : v = parRight T₁ T₂ ⟨v.val - (T₁.numVerts - 2), by omega⟩ :=
          Fin.ext (by rw [parRight_val]; dsimp only; split_ifs <;> omega)
        rw [hsnk, hv_eq]
        exact reflTransGen_parRight (dominates_sink T₂ ⟨v.val - (T₁.numVerts - 2), by omega⟩)

theorem predClosed_sink (T : SPTree) : predClosed T.toDigraph T.sink = Finset.univ := by
  ext v
  simp only [mem_predClosed, Finset.mem_univ, iff_true]
  exact dominates_sink T v

theorem predClosed_source (T : SPTree) : predClosed T.toDigraph T.source = {T.source} := by
  ext x
  rw [mem_predClosed, Finset.mem_singleton]
  constructor
  · intro h
    rcases reflTransGen_iff_eq_or_transGen.mp h with rfl | ht
    · rfl
    · have hlt := transGen_lt ht
      rw [source_val] at hlt
      omega
  · rintro rfl; exact ReflTransGen.refl

/-! ### Exact predecessor characterizations in series and parallel compositions -/

theorem mem_predClosed_series_left (T₁ T₂ : SPTree) (u₁ : Fin T₁.numVerts)
    (x : Fin (T₁.series T₂).numVerts) :
    x ∈ predClosed (T₁.series T₂).toDigraph (seriesLeft T₁ T₂ u₁) ↔
      ∃ w₁ ∈ predClosed T₁.toDigraph u₁, x = seriesLeft T₁ T₂ w₁ := by
  constructor
  · intro hx
    have hrtg : ReflTransGen (T₁.series T₂).toDigraph.Adj x (seriesLeft T₁ T₂ u₁) :=
      (mem_predClosed _).mp hx
    suffices h : ∀ y, ReflTransGen (T₁.series T₂).toDigraph.Adj x y →
        ∀ a : Fin T₁.numVerts, y = seriesLeft T₁ T₂ a →
        ∃ w₁ ∈ predClosed T₁.toDigraph a, x = seriesLeft T₁ T₂ w₁ from
      h _ hrtg u₁ rfl
    intro y hxy
    induction hxy with
    | refl =>
      intro a ha
      exact ⟨a, self_mem_predClosed _ a, ha⟩
    | @tail b c _ hbc ih =>
      intro a hc
      rcases hbc with ⟨b₁, c₁, hb, hc', hadj⟩ | ⟨b₂, c₂, hb, hc', hadj⟩
      · have hca : c₁ = a := seriesLeft_injective T₁ T₂ (hc'.trans hc)
        subst hca
        obtain ⟨w₁, hw₁, hx'⟩ := ih b₁ hb.symm
        exact ⟨w₁, predClosed_subset_of_reflTransGen _ (ReflTransGen.single hadj) hw₁, hx'⟩
      · exfalso
        have hlt := adj_lt hadj
        have heq := (seriesLeft_eq_seriesRight_iff T₁ T₂ a c₂).mp (hc.symm.trans hc'.symm)
        have hc2_zero : c₂.val = 0 := congrArg Fin.val heq.2
        omega
  · rintro ⟨w₁, hw₁, rfl⟩
    exact (mem_predClosed _).mpr (reflTransGen_seriesLeft ((mem_predClosed _).mp hw₁))

theorem mem_predClosed_series_right (T₁ T₂ : SPTree) (u₂ : Fin T₂.numVerts)
    (hu₂ : u₂ ≠ T₂.source) (x : Fin (T₁.series T₂).numVerts) :
    x ∈ predClosed (T₁.series T₂).toDigraph (seriesRight T₁ T₂ u₂) ↔
      x.val < T₁.numVerts ∨
        ∃ w₂ ∈ predClosed T₂.toDigraph u₂, w₂ ≠ T₂.source ∧ x = seriesRight T₁ T₂ w₂ := by
  have h1 := T₁.two_le_numVerts
  constructor
  · intro hx
    by_cases hlt : x.val < T₁.numVerts
    · exact Or.inl hlt
    · right
      have hrtg : ReflTransGen (T₁.series T₂).toDigraph.Adj x (seriesRight T₁ T₂ u₂) :=
        (mem_predClosed _).mp hx
      suffices h : ∀ y, ReflTransGen (T₁.series T₂).toDigraph.Adj x y →
          ¬ x.val < T₁.numVerts →
          ∀ b : Fin T₂.numVerts, y = seriesRight T₁ T₂ b → b ≠ T₂.source →
          ∃ w₂ ∈ predClosed T₂.toDigraph b, w₂ ≠ T₂.source ∧ x = seriesRight T₁ T₂ w₂ from
        h _ hrtg hlt u₂ rfl hu₂
      intro y hxy hxge
      induction hxy with
      | refl =>
        intro b hb hbn
        exact ⟨b, self_mem_predClosed _ b, hbn, hb⟩
      | @tail c d hxc hcd ih =>
        intro b hd hbn
        have hge_c : T₁.numVerts ≤ c.val := by
          rcases reflTransGen_iff_eq_or_transGen.mp hxc with rfl | htr
          · omega
          · have := transGen_lt htr; omega
        rcases hcd with ⟨c₁, d₁, hc, hd', hadj⟩ | ⟨c₂, d₂, hc, hd', hadj⟩
        · exfalso
          have : c.val < T₁.numVerts := hc ▸ c₁.isLt
          omega
        · have hdb : d₂ = b := seriesRight_injective T₁ T₂ (hd'.trans hd)
          subst hdb
          have hc2_ne : c₂ ≠ T₂.source := by
            intro h0
            have hcv : c.val = T₁.numVerts - 1 := by
              rw [← hc, h0, seriesRight_val, source_val]; omega
            omega
          obtain ⟨w₂, hw₂, hw2n, hx'⟩ := ih c₂ hc.symm hc2_ne
          exact ⟨w₂, predClosed_subset_of_reflTransGen _ (ReflTransGen.single hadj) hw₂,
            hw2n, hx'⟩
  · rintro (hlt | ⟨w₂, hw₂, -, rfl⟩)
    · have hx_eq : x = seriesLeft T₁ T₂ ⟨x.val, hlt⟩ := Fin.ext rfl
      have hmid : seriesLeft T₁ T₂ T₁.sink = seriesRight T₁ T₂ T₂.source :=
        Fin.ext (by rw [seriesLeft_val, seriesRight_val, sink_val, source_val]; omega)
      rw [mem_predClosed, hx_eq]
      exact (reflTransGen_seriesLeft (dominates_sink T₁ ⟨x.val, hlt⟩)).trans
        (hmid ▸ reflTransGen_seriesRight (source_dominates T₂ u₂))
    · exact (mem_predClosed _).mpr (reflTransGen_seriesRight ((mem_predClosed _).mp hw₂))

theorem card_predClosed_series_left (T₁ T₂ : SPTree) (u₁ : Fin T₁.numVerts) :
    (predClosed (T₁.series T₂).toDigraph (seriesLeft T₁ T₂ u₁)).card =
      (predClosed T₁.toDigraph u₁).card := by
  symm
  refine Finset.card_nbij (seriesLeft T₁ T₂) (fun w hw => ?_)
    (fun _ _ _ _ h => seriesLeft_injective T₁ T₂ h) ?_
  · rw [Finset.mem_coe, mem_predClosed_series_left]
    exact ⟨w, Finset.mem_coe.mp hw, rfl⟩
  · intro x hx
    rw [Finset.mem_coe, mem_predClosed_series_left] at hx
    obtain ⟨w, hw, rfl⟩ := hx
    exact ⟨w, Finset.mem_coe.mpr hw, rfl⟩

theorem card_predClosed_series_right (T₁ T₂ : SPTree) (u₂ : Fin T₂.numVerts)
    (hu₂ : u₂ ≠ T₂.source) :
    (predClosed (T₁.series T₂).toDigraph (seriesRight T₁ T₂ u₂)).card =
      T₁.numVerts + (predClosed T₂.toDigraph u₂).card - 1 := by
  let S₁ : Finset (Fin (T₁.series T₂).numVerts) :=
    Finset.univ.image (seriesLeft T₁ T₂)
  let S₂ : Finset (Fin (T₁.series T₂).numVerts) :=
    ((predClosed T₂.toDigraph u₂).erase T₂.source).image (seriesRight T₁ T₂)
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [S₁, S₂, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase] at hx1 hx2
    obtain ⟨a, rfl⟩ := hx1
    obtain ⟨b, ⟨hbn, -⟩, hab⟩ := hx2
    exact hbn ((seriesLeft_eq_seriesRight_iff T₁ T₂ a b).mp hab.symm).2
  have hunion : predClosed (T₁.series T₂).toDigraph (seriesRight T₁ T₂ u₂) = S₁ ∪ S₂ := by
    ext x
    rw [mem_predClosed_series_right T₁ T₂ u₂ hu₂, Finset.mem_union]
    simp only [S₁, S₂, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · rintro (hlt | ⟨w₂, hw₂, hwn, rfl⟩)
      · exact Or.inl ⟨⟨x.val, hlt⟩, Fin.ext rfl⟩
      · exact Or.inr ⟨w₂, ⟨hwn, hw₂⟩, rfl⟩
    · rintro (⟨a, rfl⟩ | ⟨w₂, ⟨hwn, hw₂⟩, rfl⟩)
      · exact Or.inl a.isLt
      · exact Or.inr ⟨w₂, hw₂, hwn, rfl⟩
  have hc1 : S₁.card = T₁.numVerts := by
    rw [Finset.card_image_of_injective _ (seriesLeft_injective T₁ T₂),
      Finset.card_univ, Fintype.card_fin]
  have hc2 : S₂.card = (predClosed T₂.toDigraph u₂).card - 1 := by
    rw [Finset.card_image_of_injective _ (seriesRight_injective T₁ T₂),
      Finset.card_erase_of_mem ((mem_predClosed _).mpr (source_dominates T₂ u₂))]
  have hpos : 1 ≤ (predClosed T₂.toDigraph u₂).card := card_predClosed_pos _ u₂
  rw [hunion, Finset.card_union_of_disjoint hdisj, hc1, hc2]
  omega

theorem mem_predClosed_par_left (T₁ T₂ : SPTree) (u₁ : Fin T₁.numVerts) (hu₁ : u₁ ≠ T₁.sink)
    (x : Fin (T₁.parallel T₂).numVerts) :
    x ∈ predClosed (T₁.parallel T₂).toDigraph (parLeft T₁ T₂ u₁) ↔
      ∃ w₁ ∈ predClosed T₁.toDigraph u₁, x = parLeft T₁ T₂ w₁ := by
  constructor
  · intro hx
    have hrtg : ReflTransGen (T₁.parallel T₂).toDigraph.Adj x (parLeft T₁ T₂ u₁) :=
      (mem_predClosed _).mp hx
    suffices h : ∀ y, ReflTransGen (T₁.parallel T₂).toDigraph.Adj x y →
        ∀ a : Fin T₁.numVerts, y = parLeft T₁ T₂ a → a ≠ T₁.sink →
        ∃ w₁ ∈ predClosed T₁.toDigraph a, x = parLeft T₁ T₂ w₁ from
      h _ hrtg u₁ rfl hu₁
    intro y hxy
    induction hxy with
    | refl =>
      intro a ha _
      exact ⟨a, self_mem_predClosed _ a, ha⟩
    | @tail b c _ hbc ih =>
      intro a hc han
      rcases hbc with ⟨b₁, c₁, hb, hc', hadj⟩ | ⟨b₂, c₂, hb, hc', hadj⟩
      · have hca : c₁ = a := parLeft_injective T₁ T₂ (hc'.trans hc)
        subst hca
        have hb1_ne : b₁ ≠ T₁.sink := fun h0 => not_adj_sink T₁ c₁ (h0 ▸ hadj)
        obtain ⟨w₁, hw₁, hx'⟩ := ih b₁ hb.symm hb1_ne
        exact ⟨w₁, predClosed_subset_of_reflTransGen _ (ReflTransGen.single hadj) hw₁, hx'⟩
      · exfalso
        rcases (parLeft_eq_parRight_iff T₁ T₂ a c₂).mp (hc.symm.trans hc'.symm) with
          ⟨-, h0⟩ | ⟨hsnk, -⟩
        · exact not_adj_source T₂ b₂ (h0 ▸ hadj)
        · exact han hsnk
  · rintro ⟨w₁, hw₁, rfl⟩
    exact (mem_predClosed _).mpr (reflTransGen_parLeft ((mem_predClosed _).mp hw₁))

theorem mem_predClosed_par_right (T₁ T₂ : SPTree) (u₂ : Fin T₂.numVerts)
    (hu₂ : u₂ ≠ T₂.sink) (x : Fin (T₁.parallel T₂).numVerts) :
    x ∈ predClosed (T₁.parallel T₂).toDigraph (parRight T₁ T₂ u₂) ↔
      ∃ w₂ ∈ predClosed T₂.toDigraph u₂, x = parRight T₁ T₂ w₂ := by
  constructor
  · intro hx
    have hrtg : ReflTransGen (T₁.parallel T₂).toDigraph.Adj x (parRight T₁ T₂ u₂) :=
      (mem_predClosed _).mp hx
    suffices h : ∀ y, ReflTransGen (T₁.parallel T₂).toDigraph.Adj x y →
        ∀ b : Fin T₂.numVerts, y = parRight T₁ T₂ b → b ≠ T₂.sink →
        ∃ w₂ ∈ predClosed T₂.toDigraph b, x = parRight T₁ T₂ w₂ from
      h _ hrtg u₂ rfl hu₂
    intro y hxy
    induction hxy with
    | refl =>
      intro b hb _
      exact ⟨b, self_mem_predClosed _ b, hb⟩
    | @tail c d _ hcd ih =>
      intro b hd hbn
      rcases hcd with ⟨c₁, d₁, hc, hd', hadj⟩ | ⟨c₂, d₂, hc, hd', hadj⟩
      · exfalso
        rcases (parLeft_eq_parRight_iff T₁ T₂ d₁ b).mp (hd'.trans hd) with
          ⟨h0, -⟩ | ⟨-, hsnk⟩
        · exact not_adj_source T₁ c₁ (h0 ▸ hadj)
        · exact hbn hsnk
      · have hdb : d₂ = b := parRight_injective T₁ T₂ (hd'.trans hd)
        subst hdb
        have hc2_ne : c₂ ≠ T₂.sink := fun h0 => not_adj_sink T₂ d₂ (h0 ▸ hadj)
        obtain ⟨w₂, hw₂, hx'⟩ := ih c₂ hc.symm hc2_ne
        exact ⟨w₂, predClosed_subset_of_reflTransGen _ (ReflTransGen.single hadj) hw₂, hx'⟩
  · rintro ⟨w₂, hw₂, rfl⟩
    exact (mem_predClosed _).mpr (reflTransGen_parRight ((mem_predClosed _).mp hw₂))

theorem card_predClosed_par_left (T₁ T₂ : SPTree) (u₁ : Fin T₁.numVerts) (hu₁ : u₁ ≠ T₁.sink) :
    (predClosed (T₁.parallel T₂).toDigraph (parLeft T₁ T₂ u₁)).card =
      (predClosed T₁.toDigraph u₁).card := by
  symm
  refine Finset.card_nbij (parLeft T₁ T₂) (fun w hw => ?_)
    (fun _ _ _ _ h => parLeft_injective T₁ T₂ h) ?_
  · rw [Finset.mem_coe, mem_predClosed_par_left T₁ T₂ u₁ hu₁]
    exact ⟨w, Finset.mem_coe.mp hw, rfl⟩
  · intro x hx
    rw [Finset.mem_coe, mem_predClosed_par_left T₁ T₂ u₁ hu₁] at hx
    obtain ⟨w, hw, rfl⟩ := hx
    exact ⟨w, Finset.mem_coe.mpr hw, rfl⟩

theorem card_predClosed_par_right (T₁ T₂ : SPTree) (u₂ : Fin T₂.numVerts) (hu₂ : u₂ ≠ T₂.sink) :
    (predClosed (T₁.parallel T₂).toDigraph (parRight T₁ T₂ u₂)).card =
      (predClosed T₂.toDigraph u₂).card := by
  symm
  refine Finset.card_nbij (parRight T₁ T₂) (fun w hw => ?_)
    (fun _ _ _ _ h => parRight_injective T₁ T₂ h) ?_
  · rw [Finset.mem_coe, mem_predClosed_par_right T₁ T₂ u₂ hu₂]
    exact ⟨w, Finset.mem_coe.mp hw, rfl⟩
  · intro x hx
    rw [Finset.mem_coe, mem_predClosed_par_right T₁ T₂ u₂ hu₂] at hx
    obtain ⟨w, hw, rfl⟩ := hx
    exact ⟨w, Finset.mem_coe.mpr hw, rfl⟩

end SPTree

/-! ### `IsSTSeriesParallel` and closure under edge, series, and parallel operations -/

/-- A directed graph `G` with distinguished source `s` and sink `t` is an *`s,t`-series-parallel
graph* (`main.tex` Section 5) if it is isomorphic (preserving `s` and `t`) to `T.toDigraph` for
some series-parallel decomposition tree `T`. -/
def IsSTSeriesParallel {V : Type*} (G : Digraph V) (s t : V) : Prop :=
  ∃ (T : SPTree) (e : Fin T.numVerts ≃ V),
    e T.source = s ∧ e T.sink = t ∧
    ∀ u v : Fin T.numVerts, G.Adj (e u) (e v) ↔ T.toDigraph.Adj u v

theorem isSTSeriesParallel_iff {V : Type*} {G : Digraph V} {s t : V} :
    IsSTSeriesParallel G s t ↔
      ∃ (T : SPTree) (e : Fin T.numVerts ≃ V),
        e T.source = s ∧ e T.sink = t ∧
        ∀ u v : Fin T.numVerts, G.Adj (e u) (e v) ↔ T.toDigraph.Adj u v := by rfl

theorem SPTree.isSTSeriesParallel_toDigraph (T : SPTree) :
    IsSTSeriesParallel T.toDigraph T.source T.sink :=
  ⟨T, Equiv.refl _, rfl, rfl, fun _ _ => Iff.rfl⟩

theorem IsSTSeriesParallel.isDAG {V : Type*} {G : Digraph V} {s t : V}
    (h : IsSTSeriesParallel G s t) : IsDAG G := by
  obtain ⟨T, e, -, -, hadj⟩ := h
  rw [isDAG_iff]
  intro v hv
  have htr : ∀ a b : V, TransGen G.Adj a b → TransGen T.toDigraph.Adj (e.symm a) (e.symm b) := by
    intro a b hab
    induction hab with
    | single eab =>
      exact TransGen.single ((hadj (e.symm _) (e.symm _)).mp (by simpa using eab))
    | tail _ ebc ih =>
      exact TransGen.tail ih ((hadj (e.symm _) (e.symm _)).mp (by simpa using ebc))
  exact (isDAG_iff.mp T.isDAG) (e.symm v) (htr v v hv)

/-- Base closure: a 2-vertex digraph consisting solely of the arc `(s, t)` is
`s,t`-series-parallel. -/
theorem isSTSeriesParallel_edge {V : Type*} (G : Digraph V) (s t : V) (hne : s ≠ t)
    (hall : ∀ v : V, v = s ∨ v = t) (hadj : ∀ u v : V, G.Adj u v ↔ u = s ∧ v = t) :
    IsSTSeriesParallel G s t := by
  classical
  let e : Fin SPTree.edge.numVerts ≃ V :=
    { toFun := fun i => if i.val = 0 then s else t
      invFun := fun v => if v = s then SPTree.edge.source else SPTree.edge.sink
      left_inv := fun i => by
        fin_cases i
        · simp [SPTree.source]
        · simp [SPTree.sink, SPTree.numVerts, hne.symm]
      right_inv := fun v => by
        rcases hall v with rfl | rfl
        · simp [SPTree.source]
        · simp [SPTree.sink, SPTree.numVerts, hne.symm] }
  refine ⟨SPTree.edge, e, by simp [e, SPTree.source], ?_, fun u v => ?_⟩
  · change (if SPTree.edge.sink.val = 0 then s else t) = t
    simp [SPTree.sink_val, SPTree.numVerts]
  · rw [hadj, SPTree.edge_adj_iff]
    fin_cases u <;> fin_cases v <;> simp [e, hne, hne.symm]

/-- Series closure: identifying `t₁ = s₂` of an `s₁,t₁`-series-parallel graph and an
`s₂,t₂`-series-parallel graph produces an `s₁,t₂`-series-parallel graph. -/
theorem isSTSeriesParallel_series {V₁ V₂ V : Type*}
    {G₁ : Digraph V₁} {s₁ t₁ : V₁} (h₁ : IsSTSeriesParallel G₁ s₁ t₁)
    {G₂ : Digraph V₂} {s₂ t₂ : V₂} (h₂ : IsSTSeriesParallel G₂ s₂ t₂)
    {G : Digraph V} (f₁ : V₁ → V) (f₂ : V₂ → V)
    (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂)
    (hover : ∀ a b, f₁ a = f₂ b ↔ a = t₁ ∧ b = s₂)
    (hcover : ∀ v : V, (∃ a, f₁ a = v) ∨ (∃ b, f₂ b = v))
    (hadj : ∀ u v : V, G.Adj u v ↔
      (∃ a b, f₁ a = u ∧ f₁ b = v ∧ G₁.Adj a b) ∨ (∃ a b, f₂ a = u ∧ f₂ b = v ∧ G₂.Adj a b)) :
    IsSTSeriesParallel G (f₁ s₁) (f₂ t₂) := by
  classical
  obtain ⟨T₁, e₁, hs₁, ht₁, ha₁⟩ := h₁
  obtain ⟨T₂, e₂, hs₂, ht₂, ha₂⟩ := h₂
  have h1 := T₁.two_le_numVerts
  have h2 := T₂.two_le_numVerts
  let toF : Fin (T₁.series T₂).numVerts → V := fun i =>
    if hlt : i.val < T₁.numVerts then f₁ (e₁ ⟨i.val, hlt⟩)
    else f₂ (e₂ ⟨i.val - (T₁.numVerts - 1), by
      have hi := i.isLt; simp only [SPTree.numVerts] at hi; omega⟩)
  have htoF_left : ∀ a : Fin T₁.numVerts, toF (T₁.seriesLeft T₂ a) = f₁ (e₁ a) := by
    intro a; simp [toF, SPTree.seriesLeft, a.isLt]
  have htoF_right : ∀ b : Fin T₂.numVerts, toF (T₁.seriesRight T₂ b) = f₂ (e₂ b) := by
    intro b
    by_cases hb : b = T₂.source
    · subst hb
      have hlt : (T₁.seriesRight T₂ T₂.source).val < T₁.numVerts := by
        rw [SPTree.seriesRight_val, SPTree.source_val]; omega
      simp only [toF, hlt, ↓reduceDIte]
      have hmid : (⟨(T₁.seriesRight T₂ T₂.source).val, hlt⟩ : Fin T₁.numVerts) = T₁.sink :=
        Fin.ext (by rw [SPTree.seriesRight_val, SPTree.source_val, SPTree.sink_val]; omega)
      rw [hmid, ht₁, hs₂]
      exact (hover t₁ s₂).mpr ⟨rfl, rfl⟩
    · have hbpos : 0 < b.val := by
        have : b.val ≠ 0 := fun h0 => hb (Fin.ext h0)
        omega
      have hnlt : ¬ (T₁.seriesRight T₂ b).val < T₁.numVerts := by
        rw [SPTree.seriesRight_val]; omega
      simp only [toF, hnlt, ↓reduceDIte]
      congr 2; exact Fin.ext (by dsimp only; rw [SPTree.seriesRight_val]; omega)
  have hbij : Function.Bijective toF := by
    refine ⟨?_, ?_⟩
    · intro i j hij
      by_cases hi : i.val < T₁.numVerts <;> by_cases hj : j.val < T₁.numVerts
      · simp only [toF, hi, hj, ↓reduceDIte] at hij
        have heq := congrArg Fin.val (e₁.injective (hf₁ hij))
        exact Fin.ext heq
      · exfalso
        simp only [toF, hi, hj, ↓reduceDIte] at hij
        have hEq := (hover _ _).mp hij
        have hb0 : (⟨j.val - (T₁.numVerts - 1), by
            have := j.isLt; simp only [SPTree.numVerts] at this; omega⟩ : Fin T₂.numVerts) =
            T₂.source := e₂.injective (hEq.2.trans hs₂.symm)
        have : j.val - (T₁.numVerts - 1) = 0 := congrArg Fin.val hb0
        omega
      · exfalso
        simp only [toF, hi, hj, ↓reduceDIte] at hij
        have hEq := (hover _ _).mp hij.symm
        have hb0 : (⟨i.val - (T₁.numVerts - 1), by
            have := i.isLt; simp only [SPTree.numVerts] at this; omega⟩ : Fin T₂.numVerts) =
            T₂.source := e₂.injective (hEq.2.trans hs₂.symm)
        have : i.val - (T₁.numVerts - 1) = 0 := congrArg Fin.val hb0
        omega
      · simp only [toF, hi, hj, ↓reduceDIte] at hij
        have heq := congrArg Fin.val (e₂.injective (hf₂ hij))
        exact Fin.ext (by dsimp at heq; omega)
    · intro v
      rcases hcover v with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · exact ⟨T₁.seriesLeft T₂ (e₁.symm a), by rw [htoF_left, e₁.apply_symm_apply]⟩
      · exact ⟨T₁.seriesRight T₂ (e₂.symm b), by rw [htoF_right, e₂.apply_symm_apply]⟩
  let e : Fin (T₁.series T₂).numVerts ≃ V := Equiv.ofBijective toF hbij
  refine ⟨T₁.series T₂, e, ?_, ?_, fun u v => ?_⟩
  · change toF (T₁.series T₂).source = f₁ s₁
    have hsrc : (T₁.series T₂).source = T₁.seriesLeft T₂ T₁.source := Fin.ext rfl
    rw [hsrc, htoF_left, hs₁]
  · change toF (T₁.series T₂).sink = f₂ t₂
    have hsnk : (T₁.series T₂).sink = T₁.seriesRight T₂ T₂.sink :=
      Fin.ext (by
        rw [SPTree.sink_val, SPTree.seriesRight_val, SPTree.sink_val, SPTree.numVerts]; omega)
    rw [hsnk, htoF_right, ht₂]
  · rw [hadj, SPTree.series_adj_iff]
    constructor
    · rintro (⟨a, b, hua, hvb, hab⟩ | ⟨a, b, hua, hvb, hab⟩)
      · left
        refine ⟨e₁.symm a, e₁.symm b, e.injective ?_, e.injective ?_,
          (ha₁ _ _).mp (by simpa using hab)⟩
        · change toF (T₁.seriesLeft T₂ (e₁.symm a)) = toF u
          rw [htoF_left, e₁.apply_symm_apply]; exact hua
        · change toF (T₁.seriesLeft T₂ (e₁.symm b)) = toF v
          rw [htoF_left, e₁.apply_symm_apply]; exact hvb
      · right
        refine ⟨e₂.symm a, e₂.symm b, e.injective ?_, e.injective ?_,
          (ha₂ _ _).mp (by simpa using hab)⟩
        · change toF (T₁.seriesRight T₂ (e₂.symm a)) = toF u
          rw [htoF_right, e₂.apply_symm_apply]; exact hua
        · change toF (T₁.seriesRight T₂ (e₂.symm b)) = toF v
          rw [htoF_right, e₂.apply_symm_apply]; exact hvb
    · rintro (⟨u₁, v₁, rfl, rfl, hab⟩ | ⟨u₂, v₂, rfl, rfl, hab⟩)
      · left
        exact ⟨e₁ u₁, e₁ v₁, (htoF_left u₁).symm, (htoF_left v₁).symm, (ha₁ u₁ v₁).mpr hab⟩
      · right
        exact ⟨e₂ u₂, e₂ v₂, (htoF_right u₂).symm, (htoF_right v₂).symm, (ha₂ u₂ v₂).mpr hab⟩

/-- Parallel closure: identifying `s₁ = s₂` and `t₁ = t₂` of two `s,t`-series-parallel graphs
produces an `s,t`-series-parallel graph. -/
theorem isSTSeriesParallel_parallel {V₁ V₂ V : Type*}
    {G₁ : Digraph V₁} {s₁ t₁ : V₁} (h₁ : IsSTSeriesParallel G₁ s₁ t₁)
    {G₂ : Digraph V₂} {s₂ t₂ : V₂} (h₂ : IsSTSeriesParallel G₂ s₂ t₂)
    {G : Digraph V} (f₁ : V₁ → V) (f₂ : V₂ → V)
    (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂)
    (hover : ∀ a b, f₁ a = f₂ b ↔ (a = s₁ ∧ b = s₂) ∨ (a = t₁ ∧ b = t₂))
    (hcover : ∀ v : V, (∃ a, f₁ a = v) ∨ (∃ b, f₂ b = v))
    (hadj : ∀ u v : V, G.Adj u v ↔
      (∃ a b, f₁ a = u ∧ f₁ b = v ∧ G₁.Adj a b) ∨ (∃ a b, f₂ a = u ∧ f₂ b = v ∧ G₂.Adj a b)) :
    IsSTSeriesParallel G (f₁ s₁) (f₁ t₁) := by
  classical
  obtain ⟨T₁, e₁, hs₁, ht₁, ha₁⟩ := h₁
  obtain ⟨T₂, e₂, hs₂, ht₂, ha₂⟩ := h₂
  have h1 := T₁.two_le_numVerts
  have h2 := T₂.two_le_numVerts
  let toF : Fin (T₁.parallel T₂).numVerts → V := fun i =>
    if hlt : i.val < T₁.numVerts - 1 then f₁ (e₁ ⟨i.val, by omega⟩)
    else if _ : i.val = T₁.numVerts + T₂.numVerts - 3 then f₁ t₁
    else f₂ (e₂ ⟨i.val - (T₁.numVerts - 2), by
      have hi := i.isLt; simp only [SPTree.numVerts] at hi; omega⟩)
  have htoF_left : ∀ a : Fin T₁.numVerts, toF (T₁.parLeft T₂ a) = f₁ (e₁ a) := by
    intro a
    by_cases ha : a.val < T₁.numVerts - 1
    · have hval : (T₁.parLeft T₂ a).val = a.val := by rw [SPTree.parLeft_val]; simp [ha]
      have hlt : (T₁.parLeft T₂ a).val < T₁.numVerts - 1 := by omega
      simp only [toF, hlt, ↓reduceDIte]
      congr 2; exact Fin.ext hval
    · have ha_snk : a = T₁.sink := by
        have := a.isLt; exact Fin.ext (by rw [SPTree.sink_val]; omega)
      subst ha_snk
      have hval : (T₁.parLeft T₂ T₁.sink).val = T₁.numVerts + T₂.numVerts - 3 := by
        rw [SPTree.parLeft_val, SPTree.sink_val]; simp
      have hnlt : ¬ (T₁.parLeft T₂ T₁.sink).val < T₁.numVerts - 1 := by omega
      simp only [toF, hnlt, ↓reduceDIte]
      simp only [hval, ↓reduceDIte, ht₁]
  have htoF_right : ∀ b : Fin T₂.numVerts, toF (T₁.parRight T₂ b) = f₂ (e₂ b) := by
    intro b
    by_cases hb0 : b.val = 0
    · have hb : b = T₂.source := Fin.ext hb0
      subst hb
      have hval : (T₁.parRight T₂ T₂.source).val = 0 := by
        rw [SPTree.parRight_val, SPTree.source_val]; simp
      have hlt : (T₁.parRight T₂ T₂.source).val < T₁.numVerts - 1 := by omega
      simp only [toF, hlt, ↓reduceDIte]
      have h0 : (⟨(T₁.parRight T₂ T₂.source).val, by omega⟩ : Fin T₁.numVerts) = T₁.source :=
        Fin.ext (by rw [SPTree.source_val]; exact hval)
      rw [h0, hs₁, hs₂]
      exact (hover s₁ s₂).mpr (Or.inl ⟨rfl, rfl⟩)
    · by_cases hbt : b.val = T₂.numVerts - 1
      · have hb : b = T₂.sink := Fin.ext hbt
        subst hb
        have hval : (T₁.parRight T₂ T₂.sink).val = T₁.numVerts + T₂.numVerts - 3 := by
          rw [SPTree.parRight_val, SPTree.sink_val]; split_ifs <;> omega
        have hnlt : ¬ (T₁.parRight T₂ T₂.sink).val < T₁.numVerts - 1 := by omega
        simp only [toF, hnlt, ↓reduceDIte]
        simp only [hval, ↓reduceDIte, ht₂]
        exact (hover t₁ t₂).mpr (Or.inr ⟨rfl, rfl⟩)
      · have hb := b.isLt
        have hval : (T₁.parRight T₂ b).val = T₁.numVerts - 2 + b.val := by
          rw [SPTree.parRight_val]; simp [hb0, hbt]
        have hnlt : ¬ (T₁.parRight T₂ b).val < T₁.numVerts - 1 := by omega
        have hnsnk : (T₁.parRight T₂ b).val ≠ T₁.numVerts + T₂.numVerts - 3 := by omega
        simp only [toF, hnlt, hnsnk, ↓reduceDIte]
        congr 2; exact Fin.ext (by dsimp only; omega)
  have hbij : Function.Bijective toF := by
    refine ⟨?_, ?_⟩
    · intro i j hij
      have hi_lt := i.isLt
      have hj_lt := j.isLt
      simp only [SPTree.numVerts] at hi_lt hj_lt
      by_cases hi1 : i.val < T₁.numVerts - 1 <;> by_cases hj1 : j.val < T₁.numVerts - 1
      · simp only [toF, hi1, hj1, ↓reduceDIte] at hij
        have heq := congrArg Fin.val (e₁.injective (hf₁ hij))
        exact Fin.ext heq
      · by_cases hj2 : j.val = T₁.numVerts + T₂.numVerts - 3
        · exfalso
          simp only [toF, hi1, hj1, ↓reduceDIte] at hij
          simp only [hj2, ↓reduceDIte] at hij
          have heq := e₁.injective ((hf₁ hij).trans ht₁.symm)
          have : i.val = T₁.numVerts - 1 := congrArg Fin.val heq
          omega
        · exfalso
          simp only [toF, hi1, hj1, ↓reduceDIte] at hij
          simp only [hj2, ↓reduceDIte] at hij
          rcases (hover _ _).mp hij with ⟨-, hb⟩ | ⟨-, hb⟩
          · have : j.val - (T₁.numVerts - 2) = 0 :=
              congrArg Fin.val (e₂.injective (hb.trans hs₂.symm))
            omega
          · have : j.val - (T₁.numVerts - 2) = T₂.numVerts - 1 :=
              congrArg Fin.val (e₂.injective (hb.trans ht₂.symm))
            omega
      · by_cases hi2 : i.val = T₁.numVerts + T₂.numVerts - 3
        · exfalso
          simp only [toF, hi1, hj1, ↓reduceDIte] at hij
          simp only [hi2, ↓reduceDIte] at hij
          have heq := e₁.injective ((hf₁ hij.symm).trans ht₁.symm)
          have : j.val = T₁.numVerts - 1 := congrArg Fin.val heq
          omega
        · exfalso
          simp only [toF, hi1, hj1, ↓reduceDIte] at hij
          simp only [hi2, ↓reduceDIte] at hij
          rcases (hover _ _).mp hij.symm with ⟨-, hb⟩ | ⟨-, hb⟩
          · have : i.val - (T₁.numVerts - 2) = 0 :=
              congrArg Fin.val (e₂.injective (hb.trans hs₂.symm))
            omega
          · have : i.val - (T₁.numVerts - 2) = T₂.numVerts - 1 :=
              congrArg Fin.val (e₂.injective (hb.trans ht₂.symm))
            omega
      · by_cases hi2 : i.val = T₁.numVerts + T₂.numVerts - 3 <;>
        by_cases hj2 : j.val = T₁.numVerts + T₂.numVerts - 3
        · exact Fin.ext (by omega)
        · exfalso
          simp only [toF, hi1, hj1, ↓reduceDIte] at hij
          simp only [hi2, hj2, ↓reduceDIte] at hij
          rcases (hover _ _).mp hij with ⟨-, hb⟩ | ⟨-, hb⟩
          · have : j.val - (T₁.numVerts - 2) = 0 :=
              congrArg Fin.val (e₂.injective (hb.trans hs₂.symm))
            omega
          · have : j.val - (T₁.numVerts - 2) = T₂.numVerts - 1 :=
              congrArg Fin.val (e₂.injective (hb.trans ht₂.symm))
            omega
        · exfalso
          simp only [toF, hi1, hj1, ↓reduceDIte] at hij
          simp only [hi2, hj2, ↓reduceDIte] at hij
          rcases (hover _ _).mp hij.symm with ⟨-, hb⟩ | ⟨-, hb⟩
          · have : i.val - (T₁.numVerts - 2) = 0 :=
              congrArg Fin.val (e₂.injective (hb.trans hs₂.symm))
            omega
          · have : i.val - (T₁.numVerts - 2) = T₂.numVerts - 1 :=
              congrArg Fin.val (e₂.injective (hb.trans ht₂.symm))
            omega
        · simp only [toF, hi1, hj1, ↓reduceDIte] at hij
          simp only [hi2, hj2, ↓reduceDIte] at hij
          have heq := congrArg Fin.val (e₂.injective (hf₂ hij))
          exact Fin.ext (by dsimp at heq; omega)
    · intro v
      rcases hcover v with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · exact ⟨T₁.parLeft T₂ (e₁.symm a), by rw [htoF_left, e₁.apply_symm_apply]⟩
      · exact ⟨T₁.parRight T₂ (e₂.symm b), by rw [htoF_right, e₂.apply_symm_apply]⟩
  let e : Fin (T₁.parallel T₂).numVerts ≃ V := Equiv.ofBijective toF hbij
  refine ⟨T₁.parallel T₂, e, ?_, ?_, fun u v => ?_⟩
  · change toF (T₁.parallel T₂).source = f₁ s₁
    have hsrc : (T₁.parallel T₂).source = T₁.parLeft T₂ T₁.source :=
      Fin.ext (by
        rw [SPTree.source_val, SPTree.parLeft_val, SPTree.source_val]; split_ifs <;> omega)
    rw [hsrc, htoF_left, hs₁]
  · change toF (T₁.parallel T₂).sink = f₁ t₁
    have hsnk : (T₁.parallel T₂).sink = T₁.parLeft T₂ T₁.sink :=
      Fin.ext (by
        rw [SPTree.sink_val, SPTree.parLeft_val, SPTree.sink_val]
        simp only [SPTree.numVerts]
        split_ifs <;> omega)
    rw [hsnk, htoF_left, ht₁]
  · rw [hadj, SPTree.parallel_adj_iff]
    constructor
    · rintro (⟨a, b, hua, hvb, hab⟩ | ⟨a, b, hua, hvb, hab⟩)
      · left
        refine ⟨e₁.symm a, e₁.symm b, e.injective ?_, e.injective ?_,
          (ha₁ _ _).mp (by simpa using hab)⟩
        · change toF (T₁.parLeft T₂ (e₁.symm a)) = toF u
          rw [htoF_left, e₁.apply_symm_apply]; exact hua
        · change toF (T₁.parLeft T₂ (e₁.symm b)) = toF v
          rw [htoF_left, e₁.apply_symm_apply]; exact hvb
      · right
        refine ⟨e₂.symm a, e₂.symm b, e.injective ?_, e.injective ?_,
          (ha₂ _ _).mp (by simpa using hab)⟩
        · change toF (T₁.parRight T₂ (e₂.symm a)) = toF u
          rw [htoF_right, e₂.apply_symm_apply]; exact hua
        · change toF (T₁.parRight T₂ (e₂.symm b)) = toF v
          rw [htoF_right, e₂.apply_symm_apply]; exact hvb
    · rintro (⟨u₁, v₁, rfl, rfl, hab⟩ | ⟨u₂, v₂, rfl, rfl, hab⟩)
      · left
        exact ⟨e₁ u₁, e₁ v₁, (htoF_left u₁).symm, (htoF_left v₁).symm, (ha₁ u₁ v₁).mpr hab⟩
      · right
        exact ⟨e₂ u₂, e₂ v₂, (htoF_right u₂).symm, (htoF_right v₂).symm, (ha₂ u₂ v₂).mpr hab⟩

/-! ### Verified Case-1 counterexamples to the literal Claim 1 & Claim 2 formulas in `main.tex` -/

/-- Helper: any injective total labeling `V → Fin |V|` produces a good allocation. -/
theorem isGood_of_injective_labeling (T : SPTree) (f : Fin T.numVerts → Fin T.numVerts)
    (hf : Function.Injective f) :
    IsGood T.toDigraph (Allocation.ofLabeling fun v => some (f v)) := by
  rw [isGood_iff_card_dominatingAgents]
  intro v
  have hdom : dominatingAgents T.toDigraph (Allocation.ofLabeling fun u => some (f u)) v =
      (predClosed T.toDigraph v).image f := by
    ext i
    simp only [mem_dominatingAgents, agentDominates_iff_predClosed,
      Allocation.toLabeling_ofLabeling, Option.some.injEq, Finset.mem_image]
  rw [hdom, Finset.card_image_of_injective _ hf, Fintype.card_fin]
  have hle : (predClosed T.toDigraph v).card ≤ T.numVerts := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (predClosed T.toDigraph v)
  omega

/-- **Counterexample to Claim 2's literal recurrence (`main.tex` lines 1154–1156)**:
On `P₂ = edge ∘ edge` (`|V₁| = 2, |V₂| = 2, |V| = 3`) with `k = 3`, the literal formula sets
`k₁ = min(3, 2) = 2` and `k₂ = min(3 - 2, 2) = 1`. Using the base-case labelings
`λ₁^(2)` (`s ↦ ⊥, c ↦ 0`) and `λ₂^(1)` (`c ↦ ⊥, t ↦ NULL`) from `main.tex` line 1121,
the resulting labeling assigns `t ↦ NULL`, so only 2 agents dominate `t` (not `{t}`-good). -/
theorem series_paper_formula_counterexample :
    let P₂ := SPTree.series .edge .edge
    let lam1 : Fin SPTree.edge.numVerts → Option (Fin 2) :=
      fun u => some ⟨u.val, u.isLt⟩
    let lam2 : Fin SPTree.edge.numVerts → Option (Fin 1) :=
      fun u => if u.val = 0 then some ⟨0, by decide⟩ else none
    let lamPaper : Fin P₂.numVerts → Option (Fin 3) := fun v =>
      if h : v.val < SPTree.edge.numVerts then
        (lam1 ⟨v.val, h⟩).map (Fin.castLE (by decide : 2 ≤ 3))
      else
        (lam2 ⟨v.val - 1, by
          have := v.isLt; simp only [P₂, SPTree.numVerts] at this ⊢; omega⟩).map
          fun a => if a.val = 0 then ⟨0, by decide⟩ else ⟨1 + (a.val - 1 + 1) % 2, by omega⟩
    IsGood SPTree.edge.toDigraph (Allocation.ofLabeling lam1) ∧
    IsGood SPTree.edge.toDigraph (Allocation.ofLabeling lam2) ∧
    ¬ IsGood P₂.toDigraph (Allocation.ofLabeling lamPaper) := by
  dsimp only
  have h1 : IsGood SPTree.edge.toDigraph
      (Allocation.ofLabeling fun u : Fin SPTree.edge.numVerts => some (⟨u.val, u.isLt⟩ : Fin 2)) :=
    isGood_of_injective_labeling .edge (fun u => ⟨u.val, u.isLt⟩)
      (fun _ _ h => Fin.ext (congrArg Fin.val h))
  have h2 : IsGood SPTree.edge.toDigraph
      (Allocation.ofLabeling fun u : Fin SPTree.edge.numVerts =>
        if u.val = 0 then some (0 : Fin 1) else none) := by
    rw [isGood_iff_card_dominatingAgents]
    intro v
    have hd : dominatingAgents SPTree.edge.toDigraph
        (Allocation.ofLabeling fun u : Fin SPTree.edge.numVerts =>
          if u.val = 0 then some (0 : Fin 1) else none) v = {0} := by
      ext i
      have hi0 : i = 0 := Fin.eq_zero i
      subst hi0
      simp only [mem_dominatingAgents, agentDominates_iff_predClosed, Finset.mem_singleton,
        iff_true]
      refine ⟨SPTree.edge.source, (mem_predClosed _).mpr (SPTree.source_dominates .edge v), ?_⟩
      rw [Allocation.toLabeling_ofLabeling]; rfl
    rw [hd, Finset.card_singleton, Fintype.card_fin]
    have hpos := card_predClosed_pos SPTree.edge.toDigraph v
    omega
  refine ⟨h1, h2, ?_⟩
  intro hgood
  rw [isGood_iff_card_dominatingAgents] at hgood
  set P₂ := SPTree.series .edge .edge
  set lamPaper : Fin P₂.numVerts → Option (Fin 3) := fun v =>
    if h : v.val < SPTree.edge.numVerts then
      (some (⟨v.val, h⟩ : Fin 2)).map (Fin.castLE (by decide : 2 ≤ 3))
    else
      (if v.val - 1 = 0 then some (⟨0, by decide⟩ : Fin 1) else none).map
        fun a => if a.val = 0 then ⟨0, by decide⟩ else ⟨1 + (a.val - 1 + 1) % 2, by omega⟩
  have hsnk := hgood P₂.sink
  rw [SPTree.predClosed_sink, Finset.card_univ, Fintype.card_fin, Fintype.card_fin] at hsnk
  have hnot2 :
      (2 : Fin 3) ∉ dominatingAgents P₂.toDigraph (Allocation.ofLabeling lamPaper) P₂.sink := by
    rw [mem_dominatingAgents, agentDominates_iff_predClosed]
    rintro ⟨w, -, hw⟩
    rw [Allocation.toLabeling_ofLabeling] at hw
    fin_cases w <;> simp [lamPaper, P₂, SPTree.numVerts] at hw
  have hlt : (dominatingAgents P₂.toDigraph (Allocation.ofLabeling lamPaper) P₂.sink).card < 3 := by
    have hsub : dominatingAgents P₂.toDigraph (Allocation.ofLabeling lamPaper) P₂.sink ⊆
        (Finset.univ : Finset (Fin 3)).erase 2 := by
      intro i hi
      exact Finset.mem_erase.mpr ⟨fun h => hnot2 (h ▸ hi), Finset.mem_univ i⟩
    have hc := Finset.card_le_card hsub
    simp at hc
    omega
  have hsnk' : (dominatingAgents P₂.toDigraph (Allocation.ofLabeling lamPaper) P₂.sink).card = 3 :=
    hsnk
  omega

/-- **Counterexample to Claim 1's literal recurrence (`main.tex` lines 1130–1132, 1146–1147)**:
Let `P₂ = edge ∘ edge` (`|V₁| = 3`), `G₂ = P₂ ∥ P₂` (`|V₂| = 4`), and `H = P₂ ∥ G₂` (`|V| = 5`).
With `k = 5` (so `k₁ = 3, k₂ = 4`, `k₁ + k₂ = 7 = k + 2`), the valid good labelings
`λ₁^(3) : (s ↦ ⊥, c ↦ 0, t ↦ 1)` on `P₂` and `λ₂^(4) : (s ↦ ⊥, a ↦ 0, b ↦ 2, t ↦ 1)` on `G₂`
(itself produced by Claim 1 on `P₂ ∥ P₂`) are combined by the literal shift
`v ∈ V₂ \ V₁ ↦ (λ₂(v) + k₁ - 1) mod (k - 1) = (λ₂(v) + 2) mod 4`, mapping `a ↦ 2` and `b ↦ 0`.
Agent `3` (index `4 : Fin 5`) is never assigned to any vertex, so `t` is dominated by only 4
agents instead of 5, violating `{t}`-goodness. -/
theorem parallel_paper_formula_counterexample :
    let P₂ := SPTree.series .edge .edge
    let G₂ := SPTree.parallel P₂ P₂
    let H := SPTree.parallel P₂ G₂
    let lam1 : Fin P₂.numVerts → Option (Fin 3) := fun v => some ⟨v.val, v.isLt⟩
    let f2 : Fin G₂.numVerts → Fin 4 := fun v =>
      match v.val with
      | 0 => ⟨0, by decide⟩
      | 1 => ⟨1, by decide⟩
      | 2 => ⟨3, by decide⟩
      | _ => ⟨2, by decide⟩
    let lam2 : Fin G₂.numVerts → Option (Fin 4) := fun v => some (f2 v)
    let lamPaper : Fin H.numVerts → Option (Fin 5) := fun v =>
      if h : v.val < P₂.numVerts - 1 then
        (lam1 ⟨v.val, by omega⟩).map (Fin.castLE (by decide : 3 ≤ 5))
      else if v.val = H.numVerts - 1 then
        (lam1 P₂.sink).map (Fin.castLE (by decide : 3 ≤ 5))
      else
        (lam2 ⟨v.val - (P₂.numVerts - 2), by
          have := v.isLt; simp only [H, P₂, G₂, SPTree.numVerts] at this ⊢; omega⟩).map
            fun a => if a.val = 0 then ⟨0, by decide⟩
              else ⟨1 + ((a.val - 1) + (3 - 1)) % (5 - 1), by omega⟩
    IsGood P₂.toDigraph (Allocation.ofLabeling lam1) ∧
    IsGood G₂.toDigraph (Allocation.ofLabeling lam2) ∧
    ¬ IsGood H.toDigraph (Allocation.ofLabeling lamPaper) := by
  dsimp only
  set P₂ := SPTree.series .edge .edge
  set G₂ := SPTree.parallel P₂ P₂
  set H := SPTree.parallel P₂ G₂
  have h1 : IsGood P₂.toDigraph
      (Allocation.ofLabeling fun v : Fin P₂.numVerts => some (⟨v.val, v.isLt⟩ : Fin 3)) :=
    isGood_of_injective_labeling P₂ (fun v => ⟨v.val, v.isLt⟩)
      (fun _ _ h => Fin.ext (congrArg Fin.val h))
  have h2 : IsGood G₂.toDigraph
      (Allocation.ofLabeling fun v : Fin G₂.numVerts =>
        some (match v.val with
          | 0 => (0 : Fin 4)
          | 1 => 1
          | 2 => 3
          | _ => 2)) := by
    refine isGood_of_injective_labeling G₂ _ ?_
    intro a b hab
    have hval := congrArg Fin.val hab
    have ha : a.val < 4 := a.isLt
    have hb : b.val < 4 := b.isLt
    rcases (by omega : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 ∨ a.val = 3) with ha0 | ha1 | ha2 | ha3 <;>
    rcases (by omega : b.val = 0 ∨ b.val = 1 ∨ b.val = 2 ∨ b.val = 3) with hb0 | hb1 | hb2 | hb3
    all_goals
      try simp only [ha0] at hval
      try simp only [ha1] at hval
      try simp only [ha2] at hval
      try simp only [ha3] at hval
      try simp only [hb0] at hval
      try simp only [hb1] at hval
      try simp only [hb2] at hval
      try simp only [hb3] at hval
      exact Fin.ext (by omega)
  refine ⟨h1, h2, ?_⟩
  intro hgood
  rw [isGood_iff_card_dominatingAgents] at hgood
  set lamPaper : Fin H.numVerts → Option (Fin 5) := fun v =>
    if h : v.val < P₂.numVerts - 1 then
      (some (⟨v.val, by have : P₂.numVerts = 3 := rfl; omega⟩ : Fin 3)).map
        (Fin.castLE (by decide : 3 ≤ 5))
    else if v.val = H.numVerts - 1 then
      (some (⟨P₂.sink.val, P₂.sink.isLt⟩ : Fin 3)).map (Fin.castLE (by decide : 3 ≤ 5))
    else
      (some (match v.val - (P₂.numVerts - 2) with
        | 0 => (⟨0, by decide⟩ : Fin 4)
        | 1 => ⟨1, by decide⟩
        | 2 => ⟨3, by decide⟩
        | _ => ⟨2, by decide⟩)).map
          fun a => if a.val = 0 then ⟨0, by decide⟩
            else ⟨1 + ((a.val - 1) + (3 - 1)) % (5 - 1), by omega⟩
  have hsnk := hgood H.sink
  rw [SPTree.predClosed_sink, Finset.card_univ, Fintype.card_fin, Fintype.card_fin] at hsnk
  have hnot4 :
      (4 : Fin 5) ∉ dominatingAgents H.toDigraph (Allocation.ofLabeling lamPaper) H.sink := by
    rw [mem_dominatingAgents, agentDominates_iff_predClosed]
    rintro ⟨w, -, hw⟩
    rw [Allocation.toLabeling_ofLabeling] at hw
    fin_cases w <;> simp [lamPaper, H, G₂, P₂, SPTree.numVerts, SPTree.sink] at hw
  have hlt : (dominatingAgents H.toDigraph (Allocation.ofLabeling lamPaper) H.sink).card < 5 := by
    have hsub : dominatingAgents H.toDigraph (Allocation.ofLabeling lamPaper) H.sink ⊆
        (Finset.univ : Finset (Fin 5)).erase 4 := by
      intro i hi
      exact Finset.mem_erase.mpr ⟨fun h => hnot4 (h ▸ hi), Finset.mem_univ i⟩
    have hc := Finset.card_le_card hsub
    simp at hc
    omega
  have hsnk' : (dominatingAgents H.toDigraph (Allocation.ofLabeling lamPaper) H.sink).card = 5 :=
    hsnk
  omega

end

end Papers.arxiv_2402_00921
