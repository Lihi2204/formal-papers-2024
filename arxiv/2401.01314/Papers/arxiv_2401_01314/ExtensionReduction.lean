module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Jastrząb, Frédéric Lardeux, Eric
   Monfroy, "Classifying Words with 3-sort Automata", arXiv:2401.01314,
   https://arxiv.org/abs/2401.01314. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.CNF
public import Mathlib.Data.Fin.Basic
public import Papers.arxiv_2401_01314.CNFHelpers
public import Papers.arxiv_2401_01314.Defs

import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The `k`-to-`(k+2)` Extension, Reduction, and `O((k+2)²)` Complexity Bound (Section 2.5)

This module formalizes Section 2.5 ("From `O(k³)` to `O((k+2)²)`") of Jastrząb, Lardeux, and
Monfroy, *Classifying Words with 3-sort Automata* (`arXiv:2401.01314`, `main.tex:442-578`).

## Main definitions

- `embedState`, `accSink`, `rejSink`: canonical indexing of `K = {1, …, k}` and the two dedicated
  final states `q_{k+1}` (`accSink k`) and `q_{k+2}` (`rejSink k`) inside `Fin (k + 2)` (`K_+`).
- `extendToKPlusTwo`: constructs the `(k+2)_3NFA` `A'` from a `k_3NFA` `A` by copying transitions
  and existentially duplicating incoming transitions of `F₊` and `F₋` to `q_{k+1}` and `q_{k+2}`
  (`main.tex:448-466`, repairing the universal biconditional at `main.tex:461`).
- `NoOutgoingSinks`, `IsValidExtended3NFA`: formalization of Constraints (12)–(15) and (22)–(31)
  characterizing `(k+2)_3NFA⋆` extensions (`main.tex:478-575`).
- `reduceToK`: removes `q_{k+1}`, `q_{k+2}` and their incoming transitions, setting final states
  from `(a⋆, r⋆)` (`main.tex:543-544`).
- `ExtVar`, `sinkSuffixStepCNF`, `extendedModelCNF`: explicit `Cslib.Logic.PL.CNF` encoding of
  the `(k+2)_3NFA⋆` suffix/reduction model with quadratic `O(σ k²)` suffix-building complexity.

## Main results

- `literal_duplication_biconditional_inconsistent`: counterexample disproving the literal
  universal biconditional `∀ q_j ∈ F₊, δ(a, q_i, q_j) ↔ δ'(a, q_i, q_{k+1})` (`main.tex:461`).
- `extendToKPlusTwo_acceptLanguage`, `extendToKPlusTwo_rejectLanguage`: exact language
  preservation on all non-empty words.
- `extendToKPlusTwo_isValidExtended`, `reduceToK_isConsistent`,
  `exists_consistent_k_iff_exists_validExtended`: exact bidirectional equivalence between
  sample-consistent `k_3NFA`s and valid `(k+2)_3NFA⋆` extensions (for `λ ∉ S`).
- `sinkReach_cons_iff`, `sinkReach_append_iff`: exact `K`-indexed suffix and hybrid-split
  Equations (16)–(21) (`main.tex:494-512`) under `NoOutgoingSinks`.
- `extendedModelCNF_satisfiable_iff`, `extendedModelCNF_length_le`: equisatisfiability and
  quadratic `O((|Σ| + σ) k²)` clause bound reducing suffix complexity from `O(σ k³)` to
  `O(σ (k+2)²)`.
-/

public section

namespace Papers.arxiv_2401_01314

open Cslib.Logic.PL

universe u

/-! ### State Indexing in `K_+ = {1, …, k + 2}` (`main.tex:473`) -/

section StateIndexing

/-- Embeds a core state `i ∈ K = Fin k` into `K_+ = Fin (k + 2)`. -/
def embedState {k : ℕ} (i : Fin k) : Fin (k + 2) :=
  ⟨i.1, by omega⟩

/-- The unique accepting final state `q_{k+1}` in `Fin (k + 2)`. -/
def accSink (k : ℕ) : Fin (k + 2) :=
  ⟨k, by omega⟩

/-- The unique rejecting final state `q_{k+2}` in `Fin (k + 2)`. -/
def rejSink (k : ℕ) : Fin (k + 2) :=
  ⟨k + 1, by omega⟩

theorem embedState_injective {k : ℕ} : Function.Injective (@embedState k) := by
  intro i j hij
  ext
  simpa [embedState] using congrArg Fin.val hij

theorem embedState_ne_accSink {k : ℕ} (i : Fin k) : embedState i ≠ accSink k := by
  intro h
  have := congrArg Fin.val h
  simp only [embedState, accSink] at this
  omega

theorem embedState_ne_rejSink {k : ℕ} (i : Fin k) : embedState i ≠ rejSink k := by
  intro h
  have := congrArg Fin.val h
  simp only [embedState, rejSink] at this
  omega

theorem accSink_ne_rejSink (k : ℕ) : accSink k ≠ rejSink k := by
  intro h
  have := congrArg Fin.val h
  simp only [accSink, rejSink] at this
  omega

/-- Every state in `Fin (k + 2)` is either an embedded state `embedState i`, `accSink k`, or
`rejSink k`. -/
theorem fin_k_add_two_cases {k : ℕ} (q : Fin (k + 2)) :
    (∃ i : Fin k, q = embedState i) ∨ q = accSink k ∨ q = rejSink k := by
  by_cases h1 : q.1 < k
  · exact Or.inl ⟨⟨q.1, h1⟩, Fin.ext rfl⟩
  · by_cases h2 : q.1 = k
    · exact Or.inr (Or.inl (Fin.ext h2))
    · have h3 : q.1 = k + 1 := by omega
      exact Or.inr (Or.inr (Fin.ext h3))

end StateIndexing

/-! ### Formalization Note 2: Literal Duplication Biconditional (`main.tex:461`) -/

section DuplicationCounterexample

/-- Concrete 3-state `3NFA` with two accepting states `F₊ = {1, 2}` where `0 --0--> 1` holds
while `0 --0--> 2` does not. -/
def dupCounterexampleNFA : ThreeSortNFA (Fin 2) (Fin 3) where
  step q s :=
    if q = 0 ∧ s = 0 then {1}
    else if q = 0 ∧ s = 1 then {0}
    else ∅
  start := {0}
  accept := {1, 2}
  reject := {0}

/-- Concrete 2-symbol sample `S⁺ = {[0]}, S⁻ = {[1]}` for the duplication counterexample. -/
def dupCounterexampleSample : Sample (Fin 2) where
  pos := {[(0 : Fin 2)]}
  neg := {[(1 : Fin 2)]}

theorem dupCounterexampleNFA_consistent :
    dupCounterexampleNFA.HasSingleStart 0 ∧
      dupCounterexampleSample.IsConsistent dupCounterexampleNFA := by
  refine ⟨by rw [ThreeSortNFA.hasSingleStart_iff]; rfl, ?_⟩
  rw [Sample.isConsistent_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [Set.disjoint_left]
    intro q h1 h2
    simp only [dupCounterexampleNFA, Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2
    rcases h1 with rfl | rfl <;> exact absurd h2 (by decide)
  · intro w hw
    simp only [dupCounterexampleSample, Finset.mem_singleton] at hw
    subst hw
    constructor
    · rw [ThreeSortNFA.mem_acceptLanguage_iff_evalFrom]
      refine ⟨1, Or.inl rfl, ?_⟩
      simp [dupCounterexampleNFA, NFA.stepSet_singleton]
    · rw [ThreeSortNFA.mem_rejectLanguage_iff_evalFrom]
      rintro ⟨t, ht, heval⟩
      simp only [dupCounterexampleNFA, Set.mem_singleton_iff] at ht
      subst ht
      simp [dupCounterexampleNFA, NFA.stepSet_singleton] at heval
  · intro w hw
    simp only [dupCounterexampleSample, Finset.mem_singleton] at hw
    subst hw
    constructor
    · rw [ThreeSortNFA.mem_rejectLanguage_iff_evalFrom]
      refine ⟨0, Set.mem_singleton 0, ?_⟩
      simp [dupCounterexampleNFA, NFA.stepSet_singleton]
    · rw [ThreeSortNFA.mem_acceptLanguage_iff_evalFrom]
      rintro ⟨t, ht, heval⟩
      simp only [dupCounterexampleNFA, Set.mem_insert_iff, Set.mem_singleton_iff] at ht
      rcases ht with rfl | rfl <;> simp [dupCounterexampleNFA, NFA.stepSet_singleton] at heval

/-- **Formalization Note 2 (Disproof of literal duplication biconditional, `main.tex:461`)**:
The literal displayed condition `∀ i ∈ K, ∀ q_j ∈ F₊, δ(a, q_i, q_j) ↔ δ'(a, q_i, q_{k+1})`
admits no transition function `δ'` whenever `|F₊| ≥ 2` and two accepting states disagree on
an incoming transition from `(q_i, a)`. -/
theorem literal_duplication_biconditional_inconsistent :
    ¬ ∃ δ' : Fin 5 → Fin 2 → Set (Fin 5),
      ∀ (i : Fin 3) (qj : Fin 3), qj ∈ dupCounterexampleNFA.accept →
        ∀ a : Fin 2, qj ∈ dupCounterexampleNFA.step i a ↔
          accSink 3 ∈ δ' (embedState i) a := by
  rintro ⟨δ', hδ'⟩
  have h1 : (1 : Fin 3) ∈ dupCounterexampleNFA.accept := Or.inl rfl
  have h2 : (2 : Fin 3) ∈ dupCounterexampleNFA.accept := Or.inr rfl
  have hstep1 : (1 : Fin 3) ∈ dupCounterexampleNFA.step 0 0 := by
    simp [dupCounterexampleNFA]
  have hstep2 : (2 : Fin 3) ∉ dupCounterexampleNFA.step 0 0 := by
    simp [dupCounterexampleNFA]
  have hsink : accSink 3 ∈ δ' (embedState (0 : Fin 3)) 0 := (hδ' 0 1 h1 0).mp hstep1
  exact hstep2 ((hδ' 0 2 h2 0).mpr hsink)

end DuplicationCounterexample

/-! ### The `(k+2)` Extension, No-Outgoing Sinks, and `k` Reduction (`main.tex:448-575`) -/

section ExtensionAndReduction

variable {α : Type u}

/-- Constraint (22) (`nooutgoing`, `main.tex:517`): neither `q_{k+1}` nor `q_{k+2}` has any
outgoing transitions. -/
def NoOutgoingSinks {k : ℕ} (B : ThreeSortNFA α (Fin (k + 2))) : Prop :=
  ∀ (s : α) (q : Fin (k + 2)), q ∉ B.step (accSink k) s ∧ q ∉ B.step (rejSink k) s

/-- The repaired `(k+2)_3NFA` extension `A'` of a `k_3NFA` `A` (`main.tex:448-466`), using
existential transition duplication into `accSink k` (`q_{k+1}`) and `rejSink k` (`q_{k+2}`). -/
def extendToKPlusTwo {k : ℕ} [NeZero k] (A : ThreeSortNFA α (Fin k)) :
    ThreeSortNFA α (Fin (k + 2)) where
  step q s :=
    {q' | ∃ i : Fin k, q = embedState i ∧
      ((∃ j : Fin k, q' = embedState j ∧ j ∈ A.step i s) ∨
       (q' = accSink k ∧ ∃ j ∈ A.accept, j ∈ A.step i s) ∨
       (q' = rejSink k ∧ ∃ j ∈ A.reject, j ∈ A.step i s))}
  start := {embedState 0}
  accept := {accSink k}
  reject := {rejSink k}

theorem extendToKPlusTwo_start {k : ℕ} [NeZero k] (A : ThreeSortNFA α (Fin k)) :
    (extendToKPlusTwo A).start = {embedState 0} := by rfl

theorem extendToKPlusTwo_accept {k : ℕ} [NeZero k] (A : ThreeSortNFA α (Fin k)) :
    (extendToKPlusTwo A).accept = {accSink k} := by rfl

theorem extendToKPlusTwo_reject {k : ℕ} [NeZero k] (A : ThreeSortNFA α (Fin k)) :
    (extendToKPlusTwo A).reject = {rejSink k} := by rfl

theorem extendToKPlusTwo_noOutgoing {k : ℕ} [NeZero k] (A : ThreeSortNFA α (Fin k)) :
    NoOutgoingSinks (extendToKPlusTwo A) := by
  intro s q
  constructor
  · rintro ⟨i, hi, _⟩
    exact embedState_ne_accSink i hi.symm
  · rintro ⟨i, hi, _⟩
    exact embedState_ne_rejSink i hi.symm

theorem mem_extendToKPlusTwo_step_embed {k : ℕ} [NeZero k] (A : ThreeSortNFA α (Fin k))
    (i j : Fin k) (s : α) :
    embedState j ∈ (extendToKPlusTwo A).step (embedState i) s ↔ j ∈ A.step i s := by
  constructor
  · rintro ⟨i', hi', h⟩
    have hi : i' = i := embedState_injective hi'.symm
    subst hi
    rcases h with ⟨j', hj', hstep⟩ | ⟨habs, _⟩ | ⟨habs, _⟩
    · have hj : j' = j := embedState_injective hj'.symm
      exact hj ▸ hstep
    · exact absurd habs (embedState_ne_accSink j)
    · exact absurd habs (embedState_ne_rejSink j)
  · intro hstep
    exact ⟨i, rfl, Or.inl ⟨j, rfl, hstep⟩⟩

theorem mem_extendToKPlusTwo_step_accSink {k : ℕ} [NeZero k] (A : ThreeSortNFA α (Fin k))
    (i : Fin k) (s : α) :
    accSink k ∈ (extendToKPlusTwo A).step (embedState i) s ↔
      ∃ j ∈ A.accept, j ∈ A.step i s := by
  constructor
  · rintro ⟨i', hi', h⟩
    have hi : i' = i := embedState_injective hi'.symm
    subst hi
    rcases h with ⟨j, hj, _⟩ | ⟨_, hex⟩ | ⟨habs, _⟩
    · exact absurd hj.symm (embedState_ne_accSink j)
    · exact hex
    · exact absurd habs (accSink_ne_rejSink k)
  · intro hex
    exact ⟨i, rfl, Or.inr (Or.inl ⟨rfl, hex⟩)⟩

theorem mem_extendToKPlusTwo_step_rejSink {k : ℕ} [NeZero k] (A : ThreeSortNFA α (Fin k))
    (i : Fin k) (s : α) :
    rejSink k ∈ (extendToKPlusTwo A).step (embedState i) s ↔
      ∃ j ∈ A.reject, j ∈ A.step i s := by
  constructor
  · rintro ⟨i', hi', h⟩
    have hi : i' = i := embedState_injective hi'.symm
    subst hi
    rcases h with ⟨j, hj, _⟩ | ⟨habs, _⟩ | ⟨_, hex⟩
    · exact absurd hj.symm (embedState_ne_rejSink j)
    · exact absurd habs.symm (accSink_ne_rejSink k)
    · exact hex
  · intro hex
    exact ⟨i, rfl, Or.inr (Or.inr ⟨rfl, hex⟩)⟩

/-- Under `NoOutgoingSinks`, no non-empty word can leave `accSink k` or `rejSink k`. -/
theorem not_mem_evalFrom_sink_of_ne_nil {k : ℕ} {B : ThreeSortNFA α (Fin (k + 2))}
    (hNoOut : NoOutgoingSinks B) {w : List α} (hw : w ≠ []) (q : Fin (k + 2)) :
    q ∉ B.toNFA.evalFrom {accSink k} w ∧ q ∉ B.toNFA.evalFrom {rejSink k} w := by
  cases w with
  | nil => exact absurd rfl hw
  | cons s x =>
    constructor
    · rw [pathReach_cons_iff]
      rintro ⟨l, hl, _⟩
      exact (hNoOut s l).1 hl
    · rw [pathReach_cons_iff]
      rintro ⟨l, hl, _⟩
      exact (hNoOut s l).2 hl

/-- Equations (19) and (21) (`main.tex:505, 512`): under `NoOutgoingSinks`, for any suffix
`s :: x` with `x ≠ []`, reachability of a sink (or any state `q₂`) from `embedState i` factors
strictly through intermediate states `embedState j` with `j ∈ K`. -/
theorem sinkReach_cons_iff {k : ℕ} {B : ThreeSortNFA α (Fin (k + 2))}
    (hNoOut : NoOutgoingSinks B) (i : Fin k) (q₂ : Fin (k + 2)) (s : α)
    {x : List α} (hx : x ≠ []) :
    q₂ ∈ B.toNFA.evalFrom {embedState i} (s :: x) ↔
      ∃ j : Fin k, embedState j ∈ B.step (embedState i) s ∧
        q₂ ∈ B.toNFA.evalFrom {embedState j} x := by
  rw [pathReach_cons_iff]
  constructor
  · rintro ⟨l, hl, hrest⟩
    rcases fin_k_add_two_cases l with ⟨j, rfl⟩ | rfl | rfl
    · exact ⟨j, hl, hrest⟩
    · exact absurd hrest (not_mem_evalFrom_sink_of_ne_nil hNoOut hx q₂).1
    · exact absurd hrest (not_mem_evalFrom_sink_of_ne_nil hNoOut hx q₂).2
  · rintro ⟨j, hj, hrest⟩
    exact ⟨embedState j, hj, hrest⟩

/-- Equations (16) and (17) (`main.tex:494-495`): under `NoOutgoingSinks`, for any split
`w = u ++ v` with non-empty suffix `v ≠ []`, reachability of any state `q₂` from `embedState i`
factors strictly through joining states `embedState j` with `j ∈ K`. -/
theorem sinkReach_append_iff {k : ℕ} {B : ThreeSortNFA α (Fin (k + 2))}
    (hNoOut : NoOutgoingSinks B) (i : Fin k) (q₂ : Fin (k + 2)) (u : List α)
    {v : List α} (hv : v ≠ []) :
    q₂ ∈ B.toNFA.evalFrom {embedState i} (u ++ v) ↔
      ∃ j : Fin k, embedState j ∈ B.toNFA.evalFrom {embedState i} u ∧
        q₂ ∈ B.toNFA.evalFrom {embedState j} v := by
  rw [pathReach_append_iff]
  constructor
  · rintro ⟨l, hl, hrest⟩
    rcases fin_k_add_two_cases l with ⟨j, rfl⟩ | rfl | rfl
    · exact ⟨j, hl, hrest⟩
    · exact absurd hrest (not_mem_evalFrom_sink_of_ne_nil hNoOut hv q₂).1
    · exact absurd hrest (not_mem_evalFrom_sink_of_ne_nil hNoOut hv q₂).2
  · rintro ⟨j, hj, hrest⟩
    exact ⟨embedState j, hj, hrest⟩

private theorem exists_append_singleton {w : List α} (hw : w ≠ []) :
    ∃ v : List α, ∃ s : α, w = v ++ [s] := by
  cases h : w.reverse with
  | nil => exact absurd (List.reverse_eq_nil_iff.mp h) hw
  | cons s rest =>
    refine ⟨rest.reverse, s, ?_⟩
    have := congrArg List.reverse h
    simpa using this

/-- Reachability between embedded core states in `extendToKPlusTwo A` agrees identically with
reachability in `A`. -/
theorem extendToKPlusTwo_evalFrom_embed {k : ℕ} [NeZero k] (A : ThreeSortNFA α (Fin k))
    (i j : Fin k) (w : List α) :
    embedState j ∈ (extendToKPlusTwo A).toNFA.evalFrom {embedState i} w ↔
      j ∈ A.toNFA.evalFrom {i} w := by
  induction w generalizing i with
  | nil =>
    simp [embedState_injective.eq_iff]
  | cons s x ih =>
    cases x with
    | nil =>
      rw [pathReach_singleton_iff, pathReach_singleton_iff, mem_extendToKPlusTwo_step_embed]
    | cons s' rest =>
      rw [sinkReach_cons_iff (extendToKPlusTwo_noOutgoing A) i (embedState j) s
          (List.cons_ne_nil s' rest), pathReach_cons_iff]
      constructor
      · rintro ⟨l, hl, hrest⟩
        exact ⟨l, (mem_extendToKPlusTwo_step_embed A i l s).mp hl, (ih l).mp hrest⟩
      · rintro ⟨l, hl, hrest⟩
        exact ⟨l, (mem_extendToKPlusTwo_step_embed A i l s).mpr hl, (ih l).mpr hrest⟩

/-- For any non-empty word `w`, `accSink k` is reachable in `extendToKPlusTwo A` iff some
accepting state of `A` is reachable. -/
theorem extendToKPlusTwo_evalFrom_accSink {k : ℕ} [NeZero k] (A : ThreeSortNFA α (Fin k))
    (i : Fin k) {w : List α} (hw : w ≠ []) :
    accSink k ∈ (extendToKPlusTwo A).toNFA.evalFrom {embedState i} w ↔
      ∃ j ∈ A.accept, j ∈ A.toNFA.evalFrom {i} w := by
  obtain ⟨v, s, rfl⟩ := exists_append_singleton hw
  rw [pathReach_append_singleton_iff]
  constructor
  · rintro ⟨q, hq, hstep⟩
    rcases fin_k_add_two_cases q with ⟨l, rfl⟩ | rfl | rfl
    · rcases (mem_extendToKPlusTwo_step_accSink A l s).mp hstep with ⟨j, hjAcc, hjStep⟩
      refine ⟨j, hjAcc, ?_⟩
      rw [pathReach_append_singleton_iff]
      exact ⟨l, (extendToKPlusTwo_evalFrom_embed A i l v).mp hq, hjStep⟩
    · exact absurd hstep (extendToKPlusTwo_noOutgoing A s (accSink k)).1
    · exact absurd hstep (extendToKPlusTwo_noOutgoing A s (accSink k)).2
  · rintro ⟨j, hjAcc, hreach⟩
    rw [pathReach_append_singleton_iff] at hreach
    rcases hreach with ⟨l, hl, hjStep⟩
    exact ⟨embedState l, (extendToKPlusTwo_evalFrom_embed A i l v).mpr hl,
      (mem_extendToKPlusTwo_step_accSink A l s).mpr ⟨j, hjAcc, hjStep⟩⟩

/-- For any non-empty word `w`, `rejSink k` is reachable in `extendToKPlusTwo A` iff some
rejecting state of `A` is reachable. -/
theorem extendToKPlusTwo_evalFrom_rejSink {k : ℕ} [NeZero k] (A : ThreeSortNFA α (Fin k))
    (i : Fin k) {w : List α} (hw : w ≠ []) :
    rejSink k ∈ (extendToKPlusTwo A).toNFA.evalFrom {embedState i} w ↔
      ∃ j ∈ A.reject, j ∈ A.toNFA.evalFrom {i} w := by
  obtain ⟨v, s, rfl⟩ := exists_append_singleton hw
  rw [pathReach_append_singleton_iff]
  constructor
  · rintro ⟨q, hq, hstep⟩
    rcases fin_k_add_two_cases q with ⟨l, rfl⟩ | rfl | rfl
    · rcases (mem_extendToKPlusTwo_step_rejSink A l s).mp hstep with ⟨j, hjRej, hjStep⟩
      refine ⟨j, hjRej, ?_⟩
      rw [pathReach_append_singleton_iff]
      exact ⟨l, (extendToKPlusTwo_evalFrom_embed A i l v).mp hq, hjStep⟩
    · exact absurd hstep (extendToKPlusTwo_noOutgoing A s (rejSink k)).1
    · exact absurd hstep (extendToKPlusTwo_noOutgoing A s (rejSink k)).2
  · rintro ⟨j, hjRej, hreach⟩
    rw [pathReach_append_singleton_iff] at hreach
    rcases hreach with ⟨l, hl, hjStep⟩
    exact ⟨embedState l, (extendToKPlusTwo_evalFrom_embed A i l v).mpr hl,
      (mem_extendToKPlusTwo_step_rejSink A l s).mpr ⟨j, hjRej, hjStep⟩⟩

/-- Exact preservation of the accepted language on all non-empty words. -/
theorem extendToKPlusTwo_acceptLanguage {k : ℕ} [NeZero k] (A : ThreeSortNFA α (Fin k))
    (hstart : A.HasSingleStart 0) {w : List α} (hw : w ≠ []) :
    w ∈ (extendToKPlusTwo A).acceptLanguage ↔ w ∈ A.acceptLanguage := by
  rw [ThreeSortNFA.hasSingleStart_iff] at hstart
  rw [ThreeSortNFA.mem_acceptLanguage_iff_evalFrom, ThreeSortNFA.mem_acceptLanguage_iff_evalFrom,
    hstart]
  simp only [extendToKPlusTwo, Set.mem_singleton_iff, exists_eq_left]
  exact extendToKPlusTwo_evalFrom_accSink A 0 hw

/-- Exact preservation of the rejected language on all non-empty words. -/
theorem extendToKPlusTwo_rejectLanguage {k : ℕ} [NeZero k] (A : ThreeSortNFA α (Fin k))
    (hstart : A.HasSingleStart 0) {w : List α} (hw : w ≠ []) :
    w ∈ (extendToKPlusTwo A).rejectLanguage ↔ w ∈ A.rejectLanguage := by
  rw [ThreeSortNFA.hasSingleStart_iff] at hstart
  rw [ThreeSortNFA.mem_rejectLanguage_iff_evalFrom, ThreeSortNFA.mem_rejectLanguage_iff_evalFrom,
    hstart]
  simp only [extendToKPlusTwo, Set.mem_singleton_iff, exists_eq_left]
  exact extendToKPlusTwo_evalFrom_rejSink A 0 hw

/-- Full specification of a valid `(k+2)_3NFA⋆` extension with possible-final predicates
`(a⋆, r⋆)` satisfying Constraints (12)–(15) and (22)–(31) (`main.tex:478-575`). -/
def IsValidExtended3NFA (k : ℕ) [NeZero k] (S : Sample α)
    (B : ThreeSortNFA α (Fin (k + 2))) (aStar rStar : Fin k → Prop) : Prop :=
  B.HasSingleStart (embedState 0) ∧
  B.accept = {accSink k} ∧
  B.reject = {rejSink k} ∧
  S.IsConsistent B ∧
  NoOutgoingSinks B ∧
  (∀ (s : α) (i : Fin k), accSink k ∈ B.step (embedState i) s →
    ∃ j : Fin k, embedState j ∈ B.step (embedState i) s) ∧
  (∀ (s : α) (i : Fin k), rejSink k ∈ B.step (embedState i) s →
    ∃ j : Fin k, embedState j ∈ B.step (embedState i) s) ∧
  (∀ i : Fin k, aStar i → ∀ w ∈ S.neg,
    embedState i ∉ B.toNFA.evalFrom {embedState 0} w) ∧
  (∀ i : Fin k, rStar i → ∀ w ∈ S.pos,
    embedState i ∉ B.toNFA.evalFrom {embedState 0} w) ∧
  (∀ i : Fin k, aStar i →
    ∃ v : List α, ∃ s : α, v ++ [s] ∈ S.pos ∧
      ∃ j : Fin k, embedState j ∈ B.toNFA.evalFrom {embedState 0} v ∧
        embedState i ∈ B.step (embedState j) s ∧
        accSink k ∈ B.step (embedState j) s) ∧
  (∀ i : Fin k, rStar i →
    ∃ v : List α, ∃ s : α, v ++ [s] ∈ S.neg ∧
      ∃ j : Fin k, embedState j ∈ B.toNFA.evalFrom {embedState 0} v ∧
        embedState i ∈ B.step (embedState j) s ∧
        rejSink k ∈ B.step (embedState j) s) ∧
  (∀ w ∈ S.pos, ∃ i : Fin k, embedState i ∈ B.toNFA.evalFrom {embedState 0} w ∧ aStar i) ∧
  (∀ w ∈ S.neg, ∃ i : Fin k, embedState i ∈ B.toNFA.evalFrom {embedState 0} w ∧ rStar i) ∧
  (∀ i : Fin k, ¬ (aStar i ∧ rStar i))

/-- **Forward Extension Theorem (`k_3NFA → (k+2)_3NFA⋆`, `main.tex:448-575`)**:
every sample-consistent `k_3NFA` on a sample with `λ ∉ S` extends to a valid `(k+2)_3NFA⋆`
satisfying all of Constraints (12)–(15) and (22)–(31). -/
theorem extendToKPlusTwo_isValidExtended {k : ℕ} [NeZero k] {S : Sample α}
    (hNoEmpty : S.NoEmptyWord) {A : ThreeSortNFA α (Fin k)}
    (hstart : A.HasSingleStart 0) (hcons : S.IsConsistent A) :
    IsValidExtended3NFA k S (extendToKPlusTwo A)
      (fun i ↦ i ∈ A.accept ∧ ∃ w ∈ S.pos, i ∈ A.toNFA.evalFrom {0} w)
      (fun i ↦ i ∈ A.reject ∧ ∃ w ∈ S.neg, i ∈ A.toNFA.evalFrom {0} w) := by
  rw [Sample.isConsistent_iff] at hcons
  rcases hcons with ⟨hdisj, hpos, hneg⟩
  rw [Sample.noEmptyWord_iff] at hNoEmpty
  have hstartEq : A.start = {0} := (ThreeSortNFA.hasSingleStart_iff A 0).mp hstart
  refine ⟨by rw [ThreeSortNFA.hasSingleStart_iff]; rfl, rfl, rfl, ?_,
    extendToKPlusTwo_noOutgoing A, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Sample.isConsistent_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [Set.disjoint_left]
      intro q h1 h2
      simp only [extendToKPlusTwo, Set.mem_singleton_iff] at h1 h2
      exact accSink_ne_rejSink k (h1.symm.trans h2)
    · intro w hw
      have hne : w ≠ [] := fun h ↦ hNoEmpty.1 (h ▸ hw)
      rw [extendToKPlusTwo_acceptLanguage A hstart hne,
        extendToKPlusTwo_rejectLanguage A hstart hne]
      exact hpos w hw
    · intro w hw
      have hne : w ≠ [] := fun h ↦ hNoEmpty.2 (h ▸ hw)
      rw [extendToKPlusTwo_acceptLanguage A hstart hne,
        extendToKPlusTwo_rejectLanguage A hstart hne]
      exact hneg w hw
  · intro s i hsink
    rcases (mem_extendToKPlusTwo_step_accSink A i s).mp hsink with ⟨j, _, hjStep⟩
    exact ⟨j, (mem_extendToKPlusTwo_step_embed A i j s).mpr hjStep⟩
  · intro s i hsink
    rcases (mem_extendToKPlusTwo_step_rejSink A i s).mp hsink with ⟨j, _, hjStep⟩
    exact ⟨j, (mem_extendToKPlusTwo_step_embed A i j s).mpr hjStep⟩
  · intro i ⟨hiAcc, _⟩ w hw hreach
    have hreachA := (extendToKPlusTwo_evalFrom_embed A 0 i w).mp hreach
    apply (hneg w hw).2
    rw [ThreeSortNFA.mem_acceptLanguage_iff_evalFrom, hstartEq]
    exact ⟨i, hiAcc, hreachA⟩
  · intro i ⟨hiRej, _⟩ w hw hreach
    have hreachA := (extendToKPlusTwo_evalFrom_embed A 0 i w).mp hreach
    apply (hpos w hw).2
    rw [ThreeSortNFA.mem_rejectLanguage_iff_evalFrom, hstartEq]
    exact ⟨i, hiRej, hreachA⟩
  · intro i ⟨hiAcc, w, hw, hreach⟩
    have hne : w ≠ [] := fun h ↦ hNoEmpty.1 (h ▸ hw)
    obtain ⟨v, s, rfl⟩ := exists_append_singleton hne
    rw [pathReach_append_singleton_iff] at hreach
    rcases hreach with ⟨j, hj, hstep⟩
    exact ⟨v, s, hw, j, (extendToKPlusTwo_evalFrom_embed A 0 j v).mpr hj,
      (mem_extendToKPlusTwo_step_embed A j i s).mpr hstep,
      (mem_extendToKPlusTwo_step_accSink A j s).mpr ⟨i, hiAcc, hstep⟩⟩
  · intro i ⟨hiRej, w, hw, hreach⟩
    have hne : w ≠ [] := fun h ↦ hNoEmpty.2 (h ▸ hw)
    obtain ⟨v, s, rfl⟩ := exists_append_singleton hne
    rw [pathReach_append_singleton_iff] at hreach
    rcases hreach with ⟨j, hj, hstep⟩
    exact ⟨v, s, hw, j, (extendToKPlusTwo_evalFrom_embed A 0 j v).mpr hj,
      (mem_extendToKPlusTwo_step_embed A j i s).mpr hstep,
      (mem_extendToKPlusTwo_step_rejSink A j s).mpr ⟨i, hiRej, hstep⟩⟩
  · intro w hw
    have hacc := (hpos w hw).1
    rw [ThreeSortNFA.mem_acceptLanguage_iff_evalFrom, hstartEq] at hacc
    rcases hacc with ⟨i, hiAcc, hreach⟩
    exact ⟨i, (extendToKPlusTwo_evalFrom_embed A 0 i w).mpr hreach, hiAcc, w, hw, hreach⟩
  · intro w hw
    have hrej := (hneg w hw).1
    rw [ThreeSortNFA.mem_rejectLanguage_iff_evalFrom, hstartEq] at hrej
    rcases hrej with ⟨i, hiRej, hreach⟩
    exact ⟨i, (extendToKPlusTwo_evalFrom_embed A 0 i w).mpr hreach, hiRej, w, hw, hreach⟩
  · intro i ⟨⟨hiAcc, _⟩, ⟨hiRej, _⟩⟩
    exact Set.disjoint_left.mp hdisj hiAcc hiRej

/-- Reduces a `(k+2)_3NFA⋆` `B` with possible-final predicates `(a⋆, r⋆)` back to a `k_3NFA` by
deleting `q_{k+1}`, `q_{k+2}`, and their incoming transitions (`main.tex:543-544`). -/
def reduceToK {k : ℕ} [NeZero k] (B : ThreeSortNFA α (Fin (k + 2)))
    (aStar rStar : Fin k → Prop) : ThreeSortNFA α (Fin k) where
  step i s := {j | embedState j ∈ B.step (embedState i) s}
  start := {0}
  accept := {i | aStar i}
  reject := {i | rStar i}

theorem reduceToK_hasSingleStart {k : ℕ} [NeZero k] (B : ThreeSortNFA α (Fin (k + 2)))
    (aStar rStar : Fin k → Prop) :
    (reduceToK B aStar rStar).HasSingleStart 0 := by
  rw [ThreeSortNFA.hasSingleStart_iff]
  rfl

/-- Under `NoOutgoingSinks`, reachability in `reduceToK B aStar rStar` agrees identically with
reachability between embedded core states in `B`. -/
theorem reduceToK_evalFrom_iff {k : ℕ} [NeZero k] {B : ThreeSortNFA α (Fin (k + 2))}
    (hNoOut : NoOutgoingSinks B) (aStar rStar : Fin k → Prop) (i j : Fin k) (w : List α) :
    j ∈ (reduceToK B aStar rStar).toNFA.evalFrom {i} w ↔
      embedState j ∈ B.toNFA.evalFrom {embedState i} w := by
  induction w generalizing i with
  | nil =>
    simp [embedState_injective.eq_iff]
  | cons s x ih =>
    cases x with
    | nil =>
      rw [pathReach_singleton_iff, pathReach_singleton_iff]
      rfl
    | cons s' rest =>
      rw [pathReach_cons_iff,
        sinkReach_cons_iff hNoOut i (embedState j) s (List.cons_ne_nil s' rest)]
      constructor
      · rintro ⟨l, hl, hrest⟩
        exact ⟨l, hl, (ih l).mp hrest⟩
      · rintro ⟨l, hl, hrest⟩
        exact ⟨l, hl, (ih l).mpr hrest⟩

/-- **Reverse Reduction Theorem (`(k+2)_3NFA⋆ → k_3NFA`, `main.tex:542-575`)**:
any `(k+2)_3NFA⋆` satisfying `NoOutgoingSinks` and Constraints (25)–(26) and (29)–(31) reduces
to a sample-consistent `k_3NFA` (confirming also the remark at `main.tex:551` that (25)–(26)
suffice for non-ambiguity of the reduced `k_3NFA`). -/
theorem reduceToK_isConsistent_of_constraints {k : ℕ} [NeZero k] {S : Sample α}
    {B : ThreeSortNFA α (Fin (k + 2))} {aStar rStar : Fin k → Prop}
    (hNoOut : NoOutgoingSinks B)
    (h25 : ∀ i : Fin k, aStar i → ∀ w ∈ S.neg,
      embedState i ∉ B.toNFA.evalFrom {embedState 0} w)
    (h26 : ∀ i : Fin k, rStar i → ∀ w ∈ S.pos,
      embedState i ∉ B.toNFA.evalFrom {embedState 0} w)
    (h29 : ∀ w ∈ S.pos, ∃ i : Fin k,
      embedState i ∈ B.toNFA.evalFrom {embedState 0} w ∧ aStar i)
    (h30 : ∀ w ∈ S.neg, ∃ i : Fin k,
      embedState i ∈ B.toNFA.evalFrom {embedState 0} w ∧ rStar i)
    (h31 : ∀ i : Fin k, ¬ (aStar i ∧ rStar i)) :
    S.IsConsistent (reduceToK B aStar rStar) := by
  rw [Sample.isConsistent_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [Set.disjoint_left]
    intro i ha hr
    exact h31 i ⟨ha, hr⟩
  · intro w hw
    constructor
    · rw [ThreeSortNFA.mem_acceptLanguage_iff_evalFrom]
      rcases h29 w hw with ⟨i, hreach, ha⟩
      exact ⟨i, ha, (reduceToK_evalFrom_iff hNoOut aStar rStar 0 i w).mpr hreach⟩
    · rw [ThreeSortNFA.mem_rejectLanguage_iff_evalFrom]
      rintro ⟨i, hr, hreach⟩
      exact h26 i hr w hw ((reduceToK_evalFrom_iff hNoOut aStar rStar 0 i w).mp hreach)
  · intro w hw
    constructor
    · rw [ThreeSortNFA.mem_rejectLanguage_iff_evalFrom]
      rcases h30 w hw with ⟨i, hreach, hr⟩
      exact ⟨i, hr, (reduceToK_evalFrom_iff hNoOut aStar rStar 0 i w).mpr hreach⟩
    · rw [ThreeSortNFA.mem_acceptLanguage_iff_evalFrom]
      rintro ⟨i, ha, hreach⟩
      exact h25 i ha w hw ((reduceToK_evalFrom_iff hNoOut aStar rStar 0 i w).mp hreach)

/-- Every valid `(k+2)_3NFA⋆` reduces to a sample-consistent `k_3NFA`. -/
theorem reduceToK_isConsistent {k : ℕ} [NeZero k] {S : Sample α}
    {B : ThreeSortNFA α (Fin (k + 2))} {aStar rStar : Fin k → Prop}
    (hvalid : IsValidExtended3NFA k S B aStar rStar) :
    S.IsConsistent (reduceToK B aStar rStar) := by
  rcases hvalid with ⟨_, _, _, _, hNoOut, _, _, h25, h26, _, _, h29, h30, h31⟩
  exact reduceToK_isConsistent_of_constraints hNoOut h25 h26 h29 h30 h31

/-- **Main Bidirectional Equivalence (`main.tex:445-575`)**: for any sample `S` with `λ ∉ S` and
`k ≥ 1`, a sample-consistent `k_3NFA` exists iff a valid `(k+2)_3NFA⋆` extension exists. -/
theorem exists_consistent_k_iff_exists_validExtended (k : ℕ) [NeZero k] (S : Sample α)
    (hNoEmpty : S.NoEmptyWord) :
    (∃ A : ThreeSortNFA α (Fin k), A.HasSingleStart 0 ∧ S.IsConsistent A) ↔
      ∃ B : ThreeSortNFA α (Fin (k + 2)), ∃ aStar rStar : Fin k → Prop,
        IsValidExtended3NFA k S B aStar rStar := by
  constructor
  · rintro ⟨A, hstart, hcons⟩
    exact ⟨extendToKPlusTwo A, _, _, extendToKPlusTwo_isValidExtended hNoEmpty hstart hcons⟩
  · rintro ⟨B, aStar, rStar, hvalid⟩
    exact ⟨reduceToK B aStar rStar, reduceToK_hasSingleStart B aStar rStar,
      reduceToK_isConsistent hvalid⟩

end ExtensionAndReduction

/-! ### Explicit `O(σ (k+2)²)` CNF Model for `(k+2)_3NFA⋆` (`main.tex:469-575`) -/

section ExtendedCNFModel

variable {α : Type u}

/-- Propositional variable type for the `(k+2)_3NFA⋆` SAT model (`main.tex:473-575`).
Suffix reachability variables `posSuf v i` (`ρ_{v, q_i, q_{k+1}}`) and `negSuf v i`
(`ρ_{v, q_i, q_{k+2}}`) are indexed by a single state `i ∈ K`, reducing suffix-building
complexity from `O(σ k³)` to `O(σ k²)`. -/
inductive ExtVar (α : Type u) (k : ℕ) where
  /-- Core transition variable `δ_{s, q_i, q_j}` for `i, j ∈ K`. -/
  | trans (s : α) (i j : Fin k)
  /-- Incoming transition `δ_{s, q_i, q_{k+1}}` to the unique accepting sink. -/
  | transAcc (s : α) (i : Fin k)
  /-- Incoming transition `δ_{s, q_i, q_{k+2}}` to the unique rejecting sink. -/
  | transRej (s : α) (i : Fin k)
  /-- Prefix path variable `ρ_{u, q_1, q_i}` for `u ∈ Pref(S) \ {λ}`, `i ∈ K`. -/
  | pref (u : List α) (i : Fin k)
  /-- Prefix Tseitin auxiliary variable. -/
  | prefStep (u : List α) (j i : Fin k)
  /-- Accepting suffix path variable `ρ_{v, q_i, q_{k+1}}` (`main.tex:502-505`). -/
  | posSuf (v : List α) (i : Fin k)
  /-- Accepting suffix Tseitin auxiliary variable for `δ_{s, q_i, q_j} ∧ ρ_{x, q_j, q_{k+1}}`. -/
  | posSufStep (v : List α) (i j : Fin k)
  /-- Rejecting suffix path variable `ρ_{v, q_i, q_{k+2}}` (`main.tex:509-512`). -/
  | negSuf (v : List α) (i : Fin k)
  /-- Rejecting suffix Tseitin auxiliary variable for `δ_{s, q_i, q_j} ∧ ρ_{x, q_j, q_{k+2}}`. -/
  | negSufStep (v : List α) (i j : Fin k)
  /-- Possible accepting final state variable `a⋆_i` (`main.tex:543`). -/
  | aStar (i : Fin k)
  /-- Possible rejecting final state variable `r⋆_i` (`main.tex:543`). -/
  | rStar (i : Fin k)
  /-- Tseitin auxiliary variable for `posword` / `negword` (Constraints (29)–(30)). -/
  | wordFinal (w : List α) (i : Fin k)
  /-- Tseitin auxiliary variable for `fsposword` / `fsnedword` (Constraints (27)–(28)). -/
  | fsWitness (isPos : Bool) (i : Fin k) (w : List α) (j : Fin k)

/-- Quadratic suffix-building clauses (Equations (18)–(19) or (20)–(21), `main.tex:502-512`)
for a fixed target sink (`q_{k+1}` or `q_{k+2}`), using only `O(k²)` clauses per suffix `v`. -/
def sinkSuffixStepCNF {V : Type*} (k : ℕ)
    (transVar : α → Fin k → Fin k → V) (sinkTransVar : α → Fin k → V)
    (sufVar : List α → Fin k → V) (stepVar : List α → Fin k → Fin k → V)
    (v : List α) : CNF V :=
  match v with
  | [] => []
  | [s] =>
      (List.finRange k).flatMap fun i ↦ cnfIff (sinkTransVar s i) (sufVar [s] i)
  | s :: x@(_ :: _) =>
      (List.finRange k).flatMap fun i ↦
        cnfDisjPairsIff (sufVar (s :: x) i)
          ((List.finRange k).map fun j ↦ (stepVar (s :: x) i j, transVar s i j, sufVar x j))

theorem length_sinkSuffixStepCNF_le {V : Type*} (k : ℕ) [NeZero k]
    (transVar : α → Fin k → Fin k → V) (sinkTransVar : α → Fin k → V)
    (sufVar : List α → Fin k → V) (stepVar : List α → Fin k → Fin k → V)
    (v : List α) :
    (sinkSuffixStepCNF k transVar sinkTransVar sufVar stepVar v).length ≤ (4 * k + 1) * k := by
  unfold sinkSuffixStepCNF
  cases v with
  | nil => simp
  | cons s rest =>
    cases rest with
    | nil =>
      simp only [List.length_flatMap, length_cnfIff, List.map_const', List.sum_replicate,
        List.length_finRange, smul_eq_mul]
      have hk : 1 ≤ k := Nat.pos_of_ne_zero (NeZero.ne k)
      nlinarith
    | cons _ _ =>
      simp only [List.length_flatMap, length_cnfDisjPairsIff, List.length_map,
        List.length_finRange, List.map_const', List.sum_replicate, smul_eq_mul]
      ring_nf
      exact le_rfl

/-- The `Fin (k + 2)` `3NFA` reconstructed from an assignment to `ExtVar α k` (with built-in
`NoOutgoingSinks`). -/
def extAutomatonOfAssign {k : ℕ} [NeZero k] (σ : ExtVar α k → Bool) :
    ThreeSortNFA α (Fin (k + 2)) where
  step q s :=
    {q' | ∃ i : Fin k, q = embedState i ∧
      ((∃ j : Fin k, q' = embedState j ∧ σ (.trans s i j) = true) ∨
       (q' = accSink k ∧ σ (.transAcc s i) = true) ∨
       (q' = rejSink k ∧ σ (.transRej s i) = true))}
  start := {embedState 0}
  accept := {accSink k}
  reject := {rejSink k}

private theorem extAutomatonOfAssign_noOutgoing {k : ℕ} [NeZero k] (σ : ExtVar α k → Bool) :
    NoOutgoingSinks (extAutomatonOfAssign σ) := by
  intro s q
  constructor
  · rintro ⟨i, hi, _⟩
    exact embedState_ne_accSink i hi.symm
  · rintro ⟨i, hi, _⟩
    exact embedState_ne_rejSink i hi.symm

private theorem mem_extAutomaton_step_embed {k : ℕ} [NeZero k] (σ : ExtVar α k → Bool)
    (i j : Fin k) (s : α) :
    embedState j ∈ (extAutomatonOfAssign σ).step (embedState i) s ↔ σ (.trans s i j) = true := by
  constructor
  · rintro ⟨i', hi', h⟩
    have hi : i' = i := embedState_injective hi'.symm
    subst hi
    rcases h with ⟨j', hj', htr⟩ | ⟨habs, _⟩ | ⟨habs, _⟩
    · exact (embedState_injective hj'.symm) ▸ htr
    · exact absurd habs (embedState_ne_accSink j)
    · exact absurd habs (embedState_ne_rejSink j)
  · intro htr
    exact ⟨i, rfl, Or.inl ⟨j, rfl, htr⟩⟩

private theorem mem_extAutomaton_step_accSink {k : ℕ} [NeZero k] (σ : ExtVar α k → Bool)
    (i : Fin k) (s : α) :
    accSink k ∈ (extAutomatonOfAssign σ).step (embedState i) s ↔ σ (.transAcc s i) = true := by
  constructor
  · rintro ⟨i', hi', h⟩
    have hi : i' = i := embedState_injective hi'.symm
    subst hi
    rcases h with ⟨j, hj, _⟩ | ⟨_, htr⟩ | ⟨habs, _⟩
    · exact absurd hj.symm (embedState_ne_accSink j)
    · exact htr
    · exact absurd habs (accSink_ne_rejSink k)
  · intro htr
    exact ⟨i, rfl, Or.inr (Or.inl ⟨rfl, htr⟩)⟩

private theorem mem_extAutomaton_step_rejSink {k : ℕ} [NeZero k] (σ : ExtVar α k → Bool)
    (i : Fin k) (s : α) :
    rejSink k ∈ (extAutomatonOfAssign σ).step (embedState i) s ↔ σ (.transRej s i) = true := by
  constructor
  · rintro ⟨i', hi', h⟩
    have hi : i' = i := embedState_injective hi'.symm
    subst hi
    rcases h with ⟨j, hj, _⟩ | ⟨habs, _⟩ | ⟨_, htr⟩
    · exact absurd hj.symm (embedState_ne_rejSink j)
    · exact absurd habs.symm (accSink_ne_rejSink k)
    · exact htr
  · intro htr
    exact ⟨i, rfl, Or.inr (Or.inr ⟨rfl, htr⟩)⟩

/-- Helper encoding Constraints (27)–(28) (`fsposword` / `fsnedword`, `main.tex:556-557`) for
one possible final state `i ∈ K`:
`f_i → ⋁_{v ++ [s] ∈ W} ⋁_{j ∈ K} (ρ_{v, 0, j} ∧ δ_{s, j, i} ∧ δ_{s, j, sink})`,
handling length-1 words `w = [s]` (`v = []`) via `j = 0` per the repaired Equation (7). -/
def fsCoverCNF (k : ℕ) [NeZero k] (isPos : Bool) (W : List (List α)) (i : Fin k) :
    CNF (ExtVar α k) :=
  let fVar : ExtVar α k := if isPos then .aStar i else .rStar i
  let sinkVar : α → Fin k → ExtVar α k := if isPos then ExtVar.transAcc else ExtVar.transRej
  let triples : List (ExtVar α k × ExtVar α k × ExtVar α k × ExtVar α k) :=
    W.flatMap fun w ↦
      match w.reverse with
      | [] => []
      | [s] =>
          [(.fsWitness isPos i w 0, .trans s 0 i, .trans s 0 i, sinkVar s 0)]
      | s :: vRev =>
          (List.finRange k).map fun j ↦
            (.fsWitness isPos i w j, .pref vRev.reverse j, .trans s j i, sinkVar s j)
  cnfImpSomeAnd3 fVar triples

theorem length_fsCoverCNF_le (k : ℕ) [NeZero k] (isPos : Bool) (W : List (List α)) (i : Fin k) :
    (fsCoverCNF k isPos W i).length ≤ 4 * (W.length * k) + 1 := by
  unfold fsCoverCNF
  rw [length_cnfImpSomeAnd3]
  have hlen :
      (W.flatMap fun w ↦
        match w.reverse with
        | [] => ([] : List (ExtVar α k × ExtVar α k × ExtVar α k × ExtVar α k))
        | [s] => [(ExtVar.fsWitness isPos i w 0, ExtVar.trans s 0 i, ExtVar.trans s 0 i,
            (if isPos then ExtVar.transAcc else ExtVar.transRej) s 0)]
        | s :: vRev =>
            (List.finRange k).map fun j ↦
              (ExtVar.fsWitness isPos i w j, ExtVar.pref vRev.reverse j, ExtVar.trans s j i,
                (if isPos then ExtVar.transAcc else ExtVar.transRej) s j)).length
      ≤ W.length * k := by
    rw [List.length_flatMap]
    calc
      (W.map _).sum ≤ (W.map (fun _ ↦ k)).sum := by
        refine List.sum_le_sum fun w _ ↦ ?_
        cases w.reverse with
        | nil => simp
        | cons s rest =>
          cases rest with
          | nil =>
            simp only [List.length_singleton]
            exact Nat.pos_of_ne_zero (NeZero.ne k)
          | cons _ _ =>
            simp [List.length_finRange]
      _ = W.length * k := by
        simp [List.map_const', List.sum_replicate]
  omega

/-- Explicit `Cslib.Logic.PL.CNF` encoding of the `(k+2)_3NFA⋆` model (Constraints (12)–(15) and
(18)–(31), `main.tex:478-575`). -/
noncomputable def extendedModelCNF [Fintype α] [DecidableEq α] (k : ℕ) [NeZero k] (S : Sample α) :
    CNF (ExtVar α k) :=
  -- (12)–(15): sink acceptance / non-acceptance of S⁺ and S⁻
  (S.pos.toList.flatMap fun w ↦ [[(.posSuf w 0, true)], [(.negSuf w 0, false)]]) ++
  (S.neg.toList.flatMap fun w ↦ [[(.negSuf w 0, true)], [(.posSuf w 0, false)]]) ++
  -- (8)–(9): prefix paths ρ_{u, 0, i} for u ∈ Pref*(S)
  ((Sample.nonemptyPrefixes S.words).toList.flatMap
    (prefixStepCNF k ExtVar.trans ExtVar.pref ExtVar.prefStep)) ++
  -- (18)–(21): quadratic O(σ k²) suffix paths ρ_{v, i, q_{k+1}} and ρ_{v, i, q_{k+2}}
  ((Sample.nonemptySuffixes S.words).toList.flatMap
    (sinkSuffixStepCNF k ExtVar.trans ExtVar.transAcc ExtVar.posSuf ExtVar.posSufStep)) ++
  ((Sample.nonemptySuffixes S.words).toList.flatMap
    (sinkSuffixStepCNF k ExtVar.trans ExtVar.transRej ExtVar.negSuf ExtVar.negSufStep)) ++
  -- (23)–(24): transition duplication into core states
  ((Finset.univ : Finset α).toList.flatMap fun s ↦
    (List.finRange k).flatMap fun i ↦
      [(.transAcc s i, false) :: (List.finRange k).map (fun j ↦ (.trans s i j, true)),
       (.transRej s i, false) :: (List.finRange k).map (fun j ↦ (.trans s i j, true))]) ++
  -- (25)–(26) & (29)–(31): core reduction constraints on (a⋆, r⋆)
  coreModelCNF k S ExtVar.aStar ExtVar.rStar ExtVar.pref ExtVar.wordFinal ++
  -- (27)–(28): every possible final state validates at least one sample word
  ((List.finRange k).flatMap fun i ↦ fsCoverCNF k true S.pos.toList i) ++
  ((List.finRange k).flatMap fun i ↦ fsCoverCNF k false S.neg.toList i)

/-- **Quadratic Complexity Reduction Theorem (`O(σ k³) → O(σ (k+2)²)`, `main.tex:442, 469`)**:
the entire `(k+2)_3NFA⋆` SAT model (including prefix paths, suffix paths, duplication, and
reduction Constraints (12)–(31)) has `O((|Σ| + σ) k²)` clauses — strictly quadratic in `k`,
eliminating the `O(σ k³)` suffix blowup of `S_k`. -/
theorem extendedModelCNF_length_le [Fintype α] [DecidableEq α] (k : ℕ) [NeZero k] (S : Sample α) :
    (extendedModelCNF k S).length ≤
      3 * k + (4 * k + 3) * (S.pos.card + S.neg.card) +
        4 * (S.pos.card + S.neg.card) * k ^ 2 +
        2 * Fintype.card α * k +
        3 * (4 * k + 1) * k * S.totalLength := by
  unfold extendedModelCNF
  simp only [List.length_append]
  have h12 :
      (S.pos.toList.flatMap fun w ↦
        [[(ExtVar.posSuf w (0 : Fin k), true)], [(ExtVar.negSuf w (0 : Fin k), false)]]).length
        = 2 * S.pos.card := by
    simp [List.length_flatMap, List.map_const', List.sum_replicate, Finset.length_toList,
      Nat.mul_comm]
  have h14 :
      (S.neg.toList.flatMap fun w ↦
        [[(ExtVar.negSuf w (0 : Fin k), true)], [(ExtVar.posSuf w (0 : Fin k), false)]]).length
        = 2 * S.neg.card := by
    simp [List.length_flatMap, List.map_const', List.sum_replicate, Finset.length_toList,
      Nat.mul_comm]
  have hpref :
      ((Sample.nonemptyPrefixes S.words).toList.flatMap
        (prefixStepCNF k ExtVar.trans ExtVar.pref ExtVar.prefStep)).length
        ≤ (4 * k + 1) * k * S.totalLength := by
    rw [List.length_flatMap]
    calc
      ((Sample.nonemptyPrefixes S.words).toList.map _).sum
          ≤ ((Sample.nonemptyPrefixes S.words).toList.map (fun _ ↦ (4 * k + 1) * k)).sum :=
        List.sum_le_sum fun u _ ↦
          length_prefixStepCNF_le k ExtVar.trans ExtVar.pref ExtVar.prefStep u
      _ = (Sample.nonemptyPrefixes S.words).card * ((4 * k + 1) * k) := by
        simp [List.map_const', List.sum_replicate, Finset.length_toList]
      _ ≤ S.totalLength * ((4 * k + 1) * k) := by
        rw [Sample.totalLength_eq]
        exact Nat.mul_le_mul_right _ (Sample.card_nonemptyPrefixes_le S.words)
      _ = (4 * k + 1) * k * S.totalLength := Nat.mul_comm _ _
  have hpsuf :
      ((Sample.nonemptySuffixes S.words).toList.flatMap
        (sinkSuffixStepCNF k ExtVar.trans ExtVar.transAcc ExtVar.posSuf ExtVar.posSufStep)).length
        ≤ (4 * k + 1) * k * S.totalLength := by
    rw [List.length_flatMap]
    calc
      ((Sample.nonemptySuffixes S.words).toList.map _).sum
          ≤ ((Sample.nonemptySuffixes S.words).toList.map (fun _ ↦ (4 * k + 1) * k)).sum :=
        List.sum_le_sum fun v _ ↦
          length_sinkSuffixStepCNF_le k ExtVar.trans ExtVar.transAcc ExtVar.posSuf
            ExtVar.posSufStep v
      _ = (Sample.nonemptySuffixes S.words).card * ((4 * k + 1) * k) := by
        simp [List.map_const', List.sum_replicate, Finset.length_toList]
      _ ≤ S.totalLength * ((4 * k + 1) * k) := by
        rw [Sample.totalLength_eq]
        exact Nat.mul_le_mul_right _ (Sample.card_nonemptySuffixes_le S.words)
      _ = (4 * k + 1) * k * S.totalLength := Nat.mul_comm _ _
  have hnsuf :
      ((Sample.nonemptySuffixes S.words).toList.flatMap
        (sinkSuffixStepCNF k ExtVar.trans ExtVar.transRej ExtVar.negSuf ExtVar.negSufStep)).length
        ≤ (4 * k + 1) * k * S.totalLength := by
    rw [List.length_flatMap]
    calc
      ((Sample.nonemptySuffixes S.words).toList.map _).sum
          ≤ ((Sample.nonemptySuffixes S.words).toList.map (fun _ ↦ (4 * k + 1) * k)).sum :=
        List.sum_le_sum fun v _ ↦
          length_sinkSuffixStepCNF_le k ExtVar.trans ExtVar.transRej ExtVar.negSuf
            ExtVar.negSufStep v
      _ = (Sample.nonemptySuffixes S.words).card * ((4 * k + 1) * k) := by
        simp [List.map_const', List.sum_replicate, Finset.length_toList]
      _ ≤ S.totalLength * ((4 * k + 1) * k) := by
        rw [Sample.totalLength_eq]
        exact Nat.mul_le_mul_right _ (Sample.card_nonemptySuffixes_le S.words)
      _ = (4 * k + 1) * k * S.totalLength := Nat.mul_comm _ _
  have hdup :
      ((Finset.univ : Finset α).toList.flatMap fun s ↦
        (List.finRange k).flatMap fun i ↦
          [(ExtVar.transAcc s i, false) ::
              (List.finRange k).map (fun j ↦ (ExtVar.trans s i j, true)),
           (ExtVar.transRej s i, false) ::
              (List.finRange k).map (fun j ↦ (ExtVar.trans s i j, true))]).length
        = 2 * Fintype.card α * k := by
    simp only [List.length_flatMap, List.length_cons, List.length_nil, List.map_const',
      List.sum_replicate, List.length_finRange, Finset.length_toList, Finset.card_univ,
      smul_eq_mul]
    ring
  have hcore := length_coreModelCNF k S ExtVar.aStar ExtVar.rStar ExtVar.pref ExtVar.wordFinal
  have hfsPos :
      ((List.finRange k).flatMap fun i ↦ fsCoverCNF k true S.pos.toList i).length
        ≤ k * (4 * (S.pos.card * k) + 1) := by
    rw [List.length_flatMap]
    calc
      ((List.finRange k).map (fun i ↦ (fsCoverCNF k true S.pos.toList i).length)).sum
          ≤ ((List.finRange k).map (fun _ ↦ 4 * (S.pos.toList.length * k) + 1)).sum :=
        List.sum_le_sum fun i _ ↦ length_fsCoverCNF_le k true S.pos.toList i
      _ = k * (4 * (S.pos.card * k) + 1) := by
        simp [List.map_const', List.sum_replicate, List.length_finRange, Finset.length_toList]
  have hfsNeg :
      ((List.finRange k).flatMap fun i ↦ fsCoverCNF k false S.neg.toList i).length
        ≤ k * (4 * (S.neg.card * k) + 1) := by
    rw [List.length_flatMap]
    calc
      ((List.finRange k).map (fun i ↦ (fsCoverCNF k false S.neg.toList i).length)).sum
          ≤ ((List.finRange k).map (fun _ ↦ 4 * (S.neg.toList.length * k) + 1)).sum :=
        List.sum_le_sum fun i _ ↦ length_fsCoverCNF_le k false S.neg.toList i
      _ = k * (4 * (S.neg.card * k) + 1) := by
        simp [List.map_const', List.sum_replicate, List.length_finRange, Finset.length_toList]
  have hrhs :
      2 * S.pos.card + 2 * S.neg.card + (4 * k + 1) * k * S.totalLength +
          (4 * k + 1) * k * S.totalLength + (4 * k + 1) * k * S.totalLength +
          2 * Fintype.card α * k + (k + (4 * k + 1) * (S.pos.card + S.neg.card)) +
          k * (4 * (S.pos.card * k) + 1) + k * (4 * (S.neg.card * k) + 1) =
        3 * k + (4 * k + 3) * (S.pos.card + S.neg.card) +
          4 * (S.pos.card + S.neg.card) * k ^ 2 +
          2 * Fintype.card α * k +
          3 * (4 * k + 1) * k * S.totalLength := by
    ring
  rw [← hrhs]
  omega

private theorem eval_sinkSuffixStepCNF_complete {V : Type*} {k : ℕ}
    {transVar : α → Fin k → Fin k → V} {sinkTransVar : α → Fin k → V}
    {sufVar : List α → Fin k → V} {stepVar : List α → Fin k → Fin k → V}
    {σ : V → Bool} {B : ThreeSortNFA α (Fin (k + 2))} (hNoOut : NoOutgoingSinks B)
    (sink : Fin (k + 2))
    (hδ : ∀ s i j, σ (transVar s i j) = true ↔ embedState j ∈ B.step (embedState i) s)
    (hδs : ∀ s i, σ (sinkTransVar s i) = true ↔ sink ∈ B.step (embedState i) s)
    (hρ : ∀ v i, σ (sufVar v i) = true ↔ sink ∈ B.toNFA.evalFrom {embedState i} v)
    (haux : ∀ s x i j, x ≠ [] →
      σ (stepVar (s :: x) i j) = (σ (transVar s i j) && σ (sufVar x j)))
    (v : List α) :
    (sinkSuffixStepCNF k transVar sinkTransVar sufVar stepVar v).eval σ = true := by
  cases v with
  | nil => exact CNF.eval_nil σ
  | cons s rest =>
    cases rest with
    | nil =>
      simp only [sinkSuffixStepCNF, CNF.eval_flatMap_eq_true_iff, eval_cnfIff]
      intro i _
      rw [Bool.eq_iff_iff, hδs, hρ, pathReach_singleton_iff]
    | cons s' rest' =>
      simp only [sinkSuffixStepCNF, CNF.eval_flatMap_eq_true_iff, eval_cnfDisjPairsIff]
      intro i _
      constructor
      · intro t ht
        rcases List.mem_map.mp ht with ⟨j, _, rfl⟩
        exact haux s (s' :: rest') i j (List.cons_ne_nil s' rest')
      · rw [hρ, sinkReach_cons_iff hNoOut i sink s (List.cons_ne_nil s' rest')]
        constructor
        · rintro ⟨j, hj, hrest⟩
          exact ⟨(stepVar (s :: s' :: rest') i j, transVar s i j, sufVar (s' :: rest') j),
            List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩,
            (hδ s i j).mpr hj, (hρ _ j).mpr hrest⟩
        · rintro ⟨t, ht, hj, hrest⟩
          rcases List.mem_map.mp ht with ⟨j, _, rfl⟩
          exact ⟨j, (hδ s i j).mp hj, (hρ _ j).mp hrest⟩

/-- **Soundness and completeness (equisatisfiability) of `extendedModelCNF` (`main.tex:445-575`)**:
for any finite alphabet `α`, sample `S` with `λ ∉ S`, and `k ≥ 1`, `extendedModelCNF k S` is
satisfiable iff `S` admits a sample-consistent `k`-state `3NFA` with unique initial state `q₁`. -/
theorem extendedModelCNF_satisfiable_iff [Fintype α] [DecidableEq α] (k : ℕ) [NeZero k]
    (S : Sample α) (hNoEmpty : S.NoEmptyWord) :
    (extendedModelCNF k S).Satisfiable ↔
      ∃ A : ThreeSortNFA α (Fin k), A.HasSingleStart 0 ∧ S.IsConsistent A := by
  classical
  constructor
  · rintro ⟨σ, hsat⟩
    unfold extendedModelCNF at hsat
    simp only [CNF.eval_append, Bool.and_eq_true, CNF.eval_flatMap_eq_true_iff] at hsat
    rcases hsat with ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, hpsteps⟩, _⟩, _⟩, _⟩, hcore⟩, _⟩, _⟩
    let a : Fin k → Bool := fun i ↦ σ (.aStar i)
    let r : Fin k → Bool := fun i ↦ σ (.rStar i)
    let δ : α → Fin k → Fin k → Bool := fun s i j ↦ σ (.trans s i j)
    refine ⟨automatonOfBoolVars a r δ, automatonOfBoolVars_hasSingleStart a r δ, ?_⟩
    have hreach := eval_prefixStepCNF_sound
      (fun u hu ↦ hpsteps u (Finset.mem_toList.mpr hu)) a r
    rw [← coreConstraints_iff_isConsistent S a r δ (fun w i ↦ σ (.pref w i))]
    · exact eval_coreModelCNF_sound hcore
    · intro w hw i
      have hwPref : w ∈ Sample.nonemptyPrefixes S.words :=
        Sample.mem_nonemptyPrefixes_iff.mpr
          ⟨Sample.ne_nil_of_mem_words hNoEmpty hw, w, hw, List.prefix_refl w⟩
      exact hreach w hwPref i
  · rintro ⟨A, hstart, hcons⟩
    have hvalid := extendToKPlusTwo_isValidExtended hNoEmpty hstart hcons
    let B := extendToKPlusTwo A
    let aStarP : Fin k → Prop := fun i ↦ i ∈ A.accept ∧ ∃ w ∈ S.pos, i ∈ A.toNFA.evalFrom {0} w
    let rStarP : Fin k → Prop := fun i ↦ i ∈ A.reject ∧ ∃ w ∈ S.neg, i ∈ A.toNFA.evalFrom {0} w
    let aStarB : Fin k → Bool := fun i ↦ decide (aStarP i)
    let rStarB : Fin k → Bool := fun i ↦ decide (rStarP i)
    let δ : α → Fin k → Fin k → Bool := fun s i j ↦ decide (j ∈ A.step i s)
    let δAcc : α → Fin k → Bool := fun s i ↦ decide (accSink k ∈ B.step (embedState i) s)
    let δRej : α → Fin k → Bool := fun s i ↦ decide (rejSink k ∈ B.step (embedState i) s)
    let ρPref : List α → Fin k → Bool := fun u i ↦ decide (i ∈ A.toNFA.evalFrom {0} u)
    let ρPosSuf : List α → Fin k → Bool :=
      fun v i ↦ decide (accSink k ∈ B.toNFA.evalFrom {embedState i} v)
    let ρNegSuf : List α → Fin k → Bool :=
      fun v i ↦ decide (rejSink k ∈ B.toNFA.evalFrom {embedState i} v)
    let σ : ExtVar α k → Bool
      | .trans s i j => δ s i j
      | .transAcc s i => δAcc s i
      | .transRej s i => δRej s i
      | .pref u i => ρPref u i
      | .prefStep u j i =>
          match u.reverse with
          | s :: xRev@(_ :: _) => ρPref xRev.reverse j && δ s j i
          | _ => false
      | .posSuf v i => ρPosSuf v i
      | .posSufStep v i j =>
          match v with
          | s :: x@(_ :: _) => δ s i j && ρPosSuf x j
          | _ => false
      | .negSuf v i => ρNegSuf v i
      | .negSufStep v i j =>
          match v with
          | s :: x@(_ :: _) => δ s i j && ρNegSuf x j
          | _ => false
      | .aStar i => aStarB i
      | .rStar i => rStarB i
      | .wordFinal w i => if w ∈ S.pos then ρPref w i && aStarB i else ρPref w i && rStarB i
      | .fsWitness isPos i w j =>
          match w.reverse with
          | [] => false
          | [s] =>
              let sv := if isPos then δAcc s 0 else δRej s 0
              δ s 0 i && δ s 0 i && sv
          | s :: vRev =>
              let sv := if isPos then δAcc s j else δRej s j
              ρPref vRev.reverse j && δ s j i && sv
    have hdisjSample : Disjoint S.pos S.neg := Sample.disjoint_of_isConsistent hcons
    have hNoOut : NoOutgoingSinks B := extendToKPlusTwo_noOutgoing A
    rcases hvalid with ⟨_, _, _, hBcons, _, hdup1, hdup2, h25, h26, h27, h28, h29, h30, h31⟩
    have hcoreProp : CoreConstraints S aStarB rStarB ρPref := by
      have hredCons : S.IsConsistent (reduceToK B aStarP rStarP) :=
        reduceToK_isConsistent_of_constraints hNoOut h25 h26 h29 h30 h31
      have hredEq : automatonOfBoolVars aStarB rStarB δ = reduceToK B aStarP rStarP := by
        ext q s
        · simp [reduceToK, δ, B, mem_extendToKPlusTwo_step_embed]
        · simp [reduceToK]
        · simp [reduceToK, aStarB]
        · simp [reduceToK, rStarB]
      rw [coreConstraints_iff_isConsistent S aStarB rStarB δ ρPref]
      · simpa [hredEq] using hredCons
      · intro w _ i
        have hstepEq : (automatonOfBoolVars aStarB rStarB δ).toNFA.evalFrom {0} w =
            A.toNFA.evalFrom {0} w := by
          rw [hredEq]
          ext j
          rw [reduceToK_evalFrom_iff hNoOut aStarP rStarP 0 j w]
          exact extendToKPlusTwo_evalFrom_embed A 0 j w
        simp [ρPref, hstepEq]
    refine ⟨σ, ?_⟩
    unfold extendedModelCNF
    simp only [CNF.eval_append, Bool.and_eq_true, CNF.eval_flatMap_eq_true_iff]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · intro w hw
      have hw' : w ∈ S.pos := Finset.mem_toList.mp hw
      have hacc := ((Sample.isConsistent_iff B S).mp hBcons).2.1 w hw'
      have hacc1 : accSink k ∈ B.toNFA.evalFrom {embedState 0} w := by
        have h := (ThreeSortNFA.mem_acceptLanguage_iff_evalFrom B w).mp hacc.1
        rcases h with ⟨t, ht, hreach⟩
        have hts : t = accSink k := ht
        exact hts ▸ hreach
      have hacc2 : rejSink k ∉ B.toNFA.evalFrom {embedState 0} w := by
        intro hreach
        apply hacc.2
        rw [ThreeSortNFA.mem_rejectLanguage_iff_evalFrom]
        exact ⟨rejSink k, rfl, hreach⟩
      simp [CNF.eval_cons, CNF.eval_nil, σ, ρPosSuf, ρNegSuf, hacc1, hacc2]
    · intro w hw
      have hw' : w ∈ S.neg := Finset.mem_toList.mp hw
      have hrej := ((Sample.isConsistent_iff B S).mp hBcons).2.2 w hw'
      have hrej1 : rejSink k ∈ B.toNFA.evalFrom {embedState 0} w := by
        have h := (ThreeSortNFA.mem_rejectLanguage_iff_evalFrom B w).mp hrej.1
        rcases h with ⟨t, ht, hreach⟩
        have hts : t = rejSink k := ht
        exact hts ▸ hreach
      have hrej2 : accSink k ∉ B.toNFA.evalFrom {embedState 0} w := by
        intro hreach
        apply hrej.2
        rw [ThreeSortNFA.mem_acceptLanguage_iff_evalFrom]
        exact ⟨accSink k, rfl, hreach⟩
      simp [CNF.eval_cons, CNF.eval_nil, σ, ρPosSuf, ρNegSuf, hrej1, hrej2]
    · intro u _
      refine eval_prefixStepCNF_complete A
        (fun s i j ↦ by simp [σ, δ]) (fun u' i ↦ by simp [σ, ρPref]) ?_ u
      intro u' s xRev j i hrev hne
      cases xRev with
      | nil => exact absurd rfl hne
      | cons s' rest' => simp [σ, hrev]
    · intro v _
      refine eval_sinkSuffixStepCNF_complete hNoOut (accSink k)
        (fun s i j ↦ by
          simp only [σ, δ, decide_eq_true_iff]
          exact (mem_extendToKPlusTwo_step_embed A i j s).symm)
        (fun s i ↦ by simp [σ, δAcc])
        (fun v' i ↦ by simp [σ, ρPosSuf]) ?_ v
      intro s x i j hne
      cases x with
      | nil => exact absurd rfl hne
      | cons s' rest' => simp [σ]
    · intro v _
      refine eval_sinkSuffixStepCNF_complete hNoOut (rejSink k)
        (fun s i j ↦ by
          simp only [σ, δ, decide_eq_true_iff]
          exact (mem_extendToKPlusTwo_step_embed A i j s).symm)
        (fun s i ↦ by simp [σ, δRej])
        (fun v' i ↦ by simp [σ, ρNegSuf]) ?_ v
      intro s x i j hne
      cases x with
      | nil => exact absurd rfl hne
      | cons s' rest' => simp [σ]
    · intro s _ i _
      simp only [CNF.eval_cons, CNF.eval_nil, Bool.and_true, Bool.and_eq_true,
        Clause.eval_eq_true_iff, List.mem_cons, List.mem_map]
      constructor
      · cases hda : σ (.transAcc s i)
        · exact ⟨(.transAcc s i, false), Or.inl rfl, hda⟩
        · have hsink : accSink k ∈ B.step (embedState i) s := of_decide_eq_true hda
          rcases hdup1 s i hsink with ⟨j, hj⟩
          exact ⟨(.trans s i j, true), Or.inr ⟨j, List.mem_finRange j, rfl⟩,
            decide_eq_true ((mem_extendToKPlusTwo_step_embed A i j s).mp hj)⟩
      · cases hdr : σ (.transRej s i)
        · exact ⟨(.transRej s i, false), Or.inl rfl, hdr⟩
        · have hsink : rejSink k ∈ B.step (embedState i) s := of_decide_eq_true hdr
          rcases hdup2 s i hsink with ⟨j, hj⟩
          exact ⟨(.trans s i j, true), Or.inr ⟨j, List.mem_finRange j, rfl⟩,
            decide_eq_true ((mem_extendToKPlusTwo_step_embed A i j s).mp hj)⟩
    · refine eval_coreModelCNF_complete hcoreProp ?_ ?_
      · intro w hw i
        simp [σ, hw]
      · intro w hw i
        have hnp : w ∉ S.pos := fun hpos ↦ Finset.disjoint_left.mp hdisjSample hpos hw
        simp [σ, hnp]
    · intro i _
      unfold fsCoverCNF
      rw [eval_cnfImpSomeAnd3]
      constructor
      · intro t ht
        rcases List.mem_flatMap.mp ht with ⟨w, _, htw⟩
        cases hrev : w.reverse with
        | nil => simp [hrev] at htw
        | cons s rest =>
          cases rest with
          | nil =>
            simp only [hrev, List.mem_singleton] at htw
            subst htw
            simp [σ, hrev]
          | cons s' rest' =>
            simp only [hrev, List.mem_map] at htw
            rcases htw with ⟨j, _, rfl⟩
            simp [σ, hrev]
      · intro ha
        rcases h27 i (of_decide_eq_true ha) with ⟨v, s, hw, j, hjReach, hji, hjSink⟩
        have hwList : v ++ [s] ∈ S.pos.toList := Finset.mem_toList.mpr hw
        have hrev : (v ++ [s]).reverse = s :: v.reverse := by simp
        cases hv : v.reverse with
        | nil =>
          have hvNil : v = [] := List.reverse_eq_nil_iff.mp hv
          subst hvNil
          have hj0 : j = 0 := by
            have := (extendToKPlusTwo_evalFrom_embed A 0 j []).mp hjReach
            rw [pathReach_nil_iff] at this
            exact this.symm
          subst hj0
          refine ⟨(.fsWitness true i [s] 0, .trans s 0 i, .trans s 0 i, .transAcc s 0), ?_,
            decide_eq_true ((mem_extendToKPlusTwo_step_embed A 0 i s).mp hji),
            decide_eq_true ((mem_extendToKPlusTwo_step_embed A 0 i s).mp hji),
            decide_eq_true hjSink⟩
          refine List.mem_flatMap.mpr ⟨[s], hwList, ?_⟩
          simp
        | cons s' rest' =>
          refine ⟨(.fsWitness true i (v ++ [s]) j, .pref (s' :: rest').reverse j,
              .trans s j i, .transAcc s j), ?_, ?_,
            decide_eq_true ((mem_extendToKPlusTwo_step_embed A j i s).mp hji),
            decide_eq_true hjSink⟩
          · refine List.mem_flatMap.mpr ⟨v ++ [s], hwList, ?_⟩
            simp only [hrev, hv, List.mem_map]
            exact ⟨j, List.mem_finRange j, rfl⟩
          · have hveq : (s' :: rest').reverse = v := by
              rw [← hv, List.reverse_reverse]
            rw [hveq]
            exact decide_eq_true ((extendToKPlusTwo_evalFrom_embed A 0 j v).mp hjReach)
    · intro i _
      unfold fsCoverCNF
      rw [eval_cnfImpSomeAnd3]
      constructor
      · intro t ht
        rcases List.mem_flatMap.mp ht with ⟨w, _, htw⟩
        cases hrev : w.reverse with
        | nil => simp [hrev] at htw
        | cons s rest =>
          cases rest with
          | nil =>
            simp only [hrev, List.mem_singleton] at htw
            subst htw
            simp [σ, hrev]
          | cons s' rest' =>
            simp only [hrev, List.mem_map] at htw
            rcases htw with ⟨j, _, rfl⟩
            simp [σ, hrev]
      · intro hr
        rcases h28 i (of_decide_eq_true hr) with ⟨v, s, hw, j, hjReach, hji, hjSink⟩
        have hwList : v ++ [s] ∈ S.neg.toList := Finset.mem_toList.mpr hw
        have hrev : (v ++ [s]).reverse = s :: v.reverse := by simp
        cases hv : v.reverse with
        | nil =>
          have hvNil : v = [] := List.reverse_eq_nil_iff.mp hv
          subst hvNil
          have hj0 : j = 0 := by
            have := (extendToKPlusTwo_evalFrom_embed A 0 j []).mp hjReach
            rw [pathReach_nil_iff] at this
            exact this.symm
          subst hj0
          refine ⟨(.fsWitness false i [s] 0, .trans s 0 i, .trans s 0 i, .transRej s 0), ?_,
            decide_eq_true ((mem_extendToKPlusTwo_step_embed A 0 i s).mp hji),
            decide_eq_true ((mem_extendToKPlusTwo_step_embed A 0 i s).mp hji),
            decide_eq_true hjSink⟩
          refine List.mem_flatMap.mpr ⟨[s], hwList, ?_⟩
          simp
        | cons s' rest' =>
          refine ⟨(.fsWitness false i (v ++ [s]) j, .pref (s' :: rest').reverse j,
              .trans s j i, .transRej s j), ?_, ?_,
            decide_eq_true ((mem_extendToKPlusTwo_step_embed A j i s).mp hji),
            decide_eq_true hjSink⟩
          · refine List.mem_flatMap.mpr ⟨v ++ [s], hwList, ?_⟩
            simp only [hrev, hv, List.mem_map]
            exact ⟨j, List.mem_finRange j, rfl⟩
          · have hveq : (s' :: rest').reverse = v := by
              rw [← hv, List.reverse_reverse]
            rw [hveq]
            exact decide_eq_true ((extendToKPlusTwo_evalFrom_embed A 0 j v).mp hjReach)

end ExtendedCNFModel

end Papers.arxiv_2401_01314
