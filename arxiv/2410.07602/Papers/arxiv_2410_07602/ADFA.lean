module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroki Shibata, Masakazu Ishihata, Shunsuke
   Inenaga, "Packed Acyclic Deterministic Finite Automata", arXiv:2410.07602,
   https://arxiv.org/abs/2410.07602. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Computability.DFA
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Card
public import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.List.TakeDrop
import Mathlib.Tactic.Linarith

/-!
# Acyclic Deterministic Finite Automata (ADFAs)

Formalization of Section 2.2 (Algorithm 1, `alg:ADFA-search`) and the DAG degree bounds of
Lemma 4 (`lem:PADFA:bound_deg`) from Shibata, Ishihata, and Inenaga,
*Packed Acyclic Deterministic Finite Automata* (`arXiv:2410.07602`).

## Main definitions

* `Papers.arxiv_2410_07602.ADFA`: partial deterministic finite automaton with transition function
  `step : V → α → Option V`, initial state `start`, and accepting set `accept`.
* `Papers.arxiv_2410_07602.ADFA.toDFA`: canonical embedding into `Mathlib.Computability.DFA`
  by adjoining a dead sink state `none`.
* `Papers.arxiv_2410_07602.ADFA.adfaSearch`: Algorithm 1 (`alg:ADFA-search`).
* `Papers.arxiv_2410_07602.ADFA.IsWellFormed`, `EndSymTerminated`, `NoPadSym`, `IsMinimal`:
  standing assumptions from Sections 2.1, 2.2, and 3.1.
* `Papers.arxiv_2410_07602.ADFA.pathCount`, `inPathCount`, `outPathCount`: path counts
  `π(u, v)`, `π(r, v)`, and `π(v, W)`.
* `Papers.arxiv_2410_07602.ADFA.highOutDegVertices`, `highInDegVertices`: vertex sets
  `V_{o,2}` and `V_{i,2}`.

## Main results

* `Papers.arxiv_2410_07602.ADFA.adfaSearch_eq_true_iff`: correctness of Algorithm 1.
* `Papers.arxiv_2410_07602.ADFA.accept_eq_sinks`,
  `Papers.arxiv_2410_07602.ADFA.outPathCount_start_eq_languageCard`: for `$`-terminated
  well-formed ADFAs, `F = W` and `π(r, W) = k`.
* `Papers.arxiv_2410_07602.ADFA.sinks_singleton_of_isMinimal`: minimal `$`-terminated ADFAs
  have a unique accepting sink.
* `Papers.arxiv_2410_07602.ADFA.sum_sources_outPathCount_add_card_ge`: source-peeling
  combinatorial DAG inequality `∑_{s ∈ R} π(s, W) + |V| ≥ |E| + |R| + |W|`.
* `Papers.arxiv_2410_07602.ADFA.lemma4_bound_deg`: Lemma 4 (`lem:PADFA:bound_deg`),
  bounding both `d_o(V_{o,2})` and `d_i(V_{i,2})` by `2k`.
-/

public section

namespace Papers.arxiv_2410_07602

/-- A partial deterministic finite automaton `⟨V, E, F, r⟩` over alphabet `α`.
The transition function `step u c = some v` represents the directed labeled edge `(u, v, c) ∈ E`,
and `step u c = none` represents `δ(u, c) = ⊥`. -/
@[ext]
structure ADFA (V : Type*) (α : Type*) where
  /-- Partial transition function `δ : V × α → V ∪ {⊥}`. -/
  step : V → α → Option V
  /-- Initial state `r ∈ V`. -/
  start : V
  /-- Set of accepting states `F ⊆ V`. -/
  accept : Finset V

namespace ADFA

variable {V : Type*} {α : Type*}

/-- Canonical embedding of a partial `ADFA` into `Mathlib.Computability.DFA` on `Option V`,
where `none` serves as the dead state `⊥`. -/
def toDFA (A : ADFA V α) : DFA α (Option V) where
  step o c := o.bind fun v ↦ A.step v c
  start := some A.start
  accept := { o | ∃ v ∈ A.accept, o = some v }

/-- Partial multi-step transition function `δ*(v, w)` from state `v` along word `w`. -/
def evalFrom (A : ADFA V α) : V → List α → Option V
  | v, [] => some v
  | v, c :: cs => (A.step v c).bind fun u ↦ A.evalFrom u cs

@[simp]
theorem evalFrom_nil (A : ADFA V α) (v : V) : A.evalFrom v [] = some v := by
  rw [evalFrom]

@[simp]
theorem evalFrom_cons (A : ADFA V α) (v : V) (c : α) (cs : List α) :
    A.evalFrom v (c :: cs) = (A.step v c).bind fun u ↦ A.evalFrom u cs := by
  rw [evalFrom]

theorem evalFrom_append (A : ADFA V α) (v : V) (x y : List α) :
    A.evalFrom v (x ++ y) = (A.evalFrom v x).bind fun u ↦ A.evalFrom u y := by
  induction x generalizing v with
  | nil => simp
  | cons c cs ih =>
    simp only [List.cons_append, evalFrom_cons]
    cases h : A.step v c with
    | none => simp
    | some u => simp [ih u]

theorem evalFrom_append_singleton (A : ADFA V α) (v : V) (x : List α) (c : α) :
    A.evalFrom v (x ++ [c]) = (A.evalFrom v x).bind fun u ↦ A.step u c := by
  rw [evalFrom_append]
  cases A.evalFrom v x <;> simp

theorem toDFA_evalFrom_none (A : ADFA V α) (w : List α) :
    A.toDFA.evalFrom none w = none := by
  induction w with
  | nil => rfl
  | cons c cs ih =>
    rw [DFA.evalFrom_cons]
    exact ih

theorem toDFA_evalFrom_some (A : ADFA V α) (v : V) (w : List α) :
    A.toDFA.evalFrom (some v) w = A.evalFrom v w := by
  induction w generalizing v with
  | nil => rw [DFA.evalFrom_nil, evalFrom_nil]
  | cons c cs ih =>
    rw [DFA.evalFrom_cons, evalFrom_cons]
    change A.toDFA.evalFrom (A.step v c) cs = _
    cases h : A.step v c with
    | none => exact toDFA_evalFrom_none A cs
    | some u => exact ih u

theorem toDFA_eval_eq (A : ADFA V α) (w : List α) :
    A.toDFA.eval w = A.evalFrom A.start w :=
  A.toDFA_evalFrom_some A.start w

theorem mem_toDFA_accepts_iff (A : ADFA V α) (w : List α) :
    w ∈ A.toDFA.accepts ↔ ∃ v ∈ A.accept, A.evalFrom A.start w = some v := by
  rw [DFA.mem_accepts, toDFA_eval_eq]
  change (∃ v ∈ A.accept, A.evalFrom A.start w = some v) ↔ _
  rfl

theorem mem_toDFA_acceptsFrom_iff (A : ADFA V α) (v : V) (w : List α) :
    w ∈ A.toDFA.acceptsFrom (some v) ↔ ∃ u ∈ A.accept, A.evalFrom v w = some u := by
  rw [DFA.mem_acceptsFrom, toDFA_evalFrom_some]
  change (∃ u ∈ A.accept, A.evalFrom v w = some u) ↔ _
  rfl

/-- Algorithm 1 (`alg:ADFA-search`, `main.tex:399-410`): determines whether `P ∈ S` in an ADFA `A`
accepting `S` by following `δ` character by character and checking `v_m ∈ F`. -/
def adfaSearch [DecidableEq V] (A : ADFA V α) (P : List α) : Bool :=
  match A.evalFrom A.start P with
  | none => false
  | some v => decide (v ∈ A.accept)

/-- Correctness of Algorithm 1 (`alg:ADFA-search`): `adfaSearch A P = true` iff `P` is accepted
by `A.toDFA`. -/
theorem adfaSearch_eq_true_iff [DecidableEq V] (A : ADFA V α) (P : List α) :
    A.adfaSearch P = true ↔ P ∈ A.toDFA.accepts := by
  unfold adfaSearch
  rw [mem_toDFA_accepts_iff]
  cases h : A.evalFrom A.start P with
  | none => simp
  | some v => simp

/-- Directed edge relation `u → v` ignoring the character label. -/
def adj (A : ADFA V α) (u v : V) : Prop :=
  ∃ c : α, A.step u c = some v

/-- An ADFA is acyclic if no vertex has a nonempty directed path to itself. -/
def IsAcyclic (A : ADFA V α) : Prop :=
  ∀ v : V, ¬ Relation.TransGen A.adj v v

theorem evalFrom_imp_reflTransGen {A : ADFA V α} {u v : V} {w : List α}
    (h : A.evalFrom u w = some v) : Relation.ReflTransGen A.adj u v := by
  induction w generalizing u with
  | nil =>
    simp only [evalFrom_nil, Option.some.injEq] at h
    rw [h]
  | cons c cs ih =>
    simp only [evalFrom_cons] at h
    cases hs : A.step u c with
    | none => simp [hs] at h
    | some u' =>
      simp only [hs, Option.bind_some] at h
      exact Relation.ReflTransGen.head ⟨c, hs⟩ (ih h)

theorem evalFrom_imp_transGen {A : ADFA V α} {u v : V} {w : List α}
    (hw : w ≠ []) (h : A.evalFrom u w = some v) : Relation.TransGen A.adj u v := by
  cases w with
  | nil => exact absurd rfl hw
  | cons c cs =>
    simp only [evalFrom_cons] at h
    cases hs : A.step u c with
    | none => simp [hs] at h
    | some u' =>
      simp only [hs, Option.bind_some] at h
      exact Relation.TransGen.head' ⟨c, hs⟩ (evalFrom_imp_reflTransGen h)

theorem reflTransGen_imp_exists_evalFrom {A : ADFA V α} {u v : V}
    (h : Relation.ReflTransGen A.adj u v) : ∃ w : List α, A.evalFrom u w = some v := by
  induction h with
  | refl => exact ⟨[], evalFrom_nil A u⟩
  | tail _ hstep ih =>
    obtain ⟨w, hw⟩ := ih
    obtain ⟨c, hc⟩ := hstep
    exact ⟨w ++ [c], by rw [evalFrom_append_singleton, hw]; exact hc⟩

theorem transGen_imp_exists_evalFrom {A : ADFA V α} {u v : V}
    (h : Relation.TransGen A.adj u v) : ∃ w : List α, w ≠ [] ∧ A.evalFrom u w = some v := by
  induction h with
  | single hstep =>
    obtain ⟨c, hc⟩ := hstep
    exact ⟨[c], List.cons_ne_nil _ _, by simp [hc]⟩
  | tail _ hstep ih =>
    obtain ⟨w, _, hw⟩ := ih
    obtain ⟨c, hc⟩ := hstep
    exact ⟨w ++ [c], List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _),
      by rw [evalFrom_append_singleton, hw]; exact hc⟩

theorem evalFrom_prefix_isSome {A : ADFA V α} {u v : V} {w : List α}
    (h : A.evalFrom u w = some v) (i : ℕ) :
    ∃ x : V, A.evalFrom u (w.take i) = some x := by
  have hsplit : w = w.take i ++ w.drop i := (List.take_append_drop i w).symm
  rw [hsplit, evalFrom_append] at h
  cases htake : A.evalFrom u (w.take i) with
  | none => simp [htake] at h
  | some x => exact ⟨x, rfl⟩

/-- In a finite acyclic ADFA, every valid path has length strictly less than `|V|`. -/
theorem evalFrom_length_lt_card [Fintype V] {A : ADFA V α} (hacyc : A.IsAcyclic)
    {u v : V} {w : List α} (h : A.evalFrom u w = some v) :
    w.length < Fintype.card V := by
  by_contra hle
  push Not at hle
  have hcard : Fintype.card V < Fintype.card (Fin (w.length + 1)) := by
    rw [Fintype.card_fin]
    omega
  let f : Fin (w.length + 1) → V := fun i ↦
    (evalFrom_prefix_isSome h i.val).choose
  have hf : ∀ i : Fin (w.length + 1), A.evalFrom u (w.take i.val) = some (f i) :=
    fun i ↦ (evalFrom_prefix_isSome h i.val).choose_spec
  obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hlt : i.val < j.val ∨ j.val < i.val := by omega
  have hcycle : ∀ (a b : Fin (w.length + 1)), a.val < b.val → f a = f b → False := by
    intro a b hab hfab
    let mid := (w.take b.val).drop a.val
    have hmid_ne : mid ≠ [] := by
      intro hempty
      have hlen : mid.length = 0 := by simp [hempty]
      simp only [mid, List.length_drop, List.length_take] at hlen
      have hb : b.val ≤ w.length := Nat.lt_succ_iff.mp b.isLt
      omega
    have hcat : w.take b.val = w.take a.val ++ mid := by
      have ha : a.val ≤ b.val := Nat.le_of_lt hab
      calc w.take b.val
          = (w.take b.val).take a.val ++ (w.take b.val).drop a.val :=
              (List.take_append_drop a.val _).symm
        _ = w.take a.val ++ mid := by
              rw [List.take_take, Nat.min_eq_left ha]
    have hb_eq := hf b
    rw [hcat, evalFrom_append, hf a, Option.bind_some, hfab] at hb_eq
    exact hacyc (f b) (evalFrom_imp_transGen hmid_ne hb_eq)
  rcases hlt with h1 | h2
  · exact hcycle i j h1 hfeq
  · exact hcycle j i h2 hfeq.symm

/-- In an acyclic ADFA, every nonempty finite vertex subset `S` contains a vertex with no incoming
edge from `S`. -/
theorem exists_source_in_subset {A : ADFA V α} (hacyc : A.IsAcyclic)
    {S : Finset V} (hS : S.Nonempty) :
    ∃ s ∈ S, ∀ u ∈ S, ∀ c : α, A.step u c ≠ some s := by
  by_contra hall
  push Not at hall
  have hnext : ∀ v : {x // x ∈ S}, ∃ u : {x // x ∈ S}, A.adj u.1 v.1 := by
    intro ⟨v, hv⟩
    obtain ⟨u, hu, c, hc⟩ := hall v hv
    exact ⟨⟨u, hu⟩, c, hc⟩
  let prev : {x // x ∈ S} → {x // x ∈ S} := fun v ↦ (hnext v).choose
  have hprev : ∀ v : {x // x ∈ S}, A.adj (prev v).1 v.1 := fun v ↦ (hnext v).choose_spec
  obtain ⟨v₀, hv₀⟩ := hS
  let seq : ℕ → {x // x ∈ S} := fun k ↦ prev^[k] ⟨v₀, hv₀⟩
  have hreach : ∀ a b : ℕ, a < b → Relation.TransGen A.adj (seq b).1 (seq a).1 := by
    intro a b hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hab
    clear hab
    induction d with
    | zero =>
      simp only [Nat.add_zero, seq, Function.iterate_succ_apply']
      exact Relation.TransGen.single (hprev (prev^[a] ⟨v₀, hv₀⟩))
    | succ d ih =>
      have hstep : A.adj (seq (a + d + 1 + 1)).1 (seq (a + d + 1)).1 := by
        simp only [seq, Function.iterate_succ_apply']
        exact hprev _
      exact Relation.TransGen.head hstep ih
  have hcard : Fintype.card {x // x ∈ S} < Fintype.card (Fin (Fintype.card {x // x ∈ S} + 1)) := by
    rw [Fintype.card_fin]
    exact Nat.lt_succ_self _
  obtain ⟨i, j, hij, hseq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin (Fintype.card {x // x ∈ S} + 1) ↦ seq k.val) hcard
  have hlt : i.val < j.val ∨ j.val < i.val := by omega
  rcases hlt with h1 | h2
  · have hr := hreach i.val j.val h1
    rw [hseq] at hr
    exact hacyc (seq j.val).1 hr
  · have hr := hreach j.val i.val h2
    rw [← hseq] at hr
    exact hacyc (seq i.val).1 hr

/-- Set of all directed labeled edges `(u, c)` present in `A`. -/
def edges [Fintype V] [Fintype α] (A : ADFA V α) : Finset (V × α) :=
  Finset.univ.filter fun p ↦ (A.step p.1 p.2).isSome

/-- Outgoing edge labels from vertex `u`. -/
def outEdges [Fintype α] (A : ADFA V α) (u : V) : Finset α :=
  Finset.univ.filter fun c ↦ (A.step u c).isSome

/-- Out-degree `d_o(u)` of vertex `u`. -/
def outDeg [Fintype α] (A : ADFA V α) (u : V) : ℕ :=
  (A.outEdges u).card

/-- Incoming edges `(u, c)` entering vertex `v`. -/
def inEdges [Fintype V] [DecidableEq V] [Fintype α] (A : ADFA V α) (v : V) : Finset (V × α) :=
  Finset.univ.filter fun p ↦ A.step p.1 p.2 = some v

/-- In-degree `d_i(v)` of vertex `v`. -/
def inDeg [Fintype V] [DecidableEq V] [Fintype α] (A : ADFA V α) (v : V) : ℕ :=
  (A.inEdges v).card

/-- Set of source vertices `{v ∈ V | d_i(v) = 0}`. -/
def sources [Fintype V] [DecidableEq V] [Fintype α] (A : ADFA V α) : Finset V :=
  Finset.univ.filter fun v ↦ A.inDeg v = 0

/-- Set of sink vertices `W = {v ∈ V | d_o(v) = 0}`. -/
def sinks [Fintype V] [Fintype α] (A : ADFA V α) : Finset V :=
  Finset.univ.filter fun v ↦ A.outDeg v = 0

/-- Unique source assumption: `r = A.start` is the unique vertex with in-degree `0`. -/
def UniqueSource [Fintype V] [DecidableEq V] [Fintype α] (A : ADFA V α) : Prop :=
  ∀ v : V, A.inDeg v = 0 ↔ v = A.start

/-- No redundant state (trim): every vertex has a directed path to an accepting state. -/
def Trim (A : ADFA V α) : Prop :=
  ∀ v : V, ∃ f ∈ A.accept, Relation.ReflTransGen A.adj v f

/-- Standing ADFA assumptions from Section 2.2: acyclic, unique source `start`, and trim. -/
structure IsWellFormed [Fintype V] [DecidableEq V] [Fintype α] (A : ADFA V α) : Prop where
  /-- No directed cycle exists. -/
  acyclic : A.IsAcyclic
  /-- `A.start` is the unique source vertex. -/
  uniqueSource : A.UniqueSource
  /-- Every state can reach an accepting state. -/
  trim : A.Trim

/-- `$`-termination convention (Sections 2.1 and 3.1): every accepted string ends with `endSym`
and contains no earlier occurrence of `endSym`. -/
def EndSymTerminated (A : ADFA V α) (endSym : α) : Prop :=
  ∀ s, s ∈ A.toDFA.accepts → s.getLast? = some endSym ∧ ∀ c ∈ s.dropLast, c ≠ endSym

/-- `#`-avoidance convention (Section 2.1): the padding character `padSym` never appears in any
accepted string. -/
def NoPadSym (A : ADFA V α) (padSym : α) : Prop :=
  ∀ s, s ∈ A.toDFA.accepts → padSym ∉ s

/-- Minimality of a partial ADFA: distinct states accept distinct suffix languages. -/
def IsMinimal (A : ADFA V α) : Prop :=
  ∀ u v : V, A.toDFA.acceptsFrom (some u) = A.toDFA.acceptsFrom (some v) → u = v

theorem trim_iff (A : ADFA V α) :
    A.Trim ↔ ∀ v : V, ∃ f ∈ A.accept, Relation.ReflTransGen A.adj v f := by
  rw [Trim]

theorem endSymTerminated_iff (A : ADFA V α) (endSym : α) :
    A.EndSymTerminated endSym ↔
      ∀ s, s ∈ A.toDFA.accepts → s.getLast? = some endSym ∧ ∀ c ∈ s.dropLast, c ≠ endSym := by
  rw [EndSymTerminated]

theorem noPadSym_iff (A : ADFA V α) (padSym : α) :
    A.NoPadSym padSym ↔ ∀ s, s ∈ A.toDFA.accepts → padSym ∉ s := by
  rw [NoPadSym]

theorem isMinimal_iff (A : ADFA V α) :
    A.IsMinimal ↔
      ∀ u v : V, A.toDFA.acceptsFrom (some u) = A.toDFA.acceptsFrom (some v) → u = v := by
  rw [IsMinimal]

theorem mem_edges_iff [Fintype V] [Fintype α] (A : ADFA V α) (p : V × α) :
    p ∈ A.edges ↔ (A.step p.1 p.2).isSome := by
  simp [edges]

theorem outDeg_eq_card_outEdges [Fintype α] (A : ADFA V α) (u : V) :
    A.outDeg u = (A.outEdges u).card := by
  rw [outDeg]

theorem inDeg_eq_card_inEdges [Fintype V] [DecidableEq V] [Fintype α] (A : ADFA V α) (v : V) :
    A.inDeg v = (A.inEdges v).card := by
  rw [inDeg]

theorem adj_iff (A : ADFA V α) (u v : V) : A.adj u v ↔ ∃ c : α, A.step u c = some v := by
  rw [adj]

theorem isAcyclic_iff (A : ADFA V α) : A.IsAcyclic ↔ ∀ v : V, ¬ Relation.TransGen A.adj v v := by
  rw [IsAcyclic]

theorem uniqueSource_iff [Fintype V] [DecidableEq V] [Fintype α] (A : ADFA V α) :
    A.UniqueSource ↔ ∀ v : V, A.inDeg v = 0 ↔ v = A.start := by
  rw [UniqueSource]

theorem mem_outEdges_iff [Fintype α] (A : ADFA V α) (u : V) (c : α) :
    c ∈ A.outEdges u ↔ (A.step u c).isSome := by
  simp [outEdges]

theorem mem_inEdges_iff [Fintype V] [DecidableEq V] [Fintype α] (A : ADFA V α) (v : V)
    (p : V × α) : p ∈ A.inEdges v ↔ A.step p.1 p.2 = some v := by
  simp [inEdges]

theorem mem_sinks_iff [Fintype V] [Fintype α] (A : ADFA V α) (v : V) :
    v ∈ A.sinks ↔ ∀ c : α, A.step v c = none := by
  simp only [sinks, Finset.mem_filter, Finset.mem_univ, true_and, outDeg, Finset.card_eq_zero,
    Finset.eq_empty_iff_forall_notMem, mem_outEdges_iff, Option.isSome_iff_ne_none,
    not_not]

theorem mem_sources_iff [Fintype V] [DecidableEq V] [Fintype α] (A : ADFA V α) (v : V) :
    v ∈ A.sources ↔ ∀ (u : V) (c : α), A.step u c ≠ some v := by
  simp only [sources, Finset.mem_filter, Finset.mem_univ, true_and, inDeg, Finset.card_eq_zero,
    Finset.eq_empty_iff_forall_notMem, mem_inEdges_iff, Prod.forall]

theorem sum_outDeg_eq_edges_card [Fintype V] [Fintype α] (A : ADFA V α) :
    ∑ u : V, A.outDeg u = A.edges.card := by
  classical
  have hbi : A.edges = Finset.univ.biUnion fun u : V ↦
      (A.outEdges u).image fun c ↦ (u, c) := by
    ext ⟨u, c⟩
    simp only [edges, outEdges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_image, Prod.mk.injEq]
    constructor
    · intro h; exact ⟨u, c, h, rfl, rfl⟩
    · rintro ⟨_, _, h, rfl, rfl⟩; exact h
  rw [hbi, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)]
    rfl
  · intro u₁ _ u₂ _ hne
    exact Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ by
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp₁
      obtain ⟨_, _, h2⟩ := Finset.mem_image.mp hp₂
      exact hne (Prod.mk.inj h2).1.symm

theorem sum_inDeg_eq_edges_card [Fintype V] [DecidableEq V] [Fintype α] (A : ADFA V α) :
    ∑ v : V, A.inDeg v = A.edges.card := by
  classical
  have hbi : A.edges = Finset.univ.biUnion fun v : V ↦ A.inEdges v := by
    ext ⟨u, c⟩
    simp only [edges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      inEdges, Option.isSome_iff_exists]
  rw [hbi, Finset.card_biUnion]
  · rfl
  · intro v₁ _ v₂ _ hne
    exact Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ by
      simp only [inEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      exact hne (Option.some.inj (hp₁.symm.trans hp₂))

/-- In a finite acyclic ADFA, every vertex can reach some sink vertex. -/
theorem exists_sink_reachable [Fintype V] [Fintype α] {A : ADFA V α} (hacyc : A.IsAcyclic)
    (v : V) : ∃ w ∈ A.sinks, Relation.ReflTransGen A.adj v w := by
  classical
  let R : Finset V := Finset.univ.filter fun u ↦ Relation.ReflTransGen A.adj v u
  by_contra hnone
  push Not at hnone
  have hstep : ∀ u : {x // x ∈ R}, ∃ u' : {x // x ∈ R}, A.adj u.1 u'.1 := by
    intro ⟨u, hu⟩
    have hreach : Relation.ReflTransGen A.adj v u := (Finset.mem_filter.mp hu).2
    have hnsink : u ∉ A.sinks := fun hs ↦ hnone u hs hreach
    rw [mem_sinks_iff] at hnsink
    push Not at hnsink
    obtain ⟨c, hc⟩ := hnsink
    cases hsc : A.step u c with
    | none => exact absurd hsc hc
    | some u' =>
      have hu' : u' ∈ R := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Relation.ReflTransGen.tail hreach ⟨c, hsc⟩⟩
      exact ⟨⟨u', hu'⟩, c, hsc⟩
  let next : {x // x ∈ R} → {x // x ∈ R} := fun u ↦ (hstep u).choose
  have hnext : ∀ u : {x // x ∈ R}, A.adj u.1 (next u).1 := fun u ↦ (hstep u).choose_spec
  let seq : ℕ → {x // x ∈ R} := fun k ↦
    next^[k] ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, Relation.ReflTransGen.refl⟩⟩
  have hreach : ∀ a b : ℕ, a < b → Relation.TransGen A.adj (seq a).1 (seq b).1 := by
    intro a b hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hab
    clear hab
    induction d with
    | zero =>
      simp only [Nat.add_zero, seq, Function.iterate_succ_apply']
      exact Relation.TransGen.single (hnext _)
    | succ d ih =>
      have hs : A.adj (seq (a + d + 1)).1 (seq (a + d + 1 + 1)).1 := by
        simp only [seq, Function.iterate_succ_apply']
        exact hnext _
      exact Relation.TransGen.tail ih hs
  have hcard : Fintype.card {x // x ∈ R} < Fintype.card (Fin (Fintype.card {x // x ∈ R} + 1)) := by
    rw [Fintype.card_fin]
    exact Nat.lt_succ_self _
  obtain ⟨i, j, hij, hseq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin (Fintype.card {x // x ∈ R} + 1) ↦ seq k.val) hcard
  have hlt : i.val < j.val ∨ j.val < i.val := by omega
  rcases hlt with h1 | h2
  · have hr := hreach i.val j.val h1
    rw [hseq] at hr
    exact hacyc (seq j.val).1 hr
  · have hr := hreach j.val i.val h2
    rw [← hseq] at hr
    exact hacyc (seq i.val).1 hr

/-- In a finite acyclic ADFA with unique source `A.start`, every vertex is reachable from
`A.start`. -/
theorem reachable_from_start [Fintype V] [DecidableEq V] [Fintype α] {A : ADFA V α}
    (hacyc : A.IsAcyclic) (hsrc : A.UniqueSource) (v : V) :
    Relation.ReflTransGen A.adj A.start v := by
  classical
  let P : Finset V := Finset.univ.filter fun u ↦ Relation.ReflTransGen A.adj u v
  have hP : P.Nonempty :=
    ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, Relation.ReflTransGen.refl⟩⟩
  obtain ⟨s, hsP, hmin⟩ := exists_source_in_subset hacyc hP
  have hs_reach : Relation.ReflTransGen A.adj s v := (Finset.mem_filter.mp hsP).2
  have hin0 : A.inDeg s = 0 := by
    rw [inDeg, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro ⟨u, c⟩ huc
    rw [mem_inEdges_iff] at huc
    have huP : u ∈ P := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Relation.ReflTransGen.head ⟨c, huc⟩ hs_reach⟩
    exact hmin u huP c huc
  have hs_eq : s = A.start := (hsrc s).mp hin0
  rwa [← hs_eq]

/-- Under the standing well-formedness and `$`-termination assumptions, the accepting states
coincide with the sinks (`F = W`). -/
theorem accept_eq_sinks [Fintype V] [DecidableEq V] [Fintype α] {A : ADFA V α} {endSym : α}
    (hwf : A.IsWellFormed) (hend : A.EndSymTerminated endSym) : A.accept = A.sinks := by
  ext v
  constructor
  · intro hv
    rw [mem_sinks_iff]
    intro c
    by_contra hne
    cases hs : A.step v c with
    | none => exact hne hs
    | some u =>
      obtain ⟨x, hx⟩ := reflTransGen_imp_exists_evalFrom
        (reachable_from_start hwf.acyclic hwf.uniqueSource v)
      obtain ⟨f, hf, huf⟩ := hwf.trim u
      obtain ⟨y, hy⟩ := reflTransGen_imp_exists_evalFrom huf
      have hx_acc : x ∈ A.toDFA.accepts := (mem_toDFA_accepts_iff A x).mpr ⟨v, hv, hx⟩
      have hxy_eval : A.evalFrom A.start (x ++ c :: y) = some f := by
        rw [evalFrom_append, hx, Option.bind_some, evalFrom_cons, hs, Option.bind_some, hy]
      have hxy_acc : x ++ c :: y ∈ A.toDFA.accepts :=
        (mem_toDFA_accepts_iff A _).mpr ⟨f, hf, hxy_eval⟩
      have hx_last : x.getLast? = some endSym := (hend x hx_acc).1
      have hx_ne : x ≠ [] := by
        intro hnil
        simp [hnil] at hx_last
      have hend_mem : endSym ∈ (x ++ c :: y).dropLast := by
        rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil c y)]
        apply List.mem_append_left
        rw [List.getLast?_eq_some_getLast hx_ne, Option.some.injEq] at hx_last
        rw [← hx_last]
        exact List.getLast_mem hx_ne
      exact (hend _ hxy_acc).2 endSym hend_mem rfl
  · intro hv
    obtain ⟨f, hf, hvf⟩ := hwf.trim v
    cases hvf using Relation.ReflTransGen.head_induction_on with
    | refl => exact hf
    | head hadj _ _ =>
      obtain ⟨c, hc⟩ := hadj
      rw [(mem_sinks_iff A v).mp hv c] at hc
      simp at hc

/-- Under well-formedness and `#`-avoidance, no transition in `A` is labeled by `padSym`. -/
theorem step_ne_padSym [Fintype V] [DecidableEq V] [Fintype α] {A : ADFA V α} {padSym : α}
    (hwf : A.IsWellFormed) (hpad : A.NoPadSym padSym) {u v : V} {c : α}
    (h : A.step u c = some v) : c ≠ padSym := by
  intro hceq
  subst hceq
  obtain ⟨x, hx⟩ := reflTransGen_imp_exists_evalFrom
    (reachable_from_start hwf.acyclic hwf.uniqueSource u)
  obtain ⟨f, hf, hvf⟩ := hwf.trim v
  obtain ⟨y, hy⟩ := reflTransGen_imp_exists_evalFrom hvf
  have hacc : x ++ c :: y ∈ A.toDFA.accepts := by
    rw [mem_toDFA_accepts_iff]
    refine ⟨f, hf, ?_⟩
    rw [evalFrom_append, hx, Option.bind_some, evalFrom_cons, h, Option.bind_some, hy]
  exact hpad _ hacc (by simp)

/-- Under well-formedness and `$`-termination, every `endSym` transition enters a sink
(accepting state). -/
theorem step_endSym_mem_sinks [Fintype V] [DecidableEq V] [Fintype α] {A : ADFA V α}
    {endSym : α} (hwf : A.IsWellFormed) (hend : A.EndSymTerminated endSym)
    {u v : V} (h : A.step u endSym = some v) : v ∈ A.sinks := by
  rw [mem_sinks_iff]
  intro c
  by_contra hne
  cases hs : A.step v c with
  | none => exact hne hs
  | some w =>
    obtain ⟨x, hx⟩ := reflTransGen_imp_exists_evalFrom
      (reachable_from_start hwf.acyclic hwf.uniqueSource u)
    obtain ⟨f, hf, hwf'⟩ := hwf.trim w
    obtain ⟨y, hy⟩ := reflTransGen_imp_exists_evalFrom hwf'
    have hacc : (x ++ [endSym]) ++ c :: y ∈ A.toDFA.accepts := by
      rw [mem_toDFA_accepts_iff]
      refine ⟨f, hf, ?_⟩
      rw [evalFrom_append, evalFrom_append_singleton, hx, Option.bind_some, h,
        Option.bind_some, evalFrom_cons, hs, Option.bind_some, hy]
    have hmem : endSym ∈ ((x ++ [endSym]) ++ c :: y).dropLast := by
      rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil c y)]
      simp
    exact (hend _ hacc).2 endSym hmem rfl

/-- A minimal well-formed `$`-terminated ADFA has a unique accepting sink. -/
theorem sinks_singleton_of_isMinimal [Fintype V] [DecidableEq V] [Fintype α] {A : ADFA V α}
    {endSym : α} (hwf : A.IsWellFormed) (hend : A.EndSymTerminated endSym) (hmin : A.IsMinimal) :
    A.sinks.card = 1 := by
  obtain ⟨w₀, hw₀, _⟩ := exists_sink_reachable hwf.acyclic A.start
  have hsub : A.sinks = {w₀} := by
    ext w
    simp only [Finset.mem_singleton]
    constructor
    · intro hw
      apply hmin
      ext s
      simp only [DFA.mem_acceptsFrom, toDFA_evalFrom_some]
      have haccept_eq := accept_eq_sinks hwf hend
      have hchar : ∀ z ∈ A.sinks, (A.evalFrom z s ∈ A.toDFA.accept ↔ s = []) := by
        intro z hz
        cases s with
        | nil =>
          simp only [evalFrom_nil, iff_true]
          exact ⟨z, haccept_eq ▸ hz, rfl⟩
        | cons c cs =>
          simp only [evalFrom_cons, (mem_sinks_iff A z).mp hz c, Option.bind_none,
            List.cons_ne_nil, iff_false]
          rintro ⟨_, _, hcontra⟩
          simp at hcontra
      rw [hchar w hw, hchar w₀ hw₀]
    · rintro rfl
      exact hw₀
  rw [hsub, Finset.card_singleton]

/-! ## Finite path enumeration and path counts `π(u, v)`, `π(r, v)`, `π(v, W)` -/

/-- All lists over `α` of exact length `k`. -/
def wordsOfLen (α : Type*) [Fintype α] [DecidableEq α] : ℕ → Finset (List α)
  | 0 => {[]}
  | k + 1 =>
    Finset.univ.biUnion fun c : α ↦
      (wordsOfLen α k).image fun w ↦ c :: w

theorem mem_wordsOfLen_iff [Fintype α] [DecidableEq α] (k : ℕ) (w : List α) :
    w ∈ wordsOfLen α k ↔ w.length = k := by
  induction k generalizing w with
  | zero => simp [wordsOfLen]
  | succ k ih =>
    cases w with
    | nil => simp [wordsOfLen]
    | cons c cs =>
      simp only [wordsOfLen, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
        List.cons.injEq, List.length_cons, Nat.succ.injEq]
      constructor
      · rintro ⟨_, w', hw', _, rfl⟩
        exact (ih w').mp hw'
      · intro h
        exact ⟨c, cs, (ih cs).mpr h, rfl, rfl⟩

/-- All lists over `α` of length strictly less than `n`. -/
def wordsOfLenLt (α : Type*) [Fintype α] [DecidableEq α] (n : ℕ) : Finset (List α) :=
  (Finset.range n).biUnion (wordsOfLen α)

theorem mem_wordsOfLenLt_iff [Fintype α] [DecidableEq α] (n : ℕ) (w : List α) :
    w ∈ wordsOfLenLt α n ↔ w.length < n := by
  simp only [wordsOfLenLt, Finset.mem_biUnion, Finset.mem_range, mem_wordsOfLen_iff]
  exact ⟨fun ⟨_, hk, hlen⟩ ↦ hlen ▸ hk, fun h ↦ ⟨w.length, h, rfl⟩⟩

section PathCounts

variable [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α]

/-- Finite set of all edge-labeled directed paths from `u` to `v` of length `< |V|`. -/
def pathsBetween (A : ADFA V α) (u v : V) : Finset (List α) :=
  (wordsOfLenLt α (Fintype.card V)).filter fun w ↦ A.evalFrom u w = some v

theorem mem_pathsBetween_iff {A : ADFA V α} (hacyc : A.IsAcyclic) (u v : V) (w : List α) :
    w ∈ A.pathsBetween u v ↔ A.evalFrom u w = some v := by
  simp only [pathsBetween, Finset.mem_filter, mem_wordsOfLenLt_iff, and_iff_right_iff_imp]
  exact evalFrom_length_lt_card hacyc

/-- Number `π(u, v)` of directed labeled paths from `u` to `v`. -/
def pathCount (A : ADFA V α) (u v : V) : ℕ :=
  (A.pathsBetween u v).card

/-- Number `π(r, v)` of directed paths from the initial state `r` to `v`. -/
def inPathCount (A : ADFA V α) (v : V) : ℕ :=
  A.pathCount A.start v

theorem inPathCount_eq_pathCount (A : ADFA V α) (v : V) :
    A.inPathCount v = A.pathCount A.start v := by
  rw [inPathCount]

/-- Number `π(v, W)` of directed paths from `v` to the set of sinks `W`. -/
def outPathCount (A : ADFA V α) (v : V) : ℕ :=
  ∑ w ∈ A.sinks, A.pathCount v w

/-- Finite set of strings accepted by an acyclic ADFA (every accepted string has length `< |V|`). -/
def languageFinset (A : ADFA V α) : Finset (List α) :=
  (wordsOfLenLt α (Fintype.card V)).filter fun w ↦ A.adfaSearch w = true

theorem mem_languageFinset_iff {A : ADFA V α} (hacyc : A.IsAcyclic) (w : List α) :
    w ∈ A.languageFinset ↔ w ∈ A.toDFA.accepts := by
  simp only [languageFinset, Finset.mem_filter, mem_wordsOfLenLt_iff, adfaSearch_eq_true_iff,
    and_iff_right_iff_imp]
  intro hw
  obtain ⟨v, _, hv⟩ := (mem_toDFA_accepts_iff A w).mp hw
  exact evalFrom_length_lt_card hacyc hv

/-- Dictionary size `k = |S|` accepted by `A`. -/
def languageCard (A : ADFA V α) : ℕ :=
  A.languageFinset.card

theorem languageCard_eq_card_languageFinset (A : ADFA V α) :
    A.languageCard = A.languageFinset.card := by
  rw [languageCard]

theorem pathCount_self {A : ADFA V α} (hacyc : A.IsAcyclic) (v : V) :
    A.pathCount v v = 1 := by
  have heq : A.pathsBetween v v = {[]} := by
    ext w
    rw [mem_pathsBetween_iff hacyc, Finset.mem_singleton]
    constructor
    · intro hw
      by_contra hne
      exact hacyc v (evalFrom_imp_transGen hne hw)
    · rintro rfl
      exact evalFrom_nil A v
  rw [pathCount, heq, Finset.card_singleton]

theorem pathCount_pos_of_reachable {A : ADFA V α} (hacyc : A.IsAcyclic) {u v : V}
    (h : Relation.ReflTransGen A.adj u v) : 0 < A.pathCount u v := by
  obtain ⟨w, hw⟩ := reflTransGen_imp_exists_evalFrom h
  exact Finset.card_pos.mpr ⟨w, (mem_pathsBetween_iff hacyc u v w).mpr hw⟩

theorem inPathCount_pos {A : ADFA V α} (hacyc : A.IsAcyclic) (hsrc : A.UniqueSource) (v : V) :
    0 < A.inPathCount v :=
  pathCount_pos_of_reachable hacyc (reachable_from_start hacyc hsrc v)

theorem outPathCount_pos {A : ADFA V α} (hacyc : A.IsAcyclic) (v : V) :
    0 < A.outPathCount v := by
  obtain ⟨w, hw, hvw⟩ := exists_sink_reachable hacyc v
  have h1 : 0 < A.pathCount v w := pathCount_pos_of_reachable hacyc hvw
  have hle : A.pathCount v w ≤ A.outPathCount v :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hw
  omega

theorem pathCount_forward_rec {A : ADFA V α} (hacyc : A.IsAcyclic) {u v : V} (hne : u ≠ v) :
    A.pathCount u v =
      ∑ c : α, match A.step u c with
        | none => 0
        | some u' => A.pathCount u' v := by
  have hbi : A.pathsBetween u v =
      Finset.univ.biUnion fun c : α ↦
        match A.step u c with
        | none => ∅
        | some u' => (A.pathsBetween u' v).image fun w ↦ c :: w := by
    ext w
    rw [mem_pathsBetween_iff hacyc, Finset.mem_biUnion]
    cases w with
    | nil =>
      simp only [evalFrom_nil, Option.some.injEq, Finset.mem_univ, true_and]
      constructor
      · intro h; exact absurd h hne
      · rintro ⟨c, hc⟩
        cases hs : A.step u c with
        | none => simp [hs] at hc
        | some u' => simp [hs] at hc
    | cons c cs =>
      simp only [evalFrom_cons, Finset.mem_univ, true_and]
      constructor
      · intro h
        cases hs : A.step u c with
        | none => simp [hs] at h
        | some u' =>
          simp only [hs, Option.bind_some] at h
          refine ⟨c, ?_⟩
          simp only [hs, Finset.mem_image]
          exact ⟨cs, (mem_pathsBetween_iff hacyc u' v cs).mpr h, rfl⟩
      · rintro ⟨c', hc'⟩
        cases hs : A.step u c' with
        | none => simp [hs] at hc'
        | some u' =>
          simp only [hs, Finset.mem_image] at hc'
          obtain ⟨w', hw', hcons⟩ := hc'
          obtain ⟨rfl, rfl⟩ := List.cons.inj hcons
          rw [hs, Option.bind_some]
          exact (mem_pathsBetween_iff hacyc u' v w').mp hw'
  rw [pathCount, hbi, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun c _ ↦ ?_
    cases A.step u c with
    | none => simp
    | some u' =>
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (List.cons.inj h).2)]
      rfl
  · intro c₁ _ c₂ _ hcne
    exact Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ by
      cases h1 : A.step u c₁ with
      | none => simp [h1] at hw₁
      | some u₁ =>
        cases h2 : A.step u c₂ with
        | none => simp [h2] at hw₂
        | some u₂ =>
          simp only [h1, Finset.mem_image] at hw₁
          simp only [h2, Finset.mem_image] at hw₂
          obtain ⟨_, _, rfl⟩ := hw₁
          obtain ⟨_, _, hcons⟩ := hw₂
          exact hcne (List.cons.inj hcons).1.symm

theorem pathCount_backward_rec {A : ADFA V α} (hacyc : A.IsAcyclic) {u v : V} (hne : u ≠ v) :
    A.pathCount u v = ∑ p ∈ A.inEdges v, A.pathCount u p.1 := by
  have hbi : A.pathsBetween u v =
      (A.inEdges v).biUnion fun p ↦
        (A.pathsBetween u p.1).image fun w ↦ w ++ [p.2] := by
    ext w
    rw [mem_pathsBetween_iff hacyc, Finset.mem_biUnion]
    cases w using List.reverseRecOn with
    | nil =>
      simp only [evalFrom_nil, Option.some.injEq]
      constructor
      · intro h; exact absurd h hne
      · rintro ⟨p, _, hp⟩
        simp only [Finset.mem_image] at hp
        obtain ⟨_, _, hnil⟩ := hp
        exact absurd hnil (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
    | append_singleton init c =>
      rw [evalFrom_append_singleton]
      constructor
      · intro h
        cases hi : A.evalFrom u init with
        | none => simp [hi] at h
        | some x =>
          simp only [hi, Option.bind_some] at h
          refine ⟨(x, c), (mem_inEdges_iff A v (x, c)).mpr h, ?_⟩
          simp only [Finset.mem_image]
          exact ⟨init, (mem_pathsBetween_iff hacyc u x init).mpr hi, rfl⟩
      · rintro ⟨⟨x, c'⟩, hxc', hm⟩
        rw [mem_inEdges_iff] at hxc'
        simp only [Finset.mem_image] at hm
        obtain ⟨w', hw', happ⟩ := hm
        have hc_eq : c' = c := by
          have := congrArg List.getLast? happ
          simpa using this
        subst hc_eq
        have hw_eq : w' = init := List.append_inj_left' happ rfl
        subst hw_eq
        rw [(mem_pathsBetween_iff hacyc u x w').mp hw', Option.bind_some]
        exact hxc'
  rw [pathCount, hbi, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ List.append_inj_left' h rfl)]
    rfl
  · intro p₁ _ p₂ _ hpne
    exact Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ by
      simp only [Finset.mem_image] at hw₁ hw₂
      obtain ⟨w₁, hw₁', rfl⟩ := hw₁
      obtain ⟨w₂, hw₂', happ⟩ := hw₂
      have hc_eq : p₂.2 = p₁.2 := by
        have := congrArg List.getLast? happ
        simpa using this
      have hw_eq : w₂ = w₁ := List.append_inj_left' happ (by rw [hc_eq])
      subst hw_eq
      have he1 := (mem_pathsBetween_iff hacyc u p₁.1 w₂).mp hw₁'
      have he2 := (mem_pathsBetween_iff hacyc u p₂.1 w₂).mp hw₂'
      have hx_eq : p₁.1 = p₂.1 := Option.some.inj (he1.symm.trans he2)
      exact hpne (Prod.ext hx_eq hc_eq.symm)

theorem outPathCount_sink {A : ADFA V α} (hacyc : A.IsAcyclic) {w : V} (hw : w ∈ A.sinks) :
    A.outPathCount w = 1 := by
  unfold outPathCount
  rw [Finset.sum_eq_single w]
  · exact pathCount_self hacyc w
  · intro u _ huw
    rw [pathCount, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro s hs
    rw [mem_pathsBetween_iff hacyc] at hs
    cases s with
    | nil =>
      simp only [evalFrom_nil, Option.some.injEq] at hs
      exact huw hs.symm
    | cons c cs =>
      simp only [evalFrom_cons, (mem_sinks_iff A w).mp hw c, Option.bind_none] at hs
      simp at hs
  · intro hnw; exact absurd hw hnw

theorem outPathCount_rec {A : ADFA V α} (hacyc : A.IsAcyclic) {u : V} (hu : u ∉ A.sinks) :
    A.outPathCount u =
      ∑ c : α, match A.step u c with
        | none => 0
        | some v => A.outPathCount v := by
  unfold outPathCount
  calc ∑ w ∈ A.sinks, A.pathCount u w
      = ∑ w ∈ A.sinks, ∑ c : α, match A.step u c with
          | none => 0
          | some v => A.pathCount v w := by
        refine Finset.sum_congr rfl fun w hw ↦ ?_
        have hne : u ≠ w := fun heq ↦ hu (heq ▸ hw)
        exact pathCount_forward_rec hacyc hne
    _ = ∑ c : α, ∑ w ∈ A.sinks, match A.step u c with
          | none => 0
          | some v => A.pathCount v w := Finset.sum_comm
    _ = ∑ c : α, match A.step u c with
          | none => 0
          | some v => ∑ w ∈ A.sinks, A.pathCount v w := by
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        cases A.step u c <;> simp

theorem inPathCount_step_le {A : ADFA V α} (hacyc : A.IsAcyclic) {u v : V} {c : α}
    (h : A.step u c = some v) : A.inPathCount u ≤ A.inPathCount v := by
  by_cases huv : A.start = v
  · subst huv
    by_cases hzero : A.inPathCount u = 0
    · omega
    · obtain ⟨w, hw⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hzero)
      rw [mem_pathsBetween_iff hacyc] at hw
      have hreach : Relation.ReflTransGen A.adj A.start u := evalFrom_imp_reflTransGen hw
      exact absurd (Relation.TransGen.tail' hreach ⟨c, h⟩) (hacyc A.start)
  · rw [inPathCount, inPathCount, pathCount_backward_rec hacyc huv]
    exact Finset.single_le_sum (f := fun p : V × α ↦ A.pathCount A.start p.1)
      (fun _ _ ↦ Nat.zero_le _) ((mem_inEdges_iff A v (u, c)).mpr h)

theorem inPathCount_mono {A : ADFA V α} (hacyc : A.IsAcyclic) {u v : V}
    (h : Relation.ReflTransGen A.adj u v) : A.inPathCount u ≤ A.inPathCount v := by
  induction h with
  | refl => exact le_refl _
  | tail _ hstep ih =>
    obtain ⟨c, hc⟩ := hstep
    exact ih.trans (inPathCount_step_le hacyc hc)

theorem outPathCount_step_le {A : ADFA V α} (hacyc : A.IsAcyclic) {u v : V} {c : α}
    (h : A.step u c = some v) : A.outPathCount v ≤ A.outPathCount u := by
  have hu : u ∉ A.sinks := by
    rw [mem_sinks_iff]
    push Not
    exact ⟨c, by simp [h]⟩
  rw [outPathCount_rec hacyc hu]
  have hle : (match A.step u c with | none => 0 | some x => A.outPathCount x) ≤
      ∑ a : α, match A.step u a with | none => 0 | some x => A.outPathCount x :=
    Finset.single_le_sum
      (f := fun a : α ↦ match A.step u a with | none => 0 | some x => A.outPathCount x)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ c)
  rw [h] at hle
  exact hle

theorem outPathCount_anti {A : ADFA V α} (hacyc : A.IsAcyclic) {u v : V}
    (h : Relation.ReflTransGen A.adj u v) : A.outPathCount v ≤ A.outPathCount u := by
  induction h with
  | refl => exact le_refl _
  | tail _ hstep ih =>
    obtain ⟨c, hc⟩ := hstep
    exact (outPathCount_step_le hacyc hc).trans ih

/-- Every path from `r` to `v` paired with a path from `v` to a sink yields a unique path from
`r` to `W`, giving `π(r, v) * π(v, W) ≤ π(r, W)`. -/
theorem inPathCount_mul_outPathCount_le {A : ADFA V α} (hacyc : A.IsAcyclic) (v : V) :
    A.inPathCount v * A.outPathCount v ≤ A.outPathCount A.start := by
  let S_v : Finset (List α) := A.sinks.biUnion fun w ↦ A.pathsBetween v w
  let S_r : Finset (List α) := A.sinks.biUnion fun w ↦ A.pathsBetween A.start w
  have hdisj : ∀ (u : V), (A.sinks : Set V).PairwiseDisjoint (fun w ↦ A.pathsBetween u w) := by
    intro u w₁ _ w₂ _ hne
    exact Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ by
      have e1 := (mem_pathsBetween_iff hacyc u w₁ p).mp hp₁
      have e2 := (mem_pathsBetween_iff hacyc u w₂ p).mp hp₂
      exact hne (Option.some.inj (e1.symm.trans e2))
  have hSv_card : S_v.card = A.outPathCount v := by
    rw [Finset.card_biUnion (hdisj v)]
    rfl
  have hSr_card : S_r.card = A.outPathCount A.start := by
    rw [Finset.card_biUnion (hdisj A.start)]
    rfl
  rw [← hSv_card, ← hSr_card, inPathCount, pathCount, ← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun pq : List α × List α ↦ pq.1 ++ pq.2) ?_ ?_
  · rintro ⟨p, q⟩ hpq
    rw [Finset.mem_coe, Finset.mem_product] at hpq
    have hp := (mem_pathsBetween_iff hacyc A.start v p).mp hpq.1
    obtain ⟨w, hw, hq⟩ := Finset.mem_biUnion.mp hpq.2
    have hq' := (mem_pathsBetween_iff hacyc v w q).mp hq
    rw [Finset.mem_coe]
    refine Finset.mem_biUnion.mpr ⟨w, hw, (mem_pathsBetween_iff hacyc A.start w (p ++ q)).mpr ?_⟩
    rw [evalFrom_append, hp, Option.bind_some, hq']
  · rintro ⟨p₁, q₁⟩ h₁ ⟨p₂, q₂⟩ h₂ happ
    rw [Finset.mem_coe, Finset.mem_product] at h₁ h₂
    have hp₁ := (mem_pathsBetween_iff hacyc A.start v p₁).mp h₁.1
    have hp₂ := (mem_pathsBetween_iff hacyc A.start v p₂).mp h₂.1
    have hlen : p₁.length = p₂.length := by
      by_contra hne
      have hlt : p₁.length < p₂.length ∨ p₂.length < p₁.length := by omega
      have hcyc : ∀ (a b c d : List α), a ++ b = c ++ d → a.length < c.length →
          A.evalFrom A.start a = some v → A.evalFrom A.start c = some v → False := by
        intro a b c d heq hab ha hc
        have hpref : c.take a.length = a := by
          have := congrArg (List.take a.length) heq
          rw [List.take_left, List.take_append_of_le_length (Nat.le_of_lt hab)] at this
          exact this.symm
        let mid := c.drop a.length
        have hmid_ne : mid ≠ [] := by
          intro hnil
          have hlen' : mid.length = 0 := by simp [hnil]
          simp only [mid, List.length_drop] at hlen'
          omega
        have hsplit : c = a ++ mid := by
          rw [← hpref]
          exact (List.take_append_drop a.length c).symm
        rw [hsplit, evalFrom_append, ha, Option.bind_some] at hc
        exact hacyc v (evalFrom_imp_transGen hmid_ne hc)
      rcases hlt with h1 | h2
      · exact hcyc p₁ q₁ p₂ q₂ happ h1 hp₁ hp₂
      · exact hcyc p₂ q₂ p₁ q₁ happ.symm h2 hp₂ hp₁
    have hp_eq : p₁ = p₂ := by
      have := congrArg (List.take p₁.length) happ
      simpa [hlen] using this
    subst hp_eq
    have hq_eq : q₁ = q₂ := List.append_cancel_left happ
    subst hq_eq
    rfl

theorem inPathCount_le_outPathCount_start {A : ADFA V α} (hacyc : A.IsAcyclic) (v : V) :
    A.inPathCount v ≤ A.outPathCount A.start := by
  have h1 := inPathCount_mul_outPathCount_le hacyc v
  have h2 := outPathCount_pos hacyc v
  nlinarith

theorem outPathCount_le_outPathCount_start {A : ADFA V α} (hacyc : A.IsAcyclic)
    (hsrc : A.UniqueSource) (v : V) : A.outPathCount v ≤ A.outPathCount A.start :=
  outPathCount_anti hacyc (reachable_from_start hacyc hsrc v)

/-- For a well-formed `$`-terminated ADFA, `π(r, W) = k = |S|`. -/
theorem outPathCount_start_eq_languageCard {A : ADFA V α} {endSym : α} (hwf : A.IsWellFormed)
    (hend : A.EndSymTerminated endSym) : A.outPathCount A.start = A.languageCard := by
  have hacc := accept_eq_sinks hwf hend
  have hdisj : (A.sinks : Set V).PairwiseDisjoint (fun w ↦ A.pathsBetween A.start w) := by
    intro w₁ _ w₂ _ hne
    exact Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ by
      have e1 := (mem_pathsBetween_iff hwf.acyclic A.start w₁ p).mp hp₁
      have e2 := (mem_pathsBetween_iff hwf.acyclic A.start w₂ p).mp hp₂
      exact hne (Option.some.inj (e1.symm.trans e2))
  have heq : A.languageFinset = A.sinks.biUnion fun w ↦ A.pathsBetween A.start w := by
    ext p
    rw [mem_languageFinset_iff hwf.acyclic, mem_toDFA_accepts_iff, hacc, Finset.mem_biUnion]
    constructor
    · rintro ⟨w, hw, hp⟩
      exact ⟨w, hw, (mem_pathsBetween_iff hwf.acyclic A.start w p).mpr hp⟩
    · rintro ⟨w, hw, hp⟩
      exact ⟨w, hw, (mem_pathsBetween_iff hwf.acyclic A.start w p).mp hp⟩
  rw [languageCard, heq, Finset.card_biUnion hdisj]
  rfl

theorem languageCard_pos {A : ADFA V α} {endSym : α} (hwf : A.IsWellFormed)
    (hend : A.EndSymTerminated endSym) : 0 < A.languageCard := by
  rw [← outPathCount_start_eq_languageCard hwf hend]
  exact outPathCount_pos hwf.acyclic A.start

/-! ## Topological Source-Peeling Inequality and Lemma 4 (`lem:PADFA:bound_deg`) -/

/-- Source vertices inside an induced subset `S ⊆ V`: vertices with no incoming edge from `S`. -/
private def subSources (A : ADFA V α) (S : Finset V) : Finset V :=
  S.filter fun v ↦ ∀ u ∈ S, ∀ c : α, A.step u c ≠ some v

/-- Edges originating inside `S`. -/
private def subEdges (A : ADFA V α) (S : Finset V) : Finset (V × α) :=
  A.edges.filter fun p ↦ p.1 ∈ S

/-- Core topological source-peeling inequality for any downward-closed subset `S ⊆ V` of a finite
acyclic ADFA: `∑_{s ∈ R(S)} π(s, W) + |S| ≥ |E(S)| + |R(S)| + |W ∩ S|`. -/
private theorem sub_source_peeling_ineq {A : ADFA V α} (hacyc : A.IsAcyclic) :
    ∀ (n : ℕ) (S : Finset V), S.card = n →
      (∀ u ∈ S, ∀ (c : α) (v : V), A.step u c = some v → v ∈ S) →
      (A.subEdges S).card + (A.subSources S).card + (A.sinks ∩ S).card ≤
        ∑ s ∈ A.subSources S, A.outPathCount s + S.card := by
  intro n
  induction n with
  | zero =>
    intro S hcard _
    rw [Finset.card_eq_zero] at hcard
    subst hcard
    simp [subEdges, subSources]
  | succ n ih =>
    intro S hcard hclosed
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨s, hsS, hsmin⟩ := exists_source_in_subset hacyc hSne
    have hs_src : s ∈ A.subSources S := Finset.mem_filter.mpr ⟨hsS, hsmin⟩
    let S' := S.erase s
    have hS'_card : S'.card = n := by
      rw [Finset.card_erase_of_mem hsS, hcard]
      omega
    have hS'_closed : ∀ u ∈ S', ∀ (c : α) (v : V), A.step u c = some v → v ∈ S' := by
      intro u hu c v huv
      have huS : u ∈ S := Finset.mem_of_mem_erase hu
      have hvS : v ∈ S := hclosed u huS c v huv
      refine Finset.mem_erase.mpr ⟨?_, hvS⟩
      intro hvs
      subst hvs
      exact hsmin u huS c huv
    have hIH := ih S' hS'_card hS'_closed
    have hE_split : (A.subEdges S).card = (A.subEdges S').card + A.outDeg s := by
      have hunion : A.subEdges S = A.subEdges S' ∪
          (A.outEdges s).image fun c ↦ (s, c) := by
        ext ⟨u, c⟩
        simp only [subEdges, edges, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_union, Finset.mem_image, outEdges, S', Finset.mem_erase, Prod.mk.injEq]
        constructor
        · rintro ⟨hstep, huS⟩
          by_cases hus : u = s
          · right; exact ⟨c, by rwa [← hus], hus.symm, rfl⟩
          · left; exact ⟨hstep, hus, huS⟩
        · rintro (⟨hstep, _, huS⟩ | ⟨c', hc', rfl, rfl⟩)
          · exact ⟨hstep, huS⟩
          · exact ⟨hc', hsS⟩
      have hdisj : Disjoint (A.subEdges S') ((A.outEdges s).image fun c ↦ (s, c)) := by
        rw [Finset.disjoint_left]
        intro ⟨u, c⟩ h1 h2
        simp only [subEdges, Finset.mem_filter, S', Finset.mem_erase] at h1
        obtain ⟨_, _, hpair⟩ := Finset.mem_image.mp h2
        exact h1.2.1 (Prod.mk.inj hpair).1.symm
      rw [hunion, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2), outDeg]
    by_cases hs_sink : s ∈ A.sinks
    · have hdeg0 : A.outDeg s = 0 := (Finset.mem_filter.mp hs_sink).2
      have hR_eq : A.subSources S' = (A.subSources S).erase s := by
        ext v
        simp only [subSources, Finset.mem_filter, Finset.mem_erase, S']
        constructor
        · rintro ⟨⟨hvs, hvS⟩, hno⟩
          refine ⟨hvs, hvS, fun u huS c huc ↦ ?_⟩
          by_cases hus : u = s
          · subst hus
            rw [(mem_sinks_iff A u).mp hs_sink c] at huc
            simp at huc
          · exact hno u ⟨hus, huS⟩ c huc
        · rintro ⟨hvs, hvS, hno⟩
          exact ⟨⟨hvs, hvS⟩, fun u huS' c huc ↦ hno u huS'.2 c huc⟩
      have hW_eq : A.sinks ∩ S' = (A.sinks ∩ S).erase s := by
        ext v; simp [S', and_left_comm]
      have hR_card : (A.subSources S).card = (A.subSources S').card + 1 := by
        rw [hR_eq, Finset.card_erase_of_mem hs_src]
        have := Finset.card_pos.mpr ⟨s, hs_src⟩
        omega
      have hW_card : (A.sinks ∩ S).card = (A.sinks ∩ S').card + 1 := by
        have hsWS : s ∈ A.sinks ∩ S := Finset.mem_inter.mpr ⟨hs_sink, hsS⟩
        rw [hW_eq, Finset.card_erase_of_mem hsWS]
        have := Finset.card_pos.mpr ⟨s, hsWS⟩
        omega
      have hsum : ∑ x ∈ A.subSources S, A.outPathCount x =
          ∑ x ∈ A.subSources S', A.outPathCount x + 1 := by
        rw [← Finset.add_sum_erase _ _ hs_src, ← hR_eq, outPathCount_sink hacyc hs_sink]
        omega
      omega
    · have hW_eq : A.sinks ∩ S = A.sinks ∩ S' := by
        ext v
        simp only [Finset.mem_inter, S', Finset.mem_erase]
        constructor
        · rintro ⟨hvw, hvS⟩
          refine ⟨hvw, ?_, hvS⟩
          intro hvs
          exact hs_sink (hvs ▸ hvw)
        · rintro ⟨hvw, _, hvS⟩
          exact ⟨hvw, hvS⟩
      let N : Finset V := (A.subSources S').filter fun v ↦ v ∉ A.subSources S
      have hR_sub : (A.subSources S).erase s ⊆ A.subSources S' := by
        intro v hv
        rw [Finset.mem_erase] at hv
        simp only [subSources, Finset.mem_filter, S', Finset.mem_erase] at hv ⊢
        exact ⟨⟨hv.1, hv.2.1⟩, fun u hu c huc ↦ hv.2.2 u hu.2 c huc⟩
      have hR_union : A.subSources S' = (A.subSources S).erase s ∪ N := by
        ext v
        simp only [Finset.mem_union, Finset.mem_erase, N, Finset.mem_filter]
        constructor
        · intro hv
          by_cases hmem : v ∈ A.subSources S
          · left
            have hvs : v ≠ s := (Finset.mem_erase.mp (Finset.mem_filter.mp hv).1).1
            exact ⟨hvs, hmem⟩
          · right
            exact ⟨hv, hmem⟩
        · rintro (⟨hvs, hmem⟩ | ⟨hv, _⟩)
          · exact hR_sub (Finset.mem_erase.mpr ⟨hvs, hmem⟩)
          · exact hv
      have hR_disj : Disjoint ((A.subSources S).erase s) N := by
        rw [Finset.disjoint_left]
        intro v h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_of_mem_erase h1)
      have hR_card : (A.subSources S').card + 1 = (A.subSources S).card + N.card := by
        rw [hR_union, Finset.card_union_of_disjoint hR_disj, Finset.card_erase_of_mem hs_src]
        have := Finset.card_pos.mpr ⟨s, hs_src⟩
        omega
      have hN_has_edge : ∀ v ∈ N, ∃ c ∈ A.outEdges s, A.step s c = some v := by
        intro v hv
        obtain ⟨hvS', hvnot⟩ := Finset.mem_filter.mp hv
        have hvS : v ∈ S := Finset.mem_of_mem_erase (Finset.mem_filter.mp hvS').1
        have hnoS' := (Finset.mem_filter.mp hvS').2
        simp only [subSources, Finset.mem_filter, hvS, true_and, not_forall, not_not] at hvnot
        obtain ⟨u, huS, c, huc⟩ := hvnot
        by_cases hus : u = s
        · subst hus
          exact ⟨c, (mem_outEdges_iff A u c).mpr (by simp [huc]), huc⟩
        · exact absurd huc (hnoS' u (Finset.mem_erase.mpr ⟨hus, huS⟩) c)
      let pickEdge : {x // x ∈ N} → α := fun v ↦ (hN_has_edge v.1 v.2).choose
      have hpick_mem : ∀ v : {x // x ∈ N}, pickEdge v ∈ A.outEdges s :=
        fun v ↦ (hN_has_edge v.1 v.2).choose_spec.1
      have hpick_step : ∀ v : {x // x ∈ N}, A.step s (pickEdge v) = some v.1 :=
        fun v ↦ (hN_has_edge v.1 v.2).choose_spec.2
      have hpick_inj : Function.Injective pickEdge := by
        intro v₁ v₂ heq
        have e1 := hpick_step v₁
        have e2 := hpick_step v₂
        rw [heq] at e1
        exact Subtype.ext (Option.some.inj (e1.symm.trans e2))
      let picked : Finset α := N.attach.image pickEdge
      have hpicked_sub : picked ⊆ A.outEdges s := by
        intro c hc
        obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hc
        exact hpick_mem v
      have hpicked_card : picked.card = N.card := by
        rw [Finset.card_image_of_injective _ hpick_inj, Finset.card_attach]
      have hpi_s : A.outPathCount s =
          ∑ c ∈ A.outEdges s, match A.step s c with
            | none => 0
            | some v => A.outPathCount v := by
        rw [outPathCount_rec hacyc hs_sink]
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun c _ hnot ↦ ?_
        rw [mem_outEdges_iff, Option.isSome_iff_ne_none, not_not] at hnot
        simp [hnot]
      have hpi_split : A.outPathCount s =
          (∑ c ∈ picked, match A.step s c with | none => 0 | some v => A.outPathCount v) +
          (∑ c ∈ A.outEdges s \ picked,
            match A.step s c with | none => 0 | some v => A.outPathCount v) := by
        rw [hpi_s, ← Finset.sum_union Finset.disjoint_sdiff,
          Finset.union_sdiff_of_subset hpicked_sub]
      have hpicked_sum :
          (∑ c ∈ picked, match A.step s c with | none => 0 | some v => A.outPathCount v) =
          ∑ v ∈ N, A.outPathCount v := by
        rw [Finset.sum_image (fun a _ b _ h ↦ hpick_inj h)]
        trans ∑ v ∈ N.attach, A.outPathCount v.1
        · refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [hpick_step v]
        · exact Finset.sum_attach N A.outPathCount
      have hrest_ge : (A.outEdges s \ picked).card ≤
          ∑ c ∈ A.outEdges s \ picked,
            match A.step s c with | none => 0 | some v => A.outPathCount v := by
        calc (A.outEdges s \ picked).card
            = ∑ _c ∈ A.outEdges s \ picked, 1 := by simp
          _ ≤ ∑ c ∈ A.outEdges s \ picked,
                match A.step s c with | none => 0 | some v => A.outPathCount v := by
              refine Finset.sum_le_sum fun c hc ↦ ?_
              have hc_out : c ∈ A.outEdges s := (Finset.mem_sdiff.mp hc).1
              rw [mem_outEdges_iff, Option.isSome_iff_exists] at hc_out
              obtain ⟨v, hv⟩ := hc_out
              rw [hv]
              exact outPathCount_pos hacyc v
      have hrest_card : (A.outEdges s \ picked).card + N.card = A.outDeg s := by
        rw [← hpicked_card, Finset.card_sdiff_add_card_eq_card hpicked_sub, outDeg]
      have hsum_R : ∑ x ∈ A.subSources S', A.outPathCount x + A.outDeg s ≤
          ∑ x ∈ A.subSources S, A.outPathCount x + N.card := by
        rw [hR_union, Finset.sum_union hR_disj, ← Finset.add_sum_erase _ _ hs_src]
        omega
      rw [hW_eq]
      omega

/-- General DAG path-count inequality: for any finite acyclic ADFA,
`∑_{s ∈ sources} π(s, W) + |V| ≥ |E| + |sources| + |W|`. -/
theorem sum_sources_outPathCount_add_card_ge {A : ADFA V α} (hacyc : A.IsAcyclic) :
    A.edges.card + A.sources.card + A.sinks.card ≤
      ∑ s ∈ A.sources, A.outPathCount s + Fintype.card V := by
  have h := sub_source_peeling_ineq hacyc (Fintype.card V) Finset.univ Finset.card_univ
    (fun _ _ _ _ _ ↦ Finset.mem_univ _)
  have hE : A.subEdges Finset.univ = A.edges := by
    ext p; simp [subEdges]
  have hR : A.subSources Finset.univ = A.sources := by
    ext v
    simp only [subSources, Finset.mem_filter, Finset.mem_univ, true_and, mem_sources_iff,
      forall_true_left]
  have hW : A.sinks ∩ Finset.univ = A.sinks := Finset.inter_univ _
  simpa only [hE, hR, hW, Finset.card_univ] using h

/-- For any finite acyclic ADFA with unique source `r`, `|E| + |W| + 1 ≤ π(r, W) + |V|`. -/
theorem edges_card_add_sinks_le {A : ADFA V α} (hacyc : A.IsAcyclic) (hsrc : A.UniqueSource) :
    A.edges.card + A.sinks.card + 1 ≤ A.outPathCount A.start + Fintype.card V := by
  have hsrc_eq : A.sources = {A.start} := by
    ext v
    simp only [sources, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact hsrc v
  have h := sum_sources_outPathCount_add_card_ge hacyc
  rw [hsrc_eq, Finset.card_singleton, Finset.sum_singleton] at h
  omega

/-- Vertices of out-degree at least `2` (`V_{o,2}` in Section 3.2). -/
def highOutDegVertices (A : ADFA V α) : Finset V :=
  Finset.univ.filter fun v ↦ 2 ≤ A.outDeg v

omit [DecidableEq V] [DecidableEq α] in
theorem mem_highOutDegVertices_iff (A : ADFA V α) (v : V) :
    v ∈ A.highOutDegVertices ↔ 2 ≤ A.outDeg v := by
  simp [highOutDegVertices]

/-- Vertices of in-degree at least `2` (`V_{i,2}` in Section 3.2). -/
def highInDegVertices (A : ADFA V α) : Finset V :=
  Finset.univ.filter fun v ↦ 2 ≤ A.inDeg v

omit [DecidableEq α] in
theorem mem_highInDegVertices_iff (A : ADFA V α) (v : V) :
    v ∈ A.highInDegVertices ↔ 2 ≤ A.inDeg v := by
  simp [highInDegVertices]

/-- Bound on `d_o(V_{o,2})`: `∑_{v ∈ V_{o,2}} d_o(v) ≤ 2 (π(r, W) - 1) < 2 π(r, W)`. -/
theorem sum_outDeg_highOutDegVertices_le {A : ADFA V α} (hacyc : A.IsAcyclic)
    (hsrc : A.UniqueSource) :
    ∑ v ∈ A.highOutDegVertices, A.outDeg v ≤ 2 * (A.outPathCount A.start - 1) := by
  have hpos : 1 ≤ A.outPathCount A.start := outPathCount_pos hacyc A.start
  have hmain := edges_card_add_sinks_le hacyc hsrc
  have hstep1 : ∑ v ∈ A.highOutDegVertices, A.outDeg v ≤
      2 * ∑ v ∈ A.highOutDegVertices, (A.outDeg v - 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v hv ↦ ?_
    have hge : 2 ≤ A.outDeg v := (Finset.mem_filter.mp hv).2
    omega
  have hsub : A.highOutDegVertices ⊆ Finset.univ \ A.sinks := by
    intro v hv
    have hge : 2 ≤ A.outDeg v := (Finset.mem_filter.mp hv).2
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ v, fun hsink ↦ ?_⟩
    have h0 : A.outDeg v = 0 := (Finset.mem_filter.mp hsink).2
    omega
  have hsum_eq : ∑ v ∈ A.highOutDegVertices, (A.outDeg v - 1) =
      ∑ v ∈ Finset.univ \ A.sinks, (A.outDeg v - 1) := by
    refine Finset.sum_subset hsub fun v hv hnot ↦ ?_
    have hnsink : v ∉ A.sinks := (Finset.mem_sdiff.mp hv).2
    have hne0 : A.outDeg v ≠ 0 := by
      intro h0
      exact hnsink (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h0⟩)
    simp only [highOutDegVertices, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
    omega
  have hsum_nsink : ∑ v ∈ Finset.univ \ A.sinks, (A.outDeg v - 1) + (Finset.univ \ A.sinks).card =
      A.edges.card := by
    have h1 : ∑ v ∈ Finset.univ \ A.sinks, (A.outDeg v - 1) + (Finset.univ \ A.sinks).card =
        ∑ v ∈ Finset.univ \ A.sinks, A.outDeg v := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hnsink : v ∉ A.sinks := (Finset.mem_sdiff.mp hv).2
      have hne0 : A.outDeg v ≠ 0 := fun h0 ↦ hnsink (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h0⟩)
      omega
    have h2 : ∑ v ∈ Finset.univ \ A.sinks, A.outDeg v = A.edges.card := by
      rw [← sum_outDeg_eq_edges_card]
      refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv ↦ ?_
      rw [Finset.mem_sdiff, not_and, not_not] at hv
      exact (Finset.mem_filter.mp (hv (Finset.mem_univ v))).2
    rw [h1, h2]
  have hcard_nsink : (Finset.univ \ A.sinks).card + A.sinks.card = Fintype.card V := by
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ]
  omega

/-- Bound on `d_i(V_{i,2})`: `∑_{v ∈ V_{i,2}} d_i(v) ≤ 2 (π(r, W) - 1) < 2 π(r, W)`. -/
theorem sum_inDeg_highInDegVertices_le {A : ADFA V α} (hacyc : A.IsAcyclic)
    (hsrc : A.UniqueSource) :
    ∑ v ∈ A.highInDegVertices, A.inDeg v ≤ 2 * (A.outPathCount A.start - 1) := by
  have hpos : 1 ≤ A.outPathCount A.start := outPathCount_pos hacyc A.start
  have hsinks_pos : 1 ≤ A.sinks.card := by
    obtain ⟨w, hw, _⟩ := exists_sink_reachable hacyc A.start
    exact Finset.card_pos.mpr ⟨w, hw⟩
  have hmain := edges_card_add_sinks_le hacyc hsrc
  have hstep1 : ∑ v ∈ A.highInDegVertices, A.inDeg v ≤
      2 * ∑ v ∈ A.highInDegVertices, (A.inDeg v - 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v hv ↦ ?_
    have hge : 2 ≤ A.inDeg v := (Finset.mem_filter.mp hv).2
    omega
  have hsub : A.highInDegVertices ⊆ Finset.univ.erase A.start := by
    intro v hv
    have hge : 2 ≤ A.inDeg v := (Finset.mem_filter.mp hv).2
    rw [Finset.mem_erase]
    refine ⟨fun hvs ↦ ?_, Finset.mem_univ v⟩
    have h0 : A.inDeg v = 0 := (hsrc v).mpr hvs
    omega
  have hsum_eq : ∑ v ∈ A.highInDegVertices, (A.inDeg v - 1) =
      ∑ v ∈ Finset.univ.erase A.start, (A.inDeg v - 1) := by
    refine Finset.sum_subset hsub fun v hv hnot ↦ ?_
    have hne : v ≠ A.start := (Finset.mem_erase.mp hv).1
    have hne0 : A.inDeg v ≠ 0 := fun h0 ↦ hne ((hsrc v).mp h0)
    simp only [highInDegVertices, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
    omega
  have hsum_nsrc : ∑ v ∈ Finset.univ.erase A.start, (A.inDeg v - 1) +
      (Finset.univ.erase A.start).card = A.edges.card := by
    have h1 : ∑ v ∈ Finset.univ.erase A.start, (A.inDeg v - 1) +
        (Finset.univ.erase A.start).card = ∑ v ∈ Finset.univ.erase A.start, A.inDeg v := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hne : v ≠ A.start := (Finset.mem_erase.mp hv).1
      have hne0 : A.inDeg v ≠ 0 := fun h0 ↦ hne ((hsrc v).mp h0)
      omega
    have h2 : ∑ v ∈ Finset.univ.erase A.start, A.inDeg v = A.edges.card := by
      rw [← sum_inDeg_eq_edges_card]
      refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv ↦ ?_
      rw [Finset.mem_erase, not_and] at hv
      have hvs : v = A.start := by
        by_contra hne
        exact hv hne (Finset.mem_univ v)
      exact (hsrc v).mpr hvs
    rw [h1, h2]
  have hcard_nsrc : (Finset.univ.erase A.start).card + 1 = Fintype.card V := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ A.start), Finset.card_univ]
    have hV : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨A.start⟩
    omega
  omega

/-- **Lemma 4 (`lem:PADFA:bound_deg`, `main.tex:722-739`)**: For any well-formed `$`-terminated ADFA
(in particular, any minADFA) accepting `k = A.languageCard` strings, both `d_o(V_{o,2})` and
`d_i(V_{i,2})` are bounded by `2k` (in fact `≤ 2(k - 1)`). -/
theorem lemma4_bound_deg {A : ADFA V α} {endSym : α} (hwf : A.IsWellFormed)
    (hend : A.EndSymTerminated endSym) :
    (∑ v ∈ A.highOutDegVertices, A.outDeg v) ≤ 2 * A.languageCard ∧
    (∑ v ∈ A.highInDegVertices, A.inDeg v) ≤ 2 * A.languageCard := by
  have hk := outPathCount_start_eq_languageCard hwf hend
  have h1 := sum_outDeg_highOutDegVertices_le hwf.acyclic hwf.uniqueSource
  have h2 := sum_inDeg_highInDegVertices_le hwf.acyclic hwf.uniqueSource
  omega

end PathCounts

end ADFA

end Papers.arxiv_2410_07602
