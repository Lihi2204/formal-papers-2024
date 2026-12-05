module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Skachkov, Denis Ponomaryov, Yuri
   Dorn, Alexander Demin, "Learning-Augmented Online Caching: New Upper Bounds",
   arXiv:2410.01760, https://arxiv.org/abs/2410.01760. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_01760.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

/-!
# Eviction Graphs, Belady Optimality, and First `BlindOracle` Bound

Formalizes the first half of Section 6 (`Sect:EvictionGraph`) of Skachkov, Ponomaryov, Dorn,
and Demin, *Learning-Augmented Online Caching: New Upper Bounds* (`arXiv:2410.01760`):

* `Lemma_LeftRightError` (Lemma 6.1): `η⁻(i) + η⁺(j) ≥ ν(i) - ν(j)` whenever `BlindOracle`
  evicts `j` while a better candidate `i` (`ν(i) > ν(j)`) is in the cache.
* `Lemma_ErrorGraphForest` (Lemma 6.2): every eviction graph `H_Q` is an oriented forest
  (acyclic and in-degree at most `1`).
* `Lemma_EdgeProperties` (Lemma 6.3): every target `j` of an edge `(i, j)` in `H_Q` satisfies
  `ν(j) < T` (1-based `≤ T`), so distinct outgoing edges from `i` have distinct `ν`-values.
* `Lemma_ErrorGraphExistence` (Lemma 6.4): for any execution `Q` and any reference execution `A`
  (in particular Belady), there exists an eviction graph `H_Q` with `OBJ_Q ≤ OBJ_A + |E|`, built
  via the bipartite matching `X(t)` (reused in `ColoredEvictionGraph.lean`).
* Belady's optimality theorem (`belady_optimal` and `opt_le_scheduleCost`): immediate corollary
  of `Lemma_ErrorGraphExistence`, proving `OPT ≤ OBJ_Q` for all feasible executions and all valid
  offline schedules of `Cslib.DataStructure.Paging.problem α k`.
* `Cor_1` (Corollary 6.5): for `BlindOracle`, `OBJ_B ≤ OPT + η`.

## Main definitions

* `Papers.arxiv_2410_01760.Triggers`, `IsChain`, `NonOverlapping`: chain and non-overlap
  predicates on evictions.
* `Papers.arxiv_2410_01760.IsOptimalEviction`, `IsMistake`, `EvictionGraph`: mistakes and
  eviction graphs `H_Q`.
* `Papers.arxiv_2410_01760.BipartiteMatching`, `matchingSeq`, `matchingStepAt`: the step-by-step
  bipartite matching `X(t)` between `optTr` and `tr` used in Lemmas 6.4, 6.6, and 6.8.

## Main results

* `lemma_leftRightError`, `lemma_errorGraphForest`, `lemma_edgeProperties`,
  `lemma_errorGraphExistence`, `belady_optimal`, `opt_le_scheduleCost`, `cor_1`.
-/

public section

namespace Papers.arxiv_2410_01760

open Cslib.DataStructure.Online Cslib.DataStructure.Paging

section EvictionConcepts

variable {α : Type*} [DecidableEq α] {k T : ℕ} {σ : Fin T → α}

/-- The eviction of page `σ i` triggers the eviction of page `σ j` when `i` is evicted at some
step, its next request `t' = ν(i)` lies in `[0, T)`, and processing `σ t'` evicts `j`. -/
@[expose] def Triggers (tr : CacheTrace k σ) (i j : Fin T) : Prop :=
  (∃ t : Fin T, tr.evicted t = some i) ∧
    ∃ hlt : nextReq σ i < T, tr.evicted ⟨nextReq σ i, hlt⟩ = some j

/-- A tuple `s : Fin d → Fin T` is a chain if each eviction triggers the next. -/
@[expose] def IsChain (tr : CacheTrace k σ) {d : ℕ} (s : Fin d → Fin T) : Prop :=
  ∀ r : ℕ, (hr : r + 1 < d) → Triggers tr (s ⟨r, by omega⟩) (s ⟨r + 1, hr⟩)

/-- Evictions of `σ i` (at `t₁`) and `σ j` (at `t₂`) do not overlap when `t₁ < t₂` implies
`ν(i) ≤ t₂` (and symmetrically when `t₂ < t₁`). -/
@[expose] def NonOverlapping (tr : CacheTrace k σ) (i j : Fin T) : Prop :=
  ∀ t₁ t₂ : Fin T, tr.evicted t₁ = some i → tr.evicted t₂ = some j →
    (t₁ < t₂ → nextReq σ i ≤ t₂.val) ∧ (t₂ < t₁ → nextReq σ j ≤ t₁.val)

/-- Evicting `j` at step `t` is optimal if no cached index `i` has strictly larger `nextReq`. -/
@[expose] def IsOptimalEviction (tr : CacheTrace k σ) (t j : Fin T) : Prop :=
  tr.evicted t = some j ∧ ∀ i ∈ tr.idxSet t.castSucc, nextReq σ i ≤ nextReq σ j

/-- Algorithm `tr` makes a mistake at step `t` by evicting `j` if some cached index `i` has
strictly larger `nextReq`. -/
@[expose] def IsMistake (tr : CacheTrace k σ) (t j : Fin T) : Prop :=
  tr.evicted t = some j ∧ ∃ i ∈ tr.idxSet t.castSucc, nextReq σ j < nextReq σ i

/-- **Lemma 6.1 (`Lemma_LeftRightError`)**:
If `BlindOracle` evicts `σ j` while `σ i` is in the cache with `ν(i) > ν(j)`, then
`η⁻(i) + η⁺(j) ≥ ν(i) - ν(j)`. -/
theorem lemma_leftRightError {ω : Fin T → ℝ} {tr : CacheTrace k σ} (hB : IsBlindOracle ω tr)
    {t i j : Fin T} (hev : tr.evicted t = some j) (hi : i ∈ tr.idxSet t.castSucc)
    (_hbetter : nextReq σ j < nextReq σ i) :
    (nextReq σ i : ℝ) - (nextReq σ j : ℝ) ≤ leftLoss σ ω i + rightLoss σ ω j := by
  have hω : ω i ≤ ω j := hB.le hev hi
  have hl := sub_le_leftLoss σ ω i
  have hr := sub_le_rightLoss σ ω j
  linarith

/-- An oriented eviction graph `H_Q` on vertex set `Fin T` for execution `tr`:
* Every directed edge `(i, j)` witnesses a mistake where `tr` evicted `j` while `i` was resident
  with `ν(i) > ν(j)`.
* Each mistake (equivalently each target vertex `j`, since every index is evicted at most once)
  induces at most one incoming edge. -/
@[ext]
structure EvictionGraph (tr : CacheTrace k σ) where
  /-- Set of directed edges `(i, j)`. -/
  edges : Finset (Fin T × Fin T)
  /-- Each edge `(i, j)` witnesses a mistake evicting `j` while `i` was resident with
  `ν(i) > ν(j)`. -/
  edge_valid : ∀ e ∈ edges,
    ∃ t : Fin T, tr.evicted t = some e.2 ∧ e.1 ∈ tr.idxSet t.castSucc ∧
      nextReq σ e.2 < nextReq σ e.1
  /-- Each vertex `j` has in-degree at most `1`. -/
  inDegree_le_one : ∀ i₁ i₂ j : Fin T, (i₁, j) ∈ edges → (i₂, j) ∈ edges → i₁ = i₂

namespace EvictionGraph

variable {tr : CacheTrace k σ} (H : EvictionGraph tr)

/-- Outgoing edge targets of vertex `i` in `H`. -/
def outNeighbors (i : Fin T) : Finset (Fin T) :=
  (H.edges.filter (fun e ↦ e.1 = i)).image Prod.snd

/-- Incoming edge sources of vertex `j` in `H`. -/
def inNeighbors (j : Fin T) : Finset (Fin T) :=
  (H.edges.filter (fun e ↦ e.2 = j)).image Prod.fst

theorem mem_outNeighbors_iff {i j : Fin T} : j ∈ H.outNeighbors i ↔ (i, j) ∈ H.edges := by
  simp only [outNeighbors, Finset.mem_image, Finset.mem_filter, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨hab, rfl⟩, rfl⟩
    exact hab
  · intro h
    exact ⟨i, j, ⟨h, rfl⟩, rfl⟩

theorem mem_inNeighbors_iff {i j : Fin T} : i ∈ H.inNeighbors j ↔ (i, j) ∈ H.edges := by
  simp only [inNeighbors, Finset.mem_image, Finset.mem_filter, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨hab, rfl⟩, rfl⟩
    exact hab
  · intro h
    exact ⟨i, j, ⟨h, rfl⟩, rfl⟩

/-- `nextReq σ` strictly decreases along every edge of `H`. -/
theorem nextReq_lt_of_mem {i j : Fin T} (h : (i, j) ∈ H.edges) :
    nextReq σ j < nextReq σ i := by
  obtain ⟨_, _, _, hlt⟩ := H.edge_valid (i, j) h
  exact hlt

/-- `nextReq σ` strictly decreases along every nonempty directed path in `H`. -/
theorem nextReq_lt_of_transGen {i j : Fin T}
    (h : Relation.TransGen (fun u v ↦ (u, v) ∈ H.edges) i j) :
    nextReq σ j < nextReq σ i := by
  induction h with
  | single hab => exact H.nextReq_lt_of_mem hab
  | tail _ hbc ih => exact lt_trans (H.nextReq_lt_of_mem hbc) ih

/-- Sum of out-degrees equals total number of edges `|E|`. -/
theorem sum_card_outNeighbors :
    ∑ i : Fin T, (H.outNeighbors i).card = H.edges.card := by
  have hpart : ∀ i : Fin T, (H.outNeighbors i).card = (H.edges.filter (fun e ↦ e.1 = i)).card := by
    intro i
    refine Finset.card_image_of_injOn fun e₁ he₁ e₂ he₂ hsnd ↦ ?_
    have h₁ := (Finset.mem_filter.mp he₁).2
    have h₂ := (Finset.mem_filter.mp he₂).2
    exact Prod.ext (h₁.trans h₂.symm) hsnd
  simp_rw [hpart]
  rw [← Finset.card_biUnion]
  · congr 1
    ext e
    simp
  · intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro e he₁ he₂
    exact hij ((Finset.mem_filter.mp he₁).2.symm.trans (Finset.mem_filter.mp he₂).2)

/-- **Lemma 6.2 (`Lemma_ErrorGraphForest`)**:
Every eviction graph `H` is an oriented forest: it has no directed cycles (`Relation.TransGen`
is irreflexive) and every vertex has in-degree at most `1`. -/
theorem lemma_errorGraphForest :
    (∀ i : Fin T, ¬Relation.TransGen (fun u v ↦ (u, v) ∈ H.edges) i i) ∧
      ∀ j : Fin T, (H.inNeighbors j).card ≤ 1 := by
  refine ⟨fun i hi ↦ lt_irrefl _ (H.nextReq_lt_of_transGen hi), fun j ↦ ?_⟩
  rw [Finset.card_le_one]
  intro i₁ hi₁ i₂ hi₂
  exact H.inDegree_le_one i₁ i₂ j (H.mem_inNeighbors_iff.mp hi₁) (H.mem_inNeighbors_iff.mp hi₂)

/-- **Lemma 6.3 (`Lemma_EdgeProperties`)**:
For every edge `(i, j)` in `H`, `nextReq σ j < T` (i.e., `σ j` is not the last request for that
page), and consequently any two distinct outgoing edges `(i, j₁)` and `(i, j₂)` have
`nextReq σ j₁ ≠ nextReq σ j₂`. -/
theorem lemma_edgeProperties :
    (∀ i j : Fin T, (i, j) ∈ H.edges → nextReq σ j < T) ∧
    (∀ i j₁ j₂ : Fin T, (i, j₁) ∈ H.edges → (i, j₂) ∈ H.edges → j₁ ≠ j₂ →
      nextReq σ j₁ ≠ nextReq σ j₂) := by
  have hlt : ∀ i j : Fin T, (i, j) ∈ H.edges → nextReq σ j < T := fun i j hij ↦
    lt_of_lt_of_le (H.nextReq_lt_of_mem hij) (nextReq_le σ i)
  refine ⟨hlt, fun i j₁ j₂ h₁ h₂ hne heq ↦ hne (eq_of_nextReq_eq_of_lt heq (hlt i j₁ h₁))⟩

end EvictionGraph

end EvictionConcepts

/-! ### Bipartite Matching Construction (`Lemma_ErrorGraphExistence`) -/

section BipartiteMatching

variable {α : Type*} [DecidableEq α] {k T : ℕ} {σ : Fin T → α}

/-- A valid bipartite matching `X(t)` between `optTr.idxSet t` and `tr.idxSet t` satisfying the
two invariants of `Lemma_ErrorGraphExistence`: disjoint edges and `ν(a) ≥ ν(b)` on every edge
`(a, b)`. -/
@[ext]
structure BipartiteMatching (optTr tr : CacheTrace k σ) (t : Fin (T + 1)) where
  /-- Matching edges `(a, b) ∈ ℐ_A(t) × ℐ_Q(t)`. -/
  edges : Finset (Fin T × Fin T)
  /-- Left endpoints belong to `optTr.idxSet t`. -/
  left_mem : ∀ e ∈ edges, e.1 ∈ optTr.idxSet t
  /-- Right endpoints belong to `tr.idxSet t`. -/
  right_mem : ∀ e ∈ edges, e.2 ∈ tr.idxSet t
  /-- No two edges share a left endpoint. -/
  left_inj : ∀ e₁ ∈ edges, ∀ e₂ ∈ edges, e₁.1 = e₂.1 → e₁ = e₂
  /-- No two edges share a right endpoint. -/
  right_inj : ∀ e₁ ∈ edges, ∀ e₂ ∈ edges, e₁.2 = e₂.2 → e₁ = e₂
  /-- Every edge `(a, b)` satisfies `ν(a) ≥ ν(b)`. -/
  nextReq_ge : ∀ e ∈ edges, nextReq σ e.2 ≤ nextReq σ e.1

namespace BipartiteMatching

variable {optTr tr : CacheTrace k σ} {t : Fin (T + 1)} (X : BipartiteMatching optTr tr t)

/-- Left-matched vertices in `optTr.idxSet t`. -/
@[expose] def leftMatched : Finset (Fin T) := X.edges.image Prod.fst

/-- Right-matched vertices in `tr.idxSet t`. -/
@[expose] def rightMatched : Finset (Fin T) := X.edges.image Prod.snd

/-- Isolated vertices in `optTr.idxSet t`. -/
@[expose] def isoA : Finset (Fin T) := optTr.idxSet t \ X.leftMatched

/-- Isolated vertices in `tr.idxSet t`. -/
@[expose] def isoQ : Finset (Fin T) := tr.idxSet t \ X.rightMatched

/-- Potential `Φ(t)` = number of isolated vertices in `ℐ_Q(t)`. -/
def phi : ℕ := X.isoQ.card

theorem leftMatched_subset : X.leftMatched ⊆ optTr.idxSet t := by
  intro a ha
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ha
  exact X.left_mem e he

theorem rightMatched_subset : X.rightMatched ⊆ tr.idxSet t := by
  intro b hb
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hb
  exact X.right_mem e he

theorem card_leftMatched : X.leftMatched.card = X.edges.card :=
  Finset.card_image_of_injOn fun e₁ he₁ e₂ he₂ h ↦ X.left_inj e₁ he₁ e₂ he₂ h

theorem card_rightMatched : X.rightMatched.card = X.edges.card :=
  Finset.card_image_of_injOn fun e₁ he₁ e₂ he₂ h ↦ X.right_inj e₁ he₁ e₂ he₂ h

theorem card_isoQ : X.isoQ.card = (tr.idxSet t).card - X.edges.card := by
  rw [isoQ, Finset.card_sdiff_of_subset X.rightMatched_subset, X.card_rightMatched]

theorem card_isoA : X.isoA.card = (optTr.idxSet t).card - X.edges.card := by
  rw [isoA, Finset.card_sdiff_of_subset X.leftMatched_subset, X.card_leftMatched]

/-- Equal number of isolated vertices on both sides of `X(t)`. -/
theorem card_isoA_eq_card_isoQ : X.isoA.card = X.isoQ.card := by
  rw [X.card_isoA, X.card_isoQ, CacheTrace.card_idxSet_eq_of_trace optTr tr t]

theorem card_edges_le : X.edges.card ≤ (tr.idxSet t).card := by
  rw [← X.card_rightMatched]
  exact Finset.card_le_card X.rightMatched_subset

/-- Key fact from `Lemma_ErrorGraphExistence` (line 411): if `j ∈ ℐ_A(t)` is a hit on request
`t` (`σ j = σ t`) and `(j, i) ∈ X(t)`, then `i = j`. -/
theorem eq_of_hit_mem {t : Fin T} (X : BipartiteMatching optTr tr t.castSucc)
    {j i : Fin T} (hσj : σ j = σ t) (he : (j, i) ∈ X.edges) : i = j := by
  have hj_lt : j.val < t.val := by
    simpa only [Fin.val_castSucc] using optTr.lt_of_mem_idxSet t.castSucc (X.left_mem _ he)
  have hj_le : nextReq σ j ≤ t.val := nextReq_le_of_eq hj_lt hσj.symm
  have hi_ge : t.val ≤ nextReq σ i := by
    simpa only [Fin.val_castSucc] using tr.le_nextReq_of_mem_idxSet t.castSucc (X.right_mem _ he)
  have hij : nextReq σ i ≤ nextReq σ j := X.nextReq_ge _ he
  have hreq_eq : nextReq σ i = nextReq σ j := by omega
  have hltT : nextReq σ i < T := by omega
  exact eq_of_nextReq_eq_of_lt hreq_eq hltT

end BipartiteMatching

/-- Classification of the transition `X(t) ↦ X(t+1)` at step `t : Fin T`, capturing all structural
invariants needed by Lemmas 6.4, 6.6, and 6.8. -/
structure MatchStepResult (optTr tr : CacheTrace k σ) (t : Fin T)
    (X : BipartiteMatching optTr tr t.castSucc) where
  /-- Updated matching `X(t+1)`. -/
  next : BipartiteMatching optTr tr t.succ
  /-- In Cases 3c and 4c, `some (h_b, b)` where `tr.evicted t = some b` and `(h_b, b) ∈ X` with
  `h_b ∈ next.isoA`; otherwise `none`. -/
  mistakePair : Option (Fin T × Fin T)
  /-- The new request index `t` is matched to itself in `X(t+1)`. -/
  mem_self : (t, t) ∈ next.edges
  /-- Step potential inequality `ΔOBJ_Q + ΔΦ ≤ ΔOBJ_A + Δ|E|`. -/
  potential_ineq :
    (if tr.isMiss t then 1 else 0) + next.phi ≤
      (if optTr.isMiss t then 1 else 0) + X.phi + if mistakePair.isSome then 1 else 0
  /-- Monotonicity of left-isolation: an index `a ∈ optTr.idxSet t.castSucc` that was isolated
  in `X` never becomes matched in `next`. -/
  left_iso_preserved : ∀ a ∈ X.isoA, a ∉ next.leftMatched
  /-- If `a` is matched in `next` and `a ≠ t`, then `a` was already matched in `X`. -/
  leftMatched_subset_insert : ∀ a ∈ next.leftMatched, a = t ∨ a ∈ X.leftMatched
  /-- Every vertex `c ∈ next.isoQ` that was previously matched in `X` lost its partner `a`
  via an eviction by `optTr` at step `t` (`(a, c) ∈ X.edges ∧ optTr.evicted t = some a`). -/
  newly_isoQ_evicted_by_opt : ∀ c ∈ next.isoQ, c ∈ X.rightMatched →
    ∃ a : Fin T, (a, c) ∈ X.edges ∧ optTr.evicted t = some a
  /-- Specification of `mistakePair = some (h_b, b)` (Cases 3c and 4c): `b` is evicted by `tr`
  at step `t`, `(h_b, b) ∈ X`, `h_b ∈ next.isoA`, and every `c ∈ next.isoQ` lies in
  `tr.idxSet t.castSucc` with `ν(b) < ν(c)`. -/
  mistake_spec : ∀ h_b b : Fin T, mistakePair = some (h_b, b) →
    tr.evicted t = some b ∧ (h_b, b) ∈ X.edges ∧ h_b ∈ next.isoA ∧
      ∀ c ∈ next.isoQ, c ∈ tr.idxSet t.castSucc ∧ nextReq σ b < nextReq σ c

/-- Filter edges of `X` not touching `remA` on the left or `remQ` on the right. -/
private def baseEdges {optTr tr : CacheTrace k σ} {t : Fin T}
    (X : BipartiteMatching optTr tr t.castSucc) (remA remQ : Option (Fin T)) :
    Finset (Fin T × Fin T) :=
  X.edges.filter (fun e ↦ some e.1 ≠ remA ∧ some e.2 ≠ remQ)

/-- Build `X(t+1)` by filtering out `remA`/`remQ`, inserting optional `extra`, and inserting
`(t, t)`. -/
private def buildNextMatching {optTr tr : CacheTrace k σ} {t : Fin T}
    (X : BipartiteMatching optTr tr t.castSucc)
    (remA remQ : Option (Fin T))
    (hremA : ∀ x ∈ optTr.idxSet t.castSucc, x ∉ optTr.idxSet t.succ → remA = some x)
    (hremQ : ∀ y ∈ tr.idxSet t.castSucc, y ∉ tr.idxSet t.succ → remQ = some y)
    (extra : Option (Fin T × Fin T))
    (hextra : ∀ a b, extra = some (a, b) →
      a ∈ optTr.idxSet t.succ ∧ b ∈ tr.idxSet t.succ ∧ a ≠ t ∧ b ≠ t ∧
      nextReq σ b ≤ nextReq σ a ∧
      (∀ e ∈ X.edges, some e.1 ≠ remA → some e.2 ≠ remQ → e.1 ≠ a ∧ e.2 ≠ b)) :
    BipartiteMatching optTr tr t.succ := by
  let base := baseEdges X remA remQ
  have hmem_base : ∀ e ∈ base, e ∈ X.edges ∧ some e.1 ≠ remA ∧ some e.2 ≠ remQ := fun e he ↦
    ⟨(Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2.1, (Finset.mem_filter.mp he).2.2⟩
  have hbase_left : ∀ e ∈ base, e.1 ∈ optTr.idxSet t.succ := fun e he ↦ by
    by_contra hnot
    exact (hmem_base e he).2.1 (hremA e.1 (X.left_mem e (hmem_base e he).1) hnot).symm
  have hbase_right : ∀ e ∈ base, e.2 ∈ tr.idxSet t.succ := fun e he ↦ by
    by_contra hnot
    exact (hmem_base e he).2.2 (hremQ e.2 (X.right_mem e (hmem_base e he).1) hnot).symm
  have hbase_ntL : ∀ e ∈ base, e.1 ≠ t := fun e he h ↦
    optTr.notMem_idxSet_self t (h ▸ X.left_mem e (hmem_base e he).1)
  have hbase_ntR : ∀ e ∈ base, e.2 ≠ t := fun e he h ↦
    tr.notMem_idxSet_self t (h ▸ X.right_mem e (hmem_base e he).1)
  refine
    { edges := insert (t, t) (Option.elim extra base (fun e ↦ insert e base))
      left_mem := ?_
      right_mem := ?_
      left_inj := ?_
      right_inj := ?_
      nextReq_ge := ?_ }
  · intro e he
    rcases Finset.mem_insert.mp he with rfl | he'
    · exact optTr.mem_idxSet_succ_self t
    · cases h : extra with
      | none => rw [h, Option.elim_none] at he'; exact hbase_left e he'
      | some p =>
        rw [h, Option.elim_some] at he'
        rcases Finset.mem_insert.mp he' with heq | he''
        · rw [heq]; exact (hextra p.1 p.2 h).1
        · exact hbase_left e he''
  · intro e he
    rcases Finset.mem_insert.mp he with rfl | he'
    · exact tr.mem_idxSet_succ_self t
    · cases h : extra with
      | none => rw [h, Option.elim_none] at he'; exact hbase_right e he'
      | some p =>
        rw [h, Option.elim_some] at he'
        rcases Finset.mem_insert.mp he' with heq | he''
        · rw [heq]; exact (hextra p.1 p.2 h).2.1
        · exact hbase_right e he''
  · intro e₁ he₁ e₂ he₂ hfst
    rcases Finset.mem_insert.mp he₁ with rfl | he₁' <;>
      rcases Finset.mem_insert.mp he₂ with rfl | he₂'
    · rfl
    · exfalso
      cases h : extra with
      | none => rw [h, Option.elim_none] at he₂'; exact hbase_ntL e₂ he₂' hfst.symm
      | some p =>
        rw [h, Option.elim_some] at he₂'
        rcases Finset.mem_insert.mp he₂' with heq | he₂''
        · rw [heq] at hfst; exact (hextra p.1 p.2 h).2.2.1 hfst.symm
        · exact hbase_ntL e₂ he₂'' hfst.symm
    · exfalso
      cases h : extra with
      | none => rw [h, Option.elim_none] at he₁'; exact hbase_ntL e₁ he₁' hfst
      | some p =>
        rw [h, Option.elim_some] at he₁'
        rcases Finset.mem_insert.mp he₁' with heq | he₁''
        · rw [heq] at hfst; exact (hextra p.1 p.2 h).2.2.1 hfst
        · exact hbase_ntL e₁ he₁'' hfst
    · cases h : extra with
      | none =>
        rw [h, Option.elim_none] at he₁' he₂'
        exact X.left_inj e₁ (hmem_base e₁ he₁').1 e₂ (hmem_base e₂ he₂').1 hfst
      | some p =>
        rw [h, Option.elim_some] at he₁' he₂'
        rcases Finset.mem_insert.mp he₁' with heq₁ | he₁'' <;>
          rcases Finset.mem_insert.mp he₂' with heq₂ | he₂''
        · exact heq₁.trans heq₂.symm
        · exfalso
          rw [heq₁] at hfst
          obtain ⟨hX, h1, h2⟩ := hmem_base e₂ he₂''
          exact ((hextra p.1 p.2 h).2.2.2.2.2 e₂ hX h1 h2).1 hfst.symm
        · exfalso
          rw [heq₂] at hfst
          obtain ⟨hX, h1, h2⟩ := hmem_base e₁ he₁''
          exact ((hextra p.1 p.2 h).2.2.2.2.2 e₁ hX h1 h2).1 hfst
        · exact X.left_inj e₁ (hmem_base e₁ he₁'').1 e₂ (hmem_base e₂ he₂'').1 hfst
  · intro e₁ he₁ e₂ he₂ hsnd
    rcases Finset.mem_insert.mp he₁ with rfl | he₁' <;>
      rcases Finset.mem_insert.mp he₂ with rfl | he₂'
    · rfl
    · exfalso
      cases h : extra with
      | none => rw [h, Option.elim_none] at he₂'; exact hbase_ntR e₂ he₂' hsnd.symm
      | some p =>
        rw [h, Option.elim_some] at he₂'
        rcases Finset.mem_insert.mp he₂' with heq | he₂''
        · rw [heq] at hsnd; exact (hextra p.1 p.2 h).2.2.2.1 hsnd.symm
        · exact hbase_ntR e₂ he₂'' hsnd.symm
    · exfalso
      cases h : extra with
      | none => rw [h, Option.elim_none] at he₁'; exact hbase_ntR e₁ he₁' hsnd
      | some p =>
        rw [h, Option.elim_some] at he₁'
        rcases Finset.mem_insert.mp he₁' with heq | he₁''
        · rw [heq] at hsnd; exact (hextra p.1 p.2 h).2.2.2.1 hsnd
        · exact hbase_ntR e₁ he₁'' hsnd
    · cases h : extra with
      | none =>
        rw [h, Option.elim_none] at he₁' he₂'
        exact X.right_inj e₁ (hmem_base e₁ he₁').1 e₂ (hmem_base e₂ he₂').1 hsnd
      | some p =>
        rw [h, Option.elim_some] at he₁' he₂'
        rcases Finset.mem_insert.mp he₁' with heq₁ | he₁'' <;>
          rcases Finset.mem_insert.mp he₂' with heq₂ | he₂''
        · exact heq₁.trans heq₂.symm
        · exfalso
          rw [heq₁] at hsnd
          obtain ⟨hX, h1, h2⟩ := hmem_base e₂ he₂''
          exact ((hextra p.1 p.2 h).2.2.2.2.2 e₂ hX h1 h2).2 hsnd.symm
        · exfalso
          rw [heq₂] at hsnd
          obtain ⟨hX, h1, h2⟩ := hmem_base e₁ he₁''
          exact ((hextra p.1 p.2 h).2.2.2.2.2 e₁ hX h1 h2).2 hsnd
        · exact X.right_inj e₁ (hmem_base e₁ he₁'').1 e₂ (hmem_base e₂ he₂'').1 hsnd
  · intro e he
    rcases Finset.mem_insert.mp he with rfl | he'
    · exact le_rfl
    · cases h : extra with
      | none => rw [h, Option.elim_none] at he'; exact X.nextReq_ge e (hmem_base e he').1
      | some p =>
        rw [h, Option.elim_some] at he'
        rcases Finset.mem_insert.mp he' with heq | he''
        · rw [heq]; exact (hextra p.1 p.2 h).2.2.2.2.1
        · exact X.nextReq_ge e (hmem_base e he'').1

/-- Shared structural properties for `buildNextMatching`: `leftMatched` only adds `t` (plus
`extra.1`, which is already in `X.leftMatched`), preserving left-isolation. -/
private theorem buildNextMatching_left_props {optTr tr : CacheTrace k σ} {t : Fin T}
    (X : BipartiteMatching optTr tr t.castSucc) (remA remQ : Option (Fin T))
    (hremA : ∀ x ∈ optTr.idxSet t.castSucc, x ∉ optTr.idxSet t.succ → remA = some x)
    (hremQ : ∀ y ∈ tr.idxSet t.castSucc, y ∉ tr.idxSet t.succ → remQ = some y)
    (extra : Option (Fin T × Fin T))
    (hextra : ∀ a b, extra = some (a, b) →
      a ∈ optTr.idxSet t.succ ∧ b ∈ tr.idxSet t.succ ∧ a ≠ t ∧ b ≠ t ∧
      nextReq σ b ≤ nextReq σ a ∧
      (∀ e ∈ X.edges, some e.1 ≠ remA → some e.2 ≠ remQ → e.1 ≠ a ∧ e.2 ≠ b))
    (hextra_left : ∀ a b, extra = some (a, b) → a ∈ X.leftMatched) :
    let next := buildNextMatching X remA remQ hremA hremQ extra hextra
    (∀ a ∈ next.leftMatched, a = t ∨ a ∈ X.leftMatched) ∧
    (∀ a ∈ X.isoA, a ∉ next.leftMatched) := by
  intro next
  have hsub : ∀ a ∈ next.leftMatched, a = t ∨ a ∈ X.leftMatched := by
    intro a ha
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ha
    rcases Finset.mem_insert.mp he with rfl | he'
    · exact Or.inl rfl
    · cases h : extra with
      | none =>
        rw [h, Option.elim_none] at he'
        exact Or.inr (Finset.mem_image.mpr ⟨e, (Finset.mem_filter.mp he').1, rfl⟩)
      | some p =>
        rw [h, Option.elim_some] at he'
        rcases Finset.mem_insert.mp he' with heq | he''
        · rw [heq]; exact Or.inr (hextra_left p.1 p.2 h)
        · exact Or.inr (Finset.mem_image.mpr ⟨e, (Finset.mem_filter.mp he'').1, rfl⟩)
  refine ⟨hsub, fun a ha hmem ↦ ?_⟩
  rcases hsub a hmem with rfl | hlm
  · exact optTr.notMem_idxSet_self a (Finset.mem_sdiff.mp ha).1
  · exact (Finset.mem_sdiff.mp ha).2 hlm

/-- Every `c ∈ next.isoQ` that was previously right-matched in `X` lost its edge because `remA`
matched `e.1` (when `c` was not removed by `remQ`). -/
private theorem buildNextMatching_newly_isoQ {optTr tr : CacheTrace k σ} {t : Fin T}
    (X : BipartiteMatching optTr tr t.castSucc) (remA remQ : Option (Fin T))
    (hremA : ∀ x ∈ optTr.idxSet t.castSucc, x ∉ optTr.idxSet t.succ → remA = some x)
    (hremQ : ∀ y ∈ tr.idxSet t.castSucc, y ∉ tr.idxSet t.succ → remQ = some y)
    (extra : Option (Fin T × Fin T))
    (hextra : ∀ a b, extra = some (a, b) →
      a ∈ optTr.idxSet t.succ ∧ b ∈ tr.idxSet t.succ ∧ a ≠ t ∧ b ≠ t ∧
      nextReq σ b ≤ nextReq σ a ∧
      (∀ e ∈ X.edges, some e.1 ≠ remA → some e.2 ≠ remQ → e.1 ≠ a ∧ e.2 ≠ b))
    (hremQ_removed : ∀ q, remQ = some q → q ∉ tr.idxSet t.succ) :
    let next := buildNextMatching X remA remQ hremA hremQ extra hextra
    ∀ c ∈ next.isoQ, c ∈ X.rightMatched →
      ∃ a : Fin T, (a, c) ∈ X.edges ∧ remA = some a := by
  intro next c hc hrc
  obtain ⟨hcQ, hcnot⟩ := Finset.mem_sdiff.mp hc
  obtain ⟨e, heX, rfl⟩ := Finset.mem_image.mp hrc
  have hneQ : some e.2 ≠ remQ := fun h ↦ hremQ_removed e.2 h.symm hcQ
  have heqA : some e.1 = remA := by
    by_contra hneA
    have hmem_base : e ∈ baseEdges X remA remQ := Finset.mem_filter.mpr ⟨heX, hneA, hneQ⟩
    have hmem_next : e ∈ next.edges := by
      refine Finset.mem_insert_of_mem ?_
      cases extra with
      | none => exact hmem_base
      | some p => exact Finset.mem_insert_of_mem hmem_base
    exact hcnot (Finset.mem_image.mpr ⟨e, hmem_next, rfl⟩)
  exact ⟨e.1, heX, heqA.symm⟩

private theorem card_baseEdges_add_removed {optTr tr : CacheTrace k σ} {t : Fin T}
    (X : BipartiteMatching optTr tr t.castSucc) (remA remQ : Option (Fin T)) :
    (baseEdges X remA remQ).card +
      (X.edges.filter (fun e ↦ some e.1 = remA ∨ some e.2 = remQ)).card = X.edges.card := by
  have hunion : baseEdges X remA remQ ∪
      X.edges.filter (fun e ↦ some e.1 = remA ∨ some e.2 = remQ) = X.edges := by
    ext e
    simp only [baseEdges, Finset.mem_union, Finset.mem_filter]
    by_cases h1 : some e.1 = remA <;> by_cases h2 : some e.2 = remQ <;> simp [h1, h2]
  have hdisj : Disjoint (baseEdges X remA remQ)
      (X.edges.filter (fun e ↦ some e.1 = remA ∨ some e.2 = remQ)) := by
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp he₁
    rcases (Finset.mem_filter.mp he₂).2 with h | h
    · exact h1 h
    · exact h2 h
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

private theorem card_rem_le_one_left {optTr tr : CacheTrace k σ} {t : Fin (T + 1)}
    (X : BipartiteMatching optTr tr t) (a : Fin T) :
    (X.edges.filter (fun e ↦ e.1 = a)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro e₁ he₁ e₂ he₂
  exact X.left_inj e₁ (Finset.mem_filter.mp he₁).1 e₂ (Finset.mem_filter.mp he₂).1
    ((Finset.mem_filter.mp he₁).2.trans (Finset.mem_filter.mp he₂).2.symm)

private theorem card_rem_le_one_right {optTr tr : CacheTrace k σ} {t : Fin (T + 1)}
    (X : BipartiteMatching optTr tr t) (b : Fin T) :
    (X.edges.filter (fun e ↦ e.2 = b)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro e₁ he₁ e₂ he₂
  exact X.right_inj e₁ (Finset.mem_filter.mp he₁).1 e₂ (Finset.mem_filter.mp he₂).1
    ((Finset.mem_filter.mp he₁).2.trans (Finset.mem_filter.mp he₂).2.symm)

private theorem buildNextMatching_card_none {optTr tr : CacheTrace k σ} {t : Fin T}
    (X : BipartiteMatching optTr tr t.castSucc) (remA remQ : Option (Fin T))
    (hremA : ∀ x ∈ optTr.idxSet t.castSucc, x ∉ optTr.idxSet t.succ → remA = some x)
    (hremQ : ∀ y ∈ tr.idxSet t.castSucc, y ∉ tr.idxSet t.succ → remQ = some y) :
    (buildNextMatching X remA remQ hremA hremQ none (fun _ _ h ↦ by cases h)).edges.card =
      (baseEdges X remA remQ).card + 1 := by
  change (insert (t, t) (baseEdges X remA remQ)).card = _
  exact Finset.card_insert_of_notMem fun h ↦
    tr.notMem_idxSet_self t (X.right_mem _ (Finset.mem_filter.mp h).1)

omit [DecidableEq α] in
private theorem rem_of_insert_erase_mem {tr : CacheTrace k σ} {t r : Fin T}
    (hr : r ∈ tr.idxSet t.castSucc)
    (hidx : tr.idxSet t.succ = insert t ((tr.idxSet t.castSucc).erase r)) :
    (∀ x ∈ tr.idxSet t.castSucc, x ∉ tr.idxSet t.succ → some r = some x) ∧
    (∀ q, some r = some q → q ∉ tr.idxSet t.succ) := by
  refine ⟨fun x hx hx' ↦ ?_, fun q hq hmem ↦ ?_⟩
  · rw [hidx] at hx'
    by_cases hxr : x = r
    · exact congrArg some hxr.symm
    · exact absurd (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxr, hx⟩)) hx'
  · cases Option.some.inj hq
    rw [hidx] at hmem
    rcases Finset.mem_insert.mp hmem with rfl | hmem'
    · exact tr.notMem_idxSet_self r hr
    · exact Finset.notMem_erase r _ hmem'

/-- Construct the next bipartite matching `X(t+1)` from `X(t)` following the 4-case analysis of
`Lemma_ErrorGraphExistence` (`main.tex:419–492`). -/
noncomputable def matchStep (optTr tr : CacheTrace k σ) (t : Fin T)
    (X : BipartiteMatching optTr tr t.castSucc) :
    MatchStepResult optTr tr t X := by
  classical
  have hcards_prev : (optTr.idxSet t.castSucc).card = (tr.idxSet t.castSucc).card :=
    CacheTrace.card_idxSet_eq_of_trace optTr tr t.castSucc
  -- Non-full cache (`card < k`): caches are identical, no evictions!
  by_cases hnotfull : (tr.idxSet t.castSucc).card < k
  · have hnotfullA : (optTr.idxSet t.castSucc).card < k := hcards_prev ▸ hnotfull
    have hidx_eq : optTr.idxSet t.castSucc = tr.idxSet t.castSucc :=
      CacheTrace.idxSet_eq_of_card_lt optTr tr t.castSucc hnotfullA
    by_cases hhit : ∃ j ∈ tr.idxSet t.castSucc, σ j = σ t
    · let j := Classical.choose hhit
      have hj : j ∈ tr.idxSet t.castSucc := (Classical.choose_spec hhit).1
      have hσj : σ j = σ t := (Classical.choose_spec hhit).2
      have hjA : j ∈ optTr.idxSet t.castSucc := hidx_eq ▸ hj
      have hidxA := (optTr.step_hit t j hjA hσj).2
      have hidxQ := (tr.step_hit t j hj hσj).2
      have hremA := (rem_of_insert_erase_mem hjA hidxA).1
      have ⟨hremQ, hremQ_out⟩ := rem_of_insert_erase_mem hj hidxQ
      let next := buildNextMatching X (some j) (some j) hremA hremQ none (fun _ _ h ↦ by cases h)
      have hrem_le : (X.edges.filter (fun e ↦ some e.1 = some j ∨ some e.2 = some j)).card ≤ 1 := by
        have hsub : X.edges.filter (fun e ↦ some e.1 = some j ∨ some e.2 = some j) ⊆
            X.edges.filter (fun e ↦ e.2 = j) := by
          intro e he
          obtain ⟨heX, hor⟩ := Finset.mem_filter.mp he
          refine Finset.mem_filter.mpr ⟨heX, ?_⟩
          rcases hor with h1 | h2
          · exact X.eq_of_hit_mem hσj ((Option.some.inj h1) ▸ heX)
          · exact Option.some.inj h2
        exact (Finset.card_le_card hsub).trans (card_rem_le_one_right X j)
      have hcardQ_eq : (tr.idxSet t.succ).card = (tr.idxSet t.castSucc).card := by
        rw [hidxQ, Finset.card_insert_of_notMem
          (fun h ↦ tr.notMem_idxSet_self t (Finset.mem_of_mem_erase h)),
          Finset.card_erase_add_one hj]
      have hmissA : ¬optTr.isMiss t := by rw [optTr.isMiss_iff]; push Not; exact ⟨j, hjA, hσj⟩
      have hmissQ : ¬tr.isMiss t := by rw [tr.isMiss_iff]; push Not; exact ⟨j, hj, hσj⟩
      have hlprops := buildNextMatching_left_props X (some j) (some j) hremA hremQ none
        (fun _ _ h ↦ by cases h) (fun _ _ h ↦ by cases h)
      refine
        { next := next
          mistakePair := none
          mem_self := Finset.mem_insert_self (t, t) _
          potential_ineq := ?_
          left_iso_preserved := hlprops.2
          leftMatched_subset_insert := hlprops.1
          newly_isoQ_evicted_by_opt := fun c hc hrc ↦ by
            exfalso
            obtain ⟨a, hac, haeq⟩ := buildNextMatching_newly_isoQ X (some j) (some j) hremA hremQ
              none (fun _ _ h ↦ by cases h) hremQ_out c hc hrc
            have hcj : c = j := X.eq_of_hit_mem hσj ((Option.some.inj haeq) ▸ hac)
            exact hremQ_out c (congrArg some hcj.symm) (Finset.mem_sdiff.mp hc).1
          mistake_spec := fun _ _ h ↦ by cases h }
      · have hcf := card_baseEdges_add_removed X (some j) (some j)
        have hnc : next.edges.card = (baseEdges X (some j) (some j)).card + 1 :=
          buildNextMatching_card_none X (some j) (some j) hremA hremQ
        simp only [BipartiteMatching.phi, next.card_isoQ, X.card_isoQ, hmissA, hmissQ,
          Option.isSome_none, ↓reduceIte, Bool.false_eq_true]
        have := X.card_edges_le
        omega
    · -- Non-full miss in both
      push Not at hhit
      have hhitA : ∀ j ∈ optTr.idxSet t.castSucc, σ j ≠ σ t := hidx_eq ▸ hhit
      have hidxA := (optTr.step_insert t hhitA hnotfullA).2
      have hidxQ := (tr.step_insert t hhit hnotfull).2
      have hremA : ∀ x ∈ optTr.idxSet t.castSucc, x ∉ optTr.idxSet t.succ → none = some x :=
        fun x hx hx' ↦ absurd (hidxA ▸ Finset.mem_insert_of_mem hx) hx'
      have hremQ : ∀ y ∈ tr.idxSet t.castSucc, y ∉ tr.idxSet t.succ → none = some y :=
        fun y hy hy' ↦ absurd (hidxQ ▸ Finset.mem_insert_of_mem hy) hy'
      let next := buildNextMatching X none none hremA hremQ none (fun _ _ h ↦ by cases h)
      have hbase_eq : baseEdges X none none = X.edges := by ext e; simp [baseEdges]
      have hcardQ_eq : (tr.idxSet t.succ).card = (tr.idxSet t.castSucc).card + 1 := by
        rw [hidxQ, Finset.card_insert_of_notMem (tr.notMem_idxSet_self t)]
      have hmissA : optTr.isMiss t := (optTr.isMiss_iff t).mpr hhitA
      have hmissQ : tr.isMiss t := (tr.isMiss_iff t).mpr hhit
      have hlprops := buildNextMatching_left_props X none none hremA hremQ none
        (fun _ _ h ↦ by cases h) (fun _ _ h ↦ by cases h)
      refine
        { next := next
          mistakePair := none
          mem_self := Finset.mem_insert_self (t, t) _
          potential_ineq := ?_
          left_iso_preserved := hlprops.2
          leftMatched_subset_insert := hlprops.1
          newly_isoQ_evicted_by_opt := fun c hc hrc ↦ by
            obtain ⟨_, _, hcontra⟩ := buildNextMatching_newly_isoQ X none none hremA hremQ none
              (fun _ _ h ↦ by cases h) (fun _ h ↦ by cases h) c hc hrc
            cases hcontra
          mistake_spec := fun _ _ h ↦ by cases h }
      · have hnc : next.edges.card = (baseEdges X none none).card + 1 :=
          buildNextMatching_card_none X none none hremA hremQ
        rw [hbase_eq] at hnc
        simp only [BipartiteMatching.phi, next.card_isoQ, X.card_isoQ, hmissA, hmissQ,
          Option.isSome_none, ↓reduceIte, Bool.false_eq_true]
        have := X.card_edges_le
        omega
  -- Caches are full (`card = k`)!
  have hfullQ : k ≤ (tr.idxSet t.castSucc).card := Nat.le_of_not_lt hnotfull
  have hfullA : k ≤ (optTr.idxSet t.castSucc).card := hcards_prev ▸ hfullQ
  by_cases hhitA : ∃ jA ∈ optTr.idxSet t.castSucc, σ jA = σ t
  · let jA := Classical.choose hhitA
    have hjA : jA ∈ optTr.idxSet t.castSucc := (Classical.choose_spec hhitA).1
    have hσjA : σ jA = σ t := (Classical.choose_spec hhitA).2
    have hidxA := (optTr.step_hit t jA hjA hσjA).2
    have hmissA : ¬optTr.isMiss t := by rw [optTr.isMiss_iff]; push Not; exact ⟨jA, hjA, hσjA⟩
    have hremA := (rem_of_insert_erase_mem hjA hidxA).1
    by_cases hhitQ : ∃ jQ ∈ tr.idxSet t.castSucc, σ jQ = σ t
    · -- **Case 1**: Hit in BOTH `optTr` and `tr`!
      let jQ := Classical.choose hhitQ
      have hjQ : jQ ∈ tr.idxSet t.castSucc := (Classical.choose_spec hhitQ).1
      have hσjQ : σ jQ = σ t := (Classical.choose_spec hhitQ).2
      have hj_eq : jA = jQ := by
        have hltA : jA.val < t.val := by
          simpa only [Fin.val_castSucc] using optTr.lt_of_mem_idxSet t.castSucc hjA
        have hltQ : jQ.val < t.val := by
          simpa only [Fin.val_castSucc] using tr.lt_of_mem_idxSet t.castSucc hjQ
        have hgeA : t.val ≤ nextReq σ jA := by
          simpa only [Fin.val_castSucc] using optTr.le_nextReq_of_mem_idxSet t.castSucc hjA
        have hgeQ : t.val ≤ nextReq σ jQ := by
          simpa only [Fin.val_castSucc] using tr.le_nextReq_of_mem_idxSet t.castSucc hjQ
        have hleA := nextReq_le_of_eq hltA hσjA.symm
        have hleQ := nextReq_le_of_eq hltQ hσjQ.symm
        exact eq_of_nextReq_eq_of_lt (σ := σ) (by omega) (by omega)
      have hjQ' : jA ∈ tr.idxSet t.castSucc := hj_eq ▸ hjQ
      have hidxQ := (tr.step_hit t jA hjQ' hσjA).2
      have hmissQ : ¬tr.isMiss t := by rw [tr.isMiss_iff]; push Not; exact ⟨jA, hjQ', hσjA⟩
      have ⟨hremQ, hremQ_out⟩ := rem_of_insert_erase_mem hjQ' hidxQ
      let next := buildNextMatching X (some jA) (some jA) hremA hremQ none (fun _ _ h ↦ by cases h)
      have hrem_le : (X.edges.filter (fun e ↦ some e.1 = some jA ∨
        some e.2 = some jA)).card ≤ 1 := by
        have hsub : X.edges.filter (fun e ↦ some e.1 = some jA ∨ some e.2 = some jA) ⊆
            X.edges.filter (fun e ↦ e.2 = jA) := by
          intro e he
          obtain ⟨heX, hor⟩ := Finset.mem_filter.mp he
          refine Finset.mem_filter.mpr ⟨heX, ?_⟩
          rcases hor with h1 | h2
          · exact X.eq_of_hit_mem hσjA ((Option.some.inj h1) ▸ heX)
          · exact Option.some.inj h2
        exact (Finset.card_le_card hsub).trans (card_rem_le_one_right X jA)
      have hcardQ_eq : (tr.idxSet t.succ).card = (tr.idxSet t.castSucc).card := by
        rw [hidxQ, Finset.card_insert_of_notMem
          (fun h ↦ tr.notMem_idxSet_self t (Finset.mem_of_mem_erase h)),
          Finset.card_erase_add_one hjQ']
      have hlprops := buildNextMatching_left_props X (some jA) (some jA) hremA hremQ none
        (fun _ _ h ↦ by cases h) (fun _ _ h ↦ by cases h)
      refine
        { next := next
          mistakePair := none
          mem_self := Finset.mem_insert_self (t, t) _
          potential_ineq := ?_
          left_iso_preserved := hlprops.2
          leftMatched_subset_insert := hlprops.1
          newly_isoQ_evicted_by_opt := fun c hc hrc ↦ by
            exfalso
            obtain ⟨a, hac, haeq⟩ := buildNextMatching_newly_isoQ X (some jA) (some jA) hremA hremQ
              none (fun _ _ h ↦ by cases h) hremQ_out c hc hrc
            have hcj : c = jA := X.eq_of_hit_mem hσjA ((Option.some.inj haeq) ▸ hac)
            exact hremQ_out c (congrArg some hcj.symm) (Finset.mem_sdiff.mp hc).1
          mistake_spec := fun _ _ h ↦ by cases h }
      · have hcf := card_baseEdges_add_removed X (some jA) (some jA)
        have hnc : next.edges.card = (baseEdges X (some jA) (some jA)).card + 1 :=
          buildNextMatching_card_none X (some jA) (some jA) hremA hremQ
        simp only [BipartiteMatching.phi, next.card_isoQ, X.card_isoQ, hmissA, hmissQ,
          Option.isSome_none, ↓reduceIte, Bool.false_eq_true]
        have := X.card_edges_le
        omega
    · -- **Case 3**: Hit in `optTr` (`jA`), MISS in `tr` (evicts `b`)!
      push Not at hhitQ
      have hmissQ : tr.isMiss t := (tr.isMiss_iff t).mpr hhitQ
      have hevQ_ex := tr.step_evict t hhitQ hfullQ
      let b := Classical.choose hevQ_ex
      have hb : b ∈ tr.idxSet t.castSucc := (Classical.choose_spec hevQ_ex).1
      have hevQ : tr.evicted t = some b := (Classical.choose_spec hevQ_ex).2.1
      have hidxQ : tr.idxSet t.succ = insert t ((tr.idxSet t.castSucc).erase b) :=
        (Classical.choose_spec hevQ_ex).2.2
      have hjA_notQ : jA ∉ tr.idxSet t.castSucc := fun h ↦ hhitQ jA h hσjA
      have hjA_iso : ∀ e ∈ X.edges, e.1 ≠ jA := by
        rintro ⟨u, v⟩ he rfl
        exact hjA_notQ ((X.eq_of_hit_mem hσjA he) ▸ X.right_mem (jA, v) he)
      have ⟨hremQ, hremQ_out⟩ := rem_of_insert_erase_mem hb hidxQ
      have hcardQ_eq : (tr.idxSet t.succ).card = (tr.idxSet t.castSucc).card := by
        rw [hidxQ, Finset.card_insert_of_notMem
          (fun h ↦ tr.notMem_idxSet_self t (Finset.mem_of_mem_erase h)),
          Finset.card_erase_add_one hb]
      by_cases hb_matched : ∃ a : Fin T, (a, b) ∈ X.edges
      · let a := Classical.choose hb_matched
        have hab : (a, b) ∈ X.edges := Classical.choose_spec hb_matched
        have ha_ne_jA : a ≠ jA := hjA_iso (a, b) hab
        have ha_mem_succ : a ∈ optTr.idxSet t.succ :=
          hidxA ▸ Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨ha_ne_jA, X.left_mem _ hab⟩)
        have ha_ne_t : a ≠ t := fun h ↦ optTr.notMem_idxSet_self t (h ▸ X.left_mem _ hab)
        have hrem_eq_single :
            X.edges.filter (fun e ↦ some e.1 = some jA ∨ some e.2 = some b) = {(a, b)} := by
          ext e
          simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨heX, h1 | h2⟩
            · exact absurd (Option.some.inj h1) (hjA_iso e heX)
            · exact X.right_inj e heX (a, b) hab (Option.some.inj h2)
          · rintro rfl
            exact ⟨hab, Or.inr rfl⟩
        have hcf := card_baseEdges_add_removed X (some jA) (some b)
        rw [hrem_eq_single, Finset.card_singleton] at hcf
        by_cases hex_b' : ∃ b' ∈ X.isoQ, nextReq σ b' ≤ nextReq σ b
        · -- **Case 3b**: re-match `a` with isolated `b' ∈ X.isoQ` having `ν(b') ≤ ν(b)`.
          let b' := Classical.choose hex_b'
          have hb' : b' ∈ X.isoQ := (Classical.choose_spec hex_b').1
          have hνb' : nextReq σ b' ≤ nextReq σ b := (Classical.choose_spec hex_b').2
          have hb'_ne_b : b' ≠ b := fun h ↦
            (Finset.mem_sdiff.mp hb').2 (Finset.mem_image.mpr ⟨(a, b), hab, h.symm⟩)
          have hb'_mem_succ : b' ∈ tr.idxSet t.succ :=
            hidxQ ▸ Finset.mem_insert_of_mem
              (Finset.mem_erase.mpr ⟨hb'_ne_b, (Finset.mem_sdiff.mp hb').1⟩)
          have hb'_ne_t : b' ≠ t := fun h ↦
            tr.notMem_idxSet_self t (h ▸ (Finset.mem_sdiff.mp hb').1)
          have hextra_ok : ∀ a₀ b₀, some (a, b') = some (a₀, b₀) →
              a₀ ∈ optTr.idxSet t.succ ∧ b₀ ∈ tr.idxSet t.succ ∧ a₀ ≠ t ∧ b₀ ≠ t ∧
              nextReq σ b₀ ≤ nextReq σ a₀ ∧
              (∀ e ∈ X.edges, some e.1 ≠ some jA → some e.2 ≠ some b → e.1 ≠ a₀ ∧ e.2 ≠ b₀) := by
            intro a₀ b₀ heq
            rcases Prod.mk.inj (Option.some.inj heq) with ⟨rfl, rfl⟩
            refine ⟨ha_mem_succ, hb'_mem_succ, ha_ne_t, hb'_ne_t,
              hνb'.trans (X.nextReq_ge _ hab), fun e heX _ h2 ↦ ⟨?_, ?_⟩⟩
            · intro h1
              exact h2 (congrArg (fun p : Fin T × Fin T ↦ some p.2) (X.left_inj e heX (a,
                b) hab h1))
            · intro h2'
              exact (Finset.mem_sdiff.mp hb').2 (Finset.mem_image.mpr ⟨e, heX, h2'⟩)
          let next := buildNextMatching X (some jA) (some b) hremA hremQ (some (a, b')) hextra_ok
          have hbase_nab : (a, b') ∉ baseEdges X (some jA) (some b) := fun h ↦
            (Finset.mem_sdiff.mp hb').2 (Finset.mem_image.mpr ⟨(a, b'), (Finset.mem_filter.mp h).1,
              rfl⟩)
          have hbase_nt : (t, t) ∉ insert (a, b') (baseEdges X (some jA) (some b)) := by
            intro h
            rcases Finset.mem_insert.mp h with heq | h'
            · exact ha_ne_t (congrArg Prod.fst heq).symm
            · exact tr.notMem_idxSet_self t (X.right_mem _ (Finset.mem_filter.mp h').1)
          have hnext_card : next.edges.card = (baseEdges X (some jA) (some b)).card + 2 := by
            change (insert (t, t) (insert (a, b') (baseEdges X (some jA) (some b)))).card = _
            rw [Finset.card_insert_of_notMem hbase_nt, Finset.card_insert_of_notMem hbase_nab]
          have hlprops := buildNextMatching_left_props X (some jA) (some b) hremA hremQ
            (some (a, b')) hextra_ok fun a₀ _ h ↦ by
              rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, rfl⟩
              exact Finset.mem_image.mpr ⟨(a, b), hab, rfl⟩
          refine
            { next := next
              mistakePair := none
              mem_self := Finset.mem_insert_self (t, t) _
              potential_ineq := ?_
              left_iso_preserved := hlprops.2
              leftMatched_subset_insert := hlprops.1
              newly_isoQ_evicted_by_opt := fun c hc hrc ↦ by
                exfalso
                obtain ⟨x, hxc, hxg⟩ := buildNextMatching_newly_isoQ X (some jA) (some b) hremA
                  hremQ (some (a, b')) hextra_ok hremQ_out c hc hrc
                exact hjA_iso (x, c) hxc (Option.some.inj hxg).symm
              mistake_spec := fun _ _ h ↦ by cases h }
          · simp only [BipartiteMatching.phi, next.card_isoQ, X.card_isoQ, hmissA, hmissQ,
              Option.isSome_none, ↓reduceIte, Bool.false_eq_true]
            have := next.card_edges_le
            omega
        · -- **Case 3c**: every isolated `c ∈ X.isoQ` has `ν(b) < ν(c)` — record `(a, b)`!
          push Not at hex_b'
          let next := buildNextMatching X (some jA) (some b) hremA hremQ none
            (fun _ _ h ↦ by cases h)
          have ha_iso_next : a ∈ next.isoA := by
            refine Finset.mem_sdiff.mpr ⟨ha_mem_succ, ?_⟩
            intro hmem
            obtain ⟨e, he, he1⟩ := Finset.mem_image.mp hmem
            rcases Finset.mem_insert.mp he with rfl | he'
            · exact ha_ne_t he1.symm
            · obtain ⟨heX, _, hne2⟩ := Finset.mem_filter.mp he'
              exact hne2 (congrArg (fun p : Fin T × Fin T ↦ some p.2) (X.left_inj e heX (a,
                b) hab he1))
          have hlprops := buildNextMatching_left_props X (some jA) (some b) hremA hremQ none
            (fun _ _ h ↦ by cases h) (fun _ _ h ↦ by cases h)
          refine
            { next := next
              mistakePair := some (a, b)
              mem_self := Finset.mem_insert_self (t, t) _
              potential_ineq := ?_
              left_iso_preserved := hlprops.2
              leftMatched_subset_insert := hlprops.1
              newly_isoQ_evicted_by_opt := fun c hc hrc ↦ by
                exfalso
                obtain ⟨x, hxc, hxg⟩ := buildNextMatching_newly_isoQ X (some jA) (some b) hremA
                  hremQ none (fun _ _ h ↦ by cases h) hremQ_out c hc hrc
                exact hjA_iso (x, c) hxc (Option.some.inj hxg).symm
              mistake_spec := ?_ }
          · have hnc : next.edges.card = (baseEdges X (some jA) (some b)).card + 1 :=
              buildNextMatching_card_none X (some jA) (some b) hremA hremQ
            simp only [BipartiteMatching.phi, next.card_isoQ, X.card_isoQ, hmissA, hmissQ,
              Option.isSome_some, ↓reduceIte]
            have := X.card_edges_le
            omega
          · intro h_b b₀ heq
            rcases Prod.mk.inj (Option.some.inj heq) with ⟨rfl, rfl⟩
            refine ⟨hevQ, hab, ha_iso_next, fun c hc ↦ ?_⟩
            obtain ⟨hcQ, hcnot⟩ := Finset.mem_sdiff.mp hc
            have hct : c ≠ t := fun h ↦ hcnot (Finset.mem_image.mpr ⟨(t, t),
              Finset.mem_insert_self _ _, h.symm⟩)
            rw [hidxQ] at hcQ
            have hc_prev : c ∈ tr.idxSet t.castSucc :=
              Finset.mem_of_mem_erase ((Finset.mem_insert.mp hcQ).resolve_left hct)
            have hcb : c ≠ b := Finset.ne_of_mem_erase ((Finset.mem_insert.mp hcQ).resolve_left hct)
            have hc_iso : c ∈ X.isoQ := by
              refine Finset.mem_sdiff.mpr ⟨hc_prev, fun hrc ↦ ?_⟩
              obtain ⟨e, heX, rfl⟩ := Finset.mem_image.mp hrc
              exact hcnot (Finset.mem_image.mpr ⟨e, Finset.mem_insert_of_mem
                (Finset.mem_filter.mpr ⟨heX, by simp [hjA_iso e heX], by simp [hcb]⟩), rfl⟩)
            exact ⟨hc_prev, hex_b' c hc_iso⟩
      · -- **Case 3a**: `b` was already isolated in `X(t)`!
        push Not at hb_matched
        have hrem_empty : X.edges.filter (fun e ↦ some e.1 = some jA ∨ some e.2 = some b) = ∅ := by
          ext e
          simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_or]
          intro heX
          exact ⟨fun h1 ↦ hjA_iso e heX (Option.some.inj h1),
            fun h2 ↦ hb_matched e.1 ((Option.some.inj h2) ▸ heX)⟩
        let next := buildNextMatching X (some jA) (some b) hremA hremQ none (fun _ _ h ↦ by cases h)
        have hcf := card_baseEdges_add_removed X (some jA) (some b)
        rw [hrem_empty, Finset.card_empty, Nat.add_zero] at hcf
        have hlprops := buildNextMatching_left_props X (some jA) (some b) hremA hremQ none
          (fun _ _ h ↦ by cases h) (fun _ _ h ↦ by cases h)
        refine
          { next := next
            mistakePair := none
            mem_self := Finset.mem_insert_self (t, t) _
            potential_ineq := ?_
            left_iso_preserved := hlprops.2
            leftMatched_subset_insert := hlprops.1
            newly_isoQ_evicted_by_opt := fun c hc hrc ↦ by
              exfalso
              obtain ⟨x, hxc, hxg⟩ := buildNextMatching_newly_isoQ X (some jA) (some b) hremA
                hremQ none (fun _ _ h ↦ by cases h) hremQ_out c hc hrc
              exact hjA_iso (x, c) hxc (Option.some.inj hxg).symm
            mistake_spec := fun _ _ h ↦ by cases h }
        · have hnc : next.edges.card = (baseEdges X (some jA) (some b)).card + 1 :=
            buildNextMatching_card_none X (some jA) (some b) hremA hremQ
          simp only [BipartiteMatching.phi, next.card_isoQ, X.card_isoQ, hmissA, hmissQ,
            Option.isSome_none, ↓reduceIte, Bool.false_eq_true]
          have := next.card_edges_le
          omega
  · -- `σ t` is a MISS in `optTr` (evicts `a`)!
    push Not at hhitA
    have hmissA : optTr.isMiss t := (optTr.isMiss_iff t).mpr hhitA
    have hevA_ex := optTr.step_evict t hhitA hfullA
    let a := Classical.choose hevA_ex
    have ha : a ∈ optTr.idxSet t.castSucc := (Classical.choose_spec hevA_ex).1
    have hevA : optTr.evicted t = some a := (Classical.choose_spec hevA_ex).2.1
    have hidxA : optTr.idxSet t.succ = insert t ((optTr.idxSet t.castSucc).erase a) :=
      (Classical.choose_spec hevA_ex).2.2
    have hremA := (rem_of_insert_erase_mem ha hidxA).1
    by_cases hhitQ : ∃ jQ ∈ tr.idxSet t.castSucc, σ jQ = σ t
    · -- **Case 2**: Miss in `optTr` (evicts `a`), HIT in `tr` (`jQ`)!
      let jQ := Classical.choose hhitQ
      have hjQ : jQ ∈ tr.idxSet t.castSucc := (Classical.choose_spec hhitQ).1
      have hσjQ : σ jQ = σ t := (Classical.choose_spec hhitQ).2
      have hidxQ := (tr.step_hit t jQ hjQ hσjQ).2
      have hmissQ : ¬tr.isMiss t := by rw [tr.isMiss_iff]; push Not; exact ⟨jQ, hjQ, hσjQ⟩
      have ⟨hremQ, hremQ_out⟩ := rem_of_insert_erase_mem hjQ hidxQ
      let next := buildNextMatching X (some a) (some jQ) hremA hremQ none (fun _ _ h ↦ by cases h)
      have hrem_le : (X.edges.filter (fun e ↦ some e.1 = some a ∨
        some e.2 = some jQ)).card ≤ 2 := by
        have hsub : X.edges.filter (fun e ↦ some e.1 = some a ∨ some e.2 = some jQ) ⊆
            X.edges.filter (fun e ↦ e.1 = a) ∪ X.edges.filter (fun e ↦ e.2 = jQ) := by
          intro e he
          obtain ⟨heX, h1 | h2⟩ := Finset.mem_filter.mp he
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨heX, Option.some.inj h1⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨heX, Option.some.inj h2⟩)
        exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
          (Nat.add_le_add (card_rem_le_one_left X a) (card_rem_le_one_right X jQ)))
      have hcardQ_eq : (tr.idxSet t.succ).card = (tr.idxSet t.castSucc).card := by
        rw [hidxQ, Finset.card_insert_of_notMem
          (fun h ↦ tr.notMem_idxSet_self t (Finset.mem_of_mem_erase h)),
          Finset.card_erase_add_one hjQ]
      have hlprops := buildNextMatching_left_props X (some a) (some jQ) hremA hremQ none
        (fun _ _ h ↦ by cases h) (fun _ _ h ↦ by cases h)
      refine
        { next := next
          mistakePair := none
          mem_self := Finset.mem_insert_self (t, t) _
          potential_ineq := ?_
          left_iso_preserved := hlprops.2
          leftMatched_subset_insert := hlprops.1
          newly_isoQ_evicted_by_opt := fun c hc hrc ↦ by
            obtain ⟨x, hxc, hxg⟩ := buildNextMatching_newly_isoQ X (some a) (some jQ) hremA hremQ
              none (fun _ _ h ↦ by cases h) hremQ_out c hc hrc
            exact ⟨x, hxc, (Option.some.inj hxg) ▸ hevA⟩
          mistake_spec := fun _ _ h ↦ by cases h }
      · have hcf := card_baseEdges_add_removed X (some a) (some jQ)
        have hnc : next.edges.card = (baseEdges X (some a) (some jQ)).card + 1 :=
          buildNextMatching_card_none X (some a) (some jQ) hremA hremQ
        simp only [BipartiteMatching.phi, next.card_isoQ, X.card_isoQ, hmissA, hmissQ,
          Option.isSome_none, ↓reduceIte, Bool.false_eq_true]
        have := X.card_edges_le
        omega
    · -- **Case 4**: Miss in BOTH `optTr` (evicts `a`) and `tr` (evicts `b`)!
      push Not at hhitQ
      have hmissQ : tr.isMiss t := (tr.isMiss_iff t).mpr hhitQ
      have hevQ_ex := tr.step_evict t hhitQ hfullQ
      let b := Classical.choose hevQ_ex
      have hb : b ∈ tr.idxSet t.castSucc := (Classical.choose_spec hevQ_ex).1
      have hevQ : tr.evicted t = some b := (Classical.choose_spec hevQ_ex).2.1
      have hidxQ : tr.idxSet t.succ = insert t ((tr.idxSet t.castSucc).erase b) :=
        (Classical.choose_spec hevQ_ex).2.2
      have ⟨hremQ, hremQ_out⟩ := rem_of_insert_erase_mem hb hidxQ
      have hcardQ_eq : (tr.idxSet t.succ).card = (tr.idxSet t.castSucc).card := by
        rw [hidxQ, Finset.card_insert_of_notMem
          (fun h ↦ tr.notMem_idxSet_self t (Finset.mem_of_mem_erase h)),
          Finset.card_erase_add_one hb]
      by_cases h4bc : ∃ p : Fin T × Fin T,
          (a, p.2) ∈ X.edges ∧ (p.1, b) ∈ X.edges ∧ a ≠ p.1 ∧ b ≠ p.2
      · let a' := (Classical.choose h4bc).1
        let b' := (Classical.choose h4bc).2
        have hab' : (a, b') ∈ X.edges := (Classical.choose_spec h4bc).1
        have ha'b : (a', b) ∈ X.edges := (Classical.choose_spec h4bc).2.1
        have haa' : a ≠ a' := (Classical.choose_spec h4bc).2.2.1
        have ha'_mem_succ : a' ∈ optTr.idxSet t.succ :=
          hidxA ▸ Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨haa'.symm, X.left_mem (a',
            b) ha'b⟩)
        have ha'_ne_t : a' ≠ t := fun h ↦ optTr.notMem_idxSet_self t (h ▸ X.left_mem (a', b) ha'b)
        have hrem_eq_pair :
            X.edges.filter (fun e ↦ some e.1 = some a ∨
              some e.2 = some b) = {(a, b'), (a', b)} := by
          ext e
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨heX, h1 | h2⟩
            · exact Or.inl (X.left_inj e heX (a, b') hab' (Option.some.inj h1))
            · exact Or.inr (X.right_inj e heX (a', b) ha'b (Option.some.inj h2))
          · rintro (rfl | rfl)
            · exact ⟨hab', Or.inl rfl⟩
            · exact ⟨ha'b, Or.inr rfl⟩
        have hpair_ne : (a, b') ≠ (a', b) := fun h ↦ haa' (congrArg Prod.fst h)
        have hcf := card_baseEdges_add_removed X (some a) (some b)
        rw [hrem_eq_pair, Finset.card_pair hpair_ne] at hcf
        let nextBase := buildNextMatching X (some a) (some b) hremA hremQ none
          (fun _ _ h ↦ by cases h)
        by_cases hex_btilde : ∃ bt ∈ nextBase.isoQ, nextReq σ bt ≤ nextReq σ b
        · -- **Case 4b**: add `(a', bt)` to `nextBase`!
          let bt := Classical.choose hex_btilde
          have hbt : bt ∈ nextBase.isoQ := (Classical.choose_spec hex_btilde).1
          have hνbt : nextReq σ bt ≤ nextReq σ b := (Classical.choose_spec hex_btilde).2
          have hbt_mem_succ : bt ∈ tr.idxSet t.succ := (Finset.mem_sdiff.mp hbt).1
          have hbt_ne_t : bt ≠ t := fun h ↦
            (Finset.mem_sdiff.mp hbt).2 (Finset.mem_image.mpr ⟨(t, t), Finset.mem_insert_self _ _,
              h.symm⟩)
          have hextra_ok : ∀ a₀ b₀, some (a', bt) = some (a₀, b₀) →
              a₀ ∈ optTr.idxSet t.succ ∧ b₀ ∈ tr.idxSet t.succ ∧ a₀ ≠ t ∧ b₀ ≠ t ∧
              nextReq σ b₀ ≤ nextReq σ a₀ ∧
              (∀ e ∈ X.edges, some e.1 ≠ some a → some e.2 ≠ some b → e.1 ≠ a₀ ∧ e.2 ≠ b₀) := by
            intro a₀ b₀ heq
            rcases Prod.mk.inj (Option.some.inj heq) with ⟨rfl, rfl⟩
            refine ⟨ha'_mem_succ, hbt_mem_succ, ha'_ne_t, hbt_ne_t,
              hνbt.trans (X.nextReq_ge _ ha'b), fun e heX h1 h2 ↦ ⟨?_, ?_⟩⟩
            · intro h1'
              exact h2 (congrArg (fun p : Fin T × Fin T ↦ some p.2) (X.left_inj e heX (a',
                b) ha'b h1'))
            · intro h2'
              exact (Finset.mem_sdiff.mp hbt).2 (Finset.mem_image.mpr ⟨e, Finset.mem_insert_of_mem
                (Finset.mem_filter.mpr ⟨heX, h1, h2⟩), h2'⟩)
          let next := buildNextMatching X (some a) (some b) hremA hremQ (some (a', bt)) hextra_ok
          have hbase_nab : (a', bt) ∉ baseEdges X (some a) (some b) := fun h ↦
            (Finset.mem_sdiff.mp hbt).2 (Finset.mem_image.mpr ⟨(a', bt), Finset.mem_insert_of_mem h,
              rfl⟩)
          have hbase_nt2 : (t, t) ∉ insert (a', bt) (baseEdges X (some a) (some b)) := by
            intro h
            rcases Finset.mem_insert.mp h with heq | h'
            · exact ha'_ne_t (congrArg Prod.fst heq).symm
            · exact tr.notMem_idxSet_self t (X.right_mem _ (Finset.mem_filter.mp h').1)
          have hnext_card : next.edges.card = (baseEdges X (some a) (some b)).card + 2 := by
            change (insert (t, t) (insert (a', bt) (baseEdges X (some a) (some b)))).card = _
            rw [Finset.card_insert_of_notMem hbase_nt2, Finset.card_insert_of_notMem hbase_nab]
          have hlprops := buildNextMatching_left_props X (some a) (some b) hremA hremQ
            (some (a', bt)) hextra_ok fun a₀ _ h ↦ by
              rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, rfl⟩
              exact Finset.mem_image.mpr ⟨(a', b), ha'b, rfl⟩
          refine
            { next := next
              mistakePair := none
              mem_self := Finset.mem_insert_self (t, t) _
              potential_ineq := ?_
              left_iso_preserved := hlprops.2
              leftMatched_subset_insert := hlprops.1
              newly_isoQ_evicted_by_opt := fun c hc hrc ↦ by
                obtain ⟨x, hxc, hxg⟩ := buildNextMatching_newly_isoQ X (some a) (some b) hremA
                  hremQ (some (a', bt)) hextra_ok hremQ_out c hc hrc
                exact ⟨x, hxc, (Option.some.inj hxg) ▸ hevA⟩
              mistake_spec := fun _ _ h ↦ by cases h }
          · simp only [BipartiteMatching.phi, next.card_isoQ, X.card_isoQ, hmissA, hmissQ,
              Option.isSome_none, ↓reduceIte, Bool.false_eq_true]
            have := X.card_edges_le
            omega
        · -- **Case 4c**: every `c ∈ nextBase.isoQ` has `ν(b) < ν(c)` — record `(a', b)`!
          push Not at hex_btilde
          have ha'_iso : a' ∈ nextBase.isoA := by
            refine Finset.mem_sdiff.mpr ⟨ha'_mem_succ, ?_⟩
            intro hmem
            obtain ⟨e, he, he1⟩ := Finset.mem_image.mp hmem
            rcases Finset.mem_insert.mp he with rfl | he'
            · exact ha'_ne_t he1.symm
            · obtain ⟨heX, _, hne2⟩ := Finset.mem_filter.mp he'
              exact hne2 (congrArg (fun p : Fin T × Fin T ↦ some p.2) (X.left_inj e heX (a',
                b) ha'b he1))
          have hlprops := buildNextMatching_left_props X (some a) (some b) hremA hremQ none
            (fun _ _ h ↦ by cases h) (fun _ _ h ↦ by cases h)
          refine
            { next := nextBase
              mistakePair := some (a', b)
              mem_self := Finset.mem_insert_self (t, t) _
              potential_ineq := ?_
              left_iso_preserved := hlprops.2
              leftMatched_subset_insert := hlprops.1
              newly_isoQ_evicted_by_opt := fun c hc hrc ↦ by
                obtain ⟨x, hxc, hxg⟩ := buildNextMatching_newly_isoQ X (some a) (some b) hremA
                  hremQ none (fun _ _ h ↦ by cases h) hremQ_out c hc hrc
                exact ⟨x, hxc, (Option.some.inj hxg) ▸ hevA⟩
              mistake_spec := ?_ }
          · have hnc : nextBase.edges.card = (baseEdges X (some a) (some b)).card + 1 :=
              buildNextMatching_card_none X (some a) (some b) hremA hremQ
            simp only [BipartiteMatching.phi, nextBase.card_isoQ, X.card_isoQ, hmissA, hmissQ,
              Option.isSome_some, ↓reduceIte]
            have := X.card_edges_le
            omega
          · intro h_b b₀ heq
            rcases Prod.mk.inj (Option.some.inj heq) with ⟨rfl, rfl⟩
            refine ⟨hevQ, ha'b, ha'_iso, fun c hc ↦ ?_⟩
            obtain ⟨hcQ, hcnot⟩ := Finset.mem_sdiff.mp hc
            have hct : c ≠ t := fun h ↦ hcnot (Finset.mem_image.mpr ⟨(t, t),
              Finset.mem_insert_self _ _, h.symm⟩)
            rw [hidxQ] at hcQ
            exact ⟨Finset.mem_of_mem_erase ((Finset.mem_insert.mp hcQ).resolve_left hct),
              hex_btilde c hc⟩
      · -- **Case 4a**: at least one of `a`, `b` is isolated, or `(a, b) ∈ X`!
        let next := buildNextMatching X (some a) (some b) hremA hremQ none (fun _ _ h ↦ by cases h)
        have hrem_le : (X.edges.filter (fun e ↦ some e.1 = some a ∨
          some e.2 = some b)).card ≤ 1 := by
          rw [Finset.card_le_one]
          intro e₁ he₁ e₂ he₂
          obtain ⟨hX₁, hor₁⟩ := Finset.mem_filter.mp he₁
          obtain ⟨hX₂, hor₂⟩ := Finset.mem_filter.mp he₂
          rcases hor₁ with h1₁ | h2₁ <;> rcases hor₂ with h1₂ | h2₂
          · exact X.left_inj e₁ hX₁ e₂ hX₂ ((Option.some.inj h1₁).trans (Option.some.inj h1₂).symm)
          · by_contra hne
            have ha1 : e₁.1 = a := Option.some.inj h1₁
            have hb2 : e₂.2 = b := Option.some.inj h2₂
            have hne_a : a ≠ e₂.1 := fun h ↦ hne (X.left_inj e₁ hX₁ e₂ hX₂ (ha1.trans h))
            have hne_b : b ≠ e₁.2 := fun h ↦ hne (X.right_inj e₁ hX₁ e₂ hX₂ (h.symm.trans hb2.symm))
            exact h4bc ⟨(e₂.1, e₁.2), ha1 ▸ hX₁, hb2 ▸ hX₂, hne_a, hne_b⟩
          · by_contra hne
            have hb1 : e₁.2 = b := Option.some.inj h2₁
            have ha2 : e₂.1 = a := Option.some.inj h1₂
            have hne_a : a ≠ e₁.1 := fun h ↦ hne (X.left_inj e₁ hX₁ e₂ hX₂ (h.symm.trans ha2.symm))
            have hne_b : b ≠ e₂.2 := fun h ↦ hne (X.right_inj e₁ hX₁ e₂ hX₂ (hb1.trans h))
            exact h4bc ⟨(e₁.1, e₂.2), ha2 ▸ hX₂, hb1 ▸ hX₁, hne_a, hne_b⟩
          · exact X.right_inj e₁ hX₁ e₂ hX₂ ((Option.some.inj h2₁).trans (Option.some.inj h2₂).symm)
        have hlprops := buildNextMatching_left_props X (some a) (some b) hremA hremQ none
          (fun _ _ h ↦ by cases h) (fun _ _ h ↦ by cases h)
        refine
          { next := next
            mistakePair := none
            mem_self := Finset.mem_insert_self (t, t) _
            potential_ineq := ?_
            left_iso_preserved := hlprops.2
            leftMatched_subset_insert := hlprops.1
            newly_isoQ_evicted_by_opt := fun c hc hrc ↦ by
              obtain ⟨x, hxc, hxg⟩ := buildNextMatching_newly_isoQ X (some a) (some b) hremA hremQ
                none (fun _ _ h ↦ by cases h) hremQ_out c hc hrc
              exact ⟨x, hxc, (Option.some.inj hxg) ▸ hevA⟩
            mistake_spec := fun _ _ h ↦ by cases h }
        · have hcf := card_baseEdges_add_removed X (some a) (some b)
          have hnc : next.edges.card = (baseEdges X (some a) (some b)).card + 1 :=
            buildNextMatching_card_none X (some a) (some b) hremA hremQ
          simp only [BipartiteMatching.phi, next.card_isoQ, X.card_isoQ, hmissA, hmissQ,
            Option.isSome_none, ↓reduceIte, Bool.false_eq_true]
          have := X.card_edges_le
          omega

/-- Initial empty matching `X(0)` between empty caches `ℐ_A(0) = ℐ_Q(0) = ∅`. -/
def initialMatching (optTr tr : CacheTrace k σ) : BipartiteMatching optTr tr 0 where
  edges := ∅
  left_mem _ h := absurd h (Finset.notMem_empty _)
  right_mem _ h := absurd h (Finset.notMem_empty _)
  left_inj _ h := absurd h (Finset.notMem_empty _)
  right_inj _ h := absurd h (Finset.notMem_empty _)
  nextReq_ge _ h := absurd h (Finset.notMem_empty _)

/-- Recursive sequence of bipartite matchings `X(0), X(1), ..., X(T)` generated by `matchStep`. -/
noncomputable def matchingSeq (optTr tr : CacheTrace k σ) :
    (t : Fin (T + 1)) → BipartiteMatching optTr tr t :=
  Fin.induction (initialMatching optTr tr) fun t X ↦ (matchStep optTr tr t X).next

/-- The step result at step `t` along `matchingSeq optTr tr`. -/
noncomputable def matchingStepAt (optTr tr : CacheTrace k σ) (t : Fin T) :
    MatchStepResult optTr tr t (matchingSeq optTr tr t.castSucc) :=
  matchStep optTr tr t (matchingSeq optTr tr t.castSucc)

theorem matchingSeq_zero (optTr tr : CacheTrace k σ) :
    matchingSeq optTr tr 0 = initialMatching optTr tr :=
  Fin.induction_zero _ _

theorem matchingSeq_succ (optTr tr : CacheTrace k σ) (t : Fin T) :
    matchingSeq optTr tr t.succ = (matchingStepAt optTr tr t).next :=
  Fin.induction_succ _ _ t

/-- Telescoping invariant of `Lemma_ErrorGraphExistence` (`Lemma1MainIneq`):
`OBJ_Q(m) + Φ(m) ≤ OBJ_A(m) + #{t < m | mistakePair t is some}`. -/
theorem matchingSeq_obj_add_phi_le (optTr tr : CacheTrace k σ) (m : Fin (T + 1)) :
    tr.objUpTo m + (matchingSeq optTr tr m).phi ≤
      optTr.objUpTo m +
        (Finset.univ.filter (fun t : Fin T ↦
          t.val < m.val ∧ (matchingStepAt optTr tr t).mistakePair.isSome)).card := by
  induction m using Fin.induction with
  | zero =>
    simp only [CacheTrace.objUpTo_zero, matchingSeq_zero, BipartiteMatching.phi,
      BipartiteMatching.card_isoQ, initialMatching, tr.idxSet_zero, Finset.card_empty,
      Nat.sub_zero, Nat.add_zero, Nat.zero_le]
  | succ t ih =>
    rw [tr.objUpTo_succ, optTr.objUpTo_succ, matchingSeq_succ]
    have hstep := (matchingStepAt optTr tr t).potential_ineq
    have hfilt :
        (Finset.univ.filter (fun s : Fin T ↦
          s.val < t.succ.val ∧ (matchingStepAt optTr tr s).mistakePair.isSome)).card =
        (Finset.univ.filter (fun s : Fin T ↦
          s.val < t.castSucc.val ∧ (matchingStepAt optTr tr s).mistakePair.isSome)).card +
        if (matchingStepAt optTr tr t).mistakePair.isSome then 1 else 0 := by
      have hsub :
          Finset.univ.filter (fun s : Fin T ↦
            s.val < t.succ.val ∧ (matchingStepAt optTr tr s).mistakePair.isSome) =
          (Finset.univ.filter (fun s : Fin T ↦
            s.val < t.castSucc.val ∧ (matchingStepAt optTr tr s).mistakePair.isSome)) ∪
          (if (matchingStepAt optTr tr t).mistakePair.isSome then {t} else ∅) := by
        ext s
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.val_succ, Fin.val_castSucc]
        by_cases hst : s = t
        · subst hst
          by_cases hm : (matchingStepAt optTr tr s).mistakePair.isSome <;> simp [hm]
        · have hne : s.val ≠ t.val := fun h ↦ hst (Fin.ext h)
          by_cases hm : (matchingStepAt optTr tr t).mistakePair.isSome <;> simp [hm, hst] <;> omega
      rw [hsub, Finset.card_union_of_disjoint]
      · split_ifs <;> simp
      · rw [Finset.disjoint_left]
        intro s hs₁ hs₂
        have hlt := (Finset.mem_filter.mp hs₁).2.1
        split_ifs at hs₂ with hm
        · simp only [Finset.mem_singleton] at hs₂
          subst hs₂
          exact Nat.lt_irrefl _ hlt
        · exact absurd hs₂ (Finset.notMem_empty s)
    rw [hfilt]
    omega

/-- **Lemma 6.4 (`Lemma_ErrorGraphExistence`, general reference trace)**:
For any two feasible executions `optTr, tr : CacheTrace k σ`, there exists an eviction graph `H`
for `tr` such that `tr.obj ≤ optTr.obj + H.edges.card`. -/
theorem lemma_errorGraphExistence_of_trace (optTr tr : CacheTrace k σ) :
    ∃ H : EvictionGraph tr, tr.obj ≤ optTr.obj + H.edges.card := by
  classical
  let MSteps := Finset.univ.filter (fun t : Fin T ↦ (matchingStepAt optTr tr t).mistakePair.isSome)
  have hex_edge : ∀ t : Fin T, (matchingStepAt optTr tr t).mistakePair.isSome →
      ∃ i j : Fin T, tr.evicted t = some j ∧ i ∈ tr.idxSet t.castSucc ∧
        nextReq σ j < nextReq σ i := by
    intro t ht
    obtain ⟨⟨h_b, b⟩, hmp⟩ := Option.isSome_iff_exists.mp ht
    obtain ⟨hev, _, hhb, hall⟩ := (matchingStepAt optTr tr t).mistake_spec h_b b hmp
    have hpos : 0 < (matchingStepAt optTr tr t).next.isoQ.card := by
      rw [← (matchingStepAt optTr tr t).next.card_isoA_eq_card_isoQ]
      exact Finset.card_pos.mpr ⟨h_b, hhb⟩
    obtain ⟨c, hc⟩ := Finset.card_pos.mp hpos
    exact ⟨c, b, hev, (hall c hc).1, (hall c hc).2⟩
  let edgeOf (t : Fin T) : Fin T × Fin T :=
    if ht : (matchingStepAt optTr tr t).mistakePair.isSome then
      let i := Classical.choose (hex_edge t ht)
      let j := Classical.choose (Classical.choose_spec (hex_edge t ht))
      (i, j)
    else (t, t)
  have hedgeOf_spec : ∀ t ∈ MSteps,
      tr.evicted t = some (edgeOf t).2 ∧ (edgeOf t).1 ∈ tr.idxSet t.castSucc ∧
        nextReq σ (edgeOf t).2 < nextReq σ (edgeOf t).1 := by
    intro t ht
    have hsome : (matchingStepAt optTr tr t).mistakePair.isSome := (Finset.mem_filter.mp ht).2
    simp only [edgeOf, hsome, ↓reduceDIte]
    exact Classical.choose_spec (Classical.choose_spec (hex_edge t hsome))
  have hinj : Set.InjOn edgeOf (MSteps : Set (Fin T)) := by
    intro t₁ ht₁ t₂ ht₂ heq
    have h₁ := (hedgeOf_spec t₁ ht₁).1
    have h₂ := (hedgeOf_spec t₂ ht₂).1
    rw [heq] at h₁
    exact tr.eq_of_evicted_eq_some h₁ h₂
  let H : EvictionGraph tr :=
    { edges := MSteps.image edgeOf
      edge_valid := by
        intro e he
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp he
        exact ⟨t, hedgeOf_spec t ht⟩
      inDegree_le_one := by
        intro i₁ i₂ j h₁ h₂
        obtain ⟨t₁, ht₁, he₁⟩ := Finset.mem_image.mp h₁
        obtain ⟨t₂, ht₂, he₂⟩ := Finset.mem_image.mp h₂
        have hev₁ : tr.evicted t₁ = some j := by
          have := (hedgeOf_spec t₁ ht₁).1
          rwa [congrArg Prod.snd he₁] at this
        have hev₂ : tr.evicted t₂ = some j := by
          have := (hedgeOf_spec t₂ ht₂).1
          rwa [congrArg Prod.snd he₂] at this
        have ht_eq := tr.eq_of_evicted_eq_some hev₁ hev₂
        subst ht_eq
        exact (congrArg Prod.fst he₁).symm.trans (congrArg Prod.fst he₂) }
  refine ⟨H, ?_⟩
  have hlast := matchingSeq_obj_add_phi_le optTr tr (Fin.last T)
  rw [tr.objUpTo_last, optTr.objUpTo_last] at hlast
  have hfilt_eq : Finset.univ.filter (fun t : Fin T ↦
      t.val < (Fin.last T).val ∧ (matchingStepAt optTr tr t).mistakePair.isSome) = MSteps := by
    ext t
    simp [MSteps]
  rw [hfilt_eq] at hlast
  have hcard_H : H.edges.card = MSteps.card := Finset.card_image_of_injOn hinj
  omega

/-- **Lemma 6.4 (`Lemma_ErrorGraphExistence`)**:
For any cache capacity `k > 0` and any feasible execution `tr : CacheTrace k σ`, there exists an
eviction graph `H` for `tr` such that `tr.obj ≤ opt hk σ + H.edges.card`. -/
theorem lemma_errorGraphExistence (hk : 0 < k) (tr : CacheTrace k σ) :
    ∃ H : EvictionGraph tr, tr.obj ≤ opt hk σ + H.edges.card := by
  rw [opt_eq]
  exact lemma_errorGraphExistence_of_trace (beladyTrace hk σ) tr

/-! ### Belady's Optimality Theorem -/

/-- **Belady's optimality theorem (among `CacheTrace` executions)**:
Every Belady execution minimizes the number of cache misses among all feasible executions. -/
theorem belady_optimal {belTr tr : CacheTrace k σ} (hbel : IsBelady belTr) :
    belTr.obj ≤ tr.obj := by
  obtain ⟨H, hle⟩ := lemma_errorGraphExistence_of_trace tr belTr
  have hempty : H.edges = ∅ := by
    ext e
    simp only [Finset.notMem_empty, iff_false]
    intro he
    obtain ⟨t, hev, hi, hlt⟩ := H.edge_valid e he
    exact not_le_of_gt hlt (hbel.le hev hi)
  rw [hempty, Finset.card_empty, Nat.add_zero] at hle
  exact hle

/-- `opt hk σ` is at most the miss count of any feasible execution `tr : CacheTrace k σ`. -/
theorem opt_le_obj (hk : 0 < k) (tr : CacheTrace k σ) : opt hk σ ≤ tr.obj := by
  rw [opt_eq]
  exact belady_optimal (isBelady_beladyTrace hk σ)

/-! ### Corollary 6.5 (`Cor_1`) -/

/-- Key edge-counting bound for `BlindOracle`: in any eviction graph `H` where every edge
satisfies `ω e.1 ≤ ω e.2`, `|E| ≤ η`. -/
theorem card_edges_le_totalLoss_of_omega_le {ω : Fin T → ℝ} {tr : CacheTrace k σ}
    (H : EvictionGraph tr) (hω : ∀ e ∈ H.edges, ω e.1 ≤ ω e.2) :
    (H.edges.card : ℝ) ≤ totalLoss σ ω := by
  have hvertex : ∀ i : Fin T,
      ((H.outNeighbors i).card : ℝ) ≤
        leftLoss σ ω i + ∑ j ∈ H.outNeighbors i, rightLoss σ ω j := by
    intro i
    by_cases hne : (H.outNeighbors i).Nonempty
    · obtain ⟨j₁, hj₁, hmin⟩ := (H.outNeighbors i).exists_min_image (nextReq σ) hne
      have hcard_le : (H.outNeighbors i).card ≤ nextReq σ i - nextReq σ j₁ := by
        have hinj : Set.InjOn (nextReq σ) (H.outNeighbors i : Set (Fin T)) := by
          intro a ha b hb heq
          by_contra hne_ab
          exact H.lemma_edgeProperties.2 i a b (H.mem_outNeighbors_iff.mp ha)
            (H.mem_outNeighbors_iff.mp hb) hne_ab heq
        have hsub : (H.outNeighbors i).image (nextReq σ) ⊆
            Finset.Ico (nextReq σ j₁) (nextReq σ i) := by
          intro v hv
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
          exact Finset.mem_Ico.mpr ⟨hmin j hj, H.nextReq_lt_of_mem (H.mem_outNeighbors_iff.mp hj)⟩
        calc (H.outNeighbors i).card
            = ((H.outNeighbors i).image (nextReq σ)).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.Ico (nextReq σ j₁) (nextReq σ i)).card := Finset.card_le_card hsub
          _ = nextReq σ i - nextReq σ j₁ := Nat.card_Ico _ _
      have hlt : nextReq σ j₁ < nextReq σ i :=
        H.nextReq_lt_of_mem (H.mem_outNeighbors_iff.mp hj₁)
      have hcard_R : ((H.outNeighbors i).card : ℝ) ≤ (nextReq σ i : ℝ) - (nextReq σ j₁ : ℝ) := by
        have h1 : (H.outNeighbors i).card + nextReq σ j₁ ≤ nextReq σ i := by omega
        have h2 : ((H.outNeighbors i).card : ℝ) + (nextReq σ j₁ : ℝ) ≤ (nextReq σ i : ℝ) := by
          exact_mod_cast h1
        linarith
      have hω₁ : ω i ≤ ω j₁ := hω (i, j₁) (H.mem_outNeighbors_iff.mp hj₁)
      have hlr : (nextReq σ i : ℝ) - (nextReq σ j₁ : ℝ) ≤
          leftLoss σ ω i + rightLoss σ ω j₁ := by
        have := sub_le_leftLoss σ ω i
        have := sub_le_rightLoss σ ω j₁
        linarith
      have hsum_ge : rightLoss σ ω j₁ ≤ ∑ j ∈ H.outNeighbors i, rightLoss σ ω j :=
        Finset.single_le_sum (fun j _ ↦ rightLoss_nonneg σ ω j) hj₁
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp only [Finset.card_empty, Nat.cast_zero, Finset.sum_empty, add_zero]
      exact leftLoss_nonneg σ ω i
  have hsum_out : (H.edges.card : ℝ) ≤
      (∑ i : Fin T, leftLoss σ ω i) + ∑ i : Fin T, ∑ j ∈ H.outNeighbors i, rightLoss σ ω j := by
    rw [← H.sum_card_outNeighbors, Nat.cast_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ hvertex i
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin T)) H.outNeighbors := by
    intro i₁ _ i₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro j hj₁ hj₂
    exact hne (H.inDegree_le_one i₁ i₂ j (H.mem_outNeighbors_iff.mp hj₁)
      (H.mem_outNeighbors_iff.mp hj₂))
  have hsum_right :
      ∑ i : Fin T, ∑ j ∈ H.outNeighbors i, rightLoss σ ω j ≤ ∑ j : Fin T, rightLoss σ ω j := by
    rw [← Finset.sum_biUnion hdisj]
    exact Finset.sum_le_univ_sum_of_nonneg fun j ↦ rightLoss_nonneg σ ω j
  have htot := sum_rightLoss_add_sum_leftLoss σ ω
  linarith

/-- **Corollary 6.5 (`Cor_1`)**:
For any `BlindOracle` execution `tr` on predictions `ω`, `OBJ_B ≤ OPT + η`. -/
theorem cor_1 {ω : Fin T → ℝ} (hk : 0 < k) {tr : CacheTrace k σ} (hB : IsBlindOracle ω tr) :
    (tr.obj : ℝ) ≤ (opt hk σ : ℝ) + totalLoss σ ω := by
  obtain ⟨H, hle⟩ := lemma_errorGraphExistence hk tr
  have hω : ∀ e ∈ H.edges, ω e.1 ≤ ω e.2 := by
    intro e he
    obtain ⟨t, hev, hi, _⟩ := H.edge_valid e he
    exact hB.le hev hi
  have hE := card_edges_le_totalLoss_of_omega_le H hω
  have hleR : (tr.obj : ℝ) ≤ (opt hk σ : ℝ) + (H.edges.card : ℝ) := by exact_mod_cast hle
  linarith

end BipartiteMatching

section ScheduleOpt

/-- **Belady's optimality theorem against `Cslib.DataStructure.Paging`**:
`opt hk σ` is at most the schedule cost of every valid offline paging schedule starting from `∅`. -/
theorem opt_le_scheduleCost {α : Type} [DecidableEq α] {k T : ℕ} (hk : 0 < k)
    {σ : Fin T → α} {states : List (Finset α)}
    (hv : (problem α k).ValidSchedule ∅ (List.ofFn σ) states) :
    opt hk σ ≤ (problem α k).scheduleCost ∅ (List.ofFn σ) states := by
  obtain ⟨tr, htr⟩ := CacheTrace.exists_le_scheduleCost hk hv
  exact (opt_le_obj hk tr).trans htr

end ScheduleOpt

end Papers.arxiv_2410_01760
