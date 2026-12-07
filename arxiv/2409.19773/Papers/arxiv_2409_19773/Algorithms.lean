module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raed Jaberi, Reham Mansour, "The problem of
   computing a $2$-T-connected spanning subgraph with minimum number of edges in directed
   graphs", arXiv:2409.19773, https://arxiv.org/abs/2409.19773. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.Query.FreeM
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2409_19773.Dominators
import Papers.arxiv_2409_19773.IndependentTrees
import Papers.arxiv_2409_19773.MinimalBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Approximation Algorithms for Minimum $2$-$T$-Connected Spanning Subgraphs (M2TC)

This module formalizes Sections 2, 3, and 4 of Raed Jaberi and Reham Mansour, *The problem of
computing a $2$-T-connected spanning subgraph with minimum number of edges in directed graphs*
(`arXiv:2409.19773`), modeling Algorithm 2.1, greedy minimal $2$-$T$-connected pruning, and
Algorithm 4.1 as explicit `Cslib.FreeM` query programs over the five graph subroutines cited in
the paper, paired with a proved canonical oracle (`canonicalM2TCOracle`) under standard Lean axioms.
For a concrete computable standard-basis `Cslib.WordRAM` implementation charging every instruction,
see `Papers.arxiv_2409_19773.WordRAMAlgos`.

## Main definitions

* `Papers.arxiv_2409_19773.M2TCSubroutine`: query signature for the graph subroutines used by
  Algorithms 2.1 and 4.1 ($2$-edge and $2$-$T$ testing, minimal $2$-vertex-connected subgraph,
  complement spanning trees, and independent spanning trees).
* `Papers.arxiv_2409_19773.IsSoundM2TCOracle`, `canonicalM2TCOracle`: soundness specification
  and proved canonical realization of `M2TCSubroutine`.
* `Papers.arxiv_2409_19773.SubroutineCostBound`: linear/quadratic subroutine cost bounds from
  Italiano–Laura–Santaroni (2012), Georgiadis–Tarjan (2005), and Georgiadis (2011) /
  Georgiadis–Italiano–Karanasiou (2020).
* `Papers.arxiv_2409_19773.algo1LiteralCase3b`: literal overwrite behavior of Algorithm 2.1
  line 22 (`main.tex:317`), refuted on `K_4`.
* `Papers.arxiv_2409_19773.algo1Prog`, `algo1`: repaired Algorithm 2.1 (omitting stray line 22).
* `Papers.arxiv_2409_19773.minimalTwoTProg`, `minimalTwoT`: greedy minimal $2$-$T$-connected
  spanning-subgraph procedure for Lemma 3.1.
* `Papers.arxiv_2409_19773.algo2Prog`, `algo2`: Algorithm 4.1 (Algorithm 2.1 followed by
  $2$-$T$-connected edge pruning).

## Main results

* `algo1LiteralCase3b_not_twoTConnected_counterexample`: concrete counterexample on `Fin 4`
  showing that the literal assignment on line 22 of Algorithm 2.1 (`main.tex:317`) can output a
  non-$2$-edge-connected (hence non-$2$-$T$-connected) subgraph.
* `algo1Prog_feasible`, `algo1_feasible`: **Lemma 2.2** (`def:outputis2Tconnected`).
* `algo1Prog_arcCount_le_eight_mul`, `algo1_arcCount_le_eight_mul`, `algo1_four_approximation`:
  **Theorem 2.3** (`def:approximationfactor4`) and its $4$-approximation guarantee.
* `algo1Prog_cost_le_quadratic`: **Theorem 2.4** ($O(m^2)$ subroutine query cost of Algorithm 2.1).
* `lemma_3_1_approx_of_minimalTwoT_edge_bound`: **Lemma 3.1** (`def:minimal2tappalgorithm`).
* `algo2Prog_spec`, `algo2_arcCount_le_eight_mul`, `algo2_four_approximation`: correctness,
  minimality, and $4$-approximation factor of Algorithm 4.1.
* `algo2Prog_cost_le_quadratic`: **Theorem 4.2** ($O(m^2)$ subroutine query cost of Algorithm 4.1,
  with lines 2–5 taking $O(n(n+m))$ queries).
* `algo2_eq_self_of_isMinimalTwoTConnected`, `arcCount_le_eight_mul_of_isMinimalTwoTConnected`:
  Section 4 observation (`main.tex:402`) that every minimal $2$-$T$-connected digraph has at most
  `8n` edges.

## References

* R. Jaberi and R. Mansour, *The problem of computing a $2$-T-connected spanning subgraph with
  minimum number of edges in directed graphs*, arXiv:2409.19773, 2024.
-/

open Cslib Relation Set TauCeti
open scoped Finset

namespace Papers.arxiv_2409_19773

public section

universe u

variable {V : Type u}

/-! ### Subroutine query interface, sound canonical oracle, and cost model -/

/-- Graph subroutines invoked by Algorithms 2.1 and 4.1 and minimal-$2$-$T$-connected pruning
(`arXiv:2409.19773`, Sections 2–4). -/
inductive M2TCSubroutine (V : Type u) : Type u → Type (u + 1)
  /-- Test whether a digraph `H` is $2$-edge-connected (`ItalianoLauraSantaroni2012`, $O(n+m)$). -/
  | testTwoEdge (H : Digraph V) : M2TCSubroutine V (ULift.{u} Bool)
  /-- Test whether a digraph `H` is $2$-$T$-connected (`ItalianoLauraSantaroni2012`, $O(n+m)$). -/
  | testTwoT (H : Digraph V) (T : Set V) : M2TCSubroutine V (ULift.{u} Bool)
  /-- Compute a minimal $2$-vertex-connected spanning subgraph (`Georgiadis12011`,
  `GeorgiadisItalianoKaranasiou2020`, $O(n^2)$). -/
  | minTwoVertex (H : Digraph V) : M2TCSubroutine V (Digraph V)
  /-- Compute a lifted spanning out-arborescence of `H \ {y}` rooted at `q` (BFS/DFS,
  $O(n+m)$). -/
  | spanningTreeCompl (H : Digraph V) (y q : V) : M2TCSubroutine V (Digraph V)
  /-- Compute two independent spanning out-arborescences of `H` rooted at `w`
  (`GeorgiadisTarjan2005`, $O(n+m)$). -/
  | independentTrees (H : Digraph V) (w : V) : M2TCSubroutine V (Digraph V × Digraph V)

/-- Correctness specification for an oracle answering `M2TCSubroutine V` queries. -/
def IsSoundM2TCOracle (oracle : {ι : Type u} → M2TCSubroutine V ι → ι) : Prop :=
  (∀ H : Digraph V, (oracle (.testTwoEdge H)).down = true ↔ IsTwoEdgeConnected H) ∧
  (∀ (H : Digraph V) (T : Set V), (oracle (.testTwoT H T)).down = true ↔ IsTwoTConnected H T) ∧
  (∀ H : Digraph V, IsTwoVertexConnected H →
    oracle (.minTwoVertex H) ≤ H ∧ IsMinimalTwoVertexConnected (oracle (.minTwoVertex H))) ∧
  (∀ (H : Digraph V) (y q : V) (hqy : q ≠ y),
    (∀ x : ↑({y}ᶜ : Set V), ReflTransGen (H.induce ({y}ᶜ : Set V)).Adj ⟨q, by simpa using hqy⟩ x) →
    ∃ T : Digraph ({y}ᶜ : Set V), T ≤ H.induce ({y}ᶜ : Set V) ∧
      T.IsOutArborescence ⟨q, by simpa using hqy⟩ ∧
      oracle (.spanningTreeCompl H y q) = liftComplDigraph y T) ∧
  (∀ (H : Digraph V) (w : V), (∀ v : V, ReflTransGen H.Adj w v) →
    AreIndependentSpanningTrees H w
      (oracle (.independentTrees H w)).1 (oracle (.independentTrees H w)).2)

/-- Characterization of `IsSoundM2TCOracle`. -/
theorem isSoundM2TCOracle_iff {oracle : {ι : Type u} → M2TCSubroutine V ι → ι} :
    IsSoundM2TCOracle oracle ↔
      (∀ H : Digraph V, (oracle (.testTwoEdge H)).down = true ↔ IsTwoEdgeConnected H) ∧
      (∀ (H : Digraph V) (T : Set V),
        (oracle (.testTwoT H T)).down = true ↔ IsTwoTConnected H T) ∧
      (∀ H : Digraph V, IsTwoVertexConnected H →
        oracle (.minTwoVertex H) ≤ H ∧ IsMinimalTwoVertexConnected (oracle (.minTwoVertex H))) ∧
      (∀ (H : Digraph V) (y q : V) (hqy : q ≠ y),
        (∀ x : ↑({y}ᶜ : Set V),
          ReflTransGen (H.induce ({y}ᶜ : Set V)).Adj ⟨q, by simpa using hqy⟩ x) →
        ∃ T : Digraph ({y}ᶜ : Set V), T ≤ H.induce ({y}ᶜ : Set V) ∧
          T.IsOutArborescence ⟨q, by simpa using hqy⟩ ∧
          oracle (.spanningTreeCompl H y q) = liftComplDigraph y T) ∧
      (∀ (H : Digraph V) (w : V), (∀ v : V, ReflTransGen H.Adj w v) →
        AreIndependentSpanningTrees H w
          (oracle (.independentTrees H w)).1 (oracle (.independentTrees H w)).2) :=
  Iff.rfl

/-- Canonical sound oracle for `M2TCSubroutine V` on a finite vertex type, constructed directly
from our proved existence theorems under standard Lean axioms. -/
noncomputable def canonicalM2TCOracle [Finite V] {ι : Type u} (q : M2TCSubroutine V ι) : ι := by
  classical
  exact match q with
  | .testTwoEdge H => ULift.up (decide (IsTwoEdgeConnected H))
  | .testTwoT H T => ULift.up (decide (IsTwoTConnected H T))
  | .minTwoVertex H =>
      if h : IsTwoVertexConnected H then (exists_isMinimalTwoVertexConnected_le h).choose else H
  | .spanningTreeCompl H y q =>
      if h : ∃ hqy : q ≠ y, ∀ x : ↑({y}ᶜ : Set V),
          ReflTransGen (H.induce ({y}ᶜ : Set V)).Adj ⟨q, by simpa using hqy⟩ x then
        liftComplDigraph y (exists_isOutArborescence_of_reachable h.2).choose
      else ⊥
  | .independentTrees H w =>
      if h : ∀ v : V, ReflTransGen H.Adj w v then
        let T₁ := (exists_independentSpanningTrees h).choose
        let T₂ := (exists_independentSpanningTrees h).choose_spec.choose
        (T₁, T₂)
      else (⊥, ⊥)

/-- `canonicalM2TCOracle` satisfies `IsSoundM2TCOracle`. -/
theorem isSoundM2TCOracle_canonical [Finite V] :
    IsSoundM2TCOracle (canonicalM2TCOracle (V := V)) := by
  classical
  rw [isSoundM2TCOracle_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro H
    simp [canonicalM2TCOracle]
  · intro H T
    simp [canonicalM2TCOracle]
  · intro H hH
    simp only [canonicalM2TCOracle, hH, ↓reduceDIte]
    exact (exists_isMinimalTwoVertexConnected_le hH).choose_spec
  · intro H y q hqy hreach
    have hex : ∃ hqy' : q ≠ y, ∀ x : ↑({y}ᶜ : Set V),
        ReflTransGen (H.induce ({y}ᶜ : Set V)).Adj ⟨q, by simpa using hqy'⟩ x := ⟨hqy, hreach⟩
    simp only [canonicalM2TCOracle, hex, ↓reduceDIte]
    exact ⟨(exists_isOutArborescence_of_reachable hex.2).choose,
      (exists_isOutArborescence_of_reachable hex.2).choose_spec.1,
      (exists_isOutArborescence_of_reachable hex.2).choose_spec.2, rfl⟩
  · intro H w hw
    simp only [canonicalM2TCOracle]
    split_ifs
    exact (exists_independentSpanningTrees hw).choose_spec.choose_spec

/-- Linear/quadratic cost bounds for `M2TCSubroutine V` matching the literature bounds cited in
Theorems 2.4 and 4.2 (`main.tex:362, 400`). -/
def SubroutineCostBound [Fintype V] (C : ℕ)
    (weight : {ι : Type u} → M2TCSubroutine V ι → ℕ) : Prop :=
  (∀ H : Digraph V, weight (.testTwoEdge H) ≤ C * (Fintype.card V + arcCount H)) ∧
  (∀ (H : Digraph V) (T : Set V), weight (.testTwoT H T) ≤ C * (Fintype.card V + arcCount H)) ∧
  (∀ H : Digraph V, weight (.minTwoVertex H) ≤ C * Fintype.card V ^ 2) ∧
  (∀ (H : Digraph V) (y q : V),
    weight (.spanningTreeCompl H y q) ≤ C * (Fintype.card V + arcCount H)) ∧
  (∀ (H : Digraph V) (w : V),
    weight (.independentTrees H w) ≤ C * (Fintype.card V + arcCount H))

/-- Characterization of `SubroutineCostBound`. -/
theorem subroutineCostBound_iff [Fintype V] {C : ℕ}
    {weight : {ι : Type u} → M2TCSubroutine V ι → ℕ} :
    SubroutineCostBound C weight ↔
      (∀ H : Digraph V, weight (.testTwoEdge H) ≤ C * (Fintype.card V + arcCount H)) ∧
      (∀ (H : Digraph V) (T : Set V),
        weight (.testTwoT H T) ≤ C * (Fintype.card V + arcCount H)) ∧
      (∀ H : Digraph V, weight (.minTwoVertex H) ≤ C * Fintype.card V ^ 2) ∧
      (∀ (H : Digraph V) (y q : V),
        weight (.spanningTreeCompl H y q) ≤ C * (Fintype.card V + arcCount H)) ∧
      (∀ (H : Digraph V) (w : V),
        weight (.independentTrees H w) ≤ C * (Fintype.card V + arcCount H)) :=
  Iff.rfl

/-! ### Finite enumeration helpers and edge-pruning `FreeM` combinators -/

/-- Canonical enumeration of a `Finset` via `Quot.out` on its underlying `Multiset`. -/
private noncomputable def finsetToList {α : Type*} (s : Finset α) : List α :=
  s.val.out

private theorem mem_finsetToList_iff {α : Type*} {s : Finset α} {x : α} :
    x ∈ finsetToList s ↔ x ∈ s := by
  change x ∈ s.val.out ↔ x ∈ s.val
  have hq : (s.val.out : Multiset α) = s.val := Quot.out_eq s.val
  conv_rhs => rw [← hq]
  exact Multiset.mem_coe.symm

private theorem finsetToList_length {α : Type*} (s : Finset α) :
    (finsetToList s).length = #s := by
  have hq : (s.val.out : Multiset α) = s.val := Quot.out_eq s.val
  change s.val.out.length = s.val.card
  conv_rhs => rw [← hq]
  exact (Multiset.coe_card _).symm

/-- Canonical `Finset` corresponding to a `Set V` on a finite type. -/
private noncomputable def setFinset [Fintype V] (T : Set V) : Finset V := by
  classical
  exact Finset.univ.filter fun x : V ↦ x ∈ T

private theorem mem_setFinset_iff [Fintype V] {T : Set V} {x : V} :
    x ∈ setFinset T ↔ x ∈ T := by
  classical
  unfold setFinset
  simp

/-- Canonical list of directed edges of a finite digraph `H`. -/
noncomputable def arcList [Fintype V] (H : Digraph V) : List (V × V) := by
  classical
  exact finsetToList (Finset.univ.filter fun p : V × V ↦ H.Adj p.1 p.2)

/-- Membership in `arcList H` coincides with adjacency in `H`. -/
theorem mem_arcList_iff [Fintype V] {H : Digraph V} {p : V × V} :
    p ∈ arcList H ↔ H.Adj p.1 p.2 := by
  classical
  unfold arcList
  rw [mem_finsetToList_iff]
  simp

/-- The length of `arcList H` equals `arcCount H`. -/
theorem arcList_length [Fintype V] (H : Digraph V) : (arcList H).length = arcCount H := by
  classical
  unfold arcList
  rw [finsetToList_length, arcCount_eq_card_filter]

/-- Greedy $2$-edge-connected edge-pruning loop over a candidate edge list. -/
def pruneTwoEdgeProg (H : Digraph V) : List (V × V) → FreeM (M2TCSubroutine V) (Digraph V)
  | [] => pure H
  | (u, v) :: es => do
      let b ← FreeM.lift (.testTwoEdge (H \ edgeDigraph u v))
      if b.down then
        pruneTwoEdgeProg (H \ edgeDigraph u v) es
      else
        pruneTwoEdgeProg H es

/-- Greedy $2$-$T$-connected edge-pruning loop over a candidate edge list (Lemma 3.1 and
Algorithm 4.1 lines 2–4). -/
def pruneTwoTProg (T : Set V) (H : Digraph V) : List (V × V) → FreeM (M2TCSubroutine V) (Digraph V)
  | [] => pure H
  | (u, v) :: es => do
      let b ← FreeM.lift (.testTwoT (H \ edgeDigraph u v) T)
      if b.down then
        pruneTwoTProg T (H \ edgeDigraph u v) es
      else
        pruneTwoTProg T H es

/-- Algorithm 2.1 lines 8–15 loop: for each `y ∈ ys`, add a spanning out-arborescence of `G \ {y}`
rooted at `q y` and the reversal of a spanning out-arborescence of `G^R \ {y}` rooted at `q y`. -/
def case3aLoopProg (G : Digraph V) (q : V → V) (H : Digraph V) :
    List V → FreeM (M2TCSubroutine V) (Digraph V)
  | [] => pure H
  | y :: ys => do
      let T₁ ← FreeM.lift (.spanningTreeCompl G y (q y))
      let T₂ ← FreeM.lift (.spanningTreeCompl G.reverse y (q y))
      case3aLoopProg G q (H ⊔ T₁ ⊔ T₂.reverse) ys

private theorem pruneTwoEdgeProg_spec {oracle : {ι : Type u} → M2TCSubroutine V ι → ι}
    (hsound : IsSoundM2TCOracle oracle) {H : Digraph V} (hH : IsTwoEdgeConnected H)
    (es : List (V × V)) :
    let M := FreeM.eval oracle (pruneTwoEdgeProg H es)
    M ≤ H ∧ IsTwoEdgeConnected M ∧
      ∀ u v : V, (u, v) ∈ es → M.Adj u v → ¬ IsTwoEdgeConnected (M \ edgeDigraph u v) := by
  induction es generalizing H with
  | nil =>
    exact ⟨le_rfl, hH, fun _ _ h _ ↦ False.elim (List.not_mem_nil h)⟩
  | cons e es ih =>
    rcases e with ⟨u, v⟩
    simp only [pruneTwoEdgeProg, FreeM.eval_liftBind]
    have htest := (isSoundM2TCOracle_iff.mp hsound).1 (H \ edgeDigraph u v)
    by_cases hdel : (oracle (.testTwoEdge (H \ edgeDigraph u v))).down = true
    · simp only [hdel, ↓reduceIte]
      have hH' : IsTwoEdgeConnected (H \ edgeDigraph u v) := htest.mp hdel
      obtain ⟨hle, h2e, hmin⟩ := ih hH'
      refine ⟨hle.trans sdiff_le, h2e, fun a b hab hMab ↦ ?_⟩
      rcases List.mem_cons.mp hab with heq | hmem
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact ((hle hMab).2 ⟨rfl, rfl⟩).elim
      · exact hmin a b hmem hMab
    · have hf : (oracle (.testTwoEdge (H \ edgeDigraph u v))).down = false :=
        Bool.eq_false_iff.mpr hdel
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hle, h2e, hmin⟩ := ih hH
      refine ⟨hle, h2e, fun a b hab hMab ↦ ?_⟩
      rcases List.mem_cons.mp hab with heq | hmem
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        intro hMdel
        exact hdel (htest.mpr (hMdel.mono (sdiff_le_sdiff_right hle)))
      · exact hmin a b hmem hMab

private theorem pruneTwoEdgeProg_cost [Fintype V]
    {oracle : {ι : Type u} → M2TCSubroutine V ι → ι}
    {weight : {ι : Type u} → M2TCSubroutine V ι → ℕ} {C : ℕ}
    (hcost : SubroutineCostBound C weight) (H : Digraph V) (es : List (V × V)) :
    FreeM.cost oracle weight (pruneTwoEdgeProg H es) ≤
      es.length * (C * (Fintype.card V + arcCount H)) := by
  induction es generalizing H with
  | nil => simp [pruneTwoEdgeProg]
  | cons e es ih =>
    rcases e with ⟨u, v⟩
    simp only [pruneTwoEdgeProg, FreeM.cost_liftBind, List.length_cons]
    have hw : weight (.testTwoEdge (H \ edgeDigraph u v)) ≤
        C * (Fintype.card V + arcCount H) := by
      have h1 := (subroutineCostBound_iff.mp hcost).1 (H \ edgeDigraph u v)
      have h2 : arcCount (H \ edgeDigraph u v) ≤ arcCount H := arcCount_mono sdiff_le
      exact h1.trans (Nat.mul_le_mul_left C (Nat.add_le_add_left h2 _))
    split_ifs
    · have hih := ih (H \ edgeDigraph u v)
      have h2 : arcCount (H \ edgeDigraph u v) ≤ arcCount H := arcCount_mono sdiff_le
      have hih' : FreeM.cost oracle weight (pruneTwoEdgeProg (H \ edgeDigraph u v) es) ≤
          es.length * (C * (Fintype.card V + arcCount H)) :=
        hih.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left C (Nat.add_le_add_left h2 _)))
      rw [Nat.add_mul, one_mul]
      omega
    · have hih := ih H
      rw [Nat.add_mul, one_mul]
      omega

private theorem pruneTwoTProg_spec {oracle : {ι : Type u} → M2TCSubroutine V ι → ι}
    (hsound : IsSoundM2TCOracle oracle) {T : Set V} {H : Digraph V} (hH : IsTwoTConnected H T)
    (es : List (V × V)) :
    let M := FreeM.eval oracle (pruneTwoTProg T H es)
    M ≤ H ∧ IsTwoTConnected M T ∧
      ∀ u v : V, (u, v) ∈ es → M.Adj u v → ¬ IsTwoTConnected (M \ edgeDigraph u v) T := by
  induction es generalizing H with
  | nil =>
    exact ⟨le_rfl, hH, fun _ _ h _ ↦ False.elim (List.not_mem_nil h)⟩
  | cons e es ih =>
    rcases e with ⟨u, v⟩
    simp only [pruneTwoTProg, FreeM.eval_liftBind]
    have htest := (isSoundM2TCOracle_iff.mp hsound).2.1 (H \ edgeDigraph u v) T
    by_cases hdel : (oracle (.testTwoT (H \ edgeDigraph u v) T)).down = true
    · simp only [hdel, ↓reduceIte]
      have hH' : IsTwoTConnected (H \ edgeDigraph u v) T := htest.mp hdel
      obtain ⟨hle, h2t, hmin⟩ := ih hH'
      refine ⟨hle.trans sdiff_le, h2t, fun a b hab hMab ↦ ?_⟩
      rcases List.mem_cons.mp hab with heq | hmem
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact ((hle hMab).2 ⟨rfl, rfl⟩).elim
      · exact hmin a b hmem hMab
    · have hf : (oracle (.testTwoT (H \ edgeDigraph u v) T)).down = false :=
        Bool.eq_false_iff.mpr hdel
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hle, h2t, hmin⟩ := ih hH
      refine ⟨hle, h2t, fun a b hab hMab ↦ ?_⟩
      rcases List.mem_cons.mp hab with heq | hmem
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        intro hMdel
        exact hdel (htest.mpr (hMdel.mono (sdiff_le_sdiff_right hle)))
      · exact hmin a b hmem hMab

private theorem pruneTwoTProg_cost [Fintype V]
    {oracle : {ι : Type u} → M2TCSubroutine V ι → ι}
    {weight : {ι : Type u} → M2TCSubroutine V ι → ℕ} {C : ℕ}
    (hcost : SubroutineCostBound C weight) (T : Set V) (H : Digraph V) (es : List (V × V)) :
    FreeM.cost oracle weight (pruneTwoTProg T H es) ≤
      es.length * (C * (Fintype.card V + arcCount H)) := by
  induction es generalizing H with
  | nil => simp [pruneTwoTProg]
  | cons e es ih =>
    rcases e with ⟨u, v⟩
    simp only [pruneTwoTProg, FreeM.cost_liftBind, List.length_cons]
    have hw : weight (.testTwoT (H \ edgeDigraph u v) T) ≤
        C * (Fintype.card V + arcCount H) := by
      have h1 := (subroutineCostBound_iff.mp hcost).2.1 (H \ edgeDigraph u v) T
      have h2 : arcCount (H \ edgeDigraph u v) ≤ arcCount H := arcCount_mono sdiff_le
      exact h1.trans (Nat.mul_le_mul_left C (Nat.add_le_add_left h2 _))
    split_ifs
    · have hih := ih (H \ edgeDigraph u v)
      have h2 : arcCount (H \ edgeDigraph u v) ≤ arcCount H := arcCount_mono sdiff_le
      have hih' : FreeM.cost oracle weight (pruneTwoTProg T (H \ edgeDigraph u v) es) ≤
          es.length * (C * (Fintype.card V + arcCount H)) :=
        hih.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left C (Nat.add_le_add_left h2 _)))
      rw [Nat.add_mul, one_mul]
      omega
    · have hih := ih H
      rw [Nat.add_mul, one_mul]
      omega

private theorem case3aLoopProg_spec [Fintype V]
    {oracle : {ι : Type u} → M2TCSubroutine V ι → ι}
    (hsound : IsSoundM2TCOracle oracle) {G : Digraph V} {q : V → V} (ys : List V)
    (hq : ∀ y ∈ ys, q y ≠ y)
    (hSCy : ∀ y ∈ ys, IsStronglyConnected (G.induce ({y}ᶜ : Set V)))
    {H : Digraph V} (hHG : H ≤ G) :
    let M := FreeM.eval oracle (case3aLoopProg G q H ys)
    H ≤ M ∧ M ≤ G ∧
      (∀ y ∈ ys, IsStronglyConnected (M.induce ({y}ᶜ : Set V))) ∧
      arcCount M ≤ arcCount H + 2 * ys.length * (Fintype.card V - 2) := by
  classical
  induction ys generalizing H with
  | nil =>
    exact ⟨le_rfl, hHG, fun _ hy ↦ False.elim (List.not_mem_nil hy), by simp [case3aLoopProg]⟩
  | cons y ys ih =>
    simp only [case3aLoopProg, FreeM.eval_liftBind]
    have hqy : q y ≠ y := hq y (List.mem_cons_self ..)
    have hSC_y : IsStronglyConnected (G.induce ({y}ᶜ : Set V)) := hSCy y (List.mem_cons_self ..)
    have hSC_yR : IsStronglyConnected (G.reverse.induce ({y}ᶜ : Set V)) := by
      have hind : G.reverse.induce ({y}ᶜ : Set V) = (G.induce ({y}ᶜ : Set V)).reverse := by
        ext ⟨a, ha⟩ ⟨b, hb⟩; simp [Digraph.induce_adj, Digraph.reverse_adj]
      exact hind ▸ hSC_y.reverse
    have hsp := (isSoundM2TCOracle_iff.mp hsound).2.2.2.1
    obtain ⟨T₁, hT₁le, hT₁arb, hT₁eq⟩ :=
      hsp G y (q y) hqy (fun x ↦ (isStronglyConnected_iff.mp hSC_y) ⟨q y, by simpa using hqy⟩ x)
    obtain ⟨T₂, hT₂le, hT₂arb, hT₂eq⟩ :=
      hsp G.reverse y (q y) hqy
        (fun x ↦ (isStronglyConnected_iff.mp hSC_yR) ⟨q y, by simpa using hqy⟩ x)
    let H' : Digraph V :=
      H ⊔ oracle (.spanningTreeCompl G y (q y)) ⊔
        (oracle (.spanningTreeCompl G.reverse y (q y))).reverse
    have hH'le : H' ≤ G := by
      refine sup_le (sup_le hHG ?_) ?_
      · rw [hT₁eq]; exact liftComplDigraph_le_of_le_induce hT₁le
      · rw [hT₂eq]
        intro a b hab
        have hba : (liftComplDigraph y T₂).Adj b a := Digraph.reverse_adj.mp hab
        exact liftComplDigraph_le_of_le_induce hT₂le hba
    have hcard_compl : Fintype.card ({y}ᶜ : Set V) = Fintype.card V - 1 := by
      rw [Fintype.card_congr (Equiv.subtypeEquivRight
          (fun x ↦ show x ∈ ({y}ᶜ : Set V) ↔ x ≠ y by simp)),
        Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    have hT₁_arcs : arcCount (oracle (.spanningTreeCompl G y (q y))) = Fintype.card V - 2 := by
      rw [hT₁eq, arcCount_liftComplDigraph, arcCount_of_isOutArborescence hT₁arb, hcard_compl]
      omega
    have hT₂_arcs : arcCount (oracle (.spanningTreeCompl G.reverse y (q y))).reverse =
        Fintype.card V - 2 := by
      rw [hT₂eq, arcCount_reverse, arcCount_liftComplDigraph,
        arcCount_of_isOutArborescence hT₂arb, hcard_compl]
      omega
    have hSC_H' : IsStronglyConnected (H'.induce ({y}ᶜ : Set V)) := by
      rw [isStronglyConnected_iff]
      intro a b
      let q' : ({y}ᶜ : Set V) := ⟨q y, by simpa using hqy⟩
      have haq : ReflTransGen T₂.reverse.Adj a q' :=
        Relation.reflTransGen_swap.mpr ((Digraph.isOutArborescence_iff.mp hT₂arb).2.2 a)
      have hqb : ReflTransGen T₁.Adj q' b := (Digraph.isOutArborescence_iff.mp hT₁arb).2.2 b
      have hsub1 : T₁ ≤ H'.induce ({y}ᶜ : Set V) := by
        intro c d hcd
        refine Digraph.induce_adj.mpr (Or.inl (Or.inr ?_))
        rw [hT₁eq]
        exact Digraph.induce_adj.mp (by rwa [induce_liftComplDigraph])
      have hsub2 : T₂.reverse ≤ H'.induce ({y}ᶜ : Set V) := by
        intro c d hcd
        refine Digraph.induce_adj.mpr (Or.inr ?_)
        rw [hT₂eq, Digraph.reverse_adj]
        exact Digraph.induce_adj.mp
          (by rw [induce_liftComplDigraph]; exact Digraph.reverse_adj.mp hcd)
      exact (ReflTransGen.mono (fun _ _ h ↦ hsub2 h) a q' haq).trans
        (ReflTransGen.mono (fun _ _ h ↦ hsub1 h) q' b hqb)
    obtain ⟨hH'M, hMG, hSCys, harcs⟩ := ih
      (fun z hz ↦ hq z (List.mem_cons_of_mem _ hz))
      (fun z hz ↦ hSCy z (List.mem_cons_of_mem _ hz)) hH'le
    refine ⟨(le_sup_left.trans le_sup_left).trans hH'M, hMG, fun z hz ↦ ?_, ?_⟩
    · rcases List.mem_cons.mp hz with rfl | hmem
      · exact hSC_H'.mono fun a b hab ↦ Digraph.induce_adj.mpr (hH'M (Digraph.induce_adj.mp hab))
      · exact hSCys z hmem
    · have h1 := arcCount_sup_le (H ⊔ oracle (.spanningTreeCompl G y (q y)))
        (oracle (.spanningTreeCompl G.reverse y (q y))).reverse
      have h2 := arcCount_sup_le H (oracle (.spanningTreeCompl G y (q y)))
      rw [hT₁_arcs] at h2
      rw [hT₂_arcs] at h1
      simp only [List.length_cons]
      dsimp only [H'] at harcs
      have hmul : 2 * (ys.length + 1) * (Fintype.card V - 2) =
          2 * ys.length * (Fintype.card V - 2) + 2 * (Fintype.card V - 2) := by ring
      omega

private theorem case3aLoopProg_cost [Fintype V]
    {oracle : {ι : Type u} → M2TCSubroutine V ι → ι}
    {weight : {ι : Type u} → M2TCSubroutine V ι → ℕ} {C : ℕ}
    (hcost : SubroutineCostBound C weight) (G : Digraph V) (q : V → V)
    (H : Digraph V) (ys : List V) :
    FreeM.cost oracle weight (case3aLoopProg G q H ys) ≤
      2 * ys.length * (C * (Fintype.card V + arcCount G)) := by
  induction ys generalizing H with
  | nil => simp [case3aLoopProg]
  | cons y ys ih =>
    simp only [case3aLoopProg, FreeM.cost_liftBind, List.length_cons]
    have h1 := (subroutineCostBound_iff.mp hcost).2.2.2.1 G y (q y)
    have h2 := (subroutineCostBound_iff.mp hcost).2.2.2.1 G.reverse y (q y)
    rw [arcCount_reverse] at h2
    have h3 := ih (H ⊔ oracle (.spanningTreeCompl G y (q y)) ⊔
      (oracle (.spanningTreeCompl G.reverse y (q y))).reverse)
    have hmul : 2 * (ys.length + 1) * (C * (Fintype.card V + arcCount G)) =
        2 * ys.length * (C * (Fintype.card V + arcCount G)) +
        2 * (C * (Fintype.card V + arcCount G)) := by ring
    omega

/-! ### Pseudocode discrepancy on Algorithm 2.1 line 22 (`main.tex:317`) -/

/-- Literal edge-set construction of Algorithm 2.1 Case 3(b) when line 22 (`E_α → T₁^w ∪ T₂^w`,
`main.tex:317`) overwrites the minimal $2$-edge-connected subgraph from line 6 before lines 23–24
add the reversals of `T₁^R ∪ T₂^R`. -/
@[expose] def algo1LiteralCase3b (T₁w T₂w T₁R T₂R : Digraph V) : Digraph V :=
  T₁w ⊔ T₂w ⊔ T₁R.reverse ⊔ T₂R.reverse

/-- Unfolding lemma for `algo1LiteralCase3b`. -/
theorem algo1LiteralCase3b_def (T₁w T₂w T₁R T₂R : Digraph V) :
    algo1LiteralCase3b T₁w T₂w T₁R T₂R = T₁w ⊔ T₂w ⊔ T₁R.reverse ⊔ T₂R.reverse :=
  rfl

/-- Concrete counterexample on the loopless complete digraph `K_4` (`Fin 4`, `T = {1, 2, 3}`,
`w = 0 ∉ T`, triggering Case 3(b) since `|T| = 3 > 2` and `T ≠ V`) showing that executing the
literal overwrite of Algorithm 2.1 line 22 (`main.tex:317`) on valid independent spanning trees
yields a subgraph that is neither $2$-edge-connected nor $2$-$T$-connected. -/
theorem algo1LiteralCase3b_not_twoTConnected_counterexample :
    ∃ (G : Digraph (Fin 4)) (T : Set (Fin 4)) (w : Fin 4) (T₁w T₂w T₁R T₂R : Digraph (Fin 4)),
      IsTwoTConnected G T ∧ T ≠ ∅ ∧ T ≠ Set.univ ∧
      (∃ S : Finset (Fin 4), (∀ x : Fin 4, x ∈ S ↔ x ∈ T) ∧ 2 < #S) ∧ w ∉ T ∧
      AreIndependentSpanningTrees G w T₁w T₂w ∧
      AreIndependentSpanningTrees G.reverse w T₁R T₂R ∧
      ¬ IsTwoEdgeConnected (algo1LiteralCase3b T₁w T₂w T₁R T₂R) ∧
      ¬ IsTwoTConnected (algo1LiteralCase3b T₁w T₂w T₁R T₂R) T := by
  classical
  let K4 : Digraph (Fin 4) := { Adj := fun a b ↦ a ≠ b }
  let T : Set (Fin 4) := {x : Fin 4 | x ≠ 0}
  let starOut : Digraph (Fin 4) := { Adj := fun a b ↦ a = 0 ∧ b ≠ 0 }
  have hK4_rev : K4.reverse = K4 := by
    ext a b
    simp [K4, Digraph.reverse_adj, ne_comm]
  have hV3 : (3 : ℕ∞) ≤ ENat.card (Fin 4) := by
    rw [ENat.card_eq_coe_fintype_card]; norm_num
  have hK4_2v : IsTwoVertexConnected K4 := by
    rw [isTwoVertexConnected_iff]
    refine ⟨isStronglyConnected_iff.mpr fun a b ↦ ?_, hV3, fun u hu ↦ ?_⟩
    · by_cases hab : a = b
      · exact hab ▸ ReflTransGen.refl
      · exact ReflTransGen.single hab
    · apply (isStrongArticulationPoint_iff.mp hu).2
      rw [isStronglyConnected_iff]
      intro a b
      by_cases hab : a = b
      · exact hab ▸ ReflTransGen.refl
      · exact ReflTransGen.single (Digraph.induce_adj.mpr fun h ↦ hab (Subtype.ext h))
  have hK4_2t : IsTwoTConnected K4 T :=
    (isTwoTConnected_univ_iff hV3).mpr hK4_2v |>.anti_set (Set.subset_univ T)
  have hstar_arb : starOut.IsOutArborescence (0 : Fin 4) := by
    rw [Digraph.isOutArborescence_iff]
    refine ⟨fun u h ↦ h.2 rfl, fun v hv ↦ ⟨0, ⟨rfl, hv⟩, fun u hu ↦ hu.1⟩, fun v ↦ ?_⟩
    by_cases hv : v = 0
    · exact hv ▸ ReflTransGen.refl
    · exact ReflTransGen.single ⟨rfl, hv⟩
  have hstar_ind : AreIndependentSpanningTrees K4 0 starOut starOut := by
    rw [areIndependentSpanningTrees_iff]
    refine ⟨fun a b h ↦ h.1.symm ▸ h.2.symm, fun a b h ↦ h.1.symm ▸ h.2.symm,
      hstar_arb, hstar_arb, fun x hx p₁ _ z hz₁ _ ↦ ?_⟩
    have hstep : ∀ {t : Fin 4} (p : ArrowWalk starOut.AdjHom 0 t),
        ∀ y ∈ p.vertices, y = 0 ∨ y = t := by
      intro t p
      induction p with
      | nil =>
        intro y hy
        change y ∈ (ArrowWalk.nil (0 : Fin 4)).vertices at hy
        rw [ArrowWalk.vertices_nil, List.mem_singleton] at hy
        exact Or.inl hy
      | @cons a b p' e ih =>
        intro y hy
        change y ∈ (ArrowWalk.cons p' e).vertices at hy
        rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
          List.mem_singleton] at hy
        rcases hy with hy | rfl
        · rcases ih y hy with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inl e.down.1
        · exact Or.inr rfl
    rcases hstep p₁ z hz₁ with hz0 | hzx
    · rw [hz0]; exact dominates_root K4 0 x
    · rw [hzx]; exact dominates_refl K4 0 x
  have hnot2e : ¬ IsTwoEdgeConnected (algo1LiteralCase3b starOut starOut starOut starOut) := by
    intro h2e
    have hdeg := two_le_inDegree_of_isTwoEdgeConnected h2e (1 : Fin 4)
    have hsub : (Finset.univ.filter fun u : Fin 4 ↦
        (algo1LiteralCase3b starOut starOut starOut starOut).Adj u 1) ⊆ {0} := by
      intro u hu
      have hadj := (Finset.mem_filter.mp hu).2
      simp only [algo1LiteralCase3b, Digraph.sup_adj, Digraph.reverse_adj, starOut] at hadj
      have hu0 : u = 0 := by
        rcases hadj with ((h | h) | h) | h
        · exact h.1
        · exact h.1
        · exact absurd h.1 (by decide)
        · exact absurd h.1 (by decide)
      simp [hu0]
    have hle := Finset.card_le_card hsub
    simp only [Finset.card_singleton] at hle
    omega
  refine ⟨K4, T, 0, starOut, starOut, starOut, starOut, hK4_2t, ?_, ?_, ?_, ?_,
    hstar_ind, hK4_rev.symm ▸ hstar_ind, hnot2e, fun h2t ↦ hnot2e (isTwoTConnected_iff.mp h2t).1⟩
  · intro h
    have : (1 : Fin 4) ∈ T := by decide
    rw [h] at this
    exact this
  · intro h
    have : (0 : Fin 4) ∈ T := by rw [h]; trivial
    exact this rfl
  · refine ⟨{1, 2, 3}, fun x ↦ ?_, by decide⟩
    fin_cases x <;> simp [T]
  · intro h; exact h rfl

/-! ### Repaired Algorithm 2.1 (`main.tex:289-324`, omitting stray overwrite line 22) -/

/-- Repaired **Algorithm 2.1** (`arXiv:2409.19773`, Section 2, omitting the stray overwrite on
line 22 so Case 3(b) preserves the minimal $2$-edge-connected subgraph from line 6) as a
`Cslib.FreeM` query program. -/
noncomputable def algo1Prog [Fintype V] (G : Digraph V) (T : Set V) :
    FreeM (M2TCSubroutine V) (Digraph V) := by
  classical
  exact if _ : T = ∅ then
    pruneTwoEdgeProg G (arcList G)
  else if _ : T = Set.univ then
    if 3 ≤ Fintype.card V then
      FreeM.lift (.minTwoVertex G)
    else
      pruneTwoEdgeProg G (arcList G)
  else
    have hex_out : ∃ w : V, w ∉ T := by
      by_contra hall
      push Not at hall
      have : T = Set.univ := Set.eq_univ_iff_forall.mpr hall
      contradiction
    let w₀ : V := hex_out.choose
    let Tfin : Finset V := setFinset T
    do
      let G₀ ← pruneTwoEdgeProg G (arcList G)
      if #Tfin ≤ 2 then
        case3aLoopProg G (fun _ ↦ w₀) G₀ (finsetToList Tfin)
      else
        let p₁ ← FreeM.lift (.independentTrees G w₀)
        let p₂ ← FreeM.lift (.independentTrees G.reverse w₀)
        pure (G₀ ⊔ p₁.1 ⊔ p₁.2 ⊔ p₂.1.reverse ⊔ p₂.2.reverse)

/-- Output of repaired **Algorithm 2.1** evaluated with `canonicalM2TCOracle`. -/
noncomputable def algo1 [Fintype V] (G : Digraph V) (T : Set V) : Digraph V :=
  FreeM.eval canonicalM2TCOracle (algo1Prog G T)

/-- Unfolding lemma for `algo1`. -/
theorem algo1_def [Fintype V] (G : Digraph V) (T : Set V) :
    algo1 G T = FreeM.eval canonicalM2TCOracle (algo1Prog G T) := by
  rw [algo1]

/-- Combined specification of repaired **Algorithm 2.1** for any sound oracle: yields a spanning
$2$-$T$-connected subgraph of `G` with at most `8 * |V|` directed edges (proving both
**Lemma 2.2** and **Theorem 2.3**). -/
theorem algo1Prog_spec [Fintype V] {oracle : {ι : Type u} → M2TCSubroutine V ι → ι}
    (hsound : IsSoundM2TCOracle oracle) {G : Digraph V} {T : Set V} (hG : IsTwoTConnected G T) :
    let Gα := FreeM.eval oracle (algo1Prog G T)
    Gα ≤ G ∧ IsTwoTConnected Gα T ∧ arcCount Gα ≤ 8 * Fintype.card V := by
  classical
  obtain ⟨hG2e, hGnoSAP⟩ := isTwoTConnected_iff.mp hG
  have hGSC : IsStronglyConnected G := (isTwoEdgeConnected_iff.mp hG2e).1
  unfold algo1Prog
  by_cases hT0 : T = ∅
  · -- Case 1: `T = ∅`
    simp only [hT0, ↓reduceDIte]
    obtain ⟨hle, h2e, hmin⟩ := pruneTwoEdgeProg_spec hsound hG2e (arcList G)
    have hmin2e : IsMinimalTwoEdgeConnected (FreeM.eval oracle (pruneTwoEdgeProg G (arcList G))) :=
      isMinimalTwoEdgeConnected_iff.mpr ⟨h2e, fun u v huv ↦
        hmin u v (mem_arcList_iff.mpr (hle huv)) huv⟩
    exact ⟨hle, isTwoTConnected_empty_iff.mpr h2e,
      (arcCount_le_four_mul_of_isMinimalTwoEdgeConnected hmin2e).trans (by omega)⟩
  · by_cases hTu : T = Set.univ
    · -- Case 2: `T = V`
      simp only [hT0, ↓reduceDIte]
      simp only [hTu, ↓reduceDIte]
      by_cases hcard3 : 3 ≤ Fintype.card V
      · simp only [hcard3, ↓reduceIte, FreeM.eval_lift]
        have hV3 : (3 : ℕ∞) ≤ ENat.card V := by
          rw [ENat.card_eq_coe_fintype_card]; exact_mod_cast hcard3
        have hG2v : IsTwoVertexConnected G := (isTwoTConnected_univ_iff hV3).mp (hTu ▸ hG)
        obtain ⟨hle, hmin2v⟩ := (isSoundM2TCOracle_iff.mp hsound).2.2.1 G hG2v
        have h2v := (isMinimalTwoVertexConnected_iff.mp hmin2v).1
        exact ⟨hle, (isTwoTConnected_univ_iff hV3).mpr h2v,
          (arcCount_le_four_mul_of_isMinimalTwoVertexConnected hmin2v).trans (by omega)⟩
      · simp only [hcard3, ↓reduceIte]
        obtain ⟨hle, h2e, hmin⟩ := pruneTwoEdgeProg_spec hsound hG2e (arcList G)
        have hmin2e :
            IsMinimalTwoEdgeConnected (FreeM.eval oracle (pruneTwoEdgeProg G (arcList G))) :=
          isMinimalTwoEdgeConnected_iff.mpr ⟨h2e, fun u v huv ↦
            hmin u v (mem_arcList_iff.mpr (hle huv)) huv⟩
        have hsub : Subsingleton V := by
          by_contra hnot
          have : Nontrivial V := not_subsingleton_iff_nontrivial.mp hnot
          exact hcard3 (three_le_card_of_isTwoEdgeConnected hG2e)
        refine ⟨hle, isTwoTConnected_iff.mpr ⟨h2e, fun w _ hSAP ↦ ?_⟩,
          (arcCount_le_four_mul_of_isMinimalTwoEdgeConnected hmin2e).trans (by omega)⟩
        apply (isStrongArticulationPoint_iff.mp hSAP).2
        rw [isStronglyConnected_iff]
        intro a b
        have : a = b := Subtype.ext (Subsingleton.elim a.1 b.1)
        exact this ▸ ReflTransGen.refl
    · -- Case 3: `T ≠ ∅ ∧ T ≠ V`
      simp only [hT0, hTu, ↓reduceDIte, FreeM.eval_bind]
      set G₀ := FreeM.eval oracle (pruneTwoEdgeProg G (arcList G))
      obtain ⟨hG₀le, hG₀2e, hG₀min⟩ := pruneTwoEdgeProg_spec hsound hG2e (arcList G)
      have hmin2e : IsMinimalTwoEdgeConnected G₀ :=
        isMinimalTwoEdgeConnected_iff.mpr ⟨hG₀2e, fun u v huv ↦
          hG₀min u v (mem_arcList_iff.mpr (hG₀le huv)) huv⟩
      have hG₀_arcs : arcCount G₀ ≤ 4 * Fintype.card V :=
        arcCount_le_four_mul_of_isMinimalTwoEdgeConnected hmin2e
      have hex_out : ∃ w : V, w ∉ T := by
        by_contra hall
        push Not at hall
        exact hTu (Set.eq_univ_iff_forall.mpr hall)
      let w₀ : V := hex_out.choose
      have hw₀ : w₀ ∉ T := hex_out.choose_spec
      split_ifs with hT2
      · -- Case 3(a): `0 < |T| ≤ 2`
        have hq : ∀ y ∈ finsetToList (setFinset T), w₀ ≠ y := fun y hy heq ↦
          hw₀ (heq ▸ mem_setFinset_iff.mp (mem_finsetToList_iff.mp hy))
        have hSCy : ∀ y ∈ finsetToList (setFinset T),
            IsStronglyConnected (G.induce ({y}ᶜ : Set V)) := fun y hy ↦ by
          have hyT : y ∈ T := mem_setFinset_iff.mp (mem_finsetToList_iff.mp hy)
          exact by_contra fun hnot ↦ hGnoSAP y hyT (isStrongArticulationPoint_iff.mpr ⟨hGSC, hnot⟩)
        obtain ⟨hG₀M, hMG, hSCys, harcs⟩ :=
          case3aLoopProg_spec hsound (finsetToList (setFinset T)) hq hSCy hG₀le
        refine ⟨hMG, isTwoTConnected_iff.mpr ⟨hG₀2e.mono hG₀M, fun y hyT hSAP ↦ ?_⟩, ?_⟩
        · have hy_mem : y ∈ finsetToList (setFinset T) :=
            mem_finsetToList_iff.mpr (mem_setFinset_iff.mpr hyT)
          exact (isStrongArticulationPoint_iff.mp hSAP).2 (hSCys y hy_mem)
        · rw [finsetToList_length] at harcs
          have hmul : 2 * #(setFinset T) * (Fintype.card V - 2) ≤ 4 * Fintype.card V := by
            have h1 : 2 * #(setFinset T) ≤ 4 := by omega
            have h2 : Fintype.card V - 2 ≤ Fintype.card V := Nat.sub_le _ _
            exact Nat.mul_le_mul h1 h2
          exact harcs.trans (by dsimp only [G₀] at hG₀_arcs; omega)
      · -- Case 3(b): `2 < |T| < n` (repaired: preserves `G₀`)
        simp only [FreeM.eval_liftBind, FreeM.eval_pure]
        have hind := (isSoundM2TCOracle_iff.mp hsound).2.2.2.2
        have h1 := hind G w₀ (fun v ↦ (isStronglyConnected_iff.mp hGSC) w₀ v)
        have h2 := hind G.reverse w₀ (fun v ↦ (isStronglyConnected_iff.mp hGSC.reverse) w₀ v)
        obtain ⟨hT₁w_le, hT₂w_le, hT₁w_arb, hT₂w_arb, _⟩ := areIndependentSpanningTrees_iff.mp h1
        obtain ⟨hT₁R_le, hT₂R_le, hT₁R_arb, hT₂R_arb, _⟩ := areIndependentSpanningTrees_iff.mp h2
        set p₁ := oracle (.independentTrees G w₀)
        set p₂ := oracle (.independentTrees G.reverse w₀)
        let M : Digraph V := G₀ ⊔ p₁.1 ⊔ p₁.2 ⊔ p₂.1.reverse ⊔ p₂.2.reverse
        have hMG : M ≤ G := by
          refine sup_le (sup_le (sup_le (sup_le hG₀le hT₁w_le) hT₂w_le) ?_) ?_
          · intro a b hab; exact hT₁R_le (Digraph.reverse_adj.mp hab)
          · intro a b hab; exact hT₂R_le (Digraph.reverse_adj.mp hab)
        have hG₀M : G₀ ≤ M :=
          le_sup_left.trans (le_sup_left.trans (le_sup_left.trans le_sup_left))
        have hM2e : IsTwoEdgeConnected M := hG₀2e.mono hG₀M
        have hMSC : IsStronglyConnected M := (isTwoEdgeConnected_iff.mp hM2e).1
        have hM2t : IsTwoTConnected M T := by
          refine isTwoTConnected_iff.mpr ⟨hM2e, fun x hxT hSAP ↦ ?_⟩
          have hxw : x ≠ w₀ := fun h ↦ hw₀ (h ▸ hxT)
          have hdom := (isStrongArticulationPoint_iff_isNontrivialDominator_or_reverse hMSC hxw).mp
            hSAP
          apply hGnoSAP x hxT
          rw [isStrongArticulationPoint_iff_isNontrivialDominator_or_reverse hGSC hxw]
          rcases hdom with hd | hdR
          · left
            have hsub1 : p₁.1 ⊔ p₁.2 ≤ M := sup_le
              (le_sup_right.trans (le_sup_left.trans (le_sup_left.trans le_sup_left)))
              (le_sup_right.trans (le_sup_left.trans le_sup_left))
            exact (isNontrivialDominator_iff_of_independentSpanningTrees h1 hsub1 hMG).mp hd
          · right
            have hsub2 : p₂.1 ⊔ p₂.2 ≤ M.reverse := by
              refine sup_le ?_ ?_
              · intro a b hab; exact Or.inl (Or.inr hab)
              · intro a b hab; exact Or.inr hab
            have hMR_le : M.reverse ≤ G.reverse := fun a b hab ↦ hMG hab
            exact (isNontrivialDominator_iff_of_independentSpanningTrees h2 hsub2 hMR_le).mp hdR
        refine ⟨hMG, hM2t, ?_⟩
        have ha1 := arcCount_sup_le (G₀ ⊔ p₁.1 ⊔ p₁.2 ⊔ p₂.1.reverse) p₂.2.reverse
        have ha2 := arcCount_sup_le (G₀ ⊔ p₁.1 ⊔ p₁.2) p₂.1.reverse
        have ha3 := arcCount_sup_le (G₀ ⊔ p₁.1) p₁.2
        have ha4 := arcCount_sup_le G₀ p₁.1
        rw [arcCount_reverse, arcCount_of_isOutArborescence hT₂R_arb] at ha1
        rw [arcCount_reverse, arcCount_of_isOutArborescence hT₁R_arb] at ha2
        rw [arcCount_of_isOutArborescence hT₂w_arb] at ha3
        rw [arcCount_of_isOutArborescence hT₁w_arb] at ha4
        omega

/-- **Lemma 2.2 (`def:outputis2Tconnected`, `main.tex:328`)**: for any sound oracle, the output of
repaired Algorithm 2.1 is a feasible ($2$-$T$-connected spanning) solution for M2TC. -/
theorem algo1Prog_feasible [Fintype V] {oracle : {ι : Type u} → M2TCSubroutine V ι → ι}
    (hsound : IsSoundM2TCOracle oracle) {G : Digraph V} {T : Set V} (hG : IsTwoTConnected G T) :
    FreeM.eval oracle (algo1Prog G T) ≤ G ∧
      IsTwoTConnected (FreeM.eval oracle (algo1Prog G T)) T :=
  ⟨(algo1Prog_spec hsound hG).1, (algo1Prog_spec hsound hG).2.1⟩

/-- **Lemma 2.2 (`def:outputis2Tconnected`)** specialized to `algo1`. -/
theorem algo1_feasible [Fintype V] {G : Digraph V} {T : Set V} (hG : IsTwoTConnected G T) :
    algo1 G T ≤ G ∧ IsTwoTConnected (algo1 G T) T :=
  algo1Prog_feasible isSoundM2TCOracle_canonical hG

/-- **Theorem 2.3 (`def:approximationfactor4`, `main.tex:340`)**: for any sound oracle, the
subgraph returned by repaired Algorithm 2.1 has at most `8 * |V|` directed edges. -/
theorem algo1Prog_arcCount_le_eight_mul [Fintype V]
    {oracle : {ι : Type u} → M2TCSubroutine V ι → ι}
    (hsound : IsSoundM2TCOracle oracle) {G : Digraph V} {T : Set V} (hG : IsTwoTConnected G T) :
    arcCount (FreeM.eval oracle (algo1Prog G T)) ≤ 8 * Fintype.card V :=
  (algo1Prog_spec hsound hG).2.2

/-- **Theorem 2.3 (`def:approximationfactor4`)** specialized to `algo1`. -/
theorem algo1_arcCount_le_eight_mul [Fintype V] {G : Digraph V} {T : Set V}
    (hG : IsTwoTConnected G T) :
    arcCount (algo1 G T) ≤ 8 * Fintype.card V :=
  algo1Prog_arcCount_le_eight_mul isSoundM2TCOracle_canonical hG

/-- **4-approximation guarantee (Theorem 2.3, `main.tex:339`)**: on any finite $2$-$T$-connected
digraph with at least two vertices, `algo1 G T` uses at most `4` times as many edges as any
optimal M2TC solution `E_O`. -/
theorem algo1_four_approximation [Fintype V] [Nontrivial V] {G E_O : Digraph V} {T : Set V}
    (hG : IsTwoTConnected G T) (hOpt : IsOptimalM2TC G E_O T) :
    arcCount (algo1 G T) ≤ 4 * arcCount E_O := by
  have h1 := algo1_arcCount_le_eight_mul hG
  have h2 := two_mul_card_le_arcCount_of_isTwoTConnected (isOptimalM2TC_iff.mp hOpt).2.1
  omega

/-- **Theorem 2.4 (`main.tex:358-360`)**: under the linear/quadratic subroutine query cost bounds
cited in Section 2, repaired Algorithm 2.1 uses `O(m^2)` subroutine query cost (`≤ 10 * C * m^2`,
where `m = arcCount G` and `2n ≤ m`; see `WordRAMAlgos.lean` for concrete Word-RAM time). -/
theorem algo1Prog_cost_le_quadratic [Fintype V] [Nontrivial V]
    {oracle : {ι : Type u} → M2TCSubroutine V ι → ι}
    {weight : {ι : Type u} → M2TCSubroutine V ι → ℕ} {C : ℕ}
    (hcost : SubroutineCostBound C weight) {G : Digraph V} {T : Set V}
    (hG : IsTwoTConnected G T) :
    FreeM.cost oracle weight (algo1Prog G T) ≤ 10 * C * arcCount G ^ 2 := by
  classical
  have h2n : 2 * Fintype.card V ≤ arcCount G := two_mul_card_le_arcCount_of_isTwoTConnected hG
  have hnpos : 1 ≤ Fintype.card V := Fintype.card_pos
  have hmpos : 1 ≤ arcCount G := by omega
  have hnm : Fintype.card V + arcCount G ≤ 2 * arcCount G := by omega
  have hmul_le : ∀ a : ℕ, a * (C * (Fintype.card V + arcCount G)) ≤
      a * (2 * C * arcCount G) := fun a ↦ by
    calc
      a * (C * (Fintype.card V + arcCount G)) ≤ a * (C * (2 * arcCount G)) :=
        Nat.mul_le_mul_left a (Nat.mul_le_mul_left C hnm)
      _ = a * (2 * C * arcCount G) := by ring
  have hprune_bound : FreeM.cost oracle weight (pruneTwoEdgeProg G (arcList G)) ≤
      2 * C * arcCount G ^ 2 := by
    calc
      FreeM.cost oracle weight (pruneTwoEdgeProg G (arcList G))
          ≤ (arcList G).length * (C * (Fintype.card V + arcCount G)) :=
        pruneTwoEdgeProg_cost hcost G (arcList G)
      _ = arcCount G * (C * (Fintype.card V + arcCount G)) := by rw [arcList_length]
      _ ≤ arcCount G * (2 * C * arcCount G) := hmul_le (arcCount G)
      _ = 2 * C * arcCount G ^ 2 := by ring
  unfold algo1Prog
  by_cases hT0 : T = ∅
  · simp only [hT0, ↓reduceDIte]
    exact hprune_bound.trans (by nlinarith)
  · by_cases hTu : T = Set.univ
    · simp only [hT0, ↓reduceDIte]
      simp only [hTu, ↓reduceDIte]
      by_cases hcard3 : 3 ≤ Fintype.card V
      · simp only [hcard3, ↓reduceIte, FreeM.cost_lift]
        have h1 := (subroutineCostBound_iff.mp hcost).2.2.1 G
        have hn2 : Fintype.card V ^ 2 ≤ arcCount G ^ 2 :=
          Nat.pow_le_pow_left (by omega) 2
        calc
          weight (.minTwoVertex G) ≤ C * Fintype.card V ^ 2 := h1
          _ ≤ C * arcCount G ^ 2 := Nat.mul_le_mul_left C hn2
          _ ≤ 10 * C * arcCount G ^ 2 := by nlinarith
      · simp only [hcard3, ↓reduceIte]
        exact hprune_bound.trans (by nlinarith)
    · simp only [hT0, hTu, ↓reduceDIte, FreeM.cost_bind]
      have hex_out : ∃ w : V, w ∉ T := by
        by_contra hall
        push Not at hall
        exact hTu (Set.eq_univ_iff_forall.mpr hall)
      let w₀ : V := hex_out.choose
      split_ifs with hT2
      · have hloop := case3aLoopProg_cost (oracle := oracle) hcost G (fun _ ↦ w₀)
          (FreeM.eval oracle (pruneTwoEdgeProg G (arcList G))) (finsetToList (setFinset T))
        rw [finsetToList_length] at hloop
        have hloop' : FreeM.cost oracle weight
            (case3aLoopProg G (fun _ ↦ w₀) (FreeM.eval oracle (pruneTwoEdgeProg G (arcList G)))
              (finsetToList (setFinset T))) ≤ 8 * C * arcCount G ^ 2 := by
          calc
            _ ≤ 2 * #(setFinset T) * (C * (Fintype.card V + arcCount G)) := hloop
            _ ≤ 4 * (C * (Fintype.card V + arcCount G)) :=
              Nat.mul_le_mul_right _ (by omega)
            _ ≤ 4 * (2 * C * arcCount G) := hmul_le 4
            _ = 8 * C * arcCount G := by ring
            _ ≤ 8 * C * arcCount G ^ 2 := by
              have : arcCount G ≤ arcCount G ^ 2 := by nlinarith
              exact Nat.mul_le_mul_left (8 * C) this
        linarith
      · simp only [FreeM.cost_liftBind, FreeM.cost_pure, add_zero]
        have hw1 := (subroutineCostBound_iff.mp hcost).2.2.2.2 G w₀
        have hw2 := (subroutineCostBound_iff.mp hcost).2.2.2.2 G.reverse w₀
        rw [arcCount_reverse] at hw2
        have hlin : C * (Fintype.card V + arcCount G) ≤ 2 * C * arcCount G ^ 2 := by
          calc
            C * (Fintype.card V + arcCount G) ≤ C * (2 * arcCount G) :=
              Nat.mul_le_mul_left C hnm
            _ = 2 * C * arcCount G := by ring
            _ ≤ 2 * C * arcCount G ^ 2 := by
              have : arcCount G ≤ arcCount G ^ 2 := by nlinarith
              exact Nat.mul_le_mul_left (2 * C) this
        linarith

/-! ### Section 3: Minimal $2$-$T$-connected digraphs and Lemma 3.1 -/

/-- Greedy $O(m^2)$ procedure computing a minimal $2$-$T$-connected spanning subgraph by testing
each arc of `G` with `testTwoT`. -/
noncomputable def minimalTwoTProg [Fintype V] (G : Digraph V) (T : Set V) :
    FreeM (M2TCSubroutine V) (Digraph V) :=
  pruneTwoTProg T G (arcList G)

/-- Output of `minimalTwoTProg` evaluated with `canonicalM2TCOracle`. -/
noncomputable def minimalTwoT [Fintype V] (G : Digraph V) (T : Set V) : Digraph V :=
  FreeM.eval canonicalM2TCOracle (minimalTwoTProg G T)

/-- For any sound oracle, `minimalTwoTProg G T` returns a minimal $2$-$T$-connected spanning
subgraph of `G`. -/
theorem minimalTwoTProg_spec [Fintype V] {oracle : {ι : Type u} → M2TCSubroutine V ι → ι}
    (hsound : IsSoundM2TCOracle oracle) {G : Digraph V} {T : Set V} (hG : IsTwoTConnected G T) :
    let M := FreeM.eval oracle (minimalTwoTProg G T)
    M ≤ G ∧ IsMinimalTwoTConnected M T := by
  obtain ⟨hle, h2t, hmin⟩ := pruneTwoTProg_spec hsound hG (arcList G)
  exact ⟨hle, isMinimalTwoTConnected_iff.mpr ⟨h2t, fun u v huv ↦
    hmin u v (mem_arcList_iff.mpr (hle huv)) huv⟩⟩

/-- `minimalTwoT G T` is a minimal $2$-$T$-connected spanning subgraph of `G`. -/
theorem minimalTwoT_spec [Fintype V] {G : Digraph V} {T : Set V} (hG : IsTwoTConnected G T) :
    minimalTwoT G T ≤ G ∧ IsMinimalTwoTConnected (minimalTwoT G T) T :=
  minimalTwoTProg_spec isSoundM2TCOracle_canonical hG

/-- `minimalTwoTProg` runs in `O(m^2)` time (`≤ 2 * C * m^2`) under linear `testTwoT` cost. -/
theorem minimalTwoTProg_cost_le_quadratic [Fintype V] [Nontrivial V]
    {oracle : {ι : Type u} → M2TCSubroutine V ι → ι}
    {weight : {ι : Type u} → M2TCSubroutine V ι → ℕ} {C : ℕ}
    (hcost : SubroutineCostBound C weight) {G : Digraph V} {T : Set V}
    (hG : IsTwoTConnected G T) :
    FreeM.cost oracle weight (minimalTwoTProg G T) ≤ 2 * C * arcCount G ^ 2 := by
  have h2n : 2 * Fintype.card V ≤ arcCount G := two_mul_card_le_arcCount_of_isTwoTConnected hG
  have hnm : Fintype.card V + arcCount G ≤ 2 * arcCount G := by omega
  calc
    FreeM.cost oracle weight (minimalTwoTProg G T)
        ≤ (arcList G).length * (C * (Fintype.card V + arcCount G)) :=
      pruneTwoTProg_cost hcost T G (arcList G)
    _ = arcCount G * (C * (Fintype.card V + arcCount G)) := by rw [arcList_length]
    _ ≤ arcCount G * (C * (2 * arcCount G)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left C hnm)
    _ = 2 * C * arcCount G ^ 2 := by ring

/-- **Lemma 3.1 (`def:minimal2tappalgorithm`, `main.tex:369-374`)**: if every minimal
$2$-$T$-connected digraph on `V` has at most `r * |V|` edges (`r > 1`), then `minimalTwoT` is an
`(r / 2)`-approximation algorithm for M2TC. -/
theorem lemma_3_1_approx_of_minimalTwoT_edge_bound [Fintype V] [Nontrivial V]
    {T : Set V} {r : ℝ} (_hr : 1 < r)
    (hbound : ∀ H : Digraph V, IsMinimalTwoTConnected H T →
      (arcCount H : ℝ) ≤ r * (Fintype.card V : ℝ))
    {G E_O : Digraph V} (hG : IsTwoTConnected G T) (hOpt : IsOptimalM2TC G E_O T) :
    minimalTwoT G T ≤ G ∧ IsTwoTConnected (minimalTwoT G T) T ∧
      (arcCount (minimalTwoT G T) : ℝ) ≤ (r / 2) * (arcCount E_O : ℝ) := by
  obtain ⟨hle, hmin⟩ := minimalTwoT_spec hG
  refine ⟨hle, (isMinimalTwoTConnected_iff.mp hmin).1, ?_⟩
  have h1 : (arcCount (minimalTwoT G T) : ℝ) ≤ r * (Fintype.card V : ℝ) :=
    hbound (minimalTwoT G T) hmin
  have h2_nat : 2 * Fintype.card V ≤ arcCount E_O :=
    two_mul_card_le_arcCount_of_isTwoTConnected (isOptimalM2TC_iff.mp hOpt).2.1
  have h2 : 2 * (Fintype.card V : ℝ) ≤ (arcCount E_O : ℝ) := by exact_mod_cast h2_nat
  have hr_nonneg : 0 ≤ r := by linarith
  nlinarith

/-! ### Section 4: Algorithm 4.1, Theorem 4.2, and minimal $2$-$T$-connected `≤ 8n` bound -/

/-- **Algorithm 4.1** (`algo:improvedapproximationalgorithmfor2Tconnected`, `main.tex:382-395`):
run repaired Algorithm 2.1, then greedily remove every arc whose deletion preserves
$2$-$T$-connectivity. -/
noncomputable def algo2Prog [Fintype V] (G : Digraph V) (T : Set V) :
    FreeM (M2TCSubroutine V) (Digraph V) := do
  let Gα ← algo1Prog G T
  pruneTwoTProg T Gα (arcList Gα)

/-- Output of **Algorithm 4.1** evaluated with `canonicalM2TCOracle`. -/
noncomputable def algo2 [Fintype V] (G : Digraph V) (T : Set V) : Digraph V :=
  FreeM.eval canonicalM2TCOracle (algo2Prog G T)

/-- Combined specification of **Algorithm 4.1** for any sound oracle: returns a minimal
$2$-$T$-connected spanning subgraph of the Algorithm 2.1 output (hence of `G`) with at most
`8 * |V|` arcs. -/
theorem algo2Prog_spec [Fintype V] {oracle : {ι : Type u} → M2TCSubroutine V ι → ι}
    (hsound : IsSoundM2TCOracle oracle) {G : Digraph V} {T : Set V} (hG : IsTwoTConnected G T) :
    let G₂ := FreeM.eval oracle (algo2Prog G T)
    G₂ ≤ FreeM.eval oracle (algo1Prog G T) ∧ G₂ ≤ G ∧ IsMinimalTwoTConnected G₂ T ∧
      arcCount G₂ ≤ 8 * Fintype.card V := by
  obtain ⟨h1le, h12t, h1arcs⟩ := algo1Prog_spec hsound hG
  simp only [algo2Prog, FreeM.eval_bind]
  set G₁ := FreeM.eval oracle (algo1Prog G T)
  obtain ⟨h21, h22t, h2min⟩ := pruneTwoTProg_spec hsound h12t (arcList G₁)
  refine ⟨h21, h21.trans h1le, isMinimalTwoTConnected_iff.mpr ⟨h22t, fun u v huv ↦
    h2min u v (mem_arcList_iff.mpr (h21 huv)) huv⟩, (arcCount_mono h21).trans h1arcs⟩

/-- `algo2 G T` is a minimal $2$-$T$-connected subgraph of `algo1 G T` (and `G`). -/
theorem algo2_spec [Fintype V] {G : Digraph V} {T : Set V} (hG : IsTwoTConnected G T) :
    algo2 G T ≤ algo1 G T ∧ algo2 G T ≤ G ∧ IsMinimalTwoTConnected (algo2 G T) T :=
  let h := algo2Prog_spec isSoundM2TCOracle_canonical hG
  ⟨h.1, h.2.1, h.2.2.1⟩

/-- `algo2 G T` has at most `8 * |V|` arcs. -/
theorem algo2_arcCount_le_eight_mul [Fintype V] {G : Digraph V} {T : Set V}
    (hG : IsTwoTConnected G T) :
    arcCount (algo2 G T) ≤ 8 * Fintype.card V :=
  (algo2Prog_spec isSoundM2TCOracle_canonical hG).2.2.2

/-- **4-approximation guarantee for Algorithm 4.1** (`main.tex:380`): lines 2–4 only remove arcs,
preserving the approximation factor `4`. -/
theorem algo2_four_approximation [Fintype V] [Nontrivial V] {G E_O : Digraph V} {T : Set V}
    (hG : IsTwoTConnected G T) (hOpt : IsOptimalM2TC G E_O T) :
    arcCount (algo2 G T) ≤ 4 * arcCount E_O :=
  (arcCount_mono (algo2_spec hG).1).trans (algo1_four_approximation hG hOpt)

/-- **Lines 2–5 of Algorithm 4.1** take `O(n(n + m))` query cost (`≤ 8 * C * n * (n + m)`,
`main.tex:400`) because `algo1Prog` outputs at most `8n` edges and each `testTwoT` query runs on a
subgraph of `G`. -/
theorem algo2Prog_pruning_cost_le [Fintype V]
    {oracle : {ι : Type u} → M2TCSubroutine V ι → ι}
    {weight : {ι : Type u} → M2TCSubroutine V ι → ℕ} {C : ℕ}
    (hsound : IsSoundM2TCOracle oracle) (hcost : SubroutineCostBound C weight)
    {G : Digraph V} {T : Set V} (hG : IsTwoTConnected G T) :
    let G₁ := FreeM.eval oracle (algo1Prog G T)
    FreeM.cost oracle weight (pruneTwoTProg T G₁ (arcList G₁)) ≤
      8 * C * Fintype.card V * (Fintype.card V + arcCount G) := by
  obtain ⟨h1le, _, h1arcs⟩ := algo1Prog_spec hsound hG
  set G₁ := FreeM.eval oracle (algo1Prog G T)
  calc
    FreeM.cost oracle weight (pruneTwoTProg T G₁ (arcList G₁))
        ≤ (arcList G₁).length * (C * (Fintype.card V + arcCount G₁)) :=
      pruneTwoTProg_cost hcost T G₁ (arcList G₁)
    _ = arcCount G₁ * (C * (Fintype.card V + arcCount G₁)) := by rw [arcList_length]
    _ ≤ (8 * Fintype.card V) * (C * (Fintype.card V + arcCount G)) :=
      Nat.mul_le_mul h1arcs (Nat.mul_le_mul_left C (Nat.add_le_add_left (arcCount_mono h1le) _))
    _ = 8 * C * Fintype.card V * (Fintype.card V + arcCount G) := by ring

/-- **Theorem 4.2 (`main.tex:396-398`)**: Algorithm 4.1 has `O(m^2)` subroutine query cost
(`≤ 18 * C * m^2`; see `WordRAMAlgos.lean` for the concrete Word-RAM time bound). -/
theorem algo2Prog_cost_le_quadratic [Fintype V] [Nontrivial V]
    {oracle : {ι : Type u} → M2TCSubroutine V ι → ι}
    {weight : {ι : Type u} → M2TCSubroutine V ι → ℕ} {C : ℕ}
    (hsound : IsSoundM2TCOracle oracle) (hcost : SubroutineCostBound C weight)
    {G : Digraph V} {T : Set V} (hG : IsTwoTConnected G T) :
    FreeM.cost oracle weight (algo2Prog G T) ≤ 18 * C * arcCount G ^ 2 := by
  simp only [algo2Prog, FreeM.cost_bind]
  have h1 := algo1Prog_cost_le_quadratic (oracle := oracle) hcost hG
  have h2 := algo2Prog_pruning_cost_le hsound hcost hG
  dsimp only at h2
  have h2n : 2 * Fintype.card V ≤ arcCount G := two_mul_card_le_arcCount_of_isTwoTConnected hG
  have h3 : 8 * C * Fintype.card V * (Fintype.card V + arcCount G) ≤ 8 * C * arcCount G ^ 2 := by
    have h4 : 8 * Fintype.card V * (Fintype.card V + arcCount G) ≤ 8 * arcCount G ^ 2 := by
      nlinarith
    calc
      8 * C * Fintype.card V * (Fintype.card V + arcCount G)
          = C * (8 * Fintype.card V * (Fintype.card V + arcCount G)) := by ring
      _ ≤ C * (8 * arcCount G ^ 2) := Nat.mul_le_mul_left C h4
      _ = 8 * C * arcCount G ^ 2 := by ring
  linarith

/-- **Section 4 observation (`main.tex:402`)**: on any minimal $2$-$T$-connected digraph `G`,
Algorithm 4.1 returns `G` itself. -/
theorem algo2_eq_self_of_isMinimalTwoTConnected [Fintype V] {G : Digraph V} {T : Set V}
    (hG : IsMinimalTwoTConnected G T) :
    algo2 G T = G := by
  obtain ⟨h2t, _⟩ := isMinimalTwoTConnected_iff.mp hG
  obtain ⟨_, hle, hmin2⟩ := algo2_spec h2t
  exact hG.eq_of_le hle (isMinimalTwoTConnected_iff.mp hmin2).1

/-- **Section 4 corollary (`main.tex:402`)**: every finite minimal $2$-$T$-connected digraph has
at most `8 * |V|` directed edges. -/
theorem arcCount_le_eight_mul_of_isMinimalTwoTConnected [Fintype V] {G : Digraph V} {T : Set V}
    (hG : IsMinimalTwoTConnected G T) :
    arcCount G ≤ 8 * Fintype.card V := by
  rw [← algo2_eq_self_of_isMinimalTwoTConnected hG]
  exact algo2_arcCount_le_eight_mul (isMinimalTwoTConnected_iff.mp hG).1

/-! ### Separation witness and joint non-vacuity across all branches -/

/-- A $2$-edge-connected digraph need not be $2$-$T$-connected (illustrating Figure 1(b),
`main.tex:283`): two bidirected triangles on `Fin 5` glued at vertex `0` form a $2$-edge-connected
digraph in which `0` is a strong articulation point. -/
theorem twoEdgeConnected_not_implies_twoTConnected :
    ∃ (G : Digraph (Fin 5)) (T : Set (Fin 5)),
      IsTwoEdgeConnected G ∧ ¬ IsTwoTConnected G T := by
  -- Bidirected triangle `{0, 1, 2}` glued at `0` to bidirected triangle `{0, 3, 4}`.
  let inL : Fin 5 → Prop := fun x ↦ x = 0 ∨ x = 1 ∨ x = 2
  let inR : Fin 5 → Prop := fun x ↦ x = 0 ∨ x = 3 ∨ x = 4
  let G : Digraph (Fin 5) :=
    { Adj := fun a b ↦ a ≠ b ∧ ((inL a ∧ inL b) ∨ (inR a ∧ inR b)) }
  have htri : ∀ (a b c : Fin 5) (u v : Fin 5),
      G.Adj a b → G.Adj b c → G.Adj c a → G.Adj b a → G.Adj c b → G.Adj a c →
      ∀ x y : Fin 5, (x = a ∨ x = b ∨ x = c) → (y = a ∨ y = b ∨ y = c) →
        ReflTransGen (G \ edgeDigraph u v).Adj x y := by
    intro a b c u v hab hbc hca hba hcb hac x y hx hy
    have hstep : ∀ p q r : Fin 5, G.Adj p q → G.Adj p r → G.Adj r q →
        p ≠ q → p ≠ r → r ≠ q → ReflTransGen (G \ edgeDigraph u v).Adj p q := by
      intro p q r hpq hpr hrq hpq' hpr' hrq'
      by_cases huv : p = u ∧ q = v
      · have h1 : (G \ edgeDigraph u v).Adj p r :=
          ⟨hpr, fun ⟨_, h2⟩ ↦ hrq' (h2.trans huv.2.symm)⟩
        have h2 : (G \ edgeDigraph u v).Adj r q :=
          ⟨hrq, fun ⟨h1', _⟩ ↦ hpr' (huv.1.trans h1'.symm)⟩
        exact (ReflTransGen.single h1).tail h2
      · exact ReflTransGen.single ⟨hpq, huv⟩
    by_cases hxy : x = y
    · exact hxy ▸ ReflTransGen.refl
    · rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact ReflTransGen.refl
      · exact hstep x y c hab hac hcb hxy (fun h ↦ (hca.1 (h.symm ▸ rfl)).elim)
          (fun h ↦ (hcb.1 h).elim)
      · exact hstep x y b hac hab hbc hxy (fun h ↦ (hab.1 h).elim) (fun h ↦ (hbc.1 h).elim)
      · exact hstep x y c hba hbc hca hxy (fun h ↦ (hbc.1 h).elim) (fun h ↦ (hca.1 h).elim)
      · exact ReflTransGen.refl
      · exact hstep x y a hbc hba hac hxy (fun h ↦ (hba.1 h).elim) (fun h ↦ (hac.1 h).elim)
      · exact hstep x y b hca hcb hba hxy (fun h ↦ (hcb.1 h).elim) (fun h ↦ (hba.1 h).elim)
      · exact hstep x y a hcb hca hab hxy (fun h ↦ (hca.1 h).elim) (fun h ↦ (hab.1 h).elim)
      · exact ReflTransGen.refl
  have h2e : IsTwoEdgeConnected G := by
    rw [isTwoEdgeConnected_iff]
    have hdel : ∀ u v : Fin 5, IsStronglyConnected (G \ edgeDigraph u v) := by
      intro u v
      rw [isStronglyConnected_iff]
      have hL : ∀ x y : Fin 5, inL x → inL y → ReflTransGen (G \ edgeDigraph u v).Adj x y :=
        htri 0 1 2 u v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have hR : ∀ x y : Fin 5, inR x → inR y → ReflTransGen (G \ edgeDigraph u v).Adj x y :=
        htri 0 3 4 u v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have h0L : inL 0 := Or.inl rfl
      have h0R : inR 0 := Or.inl rfl
      intro x y
      have hto0 : ReflTransGen (G \ edgeDigraph u v).Adj x 0 := by
        fin_cases x
        · exact ReflTransGen.refl
        · exact hL 1 0 (Or.inr (Or.inl rfl)) h0L
        · exact hL 2 0 (Or.inr (Or.inr rfl)) h0L
        · exact hR 3 0 (Or.inr (Or.inl rfl)) h0R
        · exact hR 4 0 (Or.inr (Or.inr rfl)) h0R
      have hfrom0 : ReflTransGen (G \ edgeDigraph u v).Adj 0 y := by
        fin_cases y
        · exact ReflTransGen.refl
        · exact hL 0 1 h0L (Or.inr (Or.inl rfl))
        · exact hL 0 2 h0L (Or.inr (Or.inr rfl))
        · exact hR 0 3 h0R (Or.inr (Or.inl rfl))
        · exact hR 0 4 h0R (Or.inr (Or.inr rfl))
      exact hto0.trans hfrom0
    refine ⟨(hdel 0 0).mono sdiff_le, fun u v _ ↦ hdel u v⟩
  refine ⟨G, {0}, h2e, fun h2t ↦ (isTwoTConnected_iff.mp h2t).2 0 rfl ?_⟩
  refine isStrongArticulationPoint_iff.mpr ⟨(isTwoEdgeConnected_iff.mp h2e).1, fun hSC0 ↦ ?_⟩
  have h13 : ReflTransGen (G.induce ({(0 : Fin 5)}ᶜ : Set (Fin 5))).Adj
      ⟨1, by decide⟩ ⟨3, by decide⟩ :=
    (isStronglyConnected_iff.mp hSC0) ⟨1, by decide⟩ ⟨3, by decide⟩
  have hstay : ∀ y : ↑({(0 : Fin 5)}ᶜ : Set (Fin 5)),
      ReflTransGen (G.induce ({(0 : Fin 5)}ᶜ : Set (Fin 5))).Adj ⟨1, by decide⟩ y →
      y.1 = 1 ∨ y.1 = 2 := by
    intro y hy
    induction hy with
    | refl => exact Or.inl rfl
    | @tail a b _ hab ih =>
      have hG_ab : G.Adj a.1 b.1 := Digraph.induce_adj.mp hab
      rcases ih with ha1 | ha2
      · rcases hG_ab.2 with ⟨_, hbL⟩ | ⟨haR, _⟩
        · rcases hbL with hb0 | hb1 | hb2
          · exact (b.2 hb0).elim
          · exact Or.inl hb1
          · exact Or.inr hb2
        · exfalso; rw [ha1] at haR; rcases haR with h | h | h <;> exact absurd h (by decide)
      · rcases hG_ab.2 with ⟨_, hbL⟩ | ⟨haR, _⟩
        · rcases hbL with hb0 | hb1 | hb2
          · exact (b.2 hb0).elim
          · exact Or.inl hb1
          · exact Or.inr hb2
        · exfalso; rw [ha2] at haR; rcases haR with h | h | h <;> exact absurd h (by decide)
  rcases hstay ⟨3, by decide⟩ h13 with h | h <;> exact absurd h (by decide)

/-- Non-degenerate joint non-vacuity witness: on `K_4` (`Fin 4`), every target set `T ⊆ Fin 4`
(covering all four branches `T = ∅`, `T = univ`, `0 < |T| ≤ 2`, and `2 < |T| < 4`) satisfies the
hypotheses of Lemmas 2.2 and 3.1 (`r = 8`) and Theorems 2.3, 2.4, and 4.2 with the canonical
oracle and a unit-constant linear/quadratic cost model. -/
theorem joint_nonvacuity_witness_K4 :
    ∃ (G : Digraph (Fin 4)) (weight : {ι : Type} → M2TCSubroutine (Fin 4) ι → ℕ),
      SubroutineCostBound 1 weight ∧
      ∀ T : Set (Fin 4),
        IsTwoTConnected G T ∧
        IsMinimalTwoTConnected (algo2 G T) T ∧
        arcCount (algo1 G T) ≤ 8 * Fintype.card (Fin 4) ∧
        FreeM.cost canonicalM2TCOracle weight (algo2Prog G T) ≤ 18 * 1 * arcCount G ^ 2 := by
  let K4 : Digraph (Fin 4) := { Adj := fun a b ↦ a ≠ b }
  let weight : {ι : Type} → M2TCSubroutine (Fin 4) ι → ℕ := fun {ι} q ↦
    match q with
    | .testTwoEdge H => Fintype.card (Fin 4) + arcCount H
    | .testTwoT H _ => Fintype.card (Fin 4) + arcCount H
    | .minTwoVertex _ => Fintype.card (Fin 4) ^ 2
    | .spanningTreeCompl H _ _ => Fintype.card (Fin 4) + arcCount H
    | .independentTrees H _ => Fintype.card (Fin 4) + arcCount H
  have hcost : SubroutineCostBound 1 weight := by
    rw [subroutineCostBound_iff]
    refine ⟨fun _ ↦ by simp [weight], fun _ _ ↦ by simp [weight], fun _ ↦ by simp [weight],
      fun _ _ _ ↦ by simp [weight], fun _ _ ↦ by simp [weight]⟩
  have hV3 : (3 : ℕ∞) ≤ ENat.card (Fin 4) := by
    rw [ENat.card_eq_coe_fintype_card]; norm_num
  have hK4_2v : IsTwoVertexConnected K4 := by
    rw [isTwoVertexConnected_iff]
    refine ⟨isStronglyConnected_iff.mpr fun a b ↦ ?_, hV3, fun u hu ↦ ?_⟩
    · by_cases hab : a = b
      · exact hab ▸ ReflTransGen.refl
      · exact ReflTransGen.single hab
    · apply (isStrongArticulationPoint_iff.mp hu).2
      rw [isStronglyConnected_iff]
      intro a b
      by_cases hab : a = b
      · exact hab ▸ ReflTransGen.refl
      · exact ReflTransGen.single (Digraph.induce_adj.mpr fun h ↦ hab (Subtype.ext h))
  refine ⟨K4, weight, hcost, fun T ↦ ?_⟩
  have h2t : IsTwoTConnected K4 T :=
    ((isTwoTConnected_univ_iff hV3).mpr hK4_2v).anti_set (Set.subset_univ T)
  exact ⟨h2t, (algo2_spec h2t).2.2, algo1_arcCount_le_eight_mul h2t,
    algo2Prog_cost_le_quadratic isSoundM2TCOracle_canonical hcost h2t⟩

end

end Papers.arxiv_2409_19773
