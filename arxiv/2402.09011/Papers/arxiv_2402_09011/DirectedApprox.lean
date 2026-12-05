module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Gil, "Improved Deterministic
   Distributed Maximum Weight Independent Set Approximation in Sparse Graphs", arXiv:2402.09011,
   https://arxiv.org/abs/2402.09011. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_09011.ArboricityBasic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Directed Bounded-Out-Degree MWIS Approximation (Section 5, Algorithm 5 & Theorem 5.1 / 1.9)

This module formalizes the Section 5 upper bound (`main.tex:602-659`):

* **Algorithm 5 (`alg:directed`, `directedMWISProtocol`)**: on a directed graph `D` of maximum
  out-degree at most `d ≥ 1` (`HasOutDegreeBound D d`) with underlying communication graph
  `G = digraphUndirected D`, injective UIDs `uid : V → Fin N`, consistent local edge orientation
  `(outUids v, inUids v)`, and weights `w : V → ℝ`:
  - Phase 1: computes a proper `(36 * d²)`-coloring `c` via `linialDirectedProtocol d N` in
    `2 * Nat.logStar N + 3` `CONGEST` rounds.
  - Phase 2: runs `Sparse_Set(c, d)` on the color-increasing subgraph
    `G_inc = {(v → u) ∈ D | c(v) < c(u)}` to obtain `X` (`d`-approx of `OPT(G)`).
  - Phase 3: runs `Sparse_Set(-c, d)` (represented by `revColor c v = 36 * d² - 1 - c v`) on
    `G(X)` to obtain the independent set `X'` (`2 * d²`-approx of `OPT(G)`).
* **Section 5 Claims**: proves Observation 5.2 (`observation:directed-feasible`), Observation 5.3
  (`observation:directed-bounded-coloring`), Lemma 5.4 (`lemma:directed-opt-inc`), Observation 5.5
  (`observation:directed(-c)`), Corollary 5.6 (`corollary:approximation`), and Theorem 5.1 / 1.9
  (`theorem:directed-approximation`, `2 * d²`-approx in `2 * Nat.logStar N + 144 * d² + 5`
  synchronous `CONGEST` rounds).

## Main definitions

* `digraphInNeighbors`, `increasingSubgraph`, `revColor`: Section 5 directed-graph constructions.
* `sparseSetOnIncreasingProtocol`, `directedMWISProtocol`, `directedMWISRounds`: Algorithm 5.

## Main results

* `observation_directed_bounded_coloring`, `lemma_directed_opt_inc`, `observation_directed_neg_c`,
  `theorem_directed_approximation`: Section 5 upper-bound results (`Theorem 5.1 / 1.9`).
-/

public section

namespace Papers.arxiv_2402_09011

open Cslib.Distributed.LocalGraph Finset

section DirectedApprox

/-- The incoming neighbors `{u ∈ V | D.Adj u v}` of vertex `v` in a directed graph `D`. -/
@[expose] def digraphInNeighbors {V : Type*} [Fintype V] (D : Digraph V) [DecidableRel D.Adj]
    (v : V) : Finset V :=
  Finset.univ.filter fun u => D.Adj u v

theorem mem_digraphInNeighbors {V : Type*} [Fintype V] {D : Digraph V} [DecidableRel D.Adj]
    {v u : V} : u ∈ digraphInNeighbors D v ↔ D.Adj u v := by
  simp [digraphInNeighbors]

/-- The color-increasing subgraph `G_inc = (V, E_inc)` (`main.tex:614`), containing the undirected
edge `{u, v}` whenever `u ≠ v` and either `(u → v) ∈ D` with `c u < c v` or `(v → u) ∈ D` with
`c v < c u`. -/
@[expose] def increasingSubgraph {V : Type*} {k : ℕ} (D : Digraph V) (c : V → Fin k) :
    SimpleGraph V where
  Adj u v := u ≠ v ∧ ((D.Adj u v ∧ c u < c v) ∨ (D.Adj v u ∧ c v < c u))
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

instance instDecidableRelIncreasingSubgraph {V : Type*} {k : ℕ} (D : Digraph V)
    [DecidableRel D.Adj] (c : V → Fin k) [DecidableEq V] :
    DecidableRel (increasingSubgraph D c).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ (_ ∨ _)))

theorem increasingSubgraph_le_undirected {V : Type*} {k : ℕ} (D : Digraph V) (c : V → Fin k) :
    increasingSubgraph D c ≤ digraphUndirected D := by
  intro u v ⟨hne, h⟩
  refine ⟨hne, ?_⟩
  rcases h with ⟨h1, _⟩ | ⟨h2, _⟩
  · exact Or.inl h1
  · exact Or.inr h2

/-- Reversed color `-c` represented in `Fin k` as `v ↦ k - 1 - c v` (`main.tex:616`). -/
@[expose] def revColor {V : Type*} {k : ℕ} (c : V → Fin k) (v : V) : Fin k :=
  ⟨k - 1 - (c v).1, by have := (c v).2; omega⟩

theorem revColor_lt_iff {V : Type*} {k : ℕ} (c : V → Fin k) (u v : V) :
    revColor c u < revColor c v ↔ c v < c u := by
  change k - 1 - (c u).1 < k - 1 - (c v).1 ↔ (c v).1 < (c u).1
  have hu := (c u).2
  have hv := (c v).2
  omega

theorem revColor_ne_iff {V : Type*} {k : ℕ} (c : V → Fin k) (u v : V) :
    revColor c u ≠ revColor c v ↔ c u ≠ c v := by
  have hu := (c u).2
  have hv := (c v).2
  constructor
  · intro h heq
    exact h (by simp only [revColor, heq])
  · intro h heq
    have hv' := congrArg Fin.val heq
    change k - 1 - (c u).1 = k - 1 - (c v).1 at hv'
    exact h (Fin.ext (by omega))

/-- **Observation 5.3 (`observation:directed-bounded-coloring`, `main.tex:630-635`)**:
for any coloring `c : V → Fin k` of a directed graph `D` with out-degree at most `d`,
`c` is a `d`-bounded coloring of `increasingSubgraph D c`. -/
theorem observation_directed_bounded_coloring {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] {d k : ℕ} (hD : HasOutDegreeBound D d)
    (c : V → Fin k) :
    IsBetaBoundedColoring (increasingSubgraph D c) d c := by
  refine ⟨fun u v ⟨_, huv⟩ hEq => ?_, fun v => ?_⟩
  · rcases huv with ⟨_, hlt⟩ | ⟨_, hlt⟩ <;> rw [hEq] at hlt <;> exact lt_irrefl _ hlt
  · have hsub : largerNeighbors (increasingSubgraph D c) c v ⊆ digraphOutNeighbors D v := by
      intro u hu
      obtain ⟨⟨_, huv⟩, hlt⟩ := mem_largerNeighbors.1 hu
      rw [mem_digraphOutNeighbors]
      rcases huv with ⟨h1, _⟩ | ⟨_, hgt⟩
      · exact h1
      · exact absurd hlt (lt_asymm hgt)
    exact (Finset.card_le_card hsub).trans (hD.2 v)

/-- **Lemma 5.4 (`lemma:directed-opt-inc`, `main.tex:637-642`)**:
running `Sparse_Set(c, d)` on `G_inc = increasingSubgraph D c` yields `X` with
`OPT(G) ≤ d * w(X)`. -/
theorem lemma_directed_opt_inc {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] {d k : ℕ} (hd : 1 ≤ d) (hD : HasOutDegreeBound D d)
    (w : V → ℝ) (c : V → Fin k) :
    let G := digraphUndirected D
    let G_inc := increasingSubgraph D c
    let X := sparseSetSet G_inc w c d
    G_inc.IsIndepSet (X : Set V) ∧ optMWIS G w ≤ (d : ℝ) * weightSum w X := by
  intro G G_inc X
  have hc := observation_directed_bounded_coloring D hD c
  have hbeta := betaApprox_spec G_inc w c (by omega) hc
  have hopt_le : optMWIS G w ≤ optMWIS G_inc w :=
    optMWIS_anti (increasingSubgraph_le_undirected D c) w
  exact ⟨hbeta.2.1.1, hopt_le.trans hbeta.2.1.2⟩

/-- **Observation 5.5 (`observation:directed(-c)`, `main.tex:644-649`)**:
given a proper coloring `c : V → Fin k` of `G = digraphUndirected D` and an independent set `X` of
`G_inc = increasingSubgraph D c`, the reversed coloring `revColor c` is a `d`-bounded coloring of
`G.induce X`. -/
theorem observation_directed_neg_c {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] {d k : ℕ} (hD : HasOutDegreeBound D d)
    {c : V → Fin k} (hc : IsProperNodeColoring (digraphUndirected D) c)
    {X : Finset V} (hX : (increasingSubgraph D c).IsIndepSet (X : Set V)) :
    IsBetaBoundedColoring ((digraphUndirected D).induce (X : Set V)) d
      (fun v : ↥(X : Set V) => revColor c v.1) := by
  refine ⟨fun u v huv => (revColor_ne_iff c u.1 v.1).2 (hc u.1 v.1 huv), fun v => ?_⟩
  let emb : ↥(X : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hsub : (largerNeighbors ((digraphUndirected D).induce (X : Set V))
      (fun u => revColor c u.1) v).map emb ⊆ digraphOutNeighbors D v.1 := by
    intro u hu
    simp only [Finset.mem_map, emb, Function.Embedding.coeFn_mk] at hu
    obtain ⟨u', hu', rfl⟩ := hu
    obtain ⟨huv, hlt_rev⟩ := mem_largerNeighbors.1 hu'
    have hlt_c : c u'.1 < c v.1 := (revColor_lt_iff c v.1 u'.1).1 hlt_rev
    rw [mem_digraphOutNeighbors]
    rcases huv.2 with hvu | huv_dir
    · exact hvu
    · exfalso
      have hinc : (increasingSubgraph D c).Adj u'.1 v.1 :=
        ⟨huv.1.symm, Or.inl ⟨huv_dir, hlt_c⟩⟩
      exact hX u'.2 v.2 huv.1.symm hinc
  rw [← Finset.card_map emb]
  exact (Finset.card_le_card hsub).trans (hD.2 v.1)

/-- Phase-2 `CONGEST` protocol simulating `Sparse_Set(c, d)` on `G_inc` while communicating on
`digraphUndirected D`: each node tags its `SparseSetMsg` with `(uid v, c v)` and accepts messages
from neighbors `u` satisfying `(c v < c u ∧ uid u ∈ outUids v) ∨ (c u < c v ∧ uid u ∈ inUids v)`. -/
@[expose] noncomputable def sparseSetOnIncreasingProtocol (N k d : ℕ) :
    BroadcastProtocol
      ((Fin N × Finset (Fin N) × Finset (Fin N)) × (Fin k × ℝ))
      ((Fin N × Finset (Fin N) × Finset (Fin N)) × Fin k × SparseSetState k)
      (Fin N × Fin k × SparseSetMsg k)
      (Bool × Fin k × ℝ) where
  init p := (p.1, p.2.1, (sparseSetProtocol k d).init p.2)
  send r st := (st.1.1, st.2.1, (sparseSetProtocol k d).send r st.2.2)
  recv r st ms :=
    let outUids := st.1.2.1
    let inUids := st.1.2.2
    let cv := st.2.1
    let filtered := ms.filterMap fun m =>
      if (cv < m.2.1 && decide (m.1 ∈ outUids)) || (m.2.1 < cv && decide (m.1 ∈ inUids)) then
        some m.2.2
      else none
    (st.1, cv, (sparseSetProtocol k d).recv r st.2.2 filtered)
  output st := ((sparseSetProtocol k d).output st.2.2, ⟨k - 1 - st.2.1.1, by omega⟩, st.2.2.weight)

theorem protocolHasCongestBandwidth_sparseSetOnIncreasing (N k d : ℕ) :
    ProtocolHasCongestBandwidth (sparseSetOnIncreasingProtocol N k d)
      9 (max 4 (max N k)) 1 := by
  have h1 : HasCongestBandwidth (Fin k × SparseSetMsg k)
      (1 + 3 + 2) (max (max 2 1) (max k (max 4 k))) (0 + 1) :=
    hasCongestBandwidth_prod (hasCongestBandwidth_fin k)
      (protocolHasCongestBandwidth_sparseSetProtocol k d)
  have h2 := hasCongestBandwidth_prod (hasCongestBandwidth_fin N) h1
  refine hasCongestBandwidth_mono h2 (by omega) ?_ (by omega)
  omega

private theorem sparseSetOnIncreasing_state {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] {N k d : ℕ}
    (uid : V → Fin N) (huid : Function.Injective uid)
    (c : V → Fin k) (w : V → ℝ) :
    let G := digraphUndirected D
    let G_inc := increasingSubgraph D c
    let inp : V → (Fin N × Finset (Fin N) × Finset (Fin N)) × (Fin k × ℝ) :=
      fun v => ((uid v, (digraphOutNeighbors D v).image uid,
        (digraphInNeighbors D v).image uid), (c v, w v))
    ∀ r v,
      (sparseSetOnIncreasingProtocol N k d).state G inp r v =
        ((inp v).1, c v, (sparseSetProtocol k d).state G_inc (fun u => (c u, w u)) r v) := by
  intro G G_inc inp r
  induction r with
  | zero => intro v; rfl
  | succ r ih =>
    intro v
    rw [BroadcastProtocol.state_succ, BroadcastProtocol.state_succ]
    change (((sparseSetOnIncreasingProtocol N k d).state G inp r v).1,
      ((sparseSetOnIncreasingProtocol N k d).state G inp r v).2.1,
      (sparseSetProtocol k d).recv r
        ((sparseSetOnIncreasingProtocol N k d).state G inp r v).2.2 _) = _
    rw [ih v]
    congr 1; congr 1; congr 1
    rw [Multiset.filterMap_map]
    have hpred : ∀ u : V,
        (let m := (sparseSetOnIncreasingProtocol N k d).send r
            ((sparseSetOnIncreasingProtocol N k d).state G inp r u)
          if (c v < m.2.1 && decide (m.1 ∈ (inp v).1.2.1)) ||
             (m.2.1 < c v && decide (m.1 ∈ (inp v).1.2.2)) then
            some m.2.2 else none) =
        if u ∈ G_inc.neighborFinset v then
          some ((sparseSetProtocol k d).send r
            ((sparseSetProtocol k d).state G_inc (fun z => (c z, w z)) r u))
        else none := by
      intro u
      change (if (c v < ((sparseSetOnIncreasingProtocol N k d).state G inp r u).2.1 &&
            decide (((sparseSetOnIncreasingProtocol N k d).state G inp r u).1.1 ∈ (inp v).1.2.1)) ||
          (((sparseSetOnIncreasingProtocol N k d).state G inp r u).2.1 < c v &&
            decide (((sparseSetOnIncreasingProtocol N k d).state G inp r u).1.1 ∈
              (inp v).1.2.2)) then
          some ((sparseSetProtocol k d).send r
            ((sparseSetOnIncreasingProtocol N k d).state G inp r u).2.2)
        else none) = _
      rw [ih u]
      have hout : uid u ∈ (inp v).1.2.1 ↔ D.Adj v u := by
        simp only [inp, Finset.mem_image, mem_digraphOutNeighbors]
        exact ⟨fun ⟨z, hz, hEq⟩ => huid hEq ▸ hz, fun h => ⟨u, h, rfl⟩⟩
      have hin : uid u ∈ (inp v).1.2.2 ↔ D.Adj u v := by
        simp only [inp, Finset.mem_image, mem_digraphInNeighbors]
        exact ⟨fun ⟨z, hz, hEq⟩ => huid hEq ▸ hz, fun h => ⟨u, h, rfl⟩⟩
      have hcond :
          (((c v < c u && decide (uid u ∈ (inp v).1.2.1)) ||
            (c u < c v && decide (uid u ∈ (inp v).1.2.2))) = true) ↔
          u ∈ G_inc.neighborFinset v := by
        rw [G_inc.mem_neighborFinset]
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, hout, hin, G_inc,
          increasingSubgraph]
        constructor
        · rintro (⟨hlt, hdir⟩ | ⟨hlt, hdir⟩)
          · exact ⟨fun heq => by subst heq; exact lt_irrefl _ hlt, Or.inl ⟨hdir, hlt⟩⟩
          · exact ⟨fun heq => by subst heq; exact lt_irrefl _ hlt, Or.inr ⟨hdir, hlt⟩⟩
        · rintro ⟨_, ⟨hdir, hlt⟩ | ⟨hdir, hlt⟩⟩
          · exact Or.inl ⟨hlt, hdir⟩
          · exact Or.inr ⟨hlt, hdir⟩
      change (if ((c v < c u && decide (uid u ∈ (inp v).1.2.1)) ||
            (c u < c v && decide (uid u ∈ (inp v).1.2.2))) = true then _ else none) = _
      by_cases hu : u ∈ G_inc.neighborFinset v
      · have htrue : ((c v < c u && decide (uid u ∈ (inp v).1.2.1)) ||
            (c u < c v && decide (uid u ∈ (inp v).1.2.2))) = true := hcond.2 hu
        simp only [htrue, hu, ↓reduceIte]
      · have hfalse : ((c v < c u && decide (uid u ∈ (inp v).1.2.1)) ||
            (c u < c v && decide (uid u ∈ (inp v).1.2.2))) = false :=
          Bool.eq_false_iff.2 (mt hcond.1 hu)
        simp only [hfalse, hu, Bool.false_eq_true, ↓reduceIte]
    have hcongr :
        ((G.neighborFinset v).val.filterMap
          ((fun m : Fin N × Fin k × SparseSetMsg k =>
            if (c v < m.2.1 && decide (m.1 ∈ (inp v).1.2.1)) ||
               (m.2.1 < c v && decide (m.1 ∈ (inp v).1.2.2)) then
              some m.2.2 else none) ∘
          fun u => (sparseSetOnIncreasingProtocol N k d).send r
            ((sparseSetOnIncreasingProtocol N k d).state G inp r u))) =
        ((G.neighborFinset v).val.filterMap fun u =>
          if u ∈ G_inc.neighborFinset v then
            some ((sparseSetProtocol k d).send r
              ((sparseSetProtocol k d).state G_inc (fun z => (c z, w z)) r u))
          else none) := by
      have hfun :
          ((fun m : Fin N × Fin k × SparseSetMsg k =>
            if (c v < m.2.1 && decide (m.1 ∈ (inp v).1.2.1)) ||
               (m.2.1 < c v && decide (m.1 ∈ (inp v).1.2.2)) then
              some m.2.2 else none) ∘
          fun u => (sparseSetOnIncreasingProtocol N k d).send r
            ((sparseSetOnIncreasingProtocol N k d).state G inp r u)) =
          fun u => if u ∈ G_inc.neighborFinset v then
            some ((sparseSetProtocol k d).send r
              ((sparseSetProtocol k d).state G_inc (fun z => (c z, w z)) r u))
          else none := funext hpred
      rw [hfun]
    rw [hcongr]
    have hsub : G_inc.neighborFinset v ⊆ G.neighborFinset v := fun u hu =>
      (G.mem_neighborFinset v u).2
        (increasingSubgraph_le_undirected D c ((G_inc.mem_neighborFinset v u).1 hu))
    have hsplit : (G.neighborFinset v).val =
        (G_inc.neighborFinset v).val + (G.neighborFinset v \ G_inc.neighborFinset v).val := by
      rw [← Finset.disjUnion_val _ _ Finset.disjoint_sdiff, Finset.disjUnion_eq_union,
        Finset.union_sdiff_of_subset hsub]
    rw [hsplit, Multiset.filterMap_add]
    have h1 : ((G_inc.neighborFinset v).val.filterMap fun u =>
        if u ∈ G_inc.neighborFinset v then
          some ((sparseSetProtocol k d).send r
            ((sparseSetProtocol k d).state G_inc (fun z => (c z, w z)) r u))
        else none) =
        (G_inc.neighborFinset v).val.map fun u =>
          (sparseSetProtocol k d).send r
            ((sparseSetProtocol k d).state G_inc (fun z => (c z, w z)) r u) := by
      rw [← Multiset.filterMap_eq_map]
      have haux : ∀ s : Multiset V, (∀ u ∈ s, u ∈ G_inc.neighborFinset v) →
          (s.filterMap fun u =>
            if u ∈ G_inc.neighborFinset v then
              some ((sparseSetProtocol k d).send r
                ((sparseSetProtocol k d).state G_inc (fun z => (c z, w z)) r u))
            else none) =
          s.filterMap fun u =>
            some ((sparseSetProtocol k d).send r
              ((sparseSetProtocol k d).state G_inc (fun z => (c z, w z)) r u)) := by
        intro s hs
        induction s using Multiset.induction_on with
        | empty => simp
        | cons a s ihs =>
          have ha : a ∈ G_inc.neighborFinset v := hs a (Multiset.mem_cons_self a s)
          rw [Multiset.filterMap_cons, Multiset.filterMap_cons]
          simp only [ha, ↓reduceIte, ihs fun u hu => hs u (Multiset.mem_cons_of_mem hu)]
      exact haux _ fun u hu => hu
    have h2 : ((G.neighborFinset v \ G_inc.neighborFinset v).val.filterMap fun u =>
        if u ∈ G_inc.neighborFinset v then
          some ((sparseSetProtocol k d).send r
            ((sparseSetProtocol k d).state G_inc (fun z => (c z, w z)) r u))
        else none) = 0 := by
      refine Multiset.eq_zero_of_forall_notMem fun m hm => ?_
      obtain ⟨u, hu, hEq⟩ := (Multiset.mem_filterMap _ _).1 hm
      have hu' : u ∈ G.neighborFinset v \ G_inc.neighborFinset v := hu
      have hnot : u ∉ G_inc.neighborFinset v := (Finset.mem_sdiff.1 hu').2
      simp [hnot] at hEq
    rw [h1, h2, add_zero]

/-- **Algorithm 5 (`alg:directed`, `main.tex:609-619`)**:
Phase 1 (`linialDirectedProtocol d N`) + Phase 2 (`sparseSetOnIncreasingProtocol N (36 * d²) d`)
+ Phase 3 (`onInducedSubgraph (sparseSetProtocol (36 * d²) d)` with reversed color `-c`). -/
@[expose] noncomputable def directedMWISProtocol (N d : ℕ) (hd : 1 ≤ d) :=
  let k := 36 * d ^ 2
  have hk : 0 < k := by
    have : 1 ≤ d ^ 2 := Nat.one_le_pow 2 d hd
    dsimp only [k]
    omega
  let phase1 :=
    ((withContext (C := (Fin N × Finset (Fin N) × Finset (Fin N)) × ℝ)
      (linialDirectedProtocol d N)).comapInput fun p :
        (Fin N × Finset (Fin N) × Finset (Fin N)) × ℝ => (p, (p.1.1, p.1.2.1))).mapOutput
      fun q => (q.1.1, (if h : q.2 < k then ⟨q.2, h⟩ else ⟨0, hk⟩, q.1.2))
  let phase12 := phase1.seq (linialRounds N) (sparseSetOnIncreasingProtocol N k d)
  let phase3 := (onInducedSubgraph (sparseSetProtocol k d)).mapOutput fun q => q.1 && q.2
  phase12.seq (linialRounds N + sparseSetRounds k) phase3

/-- Total synchronous `CONGEST` round count of Algorithm 5:
`2 * Nat.logStar N + 144 * d² + 5 = O(d² + log* N)`. -/
@[expose] def directedMWISRounds (N d : ℕ) : ℕ :=
  linialRounds N + sparseSetRounds (36 * d ^ 2) + sparseSetRounds (36 * d ^ 2)

theorem directedMWISRounds_eq (N d : ℕ) :
    directedMWISRounds N d = 2 * Nat.logStar N + 144 * d ^ 2 + 5 := by
  rw [directedMWISRounds, linialRounds_eq, sparseSetRounds_eq]
  ring

theorem protocolHasCongestBandwidth_directedMWIS (N d : ℕ) (hd : 1 ≤ d) :
    ProtocolHasCongestBandwidth (directedMWISProtocol N d hd)
      11 (max 4 (max (max 2 N) (36 * d ^ 2))) 1 := by
  let k := 36 * d ^ 2
  have h1 := protocolHasCongestBandwidth_polyDirectedBounded (linialProperSchedule d N) N
  have h2 := protocolHasCongestBandwidth_sparseSetOnIncreasing N k d
  have h12 := hasCongestBandwidth_sum h1 h2
  have h3 := hasCongestBandwidth_option (by omega)
    (protocolHasCongestBandwidth_sparseSetProtocol k d)
  have h123 := hasCongestBandwidth_sum h12 h3
  refine hasCongestBandwidth_mono h123 (by omega) ?_ (by omega)
  omega

/-- **Theorem 5.1 / Theorem 1.9 (`theorem:directed-approximation`, `main.tex:217-219, 606-659`)**
together with **Observation 5.2 (`observation:directed-feasible`)** and **Corollary 5.6
(`corollary:approximation`)**: on any directed graph `D` with out-degree at most `d` (`1 ≤ d`),
injective UIDs `uid : V → Fin N`, consistent orientation encoding `(outUids, inUids)`, and weights
`w : V → ℝ`, Algorithm 5 (`directedMWISProtocol`) computes a `2 * d ^ 2`-approximation `X'` for
MWIS in `2 * Nat.logStar N + 144 * d ^ 2 + 5 = O(d² + log* N)` synchronous `CONGEST` rounds. -/
theorem theorem_directed_approximation {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] {N d : ℕ} (hd : 1 ≤ d) (hD : HasOutDegreeBound D d)
    (uid : V → Fin N) (huid : Function.Injective uid) (w : V → ℝ) :
    let G := digraphUndirected D
    let inp : V → (Fin N × Finset (Fin N) × Finset (Fin N)) × ℝ :=
      fun v => ((uid v, (digraphOutNeighbors D v).image uid,
        (digraphInNeighbors D v).image uid), w v)
    let X' := Finset.univ.filter fun v =>
      (directedMWISProtocol N d hd).run G inp (directedMWISRounds N d) v = true
    ProtocolHasCongestBandwidth (directedMWISProtocol N d hd)
      11 (max 4 (max (max 2 N) (36 * d ^ 2))) 1 ∧
    directedMWISRounds N d = 2 * Nat.logStar N + 144 * d ^ 2 + 5 ∧
    IsApproxMWIS G w (2 * (d : ℝ) ^ 2) X' := by
  intro G inp X'
  refine ⟨protocolHasCongestBandwidth_directedMWIS N d hd, directedMWISRounds_eq N d, ?_⟩
  let k := 36 * d ^ 2
  have hk : 0 < k := by
    have : 1 ≤ d ^ 2 := Nat.one_le_pow 2 d hd
    dsimp only [k]
    omega
  obtain ⟨_, hc_prop_nat, hc_lt⟩ := linialDirected_spec D hd hD uid huid
  let c : V → Fin k := fun v =>
    ⟨(linialDirectedProtocol d N).run G (fun u => (uid u, (digraphOutNeighbors D u).image uid))
      (linialRounds N) v, hc_lt v⟩
  have hc_prop : IsProperNodeColoring G c := fun u v huv hEq => by
    have hval : (c u).1 = (c v).1 := congrArg Fin.val hEq
    exact hc_prop_nat u v huv hval
  let G_inc := increasingSubgraph D c
  let X : Finset V := sparseSetSet G_inc w c d
  obtain ⟨hX_ind_inc, hX_opt⟩ := lemma_directed_opt_inc D hd hD w c
  let GX := G.induce (X : Set V)
  let cRev : ↥(X : Set V) → Fin k := fun v => revColor c v.1
  let wX : ↥(X : Set V) → ℝ := fun v => w v.1
  have hrev_bounded : IsBetaBoundedColoring GX d cRev :=
    observation_directed_neg_c D hD hc_prop hX_ind_inc
  have hphase3 := betaApprox_spec GX wX cRev (by omega) hrev_bounded
  let X'sub : Finset ↥(X : Set V) := sparseSetSet GX wX cRev d
  -- Identify `X'` with `X'sub.map Subtype.val`.
  have hmem_X' : ∀ v : V, v ∈ X' ↔ ∃ hv : v ∈ X, ⟨v, hv⟩ ∈ X'sub := by
    intro v
    simp only [X', Finset.mem_filter, Finset.mem_univ, true_and]
    rw [directedMWISProtocol, directedMWISRounds, BroadcastProtocol.seq_run,
      BroadcastProtocol.mapOutput_run]
    have hphase1 :
        (((withContext (C := (Fin N × Finset (Fin N) × Finset (Fin N)) × ℝ)
          (linialDirectedProtocol d N)).comapInput fun p :
            (Fin N × Finset (Fin N) × Finset (Fin N)) × ℝ => (p, (p.1.1, p.1.2.1))).mapOutput
          fun q => (q.1.1, (if h : q.2 < k then ⟨q.2, h⟩ else ⟨0, hk⟩, q.1.2))).run G inp
            (linialRounds N) =
        fun u => ((inp u).1, (c u, w u)) := by
      funext u
      rw [BroadcastProtocol.mapOutput_run, BroadcastProtocol.comapInput_run]
      have hctx := withContext_run (linialDirectedProtocol d N) G inp
        (fun z => (uid z, (digraphOutNeighbors D z).image uid)) (linialRounds N) u
      have hcomp : (fun p : (Fin N × Finset (Fin N) × Finset (Fin N)) × ℝ =>
          (p, (p.1.1, p.1.2.1))) ∘ inp =
          fun z => (inp z, (uid z, (digraphOutNeighbors D z).image uid)) := rfl
      rw [hcomp, hctx]
      have hlt_u : (linialDirectedProtocol d N).run G
          (fun z => (uid z, (digraphOutNeighbors D z).image uid)) (linialRounds N) u < k := hc_lt u
      simp only [hlt_u, ↓reduceDIte]
      rfl
    have hphase12 :
        ((((withContext (C := (Fin N × Finset (Fin N) × Finset (Fin N)) × ℝ)
          (linialDirectedProtocol d N)).comapInput fun p :
            (Fin N × Finset (Fin N) × Finset (Fin N)) × ℝ => (p, (p.1.1, p.1.2.1))).mapOutput
          fun q => (q.1.1, (if h : q.2 < k then ⟨q.2, h⟩ else ⟨0, hk⟩, q.1.2))).seq
            (linialRounds N) (sparseSetOnIncreasingProtocol N k d)).run G inp
            (linialRounds N + sparseSetRounds k) =
        fun u => (decide (u ∈ X), (revColor c u, w u)) := by
      funext u
      rw [BroadcastProtocol.seq_run, hphase1]
      have hst := sparseSetOnIncreasing_state D (d := d) uid huid c w (sparseSetRounds k) u
      change ((sparseSetProtocol k d).output
          (((sparseSetOnIncreasingProtocol N k d).state G _ (sparseSetRounds k) u).2.2),
        (⟨k - 1 - (((sparseSetOnIncreasingProtocol N k d).state G _
          (sparseSetRounds k) u).2.1).1, _⟩ : Fin k),
        (((sparseSetOnIncreasingProtocol N k d).state G _ (sparseSetRounds k) u).2.2).weight) = _
      rw [hst]
      have hwt_u : ((sparseSetProtocol k d).state G_inc (fun z => (c z, w z))
          (sparseSetRounds k) u).weight = w u :=
        sparseSetCoreState_weight G_inc d false (fun z => (c z, w z)) (sparseSetRounds k) u
      have hbool : (sparseSetProtocol k d).run G_inc (fun z => (c z, w z)) (sparseSetRounds k) u =
          decide (u ∈ X) := by
        by_cases hu : u ∈ X
        · rw [decide_eq_true hu]
          exact (mem_sparseSetCoreSet_run_iff G_inc w c d false u).1 hu
        · rw [decide_eq_false hu]
          exact Bool.eq_false_iff.2 (mt (mem_sparseSetCoreSet_run_iff G_inc w c d false u).2 hu)
      refine Prod.ext hbool (Prod.ext rfl hwt_u)
    rw [hphase12]
    by_cases hv : v ∈ X
    · have hind := onInducedSubgraph_run (sparseSetProtocol k d) G X (fun u => (revColor c u, w u))
        (sparseSetRounds k) ⟨v, hv⟩
      rw [hind]
      simp only [Bool.true_and]
      constructor
      · intro htrue
        exact ⟨hv, (mem_sparseSetCoreSet_run_iff GX wX cRev d false ⟨v, hv⟩).2 htrue⟩
      · rintro ⟨_, hmem⟩
        exact (mem_sparseSetCoreSet_run_iff GX wX cRev d false ⟨v, hv⟩).1 hmem
    · have hst := (onInducedSubgraph_state (sparseSetProtocol k d) G X
        (fun u => (revColor c u, w u)) (sparseSetRounds k)).1 v
      have h1 : ((onInducedSubgraph (sparseSetProtocol k d)).run G
          (fun u => (decide (u ∈ X), (revColor c u, w u))) (sparseSetRounds k) v).1 = false := by
        rw [BroadcastProtocol.run]
        exact hst.trans (decide_eq_false hv)
      rw [h1]
      simp [hv]
  -- Observation 5.2: `X'` is an independent set in `G`.
  have hX'_ind : G.IsIndepSet (X' : Set V) := by
    intro u hu v hv hne huv
    obtain ⟨huX, hu'⟩ := (hmem_X' u).1 hu
    obtain ⟨hvX, hv'⟩ := (hmem_X' v).1 hv
    exact hphase3.2.1.1 hu' hv' (fun h => hne (congrArg Subtype.val h)) huv
  -- Corollary 5.6: `2 * d * w(X') ≥ w(X) ≥ OPT(G) / d`, hence `2 * d² * w(X') ≥ OPT(G)`.
  have hwt_X' : weightSum w X' = weightSum wX X'sub := by
    let emb : ↥(X : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    have heq : X' = X'sub.map emb := by
      ext v
      simp only [hmem_X', Finset.mem_map, emb, Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨hv, h⟩ => ⟨⟨v, hv⟩, h, rfl⟩, fun ⟨⟨_, hv⟩, h, hEq⟩ => ⟨hEq ▸ hv, hEq ▸ h⟩⟩
    rw [heq, weightSum_map]
    rfl
  have hwt_X : weightSum w X = weightSum wX Finset.univ :=
    weightSum_coe_sort w X
  have hcor : weightSum w X ≤ 2 * (d : ℝ) * weightSum w X' := by
    rw [hwt_X, hwt_X']
    exact hphase3.2.2
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hratio : optMWIS G w ≤ 2 * (d : ℝ) ^ 2 * weightSum w X' := by
    calc
      optMWIS G w ≤ (d : ℝ) * weightSum w X := hX_opt
      _ ≤ (d : ℝ) * (2 * (d : ℝ) * weightSum w X') := mul_le_mul_of_nonneg_left hcor hd_nn
      _ = 2 * (d : ℝ) ^ 2 * weightSum w X' := by ring
  exact ⟨hX'_ind, hratio⟩

end DirectedApprox

end Papers.arxiv_2402_09011
