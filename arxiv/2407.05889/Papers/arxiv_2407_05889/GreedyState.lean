module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Espuny Díaz, Pranshu Gupta,
   Domenico Mergoni Cecchelli, Olaf Parczyk, Amedeo Sgueglia, "Dirac's theorem for graphs of
   bounded bandwidth", arXiv:2407.05889v1, https://arxiv.org/abs/2407.05889v1, DOI:
   https://doi.org/10.37236/13474. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Bandwidth.DistancePowers

/-!
# State Machine and Invariants for the Greedy Multi-Path Algorithm

This module defines the greedy path-extension state machine used to construct $\ell$ vertex-disjoint
paths in graphs satisfying the left-umbrella property, together with its step invariants,
termination bound, and frozen-path lemma:

* `Papers.arxiv_2407_05889.HasLeftUmbrella`: left-umbrella property (`w < i < z` and `K.Adj w z`
  implies `K.Adj w i`), satisfied by every path power `(pathGraph n).graphPower k`.
* `Papers.arxiv_2407_05889.GreedyState`, `Papers.arxiv_2407_05889.greedyStarts`,
  `Papers.arxiv_2407_05889.greedyInit`, `Papers.arxiv_2407_05889.greedyVisited`,
  `Papers.arxiv_2407_05889.greedyKey`, `Papers.arxiv_2407_05889.greedyActive`,
  `Papers.arxiv_2407_05889.greedyPick`, `Papers.arxiv_2407_05889.greedyStep`,
  `Papers.arxiv_2407_05889.greedyStateSeq`, `Papers.arxiv_2407_05889.greedyRun`,
  `Papers.arxiv_2407_05889.greedyEnd`: explicit state-transition formalization of the greedy
  algorithm.
* `Papers.arxiv_2407_05889.greedyStep_cases`, `Papers.arxiv_2407_05889.greedyStateSeq_ne_nil`,
  `Papers.arxiv_2407_05889.greedyStateSeq_head`, `Papers.arxiv_2407_05889.greedyStateSeq_isChain`,
  `Papers.arxiv_2407_05889.greedyStateSeq_prefix`,
  `Papers.arxiv_2407_05889.greedyStateSeq_crashed_mono`,
  `Papers.arxiv_2407_05889.greedyStateSeq_paths_eq_of_crashed`,
  `Papers.arxiv_2407_05889.greedyVisited_mono_of_le`,
  `Papers.arxiv_2407_05889.greedyStateSeq_nodup`,
  `Papers.arxiv_2407_05889.greedyStateSeq_disjoint`,
  `Papers.arxiv_2407_05889.greedyRun_all_crashed`: structural invariants and termination by step
  `n + ℓ`.
* `Papers.arxiv_2407_05889.exists_step_of_not_getLast`,
  `Papers.arxiv_2407_05889.exists_step_first_mem`,
  `Papers.arxiv_2407_05889.path_eq_of_mem_of_getLast`,
  `Papers.arxiv_2407_05889.greedyStep_frozen`,
  `Papers.arxiv_2407_05889.greedyStep_frozen_not_mem`: step-time decomposition and frozen-path
  invariants.

## Main declarations

* `Papers.arxiv_2407_05889.HasLeftUmbrella`,
  `Papers.arxiv_2407_05889.hasLeftUmbrella_graphPower_pathGraph`
* `Papers.arxiv_2407_05889.GreedyState`, `Papers.arxiv_2407_05889.greedyStarts`,
  `Papers.arxiv_2407_05889.greedyInit`, `Papers.arxiv_2407_05889.greedyVisited`,
  `Papers.arxiv_2407_05889.greedyKey`, `Papers.arxiv_2407_05889.greedyActive`,
  `Papers.arxiv_2407_05889.greedyPick`, `Papers.arxiv_2407_05889.greedyStep`,
  `Papers.arxiv_2407_05889.greedyStateSeq`, `Papers.arxiv_2407_05889.greedyRun`,
  `Papers.arxiv_2407_05889.greedyEnd`
* `Papers.arxiv_2407_05889.greedyRun_all_crashed`, `Papers.arxiv_2407_05889.greedyStep_frozen`,
  `Papers.arxiv_2407_05889.greedyStep_frozen_not_mem`

## Source correspondence

Corresponds to Section 2 (Algorithm 1, lines 254--275) and the state-transition invariants
underlying Claim 7 and Claim 8 of `main.tex`.
-/

@[expose] public section

namespace Papers.arxiv_2407_05889

open SimpleGraph

/-! ### Left-Umbrella Property -/

/-- A graph `K` on `Fin n` satisfies the *left-umbrella property* if whenever `w < i < z` and
`K.Adj w z`, we also have `K.Adj w i`. -/
def HasLeftUmbrella {n : ℕ} (K : SimpleGraph (Fin n)) : Prop :=
  ∀ ⦃w i z : Fin n⦄, w < i → i < z → K.Adj w z → K.Adj w i

/-- Definitional expansion of `HasLeftUmbrella`. -/
lemma hasLeftUmbrella_def {n : ℕ} (K : SimpleGraph (Fin n)) :
    HasLeftUmbrella K =
      (∀ ⦃w i z : Fin n⦄, w < i → i < z → K.Adj w z → K.Adj w i) := rfl

/-- Characterization of `HasLeftUmbrella`. -/
@[simp, grind =]
lemma hasLeftUmbrella_iff {n : ℕ} (K : SimpleGraph (Fin n)) :
    HasLeftUmbrella K ↔ ∀ ⦃w i z : Fin n⦄, w < i → i < z → K.Adj w z → K.Adj w i :=
  Iff.rfl

/-- Every distance power of `pathGraph n` satisfies the left-umbrella property. -/
theorem hasLeftUmbrella_graphPower_pathGraph (n k : ℕ) :
    HasLeftUmbrella ((pathGraph n).graphPower k) := by
  intro w i z hwi hiz hwz
  rw [graphPower_pathGraph_adj] at hwz ⊢
  refine ⟨ne_of_lt hwi, ?_⟩
  have h1 : w.val < i.val := hwi
  have h2 : i.val < z.val := hiz
  omega

/-! ### Greedy State, Startpoints, and Step Transition (Algorithm 1) -/

/-- State of the greedy multi-path algorithm on `Fin n` maintaining `ℓ` oriented paths and crash
flags. -/
@[ext]
structure GreedyState (n ℓ : ℕ) where
  /-- Current vertex lists of the `ℓ` oriented paths. -/
  paths : Fin ℓ → List (Fin n)
  /-- Crash indicator for each path. -/
  crashed : Fin ℓ → Bool

/-- Initial vertices for the `ℓ` greedy paths: `0` and the `ℓ - 1` leftmost neighbors of `0`
in `G` (guarded by `0` when out of bounds). -/
noncomputable def greedyStarts {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n)) (ℓ : ℕ) :
    Fin ℓ → Fin n :=
  let _ := Classical.propDecidable
  fun j ↦
    if j.val = 0 then 0
    else ((G.neighborFinset 0).sort (· ≤ ·))[j.val - 1]?.getD 0

/-- Definitional expansion of `greedyStarts`. -/
lemma greedyStarts_def {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (ℓ : ℕ) (j : Fin ℓ) :
    greedyStarts G ℓ j =
      if j.val = 0 then 0
      else ((G.neighborFinset 0).sort (· ≤ ·))[j.val - 1]?.getD 0 := by
  dsimp [greedyStarts]
  congr!

/-- The starting vertex of index `j` with `j.val = 0` is `0`. -/
lemma greedyStarts_of_val_eq_zero {n ℓ : ℕ} [NeZero n] (G : SimpleGraph (Fin n)) {j : Fin ℓ}
    (hj : j.val = 0) : greedyStarts G ℓ j = 0 := by
  classical
  rw [greedyStarts_def]
  simp [hj]

/-- The starting vertex of path `0` is `0`. -/
@[simp]
theorem greedyStarts_zero {n ℓ : ℕ} [NeZero n] [NeZero ℓ] (G : SimpleGraph (Fin n)) :
    greedyStarts G ℓ 0 = 0 :=
  greedyStarts_of_val_eq_zero G rfl

/-- For `1 ≤ j.val` and `(G.neighborSet 0).ncard ≥ ℓ`, `greedyStarts G ℓ j` equals the
`(j.val - 1)`-th sorted neighbor of `0`. -/
lemma greedyStarts_eq_getElem {n ℓ : ℕ} [NeZero n] (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hdeg : ℓ ≤ (G.neighborSet 0).ncard) {j : Fin ℓ} (hj : 1 ≤ j.val) :
    have hlt : j.val - 1 < ((G.neighborFinset 0).sort (· ≤ ·)).length := by
      rw [Finset.length_sort, ← Set.ncard_coe_finset, coe_neighborFinset]
      omega
    greedyStarts G ℓ j = ((G.neighborFinset 0).sort (· ≤ ·))[j.val - 1]'hlt := by
  intro hlt
  rw [greedyStarts_def, ite_eq_right_iff.mpr (fun h ↦ by omega), List.getElem?_eq_getElem hlt,
    Option.getD_some]

/-- For `1 ≤ j.val` and `(G.neighborSet 0).ncard ≥ ℓ`, `greedyStarts G ℓ j` is adjacent to `0`. -/
theorem greedyStarts_adj_zero {n ℓ : ℕ} [NeZero n] (G : SimpleGraph (Fin n))
    (hdeg : ℓ ≤ (G.neighborSet 0).ncard) {j : Fin ℓ} (hj : 1 ≤ j.val) :
    G.Adj 0 (greedyStarts G ℓ j) := by
  classical
  rw [greedyStarts_eq_getElem G hdeg hj]
  have hlt : j.val - 1 < ((G.neighborFinset 0).sort (· ≤ ·)).length := by
    rw [Finset.length_sort, ← Set.ncard_coe_finset, coe_neighborFinset]
    omega
  have hmem : ((G.neighborFinset 0).sort (· ≤ ·))[j.val - 1]'hlt ∈
      (G.neighborFinset 0).sort (· ≤ ·) := List.getElem_mem hlt
  rwa [Finset.mem_sort, mem_neighborFinset] at hmem

/-- When `(G.neighborSet 0).ncard ≥ ℓ`, the `ℓ` starting vertices `greedyStarts G ℓ` are
pairwise distinct. -/
theorem greedyStarts_injective {n ℓ : ℕ} [NeZero n] (G : SimpleGraph (Fin n))
    (hdeg : ℓ ≤ (G.neighborSet 0).ncard) :
    Function.Injective (greedyStarts G ℓ) := by
  classical
  intro j₁ j₂ heq
  rcases Nat.eq_zero_or_pos j₁.val with h1 | h1 <;>
    rcases Nat.eq_zero_or_pos j₂.val with h2 | h2
  · exact Fin.ext (h1.trans h2.symm)
  · rw [greedyStarts_of_val_eq_zero G h1] at heq
    exact False.elim (G.ne_of_adj (greedyStarts_adj_zero G hdeg h2) heq)
  · rw [greedyStarts_of_val_eq_zero G h2] at heq
    exact False.elim (G.ne_of_adj (greedyStarts_adj_zero G hdeg h1) heq.symm)
  · rw [greedyStarts_eq_getElem G hdeg h1, greedyStarts_eq_getElem G hdeg h2] at heq
    have hidx := ((G.neighborFinset 0).sort_nodup (· ≤ ·)).getElem_inj_iff.mp heq
    exact Fin.ext (by omega)

/-- Every starting vertex `greedyStarts G ℓ j` lies strictly to the left of `n - 1` whenever
`2 ≤ n` and `(G.neighborSet 0).ncard ≥ ℓ`. -/
theorem greedyStarts_val_lt_sub_one {n ℓ : ℕ} [NeZero n] (G : SimpleGraph (Fin n))
    (hn : 2 ≤ n) (hdeg : ℓ ≤ (G.neighborSet 0).ncard) (j : Fin ℓ) :
    (greedyStarts G ℓ j).val < n - 1 := by
  classical
  rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
  · rw [greedyStarts_of_val_eq_zero G hj0]
    simp only [Fin.val_zero]
    omega
  · rw [greedyStarts_eq_getElem G hdeg hjpos]
    have hlen : j.val < ((G.neighborFinset 0).sort (· ≤ ·)).length := by
      rw [Finset.length_sort, ← Set.ncard_coe_finset, coe_neighborFinset]
      exact lt_of_lt_of_le j.isLt hdeg
    have hlt : ((G.neighborFinset 0).sort (· ≤ ·))[j.val - 1] <
        ((G.neighborFinset 0).sort (· ≤ ·))[j.val]'hlen :=
      ((G.neighborFinset 0).sortedLT_sort).getElem_lt_getElem_of_lt (by omega)
    have hle : (((G.neighborFinset 0).sort (· ≤ ·))[j.val]'hlen).val ≤ n - 1 :=
      Nat.le_sub_one_of_lt (Fin.isLt _)
    exact lt_of_lt_of_le hlt hle

/-- Initial state of the greedy algorithm starting singleton paths at `starts j`. -/
def greedyInit {n ℓ : ℕ} (starts : Fin ℓ → Fin n) : GreedyState n ℓ where
  paths := fun j ↦ [starts j]
  crashed := fun _ ↦ false

/-- Definitional expansion of `greedyInit`. -/
lemma greedyInit_def {n ℓ : ℕ} (starts : Fin ℓ → Fin n) :
    greedyInit starts = ⟨fun j ↦ [starts j], fun _ ↦ false⟩ := rfl

/-- In `greedyInit starts`, path `j` is the singleton `[starts j]`. -/
@[simp]
lemma greedyInit_paths {n ℓ : ℕ} (starts : Fin ℓ → Fin n) (j : Fin ℓ) :
    (greedyInit starts).paths j = [starts j] := rfl

/-- In `greedyInit starts`, no path has crashed. -/
@[simp]
lemma greedyInit_crashed {n ℓ : ℕ} (starts : Fin ℓ → Fin n) (j : Fin ℓ) :
    (greedyInit starts).crashed j = false := rfl

/-- Set of all vertices visited across the `ℓ` paths in state `s`. -/
def greedyVisited {n ℓ : ℕ} (s : GreedyState n ℓ) : Finset (Fin n) :=
  Finset.univ.biUnion fun j ↦ (s.paths j).toFinset

/-- Definitional expansion of `greedyVisited`. -/
lemma greedyVisited_def {n ℓ : ℕ} (s : GreedyState n ℓ) :
    greedyVisited s = Finset.univ.biUnion fun j ↦ (s.paths j).toFinset := rfl

/-- A vertex `x` belongs to `greedyVisited s` if and only if it belongs to some path of `s`. -/
@[simp, grind =]
lemma mem_greedyVisited_iff {n ℓ : ℕ} (s : GreedyState n ℓ) (x : Fin n) :
    x ∈ greedyVisited s ↔ ∃ j : Fin ℓ, x ∈ s.paths j := by
  simp [greedyVisited]

/-- Lexicographic priority key `(endpoint, index)` used by `greedyStep` (empty paths map to
`n`). -/
def greedyKey {n ℓ : ℕ} (s : GreedyState n ℓ) (j : Fin ℓ) : ℕ ×ₗ Fin ℓ :=
  toLex (((s.paths j).getLast?.map Fin.val).getD n, j)

/-- Definitional expansion of `greedyKey`. -/
lemma greedyKey_def {n ℓ : ℕ} (s : GreedyState n ℓ) (j : Fin ℓ) :
    greedyKey s j = toLex (((s.paths j).getLast?.map Fin.val).getD n, j) := rfl

/-- Set of uncrashed path indices in state `s`. -/
def greedyActive {n ℓ : ℕ} (s : GreedyState n ℓ) : Finset (Fin ℓ) :=
  Finset.univ.filter fun j ↦ !s.crashed j

/-- Definitional expansion of `greedyActive`. -/
lemma greedyActive_def {n ℓ : ℕ} (s : GreedyState n ℓ) :
    greedyActive s = Finset.univ.filter fun j ↦ !s.crashed j := rfl

/-- A path index `j` belongs to `greedyActive s` if and only if `s.crashed j = false`. -/
@[simp, grind =]
lemma mem_greedyActive_iff {n ℓ : ℕ} (s : GreedyState n ℓ) (j : Fin ℓ) :
    j ∈ greedyActive s ↔ s.crashed j = false := by
  simp [greedyActive]

/-- Index of the active path minimizing `greedyKey` in state `s`. -/
def greedyPick {n ℓ : ℕ} (s : GreedyState n ℓ) (hact : (greedyActive s).Nonempty) : Fin ℓ :=
  (ofLex ((greedyActive s).image (greedyKey s)).min' (hact.image _)).2

/-- Definitional expansion of `greedyPick`. -/
lemma greedyPick_def {n ℓ : ℕ} (s : GreedyState n ℓ) (hact : (greedyActive s).Nonempty) :
    greedyPick s hact =
      (ofLex ((greedyActive s).image (greedyKey s)).min' (hact.image _)).2 := rfl

/-- Specification of `greedyPick`: the chosen path is uncrashed and minimizes
`greedyKey s` among all uncrashed paths. -/
theorem greedyPick_spec {n ℓ : ℕ} (s : GreedyState n ℓ) (hact : (greedyActive s).Nonempty) :
    s.crashed (greedyPick s hact) = false ∧
      ∀ j : Fin ℓ, s.crashed j = false → greedyKey s (greedyPick s hact) ≤ greedyKey s j := by
  have hmem : ((greedyActive s).image (greedyKey s)).min' (hact.image _) ∈
      (greedyActive s).image (greedyKey s) := Finset.min'_mem _ _
  rcases Finset.mem_image.mp hmem with ⟨q, hq, hq_eq⟩
  have hpick_eq : greedyPick s hact = q := congrArg (fun x ↦ (ofLex x).2) hq_eq.symm
  rw [hpick_eq]
  refine ⟨by simpa [greedyActive] using hq, fun j hj ↦ ?_⟩
  rw [hq_eq]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (by simp [greedyActive, hj]))

/-- The path selected by `greedyPick` has not crashed. -/
@[simp]
theorem greedyPick_crashed {n ℓ : ℕ} (s : GreedyState n ℓ) (hact : (greedyActive s).Nonempty) :
    s.crashed (greedyPick s hact) = false :=
  (greedyPick_spec s hact).1

/-- `greedyPick s hact` minimizes `greedyKey s` over every uncrashed path `j`. -/
theorem greedyPick_key_le {n ℓ : ℕ} (s : GreedyState n ℓ) (hact : (greedyActive s).Nonempty)
    {j : Fin ℓ} (hj : s.crashed j = false) :
    greedyKey s (greedyPick s hact) ≤ greedyKey s j :=
  (greedyPick_spec s hact).2 j hj

/-- One step of the greedy algorithm: among uncrashed paths, pick the one with the leftmost
endpoint (breaking ties by path index), and either mark it crashed if all neighbors of its endpoint
are already visited, or append the leftmost unvisited neighbor. -/
noncomputable def greedyStep {n ℓ : ℕ} (G : SimpleGraph (Fin n)) (s : GreedyState n ℓ) :
    GreedyState n ℓ :=
  let _ := Classical.propDecidable
  if hact : (greedyActive s).Nonempty then
    let j₀ := greedyPick s hact
    match (s.paths j₀).getLast? with
    | none => { paths := s.paths, crashed := Function.update s.crashed j₀ true }
    | some v =>
      let cands := G.neighborFinset v \ greedyVisited s
      if hcands : cands.Nonempty then
        { paths := Function.update s.paths j₀ (s.paths j₀ ++ [cands.min' hcands]),
          crashed := s.crashed }
      else
        { paths := s.paths, crashed := Function.update s.crashed j₀ true }
  else s

/-- Definitional expansion of `greedyStep`. -/
lemma greedyStep_def {n ℓ : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (s : GreedyState n ℓ) :
    greedyStep G s =
      if hact : (greedyActive s).Nonempty then
        let j₀ := greedyPick s hact
        match (s.paths j₀).getLast? with
        | none => { paths := s.paths, crashed := Function.update s.crashed j₀ true }
        | some v =>
          let cands := G.neighborFinset v \ greedyVisited s
          if hcands : cands.Nonempty then
            { paths := Function.update s.paths j₀ (s.paths j₀ ++ [cands.min' hcands]),
              crashed := s.crashed }
          else
            { paths := s.paths, crashed := Function.update s.crashed j₀ true }
      else s := by
  dsimp [greedyStep]
  congr!

/-- State of the greedy algorithm after `t` iterations of `greedyStep G` from
`greedyInit starts`. -/
noncomputable def greedyStateSeq {n ℓ : ℕ} (G : SimpleGraph (Fin n)) (starts : Fin ℓ → Fin n)
    (t : ℕ) : GreedyState n ℓ :=
  (greedyStep G)^[t] (greedyInit starts)

/-- Definitional expansion of `greedyStateSeq`. -/
lemma greedyStateSeq_def {n ℓ : ℕ} (G : SimpleGraph (Fin n)) (starts : Fin ℓ → Fin n) (t : ℕ) :
    greedyStateSeq G starts t = (greedyStep G)^[t] (greedyInit starts) := rfl

/-- At step `0`, `greedyStateSeq` equals `greedyInit starts`. -/
@[simp]
theorem greedyStateSeq_zero {n ℓ : ℕ} (G : SimpleGraph (Fin n)) (starts : Fin ℓ → Fin n) :
    greedyStateSeq G starts 0 = greedyInit starts := rfl

/-- Step-successor recurrence for `greedyStateSeq`. -/
@[simp]
theorem greedyStateSeq_succ {n ℓ : ℕ} (G : SimpleGraph (Fin n)) (starts : Fin ℓ → Fin n)
    (t : ℕ) :
    greedyStateSeq G starts (t + 1) = greedyStep G (greedyStateSeq G starts t) :=
  Function.iterate_succ_apply' (greedyStep G) t (greedyInit starts)

/-- Terminal state of the greedy algorithm after `n + ℓ` steps. -/
noncomputable def greedyRun {n ℓ : ℕ} (G : SimpleGraph (Fin n)) (starts : Fin ℓ → Fin n) :
    GreedyState n ℓ :=
  greedyStateSeq G starts (n + ℓ)

/-- Definitional expansion of `greedyRun`. -/
lemma greedyRun_def {n ℓ : ℕ} (G : SimpleGraph (Fin n)) (starts : Fin ℓ → Fin n) :
    greedyRun G starts = greedyStateSeq G starts (n + ℓ) := rfl

/-! ### Step Invariants and Termination -/

/-- Case split on `greedyStep G s` whenever all paths of `s` are nonempty: either all paths have
already crashed (`greedyStep G s = s`), or the active path `j₀ = greedyPick s hact` with minimal
endpoint `v` either appends its leftmost unvisited neighbor or crashes. -/
theorem greedyStep_cases {n ℓ : ℕ} (G : SimpleGraph (Fin n)) (s : GreedyState n ℓ)
    (hne : ∀ j, s.paths j ≠ []) :
    ((∀ j, s.crashed j = true) ∧ greedyStep G s = s) ∨
    ∃ (hact : (greedyActive s).Nonempty),
      let j₀ := greedyPick s hact
      let v := (s.paths j₀).getLast (hne j₀)
      s.crashed j₀ = false ∧
      (∀ q : Fin ℓ, s.crashed q = false → v ≤ (s.paths q).getLast (hne q)) ∧
      ((∃ v' ∈ G.neighborSet v,
          v' ∉ greedyVisited s ∧
          (∀ w ∈ G.neighborSet v, w ∉ greedyVisited s → v' ≤ w) ∧
          greedyStep G s =
            { paths := Function.update s.paths j₀ (s.paths j₀ ++ [v']),
              crashed := s.crashed }) ∨
       ((∀ w ∈ G.neighborSet v, w ∈ greedyVisited s) ∧
          greedyStep G s =
            { paths := s.paths, crashed := Function.update s.crashed j₀ true })) := by
  classical
  rw [greedyStep_def]
  by_cases hact : (greedyActive s).Nonempty
  · right
    refine ⟨hact, ?_⟩
    set j₀ := greedyPick s hact
    set v := (s.paths j₀).getLast (hne j₀)
    obtain ⟨hcr, hkey⟩ := greedyPick_spec s hact
    have hgl : (s.paths j₀).getLast? = some v := List.getLast?_eq_some_getLast (hne j₀)
    refine ⟨hcr, fun q hq ↦ ?_, ?_⟩
    · have hle := hkey q hq
      rw [greedyKey, greedyKey, Prod.Lex.toLex_le_toLex, hgl,
        List.getLast?_eq_some_getLast (hne q)] at hle
      simp only [Option.map_some, Option.getD_some] at hle
      rcases hle with hlt | ⟨heq, _⟩
      · exact le_of_lt hlt
      · exact Fin.le_iff_val_le_val.mpr (le_of_eq heq)
    · rw [dite_eq_left_of_eq_true (eq_true hact)]
      dsimp only
      rw [hgl]
      dsimp only
      by_cases hcands : (G.neighborFinset v \ greedyVisited s).Nonempty
      · left
        let v' := (G.neighborFinset v \ greedyVisited s).min' hcands
        have hv' : v' ∈ G.neighborFinset v \ greedyVisited s := Finset.min'_mem _ hcands
        rw [Finset.mem_sdiff, mem_neighborFinset] at hv'
        refine ⟨v', hv'.1, hv'.2, fun w hw hwn ↦ ?_, ?_⟩
        · exact Finset.min'_le _ _
            (Finset.mem_sdiff.mpr ⟨(mem_neighborFinset _ _ _).mpr hw, hwn⟩)
        · rw [dite_eq_left_of_eq_true (eq_true hcands)]
      · right
        refine ⟨fun w hw ↦ ?_, ?_⟩
        · by_contra hwn
          exact hcands ⟨w, Finset.mem_sdiff.mpr ⟨(mem_neighborFinset _ _ _).mpr hw, hwn⟩⟩
        · rw [dite_eq_right_of_eq_false (eq_false hcands)]
  · left
    refine ⟨fun j ↦ ?_, ?_⟩
    · by_contra hnt
      exact hact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Bool.eq_false_iff.mpr hnt]⟩⟩
    · rw [dite_eq_right_of_eq_false (eq_false hact)]

/-- Every path in `greedyStateSeq G starts t` is nonempty. -/
theorem greedyStateSeq_ne_nil {n ℓ : ℕ} (G : SimpleGraph (Fin n)) (starts : Fin ℓ → Fin n)
    (t : ℕ) (j : Fin ℓ) : (greedyStateSeq G starts t).paths j ≠ [] := by
  induction t generalizing j with
  | zero => simp
  | succ t ih =>
    rw [greedyStateSeq_succ]
    rcases greedyStep_cases G (greedyStateSeq G starts t) ih with ⟨_, hstep⟩ |
      ⟨hact, _, _, ⟨v', _, _, _, hstep⟩ | ⟨_, hstep⟩⟩
    · rw [hstep]; exact ih j
    · rw [hstep]
      dsimp only
      by_cases hj : j = greedyPick _ hact
      · subst hj; simp
      · rw [Function.update_of_ne hj]; exact ih j
    · rw [hstep]; exact ih j

/-- Endpoint of path `j` at step `t` of `greedyStateSeq G starts`. -/
noncomputable def greedyEnd {n ℓ : ℕ} (G : SimpleGraph (Fin n)) (starts : Fin ℓ → Fin n)
    (t : ℕ) (j : Fin ℓ) : Fin n :=
  ((greedyStateSeq G starts t).paths j).getLast (greedyStateSeq_ne_nil G starts t j)

/-- Definitional expansion of `greedyEnd`. -/
lemma greedyEnd_def {n ℓ : ℕ} (G : SimpleGraph (Fin n)) (starts : Fin ℓ → Fin n)
    (t : ℕ) (j : Fin ℓ) :
    greedyEnd G starts t j =
      ((greedyStateSeq G starts t).paths j).getLast (greedyStateSeq_ne_nil G starts t j) := rfl

/-- Characterization of `greedyEnd G starts t j = v` via `List.getLast?`. -/
lemma greedyEnd_eq_iff {n ℓ : ℕ} (G : SimpleGraph (Fin n)) (starts : Fin ℓ → Fin n)
    (t : ℕ) (j : Fin ℓ) (v : Fin n) :
    greedyEnd G starts t j = v ↔ ((greedyStateSeq G starts t).paths j).getLast? = some v := by
  rw [greedyEnd, List.getLast?_eq_some_getLast (greedyStateSeq_ne_nil G starts t j),
    Option.some_inj]

/-- The endpoint `greedyEnd G starts t j` belongs to path `j` at step `t`. -/
lemma greedyEnd_mem {n ℓ : ℕ} (G : SimpleGraph (Fin n)) (starts : Fin ℓ → Fin n)
    (t : ℕ) (j : Fin ℓ) : greedyEnd G starts t j ∈ (greedyStateSeq G starts t).paths j :=
  List.getLast_mem _

/-- At step `0`, the endpoint of path `j` is `starts j`. -/
@[simp]
lemma greedyEnd_zero {n ℓ : ℕ} (G : SimpleGraph (Fin n)) (starts : Fin ℓ → Fin n) (j : Fin ℓ) :
    greedyEnd G starts 0 j = starts j := by
  rw [greedyEnd_eq_iff]; simp

/-- If path `j` has identical vertex lists at steps `t₁` and `t₂`, then its endpoints agree. -/
lemma greedyEnd_congr_paths {n ℓ : ℕ} {G : SimpleGraph (Fin n)} {starts : Fin ℓ → Fin n}
    {t₁ t₂ : ℕ} {j : Fin ℓ}
    (hp : (greedyStateSeq G starts t₁).paths j = (greedyStateSeq G starts t₂).paths j) :
    greedyEnd G starts t₁ j = greedyEnd G starts t₂ j := by
  rw [greedyEnd_eq_iff, hp, ← greedyEnd_eq_iff]

/-- Every path in `greedyStateSeq G starts t` starts at `starts j`. -/
theorem greedyStateSeq_head {n ℓ : ℕ} (G : SimpleGraph (Fin n)) (starts : Fin ℓ → Fin n)
    (t : ℕ) (j : Fin ℓ) : ((greedyStateSeq G starts t).paths j).head? = some (starts j) := by
  induction t generalizing j with
  | zero => simp
  | succ t ih =>
    rw [greedyStateSeq_succ]
    rcases greedyStep_cases G (greedyStateSeq G starts t) (greedyStateSeq_ne_nil G starts t) with
      ⟨_, hstep⟩ | ⟨hact, _, _, ⟨_, _, _, _, hstep⟩ | ⟨_, hstep⟩⟩
    · rw [hstep]; exact ih j
    · rw [hstep]
      dsimp only
      by_cases hj : j = greedyPick _ hact
      · subst hj
        rw [Function.update_self,
          List.head?_append_of_ne_nil _ (greedyStateSeq_ne_nil G starts t _)]
        exact ih _
      · rw [Function.update_of_ne hj]; exact ih j
    · rw [hstep]; exact ih j

/-- Every path in `greedyStateSeq G starts t` is an adjacency chain in `G`. -/
theorem greedyStateSeq_isChain {n ℓ : ℕ} (G : SimpleGraph (Fin n)) (starts : Fin ℓ → Fin n)
    (t : ℕ) (j : Fin ℓ) : ((greedyStateSeq G starts t).paths j).IsChain G.Adj := by
  induction t generalizing j with
  | zero => simp
  | succ t ih =>
    rw [greedyStateSeq_succ]
    rcases greedyStep_cases G (greedyStateSeq G starts t) (greedyStateSeq_ne_nil G starts t) with
      ⟨_, hstep⟩ | ⟨hact, _, _, ⟨_, hv', _, _, hstep⟩ | ⟨_, hstep⟩⟩
    · rw [hstep]; exact ih j
    · rw [hstep]
      dsimp only
      by_cases hj : j = greedyPick _ hact
      · subst hj
        rw [Function.update_self, List.isChain_append]
        refine ⟨ih _, List.isChain_singleton _, fun x hx y hy ↦ ?_⟩
        rw [List.getLast?_eq_some_getLast (greedyStateSeq_ne_nil G starts t _),
          Option.mem_some_iff] at hx
        rw [List.head?_cons, Option.mem_some_iff] at hy
        subst hx; subst hy
        exact hv'
      · rw [Function.update_of_ne hj]; exact ih j
    · rw [hstep]; exact ih j

private lemma greedyStep_prefix {n ℓ : ℕ} (G : SimpleGraph (Fin n)) (s : GreedyState n ℓ)
    (hne : ∀ j, s.paths j ≠ []) (j : Fin ℓ) : s.paths j <+: (greedyStep G s).paths j := by
  rcases greedyStep_cases G s hne with ⟨_, hstep⟩ |
    ⟨hact, _, _, ⟨_, _, _, _, hstep⟩ | ⟨_, hstep⟩⟩
  · rw [hstep]
  · rw [hstep]
    dsimp only
    by_cases hj : j = greedyPick _ hact
    · subst hj; rw [Function.update_self]; exact List.prefix_append _ _
    · rw [Function.update_of_ne hj]
  · rw [hstep]

/-- Along `greedyStateSeq`, each path grows monotonically by prefix extension. -/
theorem greedyStateSeq_prefix {n ℓ : ℕ} (G : SimpleGraph (Fin n)) (starts : Fin ℓ → Fin n)
    {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) (j : Fin ℓ) :
    (greedyStateSeq G starts t₁).paths j <+: (greedyStateSeq G starts t₂).paths j := by
  induction t₂ with
  | zero =>
    obtain rfl : t₁ = 0 := Nat.eq_zero_of_le_zero hle
    exact List.prefix_rfl
  | succ t₂ ih =>
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · exact List.prefix_rfl
    · rw [greedyStateSeq_succ]
      exact (ih (Nat.lt_succ_iff.mp hlt)).trans
        (greedyStep_prefix G _ (greedyStateSeq_ne_nil G starts t₂) j)

/-- Crash flags along `greedyStateSeq` are monotone in time. -/
theorem greedyStateSeq_crashed_mono {n ℓ : ℕ} (G : SimpleGraph (Fin n)) (starts : Fin ℓ → Fin n)
    {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) {j : Fin ℓ}
    (hc : (greedyStateSeq G starts t₁).crashed j = true) :
    (greedyStateSeq G starts t₂).crashed j = true := by
  induction t₂ with
  | zero =>
    obtain rfl : t₁ = 0 := Nat.eq_zero_of_le_zero hle
    exact hc
  | succ t₂ ih =>
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · exact hc
    · have ih' := ih (Nat.lt_succ_iff.mp hlt)
      rw [greedyStateSeq_succ]
      rcases greedyStep_cases G (greedyStateSeq G starts t₂)
          (greedyStateSeq_ne_nil G starts t₂) with
        ⟨_, hstep⟩ | ⟨hact, _, _, ⟨_, _, _, _, hstep⟩ | ⟨_, hstep⟩⟩
      · rw [hstep]; exact ih'
      · rw [hstep]; exact ih'
      · rw [hstep]
        dsimp only
        by_cases hj : j = greedyPick _ hact
        · subst hj; simp
        · rw [Function.update_of_ne hj]; exact ih'

/-- Once path `j` has crashed at step `t₁`, its path list remains constant for all `t₂ ≥ t₁`. -/
lemma greedyStateSeq_paths_eq_of_crashed {n ℓ : ℕ} (G : SimpleGraph (Fin n))
    (starts : Fin ℓ → Fin n) {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) {j : Fin ℓ}
    (hc : (greedyStateSeq G starts t₁).crashed j = true) :
    (greedyStateSeq G starts t₂).paths j = (greedyStateSeq G starts t₁).paths j := by
  induction t₂ with
  | zero =>
    obtain rfl : t₁ = 0 := Nat.eq_zero_of_le_zero hle
    rfl
  | succ t₂ ih =>
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · rfl
    · have hle' := Nat.lt_succ_iff.mp hlt
      have ih' := ih hle'
      have hc2 := greedyStateSeq_crashed_mono G starts hle' hc
      rw [greedyStateSeq_succ]
      rcases greedyStep_cases G (greedyStateSeq G starts t₂)
          (greedyStateSeq_ne_nil G starts t₂) with
        ⟨_, hstep⟩ | ⟨hact, hcr_p, _, ⟨_, _, _, _, hstep⟩ | ⟨_, hstep⟩⟩
      · rw [hstep]; exact ih'
      · have hj : j ≠ greedyPick _ hact := fun h ↦ by
          rw [h] at hc2; rw [hc2] at hcr_p; cases hcr_p
        rw [hstep]
        dsimp only
        rw [Function.update_of_ne hj]
        exact ih'
      · rw [hstep]; exact ih'

/-- Visited vertex sets along `greedyStateSeq` are monotone in time. -/
theorem greedyVisited_mono_of_le {n ℓ : ℕ} (G : SimpleGraph (Fin n)) (starts : Fin ℓ → Fin n)
    {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) :
    greedyVisited (greedyStateSeq G starts t₁) ⊆ greedyVisited (greedyStateSeq G starts t₂) := by
  intro x hx
  rw [mem_greedyVisited_iff] at hx ⊢
  rcases hx with ⟨j, hj⟩
  exact ⟨j, (greedyStateSeq_prefix G starts hle j).subset hj⟩

private theorem greedyStateSeq_nodup_and_disjoint {n ℓ : ℕ} (G : SimpleGraph (Fin n))
    {starts : Fin ℓ → Fin n} (hinj : Function.Injective starts) (t : ℕ) :
    (∀ j, ((greedyStateSeq G starts t).paths j).Nodup) ∧
      (∀ j₁ j₂, j₁ ≠ j₂ →
        List.Disjoint ((greedyStateSeq G starts t).paths j₁)
          ((greedyStateSeq G starts t).paths j₂)) := by
  induction t with
  | zero =>
    refine ⟨fun j ↦ by simp, fun j₁ j₂ hjne x hx₁ hx₂ ↦ ?_⟩
    simp only [greedyStateSeq_zero, greedyInit_paths, List.mem_singleton] at hx₁ hx₂
    exact hjne (hinj (hx₁.symm.trans hx₂))
  | succ t ih =>
    rw [greedyStateSeq_succ]
    set s := greedyStateSeq G starts t
    rcases greedyStep_cases G s (greedyStateSeq_ne_nil G starts t) with
      ⟨_, hstep⟩ | ⟨hact, _, _, ⟨v', _, hv'_nmem, _, hstep⟩ | ⟨_, hstep⟩⟩
    · rw [hstep]; exact ih
    · rw [hstep]
      dsimp only
      set j₀ := greedyPick s hact
      have hv'_not_path : ∀ q, v' ∉ s.paths q := fun q hmem ↦
        hv'_nmem ((mem_greedyVisited_iff s v').mpr ⟨q, hmem⟩)
      refine ⟨fun j ↦ ?_, fun j₁ j₂ hjne x hx₁ hx₂ ↦ ?_⟩
      · by_cases hj : j = j₀
        · subst hj; rw [Function.update_self]
          exact (ih.1 j₀).append (List.nodup_singleton v') (by simp [hv'_not_path j₀])
        · rw [Function.update_of_ne hj]; exact ih.1 j
      · by_cases h1 : j₁ = j₀
        · subst h1
          rw [Function.update_self] at hx₁
          rw [Function.update_of_ne hjne.symm] at hx₂
          rw [List.mem_append, List.mem_singleton] at hx₁
          rcases hx₁ with hx₁ | rfl
          · exact ih.2 j₀ j₂ hjne hx₁ hx₂
          · exact hv'_not_path j₂ hx₂
        · by_cases h2 : j₂ = j₀
          · subst h2
            rw [Function.update_of_ne h1] at hx₁
            rw [Function.update_self] at hx₂
            rw [List.mem_append, List.mem_singleton] at hx₂
            rcases hx₂ with hx₂ | rfl
            · exact ih.2 j₁ j₀ hjne hx₁ hx₂
            · exact hv'_not_path j₁ hx₁
          · rw [Function.update_of_ne h1] at hx₁
            rw [Function.update_of_ne h2] at hx₂
            exact ih.2 j₁ j₂ hjne hx₁ hx₂
    · rw [hstep]; exact ih

/-- Whenever `starts` is injective, every path in `greedyStateSeq G starts t` has no duplicates. -/
theorem greedyStateSeq_nodup {n ℓ : ℕ} (G : SimpleGraph (Fin n)) {starts : Fin ℓ → Fin n}
    (hinj : Function.Injective starts) (t : ℕ) (j : Fin ℓ) :
    ((greedyStateSeq G starts t).paths j).Nodup :=
  (greedyStateSeq_nodup_and_disjoint G hinj t).1 j

/-- Whenever `starts` is injective, distinct paths in `greedyStateSeq G starts t` are vertex
disjoint. -/
theorem greedyStateSeq_disjoint {n ℓ : ℕ} (G : SimpleGraph (Fin n)) {starts : Fin ℓ → Fin n}
    (hinj : Function.Injective starts) (t : ℕ) {j₁ j₂ : Fin ℓ} (hne : j₁ ≠ j₂) :
    List.Disjoint ((greedyStateSeq G starts t).paths j₁) ((greedyStateSeq G starts t).paths j₂) :=
  (greedyStateSeq_nodup_and_disjoint G hinj t).2 j₁ j₂ hne

private def greedyMeasure {n ℓ : ℕ} (s : GreedyState n ℓ) : ℕ :=
  (n - (greedyVisited s).card) + (greedyActive s).card

private lemma greedyMeasure_step_lt {n ℓ : ℕ} (G : SimpleGraph (Fin n)) {s : GreedyState n ℓ}
    (hne : ∀ j, s.paths j ≠ []) (hact : (greedyActive s).Nonempty) :
    greedyMeasure (greedyStep G s) + 1 ≤ greedyMeasure s := by
  classical
  have hle_n : (greedyVisited s).card ≤ n := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (greedyVisited s)
  rcases greedyStep_cases G s hne with ⟨hall, _⟩ |
    ⟨hact', hcr, _, ⟨v', _, hv'_nmem, _, hstep⟩ | ⟨_, hstep⟩⟩
  · exfalso; obtain ⟨j, hj⟩ := hact; simp [greedyActive, hall j] at hj
  · rw [hstep]
    set j₀ := greedyPick s hact'
    have hvis : greedyVisited
        (GreedyState.mk (Function.update s.paths j₀ (s.paths j₀ ++ [v'])) s.crashed) =
        insert v' (greedyVisited s) := by
      ext x
      rw [Finset.mem_insert, mem_greedyVisited_iff, mem_greedyVisited_iff]
      dsimp only
      constructor
      · rintro ⟨q, hq⟩
        by_cases hqj : q = j₀
        · subst hqj
          rw [Function.update_self, List.mem_append, List.mem_singleton] at hq
          exact hq.elim (fun h ↦ .inr ⟨j₀, h⟩) .inl
        · rw [Function.update_of_ne hqj] at hq; exact .inr ⟨q, hq⟩
      · rintro (rfl | ⟨q, hq⟩)
        · exact ⟨j₀, by rw [Function.update_self]; simp⟩
        · by_cases hqj : q = j₀
          · subst hqj; exact ⟨j₀, by rw [Function.update_self]; simp [hq]⟩
          · exact ⟨q, by rw [Function.update_of_ne hqj]; exact hq⟩
    have hins_le : (insert v' (greedyVisited s)).card ≤ n := by
      simpa [Fintype.card_fin] using Finset.card_le_univ (insert v' (greedyVisited s))
    have hcard_ins : (insert v' (greedyVisited s)).card = (greedyVisited s).card + 1 :=
      Finset.card_insert_of_notMem hv'_nmem
    dsimp [greedyMeasure]
    rw [hvis, hcard_ins]
    have hact_eq : greedyActive
        (GreedyState.mk (Function.update s.paths j₀ (s.paths j₀ ++ [v'])) s.crashed) =
        greedyActive s := rfl
    rw [hact_eq]
    omega
  · rw [hstep]
    set j₀ := greedyPick s hact'
    have hmem_act : j₀ ∈ greedyActive s :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hcr]⟩
    have hact_eq : greedyActive (GreedyState.mk s.paths (Function.update s.crashed j₀ true)) =
        (greedyActive s).erase j₀ := by
      ext q
      by_cases hqj : q = j₀
      · subst hqj; simp [greedyActive]
      · simp [greedyActive, hqj]
    have hcard : ((greedyActive s).erase j₀).card + 1 = (greedyActive s).card :=
      Finset.card_erase_add_one hmem_act
    dsimp [greedyMeasure]
    have hvis_eq : greedyVisited (GreedyState.mk s.paths (Function.update s.crashed j₀ true)) =
        greedyVisited s := rfl
    rw [hvis_eq, hact_eq]
    omega

/-- After `n + ℓ` steps, every path in `greedyRun G starts` has crashed. -/
theorem greedyRun_all_crashed {n ℓ : ℕ} (G : SimpleGraph (Fin n)) (starts : Fin ℓ → Fin n)
    (j : Fin ℓ) : (greedyRun G starts).crashed j = true := by
  by_contra hnot
  have hc_false : (greedyRun G starts).crashed j = false := Bool.eq_false_iff.mpr hnot
  have hact_t : ∀ t ≤ n + ℓ, (greedyActive (greedyStateSeq G starts t)).Nonempty := fun t ht ↦ by
    refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have hc_t : (greedyStateSeq G starts t).crashed j = false := by
      by_contra htrue
      have hrun_true := greedyStateSeq_crashed_mono G starts ht
        (Bool.eq_true_of_not_eq_false htrue)
      rw [← greedyRun_def] at hrun_true
      simp [hc_false] at hrun_true
    simp [hc_t]
  have hdrop : ∀ t ≤ n + ℓ, greedyMeasure (greedyStateSeq G starts t) + t ≤ n + ℓ := by
    intro t ht
    induction t with
    | zero =>
      have hcard_le : (greedyActive (greedyInit starts)).card ≤ ℓ := by
        rw [greedyActive_def]
        exact (Finset.card_filter_le _ _).trans (by simp)
      dsimp [greedyMeasure]
      omega
    | succ t ih =>
      have hstep := greedyMeasure_step_lt G (greedyStateSeq_ne_nil G starts t)
        (hact_t t (Nat.le_of_succ_le ht))
      have hih := ih (Nat.le_of_succ_le ht)
      rw [greedyStateSeq_succ]
      omega
  have hfin := hdrop (n + ℓ) le_rfl
  have hact_pos : 1 ≤ (greedyActive (greedyRun G starts)).card :=
    Finset.card_pos.mpr (by simpa [greedyRun_def] using hact_t (n + ℓ) le_rfl)
  dsimp [greedyMeasure] at hfin
  rw [← greedyRun_def] at hfin
  omega

/-! ### Step-Time Decomposition and Frozen-Path Invariant -/

/-- If `u` belongs to path `j` at step `T` and is not its endpoint, then some earlier step
`t < T` extended path `j` from `u`. -/
lemma exists_step_of_not_getLast {n ℓ : ℕ} (G : SimpleGraph (Fin n))
    (starts : Fin ℓ → Fin n) {T : ℕ} {j : Fin ℓ} {u : Fin n}
    (hmem : u ∈ (greedyStateSeq G starts T).paths j)
    (hnot : greedyEnd G starts T j ≠ u) :
    ∃ t < T,
      (greedyStateSeq G starts t).crashed j = false ∧
      greedyEnd G starts t j = u ∧
      (greedyStateSeq G starts (t + 1)).paths j ≠ (greedyStateSeq G starts t).paths j := by
  induction T with
  | zero =>
    simp only [greedyStateSeq_zero, greedyInit_paths, List.mem_singleton] at hmem
    subst hmem
    exfalso
    exact hnot (by simp [greedyEnd])
  | succ T ih =>
    by_cases heq : (greedyStateSeq G starts (T + 1)).paths j = (greedyStateSeq G starts T).paths j
    · have hnot' : greedyEnd G starts T j ≠ u := fun h ↦ hnot (by
        rw [greedyEnd_eq_iff, heq, ← greedyEnd_eq_iff]; exact h)
      rw [heq] at hmem
      obtain ⟨t, ht, hc, hl, hne⟩ := ih hmem hnot'
      exact ⟨t, Nat.lt_succ_of_lt ht, hc, hl, hne⟩
    · rw [greedyStateSeq_succ] at heq
      rcases greedyStep_cases G (greedyStateSeq G starts T) (greedyStateSeq_ne_nil G starts T) with
        ⟨_, hstep⟩ | ⟨hact, hcr, _, ⟨v', _, _, _, hstep⟩ | ⟨_, hstep⟩⟩
      · exact absurd (congrArg (·.paths j) hstep) heq
      · have hj : j = greedyPick _ hact := by
          by_contra hne
          rw [hstep] at heq
          exact heq (Function.update_of_ne hne _ _)
        subst hj
        have hupd : (greedyStateSeq G starts (T + 1)).paths (greedyPick _ hact) =
            (greedyStateSeq G starts T).paths (greedyPick _ hact) ++ [v'] := by
          rw [greedyStateSeq_succ, hstep]; exact Function.update_self _ _ _
        rw [hupd, List.mem_append, List.mem_singleton] at hmem
        have hmemT : u ∈ (greedyStateSeq G starts T).paths (greedyPick _ hact) := by
          rcases hmem with h | rfl
          · exact h
          · exfalso; apply hnot; rw [greedyEnd_eq_iff, hupd]; simp
        by_cases hlast : greedyEnd G starts T (greedyPick _ hact) = u
        · exact ⟨T, Nat.lt_succ_self T, hcr, hlast, by rw [greedyStateSeq_succ]; exact heq⟩
        · obtain ⟨t, ht, hc, hl, hne⟩ := ih hmemT hlast
          exact ⟨t, Nat.lt_succ_of_lt ht, hc, hl, hne⟩
      · exact absurd (congrArg (·.paths j) hstep) heq

/-- If `v` is visited by step `T` and not at step `0`, there is a first step `t < T` at which `v`
enters `greedyVisited`. -/
lemma exists_step_first_mem {n ℓ : ℕ} (G : SimpleGraph (Fin n)) (starts : Fin ℓ → Fin n)
    {T : ℕ} {v : Fin n} (hvis : v ∈ greedyVisited (greedyStateSeq G starts T))
    (h0 : v ∉ greedyVisited (greedyStateSeq G starts 0)) :
    ∃ t < T,
      v ∉ greedyVisited (greedyStateSeq G starts t) ∧
      v ∈ greedyVisited (greedyStateSeq G starts (t + 1)) := by
  classical
  have hex : ∃ t, v ∈ greedyVisited (greedyStateSeq G starts t) := ⟨T, hvis⟩
  let t₁ := Nat.find hex
  have ht₁_mem : v ∈ greedyVisited (greedyStateSeq G starts t₁) := Nat.find_spec hex
  have ht₁_pos : 0 < t₁ := by
    by_contra hle0
    have hzero : t₁ = 0 := Nat.eq_zero_of_not_pos hle0
    rw [hzero] at ht₁_mem
    exact h0 ht₁_mem
  refine ⟨t₁ - 1, by have := Nat.find_min' hex hvis; omega, Nat.find_min hex (by omega), ?_⟩
  simpa [Nat.sub_add_cancel ht₁_pos] using ht₁_mem

/-- When `starts` is injective, if `v` already belongs to path `j` at step `t₁ ≤ t₂` and is still
the endpoint at step `t₂`, then path `j` did not change between `t₁` and `t₂`. -/
lemma path_eq_of_mem_of_getLast {n ℓ : ℕ} (G : SimpleGraph (Fin n))
    {starts : Fin ℓ → Fin n} (hinj : Function.Injective starts) {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂)
    {j : Fin ℓ} {v : Fin n} (hmem : v ∈ (greedyStateSeq G starts t₁).paths j)
    (hlast : greedyEnd G starts t₂ j = v) :
    greedyEnd G starts t₁ j = v ∧
      (greedyStateSeq G starts t₁).paths j = (greedyStateSeq G starts t₂).paths j := by
  rw [greedyEnd_eq_iff] at hlast ⊢
  obtain ⟨r, hr⟩ := greedyStateSeq_prefix G starts hle j
  have hnodup := greedyStateSeq_nodup G hinj t₂ j
  rw [← hr] at hlast hnodup
  rcases r with _ | ⟨x, r'⟩
  · simp only [List.append_nil] at hr hlast
    exact ⟨hlast, hr⟩
  · exfalso
    have hget : (((greedyStateSeq G starts t₁).paths j) ++ x :: r').getLast? = some v := hlast
    rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil x r')] at hget
    exact List.disjoint_of_nodup_append hnodup hmem (List.mem_of_getLast? hget)

/-- Frozen-path invariant: if no path crashes strictly left of `v` up to step `T`, path `q` is
uncrashed and strictly left of `v` at `t_start ≤ T` while all other uncrashed paths are strictly
right of `v`, and by step `T` path `q` either crashes or reaches at least `v`, then there is an
exit step `t_w` with `t_start ≤ t_w < T` where `q` extends from `< v` to `≥ v` while all other
paths remain frozen at their `t_start` states throughout `[t_start, t_w]`. -/
theorem greedyStep_frozen {n ℓ : ℕ} (G : SimpleGraph (Fin n)) (starts : Fin ℓ → Fin n)
    {v : Fin n} {T : ℕ}
    (hnocrash : ∀ t ≤ T, ∀ j : Fin ℓ, (greedyStateSeq G starts t).crashed j = true →
      v ≤ greedyEnd G starts t j)
    {q : Fin ℓ} {t_start : ℕ} (ht_le : t_start ≤ T)
    (hcq : (greedyStateSeq G starts t_start).crashed q = false)
    (hlt : greedyEnd G starts t_start q < v)
    (hother : ∀ q' ≠ q, (greedyStateSeq G starts t_start).crashed q' = false →
      v < greedyEnd G starts t_start q')
    (hT : (greedyStateSeq G starts T).crashed q = true ∨ v ≤ greedyEnd G starts T q) :
    ∃ t_w : ℕ, t_start ≤ t_w ∧ t_w < T ∧
      greedyEnd G starts t_w q < v ∧
      (greedyStateSeq G starts (t_w + 1)).paths q =
        (greedyStateSeq G starts t_w).paths q ++ [greedyEnd G starts (t_w + 1) q] ∧
      v ≤ greedyEnd G starts (t_w + 1) q ∧
      (∀ s, t_start ≤ s → s ≤ t_w →
        (greedyStateSeq G starts s).crashed q = false ∧
        greedyEnd G starts s q < v ∧
        (∀ q' ≠ q, (greedyStateSeq G starts s).paths q' =
          (greedyStateSeq G starts t_start).paths q')) := by
  have haux : ∀ d : ℕ, ∀ ts : ℕ, ts + d = T →
      (greedyStateSeq G starts ts).crashed q = false →
      greedyEnd G starts ts q < v →
      (∀ q' ≠ q, (greedyStateSeq G starts ts).crashed q' = false → v < greedyEnd G starts ts q') →
      ((greedyStateSeq G starts T).crashed q = true ∨ v ≤ greedyEnd G starts T q) →
      ∃ t_w : ℕ, ts ≤ t_w ∧ t_w < T ∧
        greedyEnd G starts t_w q < v ∧
        (greedyStateSeq G starts (t_w + 1)).paths q =
          (greedyStateSeq G starts t_w).paths q ++ [greedyEnd G starts (t_w + 1) q] ∧
        v ≤ greedyEnd G starts (t_w + 1) q ∧
        (∀ s, ts ≤ s → s ≤ t_w →
          (greedyStateSeq G starts s).crashed q = false ∧
          greedyEnd G starts s q < v ∧
          (∀ q' ≠ q, (greedyStateSeq G starts s).paths q' =
            (greedyStateSeq G starts ts).paths q')) := by
    intro d
    induction d with
    | zero =>
      intro ts hsum hc hlt_ts _ hT_ts
      subst hsum
      rcases hT_ts with hcr | hge
      · simp [hc] at hcr
      · exact absurd hlt_ts (not_lt.mpr hge)
    | succ d ih =>
      intro ts hsum hc hlt_ts hoth hT_ts
      have ht_lt : ts < T := by omega
      rcases greedyStep_cases G (greedyStateSeq G starts ts)
          (greedyStateSeq_ne_nil G starts ts) with
        ⟨hall, _⟩ | ⟨hact, hcr_p, hle_p, ⟨z, _, _, _, hstep⟩ | ⟨_, hstep⟩⟩
      · exact absurd (hall q) (by simp [hc])
      · have hpick : greedyPick (greedyStateSeq G starts ts) hact = q := by
          by_contra hne
          have h1 : v < greedyEnd G starts ts (greedyPick _ hact) := hoth _ hne hcr_p
          have h2 : greedyEnd G starts ts (greedyPick _ hact) ≤ greedyEnd G starts ts q :=
            hle_p q hc
          exact absurd (lt_of_le_of_lt h2 hlt_ts) (not_lt.mpr (le_of_lt h1))
        have hupd : (greedyStateSeq G starts (ts + 1)).paths q =
            (greedyStateSeq G starts ts).paths q ++ [z] := by
          rw [greedyStateSeq_succ, hstep, hpick]; exact Function.update_self _ _ _
        have hother_paths : ∀ q' ≠ q,
            (greedyStateSeq G starts (ts + 1)).paths q' = (greedyStateSeq G starts ts).paths q' :=
          fun q' hq' ↦ by
            rw [greedyStateSeq_succ, hstep, hpick]; exact Function.update_of_ne hq' _ _
        have hcr_eq : (greedyStateSeq G starts (ts + 1)).crashed =
            (greedyStateSeq G starts ts).crashed := by
          rw [greedyStateSeq_succ, hstep]
        have hlast_next : greedyEnd G starts (ts + 1) q = z := by
          rw [greedyEnd_eq_iff, hupd]; simp
        by_cases hz : v ≤ z
        · refine ⟨ts, le_rfl, ht_lt, hlt_ts, ?_, ?_, fun s hs1 hs2 ↦ ?_⟩
          · rw [hlast_next]; exact hupd
          · rw [hlast_next]; exact hz
          · obtain rfl : s = ts := le_antisymm hs2 hs1
            exact ⟨hc, hlt_ts, fun _ _ ↦ rfl⟩
        · have hz_lt : z < v := lt_of_not_ge hz
          have hcq_next : (greedyStateSeq G starts (ts + 1)).crashed q = false := by
            rw [hcr_eq]; exact hc
          have hother_next : ∀ q' ≠ q,
              (greedyStateSeq G starts (ts + 1)).crashed q' = false →
                v < greedyEnd G starts (ts + 1) q' := by
            intro q' hq' hcrq'
            rw [hcr_eq] at hcrq'
            have hpeq := hother_paths q' hq'
            have hres := hoth q' hq' hcrq'
            rw [greedyEnd_congr_paths hpeq]
            exact hoth q' hq' hcrq'
          obtain ⟨t_w, htw1, htw2, htw3, htw4, htw5, htw6⟩ :=
            ih (ts + 1) (by omega) hcq_next (by rw [hlast_next]; exact hz_lt) hother_next hT_ts
          refine ⟨t_w, by omega, htw2, htw3, htw4, htw5, fun s hs1 hs2 ↦ ?_⟩
          rcases eq_or_lt_of_le hs1 with rfl | hs_gt
          · exact ⟨hc, hlt_ts, fun _ _ ↦ rfl⟩
          · obtain ⟨hc_s, hlt_s, hpaths_s⟩ := htw6 s hs_gt hs2
            exact ⟨hc_s, hlt_s, fun q' hq' ↦ (hpaths_s q' hq').trans (hother_paths q' hq')⟩
      · exfalso
        have hpick : greedyPick (greedyStateSeq G starts ts) hact = q := by
          by_contra hne
          have h1 : v < greedyEnd G starts ts (greedyPick _ hact) := hoth _ hne hcr_p
          have h2 : greedyEnd G starts ts (greedyPick _ hact) ≤ greedyEnd G starts ts q :=
            hle_p q hc
          exact absurd (lt_of_le_of_lt h2 hlt_ts) (not_lt.mpr (le_of_lt h1))
        have hcr_true : (greedyStateSeq G starts (ts + 1)).crashed q = true := by
          rw [greedyStateSeq_succ, hstep, hpick]; exact Function.update_self _ _ _
        have hge := hnocrash (ts + 1) (by omega) q hcr_true
        have hpeq : (greedyStateSeq G starts (ts + 1)).paths q =
            (greedyStateSeq G starts ts).paths q := by
          rw [greedyStateSeq_succ, hstep]
        rw [greedyEnd_congr_paths hpeq] at hge
        exact absurd (lt_of_le_of_lt hge hlt_ts) (lt_irrefl _)
  exact haux (T - t_start) t_start (Nat.add_sub_of_le ht_le) hcq hlt hother hT

/-- If `greedyEnd G starts (t_u + 1) q ∉ greedyVisited (greedyStateSeq G starts t_u)` and
`t_u + 1 ≤ t_w`, then `greedyEnd G starts t_w q ∉ greedyVisited (greedyStateSeq G starts t_u)`. -/
lemma greedyStep_frozen_not_mem {n ℓ : ℕ} (G : SimpleGraph (Fin n)) (starts : Fin ℓ → Fin n)
    {q : Fin ℓ} {t_u t_w : ℕ} (htu_lt : t_u + 1 ≤ t_w)
    (huhat_nmem : greedyEnd G starts (t_u + 1) q ∉ greedyVisited (greedyStateSeq G starts t_u)) :
    greedyEnd G starts t_w q ∉ greedyVisited (greedyStateSeq G starts t_u) := by
  have hdisj_prev : ∀ s, t_u + 1 ≤ s → s ≤ t_w →
      greedyEnd G starts s q ∉ greedyVisited (greedyStateSeq G starts t_u) := by
    intro s hs1 hs2
    induction s with
    | zero => omega
    | succ s ih =>
      rcases eq_or_lt_of_le hs1 with h_eq | h_gt
      · have hs' : s + 1 = t_u + 1 := h_eq.symm
        simpa only [hs'] using huhat_nmem
      · by_cases heq_p : (greedyStateSeq G starts (s + 1)).paths q =
            (greedyStateSeq G starts s).paths q
        · rw [greedyEnd_congr_paths heq_p]
          exact ih (Nat.lt_succ_iff.mp h_gt) (Nat.le_of_succ_le hs2)
        · rw [greedyStateSeq_succ] at heq_p
          rcases greedyStep_cases G (greedyStateSeq G starts s)
              (greedyStateSeq_ne_nil G starts s) with
            ⟨_, hstep⟩ | ⟨hact, _, _, ⟨z, _, hz_nmem, _, hstep⟩ | ⟨_, hstep⟩⟩
          · exact absurd (congrArg (·.paths q) hstep) heq_p
          · have hq_pick : q = greedyPick _ hact := by
              by_contra hne
              rw [hstep] at heq_p
              exact heq_p (Function.update_of_ne hne _ _)
            subst hq_pick
            have hupd : (greedyStateSeq G starts (s + 1)).paths (greedyPick _ hact) =
                (greedyStateSeq G starts s).paths (greedyPick _ hact) ++ [z] := by
              rw [greedyStateSeq_succ, hstep]; exact Function.update_self _ _ _
            have hlast : greedyEnd G starts (s + 1) (greedyPick _ hact) = z := by
              rw [greedyEnd_eq_iff, hupd]; simp
            rw [hlast]
            exact fun h ↦ hz_nmem (greedyVisited_mono_of_le G starts (by omega : t_u ≤ s) h)
          · exact absurd (congrArg (·.paths q) hstep) heq_p
  exact hdisj_prev t_w htu_lt le_rfl

end Papers.arxiv_2407_05889
