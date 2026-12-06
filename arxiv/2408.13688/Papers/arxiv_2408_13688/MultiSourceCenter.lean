module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Chou, "Finding the Center and
   Centroid of a Graph with Multiple Sources", arXiv:2408.13688,
   https://arxiv.org/abs/2408.13688. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_13688.ExecPrimitives
import Mathlib.Tactic.Linarith

/-!
# Main Early-Termination Theorem and Multi-Source Center Algorithms

This module formalizes the core mathematical theorem and center-finding algorithms of
Matthew Chou, *"Finding the Center and Centroid of a Graph with Multiple Sources"*
(`arXiv:2408.13688`), Sections 4.1 and 5.1, over an arbitrary nonnegative ordered commutative
monoid `W` of edge weights (covering `ℕ`, `ℚ≥0`, `ℝ≥0`, `ℚ`, `ℝ`):

* **Main Theorem (`main.tex:366-372`)**: if `vInt` is an intersection vertex visited by all `S`
  Dijkstra runs with maximum source distance `d_max`, and some source's Dijkstra run extracts a
  vertex with distance strictly exceeding `d_max`, then no vertex remaining to be explored by that
  Dijkstra run can have maximum source distance smaller than (or equal to) `d_max`.
* **General ordered-codomain version**: the same early-termination pruning criterion holds over
  any `[LinearOrder R] [OrderBot R]` (covering `ℝ≥0∞` as well).
* **Algorithm 2 (`alg:centerAlgorithm`, `main.tex:180-192`)**: exhaustive alternating multi-source
  Dijkstra for the `S`-source center.
* **Algorithm 3 (`alg:centerStoppingAlgorithm`, `main.tex:378-390`)**: alternating multi-source
  Dijkstra with the early-termination stopping condition (`d(s_i, u) > minimax`), plus the
  immediate-stop variant terminating before relaxing `u` (`main.tex:418-422`).

## Main definitions

* `Papers.arxiv_2408_13688.CenterState`: state of `k` alternating Dijkstra runs with `minimax`,
  `best`, and round-robin cursor over edge weights `W`.
* `Papers.arxiv_2408_13688.centerAlgo`: Algorithm 2 (`alg:centerAlgorithm`).
* `Papers.arxiv_2408_13688.centerStoppingAlgo`: Algorithm 3 (`alg:centerStoppingAlgorithm`).
* `Papers.arxiv_2408_13688.centerStoppingFastAlgo`: immediate-stop variant of Algorithm 3.
* `Papers.arxiv_2408_13688.CenterStoppingInv`: invariant linking algorithm states to
  `WeightedDigraph.DijkstraInv`.

## Main results

* `Papers.arxiv_2408_13688.early_termination_sound`: formalization of the paper's Theorem
  (`main.tex:366-368`).
* `Papers.arxiv_2408_13688.early_termination_sound_general`: general ordered-codomain version.
* `Papers.arxiv_2408_13688.centerAlgo_optimal`: exact optimality of Algorithm 2.
* `Papers.arxiv_2408_13688.centerStoppingAlgo_optimal`: exact optimality of Algorithm 3.
* `Papers.arxiv_2408_13688.centerStoppingFastAlgo_optimal`: exact optimality of the
  immediate-stop variant of Algorithm 3.
* `Papers.arxiv_2408_13688.centerStoppingAlgo_extractions_le`,
  `Papers.arxiv_2408_13688.centerStoppingAlgo_totalExtractions_le`: Algorithm 3 never explores
  more vertices than exhaustive Algorithm 2 for any source on any graph.
-/

public section

namespace Papers.arxiv_2408_13688

/-! ### Main Theorem (`main.tex:366-372`) -/

/-- **Main Theorem (`main.tex:366-368`, Proof `main.tex:370-372`)**:
Assume a Dijkstra run from source `sources i` on a weighted directed graph `G` with nonnegative
weights maintains `WeightedDigraph.DijkstraInv`. Let `vInt` be any vertex (in Algorithm 3, an
intersection vertex visited by all `k` runs) and let `d_max = G.indexedEccent sources vInt` be
its maximum distance from all sources. If source `i`'s Dijkstra run extracts an unvisited minimum
vertex `u ∉ visited` with tentative distance exceeding `d_max`, then every remaining unvisited
vertex `w ∉ visited` has maximum distance from the sources strictly greater than `d_max` (and
hence cannot yield a smaller maximum distance than `d_max`). -/
theorem early_termination_sound {n k : ℕ} {W : Type*} [AddCommMonoid W] [LinearOrder W]
    [IsOrderedAddMonoid W] {G : WeightedDigraph n W} (hnn : G.HasNonnegWeights)
    {sources : Fin k → Fin n} {i : Fin k} {visited : Finset (Fin n)} {distEst : Fin n → WithTop W}
    (hinv : G.DijkstraInv (sources i) visited distEst)
    {vInt u : Fin n}
    (hmin : ∀ x ∉ visited, distEst u ≤ distEst x)
    (hgt : G.indexedEccent sources vInt < distEst u)
    {w : Fin n} (hw : w ∉ visited) :
    G.indexedEccent sources vInt < G.indexedEccent sources w := by
  have hle_w : distEst u ≤ G.dist (sources i) w :=
    inv_le_dist_of_notMem hnn hinv hmin hw
  have hle_ecc : G.dist (sources i) w ≤ G.indexedEccent sources w :=
    G.dist_le_indexedEccent sources i w
  exact lt_of_lt_of_le hgt (hle_w.trans hle_ecc)

/-- Formulation of the Main Theorem (`main.tex:366-368`) directly in terms of `sourceEccent` on
the source finset `S = Finset.univ.image sources` and the distance table `distEst`. -/
theorem early_termination_sound_sourceEccent {n k : ℕ} {W : Type*} [AddCommMonoid W]
    [LinearOrder W] [IsOrderedAddMonoid W] {G : WeightedDigraph n W} (hnn : G.HasNonnegWeights)
    {sources : Fin k → Fin n}
    {visited : Fin k → Finset (Fin n)} {distEst : Fin k → Fin n → WithTop W}
    (hinv : ∀ j : Fin k, G.DijkstraInv (sources j) (visited j) (distEst j))
    {vInt : Fin n} (hvInt : ∀ j : Fin k, vInt ∈ visited j)
    {i : Fin k} {u : Fin n}
    (hmin : ∀ x ∉ visited i, distEst i u ≤ distEst i x)
    (hgt : (Finset.univ.sup' ⟨i, Finset.mem_univ i⟩ fun j ↦ distEst j vInt) < distEst i u)
    {w : Fin n} (hw : w ∉ visited i) :
    G.sourceEccent (Finset.univ.image sources) vInt <
      G.sourceEccent (Finset.univ.image sources) w := by
  have : NeZero k := ⟨Nat.pos_iff_ne_zero.mp (Fin.pos i)⟩
  have heq : (Finset.univ.sup' ⟨i, Finset.mem_univ i⟩ fun j ↦ distEst j vInt) =
      G.indexedEccent sources vInt :=
    G.sup'_eq_indexedEccent sources fun j ↦ inv_eq_dist_of_mem (hinv j) (hvInt j)
  rw [← G.indexedEccent_eq_sourceEccent, ← G.indexedEccent_eq_sourceEccent]
  exact early_termination_sound hnn (hinv i) hmin (heq ▸ hgt) hw

/-- **General ordered-codomain version of the Main Theorem (`main.tex:366-368`)**:
For any vertex type `V`, any ordered weight codomain `R` with `[LinearOrder R] [OrderBot R]`
(covering `ℝ≥0∞`, `ℕ∞`, `WithTop ℚ≥0`), any distance function `d : V → V → R`, and any finite
source set `S`, if a Dijkstra run from `s ∈ S` extracts `u ∉ visited` in non-decreasing order
(`∀ w ∉ visited, d s u ≤ d s w`) with `d s u` strictly exceeding the eccentricity of an
intersection vertex `vInt`, then every remaining unvisited vertex `w ∉ visited` has strictly
larger eccentricity than `vInt`. -/
theorem early_termination_sound_general {V R : Type*} [LinearOrder R] [OrderBot R]
    (d : V → V → R) {S : Finset V} {s : V} (hs : s ∈ S)
    {visited : Set V} {vInt u : V}
    (hmono : ∀ w ∉ visited, d s u ≤ d s w)
    (hgt : (S.sup fun s' ↦ d s' vInt) < d s u)
    {w : V} (hw : w ∉ visited) :
    (S.sup fun s' ↦ d s' vInt) < (S.sup fun s' ↦ d s' w) := by
  have hle : d s w ≤ S.sup (fun s' ↦ d s' w) := Finset.le_sup (f := fun s' ↦ d s' w) hs
  exact lt_of_lt_of_le hgt ((hmono w hw).trans hle)

/-! ### Multi-Source Center State and Algorithms 2 & 3 -/

/-- State for multi-source alternating Dijkstra finding the `S`-source center
(Algorithms 2 and 3, `main.tex:180-192, 378-390`). -/
@[ext]
structure CenterState (n k : ℕ) (W : Type*) where
  /-- Individual Dijkstra states for each of the `k` sources. -/
  runs : Fin k → SingleState n W
  /-- Best (smallest) eccentricity found so far among intersection vertices (`none` = `∞`). -/
  minimax : Option W
  /-- Intersection vertex achieving `minimax`, if any has been discovered. -/
  best : Option (Fin n)
  /-- Round-robin cursor for alternating across sources. -/
  nextSource : ℕ

/-- Initial multi-source state from `sources : Fin k → Fin n`: each source initialized to
distance `0`, all other vertices to `∞`, `minimax = ∞`, `best = none`. -/
@[expose] def initCenterState {n k : ℕ} {W : Type*} [Zero W] (sources : Fin k → Fin n) :
    CenterState n k W where
  runs i := initSingleState (sources i)
  minimax := none
  best := none
  nextSource := 0

/-- Total number of vertices extracted across all `k` sources in a `CenterState`. -/
@[expose] def CenterState.totalExtractions {n k : ℕ} {W : Type*} (st : CenterState n k W) : ℕ :=
  ∑ i : Fin k, (st.runs i).extractions

/-- Helper updating `(minimax, best)` when `u` becomes an intersection vertex. -/
@[expose] def updateCenterBest {n k : ℕ} {W : Type*} [Max W] [Zero W] [LT W] [DecidableLT W]
    (runs : Fin k → SingleState n W) (u : Fin n)
    (minimax : Option W) (best : Option (Fin n)) : Option W × Option (Fin n) :=
  if isIntersection runs u then
    let ecc := optFinSup fun j ↦ (runs j).distEst u
    if optLt ecc minimax then (ecc, some u) else (minimax, best)
  else
    (minimax, best)

/-- One single-source step of **Algorithm 2** (`alg:centerAlgorithm`, `main.tex:180-192`) for
source `i` (no early termination). -/
@[expose] def stepCenterExhaustive {n k : ℕ} {W : Type*} [AddCommMonoid W] [LinearOrder W]
    (G : WeightedDigraph n W) (orders : Fin k → List (Fin n)) (i : Fin k)
    (st : CenterState n k W) : CenterState n k W :=
  let run := st.runs i
  if run.terminated then st
  else
    match pickMin (orders i) run.visited run.distEst with
    | none =>
      { st with runs := Function.update st.runs i { run with terminated := true } }
    | some (u, du) =>
      let run' : SingleState n W :=
        { visited := fun v ↦ if v = u then true else run.visited v
          distEst := relaxSingle G run.distEst u du
          terminated := false
          extractions := run.extractions + 1 }
      let runs' := Function.update st.runs i run'
      let pair := updateCenterBest runs' u st.minimax st.best
      { runs := runs', minimax := pair.1, best := pair.2, nextSource := st.nextSource }

theorem stepCenterExhaustive_of_terminated {n k : ℕ} {W : Type*} [AddCommMonoid W] [LinearOrder W]
    (G : WeightedDigraph n W) (orders : Fin k → List (Fin n)) {i : Fin k}
    {st : CenterState n k W} (ht : (st.runs i).terminated = true) :
    stepCenterExhaustive G orders i st = st := by
  simp [stepCenterExhaustive, ht]

theorem stepCenterExhaustive_of_pickMin_none {n k : ℕ} {W : Type*} [AddCommMonoid W]
    [LinearOrder W] (G : WeightedDigraph n W) (orders : Fin k → List (Fin n)) {i : Fin k}
    {st : CenterState n k W} (ht : (st.runs i).terminated = false)
    (hpick : pickMin (orders i) (st.runs i).visited (st.runs i).distEst = none) :
    stepCenterExhaustive G orders i st =
      { st with runs := Function.update st.runs i { st.runs i with terminated := true } } := by
  simp [stepCenterExhaustive, ht, hpick]

theorem stepCenterExhaustive_of_pickMin_some {n k : ℕ} {W : Type*} [AddCommMonoid W]
    [LinearOrder W] (G : WeightedDigraph n W) (orders : Fin k → List (Fin n)) {i : Fin k}
    {st : CenterState n k W} {u : Fin n} {du : W}
    (ht : (st.runs i).terminated = false)
    (hpick : pickMin (orders i) (st.runs i).visited (st.runs i).distEst = some (u, du)) :
    let run' : SingleState n W :=
      { visited := fun v ↦ if v = u then true else (st.runs i).visited v
        distEst := relaxSingle G (st.runs i).distEst u du
        terminated := false
        extractions := (st.runs i).extractions + 1 }
    let runs' := Function.update st.runs i run'
    let pair := updateCenterBest runs' u st.minimax st.best
    stepCenterExhaustive G orders i st =
      { runs := runs', minimax := pair.1, best := pair.2, nextSource := st.nextSource } := by
  simp [stepCenterExhaustive, ht, hpick]

/-- One single-source step of **Algorithm 3** (`alg:centerStoppingAlgorithm`, `main.tex:378-390`)
for source `i`: extracts `u`, relaxes its neighbors, updates `minimax` if `u` is now an
intersection node, and terminates source `i` if `du > minimax` (Step 4, `main.tex:387`). -/
@[expose] def stepCenterStopping {n k : ℕ} {W : Type*} [AddCommMonoid W] [LinearOrder W]
    (G : WeightedDigraph n W) (orders : Fin k → List (Fin n)) (i : Fin k)
    (st : CenterState n k W) : CenterState n k W :=
  let run := st.runs i
  if run.terminated then st
  else
    match pickMin (orders i) run.visited run.distEst with
    | none =>
      { st with runs := Function.update st.runs i { run with terminated := true } }
    | some (u, du) =>
      let runMid : SingleState n W :=
        { visited := fun v ↦ if v = u then true else run.visited v
          distEst := relaxSingle G run.distEst u du
          terminated := false
          extractions := run.extractions + 1 }
      let runsMid := Function.update st.runs i runMid
      let pair := updateCenterBest runsMid u st.minimax st.best
      let runFinal := { runMid with terminated := optLt pair.1 (some du) }
      { runs := Function.update st.runs i runFinal
        minimax := pair.1
        best := pair.2
        nextSource := st.nextSource }

/-- Immediate-stop variant of Algorithm 3: if the extracted vertex `u` already satisfies
`du > minimax`, terminates source `i` immediately without relaxing `u`'s neighbors (as
illustrated in Example 2 Iteration 5 on Node 7, `main.tex:418-422`). -/
@[expose] def stepCenterStoppingFast {n k : ℕ} {W : Type*} [AddCommMonoid W] [LinearOrder W]
    (G : WeightedDigraph n W) (orders : Fin k → List (Fin n)) (i : Fin k)
    (st : CenterState n k W) : CenterState n k W :=
  let run := st.runs i
  if run.terminated then st
  else
    match pickMin (orders i) run.visited run.distEst with
    | none =>
      { st with runs := Function.update st.runs i { run with terminated := true } }
    | some (u, du) =>
      if optLt st.minimax (some du) then
        { st with runs := Function.update st.runs i { run with terminated := true } }
      else
        let run' : SingleState n W :=
          { visited := fun v ↦ if v = u then true else run.visited v
            distEst := relaxSingle G run.distEst u du
            terminated := false
            extractions := run.extractions + 1 }
        let runs' := Function.update st.runs i run'
        let pair := updateCenterBest runs' u st.minimax st.best
        { runs := runs', minimax := pair.1, best := pair.2, nextSource := st.nextSource }

/-- Run a single-source step function in alternating round-robin order across all non-terminated
sources for up to `fuel` steps, stopping as soon as all sources terminate. -/
@[expose] def runAlternating {n k : ℕ} {W : Type*}
    (stepFn : Fin k → CenterState n k W → CenterState n k W) :
    ℕ → CenterState n k W → CenterState n k W
  | 0, st => st
  | fuel + 1, st =>
    match nextActiveSource st.runs st.nextSource with
    | none => st
    | some i =>
      let st' := stepFn i st
      runAlternating stepFn fuel { st' with nextSource := (i.val + 1) % k }

/-- **Algorithm 2 (`alg:centerAlgorithm`, `main.tex:180-192`)**: exhaustive alternating
multi-source Dijkstra for finding the `S`-source center, parameterized by vertex tie-breaking
lists `orders` (defaulting to `fun _ ↦ List.finRange n`). -/
@[expose] def centerAlgo {n k : ℕ} {W : Type*} [AddCommMonoid W] [LinearOrder W]
    (G : WeightedDigraph n W) (sources : Fin k → Fin n)
    (orders : Fin k → List (Fin n) := fun _ ↦ List.finRange n) : CenterState n k W :=
  runAlternating (stepCenterExhaustive G orders) (k * (n + 1)) (initCenterState sources)

theorem centerAlgo_eq_of_step_eq {n k : ℕ} {W : Type*} [AddCommMonoid W] [LinearOrder W]
    (G : WeightedDigraph n W) (sources : Fin k → Fin n) (orders : Fin k → List (Fin n))
    {stepFn : Fin k → CenterState n k W → CenterState n k W}
    (hstep : ∀ i st, stepFn i st = stepCenterExhaustive G orders i st) :
    runAlternating stepFn (k * (n + 1)) (initCenterState sources) =
      centerAlgo G sources orders := by
  have hfun : stepFn = stepCenterExhaustive G orders := funext fun i ↦ funext fun st ↦ hstep i st
  rw [hfun, centerAlgo]

/-- **Algorithm 3 (`alg:centerStoppingAlgorithm`, `main.tex:378-390`)**: alternating multi-source
Dijkstra with early-termination stopping condition for finding the `S`-source center. -/
@[expose] def centerStoppingAlgo {n k : ℕ} {W : Type*} [AddCommMonoid W] [LinearOrder W]
    (G : WeightedDigraph n W) (sources : Fin k → Fin n)
    (orders : Fin k → List (Fin n) := fun _ ↦ List.finRange n) : CenterState n k W :=
  runAlternating (stepCenterStopping G orders) (k * (n + 1)) (initCenterState sources)

/-- Immediate-stop variant of Algorithm 3 (`main.tex:418-422`). -/
@[expose] def centerStoppingFastAlgo {n k : ℕ} {W : Type*} [AddCommMonoid W] [LinearOrder W]
    (G : WeightedDigraph n W) (sources : Fin k → Fin n)
    (orders : Fin k → List (Fin n) := fun _ ↦ List.finRange n) : CenterState n k W :=
  runAlternating (stepCenterStoppingFast G orders) (k * (n + 1)) (initCenterState sources)

/-! ### Invariant and Optimality Proofs for Algorithms 2 & 3 -/

/-- **Main invariant for multi-source center algorithms (Algorithms 2 & 3)**:
1. Every source maintains `WeightedDigraph.DijkstraInv`.
2. Every visited vertex has finite tentative distance (`isSome`).
3. Every source's extraction count equals the cardinality of its visited set.
4. If `best = none`, then `minimax = ∞` and no vertex has been visited by all sources.
5. If `best = some b`, then `b` has been visited by all sources and `minimax = indexedEccent b < ∞`.
6. Every intersection vertex has eccentricity at least `minimax`.
7. Every terminated source `i` satisfies the early-termination soundness condition: every unvisited
   vertex `v` for source `i` has `minimax < G.dist (sources i) v` or is unreachable (`⊤`). -/
structure CenterStoppingInv {n k : ℕ} {W : Type*} [AddCommMonoid W] [LinearOrder W]
    (G : WeightedDigraph n W) (sources : Fin k → Fin n) (st : CenterState n k W) : Prop where
  /-- Each source maintains Dijkstra's single-source invariant. -/
  dijkstra : ∀ i : Fin k,
    G.DijkstraInv (sources i) (st.runs i).visitedSet (fun v ↦ toWithTop ((st.runs i).distEst v))
  /-- Every visited vertex has finite tentative distance. -/
  visited_fin : ∀ i : Fin k, ∀ v : Fin n, (st.runs i).visited v = true →
    ((st.runs i).distEst v).isSome
  /-- Extraction count matches the number of visited vertices for each source. -/
  extractions_eq : ∀ i : Fin k, (st.runs i).extractions = (st.runs i).visitedSet.card
  /-- While no intersection vertex is recorded, `minimax = ∞` and the intersection is empty. -/
  best_none : st.best = none →
    st.minimax = none ∧ ∀ v : Fin n, ∃ i : Fin k, (st.runs i).visited v = false
  /-- Whenever `best = some b`, `b` is an intersection vertex achieving `minimax < ∞`. -/
  best_some : ∀ b : Fin n, st.best = some b →
    (∀ i : Fin k, (st.runs i).visited b = true) ∧
      toWithTop st.minimax = G.indexedEccent sources b ∧ st.minimax.isSome
  /-- `minimax` lower-bounds the eccentricity of every intersection vertex. -/
  minimax_le_inter : ∀ v : Fin n, (∀ i : Fin k, (st.runs i).visited v = true) →
    toWithTop st.minimax ≤ G.indexedEccent sources v
  /-- Soundness of early termination for every terminated source. -/
  term_sound : ∀ i : Fin k, (st.runs i).terminated = true →
    ∀ v : Fin n, (st.runs i).visited v = false →
      toWithTop st.minimax < G.dist (sources i) v ∨ G.dist (sources i) v = ⊤

section CenterProofs

variable {n k : ℕ} {W : Type*} [AddCommMonoid W] [LinearOrder W]

/-- Initialization establishes `CenterStoppingInv` for any nonempty family of sources. -/
theorem centerStoppingInv_init [NeZero k] [IsOrderedAddMonoid W] {G : WeightedDigraph n W}
    (hnn : G.HasNonnegWeights) (sources : Fin k → Fin n) :
    CenterStoppingInv G sources (initCenterState sources) where
  dijkstra i := inv_initSingleState hnn (sources i)
  visited_fin i v hv := by simp [initCenterState] at hv
  extractions_eq i := by
    change (initSingleState (W := W) (sources i)).extractions =
      (initSingleState (W := W) (sources i)).visitedSet.card
    rw [SingleState.visitedSet_init]
    rfl
  best_none _ := ⟨rfl, fun _ ↦ ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne k)⟩, rfl⟩⟩
  best_some _ h := by simp [initCenterState] at h
  minimax_le_inter _ hall := by
    have h0 := hall ⟨0, Nat.pos_of_ne_zero (NeZero.ne k)⟩
    simp [initCenterState] at h0
  term_sound i ht := by simp [initCenterState] at ht

private theorem CenterStoppingInv.withNextSource {G : WeightedDigraph n W}
    {sources : Fin k → Fin n} {st : CenterState n k W} (h : CenterStoppingInv G sources st)
    (c : ℕ) :
    CenterStoppingInv G sources { st with nextSource := c } :=
  ⟨h.dijkstra, h.visited_fin, h.extractions_eq, h.best_none, h.best_some, h.minimax_le_inter,
    h.term_sound⟩

/-- Terminating source `i` preserves `CenterStoppingInv` whenever every remaining unvisited
vertex of source `i` is either unreachable or strictly farther than `st.minimax`. -/
theorem centerStoppingInv_terminate_only {G : WeightedDigraph n W}
    {sources : Fin k → Fin n} {st : CenterState n k W}
    (hinv : CenterStoppingInv G sources st) {i : Fin k}
    (hterm : ∀ v : Fin n, (st.runs i).visited v = false →
      toWithTop st.minimax < G.dist (sources i) v ∨ G.dist (sources i) v = ⊤) :
    CenterStoppingInv G sources
      { st with runs := Function.update st.runs i { st.runs i with terminated := true } } where
  dijkstra j := by
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self, SingleState.visitedSet_withTerminated]
      exact hinv.dijkstra j
    · simp only [Function.update_of_ne hj]
      exact hinv.dijkstra j
  visited_fin j v hv := by
    by_cases hj : j = i
    · subst hj
      simpa using hinv.visited_fin j v (by simpa using hv)
    · simp only [Function.update_of_ne hj] at hv ⊢
      exact hinv.visited_fin j v hv
  extractions_eq j := by
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self, SingleState.visitedSet_withTerminated]
      exact hinv.extractions_eq j
    · simp only [Function.update_of_ne hj]
      exact hinv.extractions_eq j
  best_none hnone := by
    obtain ⟨hm, hno⟩ := hinv.best_none hnone
    refine ⟨hm, fun v ↦ ?_⟩
    obtain ⟨j, hjv⟩ := hno v
    refine ⟨j, ?_⟩
    by_cases hj : j = i
    · subst hj; simpa using hjv
    · simp [hj, hjv]
  best_some b hb := by
    obtain ⟨hall, hecc, hfin⟩ := hinv.best_some b hb
    refine ⟨fun j ↦ ?_, hecc, hfin⟩
    by_cases hj : j = i
    · subst hj; simpa using hall j
    · simp [hj, hall j]
  minimax_le_inter v hall := by
    refine hinv.minimax_le_inter v fun j ↦ ?_
    have h := hall j
    by_cases hj : j = i
    · subst hj; simpa using h
    · simpa [hj] using h
  term_sound j ht v hv := by
    by_cases hj : j = i
    · subst hj
      exact hterm v (by simpa using hv)
    · simp only [Function.update_of_ne hj] at ht hv
      exact hinv.term_sound j ht v hv

/-- Single-source state after visiting `u` at distance `du` and relaxing its outgoing edges. -/
@[expose] def extractSingle (G : WeightedDigraph n W) (run : SingleState n W)
    (u : Fin n) (du : W) : SingleState n W where
  visited v := if v = u then true else run.visited v
  distEst := relaxSingle G run.distEst u du
  terminated := false
  extractions := run.extractions + 1

@[simp] theorem extractSingle_visited (G : WeightedDigraph n W) (run : SingleState n W)
    (u : Fin n) (du : W) (v : Fin n) :
    (extractSingle G run u du).visited v = if v = u then true else run.visited v := rfl

@[simp] theorem extractSingle_distEst (G : WeightedDigraph n W) (run : SingleState n W)
    (u : Fin n) (du : W) (v : Fin n) :
    (extractSingle G run u du).distEst v = relaxSingle G run.distEst u du v := rfl

@[simp] theorem extractSingle_terminated (G : WeightedDigraph n W) (run : SingleState n W)
    (u : Fin n) (du : W) :
    (extractSingle G run u du).terminated = false := rfl

@[simp] theorem extractSingle_extractions (G : WeightedDigraph n W) (run : SingleState n W)
    (u : Fin n) (du : W) :
    (extractSingle G run u du).extractions = run.extractions + 1 := rfl

/-- General extraction preservation lemma for `CenterStoppingInv` shared by Dijkstra-based
algorithms (Algorithms 2 & 3) and consistent multi-source A* (Section 5). -/
theorem centerStoppingInv_after_extract {G : WeightedDigraph n W}
    {sources : Fin k → Fin n} {st : CenterState n k W}
    (hinv : CenterStoppingInv G sources st) {i : Fin k}
    {u : Fin n} {du : W}
    (hu_vis : (st.runs i).visited u = false)
    (hu_dist : (st.runs i).distEst u = some du)
    (hexact : toWithTop ((st.runs i).distEst u) = G.dist (sources i) u)
    (hdijk_i : G.DijkstraInv (sources i) (insert u (st.runs i).visitedSet)
      (fun v ↦ toWithTop (relaxSingle G (st.runs i).distEst u du v)))
    (stopNow : Bool)
    (hstop : stopNow = true →
      let runMid := extractSingle G (st.runs i) u du
      ∀ v : Fin n, (if v = u then true else (st.runs i).visited v) = false →
        toWithTop (updateCenterBest (Function.update st.runs i runMid) u st.minimax st.best).1 <
          G.dist (sources i) v ∨ G.dist (sources i) v = ⊤) :
    let runMid := extractSingle G (st.runs i) u du
    let pair := updateCenterBest (Function.update st.runs i runMid) u st.minimax st.best
    let runFinal := { runMid with terminated := stopNow }
    CenterStoppingInv G sources
      { runs := Function.update st.runs i runFinal
        minimax := pair.1
        best := pair.2
        nextSource := st.nextSource } := by
  intro runMid pair runFinal
  have : NeZero k := ⟨Nat.pos_iff_ne_zero.mp (Fin.pos i)⟩
  let runsMid := Function.update st.runs i runMid
  have hu_notMem : u ∉ (st.runs i).visitedSet :=
    (SingleState.notMem_visitedSet_iff _ u).mpr hu_vis
  have hfin : toWithTop ((st.runs i).distEst u) ≠ ⊤ := by simp [hu_dist]
  have hvis_final : runFinal.visitedSet = insert u (st.runs i).visitedSet :=
    SingleState.visitedSet_insert (st.runs i) u _ _ _
  have hdijk_all : ∀ j : Fin k,
      G.DijkstraInv (sources j) ((Function.update st.runs i runFinal j).visitedSet)
        (fun v ↦ toWithTop ((Function.update st.runs i runFinal j).distEst v)) := by
    intro j
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self, hvis_final]
      exact hdijk_i
    · simp only [Function.update_of_ne hj]
      exact hinv.dijkstra j
  have hvis_eq : ∀ j v, (Function.update st.runs i runFinal j).visited v =
      (runsMid j).visited v := by
    intro j v
    by_cases hj : j = i
    · subst hj; simp [runsMid, runFinal]
    · simp [runsMid, hj]
  have hdist_eq : ∀ j v, (Function.update st.runs i runFinal j).distEst v =
      (runsMid j).distEst v := by
    intro j v
    by_cases hj : j = i
    · subst hj; simp [runsMid, runFinal]
    · simp [runsMid, hj]
  have hvis_fin_all : ∀ j : Fin k, ∀ v : Fin n,
      (Function.update st.runs i runFinal j).visited v = true →
      ((Function.update st.runs i runFinal j).distEst v).isSome := by
    intro j v hv
    rw [← toWithTop_ne_top_iff_isSome]
    have hvmem : v ∈ (Function.update st.runs i runFinal j).visitedSet :=
      (SingleState.mem_visitedSet_iff _ v).mpr hv
    rw [inv_eq_dist_of_mem (hdijk_all j) hvmem]
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self, runFinal, runMid, extractSingle_visited] at hv
      by_cases hvu : v = u
      · subst hvu
        rw [← hexact]
        exact hfin
      · simp only [hvu, ↓reduceIte] at hv
        have hvold : v ∈ (st.runs j).visitedSet := (SingleState.mem_visitedSet_iff _ v).mpr hv
        rw [← inv_eq_dist_of_mem (hinv.dijkstra j) hvold]
        exact (toWithTop_ne_top_iff_isSome _).mpr (hinv.visited_fin j v hv)
    · simp only [Function.update_of_ne hj] at hv
      have hvold : v ∈ (st.runs j).visitedSet := (SingleState.mem_visitedSet_iff _ v).mpr hv
      rw [← inv_eq_dist_of_mem (hinv.dijkstra j) hvold]
      exact (toWithTop_ne_top_iff_isSome _).mpr (hinv.visited_fin j v hv)
  have hminimax_le : toWithTop pair.1 ≤ toWithTop st.minimax := by
    dsimp only [pair, updateCenterBest]
    split_ifs with hinter hlt
    · exact le_of_lt ((optLt_eq_true_iff _ _).mp hlt)
    · exact le_rfl
    · exact le_rfl
  have hecc_of_inter : ∀ v, (∀ j : Fin k, (runsMid j).visited v = true) →
      toWithTop (optFinSup fun j ↦ (runsMid j).distEst v) = G.indexedEccent sources v := by
    intro v hall
    rw [toWithTop_optFinSup]
    refine G.sup'_eq_indexedEccent sources fun j ↦ ?_
    have hvj : v ∈ (Function.update st.runs i runFinal j).visitedSet :=
      (SingleState.mem_visitedSet_iff _ v).mpr (by rw [hvis_eq]; exact hall j)
    rw [← hdist_eq j v]
    exact inv_eq_dist_of_mem (hdijk_all j) hvj
  have hecc_fin_of_inter : ∀ v, (∀ j : Fin k, (runsMid j).visited v = true) →
      (optFinSup fun j ↦ (runsMid j).distEst v).isSome := by
    intro v hall
    rw [← toWithTop_ne_top_iff_isSome, toWithTop_optFinSup]
    obtain ⟨j, _, hj⟩ :=
      Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j ↦ toWithTop ((runsMid j).distEst v))
    rw [hj, ← hdist_eq j v, toWithTop_ne_top_iff_isSome]
    exact hvis_fin_all j v (by rw [hvis_eq]; exact hall j)
  have hvis_mono : ∀ j v, (st.runs j).visited v = true →
      (Function.update st.runs i runFinal j).visited v = true := by
    intro j v hv
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self, runFinal, runMid, extractSingle_visited]
      split_ifs <;> simp [hv]
    · simp [hj, hv]
  refine ⟨hdijk_all, hvis_fin_all, ?_, ?_, ?_, ?_, ?_⟩
  · -- extractions_eq
    intro j
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self, hvis_final, Finset.card_insert_of_notMem hu_notMem]
      change (st.runs j).extractions + 1 = (st.runs j).visitedSet.card + 1
      rw [hinv.extractions_eq j]
    · simp only [Function.update_of_ne hj]
      exact hinv.extractions_eq j
  · -- best_none
    intro hnone
    dsimp only [pair] at hnone ⊢
    unfold updateCenterBest at hnone ⊢
    change (if isIntersection runsMid u = true then
      let ecc := optFinSup fun j ↦ (runsMid j).distEst u
      if optLt ecc st.minimax = true then (ecc, some u) else (st.minimax, st.best)
      else (st.minimax, st.best)).2 = none at hnone
    change (if isIntersection runsMid u = true then
      let ecc := optFinSup fun j ↦ (runsMid j).distEst u
      if optLt ecc st.minimax = true then (ecc, some u) else (st.minimax, st.best)
      else (st.minimax, st.best)).1 = none ∧ _
    by_cases hinter : isIntersection runsMid u = true
    · simp only [hinter, ↓reduceIte] at hnone ⊢
      have hall_u := (isIntersection_eq_true_iff runsMid u).mp hinter
      by_cases hlt : optLt (optFinSup fun j ↦ (runsMid j).distEst u) st.minimax = true
      · simp [hlt] at hnone
      · simp only [hlt, Bool.false_eq_true, ↓reduceIte] at hnone ⊢
        obtain ⟨hm, _⟩ := hinv.best_none hnone
        have hlt_true : optLt (optFinSup fun j ↦ (runsMid j).distEst u) st.minimax = true := by
          rw [optLt_eq_true_iff, hm, toWithTop_none, lt_top_iff_ne_top, toWithTop_ne_top_iff_isSome]
          exact hecc_fin_of_inter u hall_u
        exact absurd hlt_true hlt
    · simp only [hinter, Bool.false_eq_true, ↓reduceIte] at hnone ⊢
      obtain ⟨hm, hno⟩ := hinv.best_none hnone
      refine ⟨hm, fun v ↦ ?_⟩
      by_cases hvu : v = u
      · subst hvu
        have hnotall : ¬ ∀ j : Fin k, (runsMid j).visited v = true :=
          fun hall ↦ hinter ((isIntersection_eq_true_iff runsMid v).mpr hall)
        push Not at hnotall
        obtain ⟨j, hj⟩ := hnotall
        exact ⟨j, by rw [hvis_eq]; exact Bool.eq_false_iff.mpr hj⟩
      · obtain ⟨j, hj⟩ := hno v
        refine ⟨j, ?_⟩
        by_cases hji : j = i
        · subst hji
          simp [runFinal, runMid, hvu, hj]
        · simp [hji, hj]
  · -- best_some
    intro b hb
    dsimp only [pair] at hb ⊢
    unfold updateCenterBest at hb ⊢
    change (if isIntersection runsMid u = true then
      let ecc := optFinSup fun j ↦ (runsMid j).distEst u
      if optLt ecc st.minimax = true then (ecc, some u) else (st.minimax, st.best)
      else (st.minimax, st.best)).2 = some b at hb
    change _ ∧ toWithTop (if isIntersection runsMid u = true then
      let ecc := optFinSup fun j ↦ (runsMid j).distEst u
      if optLt ecc st.minimax = true then (ecc, some u) else (st.minimax, st.best)
      else (st.minimax, st.best)).1 = _ ∧
      (if isIntersection runsMid u = true then
        let ecc := optFinSup fun j ↦ (runsMid j).distEst u
        if optLt ecc st.minimax = true then (ecc, some u) else (st.minimax, st.best)
        else (st.minimax, st.best)).1.isSome = true
    by_cases hinter : isIntersection runsMid u = true
    · simp only [hinter, ↓reduceIte] at hb ⊢
      by_cases hlt : optLt (optFinSup fun j ↦ (runsMid j).distEst u) st.minimax = true
      · simp only [hlt, ↓reduceIte] at hb ⊢
        rcases Option.some.inj hb with rfl
        have hall_u := (isIntersection_eq_true_iff runsMid u).mp hinter
        exact ⟨fun j ↦ by rw [hvis_eq]; exact hall_u j,
          hecc_of_inter u hall_u, hecc_fin_of_inter u hall_u⟩
      · simp only [hlt, Bool.false_eq_true, ↓reduceIte] at hb ⊢
        obtain ⟨hall, hecc, hfin_b⟩ := hinv.best_some b hb
        exact ⟨fun j ↦ hvis_mono j b (hall j), hecc, hfin_b⟩
    · simp only [hinter, Bool.false_eq_true, ↓reduceIte] at hb ⊢
      obtain ⟨hall, hecc, hfin_b⟩ := hinv.best_some b hb
      exact ⟨fun j ↦ hvis_mono j b (hall j), hecc, hfin_b⟩
  · -- minimax_le_inter
    intro v hall
    by_cases hvu : v = u
    · subst hvu
      have hall_mid : ∀ j : Fin k, (runsMid j).visited v = true :=
        fun j ↦ by rw [← hvis_eq]; exact hall j
      have hinter : isIntersection runsMid v = true :=
        (isIntersection_eq_true_iff runsMid v).mpr hall_mid
      dsimp only [pair]
      unfold updateCenterBest
      change toWithTop (if isIntersection runsMid v = true then
        let ecc := optFinSup fun j ↦ (runsMid j).distEst v
        if optLt ecc st.minimax = true then (ecc, some v) else (st.minimax, st.best)
        else (st.minimax, st.best)).1 ≤ _
      simp only [hinter, ↓reduceIte]
      split_ifs with hlt
      · exact (hecc_of_inter v hall_mid).le
      · have hge := (optLt_eq_false_iff _ _).mp (Bool.eq_false_iff.mpr hlt)
        exact hge.trans (hecc_of_inter v hall_mid).le
    · have hall_old : ∀ j : Fin k, (st.runs j).visited v = true := by
        intro j
        have hvj := hall j
        by_cases hji : j = i
        · subst hji
          simpa [runFinal, runMid, hvu] using hvj
        · simpa [hji] using hvj
      exact hminimax_le.trans (hinv.minimax_le_inter v hall_old)
  · -- term_sound
    intro j ht v hv
    by_cases hji : j = i
    · subst hji
      simp only [Function.update_self, runFinal, runMid, extractSingle_visited] at ht hv
      exact hstop ht v hv
    · simp only [Function.update_of_ne hji] at ht hv
      rcases hinv.term_sound j ht v hv with hlt | htop
      · exact Or.inl (lt_of_le_of_lt hminimax_le hlt)
      · exact Or.inr htop

/-- Core Dijkstra extraction preservation lemma shared by Algorithms 2 and 3. -/
private theorem centerStoppingInv_extract_step [IsOrderedAddMonoid W] {G : WeightedDigraph n W}
    (hnn : G.HasNonnegWeights) {sources : Fin k → Fin n} {st : CenterState n k W}
    (hinv : CenterStoppingInv G sources st) {i : Fin k}
    {u : Fin n} {du : W}
    (hu_vis : (st.runs i).visited u = false)
    (hu_dist : (st.runs i).distEst u = some du)
    (hu_min : ∀ v : Fin n, (st.runs i).visited v = false →
      toWithTop ((st.runs i).distEst u) ≤ toWithTop ((st.runs i).distEst v))
    (stopNow : Bool)
    (hstop : stopNow = true →
      let runMid := extractSingle G (st.runs i) u du
      toWithTop (updateCenterBest (Function.update st.runs i runMid) u st.minimax st.best).1 <
        (du : WithTop W)) :
    let runMid := extractSingle G (st.runs i) u du
    let pair := updateCenterBest (Function.update st.runs i runMid) u st.minimax st.best
    let runFinal := { runMid with terminated := stopNow }
    CenterStoppingInv G sources
      { runs := Function.update st.runs i runFinal
        minimax := pair.1
        best := pair.2
        nextSource := st.nextSource } := by
  have hu_notMem : u ∉ (st.runs i).visitedSet :=
    (SingleState.notMem_visitedSet_iff _ u).mpr hu_vis
  have hmin_set : ∀ x ∉ (st.runs i).visitedSet,
      toWithTop ((st.runs i).distEst u) ≤ toWithTop ((st.runs i).distEst x) :=
    fun x hx ↦ hu_min x ((SingleState.notMem_visitedSet_iff _ x).mp hx)
  refine centerStoppingInv_after_extract hinv hu_vis hu_dist
    (inv_exact_of_min hnn (hinv.dijkstra i) hu_notMem hmin_set)
    (inv_step_relaxSingle hnn (hinv.dijkstra i) hu_notMem hu_dist hmin_set) stopNow ?_
  intro ht
  dsimp only
  intro v hv
  have hv_ne : v ≠ u := by
    intro hvu; subst hvu; simp at hv
  simp only [hv_ne, ↓reduceIte] at hv
  have hle_v : (du : WithTop W) ≤ G.dist (sources i) v := by
    have h1 := inv_le_dist_of_notMem hnn (hinv.dijkstra i) hmin_set
      ((SingleState.notMem_visitedSet_iff _ v).mpr hv)
    simpa [hu_dist] using h1
  exact Or.inl (lt_of_lt_of_le (hstop ht) hle_v)

/-- Generic induction theorem for `runAlternating`. -/
theorem runAlternating_spec {G : WeightedDigraph n W}
    {sources : Fin k → Fin n}
    {stepFn : Fin k → CenterState n k W → CenterState n k W}
    (hstep_inv : ∀ i st, CenterStoppingInv G sources st → (st.runs i).terminated = false →
      CenterStoppingInv G sources (stepFn i st))
    (hstep_meas : ∀ i st, (st.runs i).terminated = false →
      runsMeasure (stepFn i st).runs < runsMeasure st.runs) :
    ∀ (fuel : ℕ) (st : CenterState n k W),
      CenterStoppingInv G sources st → runsMeasure st.runs ≤ fuel →
      CenterStoppingInv G sources (runAlternating stepFn fuel st) ∧
        ∀ i : Fin k, ((runAlternating stepFn fuel st).runs i).terminated = true
  | 0, st, hinv, hmeas =>
    ⟨hinv, runsMeasure_eq_zero_imp_terminated (Nat.eq_zero_of_le_zero hmeas)⟩
  | fuel + 1, st, hinv, hmeas => by
    unfold runAlternating
    cases hnext : nextActiveSource st.runs st.nextSource with
    | none => exact ⟨hinv, nextActiveSource_none hnext⟩
    | some i =>
      have hact : (st.runs i).terminated = false := nextActiveSource_some hnext
      have hinv' := (hstep_inv i st hinv hact).withNextSource ((i.val + 1) % k)
      have hlt := hstep_meas i st hact
      have hmeas' : runsMeasure { stepFn i st with nextSource := (i.val + 1) % k }.runs ≤ fuel := by
        change runsMeasure (stepFn i st).runs ≤ fuel
        omega
      exact runAlternating_spec hstep_inv hstep_meas fuel _ hinv' hmeas'

/-- **Optimality from terminated `CenterStoppingInv`**: once all sources have terminated under
`CenterStoppingInv`, `minimax` equals the exact `S`-source radius and `best` is an optimal
`S`-source center whenever any vertex is reachable from all sources. -/
theorem centerStoppingInv_terminated_optimal {G : WeightedDigraph n W}
    {sources : Fin k → Fin n} {st : CenterState n k W}
    (hinv : CenterStoppingInv G sources st)
    (hterm : ∀ i : Fin k, (st.runs i).terminated = true) :
    toWithTop st.minimax = G.sourceRadius (Finset.univ.image sources) ∧
      (st.best = none ↔ G.sourceRadius (Finset.univ.image sources) = ⊤) ∧
      (∀ b : Fin n, st.best = some b →
        b ∈ G.sourceCenter (Finset.univ.image sources) ∧
          G.sourceEccent (Finset.univ.image sources) b = toWithTop st.minimax) := by
  have hle_all : ∀ v : Fin n,
      toWithTop st.minimax ≤ G.sourceEccent (Finset.univ.image sources) v := by
    intro v
    rw [← G.indexedEccent_eq_sourceEccent]
    by_cases hall : ∀ i : Fin k, (st.runs i).visited v = true
    · exact hinv.minimax_le_inter v hall
    · push Not at hall
      obtain ⟨i, hi⟩ := hall
      have hfalse : (st.runs i).visited v = false := Bool.eq_false_iff.mpr hi
      have hle_ecc : G.dist (sources i) v ≤ G.indexedEccent sources v :=
        G.dist_le_indexedEccent sources i v
      rcases hinv.term_sound i (hterm i) v hfalse with hlt | htop
      · exact (le_of_lt hlt).trans hle_ecc
      · rw [htop] at hle_ecc
        exact le_top.trans hle_ecc
  have hle_rad : toWithTop st.minimax ≤ G.sourceRadius (Finset.univ.image sources) :=
    (G.le_sourceRadius_iff _ _).mpr hle_all
  cases hb : st.best with
  | none =>
    obtain ⟨hm, _⟩ := hinv.best_none hb
    have hrad : G.sourceRadius (Finset.univ.image sources) = ⊤ :=
      top_unique (by simpa [hm] using hle_rad)
    refine ⟨by simp [hm, hrad], ⟨fun _ ↦ hrad, fun _ ↦ rfl⟩, fun _ h ↦ by simp at h⟩
  | some b =>
    obtain ⟨_, hecc, hfin⟩ := hinv.best_some b hb
    have hge_rad : G.sourceRadius (Finset.univ.image sources) ≤ toWithTop st.minimax := by
      rw [hecc, G.indexedEccent_eq_sourceEccent]
      exact G.sourceRadius_le_sourceEccent _ b
    have hrad_eq : toWithTop st.minimax = G.sourceRadius (Finset.univ.image sources) :=
      le_antisymm hle_rad hge_rad
    have hrad_ne_top : G.sourceRadius (Finset.univ.image sources) ≠ ⊤ := by
      rw [← hrad_eq, toWithTop_ne_top_iff_isSome]
      exact hfin
    refine ⟨hrad_eq, ⟨fun h ↦ by simp at h, fun h ↦ absurd h hrad_ne_top⟩, fun b' hb' ↦ ?_⟩
    rcases Option.some.inj hb' with rfl
    have hecc' : G.sourceEccent (Finset.univ.image sources) b = toWithTop st.minimax := by
      rw [← G.indexedEccent_eq_sourceEccent, hecc]
    exact ⟨by rw [G.mem_sourceCenter_iff, hecc', hrad_eq], hecc'⟩

/-- Shared dispatch for Dijkstra step-preservation lemmas (Algorithms 2, 3, and immediate-stop). -/
private theorem centerStoppingInv_step_dispatch [IsOrderedAddMonoid W] {G : WeightedDigraph n W}
    (hnn : G.HasNonnegWeights) {sources : Fin k → Fin n} {orders : Fin k → List (Fin n)}
    (hord : ∀ i v, v ∈ orders i) {i : Fin k} {st : CenterState n k W}
    (hinv : CenterStoppingInv G sources st)
    (onSome : Fin n → W → CenterState n k W)
    (hSome : ∀ u du,
      (st.runs i).visited u = false →
      (st.runs i).distEst u = some du →
      (∀ v : Fin n, (st.runs i).visited v = false →
        toWithTop ((st.runs i).distEst u) ≤ toWithTop ((st.runs i).distEst v)) →
      CenterStoppingInv G sources (onSome u du)) :
    CenterStoppingInv G sources
      (if (st.runs i).terminated then st
       else
         match pickMin (orders i) (st.runs i).visited (st.runs i).distEst with
         | none =>
           { st with runs := Function.update st.runs i { st.runs i with terminated := true } }
         | some (u, du) => onSome u du) := by
  cases ht : (st.runs i).terminated
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hpick : pickMin (orders i) (st.runs i).visited (st.runs i).distEst with
    | none =>
      refine centerStoppingInv_terminate_only hinv fun v hv ↦ Or.inr ?_
      have hdone : ∀ x ∉ (st.runs i).visitedSet,
          toWithTop ((st.runs i).distEst x) = ⊤ := fun x hx ↦ by
        rw [pickMin_eq_none (hord i) hpick x ((SingleState.notMem_visitedSet_iff _ x).mp hx)]
        rfl
      rw [← inv_eq_dist_of_done hnn (hinv.dijkstra i) hdone v,
        pickMin_eq_none (hord i) hpick v hv]
      rfl
    | some p =>
      rcases p with ⟨u, du⟩
      obtain ⟨hu_vis, hu_dist, hu_min⟩ := pickMin_eq_some (hord i) hpick
      exact hSome u du hu_vis hu_dist hu_min
  · simp only [↓reduceIte]
    exact hinv

/-- Step preservation for Algorithm 2 (`stepCenterExhaustive`). -/
theorem centerStoppingInv_stepCenterExhaustive [IsOrderedAddMonoid W] {G : WeightedDigraph n W}
    (hnn : G.HasNonnegWeights) {sources : Fin k → Fin n} {orders : Fin k → List (Fin n)}
    (hord : ∀ i v, v ∈ orders i) {i : Fin k} {st : CenterState n k W}
    (hinv : CenterStoppingInv G sources st) :
    CenterStoppingInv G sources (stepCenterExhaustive G orders i st) :=
  centerStoppingInv_step_dispatch hnn hord hinv _ fun _ _ hu_vis hu_dist hu_min ↦
    centerStoppingInv_extract_step hnn hinv hu_vis hu_dist hu_min false (fun hf ↦ by simp at hf)

omit [AddCommMonoid W] in
/-- Shared dispatch for Dijkstra measure-decrease lemmas. -/
private theorem runsMeasure_step_dispatch {orders : Fin k → List (Fin n)}
    (hord : ∀ i v, v ∈ orders i) {i : Fin k} {st : CenterState n k W}
    (hact : (st.runs i).terminated = false)
    (onSome : Fin n → W → CenterState n k W)
    (hSome : ∀ u du,
      (st.runs i).visited u = false →
      runsMeasure (onSome u du).runs < runsMeasure st.runs) :
    runsMeasure
      (if (st.runs i).terminated then st
       else
         match pickMin (orders i) (st.runs i).visited (st.runs i).distEst with
         | none =>
           { st with runs := Function.update st.runs i { st.runs i with terminated := true } }
         | some (u, du) => onSome u du).runs < runsMeasure st.runs := by
  simp only [hact, Bool.false_eq_true, ↓reduceIte]
  cases hpick : pickMin (orders i) (st.runs i).visited (st.runs i).distEst with
  | none =>
    refine runsMeasure_update_lt st.runs i _ ?_
    simp only [hact, SingleState.visitedSet_withTerminated, Bool.false_eq_true, ↓reduceIte]
    omega
  | some p =>
    rcases p with ⟨u, du⟩
    obtain ⟨hu_vis, _, _⟩ := pickMin_eq_some (hord i) hpick
    exact hSome u du hu_vis

omit [AddCommMonoid W] [LinearOrder W] in
/-- Measure strictly decreases whenever an active source `i` inserts an unvisited vertex `u`. -/
private theorem runsMeasure_insert_lt {runs : Fin k → SingleState n W} {i : Fin k}
    {u : Fin n} (hact : (runs i).terminated = false) (hu_vis : (runs i).visited u = false)
    (D' : Fin n → Option W) (t' : Bool) (e' : ℕ) :
    runsMeasure (Function.update runs i
      { visited := fun v ↦ if v = u then true else (runs i).visited v
        distEst := D'
        terminated := t'
        extractions := e' }) < runsMeasure runs := by
  have hu_notMem := (SingleState.notMem_visitedSet_iff _ u).mpr hu_vis
  have hcard_lt := SingleState.card_visitedSet_lt_of_notMem (runs i) hu_notMem
  refine runsMeasure_update_lt runs i _ ?_
  rw [SingleState.visitedSet_insert, Finset.card_insert_of_notMem hu_notMem, hact]
  simp only [Bool.false_eq_true, ↓reduceIte]
  cases t' <;> simp <;> omega

private theorem runsMeasure_stepCenterExhaustive_lt {G : WeightedDigraph n W}
    {orders : Fin k → List (Fin n)} (hord : ∀ i v, v ∈ orders i) {i : Fin k}
    {st : CenterState n k W} (hact : (st.runs i).terminated = false) :
    runsMeasure (stepCenterExhaustive G orders i st).runs < runsMeasure st.runs :=
  runsMeasure_step_dispatch hord hact _ fun _ _ hu_vis ↦
    runsMeasure_insert_lt hact hu_vis _ _ _

/-- Shared optimality deduction from `runAlternating_spec` and
`centerStoppingInv_terminated_optimal`. -/
private theorem runAlternating_optimal [NeZero k] [IsOrderedAddMonoid W] {G : WeightedDigraph n W}
    (hnn : G.HasNonnegWeights) (sources : Fin k → Fin n)
    {stepFn : Fin k → CenterState n k W → CenterState n k W}
    (hstep_inv : ∀ i st, CenterStoppingInv G sources st →
      CenterStoppingInv G sources (stepFn i st))
    (hstep_meas : ∀ i st, (st.runs i).terminated = false →
      runsMeasure (stepFn i st).runs < runsMeasure st.runs) :
    (∀ i : Fin k,
      ((runAlternating stepFn (k * (n + 1)) (initCenterState sources)).runs i).terminated =
        true) ∧
      toWithTop (runAlternating stepFn (k * (n + 1)) (initCenterState sources)).minimax =
        G.sourceRadius (Finset.univ.image sources) ∧
      ((runAlternating stepFn (k * (n + 1)) (initCenterState sources)).best = none ↔
        G.sourceRadius (Finset.univ.image sources) = ⊤) ∧
      ∀ b, (runAlternating stepFn (k * (n + 1)) (initCenterState sources)).best = some b →
        b ∈ G.sourceCenter (Finset.univ.image sources) ∧
          G.sourceEccent (Finset.univ.image sources) b =
            toWithTop (runAlternating stepFn (k * (n + 1)) (initCenterState sources)).minimax := by
  obtain ⟨hinv, hterm⟩ := runAlternating_spec (stepFn := stepFn)
    (fun i st hinv _ ↦ hstep_inv i st hinv) hstep_meas
    (k * (n + 1)) (initCenterState sources)
    (centerStoppingInv_init hnn sources) (runsMeasure_init (W := W) sources).le
  obtain ⟨hrad, hnone, hsome⟩ := centerStoppingInv_terminated_optimal hinv hterm
  exact ⟨hterm, hrad, hnone, hsome⟩

/-- **Exact optimality of Algorithm 2 (`alg:centerAlgorithm`, `main.tex:180-192`)**:
For any graph `G` with nonnegative weights in `W`, any nonempty source family
`sources : Fin k → Fin n`, and any complete vertex tie-breaking orders `orders`, Algorithm 2
terminates in at most `k * (n + 1)` rounds, computes the exact `S`-source radius `sourceRadius`,
and returns an optimal `S`-source center whenever any vertex is reachable from all sources. -/
theorem centerAlgo_optimal [NeZero k] [IsOrderedAddMonoid W] (G : WeightedDigraph n W)
    (hnn : G.HasNonnegWeights) (sources : Fin k → Fin n) {orders : Fin k → List (Fin n)}
    (hord : ∀ i v, v ∈ orders i) :
    (∀ i : Fin k, ((centerAlgo G sources orders).runs i).terminated = true) ∧
      toWithTop (centerAlgo G sources orders).minimax =
        G.sourceRadius (Finset.univ.image sources) ∧
      ((centerAlgo G sources orders).best = none ↔
        G.sourceRadius (Finset.univ.image sources) = ⊤) ∧
      ∀ b, (centerAlgo G sources orders).best = some b →
        b ∈ G.sourceCenter (Finset.univ.image sources) ∧
          G.sourceEccent (Finset.univ.image sources) b =
            toWithTop (centerAlgo G sources orders).minimax :=
  runAlternating_optimal hnn sources (fun _ _ ↦ centerStoppingInv_stepCenterExhaustive hnn hord)
    (fun _ _ ↦ runsMeasure_stepCenterExhaustive_lt hord)

/-- Step preservation for Algorithm 3 (`stepCenterStopping`). -/
theorem centerStoppingInv_stepCenterStopping [IsOrderedAddMonoid W] {G : WeightedDigraph n W}
    (hnn : G.HasNonnegWeights) {sources : Fin k → Fin n} {orders : Fin k → List (Fin n)}
    (hord : ∀ i v, v ∈ orders i) {i : Fin k} {st : CenterState n k W}
    (hinv : CenterStoppingInv G sources st) :
    CenterStoppingInv G sources (stepCenterStopping G orders i st) :=
  centerStoppingInv_step_dispatch hnn hord hinv _ fun u du hu_vis hu_dist hu_min ↦ by
    let pair := updateCenterBest (Function.update st.runs i (extractSingle G (st.runs i) u du))
      u st.minimax st.best
    exact centerStoppingInv_extract_step hnn hinv hu_vis hu_dist hu_min
      (optLt pair.1 (some du))
      (fun hstop ↦ (optLt_eq_true_iff pair.1 (some du)).mp hstop)

private theorem runsMeasure_stepCenterStopping_lt {G : WeightedDigraph n W}
    {orders : Fin k → List (Fin n)} (hord : ∀ i v, v ∈ orders i) {i : Fin k}
    {st : CenterState n k W} (hact : (st.runs i).terminated = false) :
    runsMeasure (stepCenterStopping G orders i st).runs < runsMeasure st.runs :=
  runsMeasure_step_dispatch hord hact _ fun _ _ hu_vis ↦
    runsMeasure_insert_lt hact hu_vis _ _ _

/-- **Exact optimality of Algorithm 3 (`alg:centerStoppingAlgorithm`, `main.tex:378-390`)**:
For any graph `G` with nonnegative weights in `W`, any nonempty source family
`sources : Fin k → Fin n`, and any complete vertex tie-breaking orders `orders`, Algorithm 3 with
the early-termination stopping condition terminates with
`minimax = G.sourceRadius (Finset.univ.image sources)` and returns an optimal `S`-source center
whenever any vertex is reachable from all sources. -/
theorem centerStoppingAlgo_optimal [NeZero k] [IsOrderedAddMonoid W] (G : WeightedDigraph n W)
    (hnn : G.HasNonnegWeights) (sources : Fin k → Fin n) {orders : Fin k → List (Fin n)}
    (hord : ∀ i v, v ∈ orders i) :
    (∀ i : Fin k, ((centerStoppingAlgo G sources orders).runs i).terminated = true) ∧
      toWithTop (centerStoppingAlgo G sources orders).minimax =
        G.sourceRadius (Finset.univ.image sources) ∧
      ((centerStoppingAlgo G sources orders).best = none ↔
        G.sourceRadius (Finset.univ.image sources) = ⊤) ∧
      ∀ b, (centerStoppingAlgo G sources orders).best = some b →
        b ∈ G.sourceCenter (Finset.univ.image sources) ∧
          G.sourceEccent (Finset.univ.image sources) b =
            toWithTop (centerStoppingAlgo G sources orders).minimax :=
  runAlternating_optimal hnn sources (fun _ _ ↦ centerStoppingInv_stepCenterStopping hnn hord)
    (fun _ _ ↦ runsMeasure_stepCenterStopping_lt hord)

/-- Step preservation for the immediate-stop variant (`stepCenterStoppingFast`). -/
theorem centerStoppingInv_stepCenterStoppingFast [IsOrderedAddMonoid W] {G : WeightedDigraph n W}
    (hnn : G.HasNonnegWeights) {sources : Fin k → Fin n} {orders : Fin k → List (Fin n)}
    (hord : ∀ i v, v ∈ orders i) {i : Fin k} {st : CenterState n k W}
    (hinv : CenterStoppingInv G sources st) :
    CenterStoppingInv G sources (stepCenterStoppingFast G orders i st) :=
  centerStoppingInv_step_dispatch hnn hord hinv _ fun u du hu_vis hu_dist hu_min ↦ by
    by_cases hgt : optLt st.minimax (some du) = true
    · simp only [hgt, ↓reduceIte]
      have hlt_du : toWithTop st.minimax < (du : WithTop W) := (optLt_eq_true_iff _ _).mp hgt
      refine centerStoppingInv_terminate_only hinv fun v hv ↦ Or.inl ?_
      have hmin_set : ∀ x ∉ (st.runs i).visitedSet,
          toWithTop ((st.runs i).distEst u) ≤ toWithTop ((st.runs i).distEst x) :=
        fun x hx ↦ hu_min x ((SingleState.notMem_visitedSet_iff _ x).mp hx)
      have hle_v := inv_le_dist_of_notMem hnn (hinv.dijkstra i) hmin_set
        ((SingleState.notMem_visitedSet_iff _ v).mpr hv)
      rw [hu_dist, toWithTop_some] at hle_v
      exact lt_of_lt_of_le hlt_du hle_v
    · simp only [hgt, Bool.false_eq_true, ↓reduceIte]
      exact centerStoppingInv_extract_step hnn hinv hu_vis hu_dist hu_min false
        (fun hf ↦ by simp at hf)

private theorem runsMeasure_stepCenterStoppingFast_lt {G : WeightedDigraph n W}
    {orders : Fin k → List (Fin n)} (hord : ∀ i v, v ∈ orders i) {i : Fin k}
    {st : CenterState n k W} (hact : (st.runs i).terminated = false) :
    runsMeasure (stepCenterStoppingFast G orders i st).runs < runsMeasure st.runs :=
  runsMeasure_step_dispatch hord hact _ fun u du hu_vis ↦ by
    by_cases hgt : optLt st.minimax (some du) = true
    · simp only [hgt, ↓reduceIte]
      refine runsMeasure_update_lt st.runs i _ ?_
      simp only [hact, SingleState.visitedSet_withTerminated, Bool.false_eq_true, ↓reduceIte]
      omega
    · simp only [hgt, Bool.false_eq_true, ↓reduceIte]
      exact runsMeasure_insert_lt hact hu_vis _ _ _

/-- **Exact optimality of the immediate-stop variant of Algorithm 3 (`main.tex:418-422`)**. -/
theorem centerStoppingFastAlgo_optimal [NeZero k] [IsOrderedAddMonoid W] (G : WeightedDigraph n W)
    (hnn : G.HasNonnegWeights) (sources : Fin k → Fin n) {orders : Fin k → List (Fin n)}
    (hord : ∀ i v, v ∈ orders i) :
    (∀ i : Fin k, ((centerStoppingFastAlgo G sources orders).runs i).terminated = true) ∧
      toWithTop (centerStoppingFastAlgo G sources orders).minimax =
        G.sourceRadius (Finset.univ.image sources) ∧
      ((centerStoppingFastAlgo G sources orders).best = none ↔
        G.sourceRadius (Finset.univ.image sources) = ⊤) ∧
      ∀ b, (centerStoppingFastAlgo G sources orders).best = some b →
        b ∈ G.sourceCenter (Finset.univ.image sources) ∧
          G.sourceEccent (Finset.univ.image sources) b =
            toWithTop (centerStoppingFastAlgo G sources orders).minimax :=
  runAlternating_optimal hnn sources (fun _ _ ↦ centerStoppingInv_stepCenterStoppingFast hnn hord)
    (fun _ _ ↦ runsMeasure_stepCenterStoppingFast_lt hord)

/-! ### Exploration-Savings Bounds (Algorithm 3 vs Algorithm 2) -/

/-- Any terminated source in exhaustive Algorithm 2 has exhausted all reachable vertices. -/
private theorem exhaustive_term_unreachable [IsOrderedAddMonoid W] {G : WeightedDigraph n W}
    (hnn : G.HasNonnegWeights) {sources : Fin k → Fin n} {orders : Fin k → List (Fin n)}
    (hord : ∀ i v, v ∈ orders i) :
    ∀ (fuel : ℕ) (st : CenterState n k W),
      CenterStoppingInv G sources st →
      (∀ i : Fin k, (st.runs i).terminated = true →
        ∀ v : Fin n, (st.runs i).visited v = false → G.dist (sources i) v = ⊤) →
      ∀ i : Fin k, ((runAlternating (stepCenterExhaustive G orders) fuel st).runs i).terminated =
        true →
        ∀ v : Fin n, ((runAlternating (stepCenterExhaustive G orders) fuel st).runs i).visited v =
          false → G.dist (sources i) v = ⊤
  | 0, _, _, hunreach => hunreach
  | fuel + 1, st, hinv, hunreach => by
    unfold runAlternating
    cases hnext : nextActiveSource st.runs st.nextSource with
    | none => exact hunreach
    | some i =>
      have hinv' := (centerStoppingInv_stepCenterExhaustive hnn hord hinv (i := i)).withNextSource
        ((i.val + 1) % k)
      refine exhaustive_term_unreachable hnn hord fuel _ hinv' ?_
      intro j hj v hv
      change ((stepCenterExhaustive G orders i st).runs j).terminated = true at hj
      change ((stepCenterExhaustive G orders i st).runs j).visited v = false at hv
      unfold stepCenterExhaustive at hj hv
      cases hti : (st.runs i).terminated
      · simp only [hti, Bool.false_eq_true, ↓reduceIte] at hj hv
        cases hpick : pickMin (orders i) (st.runs i).visited (st.runs i).distEst with
        | none =>
          simp only [hpick] at hj hv
          by_cases hji : j = i
          · subst hji
            have hdone : ∀ x ∉ (st.runs j).visitedSet,
                toWithTop ((st.runs j).distEst x) = ⊤ := fun x hx ↦ by
              have hx' := (SingleState.notMem_visitedSet_iff _ x).mp hx
              rw [pickMin_eq_none (hord j) hpick x hx']
              rfl
            rw [← inv_eq_dist_of_done hnn (hinv.dijkstra j) hdone v,
              pickMin_eq_none (hord j) hpick v (by simpa using hv)]
            rfl
          · simp only [Function.update_of_ne hji] at hj hv
            exact hunreach j hj v hv
        | some p =>
          rcases p with ⟨u, du⟩
          simp only [hpick] at hj hv
          by_cases hji : j = i
          · subst hji; simp at hj
          · simp only [Function.update_of_ne hji] at hj hv
            exact hunreach j hj v hv
      · simp only [hti, ↓reduceIte] at hj hv
        exact hunreach j hj v hv

/-- **Exact distance table from Algorithm 2**: after exhaustive Algorithm 2 terminates, every
source `i`'s tentative distance table `distEst` equals the exact shortest-path distance
`G.dist (sources i) v` for every vertex `v`. -/
theorem centerAlgo_distEst_eq [NeZero k] [IsOrderedAddMonoid W] (G : WeightedDigraph n W)
    (hnn : G.HasNonnegWeights) (sources : Fin k → Fin n) {orders : Fin k → List (Fin n)}
    (hord : ∀ i v, v ∈ orders i) (i : Fin k) (v : Fin n) :
    toWithTop (((centerAlgo G sources orders).runs i).distEst v) = G.dist (sources i) v := by
  have hspec := runAlternating_spec
    (stepFn := stepCenterExhaustive G orders)
    (fun j st hinv _ ↦ centerStoppingInv_stepCenterExhaustive hnn hord hinv)
    (fun j st hact ↦ runsMeasure_stepCenterExhaustive_lt hord hact)
    (k * (n + 1)) (initCenterState sources)
    (centerStoppingInv_init hnn sources)
    (runsMeasure_init (W := W) sources).le
  have hunreach := exhaustive_term_unreachable hnn hord (k * (n + 1)) (initCenterState sources)
    (centerStoppingInv_init hnn sources)
    (fun j hj ↦ by simp [initCenterState] at hj) i (hspec.2 i)
  by_cases hv : ((centerAlgo G sources orders).runs i).visited v = true
  · exact inv_eq_dist_of_mem (hspec.1.dijkstra i) ((SingleState.mem_visitedSet_iff _ v).mpr hv)
  · have htop : G.dist (sources i) v = ⊤ := hunreach v (Bool.eq_false_iff.mpr hv)
    have hle : G.dist (sources i) v ≤
        toWithTop (((centerAlgo G sources orders).runs i).distEst v) :=
      (hspec.1.dijkstra i).dist_le v
    rw [htop] at hle ⊢
    exact top_unique hle

/-- Helper: any state satisfying `CenterStoppingInv` explores at most as many vertices from
source `i` as exhaustive Algorithm 2. -/
private theorem extractions_le_centerAlgo_of_inv [NeZero k] [IsOrderedAddMonoid W]
    {G : WeightedDigraph n W} (hnn : G.HasNonnegWeights) {sources : Fin k → Fin n}
    {st : CenterState n k W} (hinv : CenterStoppingInv G sources st)
    {orders' : Fin k → List (Fin n)} (hord' : ∀ i v, v ∈ orders' i) (i : Fin k) :
    (st.runs i).extractions ≤ ((centerAlgo G sources orders').runs i).extractions := by
  have hspec2 := runAlternating_spec
    (stepFn := stepCenterExhaustive G orders')
    (fun j s hs _ ↦ centerStoppingInv_stepCenterExhaustive hnn hord' hs)
    (fun j s hact ↦ runsMeasure_stepCenterExhaustive_lt hord' hact)
    (k * (n + 1)) (initCenterState sources)
    (centerStoppingInv_init hnn sources)
    (runsMeasure_init (W := W) sources).le
  have hunreach := exhaustive_term_unreachable hnn hord' (k * (n + 1)) (initCenterState sources)
    (centerStoppingInv_init hnn sources)
    (fun j hj ↦ by simp [initCenterState] at hj) i (hspec2.2 i)
  rw [centerAlgo, hinv.extractions_eq i, hspec2.1.extractions_eq i]
  refine Finset.card_le_card fun v hv ↦ ?_
  have hv_true : (st.runs i).visited v = true := (SingleState.mem_visitedSet_iff _ v).mp hv
  have hfin : G.dist (sources i) v ≠ ⊤ := by
    rw [← inv_eq_dist_of_mem (hinv.dijkstra i) hv, toWithTop_ne_top_iff_isSome]
    exact hinv.visited_fin i v hv_true
  rw [SingleState.mem_visitedSet_iff]
  by_contra hnot
  exact hfin (hunreach v (Bool.eq_false_iff.mpr hnot))

/-- **Per-source exploration savings (`main.tex:121, 162, 363`)**:
For every graph `G` with nonnegative weights in `W`, every nonempty family of sources `sources`,
every source `i`, and any complete tie-breaking orders `orders`, `orders'`, Algorithm 3
(`centerStoppingAlgo`) explores at most as many vertices from source `i` as exhaustive Algorithm 2
(`centerAlgo`). -/
theorem centerStoppingAlgo_extractions_le [NeZero k] [IsOrderedAddMonoid W]
    (G : WeightedDigraph n W) (hnn : G.HasNonnegWeights) (sources : Fin k → Fin n)
    {orders orders' : Fin k → List (Fin n)}
    (hord : ∀ i v, v ∈ orders i) (hord' : ∀ i v, v ∈ orders' i) (i : Fin k) :
    ((centerStoppingAlgo G sources orders).runs i).extractions ≤
      ((centerAlgo G sources orders').runs i).extractions := by
  have hspec3 := runAlternating_spec
    (stepFn := stepCenterStopping G orders)
    (fun j st hinv _ ↦ centerStoppingInv_stepCenterStopping hnn hord hinv)
    (fun j st hact ↦ runsMeasure_stepCenterStopping_lt hord hact)
    (k * (n + 1)) (initCenterState sources)
    (centerStoppingInv_init hnn sources)
    (runsMeasure_init (W := W) sources).le
  exact extractions_le_centerAlgo_of_inv hnn hspec3.1 hord' i

/-- Total extractions across all sources under Algorithm 3 never exceed those under exhaustive
Algorithm 2. -/
theorem centerStoppingAlgo_totalExtractions_le [NeZero k] [IsOrderedAddMonoid W]
    (G : WeightedDigraph n W) (hnn : G.HasNonnegWeights) (sources : Fin k → Fin n)
    {orders orders' : Fin k → List (Fin n)}
    (hord : ∀ i v, v ∈ orders i) (hord' : ∀ i v, v ∈ orders' i) :
    (centerStoppingAlgo G sources orders).totalExtractions ≤
      (centerAlgo G sources orders').totalExtractions :=
  Finset.sum_le_sum fun i _ ↦ centerStoppingAlgo_extractions_le G hnn sources hord hord' i

/-- Per-source exploration savings for `centerStoppingFastAlgo`. -/
theorem centerStoppingFastAlgo_extractions_le [NeZero k] [IsOrderedAddMonoid W]
    (G : WeightedDigraph n W) (hnn : G.HasNonnegWeights) (sources : Fin k → Fin n)
    {orders orders' : Fin k → List (Fin n)}
    (hord : ∀ i v, v ∈ orders i) (hord' : ∀ i v, v ∈ orders' i) (i : Fin k) :
    ((centerStoppingFastAlgo G sources orders).runs i).extractions ≤
      ((centerAlgo G sources orders').runs i).extractions := by
  have hspec3 := runAlternating_spec
    (stepFn := stepCenterStoppingFast G orders)
    (fun j st hinv _ ↦ centerStoppingInv_stepCenterStoppingFast hnn hord hinv)
    (fun j st hact ↦ runsMeasure_stepCenterStoppingFast_lt hord hact)
    (k * (n + 1)) (initCenterState sources)
    (centerStoppingInv_init hnn sources)
    (runsMeasure_init (W := W) sources).le
  exact extractions_le_centerAlgo_of_inv hnn hspec3.1 hord' i

end CenterProofs

end Papers.arxiv_2408_13688
