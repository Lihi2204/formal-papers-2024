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

public import Papers.arxiv_2408_13688.MultiSourceCenter
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Multi-Source Centroid Algorithms and Suboptimality of the Early-Stopping Heuristic

This module formalizes the centroid-finding algorithms and suboptimality result of
Matthew Chou, *"Finding the Center and Centroid of a Graph with Multiple Sources"*
(`arXiv:2408.13688`), Sections 4.2 and 5.2, over an arbitrary nonnegative ordered commutative
monoid `W` of edge weights (covering `ℕ`, `ℚ≥0`, `ℝ≥0`, `ℚ`, `ℝ`):

* **Exhaustive Multi-Source Centroid Algorithm (`sec:Centroid`, `main.tex:347-357`)**:
  alternating multi-source Dijkstra tracking the sum of distances `g(v) = ∑_j d(s_j, v)` over
  intersection vertices; proved exact and optimal for any finite graph and distinct sources.
* **Algorithm 4 (`alg:centroidStoppingAlgorithm`, `main.tex:436-448`)**: alternating multi-source
  Dijkstra with the early-stopping centroid heuristic (terminating source `i` when an extracted
  intersection vertex has distance sum strictly exceeding `minsum`). Proved sound (returns a valid
  upper bound / relative minimum over all discovered intersection vertices) and never exploring
  more nodes than exhaustive exploration.
* **Suboptimality of Algorithm 4 (`main.tex:492`, Figure 9)**: explicit 6-vertex undirected
  positive-weight graph where Algorithm 4 terminates at vertex `3` with distance sum `13`, whereas
  vertex `5` has optimal distance sum `11`.

## Main definitions

* `Papers.arxiv_2408_13688.CentroidState`: state for multi-source centroid search over weights `W`.
* `Papers.arxiv_2408_13688.centroidAlgo`: exhaustive centroid algorithm (`sec:Centroid`).
* `Papers.arxiv_2408_13688.centroidStoppingAlgo`: Algorithm 4 (`alg:centroidStoppingAlgorithm`).
* `Papers.arxiv_2408_13688.centroidCounterexampleGraph`: 6-vertex undirected positive-weight
  graph exhibiting suboptimality of Algorithm 4 (`13` vs optimal `11`, `main.tex:492`).

## Main results

* `Papers.arxiv_2408_13688.centroidAlgo_optimal`: exact optimality of exhaustive multi-source
  Dijkstra for the `S`-source centroid.
* `Papers.arxiv_2408_13688.centroidStoppingAlgo_sound`: termination, exact objective evaluation,
  and relative-minimum soundness of Algorithm 4.
* `Papers.arxiv_2408_13688.centroidStoppingAlgo_extractions_le`: Algorithm 4 never explores
  more vertices than exhaustive `centroidAlgo`.
* `Papers.arxiv_2408_13688.centroidStoppingAlgo_suboptimal`: formal proof that Algorithm 4
  can terminate with a strictly suboptimal centroid (`13 > 11`, `main.tex:492`).
-/

public section

namespace Papers.arxiv_2408_13688

/-! ### Multi-Source Centroid State and Algorithms (Sections 4.2 & 5.2) -/

/-- State for multi-source alternating Dijkstra finding the `S`-source centroid
(Section 4.2 and Algorithm 4, `main.tex:347-357, 436-448`). -/
@[ext]
structure CentroidState (n k : ℕ) (W : Type*) where
  /-- Individual Dijkstra states for each of the `k` sources. -/
  runs : Fin k → SingleState n W
  /-- Best (smallest) sum of source distances found so far among intersection vertices. -/
  minsum : Option W
  /-- Intersection vertex achieving `minsum`, if any has been discovered. -/
  best : Option (Fin n)
  /-- Round-robin cursor for alternating across sources. -/
  nextSource : ℕ

/-- Initial centroid state from `sources : Fin k → Fin n`. -/
@[expose] def initCentroidState {n k : ℕ} {W : Type*} [Zero W] (sources : Fin k → Fin n) :
    CentroidState n k W where
  runs i := initSingleState (sources i)
  minsum := none
  best := none
  nextSource := 0

/-- Total number of vertices extracted across all `k` sources in a `CentroidState`. -/
@[expose] def CentroidState.totalExtractions {n k : ℕ} {W : Type*}
    (st : CentroidState n k W) : ℕ :=
  ∑ i : Fin k, (st.runs i).extractions

/-- Update `(minsum, best)` when `u` becomes an intersection vertex. -/
@[expose] def updateCentroidBest {n k : ℕ} {W : Type*} [Add W] [Zero W] [LT W] [DecidableLT W]
    (runs : Fin k → SingleState n W) (u : Fin n)
    (minsum : Option W) (best : Option (Fin n)) : Option W × Option (Fin n) :=
  if isIntersection runs u then
    let total := optFinSum fun j ↦ (runs j).distEst u
    if optLt total minsum then (total, some u) else (minsum, best)
  else
    (minsum, best)

/-- One single-source step of the exhaustive centroid algorithm (Section 4.2,
`main.tex:356`). -/
@[expose] def stepCentroidExhaustive {n k : ℕ} {W : Type*} [AddCommMonoid W] [LinearOrder W]
    (G : WeightedDigraph n W) (orders : Fin k → List (Fin n)) (i : Fin k)
    (st : CentroidState n k W) : CentroidState n k W :=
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
      let pair := updateCentroidBest runs' u st.minsum st.best
      { runs := runs', minsum := pair.1, best := pair.2, nextSource := st.nextSource }

/-- One single-source step of **Algorithm 4** (`alg:centroidStoppingAlgorithm`,
`main.tex:436-448`): extracts `u`, relaxes neighbors, updates `minsum` if `u` is an intersection
node, and terminates source `i` if `u` is an intersection node whose sum strictly exceeds
`minsum` (Step 4, `main.tex:445`). -/
@[expose] def stepCentroidStopping {n k : ℕ} {W : Type*} [AddCommMonoid W] [LinearOrder W]
    (G : WeightedDigraph n W) (orders : Fin k → List (Fin n)) (i : Fin k)
    (st : CentroidState n k W) : CentroidState n k W :=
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
      let pair := updateCentroidBest runsMid u st.minsum st.best
      let stopNow :=
        if isIntersection runsMid u then
          optLt pair.1 (optFinSum fun j ↦ (runsMid j).distEst u)
        else
          false
      let runFinal := { runMid with terminated := stopNow }
      { runs := Function.update st.runs i runFinal
        minsum := pair.1
        best := pair.2
        nextSource := st.nextSource }

/-- Alternating round-robin runner for centroid algorithms. -/
@[expose] def runCentroidAlternating {n k : ℕ} {W : Type*}
    (stepFn : Fin k → CentroidState n k W → CentroidState n k W) :
    ℕ → CentroidState n k W → CentroidState n k W
  | 0, st => st
  | fuel + 1, st =>
    match nextActiveSource st.runs st.nextSource with
    | none => st
    | some i =>
      let st' := stepFn i st
      runCentroidAlternating stepFn fuel { st' with nextSource := (i.val + 1) % k }

/-- Exhaustive alternating multi-source Dijkstra for finding the `S`-source centroid
(Section 4.2, `main.tex:347-357`). -/
@[expose] def centroidAlgo {n k : ℕ} {W : Type*} [AddCommMonoid W] [LinearOrder W]
    (G : WeightedDigraph n W) (sources : Fin k → Fin n)
    (orders : Fin k → List (Fin n) := fun _ ↦ List.finRange n) : CentroidState n k W :=
  runCentroidAlternating (stepCentroidExhaustive G orders) (k * (n + 1))
    (initCentroidState sources)

/-- **Algorithm 4 (`alg:centroidStoppingAlgorithm`, `main.tex:436-448`)**: alternating
multi-source Dijkstra with the early-stopping centroid heuristic. -/
@[expose] def centroidStoppingAlgo {n k : ℕ} {W : Type*} [AddCommMonoid W] [LinearOrder W]
    (G : WeightedDigraph n W) (sources : Fin k → Fin n)
    (orders : Fin k → List (Fin n) := fun _ ↦ List.finRange n) : CentroidState n k W :=
  runCentroidAlternating (stepCentroidStopping G orders) (k * (n + 1))
    (initCentroidState sources)

/-! ### Invariant, Optimality of Exhaustive Centroid, and Soundness of Algorithm 4 -/

/-- Main invariant shared by exhaustive centroid search (Section 4.2) and Algorithm 4
(Section 5.2). -/
structure CentroidInv {n k : ℕ} {W : Type*} [AddCommMonoid W] [LinearOrder W]
    (G : WeightedDigraph n W) (sources : Fin k → Fin n) (st : CentroidState n k W) : Prop where
  /-- Each source maintains Dijkstra's single-source invariant. -/
  dijkstra : ∀ i : Fin k,
    G.DijkstraInv (sources i) (st.runs i).visitedSet (fun v ↦ toWithTop ((st.runs i).distEst v))
  /-- Every visited vertex has finite tentative distance. -/
  visited_fin : ∀ i : Fin k, ∀ v : Fin n, (st.runs i).visited v = true →
    ((st.runs i).distEst v).isSome
  /-- Extraction count matches the visited-set cardinality. -/
  extractions_eq : ∀ i : Fin k, (st.runs i).extractions = (st.runs i).visitedSet.card
  /-- While no intersection vertex has been found, `minsum = ∞` and the intersection is empty. -/
  best_none : st.best = none →
    st.minsum = none ∧ ∀ v : Fin n, ∃ i : Fin k, (st.runs i).visited v = false
  /-- Whenever `best = some b`, `b` is an intersection vertex with exact sum `minsum < ∞`. -/
  best_some : ∀ b : Fin n, st.best = some b →
    (∀ i : Fin k, (st.runs i).visited b = true) ∧
      toWithTop st.minsum = G.indexedDistSum sources b ∧ st.minsum.isSome
  /-- `minsum` lower-bounds the distance sum of every discovered intersection vertex. -/
  minsum_le_inter : ∀ v : Fin n, (∀ i : Fin k, (st.runs i).visited v = true) →
    toWithTop st.minsum ≤ G.indexedDistSum sources v

section CentroidProofs

variable {n k : ℕ} {W : Type*} [AddCommMonoid W] [LinearOrder W]

/-- Initialization establishes `CentroidInv`. -/
theorem centroidInv_init [NeZero k] [IsOrderedAddMonoid W] {G : WeightedDigraph n W}
    (hnn : G.HasNonnegWeights) (sources : Fin k → Fin n) :
    CentroidInv G sources (initCentroidState sources) where
  dijkstra i := inv_initSingleState hnn (sources i)
  visited_fin i v hv := by simp [initCentroidState] at hv
  extractions_eq i := by
    change (initSingleState (W := W) (sources i)).extractions =
      (initSingleState (W := W) (sources i)).visitedSet.card
    rw [SingleState.visitedSet_init]
    rfl
  best_none _ := ⟨rfl, fun _ ↦ ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne k)⟩, rfl⟩⟩
  best_some _ h := by simp [initCentroidState] at h
  minsum_le_inter _ hall := by
    have h0 := hall ⟨0, Nat.pos_of_ne_zero (NeZero.ne k)⟩
    simp [initCentroidState] at h0

private theorem CentroidInv.withNextSource {G : WeightedDigraph n W}
    {sources : Fin k → Fin n} {st : CentroidState n k W} (h : CentroidInv G sources st)
    (c : ℕ) :
    CentroidInv G sources { st with nextSource := c } :=
  ⟨h.dijkstra, h.visited_fin, h.extractions_eq, h.best_none, h.best_some, h.minsum_le_inter⟩

private theorem centroidInv_terminate_only {G : WeightedDigraph n W}
    {sources : Fin k → Fin n} {st : CentroidState n k W}
    (hinv : CentroidInv G sources st) {i : Fin k} :
    CentroidInv G sources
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
    · subst hj; simpa using hinv.visited_fin j v (by simpa using hv)
    · simp only [Function.update_of_ne hj] at hv ⊢; exact hinv.visited_fin j v hv
  extractions_eq j := by
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self, SingleState.visitedSet_withTerminated]
      exact hinv.extractions_eq j
    · simp only [Function.update_of_ne hj]; exact hinv.extractions_eq j
  best_none hnone := by
    obtain ⟨hm, hno⟩ := hinv.best_none hnone
    refine ⟨hm, fun v ↦ ?_⟩
    obtain ⟨j, hjv⟩ := hno v
    refine ⟨j, ?_⟩
    by_cases hj : j = i
    · subst hj; simpa using hjv
    · simp [hj, hjv]
  best_some b hb := by
    obtain ⟨hall, hsum, hfin⟩ := hinv.best_some b hb
    refine ⟨fun j ↦ ?_, hsum, hfin⟩
    by_cases hj : j = i
    · subst hj; simpa using hall j
    · simp [hj, hall j]
  minsum_le_inter v hall := by
    refine hinv.minsum_le_inter v fun j ↦ ?_
    have h := hall j
    by_cases hj : j = i
    · subst hj; simpa using h
    · simpa [hj] using h

private theorem centroidInv_extract_step [IsOrderedAddMonoid W] {G : WeightedDigraph n W}
    (hnn : G.HasNonnegWeights) {sources : Fin k → Fin n} {st : CentroidState n k W}
    (hinv : CentroidInv G sources st) {i : Fin k}
    {u : Fin n} {du : W}
    (hu_vis : (st.runs i).visited u = false)
    (hu_dist : (st.runs i).distEst u = some du)
    (hu_min : ∀ v : Fin n, (st.runs i).visited v = false →
      toWithTop ((st.runs i).distEst u) ≤ toWithTop ((st.runs i).distEst v))
    (stopNow : Bool) :
    let runMid : SingleState n W :=
      { visited := fun v ↦ if v = u then true else (st.runs i).visited v
        distEst := relaxSingle G (st.runs i).distEst u du
        terminated := false
        extractions := (st.runs i).extractions + 1 }
    let pair := updateCentroidBest (Function.update st.runs i runMid) u st.minsum st.best
    let runFinal := { runMid with terminated := stopNow }
    CentroidInv G sources
      { runs := Function.update st.runs i runFinal
        minsum := pair.1
        best := pair.2
        nextSource := st.nextSource } := by
  intro runMid pair runFinal
  let runsMid := Function.update st.runs i runMid
  have hu_notMem : u ∉ (st.runs i).visitedSet :=
    (SingleState.notMem_visitedSet_iff _ u).mpr hu_vis
  have hmin_set : ∀ x ∉ (st.runs i).visitedSet,
      toWithTop ((st.runs i).distEst u) ≤ toWithTop ((st.runs i).distEst x) :=
    fun x hx ↦ hu_min x ((SingleState.notMem_visitedSet_iff _ x).mp hx)
  have hfin : toWithTop ((st.runs i).distEst u) ≠ ⊤ := by simp [hu_dist]
  have hdijk_i := inv_step_relaxSingle hnn (hinv.dijkstra i) hu_notMem hu_dist hmin_set
  have hvis_final : runFinal.visitedSet = insert u (st.runs i).visitedSet :=
    SingleState.visitedSet_insert (st.runs i) u _ _ _
  have hdijk_all : ∀ j : Fin k,
      G.DijkstraInv (sources j) ((Function.update st.runs i runFinal j).visitedSet)
        (fun v ↦ toWithTop ((Function.update st.runs i runFinal j).distEst v)) := by
    intro j
    by_cases hj : j = i
    · subst hj; simp only [Function.update_self, hvis_final]; exact hdijk_i
    · simp only [Function.update_of_ne hj]; exact hinv.dijkstra j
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
      simp only [Function.update_self, runFinal, runMid] at hv
      by_cases hvu : v = u
      · subst hvu
        rw [← inv_exact_of_min hnn (hinv.dijkstra j) hu_notMem hmin_set]
        exact hfin
      · simp only [hvu, ↓reduceIte] at hv
        have hvold : v ∈ (st.runs j).visitedSet := (SingleState.mem_visitedSet_iff _ v).mpr hv
        rw [← inv_eq_dist_of_mem (hinv.dijkstra j) hvold]
        exact (toWithTop_ne_top_iff_isSome _).mpr (hinv.visited_fin j v hv)
    · simp only [Function.update_of_ne hj] at hv
      have hvold : v ∈ (st.runs j).visitedSet := (SingleState.mem_visitedSet_iff _ v).mpr hv
      rw [← inv_eq_dist_of_mem (hinv.dijkstra j) hvold]
      exact (toWithTop_ne_top_iff_isSome _).mpr (hinv.visited_fin j v hv)
  have hminsum_le : toWithTop pair.1 ≤ toWithTop st.minsum := by
    dsimp only [pair, updateCentroidBest]
    split_ifs with hinter hlt
    · exact le_of_lt ((optLt_eq_true_iff _ _).mp hlt)
    · exact le_rfl
    · exact le_rfl
  have hsum_of_inter : ∀ v, (∀ j : Fin k, (runsMid j).visited v = true) →
      toWithTop (optFinSum fun j ↦ (runsMid j).distEst v) = G.indexedDistSum sources v := by
    intro v hall
    rw [toWithTop_optFinSum]
    refine G.sum_eq_indexedDistSum sources fun j ↦ ?_
    have hvj : v ∈ (Function.update st.runs i runFinal j).visitedSet :=
      (SingleState.mem_visitedSet_iff _ v).mpr (by rw [hvis_eq]; exact hall j)
    rw [← hdist_eq j v]
    exact inv_eq_dist_of_mem (hdijk_all j) hvj
  have hsum_fin_of_inter : ∀ v, (∀ j : Fin k, (runsMid j).visited v = true) →
      (optFinSum fun j ↦ (runsMid j).distEst v).isSome := by
    intro v hall
    have hfold : ∀ (l : List (Fin k)) (acc : Option W), acc.isSome →
        (∀ j ∈ l, ((runsMid j).distEst v).isSome) →
        (l.foldl (fun a j ↦ optAdd a ((runsMid j).distEst v)) acc).isSome := by
      intro l
      induction l with
      | nil => intro acc hacc _; exact hacc
      | cons a l ih =>
        intro acc hacc hmem
        refine ih (optAdd acc ((runsMid a).distEst v)) ?_
          (fun j hj ↦ hmem j (List.mem_cons_of_mem _ hj))
        cases acc with
        | none => simp at hacc
        | some x =>
          have ha := hmem a List.mem_cons_self
          cases hda : (runsMid a).distEst v with
          | none => simp [hda] at ha
          | some y => rfl
    exact hfold (List.finRange k) (some 0) rfl fun j _ ↦ by
      rw [← hdist_eq j v]
      exact hvis_fin_all j v (by rw [hvis_eq]; exact hall j)
  have hvis_mono : ∀ j v, (st.runs j).visited v = true →
      (Function.update st.runs i runFinal j).visited v = true := by
    intro j v hv
    by_cases hj : j = i
    · subst hj; simp only [Function.update_self, runFinal, runMid]; split_ifs <;> simp [hv]
    · simp [hj, hv]
  refine ⟨hdijk_all, hvis_fin_all, ?_, ?_, ?_, ?_⟩
  · intro j
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self, hvis_final, Finset.card_insert_of_notMem hu_notMem]
      change (st.runs j).extractions + 1 = (st.runs j).visitedSet.card + 1
      rw [hinv.extractions_eq j]
    · simp only [Function.update_of_ne hj]; exact hinv.extractions_eq j
  · intro hnone
    dsimp only [pair] at hnone ⊢
    unfold updateCentroidBest at hnone ⊢
    change (if isIntersection runsMid u = true then
      let total := optFinSum fun j ↦ (runsMid j).distEst u
      if optLt total st.minsum = true then (total, some u) else (st.minsum, st.best)
      else (st.minsum, st.best)).2 = none at hnone
    change (if isIntersection runsMid u = true then
      let total := optFinSum fun j ↦ (runsMid j).distEst u
      if optLt total st.minsum = true then (total, some u) else (st.minsum, st.best)
      else (st.minsum, st.best)).1 = none ∧ _
    by_cases hinter : isIntersection runsMid u = true
    · simp only [hinter, ↓reduceIte] at hnone ⊢
      have hall_u := (isIntersection_eq_true_iff runsMid u).mp hinter
      by_cases hlt : optLt (optFinSum fun j ↦ (runsMid j).distEst u) st.minsum = true
      · simp [hlt] at hnone
      · simp only [hlt, Bool.false_eq_true, ↓reduceIte] at hnone ⊢
        obtain ⟨hm, _⟩ := hinv.best_none hnone
        have hlt_true : optLt (optFinSum fun j ↦ (runsMid j).distEst u) st.minsum = true := by
          rw [optLt_eq_true_iff, hm, toWithTop_none, lt_top_iff_ne_top, toWithTop_ne_top_iff_isSome]
          exact hsum_fin_of_inter u hall_u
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
        · subst hji; simp [runFinal, runMid, hvu, hj]
        · simp [hji, hj]
  · intro b hb
    dsimp only [pair] at hb ⊢
    unfold updateCentroidBest at hb ⊢
    change (if isIntersection runsMid u = true then
      let total := optFinSum fun j ↦ (runsMid j).distEst u
      if optLt total st.minsum = true then (total, some u) else (st.minsum, st.best)
      else (st.minsum, st.best)).2 = some b at hb
    change _ ∧ toWithTop (if isIntersection runsMid u = true then
      let total := optFinSum fun j ↦ (runsMid j).distEst u
      if optLt total st.minsum = true then (total, some u) else (st.minsum, st.best)
      else (st.minsum, st.best)).1 = _ ∧
      (if isIntersection runsMid u = true then
        let total := optFinSum fun j ↦ (runsMid j).distEst u
        if optLt total st.minsum = true then (total, some u) else (st.minsum, st.best)
        else (st.minsum, st.best)).1.isSome = true
    by_cases hinter : isIntersection runsMid u = true
    · simp only [hinter, ↓reduceIte] at hb ⊢
      by_cases hlt : optLt (optFinSum fun j ↦ (runsMid j).distEst u) st.minsum = true
      · simp only [hlt, ↓reduceIte] at hb ⊢
        rcases Option.some.inj hb with rfl
        have hall_u := (isIntersection_eq_true_iff runsMid u).mp hinter
        exact ⟨fun j ↦ by rw [hvis_eq]; exact hall_u j,
          hsum_of_inter u hall_u, hsum_fin_of_inter u hall_u⟩
      · simp only [hlt, Bool.false_eq_true, ↓reduceIte] at hb ⊢
        obtain ⟨hall, hsum, hfin_b⟩ := hinv.best_some b hb
        exact ⟨fun j ↦ hvis_mono j b (hall j), hsum, hfin_b⟩
    · simp only [hinter, Bool.false_eq_true, ↓reduceIte] at hb ⊢
      obtain ⟨hall, hsum, hfin_b⟩ := hinv.best_some b hb
      exact ⟨fun j ↦ hvis_mono j b (hall j), hsum, hfin_b⟩
  · intro v hall
    by_cases hvu : v = u
    · subst hvu
      have hall_mid : ∀ j : Fin k, (runsMid j).visited v = true :=
        fun j ↦ by rw [← hvis_eq]; exact hall j
      have hinter : isIntersection runsMid v = true :=
        (isIntersection_eq_true_iff runsMid v).mpr hall_mid
      dsimp only [pair]
      unfold updateCentroidBest
      change toWithTop (if isIntersection runsMid v = true then
        let total := optFinSum fun j ↦ (runsMid j).distEst v
        if optLt total st.minsum = true then (total, some v) else (st.minsum, st.best)
        else (st.minsum, st.best)).1 ≤ _
      simp only [hinter, ↓reduceIte]
      split_ifs with hlt
      · exact (hsum_of_inter v hall_mid).le
      · have hge := (optLt_eq_false_iff _ _).mp (Bool.eq_false_iff.mpr hlt)
        exact hge.trans (hsum_of_inter v hall_mid).le
    · have hall_old : ∀ j : Fin k, (st.runs j).visited v = true := by
        intro j
        have hvj := hall j
        by_cases hji : j = i
        · subst hji; simpa [runFinal, runMid, hvu] using hvj
        · simpa [hji] using hvj
      exact hminsum_le.trans (hinv.minsum_le_inter v hall_old)

private theorem runCentroidAlternating_spec {G : WeightedDigraph n W}
    {sources : Fin k → Fin n}
    {stepFn : Fin k → CentroidState n k W → CentroidState n k W}
    (hstep_inv : ∀ i st, CentroidInv G sources st → (st.runs i).terminated = false →
      CentroidInv G sources (stepFn i st))
    (hstep_meas : ∀ i st, (st.runs i).terminated = false →
      runsMeasure (stepFn i st).runs < runsMeasure st.runs) :
    ∀ (fuel : ℕ) (st : CentroidState n k W),
      CentroidInv G sources st → runsMeasure st.runs ≤ fuel →
      CentroidInv G sources (runCentroidAlternating stepFn fuel st) ∧
        ∀ i : Fin k, ((runCentroidAlternating stepFn fuel st).runs i).terminated = true
  | 0, st, hinv, hmeas =>
    ⟨hinv, runsMeasure_eq_zero_imp_terminated (Nat.eq_zero_of_le_zero hmeas)⟩
  | fuel + 1, st, hinv, hmeas => by
    unfold runCentroidAlternating
    cases hnext : nextActiveSource st.runs st.nextSource with
    | none => exact ⟨hinv, nextActiveSource_none hnext⟩
    | some i =>
      have hact : (st.runs i).terminated = false := nextActiveSource_some hnext
      have hinv' := (hstep_inv i st hinv hact).withNextSource ((i.val + 1) % k)
      have hlt := hstep_meas i st hact
      have hmeas' : runsMeasure { stepFn i st with nextSource := (i.val + 1) % k }.runs ≤ fuel := by
        change runsMeasure (stepFn i st).runs ≤ fuel
        omega
      exact runCentroidAlternating_spec hstep_inv hstep_meas fuel _ hinv' hmeas'

private theorem centroidInv_stepExhaustive [IsOrderedAddMonoid W] {G : WeightedDigraph n W}
    (hnn : G.HasNonnegWeights) {sources : Fin k → Fin n} {orders : Fin k → List (Fin n)}
    (hord : ∀ i v, v ∈ orders i) {i : Fin k} {st : CentroidState n k W}
    (hinv : CentroidInv G sources st) :
    CentroidInv G sources (stepCentroidExhaustive G orders i st) := by
  unfold stepCentroidExhaustive
  dsimp only
  cases ht : (st.runs i).terminated
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hpick : pickMin (orders i) (st.runs i).visited (st.runs i).distEst with
    | none => exact centroidInv_terminate_only hinv
    | some p =>
      rcases p with ⟨u, du⟩
      obtain ⟨hu_vis, hu_dist, hu_min⟩ := pickMin_eq_some (hord i) hpick
      exact centroidInv_extract_step hnn hinv hu_vis hu_dist hu_min false
  · simp only [↓reduceIte]; exact hinv

private theorem runsMeasure_stepCentroidExhaustive_lt {G : WeightedDigraph n W}
    {orders : Fin k → List (Fin n)} (hord : ∀ i v, v ∈ orders i) {i : Fin k}
    {st : CentroidState n k W} (hact : (st.runs i).terminated = false) :
    runsMeasure (stepCentroidExhaustive G orders i st).runs < runsMeasure st.runs := by
  unfold stepCentroidExhaustive
  dsimp only
  simp only [hact, Bool.false_eq_true, ↓reduceIte]
  cases hpick : pickMin (orders i) (st.runs i).visited (st.runs i).distEst with
  | none =>
    refine runsMeasure_update_lt st.runs i _ ?_
    simp only [hact, SingleState.visitedSet_withTerminated, Bool.false_eq_true, ↓reduceIte]
    omega
  | some p =>
    rcases p with ⟨u, du⟩
    obtain ⟨hu_vis, _, _⟩ := pickMin_eq_some (hord i) hpick
    have hu_notMem := (SingleState.notMem_visitedSet_iff _ u).mpr hu_vis
    have hcard_lt := SingleState.card_visitedSet_lt_of_notMem (st.runs i) hu_notMem
    refine runsMeasure_update_lt st.runs i _ ?_
    rw [SingleState.visitedSet_insert, Finset.card_insert_of_notMem hu_notMem, hact]
    simp only [Bool.false_eq_true, ↓reduceIte]
    omega

private theorem centroidExhaustive_term_unreachable [IsOrderedAddMonoid W]
    {G : WeightedDigraph n W} (hnn : G.HasNonnegWeights)
    {sources : Fin k → Fin n} {orders : Fin k → List (Fin n)}
    (hord : ∀ i v, v ∈ orders i) :
    ∀ (fuel : ℕ) (st : CentroidState n k W),
      CentroidInv G sources st →
      (∀ i : Fin k, (st.runs i).terminated = true →
        ∀ v : Fin n, (st.runs i).visited v = false → G.dist (sources i) v = ⊤) →
      ∀ i : Fin k,
        ((runCentroidAlternating (stepCentroidExhaustive G orders) fuel st).runs i).terminated =
          true →
        ∀ v : Fin n,
          ((runCentroidAlternating (stepCentroidExhaustive G orders) fuel st).runs i).visited v =
            false → G.dist (sources i) v = ⊤
  | 0, _, _, hunreach => hunreach
  | fuel + 1, st, hinv, hunreach => by
    unfold runCentroidAlternating
    cases hnext : nextActiveSource st.runs st.nextSource with
    | none => exact hunreach
    | some i =>
      have hinv' := (centroidInv_stepExhaustive hnn hord hinv (i := i)).withNextSource
        ((i.val + 1) % k)
      refine centroidExhaustive_term_unreachable hnn hord fuel _ hinv' ?_
      intro j hj v hv
      change ((stepCentroidExhaustive G orders i st).runs j).terminated = true at hj
      change ((stepCentroidExhaustive G orders i st).runs j).visited v = false at hv
      unfold stepCentroidExhaustive at hj hv
      dsimp only at hj hv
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

/-- **Exact optimality of exhaustive multi-source Dijkstra for the centroid
(Section 4.2, `main.tex:347-357`)**:
For any graph `G` with nonnegative weights in `W`, any nonempty family of distinct sources
(`Function.Injective sources`), and any complete vertex tie-breaking orders `orders`, `centroidAlgo`
terminates, computes `minSourceDistSum (Finset.univ.image sources)`, and returns an optimal
`S`-source centroid whenever any vertex is reachable from all sources. -/
theorem centroidAlgo_optimal [NeZero k] [IsOrderedAddMonoid W] (G : WeightedDigraph n W)
    (hnn : G.HasNonnegWeights) {sources : Fin k → Fin n} (hinj : Function.Injective sources)
    {orders : Fin k → List (Fin n)} (hord : ∀ i v, v ∈ orders i) :
    let res := centroidAlgo G sources orders
    (∀ i : Fin k, (res.runs i).terminated = true) ∧
      toWithTop res.minsum = G.minSourceDistSum (Finset.univ.image sources) ∧
      (res.best = none ↔ G.minSourceDistSum (Finset.univ.image sources) = ⊤) ∧
      (∀ b : Fin n, res.best = some b →
        b ∈ G.sourceCentroid (Finset.univ.image sources) ∧
          G.sourceDistSum (Finset.univ.image sources) b = toWithTop res.minsum) := by
  have hspec := runCentroidAlternating_spec
    (stepFn := stepCentroidExhaustive G orders)
    (fun i st hinv _ ↦ centroidInv_stepExhaustive hnn hord hinv)
    (fun i st hact ↦ runsMeasure_stepCentroidExhaustive_lt hord hact)
    (k * (n + 1)) (initCentroidState sources)
    (centroidInv_init hnn sources)
    (runsMeasure_init (W := W) sources).le
  obtain ⟨hinv, hterm⟩ := hspec
  change CentroidInv G sources (centroidAlgo G sources orders) at hinv
  change ∀ i : Fin k, ((centroidAlgo G sources orders).runs i).terminated = true at hterm
  have hunreach := centroidExhaustive_term_unreachable hnn hord (k * (n + 1))
    (initCentroidState sources) (centroidInv_init hnn sources)
    (fun j hj ↦ by simp [initCentroidState] at hj)
  change ∀ i : Fin k, ((centroidAlgo G sources orders).runs i).terminated = true →
    ∀ v : Fin n, ((centroidAlgo G sources orders).runs i).visited v = false →
      G.dist (sources i) v = ⊤ at hunreach
  have hle_all : ∀ v : Fin n,
      toWithTop (centroidAlgo G sources orders).minsum ≤
        G.sourceDistSum (Finset.univ.image sources) v := by
    intro v
    rw [← G.indexedDistSum_eq_sourceDistSum hinj v]
    by_cases hall : ∀ i : Fin k, ((centroidAlgo G sources orders).runs i).visited v = true
    · exact hinv.minsum_le_inter v hall
    · push Not at hall
      obtain ⟨i, hi⟩ := hall
      have htop : G.dist (sources i) v = ⊤ :=
        hunreach i (hterm i) v (Bool.eq_false_iff.mpr hi)
      have hle_sum : G.dist (sources i) v ≤ G.indexedDistSum sources v := by
        rw [G.indexedDistSum_eq_sourceDistSum hinj v]
        exact G.dist_le_sourceDistSum hnn (Finset.mem_image_of_mem sources (Finset.mem_univ i)) v
      rw [htop] at hle_sum
      exact le_top.trans hle_sum
  have hle_min : toWithTop (centroidAlgo G sources orders).minsum ≤
      G.minSourceDistSum (Finset.univ.image sources) :=
    (G.le_minSourceDistSum_iff _ _).mpr hle_all
  cases hb : (centroidAlgo G sources orders).best with
  | none =>
    obtain ⟨hm, _⟩ := hinv.best_none hb
    have hmin_top : G.minSourceDistSum (Finset.univ.image sources) = ⊤ :=
      top_unique (by simpa [hm] using hle_min)
    refine ⟨hterm, by simp [hm, hmin_top], ⟨fun _ ↦ hmin_top, fun _ ↦ hb⟩,
      fun _ h ↦ by simp [hb] at h⟩
  | some b =>
    obtain ⟨_, hsum, hfin⟩ := hinv.best_some b hb
    have hge_min : G.minSourceDistSum (Finset.univ.image sources) ≤
        toWithTop (centroidAlgo G sources orders).minsum := by
      rw [hsum, G.indexedDistSum_eq_sourceDistSum hinj b]
      exact G.minSourceDistSum_le_sourceDistSum _ b
    have hmin_eq : toWithTop (centroidAlgo G sources orders).minsum =
        G.minSourceDistSum (Finset.univ.image sources) :=
      le_antisymm hle_min hge_min
    have hmin_ne_top : G.minSourceDistSum (Finset.univ.image sources) ≠ ⊤ := by
      rw [← hmin_eq, toWithTop_ne_top_iff_isSome]
      exact hfin
    refine ⟨hterm, hmin_eq, ⟨fun h ↦ by simp [hb] at h, fun h ↦ absurd h hmin_ne_top⟩,
      fun b' hb' ↦ ?_⟩
    rw [hb] at hb'
    rcases Option.some.inj hb' with rfl
    have hsum' : G.sourceDistSum (Finset.univ.image sources) b =
        toWithTop (centroidAlgo G sources orders).minsum := by
      rw [← G.indexedDistSum_eq_sourceDistSum hinj b, hsum]
    exact ⟨by rw [G.mem_sourceCentroid_iff, hsum', hmin_eq], hsum'⟩

private theorem centroidInv_stepStopping [IsOrderedAddMonoid W] {G : WeightedDigraph n W}
    (hnn : G.HasNonnegWeights) {sources : Fin k → Fin n} {orders : Fin k → List (Fin n)}
    (hord : ∀ i v, v ∈ orders i) {i : Fin k} {st : CentroidState n k W}
    (hinv : CentroidInv G sources st) :
    CentroidInv G sources (stepCentroidStopping G orders i st) := by
  unfold stepCentroidStopping
  dsimp only
  cases ht : (st.runs i).terminated
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hpick : pickMin (orders i) (st.runs i).visited (st.runs i).distEst with
    | none => exact centroidInv_terminate_only hinv
    | some p =>
      rcases p with ⟨u, du⟩
      obtain ⟨hu_vis, hu_dist, hu_min⟩ := pickMin_eq_some (hord i) hpick
      exact centroidInv_extract_step hnn hinv hu_vis hu_dist hu_min _
  · simp only [↓reduceIte]; exact hinv

private theorem runsMeasure_stepCentroidStopping_lt {G : WeightedDigraph n W}
    {orders : Fin k → List (Fin n)} (hord : ∀ i v, v ∈ orders i) {i : Fin k}
    {st : CentroidState n k W} (hact : (st.runs i).terminated = false) :
    runsMeasure (stepCentroidStopping G orders i st).runs < runsMeasure st.runs := by
  unfold stepCentroidStopping
  dsimp only
  simp only [hact, Bool.false_eq_true, ↓reduceIte]
  cases hpick : pickMin (orders i) (st.runs i).visited (st.runs i).distEst with
  | none =>
    refine runsMeasure_update_lt st.runs i _ ?_
    simp only [hact, SingleState.visitedSet_withTerminated, Bool.false_eq_true, ↓reduceIte]
    omega
  | some p =>
    rcases p with ⟨u, du⟩
    obtain ⟨hu_vis, _, _⟩ := pickMin_eq_some (hord i) hpick
    have hu_notMem := (SingleState.notMem_visitedSet_iff _ u).mpr hu_vis
    have hcard_lt := SingleState.card_visitedSet_lt_of_notMem (st.runs i) hu_notMem
    refine runsMeasure_update_lt st.runs i _ ?_
    rw [SingleState.visitedSet_insert, Finset.card_insert_of_notMem hu_notMem, hact]
    simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> omega

/-- **Soundness of Algorithm 4 (`alg:centroidStoppingAlgorithm`, `main.tex:436-448`)**:
For any graph `G` with nonnegative weights in `W`, Algorithm 4 terminates in at most `k * (n + 1)`
rounds, never underestimates the optimal `S`-source distance sum, evaluates the returned vertex's
exact distance sum, and attains the minimum distance sum over all discovered intersection vertices
(a relative minimum, `main.tex:433, 492`). -/
theorem centroidStoppingAlgo_sound [NeZero k] [IsOrderedAddMonoid W] (G : WeightedDigraph n W)
    (hnn : G.HasNonnegWeights) {sources : Fin k → Fin n} (hinj : Function.Injective sources)
    {orders : Fin k → List (Fin n)} (hord : ∀ i v, v ∈ orders i) :
    let res := centroidStoppingAlgo G sources orders
    (∀ i : Fin k, (res.runs i).terminated = true) ∧
      G.minSourceDistSum (Finset.univ.image sources) ≤ toWithTop res.minsum ∧
      (∀ b : Fin n, res.best = some b →
        G.sourceDistSum (Finset.univ.image sources) b = toWithTop res.minsum) ∧
      (∀ v : Fin n, (∀ i : Fin k, (res.runs i).visited v = true) →
        toWithTop res.minsum ≤ G.sourceDistSum (Finset.univ.image sources) v) := by
  have hspec := runCentroidAlternating_spec
    (stepFn := stepCentroidStopping G orders)
    (fun i st hinv _ ↦ centroidInv_stepStopping hnn hord hinv)
    (fun i st hact ↦ runsMeasure_stepCentroidStopping_lt hord hact)
    (k * (n + 1)) (initCentroidState sources)
    (centroidInv_init hnn sources)
    (runsMeasure_init (W := W) sources).le
  obtain ⟨hinv, hterm⟩ := hspec
  change CentroidInv G sources (centroidStoppingAlgo G sources orders) at hinv
  change ∀ i : Fin k, ((centroidStoppingAlgo G sources orders).runs i).terminated = true at hterm
  refine ⟨hterm, ?_, ?_, ?_⟩
  · cases hb : (centroidStoppingAlgo G sources orders).best with
    | none =>
      obtain ⟨hm, _⟩ := hinv.best_none hb
      simp [hm]
    | some b =>
      obtain ⟨_, hsum, _⟩ := hinv.best_some b hb
      rw [hsum, G.indexedDistSum_eq_sourceDistSum hinj b]
      exact G.minSourceDistSum_le_sourceDistSum _ b
  · intro b hb
    obtain ⟨_, hsum, _⟩ := hinv.best_some b hb
    rw [← G.indexedDistSum_eq_sourceDistSum hinj b, hsum]
  · intro v hall
    rw [← G.indexedDistSum_eq_sourceDistSum hinj v]
    exact hinv.minsum_le_inter v hall

/-- **Per-source exploration savings of Algorithm 4**: Algorithm 4 never explores more vertices
from any source `i` than exhaustive `centroidAlgo`. -/
theorem centroidStoppingAlgo_extractions_le [NeZero k] [IsOrderedAddMonoid W]
    (G : WeightedDigraph n W) (hnn : G.HasNonnegWeights) (sources : Fin k → Fin n)
    {orders orders' : Fin k → List (Fin n)}
    (hord : ∀ i v, v ∈ orders i) (hord' : ∀ i v, v ∈ orders' i) (i : Fin k) :
    ((centroidStoppingAlgo G sources orders).runs i).extractions ≤
      ((centroidAlgo G sources orders').runs i).extractions := by
  have hspec4 := runCentroidAlternating_spec
    (stepFn := stepCentroidStopping G orders)
    (fun j st hinv _ ↦ centroidInv_stepStopping hnn hord hinv)
    (fun j st hact ↦ runsMeasure_stepCentroidStopping_lt hord hact)
    (k * (n + 1)) (initCentroidState sources)
    (centroidInv_init hnn sources)
    (runsMeasure_init (W := W) sources).le
  have hspec2 := runCentroidAlternating_spec
    (stepFn := stepCentroidExhaustive G orders')
    (fun j st hinv _ ↦ centroidInv_stepExhaustive hnn hord' hinv)
    (fun j st hact ↦ runsMeasure_stepCentroidExhaustive_lt hord' hact)
    (k * (n + 1)) (initCentroidState sources)
    (centroidInv_init hnn sources)
    (runsMeasure_init (W := W) sources).le
  have hunreach := centroidExhaustive_term_unreachable hnn hord' (k * (n + 1))
    (initCentroidState sources) (centroidInv_init hnn sources)
    (fun j hj ↦ by simp [initCentroidState] at hj) i (hspec2.2 i)
  rw [centroidStoppingAlgo, centroidAlgo, hspec4.1.extractions_eq i, hspec2.1.extractions_eq i]
  refine Finset.card_le_card fun v hv ↦ ?_
  have hv_true : ((runCentroidAlternating (stepCentroidStopping G orders) (k * (n + 1))
      (initCentroidState sources)).runs i).visited v = true :=
    (SingleState.mem_visitedSet_iff _ v).mp hv
  have hfin : G.dist (sources i) v ≠ ⊤ := by
    rw [← inv_eq_dist_of_mem (hspec4.1.dijkstra i) hv, toWithTop_ne_top_iff_isSome]
    exact hspec4.1.visited_fin i v hv_true
  rw [SingleState.mem_visitedSet_iff]
  by_contra hnot
  exact hfin (hunreach v (Bool.eq_false_iff.mpr hnot))

end CentroidProofs

/-! ### Suboptimality Counterexample for Algorithm 4 (`main.tex:492`, Figure 9) -/

/-- Explicit 6-vertex undirected positive-weight graph witnessing the suboptimality of
Algorithm 4 (`main.tex:492`, Figure 9): sources are vertices `0` and `1`; edges are
`{0,5}:1, {1,5}:10` (sum `11` at node `5`), `{0,4}:6, {1,4}:8` (sum `14`),
`{0,3}:7, {1,3}:6` (sum `13` at node `3`), `{0,2}:8, {1,2}:7` (sum `15`). -/
@[expose] def centroidCounterexampleGraph : WeightedDigraph 6 ℕ where
  weight u v :=
    match u.val, v.val with
    | 0, 5 | 5, 0 => some 1
    | 1, 5 | 5, 1 => some 10
    | 0, 4 | 4, 0 => some 6
    | 1, 4 | 4, 1 => some 8
    | 0, 3 | 3, 0 => some 7
    | 1, 3 | 3, 1 => some 6
    | 0, 2 | 2, 0 => some 8
    | 1, 2 | 2, 1 => some 7
    | _, _ => none

/-- Sources `(0, 1)` for `centroidCounterexampleGraph`. -/
@[expose] def centroidCounterexampleSources : Fin 2 → Fin 6
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1

theorem centroidCounterexampleGraph_isSymmetric : centroidCounterexampleGraph.IsSymmetric := by
  rw [WeightedDigraph.isSymmetric_iff]
  intro u v
  fin_cases u <;> fin_cases v <;> rfl

theorem centroidCounterexampleGraph_hasPosWeights :
    centroidCounterexampleGraph.HasPosWeights := by
  rw [WeightedDigraph.hasPosWeights_iff]
  intro u v c h
  fin_cases u <;> fin_cases v <;> simp [centroidCounterexampleGraph] at h <;> omega

theorem centroidCounterexampleSources_injective :
    Function.Injective centroidCounterexampleSources := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp [centroidCounterexampleSources] at hab ⊢

/-- **Suboptimality of Algorithm 4 (`main.tex:122, 433, 492`, Figure 9)**:
On the undirected positive-weight graph `centroidCounterexampleGraph` with sources `{0, 1}`,
Algorithm 4 terminates at vertex `3` with distance sum `13`, whereas the optimal `S`-source
centroid sum is `11` (achieved at vertex `5`); thus the vertex returned by Algorithm 4 is not
an `S`-source centroid. -/
theorem centroidStoppingAlgo_suboptimal :
    let S := Finset.univ.image centroidCounterexampleSources
    let res := centroidStoppingAlgo centroidCounterexampleGraph centroidCounterexampleSources
    res.best = some 3 ∧ res.minsum = some 13 ∧
      centroidCounterexampleGraph.minSourceDistSum S = 11 ∧
      centroidCounterexampleGraph.sourceDistSum S 5 = 11 ∧
      (3 : Fin 6) ∉ centroidCounterexampleGraph.sourceCentroid S := by
  have hord : ∀ (i : Fin 2) (v : Fin 6), v ∈ List.finRange 6 := fun _ v ↦ List.mem_finRange v
  have hexh := centroidAlgo_optimal centroidCounterexampleGraph
    (WeightedDigraph.hasNonnegWeights_nat _) centroidCounterexampleSources_injective hord
  have hstop_best :
      (centroidStoppingAlgo centroidCounterexampleGraph centroidCounterexampleSources).best =
        some 3 := by
    decide
  have hstop_sum :
      (centroidStoppingAlgo centroidCounterexampleGraph centroidCounterexampleSources).minsum =
        some 13 := by
    decide
  have hexh_sum :
      (centroidAlgo centroidCounterexampleGraph centroidCounterexampleSources).minsum =
        some 11 := by
    decide
  have hexh_best :
      (centroidAlgo centroidCounterexampleGraph centroidCounterexampleSources).best =
        some 5 := by
    decide
  have hmin_eq :
      centroidCounterexampleGraph.minSourceDistSum
        (Finset.univ.image centroidCounterexampleSources) = 11 := by
    rw [← hexh.2.1, hexh_sum]
    rfl
  have h5_eq :
      centroidCounterexampleGraph.sourceDistSum
        (Finset.univ.image centroidCounterexampleSources) 5 = 11 := by
    rw [(hexh.2.2.2 5 hexh_best).2, hexh_sum]
    rfl
  have hsound := centroidStoppingAlgo_sound centroidCounterexampleGraph
    (WeightedDigraph.hasNonnegWeights_nat _) centroidCounterexampleSources_injective hord
  have h3_eq :
      centroidCounterexampleGraph.sourceDistSum
        (Finset.univ.image centroidCounterexampleSources) 3 = 13 := by
    rw [hsound.2.2.1 3 hstop_best, hstop_sum]
    rfl
  refine ⟨hstop_best, hstop_sum, hmin_eq, h5_eq, ?_⟩
  rw [WeightedDigraph.mem_sourceCentroid_iff, h3_eq, hmin_eq]
  decide

end Papers.arxiv_2408_13688
