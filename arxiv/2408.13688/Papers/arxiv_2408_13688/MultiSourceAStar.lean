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
# Multi-Source A* Algorithm and Early-Termination Suboptimality

This module formalizes the multi-source A* framework of Matthew Chou, *"Finding the Center and
Centroid of a Graph with Multiple Sources"* (`arXiv:2408.13688`), Sections 2.3 and 5.3:

* **Cost function and max-source heuristic (`main.tex:499-508`, Eqs. (3)–(4))**:
  `f(v) = g(v) + h(v)` with `h(v) = max_{s ∈ S} d_est(v, s)`, where `d_est` is an admissible
  (lower-bound) distance estimate.
* **Reduction to Dijkstra (`main.tex:497`)**: when `h ≡ 0`, multi-source A* reduces identically
  to Algorithm 2 (`centerAlgo`).
* **Exactness for consistent heuristics (`main.tex:497`)**: whenever `h` is consistent
  (`h(u) ≤ w(u, v) + h(v)` for every edge `u → v`), A* preserves
  `Cslib.Algorithms.Dijkstra.Instance.Inv` and computes exact shortest-path distances, so
  exhaustive multi-source A* finds the exact `S`-source center.
* **Non-optimality of Algorithm 3's early stopping under A* (`main.tex:510`)**: explicit
  5-vertex undirected positive-weight graph with an admissible and consistent `maxSourceHeuristic`
  showing that A* does not necessarily extract vertices in non-decreasing `g`-order and that
  combining A* with the Algorithm 3 stopping criterion (`g(u) > minimax`) can terminate with a
  strictly suboptimal center (`6 > 5`).

## Main definitions

* `Papers.arxiv_2408_13688.astarCost`: A* priority key `f(v) = g(v) + h(v)` (Eq. (3)).
* `Papers.arxiv_2408_13688.maxSourceHeuristic`: `h(v) = max_{s ∈ S} est v s` (Eq. (4)).
* `Papers.arxiv_2408_13688.IsAdmissibleEst`,
  `Papers.arxiv_2408_13688.IsConsistentHeuristic`: admissibility and consistency predicates.
* `Papers.arxiv_2408_13688.astarCenterAlgo`: exhaustive alternating multi-source A* for center.
* `Papers.arxiv_2408_13688.astarCenterStoppingAlgo`: alternating multi-source A* with
  Algorithm 3's stopping check (`g(u) > minimax`).

## Main results

* `Papers.arxiv_2408_13688.maxSourceHeuristic_admissible`: admissibility of Eq. (4).
* `Papers.arxiv_2408_13688.maxSourceHeuristic_consistent`: consistency of Eq. (4) from
  per-source triangle bounds.
* `Papers.arxiv_2408_13688.astarCenterAlgo_zero_eq_centerAlgo`: zero-heuristic A* equals
  Algorithm 2 (`main.tex:497`).
* `Papers.arxiv_2408_13688.astarCenterAlgo_optimal`: exact optimality of exhaustive
  multi-source A* under any consistent heuristic.
* `Papers.arxiv_2408_13688.astar_early_termination_suboptimal`: formal proof that A* with
  Algorithm 3's stopping condition can fail to find the optimal center (`main.tex:510`).
-/

public section

namespace Papers.arxiv_2408_13688

open Cslib.Algorithms.Dijkstra

/-! ### Cost Function, Max-Source Heuristic, Admissibility, and Consistency (Eqs. (3)–(4)) -/

/-- The A* priority cost function `f(v) = g(v) + h(v)` (`main.tex:500`, Eq. (3)), where
`g(v) = none` (`∞`) gives `f(v) = none`. -/
@[expose] def astarCost {n : ℕ} (g : Fin n → Option ℕ) (h : Fin n → ℕ) (v : Fin n) : Option ℕ :=
  optAdd (g v) (some (h v))

theorem toENat_astarCost {n : ℕ} (g : Fin n → Option ℕ) (h : Fin n → ℕ) (v : Fin n) :
    toENat (astarCost g h v) = toENat (g v) + (h v : ℕ∞) := by
  rw [astarCost, toENat_optAdd, toENat_some]

theorem astarCost_zero {n : ℕ} (g : Fin n → Option ℕ) (v : Fin n) :
    astarCost g (fun _ ↦ 0) v = g v := by
  rw [astarCost, optAdd_some_zero]

/-- The paper's max-source heuristic `h(v) = max_{s ∈ S} est(v, s)` (`main.tex:504`, Eq. (4)). -/
@[expose] def maxSourceHeuristic {n : ℕ} (est : Fin n → Fin n → ℕ) (S : Finset (Fin n))
    (v : Fin n) : ℕ :=
  S.sup fun s ↦ est v s

/-- A pairwise distance estimate `est` is admissible on `S` if it never overestimates the actual
shortest-path distance (`main.tex:508`). -/
def IsAdmissibleEst {n : ℕ} (G : WeightedDigraph n) (S : Finset (Fin n))
    (est : Fin n → Fin n → ℕ) : Prop :=
  ∀ v : Fin n, ∀ s ∈ S, (est v s : ℕ∞) ≤ G.dist s v

/-- Characterization of `IsAdmissibleEst`. -/
theorem isAdmissibleEst_iff {n : ℕ} (G : WeightedDigraph n) (S : Finset (Fin n))
    (est : Fin n → Fin n → ℕ) :
    IsAdmissibleEst G S est ↔ ∀ v : Fin n, ∀ s ∈ S, (est v s : ℕ∞) ≤ G.dist s v :=
  Iff.rfl

/-- Consistency (monotonicity) of an A* heuristic `h`: along every directed edge `u → v` of
weight `c`, `h(u) ≤ c + h(v)`. -/
def IsConsistentHeuristic {n : ℕ} (G : WeightedDigraph n) (h : Fin n → ℕ) : Prop :=
  ∀ u v : Fin n, ∀ c : ℕ, G.weight u v = some c → h u ≤ c + h v

/-- Characterization of `IsConsistentHeuristic`. -/
theorem isConsistentHeuristic_iff {n : ℕ} (G : WeightedDigraph n) (h : Fin n → ℕ) :
    IsConsistentHeuristic G h ↔ ∀ u v : Fin n, ∀ c : ℕ, G.weight u v = some c → h u ≤ c + h v :=
  Iff.rfl

/-- The zero heuristic is always consistent. -/
theorem isConsistentHeuristic_zero {n : ℕ} (G : WeightedDigraph n) :
    IsConsistentHeuristic G (fun _ ↦ 0) :=
  fun _ _ _ _ ↦ Nat.zero_le _

/-- If `est` is admissible on `S`, then `maxSourceHeuristic est S v` never exceeds the
`S`-source eccentricity `G.sourceEccent S v` (`main.tex:508`). -/
theorem maxSourceHeuristic_admissible {n : ℕ} {G : WeightedDigraph n} {S : Finset (Fin n)}
    {est : Fin n → Fin n → ℕ} (hadm : IsAdmissibleEst G S est) (v : Fin n) :
    (maxSourceHeuristic est S v : ℕ∞) ≤ G.sourceEccent S v := by
  have hcast : ((S.sup fun s ↦ est v s : ℕ) : ℕ∞) = S.sup fun s ↦ (est v s : ℕ∞) := by
    refine Finset.apply_sup_eq_sup_comp (Nat.cast (R := ℕ∞)) (fun a b ↦ Nat.mono_cast.map_max) ?_
    rfl
  rw [maxSourceHeuristic, hcast]
  refine Finset.sup_le fun s hs ↦ (hadm v s hs).trans (G.dist_le_sourceEccent hs v)

/-- If every single-source estimate satisfies the edge triangle inequality `est u s ≤ c + est v s`,
then `maxSourceHeuristic est S` is a consistent A* heuristic. -/
theorem maxSourceHeuristic_consistent {n : ℕ} {G : WeightedDigraph n} {S : Finset (Fin n)}
    {est : Fin n → Fin n → ℕ}
    (htri : ∀ u v : Fin n, ∀ c : ℕ, G.weight u v = some c →
      ∀ s ∈ S, est u s ≤ c + est v s) :
    IsConsistentHeuristic G (maxSourceHeuristic est S) := by
  intro u v c he
  refine Finset.sup_le fun s hs ↦ ?_
  exact (htri u v c he s hs).trans (Nat.add_le_add_left (Finset.le_sup (f := fun t ↦ est v t) hs) c)

/-! ### A* Cut Lemma and Preservation of Dijkstra's Invariant -/

private def astarOfVertex {I : Instance} (v : I.Vertex) : Fin I.n := v

private def astarToVertex (I : Instance) (v : Fin I.n) : I.Vertex := v

private theorem astar_inv_cut {n : ℕ} {G : WeightedDigraph n} {s : Fin n}
    {S : Finset (Fin n)} {D : Fin n → ℕ∞} {h : Fin n → ℕ}
    (hinv : (G.toDijkstraInstance s).Inv S D) (hcons : IsConsistentHeuristic G h) :
    ∀ {v : (G.toDijkstraInstance s).Vertex}
      (p : Quiver.Path (V := (G.toDijkstraInstance s).Vertex)
        (astarToVertex (G.toDijkstraInstance s) s) v),
      astarOfVertex v ∉ S →
      ∃ x ∉ S, D x + (h x : ℕ∞) ≤
        p.addWeight (G.toDijkstraInstance s).arrowWeight + (h (astarOfVertex v) : ℕ∞)
  | _, .nil, hv => by
    refine ⟨s, hv, ?_⟩
    rw [Quiver.Path.addWeight_nil (V := (G.toDijkstraInstance s).Vertex)]
    exact add_le_add hinv.source.le le_rfl
  | w, @Quiver.Path.cons _ _ _ b _ p e, hv => by
    rw [Quiver.Path.addWeight_cons (V := (G.toDijkstraInstance s).Vertex)]
    by_cases hb : astarOfVertex b ∈ S
    · refine ⟨astarOfVertex w, hv, ?_⟩
      have hdist_p : G.dist s (astarOfVertex b) ≤
          p.addWeight (G.toDijkstraInstance s).arrowWeight := by
        rw [← G.dist_toDijkstraInstance s s (astarOfVertex b)]
        exact iInf_le _ p
      have hrel := hinv.relaxed (astarOfVertex b) hb (astarOfVertex w) hv _ e.property
      have hdb : D (astarOfVertex b) = G.dist s (astarOfVertex b) :=
        inv_eq_dist_of_mem hinv hb
      calc
        D (astarOfVertex w) + (h (astarOfVertex w) : ℕ∞)
          ≤ (D (astarOfVertex b) + (e.1 : ℕ∞)) + (h (astarOfVertex w) : ℕ∞) :=
            add_le_add hrel le_rfl
        _ = (G.dist s (astarOfVertex b) + (G.toDijkstraInstance s).arrowWeight e) +
              (h (astarOfVertex w) : ℕ∞) := by
            rw [hdb]; rfl
        _ ≤ (p.addWeight (G.toDijkstraInstance s).arrowWeight +
              (G.toDijkstraInstance s).arrowWeight e) + (h (astarOfVertex w) : ℕ∞) :=
            add_le_add (add_le_add hdist_p le_rfl) le_rfl
    · obtain ⟨x, hx, hxp⟩ := astar_inv_cut hinv hcons p hb
      have hce : (h (astarOfVertex b) : ℕ∞) ≤ (e.1 : ℕ∞) + (h (astarOfVertex w) : ℕ∞) := by
        exact_mod_cast hcons (astarOfVertex b) (astarOfVertex w) e.1 e.property
      refine ⟨x, hx, hxp.trans ?_⟩
      calc
        p.addWeight (G.toDijkstraInstance s).arrowWeight + (h (astarOfVertex b) : ℕ∞)
          ≤ p.addWeight (G.toDijkstraInstance s).arrowWeight +
              ((e.1 : ℕ∞) + (h (astarOfVertex w) : ℕ∞)) :=
            add_le_add le_rfl hce
        _ = (p.addWeight (G.toDijkstraInstance s).arrowWeight +
              (G.toDijkstraInstance s).arrowWeight e) + (h (astarOfVertex w) : ℕ∞) := by
            rw [add_assoc]; rfl

/-- **Exactness of A* extraction under a consistent heuristic**: if `u ∉ S` minimizes `D u + h u`
among unvisited vertices, then `D u = G.dist s u`. -/
theorem astar_inv_exact_of_min {n : ℕ} {G : WeightedDigraph n} {s : Fin n}
    {S : Finset (Fin n)} {D : Fin n → ℕ∞} {h : Fin n → ℕ}
    (hinv : (G.toDijkstraInstance s).Inv S D) (hcons : IsConsistentHeuristic G h)
    {u : Fin n} (hu : u ∉ S)
    (hmin : ∀ x ∉ S, D u + (h u : ℕ∞) ≤ D x + (h x : ℕ∞)) :
    D u = G.dist s u := by
  have hle_dist : G.dist s u ≤ D u := by
    rw [← G.dist_toDijkstraInstance s s u]
    exact hinv.dist_le u
  refine le_antisymm ?_ hle_dist
  have hadd : D u + (h u : ℕ∞) ≤ G.dist s u + (h u : ℕ∞) := by
    rw [← G.dist_toDijkstraInstance s s u]
    unfold Instance.dist
    rw [ENat.iInf_add]
    refine le_iInf fun p ↦ ?_
    obtain ⟨x, hx, hxp⟩ := astar_inv_cut hinv hcons p hu
    exact (hmin x hx).trans hxp
  exact (WithTop.add_le_add_iff_right (ENat.natCast_ne_top (h u))).mp hadd

/-- **A* invariant step**: extracting a minimum-`f` unvisited vertex `u` with finite `g(u) = du`
and relaxing its neighbors preserves `Cslib.Algorithms.Dijkstra.Instance.Inv`. -/
theorem astar_step_inv {n : ℕ} {G : WeightedDigraph n} {s : Fin n} {run : SingleState n}
    {h : Fin n → ℕ}
    (hinv : (G.toDijkstraInstance s).Inv run.visitedSet (fun v ↦ toENat (run.distEst v)))
    (hcons : IsConsistentHeuristic G h)
    {u : Fin n} {du : ℕ} (hu : u ∉ run.visitedSet) (hdu : run.distEst u = some du)
    (hmin : ∀ x ∉ run.visitedSet,
      toENat (run.distEst u) + (h u : ℕ∞) ≤ toENat (run.distEst x) + (h x : ℕ∞)) :
    (G.toDijkstraInstance s).Inv (insert u run.visitedSet)
      (fun v ↦ toENat (relaxSingle G run.distEst u du v)) := by
  have hexact : toENat (run.distEst u) = G.dist s u :=
    astar_inv_exact_of_min hinv hcons hu hmin
  have hfin : toENat (run.distEst u) ≠ ⊤ := by simp [hdu]
  have hrelax_le : ∀ v : Fin n,
      toENat (relaxSingle G run.distEst u du v) ≤ toENat (run.distEst v) := fun v ↦
    toENat_relaxSingle_le G run.distEst u du v
  have hlower : ∀ v : Fin n, G.dist s v ≤ toENat (relaxSingle G run.distEst u du v) := by
    intro v
    cases he : G.weight u v with
    | none =>
      rw [relaxSingle_of_none G run.distEst du he, ← G.dist_toDijkstraInstance s s v]
      exact hinv.dist_le v
    | some c =>
      rw [relaxSingle_of_some G run.distEst du c he, toENat_optMin, toENat_some, Nat.cast_add]
      refine le_min ?_ ?_
      · rw [← G.dist_toDijkstraInstance s s v]
        exact hinv.dist_le v
      · have he' := G.dist_le_add_edge (s := s) he
        rw [← hexact, hdu, toENat_some] at he'
        exact he'
  have hold : ∀ a ∈ run.visitedSet,
      toENat (relaxSingle G run.distEst u du a) = toENat (run.distEst a) := fun a ha ↦
    le_antisymm (hrelax_le a) ((inv_eq_dist_of_mem hinv ha).symm ▸ hlower a)
  have hself : toENat (relaxSingle G run.distEst u du u) = toENat (run.distEst u) :=
    le_antisymm (hrelax_le u) (hexact.symm ▸ hlower u)
  have hcard : run.visitedSet.card * (G.toDijkstraInstance s).maxWeight ≤
      (insert u run.visitedSet).card * (G.toDijkstraInstance s).maxWeight :=
    Nat.mul_le_mul_right _ (Finset.card_le_card (Finset.subset_insert _ _))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact le_antisymm ((hrelax_le s).trans hinv.source.le) zero_le
  · intro v
    exact (G.dist_toDijkstraInstance s s v).symm ▸ hlower v
  · intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact (hself.trans hexact).trans (G.dist_toDijkstraInstance s s a).symm
    · exact ((hold a ha).trans (inv_eq_dist_of_mem hinv ha)).trans
        (G.dist_toDijkstraInstance s s a).symm
  · intro a ha b hb c he
    rcases Finset.mem_insert.mp ha with rfl | ha
    · rw [hself]
      have he' : G.weight a b = some c := he
      rw [relaxSingle_of_some G run.distEst du c he', toENat_optMin, toENat_some,
        Nat.cast_add, hdu, toENat_some]
      exact min_le_right _ _
    · rw [hold a ha]
      exact (hrelax_le b).trans
        (hinv.relaxed a ha b (fun hbS ↦ hb (Finset.mem_insert_of_mem hbS)) c he)
  · intro v hv
    by_cases hd : toENat (run.distEst v) = ⊤
    · cases he : G.weight u v with
      | none =>
        rw [relaxSingle_of_none G run.distEst du he] at hv
        exact absurd hd hv
      | some c =>
        have hc : (c : ℕ∞) ≤ ((G.toDijkstraInstance s).maxWeight : ℕ∞) := by
          exact_mod_cast (G.toDijkstraInstance s).le_maxWeight he
        rw [relaxSingle_of_some G run.distEst du c he, toENat_optMin, toENat_some, Nat.cast_add]
        calc
          min (toENat (run.distEst v)) ((du : ℕ∞) + (c : ℕ∞))
            ≤ (du : ℕ∞) + (c : ℕ∞) := min_le_right _ _
          _ = toENat (run.distEst u) + (c : ℕ∞) := by rw [hdu, toENat_some]
          _ ≤ ((run.visitedSet.card * (G.toDijkstraInstance s).maxWeight : ℕ) : ℕ∞) +
                ((G.toDijkstraInstance s).maxWeight : ℕ∞) :=
              add_le_add (hinv.bound u hfin) hc
          _ = (((insert u run.visitedSet).card *
                (G.toDijkstraInstance s).maxWeight : ℕ) : ℕ∞) := by
              rw [Finset.card_insert_of_notMem hu, Nat.add_mul, Nat.one_mul, Nat.cast_add]
    · exact (hrelax_le v).trans ((hinv.bound v hd).trans (by exact_mod_cast hcard))

/-! ### Multi-Source A* Center Algorithms (Section 5.3) -/

/-- One single-source step of exhaustive alternating multi-source A* (`main.tex:497`). -/
@[expose] def stepAStarCenter {n k : ℕ} (G : WeightedDigraph n) (h : Fin n → ℕ)
    (orders : Fin k → List (Fin n)) (i : Fin k) (st : CenterState n k) : CenterState n k :=
  let run := st.runs i
  if run.terminated then st
  else
    match pickMinBy (orders i) run.visited (astarCost run.distEst h) with
    | none =>
      { st with runs := Function.update st.runs i { run with terminated := true } }
    | some (u, _) =>
      match run.distEst u with
      | none =>
        { st with runs := Function.update st.runs i { run with terminated := true } }
      | some du =>
        let run' : SingleState n :=
          { visited := fun v ↦ if v = u then true else run.visited v
            distEst := relaxSingle G run.distEst u du
            terminated := false
            extractions := run.extractions + 1 }
        let runs' := Function.update st.runs i run'
        let pair := updateCenterBest runs' u st.minimax st.best
        { runs := runs', minimax := pair.1, best := pair.2, nextSource := st.nextSource }

/-- One single-source step of alternating multi-source A* combined with Algorithm 3's early
stopping condition (`g(u) > minimax`, `main.tex:510`). -/
@[expose] def stepAStarCenterStopping {n k : ℕ} (G : WeightedDigraph n) (h : Fin n → ℕ)
    (orders : Fin k → List (Fin n)) (i : Fin k) (st : CenterState n k) : CenterState n k :=
  let run := st.runs i
  if run.terminated then st
  else
    match pickMinBy (orders i) run.visited (astarCost run.distEst h) with
    | none =>
      { st with runs := Function.update st.runs i { run with terminated := true } }
    | some (u, _) =>
      match run.distEst u with
      | none =>
        { st with runs := Function.update st.runs i { run with terminated := true } }
      | some du =>
        let runMid : SingleState n :=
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

/-- Exhaustive alternating multi-source A* for finding the `S`-source center (`main.tex:497`). -/
@[expose] def astarCenterAlgo {n k : ℕ} (G : WeightedDigraph n) (h : Fin n → ℕ)
    (sources : Fin k → Fin n)
    (orders : Fin k → List (Fin n) := fun _ ↦ List.finRange n) : CenterState n k :=
  runAlternating (stepAStarCenter G h orders) (k * (n + 1)) (initCenterState sources)

/-- Alternating multi-source A* combined with Algorithm 3's early-termination heuristic
(`main.tex:510`). -/
@[expose] def astarCenterStoppingAlgo {n k : ℕ} (G : WeightedDigraph n) (h : Fin n → ℕ)
    (sources : Fin k → Fin n)
    (orders : Fin k → List (Fin n) := fun _ ↦ List.finRange n) : CenterState n k :=
  runAlternating (stepAStarCenterStopping G h orders) (k * (n + 1)) (initCenterState sources)

/-- **Zero-heuristic reduction to Dijkstra (`main.tex:497`)**: when `h ≡ 0`, one step of
multi-source A* is identical to one step of Algorithm 2 (`stepCenterExhaustive`). -/
theorem stepAStarCenter_zero_eq {n k : ℕ} (G : WeightedDigraph n)
    (orders : Fin k → List (Fin n)) (i : Fin k) (st : CenterState n k) :
    stepAStarCenter G (fun _ ↦ 0) orders i st = stepCenterExhaustive G orders i st := by
  unfold stepAStarCenter
  dsimp only
  have hcost : astarCost (st.runs i).distEst (fun _ ↦ 0) = (st.runs i).distEst :=
    funext fun v ↦ astarCost_zero _ v
  cases ht : (st.runs i).terminated
  · simp only [Bool.false_eq_true, ↓reduceIte, hcost]
    cases hpick : pickMinBy (orders i) (st.runs i).visited (st.runs i).distEst with
    | none =>
      exact (stepCenterExhaustive_of_pickMin_none G orders ht hpick).symm
    | some p =>
      rcases p with ⟨u, du⟩
      have hdist : (st.runs i).distEst u = some du := pickMinBy_key_eq hpick
      simp only [hdist]
      exact (stepCenterExhaustive_of_pickMin_some G orders ht hpick).symm
  · simp only [↓reduceIte]
    exact (stepCenterExhaustive_of_terminated G orders ht).symm

/-- **A* without a heuristic equals Algorithm 2 (`main.tex:497`)**:
`astarCenterAlgo G (fun _ ↦ 0) sources orders = centerAlgo G sources orders`. -/
theorem astarCenterAlgo_zero_eq_centerAlgo {n k : ℕ} (G : WeightedDigraph n)
    (sources : Fin k → Fin n) (orders : Fin k → List (Fin n)) :
    astarCenterAlgo G (fun _ ↦ 0) sources orders = centerAlgo G sources orders :=
  centerAlgo_eq_of_step_eq G sources orders (stepAStarCenter_zero_eq G orders)

private theorem centerStoppingInv_stepAStarCenter {n k : ℕ} {G : WeightedDigraph n}
    {h : Fin n → ℕ} (hcons : IsConsistentHeuristic G h)
    {sources : Fin k → Fin n} {orders : Fin k → List (Fin n)}
    (hord : ∀ i v, v ∈ orders i) {i : Fin k} {st : CenterState n k}
    (hinv : CenterStoppingInv G sources st) :
    CenterStoppingInv G sources (stepAStarCenter G h orders i st) := by
  unfold stepAStarCenter
  dsimp only
  cases ht : (st.runs i).terminated
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hpick : pickMinBy (orders i) (st.runs i).visited (astarCost (st.runs i).distEst h) with
    | none =>
      have hdone : ∀ x ∉ (st.runs i).visitedSet, toENat ((st.runs i).distEst x) = ⊤ := by
        intro x hx
        have hcost_none := pickMinBy_eq_none (hord i) hpick x
          ((SingleState.notMem_visitedSet_iff _ x).mp hx)
        cases hdx : (st.runs i).distEst x with
        | none => rfl
        | some d =>
          rw [astarCost, hdx, optAdd_some_some] at hcost_none
          simp at hcost_none
      refine centerStoppingInv_terminate_only hinv fun v hv ↦ Or.inr ?_
      rw [← inv_eq_dist_of_done (hinv.dijkstra i) hdone v,
        hdone v ((SingleState.notMem_visitedSet_iff _ v).mpr hv)]
    | some p =>
      rcases p with ⟨u, fu⟩
      dsimp only
      obtain ⟨hu_vis, hu_cost, hu_min⟩ := pickMinBy_eq_some (hord i) hpick
      cases hdu : (st.runs i).distEst u with
      | none =>
        rw [astarCost, hdu, optAdd_none_left] at hu_cost
        simp at hu_cost
      | some du =>
        dsimp only
        have hu_notMem : u ∉ (st.runs i).visitedSet :=
          (SingleState.notMem_visitedSet_iff _ u).mpr hu_vis
        have hmin_set : ∀ x ∉ (st.runs i).visitedSet,
            toENat ((st.runs i).distEst u) + (h u : ℕ∞) ≤
              toENat ((st.runs i).distEst x) + (h x : ℕ∞) := fun x hx ↦ by
          have h1 := hu_min x ((SingleState.notMem_visitedSet_iff _ x).mp hx)
          simpa only [toENat_astarCost] using h1
        exact centerStoppingInv_after_extract hinv hu_vis hdu
          (astar_inv_exact_of_min (hinv.dijkstra i) hcons hu_notMem hmin_set)
          (astar_step_inv (hinv.dijkstra i) hcons hu_notMem hdu hmin_set)
          false (fun hf ↦ by simp at hf)
  · simp only [↓reduceIte]
    exact hinv

private theorem runsMeasure_stepAStarCenter_lt {n k : ℕ} {G : WeightedDigraph n} {h : Fin n → ℕ}
    {orders : Fin k → List (Fin n)} (hord : ∀ i v, v ∈ orders i) {i : Fin k}
    {st : CenterState n k} (hact : (st.runs i).terminated = false) :
    runsMeasure (stepAStarCenter G h orders i st).runs < runsMeasure st.runs := by
  unfold stepAStarCenter
  dsimp only
  simp only [hact, Bool.false_eq_true, ↓reduceIte]
  cases hpick : pickMinBy (orders i) (st.runs i).visited (astarCost (st.runs i).distEst h) with
  | none =>
    refine runsMeasure_update_lt st.runs i _ ?_
    simp only [hact, SingleState.visitedSet_withTerminated, Bool.false_eq_true, ↓reduceIte]
    omega
  | some p =>
    rcases p with ⟨u, fu⟩
    dsimp only
    obtain ⟨hu_vis, _, _⟩ := pickMinBy_eq_some (hord i) hpick
    cases hdu : (st.runs i).distEst u with
    | none =>
      dsimp only
      refine runsMeasure_update_lt st.runs i _ ?_
      simp only [hact, SingleState.visitedSet_withTerminated, Bool.false_eq_true, ↓reduceIte]
      omega
    | some du =>
      dsimp only
      have hu_notMem := (SingleState.notMem_visitedSet_iff _ u).mpr hu_vis
      have hcard_lt := SingleState.card_visitedSet_lt_of_notMem (st.runs i) hu_notMem
      refine runsMeasure_update_lt st.runs i _ ?_
      rw [SingleState.visitedSet_insert, Finset.card_insert_of_notMem hu_notMem, hact]
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega

/-- **Exact optimality of exhaustive multi-source A* (`main.tex:497`)**:
For any consistent heuristic `h`, nonempty source family `sources`, and complete tie-breaking
orders `orders`, `astarCenterAlgo` terminates with the exact `S`-source radius and returns an
optimal `S`-source center whenever any vertex is reachable from all sources. -/
theorem astarCenterAlgo_optimal {n k : ℕ} [NeZero k] (G : WeightedDigraph n)
    {h : Fin n → ℕ} (hcons : IsConsistentHeuristic G h) (sources : Fin k → Fin n)
    {orders : Fin k → List (Fin n)} (hord : ∀ i v, v ∈ orders i) :
    let res := astarCenterAlgo G h sources orders
    (∀ i : Fin k, (res.runs i).terminated = true) ∧
      toENat res.minimax = G.sourceRadius (Finset.univ.image sources) ∧
      (res.best = none ↔ G.sourceRadius (Finset.univ.image sources) = ⊤) ∧
      (∀ b : Fin n, res.best = some b →
        b ∈ G.sourceCenter (Finset.univ.image sources) ∧
          G.sourceEccent (Finset.univ.image sources) b = toENat res.minimax) := by
  have hspec := runAlternating_spec
    (stepFn := stepAStarCenter G h orders)
    (fun i st hinv _ ↦ centerStoppingInv_stepAStarCenter hcons hord hinv)
    (fun i st hact ↦ runsMeasure_stepAStarCenter_lt (G := G) (h := h) hord hact)
    (k * (n + 1)) (initCenterState sources)
    (centerStoppingInv_init G sources) (runsMeasure_init sources).le
  obtain ⟨hinv, hterm⟩ := hspec
  obtain ⟨hrad, hnone, hsome⟩ := centerStoppingInv_terminated_optimal hinv hterm
  exact ⟨hterm, hrad, hnone, hsome⟩

/-! ### Non-Optimality of Algorithm 3's Early Termination under A* (`main.tex:510`) -/

/-- Explicit 5-vertex undirected positive-weight graph witnessing that combining A* with
Algorithm 3's early-termination rule (`g(u) > minimax`) is suboptimal (`main.tex:510`).
Sources are `0` and `1`; edges are `{0,2}:4, {1,2}:5` (true center `2` with eccentricity `5`),
`{0,4}:6, {1,4}:6` (eccentricity `6`), `{0,3}:7, {1,3}:7` (eccentricity `7`). -/
@[expose] def astarCounterexampleGraph : WeightedDigraph 5 where
  weight u v :=
    match u.val, v.val with
    | 0, 2 | 2, 0 => some 4
    | 1, 2 | 2, 1 => some 5
    | 0, 4 | 4, 0 => some 6
    | 1, 4 | 4, 1 => some 6
    | 0, 3 | 3, 0 => some 7
    | 1, 3 | 3, 1 => some 7
    | _, _ => none

/-- Sources `(0, 1)` for `astarCounterexampleGraph`. -/
@[expose] def astarCounterexampleSources : Fin 2 → Fin 5
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1

/-- Admissible pairwise lower-bound distance estimate `est(v, s)` whose `maxSourceHeuristic`
assigns `h(0) = h(1) = h(2) = 5` and `h(3) = h(4) = 1`. -/
@[expose] def astarCounterexampleEst (v s : Fin 5) : ℕ :=
  if v = s then 0
  else
    match v.val with
    | 0 => 5
    | 1 => 5
    | 2 => if s.val = 0 then 4 else 5
    | _ => 1

/-- The Eq. (4) max-source heuristic induced by `astarCounterexampleEst` on `{0, 1}`. -/
@[expose] def astarCounterexampleH : Fin 5 → ℕ :=
  maxSourceHeuristic astarCounterexampleEst (Finset.univ.image astarCounterexampleSources)

theorem astarCounterexampleGraph_isSymmetric : astarCounterexampleGraph.IsSymmetric := by
  rw [WeightedDigraph.isSymmetric_iff]
  intro u v
  fin_cases u <;> fin_cases v <;> rfl

theorem astarCounterexampleGraph_hasPosWeights : astarCounterexampleGraph.HasPosWeights := by
  rw [WeightedDigraph.hasPosWeights_iff]
  intro u v c h
  fin_cases u <;> fin_cases v <;> simp [astarCounterexampleGraph] at h <;> omega

theorem astarCounterexampleH_consistent :
    IsConsistentHeuristic astarCounterexampleGraph astarCounterexampleH := by
  rw [isConsistentHeuristic_iff]
  intro u v c he
  have h : ∀ a b : Fin 5, (match astarCounterexampleGraph.weight a b with
      | none => true
      | some w => decide (astarCounterexampleH a ≤ w + astarCounterexampleH b)) = true := by
    decide
  have huv := h u v
  rw [he] at huv
  exact of_decide_eq_true huv

theorem astarCounterexampleEst_admissible :
    IsAdmissibleEst astarCounterexampleGraph
      (Finset.univ.image astarCounterexampleSources) astarCounterexampleEst := by
  rw [isAdmissibleEst_iff]
  intro v s hs
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
  have hord : ∀ (j : Fin 2) (w : Fin 5), w ∈ List.finRange 5 := fun _ w ↦ List.mem_finRange w
  rw [← centerAlgo_distEst_eq astarCounterexampleGraph astarCounterexampleSources hord i v]
  fin_cases i <;> fin_cases v <;> decide

/-- **Non-optimality of Algorithm 3's early termination under A* (`main.tex:510`)**:
On the undirected positive-weight graph `astarCounterexampleGraph` with sources `{0, 1}` and the
admissible, consistent max-source heuristic `astarCounterexampleH` (Eq. (4)), combining A* with
Algorithm 3's early-termination rule (`g(u) > minimax`) terminates returning vertex `4` with
eccentricity `6`, whereas the true `S`-source radius is `5` (achieved at vertex `2`); hence
vertex `4` is not an `S`-source center. -/
theorem astar_early_termination_suboptimal :
    let S := Finset.univ.image astarCounterexampleSources
    let res := astarCenterStoppingAlgo astarCounterexampleGraph astarCounterexampleH
      astarCounterexampleSources
    res.best = some 4 ∧ res.minimax = some 6 ∧
      astarCounterexampleGraph.sourceRadius S = 5 ∧
      astarCounterexampleGraph.sourceEccent S 2 = 5 ∧
      astarCounterexampleGraph.sourceEccent S 4 = 6 ∧
      (4 : Fin 5) ∉ astarCounterexampleGraph.sourceCenter S := by
  have hord : ∀ (i : Fin 2) (v : Fin 5), v ∈ List.finRange 5 := fun _ v ↦ List.mem_finRange v
  have hopt := centerAlgo_optimal astarCounterexampleGraph astarCounterexampleSources hord
  have hstop_best :
      (astarCenterStoppingAlgo astarCounterexampleGraph astarCounterexampleH
        astarCounterexampleSources).best = some 4 := by
    decide
  have hstop_mm :
      (astarCenterStoppingAlgo astarCounterexampleGraph astarCounterexampleH
        astarCounterexampleSources).minimax = some 6 := by
    decide
  have hexh_mm :
      (centerAlgo astarCounterexampleGraph astarCounterexampleSources).minimax = some 5 := by
    decide
  have hexh_best :
      (centerAlgo astarCounterexampleGraph astarCounterexampleSources).best = some 2 := by
    decide
  have hrad : astarCounterexampleGraph.sourceRadius
      (Finset.univ.image astarCounterexampleSources) = 5 := by
    rw [← hopt.2.1, hexh_mm]
    rfl
  have hecc2 : astarCounterexampleGraph.sourceEccent
      (Finset.univ.image astarCounterexampleSources) 2 = 5 := by
    rw [(hopt.2.2.2 2 hexh_best).2, hexh_mm]
    rfl
  have hecc4 : astarCounterexampleGraph.sourceEccent
      (Finset.univ.image astarCounterexampleSources) 4 = 6 := by
    rw [← WeightedDigraph.indexedEccent_eq_sourceEccent]
    have hsup := WeightedDigraph.sup_eq_indexedEccent astarCounterexampleGraph
      astarCounterexampleSources (v := 4)
      (fun i ↦ centerAlgo_distEst_eq astarCounterexampleGraph astarCounterexampleSources hord i 4)
    rw [← hsup, ← toENat_optFinSup]
    decide
  refine ⟨hstop_best, hstop_mm, hrad, hecc2, hecc4, ?_⟩
  rw [WeightedDigraph.mem_sourceCenter_iff, hecc4, hrad]
  decide

end Papers.arxiv_2408_13688
