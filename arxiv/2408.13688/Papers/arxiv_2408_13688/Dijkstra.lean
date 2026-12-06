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

public import CslibFrontier.Algorithms.Lean.Dijkstra.Cost
public import CslibFrontier.Algorithms.ShortestPaths.FloydWarshall
public import Papers.arxiv_2408_13688.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Dijkstra's Algorithm, Extraction Monotonicity, and Multi-Source Complexity

This module bridges the single-source Dijkstra formalization in `CslibFrontier`
(`CslibFrontier.Algorithms.Dijkstra.Invariant`, `CslibFrontier.Algorithms.Lean.Dijkstra.Client`,
`CslibFrontier.Algorithms.Lean.Dijkstra.Cost`) and the Floyd–Warshall baseline
(`CslibFrontier.Algorithms.ShortestPaths.FloydWarshall`) to `WeightedDigraph`, and proves the
two algorithmic properties required by Matthew Chou, *"Finding the Center and Centroid of a Graph
with Multiple Sources"* (`arXiv:2408.13688`), Sections 2.2, 3, and 5.1, over arbitrary nonnegative
ordered commutative monoids `W` of edge weights:

1. **Non-decreasing extraction order (`main.tex:370-372`)**: at every step of Dijkstra's
   algorithm satisfying `WeightedDigraph.DijkstraInv`, the extracted minimum-distance unvisited
   vertex `u` has exact shortest-path distance `D u = G.dist s u`, every unvisited vertex `w`
   satisfies `D u ≤ G.dist s w`, and after relaxing `u` every remaining unvisited vertex still has
   tentative distance at least `D u`.
2. **Multi-source complexity (`main.tex:162`)**: running `k` Dijkstra instances from `k` sources
   on a graph with `n` vertices and `m` edges achieves exact shortest distances for all sources
   within a total binary-heap operation cost of `O(k (n + m) log n)`.

## Main results

* `Papers.arxiv_2408_13688.dijkstra_algorithm_correct`: 1:1 recall of Algorithm 1
  (`alg:dijkstras`, `main.tex:140-152`) via `Cslib.Algorithms.Lean.Dijkstra.dijkstra_correct`.
* `Papers.arxiv_2408_13688.floydWarshall_baseline_correct`: 1:1 recall of the Floyd–Warshall
  Jordan-center baseline (`main.tex:115, 162`) via
  `Cslib.Algorithms.ShortestPaths.isShortestDistances_foldl_fwStep`.
* `Papers.arxiv_2408_13688.inv_le_dist_of_notMem`: every unvisited vertex has shortest-path
  distance at least the minimum unvisited tentative distance `D u`.
* `Papers.arxiv_2408_13688.inv_exact_of_min`: any minimum unvisited vertex has exact
  shortest-path distance `D u = G.dist s u`.
* `Papers.arxiv_2408_13688.inv_relax_ge_of_notMem`: relaxing `u` preserves the lower bound
  `D u ≤ G.relax D u w` on all remaining unvisited vertices (non-decreasing extraction order).
* `Papers.arxiv_2408_13688.multiSource_dijkstra_logLinear_cost`: formal `O(S (V + E) log V)`
  total binary-heap cost bound for `S` Dijkstra runs (`main.tex:162`).
-/

public section

namespace Papers.arxiv_2408_13688

open Cslib.Algorithms.Dijkstra
open Cslib.Algorithms.Lean.Dijkstra
open Cslib.Algorithms.ShortestPaths
open Cslib.DataStructure
open Cslib.DataStructure.PriorityQueue

/-! ### Upstream Algorithm 1 and Floyd–Warshall Bridges (Sections 2.2 and 3) -/

/-- **Algorithm 1 (`alg:dijkstras`, `main.tex:140-152`)**: correctness of single-source Dijkstra's
algorithm, directly invoking `Cslib.Algorithms.Lean.Dijkstra.dijkstra_correct`. -/
theorem dijkstra_algorithm_correct (G : ListInstance) {K V : ℕ}
    (hK : G.n * G.maxWeight ≤ K) (hV : G.n * G.maxWeight < V) :
    (spec G.n K V).ValidHistory (init G) ((spec G.n K V).clientHistory (init G)
      (dijkstra G.source)) ∧
    HasDistances G ((spec G.n K V).clientState (init G) (dijkstra G.source)) :=
  dijkstra_correct G hK hV

/-- **Floyd–Warshall baseline (`main.tex:115, 162`)**: correctness of Floyd–Warshall for
all-pairs shortest distances (used for the Jordan center problem), directly invoking
`Cslib.Algorithms.ShortestPaths.isShortestDistances_foldl_fwStep`. -/
theorem floydWarshall_baseline_correct {R : Type*} [LinearOrderedAddCommMonoidWithTop R]
    {V : Type*} [DecidableEq V] {W : Matrix V V (MinTropical R)}
    (hW : NoNegCycle W) {ks : List V} (hks : ∀ v, v ∈ ks) :
    IsShortestDistances W (ks.foldl fwStep (withOneDiag W)) :=
  isShortestDistances_foldl_fwStep hW hks

/-! ### Extraction Monotonicity and Cut Lemmas for Dijkstra's Invariant -/

section DijkstraInvariant

variable {n : ℕ} {W : Type*} [AddCommMonoid W] [LinearOrder W] [IsOrderedAddMonoid W]

private theorem inv_cut {G : WeightedDigraph n W} (hnn : G.HasNonnegWeights) {s : Fin n}
    {S : Finset (Fin n)} {D : Fin n → WithTop W} (h : G.DijkstraInv s S D) :
    ∀ (l : List (Fin n)), l.getLastD s ∉ S → ∃ x ∉ S, D x ≤ G.walkWeight s l := by
  intro l
  induction l using List.reverseRecOn with
  | nil =>
    intro hs
    exact ⟨s, hs, h.source.le⟩
  | append_singleton l w ih =>
    intro hw
    have hlast : (l ++ [w]).getLastD s = w := by
      cases l <;> simp [List.getLastD]
    rw [hlast] at hw
    by_cases hb : l.getLastD s ∈ S
    · refine ⟨w, hw, ?_⟩
      rw [G.walkWeight_append, WeightedDigraph.walkWeight_cons, WeightedDigraph.walkWeight_nil,
        add_zero]
      cases he : G.weight (l.getLastD s) w with
      | none => simp
      | some c =>
        have hrel := h.relaxed (l.getLastD s) hb w hw c he
        have hdb : D (l.getLastD s) = G.dist s (l.getLastD s) := h.eq_of_mem _ hb
        have hdist : G.dist s (l.getLastD s) ≤ G.walkWeight s l :=
          G.dist_le_walkWeight hnn rfl
        calc
          D w ≤ D (l.getLastD s) + (c : WithTop W) := hrel
          _ = G.dist s (l.getLastD s) + (c : WithTop W) := by rw [hdb]
          _ ≤ G.walkWeight s l + (c : WithTop W) := add_le_add hdist le_rfl
    · obtain ⟨x, hx, hxp⟩ := ih hb
      refine ⟨x, hx, hxp.trans ?_⟩
      rw [G.walkWeight_append, WeightedDigraph.walkWeight_cons, WeightedDigraph.walkWeight_nil,
        add_zero]
      have hw_nn : 0 ≤ toWithTop (G.weight (l.getLastD s) w) := by
        cases he : G.weight (l.getLastD s) w with
        | none => exact le_top
        | some c =>
          rw [WeightedDigraph.hasNonnegWeights_iff] at hnn
          exact WithTop.coe_le_coe.mpr (hnn _ _ c he)
      exact le_add_of_nonneg_right hw_nn

variable {G : WeightedDigraph n W} {s : Fin n}

omit [IsOrderedAddMonoid W] in
/-- Tentative distance at a visited vertex equals `G.dist s v`. -/
theorem inv_eq_dist_of_mem {S : Finset (Fin n)} {D : Fin n → WithTop W}
    (h : G.DijkstraInv s S D) {v : Fin n} (hv : v ∈ S) :
    D v = G.dist s v :=
  h.eq_of_mem v hv

/-- **Lower bound on all unvisited shortest-path distances**: if `u ∉ S` minimizes `D` among
unvisited vertices, then `D u ≤ G.dist s w` for every unvisited vertex `w ∉ S`. -/
theorem inv_le_dist_of_notMem (hnn : G.HasNonnegWeights) {S : Finset (Fin n)}
    {D : Fin n → WithTop W} (h : G.DijkstraInv s S D) {u : Fin n} (hmin : ∀ x ∉ S, D u ≤ D x)
    {w : Fin n} (hw : w ∉ S) :
    D u ≤ G.dist s w := by
  rw [G.le_dist_iff s w (D u)]
  intro l _ hl
  obtain ⟨x, hx, hxp⟩ := inv_cut hnn h l (hl ▸ hw)
  exact (hmin x hx).trans hxp

/-- Once all unvisited vertices have tentative distance `⊤`, `D v = G.dist s v` for every `v`. -/
theorem inv_eq_dist_of_done (hnn : G.HasNonnegWeights) {S : Finset (Fin n)}
    {D : Fin n → WithTop W} (h : G.DijkstraInv s S D) (hdone : ∀ v ∉ S, D v = ⊤) (v : Fin n) :
    D v = G.dist s v := by
  by_cases hv : v ∈ S
  · exact h.eq_of_mem v hv
  · have htop : ⊤ ≤ G.dist s v := by
      rw [← hdone v hv]
      exact inv_le_dist_of_notMem hnn h (fun x hx ↦ by rw [hdone v hv, hdone x hx]) hv
    rw [hdone v hv, top_unique htop]

/-- **Exactness of the extracted vertex**: an unvisited vertex `u ∉ S` minimizing tentative
distance `D` automatically satisfies `D u = G.dist s u` (even when `D u = ⊤`). -/
theorem inv_exact_of_min (hnn : G.HasNonnegWeights) {S : Finset (Fin n)}
    {D : Fin n → WithTop W} (h : G.DijkstraInv s S D) {u : Fin n}
    (hu : u ∉ S) (hmin : ∀ x ∉ S, D u ≤ D x) :
    D u = G.dist s u :=
  le_antisymm (inv_le_dist_of_notMem hnn h hmin hu) (h.dist_le u)

/-- **True-distance lower bound on remaining vertices**: when `u ∉ S` minimizes tentative
distance `D` outside `S`, every unvisited vertex `w ∉ S` satisfies
`G.dist s u ≤ G.dist s w`. -/
theorem inv_dist_le_dist_of_notMem (hnn : G.HasNonnegWeights) {S : Finset (Fin n)}
    {D : Fin n → WithTop W} (h : G.DijkstraInv s S D) {u : Fin n}
    (hu : u ∉ S) (hmin : ∀ x ∉ S, D u ≤ D x) {w : Fin n} (hw : w ∉ S) :
    G.dist s u ≤ G.dist s w := by
  rw [← inv_exact_of_min hnn h hu hmin]
  exact inv_le_dist_of_notMem hnn h hmin hw

/-- **Non-decreasing extraction order (`main.tex:370-372`)**: relaxing the edges out of a minimum
unvisited vertex `u ∉ S` keeps every remaining unvisited vertex's tentative distance at least
`D u`. Hence any vertex extracted at a later step has distance at least `D u`. -/
theorem inv_relax_ge_of_notMem (hnn : G.HasNonnegWeights) {S : Finset (Fin n)}
    {D : Fin n → WithTop W} {u : Fin n} (hmin : ∀ x ∉ S, D u ≤ D x) {w : Fin n}
    (hw : w ∉ S) :
    D u ≤ G.relax D u w := by
  cases he : G.weight u w with
  | none => rw [G.relax_of_none D he]; exact hmin w hw
  | some c =>
    rw [G.relax_of_some D he]
    rw [WeightedDigraph.hasNonnegWeights_iff] at hnn
    have hc : 0 ≤ (c : WithTop W) := WithTop.coe_le_coe.mpr (hnn u w c he)
    exact le_min (hmin w hw) (le_add_of_nonneg_right hc)

/-- Relaxing from a minimum unvisited vertex preserves `WeightedDigraph.DijkstraInv`. -/
theorem inv_step_relax (hnn : G.HasNonnegWeights) {S : Finset (Fin n)}
    {D : Fin n → WithTop W} (h : G.DijkstraInv s S D) {u : Fin n}
    (hu : u ∉ S) (hmin : ∀ x ∉ S, D u ≤ D x) :
    G.DijkstraInv s (insert u S) (G.relax D u) := by
  have hexact : D u = G.dist s u := inv_exact_of_min hnn h hu hmin
  have hrelax_le : ∀ v : Fin n, G.relax D u v ≤ D v := fun v ↦ by
    cases he : G.weight u v with
    | none => rw [G.relax_of_none D he]
    | some c => rw [G.relax_of_some D he]; exact min_le_left _ _
  have hlower : ∀ v : Fin n, G.dist s v ≤ G.relax D u v := fun v ↦ by
    cases he : G.weight u v with
    | none => rw [G.relax_of_none D he]; exact h.dist_le v
    | some c =>
      rw [G.relax_of_some D he]
      refine le_min (h.dist_le v) ?_
      rw [hexact]
      exact G.dist_le_add_edge hnn he
  have hold : ∀ a ∈ S, G.relax D u a = D a := fun a ha ↦
    le_antisymm (hrelax_le a) ((h.eq_of_mem a ha).symm ▸ hlower a)
  have hself : G.relax D u u = D u :=
    le_antisymm (hrelax_le u) (hexact.symm ▸ hlower u)
  refine ⟨?_, hlower, ?_, ?_⟩
  · exact le_antisymm ((hrelax_le s).trans h.source.le)
      ((G.dist_self hnn s).symm ▸ hlower s)
  · intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact hself.trans hexact
    · exact (hold a ha).trans (h.eq_of_mem a ha)
  · intro a ha b hb c he
    rcases Finset.mem_insert.mp ha with rfl | ha
    · rw [hself, G.relax_of_some D he]
      exact min_le_right _ _
    · rw [hold a ha]
      exact (hrelax_le b).trans
        (h.relaxed a ha b (fun hmem ↦ hb (Finset.mem_insert_of_mem hmem)) c he)

/-- **Two-step extraction monotonicity (`main.tex:371`)**: if Dijkstra extracts `u` from `(S, D)`
and then extracts `u'` from `(insert u S, G.relax D u)`, then `G.dist s u ≤ G.dist s u'`. -/
theorem inv_step_extract_mono (hnn : G.HasNonnegWeights) {S : Finset (Fin n)}
    {D : Fin n → WithTop W} (h : G.DijkstraInv s S D) {u u' : Fin n}
    (hu : u ∉ S) (hmin : ∀ x ∉ S, D u ≤ D x)
    (hu' : u' ∉ insert u S)
    (hmin' : ∀ x ∉ insert u S, G.relax D u u' ≤ G.relax D u x) :
    G.dist s u ≤ G.dist s u' := by
  have hstep := inv_step_relax hnn h hu hmin
  rw [← inv_exact_of_min hnn h hu hmin, ← inv_exact_of_min hnn hstep hu' hmin']
  exact inv_relax_ge_of_notMem hnn hmin (fun hmem ↦ hu' (Finset.mem_insert_of_mem hmem))

end DijkstraInvariant

/-! ### Multi-Source Complexity Analysis (Section 3, `main.tex:162`) -/

/-- Re-target a `ListInstance` to a new source vertex `s` without altering its adjacency lists. -/
@[expose] def withSource (G : ListInstance) (s : Fin G.n) : ListInstance where
  n := G.n
  adj := G.adj
  source := s

/-- Re-targeting the source preserves shortest-path distances. -/
theorem dist_withSource (G : ListInstance) (s u v : Fin G.n) :
    (withSource G s).dist u v = G.dist u v := rfl

/-- Re-targeting the source preserves the edge count `m`. -/
theorem m_withSource (G : ListInstance) (s : Fin G.n) :
    (withSource G s).m = G.m := rfl

/-- Re-targeting the source preserves `maxWeight`. -/
theorem maxWeight_withSource (G : ListInstance) (s : Fin G.n) :
    (withSource G s).maxWeight = G.maxWeight := rfl

/-- Running single-source Dijkstra independently from each of `k` sources computes exact
shortest-path distances from every source. -/
theorem multiSource_dijkstra_correct {k : ℕ} (G : ListInstance) (sources : Fin k → Fin G.n)
    {K V : ℕ} (hK : G.n * G.maxWeight ≤ K) (hV : G.n * G.maxWeight < V) (i : Fin k) :
    (spec G.n K V).ValidHistory (init (withSource G (sources i)))
      ((spec G.n K V).clientHistory (init (withSource G (sources i))) (dijkstra (sources i))) ∧
    HasDistances (withSource G (sources i))
      ((spec G.n K V).clientState (init (withSource G (sources i))) (dijkstra (sources i))) :=
  dijkstra_correct (withSource G (sources i)) hK hV

/-- **Weighted operation-count bound for `k` sources**: summing any operation rate over `k`
Dijkstra runs on a graph with `n` vertices and `m` edges yields at most
`k * rateBound rate n m`. -/
theorem multiSource_sum_rate_le {k : ℕ} (G : ListInstance) (sources : Fin k → Fin G.n)
    {K V : ℕ} (hK : G.n * G.maxWeight ≤ K) (hV : G.n * G.maxWeight < V)
    (rate : OpKind → ℕ) :
    (∑ i : Fin k, (((spec G.n K V).clientHistory (init (withSource G (sources i)))
      (dijkstra (sources i))).map fun o ↦ rate (kind o)).sum) ≤
      k * rateBound rate G.n G.m := by
  calc
    (∑ i : Fin k, (((spec G.n K V).clientHistory (init (withSource G (sources i)))
        (dijkstra (sources i))).map fun o ↦ rate (kind o)).sum)
      ≤ ∑ _i : Fin k, rateBound rate G.n G.m :=
        Finset.sum_le_sum fun i _ ↦ sum_rate_dijkstra_le (withSource G (sources i)) hK hV rate
    _ = k * rateBound rate G.n G.m := by simp

/-- **Binary-heap complexity `O(S (V + E) log V)` (`main.tex:162`)**: when each priority-queue
operation is charged at most `C * (⌊log₂ n⌋ + 1)` (as in a binary min-heap), running `k`
Dijkstra instances from `k` sources on a graph with `n` vertices and `m` edges has total cost
bounded by `k * budget_log n m`, which satisfies both the explicit uniform bound
`≤ (8 * C + 6) * (k * (n + m) * Nat.log 2 n)` for all `n ≥ 2` and the asymptotic bound
`O(k * (n + m) * log₂ n)`. -/
theorem multiSource_dijkstra_logLinear_cost (C : ℕ) :
    ∃ f : ℕ × ℕ × ℕ → ℕ,
      (∀ k n m, 2 ≤ n → f (k, n, m) ≤ (8 * C + 6) * (k * (n + m) * Nat.log 2 n)) ∧
      ((fun p : ℕ × ℕ × ℕ ↦ (f p : ℝ)) =O[Filter.comap (fun p : ℕ × ℕ × ℕ ↦ p.2.1) Filter.atTop]
        fun (k, n, m) ↦ ((k * (n + m) * Nat.log 2 n : ℕ) : ℝ)) ∧
      ∀ {k : ℕ} (G : ListInstance) (sources : Fin k → Fin G.n) (K V : ℕ),
        G.n * G.maxWeight ≤ K → G.n * G.maxWeight < V →
        ∀ pqCharge : IndexedMinPQ.State G.n → IndexedMinPQ.Op G.n → ℕ,
          (∀ q o, pqCharge q o ≤ C * (Nat.log 2 G.n + 1)) →
          (∑ i : Fin k, (spec G.n K V).totalCost (charge pqCharge)
            (init (withSource G (sources i)))
            ((spec G.n K V).clientHistory (init (withSource G (sources i)))
              (dijkstra (sources i)))) ≤ f (k, G.n, G.m) := by
  let c (n : ℕ) : ℕ := C * (Nat.log 2 n + 1)
  let f : ℕ × ℕ × ℕ → ℕ := fun (k, n, m) ↦ k * budget (c n) (c n) (c n) n m
  have hbound : ∀ k n m, 2 ≤ n → f (k, n, m) ≤ (8 * C + 6) * (k * (n + m) * Nat.log 2 n) := by
    intro k n m hn
    have hL : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by simpa using hn)
    have h1 : budget (c n) (c n) (c n) n m ≤ (8 * C + 6) * ((m + 1) * Nat.log 2 n) := by
      refine (min_le_right _ _).trans ?_
      simp only [c]
      generalize Nat.log 2 n = L at hL ⊢
      have hC := Nat.le_mul_of_pos_right C hL
      nlinarith [Nat.mul_le_mul_left (m + 1) hC, Nat.mul_le_mul_left (m + 2) hC,
        Nat.mul_le_mul_left m hC, Nat.le_mul_of_pos_right (m + 1) hL]
    have h2 : (m + 1) * Nat.log 2 n ≤ (n + m) * Nat.log 2 n :=
      Nat.mul_le_mul_right _ (by omega)
    calc
      f (k, n, m) = k * budget (c n) (c n) (c n) n m := rfl
      _ ≤ k * ((8 * C + 6) * ((m + 1) * Nat.log 2 n)) := Nat.mul_le_mul_left k h1
      _ ≤ k * ((8 * C + 6) * ((n + m) * Nat.log 2 n)) :=
        Nat.mul_le_mul_left k (Nat.mul_le_mul_left _ h2)
      _ = (8 * C + 6) * (k * (n + m) * Nat.log 2 n) := by ring
  refine ⟨f, hbound, ?_, ?_⟩
  · refine Asymptotics.IsBigO.of_bound ((8 * C + 6 : ℕ) : ℝ) (Filter.eventually_comap.mpr ?_)
    filter_upwards [Filter.eventually_ge_atTop 2] with _ hn ⟨k, n, m⟩ rfl
    have hle : (f (k, n, m) : ℝ) ≤
        ((8 * C + 6 : ℕ) : ℝ) * ((k * (n + m) * Nat.log 2 n : ℕ) : ℝ) := by
      exact_mod_cast hbound k n m hn
    simpa only [Real.norm_natCast] using hle
  · intro k G sources K V hK hV pqCharge hq
    let rate : OpKind → ℕ
      | .insert => c G.n
      | .extractMin => c G.n
      | .decreaseKey => c G.n
      | .inspect => 0
      | .distance => 1
      | .graph => 1
    have hper : ∀ i : Fin k,
        (spec G.n K V).totalCost (charge pqCharge) (init (withSource G (sources i)))
          ((spec G.n K V).clientHistory (init (withSource G (sources i)))
            (dijkstra (sources i))) ≤ budget (c G.n) (c G.n) (c G.n) G.n G.m := by
      intro i
      refine (totalCost_dijkstra_le (withSource G (sources i)) hK hV (charge pqCharge) rate
        fun s o ho ↦ ?_).trans (le_of_eq ?_)
      · rcases o with (_ | _ | _ | _ | _) | (_ | _)
        exacts [absurd rfl ho, absurd rfl ho, hq s.1 _, hq s.1 _, hq s.1 _, le_rfl, le_rfl]
      · rw [m_withSource]
        simp only [rateBound, budget, rate, withSource]
        congr 1 <;> ring
    calc
      (∑ i : Fin k, (spec G.n K V).totalCost (charge pqCharge)
          (init (withSource G (sources i)))
          ((spec G.n K V).clientHistory (init (withSource G (sources i)))
            (dijkstra (sources i))))
        ≤ ∑ _i : Fin k, budget (c G.n) (c G.n) (c G.n) G.n G.m :=
          Finset.sum_le_sum fun i _ ↦ hper i
      _ = f (k, G.n, G.m) := by simp [f]

end Papers.arxiv_2408_13688
