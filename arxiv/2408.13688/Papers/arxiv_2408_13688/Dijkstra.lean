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
with Multiple Sources"* (`arXiv:2408.13688`), Sections 2.2, 3, and 5.1:

1. **Non-decreasing extraction order (`main.tex:370-372`)**: at every step of Dijkstra's
   algorithm satisfying `Cslib.Algorithms.Dijkstra.Instance.Inv`, the extracted minimum-distance
   unvisited vertex `u` has exact shortest-path distance `D u = G.dist s u`, every unvisited
   vertex `w` satisfies `D u ≤ G.dist s w`, and after relaxing `u` every remaining unvisited
   vertex still has tentative distance at least `D u`.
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
* `Papers.arxiv_2408_13688.inv_exact_of_min`: any finite-distance minimum unvisited vertex has
  exact shortest-path distance `D u = G.dist s u`.
* `Papers.arxiv_2408_13688.inv_relax_ge_of_notMem`: relaxing `u` preserves the lower bound
  `D u ≤ relax D u w` on all remaining unvisited vertices (non-decreasing extraction order).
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

private def ofVertex {I : Instance} (v : I.Vertex) : Fin I.n := v

private def toVertex (I : Instance) (v : Fin I.n) : I.Vertex := v

private theorem inv_cut {I : Instance} {S : Finset (Fin I.n)} {D : Fin I.n → ℕ∞}
    (h : I.Inv S D) :
    ∀ {v : I.Vertex} (p : Quiver.Path (V := I.Vertex) (toVertex I I.source) v),
      ofVertex v ∉ S → ∃ x ∉ S, D x ≤ p.addWeight I.arrowWeight
  | _, .nil, hv => by
    refine ⟨I.source, hv, ?_⟩
    rw [Quiver.Path.addWeight_nil (V := I.Vertex)]
    exact h.source.le
  | w, @Quiver.Path.cons _ _ _ b _ p e, hv => by
    rw [Quiver.Path.addWeight_cons (V := I.Vertex)]
    by_cases hb : ofVertex b ∈ S
    · refine ⟨ofVertex w, hv, ?_⟩
      have hdist_p : I.dist I.source (ofVertex b) ≤ p.addWeight I.arrowWeight :=
        iInf_le _ p
      calc
        D (ofVertex w) ≤ D (ofVertex b) +
            (e : {c : ℕ // I.weight (ofVertex b) (ofVertex w) = some c}).1 :=
          h.relaxed (ofVertex b) hb (ofVertex w) hv _ e.property
        _ = I.dist I.source (ofVertex b) + I.arrowWeight e := by
          rw [h.eq_of_mem (ofVertex b) hb]
          rfl
        _ ≤ p.addWeight I.arrowWeight + I.arrowWeight e :=
          add_le_add hdist_p le_rfl
    · obtain ⟨x, hx, hxp⟩ := inv_cut h p hb
      exact ⟨x, hx, hxp.trans (le_add_right le_rfl)⟩

variable {n : ℕ} {G : WeightedDigraph n} {s : Fin n}

/-- Tentative distance at a visited vertex equals `G.dist s v`. -/
theorem inv_eq_dist_of_mem {S : Finset (Fin n)} {D : Fin n → ℕ∞}
    (h : (G.toDijkstraInstance s).Inv S D) {v : Fin n} (hv : v ∈ S) :
    D v = G.dist s v :=
  (h.eq_of_mem v hv).trans (G.dist_toDijkstraInstance s s v)

/-- Once all unvisited vertices have tentative distance `⊤`, `D v = G.dist s v` for every `v`. -/
theorem inv_eq_dist_of_done {S : Finset (Fin n)} {D : Fin n → ℕ∞}
    (h : (G.toDijkstraInstance s).Inv S D) (hdone : ∀ v ∉ S, D v = ⊤) (v : Fin n) :
    D v = G.dist s v :=
  (h.eq_dist (G.toDijkstraInstance s) hdone v).trans (G.dist_toDijkstraInstance s s v)

/-- **Lower bound on all unvisited shortest-path distances**: if `u ∉ S` minimizes `D` among
unvisited vertices, then `D u ≤ G.dist s w` for every unvisited vertex `w ∉ S`. -/
theorem inv_le_dist_of_notMem {S : Finset (Fin n)} {D : Fin n → ℕ∞}
    (h : (G.toDijkstraInstance s).Inv S D) {u : Fin n} (hmin : ∀ x ∉ S, D u ≤ D x)
    {w : Fin n} (hw : w ∉ S) :
    D u ≤ G.dist s w := by
  rw [← G.dist_toDijkstraInstance s s w]
  unfold Instance.dist
  refine le_iInf fun p ↦ ?_
  obtain ⟨x, hx, hxp⟩ := inv_cut h p hw
  exact (hmin x hx).trans hxp

/-- **Exactness of the extracted vertex**: an unvisited vertex `u ∉ S` minimizing tentative
distance `D` automatically satisfies `D u = G.dist s u` (even when `D u = ⊤`). -/
theorem inv_exact_of_min {S : Finset (Fin n)} {D : Fin n → ℕ∞}
    (h : (G.toDijkstraInstance s).Inv S D) {u : Fin n}
    (hu : u ∉ S) (hmin : ∀ x ∉ S, D u ≤ D x) :
    D u = G.dist s u := by
  have hle : G.dist s u ≤ D u := by
    rw [← G.dist_toDijkstraInstance s s u]
    exact h.dist_le u
  exact le_antisymm (inv_le_dist_of_notMem h hmin hu) hle

/-- **True-distance lower bound on remaining vertices**: when `u ∉ S` minimizes tentative
distance `D` outside `S`, every unvisited vertex `w ∉ S` satisfies
`G.dist s u ≤ G.dist s w`. -/
theorem inv_dist_le_dist_of_notMem {S : Finset (Fin n)} {D : Fin n → ℕ∞}
    (h : (G.toDijkstraInstance s).Inv S D) {u : Fin n}
    (hu : u ∉ S) (hmin : ∀ x ∉ S, D u ≤ D x) {w : Fin n} (hw : w ∉ S) :
    G.dist s u ≤ G.dist s w := by
  rw [← inv_exact_of_min h hu hmin]
  exact inv_le_dist_of_notMem h hmin hw

/-- **Non-decreasing extraction order (`main.tex:370-372`)**: relaxing the edges out of a minimum
unvisited vertex `u ∉ S` keeps every remaining unvisited vertex's tentative distance at least
`D u`. Hence any vertex extracted at a later step has distance at least `D u`. -/
theorem inv_relax_ge_of_notMem {S : Finset (Fin n)} {D : Fin n → ℕ∞}
    {u : Fin n} (hmin : ∀ x ∉ S, D u ≤ D x) {w : Fin n} (hw : w ∉ S) :
    D u ≤ (G.toDijkstraInstance s).relax D u w := by
  unfold Instance.relax
  cases he : (G.toDijkstraInstance s).weight u w with
  | none => exact hmin w hw
  | some c =>
    exact le_min (hmin w hw) (le_add_right le_rfl)

/-- **Two-step extraction monotonicity (`main.tex:371`)**: if Dijkstra extracts `u` from `(S, D)`
and then extracts `u'` from `(insert u S, relax D u)`, then `G.dist s u ≤ G.dist s u'`. -/
theorem inv_step_extract_mono {S : Finset (Fin n)} {D : Fin n → ℕ∞}
    (h : (G.toDijkstraInstance s).Inv S D) {u u' : Fin n}
    (hu : u ∉ S) (hmin : ∀ x ∉ S, D u ≤ D x) (hfin : D u ≠ ⊤)
    (hu' : u' ∉ insert u S)
    (hmin' : ∀ x ∉ insert u S,
      (G.toDijkstraInstance s).relax D u u' ≤ (G.toDijkstraInstance s).relax D u x) :
    G.dist s u ≤ G.dist s u' := by
  have hstep : (G.toDijkstraInstance s).Inv (insert u S) ((G.toDijkstraInstance s).relax D u) :=
    h.step (G.toDijkstraInstance s) hu hmin hfin
  rw [← inv_exact_of_min h hu hmin, ← inv_exact_of_min hstep hu' hmin']
  exact inv_relax_ge_of_notMem hmin (fun hmem ↦ hu' (Finset.mem_insert_of_mem hmem))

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
