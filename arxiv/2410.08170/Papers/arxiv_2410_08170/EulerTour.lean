module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D Ellis Hershkowitz, Richard Z Huang,
   "Simple Length-Constrained Minimum Spanning Trees", arXiv:2410.08170,
   https://arxiv.org/abs/2410.08170. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_08170.Defs
import CslibFrontier.Algorithms.Lean.Euler.Circuit
import CslibFrontier.Foundations.Data.List.ConsecutivePairs
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Eulerian Tour Cycle, Contracted Cycle, Charging, and Fact 3.7

This module formalizes Definitions 3.3, 3.4, and 3.5 and Fact 3.7 (`\label{fact:sumofexps}` and
Appendix A) of Hershkowitz
and Huang, *Simple Length-Constrained Minimum Spanning Trees* (`arXiv:2410.08170`).

## Main definitions

* `Papers.arxiv_2410_08170.EulerianTourCycle`: Definition 3.3, an Eulerian
  tour cycle $C = (V^\pi, E^\pi)$ of a tree $T$ of length $t = 2(n - 1)$ with total weight
  $2 w(T)$.
* `Papers.arxiv_2410_08170.contractedVert`, `Papers.arxiv_2410_08170.contractedEdgeWeight`,
  `Papers.arxiv_2410_08170.contractedPathWeight`: Definition 3.4, the
  contracted Eulerian tour cycle $C_i$ on an active vertex subset $S_{i-1}$.
* `Papers.arxiv_2410_08170.nextSampled`, `Papers.arxiv_2410_08170.chargingPotential`:
  Definition 3.5, the clockwise charging map $\mathrm{next}_i$ and
  charging potential $\Phi(C_i)$.

## Main results

* `Papers.arxiv_2410_08170.fact_sumofexps_counterexample`: counterexample to the unrestricted
  `M > 0` statement of Fact 3.7 at `M ∈ (0, 1)`.
* `Papers.arxiv_2410_08170.fact_sumofexps_general`, `Papers.arxiv_2410_08170.fact_sumofexps`:
  sharp bound `(1 + M) ^ 2` for all `M > 0`, and `4 * M ^ 2` for all `M ≥ 1`.
* `Papers.arxiv_2410_08170.exists_eulerianTourCycle`: every finite tree on `n ≥ 2` vertices
  admits an Eulerian tour cycle of length `2 * (n - 1)`.
* `Papers.arxiv_2410_08170.sum_contractedEdgeWeight_eq`: sum of contracted edge weights equals
  `2 * w(T)`.
* `Papers.arxiv_2410_08170.hopDist_le_contractedPathWeight`: $h$-hop distance in `G` is at most
  clockwise path weight in `C_i`.
-/

public section

namespace Papers.arxiv_2410_08170

open SimpleGraph

section FactSumOfExps

/-- Counterexample to the literal unrestricted statement of Fact 3.7 (`main.tex:515–518`) over all
`M > 0`: at `N = 1` the double sum equals `1`, which exceeds `C * M ^ 2` for small `M ∈ (0, 1)`. -/
theorem fact_sumofexps_counterexample :
    ¬ ∃ C : ℝ, ∀ M : ℝ, 0 < M → ∀ N : ℕ, 0 < N →
      ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, Real.exp ((-(j : ℝ) - k) / M) ≤ C * M ^ 2 := by
  rintro ⟨C, hC⟩
  let M : ℝ := (max C 0 + 2)⁻¹
  have hden : 0 < max C 0 + 2 := by positivity
  have hMpos : 0 < M := inv_pos.mpr hden
  have hMle : M ≤ 1 / 2 := by
    have h2 : (2 : ℝ) ≤ max C 0 + 2 := by linarith [le_max_right C 0]
    simpa [M, one_div] using (inv_le_inv₀ hden (by norm_num)).mpr h2
  have h1 := hC M hMpos 1 Nat.one_pos
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, neg_zero, sub_zero, zero_div,
    Real.exp_zero] at h1
  have hCM : C * M ^ 2 ≤ 1 / 2 := by
    have hCmax : C ≤ max C 0 + 2 := by linarith [le_max_left C 0]
    have hsq : C * M ^ 2 ≤ (max C 0 + 2) * M ^ 2 :=
      mul_le_mul_of_nonneg_right hCmax (sq_nonneg M)
    have hcancel : (max C 0 + 2) * M ^ 2 = M := by
      simp only [M, sq]
      field_simp [hden.ne']
    linarith
  linarith

/-- Geometric-sum bound for a single exponential sum: for all `M > 0` and `N : ℕ`,
`∑_{j=0}^{N-1} exp(-j / M) ≤ 1 + M`. -/
lemma sum_exp_neg_div_le {M : ℝ} (hM : 0 < M) (N : ℕ) :
    ∑ j ∈ Finset.range N, Real.exp (-(j : ℝ) / M) ≤ 1 + M := by
  let q : ℝ := Real.exp (-(1 : ℝ) / M)
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_lt_one : q < 1 :=
    Real.exp_lt_one_iff.mpr (by rw [neg_div]; exact neg_lt_zero.mpr (by positivity))
  have hterm : ∀ j : ℕ, Real.exp (-(j : ℝ) / M) = q ^ j := fun j => by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  simp_rw [hterm]
  rw [geom_sum_eq hq_lt_one.ne]
  have h1 : (q ^ N - 1) / (q - 1) = (1 - q ^ N) / (1 - q) := by
    rw [← neg_div_neg_eq, neg_sub, neg_sub]
  rw [h1]
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq_lt_one
  have hnum : 1 - q ^ N ≤ 1 := by
    have : 0 ≤ q ^ N := pow_nonneg hq_pos.le N
    linarith
  have h2 : (1 - q ^ N) / (1 - q) ≤ 1 / (1 - q) :=
    div_le_div_of_nonneg_right hnum h1q_pos.le
  have hexp_ge : 1 / M + 1 ≤ Real.exp (1 / M) := Real.add_one_le_exp (1 / M)
  have hq_inv : Real.exp (1 / M) = q⁻¹ := by
    simp only [q, ← Real.exp_neg, neg_div, neg_neg]
  have h1q_ge : 1 / (1 + M) ≤ 1 - q := by
    have hM1 : 0 < 1 + M := by positivity
    have hq_le : q ≤ M / (1 + M) := by
      have hmul : (1 + M) / M ≤ q⁻¹ := by
        rw [← hq_inv]
        have : (1 + M) / M = 1 / M + 1 := by field_simp
        linarith
      have hdiv_pos : 0 < (1 + M) / M := by positivity
      have := inv_anti₀ hdiv_pos hmul
      simpa [inv_div] using this
    have hsub : 1 - M / (1 + M) = 1 / (1 + M) := by field_simp; ring
    linarith
  have h3 : 1 / (1 - q) ≤ 1 + M := by
    have hM1 : 0 < 1 + M := by positivity
    rw [div_le_iff₀ h1q_pos]
    have := mul_le_mul_of_nonneg_right h1q_ge hM1.le
    rw [div_mul_cancel₀ _ hM1.ne'] at this
    linarith
  exact h2.trans h3

/-- Sharp repair of Fact 3.7 valid for all `M > 0` and `N : ℕ`:
`∑_{j=0}^{N-1} ∑_{k=0}^{N-1} exp((-j - k) / M) ≤ (1 + M) ^ 2`. -/
theorem fact_sumofexps_general {M : ℝ} (hM : 0 < M) (N : ℕ) :
    ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, Real.exp ((-(j : ℝ) - k) / M) ≤ (1 + M) ^ 2 := by
  have hsplit : ∀ j k : ℕ,
      Real.exp ((-(j : ℝ) - k) / M) = Real.exp (-(j : ℝ) / M) * Real.exp (-(k : ℝ) / M) := by
    intro j k
    rw [← Real.exp_add]
    congr 1
    ring
  simp_rw [hsplit, ← Finset.mul_sum, ← Finset.sum_mul, ← sq]
  have hnn : 0 ≤ ∑ j ∈ Finset.range N, Real.exp (-(j : ℝ) / M) :=
    Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
  exact pow_le_pow_left₀ hnn (sum_exp_neg_div_le hM N) 2

/-- **Fact 3.7** (`\label{fact:sumofexps}`, `main.tex:515–518` & Appendix A, repaired to `M ≥ 1`):
for every `M ≥ 1` and `N : ℕ`, `∑_{j=0}^{N-1} ∑_{k=0}^{N-1} exp((-j - k) / M) ≤ 4 * M ^ 2`. -/
theorem fact_sumofexps {M : ℝ} (hM : 1 ≤ M) (N : ℕ) :
    ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, Real.exp ((-(j : ℝ) - k) / M) ≤ 4 * M ^ 2 := by
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have h1 := fact_sumofexps_general hMpos N
  have h2 : (1 + M) ^ 2 ≤ 4 * M ^ 2 := by nlinarith
  exact h1.trans h2

end FactSumOfExps

section EulerianTourCycleDef

/-- **Definition 3.3 (Eulerian Tour Cycle)** (`\label{defn:etc}`, `main.tex:406–412`):
a directed cyclic vertex sequence `V^π = (v_0, ..., v_{t-1})` of an Eulerian tour `π` of a tree `T`
in which every vertex of `T` appears at least once, every consecutive cyclic step is an edge of
`T`, and every edge of `T` is traversed twice. -/
structure EulerianTourCycle {V : Type*} (T : SimpleGraph V) where
  /-- Length `t` of the Eulerian tour cycle (`2 * (n - 1)` for an `n`-vertex tree). -/
  len : ℕ
  /-- Positivity of the cycle length (holds whenever `n ≥ 2`). -/
  len_pos : 0 < len
  /-- Vertex `v_j` at cyclic position `j : Fin len`. -/
  vert : Fin len → V
  /-- Every consecutive cyclic pair `(v_j, v_{j+1 mod t})` is an edge of `T`. -/
  adj_next : ∀ j : Fin len, T.Adj (vert j) (vert ⟨(j.1 + 1) % len, Nat.mod_lt _ len_pos⟩)
  /-- Every vertex of `T` appears at least once in `V^π`. -/
  surj : Function.Surjective vert
  /-- Sum of cyclic edge weights equals `2 * T.edgeWeightSum w`. -/
  sum_weights_eq : ∀ w : Sym2 V → ℝ,
    ∑ j : Fin len, w s(vert j, vert ⟨(j.1 + 1) % len, Nat.mod_lt _ len_pos⟩) =
      2 * T.edgeWeightSum w

/-- Weight of the `j`-th directed edge `(v_j, v_{j+1 mod t})` in the Eulerian tour cycle `C`. -/
def EulerianTourCycle.edgeWeight {V : Type*} {T : SimpleGraph V} (C : EulerianTourCycle T)
    (w : Sym2 V → ℝ) (j : Fin C.len) : ℝ :=
  w s(C.vert j, C.vert ⟨(j.1 + 1) % C.len, Nat.mod_lt _ C.len_pos⟩)

/-- Minimum-index copy `v^π` of a vertex `v` in `V^π` (Definition 3.3). -/
noncomputable def EulerianTourCycle.minIndex {V : Type*} {T : SimpleGraph V}
    (C : EulerianTourCycle T) (v : V) : Fin C.len := by
  classical
  have h : ∃ k : ℕ, ∃ hk : k < C.len, C.vert ⟨k, hk⟩ = v := by
    obtain ⟨j, hj⟩ := C.surj v
    exact ⟨j.1, j.2, hj⟩
  exact ⟨Nat.find h, (Nat.find_spec h).1⟩

lemma EulerianTourCycle.vert_minIndex {V : Type*} {T : SimpleGraph V}
    (C : EulerianTourCycle T) (v : V) : C.vert (C.minIndex v) = v := by
  classical
  have h : ∃ k : ℕ, ∃ hk : k < C.len, C.vert ⟨k, hk⟩ = v := by
    obtain ⟨j, hj⟩ := C.surj v
    exact ⟨j.1, j.2, hj⟩
  exact (Nat.find_spec h).2

lemma EulerianTourCycle.minIndex_injective {V : Type*} {T : SimpleGraph V}
    (C : EulerianTourCycle T) : Function.Injective C.minIndex := by
  intro u v huv
  have := congrArg C.vert huv
  simpa only [C.vert_minIndex] using this

/-- Directed walk in `T` starting at cyclic index `i` and taking `d` steps along `C`. -/
def EulerianTourCycle.arcWalk {V : Type*} {T : SimpleGraph V} (C : EulerianTourCycle T) :
    ∀ (i : Fin C.len) (d : ℕ),
      T.Walk (C.vert i) (C.vert ⟨(i.1 + d) % C.len, Nat.mod_lt _ C.len_pos⟩)
  | i, 0 => Walk.nil.copy rfl (by congr 1; ext; simp [Nat.mod_eq_of_lt i.2])
  | i, d + 1 =>
    let next : Fin C.len := ⟨(i.1 + 1) % C.len, Nat.mod_lt _ C.len_pos⟩
    (Walk.cons (C.adj_next i) (C.arcWalk next d)).copy rfl (by
      congr 1
      ext
      simp only [next, Nat.mod_add_mod]
      ring_nf)

lemma EulerianTourCycle.walkWeight_arcWalk {V : Type*} {T : SimpleGraph V}
    (C : EulerianTourCycle T) (w : Sym2 V → ℝ) :
    ∀ (i : Fin C.len) (d : ℕ),
      walkWeight w (C.arcWalk i d) =
        ∑ m ∈ Finset.range d, C.edgeWeight w ⟨(i.1 + m) % C.len, Nat.mod_lt _ C.len_pos⟩
  | i, 0 => by
    unfold EulerianTourCycle.arcWalk
    rw [walkWeight_copy, walkWeight_nil]
    simp
  | i, d + 1 => by
    unfold EulerianTourCycle.arcWalk
    rw [walkWeight_copy, walkWeight_cons, C.walkWeight_arcWalk w _ d]
    rw [Finset.sum_range_succ', add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun m _ => ?_
      congr 1
      ext
      simp only [Nat.mod_add_mod]
      ring_nf
    · congr 1
      ext
      simp [Nat.mod_eq_of_lt i.2]

private lemma length_consecutivePairs {α : Type*} :
    ∀ (l : List α), l.consecutivePairs.length = l.length - 1
  | [] => by simp
  | [_] => by simp
  | a :: b :: tl => by
    simp only [List.consecutivePairs_cons_cons, List.length_cons]
    have ih := length_consecutivePairs (b :: tl)
    simp only [List.length_cons] at ih
    omega

private lemma list_getElem_consecutivePairs {α : Type*} :
    ∀ (l : List α) (i : ℕ) (hi : i < l.consecutivePairs.length),
      l.consecutivePairs[i] =
        (l[i]'(by have := length_consecutivePairs l; omega),
         l[i + 1]'(by have := length_consecutivePairs l; omega))
  | [], i, hi => by simp at hi
  | [_], i, hi => by simp at hi
  | a :: b :: tl, 0, _ => by simp
  | a :: b :: tl, i + 1, hi => by
    simp only [List.consecutivePairs_cons_cons, List.getElem_cons_succ]
    exact list_getElem_consecutivePairs (b :: tl) i (by
      simp only [List.consecutivePairs_cons_cons, List.length_cons] at hi
      exact Nat.lt_of_succ_lt_succ hi)

/-- Every finite tree `T` on `n ≥ 2` vertices admits an Eulerian tour cycle of length
`t = 2 * (n - 1)` (Definition 3.3), built via Hierholzer's algorithm
(`Cslib.Algorithms.Lean.Euler.eulerCircuit`) on the doubled edge list of `T`. -/
theorem exists_eulerianTourCycle {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hn : 2 ≤ Fintype.card V) (r : V) :
    ∃ C : EulerianTourCycle T, C.len = 2 * (Fintype.card V - 1) := by
  classical
  have hex_pair : ∀ e : Sym2 V, e ∈ T.edgeFinset →
      ∃ p : V × V, s(p.1, p.2) = e ∧ T.Adj p.1 p.2 :=
    fun e he => by
      rw [SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ a b => exact ⟨(a, b), rfl, he⟩
  let orient : Sym2 V → V × V := fun e =>
    if he : e ∈ T.edgeFinset then (hex_pair e he).choose else (r, r)
  let baseEdges : List (V × V) := T.edgeFinset.toList.map orient
  have hbase_undir :
      baseEdges.map Cslib.Algorithms.Lean.Euler.undirected = T.edgeFinset.toList := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id T.edgeFinset.toList]
    refine List.map_congr_left fun e he => ?_
    have he' : e ∈ T.edgeFinset := Finset.mem_toList.mp he
    simp only [Function.comp_apply, id_eq, orient, dite_eq_left he',
      Cslib.Algorithms.Lean.Euler.undirected]
    exact (hex_pair e he').choose_spec.1
  have hbase_adj : ∀ p ∈ baseEdges, T.Adj p.1 p.2 := by
    intro p hp
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
    have he' : e ∈ T.edgeFinset := Finset.mem_toList.mp he
    simp only [orient, dite_eq_left he']
    exact (hex_pair e he').choose_spec.2
  have hcard_edges : T.edgeFinset.card = Fintype.card V - 1 := by
    have htree := (SimpleGraph.isTree_iff_connected_and_card (G := T)).mp hT
    have hc1 : Nat.card T.edgeSet = T.edgeFinset.card := by
      rw [← T.coe_edgeFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    have hc2 : Nat.card V = Fintype.card V := Nat.card_eq_fintype_card
    omega
  let H : List (V × V) := baseEdges ++ baseEdges
  have hH_len : H.length = 2 * (Fintype.card V - 1) := by
    simp only [H, List.length_append, baseEdges, List.length_map, Finset.length_toList, hcard_edges]
    omega
  have hH_even : ∀ x : V, Even (Cslib.Algorithms.Lean.Euler.degree H x) := fun x => by
    rw [Cslib.Algorithms.Lean.Euler.degree_append]
    exact ⟨Cslib.Algorithms.Lean.Euler.degree baseEdges x, rfl⟩
  have hEqv_of_adj : ∀ {a b : V}, T.Adj a b →
      Relation.EqvGen (fun x y => (x, y) ∈ H) a b := by
    intro a b hab
    have hmem : s(a, b) ∈ T.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hab
    have hin : s(a, b) ∈ baseEdges.map Cslib.Algorithms.Lean.Euler.undirected := by
      rw [hbase_undir]
      exact Finset.mem_toList.mpr hmem
    obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp hin
    have hpH : p ∈ H := List.mem_append_left _ hp
    simp only [Cslib.Algorithms.Lean.Euler.undirected] at hpeq
    rcases Sym2.eq_iff.mp hpeq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Relation.EqvGen.rel _ _ hpH
    · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hpH)
  have hEqv_all : ∀ a b : V, Relation.EqvGen (fun x y => (x, y) ∈ H) a b := by
    intro a b
    obtain ⟨p⟩ := hT.connected a b
    induction p with
    | nil => exact Relation.EqvGen.refl _
    | cons hadj _ ih => exact Relation.EqvGen.trans _ _ _ (hEqv_of_adj hadj) ih
  have hH_conn : ∀ e ∈ H, Relation.EqvGen (fun x y => (x, y) ∈ H) e.1 r :=
    fun e _ => hEqv_all e.1 r
  let tour : List V := Cslib.Algorithms.Lean.Euler.eulerCircuit H r
  have htour : Cslib.Algorithms.Lean.Euler.IsEulerCircuit H r tour :=
    Cslib.Algorithms.Lean.Euler.isEulerCircuit_eulerCircuit hH_even hH_conn
  let t : ℕ := 2 * (Fintype.card V - 1)
  have ht_pos : 0 < t := by omega
  have hcp_len : tour.consecutivePairs.length = t := by
    have h1 := htour.perm.length_eq
    simp only [List.length_map] at h1
    omega
  have htour_ne : tour ≠ [] := by
    intro hnil
    have := htour.head
    simp [hnil] at this
  have htour_len : tour.length = t + 1 := by
    have h1 := length_consecutivePairs tour
    have hpos : 0 < tour.length := List.length_pos_of_ne_nil htour_ne
    omega
  have hhead : tour[0]'(by omega) = r := by
    have := htour.head
    rw [List.head?_eq_some_iff] at this
    obtain ⟨tl, htl⟩ := this
    simp [htl]
  have hlast : tour[t]'(by omega) = r := by
    have := htour.getLast
    rw [List.getLast?_eq_some_getLast htour_ne] at this
    have heq : tour.getLast htour_ne = r := Option.some.inj this
    rw [List.getLast_eq_getElem] at heq
    simpa [htour_len] using heq
  have hpair_eq : ∀ j : Fin t,
      (tour[j.1]'(by omega),
       tour[(j.1 + 1) % t]'(by have := Nat.mod_lt (j.1 + 1) ht_pos; omega)) =
        tour.consecutivePairs[j.1]'(by omega) := by
    intro j
    rw [list_getElem_consecutivePairs tour j.1 (by omega)]
    refine Prod.ext rfl ?_
    by_cases hlt : j.1 + 1 < t
    · simp [Nat.mod_eq_of_lt hlt]
    · have hjeq : j.1 + 1 = t := by omega
      simp only [hjeq, Nat.mod_self]
      rw [hhead, hlast]
  refine ⟨{
    len := t
    len_pos := ht_pos
    vert := fun j => tour[j.1]'(by omega)
    adj_next := fun j => by
      have hcp := hpair_eq j
      have hmem : tour.consecutivePairs[j.1]'(by omega) ∈ tour.consecutivePairs :=
        List.getElem_mem _
      have hund : Cslib.Algorithms.Lean.Euler.undirected
          (tour.consecutivePairs[j.1]'(by omega)) ∈
            H.map Cslib.Algorithms.Lean.Euler.undirected :=
        htour.perm.subset (List.mem_map_of_mem hmem)
      obtain ⟨p, hpH, hpeq⟩ := List.mem_map.mp hund
      have hp_base : p ∈ baseEdges := by
        rcases List.mem_append.mp hpH with h | h <;> exact h
      have hp_adj : T.Adj p.1 p.2 := hbase_adj p hp_base
      rw [← hcp] at hpeq
      simp only [Cslib.Algorithms.Lean.Euler.undirected] at hpeq
      rcases Sym2.eq_iff.mp hpeq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h1 ▸ h2 ▸ hp_adj
      · exact h1 ▸ h2 ▸ hp_adj.symm
    surj := fun v => by
      have hv_tour : v ∈ tour :=
        Cslib.Algorithms.Lean.Euler.mem_of_isEulerCircuit htour (hEqv_all v r)
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv_tour
      by_cases hit : i < t
      · exact ⟨⟨i, hit⟩, rfl⟩
      · have hieq : i = t := by omega
        subst hieq
        refine ⟨⟨0, ht_pos⟩, ?_⟩
        dsimp only
        rw [hhead, hlast]
    sum_weights_eq := fun w => by
      have hsymm : ∀ a b : V, w s(a, b) = w s(b, a) := fun a b => by rw [Sym2.eq_swap]
      have hsum_cp := Cslib.Algorithms.Lean.Euler.sum_map_consecutivePairs_eq
        (β := ℝ) (δ := fun a b => w s(a, b)) hsymm htour
      have hlhs :
          (∑ j : Fin t, w s(tour[j.1]'(by omega),
            tour[(j.1 + 1) % t]'(by have := Nat.mod_lt (j.1 + 1) ht_pos; omega))) =
          (tour.consecutivePairs.map fun e => w s(e.1, e.2)).sum := by
        have hfin : (tour.consecutivePairs.map fun e => w s(e.1, e.2)).sum =
            ∑ j : Fin t, (fun e : V × V => w s(e.1, e.2))
              (tour.consecutivePairs[j.1]'(by omega)) := by
          rw [← List.sum_ofFn]
          congr 1
          refine List.ext_getElem (by simp [hcp_len]) fun i hi1 hi2 => ?_
          simp
        rw [hfin]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← hpair_eq j]
      rw [hlhs, hsum_cp]
      have hH_sum : (H.map fun e : V × V => w s(e.1, e.2)).sum =
          2 * (baseEdges.map fun e : V × V => w s(e.1, e.2)).sum := by
        simp only [H, List.map_append, List.sum_append]
        ring
      have hbase_sum : (baseEdges.map fun e : V × V => w s(e.1, e.2)).sum = T.edgeWeightSum w := by
        have hmap : (baseEdges.map fun e : V × V => w s(e.1, e.2)) =
            (baseEdges.map Cslib.Algorithms.Lean.Euler.undirected).map w :=
          (List.map_map (f := Cslib.Algorithms.Lean.Euler.undirected) (g := w)
            (l := baseEdges)).symm
        rw [hmap, hbase_undir, SimpleGraph.edgeWeightSum_eq_sum_edgeFinset]
        exact Finset.sum_map_toList T.edgeFinset w
      rw [hH_sum, hbase_sum]
  }, rfl⟩

end EulerianTourCycleDef

section ContractedCycleAndCharging

variable {V : Type*}

/-- Strictly increasing embedding of the `|S|` minimum-index positions of `S` inside `Fin C.len`. -/
noncomputable def contractedPos {T : SimpleGraph V} (C : EulerianTourCycle T) (S : Finset V) :
    Fin S.card ↪o Fin C.len := by
  classical
  exact (S.image C.minIndex).orderEmbOfFin (Finset.card_image_of_injective S C.minIndex_injective)

/-- **Definition 3.4 (Contracted vertices)** (`\label{defn:cetc}`, `main.tex:426`):
the `j`-th vertex `v^π_j` of the contracted Eulerian tour cycle on active set `S`. -/
noncomputable def contractedVert {T : SimpleGraph V} (C : EulerianTourCycle T) (S : Finset V)
    (j : Fin S.card) : V :=
  C.vert (contractedPos C S j)

lemma contractedVert_mem {T : SimpleGraph V} (C : EulerianTourCycle T) (S : Finset V)
    (j : Fin S.card) : contractedVert C S j ∈ S := by
  classical
  have hmem : contractedPos C S j ∈ S.image C.minIndex := by
    unfold contractedPos
    exact Finset.orderEmbOfFin_mem _ _ j
  obtain ⟨u, hu, hju⟩ := Finset.mem_image.mp hmem
  rw [contractedVert, ← hju, C.vert_minIndex]
  exact hu

lemma contractedVert_injective {T : SimpleGraph V} (C : EulerianTourCycle T) (S : Finset V) :
    Function.Injective (contractedVert C S) := by
  classical
  intro j₁ j₂ hj
  have h1 : contractedPos C S j₁ ∈ S.image C.minIndex := by
    unfold contractedPos
    exact Finset.orderEmbOfFin_mem _ _ j₁
  have h2 : contractedPos C S j₂ ∈ S.image C.minIndex := by
    unfold contractedPos
    exact Finset.orderEmbOfFin_mem _ _ j₂
  obtain ⟨u₁, _, hu₁⟩ := Finset.mem_image.mp h1
  obtain ⟨u₂, _, hu₂⟩ := Finset.mem_image.mp h2
  have hu : u₁ = u₂ := by
    have : C.vert (contractedPos C S j₁) = C.vert (contractedPos C S j₂) := hj
    rw [← hu₁, ← hu₂, C.vert_minIndex, C.vert_minIndex] at this
    exact this
  subst hu
  exact (contractedPos C S).injective (hu₁.symm.trans hu₂)

lemma contractedVert_surj_on {T : SimpleGraph V} (C : EulerianTourCycle T) (S : Finset V)
    {u : V} (hu : u ∈ S) : ∃ j : Fin S.card, contractedVert C S j = u := by
  classical
  have hmem : C.minIndex u ∈ S.image C.minIndex := Finset.mem_image_of_mem _ hu
  have hrange : Set.range (contractedPos C S) = ↑(S.image C.minIndex) := by
    unfold contractedPos
    exact Finset.range_orderEmbOfFin _ _
  have : C.minIndex u ∈ Set.range (contractedPos C S) := by
    rw [hrange]
    exact Finset.mem_coe.mpr hmem
  obtain ⟨j, hj⟩ := this
  exact ⟨j, by rw [contractedVert, hj, C.vert_minIndex]⟩

/-- Number of steps along `C` from `contractedPos C S j` to the next contracted vertex. -/
noncomputable def contractedArcLen {T : SimpleGraph V} (C : EulerianTourCycle T) (S : Finset V)
    (j : Fin S.card) : ℕ :=
  if hlt : j.1 + 1 < S.card then
    (contractedPos C S ⟨j.1 + 1, hlt⟩).1 - (contractedPos C S j).1
  else
    C.len - (contractedPos C S j).1 + (contractedPos C S ⟨0, Nat.zero_lt_of_lt j.2⟩).1

lemma contractedPos_add_arcLen_mod {T : SimpleGraph V} (C : EulerianTourCycle T) (S : Finset V)
    (j : Fin S.card) :
    ((contractedPos C S j).1 + contractedArcLen C S j) % C.len =
      (contractedPos C S ⟨(j.1 + 1) % S.card, Nat.mod_lt _ (Nat.zero_lt_of_lt j.2)⟩).1 := by
  unfold contractedArcLen
  by_cases hlt : j.1 + 1 < S.card
  · rw [dite_eq_left hlt]
    have hmono : (contractedPos C S j).1 < (contractedPos C S ⟨j.1 + 1, hlt⟩).1 :=
      (contractedPos C S).strictMono (show j < ⟨j.1 + 1, hlt⟩ from Nat.lt_succ_self j.1)
    have hadd : (contractedPos C S j).1 +
        ((contractedPos C S ⟨j.1 + 1, hlt⟩).1 - (contractedPos C S j).1) =
        (contractedPos C S ⟨j.1 + 1, hlt⟩).1 := Nat.add_sub_of_le hmono.le
    rw [hadd, Nat.mod_eq_of_lt (contractedPos C S ⟨j.1 + 1, hlt⟩).2]
    have hfin : (⟨j.1 + 1, hlt⟩ : Fin S.card) =
        ⟨(j.1 + 1) % S.card, Nat.mod_lt _ (Nat.zero_lt_of_lt j.2)⟩ :=
      Fin.ext (Nat.mod_eq_of_lt hlt).symm
    rw [hfin]
  · rw [dite_eq_right hlt]
    have hjeq : j.1 + 1 = S.card := by omega
    have hle : (contractedPos C S j).1 ≤ C.len := (contractedPos C S j).2.le
    have hadd : (contractedPos C S j).1 +
        (C.len - (contractedPos C S j).1 + (contractedPos C S ⟨0, Nat.zero_lt_of_lt j.2⟩).1) =
        C.len + (contractedPos C S ⟨0, Nat.zero_lt_of_lt j.2⟩).1 := by omega
    rw [hadd, Nat.add_mod_left,
      Nat.mod_eq_of_lt (contractedPos C S ⟨0, Nat.zero_lt_of_lt j.2⟩).2]
    have hfin : (⟨0, Nat.zero_lt_of_lt j.2⟩ : Fin S.card) =
        ⟨(j.1 + 1) % S.card, Nat.mod_lt _ (Nat.zero_lt_of_lt j.2)⟩ :=
      Fin.ext (by simp [hjeq])
    rw [hfin]

/-- **Definition 3.4 (Contracted edge weight)** (`\label{defn:cetc}`, `main.tex:427`):
sum of edge weights along the directed arc in `C` from `v^π_j` to `v^π_{j+1}`. -/
noncomputable def contractedEdgeWeight {T : SimpleGraph V} (C : EulerianTourCycle T)
    (w : Sym2 V → ℝ) (S : Finset V) (j : Fin S.card) : ℝ :=
  ∑ m ∈ Finset.range (contractedArcLen C S j),
    C.edgeWeight w ⟨((contractedPos C S j).1 + m) % C.len, Nat.mod_lt _ C.len_pos⟩

lemma contractedEdgeWeight_nonneg {T : SimpleGraph V} (C : EulerianTourCycle T)
    {w : Sym2 V → ℝ} (hw : ∀ e, 0 ≤ w e) (S : Finset V) (j : Fin S.card) :
    0 ≤ contractedEdgeWeight C w S j :=
  Finset.sum_nonneg fun _ _ => hw _

/-- The sum of all contracted edge weights around `C_i` equals `2 * w(T)` (used in Claim 3.8,
`main.tex:562`). -/
theorem sum_contractedEdgeWeight_eq {T : SimpleGraph V} (C : EulerianTourCycle T)
    (w : Sym2 V → ℝ) {S : Finset V} (hS : S.Nonempty) :
    ∑ j : Fin S.card, contractedEdgeWeight C w S j = 2 * T.edgeWeightSum w := by
  have hcard_pos : 0 < S.card := Finset.card_pos.mpr hS
  let p0 : ℕ := (contractedPos C S ⟨0, hcard_pos⟩).1
  let pref : ℕ → ℝ := fun k =>
    ∑ m ∈ Finset.range k, C.edgeWeight w ⟨(p0 + m) % C.len, Nat.mod_lt _ C.len_pos⟩
  have hrange_split : ∀ a b : ℕ, a ≤ b →
      ∑ m ∈ Finset.range (b - a), C.edgeWeight w ⟨(p0 + a + m) % C.len, Nat.mod_lt _ C.len_pos⟩ =
        pref b - pref a := by
    intro a b hab
    have hsum : pref b = pref a +
        ∑ m ∈ Finset.range (b - a),
          C.edgeWeight w ⟨(p0 + a + m) % C.len, Nat.mod_lt _ C.len_pos⟩ := by
      have hba : b = a + (b - a) := (Nat.add_sub_of_le hab).symm
      conv_lhs => rw [show pref b = ∑ m ∈ Finset.range (a + (b - a)),
        C.edgeWeight w ⟨(p0 + m) % C.len, Nat.mod_lt _ C.len_pos⟩ by rw [← hba]]
      rw [Finset.sum_range_add]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      congr 1
      ext
      simp [Nat.add_assoc]
    linarith
  let offset : ℕ → ℕ := fun k =>
    if hk : k < S.card then (contractedPos C S ⟨k, hk⟩).1 - p0 else C.len
  have hterm : ∀ j : Fin S.card,
      contractedEdgeWeight C w S j = pref (offset (j.1 + 1)) - pref (offset j.1) := by
    intro j
    have hp0_le : p0 ≤ (contractedPos C S j).1 :=
      (contractedPos C S).monotone (Nat.zero_le j.1)
    have hpos_eq : p0 + ((contractedPos C S j).1 - p0) = (contractedPos C S j).1 :=
      Nat.add_sub_of_le hp0_le
    have hoff_j : offset j.1 = (contractedPos C S j).1 - p0 := by
      simp only [offset, dite_eq_left j.2, Fin.eta]
    unfold contractedEdgeWeight contractedArcLen
    by_cases hlt : j.1 + 1 < S.card
    · rw [dite_eq_left hlt]
      have hmono : (contractedPos C S j).1 ≤ (contractedPos C S ⟨j.1 + 1, hlt⟩).1 :=
        (contractedPos C S).monotone (Nat.le_succ j.1)
      have hoff_succ : offset (j.1 + 1) = (contractedPos C S ⟨j.1 + 1, hlt⟩).1 - p0 := by
        simp only [offset, dite_eq_left hlt]
      have hsub : (contractedPos C S ⟨j.1 + 1, hlt⟩).1 - (contractedPos C S j).1 =
          offset (j.1 + 1) - offset j.1 := by
        rw [hoff_succ, hoff_j]
        omega
      have hoff_le : offset j.1 ≤ offset (j.1 + 1) := by
        rw [hoff_succ, hoff_j]
        omega
      rw [hsub]
      have hcongr : ∀ m : ℕ, (contractedPos C S j).1 + m = p0 + offset j.1 + m := fun m => by
        rw [hoff_j, hpos_eq]
      simp_rw [hcongr]
      exact hrange_split _ _ hoff_le
    · rw [dite_eq_right hlt]
      have hoff_succ : offset (j.1 + 1) = C.len := by
        simp only [offset, dite_eq_right hlt]
      have hsub : C.len - (contractedPos C S j).1 + p0 = offset (j.1 + 1) - offset j.1 := by
        rw [hoff_succ, hoff_j]
        have := (contractedPos C S j).2
        omega
      have hoff_le : offset j.1 ≤ offset (j.1 + 1) := by
        rw [hoff_succ, hoff_j]
        have := (contractedPos C S j).2
        omega
      change ∑ m ∈ Finset.range (C.len - (contractedPos C S j).1 + p0),
          C.edgeWeight w ⟨((contractedPos C S j).1 + m) % C.len, Nat.mod_lt _ C.len_pos⟩ = _
      rw [hsub]
      have hcongr : ∀ m : ℕ, (contractedPos C S j).1 + m = p0 + offset j.1 + m := fun m => by
        rw [hoff_j, hpos_eq]
      simp_rw [hcongr]
      exact hrange_split _ _ hoff_le
  have htele : ∑ j : Fin S.card, contractedEdgeWeight C w S j = pref C.len := by
    simp_rw [hterm]
    rw [Fin.sum_univ_eq_sum_range (fun k => pref (offset (k + 1)) - pref (offset k)) S.card]
    rw [Finset.sum_range_sub (fun k => pref (offset k)) S.card]
    have h0 : offset 0 = 0 := by simp [offset, hcard_pos, p0]
    have hlast : offset S.card = C.len := by simp [offset]
    rw [h0, hlast]
    simp [pref]
  rw [htele]
  have hshift : pref C.len = ∑ j : Fin C.len, C.edgeWeight w j := by
    let e : Fin C.len ≃ Fin C.len :=
      { toFun := fun j => ⟨(p0 + j.1) % C.len, Nat.mod_lt _ C.len_pos⟩
        invFun := fun j => ⟨(j.1 + C.len - p0 % C.len) % C.len, Nat.mod_lt _ C.len_pos⟩
        left_inv := fun j => by
          ext
          dsimp only
          have hmod : p0 % C.len < C.len := Nat.mod_lt _ C.len_pos
          have h1 : (p0 + j.1) % C.len = (p0 % C.len + j.1) % C.len := by
            rw [Nat.add_mod, Nat.mod_eq_of_lt j.2]
          rw [h1]
          by_cases hlt : p0 % C.len + j.1 < C.len
          · rw [Nat.mod_eq_of_lt hlt]
            have : p0 % C.len + j.1 + C.len - p0 % C.len = C.len + j.1 := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt j.2]
          · have h2 : (p0 % C.len + j.1) % C.len = p0 % C.len + j.1 - C.len := by
              have : p0 % C.len + j.1 = C.len + (p0 % C.len + j.1 - C.len) := by omega
              conv_lhs => rw [this]
              rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
            rw [h2]
            have : p0 % C.len + j.1 - C.len + C.len - p0 % C.len = j.1 := by omega
            rw [this, Nat.mod_eq_of_lt j.2]
        right_inv := fun j => by
          ext
          dsimp only
          have hmod : p0 % C.len < C.len := Nat.mod_lt _ C.len_pos
          have h1 : (p0 + (j.1 + C.len - p0 % C.len) % C.len) % C.len =
              (p0 % C.len + (j.1 + C.len - p0 % C.len)) % C.len := by
            rw [Nat.add_mod_mod, Nat.mod_add_mod]
          rw [h1]
          have : p0 % C.len + (j.1 + C.len - p0 % C.len) = C.len + j.1 := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt j.2] }
    rw [← Equiv.sum_comp e (fun j => C.edgeWeight w j)]
    exact (Fin.sum_univ_eq_sum_range (fun m =>
      C.edgeWeight w ⟨(p0 + m) % C.len, Nat.mod_lt _ C.len_pos⟩) C.len).symm
  rw [hshift]
  exact C.sum_weights_eq w

/-- Weight `w_i(v^π_j, v^π_{j + k mod t_i})` of the `k`-edge clockwise directed path in `C_i`
starting at `v^π_j` (`main.tex:433`). -/
noncomputable def contractedPathWeight {T : SimpleGraph V} (C : EulerianTourCycle T)
    (w : Sym2 V → ℝ) (S : Finset V) (j : Fin S.card) (k : ℕ) : ℝ :=
  ∑ m ∈ Finset.range k,
    contractedEdgeWeight C w S ⟨(j.1 + m) % S.card, Nat.mod_lt _ (Nat.zero_lt_of_lt j.2)⟩

/-- Realizing a `k`-step clockwise path in `C_i` as a walk in `T` of identical weight. -/
lemma exists_walk_contractedPathWeight {T : SimpleGraph V} (C : EulerianTourCycle T)
    (w : Sym2 V → ℝ) (S : Finset V) :
    ∀ (k : ℕ) (j : Fin S.card),
      ∃ p : T.Walk (contractedVert C S j)
        (contractedVert C S ⟨(j.1 + k) % S.card, Nat.mod_lt _ (Nat.zero_lt_of_lt j.2)⟩),
        walkWeight w p = contractedPathWeight C w S j k := by
  intro k
  induction k with
  | zero =>
    intro j
    have heq : (⟨(j.1 + 0) % S.card, Nat.mod_lt _ (Nat.zero_lt_of_lt j.2)⟩ : Fin S.card) = j := by
      ext
      simp [Nat.mod_eq_of_lt j.2]
    refine ⟨Walk.nil.copy rfl (by rw [heq]), ?_⟩
    rw [walkWeight_copy, walkWeight_nil]
    simp [contractedPathWeight]
  | succ k ih =>
    intro j
    have hpos : 0 < S.card := Nat.zero_lt_of_lt j.2
    let j1 : Fin S.card := ⟨(j.1 + 1) % S.card, Nat.mod_lt _ hpos⟩
    have hstep_end :
        C.vert ⟨((contractedPos C S j).1 + contractedArcLen C S j) % C.len,
          Nat.mod_lt _ C.len_pos⟩ = contractedVert C S j1 := by
      simp only [contractedVert, j1]
      congr 1
      ext
      exact contractedPos_add_arcLen_mod C S j
    have hstep_start : C.vert (contractedPos C S j) = contractedVert C S j := rfl
    let p1 : T.Walk (contractedVert C S j) (contractedVert C S j1) :=
      (C.arcWalk (contractedPos C S j) (contractedArcLen C S j)).copy hstep_start hstep_end
    have hp1_wt : walkWeight w p1 = contractedEdgeWeight C w S j := by
      simp only [p1]
      rw [walkWeight_copy, C.walkWeight_arcWalk]
      rfl
    obtain ⟨p2, hp2_wt⟩ := ih j1
    have hmod_end :
        (⟨(j1.1 + k) % S.card, Nat.mod_lt _ hpos⟩ : Fin S.card) =
          ⟨(j.1 + (k + 1)) % S.card, Nat.mod_lt _ hpos⟩ := by
      ext
      simp only [j1, Nat.mod_add_mod]
      ring_nf
    refine ⟨(p1.append p2).copy rfl (by rw [hmod_end]), ?_⟩
    rw [walkWeight_copy, walkWeight_append, hp1_wt, hp2_wt]
    unfold contractedPathWeight
    rw [Finset.sum_range_succ', add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun m _ => ?_
      congr 1
      ext
      simp only [j1, Nat.mod_add_mod]
      ring_nf
    · congr 1
      ext
      simp [Nat.mod_eq_of_lt j.2]

/-- Core inequality behind Claim 3.6 (`main.tex:506–510`): for any tree `T ≤ G` of diameter at
most `h` and nonnegative edge weights `w`, the $h$-hop distance in `G` between two vertices of `C_i`
is bounded above by the weight of the clockwise directed path between them in `C_i`. -/
lemma hopDist_le_contractedPathWeight [Finite V] {G T : SimpleGraph V} {h : ℕ}
    (hT : IsLengthConstrainedSpanningTree G h T) (C : EulerianTourCycle T)
    {w : Sym2 V → ℝ} (hw : ∀ e, 0 ≤ w e) (S : Finset V) (j : Fin S.card) (k : ℕ) :
    hopDist G w h (contractedVert C S j)
      (contractedVert C S ⟨(j.1 + k) % S.card, Nat.mod_lt _ (Nat.zero_lt_of_lt j.2)⟩) ≤
      contractedPathWeight C w S j k := by
  classical
  obtain ⟨p, hp_wt⟩ := exists_walk_contractedPathWeight C w S k j
  let q := p.bypass
  have hq_path : q.IsPath := p.bypass_isPath
  have hq_len : q.length ≤ h := by
    have htree : T.IsTree := hT.isTree
    obtain ⟨qmin, hqmin_len⟩ := htree.connected.exists_walk_length_eq_edist
      (contractedVert C S j)
      (contractedVert C S ⟨(j.1 + k) % S.card, Nat.mod_lt _ (Nat.zero_lt_of_lt j.2)⟩)
    have hqmin_bypass_le : qmin.bypass.length ≤ qmin.length := Walk.length_bypass_le_length qmin
    have hsub : Subsingleton (T.Path (contractedVert C S j)
        (contractedVert C S ⟨(j.1 + k) % S.card, Nat.mod_lt _ (Nat.zero_lt_of_lt j.2)⟩)) :=
      htree.isAcyclic.subsingleton_path _ _
    have heq_path : q = qmin.bypass :=
      congrArg Subtype.val
        (@Subsingleton.elim _ hsub ⟨q, hq_path⟩ ⟨qmin.bypass, qmin.bypass_isPath⟩)
    have hdist_le : T.edist (contractedVert C S j)
        (contractedVert C S ⟨(j.1 + k) % S.card, Nat.mod_lt _ (Nat.zero_lt_of_lt j.2)⟩) ≤ h :=
      SimpleGraph.edist_le_ediam.trans hT.ediam_le
    have hqmin_h : qmin.length ≤ h := by
      have : (qmin.length : ℕ∞) ≤ (h : ℕ∞) := hqmin_len ▸ hdist_le
      exact_mod_cast this
    rw [heq_path]
    exact hqmin_bypass_le.trans hqmin_h
  let qG : G.Walk (contractedVert C S j)
      (contractedVert C S ⟨(j.1 + k) % S.card, Nat.mod_lt _ (Nat.zero_lt_of_lt j.2)⟩) :=
    q.mapLe hT.le
  have hqG_len : qG.length ≤ h := by
    simpa [qG] using hq_len
  have hqG_wt : walkWeight w qG = walkWeight w q := walkWeight_mapLe hT.le w q
  calc
    hopDist G w h _ _ ≤ walkWeight w qG := hopDist_le_walkWeight G w qG hqG_len
    _ = walkWeight w q := hqG_wt
    _ ≤ walkWeight w p := walkWeight_bypass_le hw p
    _ = contractedPathWeight C w S j k := hp_wt

private lemma exists_sampled_offset {T : SimpleGraph V} (C : EulerianTourCycle T)
    {S Scurr : Finset V} (hsub : Scurr ⊆ S) (hcurr : Scurr.Nonempty) (j : Fin S.card) :
    ∃ k : ℕ, k < S.card ∧
      contractedVert C S ⟨(j.1 + k) % S.card, Nat.mod_lt _ (Nat.zero_lt_of_lt j.2)⟩ ∈ Scurr := by
  obtain ⟨u, hu⟩ := hcurr
  obtain ⟨j', hj'⟩ := contractedVert_surj_on C S (hsub hu)
  let k : ℕ := (j'.1 + S.card - j.1) % S.card
  have hpos : 0 < S.card := Nat.zero_lt_of_lt j.2
  refine ⟨k, Nat.mod_lt _ hpos, ?_⟩
  have hmod : (j.1 + k) % S.card = j'.1 := by
    simp only [k]
    rw [Nat.add_mod_mod]
    have : j.1 + (j'.1 + S.card - j.1) = S.card + j'.1 := by omega
    rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt j'.2]
  have hfin : (⟨(j.1 + k) % S.card, Nat.mod_lt _ hpos⟩ : Fin S.card) = j' := Fin.ext hmod
  rw [hfin, hj']
  exact hu

/-- **Definition 3.5 (Clockwise distance to next sampled vertex)** (`\label{defn:etcharging}`,
`main.tex:445–451`): minimum `k` such that `v^π_{(j + k) mod t_i} ∈ Scurr`. -/
noncomputable def nextSampledSteps {T : SimpleGraph V} (C : EulerianTourCycle T)
    {S Scurr : Finset V} (hsub : Scurr ⊆ S) (hcurr : Scurr.Nonempty) (j : Fin S.card) : ℕ := by
  classical
  exact Nat.find (exists_sampled_offset C hsub hcurr j)

lemma nextSampledSteps_lt {T : SimpleGraph V} (C : EulerianTourCycle T)
    {S Scurr : Finset V} (hsub : Scurr ⊆ S) (hcurr : Scurr.Nonempty) (j : Fin S.card) :
    nextSampledSteps C hsub hcurr j < S.card := by
  classical
  unfold nextSampledSteps
  exact (Nat.find_spec (exists_sampled_offset C hsub hcurr j)).1

lemma nextSampledSteps_mem {T : SimpleGraph V} (C : EulerianTourCycle T)
    {S Scurr : Finset V} (hsub : Scurr ⊆ S) (hcurr : Scurr.Nonempty) (j : Fin S.card) :
    contractedVert C S
      ⟨(j.1 + nextSampledSteps C hsub hcurr j) % S.card,
        Nat.mod_lt _ (Nat.zero_lt_of_lt j.2)⟩ ∈ Scurr := by
  classical
  unfold nextSampledSteps
  exact (Nat.find_spec (exists_sampled_offset C hsub hcurr j)).2

lemma lt_nextSampledSteps_iff {T : SimpleGraph V} (C : EulerianTourCycle T)
    {S Scurr : Finset V} (hsub : Scurr ⊆ S) (hcurr : Scurr.Nonempty)
    (j : Fin S.card) {m : ℕ} (hm : m < S.card) :
    m < nextSampledSteps C hsub hcurr j ↔
      ∀ a ≤ m, contractedVert C S
        ⟨(j.1 + a) % S.card, Nat.mod_lt _ (Nat.zero_lt_of_lt j.2)⟩ ∉ Scurr := by
  classical
  constructor
  · intro hlt a ha
    have halt : a < nextSampledSteps C hsub hcurr j := lt_of_le_of_lt ha hlt
    have hnot := Nat.find_min (exists_sampled_offset C hsub hcurr j) halt
    intro hmem
    exact hnot ⟨lt_of_le_of_lt ha hm, hmem⟩
  · intro hall
    by_contra hle
    push Not at hle
    exact hall (nextSampledSteps C hsub hcurr j) hle (nextSampledSteps_mem C hsub hcurr j)

/-- **Definition 3.5 (`next_i`)** (`\label{defn:etcharging}`, `main.tex:446`): the first clockwise
sampled vertex from `v^π_j` in `C_i`. -/
noncomputable def nextSampled {T : SimpleGraph V} (C : EulerianTourCycle T)
    {S Scurr : Finset V} (hsub : Scurr ⊆ S) (hcurr : Scurr.Nonempty) (j : Fin S.card) : V :=
  contractedVert C S
    ⟨(j.1 + nextSampledSteps C hsub hcurr j) % S.card, Nat.mod_lt _ (Nat.zero_lt_of_lt j.2)⟩

lemma nextSampled_eq {T : SimpleGraph V} (C : EulerianTourCycle T)
    {S Scurr : Finset V} (hsub : Scurr ⊆ S) (hcurr : Scurr.Nonempty) (j : Fin S.card) :
    nextSampled C hsub hcurr j =
      contractedVert C S
        ⟨(j.1 + nextSampledSteps C hsub hcurr j) % S.card,
          Nat.mod_lt _ (Nat.zero_lt_of_lt j.2)⟩ := by rfl

lemma nextSampled_mem {T : SimpleGraph V} (C : EulerianTourCycle T)
    {S Scurr : Finset V} (hsub : Scurr ⊆ S) (hcurr : Scurr.Nonempty) (j : Fin S.card) :
    nextSampled C hsub hcurr j ∈ Scurr :=
  nextSampledSteps_mem C hsub hcurr j

/-- Charged weight `w_i(v^π_j, next_i(v^π_j))` for vertex `v^π_j` in round `i`. -/
noncomputable def chargingWeight {T : SimpleGraph V} (C : EulerianTourCycle T)
    (w : Sym2 V → ℝ) {S Scurr : Finset V} (hsub : Scurr ⊆ S) (hcurr : Scurr.Nonempty)
    (j : Fin S.card) : ℝ :=
  contractedPathWeight C w S j (nextSampledSteps C hsub hcurr j)

lemma chargingWeight_eq {T : SimpleGraph V} (C : EulerianTourCycle T)
    (w : Sym2 V → ℝ) {S Scurr : Finset V} (hsub : Scurr ⊆ S) (hcurr : Scurr.Nonempty)
    (j : Fin S.card) :
    chargingWeight C w hsub hcurr j =
      ∑ m ∈ Finset.range (nextSampledSteps C hsub hcurr j),
        contractedEdgeWeight C w S
          ⟨(j.1 + m) % S.card, Nat.mod_lt _ (Nat.zero_lt_of_lt j.2)⟩ := by rfl

lemma chargingWeight_eq_pathWeight {T : SimpleGraph V} (C : EulerianTourCycle T)
    (w : Sym2 V → ℝ) {S Scurr : Finset V} (hsub : Scurr ⊆ S) (hcurr : Scurr.Nonempty)
    (j : Fin S.card) :
    chargingWeight C w hsub hcurr j =
      contractedPathWeight C w S j (nextSampledSteps C hsub hcurr j) := by rfl

lemma chargingWeight_nonneg {T : SimpleGraph V} (C : EulerianTourCycle T)
    {w : Sym2 V → ℝ} (hw : ∀ e, 0 ≤ w e) {S Scurr : Finset V}
    (hsub : Scurr ⊆ S) (hcurr : Scurr.Nonempty) (j : Fin S.card) :
    0 ≤ chargingWeight C w hsub hcurr j := by
  rw [chargingWeight_eq]
  exact Finset.sum_nonneg fun _ _ => contractedEdgeWeight_nonneg C hw S _

/-- **Definition 3.5 (Eulerian Tour Charging, `Φ(C_i)`)** (`\label{defn:etcharging}`,
`main.tex:445–451`): total charging weight in round `i`. -/
noncomputable def chargingPotential {T : SimpleGraph V} (C : EulerianTourCycle T)
    (w : Sym2 V → ℝ) {S Scurr : Finset V} (hsub : Scurr ⊆ S) (hcurr : Scurr.Nonempty) : ℝ :=
  ∑ j : Fin S.card, chargingWeight C w hsub hcurr j

lemma chargingPotential_eq {T : SimpleGraph V} (C : EulerianTourCycle T)
    (w : Sym2 V → ℝ) {S Scurr : Finset V} (hsub : Scurr ⊆ S) (hcurr : Scurr.Nonempty) :
    chargingPotential C w hsub hcurr = ∑ j : Fin S.card, chargingWeight C w hsub hcurr j := by rfl

end ContractedCycleAndCharging

end Papers.arxiv_2410_08170
