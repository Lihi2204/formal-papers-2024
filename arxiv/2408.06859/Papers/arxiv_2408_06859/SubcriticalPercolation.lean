module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina Gantert, Timo Vilkas, "The averaging
   process on infinite graphs", arXiv:2408.06859v1, https://arxiv.org/abs/2408.06859. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.SetTheory.Descriptive.Defs
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Papers.arxiv_2408_06859.PoissonClock

import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bounded-Degree Balls, Subcritical Percolation Slicing, and Causal Clusters

This module formalizes finite metric balls in bounded-degree graphs, subcritical time-slicing of
edge Poisson clocks, almost-sure finiteness and expected size bounds (`≤ 2`) for single-slice
percolation clusters, and finite expected cardinality of multi-slice and first-passage
percolation (FPP) causal clusters.

## Main declarations

* `SimpleGraph.HasBoundedDegree.finite_edist_le`, `SimpleGraph.HasBoundedDegree.finite_ball`:
  finiteness of metric balls in bounded-degree graphs.
* `sliceCount`, `sliceGraph`, `sliceCluster`, `multiSliceCluster`, `fppCluster`: subcritical
  percolation slicing of `[0, t]` into intervals of length `≤ 1 / (2 (d + 1) r)` and the
  associated single-slice, multi-slice causal, and FPP causal clusters.
* `IsEdgePoissonClocks.ae_finite_sliceCluster`,
  `IsEdgePoissonClocks.lintegral_sliceCluster_le_two`: almost-sure finiteness and `≤ 2` expected
  cardinality of subcritical single-slice clusters.
* `fppCluster_subset_multiSliceCluster`, `IsEdgePoissonClocks.lintegral_multiSliceCluster_le`,
  `IsEdgePoissonClocks.lintegral_fppCluster_lt_top`: containment of the FPP causal cluster in the
  multi-slice cluster and finite expected cluster size (Corollary 2.3).

## Source correspondence

* `main.tex` (`arXiv:2408.06859v1`): Definition 1
  (`\label{basicdef}`, lines 131–149) and Corollary 2.3 (`\label{cordual}`, lines 253–261).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2408_06859

/-! ### Bounded-degree metric balls and subcritical percolation slicing -/

/-- In a graph of bounded degree `d`, every extended-distance closed ball `{u | G.edist v u ≤ R}`
is finite. -/
theorem SimpleGraph.HasBoundedDegree.finite_edist_le {V : Type*} {G : SimpleGraph V} {d : ℕ}
    (hG : G.HasBoundedDegree d) (v : V) (R : ℕ) :
    {u : V | G.edist v u ≤ R}.Finite := by
  induction R with
  | zero =>
    have heq : {u : V | G.edist v u ≤ (0 : ℕ)} = {v} := by
      ext u
      simp only [Set.mem_ofPred_eq, Nat.cast_zero, nonpos_iff_eq_zero, Set.mem_singleton_iff]
      rw [SimpleGraph.edist_eq_zero_iff, eq_comm]
    rw [heq]
    exact Set.finite_singleton v
  | succ R ih =>
    have hsub : {u : V | G.edist v u ≤ ((R + 1 : ℕ) : ℕ∞)} ⊆
        {u : V | G.edist v u ≤ (R : ℕ∞)} ∪
          ⋃ x ∈ {u : V | G.edist v u ≤ (R : ℕ∞)}, G.neighborSet x := by
      intro u hu
      simp only [Set.mem_ofPred_eq] at hu
      have hne : G.edist v u ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top (R + 1)) hu
      obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne
      have hlen : p.length ≤ R + 1 := by
        rw [← hp] at hu
        exact Nat.cast_le.mp hu
      obtain ⟨q, hq_eq⟩ : ∃ q, p.reverse = q := ⟨p.reverse, rfl⟩
      cases q with
      | nil =>
        left
        change G.edist v v ≤ (R : ℕ∞)
        rw [SimpleGraph.edist_self]
        exact bot_le
      | @cons _ x _ hux q' =>
        right
        refine Set.mem_iUnion₂.mpr ⟨x, ?_, hux.symm⟩
        simp only [Set.mem_ofPred_eq]
        have hq_len : (SimpleGraph.Walk.cons hux q').length ≤ R + 1 := by
          rw [← hq_eq, SimpleGraph.Walk.length_reverse]
          exact hlen
        simp only [SimpleGraph.Walk.length_cons] at hq_len
        have hq'_len : q'.reverse.length ≤ R := by
          rw [SimpleGraph.Walk.length_reverse]
          omega
        exact (SimpleGraph.edist_le q'.reverse).trans (Nat.cast_le.mpr hq'_len)
    exact (ih.union (ih.biUnion fun x _ ↦ hG.finite_neighborSet x)).subset hsub

/-- In a graph of bounded degree `d`, the reachable ball `{u | G.Reachable v u ∧ G.dist v u ≤ R}`
is finite. -/
theorem SimpleGraph.HasBoundedDegree.finite_reachable_ball {V : Type*} {G : SimpleGraph V} {d : ℕ}
    (hG : G.HasBoundedDegree d) (v : V) (R : ℕ) :
    {u : V | G.Reachable v u ∧ G.dist v u ≤ R}.Finite := by
  refine (SimpleGraph.HasBoundedDegree.finite_edist_le hG v R).subset fun u hu ↦ ?_
  simp only [Set.mem_ofPred_eq] at hu ⊢
  rw [← hu.1.coe_dist_eq_edist]
  exact Nat.cast_le.mpr hu.2

/-- In a connected graph of bounded degree `d`, every closed graph-metric ball
`{u | G.dist v u ≤ R}` is finite. -/
theorem SimpleGraph.HasBoundedDegree.finite_ball {V : Type*} {G : SimpleGraph V} {d : ℕ}
    (hG : G.HasBoundedDegree d) (hconn : G.Connected) (v : V) (R : ℕ) :
    {u : V | G.dist v u ≤ R}.Finite := by
  refine (SimpleGraph.HasBoundedDegree.finite_reachable_ball hG v R).subset fun u hu ↦ ?_
  exact ⟨hconn v u, hu⟩

/-- Number of subcritical percolation time slices used to subdivide `[0, t]` at rate `r` and
degree bound `d`. -/
def sliceCount (d : ℕ) (r t : ℝ) : ℕ :=
  Nat.ceil (2 * (d + 1 : ℝ) * r * t) + 1

/-- Unfolding lemma for `sliceCount`. -/
theorem sliceCount_def (d : ℕ) (r t : ℝ) :
    sliceCount d r t = Nat.ceil (2 * (d + 1 : ℝ) * r * t) + 1 :=
  rfl

/-- `sliceCount` is always at least `1`. -/
theorem one_le_sliceCount (d : ℕ) (r t : ℝ) : 1 ≤ sliceCount d r t :=
  Nat.le_add_left 1 _

/-- `sliceCount` is always strictly positive. -/
theorem sliceCount_pos (d : ℕ) (r t : ℝ) : 0 < sliceCount d r t :=
  Nat.succ_pos _

/-- Each subcritical slice of `[0, t]` has expected rings per edge at most `1 / (2 (d + 1))`. -/
theorem mul_div_sliceCount_le {d : ℕ} {r t : ℝ} (_hr : 0 ≤ r) (_ht : 0 ≤ t) :
    r * (t / (sliceCount d r t : ℝ)) ≤ 1 / (2 * (d + 1 : ℝ)) := by
  have hd_pos : (0 : ℝ) < 2 * (d + 1 : ℝ) := by positivity
  have hM_pos : (0 : ℝ) < (sliceCount d r t : ℝ) := by exact_mod_cast sliceCount_pos d r t
  have hceil : 2 * (d + 1 : ℝ) * r * t ≤ (sliceCount d r t : ℝ) := by
    have h1 : 2 * (d + 1 : ℝ) * r * t ≤ (Nat.ceil (2 * (d + 1 : ℝ) * r * t) : ℝ) :=
      Nat.le_ceil _
    rw [sliceCount_def, Nat.cast_add, Nat.cast_one]
    linarith
  have hrew : r * (t / (sliceCount d r t : ℝ)) = (r * t) / (sliceCount d r t : ℝ) := by ring
  rw [hrew, div_le_div_iff₀ hM_pos hd_pos]
  linarith

/-- If `x ≤ 1 / (2 (d + 1))`, then `d * (1 - exp (-x)) ≤ 1 / 2`. -/
theorem mul_one_sub_exp_neg_le_half {d : ℕ} {x : ℝ}
    (hx : x ≤ 1 / (2 * (d + 1 : ℝ))) :
    (d : ℝ) * (1 - Real.exp (-x)) ≤ 1 / 2 := by
  have hd_nonneg : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hd1_pos : (0 : ℝ) < 2 * (d + 1 : ℝ) := by positivity
  have hexp : 1 - Real.exp (-x) ≤ x := by
    have := Real.add_one_le_exp (-x)
    linarith
  calc (d : ℝ) * (1 - Real.exp (-x))
      ≤ (d : ℝ) * x := mul_le_mul_of_nonneg_left hexp hd_nonneg
    _ ≤ (d : ℝ) * (1 / (2 * (d + 1 : ℝ))) := mul_le_mul_of_nonneg_left hx hd_nonneg
    _ ≤ (d + 1 : ℝ) * (1 / (2 * (d + 1 : ℝ))) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 1 / 2 := by field_simp

/-- Random subgraph of `G` consisting of edges with at least one clock ring in `(a, b]`. -/
def sliceGraph {V : Type*} (G : SimpleGraph V) (M : G.edgeSet → Measure ℝ) (a b : ℝ) :
    SimpleGraph V where
  Adj u w := ∃ h : G.Adj u w, 0 < M ⟨s(u, w), h⟩ (Set.Ioc a b)
  symm := ⟨fun u w h ↦ by
    refine ⟨h.1.symm, ?_⟩
    have heq : (⟨s(w, u), h.1.symm⟩ : G.edgeSet) = ⟨s(u, w), h.1⟩ :=
      Subtype.ext Sym2.eq_swap
    rw [heq]
    exact h.2⟩
  loopless := ⟨fun u h ↦ G.loopless.irrefl u h.1⟩

/-- Connected component of `v` in `sliceGraph G M a b`. -/
def sliceCluster {V : Type*} (G : SimpleGraph V) (M : G.edgeSet → Measure ℝ) (a b : ℝ)
    (v : V) : Set V :=
  {u : V | (sliceGraph G M a b).Reachable v u}

theorem sliceCluster_def {V : Type*} (G : SimpleGraph V) (M : G.edgeSet → Measure ℝ) (a b : ℝ)
    (v : V) :
    sliceCluster G M a b v = {u : V | (sliceGraph G M a b).Reachable v u} :=
  rfl

theorem sliceGraph_le {V : Type*} (G : SimpleGraph V) (M : G.edgeSet → Measure ℝ) (a b : ℝ) :
    sliceGraph G M a b ≤ G :=
  fun _ _ h ↦ h.1

theorem hasBoundedDegree_sliceGraph {V : Type*} {G : SimpleGraph V} {d : ℕ}
    (hG : G.HasBoundedDegree d) (M : G.edgeSet → Measure ℝ) (a b : ℝ) :
    (sliceGraph G M a b).HasBoundedDegree d := by
  intro x
  refine (Set.encard_mono ?_).trans (hG x)
  intro y hy
  exact hy.1

theorem sliceCluster_mono {V : Type*} (G : SimpleGraph V) (M : G.edgeSet → Measure ℝ)
    {a b a' b' : ℝ} (hsub : Set.Ioc a' b' ⊆ Set.Ioc a b) (v : V) :
    sliceCluster G M a' b' v ⊆ sliceCluster G M a b v := by
  have hle : sliceGraph G M a' b' ≤ sliceGraph G M a b := by
    intro u w h
    exact ⟨h.1, lt_of_lt_of_le h.2 (measure_mono hsub)⟩
  intro u hu
  exact hu.mono hle

private def IsPathList {V : Type*} (G : SimpleGraph V) (v : V) (ℓ : ℕ) (xs : List V) : Prop :=
  xs.length = ℓ + 1 ∧ xs.head? = some v ∧ xs.Nodup ∧ xs.IsChain G.Adj

private theorem isPathList_zero_iff {V : Type*} (G : SimpleGraph V) (v : V) (xs : List V) :
    IsPathList G v 0 xs ↔ xs = [v] := by
  constructor
  · rintro ⟨hlen, hhead, _, _⟩
    cases xs with
    | nil => simp at hlen
    | cons a t =>
      simp only [List.length_cons, Nat.add_eq_right, List.length_eq_zero_iff] at hlen
      subst hlen
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      rfl
  · rintro rfl
    simp [IsPathList]

private theorem exists_finset_isPathList {V : Type*} {G : SimpleGraph V} {d : ℕ}
    (hG : G.HasBoundedDegree d) (v : V) (ℓ : ℕ) :
    ∃ P : Finset (List V), P.card ≤ d ^ ℓ ∧ ∀ xs, xs ∈ P ↔ IsPathList G v ℓ xs := by
  classical
  induction ℓ with
  | zero =>
    refine ⟨{[v]}, by simp, fun xs ↦ ?_⟩
    rw [isPathList_zero_iff, Finset.mem_singleton]
  | succ ℓ ih =>
    obtain ⟨P, hP_card, hP_mem⟩ := ih
    let step : List V → Finset (List V) := fun ys ↦
      if hne : ys ≠ [] then
        (hG.finite_neighborSet (ys.getLast hne)).toFinset.image fun w ↦ ys ++ [w]
      else ∅
    refine ⟨(P.biUnion step).filter (IsPathList G v (ℓ + 1)), ?_, fun xs ↦ ?_⟩
    · calc ((P.biUnion step).filter (IsPathList G v (ℓ + 1))).card
          ≤ (P.biUnion step).card := Finset.card_filter_le _ _
        _ ≤ ∑ ys ∈ P, (step ys).card := Finset.card_biUnion_le
        _ ≤ ∑ _ys ∈ P, d := by
            refine Finset.sum_le_sum fun ys _ ↦ ?_
            dsimp [step]
            by_cases hne : ys ≠ []
            · simp only [hne]
              calc ((hG.finite_neighborSet (ys.getLast hne)).toFinset.image
                      fun w ↦ ys ++ [w]).card
                  ≤ (hG.finite_neighborSet (ys.getLast hne)).toFinset.card := Finset.card_image_le
                _ = (G.neighborSet (ys.getLast hne)).ncard :=
                    (Set.ncard_eq_toFinset_card _ (hG.finite_neighborSet _)).symm
                _ ≤ d := hG.ncard_neighborSet_le _
            · simp only [hne, ↓reduceDIte, Finset.card_empty]
              exact Nat.zero_le d
        _ = P.card * d := by simp
        _ ≤ d ^ ℓ * d := Nat.mul_le_mul_right d hP_card
        _ = d ^ (ℓ + 1) := (pow_succ d ℓ).symm
    · rw [Finset.mem_filter, and_iff_right_iff_imp]
      intro ⟨hlen, hhead, hnodup, hchain⟩
      have hxs_ne : xs ≠ [] := by
        intro h
        simp [h] at hlen
      obtain ⟨ys, w, rfl⟩ := List.eq_nil_or_concat xs |>.resolve_left hxs_ne
      rw [List.concat_eq_append] at hlen hhead hnodup hchain ⊢
      have hys_len : ys.length = ℓ + 1 := by
        simp only [List.length_append, List.length_singleton] at hlen
        omega
      have hys_ne : ys ≠ [] := by
        intro h
        simp [h] at hys_len
      have hys_head : ys.head? = some v := by
        rwa [List.head?_append_of_ne_nil ys hys_ne] at hhead
      rw [List.nodup_append] at hnodup
      rw [List.isChain_append] at hchain
      refine Finset.mem_biUnion.mpr
        ⟨ys, (hP_mem ys).mpr ⟨hys_len, hys_head, hnodup.1, hchain.1⟩, ?_⟩
      dsimp [step]
      simp only [hys_ne, not_false_eq_true, ↓reduceDIte, Finset.mem_image]
      refine ⟨w, (hG.finite_neighborSet _).mem_toFinset.mpr ?_, rfl⟩
      exact hchain.2.2 (ys.getLast hys_ne) (List.getLast?_eq_some_getLast hys_ne) w rfl

private noncomputable def listEdges {V : Type*} (G : SimpleGraph V) :
    (xs : List V) → xs.IsChain G.Adj → Finset G.edgeSet
  | [], _ => ∅
  | [_], _ => ∅
  | a :: b :: rest, hchain => by
    classical
    have h1 : G.Adj a b := (List.isChain_cons_cons.mp hchain).1
    have h2 : (b :: rest).IsChain G.Adj := (List.isChain_cons_cons.mp hchain).2
    exact insert ⟨s(a, b), h1⟩ (listEdges G (b :: rest) h2)

private theorem mem_listEdges_endpoint_mem {V : Type*} {G : SimpleGraph V} {xs : List V}
    {hchain : xs.IsChain G.Adj} {e : G.edgeSet} (he : e ∈ listEdges G xs hchain) :
    ∀ x ∈ e.val, x ∈ xs := by
  classical
  induction xs with
  | nil => simp [listEdges] at he
  | cons a t ih =>
    cases t with
    | nil => simp [listEdges] at he
    | cons b rest =>
      simp only [listEdges, Finset.mem_insert] at he
      rcases he with rfl | he'
      · intro x hx
        rw [Sym2.mem_iff] at hx
        rcases hx with rfl | rfl <;> simp
      · intro x hx
        exact List.mem_cons_of_mem a (ih he' x hx)

private theorem card_listEdges_aux {V : Type*} {G : SimpleGraph V} (xs : List V)
    (hnodup : xs.Nodup) (hchain : xs.IsChain G.Adj) :
    (listEdges G xs hchain).card = xs.length - 1 := by
  classical
  induction xs with
  | nil => simp [listEdges]
  | cons a t ih =>
    cases t with
    | nil => simp [listEdges]
    | cons b rest =>
      simp only [listEdges]
      rw [List.nodup_cons] at hnodup
      have hnotmem : ⟨s(a, b), (List.isChain_cons_cons.mp hchain).1⟩ ∉
          listEdges G (b :: rest) (List.isChain_cons_cons.mp hchain).2 := by
        intro hmem
        exact hnodup.1 (mem_listEdges_endpoint_mem hmem a (Sym2.mem_mk_left a b))
      rw [Finset.card_insert_of_notMem hnotmem,
        ih hnodup.2 (List.isChain_cons_cons.mp hchain).2]
      simp

private theorem card_listEdges {V : Type*} {G : SimpleGraph V} {v : V} {ℓ : ℕ} {xs : List V}
    (hpath : IsPathList G v ℓ xs) :
    (listEdges G xs hpath.2.2.2).card = ℓ := by
  rw [card_listEdges_aux xs hpath.2.2.1 hpath.2.2.2, hpath.1]
  omega

private theorem listEdges_of_slice_chain {V : Type*} {G : SimpleGraph V}
    {M : G.edgeSet → Measure ℝ} {a b : ℝ} {xs : List V}
    (hchain : xs.IsChain (sliceGraph G M a b).Adj) :
    ∀ e ∈ listEdges G xs (hchain.imp fun _ _ h ↦ h.1), 0 < M e (Set.Ioc a b) := by
  classical
  induction xs with
  | nil => simp [listEdges]
  | cons x t ih =>
    cases t with
    | nil => simp [listEdges]
    | cons y rest =>
      intro e he
      simp only [listEdges, Finset.mem_insert] at he
      rcases he with rfl | he'
      · exact (List.isChain_cons_cons.mp hchain).1.2
      · exact ih (List.isChain_cons_cons.mp hchain).2 e he'

private theorem walk_support_head? {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    p.support.head? = some u := by
  cases p <;> simp

private theorem walk_support_getLast? {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    p.support.getLast? = some v := by
  induction p with
  | nil => simp
  | cons _ q ih =>
    rw [SimpleGraph.Walk.support_cons,
      List.getLast?_cons_of_ne_nil (SimpleGraph.Walk.support_ne_nil q)]
    exact ih

private theorem walk_support_isChain {V : Type*} {G : SimpleGraph V} {u w : V} (p : G.Walk u w) :
    p.support.IsChain G.Adj := by
  induction p with
  | nil => simp
  | cons hxy q ih =>
    rw [SimpleGraph.Walk.support_cons]
    exact List.isChain_cons.mpr ⟨by simp [walk_support_head? q, hxy], ih⟩

private theorem exists_pathList_of_infinite_sliceCluster {V : Type*} {G : SimpleGraph V} {d : ℕ}
    (hG : G.HasBoundedDegree d) {M : G.edgeSet → Measure ℝ} {a b : ℝ} {v : V}
    (hinf : (sliceCluster G M a b v).Infinite) (ℓ : ℕ) :
    ∃ (xs : List V) (hpath : IsPathList G v ℓ xs),
      ∀ e ∈ listEdges G xs hpath.2.2.2, 0 < M e (Set.Ioc a b) := by
  have hfin_ball : {u : V | (sliceGraph G M a b).edist v u ≤ ℓ}.Finite :=
    SimpleGraph.HasBoundedDegree.finite_edist_le (hasBoundedDegree_sliceGraph hG M a b) v ℓ
  obtain ⟨u, hreach, hnot_le⟩ := (hinf.sdiff hfin_ball).nonempty
  simp only [sliceCluster, Set.mem_ofPred_eq, not_le] at hreach hnot_le
  obtain ⟨p, hp_path, hp_len⟩ := hreach.exists_path_of_dist
  have hdist_gt : ℓ < (sliceGraph G M a b).dist v u := by
    rw [← ENat.natCast_lt_natCast, hreach.coe_dist_eq_edist]
    exact hnot_le
  let xs := p.support.take (ℓ + 1)
  have hsupp_len : p.support.length = p.length + 1 := SimpleGraph.Walk.length_support p
  have hlen : xs.length = ℓ + 1 := by
    dsimp [xs]
    rw [List.length_take]
    omega
  have hhead : xs.head? = some v := by
    dsimp [xs]
    cases hp : p with
    | nil => simp at hdist_gt
    | cons _ _ => simp [SimpleGraph.Walk.support_cons]
  have hnodup : xs.Nodup := hp_path.support_nodup.take
  have hchain_slice : xs.IsChain (sliceGraph G M a b).Adj :=
    (walk_support_isChain p).take (ℓ + 1)
  have hchain : xs.IsChain G.Adj := hchain_slice.imp fun _ _ h ↦ h.1
  exact ⟨xs, ⟨hlen, hhead, hnodup, hchain⟩, listEdges_of_slice_chain hchain_slice⟩

private theorem IsEdgePoissonClocks.measure_all_ring_edges {V Ω : Type*} [MeasurableSpace Ω]
    {G : SimpleGraph V} {r a b : ℝ} {P : Measure Ω} {N : G.edgeSet → Ω → Measure ℝ}
    (hN : IsEdgePoissonClocks G r P N) (hr : 0 ≤ r) (ha : 0 ≤ a) (hab : a ≤ b)
    (F : Finset G.edgeSet) :
    P {ω | ∀ e ∈ F, 0 < N e ω (Set.Ioc a b)} =
      ENNReal.ofReal ((1 - Real.exp (-r * (b - a))) ^ F.card) := by
  classical
  have hind := hN.iIndepFun_edgeHasRing (I := Set.Ioc a b) measurableSet_Ioc
  have heq : {ω | ∀ e ∈ F, 0 < N e ω (Set.Ioc a b)} =
      ⋂ e ∈ F, (fun ω ↦ edgeHasRing N (Set.Ioc a b) ω e) ⁻¹' {true} := by
    ext ω
    simp [edgeHasRing_eq_true]
  rw [heq, hind.measure_inter_preimage_eq_mul F (fun _ _ ↦ MeasurableSet.of_discrete)]
  have hterm : ∀ e ∈ F,
      P ((fun ω ↦ edgeHasRing N (Set.Ioc a b) ω e) ⁻¹' {true}) =
        ENNReal.ofReal (1 - Real.exp (-r * (b - a))) := by
    intro e _
    have hpre : (fun ω ↦ edgeHasRing N (Set.Ioc a b) ω e) ⁻¹' {true} =
        {ω | 0 < N e ω (Set.Ioc a b)} := by
      ext ω
      simp [edgeHasRing_eq_true]
    rw [hpre]
    exact hN.measure_ring_Ioc hr ha hab e
  rw [Finset.prod_congr rfl hterm, Finset.prod_const, ← ENNReal.ofReal_pow]
  have hexp : Real.exp (-r * (b - a)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  linarith

/-- Subcritical percolation cluster finiteness: when `r * (b - a) ≤ 1 / (2 (d + 1))` on a
countable graph of bounded degree `d`, every vertex almost surely has a finite open cluster in
`(a, b]`. -/
theorem IsEdgePoissonClocks.ae_finite_sliceCluster {V Ω : Type*} [MeasurableSpace Ω] [Countable V]
    {G : SimpleGraph V} {d : ℕ} (hG : G.HasBoundedDegree d) {r a b : ℝ} {P : Measure Ω}
    {N : G.edgeSet → Ω → Measure ℝ} (hN : IsEdgePoissonClocks G r P N)
    (hr : 0 ≤ r) (ha : 0 ≤ a) (hab : a ≤ b)
    (hsub : r * (b - a) ≤ 1 / (2 * (d + 1 : ℝ))) :
    ∀ᵐ ω ∂P, ∀ v : V, (sliceCluster G (fun e ↦ N e ω) a b v).Finite := by
  classical
  have := hN.isProbabilityMeasure
  rw [ae_all_iff]
  intro v
  let Bad : Set Ω := {ω | (sliceCluster G (fun e ↦ N e ω) a b v).Infinite}
  have hp_bound : (d : ℝ) * (1 - Real.exp (-r * (b - a))) ≤ 1 / 2 := by
    have h := mul_one_sub_exp_neg_le_half hsub
    have hneg : -(r * (b - a)) = -r * (b - a) := by ring
    rwa [hneg] at h
  have hp_nonneg : 0 ≤ 1 - Real.exp (-r * (b - a)) := by
    have : Real.exp (-r * (b - a)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    linarith
  have hBad_null : P Bad = 0 := by
    have hle0 : P Bad ≤ ENNReal.ofReal 0 := by
      refine le_of_tendsto_of_tendsto' tendsto_const_nhds
        (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
            (by norm_num) (by norm_num))) fun ℓ ↦ ?_
      obtain ⟨P_ℓ, hP_card, hP_mem⟩ := exists_finset_isPathList hG v ℓ
      have hcov : Bad ⊆ ⋃ xs ∈ P_ℓ,
          if h : xs.IsChain G.Adj then
            {ω | ∀ e ∈ listEdges G xs h, 0 < N e ω (Set.Ioc a b)}
          else ∅ := by
        intro ω hω
        obtain ⟨xs, hpath, hedges⟩ := exists_pathList_of_infinite_sliceCluster hG hω ℓ
        refine Set.mem_iUnion₂.mpr ⟨xs, (hP_mem xs).mpr hpath, ?_⟩
        simp only [hpath.2.2.2, ↓reduceDIte]
        exact hedges
      calc P Bad
          ≤ P (⋃ xs ∈ P_ℓ,
              if h : xs.IsChain G.Adj then
                {ω | ∀ e ∈ listEdges G xs h, 0 < N e ω (Set.Ioc a b)}
              else ∅) := measure_mono hcov
        _ ≤ ∑ xs ∈ P_ℓ, P (if h : xs.IsChain G.Adj then
              {ω | ∀ e ∈ listEdges G xs h, 0 < N e ω (Set.Ioc a b)}
            else ∅) := measure_biUnion_finset_le _ _
        _ ≤ ∑ _xs ∈ P_ℓ, ENNReal.ofReal ((1 - Real.exp (-r * (b - a))) ^ ℓ) := by
            refine Finset.sum_le_sum fun xs hxs ↦ ?_
            have hpath := (hP_mem xs).mp hxs
            simp only [hpath.2.2.2, ↓reduceDIte]
            rw [hN.measure_all_ring_edges hr ha hab (listEdges G xs hpath.2.2.2),
              card_listEdges hpath]
        _ = ENNReal.ofReal ((P_ℓ.card : ℝ) * (1 - Real.exp (-r * (b - a))) ^ ℓ) := by
            rw [Finset.sum_const, nsmul_eq_mul,
              ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
        _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ ℓ) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hcardR : (P_ℓ.card : ℝ) ≤ (d : ℝ) ^ ℓ := by exact_mod_cast hP_card
            calc (P_ℓ.card : ℝ) * (1 - Real.exp (-r * (b - a))) ^ ℓ
                ≤ (d : ℝ) ^ ℓ * (1 - Real.exp (-r * (b - a))) ^ ℓ :=
                  mul_le_mul_of_nonneg_right hcardR (pow_nonneg hp_nonneg ℓ)
              _ = ((d : ℝ) * (1 - Real.exp (-r * (b - a)))) ^ ℓ := (mul_pow _ _ ℓ).symm
              _ ≤ (1 / 2 : ℝ) ^ ℓ :=
                  pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg d) hp_nonneg) hp_bound ℓ
    simpa using hle0
  rw [ae_iff]
  convert hBad_null using 2
  ext ω
  simp [Bad]

private theorem walk_of_isPathList_slice_aux {V : Type*} {G : SimpleGraph V}
    {M : G.edgeSet → Measure ℝ} {a b : ℝ} (xs : List V)
    (hchain : xs.IsChain G.Adj)
    (hedges : ∀ e ∈ listEdges G xs hchain, 0 < M e (Set.Ioc a b)) :
    ∀ {v u : V}, xs.head? = some v → xs.getLast? = some u →
      ∃ p : (sliceGraph G M a b).Walk v u, p.length = xs.length - 1 := by
  induction xs with
  | nil =>
    intro _ _ hhead _
    simp at hhead
  | cons x t ih =>
    intro v u hhead hlast
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    cases t with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      exact ⟨SimpleGraph.Walk.nil, rfl⟩
    | cons y rest =>
      rw [List.isChain_cons_cons] at hchain
      rw [List.getLast?_cons_cons] at hlast
      simp only [listEdges, Finset.mem_insert, forall_eq_or_imp] at hedges
      obtain ⟨q, hq⟩ := ih hchain.2 hedges.2 rfl hlast
      have hadj : (sliceGraph G M a b).Adj x y := ⟨hchain.1, hedges.1⟩
      refine ⟨SimpleGraph.Walk.cons hadj q, ?_⟩
      simp [hq]

private theorem measurableSet_mem_sliceCluster_of_measure {V : Type*} [Countable V]
    (G : SimpleGraph V) (a b : ℝ) (v u : V) :
    MeasurableSet {M : G.edgeSet → Measure ℝ | u ∈ sliceCluster G M a b v} := by
  classical
  have heq : {M : G.edgeSet → Measure ℝ | u ∈ sliceCluster G M a b v} =
      ⋃ (ℓ : ℕ) (xs : List V) (_ : IsPathList G v ℓ xs ∧ xs.getLast? = some u),
        if h : xs.IsChain G.Adj then
          {M : G.edgeSet → Measure ℝ | ∀ e ∈ listEdges G xs h, 0 < M e (Set.Ioc a b)}
        else ∅ := by
    ext M
    simp only [sliceCluster, Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hreach
      obtain ⟨p, hp_path, _⟩ := hreach.exists_path_of_dist
      have hchain_s : p.support.IsChain (sliceGraph G M a b).Adj := walk_support_isChain p
      have hpath : IsPathList G v p.length p.support :=
        ⟨SimpleGraph.Walk.length_support p, walk_support_head? p,
          hp_path.support_nodup, hchain_s.imp fun _ _ h ↦ h.1⟩
      refine ⟨p.length, p.support, ⟨hpath, walk_support_getLast? p⟩, ?_⟩
      simp only [hpath.2.2.2, ↓reduceDIte]
      exact listEdges_of_slice_chain hchain_s
    · rintro ⟨ℓ, xs, ⟨⟨_, hhead, _, hchain⟩, hlast⟩, hedges⟩
      simp only [hchain, ↓reduceDIte] at hedges
      obtain ⟨p, _⟩ := walk_of_isPathList_slice_aux xs hchain hedges hhead hlast
      exact p.reachable
  rw [heq]
  refine MeasurableSet.iUnion fun ℓ ↦ MeasurableSet.iUnion fun xs ↦
    MeasurableSet.iUnion fun _ ↦ ?_
  by_cases hchain : xs.IsChain G.Adj
  · simp only [hchain, ↓reduceDIte]
    have hset : {M : G.edgeSet → Measure ℝ | ∀ e ∈ listEdges G xs hchain, 0 < M e (Set.Ioc a b)} =
        ⋂ e ∈ listEdges G xs hchain, {M : G.edgeSet → Measure ℝ | 0 < M e (Set.Ioc a b)} := by
      ext M
      simp
    rw [hset]
    refine Finset.measurableSet_biInter _ fun e _ ↦ ?_
    have hm : Measurable (fun M : G.edgeSet → Measure ℝ ↦ M e (Set.Ioc a b)) :=
      (Measure.measurable_coe measurableSet_Ioc).comp (measurable_pi_apply e)
    exact hm measurableSet_Ioi
  · simp only [hchain, ↓reduceDIte, MeasurableSet.empty]

private theorem coe_encard_eq_tsum {V : Type*} [Countable V] (s : Set V) :
    s.encard.toENNReal = ∑' u : V, Set.indicator s (1 : V → ℝ≥0∞) u := by
  let m : MeasurableSpace V := ⊤
  have h1 : s.encard.toENNReal = @Measure.count V m s :=
    (@Measure.count_apply V m s MeasurableSet.of_discrete).symm
  rw [h1, ← @MeasureTheory.lintegral_indicator_one V m (@Measure.count V m) s
      MeasurableSet.of_discrete,
    MeasureTheory.lintegral_countable' (μ := @Measure.count V m)]
  refine tsum_congr fun u ↦ ?_
  rw [@Measure.count_singleton V m ⟨fun _ ↦ MeasurableSet.of_discrete⟩ u, mul_one]

private theorem measurable_coe_encard_sliceCluster_of_measure {V : Type*} [Countable V]
    (G : SimpleGraph V) (a b : ℝ) (v : V) :
    Measurable (fun M : G.edgeSet → Measure ℝ ↦ (sliceCluster G M a b v).encard.toENNReal) := by
  have hencard : (fun M : G.edgeSet → Measure ℝ ↦ (sliceCluster G M a b v).encard.toENNReal) =
      fun M ↦ ∑' u : V, Set.indicator {M' | u ∈ sliceCluster G M' a b v} 1 M := by
    ext M
    rw [coe_encard_eq_tsum]
    refine tsum_congr fun u ↦ ?_
    by_cases hu : u ∈ sliceCluster G M a b v <;> simp [hu]
  rw [hencard]
  exact Measurable.tsum fun u ↦
    measurable_const.indicator (measurableSet_mem_sliceCluster_of_measure G a b v u)

/-- Expected size bound `≤ 2` for a subcritical single-slice percolation cluster. -/
theorem IsEdgePoissonClocks.lintegral_sliceCluster_le_two {V Ω : Type*} [MeasurableSpace Ω]
    [Countable V] {G : SimpleGraph V} {d : ℕ} (hG : G.HasBoundedDegree d) {r a b : ℝ}
    {P : Measure Ω} {N : G.edgeSet → Ω → Measure ℝ} (hN : IsEdgePoissonClocks G r P N)
    (hr : 0 ≤ r) (ha : 0 ≤ a) (hab : a ≤ b)
    (hsub : r * (b - a) ≤ 1 / (2 * (d + 1 : ℝ))) (v : V) :
    ∫⁻ ω, (sliceCluster G (fun e ↦ N e ω) a b v).encard.toENNReal ∂P ≤ 2 := by
  classical
  have := hN.isProbabilityMeasure
  have hp_bound : (d : ℝ) * (1 - Real.exp (-r * (b - a))) ≤ 1 / 2 := by
    have h := mul_one_sub_exp_neg_le_half hsub
    have hneg : -(r * (b - a)) = -r * (b - a) := by ring
    rwa [hneg] at h
  have hp_nonneg : 0 ≤ 1 - Real.exp (-r * (b - a)) := by
    have : Real.exp (-r * (b - a)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    linarith
  have hm_N : Measurable (fun ω e ↦ N e ω) :=
    measurable_pi_iff.mpr fun e ↦ (hN.isPoissonRandomMeasure e).measurable
  have hmeas_elem : ∀ u : V,
      MeasurableSet {ω | u ∈ sliceCluster G (fun e ↦ N e ω) a b v} := fun u ↦
    hm_N (measurableSet_mem_sliceCluster_of_measure G a b v u)
  have hencard : ∀ ω, (sliceCluster G (fun e ↦ N e ω) a b v).encard.toENNReal =
      ∑' u : V, Set.indicator {ω' | u ∈ sliceCluster G (fun e ↦ N e ω') a b v} 1 ω := by
    intro ω
    rw [coe_encard_eq_tsum]
    refine tsum_congr fun u ↦ ?_
    by_cases hu : u ∈ sliceCluster G (fun e ↦ N e ω) a b v <;> simp [hu]
  simp_rw [hencard]
  rw [MeasureTheory.lintegral_tsum
    (f := fun u ω ↦ Set.indicator {ω' | u ∈ sliceCluster G (fun e ↦ N e ω') a b v} 1 ω)
    (fun u ↦ (measurable_const.indicator (hmeas_elem u)).aemeasurable)]
  have hterm_meas : ∀ u : V,
      ∫⁻ ω, Set.indicator {ω' | u ∈ sliceCluster G (fun e ↦ N e ω') a b v} 1 ω ∂P =
        P {ω' | u ∈ sliceCluster G (fun e ↦ N e ω') a b v} := fun u ↦
    MeasureTheory.lintegral_indicator_one (hmeas_elem u)
  simp_rw [hterm_meas]
  have hsum_shells : ∑' u : V, P {ω' | u ∈ sliceCluster G (fun e ↦ N e ω') a b v} ≤
      ∑' ℓ : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ ℓ) := by
    have hshell_le : ∀ ℓ : ℕ,
        ∑' u : V, P {ω' | u ∈ sliceCluster G (fun e ↦ N e ω') a b v ∧
            (sliceGraph G (fun e ↦ N e ω') a b).dist v u = ℓ} ≤
          ENNReal.ofReal ((1 / 2 : ℝ) ^ ℓ) := by
      intro ℓ
      obtain ⟨P_ℓ, hP_card, hP_mem⟩ := exists_finset_isPathList hG v ℓ
      have hsub : ∀ u : V,
          {ω' | u ∈ sliceCluster G (fun e ↦ N e ω') a b v ∧
              (sliceGraph G (fun e ↦ N e ω') a b).dist v u = ℓ} ⊆
            ⋃ xs ∈ P_ℓ.filter (fun xs ↦ xs.getLast? = some u),
              if h : xs.IsChain G.Adj then
                {ω' | ∀ e ∈ listEdges G xs h, 0 < N e ω' (Set.Ioc a b)}
              else ∅ := by
        rintro u ω' ⟨hreach, hdist⟩
        obtain ⟨p, hp_path, hp_len⟩ := hreach.exists_path_of_dist
        rw [hdist] at hp_len
        have hchain_s : p.support.IsChain (sliceGraph G (fun e ↦ N e ω') a b).Adj :=
          walk_support_isChain p
        have hpath : IsPathList G v ℓ p.support :=
          ⟨hp_len ▸ SimpleGraph.Walk.length_support p, walk_support_head? p,
            hp_path.support_nodup, hchain_s.imp fun _ _ h ↦ h.1⟩
        refine Set.mem_iUnion₂.mpr
          ⟨p.support,
            Finset.mem_filter.mpr ⟨(hP_mem p.support).mpr hpath, walk_support_getLast? p⟩, ?_⟩
        simp only [hpath.2.2.2, ↓reduceDIte]
        exact listEdges_of_slice_chain hchain_s
      calc ∑' u : V, P {ω' | u ∈ sliceCluster G (fun e ↦ N e ω') a b v ∧
              (sliceGraph G (fun e ↦ N e ω') a b).dist v u = ℓ}
          ≤ ∑' u : V, ∑ xs ∈ P_ℓ.filter (fun xs ↦ xs.getLast? = some u),
              P (if h : xs.IsChain G.Adj then
                {ω' | ∀ e ∈ listEdges G xs h, 0 < N e ω' (Set.Ioc a b)}
              else ∅) :=
              tsum_le_tsum fun u ↦ (measure_mono (hsub u)).trans (measure_biUnion_finset_le _ _)
        _ ≤ ∑ xs ∈ P_ℓ, P (if h : xs.IsChain G.Adj then
              {ω' | ∀ e ∈ listEdges G xs h, 0 < N e ω' (Set.Ioc a b)}
            else ∅) := by
            let f : List V → ℝ≥0∞ := fun xs ↦
              P (if h : xs.IsChain G.Adj then
                {ω' | ∀ e ∈ listEdges G xs h, 0 < N e ω' (Set.Ioc a b)}
              else ∅)
            have hsum_eq : ∑' u : V, ∑ xs ∈ P_ℓ.filter (fun xs ↦ xs.getLast? = some u), f xs =
                ∑ xs ∈ P_ℓ, f xs := by
              rw [← Finset.sum_fiberwise_of_maps_to (g := fun xs ↦ xs.getLast?.getD v)
                (t := P_ℓ.image fun xs ↦ xs.getLast?.getD v)
                (fun xs hxs ↦ Finset.mem_image_of_mem _ hxs)]
              rw [tsum_eq_sum (s := P_ℓ.image fun xs ↦ xs.getLast?.getD v) ?_]
              · refine Finset.sum_congr rfl fun u _ ↦ ?_
                congr 1
                ext xs
                simp only [Finset.mem_filter, and_congr_right_iff]
                intro hxs
                obtain ⟨hlen, _, _, _⟩ := (hP_mem xs).mp hxs
                have hne : xs ≠ [] := by intro h; simp [h] at hlen
                rw [List.getLast?_eq_some_getLast hne]
                simp [eq_comm]
              · intro u hu
                refine Finset.sum_eq_zero fun xs hxs ↦ False.elim ?_
                rw [Finset.mem_filter] at hxs
                apply hu
                refine Finset.mem_image.mpr ⟨xs, hxs.1, ?_⟩
                rw [hxs.2]
                rfl
            exact hsum_eq.le
        _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ ℓ) := by
            calc ∑ xs ∈ P_ℓ, P (if h : xs.IsChain G.Adj then
                    {ω' | ∀ e ∈ listEdges G xs h, 0 < N e ω' (Set.Ioc a b)}
                  else ∅)
                ≤ ∑ _xs ∈ P_ℓ, ENNReal.ofReal ((1 - Real.exp (-r * (b - a))) ^ ℓ) := by
                  refine Finset.sum_le_sum fun xs hxs ↦ ?_
                  have hpath := (hP_mem xs).mp hxs
                  simp only [hpath.2.2.2, ↓reduceDIte]
                  rw [hN.measure_all_ring_edges hr ha hab (listEdges G xs hpath.2.2.2),
                    card_listEdges hpath]
              _ = ENNReal.ofReal ((P_ℓ.card : ℝ) * (1 - Real.exp (-r * (b - a))) ^ ℓ) := by
                  rw [Finset.sum_const, nsmul_eq_mul,
                    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
              _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ ℓ) := by
                  refine ENNReal.ofReal_le_ofReal ?_
                  have hcardR : (P_ℓ.card : ℝ) ≤ (d : ℝ) ^ ℓ := by exact_mod_cast hP_card
                  calc (P_ℓ.card : ℝ) * (1 - Real.exp (-r * (b - a))) ^ ℓ
                      ≤ (d : ℝ) ^ ℓ * (1 - Real.exp (-r * (b - a))) ^ ℓ :=
                        mul_le_mul_of_nonneg_right hcardR (pow_nonneg hp_nonneg ℓ)
                    _ = ((d : ℝ) * (1 - Real.exp (-r * (b - a)))) ^ ℓ := (mul_pow _ _ ℓ).symm
                    _ ≤ (1 / 2 : ℝ) ^ ℓ :=
                        pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg d) hp_nonneg) hp_bound ℓ
    have hdecomp : ∀ u : V,
        P {ω' | u ∈ sliceCluster G (fun e ↦ N e ω') a b v} =
          ∑' ℓ : ℕ, P {ω' | u ∈ sliceCluster G (fun e ↦ N e ω') a b v ∧
            (sliceGraph G (fun e ↦ N e ω') a b).dist v u = ℓ} := by
      intro u
      have hunion : {ω' | u ∈ sliceCluster G (fun e ↦ N e ω') a b v} =
          ⋃ ℓ : ℕ, {ω' | u ∈ sliceCluster G (fun e ↦ N e ω') a b v ∧
            (sliceGraph G (fun e ↦ N e ω') a b).dist v u = ℓ} := by
        ext ω'
        simp
      have hdisj : Pairwise (Disjoint on fun ℓ : ℕ ↦
          {ω' | u ∈ sliceCluster G (fun e ↦ N e ω') a b v ∧
            (sliceGraph G (fun e ↦ N e ω') a b).dist v u = ℓ}) := by
        intro i j hij
        rw [Function.onFun, Set.disjoint_left]
        rintro ω' ⟨_, hi⟩ ⟨_, hj⟩
        exact hij (hi.symm.trans hj)
      have hm_shell : ∀ ℓ : ℕ,
          MeasurableSet {ω' | u ∈ sliceCluster G (fun e ↦ N e ω') a b v ∧
            (sliceGraph G (fun e ↦ N e ω') a b).dist v u = ℓ} := by
        intro ℓ
        have hm_path : ∀ m : ℕ, MeasurableSet {ω' | ∃ (xs : List V) (hpath : IsPathList G v m xs),
            xs.getLast? = some u ∧ ∀ e ∈ listEdges G xs hpath.2.2.2, 0 < N e ω' (Set.Ioc a b)} := by
          intro m
          have heq_m : {ω' | ∃ (xs : List V) (hpath : IsPathList G v m xs),
              xs.getLast? = some u ∧ ∀ e ∈ listEdges G xs hpath.2.2.2, 0 < N e ω' (Set.Ioc a b)} =
              ⋃ (xs : List V) (h : IsPathList G v m xs ∧ xs.getLast? = some u),
                {ω' | ∀ e ∈ listEdges G xs h.1.2.2.2, 0 < N e ω' (Set.Ioc a b)} := by
            ext ω'
            simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
            constructor
            · rintro ⟨xs, hpath, hlast, hedges⟩
              exact ⟨xs, ⟨hpath, hlast⟩, hedges⟩
            · rintro ⟨xs, ⟨hpath, hlast⟩, hedges⟩
              exact ⟨xs, hpath, hlast, hedges⟩
          rw [heq_m]
          refine MeasurableSet.iUnion fun xs ↦ MeasurableSet.iUnion fun h ↦ ?_
          have hset : {ω' | ∀ e ∈ listEdges G xs h.1.2.2.2, 0 < N e ω' (Set.Ioc a b)} =
              ⋂ e ∈ listEdges G xs h.1.2.2.2, {ω' | 0 < N e ω' (Set.Ioc a b)} := by
            ext ω'
            simp
          rw [hset]
          refine Finset.measurableSet_biInter _ fun e _ ↦ ?_
          have hm_e : Measurable (fun ω' ↦ N e ω' (Set.Ioc a b)) :=
            (Measure.measurable_coe measurableSet_Ioc).comp (hN.isPoissonRandomMeasure e).measurable
          exact hm_e measurableSet_Ioi
        have heq_dist : {ω' | u ∈ sliceCluster G (fun e ↦ N e ω') a b v ∧
            (sliceGraph G (fun e ↦ N e ω') a b).dist v u = ℓ} =
            ({ω' | ∃ (xs : List V) (hpath : IsPathList G v ℓ xs),
              xs.getLast? = some u ∧ ∀ e ∈ listEdges G xs hpath.2.2.2, 0 < N e ω' (Set.Ioc a b)}) \
            (⋃ m ∈ Finset.range ℓ,
              {ω' | ∃ (xs : List V) (hpath : IsPathList G v m xs),
                xs.getLast? = some u ∧
                  ∀ e ∈ listEdges G xs hpath.2.2.2, 0 < N e ω' (Set.Ioc a b)}) := by
          ext ω'
          simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_iUnion, Finset.mem_range, not_exists,
            not_and]
          constructor
          · rintro ⟨hreach, hdist⟩
            refine ⟨?_, ?_⟩
            · obtain ⟨p, hp_path, hp_len⟩ := hreach.exists_path_of_dist
              rw [hdist] at hp_len
              have hchain_s : p.support.IsChain (sliceGraph G (fun e ↦ N e ω') a b).Adj :=
                walk_support_isChain p
              have hpath : IsPathList G v ℓ p.support :=
                ⟨hp_len ▸ SimpleGraph.Walk.length_support p, walk_support_head? p,
                  hp_path.support_nodup, hchain_s.imp fun _ _ h ↦ h.1⟩
              exact ⟨p.support, hpath, walk_support_getLast? p, listEdges_of_slice_chain hchain_s⟩
            · rintro m hm xs ⟨hlen, hhead, _, hchain⟩ hlast hedges
              obtain ⟨p, hp⟩ := walk_of_isPathList_slice_aux xs hchain hedges hhead hlast
              have hd := SimpleGraph.dist_le p
              omega
          · rintro ⟨⟨xs, ⟨hlen, hhead, _, hchain⟩, hlast, hedges⟩, hno⟩
            obtain ⟨p, hp⟩ := walk_of_isPathList_slice_aux xs hchain hedges hhead hlast
            refine ⟨p.reachable, le_antisymm ?_ ?_⟩
            · calc (sliceGraph G (fun e ↦ N e ω') a b).dist v u
                  ≤ p.length := SimpleGraph.dist_le p
                _ = xs.length - 1 := hp
                _ = ℓ := by omega
            · by_contra hlt
              push Not at hlt
              obtain ⟨q, hq_path, hq_len⟩ := p.reachable.exists_path_of_dist
              have hychain_s : q.support.IsChain (sliceGraph G (fun e ↦ N e ω') a b).Adj :=
                walk_support_isChain q
              have hypath : IsPathList G v q.length q.support :=
                ⟨SimpleGraph.Walk.length_support q, walk_support_head? q,
                  hq_path.support_nodup, hychain_s.imp fun _ _ h ↦ h.1⟩
              exact hno q.length (hq_len ▸ hlt) q.support hypath (walk_support_getLast? q)
                (listEdges_of_slice_chain hychain_s)
        rw [heq_dist]
        exact (hm_path ℓ).diff (MeasurableSet.iUnion fun m ↦ MeasurableSet.iUnion fun _ ↦ hm_path m)
      rw [hunion, measure_iUnion hdisj hm_shell]
    simp_rw [hdecomp]
    rw [tsum_comm]
    exact tsum_le_tsum hshell_le
  have hgeom : ∑' ℓ : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ ℓ) = 2 := by
    have hsum := hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun ℓ ↦ pow_nonneg (by norm_num) ℓ) hsum.summable,
      hsum.tsum_eq]
    norm_num
  exact hsum_shells.trans_eq hgeom

/-- Multi-slice causal cluster after `k` steps of slice percolation on `(0, t]` split into `K`
subintervals. -/
def multiSliceCluster {V : Type*} (G : SimpleGraph V) (M : G.edgeSet → Measure ℝ)
    (t : ℝ) (K : ℕ) : ℕ → V → Set V
  | 0, r => {r}
  | k + 1, r => ⋃ u ∈ multiSliceCluster G M t K k r,
      sliceCluster G M ((k : ℝ) * (t / (K : ℝ))) (((k : ℝ) + 1) * (t / (K : ℝ))) u

/-- Recursive chronological-ringing predicate for a walk after time `t₀` and up to `b`. -/
def IsChronologicalWalkAfter {V : Type*} (G : SimpleGraph V) (M : G.edgeSet → Measure ℝ)
    (t₀ b : ℝ) : {u v : V} → G.Walk u v → Prop
  | _, _, .nil => True
  | u, _, SimpleGraph.Walk.cons (v := w) huw q =>
    ∃ s : ℝ, t₀ < s ∧ s ≤ b ∧ 1 ≤ M ⟨s(u, w), huw⟩ {s} ∧ IsChronologicalWalkAfter G M s b q

/-- A walk `p` in `G` is chronologically ringing on `(a, b]` if its edges ring at strictly
increasing times in `(a, b]`. -/
def IsChronologicalWalk {V : Type*} (G : SimpleGraph V) (M : G.edgeSet → Measure ℝ)
    (a b : ℝ) {u v : V} (p : G.Walk u v) : Prop :=
  IsChronologicalWalkAfter G M a b p

/-- First-passage percolation (FPP) causal cluster of `r` up to time `t`: vertices reachable from
`r` by a chronologically ringing walk in `(0, t]`. -/
def fppCluster {V : Type*} (G : SimpleGraph V) (M : G.edgeSet → Measure ℝ) (t : ℝ) (r : V) :
    Set V :=
  {v : V | ∃ p : G.Walk r v, IsChronologicalWalk G M 0 t p}

private theorem reachable_sliceCluster_of_chronologicalAfter {V : Type*} {G : SimpleGraph V}
    {M : G.edgeSet → Measure ℝ} {t₀ c b : ℝ} (hc : c ≤ t₀) {u v : V} (p : G.Walk u v)
    (hp : IsChronologicalWalkAfter G M t₀ b p) :
    v ∈ sliceCluster G M c b u := by
  induction p generalizing t₀ with
  | nil =>
    change (sliceGraph G M c b).Reachable _ _
    exact SimpleGraph.Reachable.refl _
  | cons hxy q ih =>
    obtain ⟨s, hs0, hsb, hm, hq⟩ := hp
    have hadj : (sliceGraph G M c b).Adj _ _ :=
      ⟨hxy, lt_of_lt_of_le (zero_lt_one.trans_le hm)
        (measure_mono (Set.singleton_subset_iff.mpr ⟨lt_of_le_of_lt hc hs0, hsb⟩))⟩
    exact hadj.reachable.trans (ih (hc.trans (le_of_lt hs0)) hq)

private theorem isChronologicalWalk_split {V : Type*} {G : SimpleGraph V}
    {M : G.edgeSet → Measure ℝ} {a c b : ℝ}
    {u v : V} (p : G.Walk u v) (hp : IsChronologicalWalk G M a b p) :
    ∃ (w : V) (p₁ : G.Walk u w), IsChronologicalWalk G M a c p₁ ∧ v ∈ sliceCluster G M c b w := by
  unfold IsChronologicalWalk at hp ⊢
  induction p generalizing a with
  | nil =>
    refine ⟨_, SimpleGraph.Walk.nil, trivial, ?_⟩
    change (sliceGraph G M c b).Reachable _ _
    exact SimpleGraph.Reachable.refl _
  | cons hxy q ih =>
    obtain ⟨s, hs0, hsb, hm, hq⟩ := hp
    rcases le_or_gt s c with hsc | hcs
    · obtain ⟨w, q₁, hq₁, hw2⟩ := ih hq
      exact ⟨w, SimpleGraph.Walk.cons hxy q₁, ⟨s, hs0, hsc, hm, hq₁⟩, hw2⟩
    · refine ⟨_, SimpleGraph.Walk.nil, trivial, ?_⟩
      have hadj : (sliceGraph G M c b).Adj _ _ :=
        ⟨hxy, lt_of_lt_of_le (zero_lt_one.trans_le hm)
          (measure_mono (Set.singleton_subset_iff.mpr ⟨hcs, hsb⟩))⟩
      exact hadj.reachable.trans (reachable_sliceCluster_of_chronologicalAfter hcs.le q hq)

/-- Every vertex in the FPP causal cluster `fppCluster G M t r` belongs to the `K`-step
multi-slice cluster `multiSliceCluster G M t K K r` for any `K ≥ 1`. -/
theorem fppCluster_subset_multiSliceCluster {V : Type*} (G : SimpleGraph V)
    (M : G.edgeSet → Measure ℝ) (t : ℝ) {K : ℕ} (hK : 1 ≤ K) (r : V) :
    fppCluster G M t r ⊆ multiSliceCluster G M t K K r := by
  have hgen : ∀ (m : ℕ) {v : V} (p : G.Walk r v),
      IsChronologicalWalk G M 0 ((m : ℝ) * (t / (K : ℝ))) p →
      v ∈ multiSliceCluster G M t K m r := by
    intro m
    induction m with
    | zero =>
      intro v p hp
      cases p with
      | nil => simp only [multiSliceCluster, Set.mem_singleton_iff]
      | cons _ _ =>
        obtain ⟨s, hs0, hsb, _, _⟩ := hp
        simp only [Nat.cast_zero, zero_mul] at hsb
        linarith
    | succ m ih =>
      intro v p hp
      rw [Nat.cast_add, Nat.cast_one] at hp
      obtain ⟨w, p₁, hp₁, hw₂⟩ := isChronologicalWalk_split p hp
      exact Set.mem_iUnion₂.mpr ⟨w, ih p₁ hp₁, hw₂⟩
  intro v ⟨p, hp⟩
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul : (K : ℝ) * (t / (K : ℝ)) = t := mul_div_cancel₀ t hK_ne
  refine hgen K p ?_
  rwa [hmul]

private theorem sliceCluster_restrict_of_subset {V : Type*} (G : SimpleGraph V)
    (M : G.edgeSet → Measure ℝ) {a b c d : ℝ} (hsub : Set.Ioc a b ⊆ Set.Ioc c d) (u : V) :
    sliceCluster G M a b u =
      sliceCluster G (fun e ↦ (M e).restrict (Set.Ioc c d)) a b u := by
  have hgraph : sliceGraph G M a b =
      sliceGraph G (fun e ↦ (M e).restrict (Set.Ioc c d)) a b := by
    ext x y
    refine ⟨fun h ↦ ⟨h.1, ?_⟩, fun h ↦ ⟨h.1, ?_⟩⟩
    · have h2 := h.2
      rwa [Measure.restrict_apply measurableSet_Ioc, Set.inter_eq_left.mpr hsub]
    · have h2 := h.2
      rwa [Measure.restrict_apply measurableSet_Ioc, Set.inter_eq_left.mpr hsub] at h2
  simp [sliceCluster, hgraph]

private theorem multiSliceCluster_eq_restrict {V : Type*} (G : SimpleGraph V)
    (M : G.edgeSet → Measure ℝ) {t : ℝ} (ht : 0 ≤ t) (K : ℕ) (hK : 1 ≤ K) (k : ℕ) (r : V) :
    multiSliceCluster G M t K k r =
      multiSliceCluster G
        (fun e ↦ (M e).restrict (Set.Ioc 0 ((k : ℝ) * (t / (K : ℝ))))) t K k r := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hstep : 0 ≤ t / (K : ℝ) := div_nonneg ht hK_pos.le
  induction k generalizing M with
  | zero => rfl
  | succ k ih =>
    have hsub_last :
        Set.Ioc ((k : ℝ) * (t / (K : ℝ))) (((k : ℝ) + 1) * (t / (K : ℝ))) ⊆
          Set.Ioc 0 (((k + 1 : ℕ) : ℝ) * (t / (K : ℝ))) := by
      intro x hx
      refine ⟨lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg k) hstep) hx.1, ?_⟩
      push_cast
      exact hx.2
    have hsub_prev :
        Set.Ioc 0 ((k : ℝ) * (t / (K : ℝ))) ⊆
          Set.Ioc 0 (((k + 1 : ℕ) : ℝ) * (t / (K : ℝ))) := by
      apply Set.Ioc_subset_Ioc_right
      push_cast
      nlinarith
    have hprev_eq :
        multiSliceCluster G (fun e ↦ (M e).restrict (Set.Ioc 0 ((k : ℝ) * (t / (K : ℝ))))) t K k r =
          multiSliceCluster G
            (fun e ↦ (M e).restrict (Set.Ioc 0 (((k + 1 : ℕ) : ℝ) * (t / (K : ℝ))))) t K k r := by
      have h1 := ih (fun e ↦ (M e).restrict (Set.Ioc 0 (((k + 1 : ℕ) : ℝ) * (t / (K : ℝ)))))
      simp only [Measure.restrict_restrict_of_subset hsub_prev] at h1
      exact h1.symm
    simp only [multiSliceCluster]
    rw [ih M, hprev_eq]
    refine Set.iUnion₂_congr fun u _ ↦ ?_
    exact sliceCluster_restrict_of_subset G M hsub_last u

private theorem measurableSet_mem_multiSliceCluster_of_measure {V : Type*} [Countable V]
    (G : SimpleGraph V) (t : ℝ) (K : ℕ) (k : ℕ) (r u : V) :
    MeasurableSet {M : G.edgeSet → Measure ℝ | u ∈ multiSliceCluster G M t K k r} := by
  induction k generalizing u with
  | zero =>
    by_cases hru : u = r
    · subst hru
      have heq : {M : G.edgeSet → Measure ℝ | u ∈ multiSliceCluster G M t K 0 u} = Set.univ := by
        ext M
        simp only [multiSliceCluster, Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_univ]
      rw [heq]
      exact MeasurableSet.univ
    · have heq : {M : G.edgeSet → Measure ℝ | u ∈ multiSliceCluster G M t K 0 r} = ∅ := by
        ext M
        simp only [multiSliceCluster, Set.mem_ofPred_eq, Set.mem_singleton_iff, hru,
          Set.mem_empty_iff_false]
      rw [heq]
      exact MeasurableSet.empty
  | succ k ih =>
    have heq : {M : G.edgeSet → Measure ℝ | u ∈ multiSliceCluster G M t K (k + 1) r} =
        ⋃ w : V, {M | w ∈ multiSliceCluster G M t K k r} ∩
          {M | u ∈ sliceCluster G M
            ((k : ℝ) * (t / (K : ℝ))) (((k : ℝ) + 1) * (t / (K : ℝ))) w} := by
      ext M
      simp [multiSliceCluster]
    rw [heq]
    exact MeasurableSet.iUnion fun w ↦
      (ih w).inter (measurableSet_mem_sliceCluster_of_measure G _ _ w u)

/-- Expected size bound `≤ 2 ^ k` for the `k`-step multi-slice causal cluster on `(0, t]`. -/
theorem IsEdgePoissonClocks.lintegral_multiSliceCluster_le {V Ω : Type*} [MeasurableSpace Ω]
    [Countable V] {G : SimpleGraph V} {d : ℕ} (hG : G.HasBoundedDegree d) {r t : ℝ}
    {P : Measure Ω} {N : G.edgeSet → Ω → Measure ℝ} (hN : IsEdgePoissonClocks G r P N)
    (hr : 0 ≤ r) (ht : 0 ≤ t) (k : ℕ) (v : V) :
    ∫⁻ ω, (multiSliceCluster G (fun e ↦ N e ω) t (sliceCount d r t) k v).encard.toENNReal ∂P ≤
      ENNReal.ofReal ((2 : ℝ) ^ k) := by
  have := hN.isProbabilityMeasure
  let K := sliceCount d r t
  have hK1 : 1 ≤ K := one_le_sliceCount d r t
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast sliceCount_pos d r t
  have hstep_nonneg : 0 ≤ t / (K : ℝ) := div_nonneg ht hK_pos.le
  have hsub_step : r * (t / (K : ℝ)) ≤ 1 / (2 * (d + 1 : ℝ)) := mul_div_sliceCount_le hr ht
  have hm_N : Measurable (fun ω e ↦ N e ω) :=
    measurable_pi_iff.mpr fun e ↦ (hN.isPoissonRandomMeasure e).measurable
  induction k with
  | zero =>
    have henc : ∀ ω,
        (multiSliceCluster G (fun e ↦ N e ω) t (sliceCount d r t) 0 v).encard.toENNReal = 1 :=
      fun _ ↦ by simp [multiSliceCluster]
    simp_rw [henc]
    simp
  | succ k ih =>
    let a : ℝ := (k : ℝ) * (t / (K : ℝ))
    let b : ℝ := ((k : ℝ) + 1) * (t / (K : ℝ))
    have ha : 0 ≤ a := mul_nonneg (Nat.cast_nonneg k) hstep_nonneg
    have hab : a ≤ b := by dsimp [a, b]; nlinarith
    have hba : r * (b - a) ≤ 1 / (2 * (d + 1 : ℝ)) := by
      have : b - a = t / (K : ℝ) := by dsimp [a, b]; ring
      rwa [this]
    have hdisj : Disjoint (Set.Ioc 0 a) (Set.Ioc a b) :=
      Set.disjoint_left.mpr fun x hx1 hx2 ↦ not_lt_of_ge hx1.2 hx2.1
    have hind := hN.indepFun_restrict measurableSet_Ioc measurableSet_Ioc hdisj
    have hpointwise : ∀ ω,
        (multiSliceCluster G (fun e ↦ N e ω) t K (k + 1) v).encard.toENNReal ≤
          ∑' w : V, Set.indicator {ω' | w ∈ multiSliceCluster G (fun e ↦ N e ω') t K k v} 1 ω *
            (sliceCluster G (fun e ↦ N e ω) a b w).encard.toENNReal := by
      intro ω
      let : MeasurableSpace V := ⊤
      have hunion : multiSliceCluster G (fun e ↦ N e ω) t K (k + 1) v =
          ⋃ (w : V) (_ : w ∈ multiSliceCluster G (fun e ↦ N e ω) t K k v),
            sliceCluster G (fun e ↦ N e ω) a b w := rfl
      rw [hunion, ← Measure.count_apply MeasurableSet.of_discrete]
      calc Measure.count (⋃ (w : V) (_ : w ∈ multiSliceCluster G (fun e ↦ N e ω) t K k v),
              sliceCluster G (fun e ↦ N e ω) a b w)
          ≤ ∑' w : V, Measure.count (⋃ (_ : w ∈ multiSliceCluster G (fun e ↦ N e ω) t K k v),
              sliceCluster G (fun e ↦ N e ω) a b w) :=
            MeasureTheory.measure_iUnion_le _
        _ = ∑' w : V, Set.indicator {ω' | w ∈ multiSliceCluster G (fun e ↦ N e ω') t K k v} 1 ω *
              (sliceCluster G (fun e ↦ N e ω) a b w).encard.toENNReal := by
            refine tsum_congr fun w ↦ ?_
            by_cases hw : w ∈ multiSliceCluster G (fun e ↦ N e ω) t K k v
            · simp [hw, Measure.count_apply MeasurableSet.of_discrete]
            · simp [hw]
    have hmeas_ind : ∀ w : V,
        Measurable (fun M : G.edgeSet → Measure ℝ ↦
          Set.indicator {M' | w ∈ multiSliceCluster G M' t K k v}
            (1 : (G.edgeSet → Measure ℝ) → ℝ≥0∞) M) :=
      fun w ↦ measurable_const.indicator
        (measurableSet_mem_multiSliceCluster_of_measure G t K k v w)
    have hmeas_enc : ∀ w : V,
        Measurable (fun M : G.edgeSet → Measure ℝ ↦ (sliceCluster G M a b w).encard.toENNReal) :=
      fun w ↦ measurable_coe_encard_sliceCluster_of_measure G a b w
    calc ∫⁻ ω, (multiSliceCluster G (fun e ↦ N e ω) t K (k + 1) v).encard.toENNReal ∂P
        ≤ ∫⁻ ω, ∑' w : V,
            Set.indicator {ω' | w ∈ multiSliceCluster G (fun e ↦ N e ω') t K k v} 1 ω *
              (sliceCluster G (fun e ↦ N e ω) a b w).encard.toENNReal ∂P :=
          lintegral_mono hpointwise
      _ = ∑' w : V, ∫⁻ ω,
            Set.indicator {ω' | w ∈ multiSliceCluster G (fun e ↦ N e ω') t K k v} 1 ω *
              (sliceCluster G (fun e ↦ N e ω) a b w).encard.toENNReal ∂P := by
          refine MeasureTheory.lintegral_tsum
            (f := fun w ω ↦
              Set.indicator {ω' | w ∈ multiSliceCluster G (fun e ↦ N e ω') t K k v} 1 ω *
                (sliceCluster G (fun e ↦ N e ω) a b w).encard.toENNReal) fun w ↦ ?_
          have hm1 : Measurable (fun ω ↦
              Set.indicator {ω' | w ∈ multiSliceCluster G (fun e ↦ N e ω') t K k v} 1 ω) :=
            (hmeas_ind w).comp hm_N
          have hm2 : Measurable (fun ω ↦
              (sliceCluster G (fun e ↦ N e ω) a b w).encard.toENNReal) :=
            (hmeas_enc w).comp hm_N
          exact (hm1.mul hm2).aemeasurable
      _ = ∑' w : V,
            (∫⁻ ω, Set.indicator {ω' | w ∈ multiSliceCluster G (fun e ↦ N e ω') t K k v} 1 ω ∂P) *
              (∫⁻ ω, (sliceCluster G (fun e ↦ N e ω) a b w).encard.toENNReal ∂P) := by
          refine tsum_congr fun w ↦ ?_
          have h1 : (fun ω ↦
              Set.indicator {ω' | w ∈ multiSliceCluster G (fun e ↦ N e ω') t K k v}
                (1 : Ω → ℝ≥0∞) ω) =
              (fun M ↦ Set.indicator {M' | w ∈ multiSliceCluster G M' t K k v}
                (1 : (G.edgeSet → Measure ℝ) → ℝ≥0∞) M) ∘
                (fun ω e ↦ (N e ω).restrict (Set.Ioc 0 a)) := by
            ext ω
            simp only [Function.comp_apply]
            have hmem_iff : w ∈ multiSliceCluster G (fun e ↦ N e ω) t K k v ↔
                w ∈ multiSliceCluster G (fun e ↦ (N e ω).restrict (Set.Ioc 0 a)) t K k v := by
              rw [multiSliceCluster_eq_restrict G (fun e ↦ N e ω) ht K hK1 k v]
            by_cases hw : w ∈ multiSliceCluster G (fun e ↦ N e ω) t K k v
            · have hw' := hmem_iff.mp hw
              simp [hw, hw']
            · have hw' : w ∉ multiSliceCluster G (fun e ↦ (N e ω).restrict (Set.Ioc 0 a)) t K k v :=
                fun h ↦ hw (hmem_iff.mpr h)
              simp [hw, hw']
          have h2 : (fun ω ↦ (sliceCluster G (fun e ↦ N e ω) a b w).encard.toENNReal) =
              (fun M ↦ (sliceCluster G M a b w).encard.toENNReal) ∘
                (fun ω e ↦ (N e ω).restrict (Set.Ioc a b)) := by
            ext ω
            simp only [Function.comp_apply]
            rw [sliceCluster_restrict_of_subset G (fun e ↦ N e ω) Set.Subset.rfl w]
          have h1' := congrArg (fun f ↦ ∫⁻ ω, f ω ∂P) h1
          have h2' := congrArg (fun f ↦ ∫⁻ ω, f ω ∂P) h2
          rw [h1', h2']
          conv_lhs =>
            arg 2
            ext ω
            rw [congrFun h1 ω, congrFun h2 ω]
          have hm_r1 : Measurable (fun ω e ↦ (N e ω).restrict (Set.Ioc 0 a)) :=
            measurable_pi_iff.mpr fun e ↦
              ((hN.isPoissonRandomMeasure e).restrict measurableSet_Ioc).measurable
          have hm_r2 : Measurable (fun ω e ↦ (N e ω).restrict (Set.Ioc a b)) :=
            measurable_pi_iff.mpr fun e ↦
              ((hN.isPoissonRandomMeasure e).restrict measurableSet_Ioc).measurable
          exact ProbabilityTheory.lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun''
            ((hmeas_ind w).comp hm_r1).aemeasurable
            ((hmeas_enc w).comp hm_r2).aemeasurable
            (hind.comp (hmeas_ind w) (hmeas_enc w))
      _ ≤ ∑' w : V,
            (∫⁻ ω, Set.indicator {ω' | w ∈ multiSliceCluster G (fun e ↦ N e ω') t K k v} 1 ω ∂P) *
              2 :=
          tsum_le_tsum fun w ↦
            mul_le_mul_of_nonneg_left (hN.lintegral_sliceCluster_le_two hG hr ha hab hba w)
              zero_le
      _ = (∑' w : V,
            ∫⁻ ω, Set.indicator {ω' | w ∈ multiSliceCluster G (fun e ↦ N e ω') t K k v} 1 ω ∂P) *
              2 := ENNReal.tsum_mul_right
      _ = (∫⁻ ω, (multiSliceCluster G (fun e ↦ N e ω) t K k v).encard.toENNReal ∂P) * 2 := by
          congr 1
          rw [← MeasureTheory.lintegral_tsum
            (f := fun w ω ↦
              Set.indicator {ω' | w ∈ multiSliceCluster G (fun e ↦ N e ω') t K k v} 1 ω)
            fun w ↦ ((hmeas_ind w).comp hm_N).aemeasurable]
          congr 1
          ext ω
          rw [coe_encard_eq_tsum]
          refine tsum_congr fun w ↦ ?_
          by_cases hw : w ∈ multiSliceCluster G (fun e ↦ N e ω) t K k v <;> simp [hw]
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ k) * 2 :=
          mul_le_mul_of_nonneg_right ih zero_le_two
      _ = ENNReal.ofReal ((2 : ℝ) ^ (k + 1)) := by
          rw [pow_succ, ENNReal.ofReal_mul (by positivity)]
          norm_num

/-- Expected finiteness of the first-passage percolation causal cluster (Corollary 2.3): for a
countable bounded-degree graph `G`, `0 ≤ r`, `0 ≤ t`, and `v : V`,
`∫⁻ ω, (fppCluster G (fun e ↦ N e ω) t v).encard.toENNReal ∂P < ⊤`. -/
theorem IsEdgePoissonClocks.lintegral_fppCluster_lt_top {V Ω : Type*} [MeasurableSpace Ω]
    [Countable V] {G : SimpleGraph V} {d : ℕ} (hG : G.HasBoundedDegree d) {r t : ℝ}
    {P : Measure Ω} {N : G.edgeSet → Ω → Measure ℝ} (hN : IsEdgePoissonClocks G r P N)
    (hr : 0 ≤ r) (ht : 0 ≤ t) (v : V) :
    ∫⁻ ω, (fppCluster G (fun e ↦ N e ω) t v).encard.toENNReal ∂P < ⊤ := by
  let K := sliceCount d r t
  calc ∫⁻ ω, (fppCluster G (fun e ↦ N e ω) t v).encard.toENNReal ∂P
      ≤ ∫⁻ ω, (multiSliceCluster G (fun e ↦ N e ω) t K K v).encard.toENNReal ∂P :=
        lintegral_mono fun ω ↦ ENat.toENNReal_le.mpr
          (Set.encard_mono
            (fppCluster_subset_multiSliceCluster G (fun e ↦ N e ω) t
              (one_le_sliceCount d r t) v))
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ K) := hN.lintegral_multiSliceCluster_le hG hr ht K v
    _ < ⊤ := ENNReal.ofReal_lt_top

end Papers.arxiv_2408_06859
end
