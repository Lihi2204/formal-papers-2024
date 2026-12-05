module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy M. Chan, Qizheng He, Jie Xue,
   "Enclosing Points with Geometric Objects", arXiv:2402.17322,
   https://arxiv.org/abs/2402.17322. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_17322.FlowRounding
public import Papers.arxiv_2402_17322.PolygonalUnwinding
public import Papers.arxiv_2402_17322.SegmentOuterFace

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time `O(α(n) log n)`-Approximation for Enclosing Points with Segments

This module assembles the full Section 3 pipeline of Chan, He, and Xue, *Enclosing Points with
Geometric Objects* (`arXiv:2402.17322`, `main.tex:290-434`), unconditionally under standard Lean
axioms:

1. **Chord graph & circulation LP (`segChordGraph`)**: over the arrangement vertices
   `segVerts 𝒪_valid` of segments avoiding `X`, constructs the paired digraph of directed
   subsegments contained in input segments, with antisymmetric `{-1, 0, 1}` winding weights given
   by `signedRayCross`.
2. **LP feasibility & `O(OPT · α(OPT))` bound**: embeds the outer-face chord circulation from
   `exists_segment_outerFace_circulation` for an optimal solution `S*` into `segChordGraph`.
3. **Flow decomposition, polygonal unwinding, and derandomized rounding
   (`enclosingSegmentsAlg`)**: runs `solveCirculationLP`, decomposes into vertex-simple directed
   cycles (`exists_flowDecompose`), unwinds each cycle into simple polygons
   (`exists_unwindPolygon`), and applies `derandomizedRound` (`Cslib.PessimisticEstimator.greedy`).
4. **Headline Theorem 1 (`thm_enclosing_segments`, `main.tex:432-434`)**: proves feasibility,
   the `O(α(n) log n)` approximation ratio, and the polynomial step bound `enclosingSegmentsSteps ≤
   segPolySteps (X.card + 𝒪.card)`, together with an unconditional non-degenerate 4-segment witness
   (`witness_enclosing_segments`).
-/

public section

namespace Papers.arxiv_2402_17322

open Complex Finset Set

/-! ### Chord digraph and cycle-to-polygon bridge -/

section ChordDigraph

/-- Segments in `𝒪` that avoid every point in `X`. -/
noncomputable def validSegments (X : Finset ℂ) (𝒪 : Finset ClosedSegment) :
    Finset ClosedSegment := by
  classical
  exact 𝒪.filter fun s ↦ ∀ x ∈ X, x ∉ s.toSet

/-- Directed chord edge set on `segVerts L`: all pairs `(u, v)` of distinct arrangement vertices
such that `segment ℝ u v ⊆ s.toSet` for some `s ∈ L`. -/
noncomputable def segChordEdgeSet (L : Finset ClosedSegment) : Finset (ℂ × ℂ) := by
  classical
  exact (segVerts L ×ˢ segVerts L).filter fun p ↦ p.1 ≠ p.2 ∧ ∃ s ∈ L, segment ℝ p.1 p.2 ⊆ s.toSet

/-- Paired directed chord graph on `(segVerts L, segChordEdgeSet L)`. -/
noncomputable def segChordGraph (L : Finset ClosedSegment) :
    PairedDigraph ↥(segVerts L) ↥(segChordEdgeSet L) where
  src e := ⟨e.1.1, by
    classical
    exact (Finset.mem_product.mp (Finset.mem_filter.mp e.2).1).1⟩
  dst e := ⟨e.1.2, by
    classical
    exact (Finset.mem_product.mp (Finset.mem_filter.mp e.2).1).2⟩
  rev :=
    { toFun := fun e ↦ ⟨(e.1.2, e.1.1), by
        classical
        have h := Finset.mem_filter.mp e.2
        have hp := Finset.mem_product.mp h.1
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp.2, hp.1⟩, h.2.1.symm, ?_⟩
        obtain ⟨s, hs, hsub⟩ := h.2.2
        exact ⟨s, hs, by rwa [segment_symm]⟩⟩
      invFun := fun e ↦ ⟨(e.1.2, e.1.1), by
        classical
        have h := Finset.mem_filter.mp e.2
        have hp := Finset.mem_product.mp h.1
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp.2, hp.1⟩, h.2.1.symm, ?_⟩
        obtain ⟨s, hs, hsub⟩ := h.2.2
        exact ⟨s, hs, by rwa [segment_symm]⟩⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  rev_rev := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
  rev_ne := fun e h ↦ by
    classical
    have h1 : e.1.2 = e.1.1 := congrArg (fun x : ↥(segChordEdgeSet L) ↦ x.1.1) h
    exact (Finset.mem_filter.mp e.2).2.1 h1.symm
  src_rev := fun _ ↦ rfl
  dst_rev := fun _ ↦ rfl

private theorem segChordGraph_wind_antisymm (X : Finset ℂ) (L : Finset ClosedSegment) :
    (segChordGraph L).IsAntisymmWinding
      (fun (q : ↥X) (e : ↥(segChordEdgeSet L)) ↦ signedRayCross e.1.1 e.1.2 q.1) where
  rev_neg q e := signedRayCross_reverse e.1.1 e.1.2 q.1
  abs_le_one q e := abs_signedRayCross_le_one e.1.1 e.1.2 q.1

private theorem isDirectedWalk_src_head {V E : Type*} {G : PairedDigraph V E}
    {u v : V} {es : List E} (hw : G.IsDirectedWalk u v es) :
    ∀ e t, es = e :: t → G.src e = u := by
  intro e t h; subst h; cases hw with | cons hs _ => exact hs

private theorem isDirectedWalk_src_getElem_zero {V E : Type*} {G : PairedDigraph V E}
    {u v : V} {es : List E} (hw : G.IsDirectedWalk u v es) (h0 : 0 < es.length) :
    G.src (es[0]'h0) = u := by
  cases hw with
  | nil _ => simp at h0
  | cons hs _ => exact hs

private theorem isDirectedWalk_dst_last {V E : Type*} {G : PairedDigraph V E}
    {u v : V} {es : List E} (hw : G.IsDirectedWalk u v es) :
    ∀ i (hi : i < es.length),
      G.dst (es[i]'hi) =
        if h : i + 1 < es.length then G.src (es[i + 1]'h) else v := by
  induction hw with
  | nil _ => intro i hi; simp at hi
  | @cons u v e rest hs hrest ih =>
    intro i hi
    cases i with
    | zero =>
      cases hrest with
      | nil _ => simp
      | cons hs' _ => simp [hs']
    | succ i' =>
      simp only [List.length_cons, List.getElem_cons_succ]
      have h1 := ih i' (by simpa using hi)
      by_cases hlt : i' + 1 < rest.length
      · have hlt' : i' + 1 + 1 < rest.length + 1 := by omega
        rw [dite_eq_left hlt']; rw [dite_eq_left hlt] at h1; exact h1
      · have hlt' : ¬ (i' + 1 + 1 < rest.length + 1) := by omega
        rw [dite_eq_right hlt']; rw [dite_eq_right hlt] at h1; exact h1

private theorem finRotate_val_last' {n : ℕ} (hn : 0 < n) :
    (finRotate n ⟨n - 1, by omega⟩).1 = 0 := by
  cases n with
  | zero => omega
  | succ k =>
    have hfin : (⟨k + 1 - 1, by omega⟩ : Fin (k + 1)) = Fin.last k := Fin.ext (by simp)
    rw [hfin, finRotate_last]; rfl

private theorem polyEdges_of_directedCycle {V E : Type*} {G : PairedDigraph V E}
    (coord : V → ℂ) (C : G.DirectedCycle) :
    polyEdges (C.edges.map fun e ↦ coord (G.src e)) =
      C.edges.map fun e ↦ (coord (G.src e), coord (G.dst e)) := by
  have hlen_pos : 0 < C.edges.length := List.length_pos_of_ne_nil C.nonempty
  refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
  have hi : i < C.edges.length := by simpa using hi2
  have hpe := getElem_polyEdges (C.edges.map fun e ↦ coord (G.src e)) i (by simpa using hi)
  rw [hpe, List.getElem_map]
  simp only [polyOfList_apply, List.getElem_map]
  apply Prod.ext
  · rfl
  · have hdst := isDirectedWalk_dst_last C.isWalk i hi
    by_cases hlt : i + 1 < C.edges.length
    · rw [dite_eq_left hlt] at hdst
      have hrot : (finRotate (C.edges.map fun e ↦ coord (G.src e)).length
          ⟨i, by simpa using hi⟩).1 = i + 1 :=
        finRotate_val_of_lt _ (by simpa using hlt)
      simp only [hrot, hdst]
    · rw [dite_eq_right hlt] at hdst
      have hlen_m : (C.edges.map fun e ↦ coord (G.src e)).length = C.edges.length :=
        List.length_map _
      have hlast_idx : i = (C.edges.map fun e ↦ coord (G.src e)).length - 1 := by omega
      have hfin_eq : (⟨i, by simpa using hi⟩ : Fin (C.edges.map fun e ↦ coord (G.src e)).length) =
          ⟨(C.edges.map fun e ↦ coord (G.src e)).length - 1, by omega⟩ := Fin.ext hlast_idx
      have hrot : (finRotate (C.edges.map fun e ↦ coord (G.src e)).length
          ⟨i, by simpa using hi⟩).1 = 0 := by
        rw [hfin_eq]; exact finRotate_val_last' (by omega)
      have hhead : G.src (C.edges[0]'hlen_pos) = C.start :=
        isDirectedWalk_src_getElem_zero C.isWalk hlen_pos
      simp only [hrot, hdst, hhead]

/-- Choose at most one input segment from `L` covering each edge of a polygon `P`. -/
noncomputable def segsOfPoly (L : Finset ClosedSegment) (P : List ℂ) : Finset ClosedSegment := by
  classical
  exact (polyEdges P).toFinset.biUnion fun e ↦
    if h : ∃ s ∈ L, segment ℝ e.1 e.2 ⊆ s.toSet then {Classical.choose h} else ∅

private theorem segsOfPoly_subset (L : Finset ClosedSegment) (P : List ℂ) :
    segsOfPoly L P ⊆ L := by
  classical
  intro s hs
  obtain ⟨e, -, hse⟩ := Finset.mem_biUnion.mp hs
  by_cases h : ∃ s' ∈ L, segment ℝ e.1 e.2 ⊆ s'.toSet
  · rw [dite_eq_left h, Finset.mem_singleton] at hse
    rw [hse]; exact (Classical.choose_spec h).1
  · rw [dite_eq_right h] at hse; exact (Finset.notMem_empty _ hse).elim

private theorem card_segsOfPoly_le (L : Finset ClosedSegment) (P : List ℂ) :
    (segsOfPoly L P).card ≤ P.length := by
  classical
  calc (segsOfPoly L P).card
      ≤ ∑ e ∈ (polyEdges P).toFinset,
          (if h : ∃ s ∈ L, segment ℝ e.1 e.2 ⊆ s.toSet then
            ({Classical.choose h} : Finset ClosedSegment) else ∅).card := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ (polyEdges P).toFinset, 1 := Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> simp
    _ = (polyEdges P).toFinset.card := by simp
    _ ≤ (polyEdges P).length := List.toFinset_card_le _
    _ = P.length := length_polyEdges P

private theorem polyTrace_subset_segsOfPoly (L : Finset ClosedSegment) (P : List ℂ)
    (hcov : ∀ e ∈ polyEdges P, ∃ s ∈ L, segment ℝ e.1 e.2 ⊆ s.toSet) :
    polyTrace P ⊆ unionObjects ClosedSegment.toSet (segsOfPoly L P) := by
  classical
  intro z hz
  rw [polyTrace_eq_biUnion_polyEdges] at hz
  obtain ⟨e, he, hze⟩ := Set.mem_iUnion₂.mp hz
  have h := hcov e he
  refine mem_unionObjects_iff.mpr ⟨Classical.choose h, ?_, (Classical.choose_spec h).2 hze⟩
  exact Finset.mem_biUnion.mpr ⟨e, List.mem_toFinset.mpr he, by rw [dite_eq_left h]; simp⟩

end ChordDigraph

/-! ### Deterministic polynomial-time `O(α(n) log n)`-approximation algorithm -/

section Algorithm

/-- Constant factor in the `O(α(n) log n)` approximation bound of Theorem 1 (`main.tex:432`). -/
def segApproxConst : ℕ := 48 * segOuterFaceConst + 48

/-- Explicit polynomial upper bound on the step count of `enclosingSegmentsAlg` in terms of
`n = |X| + |𝒪|`. -/
def segPolySteps (n : ℕ) : ℕ := 500 * (n + 2) ^ 16

/-- Deterministic polynomial-time `O(α(n) log n)`-approximation algorithm for
`Enclosing-All-Points` with line segments (`main.tex:290-434`): solves the chord-circulation LP via
`solveCirculationLP`, decomposes into vertex-simple directed cycles (`exists_flowDecompose`),
unwinds each cycle into simple polygons (`exists_unwindPolygon`), applies Raghavan pessimistic-
estimator derandomized rounding (`derandomizedRound`), and outputs the union of covering host
segments. -/
noncomputable def enclosingSegmentsAlg (X : Finset ℂ) (𝒪 : Finset ClosedSegment) :
    Finset ClosedSegment := by
  classical
  exact if X = ∅ then ∅
  else
    let L := validSegments X 𝒪
    let G := segChordGraph L
    let wind : ↥X → ↥(segChordEdgeSet L) → ℤ := fun q e ↦ signedRayCross e.1.1 e.1.2 q.1
    match hlp : G.solveCirculationLP wind with
    | none => ∅
    | some x =>
      if hx : G.IsCirculation x then
        let decomp := Classical.choose (G.exists_flowDecompose hx)
        let unwindCycle : G.DirectedCycle → List (List ℂ) := fun C ↦
          Classical.choose (exists_unwindPolygon C.edges.length
            (C.edges.map fun e ↦ (G.src e).1) (by simp))
        let items : List (List ℂ × ℝ) :=
          (decomp.map fun p ↦ (unwindCycle p.1).map fun P ↦ (P, p.2)).flatten
        let covers : ↥X → List ℂ × ℝ → Prop := fun q it ↦ polySignedWind it.1 q.1 ≠ 0
        let chosen := derandomizedRound items (fun it ↦ it.2)
          (fun it ↦ ((segsOfPoly L it.1).card : ℝ)) covers
        chosen.foldr (fun it acc ↦ segsOfPoly L it.1 ∪ acc) ∅
      else ∅

/-- Total arithmetic / oracle step count performed by `enclosingSegmentsAlg`: ellipsoid LP steps
(`solveCirculationLPSteps`), flow decomposition (`|E|`), cycle unwinding (`3 |E| |V|`), and
pessimistic-estimator derandomized rounding (`3 |E| |V| |X|`). -/
noncomputable def enclosingSegmentsSteps (X : Finset ℂ) (𝒪 : Finset ClosedSegment) : ℕ := by
  classical
  exact if X = ∅ then 0
  else
    let L := validSegments X 𝒪
    let V := ↥(segVerts L)
    let E := ↥(segChordEdgeSet L)
    PairedDigraph.solveCirculationLPSteps V E + Fintype.card E +
      3 * Fintype.card E * Fintype.card V * (X.card + 1)

private theorem list_sum_map_intCast {α : Type*} (L : List α) (f : α → ℤ) :
    (L.map fun a ↦ (f a : ℝ)).sum = ((L.map f).sum : ℝ) := by
  induction L with
  | nil => simp
  | cons a t ih => simp [ih]

private theorem list_sum_map_le {α : Type*} (L : List α) (f g : α → ℝ)
    (h : ∀ a ∈ L, f a ≤ g a) : (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    linarith [h a List.mem_cons_self, ih fun x hx ↦ h x (List.mem_cons_of_mem a hx)]

private theorem card_foldr_union_le {α β : Type*} [DecidableEq β] (f : α → Finset β) :
    ∀ L : List α, (L.foldr (fun a acc ↦ f a ∪ acc) ∅).card ≤ (L.map fun a ↦ (f a).card).sum
  | [] => by simp
  | a :: t => by
    simp only [List.foldr_cons, List.map_cons, List.sum_cons]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left (card_foldr_union_le f t) _)

private theorem foldr_union_subset {α β : Type*} [DecidableEq β] {f : α → Finset β} {B : Finset β} :
    ∀ L : List α, (∀ a ∈ L, f a ⊆ B) → L.foldr (fun a acc ↦ f a ∪ acc) ∅ ⊆ B
  | [], _ => Finset.empty_subset _
  | a :: t, h => by
    simp only [List.foldr_cons]
    exact Finset.union_subset (h a List.mem_cons_self)
      (foldr_union_subset t fun x hx ↦ h x (List.mem_cons_of_mem a hx))

private theorem subset_foldr_union_of_mem {α β : Type*} [DecidableEq β] {f : α → Finset β} :
    ∀ {L : List α} {a : α}, a ∈ L → f a ⊆ L.foldr (fun x acc ↦ f x ∪ acc) ∅
  | [], _, h => by simp at h
  | b :: t, a, h => by
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | ht
    · exact Finset.subset_union_left
    · exact (subset_foldr_union_of_mem ht).trans Finset.subset_union_right

private theorem sum_flatten_map_real {α β : Type*} (L : List α) (g : α → List β) (f : β → ℝ) :
    ((L.map g).flatten.map f).sum = (L.map fun a ↦ ((g a).map f).sum).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.flatten_cons, List.map_append, List.sum_append, ih,
      List.sum_cons]

private theorem enclosingSegmentsSteps_le (X : Finset ℂ) (𝒪 : Finset ClosedSegment) :
    enclosingSegmentsSteps X 𝒪 ≤ segPolySteps (X.card + 𝒪.card) := by
  classical
  unfold enclosingSegmentsSteps
  split_ifs with hX
  · exact Nat.zero_le _
  · set L := validSegments X 𝒪
    set n := X.card + 𝒪.card
    have hL_le : L.card ≤ n := (Finset.card_filter_le _ _).trans (Nat.le_add_left _ _)
    have hV_le : Fintype.card ↥(segVerts L) ≤ 2 * (n + 2) ^ 2 := by
      rw [Fintype.card_coe]
      have h1 := card_segVerts_le L
      have h2 : L.card ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hL_le 2
      nlinarith
    have hE_le : Fintype.card ↥(segChordEdgeSet L) ≤ 4 * (n + 2) ^ 4 := by
      rw [Fintype.card_coe]
      have h1 : (segChordEdgeSet L).card ≤ (segVerts L ×ˢ segVerts L).card :=
        Finset.card_filter_le _ _
      rw [Finset.card_product] at h1
      have hV' : (segVerts L).card ≤ 2 * (n + 2) ^ 2 := by
        simpa [Fintype.card_coe] using hV_le
      have hsq : (segVerts L).card * (segVerts L).card ≤
          (2 * (n + 2) ^ 2) * (2 * (n + 2) ^ 2) := Nat.mul_le_mul hV' hV'
      have hring : (2 * (n + 2) ^ 2) * (2 * (n + 2) ^ 2) = 4 * (n + 2) ^ 4 := by ring
      omega
    have hN2 : 2 ≤ n + 2 := by omega
    have hE1_le : Fintype.card ↥(segChordEdgeSet L) + 1 ≤ 5 * (n + 2) ^ 4 := by
      have : 1 ≤ (n + 2) ^ 4 := Nat.one_le_pow 4 (n + 2) (by omega)
      omega
    have hV1_le : Fintype.card ↥(segVerts L) + 1 ≤ 3 * (n + 2) ^ 2 := by
      have : 1 ≤ (n + 2) ^ 2 := Nat.one_le_pow 2 (n + 2) (by omega)
      omega
    have hlogE : Nat.log 2 (Fintype.card ↥(segChordEdgeSet L)) ≤ 4 * (n + 2) ^ 4 :=
      (Nat.log_le_self 2 _).trans hE_le
    have hM_le : 16 * (Fintype.card ↥(segChordEdgeSet L) + 1) ^ 3 *
        (Fintype.card ↥(segVerts L) + 1) ≤ 6000 * (n + 2) ^ 14 := by
      have hpow : (Fintype.card ↥(segChordEdgeSet L) + 1) ^ 3 ≤ (5 * (n + 2) ^ 4) ^ 3 :=
        Nat.pow_le_pow_left hE1_le 3
      calc 16 * (Fintype.card ↥(segChordEdgeSet L) + 1) ^ 3 * (Fintype.card ↥(segVerts L) + 1)
          ≤ 16 * (5 * (n + 2) ^ 4) ^ 3 * (3 * (n + 2) ^ 2) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 16 hpow) hV1_le
        _ = 6000 * (n + 2) ^ 14 := by ring
    have hlogM_le : Nat.log 2 (16 * (Fintype.card ↥(segChordEdgeSet L) + 1) ^ 3 *
        (Fintype.card ↥(segVerts L) + 1)) + 2 ≤ 15 + 14 * (n + 2) := by
      have h1 : 6000 * (n + 2) ^ 14 < 2 ^ (13 + 14 * (n + 2)) := by
        have hlt1 : 6000 < 2 ^ 13 := by norm_num
        have hlt2 : (n + 2) ^ 14 ≤ (2 ^ (n + 2)) ^ 14 :=
          Nat.pow_le_pow_left (Nat.lt_two_pow_self.le) 14
        rw [← Nat.pow_mul, mul_comm (n + 2) 14] at hlt2
        calc 6000 * (n + 2) ^ 14
            < 2 ^ 13 * (2 ^ (14 * (n + 2))) :=
              Nat.mul_lt_mul_of_lt_of_le' hlt1 hlt2 (Nat.pow_pos (by omega))
          _ = 2 ^ (13 + 14 * (n + 2)) := (Nat.pow_add 2 13 (14 * (n + 2))).symm
      have h2 := Nat.log_lt_of_lt_pow (by positivity) (lt_of_le_of_lt hM_le h1)
      omega
    have hlogE_le : Nat.log 2 (Fintype.card ↥(segChordEdgeSet L)) + 3 ≤ 4 * (n + 2) + 5 := by
      have h1 : 4 * (n + 2) ^ 4 < 2 ^ (3 + 4 * (n + 2)) := by
        have hlt1 : 4 < 2 ^ 3 := by norm_num
        have hlt2 : (n + 2) ^ 4 ≤ (2 ^ (n + 2)) ^ 4 :=
          Nat.pow_le_pow_left (Nat.lt_two_pow_self.le) 4
        rw [← Nat.pow_mul, mul_comm (n + 2) 4] at hlt2
        calc 4 * (n + 2) ^ 4
            < 2 ^ 3 * 2 ^ (4 * (n + 2)) :=
              Nat.mul_lt_mul_of_lt_of_le' hlt1 hlt2 (Nat.pow_pos (by omega))
          _ = 2 ^ (3 + 4 * (n + 2)) := (Nat.pow_add 2 3 (4 * (n + 2))).symm
      have h2 : Nat.log 2 (Fintype.card ↥(segChordEdgeSet L)) < 3 + 4 * (n + 2) := by
        by_cases hE0 : Fintype.card ↥(segChordEdgeSet L) = 0
        · rw [hE0]; simp
        · exact Nat.log_lt_of_lt_pow hE0 (lt_of_le_of_lt hE_le h1)
      omega
    have hlp_steps : PairedDigraph.solveCirculationLPSteps ↥(segVerts L) ↥(segChordEdgeSet L) ≤
        450 * (n + 2) ^ 16 := by
      rw [PairedDigraph.solveCirculationLPSteps_eq]
      have hA : Nat.log 2 (Fintype.card ↥(segChordEdgeSet L)) + 3 ≤ 7 * (n + 2) := by omega
      have hB : 2 * Fintype.card ↥(segChordEdgeSet L) *
          (Fintype.card ↥(segChordEdgeSet L) + 1) ≤ 40 * (n + 2) ^ 8 := by
        calc 2 * Fintype.card ↥(segChordEdgeSet L) * (Fintype.card ↥(segChordEdgeSet L) + 1)
            ≤ 2 * (4 * (n + 2) ^ 4) * (5 * (n + 2) ^ 4) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 2 hE_le) hE1_le
          _ = 40 * (n + 2) ^ 8 := by ring
      have hC : Nat.log 2 (16 * (Fintype.card ↥(segChordEdgeSet L) + 1) ^ 3 *
          (Fintype.card ↥(segVerts L) + 1)) + 2 ≤ 22 * (n + 2) := by omega
      have h64 : 64 ≤ (n + 2) ^ 6 := by
        calc 64 = 2 ^ 6 := by norm_num
          _ ≤ (n + 2) ^ 6 := Nat.pow_le_pow_left hN2 6
      calc (Nat.log 2 (Fintype.card ↥(segChordEdgeSet L)) + 3) *
            (2 * Fintype.card ↥(segChordEdgeSet L) * (Fintype.card ↥(segChordEdgeSet L) + 1) *
              (Nat.log 2 (16 * (Fintype.card ↥(segChordEdgeSet L) + 1) ^ 3 *
                (Fintype.card ↥(segVerts L) + 1)) + 2))
          ≤ (7 * (n + 2)) * (40 * (n + 2) ^ 8 * (22 * (n + 2))) :=
            Nat.mul_le_mul hA (Nat.mul_le_mul hB hC)
        _ = 6160 * (n + 2) ^ 10 := by ring
        _ ≤ (450 * 64) * (n + 2) ^ 10 := Nat.mul_le_mul_right _ (by norm_num)
        _ ≤ (450 * (n + 2) ^ 6) * (n + 2) ^ 10 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 450 h64)
        _ = 450 * (n + 2) ^ 16 := by ring
    have hrem : Fintype.card ↥(segChordEdgeSet L) +
        3 * Fintype.card ↥(segChordEdgeSet L) * Fintype.card ↥(segVerts L) * (X.card + 1) ≤
        50 * (n + 2) ^ 16 := by
      have hX1 : X.card + 1 ≤ n + 2 := by omega
      have hmul : 3 * Fintype.card ↥(segChordEdgeSet L) * Fintype.card ↥(segVerts L) *
          (X.card + 1) ≤ 24 * (n + 2) ^ 7 := by
        calc 3 * Fintype.card ↥(segChordEdgeSet L) * Fintype.card ↥(segVerts L) * (X.card + 1)
            ≤ 3 * (4 * (n + 2) ^ 4) * (2 * (n + 2) ^ 2) * (n + 2) :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3 hE_le) hV_le) hX1
          _ = 24 * (n + 2) ^ 7 := by ring
      have hp4 : (n + 2) ^ 4 ≤ (n + 2) ^ 16 := Nat.pow_le_pow_right (by omega) (by omega)
      have hp7 : (n + 2) ^ 7 ≤ (n + 2) ^ 16 := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    unfold segPolySteps; dsimp only; omega

/-- **Theorem 1 (`main.tex:432-434`)**:
There exists a deterministic polynomial-time `O(α(n) log n)`-approximation algorithm
(`enclosingSegmentsAlg`) for `Enclosing-All-Points` with line segments, where `n = |X| + |𝒪|` is
the total number of points and segments. -/
theorem thm_enclosing_segments (X : Finset ℂ) (𝒪 : Finset ClosedSegment)
    (hfeas : ∃ S ⊆ 𝒪, EnclosesAll X ClosedSegment.toSet S) :
    enclosingSegmentsAlg X 𝒪 ⊆ 𝒪 ∧
    EnclosesAll X ClosedSegment.toSet (enclosingSegmentsAlg X 𝒪) ∧
    ((enclosingSegmentsAlg X 𝒪).card : ℝ) ≤
      (segApproxConst : ℝ) *
        (Nat.inverseAckermann (X.card + 𝒪.card) : ℝ) *
        Real.log ((X.card + 𝒪.card : ℝ) + 2) *
        (enclosingOpt X ClosedSegment.toSet 𝒪 : ℝ) ∧
    enclosingSegmentsSteps X 𝒪 ≤ segPolySteps (X.card + 𝒪.card) := by
  classical
  by_cases hX : X = ∅
  · subst hX
    refine ⟨by simp [enclosingSegmentsAlg],
      by rw [enclosesAll_iff]; simp [enclosingSegmentsAlg], ?_,
      by simp [enclosingSegmentsSteps]⟩
    simp only [enclosingSegmentsAlg, ↓reduceIte, Finset.card_empty, Nat.cast_zero, zero_add]
    have h1 : 0 ≤ Real.log ((𝒪.card : ℝ) + 2) :=
      Real.log_nonneg (by have : (0 : ℝ) ≤ 𝒪.card := Nat.cast_nonneg _; linarith)
    positivity
  · have hXne : X.Nonempty := Finset.nonempty_iff_ne_empty.mpr hX
    set L := validSegments X 𝒪
    set G := segChordGraph L
    let wind : ↥X → ↥(segChordEdgeSet L) → ℤ := fun q e ↦ signedRayCross e.1.1 e.1.2 q.1
    have hL_sub_𝒪 : L ⊆ 𝒪 := Finset.filter_subset _ _
    have hL_avoid : ∀ s ∈ L, ∀ x ∈ X, x ∉ s.toSet := fun s hs ↦ (Finset.mem_filter.mp hs).2
    -- Optimal solution `S*` avoids `X`, so `S* ⊆ L`, and its outer-face chords give LP feasibility.
    obtain ⟨Sstar, hSstar_sub, hSstar_encl, hSstar_card⟩ := exists_enclosingOpt_witness hfeas
    have hSstar_L : Sstar ⊆ L := fun s hs ↦ Finset.mem_filter.mpr ⟨hSstar_sub hs, fun x hx hxs ↦
      (enclosesAll_iff.mp hSstar_encl x hx).notMem (mem_unionObjects_iff.mpr ⟨s, hs, hxs⟩)⟩
    obtain ⟨Eopt, hEopt_spec, -, hEopt_alpha, hEopt_div, hEopt_wind⟩ :=
      exists_segment_outerFace_circulation Sstar
    have hEopt_in : ∀ e ∈ Eopt, e ∈ segChordEdgeSet L := fun e he ↦ by
      obtain ⟨hne, hv1, hv2, s, hs, hseg⟩ := hEopt_spec e he
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨segVerts_mono hSstar_L hv1, segVerts_mono hSstar_L hv2⟩, hne, s, hSstar_L hs, hseg⟩
    let xStar : ↥(segChordEdgeSet L) → ℝ := fun e ↦ if e.1 ∈ Eopt then 1 else 0
    have hxStar_sum : ∑ e : ↥(segChordEdgeSet L), xStar e = (Eopt.card : ℝ) := by
      have h1 : ∑ e : ↥(segChordEdgeSet L), xStar e =
          ∑ e ∈ Finset.univ.filter (fun e : ↥(segChordEdgeSet L) ↦ e.1 ∈ Eopt), (1 : ℝ) := by
        rw [Finset.sum_filter]
      have hbij : ∑ e ∈ Finset.univ.filter (fun e : ↥(segChordEdgeSet L) ↦ e.1 ∈ Eopt), (1 : ℝ) =
          ∑ _e ∈ Eopt, (1 : ℝ) :=
        Finset.sum_bij (fun e _ ↦ e.1)
          (fun e he ↦ (Finset.mem_filter.mp he).2)
          (fun a _ b _ h ↦ Subtype.ext h)
          (fun e he ↦ ⟨⟨e, hEopt_in e he⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩)
          (fun _ _ ↦ rfl)
      rw [h1, hbij]; simp
    have hxStar_feas : G.IsLPFeasible wind xStar := by
      rw [PairedDigraph.isLPFeasible_iff]
      refine ⟨fun e ↦ by dsimp [xStar]; split_ifs <;> constructor <;> norm_num, fun u ↦ ?_,
        fun q ↦ ?_⟩
      · have hdiv_u : G.div xStar u =
            ((∑ e ∈ Eopt, ((if e.1 = u.1 then (1 : ℤ) else 0) -
              if e.2 = u.1 then 1 else 0) : ℤ) : ℝ) := by
          rw [G.div_eq_dotProduct]
          have h1 : G.divVec u ⬝ᵥ xStar =
              ∑ e ∈ Finset.univ.filter (fun e : ↥(segChordEdgeSet L) ↦ e.1 ∈ Eopt),
                ((if e.1.1 = u.1 then (1 : ℝ) else 0) - if e.1.2 = u.1 then 1 else 0) := by
            rw [dotProduct, Finset.sum_filter]
            refine Finset.sum_congr rfl fun e _ ↦ ?_
            have hsrc_iff : G.src e = u ↔ e.1.1 = u.1 := Subtype.ext_iff
            have hdst_iff : G.dst e = u ↔ e.1.2 = u.1 := Subtype.ext_iff
            simp only [PairedDigraph.divVec_apply, hsrc_iff, hdst_iff, xStar]
            split_ifs <;> ring
          rw [h1]
          have h2 : ∑ e ∈ Finset.univ.filter (fun e : ↥(segChordEdgeSet L) ↦ e.1 ∈ Eopt),
              ((if e.1.1 = u.1 then (1 : ℝ) else 0) - if e.1.2 = u.1 then 1 else 0) =
              ∑ e ∈ Eopt, ((if e.1 = u.1 then (1 : ℝ) else 0) - if e.2 = u.1 then 1 else 0) :=
            Finset.sum_bij (fun e _ ↦ e.1)
              (fun e he ↦ (Finset.mem_filter.mp he).2)
              (fun a _ b _ h ↦ Subtype.ext h)
              (fun e he ↦ ⟨⟨e, hEopt_in e he⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩)
              (fun _ _ ↦ rfl)
          rw [h2]; push_cast; rfl
        rw [hdiv_u, hEopt_div u.1, Int.cast_zero]
      · have hsum_w : ∑ e : ↥(segChordEdgeSet L), (wind q e : ℝ) * xStar e =
            ((∑ e ∈ Eopt, signedRayCross e.1 e.2 q.1 : ℤ) : ℝ) := by
          have h1 : ∑ e : ↥(segChordEdgeSet L), (wind q e : ℝ) * xStar e =
              ∑ e ∈ Finset.univ.filter (fun e : ↥(segChordEdgeSet L) ↦ e.1 ∈ Eopt),
                (signedRayCross e.1.1 e.1.2 q.1 : ℝ) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun e _ ↦ by
              dsimp only [wind, xStar]; split_ifs <;> ring
          rw [h1]
          have h2 : ∑ e ∈ Finset.univ.filter (fun e : ↥(segChordEdgeSet L) ↦ e.1 ∈ Eopt),
              (signedRayCross e.1.1 e.1.2 q.1 : ℝ) =
              ∑ e ∈ Eopt, (signedRayCross e.1 e.2 q.1 : ℝ) :=
            Finset.sum_bij (fun e _ ↦ e.1)
              (fun e he ↦ (Finset.mem_filter.mp he).2)
              (fun a _ b _ h ↦ Subtype.ext h)
              (fun e he ↦ ⟨⟨e, hEopt_in e he⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩)
              (fun _ _ ↦ rfl)
          rw [h2]; push_cast; rfl
        rw [hsum_w, hEopt_wind q.1 (enclosesAll_iff.mp hSstar_encl q.1 q.2), Int.cast_one]
    -- Solve the circulation LP.
    obtain ⟨x, hlp_eq, hx_circ, hx_wind, hx_cost⟩ :=
      G.solveCirculationLP_spec (segChordGraph_wind_antisymm X L) hxStar_feas
    -- Establish properties of flow decomposition, unwinding, and derandomized rounding.
    let decomp := Classical.choose (G.exists_flowDecompose hx_circ)
    have ⟨_, hdecomp_pos, _, hdecomp_len, hdecomp_lin⟩ :=
      Classical.choose_spec (G.exists_flowDecompose hx_circ)
    let unwindCycle : G.DirectedCycle → List (List ℂ) := fun C ↦
      Classical.choose (exists_unwindPolygon C.edges.length
        (C.edges.map fun e ↦ (G.src e).1) (by simp))
    have hunwind_spec : ∀ C : G.DirectedCycle,
        (∀ P ∈ unwindCycle C, IsSimplePoly P) ∧
        (∀ P ∈ unwindCycle C, EdgesSubsegmentOf P (C.edges.map fun e ↦ (G.src e).1)) ∧
        (∀ z : ℂ, z ∉ polyTrace (C.edges.map fun e ↦ (G.src e).1) →
          polySignedWind (C.edges.map fun e ↦ (G.src e).1) z =
            ((unwindCycle C).map fun P ↦ polySignedWind P z).sum) ∧
        ((unwindCycle C).map List.length).sum ≤
          if 3 ≤ C.edges.length then 3 * C.edges.length - 6 else 0 := fun C ↦
      Classical.choose_spec (exists_unwindPolygon C.edges.length
        (C.edges.map fun e ↦ (G.src e).1) (by simp))
    let items : List (List ℂ × ℝ) :=
      (decomp.map fun p ↦ (unwindCycle p.1).map fun P ↦ (P, p.2)).flatten
    let covers : ↥X → List ℂ × ℝ → Prop := fun q it ↦ polySignedWind it.1 q.1 ≠ 0
    let chosen := derandomizedRound items (fun it ↦ it.2)
      (fun it ↦ ((segsOfPoly L it.1).card : ℝ)) covers
    have halg_eq : enclosingSegmentsAlg X 𝒪 =
        chosen.foldr (fun it acc ↦ segsOfPoly L it.1 ∪ acc) ∅ := by
      unfold enclosingSegmentsAlg
      rw [ite_eq_right hX]
      dsimp only [L, G]
      split
      · rename_i hnone; rw [hlp_eq] at hnone; cases hnone
      · rename_i x' hsome
        rw [hlp_eq] at hsome; injection hsome with hxx; subst hxx
        rw [dite_eq_left hx_circ]
    have hcycle_cov : ∀ C : G.DirectedCycle,
        ∀ e ∈ polyEdges (C.edges.map fun e ↦ (G.src e).1),
          ∃ s ∈ L, segment ℝ e.1 e.2 ⊆ s.toSet := by
      intro C e he
      rw [polyEdges_of_directedCycle Subtype.val C] at he
      obtain ⟨ed, -, rfl⟩ := List.mem_map.mp he
      exact (Finset.mem_filter.mp ed.2).2.2
    have hitem_props : ∀ it ∈ items,
        0 < it.2 ∧ IsSimplePoly it.1 ∧
        (∀ e ∈ polyEdges it.1, ∃ s ∈ L, segment ℝ e.1 e.2 ⊆ s.toSet) := by
      intro it hit
      obtain ⟨L', hL', hit'⟩ := List.mem_flatten.mp hit
      obtain ⟨⟨C, w⟩, hCw, rfl⟩ := List.mem_map.mp hL'
      obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hit'
      refine ⟨hdecomp_pos (C, w) hCw, (hunwind_spec C).1 P hP, fun e he ↦ ?_⟩
      obtain ⟨e₀, he₀, hsub⟩ := (edgesSubsegmentOf_iff.mp ((hunwind_spec C).2.1 P hP)) e he
      obtain ⟨s, hs, hse₀⟩ := hcycle_cov C e₀ he₀
      exact ⟨s, hs, hsub.trans hse₀⟩
    have hitems_cov : ∀ q : ↥X,
        (1 : ℝ) ≤ (items.map fun it ↦ if covers q it then it.2 else 0).sum := by
      intro q
      have h1 := hx_wind q
      rw [← hdecomp_lin (fun e ↦ (wind q e : ℝ))] at h1
      refine h1.trans ?_
      rw [sum_flatten_map_real]
      refine list_sum_map_le decomp
        (fun p ↦ p.2 * (p.1.edges.map fun e ↦ (wind q e : ℝ)).sum)
        (fun p ↦ (((unwindCycle p.1).map fun P ↦ (P, p.2)).map fun it ↦
          if covers q it then it.2 else 0).sum) fun p hCw ↦ ?_
      rcases p with ⟨C, w⟩
      have hw_pos : 0 < w := hdecomp_pos (C, w) hCw
      have hq_not_tr : q.1 ∉ polyTrace (C.edges.map fun e ↦ (G.src e).1) := fun hmem ↦ by
        rw [polyTrace_eq_biUnion_polyEdges] at hmem
        obtain ⟨e, he, hze⟩ := Set.mem_iUnion₂.mp hmem
        obtain ⟨s, hs, hse⟩ := hcycle_cov C e he
        exact hL_avoid s hs q.1 q.2 (hse hze)
      have hwind_eq : (C.edges.map fun e ↦ (wind q e : ℝ)).sum =
          (polySignedWind (C.edges.map fun e ↦ (G.src e).1) q.1 : ℝ) := by
        rw [polySignedWind_eq_sum_map, polyEdges_of_directedCycle Subtype.val C, List.map_map,
          list_sum_map_intCast]
        rfl
      rw [hwind_eq, (hunwind_spec C).2.2.1 q.1 hq_not_tr]
      have hmap_eq : (((unwindCycle C).map fun P ↦ (P, w)).map fun it ↦
          if covers q it then it.2 else 0).sum =
          w * ((unwindCycle C).map fun P ↦ if polySignedWind P q.1 ≠
            0 then (1 : ℝ) else 0).sum := by
        rw [List.map_map, ← List.sum_map_mul_left]
        congr 1; refine List.map_congr_left fun P _ ↦ ?_
        dsimp only [Function.comp_def, covers]; split_ifs <;> ring
      rw [hmap_eq]
      refine mul_le_mul_of_nonneg_left ?_ hw_pos.le
      have haux : ∀ Ps : List (List ℂ),
          (∀ P ∈ Ps, IsSimplePoly P ∧ q.1 ∉ polyTrace P) →
          ((Ps.map fun P ↦ polySignedWind P q.1).sum : ℝ) ≤
            (Ps.map fun P ↦ if polySignedWind P q.1 ≠ 0 then (1 : ℝ) else 0).sum := by
        intro Ps hPs
        induction Ps with
        | nil => simp
        | cons P t ih =>
          simp only [List.map_cons, List.sum_cons, Int.cast_add]
          obtain ⟨hsimpP, hqP⟩ := hPs P List.mem_cons_self
          have hle1 : (polySignedWind P q.1 : ℝ) ≤
              if polySignedWind P q.1 ≠ 0 then (1 : ℝ) else 0 := by
            by_cases h0 : polySignedWind P q.1 = 0
            · simp [h0]
            · simp only [h0, ne_eq, not_false_eq_true, ↓reduceIte]
              have hb := abs_polySignedWind_le_one_of_isSimple hsimpP hqP
              exact_mod_cast (abs_le.mp hb).2
          linarith [ih fun P' hP' ↦ hPs P' (List.mem_cons_of_mem P hP')]
      exact haux (unwindCycle C) fun P hP ↦ ⟨(hunwind_spec C).1 P hP, fun hqP ↦
        hq_not_tr ((hunwind_spec C).2.1 P hP |>.polyTrace_subset hqP)⟩
    have hitems_cost : (items.map fun it ↦ it.2 * ((segsOfPoly L it.1).card : ℝ)).sum ≤
        3 * ∑ e : ↥(segChordEdgeSet L), x e := by
      rw [sum_flatten_map_real, ← hdecomp_len]
      have h3 : 3 * (decomp.map fun p ↦ p.2 * (p.1.edges.length : ℝ)).sum =
          (decomp.map fun p ↦ 3 * (p.2 * (p.1.edges.length : ℝ))).sum :=
        (List.sum_map_mul_left _ _ _).symm
      rw [h3]
      refine list_sum_map_le decomp
        (fun p ↦ (((unwindCycle p.1).map fun P ↦ (P, p.2)).map fun it ↦
          it.2 * ((segsOfPoly L it.1).card : ℝ)).sum)
        (fun p ↦ 3 * (p.2 * (p.1.edges.length : ℝ))) fun p hCw ↦ ?_
      rcases p with ⟨C, w⟩
      have hw_pos : 0 < w := hdecomp_pos (C, w) hCw
      rw [List.map_map]
      have hmul : ((unwindCycle C).map fun P ↦ w * ((segsOfPoly L P).card : ℝ)).sum =
          w * ((unwindCycle C).map fun P ↦ ((segsOfPoly L P).card : ℝ)).sum :=
        List.sum_map_mul_left _ _ _
      change ((unwindCycle C).map fun P ↦ w * ((segsOfPoly L P).card : ℝ)).sum ≤ _
      rw [hmul]
      have hcard_sum : ((unwindCycle C).map fun P ↦ ((segsOfPoly L P).card : ℝ)).sum ≤
          (((unwindCycle C).map List.length).sum : ℝ) := by
        have haux : ∀ Ps : List (List ℂ),
            (Ps.map fun P ↦ ((segsOfPoly L P).card : ℝ)).sum ≤
              ((Ps.map List.length).sum : ℝ) := by
          intro Ps
          induction Ps with
          | nil => simp
          | cons P t ih =>
            simp only [List.map_cons, List.sum_cons, Nat.cast_add]
            have : ((segsOfPoly L P).card : ℝ) ≤ (P.length : ℝ) := by
              exact_mod_cast card_segsOfPoly_le L P
            linarith
        exact haux (unwindCycle C)
      have hunw_len : (((unwindCycle C).map List.length).sum : ℝ) ≤ 3 * (C.edges.length : ℝ) := by
        have hnat : ((unwindCycle C).map List.length).sum ≤ 3 * C.edges.length :=
          (hunwind_spec C).2.2.2.trans (by split_ifs <;> omega)
        exact_mod_cast hnat
      nlinarith
    obtain ⟨hch_sub, hch_cov, hch_cost⟩ := derandomizedRound_spec items (fun it ↦ it.2)
      (fun it ↦ ((segsOfPoly L it.1).card : ℝ)) covers
      (fun it hit ↦ (hitem_props it hit).1.le) (fun _ _ ↦ Nat.cast_nonneg _) hitems_cov
    rw [halg_eq]
    have hfold_L : chosen.foldr (fun it acc ↦ segsOfPoly L it.1 ∪ acc) ∅ ⊆ L :=
      foldr_union_subset chosen fun it _ ↦ segsOfPoly_subset L it.1
    refine ⟨hfold_L.trans hL_sub_𝒪, ?_, ?_, enclosingSegmentsSteps_le X 𝒪⟩
    · rw [enclosesAll_iff]
      intro x hx
      obtain ⟨it, hit_ch, hcov_it⟩ := hch_cov ⟨x, hx⟩
      have hcov_edges := (hitem_props it (hch_sub it hit_ch)).2.2
      have htr_sub : polyTrace it.1 ⊆
          unionObjects ClosedSegment.toSet (chosen.foldr (fun it acc ↦ segsOfPoly L it.1 ∪ acc) ∅)
            :=
        (polyTrace_subset_segsOfPoly L it.1 hcov_edges).trans
          (unionObjects_mono
            (subset_foldr_union_of_mem (f := fun it : List ℂ × ℝ ↦ segsOfPoly L it.1)
              (L := chosen) hit_ch))
      have hx_not_U : x ∉ unionObjects ClosedSegment.toSet
          (chosen.foldr (fun it acc ↦ segsOfPoly L it.1 ∪ acc) ∅) := fun hmem ↦ by
        obtain ⟨s, hs, hxs⟩ := mem_unionObjects_iff.mp hmem
        exact hL_avoid s (hfold_L hs) x hx hxs
      exact (isEnclosed_of_polySignedWind_ne_zero it.1 (fun h ↦ hx_not_U (htr_sub h))
        hcov_it).mono htr_sub hx_not_U
    · have hcard_fold : ((chosen.foldr (fun it acc ↦ segsOfPoly L it.1 ∪ acc) ∅).card : ℝ) ≤
          (chosen.map fun it ↦ ((segsOfPoly L it.1).card : ℝ)).sum := by
        have hnat := card_foldr_union_le (fun it : List ℂ × ℝ ↦ segsOfPoly L it.1) chosen
        have hcast : (((chosen.map fun it ↦ (segsOfPoly L it.1).card).sum : ℕ) : ℝ) =
            (chosen.map fun it ↦ ((segsOfPoly L it.1).card : ℝ)).sum := by
          clear hnat; induction chosen with
          | nil => simp
          | cons a t ih => simp [ih]
        rw [← hcast]; exact_mod_cast hnat
      have hopt1 : (1 : ℝ) ≤ (enclosingOpt X ClosedSegment.toSet 𝒪 : ℝ) := by
        exact_mod_cast one_le_enclosingOpt_of_nonempty hXne hfeas
      have hSstar_le_n : Sstar.card ≤ X.card + 𝒪.card :=
        (Finset.card_le_card hSstar_sub).trans (Nat.le_add_left _ _)
      have hα_mono : (Nat.inverseAckermann Sstar.card : ℝ) ≤
          (Nat.inverseAckermann (X.card + 𝒪.card) : ℝ) := by
        exact_mod_cast Nat.inverseAckermann_mono hSstar_le_n
      have hα1 : (1 : ℝ) ≤ (Nat.inverseAckermann (X.card + 𝒪.card) : ℝ) := by
        exact_mod_cast Nat.one_le_inverseAckermann (X.card + 𝒪.card)
      have hEopt_real : (Eopt.card : ℝ) ≤ (segOuterFaceConst : ℝ) *
          (Nat.inverseAckermann (X.card + 𝒪.card) : ℝ) *
          (enclosingOpt X ClosedSegment.toSet 𝒪 : ℝ) := by
        have h1 : (Eopt.card : ℝ) ≤ (segOuterFaceConst : ℝ) * (Sstar.card : ℝ) *
            (Nat.inverseAckermann Sstar.card : ℝ) := by exact_mod_cast hEopt_alpha
        rw [hSstar_card] at h1 hα_mono
        have hnn : 0 ≤ (segOuterFaceConst : ℝ) * (enclosingOpt X ClosedSegment.toSet 𝒪 : ℝ) := by
          positivity
        nlinarith
      have hlog_bound : Real.log (2 * (Fintype.card ↥X : ℝ) + 2) ≤
          2 * Real.log ((X.card + 𝒪.card : ℝ) + 2) := by
        rw [Fintype.card_coe]
        have h1x : (0 : ℝ) ≤ X.card := Nat.cast_nonneg _
        have h2o : (0 : ℝ) ≤ 𝒪.card := Nat.cast_nonneg _
        have hsq : 2 * (X.card : ℝ) + 2 ≤ ((X.card + 𝒪.card : ℝ) + 2) ^ 2 := by nlinarith
        have h1 := Real.log_le_log (by linarith) hsq
        rw [Real.log_pow] at h1
        rw [Nat.cast_ofNat] at h1
        exact h1
      have hlog_pos : 0 ≤ Real.log ((X.card + 𝒪.card : ℝ) + 2) := by
        have h1x : (0 : ℝ) ≤ X.card := Nat.cast_nonneg _
        have h2o : (0 : ℝ) ≤ 𝒪.card := Nat.cast_nonneg _
        exact Real.log_nonneg (by linarith)
      have hx_le : ∑ e : ↥(segChordEdgeSet L), x e ≤
          (4 * (segOuterFaceConst : ℝ) + 4) *
            (Nat.inverseAckermann (X.card + 𝒪.card) : ℝ) *
            (enclosingOpt X ClosedSegment.toSet 𝒪 : ℝ) := by
        rw [hxStar_sum] at hx_cost
        nlinarith
      have hitems_le : (items.map fun it ↦ it.2 * ((segsOfPoly L it.1).card : ℝ)).sum ≤
          (12 * (segOuterFaceConst : ℝ) + 12) *
            (Nat.inverseAckermann (X.card + 𝒪.card) : ℝ) *
            (enclosingOpt X ClosedSegment.toSet 𝒪 : ℝ) := by linarith
      have hitems_nn : 0 ≤ (items.map fun it ↦ it.2 * ((segsOfPoly L it.1).card : ℝ)).sum := by
        apply List.sum_nonneg
        intro y hy
        obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hy
        exact mul_nonneg (hitem_props it hit).1.le (Nat.cast_nonneg _)
      have hconst_cast : (segApproxConst : ℝ) = 48 * (segOuterFaceConst : ℝ) + 48 := by
        unfold segApproxConst; push_cast; ring
      rw [hconst_cast]
      have hstep1 := hcard_fold.trans hch_cost
      have hstep2 : 2 * Real.log (2 * (Fintype.card ↥X : ℝ) + 2) *
          (items.map fun it ↦ it.2 * ((segsOfPoly L it.1).card : ℝ)).sum ≤
          4 * Real.log ((X.card + 𝒪.card : ℝ) + 2) *
          ((12 * (segOuterFaceConst : ℝ) + 12) *
            (Nat.inverseAckermann (X.card + 𝒪.card) : ℝ) *
            (enclosingOpt X ClosedSegment.toSet 𝒪 : ℝ)) := by
        have hA : 2 * Real.log (2 * (Fintype.card ↥X : ℝ) + 2) ≤
            4 * Real.log ((X.card + 𝒪.card : ℝ) + 2) := by linarith
        have hC : 0 ≤ 4 * Real.log ((X.card + 𝒪.card : ℝ) + 2) := by linarith
        exact mul_le_mul hA hitems_le hitems_nn hC
      exact (hstep1.trans hstep2).trans_eq (by ring)

end Algorithm

/-! ### Unconditional non-degenerate joint-hypothesis witness -/

section Witness

/-- Unconditional non-degenerate witness for `thm_enclosing_segments`: four line segments forming
the boundary of the square `[-1, 1] × [-1, 1]` strictly avoid and enclose the origin `0`, with
`1 ≤ enclosingOpt`. -/
theorem witness_enclosing_segments :
    ∃ (X : Finset ℂ) (𝒪 : Finset ClosedSegment),
      X.Nonempty ∧
      𝒪.card = 4 ∧
      EnclosesAll X ClosedSegment.toSet 𝒪 ∧
      1 ≤ enclosingOpt X ClosedSegment.toSet 𝒪 := by
  classical
  let v0 : ℂ := ⟨1, -1⟩
  let v1 : ℂ := ⟨1, 1⟩
  let v2 : ℂ := ⟨-1, 1⟩
  let v3 : ℂ := ⟨-1, -1⟩
  have h01 : v0 ≠ v1 := fun h ↦ by have := congrArg Complex.im h; simp [v0, v1] at this; linarith
  have h12 : v1 ≠ v2 := fun h ↦ by have := congrArg Complex.re h; simp [v1, v2] at this; linarith
  have h23 : v2 ≠ v3 := fun h ↦ by have := congrArg Complex.im h; simp [v2, v3] at this; linarith
  have h30 : v3 ≠ v0 := fun h ↦ by have := congrArg Complex.re h; simp [v3, v0] at this; linarith
  let s0 : ClosedSegment := ⟨v0, v1, h01⟩
  let s1 : ClosedSegment := ⟨v1, v2, h12⟩
  let s2 : ClosedSegment := ⟨v2, v3, h23⟩
  let s3 : ClosedSegment := ⟨v3, v0, h30⟩
  let 𝒪 : Finset ClosedSegment := {s0, s1, s2, s3}
  let X : Finset ℂ := {0}
  have hcard : 𝒪.card = 4 := by
    have hs01 : s0 ≠ s1 := fun h ↦ by
      have := congrArg (fun s ↦ s.p.im) h; simp [s0, s1, v0, v1] at this; linarith
    have hs02 : s0 ≠ s2 := fun h ↦ by
      have := congrArg (fun s ↦ s.p.re) h; simp [s0, s2, v0, v2] at this; linarith
    have hs03 : s0 ≠ s3 := fun h ↦ by
      have := congrArg (fun s ↦ s.p.re) h; simp [s0, s3, v0, v3] at this; linarith
    have hs12 : s1 ≠ s2 := fun h ↦ by
      have := congrArg (fun s ↦ s.p.re) h; simp [s1, s2, v1, v2] at this; linarith
    have hs13 : s1 ≠ s3 := fun h ↦ by
      have := congrArg (fun s ↦ s.p.im) h; simp [s1, s3, v1, v3] at this; linarith
    have hs23 : s2 ≠ s3 := fun h ↦ by
      have := congrArg (fun s ↦ s.p.im) h; simp [s2, s3, v2, v3] at this; linarith
    simp [𝒪, hs01, hs02, hs03, hs12, hs13, hs23]
  have h0_not : (0 : ℂ) ∉ unionObjects ClosedSegment.toSet 𝒪 := by
    intro hm
    obtain ⟨s, hs, h0s⟩ := mem_unionObjects_iff.mp hm
    simp only [𝒪, Finset.mem_insert, Finset.mem_singleton] at hs
    rw [ClosedSegment.toSet_eq, segment_eq_image] at h0s
    obtain ⟨t, ⟨ht0, ht1⟩, hEq⟩ := h0s
    rcases hs with rfl | rfl | rfl | rfl
    · have := congrArg Complex.re hEq; simp [s0, v0, v1] at this
    · have := congrArg Complex.im hEq; simp [s1, v1, v2] at this
    · have := congrArg Complex.re hEq; simp [s2, v2, v3] at this; linarith
    · have := congrArg Complex.im hEq; simp [s3, v3, v0] at this; linarith
  let vs : List ℂ := [v0, v1, v2, v3]
  have htr_sub : polyTrace vs ⊆ unionObjects ClosedSegment.toSet 𝒪 := by
    intro z hz
    rw [polyTrace_eq_biUnion_polyEdges] at hz
    obtain ⟨e, he, hze⟩ := Set.mem_iUnion₂.mp hz
    simp only [vs, polyEdges_cons, List.cons_append, List.nil_append, List.zip_cons_cons,
      List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact mem_unionObjects_iff.mpr ⟨s0, by simp [𝒪], by rw [ClosedSegment.toSet_eq]; exact hze⟩
    · exact mem_unionObjects_iff.mpr ⟨s1, by simp [𝒪], by rw [ClosedSegment.toSet_eq]; exact hze⟩
    · exact mem_unionObjects_iff.mpr ⟨s2, by simp [𝒪], by rw [ClosedSegment.toSet_eq]; exact hze⟩
    · exact mem_unionObjects_iff.mpr ⟨s3, by simp [𝒪], by rw [ClosedSegment.toSet_eq]; exact hze⟩
  have hwind : polySignedWind vs 0 = 1 := by
    rw [polySignedWind_eq_sum_map, polyEdges_cons]
    simp only [List.cons_append, List.nil_append, List.zip_cons_cons, List.zip_nil_right,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have hw01 : signedRayCross v0 v1 0 = 1 := by
      refine signedRayCross_of_rayCrosses_of_lt ?_ (by simp [v0, v1])
      refine (rayCrosses_iff_exists_Ioo_of_im_ne (by simp [v0]) (by simp [v1])).mpr
        ⟨1 / 2, by norm_num, ?_, ?_⟩
      · rw [AffineMap.lineMap_apply_module]; simp [v0, v1]; norm_num
      · rw [AffineMap.lineMap_apply_module]; simp [v0, v1]
    have hw12 : signedRayCross v1 v2 0 = 0 :=
      signedRayCross_of_not_rayCrosses (Cslib.Polygonal.not_rayCrosses_of_im_eq (by simp [v1,
        v2]) 0)
    have hw23 : signedRayCross v2 v3 0 = 0 :=
      signedRayCross_eq_zero_of_max_re_le (by simp [v2, v3])
    have hw30 : signedRayCross v3 v0 0 = 0 :=
      signedRayCross_of_not_rayCrosses (Cslib.Polygonal.not_rayCrosses_of_im_eq (by simp [v3,
        v0]) 0)
    rw [hw01, hw12, hw23, hw30]; norm_num
  have hencl : EnclosesAll X ClosedSegment.toSet 𝒪 := by
    rw [enclosesAll_iff]
    intro x hx; rw [Finset.mem_singleton.mp hx]
    exact (isEnclosed_of_polySignedWind_ne_zero vs (fun h ↦ h0_not (htr_sub h))
      (by rw [hwind]; decide)).mono htr_sub h0_not
  exact ⟨X, 𝒪, ⟨0, Finset.mem_singleton_self 0⟩, hcard, hencl,
    one_le_enclosingOpt_of_nonempty ⟨0, Finset.mem_singleton_self 0⟩ ⟨𝒪, Finset.Subset.rfl, hencl⟩⟩

end Witness

end Papers.arxiv_2402_17322
