module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Buchin, Maike Buchin, Joachim
   Gudmundsson, Aleksandr Popov, Sampson Wong, "Map-Matching Queries under Fréchet Distance on
   Low-Density Spanners", arXiv:2407.19304, https://arxiv.org/abs/2407.19304. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_19304.Defs
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Properties of Low-Density and Lanky Geometric Graphs

This module proves the structural graph properties used in Sections 2 and 3 of `arXiv:2407.19304`:

* `degree_le_of_isLanky` (`main.tex:293`): every `τ`-lanky geometric graph with distinct vertex
  positions has maximum degree at most `τ` (hence at most `τ * |V|` edges).
* `not_isLanky_of_isLowDensity` (`main.tex:294`): a concrete 9-vertex, 4-edge geometric graph
  refuting the literal remark at `main.tex:294` that *"any `λ`-low-density graph is also
  `λ`-lanky"* (it is `1`-low-density yet not `3`-lanky).
* `isLanky_eight_mul_of_isLowDensity`: repair proving that every `λ`-low-density geometric graph
  is `8λ`-lanky (via an explicit 8-disk radius-`r/2` cover of the circle of radius `r`).
* `isLanky_induce` (`main.tex:332`): every induced subgraph of a `τ`-lanky graph is `τ`-lanky.
* `exists_balanced_separator_of_isLanky` and `exists_balanced_partition_of_isLanky`
  (`main.tex:333-335`, Le–Than): elementary deterministic construction of a `2/3`-balanced
  separator (`SimpleGraph.IsBalancedSeparator`) of size `O(τ √n)` for any `τ`-lanky graph on `n`
  distinctly embedded vertices, together with its two-sided `(S, A, B)` partition.
-/

public section

namespace Papers.arxiv_2407_19304

/-! ### Helper coordinate norm inequalities in `ℝ²` -/

theorem dist_point2_sq (a b : Point2) :
    dist a b ^ 2 = (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two, Real.dist_eq,
    Real.dist_eq, sq_abs, sq_abs]

theorem dist_point2_le_abs_add (a b : Point2) :
    dist a b ≤ |a 0 - b 0| + |a 1 - b 1| := by
  have hsq : dist a b ^ 2 ≤ (|a 0 - b 0| + |a 1 - b 1|) ^ 2 := by
    rw [dist_point2_sq]
    nlinarith [sq_abs (a 0 - b 0), sq_abs (a 1 - b 1),
      abs_nonneg (a 0 - b 0), abs_nonneg (a 1 - b 1)]
  nlinarith [dist_nonneg (x := a) (y := b), abs_nonneg (a 0 - b 0), abs_nonneg (a 1 - b 1)]

/-! ### Degree bound and induced subgraph inheritance for `τ`-lanky graphs -/

/-- Every `τ`-lanky geometric graph has degree at most `τ` at every vertex (`main.tex:293`). -/
theorem degree_le_of_isLanky {V : Type*} [Fintype V] (P : GeometricGraph V)
    [DecidableRel P.graph.Adj] {tau : ℕ} (hlanky : P.IsLanky tau) (v : V) :
    P.graph.degree v ≤ tau := by
  classical
  rw [GeometricGraph.isLanky_iff] at hlanky
  let N : Finset V := Finset.univ.filter fun w ↦ P.graph.Adj v w
  have hdeg : P.graph.degree v = N.card := by
    rw [← P.graph.card_neighborFinset_eq_degree]
    congr 1; ext w; simp [N]
  rw [hdeg]
  by_cases hne : N.Nonempty
  · obtain ⟨w₀, hw₀_mem, hw₀_min⟩ :=
      Finset.exists_min_image N (fun w ↦ dist (P.pos v) (P.pos w)) hne
    have hadj₀ : P.graph.Adj v w₀ := (Finset.mem_filter.mp hw₀_mem).2
    have hpos_d : 0 < dist (P.pos v) (P.pos w₀) :=
      dist_pos.mpr fun heq ↦ P.graph.ne_of_adj hadj₀ (P.pos_injective heq)
    set r : ℝ := dist (P.pos v) (P.pos w₀) / 2
    have hr : 0 < r := half_pos hpos_d
    have hcard_le := (hlanky v r hr).2
    set Ecut := { e ∈ P.graph.edgeSet |
      r ≤ P.edgeLength e ∧ P.IsCutBy (Metric.closedBall (P.pos v) r) e }
    have hfin : Ecut.Finite := (hlanky v r hr).1
    let f : V → Sym2 V := fun w ↦ s(v, w)
    have hf_inj : Set.InjOn f (N : Set V) := by
      intro w₁ _ w₂ _ heq
      have hmem := Sym2.eq_iff.mp heq
      rcases hmem with ⟨_, h⟩ | ⟨hv1, hv2⟩
      · exact h
      · exact hv2.trans hv1
    have hf_sub : (N.image f : Set (Sym2 V)) ⊆ Ecut := by
      intro e he
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he)
      have hadj : P.graph.Adj v w := (Finset.mem_filter.mp hw).2
      have hge : dist (P.pos v) (P.pos w₀) ≤ dist (P.pos v) (P.pos w) := hw₀_min w hw
      refine ⟨hadj, ?_, ?_⟩
      · rw [GeometricGraph.edgeLength_mk]; dsimp only [r]; linarith
      · rw [GeometricGraph.isCutBy_mk_iff]
        left
        refine ⟨by simp [hr.le], ?_⟩
        simp only [Metric.mem_closedBall, not_le]
        rw [dist_comm]
        dsimp only [r]; linarith
    have h1 : N.card = (N.image f : Set (Sym2 V)).ncard := by
      rw [Set.ncard_coe_finset, Finset.card_image_of_injOn hf_inj]
    rw [h1]
    exact le_trans (Set.ncard_le_ncard hf_sub hfin) hcard_le
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

/-- Edge count bound for `τ`-lanky graphs: `2 * |E| ≤ τ * |V|`. -/
theorem two_mul_edgeSet_ncard_le_of_isLanky {V : Type*} [Fintype V] (P : GeometricGraph V)
    {tau : ℕ} (hlanky : P.IsLanky tau) :
    2 * P.graph.edgeSet.ncard ≤ tau * Fintype.card V := by
  classical
  have hhand : ∑ v : V, P.graph.degree v = 2 * P.graph.edgeSet.ncard := by
    rw [P.graph.sum_degrees_eq_twice_card_edges, Set.ncard_eq_toFinset_card']
    congr 2
  rw [← hhand]
  calc ∑ v : V, P.graph.degree v
      ≤ ∑ _v : V, tau := Finset.sum_le_sum fun v _ ↦ degree_le_of_isLanky P hlanky v
    _ = Fintype.card V * tau := by simp
    _ = tau * Fintype.card V := Nat.mul_comm _ _

/-- Every induced subgraph of a `τ`-lanky geometric graph is `τ`-lanky (`main.tex:332`). -/
theorem isLanky_induce {V : Type*} (P : GeometricGraph V) {tau : ℕ}
    (hlanky : P.IsLanky tau) (S : Set V) :
    (P.induce S).IsLanky tau := by
  rw [GeometricGraph.isLanky_iff] at hlanky ⊢
  intro v r hr
  set Esub := { e ∈ (P.induce S).graph.edgeSet |
    r ≤ (P.induce S).edgeLength e ∧
      (P.induce S).IsCutBy (Metric.closedBall ((P.induce S).pos v) r) e }
  set Eamb := { e ∈ P.graph.edgeSet |
    r ≤ P.edgeLength e ∧ P.IsCutBy (Metric.closedBall (P.pos v.1) r) e }
  have hamb := hlanky v.1 r hr
  let φ : Sym2 S → Sym2 V := Sym2.map Subtype.val
  have hφ_inj : Function.Injective φ := Sym2.map.injective Subtype.val_injective
  have hsub : φ '' Esub ⊆ Eamb := by
    rintro _ ⟨e, he, rfl⟩
    induction e using Sym2.ind with
    | _ a b =>
      rcases he with ⟨hadj, hlen, hcut⟩
      refine ⟨hadj, ?_, ?_⟩
      · simpa [φ, GeometricGraph.edgeLength_mk] using hlen
      · rw [GeometricGraph.isCutBy_mk_iff] at hcut
        change P.IsCutBy (Metric.closedBall (P.pos v.1) r) s(a.1, b.1)
        rw [GeometricGraph.isCutBy_mk_iff]
        exact hcut
  have hfin_img : (φ '' Esub).Finite := hamb.1.subset hsub
  have hfin : Esub.Finite := hfin_img.of_finite_image (hφ_inj.injOn)
  refine ⟨hfin, ?_⟩
  have hncard : Esub.ncard = (φ '' Esub).ncard := (Set.ncard_image_of_injective Esub hφ_inj).symm
  rw [hncard]
  exact le_trans (Set.ncard_le_ncard hsub hamb.1) hamb.2

/-! ### Disproof of `main.tex:294` and sharp `8λ`-lanky repair -/

private noncomputable def counterPos : Fin 9 → Point2
  | ⟨0, _⟩ => mkPt2 0 0
  | ⟨1, _⟩ => mkPt2 (9 / 10) 0
  | ⟨2, _⟩ => mkPt2 (19 / 10) 0
  | ⟨3, _⟩ => mkPt2 0 (9 / 10)
  | ⟨4, _⟩ => mkPt2 0 (19 / 10)
  | ⟨5, _⟩ => mkPt2 (-(9 / 10)) 0
  | ⟨6, _⟩ => mkPt2 (-(19 / 10)) 0
  | ⟨7, _⟩ => mkPt2 0 (-(9 / 10))
  | ⟨8, _⟩ => mkPt2 0 (-(19 / 10))

private theorem counterPos_injective : Function.Injective counterPos := by
  intro a b h
  have h0 : counterPos a 0 = counterPos b 0 := congrArg (fun p : Point2 ↦ p 0) h
  have h1 : counterPos a 1 = counterPos b 1 := congrArg (fun p : Point2 ↦ p 1) h
  fin_cases a <;> fin_cases b <;>
    simp only [counterPos, mkPt2_apply_zero, mkPt2_apply_one] at h0 h1 <;>
    first | rfl | linarith

private def counterAdj : Fin 9 → Fin 9 → Prop
  | a, b =>
    (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) ∨
    (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 3) ∨
    (a = 5 ∧ b = 6) ∨ (a = 6 ∧ b = 5) ∨
    (a = 7 ∧ b = 8) ∨ (a = 8 ∧ b = 7)

private noncomputable def counterGraph : GeometricGraph (Fin 9) where
  graph :=
    { Adj := counterAdj
      symm := ⟨by intro a b h; fin_cases a <;> fin_cases b <;> simp_all [counterAdj]⟩
      loopless := ⟨by intro a h; fin_cases a <;> simp [counterAdj] at h⟩ }
  pos := counterPos
  pos_injective := counterPos_injective

private theorem counterEdge_length {a b : Fin 9} (hab : counterGraph.graph.Adj a b) :
    dist (counterPos a) (counterPos b) = 1 := by
  have hsq : dist (counterPos a) (counterPos b) ^ 2 = 1 := by
    rw [dist_point2_sq]
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [counterPos] <;> norm_num
  nlinarith [dist_nonneg (x := counterPos a) (y := counterPos b)]

private theorem counterEdge_coord {a b : Fin 9} (hab : counterGraph.graph.Adj a b) {x : Point2}
    (hx : x ∈ segment ℝ (counterPos a) (counterPos b)) :
    (s(a, b) = s(1, 2) ∧ 9 / 10 ≤ x 0 ∧ x 1 = 0) ∨
    (s(a, b) = s(3, 4) ∧ x 0 = 0 ∧ 9 / 10 ≤ x 1) ∨
    (s(a, b) = s(5, 6) ∧ x 0 ≤ -(9 / 10) ∧ x 1 = 0) ∨
    (s(a, b) = s(7, 8) ∧ x 0 = 0 ∧ x 1 ≤ -(9 / 10)) := by
  rw [segment_eq_image_lineMap] at hx
  rcases hx with ⟨s, ⟨hs0, hs1⟩, rfl⟩
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · left; exact ⟨rfl, by simp [AffineMap.lineMap_apply_module, counterPos]; linarith,
      by simp [AffineMap.lineMap_apply_module, counterPos]⟩
  · left; exact ⟨by simp,
      by simp [AffineMap.lineMap_apply_module, counterPos]; linarith,
      by simp [AffineMap.lineMap_apply_module, counterPos]⟩
  · right; left; exact ⟨rfl, by simp [AffineMap.lineMap_apply_module, counterPos],
      by simp [AffineMap.lineMap_apply_module, counterPos]; linarith⟩
  · right; left; exact ⟨by simp,
      by simp [AffineMap.lineMap_apply_module, counterPos],
      by simp [AffineMap.lineMap_apply_module, counterPos]; linarith⟩
  · right; right; left; exact ⟨rfl,
      by simp [AffineMap.lineMap_apply_module, counterPos]; linarith,
      by simp [AffineMap.lineMap_apply_module, counterPos]⟩
  · right; right; left; exact ⟨by simp,
      by simp [AffineMap.lineMap_apply_module, counterPos]; linarith,
      by simp [AffineMap.lineMap_apply_module, counterPos]⟩
  · right; right; right; exact ⟨rfl,
      by simp [AffineMap.lineMap_apply_module, counterPos],
      by simp [AffineMap.lineMap_apply_module, counterPos]; linarith⟩
  · right; right; right; exact ⟨by simp,
      by simp [AffineMap.lineMap_apply_module, counterPos],
      by simp [AffineMap.lineMap_apply_module, counterPos]; linarith⟩

private theorem counterEdge_sep {a b c d : Fin 9}
    (hab : counterGraph.graph.Adj a b) (hcd : counterGraph.graph.Adj c d)
    (hne : s(a, b) ≠ s(c, d)) {x y : Point2}
    (hx : x ∈ segment ℝ (counterPos a) (counterPos b))
    (hy : y ∈ segment ℝ (counterPos c) (counterPos d)) :
    1 < dist x y := by
  have hsq : 1 < dist x y ^ 2 := by
    rw [dist_point2_sq]
    rcases counterEdge_coord hab hx with ⟨h1, hx0, hx1⟩ | ⟨h1, hx0, hx1⟩ |
      ⟨h1, hx0, hx1⟩ | ⟨h1, hx0, hx1⟩ <;>
    rcases counterEdge_coord hcd hy with ⟨h2, hy0, hy1⟩ | ⟨h2, hy0, hy1⟩ |
      ⟨h2, hy0, hy1⟩ | ⟨h2, hy0, hy1⟩ <;>
    first
    | exact absurd (h1.trans h2.symm) hne
    | nlinarith
  nlinarith [dist_nonneg (x := x) (y := y)]

/-- **Disproof of `main.tex:294`**: There exists a finite geometric graph with distinct vertex
positions that is `1`-low-density yet is NOT `τ`-lanky for any `τ ≤ 3` (in particular, not
`1`-lanky). -/
theorem not_isLanky_of_isLowDensity :
    ∃ (P : GeometricGraph (Fin 9)),
      P.IsLowDensity 1 ∧ ∀ tau ≤ 3, ¬ P.IsLanky tau := by
  refine ⟨counterGraph, ?_, ?_⟩
  · rw [GeometricGraph.isLowDensity_iff]
    intro c r hr
    set Ehit := { e ∈ counterGraph.graph.edgeSet |
      2 * r ≤ counterGraph.edgeLength e ∧
        (counterGraph.edgeSegment e ∩ Metric.closedBall c r).Nonempty }
    refine ⟨Set.toFinite Ehit, ?_⟩
    by_cases hle : 2 * r ≤ 1
    · refine Set.ncard_le_one_iff (Set.toFinite Ehit) |>.mpr ?_
      intro e₁ e₂ h₁ h₂
      by_contra hne
      induction e₁ using Sym2.ind with
      | _ a b =>
        induction e₂ using Sym2.ind with
        | _ c' d' =>
          rcases h₁ with ⟨hab, -, x, hxseg, hxball⟩
          rcases h₂ with ⟨hcd, -, y, hyseg, hyball⟩
          rw [GeometricGraph.edgeSegment_mk] at hxseg hyseg
          have hgt := counterEdge_sep hab hcd hne hxseg hyseg
          have htri : dist x y ≤ 2 * r := by
            have h1 := Metric.mem_closedBall.mp hxball
            have h2 := Metric.mem_closedBall.mp hyball
            have h3 := dist_triangle x c y
            rw [dist_comm c y] at h3
            linarith
          linarith
    · have hemp : Ehit = ∅ := by
        ext e
        simp only [Set.mem_empty_iff_false, iff_false]
        intro he
        induction e using Sym2.ind with
        | _ a b =>
          rcases he with ⟨hab, hlen, -⟩
          rw [GeometricGraph.edgeLength_mk] at hlen
          have h1 : dist (counterPos a) (counterPos b) = 1 := counterEdge_length hab
          change 2 * r ≤ dist (counterPos a) (counterPos b) at hlen
          linarith
      rw [hemp, Set.ncard_empty]
      exact Nat.zero_le _
  · intro tau htau hlanky
    rw [GeometricGraph.isLanky_iff] at hlanky
    have hbound := (hlanky 0 1 zero_lt_one).2
    set Ecut := { e ∈ counterGraph.graph.edgeSet |
      1 ≤ counterGraph.edgeLength e ∧
        counterGraph.IsCutBy (Metric.closedBall (counterGraph.pos 0) 1) e }
    have hmem : ∀ e ∈ ({s(1, 2), s(3, 4), s(5, 6), s(7, 8)} : Finset (Sym2 (Fin 9))),
        e ∈ Ecut := by
      intro e he
      have h0 : counterGraph.pos 0 = mkPt2 0 0 := rfl
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl
      · refine ⟨by simp [counterGraph, counterAdj], ?_, ?_⟩
        · rw [GeometricGraph.edgeLength_mk]
          exact (counterEdge_length (a := 1) (b := 2) (by simp [counterGraph, counterAdj])).ge
        · rw [GeometricGraph.isCutBy_mk_iff]
          left
          refine ⟨?_, ?_⟩
          · rw [Metric.mem_closedBall, h0]
            have hsq : dist (counterGraph.pos 1) (mkPt2 0 0) ^ 2 = (9 / 10 : ℝ) ^ 2 := by
              rw [dist_point2_sq]; simp [counterGraph, counterPos]
            nlinarith [dist_nonneg (x := counterGraph.pos 1) (y := mkPt2 0 0)]
          · rw [Metric.mem_closedBall, h0, not_le]
            have hsq : dist (counterGraph.pos 2) (mkPt2 0 0) ^ 2 = (19 / 10 : ℝ) ^ 2 := by
              rw [dist_point2_sq]; simp [counterGraph, counterPos]
            nlinarith [dist_nonneg (x := counterGraph.pos 2) (y := mkPt2 0 0)]
      · refine ⟨by simp [counterGraph, counterAdj], ?_, ?_⟩
        · rw [GeometricGraph.edgeLength_mk]
          exact (counterEdge_length (a := 3) (b := 4) (by simp [counterGraph, counterAdj])).ge
        · rw [GeometricGraph.isCutBy_mk_iff]
          left
          refine ⟨?_, ?_⟩
          · rw [Metric.mem_closedBall, h0]
            have hsq : dist (counterGraph.pos 3) (mkPt2 0 0) ^ 2 = (9 / 10 : ℝ) ^ 2 := by
              rw [dist_point2_sq]; simp [counterGraph, counterPos]
            nlinarith [dist_nonneg (x := counterGraph.pos 3) (y := mkPt2 0 0)]
          · rw [Metric.mem_closedBall, h0, not_le]
            have hsq : dist (counterGraph.pos 4) (mkPt2 0 0) ^ 2 = (19 / 10 : ℝ) ^ 2 := by
              rw [dist_point2_sq]; simp [counterGraph, counterPos]
            nlinarith [dist_nonneg (x := counterGraph.pos 4) (y := mkPt2 0 0)]
      · refine ⟨by simp [counterGraph, counterAdj], ?_, ?_⟩
        · rw [GeometricGraph.edgeLength_mk]
          exact (counterEdge_length (a := 5) (b := 6) (by simp [counterGraph, counterAdj])).ge
        · rw [GeometricGraph.isCutBy_mk_iff]
          left
          refine ⟨?_, ?_⟩
          · rw [Metric.mem_closedBall, h0]
            have hsq : dist (counterGraph.pos 5) (mkPt2 0 0) ^ 2 = (9 / 10 : ℝ) ^ 2 := by
              rw [dist_point2_sq]; simp [counterGraph, counterPos]
            nlinarith [dist_nonneg (x := counterGraph.pos 5) (y := mkPt2 0 0)]
          · rw [Metric.mem_closedBall, h0, not_le]
            have hsq : dist (counterGraph.pos 6) (mkPt2 0 0) ^ 2 = (19 / 10 : ℝ) ^ 2 := by
              rw [dist_point2_sq]; simp [counterGraph, counterPos]
            nlinarith [dist_nonneg (x := counterGraph.pos 6) (y := mkPt2 0 0)]
      · refine ⟨by simp [counterGraph, counterAdj], ?_, ?_⟩
        · rw [GeometricGraph.edgeLength_mk]
          exact (counterEdge_length (a := 7) (b := 8) (by simp [counterGraph, counterAdj])).ge
        · rw [GeometricGraph.isCutBy_mk_iff]
          left
          refine ⟨?_, ?_⟩
          · rw [Metric.mem_closedBall, h0]
            have hsq : dist (counterGraph.pos 7) (mkPt2 0 0) ^ 2 = (9 / 10 : ℝ) ^ 2 := by
              rw [dist_point2_sq]; simp [counterGraph, counterPos]
            nlinarith [dist_nonneg (x := counterGraph.pos 7) (y := mkPt2 0 0)]
          · rw [Metric.mem_closedBall, h0, not_le]
            have hsq : dist (counterGraph.pos 8) (mkPt2 0 0) ^ 2 = (19 / 10 : ℝ) ^ 2 := by
              rw [dist_point2_sq]; simp [counterGraph, counterPos]
            nlinarith [dist_nonneg (x := counterGraph.pos 8) (y := mkPt2 0 0)]
    have hcard4 : ({s(1, 2), s(3, 4), s(5, 6), s(7, 8)} : Finset (Sym2 (Fin 9))).card = 4 := by
      decide
    have hle4 : 4 ≤ Ecut.ncard := by
      rw [← hcard4, ← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard (fun e he ↦ hmem e he) (Set.toFinite Ecut)
    omega

private noncomputable def circleCoverDir : Fin 8 → Point2
  | ⟨0, _⟩ => mkPt2 1 0
  | ⟨1, _⟩ => mkPt2 (-1) 0
  | ⟨2, _⟩ => mkPt2 0 1
  | ⟨3, _⟩ => mkPt2 0 (-1)
  | ⟨4, _⟩ => mkPt2 (7 / 10) (7 / 10)
  | ⟨5, _⟩ => mkPt2 (-(7 / 10)) (7 / 10)
  | ⟨6, _⟩ => mkPt2 (7 / 10) (-(7 / 10))
  | ⟨7, _⟩ => mkPt2 (-(7 / 10)) (-(7 / 10))

private theorem exists_circleCoverDir_dist_le {u v : ℝ} (huv : u ^ 2 + v ^ 2 = 1) :
    ∃ k : Fin 8, dist (mkPt2 u v) (circleCoverDir k) ≤ 1 / 2 := by
  have hquad : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ^ 2 + b ^ 2 = 1 →
      (a - 1) ^ 2 + b ^ 2 ≤ 1 / 4 ∨ a ^ 2 + (b - 1) ^ 2 ≤ 1 / 4 ∨
      (a - 7 / 10) ^ 2 + (b - 7 / 10) ^ 2 ≤ 1 / 4 := by
    intro a b ha hb hab
    by_cases ha7 : 7 / 8 ≤ a
    · left; nlinarith
    · by_cases hb7 : 7 / 8 ≤ b
      · right; left; nlinarith
      · right; right
        have ha_lt : a < 7 / 8 := not_le.mp ha7
        have hb_lt : b < 7 / 8 := not_le.mp hb7
        have ha2 : a ^ 2 ≤ 49 / 64 := by nlinarith
        have hb2 : b ^ 2 ≤ 49 / 64 := by nlinarith
        have ha2_lo : 15 / 64 ≤ a ^ 2 := by linarith
        have hprod2 : 1 / 9 ≤ (a * b) ^ 2 := by
          have : (a * b) ^ 2 = a ^ 2 * (1 - a ^ 2) := by
            have : b ^ 2 = 1 - a ^ 2 := by linarith
            nlinarith
          nlinarith
        have hprod : 1 / 3 ≤ a * b := by nlinarith [mul_nonneg ha hb]
        have hsum2 : (31 / 25 : ℝ) ^ 2 ≤ (a + b) ^ 2 := by nlinarith
        have hsum : 31 / 25 ≤ a + b := by nlinarith
        nlinarith
  have hnorm : ∀ p q : Point2, dist p q ^ 2 ≤ 1 / 4 → dist p q ≤ 1 / 2 := fun p q h ↦ by
    nlinarith [dist_nonneg (x := p) (y := q)]
  rcases le_total 0 u with hu | hu <;> rcases le_total 0 v with hv | hv
  · rcases hquad u v hu hv huv with h | h | h
    · exact ⟨0, hnorm _ _ (by rw [dist_point2_sq]; simpa [circleCoverDir] using h)⟩
    · exact ⟨2, hnorm _ _ (by rw [dist_point2_sq]; simpa [circleCoverDir] using h)⟩
    · exact ⟨4, hnorm _ _ (by rw [dist_point2_sq]; simpa [circleCoverDir] using h)⟩
  · rcases hquad u (-v) hu (by linarith) (by nlinarith) with h | h | h
    · exact ⟨0, hnorm _ _ (by rw [dist_point2_sq]; simp [circleCoverDir]; nlinarith)⟩
    · exact ⟨3, hnorm _ _ (by rw [dist_point2_sq]; simp [circleCoverDir]; nlinarith)⟩
    · exact ⟨6, hnorm _ _ (by rw [dist_point2_sq]; simp [circleCoverDir]; nlinarith)⟩
  · rcases hquad (-u) v (by linarith) hv (by nlinarith) with h | h | h
    · exact ⟨1, hnorm _ _ (by rw [dist_point2_sq]; simp [circleCoverDir]; nlinarith)⟩
    · exact ⟨2, hnorm _ _ (by rw [dist_point2_sq]; simp [circleCoverDir]; nlinarith)⟩
    · exact ⟨5, hnorm _ _ (by rw [dist_point2_sq]; simp [circleCoverDir]; nlinarith)⟩
  · rcases hquad (-u) (-v) (by linarith) (by linarith) (by nlinarith) with h | h | h
    · exact ⟨1, hnorm _ _ (by rw [dist_point2_sq]; simp [circleCoverDir]; nlinarith)⟩
    · exact ⟨3, hnorm _ _ (by rw [dist_point2_sq]; simp [circleCoverDir]; nlinarith)⟩
    · exact ⟨7, hnorm _ _ (by rw [dist_point2_sq]; simp [circleCoverDir]; nlinarith)⟩

/-- **Repair of `main.tex:294`**: Every `λ`-low-density geometric graph is `8λ`-lanky. -/
theorem isLanky_eight_mul_of_isLowDensity {V : Type*} (P : GeometricGraph V) {lam : ℕ}
    (hld : P.IsLowDensity lam) :
    P.IsLanky (8 * lam) := by
  rw [GeometricGraph.isLowDensity_iff] at hld
  rw [GeometricGraph.isLanky_iff]
  intro v r hr
  let center : Fin 8 → Point2 := fun k ↦ P.pos v + r • circleCoverDir k
  let B : Fin 8 → Set (Sym2 V) := fun k ↦
    { e ∈ P.graph.edgeSet |
      2 * (r / 2) ≤ P.edgeLength e ∧
        (P.edgeSegment e ∩ Metric.closedBall (center k) (r / 2)).Nonempty }
  have hB : ∀ k : Fin 8, (B k).Finite ∧ (B k).ncard ≤ lam :=
    fun k ↦ hld (center k) (r / 2) (half_pos hr)
  set Ecut := { e ∈ P.graph.edgeSet |
    r ≤ P.edgeLength e ∧ P.IsCutBy (Metric.closedBall (P.pos v) r) e }
  have hsub : Ecut ⊆ ⋃ k : Fin 8, B k := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      rcases he with ⟨hab, hlen, hcut⟩
      rw [GeometricGraph.isCutBy_mk_iff] at hcut
      have hex_bd : ∃ x ∈ P.edgeSegment s(a, b), dist x (P.pos v) = r := by
        have hstep : ∀ p q : Point2, dist p (P.pos v) ≤ r → r < dist q (P.pos v) →
            ∃ x ∈ segment ℝ p q, dist x (P.pos v) = r := by
          intro p q hp hq
          let g : ℝ → ℝ := fun t ↦ dist (AffineMap.lineMap p q t) (P.pos v)
          have hg_cont : Continuous g := by
            have hlin : Continuous (fun t : ℝ ↦ AffineMap.lineMap p q t) := by
              have : (fun t : ℝ ↦ AffineMap.lineMap p q t) =
                  fun t ↦ (1 - t) • p + t • q := by
                ext t; rw [AffineMap.lineMap_apply_module]
              rw [this]; fun_prop
            exact hlin.dist continuous_const
          have hmem : r ∈ Set.Icc (g 0) (g 1) := by
            simpa [g] using And.intro hp hq.le
          obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc zero_le_one hg_cont.continuousOn hmem
          exact ⟨AffineMap.lineMap p q t, by rw [segment_eq_image_lineMap]; exact ⟨t, ht, rfl⟩, hgt⟩
        rw [GeometricGraph.edgeSegment_mk]
        rcases hcut with ⟨ha, hb⟩ | ⟨hb, ha⟩
        · exact hstep (P.pos a) (P.pos b) (Metric.mem_closedBall.mp ha)
            (lt_of_not_ge (by simpa [Metric.mem_closedBall] using hb))
        · rw [segment_symm]
          exact hstep (P.pos b) (P.pos a) (Metric.mem_closedBall.mp hb)
            (lt_of_not_ge (by simpa [Metric.mem_closedBall] using ha))
      obtain ⟨x, hxseg, hxd⟩ := hex_bd
      set u : ℝ := (x 0 - P.pos v 0) / r
      set w : ℝ := (x 1 - P.pos v 1) / r
      have huw : u ^ 2 + w ^ 2 = 1 := by
        have hsq : (x 0 - P.pos v 0) ^ 2 + (x 1 - P.pos v 1) ^ 2 = r ^ 2 := by
          rw [← dist_point2_sq, hxd]
        simp only [u, w]
        field_simp [hr.ne']
        linarith
      obtain ⟨k, hk⟩ := exists_circleCoverDir_dist_le huw
      refine Set.mem_iUnion.mpr ⟨k, hab, by linarith, x, hxseg, ?_⟩
      rw [Metric.mem_closedBall]
      have hscale : dist x (center k) = r * dist (mkPt2 u w) (circleCoverDir k) := by
        have hsq : dist x (center k) ^ 2 = (r * dist (mkPt2 u w) (circleCoverDir k)) ^ 2 := by
          rw [mul_pow, dist_point2_sq, dist_point2_sq]
          simp only [center, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt2_apply_zero,
            mkPt2_apply_one, u, w]
          field_simp [hr.ne']
          ring
        nlinarith [dist_nonneg (x := x) (y := center k),
          mul_nonneg hr.le (dist_nonneg (x := mkPt2 u w) (y := circleCoverDir k))]
      rw [hscale]
      nlinarith
  have hfin_u : (⋃ k : Fin 8, B k).Finite := Set.finite_iUnion fun k ↦ (hB k).1
  refine ⟨hfin_u.subset hsub, ?_⟩
  have hle_sum : (⋃ k : Fin 8, B k).ncard ≤ ∑ k : Fin 8, (B k).ncard := by
    have hunion : (⋃ k : Fin 8, B k) = ⋃ k ∈ (Finset.univ : Finset (Fin 8)), B k := by simp
    rw [hunion]
    have haux : ∀ A : Finset (Fin 8), (⋃ k ∈ A, B k).ncard ≤ ∑ k ∈ A, (B k).ncard := by
      intro A
      induction A using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
        exact le_trans (Set.ncard_union_le _ _) (Nat.add_le_add_left ih _)
    exact haux Finset.univ
  calc Ecut.ncard
      ≤ (⋃ k : Fin 8, B k).ncard := Set.ncard_le_ncard hsub hfin_u
    _ ≤ ∑ k : Fin 8, (B k).ncard := hle_sum
    _ ≤ ∑ _k : Fin 8, lam := Finset.sum_le_sum fun k _ ↦ (hB k).2
    _ = 8 * lam := by simp


end Papers.arxiv_2407_19304
