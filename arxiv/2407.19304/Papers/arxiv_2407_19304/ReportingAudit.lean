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
public import Papers.arxiv_2407_19304.Frechet
public import Papers.arxiv_2407_19304.FrechetSegment

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Audit of Path-Reporting Claims (`main.tex:720-743`)

This module provides a complete, unconditional audit (under standard Lean axioms) of the
path-reporting argument in Section 4.1 (`main.tex:720-743`) of Buchin–Buchin–Gudmundsson–Popov–Wong
(`arXiv:2407.19304`):

1. **Case-2 refutation of `main.tex:720-725`** (`not_subpath_argmin_frechet`):
   Constructs an explicit connected, `5`-low-density, `5`-lanky, `4`-spanner geometric graph on
   `Fin 5` and a query segment `p q` where an optimal simple path `π : u → u' ↝ s` aligns `u'` to
   `p' ∈ pq` under an exact optimal Fréchet alignment, yet NO optimal walk `π' : u' ↝ s` for `p' q`
   is a subpath of `π` (the unique optimal walk for `p' q` has Fréchet distance `0`, whereas the
   tail of `π` has Fréchet distance `5`).
2. **Exact-Fréchet splicing repair** (`frechetDist_splice_optimal`):
   Under exact Fréchet distances, splicing the first edge `u → u'` onto ANY optimal walk
   `π' : u' ↝ s` for `p' q` still yields an optimal walk `u → u' ↝ s` for `p q`.
3. **Refutation of snapped-grid step-by-step reporting consistency (`main.tex:726-743`)**
   (`reporting_snapped_grid_drift`):
   For every snapping tolerance `η > 0` and every target distortion bound `M : ℝ`, constructs a
   connected low-density lanky spanner geometric graph on `2L + 2` vertices where the true optimal
   Fréchet distance is `1`, yet at every step `k < L` every optimal walk from `b_k` to `s` for a
   query segment `g_k q` with `dist g_k p_k ≤ η` (`p_k ∈ pq`) must step to `b_{k+1}`. The resulting
   reported path visits `b_L` at height `> M`, yielding unbounded distortion `> M` rather than
   `1 + ε`.
-/

public section

namespace Papers.arxiv_2407_19304

/-! ### Helpers -/

private theorem le_frechetDist_ofWalk_of_mem_support {V : Type*} (P : GeometricGraph V)
    {u v w : V} (π : P.graph.Walk u v) (hw : w ∈ π.support) (p q : Point2) {c : ℝ}
    (hdist : ∀ t : unitInterval, c ≤ dist (P.pos w) (segmentCurve p q t)) :
    c ≤ frechetDist (PolygonalCurve.ofWalk P π).eval (segmentCurve p q) := by
  by_contra hlt
  push Not at hlt
  set d := frechetDist (PolygonalCurve.ofWalk P π).eval (segmentCurve p q)
  obtain ⟨-, -, τ, -, hτ⟩ := (frechetDist_walk_segment_le_iff P π p q (d := d)).mp le_rfl
  obtain ⟨i, hi_lt, hi_eq⟩ := List.mem_iff_getElem.mp hw
  have hi_len : i < π.length + 1 := by simpa [SimpleGraph.Walk.length_support] using hi_lt
  have hgv : π.getVert i = w := by
    rw [SimpleGraph.Walk.getVert_eq_support_getElem π (Nat.lt_succ_iff.mp hi_len), hi_eq]
  have h1 : dist (P.pos w) (segmentCurve p q (τ ⟨i, hi_len⟩)) ≤ d := by
    simpa [hgv] using hτ ⟨i, hi_len⟩
  have h2 := hdist (τ ⟨i, hi_len⟩)
  linarith

private theorem isLowDensity_of_card_edges_le {V : Type*} [Finite V] (P : GeometricGraph V)
    {k : ℕ} (hE : P.graph.edgeSet.ncard ≤ k) : P.IsLowDensity k := by
  rw [GeometricGraph.isLowDensity_iff]
  intro c r _
  refine ⟨Set.toFinite _, le_trans (Set.ncard_le_ncard (fun e he ↦ he.1) (Set.toFinite _)) hE⟩

private theorem isLanky_of_card_edges_le {V : Type*} [Finite V] (P : GeometricGraph V)
    {k : ℕ} (hE : P.graph.edgeSet.ncard ≤ k) : P.IsLanky k := by
  rw [GeometricGraph.isLanky_iff]
  intro v r _
  refine ⟨Set.toFinite _, le_trans (Set.ncard_le_ncard (fun e he ↦ he.1) (Set.toFinite _)) hE⟩

private theorem dist_mkPt2_eq (x₁ y₁ x₂ y₂ : ℝ) :
    dist (mkPt2 x₁ y₁) (mkPt2 x₂ y₂) = Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
  have hsq := dist_sq_eq_point2 (mkPt2 x₁ y₁) (mkPt2 x₂ y₂)
  simp only [mkPt2_apply_zero, mkPt2_apply_one] at hsq
  rw [← Real.sqrt_sq dist_nonneg, hsq]

private theorem dist_mkPt2_same_x (x y₁ y₂ : ℝ) :
    dist (mkPt2 x y₁) (mkPt2 x y₂) = |y₁ - y₂| := by
  rw [dist_mkPt2_eq, sub_self, zero_pow (by norm_num), zero_add, Real.sqrt_sq_eq_abs]

private theorem dist_mkPt2_same_y (x₁ x₂ y : ℝ) :
    dist (mkPt2 x₁ y) (mkPt2 x₂ y) = |x₁ - x₂| := by
  rw [dist_mkPt2_eq, sub_self, zero_pow (by norm_num), add_zero, Real.sqrt_sq_eq_abs]

private theorem segmentCurve_mkPt2_coord (x₁ y₁ x₂ y₂ : ℝ) (t : unitInterval) :
    segmentCurve (mkPt2 x₁ y₁) (mkPt2 x₂ y₂) t 0 = (1 - (t : ℝ)) * x₁ + (t : ℝ) * x₂ ∧
    segmentCurve (mkPt2 x₁ y₁) (mkPt2 x₂ y₂) t 1 = (1 - (t : ℝ)) * y₁ + (t : ℝ) * y₂ := by
  rw [segmentCurve_apply, AffineMap.lineMap_apply_module]
  constructor <;> simp [mkPt2_apply_zero, mkPt2_apply_one]

private theorem point2_ext {a b : Point2} (h0 : a 0 = b 0) (h1 : a 1 = b 1) : a = b := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-! ### Part 1: Refutation of unnumbered Lemma (`main.tex:720-725`) -/

private def refutPos : Fin 5 → Point2
  | 0 => mkPt2 0 10
  | 1 => mkPt2 2 0
  | 2 => mkPt2 3 0
  | 3 => mkPt2 3 5
  | 4 => mkPt2 4 0

private def refutAdj : Fin 5 → Fin 5 → Prop
  | 0, 1 | 1, 0 | 1, 2 | 2, 1 | 2, 4 | 4, 2 | 1, 3 | 3, 1 | 3, 4 | 4, 3 => True
  | _, _ => False

/-- Explicit 5-vertex connected low-density lanky spanner refuting the literal subpath-argmin
claim at `main.tex:720-725`. -/
def subpathCounterGraph : GeometricGraph (Fin 5) where
  graph :=
    { Adj := refutAdj
      symm := ⟨fun u v h ↦ by fin_cases u <;> fin_cases v <;> exact h⟩
      loopless := ⟨fun u ↦ by fin_cases u <;> exact id⟩ }
  pos := refutPos
  pos_injective := by
    intro u v h
    have h0 := congr_arg (fun z : Point2 ↦ z 0) h
    have h1 := congr_arg (fun z : Point2 ↦ z 1) h
    fin_cases u <;> fin_cases v <;>
      simp [refutPos, mkPt2_apply_zero, mkPt2_apply_one] at h0 h1 <;> rfl

private theorem subpathCounterGraph_connected : subpathCounterGraph.graph.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  have h01 : subpathCounterGraph.graph.Reachable 0 1 := SimpleGraph.Adj.reachable trivial
  have h12 : subpathCounterGraph.graph.Reachable 1 2 := SimpleGraph.Adj.reachable trivial
  have h24 : subpathCounterGraph.graph.Reachable 2 4 := SimpleGraph.Adj.reachable trivial
  have h13 : subpathCounterGraph.graph.Reachable 1 3 := SimpleGraph.Adj.reachable trivial
  have h0 : ∀ w : Fin 5, subpathCounterGraph.graph.Reachable 0 w := fun w ↦ by
    fin_cases w
    · exact SimpleGraph.Reachable.refl 0
    · exact h01
    · exact h01.trans h12
    · exact h01.trans h13
    · exact (h01.trans h12).trans h24
  exact (h0 u).symm.trans (h0 v)

private theorem subpathCounterGraph_edges_le : subpathCounterGraph.graph.edgeSet.ncard ≤ 5 := by
  classical
  let E5 : Finset (Sym2 (Fin 5)) := {s(0, 1), s(1, 2), s(2, 4), s(1, 3), s(3, 4)}
  have hsub : subpathCounterGraph.graph.edgeSet ⊆ (E5 : Set (Sym2 (Fin 5))) := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : refutAdj u v := he
      fin_cases u <;> fin_cases v <;> simp [refutAdj] at hadj <;> simp [E5]
  calc subpathCounterGraph.graph.edgeSet.ncard
      ≤ (E5 : Set (Sym2 (Fin 5))).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
    _ = E5.card := Set.ncard_coe_finset E5
    _ ≤ 5 := by decide

private theorem subpathCounterGraph_isSpanner : subpathCounterGraph.IsSpanner 4 := by
  rw [GeometricGraph.isSpanner_iff]
  intro u v
  have h01 : dist (refutPos 0) (refutPos 1) ≤ 11 := by
    rw [refutPos, refutPos, dist_mkPt2_eq]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have h12 : dist (refutPos 1) (refutPos 2) = 1 := by
    rw [refutPos, refutPos, dist_mkPt2_same_y]; norm_num
  have h24 : dist (refutPos 2) (refutPos 4) = 1 := by
    rw [refutPos, refutPos, dist_mkPt2_same_y]; norm_num
  have h13 : dist (refutPos 1) (refutPos 3) ≤ 6 := by
    rw [refutPos, refutPos, dist_mkPt2_eq]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have h_adj : ∀ {a b : Fin 5}, subpathCounterGraph.graph.Adj a b →
      ∃ p : subpathCounterGraph.graph.Walk a b,
        subpathCounterGraph.walkLength p ≤ 4 * dist (refutPos a) (refutPos b) := by
    intro a b h
    refine ⟨SimpleGraph.Walk.cons h SimpleGraph.Walk.nil, ?_⟩
    simp only [GeometricGraph.walkLength_cons, GeometricGraph.walkLength_nil, add_zero]
    change dist (refutPos a) (refutPos b) ≤ _
    linarith [dist_nonneg (x := refutPos a) (y := refutPos b)]
  have h_sym : ∀ {a b : Fin 5},
      (∃ p : subpathCounterGraph.graph.Walk a b,
        subpathCounterGraph.walkLength p ≤ 4 * dist (refutPos a) (refutPos b)) →
      ∃ p : subpathCounterGraph.graph.Walk b a,
        subpathCounterGraph.walkLength p ≤ 4 * dist (refutPos b) (refutPos a) := by
    rintro a b ⟨p, hp⟩
    exact ⟨p.reverse, by rw [GeometricGraph.walkLength_reverse, dist_comm]; exact hp⟩
  have h_ge : ∀ a b : Fin 5, ∀ c : ℝ, c ^ 2 ≤
      (refutPos a 0 - refutPos b 0) ^ 2 + (refutPos a 1 - refutPos b 1) ^ 2 → 0 ≤ c →
      c ≤ dist (refutPos a) (refutPos b) := by
    intro a b c hc hc0
    have hsq := dist_sq_eq_point2 (refutPos a) (refutPos b)
    nlinarith [dist_nonneg (x := refutPos a) (y := refutPos b)]
  have w02 : ∃ p : subpathCounterGraph.graph.Walk 0 2,
      subpathCounterGraph.walkLength p ≤ 4 * dist (refutPos 0) (refutPos 2) := by
    refine ⟨SimpleGraph.Walk.cons (show subpathCounterGraph.graph.Adj 0 1 from trivial)
      (SimpleGraph.Walk.cons (show subpathCounterGraph.graph.Adj 1 2 from trivial)
        SimpleGraph.Walk.nil), ?_⟩
    simp only [GeometricGraph.walkLength_cons, GeometricGraph.walkLength_nil, add_zero]
    have hd : 10 ≤ dist (refutPos 0) (refutPos 2) :=
      h_ge 0 2 10 (by simp [refutPos, mkPt2_apply_zero, mkPt2_apply_one]) (by norm_num)
    change dist (refutPos 0) (refutPos 1) + dist (refutPos 1) (refutPos 2) ≤ _
    linarith
  have w03 : ∃ p : subpathCounterGraph.graph.Walk 0 3,
      subpathCounterGraph.walkLength p ≤ 4 * dist (refutPos 0) (refutPos 3) := by
    refine ⟨SimpleGraph.Walk.cons (show subpathCounterGraph.graph.Adj 0 1 from trivial)
      (SimpleGraph.Walk.cons (show subpathCounterGraph.graph.Adj 1 3 from trivial)
        SimpleGraph.Walk.nil), ?_⟩
    simp only [GeometricGraph.walkLength_cons, GeometricGraph.walkLength_nil, add_zero]
    have hd : 5 ≤ dist (refutPos 0) (refutPos 3) :=
      h_ge 0 3 5 (by simp [refutPos, mkPt2_apply_zero, mkPt2_apply_one]; norm_num) (by norm_num)
    change dist (refutPos 0) (refutPos 1) + dist (refutPos 1) (refutPos 3) ≤ _
    linarith
  have w04 : ∃ p : subpathCounterGraph.graph.Walk 0 4,
      subpathCounterGraph.walkLength p ≤ 4 * dist (refutPos 0) (refutPos 4) := by
    refine ⟨SimpleGraph.Walk.cons (show subpathCounterGraph.graph.Adj 0 1 from trivial)
      (SimpleGraph.Walk.cons (show subpathCounterGraph.graph.Adj 1 2 from trivial)
        (SimpleGraph.Walk.cons (show subpathCounterGraph.graph.Adj 2 4 from trivial)
          SimpleGraph.Walk.nil)), ?_⟩
    simp only [GeometricGraph.walkLength_cons, GeometricGraph.walkLength_nil, add_zero]
    have hd : 10 ≤ dist (refutPos 0) (refutPos 4) :=
      h_ge 0 4 10 (by simp [refutPos, mkPt2_apply_zero, mkPt2_apply_one]) (by norm_num)
    change dist (refutPos 0) (refutPos 1) +
      (dist (refutPos 1) (refutPos 2) + dist (refutPos 2) (refutPos 4)) ≤ _
    linarith
  have w14 : ∃ p : subpathCounterGraph.graph.Walk 1 4,
      subpathCounterGraph.walkLength p ≤ 4 * dist (refutPos 1) (refutPos 4) := by
    refine ⟨SimpleGraph.Walk.cons (show subpathCounterGraph.graph.Adj 1 2 from trivial)
      (SimpleGraph.Walk.cons (show subpathCounterGraph.graph.Adj 2 4 from trivial)
        SimpleGraph.Walk.nil), ?_⟩
    simp only [GeometricGraph.walkLength_cons, GeometricGraph.walkLength_nil, add_zero]
    have hd : 2 ≤ dist (refutPos 1) (refutPos 4) :=
      h_ge 1 4 2 (by simp [refutPos, mkPt2_apply_zero, mkPt2_apply_one]; norm_num) (by norm_num)
    change dist (refutPos 1) (refutPos 2) + dist (refutPos 2) (refutPos 4) ≤ _
    linarith
  have w23 : ∃ p : subpathCounterGraph.graph.Walk 2 3,
      subpathCounterGraph.walkLength p ≤ 4 * dist (refutPos 2) (refutPos 3) := by
    refine ⟨SimpleGraph.Walk.cons (show subpathCounterGraph.graph.Adj 2 1 from trivial)
      (SimpleGraph.Walk.cons (show subpathCounterGraph.graph.Adj 1 3 from trivial)
        SimpleGraph.Walk.nil), ?_⟩
    simp only [GeometricGraph.walkLength_cons, GeometricGraph.walkLength_nil, add_zero]
    have hd : 5 ≤ dist (refutPos 2) (refutPos 3) :=
      h_ge 2 3 5 (by simp [refutPos, mkPt2_apply_zero, mkPt2_apply_one]) (by norm_num)
    change dist (refutPos 2) (refutPos 1) + dist (refutPos 1) (refutPos 3) ≤ _
    rw [dist_comm (refutPos 2) (refutPos 1)]; linarith
  fin_cases u <;> fin_cases v
  all_goals try exact ⟨SimpleGraph.Walk.nil, by simp [GeometricGraph.walkLength_nil]⟩
  all_goals try exact h_adj trivial
  · exact w02
  · exact w03
  · exact w04
  · exact w14
  · exact h_sym w02
  · exact w23
  · exact h_sym w03
  · exact h_sym w23
  · exact h_sym w04
  · exact h_sym w14

/-- **Case-2 Refutation of unnumbered Lemma (`main.tex:720-725`)**:
Under all standing assumptions of the paper (connected, `5`-low-density, `5`-lanky, `4`-spanner),
there exist an optimal simple path `π : u → u' ↝ s` for query segment `p q`, a point
`p' = segmentCurve p q r ∈ pq` aligned to `u'` under an optimal Fréchet alignment of `π` to `pq`,
such that **no** optimal walk `π' : u' ↝ s` minimizing `d_F(π', p' q)` is equal to the tail of `π`
(indeed its tail has Fréchet distance `≥ 5` to `p' q`, whereas the optimal `u' ↝ s` walk has
Fréchet distance `0`). -/
theorem not_subpath_argmin_frechet :
    let P := subpathCounterGraph
    let p := mkPt2 0 0
    let q := mkPt2 4 0
    let p' := mkPt2 2 0
    P.graph.Connected ∧ P.IsLowDensity 5 ∧ P.IsLanky 5 ∧ P.IsSpanner 4 ∧
    ∃ (hadj : P.graph.Adj 0 1) (π_tail : P.graph.Walk 1 4) (r : unitInterval),
      let π : P.graph.Walk 0 4 := SimpleGraph.Walk.cons hadj π_tail
      π.IsPath ∧
      segmentCurve p q r = p' ∧
      minWalkFrechet P 0 4 (segmentCurve p q) =
        (frechetDist (PolygonalCurve.ofWalk P π).eval (segmentCurve p q) : WithTop ℝ) ∧
      frechetDist (PolygonalCurve.ofWalk P (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)).eval
        (segmentCurve p p') ≤
        frechetDist (PolygonalCurve.ofWalk P π).eval (segmentCurve p q) ∧
      frechetDist (PolygonalCurve.ofWalk P π_tail).eval (segmentCurve p' q) ≤
        frechetDist (PolygonalCurve.ofWalk P π).eval (segmentCurve p q) ∧
      (∀ π' : P.graph.Walk 1 4,
        minWalkFrechet P 1 4 (segmentCurve p' q) =
          (frechetDist (PolygonalCurve.ofWalk P π').eval (segmentCurve p' q) : WithTop ℝ) →
        π' ≠ π_tail ∧
        frechetDist (PolygonalCurve.ofWalk P π').eval (segmentCurve p' q) <
          frechetDist (PolygonalCurve.ofWalk P π_tail).eval (segmentCurve p' q)) := by
  dsimp only
  refine ⟨subpathCounterGraph_connected,
    isLowDensity_of_card_edges_le subpathCounterGraph subpathCounterGraph_edges_le,
    isLanky_of_card_edges_le subpathCounterGraph subpathCounterGraph_edges_le,
    subpathCounterGraph_isSpanner, ?_⟩
  let P := subpathCounterGraph
  let p := mkPt2 0 0
  let q := mkPt2 4 0
  let p' := mkPt2 2 0
  let hadj01 : P.graph.Adj 0 1 := trivial
  let hadj13 : P.graph.Adj 1 3 := trivial
  let hadj34 : P.graph.Adj 3 4 := trivial
  let hadj12 : P.graph.Adj 1 2 := trivial
  let hadj24 : P.graph.Adj 2 4 := trivial
  let π_tail : P.graph.Walk 1 4 :=
    SimpleGraph.Walk.cons hadj13 (SimpleGraph.Walk.cons hadj34 SimpleGraph.Walk.nil)
  let π : P.graph.Walk 0 4 := SimpleGraph.Walk.cons hadj01 π_tail
  let π_alt : P.graph.Walk 1 4 :=
    SimpleGraph.Walk.cons hadj12 (SimpleGraph.Walk.cons hadj24 SimpleGraph.Walk.nil)
  let r : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hr : segmentCurve p q r = p' := by
    have hc := segmentCurve_mkPt2_coord 0 0 4 0 r
    refine point2_ext ?_ ?_
    · rw [hc.1, mkPt2_apply_zero]; norm_num [r]
    · rw [hc.2, mkPt2_apply_one]; norm_num [r]
  have hd0p : dist (P.pos 0) p = 10 := by
    change dist (mkPt2 0 10) (mkPt2 0 0) = 10; rw [dist_mkPt2_same_x]; norm_num
  have hd4q : dist (P.pos 4) q = 0 := by
    change dist (mkPt2 4 0) (mkPt2 4 0) = 0; exact dist_self _
  have hd1p' : dist (P.pos 1) p' = 0 := by
    change dist (mkPt2 2 0) (mkPt2 2 0) = 0; exact dist_self _
  have hpt34 : segmentCurve p q ⟨3 / 4, by norm_num, by norm_num⟩ = mkPt2 3 0 := by
    have hc := segmentCurve_mkPt2_coord 0 0 4 0 ⟨3 / 4, by norm_num, by norm_num⟩
    refine point2_ext ?_ ?_
    · rw [hc.1, mkPt2_apply_zero]; norm_num
    · rw [hc.2, mkPt2_apply_one]; norm_num
  have hpt_mid : segmentCurve p' q ⟨1 / 2, by norm_num, by norm_num⟩ = mkPt2 3 0 := by
    have hc := segmentCurve_mkPt2_coord 2 0 4 0 ⟨1 / 2, by norm_num, by norm_num⟩
    refine point2_ext ?_ ?_
    · rw [hc.1, mkPt2_apply_zero]; norm_num
    · rw [hc.2, mkPt2_apply_one]; norm_num
  -- Exact Fréchet distance of `π` to `p q` is `10`
  have hπ_le : frechetDist (PolygonalCurve.ofWalk P π).eval (segmentCurve p q) ≤ 10 := by
    rw [frechetDist_walk_segment_le_iff]
    refine ⟨by linarith, by linarith, ?_⟩
    let τ : Fin (π.length + 1) → unitInterval := fun i ↦
      match i.1 with
      | 0 => ⟨0, by norm_num, by norm_num⟩
      | 1 => r
      | 2 => ⟨3 / 4, by norm_num, by norm_num⟩
      | _ => ⟨1, by norm_num, by norm_num⟩
    refine ⟨τ, ?_, ?_⟩
    · intro i j hij
      rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
      have hi4 : i < 4 := hi
      have hj4 : j < 4 := hj
      have hij' : i ≤ j := hij
      change (τ ⟨i, hi⟩ : ℝ) ≤ (τ ⟨j, hj⟩ : ℝ)
      interval_cases i <;> interval_cases j <;> dsimp only [τ, r] <;> norm_num
    · intro i
      rcases i with ⟨i, hi⟩
      have hi4 : i < 4 := hi
      interval_cases i
      · change dist (P.pos 0) (segmentCurve p q ⟨0, by norm_num, by norm_num⟩) ≤ 10
        rw [show segmentCurve p q ⟨0, by norm_num, by norm_num⟩ = p from segmentCurve_zero p q,
          hd0p]
      · change dist (P.pos 1) (segmentCurve p q r) ≤ 10
        rw [hr, hd1p']; norm_num
      · change dist (P.pos 3) (segmentCurve p q ⟨3 / 4, by norm_num, by norm_num⟩) ≤ 10
        rw [hpt34]; change dist (mkPt2 3 5) (mkPt2 3 0) ≤ 10
        rw [dist_mkPt2_same_x]; norm_num
      · change dist (P.pos 4) (segmentCurve p q ⟨1, by norm_num, by norm_num⟩) ≤ 10
        rw [show segmentCurve p q ⟨1, by norm_num, by norm_num⟩ = q from segmentCurve_one p q, hd4q]
        norm_num
  have h10_le_any : ∀ w : P.graph.Walk 0 4,
      (10 : ℝ) ≤ frechetDist (PolygonalCurve.ofWalk P w).eval (segmentCurve p q) := by
    intro w
    have h0 := frechetDist_endpoints_le_left
      (PolygonalCurve.continuous_eval (PolygonalCurve.ofWalk P w)) (continuous_segmentCurve p q)
    rw [ofWalk_eval_zero, segmentCurve_zero] at h0
    linarith
  have hπ_eq : frechetDist (PolygonalCurve.ofWalk P π).eval (segmentCurve p q) = 10 :=
    le_antisymm hπ_le (h10_le_any π)
  have hopt_eq : minWalkFrechet P 0 4 (segmentCurve p q) =
      (frechetDist (PolygonalCurve.ofWalk P π).eval (segmentCurve p q) : WithTop ℝ) := by
    apply le_antisymm (minWalkFrechet_le P π _)
    rw [hπ_eq]
    exact le_minWalkFrechet P (segmentCurve p q) fun w ↦ h10_le_any w
  have hfirst_le : frechetDist
      (PolygonalCurve.ofWalk P (SimpleGraph.Walk.cons hadj01 SimpleGraph.Walk.nil)).eval
      (segmentCurve p p') ≤ 10 := by
    rw [frechetDist_ofWalk_cons_nil_segment, hd0p, hd1p']; norm_num
  have htail_le : frechetDist (PolygonalCurve.ofWalk P π_tail).eval (segmentCurve p' q) ≤ 5 := by
    rw [frechetDist_walk_segment_le_iff]
    refine ⟨by linarith, by linarith, ?_⟩
    let τ : Fin (π_tail.length + 1) → unitInterval := fun i ↦
      match i.1 with
      | 0 => ⟨0, by norm_num, by norm_num⟩
      | 1 => ⟨1 / 2, by norm_num, by norm_num⟩
      | _ => ⟨1, by norm_num, by norm_num⟩
    refine ⟨τ, ?_, ?_⟩
    · intro i j hij
      rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
      have hi3 : i < 3 := hi
      have hj3 : j < 3 := hj
      have hij' : i ≤ j := hij
      change (τ ⟨i, hi⟩ : ℝ) ≤ (τ ⟨j, hj⟩ : ℝ)
      interval_cases i <;> interval_cases j <;> dsimp only [τ] <;> norm_num
    · intro i
      rcases i with ⟨i, hi⟩
      have hi3 : i < 3 := hi
      interval_cases i
      · change dist (P.pos 1) (segmentCurve p' q ⟨0, by norm_num, by norm_num⟩) ≤ 5
        rw [show segmentCurve p' q ⟨0, by norm_num, by norm_num⟩ = p' from segmentCurve_zero p' q,
          hd1p']; norm_num
      · change dist (P.pos 3) (segmentCurve p' q ⟨1 / 2, by norm_num, by norm_num⟩) ≤ 5
        rw [hpt_mid]; change dist (mkPt2 3 5) (mkPt2 3 0) ≤ 5
        rw [dist_mkPt2_same_x]; norm_num
      · change dist (P.pos 4) (segmentCurve p' q ⟨1, by norm_num, by norm_num⟩) ≤ 5
        rw [show segmentCurve p' q ⟨1, by norm_num, by norm_num⟩ = q from segmentCurve_one p' q,
          hd4q]; norm_num
  have htail_ge :
      (5 : ℝ) ≤ frechetDist (PolygonalCurve.ofWalk P π_tail).eval (segmentCurve p' q) := by
    refine le_frechetDist_ofWalk_of_mem_support P (w := 3) π_tail (by simp [π_tail]) p' q
      fun t ↦ ?_
    have hc := segmentCurve_mkPt2_coord 2 0 4 0 t
    have h1 := abs_sub_le_dist_point2 (P.pos 3) (segmentCurve p' q t) 1
    have hpy : P.pos 3 1 = 5 := by simp [P, subpathCounterGraph, refutPos, mkPt2_apply_one]
    have hqy : segmentCurve p' q t 1 = 0 := by linarith [hc.2]
    rw [hpy, hqy, sub_zero, abs_of_pos (by norm_num : (0 : ℝ) < 5)] at h1
    exact h1
  have halt_le : frechetDist (PolygonalCurve.ofWalk P π_alt).eval (segmentCurve p' q) ≤ 0 := by
    rw [frechetDist_walk_segment_le_iff]
    refine ⟨by linarith, by linarith, ?_⟩
    let τ : Fin (π_alt.length + 1) → unitInterval := fun i ↦
      match i.1 with
      | 0 => ⟨0, by norm_num, by norm_num⟩
      | 1 => ⟨1 / 2, by norm_num, by norm_num⟩
      | _ => ⟨1, by norm_num, by norm_num⟩
    refine ⟨τ, ?_, ?_⟩
    · intro i j hij
      rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
      have hi3 : i < 3 := hi
      have hj3 : j < 3 := hj
      have hij' : i ≤ j := hij
      change (τ ⟨i, hi⟩ : ℝ) ≤ (τ ⟨j, hj⟩ : ℝ)
      interval_cases i <;> interval_cases j <;> dsimp only [τ] <;> norm_num
    · intro i
      rcases i with ⟨i, hi⟩
      have hi3 : i < 3 := hi
      interval_cases i
      · change dist (P.pos 1) (segmentCurve p' q ⟨0, by norm_num, by norm_num⟩) ≤ 0
        rw [show segmentCurve p' q ⟨0, by norm_num, by norm_num⟩ = p' from segmentCurve_zero p' q,
          hd1p']
      · change dist (P.pos 2) (segmentCurve p' q ⟨1 / 2, by norm_num, by norm_num⟩) ≤ 0
        rw [hpt_mid]; change dist (mkPt2 3 0) (mkPt2 3 0) ≤ 0; rw [dist_self]
      · change dist (P.pos 4) (segmentCurve p' q ⟨1, by norm_num, by norm_num⟩) ≤ 0
        rw [show segmentCurve p' q ⟨1, by norm_num, by norm_num⟩ = q from segmentCurve_one p' q,
          hd4q]
  have hpath : π.IsPath := by
    rw [SimpleGraph.Walk.isPath_def]
    decide
  refine ⟨hadj01, π_tail, r, hpath, hr, hopt_eq, by linarith, by linarith, ?_⟩
  intro π' hπ'
  have hle0 : frechetDist (PolygonalCurve.ofWalk P π').eval (segmentCurve p' q) ≤ 0 := by
    have h1 := minWalkFrechet_le P π_alt (segmentCurve p' q)
    rw [hπ', WithTop.coe_le_coe] at h1
    linarith
  have hlt : frechetDist (PolygonalCurve.ofWalk P π').eval (segmentCurve p' q) <
      frechetDist (PolygonalCurve.ofWalk P π_tail).eval (segmentCurve p' q) := by linarith
  exact ⟨fun heq ↦ by subst heq; exact lt_irrefl _ hlt, hlt⟩

/-! ### Part 2: Exact-Fréchet splicing repair -/

/-- **Exact-Fréchet splicing repair for `main.tex:720-725`**:
While an optimal walk `π' : u' ↝ s` for `p' q` need not be a subpath of a given optimal walk
`π : u → u' ↝ s` for `p q`, splicing the edge `u → u'` onto ANY walk `π' : u' ↝ s` with
`d_F(π', p' q) ≤ d_F(π_tail, p' q)` (in particular any minimizer of `d_F(·, p' q)`) produces a
walk `u → u' ↝ s` whose Fréchet distance to `p q` is bounded by
`max(d_F(u → u', p p'), d_F(π_tail, p' q))`. -/
theorem frechetDist_splice_optimal {V : Type*} (P : GeometricGraph V) {u u' s : V}
    (hadj : P.graph.Adj u u') (p q : Point2) (r : unitInterval)
    (π_tail π' : P.graph.Walk u' s)
    (hbetter : frechetDist (PolygonalCurve.ofWalk P π').eval (segmentCurve (segmentCurve p q r) q) ≤
      frechetDist (PolygonalCurve.ofWalk P π_tail).eval (segmentCurve (segmentCurve p q r) q)) :
    frechetDist (PolygonalCurve.ofWalk P (SimpleGraph.Walk.cons hadj π')).eval (segmentCurve p q) ≤
      max (frechetDist (PolygonalCurve.ofWalk P
            (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)).eval
            (segmentCurve p (segmentCurve p q r)))
          (frechetDist (PolygonalCurve.ofWalk P π_tail).eval
            (segmentCurve (segmentCurve p q r) q)) := by
  have happ : (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil).append π' =
      SimpleGraph.Walk.cons hadj π' := rfl
  rw [← happ]
  have hcat := frechetDist_ofWalk_append_segment_le P
    (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil) π' p q (segmentCurve_mem_segment p q r)
  exact le_trans hcat (max_le_max le_rfl hbetter)

/-! ### Part 3: Unbounded snapped-grid reporting drift (`main.tex:726-743`) -/

/-- Vertex type for the snapped-grid reporting drift family: `none` is target `s`,
`some (k, true)` is spine vertex `b_k`, and `some (k, false)` is escape vertex `e_k`. -/
abbrev DriftVert (L : ℕ) := Option (Fin (L + 1) × Bool)

private def driftSign (k : ℕ) : ℝ := if k % 2 = 0 then 1 else -1

private theorem driftSign_succ (k : ℕ) : driftSign (k + 1) = -driftSign k := by
  unfold driftSign
  by_cases h : k % 2 = 0
  · have h1 : (k + 1) % 2 ≠ 0 := by omega
    simp only [h, h1, ↓reduceIte]
  · have h1 : (k + 1) % 2 = 0 := by omega
    simp only [h, h1, ↓reduceIte, neg_neg]

private theorem abs_driftSign (k : ℕ) : |driftSign k| = 1 := by
  unfold driftSign; split_ifs <;> norm_num

private noncomputable def driftH (η' : ℝ) (k : ℕ) : ℝ := 1 + (k : ℝ) * (η' / 8)

private noncomputable def driftW (L : ℕ) (η' : ℝ) (k : ℕ) : ℝ :=
  (4 : ℝ) ^ (L - k) * (10 * driftH η' L)

private noncomputable def driftX (L : ℕ) (η' : ℝ) (k : ℕ) : ℝ :=
  driftW L η' 0 - driftW L η' k

private noncomputable def driftPos (L : ℕ) (η' : ℝ) : DriftVert L → Point2
  | none => mkPt2 (driftW L η' 0) 0
  | some (k, true) => mkPt2 (driftX L η' k.1) (driftSign k.1 * driftH η' k.1)
  | some (k, false) => mkPt2 (driftX L η' k.1) (-driftSign k.1 * driftH η' k.1)

private def driftAdj (L : ℕ) : DriftVert L → DriftVert L → Prop
  | none, some (_, false) | some (_, false), none => True
  | some (k₁, true), some (k₂, false) | some (k₁, false), some (k₂, true) => k₁ = k₂
  | some (k₁, true), some (k₂, true) => k₁.1 + 1 = k₂.1 ∨ k₂.1 + 1 = k₁.1
  | _, _ => False

private noncomputable def driftGraph (L : ℕ) {η' : ℝ} (hη' : 0 < η') :
    GeometricGraph (DriftVert L) where
  graph :=
    { Adj := driftAdj L
      symm := ⟨fun u v h ↦ by
        rcases u with _ | ⟨k₁, b₁⟩ <;> rcases v with _ | ⟨k₂, b₂⟩
        · exact h
        · cases b₂ <;> exact h
        · cases b₁ <;> exact h
        · cases b₁ <;> cases b₂
          · exact h
          · exact h.symm
          · exact h.symm
          · exact h.symm⟩
      loopless := ⟨fun u ↦ by
        rcases u with _ | ⟨k, b⟩
        · exact id
        · cases b
          · exact id
          · simp [driftAdj]⟩ }
  pos := driftPos L η'
  pos_injective := by
    have hHpos : ∀ k : ℕ, 0 < driftH η' k := fun k ↦ by unfold driftH; positivity
    have hWpos : ∀ k : ℕ, 0 < driftW L η' k := fun k ↦ by
      unfold driftW; have := hHpos L; positivity
    have hWstrict : ∀ {a b : ℕ}, a < b → b ≤ L → driftW L η' b < driftW L η' a := by
      intro a b hab hb
      unfold driftW
      have hpow : (4 : ℝ) ^ (L - b) < (4 : ℝ) ^ (L - a) :=
        pow_lt_pow_right₀ (by norm_num) (by omega)
      have hC : 0 < 10 * driftH η' L := by have := hHpos L; linarith
      exact mul_lt_mul_of_pos_right hpow hC
    intro u v h
    have h0 := congr_arg (fun z : Point2 ↦ z 0) h
    have h1 := congr_arg (fun z : Point2 ↦ z 1) h
    rcases u with _ | ⟨k₁, b₁⟩ <;> rcases v with _ | ⟨k₂, b₂⟩
    · rfl
    · cases b₂ <;> simp only [driftPos, mkPt2_apply_zero, driftX] at h0 <;>
        linarith [hWpos k₂.1]
    · cases b₁ <;> simp only [driftPos, mkPt2_apply_zero, driftX] at h0 <;>
        linarith [hWpos k₁.1]
    · have hk : k₁ = k₂ := by
        have hx : driftX L η' k₁.1 = driftX L η' k₂.1 := by
          cases b₁ <;> cases b₂ <;> simpa [driftPos, mkPt2_apply_zero] using h0
        have hWeq : driftW L η' k₁.1 = driftW L η' k₂.1 := by
          unfold driftX at hx; linarith
        by_contra hne
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · linarith [hWstrict hlt (Nat.le_of_lt_succ k₂.2)]
        · linarith [hWstrict hgt (Nat.le_of_lt_succ k₁.2)]
      subst hk
      cases b₁ <;> cases b₂
      · rfl
      · exfalso
        simp only [driftPos, mkPt2_apply_one] at h1
        have hs : driftSign k₁.1 = 1 ∨ driftSign k₁.1 = -1 := by
          unfold driftSign; split_ifs <;> simp
        have hHp := hHpos k₁.1
        rcases hs with hs | hs <;> rw [hs] at h1 <;> linarith
      · exfalso
        simp only [driftPos, mkPt2_apply_one] at h1
        have hs : driftSign k₁.1 = 1 ∨ driftSign k₁.1 = -1 := by
          unfold driftSign; split_ifs <;> simp
        have hHp := hHpos k₁.1
        rcases hs with hs | hs <;> rw [hs] at h1 <;> linarith
      · rfl

private theorem driftGraph_connected (L : ℕ) {η' : ℝ} (hη' : 0 < η') :
    (driftGraph L hη').graph.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  have hto_s : ∀ w : DriftVert L, (driftGraph L hη').graph.Reachable w none := by
    intro w
    rcases w with _ | ⟨k, b⟩
    · exact SimpleGraph.Reachable.refl none
    · cases b
      · exact SimpleGraph.Adj.reachable (show (driftGraph L hη').graph.Adj (some (k, false)) none
          from trivial)
      · exact (SimpleGraph.Adj.reachable (show (driftGraph L hη').graph.Adj (some (k, true))
            (some (k, false)) from rfl)).trans
          (SimpleGraph.Adj.reachable (show (driftGraph L hη').graph.Adj (some (k, false)) none
            from trivial))
  exact (hto_s u).trans (hto_s v).symm

/-- Every finite connected geometric graph (with injective vertex positions) is a `t`-spanner for
some `t ≥ 1`. -/
private theorem exists_isSpanner_of_connected {V : Type*} [Finite V] (P : GeometricGraph V)
    (hconn : P.graph.Connected) : ∃ t : ℝ, 1 ≤ t ∧ P.IsSpanner t := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let pairs := (Finset.univ : Finset (V × V)).filter fun uv ↦ uv.1 ≠ uv.2
  by_cases hne : pairs.Nonempty
  · have hmin_pos : ∀ uv ∈ pairs, 0 < dist (P.pos uv.1) (P.pos uv.2) := fun uv huv ↦
      dist_pos.mpr fun h ↦ (Finset.mem_filter.mp huv).2 (P.pos_injective h)
    obtain ⟨uv₀, huv₀, hmin⟩ :=
      Finset.exists_min_image pairs (fun uv ↦ dist (P.pos uv.1) (P.pos uv.2)) hne
    set dmin := dist (P.pos uv₀.1) (P.pos uv₀.2)
    have hdmin_pos : 0 < dmin := hmin_pos uv₀ huv₀
    have hex_w : ∀ u v : V, ∃ w : P.graph.Walk u v, True := fun u v ↦ by
      obtain ⟨w⟩ := hconn u v; exact ⟨w, trivial⟩
    choose wf _ using hex_w
    let diam : ℝ := Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨uv₀⟩)
      fun uv : V × V ↦ P.walkLength (wf uv.1 uv.2)
    have hdiam_nn : 0 ≤ diam := by
      have hle := Finset.le_sup' (f := fun uv : V × V ↦ P.walkLength (wf uv.1 uv.2))
        (Finset.mem_univ uv₀)
      linarith [P.walkLength_nonneg (wf uv₀.1 uv₀.2)]
    set t := max 1 (diam / dmin)
    refine ⟨t, le_max_left _ _, ?_⟩
    rw [GeometricGraph.isSpanner_iff]
    intro u v
    by_cases huv : u = v
    · subst huv
      exact ⟨SimpleGraph.Walk.nil, by simp [GeometricGraph.walkLength_nil]⟩
    · have hmem : (u, v) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩
      have hd_ge : dmin ≤ dist (P.pos u) (P.pos v) := hmin (u, v) hmem
      have hwl_le : P.walkLength (wf u v) ≤ diam :=
        Finset.le_sup' (f := fun uv : V × V ↦ P.walkLength (wf uv.1 uv.2)) (Finset.mem_univ (u, v))
      have hbound : P.walkLength (wf u v) ≤ t * dist (P.pos u) (P.pos v) := by
        have h1 : diam / dmin ≤ t := le_max_right _ _
        have h2 : diam ≤ t * dmin := (div_le_iff₀ hdmin_pos).mp h1
        have ht0 : 0 ≤ t := le_trans (by norm_num) (le_max_left _ _)
        nlinarith
      exact ⟨wf u v, hbound⟩
  · refine ⟨1, le_rfl, ?_⟩
    rw [GeometricGraph.isSpanner_iff]
    intro u v
    have huv : u = v := by
      by_contra hne'
      exact hne ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne'⟩⟩
    subst huv
    exact ⟨SimpleGraph.Walk.nil, by simp [GeometricGraph.walkLength_nil]⟩

/-- **Case-2 Refutation of snapped-grid step-by-step reporting consistency (`main.tex:726-743`)**:
For every snapping tolerance `η > 0` and every target distortion bound `M : ℝ`, there exists a
connected low-density lanky spanner geometric graph `P` on `DriftVert L` with query segment `p q`,
true optimal distance `minWalkFrechet P b_0 s (segmentCurve p q) = 1`, and per-step snapped query
points `g_k` within distance `η` of `p_k ∈ pq`, such that:
1. At every step `k < L`, EVERY optimal walk from `b_k` to `s` for the snapped suffix segment
   `g_k q` must step first to `b_{k+1}` (its first edge is uniquely forced to be `b_k → b_{k+1}`).
2. Consequently, any reported walk `π_rep` following the forced steps to `b_L` has true Fréchet
   distance `> M` to `p q`, refuting the claim that snapped-grid step-by-step reporting preserves
   a `(1 + ε)`-approximation. -/
theorem reporting_snapped_grid_drift {η : ℝ} (hη : 0 < η) (M : ℝ) :
    ∃ (L : ℕ) (P : GeometricGraph (DriftVert L)) (lam : ℕ) (t : ℝ)
      (p q : Point2) (g : Fin (L + 1) → Point2) (p_on : Fin (L + 1) → unitInterval),
      P.graph.Connected ∧ P.IsLowDensity lam ∧ P.IsLanky lam ∧ 1 ≤ t ∧ P.IsSpanner t ∧
      minWalkFrechet P (some (⟨0, Nat.succ_pos L⟩, true)) none (segmentCurve p q) =
        ((1 : ℝ) : WithTop ℝ) ∧
      (∀ k : Fin (L + 1), dist (g k) (segmentCurve p q (p_on k)) ≤ η) ∧
      (∀ (k : Fin (L + 1)) (hk : k.1 < L),
        ∀ (w : DriftVert L) (hadj : P.graph.Adj (some (k, true)) w)
          (π_rest : P.graph.Walk w none),
          minWalkFrechet P (some (k, true)) none (segmentCurve (g k) q) =
            (frechetDist (PolygonalCurve.ofWalk P (SimpleGraph.Walk.cons hadj π_rest)).eval
              (segmentCurve (g k) q) : WithTop ℝ) →
          w = some (⟨k.1 + 1, Nat.succ_lt_succ hk⟩, true)) ∧
      (∀ π_rep : P.graph.Walk (some (⟨0, Nat.succ_pos L⟩, true)) none,
        some (⟨L, Nat.lt_succ_self L⟩, true) ∈ π_rep.support →
        M < frechetDist (PolygonalCurve.ofWalk P π_rep).eval (segmentCurve p q)) := by
  set η' : ℝ := min η 1
  have hη'_pos : 0 < η' := lt_min hη (by norm_num)
  have hη'_le_η : η' ≤ η := min_le_left η 1
  have hη'_le1 : η' ≤ 1 := min_le_right η 1
  set L : ℕ := Nat.ceil (8 * max M 1 / η') + 1
  let P := driftGraph L hη'_pos
  have hconn : P.graph.Connected := driftGraph_connected L hη'_pos
  obtain ⟨t, ht1, hspan⟩ := exists_isSpanner_of_connected P hconn
  let lam := P.graph.edgeSet.ncard
  let p : Point2 := mkPt2 0 0
  let q : Point2 := mkPt2 (driftW L η' 0) 0
  let g : Fin (L + 1) → Point2 := fun k ↦ mkPt2 (driftX L η' k.1) (driftSign k.1 * η')
  have hH_ge1 : ∀ k : ℕ, 1 ≤ driftH η' k := fun k ↦ by
    unfold driftH; linarith [mul_nonneg (Nat.cast_nonneg k) (show 0 ≤ η' / 8 by positivity)]
  have hH_mono : ∀ {a b : ℕ}, a ≤ b → driftH η' a ≤ driftH η' b := by
    intro a b hab
    unfold driftH
    have : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
    nlinarith
  have hW_pos : ∀ k : ℕ, 0 < driftW L η' k := fun k ↦ by
    unfold driftW; have := hH_ge1 L; positivity
  have hW_ge_10H : ∀ {k : ℕ}, k ≤ L → 10 * driftH η' k ≤ driftW L η' k := by
    intro k hk
    unfold driftW
    have hpow : (1 : ℝ) ≤ (4 : ℝ) ^ (L - k) := one_le_pow₀ (by norm_num)
    have hHL := hH_mono hk
    have hH1 := hH_ge1 k
    nlinarith
  have hW_step : ∀ {k : ℕ}, k < L → driftW L η' k = 4 * driftW L η' (k + 1) := by
    intro k hk
    unfold driftW
    have hsub : L - k = (L - (k + 1)) + 1 := by omega
    rw [hsub, pow_succ']; ring
  let p_on : Fin (L + 1) → unitInterval := fun k ↦
    ⟨driftX L η' k.1 / driftW L η' 0, by
      have hW0 : 0 < driftW L η' 0 := hW_pos 0
      have hWk : 0 < driftW L η' k.1 := hW_pos k.1
      have hWle : driftW L η' k.1 ≤ driftW L η' 0 := by
        unfold driftW
        have hpow : (4 : ℝ) ^ (L - k.1) ≤ (4 : ℝ) ^ (L - 0) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have hC : 0 < 10 * driftH η' L := by have := hH_ge1 L; linarith
        exact mul_le_mul_of_nonneg_right hpow hC.le
      constructor
      · exact div_nonneg (by unfold driftX; linarith) hW0.le
      · exact (div_le_one hW0).mpr (by unfold driftX; linarith)⟩
  refine ⟨L, P, lam, t, p, q, g, p_on, hconn,
    isLowDensity_of_card_edges_le P le_rfl,
    isLanky_of_card_edges_le P le_rfl, ht1, hspan, ?_, ?_, ?_, ?_⟩
  · -- True optimal Fréchet distance from `b_0` to `s` for `p q` is `1`
    have hx0 : driftX L η' 0 = 0 := by unfold driftX; ring
    have hs0 : driftSign 0 = 1 := by simp [driftSign]
    have hh0 : driftH η' 0 = 1 := by simp [driftH]
    have hdb0p : dist (P.pos (some (⟨0, Nat.succ_pos L⟩, true))) p = 1 := by
      change dist (mkPt2 (driftX L η' 0) (driftSign 0 * driftH η' 0)) (mkPt2 0 0) = 1
      rw [hx0, hs0, hh0, one_mul, dist_mkPt2_same_x]; norm_num
    have hdsq : dist (P.pos none) q = 0 := by
      change dist (mkPt2 (driftW L η' 0) 0) (mkPt2 (driftW L η' 0) 0) = 0; exact dist_self _
    have h1_le : ∀ w : P.graph.Walk (some (⟨0, Nat.succ_pos L⟩, true)) none,
        (1 : ℝ) ≤ frechetDist (PolygonalCurve.ofWalk P w).eval (segmentCurve p q) := by
      intro w
      have h0 := frechetDist_endpoints_le_left
        (PolygonalCurve.continuous_eval (PolygonalCurve.ofWalk P w)) (continuous_segmentCurve p q)
      rw [ofWalk_eval_zero, segmentCurve_zero] at h0
      linarith
    let π_esc0 : P.graph.Walk (some (⟨0, Nat.succ_pos L⟩, true)) none :=
      SimpleGraph.Walk.cons (show P.graph.Adj (some (⟨0, Nat.succ_pos L⟩, true))
          (some (⟨0, Nat.succ_pos L⟩, false)) from rfl)
        (SimpleGraph.Walk.cons (show P.graph.Adj (some (⟨0, Nat.succ_pos L⟩, false)) none from
          trivial) SimpleGraph.Walk.nil)
    have hle1 : frechetDist (PolygonalCurve.ofWalk P π_esc0).eval (segmentCurve p q) ≤ 1 := by
      rw [frechetDist_walk_segment_le_iff]
      refine ⟨by linarith, by linarith, ?_⟩
      let τ : Fin (π_esc0.length + 1) → unitInterval := fun i ↦
        match i.1 with
        | 0 => ⟨0, by norm_num, by norm_num⟩
        | 1 => ⟨0, by norm_num, by norm_num⟩
        | _ => ⟨1, by norm_num, by norm_num⟩
      refine ⟨τ, ?_, ?_⟩
      · intro i j hij
        rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
        have hi3 : i < 3 := hi
        have hj3 : j < 3 := hj
        have hij' : i ≤ j := hij
        change (τ ⟨i, hi⟩ : ℝ) ≤ (τ ⟨j, hj⟩ : ℝ)
        interval_cases i <;> interval_cases j <;> dsimp only [τ] <;> norm_num
      · intro i
        rcases i with ⟨i, hi⟩
        have hi3 : i < 3 := hi
        interval_cases i
        · change dist (P.pos (some (⟨0, Nat.succ_pos L⟩, true)))
            (segmentCurve p q ⟨0, by norm_num, by norm_num⟩) ≤ 1
          rw [show segmentCurve p q ⟨0, by norm_num, by norm_num⟩ = p from segmentCurve_zero p q,
            hdb0p]
        · change dist (mkPt2 (driftX L η' 0) (-driftSign 0 * driftH η' 0))
            (segmentCurve p q ⟨0, by norm_num, by norm_num⟩) ≤ 1
          rw [show segmentCurve p q ⟨0, by norm_num, by norm_num⟩ = p from segmentCurve_zero p q,
            hx0, hs0, hh0, neg_mul, one_mul, dist_mkPt2_same_x]; norm_num
        · change dist (P.pos none) (segmentCurve p q ⟨1, by norm_num, by norm_num⟩) ≤ 1
          rw [show segmentCurve p q ⟨1, by norm_num, by norm_num⟩ = q from segmentCurve_one p q,
            hdsq]; norm_num
    apply le_antisymm
    · exact le_trans (minWalkFrechet_le P π_esc0 _) (WithTop.coe_le_coe.mpr hle1)
    · exact le_minWalkFrechet P (segmentCurve p q) fun w ↦ h1_le w
  · -- Each snapped point `g k` is within `η` of `segmentCurve p q (p_on k)`
    intro k
    have hpt : segmentCurve p q (p_on k) = mkPt2 (driftX L η' k.1) 0 := by
      have hc := segmentCurve_mkPt2_coord 0 0 (driftW L η' 0) 0 (p_on k)
      have hW0 : driftW L η' 0 ≠ 0 := (hW_pos 0).ne'
      refine point2_ext ?_ ?_
      · rw [hc.1, mkPt2_apply_zero]
        simp only [p_on, mul_zero, zero_add]
        exact div_mul_cancel₀ _ hW0
      · rw [hc.2, mkPt2_apply_one]; ring
    rw [hpt]
    change dist (mkPt2 (driftX L η' k.1) (driftSign k.1 * η')) (mkPt2 (driftX L η' k.1) 0) ≤ η
    rw [dist_mkPt2_same_x, sub_zero, abs_mul, abs_driftSign, one_mul, abs_of_pos hη'_pos]
    exact hη'_le_η
  · -- At every `k < L`, every optimal walk `b_k ↝ s` for `g_k q` steps first to `b_{k+1}`
    intro k hk w hadj π_rest hopt
    set k1 : Fin (L + 1) := ⟨k.1 + 1, Nat.succ_lt_succ hk⟩
    have hHk_ge1 : 1 ≤ driftH η' k.1 := hH_ge1 k.1
    have hWk_ge : 10 * driftH η' k.1 ≤ driftW L η' k.1 := hW_ge_10H (Nat.le_of_lt hk)
    have hWstep : driftW L η' k.1 = 4 * driftW L η' (k.1 + 1) := hW_step hk
    let π_go : P.graph.Walk (some (k, true)) none :=
      SimpleGraph.Walk.cons (show P.graph.Adj (some (k, true)) (some (k1, true)) from Or.inl rfl)
        (SimpleGraph.Walk.cons (show P.graph.Adj (some (k1, true)) (some (k1, false)) from rfl)
          (SimpleGraph.Walk.cons (show P.graph.Adj (some (k1, false)) none from trivial)
            SimpleGraph.Walk.nil))
    have hdbkgk : dist (P.pos (some (k, true))) (g k) ≤ driftH η' k.1 + 3 * η' / 8 := by
      change dist (mkPt2 (driftX L η' k.1) (driftSign k.1 * driftH η' k.1))
        (mkPt2 (driftX L η' k.1) (driftSign k.1 * η')) ≤ _
      rw [dist_mkPt2_same_x, ← mul_sub, abs_mul, abs_driftSign, one_mul,
        abs_of_nonneg (by linarith)]
      linarith
    have hdsq : dist (P.pos none) q ≤ driftH η' k.1 + 3 * η' / 8 := by
      change dist (mkPt2 (driftW L η' 0) 0) (mkPt2 (driftW L η' 0) 0) ≤ _
      rw [dist_self]; linarith
    have hgo_le : frechetDist (PolygonalCurve.ofWalk P π_go).eval (segmentCurve (g k) q) ≤
        driftH η' k.1 + 3 * η' / 8 := by
      rw [frechetDist_walk_segment_le_iff]
      refine ⟨hdbkgk, hdsq, ?_⟩
      let τ : Fin (π_go.length + 1) → unitInterval := fun i ↦
        match i.1 with
        | 0 => ⟨0, by norm_num, by norm_num⟩
        | 1 => ⟨3 / 4, by norm_num, by norm_num⟩
        | 2 => ⟨3 / 4, by norm_num, by norm_num⟩
        | _ => ⟨1, by norm_num, by norm_num⟩
      have h34 : segmentCurve (g k) q ⟨3 / 4, by norm_num, by norm_num⟩ =
          mkPt2 (driftX L η' k1.1) (driftSign k.1 * (η' / 4)) := by
        have hc := segmentCurve_mkPt2_coord (driftX L η' k.1) (driftSign k.1 * η')
          (driftW L η' 0) 0 ⟨3 / 4, by norm_num, by norm_num⟩
        refine point2_ext ?_ ?_
        · rw [hc.1, mkPt2_apply_zero]
          change (1 - (3 / 4 : ℝ)) * driftX L η' k.1 + (3 / 4 : ℝ) * driftW L η' 0 =
            driftX L η' (k.1 + 1)
          unfold driftX; linarith
        · rw [hc.2, mkPt2_apply_one]; ring
      have hHsucc : driftH η' k1.1 = driftH η' k.1 + η' / 8 := by
        change driftH η' (k.1 + 1) = driftH η' k.1 + η' / 8
        unfold driftH; push_cast; ring
      have hSsucc : driftSign k1.1 = -driftSign k.1 := driftSign_succ k.1
      refine ⟨τ, ?_, ?_⟩
      · intro i j hij
        rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
        have hi4 : i < 4 := hi
        have hj4 : j < 4 := hj
        have hij' : i ≤ j := hij
        change (τ ⟨i, hi⟩ : ℝ) ≤ (τ ⟨j, hj⟩ : ℝ)
        interval_cases i <;> interval_cases j <;> dsimp only [τ] <;> norm_num
      · intro i
        rcases i with ⟨i, hi⟩
        have hi4 : i < 4 := hi
        interval_cases i
        · change dist (P.pos (some (k, true)))
            (segmentCurve (g k) q ⟨0, by norm_num, by norm_num⟩) ≤ driftH η' k.1 + 3 * η' / 8
          rw [show segmentCurve (g k) q ⟨0, by norm_num, by norm_num⟩ = g k from
            segmentCurve_zero (g k) q]
          exact hdbkgk
        · change dist (mkPt2 (driftX L η' k1.1) (driftSign k1.1 * driftH η' k1.1))
            (segmentCurve (g k) q ⟨3 / 4, by norm_num, by norm_num⟩) ≤ driftH η' k.1 + 3 * η' / 8
          rw [h34, dist_mkPt2_same_x, hSsucc, hHsucc]
          have hfac : -driftSign k.1 * (driftH η' k.1 + η' / 8) - driftSign k.1 * (η' / 4) =
              -(driftSign k.1 * (driftH η' k.1 + 3 * η' / 8)) := by ring
          rw [hfac, abs_neg, abs_mul, abs_driftSign, one_mul, abs_of_pos (by linarith)]
        · change dist (mkPt2 (driftX L η' k1.1) (-driftSign k1.1 * driftH η' k1.1))
            (segmentCurve (g k) q ⟨3 / 4, by norm_num, by norm_num⟩) ≤ driftH η' k.1 + 3 * η' / 8
          rw [h34, dist_mkPt2_same_x, hSsucc, neg_neg, hHsucc]
          have hfac : driftSign k.1 * (driftH η' k.1 + η' / 8) - driftSign k.1 * (η' / 4) =
              driftSign k.1 * (driftH η' k.1 - η' / 8) := by ring
          rw [hfac, abs_mul, abs_driftSign, one_mul, abs_of_pos (by linarith)]
          linarith
        · change dist (P.pos none)
            (segmentCurve (g k) q ⟨1, by norm_num, by norm_num⟩) ≤ driftH η' k.1 + 3 * η' / 8
          rw [show segmentCurve (g k) q ⟨1, by norm_num, by norm_num⟩ = q from
            segmentCurve_one (g k) q]
          exact hdsq
    have hopt_le : frechetDist (PolygonalCurve.ofWalk P (SimpleGraph.Walk.cons hadj π_rest)).eval
        (segmentCurve (g k) q) ≤ driftH η' k.1 + 3 * η' / 8 := by
      have h1 := minWalkFrechet_le P π_go (segmentCurve (g k) q)
      rw [hopt, WithTop.coe_le_coe] at h1
      linarith
    rcases w with _ | ⟨k₂, b₂⟩
    · exact absurd hadj id
    · cases b₂
      · have hk2 : k = k₂ := hadj
        subst hk2
        have hge : driftH η' k.1 + η' / 2 ≤
            frechetDist (PolygonalCurve.ofWalk P (SimpleGraph.Walk.cons hadj π_rest)).eval
              (segmentCurve (g k) q) := by
          refine le_frechetDist_ofWalk_of_mem_support P (w := some (k, false))
            (SimpleGraph.Walk.cons hadj π_rest) (by simp) (g k) q fun t ↦ ?_
          have hc := segmentCurve_mkPt2_coord (driftX L η' k.1) (driftSign k.1 * η')
            (driftW L η' 0) 0 t
          by_cases ht : (t : ℝ) ≤ 1 / 2
          · have h1 := abs_sub_le_dist_point2 (P.pos (some (k, false))) (segmentCurve (g k) q t) 1
            have hpy : P.pos (some (k, false)) 1 = -driftSign k.1 * driftH η' k.1 := by
              simp [P, driftGraph, driftPos, mkPt2_apply_one]
            have hqy : segmentCurve (g k) q t 1 = (1 - (t : ℝ)) * (driftSign k.1 * η') := by
              have := hc.2; linarith
            rw [hpy, hqy] at h1
            have hfac : -driftSign k.1 * driftH η' k.1 - (1 - (t : ℝ)) * (driftSign k.1 * η') =
                -(driftSign k.1 * (driftH η' k.1 + (1 - (t : ℝ)) * η')) := by ring
            rw [hfac, abs_neg, abs_mul, abs_driftSign, one_mul,
              abs_of_pos (by nlinarith)] at h1
            nlinarith
          · push Not at ht
            have h1 := abs_sub_le_dist_point2 (P.pos (some (k, false))) (segmentCurve (g k) q t) 0
            have hpx : P.pos (some (k, false)) 0 = driftX L η' k.1 := by
              simp [P, driftGraph, driftPos, mkPt2_apply_zero]
            have hqx : segmentCurve (g k) q t 0 = driftX L η' k.1 + (t : ℝ) * driftW L η' k.1 := by
              rw [show segmentCurve (g k) q t 0 =
                (1 - (t : ℝ)) * driftX L η' k.1 + (t : ℝ) * driftW L η' 0 from hc.1]
              unfold driftX; ring
            rw [hpx, hqx] at h1
            have hsub : driftX L η' k.1 - (driftX L η' k.1 + (t : ℝ) * driftW L η' k.1) =
                -((t : ℝ) * driftW L η' k.1) := by ring
            rw [hsub, abs_neg, abs_of_pos (by nlinarith)] at h1
            nlinarith
        linarith
      · rcases show k.1 + 1 = k₂.1 ∨ k₂.1 + 1 = k.1 from hadj with hnext | hprev
        · exact congrArg (fun x ↦ some (x, true)) (Fin.ext hnext.symm)
        · exfalso
          have hWprev : driftW L η' k₂.1 = 4 * driftW L η' k.1 := by
            have := hW_step (show k₂.1 < L by omega)
            rwa [hprev] at this
          have hge : driftH η' k.1 + η' / 2 ≤
              frechetDist (PolygonalCurve.ofWalk P (SimpleGraph.Walk.cons hadj π_rest)).eval
                (segmentCurve (g k) q) := by
            refine le_frechetDist_ofWalk_of_mem_support P (w := some (k₂, true))
              (SimpleGraph.Walk.cons hadj π_rest) (by simp) (g k) q fun t ↦ ?_
            have hc := segmentCurve_mkPt2_coord (driftX L η' k.1) (driftSign k.1 * η')
              (driftW L η' 0) 0 t
            have h1 := abs_sub_le_dist_point2 (P.pos (some (k₂, true))) (segmentCurve (g k) q t) 0
            have hpx : P.pos (some (k₂, true)) 0 = driftX L η' k₂.1 := by
              simp [P, driftGraph, driftPos, mkPt2_apply_zero]
            have hqx : segmentCurve (g k) q t 0 = driftX L η' k.1 + (t : ℝ) * driftW L η' k.1 := by
              rw [show segmentCurve (g k) q t 0 =
                (1 - (t : ℝ)) * driftX L η' k.1 + (t : ℝ) * driftW L η' 0 from hc.1]
              unfold driftX; ring
            rw [hpx, hqx] at h1
            have hdiff : driftX L η' k₂.1 - (driftX L η' k.1 + (t : ℝ) * driftW L η' k.1) =
                -((3 + (t : ℝ)) * driftW L η' k.1) := by
              unfold driftX; linarith
            rw [hdiff, abs_neg, abs_of_pos (by nlinarith [t.2.1])] at h1
            nlinarith [t.2.1]
          linarith
  · -- Any reported walk visiting `b_L` has true Fréchet distance `> M` to `p q`
    intro π_rep hmem
    have hge :
        driftH η' L ≤ frechetDist (PolygonalCurve.ofWalk P π_rep).eval (segmentCurve p q) := by
      refine le_frechetDist_ofWalk_of_mem_support P π_rep hmem p q fun t ↦ ?_
      have hc := segmentCurve_mkPt2_coord 0 0 (driftW L η' 0) 0 t
      have h1 := abs_sub_le_dist_point2 (P.pos (some (⟨L, Nat.lt_succ_self L⟩, true)))
        (segmentCurve p q t) 1
      have hpy : P.pos (some (⟨L, Nat.lt_succ_self L⟩, true)) 1 = driftSign L * driftH η' L := by
        simp [P, driftGraph, driftPos, mkPt2_apply_one]
      have hqy : segmentCurve p q t 1 = 0 := by have := hc.2; linarith
      rw [hpy, hqy, sub_zero, abs_mul, abs_driftSign, one_mul,
        abs_of_pos (by linarith [hH_ge1 L])] at h1
      exact h1
    have hLgt : M < driftH η' L := by
      unfold driftH
      have hceil : 8 * max M 1 / η' ≤ (Nat.ceil (8 * max M 1 / η') : ℝ) := Nat.le_ceil _
      have hLR : (Nat.ceil (8 * max M 1 / η') : ℝ) + 1 = (L : ℝ) := by
        simp only [L, Nat.cast_add, Nat.cast_one]
      have hmul : 8 * max M 1 ≤ (L : ℝ) * η' := by
        have h1 : 8 * max M 1 / η' ≤ (L : ℝ) := by linarith
        exact (div_le_iff₀ hη'_pos).mp h1
      have hM : M ≤ max M 1 := le_max_left M 1
      linarith
    linarith

end Papers.arxiv_2407_19304
