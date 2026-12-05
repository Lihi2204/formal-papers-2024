module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Prabhu, D. Sagaya Rani Jeba, Paul
   Manuel, Akbar Davoodi, "Metric Dimension of Villarceau Grids", arXiv:2410.08662,
   https://arxiv.org/abs/2410.08662. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.MetricDimensionTwo
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2410_08662.Defs

import Mathlib.Tactic.FinCases

/-!
# Metric Dimension Lower Bounds for Villarceau Grids

This module formalizes Section 3 (lower-bound results) of Prabhu, Jeba, Manuel, and Davoodi,
*"Metric Dimension of Villarceau Grids"* (`arXiv:2410.08662`), establishing that
$\dim(VG^1_{1,1}) = 2$ while $\dim(VG^1_{m,n}) > 2$ for all $1 \le m \le n$ with $n \ge 2$ and
$\dim(VG^2_{m,n}) > 2$ for all $1 \le m < n$:

1. **Khuller--Raghavachari--Rosenfeld specialization**: `thm1_vg1_two_basis_spec` and
   `thm1_vg2_two_basis_spec` specialize `SimpleGraph.Connected.isMetricBasis_pair_spec` to
   `vg1Graph m n` ($1 \le m \le n$) and `vg2Graph m n` ($1 \le m < n$).
2. **Base case $VG^1_{1,1} \cong C_4$**: `vg1GraphOneOneIsoCycleFour` constructs an explicit graph
   isomorphism `vg1Graph 1 1 ≃g cycleGraph 4`, yielding `metricDim_vg1Graph_one_one`
   (`(vg1Graph 1 1).metricDim = 2`).
3. **Unique-shortest-walk and metric-generator classification on box-parity graphs**:
   `boxParity_unique_shortest_walk_cases` classifies all pairs of distinct vertices admitting a
   unique shortest walk in diagonal-step box-parity graphs on $[0, X] \times [0, Y]$
   ($X, Y \ge 2$ even), `boxParity_boundary_of_degree_le_three` shows that vertices of degree at
   most $3$ lie on the bounding-box boundary, and `boxParity_not_isMetricGenerator_pair` rules
   out all two-element metric generators whenever $X \ge 4$, $Y \ge 4$, or the parity class is
   even.
4. **Main lower-bound lemmas**: `vg1Graph_not_isMetricGenerator_pair`,
   `two_lt_metricDim_vg1Graph`, `lemma2_vg1_metricDim_gt_two`, `lemma3_vg1_metricDim_gt_two`,
   `vg2Graph_not_isMetricGenerator_pair`, `two_lt_metricDim_vg2Graph`, and
   `lemma7_vg2_metricDim_gt_two`.

## Main declarations

* `Papers.arxiv_2410_08662.thm1_vg1_two_basis_spec`,
  `Papers.arxiv_2410_08662.thm1_vg2_two_basis_spec`.
* `Papers.arxiv_2410_08662.vg1GraphOneOneIsoCycleFour`,
  `Papers.arxiv_2410_08662.metricDim_vg1Graph_one_one`.
* `Papers.arxiv_2410_08662.boxParity_unique_shortest_walk_cases`,
  `Papers.arxiv_2410_08662.boxParity_boundary_of_degree_le_three`,
  `Papers.arxiv_2410_08662.boxParity_not_isMetricGenerator_pair`.
* `Papers.arxiv_2410_08662.vg1Graph_not_isMetricGenerator_pair`,
  `Papers.arxiv_2410_08662.two_lt_metricDim_vg1Graph`,
  `Papers.arxiv_2410_08662.lemma2_vg1_metricDim_gt_two`,
  `Papers.arxiv_2410_08662.lemma3_vg1_metricDim_gt_two`.
* `Papers.arxiv_2410_08662.vg2Graph_not_isMetricGenerator_pair`,
  `Papers.arxiv_2410_08662.two_lt_metricDim_vg2Graph`,
  `Papers.arxiv_2410_08662.lemma7_vg2_metricDim_gt_two`.

## Source correspondence

* `MDVG22.tex`, Section 3:
  * Theorem 1: `thm1_vg1_two_basis_spec`, `thm1_vg2_two_basis_spec`.
  * Isomorphism $VG^1_{1,1} \cong C_4$: `vg1GraphOneOneIsoCycleFour`, `metricDim_vg1Graph_one_one`.
  * Lemma 2: `lemma2_vg1_metricDim_gt_two`
    (via `vg1Graph_not_isMetricGenerator_pair` and `two_lt_metricDim_vg1Graph`).
  * Lemma 3: `lemma3_vg1_metricDim_gt_two`.
  * Lemma 7: `lemma7_vg2_metricDim_gt_two`
    (via `vg2Graph_not_isMetricGenerator_pair` and `two_lt_metricDim_vg2Graph`).

## Formalization Notes

* In the proof of Lemma 2 of `MDVG22.tex`, Cases 2.3 and 3.3 reference the
  comparison vertices $(2n - 2m - 3, 2m)$ and $(2n - 2m - 3, 0)$, respectively, whose first
  coordinate $2n - 2m - 3$ evaluates to $-1 < 0$ when $n = m + 1$. The lemma statement
  $\dim(VG^1_{m,n}) > 2$ remains unconditionally true for all $1 \le m$, $2 \le n \le 2m + 1$
  with $m \neq n$; the unified proof here avoids negative coordinates by reflecting to the
  opposite side of the bounding box when $x_0 + 3 > X$.
-/

@[expose] public section

namespace Papers.arxiv_2410_08662

/-! ### 1. Theorem 1 Specialization to Villarceau Grids -/

section TheoremOneSpec

/-- Specialization of the Khuller--Raghavachari--Rosenfeld two-basis structural theorem to
`vg1Graph m n` for $1 \le m \le n$: any metric basis `{s, t}` satisfies `degree s ≤ 3`,
`degree t ≤ 3`, uniqueness of the shortest `(s, t)`-path and shortest `(s, t)`-walk, and
`degree v ≤ 5` for every internal vertex `v` on that shortest walk. -/
theorem thm1_vg1_two_basis_spec {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    {s t : VG1Vertex m n}
    (hbasis : (vg1Graph m n).IsMetricBasis ({s, t} : Set (VG1Vertex m n))) :
    ((vg1Graph m n).degree s ≤ 3 ∧ (vg1Graph m n).degree t ≤ 3) ∧
      (∃! p : (vg1Graph m n).Walk s t, p.IsPath ∧ p.length = (vg1Graph m n).dist s t) ∧
      (∃! p : (vg1Graph m n).Walk s t, p.length = (vg1Graph m n).dist s t) ∧
      (∀ {p : (vg1Graph m n).Walk s t}, p.length = (vg1Graph m n).dist s t →
        ∀ {v : VG1Vertex m n}, v ∈ p.support → v ≠ s → v ≠ t →
          (vg1Graph m n).degree v ≤ 5) := by
  have hconn := connected_vg1Graph hm hmn
  rcases PaperLib.SimpleGraph.Connected.isMetricBasis_pair_spec hconn hbasis with
    ⟨hdeg, hwalk, hint⟩
  exact ⟨hdeg,
    PaperLib.SimpleGraph.Connected.existsUnique_path_length_eq_dist_of_isMetricGenerator_pair
      hconn hbasis.2.1,
    hwalk, hint⟩

/-- Specialization of the Khuller--Raghavachari--Rosenfeld two-basis structural theorem to
`vg2Graph m n` for $1 \le m < n$: any metric basis `{s, t}` satisfies `degree s ≤ 3`,
`degree t ≤ 3`, uniqueness of the shortest `(s, t)`-path and shortest `(s, t)`-walk, and
`degree v ≤ 5` for every internal vertex `v` on that shortest walk. -/
theorem thm1_vg2_two_basis_spec {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    {s t : VG2Vertex m n}
    (hbasis : (vg2Graph m n).IsMetricBasis ({s, t} : Set (VG2Vertex m n))) :
    ((vg2Graph m n).degree s ≤ 3 ∧ (vg2Graph m n).degree t ≤ 3) ∧
      (∃! p : (vg2Graph m n).Walk s t, p.IsPath ∧ p.length = (vg2Graph m n).dist s t) ∧
      (∃! p : (vg2Graph m n).Walk s t, p.length = (vg2Graph m n).dist s t) ∧
      (∀ {p : (vg2Graph m n).Walk s t}, p.length = (vg2Graph m n).dist s t →
        ∀ {v : VG2Vertex m n}, v ∈ p.support → v ≠ s → v ≠ t →
          (vg2Graph m n).degree v ≤ 5) := by
  have hconn := connected_vg2Graph hm hmn
  rcases PaperLib.SimpleGraph.Connected.isMetricBasis_pair_spec hconn hbasis with
    ⟨hdeg, hwalk, hint⟩
  exact ⟨hdeg,
    PaperLib.SimpleGraph.Connected.existsUnique_path_length_eq_dist_of_isMetricGenerator_pair
      hconn hbasis.2.1,
    hwalk, hint⟩

end TheoremOneSpec

/-! ### 2. Base Case `VG^1_{1,1} ≃g C_4` and `dim(VG^1_{1,1}) = 2` -/

section BaseCaseOneOne

private def cycleFourToVg1OneOne : Fin 4 → VG1Vertex 1 1
  | 0 => VG1Vertex.mkOfCoords 0 1 (by omega) (by omega) (by omega) (by omega) (by omega)
  | 1 => VG1Vertex.mkOfCoords 1 2 (by omega) (by omega) (by omega) (by omega) (by omega)
  | 2 => VG1Vertex.mkOfCoords 2 1 (by omega) (by omega) (by omega) (by omega) (by omega)
  | 3 => VG1Vertex.mkOfCoords 1 0 (by omega) (by omega) (by omega) (by omega) (by omega)

private lemma cycleFourToVg1OneOne_adj_iff (a b : Fin 4) :
    (vg1Graph 1 1).Adj (cycleFourToVg1OneOne a) (cycleFourToVg1OneOne b) ↔
      (SimpleGraph.cycleGraph 4).Adj a b := by
  fin_cases a <;> fin_cases b <;>
    simp only [vg1Graph_adj, cycleFourToVg1OneOne, SimpleGraph.cycleGraph_adj,
      VG1Vertex.mkOfCoords_fst, VG1Vertex.mkOfCoords_snd] <;>
    decide

/-- Explicit graph isomorphism `vg1Graph 1 1 ≃g SimpleGraph.cycleGraph 4` mapping `(0, 1) ↔ 0`,
`(1, 2) ↔ 1`, `(2, 1) ↔ 2`, and `(1, 0) ↔ 3`. -/
def vg1GraphOneOneIsoCycleFour : vg1Graph 1 1 ≃g SimpleGraph.cycleGraph 4 where
  toFun v :=
    if v.1.1 = 0 then 0
    else if v.1.2 = 2 then 1
    else if v.1.1 = 2 then 2
    else 3
  invFun
    | 0 => VG1Vertex.mkOfCoords 0 1 (by omega) (by omega) (by omega) (by omega) (by omega)
    | 1 => VG1Vertex.mkOfCoords 1 2 (by omega) (by omega) (by omega) (by omega) (by omega)
    | 2 => VG1Vertex.mkOfCoords 2 1 (by omega) (by omega) (by omega) (by omega) (by omega)
    | 3 => VG1Vertex.mkOfCoords 1 0 (by omega) (by omega) (by omega) (by omega) (by omega)
  left_inv v := by
    have hv := (isVG1Vertex_iff 1 1 v.1).mp v.2
    dsimp only
    split_ifs <;> apply VG1Vertex.ext <;> ext <;> simp <;> omega
  right_inv x := by
    fin_cases x <;> simp
  map_rel_iff' {u v} := by
    dsimp only [Equiv.coe_fn_mk]
    set a : Fin 4 :=
      if u.1.1 = 0 then 0 else if u.1.2 = 2 then 1 else if u.1.1 = 2 then 2 else 3
    set b : Fin 4 :=
      if v.1.1 = 0 then 0 else if v.1.2 = 2 then 1 else if v.1.1 = 2 then 2 else 3
    have hu_eq : cycleFourToVg1OneOne a = u := by
      have hu := (isVG1Vertex_iff 1 1 u.1).mp u.2
      dsimp only [a]
      split_ifs <;> apply VG1Vertex.ext <;> ext <;>
        simp [cycleFourToVg1OneOne] <;> omega
    have hv_eq : cycleFourToVg1OneOne b = v := by
      have hv := (isVG1Vertex_iff 1 1 v.1).mp v.2
      dsimp only [b]
      split_ifs <;> apply VG1Vertex.ext <;> ext <;>
        simp [cycleFourToVg1OneOne] <;> omega
    conv_rhs => rw [← hu_eq, ← hv_eq]
    exact (cycleFourToVg1OneOne_adj_iff a b).symm

/-- Exact metric dimension of $VG^1_{1,1}$: `(vg1Graph 1 1).metricDim = 2`. -/
theorem metricDim_vg1Graph_one_one : (vg1Graph 1 1).metricDim = 2 :=
  vg1GraphOneOneIsoCycleFour.metricDim_eq.trans PaperLib.SimpleGraph.metricDim_cycleGraph_four

end BaseCaseOneOne

/-! ### 3. Unique-Shortest-Walk and Two-Generator Classification on Box-Parity Graphs -/

section BoxParityLowerBounds

private lemma not_existsUnique_walk_of_adj_pair {V : Type*} {G : SimpleGraph V}
    (hpre : G.Preconnected) {u v w₁ w₂ : V} {k : ℕ}
    (huniq : ∃! q : G.Walk u v, q.length = G.dist u v)
    (hadj₁ : G.Adj u w₁) (hadj₂ : G.Adj u w₂) (hne : w₁ ≠ w₂)
    (hd₁ : G.dist w₁ v = k) (hd₂ : G.dist w₂ v = k) (hduv : G.dist u v = k + 1) :
    False := by
  obtain ⟨p₁, hp₁⟩ := (hpre w₁ v).exists_walk_length_eq_dist
  obtain ⟨p₂, hp₂⟩ := (hpre w₂ v).exists_walk_length_eq_dist
  let q₁ : G.Walk u v := SimpleGraph.Walk.cons hadj₁ p₁
  let q₂ : G.Walk u v := SimpleGraph.Walk.cons hadj₂ p₂
  have hlen₁ : q₁.length = G.dist u v := by
    simp only [q₁, SimpleGraph.Walk.length_cons, hp₁, hd₁, hduv]
  have hlen₂ : q₂.length = G.dist u v := by
    simp only [q₂, SimpleGraph.Walk.length_cons, hp₂, hd₂, hduv]
  obtain ⟨q, -, hq⟩ := huniq
  have hq₁₂ : q₁ = q₂ := (hq q₁ hlen₁).trans (hq q₂ hlen₂).symm
  have hv₁ : q₁.getVert 1 = q₂.getVert 1 := congrArg (fun p ↦ p.getVert 1) hq₁₂
  simp only [q₁, q₂, SimpleGraph.Walk.getVert_cons_succ, SimpleGraph.Walk.getVert_zero] at hv₁
  exact hne hv₁

private lemma not_existsUnique_walk_of_two_step_pair {V : Type*} {G : SimpleGraph V}
    (hpre : G.Preconnected) {u m v w₁ w₂ : V} {k : ℕ}
    (huniq : ∃! q : G.Walk u v, q.length = G.dist u v)
    (hum : G.Adj u m) (hmw₁ : G.Adj m w₁) (hmw₂ : G.Adj m w₂) (hne : w₁ ≠ w₂)
    (hd₁ : G.dist w₁ v = k) (hd₂ : G.dist w₂ v = k) (hduv : G.dist u v = k + 2) :
    False := by
  obtain ⟨p₁, hp₁⟩ := (hpre w₁ v).exists_walk_length_eq_dist
  obtain ⟨p₂, hp₂⟩ := (hpre w₂ v).exists_walk_length_eq_dist
  let q₁ : G.Walk u v := SimpleGraph.Walk.cons hum (SimpleGraph.Walk.cons hmw₁ p₁)
  let q₂ : G.Walk u v := SimpleGraph.Walk.cons hum (SimpleGraph.Walk.cons hmw₂ p₂)
  have hlen₁ : q₁.length = G.dist u v := by
    simp only [q₁, SimpleGraph.Walk.length_cons, hp₁, hd₁, hduv]
  have hlen₂ : q₂.length = G.dist u v := by
    simp only [q₂, SimpleGraph.Walk.length_cons, hp₂, hd₂, hduv]
  obtain ⟨q, -, hq⟩ := huniq
  have hq₁₂ : q₁ = q₂ := (hq q₁ hlen₁).trans (hq q₂ hlen₂).symm
  have hv₂ : q₁.getVert 2 = q₂.getVert 2 := congrArg (fun p ↦ p.getVert 2) hq₁₂
  simp only [q₁, q₂, SimpleGraph.Walk.getVert_cons_succ, SimpleGraph.Walk.getVert_zero] at hv₂
  exact hne hv₂

private lemma existsUnique_walk_symm {V : Type*} {G : SimpleGraph V} {u v : V}
    (huniq : ∃! q : G.Walk u v, q.length = G.dist u v) :
    ∃! q : G.Walk v u, q.length = G.dist v u := by
  obtain ⟨p, hp, huniq_p⟩ := huniq
  refine ⟨p.reverse, by simp [hp, SimpleGraph.dist_comm], fun q hq ↦ ?_⟩
  have hrev : q.reverse = p :=
    huniq_p q.reverse (by simp [hq, SimpleGraph.dist_comm])
  simpa using congrArg SimpleGraph.Walk.reverse hrev

private lemma boxParity_unique_walk_interior_step {V : Type*} (G : SimpleGraph V)
    (coord : V → ℤ × ℤ) (X Y p : ℤ)
    (hmem : ∀ v : V, 0 ≤ (coord v).1 ∧ (coord v).1 ≤ X ∧
      0 ≤ (coord v).2 ∧ (coord v).2 ≤ Y ∧ ((coord v).1 + (coord v).2) % 2 = p)
    (hstep : ∀ u : V, ∀ q : ℤ × ℤ, 0 ≤ q.1 → q.1 ≤ X → 0 ≤ q.2 → q.2 ≤ Y →
      ((q.1 + q.2) % 2 = p) →
      Int.natAbs ((coord u).1 - q.1) = 1 → Int.natAbs ((coord u).2 - q.2) = 1 →
      ∃ v : V, coord v = q ∧ G.Adj u v)
    (hpre : G.Preconnected)
    (hdist : ∀ a b : V, G.dist a b =
      max (Int.natAbs ((coord a).1 - (coord b).1))
        (Int.natAbs ((coord a).2 - (coord b).2)))
    {u v : V} (huniq : ∃! q : G.Walk u v, q.length = G.dist u v)
    (hx_int : 0 < (coord u).1 ∧ (coord u).1 < X)
    (hdx_lt : Int.natAbs ((coord u).1 - (coord v).1) <
      Int.natAbs ((coord u).2 - (coord v).2)) :
    False := by
  obtain ⟨hx10, hx1X, hy10, hy1Y, hp1⟩ := hmem u
  obtain ⟨hx20, hx2X, hy20, hy2Y, hp2⟩ := hmem v
  set ux := (coord u).1
  set uy := (coord u).2
  set vx := (coord v).1
  set vy := (coord v).2
  set dy := Int.natAbs (uy - vy)
  set sy : ℤ := if uy < vy then 1 else -1
  obtain ⟨w₁, hw₁c, hadj₁⟩ := hstep u (ux - 1, uy + sy)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨w₂, hw₂c, hadj₂⟩ := hstep u (ux + 1, uy + sy)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hw_ne : w₁ ≠ w₂ := fun h ↦ by
    have h1 := congrArg (fun z ↦ (coord z).1) h
    rw [hw₁c, hw₂c] at h1
    omega
  have hd₁ : G.dist w₁ v = dy - 1 := by
    rw [hdist, hw₁c]
    dsimp only
    omega
  have hd₂ : G.dist w₂ v = dy - 1 := by
    rw [hdist, hw₂c]
    dsimp only
    omega
  have hduv : G.dist u v = (dy - 1) + 1 := by
    rw [hdist]
    omega
  exact not_existsUnique_walk_of_adj_pair hpre huniq hadj₁ hadj₂ hw_ne hd₁ hd₂ hduv

private lemma boxParity_unique_walk_dx_lt_dy {V : Type*} (G : SimpleGraph V) (coord : V → ℤ × ℤ)
    (X Y p : ℤ) (hX : 2 ≤ X) (hXeven : X % 2 = 0)
    (hmem : ∀ v : V, 0 ≤ (coord v).1 ∧ (coord v).1 ≤ X ∧
      0 ≤ (coord v).2 ∧ (coord v).2 ≤ Y ∧ ((coord v).1 + (coord v).2) % 2 = p)
    (hstep : ∀ u : V, ∀ q : ℤ × ℤ, 0 ≤ q.1 → q.1 ≤ X → 0 ≤ q.2 → q.2 ≤ Y →
      ((q.1 + q.2) % 2 = p) →
      Int.natAbs ((coord u).1 - q.1) = 1 → Int.natAbs ((coord u).2 - q.2) = 1 →
      ∃ v : V, coord v = q ∧ G.Adj u v)
    (hpre : G.Preconnected)
    (hdist : ∀ a b : V, G.dist a b =
      max (Int.natAbs ((coord a).1 - (coord b).1))
        (Int.natAbs ((coord a).2 - (coord b).2)))
    {u v : V} (huniq : ∃! q : G.Walk u v, q.length = G.dist u v)
    (hdx_lt : Int.natAbs ((coord u).1 - (coord v).1) <
      Int.natAbs ((coord u).2 - (coord v).2)) :
    (coord u).1 = (coord v).1 ∧ ((coord u).1 = 0 ∨ (coord u).1 = X) ∧
      Int.natAbs ((coord u).2 - (coord v).2) = 2 := by
  by_cases hux : 0 < (coord u).1 ∧ (coord u).1 < X
  · exact False.elim
      (boxParity_unique_walk_interior_step G coord X Y p hmem hstep hpre hdist huniq hux hdx_lt)
  · by_cases hvx : 0 < (coord v).1 ∧ (coord v).1 < X
    · have huniq' := existsUnique_walk_symm huniq
      have hdx_lt' : Int.natAbs ((coord v).1 - (coord u).1) <
          Int.natAbs ((coord v).2 - (coord u).2) := by omega
      exact False.elim (boxParity_unique_walk_interior_step G coord X Y p hmem hstep
        hpre hdist huniq' hvx hdx_lt')
    · obtain ⟨hx10, hx1X, hy10, hy1Y, hp1⟩ := hmem u
      obtain ⟨hx20, hx2X, hy20, hy2Y, hp2⟩ := hmem v
      set ux := (coord u).1
      set uy := (coord u).2
      set vx := (coord v).1
      set vy := (coord v).2
      set dy := Int.natAbs (uy - vy)
      by_cases hdy2 : dy = 2
      · exact ⟨by omega, by omega, hdy2⟩
      · exfalso
        have hdy4 : 4 ≤ dy := by omega
        set sy : ℤ := if uy < vy then 1 else -1
        set mx : ℤ := if ux = 0 then 1 else X - 1
        set x₁ : ℤ := if ux = 0 then 0 else X
        set x₂ : ℤ := if ux = 0 then 2 else X - 2
        obtain ⟨m, hmc, hum⟩ := hstep u (mx, uy + sy)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        obtain ⟨w₁, hw₁c, hmw₁⟩ := hstep m (x₁, uy + 2 * sy)
          (by omega) (by omega) (by omega) (by omega) (by omega)
          (by rw [hmc]; dsimp only; omega) (by rw [hmc]; dsimp only; omega)
        obtain ⟨w₂, hw₂c, hmw₂⟩ := hstep m (x₂, uy + 2 * sy)
          (by omega) (by omega) (by omega) (by omega) (by omega)
          (by rw [hmc]; dsimp only; omega) (by rw [hmc]; dsimp only; omega)
        have hw_ne : w₁ ≠ w₂ := fun h ↦ by
          have h1 := congrArg (fun z ↦ (coord z).1) h
          rw [hw₁c, hw₂c] at h1
          omega
        have hd₁ : G.dist w₁ v = dy - 2 := by
          rw [hdist, hw₁c]
          dsimp only
          omega
        have hd₂ : G.dist w₂ v = dy - 2 := by
          rw [hdist, hw₂c]
          dsimp only
          omega
        have hduv : G.dist u v = (dy - 2) + 2 := by
          rw [hdist]
          omega
        exact not_existsUnique_walk_of_two_step_pair hpre huniq hum hmw₁ hmw₂ hw_ne hd₁ hd₂ hduv

/-- Unique-shortest-walk classification on diagonal-step box-parity graphs: if `u` and `v` admit
a unique shortest walk in `G` on $[0, X] \times [0, Y]$ ($X, Y \ge 2$ even), then either `u` and `v`
lie on the same vertical boundary at vertical distance $2$, or on the same horizontal boundary at
horizontal distance $2$, or at equal horizontal and vertical coordinate offsets. -/
theorem boxParity_unique_shortest_walk_cases {V : Type*} (G : SimpleGraph V) (coord : V → ℤ × ℤ)
    (hcoord_inj : Function.Injective coord) (X Y p : ℤ)
    (hX : 2 ≤ X) (hY : 2 ≤ Y) (hXeven : X % 2 = 0) (hYeven : Y % 2 = 0)
    (hmem : ∀ v : V, 0 ≤ (coord v).1 ∧ (coord v).1 ≤ X ∧
      0 ≤ (coord v).2 ∧ (coord v).2 ≤ Y ∧ ((coord v).1 + (coord v).2) % 2 = p)
    (hstep : ∀ u : V, ∀ q : ℤ × ℤ, 0 ≤ q.1 → q.1 ≤ X → 0 ≤ q.2 → q.2 ≤ Y →
      ((q.1 + q.2) % 2 = p) →
      Int.natAbs ((coord u).1 - q.1) = 1 → Int.natAbs ((coord u).2 - q.2) = 1 →
      ∃ v : V, coord v = q ∧ G.Adj u v)
    (hadj : ∀ u v : V, G.Adj u v →
      Int.natAbs ((coord u).1 - (coord v).1) = 1 ∧
        Int.natAbs ((coord u).2 - (coord v).2) = 1)
    {u v : V} (huniq : ∃! q : G.Walk u v, q.length = G.dist u v) :
    ((coord u).1 = (coord v).1 ∧ ((coord u).1 = 0 ∨ (coord u).1 = X) ∧
        Int.natAbs ((coord u).2 - (coord v).2) = 2) ∨
      ((coord u).2 = (coord v).2 ∧ ((coord u).2 = 0 ∨ (coord u).2 = Y) ∧
        Int.natAbs ((coord u).1 - (coord v).1) = 2) ∨
      Int.natAbs ((coord u).1 - (coord v).1) = Int.natAbs ((coord u).2 - (coord v).2) := by
  obtain ⟨hpre, hdist⟩ :=
    boxParity_preconnected_and_dist G coord hcoord_inj X Y p hX hY hmem hstep hadj
  set dx := Int.natAbs ((coord u).1 - (coord v).1)
  set dy := Int.natAbs ((coord u).2 - (coord v).2)
  rcases lt_trichotomy dx dy with hlt | heq | hgt
  · exact Or.inl (boxParity_unique_walk_dx_lt_dy G coord X Y p hX hXeven hmem hstep
      hpre hdist huniq hlt)
  · exact Or.inr (Or.inr heq)
  · refine Or.inr (Or.inl ?_)
    let coord' : V → ℤ × ℤ := fun z ↦ ((coord z).2, (coord z).1)
    have hmem' : ∀ z : V, 0 ≤ (coord' z).1 ∧ (coord' z).1 ≤ Y ∧
        0 ≤ (coord' z).2 ∧ (coord' z).2 ≤ X ∧ ((coord' z).1 + (coord' z).2) % 2 = p := by
      intro z
      obtain ⟨h1, h2, h3, h4, h5⟩ := hmem z
      dsimp only [coord']
      exact ⟨h3, h4, h1, h2, by omega⟩
    have hstep' : ∀ z : V, ∀ q : ℤ × ℤ, 0 ≤ q.1 → q.1 ≤ Y → 0 ≤ q.2 → q.2 ≤ X →
        ((q.1 + q.2) % 2 = p) →
        Int.natAbs ((coord' z).1 - q.1) = 1 → Int.natAbs ((coord' z).2 - q.2) = 1 →
        ∃ w : V, coord' w = q ∧ G.Adj z w := by
      intro z q hq10 hq1Y hq20 hq2X hqp hd1 hd2
      dsimp only [coord'] at hd1 hd2
      obtain ⟨w, hwc, hadjw⟩ := hstep z (q.2, q.1) hq20 hq2X hq10 hq1Y (by omega) hd2 hd1
      exact ⟨w, by simp only [coord', hwc], hadjw⟩
    have hdist' : ∀ a b : V, G.dist a b =
        max (Int.natAbs ((coord' a).1 - (coord' b).1))
          (Int.natAbs ((coord' a).2 - (coord' b).2)) := by
      intro a b
      rw [hdist a b, max_comm]
    exact boxParity_unique_walk_dx_lt_dy G coord' Y X p hY hYeven hmem' hstep'
      hpre hdist' huniq hgt

private lemma boxParity_exists_vertex_aux {V : Type*} (G : SimpleGraph V) (coord : V → ℤ × ℤ)
    (X Y p : ℤ) (hX : 2 ≤ X) (hY : 2 ≤ Y)
    (hmem : ∀ v : V, 0 ≤ (coord v).1 ∧ (coord v).1 ≤ X ∧
      0 ≤ (coord v).2 ∧ (coord v).2 ≤ Y ∧ ((coord v).1 + (coord v).2) % 2 = p)
    (hstep : ∀ u : V, ∀ q : ℤ × ℤ, 0 ≤ q.1 → q.1 ≤ X → 0 ≤ q.2 → q.2 ≤ Y →
      ((q.1 + q.2) % 2 = p) →
      Int.natAbs ((coord u).1 - q.1) = 1 → Int.natAbs ((coord u).2 - q.2) = 1 →
      ∃ v : V, coord v = q ∧ G.Adj u v) :
    ∀ (k : ℕ) (s : V) (q : ℤ × ℤ), 0 ≤ q.1 → q.1 ≤ X → 0 ≤ q.2 → q.2 ≤ Y →
      (q.1 + q.2) % 2 = p →
      max (Int.natAbs ((coord s).1 - q.1)) (Int.natAbs ((coord s).2 - q.2)) ≤ k →
      ∃ v : V, coord v = q
  | 0, s, q, _, _, _, _, _, hk => by
    have h1 : (coord s).1 = q.1 := by omega
    have h2 : (coord s).2 = q.2 := by omega
    exact ⟨s, Prod.ext h1 h2⟩
  | k + 1, s, q, hq10, hq1X, hq20, hq2Y, hqp, hk => by
    obtain ⟨hs10, hs1X, hs20, hs2Y, hsp⟩ := hmem s
    set sx := (coord s).1
    set sy := (coord s).2
    set D : ℕ := max (Int.natAbs (sx - q.1)) (Int.natAbs (sy - q.2))
    by_cases hle : D ≤ k
    · exact boxParity_exists_vertex_aux G coord X Y p hX hY hmem hstep k s q
        hq10 hq1X hq20 hq2Y hqp hle
    · set x' : ℤ :=
        if sx < q.1 then sx + 1 else if q.1 < sx then sx - 1 else if sx = 0 then 1 else sx - 1
      set y' : ℤ :=
        if sy < q.2 then sy + 1 else if q.2 < sy then sy - 1 else if sy = 0 then 1 else sy - 1
      obtain ⟨s', hs'c, _⟩ := hstep s (x', y')
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      have hk' : max (Int.natAbs ((coord s').1 - q.1))
          (Int.natAbs ((coord s').2 - q.2)) ≤ k := by
        rw [hs'c]
        dsimp only
        omega
      exact boxParity_exists_vertex_aux G coord X Y p hX hY hmem hstep k s' q
        hq10 hq1X hq20 hq2Y hqp hk'

private lemma boxParity_exists_vertex {V : Type*} (G : SimpleGraph V) (coord : V → ℤ × ℤ)
    (X Y p : ℤ) (hX : 2 ≤ X) (hY : 2 ≤ Y)
    (hmem : ∀ v : V, 0 ≤ (coord v).1 ∧ (coord v).1 ≤ X ∧
      0 ≤ (coord v).2 ∧ (coord v).2 ≤ Y ∧ ((coord v).1 + (coord v).2) % 2 = p)
    (hstep : ∀ u : V, ∀ q : ℤ × ℤ, 0 ≤ q.1 → q.1 ≤ X → 0 ≤ q.2 → q.2 ≤ Y →
      ((q.1 + q.2) % 2 = p) →
      Int.natAbs ((coord u).1 - q.1) = 1 → Int.natAbs ((coord u).2 - q.2) = 1 →
      ∃ v : V, coord v = q ∧ G.Adj u v)
    (s : V) (q : ℤ × ℤ) (hq10 : 0 ≤ q.1) (hq1X : q.1 ≤ X) (hq20 : 0 ≤ q.2) (hq2Y : q.2 ≤ Y)
    (hqp : (q.1 + q.2) % 2 = p) :
    ∃ v : V, coord v = q :=
  boxParity_exists_vertex_aux G coord X Y p hX hY hmem hstep _ s q hq10 hq1X hq20 hq2Y hqp le_rfl

private lemma boxParity_false_of_eq_codes {V : Type*} (G : SimpleGraph V) (coord : V → ℤ × ℤ)
    (X Y p : ℤ) (hX : 2 ≤ X) (hY : 2 ≤ Y)
    (hmem : ∀ v : V, 0 ≤ (coord v).1 ∧ (coord v).1 ≤ X ∧
      0 ≤ (coord v).2 ∧ (coord v).2 ≤ Y ∧ ((coord v).1 + (coord v).2) % 2 = p)
    (hstep : ∀ u : V, ∀ q : ℤ × ℤ, 0 ≤ q.1 → q.1 ≤ X → 0 ≤ q.2 → q.2 ≤ Y →
      ((q.1 + q.2) % 2 = p) →
      Int.natAbs ((coord u).1 - q.1) = 1 → Int.natAbs ((coord u).2 - q.2) = 1 →
      ∃ v : V, coord v = q ∧ G.Adj u v)
    (hconn : G.Connected)
    (hdist : ∀ a b : V, G.dist a b =
      max (Int.natAbs ((coord a).1 - (coord b).1))
        (Int.natAbs ((coord a).2 - (coord b).2)))
    {s t : V} (hgen : G.IsMetricGenerator ({s, t} : Set V))
    (q₁ q₂ : ℤ × ℤ)
    (hq₁0 : 0 ≤ q₁.1) (hq₁X : q₁.1 ≤ X) (hq₁20 : 0 ≤ q₁.2) (hq₁Y : q₁.2 ≤ Y)
    (hq₁p : (q₁.1 + q₁.2) % 2 = p)
    (hq₂0 : 0 ≤ q₂.1) (hq₂X : q₂.1 ≤ X) (hq₂20 : 0 ≤ q₂.2) (hq₂Y : q₂.2 ≤ Y)
    (hq₂p : (q₂.1 + q₂.2) % 2 = p)
    (hne : q₁ ≠ q₂)
    (hds : max (Int.natAbs ((coord s).1 - q₁.1)) (Int.natAbs ((coord s).2 - q₁.2)) =
      max (Int.natAbs ((coord s).1 - q₂.1)) (Int.natAbs ((coord s).2 - q₂.2)))
    (hdt : max (Int.natAbs ((coord t).1 - q₁.1)) (Int.natAbs ((coord t).2 - q₁.2)) =
      max (Int.natAbs ((coord t).1 - q₂.1)) (Int.natAbs ((coord t).2 - q₂.2))) :
    False := by
  obtain ⟨w₁, hw₁⟩ :=
    boxParity_exists_vertex G coord X Y p hX hY hmem hstep s q₁ hq₁0 hq₁X hq₁20 hq₁Y hq₁p
  obtain ⟨w₂, hw₂⟩ :=
    boxParity_exists_vertex G coord X Y p hX hY hmem hstep s q₂ hq₂0 hq₂X hq₂20 hq₂Y hq₂p
  have hw_ne : w₁ ≠ w₂ := fun h ↦ hne (hw₁ ▸ hw₂ ▸ congrArg coord h)
  have h1 : G.dist s w₁ = G.dist s w₂ := by
    rw [hdist, hdist, hw₁, hw₂]
    exact hds
  have h2 : G.dist t w₁ = G.dist t w₂ := by
    rw [hdist, hdist, hw₁, hw₂]
    exact hdt
  exact hw_ne
    ((PaperLib.SimpleGraph.Connected.isMetricGenerator_pair_iff_injective hconn s t).mp hgen
      (Prod.ext h1 h2))

private lemma boxParity_not_isMetricGenerator_singleton {V : Type*} (G : SimpleGraph V)
    (coord : V → ℤ × ℤ) (X Y p : ℤ) (hX : 2 ≤ X) (hY : 2 ≤ Y)
    (hmem : ∀ v : V, 0 ≤ (coord v).1 ∧ (coord v).1 ≤ X ∧
      0 ≤ (coord v).2 ∧ (coord v).2 ≤ Y ∧ ((coord v).1 + (coord v).2) % 2 = p)
    (hstep : ∀ u : V, ∀ q : ℤ × ℤ, 0 ≤ q.1 → q.1 ≤ X → 0 ≤ q.2 → q.2 ≤ Y →
      ((q.1 + q.2) % 2 = p) →
      Int.natAbs ((coord u).1 - q.1) = 1 → Int.natAbs ((coord u).2 - q.2) = 1 →
      ∃ v : V, coord v = q ∧ G.Adj u v)
    (hconn : G.Connected)
    (hdist : ∀ a b : V, G.dist a b =
      max (Int.natAbs ((coord a).1 - (coord b).1))
        (Int.natAbs ((coord a).2 - (coord b).2)))
    (s : V) (hgen : G.IsMetricGenerator ({s} : Set V)) :
    False := by
  rw [← Set.pair_eq_singleton] at hgen
  obtain ⟨hs10, hs1X, hs20, hs2Y, hsp⟩ := hmem s
  set sx := (coord s).1
  set sy := (coord s).2
  by_cases hp0 : p % 2 = 0
  · by_cases hsx0 : sx = 0 ∧ sy = 0
    · exact boxParity_false_of_eq_codes G coord X Y p hX hY hmem hstep hconn hdist hgen
        (2, 0) (0, 2) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by omega)
    · by_cases hxy : sx ≤ sy
      · exact boxParity_false_of_eq_codes G coord X Y p hX hY hmem hstep hconn hdist hgen
          (0, 0) (2, 0) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by omega)
      · exact boxParity_false_of_eq_codes G coord X Y p hX hY hmem hstep hconn hdist hgen
          (0, 0) (0, 2) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by omega)
  · by_cases hxy : sx < sy
    · by_cases hsy1 : sy = 1
      · exact boxParity_false_of_eq_codes G coord X Y p hX hY hmem hstep hconn hdist hgen
          (1, 0) (1, 2) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by omega)
      · exact boxParity_false_of_eq_codes G coord X Y p hX hY hmem hstep hconn hdist hgen
          (0, 1) (2, 1) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by omega)
    · by_cases hsx1 : sx = 1
      · exact boxParity_false_of_eq_codes G coord X Y p hX hY hmem hstep hconn hdist hgen
          (0, 1) (2, 1) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by omega)
      · exact boxParity_false_of_eq_codes G coord X Y p hX hY hmem hstep hconn hdist hgen
          (1, 0) (1, 2) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by omega)

private lemma boxParity_degree_interior {V : Type*} (G : SimpleGraph V) (coord : V → ℤ × ℤ)
    (X Y p : ℤ)
    (hmem : ∀ v : V, 0 ≤ (coord v).1 ∧ (coord v).1 ≤ X ∧
      0 ≤ (coord v).2 ∧ (coord v).2 ≤ Y ∧ ((coord v).1 + (coord v).2) % 2 = p)
    (hstep : ∀ u : V, ∀ q : ℤ × ℤ, 0 ≤ q.1 → q.1 ≤ X → 0 ≤ q.2 → q.2 ≤ Y →
      ((q.1 + q.2) % 2 = p) →
      Int.natAbs ((coord u).1 - q.1) = 1 → Int.natAbs ((coord u).2 - q.2) = 1 →
      ∃ v : V, coord v = q ∧ G.Adj u v)
    (v : V) [Fintype (G.neighborSet v)]
    (hv : 0 < (coord v).1 ∧ (coord v).1 < X ∧ 0 < (coord v).2 ∧ (coord v).2 < Y) :
    4 ≤ G.degree v := by
  obtain ⟨_, _, _, _, hp⟩ := hmem v
  set vx := (coord v).1
  set vy := (coord v).2
  obtain ⟨w₁, hw₁c, hadj₁⟩ := hstep v (vx - 1, vy - 1)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨w₂, hw₂c, hadj₂⟩ := hstep v (vx - 1, vy + 1)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨w₃, hw₃c, hadj₃⟩ := hstep v (vx + 1, vy - 1)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨w₄, hw₄c, hadj₄⟩ := hstep v (vx + 1, vy + 1)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hne12 : w₁ ≠ w₂ := fun h ↦ by
    have h1 := congrArg (fun z ↦ (coord z).2) h
    rw [hw₁c, hw₂c] at h1
    omega
  have hne13 : w₁ ≠ w₃ := fun h ↦ by
    have h1 := congrArg (fun z ↦ (coord z).1) h
    rw [hw₁c, hw₃c] at h1
    omega
  have hne14 : w₁ ≠ w₄ := fun h ↦ by
    have h1 := congrArg (fun z ↦ (coord z).1) h
    rw [hw₁c, hw₄c] at h1
    omega
  have hne23 : w₂ ≠ w₃ := fun h ↦ by
    have h1 := congrArg (fun z ↦ (coord z).1) h
    rw [hw₂c, hw₃c] at h1
    omega
  have hne24 : w₂ ≠ w₄ := fun h ↦ by
    have h1 := congrArg (fun z ↦ (coord z).1) h
    rw [hw₂c, hw₄c] at h1
    omega
  have hne34 : w₃ ≠ w₄ := fun h ↦ by
    have h1 := congrArg (fun z ↦ (coord z).2) h
    rw [hw₃c, hw₄c] at h1
    omega
  classical
  have hsub : ({w₁, w₂, w₃, w₄} : Finset V) ⊆ G.neighborFinset v := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact (G.mem_neighborFinset v z).mpr hadj₁
    · exact (G.mem_neighborFinset v z).mpr hadj₂
    · exact (G.mem_neighborFinset v z).mpr hadj₃
    · exact (G.mem_neighborFinset v z).mpr hadj₄
  have hcard : ({w₁, w₂, w₃, w₄} : Finset V).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hne12, hne13, hne14]),
      Finset.card_insert_of_notMem (by simp [hne23, hne24]),
      Finset.card_insert_of_notMem (by simp [hne34]),
      Finset.card_singleton]
  rw [← G.card_neighborFinset_eq_degree]
  convert hcard ▸ Finset.card_le_card hsub

/-- Boundary classification of vertices of degree at most $3$ on diagonal-step box-parity graphs:
if `G.degree v ≤ 3`, then `v` lies on the boundary of $[0, X] \times [0, Y]$. -/
theorem boxParity_boundary_of_degree_le_three {V : Type*} (G : SimpleGraph V) (coord : V → ℤ × ℤ)
    (X Y p : ℤ)
    (hmem : ∀ v : V, 0 ≤ (coord v).1 ∧ (coord v).1 ≤ X ∧
      0 ≤ (coord v).2 ∧ (coord v).2 ≤ Y ∧ ((coord v).1 + (coord v).2) % 2 = p)
    (hstep : ∀ u : V, ∀ q : ℤ × ℤ, 0 ≤ q.1 → q.1 ≤ X → 0 ≤ q.2 → q.2 ≤ Y →
      ((q.1 + q.2) % 2 = p) →
      Int.natAbs ((coord u).1 - q.1) = 1 → Int.natAbs ((coord u).2 - q.2) = 1 →
      ∃ v : V, coord v = q ∧ G.Adj u v)
    (v : V) [Fintype (G.neighborSet v)] (hdeg : G.degree v ≤ 3) :
    (coord v).1 = 0 ∨ (coord v).1 = X ∨ (coord v).2 = 0 ∨ (coord v).2 = Y := by
  obtain ⟨hx0, hxX, hy0, hyY, _⟩ := hmem v
  by_contra hnot
  have hv : 0 < (coord v).1 ∧ (coord v).1 < X ∧ 0 < (coord v).2 ∧ (coord v).2 < Y := by omega
  have h4 := boxParity_degree_interior G coord X Y p hmem hstep v hv
  omega

private lemma boxParity_false_of_acute_dist_one {V : Type*} (G : SimpleGraph V) (coord : V → ℤ × ℤ)
    (X Y p : ℤ) (hX4 : 4 ≤ X) (hY : 2 ≤ Y)
    (hmem : ∀ v : V, 0 ≤ (coord v).1 ∧ (coord v).1 ≤ X ∧
      0 ≤ (coord v).2 ∧ (coord v).2 ≤ Y ∧ ((coord v).1 + (coord v).2) % 2 = p)
    (hstep : ∀ u : V, ∀ q : ℤ × ℤ, 0 ≤ q.1 → q.1 ≤ X → 0 ≤ q.2 → q.2 ≤ Y →
      ((q.1 + q.2) % 2 = p) →
      Int.natAbs ((coord u).1 - q.1) = 1 → Int.natAbs ((coord u).2 - q.2) = 1 →
      ∃ v : V, coord v = q ∧ G.Adj u v)
    (hconn : G.Connected)
    (hdist : ∀ a b : V, G.dist a b =
      max (Int.natAbs ((coord a).1 - (coord b).1))
        (Int.natAbs ((coord a).2 - (coord b).2)))
    {a b : V} (hgen : G.IsMetricGenerator ({a, b} : Set V))
    (hbx : (coord b).1 = (coord a).1 + 1) (hby : (coord b).2 = (coord a).2 + 1) :
    False := by
  have hX : 2 ≤ X := by omega
  obtain ⟨ha10, ha1X, ha20, ha2Y, hap⟩ := hmem a
  obtain ⟨hb10, hb1X, hb20, hb2Y, hbp⟩ := hmem b
  set ax := (coord a).1
  set ay := (coord a).2
  by_cases hx3 : ax + 3 ≤ X
  · by_cases hy1 : 1 ≤ ay
    · exact boxParity_false_of_eq_codes G coord X Y p hX hY hmem hstep hconn hdist hgen
        (ax + 3, ay - 1) (ax + 3, ay + 1)
        (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega)
        (by intro h; have := congrArg Prod.snd h; omega) (by omega) (by omega)
    · exact boxParity_false_of_eq_codes G coord X Y p hX hY hmem hstep hconn hdist hgen
        (ax + 2, 0) (ax + 2, 2)
        (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega)
        (by intro h; have := congrArg Prod.snd h; omega) (by omega) (by omega)
  · by_cases hy2 : ay + 2 ≤ Y
    · exact boxParity_false_of_eq_codes G coord X Y p hX hY hmem hstep hconn hdist hgen
        (ax - 2, ay) (ax - 2, ay + 2)
        (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega)
        (by intro h; have := congrArg Prod.snd h; omega) (by omega) (by omega)
    · exact boxParity_false_of_eq_codes G coord X Y p hX hY hmem hstep hconn hdist hgen
        (ax - 1, ay + 1) (ax - 1, ay - 1)
        (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega)
        (by intro h; have := congrArg Prod.snd h; omega) (by omega) (by omega)

private lemma boxParity_false_of_dist_one_of_four_le_X {V : Type*} (G : SimpleGraph V)
    (coord : V → ℤ × ℤ) (X Y p : ℤ) (hX4 : 4 ≤ X) (hY : 2 ≤ Y) (hYeven : Y % 2 = 0)
    (hmem : ∀ v : V, 0 ≤ (coord v).1 ∧ (coord v).1 ≤ X ∧
      0 ≤ (coord v).2 ∧ (coord v).2 ≤ Y ∧ ((coord v).1 + (coord v).2) % 2 = p)
    (hstep : ∀ u : V, ∀ q : ℤ × ℤ, 0 ≤ q.1 → q.1 ≤ X → 0 ≤ q.2 → q.2 ≤ Y →
      ((q.1 + q.2) % 2 = p) →
      Int.natAbs ((coord u).1 - q.1) = 1 → Int.natAbs ((coord u).2 - q.2) = 1 →
      ∃ v : V, coord v = q ∧ G.Adj u v)
    (hconn : G.Connected)
    (hdist : ∀ a b : V, G.dist a b =
      max (Int.natAbs ((coord a).1 - (coord b).1))
        (Int.natAbs ((coord a).2 - (coord b).2)))
    {s t : V} (hgen : G.IsMetricGenerator ({s, t} : Set V))
    (hdx : Int.natAbs ((coord s).1 - (coord t).1) = 1)
    (hdy : Int.natAbs ((coord s).2 - (coord t).2) = 1) :
    False := by
  wlog hstx : (coord s).1 < (coord t).1
  · exact this G coord X Y p hX4 hY hYeven hmem hstep hconn hdist
      (by rw [Set.pair_comm]; exact hgen) (by omega) (by omega) (by omega)
  by_cases hsty : (coord s).2 < (coord t).2
  · exact boxParity_false_of_acute_dist_one G coord X Y p hX4 hY hmem hstep hconn hdist hgen
      (by omega) (by omega)
  · let coordY : V → ℤ × ℤ := fun z ↦ ((coord z).1, Y - (coord z).2)
    have hmemY : ∀ z : V, 0 ≤ (coordY z).1 ∧ (coordY z).1 ≤ X ∧
        0 ≤ (coordY z).2 ∧ (coordY z).2 ≤ Y ∧ ((coordY z).1 + (coordY z).2) % 2 = p := by
      intro z
      obtain ⟨h1, h2, h3, h4, h5⟩ := hmem z
      dsimp only [coordY]
      exact ⟨h1, h2, by omega, by omega, by omega⟩
    have hstepY : ∀ z : V, ∀ q : ℤ × ℤ, 0 ≤ q.1 → q.1 ≤ X → 0 ≤ q.2 → q.2 ≤ Y →
        ((q.1 + q.2) % 2 = p) →
        Int.natAbs ((coordY z).1 - q.1) = 1 → Int.natAbs ((coordY z).2 - q.2) = 1 →
        ∃ w : V, coordY w = q ∧ G.Adj z w := by
      intro z q hq10 hq1X hq20 hq2Y hqp hd1 hd2
      dsimp only [coordY] at hd1 hd2
      obtain ⟨w, hwc, hadjw⟩ :=
        hstep z (q.1, Y - q.2) hq10 hq1X (by omega) (by omega) (by omega) hd1 (by omega)
      refine ⟨w, ?_, hadjw⟩
      have h1 := congrArg Prod.fst hwc
      have h2 := congrArg Prod.snd hwc
      ext <;> dsimp only [coordY] <;> omega
    have hdistY : ∀ a b : V, G.dist a b =
        max (Int.natAbs ((coordY a).1 - (coordY b).1))
          (Int.natAbs ((coordY a).2 - (coordY b).2)) := by
      intro a b
      rw [hdist a b]
      dsimp only [coordY]
      congr 1
      omega
    exact boxParity_false_of_acute_dist_one G coordY X Y p hX4 hY hmemY hstepY hconn hdistY hgen
      (by dsimp only [coordY]; omega) (by dsimp only [coordY]; omega)

private lemma boxParity_false_of_diag_ge_two {V : Type*} (G : SimpleGraph V) (coord : V → ℤ × ℤ)
    (X Y p : ℤ) (hX : 2 ≤ X) (hY : 2 ≤ Y)
    (hmem : ∀ v : V, 0 ≤ (coord v).1 ∧ (coord v).1 ≤ X ∧
      0 ≤ (coord v).2 ∧ (coord v).2 ≤ Y ∧ ((coord v).1 + (coord v).2) % 2 = p)
    (hstep : ∀ u : V, ∀ q : ℤ × ℤ, 0 ≤ q.1 → q.1 ≤ X → 0 ≤ q.2 → q.2 ≤ Y →
      ((q.1 + q.2) % 2 = p) →
      Int.natAbs ((coord u).1 - q.1) = 1 → Int.natAbs ((coord u).2 - q.2) = 1 →
      ∃ v : V, coord v = q ∧ G.Adj u v)
    (hconn : G.Connected)
    (hdist : ∀ a b : V, G.dist a b =
      max (Int.natAbs ((coord a).1 - (coord b).1))
        (Int.natAbs ((coord a).2 - (coord b).2)))
    {s t : V} (hgen : G.IsMetricGenerator ({s, t} : Set V))
    (hdxy : Int.natAbs ((coord s).1 - (coord t).1) = Int.natAbs ((coord s).2 - (coord t).2))
    (hd2 : 2 ≤ Int.natAbs ((coord s).1 - (coord t).1)) :
    False := by
  wlog hstx : (coord s).1 ≤ (coord t).1
  · exact this G coord X Y p hX hY hmem hstep hconn hdist
      (by rw [Set.pair_comm]; exact hgen) (by omega) (by omega) (by omega)
  obtain ⟨hs10, hs1X, hs20, hs2Y, hsp⟩ := hmem s
  obtain ⟨ht10, ht1X, ht20, ht2Y, htp⟩ := hmem t
  set sx := (coord s).1
  set sy := (coord s).2
  set tx := (coord t).1
  set ty := (coord t).2
  by_cases hsty : sy ≤ ty
  · exact boxParity_false_of_eq_codes G coord X Y p hX hY hmem hstep hconn hdist hgen
      (sx + 2, sy) (sx, sy + 2)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by intro h; have := congrArg Prod.fst h; omega) (by omega) (by omega)
  · exact boxParity_false_of_eq_codes G coord X Y p hX hY hmem hstep hconn hdist hgen
      (sx + 2, sy) (sx, sy - 2)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by intro h; have := congrArg Prod.fst h; omega) (by omega) (by omega)

/-- No two-element subset `{s, t}` is a metric generator of a locally finite diagonal-step
box-parity graph on $[0, X] \times [0, Y]$ ($X, Y \ge 2$ even) whenever $X \ge 4$, $Y \ge 4$, or
$p$ is even. -/
theorem boxParity_not_isMetricGenerator_pair {V : Type*} (G : SimpleGraph V)
    [SimpleGraph.LocallyFinite G] (coord : V → ℤ × ℤ) (hcoord_inj : Function.Injective coord)
    (X Y p : ℤ) (hX : 2 ≤ X) (hY : 2 ≤ Y) (hXeven : X % 2 = 0) (hYeven : Y % 2 = 0)
    (hlarge : 4 ≤ X ∨ 4 ≤ Y ∨ p % 2 = 0)
    (hmem : ∀ v : V, 0 ≤ (coord v).1 ∧ (coord v).1 ≤ X ∧
      0 ≤ (coord v).2 ∧ (coord v).2 ≤ Y ∧ ((coord v).1 + (coord v).2) % 2 = p)
    (hstep : ∀ u : V, ∀ q : ℤ × ℤ, 0 ≤ q.1 → q.1 ≤ X → 0 ≤ q.2 → q.2 ≤ Y →
      ((q.1 + q.2) % 2 = p) →
      Int.natAbs ((coord u).1 - q.1) = 1 → Int.natAbs ((coord u).2 - q.2) = 1 →
      ∃ v : V, coord v = q ∧ G.Adj u v)
    (hadj : ∀ u v : V, G.Adj u v →
      Int.natAbs ((coord u).1 - (coord v).1) = 1 ∧
        Int.natAbs ((coord u).2 - (coord v).2) = 1)
    (s t : V) :
    ¬ G.IsMetricGenerator ({s, t} : Set V) := by
  intro hgen
  obtain ⟨hpre, hdist⟩ :=
    boxParity_preconnected_and_dist G coord hcoord_inj X Y p hX hY hmem hstep hadj
  have : Nonempty V := ⟨s⟩
  have hconn : G.Connected := ⟨hpre⟩
  by_cases hst : s = t
  · subst hst
    rw [Set.pair_eq_singleton] at hgen
    exact boxParity_not_isMetricGenerator_singleton G coord X Y p
      hX hY hmem hstep hconn hdist s hgen
  · have huniq :=
      PaperLib.SimpleGraph.Connected.existsUnique_walk_length_eq_dist_of_isMetricGenerator_pair
        hconn hgen
    have hcases := boxParity_unique_shortest_walk_cases G coord hcoord_inj X Y p
      hX hY hXeven hYeven hmem hstep hadj huniq
    obtain ⟨hs10, hs1X, hs20, hs2Y, hsp⟩ := hmem s
    obtain ⟨ht10, ht1X, ht20, ht2Y, htp⟩ := hmem t
    rcases hcases with ⟨hx, hxbd, hdy⟩ | ⟨hy, hybd, hdx⟩ | hdxy
    · set x' : ℤ := if (coord s).1 = 0 then 2 else X - 2
      set y₁ : ℤ := min (coord s).2 (coord t).2
      set y₂ : ℤ := min (coord s).2 (coord t).2 + 2
      exact boxParity_false_of_eq_codes G coord X Y p hX hY hmem hstep hconn hdist hgen
        (x', y₁) (x', y₂)
        (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega)
        (by intro h; have := congrArg Prod.snd h; omega) (by omega) (by omega)
    · set y' : ℤ := if (coord s).2 = 0 then 2 else Y - 2
      set x₁ : ℤ := min (coord s).1 (coord t).1
      set x₂ : ℤ := min (coord s).1 (coord t).1 + 2
      exact boxParity_false_of_eq_codes G coord X Y p hX hY hmem hstep hconn hdist hgen
        (x₁, y') (x₂, y')
        (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega)
        (by intro h; have := congrArg Prod.fst h; omega) (by omega) (by omega)
    · by_cases hd2 : 2 ≤ Int.natAbs ((coord s).1 - (coord t).1)
      · exact boxParity_false_of_diag_ge_two G coord X Y p hX hY hmem hstep hconn hdist hgen
          hdxy hd2
      · have hne_xy : (coord s).1 ≠ (coord t).1 ∨ (coord s).2 ≠ (coord t).2 := by
          by_contra h
          push Not at h
          exact hst (hcoord_inj (Prod.ext h.1 h.2))
        have hdx1 : Int.natAbs ((coord s).1 - (coord t).1) = 1 := by omega
        have hdy1 : Int.natAbs ((coord s).2 - (coord t).2) = 1 := by omega
        rcases hlarge with hX4 | hY4 | hp0
        · exact boxParity_false_of_dist_one_of_four_le_X G coord X Y p hX4 hY hYeven
            hmem hstep hconn hdist hgen hdx1 hdy1
        · let coord' : V → ℤ × ℤ := fun z ↦ ((coord z).2, (coord z).1)
          have hmem' : ∀ z : V, 0 ≤ (coord' z).1 ∧ (coord' z).1 ≤ Y ∧
              0 ≤ (coord' z).2 ∧ (coord' z).2 ≤ X ∧ ((coord' z).1 + (coord' z).2) % 2 = p := by
            intro z
            obtain ⟨h1, h2, h3, h4, h5⟩ := hmem z
            dsimp only [coord']
            exact ⟨h3, h4, h1, h2, by omega⟩
          have hstep' : ∀ z : V, ∀ q : ℤ × ℤ, 0 ≤ q.1 → q.1 ≤ Y → 0 ≤ q.2 → q.2 ≤ X →
              ((q.1 + q.2) % 2 = p) →
              Int.natAbs ((coord' z).1 - q.1) = 1 → Int.natAbs ((coord' z).2 - q.2) = 1 →
              ∃ w : V, coord' w = q ∧ G.Adj z w := by
            intro z q hq10 hq1Y hq20 hq2X hqp hd1 hd2'
            dsimp only [coord'] at hd1 hd2'
            obtain ⟨w, hwc, hadjw⟩ := hstep z (q.2, q.1) hq20 hq2X hq10 hq1Y (by omega) hd2' hd1
            exact ⟨w, by simp only [coord', hwc], hadjw⟩
          have hdist' : ∀ a b : V, G.dist a b =
              max (Int.natAbs ((coord' a).1 - (coord' b).1))
                (Int.natAbs ((coord' a).2 - (coord' b).2)) := by
            intro a b
            rw [hdist a b, max_comm]
          exact boxParity_false_of_dist_one_of_four_le_X G coord' Y X p hY4 hX hXeven
            hmem' hstep' hconn hdist' hgen
            (by dsimp only [coord']; exact hdy1) (by dsimp only [coord']; exact hdx1)
        · by_cases hX4 : 4 ≤ X
          · exact boxParity_false_of_dist_one_of_four_le_X G coord X Y p hX4 hY hYeven
              hmem hstep hconn hdist hgen hdx1 hdy1
          · obtain ⟨hdegs, hdegt⟩ :=
              PaperLib.SimpleGraph.Connected.degree_le_three_of_isMetricGenerator_pair hconn hgen
            by_cases hs1 : (coord s).1 = 1
            · exact absurd (boxParity_degree_interior G coord X Y p hmem hstep s (by omega))
                (by omega)
            · exact absurd (boxParity_degree_interior G coord X Y p hmem hstep t (by omega))
                (by omega)

end BoxParityLowerBounds

/-! ### 4. Main Lower-Bound Theorems for Villarceau Grids -/

section MainResults

private lemma exists_pair_subset_of_card_le_two {V : Type*} [Nonempty V] {S : Finset V}
    (hS : S.card ≤ 2) : ∃ s t : V, (S : Set V) ⊆ {s, t} := by
  classical
  rcases Nat.lt_trichotomy S.card 1 with h0 | h1 | h2
  · have hcard0 : S.card = 0 := by omega
    rw [Finset.card_eq_zero.mp hcard0]
    exact ⟨Classical.arbitrary V, Classical.arbitrary V, by simp⟩
  · obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp h1
    exact ⟨s, s, by simp⟩
  · have hcard2 : S.card = 2 := by omega
    obtain ⟨s, t, -, hst⟩ := Finset.card_eq_two.mp hcard2
    exact ⟨s, t, by simp [hst]⟩

private lemma two_lt_metricDim_of_not_pair {V : Type*} [Finite V] [Nonempty V]
    (G : SimpleGraph V) (hnot : ∀ s t : V, ¬ G.IsMetricGenerator ({s, t} : Set V)) :
    2 < G.metricDim := by
  obtain ⟨S, hcard, hS⟩ := G.exists_finset_card_eq_metricDim
  by_contra hle
  obtain ⟨s, t, hsub⟩ := exists_pair_subset_of_card_le_two (by omega : S.card ≤ 2)
  exact hnot s t (hS.mono hsub)

/-- For all $1 \le m$ and $n \ge 2$, no two vertices $\{s, t\}$ form a metric generator of
`vg1Graph m n`. -/
theorem vg1Graph_not_isMetricGenerator_pair {m n : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n)
    (s t : VG1Vertex m n) :
    ¬ (vg1Graph m n).IsMetricGenerator ({s, t} : Set (VG1Vertex m n)) :=
  boxParity_not_isMetricGenerator_pair (vg1Graph m n) Subtype.val Subtype.val_injective
    (2 * n) (2 * m) 1 (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))
    (fun v ↦ (isVG1Vertex_iff m n v.1).mp v.2)
    (fun _u q hx0 hxn hy0 hym hpar hdx hdy ↦
      ⟨VG1Vertex.mkOfCoords q.1 q.2 hx0 hxn hy0 hym hpar, rfl,
        (vg1Graph_adj m n _ _).mpr ⟨hdx, hdy⟩⟩)
    (fun u v h ↦ (vg1Graph_adj m n u v).mp h)
    s t

/-- For all $1 \le m$ and $n \ge 2$, the metric dimension of `vg1Graph m n` satisfies
$2 < \dim(VG^1_{m,n})$. -/
theorem two_lt_metricDim_vg1Graph {m n : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n) :
    2 < (vg1Graph m n).metricDim := by
  have : Nonempty (VG1Vertex m n) :=
    ⟨VG1Vertex.mkOfCoords 0 1 (by omega) (by omega) (by omega) (by omega) (by omega)⟩
  exact two_lt_metricDim_of_not_pair (vg1Graph m n)
    (vg1Graph_not_isMetricGenerator_pair hm hn)

/-- For all $1 \le m$ and $2 \le n$, the metric dimension of `vg1Graph m n` satisfies
$2 < \dim(VG^1_{m,n})$ (generalizing Lemma 2, which assumes $2 \le n \le 2m + 1$ and $m \ne n$). -/
theorem lemma2_vg1_metricDim_gt_two {m n : ℕ} (hm : 1 ≤ m) (hn2 : 2 ≤ n) :
    2 < (vg1Graph m n).metricDim :=
  two_lt_metricDim_vg1Graph hm hn2

/-- For all $n \ge 2$ and $m = n$, the metric dimension of `vg1Graph m n` satisfies
$2 < \dim(VG^1_{m,n})$. -/
theorem lemma3_vg1_metricDim_gt_two {m n : ℕ} (hn : 2 ≤ n) (hmn : m = n) :
    2 < (vg1Graph m n).metricDim :=
  two_lt_metricDim_vg1Graph (by omega) hn

/-- For all $1 \le m < n$, no two vertices $\{s, t\}$ form a metric generator of
`vg2Graph m n`. -/
theorem vg2Graph_not_isMetricGenerator_pair {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    (s t : VG2Vertex m n) :
    ¬ (vg2Graph m n).IsMetricGenerator ({s, t} : Set (VG2Vertex m n)) :=
  boxParity_not_isMetricGenerator_pair (vg2Graph m n) Subtype.val Subtype.val_injective
    (2 * n - 2) (2 * m) 0 (by omega) (by omega) (by omega) (by omega) (Or.inr (Or.inr rfl))
    (fun v ↦ (isVG2Vertex_iff m n v.1).mp v.2)
    (fun _u q hx0 hxn hy0 hym hpar hdx hdy ↦
      ⟨VG2Vertex.mkOfCoords q.1 q.2 hx0 hxn hy0 hym hpar, rfl,
        (vg2Graph_adj m n _ _).mpr ⟨hdx, hdy⟩⟩)
    (fun u v h ↦ (vg2Graph_adj m n u v).mp h)
    s t

/-- For all $1 \le m < n$, the metric dimension of `vg2Graph m n` satisfies
$2 < \dim(VG^2_{m,n})$. -/
theorem two_lt_metricDim_vg2Graph {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    2 < (vg2Graph m n).metricDim := by
  have : Nonempty (VG2Vertex m n) :=
    ⟨VG2Vertex.mkOfCoords 0 0 (by omega) (by omega) (by omega) (by omega) (by omega)⟩
  exact two_lt_metricDim_of_not_pair (vg2Graph m n)
    (vg2Graph_not_isMetricGenerator_pair hm hmn)

/-- For all $1 \le m < n$, the metric dimension of `vg2Graph m n` satisfies
$2 < \dim(VG^2_{m,n})$ (generalizing Lemma 7, which assumes $n \le 2m + 1$). -/
theorem lemma7_vg2_metricDim_gt_two {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    2 < (vg2Graph m n).metricDim :=
  two_lt_metricDim_vg2Graph hm hmn

end MainResults

end Papers.arxiv_2410_08662
