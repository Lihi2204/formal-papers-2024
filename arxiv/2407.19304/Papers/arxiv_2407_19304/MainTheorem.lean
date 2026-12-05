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

public import Papers.arxiv_2407_19304.MainTheoremSearch
public import Papers.arxiv_2407_19304.SegmentQuery
import Papers.arxiv_2407_19304.GraphProps
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem 1 (`thm:main`): General Map-Matching Distance Queries on Low-Density Spanners

This module assembles the full `(1 + ε)`-approximate general map-matching distance query data
structure and proves **Theorem 1 (`thm:main`, `main.tex:226-239, 1044-1092`, distance queries)**
of Buchin–Buchin–Gudmundsson–Popov–Wong (`arXiv:2407.19304`) unconditionally under standard Lean
axioms, together with an unconditional joint non-degenerate non-vacuity witness on the 4-vertex
unit square graph.

## Main definitions

* `MapMatchingDS.query`: full 4-phase `(1 + ε)`-approximate distance query algorithm:
  - Phase 0: exact zero-distance test `mmqZeroMatch`.
  - Phase 1: bracketing across Gonzalez radii (`approxBracket`), 3D trough box `z`-boundaries
    (`approxBracket`), and `4 m` sorted vertex-coordinate sequences (`parallelBinaryBracket`).
  - Phase 2: radius-independent coarse bottleneck DP (`coarseDP`) giving `opt ≤ R₀ ≤ 12 opt`.
  - Phase 3: uniform grid `approxBracket` on `[0, R₀]` at resolution `R₀ / (⌈48 / ε'⌉ + 1)`.
* `MapMatchingDS.querySteps`: concrete exact step counter summing all four phases.
* `unitSquareGraph`: explicit 4-vertex, 4-edge unit square `GeometricGraph (Fin 4)` witness.

## Main results

* `theorem_main`: **Theorem 1 (`thm:main`, distance queries)** for all `0 < ε < 1`, `1 ≤ λ`,
  `1 ≤ t`, `2 ≤ |V|`. (The `O(ℓ / ε)` path-reporting subclaim of `thm:main` is intentionally
  omitted because its proof at `main.tex:1086-1091` invokes the unconditionally refuted
  subpath-optimality and grid-snapping lemmas at `main.tex:720-743`; see `ReportingAudit.lean`.)
* `unitSquareGraph_nonvacuity`: unconditional joint non-degenerate non-vacuity witness instantiating
  all standing hypotheses of the paper's main theorems.
-/

public section

open scoped unitInterval

namespace Papers.arxiv_2407_19304

namespace MapMatchingDS

variable {V : Type*} [Fintype V] [DecidableEq V] {P : GeometricGraph V}
  {hconn : P.graph.Connected} {t eps : ℝ}

/-- Monotone Gonzalez critical-radius threshold array `r_{n - k} / (ε' / 16)` (`k < |V|`). -/
noncomputable def radSeq (ds : MapMatchingDS P hconn t eps) (k : ℕ) : ℝ :=
  let n := Fintype.card V
  let δ := epsEff eps
  match ds.ldDS.clusterDS.radii (n - k) with
  | ⊤ => 0
  | (rm : ℝ) => rm / (δ / 16)

/-- Monotone pre-sorted 3D trough box halved `z`-boundary array (`k < ds.zSorted.length`). -/
noncomputable def zSeq (ds : MapMatchingDS P hconn t eps) (k : ℕ) : ℝ :=
  ds.zSorted.getD k 0

/-- Family of `4 * (Q.numSegs + 1)` monotone coordinate threshold arrays governing membership of
graph vertices in the scaled query squares `((Square2D.mk (Q.vert j) (2r)).scale 2).scale 2`. -/
noncomputable def coordSeqs (ds : MapMatchingDS P hconn t eps) (Q : PolygonalCurve Point2) :
    Fin (4 * (Q.numSegs + 1)) → ℕ → ℝ :=
  fun i k ↦
    let n := Fintype.card V
    let j : Fin (Q.numSegs + 1) := ⟨i.1 / 4, by omega⟩
    let c := Q.vert j
    match i.1 % 4 with
    | 0 => (ds.xSorted.getD k 0 - c 0) / 8
    | 1 => (c 0 - ds.xSorted.getD (n - 1 - k) 0) / 8
    | 2 => (ds.ySorted.getD k 0 - c 1) / 8
    | _ => (c 1 - ds.ySorted.getD (n - 1 - k) 0) / 8

/-- Phase 2 coarse upper bound `R₀` combining the bracket `(aStar, bStar)` with `coarseDP`. -/
noncomputable def coarseUpper (ds : MapMatchingDS P hconn t eps) (Q : PolygonalCurve Point2)
    (aStar : ℝ) (bStar : WithTop ℝ) : ℝ :=
  let δ := epsEff eps
  match bStar with
  | ⊤ =>
    match ds.coarseDP Q (max aStar 0 + 1) with
    | ⊤ => 0
    | (R : ℝ) => R
  | (b : ℝ) =>
    if aStar < b ∧ 0 < (aStar + b) / 2 then
      match min (ds.coarseDP Q ((aStar + b) / 2)) (((1 + δ / 2) * b : ℝ) : WithTop ℝ) with
      | ⊤ => 0
      | (R : ℝ) => R
    else
      (1 + δ / 2) * b

/-- Step count of Phase 2 (`coarseUpper`). -/
noncomputable def coarseUpperSteps (ds : MapMatchingDS P hconn t eps) (Q : PolygonalCurve Point2)
    (aStar : ℝ) (bStar : WithTop ℝ) : ℕ :=
  match bStar with
  | ⊤ => ds.coarseDPSteps Q (max aStar 0 + 1)
  | (b : ℝ) =>
    if aStar < b ∧ 0 < (aStar + b) / 2 then ds.coarseDPSteps Q ((aStar + b) / 2) else 1

/-- Phase 3 uniform grid resolution `M = ⌈48 / ε'⌉ + 1`. -/
noncomputable def gridCount (eps : ℝ) : ℕ :=
  Nat.ceil (48 / epsEff eps) + 1

/-- Phase 3 uniform grid values `k · (R₀ / M)` (`k ≤ M`). -/
noncomputable def gridSeq (eps R₀ : ℝ) (k : ℕ) : ℝ :=
  (k : ℝ) * (R₀ / (gridCount eps : ℝ))

/-- Full 4-phase `(1 + ε)`-approximate distance query on `MapMatchingDS`. -/
noncomputable def query (ds : MapMatchingDS P hconn t eps) (Q : PolygonalCurve Point2) : ℝ :=
  if ds.mmqZeroMatch Q then 0
  else
    let dec := ds.mmqDecide Q
    let brRad := approxBracket dec ds.radSeq (Fintype.card V)
    let brZ := approxBracket dec ds.zSeq ds.zSorted.length
    let brCoord := parallelBinaryBracket dec (ds.coordSeqs Q) (Fintype.card V)
    let aStar := max (max brRad.1 brZ.1) brCoord.1
    let bStar := min (min brRad.2 brZ.2) brCoord.2
    let R₀ := ds.coarseUpper Q aStar bStar
    let brFin := approxBracket dec (gridSeq eps R₀) (gridCount eps + 1)
    match brFin.2 with
    | ⊤ => R₀
    | (b : ℝ) => (1 + epsEff eps / 2) * b

/-- Concrete exact step count of `MapMatchingDS.query`. -/
noncomputable def querySteps (ds : MapMatchingDS P hconn t eps) (Q : PolygonalCurve Point2) : ℕ :=
  let dec := ds.mmqDecide Q
  let decSteps := ds.mmqDecideSteps Q
  let brRad := approxBracket dec ds.radSeq (Fintype.card V)
  let brZ := approxBracket dec ds.zSeq ds.zSorted.length
  let brCoord := parallelBinaryBracket dec (ds.coordSeqs Q) (Fintype.card V)
  let aStar := max (max brRad.1 brZ.1) brCoord.1
  let bStar := min (min brRad.2 brZ.2) brCoord.2
  let R₀ := ds.coarseUpper Q aStar bStar
  let M := gridCount eps
  let radSt := approxBracketCalls dec ds.radSeq (Fintype.card V) *
    ((Finset.range (Fintype.card V)).sup fun k ↦ decSteps (ds.radSeq k))
  let zSt := approxBracketCalls dec ds.zSeq ds.zSorted.length *
    ((Finset.range ds.zSorted.length).sup fun k ↦ decSteps (ds.zSeq k))
  let coordSt := parallelBinaryBracketSteps dec decSteps (ds.coordSeqs Q) (Fintype.card V)
  let coarseSt := ds.coarseUpperSteps Q aStar bStar
  let finSt := approxBracketCalls dec (gridSeq eps R₀) (M + 1) *
    ((Finset.range (M + 1)).sup fun k ↦ decSteps (gridSeq eps R₀ k))
  ds.mmqZeroMatchSteps Q + radSt + zSt + coordSt + coarseSt + finSt

end MapMatchingDS

/-! ### Approximation and step-count proofs for an opaque `MapMatchingDS` -/

private theorem mapMatching_approx_of_spec {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {P : GeometricGraph V} {hconn : P.graph.Connected} (hn : 2 ≤ Fintype.card V)
    {t eps : ℝ} (h0 : 0 < eps)
    (ds : MapMatchingDS P hconn t eps)
    (hgrid_lo : ∀ (u v : V) (p q : Point2),
      minWalkFrechet P u v (segmentCurve p q) ≤ ds.gridDS.query u v p q)
    (hgrid_hi : ∀ (u v : V) (p q : Point2) (d : ℝ),
      minWalkFrechet P u v (segmentCurve p q) = (d : WithTop ℝ) →
      ds.gridDS.query u v p q ≤ (((1 + epsEff eps / 4) * d : ℝ) : WithTop ℝ))
    (hld_cov : ∀ S : Square2D, 0 < S.halfSide →
      ∀ p : SimpleGraph.MetricGraph (P.toWeightedGraph hconn),
        P.embed hconn p ∈ S.toSet →
        ∃ z ∈ ds.ldDS.query S, dist p z ≤ (epsEff eps / 16) * S.halfSide)
    (hld_edges : ∀ S : Square2D, 0 < S.halfSide →
      ∀ e ∈ P.graph.edgeSet, (epsEff eps / 16) * S.halfSide ≤ P.edgeLength e →
      (P.edgeSegment e ∩ S.toSet).Nonempty → e ∈ ds.ldDS.queryEdges S)
    (hld_valid : ∀ B ∈ ds.ldDS.boxes, ∀ e ∈ ds.ldDS.edgesAt B, e ∈ P.graph.edgeSet)
    (hpl3_eq : ds.ldDS.pl3 = DyadicPointLoc.build ds.ldDS.boxes)
    (hclus_q : ∀ S : Square2D, 0 < S.halfSide →
      ds.ldDS.clusterDS.query S = gonzalezCandidateSet P ((epsEff eps / 16) / 4) S)
    (hclus_cov : ∀ S : Square2D, 0 < S.halfSide →
      ∀ v : V, P.pos v ∈ S.toSet →
        ∃ z ∈ ds.ldDS.clusterDS.query S, P.vertexDist v z ≤ ((epsEff eps / 16) / 4) * S.halfSide)
    (hclus_rad : ds.ldDS.clusterDS.radii = gonzalezRadius P)
    (hrz_pos : 0 < ds.rZero)
    (hrz_le : ∀ e ∈ P.graph.edgeSet, ds.rZero ≤ P.edgeLength e)
    (hxLen : ds.xSorted.length = Fintype.card V)
    (hyLen : ds.ySorted.length = Fintype.card V)
    (hxSorted : ds.xSorted.Pairwise (· ≤ ·))
    (hySorted : ds.ySorted.Pairwise (· ≤ ·))
    (hxMem : ∀ v : V, P.pos v 0 ∈ ds.xSorted)
    (hyMem : ∀ v : V, P.pos v 1 ∈ ds.ySorted)
    (hzSorted : ds.zSorted.Pairwise (· ≤ ·))
    (hzMem : ∀ B ∈ ds.ldDS.boxes,
      (B.coord 2 : ℝ) * B.side / 2 ∈ ds.zSorted ∧
      ((B.coord 2 + 1 : ℤ) : ℝ) * B.side / 2 ∈ ds.zSorted)
    (Q : PolygonalCurve Point2) :
    minMetricGraphFrechet P hconn Q.eval ≤ ds.query Q ∧
    ds.query Q ≤ (1 + eps) * minMetricGraphFrechet P hconn Q.eval := by
  classical
  set opt := minMetricGraphFrechet P hconn Q.eval
  set δ := epsEff eps
  have hδ0 : 0 < δ := epsEff_pos h0
  have hδ1 : δ ≤ 1 / 2 := epsEff_le_half eps
  have hδ_le : δ ≤ eps := epsEff_le eps
  have hopt_nn : 0 ≤ opt := minMetricGraphFrechet_nonneg P hconn Q.eval
  by_cases hzm : ds.mmqZeroMatch Q = true
  · have hopt0 : opt = 0 :=
      (mmqZeroMatch_iff hn ds hgrid_lo hgrid_hi hrz_pos hrz_le hld_edges hld_valid hpl3_eq Q).mp hzm
    simp only [MapMatchingDS.query, hzm, ↓reduceIte, hopt0, mul_zero, le_rfl, and_self]
  · have hzm_f : ds.mmqZeroMatch Q = false := Bool.eq_false_iff.mpr hzm
    have hopt_ne0 : opt ≠ 0 := fun h0' ↦ hzm
      ((mmqZeroMatch_iff hn ds hgrid_lo hgrid_hi hrz_pos hrz_le hld_edges hld_valid hpl3_eq Q).mpr
        h0')
    have hopt_pos : 0 < opt := lt_of_le_of_ne hopt_nn (Ne.symm hopt_ne0)
    set n := Fintype.card V
    have hgetD_eq : ∀ (L : List ℝ) (k : ℕ) (hk : k < L.length), L.getD k 0 = L[k]'hk :=
      fun L k hk ↦ by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
    have hpw_getD : ∀ (L : List ℝ), L.Pairwise (· ≤ ·) →
        ∀ a b, a ≤ b → b < L.length → L.getD a 0 ≤ L.getD b 0 := by
      intro L hpw a b hab hb
      rw [hgetD_eq L a (lt_of_le_of_lt hab hb), hgetD_eq L b hb]
      rcases lt_or_eq_of_le hab with hlt | rfl
      · exact List.pairwise_iff_getElem.mp hpw a b (lt_trans hlt hb) hb hlt
      · exact le_rfl
    have hrad_mono : ∀ a b, a ≤ b → b < n → ds.radSeq a ≤ ds.radSeq b := by
      intro a b hab hb
      unfold MapMatchingDS.radSeq
      dsimp only
      rw [hclus_rad]
      have hne_a : gonzalezRadius P (n - a) ≠ ⊤ :=
        gonzalezRadius_ne_top P hconn (by omega) (by omega)
      have hne_b : gonzalezRadius P (n - b) ≠ ⊤ :=
        gonzalezRadius_ne_top P hconn (by omega) (by omega)
      cases hra : gonzalezRadius P (n - a) with
      | top => exact absurd hra hne_a
      | coe ra =>
        cases hrb : gonzalezRadius P (n - b) with
        | top => exact absurd hrb hne_b
        | coe rb =>
          have hanti : gonzalezRadius P (n - a) ≤ gonzalezRadius P (n - b) :=
            gonzalezRadius_anti P (by omega)
          rw [hra, hrb, WithTop.coe_le_coe] at hanti
          exact div_le_div_of_nonneg_right hanti (by positivity)
    have hz_mono : ∀ a b, a ≤ b → b < ds.zSorted.length → ds.zSeq a ≤ ds.zSeq b :=
      fun a b hab hb ↦ hpw_getD ds.zSorted hzSorted a b hab hb
    have hcoord_mono : ∀ (i : Fin (4 * (Q.numSegs + 1))), ∀ a b, a ≤ b → b < n →
        ds.coordSeqs Q i a ≤ ds.coordSeqs Q i b := by
      intro i a b hab hb
      unfold MapMatchingDS.coordSeqs
      dsimp only
      have hmod : i.1 % 4 = 0 ∨ i.1 % 4 = 1 ∨ i.1 % 4 = 2 ∨ i.1 % 4 = 3 := by omega
      rcases hmod with hm | hm | hm | hm
      · simp only [hm]
        have h1 := hpw_getD ds.xSorted hxSorted a b hab (hxLen.symm ▸ hb)
        linarith
      · simp only [hm]
        have h1 := hpw_getD ds.xSorted hxSorted (n - 1 - b) (n - 1 - a) (by omega)
          (hxLen.symm ▸ by omega)
        linarith
      · simp only [hm]
        have h1 := hpw_getD ds.ySorted hySorted a b hab (hyLen.symm ▸ hb)
        linarith
      · simp only [hm]
        have h1 := hpw_getD ds.ySorted hySorted (n - 1 - b) (n - 1 - a) (by omega)
          (hyLen.symm ▸ by omega)
        linarith
    set dec := ds.mmqDecide Q
    have hdec_neg : ∀ r : ℝ, r ≤ 0 → dec r = false := fun r hr ↦ ds.mmqDecide_of_nonpos Q hr
    have hdec_yes : ∀ r : ℝ, 0 < r → opt ≤ r → dec r = true :=
      fun r hr hle ↦ mmqDecide_complete h0 ds hgrid_hi hld_cov Q hr hle
    have hdec_no : ∀ r : ℝ, 0 < r → dec r = true → opt ≤ (1 + δ / 2) * r :=
      fun r _ hd ↦ (mmqDecide_sound h0 ds hgrid_lo Q hd).2
    have hbrRad := (approxBracket_spec dec ds.radSeq n hrad_mono
      hopt_pos hdec_neg hdec_yes hdec_no).2
    have hbrZ := (approxBracket_spec dec ds.zSeq ds.zSorted.length hz_mono
      hopt_pos hdec_neg hdec_yes hdec_no).2
    have hbrCoord := parallelBinaryBracket_spec dec (ds.coordSeqs Q) n hcoord_mono
      hopt_pos hdec_neg hdec_yes hdec_no
    set brRad := approxBracket dec ds.radSeq n
    set brZ := approxBracket dec ds.zSeq ds.zSorted.length
    set brCoord := parallelBinaryBracket dec (ds.coordSeqs Q) n
    set aStar := max (max brRad.1 brZ.1) brCoord.1
    set bStar := min (min brRad.2 brZ.2) brCoord.2
    have haStar_nn : 0 ≤ aStar := le_trans hbrRad.1 (le_trans (le_max_left _ _) (le_max_left _ _))
    have haStar_lt : aStar < opt := max_lt (max_lt hbrRad.2.1 hbrZ.2.1) hbrCoord.2.1
    have haStar_rad : brRad.1 ≤ aStar := le_trans (le_max_left _ _) (le_max_left _ _)
    have haStar_z : brZ.1 ≤ aStar := le_trans (le_max_right _ _) (le_max_left _ _)
    have haStar_c : brCoord.1 ≤ aStar := le_max_right _ _
    have hbStar_rad : bStar ≤ brRad.2 := le_trans (min_le_left _ _) (min_le_left _ _)
    have hbStar_z : bStar ≤ brZ.2 := le_trans (min_le_left _ _) (min_le_right _ _)
    have hbStar_c : bStar ≤ brCoord.2 := min_le_right _ _
    have hbStar_spec : ∀ b : ℝ, bStar = (b : WithTop ℝ) →
        0 < b ∧ dec b = true ∧ opt ≤ (1 + δ / 2) * b := by
      intro b hb
      rcases min_choice (min brRad.2 brZ.2) brCoord.2 with h1 | h1
      · rcases min_choice brRad.2 brZ.2 with h2 | h2
        · exact hbrRad.2.2.1 b (by rw [← h2, ← h1]; exact hb)
        · exact hbrZ.2.2.1 b (by rw [← h2, ← h1]; exact hb)
      · exact hbrCoord.2.2.1 b (by rw [← h1]; exact hb)
    -- `coarseCandSet (Q.vert j) r` is invariant across `(aStar, bStar)`
    have hcoarse_const : ∀ {r₁ r₂ : ℝ},
        aStar < r₁ → (r₁ : WithTop ℝ) < bStar →
        aStar < r₂ → (r₂ : WithTop ℝ) < bStar →
        ∀ j : Fin (Q.numSegs + 1),
          ds.coarseCandSet (Q.vert j) r₁ = ds.coarseCandSet (Q.vert j) r₂ := by
      intro r₁ r₂ ha1 hb1 ha2 hb2 j
      have hr1 : 0 < r₁ := lt_of_le_of_lt haStar_nn ha1
      have hr2 : 0 < r₂ := lt_of_le_of_lt haStar_nn ha2
      have hze : ds.ldDS.queryEdges ⟨Q.vert j, 2 * r₁⟩ = ds.ldDS.queryEdges ⟨Q.vert j, 2 * r₂⟩ := by
        refine ldDS_queryEdges_eq_of_bracket ds hpl3_eq ?_ ha1 hb1 ha2 hb2 (Q.vert j)
        intro B hB
        obtain ⟨hlo_m, hhi_m⟩ := hzMem B hB
        obtain ⟨k1, hk1, hg1⟩ := List.mem_iff_getElem.mp hlo_m
        obtain ⟨k2, hk2, hg2⟩ := List.mem_iff_getElem.mp hhi_m
        have heq1 : ds.zSeq k1 = (B.coord 2 : ℝ) * B.side / 2 := by
          unfold MapMatchingDS.zSeq; rw [hgetD_eq ds.zSorted k1 hk1, hg1]
        have heq2 : ds.zSeq k2 = ((B.coord 2 + 1 : ℤ) : ℝ) * B.side / 2 := by
          unfold MapMatchingDS.zSeq; rw [hgetD_eq ds.zSorted k2 hk2, hg2]
        constructor
        · rcases hbrZ.2.2.2 k1 hk1 with hle | hge
          · exact Or.inl (le_trans (heq1 ▸ hle) haStar_z)
          · exact Or.inr (le_trans hbStar_z (heq1 ▸ hge))
        · rcases hbrZ.2.2.2 k2 hk2 with hle | hge
          · exact Or.inl (le_trans (heq2 ▸ hle) haStar_z)
          · exact Or.inr (le_trans hbStar_z (heq2 ▸ hge))
      have hcl : ds.ldDS.clusterDS.query ((Square2D.mk (Q.vert j) (2 * r₁)).scale 2) =
          ds.ldDS.clusterDS.query ((Square2D.mk (Q.vert j) (2 * r₂)).scale 2) := by
        have hS1_pos : 0 < ((Square2D.mk (Q.vert j) (2 * r₁)).scale 2).halfSide := by
          rw [Square2D.scale_halfSide]; change 0 < 2 * (2 * r₁); positivity
        have hS2_pos : 0 < ((Square2D.mk (Q.vert j) (2 * r₂)).scale 2).halfSide := by
          rw [Square2D.scale_halfSide]; change 0 < 2 * (2 * r₂); positivity
        rw [hclus_q _ hS1_pos, hclus_q _ hS2_pos]
        have hsc1 : ((δ / 16) / 4) * ((Square2D.mk (Q.vert j) (2 * r₁)).scale 2).halfSide =
            (δ / 16) * r₁ := by
          rw [Square2D.scale_halfSide]; change ((δ / 16) / 4) * (2 * (2 * r₁)) = _; ring
        have hsc2 : ((δ / 16) / 4) * ((Square2D.mk (Q.vert j) (2 * r₂)).scale 2).halfSide =
            (δ / 16) * r₂ := by
          rw [Square2D.scale_halfSide]; change ((δ / 16) / 4) * (2 * (2 * r₂)) = _; ring
        have hidx_eq : gonzalezIndex P ((δ / 16) * r₁) = gonzalezIndex P ((δ / 16) * r₂) := by
          rw [gonzalezIndex_eq_lowerBound P ((δ / 16) * r₁)
                (fun m ↦ decide ((((δ / 16) * r₁ : ℝ) : WithTop ℝ) ≤ gonzalezRadius P m))
                (fun _ _ _ ↦ decide_eq_true_iff),
              gonzalezIndex_eq_lowerBound P ((δ / 16) * r₂)
                (fun m ↦ decide ((((δ / 16) * r₂ : ℝ) : WithTop ℝ) ≤ gonzalezRadius P m))
                (fun _ _ _ ↦ decide_eq_true_iff)]
          refine lowerBound_congr _ _ 1 (n + 1) fun m hm1 hmn ↦ ?_
          have hk_lt : n - m < n := by omega
          have hnm : n - (n - m) = m := by omega
          have hne_m : gonzalezRadius P m ≠ ⊤ :=
            gonzalezRadius_ne_top P hconn hm1 (by omega)
          cases hrm : gonzalezRadius P m with
          | top => exact absurd hrm hne_m
          | coe rm =>
            have hrad_val : ds.radSeq (n - m) = rm / (δ / 16) := by
              unfold MapMatchingDS.radSeq
              dsimp only
              rw [hclus_rad, show Fintype.card V - (n - m) = m from hnm, hrm]
            have hiff1 : (δ / 16) * r₁ ≤ rm ↔ ¬ (rm / (δ / 16) < r₁) := by
              rw [not_lt, le_div_iff₀ (by positivity)]
              constructor <;> intro h <;> linarith
            have hiff2 : (δ / 16) * r₂ ≤ rm ↔ ¬ (rm / (δ / 16) < r₂) := by
              rw [not_lt, le_div_iff₀ (by positivity)]
              constructor <;> intro h <;> linarith
            have hlt_iff : rm / (δ / 16) < r₁ ↔ rm / (δ / 16) < r₂ := by
              rcases hbrRad.2.2.2 (n - m) hk_lt with hle | hge
              · rw [hrad_val] at hle
                exact iff_of_true (lt_of_le_of_lt (le_trans hle haStar_rad) ha1)
                  (lt_of_le_of_lt (le_trans hle haStar_rad) ha2)
              · rw [hrad_val] at hge
                have h1' : r₁ < rm / (δ / 16) :=
                  WithTop.coe_lt_coe.mp (lt_of_lt_of_le hb1 (le_trans hbStar_rad hge))
                have h2' : r₂ < rm / (δ / 16) :=
                  WithTop.coe_lt_coe.mp (lt_of_lt_of_le hb2 (le_trans hbStar_rad hge))
                exact iff_of_false (not_lt.mpr h1'.le) (not_lt.mpr h2'.le)
            refine decide_eq_decide.mpr ?_
            rw [WithTop.coe_le_coe, WithTop.coe_le_coe, hiff1, hiff2]
            exact not_congr hlt_iff
        have hsq_iff : ∀ v : V,
            P.pos v ∈ (((Square2D.mk (Q.vert j) (2 * r₁)).scale 2).scale 2).toSet ↔
            P.pos v ∈ (((Square2D.mk (Q.vert j) (2 * r₂)).scale 2).scale 2).toSet := by
          intro v
          obtain ⟨kx, hkx, hgx⟩ := List.mem_iff_getElem.mp (hxMem v)
          obtain ⟨ky, hky, hgy⟩ := List.mem_iff_getElem.mp (hyMem v)
          have hkx_n : kx < n := hxLen ▸ hkx
          have hky_n : ky < n := hyLen ▸ hky
          have hx_get : ds.xSorted.getD kx 0 = P.pos v 0 := by rw [hgetD_eq _ kx hkx, hgx]
          have hx_rev : ds.xSorted.getD (n - 1 - (n - 1 - kx)) 0 = P.pos v 0 := by
            rw [show n - 1 - (n - 1 - kx) = kx by omega, hx_get]
          have hy_get : ds.ySorted.getD ky 0 = P.pos v 1 := by rw [hgetD_eq _ ky hky, hgy]
          have hy_rev : ds.ySorted.getD (n - 1 - (n - 1 - ky)) 0 = P.pos v 1 := by
            rw [show n - 1 - (n - 1 - ky) = ky by omega, hy_get]
          have hno : ∀ (i : Fin (4 * (Q.numSegs + 1))), ∀ k < n,
              ds.coordSeqs Q i k ≤ r₁ ↔ ds.coordSeqs Q i k ≤ r₂ := by
            intro i k hk
            rcases hbrCoord.2.2.2 i k hk with hle | hge
            · exact iff_of_true (le_trans hle (le_trans haStar_c ha1.le))
                (le_trans hle (le_trans haStar_c ha2.le))
            · have h1' : ¬ ds.coordSeqs Q i k ≤ r₁ := not_le.mpr (WithTop.coe_lt_coe.mp
                (lt_of_lt_of_le hb1 (le_trans hbStar_c hge)))
              have h2' : ¬ ds.coordSeqs Q i k ≤ r₂ := not_le.mpr (WithTop.coe_lt_coe.mp
                (lt_of_lt_of_le hb2 (le_trans hbStar_c hge)))
              exact iff_of_false h1' h2'
          have h0_eq : ds.coordSeqs Q ⟨4 * j.1, by omega⟩ kx = (P.pos v 0 - Q.vert j 0) / 8 := by
            unfold MapMatchingDS.coordSeqs
            have hd : (4 * j.1) / 4 = j.1 := by omega
            have hm : (4 * j.1) % 4 = 0 := by omega
            simp only [hd, hm, hx_get]
          have h1_eq : ds.coordSeqs Q ⟨4 * j.1 + 1, by omega⟩ (n - 1 - kx) =
              (Q.vert j 0 - P.pos v 0) / 8 := by
            unfold MapMatchingDS.coordSeqs
            have hd : (4 * j.1 + 1) / 4 = j.1 := by omega
            have hm : (4 * j.1 + 1) % 4 = 1 := by omega
            simp only [hd, hm]
            change (Q.vert j 0 - ds.xSorted.getD (n - 1 - (n - 1 - kx)) 0) / 8 = _
            rw [hx_rev]
          have h2_eq : ds.coordSeqs Q ⟨4 * j.1 + 2, by omega⟩ ky =
              (P.pos v 1 - Q.vert j 1) / 8 := by
            unfold MapMatchingDS.coordSeqs
            have hd : (4 * j.1 + 2) / 4 = j.1 := by omega
            have hm : (4 * j.1 + 2) % 4 = 2 := by omega
            simp only [hd, hm, hy_get]
          have h3_eq : ds.coordSeqs Q ⟨4 * j.1 + 3, by omega⟩ (n - 1 - ky) =
              (Q.vert j 1 - P.pos v 1) / 8 := by
            unfold MapMatchingDS.coordSeqs
            have hd : (4 * j.1 + 3) / 4 = j.1 := by omega
            have hm : (4 * j.1 + 3) % 4 = 3 := by omega
            simp only [hd, hm]
            change (Q.vert j 1 - ds.ySorted.getD (n - 1 - (n - 1 - ky)) 0) / 8 = _
            rw [hy_rev]
          have h0i := hno ⟨4 * j.1, by omega⟩ kx hkx_n; rw [h0_eq] at h0i
          have h1i := hno ⟨4 * j.1 + 1, by omega⟩ (n - 1 - kx) (by omega); rw [h1_eq] at h1i
          have h2i := hno ⟨4 * j.1 + 2, by omega⟩ ky hky_n; rw [h2_eq] at h2i
          have h3i := hno ⟨4 * j.1 + 3, by omega⟩ (n - 1 - ky) (by omega); rw [h3_eq] at h3i
          simp only [Square2D.mem_toSet_iff, Square2D.scale_center, Square2D.scale_halfSide, abs_le]
          have heq8 : ∀ a b : ℝ,
              (-(2 * (2 * (2 * a))) ≤ b ∧ b ≤ 2 * (2 * (2 * a))) ↔
              (b / 8 ≤ a ∧ (-b) / 8 ≤ a) := fun a b ↦ by
            constructor <;> intro h <;> constructor <;> linarith
          rw [heq8 r₁, heq8 r₁, heq8 r₂, heq8 r₂]
          simp only [neg_sub]
          exact and_congr (and_congr h0i h1i) (and_congr h2i h3i)
        by_cases hle1 : gonzalezIndex P ((δ / 16) * r₁) ≤ 1
        · rw [gonzalezCandidateSet_of_le_one P ((δ / 16) / 4) _ (by rw [hsc1]; exact hle1),
              gonzalezCandidateSet_of_le_one P ((δ / 16) / 4) _
                (by rw [hsc2, ← hidx_eq]; exact hle1)]
        · have hgt1 : 1 < gonzalezIndex P
              (((δ / 16) / 4) * ((Square2D.mk (Q.vert j) (2 * r₁)).scale 2).halfSide) := by
            rw [hsc1]; omega
          have hgt2 : 1 < gonzalezIndex P
              (((δ / 16) / 4) * ((Square2D.mk (Q.vert j) (2 * r₂)).scale 2).halfSide) := by
            rw [hsc2, ← hidx_eq]; omega
          ext v
          rw [mem_gonzalezCandidateSet_of_one_lt P ((δ / 16) / 4) _ hgt1,
              mem_gonzalezCandidateSet_of_one_lt P ((δ / 16) / 4) _ hgt2]
          rw [hsc1, hsc2, hidx_eq]
          exact and_congr_right fun _ ↦ hsq_iff v
      exact ds.coarseCandSet_congr (Q.vert j) hcl hze
    -- Phase 2: `opt ≤ R₀ ≤ 12 * opt`
    set R₀ := ds.coarseUpper Q aStar bStar
    have hR0 : opt ≤ R₀ ∧ R₀ ≤ 12 * opt := by
      cases hb : bStar with
      | top =>
        have hmid_eq : max aStar 0 + 1 = aStar + 1 := by rw [max_eq_left haStar_nn]
        have hset : ∀ j : Fin (Q.numSegs + 1),
            ds.coarseCandSet (Q.vert j) (max aStar 0 + 1) = ds.coarseCandSet (Q.vert j) opt :=
          hcoarse_const (by rw [hmid_eq]; linarith) (by rw [hb]; exact WithTop.coe_lt_top _)
            haStar_lt (by rw [hb]; exact WithTop.coe_lt_top _)
        have hlo := coarseDP_sound ds hgrid_lo Q (max aStar 0 + 1)
        have hhi := coarseDP_le_twelve h0 ds hgrid_hi hclus_cov hld_edges Q hopt_pos hset
        cases hdp : ds.coarseDP Q (max aStar 0 + 1) with
        | top =>
          rw [hdp] at hhi; exact absurd hhi (not_le_of_gt (WithTop.coe_lt_top _))
        | coe R =>
          have hR0_eq : R₀ = R := by simp only [R₀, MapMatchingDS.coarseUpper, hb, hdp]
          rw [hdp, WithTop.coe_le_coe] at hlo hhi
          rw [hR0_eq]; exact ⟨hlo, hhi⟩
      | coe b =>
        obtain ⟨hb_pos, _, hb_opt⟩ := hbStar_spec b hb
        by_cases hcond : aStar < b ∧ 0 < (aStar + b) / 2
        · have hlo1 := coarseDP_sound ds hgrid_lo Q ((aStar + b) / 2)
          have hlo : (opt : WithTop ℝ) ≤
              min (ds.coarseDP Q ((aStar + b) / 2)) (((1 + δ / 2) * b : ℝ) : WithTop ℝ) :=
            le_min hlo1 (WithTop.coe_le_coe.mpr hb_opt)
          have hhi : min (ds.coarseDP Q ((aStar + b) / 2)) (((1 + δ / 2) * b : ℝ) : WithTop ℝ) ≤
              ((12 * opt : ℝ) : WithTop ℝ) := by
            by_cases hbo : b ≤ opt
            · exact le_trans (min_le_right _ _) (WithTop.coe_le_coe.mpr (by nlinarith))
            · push Not at hbo
              have hset := hcoarse_const (r₁ := (aStar + b) / 2) (r₂ := opt)
                (by linarith [hcond.1])
                (by rw [hb, WithTop.coe_lt_coe]; linarith [hcond.1])
                haStar_lt (by rw [hb, WithTop.coe_lt_coe]; exact hbo)
              exact le_trans (min_le_left _ _)
                (coarseDP_le_twelve h0 ds hgrid_hi hclus_cov hld_edges Q hopt_pos hset)
          cases hm : min (ds.coarseDP Q ((aStar + b) / 2))
              (((1 + δ / 2) * b : ℝ) : WithTop ℝ) with
          | top =>
            rw [hm] at hhi; exact absurd hhi (not_le_of_gt (WithTop.coe_lt_top _))
          | coe R =>
            have hR0_eq : R₀ = R := by
              simp only [R₀, MapMatchingDS.coarseUpper, hb, hcond]
              change (match min (ds.coarseDP Q ((aStar + b) / 2))
                (((1 + δ / 2) * b : ℝ) : WithTop ℝ) with | ⊤ => 0 | (R : ℝ) => R) = R
              rw [hm]
            rw [hm, WithTop.coe_le_coe] at hlo hhi
            rw [hR0_eq]; exact ⟨hlo, hhi⟩
        · have hR0_eq : R₀ = (1 + δ / 2) * b := by
            simp only [R₀, MapMatchingDS.coarseUpper, hb, hcond, ↓reduceIte]; rfl
          have hba : b ≤ aStar := by
            by_contra hlt; push Not at hlt
            exact hcond ⟨hlt, by linarith⟩
          rw [hR0_eq]
          exact ⟨hb_opt, by nlinarith⟩
    -- Phase 3: uniform grid `approxBracket` on `[0, R₀]`
    set M := MapMatchingDS.gridCount eps
    have hM_pos : (0 : ℝ) < (M : ℝ) := by
      dsimp only [M, MapMatchingDS.gridCount]; exact_mod_cast Nat.succ_pos _
    have hM_ge : 48 / δ ≤ (M : ℝ) := by
      have h1 : 48 / δ ≤ (Nat.ceil (48 / δ) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (48 / δ) : ℝ) ≤ (M : ℝ) := by
        dsimp only [M, MapMatchingDS.gridCount]; exact_mod_cast Nat.le_succ _
      exact le_trans h1 h2
    have hgrid_mono : ∀ a b, a ≤ b → b < M + 1 →
        MapMatchingDS.gridSeq eps R₀ a ≤ MapMatchingDS.gridSeq eps R₀ b := by
      intro a b hab _
      unfold MapMatchingDS.gridSeq
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hab) (div_nonneg (by linarith) hM_pos.le)
    have hbrFin := (approxBracket_spec dec (MapMatchingDS.gridSeq eps R₀) (M + 1)
      hgrid_mono hopt_pos hdec_neg hdec_yes hdec_no).2
    set brFin := approxBracket dec (MapMatchingDS.gridSeq eps R₀) (M + 1)
    have hgrid_M : MapMatchingDS.gridSeq eps R₀ M = R₀ := by
      unfold MapMatchingDS.gridSeq
      exact mul_div_cancel₀ R₀ hM_pos.ne'
    have hbFin_le_R0 : brFin.2 ≤ (R₀ : WithTop ℝ) := by
      rcases hbrFin.2.2.2 M (Nat.lt_succ_self M) with hle | hge
      · rw [hgrid_M] at hle; linarith [hbrFin.2.1, hR0.1]
      · rwa [hgrid_M] at hge
    cases hbf : brFin.2 with
    | top =>
      rw [hbf] at hbFin_le_R0
      exact absurd hbFin_le_R0 (not_le_of_gt (WithTop.coe_lt_top _))
    | coe bF =>
      have hq_eq : ds.query Q = (1 + δ / 2) * bF := by
        simp only [MapMatchingDS.query, hzm_f, Bool.false_eq_true, ↓reduceIte]
        change (match brFin.2 with | ⊤ => R₀ | (b : ℝ) => (1 + δ / 2) * b) = (1 + δ / 2) * bF
        rw [hbf]
      obtain ⟨_, _, hopt_le_ans⟩ := hbrFin.2.2.1 bF hbf
      have hbF_le : bF ≤ opt + R₀ / (M : ℝ) := by
        set k0 : ℕ := Nat.floor (opt * (M : ℝ) / R₀)
        by_cases hk : k0 + 1 ≤ M
        · have hlt_M1 : k0 + 1 < M + 1 := by omega
          have hgt_opt : opt < MapMatchingDS.gridSeq eps R₀ (k0 + 1) := by
            unfold MapMatchingDS.gridSeq
            have hfl : opt * (M : ℝ) / R₀ < (k0 : ℝ) + 1 := Nat.lt_floor_add_one _
            have hR0_pos : 0 < R₀ := lt_of_lt_of_le hopt_pos hR0.1
            have hmul := mul_lt_mul_of_pos_right hfl (div_pos hR0_pos hM_pos)
            have heq : (opt * (M : ℝ) / R₀) * (R₀ / (M : ℝ)) = opt := by
              field_simp [hR0_pos.ne', hM_pos.ne']
            rw [heq] at hmul
            simpa [Nat.cast_add, Nat.cast_one] using hmul
          rcases hbrFin.2.2.2 (k0 + 1) hlt_M1 with hle | hge
          · linarith [hbrFin.2.1]
          · rw [hbf, WithTop.coe_le_coe] at hge
            unfold MapMatchingDS.gridSeq at hge
            have hfl_le : (k0 : ℝ) ≤ opt * (M : ℝ) / R₀ :=
              Nat.floor_le (by have := lt_of_lt_of_le hopt_pos hR0.1; positivity)
            have hR0_pos : 0 < R₀ := lt_of_lt_of_le hopt_pos hR0.1
            have hmul := mul_le_mul_of_nonneg_right (show ((k0 + 1 : ℕ) : ℝ) ≤
              opt * (M : ℝ) / R₀ + 1 by push_cast; linarith) (div_nonneg hR0_pos.le hM_pos.le)
            have heq : (opt * (M : ℝ) / R₀ + 1) * (R₀ / (M : ℝ)) = opt + R₀ / (M : ℝ) := by
              field_simp [hR0_pos.ne', hM_pos.ne']
            linarith
        · have hM_le_k0 : (M : ℝ) ≤ (k0 : ℝ) := by exact_mod_cast (show M ≤ k0 by omega)
          have hfl_le : (k0 : ℝ) ≤ opt * (M : ℝ) / R₀ :=
            Nat.floor_le (by have := lt_of_lt_of_le hopt_pos hR0.1; positivity)
          have hR0_pos : 0 < R₀ := lt_of_lt_of_le hopt_pos hR0.1
          have hR0_le_opt : R₀ ≤ opt := by
            have h1 : (M : ℝ) ≤ opt * (M : ℝ) / R₀ := le_trans hM_le_k0 hfl_le
            rw [le_div_iff₀ hR0_pos] at h1
            nlinarith
          rw [hbf, WithTop.coe_le_coe] at hbFin_le_R0
          have hnn : 0 ≤ R₀ / (M : ℝ) := div_nonneg hR0_pos.le hM_pos.le
          linarith
      have hR0_div : R₀ / (M : ℝ) ≤ (δ / 4) * opt := by
        rw [div_le_iff₀ hM_pos]
        have h1 : 12 * opt ≤ (δ / 4) * opt * (48 / δ) := by
          have : (δ / 4) * opt * (48 / δ) = 12 * opt := by field_simp [hδ0.ne']; ring
          linarith
        have h2 : (δ / 4) * opt * (48 / δ) ≤ (δ / 4) * opt * (M : ℝ) :=
          mul_le_mul_of_nonneg_left hM_ge (by positivity)
        linarith [hR0.2]
      have hans_le : (1 + δ / 2) * bF ≤ (1 + eps) * opt := by
        have h1 : bF ≤ (1 + δ / 4) * opt := by linarith
        have h2 : (1 + δ / 2) * (1 + δ / 4) ≤ 1 + δ := by nlinarith
        calc (1 + δ / 2) * bF
            ≤ (1 + δ / 2) * ((1 + δ / 4) * opt) := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = ((1 + δ / 2) * (1 + δ / 4)) * opt := by ring
          _ ≤ (1 + δ) * opt := mul_le_mul_of_nonneg_right h2 hopt_pos.le
          _ ≤ (1 + eps) * opt := mul_le_mul_of_nonneg_right (by linarith) hopt_pos.le
      rw [hq_eq]
      exact ⟨hopt_le_ans, hans_le⟩

private theorem mapMatching_steps_of_spec {V : Type*} [Fintype V] [DecidableEq V]
    {P : GeometricGraph V} {hconn : P.graph.Connected}
    {lam : ℕ} (hlam : 1 ≤ lam) {t eps : ℝ} (ht : 1 ≤ t) (h0 : 0 < eps) (h1 : eps < 1)
    (hn : 2 ≤ Fintype.card V)
    (ds : MapMatchingDS P hconn t eps)
    (hrz_pos : 0 < ds.rZero)
    (hzLen_le : ds.zSorted.length ≤ 16 * P.complexity)
    (hgrid_st : ∀ u v : V,
      (ds.gridDS.querySteps u v : ℝ) ≤
        9 * 10 ^ 7 * (((8 * lam : ℕ) : ℝ) / (epsEff eps / 4)) * Real.sqrt P.complexity)
    (hclus_card : ∀ S : Square2D, 0 < S.halfSide →
      ((ds.ldDS.clusterDS.query S).card : ℝ) ≤ 82 * (t / ((epsEff eps / 16) / 4)) ^ 2)
    (hld_card : ∀ S : Square2D, 0 < S.halfSide →
      ((ds.ldDS.query S).card : ℝ) ≤
        1312 * (t / (epsEff eps / 16)) ^ 2 + 30240000 * (lam : ℝ) / (epsEff eps / 16) ^ 3)
    (hld_ecard : ∀ S : Square2D, 0 < S.halfSide →
      ((ds.ldDS.queryEdges S).card : ℝ) ≤
        4320000 * (lam : ℝ) / (epsEff eps / 16) ^ 2)
    (hld_st : ∀ S : Square2D, 0 < S.halfSide →
      (ds.ldDS.querySteps S : ℝ) ≤
        40 * ((Nat.log 2 (16 * P.complexity + 9) + 1 : ℕ) : ℝ) +
          650000 * (t / (epsEff eps / 16)) ^ 2 + 30240000 * (lam : ℝ) / (epsEff eps / 16) ^ 3)
    (Q : PolygonalCurve Point2) :
    (ds.querySteps Q : ℝ) ≤
      10 ^ 40 * phi lam t eps * ((lam : ℝ) / eps) * (Q.numVerts : ℝ) * Real.sqrt P.complexity *
        ((Nat.log 2 (Q.numVerts * P.complexity + 2) + 1 : ℕ) : ℝ) *
        (((Nat.log 2 (P.complexity + 2) + 1 : ℕ) : ℝ) ^ 2 +
          phi lam t eps * ((Nat.log 2 (P.complexity + 2) + 1 : ℕ) : ℝ) +
          phi lam t eps * ((lam : ℝ) / eps)) := by
  classical
  set n := Fintype.card V
  set m := Q.numVerts
  set T : ℝ := 10 ^ 35 * phi lam t eps * ((lam : ℝ) / eps) * (m : ℝ) * Real.sqrt P.complexity
  set Ln : ℝ := ((Nat.log 2 (P.complexity + 2) + 1 : ℕ) : ℝ)
  set Lmn : ℝ := ((Nat.log 2 (m * P.complexity + 2) + 1 : ℕ) : ℝ)
  set F : ℝ := Ln ^ 2 + phi lam t eps * Ln + phi lam t eps * ((lam : ℝ) / eps)
  have hcomp_ge_n : n ≤ P.complexity := by rw [GeometricGraph.complexity_eq]; omega
  have hcomp_ge2 : 2 ≤ P.complexity := by omega
  have hsqrt_ge1 : 1 ≤ Real.sqrt P.complexity := by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]
    have : (1 : ℝ) ≤ (P.complexity : ℝ) := by exact_mod_cast (show 1 ≤ P.complexity by omega)
    linarith
  have hlamR : (1 : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hlam
  have h1e : 1 ≤ 1 / eps := (one_le_div h0).mpr h1.le
  have hlam_e : 1 ≤ (lam : ℝ) / eps := by
    rw [div_eq_mul_one_div]; exact one_le_mul_of_one_le_of_one_le hlamR h1e
  have hphi_ge1 : 1 ≤ phi lam t eps := one_le_phi hlam h0 h1
  have hm_ge1_nat : 1 ≤ m := by rw [show m = Q.numSegs + 1 from Q.numVerts_eq]; omega
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge1_nat
  have hLn_ge1 : 1 ≤ Ln := by dsimp only [Ln]; exact_mod_cast Nat.succ_pos _
  have hLmn_ge1 : 1 ≤ Lmn := by dsimp only [Lmn]; exact_mod_cast Nat.succ_pos _
  have hT_ge1 : 1 ≤ T := by
    have h1' : 1 ≤ phi lam t eps * ((lam : ℝ) / eps) * (m : ℝ) * Real.sqrt P.complexity :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hphi_ge1 hlam_e) hm_ge1)
        hsqrt_ge1
    dsimp only [T]; nlinarith
  have hT_nn : 0 ≤ T := by linarith
  have hF_ge1 : 1 ≤ F := by
    have h1' : 1 ≤ Ln ^ 2 := by nlinarith
    have h2' : 0 ≤ phi lam t eps * Ln := by positivity
    have h3' : 0 ≤ phi lam t eps * ((lam : ℝ) / eps) := by positivity
    dsimp only [F]; linarith
  have hLn_le_F : Ln ≤ F := by
    have h1' : Ln ≤ Ln ^ 2 := by nlinarith
    have h2' : 0 ≤ phi lam t eps * Ln := by positivity
    have h3' : 0 ≤ phi lam t eps * ((lam : ℝ) / eps) := by positivity
    dsimp only [F]; linarith
  have hLmnF_ge1 : 1 ≤ Lmn * F := one_le_mul_of_one_le_of_one_le hLmn_ge1 hF_ge1
  have hdec_le : ∀ r : ℝ, (ds.mmqDecideSteps Q r : ℝ) ≤ T := fun r ↦
    mmqDecideSteps_le hlam ht h0 h1 hn ds hgrid_st hld_card hld_st Q r
  have hsup_le : ∀ (N : ℕ) (f : ℕ → ℝ),
      (((Finset.range N).sup fun k ↦ ds.mmqDecideSteps Q (f k) : ℕ) : ℝ) ≤ T := by
    intro N f
    by_cases hne : (Finset.range N).Nonempty
    · obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup (Finset.range N) hne
        (fun k ↦ ds.mmqDecideSteps Q (f k))
      rw [hk]; exact hdec_le _
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp [hT_nn]
  -- 1. Phase 0: `mmqZeroMatchSteps`
  have hst0 : (ds.mmqZeroMatchSteps Q : ℝ) ≤ T :=
    mmqZeroMatchSteps_le hlam ht h0 h1 hn ds hrz_pos hgrid_st hld_ecard hld_st Q
  -- 2. Phase 1a: `radSt`
  have hlog_n : ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ Ln := by
    dsimp only [Ln]
    exact_mod_cast Nat.add_le_add_right (Nat.log_mono_right (by omega : n ≤ P.complexity + 2)) 1
  have hst_rad :
      ((approxBracketCalls (ds.mmqDecide Q) ds.radSeq n *
        ((Finset.range n).sup fun k ↦ ds.mmqDecideSteps Q (ds.radSeq k)) : ℕ) : ℝ) ≤
      Ln * T := by
    rw [Nat.cast_mul]
    have hcalls : (approxBracketCalls (ds.mmqDecide Q) ds.radSeq n : ℝ) ≤ Ln :=
      le_trans (by exact_mod_cast approxBracketCalls_le _ _ _) hlog_n
    exact mul_le_mul hcalls (hsup_le _ _) (Nat.cast_nonneg _) (by linarith)
  -- 3. Phase 1b: `zSt`
  have hlog_z : ((Nat.log 2 ds.zSorted.length + 1 : ℕ) : ℝ) ≤ 5 * Ln := by
    have hnat : Nat.log 2 ds.zSorted.length + 1 ≤ 5 * (Nat.log 2 (P.complexity + 2) + 1) := by
      have h1' : Nat.log 2 ds.zSorted.length ≤ Nat.log 2 (16 * P.complexity) :=
        Nat.log_mono_right hzLen_le
      have hlt : 16 * P.complexity < 2 ^ (Nat.log 2 (P.complexity + 2) + 5) := by
        have hb := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (P.complexity + 2)
        have hpow : 2 ^ (Nat.log 2 (P.complexity + 2) + 5) =
            16 * 2 ^ (Nat.log 2 (P.complexity + 2) + 1) := by ring
        omega
      have h2' : Nat.log 2 (16 * P.complexity) ≤ Nat.log 2 (P.complexity + 2) + 4 := by
        by_contra hgt; push Not at hgt
        have hge : Nat.log 2 (P.complexity + 2) + 5 ≤ Nat.log 2 (16 * P.complexity) := by omega
        have hp1 : 2 ^ (Nat.log 2 (P.complexity + 2) + 5) ≤ 2 ^ Nat.log 2 (16 * P.complexity) :=
          Nat.pow_le_pow_right (by norm_num) hge
        have hp2 : 2 ^ Nat.log 2 (16 * P.complexity) ≤ 16 * P.complexity :=
          Nat.pow_log_le_self 2 (by omega)
        omega
      omega
    dsimp only [Ln]
    exact_mod_cast hnat
  have hst_z :
      ((approxBracketCalls (ds.mmqDecide Q) ds.zSeq ds.zSorted.length *
        ((Finset.range ds.zSorted.length).sup fun k ↦ ds.mmqDecideSteps Q (ds.zSeq k)) : ℕ) : ℝ) ≤
      5 * Ln * T := by
    rw [Nat.cast_mul]
    have hcalls : (approxBracketCalls (ds.mmqDecide Q) ds.zSeq ds.zSorted.length : ℝ) ≤ 5 * Ln :=
      le_trans (by exact_mod_cast approxBracketCalls_le _ _ _) hlog_z
    exact mul_le_mul hcalls (hsup_le _ _) (Nat.cast_nonneg _) (by linarith)
  -- 4. Phase 1c: `coordSt`
  have hst_coord :
      (parallelBinaryBracketSteps (ds.mmqDecide Q) (ds.mmqDecideSteps Q) (ds.coordSeqs Q) n : ℝ) ≤
      6 * Ln * Lmn * T := by
    have hpb := parallelBinaryBracketSteps_le (ds.mmqDecide Q) (ds.mmqDecideSteps Q)
      (ds.coordSeqs Q) n hT_nn hdec_le
    have hK_eq : 4 * (Q.numSegs + 1) = 4 * m := by rw [show m = Q.numSegs + 1 from Q.numVerts_eq]
    have hpb' : (parallelBinaryBracketSteps (ds.mmqDecide Q) (ds.mmqDecideSteps Q)
          (ds.coordSeqs Q) n : ℝ) ≤
        ((Nat.log 2 n + 1 : ℕ) : ℝ) * (((Nat.log 2 (4 * m + 1) + 1 : ℕ) : ℝ) *
          (((4 * m + 1 : ℕ) : ℝ) + T)) := by
      simpa only [hK_eq] using hpb
    have hlogK : ((Nat.log 2 (4 * m + 1) + 1 : ℕ) : ℝ) ≤ 3 * Lmn := by
      have hnat : Nat.log 2 (4 * m + 1) + 1 ≤ 3 * (Nat.log 2 (m * P.complexity + 2) + 1) := by
        have hlt : 4 * m + 1 < 2 ^ (Nat.log 2 (m * P.complexity + 2) + 3) := by
          have hb : m * P.complexity + 2 < 2 ^ (Nat.log 2 (m * P.complexity + 2) + 1) :=
            Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (m * P.complexity + 2)
          have hpow : 2 ^ (Nat.log 2 (m * P.complexity + 2) + 3) =
              4 * 2 ^ (Nat.log 2 (m * P.complexity + 2) + 1) := by ring
          have hm2 : m * 2 ≤ m * P.complexity := Nat.mul_le_mul_left m hcomp_ge2
          omega
        have hle : Nat.log 2 (4 * m + 1) ≤ Nat.log 2 (m * P.complexity + 2) + 2 := by
          by_contra hgt; push Not at hgt
          have hge : Nat.log 2 (m * P.complexity + 2) + 3 ≤ Nat.log 2 (4 * m + 1) := by omega
          have hp1 : 2 ^ (Nat.log 2 (m * P.complexity + 2) + 3) ≤ 2 ^ Nat.log 2 (4 * m + 1) :=
            Nat.pow_le_pow_right (by norm_num) hge
          have hp2 : 2 ^ Nat.log 2 (4 * m + 1) ≤ 4 * m + 1 := Nat.pow_log_le_self 2 (by omega)
          omega
        omega
      dsimp only [Lmn]
      exact_mod_cast hnat
    have hK_le_T : ((4 * m + 1 : ℕ) : ℝ) ≤ T := by
      have hm_le_T : (m : ℝ) ≤ T / 10 ^ 35 := by
        have h1' : 1 ≤ phi lam t eps * ((lam : ℝ) / eps) * Real.sqrt P.complexity :=
          one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hphi_ge1 hlam_e) hsqrt_ge1
        have hmul := mul_le_mul_of_nonneg_left h1' (show (0 : ℝ) ≤ (m : ℝ) by positivity)
        dsimp only [T]
        linarith [show (m : ℝ) * (phi lam t eps * ((lam : ℝ) / eps) * Real.sqrt P.complexity) =
          phi lam t eps * ((lam : ℝ) / eps) * (m : ℝ) * Real.sqrt P.complexity by ring]
      push_cast; linarith
    calc (parallelBinaryBracketSteps (ds.mmqDecide Q) (ds.mmqDecideSteps Q)
            (ds.coordSeqs Q) n : ℝ)
        ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) * (((Nat.log 2 (4 * m + 1) + 1 : ℕ) : ℝ) *
            (((4 * m + 1 : ℕ) : ℝ) + T)) := hpb'
      _ ≤ Ln * ((3 * Lmn) * (T + T)) :=
          mul_le_mul hlog_n
            (mul_le_mul hlogK (by linarith) (by positivity) (by positivity))
            (by positivity) (by positivity)
      _ = 6 * Ln * Lmn * T := by ring
  -- 5. Phase 2: `coarseSt`
  set brRad := approxBracket (ds.mmqDecide Q) ds.radSeq n
  set brZ := approxBracket (ds.mmqDecide Q) ds.zSeq ds.zSorted.length
  set brCoord := parallelBinaryBracket (ds.mmqDecide Q) (ds.coordSeqs Q) n
  set aStar := max (max brRad.1 brZ.1) brCoord.1
  set bStar := min (min brRad.2 brZ.2) brCoord.2
  have hst_coarse : (ds.coarseUpperSteps Q aStar bStar : ℝ) ≤ T := by
    unfold MapMatchingDS.coarseUpperSteps
    cases bStar with
    | top =>
      exact coarseDPSteps_le hlam ht h0 h1 hn ds hgrid_st hclus_card hld_ecard hld_st Q
        (by linarith [le_max_right aStar 0])
    | coe b =>
      dsimp only
      split_ifs with hcond
      · exact coarseDPSteps_le hlam ht h0 h1 hn ds hgrid_st hclus_card hld_ecard hld_st Q hcond.2
      · simp only [Nat.cast_one]; exact hT_ge1
  -- 6. Phase 3: `finSt`
  set R₀ := ds.coarseUpper Q aStar bStar
  set M := MapMatchingDS.gridCount eps
  have hst_fin :
      ((approxBracketCalls (ds.mmqDecide Q) (MapMatchingDS.gridSeq eps R₀) (M + 1) *
        ((Finset.range (M + 1)).sup fun k ↦
          ds.mmqDecideSteps Q (MapMatchingDS.gridSeq eps R₀ k)) : ℕ) : ℝ) ≤
      99 * (phi lam t eps * ((lam : ℝ) / eps)) * T := by
    rw [Nat.cast_mul]
    have hlogM_nat : Nat.log 2 (M + 1) + 1 ≤ M + 1 := by
      have hlt : Nat.log 2 (M + 1) < M + 1 := by
        have hp : 2 ^ Nat.log 2 (M + 1) ≤ M + 1 := Nat.pow_log_le_self 2 (by omega)
        have hlt2 : Nat.log 2 (M + 1) < 2 ^ Nat.log 2 (M + 1) := Nat.lt_two_pow_self
        omega
      omega
    have hM_le : ((M + 1 : ℕ) : ℝ) ≤ 99 * (phi lam t eps * ((lam : ℝ) / eps)) := by
      have hinv := one_div_epsEff_le h0 h1
      have hδ0 : 0 < epsEff eps := epsEff_pos h0
      have hceil : (Nat.ceil (48 / epsEff eps) : ℝ) < 48 / epsEff eps + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have h48 : 48 / epsEff eps ≤ 96 / eps := by
        have := mul_le_mul_of_nonneg_left hinv (by norm_num : (0 : ℝ) ≤ 48)
        linarith [show 48 * (1 / epsEff eps) = 48 / epsEff eps by ring,
          show 48 * (2 / eps) = 96 / eps by ring]
      have h99 : ((M + 1 : ℕ) : ℝ) ≤ 99 / eps := by
        dsimp only [M, MapMatchingDS.gridCount]
        push_cast
        have h3 : 3 ≤ 3 / eps := by
          have := mul_le_mul_of_nonneg_left h1e (by norm_num : (0 : ℝ) ≤ 3)
          linarith [show 3 * (1 / eps) = 3 / eps by ring]
        linarith [show 96 / eps + 3 / eps = 99 / eps by ring]
      have hscale : 1 / eps ≤ phi lam t eps * ((lam : ℝ) / eps) := by
        have h1' : 1 / eps ≤ (lam : ℝ) / eps := by
          rw [div_eq_mul_one_div (lam : ℝ)]; exact le_mul_of_one_le_left (by positivity) hlamR
        exact le_trans h1' (le_mul_of_one_le_left (by positivity) hphi_ge1)
      linarith [show 99 / eps = 99 * (1 / eps) by ring]
    have hcalls1 :
        (approxBracketCalls (ds.mmqDecide Q) (MapMatchingDS.gridSeq eps R₀) (M + 1) : ℝ) ≤
          ((Nat.log 2 (M + 1) + 1 : ℕ) : ℝ) := by
      exact_mod_cast approxBracketCalls_le (ds.mmqDecide Q) (MapMatchingDS.gridSeq eps R₀) (M + 1)
    have hcalls2 : ((Nat.log 2 (M + 1) + 1 : ℕ) : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by
      exact_mod_cast hlogM_nat
    have hcalls : (approxBracketCalls (ds.mmqDecide Q) (MapMatchingDS.gridSeq eps R₀) (M + 1) : ℝ) ≤
        99 * (phi lam t eps * ((lam : ℝ) / eps)) :=
      le_trans hcalls1 (le_trans hcalls2 hM_le)
    exact mul_le_mul hcalls (hsup_le _ _) (Nat.cast_nonneg _) (by positivity)
  -- Sum all 6 phases into the `thm:main` bound
  have h1_scale : T ≤ T * Lmn * F := by
    have := mul_le_mul_of_nonneg_left hLmnF_ge1 hT_nn; linarith
  have hLn_scale : Ln * T ≤ T * Lmn * F := by
    have h1' : Ln ≤ Lmn * F := le_trans hLn_le_F (le_mul_of_one_le_left (by positivity) hLmn_ge1)
    have := mul_le_mul_of_nonneg_left h1' hT_nn; linarith
  have hLnLmn_scale : Ln * Lmn * T ≤ T * Lmn * F := by
    have h1' : Ln * Lmn ≤ Lmn * F := by
      have := mul_le_mul_of_nonneg_left hLn_le_F (show 0 ≤ Lmn by positivity); linarith
    have := mul_le_mul_of_nonneg_left h1' hT_nn; linarith
  have hphi_scale : phi lam t eps * ((lam : ℝ) / eps) * T ≤ T * Lmn * F := by
    have h1' : phi lam t eps * ((lam : ℝ) / eps) ≤ F := by
      have hnn1 : 0 ≤ Ln ^ 2 := by positivity
      have hnn2 : 0 ≤ phi lam t eps * Ln := by positivity
      dsimp only [F]; linarith
    have h2' : phi lam t eps * ((lam : ℝ) / eps) ≤ Lmn * F :=
      le_trans h1' (le_mul_of_one_le_left (by positivity) hLmn_ge1)
    have := mul_le_mul_of_nonneg_left h2' hT_nn; linarith
  have hsum_all : (ds.querySteps Q : ℝ) ≤ 113 * (T * Lmn * F) := by
    unfold MapMatchingDS.querySteps
    simp only [Nat.cast_add]
    linarith
  have hTLF_nn : 0 ≤ T * Lmn * F := by positivity
  have hfinal_eq : 10 ^ 40 * phi lam t eps * ((lam : ℝ) / eps) * (m : ℝ) * Real.sqrt P.complexity *
      Lmn * F = 10 ^ 5 * (T * Lmn * F) := by
    dsimp only [T]; ring
  rw [hfinal_eq]
  linarith

/-! ### Main theorem (`thm:main`, `main.tex:226-239, 1044-1092`, distance queries) -/

/-- **Theorem 1 (`thm:main`, `main.tex:226-239, 1044-1092`, distance queries)**:
Given a `λ`-low-density `t`-spanner `P = (V, E)` of complexity `n = |V| + |E|`
(`1 ≤ λ`, `1 ≤ t`, `2 ≤ |V|`) and a fixed `0 < ε < 1`, with
`χ(ε) = (1 / ε²) log(1 / ε)` and `φ = (λ / ε³ + t² / ε²)²`, there exists a concrete
data structure `ds : MapMatchingDS P hconn t eps` achieving:
- `(1 + ε)`-approximate continuous metric-graph map-matching distance queries (`prob:mmq`):
  `minMetricGraphFrechet P hconn Q.eval ≤ ds.query Q` and
  `ds.query Q ≤ (1 + ε) * minMetricGraphFrechet P hconn Q.eval`
  for every query polygonal curve `Q`,
- Space `O(λ · max(1, χ(ε))² · n^{3/2})`,
- Preprocessing `O(λ · max(1, χ(ε))² · n^{3/2})` single-segment Fréchet calls
  (hence `O(λ · max(1, χ(ε))² · n^{5/2} log n)` total preprocessing work),
- Decision query time `O(φ · (λ / ε) · m √n)` (`ds.mmqDecideSteps Q r`),
- Optimization distance query time
  `O(φ · (λ / ε) · m √n · log(m n) · (log² n + φ log n + φ · (λ / ε)))`.

(The `O(ℓ / ε)` path-reporting subclaim of `thm:main` is intentionally omitted because its proof at
`main.tex:1086-1091` relies on the unconditionally refuted subpath-optimality and grid-snapping
lemmas at `main.tex:720-743`; see `ReportingAudit.lean`.) -/
theorem theorem_main {V : Type*} [Fintype V] [DecidableEq V]
    (P : GeometricGraph V)
    {lam : ℕ} (hld : P.IsLowDensity lam) (hlam : 1 ≤ lam)
    {t : ℝ} (hspan : P.IsSpanner t) (ht : 1 ≤ t)
    (hn : 2 ≤ Fintype.card V)
    {eps : ℝ} (h0 : 0 < eps) (h1 : eps < 1) :
    let hconn := @GeometricGraph.IsSpanner.connected V P t hspan
      (Fintype.card_pos_iff.mp (by omega))
    ∃ ds : MapMatchingDS P hconn t eps,
      (∀ Q : PolygonalCurve Point2,
        minMetricGraphFrechet P hconn Q.eval ≤ ds.query Q ∧
        ds.query Q ≤ (1 + eps) * minMetricGraphFrechet P hconn Q.eval) ∧
      (ds.space : ℝ) ≤
        10 ^ 26 * (lam : ℝ) * (max 1 (chi eps)) ^ 2 * (P.complexity : ℝ) * Real.sqrt P.complexity ∧
      (ds.gridDS.segFrechetCalls : ℝ) ≤
        10 ^ 26 * (lam : ℝ) * (max 1 (chi eps)) ^ 2 * (P.complexity : ℝ) * Real.sqrt P.complexity ∧
      (∀ (Q : PolygonalCurve Point2) (r : ℝ),
        (ds.mmqDecideSteps Q r : ℝ) ≤
          10 ^ 35 * phi lam t eps * ((lam : ℝ) / eps) * (Q.numVerts : ℝ) *
            Real.sqrt P.complexity) ∧
      (∀ Q : PolygonalCurve Point2,
        (ds.querySteps Q : ℝ) ≤
          10 ^ 40 * phi lam t eps * ((lam : ℝ) / eps) * (Q.numVerts : ℝ) * Real.sqrt P.complexity *
            ((Nat.log 2 (Q.numVerts * P.complexity + 2) + 1 : ℕ) : ℝ) *
            (((Nat.log 2 (P.complexity + 2) + 1 : ℕ) : ℝ) ^ 2 +
              phi lam t eps * ((Nat.log 2 (P.complexity + 2) + 1 : ℕ) : ℝ) +
              phi lam t eps * ((lam : ℝ) / eps))) := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hconn : P.graph.Connected := hspan.connected
  set δ := epsEff eps
  have hδ0 : 0 < δ := epsEff_pos h0
  have hδ1 : δ ≤ 1 / 2 := epsEff_le_half eps
  have hlanky : P.IsLanky (8 * lam) := isLanky_eight_mul_of_isLowDensity P hld
  have h04 : 0 < δ / 4 := by positivity
  have h14 : δ / 4 ≤ 1 / 2 := by linarith
  have h016 : 0 < δ / 16 := by positivity
  have h116 : δ / 16 ≤ 1 := by linarith
  obtain ⟨gridDS, hgrid_q, hgrid_sp, hgrid_calls, hgrid_st⟩ :=
    lemma_grid_all P hlanky (by omega) hn h04 h14
  obtain ⟨ldDS, hld_q, hld_sp, hld_valid, hld_boxes, _, hpl3_eq, hclus_q, _, _, _, hclus_rad⟩ :=
    lemma_ld_ds P hld hspan ht h016 h116
  let leB : ℝ → ℝ → Bool := fun a b ↦ decide (a ≤ b)
  have hleB_trans : ∀ a b c, leB a b = true → leB b c = true → leB a c = true :=
    fun _ _ _ ha hb ↦ decide_eq_true (le_trans (of_decide_eq_true ha) (of_decide_eq_true hb))
  have hleB_tot : ∀ a b, (leB a b || leB b a) = true := fun a b ↦ by
    rcases le_total a b with h | h <;> simp [leB, h]
  let xList : List ℝ := ((Finset.univ : Finset V).toList.map fun v ↦ P.pos v 0).mergeSort leB
  let yList : List ℝ := ((Finset.univ : Finset V).toList.map fun v ↦ P.pos v 1).mergeSort leB
  let zRaw : List ℝ := ldDS.boxes.toList.flatMap fun B ↦
    [(B.coord 2 : ℝ) * B.side / 2, ((B.coord 2 + 1 : ℤ) : ℝ) * B.side / 2]
  let zList : List ℝ := zRaw.mergeSort leB
  have hxLen : xList.length = Fintype.card V := by simp [xList]
  have hyLen : yList.length = Fintype.card V := by simp [yList]
  have hzLen_eq : zList.length = 2 * ldDS.boxes.card := by
    have hflat : ∀ bs : List (DyadicBox 3),
        (bs.flatMap fun B ↦ [(B.coord 2 : ℝ) * B.side / 2,
          ((B.coord 2 + 1 : ℤ) : ℝ) * B.side / 2]).length = 2 * bs.length := fun bs ↦ by
      induction bs with
      | nil => simp
      | cons B rest ih => simp [List.flatMap_cons]; omega
    simp only [zList, zRaw, List.length_mergeSort, hflat, Finset.length_toList]
  have hzLen_le : zList.length ≤ 16 * P.complexity := by omega
  have hxSorted : xList.Pairwise (· ≤ ·) :=
    (List.pairwise_mergeSort hleB_trans hleB_tot _).imp fun h ↦ of_decide_eq_true h
  have hySorted : yList.Pairwise (· ≤ ·) :=
    (List.pairwise_mergeSort hleB_trans hleB_tot _).imp fun h ↦ of_decide_eq_true h
  have hzSorted : zList.Pairwise (· ≤ ·) :=
    (List.pairwise_mergeSort hleB_trans hleB_tot _).imp fun h ↦ of_decide_eq_true h
  have hxMem : ∀ v : V, P.pos v 0 ∈ xList := fun v ↦ by
    rw [List.mem_mergeSort]
    exact List.mem_map.mpr ⟨v, Finset.mem_toList.mpr (Finset.mem_univ v), rfl⟩
  have hyMem : ∀ v : V, P.pos v 1 ∈ yList := fun v ↦ by
    rw [List.mem_mergeSort]
    exact List.mem_map.mpr ⟨v, Finset.mem_toList.mpr (Finset.mem_univ v), rfl⟩
  have hzMem : ∀ B ∈ ldDS.boxes,
      (B.coord 2 : ℝ) * B.side / 2 ∈ zList ∧ ((B.coord 2 + 1 : ℤ) : ℝ) * B.side / 2 ∈ zList := by
    intro B hB
    constructor <;> rw [List.mem_mergeSort, List.mem_flatMap]
    · exact ⟨B, Finset.mem_toList.mpr hB, by simp⟩
    · exact ⟨B, Finset.mem_toList.mpr hB, by simp⟩
  let edgeLens : Finset ℝ := P.graph.edgeSet.toFinset.image P.edgeLength
  let rZero : ℝ := if hne : edgeLens.Nonempty then min 1 (edgeLens.min' hne) else 1
  have hrz_pos : 0 < rZero := by
    dsimp only [rZero]
    split_ifs with hne
    · have hmin_mem : edgeLens.min' hne ∈ edgeLens := Finset.min'_mem edgeLens hne
      obtain ⟨e, he, heq⟩ := Finset.mem_image.mp hmin_mem
      have heE : e ∈ P.graph.edgeSet := Set.mem_toFinset.mp he
      have hpos : 0 < P.edgeLength e := by
        induction e using Sym2.ind with
        | _ u v => exact P.edgeLength_pos heE
      exact lt_min zero_lt_one (heq ▸ hpos)
    · exact zero_lt_one
  have hrz_le : ∀ e ∈ P.graph.edgeSet, rZero ≤ P.edgeLength e := by
    intro e he
    have hmem : P.edgeLength e ∈ edgeLens :=
      Finset.mem_image.mpr ⟨e, Set.mem_toFinset.mpr he, rfl⟩
    have hne : edgeLens.Nonempty := ⟨P.edgeLength e, hmem⟩
    simp only [rZero, hne, ↓reduceDIte]
    exact le_trans (min_le_right _ _) (Finset.min'_le edgeLens _ hmem)
  let ds : MapMatchingDS P hconn t eps :=
    { gridDS := gridDS
      ldDS := ldDS
      xSorted := xList
      ySorted := yList
      zSorted := zList
      rZero := rZero }
  have hclus_spec : ∀ S : Square2D, 0 < S.halfSide →
      ((ldDS.clusterDS.query S).card : ℝ) ≤ 82 * (t / ((δ / 16) / 4)) ^ 2 ∧
      ∀ v : V, P.pos v ∈ S.toSet →
        ∃ z ∈ ldDS.clusterDS.query S, P.vertexDist v z ≤ ((δ / 16) / 4) * S.halfSide := by
    intro S hS
    rw [hclus_q S hS]
    exact gonzalezCandidateSet_spec P hspan ht (by positivity) (by linarith) S hS
  -- Space and preprocessing bounds
  have hchi4 : chi (δ / 4) ≤ 320 * max 1 (chi eps) := by
    have h1' := chi_div_four_le hδ0 hδ1
    have h2' := chi_epsEff_le h0
    linarith
  have hchi4_sq : (chi (δ / 4)) ^ 2 ≤ 102400 * (max 1 (chi eps)) ^ 2 := by
    have hsq := pow_le_pow_left₀ (chi_pos h04 h14).le hchi4 2
    linarith [show (320 * max 1 (chi eps)) ^ 2 = 102400 * (max 1 (chi eps)) ^ 2 by ring]
  have hMchi_ge1 : 1 ≤ (max 1 (chi eps)) ^ 2 := by
    have : 1 ≤ max 1 (chi eps) := le_max_left _ _
    nlinarith
  have hcomp_ge_n : Fintype.card V ≤ P.complexity := by rw [GeometricGraph.complexity_eq]; omega
  have hcomp_ge1 : 1 ≤ P.complexity := by omega
  have hsqrt_ge1 : 1 ≤ Real.sqrt P.complexity := by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]
    have : (1 : ℝ) ≤ (P.complexity : ℝ) := by exact_mod_cast hcomp_ge1
    linarith
  have hlamR : (1 : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hlam
  have hbase_nn : 0 ≤ (lam : ℝ) * (max 1 (chi eps)) ^ 2 * (P.complexity : ℝ) *
      Real.sqrt P.complexity := by positivity
  have hgrid_calls_bound : (ds.gridDS.segFrechetCalls : ℝ) ≤
      10 ^ 26 * (lam : ℝ) * (max 1 (chi eps)) ^ 2 * (P.complexity : ℝ) *
        Real.sqrt P.complexity := by
    calc (gridDS.segFrechetCalls : ℝ)
        ≤ 10 ^ 18 * ((8 * lam : ℕ) : ℝ) * (chi (δ / 4)) ^ 2 * (P.complexity : ℝ) *
            Real.sqrt P.complexity := hgrid_calls
      _ = 8 * 10 ^ 18 * ((lam : ℝ) * (P.complexity : ℝ) * Real.sqrt P.complexity) *
            (chi (δ / 4)) ^ 2 := by push_cast; ring
      _ ≤ 8 * 10 ^ 18 * ((lam : ℝ) * (P.complexity : ℝ) * Real.sqrt P.complexity) *
            (102400 * (max 1 (chi eps)) ^ 2) := mul_le_mul_of_nonneg_left hchi4_sq (by positivity)
      _ = 8.192 * 10 ^ 23 * (lam : ℝ) * (max 1 (chi eps)) ^ 2 * (P.complexity : ℝ) *
            Real.sqrt P.complexity := by ring
      _ ≤ 10 ^ 26 * (lam : ℝ) * (max 1 (chi eps)) ^ 2 * (P.complexity : ℝ) *
            Real.sqrt P.complexity := by linarith
  have hgrid_sp_bound : (gridDS.space : ℝ) ≤
      8.2 * 10 ^ 23 * (lam : ℝ) * (max 1 (chi eps)) ^ 2 * (P.complexity : ℝ) *
        Real.sqrt P.complexity := by
    calc (gridDS.space : ℝ)
        ≤ 10 ^ 18 * ((8 * lam : ℕ) : ℝ) * (chi (δ / 4)) ^ 2 * (P.complexity : ℝ) *
            Real.sqrt P.complexity := hgrid_sp
      _ = 8 * 10 ^ 18 * ((lam : ℝ) * (P.complexity : ℝ) * Real.sqrt P.complexity) *
            (chi (δ / 4)) ^ 2 := by push_cast; ring
      _ ≤ 8 * 10 ^ 18 * ((lam : ℝ) * (P.complexity : ℝ) * Real.sqrt P.complexity) *
            (102400 * (max 1 (chi eps)) ^ 2) := mul_le_mul_of_nonneg_left hchi4_sq (by positivity)
      _ = 8.192 * 10 ^ 23 * (lam : ℝ) * (max 1 (chi eps)) ^ 2 * (P.complexity : ℝ) *
            Real.sqrt P.complexity := by ring
      _ ≤ 8.2 * 10 ^ 23 * (lam : ℝ) * (max 1 (chi eps)) ^ 2 * (P.complexity : ℝ) *
            Real.sqrt P.complexity := by linarith
  have hld_sp_bound : (ldDS.space : ℝ) ≤
      10 ^ 12 * (lam : ℝ) * (max 1 (chi eps)) ^ 2 * (P.complexity : ℝ) *
        Real.sqrt P.complexity := by
    have hinv := one_div_epsEff_le h0 h1
    have hinv2 : 1 / δ ^ 2 ≤ 4 / eps ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hinv 2
      linarith [show (1 / δ) ^ 2 = 1 / δ ^ 2 by ring, show (2 / eps) ^ 2 = 4 / eps ^ 2 by ring]
    have hchi2 := one_div_sq_le_four_max_chi_sq h0
    have hlam_d2 : (lam : ℝ) / (δ / 16) ^ 2 ≤ 4096 * (lam : ℝ) * (max 1 (chi eps)) ^ 2 := by
      have h1' : (lam : ℝ) / (δ / 16) ^ 2 = 256 * (lam : ℝ) * (1 / δ ^ 2) := by ring
      have h2' : 1 / δ ^ 2 ≤ 16 * (max 1 (chi eps)) ^ 2 := by
        linarith [show 4 / eps ^ 2 = 4 * (1 / eps ^ 2) by ring]
      rw [h1']
      have := mul_le_mul_of_nonneg_left h2' (show 0 ≤ 256 * (lam : ℝ) by positivity)
      linarith [show 256 * (lam : ℝ) * (16 * (max 1 (chi eps)) ^ 2) =
        4096 * (lam : ℝ) * (max 1 (chi eps)) ^ 2 by ring]
    have h1_le_lm : (1 : ℝ) ≤ (lam : ℝ) * (max 1 (chi eps)) ^ 2 :=
      one_le_mul_of_one_le_of_one_le hlamR hMchi_ge1
    have hterm : (lam : ℝ) / (δ / 16) ^ 2 + 1 ≤ 4097 * (lam : ℝ) * (max 1 (chi eps)) ^ 2 := by
      linarith
    have hprod1 : (P.complexity : ℝ) * ((lam : ℝ) / (δ / 16) ^ 2 + 1) ≤
        4097 * (lam : ℝ) * (max 1 (chi eps)) ^ 2 * (P.complexity : ℝ) * Real.sqrt P.complexity := by
      have h1' := mul_le_mul_of_nonneg_left hterm (Nat.cast_nonneg (α := ℝ) P.complexity)
      have h2' : 4097 * (lam : ℝ) * (max 1 (chi eps)) ^ 2 * (P.complexity : ℝ) ≤
          4097 * (lam : ℝ) * (max 1 (chi eps)) ^ 2 * (P.complexity : ℝ) * Real.sqrt P.complexity :=
        le_mul_of_one_le_right (by positivity) hsqrt_ge1
      linarith
    have h30 : (30 : ℝ) ≤ 30 * (lam : ℝ) * (max 1 (chi eps)) ^ 2 * (P.complexity : ℝ) *
        Real.sqrt P.complexity := by
      have h1' : (1 : ℝ) ≤ (lam : ℝ) * (max 1 (chi eps)) ^ 2 * (P.complexity : ℝ) *
          Real.sqrt P.complexity :=
        one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le h1_le_lm (by exact_mod_cast hcomp_ge1)) hsqrt_ge1
      linarith
    linarith
  have hspace_bound : (ds.space : ℝ) ≤
      10 ^ 26 * (lam : ℝ) * (max 1 (chi eps)) ^ 2 * (P.complexity : ℝ) *
        Real.sqrt P.complexity := by
    rw [MapMatchingDS.space_eq]
    have hrest_nat : 2 * Fintype.card V + zList.length ≤ 18 * P.complexity := by omega
    have hrest_R : (2 * Fintype.card V + zList.length : ℝ) ≤ 18 * (P.complexity : ℝ) := by
      exact_mod_cast hrest_nat
    have h1_le_lm : (1 : ℝ) ≤ (lam : ℝ) * (max 1 (chi eps)) ^ 2 * Real.sqrt P.complexity :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hlamR hMchi_ge1) hsqrt_ge1
    have hrest_full : 18 * (P.complexity : ℝ) ≤
        18 * (lam : ℝ) * (max 1 (chi eps)) ^ 2 * (P.complexity : ℝ) * Real.sqrt P.complexity := by
      have := mul_le_mul_of_nonneg_left h1_le_lm (show 0 ≤ 18 * (P.complexity : ℝ) by positivity)
      linarith
    have hcast : ((ds.gridDS.space + ds.ldDS.space + 2 * Fintype.card V + ds.zSorted.length : ℕ)
        : ℝ) = (gridDS.space : ℝ) + (ldDS.space : ℝ) +
          (2 * Fintype.card V + zList.length : ℝ) := by
      push_cast; ring
    rw [hcast]
    linarith
  refine ⟨ds,
    fun Q ↦ mapMatching_approx_of_spec hn h0 ds
      (fun u v p q ↦ (hgrid_q u v p q).1)
      (fun u v p q d hd ↦ (hgrid_q u v p q).2.1 d hd)
      (fun S hS ↦ (hld_q S hS).2.2.1)
      (fun S hS ↦ (hld_q S hS).2.2.2.1)
      hld_valid hpl3_eq hclus_q (fun S hS ↦ (hclus_spec S hS).2) hclus_rad
      hrz_pos hrz_le hxLen hyLen hxSorted hySorted hxMem hyMem hzSorted hzMem Q,
    hspace_bound,
    hgrid_calls_bound,
    fun Q r ↦ mmqDecideSteps_le hlam ht h0 h1 hn ds hgrid_st
      (fun S hS ↦ (hld_q S hS).1) (fun S hS ↦ (hld_q S hS).2.2.2.2) Q r,
    fun Q ↦ mapMatching_steps_of_spec hlam ht h0 h1 hn ds hrz_pos hzLen_le hgrid_st
      (fun S hS ↦ (hclus_spec S hS).1)
      (fun S hS ↦ (hld_q S hS).1)
      (fun S hS ↦ (hld_q S hS).2.1)
      (fun S hS ↦ (hld_q S hS).2.2.2.2) Q⟩

/-! ### Unconditional joint non-degenerate non-vacuity witness (`unitSquareGraph`) -/

/-- Explicit 4-vertex unit square geometric graph: vertices `0 = (0, 0)`, `1 = (1, 0)`,
`2 = (1, 1)`, `3 = (0, 1)` connected in a 4-cycle of unit-length edges. -/
noncomputable def unitSquareGraph : GeometricGraph (Fin 4) where
  graph :=
    { Adj := fun u v ↦ (u.1 + 1) % 4 = v.1 ∨ (v.1 + 1) % 4 = u.1
      symm := ⟨fun _ _ h ↦ Or.symm h⟩
      loopless := ⟨fun u h ↦ by fin_cases u <;> simp at h⟩ }
  pos := fun u ↦
    match u with
    | ⟨0, _⟩ => mkPt2 0 0
    | ⟨1, _⟩ => mkPt2 1 0
    | ⟨2, _⟩ => mkPt2 1 1
    | ⟨3, _⟩ => mkPt2 0 1
  pos_injective := fun u v h ↦ by
    have h0 : (match u with
        | ⟨0, _⟩ => mkPt2 0 0 | ⟨1, _⟩ => mkPt2 1 0
        | ⟨2, _⟩ => mkPt2 1 1 | ⟨3, _⟩ => mkPt2 0 1) 0 =
        (match v with
        | ⟨0, _⟩ => mkPt2 0 0 | ⟨1, _⟩ => mkPt2 1 0
        | ⟨2, _⟩ => mkPt2 1 1 | ⟨3, _⟩ => mkPt2 0 1) 0 := congrArg (fun p : Point2 ↦ p 0) h
    have h1 : (match u with
        | ⟨0, _⟩ => mkPt2 0 0 | ⟨1, _⟩ => mkPt2 1 0
        | ⟨2, _⟩ => mkPt2 1 1 | ⟨3, _⟩ => mkPt2 0 1) 1 =
        (match v with
        | ⟨0, _⟩ => mkPt2 0 0 | ⟨1, _⟩ => mkPt2 1 0
        | ⟨2, _⟩ => mkPt2 1 1 | ⟨3, _⟩ => mkPt2 0 1) 1 := congrArg (fun p : Point2 ↦ p 1) h
    fin_cases u <;> fin_cases v <;>
      simp [mkPt2_apply_zero, mkPt2_apply_one] at h0 h1 ⊢

private theorem unitSquareGraph_edgeSet_ncard_le_four :
    unitSquareGraph.graph.edgeSet.ncard ≤ 4 := by
  classical
  let E4 : Finset (Sym2 (Fin 4)) := {s(0, 1), s(1, 2), s(2, 3), s(3, 0)}
  have hsub : unitSquareGraph.graph.edgeSet ⊆ (E4 : Set (Sym2 (Fin 4))) := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      change (u.1 + 1) % 4 = v.1 ∨ (v.1 + 1) % 4 = u.1 at he
      simp only [Finset.mem_coe, E4, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
      fin_cases u <;> fin_cases v <;> simp at he ⊢
  calc unitSquareGraph.graph.edgeSet.ncard
      ≤ (E4 : Set (Sym2 (Fin 4))).ncard := Set.ncard_le_ncard hsub (Finset.finite_toSet E4)
    _ = E4.card := Set.ncard_coe_finset E4
    _ ≤ 4 := by decide

theorem unitSquareGraph_isLowDensity : unitSquareGraph.IsLowDensity 4 := by
  rw [GeometricGraph.isLowDensity_iff]
  intro c r _
  refine ⟨Set.toFinite _, ?_⟩
  exact le_trans (Set.ncard_le_ncard (fun _ h ↦ h.1) (Set.toFinite _))
    unitSquareGraph_edgeSet_ncard_le_four

theorem unitSquareGraph_isLanky : unitSquareGraph.IsLanky 4 := by
  rw [GeometricGraph.isLanky_iff]
  intro v r _
  refine ⟨Set.toFinite _, ?_⟩
  exact le_trans (Set.ncard_le_ncard (fun _ h ↦ h.1) (Set.toFinite _))
    unitSquareGraph_edgeSet_ncard_le_four

private theorem unitSquareGraph_dist_adj {u v : Fin 4} (h : unitSquareGraph.graph.Adj u v) :
    dist (unitSquareGraph.pos u) (unitSquareGraph.pos v) = 1 := by
  have hsq : dist (unitSquareGraph.pos u) (unitSquareGraph.pos v) ^ 2 = 1 := by
    rw [dist_sq_eq_point2]
    change (u.1 + 1) % 4 = v.1 ∨ (v.1 + 1) % 4 = u.1 at h
    fin_cases u <;> fin_cases v <;>
      simp [unitSquareGraph, mkPt2_apply_zero, mkPt2_apply_one] at h ⊢
  nlinarith [dist_nonneg (x := unitSquareGraph.pos u) (y := unitSquareGraph.pos v)]

private theorem unitSquareGraph_dist_diag {u v : Fin 4}
    (h : (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1)) :
    1 ≤ dist (unitSquareGraph.pos u) (unitSquareGraph.pos v) := by
  have hsq : dist (unitSquareGraph.pos u) (unitSquareGraph.pos v) ^ 2 = 2 := by
    rw [dist_sq_eq_point2]
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [unitSquareGraph, mkPt2_apply_zero, mkPt2_apply_one] <;> norm_num
  nlinarith [dist_nonneg (x := unitSquareGraph.pos u) (y := unitSquareGraph.pos v)]

theorem unitSquareGraph_isSpanner : unitSquareGraph.IsSpanner 2 := by
  rw [GeometricGraph.isSpanner_iff]
  intro u v
  have h01 : unitSquareGraph.graph.Adj 0 1 := Or.inl rfl
  have h12 : unitSquareGraph.graph.Adj 1 2 := Or.inl rfl
  have h23 : unitSquareGraph.graph.Adj 2 3 := Or.inl rfl
  have h30 : unitSquareGraph.graph.Adj 3 0 := Or.inl rfl
  fin_cases u <;> fin_cases v
  · exact ⟨.nil, by simp⟩
  · exact ⟨.cons h01 .nil, by simp [unitSquareGraph_dist_adj h01]⟩
  · refine ⟨.cons h01 (.cons h12 .nil), ?_⟩
    change unitSquareGraph.walkLength (.cons h01 (.cons h12 .nil)) ≤
      2 * dist (unitSquareGraph.pos 0) (unitSquareGraph.pos 2)
    simp only [GeometricGraph.walkLength_cons, GeometricGraph.walkLength_nil,
      unitSquareGraph_dist_adj h01, unitSquareGraph_dist_adj h12, add_zero]
    linarith [unitSquareGraph_dist_diag (Or.inl ⟨rfl, rfl⟩)]
  · exact ⟨.cons h30.symm .nil, by simp [unitSquareGraph_dist_adj h30.symm]⟩
  · exact ⟨.cons h01.symm .nil, by simp [unitSquareGraph_dist_adj h01.symm]⟩
  · exact ⟨.nil, by simp⟩
  · exact ⟨.cons h12 .nil, by simp [unitSquareGraph_dist_adj h12]⟩
  · refine ⟨.cons h12 (.cons h23 .nil), ?_⟩
    change unitSquareGraph.walkLength (.cons h12 (.cons h23 .nil)) ≤
      2 * dist (unitSquareGraph.pos 1) (unitSquareGraph.pos 3)
    simp only [GeometricGraph.walkLength_cons, GeometricGraph.walkLength_nil,
      unitSquareGraph_dist_adj h12, unitSquareGraph_dist_adj h23, add_zero]
    linarith [unitSquareGraph_dist_diag (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))]
  · refine ⟨.cons h12.symm (.cons h01.symm .nil), ?_⟩
    change unitSquareGraph.walkLength (.cons h12.symm (.cons h01.symm .nil)) ≤
      2 * dist (unitSquareGraph.pos 2) (unitSquareGraph.pos 0)
    simp only [GeometricGraph.walkLength_cons, GeometricGraph.walkLength_nil,
      unitSquareGraph_dist_adj h12.symm, unitSquareGraph_dist_adj h01.symm, add_zero]
    linarith [unitSquareGraph_dist_diag (Or.inr (Or.inl ⟨rfl, rfl⟩))]
  · exact ⟨.cons h12.symm .nil, by simp [unitSquareGraph_dist_adj h12.symm]⟩
  · exact ⟨.nil, by simp⟩
  · exact ⟨.cons h23 .nil, by simp [unitSquareGraph_dist_adj h23]⟩
  · exact ⟨.cons h30 .nil, by simp [unitSquareGraph_dist_adj h30]⟩
  · refine ⟨.cons h23.symm (.cons h12.symm .nil), ?_⟩
    change unitSquareGraph.walkLength (.cons h23.symm (.cons h12.symm .nil)) ≤
      2 * dist (unitSquareGraph.pos 3) (unitSquareGraph.pos 1)
    simp only [GeometricGraph.walkLength_cons, GeometricGraph.walkLength_nil,
      unitSquareGraph_dist_adj h23.symm, unitSquareGraph_dist_adj h12.symm, add_zero]
    linarith [unitSquareGraph_dist_diag (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))]
  · exact ⟨.cons h23.symm .nil, by simp [unitSquareGraph_dist_adj h23.symm]⟩
  · exact ⟨.nil, by simp⟩

/-- Unconditional joint non-degenerate non-vacuity witness instantiating the standing hypotheses
and conclusions of `theorem_straight_path_queries`, `lemma_grid_all`, `lemma_clustered`,
`lemma_cluster_ds`, `theorem_segment_queries`, `lemma_ld_points`, `lemma_trough_ld`,
`lemma_ld_ds`, and `theorem_main` simultaneously on `unitSquareGraph` (`|V| = 4`, `λ = 4`,
`τ = 4`, `t = 2`, `ε = 1 / 4`) and a 2-segment query curve `Q`. -/
theorem unitSquareGraph_nonvacuity :
    unitSquareGraph.IsLowDensity 4 ∧
    unitSquareGraph.IsLanky 4 ∧
    unitSquareGraph.IsSpanner 2 ∧
    unitSquareGraph.graph.Connected ∧
    2 ≤ Fintype.card (Fin 4) ∧
    (∃ ds : MapMatchingDS unitSquareGraph unitSquareGraph_isSpanner.connected 2 (1 / 4),
      let Q : PolygonalCurve Point2 :=
        ⟨2, ![mkPt2 0 (1 / 4), mkPt2 1 (1 / 4), mkPt2 1 (5 / 4)]⟩
      minMetricGraphFrechet unitSquareGraph unitSquareGraph_isSpanner.connected Q.eval ≤
        ds.query Q ∧
      ds.query Q ≤
        (1 + 1 / 4) *
          minMetricGraphFrechet unitSquareGraph unitSquareGraph_isSpanner.connected Q.eval) ∧
    (∃ dsS : SegmentQueryDS unitSquareGraph 2 (1 / 4),
      minGraphFrechet unitSquareGraph (segmentCurve (mkPt2 0 0) (mkPt2 1 1)) ≤
        dsS.query (mkPt2 0 0) (mkPt2 1 1) ∧
      dsS.query (mkPt2 0 0) (mkPt2 1 1) ≤
        (1 + 1 / 4) * minGraphFrechet unitSquareGraph (segmentCurve (mkPt2 0 0) (mkPt2 1 1))) := by
  have hld := unitSquareGraph_isLowDensity
  have hlanky := unitSquareGraph_isLanky
  have hspan := unitSquareGraph_isSpanner
  have hconn := hspan.connected
  have hcard : 2 ≤ Fintype.card (Fin 4) := by norm_num
  obtain ⟨ds, hq, -, -, -, -⟩ :=
    theorem_main unitSquareGraph hld (by norm_num) hspan (by norm_num) hcard
      (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)
  obtain ⟨dsS, hqS, -, -, -, -⟩ :=
    theorem_segment_queries unitSquareGraph hlanky (by norm_num) hspan (by norm_num) hcard
      (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)
  exact ⟨hld, hlanky, hspan, hconn, hcard,
    ⟨ds, hq ⟨2, ![mkPt2 0 (1 / 4), mkPt2 1 (1 / 4), mkPt2 1 (5 / 4)]⟩⟩,
    ⟨dsS, hqS (mkPt2 0 0) (mkPt2 1 1)⟩⟩

end Papers.arxiv_2407_19304
