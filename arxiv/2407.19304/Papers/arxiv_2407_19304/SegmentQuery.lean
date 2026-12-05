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

public import Papers.arxiv_2407_19304.ExpGrid
public import Papers.arxiv_2407_19304.ClusterDS

import Mathlib.Data.List.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Segment Map-Matching Distance Queries (`thm:segm`, Section 4.2)

This module formalizes **Theorem 15 (`thm:segm`, `main.tex:832-870`, distance queries)** of
`arXiv:2407.19304`. Combining `GridAllDS` (`lem:grid_all`) and `ClusterDS` (`lem:cluster_ds`) with
strongly-polynomial coordinate/radius binary-search bracketing (`approxBracket` over
`Cslib.Query.lowerBoundQ`), `SegmentQueryDS` achieves:

* `(1 + ε)`-approximate segment map-matching distance queries;
* Space `O(τ χ(ε)² n √n)` and `O(τ χ(ε)² n^{3/2})` single-segment Fréchet preprocessing calls;
* Decision query time `O(τ t⁴ ε⁻⁵ √n)`;
* Optimization distance query time `O(τ t⁸ ε⁻⁹ √n log n (log n + τ / ε))`.

The `O(ℓ / ε)` path-reporting subclaim of `thm:segm` is intentionally omitted because its proof
depends on the unconditionally refuted subpath-optimality and grid-snapping claims at
`main.tex:720-743` (see `ReportingAudit.lean`).
-/

public section

open scoped unitInterval

namespace Papers.arxiv_2407_19304

section SegmentQueriesSection

private theorem dist_getVert_start_le_walkLength {V : Type*} (P : GeometricGraph V) {u v : V}
    (π : P.graph.Walk u v) (j : ℕ) :
    dist (P.pos (π.getVert j)) (P.pos u) ≤ P.walkLength π := by
  induction π generalizing j with
  | nil => simp
  | @cons a b c hab π' ih =>
    cases j with
    | zero =>
      simp only [SimpleGraph.Walk.getVert_zero, dist_self]
      exact P.walkLength_nonneg _
    | succ j' =>
      simp only [SimpleGraph.Walk.getVert_cons_succ, GeometricGraph.walkLength_cons]
      have h1 := ih j'
      have htri := dist_triangle (P.pos (π'.getVert j')) (P.pos b) (P.pos a)
      rw [dist_comm (P.pos b) (P.pos a)] at htri
      linarith

private theorem dist_getVert_end_le_walkLength {V : Type*} (P : GeometricGraph V) {u v : V}
    (π : P.graph.Walk u v) (j : ℕ) :
    dist (P.pos (π.getVert j)) (P.pos v) ≤ P.walkLength π := by
  induction π generalizing j with
  | nil => simp
  | @cons a b c hab π' ih =>
    cases j with
    | zero =>
      simp only [SimpleGraph.Walk.getVert_zero]
      exact P.dist_le_walkLength (SimpleGraph.Walk.cons hab π')
    | succ j' =>
      simp only [SimpleGraph.Walk.getVert_cons_succ, GeometricGraph.walkLength_cons]
      have h1 := ih j'
      linarith [dist_nonneg (x := P.pos a) (y := P.pos b)]

/-- Extending a walk `π : u ↝ v` by prefix `π_u : u' ↝ u` and suffix `π_v : v ↝ v'` of length at
most `δ` increases its Fréchet distance to segment `p q` by at most `δ`. -/
theorem frechetDist_walk_extend_segment_le {V : Type*} (P : GeometricGraph V)
    {u' u v v' : V} (π_u : P.graph.Walk u' u) (π : P.graph.Walk u v) (π_v : P.graph.Walk v v')
    (p q : Point2) {d δ : ℝ}
    (hd : frechetDist (PolygonalCurve.ofWalk P π).eval (segmentCurve p q) ≤ d)
    (hδu : P.walkLength π_u ≤ δ) (hδv : P.walkLength π_v ≤ δ) :
    frechetDist (PolygonalCurve.ofWalk P (π_u.append (π.append π_v))).eval (segmentCurve p q) ≤
      d + δ := by
  have hδ_nn : 0 ≤ δ := le_trans (P.walkLength_nonneg π_u) hδu
  obtain ⟨hup, hvq, τ, hτ_mono, hτ_dist⟩ := (frechetDist_walk_segment_le_iff P π p q).mp hd
  rw [frechetDist_walk_segment_le_iff]
  have hu'p : dist (P.pos u') p ≤ d + δ := by
    have h1 := P.dist_le_walkLength π_u
    linarith [dist_triangle (P.pos u') (P.pos u) p]
  have hv'q : dist (P.pos v') q ≤ d + δ := by
    have h1 := P.dist_le_walkLength π_v
    rw [dist_comm (P.pos v) (P.pos v')] at h1
    linarith [dist_triangle (P.pos v') (P.pos v) q]
  refine ⟨hu'p, hv'q, ?_⟩
  let τ' : Fin ((π_u.append (π.append π_v)).length + 1) → unitInterval := fun j ↦
    if j.1 < π_u.length then 0
    else if h : j.1 ≤ π_u.length + π.length then τ ⟨j.1 - π_u.length, by omega⟩
    else 1
  refine ⟨τ', ?_, ?_⟩
  · intro a b hab
    simp only [τ']
    split_ifs with ha1 hb1 ha2 hb2
    · exact le_rfl
    · exact (τ _).2.1
    · exact zero_le_one
    · omega
    · exact hτ_mono (show (⟨a.1 - π_u.length, _⟩ : Fin (π.length + 1)) ≤
        ⟨b.1 - π_u.length, _⟩ by change a.1 - π_u.length ≤ b.1 - π_u.length; omega)
    · exact (τ _).2.2
    · omega
    · omega
    · exact le_rfl
  · intro j
    simp only [τ']
    split_ifs with h1 h2
    · rw [segmentCurve_zero]
      have hgv : (π_u.append (π.append π_v)).getVert j.1 = π_u.getVert j.1 := by
        rw [SimpleGraph.Walk.getVert_append]; simp [h1]
      rw [hgv]
      have hdist := dist_getVert_end_le_walkLength P π_u j.1
      linarith [dist_triangle (P.pos (π_u.getVert j.1)) (P.pos u) p]
    · have hgv : (π_u.append (π.append π_v)).getVert j.1 = π.getVert (j.1 - π_u.length) := by
        rw [SimpleGraph.Walk.getVert_append]
        by_cases hlt : j.1 < π_u.length
        · omega
        · simp only [hlt, ↓reduceIte]
          rw [SimpleGraph.Walk.getVert_append]
          by_cases hlt2 : j.1 - π_u.length < π.length
          · simp [hlt2]
          · simp only [hlt2, ↓reduceIte]
            have hze : j.1 - π_u.length - π.length = 0 := by omega
            have heq : j.1 - π_u.length = π.length := by omega
            rw [hze, heq, SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_length]
      rw [hgv]
      linarith [hτ_dist ⟨j.1 - π_u.length, by omega⟩]
    · rw [segmentCurve_one]
      have hgv : (π_u.append (π.append π_v)).getVert j.1 =
          π_v.getVert (j.1 - π_u.length - π.length) := by
        rw [SimpleGraph.Walk.getVert_append]
        have hnot1 : ¬ j.1 < π_u.length := by omega
        have hnot2 : ¬ j.1 - π_u.length < π.length := by omega
        simp [hnot1, SimpleGraph.Walk.getVert_append, hnot2]
      rw [hgv]
      have hdist := dist_getVert_start_le_walkLength P π_v (j.1 - π_u.length - π.length)
      linarith [dist_triangle (P.pos (π_v.getVert (j.1 - π_u.length - π.length))) (P.pos v) q]

/-- Concrete data structure for **Theorem 15 (`thm:segm`, `main.tex:832-870`, distance queries)**:
combines `GridAllDS P (eps / 4)`, `ClusterDS P t (eps / 8)`, and pre-sorted vertex coordinate
arrays `xSorted` and `ySorted` (`O(n)` extra space). -/
structure SegmentQueryDS {V : Type*} [Fintype V] [DecidableEq V]
    (P : GeometricGraph V) (t eps : ℝ) where
  /-- All-pairs fixed-endpoint `(1 + ε/4)` segment distance oracle (`lem:grid_all`). -/
  gridDS : GridAllDS P (eps / 4)
  /-- Clustered candidate vertex oracle (`lem:cluster_ds`) with accuracy `ε / 8`. -/
  clusterDS : ClusterDS P t (eps / 8)
  /-- Pre-sorted vertex x-coordinates (`|V|` entries). -/
  xSorted : List ℝ
  /-- Pre-sorted vertex y-coordinates (`|V|` entries). -/
  ySorted : List ℝ

namespace SegmentQueryDS

section

variable {V : Type*} [Fintype V] [DecidableEq V] {P : GeometricGraph V} {t eps : ℝ}

/-- Total space of `SegmentQueryDS`: `gridDS.space + clusterDS.space + 2 |V|`. -/
noncomputable def space (ds : SegmentQueryDS P t eps) : ℕ :=
  ds.gridDS.space + ds.clusterDS.space + 2 * Fintype.card V

/-- Evaluate `min_{u' ∈ T_p(r), v' ∈ T_q(r)} gridDS.query u' v' p q` at candidate radius `r`. -/
noncomputable def evalAtRadius (ds : SegmentQueryDS P t eps) (p q : Point2) (r : ℝ) :
    WithTop ℝ :=
  let Tp := ds.clusterDS.query ⟨p, r⟩
  let Tq := ds.clusterDS.query ⟨q, r⟩
  minOverFinset Tp fun u' ↦ minOverFinset Tq fun v' ↦ ds.gridDS.query u' v' p q

/-- Decision procedure at threshold `r`: tests `0 < r` and `evalAtRadius ds p q r ≤ (1 + ε/2) r`.
-/
noncomputable def decideAt (ds : SegmentQueryDS P t eps) (p q : Point2) (r : ℝ) : Bool := by
  classical
  exact decide (0 < r ∧ ds.evalAtRadius p q r ≤ (((1 + eps / 2) * r : ℝ) : WithTop ℝ))

/-- Exact step count of one decision call `decideAt ds p q r` (`O(τ t⁴ ε⁻⁵ √n)`): short-circuits
in `1` step when `r ≤ 0`, matching `decideAt`. -/
noncomputable def decideSteps (ds : SegmentQueryDS P t eps) (p q : Point2) (r : ℝ) : ℕ := by
  classical
  exact if 0 < r then
    let Tp := ds.clusterDS.query ⟨p, r⟩
    let Tq := ds.clusterDS.query ⟨q, r⟩
    ds.clusterDS.querySteps ⟨p, r⟩ + ds.clusterDS.querySteps ⟨q, r⟩ +
      ∑ u' ∈ Tp, ∑ v' ∈ Tq, ds.gridDS.querySteps u' v'
  else 1

/-- The 9 pre-sorted monotone threshold arrays for query segment `p q`. -/
noncomputable def thresholdSeq (ds : SegmentQueryDS P t eps) (p q : Point2) :
    Fin 9 → ℕ → ℝ
  | ⟨0, _⟩ => fun k ↦
      match ds.clusterDS.radii (Fintype.card V - k) with
      | ⊤ => 0
      | (r : ℝ) => r / (eps / 8)
  | ⟨1, _⟩ => fun k ↦ (ds.xSorted.getD k 0 - p 0) / 2
  | ⟨2, _⟩ => fun k ↦ (p 0 - ds.xSorted.getD (Fintype.card V - 1 - k) 0) / 2
  | ⟨3, _⟩ => fun k ↦ (ds.ySorted.getD k 0 - p 1) / 2
  | ⟨4, _⟩ => fun k ↦ (p 1 - ds.ySorted.getD (Fintype.card V - 1 - k) 0) / 2
  | ⟨5, _⟩ => fun k ↦ (ds.xSorted.getD k 0 - q 0) / 2
  | ⟨6, _⟩ => fun k ↦ (q 0 - ds.xSorted.getD (Fintype.card V - 1 - k) 0) / 2
  | ⟨7, _⟩ => fun k ↦ (ds.ySorted.getD k 0 - q 1) / 2
  | ⟨8, _⟩ => fun k ↦ (q 1 - ds.ySorted.getD (Fintype.card V - 1 - k) 0) / 2

/-- Zero-distance check via 2D dyadic leaf point location and `gridDS.query = 0`. -/
noncomputable def zeroMatch (ds : SegmentQueryDS P t eps) (p q : Point2) : Bool := by
  classical
  exact match ds.clusterDS.boxLoc.locate p, ds.clusterDS.boxLoc.locate q with
    | some Bp, some Bq =>
      match ds.clusterDS.minRankVert Bp, ds.clusterDS.minRankVert Bq with
      | some u, some v => decide (ds.gridDS.query u v p q = (0 : WithTop ℝ))
      | _, _ => false
    | _, _ => false

/-- Evaluate the candidate bracket `(aStar, bStar)` at its midpoint and finite upper endpoint. -/
noncomputable def evalBracket (ds : SegmentQueryDS P t eps) (p q : Point2)
    (aStar : ℝ) (bStar : WithTop ℝ) : WithTop ℝ :=
  match bStar with
  | ⊤ => ds.evalAtRadius p q (aStar + 1)
  | (b : ℝ) =>
    if aStar < b then
      min (ds.evalAtRadius p q ((aStar + b) / 2)) (ds.evalAtRadius p q b)
    else ds.evalAtRadius p q b

/-- Unwrap a finite `WithTop ℝ` value (defaulting to `0` at `⊤`). -/
def unwrapTop : WithTop ℝ → ℝ
  | ⊤ => 0
  | (d : ℝ) => d

/-- Step count for evaluating `evalBracket`. -/
noncomputable def finalBracketSteps (ds : SegmentQueryDS P t eps) (p q : Point2)
    (aStar : ℝ) (bStar : WithTop ℝ) : ℕ :=
  match bStar with
  | ⊤ => ds.decideSteps p q (aStar + 1)
  | (b : ℝ) =>
    if aStar < b then ds.decideSteps p q ((aStar + b) / 2) + ds.decideSteps p q b
    else ds.decideSteps p q b

/-- Optimization distance query (`thm:segm`, `main.tex:854-865`): checks exact zero-distance
realization via `boxLoc.locate`, otherwise brackets the optimal radius via 9 binary searches
(`Cslib.Query.lowerBoundQ`) over the pre-sorted radii and coordinate arrays and evaluates
`evalAtRadius` at the open-interval midpoint and right endpoint. -/
noncomputable def query (ds : SegmentQueryDS P t eps) (p q : Point2) : ℝ :=
  if ds.zeroMatch p q then 0
  else
    let dec := ds.decideAt p q
    let n := Fintype.card V
    let brs : Fin 9 → ℝ × WithTop ℝ := fun s ↦ approxBracket dec (ds.thresholdSeq p q s) n
    let aStar : ℝ := (Finset.univ : Finset (Fin 9)).fold max 0 fun s ↦ (brs s).1
    let bStar : WithTop ℝ := minOverFinset (Finset.univ : Finset (Fin 9)) fun s ↦ (brs s).2
    unwrapTop (ds.evalBracket p q aStar bStar)

theorem query_of_zeroMatch_false (ds : SegmentQueryDS P t eps) (p q : Point2)
    (h : ds.zeroMatch p q ≠ true) :
    let brs : Fin 9 → ℝ × WithTop ℝ :=
      fun s ↦ approxBracket (ds.decideAt p q) (ds.thresholdSeq p q s) (Fintype.card V)
    let aStar : ℝ := (Finset.univ : Finset (Fin 9)).fold max 0 fun s ↦ (brs s).1
    let bStar : WithTop ℝ := minOverFinset (Finset.univ : Finset (Fin 9)) fun s ↦ (brs s).2
    ds.query p q = unwrapTop (ds.evalBracket p q aStar bStar) := by
  simp [query, h]

/-- Exact step count of `SegmentQueryDS.query`: zero-check + 9 binary searches (`≤ 9(log₂ n + 1)`
calls to `decideAt`) + at most 2 final evaluations. -/
noncomputable def querySteps (ds : SegmentQueryDS P t eps) (p q : Point2) : ℕ :=
  let zeroCheckSteps :=
    ds.clusterDS.boxLoc.locateSteps p + ds.clusterDS.boxLoc.locateSteps q +
      match ds.clusterDS.boxLoc.locate p, ds.clusterDS.boxLoc.locate q with
      | some Bp, some Bq =>
        match ds.clusterDS.minRankVert Bp, ds.clusterDS.minRankVert Bq with
        | some u, some v => ds.gridDS.querySteps u v
        | _, _ => 0
      | _, _ => 0
  let dec := ds.decideAt p q
  let n := Fintype.card V
  let brs : Fin 9 → ℝ × WithTop ℝ := fun s ↦ approxBracket dec (ds.thresholdSeq p q s) n
  let aStar : ℝ := (Finset.univ : Finset (Fin 9)).fold max 0 fun s ↦ (brs s).1
  let bStar : WithTop ℝ := minOverFinset (Finset.univ : Finset (Fin 9)) fun s ↦ (brs s).2
  let bsDecSteps :=
    ∑ s : Fin 9,
      (approxBracketCalls dec (ds.thresholdSeq p q s) n) *
        ((Finset.range n).sup fun k ↦ ds.decideSteps p q (ds.thresholdSeq p q s k))
  zeroCheckSteps + bsDecSteps + ds.finalBracketSteps p q aStar bStar

end

end SegmentQueryDS

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem decideSteps_le_bound
    {P : GeometricGraph V} {tau : ℕ} {t eps : ℝ}
    (htau : 1 ≤ tau) (ht : 1 ≤ t) (h0 : 0 < eps) (h1 : eps ≤ 1 / 2)
    (hn : 2 ≤ Fintype.card V)
    (ds : SegmentQueryDS P t eps)
    (hgrid_st : ∀ u v : V,
      (ds.gridDS.querySteps u v : ℝ) ≤
        9 * 10 ^ 7 * ((tau : ℝ) / (eps / 4)) * Real.sqrt P.complexity)
    (hclus_card : ∀ S : Square2D, 0 < S.halfSide →
      ((ds.clusterDS.query S).card : ℝ) ≤ 82 * (t / (eps / 8)) ^ 2)
    (hclus_st : ∀ S : Square2D, 0 < S.halfSide →
      (ds.clusterDS.querySteps S : ℝ) ≤
        25 * ((Nat.log 2 (4 * Fintype.card V + 9) + 1 : ℕ) : ℝ) +
          40050 * (t / (eps / 8)) ^ 2)
    (p q : Point2) (r : ℝ) :
    (ds.decideSteps p q r : ℝ) ≤
      10 ^ 16 * (tau : ℝ) * t ^ 4 * (1 / eps) ^ 5 * Real.sqrt P.complexity := by
  set n := Fintype.card V
  have hcomp_ge2 : 2 ≤ P.complexity := by rw [GeometricGraph.complexity_eq]; omega
  have hsqrt_ge1 : 1 ≤ Real.sqrt P.complexity := by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]
    have : (2 : ℝ) ≤ (P.complexity : ℝ) := by exact_mod_cast hcomp_ge2
    linarith
  have htauR : (1 : ℝ) ≤ (tau : ℝ) := by exact_mod_cast htau
  have ht_pos : 0 < t := by linarith
  have hinv_ge2 : (2 : ℝ) ≤ 1 / eps := by rw [le_div_iff₀ h0]; linarith
  have hscale_factor : (1 : ℝ) ≤ (tau : ℝ) * t ^ 4 * (1 / eps) ^ 5 * Real.sqrt P.complexity := by
    have ht4 : (1 : ℝ) ≤ t ^ 4 := one_le_pow₀ ht
    have he5 : (1 : ℝ) ≤ (1 / eps) ^ 5 := one_le_pow₀ (by linarith)
    have h1' : (1 : ℝ) ≤ (tau : ℝ) * t ^ 4 := one_le_mul_of_one_le_of_one_le htauR ht4
    have h2' : (1 : ℝ) ≤ (tau : ℝ) * t ^ 4 * (1 / eps) ^ 5 :=
      one_le_mul_of_one_le_of_one_le h1' he5
    exact one_le_mul_of_one_le_of_one_le h2' hsqrt_ge1
  by_cases hr : 0 < r
  · simp only [SegmentQueryDS.decideSteps, hr, ↓reduceIte]
    have hlog_le_sqrt : ((Nat.log 2 (4 * n + 9) + 1 : ℕ) : ℝ) ≤ 8 * Real.sqrt P.complexity := by
      have hk2 : ∀ k : ℕ, k ^ 2 ≤ 4 * 2 ^ k := by
        intro k
        induction k with
        | zero => simp
        | succ m ih =>
          cases m with
          | zero => norm_num
          | succ m' =>
            cases m' with
            | zero => norm_num
            | succ m'' =>
              cases m'' with
              | zero => norm_num
              | succ m''' =>
                calc (m''' + 1 + 1 + 1 + 1) ^ 2
                    ≤ 2 * (m''' + 1 + 1 + 1) ^ 2 := by
                      have hdiff : 2 * (m''' + 1 + 1 + 1) ^ 2 =
                          (m''' + 1 + 1 + 1 + 1) ^ 2 + (m''' ^ 2 + 4 * m''' + 2) := by ring
                      omega
                  _ ≤ 2 * (4 * 2 ^ (m''' + 1 + 1 + 1)) := Nat.mul_le_mul_left 2 ih
                  _ = 4 * 2 ^ (m''' + 1 + 1 + 1 + 1) := by rw [pow_succ]; ring
      have h1' := hk2 (Nat.log 2 (4 * n + 9))
      have h2' : 2 ^ Nat.log 2 (4 * n + 9) ≤ 4 * n + 9 := Nat.pow_log_le_self 2 (by omega)
      have h3' : (Nat.log 2 (4 * n + 9) + 1) ^ 2 ≤ 64 * n := by
        have hlt : (Nat.log 2 (4 * n + 9)) ^ 2 ≤ 16 * n + 36 := by omega
        nlinarith [show 2 ≤ n from hn]
      have hsq : ((Nat.log 2 (4 * n + 9) + 1 : ℕ) : ℝ) ^ 2 ≤ 64 * (n : ℝ) := by
        exact_mod_cast h3'
      have hcomp_ge_n : (n : ℝ) ≤ (P.complexity : ℝ) := by
        have : n ≤ P.complexity := by rw [GeometricGraph.complexity_eq]; omega
        exact_mod_cast this
      have hsq2 :
          ((Nat.log 2 (4 * n + 9) + 1 : ℕ) : ℝ) ^ 2 ≤ (8 * Real.sqrt P.complexity) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        linarith
      nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 (4 * n + 9) + 1),
        Real.sqrt_nonneg P.complexity]
    have hte2_le : (t / (eps / 8)) ^ 2 ≤ 64 * t ^ 4 * (1 / eps) ^ 5 := by
      have heq : (t / (eps / 8)) ^ 2 = 64 * (t ^ 2 * (1 / eps) ^ 2) := by
        field_simp [h0.ne']; ring
      rw [heq]
      have ht24 : t ^ 2 ≤ t ^ 4 := by
        have : (1 : ℝ) ≤ t ^ 2 := one_le_pow₀ ht
        nlinarith
      have he25 : (1 / eps) ^ 2 ≤ (1 / eps) ^ 5 := by
        have : (1 : ℝ) ≤ (1 / eps) ^ 3 := one_le_pow₀ (by linarith)
        have hnn : 0 ≤ (1 / eps) ^ 2 := by positivity
        calc (1 / eps) ^ 2 = (1 / eps) ^ 2 * 1 := (mul_one _).symm
          _ ≤ (1 / eps) ^ 2 * (1 / eps) ^ 3 := mul_le_mul_of_nonneg_left this hnn
          _ = (1 / eps) ^ 5 := by ring
      have hprod : t ^ 2 * (1 / eps) ^ 2 ≤ t ^ 4 * (1 / eps) ^ 5 :=
        mul_le_mul ht24 he25 (by positivity) (by positivity)
      linarith
    have hte2_full : (t / (eps / 8)) ^ 2 ≤
        64 * ((tau : ℝ) * t ^ 4 * (1 / eps) ^ 5 * Real.sqrt P.complexity) := by
      have hts : (1 : ℝ) ≤ (tau : ℝ) * Real.sqrt P.complexity :=
        one_le_mul_of_one_le_of_one_le htauR hsqrt_ge1
      have h1' : t ^ 4 * (1 / eps) ^ 5 ≤
          (tau : ℝ) * t ^ 4 * (1 / eps) ^ 5 * Real.sqrt P.complexity := by
        calc t ^ 4 * (1 / eps) ^ 5 = (t ^ 4 * (1 / eps) ^ 5) * 1 := (mul_one _).symm
          _ ≤ (t ^ 4 * (1 / eps) ^ 5) * ((tau : ℝ) * Real.sqrt P.complexity) :=
            mul_le_mul_of_nonneg_left hts (by positivity)
          _ = (tau : ℝ) * t ^ 4 * (1 / eps) ^ 5 * Real.sqrt P.complexity := by ring
      linarith
    have hlog_full : ((Nat.log 2 (4 * n + 9) + 1 : ℕ) : ℝ) ≤
        8 * ((tau : ℝ) * t ^ 4 * (1 / eps) ^ 5 * Real.sqrt P.complexity) := by
      have h1' : (1 : ℝ) ≤ (tau : ℝ) * t ^ 4 * (1 / eps) ^ 5 :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le htauR (one_le_pow₀ ht))
          (one_le_pow₀ (by linarith))
      have h2' : Real.sqrt P.complexity ≤
          (tau : ℝ) * t ^ 4 * (1 / eps) ^ 5 * Real.sqrt P.complexity := by
        calc Real.sqrt P.complexity = 1 * Real.sqrt P.complexity := (one_mul _).symm
          _ ≤ ((tau : ℝ) * t ^ 4 * (1 / eps) ^ 5) * Real.sqrt P.complexity :=
            mul_le_mul_of_nonneg_right h1' (Real.sqrt_nonneg _)
          _ = (tau : ℝ) * t ^ 4 * (1 / eps) ^ 5 * Real.sqrt P.complexity := by ring
      linarith
    set Tp := ds.clusterDS.query ⟨p, r⟩
    set Tq := ds.clusterDS.query ⟨q, r⟩
    have hTp : (Tp.card : ℝ) ≤ 82 * (t / (eps / 8)) ^ 2 := hclus_card ⟨p, r⟩ hr
    have hTq : (Tq.card : ℝ) ≤ 82 * (t / (eps / 8)) ^ 2 := hclus_card ⟨q, r⟩ hr
    have hgrid_each : ∀ u v : V,
        (ds.gridDS.querySteps u v : ℝ) ≤
          3.6 * 10 ^ 8 * (tau : ℝ) * (1 / eps) * Real.sqrt P.complexity := by
      intro u v
      have h := hgrid_st u v
      have heq : 9 * 10 ^ 7 * ((tau : ℝ) / (eps / 4)) * Real.sqrt P.complexity =
          3.6 * 10 ^ 8 * (tau : ℝ) * (1 / eps) * Real.sqrt P.complexity := by
        field_simp [h0.ne']; ring
      linarith
    have hsum_grid : (∑ u' ∈ Tp, ∑ v' ∈ Tq, (ds.gridDS.querySteps u' v' : ℝ)) ≤
        (Tp.card : ℝ) * (Tq.card : ℝ) *
          (3.6 * 10 ^ 8 * (tau : ℝ) * (1 / eps) * Real.sqrt P.complexity) := by
      calc ∑ u' ∈ Tp, ∑ v' ∈ Tq, (ds.gridDS.querySteps u' v' : ℝ)
          ≤ ∑ _u' ∈ Tp, ∑ _v' ∈ Tq,
              (3.6 * 10 ^ 8 * (tau : ℝ) * (1 / eps) * Real.sqrt P.complexity) :=
            Finset.sum_le_sum fun u' _ ↦ Finset.sum_le_sum fun v' _ ↦ hgrid_each u' v'
        _ = (Tp.card : ℝ) * (Tq.card : ℝ) *
              (3.6 * 10 ^ 8 * (tau : ℝ) * (1 / eps) * Real.sqrt P.complexity) := by
            simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    have hTpTq : (Tp.card : ℝ) * (Tq.card : ℝ) ≤ 27541504 * t ^ 4 * (1 / eps) ^ 4 := by
      have h1' : (Tp.card : ℝ) * (Tq.card : ℝ) ≤
          (82 * (t / (eps / 8)) ^ 2) * (82 * (t / (eps / 8)) ^ 2) :=
        mul_le_mul hTp hTq (Nat.cast_nonneg _) (by positivity)
      have heq : (82 * (t / (eps / 8)) ^ 2) * (82 * (t / (eps / 8)) ^ 2) =
          27541504 * t ^ 4 * (1 / eps) ^ 4 := by field_simp [h0.ne']; ring
      linarith
    have hsum_grid_bound : (∑ u' ∈ Tp, ∑ v' ∈ Tq, (ds.gridDS.querySteps u' v' : ℝ)) ≤
        9.92 * 10 ^ 15 * ((tau : ℝ) * t ^ 4 * (1 / eps) ^ 5 * Real.sqrt P.complexity) := by
      have hmul := mul_le_mul_of_nonneg_right hTpTq
        (show 0 ≤ 3.6 * 10 ^ 8 * (tau : ℝ) * (1 / eps) * Real.sqrt P.complexity by positivity)
      have heq : (27541504 * t ^ 4 * (1 / eps) ^ 4) *
          (3.6 * 10 ^ 8 * (tau : ℝ) * (1 / eps) * Real.sqrt P.complexity) =
          9.91494144 * 10 ^ 15 * ((tau : ℝ) * t ^ 4 * (1 / eps) ^ 5 * Real.sqrt P.complexity) := by
        ring
      have hnn : 0 ≤ (tau : ℝ) * t ^ 4 * (1 / eps) ^ 5 * Real.sqrt P.complexity := by positivity
      linarith
    have hcp := hclus_st ⟨p, r⟩ hr
    have hcq := hclus_st ⟨q, r⟩ hr
    push_cast
    have hnn : 0 ≤ (tau : ℝ) * t ^ 4 * (1 / eps) ^ 5 * Real.sqrt P.complexity := by positivity
    linarith
  · simp only [SegmentQueryDS.decideSteps, hr, ↓reduceIte, Nat.cast_one]
    linarith

private theorem segmentQuery_approx_of_spec [Nonempty V] (P : GeometricGraph V)
    {t eps : ℝ} (h0 : 0 < eps) (h1 : eps ≤ 1 / 2)
    (hconn : P.graph.Connected)
    (ds : SegmentQueryDS P t eps)
    (hgrid_q : ∀ (u v : V) (p q : Point2),
      minWalkFrechet P u v (segmentCurve p q) ≤ ds.gridDS.query u v p q ∧
      (∀ d : ℝ, minWalkFrechet P u v (segmentCurve p q) = (d : WithTop ℝ) →
        ds.gridDS.query u v p q ≤ (((1 + eps / 4) * d : ℝ) : WithTop ℝ)) ∧
      (¬ P.graph.Reachable u v → ds.gridDS.query u v p q = ⊤))
    (hclus_q : ∀ S : Square2D, 0 < S.halfSide →
      ds.clusterDS.query S = gonzalezCandidateSet P (eps / 8) S)
    (hclus_loc : ∀ v : V,
      ds.clusterDS.boxLoc.locate (P.pos v) =
        some (DyadicBox.cellAt ds.clusterDS.leafScale (P.pos v)) ∧
      ds.clusterDS.minRankVert (DyadicBox.cellAt ds.clusterDS.leafScale (P.pos v)) = some v)
    (hclus_rad : ds.clusterDS.radii = gonzalezRadius P)
    (hxLen : ds.xSorted.length = Fintype.card V)
    (hyLen : ds.ySorted.length = Fintype.card V)
    (hxSorted : ds.xSorted.Pairwise (· ≤ ·))
    (hySorted : ds.ySorted.Pairwise (· ≤ ·))
    (hxMem : ∀ v : V, P.pos v 0 ∈ ds.xSorted)
    (hyMem : ∀ v : V, P.pos v 1 ∈ ds.ySorted)
    (heval_ge : ∀ (p q : Point2) (r : ℝ),
      (minGraphFrechet P (segmentCurve p q) : WithTop ℝ) ≤ ds.evalAtRadius p q r)
    (heval_le : ∀ (p q : Point2) (r : ℝ), 0 < r →
      minGraphFrechet P (segmentCurve p q) ≤ r →
      ds.evalAtRadius p q r ≤ (((1 + eps / 2) * r : ℝ) : WithTop ℝ))
    (p q : Point2) :
    minGraphFrechet P (segmentCurve p q) ≤ ds.query p q ∧
    ds.query p q ≤ (1 + eps) * minGraphFrechet P (segmentCurve p q) := by
  classical
  have h08 : 0 < eps / 8 := by positivity
  set n := Fintype.card V
  have hgetD_eq : ∀ (l : List ℝ) (k : ℕ) (hk : k < l.length), l.getD k 0 = l[k] := by
    intro l k hk
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  have hgetD_mono : ∀ (l : List ℝ), l.Pairwise (· ≤ ·) → ∀ a b, a ≤ b → b < l.length →
      l.getD a 0 ≤ l.getD b 0 := by
    intro l hpw a b hab hb
    rw [hgetD_eq l a (by omega), hgetD_eq l b hb]
    rcases lt_or_eq_of_le hab with hlt | rfl
    · exact List.pairwise_iff_getElem.mp hpw a b (by omega) hb hlt
    · exact le_rfl
  set opt := minGraphFrechet P (segmentCurve p q)
  have hopt_nn : 0 ≤ opt := by
    obtain ⟨u, v, π, -, hπ⟩ := exists_optimal_graph_isPath_segment P p q
    change 0 ≤ minGraphFrechet P (segmentCurve p q)
    rw [hπ]; exact frechetDist_nonneg _ _
  have hzero_iff : ds.zeroMatch p q = true ↔ opt = 0 := by
    constructor
    · intro hzm
      simp only [SegmentQueryDS.zeroMatch] at hzm
      cases hlp : ds.clusterDS.boxLoc.locate p with
      | none => rw [hlp] at hzm; simp at hzm
      | some Bp =>
        cases hlq : ds.clusterDS.boxLoc.locate q with
        | none => rw [hlp, hlq] at hzm; simp at hzm
        | some Bq =>
          rw [hlp, hlq] at hzm; dsimp only at hzm
          cases hmp : ds.clusterDS.minRankVert Bp with
          | none => rw [hmp] at hzm; simp at hzm
          | some u =>
            cases hmq : ds.clusterDS.minRankVert Bq with
            | none => rw [hmp, hmq] at hzm; simp at hzm
            | some v =>
              rw [hmp, hmq] at hzm; dsimp only at hzm
              have hq0 : ds.gridDS.query u v p q = (0 : WithTop ℝ) := of_decide_eq_true hzm
              obtain ⟨π', -, hπ'⟩ := exists_optimal_isPath_segment P (hconn u v) p q
              have hle0 : (opt : WithTop ℝ) ≤ (0 : WithTop ℝ) := by
                calc (opt : WithTop ℝ)
                    ≤ minWalkFrechet P u v (segmentCurve p q) := by
                      rw [hπ', WithTop.coe_le_coe]
                      exact minGraphFrechet_le P π' (segmentCurve p q)
                  _ ≤ ds.gridDS.query u v p q := (hgrid_q u v p q).1
                  _ = (0 : WithTop ℝ) := hq0
              rw [← WithTop.coe_zero, WithTop.coe_le_coe] at hle0
              exact le_antisymm hle0 hopt_nn
    · intro hopt0
      obtain ⟨u, v, π, -, hπ⟩ := exists_optimal_graph_isPath_segment P p q
      have hfr0 : frechetDist (PolygonalCurve.ofWalk P π).eval (segmentCurve p q) ≤ 0 := by
        change minGraphFrechet P (segmentCurve p q) = 0 at hopt0
        rw [← hπ, hopt0]
      obtain ⟨hup, hvq, -⟩ := (frechetDist_walk_segment_le_iff P π p q).mp hfr0
      have hp_eq : p = P.pos u := (dist_eq_zero.mp (le_antisymm hup dist_nonneg)).symm
      have hq_eq : q = P.pos v := (dist_eq_zero.mp (le_antisymm hvq dist_nonneg)).symm
      have ⟨hlp, hmp⟩ := hclus_loc u
      have ⟨hlq, hmq⟩ := hclus_loc v
      have hmw0 : minWalkFrechet P u v (segmentCurve p q) = ((0 : ℝ) : WithTop ℝ) := by
        have hle1 : minWalkFrechet P u v (segmentCurve p q) ≤ ((0 : ℝ) : WithTop ℝ) :=
          le_trans (minWalkFrechet_le P π _) (WithTop.coe_le_coe.mpr hfr0)
        exact le_antisymm hle1 (minWalkFrechet_nonneg P u v _)
      have hgq0 : ds.gridDS.query u v p q = (0 : WithTop ℝ) := by
        have h1' := (hgrid_q u v p q).1
        have h2' := (hgrid_q u v p q).2.1 0 hmw0
        rw [hmw0] at h1'
        rw [mul_zero] at h2'
        exact le_antisymm (by simpa using h2') (by simpa using h1')
      rw [hp_eq, hq_eq] at hgq0
      simp only [SegmentQueryDS.zeroMatch, hp_eq, hq_eq, hlp, hlq, hmp, hmq, hgq0, decide_true]
  by_cases hzm : ds.zeroMatch p q = true
  · have hopt0 : opt = 0 := hzero_iff.mp hzm
    have hq0 : ds.query p q = 0 := by simp [SegmentQueryDS.query, hzm]
    rw [hq0, hopt0]; simp
  · have hopt_pos : 0 < opt :=
      lt_of_le_of_ne hopt_nn fun h ↦ hzm (hzero_iff.mpr h.symm)
    have hdec_neg : ∀ r : ℝ, r ≤ 0 → ds.decideAt p q r = false := by
      intro r hr
      simp only [SegmentQueryDS.decideAt, decide_eq_false_iff_not, not_and]
      intro hpos; exact absurd hpos (not_lt.mpr hr)
    have hdec_yes : ∀ r : ℝ, 0 < r → opt ≤ r → ds.decideAt p q r = true := by
      intro r hr hle
      simp only [SegmentQueryDS.decideAt, decide_eq_true_eq]
      exact ⟨hr, heval_le p q r hr hle⟩
    have hdec_no : ∀ r : ℝ, 0 < r → ds.decideAt p q r = true → opt ≤ (1 + eps / 2) * r := by
      intro r _ htr
      simp only [SegmentQueryDS.decideAt, decide_eq_true_eq] at htr
      have hle := le_trans (heval_ge p q r) htr.2
      exact WithTop.coe_le_coe.mp hle
    have hseq_mono : ∀ s : Fin 9, ∀ a b, a ≤ b → b < n →
        ds.thresholdSeq p q s a ≤ ds.thresholdSeq p q s b := by
      intro s a b hab hbn
      fin_cases s
      · simp only [SegmentQueryDS.thresholdSeq, hclus_rad]
        have hr_anti : gonzalezRadius P (Fintype.card V - a) ≤
            gonzalezRadius P (Fintype.card V - b) := gonzalezRadius_anti P (by omega)
        have hne_a : gonzalezRadius P (Fintype.card V - a) ≠ ⊤ :=
          gonzalezRadius_ne_top P hconn (by omega) (by omega)
        have hne_b : gonzalezRadius P (Fintype.card V - b) ≠ ⊤ :=
          gonzalezRadius_ne_top P hconn (by omega) (by omega)
        cases ha : gonzalezRadius P (Fintype.card V - a) with
        | top => exact absurd ha hne_a
        | coe ra =>
          cases hb : gonzalezRadius P (Fintype.card V - b) with
          | top => exact absurd hb hne_b
          | coe rb =>
            rw [ha, hb, WithTop.coe_le_coe] at hr_anti
            exact div_le_div_of_nonneg_right hr_anti h08.le
      · exact div_le_div_of_nonneg_right (sub_le_sub_right
          (hgetD_mono ds.xSorted hxSorted a b hab (hxLen.symm ▸ hbn)) _) (by norm_num)
      · exact div_le_div_of_nonneg_right (sub_le_sub_left
          (hgetD_mono ds.xSorted hxSorted (n - 1 - b) (n - 1 - a) (by omega) (by omega)) _)
          (by norm_num)
      · exact div_le_div_of_nonneg_right (sub_le_sub_right
          (hgetD_mono ds.ySorted hySorted a b hab (hyLen.symm ▸ hbn)) _) (by norm_num)
      · exact div_le_div_of_nonneg_right (sub_le_sub_left
          (hgetD_mono ds.ySorted hySorted (n - 1 - b) (n - 1 - a) (by omega) (by omega)) _)
          (by norm_num)
      · exact div_le_div_of_nonneg_right (sub_le_sub_right
          (hgetD_mono ds.xSorted hxSorted a b hab (hxLen.symm ▸ hbn)) _) (by norm_num)
      · exact div_le_div_of_nonneg_right (sub_le_sub_left
          (hgetD_mono ds.xSorted hxSorted (n - 1 - b) (n - 1 - a) (by omega) (by omega)) _)
          (by norm_num)
      · exact div_le_div_of_nonneg_right (sub_le_sub_right
          (hgetD_mono ds.ySorted hySorted a b hab (hyLen.symm ▸ hbn)) _) (by norm_num)
      · exact div_le_div_of_nonneg_right (sub_le_sub_left
          (hgetD_mono ds.ySorted hySorted (n - 1 - b) (n - 1 - a) (by omega) (by omega)) _)
          (by norm_num)
    let brs : Fin 9 → ℝ × WithTop ℝ :=
      fun s ↦ approxBracket (ds.decideAt p q) (ds.thresholdSeq p q s) (Fintype.card V)
    have hbr_spec : ∀ s : Fin 9,
        0 ≤ (brs s).1 ∧ (brs s).1 < opt ∧
        (∀ b : ℝ, (brs s).2 = (b : WithTop ℝ) →
          0 < b ∧ ds.decideAt p q b = true ∧ opt ≤ (1 + eps / 2) * b) ∧
        (∀ k < n, ds.thresholdSeq p q s k ≤ (brs s).1 ∨
          (brs s).2 ≤ (ds.thresholdSeq p q s k : WithTop ℝ)) := fun s ↦
      (approxBracket_spec (ds.decideAt p q) (ds.thresholdSeq p q s) n (hseq_mono s)
        hopt_pos hdec_neg hdec_yes hdec_no).2
    let aStar : ℝ := (Finset.univ : Finset (Fin 9)).fold max 0 fun s ↦ (brs s).1
    let bStar : WithTop ℝ := minOverFinset (Finset.univ : Finset (Fin 9)) fun s ↦ (brs s).2
    have haStar_ge : ∀ s : Fin 9, (brs s).1 ≤ aStar := by
      have hfold_ge : ∀ (S : Finset (Fin 9)) (s : Fin 9), s ∈ S →
          (brs s).1 ≤ S.fold max 0 fun s ↦ (brs s).1 := by
        intro S
        induction S using Finset.induction_on with
        | empty => intro s hs; exact absurd hs (Finset.notMem_empty _)
        | @insert a S' ha ih =>
          intro s hs
          rw [Finset.fold_insert ha]
          rcases Finset.mem_insert.mp hs with rfl | hs'
          · exact le_max_left _ _
          · exact le_trans (ih s hs') (le_max_right _ _)
      exact fun s ↦ hfold_ge Finset.univ s (Finset.mem_univ s)
    have haStar_nn : 0 ≤ aStar := le_trans (hbr_spec 0).1 (haStar_ge 0)
    have haStar_lt : aStar < opt := by
      have hfold_lt : ∀ (S : Finset (Fin 9)), S.fold max 0 (fun s ↦ (brs s).1) < opt := by
        intro S
        induction S using Finset.induction_on with
        | empty => simpa using hopt_pos
        | @insert s S' hs ih =>
          rw [Finset.fold_insert hs]
          exact max_lt (hbr_spec s).2.1 ih
      exact hfold_lt Finset.univ
    have hbStar_le : ∀ s : Fin 9, bStar ≤ (brs s).2 := fun s ↦
      minOverFinset_le (Finset.mem_univ s)
    have hbStar_mem : ∀ b : ℝ, bStar = (b : WithTop ℝ) → ∃ s : Fin 9, (brs s).2 = (b : WithTop ℝ) :=
      fun b hb ↦ by
        obtain ⟨s, -, hs⟩ := exists_eq_of_minOverFinset_eq_coe hb
        exact ⟨s, hs⟩
    have heval_const : ∀ {r₁ r₂ : ℝ},
        aStar < r₁ → (r₁ : WithTop ℝ) < bStar →
        aStar < r₂ → (r₂ : WithTop ℝ) < bStar →
        ds.evalAtRadius p q r₁ = ds.evalAtRadius p q r₂ := by
      intro r₁ r₂ ha1 hb1 ha2 hb2
      have hr1 : 0 < r₁ := lt_of_le_of_lt haStar_nn ha1
      have hr2 : 0 < r₂ := lt_of_le_of_lt haStar_nn ha2
      have hno_thresh : ∀ (s : Fin 9), ∀ k < n,
          ds.thresholdSeq p q s k ≤ r₁ ↔ ds.thresholdSeq p q s k ≤ r₂ := by
        intro s k hk
        rcases (hbr_spec s).2.2.2 k hk with hle | hge
        · have h1' : ds.thresholdSeq p q s k ≤ r₁ := le_trans hle (le_trans (haStar_ge s) ha1.le)
          have h2' : ds.thresholdSeq p q s k ≤ r₂ := le_trans hle (le_trans (haStar_ge s) ha2.le)
          exact iff_of_true h1' h2'
        · have h1' : ¬ ds.thresholdSeq p q s k ≤ r₁ := not_le.mpr (WithTop.coe_lt_coe.mp
            (lt_of_lt_of_le hb1 (le_trans (hbStar_le s) hge)))
          have h2' : ¬ ds.thresholdSeq p q s k ≤ r₂ := not_le.mpr (WithTop.coe_lt_coe.mp
            (lt_of_lt_of_le hb2 (le_trans (hbStar_le s) hge)))
          exact iff_of_false h1' h2'
      have hidx_eq : gonzalezIndex P ((eps / 8) * r₁) = gonzalezIndex P ((eps / 8) * r₂) := by
        rw [gonzalezIndex_eq_lowerBound P ((eps / 8) * r₁)
              (fun m ↦ decide ((((eps / 8) * r₁ : ℝ) : WithTop ℝ) ≤ gonzalezRadius P m))
              (fun _ _ _ ↦ decide_eq_true_iff),
            gonzalezIndex_eq_lowerBound P ((eps / 8) * r₂)
              (fun m ↦ decide ((((eps / 8) * r₂ : ℝ) : WithTop ℝ) ≤ gonzalezRadius P m))
              (fun _ _ _ ↦ decide_eq_true_iff)]
        refine lowerBound_congr _ _ 1 (n + 1) fun m hm1 hmn ↦ ?_
        have hk_lt : n - m < n := by omega
        have hnm : Fintype.card V - (n - m) = m := by omega
        have hne_m : gonzalezRadius P m ≠ ⊤ :=
          gonzalezRadius_ne_top P hconn hm1 (by omega)
        cases hrm : gonzalezRadius P m with
        | top => exact absurd hrm hne_m
        | coe rm =>
          have hnt := hno_thresh ⟨0, by norm_num⟩ (n - m) hk_lt
          simp only [SegmentQueryDS.thresholdSeq, hclus_rad, hnm, hrm] at hnt
          have hiff1 : (eps / 8) * r₁ ≤ rm ↔ ¬ (rm / (eps / 8) < r₁) := by
            rw [not_lt, le_div_iff₀ h08]; constructor <;> intro h <;> linarith
          have hiff2 : (eps / 8) * r₂ ≤ rm ↔ ¬ (rm / (eps / 8) < r₂) := by
            rw [not_lt, le_div_iff₀ h08]; constructor <;> intro h <;> linarith
          have hne1 : rm / (eps / 8) ≠ r₁ := by
            rcases (hbr_spec ⟨0, by norm_num⟩).2.2.2 (n - m) hk_lt with hle | hge
            · simp only [SegmentQueryDS.thresholdSeq, hclus_rad, hnm, hrm] at hle
              exact ne_of_lt (lt_of_le_of_lt (le_trans hle (haStar_ge _)) ha1)
            · simp only [SegmentQueryDS.thresholdSeq, hclus_rad, hnm, hrm] at hge
              have hlt := lt_of_lt_of_le hb1 (le_trans (hbStar_le _) hge)
              rw [WithTop.coe_lt_coe] at hlt; exact hlt.ne'
          have hne2 : rm / (eps / 8) ≠ r₂ := by
            rcases (hbr_spec ⟨0, by norm_num⟩).2.2.2 (n - m) hk_lt with hle | hge
            · simp only [SegmentQueryDS.thresholdSeq, hclus_rad, hnm, hrm] at hle
              exact ne_of_lt (lt_of_le_of_lt (le_trans hle (haStar_ge _)) ha2)
            · simp only [SegmentQueryDS.thresholdSeq, hclus_rad, hnm, hrm] at hge
              have hlt := lt_of_lt_of_le hb2 (le_trans (hbStar_le _) hge)
              rw [WithTop.coe_lt_coe] at hlt; exact hlt.ne'
          have hiff : (((eps / 8) * r₁ : ℝ) : WithTop ℝ) ≤ (rm : WithTop ℝ) ↔
              (((eps / 8) * r₂ : ℝ) : WithTop ℝ) ≤ (rm : WithTop ℝ) := by
            rw [WithTop.coe_le_coe, WithTop.coe_le_coe, hiff1, hiff2]
            have hlt_iff : rm / (eps / 8) < r₁ ↔ rm / (eps / 8) < r₂ := by
              rw [lt_iff_le_and_ne, lt_iff_le_and_ne]
              exact ⟨fun h ↦ ⟨hnt.mp h.1, hne2⟩, fun h ↦ ⟨hnt.mpr h.1, hne1⟩⟩
            exact not_congr hlt_iff
          exact decide_eq_decide.mpr hiff
      have hsq_eq : ∀ (c : Point2) (s1 s2 s3 s4 : Fin 9),
          (∀ k < n, ds.thresholdSeq p q s1 k = (ds.xSorted.getD k 0 - c 0) / 2) →
          (∀ k < n, ds.thresholdSeq p q s2 k = (c 0 - ds.xSorted.getD (n - 1 - k) 0) / 2) →
          (∀ k < n, ds.thresholdSeq p q s3 k = (ds.ySorted.getD k 0 - c 1) / 2) →
          (∀ k < n, ds.thresholdSeq p q s4 k = (c 1 - ds.ySorted.getD (n - 1 - k) 0) / 2) →
          ∀ v : V, P.pos v ∈ ((Square2D.mk c r₁).scale 2).toSet ↔
            P.pos v ∈ ((Square2D.mk c r₂).scale 2).toSet := by
        intro c s1 s2 s3 s4 hs1 hs2 hs3 hs4 v
        obtain ⟨kx, hkx, hgx⟩ := List.mem_iff_getElem.mp (hxMem v)
        obtain ⟨ky, hky, hgy⟩ := List.mem_iff_getElem.mp (hyMem v)
        have hkx_n : kx < n := hxLen ▸ hkx
        have hky_n : ky < n := hyLen ▸ hky
        have hx_get : ds.xSorted.getD kx 0 = P.pos v 0 := by
          rw [hgetD_eq ds.xSorted kx hkx, hgx]
        have hx_get_rev : ds.xSorted.getD (n - 1 - (n - 1 - kx)) 0 = P.pos v 0 := by
          rw [show n - 1 - (n - 1 - kx) = kx by omega, hx_get]
        have hy_get : ds.ySorted.getD ky 0 = P.pos v 1 := by
          rw [hgetD_eq ds.ySorted ky hky, hgy]
        have hy_get_rev : ds.ySorted.getD (n - 1 - (n - 1 - ky)) 0 = P.pos v 1 := by
          rw [show n - 1 - (n - 1 - ky) = ky by omega, hy_get]
        have h1' := hno_thresh s1 kx hkx_n
        rw [hs1 kx hkx_n, hx_get] at h1'
        have h2' := hno_thresh s2 (n - 1 - kx) (by omega)
        rw [hs2 (n - 1 - kx) (by omega), hx_get_rev] at h2'
        have h3' := hno_thresh s3 ky hky_n
        rw [hs3 ky hky_n, hy_get] at h3'
        have h4' := hno_thresh s4 (n - 1 - ky) (by omega)
        rw [hs4 (n - 1 - ky) (by omega), hy_get_rev] at h4'
        simp only [Square2D.mem_toSet_iff, Square2D.scale_center, Square2D.scale_halfSide, abs_le]
        have heq_iff : ∀ a b : ℝ, (- (2 * a) ≤ b ∧ b ≤ 2 * a) ↔ (b / 2 ≤ a ∧ (-b) / 2 ≤ a) := by
          intro a b; constructor <;> intro h <;> constructor <;> linarith
        rw [heq_iff r₁, heq_iff r₁, heq_iff r₂, heq_iff r₂]
        simp only [neg_sub]
        exact and_congr (and_congr h1' h2') (and_congr h3' h4')
      have hTp_eq : ds.clusterDS.query ⟨p, r₁⟩ = ds.clusterDS.query ⟨p, r₂⟩ := by
        rw [hclus_q ⟨p, r₁⟩ hr1, hclus_q ⟨p, r₂⟩ hr2]
        by_cases hle1 : gonzalezIndex P ((eps / 8) * r₁) ≤ 1
        · rw [gonzalezCandidateSet_of_le_one P (eps / 8) ⟨p, r₁⟩ hle1,
            gonzalezCandidateSet_of_le_one P (eps / 8) ⟨p, r₂⟩ (hidx_eq ▸ hle1)]
        · have hgt1 : 1 < gonzalezIndex P ((eps / 8) * (Square2D.mk p r₁).halfSide) := by
            change 1 < gonzalezIndex P ((eps / 8) * r₁); omega
          have hgt2 : 1 < gonzalezIndex P ((eps / 8) * (Square2D.mk p r₂).halfSide) := by
            change 1 < gonzalezIndex P ((eps / 8) * r₂); omega
          ext v
          rw [mem_gonzalezCandidateSet_of_one_lt P (eps / 8) ⟨p, r₁⟩ hgt1,
            mem_gonzalezCandidateSet_of_one_lt P (eps / 8) ⟨p, r₂⟩ hgt2]
          change (v ∈ gonzalezCenters P (gonzalezIndex P ((eps / 8) * r₁)) ∧ _) ↔
            (v ∈ gonzalezCenters P (gonzalezIndex P ((eps / 8) * r₂)) ∧ _)
          rw [hidx_eq]
          exact and_congr_right fun _ ↦
            hsq_eq p ⟨1, by norm_num⟩ ⟨2, by norm_num⟩ ⟨3, by norm_num⟩ ⟨4, by norm_num⟩
              (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) v
      have hTq_eq : ds.clusterDS.query ⟨q, r₁⟩ = ds.clusterDS.query ⟨q, r₂⟩ := by
        rw [hclus_q ⟨q, r₁⟩ hr1, hclus_q ⟨q, r₂⟩ hr2]
        by_cases hle1 : gonzalezIndex P ((eps / 8) * r₁) ≤ 1
        · rw [gonzalezCandidateSet_of_le_one P (eps / 8) ⟨q, r₁⟩ hle1,
            gonzalezCandidateSet_of_le_one P (eps / 8) ⟨q, r₂⟩ (hidx_eq ▸ hle1)]
        · have hgt1 : 1 < gonzalezIndex P ((eps / 8) * (Square2D.mk q r₁).halfSide) := by
            change 1 < gonzalezIndex P ((eps / 8) * r₁); omega
          have hgt2 : 1 < gonzalezIndex P ((eps / 8) * (Square2D.mk q r₂).halfSide) := by
            change 1 < gonzalezIndex P ((eps / 8) * r₂); omega
          ext v
          rw [mem_gonzalezCandidateSet_of_one_lt P (eps / 8) ⟨q, r₁⟩ hgt1,
            mem_gonzalezCandidateSet_of_one_lt P (eps / 8) ⟨q, r₂⟩ hgt2]
          change (v ∈ gonzalezCenters P (gonzalezIndex P ((eps / 8) * r₁)) ∧ _) ↔
            (v ∈ gonzalezCenters P (gonzalezIndex P ((eps / 8) * r₂)) ∧ _)
          rw [hidx_eq]
          exact and_congr_right fun _ ↦
            hsq_eq q ⟨5, by norm_num⟩ ⟨6, by norm_num⟩ ⟨7, by norm_num⟩ ⟨8, by norm_num⟩
              (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) v
      simp only [SegmentQueryDS.evalAtRadius, hTp_eq, hTq_eq]
    have hans_bounds : (opt : WithTop ℝ) ≤ ds.evalBracket p q aStar bStar ∧
        ds.evalBracket p q aStar bStar ≤ (((1 + eps) * opt : ℝ) : WithTop ℝ) := by
      by_cases hbtop : bStar = ⊤
      · have hans_eq : ds.evalBracket p q aStar bStar = ds.evalAtRadius p q (aStar + 1) := by
          simp only [SegmentQueryDS.evalBracket, hbtop]
        rw [hans_eq]
        refine ⟨heval_ge p q (aStar + 1), ?_⟩
        have hconst := heval_const (r₁ := aStar + 1) (r₂ := opt) (by linarith)
          (by rw [hbtop]; exact WithTop.coe_lt_top _) haStar_lt
          (by rw [hbtop]; exact WithTop.coe_lt_top _)
        rw [hconst]
        exact le_trans (heval_le p q opt hopt_pos le_rfl)
          (WithTop.coe_le_coe.mpr (by nlinarith))
      · obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp hbtop
        have hb' : bStar = (b : WithTop ℝ) := hb.symm
        obtain ⟨s, hs⟩ := hbStar_mem b hb'
        obtain ⟨hb_pos, hb_dec, hb_opt⟩ := (hbr_spec s).2.2.1 b hs
        have hdec_b : ds.evalAtRadius p q b ≤ (((1 + eps / 2) * b : ℝ) : WithTop ℝ) := by
          simp only [SegmentQueryDS.decideAt, decide_eq_true_eq] at hb_dec; exact hb_dec.2
        have hans_eq : ds.evalBracket p q aStar bStar = if aStar < b then
            min (ds.evalAtRadius p q ((aStar + b) / 2)) (ds.evalAtRadius p q b)
          else ds.evalAtRadius p q b := by
          simp only [SegmentQueryDS.evalBracket, hb']
        rw [hans_eq]
        by_cases hab : aStar < b
        · simp only [hab, ↓reduceIte]
          refine ⟨le_min (heval_ge p q ((aStar + b) / 2)) (heval_ge p q b), ?_⟩
          by_cases hbo : b ≤ opt
          · exact le_trans (min_le_right _ _)
              (le_trans hdec_b (WithTop.coe_le_coe.mpr (by nlinarith)))
          · push Not at hbo
            have hconst := heval_const (r₁ := (aStar + b) / 2) (r₂ := opt)
              (by linarith) (by rw [hb', WithTop.coe_lt_coe]; linarith)
              haStar_lt (by rw [hb', WithTop.coe_lt_coe]; exact hbo)
            exact le_trans (min_le_left _ _) (by
              rw [hconst]
              exact le_trans (heval_le p q opt hopt_pos le_rfl)
                (WithTop.coe_le_coe.mpr (by nlinarith)))
        · simp only [hab, ↓reduceIte]
          have hbo : b ≤ opt := by linarith
          exact ⟨heval_ge p q b, le_trans hdec_b (WithTop.coe_le_coe.mpr (by nlinarith))⟩
    have hq_eq : ds.query p q = SegmentQueryDS.unwrapTop (ds.evalBracket p q aStar bStar) :=
      ds.query_of_zeroMatch_false p q hzm
    by_cases hatop : ds.evalBracket p q aStar bStar = ⊤
    · rw [hatop] at hans_bounds
      exact absurd hans_bounds.2 (not_le_of_gt (WithTop.coe_lt_top _))
    · obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.mp hatop
      have hd' : ds.evalBracket p q aStar bStar = (d : WithTop ℝ) := hd.symm
      rw [hq_eq, hd']
      change opt ≤ d ∧ d ≤ (1 + eps) * opt
      rw [hd', WithTop.coe_le_coe, WithTop.coe_le_coe] at hans_bounds
      exact hans_bounds

private theorem segmentQuery_steps_of_spec (P : GeometricGraph V)
    {tau : ℕ} (htau : 1 ≤ tau) {t eps : ℝ} (ht : 1 ≤ t) (h0 : 0 < eps) (h1 : eps ≤ 1 / 2)
    (hn : 2 ≤ Fintype.card V) (ds : SegmentQueryDS P t eps)
    (hgrid_st : ∀ u v : V,
      (ds.gridDS.querySteps u v : ℝ) ≤
        9 * 10 ^ 7 * ((tau : ℝ) / (eps / 4)) * Real.sqrt P.complexity)
    (hclus_locSt : ∀ x : Point2,
      ds.clusterDS.boxLoc.locateSteps x ≤ 5 * (Nat.log 2 (4 * Fintype.card V + 9) + 1))
    (hdec_steps : ∀ (p q : Point2) (r : ℝ),
      (ds.decideSteps p q r : ℝ) ≤
        10 ^ 16 * (tau : ℝ) * t ^ 4 * (1 / eps) ^ 5 * Real.sqrt P.complexity)
    (p q : Point2) :
    (ds.querySteps p q : ℝ) ≤
      10 ^ 18 * (tau : ℝ) * t ^ 8 * (1 / eps) ^ 9 * Real.sqrt P.complexity *
        ((Nat.log 2 (4 * Fintype.card V + 9) + 1 : ℕ) : ℝ) *
        (((Nat.log 2 (4 * Fintype.card V + 9) + 1 : ℕ) : ℝ) + (tau : ℝ) / eps) := by
  set n := Fintype.card V
  have hcomp_ge_n : n ≤ P.complexity := by rw [GeometricGraph.complexity_eq]; omega
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt P.complexity := by
    have h1' : (1 : ℝ) ≤ (P.complexity : ℝ) := by exact_mod_cast (by omega : 1 ≤ P.complexity)
    rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith
  have htauR : (1 : ℝ) ≤ (tau : ℝ) := by exact_mod_cast htau
  set L : ℝ := ((Nat.log 2 (4 * n + 9) + 1 : ℕ) : ℝ)
  set T : ℝ := 10 ^ 16 * (tau : ℝ) * t ^ 4 * (1 / eps) ^ 5 * Real.sqrt P.complexity
  have hL_ge1 : 1 ≤ L := by simp only [L]; exact_mod_cast (Nat.succ_pos _)
  have hinv_ge2 : (2 : ℝ) ≤ 1 / eps := by rw [le_div_iff₀ h0]; linarith
  have ht4 : (1 : ℝ) ≤ t ^ 4 := one_le_pow₀ ht
  have he4 : (1 : ℝ) ≤ (1 / eps) ^ 4 := one_le_pow₀ (by linarith)
  have hT_ge1 : 1 ≤ T := by
    have h1' : (1 : ℝ) ≤ (tau : ℝ) * t ^ 4 := one_le_mul_of_one_le_of_one_le htauR ht4
    have h2' : (1 : ℝ) ≤ (tau : ℝ) * t ^ 4 * (1 / eps) ^ 5 :=
      one_le_mul_of_one_le_of_one_le h1' (one_le_pow₀ (by linarith))
    have h3' := one_le_mul_of_one_le_of_one_le h2' hsqrt_ge1
    have h10 : (1 : ℝ) ≤ 10 ^ 16 := by norm_num
    have hT_eq : T = 10 ^ 16 * ((tau : ℝ) * t ^ 4 * (1 / eps) ^ 5 * Real.sqrt P.complexity) := by
      dsimp only [T]; ring
    rw [hT_eq]
    exact one_le_mul_of_one_le_of_one_le h10 h3'
  have hgrid_le_T : ∀ u v : V, (ds.gridDS.querySteps u v : ℝ) ≤ T := by
    intro u v
    have h1' := hgrid_st u v
    have heq : 9 * 10 ^ 7 * ((tau : ℝ) / (eps / 4)) * Real.sqrt P.complexity =
        3.6 * 10 ^ 8 * ((tau : ℝ) * (1 / eps) * Real.sqrt P.complexity) := by
      field_simp [h0.ne']; ring
    have hprod : (1 : ℝ) ≤ t ^ 4 * (1 / eps) ^ 4 := one_le_mul_of_one_le_of_one_le ht4 he4
    have hnn : 0 ≤ (tau : ℝ) * (1 / eps) * Real.sqrt P.complexity := by positivity
    have hle' : (tau : ℝ) * (1 / eps) * Real.sqrt P.complexity ≤
        (tau : ℝ) * t ^ 4 * (1 / eps) ^ 5 * Real.sqrt P.complexity := by
      calc (tau : ℝ) * (1 / eps) * Real.sqrt P.complexity
          = ((tau : ℝ) * (1 / eps) * Real.sqrt P.complexity) * 1 := (mul_one _).symm
        _ ≤ ((tau : ℝ) * (1 / eps) * Real.sqrt P.complexity) * (t ^ 4 * (1 / eps) ^ 4) :=
            mul_le_mul_of_nonneg_left hprod hnn
        _ = (tau : ℝ) * t ^ 4 * (1 / eps) ^ 5 * Real.sqrt P.complexity := by ring
    have hc : (3.6 * 10 ^ 8 : ℝ) ≤ 10 ^ 16 := by norm_num
    have hT_eq : T = 10 ^ 16 * ((tau : ℝ) * t ^ 4 * (1 / eps) ^ 5 * Real.sqrt P.complexity) := by
      dsimp only [T]; ring
    rw [hT_eq]
    exact le_trans (by linarith) (mul_le_mul hc hle' hnn (by positivity))
  have hzero_le :
      ((ds.clusterDS.boxLoc.locateSteps p + ds.clusterDS.boxLoc.locateSteps q +
        match ds.clusterDS.boxLoc.locate p, ds.clusterDS.boxLoc.locate q with
        | some Bp, some Bq =>
          match ds.clusterDS.minRankVert Bp, ds.clusterDS.minRankVert Bq with
          | some u, some v => ds.gridDS.querySteps u v
          | _, _ => 0
        | _, _ => 0 : ℕ) : ℝ) ≤ 10 * L + T := by
    have hp_st : (ds.clusterDS.boxLoc.locateSteps p : ℝ) ≤ 5 * L := by
      simp only [L]; exact_mod_cast hclus_locSt p
    have hq_st : (ds.clusterDS.boxLoc.locateSteps q : ℝ) ≤ 5 * L := by
      simp only [L]; exact_mod_cast hclus_locSt q
    have hm_st : ((match ds.clusterDS.boxLoc.locate p, ds.clusterDS.boxLoc.locate q with
        | some Bp, some Bq =>
          match ds.clusterDS.minRankVert Bp, ds.clusterDS.minRankVert Bq with
          | some u, some v => ds.gridDS.querySteps u v
          | _, _ => 0
        | _, _ => 0 : ℕ) : ℝ) ≤ T := by
      cases hlp : ds.clusterDS.boxLoc.locate p with
      | none => simp; linarith
      | some Bp =>
        cases hlq : ds.clusterDS.boxLoc.locate q with
        | none => simp; linarith
        | some Bq =>
          dsimp only
          cases hmp : ds.clusterDS.minRankVert Bp with
          | none => simp; linarith
          | some u =>
            cases hmq : ds.clusterDS.minRankVert Bq with
            | none => simp; linarith
            | some v => exact hgrid_le_T u v
    push_cast; linarith
  have hbs_le : ((∑ s : Fin 9,
      (approxBracketCalls (ds.decideAt p q) (ds.thresholdSeq p q s) (Fintype.card V)) *
        ((Finset.range (Fintype.card V)).sup fun k ↦
          ds.decideSteps p q (ds.thresholdSeq p q s k)) : ℕ) : ℝ) ≤ 9 * (L * T) := by
    push_cast
    have heach : ∀ s : Fin 9,
        (approxBracketCalls (ds.decideAt p q) (ds.thresholdSeq p q s) (Fintype.card V) : ℝ) *
          (((Finset.range (Fintype.card V)).sup fun k ↦
            ds.decideSteps p q (ds.thresholdSeq p q s k) : ℕ) : ℝ) ≤ L * T := by
      intro s
      have hc : (approxBracketCalls (ds.decideAt p q) (ds.thresholdSeq p q s)
          (Fintype.card V) : ℝ) ≤ L := by
        have h1' := approxBracketCalls_le (ds.decideAt p q) (ds.thresholdSeq p q s) (Fintype.card V)
        have h2' : Nat.log 2 (Fintype.card V) ≤ Nat.log 2 (4 * n + 9) :=
          Nat.log_mono_right (by omega)
        simp only [L]
        exact_mod_cast (show approxBracketCalls (ds.decideAt p q) (ds.thresholdSeq p q s)
            (Fintype.card V) ≤ Nat.log 2 (4 * n + 9) + 1 by omega)
      have hsup : (((Finset.range (Fintype.card V)).sup fun k ↦
          ds.decideSteps p q (ds.thresholdSeq p q s k) : ℕ) : ℝ) ≤ T := by
        have hne : (Finset.range (Fintype.card V)).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
        obtain ⟨k, -, hk_eq⟩ := Finset.exists_mem_eq_sup (Finset.range (Fintype.card V)) hne
          (fun k ↦ ds.decideSteps p q (ds.thresholdSeq p q s k))
        rw [hk_eq]
        exact hdec_steps p q (ds.thresholdSeq p q s k)
      exact mul_le_mul hc hsup (Nat.cast_nonneg _) (by positivity)
    calc ∑ s : Fin 9,
            (approxBracketCalls (ds.decideAt p q) (ds.thresholdSeq p q s) (Fintype.card V) : ℝ) *
              (((Finset.range (Fintype.card V)).sup fun k ↦
                ds.decideSteps p q (ds.thresholdSeq p q s k) : ℕ) : ℝ)
        ≤ ∑ _s : Fin 9, (L * T) := Finset.sum_le_sum fun s _ ↦ heach s
      _ = 9 * (L * T) := by simp
  let brs : Fin 9 → ℝ × WithTop ℝ :=
    fun s ↦ approxBracket (ds.decideAt p q) (ds.thresholdSeq p q s) (Fintype.card V)
  let aStar : ℝ := (Finset.univ : Finset (Fin 9)).fold max 0 fun s ↦ (brs s).1
  let bStar : WithTop ℝ := minOverFinset (Finset.univ : Finset (Fin 9)) fun s ↦ (brs s).2
  have hfinal_le : (ds.finalBracketSteps p q aStar bStar : ℝ) ≤ 2 * T := by
    by_cases hbtop : bStar = ⊤
    · rw [hbtop]; simp only [SegmentQueryDS.finalBracketSteps]
      linarith [hdec_steps p q (aStar + 1)]
    · obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp hbtop
      rw [← hb]; simp only [SegmentQueryDS.finalBracketSteps]
      split_ifs
      · push_cast; linarith [hdec_steps p q ((aStar + b) / 2), hdec_steps p q b]
      · linarith [hdec_steps p q b]
  have htotal_le : (ds.querySteps p q : ℝ) ≤ 22 * (L * T) := by
    have hL_le : L ≤ L * T := by nlinarith
    have hT_le : T ≤ L * T := by nlinarith
    have hcast : (ds.querySteps p q : ℝ) =
        ((ds.clusterDS.boxLoc.locateSteps p + ds.clusterDS.boxLoc.locateSteps q +
          match ds.clusterDS.boxLoc.locate p, ds.clusterDS.boxLoc.locate q with
          | some Bp, some Bq =>
            match ds.clusterDS.minRankVert Bp, ds.clusterDS.minRankVert Bq with
            | some u, some v => ds.gridDS.querySteps u v
            | _, _ => 0
          | _, _ => 0 : ℕ) : ℝ) +
        ((∑ s : Fin 9,
          (approxBracketCalls (ds.decideAt p q) (ds.thresholdSeq p q s) (Fintype.card V)) *
            ((Finset.range (Fintype.card V)).sup fun k ↦
              ds.decideSteps p q (ds.thresholdSeq p q s k)) : ℕ) : ℝ) +
        (ds.finalBracketSteps p q aStar bStar : ℝ) := by
      simp only [SegmentQueryDS.querySteps, Nat.cast_add, aStar, bStar, brs]
    rw [hcast]
    linarith
  have htau_eps : (1 : ℝ) ≤ L + (tau : ℝ) / eps := by
    linarith [show 0 ≤ (tau : ℝ) / eps by positivity]
  have h1' : (1 : ℝ) ≤ t ^ 4 * (1 / eps) ^ 4 * (L + (tau : ℝ) / eps) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le ht4 he4) htau_eps
  have hLT_scale : L * T ≤
      10 ^ 16 * (tau : ℝ) * t ^ 8 * (1 / eps) ^ 9 * Real.sqrt P.complexity * L *
        (L + (tau : ℝ) / eps) := by
    have hnn : 0 ≤ L * T := by positivity
    calc L * T = (L * T) * 1 := (mul_one _).symm
      _ ≤ (L * T) * (t ^ 4 * (1 / eps) ^ 4 * (L + (tau : ℝ) / eps)) :=
          mul_le_mul_of_nonneg_left h1' hnn
      _ = 10 ^ 16 * (tau : ℝ) * t ^ 8 * (1 / eps) ^ 9 * Real.sqrt P.complexity * L *
            (L + (tau : ℝ) / eps) := by dsimp only [T]; ring
  have hnn_rhs : 0 ≤ (tau : ℝ) * t ^ 8 * (1 / eps) ^ 9 * Real.sqrt P.complexity * L *
      (L + (tau : ℝ) / eps) := by positivity
  have hc22 : (22 * 10 ^ 16 : ℝ) ≤ 10 ^ 18 := by norm_num
  calc (ds.querySteps p q : ℝ)
      ≤ 22 * (L * T) := htotal_le
    _ ≤ 22 * (10 ^ 16 * (tau : ℝ) * t ^ 8 * (1 / eps) ^ 9 * Real.sqrt P.complexity * L *
          (L + (tau : ℝ) / eps)) := mul_le_mul_of_nonneg_left hLT_scale (by norm_num)
    _ = (22 * 10 ^ 16) * ((tau : ℝ) * t ^ 8 * (1 / eps) ^ 9 * Real.sqrt P.complexity * L *
          (L + (tau : ℝ) / eps)) := by ring
    _ ≤ 10 ^ 18 * ((tau : ℝ) * t ^ 8 * (1 / eps) ^ 9 * Real.sqrt P.complexity * L *
          (L + (tau : ℝ) / eps)) := mul_le_mul_of_nonneg_right hc22 hnn_rhs
    _ = 10 ^ 18 * (tau : ℝ) * t ^ 8 * (1 / eps) ^ 9 * Real.sqrt P.complexity * L *
          (L + (tau : ℝ) / eps) := by ring

/-- **Theorem 15 (`thm:segm`, `main.tex:832-870`, distance queries)**:
Given a `τ`-lanky `t`-spanner `P = (V, E)` of complexity `n` (`1 ≤ τ`, `1 ≤ t`, `2 ≤ |V|`) and
`0 < ε ≤ 1 / 2`, we construct a concrete `SegmentQueryDS P t eps` achieving:
- `(1 + ε)`-approximate segment map-matching distance queries
  (`minGraphFrechet P (segmentCurve p q) ≤ ds.query p q` and
  `ds.query p q ≤ (1 + ε) * minGraphFrechet P (segmentCurve p q)`),
- Space `O(τ χ(ε)² n √n)`,
- Preprocessing `O(τ χ(ε)² n^{3/2})` single-segment Fréchet calls (hence `O(τ χ(ε)² n^{5/2} log n)`
  total time),
- Decision query time `O(τ t⁴ ε⁻⁵ √n)`,
- Optimization distance query time `O(τ t⁸ ε⁻⁹ √n log n (log n + τ / ε))`.

(Path reporting for `thm:segm` is intentionally omitted because its proof depends on the
unconditionally refuted subpath-optimality and grid-snapping claims at `main.tex:720-743`; see
`ReportingAudit.lean`.) -/
theorem theorem_segment_queries (P : GeometricGraph V)
    {tau : ℕ} (hlanky : P.IsLanky tau) (htau : 1 ≤ tau)
    {t : ℝ} (hspan : P.IsSpanner t) (ht : 1 ≤ t)
    (hn : 2 ≤ Fintype.card V)
    {eps : ℝ} (h0 : 0 < eps) (h1 : eps ≤ 1 / 2) :
    ∃ ds : SegmentQueryDS P t eps,
      (∀ p q : Point2,
        minGraphFrechet P (segmentCurve p q) ≤ ds.query p q ∧
        ds.query p q ≤ (1 + eps) * minGraphFrechet P (segmentCurve p q)) ∧
      (ds.space : ℝ) ≤
        10 ^ 22 * (tau : ℝ) * (chi eps) ^ 2 * (P.complexity : ℝ) * Real.sqrt P.complexity ∧
      (ds.gridDS.segFrechetCalls : ℝ) ≤
        10 ^ 22 * (tau : ℝ) * (chi eps) ^ 2 * (P.complexity : ℝ) * Real.sqrt P.complexity ∧
      (∀ p q : Point2, ∀ r : ℝ,
        (ds.decideSteps p q r : ℝ) ≤
          10 ^ 16 * (tau : ℝ) * t ^ 4 * (1 / eps) ^ 5 * Real.sqrt P.complexity) ∧
      (∀ p q : Point2,
        (ds.querySteps p q : ℝ) ≤
          10 ^ 18 * (tau : ℝ) * t ^ 8 * (1 / eps) ^ 9 * Real.sqrt P.complexity *
            ((Nat.log 2 (4 * Fintype.card V + 9) + 1 : ℕ) : ℝ) *
            (((Nat.log 2 (4 * Fintype.card V + 9) + 1 : ℕ) : ℝ) + (tau : ℝ) / eps)) := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hconn : P.graph.Connected := hspan.connected
  have h04 : 0 < eps / 4 := by linarith
  have h14 : eps / 4 ≤ 1 / 2 := by linarith
  have h08 : 0 < eps / 8 := by linarith
  have h18 : eps / 8 ≤ 1 := by linarith
  obtain ⟨gridDS, hgrid_q, hgrid_sp, hgrid_calls, hgrid_st⟩ :=
    lemma_grid_all P hlanky htau hn h04 h14
  obtain ⟨clusterDS, hclus_q, hclus_sp, hclus_loc, hclus_locSt, hclus_minMem, hclus_rad⟩ :=
    lemma_cluster_ds P hspan ht h08 h18
  set n := Fintype.card V
  let leB : ℝ → ℝ → Bool := fun a b ↦ decide (a ≤ b)
  let xList : List ℝ := ((Finset.univ : Finset V).toList.map fun v ↦ P.pos v 0).mergeSort leB
  let yList : List ℝ := ((Finset.univ : Finset V).toList.map fun v ↦ P.pos v 1).mergeSort leB
  have hxLen : xList.length = n := by simp [xList, n]
  have hyLen : yList.length = n := by simp [yList, n]
  have hleB_trans : ∀ a b c, leB a b = true → leB b c = true → leB a c = true :=
    fun _ _ _ h1 h2 ↦ decide_eq_true (le_trans (of_decide_eq_true h1) (of_decide_eq_true h2))
  have hleB_tot : ∀ a b, (leB a b || leB b a) = true := fun a b ↦ by
    rcases le_total a b with h | h <;> simp [leB, h]
  have hxSorted : xList.Pairwise (· ≤ ·) :=
    (List.pairwise_mergeSort hleB_trans hleB_tot _).imp fun h ↦ of_decide_eq_true h
  have hySorted : yList.Pairwise (· ≤ ·) :=
    (List.pairwise_mergeSort hleB_trans hleB_tot _).imp fun h ↦ of_decide_eq_true h
  have hxMem : ∀ v : V, P.pos v 0 ∈ xList := fun v ↦ by
    rw [List.mem_mergeSort]
    exact List.mem_map.mpr ⟨v, Finset.mem_toList.mpr (Finset.mem_univ v), rfl⟩
  have hyMem : ∀ v : V, P.pos v 1 ∈ yList := fun v ↦ by
    rw [List.mem_mergeSort]
    exact List.mem_map.mpr ⟨v, Finset.mem_toList.mpr (Finset.mem_univ v), rfl⟩
  let ds : SegmentQueryDS P t eps :=
    { gridDS := gridDS
      clusterDS := clusterDS
      xSorted := xList
      ySorted := yList }
  -- Bound `chi (eps / 4) ≤ 80 * chi eps`
  have hchi4 : chi (eps / 4) ≤ 80 * chi eps := chi_div_four_le h0 h1
  have hchi4_sq : (chi (eps / 4)) ^ 2 ≤ 6400 * (chi eps) ^ 2 := by
    have hsq : (chi (eps / 4)) ^ 2 ≤ (80 * chi eps) ^ 2 :=
      pow_le_pow_left₀ (chi_pos h04 h14).le hchi4 2
    linarith [show (80 * chi eps) ^ 2 = 6400 * (chi eps) ^ 2 by ring]
  have hchi_ge1 : 1 ≤ (chi eps) ^ 2 := by
    have hge : 1 ≤ chi eps := one_le_chi h0 h1
    nlinarith
  have hcomp_ge_n : n ≤ P.complexity := by rw [GeometricGraph.complexity_eq]; omega
  have hsqrt_ge1 : 1 ≤ Real.sqrt P.complexity := by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]
    have h1' : (1 : ℝ) ≤ (P.complexity : ℝ) := by exact_mod_cast (show 1 ≤ P.complexity by omega)
    linarith
  have htauR : (1 : ℝ) ≤ (tau : ℝ) := by exact_mod_cast htau
  have hgrid_calls_bound : (ds.gridDS.segFrechetCalls : ℝ) ≤
      10 ^ 22 * (tau : ℝ) * (chi eps) ^ 2 * (P.complexity : ℝ) * Real.sqrt P.complexity := by
    have hnn : 0 ≤ (tau : ℝ) * (P.complexity : ℝ) * Real.sqrt P.complexity := by positivity
    calc (gridDS.segFrechetCalls : ℝ)
        ≤ 10 ^ 18 * (tau : ℝ) * (chi (eps / 4)) ^ 2 * (P.complexity : ℝ) * Real.sqrt P.complexity :=
          hgrid_calls
      _ = (10 ^ 18 * ((tau : ℝ) * (P.complexity : ℝ) * Real.sqrt P.complexity)) *
            (chi (eps / 4)) ^ 2 := by ring
      _ ≤ (10 ^ 18 * ((tau : ℝ) * (P.complexity : ℝ) * Real.sqrt P.complexity)) *
            (6400 * (chi eps) ^ 2) := mul_le_mul_of_nonneg_left hchi4_sq (by positivity)
      _ = 6.4 * 10 ^ 21 * (tau : ℝ) * (chi eps) ^ 2 * (P.complexity : ℝ) *
            Real.sqrt P.complexity := by ring
      _ ≤ 10 ^ 22 * (tau : ℝ) * (chi eps) ^ 2 * (P.complexity : ℝ) * Real.sqrt P.complexity := by
          have : 0 ≤ (tau : ℝ) * (chi eps) ^ 2 * (P.complexity : ℝ) * Real.sqrt P.complexity := by
            positivity
          linarith
  have hspace_bound : (ds.space : ℝ) ≤
      10 ^ 22 * (tau : ℝ) * (chi eps) ^ 2 * (P.complexity : ℝ) * Real.sqrt P.complexity := by
    have hgrid_sp_bound : (gridDS.space : ℝ) ≤
        6.4 * 10 ^ 21 * (tau : ℝ) * (chi eps) ^ 2 * (P.complexity : ℝ) *
          Real.sqrt P.complexity := by
      calc (gridDS.space : ℝ)
          ≤ 10 ^ 18 * (tau : ℝ) * (chi (eps / 4)) ^ 2 * (P.complexity : ℝ) *
              Real.sqrt P.complexity := hgrid_sp
        _ = (10 ^ 18 * ((tau : ℝ) * (P.complexity : ℝ) * Real.sqrt P.complexity)) *
              (chi (eps / 4)) ^ 2 := by ring
        _ ≤ (10 ^ 18 * ((tau : ℝ) * (P.complexity : ℝ) * Real.sqrt P.complexity)) *
              (6400 * (chi eps) ^ 2) := mul_le_mul_of_nonneg_left hchi4_sq (by positivity)
        _ = 6.4 * 10 ^ 21 * (tau : ℝ) * (chi eps) ^ 2 * (P.complexity : ℝ) *
              Real.sqrt P.complexity := by ring
    have hrest_nat : clusterDS.space + 2 * n ≤ 22 * P.complexity := by omega
    have hrest_R : (clusterDS.space : ℝ) + 2 * (n : ℝ) ≤ 22 * (P.complexity : ℝ) := by
      exact_mod_cast hrest_nat
    have hrest_full : 22 * (P.complexity : ℝ) ≤
        22 * (tau : ℝ) * (chi eps) ^ 2 * (P.complexity : ℝ) * Real.sqrt P.complexity := by
      have hprod1 : (1 : ℝ) ≤ (tau : ℝ) * (chi eps) ^ 2 * Real.sqrt P.complexity :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le htauR hchi_ge1) hsqrt_ge1
      calc 22 * (P.complexity : ℝ) = (22 * (P.complexity : ℝ)) * 1 := (mul_one _).symm
        _ ≤ (22 * (P.complexity : ℝ)) * ((tau : ℝ) * (chi eps) ^ 2 * Real.sqrt P.complexity) :=
          mul_le_mul_of_nonneg_left hprod1 (by positivity)
        _ = 22 * (tau : ℝ) * (chi eps) ^ 2 * (P.complexity : ℝ) * Real.sqrt P.complexity := by ring
    simp only [SegmentQueryDS.space, ds]
    push_cast
    have hnn : 0 ≤ (tau : ℝ) * (chi eps) ^ 2 * (P.complexity : ℝ) * Real.sqrt P.complexity := by
      positivity
    linarith
  have hdec_steps : ∀ p q : Point2, ∀ r : ℝ,
      (ds.decideSteps p q r : ℝ) ≤
        10 ^ 16 * (tau : ℝ) * t ^ 4 * (1 / eps) ^ 5 * Real.sqrt P.complexity :=
    fun p q r ↦ decideSteps_le_bound htau ht h0 h1 hn ds hgrid_st
      (fun S hS ↦ (hclus_q S hS).2.1) (fun S hS ↦ (hclus_q S hS).2.2.2) p q r
  -- Core evaluation bounds for `evalAtRadius`
  have heval_ge : ∀ p q : Point2, ∀ r : ℝ,
      (minGraphFrechet P (segmentCurve p q) : WithTop ℝ) ≤ ds.evalAtRadius p q r := by
    intro p q r
    refine le_minOverFinset fun u' _ ↦ le_minOverFinset fun v' _ ↦ ?_
    have h1' := (hgrid_q u' v' p q).1
    obtain ⟨π', -, hπ'⟩ := exists_optimal_isPath_segment P (hconn u' v') p q
    have hmg : (minGraphFrechet P (segmentCurve p q) : WithTop ℝ) ≤
        minWalkFrechet P u' v' (segmentCurve p q) := by
      rw [hπ', WithTop.coe_le_coe]
      exact minGraphFrechet_le P π' (segmentCurve p q)
    exact le_trans hmg h1'
  have heval_le : ∀ p q : Point2, ∀ r : ℝ, 0 < r →
      minGraphFrechet P (segmentCurve p q) ≤ r →
      ds.evalAtRadius p q r ≤ (((1 + eps / 2) * r : ℝ) : WithTop ℝ) := by
    intro p q r hr hopt_le
    obtain ⟨u, v, π, -, hπ⟩ := exists_optimal_graph_isPath_segment P p q
    have hfr_le : frechetDist (PolygonalCurve.ofWalk P π).eval (segmentCurve p q) ≤ r := by
      rw [← hπ]; exact hopt_le
    obtain ⟨hup, hvq, -⟩ := (frechetDist_walk_segment_le_iff P π p q).mp hfr_le
    have huS : P.pos u ∈ (Square2D.mk p r).toSet := by
      rw [Square2D.mem_toSet_iff]
      exact ⟨le_trans (abs_sub_le_dist_point2 (P.pos u) p 0) hup,
        le_trans (abs_sub_le_dist_point2 (P.pos u) p 1) hup⟩
    have hvS : P.pos v ∈ (Square2D.mk q r).toSet := by
      rw [Square2D.mem_toSet_iff]
      exact ⟨le_trans (abs_sub_le_dist_point2 (P.pos v) q 0) hvq,
        le_trans (abs_sub_le_dist_point2 (P.pos v) q 1) hvq⟩
    obtain ⟨u', hu'T, hdu⟩ := (hclus_q ⟨p, r⟩ hr).2.2.1 u huS
    obtain ⟨v', hv'T, hdv⟩ := (hclus_q ⟨q, r⟩ hr).2.2.1 v hvS
    obtain ⟨π_u, -, hπ_u⟩ := P.exists_isPath_walkLength_eq_vertexDist (hconn u' u)
    obtain ⟨π_v, -, hπ_v⟩ := P.exists_isPath_walkLength_eq_vertexDist (hconn v v')
    have hwu : P.walkLength π_u ≤ (eps / 8) * r := by
      rw [hπ_u, P.vertexDist_comm]; exact hdu
    have hwv : P.walkLength π_v ≤ (eps / 8) * r := by rw [hπ_v]; exact hdv
    have hext := frechetDist_walk_extend_segment_le P π_u π π_v p q hfr_le hwu hwv
    obtain ⟨π_opt, -, hπ_opt⟩ := exists_optimal_isPath_segment P (hconn u' v') p q
    set d' := frechetDist (PolygonalCurve.ofWalk P π_opt).eval (segmentCurve p q)
    have hd'_le : d' ≤ r + (eps / 8) * r := by
      have h1' : (d' : WithTop ℝ) ≤ ((r + (eps / 8) * r : ℝ) : WithTop ℝ) := by
        rw [← hπ_opt]
        exact le_trans (minWalkFrechet_le P (π_u.append (π.append π_v)) _)
          (WithTop.coe_le_coe.mpr hext)
      exact WithTop.coe_le_coe.mp h1'
    have hq_le : gridDS.query u' v' p q ≤ (((1 + eps / 2) * r : ℝ) : WithTop ℝ) := by
      have h1' := (hgrid_q u' v' p q).2.1 d' hπ_opt
      have h2' : (1 + eps / 4) * d' ≤ (1 + eps / 2) * r := by
        have h3' : (1 + eps / 4) * (1 + eps / 8) ≤ 1 + eps / 2 := by nlinarith
        calc (1 + eps / 4) * d'
            ≤ (1 + eps / 4) * ((1 + eps / 8) * r) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = ((1 + eps / 4) * (1 + eps / 8)) * r := by ring
          _ ≤ (1 + eps / 2) * r := mul_le_mul_of_nonneg_right h3' hr.le
      exact le_trans h1' (WithTop.coe_le_coe.mpr h2')
    exact le_trans (minOverFinset_le hu'T) (le_trans (minOverFinset_le hv'T) hq_le)
  refine ⟨ds,
    fun p q ↦ segmentQuery_approx_of_spec P h0 h1 hconn ds hgrid_q
      (fun S hr ↦ (hclus_q S hr).1) hclus_loc hclus_rad hxLen hyLen hxSorted hySorted hxMem hyMem
      heval_ge heval_le p q,
    hspace_bound, hgrid_calls_bound, hdec_steps,
    fun p q ↦ segmentQuery_steps_of_spec P htau ht h0 h1 hn ds hgrid_st hclus_locSt hdec_steps p q⟩

end SegmentQueriesSection

end Papers.arxiv_2407_19304
