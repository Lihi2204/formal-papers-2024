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
public import Papers.arxiv_2407_19304.LowDensity3D
public import Papers.arxiv_2407_19304.MetricGraphDecomp
public import Papers.arxiv_2407_19304.SegmentQuery

import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Sequences
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Map-Matching Data Structure, Decision Procedure, and Exact Zero-Distance Check

This module builds the core data structure `MapMatchingDS` and decision primitives for
**Theorem 1 (`thm:main`, `main.tex:226-239, 1044-1092`, distance queries)** of `arXiv:2407.19304`:

* `phi` and `epsEff`: the complexity parameter `φ = (λ / ε³ + t² / ε²)²` and internal clamped
  accuracy `min ε (1 / 2)` supporting the full open range `0 < ε < 1`.
* `MapMatchingDS`: combines `GridAllDS`, `LowDensityDS`, pre-sorted vertex coordinate arrays
  `xSorted`/`ySorted`, pre-sorted 3D trough box `z`-boundary array `zSorted`, and `rZero`.
* `segFeasible`, `mmqLayer`, `mmqDecide`, `mmqDecideSteps`: layered-DAG `(1 + ε'/2)`-approximate
  decision procedure running in `O(m √n · (λ / ε) · φ)` steps with at most 4 `gridDS` queries per
  candidate edge.
* `edgeProjPoint`, `zeroPoints`, `mmqZeroMatch`: exact zero-distance realization test
  `mmqZeroMatch = true ↔ minMetricGraphFrechet P hconn Q.eval = 0`.
-/

public section

open scoped unitInterval

namespace Papers.arxiv_2407_19304

/-! ### Complexity parameter `φ`, clamped accuracy `epsEff`, and helper bounds -/

/-- Complexity parameter `φ = (λ / ε³ + t² / ε²)²` from `thm:main` (`main.tex:230, 1077`). -/
noncomputable def phi (lam : ℕ) (t eps : ℝ) : ℝ :=
  ((lam : ℝ) / eps ^ 3 + t ^ 2 / eps ^ 2) ^ 2

theorem phi_eq (lam : ℕ) (t eps : ℝ) :
    phi lam t eps = ((lam : ℝ) / eps ^ 3 + t ^ 2 / eps ^ 2) ^ 2 := by rfl

/-- Internal clamped accuracy `min ε (1 / 2)`, allowing `thm:main` to hold for all `0 < ε < 1`
while internal `GridAllDS` components satisfy `0 < δ ≤ 1 / 2`. -/
noncomputable def epsEff (eps : ℝ) : ℝ := min eps (1 / 2)

theorem epsEff_pos {eps : ℝ} (h0 : 0 < eps) : 0 < epsEff eps :=
  lt_min h0 (by norm_num)

theorem epsEff_le_half (eps : ℝ) : epsEff eps ≤ 1 / 2 :=
  min_le_right _ _

theorem epsEff_le (eps : ℝ) : epsEff eps ≤ eps :=
  min_le_left _ _

theorem one_div_epsEff_le {eps : ℝ} (h0 : 0 < eps) (h1 : eps < 1) :
    1 / epsEff eps ≤ 2 / eps := by
  unfold epsEff
  rcases le_total eps (1 / 2) with h | h
  · rw [min_eq_left h]
    have : 0 < 1 / eps := by positivity
    linarith [show 2 / eps = 2 * (1 / eps) by ring]
  · rw [min_eq_right h]
    rw [div_le_div_iff₀ (by norm_num) h0]
    linarith

theorem chi_epsEff_le {eps : ℝ} (h0 : 0 < eps) :
    chi (epsEff eps) ≤ 4 * max 1 (chi eps) := by
  unfold epsEff
  rcases le_total eps (1 / 2) with h | h
  · rw [min_eq_left h]
    have hpos : 0 < chi eps := chi_pos h0 h
    linarith [le_max_right 1 (chi eps)]
  · rw [min_eq_right h]
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have hchi_half : chi (1 / 2) ≤ 4 := by
      rw [chi_eq]
      have h1' : (1 : ℝ) / (1 / 2 : ℝ) = 2 := by norm_num
      have h2' : (1 : ℝ) / (1 / 2 : ℝ) ^ 2 = 4 := by norm_num
      rw [h1', h2']
      linarith
    have hm : 1 ≤ max 1 (chi eps) := le_max_left _ _
    linarith

theorem one_div_sq_le_four_max_chi_sq {eps : ℝ} (h0 : 0 < eps) :
    1 / eps ^ 2 ≤ 4 * (max 1 (chi eps)) ^ 2 := by
  rcases le_total eps (1 / 2) with h | h
  · have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
        have := Real.add_one_le_exp (-(1 / 2 : ℝ)); linarith
      rw [Real.exp_neg] at h1
      have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
      have hexp : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have hmul := mul_le_mul_of_nonneg_right h1 hpos.le
        rw [inv_mul_cancel₀ hpos.ne'] at hmul
        linarith
      have hlog := Real.log_le_log hpos hexp
      rwa [Real.log_exp] at hlog
    have hlog : (1 / 2 : ℝ) ≤ Real.log (1 / eps) := by
      have hge : (2 : ℝ) ≤ 1 / eps := by rw [le_div_iff₀ h0]; linarith
      exact le_trans hlog2 (Real.log_le_log (by norm_num) hge)
    have hchi_ge : (1 / 2 : ℝ) * (1 / eps ^ 2) ≤ chi eps := by
      rw [chi_eq]
      have hnn : 0 ≤ 1 / eps ^ 2 := by positivity
      nlinarith
    have hm : chi eps ≤ max 1 (chi eps) := le_max_right _ _
    have hm1 : 1 ≤ max 1 (chi eps) := le_max_left _ _
    have hmsq : max 1 (chi eps) ≤ (max 1 (chi eps)) ^ 2 := by nlinarith
    linarith
  · have hle : 1 / eps ^ 2 ≤ 4 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hm1 : 1 ≤ max 1 (chi eps) := le_max_left _ _
    have hmsq : 1 ≤ (max 1 (chi eps)) ^ 2 := by nlinarith
    linarith

theorem phi_epsEff_le {lam : ℕ} {t eps : ℝ} (h0 : 0 < eps) (h1 : eps < 1) :
    phi lam t (epsEff eps) ≤ 64 * phi lam t eps := by
  have hinv := one_div_epsEff_le h0 h1
  have h0' := epsEff_pos h0
  have h2 : 1 / epsEff eps ^ 2 ≤ 4 / eps ^ 2 := by
    have hsq : (1 / epsEff eps) ^ 2 ≤ (2 / eps) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hinv 2
    have heq1 : (1 / epsEff eps) ^ 2 = 1 / epsEff eps ^ 2 := by ring
    have heq2 : (2 / eps) ^ 2 = 4 / eps ^ 2 := by ring
    linarith
  have h3 : 1 / epsEff eps ^ 3 ≤ 8 / eps ^ 3 := by
    have hcu : (1 / epsEff eps) ^ 3 ≤ (2 / eps) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hinv 3
    have heq1 : (1 / epsEff eps) ^ 3 = 1 / epsEff eps ^ 3 := by ring
    have heq2 : (2 / eps) ^ 3 = 8 / eps ^ 3 := by ring
    linarith
  have hsum : (lam : ℝ) / epsEff eps ^ 3 + t ^ 2 / epsEff eps ^ 2 ≤
      8 * ((lam : ℝ) / eps ^ 3 + t ^ 2 / eps ^ 2) := by
    have hA : (lam : ℝ) / epsEff eps ^ 3 ≤ 8 * ((lam : ℝ) / eps ^ 3) := by
      have := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) lam)
      linarith [show (lam : ℝ) * (1 / epsEff eps ^ 3) = (lam : ℝ) / epsEff eps ^ 3 by ring,
        show (lam : ℝ) * (8 / eps ^ 3) = 8 * ((lam : ℝ) / eps ^ 3) by ring]
    have hB : t ^ 2 / epsEff eps ^ 2 ≤ 4 * (t ^ 2 / eps ^ 2) := by
      have := mul_le_mul_of_nonneg_left h2 (sq_nonneg t)
      linarith [show t ^ 2 * (1 / epsEff eps ^ 2) = t ^ 2 / epsEff eps ^ 2 by ring,
        show t ^ 2 * (4 / eps ^ 2) = 4 * (t ^ 2 / eps ^ 2) by ring]
    have hnn : 0 ≤ t ^ 2 / eps ^ 2 := by positivity
    linarith
  unfold phi
  have hsq := pow_le_pow_left₀ (by positivity) hsum 2
  linarith [show (8 * ((lam : ℝ) / eps ^ 3 + t ^ 2 / eps ^ 2)) ^ 2 =
    64 * ((lam : ℝ) / eps ^ 3 + t ^ 2 / eps ^ 2) ^ 2 by ring]

theorem one_le_phi {lam : ℕ} (hlam : 1 ≤ lam) {t eps : ℝ} (h0 : 0 < eps) (h1 : eps < 1) :
    1 ≤ phi lam t eps := by
  unfold phi
  have hlamR : (1 : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hlam
  have h1e : 1 ≤ 1 / eps := (one_le_div h0).mpr h1.le
  have h1e3 : 1 ≤ (1 / eps) ^ 3 := one_le_pow₀ h1e
  have hterm : 1 ≤ (lam : ℝ) / eps ^ 3 := by
    have : (lam : ℝ) / eps ^ 3 = (lam : ℝ) * (1 / eps) ^ 3 := by ring
    rw [this]; exact one_le_mul_of_one_le_of_one_le hlamR h1e3
  have hnn : 0 ≤ t ^ 2 / eps ^ 2 := by positivity
  nlinarith

theorem log_le_eight_sqrt (n : ℕ) (hn : 1 ≤ n) :
    ((Nat.log 2 (16 * n + 9) + 1 : ℕ) : ℝ) ≤ 8 * Real.sqrt n := by
  have hpow : ∀ k : ℕ, k ^ 2 ≤ 2 ^ k + 2 := by
    intro k
    induction k with
    | zero => norm_num
    | succ m ih =>
      rcases m with _ | _ | _ | m'
      · norm_num
      · norm_num
      · norm_num
      · have h3 : 2 * (m' + 3) + 1 ≤ (m' + 3) ^ 2 := by nlinarith
        have hpow_ge : 8 ≤ 2 ^ (m' + 3) := by
          have : 2 ^ 3 ≤ 2 ^ (m' + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have hstep : 2 ^ (m' + 3 + 1) = 2 * 2 ^ (m' + 3) := by ring
        nlinarith
  set L := Nat.log 2 (16 * n + 9) + 1
  have hnat : L ^ 2 ≤ 64 * n := by
    by_cases hL : L ≤ 7
    · nlinarith
    · have hge8 : 8 ≤ L := by omega
      set m := L - 1
      have hLm1 : L = m + 1 := by omega
      have hm7 : 7 ≤ m := by omega
      have hlog : 2 ^ m ≤ 16 * n + 9 := Nat.pow_log_le_self 2 (by omega)
      have hsq1 : m ^ 2 ≤ 2 ^ m + 2 := hpow m
      have hsq2 : L ^ 2 ≤ 2 * m ^ 2 := by rw [hLm1]; nlinarith
      nlinarith
  have hsqR : ((L : ℕ) : ℝ) ^ 2 ≤ (8 * Real.sqrt n) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    have hnatR : ((L : ℕ) : ℝ) ^ 2 ≤ 64 * (n : ℝ) := by exact_mod_cast hnat
    linarith
  nlinarith [Nat.cast_nonneg (α := ℝ) L, Real.sqrt_nonneg n]

/-! ### `MapMatchingDS` data structure and layered-DAG decision procedure -/

/-- Concrete data structure for **Theorem 1 (`thm:main`, `main.tex:226-239, 1044-1092`, distance
queries)** on a finite connected `λ`-low-density `t`-spanner `P`: combines `GridAllDS`,
`LowDensityDS`, pre-sorted vertex coordinate arrays `xSorted`/`ySorted`, pre-sorted 3D trough box
`z`-boundary array `zSorted`, and a positive minimum edge-length scale `rZero` for exact
zero-distance checking. -/
structure MapMatchingDS {V : Type*} [Fintype V] [DecidableEq V]
    (P : GeometricGraph V) (hconn : P.graph.Connected) (t eps : ℝ) where
  /-- All-pairs fixed-endpoint `(1 + ε'/4)`-approximate segment query oracle (`lem:grid_all`). -/
  gridDS : GridAllDS P (epsEff eps / 4)
  /-- Low-density 3D trough candidate-point oracle (`lem:ld_ds`) at accuracy `ε' / 16`. -/
  ldDS : LowDensityDS P hconn t (epsEff eps / 16)
  /-- Pre-sorted vertex `x`-coordinates (`|V|` entries). -/
  xSorted : List ℝ
  /-- Pre-sorted vertex `y`-coordinates (`|V|` entries). -/
  ySorted : List ℝ
  /-- Pre-sorted halved `z`-boundaries of all 3D boxes in `ldDS.boxes` (`≤ 16 n` entries). -/
  zSorted : List ℝ
  /-- Positive lower bound `≤ min(1, min_{e ∈ E} |e|)` used for exact zero-distance lookup. -/
  rZero : ℝ

namespace MapMatchingDS

variable {V : Type*} [Fintype V] [DecidableEq V] {P : GeometricGraph V}
  {hconn : P.graph.Connected} {t eps : ℝ}

/-- Total space usage of `MapMatchingDS`. -/
noncomputable def space (ds : MapMatchingDS P hconn t eps) : ℕ :=
  ds.gridDS.space + ds.ldDS.space + 2 * Fintype.card V + ds.zSorted.length

theorem space_eq (ds : MapMatchingDS P hconn t eps) :
    ds.space = ds.gridDS.space + ds.ldDS.space + 2 * Fintype.card V + ds.zSorted.length := by rfl

/-- Candidate metric-graph points near `q` at decision threshold `r` (queries `ldDS` on the
doubled square `⟨q, 2r⟩`). -/
noncomputable def candSet (ds : MapMatchingDS P hconn t eps) (q : Point2) (r : ℝ) :
    Finset (SimpleGraph.MetricGraph (P.toWeightedGraph hconn)) :=
  ds.ldDS.query ⟨q, 2 * r⟩

/-- Single-segment feasibility test between candidate metric-graph points `x` and `y` against line
segment `p q` at decision radius `r`, issuing at most `4` calls to `ds.gridDS.query`. -/
noncomputable def segFeasible (ds : MapMatchingDS P hconn t eps) (p q : Point2) (r : ℝ)
    (x y : SimpleGraph.MetricGraph (P.toWeightedGraph hconn)) : Bool := by
  classical
  let δ := epsEff eps
  let r1 := (1 + 3 * δ / 16) * r
  let r2 := (1 + δ / 2) * r
  exact decide (dist (P.embed hconn x) p ≤ r2 ∧ dist (P.embed hconn y) q ≤ r2 ∧
    (SameEdge x y ∨
      ∃ u ∈ endpointsFinset x, ∃ v ∈ endpointsFinset y,
        match freeSpaceInterval (P.pos u) p q r1, freeSpaceInterval (P.pos v) p q r1 with
        | some (lo_u, _), some (_, hi_v) =>
          lo_u ≤ hi_v ∧
          ds.gridDS.query u v (segmentCurve p q lo_u) (segmentCurve p q hi_v) ≤ (r2 : WithTop ℝ)
        | _, _ => False))

/-- Exact step count of one `segFeasible` evaluation (`≤ 1 + 4 * maxQuerySteps`). -/
noncomputable def segFeasibleSteps (ds : MapMatchingDS P hconn t eps)
    (x y : SimpleGraph.MetricGraph (P.toWeightedGraph hconn)) : ℕ :=
  1 + ∑ u ∈ endpointsFinset x, ∑ v ∈ endpointsFinset y, ds.gridDS.querySteps u v

theorem segFeasibleSteps_eq (ds : MapMatchingDS P hconn t eps)
    (x y : SimpleGraph.MetricGraph (P.toWeightedGraph hconn)) :
    ds.segFeasibleSteps x y =
      1 + ∑ u ∈ endpointsFinset x, ∑ v ∈ endpointsFinset y, ds.gridDS.querySteps u v := by rfl

/-- Forward reachability layer `j` (`0 ≤ j ≤ Q.numSegs`) in the map-matching DAG for query curve
`Q` at threshold `r`. -/
noncomputable def mmqLayer (ds : MapMatchingDS P hconn t eps) (Q : PolygonalCurve Point2) (r : ℝ) :
    ∀ j : ℕ, j ≤ Q.numSegs → Finset (SimpleGraph.MetricGraph (P.toWeightedGraph hconn))
  | 0, _ => by
    classical
    let δ := epsEff eps
    exact (ds.candSet (Q.vert ⟨0, Nat.zero_lt_succ _⟩) r).filter fun x ↦
      dist (P.embed hconn x) (Q.vert ⟨0, Nat.zero_lt_succ _⟩) ≤ (1 + δ / 2) * r
  | j + 1, hj => by
    classical
    let prev := ds.mmqLayer Q r j (Nat.le_of_succ_le hj)
    exact (ds.candSet (Q.vert ⟨j + 1, Nat.lt_succ_of_le hj⟩) r).filter fun y ↦
      ∃ x ∈ prev, ds.segFeasible (Q.vert ⟨j, by omega⟩) (Q.vert ⟨j + 1, Nat.lt_succ_of_le hj⟩)
        r x y = true

/-- Approximate decision oracle for `minMetricGraphFrechet P hconn Q.eval` at threshold `r`. -/
noncomputable def mmqDecide (ds : MapMatchingDS P hconn t eps) (Q : PolygonalCurve Point2)
    (r : ℝ) : Bool := by
  classical
  exact decide (0 < r ∧ (ds.mmqLayer Q r Q.numSegs le_rfl).Nonempty)

/-- Exact step count of one `mmqDecide ds Q r` call (`1` step when `r ≤ 0`). -/
noncomputable def mmqDecideSteps (ds : MapMatchingDS P hconn t eps) (Q : PolygonalCurve Point2)
    (r : ℝ) : ℕ := by
  classical
  exact if 0 < r then
    (∑ j : Fin (Q.numSegs + 1),
      (ds.ldDS.querySteps ⟨Q.vert j, 2 * r⟩ + (ds.candSet (Q.vert j) r).card)) +
    ∑ j : Fin Q.numSegs,
      ∑ x ∈ ds.candSet (Q.vert j.castSucc) r,
        ∑ y ∈ ds.candSet (Q.vert j.succ) r, ds.segFeasibleSteps x y
  else 1

theorem mmqDecide_of_nonpos (ds : MapMatchingDS P hconn t eps) (Q : PolygonalCurve Point2)
    {r : ℝ} (hr : r ≤ 0) : ds.mmqDecide Q r = false := by
  classical
  simp only [mmqDecide, decide_eq_false_iff_not, not_and]
  intro hpos; exact absurd hpos (not_lt.mpr hr)

end MapMatchingDS

/-! ### Subsegment monotonicity and geodesic curve extension lemmas -/

/-- Enlarging a segment subinterval `[t₁, t₂] ⊆ [a, b]` cannot increase the walk-to-segment
Fréchet distance provided the endpoints stay within `d` of `seg a` and `seg b`. -/
theorem frechetDist_walk_subsegment_extend {V : Type*} (P : GeometricGraph V) {u v : V}
    (π : P.graph.Walk u v) (p q : Point2) {a t₁ t₂ b : unitInterval}
    (ha : a ≤ t₁) (ht : t₁ ≤ t₂) (hb : t₂ ≤ b) {d : ℝ}
    (hu : dist (P.pos u) (segmentCurve p q a) ≤ d)
    (hv : dist (P.pos v) (segmentCurve p q b) ≤ d)
    (hπ : frechetDist (PolygonalCurve.ofWalk P π).eval
      (segmentCurve (segmentCurve p q t₁) (segmentCurve p q t₂)) ≤ d) :
    frechetDist (PolygonalCurve.ofWalk P π).eval
      (segmentCurve (segmentCurve p q a) (segmentCurve p q b)) ≤ d := by
  obtain ⟨-, -, τ, hτ_mono, hτ_dist⟩ :=
    (frechetDist_walk_segment_le_iff P π (segmentCurve p q t₁) (segmentCurve p q t₂)).mp hπ
  rw [frechetDist_walk_segment_le_iff]
  refine ⟨hu, hv, ?_⟩
  have hseg_lin : ∀ (s₁ s₂ w : unitInterval),
      segmentCurve (segmentCurve p q s₁) (segmentCurve p q s₂) w =
        segmentCurve p q (lineMapUnit s₁ s₂ w) := fun s₁ s₂ w ↦ by
    simp only [segmentCurve_apply, AffineMap.lineMap_apply_module, lineMapUnit_coe]
    ext idx
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  by_cases hab : (a : ℝ) = (b : ℝ)
  · refine ⟨fun _ ↦ 0, fun _ _ _ ↦ le_rfl, fun i ↦ ?_⟩
    have ht1 : (t₁ : ℝ) = (a : ℝ) :=
      le_antisymm (le_trans ht (hab ▸ hb)) ha
    have ht2 : (t₂ : ℝ) = (a : ℝ) :=
      le_antisymm (hab ▸ hb) (le_trans ha ht)
    have hlm : lineMapUnit t₁ t₂ (τ i) = a := by
      apply Subtype.ext; rw [lineMapUnit_coe, ht1, ht2]; ring
    have hi := hτ_dist i
    rw [hseg_lin, hlm] at hi
    simpa [segmentCurve_zero] using hi
  · have hab_pos : 0 < (b : ℝ) - (a : ℝ) :=
      sub_pos.mpr (lt_of_le_of_ne (le_trans ha (le_trans ht hb)) hab)
    let τ' : Fin (π.length + 1) → unitInterval := fun i ↦
      ⟨(((lineMapUnit t₁ t₂ (τ i) : unitInterval) : ℝ) - (a : ℝ)) / ((b : ℝ) - (a : ℝ)),
        ⟨div_nonneg (by
            rw [lineMapUnit_coe]
            have h1 : (a : ℝ) ≤ (t₁ : ℝ) := ha
            have h2 : (t₁ : ℝ) ≤ (t₂ : ℝ) := ht
            nlinarith [(τ i).2.1, (τ i).2.2]) hab_pos.le,
         (div_le_one hab_pos).mpr (by
            rw [lineMapUnit_coe]
            have h1 : (t₁ : ℝ) ≤ (t₂ : ℝ) := ht
            have h2 : (t₂ : ℝ) ≤ (b : ℝ) := hb
            nlinarith [(τ i).2.1, (τ i).2.2])⟩⟩
    refine ⟨τ', ?_, ?_⟩
    · intro i j hij
      change (((lineMapUnit t₁ t₂ (τ i) : unitInterval) : ℝ) - (a : ℝ)) / ((b : ℝ) - (a : ℝ)) ≤
        (((lineMapUnit t₁ t₂ (τ j) : unitInterval) : ℝ) - (a : ℝ)) / ((b : ℝ) - (a : ℝ))
      refine div_le_div_of_nonneg_right (sub_le_sub_right ?_ _) hab_pos.le
      rw [lineMapUnit_coe, lineMapUnit_coe]
      have h1 : (t₁ : ℝ) ≤ (t₂ : ℝ) := ht
      have h2 : (τ i : ℝ) ≤ (τ j : ℝ) := hτ_mono hij
      nlinarith
    · intro i
      have hmatch : lineMapUnit a b (τ' i) = lineMapUnit t₁ t₂ (τ i) := by
        apply Subtype.ext
        rw [lineMapUnit_coe]
        change (1 - (((lineMapUnit t₁ t₂ (τ i) : unitInterval) : ℝ) - (a : ℝ)) /
            ((b : ℝ) - (a : ℝ))) * (a : ℝ) +
          ((((lineMapUnit t₁ t₂ (τ i) : unitInterval) : ℝ) - (a : ℝ)) /
            ((b : ℝ) - (a : ℝ))) * (b : ℝ) = _
        field_simp [hab_pos.ne']; ring
      have hi := hτ_dist i
      rw [hseg_lin] at hi
      rw [hseg_lin, hmatch]
      exact hi

/-- Extending a continuous metric-graph curve `γ : x₁ ↝ x₂` by prefix/suffix continuous curves
staying within `Δ` of `P.embed x₁` and `P.embed x₂` increases Fréchet distance to segment `p q`
by at most `Δ`. -/
theorem frechetDist_metric_extend_segment_le {V : Type*} [Finite V] (P : GeometricGraph V)
    (hconn : P.graph.Connected)
    {z₁ x₁ x₂ z₂ : SimpleGraph.MetricGraph (P.toWeightedGraph hconn)}
    {η₁ γ η₂ : unitInterval → SimpleGraph.MetricGraph (P.toWeightedGraph hconn)}
    (hc1 : Continuous η₁) (hcγ : Continuous γ) (hc2 : Continuous η₂)
    (h10 : η₁ 0 = z₁) (h11 : η₁ 1 = x₁) (hγ0 : γ 0 = x₁) (hγ1 : γ 1 = x₂)
    (h20 : η₂ 0 = x₂) (h21 : η₂ 1 = z₂) (p q : Point2) {d Δ : ℝ}
    (hΔ : 0 ≤ Δ)
    (hfr : frechetDist (P.embed hconn ∘ γ) (segmentCurve p q) ≤ d)
    (hd1 : ∀ t, dist (P.embed hconn (η₁ t)) (P.embed hconn x₁) ≤ Δ)
    (hd2 : ∀ t, dist (P.embed hconn (η₂ t)) (P.embed hconn x₂) ≤ Δ) :
    ∃ γ' : unitInterval → SimpleGraph.MetricGraph (P.toWeightedGraph hconn),
      Continuous γ' ∧ γ' 0 = z₁ ∧ γ' 1 = z₂ ∧
      frechetDist (P.embed hconn ∘ γ') (segmentCurve p q) ≤ d + Δ := by
  have hd_nn : 0 ≤ d := le_trans (frechetDist_nonneg _ _) hfr
  have h1γ : η₁ 1 = γ 0 := h11.trans hγ0.symm
  let γ₁ := concatCurve η₁ γ
  have hc₁ : Continuous γ₁ := continuous_concatCurve hc1 hcγ h1γ
  have hγ₁2 : γ₁ 1 = η₂ 0 := by
    change concatCurve η₁ γ 1 = η₂ 0; rw [concatCurve_one, hγ1, h20]
  let γ' := concatCurve γ₁ η₂
  refine ⟨γ', continuous_concatCurve hc₁ hc2 hγ₁2,
    by simp [γ', γ₁, concatCurve_zero, h10], by simp [γ', concatCurve_one, h21], ?_⟩
  have hx1p : dist (P.embed hconn x₁) p ≤ d := by
    have h := frechetDist_endpoints_le_left ((continuous_embed P hconn).comp hcγ)
      (continuous_segmentCurve p q)
    simp only [Function.comp_apply, hγ0, segmentCurve_zero] at h
    exact le_trans h hfr
  have hx2q : dist (P.embed hconn x₂) q ≤ d := by
    have h := frechetDist_endpoints_le_right ((continuous_embed P hconn).comp hcγ)
      (continuous_segmentCurve p q)
    simp only [Function.comp_apply, hγ1, segmentCurve_one] at h
    exact le_trans h hfr
  have hstep2 := frechetDist_concat_segment_le
    ((continuous_embed P hconn).comp hc₁) ((continuous_embed P hconn).comp hc2)
    (by simp [Function.comp_apply, hγ₁2]) p q (right_mem_segment ℝ p q)
  have hcat_e : P.embed hconn ∘ γ' =
      concatCurve (P.embed hconn ∘ γ₁) (P.embed hconn ∘ η₂) :=
    embed_comp_concatCurve P hconn hγ₁2
  rw [hcat_e]
  refine le_trans hstep2 (max_le ?_ ?_)
  · have hcat1 : P.embed hconn ∘ γ₁ =
        concatCurve (P.embed hconn ∘ η₁) (P.embed hconn ∘ γ) :=
      embed_comp_concatCurve P hconn h1γ
    rw [hcat1]
    have hstep1 := frechetDist_concat_segment_le
      ((continuous_embed P hconn).comp hc1) ((continuous_embed P hconn).comp hcγ)
      (by simp [Function.comp_apply, h1γ]) p q (left_mem_segment ℝ p q)
    refine le_trans hstep1 (max_le ?_ (by linarith))
    refine frechetDist_le_of_reparam (by linarith) isReparam_id isReparam_id fun t ↦ ?_
    simp only [id_eq, Function.comp_apply, segmentCurve_apply, AffineMap.lineMap_same_apply]
    exact le_trans (dist_triangle (P.embed hconn (η₁ t)) (P.embed hconn x₁) p)
      (by linarith [hd1 t])
  · refine frechetDist_le_of_reparam (by linarith) isReparam_id isReparam_id fun t ↦ ?_
    simp only [id_eq, Function.comp_apply, segmentCurve_apply, AffineMap.lineMap_same_apply]
    exact le_trans (dist_triangle (P.embed hconn (η₂ t)) (P.embed hconn x₂) q)
      (by linarith [hd2 t])

/-! ### Soundness, completeness, and step bound for `mmqDecide` -/

theorem mmqDecide_of_nonpos {V : Type*} [Fintype V] [DecidableEq V]
    {P : GeometricGraph V} {hconn : P.graph.Connected} {t eps : ℝ}
    (ds : MapMatchingDS P hconn t eps) (Q : PolygonalCurve Point2) {r : ℝ} (hr : r ≤ 0) :
    ds.mmqDecide Q r = false := by
  classical
  simp [MapMatchingDS.mmqDecide, not_lt.mpr hr]

theorem mmqDecide_sound {V : Type*} [Fintype V] [DecidableEq V]
    {P : GeometricGraph V} {hconn : P.graph.Connected} {t eps : ℝ} (h0 : 0 < eps)
    (ds : MapMatchingDS P hconn t eps)
    (hgrid_lo : ∀ (u v : V) (p q : Point2),
      minWalkFrechet P u v (segmentCurve p q) ≤ ds.gridDS.query u v p q)
    (Q : PolygonalCurve Point2) {r : ℝ} (hdec : ds.mmqDecide Q r = true) :
    0 < r ∧ minMetricGraphFrechet P hconn Q.eval ≤ (1 + epsEff eps / 2) * r := by
  classical
  simp only [MapMatchingDS.mmqDecide, decide_eq_true_eq] at hdec
  rcases hdec with ⟨hr, hne⟩
  refine ⟨hr, ?_⟩
  set δ := epsEff eps
  have hδ : 0 < δ := epsEff_pos h0
  set r2 := (1 + δ / 2) * r
  have hr2_nn : 0 ≤ r2 := by positivity
  by_cases hm0 : Q.numSegs = 0
  · obtain ⟨x, hx⟩ := hne
    have hlayer_eq : ∀ {a b : ℕ} (ha : a ≤ Q.numSegs) (hb : b ≤ Q.numSegs),
        a = b → ds.mmqLayer Q r a ha = ds.mmqLayer Q r b hb := by
      rintro a _ ha hb rfl; rfl
    have hx0 : x ∈ ds.mmqLayer Q r 0 (Nat.zero_le _) := by
      rwa [hlayer_eq le_rfl (Nat.zero_le _) hm0] at hx
    have hdist : dist (P.embed hconn x) (Q.vert ⟨0, Nat.zero_lt_succ _⟩) ≤ r2 := by
      simp only [MapMatchingDS.mmqLayer, Finset.mem_filter] at hx0
      exact hx0.2
    refine le_trans (minMetricGraphFrechet_le P hconn Q.eval (fun _ ↦ x) continuous_const) ?_
    refine frechetDist_le_of_reparam hr2_nn isReparam_id isReparam_id fun u ↦ ?_
    simp only [id_eq, Function.comp_apply, PolygonalCurve.eval_of_numSegs_zero Q hm0]
    exact hdist
  · have hm_pos : 0 < Q.numSegs := Nat.pos_of_ne_zero hm0
    -- Extract a chain `x : Fin (Q.numSegs + 1) → MetricGraph` backward from layer `Q.numSegs`
    have hchain : ∀ k (hk : k ≤ Q.numSegs),
        ∀ y ∈ ds.mmqLayer Q r k hk,
          ∃ xs : Fin (k + 1) → SimpleGraph.MetricGraph (P.toWeightedGraph hconn),
            xs ⟨k, Nat.lt_succ_self k⟩ = y ∧
            (∀ j : Fin k, ds.segFeasible (Q.vert ⟨j.1, by omega⟩)
              (Q.vert ⟨j.1 + 1, by omega⟩) r (xs j.castSucc) (xs j.succ) = true) := by
      intro k
      induction k with
      | zero =>
        intro hk y _
        exact ⟨fun _ ↦ y, rfl, fun j ↦ Fin.elim0 j⟩
      | succ k ih =>
        intro hk y hy
        simp only [MapMatchingDS.mmqLayer, Finset.mem_filter] at hy
        obtain ⟨x_prev, hx_prev, hfeas⟩ := hy.2
        obtain ⟨xs_prev, hxs_last, hxs_feas⟩ := ih (Nat.le_of_succ_le hk) x_prev hx_prev
        let xs : Fin (k + 2) → SimpleGraph.MetricGraph (P.toWeightedGraph hconn) := fun i ↦
          if hlt : i.1 ≤ k then xs_prev ⟨i.1, Nat.lt_succ_of_le hlt⟩ else y
        refine ⟨xs, by simp [xs], fun j ↦ ?_⟩
        by_cases hj : j.1 < k
        · have hj1 : j.1 ≤ k := by omega
          have hj2 : j.1 + 1 ≤ k := by omega
          simp only [xs, Fin.val_castSucc, Fin.val_succ, hj1, hj2, ↓reduceDIte]
          exact hxs_feas ⟨j.1, hj⟩
        · have hjeq : j.1 = k := by omega
          have hj1 : j.1 ≤ k := by omega
          have hj2 : ¬ j.1 + 1 ≤ k := by omega
          simp only [xs, Fin.val_castSucc, Fin.val_succ, hj1, hj2, ↓reduceDIte]
          have hlast_eq : xs_prev ⟨j.1, Nat.lt_succ_of_le hj1⟩ = x_prev := by
            simpa [hjeq] using hxs_last
          rw [hlast_eq]
          simpa [hjeq] using hfeas
    obtain ⟨y_last, hy_last⟩ := hne
    obtain ⟨xs, -, hxs_feas⟩ := hchain Q.numSegs le_rfl y_last hy_last
    -- Build a continuous metric-graph curve on each segment `j`
    have hseg_curve : ∀ j : Fin Q.numSegs,
        ∃ γ : unitInterval → SimpleGraph.MetricGraph (P.toWeightedGraph hconn),
          Continuous γ ∧ γ 0 = xs j.castSucc ∧ γ 1 = xs j.succ ∧
          frechetDist (P.embed hconn ∘ γ)
            (segmentCurve (Q.vert j.castSucc) (Q.vert j.succ)) ≤ r2 := by
      intro j
      have hf : ds.segFeasible (Q.vert j.castSucc) (Q.vert j.succ) r
          (xs j.castSucc) (xs j.succ) = true := hxs_feas j
      simp only [MapMatchingDS.segFeasible, decide_eq_true_eq] at hf
      rcases hf with ⟨hxp, hyq, hsame | ⟨u, hu_mem, v, hv_mem, hwalk⟩⟩
      · obtain ⟨η, hc, h0η, h1η, hemb⟩ := exists_curve_of_sameEdge P hconn hsame
        refine ⟨η, hc, h0η, h1η, ?_⟩
        rw [hemb, frechetDist_segmentCurve]
        exact max_le hxp hyq
      · set r1 := (1 + 3 * δ / 16) * r
        have hr1_le : r1 ≤ r2 := by dsimp only [r1, r2]; nlinarith
        cases hIu : freeSpaceInterval (P.pos u) (Q.vert j.castSucc) (Q.vert j.succ) r1 with
        | none => rw [hIu] at hwalk; exact False.elim hwalk
        | some ab =>
          rcases ab with ⟨lo_u, hi_u⟩
          cases hIv : freeSpaceInterval (P.pos v) (Q.vert j.castSucc) (Q.vert j.succ) r1 with
          | none => rw [hIu, hIv] at hwalk; exact False.elim hwalk
          | some cd =>
            rcases cd with ⟨lo_v, hi_v⟩
            rw [hIu, hIv] at hwalk
            rcases hwalk with ⟨hlo_le, hq_le⟩
            have hmw_le : minWalkFrechet P u v (segmentCurve
                (segmentCurve (Q.vert j.castSucc) (Q.vert j.succ) lo_u)
                (segmentCurve (Q.vert j.castSucc) (Q.vert j.succ) hi_v)) ≤ (r2 : WithTop ℝ) :=
              le_trans (hgrid_lo u v _ _) hq_le
            obtain ⟨π, -, hπ_eq⟩ := exists_optimal_isPath_segment P (hconn u v)
              (segmentCurve (Q.vert j.castSucc) (Q.vert j.succ) lo_u)
              (segmentCurve (Q.vert j.castSucc) (Q.vert j.succ) hi_v)
            rw [hπ_eq, WithTop.coe_le_coe] at hmw_le
            have hu_d : dist (P.pos u) (segmentCurve (Q.vert j.castSucc) (Q.vert j.succ) lo_u) ≤
                r2 := by
              have hle : lo_u ≤ hi_u := by
                by_contra hlt; push Not at hlt
                have hne_s : (freeSpaceSet (P.pos u) (Q.vert j.castSucc)
                    (Q.vert j.succ) r1).Nonempty := by
                  by_contra hemp
                  rw [Set.not_nonempty_iff_eq_empty, ← freeSpaceInterval_eq_none_iff] at hemp
                  rw [hemp] at hIu; simp at hIu
                obtain ⟨t, ht⟩ := hne_s
                have htb := (mem_freeSpaceSet_iff_interval hIu t).mp ht
                exact not_le.mpr hlt (le_trans htb.1 htb.2)
              have hmem : lo_u ∈ freeSpaceSet (P.pos u) (Q.vert j.castSucc) (Q.vert j.succ) r1 :=
                (mem_freeSpaceSet_iff_interval hIu lo_u).mpr ⟨le_rfl, hle⟩
              exact le_trans ((mem_freeSpaceSet_iff _ _ _ _ _).mp hmem) hr1_le
            have hv_d : dist (P.pos v) (segmentCurve (Q.vert j.castSucc) (Q.vert j.succ) hi_v) ≤
                r2 := by
              have hle : lo_v ≤ hi_v := by
                by_contra hlt; push Not at hlt
                have hne_s : (freeSpaceSet (P.pos v) (Q.vert j.castSucc)
                    (Q.vert j.succ) r1).Nonempty := by
                  by_contra hemp
                  rw [Set.not_nonempty_iff_eq_empty, ← freeSpaceInterval_eq_none_iff] at hemp
                  rw [hemp] at hIv; simp at hIv
                obtain ⟨t, ht⟩ := hne_s
                have htb := (mem_freeSpaceSet_iff_interval hIv t).mp ht
                exact not_le.mpr hlt (le_trans htb.1 htb.2)
              have hmem : hi_v ∈ freeSpaceSet (P.pos v) (Q.vert j.castSucc) (Q.vert j.succ) r1 :=
                (mem_freeSpaceSet_iff_interval hIv hi_v).mpr ⟨hle, le_rfl⟩
              exact le_trans ((mem_freeSpaceSet_iff _ _ _ _ _).mp hmem) hr1_le
            exact exists_curve_segment_of_walk P hconn
              (mem_endpointsFinset_iff.mp hu_mem) (mem_endpointsFinset_iff.mp hv_mem)
              (Q.vert j.castSucc) (Q.vert j.succ) hlo_le hxp hyq hu_d hv_d π hmw_le
    choose γs hcont h0s h1s hfrs using hseg_curve
    obtain ⟨γ, hγ_cont, hγ_fr⟩ :=
      polygonalCurve_glue P hconn Q hm_pos xs γs hcont h0s h1s hr2_nn hfrs
    exact le_trans (minMetricGraphFrechet_le P hconn Q.eval γ hγ_cont) hγ_fr

theorem mmqDecide_complete {V : Type*} [Fintype V] [DecidableEq V]
    {P : GeometricGraph V} {hconn : P.graph.Connected} {t eps : ℝ} (h0 : 0 < eps)
    (ds : MapMatchingDS P hconn t eps)
    (hgrid_hi : ∀ (u v : V) (p q : Point2) (d : ℝ),
      minWalkFrechet P u v (segmentCurve p q) = (d : WithTop ℝ) →
      ds.gridDS.query u v p q ≤ (((1 + epsEff eps / 4) * d : ℝ) : WithTop ℝ))
    (hld_cov : ∀ S : Square2D, 0 < S.halfSide →
      ∀ p : SimpleGraph.MetricGraph (P.toWeightedGraph hconn),
        P.embed hconn p ∈ S.toSet →
          ∃ z ∈ ds.ldDS.query S, dist p z ≤ (epsEff eps / 16) * S.halfSide)
    (Q : PolygonalCurve Point2) {r : ℝ} (hr : 0 < r)
    (hopt : minMetricGraphFrechet P hconn Q.eval ≤ r) :
    ds.mmqDecide Q r = true := by
  classical
  simp only [MapMatchingDS.mmqDecide, decide_eq_true_eq]
  refine ⟨hr, ?_⟩
  set δ := epsEff eps
  have hδ0 : 0 < δ := epsEff_pos h0
  have hδ1 : δ ≤ 1 / 2 := epsEff_le_half eps
  set r0 := (1 + δ / 32) * r
  set r1 := (1 + 3 * δ / 16) * r
  set r2 := (1 + δ / 2) * r
  have hr_lt : minMetricGraphFrechet P hconn Q.eval < r0 :=
    lt_of_le_of_lt hopt (by dsimp only [r0]; nlinarith)
  obtain ⟨γ, hγ_cont, hγ_fr⟩ := exists_curve_of_minMetricGraphFrechet_lt P hconn Q.eval hr_lt
  have h2r : 0 < (Square2D.mk (Q.vert ⟨0, Nat.zero_lt_succ _⟩) (2 * r)).halfSide := by
    change 0 < 2 * r; positivity
  by_cases hm0 : Q.numSegs = 0
  · have hd0 : dist (P.embed hconn (γ 0)) (Q.vert ⟨0, Nat.zero_lt_succ _⟩) ≤ r0 := by
      have h := frechetDist_endpoints_le_left ((continuous_embed P hconn).comp hγ_cont)
        (PolygonalCurve.continuous_eval Q)
      rw [Function.comp_apply, PolygonalCurve.eval_zero] at h
      exact le_trans h hγ_fr.le
    have hmemS : P.embed hconn (γ 0) ∈ (Square2D.mk (Q.vert ⟨0,
      Nat.zero_lt_succ _⟩) (2 * r)).toSet := by
      rw [Square2D.mem_toSet_iff]
      have hr0_le : r0 ≤ 2 * r := by dsimp only [r0]; nlinarith
      exact ⟨le_trans (abs_sub_le_dist_point2 _ _ 0) (le_trans hd0 hr0_le),
        le_trans (abs_sub_le_dist_point2 _ _ 1) (le_trans hd0 hr0_le)⟩
    obtain ⟨z, hzT, hdz⟩ := hld_cov ⟨Q.vert ⟨0, Nat.zero_lt_succ _⟩, 2 * r⟩ h2r (γ 0) hmemS
    have hdz_e : dist (P.embed hconn z) (Q.vert ⟨0, Nat.zero_lt_succ _⟩) ≤ r2 := by
      have h1 := P.dist_embed_le hconn (γ 0) z
      rw [dist_comm (P.embed hconn (γ 0)) (P.embed hconn z)] at h1
      have htri := dist_triangle (P.embed hconn z) (P.embed hconn (γ 0))
        (Q.vert ⟨0, Nat.zero_lt_succ _⟩)
      dsimp only [r0, r2] at hd0 ⊢
      change dist (γ 0) z ≤ (δ / 16) * (2 * r) at hdz
      nlinarith
    have hmem0 : z ∈ ds.mmqLayer Q r 0 (Nat.zero_le _) := by
      simp only [MapMatchingDS.mmqLayer, MapMatchingDS.candSet, Finset.mem_filter]
      exact ⟨hzT, hdz_e⟩
    have hlayer_eq : ∀ {a b : ℕ} (ha : a ≤ Q.numSegs) (hb : b ≤ Q.numSegs),
        a = b → ds.mmqLayer Q r a ha = ds.mmqLayer Q r b hb := by
      rintro a _ ha hb rfl; rfl
    rw [hlayer_eq le_rfl (Nat.zero_le _) hm0]
    exact ⟨z, hmem0⟩
  · have hm_pos : 0 < Q.numSegs := Nat.pos_of_ne_zero hm0
    obtain ⟨xs, γs, hxs_d, hγs_spec⟩ :=
      polygonalCurve_split P hconn Q hm_pos γ hγ_cont hγ_fr
    have hcov_all : ∀ j : Fin (Q.numSegs + 1),
        ∃ z ∈ ds.candSet (Q.vert j) r, dist (xs j) z ≤ (δ / 8) * r := by
      intro j
      have hmemS : P.embed hconn (xs j) ∈ (Square2D.mk (Q.vert j) (2 * r)).toSet := by
        rw [Square2D.mem_toSet_iff]
        have hr0_le : r0 ≤ 2 * r := by dsimp only [r0]; nlinarith
        exact ⟨le_trans (abs_sub_le_dist_point2 _ _ 0) (le_trans (hxs_d j) hr0_le),
          le_trans (abs_sub_le_dist_point2 _ _ 1) (le_trans (hxs_d j) hr0_le)⟩
      obtain ⟨z, hz, hdz⟩ :=
        hld_cov ⟨Q.vert j, 2 * r⟩ (by change 0 < 2 * r; positivity) (xs j) hmemS
      refine ⟨z, hz, ?_⟩
      change dist (xs j) z ≤ (δ / 16) * (2 * r) at hdz
      linarith
    choose zs hzs_mem hzs_dist using hcov_all
    have hzs_emb : ∀ j : Fin (Q.numSegs + 1), dist (P.embed hconn (zs j)) (Q.vert j) ≤ r2 := by
      intro j
      have h1 := P.dist_embed_le hconn (xs j) (zs j)
      rw [dist_comm (P.embed hconn (xs j)) (P.embed hconn (zs j))] at h1
      have htri := dist_triangle (P.embed hconn (zs j)) (P.embed hconn (xs j)) (Q.vert j)
      dsimp only [r0, r2] at hxs_d ⊢
      nlinarith [hxs_d j, hzs_dist j]
    have hfeas_all : ∀ j : Fin Q.numSegs,
        ds.segFeasible (Q.vert j.castSucc) (Q.vert j.succ) r (zs j.castSucc) (zs j.succ) =
          true := by
      intro j
      obtain ⟨η₁, hc1, h10, h11, hd1⟩ :=
        exists_geodesic_curve P hconn (xs j.castSucc) (zs j.castSucc)
      let η₁rev : unitInterval → SimpleGraph.MetricGraph (P.toWeightedGraph hconn) :=
        fun s ↦ η₁ (unitInterval.symm s)
      have hc_symm : Continuous (unitInterval.symm : unitInterval → unitInterval) :=
        Continuous.subtype_mk (continuous_const.sub continuous_subtype_val) _
      have hc1r : Continuous η₁rev := hc1.comp hc_symm
      obtain ⟨η₂, hc2, h20, h21, hd2⟩ := exists_geodesic_curve P hconn (xs j.succ) (zs j.succ)
      obtain ⟨hcγ, hγ0, hγ1, hγfr⟩ := hγs_spec j
      obtain ⟨γ', hcγ', hγ'0, hγ'1, hγ'fr⟩ :=
        frechetDist_metric_extend_segment_le P hconn hc1r hcγ hc2
          (show η₁rev 0 = zs j.castSucc by simp only [η₁rev, unitInterval.symm_zero, h11])
          (show η₁rev 1 = xs j.castSucc by simp only [η₁rev, unitInterval.symm_one, h10])
          hγ0 hγ1 h20 h21
          (Q.vert j.castSucc) (Q.vert j.succ) (by positivity) hγfr
          (fun s ↦ le_trans (hd1 (unitInterval.symm s)) (hzs_dist j.castSucc))
          (fun s ↦ le_trans (hd2 s) (hzs_dist j.succ))
      have hlt_r1 : frechetDist (P.embed hconn ∘ γ')
          (segmentCurve (Q.vert j.castSucc) (Q.vert j.succ)) < r1 :=
        lt_of_le_of_lt hγ'fr (by dsimp only [r0, r1]; nlinarith)
      obtain ⟨-, -, hdec⟩ := metricGraph_segment_decompose P hconn γ' hcγ'
        (Q.vert j.castSucc) (Q.vert j.succ) hlt_r1
      rw [hγ'0, hγ'1] at hdec
      simp only [MapMatchingDS.segFeasible, decide_eq_true_eq]
      refine ⟨hzs_emb j.castSucc, hzs_emb j.succ, ?_⟩
      rcases hdec with hsame | ⟨u, v, t₁, t₂, hu_end, hv_end, ht12, hu_d, hv_d, hmw⟩
      · exact Or.inl hsame
      · right
        refine ⟨u, mem_endpointsFinset_iff.mpr hu_end, v, mem_endpointsFinset_iff.mpr hv_end, ?_⟩
        have hu_mem : t₁ ∈ freeSpaceSet (P.pos u) (Q.vert j.castSucc) (Q.vert j.succ) r1 :=
          (mem_freeSpaceSet_iff _ _ _ _ _).mpr hu_d
        have hv_mem : t₂ ∈ freeSpaceSet (P.pos v) (Q.vert j.castSucc) (Q.vert j.succ) r1 :=
          (mem_freeSpaceSet_iff _ _ _ _ _).mpr hv_d
        have hne_u : (freeSpaceSet (P.pos u) (Q.vert j.castSucc) (Q.vert j.succ) r1).Nonempty :=
          ⟨t₁, hu_mem⟩
        have hne_v : (freeSpaceSet (P.pos v) (Q.vert j.castSucc) (Q.vert j.succ) r1).Nonempty :=
          ⟨t₂, hv_mem⟩
        cases hIu : freeSpaceInterval (P.pos u) (Q.vert j.castSucc) (Q.vert j.succ) r1 with
        | none =>
          rw [freeSpaceInterval_eq_none_iff] at hIu
          exact absurd hIu hne_u.ne_empty
        | some ab =>
          rcases ab with ⟨lo_u, hi_u⟩
          cases hIv : freeSpaceInterval (P.pos v) (Q.vert j.castSucc) (Q.vert j.succ) r1 with
          | none =>
            rw [freeSpaceInterval_eq_none_iff] at hIv
            exact absurd hIv hne_v.ne_empty
          | some cd =>
            rcases cd with ⟨lo_v, hi_v⟩
            dsimp only
            have ht1_mem := (mem_freeSpaceSet_iff_interval hIu t₁).mp hu_mem
            have ht2_mem := (mem_freeSpaceSet_iff_interval hIv t₂).mp hv_mem
            have hlo_le : lo_u ≤ hi_v := le_trans ht1_mem.1 (le_trans ht12 ht2_mem.2)
            refine ⟨hlo_le, ?_⟩
            obtain ⟨π, -, hπ_eq⟩ := exists_optimal_isPath_segment P (hconn u v)
              (segmentCurve (Q.vert j.castSucc) (Q.vert j.succ) t₁)
              (segmentCurve (Q.vert j.castSucc) (Q.vert j.succ) t₂)
            rw [hπ_eq, WithTop.coe_le_coe] at hmw
            have hlo_d : dist (P.pos u)
                (segmentCurve (Q.vert j.castSucc) (Q.vert j.succ) lo_u) ≤ r1 :=
              (mem_freeSpaceSet_iff _ _ _ _ _).mp
                ((mem_freeSpaceSet_iff_interval hIu lo_u).mpr
                  ⟨le_rfl, le_trans ht1_mem.1 ht1_mem.2⟩)
            have hhi_d : dist (P.pos v)
                (segmentCurve (Q.vert j.castSucc) (Q.vert j.succ) hi_v) ≤ r1 :=
              (mem_freeSpaceSet_iff _ _ _ _ _).mp
                ((mem_freeSpaceSet_iff_interval hIv hi_v).mpr
                  ⟨le_trans ht2_mem.1 ht2_mem.2, le_rfl⟩)
            have hext := frechetDist_walk_subsegment_extend P π (Q.vert j.castSucc) (Q.vert j.succ)
              ht1_mem.1 ht12 ht2_mem.2 hlo_d hhi_d hmw
            obtain ⟨π', -, hπ'_eq⟩ := exists_optimal_isPath_segment P (hconn u v)
              (segmentCurve (Q.vert j.castSucc) (Q.vert j.succ) lo_u)
              (segmentCurve (Q.vert j.castSucc) (Q.vert j.succ) hi_v)
            set d' := frechetDist (PolygonalCurve.ofWalk P π').eval
              (segmentCurve (segmentCurve (Q.vert j.castSucc) (Q.vert j.succ) lo_u)
                (segmentCurve (Q.vert j.castSucc) (Q.vert j.succ) hi_v))
            have hd'_le : d' ≤ r1 := by
              have h1' : (d' : WithTop ℝ) ≤ (r1 : WithTop ℝ) := by
                rw [← hπ'_eq]
                exact le_trans (minWalkFrechet_le P π _) (WithTop.coe_le_coe.mpr hext)
              exact WithTop.coe_le_coe.mp h1'
            have hq_le := hgrid_hi u v _ _ d' hπ'_eq
            refine le_trans hq_le (WithTop.coe_le_coe.mpr ?_)
            have hfac : (1 + δ / 4) * (1 + 3 * δ / 16) ≤ 1 + δ / 2 := by nlinarith
            calc (1 + δ / 4) * d'
                ≤ (1 + δ / 4) * r1 := mul_le_mul_of_nonneg_left hd'_le (by positivity)
              _ = ((1 + δ / 4) * (1 + 3 * δ / 16)) * r := by dsimp only [r1]; ring
              _ ≤ (1 + δ / 2) * r := mul_le_mul_of_nonneg_right hfac hr.le
    -- Inductively show `zs ⟨k, _⟩ ∈ ds.mmqLayer Q r k _`
    have hreach : ∀ k (hk : k ≤ Q.numSegs),
        zs ⟨k, Nat.lt_succ_of_le hk⟩ ∈ ds.mmqLayer Q r k hk := by
      intro k
      induction k with
      | zero =>
        intro hk
        simp only [MapMatchingDS.mmqLayer, Finset.mem_filter]
        exact ⟨hzs_mem ⟨0, Nat.zero_lt_succ _⟩, hzs_emb ⟨0, Nat.zero_lt_succ _⟩⟩
      | succ k ih =>
        intro hk
        simp only [MapMatchingDS.mmqLayer, Finset.mem_filter]
        exact ⟨hzs_mem ⟨k + 1, Nat.lt_succ_of_le hk⟩,
          zs ⟨k, by omega⟩, ih (Nat.le_of_succ_le hk), hfeas_all ⟨k, by omega⟩⟩
    exact ⟨zs ⟨Q.numSegs, Nat.lt_succ_self _⟩, hreach Q.numSegs le_rfl⟩

theorem mmqDecideSteps_le {V : Type*} [Fintype V] [DecidableEq V]
    {P : GeometricGraph V} {hconn : P.graph.Connected}
    {lam : ℕ} (hlam : 1 ≤ lam) {t eps : ℝ} (ht : 1 ≤ t) (h0 : 0 < eps) (h1 : eps < 1)
    (hn : 2 ≤ Fintype.card V)
    (ds : MapMatchingDS P hconn t eps)
    (hgrid_st : ∀ u v : V,
      (ds.gridDS.querySteps u v : ℝ) ≤
        9 * 10 ^ 7 * (((8 * lam : ℕ) : ℝ) / (epsEff eps / 4)) * Real.sqrt P.complexity)
    (hld_card : ∀ S : Square2D, 0 < S.halfSide →
      ((ds.ldDS.query S).card : ℝ) ≤
        1312 * (t / (epsEff eps / 16)) ^ 2 + 30240000 * (lam : ℝ) / (epsEff eps / 16) ^ 3)
    (hld_st : ∀ S : Square2D, 0 < S.halfSide →
      (ds.ldDS.querySteps S : ℝ) ≤
        40 * ((Nat.log 2 (16 * P.complexity + 9) + 1 : ℕ) : ℝ) +
          650000 * (t / (epsEff eps / 16)) ^ 2 + 30240000 * (lam : ℝ) / (epsEff eps / 16) ^ 3)
    (Q : PolygonalCurve Point2) (r : ℝ) :
    (ds.mmqDecideSteps Q r : ℝ) ≤
      10 ^ 35 * phi lam t eps * ((lam : ℝ) / eps) * (Q.numVerts : ℝ) * Real.sqrt P.complexity := by
  classical
  set δ := epsEff eps
  have hδ0 : 0 < δ := epsEff_pos h0
  have hδ1 : δ ≤ 1 / 2 := epsEff_le_half eps
  have hcomp_ge1 : 1 ≤ P.complexity := by rw [GeometricGraph.complexity_eq]; omega
  have hsqrt_ge1 : 1 ≤ Real.sqrt P.complexity := by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]
    have : (1 : ℝ) ≤ (P.complexity : ℝ) := by exact_mod_cast hcomp_ge1
    linarith
  have hlamR : (1 : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hlam
  have h1e : 1 ≤ 1 / eps := (one_le_div h0).mpr h1.le
  have hlam_e : 1 ≤ (lam : ℝ) / eps := by
    rw [div_eq_mul_one_div]; exact one_le_mul_of_one_le_of_one_le hlamR h1e
  have hphi_ge1 : 1 ≤ phi lam t eps := one_le_phi hlam h0 h1
  have hm_ge1 : (1 : ℝ) ≤ (Q.numVerts : ℝ) := by
    rw [PolygonalCurve.numVerts_eq]; exact_mod_cast Nat.succ_pos Q.numSegs
  have hRHS_ge1 : 1 ≤
    phi lam t eps * ((lam : ℝ) / eps) * (Q.numVerts : ℝ) * Real.sqrt P.complexity :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hphi_ge1 hlam_e) hm_ge1)
      hsqrt_ge1
  by_cases hr : 0 < r
  · simp only [MapMatchingDS.mmqDecideSteps, hr, ↓reduceIte]
    have hinv := one_div_epsEff_le h0 h1
    set B := (lam : ℝ) / eps ^ 3 + t ^ 2 / eps ^ 2
    have hB_ge1 : 1 ≤ B := by
      have h1e3 : 1 ≤ (1 / eps) ^ 3 := one_le_pow₀ h1e
      have hterm : 1 ≤ (lam : ℝ) / eps ^ 3 := by
        rw [show (lam : ℝ) / eps ^ 3 = (lam : ℝ) * (1 / eps) ^ 3 by ring]
        exact one_le_mul_of_one_le_of_one_le hlamR h1e3
      have hnn : 0 ≤ t ^ 2 / eps ^ 2 := by positivity
      dsimp only [B]; linarith
    have hB_sq : B ^ 2 = phi lam t eps := rfl
    have hB_le_phi : B ≤ phi lam t eps := by rw [← hB_sq]; nlinarith
    have hcand_le : ∀ q : Point2, ((ds.candSet q r).card : ℝ) ≤ 10 ^ 12 * B := by
      intro q
      have hc := hld_card ⟨q, 2 * r⟩ (by change 0 < 2 * r; positivity)
      have hte2 : (t / (δ / 16)) ^ 2 ≤ 1024 * (t ^ 2 / eps ^ 2) := by
        have hsq : (1 / δ) ^ 2 ≤ (2 / eps) ^ 2 := pow_le_pow_left₀ (by positivity) hinv 2
        have h1' : (t / (δ / 16)) ^ 2 = 256 * t ^ 2 * (1 / δ) ^ 2 := by ring
        have h2' : 256 * t ^ 2 * (2 / eps) ^ 2 = 1024 * (t ^ 2 / eps ^ 2) := by ring
        rw [h1']; linarith [mul_le_mul_of_nonneg_left hsq (show 0 ≤ 256 * t ^ 2 by positivity)]
      have hle3 : (lam : ℝ) / (δ / 16) ^ 3 ≤ 32768 * ((lam : ℝ) / eps ^ 3) := by
        have hcu : (1 / δ) ^ 3 ≤ (2 / eps) ^ 3 := pow_le_pow_left₀ (by positivity) hinv 3
        have h1' : (lam : ℝ) / (δ / 16) ^ 3 = 4096 * (lam : ℝ) * (1 / δ) ^ 3 := by ring
        have h2' : 4096 * (lam : ℝ) * (2 / eps) ^ 3 = 32768 * ((lam : ℝ) / eps ^ 3) := by ring
        rw [h1']; linarith [mul_le_mul_of_nonneg_left hcu (show 0 ≤ 4096 * (lam : ℝ) by positivity)]
      have hnn1 : 0 ≤ t ^ 2 / eps ^ 2 := by positivity
      have hnn2 : 0 ≤ (lam : ℝ) / eps ^ 3 := by positivity
      change ((ds.ldDS.query ⟨q, 2 * r⟩).card : ℝ) ≤
        1312 * (t / (δ / 16)) ^ 2 + 30240000 * (lam : ℝ) / (δ / 16) ^ 3 at hc
      rw [mul_div_assoc] at hc
      change ((ds.ldDS.query ⟨q, 2 * r⟩).card : ℝ) ≤ 10 ^ 12 * B
      dsimp only [B]; linarith
    have hldSt_le : ∀ q : Point2, (ds.ldDS.querySteps ⟨q, 2 * r⟩ : ℝ) ≤
        10 ^ 12 * B * Real.sqrt P.complexity := by
      intro q
      have hs := hld_st ⟨q, 2 * r⟩ (by change 0 < 2 * r; positivity)
      have hlog := log_le_eight_sqrt P.complexity hcomp_ge1
      have hte2 : (t / (δ / 16)) ^ 2 ≤ 1024 * (t ^ 2 / eps ^ 2) := by
        have hsq : (1 / δ) ^ 2 ≤ (2 / eps) ^ 2 := pow_le_pow_left₀ (by positivity) hinv 2
        have h1' : (t / (δ / 16)) ^ 2 = 256 * t ^ 2 * (1 / δ) ^ 2 := by ring
        have h2' : 256 * t ^ 2 * (2 / eps) ^ 2 = 1024 * (t ^ 2 / eps ^ 2) := by ring
        rw [h1']; linarith [mul_le_mul_of_nonneg_left hsq (show 0 ≤ 256 * t ^ 2 by positivity)]
      have hle3 : (lam : ℝ) / (δ / 16) ^ 3 ≤ 32768 * ((lam : ℝ) / eps ^ 3) := by
        have hcu : (1 / δ) ^ 3 ≤ (2 / eps) ^ 3 := pow_le_pow_left₀ (by positivity) hinv 3
        have h1' : (lam : ℝ) / (δ / 16) ^ 3 = 4096 * (lam : ℝ) * (1 / δ) ^ 3 := by ring
        have h2' : 4096 * (lam : ℝ) * (2 / eps) ^ 3 = 32768 * ((lam : ℝ) / eps ^ 3) := by ring
        rw [h1']; linarith [mul_le_mul_of_nonneg_left hcu (show 0 ≤ 4096 * (lam : ℝ) by positivity)]
      have hnn1 : 0 ≤ t ^ 2 / eps ^ 2 := by positivity
      have hnn2 : 0 ≤ (lam : ℝ) / eps ^ 3 := by positivity
      have hB_mul : B ≤ B * Real.sqrt P.complexity :=
        le_mul_of_one_le_right (by positivity) hsqrt_ge1
      have hlog_mul : Real.sqrt P.complexity ≤ B * Real.sqrt P.complexity :=
        le_mul_of_one_le_left (Real.sqrt_nonneg _) hB_ge1
      change (ds.ldDS.querySteps ⟨q, 2 * r⟩ : ℝ) ≤
        40 * ((Nat.log 2 (16 * P.complexity + 9) + 1 : ℕ) : ℝ) +
          650000 * (t / (δ / 16)) ^ 2 + 30240000 * (lam : ℝ) / (δ / 16) ^ 3 at hs
      rw [mul_div_assoc] at hs
      dsimp only [B] at hB_mul hlog_mul ⊢
      linarith
    have hgrid_each : ∀ u v : V, (ds.gridDS.querySteps u v : ℝ) ≤
        6 * 10 ^ 9 * ((lam : ℝ) / eps) * Real.sqrt P.complexity := by
      intro u v
      have hg := hgrid_st u v
      change (ds.gridDS.querySteps u v : ℝ) ≤
        9 * 10 ^ 7 * (((8 * lam : ℕ) : ℝ) / (δ / 4)) * Real.sqrt P.complexity at hg
      have h1' : (((8 * lam : ℕ) : ℝ) / (δ / 4)) = 32 * (lam : ℝ) * (1 / δ) := by push_cast; ring
      have h2' : 32 * (lam : ℝ) * (1 / δ) ≤ 64 * ((lam : ℝ) / eps) := by
        have := mul_le_mul_of_nonneg_left hinv (show 0 ≤ 32 * (lam : ℝ) by positivity)
        linarith [show 32 * (lam : ℝ) * (2 / eps) = 64 * ((lam : ℝ) / eps) by ring]
      rw [h1'] at hg
      have hmul := mul_le_mul_of_nonneg_right h2' (Real.sqrt_nonneg P.complexity)
      have hnn : 0 ≤ ((lam : ℝ) / eps) * Real.sqrt P.complexity := by positivity
      linarith
    have hseg_each : ∀ x y : SimpleGraph.MetricGraph (P.toWeightedGraph hconn),
        (ds.segFeasibleSteps x y : ℝ) ≤
          2.5 * 10 ^ 10 * ((lam : ℝ) / eps) * Real.sqrt P.complexity := by
      intro x y
      unfold MapMatchingDS.segFeasibleSteps
      push_cast
      have hsum : (∑ u ∈ endpointsFinset x, ∑ v ∈ endpointsFinset y,
            (ds.gridDS.querySteps u v : ℝ)) ≤
          4 * (6 * 10 ^ 9 * ((lam : ℝ) / eps) * Real.sqrt P.complexity) := by
        calc ∑ u ∈ endpointsFinset x, ∑ v ∈ endpointsFinset y, (ds.gridDS.querySteps u v : ℝ)
            ≤ ∑ _u ∈ endpointsFinset x, ∑ _v ∈ endpointsFinset y,
                (6 * 10 ^ 9 * ((lam : ℝ) / eps) * Real.sqrt P.complexity) :=
              Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ hgrid_each u v
          _ = ((endpointsFinset x).card : ℝ) * ((endpointsFinset y).card : ℝ) *
                (6 * 10 ^ 9 * ((lam : ℝ) / eps) * Real.sqrt P.complexity) := by
              simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
          _ ≤ (2 * 2) * (6 * 10 ^ 9 * ((lam : ℝ) / eps) * Real.sqrt P.complexity) := by
              have hx2 : ((endpointsFinset x).card : ℝ) ≤ 2 := by
                exact_mod_cast card_endpointsFinset_le_two x
              have hy2 : ((endpointsFinset y).card : ℝ) ≤ 2 := by
                exact_mod_cast card_endpointsFinset_le_two y
              have hprod : ((endpointsFinset x).card : ℝ) * ((endpointsFinset y).card : ℝ) ≤
                  2 * 2 := mul_le_mul hx2 hy2 (Nat.cast_nonneg _) (by norm_num)
              exact mul_le_mul_of_nonneg_right hprod (by positivity)
          _ = 4 * (6 * 10 ^ 9 * ((lam : ℝ) / eps) * Real.sqrt P.complexity) := by ring
      have h1_le : (1 : ℝ) ≤ ((lam : ℝ) / eps) * Real.sqrt P.complexity :=
        one_le_mul_of_one_le_of_one_le hlam_e hsqrt_ge1
      linarith
    have hsum1 : (∑ j : Fin (Q.numSegs + 1),
          ((ds.ldDS.querySteps ⟨Q.vert j, 2 * r⟩ : ℝ) + ((ds.candSet (Q.vert j) r).card : ℝ))) ≤
        2 * 10 ^ 12 * (Q.numVerts : ℝ) * B * Real.sqrt P.complexity := by
      have hterm : ∀ j : Fin (Q.numSegs + 1),
          (ds.ldDS.querySteps ⟨Q.vert j, 2 * r⟩ : ℝ) + ((ds.candSet (Q.vert j) r).card : ℝ) ≤
            2 * 10 ^ 12 * B * Real.sqrt P.complexity := fun j ↦ by
        have h1' := hldSt_le (Q.vert j)
        have h2' := hcand_le (Q.vert j)
        have hB_mul : B ≤ B * Real.sqrt P.complexity :=
          le_mul_of_one_le_right (by positivity) hsqrt_ge1
        linarith
      calc ∑ j : Fin (Q.numSegs + 1),
              ((ds.ldDS.querySteps ⟨Q.vert j, 2 * r⟩ : ℝ) + ((ds.candSet (Q.vert j) r).card : ℝ))
          ≤ ∑ _j : Fin (Q.numSegs + 1), (2 * 10 ^ 12 * B * Real.sqrt P.complexity) :=
            Finset.sum_le_sum fun j _ ↦ hterm j
        _ = (Q.numVerts : ℝ) * (2 * 10 ^ 12 * B * Real.sqrt P.complexity) := by
            simp [PolygonalCurve.numVerts_eq]
        _ = 2 * 10 ^ 12 * (Q.numVerts : ℝ) * B * Real.sqrt P.complexity := by ring
    have hsum2 : (∑ j : Fin Q.numSegs,
          ∑ x ∈ ds.candSet (Q.vert j.castSucc) r,
            ∑ y ∈ ds.candSet (Q.vert j.succ) r, (ds.segFeasibleSteps x y : ℝ)) ≤
        2.5 * 10 ^ 34 * phi lam t eps * ((lam : ℝ) / eps) * (Q.numVerts : ℝ) *
          Real.sqrt P.complexity := by
      have hj_bound : ∀ j : Fin Q.numSegs,
          (∑ x ∈ ds.candSet (Q.vert j.castSucc) r,
            ∑ y ∈ ds.candSet (Q.vert j.succ) r, (ds.segFeasibleSteps x y : ℝ)) ≤
          2.5 * 10 ^ 34 * phi lam t eps * ((lam : ℝ) / eps) * Real.sqrt P.complexity := by
        intro j
        calc ∑ x ∈ ds.candSet (Q.vert j.castSucc) r,
                ∑ y ∈ ds.candSet (Q.vert j.succ) r, (ds.segFeasibleSteps x y : ℝ)
            ≤ ∑ _x ∈ ds.candSet (Q.vert j.castSucc) r,
                ∑ _y ∈ ds.candSet (Q.vert j.succ) r,
                  (2.5 * 10 ^ 10 * ((lam : ℝ) / eps) * Real.sqrt P.complexity) :=
              Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ hseg_each x y
          _ = ((ds.candSet (Q.vert j.castSucc) r).card : ℝ) *
                ((ds.candSet (Q.vert j.succ) r).card : ℝ) *
                (2.5 * 10 ^ 10 * ((lam : ℝ) / eps) * Real.sqrt P.complexity) := by
              simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
          _ ≤ ((10 ^ 12 * B) * (10 ^ 12 * B)) *
                (2.5 * 10 ^ 10 * ((lam : ℝ) / eps) * Real.sqrt P.complexity) := by
              have hc1 := hcand_le (Q.vert j.castSucc)
              have hc2 := hcand_le (Q.vert j.succ)
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul hc1 hc2 (Nat.cast_nonneg _) (by positivity)) (by positivity)
          _ = 2.5 * 10 ^ 34 * phi lam t eps * ((lam : ℝ) / eps) * Real.sqrt P.complexity := by
              rw [← hB_sq]; ring
      have hseg_le : (Q.numSegs : ℝ) ≤ (Q.numVerts : ℝ) := by
        rw [PolygonalCurve.numVerts_eq]; exact_mod_cast Nat.le_succ Q.numSegs
      calc ∑ j : Fin Q.numSegs,
              ∑ x ∈ ds.candSet (Q.vert j.castSucc) r,
                ∑ y ∈ ds.candSet (Q.vert j.succ) r, (ds.segFeasibleSteps x y : ℝ)
          ≤ ∑ _j : Fin Q.numSegs,
              (2.5 * 10 ^ 34 * phi lam t eps * ((lam : ℝ) / eps) * Real.sqrt P.complexity) :=
            Finset.sum_le_sum fun j _ ↦ hj_bound j
        _ = (Q.numSegs : ℝ) *
              (2.5 * 10 ^ 34 * phi lam t eps * ((lam : ℝ) / eps) * Real.sqrt P.complexity) := by
            simp
        _ ≤ (Q.numVerts : ℝ) *
              (2.5 * 10 ^ 34 * phi lam t eps * ((lam : ℝ) / eps) * Real.sqrt P.complexity) :=
            mul_le_mul_of_nonneg_right hseg_le (by positivity)
        _ = 2.5 * 10 ^ 34 * phi lam t eps * ((lam : ℝ) / eps) * (Q.numVerts : ℝ) *
              Real.sqrt P.complexity := by ring
    have hsum1_scale : 2 * 10 ^ 12 * (Q.numVerts : ℝ) * B * Real.sqrt P.complexity ≤
        2 * 10 ^ 12 * phi lam t eps * ((lam : ℝ) / eps) * (Q.numVerts : ℝ) *
          Real.sqrt P.complexity := by
      have h1' : B ≤ phi lam t eps * ((lam : ℝ) / eps) :=
        le_trans hB_le_phi (le_mul_of_one_le_right (by positivity) hlam_e)
      have h2' := mul_le_mul_of_nonneg_right h1'
        (show 0 ≤ 2 * 10 ^ 12 * (Q.numVerts : ℝ) * Real.sqrt P.complexity by positivity)
      linarith
    push_cast
    have hnn_rhs : 0 ≤ phi lam t eps * ((lam : ℝ) / eps) * (Q.numVerts : ℝ) *
        Real.sqrt P.complexity := by positivity
    linarith
  · simp only [MapMatchingDS.mmqDecideSteps, hr, ↓reduceIte, Nat.cast_one]
    linarith

end Papers.arxiv_2407_19304
