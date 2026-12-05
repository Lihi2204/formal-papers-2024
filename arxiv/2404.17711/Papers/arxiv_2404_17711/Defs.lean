module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared Coleman, Danny Krizanc, Evangelos
   Kranakis, Oscar Morales-Ponce, "Optimal Delivery with a Faulty Drone", arXiv:2404.17711,
   https://arxiv.org/abs/2404.17711. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Optimal Delivery with a Faulty Drone — Core Model and Definitions

Formalization of the geometric model, optimal offline delivery time, online delivery algorithms,
competitive ratio, trajectory combinators, and the direct-to-segment projection shortcut
(Section 1.1 and Lemma 1) from *Optimal Delivery with a Faulty Drone*
(`arXiv:2404.17711`).

## Main definitions

* `Papers.arxiv_2404_17711.Plane`: the Euclidean plane `EuclideanSpace ℝ (Fin 2)`.
* `Papers.arxiv_2404_17711.point`, `starterStart`, `destination`, `segmentST`,
  `openDisk`, `closedDisk`: geometric primitives `P = (x, y)`, `S = (0, 0)`, `T = (1, 0)`,
  `\overline{ST}`, `D(c, r)`, and `\overline{D}(c, r)`.
* `Papers.arxiv_2404_17711.starterPos`, `optTime`, `meetPoint`: starter motion, optimal
  offline delivery time `Opt(x, y, t)`, and simultaneous meeting abscissa
  `d = (x² + y²) / (2x)`.
* `Papers.arxiv_2404_17711.OnlineAlgorithm`: unit-speed (1-Lipschitz) pre-contact search
  trajectories starting at `(x, y)` that meet the starter for every failure time `t ∈ [0, 1]`.
* `Papers.arxiv_2404_17711.meetTime`, `deliveryTime`, `crAt`, `crENN`, `competitiveRatio`:
  first contact time, delivery time, pointwise ratio, `ℝ≥0∞`-valued competitive ratio, and
  real-valued supremum competitive ratio.
* `Papers.arxiv_2404_17711.IsDirectSegmentAlg`: trajectories moving directly from `P` to
  some `M ∈ \overline{ST}` and remaining in `\overline{ST}` thereafter.

## Main results

* `optTime_le_of_offline_delivery`, `exists_offline_delivery_eq_optTime`: `optTime` is the
  exact minimum offline delivery time over all 1-Lipschitz trajectories.
* `exists_directSegment_le`: every online algorithm is dominated in competitive ratio by a
  direct-to-segment online algorithm (core reduction of Lemma 1).
-/

public section

namespace Papers.arxiv_2404_17711

/-! ### Plane geometry primitives -/

/-- The Euclidean plane `ℝ²` equipped with the standard Euclidean metric. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- Construct a point `(x, y)` in the Euclidean plane `Plane`. -/
noncomputable def point (x y : ℝ) : Plane :=
  WithLp.toLp 2 ![x, y]

@[simp]
theorem point_zero (x y : ℝ) : point x y 0 = x := by
  simp [point]

@[simp]
theorem point_one (x y : ℝ) : point x y 1 = y := by
  simp [point]

/-- Two points in the plane coincide iff their coordinates agree. -/
theorem point_eq_point_iff (x₁ y₁ x₂ y₂ : ℝ) :
    point x₁ y₁ = point x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg (fun p : Plane ↦ p 0) h,
           by simpa using congrArg (fun p : Plane ↦ p 1) h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Coordinate characterization of equality with `point x y`. -/
theorem eq_point_iff (p : Plane) (x y : ℝ) :
    p = point x y ↔ p 0 = x ∧ p 1 = y := by
  constructor
  · rintro rfl
    exact ⟨point_zero x y, point_one x y⟩
  · rintro ⟨h0, h1⟩
    ext i
    fin_cases i <;> simp [h0, h1]

/-- Any point equals `point (p 0) (p 1)`. -/
theorem point_coords (p : Plane) : point (p 0) (p 1) = p :=
  ((eq_point_iff p (p 0) (p 1)).mpr ⟨rfl, rfl⟩).symm

/-- Euclidean distance between `point x₁ y₁` and `point x₂ y₂`. -/
theorem dist_point (x₁ y₁ x₂ y₂ : ℝ) :
    dist (point x₁ y₁) (point x₂ y₂) = Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [Real.dist_eq]

/-- Euclidean distance between arbitrary points in terms of their coordinates. -/
theorem dist_eq_sqrt (p q : Plane) :
    dist p q = Real.sqrt ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) := by
  conv_lhs => rw [← point_coords p, ← point_coords q]
  exact dist_point (p 0) (p 1) (q 0) (q 1)

/-- Horizontal separation is bounded by Euclidean distance. -/
theorem abs_sub_zero_le_dist (p q : Plane) : |p 0 - q 0| ≤ dist p q := by
  rw [dist_eq_sqrt, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (p 1 - q 1)])

/-- Vertical separation is bounded by Euclidean distance. -/
theorem abs_sub_one_le_dist (p q : Plane) : |p 1 - q 1| ≤ dist p q := by
  rw [dist_eq_sqrt, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (p 0 - q 0)])

/-- Coordinate-wise formula for affine combinations of plane points. -/
theorem affine_point (s x₁ y₁ x₂ y₂ : ℝ) :
    (1 - s) • point x₁ y₁ + s • point x₂ y₂ =
      point ((1 - s) * x₁ + s * x₂) ((1 - s) * y₁ + s * y₂) := by
  rw [eq_point_iff]
  simp

/-- The starter drone's last known position `S = (0, 0)`. -/
noncomputable def starterStart : Plane := point 0 0

/-- Coordinate representation of `S = (0, 0)`. -/
theorem starterStart_eq_point : starterStart = point 0 0 := by rfl

/-- The delivery destination `T = (1, 0)`. -/
noncomputable def destination : Plane := point 1 0

/-- Coordinate representation of `T = (1, 0)`. -/
theorem destination_eq_point : destination = point 1 0 := by rfl

/-- Distance from `point x y` to the origin `S = (0, 0)`. -/
theorem dist_point_starterStart (x y : ℝ) :
    dist (point x y) starterStart = Real.sqrt (x ^ 2 + y ^ 2) := by
  simp [starterStart, dist_point]

/-- Distance from `point x y` to the destination `T = (1, 0)`. -/
theorem dist_point_destination (x y : ℝ) :
    dist (point x y) destination = Real.sqrt ((x - 1) ^ 2 + y ^ 2) := by
  simp [destination, dist_point]

/-- The line segment `\overline{ST}` joining `S = (0, 0)` and `T = (1, 0)`. -/
noncomputable def segmentST : Set Plane := segment ℝ starterStart destination

/-- Reversed segment `\overline{TS}` coincides with `\overline{ST}`. -/
theorem segment_destination_starterStart :
    segment ℝ destination starterStart = segmentST := by
  exact (segment_symm ℝ starterStart destination).symm

/-- Any point on `segment ℝ starterStart destination` belongs to `segmentST`. -/
theorem mem_segmentST_of_mem_segment {p : Plane}
    (hp : p ∈ segment ℝ starterStart destination) : p ∈ segmentST := by exact hp

/-- Coordinate characterization of membership in `\overline{ST}`. -/
theorem mem_segmentST_iff (p : Plane) :
    p ∈ segmentST ↔ p 0 ∈ Set.Icc (0 : ℝ) 1 ∧ p 1 = 0 := by
  rw [segmentST, segment_eq_image]
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    simp only [starterStart, destination, affine_point, mul_zero, zero_add, mul_one,
      point_zero, point_one]
    exact ⟨hθ, trivial⟩
  · rintro ⟨h0, h1⟩
    refine ⟨p 0, h0, ?_⟩
    dsimp only
    rw [starterStart, destination, affine_point]
    simp only [mul_zero, zero_add, mul_one]
    exact ((eq_point_iff p (p 0) 0).mpr ⟨rfl, h1⟩).symm

/-- Membership of `point u v` in `\overline{ST}`. -/
theorem point_mem_segmentST_iff (u v : ℝ) :
    point u v ∈ segmentST ↔ u ∈ Set.Icc (0 : ℝ) 1 ∧ v = 0 := by
  rw [mem_segmentST_iff, point_zero, point_one]

/-- The line segment `\overline{ST}` is closed in the Euclidean plane. -/
theorem isClosed_segmentST : IsClosed segmentST := by
  have h1 : IsClosed {p : Plane | p 0 ∈ Set.Icc (0 : ℝ) 1} :=
    isClosed_Icc.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous
  have h2 : IsClosed {p : Plane | p 1 = 0} :=
    isClosed_singleton.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous
  convert h1.inter h2 using 1
  ext p
  exact mem_segmentST_iff p

/-- The open disk `D(c, r)` of radius `r` centered at `(c, 0)`. -/
noncomputable def openDisk (c r : ℝ) : Set Plane := Metric.ball (point c 0) r

/-- The closed disk `\overline{D}(c, r)` of radius `r` centered at `(c, 0)`. -/
noncomputable def closedDisk (c r : ℝ) : Set Plane := Metric.closedBall (point c 0) r

/-- Coordinate characterization of membership in `D(c, r)`. -/
theorem mem_openDisk_iff (x y c r : ℝ) :
    point x y ∈ openDisk c r ↔ Real.sqrt ((x - c) ^ 2 + y ^ 2) < r := by
  simp [openDisk, Metric.mem_ball, dist_point]

/-- Coordinate characterization of membership in `\overline{D}(c, r)`. -/
theorem mem_closedDisk_iff (x y c r : ℝ) :
    point x y ∈ closedDisk c r ↔ Real.sqrt ((x - c) ^ 2 + y ^ 2) ≤ r := by
  simp [closedDisk, Metric.mem_closedBall, dist_point]

/-- Squared-distance characterization of membership in `\overline{D}(c, r)` for `0 ≤ r`. -/
theorem mem_closedDisk_sq_iff {x y c r : ℝ} (hr : 0 ≤ r) :
    point x y ∈ closedDisk c r ↔ (x - c) ^ 2 + y ^ 2 ≤ r ^ 2 := by
  rw [mem_closedDisk_iff]
  exact Real.sqrt_le_iff.trans (and_iff_right hr)

/-- Squared-distance characterization of membership in `D(c, r)` for `0 ≤ r`. -/
theorem mem_openDisk_sq_iff {x y c r : ℝ} (hr : 0 ≤ r) :
    point x y ∈ openDisk c r ↔ (x - c) ^ 2 + y ^ 2 < r ^ 2 := by
  rw [mem_openDisk_iff]
  constructor
  · intro h
    have hpos : 0 ≤ (x - c) ^ 2 + y ^ 2 := by positivity
    calc (x - c) ^ 2 + y ^ 2 = Real.sqrt ((x - c) ^ 2 + y ^ 2) ^ 2 := (Real.sq_sqrt hpos).symm
      _ < r ^ 2 := by nlinarith [Real.sqrt_nonneg ((x - c) ^ 2 + y ^ 2)]
  · intro h
    have hrpos : 0 < r := by
      rcases eq_or_lt_of_le hr with rfl | hlt
      · nlinarith [sq_nonneg (x - c), sq_nonneg y]
      · exact hlt
    exact (Real.sqrt_lt' hrpos).mpr h

/-- Every point of `\overline{D}(1, 1)` other than the origin has strictly positive abscissa. -/
theorem pos_fst_of_mem_closedDisk_ne_zero {x y : ℝ}
    (hD : point x y ∈ closedDisk 1 1) (hne : point x y ≠ starterStart) : 0 < x := by
  have hsq : (x - 1) ^ 2 + y ^ 2 ≤ 1 := by
    simpa using (mem_closedDisk_sq_iff (by norm_num : (0 : ℝ) ≤ 1)).mp hD
  by_contra hle
  push Not at hle
  have hx0 : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
  have hy0 : y = 0 := by nlinarith [sq_nonneg y]
  exact hne ((point_eq_point_iff x y 0 0).mpr ⟨hx0, hy0⟩)

/-- Every point of `\overline{D}(1, 1)` has nonnegative abscissa. -/
theorem nonneg_fst_of_mem_closedDisk {x y : ℝ} (hD : point x y ∈ closedDisk 1 1) : 0 ≤ x := by
  have hsq : (x - 1) ^ 2 + y ^ 2 ≤ 1 := by
    simpa using (mem_closedDisk_sq_iff (by norm_num : (0 : ℝ) ≤ 1)).mp hD
  nlinarith [sq_nonneg x, sq_nonneg y]

/-! ### Starter motion and optimal offline delivery time -/

/-- Position of the starter drone at time `τ ≥ 0` given failure time `t ∈ [0, 1]`. -/
noncomputable def starterPos (t τ : ℝ) : Plane :=
  point (min τ t) 0

/-- Coordinate representation of `starterPos t τ`. -/
theorem starterPos_eq_point (t τ : ℝ) : starterPos t τ = point (min τ t) 0 := by rfl

/-- The starter always remains on the segment `\overline{ST}` for `t ∈ [0, 1]` and `τ ≥ 0`. -/
theorem starterPos_mem_segmentST {t τ : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (hτ : 0 ≤ τ) :
    starterPos t τ ∈ segmentST := by
  rw [starterPos, point_mem_segmentST_iff]
  exact ⟨⟨le_min hτ ht.1, (min_le_right τ t).trans ht.2⟩, rfl⟩

/-- Continuity of the starter trajectory `τ ↦ starterPos t τ`. -/
@[fun_prop]
theorem continuous_starterPos (t : ℝ) : Continuous (starterPos t) := by
  have hcont : Continuous (fun u : ℝ ↦ point u 0) := by
    rw [continuous_iff_continuousAt]
    intro u
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun v hv ↦ ?_⟩
    rw [dist_point]
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      Real.sqrt_sq_eq_abs]
    exact hv
  exact hcont.comp (continuous_id.min continuous_const)

/-- Optimal offline delivery time `Opt(x, y, t) = max(1, √((x - t)² + y²) + 1 - t)`
when the finisher starts at `(x, y)` and knows the failure time `t ∈ [0, 1]` in advance. -/
noncomputable def optTime (x y t : ℝ) : ℝ :=
  max 1 (Real.sqrt ((x - t) ^ 2 + y ^ 2) + 1 - t)

/-- Explicit max formula for `optTime`. -/
theorem optTime_eq_max (x y t : ℝ) :
    optTime x y t = max 1 (Real.sqrt ((x - t) ^ 2 + y ^ 2) + 1 - t) := by rfl

/-- `optTime` is always at least `1`. -/
theorem one_le_optTime (x y t : ℝ) : 1 ≤ optTime x y t :=
  le_max_left _ _

/-- `optTime` is strictly positive. -/
theorem optTime_pos (x y t : ℝ) : 0 < optTime x y t :=
  lt_of_lt_of_le zero_lt_one (one_le_optTime x y t)

/-- `optTime` bounds `√((x - t)² + y²) + 1 - t` from above. -/
theorem dist_add_le_optTime (x y t : ℝ) :
    Real.sqrt ((x - t) ^ 2 + y ^ 2) + 1 - t ≤ optTime x y t :=
  le_max_right _ _

/-- `optTime x y t` is non-increasing in `t`. -/
theorem optTime_antitone (x y : ℝ) : Antitone (optTime x y) := by
  intro t₁ t₂ ht
  apply max_le_max_left
  have htri : dist (point x y) (point t₂ 0) ≤
      dist (point x y) (point t₁ 0) + dist (point t₁ 0) (point t₂ 0) :=
    dist_triangle _ _ _
  rw [dist_point, dist_point, dist_point] at htri
  have h12 : Real.sqrt ((t₁ - t₂) ^ 2 + (0 - 0) ^ 2) = t₂ - t₁ := by
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    rw [Real.sqrt_sq_eq_abs, abs_of_nonpos (by linarith)]
    ring
  rw [h12] at htri
  simp only [sub_zero] at htri
  linarith

/-- Outside `D(1, 1)`, the `max` in `optTime` simplifies for every `t ∈ [0, 1]`. -/
theorem optTime_eq_of_not_mem_openDisk {x y t : ℝ}
    (hD : point x y ∉ openDisk 1 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    optTime x y t = Real.sqrt ((x - t) ^ 2 + y ^ 2) + 1 - t := by
  rw [optTime, max_eq_right_iff]
  rw [mem_openDisk_iff, not_lt] at hD
  have htri : dist (point x y) (point 1 0) ≤
      dist (point x y) (point t 0) + dist (point t 0) (point 1 0) :=
    dist_triangle _ _ _
  rw [dist_point, dist_point, dist_point] at htri
  have ht1 : Real.sqrt ((t - 1) ^ 2 + (0 - 0) ^ 2) = 1 - t := by
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    rw [Real.sqrt_sq_eq_abs, abs_of_nonpos (by linarith [ht.2])]
    ring
  rw [ht1] at htri
  simp only [sub_zero] at htri
  linarith

/-- The simultaneous meeting abscissa `d = (x² + y²) / (2x)` for `𝒜_d`. -/
noncomputable def meetPoint (x y : ℝ) : ℝ :=
  (x ^ 2 + y ^ 2) / (2 * x)

/-- Rational formula for `meetPoint x y`. -/
theorem meetPoint_eq_div (x y : ℝ) : meetPoint x y = (x ^ 2 + y ^ 2) / (2 * x) := by rfl

/-- Along the horizontal axis `y = 0`, `meetPoint x 0 = x / 2` for `x > 0`. -/
theorem meetPoint_zero_snd {x : ℝ} (hx : 0 < x) : meetPoint x 0 = x / 2 := by
  rw [meetPoint]
  field_simp
  ring

/-- For `x > 0`, `(d, 0)` is equidistant from `(x, y)` and `(0, 0)`, with distance `d`. -/
theorem dist_point_meetPoint {x y : ℝ} (hx : 0 < x) :
    dist (point x y) (point (meetPoint x y) 0) = meetPoint x y := by
  rw [dist_point, meetPoint]
  have hd : 0 ≤ (x ^ 2 + y ^ 2) / (2 * x) := by positivity
  have hsq : (x - (x ^ 2 + y ^ 2) / (2 * x)) ^ 2 + (y - 0) ^ 2 =
      ((x ^ 2 + y ^ 2) / (2 * x)) ^ 2 := by
    field_simp
    ring
  rw [hsq, Real.sqrt_sq hd]

/-- Positivity of `meetPoint x y` when `0 < x`. -/
theorem meetPoint_pos {x y : ℝ} (hx : 0 < x) : 0 < meetPoint x y := by
  rw [meetPoint]
  positivity

/-- For `0 < x`, `d ≤ 1` iff `(x, y) ∈ \overline{D}(1, 1)`. -/
theorem meetPoint_le_one_iff {x y : ℝ} (hx : 0 < x) :
    meetPoint x y ≤ 1 ↔ point x y ∈ closedDisk 1 1 := by
  rw [meetPoint, mem_closedDisk_sq_iff (by norm_num : (0 : ℝ) ≤ 1)]
  rw [div_le_one (by positivity)]
  constructor <;> intro h <;> nlinarith

/-- Whenever `x > 0` and `t ≤ d`, the `max` in `optTime` simplifies. -/
theorem optTime_eq_of_le_meetPoint {x y t : ℝ} (hx : 0 < x) (ht : t ≤ meetPoint x y) :
    optTime x y t = Real.sqrt ((x - t) ^ 2 + y ^ 2) + 1 - t := by
  rw [optTime, max_eq_right_iff]
  rw [meetPoint, le_div_iff₀ (by positivity)] at ht
  have hsq : t ^ 2 ≤ (x - t) ^ 2 + y ^ 2 := by nlinarith
  have hle : t ≤ Real.sqrt ((x - t) ^ 2 + y ^ 2) := by
    calc t ≤ |t| := le_abs_self t
      _ = Real.sqrt (t ^ 2) := (Real.sqrt_sq_eq_abs t).symm
      _ ≤ Real.sqrt ((x - t) ^ 2 + y ^ 2) := Real.sqrt_le_sqrt hsq
  linarith

/-- For `t < d` (with `x > 0`), the finisher cannot reach `(t, 0)` by time `t`. -/
theorem lt_dist_of_lt_meetPoint {x y t : ℝ} (hx : 0 < x) (ht : t < meetPoint x y) :
    t < Real.sqrt ((x - t) ^ 2 + y ^ 2) := by
  rw [meetPoint, lt_div_iff₀ (by positivity)] at ht
  have hsq : t ^ 2 < (x - t) ^ 2 + y ^ 2 := by nlinarith
  by_cases ht0 : 0 ≤ t
  · calc t = Real.sqrt (t ^ 2) := (Real.sqrt_sq ht0).symm
      _ < Real.sqrt ((x - t) ^ 2 + y ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg t) hsq
  · linarith [Real.sqrt_nonneg ((x - t) ^ 2 + y ^ 2)]

/-- Lower bound: every unit-speed offline trajectory delivering the package takes at least
`optTime x y t`. -/
theorem optTime_le_of_offline_delivery {x y t τm τd : ℝ} {σ : ℝ → Plane}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hlip : LipschitzWith 1 σ) (h0 : σ 0 = point x y)
    (hτm : 0 ≤ τm) (hmeet : σ τm = starterPos t τm)
    (hτd : τm ≤ τd) (hdeliv : σ τd = destination) :
    optTime x y t ≤ τd := by
  have h1 : dist (σ τm) (σ τd) ≤ τd - τm := by
    have h := hlip.dist_le_mul τm τd
    simpa [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hτd)] using h
  rw [hmeet, hdeliv, starterPos, destination, dist_point] at h1
  have hmin_le : min τm t ≤ 1 := (min_le_right τm t).trans ht.2
  have hdist1 : Real.sqrt ((min τm t - 1) ^ 2 + (0 - 0) ^ 2) = 1 - min τm t := by
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    rw [Real.sqrt_sq_eq_abs, abs_of_nonpos (by linarith)]
    ring
  rw [hdist1] at h1
  have hge1 : 1 ≤ τd := by linarith [min_le_left τm t]
  have h2 : dist (σ 0) (σ τm) ≤ τm := by
    have h := hlip.dist_le_mul 0 τm
    simpa [Real.dist_eq, abs_of_nonpos (neg_nonpos.mpr hτm)] using h
  rw [h0, hmeet, starterPos] at h2
  apply max_le hge1
  by_cases hcmp : t ≤ τm
  · have hm : min τm t = t := min_eq_right hcmp
    rw [hm, dist_point] at h2
    simp only [sub_zero] at h2
    linarith [min_le_right τm t]
  · push Not at hcmp
    have hm : min τm t = τm := min_eq_left hcmp.le
    rw [hm] at h2
    have htri : dist (point x y) (point t 0) ≤
        dist (point x y) (point τm 0) + dist (point τm 0) (point t 0) :=
      dist_triangle _ _ _
    rw [dist_point, dist_point, dist_point] at htri
    have hτt : Real.sqrt ((τm - t) ^ 2 + (0 - 0) ^ 2) = t - τm := by
      simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      rw [Real.sqrt_sq_eq_abs, abs_of_nonpos (by linarith)]
      ring
    rw [hτt] at htri
    simp only [sub_zero] at htri
    rw [dist_point] at h2
    simp only [sub_zero] at h2
    linarith

/-! ### Straight-line trajectory combinators -/

/-- Move at unit speed along the straight line segment from `A` to `B`, staying at `A`
for `τ ≤ 0` and at `B` for `τ ≥ dist A B`. -/
noncomputable def moveSeg (A B : Plane) (τ : ℝ) : Plane :=
  if dist A B = 0 then B
  else
    let s := min (max τ 0) (dist A B) / dist A B
    (1 - s) • A + s • B

/-- `moveSeg A B τ = A` for all `τ ≤ 0`. -/
theorem moveSeg_eq_left {A B : Plane} {τ : ℝ} (hτ : τ ≤ 0) : moveSeg A B τ = A := by
  unfold moveSeg
  split_ifs with h
  · exact (dist_eq_zero.mp h).symm
  · have hmax : max τ 0 = 0 := max_eq_right hτ
    simp [hmax]

/-- `moveSeg A B 0 = A`. -/
theorem moveSeg_zero (A B : Plane) : moveSeg A B 0 = A :=
  moveSeg_eq_left le_rfl

/-- `moveSeg A B τ = B` for all `τ ≥ dist A B`. -/
theorem moveSeg_eq_right {A B : Plane} {τ : ℝ} (hτ : dist A B ≤ τ) : moveSeg A B τ = B := by
  unfold moveSeg
  split_ifs with h
  · rfl
  · have hmax : max τ 0 = τ := max_eq_left (dist_nonneg.trans hτ)
    have hmin : min τ (dist A B) = dist A B := min_eq_right hτ
    simp [hmax, hmin, div_self h]

/-- `moveSeg A B (dist A B) = B`. -/
theorem moveSeg_dist (A B : Plane) : moveSeg A B (dist A B) = B :=
  moveSeg_eq_right le_rfl

/-- Every point of `moveSeg A B` lies on the segment `segment ℝ A B`. -/
theorem moveSeg_mem_segment (A B : Plane) (τ : ℝ) : moveSeg A B τ ∈ segment ℝ A B := by
  unfold moveSeg
  split_ifs with h
  · exact right_mem_segment ℝ A B
  · have hd : 0 < dist A B := lt_of_le_of_ne dist_nonneg (Ne.symm h)
    rw [segment_eq_image]
    refine ⟨min (max τ 0) (dist A B) / dist A B, ⟨?_, ?_⟩, rfl⟩
    · exact div_nonneg (le_min (le_max_right τ 0) dist_nonneg) dist_nonneg
    · exact (div_le_one hd).mpr (min_le_right _ _)

private theorem clamp_lipschitz (a b u v : ℝ) :
    |min (max u a) b - min (max v a) b| ≤ |u - v| := by
  have hstep : ∀ x y : ℝ, min (max y a) b - |x - y| ≤ min (max x a) b := by
    intro x y
    have hxy : y - |x - y| ≤ x := by linarith [neg_abs_le (x - y)]
    have hmax : max y a - |x - y| ≤ max x a := by
      rcases le_total y a with hy | hy
      · rw [max_eq_right hy]; linarith [le_max_right x a, abs_nonneg (x - y)]
      · rw [max_eq_left hy]; linarith [le_max_left x a]
    rcases le_total (max y a) b with hm | hm
    · rw [min_eq_left hm]
      rcases le_total (max x a) b with hm' | hm'
      · rw [min_eq_left hm']; exact hmax
      · rw [min_eq_right hm']; linarith [abs_nonneg (x - y)]
    · rw [min_eq_right hm]
      rcases le_total (max x a) b with hm' | hm'
      · rw [min_eq_left hm']; linarith
      · rw [min_eq_right hm']; linarith [abs_nonneg (x - y)]
  rw [abs_le]
  have h1 := hstep u v
  have h2 := hstep v u
  rw [abs_sub_comm] at h2
  exact ⟨by linarith, by linarith⟩

/-- `moveSeg A B` is 1-Lipschitz on all of `ℝ`. -/
theorem lipschitzWith_moveSeg (A B : Plane) : LipschitzWith 1 (moveSeg A B) := by
  refine LipschitzWith.of_dist_le_mul fun τ₁ τ₂ ↦ ?_
  simp only [NNReal.coe_one, one_mul]
  unfold moveSeg
  split_ifs with h
  · simp
  · have hd : 0 < dist A B := lt_of_le_of_ne dist_nonneg (Ne.symm h)
    set c₁ := min (max τ₁ 0) (dist A B)
    set c₂ := min (max τ₂ 0) (dist A B)
    have hdiff : ((1 - c₁ / dist A B) • A + (c₁ / dist A B) • B) -
        ((1 - c₂ / dist A B) • A + (c₂ / dist A B) • B) =
        ((c₁ - c₂) / dist A B) • (B - A) := by
      have : (1 - c₁ / dist A B) - (1 - c₂ / dist A B) = -((c₁ - c₂) / dist A B) := by ring
      have : c₁ / dist A B - c₂ / dist A B = (c₁ - c₂) / dist A B := by ring
      module
    have hnorm : ‖B - A‖ = dist A B := by rw [← dist_eq_norm, dist_comm]
    rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hd,
      hnorm, div_mul_cancel₀ _ h, Real.dist_eq]
    exact clamp_lipschitz 0 (dist A B) τ₁ τ₂

/-- Evaluation of `moveSeg` between two points on the horizontal axis. -/
theorem moveSeg_axis {a b τ : ℝ} (h0 : 0 ≤ τ) (hτ : τ ≤ |b - a|) :
    moveSeg (point a 0) (point b 0) τ =
      if a ≤ b then point (a + τ) 0 else point (a - τ) 0 := by
  have hdist : dist (point a 0) (point b 0) = |b - a| := by
    rw [dist_point]
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      Real.sqrt_sq_eq_abs, abs_sub_comm]
  unfold moveSeg
  rw [hdist]
  split_ifs with h0' hab hab
  · have heq : a = b := by linarith [abs_eq_zero.mp h0']
    have hτ0 : τ = 0 := by linarith [abs_eq_zero.mp h0']
    subst heq; subst hτ0; simp
  · exact absurd (le_of_eq (by linarith [abs_eq_zero.mp h0'])) hab
  · have hpos : 0 < b - a := lt_of_le_of_ne (sub_nonneg.mpr hab) (fun h ↦ h0' (by simp [h]))
    have hne : b - a ≠ 0 := hpos.ne'
    have habs : |b - a| = b - a := abs_of_pos hpos
    rw [habs, max_eq_left h0, min_eq_left (habs ▸ hτ), affine_point]
    congr 1
    · field_simp; ring
    · ring
  · have hneg : b - a < 0 := sub_neg.mpr (lt_of_not_ge hab)
    have hne : a - b ≠ 0 := by linarith
    have habs : |b - a| = a - b := by rw [abs_of_neg hneg]; ring
    rw [habs, max_eq_left h0, min_eq_left (habs ▸ hτ), affine_point]
    congr 1
    · field_simp; ring
    · ring

/-- Second coordinate of `moveSeg (point x y) (point m 0) τ` is nonzero before arrival
whenever `y ≠ 0`. -/
theorem moveSeg_snd_ne_zero {x y m τ : ℝ} (hy : y ≠ 0)
    (hτ : τ < dist (point x y) (point m 0)) :
    (moveSeg (point x y) (point m 0) τ) 1 ≠ 0 := by
  have hd : 0 < dist (point x y) (point m 0) := by
    rw [dist_point]
    exact Real.sqrt_pos.mpr (by positivity)
  unfold moveSeg
  simp only [hd.ne', ↓reduceIte]
  rw [affine_point, point_one]
  have hs : min (max τ 0) (dist (point x y) (point m 0)) / dist (point x y) (point m 0) < 1 := by
    rw [div_lt_one hd]
    exact min_lt_iff.mpr (Or.inl (max_lt hτ hd))
  simp only [mul_zero, add_zero]
  exact mul_ne_zero (sub_ne_zero.mpr (ne_of_gt hs)) hy

/-- First coordinate of `moveSeg (point x y) (point m 0) τ` stays strictly below `m` before
arrival whenever `x < m`. -/
theorem moveSeg_fst_lt {x y m τ : ℝ} (hxm : x < m)
    (hτ : τ < dist (point x y) (point m 0)) :
    (moveSeg (point x y) (point m 0) τ) 0 < m := by
  have hd : 0 < dist (point x y) (point m 0) := by
    rw [dist_point]
    exact Real.sqrt_pos.mpr (by nlinarith [sq_nonneg y])
  unfold moveSeg
  simp only [hd.ne', ↓reduceIte]
  rw [affine_point, point_zero]
  have hs : min (max τ 0) (dist (point x y) (point m 0)) / dist (point x y) (point m 0) < 1 := by
    rw [div_lt_one hd]
    exact min_lt_iff.mpr (Or.inl (max_lt hτ hd))
  nlinarith

/-- First coordinate of `moveSeg (point x y) (point m 0) τ` stays strictly above `m` before
arrival whenever `m < x`. -/
theorem moveSeg_fst_gt {x y m τ : ℝ} (hmx : m < x)
    (hτ : τ < dist (point x y) (point m 0)) :
    m < (moveSeg (point x y) (point m 0) τ) 0 := by
  have hd : 0 < dist (point x y) (point m 0) := by
    rw [dist_point]
    exact Real.sqrt_pos.mpr (by nlinarith [sq_nonneg y])
  unfold moveSeg
  simp only [hd.ne', ↓reduceIte]
  rw [affine_point, point_zero]
  have hs : min (max τ 0) (dist (point x y) (point m 0)) / dist (point x y) (point m 0) < 1 := by
    rw [div_lt_one hd]
    exact min_lt_iff.mpr (Or.inl (max_lt hτ hd))
  nlinarith

/-- Concatenate two trajectories at switching time `T₁`. -/
noncomputable def concatTraj (T₁ : ℝ) (γ₁ γ₂ : ℝ → Plane) (τ : ℝ) : Plane :=
  if τ ≤ T₁ then γ₁ τ else γ₂ (τ - T₁)

/-- Evaluation of `concatTraj` on `τ ≤ T₁`. -/
theorem concatTraj_of_le {T₁ τ : ℝ} {γ₁ γ₂ : ℝ → Plane} (h : τ ≤ T₁) :
    concatTraj T₁ γ₁ γ₂ τ = γ₁ τ := by
  unfold concatTraj
  simp only [h, ↓reduceIte]

/-- Evaluation of `concatTraj` on `T₁ ≤ τ` when the pieces agree at `T₁`. -/
theorem concatTraj_of_ge {T₁ τ : ℝ} {γ₁ γ₂ : ℝ → Plane}
    (hmatch : γ₁ T₁ = γ₂ 0) (h : T₁ ≤ τ) :
    concatTraj T₁ γ₁ γ₂ τ = γ₂ (τ - T₁) := by
  unfold concatTraj
  split_ifs with hle
  · have heq : τ = T₁ := le_antisymm hle h
    subst heq
    simpa using hmatch
  · rfl

/-- Concatenating two 1-Lipschitz trajectories that match at `T₁` yields a 1-Lipschitz
trajectory. -/
theorem lipschitzWith_concatTraj {T₁ : ℝ} {γ₁ γ₂ : ℝ → Plane}
    (h₁ : LipschitzWith 1 γ₁) (h₂ : LipschitzWith 1 γ₂) (hmatch : γ₁ T₁ = γ₂ 0) :
    LipschitzWith 1 (concatTraj T₁ γ₁ γ₂) := by
  refine LipschitzWith.of_dist_le_mul fun τ₁ τ₂ ↦ ?_
  simp only [NNReal.coe_one, one_mul]
  wlog hle : τ₁ ≤ τ₂ generalizing τ₁ τ₂
  · rw [dist_comm, dist_comm τ₁ τ₂]
    exact this τ₂ τ₁ (le_of_not_ge hle)
  by_cases h1 : τ₂ ≤ T₁
  · rw [concatTraj_of_le (hle.trans h1), concatTraj_of_le h1]
    simpa using h₁.dist_le_mul τ₁ τ₂
  · push Not at h1
    by_cases h2 : T₁ ≤ τ₁
    · rw [concatTraj_of_ge hmatch h2, concatTraj_of_ge hmatch h1.le]
      have h := h₂.dist_le_mul (τ₁ - T₁) (τ₂ - T₁)
      simpa [Real.dist_eq] using h
    · push Not at h2
      rw [concatTraj_of_le h2.le, concatTraj_of_ge hmatch h1.le]
      calc dist (γ₁ τ₁) (γ₂ (τ₂ - T₁))
          ≤ dist (γ₁ τ₁) (γ₁ T₁) + dist (γ₁ T₁) (γ₂ (τ₂ - T₁)) := dist_triangle _ _ _
        _ = dist (γ₁ τ₁) (γ₁ T₁) + dist (γ₂ 0) (γ₂ (τ₂ - T₁)) := by rw [hmatch]
        _ ≤ (T₁ - τ₁) + (τ₂ - T₁) := by
            have ha := h₁.dist_le_mul τ₁ T₁
            have hb := h₂.dist_le_mul 0 (τ₂ - T₁)
            simp only [NNReal.coe_one, one_mul, Real.dist_eq] at ha hb
            rw [abs_of_nonpos (by linarith)] at ha
            rw [abs_of_nonpos (by linarith)] at hb
            linarith
        _ = dist τ₁ τ₂ := by
            rw [Real.dist_eq, abs_of_nonpos (by linarith)]
            ring

/-- Achievability of `optTime x y t`: there exists a 1-Lipschitz offline trajectory from
`(x, y)` that meets the starter and reaches `T = (1, 0)` at time `optTime x y t`. -/
theorem exists_offline_delivery_eq_optTime {x y t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ (σ : ℝ → Plane) (τm : ℝ),
      LipschitzWith 1 σ ∧ σ 0 = point x y ∧
      0 ≤ τm ∧ σ τm = starterPos t τm ∧
      τm ≤ optTime x y t ∧ σ (optTime x y t) = destination := by
  let P := point x y
  let Q := point t 0
  let τm := max t (dist P Q)
  let σ := concatTraj τm (moveSeg P Q) (moveSeg Q destination)
  have hmatch : moveSeg P Q τm = moveSeg Q destination 0 := by
    rw [moveSeg_eq_right (le_max_right t (dist P Q)), moveSeg_zero]
  have hopt : optTime x y t = τm + (1 - t) := by
    rw [optTime]
    have hd : dist P Q = Real.sqrt ((x - t) ^ 2 + y ^ 2) := by
      simp [P, Q, dist_point]
    rw [← hd]
    dsimp only [τm]
    rcases le_total t (dist P Q) with h | h
    · rw [max_eq_right h, max_eq_right (by linarith)]
      ring
    · rw [max_eq_left h, max_eq_left (by linarith)]
      ring
  refine ⟨σ, τm, lipschitzWith_concatTraj (lipschitzWith_moveSeg P Q)
    (lipschitzWith_moveSeg Q destination) hmatch, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [σ]
    rw [concatTraj_of_le (le_max_of_le_right dist_nonneg), moveSeg_zero]
  · exact le_max_of_le_left ht.1
  · dsimp only [σ]
    rw [concatTraj_of_le le_rfl, moveSeg_eq_right (le_max_right t (dist P Q)),
      starterPos, min_eq_right (le_max_left t (dist P Q))]
  · linarith [ht.2]
  · rw [hopt]
    dsimp only [σ]
    rw [concatTraj_of_ge hmatch (by linarith [ht.2])]
    have hsub : τm + (1 - t) - τm = 1 - t := by ring
    rw [hsub]
    have hd : dist Q destination = 1 - t := by
      dsimp only [Q]
      rw [destination, dist_point]
      simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      rw [Real.sqrt_sq_eq_abs, abs_of_nonpos (by linarith [ht.2])]
      ring
    rw [moveSeg_eq_right hd.le]

/-! ### Online algorithms and competitive ratio -/

/-- A deterministic online algorithm for the finisher drone starting at `P = (x, y)`:
a 1-Lipschitz pre-contact search trajectory that eventually meets the starter for every
failure time `t ∈ [0, 1]`. Once contact occurs at time `τm`, optimal post-contact delivery
heads straight to `T = (1, 0)` in time `1 - min τm t`. -/
@[ext]
structure OnlineAlgorithm (x y : ℝ) where
  /-- Pre-contact search trajectory `γ : ℝ → Plane`. -/
  traj : ℝ → Plane
  /-- Unit-speed (1-Lipschitz) constraint on the trajectory. -/
  lipschitz : LipschitzWith 1 traj
  /-- Initial position `γ(0) = (x, y)`. -/
  start_eq : traj 0 = point x y
  /-- Completeness: for every failure time `t ∈ [0, 1]`, contact occurs at some `τ ≥ 0`. -/
  meets : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ τ : ℝ, 0 ≤ τ ∧ traj τ = starterPos t τ

/-- The set of nonnegative contact times between `alg` and the starter failing at `t`. -/
def meetSet {x y : ℝ} (alg : OnlineAlgorithm x y) (t : ℝ) : Set ℝ :=
  {τ : ℝ | 0 ≤ τ ∧ alg.traj τ = starterPos t τ}

/-- The contact set `meetSet alg t` is closed. -/
theorem isClosed_meetSet {x y : ℝ} (alg : OnlineAlgorithm x y) (t : ℝ) :
    IsClosed (meetSet alg t) :=
  isClosed_Ici.inter (isClosed_eq alg.lipschitz.continuous (continuous_starterPos t))

/-- First contact time between `alg` and the starter failing at `t`. -/
noncomputable def meetTime {x y : ℝ} (alg : OnlineAlgorithm x y) (t : ℝ) : ℝ :=
  sInf (meetSet alg t)

/-- The first contact time `meetTime alg t` is attained in `meetSet alg t`. -/
theorem meetTime_mem_meetSet {x y : ℝ} (alg : OnlineAlgorithm x y) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : meetTime alg t ∈ meetSet alg t :=
  (isClosed_meetSet alg t).csInf_mem (alg.meets t ht) ⟨0, fun _ h ↦ h.1⟩

/-- The first contact time is nonnegative. -/
theorem meetTime_nonneg {x y : ℝ} (alg : OnlineAlgorithm x y) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ meetTime alg t :=
  (meetTime_mem_meetSet alg ht).1

/-- At `meetTime alg t`, the finisher and starter are co-located. -/
theorem traj_meetTime {x y : ℝ} (alg : OnlineAlgorithm x y) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    alg.traj (meetTime alg t) = starterPos t (meetTime alg t) :=
  (meetTime_mem_meetSet alg ht).2

/-- Upper bound on `meetTime` from any valid contact time. -/
theorem meetTime_le {x y : ℝ} (alg : OnlineAlgorithm x y) {t τ : ℝ}
    (hτ : 0 ≤ τ) (hmeet : alg.traj τ = starterPos t τ) : meetTime alg t ≤ τ :=
  csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hτ, hmeet⟩

/-- Lower bound on `meetTime` from a uniform lower bound on all contact times. -/
theorem le_meetTime {x y : ℝ} (alg : OnlineAlgorithm x y) {t c : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ τ : ℝ, 0 ≤ τ → alg.traj τ = starterPos t τ → c ≤ τ) :
    c ≤ meetTime alg t :=
  le_csInf (alg.meets t ht) fun τ hτ ↦ h τ hτ.1 hτ.2

/-- Delivery time `A(x, y, t)` of online algorithm `alg` for starter failure time `t`:
upon meeting the starter at `τm = meetTime alg t` at `(min τm t, 0)`, the finisher moves
directly to `T = (1, 0)` in additional time `1 - min τm t`, giving total time
`τm + (1 - min τm t) = max 1 (τm + 1 - t)`. -/
noncomputable def deliveryTime {x y : ℝ} (alg : OnlineAlgorithm x y) (t : ℝ) : ℝ :=
  max 1 (meetTime alg t + 1 - t)

/-- Explicit max formula for `deliveryTime`. -/
theorem deliveryTime_eq_max {x y : ℝ} (alg : OnlineAlgorithm x y) (t : ℝ) :
    deliveryTime alg t = max 1 (meetTime alg t + 1 - t) := by rfl

/-- Every delivery time is at least `1`. -/
theorem one_le_deliveryTime {x y : ℝ} (alg : OnlineAlgorithm x y) (t : ℝ) :
    1 ≤ deliveryTime alg t :=
  le_max_left _ _

/-- `meetTime alg t + 1 - t` bounds `deliveryTime alg t` from below. -/
theorem meetTime_add_sub_le_deliveryTime {x y : ℝ} (alg : OnlineAlgorithm x y) (t : ℝ) :
    meetTime alg t + 1 - t ≤ deliveryTime alg t :=
  le_max_right _ _

/-- Equivalence between `max 1 (τm + 1 - t)` and `τm + (1 - min τm t)`. -/
theorem deliveryTime_eq_add_dist {x y : ℝ} (alg : OnlineAlgorithm x y) (t : ℝ) :
    deliveryTime alg t = meetTime alg t + (1 - min (meetTime alg t) t) := by
  rw [deliveryTime]
  rcases le_total (meetTime alg t) t with h | h
  · rw [min_eq_left h, max_eq_left (by linarith)]
    ring
  · rw [min_eq_right h, max_eq_right (by linarith)]
    ring

/-- Every online algorithm takes at least `optTime x y t` to deliver. -/
theorem optTime_le_deliveryTime {x y : ℝ} (alg : OnlineAlgorithm x y) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : optTime x y t ≤ deliveryTime alg t := by
  let τm := meetTime alg t
  let Q := starterPos t τm
  have hmatch : alg.traj τm = moveSeg Q destination 0 := by
    dsimp only [Q, τm]
    rw [traj_meetTime alg ht, moveSeg_zero]
  have hdeliv : deliveryTime alg t = τm + (1 - min τm t) := deliveryTime_eq_add_dist alg t
  have hdQ : dist Q destination = 1 - min τm t := by
    dsimp only [Q]
    rw [starterPos, destination, dist_point]
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    rw [Real.sqrt_sq_eq_abs, abs_of_nonpos (by linarith [(min_le_right τm t).trans ht.2])]
    ring
  have hτd_ge : τm ≤ deliveryTime alg t := by
    linarith [(min_le_right τm t).trans ht.2]
  exact optTime_le_of_offline_delivery ht
    (lipschitzWith_concatTraj alg.lipschitz (lipschitzWith_moveSeg Q destination) hmatch)
    (by rw [concatTraj_of_le (meetTime_nonneg alg ht), alg.start_eq])
    (meetTime_nonneg alg ht)
    (by rw [concatTraj_of_le le_rfl, traj_meetTime alg ht])
    hτd_ge
    (by
      rw [concatTraj_of_ge hmatch hτd_ge, hdeliv]
      have hsub : τm + (1 - min τm t) - τm = 1 - min τm t := by ring
      rw [hsub, ← hdQ, moveSeg_dist])

/-- Pointwise competitive ratio `CR_𝒜(t) = A(x, y, t) / Opt(x, y, t)`. -/
noncomputable def crAt {x y : ℝ} (alg : OnlineAlgorithm x y) (t : ℝ) : ℝ :=
  deliveryTime alg t / optTime x y t

/-- Ratio formula for `crAt`. -/
theorem crAt_eq_div {x y : ℝ} (alg : OnlineAlgorithm x y) (t : ℝ) :
    crAt alg t = deliveryTime alg t / optTime x y t := by rfl

/-- Pointwise competitive ratio is at least `1` on `[0, 1]`. -/
theorem one_le_crAt {x y : ℝ} (alg : OnlineAlgorithm x y) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : 1 ≤ crAt alg t :=
  (one_le_div (optTime_pos x y t)).mpr (optTime_le_deliveryTime alg ht)

/-- Pointwise competitive ratio is nonnegative on `[0, 1]`. -/
theorem crAt_nonneg {x y : ℝ} (alg : OnlineAlgorithm x y) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ crAt alg t :=
  le_trans zero_le_one (one_le_crAt alg ht)

/-- Extended-nonnegative competitive ratio `CR_𝒜 = sup_{t ∈ [0, 1]} CR_𝒜(t) ∈ [1, ∞]`.
Using `ℝ≥0∞` avoids real `sSup` totalization to `0` on algorithms with unbounded delivery
time. -/
noncomputable def crENN {x y : ℝ} (alg : OnlineAlgorithm x y) : ENNReal :=
  ⨆ t ∈ Set.Icc (0 : ℝ) 1, ENNReal.ofReal (crAt alg t)

/-- Real-valued competitive ratio `CR_𝒜 = sup_{t ∈ [0, 1]} CR_𝒜(t) ∈ ℝ`, matching `crENN`
whenever `crAt alg '' [0, 1]` is bounded above. -/
noncomputable def competitiveRatio {x y : ℝ} (alg : OnlineAlgorithm x y) : ℝ :=
  sSup (crAt alg '' Set.Icc (0 : ℝ) 1)

/-- Each pointwise ratio on `[0, 1]` bounds `crENN alg` from below. -/
theorem le_crENN_of_mem {x y : ℝ} (alg : OnlineAlgorithm x y) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : ENNReal.ofReal (crAt alg t) ≤ crENN alg :=
  le_biSup (fun s ↦ ENNReal.ofReal (crAt alg s)) ht

/-- Every online algorithm has competitive ratio at least `1`. -/
theorem one_le_crENN {x y : ℝ} (alg : OnlineAlgorithm x y) : 1 ≤ crENN alg := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  calc (1 : ENNReal) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
    _ ≤ ENNReal.ofReal (crAt alg 0) := ENNReal.ofReal_le_ofReal (one_le_crAt alg h0)
    _ ≤ crENN alg := le_crENN_of_mem alg h0

/-- Characterization of `crENN alg ≤ ENNReal.ofReal c` by pointwise bounds on `[0, 1]`. -/
theorem crENN_le_ofReal_iff {x y c : ℝ} (alg : OnlineAlgorithm x y) (hc : 0 ≤ c) :
    crENN alg ≤ ENNReal.ofReal c ↔ ∀ t ∈ Set.Icc (0 : ℝ) 1, crAt alg t ≤ c := by
  rw [crENN, iSup₂_le_iff]
  constructor
  · intro h t ht
    exact (ENNReal.ofReal_le_ofReal_iff hc).mp (h t ht)
  · intro h t ht
    exact ENNReal.ofReal_le_ofReal (h t ht)

/-- When `crAt alg '' [0, 1]` is bounded above,
`crENN alg = ENNReal.ofReal (competitiveRatio alg)`. -/
theorem crENN_eq_ofReal_competitiveRatio {x y : ℝ} (alg : OnlineAlgorithm x y)
    (hbdd : BddAbove (crAt alg '' Set.Icc (0 : ℝ) 1)) :
    crENN alg = ENNReal.ofReal (competitiveRatio alg) := by
  have hne : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, le_rfl, zero_le_one⟩
  have hcr_ge : 1 ≤ competitiveRatio alg :=
    le_trans (one_le_crAt alg ⟨le_rfl, zero_le_one⟩)
      (le_csSup hbdd ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)
  have hne_top : crENN alg ≠ ⊤ := by
    obtain ⟨M, hM⟩ := hbdd
    have hM0 : 0 ≤ M := le_trans (crAt_nonneg alg ⟨le_rfl, zero_le_one⟩)
      (hM ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((crENN_le_ofReal_iff alg hM0).mpr fun s hs ↦ hM ⟨s, hs, rfl⟩)
  apply le_antisymm
  · rw [crENN_le_ofReal_iff alg (le_trans zero_le_one hcr_ge)]
    intro t ht
    exact le_csSup hbdd ⟨t, ht, rfl⟩
  · rw [ENNReal.ofReal_le_iff_le_toReal hne_top]
    apply csSup_le (hne.image _)
    rintro _ ⟨t, ht, rfl⟩
    have := ENNReal.toReal_mono hne_top (le_crENN_of_mem alg ht)
    rwa [ENNReal.toReal_ofReal (crAt_nonneg alg ht)] at this

/-- If `crAt alg` attains its maximum on `[0, 1]` at `t₀`, then
`competitiveRatio alg = crAt alg t₀`. -/
theorem competitiveRatio_eq_of_isGreatest {x y t₀ : ℝ} (alg : OnlineAlgorithm x y)
    (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1)
    (hmax : ∀ t ∈ Set.Icc (0 : ℝ) 1, crAt alg t ≤ crAt alg t₀) :
    competitiveRatio alg = crAt alg t₀ := by
  have hbdd : BddAbove (crAt alg '' Set.Icc (0 : ℝ) 1) :=
    ⟨crAt alg t₀, by rintro _ ⟨t, ht, rfl⟩; exact hmax t ht⟩
  exact le_antisymm
    (csSup_le ⟨crAt alg t₀, t₀, ht₀, rfl⟩ (by rintro _ ⟨t, ht, rfl⟩; exact hmax t ht))
    (le_csSup hbdd ⟨t₀, ht₀, rfl⟩)

/-- Pointwise dominance on `[0, 1]` implies `crENN` dominance. -/
theorem crENN_le_of_pointwise {x y : ℝ} {alg₁ alg₂ : OnlineAlgorithm x y}
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, crAt alg₁ t ≤ crAt alg₂ t) :
    crENN alg₁ ≤ crENN alg₂ := by
  apply iSup₂_le
  intro t ht
  exact (ENNReal.ofReal_le_ofReal (h t ht)).trans (le_crENN_of_mem alg₂ ht)

/-- Pointwise ratio is bounded above by `competitiveRatio` when bounded. -/
theorem crAt_le_competitiveRatio {x y t : ℝ} (alg : OnlineAlgorithm x y)
    (hbdd : BddAbove (crAt alg '' Set.Icc (0 : ℝ) 1)) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    crAt alg t ≤ competitiveRatio alg :=
  le_csSup hbdd ⟨t, ht, rfl⟩

/-- `competitiveRatio` is at least `1` when bounded above. -/
theorem one_le_competitiveRatio {x y : ℝ} (alg : OnlineAlgorithm x y)
    (hbdd : BddAbove (crAt alg '' Set.Icc (0 : ℝ) 1)) :
    1 ≤ competitiveRatio alg :=
  le_trans (one_le_crAt alg ⟨le_rfl, zero_le_one⟩)
    (crAt_le_competitiveRatio alg hbdd ⟨le_rfl, zero_le_one⟩)

/-- Ordering transfer from `crENN` to `competitiveRatio` for bounded-ratio algorithms. -/
theorem competitiveRatio_le_of_crENN_le {x y : ℝ} {alg₁ alg₂ : OnlineAlgorithm x y}
    (hbdd₁ : BddAbove (crAt alg₁ '' Set.Icc (0 : ℝ) 1))
    (hbdd₂ : BddAbove (crAt alg₂ '' Set.Icc (0 : ℝ) 1))
    (h : crENN alg₁ ≤ crENN alg₂) :
    competitiveRatio alg₁ ≤ competitiveRatio alg₂ := by
  rw [crENN_eq_ofReal_competitiveRatio alg₁ hbdd₁,
      crENN_eq_ofReal_competitiveRatio alg₂ hbdd₂] at h
  have h2 : 0 ≤ competitiveRatio alg₂ :=
    le_trans (crAt_nonneg alg₂ ⟨le_rfl, zero_le_one⟩)
      (le_csSup hbdd₂ ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)
  exact (ENNReal.ofReal_le_ofReal_iff h2).mp h

/-- Any online algorithm starting at `S = (0, 0)` meets the starter immediately at `τ = 0`
and achieves optimal competitive ratio `1`. -/
theorem crENN_eq_one_at_origin (alg : OnlineAlgorithm 0 0) : crENN alg = 1 := by
  apply le_antisymm _ (one_le_crENN alg)
  rw [← ENNReal.ofReal_one, crENN_le_ofReal_iff alg zero_le_one]
  intro t ht
  have hmt : meetTime alg t ≤ 0 := by
    apply meetTime_le alg le_rfl
    rw [alg.start_eq, starterPos, min_eq_left ht.1]
  have hdel : deliveryTime alg t ≤ 1 := by
    rw [deliveryTime]
    exact max_le le_rfl (by linarith [ht.1])
  rw [crAt]
  exact (div_le_one (optTime_pos 0 0 t)).mpr (hdel.trans (one_le_optTime 0 0 t))

/-! ### Direct-to-segment trajectories and projection shortcut (Lemma 1) -/

/-- Property from Lemma 1: the finisher moves directly at unit speed
from `P = (x, y)` to a point `M = (m, 0) ∈ \overline{ST}` and remains in `\overline{ST}`
thereafter. -/
def IsDirectSegmentAlg {x y : ℝ} (alg : OnlineAlgorithm x y) : Prop :=
  ∃ m ∈ Set.Icc (0 : ℝ) 1,
    (∀ τ ∈ Set.Icc (0 : ℝ) (dist (point x y) (point m 0)),
      alg.traj τ = moveSeg (point x y) (point m 0) τ) ∧
    (∀ τ : ℝ, dist (point x y) (point m 0) ≤ τ → alg.traj τ ∈ segmentST)

/-- Characterization of `IsDirectSegmentAlg`. -/
theorem isDirectSegmentAlg_iff {x y : ℝ} (alg : OnlineAlgorithm x y) :
    IsDirectSegmentAlg alg ↔
      ∃ m ∈ Set.Icc (0 : ℝ) 1,
        (∀ τ ∈ Set.Icc (0 : ℝ) (dist (point x y) (point m 0)),
          alg.traj τ = moveSeg (point x y) (point m 0) τ) ∧
        (∀ τ : ℝ, dist (point x y) (point m 0) ≤ τ → alg.traj τ ∈ segmentST) := by rfl

/-- Orthogonal projection of the Euclidean plane onto `\overline{ST}`. -/
noncomputable def projSegmentST (p : Plane) : Plane :=
  point (min (max (p 0) 0) 1) 0

/-- `projSegmentST p` always belongs to `\overline{ST}`. -/
theorem projSegmentST_mem (p : Plane) : projSegmentST p ∈ segmentST := by
  rw [projSegmentST, point_mem_segmentST_iff]
  exact ⟨⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩, rfl⟩

/-- `projSegmentST` fixes `\overline{ST}` pointwise. -/
theorem projSegmentST_of_mem {p : Plane} (hp : p ∈ segmentST) : projSegmentST p = p := by
  rw [mem_segmentST_iff] at hp
  rw [projSegmentST, max_eq_left hp.1.1, min_eq_left hp.1.2]
  exact ((eq_point_iff p (p 0) 0).mpr ⟨rfl, hp.2⟩).symm

/-- Orthogonal projection onto `\overline{ST}` is 1-Lipschitz. -/
theorem lipschitzWith_projSegmentST : LipschitzWith 1 projSegmentST := by
  refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
  simp only [NNReal.coe_one, one_mul]
  rw [projSegmentST, projSegmentST, dist_point]
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
    Real.sqrt_sq_eq_abs]
  exact (clamp_lipschitz 0 1 (p 0) (q 0)).trans (abs_sub_zero_le_dist p q)

/-- First time an online algorithm reaches the segment `\overline{ST}`. -/
noncomputable def firstHitTime {x y : ℝ} (alg : OnlineAlgorithm x y) : ℝ :=
  sInf {τ : ℝ | 0 ≤ τ ∧ alg.traj τ ∈ segmentST}

/-- `firstHitTime alg` is nonnegative and attained on `\overline{ST}`. -/
theorem firstHitTime_mem {x y : ℝ} (alg : OnlineAlgorithm x y) :
    0 ≤ firstHitTime alg ∧ alg.traj (firstHitTime alg) ∈ segmentST := by
  have hcl : IsClosed {τ : ℝ | 0 ≤ τ ∧ alg.traj τ ∈ segmentST} :=
    isClosed_Ici.inter (isClosed_segmentST.preimage alg.lipschitz.continuous)
  have hne : {τ : ℝ | 0 ≤ τ ∧ alg.traj τ ∈ segmentST}.Nonempty := by
    obtain ⟨τ, hτ, hmeet⟩ := alg.meets 0 ⟨le_rfl, zero_le_one⟩
    exact ⟨τ, hτ, hmeet.symm ▸ starterPos_mem_segmentST ⟨le_rfl, zero_le_one⟩ hτ⟩
  exact hcl.csInf_mem hne ⟨0, fun _ h ↦ h.1⟩

/-- Upper bound on `firstHitTime` from any nonnegative hitting time. -/
theorem firstHitTime_le {x y : ℝ} (alg : OnlineAlgorithm x y) {τ : ℝ}
    (hτ : 0 ≤ τ) (hmem : alg.traj τ ∈ segmentST) : firstHitTime alg ≤ τ :=
  csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hτ, hmem⟩

/-- `firstHitTime` occurs no later than `meetTime alg t` for every `t ∈ [0, 1]`. -/
theorem firstHitTime_le_meetTime {x y : ℝ} (alg : OnlineAlgorithm x y) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : firstHitTime alg ≤ meetTime alg t :=
  firstHitTime_le alg (meetTime_nonneg alg ht)
    ((traj_meetTime alg ht).symm ▸ starterPos_mem_segmentST ht (meetTime_nonneg alg ht))

/-- Projection shortcut (core reduction of Lemma 1): every online
algorithm is dominated in competitive ratio by a direct-to-segment online algorithm. -/
theorem exists_directSegment_le {x y : ℝ} (alg : OnlineAlgorithm x y) :
    ∃ alg' : OnlineAlgorithm x y,
      IsDirectSegmentAlg alg' ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, deliveryTime alg' t ≤ deliveryTime alg t) ∧
      crENN alg' ≤ crENN alg := by
  let τ₀ := firstHitTime alg
  have hτ₀ := firstHitTime_mem alg
  let M := alg.traj τ₀
  have hM := (mem_segmentST_iff M).mp hτ₀.2
  let m := M 0
  have hMeq : M = point m 0 := (eq_point_iff M m 0).mpr ⟨rfl, hM.2⟩
  have hdle : dist (point x y) M ≤ τ₀ := by
    have h := alg.lipschitz.dist_le_mul 0 τ₀
    simp only [NNReal.coe_one, one_mul, alg.start_eq, Real.dist_eq, zero_sub, abs_neg] at h
    have hnn : 0 ≤ τ₀ := hτ₀.1
    rw [abs_of_nonneg hnn] at h
    exact h
  let γ₁ : ℝ → Plane := moveSeg (point x y) M
  let γ₂ : ℝ → Plane := fun s ↦ projSegmentST (alg.traj (s + τ₀))
  have hmatch : γ₁ τ₀ = γ₂ 0 := by
    dsimp only [γ₁, γ₂]
    rw [zero_add, moveSeg_eq_right hdle, projSegmentST_of_mem hτ₀.2]
  have hlip₂ : LipschitzWith 1 γ₂ := by
    have hshift : LipschitzWith 1 (fun s : ℝ ↦ s + τ₀) :=
      LipschitzWith.of_dist_le_mul fun a b ↦ by simp [Real.dist_eq]
    have hc := (lipschitzWith_projSegmentST.comp alg.lipschitz).comp hshift
    rw [mul_one, mul_one] at hc
    exact hc
  let alg' : OnlineAlgorithm x y :=
    { traj := concatTraj τ₀ γ₁ γ₂
      lipschitz := lipschitzWith_concatTraj (lipschitzWith_moveSeg (point x y) M) hlip₂ hmatch
      start_eq := by
        rw [concatTraj_of_le hτ₀.1]
        exact moveSeg_zero (point x y) M
      meets := fun t ht ↦ by
        refine ⟨meetTime alg t, meetTime_nonneg alg ht, ?_⟩
        rw [concatTraj_of_ge hmatch (firstHitTime_le_meetTime alg ht)]
        dsimp only [γ₂]
        rw [sub_add_cancel, traj_meetTime alg ht,
          projSegmentST_of_mem (starterPos_mem_segmentST ht (meetTime_nonneg alg ht))] }
  have hdeliv : ∀ t ∈ Set.Icc (0 : ℝ) 1, deliveryTime alg' t ≤ deliveryTime alg t := by
    intro t ht
    have hmt : meetTime alg' t ≤ meetTime alg t := by
      apply meetTime_le alg' (meetTime_nonneg alg ht)
      have htr : alg'.traj (meetTime alg t) = γ₂ (meetTime alg t - τ₀) :=
        concatTraj_of_ge hmatch (firstHitTime_le_meetTime alg ht)
      rw [htr]
      dsimp only [γ₂]
      rw [sub_add_cancel, traj_meetTime alg ht,
        projSegmentST_of_mem (starterPos_mem_segmentST ht (meetTime_nonneg alg ht))]
    exact max_le_max_left 1 (by linarith)
  refine ⟨alg', ⟨m, hM.1, ?_, ?_⟩, hdeliv, ?_⟩
  · intro τ hτ
    rw [← hMeq] at hτ ⊢
    exact concatTraj_of_le (hτ.2.trans hdle)
  · intro τ hτ
    rw [← hMeq] at hτ
    by_cases hle : τ ≤ τ₀
    · have htr : alg'.traj τ = γ₁ τ := concatTraj_of_le hle
      rw [htr]
      dsimp only [γ₁]
      rw [moveSeg_eq_right hτ]
      exact hτ₀.2
    · have htr : alg'.traj τ = γ₂ (τ - τ₀) := concatTraj_of_ge hmatch (le_of_not_ge hle)
      rw [htr]
      exact projSegmentST_mem _
  · apply iSup₂_le
    intro t ht
    have hcr : crAt alg' t ≤ crAt alg t :=
      div_le_div_of_nonneg_right (hdeliv t ht) (optTime_pos x y t).le
    exact (ENNReal.ofReal_le_ofReal hcr).trans (le_crENN_of_mem alg ht)

end Papers.arxiv_2404_17711
