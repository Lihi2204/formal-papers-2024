module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Richard Montgomery, "The negative energy N-body problem has finite diameter", arXiv:2406.05563,
https://arxiv.org/abs/2406.05563. Original paper copyright (c) 2024 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2406_05563.PolyhedralEscape

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.IntermediateValue

/-!
# Counterexample to the Explicit Subspace Escape Lower Bound

Formalization under standard Lean axioms of a counterexample to the explicit lower bound
`1 / dist(0, ∂N_1(Δ))` stated in Theorem 2.1 (Section 2) of Richard Montgomery,
*The negative energy N-body problem has finite diameter* (`arXiv:2406.05563`).

While Theorem 2.1 asserts that for the union `Δ` of a finite collection of proper linear subspaces
of a Euclidean vector space, the global escape rate from `Δ` is positive and at least
`1 / dist(0, ∂N_1(Δ))` realized by line segments, taking `Δ` to be the union of the `x`-axis and
`y`-axis in `ℝ³` satisfies all standing hypotheses of Section 2 and has
`dist(0, ∂N_1(Δ)) = 1`, yet no `1`-Lipschitz curve (and in particular no unit-speed ray) starting
at `p₀ = (9/10, 9/10, 0) ∈ N_1(Δ)` can exit `N_1(Δ)` with escape rate strictly greater than `4/5`.

## Main declarations

* `Papers.arxiv_2406_05563.axisLineX`,
  `Papers.arxiv_2406_05563.axisLineY`,
  `Papers.arxiv_2406_05563.twoLines3D`:
  the `x`-axis and `y`-axis subspaces in `EuclideanSpace ℝ (Fin 3)` and their union.
* `Papers.arxiv_2406_05563.axisLineX_ne_top`,
  `Papers.arxiv_2406_05563.axisLineY_ne_top`,
  `Papers.arxiv_2406_05563.not_axisLineX_le_axisLineY`,
  `Papers.arxiv_2406_05563.not_axisLineY_le_axisLineX`:
  verification that `axisLineX` and `axisLineY` satisfy all standing hypotheses of Section 2.
* `Papers.arxiv_2406_05563.infDist_axisLineX`,
  `Papers.arxiv_2406_05563.infDist_axisLineY`,
  `Papers.arxiv_2406_05563.infDist_twoLines3D`:
  exact Euclidean distance formulas to `axisLineX`, `axisLineY`, and `twoLines3D`.
* `Papers.arxiv_2406_05563.mem_frontier_distNeighborhood_twoLines3D_one`,
  `Papers.arxiv_2406_05563.infDist_zero_frontier_distNeighborhood_twoLines3D_one`,
  `Papers.arxiv_2406_05563.inv_infDist_zero_frontier_distNeighborhood_twoLines3D_one`:
  proof that `(0, 0, 1) ∈ frontier (distNeighborhood twoLines3D 1)` and
  `(Metric.infDist 0 (frontier (distNeighborhood twoLines3D 1)))⁻¹ = 1`.
* `Papers.arxiv_2406_05563.counterexampleBasepoint`,
  `Papers.arxiv_2406_05563.infDist_twoLines3D_lt_one_of_dist_lt_one_eighth`,
  `Papers.arxiv_2406_05563.curveEscaper_twoLines3D_rate_le`,
  `Papers.arxiv_2406_05563.lipschitzCurveEscaper_twoLines3D_rate_le`,
  `Papers.arxiv_2406_05563.unitSpeedEscaperFrom_twoLines3D_rate_le`,
  `Papers.arxiv_2406_05563.not_exists_unitSpeedEscaperFrom_twoLines3D_one`,
  `Papers.arxiv_2406_05563.hasGlobalEscapeRateAtLeast_twoLines3D_le`,
  `Papers.arxiv_2406_05563.not_hasGlobalEscapeRateAtLeast_twoLines3D_one`,
  `Papers.arxiv_2406_05563.not_hasGlobalEscapeRateAtLeast_twoLines3D_inv_infDist`:
  proof that no `1`-Lipschitz escaper or unit-speed ray starting at `(9/10, 9/10, 0)` achieves
  escape rate `c > 4/5`, refuting the explicit bound `c ≥ 1 / dist(0, ∂N_1(Δ)) = 1`.

## Source correspondence

* Section 2 ("A game of escape", Theorem 2.1) and Section 3 (integral bound in the proof of
  Theorem 0.2) of `DiameterL.tex`.
-/

public section

namespace Papers.arxiv_2406_05563

/-! ### Two Orthogonal Coordinate Lines in `ℝ³` -/

section TwoLinesGeometry

/-- The `x`-axis in `EuclideanSpace ℝ (Fin 3)`, spanned by `(1, 0, 0)`. -/
@[expose]
def axisLineX : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
  Submodule.span ℝ {!₂[(1 : ℝ), 0, 0]}

/-- Definitional equation for `axisLineX`. -/
theorem axisLineX_def : axisLineX = Submodule.span ℝ {!₂[(1 : ℝ), 0, 0]} :=
  rfl

/-- Coordinate characterization of membership in `axisLineX`. -/
@[simp]
theorem mem_axisLineX_iff (q : EuclideanSpace ℝ (Fin 3)) :
    q ∈ axisLineX ↔ q 1 = 0 ∧ q 2 = 0 := by
  rw [axisLineX_def, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    simp
  · rintro ⟨hq1, hq2⟩
    refine ⟨q 0, ?_⟩
    ext i
    fin_cases i <;> simp [hq1, hq2]

/-- The `y`-axis in `EuclideanSpace ℝ (Fin 3)`, spanned by `(0, 1, 0)`. -/
@[expose]
def axisLineY : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
  Submodule.span ℝ {!₂[(0 : ℝ), 1, 0]}

/-- Definitional equation for `axisLineY`. -/
theorem axisLineY_def : axisLineY = Submodule.span ℝ {!₂[(0 : ℝ), 1, 0]} :=
  rfl

/-- Coordinate characterization of membership in `axisLineY`. -/
@[simp]
theorem mem_axisLineY_iff (q : EuclideanSpace ℝ (Fin 3)) :
    q ∈ axisLineY ↔ q 0 = 0 ∧ q 2 = 0 := by
  rw [axisLineY_def, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    simp
  · rintro ⟨hq0, hq2⟩
    refine ⟨q 1, ?_⟩
    ext i
    fin_cases i <;> simp [hq0, hq2]

/-- The union `Δ = axisLineX ∪ axisLineY` of the `x`-axis and `y`-axis in `ℝ³`. -/
@[expose]
def twoLines3D : Set (EuclideanSpace ℝ (Fin 3)) :=
  (axisLineX : Set _) ∪ (axisLineY : Set _)

/-- Definitional equation for `twoLines3D`. -/
theorem twoLines3D_def : twoLines3D = (axisLineX : Set _) ∪ (axisLineY : Set _) :=
  rfl

/-- Coordinate characterization of membership in `twoLines3D`. -/
@[simp]
theorem mem_twoLines3D_iff (q : EuclideanSpace ℝ (Fin 3)) :
    q ∈ twoLines3D ↔ (q 1 = 0 ∧ q 2 = 0) ∨ (q 0 = 0 ∧ q 2 = 0) := by
  rw [twoLines3D_def, Set.mem_union, SetLike.mem_coe, SetLike.mem_coe,
    mem_axisLineX_iff, mem_axisLineY_iff]

/-- The origin lies in `twoLines3D`. -/
theorem zero_mem_twoLines3D : (0 : EuclideanSpace ℝ (Fin 3)) ∈ twoLines3D := by
  simp

/-- The union `twoLines3D` is nonempty. -/
theorem twoLines3D_nonempty : twoLines3D.Nonempty :=
  ⟨0, zero_mem_twoLines3D⟩

/-- `axisLineX` is a proper linear subspace of `EuclideanSpace ℝ (Fin 3)`. -/
theorem axisLineX_ne_top : axisLineX ≠ ⊤ := by
  intro htop
  have hmem : (!₂[(0 : ℝ), 1, 0]) ∈ axisLineX := by
    rw [htop]
    trivial
  rw [mem_axisLineX_iff] at hmem
  norm_num at hmem

/-- `axisLineY` is a proper linear subspace of `EuclideanSpace ℝ (Fin 3)`. -/
theorem axisLineY_ne_top : axisLineY ≠ ⊤ := by
  intro htop
  have hmem : (!₂[(1 : ℝ), 0, 0]) ∈ axisLineY := by
    rw [htop]
    trivial
  rw [mem_axisLineY_iff] at hmem
  norm_num at hmem

/-- `axisLineX` is not contained in `axisLineY`. -/
theorem not_axisLineX_le_axisLineY : ¬ (axisLineX ≤ axisLineY) := by
  intro hle
  have hx : (!₂[(1 : ℝ), 0, 0]) ∈ axisLineX := by simp
  have hy := hle hx
  rw [mem_axisLineY_iff] at hy
  norm_num at hy

/-- `axisLineY` is not contained in `axisLineX`. -/
theorem not_axisLineY_le_axisLineX : ¬ (axisLineY ≤ axisLineX) := by
  intro hle
  have hy : (!₂[(0 : ℝ), 1, 0]) ∈ axisLineY := by simp
  have hx := hle hy
  rw [mem_axisLineX_iff] at hx
  norm_num at hx

/-- `axisLineX` and `axisLineY` are distinct subspaces. -/
theorem axisLineX_ne_axisLineY : axisLineX ≠ axisLineY := fun h ↦
  not_axisLineX_le_axisLineY (le_of_eq h)

/-! ### Exact Euclidean Distance to `twoLines3D` and Frontier Distance -/

/-- Exact Euclidean distance from `q ∈ ℝ³` to `axisLineX`. -/
theorem infDist_axisLineX (q : EuclideanSpace ℝ (Fin 3)) :
    Metric.infDist q (axisLineX : Set _) = Real.sqrt (q 1 ^ 2 + q 2 ^ 2) := by
  have hne : (axisLineX : Set (EuclideanSpace ℝ (Fin 3))).Nonempty := ⟨0, axisLineX.zero_mem⟩
  refine le_antisymm ?_ ?_
  · calc
      Metric.infDist q (axisLineX : Set _) ≤ dist q !₂[q 0, 0, 0] :=
        Metric.infDist_le_dist_of_mem (by simp)
      _ = ‖q - !₂[q 0, 0, 0]‖ := dist_eq_norm _ _
      _ = Real.sqrt (q 1 ^ 2 + q 2 ^ 2) := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
        simp [sq_abs]
  · rw [Metric.le_infDist hne]
    intro y hy
    have hy' : y 1 = 0 ∧ y 2 = 0 := by simpa using hy
    have hsq : q 1 ^ 2 + q 2 ^ 2 ≤ ‖q - y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [PiLp.sub_apply, hy'.1, hy'.2, sub_zero, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (q 0 - y 0)]
    calc
      Real.sqrt (q 1 ^ 2 + q 2 ^ 2) ≤ Real.sqrt (‖q - y‖ ^ 2) := Real.sqrt_le_sqrt hsq
      _ = ‖q - y‖ := Real.sqrt_sq (norm_nonneg _)
      _ = dist q y := (dist_eq_norm q y).symm

/-- Exact Euclidean distance from `q ∈ ℝ³` to `axisLineY`. -/
theorem infDist_axisLineY (q : EuclideanSpace ℝ (Fin 3)) :
    Metric.infDist q (axisLineY : Set _) = Real.sqrt (q 0 ^ 2 + q 2 ^ 2) := by
  have hne : (axisLineY : Set (EuclideanSpace ℝ (Fin 3))).Nonempty := ⟨0, axisLineY.zero_mem⟩
  refine le_antisymm ?_ ?_
  · calc
      Metric.infDist q (axisLineY : Set _) ≤ dist q !₂[0, q 1, 0] :=
        Metric.infDist_le_dist_of_mem (by simp)
      _ = ‖q - !₂[0, q 1, 0]‖ := dist_eq_norm _ _
      _ = Real.sqrt (q 0 ^ 2 + q 2 ^ 2) := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
        simp [sq_abs]
  · rw [Metric.le_infDist hne]
    intro y hy
    have hy' : y 0 = 0 ∧ y 2 = 0 := by simpa using hy
    have hsq : q 0 ^ 2 + q 2 ^ 2 ≤ ‖q - y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [PiLp.sub_apply, hy'.1, hy'.2, sub_zero, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (q 1 - y 1)]
    calc
      Real.sqrt (q 0 ^ 2 + q 2 ^ 2) ≤ Real.sqrt (‖q - y‖ ^ 2) := Real.sqrt_le_sqrt hsq
      _ = ‖q - y‖ := Real.sqrt_sq (norm_nonneg _)
      _ = dist q y := (dist_eq_norm q y).symm

/-- Exact Euclidean distance from `q ∈ ℝ³` to `twoLines3D`. -/
theorem infDist_twoLines3D (q : EuclideanSpace ℝ (Fin 3)) :
    Metric.infDist q twoLines3D =
      min (Real.sqrt (q 1 ^ 2 + q 2 ^ 2)) (Real.sqrt (q 0 ^ 2 + q 2 ^ 2)) := by
  have hneX : (axisLineX : Set (EuclideanSpace ℝ (Fin 3))).Nonempty := ⟨0, axisLineX.zero_mem⟩
  have hneY : (axisLineY : Set (EuclideanSpace ℝ (Fin 3))).Nonempty := ⟨0, axisLineY.zero_mem⟩
  rw [twoLines3D_def, Metric.infDist, Metric.infEDist_union,
    ENNReal.toReal_min (Metric.infEDist_ne_top hneX) (Metric.infEDist_ne_top hneY),
    ← Metric.infDist, ← Metric.infDist, infDist_axisLineX, infDist_axisLineY]

/-- The point `(0, 0, 1)` lies on the topological frontier `∂N_1(twoLines3D)`. -/
theorem mem_frontier_distNeighborhood_twoLines3D_one :
    !₂[(0 : ℝ), 0, 1] ∈ frontier (distNeighborhood twoLines3D 1) := by
  have hdist_z : Metric.infDist (!₂[(0 : ℝ), 0, 1]) twoLines3D = 1 := by
    rw [infDist_twoLines3D]
    norm_num
  refine ⟨?_, ?_⟩
  · rw [(isClosed_distNeighborhood twoLines3D 1).closure_eq, mem_distNeighborhood_iff]
    exact hdist_z.le
  · intro hint
    rcases Metric.isOpen_iff.mp isOpen_interior (!₂[(0 : ℝ), 0, 1]) hint with ⟨ε, hε, hball⟩
    have hw_mem : !₂[(0 : ℝ), 0, 1 + ε / 2] ∈ distNeighborhood twoLines3D 1 := by
      apply interior_subset
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
      simp only [PiLp.sub_apply]
      have h0 : (!₂[(0 : ℝ), 0, 1 + ε / 2] 0) - (!₂[(0 : ℝ), 0, 1] 0) = 0 := by simp
      have h1 : (!₂[(0 : ℝ), 0, 1 + ε / 2] 1) - (!₂[(0 : ℝ), 0, 1] 1) = 0 := by simp
      have h2 : (!₂[(0 : ℝ), 0, 1 + ε / 2] 2) - (!₂[(0 : ℝ), 0, 1] 2) = ε / 2 := by simp
      rw [h0, h1, h2]
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
        Real.norm_eq_abs, sq_abs]
      rw [Real.sqrt_sq (by linarith)]
      linarith
    rw [mem_distNeighborhood_iff, infDist_twoLines3D] at hw_mem
    have hw0 : (!₂[(0 : ℝ), 0, 1 + ε / 2] 0) = 0 := by simp
    have hw1 : (!₂[(0 : ℝ), 0, 1 + ε / 2] 1) = 0 := by simp
    have hw2 : (!₂[(0 : ℝ), 0, 1 + ε / 2] 2) = 1 + ε / 2 := by simp
    rw [hw0, hw1, hw2] at hw_mem
    have hhw : Real.sqrt ((0 : ℝ) ^ 2 + (1 + ε / 2) ^ 2) = 1 + ε / 2 := by
      rw [zero_pow (by norm_num), zero_add, Real.sqrt_sq (by linarith)]
    rw [hhw, min_self] at hw_mem
    linarith

/-- The distance from the origin `0` to `∂N_1(twoLines3D)` equals `1`. -/
theorem infDist_zero_frontier_distNeighborhood_twoLines3D_one :
    Metric.infDist (0 : EuclideanSpace ℝ (Fin 3))
      (frontier (distNeighborhood twoLines3D 1)) = 1 := by
  have hne : (frontier (distNeighborhood twoLines3D 1)).Nonempty :=
    ⟨!₂[(0 : ℝ), 0, 1], mem_frontier_distNeighborhood_twoLines3D_one⟩
  refine le_antisymm ?_ ?_
  · calc
      Metric.infDist (0 : EuclideanSpace ℝ (Fin 3)) (frontier (distNeighborhood twoLines3D 1))
          ≤ dist (0 : EuclideanSpace ℝ (Fin 3)) !₂[(0 : ℝ), 0, 1] :=
        Metric.infDist_le_dist_of_mem mem_frontier_distNeighborhood_twoLines3D_one
      _ = 1 := by
        rw [dist_zero_left, EuclideanSpace.norm_eq, Fin.sum_univ_three]
        norm_num
  · rw [Metric.le_infDist hne]
    intro y hy
    have hy1 : Metric.infDist y twoLines3D = 1 :=
      frontier_distNeighborhood_subset twoLines3D 1 hy
    calc
      (1 : ℝ) = Metric.infDist y twoLines3D := hy1.symm
      _ ≤ dist y 0 := Metric.infDist_le_dist_of_mem zero_mem_twoLines3D
      _ = dist 0 y := dist_comm y 0

/-- The reciprocal explicit lower bound
`(Metric.infDist 0 (frontier (distNeighborhood twoLines3D 1)))⁻¹` in Theorem 2.1 equals `1`. -/
theorem inv_infDist_zero_frontier_distNeighborhood_twoLines3D_one :
    (Metric.infDist (0 : EuclideanSpace ℝ (Fin 3))
      (frontier (distNeighborhood twoLines3D 1)))⁻¹ = 1 := by
  rw [infDist_zero_frontier_distNeighborhood_twoLines3D_one, inv_one]

end TwoLinesGeometry

/-! ### Counterexample Basepoint `p₀ = (9/10, 9/10, 0)` and Escape Rate Bound `c ≤ 4/5` -/

section EscapeCounterexample

/-- The counterexample starting point `p₀ = (9/10, 9/10, 0) ∈ distNeighborhood twoLines3D 1`. -/
@[expose]
noncomputable def counterexampleBasepoint : EuclideanSpace ℝ (Fin 3) :=
  !₂[(9 / 10 : ℝ), 9 / 10, 0]

/-- Definitional equation for `counterexampleBasepoint`. -/
theorem counterexampleBasepoint_def :
    counterexampleBasepoint = !₂[(9 / 10 : ℝ), 9 / 10, 0] :=
  rfl

/-- At `p₀ = (9/10, 9/10, 0)`, the distance to `twoLines3D` is `9/10`. -/
theorem infDist_counterexampleBasepoint_twoLines3D :
    Metric.infDist counterexampleBasepoint twoLines3D = 9 / 10 := by
  rw [counterexampleBasepoint_def, infDist_twoLines3D]
  simp [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9 / 10)]

/-- `counterexampleBasepoint` lies inside the closed `1`-neighborhood
`distNeighborhood twoLines3D 1`. -/
theorem counterexampleBasepoint_mem_distNeighborhood_one :
    counterexampleBasepoint ∈ distNeighborhood twoLines3D 1 := by
  rw [mem_distNeighborhood_iff, infDist_counterexampleBasepoint_twoLines3D]
  norm_num

private lemma arith_one_eighth {a b z T : ℝ}
    (hT₀ : 0 ≤ T) (hT : T < 1 / 8)
    (hdist : a ^ 2 + b ^ 2 + z ^ 2 ≤ T ^ 2)
    (h0 : 1 ≤ (9 / 10 + a) ^ 2 + z ^ 2)
    (h1 : 1 ≤ (9 / 10 + b) ^ 2 + z ^ 2) : False := by
  have hT_sq : T ^ 2 < 1 / 64 := by nlinarith
  rw [(by ring : (9 / 10 + a) ^ 2 = 81 / 100 + (9 / 5) * a + a ^ 2)] at h0
  rw [(by ring : (9 / 10 + b) ^ 2 = 81 / 100 + (9 / 5) * b + b ^ 2)] at h1
  have hz_nonneg : 0 ≤ z ^ 2 := sq_nonneg z
  have hab_nonneg : 0 ≤ a ^ 2 + b ^ 2 := by positivity
  have hab : 31 / 160 ≤ a + b := by linarith
  have hab_sq : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
  have hab2 : (31 / 160 : ℝ) ^ 2 ≤ (a + b) ^ 2 := by nlinarith
  linarith

/-- Any point within distance `T < 1/8` of `counterexampleBasepoint` stays strictly inside
`{q | Metric.infDist q twoLines3D < 1}` and therefore cannot reach `∂N_1(twoLines3D)`. -/
theorem infDist_twoLines3D_lt_one_of_dist_lt_one_eighth
    {q : EuclideanSpace ℝ (Fin 3)} {T : ℝ} (hT₀ : 0 ≤ T) (hT : T < 1 / 8)
    (hq : dist q counterexampleBasepoint ≤ T) :
    Metric.infDist q twoLines3D < 1 := by
  by_contra hnot
  have hge : 1 ≤ Metric.infDist q twoLines3D := le_of_not_gt hnot
  rw [infDist_twoLines3D, le_min_iff] at hge
  have hsq1 : 1 ≤ q 1 ^ 2 + q 2 ^ 2 := by
    have h1 := hge.1
    have hnonneg : 0 ≤ q 1 ^ 2 + q 2 ^ 2 := by positivity
    calc
      (1 : ℝ) = 1 ^ 2 := by norm_num
      _ ≤ (Real.sqrt (q 1 ^ 2 + q 2 ^ 2)) ^ 2 := by nlinarith [Real.sqrt_nonneg (q 1 ^ 2 + q 2 ^ 2)]
      _ = q 1 ^ 2 + q 2 ^ 2 := Real.sq_sqrt hnonneg
  have hsq0 : 1 ≤ q 0 ^ 2 + q 2 ^ 2 := by
    have h0 := hge.2
    have hnonneg : 0 ≤ q 0 ^ 2 + q 2 ^ 2 := by positivity
    calc
      (1 : ℝ) = 1 ^ 2 := by norm_num
      _ ≤ (Real.sqrt (q 0 ^ 2 + q 2 ^ 2)) ^ 2 := by nlinarith [Real.sqrt_nonneg (q 0 ^ 2 + q 2 ^ 2)]
      _ = q 0 ^ 2 + q 2 ^ 2 := Real.sq_sqrt hnonneg
  have hdist_sq : (q 0 - 9 / 10) ^ 2 + (q 1 - 9 / 10) ^ 2 + q 2 ^ 2 ≤ T ^ 2 := by
    have hnorm : ‖q - counterexampleBasepoint‖ ≤ T := by rwa [← dist_eq_norm]
    have hnorm_sq : ‖q - counterexampleBasepoint‖ ^ 2 ≤ T ^ 2 := by
      nlinarith [norm_nonneg (q - counterexampleBasepoint)]
    have hexp : ‖q - counterexampleBasepoint‖ ^ 2 =
        (q 0 - 9 / 10) ^ 2 + (q 1 - 9 / 10) ^ 2 + q 2 ^ 2 := by
      rw [counterexampleBasepoint_def, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [Real.norm_eq_abs, sq_abs]
    linarith
  have h0' : 1 ≤ (9 / 10 + (q 0 - 9 / 10)) ^ 2 + q 2 ^ 2 := by
    have : 9 / 10 + (q 0 - 9 / 10) = q 0 := by ring
    rwa [this]
  have h1' : 1 ≤ (9 / 10 + (q 1 - 9 / 10)) ^ 2 + q 2 ^ 2 := by
    have : 9 / 10 + (q 1 - 9 / 10) = q 1 := by ring
    rwa [this]
  exact arith_one_eighth hT₀ hT hdist_sq h0' h1'

/-- Any continuous `1`-Lipschitz curve escaper `γ` starting at `counterexampleBasepoint` that
reaches `1 ≤ Metric.infDist (γ T) twoLines3D` has escape rate `c ≤ 4/5`. -/
theorem curveEscaper_twoLines3D_rate_le
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {T c : ℝ}
    (hγ₀ : γ 0 = counterexampleBasepoint)
    (hcont : ContinuousOn γ (Set.Icc 0 T))
    (hesc : IsCurveEscaper twoLines3D γ T c)
    (hexit : 1 ≤ Metric.infDist (γ T) twoLines3D) :
    c ≤ 4 / 5 := by
  rcases hesc with ⟨hT, _, hlip, hrate⟩
  have hf_cont : ContinuousOn (fun s ↦ Metric.infDist (γ s) twoLines3D) (Set.Icc 0 T) :=
    (Metric.continuous_infDist_pt twoLines3D).comp_continuousOn hcont
  have hf0 : Metric.infDist (γ 0) twoLines3D = 9 / 10 := by
    rw [hγ₀, infDist_counterexampleBasepoint_twoLines3D]
  have h1_mem : (1 : ℝ) ∈ Set.Icc (Metric.infDist (γ 0) twoLines3D)
      (Metric.infDist (γ T) twoLines3D) :=
    ⟨by linarith, hexit⟩
  rcases intermediate_value_Icc hT.le hf_cont h1_mem with ⟨t₁, ht₁_mem, ht₁_eq⟩
  dsimp only at ht₁_eq
  have ht₁_ge : 1 / 8 ≤ t₁ := by
    by_contra hlt
    have hlt' : t₁ < 1 / 8 := lt_of_not_ge hlt
    have hdist : dist (γ t₁) counterexampleBasepoint ≤ t₁ := by
      simpa [hγ₀] using hlip t₁ ht₁_mem
    have hinf_lt := infDist_twoLines3D_lt_one_of_dist_lt_one_eighth ht₁_mem.1 hlt' hdist
    linarith
  have ht₁_pos : 0 < t₁ := by linarith
  have hrate_t₁ := hrate t₁ ht₁_mem
  rw [hf0, ht₁_eq] at hrate_t₁
  have hmul : c * t₁ ≤ (4 / 5) * t₁ := by nlinarith
  exact le_of_mul_le_mul_right hmul ht₁_pos

/-- Any `1`-Lipschitz curve on `[0, T]` (`T > 0`) starting at `counterexampleBasepoint` with escape
rate `c > 0` that reaches `1 ≤ Metric.infDist (γ T) twoLines3D` satisfies `c ≤ 4/5`. -/
theorem lipschitzCurveEscaper_twoLines3D_rate_le
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {T c : ℝ}
    (hT : 0 < T) (hc : 0 < c)
    (hγ₀ : γ 0 = counterexampleBasepoint)
    (hlip : LipschitzOnWith 1 γ (Set.Icc 0 T))
    (hrate : ∀ s ∈ Set.Icc 0 T,
      Metric.infDist (γ 0) twoLines3D + c * s ≤ Metric.infDist (γ s) twoLines3D)
    (hexit : 1 ≤ Metric.infDist (γ T) twoLines3D) :
    c ≤ 4 / 5 := by
  have hcurve : IsCurveEscaper twoLines3D γ T c := by
    refine ⟨hT, hc, ?_, hrate⟩
    intro s hs
    have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT.le⟩
    have hd := hlip.dist_le_mul s hs 0 h0_mem
    simp only [NNReal.coe_one, one_mul, Real.dist_eq, sub_zero, abs_of_nonneg hs.1] at hd
    exact hd
  exact curveEscaper_twoLines3D_rate_le hγ₀ hlip.continuousOn hcurve hexit

/-- Any unit-speed ray escaper from `twoLines3D` starting at `counterexampleBasepoint` has escape
rate `c ≤ 4/5`. -/
theorem unitSpeedEscaperFrom_twoLines3D_rate_le
    {c : ℝ} {v : EuclideanSpace ℝ (Fin 3)}
    (hesc : IsUnitSpeedEscaperFrom twoLines3D counterexampleBasepoint c v) :
    c ≤ 4 / 5 := by
  by_cases hc : c ≤ 4 / 5
  · exact hc
  · push Not at hc
    have hc_pos : 0 < c := by linarith
    let γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ counterexampleBasepoint + s • v
    have hγ₀ : γ 0 = counterexampleBasepoint := by simp [γ]
    have hcont : ContinuousOn γ (Set.Icc 0 1) := by
      fun_prop
    have hcurve : IsCurveEscaper twoLines3D γ 1 c :=
      hesc.isCurveEscaper hc_pos zero_lt_one
    have hexit : 1 ≤ Metric.infDist (γ 1) twoLines3D := by
      have h1 := hesc.2 1 zero_le_one
      rw [infDist_counterexampleBasepoint_twoLines3D] at h1
      dsimp only [γ]
      linarith
    exact curveEscaper_twoLines3D_rate_le hγ₀ hcont hcurve hexit

/-- No unit-speed ray starting at `counterexampleBasepoint` can escape `twoLines3D` at rate `1`. -/
theorem not_exists_unitSpeedEscaperFrom_twoLines3D_one :
    ¬ ∃ v : EuclideanSpace ℝ (Fin 3),
      IsUnitSpeedEscaperFrom twoLines3D counterexampleBasepoint 1 v := by
  rintro ⟨v, hv⟩
  have hle := unitSpeedEscaperFrom_twoLines3D_rate_le hv
  norm_num at hle

/-- Every global escape rate `c` for `twoLines3D` satisfies `c ≤ 4/5`. -/
theorem hasGlobalEscapeRateAtLeast_twoLines3D_le
    {c : ℝ} (h : HasGlobalEscapeRateAtLeast twoLines3D c) :
    c ≤ 4 / 5 := by
  rcases h.2 1 zero_lt_one counterexampleBasepoint counterexampleBasepoint_mem_distNeighborhood_one
    with ⟨v, hv⟩
  exact unitSpeedEscaperFrom_twoLines3D_rate_le hv

/-- `twoLines3D` does not have global escape rate at least `1`. -/
theorem not_hasGlobalEscapeRateAtLeast_twoLines3D_one :
    ¬ HasGlobalEscapeRateAtLeast twoLines3D 1 := by
  intro h
  have hle := hasGlobalEscapeRateAtLeast_twoLines3D_le h
  norm_num at hle

/-- Counterexample to the explicit lower bound in Theorem 2.1 (Section 2 of `DiameterL.tex`):
`twoLines3D` is a finite union of distinct proper linear subspaces of `EuclideanSpace ℝ (Fin 3)`,
neither contained in the other, yet its global escape rate is strictly less than
`(Metric.infDist 0 (frontier (distNeighborhood twoLines3D 1)))⁻¹`. -/
theorem not_hasGlobalEscapeRateAtLeast_twoLines3D_inv_infDist :
    ¬ HasGlobalEscapeRateAtLeast twoLines3D
      (Metric.infDist (0 : EuclideanSpace ℝ (Fin 3))
        (frontier (distNeighborhood twoLines3D 1)))⁻¹ := by
  rw [inv_infDist_zero_frontier_distNeighborhood_twoLines3D_one]
  exact not_hasGlobalEscapeRateAtLeast_twoLines3D_one

end EscapeCounterexample

/-! ### Section 3 Intermediate Integral Constants (`DiameterL.tex`, lines 506–508) -/

section Section4IntegralErrata

/-- On page 12 (`DiameterL.tex`, line 507), the text writes `$1/2 = \int_0^1 \sqrt{1/u}\,du$`;
the exact value of $\int_0^1 u^{-1/2}\,du$ is $2$. -/
theorem integral_rpow_neg_half_zero_one :
    (∫ u in (0 : ℝ)..1, u ^ (-(1 / 2 : ℝ))) = 2 := by
  rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ)))]
  have hexp : -(1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
  rw [hexp, Real.zero_rpow (by norm_num), Real.one_rpow, sub_zero]
  norm_num

/-- On page 12 (`DiameterL.tex`, line 507), the text states that $\int_0^1 \sqrt{1/u - 1}\,du$
is less than $1/2$; in fact it exceeds $7/10 > 1/2$ (its exact value is $\pi/2$). -/
theorem one_half_lt_integral_sqrt_inv_sub_one :
    (1 / 2 : ℝ) < ∫ u in (0 : ℝ)..1, Real.sqrt (1 / u - 1) := by
  have hint_dom : IntervalIntegrable (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ)))
      MeasureTheory.volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))
  have hint : IntervalIntegrable (fun u : ℝ ↦ Real.sqrt (1 / u - 1))
      MeasureTheory.volume 0 1 := by
    refine hint_dom.mono_fun' ?_ ?_
    · exact ((measurable_const.div measurable_id).sub measurable_const).sqrt.aestronglyMeasurable
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with u hu
      rw [Set.uIoc_of_le zero_le_one] at hu
      have hu_pos : 0 < u := hu.1
      have hu_le : u ≤ 1 := hu.2
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.rpow_neg hu_pos.le,
        ← Real.sqrt_eq_rpow, ← Real.sqrt_inv, ← one_div]
      exact Real.sqrt_le_sqrt (sub_le_self _ zero_le_one)
  have h01 : (∫ u in (0 : ℝ)..1, Real.sqrt (1 / u - 1)) =
      (∫ u in (0 : ℝ)..(1 / 5 : ℝ), Real.sqrt (1 / u - 1)) +
        ∫ u in (1 / 5 : ℝ)..1, Real.sqrt (1 / u - 1) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hint.mono_set (Set.uIcc_subset_uIcc_left (by norm_num)))
      (hint.mono_set (Set.uIcc_subset_uIcc_right (by norm_num)))).symm
  have h12 : (∫ u in (1 / 5 : ℝ)..1, Real.sqrt (1 / u - 1)) =
      (∫ u in (1 / 5 : ℝ)..(1 / 2 : ℝ), Real.sqrt (1 / u - 1)) +
        ∫ u in (1 / 2 : ℝ)..1, Real.sqrt (1 / u - 1) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hint.mono_set (Set.uIcc_subset_uIcc (by norm_num) (by norm_num)))
      (hint.mono_set (Set.uIcc_subset_uIcc (by norm_num) (by norm_num)))).symm
  have h_part1 : (2 / 5 : ℝ) ≤ ∫ u in (0 : ℝ)..(1 / 5 : ℝ), Real.sqrt (1 / u - 1) := by
    have hconst : (∫ _ in (0 : ℝ)..(1 / 5 : ℝ), (2 : ℝ)) = 2 / 5 := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      norm_num
    rw [← hconst]
    refine intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num)
      intervalIntegrable_const
      (hint.mono_set (Set.uIcc_subset_uIcc_left (by norm_num))) fun u hu ↦ ?_
    have hu_pos : 0 < u := hu.1
    have hu_lt : u < 1 / 5 := hu.2
    have hle : (2 : ℝ) ^ 2 ≤ 1 / u - 1 := by
      have h5 : (5 : ℝ) ≤ 1 / u := (le_div_iff₀ hu_pos).mpr (by linarith)
      linarith
    calc (2 : ℝ) = Real.sqrt ((2 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (1 / u - 1) := Real.sqrt_le_sqrt hle
  have h_part2 : (3 / 10 : ℝ) ≤ ∫ u in (1 / 5 : ℝ)..(1 / 2 : ℝ), Real.sqrt (1 / u - 1) := by
    have hconst : (∫ _ in (1 / 5 : ℝ)..(1 / 2 : ℝ), (1 : ℝ)) = 3 / 10 := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      norm_num
    rw [← hconst]
    refine intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num)
      intervalIntegrable_const
      (hint.mono_set (Set.uIcc_subset_uIcc (by norm_num) (by norm_num))) fun u hu ↦ ?_
    have hu_pos : 0 < u := by linarith [hu.1]
    have hu_lt : u < 1 / 2 := hu.2
    have hle : (1 : ℝ) ≤ 1 / u - 1 := by
      have h2 : (2 : ℝ) ≤ 1 / u := (le_div_iff₀ hu_pos).mpr (by linarith)
      linarith
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 / u - 1) := Real.sqrt_le_sqrt hle
  have h_part3 : (0 : ℝ) ≤ ∫ u in (1 / 2 : ℝ)..1, Real.sqrt (1 / u - 1) :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ Real.sqrt_nonneg _
  linarith

end Section4IntegralErrata

end Papers.arxiv_2406_05563
