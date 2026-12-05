module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Luis Acosta Babb, "Exploring Convexity
   in Normed Spaces", arXiv:2405.13463, https://arxiv.org/abs/2405.13463. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Uniform
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.InnerProductSpace.Convex

/-!
# Convexity in Normed Spaces: Triangle Inequality, Strict and Uniform Convexity

This module formalizes the core definitions and finite-dimensional / inner-product results from
Section 1 (and the alternative uniform convexity characterization in Section 2) of Ryan L. Acosta
Babb, *Exploring Convexity in Normed Spaces* (`arXiv:2405.13463v1`).

## Main declarations

* `Papers.«arxiv-2405.13463».subadditivity_iff_convex_unitBall`,
  `Papers.«arxiv-2405.13463».norm_add_le_iff_convex_closedBall`: a nonnegative absolutely
  homogeneous functional satisfies the triangle inequality iff its unit ball is convex.
* `Papers.«arxiv-2405.13463».strictConvexSpace_iff_midpoint_sphere`,
  `Papers.«arxiv-2405.13463».strictConvexSpace_euclideanFinTwo`,
  `Papers.«arxiv-2405.13463».euclideanFinTwo_midpoint_norm_lt_one`,
  `Papers.«arxiv-2405.13463».euclideanFinTwo_norm_add_lt`: strict convexity via unit-sphere
  midpoints and the strict triangle inequality in Euclidean `ℝ²`.
* `Papers.«arxiv-2405.13463».euclideanSpace_midpoint_norm_lt_of_norm_sub_gt`,
  `Papers.«arxiv-2405.13463».euclideanFinTwo_uniform_convex_witness`,
  `Papers.«arxiv-2405.13463».uniformConvexSpace_euclideanSpace`: explicit Law-of-Cosines witness for
  uniform convexity of `EuclideanSpace ℝ (Fin n)` and `EuclideanSpace ℝ (Fin 2)`.
* `Papers.«arxiv-2405.13463».uniformConvexSpace_iff_closedBall`,
  `Papers.«arxiv-2405.13463».uniformConvexSpace_iff_sum_gt`: midpoint and sum-lower-bound
  characterizations of `UniformConvexSpace`.
* `Papers.«arxiv-2405.13463».strictConvexSpace_of_uniformConvexSpace`: uniform convexity implies
  strict convexity.
* `Papers.«arxiv-2405.13463».innerProductSpace_uniform_convex_witness`,
  `Papers.«arxiv-2405.13463».uniformConvexSpace_of_innerProductSpace`,
  `Papers.«arxiv-2405.13463».strictConvexSpace_of_innerProductSpace`: inner product spaces are
  uniformly and strictly convex.

## Source correspondence

* Proposition 1 (`exploring_convexity.tex`, L87–91): `subadditivity_iff_convex_unitBall`,
  `norm_add_le_iff_convex_closedBall`.
* Equation (2) and Definition 2 (`exploring_convexity.tex`, L112–114, L125–128):
  `strictConvexSpace_iff_midpoint_sphere`, `euclideanFinTwo_midpoint_norm_lt_one`,
  `euclideanFinTwo_norm_add_lt`, `strictConvexSpace_euclideanFinTwo`.
* Proposition 3 (`\label{prop:R2uniformconvex}`, L136–139, L158–159):
  `euclideanSpace_midpoint_norm_lt_of_norm_sub_gt`, `euclideanFinTwo_uniform_convex_witness`,
  `uniformConvexSpace_euclideanSpace`.
* Definition 4 and Section 2 equivalence (L150–154, L604–607):
  `uniformConvexSpace_iff_closedBall`, `uniformConvexSpace_iff_sum_gt`.
* Corollary 5 (`\label{cor:uconimplsconv}`, L161–163):
  `strictConvexSpace_of_uniformConvexSpace`.
* Proposition 6 (L184–187): `innerProductSpace_uniform_convex_witness`,
  `uniformConvexSpace_of_innerProductSpace`, `strictConvexSpace_of_innerProductSpace`.
-/

@[expose] public section

namespace Papers.arxiv_2405_13463

open scoped Real

section TriangleAndBall

/-- A nonnegative, absolutely homogeneous functional `p : X → ℝ` satisfies the triangle inequality
if and only if its closed unit ball `{x : X | p x ≤ 1}` is convex. -/
theorem subadditivity_iff_convex_unitBall {X : Type*} [AddCommGroup X] [Module ℝ X]
    (p : X → ℝ) (hp_nonneg : ∀ x, 0 ≤ p x)
    (hp_smul : ∀ (c : ℝ) (x : X), p (c • x) = |c| * p x) :
    (∀ x y : X, p (x + y) ≤ p x + p y) ↔ Convex ℝ {x : X | p x ≤ 1} := by
  constructor
  · intro htri x hx y hy a b ha hb hab
    rw [Set.mem_ofPred_eq] at hx hy ⊢
    calc
      p (a • x + b • y) ≤ p (a • x) + p (b • y) := htri _ _
      _ = |a| * p x + |b| * p y := by rw [hp_smul, hp_smul]
      _ = a * p x + b * p y := by rw [abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * 1 + b * 1 := by gcongr
      _ = 1 := by linarith
  · intro hconv x y
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hε2 : 0 < ε / 2 := half_pos hε
    set α : ℝ := p x + ε / 2
    set β : ℝ := p y + ε / 2
    have hα : 0 < α := add_pos_of_nonneg_of_pos (hp_nonneg x) hε2
    have hβ : 0 < β := add_pos_of_nonneg_of_pos (hp_nonneg y) hε2
    have hαβ : 0 < α + β := add_pos hα hβ
    have hxB : α⁻¹ • x ∈ {z : X | p z ≤ 1} := by
      rw [Set.mem_ofPred_eq, hp_smul, abs_of_nonneg (inv_nonneg.2 hα.le)]
      calc
        α⁻¹ * p x ≤ α⁻¹ * α := by
          gcongr
          simp [α, hε2.le]
        _ = 1 := inv_mul_cancel₀ hα.ne'
    have hyB : β⁻¹ • y ∈ {z : X | p z ≤ 1} := by
      rw [Set.mem_ofPred_eq, hp_smul, abs_of_nonneg (inv_nonneg.2 hβ.le)]
      calc
        β⁻¹ * p y ≤ β⁻¹ * β := by
          gcongr
          simp [β, hε2.le]
        _ = 1 := inv_mul_cancel₀ hβ.ne'
    have hmem := hconv hxB hyB (div_nonneg hα.le hαβ.le) (div_nonneg hβ.le hαβ.le)
      (by rw [← add_div, div_self hαβ.ne'])
    have hxa : (α / (α + β)) • (α⁻¹ • x) = (α + β)⁻¹ • x := by
      rw [smul_smul, div_eq_mul_inv, mul_comm α, mul_assoc, mul_inv_cancel₀ hα.ne', mul_one]
    have hyb : (β / (α + β)) • (β⁻¹ • y) = (α + β)⁻¹ • y := by
      rw [smul_smul, div_eq_mul_inv, mul_comm β, mul_assoc, mul_inv_cancel₀ hβ.ne', mul_one]
    rw [Set.mem_ofPred_eq, hxa, hyb, ← smul_add, hp_smul,
      abs_of_nonneg (inv_nonneg.2 hαβ.le), inv_mul_le_one₀ hαβ] at hmem
    dsimp [α, β] at hmem
    linarith

/-- The triangle inequality on a real seminormed space is equivalent to the convexity of its
closed unit ball `Metric.closedBall (0 : X) 1`. -/
theorem norm_add_le_iff_convex_closedBall {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] :
    (∀ x y : X, ‖x + y‖ ≤ ‖x‖ + ‖y‖) ↔ Convex ℝ (Metric.closedBall (0 : X) 1) := by
  have hball : Metric.closedBall (0 : X) 1 = {x : X | ‖x‖ ≤ 1} := by
    ext x
    simp [Metric.mem_closedBall, dist_zero_right]
  rw [hball]
  exact subadditivity_iff_convex_unitBall (fun x : X ↦ ‖x‖) norm_nonneg
    (fun c x ↦ by rw [norm_smul, Real.norm_eq_abs])

end TriangleAndBall

section StrictAndUniformDefinitions

/-- A real normed space `X` is strictly convex if and only if whenever two points `x, y` on the
unit sphere have midpoint `(1 / 2 : ℝ) • (x + y)` on the unit sphere, we have `x = y`. -/
theorem strictConvexSpace_iff_midpoint_sphere {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] :
    StrictConvexSpace ℝ X ↔
      ∀ ⦃x y : X⦄, ‖x‖ = 1 → ‖y‖ = 1 → ‖(1 / 2 : ℝ) • (x + y)‖ = 1 → x = y := by
  constructor
  · intro hSC x y hx hy hmid
    by_contra hne
    have hlt := (norm_midpoint_lt_iff (hx.trans hy.symm)).2 hne
    linarith
  · intro h
    refine StrictConvexSpace.of_norm_add_ne_two fun x y hx hy hne hsum ↦ hne ?_
    refine h hx hy ?_
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), hsum]
    norm_num

/-- A real normed space `X` is uniformly convex if and only if for every `ε ∈ (0, 2]` there exists
`δ ∈ (0, 1)` such that whenever `x, y ∈ Metric.closedBall 0 1` satisfy `ε < ‖x - y‖`, their
midpoint satisfies `‖(1 / 2 : ℝ) • (x + y)‖ < δ`. -/
theorem uniformConvexSpace_iff_closedBall {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] :
    UniformConvexSpace X ↔
      ∀ ⦃ε : ℝ⦄, 0 < ε → ε ≤ 2 → ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
        ∀ ⦃x y : X⦄, x ∈ Metric.closedBall 0 1 → y ∈ Metric.closedBall 0 1 →
          ε < ‖x - y‖ → ‖(1 / 2 : ℝ) • (x + y)‖ < δ := by
  constructor
  · intro hUC ε hε _
    obtain ⟨δ₀, hδ₀, hball⟩ := exists_forall_closed_ball_dist_add_le_two_sub X hε
    set δ : ℝ := 1 - min δ₀ 1 / 4
    have hmin_pos : 0 < min δ₀ 1 := lt_min hδ₀ one_pos
    have hmin_le1 : min δ₀ 1 ≤ 1 := min_le_right _ _
    have hmin_le : min δ₀ 1 ≤ δ₀ := min_le_left _ _
    have hδ0 : 0 < δ := by
      dsimp [δ]
      linarith
    have hδ1 : δ < 1 := by
      dsimp [δ]
      linarith
    refine ⟨δ, hδ0, hδ1, fun x y hx hy hxy ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hx hy
    have hsum := hball hx hy hxy.le
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    dsimp [δ]
    linarith
  · intro h
    refine ⟨fun ε hε ↦ ?_⟩
    set ε' : ℝ := min ε 2 / 2
    have hε'0 : 0 < ε' := div_pos (lt_min hε two_pos) two_pos
    have hε'2 : ε' ≤ 2 := by
      have hmin : min ε 2 ≤ 2 := min_le_right _ _
      dsimp [ε']
      linarith
    obtain ⟨δ, hδ0, hδ1, hball⟩ := h hε'0 hε'2
    refine ⟨2 * (1 - δ), by linarith, fun x hx y hy hxy ↦ ?_⟩
    have hle2 : ‖x - y‖ ≤ 2 := (norm_sub_le x y).trans (by linarith)
    have hε2 : ε ≤ 2 := hxy.trans hle2
    have hε'lt : ε' < ‖x - y‖ := by
      have hε'_eq : ε' = ε / 2 := by simp [ε', min_eq_left hε2]
      linarith
    have hxB : x ∈ Metric.closedBall (0 : X) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, hx]
    have hyB : y ∈ Metric.closedBall (0 : X) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, hy]
    have hmid := hball hxB hyB hε'lt
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)] at hmid
    linarith

/-- A real normed space `X` is uniformly convex if and only if for every `ε ∈ (0, 2]` there exists
`δ ∈ (0, 1)` such that whenever `x, y ∈ Metric.closedBall 0 1` satisfy `2 - δ < ‖x + y‖`, we
have `‖x - y‖ < ε`. -/
theorem uniformConvexSpace_iff_sum_gt {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] :
    UniformConvexSpace X ↔
      ∀ ⦃ε : ℝ⦄, 0 < ε → ε ≤ 2 → ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
        ∀ ⦃x y : X⦄, x ∈ Metric.closedBall 0 1 → y ∈ Metric.closedBall 0 1 →
          2 - δ < ‖x + y‖ → ‖x - y‖ < ε := by
  constructor
  · intro hUC ε hε _
    obtain ⟨δ₀, hδ₀, hball⟩ := exists_forall_closed_ball_dist_add_le_two_sub X (half_pos hε)
    set δ : ℝ := min δ₀ (1 / 2)
    refine ⟨δ, lt_min hδ₀ (by norm_num), lt_of_le_of_lt (min_le_right _ _) (by norm_num),
      fun x y hx hy hsum ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hx hy
    by_contra! hge
    have hle := hball hx hy (by linarith)
    have hδle : δ ≤ δ₀ := min_le_left _ _
    linarith
  · intro h
    refine uniformConvexSpace_iff_closedBall.2 fun ε hε0 hε2 ↦ ?_
    obtain ⟨δ, hδ0, hδ1, hsum⟩ := h hε0 hε2
    refine ⟨1 - δ / 4, by linarith, by linarith, fun x y hx hy hxy ↦ ?_⟩
    have hle : ‖x + y‖ ≤ 2 - δ := by
      by_contra! hgt
      linarith [hsum hx hy hgt]
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith [hδ0]

/-- Every uniformly convex real normed space is strictly convex. -/
theorem strictConvexSpace_of_uniformConvexSpace {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [UniformConvexSpace X] : StrictConvexSpace ℝ X := by
  rw [strictConvexSpace_iff_midpoint_sphere]
  intro x y hx hy hmid
  by_contra hne
  have hpos : 0 < ‖x - y‖ := norm_sub_pos_iff.2 hne
  set ε : ℝ := min ‖x - y‖ 2 / 2
  have hε0 : 0 < ε := div_pos (lt_min hpos two_pos) two_pos
  have hε2 : ε ≤ 2 := by
    have hmin : min ‖x - y‖ 2 ≤ 2 := min_le_right _ _
    dsimp [ε]
    linarith
  have hεlt : ε < ‖x - y‖ := by
    have hmin : min ‖x - y‖ 2 ≤ ‖x - y‖ := min_le_left _ _
    dsimp [ε]
    linarith
  obtain ⟨δ, _, hδ1, hball⟩ := uniformConvexSpace_iff_closedBall.1 ‹_› hε0 hε2
  have hxB : x ∈ Metric.closedBall (0 : X) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, hx]
  have hyB : y ∈ Metric.closedBall (0 : X) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, hy]
  have hlt := hball hxB hyB hεlt
  linarith

end StrictAndUniformDefinitions

section EuclideanAndInnerProduct

/-- In any real inner product space, for `ε ∈ (0, 2]` the explicit constant
`δ = (1 + √(1 - ε ^ 2 / 4)) / 2 ∈ (0, 1)` bounds `‖(1 / 2 : ℝ) • (x + y)‖` whenever `‖x‖ ≤ 1`,
`‖y‖ ≤ 1`, and `‖x - y‖ > ε`. -/
theorem innerProductSpace_uniform_convex_witness {X : Type*} [SeminormedAddCommGroup X]
    [InnerProductSpace ℝ X] {ε : ℝ} (hε0 : 0 < ε) (_hε2 : ε ≤ 2) :
    let δ : ℝ := (1 + √(1 - ε ^ 2 / 4)) / 2
    0 < δ ∧ δ < 1 ∧
      ∀ ⦃x y : X⦄, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ε < ‖x - y‖ → ‖(1 / 2 : ℝ) • (x + y)‖ < δ := by
  dsimp only
  have hsq_pos : 0 < ε ^ 2 := sq_pos_of_pos hε0
  have hrad_lt : 1 - ε ^ 2 / 4 < 1 := by linarith
  have hsqrt_nonneg : 0 ≤ √(1 - ε ^ 2 / 4) := Real.sqrt_nonneg _
  have hsqrt_lt : √(1 - ε ^ 2 / 4) < 1 := Real.sqrt_lt' one_pos |>.2 (by linarith)
  refine ⟨by linarith, by linarith, fun x y hx hy hxy ↦ ?_⟩
  have hpar := parallelogram_law_with_norm_mul ℝ x y
  have hnorm_mid : ‖(1 / 2 : ℝ) • (x + y)‖ = ‖x + y‖ / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    ring
  rw [hnorm_mid]
  have hsq_mid : (‖x + y‖ / 2) ^ 2 < 1 - ε ^ 2 / 4 := by
    have hx2 : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
    have hy2 : ‖y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg y]
    have hxy2 : ε ^ 2 < ‖x - y‖ ^ 2 := by nlinarith
    have hpar' : ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
      nlinarith [hpar]
    nlinarith
  have hlt_sqrt : ‖x + y‖ / 2 < √(1 - ε ^ 2 / 4) :=
    Real.lt_sqrt_of_sq_lt hsq_mid
  linarith

/-- On `EuclideanSpace ℝ (Fin n)`, for any `ε ∈ (0, 2]` the explicit Law-of-Cosines witness
`δ = (1 + √(1 - ε ^ 2 / 4)) / 2 ∈ (0, 1)` bounds the midpoint norm `‖(1 / 2 : ℝ) • (x + y)‖ < δ`
whenever `‖x‖ ≤ 1`, `‖y‖ ≤ 1`, and `‖x - y‖ > ε`. -/
theorem euclideanSpace_midpoint_norm_lt_of_norm_sub_gt {n : ℕ} {ε : ℝ} (hε0 : 0 < ε)
    (hε2 : ε ≤ 2) :
    let δ : ℝ := (1 + √(1 - ε ^ 2 / 4)) / 2
    0 < δ ∧ δ < 1 ∧
      ∀ ⦃x y : EuclideanSpace ℝ (Fin n)⦄,
        ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ε < ‖x - y‖ → ‖(1 / 2 : ℝ) • (x + y)‖ < δ :=
  innerProductSpace_uniform_convex_witness hε0 hε2

/-- On `EuclideanSpace ℝ (Fin 2)`, for every `ε ∈ (0, 2]` there is `δ ∈ (0, 1)` such that for all
`x, y` on the unit circle with `‖x - y‖ > ε`, we have `‖(1 / 2 : ℝ) • (x + y)‖ < δ`. -/
theorem euclideanFinTwo_uniform_convex_witness {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε ≤ 2) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      ∀ ⦃x y : EuclideanSpace ℝ (Fin 2)⦄,
        ‖x‖ = 1 → ‖y‖ = 1 → ε < ‖x - y‖ → ‖(1 / 2 : ℝ) • (x + y)‖ < δ := by
  obtain ⟨hδ0, hδ1, hball⟩ := euclideanSpace_midpoint_norm_lt_of_norm_sub_gt (n := 2) hε0 hε2
  exact ⟨_, hδ0, hδ1, fun x y hx hy hxy ↦ hball hx.le hy.le hxy⟩

/-- `EuclideanSpace ℝ (Fin n)` is uniformly convex for every `n : ℕ`, deduced directly from the
explicit Law-of-Cosines bound `euclideanSpace_midpoint_norm_lt_of_norm_sub_gt`. -/
theorem uniformConvexSpace_euclideanSpace (n : ℕ) :
    UniformConvexSpace (EuclideanSpace ℝ (Fin n)) := by
  refine uniformConvexSpace_iff_closedBall.2 fun ε hε0 hε2 ↦ ?_
  obtain ⟨hδ0, hδ1, hball⟩ := euclideanSpace_midpoint_norm_lt_of_norm_sub_gt (n := n) hε0 hε2
  refine ⟨_, hδ0, hδ1, fun x y hx hy hxy ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hx hy
  exact hball hx hy hxy

/-- `EuclideanSpace ℝ (Fin 2)` is strictly convex. -/
theorem strictConvexSpace_euclideanFinTwo : StrictConvexSpace ℝ (EuclideanSpace ℝ (Fin 2)) :=
  let _ : UniformConvexSpace (EuclideanSpace ℝ (Fin 2)) := uniformConvexSpace_euclideanSpace 2
  strictConvexSpace_of_uniformConvexSpace

/-- For distinct unit vectors `x ≠ y` in `EuclideanSpace ℝ (Fin 2)`, their midpoint satisfies
`‖(1 / 2 : ℝ) • (x + y)‖ < 1`. -/
theorem euclideanFinTwo_midpoint_norm_lt_one {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hne : x ≠ y) :
    ‖(1 / 2 : ℝ) • (x + y)‖ < 1 := by
  have _ : StrictConvexSpace ℝ (EuclideanSpace ℝ (Fin 2)) := strictConvexSpace_euclideanFinTwo
  simpa [hx] using (norm_midpoint_lt_iff (hx.trans hy.symm)).2 hne

/-- For distinct unit vectors `x ≠ y` in `EuclideanSpace ℝ (Fin 2)`, the triangle inequality is
strict: `‖x + y‖ < ‖x‖ + ‖y‖`. -/
theorem euclideanFinTwo_norm_add_lt {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hne : x ≠ y) :
    ‖x + y‖ < ‖x‖ + ‖y‖ := by
  have hmid := euclideanFinTwo_midpoint_norm_lt_one hx hy hne
  rw [norm_smul, Real.norm_of_nonneg (by norm_num)] at hmid
  linarith

/-- Any inner product space over `𝕜` (`ℝ` or `ℂ`) is uniformly convex. -/
theorem uniformConvexSpace_of_innerProductSpace (𝕜 X : Type*) [RCLike 𝕜]
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] : UniformConvexSpace X := by
  let : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  let : InnerProductSpace ℝ X := InnerProductSpace.rclikeToReal 𝕜 X
  refine uniformConvexSpace_iff_closedBall.2 fun ε hε0 hε2 ↦ ?_
  obtain ⟨hδ0, hδ1, hball⟩ := innerProductSpace_uniform_convex_witness (X := X) hε0 hε2
  refine ⟨_, hδ0, hδ1, fun x y hx hy hxy ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hx hy
  exact hball hx hy hxy

/-- Any inner product space over `𝕜` (`ℝ` or `ℂ`) is strictly convex as a real normed space. -/
theorem strictConvexSpace_of_innerProductSpace (𝕜 X : Type*) [RCLike 𝕜]
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] :
    let _ : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
    StrictConvexSpace ℝ X := by
  let : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  have _ : UniformConvexSpace X := uniformConvexSpace_of_innerProductSpace 𝕜 X
  exact strictConvexSpace_of_uniformConvexSpace

end EuclideanAndInnerProduct

end Papers.arxiv_2405_13463
