module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vinesha Peiris, Duy Khoa Pham, Nadezda
   Sukhorukova, "Best free knot linear spline approximation and its application to neural
   networks", arXiv:2404.00008, https://arxiv.org/abs/2404.00008v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.BigM.IntervalIndicator
public import Papers.arxiv_2404_00008.Defs

/-!
# Mixed-Integer Linear Programming Reformulations of One-Free-Knot Linear Spline Approximation

This module formalizes the mixed-integer linear programming (MILP) reformulation of univariate best
free-knot linear spline approximation with one internal knot (`n = 2` subintervals), proved under
standard Lean axioms.

Every one-internal-knot linear spline on `[c, d]` agrees on `[c, d]` with either the pointwise
maximum or the pointwise minimum of two affine functions (and conversely when `c ≤ d`), eliminating
explicit internal-knot variables. On a finite discretisation grid `t : Fin N → ℝ`, each branch is
reformulated as a Big-`M` mixed-integer linear programming problem with one binary indicator per
grid point; when `M` bounds the inter-piece differences on the grid at an optimal spline, the
smaller of the two MILP optimal values equals `bestDiscreteOneKnotError`.

## Main declarations

* `Papers.arxiv_2404_00008.maxTwoAffine`, `Papers.arxiv_2404_00008.maxTwoAffineMap`,
  `Papers.arxiv_2404_00008.minTwoAffine`, `Papers.arxiv_2404_00008.minTwoAffineMap`,
  `Papers.arxiv_2404_00008.minTwoAffine_eq_neg_maxTwoAffine`: pointwise maximum and minimum of
  two affine functions, continuous-map restrictions on `Set.Icc c d`, and sign-reflection duality.
* `Papers.arxiv_2404_00008.oneKnotSpline_eqOn_maxTwoAffine_of_nonneg`,
  `Papers.arxiv_2404_00008.oneKnotSpline_eqOn_minTwoAffine_of_nonpos`,
  `Papers.arxiv_2404_00008.exists_oneKnotSpline_eqOn_maxTwoAffine`,
  `Papers.arxiv_2404_00008.exists_oneKnotSpline_eqOn_minTwoAffine`, and
  `Papers.arxiv_2404_00008.exists_oneKnotSpline_eqOn_iff_maxTwoAffine_or_minTwoAffine`: exact
  two-way equivalence between one-knot splines on `[c, d]` and maxima or minima of two affine
  functions.
* `Papers.arxiv_2404_00008.bestMaxAffineError`, `Papers.arxiv_2404_00008.bestMinAffineError`,
  `Papers.arxiv_2404_00008.bestOneKnotError_eq_min_max_min`,
  `Papers.arxiv_2404_00008.bestDiscreteMaxAffineError`,
  `Papers.arxiv_2404_00008.bestDiscreteMinAffineError`, and
  `Papers.arxiv_2404_00008.bestDiscreteOneKnotError_eq_min_max_min`: continuous and discretised
  minimax decomposition into maximum-of-two-affine and minimum-of-two-affine subproblems.
* `Papers.arxiv_2404_00008.IsMaxMILPFeasible`,
  `Papers.arxiv_2404_00008.IsMaxMILPFeasible.cVar_eq_maxTwoAffine`,
  `Papers.arxiv_2404_00008.exists_isMaxMILPFeasible_iff`,
  `Papers.arxiv_2404_00008.maxMILPOptValue`, and
  `Papers.arxiv_2404_00008.maxMILPOptValue_eq_bestDiscreteMaxAffineError`: Big-`M` MILP
  feasibility, pointwise auxiliary-variable exactness, projection characterization, and optimal
  value for the maximum problem.
* `Papers.arxiv_2404_00008.IsMinMILPFeasible`,
  `Papers.arxiv_2404_00008.isMinMILPFeasible_iff_isMaxMILPFeasible_neg`,
  `Papers.arxiv_2404_00008.IsMinMILPFeasible.dVar_eq_minTwoAffine`,
  `Papers.arxiv_2404_00008.exists_isMinMILPFeasible_iff`,
  `Papers.arxiv_2404_00008.minMILPOptValue`, and
  `Papers.arxiv_2404_00008.minMILPOptValue_eq_bestDiscreteMinAffineError`: Big-`M` MILP
  feasibility, sign-reflection duality with the maximum MILP, auxiliary-variable exactness, and
  optimal value for the minimum problem.
* `Papers.arxiv_2404_00008.min_milpOptValue_eq_bestDiscreteOneKnotError`,
  `Papers.arxiv_2404_00008.isMaxMILPFeasible_abs_grid_witness`, and
  `Papers.arxiv_2404_00008.not_exists_isMaxMILPFeasible_of_small_bigM`: combined two-MILP exact
  reformulation theorem, concrete non-vacuity witness on `|t|`, and Big-`M` sharpness witness.

## Source correspondence

`mainArxiv.tex`, Section 3 (`\label{sec:MILPP}`, lines 275–346):
* Section 3, representation of one-free-knot splines as maxima or minima of two affine pieces and
  reduction to two subproblems (lines 277–282): `maxTwoAffine`, `minTwoAffine`,
  `oneKnotSpline_eqOn_maxTwoAffine_of_nonneg`, `oneKnotSpline_eqOn_minTwoAffine_of_nonpos`,
  `exists_oneKnotSpline_eqOn_maxTwoAffine`, `exists_oneKnotSpline_eqOn_minTwoAffine`,
  `exists_oneKnotSpline_eqOn_iff_maxTwoAffine_or_minTwoAffine`,
  `bestOneKnotError_eq_min_max_min`, `bestDiscreteOneKnotError_eq_min_max_min`.
* Section 3.1, maximum MILP problem (`\label{eq:maxci}`, lines 283–313, where `\max_i` in
  `\label{eq:maxci}` denotes the pointwise
  maximum at grid index `i`): `IsMaxMILPFeasible`, `IsMaxMILPFeasible.cVar_eq_maxTwoAffine`,
  `IsMaxMILPFeasible.abs_piece_diff_le`, `IsMaxMILPFeasible.discreteChebyshevDev_le`,
  `exists_isMaxMILPFeasible_iff`, `maxMILPOptValue`,
  `bestDiscreteMaxAffineError_le_maxMILPOptValue`, `maxMILPOptValue_eq_bestDiscreteMaxAffineError`.
* Section 3.2, minimum MILP problem (`\label{eq:mindi}`, lines 316–346, where `\min_i` in
  `\label{eq:mindi}` denotes the pointwise
  minimum at grid index `i`): `IsMinMILPFeasible`, `isMinMILPFeasible_iff_isMaxMILPFeasible_neg`,
  `IsMinMILPFeasible.dVar_eq_minTwoAffine`, `IsMinMILPFeasible.abs_piece_diff_le`,
  `IsMinMILPFeasible.discreteChebyshevDev_le`, `exists_isMinMILPFeasible_iff`, `minMILPOptValue`,
  `bestDiscreteMinAffineError_le_minMILPOptValue`, `minMILPOptValue_eq_bestDiscreteMinAffineError`,
  `min_milpOptValue_eq_bestDiscreteOneKnotError`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_00008

/-! ### 1. Max-of-Two-Affine and Min-of-Two-Affine Representation of One-Knot Splines -/

/-- Pointwise maximum `max (a₁ * t + b₁) (a₂ * t + b₂)` of two affine functions on `ℝ`. -/
noncomputable def maxTwoAffine (a₁ b₁ a₂ b₂ t : ℝ) : ℝ :=
  max (a₁ * t + b₁) (a₂ * t + b₂)

/-- Definitional unfolding of `maxTwoAffine`. -/
theorem maxTwoAffine_def (a₁ b₁ a₂ b₂ t : ℝ) :
    maxTwoAffine a₁ b₁ a₂ b₂ t = max (a₁ * t + b₁) (a₂ * t + b₂) := by rfl

/-- Global continuity of `maxTwoAffine a₁ b₁ a₂ b₂` on `ℝ`. -/
@[fun_prop]
theorem continuous_maxTwoAffine (a₁ b₁ a₂ b₂ : ℝ) :
    Continuous (maxTwoAffine a₁ b₁ a₂ b₂) := by
  rw [show maxTwoAffine a₁ b₁ a₂ b₂ = fun t ↦ max (a₁ * t + b₁) (a₂ * t + b₂)
    from funext (maxTwoAffine_def a₁ b₁ a₂ b₂)]; fun_prop

/-- Continuous-map restriction of `maxTwoAffine a₁ b₁ a₂ b₂` to `Set.Icc c d`. -/
noncomputable def maxTwoAffineMap (c d a₁ b₁ a₂ b₂ : ℝ) : C(Set.Icc c d, ℝ) :=
  ⟨fun t ↦ maxTwoAffine a₁ b₁ a₂ b₂ t.1,
    (continuous_maxTwoAffine a₁ b₁ a₂ b₂).comp continuous_subtype_val⟩

/-- Definitional unfolding of `maxTwoAffineMap`. -/
theorem maxTwoAffineMap_def (c d a₁ b₁ a₂ b₂ : ℝ) :
    maxTwoAffineMap c d a₁ b₁ a₂ b₂ = ⟨fun t ↦ maxTwoAffine a₁ b₁ a₂ b₂ t.1,
      (continuous_maxTwoAffine a₁ b₁ a₂ b₂).comp continuous_subtype_val⟩ := by rfl

/-- Pointwise evaluation of `maxTwoAffineMap` on `Set.Icc c d`. -/
@[simp, grind =]
theorem maxTwoAffineMap_apply (c d a₁ b₁ a₂ b₂ : ℝ) (t : Set.Icc c d) :
    maxTwoAffineMap c d a₁ b₁ a₂ b₂ t = maxTwoAffine a₁ b₁ a₂ b₂ t.1 := by rfl

/-- Pointwise minimum `min (a₁ * t + b₁) (a₂ * t + b₂)` of two affine functions on `ℝ`. -/
noncomputable def minTwoAffine (a₁ b₁ a₂ b₂ t : ℝ) : ℝ :=
  min (a₁ * t + b₁) (a₂ * t + b₂)

/-- Definitional unfolding of `minTwoAffine`. -/
theorem minTwoAffine_def (a₁ b₁ a₂ b₂ t : ℝ) :
    minTwoAffine a₁ b₁ a₂ b₂ t = min (a₁ * t + b₁) (a₂ * t + b₂) := by rfl

/-- Global continuity of `minTwoAffine a₁ b₁ a₂ b₂` on `ℝ`. -/
@[fun_prop]
theorem continuous_minTwoAffine (a₁ b₁ a₂ b₂ : ℝ) :
    Continuous (minTwoAffine a₁ b₁ a₂ b₂) := by
  rw [show minTwoAffine a₁ b₁ a₂ b₂ = fun t ↦ min (a₁ * t + b₁) (a₂ * t + b₂)
    from funext (minTwoAffine_def a₁ b₁ a₂ b₂)]; fun_prop

/-- Continuous-map restriction of `minTwoAffine a₁ b₁ a₂ b₂` to `Set.Icc c d`. -/
noncomputable def minTwoAffineMap (c d a₁ b₁ a₂ b₂ : ℝ) : C(Set.Icc c d, ℝ) :=
  ⟨fun t ↦ minTwoAffine a₁ b₁ a₂ b₂ t.1,
    (continuous_minTwoAffine a₁ b₁ a₂ b₂).comp continuous_subtype_val⟩

/-- Definitional unfolding of `minTwoAffineMap`. -/
theorem minTwoAffineMap_def (c d a₁ b₁ a₂ b₂ : ℝ) :
    minTwoAffineMap c d a₁ b₁ a₂ b₂ = ⟨fun t ↦ minTwoAffine a₁ b₁ a₂ b₂ t.1,
      (continuous_minTwoAffine a₁ b₁ a₂ b₂).comp continuous_subtype_val⟩ := by rfl

/-- Pointwise evaluation of `minTwoAffineMap` on `Set.Icc c d`. -/
@[simp, grind =]
theorem minTwoAffineMap_apply (c d a₁ b₁ a₂ b₂ : ℝ) (t : Set.Icc c d) :
    minTwoAffineMap c d a₁ b₁ a₂ b₂ t = minTwoAffine a₁ b₁ a₂ b₂ t.1 := by rfl

/-- Sign-reflection duality relating `minTwoAffine` and `maxTwoAffine`. -/
theorem minTwoAffine_eq_neg_maxTwoAffine (a₁ b₁ a₂ b₂ t : ℝ) :
    minTwoAffine a₁ b₁ a₂ b₂ t = -maxTwoAffine (-a₁) (-b₁) (-a₂) (-b₂) t := by
  rw [minTwoAffine_def, maxTwoAffine_def]
  have h1 : -a₁ * t + -b₁ = -(a₁ * t + b₁) := by ring
  have h2 : -a₂ * t + -b₂ = -(a₂ * t + b₂) := by ring
  rw [h1, h2, max_neg_neg, neg_neg]

/-- Sign-reflection duality expressing `maxTwoAffine` via `minTwoAffine`. -/
theorem maxTwoAffine_eq_neg_minTwoAffine (a₁ b₁ a₂ b₂ t : ℝ) :
    maxTwoAffine a₁ b₁ a₂ b₂ t = -minTwoAffine (-a₁) (-b₁) (-a₂) (-b₂) t := by
  rw [minTwoAffine_eq_neg_maxTwoAffine, neg_neg, neg_neg, neg_neg, neg_neg, neg_neg]

/-- Symmetry of `maxTwoAffine` under swapping the two affine pieces. -/
theorem maxTwoAffine_comm (a₁ b₁ a₂ b₂ t : ℝ) :
    maxTwoAffine a₁ b₁ a₂ b₂ t = maxTwoAffine a₂ b₂ a₁ b₁ t :=
  max_comm _ _

/-- Symmetry of `minTwoAffine` under swapping the two affine pieces. -/
theorem minTwoAffine_comm (a₁ b₁ a₂ b₂ t : ℝ) :
    minTwoAffine a₁ b₁ a₂ b₂ t = minTwoAffine a₂ b₂ a₁ b₁ t :=
  min_comm _ _

/-- Convex one-knot spline representation: when `0 ≤ a₂` and `θ ∈ Set.Icc c d`,
`oneKnotSpline c a₀ a₁ a₂ θ` agrees on `Set.Icc c d` with the maximum of its left and right affine
pieces. -/
theorem oneKnotSpline_eqOn_maxTwoAffine_of_nonneg {c d a₀ a₁ a₂ θ : ℝ} (ha₂ : 0 ≤ a₂)
    (hθ : θ ∈ Set.Icc c d) :
    Set.EqOn (oneKnotSpline c a₀ a₁ a₂ θ)
      (maxTwoAffine a₁ (a₀ - a₁ * c) (a₁ + a₂) (a₀ - a₁ * c - a₂ * θ)) (Set.Icc c d) := by
  intro t ht
  rw [maxTwoAffine_def]
  rcases le_total t θ with htθ | hθt
  · rw [oneKnotSpline_of_mem_left ⟨ht.1, htθ⟩]
    have hle : (a₁ + a₂) * t + (a₀ - a₁ * c - a₂ * θ) ≤ a₁ * t + (a₀ - a₁ * c) := by
      nlinarith [ha₂, htθ]
    rw [max_eq_left hle]; ring
  · rw [oneKnotSpline_of_mem_right hθ.1 ⟨hθt, ht.2⟩]
    have hle : a₁ * t + (a₀ - a₁ * c) ≤ (a₁ + a₂) * t + (a₀ - a₁ * c - a₂ * θ) := by
      nlinarith [ha₂, hθt]
    rw [max_eq_right hle]; ring

/-- Concave one-knot spline representation: when `a₂ ≤ 0` and `θ ∈ Set.Icc c d`,
`oneKnotSpline c a₀ a₁ a₂ θ` agrees on `Set.Icc c d` with the minimum of its left and right affine
pieces. -/
theorem oneKnotSpline_eqOn_minTwoAffine_of_nonpos {c d a₀ a₁ a₂ θ : ℝ} (ha₂ : a₂ ≤ 0)
    (hθ : θ ∈ Set.Icc c d) :
    Set.EqOn (oneKnotSpline c a₀ a₁ a₂ θ)
      (minTwoAffine a₁ (a₀ - a₁ * c) (a₁ + a₂) (a₀ - a₁ * c - a₂ * θ)) (Set.Icc c d) := by
  intro t ht
  rw [minTwoAffine_def]
  rcases le_total t θ with htθ | hθt
  · rw [oneKnotSpline_of_mem_left ⟨ht.1, htθ⟩]
    have hle : a₁ * t + (a₀ - a₁ * c) ≤ (a₁ + a₂) * t + (a₀ - a₁ * c - a₂ * θ) := by
      nlinarith [ha₂, htθ]
    rw [min_eq_left hle]; ring
  · rw [oneKnotSpline_of_mem_right hθ.1 ⟨hθt, ht.2⟩]
    have hle : (a₁ + a₂) * t + (a₀ - a₁ * c - a₂ * θ) ≤ a₁ * t + (a₀ - a₁ * c) := by
      nlinarith [ha₂, hθt]
    rw [min_eq_right hle]; ring

private lemma exists_oneKnotSpline_eqOn_maxTwoAffine_of_lt {c d a₁ b₁ a₂ b₂ : ℝ} (hcd : c ≤ d)
    (ha : a₁ < a₂) :
    ∃ (a₀ α₁ α₂ : ℝ), ∃ θ ∈ Set.Icc c d,
      Set.EqOn (maxTwoAffine a₁ b₁ a₂ b₂) (oneKnotSpline c a₀ α₁ α₂ θ) (Set.Icc c d) := by
  have hpos : 0 < a₂ - a₁ := sub_pos.mpr ha
  set x₀ : ℝ := (b₁ - b₂) / (a₂ - a₁)
  have hcross : ∀ t : ℝ, (a₂ * t + b₂) - (a₁ * t + b₁) = (a₂ - a₁) * (t - x₀) := by
    intro t; dsimp [x₀]; field_simp [hpos.ne']; ring
  rcases lt_trichotomy x₀ c with hxc | rfl | hcx
  · refine ⟨a₂ * c + b₂, a₂, 0, c, ⟨le_rfl, hcd⟩, fun t ht ↦ ?_⟩
    have hge : a₁ * t + b₁ ≤ a₂ * t + b₂ := by
      have htx : 0 ≤ t - x₀ := by linarith [ht.1]
      have hprod : 0 ≤ (a₂ - a₁) * (t - x₀) := mul_nonneg hpos.le htx
      linarith [hcross t]
    rw [maxTwoAffine_def, max_eq_right hge, oneKnotSpline_def,
      FreeKnotSpline.relu_of_nonneg (sub_nonneg.mpr ht.1), zero_mul, add_zero]; ring
  · refine ⟨a₂ * x₀ + b₂, a₂, 0, x₀, ⟨le_rfl, hcd⟩, fun t ht ↦ ?_⟩
    have hge : a₁ * t + b₁ ≤ a₂ * t + b₂ := by
      have hprod : 0 ≤ (a₂ - a₁) * (t - x₀) := mul_nonneg hpos.le (sub_nonneg.mpr ht.1)
      linarith [hcross t]
    rw [maxTwoAffine_def, max_eq_right hge, oneKnotSpline_def,
      FreeKnotSpline.relu_of_nonneg (sub_nonneg.mpr ht.1), zero_mul, add_zero]; ring
  · rcases le_or_gt x₀ d with hxd | hdx
    · refine ⟨a₁ * c + b₁, a₁, a₂ - a₁, x₀, ⟨hcx.le, hxd⟩, fun t ht ↦ ?_⟩
      have heq := (oneKnotSpline_eqOn_maxTwoAffine_of_nonneg (a₀ := a₁ * c + b₁) (a₁ := a₁)
        hpos.le ⟨hcx.le, hxd⟩ ht).symm
      refine Eq.trans ?_ heq
      rw [maxTwoAffine_def, maxTwoAffine_def]
      congr 1
      · ring
      · have hx₀ : (a₂ - a₁) * x₀ = b₁ - b₂ := mul_div_cancel₀ _ hpos.ne'
        linarith [show (a₁ + (a₂ - a₁)) * t = a₂ * t by ring]
    · refine ⟨a₁ * c + b₁, a₁, 0, c, ⟨le_rfl, hcd⟩, fun t ht ↦ ?_⟩
      have hle : a₂ * t + b₂ ≤ a₁ * t + b₁ := by
        have htx : t - x₀ ≤ 0 := by linarith [ht.2]
        have hprod : (a₂ - a₁) * (t - x₀) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hpos.le htx
        linarith [hcross t]
      rw [maxTwoAffine_def, max_eq_left hle, oneKnotSpline_def,
        FreeKnotSpline.relu_of_nonneg (sub_nonneg.mpr ht.1), zero_mul, add_zero]; ring

/-- Every `maxTwoAffine a₁ b₁ a₂ b₂` agrees on a nonempty interval `Set.Icc c d` (`c ≤ d`) with
`oneKnotSpline c a₀ α₁ α₂ θ` for some `(a₀, α₁, α₂)` and internal knot `θ ∈ Set.Icc c d`. -/
theorem exists_oneKnotSpline_eqOn_maxTwoAffine {c d : ℝ} (hcd : c ≤ d) (a₁ b₁ a₂ b₂ : ℝ) :
    ∃ (a₀ α₁ α₂ : ℝ), ∃ θ ∈ Set.Icc c d,
      Set.EqOn (maxTwoAffine a₁ b₁ a₂ b₂) (oneKnotSpline c a₀ α₁ α₂ θ) (Set.Icc c d) := by
  rcases lt_trichotomy a₁ a₂ with ha | rfl | ha
  · exact exists_oneKnotSpline_eqOn_maxTwoAffine_of_lt hcd ha
  · refine ⟨a₁ * c + max b₁ b₂, a₁, 0, c, ⟨le_rfl, hcd⟩, fun t ht ↦ ?_⟩
    rw [maxTwoAffine_def, oneKnotSpline_def,
      FreeKnotSpline.relu_of_nonneg (sub_nonneg.mpr ht.1), zero_mul, add_zero]
    rcases le_total b₁ b₂ with hb | hb
    · rw [max_eq_right hb, max_eq_right (by linarith : a₁ * t + b₁ ≤ a₁ * t + b₂)]; ring
    · rw [max_eq_left hb, max_eq_left (by linarith : a₁ * t + b₂ ≤ a₁ * t + b₁)]; ring
  · obtain ⟨a₀, α₁, α₂, θ, hθ, heq⟩ := exists_oneKnotSpline_eqOn_maxTwoAffine_of_lt hcd ha
    exact ⟨a₀, α₁, α₂, θ, hθ, fun t ht ↦ (maxTwoAffine_comm a₁ b₁ a₂ b₂ t).trans (heq ht)⟩

private lemma neg_oneKnotSpline (c a₀ a₁ a₂ θ t : ℝ) :
    -oneKnotSpline c a₀ a₁ a₂ θ t = oneKnotSpline c (-a₀) (-a₁) (-a₂) θ t := by
  simp only [oneKnotSpline_def]; ring

/-- Every `minTwoAffine a₁ b₁ a₂ b₂` agrees on a nonempty interval `Set.Icc c d` (`c ≤ d`) with
`oneKnotSpline c a₀ α₁ α₂ θ` for some `(a₀, α₁, α₂)` and internal knot `θ ∈ Set.Icc c d`. -/
theorem exists_oneKnotSpline_eqOn_minTwoAffine {c d : ℝ} (hcd : c ≤ d) (a₁ b₁ a₂ b₂ : ℝ) :
    ∃ (a₀ α₁ α₂ : ℝ), ∃ θ ∈ Set.Icc c d,
      Set.EqOn (minTwoAffine a₁ b₁ a₂ b₂) (oneKnotSpline c a₀ α₁ α₂ θ) (Set.Icc c d) := by
  obtain ⟨a₀, α₁, α₂, θ, hθ, heq⟩ :=
    exists_oneKnotSpline_eqOn_maxTwoAffine hcd (-a₁) (-b₁) (-a₂) (-b₂)
  refine ⟨-a₀, -α₁, -α₂, θ, hθ, fun t ht ↦ ?_⟩
  rw [minTwoAffine_eq_neg_maxTwoAffine, heq ht, neg_oneKnotSpline]

/-- **Max/min two-affine characterization of one-knot splines**: for `c ≤ d`, a function
`s : ℝ → ℝ` agrees on `Set.Icc c d` with a one-knot linear spline `oneKnotSpline c a₀ a₁ a₂ θ`
(`θ ∈ Set.Icc c d`) if and only if `s` agrees on `Set.Icc c d` with either the maximum or the
minimum of two affine functions. -/
theorem exists_oneKnotSpline_eqOn_iff_maxTwoAffine_or_minTwoAffine {c d : ℝ} (hcd : c ≤ d)
    (s : ℝ → ℝ) :
    (∃ a₀ a₁ a₂ : ℝ, ∃ θ ∈ Set.Icc c d, Set.EqOn s (oneKnotSpline c a₀ a₁ a₂ θ) (Set.Icc c d)) ↔
      (∃ a₁ b₁ a₂ b₂ : ℝ, Set.EqOn s (maxTwoAffine a₁ b₁ a₂ b₂) (Set.Icc c d)) ∨
        (∃ a₁ b₁ a₂ b₂ : ℝ, Set.EqOn s (minTwoAffine a₁ b₁ a₂ b₂) (Set.Icc c d)) := by
  constructor
  · rintro ⟨a₀, a₁, a₂, θ, hθ, hs⟩
    rcases le_total 0 a₂ with ha₂ | ha₂
    · exact Or.inl ⟨a₁, a₀ - a₁ * c, a₁ + a₂, a₀ - a₁ * c - a₂ * θ,
        hs.trans (oneKnotSpline_eqOn_maxTwoAffine_of_nonneg ha₂ hθ)⟩
    · exact Or.inr ⟨a₁, a₀ - a₁ * c, a₁ + a₂, a₀ - a₁ * c - a₂ * θ,
        hs.trans (oneKnotSpline_eqOn_minTwoAffine_of_nonpos ha₂ hθ)⟩
  · rintro (⟨a₁, b₁, a₂, b₂, hs⟩ | ⟨a₁, b₁, a₂, b₂, hs⟩)
    · obtain ⟨a₀, α₁, α₂, θ, hθ, heq⟩ := exists_oneKnotSpline_eqOn_maxTwoAffine hcd a₁ b₁ a₂ b₂
      exact ⟨a₀, α₁, α₂, θ, hθ, hs.trans heq⟩
    · obtain ⟨a₀, α₁, α₂, θ, hθ, heq⟩ := exists_oneKnotSpline_eqOn_minTwoAffine hcd a₁ b₁ a₂ b₂
      exact ⟨a₀, α₁, α₂, θ, hθ, hs.trans heq⟩

/-- Best continuous Chebyshev approximation error of `f : C(Set.Icc c d, ℝ)` over maxima of two
affine functions `maxTwoAffineMap c d a₁ b₁ a₂ b₂`. -/
noncomputable def bestMaxAffineError (c d : ℝ) (f : C(Set.Icc c d, ℝ)) : ℝ :=
  sInf {e : ℝ | ∃ a₁ b₁ a₂ b₂ : ℝ, e = ‖maxTwoAffineMap c d a₁ b₁ a₂ b₂ - f‖}

/-- Definitional unfolding of `bestMaxAffineError`. -/
theorem bestMaxAffineError_def (c d : ℝ) (f : C(Set.Icc c d, ℝ)) :
    bestMaxAffineError c d f =
      sInf {e : ℝ | ∃ a₁ b₁ a₂ b₂ : ℝ, e = ‖maxTwoAffineMap c d a₁ b₁ a₂ b₂ - f‖} := by rfl

/-- `bestMaxAffineError c d f` is globally nonnegative. -/
theorem bestMaxAffineError_nonneg (c d : ℝ) (f : C(Set.Icc c d, ℝ)) :
    0 ≤ bestMaxAffineError c d f :=
  Real.sInf_nonneg (by rintro _ ⟨_, _, _, _, rfl⟩; exact norm_nonneg _)

/-- Upper bound on `bestMaxAffineError` from any two-affine parameters `(a₁, b₁, a₂, b₂)`. -/
theorem bestMaxAffineError_le (c d : ℝ) (f : C(Set.Icc c d, ℝ)) (a₁ b₁ a₂ b₂ : ℝ) :
    bestMaxAffineError c d f ≤ ‖maxTwoAffineMap c d a₁ b₁ a₂ b₂ - f‖ :=
  csInf_le ⟨0, by rintro _ ⟨_, _, _, _, rfl⟩; exact norm_nonneg _⟩ ⟨a₁, b₁, a₂, b₂, rfl⟩

/-- Best continuous Chebyshev approximation error of `f : C(Set.Icc c d, ℝ)` over minima of two
affine functions `minTwoAffineMap c d a₁ b₁ a₂ b₂`. -/
noncomputable def bestMinAffineError (c d : ℝ) (f : C(Set.Icc c d, ℝ)) : ℝ :=
  sInf {e : ℝ | ∃ a₁ b₁ a₂ b₂ : ℝ, e = ‖minTwoAffineMap c d a₁ b₁ a₂ b₂ - f‖}

/-- Definitional unfolding of `bestMinAffineError`. -/
theorem bestMinAffineError_def (c d : ℝ) (f : C(Set.Icc c d, ℝ)) :
    bestMinAffineError c d f =
      sInf {e : ℝ | ∃ a₁ b₁ a₂ b₂ : ℝ, e = ‖minTwoAffineMap c d a₁ b₁ a₂ b₂ - f‖} := by rfl

/-- `bestMinAffineError c d f` is globally nonnegative. -/
theorem bestMinAffineError_nonneg (c d : ℝ) (f : C(Set.Icc c d, ℝ)) :
    0 ≤ bestMinAffineError c d f :=
  Real.sInf_nonneg (by rintro _ ⟨_, _, _, _, rfl⟩; exact norm_nonneg _)

/-- Upper bound on `bestMinAffineError` from any two-affine parameters `(a₁, b₁, a₂, b₂)`. -/
theorem bestMinAffineError_le (c d : ℝ) (f : C(Set.Icc c d, ℝ)) (a₁ b₁ a₂ b₂ : ℝ) :
    bestMinAffineError c d f ≤ ‖minTwoAffineMap c d a₁ b₁ a₂ b₂ - f‖ :=
  csInf_le ⟨0, by rintro _ ⟨_, _, _, _, rfl⟩; exact norm_nonneg _⟩ ⟨a₁, b₁, a₂, b₂, rfl⟩

private lemma csInf_union_eq_min {S₁ S₂ : Set ℝ} (hne₁ : S₁.Nonempty) (hbdd₁ : BddBelow S₁)
    (hne₂ : S₂.Nonempty) (hbdd₂ : BddBelow S₂) :
    sInf (S₁ ∪ S₂) = min (sInf S₁) (sInf S₂) := by
  rcases hbdd₁ with ⟨m₁, hm₁⟩
  rcases hbdd₂ with ⟨m₂, hm₂⟩
  have hbdd : BddBelow (S₁ ∪ S₂) :=
    ⟨min m₁ m₂, by rintro x (hx | hx); exacts [(min_le_left _ _).trans (hm₁ hx),
      (min_le_right _ _).trans (hm₂ hx)]⟩
  refine le_antisymm ?_ (le_csInf (hne₁.mono Set.subset_union_left) fun x hx ↦ ?_)
  · exact le_min (le_csInf hne₁ fun x hx ↦ csInf_le hbdd (Or.inl hx))
      (le_csInf hne₂ fun x hx ↦ csInf_le hbdd (Or.inr hx))
  · rcases hx with hx | hx
    · exact (min_le_left _ _).trans (csInf_le ⟨m₁, hm₁⟩ hx)
    · exact (min_le_right _ _).trans (csInf_le ⟨m₂, hm₂⟩ hx)

/-- **Continuous minimax decomposition**: for `c ≤ d`, `bestOneKnotError c d f` equals the minimum
of `bestMaxAffineError c d f` and `bestMinAffineError c d f`. -/
theorem bestOneKnotError_eq_min_max_min {c d : ℝ} (hcd : c ≤ d) (f : C(Set.Icc c d, ℝ)) :
    bestOneKnotError c d f = min (bestMaxAffineError c d f) (bestMinAffineError c d f) := by
  set S := {e : ℝ | ∃ a₀ a₁ a₂ : ℝ, ∃ θ ∈ Set.Icc c d, e = ‖oneKnotSplineMap c d a₀ a₁ a₂ θ - f‖}
  set S₁ := {e : ℝ | ∃ a₁ b₁ a₂ b₂ : ℝ, e = ‖maxTwoAffineMap c d a₁ b₁ a₂ b₂ - f‖}
  set S₂ := {e : ℝ | ∃ a₁ b₁ a₂ b₂ : ℝ, e = ‖minTwoAffineMap c d a₁ b₁ a₂ b₂ - f‖}
  have hS : S = S₁ ∪ S₂ := by
    ext e; constructor
    · rintro ⟨a₀, a₁, a₂, θ, hθ, rfl⟩
      rcases le_total 0 a₂ with ha₂ | ha₂
      · refine Or.inl ⟨a₁, a₀ - a₁ * c, a₁ + a₂, a₀ - a₁ * c - a₂ * θ, ?_⟩
        congr 2; ext t
        simpa [oneKnotSplineMap_apply, maxTwoAffineMap_apply] using
          oneKnotSpline_eqOn_maxTwoAffine_of_nonneg (a₀ := a₀) (a₁ := a₁) ha₂ hθ t.2
      · refine Or.inr ⟨a₁, a₀ - a₁ * c, a₁ + a₂, a₀ - a₁ * c - a₂ * θ, ?_⟩
        congr 2; ext t
        simpa [oneKnotSplineMap_apply, minTwoAffineMap_apply] using
          oneKnotSpline_eqOn_minTwoAffine_of_nonpos (a₀ := a₀) (a₁ := a₁) ha₂ hθ t.2
    · rintro (⟨a₁, b₁, a₂, b₂, rfl⟩ | ⟨a₁, b₁, a₂, b₂, rfl⟩)
      · obtain ⟨a₀, α₁, α₂, θ, hθ, heq⟩ := exists_oneKnotSpline_eqOn_maxTwoAffine hcd a₁ b₁ a₂ b₂
        refine ⟨a₀, α₁, α₂, θ, hθ, ?_⟩; congr 2; ext t
        simpa [oneKnotSplineMap_apply, maxTwoAffineMap_apply] using heq t.2
      · obtain ⟨a₀, α₁, α₂, θ, hθ, heq⟩ := exists_oneKnotSpline_eqOn_minTwoAffine hcd a₁ b₁ a₂ b₂
        refine ⟨a₀, α₁, α₂, θ, hθ, ?_⟩; congr 2; ext t
        simpa [oneKnotSplineMap_apply, minTwoAffineMap_apply] using heq t.2
  rw [bestOneKnotError_def, bestMaxAffineError_def, bestMinAffineError_def]
  change sInf S = min (sInf S₁) (sInf S₂)
  rw [hS]
  exact csInf_union_eq_min ⟨_, 0, 0, 0, 0, rfl⟩ ⟨0, by rintro _ ⟨_, _, _, _, rfl⟩; positivity⟩
    ⟨_, 0, 0, 0, 0, rfl⟩ ⟨0, by rintro _ ⟨_, _, _, _, rfl⟩; positivity⟩

/-- Best discretised Chebyshev approximation error of `f : ℝ → ℝ` on grid `t : Fin N → ℝ` over
maxima of two affine functions `maxTwoAffine a₁ b₁ a₂ b₂`. -/
noncomputable def bestDiscreteMaxAffineError {N : ℕ} (hN : 0 < N) (t : Fin N → ℝ)
    (f : ℝ → ℝ) : ℝ :=
  sInf {e : ℝ | ∃ a₁ b₁ a₂ b₂ : ℝ, e = discreteChebyshevDev hN t (maxTwoAffine a₁ b₁ a₂ b₂) f}

/-- Definitional unfolding of `bestDiscreteMaxAffineError`. -/
theorem bestDiscreteMaxAffineError_def {N : ℕ} (hN : 0 < N) (t : Fin N → ℝ) (f : ℝ → ℝ) :
    bestDiscreteMaxAffineError hN t f = sInf {e : ℝ | ∃ a₁ b₁ a₂ b₂ : ℝ,
      e = discreteChebyshevDev hN t (maxTwoAffine a₁ b₁ a₂ b₂) f} := by rfl

/-- `bestDiscreteMaxAffineError` is globally nonnegative. -/
theorem bestDiscreteMaxAffineError_nonneg {N : ℕ} (hN : 0 < N) (t : Fin N → ℝ) (f : ℝ → ℝ) :
    0 ≤ bestDiscreteMaxAffineError hN t f :=
  Real.sInf_nonneg (by rintro _ ⟨_, _, _, _, rfl⟩; exact discreteChebyshevDev_nonneg _ _ _ _)

/-- Upper bound on `bestDiscreteMaxAffineError` from any parameters `(a₁, b₁, a₂, b₂)`. -/
theorem bestDiscreteMaxAffineError_le {N : ℕ} (hN : 0 < N) (t : Fin N → ℝ) (f : ℝ → ℝ)
    (a₁ b₁ a₂ b₂ : ℝ) :
    bestDiscreteMaxAffineError hN t f ≤ discreteChebyshevDev hN t (maxTwoAffine a₁ b₁ a₂ b₂) f :=
  csInf_le ⟨0, by rintro _ ⟨_, _, _, _, rfl⟩; exact discreteChebyshevDev_nonneg _ _ _ _⟩
    ⟨a₁, b₁, a₂, b₂, rfl⟩

/-- Greatest-lower-bound characterization of `bestDiscreteMaxAffineError`. -/
theorem le_bestDiscreteMaxAffineError_iff {N : ℕ} (hN : 0 < N) (t : Fin N → ℝ) (f : ℝ → ℝ)
    {b : ℝ} :
    b ≤ bestDiscreteMaxAffineError hN t f ↔
      ∀ a₁ b₁ a₂ b₂ : ℝ, b ≤ discreteChebyshevDev hN t (maxTwoAffine a₁ b₁ a₂ b₂) f := by
  refine ⟨fun hb a₁ b₁ a₂ b₂ ↦ hb.trans (bestDiscreteMaxAffineError_le hN t f a₁ b₁ a₂ b₂),
    fun h ↦ le_csInf ⟨_, 0, 0, 0, 0, rfl⟩ ?_⟩
  rintro _ ⟨a₁, b₁, a₂, b₂, rfl⟩; exact h a₁ b₁ a₂ b₂

/-- Best discretised Chebyshev approximation error of `f : ℝ → ℝ` on grid `t : Fin N → ℝ` over
minima of two affine functions `minTwoAffine a₁ b₁ a₂ b₂`. -/
noncomputable def bestDiscreteMinAffineError {N : ℕ} (hN : 0 < N) (t : Fin N → ℝ)
    (f : ℝ → ℝ) : ℝ :=
  sInf {e : ℝ | ∃ a₁ b₁ a₂ b₂ : ℝ, e = discreteChebyshevDev hN t (minTwoAffine a₁ b₁ a₂ b₂) f}

/-- Definitional unfolding of `bestDiscreteMinAffineError`. -/
theorem bestDiscreteMinAffineError_def {N : ℕ} (hN : 0 < N) (t : Fin N → ℝ) (f : ℝ → ℝ) :
    bestDiscreteMinAffineError hN t f = sInf {e : ℝ | ∃ a₁ b₁ a₂ b₂ : ℝ,
      e = discreteChebyshevDev hN t (minTwoAffine a₁ b₁ a₂ b₂) f} := by rfl

/-- `bestDiscreteMinAffineError` is globally nonnegative. -/
theorem bestDiscreteMinAffineError_nonneg {N : ℕ} (hN : 0 < N) (t : Fin N → ℝ) (f : ℝ → ℝ) :
    0 ≤ bestDiscreteMinAffineError hN t f :=
  Real.sInf_nonneg (by rintro _ ⟨_, _, _, _, rfl⟩; exact discreteChebyshevDev_nonneg _ _ _ _)

/-- Upper bound on `bestDiscreteMinAffineError` from any parameters `(a₁, b₁, a₂, b₂)`. -/
theorem bestDiscreteMinAffineError_le {N : ℕ} (hN : 0 < N) (t : Fin N → ℝ) (f : ℝ → ℝ)
    (a₁ b₁ a₂ b₂ : ℝ) :
    bestDiscreteMinAffineError hN t f ≤ discreteChebyshevDev hN t (minTwoAffine a₁ b₁ a₂ b₂) f :=
  csInf_le ⟨0, by rintro _ ⟨_, _, _, _, rfl⟩; exact discreteChebyshevDev_nonneg _ _ _ _⟩
    ⟨a₁, b₁, a₂, b₂, rfl⟩

/-- Greatest-lower-bound characterization of `bestDiscreteMinAffineError`. -/
theorem le_bestDiscreteMinAffineError_iff {N : ℕ} (hN : 0 < N) (t : Fin N → ℝ) (f : ℝ → ℝ)
    {b : ℝ} :
    b ≤ bestDiscreteMinAffineError hN t f ↔
      ∀ a₁ b₁ a₂ b₂ : ℝ, b ≤ discreteChebyshevDev hN t (minTwoAffine a₁ b₁ a₂ b₂) f := by
  refine ⟨fun hb a₁ b₁ a₂ b₂ ↦ hb.trans (bestDiscreteMinAffineError_le hN t f a₁ b₁ a₂ b₂),
    fun h ↦ le_csInf ⟨_, 0, 0, 0, 0, rfl⟩ ?_⟩
  rintro _ ⟨a₁, b₁, a₂, b₂, rfl⟩; exact h a₁ b₁ a₂ b₂

private lemma discreteChebyshevDev_congr_grid {N : ℕ} (hN : 0 < N) (t : Fin N → ℝ)
    {g₁ g₂ : ℝ → ℝ} (hg : ∀ i : Fin N, g₁ (t i) = g₂ (t i)) (f : ℝ → ℝ) :
    discreteChebyshevDev hN t g₁ f = discreteChebyshevDev hN t g₂ f := by
  simp only [discreteChebyshevDev_def]
  exact Finset.sup'_congr ⟨⟨0, hN⟩, Finset.mem_univ _⟩ rfl fun i _ ↦ by rw [hg i]

private lemma discreteChebyshevDev_neg_left {N : ℕ} (hN : 0 < N) (t : Fin N → ℝ) (g f : ℝ → ℝ) :
    discreteChebyshevDev hN t (fun x ↦ -g x) f = discreteChebyshevDev hN t g (-f) := by
  simp only [discreteChebyshevDev_def, Pi.neg_apply]
  refine Finset.sup'_congr ⟨⟨0, hN⟩, Finset.mem_univ _⟩ rfl fun i _ ↦ ?_
  rw [show -g (t i) - f (t i) = -(g (t i) - -f (t i)) by ring, abs_neg]

/-- Sign-reflection duality between `bestDiscreteMinAffineError` on `f` and
`bestDiscreteMaxAffineError` on `-f`. -/
theorem bestDiscreteMinAffineError_eq_bestDiscreteMaxAffineError_neg {N : ℕ} (hN : 0 < N)
    (t : Fin N → ℝ) (f : ℝ → ℝ) :
    bestDiscreteMinAffineError hN t f = bestDiscreteMaxAffineError hN t (-f) := by
  rw [bestDiscreteMinAffineError_def, bestDiscreteMaxAffineError_def]
  congr 1; ext e; constructor
  · rintro ⟨a₁, b₁, a₂, b₂, rfl⟩
    refine ⟨-a₁, -b₁, -a₂, -b₂, ?_⟩
    rw [discreteChebyshevDev_congr_grid (g₂ := fun x ↦ -maxTwoAffine (-a₁) (-b₁) (-a₂) (-b₂) x)
      hN t (fun i ↦ minTwoAffine_eq_neg_maxTwoAffine a₁ b₁ a₂ b₂ (t i)) f,
      discreteChebyshevDev_neg_left]
  · rintro ⟨a₁, b₁, a₂, b₂, rfl⟩
    refine ⟨-a₁, -b₁, -a₂, -b₂, ?_⟩
    rw [discreteChebyshevDev_congr_grid (g₂ := fun x ↦ -maxTwoAffine a₁ b₁ a₂ b₂ x) hN t (fun i ↦ by
      simpa using minTwoAffine_eq_neg_maxTwoAffine (-a₁) (-b₁) (-a₂) (-b₂) (t i)) f,
      discreteChebyshevDev_neg_left]

/-- **Discretised minimax decomposition**: for `c ≤ d`, `0 < N`, and a grid `t : Fin N → ℝ` inside
`Set.Icc c d`, `bestDiscreteOneKnotError c d hN t f` equals the minimum of
`bestDiscreteMaxAffineError hN t f` and `bestDiscreteMinAffineError hN t f`. -/
theorem bestDiscreteOneKnotError_eq_min_max_min {c d : ℝ} (hcd : c ≤ d) {N : ℕ} (hN : 0 < N)
    {t : Fin N → ℝ} (ht : ∀ i : Fin N, t i ∈ Set.Icc c d) (f : ℝ → ℝ) :
    bestDiscreteOneKnotError c d hN t f =
      min (bestDiscreteMaxAffineError hN t f) (bestDiscreteMinAffineError hN t f) := by
  set S := {e : ℝ | ∃ a₀ a₁ a₂ : ℝ, ∃ θ ∈ Set.Icc c d,
    e = discreteChebyshevDev hN t (oneKnotSpline c a₀ a₁ a₂ θ) f}
  set S₁ := {e : ℝ | ∃ a₁ b₁ a₂ b₂ : ℝ,
    e = discreteChebyshevDev hN t (maxTwoAffine a₁ b₁ a₂ b₂) f}
  set S₂ := {e : ℝ | ∃ a₁ b₁ a₂ b₂ : ℝ,
    e = discreteChebyshevDev hN t (minTwoAffine a₁ b₁ a₂ b₂) f}
  have hS : S = S₁ ∪ S₂ := by
    ext e; constructor
    · rintro ⟨a₀, a₁, a₂, θ, hθ, rfl⟩
      rcases le_total 0 a₂ with ha₂ | ha₂
      · exact Or.inl ⟨a₁, a₀ - a₁ * c, a₁ + a₂, a₀ - a₁ * c - a₂ * θ,
          discreteChebyshevDev_congr_grid hN t (fun i ↦
            oneKnotSpline_eqOn_maxTwoAffine_of_nonneg (a₀ := a₀) (a₁ := a₁) ha₂ hθ (ht i)) f⟩
      · exact Or.inr ⟨a₁, a₀ - a₁ * c, a₁ + a₂, a₀ - a₁ * c - a₂ * θ,
          discreteChebyshevDev_congr_grid hN t (fun i ↦
            oneKnotSpline_eqOn_minTwoAffine_of_nonpos (a₀ := a₀) (a₁ := a₁) ha₂ hθ (ht i)) f⟩
    · rintro (⟨a₁, b₁, a₂, b₂, rfl⟩ | ⟨a₁, b₁, a₂, b₂, rfl⟩)
      · obtain ⟨a₀, α₁, α₂, θ, hθ, heq⟩ := exists_oneKnotSpline_eqOn_maxTwoAffine hcd a₁ b₁ a₂ b₂
        exact ⟨a₀, α₁, α₂, θ, hθ, discreteChebyshevDev_congr_grid hN t (fun i ↦ heq (ht i)) f⟩
      · obtain ⟨a₀, α₁, α₂, θ, hθ, heq⟩ := exists_oneKnotSpline_eqOn_minTwoAffine hcd a₁ b₁ a₂ b₂
        exact ⟨a₀, α₁, α₂, θ, hθ, discreteChebyshevDev_congr_grid hN t (fun i ↦ heq (ht i)) f⟩
  rw [bestDiscreteOneKnotError_def, bestDiscreteMaxAffineError_def, bestDiscreteMinAffineError_def]
  change sInf S = min (sInf S₁) (sInf S₂)
  rw [hS]
  have hbdd₁ : BddBelow S₁ :=
    ⟨0, by rintro _ ⟨_, _, _, _, rfl⟩; exact discreteChebyshevDev_nonneg _ _ _ _⟩
  have hbdd₂ : BddBelow S₂ :=
    ⟨0, by rintro _ ⟨_, _, _, _, rfl⟩; exact discreteChebyshevDev_nonneg _ _ _ _⟩
  exact csInf_union_eq_min ⟨_, 0, 0, 0, 0, rfl⟩ hbdd₁ ⟨_, 0, 0, 0, 0, rfl⟩ hbdd₂

/-! ### 2. Maximum Mixed-Integer Linear Programming Problem -/

/-- Feasibility of `(a₁, b₁, a₂, b₂, z, cVar, zBin)` for the Big-`M` mixed-integer linear
programming formulation of the maximum-of-two-affine Chebyshev approximation problem on grid
`t : Fin N → ℝ`: two Chebyshev residual bounds, two affine lower bounds on `cVar`, two Big-`M`
reverse bounds switched by `zBin`, and binary integrality of `zBin`. -/
def IsMaxMILPFeasible {N : ℕ} (t : Fin N → ℝ) (f : ℝ → ℝ) (M a₁ b₁ a₂ b₂ z : ℝ)
    (cVar zBin : Fin N → ℝ) : Prop :=
  (∀ i, f (t i) - cVar i ≤ z) ∧
  (∀ i, cVar i - f (t i) ≤ z) ∧
  (∀ i, a₁ * t i + b₁ ≤ cVar i) ∧
  (∀ i, a₂ * t i + b₂ ≤ cVar i) ∧
  (∀ i, cVar i - (a₁ * t i + b₁) ≤ M * zBin i) ∧
  (∀ i, cVar i - (a₂ * t i + b₂) ≤ M * (1 - zBin i)) ∧
  (∀ i, Optimization.IsBinary (zBin i))

/-- Definitional unfolding of `IsMaxMILPFeasible`. -/
theorem isMaxMILPFeasible_def {N : ℕ} (t : Fin N → ℝ) (f : ℝ → ℝ) (M a₁ b₁ a₂ b₂ z : ℝ)
    (cVar zBin : Fin N → ℝ) :
    IsMaxMILPFeasible t f M a₁ b₁ a₂ b₂ z cVar zBin =
      ((∀ i, f (t i) - cVar i ≤ z) ∧
       (∀ i, cVar i - f (t i) ≤ z) ∧
       (∀ i, a₁ * t i + b₁ ≤ cVar i) ∧
       (∀ i, a₂ * t i + b₂ ≤ cVar i) ∧
       (∀ i, cVar i - (a₁ * t i + b₁) ≤ M * zBin i) ∧
       (∀ i, cVar i - (a₂ * t i + b₂) ≤ M * (1 - zBin i)) ∧
       (∀ i, Optimization.IsBinary (zBin i))) := by rfl

/-- Conjunctive characterization of `IsMaxMILPFeasible`. -/
@[simp, grind =]
theorem isMaxMILPFeasible_iff {N : ℕ} {t : Fin N → ℝ} {f : ℝ → ℝ} {M a₁ b₁ a₂ b₂ z : ℝ}
    {cVar zBin : Fin N → ℝ} :
    IsMaxMILPFeasible t f M a₁ b₁ a₂ b₂ z cVar zBin ↔
      (∀ i, f (t i) - cVar i ≤ z) ∧
      (∀ i, cVar i - f (t i) ≤ z) ∧
      (∀ i, a₁ * t i + b₁ ≤ cVar i) ∧
      (∀ i, a₂ * t i + b₂ ≤ cVar i) ∧
      (∀ i, cVar i - (a₁ * t i + b₁) ≤ M * zBin i) ∧
      (∀ i, cVar i - (a₂ * t i + b₂) ≤ M * (1 - zBin i)) ∧
      (∀ i, Optimization.IsBinary (zBin i)) := by rfl

/-- Monotonicity of `IsMaxMILPFeasible` under enlarging the Big-`M` parameter (`M ≤ M'`). -/
theorem IsMaxMILPFeasible.mono_bigM {N : ℕ} {t : Fin N → ℝ} {f : ℝ → ℝ} {M M' a₁ b₁ a₂ b₂ z : ℝ}
    {cVar zBin : Fin N → ℝ} (h : IsMaxMILPFeasible t f M a₁ b₁ a₂ b₂ z cVar zBin)
    (hMM' : M ≤ M') :
    IsMaxMILPFeasible t f M' a₁ b₁ a₂ b₂ z cVar zBin := by
  rcases h with ⟨hd1, hd2, hl1, hl2, hu1, hu2, hbin⟩
  refine ⟨hd1, hd2, hl1, hl2, fun i ↦ (hu1 i).trans ?_, fun i ↦ (hu2 i).trans ?_, hbin⟩
  · exact mul_le_mul_of_nonneg_right hMM' (hbin i).nonneg
  · exact mul_le_mul_of_nonneg_right hMM' (sub_nonneg.mpr (hbin i).le_one)

/-- **Exact auxiliary-variable soundness for the maximum MILP**: every feasible point of
`IsMaxMILPFeasible` forces `cVar i = maxTwoAffine a₁ b₁ a₂ b₂ (t i)` at every grid point `i`. -/
theorem IsMaxMILPFeasible.cVar_eq_maxTwoAffine {N : ℕ} {t : Fin N → ℝ} {f : ℝ → ℝ}
    {M a₁ b₁ a₂ b₂ z : ℝ} {cVar zBin : Fin N → ℝ}
    (h : IsMaxMILPFeasible t f M a₁ b₁ a₂ b₂ z cVar zBin) (i : Fin N) :
    cVar i = maxTwoAffine a₁ b₁ a₂ b₂ (t i) := by
  rcases h with ⟨-, -, hl1, hl2, hu1, hu2, hbin⟩
  rw [maxTwoAffine_def]
  refine le_antisymm ?_ (max_le (hl1 i) (hl2 i))
  rcases hbin i with hz0 | hz1
  · have hle : cVar i ≤ a₁ * t i + b₁ := by have := hu1 i; rw [hz0, mul_zero] at this; linarith
    exact hle.trans (le_max_left _ _)
  · have hle : cVar i ≤ a₂ * t i + b₂ := by
      have := hu2 i; rw [hz1, sub_self, mul_zero] at this; linarith
    exact hle.trans (le_max_right _ _)

/-- Feasibility of `IsMaxMILPFeasible` forces `|(a₁ * t i + b₁) - (a₂ * t i + b₂)| ≤ M` at every
grid index `i`. -/
theorem IsMaxMILPFeasible.abs_piece_diff_le {N : ℕ} {t : Fin N → ℝ} {f : ℝ → ℝ}
    {M a₁ b₁ a₂ b₂ z : ℝ} {cVar zBin : Fin N → ℝ}
    (h : IsMaxMILPFeasible t f M a₁ b₁ a₂ b₂ z cVar zBin) (i : Fin N) :
    |(a₁ * t i + b₁) - (a₂ * t i + b₂)| ≤ M := by
  have hc := h.cVar_eq_maxTwoAffine i
  rcases h with ⟨-, -, hl1, hl2, hu1, hu2, hbin⟩
  rcases hbin i with hz0 | hz1
  · have hc_eq : cVar i = a₁ * t i + b₁ := by
      have := hu1 i; rw [hz0, mul_zero] at this; linarith [hl1 i]
    have hdiff_nonneg : 0 ≤ (a₁ * t i + b₁) - (a₂ * t i + b₂) := by linarith [hl2 i, hc_eq]
    have hdiff_le : (a₁ * t i + b₁) - (a₂ * t i + b₂) ≤ M := by
      have := hu2 i; rw [hz0, sub_zero, mul_one, hc_eq] at this; exact this
    rw [abs_of_nonneg hdiff_nonneg]; exact hdiff_le
  · have hc_eq : cVar i = a₂ * t i + b₂ := by
      have := hu2 i; rw [hz1, sub_self, mul_zero] at this; linarith [hl2 i]
    have hdiff_nonpos : (a₁ * t i + b₁) - (a₂ * t i + b₂) ≤ 0 := by linarith [hl1 i, hc_eq]
    have hdiff_le : (a₂ * t i + b₂) - (a₁ * t i + b₁) ≤ M := by
      have := hu1 i; rw [hz1, mul_one, hc_eq] at this; exact this
    rw [abs_of_nonpos hdiff_nonpos]; linarith

/-- Pointwise Chebyshev residual bound `|maxTwoAffine a₁ b₁ a₂ b₂ (t i) - f (t i)| ≤ z` for every
feasible solution of `IsMaxMILPFeasible`. -/
theorem IsMaxMILPFeasible.abs_residual_le {N : ℕ} {t : Fin N → ℝ} {f : ℝ → ℝ}
    {M a₁ b₁ a₂ b₂ z : ℝ} {cVar zBin : Fin N → ℝ}
    (h : IsMaxMILPFeasible t f M a₁ b₁ a₂ b₂ z cVar zBin) (i : Fin N) :
    |maxTwoAffine a₁ b₁ a₂ b₂ (t i) - f (t i)| ≤ z := by
  rw [← h.cVar_eq_maxTwoAffine i, abs_sub_le_iff]
  exact ⟨h.2.1 i, h.1 i⟩

/-- For `0 < N`, any feasible solution of `IsMaxMILPFeasible` satisfies
`discreteChebyshevDev hN t (maxTwoAffine a₁ b₁ a₂ b₂) f ≤ z`. -/
theorem IsMaxMILPFeasible.discreteChebyshevDev_le {N : ℕ} (hN : 0 < N) {t : Fin N → ℝ} {f : ℝ → ℝ}
    {M a₁ b₁ a₂ b₂ z : ℝ} {cVar zBin : Fin N → ℝ}
    (h : IsMaxMILPFeasible t f M a₁ b₁ a₂ b₂ z cVar zBin) :
    discreteChebyshevDev hN t (maxTwoAffine a₁ b₁ a₂ b₂) f ≤ z :=
  (discreteChebyshevDev_le_iff hN t _ f).mpr h.abs_residual_le

/-- For `0 < N`, any feasible solution of `IsMaxMILPFeasible` bounds
`bestDiscreteMaxAffineError hN t f ≤ z`. -/
theorem IsMaxMILPFeasible.bestDiscreteMaxAffineError_le {N : ℕ} (hN : 0 < N) {t : Fin N → ℝ}
    {f : ℝ → ℝ} {M a₁ b₁ a₂ b₂ z : ℝ} {cVar zBin : Fin N → ℝ}
    (h : IsMaxMILPFeasible t f M a₁ b₁ a₂ b₂ z cVar zBin) :
    bestDiscreteMaxAffineError hN t f ≤ z :=
  (_root_.Papers.arxiv_2404_00008.bestDiscreteMaxAffineError_le hN t f a₁ b₁ a₂ b₂).trans
    (h.discreteChebyshevDev_le hN)

/-- **Projection characterization of the maximum MILP**: there exist auxiliary variables `cVar`
and binary indicators `zBin` satisfying `IsMaxMILPFeasible t f M a₁ b₁ a₂ b₂ z cVar zBin` if and
only if `|(a₁ * t i + b₁) - (a₂ * t i + b₂)| ≤ M` and
`|maxTwoAffine a₁ b₁ a₂ b₂ (t i) - f (t i)| ≤ z` hold at every grid point `i`. -/
theorem exists_isMaxMILPFeasible_iff {N : ℕ} (t : Fin N → ℝ) (f : ℝ → ℝ) (M a₁ b₁ a₂ b₂ z : ℝ) :
    (∃ cVar zBin : Fin N → ℝ, IsMaxMILPFeasible t f M a₁ b₁ a₂ b₂ z cVar zBin) ↔
      (∀ i, |(a₁ * t i + b₁) - (a₂ * t i + b₂)| ≤ M) ∧
        (∀ i, |maxTwoAffine a₁ b₁ a₂ b₂ (t i) - f (t i)| ≤ z) := by
  constructor
  · rintro ⟨cVar, zBin, h⟩
    exact ⟨h.abs_piece_diff_le, h.abs_residual_le⟩
  · rintro ⟨hM, hz⟩
    classical
    refine ⟨fun i ↦ maxTwoAffine a₁ b₁ a₂ b₂ (t i),
      fun i ↦ if a₁ * t i + b₁ ≤ a₂ * t i + b₂ then 1 else 0,
      fun i ↦ (abs_sub_le_iff.mp (hz i)).2,
      fun i ↦ (abs_sub_le_iff.mp (hz i)).1,
      fun i ↦ le_max_left _ _,
      fun i ↦ le_max_right _ _,
      fun i ↦ ?_, fun i ↦ ?_,
      fun i ↦ Optimization.isBinary_ite _⟩
    · dsimp only
      rw [maxTwoAffine_def]
      split_ifs with hle
      · rw [max_eq_right hle, mul_one]
        linarith [hM i, neg_abs_le ((a₁ * t i + b₁) - (a₂ * t i + b₂))]
      · push Not at hle
        rw [max_eq_left hle.le, sub_self, mul_zero]
    · dsimp only
      rw [maxTwoAffine_def]
      split_ifs with hle
      · rw [max_eq_right hle, sub_self, sub_self, mul_zero]
      · push Not at hle
        rw [max_eq_left hle.le, sub_zero, mul_one]
        exact (le_abs_self ((a₁ * t i + b₁) - (a₂ * t i + b₂))).trans (hM i)

/-- Optimal objective value of the Big-`M` maximum MILP problem on grid `t : Fin N → ℝ`. -/
noncomputable def maxMILPOptValue {N : ℕ} (t : Fin N → ℝ) (f : ℝ → ℝ) (M : ℝ) : ℝ :=
  sInf {z : ℝ | ∃ (a₁ b₁ a₂ b₂ : ℝ) (cVar zBin : Fin N → ℝ),
    IsMaxMILPFeasible t f M a₁ b₁ a₂ b₂ z cVar zBin}

/-- Definitional unfolding of `maxMILPOptValue`. -/
theorem maxMILPOptValue_def {N : ℕ} (t : Fin N → ℝ) (f : ℝ → ℝ) (M : ℝ) :
    maxMILPOptValue t f M = sInf {z : ℝ | ∃ (a₁ b₁ a₂ b₂ : ℝ) (cVar zBin : Fin N → ℝ),
      IsMaxMILPFeasible t f M a₁ b₁ a₂ b₂ z cVar zBin} := by rfl

/-- `maxMILPOptValue t f M` is nonnegative for every `M : ℝ`. -/
theorem maxMILPOptValue_nonneg {N : ℕ} (t : Fin N → ℝ) (f : ℝ → ℝ) (M : ℝ) :
    0 ≤ maxMILPOptValue t f M := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have huniv : {z : ℝ | ∃ (a₁ b₁ a₂ b₂ : ℝ) (cVar zBin : Fin 0 → ℝ),
        IsMaxMILPFeasible t f M a₁ b₁ a₂ b₂ z cVar zBin} = Set.univ := by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact ⟨0, 0, 0, 0, Fin.elim0, Fin.elim0,
        fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
        fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
    rw [maxMILPOptValue_def, huniv, Real.sInf_univ]
  · refine Real.sInf_nonneg ?_
    rintro z ⟨a₁, b₁, a₂, b₂, cVar, zBin, h⟩
    exact (bestDiscreteMaxAffineError_nonneg hN t f).trans (h.bestDiscreteMaxAffineError_le hN)

/-- Upper bound on `maxMILPOptValue` from any feasible solution (when `0 < N`). -/
theorem maxMILPOptValue_le_of_isMaxMILPFeasible {N : ℕ} (hN : 0 < N) {t : Fin N → ℝ} {f : ℝ → ℝ}
    {M a₁ b₁ a₂ b₂ z : ℝ} {cVar zBin : Fin N → ℝ}
    (h : IsMaxMILPFeasible t f M a₁ b₁ a₂ b₂ z cVar zBin) :
    maxMILPOptValue t f M ≤ z := by
  refine csInf_le ⟨0, ?_⟩ ⟨a₁, b₁, a₂, b₂, cVar, zBin, h⟩
  rintro z' ⟨a₁', b₁', a₂', b₂', cVar', zBin', h'⟩
  exact (bestDiscreteMaxAffineError_nonneg hN t f).trans (h'.bestDiscreteMaxAffineError_le hN)

/-- For `0 < N` and `0 ≤ M`, the Big-`M` maximum MILP optimal value is bounded below by the
unconstrained `bestDiscreteMaxAffineError hN t f`. -/
theorem bestDiscreteMaxAffineError_le_maxMILPOptValue {N : ℕ} (hN : 0 < N) (t : Fin N → ℝ)
    (f : ℝ → ℝ) {M : ℝ} (hM : 0 ≤ M) :
    bestDiscreteMaxAffineError hN t f ≤ maxMILPOptValue t f M := by
  have hfeas0 : ∃ (cVar zBin : Fin N → ℝ),
      IsMaxMILPFeasible t f M 0 0 0 0 (discreteChebyshevDev hN t (maxTwoAffine 0 0 0 0) f)
        cVar zBin := by
    rw [exists_isMaxMILPFeasible_iff]
    exact ⟨fun i ↦ by simpa using hM,
      fun i ↦ abs_sub_le_discreteChebyshevDev hN t (maxTwoAffine 0 0 0 0) f i⟩
  obtain ⟨cVar₀, zBin₀, h₀⟩ := hfeas0
  refine le_csInf ⟨_, 0, 0, 0, 0, cVar₀, zBin₀, h₀⟩ ?_
  rintro z ⟨a₁, b₁, a₂, b₂, cVar, zBin, h⟩
  exact h.bestDiscreteMaxAffineError_le hN

/-- **Exactness of the maximum MILP optimal value**: if `(a₁, b₁, a₂, b₂)` attains
`bestDiscreteMaxAffineError hN t f` and its piece differences on the grid are bounded by `M`, then
`maxMILPOptValue t f M = bestDiscreteMaxAffineError hN t f`. -/
theorem maxMILPOptValue_eq_bestDiscreteMaxAffineError {N : ℕ} (hN : 0 < N) (t : Fin N → ℝ)
    (f : ℝ → ℝ) {M a₁ b₁ a₂ b₂ : ℝ}
    (hopt : discreteChebyshevDev hN t (maxTwoAffine a₁ b₁ a₂ b₂) f =
      bestDiscreteMaxAffineError hN t f)
    (hM : ∀ i : Fin N, |(a₁ * t i + b₁) - (a₂ * t i + b₂)| ≤ M) :
    maxMILPOptValue t f M = bestDiscreteMaxAffineError hN t f := by
  have hM_nonneg : 0 ≤ M := (abs_nonneg _).trans (hM ⟨0, hN⟩)
  have hfeas : ∃ cVar zBin : Fin N → ℝ,
      IsMaxMILPFeasible t f M a₁ b₁ a₂ b₂ (bestDiscreteMaxAffineError hN t f) cVar zBin := by
    rw [exists_isMaxMILPFeasible_iff]
    exact ⟨hM, fun i ↦ hopt ▸ abs_sub_le_discreteChebyshevDev hN t (maxTwoAffine a₁ b₁ a₂ b₂) f i⟩
  obtain ⟨cVar, zBin, h⟩ := hfeas
  exact le_antisymm (maxMILPOptValue_le_of_isMaxMILPFeasible hN h)
    (bestDiscreteMaxAffineError_le_maxMILPOptValue hN t f hM_nonneg)

/-! ### 3. Minimum Mixed-Integer Linear Programming Problem -/

/-- Feasibility of `(a₁, b₁, a₂, b₂, y, dVar, yBin)` for the Big-`M` mixed-integer linear
programming formulation of the minimum-of-two-affine Chebyshev approximation problem on grid
`t : Fin N → ℝ`: two Chebyshev residual bounds, two affine upper bounds on `dVar`, two Big-`M`
reverse bounds switched by `yBin`, and binary integrality of `yBin`. -/
def IsMinMILPFeasible {N : ℕ} (t : Fin N → ℝ) (f : ℝ → ℝ) (M a₁ b₁ a₂ b₂ y : ℝ)
    (dVar yBin : Fin N → ℝ) : Prop :=
  (∀ i, f (t i) - dVar i ≤ y) ∧
  (∀ i, dVar i - f (t i) ≤ y) ∧
  (∀ i, dVar i ≤ a₁ * t i + b₁) ∧
  (∀ i, dVar i ≤ a₂ * t i + b₂) ∧
  (∀ i, a₁ * t i + b₁ - dVar i ≤ M * (1 - yBin i)) ∧
  (∀ i, a₂ * t i + b₂ - dVar i ≤ M * yBin i) ∧
  (∀ i, Optimization.IsBinary (yBin i))

/-- Definitional unfolding of `IsMinMILPFeasible`. -/
theorem isMinMILPFeasible_def {N : ℕ} (t : Fin N → ℝ) (f : ℝ → ℝ) (M a₁ b₁ a₂ b₂ y : ℝ)
    (dVar yBin : Fin N → ℝ) :
    IsMinMILPFeasible t f M a₁ b₁ a₂ b₂ y dVar yBin =
      ((∀ i, f (t i) - dVar i ≤ y) ∧
       (∀ i, dVar i - f (t i) ≤ y) ∧
       (∀ i, dVar i ≤ a₁ * t i + b₁) ∧
       (∀ i, dVar i ≤ a₂ * t i + b₂) ∧
       (∀ i, a₁ * t i + b₁ - dVar i ≤ M * (1 - yBin i)) ∧
       (∀ i, a₂ * t i + b₂ - dVar i ≤ M * yBin i) ∧
       (∀ i, Optimization.IsBinary (yBin i))) := by rfl

/-- Conjunctive characterization of `IsMinMILPFeasible`. -/
@[simp, grind =]
theorem isMinMILPFeasible_iff {N : ℕ} {t : Fin N → ℝ} {f : ℝ → ℝ} {M a₁ b₁ a₂ b₂ y : ℝ}
    {dVar yBin : Fin N → ℝ} :
    IsMinMILPFeasible t f M a₁ b₁ a₂ b₂ y dVar yBin ↔
      (∀ i, f (t i) - dVar i ≤ y) ∧
      (∀ i, dVar i - f (t i) ≤ y) ∧
      (∀ i, dVar i ≤ a₁ * t i + b₁) ∧
      (∀ i, dVar i ≤ a₂ * t i + b₂) ∧
      (∀ i, a₁ * t i + b₁ - dVar i ≤ M * (1 - yBin i)) ∧
      (∀ i, a₂ * t i + b₂ - dVar i ≤ M * yBin i) ∧
      (∀ i, Optimization.IsBinary (yBin i)) := by rfl

/-- **Sign-reflection MILP duality**: `(a₁, b₁, a₂, b₂, y, dVar, yBin)` is feasible for the minimum
MILP on `f` if and only if `(-a₁, -b₁, -a₂, -b₂, y, -dVar, 1 - yBin)` is feasible for the maximum
MILP on `-f`. -/
theorem isMinMILPFeasible_iff_isMaxMILPFeasible_neg {N : ℕ} {t : Fin N → ℝ} {f : ℝ → ℝ}
    {M a₁ b₁ a₂ b₂ y : ℝ} {dVar yBin : Fin N → ℝ} :
    IsMinMILPFeasible t f M a₁ b₁ a₂ b₂ y dVar yBin ↔
      IsMaxMILPFeasible t (-f) M (-a₁) (-b₁) (-a₂) (-b₂) y (-dVar) (fun i ↦ 1 - yBin i) := by
  simp only [isMinMILPFeasible_iff, isMaxMILPFeasible_iff, Pi.neg_apply]
  have hbin_iff : (∀ i, Optimization.IsBinary (yBin i)) ↔
      (∀ i, Optimization.IsBinary (1 - yBin i)) :=
    ⟨fun h i ↦ (h i).one_sub, fun h i ↦ by simpa using (h i).one_sub⟩
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨fun i ↦ by linarith [h2 i], fun i ↦ by linarith [h1 i],
      fun i ↦ by linarith [h3 i], fun i ↦ by linarith [h4 i],
      fun i ↦ by linarith [h5 i], fun i ↦ by linarith [h6 i], hbin_iff.mp h7⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨fun i ↦ by linarith [h2 i], fun i ↦ by linarith [h1 i],
      fun i ↦ by linarith [h3 i], fun i ↦ by linarith [h4 i],
      fun i ↦ by linarith [h5 i], fun i ↦ by linarith [h6 i], hbin_iff.mpr h7⟩

/-- Monotonicity of `IsMinMILPFeasible` under enlarging the Big-`M` parameter (`M ≤ M'`). -/
theorem IsMinMILPFeasible.mono_bigM {N : ℕ} {t : Fin N → ℝ} {f : ℝ → ℝ} {M M' a₁ b₁ a₂ b₂ y : ℝ}
    {dVar yBin : Fin N → ℝ} (h : IsMinMILPFeasible t f M a₁ b₁ a₂ b₂ y dVar yBin)
    (hMM' : M ≤ M') :
    IsMinMILPFeasible t f M' a₁ b₁ a₂ b₂ y dVar yBin :=
  isMinMILPFeasible_iff_isMaxMILPFeasible_neg.mpr
    ((isMinMILPFeasible_iff_isMaxMILPFeasible_neg.mp h).mono_bigM hMM')

/-- **Exact auxiliary-variable soundness for the minimum MILP**: every feasible point of
`IsMinMILPFeasible` forces `dVar i = minTwoAffine a₁ b₁ a₂ b₂ (t i)` at every grid point `i`. -/
theorem IsMinMILPFeasible.dVar_eq_minTwoAffine {N : ℕ} {t : Fin N → ℝ} {f : ℝ → ℝ}
    {M a₁ b₁ a₂ b₂ y : ℝ} {dVar yBin : Fin N → ℝ}
    (h : IsMinMILPFeasible t f M a₁ b₁ a₂ b₂ y dVar yBin) (i : Fin N) :
    dVar i = minTwoAffine a₁ b₁ a₂ b₂ (t i) := by
  have hmax := (isMinMILPFeasible_iff_isMaxMILPFeasible_neg.mp h).cVar_eq_maxTwoAffine i
  rw [minTwoAffine_eq_neg_maxTwoAffine]
  simpa using congrArg Neg.neg hmax

/-- Feasibility of `IsMinMILPFeasible` forces `|(a₁ * t i + b₁) - (a₂ * t i + b₂)| ≤ M` at every
grid index `i`. -/
theorem IsMinMILPFeasible.abs_piece_diff_le {N : ℕ} {t : Fin N → ℝ} {f : ℝ → ℝ}
    {M a₁ b₁ a₂ b₂ y : ℝ} {dVar yBin : Fin N → ℝ}
    (h : IsMinMILPFeasible t f M a₁ b₁ a₂ b₂ y dVar yBin) (i : Fin N) :
    |(a₁ * t i + b₁) - (a₂ * t i + b₂)| ≤ M := by
  have hmax := (isMinMILPFeasible_iff_isMaxMILPFeasible_neg.mp h).abs_piece_diff_le i
  rwa [show (-a₁ * t i + -b₁) - (-a₂ * t i + -b₂) = -((a₁ * t i + b₁) - (a₂ * t i + b₂)) by ring,
    abs_neg] at hmax

/-- Pointwise Chebyshev residual bound `|minTwoAffine a₁ b₁ a₂ b₂ (t i) - f (t i)| ≤ y` for every
feasible solution of `IsMinMILPFeasible`. -/
theorem IsMinMILPFeasible.abs_residual_le {N : ℕ} {t : Fin N → ℝ} {f : ℝ → ℝ}
    {M a₁ b₁ a₂ b₂ y : ℝ} {dVar yBin : Fin N → ℝ}
    (h : IsMinMILPFeasible t f M a₁ b₁ a₂ b₂ y dVar yBin) (i : Fin N) :
    |minTwoAffine a₁ b₁ a₂ b₂ (t i) - f (t i)| ≤ y := by
  rw [← h.dVar_eq_minTwoAffine i, abs_sub_le_iff]
  exact ⟨h.2.1 i, h.1 i⟩

/-- For `0 < N`, any feasible solution of `IsMinMILPFeasible` satisfies
`discreteChebyshevDev hN t (minTwoAffine a₁ b₁ a₂ b₂) f ≤ y`. -/
theorem IsMinMILPFeasible.discreteChebyshevDev_le {N : ℕ} (hN : 0 < N) {t : Fin N → ℝ} {f : ℝ → ℝ}
    {M a₁ b₁ a₂ b₂ y : ℝ} {dVar yBin : Fin N → ℝ}
    (h : IsMinMILPFeasible t f M a₁ b₁ a₂ b₂ y dVar yBin) :
    discreteChebyshevDev hN t (minTwoAffine a₁ b₁ a₂ b₂) f ≤ y :=
  (discreteChebyshevDev_le_iff hN t _ f).mpr h.abs_residual_le

/-- For `0 < N`, any feasible solution of `IsMinMILPFeasible` bounds
`bestDiscreteMinAffineError hN t f ≤ y`. -/
theorem IsMinMILPFeasible.bestDiscreteMinAffineError_le {N : ℕ} (hN : 0 < N) {t : Fin N → ℝ}
    {f : ℝ → ℝ} {M a₁ b₁ a₂ b₂ y : ℝ} {dVar yBin : Fin N → ℝ}
    (h : IsMinMILPFeasible t f M a₁ b₁ a₂ b₂ y dVar yBin) :
    bestDiscreteMinAffineError hN t f ≤ y :=
  (_root_.Papers.arxiv_2404_00008.bestDiscreteMinAffineError_le hN t f a₁ b₁ a₂ b₂).trans
    (h.discreteChebyshevDev_le hN)

/-- **Projection characterization of the minimum MILP**: there exist auxiliary variables `dVar`
and binary indicators `yBin` satisfying `IsMinMILPFeasible t f M a₁ b₁ a₂ b₂ y dVar yBin` if and
only if `|(a₁ * t i + b₁) - (a₂ * t i + b₂)| ≤ M` and
`|minTwoAffine a₁ b₁ a₂ b₂ (t i) - f (t i)| ≤ y` hold at every grid point `i`. -/
theorem exists_isMinMILPFeasible_iff {N : ℕ} (t : Fin N → ℝ) (f : ℝ → ℝ) (M a₁ b₁ a₂ b₂ y : ℝ) :
    (∃ dVar yBin : Fin N → ℝ, IsMinMILPFeasible t f M a₁ b₁ a₂ b₂ y dVar yBin) ↔
      (∀ i, |(a₁ * t i + b₁) - (a₂ * t i + b₂)| ≤ M) ∧
        (∀ i, |minTwoAffine a₁ b₁ a₂ b₂ (t i) - f (t i)| ≤ y) := by
  have heq : (∃ dVar yBin : Fin N → ℝ, IsMinMILPFeasible t f M a₁ b₁ a₂ b₂ y dVar yBin) ↔
      (∃ cVar zBin : Fin N → ℝ,
        IsMaxMILPFeasible t (-f) M (-a₁) (-b₁) (-a₂) (-b₂) y cVar zBin) := by
    constructor
    · rintro ⟨dVar, yBin, h⟩
      exact ⟨-dVar, fun i ↦ 1 - yBin i, isMinMILPFeasible_iff_isMaxMILPFeasible_neg.mp h⟩
    · rintro ⟨cVar, zBin, h⟩
      refine ⟨-cVar, fun i ↦ 1 - zBin i, isMinMILPFeasible_iff_isMaxMILPFeasible_neg.mpr ?_⟩
      simpa using h
  rw [heq, exists_isMaxMILPFeasible_iff]
  refine and_congr (forall_congr' fun i ↦ ?_) (forall_congr' fun i ↦ ?_)
  · rw [show (-a₁ * t i + -b₁) - (-a₂ * t i + -b₂) =
        -((a₁ * t i + b₁) - (a₂ * t i + b₂)) by ring, abs_neg]
  · rw [minTwoAffine_eq_neg_maxTwoAffine, Pi.neg_apply,
      show maxTwoAffine (-a₁) (-b₁) (-a₂) (-b₂) (t i) - -f (t i) =
        -(-maxTwoAffine (-a₁) (-b₁) (-a₂) (-b₂) (t i) - f (t i)) by ring, abs_neg]

/-- Optimal objective value of the Big-`M` minimum MILP problem on grid `t : Fin N → ℝ`. -/
noncomputable def minMILPOptValue {N : ℕ} (t : Fin N → ℝ) (f : ℝ → ℝ) (M : ℝ) : ℝ :=
  sInf {y : ℝ | ∃ (a₁ b₁ a₂ b₂ : ℝ) (dVar yBin : Fin N → ℝ),
    IsMinMILPFeasible t f M a₁ b₁ a₂ b₂ y dVar yBin}

/-- Definitional unfolding of `minMILPOptValue`. -/
theorem minMILPOptValue_def {N : ℕ} (t : Fin N → ℝ) (f : ℝ → ℝ) (M : ℝ) :
    minMILPOptValue t f M = sInf {y : ℝ | ∃ (a₁ b₁ a₂ b₂ : ℝ) (dVar yBin : Fin N → ℝ),
      IsMinMILPFeasible t f M a₁ b₁ a₂ b₂ y dVar yBin} := by rfl

/-- Sign-reflection duality between `minMILPOptValue` on `f` and `maxMILPOptValue` on `-f`. -/
theorem minMILPOptValue_eq_maxMILPOptValue_neg {N : ℕ} (t : Fin N → ℝ) (f : ℝ → ℝ) (M : ℝ) :
    minMILPOptValue t f M = maxMILPOptValue t (-f) M := by
  rw [minMILPOptValue_def, maxMILPOptValue_def]
  congr 1; ext y; constructor
  · rintro ⟨a₁, b₁, a₂, b₂, dVar, yBin, h⟩
    exact ⟨-a₁, -b₁, -a₂, -b₂, -dVar, fun i ↦ 1 - yBin i,
      isMinMILPFeasible_iff_isMaxMILPFeasible_neg.mp h⟩
  · rintro ⟨a₁, b₁, a₂, b₂, cVar, zBin, h⟩
    refine ⟨-a₁, -b₁, -a₂, -b₂, -cVar, fun i ↦ 1 - zBin i,
      isMinMILPFeasible_iff_isMaxMILPFeasible_neg.mpr ?_⟩
    simpa using h

/-- `minMILPOptValue t f M` is nonnegative for every `M : ℝ`. -/
theorem minMILPOptValue_nonneg {N : ℕ} (t : Fin N → ℝ) (f : ℝ → ℝ) (M : ℝ) :
    0 ≤ minMILPOptValue t f M := by
  rw [minMILPOptValue_eq_maxMILPOptValue_neg]
  exact maxMILPOptValue_nonneg t (-f) M

/-- Upper bound on `minMILPOptValue` from any feasible solution (when `0 < N`). -/
theorem minMILPOptValue_le_of_isMinMILPFeasible {N : ℕ} (hN : 0 < N) {t : Fin N → ℝ} {f : ℝ → ℝ}
    {M a₁ b₁ a₂ b₂ y : ℝ} {dVar yBin : Fin N → ℝ}
    (h : IsMinMILPFeasible t f M a₁ b₁ a₂ b₂ y dVar yBin) :
    minMILPOptValue t f M ≤ y := by
  rw [minMILPOptValue_eq_maxMILPOptValue_neg]
  exact maxMILPOptValue_le_of_isMaxMILPFeasible hN
    (isMinMILPFeasible_iff_isMaxMILPFeasible_neg.mp h)

/-- For `0 < N` and `0 ≤ M`, the Big-`M` minimum MILP optimal value is bounded below by the
unconstrained `bestDiscreteMinAffineError hN t f`. -/
theorem bestDiscreteMinAffineError_le_minMILPOptValue {N : ℕ} (hN : 0 < N) (t : Fin N → ℝ)
    (f : ℝ → ℝ) {M : ℝ} (hM : 0 ≤ M) :
    bestDiscreteMinAffineError hN t f ≤ minMILPOptValue t f M := by
  rw [bestDiscreteMinAffineError_eq_bestDiscreteMaxAffineError_neg,
    minMILPOptValue_eq_maxMILPOptValue_neg]
  exact bestDiscreteMaxAffineError_le_maxMILPOptValue hN t (-f) hM

/-- **Exactness of the minimum MILP optimal value**: if `(a₁, b₁, a₂, b₂)` attains
`bestDiscreteMinAffineError hN t f` and its piece differences on the grid are bounded by `M`, then
`minMILPOptValue t f M = bestDiscreteMinAffineError hN t f`. -/
theorem minMILPOptValue_eq_bestDiscreteMinAffineError {N : ℕ} (hN : 0 < N) (t : Fin N → ℝ)
    (f : ℝ → ℝ) {M a₁ b₁ a₂ b₂ : ℝ}
    (hopt : discreteChebyshevDev hN t (minTwoAffine a₁ b₁ a₂ b₂) f =
      bestDiscreteMinAffineError hN t f)
    (hM : ∀ i : Fin N, |(a₁ * t i + b₁) - (a₂ * t i + b₂)| ≤ M) :
    minMILPOptValue t f M = bestDiscreteMinAffineError hN t f := by
  have hM_nonneg : 0 ≤ M := (abs_nonneg _).trans (hM ⟨0, hN⟩)
  have hfeas : ∃ dVar yBin : Fin N → ℝ,
      IsMinMILPFeasible t f M a₁ b₁ a₂ b₂ (bestDiscreteMinAffineError hN t f) dVar yBin := by
    rw [exists_isMinMILPFeasible_iff]
    exact ⟨hM, fun i ↦ hopt ▸ abs_sub_le_discreteChebyshevDev hN t (minTwoAffine a₁ b₁ a₂ b₂) f i⟩
  obtain ⟨dVar, yBin, h⟩ := hfeas
  exact le_antisymm (minMILPOptValue_le_of_isMinMILPFeasible hN h)
    (bestDiscreteMinAffineError_le_minMILPOptValue hN t f hM_nonneg)

/-! ### 4. Combined Two-MILP Reformulation Theorem and Sharpness Witnesses -/

/-- **Combined Two-MILP Reformulation Theorem**: for `c ≤ d`, `0 < N`, and a grid `t : Fin N → ℝ`
contained in `Set.Icc c d`, if `(a₀, a₁, a₂, θ)` is a best discretised one-knot linear spline on
`[c, d]` and `M` bounds `|a₂ * (t i - θ)|` over all grid points `i`, then the minimum of the
maximum-MILP and minimum-MILP optimal values equals `bestDiscreteOneKnotError c d hN t f`. -/
theorem min_milpOptValue_eq_bestDiscreteOneKnotError {c d : ℝ} (hcd : c ≤ d) {N : ℕ} (hN : 0 < N)
    {t : Fin N → ℝ} (ht : ∀ i : Fin N, t i ∈ Set.Icc c d) {f : ℝ → ℝ} {M a₀ a₁ a₂ θ : ℝ}
    (hbest : IsBestDiscreteOneKnotSpline c d hN t f a₀ a₁ a₂ θ)
    (hM : ∀ i : Fin N, |a₂ * (t i - θ)| ≤ M) :
    min (maxMILPOptValue t f M) (minMILPOptValue t f M) =
      bestDiscreteOneKnotError c d hN t f := by
  rcases isBestDiscreteOneKnotSpline_iff.mp hbest with ⟨hθ, hdev⟩
  have hM_nonneg : 0 ≤ M := (abs_nonneg _).trans (hM ⟨0, hN⟩)
  have hdiff : ∀ i : Fin N,
      |(a₁ * t i + (a₀ - a₁ * c)) - ((a₁ + a₂) * t i + (a₀ - a₁ * c - a₂ * θ))| ≤ M := by
    intro i
    rw [show (a₁ * t i + (a₀ - a₁ * c)) - ((a₁ + a₂) * t i + (a₀ - a₁ * c - a₂ * θ)) =
      -(a₂ * (t i - θ)) by ring, abs_neg]
    exact hM i
  rw [bestDiscreteOneKnotError_eq_min_max_min hcd hN ht f]
  have hlow : min (bestDiscreteMaxAffineError hN t f) (bestDiscreteMinAffineError hN t f) ≤
      min (maxMILPOptValue t f M) (minMILPOptValue t f M) :=
    min_le_min (bestDiscreteMaxAffineError_le_maxMILPOptValue hN t f hM_nonneg)
      (bestDiscreteMinAffineError_le_minMILPOptValue hN t f hM_nonneg)
  refine le_antisymm ?_ hlow
  rcases le_total 0 a₂ with ha₂ | ha₂
  · have hmax_dev : discreteChebyshevDev hN t
        (maxTwoAffine a₁ (a₀ - a₁ * c) (a₁ + a₂) (a₀ - a₁ * c - a₂ * θ)) f =
        bestDiscreteOneKnotError c d hN t f :=
      (discreteChebyshevDev_congr_grid hN t (fun i ↦
        (oneKnotSpline_eqOn_maxTwoAffine_of_nonneg (a₀ := a₀) (a₁ := a₁) ha₂ hθ (ht i)).symm)
        f).trans hdev
    have hfeas : ∃ cVar zBin : Fin N → ℝ,
        IsMaxMILPFeasible t f M a₁ (a₀ - a₁ * c) (a₁ + a₂) (a₀ - a₁ * c - a₂ * θ)
          (bestDiscreteOneKnotError c d hN t f) cVar zBin := by
      rw [exists_isMaxMILPFeasible_iff]
      exact ⟨hdiff, fun i ↦ hmax_dev ▸ abs_sub_le_discreteChebyshevDev hN t _ f i⟩
    obtain ⟨cVar, zBin, h⟩ := hfeas
    rw [← bestDiscreteOneKnotError_eq_min_max_min hcd hN ht f]
    exact (min_le_left _ _).trans (maxMILPOptValue_le_of_isMaxMILPFeasible hN h)
  · have hmin_dev : discreteChebyshevDev hN t
        (minTwoAffine a₁ (a₀ - a₁ * c) (a₁ + a₂) (a₀ - a₁ * c - a₂ * θ)) f =
        bestDiscreteOneKnotError c d hN t f :=
      (discreteChebyshevDev_congr_grid hN t (fun i ↦
        (oneKnotSpline_eqOn_minTwoAffine_of_nonpos (a₀ := a₀) (a₁ := a₁) ha₂ hθ (ht i)).symm)
        f).trans hdev
    have hfeas : ∃ dVar yBin : Fin N → ℝ,
        IsMinMILPFeasible t f M a₁ (a₀ - a₁ * c) (a₁ + a₂) (a₀ - a₁ * c - a₂ * θ)
          (bestDiscreteOneKnotError c d hN t f) dVar yBin := by
      rw [exists_isMinMILPFeasible_iff]
      exact ⟨hdiff, fun i ↦ hmin_dev ▸ abs_sub_le_discreteChebyshevDev hN t _ f i⟩
    obtain ⟨dVar, yBin, h⟩ := hfeas
    rw [← bestDiscreteOneKnotError_eq_min_max_min hcd hN ht f]
    exact (min_le_right _ _).trans (minMILPOptValue_le_of_isMinMILPFeasible hN h)

/-- Concrete non-vacuity witness on the 3-point grid `![-1, 0, 1] ⊆ [-1, 1]` for `f(t) = |t|`:
with Big-`M` constant `M = 2`, the two-piece spline `max(-t, t)` is feasible for `IsMaxMILPFeasible`
with zero residual `z = 0`, and `maxMILPOptValue ![-1, 0, 1] abs 2 = 0`. -/
theorem isMaxMILPFeasible_abs_grid_witness :
    IsMaxMILPFeasible ![-1, 0, 1] abs 2 (-1) 0 1 0 0 ![1, 0, 1] ![0, 1, 1] ∧
      maxMILPOptValue ![-1, 0, 1] abs 2 = 0 := by
  have hfeas : IsMaxMILPFeasible ![-1, 0, 1] abs 2 (-1) 0 1 0 0 ![1, 0, 1] ![0, 1, 1] := by
    rw [isMaxMILPFeasible_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro i <;> fin_cases i <;>
      simp [Optimization.isBinary_iff] <;> norm_num
  exact ⟨hfeas, le_antisymm (maxMILPOptValue_le_of_isMaxMILPFeasible (by decide) hfeas)
    (maxMILPOptValue_nonneg ![-1, 0, 1] abs 2)⟩

/-- Big-`M` sharpness witness: if `M < |(a₁ * t i + b₁) - (a₂ * t i + b₂)|` at some grid point `i`,
then no `(cVar, zBin)` satisfies `IsMaxMILPFeasible t f M a₁ b₁ a₂ b₂ z cVar zBin` for any `z`; in
particular, for `max(-t, t)` on `![-1, 0, 1]`, choosing `M = 1 < 2` makes those affine pieces
infeasible in `IsMaxMILPFeasible`. -/
theorem not_exists_isMaxMILPFeasible_of_small_bigM :
    (∀ {N : ℕ} {t : Fin N → ℝ} {f : ℝ → ℝ} {M a₁ b₁ a₂ b₂ z : ℝ} (i : Fin N),
      M < |(a₁ * t i + b₁) - (a₂ * t i + b₂)| →
        ¬ ∃ cVar zBin : Fin N → ℝ, IsMaxMILPFeasible t f M a₁ b₁ a₂ b₂ z cVar zBin) ∧
      ∀ z : ℝ, ¬ ∃ cVar zBin : Fin 3 → ℝ,
        IsMaxMILPFeasible ![-1, 0, 1] abs 1 (-1) 0 1 0 z cVar zBin := by
  refine ⟨fun i hlt ⟨cVar, zBin, h⟩ ↦ not_le_of_gt hlt (h.abs_piece_diff_le i), fun z ⟨c, zb, h⟩ ↦
    ?_⟩
  have hle := h.abs_piece_diff_le (0 : Fin 3)
  simp only [Matrix.cons_val_zero] at hle
  norm_num at hle

end Papers.arxiv_2404_00008
