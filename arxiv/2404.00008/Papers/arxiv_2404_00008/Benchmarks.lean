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

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Papers.arxiv_2404_00008.MILP
public import Papers.arxiv_2404_00008.Optimality

import Mathlib.Topology.Order.IntermediateValue

/-!
# Numerical Benchmark Functions, Closed-Form Spline Optima, and Shallow ReLU Gaps

This module formalizes the univariate Chebyshev spline approximation benchmarks on `[-1, 1]` with
discretisation step `h = 10⁻³`, proving exact continuous and discretised optimal one-knot linear
splines, Big-`M` mixed-integer linear programming optimal values, sharp width-one ReLU neural
network error lower bounds, and the non-necessity of subinterval three-point alternation on the
asymmetric square-root benchmark, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2404_00008.benchmarkGrid`, `Papers.arxiv_2404_00008.benchmarkF1`,
  `Papers.arxiv_2404_00008.benchmarkF2`, `Papers.arxiv_2404_00008.benchmarkF3`,
  `Papers.arxiv_2404_00008.benchmarkF4`, `Papers.arxiv_2404_00008.benchmarkF5`: the `2001`-point
  uniform grid (`h = 10⁻³`) on `[-1, 1]` and all five benchmark functions with continuous-map
  restrictions, non-Lipschitzness of `benchmarkF1` and `benchmarkF2`, periodicity of `benchmarkF3`,
  concavity of `benchmarkF4`, interior pole and unboundedness of `benchmarkF5`, and rational-grid
  pole avoidance (`benchmarkF5_denom_ne_zero_of_rat`, `benchmarkF5_denom_ne_zero_benchmarkGrid`).
* `Papers.arxiv_2404_00008.isBestOneKnotSpline_benchmarkF1`,
  `Papers.arxiv_2404_00008.bestOneKnotError_benchmarkF1`,
  `Papers.arxiv_2404_00008.isBestDiscreteOneKnotSpline_benchmarkF1`,
  `Papers.arxiv_2404_00008.maxMILPOptValue_benchmarkF1`,
  `Papers.arxiv_2404_00008.half_le_discreteChebyshevDev_reluHiddenNet_one_benchmarkF1`, and
  `Papers.arxiv_2404_00008.half_le_norm_reluHiddenNet_one_benchmarkF1`: exact closed-form optimal
  error `1 / 8 = 0.125` at knot `0` for `f₁(t) = √|t|` (continuous, discretised, and `M = 300`
  MILP) versus the sharp `1 / 2 = 0.5` lower bound for width-one ReLU networks without skip
  connections.
* `Papers.arxiv_2404_00008.isBestOneKnotSpline_benchmarkF3`,
  `Papers.arxiv_2404_00008.bestOneKnotError_benchmarkF3`,
  `Papers.arxiv_2404_00008.isBestDiscreteOneKnotSpline_benchmarkF3`, and
  `Papers.arxiv_2404_00008.min_milpOptValue_benchmarkF3`: single-piece zero spline optimality
  with four-point alternation and exact error `1` for `f₃(t) = sin(2π t)` at arbitrary knot
  `θ ∈ [-1, 1]`.
* `Papers.arxiv_2404_00008.isBestOneKnotSpline_benchmarkF2`,
  `Papers.arxiv_2404_00008.bestOneKnotError_benchmarkF2`,
  `Papers.arxiv_2404_00008.three_quarters_le_knot_of_isBestOneKnotSpline_benchmarkF2`,
  `Papers.arxiv_2404_00008.not_subinterval_three_alternating_benchmarkF2`,
  `Papers.arxiv_2404_00008.not_sufficient_conditions_benchmarkF2`,
  `Papers.arxiv_2404_00008.not_discrete_subinterval_three_alternating_benchmarkF2`, and
  `Papers.arxiv_2404_00008.not_discrete_sufficient_conditions_benchmarkF2`: exact optimal error
  `√7 / 16 ≈ 0.165` at knot `θ = 3 / 4` for `f₂(t) = √|t - 3 / 4|`, together with both continuous
  and `h = 10⁻³` discretised proofs that no one-knot spline satisfies subinterval three-point
  alternation or the sufficient optimality disjunction on `f₂`.
* `Papers.arxiv_2404_00008.bestOneKnotError_benchmarkF4_lt`,
  `Papers.arxiv_2404_00008.bestOneKnotSpline_benchmarkF4_neg_slope_increment`,
  `Papers.arxiv_2404_00008.one_le_discreteChebyshevDev_reluHiddenNet_one_benchmarkF4`,
  `Papers.arxiv_2404_00008.one_le_norm_reluHiddenNet_one_benchmarkF4`, and
  `Papers.arxiv_2404_00008.norm_witness_reluHiddenNet_one_benchmarkF4`: upper bound `< 9 / 25 =
  0.36` at knot `-0.231` and strict `min`-branch necessity (`a₂ < 0`) for `f₄(t) = t³ - 3t² + 2`,
  contrasted with the exact `1 = 1.000` minimax error of width-one ReLU networks.

## Source correspondence

`mainArxiv.tex`, Section 5 (`\label{sec:Experiments}`, `\label{fig:f1}`–`\label{fig:f5}`, lines
392–486):
* Interval `[-1, 1]`, step `h = 10⁻³`, and benchmark functions `f₁`–`f₅` (lines 393–401):
  `benchmarkGrid`, `benchmarkF1`–`benchmarkF5`, `not_lipschitzOnWith_benchmarkF1`,
  `not_lipschitzOnWith_benchmarkF2`, `periodic_benchmarkF3`, `concaveOn_benchmarkF4`,
  `exists_pole_benchmarkF5_Ioo`, `unbounded_benchmarkF5_Icc`, `benchmarkF5_denom_ne_zero_of_rat`.
* Computational results and MILP versus width-one ReLU comparison (`\label{tab:res}`,
  `\label{fig:f1}`–`\label{fig:f4}`, lines 403–425): `isBestOneKnotSpline_benchmarkF1`,
  `maxMILPOptValue_benchmarkF1`, `half_le_norm_reluHiddenNet_one_benchmarkF1`,
  `isBestOneKnotSpline_benchmarkF2`, `bestOneKnotError_benchmarkF2`,
  `isBestOneKnotSpline_benchmarkF3`, `min_milpOptValue_benchmarkF3`,
  `bestOneKnotError_benchmarkF4_lt`, `bestOneKnotSpline_benchmarkF4_neg_slope_increment`,
  `one_le_norm_reluHiddenNet_one_benchmarkF4`, `norm_witness_reluHiddenNet_one_benchmarkF4`.

## Formalization Notes

In Section 5 (line 422), `arXiv:2404.00008v1` states that for `f_2(t) = \sqrt{|t - 0.75|}` the
terminated spline satisfies `\label{thm:sufficient}` with three alternating extreme points in each
subinterval. While the reported knot `\theta = 0.75` and error `\sqrt{7} / 16 \approx 0.165` in
`\label{tab:res}` are globally optimal (`isBestOneKnotSpline_benchmarkF2`,
`bestOneKnotError_benchmarkF2`), on the right subinterval `[0.75, 1]` the Chebyshev affine error of
`\sqrt{t - 0.75}` is `1 / 16 = 0.0625 < \sqrt{7} / 16`, so the residual cannot attain amplitude
`\sqrt{7} / 16` at three alternating points in `[0.75, 1]`. More generally, no one-knot linear
spline on `[-1, 1]` satisfies three-point alternation on both subintervals or the sufficient
optimality conditions of `\label{thm:sufficient}` for `f_2`, either continuously on `[-1, 1]`
(`not_subinterval_three_alternating_benchmarkF2`, `not_sufficient_conditions_benchmarkF2`) or on
the `h = 10^{-3}` discretisation grid (`not_discrete_subinterval_three_alternating_benchmarkF2`,
`not_discrete_sufficient_conditions_benchmarkF2`).
-/

public section

namespace Papers.arxiv_2404_00008

/-! ### 1. Uniform Discretisation Grid and Five Benchmark Functions -/

/-- Uniform discretisation grid `t_i = -1 + i / 1000` (`i : Fin 2001`) on `[-1, 1]` with step size
`h = 10⁻³`. -/
noncomputable def benchmarkGrid (i : Fin 2001) : ℝ :=
  -1 + (i : ℝ) / 1000

/-- Definitional unfolding of `benchmarkGrid`. -/
theorem benchmarkGrid_def (i : Fin 2001) : benchmarkGrid i = -1 + (i : ℝ) / 1000 := by rfl

/-- Left endpoint evaluation `benchmarkGrid 0 = -1`. -/
@[simp, grind =]
theorem benchmarkGrid_zero : benchmarkGrid 0 = -1 := by
  norm_num [benchmarkGrid_def]

/-- Midpoint evaluation `benchmarkGrid ⟨1000, _⟩ = 0`. -/
@[simp, grind =]
theorem benchmarkGrid_thousand : benchmarkGrid ⟨1000, by decide⟩ = 0 := by
  norm_num [benchmarkGrid_def]

/-- Right endpoint evaluation `benchmarkGrid ⟨2000, _⟩ = 1`. -/
@[simp, grind =]
theorem benchmarkGrid_last : benchmarkGrid ⟨2000, by decide⟩ = 1 := by
  norm_num [benchmarkGrid_def]

/-- Strict monotonicity of `benchmarkGrid` on `Fin 2001`. -/
theorem strictMono_benchmarkGrid : StrictMono benchmarkGrid := by
  intro i j hij
  rw [benchmarkGrid_def, benchmarkGrid_def]
  have hlt : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
  linarith

/-- Every node of `benchmarkGrid` lies in `Set.Icc (-1 : ℝ) 1`. -/
theorem benchmarkGrid_mem_Icc (i : Fin 2001) : benchmarkGrid i ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [benchmarkGrid_def]
  have h0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
  have h2000 : (i : ℝ) ≤ 2000 := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  exact ⟨by linarith, by linarith⟩

/-- First benchmark function `f₁(t) = √|t|`. -/
noncomputable def benchmarkF1 (t : ℝ) : ℝ :=
  Real.sqrt |t|

/-- Definitional unfolding of `benchmarkF1`. -/
theorem benchmarkF1_def (t : ℝ) : benchmarkF1 t = Real.sqrt |t| := by rfl

/-- Even symmetry `benchmarkF1 (-t) = benchmarkF1 t`. -/
@[simp, grind =]
theorem benchmarkF1_neg (t : ℝ) : benchmarkF1 (-t) = benchmarkF1 t := by
  rw [benchmarkF1_def, benchmarkF1_def, abs_neg]

/-- Continuity of `benchmarkF1` on `ℝ`. -/
@[fun_prop]
theorem continuous_benchmarkF1 : Continuous benchmarkF1 := by
  rw [show benchmarkF1 = fun t ↦ Real.sqrt |t| from funext benchmarkF1_def]; fun_prop

/-- Continuous-map restriction of `benchmarkF1` to `Set.Icc (-1 : ℝ) 1`. -/
noncomputable def benchmarkF1Map : C(Set.Icc (-1 : ℝ) 1, ℝ) :=
  ⟨fun t ↦ benchmarkF1 t.1, continuous_benchmarkF1.comp continuous_subtype_val⟩

/-- Definitional unfolding of `benchmarkF1Map`. -/
theorem benchmarkF1Map_def :
    benchmarkF1Map =
      ⟨fun t ↦ benchmarkF1 t.1, continuous_benchmarkF1.comp continuous_subtype_val⟩ := by rfl

/-- Pointwise evaluation of `benchmarkF1Map` on `Set.Icc (-1 : ℝ) 1`. -/
@[simp, grind =]
theorem benchmarkF1Map_apply (t : Set.Icc (-1 : ℝ) 1) : benchmarkF1Map t = benchmarkF1 t.1 := by rfl

/-- Non-Lipschitzness of `benchmarkF1` on `[-1, 1]`: for every `K : NNReal`, `benchmarkF1` is not
`K`-Lipschitz on `Set.Icc (-1 : ℝ) 1`. -/
theorem not_lipschitzOnWith_benchmarkF1 (K : NNReal) :
    ¬ LipschitzOnWith K benchmarkF1 (Set.Icc (-1 : ℝ) 1) := by
  intro hLip
  have hK1_pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  set u : ℝ := 1 / ((K : ℝ) + 1)
  have hu_pos : 0 < u := div_pos one_pos hK1_pos
  have hu_le : u ≤ 1 := div_le_one_of_le₀ (by linarith [K.coe_nonneg]) hK1_pos.le
  have ht_mem : u ^ 2 ∈ Set.Icc (-1 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
  have hdist := hLip.dist_le_mul (u ^ 2) ht_mem 0 h0_mem
  rw [Real.dist_eq, Real.dist_eq, benchmarkF1_def, benchmarkF1_def, abs_zero, Real.sqrt_zero,
    sub_zero, sub_zero, abs_of_nonneg (sq_nonneg u), Real.sqrt_sq hu_pos.le,
    abs_of_nonneg hu_pos.le] at hdist
  have hmul : 1 ≤ (K : ℝ) * u := by nlinarith
  rw [mul_one_div (K : ℝ) ((K : ℝ) + 1), le_div_iff₀ hK1_pos] at hmul
  linarith

/-- Second benchmark function `f₂(t) = √|t - 3 / 4|`. -/
noncomputable def benchmarkF2 (t : ℝ) : ℝ :=
  Real.sqrt |t - 3 / 4|

/-- Definitional unfolding of `benchmarkF2`. -/
theorem benchmarkF2_def (t : ℝ) : benchmarkF2 t = Real.sqrt |t - 3 / 4| := by rfl

/-- Continuity of `benchmarkF2` on `ℝ`. -/
@[fun_prop]
theorem continuous_benchmarkF2 : Continuous benchmarkF2 := by
  rw [show benchmarkF2 = fun t ↦ Real.sqrt |t - 3 / 4| from funext benchmarkF2_def]; fun_prop

/-- Continuous-map restriction of `benchmarkF2` to `Set.Icc (-1 : ℝ) 1`. -/
noncomputable def benchmarkF2Map : C(Set.Icc (-1 : ℝ) 1, ℝ) :=
  ⟨fun t ↦ benchmarkF2 t.1, continuous_benchmarkF2.comp continuous_subtype_val⟩

/-- Definitional unfolding of `benchmarkF2Map`. -/
theorem benchmarkF2Map_def :
    benchmarkF2Map =
      ⟨fun t ↦ benchmarkF2 t.1, continuous_benchmarkF2.comp continuous_subtype_val⟩ := by rfl

/-- Pointwise evaluation of `benchmarkF2Map` on `Set.Icc (-1 : ℝ) 1`. -/
@[simp, grind =]
theorem benchmarkF2Map_apply (t : Set.Icc (-1 : ℝ) 1) : benchmarkF2Map t = benchmarkF2 t.1 := by rfl

/-- Asymmetry of `benchmarkF2` on `[-1, 1]` (`benchmarkF2 (-3 / 4) ≠ benchmarkF2 (3 / 4)`). -/
theorem not_even_benchmarkF2 :
    ∃ t ∈ Set.Icc (-1 : ℝ) 1, benchmarkF2 (-t) ≠ benchmarkF2 t := by
  refine ⟨3 / 4, by norm_num, ?_⟩
  rw [benchmarkF2_def, benchmarkF2_def]
  norm_num

/-- Non-Lipschitzness of `benchmarkF2` on `[-1, 1]`. -/
theorem not_lipschitzOnWith_benchmarkF2 (K : NNReal) :
    ¬ LipschitzOnWith K benchmarkF2 (Set.Icc (-1 : ℝ) 1) := by
  intro hLip
  have hK1_pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  set u : ℝ := 1 / ((K : ℝ) + 1)
  have hu_pos : 0 < u := div_pos one_pos hK1_pos
  have hu_le : u ≤ 1 := div_le_one_of_le₀ (by linarith [K.coe_nonneg]) hK1_pos.le
  have ht_mem : 3 / 4 - u ^ 2 ∈ Set.Icc (-1 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
  have h0_mem : (3 / 4 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
  have hdist := hLip.dist_le_mul (3 / 4 - u ^ 2) ht_mem (3 / 4) h0_mem
  have hsub : 3 / 4 - u ^ 2 - 3 / 4 = -(u ^ 2) := by ring
  rw [Real.dist_eq, Real.dist_eq, benchmarkF2_def, benchmarkF2_def, hsub, abs_neg, sub_self,
    abs_zero, Real.sqrt_zero, sub_zero, abs_of_nonneg (sq_nonneg u), Real.sqrt_sq hu_pos.le,
    abs_of_nonneg hu_pos.le] at hdist
  have hmul : 1 ≤ (K : ℝ) * u := by nlinarith
  rw [mul_one_div (K : ℝ) ((K : ℝ) + 1), le_div_iff₀ hK1_pos] at hmul
  linarith

/-- Third benchmark function `f₃(t) = sin(2π t)`. -/
noncomputable def benchmarkF3 (t : ℝ) : ℝ :=
  Real.sin (2 * Real.pi * t)

/-- Definitional unfolding of `benchmarkF3`. -/
theorem benchmarkF3_def (t : ℝ) : benchmarkF3 t = Real.sin (2 * Real.pi * t) := by rfl

/-- Periodicity of `benchmarkF3` with period `1`. -/
theorem periodic_benchmarkF3 : Function.Periodic benchmarkF3 1 := by
  intro t
  rw [benchmarkF3_def, benchmarkF3_def, show 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi
    by ring, Real.sin_add_two_pi]

/-- Continuity of `benchmarkF3` on `ℝ`. -/
@[fun_prop]
theorem continuous_benchmarkF3 : Continuous benchmarkF3 := by
  rw [show benchmarkF3 = fun t ↦ Real.sin (2 * Real.pi * t) from funext benchmarkF3_def]; fun_prop

/-- Continuous-map restriction of `benchmarkF3` to `Set.Icc (-1 : ℝ) 1`. -/
noncomputable def benchmarkF3Map : C(Set.Icc (-1 : ℝ) 1, ℝ) :=
  ⟨fun t ↦ benchmarkF3 t.1, continuous_benchmarkF3.comp continuous_subtype_val⟩

/-- Definitional unfolding of `benchmarkF3Map`. -/
theorem benchmarkF3Map_def :
    benchmarkF3Map =
      ⟨fun t ↦ benchmarkF3 t.1, continuous_benchmarkF3.comp continuous_subtype_val⟩ := by rfl

/-- Pointwise evaluation of `benchmarkF3Map` on `Set.Icc (-1 : ℝ) 1`. -/
@[simp, grind =]
theorem benchmarkF3Map_apply (t : Set.Icc (-1 : ℝ) 1) : benchmarkF3Map t = benchmarkF3 t.1 := by rfl

/-- Fourth benchmark function `f₄(t) = t³ - 3t² + 2`. -/
noncomputable def benchmarkF4 (t : ℝ) : ℝ :=
  t ^ 3 - 3 * t ^ 2 + 2

/-- Definitional unfolding of `benchmarkF4`. -/
theorem benchmarkF4_def (t : ℝ) : benchmarkF4 t = t ^ 3 - 3 * t ^ 2 + 2 := by rfl

/-- Continuity of `benchmarkF4` on `ℝ`. -/
@[fun_prop]
theorem continuous_benchmarkF4 : Continuous benchmarkF4 := by
  rw [show benchmarkF4 = fun t ↦ t ^ 3 - 3 * t ^ 2 + 2 from funext benchmarkF4_def]; fun_prop

/-- Continuous-map restriction of `benchmarkF4` to `Set.Icc (-1 : ℝ) 1`. -/
noncomputable def benchmarkF4Map : C(Set.Icc (-1 : ℝ) 1, ℝ) :=
  ⟨fun t ↦ benchmarkF4 t.1, continuous_benchmarkF4.comp continuous_subtype_val⟩

/-- Definitional unfolding of `benchmarkF4Map`. -/
theorem benchmarkF4Map_def :
    benchmarkF4Map =
      ⟨fun t ↦ benchmarkF4 t.1, continuous_benchmarkF4.comp continuous_subtype_val⟩ := by rfl

/-- Pointwise evaluation of `benchmarkF4Map` on `Set.Icc (-1 : ℝ) 1`. -/
@[simp, grind =]
theorem benchmarkF4Map_apply (t : Set.Icc (-1 : ℝ) 1) : benchmarkF4Map t = benchmarkF4 t.1 := by rfl

/-- Concavity of the cubic benchmark `benchmarkF4` on `Set.Icc (-1 : ℝ) 1` (where `f₄''(t) =
6t - 6 ≤ 0`). -/
theorem concaveOn_benchmarkF4 : ConcaveOn ℝ (Set.Icc (-1 : ℝ) 1) benchmarkF4 := by
  refine ⟨convex_Icc (-1 : ℝ) 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, benchmarkF4_def]
  have hb_eq : b = 1 - a := by linarith
  subst hb_eq
  have hid : ((a * x + (1 - a) * y) ^ 3 - 3 * (a * x + (1 - a) * y) ^ 2 + 2) -
      (a * (x ^ 3 - 3 * x ^ 2 + 2) + (1 - a) * (y ^ 3 - 3 * y ^ 2 + 2)) =
      a * (1 - a) * (x - y) ^ 2 * (3 - (x + y + (a * x + (1 - a) * y))) := by ring
  have hcomb_le : a * x + (1 - a) * y ≤ 1 := by nlinarith [hx.2, hy.2]
  have hfac_nonneg : 0 ≤ 3 - (x + y + (a * x + (1 - a) * y)) := by linarith [hx.2, hy.2, hcomb_le]
  have hprod : 0 ≤ a * (1 - a) * (x - y) ^ 2 * (3 - (x + y + (a * x + (1 - a) * y))) :=
    mul_nonneg (mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))) hfac_nonneg
  linarith

/-- Fifth benchmark function `f₅(t) = 1 / (t²⁵ + 1 / 2)`. -/
noncomputable def benchmarkF5 (t : ℝ) : ℝ :=
  1 / (t ^ 25 + 1 / 2)

/-- Definitional unfolding of `benchmarkF5`. -/
theorem benchmarkF5_def (t : ℝ) : benchmarkF5 t = 1 / (t ^ 25 + 1 / 2) := by rfl

/-- Existence of an interior pole `t₀ ∈ (-1, 0)` where the denominator `t₀ ^ 25 + 1 / 2` of
`benchmarkF5` vanishes. -/
theorem exists_pole_benchmarkF5_Ioo :
    ∃ t₀ ∈ Set.Ioo (-1 : ℝ) 0, t₀ ^ 25 + 1 / 2 = 0 := by
  let g : ℝ → ℝ := fun t ↦ t ^ 25 + 1 / 2
  have hg_cont : ContinuousOn g (Set.Icc (-1 : ℝ) 0) := by fun_prop
  have hmem : (0 : ℝ) ∈ Set.Ioo (g (-1)) (g 0) := by norm_num [g]
  exact intermediate_value_Ioo (by norm_num : (-1 : ℝ) ≤ 0) hg_cont hmem

/-- Unboundedness of `|benchmarkF5|` on `[-1, 1]` away from its pole: for every `B : ℝ`, there
exists `t ∈ Set.Icc (-1 : ℝ) 1` with `t ^ 25 + 1 / 2 ≠ 0` and `B < |benchmarkF5 t|`. -/
theorem unbounded_benchmarkF5_Icc (B : ℝ) :
    ∃ t ∈ Set.Icc (-1 : ℝ) 1, t ^ 25 + 1 / 2 ≠ 0 ∧ B < |benchmarkF5 t| := by
  obtain ⟨t₀, ht₀, hpole⟩ := exists_pole_benchmarkF5_Ioo
  let g : ℝ → ℝ := fun t ↦ t ^ 25 + 1 / 2
  have hg_cont : ContinuousOn g (Set.Icc t₀ 0) := by fun_prop
  have hden_pos : 0 < 2 * |B| + 3 := by positivity
  set ε : ℝ := 1 / (2 * |B| + 3)
  have hε_pos : 0 < ε := div_pos one_pos hden_pos
  have hε_lt : ε < 1 / 2 := by
    change 1 / (2 * |B| + 3) < 1 / 2
    rw [div_lt_div_iff₀ hden_pos two_pos]
    linarith [abs_nonneg B]
  have hmem : ε ∈ Set.Ioo (g t₀) (g 0) := by
    simp only [g, hpole, zero_pow (by decide : 25 ≠ 0), zero_add, Set.mem_Ioo]
    exact ⟨hε_pos, hε_lt⟩
  obtain ⟨t, ht_Ioo, hgt⟩ := intermediate_value_Ioo ht₀.2.le hg_cont hmem
  refine ⟨t, ⟨ht₀.1.le.trans ht_Ioo.1.le, ht_Ioo.2.le.trans (by norm_num)⟩, ?_, ?_⟩
  · change g t ≠ 0; linarith
  · have hgt' : t ^ 25 + 1 / 2 = 1 / (2 * |B| + 3) := hgt
    rw [benchmarkF5_def, hgt', one_div_one_div, abs_of_pos hden_pos]
    linarith [le_abs_self B]

/-- For every rational point `q : ℚ`, `(q : ℝ) ^ 25 + 1 / 2 ≠ 0`, so every rational discretisation
grid avoids the pole of `benchmarkF5`. -/
theorem benchmarkF5_denom_ne_zero_of_rat (q : ℚ) : (q : ℝ) ^ 25 + 1 / 2 ≠ 0 := by
  intro hzero
  have hrat_real : ((2 * q ^ 25 + 1 : ℚ) : ℝ) = 0 := by push_cast; linarith
  have hrat : 2 * q ^ 25 + 1 = 0 := Rat.cast_eq_zero.mp hrat_real
  have hq_mul : q * (q.den : ℚ) = (q.num : ℚ) := Rat.mul_den_eq_num q
  have hclear : 2 * (q.num : ℚ) ^ 25 + (q.den : ℚ) ^ 25 = 0 := by
    calc 2 * (q.num : ℚ) ^ 25 + (q.den : ℚ) ^ 25
      _ = 2 * (q * (q.den : ℚ)) ^ 25 + (q.den : ℚ) ^ 25 := by rw [hq_mul]
      _ = (2 * q ^ 25 + 1) * (q.den : ℚ) ^ 25 := by ring
      _ = 0 := by rw [hrat, zero_mul]
  have hint : 2 * q.num ^ 25 + (q.den : ℤ) ^ 25 = 0 := by exact_mod_cast hclear
  have hpow_int : (q.den : ℤ) ^ 25 = -(2 * q.num ^ 25) := by linarith
  have hnat : q.den ^ 25 = 2 * q.num.natAbs ^ 25 := by
    simpa [Int.natAbs_pow, Int.natAbs_mul] using congrArg Int.natAbs hpow_int
  have hdvd_b : 2 ∣ q.den := Nat.prime_two.dvd_of_dvd_pow ⟨q.num.natAbs ^ 25, hnat⟩
  obtain ⟨k, hk⟩ := hdvd_b
  have ha25 : q.num.natAbs ^ 25 = 2 * (2 ^ 23 * k ^ 25) := by
    have hsub : (2 * k) ^ 25 = 2 * q.num.natAbs ^ 25 := hk ▸ hnat
    have hring : (2 * k) ^ 25 = 2 * (2 * (2 ^ 23 * k ^ 25)) := by ring
    omega
  have hdvd_a : 2 ∣ q.num.natAbs := Nat.prime_two.dvd_of_dvd_pow ⟨2 ^ 23 * k ^ 25, ha25⟩
  have hdvd_one : 2 ∣ 1 := q.reduced ▸ Nat.dvd_gcd hdvd_a ⟨k, hk⟩
  omega

/-- Every node of `benchmarkGrid` avoids the pole of `benchmarkF5`. -/
theorem benchmarkF5_denom_ne_zero_benchmarkGrid (i : Fin 2001) :
    benchmarkGrid i ^ 25 + 1 / 2 ≠ 0 := by
  let q : ℚ := -1 + (i : ℚ) / 1000
  have hq : benchmarkGrid i = (q : ℝ) := by rw [benchmarkGrid_def]; push_cast [q]; rfl
  rw [hq]
  exact benchmarkF5_denom_ne_zero_of_rat q

/-! ### 2. Exact Optimal Spline, MILP Value, and Width-One ReLU Gap for `f₁(t) = √|t|` -/

private noncomputable def affineLine (m b : ℝ) : ℝ →ᵃ[ℝ] ℝ :=
  (m • LinearMap.id : ℝ →ₗ[ℝ] ℝ).toAffineMap + AffineMap.const ℝ ℝ b

@[simp]
private lemma affineLine_apply (m b t : ℝ) : affineLine m b t = m * t + b := by
  simp [affineLine]

private lemma affine_convex_comb (l : ℝ →ᵃ[ℝ] ℝ) (u v w : ℝ) :
    l ((1 - w) * u + w * v) = (1 - w) * l u + w * l v := by
  have h1 : (1 - w) * u + w * v = (w • (v - u)) +ᵥ u := by simp [vadd_eq_add, smul_eq_mul]; ring
  have h2 : v = (v - u) +ᵥ u := by simp [vadd_eq_add]
  have hv : l v = l.linear (v - u) + l u := by conv_lhs => rw [h2, l.map_vadd, vadd_eq_add]
  rw [h1, l.map_vadd, LinearMap.map_smul, vadd_eq_add, smul_eq_mul]
  linear_combination -w * hv

private lemma mul_sign_le_of_eq {σ y z μ : ℝ} (hσ : σ = 1 ∨ σ = -1) (k : ℕ)
    (heq : y - z = σ * (-1) ^ k * μ) : μ ≤ σ * (-1) ^ k * (y - z) := by
  rcases hσ with rfl | rfl
  · have hmul : 1 * (-1 : ℝ) ^ k * (y - z) = ((-1 : ℝ) ^ k) ^ 2 * μ := by rw [heq]; ring
    rw [hmul, ← sq_abs, abs_pow, abs_neg, abs_one, one_pow, one_pow, one_mul]
  · have hmul : -1 * (-1 : ℝ) ^ k * (y - z) = ((-1 : ℝ) ^ k) ^ 2 * μ := by rw [heq]; ring
    rw [hmul, ← sq_abs, abs_pow, abs_neg, abs_one, one_pow, one_pow, one_mul]

private lemma sqrt_quarter_eq : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
  rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma exists_convex_comb_reluHiddenNet_one (w₁ b₁ w₂ : Fin 1 → ℝ) (b₂ : ℝ) :
    ∃ lam : ℝ, 0 ≤ lam ∧ lam ≤ 1 ∧
      reluHiddenNet w₁ b₁ w₂ b₂ 0 =
        lam * reluHiddenNet w₁ b₁ w₂ b₂ (-1) + (1 - lam) * reluHiddenNet w₁ b₁ w₂ b₂ 1 := by
  simp only [reluHiddenNet_def, Fin.sum_univ_one, mul_zero, zero_add, mul_one]
  set w := w₁ 0; set b := b₁ 0; set v := w₂ 0
  rcases le_or_gt b 0 with hb | hb
  · rw [FreeKnotSpline.relu_of_nonpos hb, mul_zero, zero_add]
    rcases le_or_gt (w * (-1) + b) 0 with hLw | hLw
    · refine ⟨1, zero_le_one, le_rfl, ?_⟩
      rw [FreeKnotSpline.relu_of_nonpos hLw]; ring
    · refine ⟨0, le_rfl, zero_le_one, ?_⟩
      rw [FreeKnotSpline.relu_of_nonpos (by linarith : w + b ≤ 0)]; ring
  · rw [FreeKnotSpline.relu_of_nonneg hb.le]
    rcases lt_or_ge (w * (-1) + b) 0 with hLw | hLw
    · have hw_pos : 0 < w := by linarith
      have hwb_pos : 0 < w + b := by linarith
      refine ⟨w / (w + b), div_nonneg hw_pos.le hwb_pos.le,
        div_le_one_of_le₀ (by linarith) hwb_pos.le, ?_⟩
      rw [FreeKnotSpline.relu_of_nonpos hLw.le, FreeKnotSpline.relu_of_nonneg hwb_pos.le]
      field_simp [hwb_pos.ne']; ring
    · rcases lt_or_ge (w + b) 0 with hRw | hRw
      · have hbw_pos : 0 < b - w := by linarith
        refine ⟨b / (b - w), div_nonneg hb.le hbw_pos.le,
          div_le_one_of_le₀ (by linarith) hbw_pos.le, ?_⟩
        rw [FreeKnotSpline.relu_of_nonneg hLw, FreeKnotSpline.relu_of_nonpos hRw.le]
        field_simp [hbw_pos.ne']; ring
      · refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
        rw [FreeKnotSpline.relu_of_nonneg hLw, FreeKnotSpline.relu_of_nonneg hRw]; ring

/-- On `Set.Icc (-1 : ℝ) 1`, the optimal one-knot spline `oneKnotSpline (-1) (9 / 8) (-1) 2 0`
for `benchmarkF1` simplifies to `t ↦ |t| + 1 / 8`. -/
theorem oneKnotSpline_benchmarkF1_eq_abs_add_eighth {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    oneKnotSpline (-1) (9 / 8) (-1) 2 0 t = |t| + 1 / 8 := by
  rcases le_total t 0 with ht0 | ht0
  · rw [oneKnotSpline_of_mem_left ⟨ht.1, ht0⟩, abs_of_nonpos ht0]; ring
  · rw [oneKnotSpline_of_mem_right (by norm_num) ⟨ht0, ht.2⟩, abs_of_nonneg ht0]; ring

/-- Representation of `oneKnotSpline (-1) (9 / 8) (-1) 2 0` on `[-1, 1]` as the pointwise maximum
`maxTwoAffine (-1) (1 / 8) 1 (1 / 8)` of two affine pieces. -/
theorem oneKnotSpline_benchmarkF1_eq_maxTwoAffine {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    oneKnotSpline (-1) (9 / 8) (-1) 2 0 t = maxTwoAffine (-1) (1 / 8) 1 (1 / 8) t := by
  have heq := oneKnotSpline_eqOn_maxTwoAffine_of_nonneg (c := -1) (d := 1) (a₀ := 9 / 8)
    (a₁ := -1) (a₂ := 2) (θ := 0) (by norm_num) (by norm_num) ht
  refine heq.trans ?_
  rw [maxTwoAffine_def, maxTwoAffine_def]
  congr 1 <;> ring

private lemma abs_oneKnotSpline_sub_benchmarkF1_le {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    |oneKnotSpline (-1) (9 / 8) (-1) 2 0 t - benchmarkF1 t| ≤ 1 / 8 := by
  rw [oneKnotSpline_benchmarkF1_eq_abs_add_eighth ht, benchmarkF1_def]
  set u : ℝ := Real.sqrt |t|
  have hu0 : 0 ≤ u := Real.sqrt_nonneg |t|
  have hu1 : u ≤ 1 := Real.sqrt_le_one.mpr (abs_le.mpr ht)
  have hu_sq : u ^ 2 = |t| := Real.sq_sqrt (abs_nonneg t)
  rw [← hu_sq, abs_le]
  constructor <;> nlinarith [sq_nonneg (u - 1 / 2)]

/-- Exact Chebyshev error `1 / 8 = 0.125` of `oneKnotSplineMap (-1) 1 (9 / 8) (-1) 2 0` for
`benchmarkF1Map` on `[-1, 1]`. -/
theorem norm_oneKnotSpline_benchmarkF1 :
    ‖oneKnotSplineMap (-1) 1 (9 / 8) (-1) 2 0 - benchmarkF1Map‖ = 1 / 8 := by
  refine le_antisymm ((ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_) ?_
  · simpa [Real.norm_eq_abs] using abs_oneKnotSpline_sub_benchmarkF1_le t.2
  · have h0_mem : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
    have hpt := ContinuousMap.norm_coe_le_norm
      (oneKnotSplineMap (-1) 1 (9 / 8) (-1) 2 0 - benchmarkF1Map) ⟨0, h0_mem⟩
    have hval : ‖(oneKnotSplineMap (-1) 1 (9 / 8) (-1) 2 0 - benchmarkF1Map) ⟨0, h0_mem⟩‖ =
        1 / 8 := by
      simp only [ContinuousMap.sub_apply, oneKnotSplineMap_apply, benchmarkF1Map_apply,
        oneKnotSpline_benchmarkF1_eq_abs_add_eighth h0_mem, benchmarkF1_def, abs_zero,
        Real.sqrt_zero, Real.norm_eq_abs]
      norm_num
    linarith

/-- `oneKnotSpline (-1) (9 / 8) (-1) 2 0` has two distinct joined affine pieces on `[-1, 1]` at
internal knot `0`. -/
theorem hasTwoDistinctPiecesOn_benchmarkF1 :
    HasTwoDistinctPiecesOn (-1) 1 0 (oneKnotSpline (-1) (9 / 8) (-1) 2 0) :=
  (hasTwoDistinctPiecesOn_oneKnotSpline_iff (by norm_num) (9 / 8) (-1) 2).mpr (by norm_num)

/-- Three-point Chebyshev alternation of `oneKnotSplineMap (-1) 1 (9 / 8) (-1) 2 0` for
`benchmarkF1Map` on the left subinterval `[-1, 0]` at `![-1, -1 / 4, 0]`. -/
theorem hasAtLeastAlternatingPointsOn_benchmarkF1_left :
    HasAtLeastAlternatingPointsOn (-1) 0 3 benchmarkF1Map
      (oneKnotSplineMap (-1) 1 (9 / 8) (-1) 2 0) := by
  rw [hasAtLeastAlternatingPointsOn_iff, hasAlternatingPointsOn_iff]
  let x : Fin 3 → ℝ := ![-1, -1 / 4, 0]
  have hx_cd : ∀ j : Fin 3, x j ∈ Set.Icc (-1 : ℝ) 1 := fun j ↦ by fin_cases j <;> norm_num [x]
  have hx_uv : ∀ j : Fin 3, x j ∈ Set.Icc (-1 : ℝ) 0 := fun j ↦ by fin_cases j <;> norm_num [x]
  refine ⟨x, hx_cd, -1, Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i <;> norm_num [x],
    hx_uv, Or.inr rfl, fun j ↦ ?_⟩
  rw [norm_oneKnotSpline_benchmarkF1, benchmarkF1Map_apply, oneKnotSplineMap_apply,
    oneKnotSpline_benchmarkF1_eq_abs_add_eighth (hx_cd j), benchmarkF1_def]
  fin_cases j
  · norm_num [x]
  · change Real.sqrt |-1 / 4| - (|-1 / 4| + 1 / 8) = -1 * (-1) ^ 1 * (1 / 8)
    rw [show |-1 / 4| = (1 / 4 : ℝ) by norm_num, sqrt_quarter_eq]; norm_num
  · norm_num [x]

/-- Three-point Chebyshev alternation of `oneKnotSplineMap (-1) 1 (9 / 8) (-1) 2 0` for
`benchmarkF1Map` on the right subinterval `[0, 1]` at `![0, 1 / 4, 1]`. -/
theorem hasAtLeastAlternatingPointsOn_benchmarkF1_right :
    HasAtLeastAlternatingPointsOn 0 1 3 benchmarkF1Map
      (oneKnotSplineMap (-1) 1 (9 / 8) (-1) 2 0) := by
  rw [hasAtLeastAlternatingPointsOn_iff, hasAlternatingPointsOn_iff]
  let x : Fin 3 → ℝ := ![0, 1 / 4, 1]
  have hx_cd : ∀ j : Fin 3, x j ∈ Set.Icc (-1 : ℝ) 1 := fun j ↦ by fin_cases j <;> norm_num [x]
  have hx_uv : ∀ j : Fin 3, x j ∈ Set.Icc (0 : ℝ) 1 := fun j ↦ by fin_cases j <;> norm_num [x]
  refine ⟨x, hx_cd, -1, Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i <;> norm_num [x],
    hx_uv, Or.inr rfl, fun j ↦ ?_⟩
  rw [norm_oneKnotSpline_benchmarkF1, benchmarkF1Map_apply, oneKnotSplineMap_apply,
    oneKnotSpline_benchmarkF1_eq_abs_add_eighth (hx_cd j), benchmarkF1_def]
  fin_cases j
  · norm_num [x]
  · change Real.sqrt |1 / 4| - (|1 / 4| + 1 / 8) = -1 * (-1) ^ 1 * (1 / 8)
    rw [show |1 / 4| = (1 / 4 : ℝ) by norm_num, sqrt_quarter_eq]; norm_num
  · norm_num [x]

/-- Global optimality of `(a₀, a₁, a₂, θ) = (9 / 8, -1, 2, 0)` for `benchmarkF1Map` on `[-1, 1]`
via the two-subinterval sufficient optimality theorem. -/
theorem isBestOneKnotSpline_benchmarkF1 :
    IsBestOneKnotSpline (-1) 1 benchmarkF1Map (9 / 8) (-1) 2 0 :=
  isBestOneKnotSpline_of_sufficient_conditions (Or.inl ⟨hasTwoDistinctPiecesOn_benchmarkF1,
    hasAtLeastAlternatingPointsOn_benchmarkF1_left,
    hasAtLeastAlternatingPointsOn_benchmarkF1_right⟩)

/-- Exact best continuous one-knot spline Chebyshev error `1 / 8` for `benchmarkF1Map` on
`[-1, 1]`. -/
theorem bestOneKnotError_benchmarkF1 : bestOneKnotError (-1) 1 benchmarkF1Map = 1 / 8 :=
  (isBestOneKnotSpline_iff.mp isBestOneKnotSpline_benchmarkF1).2.symm.trans
    norm_oneKnotSpline_benchmarkF1

private lemma discreteChebyshevDev_benchmarkF1 :
    discreteChebyshevDev (by decide : 0 < 2001) benchmarkGrid
      (oneKnotSpline (-1) (9 / 8) (-1) 2 0) benchmarkF1 = 1 / 8 := by
  have hN : 0 < 2001 := by decide
  refine le_antisymm ((discreteChebyshevDev_le_iff hN _ _ _).mpr fun i ↦
    abs_oneKnotSpline_sub_benchmarkF1_le (benchmarkGrid_mem_Icc i)) ?_
  have hpt := abs_sub_le_discreteChebyshevDev hN benchmarkGrid
    (oneKnotSpline (-1) (9 / 8) (-1) 2 0) benchmarkF1 ⟨1000, by decide⟩
  rw [benchmarkGrid_thousand, oneKnotSpline_benchmarkF1_eq_abs_add_eighth (by norm_num),
    benchmarkF1_def, abs_zero, Real.sqrt_zero] at hpt
  norm_num at hpt
  exact hpt

/-- Global optimality of `(9 / 8, -1, 2, 0)` for `benchmarkF1` on the `h = 10⁻³` discretisation
grid `benchmarkGrid`, certified by discrete three-point alternation at indices
`![0, 750, 1000]` and `![1000, 1250, 2000]`. -/
theorem isBestDiscreteOneKnotSpline_benchmarkF1 :
    IsBestDiscreteOneKnotSpline (-1) 1 (by decide : 0 < 2001) benchmarkGrid benchmarkF1
      (9 / 8) (-1) 2 0 := by
  have hN : 0 < 2001 := by decide
  have haltL : HasAtLeastDiscreteAlternatingPointsOn hN benchmarkGrid (-1) 0 3 benchmarkF1
      (oneKnotSpline (-1) (9 / 8) (-1) 2 0) := by
    rw [hasAtLeastDiscreteAlternatingPointsOn_iff, hasDiscreteAlternatingPointsOn_iff]
    let idx : Fin 3 → Fin 2001 := ![⟨0, by decide⟩, ⟨750, by decide⟩, ⟨1000, by decide⟩]
    refine ⟨idx, -1, Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
        fin_cases i <;> norm_num [idx, benchmarkGrid_def],
      fun j ↦ by fin_cases j <;> norm_num [idx, benchmarkGrid_def], Or.inr rfl, fun j ↦ ?_⟩
    rw [discreteChebyshevDev_benchmarkF1,
      oneKnotSpline_benchmarkF1_eq_abs_add_eighth (benchmarkGrid_mem_Icc (idx j)),
      benchmarkF1_def]
    fin_cases j
    · norm_num [idx, benchmarkGrid_def]
    · dsimp only
      have hg : benchmarkGrid (idx ⟨1, by decide⟩) = -1 / 4 := by norm_num [idx, benchmarkGrid_def]
      rw [hg, show |-1 / 4| = (1 / 4 : ℝ) by norm_num, sqrt_quarter_eq]; norm_num
    · norm_num [idx, benchmarkGrid_def]
  have haltR : HasAtLeastDiscreteAlternatingPointsOn hN benchmarkGrid 0 1 3 benchmarkF1
      (oneKnotSpline (-1) (9 / 8) (-1) 2 0) := by
    rw [hasAtLeastDiscreteAlternatingPointsOn_iff, hasDiscreteAlternatingPointsOn_iff]
    let idx : Fin 3 → Fin 2001 := ![⟨1000, by decide⟩, ⟨1250, by decide⟩, ⟨2000, by decide⟩]
    refine ⟨idx, -1, Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
        fin_cases i <;> norm_num [idx, benchmarkGrid_def],
      fun j ↦ by fin_cases j <;> norm_num [idx, benchmarkGrid_def], Or.inr rfl, fun j ↦ ?_⟩
    rw [discreteChebyshevDev_benchmarkF1,
      oneKnotSpline_benchmarkF1_eq_abs_add_eighth (benchmarkGrid_mem_Icc (idx j)),
      benchmarkF1_def]
    fin_cases j
    · norm_num [idx, benchmarkGrid_def]
    · dsimp only
      have hg : benchmarkGrid (idx ⟨1, by decide⟩) = 1 / 4 := by norm_num [idx, benchmarkGrid_def]
      rw [hg, show |1 / 4| = (1 / 4 : ℝ) by norm_num, sqrt_quarter_eq]; norm_num
    · norm_num [idx, benchmarkGrid_def]
  exact isBestDiscreteOneKnotSpline_of_sufficient_conditions hN
    (Or.inl ⟨hasTwoDistinctPiecesOn_benchmarkF1, haltL, haltR⟩)

/-- Exact best discretised one-knot spline error `1 / 8 = 0.125` for `benchmarkF1` on
`benchmarkGrid`. -/
theorem bestDiscreteOneKnotError_benchmarkF1 :
    bestDiscreteOneKnotError (-1) 1 (by decide : 0 < 2001) benchmarkGrid benchmarkF1 = 1 / 8 :=
  (isBestDiscreteOneKnotSpline_iff.mp isBestDiscreteOneKnotSpline_benchmarkF1).2.symm.trans
    discreteChebyshevDev_benchmarkF1

/-- Exact combined Big-`M` MILP optimal value `1 / 8 = 0.125` for `benchmarkF1` on `benchmarkGrid`
with Big-`M` constant `M = 300`. -/
theorem min_milpOptValue_benchmarkF1 :
    min (maxMILPOptValue benchmarkGrid benchmarkF1 300)
      (minMILPOptValue benchmarkGrid benchmarkF1 300) = 1 / 8 := by
  rw [min_milpOptValue_eq_bestDiscreteOneKnotError (by norm_num : (-1 : ℝ) ≤ 1)
    (by decide : 0 < 2001) benchmarkGrid_mem_Icc isBestDiscreteOneKnotSpline_benchmarkF1,
    bestDiscreteOneKnotError_benchmarkF1]
  intro i
  rw [sub_zero, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  linarith [abs_le.mpr (benchmarkGrid_mem_Icc i)]

/-- Exact maximum-MILP optimal value `1 / 8 = 0.125` for `benchmarkF1` on `benchmarkGrid` with
`M = 300`. -/
theorem maxMILPOptValue_benchmarkF1 :
    maxMILPOptValue benchmarkGrid benchmarkF1 300 = 1 / 8 := by
  have hN : 0 < 2001 := by decide
  refine le_antisymm ?_ ?_
  · have hfeas : ∃ cVar zBin : Fin 2001 → ℝ,
        IsMaxMILPFeasible benchmarkGrid benchmarkF1 300 (-1) (1 / 8) 1 (1 / 8) (1 / 8)
          cVar zBin := by
      rw [exists_isMaxMILPFeasible_iff]
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
      · rw [show (-1 * benchmarkGrid i + 1 / 8) - (1 * benchmarkGrid i + 1 / 8) =
          -(2 * benchmarkGrid i) by ring, abs_neg, abs_mul,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        linarith [abs_le.mpr (benchmarkGrid_mem_Icc i)]
      · rw [← oneKnotSpline_benchmarkF1_eq_maxTwoAffine (benchmarkGrid_mem_Icc i)]
        exact abs_oneKnotSpline_sub_benchmarkF1_le (benchmarkGrid_mem_Icc i)
    obtain ⟨cVar, zBin, h⟩ := hfeas
    exact maxMILPOptValue_le_of_isMaxMILPFeasible hN h
  · calc (1 / 8 : ℝ)
      _ = bestDiscreteOneKnotError (-1) 1 hN benchmarkGrid benchmarkF1 :=
        bestDiscreteOneKnotError_benchmarkF1.symm
      _ ≤ bestDiscreteMaxAffineError hN benchmarkGrid benchmarkF1 := by
        rw [bestDiscreteOneKnotError_eq_min_max_min (by norm_num) hN benchmarkGrid_mem_Icc]
        exact min_le_left _ _
      _ ≤ maxMILPOptValue benchmarkGrid benchmarkF1 300 :=
        bestDiscreteMaxAffineError_le_maxMILPOptValue hN benchmarkGrid benchmarkF1 (by norm_num)

private lemma exists_grid_half_le_reluHiddenNet_one_benchmarkF1 (w₁ b₁ w₂ : Fin 1 → ℝ) (b₂ : ℝ) :
    ∃ i : Fin 2001,
      1 / 2 ≤ |reluHiddenNet w₁ b₁ w₂ b₂ (benchmarkGrid i) - benchmarkF1 (benchmarkGrid i)| := by
  by_contra! hlt
  obtain ⟨lam, hlam0, hlam1, hcomb⟩ := exists_convex_comb_reluHiddenNet_one w₁ b₁ w₂ b₂
  have hL := abs_lt.mp (benchmarkGrid_zero ▸ hlt 0)
  have hM := abs_lt.mp (benchmarkGrid_thousand ▸ hlt ⟨1000, by decide⟩)
  have hR := abs_lt.mp (benchmarkGrid_last ▸ hlt ⟨2000, by decide⟩)
  rw [benchmarkF1_def, abs_neg, abs_one, Real.sqrt_one] at hL
  rw [benchmarkF1_def, abs_zero, Real.sqrt_zero, sub_zero] at hM
  rw [benchmarkF1_def, abs_one, Real.sqrt_one] at hR
  nlinarith

/-- **Width-one ReLU network discretised error lower bound on `f₁`**: every one-hidden-node ReLU
neural network without a skip connection (`reluHiddenNet w₁ b₁ w₂ b₂`, `n = 1`) has discretised
Chebyshev deviation at least `1 / 2 = 0.5` on `benchmarkGrid` for `benchmarkF1`. -/
theorem half_le_discreteChebyshevDev_reluHiddenNet_one_benchmarkF1 (w₁ b₁ w₂ : Fin 1 → ℝ)
    (b₂ : ℝ) :
    1 / 2 ≤ discreteChebyshevDev (by decide : 0 < 2001) benchmarkGrid
      (reluHiddenNet w₁ b₁ w₂ b₂) benchmarkF1 := by
  obtain ⟨i, hi⟩ := exists_grid_half_le_reluHiddenNet_one_benchmarkF1 w₁ b₁ w₂ b₂
  exact hi.trans (abs_sub_le_discreteChebyshevDev (by decide : 0 < 2001) benchmarkGrid
    (reluHiddenNet w₁ b₁ w₂ b₂) benchmarkF1 i)

/-- **Width-one ReLU network continuous error lower bound on `f₁`**: every one-hidden-node ReLU
neural network `reluHiddenNet w₁ b₁ w₂ b₂` (`n = 1`) has uniform Chebyshev error at least `1 / 2`
for `benchmarkF1Map` on `[-1, 1]`. -/
theorem half_le_norm_reluHiddenNet_one_benchmarkF1 (w₁ b₁ w₂ : Fin 1 → ℝ) (b₂ : ℝ) :
    1 / 2 ≤ ‖(⟨reluHiddenNet w₁ b₁ w₂ b₂ ∘ Subtype.val,
      (continuous_reluHiddenNet w₁ b₁ w₂ b₂).comp continuous_subtype_val⟩ :
        C(Set.Icc (-1 : ℝ) 1, ℝ)) - benchmarkF1Map‖ := by
  obtain ⟨i, hi⟩ := exists_grid_half_le_reluHiddenNet_one_benchmarkF1 w₁ b₁ w₂ b₂
  let G : C(Set.Icc (-1 : ℝ) 1, ℝ) :=
    ⟨reluHiddenNet w₁ b₁ w₂ b₂ ∘ Subtype.val,
      (continuous_reluHiddenNet w₁ b₁ w₂ b₂).comp continuous_subtype_val⟩
  refine hi.trans ?_
  simpa [G, Real.norm_eq_abs] using
    ContinuousMap.norm_coe_le_norm (G - benchmarkF1Map) ⟨benchmarkGrid i, benchmarkGrid_mem_Icc i⟩

/-- Exact attainment of the width-one ReLU lower bound `1 / 2` on `benchmarkF1Map` by the constant
width-one ReLU network `reluHiddenNet 0 0 0 (1 / 2)`. -/
theorem norm_const_half_reluHiddenNet_one_benchmarkF1 :
    ‖(⟨reluHiddenNet (0 : Fin 1 → ℝ) 0 0 (1 / 2) ∘ Subtype.val,
      (continuous_reluHiddenNet 0 0 0 (1 / 2)).comp continuous_subtype_val⟩ :
        C(Set.Icc (-1 : ℝ) 1, ℝ)) - benchmarkF1Map‖ = 1 / 2 := by
  refine le_antisymm ((ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_)
    (half_le_norm_reluHiddenNet_one_benchmarkF1 0 0 0 (1 / 2))
  simp only [ContinuousMap.sub_apply, ContinuousMap.coe_mk, Function.comp_apply,
    reluHiddenNet_def, Fin.sum_univ_one, Pi.zero_apply, zero_mul, zero_add, benchmarkF1Map_apply,
    benchmarkF1_def, Real.norm_eq_abs, abs_le]
  have h0 : 0 ≤ Real.sqrt |t.1| := Real.sqrt_nonneg |t.1|
  have h1 : Real.sqrt |t.1| ≤ 1 := Real.sqrt_le_one.mpr (abs_le.mpr t.2)
  exact ⟨by linarith, by linarith⟩

/-! ### 3. Exact Single-Piece Optimal Spline and MILP Value for `f₃(t) = sin(2π t)` -/

private lemma benchmarkF3_eval_quarters :
    benchmarkF3 (-3 / 4) = 1 ∧ benchmarkF3 (-1 / 4) = -1 ∧
      benchmarkF3 (1 / 4) = 1 ∧ benchmarkF3 (3 / 4) = -1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [benchmarkF3_def, show 2 * Real.pi * (-3 / 4) = -(Real.pi / 2 + Real.pi) by ring,
      Real.sin_neg, Real.sin_add_pi, Real.sin_pi_div_two, neg_neg]
  · rw [benchmarkF3_def, show 2 * Real.pi * (-1 / 4) = -(Real.pi / 2) by ring,
      Real.sin_neg, Real.sin_pi_div_two]
  · rw [benchmarkF3_def, show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  · rw [benchmarkF3_def, show 2 * Real.pi * (3 / 4) = Real.pi / 2 + Real.pi by ring,
      Real.sin_add_pi, Real.sin_pi_div_two]

/-- Exact uniform error `1` of the identically zero spline `oneKnotSplineMap (-1) 1 0 0 0 θ` for
`benchmarkF3Map` on `[-1, 1]`. -/
theorem norm_oneKnotSpline_zero_benchmarkF3 (θ : ℝ) :
    ‖oneKnotSplineMap (-1) 1 0 0 0 θ - benchmarkF3Map‖ = 1 := by
  refine le_antisymm ((ContinuousMap.norm_le _ zero_le_one).mpr fun t ↦ ?_) ?_
  · simp only [ContinuousMap.sub_apply, oneKnotSplineMap_apply, oneKnotSpline_def, zero_mul,
      add_zero, zero_sub, benchmarkF3Map_apply, benchmarkF3_def, Real.norm_eq_abs, abs_neg]
    exact Real.abs_sin_le_one _
  · have hmem : (1 / 4 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
    have hpt := ContinuousMap.norm_coe_le_norm
      (oneKnotSplineMap (-1) 1 0 0 0 θ - benchmarkF3Map) ⟨1 / 4, hmem⟩
    have hval : ‖(oneKnotSplineMap (-1) 1 0 0 0 θ - benchmarkF3Map) ⟨1 / 4, hmem⟩‖ = 1 := by
      simp only [ContinuousMap.sub_apply, oneKnotSplineMap_apply, benchmarkF3Map_apply,
        oneKnotSpline_def, Real.norm_eq_abs]
      rw [benchmarkF3_eval_quarters.2.2.1]; norm_num
    linarith

/-- Four-point Chebyshev alternation of the single-piece zero spline `oneKnotSplineMap (-1) 1 0 0 0
θ` for `benchmarkF3Map` on `[-1, 1]` at `![-3 / 4, -1 / 4, 1 / 4, 3 / 4]`. -/
theorem hasAtLeastAlternatingPointsOn_benchmarkF3 (θ : ℝ) :
    HasAtLeastAlternatingPointsOn (-1) 1 4 benchmarkF3Map (oneKnotSplineMap (-1) 1 0 0 0 θ) := by
  rw [hasAtLeastAlternatingPointsOn_iff, hasAlternatingPointsOn_iff]
  let x : Fin 4 → ℝ := ![-3 / 4, -1 / 4, 1 / 4, 3 / 4]
  have hx : ∀ j : Fin 4, x j ∈ Set.Icc (-1 : ℝ) 1 := fun j ↦ by fin_cases j <;> norm_num [x]
  rcases benchmarkF3_eval_quarters with ⟨hq0, hq1, hq2, hq3⟩
  refine ⟨x, hx, 1, Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i <;> norm_num [x],
    hx, Or.inl rfl, fun j ↦ ?_⟩
  rw [norm_oneKnotSpline_zero_benchmarkF3 θ, benchmarkF3Map_apply, oneKnotSplineMap_apply,
    oneKnotSpline_def]
  fin_cases j
  · change benchmarkF3 (-3 / 4) - _ = _; rw [hq0]; norm_num
  · change benchmarkF3 (-1 / 4) - _ = _; rw [hq1]; norm_num
  · change benchmarkF3 (1 / 4) - _ = _; rw [hq2]; norm_num
  · change benchmarkF3 (3 / 4) - _ = _; rw [hq3]; norm_num

/-- Global optimality of the single-piece zero spline `(0, 0, 0, θ)` for `benchmarkF3Map` on
`[-1, 1]` for every `θ ∈ Set.Icc (-1 : ℝ) 1`. -/
theorem isBestOneKnotSpline_benchmarkF3 {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) :
    IsBestOneKnotSpline (-1) 1 benchmarkF3Map 0 0 0 θ :=
  isBestOneKnotSpline_of_sufficient_conditions (Or.inr
    ⟨hθ, isSinglePieceOn_oneKnotSpline_zero (-1) 1 0 0 θ,
      hasAtLeastAlternatingPointsOn_benchmarkF3 θ⟩)

/-- Exact best continuous one-knot spline error `1` for `benchmarkF3Map` on `[-1, 1]`. -/
theorem bestOneKnotError_benchmarkF3 : bestOneKnotError (-1) 1 benchmarkF3Map = 1 :=
  (isBestOneKnotSpline_iff.mp (isBestOneKnotSpline_benchmarkF3 (θ := 0) (by norm_num))).2.symm.trans
    (norm_oneKnotSpline_zero_benchmarkF3 0)

private lemma discreteChebyshevDev_zero_benchmarkF3 (θ : ℝ) :
    discreteChebyshevDev (by decide : 0 < 2001) benchmarkGrid
      (oneKnotSpline (-1) 0 0 0 θ) benchmarkF3 = 1 := by
  have hN : 0 < 2001 := by decide
  refine le_antisymm ?_ ?_
  · rw [discreteChebyshevDev_le_iff]
    intro i
    simp only [oneKnotSpline_def, zero_mul, add_zero, zero_sub, abs_neg, benchmarkF3_def]
    exact Real.abs_sin_le_one _
  · have hpt := abs_sub_le_discreteChebyshevDev hN benchmarkGrid
      (oneKnotSpline (-1) 0 0 0 θ) benchmarkF3 ⟨1250, by decide⟩
    have hg : benchmarkGrid ⟨1250, by decide⟩ = 1 / 4 := by norm_num [benchmarkGrid_def]
    rw [hg, oneKnotSpline_def, benchmarkF3_eval_quarters.2.2.1] at hpt
    norm_num at hpt
    exact hpt

/-- Global optimality of `(0, 0, 0, θ)` for `benchmarkF3` on `benchmarkGrid` for every
`θ ∈ Set.Icc (-1 : ℝ) 1`, certified by four-point discrete alternation at grid indices
`![250, 750, 1250, 1750]`. -/
theorem isBestDiscreteOneKnotSpline_benchmarkF3 {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) :
    IsBestDiscreteOneKnotSpline (-1) 1 (by decide : 0 < 2001) benchmarkGrid benchmarkF3
      0 0 0 θ := by
  have hN : 0 < 2001 := by decide
  rcases benchmarkF3_eval_quarters with ⟨hq0, hq1, hq2, hq3⟩
  have halt : HasAtLeastDiscreteAlternatingPointsOn hN benchmarkGrid (-1) 1 4 benchmarkF3
      (oneKnotSpline (-1) 0 0 0 θ) := by
    rw [hasAtLeastDiscreteAlternatingPointsOn_iff, hasDiscreteAlternatingPointsOn_iff]
    let idx : Fin 4 → Fin 2001 :=
      ![⟨250, by decide⟩, ⟨750, by decide⟩, ⟨1250, by decide⟩, ⟨1750, by decide⟩]
    refine ⟨idx, 1, Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
        fin_cases i <;> norm_num [idx, benchmarkGrid_def],
      fun j ↦ by fin_cases j <;> norm_num [idx, benchmarkGrid_def], Or.inl rfl, fun j ↦ ?_⟩
    rw [discreteChebyshevDev_zero_benchmarkF3 θ, oneKnotSpline_def]
    fin_cases j <;> dsimp only
    · have hg : benchmarkGrid (idx ⟨0, by decide⟩) = -3 / 4 := by norm_num [idx, benchmarkGrid_def]
      rw [hg, hq0]; norm_num
    · have hg : benchmarkGrid (idx ⟨1, by decide⟩) = -1 / 4 := by norm_num [idx, benchmarkGrid_def]
      rw [hg, hq1]; norm_num
    · have hg : benchmarkGrid (idx ⟨2, by decide⟩) = 1 / 4 := by norm_num [idx, benchmarkGrid_def]
      rw [hg, hq2]; norm_num
    · have hg : benchmarkGrid (idx ⟨3, by decide⟩) = 3 / 4 := by norm_num [idx, benchmarkGrid_def]
      rw [hg, hq3]; norm_num
  exact isBestDiscreteOneKnotSpline_of_sufficient_conditions hN
    (Or.inr ⟨hθ, isSinglePieceOn_oneKnotSpline_zero (-1) 1 0 0 θ, halt⟩)

/-- Exact best discretised one-knot spline error `1` for `benchmarkF3` on `benchmarkGrid`. -/
theorem bestDiscreteOneKnotError_benchmarkF3 :
    bestDiscreteOneKnotError (-1) 1 (by decide : 0 < 2001) benchmarkGrid benchmarkF3 = 1 :=
  (isBestDiscreteOneKnotSpline_iff.mp
    (isBestDiscreteOneKnotSpline_benchmarkF3 (θ := 0) (by norm_num))).2.symm.trans
    (discreteChebyshevDev_zero_benchmarkF3 0)

/-- Exact combined Big-`M` MILP optimal value `1` for `benchmarkF3` on `benchmarkGrid` with
`M = 10 ^ 4`. -/
theorem min_milpOptValue_benchmarkF3 :
    min (maxMILPOptValue benchmarkGrid benchmarkF3 (10 ^ 4))
      (minMILPOptValue benchmarkGrid benchmarkF3 (10 ^ 4)) = 1 := by
  rw [min_milpOptValue_eq_bestDiscreteOneKnotError (by norm_num : (-1 : ℝ) ≤ 1)
    (by decide : 0 < 2001) benchmarkGrid_mem_Icc
    (isBestDiscreteOneKnotSpline_benchmarkF3 (θ := 0) (by norm_num)),
    bestDiscreteOneKnotError_benchmarkF3]
  intro i
  norm_num

/-! ### 4. Global Optimum and Non-Necessity Analysis for `f₂(t) = √|t - 3 / 4|` -/

private lemma abs_benchmarkF2_sub_right_chebyshev_le {t : ℝ} (ht : t ∈ Set.Icc (3 / 4 : ℝ) 1) :
    |benchmarkF2 t - (2 * (t - 3 / 4) + 1 / 16)| ≤ 1 / 16 := by
  have hnonneg : 0 ≤ t - 3 / 4 := by linarith [ht.1]
  have hle_quarter : t - 3 / 4 ≤ (1 / 2 : ℝ) ^ 2 := by linarith [ht.2]
  rw [benchmarkF2_def, abs_of_nonneg hnonneg]
  set u : ℝ := Real.sqrt (t - 3 / 4)
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hu_half : u ≤ 1 / 2 :=
    (Real.sqrt_le_sqrt hle_quarter).trans_eq (Real.sqrt_sq (by norm_num))
  have hu_sq : u ^ 2 = t - 3 / 4 := Real.sq_sqrt hnonneg
  rw [← hu_sq, abs_le]
  constructor <;> nlinarith [sq_nonneg (u - 1 / 4)]

private lemma abs_oneKnotSpline_sub_benchmarkF2_le {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    |oneKnotSpline (-1) (9 * Real.sqrt 7 / 16) (-(2 * Real.sqrt 7 / 7))
      (2 + 2 * Real.sqrt 7 / 7) (3 / 4) t - benchmarkF2 t| ≤ Real.sqrt 7 / 16 := by
  set s7 : ℝ := Real.sqrt 7
  have hs7_pos : 0 < s7 := Real.sqrt_pos.mpr (by norm_num)
  have hs7_sq : s7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  rcases le_total t (3 / 4) with htL | htR
  · rw [oneKnotSpline_of_mem_left ⟨ht.1, htL⟩, benchmarkF2_def,
      abs_of_nonpos (by linarith : t - 3 / 4 ≤ 0), show -(t - 3 / 4) = 3 / 4 - t by ring]
    have hnonneg : 0 ≤ 3 / 4 - t := by linarith
    have hle_top : 3 / 4 - t ≤ (s7 / 2) ^ 2 := by nlinarith [ht.1, hs7_sq]
    set u : ℝ := Real.sqrt (3 / 4 - t)
    have hu0 : 0 ≤ u := Real.sqrt_nonneg _
    have hu_hi : u ≤ s7 / 2 := (Real.sqrt_le_sqrt hle_top).trans_eq (Real.sqrt_sq (by positivity))
    have hu_sq : u ^ 2 = 3 / 4 - t := Real.sq_sqrt hnonneg
    have hrew : 9 * s7 / 16 + -(2 * s7 / 7) * (t - -1) - u =
        (2 * s7 / 7) * (u - s7 / 4) ^ 2 - s7 / 16 := by
      rw [show t = 3 / 4 - u ^ 2 by linarith]
      linear_combination ((1 / 7) * u - s7 / 56) * hs7_sq
    rw [hrew, abs_le]
    have hsq_le : (u - s7 / 4) ^ 2 ≤ 7 / 16 := by nlinarith [hs7_sq]
    constructor <;> nlinarith [sq_nonneg (u - s7 / 4)]
  · rw [oneKnotSpline_of_mem_right (by norm_num) ⟨htR, ht.2⟩, benchmarkF2_def,
      abs_of_nonneg (by linarith : 0 ≤ t - 3 / 4)]
    have hnonneg : 0 ≤ t - 3 / 4 := by linarith
    have hle_quarter : t - 3 / 4 ≤ (1 / 2 : ℝ) ^ 2 := by linarith [ht.2]
    set u : ℝ := Real.sqrt (t - 3 / 4)
    have hu0 : 0 ≤ u := Real.sqrt_nonneg _
    have hu_half : u ≤ 1 / 2 :=
      (Real.sqrt_le_sqrt hle_quarter).trans_eq (Real.sqrt_sq (by norm_num))
    have hu_sq : u ^ 2 = t - 3 / 4 := Real.sq_sqrt hnonneg
    have hs7_ge_one : 1 ≤ s7 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
    have hrew : 9 * s7 / 16 + -(2 * s7 / 7) * (t - -1) + (2 + 2 * s7 / 7) * (t - 3 / 4) - u =
        2 * (u - 1 / 4) ^ 2 - 1 / 8 + s7 / 16 := by
      rw [show t = 3 / 4 + u ^ 2 by linarith]; ring
    rw [hrew, abs_le]
    constructor <;> nlinarith [sq_nonneg (u - 1 / 4)]

/-- Exact uniform Chebyshev error `√7 / 16 ≈ 0.16536` of the optimal two-piece `max` spline at
internal knot `θ = 3 / 4` for `benchmarkF2Map` on `[-1, 1]`. -/
theorem norm_oneKnotSpline_benchmarkF2 :
    ‖oneKnotSplineMap (-1) 1 (9 * Real.sqrt 7 / 16) (-(2 * Real.sqrt 7 / 7))
      (2 + 2 * Real.sqrt 7 / 7) (3 / 4) - benchmarkF2Map‖ = Real.sqrt 7 / 16 := by
  refine le_antisymm ((ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_) ?_
  · simpa [Real.norm_eq_abs] using abs_oneKnotSpline_sub_benchmarkF2_le t.2
  · have hmem : (3 / 4 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
    have hpt := ContinuousMap.norm_coe_le_norm
      (oneKnotSplineMap (-1) 1 (9 * Real.sqrt 7 / 16) (-(2 * Real.sqrt 7 / 7))
        (2 + 2 * Real.sqrt 7 / 7) (3 / 4) - benchmarkF2Map) ⟨3 / 4, hmem⟩
    have hval : ‖(oneKnotSplineMap (-1) 1 (9 * Real.sqrt 7 / 16) (-(2 * Real.sqrt 7 / 7))
        (2 + 2 * Real.sqrt 7 / 7) (3 / 4) - benchmarkF2Map) ⟨3 / 4, hmem⟩‖ =
        Real.sqrt 7 / 16 := by
      simp only [ContinuousMap.sub_apply, oneKnotSplineMap_apply, benchmarkF2Map_apply,
        oneKnotSpline_of_mem_left (by norm_num : (3 / 4 : ℝ) ∈ Set.Icc (-1) (3 / 4)),
        benchmarkF2_def, sub_self, abs_zero, Real.sqrt_zero, sub_zero, Real.norm_eq_abs]
      rw [show 9 * Real.sqrt 7 / 16 + -(2 * Real.sqrt 7 / 7) * (3 / 4 - -1) =
        Real.sqrt 7 / 16 by ring, abs_of_pos (by positivity)]
    linarith

private lemma four_alternating_benchmarkF2_bounds :
    let x : Fin 4 → ℝ := ![-1, 5 / 16, 3 / 4, 1]
    let l₀ : ℝ →ᵃ[ℝ] ℝ := affineLine (-(2 * Real.sqrt 7 / 7)) (31 * Real.sqrt 7 / 112)
    StrictMono x ∧ (∀ j : Fin 4, x j ∈ Set.Icc (-1 : ℝ) 1) ∧
      (∀ j : Fin 3, Real.sqrt 7 / 16 ≤
        (-1 : ℝ) * (-1) ^ (j : ℕ) * (benchmarkF2 (x j.castSucc) - l₀ (x j.castSucc))) ∧
      Real.sqrt 7 / 16 < (-1 : ℝ) * (-1) ^ 3 * (benchmarkF2 (x 3) - l₀ (x 3)) := by
  intro x l₀
  have hs7_pos : 0 < Real.sqrt 7 := Real.sqrt_pos.mpr (by norm_num)
  have hs7_sq : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have hs7_lt_eight : Real.sqrt 7 < 8 := by nlinarith
  have hsqrt_7_4 : Real.sqrt (7 / 4 : ℝ) = Real.sqrt 7 / 2 := by
    rw [div_eq_mul_inv, Real.sqrt_mul (by norm_num),
      show (4 : ℝ)⁻¹ = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; ring
  have hsqrt_7_16 : Real.sqrt (7 / 16 : ℝ) = Real.sqrt 7 / 4 := by
    rw [div_eq_mul_inv, Real.sqrt_mul (by norm_num),
      show (16 : ℝ)⁻¹ = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; ring
  refine ⟨Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i <;> norm_num [x],
    fun j ↦ by fin_cases j <;> norm_num [x], ?_, ?_⟩
  · intro j
    fin_cases j
    · change Real.sqrt 7 / 16 ≤ (-1) * (-1) ^ 0 * (benchmarkF2 (-1) - l₀ (-1))
      rw [benchmarkF2_def, show |-1 - 3 / 4| = (7 / 4 : ℝ) by norm_num, hsqrt_7_4]
      simp only [l₀, affineLine_apply]; linarith
    · change Real.sqrt 7 / 16 ≤ (-1) * (-1) ^ 1 * (benchmarkF2 (5 / 16) - l₀ (5 / 16))
      rw [benchmarkF2_def, show |5 / 16 - 3 / 4| = (7 / 16 : ℝ) by norm_num, hsqrt_7_16]
      simp only [l₀, affineLine_apply]; linarith
    · change Real.sqrt 7 / 16 ≤ (-1) * (-1) ^ 2 * (benchmarkF2 (3 / 4) - l₀ (3 / 4))
      rw [benchmarkF2_def, sub_self, abs_zero, Real.sqrt_zero]
      simp only [l₀, affineLine_apply]; linarith
  · change Real.sqrt 7 / 16 < (-1) * (-1) ^ 3 * (benchmarkF2 1 - l₀ 1)
    rw [benchmarkF2_def, show |1 - 3 / 4| = (1 / 4 : ℝ) by norm_num, sqrt_quarter_eq]
    simp only [l₀, affineLine_apply]; linarith

/-- Exact global best one-knot spline Chebyshev error `√7 / 16` for `benchmarkF2Map` on `[-1, 1]`.
-/
theorem bestOneKnotError_benchmarkF2 :
    bestOneKnotError (-1) 1 benchmarkF2Map = Real.sqrt 7 / 16 := by
  rcases four_alternating_benchmarkF2_bounds with ⟨hx_mono, hx_cd, halt3, hstrict⟩
  refine le_antisymm ?_ ?_
  · exact (bestOneKnotError_le benchmarkF2Map (9 * Real.sqrt 7 / 16) (-(2 * Real.sqrt 7 / 7))
      (2 + 2 * Real.sqrt 7 / 7) (by norm_num : (3 / 4 : ℝ) ∈ Set.Icc (-1) 1)).trans_eq
      norm_oneKnotSpline_benchmarkF2
  · refine le_bestOneKnotError_of_four_alternating_affine benchmarkF2Map hx_mono hx_cd
      (affineLine (-(2 * Real.sqrt 7 / 7)) (31 * Real.sqrt 7 / 112)) (Or.inr rfl) fun j ↦ ?_
    fin_cases j
    · exact halt3 0
    · exact halt3 1
    · exact halt3 2
    · exact hstrict.le

/-- Global optimality of `(9 * √7 / 16, -2 * √7 / 7, 2 + 2 * √7 / 7, 3 / 4)` (`max` of two
distinct affine pieces at knot `θ = 3 / 4 = 0.75`) for `benchmarkF2Map` on `[-1, 1]`. -/
theorem isBestOneKnotSpline_benchmarkF2 :
    HasTwoDistinctPiecesOn (-1) 1 (3 / 4)
      (oneKnotSpline (-1) (9 * Real.sqrt 7 / 16) (-(2 * Real.sqrt 7 / 7))
        (2 + 2 * Real.sqrt 7 / 7) (3 / 4)) ∧
      IsBestOneKnotSpline (-1) 1 benchmarkF2Map (9 * Real.sqrt 7 / 16) (-(2 * Real.sqrt 7 / 7))
        (2 + 2 * Real.sqrt 7 / 7) (3 / 4) := by
  have ha₂_pos : 0 < 2 + 2 * Real.sqrt 7 / 7 := by positivity
  exact ⟨(hasTwoDistinctPiecesOn_oneKnotSpline_iff (by norm_num) _ _ _).mpr ha₂_pos.ne',
    isBestOneKnotSpline_iff.mpr
      ⟨by norm_num, norm_oneKnotSpline_benchmarkF2.trans bestOneKnotError_benchmarkF2.symm⟩⟩

/-- **Sharp knot-location lower bound for `f₂`**: every globally optimal one-knot linear spline
`(a₀, a₁, a₂, θ)` for `benchmarkF2Map` on `[-1, 1]` satisfies `3 / 4 ≤ θ`. -/
theorem three_quarters_le_knot_of_isBestOneKnotSpline_benchmarkF2 {a₀ a₁ a₂ θ : ℝ}
    (hbest : IsBestOneKnotSpline (-1) 1 benchmarkF2Map a₀ a₁ a₂ θ) : 3 / 4 ≤ θ := by
  rcases isBestOneKnotSpline_iff.mp hbest with ⟨hθ, hnorm⟩
  rw [bestOneKnotError_benchmarkF2] at hnorm
  rcases four_alternating_benchmarkF2_bounds with ⟨hx_mono, hx_cd, halt3, hstrict⟩
  let l₁ : ℝ →ᵃ[ℝ] ℝ := affineLine a₁ (a₀ + a₁)
  let l₂ : ℝ →ᵃ[ℝ] ℝ := affineLine (a₁ + a₂) (a₀ + a₁ - a₂ * θ)
  have hjoin : l₁ θ = l₂ θ := by simp [l₁, l₂]; ring
  refine knot_ge_of_four_alternating_strict_last
    (affineLine (-(2 * Real.sqrt 7 / 7)) (31 * Real.sqrt 7 / 112)) l₁ l₂ hjoin hx_mono
    (fun j ↦ benchmarkF2 (![-1, 5 / 16, 3 / 4, 1] j)) (Or.inr rfl) halt3 hstrict fun j ↦ ?_
  set xj : ℝ := ![-1, 5 / 16, 3 / 4, 1] j
  have hxj : xj ∈ Set.Icc (-1 : ℝ) 1 := hx_cd j
  have heval : (if xj ≤ θ then l₁ xj else l₂ xj) = oneKnotSpline (-1) a₀ a₁ a₂ θ xj := by
    split_ifs with hle
    · rw [oneKnotSpline_of_mem_left ⟨hxj.1, hle⟩]; simp [l₁]; ring
    · rw [oneKnotSpline_of_mem_right hθ.1 ⟨le_of_not_ge hle, hxj.2⟩]; simp [l₂]; ring
  rw [heval, abs_sub_comm]
  have hpt := ContinuousMap.norm_coe_le_norm (oneKnotSplineMap (-1) 1 a₀ a₁ a₂ θ - benchmarkF2Map)
    ⟨xj, hxj⟩
  rw [hnorm] at hpt
  simpa [Real.norm_eq_abs] using hpt

/-- **Impossibility of subinterval three-point alternation on `f₂` (continuous)**: no one-knot
linear spline `oneKnotSplineMap (-1) 1 a₀ a₁ a₂ θ` (`θ ∈ [-1, 1]`) has three alternating extreme
points for `benchmarkF2Map` on both `[-1, θ]` and `[θ, 1]`. -/
theorem not_subinterval_three_alternating_benchmarkF2 {a₀ a₁ a₂ θ : ℝ}
    (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) :
    ¬ (HasAtLeastAlternatingPointsOn (-1) θ 3 benchmarkF2Map
          (oneKnotSplineMap (-1) 1 a₀ a₁ a₂ θ) ∧
        HasAtLeastAlternatingPointsOn θ 1 3 benchmarkF2Map
          (oneKnotSplineMap (-1) 1 a₀ a₁ a₂ θ)) := by
  rintro ⟨haltL, haltR⟩
  have hbest := isBestOneKnotSpline_of_subinterval_alternating hθ haltL haltR
  have hθ_ge : 3 / 4 ≤ θ := three_quarters_le_knot_of_isBestOneKnotSpline_benchmarkF2 hbest
  have hnorm : ‖oneKnotSplineMap (-1) 1 a₀ a₁ a₂ θ - benchmarkF2Map‖ = Real.sqrt 7 / 16 :=
    (isBestOneKnotSpline_iff.mp hbest).2.trans bestOneKnotError_benchmarkF2
  obtain ⟨y, hy_cd, σ, hy_mono, hy_θ1, hσ, halt⟩ :=
    (hasAtLeastAlternatingPointsOn_iff.trans hasAlternatingPointsOn_iff).mp haltR
  let l₂ : ℝ →ᵃ[ℝ] ℝ := affineLine (a₁ + a₂) (a₀ + a₁ - a₂ * θ)
  let g : ℝ →ᵃ[ℝ] ℝ := affineLine 2 (-23 / 16)
  have halt' : ∀ j : Fin 3,
      Real.sqrt 7 / 16 ≤ σ * (-1) ^ (j : ℕ) * (benchmarkF2 (y j) - l₂ (y j)) := fun j ↦ by
    have hsj : oneKnotSpline (-1) a₀ a₁ a₂ θ (y j) = l₂ (y j) := by
      rw [oneKnotSpline_of_mem_right hθ.1 (hy_θ1 j)]; simp [l₂]; ring
    have hj := halt j
    rw [benchmarkF2Map_apply, oneKnotSplineMap_apply, hsj, hnorm] at hj
    exact mul_sign_le_of_eq hσ j hj
  obtain ⟨j, hj⟩ := exists_le_abs_sub_affine_of_three_alternating l₂ g hy_mono
    (fun j ↦ benchmarkF2 (y j)) hσ halt'
  have hy_right : y j ∈ Set.Icc (3 / 4 : ℝ) 1 := ⟨hθ_ge.trans (hy_θ1 j).1, (hy_θ1 j).2⟩
  have hg_eq : g (y j) = 2 * (y j - 3 / 4) + 1 / 16 := by simp [g]; ring
  have hhi : |benchmarkF2 (y j) - g (y j)| ≤ 1 / 16 := by
    rw [hg_eq]; exact abs_benchmarkF2_sub_right_chebyshev_le hy_right
  have hs7_le_one : Real.sqrt 7 ≤ 1 := by linarith [hj.trans hhi]
  have hs7_sq : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  nlinarith [Real.sqrt_nonneg 7]

private lemma singlePiece_error_benchmarkF2_gt {s : ℝ → ℝ} (hsingle : IsSinglePieceOn (-1) 1 s)
    {E : ℝ} (hL : |s (-1) - benchmarkF2 (-1)| ≤ E) (hM : |s (3 / 4) - benchmarkF2 (3 / 4)| ≤ E)
    (hR : |s 1 - benchmarkF2 1| ≤ E) : Real.sqrt 7 / 16 < E := by
  obtain ⟨l, hl⟩ := isSinglePieceOn_iff.mp hsingle
  have hsL : s (-1) = l (-1) := hl (by norm_num)
  have hsM : s (3 / 4) = l (3 / 4) := hl (by norm_num)
  have hsR : s 1 = l 1 := hl (by norm_num)
  have hcol : l (3 / 4) = (1 / 8 : ℝ) * l (-1) + (7 / 8 : ℝ) * l 1 := by
    have hmap := affine_convex_comb l (-1) 1 (7 / 8)
    rwa [show (1 - 7 / 8 : ℝ) * (-1) + 7 / 8 * 1 = 3 / 4 by norm_num,
      show (1 - 7 / 8 : ℝ) = 1 / 8 by norm_num] at hmap
  have hsqrt_7_4 : benchmarkF2 (-1) = Real.sqrt 7 / 2 := by
    rw [benchmarkF2_def, show |-1 - 3 / 4| = (7 / 4 : ℝ) by norm_num, div_eq_mul_inv,
      Real.sqrt_mul (by norm_num), show (4 : ℝ)⁻¹ = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]; ring
  have hfM : benchmarkF2 (3 / 4) = 0 := by
    rw [benchmarkF2_def, sub_self, abs_zero, Real.sqrt_zero]
  have hfR : benchmarkF2 1 = 1 / 2 := by
    rw [benchmarkF2_def, show |1 - 3 / 4| = (1 / 4 : ℝ) by norm_num, sqrt_quarter_eq]
  rw [hsL, hsqrt_7_4] at hL
  rw [hsM, hfM, sub_zero] at hM
  rw [hsR, hfR] at hR
  have hs7_pos : 0 < Real.sqrt 7 := Real.sqrt_pos.mpr (by norm_num)
  have hs7_sq : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have hs7_lt_seven : Real.sqrt 7 < 7 := by nlinarith
  linarith [abs_le.mp hL, abs_le.mp hM, abs_le.mp hR]

/-- **Non-necessity of the sufficient optimality conditions on `f₂` (continuous)**: for all
`(a₀, a₁, a₂, θ)`, neither branch of `isBestOneKnotSpline_of_sufficient_conditions` holds for
`benchmarkF2Map` on `[-1, 1]`, even though `benchmarkF2Map` admits a global best one-knot spline
(`isBestOneKnotSpline_benchmarkF2`). -/
theorem not_sufficient_conditions_benchmarkF2 (a₀ a₁ a₂ θ : ℝ) :
    ¬ ((HasTwoDistinctPiecesOn (-1) 1 θ (oneKnotSpline (-1) a₀ a₁ a₂ θ) ∧
          HasAtLeastAlternatingPointsOn (-1) θ 3 benchmarkF2Map
            (oneKnotSplineMap (-1) 1 a₀ a₁ a₂ θ) ∧
          HasAtLeastAlternatingPointsOn θ 1 3 benchmarkF2Map
            (oneKnotSplineMap (-1) 1 a₀ a₁ a₂ θ)) ∨
        (θ ∈ Set.Icc (-1 : ℝ) 1 ∧
          IsSinglePieceOn (-1) 1 (oneKnotSpline (-1) a₀ a₁ a₂ θ) ∧
          HasAtLeastAlternatingPointsOn (-1) 1 4 benchmarkF2Map
            (oneKnotSplineMap (-1) 1 a₀ a₁ a₂ θ))) := by
  rintro (⟨htwo, haltL, haltR⟩ | ⟨hθ, hsingle, halt4⟩)
  · exact not_subinterval_three_alternating_benchmarkF2
      (Set.Ioo_subset_Icc_self (hasTwoDistinctPiecesOn_iff.mp htwo).1) ⟨haltL, haltR⟩
  · have hbest := isBestOneKnotSpline_of_single_piece_four_alternating hθ hsingle halt4
    have hnorm : ‖oneKnotSplineMap (-1) 1 a₀ a₁ a₂ θ - benchmarkF2Map‖ = Real.sqrt 7 / 16 :=
      (isBestOneKnotSpline_iff.mp hbest).2.trans bestOneKnotError_benchmarkF2
    set S := oneKnotSplineMap (-1) 1 a₀ a₁ a₂ θ - benchmarkF2Map
    have hptL : |oneKnotSpline (-1) a₀ a₁ a₂ θ (-1) - benchmarkF2 (-1)| ≤ ‖S‖ := by
      simpa [S, Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm S ⟨-1, by norm_num⟩
    have hptM : |oneKnotSpline (-1) a₀ a₁ a₂ θ (3 / 4) - benchmarkF2 (3 / 4)| ≤ ‖S‖ := by
      simpa [S, Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm S ⟨3 / 4, by norm_num⟩
    have hptR : |oneKnotSpline (-1) a₀ a₁ a₂ θ 1 - benchmarkF2 1| ≤ ‖S‖ := by
      simpa [S, Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm S ⟨1, by norm_num⟩
    exact (singlePiece_error_benchmarkF2_gt hsingle hptL hptM hptR).ne hnorm.symm

/-- Rational lower bound `4 / 25 = 0.16 ≤ bestDiscreteOneKnotError` for `benchmarkF2` on the
`h = 10⁻³` discretisation grid `benchmarkGrid`, certified at grid indices `![0, 1312, 1750, 2000]`
(`t = ![-1, 0.312, 0.75, 1]`). -/
theorem four_twentyfifths_le_bestDiscreteOneKnotError_benchmarkF2 :
    4 / 25 ≤ bestDiscreteOneKnotError (-1) 1 (by decide : 0 < 2001) benchmarkGrid benchmarkF2 := by
  have hN : 0 < 2001 := by decide
  let idx : Fin 4 → Fin 2001 :=
    ![⟨0, by decide⟩, ⟨1312, by decide⟩, ⟨1750, by decide⟩, ⟨2000, by decide⟩]
  let l₀ : ℝ →ᵃ[ℝ] ℝ := affineLine (-(19 / 25)) (73 / 100)
  refine le_bestDiscreteOneKnotError_of_four_alternating_affine hN benchmarkGrid benchmarkF2
    (idx := idx)
    (Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i <;> norm_num [idx, benchmarkGrid_def])
    (fun j ↦ benchmarkGrid_mem_Icc (idx j)) l₀ (Or.inr rfl) fun j ↦ ?_
  fin_cases j <;> dsimp only
  · have hg : benchmarkGrid (idx ⟨0, by decide⟩) = -1 := by norm_num [idx, benchmarkGrid_def]
    have hsq : Real.sqrt (7 / 4 : ℝ) ≤ 133 / 100 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [hg, benchmarkF2_def, show |-1 - 3 / 4| = (7 / 4 : ℝ) by norm_num]
    simp only [l₀, affineLine_apply]; linarith
  · have hg : benchmarkGrid (idx ⟨1, by decide⟩) = 39 / 125 := by norm_num [idx, benchmarkGrid_def]
    have hsq : (8161 / 12500 : ℝ) ≤ Real.sqrt (219 / 500 : ℝ) := Real.le_sqrt_of_sq_le (by norm_num)
    rw [hg, benchmarkF2_def, show |39 / 125 - 3 / 4| = (219 / 500 : ℝ) by norm_num]
    simp only [l₀, affineLine_apply]; linarith
  · have hg : benchmarkGrid (idx ⟨2, by decide⟩) = 3 / 4 := by norm_num [idx, benchmarkGrid_def]
    rw [hg, benchmarkF2_def, sub_self, abs_zero, Real.sqrt_zero]
    simp only [l₀, affineLine_apply]; linarith
  · have hg : benchmarkGrid (idx ⟨3, by decide⟩) = 1 := by norm_num [idx, benchmarkGrid_def]
    rw [hg, benchmarkF2_def, show |1 - 3 / 4| = (1 / 4 : ℝ) by norm_num, sqrt_quarter_eq]
    simp only [l₀, affineLine_apply]; linarith

private lemma abs_benchmarkF2_sub_left_grid_lt {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) (749 / 1000)) :
    |benchmarkF2 t - (-(37 / 50) * (t - 3 / 4) + 9 / 50)| < 4 / 25 := by
  have hlo : (316 / 10000 : ℝ) ^ 2 ≤ 3 / 4 - t := by
    calc (316 / 10000 : ℝ) ^ 2 ≤ 1 / 1000 := by norm_num
      _ ≤ 3 / 4 - t := by linarith [ht.2]
  have hhi : 3 / 4 - t ≤ (1323 / 1000 : ℝ) ^ 2 := by
    calc 3 / 4 - t ≤ 7 / 4 := by linarith [ht.1]
      _ ≤ (1323 / 1000 : ℝ) ^ 2 := by norm_num
  have hnonneg : 0 ≤ 3 / 4 - t := by linarith [ht.2]
  rw [benchmarkF2_def, abs_of_nonpos (by linarith [ht.2] : t - 3 / 4 ≤ 0),
    show -(t - 3 / 4) = 3 / 4 - t by ring]
  set u : ℝ := Real.sqrt (3 / 4 - t)
  have hu_lo : 316 / 10000 ≤ u := Real.le_sqrt_of_sq_le hlo
  have hu_hi : u ≤ 1323 / 1000 :=
    (Real.sqrt_le_sqrt hhi).trans_eq (Real.sqrt_sq (by norm_num))
  have hu_sq : u ^ 2 = 3 / 4 - t := Real.sq_sqrt hnonneg
  have hrew : u - (-(37 / 50) * (t - 3 / 4) + 9 / 50) = u - (37 / 50) * u ^ 2 - 9 / 50 := by
    rw [show t = 3 / 4 - u ^ 2 by linarith]; ring
  rw [hrew, abs_lt]
  have hprod : 0 ≤ (u - 316 / 10000) * (1323 / 1000 - u) :=
    mul_nonneg (by linarith) (by linarith)
  constructor <;> nlinarith [sq_nonneg (u - 25 / 37)]

/-- **Impossibility of discretised subinterval three-point alternation on `f₂`**: on the
`h = 10⁻³` grid `benchmarkGrid`, no one-knot linear spline `oneKnotSpline (-1) a₀ a₁ a₂ θ`
(`θ ∈ [-1, 1]`) has three alternating extreme grid points in both `[-1, θ]` and `[θ, 1]`. -/
theorem not_discrete_subinterval_three_alternating_benchmarkF2 {a₀ a₁ a₂ θ : ℝ}
    (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) :
    ¬ (HasAtLeastDiscreteAlternatingPointsOn (by decide : 0 < 2001) benchmarkGrid (-1) θ 3
          benchmarkF2 (oneKnotSpline (-1) a₀ a₁ a₂ θ) ∧
        HasAtLeastDiscreteAlternatingPointsOn (by decide : 0 < 2001) benchmarkGrid θ 1 3
          benchmarkF2 (oneKnotSpline (-1) a₀ a₁ a₂ θ)) := by
  have hN : 0 < 2001 := by decide
  rintro ⟨haltL, haltR⟩
  have hbest := isBestDiscreteOneKnotSpline_of_subinterval_alternating hN hθ haltL haltR
  set dev := discreteChebyshevDev hN benchmarkGrid (oneKnotSpline (-1) a₀ a₁ a₂ θ) benchmarkF2
  have hdev_ge : 4 / 25 ≤ dev :=
    four_twentyfifths_le_bestDiscreteOneKnotError_benchmarkF2.trans
      (isBestDiscreteOneKnotSpline_iff.mp hbest).2.symm.le
  rcases le_or_gt (3 / 4) θ with hθ_ge | hθ_lt
  · obtain ⟨idx, σ, hmono, h_θ1, hσ, halt⟩ :=
      (hasAtLeastDiscreteAlternatingPointsOn_iff.trans hasDiscreteAlternatingPointsOn_iff).mp haltR
    let l₂ : ℝ →ᵃ[ℝ] ℝ := affineLine (a₁ + a₂) (a₀ + a₁ - a₂ * θ)
    let g : ℝ →ᵃ[ℝ] ℝ := affineLine 2 (-23 / 16)
    have halt' : ∀ j : Fin 3,
        dev ≤ σ * (-1) ^ (j : ℕ) * (benchmarkF2 (benchmarkGrid (idx j)) -
          l₂ (benchmarkGrid (idx j))) := fun j ↦ by
      have hsj : oneKnotSpline (-1) a₀ a₁ a₂ θ (benchmarkGrid (idx j)) =
          l₂ (benchmarkGrid (idx j)) := by
        rw [oneKnotSpline_of_mem_right hθ.1 (h_θ1 j)]; simp [l₂]; ring
      exact mul_sign_le_of_eq hσ j (hsj ▸ halt j)
    obtain ⟨j, hj⟩ := exists_le_abs_sub_affine_of_three_alternating l₂ g hmono
      (fun j ↦ benchmarkF2 (benchmarkGrid (idx j))) hσ halt'
    change dev ≤ |benchmarkF2 (benchmarkGrid (idx j)) - g (benchmarkGrid (idx j))| at hj
    have hy_right : benchmarkGrid (idx j) ∈ Set.Icc (3 / 4 : ℝ) 1 :=
      ⟨hθ_ge.trans (h_θ1 j).1, (h_θ1 j).2⟩
    have hg_eq : g (benchmarkGrid (idx j)) = 2 * (benchmarkGrid (idx j) - 3 / 4) + 1 / 16 := by
      simp [g]; ring
    have hhi : |benchmarkF2 (benchmarkGrid (idx j)) - g (benchmarkGrid (idx j))| ≤ 1 / 16 := by
      rw [hg_eq]; exact abs_benchmarkF2_sub_right_chebyshev_le hy_right
    linarith
  · obtain ⟨idx, σ, hmono, h_1θ, hσ, halt⟩ :=
      (hasAtLeastDiscreteAlternatingPointsOn_iff.trans hasDiscreteAlternatingPointsOn_iff).mp haltL
    let l₁ : ℝ →ᵃ[ℝ] ℝ := affineLine a₁ (a₀ + a₁)
    let gL : ℝ →ᵃ[ℝ] ℝ := affineLine (-(37 / 50)) (147 / 200)
    have halt' : ∀ j : Fin 3,
        dev ≤ σ * (-1) ^ (j : ℕ) * (benchmarkF2 (benchmarkGrid (idx j)) -
          l₁ (benchmarkGrid (idx j))) := fun j ↦ by
      have hsj : oneKnotSpline (-1) a₀ a₁ a₂ θ (benchmarkGrid (idx j)) =
          l₁ (benchmarkGrid (idx j)) := by
        rw [oneKnotSpline_of_mem_left (h_1θ j)]; simp [l₁]; ring
      exact mul_sign_le_of_eq hσ j (hsj ▸ halt j)
    obtain ⟨j, hj⟩ := exists_le_abs_sub_affine_of_three_alternating l₁ gL hmono
      (fun j ↦ benchmarkF2 (benchmarkGrid (idx j))) hσ halt'
    change dev ≤ |benchmarkF2 (benchmarkGrid (idx j)) - gL (benchmarkGrid (idx j))| at hj
    have hk_lt_real : ((idx j : ℕ) : ℝ) < 1750 := by
      have hgrid_lt : benchmarkGrid (idx j) < 3 / 4 := (h_1θ j).2.trans_lt hθ_lt
      rw [benchmarkGrid_def] at hgrid_lt; linarith
    have hk_le_nat : (idx j : ℕ) ≤ 1749 := by
      have hk_lt_nat : (idx j : ℕ) < 1750 := by exact_mod_cast hk_lt_real
      omega
    have hk_le_real : ((idx j : ℕ) : ℝ) ≤ 1749 := by exact_mod_cast hk_le_nat
    have hy_left : benchmarkGrid (idx j) ∈ Set.Icc (-1 : ℝ) (749 / 1000) :=
      ⟨(h_1θ j).1, by rw [benchmarkGrid_def]; linarith⟩
    have hgL_eq : gL (benchmarkGrid (idx j)) =
        -(37 / 50) * (benchmarkGrid (idx j) - 3 / 4) + 9 / 50 := by simp [gL]; ring
    have hhi : |benchmarkF2 (benchmarkGrid (idx j)) - gL (benchmarkGrid (idx j))| < 4 / 25 := by
      rw [hgL_eq]; exact abs_benchmarkF2_sub_left_grid_lt hy_left
    linarith

/-- **Non-necessity of discretised sufficient optimality conditions on `f₂`**: on `benchmarkGrid`
(`h = 10⁻³`), for all `(a₀, a₁, a₂, θ)`, neither branch of
`isBestDiscreteOneKnotSpline_of_sufficient_conditions` holds for `benchmarkF2`. -/
theorem not_discrete_sufficient_conditions_benchmarkF2 (a₀ a₁ a₂ θ : ℝ) :
    ¬ ((HasTwoDistinctPiecesOn (-1) 1 θ (oneKnotSpline (-1) a₀ a₁ a₂ θ) ∧
          HasAtLeastDiscreteAlternatingPointsOn (by decide : 0 < 2001) benchmarkGrid (-1) θ 3
            benchmarkF2 (oneKnotSpline (-1) a₀ a₁ a₂ θ) ∧
          HasAtLeastDiscreteAlternatingPointsOn (by decide : 0 < 2001) benchmarkGrid θ 1 3
            benchmarkF2 (oneKnotSpline (-1) a₀ a₁ a₂ θ)) ∨
        (θ ∈ Set.Icc (-1 : ℝ) 1 ∧
          IsSinglePieceOn (-1) 1 (oneKnotSpline (-1) a₀ a₁ a₂ θ) ∧
          HasAtLeastDiscreteAlternatingPointsOn (by decide : 0 < 2001) benchmarkGrid (-1) 1 4
            benchmarkF2 (oneKnotSpline (-1) a₀ a₁ a₂ θ))) := by
  have hN : 0 < 2001 := by decide
  rintro (⟨htwo, haltL, haltR⟩ | ⟨hθ, hsingle, halt4⟩)
  · exact not_discrete_subinterval_three_alternating_benchmarkF2
      (Set.Ioo_subset_Icc_self (hasTwoDistinctPiecesOn_iff.mp htwo).1) ⟨haltL, haltR⟩
  · have hbest := isBestDiscreteOneKnotSpline_of_single_piece_four_alternating hN hθ hsingle halt4
    set s := oneKnotSpline (-1) a₀ a₁ a₂ θ
    set dev := discreteChebyshevDev hN benchmarkGrid s benchmarkF2
    have hdev_le_opt : bestDiscreteOneKnotError (-1) 1 hN benchmarkGrid benchmarkF2 ≤
        Real.sqrt 7 / 16 := by
      refine (bestDiscreteOneKnotError_le hN benchmarkGrid benchmarkF2
        (9 * Real.sqrt 7 / 16) (-(2 * Real.sqrt 7 / 7)) (2 + 2 * Real.sqrt 7 / 7)
        (by norm_num : (3 / 4 : ℝ) ∈ Set.Icc (-1) 1)).trans ?_
      rw [discreteChebyshevDev_le_iff]
      exact fun i ↦ abs_oneKnotSpline_sub_benchmarkF2_le (benchmarkGrid_mem_Icc i)
    have hdev_le : dev ≤ Real.sqrt 7 / 16 :=
      (isBestDiscreteOneKnotSpline_iff.mp hbest).2.trans_le hdev_le_opt
    have hptL : |s (-1) - benchmarkF2 (-1)| ≤ dev := by
      have h := abs_sub_le_discreteChebyshevDev hN benchmarkGrid s benchmarkF2 0
      rwa [benchmarkGrid_zero] at h
    have hptM : |s (3 / 4) - benchmarkF2 (3 / 4)| ≤ dev := by
      have h := abs_sub_le_discreteChebyshevDev hN benchmarkGrid s benchmarkF2 ⟨1750, by decide⟩
      have hg : benchmarkGrid ⟨1750, by decide⟩ = 3 / 4 := by norm_num [benchmarkGrid_def]
      rwa [hg] at h
    have hptR : |s 1 - benchmarkF2 1| ≤ dev := by
      have h := abs_sub_le_discreteChebyshevDev hN benchmarkGrid s benchmarkF2 ⟨2000, by decide⟩
      rwa [benchmarkGrid_last] at h
    exact (singlePiece_error_benchmarkF2_gt hsingle hptL hptM hptR).not_ge hdev_le

/-! ### 5. Cubic Benchmark `f₄(t) = t³ - 3t² + 2`: `min`-Spline Bound and Width-One ReLU Gap -/

private lemma concave_benchmarkF4_sub_affine_ge {u v m b E t : ℝ}
    (hu_mem : u ∈ Set.Icc (-1 : ℝ) 1) (hv_mem : v ∈ Set.Icc (-1 : ℝ) 1) (huv : u < v)
    (hlo_u : -E ≤ benchmarkF4 u - (m * u + b)) (hlo_v : -E ≤ benchmarkF4 v - (m * v + b))
    (ht : t ∈ Set.Icc u v) : -E ≤ benchmarkF4 t - (m * t + b) := by
  have hvu_pos : 0 < v - u := sub_pos.mpr huv
  set w₁ : ℝ := (v - t) / (v - u)
  set w₂ : ℝ := (t - u) / (v - u)
  have hw₁ : 0 ≤ w₁ := div_nonneg (sub_nonneg.mpr ht.2) hvu_pos.le
  have hw₂ : 0 ≤ w₂ := div_nonneg (sub_nonneg.mpr ht.1) hvu_pos.le
  have hw_sum : w₁ + w₂ = 1 := by dsimp [w₁, w₂]; field_simp [hvu_pos.ne']; ring
  have hw_pt : w₁ * u + w₂ * v = t := by dsimp [w₁, w₂]; field_simp [hvu_pos.ne']; ring
  have hconc := concaveOn_benchmarkF4.2 hu_mem hv_mem hw₁ hw₂ hw_sum
  simp only [smul_eq_mul, hw_pt] at hconc
  have haff : w₁ * (m * u + b) + w₂ * (m * v + b) = m * t + b := by
    linear_combination m * hw_pt + b * hw_sum
  have h1 : w₁ * (-E) ≤ w₁ * (benchmarkF4 u - (m * u + b)) := mul_le_mul_of_nonneg_left hlo_u hw₁
  have h2 : w₂ * (-E) ≤ w₂ * (benchmarkF4 v - (m * v + b)) := mul_le_mul_of_nonneg_left hlo_v hw₂
  have h3 : w₁ * (-E) + w₂ * (-E) = -E := by linear_combination -E * hw_sum
  linarith

/-- Upper bound `bestOneKnotError (-1) 1 benchmarkF4Map < 9 / 25 = 0.36` on `[-1, 1]`, witnessed
by an explicit concave (`a₂ < 0`, `min` of two affine pieces) one-knot spline at the reported knot
`θ = -231 / 1000 = -0.231`. -/
theorem bestOneKnotError_benchmarkF4_lt :
    bestOneKnotError (-1) 1 benchmarkF4Map < 9 / 25 := by
  let θ : ℝ := -231 / 1000
  let r₁ : ℝ := -631 / 1000
  let r₂ : ℝ := 29 / 100
  let m₁ : ℝ := 3 * r₁ ^ 2 - 6 * r₁
  let m₂ : ℝ := 3 * r₂ ^ 2 - 6 * r₂
  let vθ : ℝ := 21872 / 10000
  let b₁ : ℝ := vθ - m₁ * θ
  let b₂ : ℝ := vθ - m₂ * θ
  let a₀ : ℝ := m₁ * (-1) + b₁
  let a₂ : ℝ := m₂ - m₁
  let E₀ : ℝ := 35999 / 100000
  have hnorm_le : ‖oneKnotSplineMap (-1) 1 a₀ m₁ a₂ θ - benchmarkF4Map‖ ≤ E₀ := by
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_
    simp only [ContinuousMap.sub_apply, oneKnotSplineMap_apply, benchmarkF4Map_apply,
      Real.norm_eq_abs, abs_sub_comm]
    rcases le_total t.1 θ with htL | htR
    · have hs : oneKnotSpline (-1) a₀ m₁ a₂ θ t.1 = m₁ * t.1 + b₁ := by
        rw [oneKnotSpline_of_mem_left ⟨t.2.1, htL⟩]; dsimp [a₀]; ring
      rw [hs, abs_le]
      refine ⟨concave_benchmarkF4_sub_affine_ge (by norm_num) (by norm_num [θ])
        (by norm_num [θ]) (by norm_num [benchmarkF4_def, m₁, r₁, b₁, vθ, θ, E₀])
        (by norm_num [benchmarkF4_def, m₁, r₁, b₁, vθ, θ, E₀]) ⟨t.2.1, htL⟩, ?_⟩
      have hid : (benchmarkF4 t.1 - (m₁ * t.1 + b₁)) - (benchmarkF4 r₁ - (m₁ * r₁ + b₁)) =
          -(t.1 - r₁) ^ 2 * (3 - 2 * r₁ - t.1) := by
        rw [benchmarkF4_def, benchmarkF4_def]; dsimp [m₁]; ring
      have hfac : 0 ≤ 3 - 2 * r₁ - t.1 := by dsimp [r₁]; linarith [t.2.2]
      have hpeak : benchmarkF4 r₁ - (m₁ * r₁ + b₁) ≤ E₀ := by
        norm_num [benchmarkF4_def, m₁, r₁, b₁, vθ, θ, E₀]
      nlinarith [sq_nonneg (t.1 - r₁)]
    · have hs : oneKnotSpline (-1) a₀ m₁ a₂ θ t.1 = m₂ * t.1 + b₂ := by
        rw [oneKnotSpline_of_mem_right (by norm_num [θ]) ⟨htR, t.2.2⟩]
        dsimp [a₀, a₂, b₁, b₂]; ring
      rw [hs, abs_le]
      refine ⟨concave_benchmarkF4_sub_affine_ge (by norm_num [θ]) (by norm_num)
        (by norm_num [θ]) (by norm_num [benchmarkF4_def, m₂, r₂, b₂, vθ, θ, E₀])
        (by norm_num [benchmarkF4_def, m₂, r₂, b₂, vθ, θ, E₀]) ⟨htR, t.2.2⟩, ?_⟩
      have hid : (benchmarkF4 t.1 - (m₂ * t.1 + b₂)) - (benchmarkF4 r₂ - (m₂ * r₂ + b₂)) =
          -(t.1 - r₂) ^ 2 * (3 - 2 * r₂ - t.1) := by
        rw [benchmarkF4_def, benchmarkF4_def]; dsimp [m₂]; ring
      have hfac : 0 ≤ 3 - 2 * r₂ - t.1 := by dsimp [r₂]; linarith [t.2.2]
      have hpeak : benchmarkF4 r₂ - (m₂ * r₂ + b₂) ≤ E₀ := by
        norm_num [benchmarkF4_def, m₂, r₂, b₂, vθ, θ, E₀]
      nlinarith [sq_nonneg (t.1 - r₂)]
  exact (bestOneKnotError_le benchmarkF4Map a₀ m₁ a₂ (by norm_num [θ])).trans_lt
    (hnorm_le.trans_lt (by norm_num [E₀]))

/-- Every convex (`maxTwoAffine`) two-piece spline on `[-1, 1]` has uniform error at least
`3 / 2 = 1.5` for `benchmarkF4Map`. -/
theorem three_halves_le_bestMaxAffineError_benchmarkF4 :
    3 / 2 ≤ bestMaxAffineError (-1) 1 benchmarkF4Map := by
  rw [bestMaxAffineError_def]
  refine le_csInf ⟨_, 0, 0, 0, 0, rfl⟩ ?_
  rintro _ ⟨a₁, b₁, a₂, b₂, rfl⟩
  set G := maxTwoAffineMap (-1) 1 a₁ b₁ a₂ b₂ - benchmarkF4Map
  have hL : |maxTwoAffine a₁ b₁ a₂ b₂ (-1) - benchmarkF4 (-1)| ≤ ‖G‖ := by
    simpa [G, Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm G ⟨-1, by norm_num⟩
  have hM : |maxTwoAffine a₁ b₁ a₂ b₂ 0 - benchmarkF4 0| ≤ ‖G‖ := by
    simpa [G, Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm G ⟨0, by norm_num⟩
  have hR : |maxTwoAffine a₁ b₁ a₂ b₂ 1 - benchmarkF4 1| ≤ ‖G‖ := by
    simpa [G, Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm G ⟨1, by norm_num⟩
  have hconv : 2 * maxTwoAffine a₁ b₁ a₂ b₂ 0 ≤
      maxTwoAffine a₁ b₁ a₂ b₂ (-1) + maxTwoAffine a₁ b₁ a₂ b₂ 1 := by
    simp only [maxTwoAffine_def, mul_zero, zero_add]
    rcases le_total b₁ b₂ with hb | hb
    · rw [max_eq_right hb]
      linarith [le_max_right (a₁ * (-1) + b₁) (a₂ * (-1) + b₂),
        le_max_right (a₁ * 1 + b₁) (a₂ * 1 + b₂)]
    · rw [max_eq_left hb]
      linarith [le_max_left (a₁ * (-1) + b₁) (a₂ * (-1) + b₂),
        le_max_left (a₁ * 1 + b₁) (a₂ * 1 + b₂)]
  rw [show benchmarkF4 (-1) = -2 by norm_num [benchmarkF4_def]] at hL
  rw [show benchmarkF4 0 = 2 by norm_num [benchmarkF4_def]] at hM
  rw [show benchmarkF4 1 = 0 by norm_num [benchmarkF4_def], sub_zero] at hR
  linarith [abs_le.mp hL, abs_le.mp hM, abs_le.mp hR]

/-- **Strict `min`-branch necessity for `f₄`**: every optimal one-knot linear spline
`(a₀, a₁, a₂, θ)` for `benchmarkF4Map` on `[-1, 1]` has strictly negative slope increment
`a₂ < 0` (hence agrees with a `minTwoAffine` spline rather than a `maxTwoAffine` or single-piece
spline). -/
theorem bestOneKnotSpline_benchmarkF4_neg_slope_increment {a₀ a₁ a₂ θ : ℝ}
    (hbest : IsBestOneKnotSpline (-1) 1 benchmarkF4Map a₀ a₁ a₂ θ) : a₂ < 0 := by
  by_contra! ha₂
  rcases isBestOneKnotSpline_iff.mp hbest with ⟨hθ, hnorm⟩
  have heq_map : oneKnotSplineMap (-1) 1 a₀ a₁ a₂ θ =
      maxTwoAffineMap (-1) 1 a₁ (a₀ - a₁ * (-1)) (a₁ + a₂) (a₀ - a₁ * (-1) - a₂ * θ) := by
    ext t
    simpa [oneKnotSplineMap_apply, maxTwoAffineMap_apply] using
      oneKnotSpline_eqOn_maxTwoAffine_of_nonneg (a₀ := a₀) (a₁ := a₁) ha₂ hθ t.2
  have hge : 3 / 2 ≤ ‖oneKnotSplineMap (-1) 1 a₀ a₁ a₂ θ - benchmarkF4Map‖ := by
    rw [heq_map]
    exact three_halves_le_bestMaxAffineError_benchmarkF4.trans
      (bestMaxAffineError_le (-1) 1 benchmarkF4Map _ _ _ _)
  linarith [bestOneKnotError_benchmarkF4_lt]

private lemma exists_grid_one_le_reluHiddenNet_one_benchmarkF4 (w₁ b₁ w₂ : Fin 1 → ℝ) (b₂ : ℝ) :
    ∃ i : Fin 2001,
      1 ≤ |reluHiddenNet w₁ b₁ w₂ b₂ (benchmarkGrid i) - benchmarkF4 (benchmarkGrid i)| := by
  by_contra! hlt
  obtain ⟨lam, hlam0, hlam1, hcomb⟩ := exists_convex_comb_reluHiddenNet_one w₁ b₁ w₂ b₂
  have hL := abs_lt.mp (benchmarkGrid_zero ▸ hlt 0)
  have hM := abs_lt.mp (benchmarkGrid_thousand ▸ hlt ⟨1000, by decide⟩)
  have hR := abs_lt.mp (benchmarkGrid_last ▸ hlt ⟨2000, by decide⟩)
  rw [show benchmarkF4 (-1) = -2 by norm_num [benchmarkF4_def]] at hL
  rw [show benchmarkF4 0 = 2 by norm_num [benchmarkF4_def]] at hM
  rw [show benchmarkF4 1 = 0 by norm_num [benchmarkF4_def], sub_zero] at hR
  nlinarith

/-- **Width-one ReLU network discretised error lower bound on `f₄`**: every one-hidden-node ReLU
neural network without a skip connection (`reluHiddenNet w₁ b₁ w₂ b₂`, `n = 1`) has discretised
Chebyshev deviation at least `1` on `benchmarkGrid` for `benchmarkF4`. -/
theorem one_le_discreteChebyshevDev_reluHiddenNet_one_benchmarkF4 (w₁ b₁ w₂ : Fin 1 → ℝ)
    (b₂ : ℝ) :
    1 ≤ discreteChebyshevDev (by decide : 0 < 2001) benchmarkGrid
      (reluHiddenNet w₁ b₁ w₂ b₂) benchmarkF4 := by
  obtain ⟨i, hi⟩ := exists_grid_one_le_reluHiddenNet_one_benchmarkF4 w₁ b₁ w₂ b₂
  exact hi.trans (abs_sub_le_discreteChebyshevDev (by decide : 0 < 2001) benchmarkGrid
    (reluHiddenNet w₁ b₁ w₂ b₂) benchmarkF4 i)

/-- **Width-one ReLU network continuous error lower bound on `f₄`**: every one-hidden-node ReLU
neural network `reluHiddenNet w₁ b₁ w₂ b₂` (`n = 1`) has uniform Chebyshev error at least `1` for
`benchmarkF4Map` on `[-1, 1]`. -/
theorem one_le_norm_reluHiddenNet_one_benchmarkF4 (w₁ b₁ w₂ : Fin 1 → ℝ) (b₂ : ℝ) :
    1 ≤ ‖(⟨reluHiddenNet w₁ b₁ w₂ b₂ ∘ Subtype.val,
      (continuous_reluHiddenNet w₁ b₁ w₂ b₂).comp continuous_subtype_val⟩ :
        C(Set.Icc (-1 : ℝ) 1, ℝ)) - benchmarkF4Map‖ := by
  obtain ⟨i, hi⟩ := exists_grid_one_le_reluHiddenNet_one_benchmarkF4 w₁ b₁ w₂ b₂
  let G : C(Set.Icc (-1 : ℝ) 1, ℝ) :=
    ⟨reluHiddenNet w₁ b₁ w₂ b₂ ∘ Subtype.val,
      (continuous_reluHiddenNet w₁ b₁ w₂ b₂).comp continuous_subtype_val⟩
  refine hi.trans ?_
  simpa [G, Real.norm_eq_abs] using
    ContinuousMap.norm_coe_le_norm (G - benchmarkF4Map) ⟨benchmarkGrid i, benchmarkGrid_mem_Icc i⟩

/-- Exact attainment of the width-one ReLU minimax error `1 = 1.000` on `benchmarkF4Map` over
`[-1, 1]` by the one-hidden-node ReLU network `reluHiddenNet ![-1] ![-1 / 2] ![-6] 1`
(`t ↦ -6 * relu (-t - 1 / 2) + 1`). -/
theorem norm_witness_reluHiddenNet_one_benchmarkF4 :
    ‖(⟨reluHiddenNet ![-1] ![-1 / 2] ![-6] 1 ∘ Subtype.val,
      (continuous_reluHiddenNet ![-1] ![-1 / 2] ![-6] 1).comp continuous_subtype_val⟩ :
        C(Set.Icc (-1 : ℝ) 1, ℝ)) - benchmarkF4Map‖ = 1 := by
  refine le_antisymm ((ContinuousMap.norm_le _ zero_le_one).mpr fun t ↦ ?_)
    (one_le_norm_reluHiddenNet_one_benchmarkF4 ![-1] ![-1 / 2] ![-6] 1)
  simp only [ContinuousMap.sub_apply, ContinuousMap.coe_mk, Function.comp_apply,
    reluHiddenNet_def, Fin.sum_univ_one, Matrix.cons_val_zero, benchmarkF4Map_apply,
    benchmarkF4_def, Real.norm_eq_abs, abs_sub_comm]
  rcases le_total t.1 (-1 / 2) with htL | htR
  · rw [FreeKnotSpline.relu_of_nonneg (by linarith), abs_le]
    have hfac1 : (t.1 ^ 3 - 3 * t.1 ^ 2 + 2) - (-6 * (-1 * t.1 + -1 / 2) + 1) =
        (t.1 + 1) * (t.1 ^ 2 - 4 * t.1 - 2) := by ring
    have hfac2 : 1 - ((t.1 ^ 3 - 3 * t.1 ^ 2 + 2) - (-6 * (-1 * t.1 + -1 / 2) + 1)) =
        3 * (t.1 + 1) ^ 2 - t.1 ^ 3 := by ring
    have hquad_pos : 0 ≤ t.1 ^ 2 - 4 * t.1 - 2 := by nlinarith [t.2.1, htL]
    have hprod_nonneg : 0 ≤ (t.1 + 1) * (t.1 ^ 2 - 4 * t.1 - 2) :=
      mul_nonneg (by linarith [t.2.1]) hquad_pos
    have hcube_nonpos : t.1 ^ 3 ≤ 0 := by nlinarith [sq_nonneg t.1, htL]
    exact ⟨by linarith, by nlinarith [sq_nonneg (t.1 + 1)]⟩
  · rw [FreeKnotSpline.relu_of_nonpos (by linarith), mul_zero, zero_add, abs_le]
    have hfac_lo : t.1 ^ 3 - 3 * t.1 ^ 2 + 2 = (1 - t.1) * (3 - (t.1 - 1) ^ 2) := by ring
    have hfac_hi : 2 - (t.1 ^ 3 - 3 * t.1 ^ 2 + 2) = t.1 ^ 2 * (3 - t.1) := by ring
    have hlo_inner : 0 ≤ 3 - (t.1 - 1) ^ 2 := by nlinarith [htR, t.2.2]
    have hlo : 0 ≤ t.1 ^ 3 - 3 * t.1 ^ 2 + 2 := by
      rw [hfac_lo]; exact mul_nonneg (by linarith [t.2.2]) hlo_inner
    have hhi : t.1 ^ 3 - 3 * t.1 ^ 2 + 2 ≤ 2 := by
      have : 0 ≤ t.1 ^ 2 * (3 - t.1) := mul_nonneg (sq_nonneg t.1) (by linarith [t.2.2])
      linarith
    exact ⟨by linarith, by linarith⟩

end Papers.arxiv_2404_00008
