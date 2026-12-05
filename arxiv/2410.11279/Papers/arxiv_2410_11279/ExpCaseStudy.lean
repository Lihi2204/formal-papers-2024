module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yekun Ke, Xiaoyu Li, Yingyu Liang, Zhenmei
   Shi, Zhao Song, "Advancing the Understanding of Fixed Point Iterations in Deep Neural
   Networks: A Detailed Analytical Study", arXiv:2410.11279 (v1),
   https://arxiv.org/abs/2410.11279. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2410_11279.LoopedNN

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Exponential Activation Case Study for Looped Neural Networks

Formalizes the exponential activation case study from Appendix C (`13_app_exp.tex`) and Section 5
(`6_case.tex`) of `arXiv:2410.11279v1`, including the univariate two-basin fixed-point analysis,
3D and $d$-dimensional dummy-variable neural network constructions, and the $d$-dimensional
$2^d$-fixed-point robustness theorem.

## Main declarations

- `Papers.«arxiv-2410.11279».expApproxC`, `Papers.«arxiv-2410.11279».expExactC`,
  `Papers.«arxiv-2410.11279».expActWith`, `Papers.«arxiv-2410.11279».expAct`,
  `Papers.«arxiv-2410.11279».expReduced`:
  shifted cubic-exponential activation functions, exact root `expExactC` of
  $C^3 + 2C^2 + \ln 2 = 0$, numerical constant `expApproxC = -2.15`, and shift identities.
- `Papers.«arxiv-2410.11279».expReduced_two_fixed_points`:
  existence, distinctness, local basins, and geometric convergence rates of two fixed points for
  `expReduced`.
- `Papers.«arxiv-2410.11279».exp_act_3d_representation`,
  `Papers.«arxiv-2410.11279».exp_dummy_reduction`,
  `Papers.«arxiv-2410.11279».exp_nn_3d_two_fixed_points`:
  3D coordinate representation, dummy-variable reduction, and 3D looped neural network with two
  attracting fixed points.
- `Papers.«arxiv-2410.11279».expWeightVec`,
  `Papers.«arxiv-2410.11279».exp_act_d_representation`,
  `Papers.«arxiv-2410.11279».exp_dummy_reduction_d`,
  `Papers.«arxiv-2410.11279».exp_nn_d_two_fixed_points`:
  $d$-dimensional ($d \geq 2$) extensions of the representation, dummy reduction, and looped
  neural network fixed-point result.
- `Papers.«arxiv-2410.11279».exp_loopedNN_exp_many_robust_fixedPoints`:
  existence, pairwise distinctness, local attraction, geometric convergence rates, and uniform
  perturbation robustness for $2^d$ fixed points in $d$-dimensional looped neural networks with
  exponential activation.

## Source correspondence

- `\label{lem:exponential_example}` (`13_app_exp.tex`): `expReduced_two_fixed_points`.
- `\label{lem:f_exp_act}` (`13_app_exp.tex`): `exp_act_3d_representation`.
- `\label{lem:f1_exp_dummy}` (`13_app_exp.tex`): `exp_dummy_reduction`.
- `\label{lem:exp_nn}` (`13_app_exp.tex`): `exp_nn_3d_two_fixed_points`.
- `\label{lem:f_exp_act_d_dimension}` (`13_app_exp.tex`): `exp_act_d_representation`.
- `\label{lem:f1_exp_dummy_d_dimensional}` (`13_app_exp.tex`): `exp_dummy_reduction_d`.
- `\label{lem:exp_nn_d_dimensional}` (`13_app_exp.tex`): `exp_nn_d_two_fixed_points`.
- `\label{thm:exponential}` (`6_case.tex`): `exp_loopedNN_exp_many_robust_fixedPoints`.
-/

open Filter Function Metric Set
open scoped NNReal Topology

@[expose] public section

namespace Papers.arxiv_2410_11279

/-! ### Exponential Activation Definitions and Shift Identities -/

section Definitions

/-- Numerical bias parameter `C = -2.15` used in the exponential activation case study. -/
def expApproxC : ℝ := -2.15

/-- Parameterized cubic-exponential activation function
`z ↦ exp(z^3 + (-2 - 3*C)*z^2 + (3*C^2 + 4*C)*z + log 2) - 1`. -/
noncomputable def expActWith (C z : ℝ) : ℝ :=
  Real.exp (z ^ 3 + (-2 - 3 * C) * z ^ 2 + (3 * C ^ 2 + 4 * C) * z + Real.log 2) - 1

lemma expActWith_def (C z : ℝ) :
    expActWith C z =
      Real.exp (z ^ 3 + (-2 - 3 * C) * z ^ 2 + (3 * C ^ 2 + 4 * C) * z + Real.log 2) - 1 :=
  rfl

/-- Exponential activation function instantiated at `expApproxC = -2.15`. -/
noncomputable def expAct (z : ℝ) : ℝ :=
  expActWith expApproxC z

lemma expAct_def (z : ℝ) : expAct z = expActWith expApproxC z := rfl

/-- Reduced 1D cubic-exponential map `x ↦ exp(x^3 - 2*x^2) - 1`. -/
noncomputable def expReduced (x : ℝ) : ℝ :=
  Real.exp (x ^ 3 - 2 * x ^ 2) - 1

lemma expReduced_def (x : ℝ) : expReduced x = Real.exp (x ^ 3 - 2 * x ^ 2) - 1 := rfl

/-- Evaluating `expActWith C` at `0` yields `1` for every parameter `C`. -/
theorem expActWith_zero (C : ℝ) : expActWith C 0 = 1 := by
  rw [expActWith_def]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero, zero_add,
    Real.exp_log two_pos]
  norm_num

/-- Existence of an exact root `C ∈ (-2.15, -2.14)` of `C^3 + 2*C^2 + log 2 = 0` via the
Intermediate Value Theorem. -/
theorem exists_expExactC :
    ∃ C ∈ Ioo (-(215 / 100 : ℝ)) (-(214 / 100 : ℝ)),
      C ^ 3 + 2 * C ^ 2 + Real.log 2 = 0 := by
  let φ : ℝ → ℝ := fun C ↦ C ^ 3 + 2 * C ^ 2 + Real.log 2
  have hCont : Continuous φ := by fun_prop
  have hlo : φ (-(215 / 100 : ℝ)) < 0 := by
    dsimp [φ]
    linarith [Real.log_two_lt_d9]
  have hhi : 0 < φ (-(214 / 100 : ℝ)) := by
    dsimp [φ]
    linarith [Real.log_two_gt_d9]
  have hab : (-(215 / 100 : ℝ)) ≤ -(214 / 100 : ℝ) := by norm_num
  obtain ⟨C, hCmem, hCeq⟩ :=
    intermediate_value_Ioo hab hCont.continuousOn ⟨hlo, hhi⟩
  exact ⟨C, hCmem, hCeq⟩

/-- Exact real root of `C^3 + 2*C^2 + log 2 = 0` in `(-2.15, -2.14)`. -/
noncomputable def expExactC : ℝ :=
  exists_expExactC.choose

theorem expExactC_mem :
    expExactC ∈ Ioo (-(215 / 100 : ℝ)) (-(214 / 100 : ℝ)) :=
  exists_expExactC.choose_spec.1

theorem expExactC_spec :
    expExactC ^ 3 + 2 * expExactC ^ 2 + Real.log 2 = 0 :=
  exists_expExactC.choose_spec.2

/-- Shifting the input of `expActWith C` by `C` cancels the quadratic and linear terms in `x`,
leaving `exp(x^3 - 2*x^2 + (C^3 + 2*C^2 + log 2)) - 1`. -/
theorem expActWith_shift_eq (C x : ℝ) :
    expActWith C (x + C) =
      Real.exp (x ^ 3 - 2 * x ^ 2 + (C ^ 3 + 2 * C ^ 2 + Real.log 2)) - 1 := by
  rw [expActWith_def]
  congr 1
  congr 1
  ring

/-- At `C = expExactC`, `expActWith expExactC (x + expExactC)` reduces to `expReduced x`. -/
theorem expActWith_exact_shift (x : ℝ) :
    expActWith expExactC (x + expExactC) = expReduced x := by
  rw [expActWith_shift_eq, expExactC_spec, add_zero, expReduced_def]

/-- Tight bounds on the exponent residual `expApproxC^3 + 2*expApproxC^2 + log 2` at
`expApproxC = -2.15`. -/
theorem expApproxC_residual_bounds :
    -(3 / 10000 : ℝ) < expApproxC ^ 3 + 2 * expApproxC ^ 2 + Real.log 2 ∧
      expApproxC ^ 3 + 2 * expApproxC ^ 2 + Real.log 2 < 0 := by
  have hC : expApproxC = -(215 / 100 : ℝ) := by norm_num [expApproxC]
  rw [hC]
  constructor
  · linarith [Real.log_two_gt_d9]
  · linarith [Real.log_two_lt_d9]

private noncomputable def expActWithDeriv (C z : ℝ) : ℝ :=
  (3 * z ^ 2 + 2 * (-2 - 3 * C) * z + (3 * C ^ 2 + 4 * C)) *
    Real.exp (z ^ 3 + (-2 - 3 * C) * z ^ 2 + (3 * C ^ 2 + 4 * C) * z + Real.log 2)

private lemma hasDerivAt_expActWith (C z : ℝ) :
    HasDerivAt (expActWith C) (expActWithDeriv C z) z := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * z ^ 2) z := by
    simpa using hasDerivAt_pow 3 z
  have h2 : HasDerivAt (fun t : ℝ ↦ (-2 - 3 * C) * t ^ 2) ((-2 - 3 * C) * (2 * z)) z := by
    simpa using (hasDerivAt_pow 2 z).const_mul (-2 - 3 * C)
  have h3 : HasDerivAt (fun t : ℝ ↦ (3 * C ^ 2 + 4 * C) * t) (3 * C ^ 2 + 4 * C) z := by
    simpa using (hasDerivAt_id z).const_mul (3 * C ^ 2 + 4 * C)
  have hpoly : HasDerivAt
      (fun t : ℝ ↦ t ^ 3 + (-2 - 3 * C) * t ^ 2 + (3 * C ^ 2 + 4 * C) * t + Real.log 2)
      (3 * z ^ 2 + 2 * (-2 - 3 * C) * z + (3 * C ^ 2 + 4 * C)) z := by
    refine (((h1.fun_add h2).fun_add h3).add_const (Real.log 2)).congr_deriv ?_
    ring
  refine (hpoly.exp.sub_const 1).congr_deriv ?_
  dsimp [expActWithDeriv]
  ring

private lemma expActWithDeriv_shift_eq (C x : ℝ) :
    expActWithDeriv C (x + C) =
      (3 * x ^ 2 - 4 * x) *
        Real.exp (x ^ 3 - 2 * x ^ 2 + (C ^ 3 + 2 * C ^ 2 + Real.log 2)) := by
  dsimp [expActWithDeriv]
  congr 1
  · ring
  · congr 1
    ring

end Definitions

/-! ### Uniform 1D Perturbed Exponential Basin Estimates -/

section UniformBasin1D

private lemma exp_le_inv_one_sub {u : ℝ} (hu : u < 1) :
    Real.exp u ≤ (1 - u)⁻¹ := by
  have hpos : 0 < 1 - u := sub_pos.mpr hu
  have hle : 1 - u ≤ Real.exp (-u) := by
    linarith [Real.add_one_le_exp (-u)]
  have hinv := inv_anti₀ hpos hle
  rwa [Real.exp_neg, inv_inv] at hinv

private lemma hasDerivAt_perturbed_exp (δ x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (t ^ 3 - 2 * t ^ 2 + δ) - 1)
      ((3 * x ^ 2 - 4 * x) * Real.exp (x ^ 3 - 2 * x ^ 2 + δ)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * x ^ 2) x := by
    simpa using hasDerivAt_pow 3 x
  have h2 : HasDerivAt (fun t : ℝ ↦ 2 * t ^ 2) (4 * x) x := by
    refine ((hasDerivAt_pow 2 x).const_mul 2).congr_deriv ?_
    ring
  have hpoly : HasDerivAt (fun t : ℝ ↦ t ^ 3 - 2 * t ^ 2 + δ) (3 * x ^ 2 - 4 * x) x :=
    (h1.fun_sub h2).add_const δ
  refine (hpoly.exp.sub_const 1).congr_deriv ?_
  ring

private lemma perturbed_exp_basin0_bounds {δ : ℝ}
    (hδ : δ ∈ Icc (-(1 / 1000 : ℝ)) (1 / 1000)) :
    (∀ x ∈ Icc (-(1 / 10 : ℝ)) (1 / 10),
      Real.exp (x ^ 3 - 2 * x ^ 2 + δ) - 1 ∈ Icc (-(3 / 100 : ℝ)) (3 / 100)) ∧
    (∀ x ∈ Icc (-(101 / 1000 : ℝ)) (101 / 1000),
      |(3 * x ^ 2 - 4 * x) * Real.exp (x ^ 3 - 2 * x ^ 2 + δ)| ≤ 1 / 2) := by
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hx_abs : |x| ≤ 1 / 10 := abs_le.mpr hx
    have hx3 : |x ^ 3| ≤ 1 / 1000 := by
      calc |x ^ 3| = |x| ^ 3 := abs_pow x 3
        _ ≤ (1 / 10 : ℝ) ^ 3 := pow_le_pow_left₀ (abs_nonneg x) hx_abs 3
        _ = 1 / 1000 := by norm_num
    have hx3_bounds := abs_le.mp hx3
    have hx2_nonneg : 0 ≤ x ^ 2 := sq_nonneg x
    have hx2_le : x ^ 2 ≤ 1 / 100 := by nlinarith [hx.1, hx.2]
    have hu_lo : -(22 / 1000 : ℝ) ≤ x ^ 3 - 2 * x ^ 2 + δ := by
      linarith [hx3_bounds.1, hx2_le, hδ.1]
    have hu_hi : x ^ 3 - 2 * x ^ 2 + δ ≤ 2 / 1000 := by
      linarith [hx3_bounds.2, hx2_nonneg, hδ.2]
    have hlow : -(3 / 100 : ℝ) ≤ Real.exp (x ^ 3 - 2 * x ^ 2 + δ) - 1 := by
      linarith [Real.add_one_le_exp (x ^ 3 - 2 * x ^ 2 + δ)]
    have hhigh : Real.exp (x ^ 3 - 2 * x ^ 2 + δ) - 1 ≤ 3 / 100 := by
      have hexp : Real.exp (x ^ 3 - 2 * x ^ 2 + δ) ≤ (1 - (2 / 1000 : ℝ))⁻¹ :=
        le_trans (Real.exp_le_exp.mpr hu_hi) (exp_le_inv_one_sub (by norm_num))
      linarith
    exact ⟨hlow, hhigh⟩
  · have hx_abs : |x| ≤ 101 / 1000 := abs_le.mpr hx
    have hx2 : x ^ 2 ≤ (101 / 1000 : ℝ) ^ 2 := by nlinarith [hx.1, hx.2]
    have hx3_abs : |x ^ 3| ≤ (101 / 1000 : ℝ) ^ 3 := by
      calc |x ^ 3| = |x| ^ 3 := abs_pow x 3
        _ ≤ (101 / 1000 : ℝ) ^ 3 := pow_le_pow_left₀ (abs_nonneg x) hx_abs 3
    have hu_hi : x ^ 3 - 2 * x ^ 2 + δ ≤ 3 / 1000 := by
      linarith [(abs_le.mp hx3_abs).2, sq_nonneg x, hδ.2]
    have hexp_pos : 0 < Real.exp (x ^ 3 - 2 * x ^ 2 + δ) := Real.exp_pos _
    have hexp_le : Real.exp (x ^ 3 - 2 * x ^ 2 + δ) ≤ (1 - (3 / 1000 : ℝ))⁻¹ :=
      le_trans (Real.exp_le_exp.mpr hu_hi) (exp_le_inv_one_sub (by norm_num))
    have hpoly_abs : |3 * x ^ 2 - 4 * x| ≤ 44 / 100 := by
      calc |3 * x ^ 2 - 4 * x|
          ≤ |3 * x ^ 2| + |4 * x| := abs_sub _ _
        _ = 3 * x ^ 2 + 4 * |x| := by
            rw [abs_mul, abs_of_pos (by norm_num), abs_sq, abs_mul, abs_of_pos (by norm_num)]
        _ ≤ 3 * (101 / 1000 : ℝ) ^ 2 + 4 * (101 / 1000) := by linarith
        _ ≤ 44 / 100 := by norm_num
    rw [abs_mul, abs_of_pos hexp_pos]
    calc |3 * x ^ 2 - 4 * x| * Real.exp (x ^ 3 - 2 * x ^ 2 + δ)
        ≤ (44 / 100 : ℝ) * (1 - (3 / 1000 : ℝ))⁻¹ :=
          mul_le_mul hpoly_abs hexp_le hexp_pos.le (by norm_num)
      _ ≤ 1 / 2 := by norm_num

private lemma cubic_neg_monotone_bound {x c : ℝ} (hc : c < 0) (hxc : x ≤ c) :
    x ^ 3 - 2 * x ^ 2 ≤ c ^ 3 - 2 * c ^ 2 := by
  have h1 : 0 ≤ c - x := sub_nonneg.mpr hxc
  have h2 : 0 ≤ c ^ 2 + c * x + x ^ 2 - 2 * c - 2 * x := by
    have hcx : 0 ≤ c * x := mul_nonneg_of_nonpos_of_nonpos hc.le (le_trans hxc hc.le)
    nlinarith [sq_nonneg c, sq_nonneg x]
  have hprod : 0 ≤ (c - x) * (c ^ 2 + c * x + x ^ 2 - 2 * c - 2 * x) := mul_nonneg h1 h2
  linarith

private lemma exp_neg_1842641_bound :
    Real.exp (-(1842641 / 1000000 : ℝ)) ≤ 161 / 1000 := by
  have hsplit : -(1842641 / 1000000 : ℝ) = (-1 : ℝ) + (-1 : ℝ) + 157359 / 1000000 := by
    norm_num
  rw [hsplit, Real.exp_add, Real.exp_add]
  have he1 : 0 ≤ Real.exp (-1) := (Real.exp_pos _).le
  have he1_le : Real.exp (-1) ≤ 3678794412 / 10000000000 := by
    linarith [Real.exp_neg_one_lt_d9]
  have he2_pos : 0 ≤ Real.exp (157359 / 1000000 : ℝ) := (Real.exp_pos _).le
  have he2_le : Real.exp (157359 / 1000000 : ℝ) ≤ (1 - (157359 / 1000000 : ℝ))⁻¹ :=
    exp_le_inv_one_sub (by norm_num)
  have h12 : Real.exp (-1) * Real.exp (-1) ≤ (3678794412 / 10000000000 : ℝ) ^ 2 := by
    nlinarith
  have h123 : Real.exp (-1) * Real.exp (-1) * Real.exp (157359 / 1000000 : ℝ) ≤
      (3678794412 / 10000000000 : ℝ) ^ 2 * (1 - (157359 / 1000000 : ℝ))⁻¹ :=
    mul_le_mul h12 he2_le he2_pos (by positivity)
  linarith

private lemma exp_neg_1838437129_bound :
    Real.exp (-(1838437129 / 1000000000 : ℝ)) ≤ 162 / 1000 := by
  have hsplit :
      -(1838437129 / 1000000000 : ℝ) = (-1 : ℝ) + (-1 : ℝ) + 161562871 / 1000000000 := by
    norm_num
  rw [hsplit, Real.exp_add, Real.exp_add]
  have he1 : 0 ≤ Real.exp (-1) := (Real.exp_pos _).le
  have he1_le : Real.exp (-1) ≤ 3678794412 / 10000000000 := by
    linarith [Real.exp_neg_one_lt_d9]
  have he2_pos : 0 ≤ Real.exp (161562871 / 1000000000 : ℝ) := (Real.exp_pos _).le
  have he2_le : Real.exp (161562871 / 1000000000 : ℝ) ≤ (1 - (161562871 / 1000000000 : ℝ))⁻¹ :=
    exp_le_inv_one_sub (by norm_num)
  have h12 : Real.exp (-1) * Real.exp (-1) ≤ (3678794412 / 10000000000 : ℝ) ^ 2 := by
    nlinarith
  have h123 : Real.exp (-1) * Real.exp (-1) * Real.exp (161562871 / 1000000000 : ℝ) ≤
      (3678794412 / 10000000000 : ℝ) ^ 2 * (1 - (161562871 / 1000000000 : ℝ))⁻¹ :=
    mul_le_mul h12 he2_le he2_pos (by positivity)
  linarith

private lemma perturbed_exp_basin1_bounds {δ : ℝ}
    (hδ : δ ∈ Icc (-(1 / 1000 : ℝ)) (1 / 1000)) :
    (∀ x ∈ Icc (-(1012 / 1000 : ℝ)) (-(810 / 1000 : ℝ)),
      Real.exp (x ^ 3 - 2 * x ^ 2 + δ) - 1 ∈ Icc (-1 : ℝ) (-(839 / 1000 : ℝ))) ∧
    (∃ p₁ ∈ Icc (-(912 / 1000 : ℝ)) (-(910 / 1000 : ℝ)),
      Real.exp (p₁ ^ 3 - 2 * p₁ ^ 2 + δ) - 1 = p₁) ∧
    (∀ x ∈ Icc (-(1013 / 1000 : ℝ)) (-(809 / 1000 : ℝ)),
      |(3 * x ^ 2 - 4 * x) * Real.exp (x ^ 3 - 2 * x ^ 2 + δ)| ≤ 85 / 100) := by
  refine ⟨fun x hx ↦ ?_, ?_, fun x hx ↦ ?_⟩
  · have hlow : (-1 : ℝ) ≤ Real.exp (x ^ 3 - 2 * x ^ 2 + δ) - 1 := by
      linarith [Real.exp_pos (x ^ 3 - 2 * x ^ 2 + δ)]
    have hcubic : x ^ 3 - 2 * x ^ 2 ≤ -(1843641 / 1000000 : ℝ) := by
      have h := cubic_neg_monotone_bound (c := -(810 / 1000 : ℝ)) (by norm_num) hx.2
      linarith
    have hu : x ^ 3 - 2 * x ^ 2 + δ ≤ -(1842641 / 1000000 : ℝ) := by
      linarith [hδ.2]
    have hexp : Real.exp (x ^ 3 - 2 * x ^ 2 + δ) ≤ 161 / 1000 :=
      le_trans (Real.exp_le_exp.mpr hu) exp_neg_1842641_bound
    exact ⟨hlow, by linarith⟩
  · let f : ℝ → ℝ := fun x ↦ Real.exp (x ^ 3 - 2 * x ^ 2 + δ) - 1 - x
    have hfCont : Continuous f := by fun_prop
    have hexp_base : Real.exp (2 * Real.log 3 - 2 * Real.log 10) = 9 / 100 := by
      rw [show (2 : ℝ) * Real.log 3 - 2 * Real.log 10 =
        (Real.log 3 + Real.log 3) - (Real.log 10 + Real.log 10) by ring,
        Real.exp_sub, Real.exp_add, Real.exp_add,
        Real.exp_log (by norm_num), Real.exp_log (by norm_num)]
      norm_num
    have hlog10_hi : Real.log 10 < 23025850934 / 10000000000 := by
      rw [Real.log_ten_eq]
      linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]
    have hlog10_lo : (23025850926 / 10000000000 : ℝ) < Real.log 10 := by
      rw [Real.log_ten_eq]
      linarith [Real.log_two_gt_d9, Real.log_five_gt_d9]
    have hhi : f (-(910 / 1000 : ℝ)) ≤ 0 := by
      dsimp [f]
      have hu : (-(910 / 1000 : ℝ)) ^ 3 - 2 * (-(910 / 1000 : ℝ)) ^ 2 + δ <
          2 * Real.log 3 - 2 * Real.log 10 := by
        linarith [hδ.2, Real.log_three_gt_d9, hlog10_hi]
      have hexp : Real.exp ((-(910 / 1000 : ℝ)) ^ 3 - 2 * (-(910 / 1000 : ℝ)) ^ 2 + δ) <
          9 / 100 := by
        simpa only [hexp_base] using Real.exp_lt_exp.mpr hu
      linarith
    have hlo : 0 ≤ f (-(912 / 1000 : ℝ)) := by
      dsimp [f]
      have hu : (2 * Real.log 3 - 2 * Real.log 10) - 16 / 1000 <
          (-(912 / 1000 : ℝ)) ^ 3 - 2 * (-(912 / 1000 : ℝ)) ^ 2 + δ := by
        linarith [hδ.1, Real.log_three_lt_d9, hlog10_lo]
      have hexp_sub : (8856 / 100000 : ℝ) ≤
          Real.exp ((2 * Real.log 3 - 2 * Real.log 10) - 16 / 1000) := by
        rw [sub_eq_add_neg, Real.exp_add, hexp_base]
        have h1 : (984 / 1000 : ℝ) ≤ Real.exp (-(16 / 1000 : ℝ)) := by
          linarith [Real.add_one_le_exp (-(16 / 1000 : ℝ))]
        linarith
      have hexp : (8856 / 100000 : ℝ) <
          Real.exp ((-(912 / 1000 : ℝ)) ^ 3 - 2 * (-(912 / 1000 : ℝ)) ^ 2 + δ) :=
        lt_of_le_of_lt hexp_sub (Real.exp_lt_exp.mpr hu)
      linarith
    obtain ⟨p₁, hp₁mem, hp₁eq⟩ := intermediate_value_Icc'
      (by norm_num : -(912 / 1000 : ℝ) ≤ -(910 / 1000 : ℝ)) hfCont.continuousOn ⟨hhi, hlo⟩
    exact ⟨p₁, hp₁mem, sub_eq_zero.mp hp₁eq⟩
  · let φ : ℝ → ℝ := fun t ↦ (3 * t ^ 2 - 4 * t) * Real.exp (t ^ 3 - 2 * t ^ 2)
    let φ' : ℝ → ℝ :=
      fun t ↦ (6 * t - 4 + (3 * t ^ 2 - 4 * t) ^ 2) * Real.exp (t ^ 3 - 2 * t ^ 2)
    have hφDeriv : ∀ t : ℝ, HasDerivAt φ (φ' t) t := by
      intro t
      have h1 : HasDerivAt (fun s : ℝ ↦ 3 * s ^ 2 - 4 * s) (6 * t - 4) t := by
        have ha : HasDerivAt (fun s : ℝ ↦ 3 * s ^ 2) (6 * t) t := by
          refine ((hasDerivAt_pow 2 t).const_mul 3).congr_deriv ?_
          ring
        have hb : HasDerivAt (fun s : ℝ ↦ 4 * s) 4 t := by
          simpa using (hasDerivAt_id t).const_mul 4
        exact ha.fun_sub hb
      have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (s ^ 3 - 2 * s ^ 2))
          ((3 * t ^ 2 - 4 * t) * Real.exp (t ^ 3 - 2 * t ^ 2)) t := by
        have ha : HasDerivAt (fun s : ℝ ↦ s ^ 3) (3 * t ^ 2) t := by
          simpa using hasDerivAt_pow 3 t
        have hb : HasDerivAt (fun s : ℝ ↦ 2 * s ^ 2) (4 * t) t := by
          refine ((hasDerivAt_pow 2 t).const_mul 2).congr_deriv ?_
          ring
        refine (ha.fun_sub hb).exp.congr_deriv ?_
        ring
      refine (h1.mul h2).congr_deriv ?_
      dsimp [φ']
      ring
    have hφ_pos : 0 < φ x := by
      dsimp [φ]
      have hpoly : 0 < 3 * x ^ 2 - 4 * x := by nlinarith [hx.2]
      exact mul_pos hpoly (Real.exp_pos _)
    have hφ_le : φ x ≤ φ (-(809 / 1000 : ℝ)) := by
      have hneg := image_le_of_deriv_right_le_deriv_boundary
        (f := fun t ↦ -φ t) (f' := fun t ↦ -φ' t)
        (a := x) (b := -(809 / 1000 : ℝ))
        (B := fun _ ↦ -φ x) (B' := fun _ ↦ 0)
        (fun t _ ↦ (hφDeriv t).continuousAt.neg.continuousWithinAt)
        (fun t _ ↦ (hφDeriv t).neg.hasDerivWithinAt)
        le_rfl continuousOn_const
        (fun t _ ↦ (hasDerivAt_const t (-φ x)).hasDerivWithinAt)
        (fun t ht ↦ by
          have ht_mem : t ∈ Icc (-(1013 / 1000 : ℝ)) (-(809 / 1000 : ℝ)) :=
            ⟨le_trans hx.1 ht.1, ht.2.le⟩
          dsimp [φ']
          have hquad : (5 : ℝ) ≤ 3 * t ^ 2 - 4 * t := by nlinarith [ht_mem.1, ht_mem.2]
          have hlin : -(11 : ℝ) ≤ 6 * t - 4 := by linarith [ht_mem.1]
          have hfac : 0 ≤ 6 * t - 4 + (3 * t ^ 2 - 4 * t) ^ 2 := by nlinarith
          have hpos : 0 ≤ (6 * t - 4 + (3 * t ^ 2 - 4 * t) ^ 2) * Real.exp (t ^ 3 - 2 * t ^ 2) :=
            mul_nonneg hfac (Real.exp_pos _).le
          linarith)
        (right_mem_Icc.mpr hx.2)
      linarith
    have hφ_end : φ (-(809 / 1000 : ℝ)) ≤ 843 / 1000 := by
      dsimp [φ]
      have hp : 3 * (-(809 / 1000 : ℝ)) ^ 2 - 4 * (-(809 / 1000 : ℝ)) = 5199443 / 1000000 := by
        norm_num
      have he_eq : (-(809 / 1000 : ℝ)) ^ 3 - 2 * (-(809 / 1000 : ℝ)) ^ 2 =
          -(1838437129 / 1000000000 : ℝ) := by
        norm_num
      rw [hp, he_eq]
      linarith [exp_neg_1838437129_bound]
    have hexp_δ_pos : 0 < Real.exp δ := Real.exp_pos δ
    have hexp_δ_le : Real.exp δ ≤ 1000 / 999 := by
      have h1 : Real.exp δ ≤ (1 - (1 / 1000 : ℝ))⁻¹ :=
        le_trans (Real.exp_le_exp.mpr hδ.2) (exp_le_inv_one_sub (by norm_num))
      linarith
    have hprod_eq : (3 * x ^ 2 - 4 * x) * Real.exp (x ^ 3 - 2 * x ^ 2 + δ) = φ x * Real.exp δ := by
      dsimp [φ]
      rw [Real.exp_add]
      ring
    rw [hprod_eq, abs_of_pos (mul_pos hφ_pos hexp_δ_pos)]
    calc φ x * Real.exp δ
        ≤ (843 / 1000 : ℝ) * (1000 / 999) :=
          mul_le_mul (le_trans hφ_le hφ_end) hexp_δ_le hexp_δ_pos.le (by norm_num)
      _ ≤ 85 / 100 := by norm_num

private noncomputable def expBasinLo (i : Fin 2) : ℝ :=
  if i = 0 then -(1 / 10 : ℝ) else -(1012 / 1000 : ℝ)

private noncomputable def expBasinHi (i : Fin 2) : ℝ :=
  if i = 0 then (1 / 10 : ℝ) else -(810 / 1000 : ℝ)

private noncomputable def expBasinK (i : Fin 2) : ℝ :=
  if i = 0 then (1 / 2 : ℝ) else (85 / 100 : ℝ)

private lemma perturbed_exp_two_basins {δ : ℝ}
    (hδ : δ ∈ Icc (-(1 / 1000 : ℝ)) (1 / 1000)) :
    let f : ℝ → ℝ := fun x ↦ Real.exp (x ^ 3 - 2 * x ^ 2 + δ) - 1
    ∃ p : Fin 2 → ℝ,
      p 0 ≠ p 1 ∧
      (∀ i, IsFixedPtOn (Icc (expBasinLo i) (expBasinHi i)) f (p i)) ∧
      (p 0 ∈ Icc (-(3 / 100 : ℝ)) (3 / 100)) ∧
      (p 1 ∈ Icc (-(912 / 1000 : ℝ)) (-(910 / 1000 : ℝ))) ∧
      (∀ i, ∃ ε > (0 : ℝ), ∃ c > (0 : ℝ),
        Icc (p i - ε) (p i + ε) ⊆ Icc (expBasinLo i) (expBasinHi i) ∧
        ∀ x₀ ∈ Icc (p i - ε) (p i + ε),
          Tendsto (fun t ↦ f^[t] x₀) atTop (𝓝 (p i)) ∧
          ∀ t : ℕ, 2 ≤ t → |f^[t] x₀ - p i| ≤ expBasinK i ^ t * (c * ε)) := by
  intro f
  let f' : ℝ → ℝ := fun x ↦ (3 * x ^ 2 - 4 * x) * Real.exp (x ^ 3 - 2 * x ^ 2 + δ)
  have hfDeriv : ∀ x, HasDerivAt f (f' x) x := hasDerivAt_perturbed_exp δ
  obtain ⟨hMap0, hDer0⟩ := perturbed_exp_basin0_bounds hδ
  obtain ⟨hMap1, ⟨p₁_iv, hp₁_iv_mem, hp₁_iv_fix⟩, hDer1⟩ := perturbed_exp_basin1_bounds hδ
  have hBanach : ∀ i : Fin 2, (∃! p, IsFixedPtOn (Icc (expBasinLo i) (expBasinHi i)) f p) ∧
      ∀ p, IsFixedPtOn (Icc (expBasinLo i) (expBasinHi i)) f p →
        ∀ x₀ ∈ Icc (expBasinLo i) (expBasinHi i),
          (∀ t : ℕ, f^[t] x₀ ∈ Icc (expBasinLo i) (expBasinHi i)) ∧
          Tendsto (fun t ↦ f^[t] x₀) atTop (𝓝 p) ∧
          (∀ t : ℕ, |f^[t] x₀ - p| ≤
            expBasinK i ^ t / (1 - expBasinK i) * |f x₀ - x₀|) ∧
          (∀ t : ℕ, 1 ≤ t → |f^[t] x₀ - p| ≤
            expBasinK i / (1 - expBasinK i) * |f^[t] x₀ - f^[t - 1] x₀|) ∧
          (∀ t : ℕ, 1 ≤ t → |f^[t] x₀ - p| ≤ expBasinK i * |f^[t - 1] x₀ - p|) := by
    intro i
    fin_cases i
    · refine scalar_banach_fixed_point
        (nonempty_Icc.mpr (by dsimp [expBasinLo, expBasinHi]; norm_num))
        isClosed_Icc (convex_Icc _ _) (fun x _ ↦ (hfDeriv x).hasDerivWithinAt)
        (fun x hx ↦ ?_) (by norm_num [expBasinK]) (fun x hx ↦ ?_)
      · dsimp [expBasinLo, expBasinHi] at hx ⊢
        have h := hMap0 x hx
        exact ⟨by linarith [h.1], by linarith [h.2]⟩
      · dsimp [expBasinLo, expBasinHi] at hx
        exact hDer0 x ⟨by linarith [hx.1], by linarith [hx.2]⟩
    · refine scalar_banach_fixed_point
        (nonempty_Icc.mpr (by dsimp [expBasinLo, expBasinHi]; norm_num))
        isClosed_Icc (convex_Icc _ _) (fun x _ ↦ (hfDeriv x).hasDerivWithinAt)
        (fun x hx ↦ ?_) (by norm_num [expBasinK]) (fun x hx ↦ ?_)
      · dsimp [expBasinLo, expBasinHi] at hx ⊢
        have h := hMap1 x hx
        exact ⟨by linarith [h.1], by linarith [h.2]⟩
      · dsimp [expBasinLo, expBasinHi] at hx
        exact hDer1 x ⟨by linarith [hx.1], by linarith [hx.2]⟩
  let p : Fin 2 → ℝ := fun i ↦ (hBanach i).1.exists.choose
  have hpFix : ∀ i, IsFixedPtOn (Icc (expBasinLo i) (expBasinHi i)) f (p i) :=
    fun i ↦ (hBanach i).1.exists.choose_spec
  have hne : p 0 ≠ p 1 := by
    intro heq
    have h0 := (hpFix 0).mem
    have h1 := heq ▸ (hpFix 1).mem
    dsimp [expBasinLo, expBasinHi] at h0 h1
    linarith [h0.1, h1.2]
  have hp0_mem : p 0 ∈ Icc (-(3 / 100 : ℝ)) (3 / 100) := by
    rw [← (hpFix 0).eq]
    exact hMap0 (p 0) (hpFix 0).mem
  have hp1_mem : p 1 ∈ Icc (-(912 / 1000 : ℝ)) (-(910 / 1000 : ℝ)) := by
    have hp₁_in : p₁_iv ∈ Icc (expBasinLo 1) (expBasinHi 1) := by
      dsimp [expBasinLo, expBasinHi]
      exact ⟨by linarith [hp₁_iv_mem.1], by linarith [hp₁_iv_mem.2]⟩
    have hp₁_on : IsFixedPtOn (Icc (expBasinLo 1) (expBasinHi 1)) f p₁_iv :=
      (isFixedPtOn_iff _ _ _).mpr ⟨hp₁_in, hp₁_iv_fix⟩
    have heq : p 1 = p₁_iv := (hBanach 1).1.unique (hpFix 1) hp₁_on
    rwa [heq]
  refine ⟨p, hne, hpFix, hp0_mem, hp1_mem, fun i ↦ ?_⟩
  let ε : ℝ := if i = 0 then (7 / 100 : ℝ) else (9 / 100 : ℝ)
  have hε_pos : 0 < ε := by
    fin_cases i <;> norm_num [ε]
  have hSub : Icc (p i - ε) (p i + ε) ⊆ Icc (expBasinLo i) (expBasinHi i) := by
    intro x hx
    fin_cases i
    · dsimp [expBasinLo, expBasinHi, ε] at hx ⊢
      exact ⟨by linarith [hx.1, hp0_mem.1], by linarith [hx.2, hp0_mem.2]⟩
    · dsimp [expBasinLo, expBasinHi, ε] at hx ⊢
      exact ⟨by linarith [hx.1, hp1_mem.1], by linarith [hx.2, hp1_mem.2]⟩
  have hK0 : 0 ≤ expBasinK i := by
    fin_cases i <;> norm_num [expBasinK]
  have hK1 : expBasinK i < 1 := by
    fin_cases i <;> norm_num [expBasinK]
  have h1K : 0 < 1 - expBasinK i := sub_pos.mpr hK1
  refine ⟨ε, hε_pos, 2 / (1 - expBasinK i), div_pos two_pos h1K, hSub, fun x₀ hx₀ ↦ ?_⟩
  obtain ⟨_, hTendsto, hApriori, _, hStep⟩ :=
    (hBanach i).2 (p i) (hpFix i) x₀ (hSub hx₀)
  refine ⟨hTendsto, fun t _ ↦ ?_⟩
  have hx₀_abs : |x₀ - p i| ≤ ε := abs_le.mpr ⟨by linarith [hx₀.1], by linarith [hx₀.2]⟩
  have h1 : |f x₀ - p i| ≤ expBasinK i * |x₀ - p i| := by
    simpa using hStep 1 le_rfl
  have hKmul : expBasinK i * |x₀ - p i| ≤ 1 * ε :=
    mul_le_mul hK1.le hx₀_abs (abs_nonneg _) zero_le_one
  have hdiff : |f x₀ - x₀| ≤ 2 * ε := by
    calc |f x₀ - x₀|
        = |(f x₀ - p i) + (p i - x₀)| := by ring_nf
      _ ≤ |f x₀ - p i| + |p i - x₀| := abs_add_le _ _
      _ = |f x₀ - p i| + |x₀ - p i| := by rw [abs_sub_comm (p i) x₀]
      _ ≤ expBasinK i * |x₀ - p i| + |x₀ - p i| := add_le_add_left h1 _
      _ ≤ 2 * ε := by linarith
  calc |f^[t] x₀ - p i|
      ≤ expBasinK i ^ t / (1 - expBasinK i) * |f x₀ - x₀| := hApriori t
    _ ≤ expBasinK i ^ t / (1 - expBasinK i) * (2 * ε) :=
        mul_le_mul_of_nonneg_left hdiff (div_nonneg (pow_nonneg hK0 t) h1K.le)
    _ = expBasinK i ^ t * (2 / (1 - expBasinK i) * ε) := by ring

end UniformBasin1D

/-! ### Univariate, 3D, and $d$-Dimensional Dummy-Variable Lemmas -/

section DummyVariableCase

/-- Univariate exponential function `expReduced x = exp(x^3 - 2*x^2) - 1` has at least two
attracting fixed points `p 0 ≠ p 1` with local geometric convergence rates. -/
theorem expReduced_two_fixed_points :
    ∃ p : Fin 2 → ℝ, p 0 ≠ p 1 ∧ (∀ i, IsFixedPt expReduced (p i)) ∧
      ∀ i, ∃ ε > (0 : ℝ), ∃ c > (0 : ℝ), ∃ K ∈ Ico (0 : ℝ) 1,
        ∀ x₀ ∈ Icc (p i - ε) (p i + ε),
          Tendsto (fun t ↦ expReduced^[t] x₀) atTop (𝓝 (p i)) ∧
          ∀ t : ℕ, 2 ≤ t → |expReduced^[t] x₀ - p i| ≤ K ^ t * (c * ε) := by
  have hδ0 : (0 : ℝ) ∈ Icc (-(1 / 1000 : ℝ)) (1 / 1000) := ⟨by norm_num, by norm_num⟩
  obtain ⟨p, hne, hpFix, _, _, hConv⟩ := perturbed_exp_two_basins hδ0
  have hf_eq : (fun x : ℝ ↦ Real.exp (x ^ 3 - 2 * x ^ 2 + 0) - 1) = expReduced := by
    ext x
    rw [add_zero, expReduced_def]
  rw [hf_eq] at hpFix hConv
  refine ⟨p, hne, fun i ↦ (hpFix i).eq, fun i ↦ ?_⟩
  obtain ⟨ε, hε, c, hc, _, hBasin⟩ := hConv i
  have hK : expBasinK i ∈ Ico (0 : ℝ) 1 := by
    fin_cases i <;> exact ⟨by norm_num [expBasinK], by norm_num [expBasinK]⟩
  exact ⟨ε, hε, c, hc, expBasinK i, hK, hBasin⟩

/-- 3D representation of the target map `(f₁, f₂, f₃)` as a single neural network layer with
cubic-exponential activation `expActWith C`. -/
theorem exp_act_3d_representation (C : ℝ) :
    let u : Fin 3 → ℝ := ![1, 1, C - 1]
    let f₁ : (Fin 3 → ℝ) → ℝ := fun x ↦ expActWith C (dotProduct u x)
    let f₂ : (Fin 3 → ℝ) → ℝ := fun _ ↦ 1
    let f₃ : (Fin 3 → ℝ) → ℝ := fun _ ↦ 1
    ∃ a₀ a₁ a₂ a₃ : ℝ, ∃ w : Fin 3 → Fin 3 → ℝ,
      (∀ z : ℝ, expActWith C z = Real.exp (a₃ * z ^ 3 + a₂ * z ^ 2 + a₁ * z + a₀) - 1) ∧
      (∀ x : Fin 3 → ℝ,
        expActWith C (dotProduct (w 0) x) = f₁ x ∧
        expActWith C (dotProduct (w 1) x) = f₂ x ∧
        expActWith C (dotProduct (w 2) x) = f₃ x) ∧
      w 0 = u ∧ w 1 = 0 ∧ w 2 = 0 := by
  intro u f₁ f₂ f₃
  refine ⟨Real.log 2, 3 * C ^ 2 + 4 * C, -2 - 3 * C, 1, ![u, 0, 0], fun z ↦ ?_, fun x ↦ ?_,
    rfl, rfl, rfl⟩
  · rw [expActWith_def]
    ring_nf
  · refine ⟨rfl, ?_, ?_⟩
    · dsimp [f₂]
      rw [zero_dotProduct, expActWith_zero]
    · dsimp [f₃]
      rw [zero_dotProduct, expActWith_zero]

/-- 3D dummy-variable reduction: at `C = expExactC` and `x = ![x₁, 1, 1]`, the first coordinate
evaluates to `exp(x₁^3 - 2*x₁^2) - 1`. -/
theorem exp_dummy_reduction (x₁ : ℝ) :
    let u : Fin 3 → ℝ := ![1, 1, expExactC - 1]
    expActWith expExactC (dotProduct u ![x₁, 1, 1]) = Real.exp (x₁ ^ 3 - 2 * x₁ ^ 2) - 1 := by
  intro u
  have hdot : dotProduct u ![x₁, 1, 1] = x₁ + expExactC := by
    simp [u, dotProduct, Fin.sum_univ_three]
  rw [hdot, expActWith_exact_shift, expReduced_def]

private lemma loopedNN_dummy_orbit {d : ℕ} (hd : 1 ≤ d)
    (W : Matrix (Fin d) (Fin d) ℝ) (w₀ : Fin d → ℝ)
    (hRow0 : W ⟨0, hd⟩ = w₀) (hRowPos : ∀ j : Fin d, j.val ≠ 0 → W j = 0)
    (hDot : ∀ x₁ : ℝ, dotProduct w₀ (fun k : Fin d ↦ if k.val = 0 then x₁ else 1) =
      x₁ + expApproxC) :
    let δ := expApproxC ^ 3 + 2 * expApproxC ^ 2 + Real.log 2
    let f : ℝ → ℝ := fun x ↦ Real.exp (x ^ 3 - 2 * x ^ 2 + δ) - 1
    (∀ x : Fin d → ℝ, (∀ k : Fin d, k.val ≠ 0 → x k = 1) →
      loopLayer W 0 expAct x =
        fun j : Fin d ↦ if j.val = 0 then f (x ⟨0, hd⟩) else 1) ∧
    (∀ (t : ℕ) (x₀ : Fin d → ℝ), (∀ k : Fin d, k.val ≠ 0 → x₀ k = 1) →
      loopedNN W 0 expAct t x₀ =
        fun j : Fin d ↦ if j.val = 0 then f^[t] (x₀ ⟨0, hd⟩) else 1) := by
  intro δ f
  have hLayer : ∀ x : Fin d → ℝ, (∀ k : Fin d, k.val ≠ 0 → x k = 1) →
      loopLayer W 0 expAct x =
        fun j : Fin d ↦ if j.val = 0 then f (x ⟨0, hd⟩) else 1 := by
    intro x hx
    have hx_eq : x = fun k : Fin d ↦ if k.val = 0 then x ⟨0, hd⟩ else 1 := by
      ext k
      split_ifs with hk
      · congr 1
        exact Fin.ext hk
      · exact hx k hk
    ext j
    rw [loopLayer_apply, Pi.zero_apply, add_zero]
    split_ifs with hj
    · have hj0 : j = ⟨0, hd⟩ := Fin.ext hj
      rw [hj0, Matrix.mulVec, hRow0]
      change expAct (dotProduct w₀ x) = f (x ⟨0, hd⟩)
      rw [hx_eq, hDot (x ⟨0, hd⟩), expAct_def, expActWith_shift_eq]
      simp [f, δ]
    · have hmul : (W.mulVec x) j = 0 := by
        rw [Matrix.mulVec, hRowPos j hj]
        change dotProduct 0 x = 0
        rw [zero_dotProduct]
      rw [hmul, expAct_def, expActWith_zero]
  refine ⟨hLayer, fun t x₀ hx₀ ↦ ?_⟩
  induction t with
  | zero =>
    rw [loopedNN_zero]
    ext j
    split_ifs with hj
    · congr 1
      exact Fin.ext hj
    · exact hx₀ j hj
  | succ t ih =>
    rw [loopedNN_succ, ih]
    have hmem : ∀ k : Fin d, k.val ≠ 0 →
        (fun j : Fin d ↦ if j.val = 0 then f^[t] (x₀ ⟨0, hd⟩) else 1) k = 1 := by
      intro k hk
      simp [hk]
    rw [hLayer _ hmem]
    ext j
    simp only [↓reduceIte, Function.iterate_succ_apply']

/-- 3D looped neural network with exponential activation `expAct` (at `expApproxC = -2.15`)
admits a weight matrix `W` with two distinct attracting fixed points and local geometric
convergence rates. -/
theorem exp_nn_3d_two_fixed_points :
    ∃ (W : Matrix (Fin 3) (Fin 3) ℝ) (p : Fin 2 → Fin 3 → ℝ),
      p 0 ≠ p 1 ∧
      (∀ i, IsFixedPt (loopLayer W 0 expAct) (p i)) ∧
      ∀ i, ∃ ε > (0 : ℝ), ∃ c > (0 : ℝ), ∃ K ∈ Ico (0 : ℝ) 1,
        ∀ x₀ : Fin 3 → ℝ,
          x₀ 0 ∈ Icc (p i 0 - ε) (p i 0 + ε) → x₀ 1 = 1 → x₀ 2 = 1 →
          Tendsto (fun t ↦ loopedNN W 0 expAct t x₀) atTop (𝓝 (p i)) ∧
          ∀ t : ℕ, 2 ≤ t → ‖loopedNN W 0 expAct t x₀ - p i‖ ≤ K ^ t * (c * ε) := by
  let w₀ : Fin 3 → ℝ := ![1, 1, expApproxC - 1]
  let W : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![w₀, 0, 0]
  have hRow0 : W ⟨0, by omega⟩ = w₀ := rfl
  have hRowPos : ∀ j : Fin 3, j.val ≠ 0 → W j = 0 := by
    intro j hj
    fin_cases j
    · exact absurd rfl hj
    · rfl
    · rfl
  have hDot : ∀ x₁ : ℝ, dotProduct w₀ (fun k : Fin 3 ↦ if k.val = 0 then x₁ else 1) =
      x₁ + expApproxC := by
    intro x₁
    simp [w₀, dotProduct, Fin.sum_univ_three]
  obtain ⟨hLayer, hIter⟩ :=
    loopedNN_dummy_orbit (by omega : 1 ≤ 3) W w₀ hRow0 hRowPos hDot
  have hδ : expApproxC ^ 3 + 2 * expApproxC ^ 2 + Real.log 2 ∈
      Icc (-(1 / 1000 : ℝ)) (1 / 1000) := by
    obtain ⟨h1, h2⟩ := expApproxC_residual_bounds
    exact ⟨by linarith, by linarith⟩
  obtain ⟨q, hqne, hqFix, _, _, hqConv⟩ := perturbed_exp_two_basins hδ
  let p : Fin 2 → Fin 3 → ℝ := fun i j ↦ if j.val = 0 then q i else 1
  refine ⟨W, p, fun heq ↦ hqne (by simpa [p] using congrFun heq 0), fun i ↦ ?_, fun i ↦ ?_⟩
  · have hp_one : ∀ k : Fin 3, k.val ≠ 0 → p i k = 1 :=
      fun k hk ↦ by simp only [p, hk, ↓reduceIte]
    rw [IsFixedPt, hLayer (p i) hp_one]
    ext j
    dsimp [p]
    split_ifs with hj
    · exact (hqFix i).eq
    · rfl
  · obtain ⟨ε, hε, c, hc, _, hBasin⟩ := hqConv i
    have hK : expBasinK i ∈ Ico (0 : ℝ) 1 := by
      fin_cases i <;> exact ⟨by norm_num [expBasinK], by norm_num [expBasinK]⟩
    refine ⟨ε, hε, c, hc, expBasinK i, hK, fun x₀ hx₀ hx1 hx2 ↦ ?_⟩
    have hx_one : ∀ k : Fin 3, k.val ≠ 0 → x₀ k = 1 := by
      intro k hk
      fin_cases k
      · exact absurd rfl hk
      · exact hx1
      · exact hx2
    obtain ⟨hTend, hRate⟩ := hBasin (x₀ 0) (by simpa [p] using hx₀)
    have hIter_eq : ∀ t : ℕ, loopedNN W 0 expAct t x₀ =
        fun j : Fin 3 ↦ if j.val = 0 then
          (fun x ↦ Real.exp (x ^ 3 - 2 * x ^ 2 +
            (expApproxC ^ 3 + 2 * expApproxC ^ 2 + Real.log 2)) - 1)^[t] (x₀ 0)
        else 1 := fun t ↦ hIter t x₀ hx_one
    refine ⟨?_, fun t ht ↦ ?_⟩
    · rw [tendsto_pi_nhds]
      intro j
      simp_rw [hIter_eq]
      fin_cases j
      · exact hTend
      · exact tendsto_const_nhds
      · exact tendsto_const_nhds
    · have hnonneg : 0 ≤ expBasinK i ^ t * (c * ε) :=
        mul_nonneg (pow_nonneg hK.1 t) (mul_pos hc hε).le
      rw [pi_norm_le_iff_of_nonneg hnonneg]
      intro j
      rw [Pi.sub_apply, Real.norm_eq_abs, hIter_eq t]
      fin_cases j
      · exact hRate t ht
      · simpa [p] using hnonneg
      · simpa [p] using hnonneg

/-- Weight vector `u = [1, 1/(d-1), ..., 1/(d-1), 1/(d-1) + C - 1] ∈ ℝ^d` for the
`d`-dimensional dummy-variable construction (`2 ≤ d`). -/
noncomputable def expWeightVec (d : ℕ) (C : ℝ) : Fin d → ℝ :=
  fun k ↦ if k.val = 0 then 1
    else if k.val = d - 1 then 1 / ((d : ℝ) - 1) + C - 1
    else 1 / ((d : ℝ) - 1)

lemma expWeightVec_def (d : ℕ) (C : ℝ) :
    expWeightVec d C = fun k ↦ if k.val = 0 then 1
      else if k.val = d - 1 then 1 / ((d : ℝ) - 1) + C - 1
      else 1 / ((d : ℝ) - 1) :=
  rfl

@[simp, grind =]
lemma expWeightVec_apply (d : ℕ) (C : ℝ) (k : Fin d) :
    expWeightVec d C k = if k.val = 0 then 1
      else if k.val = d - 1 then 1 / ((d : ℝ) - 1) + C - 1
      else 1 / ((d : ℝ) - 1) :=
  rfl

private lemma dotProduct_expWeightVec {d : ℕ} (hd : 2 ≤ d) (C x₁ : ℝ) :
    dotProduct (expWeightVec d C) (fun k : Fin d ↦ if k.val = 0 then x₁ else 1) = x₁ + C := by
  have hd_sub_ne : (d : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd
    linarith
  let j₀ : Fin d := ⟨0, by omega⟩
  let jLast : Fin d := ⟨d - 1, by omega⟩
  have hterm : ∀ k : Fin d,
      expWeightVec d C k * (if k.val = 0 then x₁ else 1) =
        (if k = j₀ then x₁ else 1 / ((d : ℝ) - 1)) +
        (if k = jLast then C - 1 else 0) := by
    intro k
    have h0d : (0 : ℕ) ≠ d - 1 := by omega
    have hd0 : d - 1 ≠ 0 := by omega
    dsimp [expWeightVec, j₀, jLast]
    simp only [Fin.ext_iff]
    by_cases hk0 : k.val = 0
    · rw [hk0]
      simp only [↓reduceIte, h0d, one_mul, add_zero]
    · by_cases hkLast : k.val = d - 1
      · rw [hkLast]
        simp only [hd0, ↓reduceIte, mul_one]
        ring
      · simp only [hk0, hkLast, ↓reduceIte, mul_one, add_zero]
  rw [dotProduct]
  simp_rw [hterm, Finset.sum_add_distrib]
  have hsum1 : (∑ k : Fin d, if k = j₀ then x₁ else 1 / ((d : ℝ) - 1)) = x₁ + 1 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
    simp only [↓reduceIte]
    have hrest : ∑ k ∈ Finset.univ.erase j₀, (if k = j₀ then x₁ else 1 / ((d : ℝ) - 1)) =
        ∑ _k ∈ Finset.univ.erase j₀, (1 / ((d : ℝ) - 1) : ℝ) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hne : k ≠ j₀ := Finset.ne_of_mem_erase hk
      simp only [hne, ↓reduceIte]
    rw [hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j₀),
      Finset.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one,
      mul_one_div_cancel hd_sub_ne]
  have hsum2 : (∑ k : Fin d, if k = jLast then C - 1 else 0) = C - 1 := by
    simp [jLast]
  rw [hsum1, hsum2]
  ring

/-- `d`-dimensional (`2 ≤ d`) representation of the target map as a single neural network layer
with cubic-exponential activation `expActWith C`. -/
theorem exp_act_d_representation {d : ℕ} (hd : 2 ≤ d) (C : ℝ) :
    let u : Fin d → ℝ := expWeightVec d C
    let f : Fin d → (Fin d → ℝ) → ℝ :=
      fun i x ↦ if i.val = 0 then expActWith C (dotProduct u x) else 1
    ∃ a₀ a₁ a₂ a₃ : ℝ, ∃ w : Fin d → Fin d → ℝ,
      (∀ z : ℝ, expActWith C z = Real.exp (a₃ * z ^ 3 + a₂ * z ^ 2 + a₁ * z + a₀) - 1) ∧
      (∀ (i : Fin d) (x : Fin d → ℝ), expActWith C (dotProduct (w i) x) = f i x) ∧
      w ⟨0, by omega⟩ = u ∧ (∀ i : Fin d, i.val ≠ 0 → w i = 0) := by
  intro u f
  let w : Fin d → Fin d → ℝ := fun i ↦ if i.val = 0 then u else 0
  refine ⟨Real.log 2, 3 * C ^ 2 + 4 * C, -2 - 3 * C, 1, w, fun z ↦ ?_, fun i x ↦ ?_, ?_, ?_⟩
  · rw [expActWith_def]
    ring_nf
  · dsimp [w, f]
    split_ifs with hi
    · rfl
    · simp [expActWith_zero]
  · simp [w]
  · intro i hi
    simp [w, hi]

/-- `d`-dimensional (`2 ≤ d`) dummy-variable reduction: at `C = expExactC`, the first coordinate
evaluates to `exp(x₁^3 - 2*x₁^2) - 1`. -/
theorem exp_dummy_reduction_d {d : ℕ} (hd : 2 ≤ d) (x₁ : ℝ) :
    expActWith expExactC
      (dotProduct (expWeightVec d expExactC) (fun k : Fin d ↦ if k.val = 0 then x₁ else 1)) =
      Real.exp (x₁ ^ 3 - 2 * x₁ ^ 2) - 1 := by
  rw [dotProduct_expWeightVec hd expExactC x₁, expActWith_exact_shift, expReduced_def]

/-- `d`-dimensional (`2 ≤ d`) looped neural network with exponential activation `expAct` (at
`expApproxC = -2.15`) admits a weight matrix `W` with two distinct attracting fixed points and
local geometric convergence rates. -/
theorem exp_nn_d_two_fixed_points {d : ℕ} (hd : 2 ≤ d) :
    ∃ (W : Matrix (Fin d) (Fin d) ℝ) (p : Fin 2 → Fin d → ℝ),
      p 0 ≠ p 1 ∧
      (∀ i, IsFixedPt (loopLayer W 0 expAct) (p i)) ∧
      ∀ i, ∃ ε > (0 : ℝ), ∃ c > (0 : ℝ), ∃ K ∈ Ico (0 : ℝ) 1,
        ∀ x₀ : Fin d → ℝ,
          x₀ ⟨0, by omega⟩ ∈ Icc (p i ⟨0, by omega⟩ - ε) (p i ⟨0, by omega⟩ + ε) →
          (∀ k : Fin d, k.val ≠ 0 → x₀ k = 1) →
          Tendsto (fun t ↦ loopedNN W 0 expAct t x₀) atTop (𝓝 (p i)) ∧
          ∀ t : ℕ, 2 ≤ t → ‖loopedNN W 0 expAct t x₀ - p i‖ ≤ K ^ t * (c * ε) := by
  have hd1 : 1 ≤ d := by omega
  let w₀ : Fin d → ℝ := expWeightVec d expApproxC
  let W : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun j ↦ if j.val = 0 then w₀ else 0
  have hRow0 : W ⟨0, hd1⟩ = w₀ := by
    ext k
    simp [W]
  have hRowPos : ∀ j : Fin d, j.val ≠ 0 → W j = 0 := by
    intro j hj
    ext k
    simp [W, hj]
  have hDot : ∀ x₁ : ℝ, dotProduct w₀ (fun k : Fin d ↦ if k.val = 0 then x₁ else 1) =
      x₁ + expApproxC :=
    dotProduct_expWeightVec hd expApproxC
  obtain ⟨hLayer, hIter⟩ := loopedNN_dummy_orbit hd1 W w₀ hRow0 hRowPos hDot
  have hδ : expApproxC ^ 3 + 2 * expApproxC ^ 2 + Real.log 2 ∈
      Icc (-(1 / 1000 : ℝ)) (1 / 1000) := by
    obtain ⟨h1, h2⟩ := expApproxC_residual_bounds
    exact ⟨by linarith, by linarith⟩
  obtain ⟨q, hqne, hqFix, _, _, hqConv⟩ := perturbed_exp_two_basins hδ
  let p : Fin 2 → Fin d → ℝ := fun i j ↦ if j.val = 0 then q i else 1
  have hne : p 0 ≠ p 1 := by
    intro heq
    have h0 := congrFun heq ⟨0, hd1⟩
    simp only [p, ↓reduceIte] at h0
    exact hqne h0
  refine ⟨W, p, hne, fun i ↦ ?_, fun i ↦ ?_⟩
  · have hp_one : ∀ k : Fin d, k.val ≠ 0 → p i k = 1 :=
      fun k hk ↦ by simp only [p, hk, ↓reduceIte]
    rw [IsFixedPt, hLayer (p i) hp_one]
    ext j
    dsimp [p]
    split_ifs with hj
    · exact (hqFix i).eq
    · rfl
  · obtain ⟨ε, hε, c, hc, _, hBasin⟩ := hqConv i
    have hK : expBasinK i ∈ Ico (0 : ℝ) 1 := by
      fin_cases i <;> exact ⟨by norm_num [expBasinK], by norm_num [expBasinK]⟩
    refine ⟨ε, hε, c, hc, expBasinK i, hK, fun x₀ hx₀ hx_one ↦ ?_⟩
    obtain ⟨hTend, hRate⟩ := hBasin (x₀ ⟨0, hd1⟩) (by simpa [p] using hx₀)
    have hIter_eq : ∀ t : ℕ, loopedNN W 0 expAct t x₀ =
        fun j : Fin d ↦ if j.val = 0 then
          (fun x ↦ Real.exp (x ^ 3 - 2 * x ^ 2 +
            (expApproxC ^ 3 + 2 * expApproxC ^ 2 + Real.log 2)) - 1)^[t] (x₀ ⟨0, hd1⟩)
        else 1 := fun t ↦ hIter t x₀ hx_one
    refine ⟨?_, fun t ht ↦ ?_⟩
    · rw [tendsto_pi_nhds]
      intro j
      simp_rw [hIter_eq]
      by_cases hj : j.val = 0
      · simp only [p, hj, ↓reduceIte]
        exact hTend
      · simp only [p, hj, ↓reduceIte]
        exact tendsto_const_nhds
    · have hnonneg : 0 ≤ expBasinK i ^ t * (c * ε) :=
        mul_nonneg (pow_nonneg hK.1 t) (mul_pos hc hε).le
      rw [pi_norm_le_iff_of_nonneg hnonneg]
      intro j
      rw [Pi.sub_apply, Real.norm_eq_abs, hIter_eq t]
      by_cases hj : j.val = 0
      · simp only [p, hj, ↓reduceIte]
        exact hRate t ht
      · simp only [p, hj, ↓reduceIte, sub_self, abs_zero]
        exact hnonneg

end DummyVariableCase

/-! ### Exponentially Many Robust Fixed Points in $d$ Dimensions -/

section ExponentiallyManyFixedPoints

private noncomputable def expSignLo (b : Bool) : ℝ :=
  if b then -(1012 / 1000 : ℝ) else -(1 / 10 : ℝ)

private noncomputable def expSignHi (b : Bool) : ℝ :=
  if b then -(810 / 1000 : ℝ) else (1 / 10 : ℝ)

private lemma expSignLo_le_hi (b : Bool) : expSignLo b ≤ expSignHi b := by
  cases b <;> norm_num [expSignLo, expSignHi]

private lemma expSign_disjoint {b₁ b₂ : Bool} (hne : b₁ ≠ b₂) :
    Disjoint (Icc (expSignLo b₁) (expSignHi b₁)) (Icc (expSignLo b₂) (expSignHi b₂)) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  cases b₁ <;> cases b₂
  · exact hne rfl
  · norm_num [expSignLo, expSignHi] at hx₁ hx₂
    linarith
  · norm_num [expSignLo, expSignHi] at hx₁ hx₂
    linarith
  · exact hne rfl

/-- Main exponential-activation theorem: for every dimension `d ≥ 1`, there exists a threshold
`M₀ > d` such that for all `m ≥ M₀`, the `d`-dimensional looped neural network with activation
`expAct`, weight matrix `W_{jj} = 1`, `W_{jk} = 1/m^2` (`j ≠ k`), and constant bias
`b_j = expApproxC` admits `2^d` pairwise distinct robust fixed points `p σ` (`σ : Fin d → Bool`),
each with an `ℓ^∞` attraction ball of radius `‖ε‖ > 0`, geometric rate `K ∈ [0, 9/10)`, and
uniform perturbation bound `K^t * ‖ε‖ + 20/m` under any additive perturbation `‖h(x)‖ ≤ 1/m`. -/
theorem exp_loopedNN_exp_many_robust_fixedPoints {d : ℕ} (hd : 1 ≤ d) :
    ∃ M₀ : ℝ, (d : ℝ) < M₀ ∧ ∀ m : ℝ, M₀ ≤ m →
      let W : Matrix (Fin d) (Fin d) ℝ :=
        Matrix.of fun j k : Fin d ↦ if j = k then (1 : ℝ) else 1 / m ^ 2
      let b : Fin d → ℝ := fun _ : Fin d ↦ expApproxC
      ∃ p : (Fin d → Bool) → (Fin d → ℝ),
        (∀ σ : Fin d → Bool, IsFixedPt (loopLayer W b expAct) (p σ)) ∧
        Pairwise (fun σ₁ σ₂ : Fin d → Bool ↦ p σ₁ ≠ p σ₂) ∧
        ∀ σ : Fin d → Bool, ∃ ε : Fin d → ℝ, 0 < ‖ε‖ ∧ ∃ c > (0 : ℝ),
          ∃ K ∈ Ico (0 : ℝ) (9 / 10), ∀ x₀ : Fin d → ℝ, ‖x₀ - p σ‖ ≤ ‖ε‖ →
            Tendsto (fun L ↦ loopedNN W b expAct L x₀) atTop (𝓝 (p σ)) ∧
            (∀ L : ℕ, 2 ≤ L →
              ‖loopedNN W b expAct L x₀ - p σ‖ ≤ K ^ L * ‖ε‖ + 20 / m ∧
              ‖loopedNN W b expAct L x₀ - p σ‖ ≤ K ^ L * (c * ‖ε‖)) ∧
            ∀ (h : (Fin d → ℝ) → (Fin d → ℝ)), (∀ x : Fin d → ℝ, ‖h x‖ ≤ 1 / m) →
              ∀ seq : ℕ → Fin d → ℝ, seq 0 = x₀ →
                (∀ t : ℕ, seq (t + 1) = loopLayer W b expAct (seq t) + h (seq t)) →
                ∀ t : ℕ, ‖seq t - p σ‖ ≤ K ^ t * ‖ε‖ + 20 / m := by
  refine ⟨1000 * ((d : ℝ) + 1), by linarith, fun m hm ↦ ?_⟩
  dsimp only
  set W : Matrix (Fin d) (Fin d) ℝ :=
    Matrix.of fun j k : Fin d ↦ if j = k then (1 : ℝ) else 1 / m ^ 2
  set b : Fin d → ℝ := fun _ : Fin d ↦ expApproxC
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hm_ge : 1000 ≤ m := by linarith
  have hm_pos : 0 < m := by linarith
  have hm_inv : 1 / m ≤ 1 / 1000 := one_div_le_one_div_of_le (by norm_num) hm_ge
  have hm_sq_pos : 0 < m ^ 2 := sq_pos_of_pos hm_pos
  have hdm_sq : 1000000 * (d : ℝ) ≤ m ^ 2 := by nlinarith
  have hd_div_m2 : (d : ℝ) / m ^ 2 ≤ 1 / 1000000 := by
    rw [div_le_div_iff₀ hm_sq_pos (by norm_num)]
    linarith
  let η : (Fin d → ℝ) → Fin d → ℝ :=
    fun x j ↦ ∑ k : Fin d, if j = k then (0 : ℝ) else (1 / m ^ 2) * x k
  have hMulVec : ∀ (x : Fin d → ℝ) (j : Fin d), (W.mulVec x) j = x j + η x j := by
    intro x j
    rw [Matrix.mulVec, dotProduct]
    have hterm : ∀ k : Fin d, W j k * x k =
        (if j = k then x j else 0) + (if j = k then 0 else (1 / m ^ 2) * x k) := by
      intro k
      by_cases hjk : j = k
      · subst hjk
        simp [W]
      · simp [W, hjk]
    simp_rw [hterm, Finset.sum_add_distrib]
    have hdiag : (∑ k : Fin d, if j = k then x j else 0) = x j := by
      simp
    rw [hdiag]
  have hRowSumW : ∀ j : Fin d, ∑ k : Fin d, |W j k| ≤ 1 + 1 / 1000000 := by
    intro j
    have hterm : ∀ k : Fin d, |W j k| ≤ (if j = k then (1 : ℝ) else 0) + 1 / m ^ 2 := by
      intro k
      by_cases hjk : j = k
      · simp [W, hjk, hm_sq_pos.le]
      · simp [W, hjk, abs_of_pos hm_sq_pos]
    calc ∑ k : Fin d, |W j k|
        ≤ ∑ k : Fin d, ((if j = k then (1 : ℝ) else 0) + 1 / m ^ 2) :=
          Finset.sum_le_sum fun k _ ↦ hterm k
      _ = (∑ k : Fin d, if j = k then (1 : ℝ) else 0) + ∑ _k : Fin d, (1 / m ^ 2 : ℝ) :=
          Finset.sum_add_distrib
      _ = 1 + (d : ℝ) / m ^ 2 := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, div_eq_mul_inv]
      _ ≤ 1 + 1 / 1000000 := by linarith
  let B : (Fin d → Bool) → Set (Fin d → ℝ) :=
    fun σ ↦ Set.pi univ fun j ↦ Icc (expSignLo (σ j)) (expSignHi (σ j))
  have hη_bound : ∀ (σ : Fin d → Bool), ∀ x ∈ B σ, ∀ j : Fin d, |η x j| ≤ 1 / 500000 := by
    intro σ x hx j
    have hx_le2 : ∀ k : Fin d, |x k| ≤ 2 := by
      intro k
      have hk := hx k (mem_univ k)
      dsimp only [expSignLo, expSignHi] at hk
      cases hσ : σ k <;> rw [hσ] at hk <;> norm_num at hk <;>
        exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hm_inv_sq : 0 ≤ 1 / m ^ 2 := one_div_nonneg.mpr hm_sq_pos.le
    have hterm : ∀ k : Fin d, |if j = k then (0 : ℝ) else (1 / m ^ 2) * x k| ≤
        (1 / m ^ 2) * 2 := by
      intro k
      by_cases hjk : j = k
      · simp only [hjk, ↓reduceIte, abs_zero]
        positivity
      · simp only [hjk, ↓reduceIte, abs_mul]
        rw [abs_of_nonneg hm_inv_sq]
        exact mul_le_mul_of_nonneg_left (hx_le2 k) hm_inv_sq
    calc |η x j|
        ≤ ∑ k : Fin d, |if j = k then (0 : ℝ) else (1 / m ^ 2) * x k| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin d, (1 / m ^ 2) * (2 : ℝ) := Finset.sum_le_sum fun k _ ↦ hterm k
      _ = 2 * ((d : ℝ) / m ^ 2) := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
      _ ≤ 2 * (1 / 1000000) := by linarith
      _ = 1 / 500000 := by norm_num
  have hLayer_in : ∀ (σ : Fin d → Bool), ∀ x ∈ B σ, ∀ j : Fin d,
      (σ j = false → loopLayer W b expAct x j ∈ Icc (-(3 / 100 : ℝ)) (3 / 100)) ∧
      (σ j = true → loopLayer W b expAct x j ∈ Icc (-1 : ℝ) (-(839 / 1000 : ℝ))) := by
    intro σ x hx j
    have hη := abs_le.mp (hη_bound σ x hx j)
    have hxj := hx j (mem_univ j)
    dsimp only at hxj
    have hxj_abs : |x j| ≤ 2 := by
      have hxj' := hxj
      dsimp only [expSignLo, expSignHi] at hxj'
      cases hσ : σ j <;> rw [hσ] at hxj' <;> norm_num at hxj' <;>
        exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hxj_b := abs_le.mp hxj_abs
    let δ₀ : ℝ := expApproxC ^ 3 + 2 * expApproxC ^ 2 + Real.log 2
    let Δ : ℝ :=
      δ₀ + η x j * (3 * x j ^ 2 + 3 * x j * η x j + η x j ^ 2 - 4 * x j - 2 * η x j)
    have hrem : |η x j * (3 * x j ^ 2 + 3 * x j * η x j + η x j ^ 2 - 4 * x j - 2 * η x j)| ≤
        1 / 10000 := by
      have hpoly : |3 * x j ^ 2 + 3 * x j * η x j + η x j ^ 2 - 4 * x j - 2 * η x j| ≤ 30 := by
        have h1 : x j ^ 2 ≤ 4 := by nlinarith [hxj_b.1, hxj_b.2]
        have h2 : |x j * η x j| ≤ 2 := by
          rw [abs_mul]
          simpa only [mul_one] using mul_le_mul hxj_abs
            (le_trans (hη_bound σ x hx j) (by norm_num : (1 / 500000 : ℝ) ≤ 1))
            (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
        have h3 : η x j ^ 2 ≤ 1 := by nlinarith [hη.1, hη.2]
        have hA : |3 * x j ^ 2 + 3 * x j * η x j| ≤ 3 * x j ^ 2 + 3 * |x j * η x j| := by
          calc |3 * x j ^ 2 + 3 * x j * η x j|
              ≤ |3 * x j ^ 2| + |3 * x j * η x j| := abs_add_le _ _
            _ = 3 * x j ^ 2 + 3 * |x j * η x j| := by
                rw [abs_mul, abs_of_pos (by norm_num), abs_sq, mul_assoc, abs_mul,
                  abs_of_pos (by norm_num)]
        have hB : |3 * x j ^ 2 + 3 * x j * η x j + η x j ^ 2| ≤
            |3 * x j ^ 2 + 3 * x j * η x j| + η x j ^ 2 := by
          calc |3 * x j ^ 2 + 3 * x j * η x j + η x j ^ 2|
              ≤ |3 * x j ^ 2 + 3 * x j * η x j| + |η x j ^ 2| := abs_add_le _ _
            _ = |3 * x j ^ 2 + 3 * x j * η x j| + η x j ^ 2 := by rw [abs_sq]
        have hC : |3 * x j ^ 2 + 3 * x j * η x j + η x j ^ 2 - 4 * x j| ≤
            |3 * x j ^ 2 + 3 * x j * η x j + η x j ^ 2| + 4 * |x j| := by
          calc |3 * x j ^ 2 + 3 * x j * η x j + η x j ^ 2 - 4 * x j|
              ≤ |3 * x j ^ 2 + 3 * x j * η x j + η x j ^ 2| + |4 * x j| := abs_sub _ _
            _ = |3 * x j ^ 2 + 3 * x j * η x j + η x j ^ 2| + 4 * |x j| := by
                rw [abs_mul 4 (x j), abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        have hD : |3 * x j ^ 2 + 3 * x j * η x j + η x j ^ 2 - 4 * x j - 2 * η x j| ≤
            |3 * x j ^ 2 + 3 * x j * η x j + η x j ^ 2 - 4 * x j| + 2 * |η x j| := by
          calc |3 * x j ^ 2 + 3 * x j * η x j + η x j ^ 2 - 4 * x j - 2 * η x j|
              ≤ |3 * x j ^ 2 + 3 * x j * η x j + η x j ^ 2 - 4 * x j| + |2 * η x j| :=
                abs_sub _ _
            _ = |3 * x j ^ 2 + 3 * x j * η x j + η x j ^ 2 - 4 * x j| + 2 * |η x j| := by
                rw [abs_mul 2 (η x j), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith [hη_bound σ x hx j]
      rw [abs_mul]
      calc |η x j| * |3 * x j ^ 2 + 3 * x j * η x j + η x j ^ 2 - 4 * x j - 2 * η x j|
          ≤ (1 / 500000 : ℝ) * 30 :=
            mul_le_mul (hη_bound σ x hx j) hpoly (abs_nonneg _) (by norm_num)
        _ ≤ 1 / 10000 := by norm_num
    have hΔ : Δ ∈ Icc (-(1 / 1000 : ℝ)) (1 / 1000) := by
      obtain ⟨hδ_lo, hδ_hi⟩ := expApproxC_residual_bounds
      have hrem_b := abs_le.mp hrem
      exact ⟨by linarith, by linarith⟩
    have hVal : loopLayer W b expAct x j = Real.exp (x j ^ 3 - 2 * x j ^ 2 + Δ) - 1 := by
      rw [loopLayer_apply, hMulVec x j, expAct_def]
      have harg : x j + η x j + b j = (x j + η x j) + expApproxC := rfl
      rw [harg, expActWith_shift_eq]
      congr 1
      congr 1
      dsimp [Δ, δ₀]
      ring
    rw [hVal]
    refine ⟨fun hfalse ↦ ?_, fun htrue ↦ ?_⟩
    · rw [hfalse] at hxj
      exact (perturbed_exp_basin0_bounds hΔ).1 (x j) hxj
    · rw [htrue] at hxj
      exact (perturbed_exp_basin1_bounds hΔ).1 (x j) hxj
  have hMap : ∀ σ, MapsTo (loopLayer W b expAct) (B σ) (B σ) := by
    intro σ x hx j _
    dsimp [expSignLo, expSignHi]
    cases hσ : σ j
    · obtain ⟨hlo, hhi⟩ := (hLayer_in σ x hx j).1 hσ
      rw [loopLayer_apply] at hlo hhi
      exact ⟨by norm_num; linarith, by norm_num; linarith⟩
    · obtain ⟨hlo, hhi⟩ := (hLayer_in σ x hx j).2 hσ
      rw [loopLayer_apply] at hlo hhi
      exact ⟨by norm_num; linarith, by norm_num; linarith⟩
  let K : ℝ := 89 / 100
  have hK₀ : 0 ≤ K := by norm_num [K]
  have hK90 : K < 9 / 10 := by norm_num [K]
  have hK95 : K ≤ 19 / 20 := by norm_num [K]
  have hBound : ∀ (σ : Fin d → Bool), ∀ x ∈ B σ, ∀ j : Fin d,
      |expActWithDeriv expApproxC ((W.mulVec x) j + b j)| * (∑ k : Fin d, |W j k|) ≤ K := by
    intro σ x hx j
    have hη := abs_le.mp (hη_bound σ x hx j)
    have hxj := hx j (mem_univ j)
    have harg : (W.mulVec x) j + b j = (x j + η x j) + expApproxC :=
      congrArg (· + expApproxC) (hMulVec x j)
    rw [harg, expActWithDeriv_shift_eq]
    have hδ_res : expApproxC ^ 3 + 2 * expApproxC ^ 2 + Real.log 2 ∈
        Icc (-(1 / 1000 : ℝ)) (1 / 1000) := by
      obtain ⟨h1, h2⟩ := expApproxC_residual_bounds
      exact ⟨by linarith, by linarith⟩
    have hder : |(3 * (x j + η x j) ^ 2 - 4 * (x j + η x j)) *
        Real.exp ((x j + η x j) ^ 3 - 2 * (x j + η x j) ^ 2 +
          (expApproxC ^ 3 + 2 * expApproxC ^ 2 + Real.log 2))| ≤ 85 / 100 := by
      dsimp only [expSignLo, expSignHi] at hxj
      cases hσ : σ j <;> rw [hσ] at hxj
      · have hy : x j + η x j ∈ Icc (-(101 / 1000 : ℝ)) (101 / 1000) := by
          norm_num at hxj
          exact ⟨by linarith, by linarith⟩
        exact le_trans ((perturbed_exp_basin0_bounds hδ_res).2 (x j + η x j) hy) (by norm_num)
      · have hy : x j + η x j ∈ Icc (-(1013 / 1000 : ℝ)) (-(809 / 1000 : ℝ)) := by
          norm_num at hxj
          exact ⟨by linarith, by linarith⟩
        exact (perturbed_exp_basin1_bounds hδ_res).2.2 (x j + η x j) hy
    calc |(3 * (x j + η x j) ^ 2 - 4 * (x j + η x j)) *
          Real.exp ((x j + η x j) ^ 3 - 2 * (x j + η x j) ^ 2 +
            (expApproxC ^ 3 + 2 * expApproxC ^ 2 + Real.log 2))| * (∑ k : Fin d, |W j k|)
        ≤ (85 / 100 : ℝ) * (1 + 1 / 1000000) :=
          mul_le_mul hder (hRowSumW j) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by norm_num)
      _ ≤ K := by norm_num [K]
  have hhMap_of : ∀ (σ : Fin d → Bool) (h : (Fin d → ℝ) → (Fin d → ℝ)),
      (∀ x : Fin d → ℝ, ‖h x‖ ≤ 1 / m) →
      ∀ x ∈ B σ, loopLayer W b expAct x + h x ∈ B σ := by
    intro σ h hh x hx j _
    have hxj_norm : |h x j| ≤ 1 / m := by
      simpa [Real.norm_eq_abs] using le_trans (norm_le_pi_norm (h x) j) (hh x)
    have hxj_bound := abs_le.mp (le_trans hxj_norm hm_inv)
    rw [Pi.add_apply]
    dsimp [expSignLo, expSignHi]
    cases hσ : σ j
    · obtain ⟨hlo, hhi⟩ := (hLayer_in σ x hx j).1 hσ
      rw [loopLayer_apply] at hlo hhi
      exact ⟨by norm_num; linarith, by norm_num; linarith⟩
    · obtain ⟨hlo, hhi⟩ := (hLayer_in σ x hx j).2 hσ
      rw [loopLayer_apply] at hlo hhi
      exact ⟨by norm_num; linarith, by norm_num; linarith⟩
  have hBox0 : ∀ σ : Fin d → Bool,
      ∃! p, IsFixedPtOn (B σ) (loopLayer W b expAct) p := by
    intro σ
    exact (loopedNN_box_contraction_and_perturbation W b (hasDerivAt_expActWith expApproxC)
      (fun j ↦ expSignLo (σ j)) (fun j ↦ expSignHi (σ j)) (fun j ↦ expSignLo_le_hi (σ j))
      (hMap σ) hK₀ hK95 (hBound σ) (h := (0 : (Fin d → ℝ) → (Fin d → ℝ))) (m := m) hm_pos
      (fun _ _ ↦ by simpa using div_nonneg zero_le_one hm_pos.le)
      (hhMap_of σ 0 (fun _ ↦ by simpa using div_nonneg zero_le_one hm_pos.le))).1
  let p : (Fin d → Bool) → (Fin d → ℝ) := fun σ ↦ (hBox0 σ).exists.choose
  have hpFix : ∀ σ, IsFixedPtOn (B σ) (loopLayer W b expAct) (p σ) :=
    fun σ ↦ (hBox0 σ).exists.choose_spec
  have hPairwise : Pairwise (fun σ₁ σ₂ : Fin d → Bool ↦ p σ₁ ≠ p σ₂) := by
    intro σ₁ σ₂ hne heq
    have hne_coord : ∃ j : Fin d, σ₁ j ≠ σ₂ j := by
      by_contra h
      push Not at h
      exact hne (funext h)
    obtain ⟨j, hj⟩ := hne_coord
    have h1 := (hpFix σ₁).mem j (mem_univ j)
    have h2 := heq ▸ (hpFix σ₂).mem j (mem_univ j)
    exact Set.disjoint_left.mp (expSign_disjoint hj) h1 h2
  refine ⟨p, fun σ ↦ (hpFix σ).eq, hPairwise, fun σ ↦ ?_⟩
  let ε : Fin d → ℝ := fun _ ↦ 1 / 100
  have hε_norm : ‖ε‖ = 1 / 100 := by
    have j₀ : Fin d := ⟨0, hd⟩
    refine le_antisymm ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg (by norm_num)]
      intro j
      norm_num [ε]
    · simpa [ε] using norm_le_pi_norm ε j₀
  have hε_pos : 0 < ‖ε‖ := by linarith
  have h1K : 0 < 1 - K := sub_pos.mpr (lt_trans hK90 (by norm_num))
  let c : ℝ := 2 / (1 - K)
  refine ⟨ε, hε_pos, c, div_pos two_pos h1K, K, ⟨hK₀, hK90⟩, fun x₀ hx₀ ↦ ?_⟩
  have hx₀_mem : x₀ ∈ B σ := by
    intro j _
    have hxj_diff : |x₀ j - p σ j| ≤ 1 / 100 := by
      have h1 := norm_le_pi_norm (x₀ - p σ) j
      rw [Pi.sub_apply, Real.norm_eq_abs] at h1
      linarith
    have hdiff_b := abs_le.mp hxj_diff
    have hp_eq : p σ j = loopLayer W b expAct (p σ) j := congrFun (hpFix σ).eq.symm j
    dsimp [expSignLo, expSignHi]
    cases hσ : σ j
    · obtain ⟨hlo, hhi⟩ := (hLayer_in σ (p σ) (hpFix σ).mem j).1 hσ
      rw [← hp_eq] at hlo hhi
      exact ⟨by norm_num; linarith, by norm_num; linarith⟩
    · obtain ⟨hlo, hhi⟩ := (hLayer_in σ (p σ) (hpFix σ).mem j).2 hσ
      rw [← hp_eq] at hlo hhi
      exact ⟨by norm_num; linarith, by norm_num; linarith⟩
  have hBox : ∀ (h : (Fin d → ℝ) → (Fin d → ℝ)), (∀ x : Fin d → ℝ, ‖h x‖ ≤ 1 / m) →
      Tendsto (fun L ↦ loopedNN W b expAct L x₀) atTop (𝓝 (p σ)) ∧
      (∀ L : ℕ, ‖loopedNN W b expAct L x₀ - p σ‖ ≤
        K ^ L / (1 - K) * ‖loopLayer W b expAct x₀ - x₀‖) ∧
      (∀ L : ℕ, 1 ≤ L → ‖loopedNN W b expAct L x₀ - p σ‖ ≤
        K * ‖loopedNN W b expAct (L - 1) x₀ - p σ‖) ∧
      ∀ seq : ℕ → Fin d → ℝ, seq 0 = x₀ →
        (∀ t : ℕ, seq (t + 1) = loopLayer W b expAct (seq t) + h (seq t)) →
        ∀ t : ℕ, ‖seq t - p σ‖ ≤ K ^ t * ‖x₀ - p σ‖ + 20 / m := by
    intro h hh
    obtain ⟨_, hTendsto, hApriori, _, hStep, hPert⟩ :=
      (loopedNN_box_contraction_and_perturbation W b (hasDerivAt_expActWith expApproxC)
        (fun j ↦ expSignLo (σ j)) (fun j ↦ expSignHi (σ j)) (fun j ↦ expSignLo_le_hi (σ j))
        (hMap σ) hK₀ hK95 (hBound σ) (h := h) (m := m) hm_pos (fun x _ ↦ hh x)
        (hhMap_of σ h hh)).2 (p σ) (hpFix σ) x₀ hx₀_mem
    exact ⟨hTendsto, hApriori, hStep, fun seq hseq₀ hseqSucc ↦
      (hPert seq hseq₀ hseqSucc).2.2⟩
  obtain ⟨hTendsto, hApriori, hStep, _⟩ :=
    hBox 0 (fun _ ↦ by simpa using div_nonneg zero_le_one hm_pos.le)
  refine ⟨hTendsto, fun L _ ↦ ?_, fun h hh seq hseq₀ hseqSucc t ↦ ?_⟩
  · have h1 : ‖loopLayer W b expAct x₀ - p σ‖ ≤ K * ‖x₀ - p σ‖ := by
      simpa using hStep 1 le_rfl
    have hKmul : K * ‖x₀ - p σ‖ ≤ 1 * ‖ε‖ :=
      mul_le_mul (lt_trans hK90 (by norm_num)).le hx₀ (norm_nonneg _) zero_le_one
    have hdiff : ‖loopLayer W b expAct x₀ - x₀‖ ≤ 2 * ‖ε‖ := by
      calc ‖loopLayer W b expAct x₀ - x₀‖
          = ‖(loopLayer W b expAct x₀ - p σ) + (p σ - x₀)‖ := by abel_nf
        _ ≤ ‖loopLayer W b expAct x₀ - p σ‖ + ‖p σ - x₀‖ := norm_add_le _ _
        _ = ‖loopLayer W b expAct x₀ - p σ‖ + ‖x₀ - p σ‖ := by rw [norm_sub_rev (p σ) x₀]
        _ ≤ K * ‖x₀ - p σ‖ + ‖x₀ - p σ‖ := add_le_add_left h1 _
        _ ≤ 2 * ‖ε‖ := by linarith
    have hrate1 : ‖loopedNN W b expAct L x₀ - p σ‖ ≤ K ^ L * (c * ‖ε‖) := by
      calc ‖loopedNN W b expAct L x₀ - p σ‖
          ≤ K ^ L / (1 - K) * ‖loopLayer W b expAct x₀ - x₀‖ := hApriori L
        _ ≤ K ^ L / (1 - K) * (2 * ‖ε‖) :=
            mul_le_mul_of_nonneg_left hdiff (div_nonneg (pow_nonneg hK₀ L) h1K.le)
        _ = K ^ L * (c * ‖ε‖) := by
            dsimp [c]
            ring
    have hrate2 : ‖loopedNN W b expAct L x₀ - p σ‖ ≤ K ^ L * ‖ε‖ + 20 / m := by
      have hseq := (hBox 0 (fun _ ↦ by simpa using div_nonneg zero_le_one hm_pos.le)).2.2.2
        (fun t ↦ loopedNN W b expAct t x₀) rfl
        (fun t ↦ by rw [loopedNN_succ, Pi.zero_apply, add_zero]) L
      have hKpow : K ^ L * ‖x₀ - p σ‖ ≤ K ^ L * ‖ε‖ :=
        mul_le_mul_of_nonneg_left hx₀ (pow_nonneg hK₀ L)
      linarith
    exact ⟨hrate2, hrate1⟩
  · have hseq := (hBox h hh).2.2.2 seq hseq₀ hseqSucc t
    have hKpow : K ^ t * ‖x₀ - p σ‖ ≤ K ^ t * ‖ε‖ :=
      mul_le_mul_of_nonneg_left hx₀ (pow_nonneg hK₀ t)
    linarith

end ExponentiallyManyFixedPoints

end Papers.arxiv_2410_11279
