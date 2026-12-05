module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yewei Xu, Qin Li, "Forward-Euler
   time-discretization for Wasserstein gradient flows can be wrong", arXiv:2406.08209 (v1),
   https://arxiv.org/abs/2406.08209v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_08209.ForwardEuler
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Order.IntermediateValue

/-!
# Example 1: Non-Injective Cubic Forward-Euler Step and Loss of Regularity

This module formalizes Section 3.1 (Proposition 1, Table 1) of Xu and Li (`arXiv:2406.08209v1`):

1. **Potentials and cubic Forward-Euler map**: for the quartic target potential
   `U(x) = x^2 / 2 + x^4 / 4 + C_0` and standard Gaussian initial potential
   `V(x) = x^2 / 2 + log √(2π)` (`p_0 = gaussianPDFReal 0 1`), the Forward-Euler transport map
   with step size `h > 0` simplifies to `T(x) = x - h x^3`.
2. **Three monotone branches (`Table 1`)**: splitting `ℝ` at `±c` where `c = √(1 / (3h))` and
   `v = (2 / 3) c`, `T` restricts to three strictly monotone/antitone open branches
   `(-∞, -c) → (-v, +∞)`, `(-c, c) → (-v, v)`, and `(c, +∞) → (-∞, v)` with measurable
   branch inverses `T_1⁻¹, T_2⁻¹, T_3⁻¹` satisfying `T_2⁻¹(y) → c` and `T_3⁻¹(y) → c` as
   `y → v⁻`.
3. **Pushforward density blow-up and Proposition 1**: the pushforward measure
   `ρ_1 = T_♯ ρ_0` has Lebesgue density
   `p_1(y) = ∑_{i=1}^3 1_{I_i}(y) p_0(T_i⁻¹(y)) / |1 - 3h (T_i⁻¹(y))^2|`, which blows up as
   `y → v⁻`. Consequently `p_1` is discontinuous at `v`, fails to admit a locally integrable
   weak derivative (`p_1 ∉ W^{1,1}_{loc}(ℝ)`), has infinite Wasserstein descending slope
   `|\partial F|(ρ_1) = ⊤`, and has empty Wasserstein subdifferential `\partial F(ρ_1) = ∅`.

## Main declarations

* `Papers.arxiv_2406_08209.example1NormalizingConst`,
  `Papers.arxiv_2406_08209.example1TargetPotential`,
  `Papers.arxiv_2406_08209.example1InitPotential`,
  `Papers.arxiv_2406_08209.example1InitDensity`,
  `Papers.arxiv_2406_08209.example1CritPoint`,
  `Papers.arxiv_2406_08209.example1CritVal`: Example 1 potentials, initial density, and
  critical thresholds.
* `Papers.arxiv_2406_08209.forwardEulerStepMap_example1`: closed-form cubic transport map
  `T(x) = x - h x^3`.
* `Papers.arxiv_2406_08209.example1Inv₁`,
  `Papers.arxiv_2406_08209.example1Inv₂`,
  `Papers.arxiv_2406_08209.example1Inv₃`: measurable branch inverses and left-limit
  convergence at `v = (2 / 3) √(1 / (3h))`.
* `Papers.arxiv_2406_08209.example1StepDensity`,
  `Papers.arxiv_2406_08209.example1Step_measure_eq_withDensity`,
  `Papers.arxiv_2406_08209.example1StepDensity_tendsto_atTop_nhdsLT`: explicit three-branch
  pushforward density and blow-up as `y → v⁻`.
* `Papers.arxiv_2406_08209.example1_proposition1`: Proposition 1 of `arXiv:2406.08209v1`.

## Source correspondence

* `main.tex` (`arXiv:2406.08209v1`):
  * Section 3.1, Proposition 1, Table 1, and `\label{eqn:T_ex1}`–`\label{eqn:limit_J_singular}`
    (`lines 144–235`).

## Formalization Notes

* In `main.tex` line 169, `V(x)` is written `\frac{x^2}{2} + \ln(2\sqrt{\pi})` instead of
  `\frac{x^2}{2} + \ln\sqrt{2\pi}` corresponding to `p_0(x) = \frac{1}{\sqrt{2\pi}} e^{-x^2/2}`;
  both differ by a constant and yield the same derivative `\nabla V(x) = x`.
-/

public section

noncomputable section

open MeasureTheory Filter Set Topology Function
open scoped ENNReal NNReal ContDiff

namespace Papers.arxiv_2406_08209

/-! ### Potentials, Initial Density, and Cubic Transport Map -/

section PotentialsAndMap

/-- Normalizing constant `C_0 = log ∫ ℝ exp(-(x^2 / 2 + x^4 / 4)) dx` for the quartic target
potential in Example 1. -/
@[expose] def example1NormalizingConst : ℝ :=
  Real.log (∫ x : ℝ, Real.exp (-(x ^ 2 / 2 + x ^ 4 / 4)))

/-- Definitional unfolding of `example1NormalizingConst`. -/
theorem example1NormalizingConst_def :
    example1NormalizingConst = Real.log (∫ x : ℝ, Real.exp (-(x ^ 2 / 2 + x ^ 4 / 4))) := rfl

/-- Quartic target potential `U(x) = x^2 / 2 + x^4 / 4 + C_0` in Example 1. -/
@[expose] def example1TargetPotential (x : ℝ) : ℝ :=
  x ^ 2 / 2 + x ^ 4 / 4 + example1NormalizingConst

/-- Definitional unfolding of `example1TargetPotential`. -/
theorem example1TargetPotential_def :
    example1TargetPotential = fun x ↦ x ^ 2 / 2 + x ^ 4 / 4 + example1NormalizingConst := rfl

/-- Pointwise evaluation of `example1TargetPotential`. -/
@[simp] theorem example1TargetPotential_apply (x : ℝ) :
    example1TargetPotential x = x ^ 2 / 2 + x ^ 4 / 4 + example1NormalizingConst := rfl

/-- Quadratic initial potential `V(x) = x^2 / 2 + log √(2π)` for the standard Gaussian
`p_0(x) = (2π)^{-1/2} exp(-x^2 / 2)`. -/
@[expose] def example1InitPotential (x : ℝ) : ℝ :=
  x ^ 2 / 2 + Real.log (Real.sqrt (2 * Real.pi))

/-- Definitional unfolding of `example1InitPotential`. -/
theorem example1InitPotential_def :
    example1InitPotential = fun x ↦ x ^ 2 / 2 + Real.log (Real.sqrt (2 * Real.pi)) := rfl

/-- Pointwise evaluation of `example1InitPotential`. -/
@[simp] theorem example1InitPotential_apply (x : ℝ) :
    example1InitPotential x = x ^ 2 / 2 + Real.log (Real.sqrt (2 * Real.pi)) := rfl

/-- Standard normal initial density `p_0(x) = (2π)^{-1/2} exp(-x^2 / 2)` in Example 1. -/
@[expose] def example1InitDensity (x : ℝ) : ℝ :=
  ProbabilityTheory.gaussianPDFReal 0 1 x

/-- Definitional unfolding of `example1InitDensity`. -/
theorem example1InitDensity_def :
    example1InitDensity = ProbabilityTheory.gaussianPDFReal 0 1 := rfl

/-- Pointwise evaluation of `example1InitDensity`. -/
@[simp] theorem example1InitDensity_apply (x : ℝ) :
    example1InitDensity x = ProbabilityTheory.gaussianPDFReal 0 1 x := rfl

/-- Positive critical point `c = √(1 / (3h))` of the cubic transport map `T(x) = x - h x^3`. -/
@[expose] def example1CritPoint (h : ℝ) : ℝ :=
  Real.sqrt ((3 * h)⁻¹)

/-- Definitional unfolding of `example1CritPoint`. -/
theorem example1CritPoint_def :
    example1CritPoint = fun h ↦ Real.sqrt ((3 * h)⁻¹) := rfl

/-- Pointwise evaluation of `example1CritPoint`. -/
@[simp] theorem example1CritPoint_apply (h : ℝ) :
    example1CritPoint h = Real.sqrt ((3 * h)⁻¹) := rfl

/-- Critical value `v = (2 / 3) √(1 / (3h)) = T(√(1 / (3h)))` where the pushforward density
blows up. -/
@[expose] def example1CritVal (h : ℝ) : ℝ :=
  (2 / 3) * example1CritPoint h

/-- Definitional unfolding of `example1CritVal`. -/
theorem example1CritVal_def :
    example1CritVal = fun h ↦ (2 / 3) * example1CritPoint h := rfl

/-- Pointwise evaluation of `example1CritVal`. -/
@[simp] theorem example1CritVal_apply (h : ℝ) :
    example1CritVal h = (2 / 3) * example1CritPoint h := rfl

/-- The quartic target potential `example1TargetPotential` is `C^2` on `ℝ`. -/
theorem example1TargetPotential_contDiff : ContDiff ℝ 2 example1TargetPotential := by
  unfold example1TargetPotential
  fun_prop

/-- The unnormalized Gibbs weight `exp(-U(x))` of Example 1 is Lebesgue integrable on `ℝ`. -/
theorem integrable_exp_neg_example1TargetPotential :
    Integrable (fun x : ℝ ↦ Real.exp (-example1TargetPotential x)) volume := by
  have hdom : Integrable (fun x : ℝ ↦ Real.exp (-example1NormalizingConst) *
      Real.exp (-(1 / 2 : ℝ) * x ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _
  refine hdom.mono' (by unfold example1TargetPotential; fun_prop) (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have hx4 : 0 ≤ x ^ 4 / 4 := by positivity
  simp only [example1TargetPotential_apply]
  linarith

/-- Closed-form Forward-Euler transport map `T(x) = x - h x^3` for Example 1. -/
theorem forwardEulerStepMap_example1 (h x : ℝ) :
    forwardEulerStepMap h example1TargetPotential example1InitPotential x = x - h * x ^ 3 := by
  rw [forwardEulerStepMap_real]
  have hdU : HasDerivAt example1TargetPotential (x + x ^ 3) x := by
    have h1 := (((hasDerivAt_pow 2 x).div_const 2).add
      ((hasDerivAt_pow 4 x).div_const 4)).add_const example1NormalizingConst
    exact (h1.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by simp)).congr_deriv
      (by norm_num)
  have hdV : HasDerivAt example1InitPotential x x := by
    have h1 := ((hasDerivAt_pow 2 x).div_const 2).add_const (Real.log (Real.sqrt (2 * Real.pi)))
    exact (h1.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by simp)).congr_deriv
      (by norm_num)
  rw [hdU.deriv, hdV.deriv]
  ring

end PotentialsAndMap

/-! ### Three Monotone Branches and Measurable Branch Inverses -/

section CubicBranches

private lemma example1CritPoint_pos {h : ℝ} (hh : 0 < h) : 0 < example1CritPoint h :=
  Real.sqrt_pos.2 (inv_pos.2 (by positivity))

private lemma example1CritVal_pos {h : ℝ} (hh : 0 < h) : 0 < example1CritVal h :=
  mul_pos (by norm_num) (example1CritPoint_pos hh)

private lemma three_mul_h_mul_critPoint_sq {h : ℝ} (hh : 0 < h) :
    3 * h * (example1CritPoint h) ^ 2 = 1 := by
  have hnn : 0 ≤ (3 * h)⁻¹ := inv_nonneg.2 (by positivity)
  rw [example1CritPoint_apply, Real.sq_sqrt hnn, mul_inv_cancel₀ (by positivity)]

private lemma cubic_apply_critPoint {h : ℝ} (hh : 0 < h) :
    example1CritPoint h - h * (example1CritPoint h) ^ 3 = example1CritVal h := by
  set c := example1CritPoint h
  have hc2 : 3 * h * c ^ 2 = 1 := three_mul_h_mul_critPoint_sq hh
  have h1 : 3 * (c - h * c ^ 3) = 2 * c := by
    calc 3 * (c - h * c ^ 3) = 3 * c - c * (3 * h * c ^ 2) := by ring
      _ = 3 * c - c * 1 := by rw [hc2]
      _ = 2 * c := by ring
  rw [example1CritVal_apply]
  linarith

private lemma cubic_apply_neg_critPoint {h : ℝ} (hh : 0 < h) :
    (-example1CritPoint h) - h * (-example1CritPoint h) ^ 3 = -example1CritVal h := by
  have h1 := cubic_apply_critPoint hh
  linarith [show (-example1CritPoint h) - h * (-example1CritPoint h) ^ 3 =
    -(example1CritPoint h - h * (example1CritPoint h) ^ 3) by ring]

private lemma cubic_hasDerivAt (h x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t - h * t ^ 3) (1 - 3 * h * x ^ 2) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t - h * t ^ 3) (1 - h * (3 * x ^ 2)) x :=
    (hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).const_mul h)
  convert h1 using 1
  ring

private lemma cubic_deriv_factor {h : ℝ} (hh : 0 < h) (x : ℝ) :
    1 - 3 * h * x ^ 2 = 3 * h * (example1CritPoint h - x) * (example1CritPoint h + x) := by
  have hc2 := three_mul_h_mul_critPoint_sq hh
  calc 1 - 3 * h * x ^ 2 = 3 * h * (example1CritPoint h) ^ 2 - 3 * h * x ^ 2 := by rw [hc2]
    _ = 3 * h * (example1CritPoint h - x) * (example1CritPoint h + x) := by ring

private lemma cubic_strictAntiOn_Iic {h : ℝ} (hh : 0 < h) :
    StrictAntiOn (fun x : ℝ ↦ x - h * x ^ 3) (Iic (-example1CritPoint h)) := by
  refine strictAntiOn_of_deriv_neg (convex_Iic _) (by fun_prop) fun x hx ↦ ?_
  rw [interior_Iic, mem_Iio] at hx
  rw [(cubic_hasDerivAt h x).deriv, cubic_deriv_factor hh x]
  have hc : 0 < example1CritPoint h := example1CritPoint_pos hh
  have h1 : 0 < 3 * h * (example1CritPoint h - x) := by nlinarith
  have h2 : example1CritPoint h + x < 0 := by linarith
  exact mul_neg_of_pos_of_neg h1 h2

private lemma cubic_strictMonoOn_Icc {h : ℝ} (hh : 0 < h) :
    StrictMonoOn (fun x : ℝ ↦ x - h * x ^ 3)
      (Icc (-example1CritPoint h) (example1CritPoint h)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (by fun_prop) fun x hx ↦ ?_
  rw [interior_Icc, mem_Ioo] at hx
  rw [(cubic_hasDerivAt h x).deriv, cubic_deriv_factor hh x]
  have h1 : 0 < 3 * h * (example1CritPoint h - x) := by nlinarith [hx.2]
  have h2 : 0 < example1CritPoint h + x := by linarith [hx.1]
  exact mul_pos h1 h2

private lemma cubic_strictAntiOn_Ici {h : ℝ} (hh : 0 < h) :
    StrictAntiOn (fun x : ℝ ↦ x - h * x ^ 3) (Ici (example1CritPoint h)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici _) (by fun_prop) fun x hx ↦ ?_
  rw [interior_Ici, mem_Ioi] at hx
  rw [(cubic_hasDerivAt h x).deriv, cubic_deriv_factor hh x]
  have hc : 0 < example1CritPoint h := example1CritPoint_pos hh
  have h1 : 3 * h * (example1CritPoint h - x) < 0 := by nlinarith
  have h2 : 0 < example1CritPoint h + x := by linarith
  exact mul_neg_of_neg_of_pos h1 h2

private lemma cubic_tendsto_atBot_atTop {h : ℝ} (hh : 0 < h) :
    Tendsto (fun x : ℝ ↦ x - h * x ^ 3) atBot atTop := by
  rw [Filter.tendsto_atTop]
  intro B
  rw [Filter.eventually_atBot]
  set R : ℝ := max 1 (max ((|B| + 2) / h + 1) (|B| + 1))
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR2 : (|B| + 2) / h + 1 ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨-R, fun x hx ↦ ?_⟩
  have hpos_x : R ≤ -x := by linarith
  have hsq : R ^ 2 ≤ (-x) ^ 2 := pow_le_pow_left₀ (by positivity) hpos_x 2
  have h1 : 1 ≤ -x := le_trans hR1 hpos_x
  have h2 : (|B| + 2) / h + 1 ≤ (-x) ^ 2 := by nlinarith
  have h3 : |B| + 1 ≤ h * (-x) ^ 2 - 1 := by
    have hdiv : (|B| + 2) / h < (-x) ^ 2 := by linarith
    have hm : |B| + 2 < h * (-x) ^ 2 := by linarith [(div_lt_iff₀ hh).1 hdiv]
    linarith
  have h4 : B ≤ (-x) * (h * (-x) ^ 2 - 1) := by
    have : 1 * (|B| + 1) ≤ (-x) * (h * (-x) ^ 2 - 1) :=
      mul_le_mul h1 h3 (by positivity) (by positivity)
    linarith [le_abs_self B]
  linarith [show x - h * x ^ 3 = (-x) * (h * (-x) ^ 2 - 1) by ring]

private lemma cubic_tendsto_atTop_atBot {h : ℝ} (hh : 0 < h) :
    Tendsto (fun x : ℝ ↦ x - h * x ^ 3) atTop atBot := by
  rw [Filter.tendsto_atBot]
  intro B
  rw [Filter.eventually_atTop]
  set R : ℝ := max 1 (max ((|B| + 2) / h + 1) (|B| + 1))
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR2 : (|B| + 2) / h + 1 ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨R, fun x hx ↦ ?_⟩
  have hsq : R ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by positivity) hx 2
  have h1 : 1 ≤ x := le_trans hR1 hx
  have h2 : (|B| + 2) / h + 1 ≤ x ^ 2 := by nlinarith
  have h3 : |B| + 1 ≤ h * x ^ 2 - 1 := by
    have hdiv : (|B| + 2) / h < x ^ 2 := by linarith
    have hm : |B| + 2 < h * x ^ 2 := by linarith [(div_lt_iff₀ hh).1 hdiv]
    linarith
  have h4 : |B| + 1 ≤ x * (h * x ^ 2 - 1) := by
    have : 1 * (|B| + 1) ≤ x * (h * x ^ 2 - 1) :=
      mul_le_mul h1 h3 (by positivity) (by positivity)
    linarith
  linarith [neg_abs_le B, show x - h * x ^ 3 = -(x * (h * x ^ 2 - 1)) by ring]

/-- Image of the first branch `(-∞, -√(1 / (3h)))` under `T(x) = x - h x^3` (`Table 1`). -/
theorem example1_image_Iio {h : ℝ} (hh : 0 < h) :
    (fun x : ℝ ↦ x - h * x ^ 3) '' Iio (-example1CritPoint h) = Ioi (-example1CritVal h) := by
  ext y
  simp only [mem_image, mem_Iio, mem_Ioi]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [← cubic_apply_neg_critPoint hh]
    exact cubic_strictAntiOn_Iic hh (le_of_lt hx) le_rfl hx
  · intro hy
    rw [← cubic_apply_neg_critPoint hh] at hy
    exact intermediate_value_Iio' (a := -example1CritPoint h)
      (by fun_prop : Continuous (fun x : ℝ ↦ x - h * x ^ 3)).continuousOn
      (cubic_tendsto_atBot_atTop hh) hy

/-- Image of the central branch `(-√(1 / (3h)), √(1 / (3h)))` under `T(x) = x - h x^3`
(`Table 1`). -/
theorem example1_image_Ioo {h : ℝ} (hh : 0 < h) :
    (fun x : ℝ ↦ x - h * x ^ 3) '' Ioo (-example1CritPoint h) (example1CritPoint h) =
      Ioo (-example1CritVal h) (example1CritVal h) := by
  have hc : 0 < example1CritPoint h := example1CritPoint_pos hh
  ext y
  simp only [mem_image, mem_Ioo]
  constructor
  · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [← cubic_apply_neg_critPoint hh]
      exact cubic_strictMonoOn_Icc hh (left_mem_Icc.2 (by linarith))
        ⟨le_of_lt hx1, le_of_lt hx2⟩ hx1
    · rw [← cubic_apply_critPoint hh]
      exact cubic_strictMonoOn_Icc hh ⟨le_of_lt hx1, le_of_lt hx2⟩
        (right_mem_Icc.2 (by linarith)) hx2
  · intro hy
    rw [← cubic_apply_neg_critPoint hh, ← cubic_apply_critPoint hh] at hy
    exact intermediate_value_Ioo (by linarith)
      (by fun_prop : Continuous (fun x : ℝ ↦ x - h * x ^ 3)).continuousOn hy

/-- Image of the third branch `(√(1 / (3h)), +∞)` under `T(x) = x - h x^3` (`Table 1`). -/
theorem example1_image_Ioi {h : ℝ} (hh : 0 < h) :
    (fun x : ℝ ↦ x - h * x ^ 3) '' Ioi (example1CritPoint h) = Iio (example1CritVal h) := by
  ext y
  simp only [mem_image, mem_Ioi, mem_Iio]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [← cubic_apply_critPoint hh]
    exact cubic_strictAntiOn_Ici hh le_rfl (le_of_lt hx) hx
  · intro hy
    rw [← cubic_apply_critPoint hh] at hy
    exact intermediate_value_Ioi' (a := example1CritPoint h)
      (by fun_prop : Continuous (fun x : ℝ ↦ x - h * x ^ 3)).continuousOn
      (cubic_tendsto_atTop_atBot hh) hy

/-- First branch inverse `T_1⁻¹ : ℝ → ℝ` mapping `(-v, +∞)` onto `(-∞, -c)` (and `0` outside),
where `c = √(1 / (3h))` and `v = (2 / 3) c`. -/
@[expose] def example1Inv₁ (h y : ℝ) : ℝ :=
  if hh : 0 < h ∧ y ∈ Ioi (-example1CritVal h) then
    ((example1_image_Iio hh.1).symm.subset hh.2).choose
  else 0

/-- Definitional unfolding of `example1Inv₁`. -/
theorem example1Inv₁_def (h y : ℝ) :
    example1Inv₁ h y =
      if hh : 0 < h ∧ y ∈ Ioi (-example1CritVal h) then
        ((example1_image_Iio hh.1).symm.subset hh.2).choose
      else 0 := rfl

/-- Second branch inverse `T_2⁻¹ : ℝ → ℝ` mapping `(-v, v)` onto `(-c, c)` (and `0` outside),
where `c = √(1 / (3h))` and `v = (2 / 3) c`. -/
@[expose] def example1Inv₂ (h y : ℝ) : ℝ :=
  if hh : 0 < h ∧ y ∈ Ioo (-example1CritVal h) (example1CritVal h) then
    ((example1_image_Ioo hh.1).symm.subset hh.2).choose
  else 0

/-- Definitional unfolding of `example1Inv₂`. -/
theorem example1Inv₂_def (h y : ℝ) :
    example1Inv₂ h y =
      if hh : 0 < h ∧ y ∈ Ioo (-example1CritVal h) (example1CritVal h) then
        ((example1_image_Ioo hh.1).symm.subset hh.2).choose
      else 0 := rfl

/-- Third branch inverse `T_3⁻¹ : ℝ → ℝ` mapping `(-∞, v)` onto `(c, +∞)` (and `0` outside),
where `c = √(1 / (3h))` and `v = (2 / 3) c`. -/
@[expose] def example1Inv₃ (h y : ℝ) : ℝ :=
  if hh : 0 < h ∧ y ∈ Iio (example1CritVal h) then
    ((example1_image_Ioi hh.1).symm.subset hh.2).choose
  else 0

/-- Definitional unfolding of `example1Inv₃`. -/
theorem example1Inv₃_def (h y : ℝ) :
    example1Inv₃ h y =
      if hh : 0 < h ∧ y ∈ Iio (example1CritVal h) then
        ((example1_image_Ioi hh.1).symm.subset hh.2).choose
      else 0 := rfl

/-- Right-inverse property of `example1Inv₁` on `Ioi (-example1CritVal h)`. -/
theorem example1Inv₁_mem_and_apply {h y : ℝ} (hh : 0 < h) (hy : y ∈ Ioi (-example1CritVal h)) :
    example1Inv₁ h y ∈ Iio (-example1CritPoint h) ∧
      example1Inv₁ h y - h * (example1Inv₁ h y) ^ 3 = y := by
  rw [example1Inv₁_def]; split_ifs with hcond
  · exact ((example1_image_Iio hh).symm.subset hy).choose_spec
  · exact absurd ⟨hh, hy⟩ hcond

/-- Left-inverse property of `example1Inv₁` on `Iio (-example1CritPoint h)`. -/
theorem example1Inv₁_left_inv {h x : ℝ} (hh : 0 < h) (hx : x ∈ Iio (-example1CritPoint h)) :
    example1Inv₁ h (x - h * x ^ 3) = x := by
  have hy : x - h * x ^ 3 ∈ Ioi (-example1CritVal h) := by
    rw [← example1_image_Iio hh]; exact ⟨x, hx, rfl⟩
  obtain ⟨hx', heq⟩ := example1Inv₁_mem_and_apply hh hy
  exact (cubic_strictAntiOn_Iic hh).injOn (le_of_lt hx') (le_of_lt hx) heq

/-- Right-inverse property of `example1Inv₂` on `Ioo (-example1CritVal h) (example1CritVal h)`. -/
theorem example1Inv₂_mem_and_apply {h y : ℝ} (hh : 0 < h)
    (hy : y ∈ Ioo (-example1CritVal h) (example1CritVal h)) :
    example1Inv₂ h y ∈ Ioo (-example1CritPoint h) (example1CritPoint h) ∧
      example1Inv₂ h y - h * (example1Inv₂ h y) ^ 3 = y := by
  rw [example1Inv₂_def]; split_ifs with hcond
  · exact ((example1_image_Ioo hh).symm.subset hy).choose_spec
  · exact absurd ⟨hh, hy⟩ hcond

/-- Left-inverse property of `example1Inv₂` on
`Ioo (-example1CritPoint h) (example1CritPoint h)`. -/
theorem example1Inv₂_left_inv {h x : ℝ} (hh : 0 < h)
    (hx : x ∈ Ioo (-example1CritPoint h) (example1CritPoint h)) :
    example1Inv₂ h (x - h * x ^ 3) = x := by
  have hy : x - h * x ^ 3 ∈ Ioo (-example1CritVal h) (example1CritVal h) := by
    rw [← example1_image_Ioo hh]; exact ⟨x, hx, rfl⟩
  obtain ⟨hx', heq⟩ := example1Inv₂_mem_and_apply hh hy
  exact (cubic_strictMonoOn_Icc hh).injOn
    ⟨le_of_lt hx'.1, le_of_lt hx'.2⟩ ⟨le_of_lt hx.1, le_of_lt hx.2⟩ heq

/-- Right-inverse property of `example1Inv₃` on `Iio (example1CritVal h)`. -/
theorem example1Inv₃_mem_and_apply {h y : ℝ} (hh : 0 < h) (hy : y ∈ Iio (example1CritVal h)) :
    example1Inv₃ h y ∈ Ioi (example1CritPoint h) ∧
      example1Inv₃ h y - h * (example1Inv₃ h y) ^ 3 = y := by
  rw [example1Inv₃_def]; split_ifs with hcond
  · exact ((example1_image_Ioi hh).symm.subset hy).choose_spec
  · exact absurd ⟨hh, hy⟩ hcond

/-- Left-inverse property of `example1Inv₃` on `Ioi (example1CritPoint h)`. -/
theorem example1Inv₃_left_inv {h x : ℝ} (hh : 0 < h) (hx : x ∈ Ioi (example1CritPoint h)) :
    example1Inv₃ h (x - h * x ^ 3) = x := by
  have hy : x - h * x ^ 3 ∈ Iio (example1CritVal h) := by
    rw [← example1_image_Ioi hh]; exact ⟨x, hx, rfl⟩
  obtain ⟨hx', heq⟩ := example1Inv₃_mem_and_apply hh hy
  exact (cubic_strictAntiOn_Ici hh).injOn (le_of_lt hx') (le_of_lt hx) heq

/-- Borel measurability of the first branch inverse `example1Inv₁ h`. -/
theorem measurable_example1Inv₁ (h : ℝ) : Measurable (example1Inv₁ h) := by
  by_cases hh : 0 < h
  · refine Antitone.measurable fun y₁ y₂ hy ↦ ?_
    have hc : 0 < example1CritPoint h := example1CritPoint_pos hh
    by_cases h1 : y₁ ∈ Ioi (-example1CritVal h)
    · obtain ⟨hx1, heq1⟩ := example1Inv₁_mem_and_apply hh h1
      obtain ⟨hx2, heq2⟩ := example1Inv₁_mem_and_apply hh (lt_of_lt_of_le h1 hy)
      by_contra hlt; push Not at hlt
      have hgt := cubic_strictAntiOn_Iic hh (le_of_lt hx1) (le_of_lt hx2) hlt; linarith
    · have hv1 : example1Inv₁ h y₁ = 0 := by
        rw [example1Inv₁_def]; exact dite_eq_right_iff.mpr fun h' ↦ absurd h'.2 h1
      rw [hv1]
      by_cases h2 : y₂ ∈ Ioi (-example1CritVal h)
      · obtain ⟨hx2, _⟩ := example1Inv₁_mem_and_apply hh h2
        rw [mem_Iio] at hx2; linarith
      · have hv2 : example1Inv₁ h y₂ = 0 := by
          rw [example1Inv₁_def]; exact dite_eq_right_iff.mpr fun h' ↦ absurd h'.2 h2
        rw [hv2]
  · have hzero : example1Inv₁ h = 0 := by
      ext y; exact dite_eq_right_iff.mpr fun h' ↦ absurd h'.1 hh
    rw [hzero]; exact measurable_const

/-- Borel measurability of the second branch inverse `example1Inv₂ h`. -/
theorem measurable_example1Inv₂ (h : ℝ) : Measurable (example1Inv₂ h) := by
  by_cases hh : 0 < h
  · let raw : ℝ → ℝ := fun y ↦
      if y ≤ -example1CritVal h then -example1CritPoint h
      else if example1CritVal h ≤ y then example1CritPoint h
      else example1Inv₂ h y
    have hraw_mono : Monotone raw := by
      have hc : 0 < example1CritPoint h := example1CritPoint_pos hh
      have hv : 0 < example1CritVal h := example1CritVal_pos hh
      intro y₁ y₂ hy; dsimp only [raw]; split_ifs
      all_goals try exact le_rfl
      all_goals try linarith
      · exact le_of_lt (example1Inv₂_mem_and_apply hh
          (⟨by linarith, by linarith⟩ : y₂ ∈ Ioo (-example1CritVal h) (example1CritVal h))).1.1
      · exact le_of_lt (example1Inv₂_mem_and_apply hh
          (⟨by linarith, by linarith⟩ : y₁ ∈ Ioo (-example1CritVal h) (example1CritVal h))).1.2
      · obtain ⟨hx1, heq1⟩ := example1Inv₂_mem_and_apply hh
          (⟨by linarith, by linarith⟩ : y₁ ∈ Ioo (-example1CritVal h) (example1CritVal h))
        obtain ⟨hx2, heq2⟩ := example1Inv₂_mem_and_apply hh
          (⟨by linarith, by linarith⟩ : y₂ ∈ Ioo (-example1CritVal h) (example1CritVal h))
        by_contra hlt; push Not at hlt
        have hgt := cubic_strictMonoOn_Icc hh ⟨le_of_lt hx2.1, le_of_lt hx2.2⟩
          ⟨le_of_lt hx1.1, le_of_lt hx1.2⟩ hlt; linarith
    have hind : example1Inv₂ h = (Ioo (-example1CritVal h) (example1CritVal h)).indicator raw := by
      ext y; by_cases hy : y ∈ Ioo (-example1CritVal h) (example1CritVal h)
      · rw [indicator_of_mem hy]; dsimp only [raw]
        rw [ite_eq_right_iff.mpr (fun h' ↦ absurd hy.1 (not_lt.2 h')),
          ite_eq_right_iff.mpr (fun h' ↦ absurd hy.2 (not_lt.2 h'))]
      · rw [indicator_of_notMem hy]; exact dite_eq_right_iff.mpr fun h' ↦ absurd h'.2 hy
    rw [hind]; exact hraw_mono.measurable.indicator measurableSet_Ioo
  · have hzero : example1Inv₂ h = 0 := by
      ext y; exact dite_eq_right_iff.mpr fun h' ↦ absurd h'.1 hh
    rw [hzero]; exact measurable_const

/-- Borel measurability of the third branch inverse `example1Inv₃ h`. -/
theorem measurable_example1Inv₃ (h : ℝ) : Measurable (example1Inv₃ h) := by
  by_cases hh : 0 < h
  · refine Antitone.measurable fun y₁ y₂ hy ↦ ?_
    have hc : 0 < example1CritPoint h := example1CritPoint_pos hh
    by_cases h2 : y₂ ∈ Iio (example1CritVal h)
    · obtain ⟨hx1, heq1⟩ := example1Inv₃_mem_and_apply hh (lt_of_le_of_lt hy h2)
      obtain ⟨hx2, heq2⟩ := example1Inv₃_mem_and_apply hh h2
      by_contra hlt; push Not at hlt
      have hgt := cubic_strictAntiOn_Ici hh (le_of_lt hx1) (le_of_lt hx2) hlt; linarith
    · rw [example1Inv₃_def, dite_eq_right_iff.mpr fun h' ↦ absurd h'.2 h2]
      by_cases h1 : y₁ ∈ Iio (example1CritVal h)
      · obtain ⟨hx1, _⟩ := example1Inv₃_mem_and_apply hh h1
        rw [mem_Ioi] at hx1; linarith
      · rw [example1Inv₃_def, dite_eq_right_iff.mpr fun h' ↦ absurd h'.2 h1]
  · have hzero : example1Inv₃ h = 0 := by
      ext y; exact dite_eq_right_iff.mpr fun h' ↦ absurd h'.1 hh
    rw [hzero]; exact measurable_const

/-- Left-limit convergence `lim_{y → v⁻} T_2⁻¹(y) = c`. -/
theorem tendsto_example1Inv₂_nhdsLT {h : ℝ} (hh : 0 < h) :
    Tendsto (example1Inv₂ h) (𝓝[<] (example1CritVal h)) (𝓝 (example1CritPoint h)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  set c := example1CritPoint h; set v := example1CritVal h
  have hc : 0 < c := example1CritPoint_pos hh; have hv : 0 < v := example1CritVal_pos hh
  set δ₁ := min ε c; have hδ₁ : 0 < δ₁ := lt_min hε hc; set x₀ := c - δ₁
  have hx₀_mem : x₀ ∈ Ioo (-c) c := ⟨by linarith [min_le_right ε c], by linarith⟩
  have hTx₀_lt : x₀ - h * x₀ ^ 3 < v := by
    change x₀ - h * x₀ ^ 3 < example1CritVal h; rw [← cubic_apply_critPoint hh]
    exact cubic_strictMonoOn_Icc hh ⟨le_of_lt hx₀_mem.1, le_of_lt hx₀_mem.2⟩
      (right_mem_Icc.2 (by linarith)) hx₀_mem.2
  have hTx₀_gt : -v < x₀ - h * x₀ ^ 3 := by
    change -example1CritVal h < x₀ - h * x₀ ^ 3; rw [← cubic_apply_neg_critPoint hh]
    exact cubic_strictMonoOn_Icc hh (left_mem_Icc.2 (by linarith))
      ⟨le_of_lt hx₀_mem.1, le_of_lt hx₀_mem.2⟩ hx₀_mem.1
  refine ⟨v - (x₀ - h * x₀ ^ 3), sub_pos.2 hTx₀_lt, fun {y} hy hdist ↦ ?_⟩
  rw [mem_Iio] at hy; rw [Real.dist_eq, abs_of_neg (sub_neg.2 hy)] at hdist
  obtain ⟨hx_mem, hTx⟩ := example1Inv₂_mem_and_apply hh ⟨by linarith, hy⟩
  have hx_gt : x₀ < example1Inv₂ h y := by
    by_contra hle; push Not at hle
    have hle' := (cubic_strictMonoOn_Icc hh).monotoneOn
      ⟨le_of_lt hx_mem.1, le_of_lt hx_mem.2⟩ ⟨le_of_lt hx₀_mem.1, le_of_lt hx₀_mem.2⟩ hle
    linarith
  rw [Real.dist_eq, abs_of_neg (sub_neg.2 hx_mem.2)]; linarith [min_le_left ε c]

/-- Left-limit convergence `lim_{y → v⁻} T_3⁻¹(y) = c`. -/
theorem tendsto_example1Inv₃_nhdsLT {h : ℝ} (hh : 0 < h) :
    Tendsto (example1Inv₃ h) (𝓝[<] (example1CritVal h)) (𝓝 (example1CritPoint h)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  set c := example1CritPoint h; set v := example1CritVal h
  have hc : 0 < c := example1CritPoint_pos hh; set x₀ := c + ε
  have hx₀_gt : c < x₀ := by linarith
  have hTx₀_lt : x₀ - h * x₀ ^ 3 < v := by
    change x₀ - h * x₀ ^ 3 < example1CritVal h; rw [← cubic_apply_critPoint hh]
    exact cubic_strictAntiOn_Ici hh le_rfl (le_of_lt hx₀_gt) hx₀_gt
  refine ⟨v - (x₀ - h * x₀ ^ 3), sub_pos.2 hTx₀_lt, fun {y} hy hdist ↦ ?_⟩
  rw [mem_Iio] at hy; rw [Real.dist_eq, abs_of_neg (sub_neg.2 hy)] at hdist
  obtain ⟨hx_mem, hTx⟩ := example1Inv₃_mem_and_apply hh hy; rw [mem_Ioi] at hx_mem
  have hx_lt : example1Inv₃ h y < x₀ := by
    by_contra hge; push Not at hge
    have hle' := (cubic_strictAntiOn_Ici hh).antitoneOn (le_of_lt hx₀_gt) (le_of_lt hx_mem) hge
    linarith
  rw [Real.dist_eq, abs_of_pos (sub_pos.2 hx_mem)]; linarith

end CubicBranches

/-! ### Pushforward Density, Blow-Up, and Proposition 1 -/

section PushforwardAndBlowup

/-- Explicit three-branch pushforward density `p_1(y)` of `T_♯ p_0` in Example 1. -/
@[expose] def example1StepDensity (h y : ℝ) : ℝ :=
  (if y ∈ Ioi (-example1CritVal h) then
      example1InitDensity (example1Inv₁ h y) / |1 - 3 * h * (example1Inv₁ h y) ^ 2|
    else 0) +
  (if y ∈ Ioo (-example1CritVal h) (example1CritVal h) then
      example1InitDensity (example1Inv₂ h y) / |1 - 3 * h * (example1Inv₂ h y) ^ 2|
    else 0) +
  (if y ∈ Iio (example1CritVal h) then
      example1InitDensity (example1Inv₃ h y) / |1 - 3 * h * (example1Inv₃ h y) ^ 2|
    else 0)

/-- Definitional unfolding of `example1StepDensity`. -/
theorem example1StepDensity_def (h y : ℝ) :
    example1StepDensity h y =
      (if y ∈ Ioi (-example1CritVal h) then
          example1InitDensity (example1Inv₁ h y) / |1 - 3 * h * (example1Inv₁ h y) ^ 2|
        else 0) +
      (if y ∈ Ioo (-example1CritVal h) (example1CritVal h) then
          example1InitDensity (example1Inv₂ h y) / |1 - 3 * h * (example1Inv₂ h y) ^ 2|
        else 0) +
      (if y ∈ Iio (example1CritVal h) then
          example1InitDensity (example1Inv₃ h y) / |1 - 3 * h * (example1Inv₃ h y) ^ 2|
        else 0) := rfl

/-- Nonnegativity of `example1StepDensity h y` everywhere on `ℝ`. -/
theorem example1StepDensity_nonneg (h y : ℝ) : 0 ≤ example1StepDensity h y := by
  rw [example1StepDensity_def]
  have hterm : ∀ x : ℝ, 0 ≤ example1InitDensity x / |1 - 3 * h * x ^ 2| := fun x ↦
    div_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 x) (abs_nonneg _)
  split_ifs <;> linarith [hterm (example1Inv₁ h y), hterm (example1Inv₂ h y),
    hterm (example1Inv₃ h y)]

/-- Borel measurability of `example1StepDensity h`. -/
theorem measurable_example1StepDensity (h : ℝ) : Measurable (example1StepDensity h) := by
  have hbr : ∀ inv : ℝ → ℝ, Measurable inv →
      Measurable fun y ↦ example1InitDensity (inv y) / |1 - 3 * h * (inv y) ^ 2| := by
    intro inv hinv
    refine ((ProbabilityTheory.measurable_gaussianPDFReal 0 1).comp hinv).div ?_
    exact (continuous_abs.comp (continuous_const.sub
      (continuous_const.mul (continuous_pow 2)))).measurable.comp hinv
  have hfn : example1StepDensity h = fun y ↦
      (Ioi (-example1CritVal h)).indicator
        (fun z ↦ example1InitDensity (example1Inv₁ h z) /
          |1 - 3 * h * (example1Inv₁ h z) ^ 2|) y +
      (Ioo (-example1CritVal h) (example1CritVal h)).indicator
        (fun z ↦ example1InitDensity (example1Inv₂ h z) /
          |1 - 3 * h * (example1Inv₂ h z) ^ 2|) y +
      (Iio (example1CritVal h)).indicator
        (fun z ↦ example1InitDensity (example1Inv₃ h z) /
          |1 - 3 * h * (example1Inv₃ h z) ^ 2|) y := by
    ext y; simp [example1StepDensity_def, indicator]
  rw [hfn]
  exact (((hbr _ (measurable_example1Inv₁ h)).indicator measurableSet_Ioi).add
    ((hbr _ (measurable_example1Inv₂ h)).indicator measurableSet_Ioo)).add
    ((hbr _ (measurable_example1Inv₃ h)).indicator measurableSet_Iio)

/-- For every `h > 0`, the one-step Forward-Euler pushforward of the standard Gaussian
`gaussianReal 0 1` has Lebesgue density `example1StepDensity h`. -/
theorem example1Step_measure_eq_withDensity {h : ℝ} (hh : 0 < h) :
    forwardEulerPushforward h example1TargetPotential example1InitPotential
        (ProbabilityTheory.gaussianReal 0 1) =
      volume.withDensity (fun y ↦ ENNReal.ofReal (example1StepDensity h y)) := by
  rw [forwardEulerPushforward_def, ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero]
  have hpdf : ProbabilityTheory.gaussianPDF 0 1 =
      fun x ↦ ENNReal.ofReal (example1InitDensity x) := by
    ext x; simp [ProbabilityTheory.gaussianPDF_def]
  rw [hpdf, show forwardEulerStepMap h example1TargetPotential example1InitPotential =
    fun x : ℝ ↦ x - h * x ^ 3 from funext (forwardEulerStepMap_example1 h)]
  set c := example1CritPoint h
  let s : Fin 3 → Set ℝ := ![Iio (-c), Ioo (-c) c, Ioi c]
  let inv : Fin 3 → ℝ → ℝ := ![example1Inv₁ h, example1Inv₂ h, example1Inv₃ h]
  have hs_meas : ∀ i : Fin 3, MeasurableSet (s i) := by
    intro i; fin_cases i
    · exact measurableSet_Iio
    · exact measurableSet_Ioo
    · exact measurableSet_Ioi
  have hs_disj : Pairwise (Disjoint on s) := by
    have hc := example1CritPoint_pos hh
    have h01 : Disjoint (s 0) (s 1) := disjoint_left.2 fun x hx1 hx2 ↦ by
      change x < -c at hx1; change -c < x ∧ x < c at hx2; linarith
    have h02 : Disjoint (s 0) (s 2) := disjoint_left.2 fun x hx1 hx2 ↦ by
      change x < -c at hx1; change c < x at hx2; linarith
    have h12 : Disjoint (s 1) (s 2) := disjoint_left.2 fun x hx1 hx2 ↦ by
      change -c < x ∧ x < c at hx1; change c < x at hx2; linarith
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact h01
    · exact h02
    · exact h01.symm
    · exact absurd rfl hij
    · exact h12
    · exact h02.symm
    · exact h12.symm
    · exact absurd rfl hij
  have hs_cover : volume (⋃ i : Fin 3, s i)ᶜ = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_) ((Set.toFinite ({-c, c} : Set ℝ)).measure_zero volume)
    rw [mem_compl_iff, mem_iUnion] at hx; push Not at hx
    have h0 : ¬ x < -c := hx 0
    have h1 : ¬ (-c < x ∧ x < c) := hx 1
    have h2 : ¬ c < x := hx 2
    simp only [mem_insert_iff, mem_singleton_iff]
    by_cases hneg : x = -c
    · exact Or.inl hneg
    · right
      have hgt : -c < x := lt_of_le_of_ne (le_of_not_gt h0) (Ne.symm hneg)
      exact le_antisymm (le_of_not_gt h2) (le_of_not_gt fun hlt ↦ h1 ⟨hgt, hlt⟩)
  have hderiv : ∀ (i : Fin 3) (x : ℝ), x ∈ s i →
      HasDerivWithinAt (fun t : ℝ ↦ t - h * t ^ 3) (1 - 3 * h * x ^ 2) (s i) x :=
    fun _ x _ ↦ (cubic_hasDerivAt h x).hasDerivWithinAt
  have hd_ne : ∀ (i : Fin 3) (x : ℝ), x ∈ s i → 1 - 3 * h * x ^ 2 ≠ 0 := by
    intro i x hx; rw [cubic_deriv_factor hh x]; have hc := example1CritPoint_pos hh
    fin_cases i
    · change x < -c at hx
      exact mul_ne_zero (mul_ne_zero (by positivity) (by linarith)) (by linarith)
    · change -c < x ∧ x < c at hx
      exact mul_ne_zero (mul_ne_zero (by positivity) (by linarith [hx.2])) (by linarith [hx.1])
    · change c < x at hx
      exact mul_ne_zero (mul_ne_zero (by positivity) (by linarith)) (by linarith)
  have hinj : ∀ i : Fin 3, InjOn (fun t : ℝ ↦ t - h * t ^ 3) (s i) := by
    intro i; fin_cases i
    · exact (cubic_strictAntiOn_Iic hh).injOn.mono Iio_subset_Iic_self
    · exact (cubic_strictMonoOn_Icc hh).injOn.mono Ioo_subset_Icc_self
    · exact (cubic_strictAntiOn_Ici hh).injOn.mono Ioi_subset_Ici_self
  have hinv_meas : ∀ i : Fin 3, Measurable (inv i) := by
    intro i; fin_cases i
    · exact measurable_example1Inv₁ h
    · exact measurable_example1Inv₂ h
    · exact measurable_example1Inv₃ h
  have hinv_left : ∀ (i : Fin 3) (x : ℝ), x ∈ s i → inv i (x - h * x ^ 3) = x := by
    intro i x hx; fin_cases i
    · exact example1Inv₁_left_inv hh hx
    · exact example1Inv₂_left_inv hh hx
    · exact example1Inv₃_left_inv hh hx
  have hbranch := map_withDensity_eq_of_branches_1d (T := fun x : ℝ ↦ x - h * x ^ 3) (by fun_prop)
    hs_meas hs_disj hs_cover (T' := fun _ x ↦ 1 - 3 * h * x ^ 2) (fun _ ↦ by fun_prop) hderiv
    hd_ne hinj hinv_meas hinv_left (ProbabilityTheory.gaussianPDFReal_nonneg 0 1)
    (ProbabilityTheory.measurable_gaussianPDFReal 0 1)
  rw [← example1InitDensity_def] at hbranch
  rw [hbranch]; congr 1; ext y; congr 1; rw [Fin.sum_univ_three]
  have hs0 : s 0 = Iio (-c) := rfl
  have hs1 : s 1 = Ioo (-c) c := rfl
  have hs2 : s 2 = Ioi c := rfl
  have hi0 : inv 0 = example1Inv₁ h := rfl
  have hi1 : inv 1 = example1Inv₂ h := rfl
  have hi2 : inv 2 = example1Inv₃ h := rfl
  rw [hs0, hs1, hs2, hi0, hi1, hi2]
  dsimp only [c]
  simp only [indicator, example1_image_Iio hh, example1_image_Ioo hh, example1_image_Ioi hh,
    example1StepDensity_def]

/-- Blow-up of the pushforward density `p_1(y) → +∞` as `y → ((2 / 3) √(1 / (3h)))⁻`
(`\\label{eqn:limit_p_singular}`, `\\label{eqn:limit_J_singular}`). -/
theorem example1StepDensity_tendsto_atTop_nhdsLT {h : ℝ} (hh : 0 < h) :
    Tendsto (example1StepDensity h) (𝓝[<] (example1CritVal h)) atTop := by
  set c := example1CritPoint h
  set v := example1CritVal h
  have hc : 0 < c := example1CritPoint_pos hh
  have hv : 0 < v := example1CritVal_pos hh
  let g : ℝ → ℝ := fun y ↦
    example1InitDensity (example1Inv₂ h y) / |1 - 3 * h * (example1Inv₂ h y) ^ 2|
  have hg_le : ∀ᶠ y in 𝓝[<] v, g y ≤ example1StepDensity h y := by
    filter_upwards [Ioo_mem_nhdsLT hv] with y hy
    have h1 : y ∈ Ioi (-example1CritVal h) := by
      change -v < y; linarith [hy.1]
    have h2 : y ∈ Ioo (-example1CritVal h) (example1CritVal h) := by
      change -v < y ∧ y < v; exact ⟨by linarith [hy.1], hy.2⟩
    have h3 : y ∈ Iio (example1CritVal h) := hy.2
    rw [example1StepDensity_def,
      ite_eq_left_iff.mpr (fun hn ↦ absurd h1 hn),
      ite_eq_left_iff.mpr (fun hn ↦ absurd h2 hn),
      ite_eq_left_iff.mpr (fun hn ↦ absurd h3 hn)]
    have ht1 : 0 ≤ example1InitDensity (example1Inv₁ h y) /
        |1 - 3 * h * (example1Inv₁ h y) ^ 2| :=
      div_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 _) (abs_nonneg _)
    have ht3 : 0 ≤ example1InitDensity (example1Inv₃ h y) /
        |1 - 3 * h * (example1Inv₃ h y) ^ 2| :=
      div_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 _) (abs_nonneg _)
    dsimp only [g]
    linarith
  have hnum_lim : Tendsto (fun y ↦ example1InitDensity (example1Inv₂ h y)) (𝓝[<] v)
      (𝓝 (example1InitDensity c)) := by
    have hcont : Continuous example1InitDensity := by
      rw [example1InitDensity_def, ProbabilityTheory.gaussianPDFReal_def]
      fun_prop
    exact (hcont.continuousAt.tendsto).comp (tendsto_example1Inv₂_nhdsLT hh)
  have hnum_pos : 0 < example1InitDensity c :=
    ProbabilityTheory.gaussianPDFReal_pos 0 1 c one_ne_zero
  have hden_lim : Tendsto (fun y ↦ |1 - 3 * h * (example1Inv₂ h y) ^ 2|) (𝓝[<] v) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : Continuous (fun x : ℝ ↦ |1 - 3 * h * x ^ 2|) := by fun_prop
      have h0 : |1 - 3 * h * c ^ 2| = 0 := by
        rw [three_mul_h_mul_critPoint_sq hh, sub_self, abs_zero]
      rw [← h0]
      exact (hcont.continuousAt.tendsto).comp (tendsto_example1Inv₂_nhdsLT hh)
    · filter_upwards [Ioo_mem_nhdsLT hv] with y hy
      have hy_mem : y ∈ Ioo (-v) v := ⟨by linarith [hy.1], hy.2⟩
      obtain ⟨hx_mem, _⟩ := example1Inv₂_mem_and_apply hh hy_mem
      rw [mem_Ioi, abs_pos, cubic_deriv_factor hh]
      exact mul_ne_zero (mul_ne_zero (by positivity) (by linarith [hx_mem.2]))
        (by linarith [hx_mem.1])
  have hg_lim : Tendsto g (𝓝[<] v) atTop := by
    have hinv : Tendsto (fun y ↦ (|1 - 3 * h * (example1Inv₂ h y) ^ 2|)⁻¹) (𝓝[<] v) atTop :=
      tendsto_inv_nhdsGT_zero.comp hden_lim
    simpa [g, div_eq_mul_inv] using hnum_lim.pos_mul_atTop hnum_pos hinv
  exact tendsto_atTop_mono' (𝓝[<] v) hg_le hg_lim

/-- The pushforward density `example1StepDensity h` is discontinuous at
`v = (2 / 3) √(1 / (3h))`. -/
theorem example1StepDensity_not_continuousAt {h : ℝ} (hh : 0 < h) :
    ¬ ContinuousAt (example1StepDensity h) (example1CritVal h) := by
  intro hcont
  have hlim : Tendsto (example1StepDensity h) (𝓝[<] (example1CritVal h))
      (𝓝 (example1StepDensity h (example1CritVal h))) :=
    hcont.tendsto.mono_left nhdsWithin_le_nhds
  exact not_tendsto_nhds_of_tendsto_atTop (example1StepDensity_tendsto_atTop_nhdsLT hh) _ hlim

/-- The pushforward density `example1StepDensity h` fails to belong to `W^{1,1}_{loc}(ℝ)`. -/
theorem example1StepDensity_not_hasWeakLineDerivOn {h : ℝ} (hh : 0 < h) :
    ¬ ∃ g : ℝ → ℝ, TauCeti.HasWeakLineDerivOn volume ⊤ (example1StepDensity h) g 1 :=
  not_hasWeakLineDerivOn_of_tendsto_atTop_nhdsLT (a := 0) (example1CritVal_pos hh)
    (example1StepDensity_tendsto_atTop_nhdsLT hh)

private lemma cubic_sub_critVal_factor {h : ℝ} (hh : 0 < h) (x : ℝ) :
    (x - h * x ^ 3) - example1CritVal h =
      -h * (x - example1CritPoint h) ^ 2 * (x + 2 * example1CritPoint h) := by
  set c := example1CritPoint h
  have hc2 := three_mul_h_mul_critPoint_sq hh
  have hv : example1CritVal h = 2 * h * c ^ 3 := by
    calc example1CritVal h = (2 / 3) * c := rfl
      _ = (2 / 3) * c * (3 * h * c ^ 2) := by rw [hc2, mul_one]
      _ = 2 * h * c ^ 3 := by ring
  rw [hv]
  calc (x - h * x ^ 3) - 2 * h * c ^ 3
      = x * (3 * h * c ^ 2) - h * x ^ 3 - 2 * h * c ^ 3 := by rw [hc2, mul_one]
    _ = -h * (x - c) ^ 2 * (x + 2 * c) := by ring

private lemma cubic_add_critVal_factor {h : ℝ} (hh : 0 < h) (x : ℝ) :
    (x - h * x ^ 3) + example1CritVal h =
      -h * (x + example1CritPoint h) ^ 2 * (x - 2 * example1CritPoint h) := by
  have h1 := cubic_sub_critVal_factor hh (-x)
  calc (x - h * x ^ 3) + example1CritVal h
      = -((-x - h * (-x) ^ 3) - example1CritVal h) := by ring
    _ = -(-h * (-x - example1CritPoint h) ^ 2 * (-x + 2 * example1CritPoint h)) := by rw [h1]
    _ = -h * (x + example1CritPoint h) ^ 2 * (x - 2 * example1CritPoint h) := by ring

private lemma integrable_log_abs_sub_gaussianReal (a : ℝ) :
    Integrable (fun x : ℝ ↦ Real.log |x - a|) (ProbabilityTheory.gaussianReal 0 1) := by
  have hmeas : Measurable (fun x : ℝ ↦ Real.log |x - a|) :=
    Real.measurable_log.comp (continuous_abs.measurable.comp (measurable_id.sub measurable_const))
  have hloc_ioc : IntegrableOn (fun x : ℝ ↦ Real.log |x - a|) (Ioc (a - 1) (a + 1)) volume := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : a - 1 ≤ a + 1)]
    have hi1 : IntervalIntegrable (fun x : ℝ ↦ Real.log (a - x)) volume (a - 1) a := by
      have h0 : IntervalIntegrable (fun x : ℝ ↦ Real.log (a - x)) volume a (a - 1) := by
        simpa using (intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1)).comp_sub_left a
      exact h0.symm
    have hi1' : IntervalIntegrable (fun x : ℝ ↦ Real.log |x - a|) volume (a - 1) a := by
      refine hi1.congr_ae (Filter.eventuallyEq_of_mem
        (self_mem_ae_restrict measurableSet_uIoc) fun x hx ↦ ?_)
      rw [uIoc_of_le (by linarith : a - 1 ≤ a)] at hx
      rw [abs_of_nonpos (sub_nonpos.2 hx.2), neg_sub]
    have hi2 : IntervalIntegrable (fun x : ℝ ↦ Real.log (x - a)) volume a (a + 1) := by
      rw [add_comm a 1]
      simpa using (intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1)).comp_sub_right a
    have hi2' : IntervalIntegrable (fun x : ℝ ↦ Real.log |x - a|) volume a (a + 1) := by
      refine hi2.congr_ae (Filter.eventuallyEq_of_mem
        (self_mem_ae_restrict measurableSet_uIoc) fun x hx ↦ ?_)
      rw [uIoc_of_le (by linarith : a ≤ a + 1)] at hx
      rw [abs_of_pos (sub_pos.2 hx.1)]
    exact hi1'.trans hi2'
  have hloc : IntegrableOn (fun x : ℝ ↦ Real.log |x - a|) (Icc (a - 1) (a + 1)) volume :=
    hloc_ioc.congr_set_ae Ioc_ae_eq_Icc.symm
  have hin : IntegrableOn (fun x : ℝ ↦ Real.log |x - a|) (Icc (a - 1) (a + 1))
      (ProbabilityTheory.gaussianReal 0 1) := by
    rw [IntegrableOn, ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero,
      restrict_withDensity measurableSet_Icc,
      integrable_withDensity_iff_integrable_smul' (ProbabilityTheory.measurable_gaussianPDF 0 1)
        (Eventually.of_forall fun _ ↦ ProbabilityTheory.gaussianPDF_lt_top)]
    refine hloc.norm.mono' ((by fun_prop : Measurable fun x ↦
        (ProbabilityTheory.gaussianPDF 0 1 x).toReal).mul hmeas).aestronglyMeasurable ?_
    refine Eventually.of_forall fun x ↦ ?_
    rw [smul_eq_mul, mul_comm, Real.norm_eq_abs, abs_mul, ProbabilityTheory.toReal_gaussianPDF,
      abs_of_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 x)]
    have hpdf_le : ProbabilityTheory.gaussianPDFReal 0 1 x ≤ 1 := by
      rw [ProbabilityTheory.gaussianPDFReal_def]
      have hsq1 : 1 ≤ Real.sqrt (2 * Real.pi * (1 : ℝ≥0)) := by
        rw [Real.one_le_sqrt]; norm_num; linarith [Real.two_le_pi]
      have hinv1 : (Real.sqrt (2 * Real.pi * (1 : ℝ≥0)))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hsq1
      have hexp1 : Real.exp (-(x - 0) ^ 2 / (2 * (1 : ℝ≥0))) ≤ 1 :=
        Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg
          (by nlinarith [sq_nonneg (x - 0)]) (by positivity))
      nlinarith [inv_nonneg.2 (Real.sqrt_nonneg (2 * Real.pi * (1 : ℝ≥0))),
        Real.exp_pos (-(x - 0) ^ 2 / (2 * (1 : ℝ≥0)))]
    exact mul_le_of_le_one_right (abs_nonneg _) hpdf_le
  have hid_int : Integrable (fun x : ℝ ↦ |x| + |a|) (ProbabilityTheory.gaussianReal 0 1) :=
    ((ProbabilityTheory.memLp_id_gaussianReal 1).integrable le_rfl).norm.add
      (integrable_const |a|)
  have hout : IntegrableOn (fun x : ℝ ↦ Real.log |x - a|) (Icc (a - 1) (a + 1))ᶜ
      (ProbabilityTheory.gaussianReal 0 1) := by
    refine hid_int.integrableOn.mono' hmeas.aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Icc.compl]
    refine Eventually.of_forall fun x hx ↦ ?_
    simp only [mem_compl_iff, mem_Icc, not_and_or, not_le] at hx
    have hge1 : 1 ≤ |x - a| := by
      rcases hx with hlt | hgt
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hge1)]
    have hlog_le : Real.log |x - a| ≤ |x - a| :=
      (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    exact hlog_le.trans (by simpa [sub_eq_add_neg] using abs_add_le x (-a))
  rw [← integrableOn_univ, ← Set.union_compl_self (Icc (a - 1) (a + 1))]
  exact hin.union hout

private lemma example1StepDensity_lower_bound {h x : ℝ} (hh : 0 < h)
    (hx_ne1 : x ≠ -example1CritPoint h) (hx_ne2 : x ≠ example1CritPoint h) :
    example1InitDensity x / |1 - 3 * h * x ^ 2| ≤ example1StepDensity h (x - h * x ^ 3) := by
  set c := example1CritPoint h
  have ht1 : ∀ z, 0 ≤ example1InitDensity z / |1 - 3 * h * z ^ 2| := fun z ↦
    div_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 z) (abs_nonneg _)
  rw [example1StepDensity_def]
  rcases lt_trichotomy x (-c) with hlt | rfl | hgt
  · have hy : x - h * x ^ 3 ∈ Ioi (-example1CritVal h) := by
      rw [← example1_image_Iio hh]; exact ⟨x, hlt, rfl⟩
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hy hn), example1Inv₁_left_inv hh hlt]
    split_ifs <;> linarith [ht1 (example1Inv₂ h (x - h * x ^ 3)),
      ht1 (example1Inv₃ h (x - h * x ^ 3))]
  · exact absurd rfl hx_ne1
  · rcases lt_trichotomy x c with hlt2 | rfl | hgt2
    · have hy : x - h * x ^ 3 ∈ Ioo (-example1CritVal h) (example1CritVal h) := by
        rw [← example1_image_Ioo hh]; exact ⟨x, ⟨hgt, hlt2⟩, rfl⟩
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hy hn), example1Inv₂_left_inv hh ⟨hgt, hlt2⟩]
      split_ifs <;> linarith [ht1 (example1Inv₁ h (x - h * x ^ 3)),
        ht1 (example1Inv₃ h (x - h * x ^ 3))]
    · exact absurd rfl hx_ne2
    · have hy : x - h * x ^ 3 ∈ Iio (example1CritVal h) := by
        rw [← example1_image_Ioi hh]; exact ⟨x, hgt2, rfl⟩
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hy hn), example1Inv₃_left_inv hh hgt2]
      split_ifs <;> linarith [ht1 (example1Inv₁ h (x - h * x ^ 3)),
        ht1 (example1Inv₂ h (x - h * x ^ 3))]

private lemma example1StepDensity_upper_bound {h : ℝ} (hh : 0 < h) :
    ∃ C > 0, ∀ {y : ℝ}, y ≠ -example1CritVal h → y ≠ example1CritVal h →
      example1StepDensity h y ≤
        C * ((Real.sqrt |y - example1CritVal h|)⁻¹ + (Real.sqrt |y + example1CritVal h|)⁻¹) := by
  set c := example1CritPoint h
  set v := example1CritVal h
  have hc : 0 < c := example1CritPoint_pos hh
  have hpdf_le : ∀ z : ℝ, example1InitDensity z ≤ 1 := by
    intro z
    rw [example1InitDensity_apply, ProbabilityTheory.gaussianPDFReal_def]
    have hsq1 : 1 ≤ Real.sqrt (2 * Real.pi * (1 : ℝ≥0)) := by
      rw [Real.one_le_sqrt]; norm_num; linarith [Real.two_le_pi]
    have hinv1 : (Real.sqrt (2 * Real.pi * (1 : ℝ≥0)))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hsq1
    have hexp1 : Real.exp (-(z - 0) ^ 2 / (2 * (1 : ℝ≥0))) ≤ 1 :=
      Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg
        (by nlinarith [sq_nonneg (z - 0)]) (by positivity))
    nlinarith [inv_nonneg.2 (Real.sqrt_nonneg (2 * Real.pi * (1 : ℝ≥0))),
      Real.exp_pos (-(z - 0) ^ 2 / (2 * (1 : ℝ≥0)))]
  set K := (Real.sqrt (3 * h * c))⁻¹
  have hK : 0 < K := inv_pos.2 (by positivity)
  refine ⟨3 * K, by positivity, fun {y} hy1 hy2 ↦ ?_⟩
  rw [example1StepDensity_def]
  have hb1 : (if y ∈ Ioi (-v) then
      example1InitDensity (example1Inv₁ h y) / |1 - 3 * h * (example1Inv₁ h y) ^ 2| else 0) ≤
      K * (Real.sqrt |y + v|)⁻¹ := by
    split_ifs with hmem
    · obtain ⟨hz, hTz⟩ := example1Inv₁_mem_and_apply hh hmem
      set z := example1Inv₁ h y
      have hfac := cubic_add_critVal_factor hh z
      rw [hTz] at hfac
      have hcz : |c - z| = c - z := abs_of_pos (by linarith [show z < -c from hz])
      have hz_sub : |z - 2 * c| ≤ 2 * |c - z| := by
        rw [abs_of_neg (by linarith [show z < -c from hz]), hcz]; linarith [show z < -c from hz]
      have h2c : 2 * c ≤ |c - z| := by rw [hcz]; linarith [show z < -c from hz]
      have hd_sq : 3 * h * c * |y + v| ≤ |1 - 3 * h * z ^ 2| ^ 2 := by
        have habs : |y + v| = h * |z + c| ^ 2 * |z - 2 * c| := by
          dsimp only [v, c]
          rw [hfac, abs_mul, abs_mul, abs_neg, abs_of_pos hh, abs_pow]
        have hd_eq : |1 - 3 * h * z ^ 2| = 3 * h * |c - z| * |c + z| := by
          rw [cubic_deriv_factor hh z, abs_mul, abs_mul, abs_of_pos (by positivity)]
        have hcz' : |z + c| = |c + z| := by ring_nf
        have hsq_eq : (3 * h * |c - z| * |z + c|) ^ 2 = 9 * h ^ 2 * |c - z| ^ 2 * |z + c| ^ 2 := by
          ring
        rw [habs, hd_eq, ← hcz', hsq_eq]
        have hmul : 2 * c * |z - 2 * c| ≤ 2 * |c - z| ^ 2 := by
          calc 2 * c * |z - 2 * c| ≤ |c - z| * (2 * |c - z|) :=
                mul_le_mul h2c hz_sub (abs_nonneg _) (abs_nonneg _)
            _ = 2 * |c - z| ^ 2 := by ring
        calc 3 * h * c * (h * |z + c| ^ 2 * |z - 2 * c|)
            ≤ 6 * h * c * (h * |z + c| ^ 2 * |z - 2 * c|) :=
              mul_le_mul_of_nonneg_right
                (by linarith [show 0 < h * c by positivity]) (by positivity)
          _ = 3 * h ^ 2 * |z + c| ^ 2 * (2 * c * |z - 2 * c|) := by ring
          _ ≤ 3 * h ^ 2 * |z + c| ^ 2 * (2 * |c - z| ^ 2) :=
              mul_le_mul_of_nonneg_left hmul (by positivity)
          _ ≤ 9 * h ^ 2 * |c - z| ^ 2 * |z + c| ^ 2 := by
              have : 0 ≤ h ^ 2 * |c - z| ^ 2 * |z + c| ^ 2 := by positivity
              linarith [show 3 * h ^ 2 * |z + c| ^ 2 * (2 * |c - z| ^ 2) =
                6 * (h ^ 2 * |c - z| ^ 2 * |z + c| ^ 2) by ring,
                show 9 * h ^ 2 * |c - z| ^ 2 * |z + c| ^ 2 =
                9 * (h ^ 2 * |c - z| ^ 2 * |z + c| ^ 2) by ring]
      have hd_ge : Real.sqrt (3 * h * c) * Real.sqrt |y + v| ≤ |1 - 3 * h * z ^ 2| := by
        rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_sq (abs_nonneg (1 - 3 * h * z ^ 2))]
        exact Real.sqrt_le_sqrt hd_sq
      have hpos_r : 0 < Real.sqrt (3 * h * c) * Real.sqrt |y + v| :=
        mul_pos (by positivity) (Real.sqrt_pos.2 (abs_pos.2 (by
          intro h0; exact hy1 (eq_neg_of_add_eq_zero_left h0))))
      calc example1InitDensity z / |1 - 3 * h * z ^ 2|
          ≤ 1 / |1 - 3 * h * z ^ 2| := div_le_div_of_nonneg_right (hpdf_le z) (abs_nonneg _)
        _ ≤ 1 / (Real.sqrt (3 * h * c) * Real.sqrt |y + v|) :=
            one_div_le_one_div_of_le hpos_r hd_ge
        _ = K * (Real.sqrt |y + v|)⁻¹ := by dsimp only [K]; rw [one_div, mul_inv]
    · positivity
  have hb2 : (if y ∈ Ioo (-v) v then
      example1InitDensity (example1Inv₂ h y) / |1 - 3 * h * (example1Inv₂ h y) ^ 2| else 0) ≤
      K * ((Real.sqrt |y - v|)⁻¹ + (Real.sqrt |y + v|)⁻¹) := by
    split_ifs with hmem
    · obtain ⟨hz, hTz⟩ := example1Inv₂_mem_and_apply hh hmem
      set z := example1Inv₂ h y
      have hd_eq : |1 - 3 * h * z ^ 2| = 3 * h * |c - z| * |c + z| := by
        rw [cubic_deriv_factor hh z, abs_mul, abs_mul, abs_of_pos (by positivity)]
      have hsq_eq : (3 * h * |c - z| * |c + z|) ^ 2 = 9 * h ^ 2 * |c - z| ^ 2 * |c + z| ^ 2 := by
        ring
      rcases le_total 0 z with hz0 | hz0
      · have hfac := cubic_sub_critVal_factor hh z
        rw [hTz] at hfac
        have hcz1 : |c + z| = c + z := abs_of_pos (by linarith [show -c < z from hz.1])
        have hz_add : |z + 2 * c| ≤ 3 * |c + z| := by
          rw [abs_of_pos (by linarith [show -c < z from hz.1]), hcz1]; linarith
        have hcp : c ≤ |c + z| := by rw [hcz1]; linarith
        have hd_sq : 3 * h * c * |y - v| ≤ |1 - 3 * h * z ^ 2| ^ 2 := by
          have habs : |y - v| = h * |c - z| ^ 2 * |z + 2 * c| := by
            dsimp only [v, c]
            rw [hfac, abs_mul, abs_mul, abs_neg, abs_of_pos hh, abs_pow, abs_sub_comm z]
          rw [habs, hd_eq, hsq_eq]
          have hmul : c * |z + 2 * c| ≤ 3 * |c + z| ^ 2 := by
            calc c * |z + 2 * c| ≤ |c + z| * (3 * |c + z|) :=
                  mul_le_mul hcp hz_add (abs_nonneg _) (abs_nonneg _)
              _ = 3 * |c + z| ^ 2 := by ring
          calc 3 * h * c * (h * |c - z| ^ 2 * |z + 2 * c|)
              = 3 * h ^ 2 * (|c - z| ^ 2 * (c * |z + 2 * c|)) := by ring
            _ ≤ 3 * h ^ 2 * (|c - z| ^ 2 * (3 * |c + z| ^ 2)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hmul (sq_nonneg _)) (by positivity)
            _ = 9 * h ^ 2 * |c - z| ^ 2 * |c + z| ^ 2 := by ring
        have hd_ge : Real.sqrt (3 * h * c) * Real.sqrt |y - v| ≤ |1 - 3 * h * z ^ 2| := by
          rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_sq (abs_nonneg (1 - 3 * h * z ^ 2))]
          exact Real.sqrt_le_sqrt hd_sq
        have hpos_r : 0 < Real.sqrt (3 * h * c) * Real.sqrt |y - v| :=
          mul_pos (by positivity) (Real.sqrt_pos.2 (abs_pos.2 (sub_ne_zero.2 hy2)))
        have hb2a : example1InitDensity z / |1 - 3 * h * z ^ 2| ≤ K * (Real.sqrt |y - v|)⁻¹ := by
          calc example1InitDensity z / |1 - 3 * h * z ^ 2|
              ≤ 1 / |1 - 3 * h * z ^ 2| := div_le_div_of_nonneg_right (hpdf_le z) (abs_nonneg _)
            _ ≤ 1 / (Real.sqrt (3 * h * c) * Real.sqrt |y - v|) :=
                one_div_le_one_div_of_le hpos_r hd_ge
            _ = K * (Real.sqrt |y - v|)⁻¹ := by dsimp only [K]; rw [one_div, mul_inv]
        linarith [show 0 ≤ K * (Real.sqrt |y + v|)⁻¹ by positivity]
      · have hfac := cubic_add_critVal_factor hh z
        rw [hTz] at hfac
        have hcz1 : |c - z| = c - z := abs_of_pos (by linarith [show z < c from hz.2])
        have hz_sub : |z - 2 * c| ≤ 3 * |c - z| := by
          rw [abs_of_neg (by linarith [show z < c from hz.2]), hcz1]; linarith
        have hcp : c ≤ |c - z| := by rw [hcz1]; linarith
        have hd_sq : 3 * h * c * |y + v| ≤ |1 - 3 * h * z ^ 2| ^ 2 := by
          have habs : |y + v| = h * |c + z| ^ 2 * |z - 2 * c| := by
            dsimp only [v, c]
            rw [hfac, abs_mul, abs_mul, abs_neg, abs_of_pos hh, abs_pow, add_comm z]
          rw [habs, hd_eq, hsq_eq]
          have hmul : c * |z - 2 * c| ≤ 3 * |c - z| ^ 2 := by
            calc c * |z - 2 * c| ≤ |c - z| * (3 * |c - z|) :=
                  mul_le_mul hcp hz_sub (abs_nonneg _) (abs_nonneg _)
              _ = 3 * |c - z| ^ 2 := by ring
          calc 3 * h * c * (h * |c + z| ^ 2 * |z - 2 * c|)
              = 3 * h ^ 2 * (|c + z| ^ 2 * (c * |z - 2 * c|)) := by ring
            _ ≤ 3 * h ^ 2 * (|c + z| ^ 2 * (3 * |c - z| ^ 2)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hmul (sq_nonneg _)) (by positivity)
            _ = 9 * h ^ 2 * |c - z| ^ 2 * |c + z| ^ 2 := by ring
        have hd_ge : Real.sqrt (3 * h * c) * Real.sqrt |y + v| ≤ |1 - 3 * h * z ^ 2| := by
          rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_sq (abs_nonneg (1 - 3 * h * z ^ 2))]
          exact Real.sqrt_le_sqrt hd_sq
        have hpos_r : 0 < Real.sqrt (3 * h * c) * Real.sqrt |y + v| :=
          mul_pos (by positivity) (Real.sqrt_pos.2 (abs_pos.2 (by
            intro h0; exact hy1 (eq_neg_of_add_eq_zero_left h0))))
        have hb2b : example1InitDensity z / |1 - 3 * h * z ^ 2| ≤ K * (Real.sqrt |y + v|)⁻¹ := by
          calc example1InitDensity z / |1 - 3 * h * z ^ 2|
              ≤ 1 / |1 - 3 * h * z ^ 2| := div_le_div_of_nonneg_right (hpdf_le z) (abs_nonneg _)
            _ ≤ 1 / (Real.sqrt (3 * h * c) * Real.sqrt |y + v|) :=
                one_div_le_one_div_of_le hpos_r hd_ge
            _ = K * (Real.sqrt |y + v|)⁻¹ := by dsimp only [K]; rw [one_div, mul_inv]
        linarith [show 0 ≤ K * (Real.sqrt |y - v|)⁻¹ by positivity]
    · positivity
  have hb3 : (if y ∈ Iio v then
      example1InitDensity (example1Inv₃ h y) / |1 - 3 * h * (example1Inv₃ h y) ^ 2| else 0) ≤
      K * (Real.sqrt |y - v|)⁻¹ := by
    split_ifs with hmem
    · obtain ⟨hz, hTz⟩ := example1Inv₃_mem_and_apply hh hmem
      set z := example1Inv₃ h y
      have hfac := cubic_sub_critVal_factor hh z
      rw [hTz] at hfac
      have hcz : |c + z| = c + z := abs_of_pos (by linarith [show c < z from hz])
      have hz_add : |z + 2 * c| ≤ 2 * |c + z| := by
        rw [abs_of_pos (by linarith [show c < z from hz]), hcz]; linarith [show c < z from hz]
      have h2c : 2 * c ≤ |c + z| := by rw [hcz]; linarith [show c < z from hz]
      have hd_sq : 3 * h * c * |y - v| ≤ |1 - 3 * h * z ^ 2| ^ 2 := by
        have habs : |y - v| = h * |c - z| ^ 2 * |z + 2 * c| := by
          dsimp only [v, c]
          rw [hfac, abs_mul, abs_mul, abs_neg, abs_of_pos hh, abs_pow, abs_sub_comm z]
        have hd_eq : |1 - 3 * h * z ^ 2| = 3 * h * |c - z| * |c + z| := by
          rw [cubic_deriv_factor hh z, abs_mul, abs_mul, abs_of_pos (by positivity)]
        have hsq_eq : (3 * h * |c - z| * |c + z|) ^ 2 = 9 * h ^ 2 * |c - z| ^ 2 * |c + z| ^ 2 := by
          ring
        rw [habs, hd_eq, hsq_eq]
        have hmul : 2 * c * |z + 2 * c| ≤ 2 * |c + z| ^ 2 := by
          calc 2 * c * |z + 2 * c| ≤ |c + z| * (2 * |c + z|) :=
                mul_le_mul h2c hz_add (abs_nonneg _) (abs_nonneg _)
            _ = 2 * |c + z| ^ 2 := by ring
        calc 3 * h * c * (h * |c - z| ^ 2 * |z + 2 * c|)
            ≤ 6 * h * c * (h * |c - z| ^ 2 * |z + 2 * c|) :=
              mul_le_mul_of_nonneg_right
                (by linarith [show 0 < h * c by positivity]) (by positivity)
          _ = 3 * h ^ 2 * |c - z| ^ 2 * (2 * c * |z + 2 * c|) := by ring
          _ ≤ 3 * h ^ 2 * |c - z| ^ 2 * (2 * |c + z| ^ 2) :=
              mul_le_mul_of_nonneg_left hmul (by positivity)
          _ ≤ 9 * h ^ 2 * |c - z| ^ 2 * |c + z| ^ 2 := by
              have : 0 ≤ h ^ 2 * |c - z| ^ 2 * |c + z| ^ 2 := by positivity
              linarith [show 3 * h ^ 2 * |c - z| ^ 2 * (2 * |c + z| ^ 2) =
                6 * (h ^ 2 * |c - z| ^ 2 * |c + z| ^ 2) by ring,
                show 9 * h ^ 2 * |c - z| ^ 2 * |c + z| ^ 2 =
                9 * (h ^ 2 * |c - z| ^ 2 * |c + z| ^ 2) by ring]
      have hd_ge : Real.sqrt (3 * h * c) * Real.sqrt |y - v| ≤ |1 - 3 * h * z ^ 2| := by
        rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_sq (abs_nonneg (1 - 3 * h * z ^ 2))]
        exact Real.sqrt_le_sqrt hd_sq
      have hpos_r : 0 < Real.sqrt (3 * h * c) * Real.sqrt |y - v| :=
        mul_pos (by positivity) (Real.sqrt_pos.2 (abs_pos.2 (sub_ne_zero.2 hy2)))
      calc example1InitDensity z / |1 - 3 * h * z ^ 2|
          ≤ 1 / |1 - 3 * h * z ^ 2| := div_le_div_of_nonneg_right (hpdf_le z) (abs_nonneg _)
        _ ≤ 1 / (Real.sqrt (3 * h * c) * Real.sqrt |y - v|) :=
            one_div_le_one_div_of_le hpos_r hd_ge
        _ = K * (Real.sqrt |y - v|)⁻¹ := by dsimp only [K]; rw [one_div, mul_inv]
    · positivity
  simp only [v] at hb1 hb2 hb3 ⊢
  have hnn1 : 0 ≤ K * (Real.sqrt |y - example1CritVal h|)⁻¹ := by positivity
  have hnn2 : 0 ≤ K * (Real.sqrt |y + example1CritVal h|)⁻¹ := by positivity
  calc _ ≤ K * (Real.sqrt |y + example1CritVal h|)⁻¹ +
        K * ((Real.sqrt |y - example1CritVal h|)⁻¹ + (Real.sqrt |y + example1CritVal h|)⁻¹) +
        K * (Real.sqrt |y - example1CritVal h|)⁻¹ := add_le_add (add_le_add hb1 hb2) hb3
    _ ≤ 3 * K * ((Real.sqrt |y - example1CritVal h|)⁻¹ +
        (Real.sqrt |y + example1CritVal h|)⁻¹) := by linarith

/-- Finiteness of the KL energy `klEnergy example1TargetPotential ρ₁ < ⊤` after one
Forward-Euler step from the standard Gaussian. -/
theorem klEnergy_example1Step_ne_top {h : ℝ} (hh : 0 < h)
    {ρ₁ : TauCeti.WassersteinSpace 2 ℝ}
    (hρ₁ : (ρ₁ : Measure ℝ) =
      forwardEulerPushforward h example1TargetPotential example1InitPotential
        (ProbabilityTheory.gaussianReal 0 1)) :
    klEnergy example1TargetPotential ρ₁ ≠ ⊤ := by
  set U := example1TargetPotential
  set ρ₀ := ProbabilityTheory.gaussianReal 0 1
  set μ : Measure ℝ := ((ρ₁ : ProbabilityMeasure ℝ) : Measure ℝ)
  set γ : Measure ℝ := gibbsMeasure U
  have hU_int := integrable_exp_neg_example1TargetPotential
  have hρ₁_dens : μ = volume.withDensity (fun y ↦ ENNReal.ofReal (example1StepDensity h y)) :=
    hρ₁.trans (example1Step_measure_eq_withDensity hh)
  have hμ_ac_vol : μ ≪ volume := by
    rw [hρ₁_dens]; exact withDensity_absolutelyContinuous _ _
  have hμ_ac_γ : μ ≪ γ := hμ_ac_vol.trans (absolutelyContinuous_tilted hU_int)
  have hllr_μ_vol : llr μ volume =ᵐ[μ] fun y ↦ Real.log (example1StepDensity h y) := by
    have hrn : μ.rnDeriv volume =ᵐ[volume]
        fun y ↦ ENNReal.ofReal (example1StepDensity h y) := by
      rw [hρ₁_dens]
      exact Measure.rnDeriv_withDensity volume (measurable_example1StepDensity h).ennreal_ofReal
    filter_upwards [hμ_ac_vol hrn] with y hy
    rw [llr, hy, ENNReal.toReal_ofReal (example1StepDensity_nonneg h y)]
  have hllr_μ_γ : llr μ γ =ᵐ[μ] fun y ↦
      Real.log (example1StepDensity h y) + U y + Real.log (∫ x : ℝ, Real.exp (-U x)) := by
    filter_upwards [llr_tilted_right hμ_ac_vol hU_int, hllr_μ_vol] with y hy1 hy2
    dsimp only [γ, gibbsMeasure_def]
    rw [hy1, hy2]
    ring
  set T : ℝ → ℝ := fun x ↦ x - h * x ^ 3
  have hμ_map : μ = ρ₀.map T := by
    rw [hρ₁, forwardEulerPushforward_def]
    congr 1
    exact funext (forwardEulerStepMap_example1 h)
  have hU_comp_int : Integrable (fun x : ℝ ↦ U (T x) + Real.log (∫ x : ℝ, Real.exp (-U x))) ρ₀ := by
    have h12 : Integrable (fun x : ℝ ↦ ‖x‖ ^ (12 : ℝ)) ρ₀ :=
      (ProbabilityTheory.memLp_id_gaussianReal 12).integrable_norm_rpow
        (by norm_num) (by norm_num)
    set B : ℝ := (1 + h) ^ 4 * (1 + |example1NormalizingConst| +
      |Real.log (∫ x : ℝ, Real.exp (-U x))| + 1)
    refine ((h12.add (integrable_const 1)).const_mul B).mono'
      (by unfold U T example1TargetPotential; fun_prop) (Eventually.of_forall fun x ↦ ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs]
    have hx_le : |x| ≤ max 1 |x| := le_max_right 1 |x|
    have h1_le : 1 ≤ max 1 |x| := le_max_left 1 |x|
    set M := max 1 |x|
    have hM_nn : 0 ≤ M := by positivity
    have hT_le : |T x| ≤ (1 + h) * M ^ 3 := by
      have h1 : |x - h * x ^ 3| ≤ |x| + h * |x| ^ 3 := by
        calc |x - h * x ^ 3| = |x + -(h * x ^ 3)| := by ring_nf
          _ ≤ |x| + |-(h * x ^ 3)| := abs_add_le x (-(h * x ^ 3))
          _ = |x| + h * |x| ^ 3 := by rw [abs_neg, abs_mul, abs_of_pos hh, abs_pow]
      have h2 : |x| ≤ M ^ 3 := by nlinarith [sq_nonneg M]
      have h3 : |x| ^ 3 ≤ M ^ 3 := pow_le_pow_left₀ (abs_nonneg x) hx_le 3
      nlinarith
    have hM12 : M ^ 12 ≤ |x| ^ (12 : ℝ) + 1 := by
      dsimp only [M]
      rcases le_total |x| 1 with hx1 | hx1
      · rw [max_eq_left hx1]; norm_num
      · rw [max_eq_right hx1, ← Real.rpow_natCast]; norm_num
    have hUT : |U (T x) + Real.log (∫ x : ℝ, Real.exp (-U x))| ≤
        (1 + h) ^ 4 * (1 + |example1NormalizingConst| +
          |Real.log (∫ x : ℝ, Real.exp (-U x))| + 1) * M ^ 12 := by
      have hT2 : |T x| ^ 2 ≤ (1 + h) ^ 4 * M ^ 12 := by
        have hsq : |T x| ^ 2 ≤ ((1 + h) * M ^ 3) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hT_le 2
        have h1h : (1 + h) ^ 2 ≤ (1 + h) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
        have hM6 : M ^ 6 ≤ M ^ 12 := pow_le_pow_right₀ h1_le (by norm_num)
        have hring : ((1 + h) * M ^ 3) ^ 2 = (1 + h) ^ 2 * M ^ 6 := by ring
        calc |T x| ^ 2 ≤ (1 + h) ^ 2 * M ^ 6 := by linarith
          _ ≤ (1 + h) ^ 4 * M ^ 12 := mul_le_mul h1h hM6 (by positivity) (by positivity)
      have hT4 : |T x| ^ 4 ≤ (1 + h) ^ 4 * M ^ 12 := by
        have hq : |T x| ^ 4 ≤ ((1 + h) * M ^ 3) ^ 4 := pow_le_pow_left₀ (abs_nonneg _) hT_le 4
        have hring : ((1 + h) * M ^ 3) ^ 4 = (1 + h) ^ 4 * M ^ 12 := by ring
        linarith
      have h1M : 1 ≤ (1 + h) ^ 4 * M ^ 12 :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (one_le_pow₀ h1_le)
      have htri : |U (T x) + Real.log (∫ x : ℝ, Real.exp (-U x))| ≤
          |T x| ^ 2 / 2 + |T x| ^ 4 / 4 + |example1NormalizingConst| +
            |Real.log (∫ x : ℝ, Real.exp (-U x))| := by
        have h1 := abs_add_le (U (T x)) (Real.log (∫ x : ℝ, Real.exp (-U x)))
        have h2 : |U (T x)| ≤ |T x| ^ 2 / 2 + |T x| ^ 4 / 4 + |example1NormalizingConst| := by
          rw [show U (T x) = T x ^ 2 / 2 + T x ^ 4 / 4 + example1NormalizingConst from rfl]
          have h2a := abs_add_le (T x ^ 2 / 2 + T x ^ 4 / 4) example1NormalizingConst
          have h2b := abs_add_le (T x ^ 2 / 2) (T x ^ 4 / 4)
          rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h2b
          linarith
        linarith
      have hnonneg_c : 0 ≤ |example1NormalizingConst| + |Real.log (∫ x : ℝ, Real.exp (-U x))| := by
        positivity
      nlinarith
    dsimp only [B] at hUT ⊢
    nlinarith [show 0 ≤ (1 + h) ^ 4 * (1 + |example1NormalizingConst| +
      |Real.log (∫ x : ℝ, Real.exp (-U x))| + 1) by positivity]
  have hlog_comp_int : Integrable (fun x : ℝ ↦ Real.log (example1StepDensity h (T x))) ρ₀ := by
    set c := example1CritPoint h
    set v := example1CritVal h
    have hc : 0 < c := example1CritPoint_pos hh
    have hρ₀_ac : ρ₀ ≪ volume := ProbabilityTheory.gaussianReal_absolutelyContinuous 0 one_ne_zero
    have hae_ne : ∀ᵐ x ∂ρ₀, x ≠ -c ∧ x ≠ c ∧ x ≠ -2 * c ∧ x ≠ 2 * c := by
      refine hρ₀_ac ?_
      have hnull : volume ({ -c, c, -2 * c, 2 * c } : Set ℝ) = 0 :=
        (Set.toFinite _).measure_zero volume
      refine measure_mono_null (fun x hx ↦ ?_) hnull
      simp only [mem_compl_iff, mem_ofPred_eq, not_and_or, not_ne_iff] at hx
      simp only [mem_insert_iff, mem_singleton_iff]
      rcases hx with rfl | rfl | rfl | rfl <;> simp
    obtain ⟨C, hC_pos, hC_ub⟩ := example1StepDensity_upper_bound hh
    set K₁ : ℝ := abs (Real.log (Real.sqrt (2 * Real.pi))) + abs (Real.log (3 * h)) +
      abs (Real.log C) + Real.log 2 + abs (Real.log h) + 2
    have hdom_int : Integrable (fun x : ℝ ↦ K₁ + x ^ 2 + 2 * abs (Real.log |x - c|) +
        2 * abs (Real.log |x + c|) + abs (Real.log |x - 2 * c|) +
        abs (Real.log |x + 2 * c|)) ρ₀ := by
      have hx2 : Integrable (fun x : ℝ ↦ x ^ 2) ρ₀ := by
        simpa [Real.norm_eq_abs] using
          (ProbabilityTheory.memLp_id_gaussianReal 2).integrable_norm_rpow
            (by norm_num) (by norm_num)
      have hl1 := (integrable_log_abs_sub_gaussianReal c).norm.const_mul 2
      have hl2 : Integrable (fun x : ℝ ↦ 2 * abs (Real.log |x + c|)) ρ₀ := by
        simpa [sub_neg_eq_add] using
          (integrable_log_abs_sub_gaussianReal (-c)).norm.const_mul 2
      have hl3 := (integrable_log_abs_sub_gaussianReal (2 * c)).norm
      have hl4 : Integrable (fun x : ℝ ↦ abs (Real.log |x + 2 * c|)) ρ₀ := by
        simpa [sub_neg_eq_add] using (integrable_log_abs_sub_gaussianReal (-(2 * c))).norm
      exact (((((integrable_const K₁).add hx2).add hl1).add hl2).add hl3).add hl4
    refine hdom_int.mono'
      ((Real.measurable_log.comp ((measurable_example1StepDensity h).comp
        (by fun_prop : Continuous T).measurable)).aestronglyMeasurable) ?_
    filter_upwards [hae_ne] with x ⟨hx1, hx2, hx3, hx4⟩
    rw [Real.norm_eq_abs, abs_le]
    have hlow := example1StepDensity_lower_bound hh hx1 hx2
    have hp0_pos : 0 < example1InitDensity x :=
      ProbabilityTheory.gaussianPDFReal_pos 0 1 x one_ne_zero
    have hd_pos : 0 < |1 - 3 * h * x ^ 2| := by
      rw [abs_pos, cubic_deriv_factor hh x]
      exact mul_ne_zero (mul_ne_zero (by positivity) (sub_ne_zero.2 hx2.symm))
        (by intro h0; apply hx1; linarith)
    have hlow_pos : 0 < example1InitDensity x / |1 - 3 * h * x ^ 2| := div_pos hp0_pos hd_pos
    have hlog_low : Real.log (example1InitDensity x) - Real.log |1 - 3 * h * x ^ 2| ≤
        Real.log (example1StepDensity h (T x)) := by
      rw [← Real.log_div hp0_pos.ne' hd_pos.ne']
      exact Real.log_le_log hlow_pos hlow
    have hlog_p0 : Real.log (example1InitDensity x) =
        -Real.log (Real.sqrt (2 * Real.pi)) - x ^ 2 / 2 := by
      rw [example1InitDensity_apply, ProbabilityTheory.gaussianPDFReal_def,
        Real.log_mul (inv_ne_zero (Real.sqrt_ne_zero'.2 (by positivity)))
          (Real.exp_ne_zero _), Real.log_inv, Real.log_exp]
      simp only [NNReal.coe_one, mul_one, sub_zero]
      ring
    have hlog_d : Real.log |1 - 3 * h * x ^ 2| =
        Real.log (3 * h) + Real.log |x - c| + Real.log |x + c| := by
      rw [cubic_deriv_factor hh x, abs_mul, abs_mul, abs_of_pos (by positivity),
        abs_sub_comm c x, add_comm c x,
        Real.log_mul (mul_ne_zero (by positivity) (abs_ne_zero.2 (sub_ne_zero.2 hx2)))
          (abs_ne_zero.2 (by intro h0; apply hx1; linarith)),
        Real.log_mul (by positivity) (abs_ne_zero.2 (sub_ne_zero.2 hx2))]
    have hy_ne1 : T x ≠ -v := by
      intro h0
      have hfac := cubic_add_critVal_factor hh x
      rw [show x - h * x ^ 3 = T x from rfl, h0, neg_add_cancel] at hfac
      rcases mul_eq_zero.1 hfac.symm with h1 | h2
      · rcases mul_eq_zero.1 h1 with h1a | h1b
        · exact hh.ne' (neg_eq_zero.1 h1a)
        · apply hx1; have hsq0 := sq_eq_zero_iff.1 h1b; linarith
      · apply hx4; linarith
    have hy_ne2 : T x ≠ v := by
      intro h0
      have hfac := cubic_sub_critVal_factor hh x
      rw [show x - h * x ^ 3 = T x from rfl, h0, sub_self] at hfac
      rcases mul_eq_zero.1 hfac.symm with h1 | h2
      · rcases mul_eq_zero.1 h1 with h1a | h1b
        · exact hh.ne' (neg_eq_zero.1 h1a)
        · apply hx2; have hsq0 := sq_eq_zero_iff.1 h1b; linarith
      · apply hx3; linarith
    have hstep_pos : 0 < example1StepDensity h (T x) := lt_of_lt_of_le hlow_pos hlow
    have hup := hC_ub hy_ne1 hy_ne2
    set a := (Real.sqrt |T x - v|)⁻¹
    set b := (Real.sqrt |T x + v|)⁻¹
    have ha_pos : 0 < a := inv_pos.2 (Real.sqrt_pos.2 (abs_pos.2 (sub_ne_zero.2 hy_ne2)))
    have hb_pos : 0 < b := inv_pos.2 (Real.sqrt_pos.2 (abs_pos.2 (by
      intro h0; exact hy_ne1 (eq_neg_of_add_eq_zero_left h0))))
    have hab_le : a + b ≤ 2 * max a b := by
      rcases le_total a b with hle | hle
      · rw [max_eq_right hle]; linarith
      · rw [max_eq_left hle]; linarith
    have hlog_up : Real.log (example1StepDensity h (T x)) ≤
        Real.log C + Real.log 2 + abs (Real.log a) + abs (Real.log b) := by
      have h1 := Real.log_le_log hstep_pos hup
      rw [Real.log_mul hC_pos.ne' (add_pos ha_pos hb_pos).ne'] at h1
      have h2 := Real.log_le_log (add_pos ha_pos hb_pos) hab_le
      rw [Real.log_mul (by norm_num) (lt_max_of_lt_left ha_pos).ne'] at h2
      have hmax : Real.log (max a b) ≤ abs (Real.log a) + abs (Real.log b) := by
        rcases le_total a b with hle | hle
        · rw [max_eq_right hle]; linarith [le_abs_self (Real.log b), abs_nonneg (Real.log a)]
        · rw [max_eq_left hle]; linarith [le_abs_self (Real.log a), abs_nonneg (Real.log b)]
      linarith
    have hloga : abs (Real.log a) ≤ (1 / 2) * (abs (Real.log h) + 2 * abs (Real.log |x - c|) +
        abs (Real.log |x + 2 * c|)) := by
      have h1 : Real.log a = -(1 / 2) * Real.log |T x - v| := by
        dsimp only [a]; rw [Real.log_inv, Real.log_sqrt (abs_nonneg _)]; ring
      have hfac := cubic_sub_critVal_factor hh x
      have h2 : Real.log |T x - v| = Real.log h + 2 * Real.log |x - c| + Real.log |x + 2 * c| := by
        rw [show T x - v = (x - h * x ^ 3) - example1CritVal h from rfl, hfac,
          abs_mul, abs_mul, abs_neg, abs_of_pos hh, abs_pow,
          Real.log_mul (mul_ne_zero hh.ne' (pow_ne_zero 2 (abs_ne_zero.2 (sub_ne_zero.2 hx2))))
            (abs_ne_zero.2 (by intro h0; apply hx3; linarith)),
          Real.log_mul hh.ne' (pow_ne_zero 2 (abs_ne_zero.2 (sub_ne_zero.2 hx2))),
          Real.log_pow]
        ring
      rw [h1, h2, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have htri1 := abs_add_le (Real.log h + 2 * Real.log |x - c|) (Real.log |x + 2 * c|)
      have htri2 := abs_add_le (Real.log h) (2 * Real.log |x - c|)
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri2
      linarith
    have hlogb : abs (Real.log b) ≤ (1 / 2) * (abs (Real.log h) + 2 * abs (Real.log |x + c|) +
        abs (Real.log |x - 2 * c|)) := by
      have h1 : Real.log b = -(1 / 2) * Real.log |T x + v| := by
        dsimp only [b]; rw [Real.log_inv, Real.log_sqrt (abs_nonneg _)]; ring
      have hfac := cubic_add_critVal_factor hh x
      have h2 : Real.log |T x + v| = Real.log h + 2 * Real.log |x + c| + Real.log |x - 2 * c| := by
        rw [show T x + v = (x - h * x ^ 3) + example1CritVal h from rfl, hfac,
          abs_mul, abs_mul, abs_neg, abs_of_pos hh, abs_pow,
          Real.log_mul (mul_ne_zero hh.ne' (pow_ne_zero 2 (abs_ne_zero.2
              (by intro h0; apply hx1; linarith))))
            (abs_ne_zero.2 (sub_ne_zero.2 hx4)),
          Real.log_mul hh.ne' (pow_ne_zero 2 (abs_ne_zero.2
            (by intro h0; apply hx1; linarith))),
          Real.log_pow]
        ring
      rw [h1, h2, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have htri1 := abs_add_le (Real.log h + 2 * Real.log |x + c|) (Real.log |x - 2 * c|)
      have htri2 := abs_add_le (Real.log h) (2 * Real.log |x + c|)
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri2
      linarith
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hx2_half : x ^ 2 / 2 ≤ x ^ 2 := by nlinarith [sq_nonneg x]
    refine ⟨?_, ?_⟩
    · dsimp only [K₁]
      linarith [le_abs_self (Real.log (Real.sqrt (2 * Real.pi))),
        le_abs_self (Real.log (3 * h)), le_abs_self (Real.log |x - c|),
        le_abs_self (Real.log |x + c|), sq_nonneg x,
        abs_nonneg (Real.log C), abs_nonneg (Real.log h),
        abs_nonneg (Real.log |x - c|), abs_nonneg (Real.log |x + c|),
        abs_nonneg (Real.log |x - 2 * c|), abs_nonneg (Real.log |x + 2 * c|)]
    · dsimp only [K₁]
      linarith [le_abs_self (Real.log C),
        abs_nonneg (Real.log (Real.sqrt (2 * Real.pi))),
        abs_nonneg (Real.log (3 * h)), sq_nonneg x,
        abs_nonneg (Real.log |x - c|), abs_nonneg (Real.log |x + c|),
        abs_nonneg (Real.log |x - 2 * c|), abs_nonneg (Real.log |x + 2 * c|)]
  have hllr_γ_int : Integrable (llr μ γ) μ := by
    refine Integrable.congr ?_ hllr_μ_γ.symm
    have hsum_int : Integrable (fun y : ℝ ↦
        Real.log (example1StepDensity h y) + (U y + Real.log (∫ x : ℝ, Real.exp (-U x)))) μ := by
      rw [hμ_map]
      refine (integrable_map_measure ?_ (by fun_prop : Continuous T).measurable.aemeasurable).2
        (hlog_comp_int.add hU_comp_int)
      exact ((Real.measurable_log.comp (measurable_example1StepDensity h)).add
        ((by unfold U example1TargetPotential; fun_prop : Continuous U).measurable.add
          measurable_const)).aestronglyMeasurable
    refine hsum_int.congr (Eventually.of_forall fun y ↦ ?_)
    ring
  have hkl_ne_top : InformationTheory.klDiv μ γ ≠ (∞ : ℝ≥0∞) :=
    InformationTheory.klDiv_ne_top_iff.2 ⟨hμ_ac_γ, hllr_γ_int⟩
  intro htop
  apply hkl_ne_top
  simp only [klEnergy_def] at htop
  exact EReal.coe_ennreal_eq_top_iff.1 htop

/-- **Proposition 1 (`arXiv:2406.08209v1`, Section 3.1)**: starting from the standard normal
distribution `ρ_0 = N(0, 1)`, for every step size `h > 0`, the one-step Forward-Euler measure
`ρ_1 = T_♯ ρ_0` has explicit three-branch Lebesgue density `p_1 = example1StepDensity h`,
which blows up as `y → ((2 / 3) √(1 / (3h)))⁻` and is therefore discontinuous and outside
`W^{1,1}_{loc}(ℝ)`. Consequently `ρ_1 ∉ D(|∂F|)` (`descendingSlope (klEnergy U) ρ_1 = ⊤`) and
`wassersteinSubdifferential (klEnergy U) ρ_1 = ∅`. -/
theorem example1_proposition1 {h : ℝ} (hh : 0 < h)
    {ρ₁ : TauCeti.WassersteinSpace 2 ℝ}
    (hρ₁ : (ρ₁ : Measure ℝ) =
      forwardEulerPushforward h example1TargetPotential example1InitPotential
        (ProbabilityTheory.gaussianReal 0 1)) :
    (ρ₁ : Measure ℝ) =
      volume.withDensity (fun y ↦ ENNReal.ofReal (example1StepDensity h y)) ∧
    ¬ ContinuousAt (example1StepDensity h) (example1CritVal h) ∧
    (¬ ∃ g : ℝ → ℝ, TauCeti.HasWeakLineDerivOn volume ⊤ (example1StepDensity h) g 1) ∧
    TauCeti.descendingSlope (klEnergy example1TargetPotential) ρ₁ = ⊤ ∧
    TauCeti.wassersteinSubdifferential (klEnergy example1TargetPotential) ρ₁ = ∅ := by
  have hdens : (ρ₁ : Measure ℝ) =
      volume.withDensity (fun y ↦ ENNReal.ofReal (example1StepDensity h y)) :=
    hρ₁.trans (example1Step_measure_eq_withDensity hh)
  have hnot_cont : ¬ ContinuousAt (example1StepDensity h) (example1CritVal h) :=
    example1StepDensity_not_continuousAt hh
  have hnot_w11 :
      ¬ ∃ g : ℝ → ℝ, TauCeti.HasWeakLineDerivOn volume ⊤ (example1StepDensity h) g 1 :=
    example1StepDensity_not_hasWeakLineDerivOn hh
  have hfin : klEnergy example1TargetPotential ρ₁ ≠ ⊤ :=
    klEnergy_example1Step_ne_top hh hρ₁
  have hslope : TauCeti.descendingSlope (klEnergy example1TargetPotential) ρ₁ = ⊤ :=
    descendingSlope_klEnergy_eq_top_of_not_hasWeakLineDerivOn
      example1TargetPotential_contDiff
      integrable_exp_neg_example1TargetPotential
      (example1StepDensity_nonneg h)
      (measurable_example1StepDensity h)
      hdens
      hfin
      hnot_w11
  have hsubdiff : TauCeti.wassersteinSubdifferential (klEnergy example1TargetPotential) ρ₁ = ∅ :=
    wassersteinSubdifferential_klEnergy_eq_empty_of_not_hasWeakLineDerivOn
      example1TargetPotential_contDiff
      integrable_exp_neg_example1TargetPotential
      (example1StepDensity_nonneg h)
      (measurable_example1StepDensity h)
      hdens
      hnot_w11
  exact ⟨hdens, hnot_cont, hnot_w11, hslope, hsubdiff⟩

end PushforwardAndBlowup

end Papers.arxiv_2406_08209
