module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shi Feng, Nuoya Xiong, Zhijie Zhang, Wei
   Chen, "A Correction of Pseudo Log-Likelihood Method", arXiv:2403.18127 (v1),
   https://arxiv.org/abs/2403.18127. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Papers.arxiv_2403_18127.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Counterexamples to Source Formulas and Proof Steps (`arXiv:2403.18127v1`)

This module formalizes explicit counterexamples on `ℝ` and `EuclideanSpace ℝ (Fin d)` to six
formulas and proof steps in `arXiv:2403.18127v1`:

1. **Lower-tail conversion formula**: Using the literal source formula `rawLowerTailExtend` around
   `xStar2 = -1` for `g = upperTailExtend μ₁ 1` with `μ₁(x) = (2 + 2 * exp (-x))⁻¹` produces a
   negative argument `-g'(-1) / g''(-1) < 0` inside the first logarithm, violates monotonicity
   (`rawLowerTailExtend g (-1) (-2) < rawLowerTailExtend g (-1) (-3)`), and diverges to `+∞`
   as `x → -∞`.
2. **Negative-branch integration limits in `m(x)`**: Using the literal source lower limit `-x` on
   `x < 0` (`rawPaperCumulant`) gives `rawPaperCumulant (fun t ↦ t + 2) x = x ^ 2 / 2 + 2 * |x|`,
   which fails differentiability at `0`, breaks the estimating-equation characterization of global
   maximizers (`θHat = 0` is the unique global maximizer while the estimating-equation root
   `θRoot = (-1)` is not a maximizer), and for `h₂(t) = t - 2` yields a non-convex cumulant
   `x ^ 2 / 2 - 2 * |x|`.
3. **Asymptotic value of the binary counterexample**: For `μ₂(x) = 1 - exp (-x)`, `d = 1`, `t = 1`,
   `x₀ = (1)`, `y₀ = 1`, the pseudo log-likelihood satisfies `H(θ) = 1 - exp (-θ 0) < 1` and
   converges to `1` (not `+∞`) as `θ 0 → +∞`, while still admitting no global maximizer.
4. **Second-derivative comparison after upper-tail conversion**: For `μ₁(x) = (2 + 2 * exp (-x))⁻¹`
   and `xStar = 1`, at `x = 2 > 1` one has `g''(1) < g''(2) < 0`, opposite to `g''(x) < g''(x*)`.
5. **Coordinatewise `-∞` limits on `ℝ²`**: The concave function
   `concaveNoMaxObj θ = - (θ 0 - θ 1) ^ 2 - exp (θ 0 + θ 1)` diverges to `-∞` along every
   coordinate line as `t → ±∞`, yet has no global maximizer on `ℝ²` (tending to `0` along the
   diagonal as `s → -∞` while remaining strictly negative everywhere).
6. **Non-decreasing vs. strictly increasing `μ`**: A smooth monotone non-decreasing bounded link
   `flatTailLink` can satisfy `0 < linkBallInfDeriv 2 flatTailLink 0` and uniform derivative bounds
   while vanishing identically in its second derivative on `[2, ∞)`, so no `xStar ≥ U + d` with
   `flatTailLink''(xStar) < 0` exists.
-/

@[expose] public section

open Filter InnerProductSpace MeasureTheory Set
open scoped Topology ContDiff

namespace Papers.arxiv_2403_18127

/-! ### Helper calculus lemmas for `μ₁(x) = (2 + 2 * exp (-x))⁻¹` -/

private noncomputable def logisticHalf (x : ℝ) : ℝ :=
  (2 + 2 * Real.exp (-x))⁻¹

private theorem logisticHalf_denom_pos (x : ℝ) : 0 < 2 + 2 * Real.exp (-x) := by
  positivity

private theorem logisticHalf_hasDerivAt (x : ℝ) :
    HasDerivAt logisticHalf (2 * Real.exp (-x) / (2 + 2 * Real.exp (-x)) ^ 2) x := by
  have hden : HasDerivAt (fun t : ℝ ↦ 2 + 2 * Real.exp (-t)) (- (2 * Real.exp (-x))) x := by
    convert ((hasDerivAt_neg x).exp.const_mul 2).const_add 2 using 1
    ring
  have hinv := hden.inv (logisticHalf_denom_pos x).ne'
  convert hinv using 1
  · ext t
    rw [logisticHalf]
    rfl
  · ring

private theorem deriv_logisticHalf_eq (x : ℝ) :
    deriv logisticHalf x = 2 * Real.exp (-x) / (2 + 2 * Real.exp (-x)) ^ 2 :=
  (logisticHalf_hasDerivAt x).deriv

private theorem deriv_logisticHalf_pos (x : ℝ) : 0 < deriv logisticHalf x := by
  rw [deriv_logisticHalf_eq]
  positivity

private theorem deriv_logisticHalf_hasDerivAt (x : ℝ) :
    HasDerivAt (deriv logisticHalf)
      (2 * Real.exp (-x) * (2 * Real.exp (-x) - 2) / (2 + 2 * Real.exp (-x)) ^ 3) x := by
  have heq : deriv logisticHalf =
      fun t : ℝ ↦ 2 * Real.exp (-t) / (2 + 2 * Real.exp (-t)) ^ 2 :=
    funext deriv_logisticHalf_eq
  rw [heq]
  have hnum : HasDerivAt (fun t : ℝ ↦ 2 * Real.exp (-t)) (- (2 * Real.exp (-x))) x := by
    convert (hasDerivAt_neg x).exp.const_mul 2 using 1
    ring
  have hbase : HasDerivAt (fun t : ℝ ↦ 2 + 2 * Real.exp (-t)) (- (2 * Real.exp (-x))) x := by
    convert hnum.const_add 2 using 1
  have hden : HasDerivAt (fun t : ℝ ↦ (2 + 2 * Real.exp (-t)) ^ 2)
      (2 * (2 + 2 * Real.exp (-x)) ^ 1 * (- (2 * Real.exp (-x)))) x :=
    hbase.pow 2
  have hdiv := hnum.div hden (pow_ne_zero 2 (logisticHalf_denom_pos x).ne')
  convert hdiv using 1
  have hpos : 2 + 2 * Real.exp (-x) ≠ 0 := (logisticHalf_denom_pos x).ne'
  field_simp
  ring

private theorem secondDeriv_logisticHalf_eq (x : ℝ) :
    deriv (deriv logisticHalf) x =
      2 * Real.exp (-x) * (2 * Real.exp (-x) - 2) / (2 + 2 * Real.exp (-x)) ^ 3 :=
  (deriv_logisticHalf_hasDerivAt x).deriv

private theorem secondDeriv_logisticHalf_one_neg :
    deriv (deriv logisticHalf) 1 < 0 := by
  rw [secondDeriv_logisticHalf_eq]
  have hexp1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have hinv : Real.exp (-1) < 1 := by
    rw [Real.exp_neg]
    exact inv_lt_one_of_one_lt₀ hexp1
  have hnum : 2 * Real.exp (-1) * (2 * Real.exp (-1) - 2) < 0 := by
    have h1 : 0 < 2 * Real.exp (-1) := by positivity
    have h2 : 2 * Real.exp (-1) - 2 < 0 := by linarith
    exact mul_neg_of_pos_of_neg h1 h2
  have hden : 0 < (2 + 2 * Real.exp (-1)) ^ 3 := by positivity
  exact div_neg_of_neg_of_pos hnum hden

private theorem secondDeriv_logisticHalf_neg_one_pos :
    0 < deriv (deriv logisticHalf) (-1) := by
  rw [secondDeriv_logisticHalf_eq]
  have hexp1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have hnum : 0 < 2 * Real.exp (- -1) * (2 * Real.exp (- -1) - 2) := by
    rw [neg_neg]
    have h1 : 0 < 2 * Real.exp 1 := by positivity
    have h2 : 0 < 2 * Real.exp 1 - 2 := by linarith
    exact mul_pos h1 h2
  have hden : 0 < (2 + 2 * Real.exp (- -1)) ^ 3 := by positivity
  exact div_pos hnum hden

/-! ### Erratum 1: Literal lower-bounded conversion formula for `x < x**` -/

/-- Literal lower-tail conversion formula from the source paper around `xStar2` (containing sign
errors in the logarithmic coefficients and arguments). -/
noncomputable def rawLowerTailExtend (g : ℝ → ℝ) (xStar2 x : ℝ) : ℝ :=
  if xStar2 ≤ x then g x
  else
    g xStar2 -
      (deriv g xStar2 ^ 2 / deriv (deriv g) xStar2) *
        Real.log (- deriv g xStar2 / deriv (deriv g) xStar2) +
      (deriv g xStar2 ^ 2 / deriv (deriv g) xStar2) *
        Real.log (-x + xStar2 + deriv g xStar2 / deriv (deriv g) xStar2)

/-- Definitional equality for `rawLowerTailExtend`. -/
theorem rawLowerTailExtend_def (g : ℝ → ℝ) (xStar2 x : ℝ) :
    rawLowerTailExtend g xStar2 x =
      if xStar2 ≤ x then g x
      else
        g xStar2 -
          (deriv g xStar2 ^ 2 / deriv (deriv g) xStar2) *
            Real.log (- deriv g xStar2 / deriv (deriv g) xStar2) +
          (deriv g xStar2 ^ 2 / deriv (deriv g) xStar2) *
            Real.log (-x + xStar2 + deriv g xStar2 / deriv (deriv g) xStar2) :=
  rfl

/-- On `xStar2 ≤ x`, `rawLowerTailExtend g xStar2 x = g x`. -/
@[simp, grind =]
theorem rawLowerTailExtend_of_le (g : ℝ → ℝ) {xStar2 x : ℝ} (hx : xStar2 ≤ x) :
    rawLowerTailExtend g xStar2 x = g x := by
  rw [rawLowerTailExtend_def]
  split_ifs
  rfl

/-- Closed-form expression for `rawLowerTailExtend g xStar2 x` when `x < xStar2`. -/
theorem rawLowerTailExtend_of_lt (g : ℝ → ℝ) {xStar2 x : ℝ} (hx : x < xStar2) :
    rawLowerTailExtend g xStar2 x =
      g xStar2 -
        (deriv g xStar2 ^ 2 / deriv (deriv g) xStar2) *
          Real.log (- deriv g xStar2 / deriv (deriv g) xStar2) +
        (deriv g xStar2 ^ 2 / deriv (deriv g) xStar2) *
          Real.log (-x + xStar2 + deriv g xStar2 / deriv (deriv g) xStar2) := by
  rw [rawLowerTailExtend_def]
  split_ifs with h
  · exact (not_le_of_gt hx h).elim
  · rfl

private theorem upperTailExtend_logisticHalf_eventuallyEq :
    upperTailExtend logisticHalf 1 =ᶠ[𝓝 (-1)] logisticHalf := by
  refine mem_of_superset (Iio_mem_nhds (by norm_num : (-1 : ℝ) < 1)) fun x hx ↦ ?_
  exact upperTailExtend_of_le logisticHalf hx.le

private theorem deriv_upperTailExtend_logisticHalf_neg_one :
    deriv (upperTailExtend logisticHalf 1) (-1) = deriv logisticHalf (-1) :=
  upperTailExtend_logisticHalf_eventuallyEq.deriv_eq

private theorem secondDeriv_upperTailExtend_logisticHalf_neg_one :
    deriv (deriv (upperTailExtend logisticHalf 1)) (-1) =
      deriv (deriv logisticHalf) (-1) := by
  have hderiv : deriv (upperTailExtend logisticHalf 1) =ᶠ[𝓝 (-1)] deriv logisticHalf := by
    refine mem_of_superset (Iio_mem_nhds (by norm_num : (-1 : ℝ) < 1)) fun x hx ↦ ?_
    have hev : upperTailExtend logisticHalf 1 =ᶠ[𝓝 x] logisticHalf :=
      mem_of_superset (Iio_mem_nhds hx) fun y hy ↦ upperTailExtend_of_le logisticHalf hy.le
    exact hev.deriv_eq
  exact hderiv.deriv_eq

/-- For `g = upperTailExtend (fun x ↦ (2 + 2 * exp (-x))⁻¹) 1` and `xStar2 = -1`, the argument
`-g'(-1) / g''(-1)` of the first logarithm in `rawLowerTailExtend` is strictly negative. -/
theorem erratum1_neg_log_arg :
    - deriv (upperTailExtend (fun x : ℝ ↦ (2 + 2 * Real.exp (-x))⁻¹) 1) (-1) /
      deriv (deriv (upperTailExtend (fun x : ℝ ↦ (2 + 2 * Real.exp (-x))⁻¹) 1)) (-1) < 0 := by
  change - deriv (upperTailExtend logisticHalf 1) (-1) /
    deriv (deriv (upperTailExtend logisticHalf 1)) (-1) < 0
  rw [deriv_upperTailExtend_logisticHalf_neg_one,
    secondDeriv_upperTailExtend_logisticHalf_neg_one]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (deriv_logisticHalf_pos (-1)))
    secondDeriv_logisticHalf_neg_one_pos

/-- Even under totalized `Real.log`, `rawLowerTailExtend g (-1)` fails monotonicity on
`(-∞, -1)`: its value at `-2` is strictly smaller than its value at `-3`. -/
theorem erratum1_not_monotone :
    rawLowerTailExtend (upperTailExtend (fun x : ℝ ↦ (2 + 2 * Real.exp (-x))⁻¹) 1) (-1) (-2) <
      rawLowerTailExtend
        (upperTailExtend (fun x : ℝ ↦ (2 + 2 * Real.exp (-x))⁻¹) 1) (-1) (-3) := by
  change rawLowerTailExtend (upperTailExtend logisticHalf 1) (-1) (-2) <
    rawLowerTailExtend (upperTailExtend logisticHalf 1) (-1) (-3)
  rw [rawLowerTailExtend_of_lt _ (by norm_num : (-2 : ℝ) < -1),
    rawLowerTailExtend_of_lt _ (by norm_num : (-3 : ℝ) < -1)]
  set g := upperTailExtend logisticHalf 1
  have hg1 : 0 < deriv g (-1) := by
    rw [deriv_upperTailExtend_logisticHalf_neg_one]
    exact deriv_logisticHalf_pos (-1)
  have hg2 : 0 < deriv (deriv g) (-1) := by
    rw [secondDeriv_upperTailExtend_logisticHalf_neg_one]
    exact secondDeriv_logisticHalf_neg_one_pos
  have hc : 0 < deriv g (-1) ^ 2 / deriv (deriv g) (-1) := div_pos (sq_pos_of_pos hg1) hg2
  have hr : 0 < deriv g (-1) / deriv (deriv g) (-1) := div_pos hg1 hg2
  have harg1 : 0 < -(-2 : ℝ) + (-1) + deriv g (-1) / deriv (deriv g) (-1) := by linarith
  have harg_lt :
      -(-2 : ℝ) + (-1) + deriv g (-1) / deriv (deriv g) (-1) <
        -(-3 : ℝ) + (-1) + deriv g (-1) / deriv (deriv g) (-1) := by
    linarith
  have hlog :
      Real.log (-(-2 : ℝ) + (-1) + deriv g (-1) / deriv (deriv g) (-1)) <
        Real.log (-(-3 : ℝ) + (-1) + deriv g (-1) / deriv (deriv g) (-1)) :=
    Real.log_lt_log harg1 harg_lt
  linarith [mul_lt_mul_of_pos_left hlog hc]

/-- As `x → -∞`, `rawLowerTailExtend g (-1) x` diverges to `+∞` rather than `-∞`. -/
theorem erratum1_tendsto_atTop :
    Tendsto
      (rawLowerTailExtend (upperTailExtend (fun x : ℝ ↦ (2 + 2 * Real.exp (-x))⁻¹) 1) (-1))
      atBot atTop := by
  change Tendsto (rawLowerTailExtend (upperTailExtend logisticHalf 1) (-1)) atBot atTop
  set g := upperTailExtend logisticHalf 1
  have hg1 : 0 < deriv g (-1) := by
    rw [deriv_upperTailExtend_logisticHalf_neg_one]
    exact deriv_logisticHalf_pos (-1)
  have hg2 : 0 < deriv (deriv g) (-1) := by
    rw [secondDeriv_upperTailExtend_logisticHalf_neg_one]
    exact secondDeriv_logisticHalf_neg_one_pos
  have hc : 0 < deriv g (-1) ^ 2 / deriv (deriv g) (-1) := div_pos (sq_pos_of_pos hg1) hg2
  set c : ℝ := deriv g (-1) ^ 2 / deriv (deriv g) (-1)
  set r : ℝ := deriv g (-1) / deriv (deriv g) (-1)
  set C₀ : ℝ := g (-1) - c * Real.log (-r)
  have hev :
      (fun x : ℝ ↦ C₀ + c * Real.log (-x + (-1) + r)) =ᶠ[atBot]
        rawLowerTailExtend g (-1) := by
    filter_upwards [Iio_mem_atBot (-1 : ℝ)] with x hx
    rw [rawLowerTailExtend_of_lt g hx]
    dsimp only [C₀, c, r]
    rw [neg_div]
  refine Tendsto.congr' hev ?_
  have harg : Tendsto (fun x : ℝ ↦ -x + ((-1 : ℝ) + r)) atBot atTop :=
    tendsto_neg_atBot_atTop.atTop_add tendsto_const_nhds
  have harg' : Tendsto (fun x : ℝ ↦ -x + (-1 : ℝ) + r) atBot atTop := by
    simpa [add_assoc] using harg
  have hlog : Tendsto (fun x : ℝ ↦ Real.log (-x + (-1 : ℝ) + r)) atBot atTop :=
    Real.tendsto_log_atTop.comp harg'
  exact tendsto_const_nhds.add_atTop (hlog.const_mul_atTop hc)

/-- The link `μ₁(x) = (2 + 2 * exp (-x))⁻¹` is strictly increasing, bounded in `(0, 1/2)`, and
satisfies `0 < linkBallInfDeriv 1 μ₁ 0`. -/
theorem erratum1_link_valid :
    StrictMono (fun x : ℝ ↦ (2 + 2 * Real.exp (-x))⁻¹) ∧
    (∀ x : ℝ, 0 < (2 + 2 * Real.exp (-x))⁻¹ ∧ (2 + 2 * Real.exp (-x))⁻¹ < 1 / 2) ∧
    0 < linkBallInfDeriv 1 (fun x : ℝ ↦ (2 + 2 * Real.exp (-x))⁻¹) 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y hxy
    have hexp : Real.exp (-y) < Real.exp (-x) := Real.exp_lt_exp.mpr (neg_lt_neg hxy)
    have hden : 2 + 2 * Real.exp (-y) < 2 + 2 * Real.exp (-x) := by linarith
    exact inv_strictAnti₀ (by positivity) hden
  · intro x
    have hexp : 0 < Real.exp (-x) := Real.exp_pos (-x)
    refine ⟨by positivity, ?_⟩
    rw [one_div]
    exact inv_strictAnti₀ (by norm_num) (by linarith)
  · change 0 < linkBallInfDeriv 1 logisticHalf 0
    have hcont : Continuous (deriv logisticHalf) := by
      have heq : deriv logisticHalf =
          fun x : ℝ ↦ 2 * Real.exp (-x) / (2 + 2 * Real.exp (-x)) ^ 2 :=
        funext deriv_logisticHalf_eq
      rw [heq]
      exact Continuous.div₀ (by fun_prop) (by fun_prop)
        (fun x ↦ pow_ne_zero 2 (logisticHalf_denom_pos x).ne')
    rw [linkBallInfDeriv_pos_iff logisticHalf 0 hcont]
    refine ⟨2 * Real.exp (-1) / (2 + 2 * Real.exp 1) ^ 2, by positivity, fun x hx θ hθ ↦ ?_⟩
    rw [deriv_logisticHalf_eq]
    have hx0 := (mem_unitCube_iff.mp hx) 0
    have hθ0 : |θ 0| ≤ 1 := by
      have h1 : ‖θ 0‖ ≤ ‖θ‖ := PiLp.norm_apply_le θ 0
      have h2 : ‖θ‖ ≤ 1 := mem_closedBall_zero_iff.mp hθ
      rw [Real.norm_eq_abs] at h1
      exact h1.trans h2
    have hinner : inner ℝ x θ = x 0 * θ 0 := by
      rw [PiLp.inner_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      simp [mul_comm]
    rw [hinner]
    have hle1 : x 0 * θ 0 ≤ 1 := by
      have hθle : θ 0 ≤ 1 := (abs_le.mp hθ0).2
      nlinarith [hx0.1, hx0.2]
    have hge1 : -1 ≤ x 0 * θ 0 := by
      have hθge : -1 ≤ θ 0 := (abs_le.mp hθ0).1
      nlinarith [hx0.1, hx0.2]
    have hnum : 2 * Real.exp (-1) ≤ 2 * Real.exp (- (x 0 * θ 0)) := by
      have hexp : Real.exp (-1) ≤ Real.exp (- (x 0 * θ 0)) :=
        Real.exp_le_exp.mpr (by linarith)
      linarith
    have hden : (2 + 2 * Real.exp (- (x 0 * θ 0))) ^ 2 ≤ (2 + 2 * Real.exp 1) ^ 2 := by
      have hexp : Real.exp (- (x 0 * θ 0)) ≤ Real.exp 1 :=
        Real.exp_le_exp.mpr (by linarith)
      have hbase1 : 0 ≤ 2 + 2 * Real.exp (- (x 0 * θ 0)) := by positivity
      have hbase2 : 2 + 2 * Real.exp (- (x 0 * θ 0)) ≤ 2 + 2 * Real.exp 1 := by linarith
      nlinarith
    exact div_le_div₀ (by positivity) hnum (by positivity) hden

/-! ### Erratum 2: Literal negative-branch integration limits in `m(x)` and `m_h(x)` -/

/-- Literal cumulant primitive formula from the source paper, using `- ∫ t in (-x)..0, μ t` on
the negative branch `x < 0`. -/
noncomputable def rawPaperCumulant (μ : ℝ → ℝ) (x : ℝ) : ℝ :=
  if 0 ≤ x then ∫ t in (0 : ℝ)..x, μ t else - ∫ t in (-x)..(0 : ℝ), μ t

/-- Definitional equality for `rawPaperCumulant`. -/
theorem rawPaperCumulant_def (μ : ℝ → ℝ) (x : ℝ) :
    rawPaperCumulant μ x =
      if 0 ≤ x then ∫ t in (0 : ℝ)..x, μ t else - ∫ t in (-x)..(0 : ℝ), μ t :=
  rfl

/-- Pseudo log-likelihood objective built from the literal source cumulant `rawPaperCumulant`. -/
noncomputable def rawPseudoLogLikelihood (μ : ℝ → ℝ) {d t : ℕ}
    (x : Fin t → EuclideanSpace ℝ (Fin d)) (y : Fin t → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin t, (y i * inner ℝ (x i) θ - rawPaperCumulant μ (inner ℝ (x i) θ))

/-- Definitional equality for `rawPseudoLogLikelihood`. -/
theorem rawPseudoLogLikelihood_def (μ : ℝ → ℝ) {d t : ℕ}
    (x : Fin t → EuclideanSpace ℝ (Fin d)) (y : Fin t → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    rawPseudoLogLikelihood μ x y θ =
      ∑ i : Fin t, (y i * inner ℝ (x i) θ - rawPaperCumulant μ (inner ℝ (x i) θ)) :=
  rfl

private theorem integral_add_const (c a b : ℝ) :
    ∫ t in a..b, (t + c) = (b ^ 2 / 2 + c * b) - (a ^ 2 / 2 + c * a) := by
  have hd : ∀ t ∈ Set.uIcc a b, HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2 + c * u) (t + c) t := by
    intro t _
    have h1 : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) t t := by
      simpa using (hasDerivAt_pow 2 t).div_const 2
    have h2 : HasDerivAt (fun u : ℝ ↦ c * u) c t := by
      simpa using (hasDerivAt_id t).const_mul c
    exact h1.add h2
  have hint : IntervalIntegrable (fun t : ℝ ↦ t + c) volume a b :=
    (continuous_id.add continuous_const).intervalIntegrable a b
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint

private theorem abs_not_differentiableAt_zero :
    ¬ DifferentiableAt ℝ (abs : ℝ → ℝ) 0 := by
  intro h
  have h1 : HasDerivWithinAt (abs : ℝ → ℝ) 1 (Set.Ici 0) 0 :=
    (hasDerivWithinAt_id (0 : ℝ) (Set.Ici 0)).congr (fun _ hx ↦ abs_of_nonneg hx) abs_zero
  have h2 : HasDerivWithinAt (abs : ℝ → ℝ) (-1) (Set.Iic 0) 0 :=
    ((hasDerivWithinAt_id (0 : ℝ) (Set.Iic 0)).neg).congr
      (fun _ hx ↦ abs_of_nonpos hx) (by simp)
  have hd1 : derivWithin (abs : ℝ → ℝ) (Set.Ici 0) 0 = 1 :=
    h1.derivWithin (uniqueDiffWithinAt_Ici 0)
  have hd1' : derivWithin (abs : ℝ → ℝ) (Set.Ici 0) 0 = deriv (abs : ℝ → ℝ) 0 :=
    h.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)
  have hd2 : derivWithin (abs : ℝ → ℝ) (Set.Iic 0) 0 = -1 :=
    h2.derivWithin (uniqueDiffWithinAt_Iic 0)
  have hd2' : derivWithin (abs : ℝ → ℝ) (Set.Iic 0) 0 = deriv (abs : ℝ → ℝ) 0 :=
    h.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic 0)
  linarith

/-- Closed-form formula `x ^ 2 / 2 + 2 * |x|` for `rawPaperCumulant (fun t ↦ t + 2) x`. -/
theorem erratum2_rawCumulant_eq (x : ℝ) :
    rawPaperCumulant (fun t : ℝ ↦ t + 2) x = x ^ 2 / 2 + 2 * |x| := by
  rw [rawPaperCumulant_def]
  split_ifs with hx
  · rw [integral_add_const, abs_of_nonneg hx]
    ring
  · have hlt : x < 0 := lt_of_not_ge hx
    rw [integral_add_const, abs_of_neg hlt]
    ring

/-- The literal source cumulant `rawPaperCumulant (fun t ↦ t + 2)` is not differentiable at `0`. -/
theorem erratum2_not_differentiableAt_zero :
    ¬ DifferentiableAt ℝ (rawPaperCumulant (fun t : ℝ ↦ t + 2)) 0 := by
  intro hdiff
  have heq : rawPaperCumulant (fun t : ℝ ↦ t + 2) = fun x : ℝ ↦ x ^ 2 / 2 + 2 * |x| :=
    funext erratum2_rawCumulant_eq
  rw [heq] at hdiff
  have hsq : DifferentiableAt ℝ (fun x : ℝ ↦ x ^ 2 / 2) 0 :=
    ((hasDerivAt_pow 2 (0 : ℝ)).div_const 2).differentiableAt
  have habs2 : DifferentiableAt ℝ (fun x : ℝ ↦ 2 * |x|) 0 := by
    convert hdiff.sub hsq using 1
    ext x
    simp only [Pi.sub_apply]
    ring
  have habs : DifferentiableAt ℝ (abs : ℝ → ℝ) 0 := by
    convert habs2.const_mul (2⁻¹ : ℝ) using 1
    ext x
    simp
  exact abs_not_differentiableAt_zero habs

/-- For the smooth strictly increasing unbounded link `h₂(t) = t - 2`, the literal source
cumulant `rawPaperCumulant (fun t ↦ t - 2)` is not convex on `ℝ`. -/
theorem erratum2_not_convex :
    ¬ ConvexOn ℝ Set.univ (rawPaperCumulant (fun t : ℝ ↦ t - 2)) := by
  intro hconv
  have hsub : ∀ x : ℝ, rawPaperCumulant (fun t : ℝ ↦ t - 2) x = x ^ 2 / 2 - 2 * |x| := by
    intro x
    have hfun : (fun t : ℝ ↦ t - 2) = (fun t : ℝ ↦ t + (-2 : ℝ)) := by
      ext t
      ring
    rw [rawPaperCumulant_def, hfun]
    split_ifs with hx
    · rw [integral_add_const, abs_of_nonneg hx]
      ring
    · have hlt : x < 0 := lt_of_not_ge hx
      rw [integral_add_const, abs_of_neg hlt]
      ring
  have hc := hconv.2 (Set.mem_univ (-1 : ℝ)) (Set.mem_univ (1 : ℝ))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hmid : (1 / 2 : ℝ) • (-1 : ℝ) + (1 / 2 : ℝ) • (1 : ℝ) = 0 := by norm_num
  rw [hmid, hsub 0, hsub (-1), hsub 1] at hc
  norm_num at hc

/-- For `h(t) = t + 2`, `rawPaperCumulant (fun t ↦ t + 2)` is convex on `ℝ` (while failing
differentiability at `0` and breaking the estimating equation). -/
theorem erratum2_convex_add_two :
    ConvexOn ℝ Set.univ (rawPaperCumulant (fun t : ℝ ↦ t + 2)) := by
  have heq : rawPaperCumulant (fun t : ℝ ↦ t + 2) = fun x : ℝ ↦ x ^ 2 / 2 + 2 * |x| :=
    funext erratum2_rawCumulant_eq
  rw [heq]
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hsq : (a * x + b * y) ^ 2 / 2 ≤ a * (x ^ 2 / 2) + b * (y ^ 2 / 2) := by
    have hdiff :
        a * (x ^ 2 / 2) + b * (y ^ 2 / 2) - (a * x + b * y) ^ 2 / 2 =
          a * b * (x - y) ^ 2 / 2 := by
      calc
        a * (x ^ 2 / 2) + b * (y ^ 2 / 2) - (a * x + b * y) ^ 2 / 2
            = a * (a + b) * (x ^ 2 / 2) + b * (a + b) * (y ^ 2 / 2) -
                (a * x + b * y) ^ 2 / 2 := by rw [hab, mul_one, mul_one]
        _ = a * b * (x - y) ^ 2 / 2 := by ring
    have hnn : 0 ≤ a * b * (x - y) ^ 2 / 2 := by positivity
    linarith
  have habs : |a * x + b * y| ≤ a * |x| + b * |y| := by
    calc
      |a * x + b * y| ≤ |a * x| + |b * y| := abs_add_le _ _
      _ = |a| * |x| + |b| * |y| := by rw [abs_mul, abs_mul]
      _ = a * |x| + b * |y| := by rw [abs_of_nonneg ha, abs_of_nonneg hb]
  linarith

private theorem erratum2_obj_eval (θ : EuclideanSpace ℝ (Fin 1)) :
    rawPseudoLogLikelihood (fun t : ℝ ↦ t + 2)
      (fun _ : Fin 1 ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)))
      (fun _ : Fin 1 ↦ (1 : ℝ)) θ =
      θ 0 - (θ 0 ^ 2 / 2 + 2 * |θ 0|) := by
  rw [rawPseudoLogLikelihood_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  have hinner :
      inner ℝ (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))) θ = θ 0 := by
    rw [PiLp.inner_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    simp
  rw [hinner, erratum2_rawCumulant_eq, one_mul]

/-- For `h(t) = t + 2`, `d = 1`, `t = 1`, `x₀ = (1)`, `y₀ = 1`, `θHat = 0` is the unique global
maximizer of `rawPseudoLogLikelihood`. -/
theorem erratum2_unique_isMaxOn (θHat : EuclideanSpace ℝ (Fin 1)) :
    IsMaxOn
      (rawPseudoLogLikelihood (fun t : ℝ ↦ t + 2)
        (fun _ : Fin 1 ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)))
        (fun _ : Fin 1 ↦ (1 : ℝ)))
      Set.univ θHat ↔ θHat = 0 := by
  have h0 :
      rawPseudoLogLikelihood (fun t : ℝ ↦ t + 2)
        (fun _ : Fin 1 ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)))
        (fun _ : Fin 1 ↦ (1 : ℝ)) 0 = 0 := by
    rw [erratum2_obj_eval]
    simp
  have hlt :
      ∀ θ : EuclideanSpace ℝ (Fin 1), θ ≠ 0 →
        rawPseudoLogLikelihood (fun t : ℝ ↦ t + 2)
          (fun _ : Fin 1 ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)))
          (fun _ : Fin 1 ↦ (1 : ℝ)) θ < 0 := by
    intro θ hne
    have hsne : θ 0 ≠ 0 := by
      intro h0'
      apply hne
      ext i
      fin_cases i
      exact h0'
    rw [erratum2_obj_eval]
    rcases lt_or_gt_of_ne hsne with hs | hs
    · rw [abs_of_neg hs]
      nlinarith
    · rw [abs_of_pos hs]
      nlinarith
  constructor
  · intro hmax
    by_contra hne
    have hle := hmax (Set.mem_univ (0 : EuclideanSpace ℝ (Fin 1)))
    change
      rawPseudoLogLikelihood (fun t : ℝ ↦ t + 2)
        (fun _ : Fin 1 ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)))
        (fun _ : Fin 1 ↦ (1 : ℝ)) 0 ≤
      rawPseudoLogLikelihood (fun t : ℝ ↦ t + 2)
        (fun _ : Fin 1 ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)))
        (fun _ : Fin 1 ↦ (1 : ℝ)) θHat at hle
    rw [h0] at hle
    have hlt0 := hlt θHat hne
    linarith
  · rintro rfl θ _
    change
      rawPseudoLogLikelihood (fun t : ℝ ↦ t + 2)
        (fun _ : Fin 1 ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)))
        (fun _ : Fin 1 ↦ (1 : ℝ)) θ ≤
      rawPseudoLogLikelihood (fun t : ℝ ↦ t + 2)
        (fun _ : Fin 1 ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)))
        (fun _ : Fin 1 ↦ (1 : ℝ)) 0
    rw [h0]
    rcases eq_or_ne θ 0 with rfl | hne
    · rw [h0]
    · exact (hlt θ hne).le

/-- At the unique global maximizer `θHat = 0`, the estimating equation
`(y₀ - h ⟪x₀, θHat⟫_ℝ) • x₀ = 0` fails. -/
theorem erratum2_grad_ne_zero :
    ((1 : ℝ) - (inner ℝ (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)))
      (0 : EuclideanSpace ℝ (Fin 1)) + 2)) •
      WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)) ≠ 0 := by
  intro h
  have h0 := congr_fun (congr_arg WithLp.ofLp h) 0
  simp only [PiLp.smul_apply, smul_eq_mul, inner_zero_right, zero_add, mul_one,
    PiLp.zero_apply] at h0
  norm_num at h0

/-- The vector `θRoot = (-1)` is the unique root of `(y₀ - h ⟪x₀, θ⟫_ℝ) • x₀ = 0`, yet is not
a global maximizer of `rawPseudoLogLikelihood`. -/
theorem erratum2_root_not_isMaxOn :
    (∀ θ : EuclideanSpace ℝ (Fin 1),
      ((1 : ℝ) - (inner ℝ (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))) θ + 2)) •
        WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)) = 0 ↔
      θ = WithLp.toLp 2 (fun _ : Fin 1 ↦ (-1 : ℝ))) ∧
    ¬ IsMaxOn
      (rawPseudoLogLikelihood (fun t : ℝ ↦ t + 2)
        (fun _ : Fin 1 ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)))
        (fun _ : Fin 1 ↦ (1 : ℝ)))
      Set.univ (WithLp.toLp 2 (fun _ : Fin 1 ↦ (-1 : ℝ))) := by
  constructor
  · intro θ
    constructor
    · intro h
      have h0 := congr_fun (congr_arg WithLp.ofLp h) 0
      simp only [PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, RCLike.inner_apply, conj_trivial,
        mul_one, PiLp.zero_apply] at h0
      ext i
      fin_cases i
      have hθ0 : θ 0 = -1 := by linarith
      exact hθ0
    · rintro rfl
      ext i
      fin_cases i
      simp only [PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, RCLike.inner_apply, conj_trivial,
        PiLp.zero_apply]
      norm_num
  · rw [erratum2_unique_isMaxOn]
    intro h
    have h0 := congr_fun (congr_arg WithLp.ofLp h) 0
    simp at h0

/-- Both `h(t) = t + 2` and `h₂(t) = t - 2` are smooth (`ContDiff ℝ ∞`), strictly increasing,
diverge to `±∞` at `±∞`, and have `0 < linkBallInfDeriv 1 _ 0`. -/
theorem erratum2_h_valid :
    (ContDiff ℝ ∞ (fun t : ℝ ↦ t + 2) ∧ StrictMono (fun t : ℝ ↦ t + 2) ∧
      Tendsto (fun t : ℝ ↦ t + 2) atTop atTop ∧
      Tendsto (fun t : ℝ ↦ t + 2) atBot atBot ∧
      0 < linkBallInfDeriv 1 (fun t : ℝ ↦ t + 2) 0) ∧
    (ContDiff ℝ ∞ (fun t : ℝ ↦ t - 2) ∧ StrictMono (fun t : ℝ ↦ t - 2) ∧
      Tendsto (fun t : ℝ ↦ t - 2) atTop atTop ∧
      Tendsto (fun t : ℝ ↦ t - 2) atBot atBot ∧
      0 < linkBallInfDeriv 1 (fun t : ℝ ↦ t - 2) 0) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · exact contDiff_id.add contDiff_const
  · intro a b hab
    linarith
  · exact (tendsto_id : Tendsto id atTop atTop).atTop_add tendsto_const_nhds
  · exact (tendsto_id : Tendsto id atBot atBot).atBot_add tendsto_const_nhds
  · have hd : deriv (fun t : ℝ ↦ t + 2) = fun _ : ℝ ↦ (1 : ℝ) := by
      ext t
      simp
    rw [linkBallInfDeriv_pos_iff _ 0 (by rw [hd]; exact continuous_const)]
    exact ⟨1, zero_lt_one, fun x _ θ _ ↦ by rw [hd]⟩
  · exact contDiff_id.sub contDiff_const
  · intro a b hab
    linarith
  · simpa [sub_eq_add_neg] using
      (tendsto_id : Tendsto id atTop atTop).atTop_add (tendsto_const_nhds (x := (-2 : ℝ)))
  · simpa [sub_eq_add_neg] using
      (tendsto_id : Tendsto id atBot atBot).atBot_add (tendsto_const_nhds (x := (-2 : ℝ)))
  · have hd : deriv (fun t : ℝ ↦ t - 2) = fun _ : ℝ ↦ (1 : ℝ) := by
      ext t
      simp
    rw [linkBallInfDeriv_pos_iff _ 0 (by rw [hd]; exact continuous_const)]
    exact ⟨1, zero_lt_one, fun x _ θ _ ↦ by rw [hd]⟩

/-! ### Erratum 3: Limit `t` rather than `+∞` in the binary counterexample -/

private theorem pseudoCumulant_one_sub_exp (u : ℝ) :
    pseudoCumulant (fun t : ℝ ↦ 1 - Real.exp (-t)) u = u + Real.exp (-u) - 1 := by
  rw [pseudoCumulant_eq_intervalIntegral]
  have hd :
      ∀ t ∈ Set.uIcc (0 : ℝ) u,
        HasDerivAt (fun z : ℝ ↦ z + Real.exp (-z)) (1 - Real.exp (-t)) t := by
    intro t _
    convert (hasDerivAt_id t).add (hasDerivAt_neg t).exp using 1
    · ext z
      simp
    · ring
  have hint : IntervalIntegrable (fun t : ℝ ↦ 1 - Real.exp (-t)) volume 0 u := by
    have hcont : Continuous (fun t : ℝ ↦ 1 - Real.exp (-t)) :=
      continuous_const.sub (Real.continuous_exp.comp continuous_neg)
    exact hcont.intervalIntegrable 0 u
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  simp

private theorem erratum3_obj_eval (θ : EuclideanSpace ℝ (Fin 1)) :
    pseudoLogLikelihood (fun x : ℝ ↦ 1 - Real.exp (-x))
      (fun _ : Fin 1 ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)))
      (fun _ : Fin 1 ↦ (1 : ℝ)) θ =
      1 - Real.exp (- θ 0) := by
  rw [pseudoLogLikelihood_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  have hinner :
      inner ℝ (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))) θ = θ 0 := by
    rw [PiLp.inner_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    simp
  rw [hinner, pseudoCumulant_one_sub_exp, one_mul]
  ring

/-- For `μ₂(x) = 1 - exp (-x)`, `d = 1`, `t = 1`, `x₀ = (1)`, `y₀ = 1`, the gradient of the
pseudo log-likelihood equals `exp (- θ 0) • x₀`. -/
theorem erratum3_grad_eq (θ : EuclideanSpace ℝ (Fin 1)) :
    (∑ _i : Fin 1,
      ((1 : ℝ) - (1 - Real.exp (- inner ℝ
        (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))) θ))) •
        WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))) =
      Real.exp (- θ 0) • WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)) := by
  rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  have hinner :
      inner ℝ (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))) θ = θ 0 := by
    rw [PiLp.inner_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    simp
  rw [hinner]
  ring_nf

/-- As `s → +∞`, the binary-counterexample pseudo log-likelihood converges to `t = 1`, not `+∞`. -/
theorem erratum3_tendsto_nhds :
    Tendsto
      (fun s : ℝ ↦ pseudoLogLikelihood (fun x : ℝ ↦ 1 - Real.exp (-x))
        (fun _ : Fin 1 ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))) (fun _ : Fin 1 ↦ (1 : ℝ))
        (WithLp.toLp 2 (fun _ ↦ s)))
      atTop (nhds 1) := by
  have heq :
      (fun s : ℝ ↦ pseudoLogLikelihood (fun x : ℝ ↦ 1 - Real.exp (-x))
        (fun _ : Fin 1 ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))) (fun _ : Fin 1 ↦ (1 : ℝ))
        (WithLp.toLp 2 (fun _ ↦ s))) =
        fun s : ℝ ↦ 1 - Real.exp (-s) := by
    ext s
    rw [erratum3_obj_eval]
  rw [heq]
  have hexp : Tendsto (fun s : ℝ ↦ Real.exp (-s)) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  simpa using tendsto_const_nhds.sub hexp

/-- For all `θ : EuclideanSpace ℝ (Fin 1)`, the binary-counterexample pseudo log-likelihood is
strictly bounded above by `1`. -/
theorem erratum3_lt_one (θ : EuclideanSpace ℝ (Fin 1)) :
    pseudoLogLikelihood (fun x : ℝ ↦ 1 - Real.exp (-x))
      (fun _ : Fin 1 ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)))
      (fun _ : Fin 1 ↦ (1 : ℝ)) θ < 1 := by
  rw [erratum3_obj_eval]
  linarith [Real.exp_pos (- θ 0)]

/-- Consequently, the binary-counterexample pseudo log-likelihood does not tend to `+∞`, while
still failing to attain a global maximum. -/
theorem erratum3_not_tendsto_atTop_and_no_max :
    ¬ Tendsto
        (fun s : ℝ ↦ pseudoLogLikelihood (fun x : ℝ ↦ 1 - Real.exp (-x))
          (fun _ : Fin 1 ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))) (fun _ : Fin 1 ↦ (1 : ℝ))
          (WithLp.toLp 2 (fun _ ↦ s)))
        atTop atTop ∧
    ¬ ∃ θHat : EuclideanSpace ℝ (Fin 1),
        IsMaxOn
          (pseudoLogLikelihood (fun x : ℝ ↦ 1 - Real.exp (-x))
            (fun _ : Fin 1 ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)))
            (fun _ : Fin 1 ↦ (1 : ℝ)))
          Set.univ θHat := by
  constructor
  · intro ht
    obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_atTop.mp ht 1)
    have hlt := erratum3_lt_one (WithLp.toLp 2 (fun _ : Fin 1 ↦ N))
    linarith [hN N le_rfl]
  · rintro ⟨θHat, hmax⟩
    let θ' : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ θHat 0 + 1)
    have hle := hmax (Set.mem_univ θ')
    change
      pseudoLogLikelihood (fun x : ℝ ↦ 1 - Real.exp (-x))
        (fun _ : Fin 1 ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)))
        (fun _ : Fin 1 ↦ (1 : ℝ)) θ' ≤
      pseudoLogLikelihood (fun x : ℝ ↦ 1 - Real.exp (-x))
        (fun _ : Fin 1 ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)))
        (fun _ : Fin 1 ↦ (1 : ℝ)) θHat at hle
    rw [erratum3_obj_eval, erratum3_obj_eval] at hle
    have hθ'0 : θ' 0 = θHat 0 + 1 := rfl
    rw [hθ'0] at hle
    have hexp : Real.exp (- (θHat 0 + 1)) < Real.exp (- θHat 0) :=
      Real.exp_lt_exp.mpr (by linarith)
    linarith

/-! ### Erratum 4: Reversed second-derivative inequality `g''(x) < g''(x*)` in Lemma 1 -/

/-- For `μ₁(x) = (2 + 2 * exp (-x))⁻¹` and `xStar = 1`, at `x = 2 > 1` the second derivative of
`g = upperTailExtend μ₁ 1` satisfies `μ₁''(1) < g''(2) < 0`, opposite to `g''(x) < g''(x*)`. -/
theorem erratum4_secondDeriv_gt :
    deriv (deriv (fun x : ℝ ↦ (2 + 2 * Real.exp (-x))⁻¹)) 1 <
      deriv (deriv (upperTailExtend (fun x : ℝ ↦ (2 + 2 * Real.exp (-x))⁻¹) 1)) 2 ∧
    deriv (deriv (upperTailExtend (fun x : ℝ ↦ (2 + 2 * Real.exp (-x))⁻¹) 1)) 2 < 0 := by
  change deriv (deriv logisticHalf) 1 <
    deriv (deriv (upperTailExtend logisticHalf 1)) 2 ∧
    deriv (deriv (upperTailExtend logisticHalf 1)) 2 < 0
  set a : ℝ := deriv logisticHalf 1
  set b : ℝ := deriv (deriv logisticHalf) 1
  have ha : 0 < a := deriv_logisticHalf_pos 1
  have hb : b < 0 := secondDeriv_logisticHalf_one_neg
  have hpos_den : ∀ x : ℝ, 1 < x → 0 < x - 1 - a / b := by
    intro x hx
    have hab : a / b < 0 := div_neg_of_pos_of_neg ha hb
    linarith
  have hderiv_on :
      ∀ x : ℝ, 1 < x →
        deriv (upperTailExtend logisticHalf 1) x =
          - (a ^ 2 / b) / (x - 1 - a / b) := by
    intro x hx
    have hsub : HasDerivAt (fun t : ℝ ↦ t - 1 - a / b) 1 x := by
      simpa using ((hasDerivAt_id x).sub_const 1).sub_const (a / b)
    have hlog :
        HasDerivAt (fun t : ℝ ↦ Real.log (t - 1 - a / b)) (1 / (x - 1 - a / b)) x := by
      convert hsub.log (hpos_den x hx).ne' using 1
    have hfun :
        HasDerivAt
          (fun t : ℝ ↦
            logisticHalf 1 + (a ^ 2 / b) * Real.log (- a / b) -
              (a ^ 2 / b) * Real.log (t - 1 - a / b))
          (- ((a ^ 2 / b) * (1 / (x - 1 - a / b)))) x := by
      convert (hlog.const_mul (a ^ 2 / b)).const_sub
        (logisticHalf 1 + (a ^ 2 / b) * Real.log (- a / b)) using 1
    have hev :
        upperTailExtend logisticHalf 1 =ᶠ[𝓝 x]
          fun t : ℝ ↦
            logisticHalf 1 + (a ^ 2 / b) * Real.log (- a / b) -
              (a ^ 2 / b) * Real.log (t - 1 - a / b) := by
      refine mem_of_superset (Ioi_mem_nhds hx) fun t ht ↦ ?_
      exact upperTailExtend_of_gt logisticHalf ht
    have hd := (hfun.congr_of_eventuallyEq hev).deriv
    rw [hd]
    ring
  have h2_deriv :
      deriv (deriv (upperTailExtend logisticHalf 1)) 2 =
        (a ^ 2 / b) / (2 - 1 - a / b) ^ 2 := by
    have hsub : HasDerivAt (fun t : ℝ ↦ t - 1 - a / b) 1 (2 : ℝ) := by
      simpa using ((hasDerivAt_id (2 : ℝ)).sub_const 1).sub_const (a / b)
    have hinv :
        HasDerivAt (fun t : ℝ ↦ (t - 1 - a / b)⁻¹)
          (- 1 / (2 - 1 - a / b) ^ 2) (2 : ℝ) := by
      convert hsub.inv (hpos_den 2 (by norm_num)).ne' using 1
    have hfun :
        HasDerivAt (fun t : ℝ ↦ - (a ^ 2 / b) / (t - 1 - a / b))
          ((- (a ^ 2 / b)) * (- 1 / (2 - 1 - a / b) ^ 2)) (2 : ℝ) := by
      convert hinv.const_mul (- (a ^ 2 / b)) using 1
      ext t
      ring
    have hev :
        deriv (upperTailExtend logisticHalf 1) =ᶠ[𝓝 (2 : ℝ)]
          fun t : ℝ ↦ - (a ^ 2 / b) / (t - 1 - a / b) := by
      refine mem_of_superset (Ioi_mem_nhds (by norm_num : (1 : ℝ) < 2)) fun t ht ↦ ?_
      exact hderiv_on t ht
    rw [(hfun.congr_of_eventuallyEq hev).deriv]
    ring
  rw [h2_deriv]
  have hba : b - a ≠ 0 := by linarith
  have hb0 : b ≠ 0 := hb.ne
  have h21 : (2 : ℝ) - 1 - a / b = (b - a) / b := by
    field_simp
    ring
  rw [h21]
  have hid1 :
      (a ^ 2 / b) / ((b - a) / b) ^ 2 - b = b ^ 2 * (2 * a - b) / (b - a) ^ 2 := by
    field_simp
    ring
  have hid2 :
      (a ^ 2 / b) / ((b - a) / b) ^ 2 = a ^ 2 * b / (b - a) ^ 2 := by
    field_simp
  have hpos1 : 0 < b ^ 2 * (2 * a - b) / (b - a) ^ 2 := by
    have h1 : 0 < b ^ 2 := sq_pos_of_ne_zero hb0
    have h2 : 0 < 2 * a - b := by linarith
    have h3 : 0 < (b - a) ^ 2 := sq_pos_of_ne_zero hba
    exact div_pos (mul_pos h1 h2) h3
  have hneg2 : a ^ 2 * b / (b - a) ^ 2 < 0 := by
    have h1 : 0 < a ^ 2 := sq_pos_of_pos ha
    have h2 : a ^ 2 * b < 0 := mul_neg_of_pos_of_neg h1 hb
    have h3 : 0 < (b - a) ^ 2 := sq_pos_of_ne_zero hba
    exact div_neg_of_neg_of_pos h2 h3
  constructor <;> linarith

/-! ### Erratum 5: Coordinatewise `-∞` limits on `ℝ²` do not imply a global maximum -/

/-- Concave objective on `EuclideanSpace ℝ (Fin 2)` whose coordinate slices tend to `-∞` as
`t → ±∞`, yet which has no global maximizer on `ℝ²`. -/
noncomputable def concaveNoMaxObj (θ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  - (θ 0 - θ 1) ^ 2 - Real.exp (θ 0 + θ 1)

/-- Definitional equality for `concaveNoMaxObj`. -/
theorem concaveNoMaxObj_def (θ : EuclideanSpace ℝ (Fin 2)) :
    concaveNoMaxObj θ = - (θ 0 - θ 1) ^ 2 - Real.exp (θ 0 + θ 1) :=
  rfl

/-- `concaveNoMaxObj` is globally concave on `EuclideanSpace ℝ (Fin 2)`. -/
theorem erratum5_concaveOn : ConcaveOn ℝ Set.univ concaveNoMaxObj := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [concaveNoMaxObj_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hsq :
      ((a * u 0 + b * v 0) - (a * u 1 + b * v 1)) ^ 2 ≤
        a * (u 0 - u 1) ^ 2 + b * (v 0 - v 1) ^ 2 := by
    have hlin :
        (a * u 0 + b * v 0) - (a * u 1 + b * v 1) = a * (u 0 - u 1) + b * (v 0 - v 1) := by
      ring
    rw [hlin]
    have hdiff :
        a * (u 0 - u 1) ^ 2 + b * (v 0 - v 1) ^ 2 -
          (a * (u 0 - u 1) + b * (v 0 - v 1)) ^ 2 =
          a * b * ((u 0 - u 1) - (v 0 - v 1)) ^ 2 := by
      calc
        a * (u 0 - u 1) ^ 2 + b * (v 0 - v 1) ^ 2 -
            (a * (u 0 - u 1) + b * (v 0 - v 1)) ^ 2
            = a * (a + b) * (u 0 - u 1) ^ 2 + b * (a + b) * (v 0 - v 1) ^ 2 -
                (a * (u 0 - u 1) + b * (v 0 - v 1)) ^ 2 := by rw [hab, mul_one, mul_one]
        _ = a * b * ((u 0 - u 1) - (v 0 - v 1)) ^ 2 := by ring
    have hnn : 0 ≤ a * b * ((u 0 - u 1) - (v 0 - v 1)) ^ 2 := by positivity
    linarith
  have hexp :
      Real.exp ((a * u 0 + b * v 0) + (a * u 1 + b * v 1)) ≤
        a * Real.exp (u 0 + u 1) + b * Real.exp (v 0 + v 1) := by
    have hlin :
        (a * u 0 + b * v 0) + (a * u 1 + b * v 1) = a * (u 0 + u 1) + b * (v 0 + v 1) := by
      ring
    rw [hlin]
    simpa [smul_eq_mul] using
      convexOn_exp.2 (Set.mem_univ (u 0 + u 1)) (Set.mem_univ (v 0 + v 1)) ha hb hab
  linarith

/-- For every fixed `θ₁ : ℝ`, `t ↦ concaveNoMaxObj ![t, θ₁]` diverges to `-∞` as `t → +∞` and
as `t → -∞`. -/
theorem erratum5_coord0_tendsto (θ₁ : ℝ) :
    Tendsto (fun t : ℝ ↦ concaveNoMaxObj (WithLp.toLp 2 ![t, θ₁])) atTop atBot ∧
    Tendsto (fun t : ℝ ↦ concaveNoMaxObj (WithLp.toLp 2 ![t, θ₁])) atBot atBot := by
  have hle :
      ∀ t : ℝ, concaveNoMaxObj (WithLp.toLp 2 ![t, θ₁]) ≤ - (t - θ₁) ^ 2 := by
    intro t
    rw [concaveNoMaxObj_def]
    have h0 : (WithLp.toLp 2 ![t, θ₁] : EuclideanSpace ℝ (Fin 2)) 0 = t := rfl
    have h1 : (WithLp.toLp 2 ![t, θ₁] : EuclideanSpace ℝ (Fin 2)) 1 = θ₁ := rfl
    rw [h0, h1]
    linarith [Real.exp_pos (t + θ₁)]
  constructor
  · have htop : Tendsto (fun t : ℝ ↦ - (t - θ₁) ^ 2) atTop atBot := by
      have hsub : Tendsto (fun t : ℝ ↦ t - θ₁) atTop atTop := by
        simpa [sub_eq_add_neg] using
          (tendsto_id : Tendsto id atTop atTop).atTop_add (tendsto_const_nhds (x := -θ₁))
      exact tendsto_neg_atTop_atBot.comp ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hsub)
    exact tendsto_atBot_mono hle htop
  · have hbot : Tendsto (fun t : ℝ ↦ - (t - θ₁) ^ 2) atBot atBot := by
      have hsub : Tendsto (fun t : ℝ ↦ t - θ₁) atBot atBot := by
        simpa [sub_eq_add_neg] using
          (tendsto_id : Tendsto id atBot atBot).atBot_add (tendsto_const_nhds (x := -θ₁))
      have hsq : Tendsto (fun u : ℝ ↦ u ^ 2) atBot atTop :=
        ((tendsto_pow_atTop (α := ℝ) (by norm_num : 2 ≠ 0)).comp
          tendsto_neg_atBot_atTop).congr (fun u ↦ neg_sq u)
      exact tendsto_neg_atTop_atBot.comp (hsq.comp hsub)
    exact tendsto_atBot_mono hle hbot

/-- For every fixed `θ₀ : ℝ`, `t ↦ concaveNoMaxObj ![θ₀, t]` diverges to `-∞` as `t → +∞` and
as `t → -∞`. -/
theorem erratum5_coord1_tendsto (θ₀ : ℝ) :
    Tendsto (fun t : ℝ ↦ concaveNoMaxObj (WithLp.toLp 2 ![θ₀, t])) atTop atBot ∧
    Tendsto (fun t : ℝ ↦ concaveNoMaxObj (WithLp.toLp 2 ![θ₀, t])) atBot atBot := by
  have hle :
      ∀ t : ℝ, concaveNoMaxObj (WithLp.toLp 2 ![θ₀, t]) ≤ - (θ₀ - t) ^ 2 := by
    intro t
    rw [concaveNoMaxObj_def]
    have h0 : (WithLp.toLp 2 ![θ₀, t] : EuclideanSpace ℝ (Fin 2)) 0 = θ₀ := rfl
    have h1 : (WithLp.toLp 2 ![θ₀, t] : EuclideanSpace ℝ (Fin 2)) 1 = t := rfl
    rw [h0, h1]
    linarith [Real.exp_pos (θ₀ + t)]
  constructor
  · have htop : Tendsto (fun t : ℝ ↦ - (θ₀ - t) ^ 2) atTop atBot := by
      have hsub : Tendsto (fun t : ℝ ↦ θ₀ - t) atTop atBot := by
        simpa [sub_eq_add_neg] using
          (tendsto_const_nhds (x := θ₀)).add_atBot tendsto_neg_atTop_atBot
      have hsq : Tendsto (fun u : ℝ ↦ u ^ 2) atBot atTop :=
        ((tendsto_pow_atTop (α := ℝ) (by norm_num : 2 ≠ 0)).comp
          tendsto_neg_atBot_atTop).congr (fun u ↦ neg_sq u)
      exact tendsto_neg_atTop_atBot.comp (hsq.comp hsub)
    exact tendsto_atBot_mono hle htop
  · have hbot : Tendsto (fun t : ℝ ↦ - (θ₀ - t) ^ 2) atBot atBot := by
      have hsub : Tendsto (fun t : ℝ ↦ θ₀ - t) atBot atTop := by
        simpa [sub_eq_add_neg] using
          (tendsto_const_nhds (x := θ₀)).add_atTop tendsto_neg_atBot_atTop
      exact tendsto_neg_atTop_atBot.comp ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hsub)
    exact tendsto_atBot_mono hle hbot

/-- Along the diagonal `s ↦ ![s, s]`, `concaveNoMaxObj` converges to `0` as `s → -∞`. -/
theorem erratum5_diag_tendsto :
    Tendsto (fun s : ℝ ↦ concaveNoMaxObj (WithLp.toLp 2 ![s, s])) atBot (nhds 0) := by
  have heq :
      (fun s : ℝ ↦ concaveNoMaxObj (WithLp.toLp 2 ![s, s])) =
        fun s : ℝ ↦ - Real.exp (2 * s) := by
    ext s
    rw [concaveNoMaxObj_def]
    have h0 : (WithLp.toLp 2 ![s, s] : EuclideanSpace ℝ (Fin 2)) 0 = s := rfl
    have h1 : (WithLp.toLp 2 ![s, s] : EuclideanSpace ℝ (Fin 2)) 1 = s := rfl
    rw [h0, h1, sub_self, sq, mul_zero, neg_zero, zero_sub]
    ring_nf
  rw [heq]
  have h2s : Tendsto (fun s : ℝ ↦ (2 : ℝ) * s) atBot atBot :=
    (tendsto_id : Tendsto id atBot atBot).const_mul_atBot (by norm_num : (0 : ℝ) < 2)
  simpa using (Real.tendsto_exp_atBot.comp h2s).neg

/-- `concaveNoMaxObj` attains no global maximum on `EuclideanSpace ℝ (Fin 2)`. -/
theorem erratum5_not_exists_isMaxOn :
    ¬ ∃ θHat : EuclideanSpace ℝ (Fin 2), IsMaxOn concaveNoMaxObj Set.univ θHat := by
  rintro ⟨θHat, hmax⟩
  have hneg : concaveNoMaxObj θHat < 0 := by
    rw [concaveNoMaxObj_def]
    have hsq : 0 ≤ (θHat 0 - θHat 1) ^ 2 := sq_nonneg _
    have hexp : 0 < Real.exp (θHat 0 + θHat 1) := Real.exp_pos _
    linarith
  set s : ℝ := Real.log (- concaveNoMaxObj θHat / 2) / 2
  let θ' : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![s, s]
  have hle := hmax (Set.mem_univ θ')
  change concaveNoMaxObj θ' ≤ concaveNoMaxObj θHat at hle
  have hval : concaveNoMaxObj θ' = concaveNoMaxObj θHat / 2 := by
    rw [concaveNoMaxObj_def]
    have h0 : θ' 0 = s := rfl
    have h1 : θ' 1 = s := rfl
    rw [h0, h1, sub_self, sq, mul_zero, neg_zero, zero_sub]
    have h2s : s + s = Real.log (- concaveNoMaxObj θHat / 2) := by
      dsimp [s]
      ring
    rw [h2s, Real.exp_log (by linarith)]
    ring
  linarith

/-! ### Erratum 6: Non-decreasing vs. strictly increasing `μ` for `x* ≥ U + d` -/

/-- Smooth bump function on `ℝ` equal to `1` on `[-3/2, 3/2]` and vanishing outside `(-2, 2)`. -/
noncomputable def flatBump : ContDiffBump (0 : ℝ) where
  rIn := 3 / 2
  rOut := 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- A smooth (`ContDiff ℝ ∞`), monotone non-decreasing, bounded link function whose derivative
equals `1` on `[-3/2, 3/2]` and vanishes on `ℝ \ (-2, 2)`. -/
noncomputable def flatTailLink (x : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..x, flatBump u

/-- Definitional equality for `flatTailLink`. -/
theorem flatTailLink_def (x : ℝ) :
    flatTailLink x = ∫ u in (0 : ℝ)..x, flatBump u :=
  rfl

private theorem flatTailLink_hasDerivAt (x : ℝ) :
    HasDerivAt flatTailLink (flatBump x) x := by
  have heq : flatTailLink = fun z : ℝ ↦ ∫ u in (0 : ℝ)..z, flatBump u :=
    funext flatTailLink_def
  rw [heq]
  exact intervalIntegral.integral_hasDerivAt_right (flatBump.continuous.intervalIntegrable 0 x)
    (flatBump.continuous.stronglyMeasurableAtFilter _ _) flatBump.continuous.continuousAt

private theorem deriv_flatTailLink : deriv flatTailLink = flatBump :=
  funext fun x ↦ (flatTailLink_hasDerivAt x).deriv

/-- `flatTailLink` is infinitely differentiable (`ContDiff ℝ ∞`) on `ℝ`. -/
theorem erratum6_contDiff : ContDiff ℝ ∞ flatTailLink := by
  have hdiff : Differentiable ℝ flatTailLink :=
    fun x ↦ (flatTailLink_hasDerivAt x).differentiableAt
  have hderiv : ContDiff ℝ ∞ (deriv flatTailLink) := by
    rw [deriv_flatTailLink]
    exact flatBump.contDiff
  exact contDiff_infty_iff_deriv.mpr ⟨hdiff, hderiv⟩

/-- `flatTailLink` is monotone non-decreasing on `ℝ`. -/
theorem erratum6_monotone : Monotone flatTailLink := by
  refine monotone_of_deriv_nonneg (fun x ↦ (flatTailLink_hasDerivAt x).differentiableAt) ?_
  intro x
  rw [deriv_flatTailLink]
  exact flatBump.nonneg

/-- For `d = 2` and `θStar = 0`, the local slope infimum `linkBallInfDeriv 2 flatTailLink 0` is
strictly positive. -/
theorem erratum6_linkBallInfDeriv_pos :
    0 < linkBallInfDeriv 2 flatTailLink 0 := by
  have hcont : Continuous (deriv flatTailLink) := by
    rw [deriv_flatTailLink]
    exact flatBump.continuous
  rw [linkBallInfDeriv_pos_iff flatTailLink 0 hcont]
  refine ⟨1, zero_lt_one, fun x hx θ hθ ↦ ?_⟩
  rw [deriv_flatTailLink]
  have hxnorm : ‖x‖ ^ 2 ≤ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have h0 : ‖x 0‖ ^ 2 ≤ 1 := by
      have hx0 := (mem_unitCube_iff.mp hx) 0
      rw [Real.norm_eq_abs, abs_of_nonneg hx0.1]
      nlinarith
    have h1 : ‖x 1‖ ^ 2 ≤ 1 := by
      have hx1 := (mem_unitCube_iff.mp hx) 1
      rw [Real.norm_eq_abs, abs_of_nonneg hx1.1]
      nlinarith
    rw [Fin.sum_univ_two]
    linarith
  have hθnorm : ‖θ‖ ^ 2 ≤ 1 := by
    have hle : ‖θ‖ ≤ 1 := mem_closedBall_zero_iff.mp hθ
    nlinarith [norm_nonneg θ]
  have hinner_sq : (inner ℝ x θ) ^ 2 ≤ 2 := by
    have hcs : |inner ℝ x θ| ≤ ‖x‖ * ‖θ‖ := abs_real_inner_le_norm x θ
    have hsq1 : (inner ℝ x θ) ^ 2 ≤ (‖x‖ * ‖θ‖) ^ 2 := by
      simpa [sq_abs] using sq_le_sq' (neg_le_of_abs_le hcs) (le_of_abs_le hcs)
    calc
      (inner ℝ x θ) ^ 2 ≤ (‖x‖ * ‖θ‖) ^ 2 := hsq1
      _ = ‖x‖ ^ 2 * ‖θ‖ ^ 2 := by ring
      _ ≤ 2 * 1 := mul_le_mul hxnorm hθnorm (sq_nonneg _) (by norm_num)
      _ = 2 := mul_one 2
  have hball : inner ℝ x θ ∈ Metric.closedBall (0 : ℝ) (3 / 2) := by
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
    have hsq_lt : (inner ℝ x θ) ^ 2 < (3 / 2 : ℝ) ^ 2 := by linarith
    have habs_lt : |inner ℝ x θ| < 3 / 2 := abs_lt.mpr (abs_lt_of_sq_lt_sq' hsq_lt (by norm_num))
    exact habs_lt.le
  have h1 : flatBump (inner ℝ x θ) = 1 := flatBump.one_of_mem_closedBall hball
  rw [h1]

/-- `flatTailLink` is bounded above on `ℝ`. -/
theorem erratum6_bddAbove : BddAbove (Set.range flatTailLink) := by
  refine ⟨flatTailLink 2, ?_⟩
  rintro y ⟨x, rfl⟩
  rcases le_total x 2 with hx | hx
  · exact erratum6_monotone hx
  · have hzero :
        ∫ u in (2 : ℝ)..x, flatBump u ∂volume = ∫ _u in (2 : ℝ)..x, (0 : ℝ) ∂volume := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le hx] at hu
      apply flatBump.zero_of_le_dist
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith [hu.1])]
      exact hu.1
    have hadd :
        (∫ u in (0 : ℝ)..2, flatBump u ∂volume) + (∫ u in (2 : ℝ)..x, flatBump u ∂volume) =
          ∫ u in (0 : ℝ)..x, flatBump u ∂volume :=
      intervalIntegral.integral_add_adjacent_intervals
        (flatBump.continuous.intervalIntegrable 0 2)
        (flatBump.continuous.intervalIntegrable 2 x)
    rw [flatTailLink_def, flatTailLink_def, ← hadd, hzero, intervalIntegral.integral_zero,
      add_zero]

/-- `flatTailLink` satisfies uniform global upper bounds on both its first and second
derivatives. -/
theorem erratum6_deriv_bounds :
    ∃ M : ℝ, ∀ x : ℝ, deriv flatTailLink x ≤ 1 ∧ deriv (deriv flatTailLink) x ≤ M := by
  have hcont2 : Continuous (deriv flatBump) :=
    (flatBump.contDiff (n := (⊤ : ℕ∞))).continuous_deriv (by simp)
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall (0 : ℝ) 2).exists_bound_of_continuousOn hcont2.continuousOn
  refine ⟨max C 0, fun x ↦ ⟨?_, ?_⟩⟩
  · rw [deriv_flatTailLink]
    exact flatBump.le_one
  · rw [deriv_flatTailLink]
    by_cases hx : x ∈ Metric.closedBall (0 : ℝ) 2
    · have hle : deriv flatBump x ≤ C :=
        (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hC x hx)
      exact hle.trans (le_max_left C 0)
    · have hev : flatBump =ᶠ[𝓝 x] 0 := by
        refine mem_of_superset (Metric.isClosed_closedBall.isOpen_compl.mem_nhds hx) fun y hy ↦ ?_
        apply flatBump.zero_of_le_dist
        have hnot : ¬ dist y 0 ≤ 2 := by simpa [Metric.mem_closedBall] using hy
        exact (not_le.mp hnot).le
      rw [hev.deriv_eq]
      change deriv (fun _ : ℝ ↦ (0 : ℝ)) x ≤ max C 0
      rw [deriv_const]
      exact le_max_right C 0

/-- For `d = 2` and `θStar = 0`, the ReLU upper bound is `U = 0`, so `U + d = 2`; yet
`deriv (deriv flatTailLink) x = 0` for every `x ≥ 2`, showing that no `xStar ≥ U + d` with
`deriv (deriv flatTailLink) xStar < 0` exists. -/
theorem erratum6_secondDeriv_eq_zero :
    ∀ x : ℝ, (∑ i : Fin 2, max 0 ((0 : EuclideanSpace ℝ (Fin 2)) i)) + 2 ≤ x →
      deriv (deriv flatTailLink) x = 0 := by
  intro x hx
  have hsum0 : (∑ i : Fin 2, max 0 ((0 : EuclideanSpace ℝ (Fin 2)) i)) = 0 := by
    simp
  rw [hsum0, zero_add] at hx
  rw [deriv_flatTailLink]
  have hcont2 : Continuous (deriv flatBump) :=
    (flatBump.contDiff (n := (⊤ : ℕ∞))).continuous_deriv (by simp)
  have hclosed : IsClosed {y : ℝ | deriv flatBump y = 0} :=
    isClosed_singleton.preimage hcont2
  have hsub : Set.Ioi (2 : ℝ) ⊆ {y : ℝ | deriv flatBump y = 0} := by
    intro y hy
    have hev : flatBump =ᶠ[𝓝 y] 0 := by
      refine mem_of_superset (Ioi_mem_nhds hy) fun z hz ↦ ?_
      apply flatBump.zero_of_le_dist
      have hz' : (2 : ℝ) < z := hz
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith)]
      exact hz'.le
    exact hev.deriv_eq.trans (deriv_const y (0 : ℝ))
  have hcl : Set.Ici (2 : ℝ) ⊆ {y : ℝ | deriv flatBump y = 0} := by
    rw [← closure_Ioi (2 : ℝ)]
    exact hclosed.closure_subset_iff.mpr hsub
  exact hcl hx

/-- `flatTailLink` and its derivative `deriv flatTailLink` are differentiable everywhere. -/
theorem erratum6_twice_differentiable :
    Differentiable ℝ flatTailLink ∧ Differentiable ℝ (deriv flatTailLink) :=
  ⟨erratum6_contDiff.differentiable (by simp),
    (erratum6_contDiff.deriv' (n := ∞)).differentiable (by simp)⟩

/-- No point `xStar ≥ U + d = 2` satisfies `deriv (deriv flatTailLink) xStar < 0`. -/
theorem erratum6_no_neg_secondDeriv :
    ¬ ∃ xStar : ℝ,
      (∑ i : Fin 2, max 0 ((0 : EuclideanSpace ℝ (Fin 2)) i)) + 2 ≤ xStar ∧
        deriv (deriv flatTailLink) xStar < 0 := by
  rintro ⟨xStar, hx, hneg⟩
  rw [erratum6_secondDeriv_eq_zero xStar hx] at hneg
  exact lt_irrefl 0 hneg

end Papers.arxiv_2403_18127
