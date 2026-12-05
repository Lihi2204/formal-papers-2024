module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Emeric Bouin, Jérôme Coville, Xi Zhang,
"Acceleration or finite speed propagation in integro-differential equations with logarithmic Allee
effect", arXiv:2412.06505 (v1), https://arxiv.org/abs/2412.06505.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2412.06505/README.md.
-/

public import PaperLib.Analysis.PDE.NonlocalPropagation.Kernel
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2412_06505.Preliminaries

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Travelling-Wave Super-Solution Construction and Estimates (`arXiv:2412.06505v1`)

Formalization of Section 2 of Emeric Bouin, Jérôme Coville, and Xi Zhang, *Acceleration or finite
speed propagation in integro-differential equations with logarithmic Allee effect*
(`arXiv:2412.06505v1`), proved under standard Lean axioms:

- Smooth (`C^∞`, hence `C^2`), strictly decreasing super-solution profile `twSuperW β p L`
  matching `1 - exp x` on `(-∞, -1]` and `twCL β p L * x ^ p * exp (-x ^ β)` on `[L, +∞)`.
- Exact tail derivatives, asymptotic bounds (`exists_twSuperW_tail_asymp`), and tail convexity
  (`convexOn_twSuperW_Ici`).
- Uniform super-solution lemma (`exists_twSuperW_supersol`) for `1 / (α + 1) ≤ β < 1`,
  `p ≥ 2 - 2 * β`, and its full-range reduction `exists_twSuperW_supersol_of_ge` (`β ≥ 1/(α+1)`).

## Main declarations

- `Papers.«arxiv-2412.06505».TravellingWave.twCL`, `twTail`, `twTailDeriv`, `twTailDeriv2`,
  `twSuperW` and matching/regularity/monotonicity API (`twSuperW_eq_left`, `twSuperW_eq_right`,
  `contDiff_twSuperW`, `contDiff_two_twSuperW`, `deriv_twSuperW_neg`, `strictAnti_twSuperW`,
  `twSuperW_mem_Ioo`, `tendsto_twSuperW_atBot`, `tendsto_twSuperW_atTop`,
  `exists_twSuperW_deriv_bounds`).
- `Papers.«arxiv-2412.06505».TravellingWave.exists_twSuperW_tail_asymp`, `convexOn_twSuperW_Ici`,
  `exists_twSuperW_supersol`, `exists_twSuperW_supersol_of_ge`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory NonlocalPropagation Set
open scoped ContDiff Topology

namespace Papers.arxiv_2412_06505.TravellingWave

/-! ### Section 1: Tail Profile, Derivative Glue, and Smooth Super-Solution `twSuperW` -/

/-- Normalization coefficient `C_L = (1 / 2) * (1 - exp (-1)) * L ^ (-p) * exp (L ^ β)` matching
`twSuperW β p L L = (1 / 2) * (1 - exp (-1))`. -/
def twCL (β p L : ℝ) : ℝ := (1 / 2) * (1 - Real.exp (-1)) * L ^ (-p) * Real.exp (L ^ β)

theorem twCL_def (β p L : ℝ) :
    twCL β p L = (1 / 2) * (1 - Real.exp (-1)) * L ^ (-p) * Real.exp (L ^ β) := by rfl

private lemma one_sub_exp_neg_one_pos : 0 < 1 - Real.exp (-1) :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))

/-- Strict positivity of `twCL β p L` for `L > 0`. -/
theorem twCL_pos {β p L : ℝ} (hL : 0 < L) : 0 < twCL β p L := by
  have := one_sub_exp_neg_one_pos; have := Real.rpow_pos_of_pos hL (-p); rw [twCL_def]; positivity

/-- Right-tail profile `u₂(x) = C_L * x ^ p * exp (-x ^ β)` on `x > 0`. -/
def twTail (β p L x : ℝ) : ℝ := twCL β p L * x ^ p * Real.exp (-x ^ β)
theorem twTail_def (β p L x : ℝ) :
    twTail β p L x = twCL β p L * x ^ p * Real.exp (-x ^ β) := by rfl
@[simp, grind =] theorem twTail_apply (β p L x : ℝ) :
    twTail β p L x = twCL β p L * x ^ p * Real.exp (-x ^ β) := by rfl

/-- First derivative formula for the right tail `twTail β p L`. -/
def twTailDeriv (β p L x : ℝ) : ℝ :=
  twCL β p L * (p * x ^ (-β) - β) * x ^ (p + β - 1) * Real.exp (-x ^ β)
theorem twTailDeriv_def (β p L x : ℝ) : twTailDeriv β p L x =
    twCL β p L * (p * x ^ (-β) - β) * x ^ (p + β - 1) * Real.exp (-x ^ β) := by rfl

/-- Second derivative formula for the right tail `twTail β p L`. -/
def twTailDeriv2 (β p L x : ℝ) : ℝ :=
  twCL β p L * (p * (p - 1) * x ^ (-2 * β) - β * (2 * p + β - 1) * x ^ (-β) + β ^ 2) *
    x ^ (p + 2 * β - 2) * Real.exp (-x ^ β)
theorem twTailDeriv2_def (β p L x : ℝ) : twTailDeriv2 β p L x =
    twCL β p L * (p * (p - 1) * x ^ (-2 * β) - β * (2 * p + β - 1) * x ^ (-β) + β ^ 2) *
      x ^ (p + 2 * β - 2) * Real.exp (-x ^ β) := by rfl

/-- At `x = L > 0`, `twTail β p L L = (1 / 2) * (1 - exp (-1))`. -/
theorem twTail_self {β p L : ℝ} (hL : 0 < L) :
    twTail β p L L = (1 / 2) * (1 - Real.exp (-1)) := by
  rw [twTail_def, twCL_def]
  have h1 : L ^ (-p) * L ^ p = 1 := by rw [← Real.rpow_add hL, neg_add_cancel, Real.rpow_zero]
  have h2 : Real.exp (L ^ β) * Real.exp (-L ^ β) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  linear_combination (1 / 2 * (1 - Real.exp (-1)) * Real.exp (L ^ β) * Real.exp (-L ^ β)) * h1 +
    (1 / 2 * (1 - Real.exp (-1))) * h2

/-- Positivity of `twTail β p L x` for `L > 0` and `x > 0`. -/
theorem twTail_pos {β p L x : ℝ} (hL : 0 < L) (hx : 0 < x) : 0 < twTail β p L x := by
  rw [twTail_def]
  exact mul_pos (mul_pos (twCL_pos hL) (Real.rpow_pos_of_pos hx p)) (Real.exp_pos _)

/-- `HasDerivAt` for `twTail β p L` on `x > 0`. -/
theorem hasDerivAt_twTail {β p L x : ℝ} (hx : 0 < x) :
    HasDerivAt (twTail β p L) (twTailDeriv β p L x) x := by
  have hm := ((Real.hasDerivAt_rpow_const (x := x) (p := p) (Or.inl hx.ne')).const_mul
    (twCL β p L)).fun_mul (((Real.hasDerivAt_rpow_const (x := x) (p := β)
      (Or.inl hx.ne')).fun_neg).exp)
  rw [show (fun t : ℝ ↦ twCL β p L * t ^ p * Real.exp (-t ^ β)) = twTail β p L from
    funext fun t ↦ (twTail_def β p L t).symm] at hm
  convert hm using 1; rw [twTailDeriv_def]
  have hx1 : x ^ (-β) * x ^ (p + β - 1) = x ^ (p - 1) := by rw [← Real.rpow_add hx]; congr 1; ring
  have hx2 : x ^ p * x ^ (β - 1) = x ^ (p + β - 1) := by rw [← Real.rpow_add hx]; congr 1; ring
  linear_combination
    (twCL β p L * p * Real.exp (-x ^ β)) * hx1 + (twCL β p L * β * Real.exp (-x ^ β)) * hx2

/-- `HasDerivAt` for `twTailDeriv β p L` on `x > 0`. -/
theorem hasDerivAt_twTailDeriv {β p L x : ℝ} (hx : 0 < x) :
    HasDerivAt (twTailDeriv β p L) (twTailDeriv2 β p L x) x := by
  let h : ℝ → ℝ := fun t ↦
    (twCL β p L * p * t ^ (p - 1) - twCL β p L * β * t ^ (p + β - 1)) * Real.exp (-t ^ β)
  have hdh : HasDerivAt h (twTailDeriv2 β p L x) x := by
    convert (((Real.hasDerivAt_rpow_const (x := x) (p := p - 1) (Or.inl hx.ne')).const_mul
      (twCL β p L * p)).fun_sub ((Real.hasDerivAt_rpow_const (x := x) (p := p + β - 1)
      (Or.inl hx.ne')).const_mul (twCL β p L * β))).fun_mul
      (((Real.hasDerivAt_rpow_const (x := x) (p := β) (Or.inl hx.ne')).fun_neg).exp) using 1
    rw [twTailDeriv2_def]
    have ha : x ^ (-2 * β) * x ^ (p + 2 * β - 2) = x ^ (p - 1 - 1) := by
      rw [← Real.rpow_add hx]; congr 1; ring
    have hb : x ^ (-β) * x ^ (p + 2 * β - 2) = x ^ (p + β - 1 - 1) := by
      rw [← Real.rpow_add hx]; congr 1; ring
    have hc : x ^ (p - 1) * x ^ (β - 1) = x ^ (p + β - 1 - 1) := by
      rw [← Real.rpow_add hx]; congr 1; ring
    have hd : x ^ (p + β - 1) * x ^ (β - 1) = x ^ (p + 2 * β - 2) := by
      rw [← Real.rpow_add hx]; congr 1; ring
    linear_combination (twCL β p L * p * (p - 1) * Real.exp (-x ^ β)) * ha -
      (twCL β p L * β * (2 * p + β - 1) * Real.exp (-x ^ β)) * hb +
      (twCL β p L * β * p * Real.exp (-x ^ β)) * hc -
      (twCL β p L * β ^ 2 * Real.exp (-x ^ β)) * hd
  refine hdh.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with t (ht : 0 < t); rw [twTailDeriv_def]
  have h1 : t ^ (-β) * t ^ (p + β - 1) = t ^ (p - 1) := by rw [← Real.rpow_add ht]; congr 1; ring
  dsimp only [h]; linear_combination (twCL β p L * p * Real.exp (-t ^ β)) * h1

private lemma contDiffAt_twTailDeriv {β p L x : ℝ} (hx : 0 < x) :
    ContDiffAt ℝ ∞ (twTailDeriv β p L) x :=
  ((((contDiffAt_const (c := twCL β p L)).mul
    (((contDiffAt_const (c := p)).mul (Real.contDiffAt_rpow_const_of_ne hx.ne')).sub
      (contDiffAt_const (c := β)))).mul
    (Real.contDiffAt_rpow_const_of_ne hx.ne')).mul
    (Real.contDiff_exp.contDiffAt.comp x (Real.contDiffAt_rpow_const_of_ne hx.ne').neg)
    |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ twTailDeriv_def β p L t))

/-- Left cutoff `1 - χ(4 * (x + 1))`, equal to `1` on `(-∞, -1]` and `0` on `[-3/4, +∞)`. -/
def twLeftCut (x : ℝ) : ℝ := 1 - Real.smoothTransition (4 * (x + 1))
theorem twLeftCut_def (x : ℝ) : twLeftCut x = 1 - Real.smoothTransition (4 * (x + 1)) := by rfl

/-- Right cutoff `χ(4 * (x - (L - 1 / 4)))`, equal to `0` on `(-∞, L - 1/4]` and `1` on
`[L, +∞)`. -/
def twRightCut (L x : ℝ) : ℝ := Real.smoothTransition (4 * (x - (L - 1 / 4)))
theorem twRightCut_def (L x : ℝ) :
    twRightCut L x = Real.smoothTransition (4 * (x - (L - 1 / 4))) := by rfl

/-- Smooth base derivative matching `-exp x` on `(-∞, -1]`, vanishing on `[-3/4, L - 1/4]`,
and matching `twTailDeriv β p L x` on `[L, +∞)`. -/
def twBaseDeriv (β p L x : ℝ) : ℝ :=
  twLeftCut x * (-Real.exp x) + twRightCut L x * twTailDeriv β p L x
theorem twBaseDeriv_def (β p L x : ℝ) : twBaseDeriv β p L x =
    twLeftCut x * (-Real.exp x) + twRightCut L x * twTailDeriv β p L x := by rfl

/-- Smooth interior bump supported on `[-1, L]`, strictly positive on `(-1, L)`, equal to `1` on
`[-1/2, L - 1/2]`. -/
def twBump (L x : ℝ) : ℝ :=
  Real.smoothTransition (2 * (x + 1)) * (1 - Real.smoothTransition (2 * (x - (L - 1 / 2))))
theorem twBump_def (L x : ℝ) : twBump L x = Real.smoothTransition (2 * (x + 1)) *
    (1 - Real.smoothTransition (2 * (x - (L - 1 / 2)))) := by rfl

/-- Integral weight normalizing `g = g₀ - c * b` so that
`∫_{-1}^L g(t) dt = -(1 / 2) * (1 - exp (-1))`. -/
def twBumpScale (β p L : ℝ) : ℝ :=
  ((1 / 2) * (1 - Real.exp (-1)) + ∫ t in (-1 : ℝ)..L, twBaseDeriv β p L t) /
    ∫ t in (-1 : ℝ)..L, twBump L t
theorem twBumpScale_def (β p L : ℝ) : twBumpScale β p L =
    ((1 / 2) * (1 - Real.exp (-1)) + ∫ t in (-1 : ℝ)..L, twBaseDeriv β p L t) /
      ∫ t in (-1 : ℝ)..L, twBump L t := by rfl

/-- Globally smooth derivative profile `g(x) = g₀(x) - c * b(x)`. -/
def twSuperWDeriv (β p L x : ℝ) : ℝ :=
  twBaseDeriv β p L x - twBumpScale β p L * twBump L x
theorem twSuperWDeriv_def (β p L x : ℝ) :
    twSuperWDeriv β p L x = twBaseDeriv β p L x - twBumpScale β p L * twBump L x := by rfl

/-- Smooth decreasing super-solution profile `w(x) = (1 - exp (-1)) + ∫_{-1}^x g(t) dt`. -/
def twSuperW (β p L x : ℝ) : ℝ :=
  (1 - Real.exp (-1)) + ∫ t in (-1 : ℝ)..x, twSuperWDeriv β p L t
theorem twSuperW_def (β p L x : ℝ) :
    twSuperW β p L x = (1 - Real.exp (-1)) + ∫ t in (-1 : ℝ)..x, twSuperWDeriv β p L t := by rfl

/-! ### Section 2: Regularity, Endpoint Matching, Strict Monotonicity, and Range of `twSuperW` -/

private lemma contDiff_twLeftCut : ContDiff ℝ ∞ twLeftCut := by
  rw [show twLeftCut = fun x ↦ 1 - Real.smoothTransition (4 * (x + 1)) from funext twLeftCut_def]
  exact contDiff_const.sub
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.add contDiff_const)))

private lemma contDiff_twRightCut (L : ℝ) : ContDiff ℝ ∞ (twRightCut L) := by
  rw [show twRightCut L = fun x ↦ Real.smoothTransition (4 * (x - (L - 1 / 4))) from
    funext (twRightCut_def L)]
  exact Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))

private lemma contDiff_twBump (L : ℝ) : ContDiff ℝ ∞ (twBump L) := by
  rw [show twBump L = fun x ↦ Real.smoothTransition (2 * (x + 1)) *
      (1 - Real.smoothTransition (2 * (x - (L - 1 / 2)))) from funext (twBump_def L)]
  exact (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.add contDiff_const)))
    |>.mul (contDiff_const.sub (Real.smoothTransition.contDiff.comp
      (contDiff_const.mul (contDiff_id.sub contDiff_const))))

private lemma twLeftCut_eq_one {x : ℝ} (hx : x ≤ -1) : twLeftCut x = 1 := by
  rw [twLeftCut_def, Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]
private lemma twLeftCut_eq_zero {x : ℝ} (hx : -3 / 4 ≤ x) : twLeftCut x = 0 := by
  rw [twLeftCut_def, Real.smoothTransition.one_of_one_le (by linarith), sub_self]
private lemma twRightCut_eq_zero {L x : ℝ} (hx : x ≤ L - 1 / 4) : twRightCut L x = 0 := by
  rw [twRightCut_def, Real.smoothTransition.zero_of_nonpos (by linarith)]
private lemma twRightCut_eq_one {L x : ℝ} (hx : L ≤ x) : twRightCut L x = 1 := by
  rw [twRightCut_def, Real.smoothTransition.one_of_one_le (by linarith)]
private lemma twBump_nonneg (L x : ℝ) : 0 ≤ twBump L x := by
  rw [twBump_def]
  exact mul_nonneg (Real.smoothTransition.nonneg _)
    (sub_nonneg.mpr (Real.smoothTransition.le_one _))
private lemma twBump_eq_zero_left {L x : ℝ} (hx : x ≤ -1) : twBump L x = 0 := by
  rw [twBump_def, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
private lemma twBump_eq_zero_right {L x : ℝ} (hx : L ≤ x) : twBump L x = 0 := by
  rw [twBump_def, Real.smoothTransition.one_of_one_le (x := 2 * (x - (L - 1 / 2))) (by linarith),
    sub_self, mul_zero]

private lemma contDiff_twBaseDeriv {β p L : ℝ} (hL : 1 ≤ L) :
    ContDiff ℝ ∞ (twBaseDeriv β p L) := by
  rw [contDiff_iff_contDiffAt]; intro x
  have hright : ContDiffAt ℝ ∞ (fun t : ℝ ↦ twRightCut L t * twTailDeriv β p L t) x := by
    by_cases hx : x < L - 1 / 4
    · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq <| by
        filter_upwards [Iio_mem_nhds hx] with t (ht : t < L - 1 / 4)
        simp [twRightCut_eq_zero ht.le]
    · push Not at hx
      exact (contDiff_twRightCut L).contDiffAt.mul (contDiffAt_twTailDeriv (by linarith))
  exact ((contDiff_twLeftCut.contDiffAt.mul Real.contDiff_exp.neg.contDiffAt).add hright)
    |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ twBaseDeriv_def β p L t)

/-- For `L ≥ 1`, `twSuperWDeriv β p L` is `C^∞` on all of `ℝ`. -/
theorem contDiff_twSuperWDeriv {β p L : ℝ} (hL : 1 ≤ L) :
    ContDiff ℝ ∞ (twSuperWDeriv β p L) := by
  rw [show twSuperWDeriv β p L = fun x ↦ twBaseDeriv β p L x - twBumpScale β p L * twBump L x from
    funext (twSuperWDeriv_def β p L)]
  exact (contDiff_twBaseDeriv (β := β) (p := p) hL).sub
    ((contDiff_const (c := twBumpScale β p L)).mul (contDiff_twBump L))

/-- For `L ≥ 1`, `twSuperW β p L` has derivative `twSuperWDeriv β p L` everywhere on `ℝ`. -/
theorem hasDerivAt_twSuperW {β p L : ℝ} (hL : 1 ≤ L) (x : ℝ) :
    HasDerivAt (twSuperW β p L) (twSuperWDeriv β p L x) x := by
  have hc := (contDiff_twSuperWDeriv (β := β) (p := p) hL).continuous
  exact ((intervalIntegral.integral_hasStrictDerivAt_right (hc.intervalIntegrable (-1) x)
    (hc.stronglyMeasurableAtFilter volume (𝓝 x)) hc.continuousAt).hasDerivAt.const_add
    (1 - Real.exp (-1))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun u ↦ (twSuperW_def β p L u).symm)

/-- For `L ≥ 1`, `deriv (twSuperW β p L) = twSuperWDeriv β p L`. -/
theorem deriv_twSuperW_eq {β p L : ℝ} (hL : 1 ≤ L) :
    deriv (twSuperW β p L) = twSuperWDeriv β p L := funext fun x ↦ (hasDerivAt_twSuperW hL x).deriv

/-- For `L ≥ 1`, `twSuperW β p L` is `C^∞` on `ℝ`. -/
theorem contDiff_twSuperW {β p L : ℝ} (hL : 1 ≤ L) : ContDiff ℝ ∞ (twSuperW β p L) :=
  contDiff_infty_iff_deriv.mpr ⟨fun x ↦ (hasDerivAt_twSuperW hL x).differentiableAt,
    (deriv_twSuperW_eq hL).symm ▸ contDiff_twSuperWDeriv hL⟩

/-- For `L ≥ 1`, `twSuperW β p L` is `C^2` on `ℝ`. -/
theorem contDiff_two_twSuperW {β p L : ℝ} (hL : 1 ≤ L) : ContDiff ℝ 2 (twSuperW β p L) :=
  (contDiff_twSuperW hL).of_le (by simp)

private lemma one_le_integral_twBump {L : ℝ} (hL : 1 ≤ L) :
    1 ≤ ∫ t in (-1 : ℝ)..L, twBump L t := by
  have hc := (contDiff_twBump L).continuous
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) (-1) (-1 / 2))
    (hc.intervalIntegrable (μ := volume) (-1 / 2) L)
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) (-1 / 2) (L - 1 / 2))
    (hc.intervalIntegrable (μ := volume) (L - 1 / 2) L)
  have hnn1 : 0 ≤ ∫ t in (-1 : ℝ)..(-1 / 2), twBump L t :=
    intervalIntegral.integral_nonneg (by norm_num) fun t _ ↦ twBump_nonneg L t
  have hnn3 : 0 ≤ ∫ t in (L - 1 / 2)..L, twBump L t :=
    intervalIntegral.integral_nonneg (by linarith) fun t _ ↦ twBump_nonneg L t
  have hmid : ∫ t in (-1 / 2 : ℝ)..(L - 1 / 2), twBump L t = L := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (1 : ℝ)) fun t ht ↦ by
      rw [Set.uIcc_of_le (by linarith)] at ht
      rw [twBump_def, Real.smoothTransition.one_of_one_le (by linarith [ht.1]),
        Real.smoothTransition.zero_of_nonpos (by linarith [ht.2])]; ring,
      intervalIntegral.integral_const, smul_eq_mul]; ring
  linarith

private lemma integral_twSuperWDeriv_Icc {β p L : ℝ} (hL : 1 ≤ L) :
    ∫ t in (-1 : ℝ)..L, twSuperWDeriv β p L t = -(1 / 2) * (1 - Real.exp (-1)) := by
  have hb_pos := lt_of_lt_of_le zero_lt_one (one_le_integral_twBump hL)
  rw [show twSuperWDeriv β p L = fun t ↦ twBaseDeriv β p L t - twBumpScale β p L * twBump L t from
      funext (twSuperWDeriv_def β p L), intervalIntegral.integral_sub
    ((contDiff_twBaseDeriv (β := β) (p := p) hL).continuous.intervalIntegrable (μ := volume) (-1) L)
    (((contDiff_twBump L).continuous.const_mul (twBumpScale β p L)).intervalIntegrable
      (μ := volume) (-1) L),
    intervalIntegral.integral_const_mul, twBumpScale_def, div_mul_cancel₀ _ hb_pos.ne']; ring

/-- On `(-∞, -1]`, `twSuperWDeriv β p L x = -exp x` for `L ≥ 1`. -/
theorem twSuperWDeriv_eq_left {β p L x : ℝ} (hL : 1 ≤ L) (hx : x ≤ -1) :
    twSuperWDeriv β p L x = -Real.exp x := by
  rw [twSuperWDeriv_def, twBaseDeriv_def, twLeftCut_eq_one hx,
    twRightCut_eq_zero (by linarith), twBump_eq_zero_left hx]; ring

/-- On `[L, +∞)`, `twSuperWDeriv β p L x = twTailDeriv β p L x` for `L ≥ 1`. -/
theorem twSuperWDeriv_eq_right {β p L x : ℝ} (hL : 1 ≤ L) (hx : L ≤ x) :
    twSuperWDeriv β p L x = twTailDeriv β p L x := by
  rw [twSuperWDeriv_def, twBaseDeriv_def, twLeftCut_eq_zero (by linarith),
    twRightCut_eq_one hx, twBump_eq_zero_right hx]; ring

/-- Exact left-half-line identity: `twSuperW β p L x = 1 - exp x` for `x ≤ -1` (when `L ≥ 1`). -/
theorem twSuperW_eq_left {β p L x : ℝ} (hL : 1 ≤ L) (hx : x ≤ -1) :
    twSuperW β p L x = 1 - Real.exp x := by
  rw [twSuperW_def]
  have hc := intervalIntegral.integral_congr (a := -1) (b := x) (μ := volume)
    (f := twSuperWDeriv β p L) (g := fun t : ℝ ↦ -Real.exp t) fun t ht ↦ by
      rw [Set.uIcc_of_ge hx] at ht; exact twSuperWDeriv_eq_left hL ht.2
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ ↦ 1 - Real.exp t)
    (f' := fun t : ℝ ↦ -Real.exp t) (a := -1) (b := x)
    (fun t _ ↦ by convert (hasDerivAt_const t (1 : ℝ)).sub (Real.hasDerivAt_exp t) using 1; ring)
    (Real.continuous_exp.neg.intervalIntegrable (-1) x)
  rw [hc, hf]; ring

/-- Exact right-half-line identity: `twSuperW β p L x = twCL β p L * x ^ p * exp (-x ^ β)` for
`x ≥ L` (when `L ≥ 1`). -/
theorem twSuperW_eq_right {β p L x : ℝ} (hL : 1 ≤ L) (hx : L ≤ x) :
    twSuperW β p L x = twCL β p L * x ^ p * Real.exp (-x ^ β) := by
  rw [twSuperW_def]
  have hc := (contDiff_twSuperWDeriv (β := β) (p := p) hL).continuous
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) (-1) L) (hc.intervalIntegrable (μ := volume) L x),
    integral_twSuperWDeriv_Icc hL,
    intervalIntegral.integral_congr (g := twTailDeriv β p L) fun t ht ↦ by
      rw [Set.uIcc_of_le hx] at ht; exact twSuperWDeriv_eq_right hL ht.1,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := twTail β p L)
      (fun t ht ↦ by rw [Set.uIcc_of_le hx] at ht; exact hasDerivAt_twTail (by linarith [ht.1]))
      (ContinuousOn.intervalIntegrable <| by
        rw [Set.uIcc_of_le hx]; exact fun t ht ↦
          (contDiffAt_twTailDeriv (by linarith [ht.1])).continuousAt.continuousWithinAt),
    twTail_self (by linarith), twTail_def]; ring

/-- Exact first derivative on `(-∞, -1]` for `L ≥ 1`. -/
theorem deriv_twSuperW_eq_left {β p L x : ℝ} (hL : 1 ≤ L) (hx : x ≤ -1) :
    deriv (twSuperW β p L) x = -Real.exp x := by
  rw [deriv_twSuperW_eq hL, twSuperWDeriv_eq_left hL hx]

/-- Exact second derivative on `(-∞, -1)` for `L ≥ 1`. -/
theorem deriv_deriv_twSuperW_eq_left {β p L x : ℝ} (hL : 1 ≤ L) (hx : x < -1) :
    deriv (deriv (twSuperW β p L)) x = -Real.exp x := by
  have hev : deriv (twSuperW β p L) =ᶠ[𝓝 x] fun t ↦ -Real.exp t := by
    filter_upwards [Iio_mem_nhds hx] with t (ht : t < -1); exact deriv_twSuperW_eq_left hL ht.le
  rw [hev.deriv_eq]; exact (Real.hasDerivAt_exp x).neg.deriv

/-- Exact first derivative on `[L, +∞)` for `L ≥ 1`. -/
theorem deriv_twSuperW_eq_right {β p L x : ℝ} (hL : 1 ≤ L) (hx : L ≤ x) :
    deriv (twSuperW β p L) x = twTailDeriv β p L x := by
  rw [deriv_twSuperW_eq hL, twSuperWDeriv_eq_right hL hx]

/-- Exact second derivative on `[L, +∞)` for `L ≥ 1`. -/
theorem deriv_deriv_twSuperW_eq_right {β p L x : ℝ} (hL : 1 ≤ L) (hx : L ≤ x) :
    deriv (deriv (twSuperW β p L)) x = twTailDeriv2 β p L x := by
  have hd_gt : ∀ z, L < z → deriv (deriv (twSuperW β p L)) z = twTailDeriv2 β p L z := fun z hz ↦ by
    have hev : deriv (twSuperW β p L) =ᶠ[𝓝 z] twTailDeriv β p L := by
      filter_upwards [Ioi_mem_nhds hz] with t (ht : L < t); exact deriv_twSuperW_eq_right hL ht.le
    rw [hev.deriv_eq]; exact (hasDerivAt_twTailDeriv (by linarith)).deriv
  rcases eq_or_lt_of_le hx with rfl | hgt
  · have ht1 : Tendsto (deriv (deriv (twSuperW β p L))) (𝓝[>] L)
        (𝓝 (deriv (deriv (twSuperW β p L)) L)) :=
      ((contDiff_two_twSuperW (β := β) (p := p) hL).deriv'.continuous_deriv le_rfl
        |>.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
    have hLne : L ≠ 0 := by linarith
    have hca : ContinuousAt (twTailDeriv2 β p L) L :=
      ((((continuousAt_const (y := twCL β p L)).mul
        ((((continuousAt_const (y := p * (p - 1))).mul
            (Real.continuousAt_rpow_const L (-2 * β) (Or.inl hLne))).sub
          ((continuousAt_const (y := β * (2 * p + β - 1))).mul
            (Real.continuousAt_rpow_const L (-β) (Or.inl hLne)))).add
          (continuousAt_const (y := β ^ 2)))).mul
        (Real.continuousAt_rpow_const L (p + 2 * β - 2) (Or.inl hLne))).mul
        (Real.continuous_exp.continuousAt.comp
          (Real.continuousAt_rpow_const L β (Or.inl hLne)).neg)).congr
        (Filter.Eventually.of_forall fun t ↦ (twTailDeriv2_def β p L t).symm)
    refine tendsto_nhds_unique (ht1.congr' ?_) (hca.tendsto.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with z (hz : L < z); exact hd_gt z hz
  · exact hd_gt x hgt

private lemma twTailDeriv_neg {β p L x : ℝ} (hβ : 0 < β) (hp : 0 < p) (hL : 0 < L)
    (hx : (p / β) ^ (1 / β) < x) : twTailDeriv β p L x < 0 := by
  have hx_pos : 0 < x := lt_of_le_of_lt (Real.rpow_nonneg (div_pos hp hβ).le _) hx
  have hxβ : p / β < x ^ β := by
    have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg (div_pos hp hβ).le _) hx hβ
    rwa [← Real.rpow_mul (div_pos hp hβ).le, one_div_mul_cancel hβ.ne', Real.rpow_one] at hpow
  have hneg : p * x ^ (-β) - β < 0 := by
    rw [Real.rpow_neg hx_pos.le, sub_lt_zero, ← div_eq_mul_inv,
      div_lt_iff₀ (Real.rpow_pos_of_pos hx_pos β)]
    linarith [(div_lt_iff₀ hβ).mp hxβ]
  rw [twTailDeriv_def]
  have : 0 < twCL β p L * x ^ (p + β - 1) * Real.exp (-x ^ β) :=
    mul_pos (mul_pos (twCL_pos hL) (Real.rpow_pos_of_pos hx_pos _)) (Real.exp_pos _)
  nlinarith

private lemma left_bump_margin :
    (1 / 4 : ℝ) * Real.exp (-3 / 4) < (1 / 2) * (1 - Real.exp (-1)) := by
  have he1 : (5 / 2 : ℝ) ≤ Real.exp 1 := by
    have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num) 3
    simp [Finset.sum_range_succ, Nat.factorial] at h; linarith
  have he_neg1 : Real.exp (-1) ≤ 2 / 5 := by
    rw [Real.exp_neg]; exact (inv_le_comm₀ (Real.exp_pos 1) (by norm_num)).mpr (by linarith)
  have he_neg34 : Real.exp (-3 / 4) ≤ 4 / 7 := by
    rw [show (-3 / 4 : ℝ) = -(3 / 4) by ring, Real.exp_neg]
    exact (inv_le_comm₀ (Real.exp_pos _) (by norm_num)).mpr
      (by linarith [Real.add_one_le_exp (3 / 4 : ℝ)])
  linarith

/-- For `β ∈ (0, 1)` and `p > 0`, `twBumpScale β p L > 0` and `twTailDeriv β p L < 0` on
`[L - 1/4, +∞)` for all sufficiently large `L`. -/
theorem exists_L_twBumpScale_pos {β p : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) (hp : 0 < p) :
    ∃ L_min ≥ max 2 ((p / β) ^ (1 / β) + 1), ∀ L ≥ L_min,
      0 < twBumpScale β p L ∧ (∀ x ≥ L - 1 / 4, twTailDeriv β p L x < 0) := by
  have htend : Tendsto (fun L : ℝ ↦ (1 / 8) * (1 - Real.exp (-1)) * β * Real.exp 1 *
      (L / 2) ^ (β - 1)) atTop (nhds 0) := by
    have hhalf : Tendsto (fun L : ℝ ↦ L / 2) atTop atTop := by
      simpa [div_eq_mul_inv] using
        Filter.Tendsto.atTop_mul_const (by norm_num : (0 : ℝ) < 2⁻¹) tendsto_id
    simpa using (((tendsto_rpow_neg_atTop (sub_pos.mpr hβ₁)).comp hhalf).congr fun _ ↦ by
      simp [show -(1 - β) = β - 1 by ring]).const_mul
      ((1 / 8) * (1 - Real.exp (-1)) * β * Real.exp 1)
  rcases Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds (sub_pos.mpr left_bump_margin)))
    with ⟨L_a, hLa⟩
  refine ⟨max L_a (max 2 ((p / β) ^ (1 / β) + 1)), le_max_right _ _, fun L hL ↦ ?_⟩
  have hL_a : L_a ≤ L := (le_max_left _ _).trans hL
  have hL2 : 2 ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have hLpβ : (p / β) ^ (1 / β) + 1 ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans hL)
  have hL1 : 1 ≤ L := by linarith
  have hneg_tail : ∀ x ≥ L - 1 / 4, twTailDeriv β p L x < 0 := fun x hx ↦
    twTailDeriv_neg hβ₀ hp (by linarith) (by linarith)
  refine ⟨?_, hneg_tail⟩; rw [twBumpScale_def]
  refine div_pos ?_ (lt_of_lt_of_le zero_lt_one (one_le_integral_twBump hL1))
  have hc_b := (contDiff_twBaseDeriv (β := β) (p := p) hL1).continuous
  have hsp1 := intervalIntegral.integral_add_adjacent_intervals
    (hc_b.intervalIntegrable (μ := volume) (-1) (-3 / 4))
    (hc_b.intervalIntegrable (μ := volume) (-3 / 4) L)
  have hsp2 := intervalIntegral.integral_add_adjacent_intervals
    (hc_b.intervalIntegrable (μ := volume) (-3 / 4) (L - 1 / 4))
    (hc_b.intervalIntegrable (μ := volume) (L - 1 / 4) L)
  have hI1 : -(1 / 4) * Real.exp (-3 / 4) ≤ ∫ t in (-1 : ℝ)..(-3 / 4), twBaseDeriv β p L t := by
    rw [intervalIntegral.integral_congr (g := fun t ↦ twLeftCut t * (-Real.exp t)) fun t ht ↦ by
        rw [Set.uIcc_of_le (by norm_num)] at ht
        rw [twBaseDeriv_def, twRightCut_eq_zero (by linarith [ht.2]), zero_mul, add_zero],
      ← show ∫ _ in (-1 : ℝ)..(-3 / 4), (-(Real.exp (-3 / 4))) = -(1 / 4) * Real.exp (-3 / 4) by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring]
    refine intervalIntegral.integral_mono_on (by norm_num) (continuous_const.intervalIntegrable _ _)
      ((contDiff_twLeftCut.continuous.mul Real.continuous_exp.neg).intervalIntegrable _ _)
      fun t ht ↦ by
        have h1 : twLeftCut t ≤ 1 := by
          rw [twLeftCut_def]; linarith [Real.smoothTransition.nonneg (4 * (t + 1))]
        linarith [mul_le_mul h1 (Real.exp_le_exp.mpr ht.2) (Real.exp_nonneg t) zero_le_one]
  have hI2 : ∫ t in (-3 / 4 : ℝ)..(L - 1 / 4), twBaseDeriv β p L t = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ by
      rw [Set.uIcc_of_le (by linarith)] at ht
      rw [twBaseDeriv_def, twLeftCut_eq_zero ht.1, twRightCut_eq_zero ht.2]; ring,
      intervalIntegral.integral_zero]
  let M_r : ℝ := (1 / 2) * (1 - Real.exp (-1)) * β * Real.exp 1 * (L / 2) ^ (β - 1)
  have hI3 : -(1 / 4) * M_r ≤ ∫ t in (L - 1 / 4)..L, twBaseDeriv β p L t := by
    rw [← show ∫ _ in (L - 1 / 4)..L, (-M_r) = -(1 / 4) * M_r by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring]
    refine intervalIntegral.integral_mono_on (by linarith) (continuous_const.intervalIntegrable _ _)
      (hc_b.intervalIntegrable _ _) fun t ht ↦ ?_
    rw [twBaseDeriv_def, twLeftCut_eq_zero (by linarith [ht.1]), zero_mul, zero_add]
    have ht_pos : 0 < t := by linarith [ht.1]
    have hL_pos : 0 < L := by linarith
    have hcut_bd : twTailDeriv β p L t ≤ twRightCut L t * twTailDeriv β p L t := by
      have hrc1 : twRightCut L t ≤ 1 := by rw [twRightCut_def]; exact Real.smoothTransition.le_one _
      linarith [mul_nonneg (sub_nonneg.mpr hrc1) (neg_nonneg.mpr (hneg_tail t ht.1).le)]
    have htail_ge : -M_r ≤ twTailDeriv β p L t := by
      rw [twTailDeriv_def, twCL_def]
      have ht_split : t ^ (p + β - 1) = t ^ p * t ^ (β - 1) := by
        rw [← Real.rpow_add ht_pos]; congr 1; ring
      have htL_pow : L ^ (-p) * t ^ p ≤ 1 := by
        rw [Real.rpow_neg hL_pos.le, ← div_eq_inv_mul, div_le_one (Real.rpow_pos_of_pos hL_pos p)]
        exact Real.rpow_le_rpow ht_pos.le ht.2 hp.le
      have hexp_bd : Real.exp (L ^ β) * Real.exp (-t ^ β) ≤ Real.exp 1 := by
        rw [← Real.exp_add, ← sub_eq_add_neg]
        have hsub := rpow_sub_ge_sub_rpow ht_pos.le ht.2 hβ₀.le hβ₁.le
        have hlt1 : (L - t) ^ β ≤ 1 :=
          Real.rpow_le_one (sub_nonneg.mpr ht.2) (by linarith [ht.1]) hβ₀.le
        exact Real.exp_le_exp.mpr (by linarith)
      have hprod_le : L ^ (-p) * t ^ p * (Real.exp (L ^ β) * Real.exp (-t ^ β)) * t ^ (β - 1) ≤
          1 * Real.exp 1 * (L / 2) ^ (β - 1) :=
        mul_le_mul (mul_le_mul htL_pow hexp_bd (by positivity) zero_le_one)
          (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith [ht.1]) (by linarith))
          (Real.rpow_nonneg ht_pos.le _) (by positivity)
      have h1 := mul_le_mul_of_nonneg_right
        (show -β ≤ p * t ^ (-β) - β by
          linarith [mul_nonneg hp.le (Real.rpow_nonneg ht_pos.le (-β))])
        (show 0 ≤ twCL β p L * t ^ (p + β - 1) * Real.exp (-t ^ β) by
          have := twCL_pos (β := β) (p := p) hL_pos; positivity)
      rw [twCL_def] at h1
      have h3 := mul_le_mul_of_nonneg_left hprod_le
        (show 0 ≤ 1 / 2 * (1 - Real.exp (-1)) * β by have := one_sub_exp_neg_one_pos; positivity)
      have h2 : -(1 / 2 * (1 - Real.exp (-1)) * β * (L ^ (-p) * t ^ p *
          (Real.exp (L ^ β) * Real.exp (-t ^ β)) * t ^ (β - 1))) =
          1 / 2 * (1 - Real.exp (-1)) * L ^ (-p) * Real.exp (L ^ β) * (-β) *
            t ^ (p + β - 1) * Real.exp (-t ^ β) := by rw [ht_split]; ring
      dsimp only [M_r]; linarith
    linarith
  have hsmall := hLa L hL_a; dsimp only [M_r] at hI3; linarith

/-- Strictly negative derivative of `twSuperW β p L` everywhere on `ℝ`. -/
theorem deriv_twSuperW_neg {β p L : ℝ} (hL : 1 ≤ L) (hc : 0 < twBumpScale β p L)
    (htail : ∀ x ≥ L - 1 / 4, twTailDeriv β p L x < 0) (x : ℝ) :
    deriv (twSuperW β p L) x < 0 := by
  rw [deriv_twSuperW_eq hL, twSuperWDeriv_def, twBaseDeriv_def]
  have h1 : twLeftCut x * (-Real.exp x) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
    (by rw [twLeftCut_def]; linarith [Real.smoothTransition.le_one (4 * (x + 1))])
    (neg_nonpos.mpr (Real.exp_nonneg x))
  have h2 : twRightCut L x * twTailDeriv β p L x ≤ 0 := by
    by_cases hx : x ≤ L - 1 / 4
    · rw [twRightCut_eq_zero hx, zero_mul]
    · exact mul_nonpos_of_nonneg_of_nonpos
        (by rw [twRightCut_def]; exact Real.smoothTransition.nonneg _)
        (htail x (le_of_not_ge hx)).le
  rcases le_or_gt x (-1) with hx1 | hx1
  · rw [twLeftCut_eq_one hx1, twRightCut_eq_zero (by linarith), twBump_eq_zero_left hx1]
    linarith [Real.exp_pos x]
  · rcases lt_or_ge x L with hx2 | hx2
    · have hb : 0 < twBump L x := by
        rw [twBump_def]; exact mul_pos (Real.smoothTransition.pos_of_pos (by linarith))
          (sub_pos.mpr (Real.smoothTransition.lt_one_of_lt_one (by linarith)))
      linarith [mul_pos hc hb]
    · rw [twLeftCut_eq_zero (by linarith), twRightCut_eq_one hx2, twBump_eq_zero_right hx2]
      linarith [htail x (by linarith)]

/-- Strict antitonicity of `twSuperW β p L` on `ℝ`. -/
theorem strictAnti_twSuperW {β p L : ℝ} (hL : 1 ≤ L) (hc : 0 < twBumpScale β p L)
    (htail : ∀ x ≥ L - 1 / 4, twTailDeriv β p L x < 0) : StrictAnti (twSuperW β p L) :=
  strictAnti_of_deriv_neg (deriv_twSuperW_neg hL hc htail)

private lemma tendsto_rpow_mul_exp_neg_rpow_atTop {β : ℝ} (hβ : 0 < β) (q : ℝ) :
    Tendsto (fun x : ℝ ↦ x ^ q * Real.exp (-x ^ β)) atTop (nhds 0) := by
  refine ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (q / β) 1 zero_lt_one).comp
    (tendsto_rpow_atTop hβ)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [Function.comp_apply, ← Real.rpow_mul hx.le, mul_div_cancel₀ q hβ.ne', neg_one_mul]

/-- Left limit `twSuperW β p L x → 1` as `x → -∞`. -/
theorem tendsto_twSuperW_atBot {β p L : ℝ} (hL : 1 ≤ L) :
    Tendsto (twSuperW β p L) atBot (nhds 1) := by
  refine (show Tendsto (fun x : ℝ ↦ 1 - Real.exp x) atBot (nhds 1) by
    simpa using tendsto_const_nhds.sub Real.tendsto_exp_atBot).congr' ?_
  filter_upwards [eventually_le_atBot (-1 : ℝ)] with x hx; exact (twSuperW_eq_left hL hx).symm

/-- Right limit `twSuperW β p L x → 0` as `x → +∞` (for `β > 0`). -/
theorem tendsto_twSuperW_atTop {β p L : ℝ} (hβ : 0 < β) (hL : 1 ≤ L) :
    Tendsto (twSuperW β p L) atTop (nhds 0) := by
  refine (show Tendsto (fun x : ℝ ↦ twCL β p L * x ^ p * Real.exp (-x ^ β)) atTop (nhds 0) by
    simpa [mul_assoc] using
      (tendsto_rpow_mul_exp_neg_rpow_atTop hβ p).const_mul (twCL β p L)).congr' ?_
  filter_upwards [eventually_ge_atTop L] with x hx; exact (twSuperW_eq_right hL hx).symm

/-- Strict range inclusion `twSuperW β p L x ∈ (0, 1)` for all `x ∈ ℝ`. -/
theorem twSuperW_mem_Ioo {β p L : ℝ} (hL : 1 ≤ L)
    (hc : 0 < twBumpScale β p L) (htail : ∀ x ≥ L - 1 / 4, twTailDeriv β p L x < 0) (x : ℝ) :
    twSuperW β p L x ∈ Set.Ioo 0 1 := by
  have hanti := strictAnti_twSuperW hL hc htail
  refine ⟨?_, ?_⟩
  · have hgt := hanti (show x < max (x + 1) L by linarith [le_max_left (x + 1) L])
    rw [twSuperW_eq_right hL (le_max_right (x + 1) L)] at hgt
    exact (twTail_pos (by linarith)
      (lt_of_lt_of_le (by linarith) (le_max_right (x + 1) L))).trans hgt
  · have hlt := hanti (show min (x - 1) (-1) < x by linarith [min_le_left (x - 1) (-1)])
    rw [twSuperW_eq_left hL (min_le_right (x - 1) (-1))] at hlt
    linarith [Real.exp_pos (min (x - 1) (-1))]

/-- Global uniform bounds on `deriv (twSuperW β p L)` and
`deriv (deriv (twSuperW β p L))` on `ℝ`. -/
theorem exists_twSuperW_deriv_bounds {β p L : ℝ} (hβ : 0 < β) (hL : 1 ≤ L) :
    ∃ M₁ M₂ : ℝ, 0 ≤ M₁ ∧ 0 ≤ M₂ ∧
      (∀ x : ℝ, |deriv (twSuperW β p L) x| ≤ M₁) ∧
      (∀ x : ℝ, |deriv (deriv (twSuperW β p L)) x| ≤ M₂) := by
  have hq := tendsto_rpow_mul_exp_neg_rpow_atTop hβ
  have hd1_top : Tendsto (deriv (twSuperW β p L)) atTop (nhds 0) := by
    have h1 := ((hq (p - 1)).const_mul (twCL β p L * p)).sub
      ((hq (p + β - 1)).const_mul (twCL β p L * β))
    simp only [mul_zero, sub_self] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop L] with x hx
    rw [deriv_twSuperW_eq_right hL hx, twTailDeriv_def]
    have hpow : x ^ (-β) * x ^ (p + β - 1) = x ^ (p - 1) := by
      rw [← Real.rpow_add (by linarith)]; congr 1; ring
    linear_combination -(twCL β p L * p * Real.exp (-x ^ β)) * hpow
  have hd2_top : Tendsto (deriv (deriv (twSuperW β p L))) atTop (nhds 0) := by
    have h1 := (((hq (p - 2)).const_mul (twCL β p L * (p * (p - 1)))).sub
      ((hq (p + β - 2)).const_mul (twCL β p L * (β * (2 * p + β - 1))))).add
      ((hq (p + 2 * β - 2)).const_mul (twCL β p L * β ^ 2))
    simp only [mul_zero, sub_self, zero_add] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop L] with x hx
    rw [deriv_deriv_twSuperW_eq_right hL hx, twTailDeriv2_def]
    have hp1 : x ^ (-2 * β) * x ^ (p + 2 * β - 2) = x ^ (p - 2) := by
      rw [← Real.rpow_add (by linarith)]; congr 1; ring
    have hp2 : x ^ (-β) * x ^ (p + 2 * β - 2) = x ^ (p + β - 2) := by
      rw [← Real.rpow_add (by linarith)]; congr 1; ring
    linear_combination -(twCL β p L * p * (p - 1) * Real.exp (-x ^ β)) * hp1 +
      (twCL β p L * β * (2 * p + β - 1) * Real.exp (-x ^ β)) * hp2
  have hbd_of : ∀ {g : ℝ → ℝ}, Continuous g → (∀ x ≤ -2, g x = -Real.exp x) →
      Tendsto g atTop (nhds 0) → ∃ M ≥ 0, ∀ x : ℝ, |g x| ≤ M := fun hg hleft htop ↦ by
    obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp
      (htop.eventually (Metric.ball_mem_nhds 0 zero_lt_one))
    obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuousOn
      (s := Set.Icc (-2) (max (-1) R))
    refine ⟨max K 1, by positivity, fun x ↦ ?_⟩
    rcases le_or_gt x (-2) with hx | hx
    · rw [hleft x hx, abs_neg, abs_of_pos (Real.exp_pos x)]
      exact (Real.exp_le_one_iff.mpr (by linarith)).trans (le_max_right _ _)
    · rcases le_or_gt x (max (-1) R) with hxR | hxR
      · simpa [Real.norm_eq_abs] using (hK x ⟨hx.le, hxR⟩).trans (le_max_left K 1)
      · have h := hR x ((le_max_right (-1) R).trans hxR.le)
        rw [Real.dist_eq, sub_zero] at h; exact h.le.trans (le_max_right _ _)
  have hc2 := contDiff_two_twSuperW (β := β) (p := p) hL
  obtain ⟨M₁, hM₁_nn, hM₁⟩ := hbd_of (hc2.continuous_deriv (by norm_num))
    (fun x hx ↦ deriv_twSuperW_eq_left hL (by linarith)) hd1_top
  obtain ⟨M₂, hM₂_nn, hM₂⟩ := hbd_of (hc2.deriv'.continuous_deriv le_rfl)
    (fun x hx ↦ deriv_deriv_twSuperW_eq_left hL (by linarith)) hd2_top
  exact ⟨M₁, M₂, hM₁_nn, hM₂_nn, hM₁, hM₂⟩

/-! ### Section 3: Derivative Asymptotics `\eqref{trw'w''}` and Tail Convexity -/

/-- Exact first and second derivative asymptotics and convexity on `[L, +∞)` for `β > 0`, `p > 0`,
and all sufficiently large `L`. -/
theorem exists_twSuperW_tail_asymp {β p : ℝ} (hβ₀ : 0 < β) (hp : 0 < p) :
    ∃ L₁ > max 1 ((p / β) ^ (1 / β)), ∀ L ≥ L₁,
      ∃ ω₁ > 0, ∃ ω₂ > 0, ∀ x ≥ L,
        -(2 * β * twCL β p L) * x ^ (p + β - 1) * Real.exp (-x ^ β) ≤
            deriv (twSuperW β p L) x ∧
          deriv (twSuperW β p L) x ≤ -ω₁ * x ^ (p + β - 1) * Real.exp (-x ^ β) ∧
          0 ≤ deriv (deriv (twSuperW β p L)) x ∧
          deriv (deriv (twSuperW β p L)) x ≤ ω₂ * x ^ (p + 2 * β - 2) * Real.exp (-x ^ β) := by
  have h1 : Tendsto (fun x : ℝ ↦ p * x ^ (-β)) atTop (nhds 0) := by
    simpa using (tendsto_rpow_neg_atTop hβ₀).const_mul p
  have h2 : Tendsto (fun x : ℝ ↦
      p * (p - 1) * x ^ (-2 * β) - β * (2 * p + β - 1) * x ^ (-β)) atTop (nhds 0) := by
    have ha : Tendsto (fun x : ℝ ↦ p * (p - 1) * x ^ (-2 * β)) atTop (nhds 0) := by
      have hpow : Tendsto (fun x : ℝ ↦ x ^ (-2 * β)) atTop (nhds 0) :=
        (tendsto_rpow_neg_atTop (show 0 < 2 * β by linarith)).congr fun _ ↦ by ring_nf
      simpa using hpow.const_mul (p * (p - 1))
    have hb : Tendsto (fun x : ℝ ↦ β * (2 * p + β - 1) * x ^ (-β)) atTop (nhds 0) := by
      simpa using (tendsto_rpow_neg_atTop hβ₀).const_mul (β * (2 * p + β - 1))
    simpa using ha.sub hb
  rcases Filter.eventually_atTop.mp (h1.eventually (gt_mem_nhds (half_pos hβ₀))) with ⟨R₁, hR₁⟩
  rcases Filter.eventually_atTop.mp
    (h2.eventually (Metric.ball_mem_nhds 0 (half_pos (sq_pos_of_pos hβ₀)))) with ⟨R₂, hR₂⟩
  let L₁ := max (max R₁ R₂) (max 1 ((p / β) ^ (1 / β)) + 1)
  have hL₁_gt : max 1 ((p / β) ^ (1 / β)) < L₁ := lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
  refine ⟨L₁, hL₁_gt, fun L hL ↦ ?_⟩
  have hL1 : 1 ≤ L := le_trans (le_max_left 1 _) (le_trans hL₁_gt.le hL)
  have hCL_pos : 0 < twCL β p L := twCL_pos (by linarith)
  refine ⟨(β / 2) * twCL β p L, mul_pos (half_pos hβ₀) hCL_pos,
    (3 / 2) * β ^ 2 * twCL β p L, by positivity, fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have hpx : p * x ^ (-β) < β / 2 :=
    hR₁ x (((le_max_left R₁ R₂).trans (le_max_left _ _)).trans (hL.trans hx))
  have hpx_nn : 0 ≤ p * x ^ (-β) := mul_nonneg hp.le (Real.rpow_nonneg hx_pos.le _)
  have hq_abs := abs_lt.mp (show |p * (p - 1) * x ^ (-2 * β) -
      β * (2 * p + β - 1) * x ^ (-β)| < β ^ 2 / 2 by
    simpa [Real.dist_eq] using
      hR₂ x (((le_max_right R₁ R₂).trans (le_max_left _ _)).trans (hL.trans hx)))
  rw [deriv_twSuperW_eq_right hL1 hx, twTailDeriv_def,
    deriv_deriv_twSuperW_eq_right hL1 hx, twTailDeriv2_def]
  have hf1 : 0 ≤ twCL β p L * x ^ (p + β - 1) * Real.exp (-x ^ β) :=
    mul_nonneg (mul_nonneg hCL_pos.le (Real.rpow_nonneg hx_pos.le _)) (Real.exp_nonneg _)
  have hf2 : 0 ≤ twCL β p L * x ^ (p + 2 * β - 2) * Real.exp (-x ^ β) :=
    mul_nonneg (mul_nonneg hCL_pos.le (Real.rpow_nonneg hx_pos.le _)) (Real.exp_nonneg _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_right (show -2 * β ≤ p * x ^ (-β) - β by linarith) hf1]
  · linarith [mul_le_mul_of_nonneg_right (show p * x ^ (-β) - β ≤ -(β / 2) by linarith) hf1]
  · exact mul_nonneg (mul_nonneg (mul_nonneg hCL_pos.le (by linarith [hq_abs.1, sq_pos_of_pos hβ₀]))
      (Real.rpow_nonneg hx_pos.le _)) (Real.exp_nonneg _)
  · linarith [mul_le_mul_of_nonneg_right
      (show p * (p - 1) * x ^ (-2 * β) - β * (2 * p + β - 1) * x ^ (-β) + β ^ 2 ≤
        3 / 2 * β ^ 2 by linarith [hq_abs.2]) hf2]

/-- Convexity of `twSuperW β p L` on `[L, +∞)` whenever `deriv (deriv (twSuperW β p L)) ≥ 0`. -/
theorem convexOn_twSuperW_Ici {β p L : ℝ} (hL : 1 ≤ L)
    (hnn : ∀ x ≥ L, 0 ≤ deriv (deriv (twSuperW β p L)) x) :
    ConvexOn ℝ (Set.Ici L) (twSuperW β p L) := by
  have hc2 := contDiff_two_twSuperW (β := β) (p := p) hL
  refine convexOn_of_deriv2_nonneg (convex_Ici L) hc2.continuous.continuousOn
    (hc2.differentiable (by simp)).differentiableOn
    hc2.differentiable_deriv_two.differentiableOn fun x hx ↦ ?_
  simpa [Function.iterate_succ, Function.iterate_zero] using hnn x (interior_subset hx)

/-! ### Section 4: Helper Integrals and Three-Zone Estimates for Lemma `\ref{utr}` -/

private lemma isSymmetricLevyKernel_of_decay {J Z : ℝ → ℝ} {J₀ J₁ R₀ : ℝ}
    (hK : IsDecayKernelHyp J Z J₀ J₁ R₀) : IsSymmetricLevyKernel J :=
  isSymmetricLevyKernel_iff.mpr
    ⟨hK.measurable_J, hK.nonneg_J, hK.symm_J, hK.integrableOn_sq_Icc, hK.integrableOn_outer⟩

private lemma hasDerivAt_rpow_add_one_sub {β z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    HasDerivAt (fun t : ℝ ↦ t ^ β + (1 - t) ^ β)
      (β * z ^ (β - 1) - β * (1 - z) ^ (β - 1)) z := by
  have h1 := Real.hasDerivAt_rpow_const (x := z) (p := β) (Or.inl hz0.ne')
  have h2 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ β) (-(β * (1 - z) ^ (β - 1))) z := by
    have hc := (Real.hasDerivAt_rpow_const (x := 1 - z) (p := β)
      (Or.inl (sub_pos.mpr hz1).ne')).comp z (by
        simpa using (hasDerivAt_const z (1 : ℝ)).fun_sub (hasDerivAt_id' z))
    change HasDerivAt (fun t : ℝ ↦ (1 - t) ^ β) (β * (1 - z) ^ (β - 1) * -1) z at hc
    convert hc using 1; ring
  convert h1.fun_add h2 using 1

private lemma monotoneOn_rpow_add_one_sub_rpow {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    MonotoneOn (fun z : ℝ ↦ z ^ β + (1 - z) ^ β) (Set.Icc 0 (1 / 2)) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
    ((continuousOn_id.rpow_const fun _ _ ↦ Or.inr hβ₀.le).add
      ((continuousOn_const.sub continuousOn_id).rpow_const fun _ _ ↦ Or.inr hβ₀.le)) ?_ ?_
  · rw [interior_Icc]
    exact fun z hz ↦ (hasDerivAt_rpow_add_one_sub hz.1 (by linarith [hz.2])).differentiableAt
      |>.differentiableWithinAt
  · rw [interior_Icc]; intro z hz
    rw [(hasDerivAt_rpow_add_one_sub hz.1 (by linarith [hz.2])).deriv]
    have hle : (1 - z) ^ (β - 1) ≤ z ^ (β - 1) :=
      Real.rpow_le_rpow_of_nonpos hz.1 (by linarith [hz.2]) (by linarith)
    nlinarith

private lemma integrableOn_subexp_split {β q x : ℝ} (hβ₀ : 0 < β) (hq : 0 ≤ q) :
    IntegrableOn (fun z : ℝ ↦ z ^ q * Real.exp (-x ^ β * (z ^ β + (1 - z) ^ β - 1)))
      (Set.Icc (1 / x) (1 / 2)) volume :=
  ContinuousOn.integrableOn_compact isCompact_Icc <|
    (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hq).mul
      (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul
        (((continuousOn_id.rpow_const fun _ _ ↦ Or.inr hβ₀.le).add
          ((continuousOn_const.sub continuousOn_id).rpow_const fun _ _ ↦ Or.inr hβ₀.le)).sub
          continuousOn_const)))

private lemma integrableOn_subexp_kernel_Icc {β q r C x a b : ℝ}
    (hβ₀ : 0 < β) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    IntegrableOn (fun y : ℝ ↦ C * (y ^ q * (x - y) ^ r * Real.exp (-y ^ β - (x - y) ^ β)))
      (Set.Icc a b) volume :=
  ContinuousOn.integrableOn_compact isCompact_Icc <| continuousOn_const.mul
    (((continuousOn_id.rpow_const fun _ _ ↦ Or.inr hq).mul
      ((continuousOn_const.sub continuousOn_id).rpow_const fun _ _ ↦ Or.inr hr)).mul
      (Real.continuous_exp.comp_continuousOn
        ((ContinuousOn.neg (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hβ₀.le)).sub
          ((continuousOn_const.sub continuousOn_id).rpow_const fun _ _ ↦ Or.inr hβ₀.le))))

private lemma exists_split_subexp_integral_bound {β q : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (hq : 0 ≤ q) :
    ∃ L_s ≥ (2 : ℝ), ∃ C > 0, ∀ x ≥ 2 * L_s,
      ∫ z in Set.Icc (1 / x) (1 / 2),
        z ^ q * Real.exp (-x ^ β * (z ^ β + (1 - z) ^ β - 1)) ≤ C * x ^ (-(q + 1)) := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ₁
  let k : ℝ := q + 2
  have hk : 0 < k := by linarith
  have hlog_div : ∀ {γ : ℝ}, 0 < γ →
      Tendsto (fun x : ℝ ↦ (k * Real.log x) ^ (1 / β) / x ^ γ) atTop (nhds 0) := fun hγ ↦ by
    have h0 := (tendsto_log_rpow_div_rpow_atTop (1 / β) hγ).const_mul (k ^ (1 / β))
    rw [mul_zero] at h0
    refine h0.congr' (by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      rw [Real.mul_rpow hk.le (Real.log_nonneg hx.le), mul_div_assoc])
  rcases Filter.eventually_atTop.mp
    ((hlog_div h1β).eventually (gt_mem_nhds (Real.log_pos one_lt_two))) with ⟨X₁, hX₁⟩
  rcases Filter.eventually_atTop.mp (((hlog_div zero_lt_one).congr fun _ ↦ by
      rw [Real.rpow_one]).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))) with ⟨X₂, hX₂⟩
  rcases Filter.eventually_atTop.mp
    ((Filter.Tendsto.const_mul_atTop hk Real.tendsto_log_atTop).eventually
      (eventually_ge_atTop (1 : ℝ))) with ⟨X₃, hX₃⟩
  let L_s := max 2 (max X₁ (max X₂ X₃))
  let M_int : ℝ := ∫ y in Set.Ici (1 : ℝ), y ^ q * Real.exp (-y ^ β)
  have hM_nn : 0 ≤ M_int := setIntegral_nonneg measurableSet_Ici fun y hy ↦
    mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hy) q) (Real.exp_nonneg _)
  refine ⟨L_s, le_max_left _ _, 2 * M_int + 2, by linarith, fun x hx ↦ ?_⟩
  have hx_ge : L_s ≤ x := by linarith [le_max_left (2 : ℝ) (max X₁ (max X₂ X₃))]
  have hx2 : 2 ≤ x := (le_max_left _ _).trans hx_ge
  have hx_pos : 0 < x := by linarith
  let a : ℝ := (k * Real.log x) ^ (1 / β) / x
  have hklog_ge1 : 1 ≤ k * Real.log x :=
    hX₃ x ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hx_ge)
  have ha_ge : 1 / x ≤ a := div_le_div_of_nonneg_right
    (Real.one_le_rpow hklog_ge1 (div_pos zero_lt_one hβ₀).le) hx_pos.le
  have ha_le : a ≤ 1 / 2 :=
    (hX₂ x ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hx_ge)).le
  have ha_pos : 0 < a := lt_of_lt_of_le (div_pos zero_lt_one hx_pos) ha_ge
  have hexp_small : Real.exp ((k * Real.log x) ^ (1 / β) / x ^ (1 - β)) ≤ 2 := by
    simpa [Real.exp_log zero_lt_two] using
      Real.exp_le_exp.mpr (hX₁ x (((le_max_left _ _).trans (le_max_right _ _)).trans hx_ge)).le
  have hxa : x ^ β * a = (k * Real.log x) ^ (1 / β) / x ^ (1 - β) := by
    have hxpow : x ^ β * x⁻¹ = (x ^ (1 - β))⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hx_pos, ← Real.rpow_neg hx_pos.le]; congr 1; ring
    dsimp only [a]; rw [mul_div_assoc', mul_comm (x ^ β), div_eq_mul_inv, mul_assoc, hxpow,
      ← div_eq_mul_inv]
  have hxa_β : x ^ β * a ^ β = k * Real.log x := by
    dsimp only [a]; rw [Real.div_rpow (Real.rpow_nonneg (by linarith) _) hx_pos.le,
      ← Real.rpow_mul (by linarith), one_div_mul_cancel hβ₀.ne', Real.rpow_one,
      mul_div_cancel₀ _ (Real.rpow_pos_of_pos hx_pos β).ne']
  let F : ℝ → ℝ := fun z ↦ z ^ q * Real.exp (-x ^ β * (z ^ β + (1 - z) ^ β - 1))
  have hF_int : IntegrableOn F (Set.Icc (1 / x) (1 / 2)) volume := integrableOn_subexp_split hβ₀ hq
  have hsub1 : Set.Icc (1 / x) a ⊆ Set.Icc (1 / x) (1 / 2) := Set.Icc_subset_Icc_right ha_le
  have hsub2 : Set.Ioc a (1 / 2) ⊆ Set.Icc (1 / x) (1 / 2) := fun _ hz ↦ ⟨ha_ge.trans hz.1.le, hz.2⟩
  have hsplit_int : ∫ z in Set.Icc (1 / x) (1 / 2), F z =
      (∫ z in Set.Icc (1 / x) a, F z) + ∫ z in Set.Ioc a (1 / 2), F z := by
    rw [← Set.Icc_union_Ioc_eq_Icc ha_ge ha_le, setIntegral_union
      (Set.disjoint_left.mpr fun _ (h1 : _ ≤ _ ∧ _) (h2 : a < _ ∧ _) ↦ h2.1.not_ge h1.2)
      measurableSet_Ioc (hF_int.mono_set hsub1) (hF_int.mono_set hsub2)]
  have hpart1 : ∫ z in Set.Icc (1 / x) a, F z ≤ 2 * M_int * x ^ (-(q + 1)) := by
    have hdom_int : IntegrableOn (fun z : ℝ ↦ 2 * (z ^ q * Real.exp (-(x * z) ^ β)))
        (Set.Icc (1 / x) a) volume := ContinuousOn.integrableOn_compact isCompact_Icc <|
      continuousOn_const.mul ((continuousOn_id.rpow_const fun _ _ ↦ Or.inr hq).mul
        (Real.continuous_exp.comp_continuousOn (ContinuousOn.neg
          ((continuousOn_const.mul continuousOn_id).rpow_const fun _ _ ↦ Or.inr hβ₀.le))))
    have hle1 : ∫ z in Set.Icc (1 / x) a, F z ≤
        2 * ∫ z in Set.Icc (1 / x) a, z ^ q * Real.exp (-(x * z) ^ β) := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on (hF_int.mono_set hsub1) hdom_int measurableSet_Icc fun z hz ↦ ?_
      have hz_pos : 0 < z := lt_of_lt_of_le (div_pos zero_lt_one hx_pos) hz.1
      have h1mz_ge : 1 - a ≤ (1 - z) ^ β :=
        (one_sub_rpow_ge_one_sub hβ₀.le hβ₁.le ha_pos.le (by linarith)).trans
          (Real.rpow_le_rpow (by linarith) (by linarith [hz.2]) hβ₀.le)
      have harg : -x ^ β * (z ^ β + (1 - z) ^ β - 1) ≤ x ^ β * a + -(x * z) ^ β := by
        rw [Real.mul_rpow hx_pos.le hz_pos.le]; nlinarith [Real.rpow_nonneg hx_pos.le β]
      have hexp_le : Real.exp (-x ^ β * (z ^ β + (1 - z) ^ β - 1)) ≤
          2 * Real.exp (-(x * z) ^ β) :=
        (Real.exp_le_exp.mpr harg).trans (by
          rw [Real.exp_add, hxa]
          exact mul_le_mul_of_nonneg_right hexp_small (Real.exp_nonneg _))
      dsimp only [F]; nlinarith [mul_le_mul_of_nonneg_left hexp_le (Real.rpow_nonneg hz_pos.le q)]
    have hcov : ∫ z in Set.Icc (1 / x) a, z ^ q * Real.exp (-(x * z) ^ β) ≤
        M_int * x ^ (-(q + 1)) := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha_ge]
      have hrew : ∀ z ∈ Set.uIcc (1 / x) a, z ^ q * Real.exp (-(x * z) ^ β) =
            x ^ (-q) * ((x * z) ^ q * Real.exp (-(x * z) ^ β)) := fun z hz ↦ by
        rw [Set.uIcc_of_le ha_ge] at hz
        have hz_pos : 0 < z := lt_of_lt_of_le (div_pos zero_lt_one hx_pos) hz.1
        have hq_id : x ^ (-q) * (x * z) ^ q = z ^ q := by
          rw [Real.mul_rpow hx_pos.le hz_pos.le, ← mul_assoc, ← Real.rpow_add hx_pos,
            neg_add_cancel, Real.rpow_zero, one_mul]
        rw [← mul_assoc, hq_id]
      rw [intervalIntegral.integral_congr hrew, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_mul_left (f := fun y ↦ y ^ q * Real.exp (-y ^ β)) hx_pos.ne']
      simp only [smul_eq_mul, mul_one_div_cancel hx_pos.ne']
      have h1xa : 1 ≤ x * a := by
        have h := mul_le_mul_of_nonneg_left ha_ge hx_pos.le
        rwa [mul_one_div_cancel hx_pos.ne'] at h
      rw [intervalIntegral.integral_of_le h1xa]
      have hmono_M : ∫ y in Set.Ioc (1 : ℝ) (x * a), y ^ q * Real.exp (-y ^ β) ≤ M_int :=
        setIntegral_mono_set (integrableOn_rpow_mul_exp_neg_rpow hβ₀ q)
          (by filter_upwards [ae_restrict_mem measurableSet_Ici] with y (hy : 1 ≤ y)
              exact mul_nonneg (Real.rpow_nonneg (by linarith) q) (Real.exp_nonneg _))
          (Eventually.of_forall fun _ hy ↦ hy.1.le)
      have hx_comb : x ^ (-q) * x⁻¹ = x ^ (-(q + 1)) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hx_pos]; congr 1; ring
      rw [← mul_assoc, hx_comb, mul_comm M_int]
      exact mul_le_mul_of_nonneg_left hmono_M (Real.rpow_nonneg hx_pos.le _)
    linarith [mul_le_mul_of_nonneg_left hcov zero_le_two]
  have hpart2 : ∫ z in Set.Ioc a (1 / 2), F z ≤ 2 * x ^ (-(q + 1)) := by
    have hconst_bd : ∀ z ∈ Set.Ioc a (1 / 2), F z ≤ 2 * x ^ (-k) := fun z hz ↦ by
      have hmono := monotoneOn_rpow_add_one_sub_rpow hβ₀ hβ₁
        ⟨ha_pos.le, ha_le⟩ ⟨ha_pos.le.trans hz.1.le, hz.2⟩ hz.1.le
      have h1ma := one_sub_rpow_ge_one_sub hβ₀.le hβ₁.le ha_pos.le (by linarith)
      have harg : -x ^ β * (z ^ β + (1 - z) ^ β - 1) ≤ -(k * Real.log x) + x ^ β * a := by
        have := mul_le_mul_of_nonneg_left (show a ^ β - a ≤ z ^ β + (1 - z) ^ β - 1 by linarith)
          (Real.rpow_nonneg hx_pos.le β)
        linarith
      have hexp_k : Real.exp (-(k * Real.log x)) = x ^ (-k) := by
        rw [Real.rpow_def_of_pos hx_pos]; congr 1; ring
      have hexp_le : Real.exp (-x ^ β * (z ^ β + (1 - z) ^ β - 1)) ≤ 2 * x ^ (-k) :=
        (Real.exp_le_exp.mpr harg).trans <| by
          rw [Real.exp_add, hexp_k, hxa, mul_comm (2 : ℝ)]
          exact mul_le_mul_of_nonneg_left hexp_small (Real.rpow_nonneg hx_pos.le _)
      exact (mul_le_of_le_one_left (Real.exp_nonneg _)
        (Real.rpow_le_one (ha_pos.le.trans hz.1.le) (by linarith [hz.2]) hq)).trans hexp_le
    have hmono := setIntegral_mono_on (hF_int.mono_set hsub2) (integrableOn_const (hs := by simp))
      measurableSet_Ioc hconst_bd
    rw [setIntegral_const, Real.volume_real_Ioc_of_le ha_le, smul_eq_mul] at hmono
    have hlen : (1 / 2 - a) * (2 * x ^ (-k)) ≤ 1 * (2 * x ^ (-k)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hpow : x ^ (-k) ≤ x ^ (-(q + 1)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by dsimp only [k]; linarith)
    linarith
  linarith

private lemma integral_Icc_subexp_cov {β q r a x : ℝ} (hβ₀ : 0 < β) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (ha1 : 1 ≤ a) (hax : a ≤ x / 2) :
    ∫ y in Set.Icc a (x / 2), y ^ q * (x - y) ^ r * Real.exp (-y ^ β - (x - y) ^ β) ≤
      x ^ (q + r + 1) * Real.exp (-x ^ β) *
        ∫ z in Set.Icc (1 / x) (1 / 2),
          z ^ q * Real.exp (-x ^ β * (z ^ β + (1 - z) ^ β - 1)) := by
  have hxpos : 0 < x := by linarith
  have hax_le : a / x ≤ 1 / 2 := by rw [div_le_div_iff₀ hxpos zero_lt_two]; linarith
  have h1x_le : 1 / x ≤ a / x := div_le_div_of_nonneg_right ha1 hxpos.le
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hax]
  have hcomp := intervalIntegral.smul_integral_comp_mul_left (a := a / x) (b := 1 / 2)
    (f := fun y ↦ y ^ q * (x - y) ^ r * Real.exp (-y ^ β - (x - y) ^ β)) x
  rw [smul_eq_mul, mul_div_cancel₀ _ hxpos.ne', show x * (1 / 2) = x / 2 by ring] at hcomp
  rw [← hcomp, intervalIntegral.integral_of_le hax_le, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  have hsub : Set.Icc (a / x) (1 / 2) ⊆ Set.Icc (1 / x) (1 / 2) := Set.Icc_subset_Icc_left h1x_le
  have hint_lhs : IntegrableOn
      (fun z : ℝ ↦ (x * z) ^ q * (x - x * z) ^ r * Real.exp (-(x * z) ^ β - (x - x * z) ^ β))
      (Set.Icc (a / x) (1 / 2)) volume :=
    ContinuousOn.integrableOn_compact isCompact_Icc <|
      (((continuousOn_const.mul continuousOn_id).rpow_const fun _ _ ↦ Or.inr hq).mul
        ((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).rpow_const
          fun _ _ ↦ Or.inr hr)).mul (Real.continuous_exp.comp_continuousOn
        ((ContinuousOn.neg ((continuousOn_const.mul continuousOn_id).rpow_const
          fun _ _ ↦ Or.inr hβ₀.le)).sub
          ((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).rpow_const
            fun _ _ ↦ Or.inr hβ₀.le)))
  have hmono_z := setIntegral_mono_on hint_lhs
    (((integrableOn_subexp_split (x := x) hβ₀ hq).mono_set hsub).const_mul
      (x ^ (q + r) * Real.exp (-x ^ β)))
    measurableSet_Icc fun z hz ↦ by
      have hz_pos : 0 < z := lt_of_lt_of_le (div_pos (by linarith) hxpos) hz.1
      have h1mz_pos : 0 < 1 - z := by linarith [hz.2]
      have hfac : x - x * z = x * (1 - z) := by ring
      have hexp_eq : Real.exp (-(x * z) ^ β - (x - x * z) ^ β) =
          Real.exp (-x ^ β) * Real.exp (-x ^ β * (z ^ β + (1 - z) ^ β - 1)) := by
        rw [hfac, Real.mul_rpow hxpos.le hz_pos.le, Real.mul_rpow hxpos.le h1mz_pos.le,
          ← Real.exp_add]; congr 1; ring
      have hpow_eq : (x * z) ^ q * (x - x * z) ^ r = x ^ (q + r) * (z ^ q * (1 - z) ^ r) := by
        rw [hfac, Real.mul_rpow hxpos.le hz_pos.le, Real.mul_rpow hxpos.le h1mz_pos.le,
          Real.rpow_add hxpos]; ring
      rw [hpow_eq, hexp_eq]
      have hle_z : z ^ q * (1 - z) ^ r ≤ z ^ q := mul_le_of_le_one_right
        (Real.rpow_nonneg hz_pos.le q) (Real.rpow_le_one h1mz_pos.le (by linarith) hr)
      have hnon : 0 ≤ x ^ (q + r) * Real.exp (-x ^ β) *
          Real.exp (-x ^ β * (z ^ β + (1 - z) ^ β - 1)) := by positivity
      linarith [mul_le_mul_of_nonneg_right hle_z hnon]
  rw [integral_const_mul] at hmono_z
  have hmono_dom : ∫ z in Set.Icc (a / x) (1 / 2),
      z ^ q * Real.exp (-x ^ β * (z ^ β + (1 - z) ^ β - 1)) ≤
      ∫ z in Set.Icc (1 / x) (1 / 2),
        z ^ q * Real.exp (-x ^ β * (z ^ β + (1 - z) ^ β - 1)) :=
    setIntegral_mono_set (integrableOn_subexp_split hβ₀ hq)
      (by filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
          exact mul_nonneg (Real.rpow_nonneg ((div_pos zero_lt_one hxpos).le.trans hz.1) q)
            (Real.exp_nonneg _)) (Eventually.of_forall hsub)
  have hxp1 : x * x ^ (q + r) = x ^ (q + r + 1) := by
    have h := Real.rpow_add hxpos (1 : ℝ) (q + r); rw [Real.rpow_one] at h; rw [← h]; congr 1; ring
  have hm1 := mul_le_mul_of_nonneg_left hmono_z hxpos.le
  have hm2 := mul_le_mul_of_nonneg_left hmono_dom
    (by positivity : 0 ≤ x ^ (q + r + 1) * Real.exp (-x ^ β))
  nlinarith [show x * (x ^ (q + r) * Real.exp (-x ^ β) * ∫ z in Set.Icc (a / x) (1 / 2),
    z ^ q * Real.exp (-x ^ β * (z ^ β + (1 - z) ^ β - 1))) = x ^ (q + r + 1) * Real.exp (-x ^ β) *
    ∫ z in Set.Icc (a / x) (1 / 2), z ^ q * Real.exp (-x ^ β * (z ^ β + (1 - z) ^ β - 1)) by
    rw [← hxp1]; ring]

private lemma nonlocalPVOp_twSuperW_zone1 {J Z : ℝ → ℝ} {J₀ J₁ R₀ β p L x : ℝ}
    (hK : IsDecayKernelHyp J Z J₀ J₁ R₀) (hL : 1 ≤ L)
    (hc : 0 < twBumpScale β p L) (htail : ∀ y ≥ L - 1 / 4, twTailDeriv β p L y < 0)
    (hx : x ≤ -2) :
    nonlocalPVOp J (twSuperW β p L) x ≤ (∫ y in Set.Ici (1 : ℝ), J y) * Real.exp x := by
  have hJ := isSymmetricLevyKernel_of_decay hK
  have hanti := strictAnti_twSuperW hL hc htail
  have hmem := twSuperW_mem_Ioo hL hc htail
  have hc2 := contDiff_two_twSuperW (β := β) (p := p) hL
  rw [nonlocalPVOp_def]
  have hinner : nonlocalInnerOp J 1 (twSuperW β p L) x ≤ 0 := by
    have hdiff : ∀ y ∈ Set.Ioo (-1 : ℝ) 1,
        twSuperW β p L (x + y) + twSuperW β p L (x - y) - 2 * twSuperW β p L x ≤ 0 * y ^ 2 := by
      intro y hy
      refine secondDiff_le_of_deriv_deriv_le hc2.continuous.continuousOn
        (fun _ _ ↦ (hc2.differentiable (by simp)).differentiableAt)
        (fun _ _ ↦ hc2.differentiable_deriv_two.differentiableAt) fun z hz ↦ ?_
      rw [deriv_deriv_twSuperW_eq_left hL (by linarith [hz.2, abs_lt.mpr hy])]
      exact neg_nonpos.mpr (Real.exp_nonneg z)
    simpa using nonlocalInnerOp_le_of_secondDiff_le hJ zero_lt_one
      (hJ.integrableOn_inner_of_contDiffOn_Icc (x := x) zero_lt_one hc2.contDiffOn) hdiff
  have hint_out := hJ.integrableOn_outer_diff x zero_lt_one hc2.continuous.aestronglyMeasurable
    ⟨1, fun y ↦ by rw [abs_of_pos (hmem y).1]; exact (hmem y).2.le⟩
  rw [nonlocalOuterOp_eq_Iic_add_Ici zero_lt_one hint_out]
  have hout_neg : ∫ y in Set.Iic (-1 : ℝ), (twSuperW β p L (x - y) - twSuperW β p L x) * J y ≤ 0 :=
    setIntegral_nonpos measurableSet_Iic fun y (hy : y ≤ -1) ↦
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hanti.antitone (by linarith))) (hK.nonneg_J y)
  have hout_pos : ∫ y in Set.Ici (1 : ℝ), (twSuperW β p L (x - y) - twSuperW β p L x) * J y ≤
      (∫ y in Set.Ici (1 : ℝ), J y) * Real.exp x := by
    rw [← integral_mul_const]
    refine setIntegral_mono_on (hint_out.mono_set fun _ hy ↦ le_trans hy (le_abs_self _))
      (hK.integrableOn_Ici_one.mul_const (Real.exp x)) measurableSet_Ici fun y _ ↦ ?_
    rw [twSuperW_eq_left hL (by linarith : x ≤ -1)]
    linarith [mul_le_mul_of_nonneg_right
      (show twSuperW β p L (x - y) - (1 - Real.exp x) ≤ Real.exp x by linarith [(hmem (x - y)).2])
      (hK.nonneg_J y)]
  linarith

private lemma nonlocalInnerOp_twSuperW_zone3 {J Z : ℝ → ℝ} {J₀ J₁ R₀ β p L ω₂ x : ℝ}
    (hK : IsDecayKernelHyp J Z J₀ J₁ R₀) (hβ₀ : 0 < β) (hβ₁ : β < 1) (hL : 2 ≤ L)
    (hω₂ : 0 < ω₂) (hx : 2 * L ≤ x)
    (hdd : ∀ z ≥ L,
      deriv (deriv (twSuperW β p L)) z ≤ ω₂ * z ^ (p + 2 * β - 2) * Real.exp (-z ^ β)) :
    nonlocalInnerOp J 1 (twSuperW β p L) x ≤
      (ω₂ * J₁ * (2 ^ |p + 2 * β - 2| * Real.exp 1)) * x ^ (p + β - 1) * Real.exp (-x ^ β) := by
  have hJ := isSymmetricLevyKernel_of_decay hK
  have hx1 : 1 ≤ x := by linarith
  have hxpos : 0 < x := by linarith
  have hc2 := contDiff_two_twSuperW (β := β) (p := p) (by linarith : 1 ≤ L)
  let M₂ : ℝ := ω₂ * (2 ^ |p + 2 * β - 2| * Real.exp 1) * x ^ (p + 2 * β - 2) * Real.exp (-x ^ β)
  have hdiff : ∀ y ∈ Set.Ioo (-1 : ℝ) 1,
      twSuperW β p L (x + y) + twSuperW β p L (x - y) - 2 * twSuperW β p L x ≤ M₂ * y ^ 2 := by
    intro y hy
    refine secondDiff_le_of_deriv_deriv_le hc2.continuous.continuousOn
      (fun _ _ ↦ (hc2.differentiable (by simp)).differentiableAt)
      (fun _ _ ↦ hc2.differentiable_deriv_two.differentiableAt) fun z hz ↦ ?_
    have hy_abs : |y| < 1 := abs_lt.mpr hy
    have hzL : L ≤ z := by linarith [hz.1, hy_abs]
    have hz_pos : 0 < z := by linarith
    have hpow_ratio : (z / x) ^ (p + 2 * β - 2) ≤ 2 ^ |p + 2 * β - 2| := by
      rcases le_or_gt 0 (p + 2 * β - 2) with he | he
      · rw [abs_of_nonneg he]
        exact Real.rpow_le_rpow (by positivity)
          ((div_le_iff₀ hxpos).mpr (by linarith [hz.2, hy_abs])) he
      · rw [abs_of_neg he]
        have hlo : (1 / 2 : ℝ) ≤ z / x := by
          rw [div_le_div_iff₀ zero_lt_two hxpos]; linarith [hz.1, hy_abs]
        exact (Real.rpow_le_rpow_of_nonpos (by norm_num) hlo he.le).trans_eq <| by
          rw [one_div, Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two]
    have hpow_z : z ^ (p + 2 * β - 2) ≤ 2 ^ |p + 2 * β - 2| * x ^ (p + 2 * β - 2) := by
      rw [show z ^ (p + 2 * β - 2) = (z / x) ^ (p + 2 * β - 2) * x ^ (p + 2 * β - 2) by
        rw [Real.div_rpow hz_pos.le hxpos.le,
          div_mul_cancel₀ _ (Real.rpow_pos_of_pos hxpos _).ne']]
      exact mul_le_mul_of_nonneg_right hpow_ratio (Real.rpow_nonneg hxpos.le _)
    have hexp_z : Real.exp (-z ^ β) ≤ Real.exp 1 * Real.exp (-x ^ β) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      rcases le_or_gt x z with hxz | hzx
      · linarith [Real.rpow_le_rpow hxpos.le hxz hβ₀.le]
      · have hsub := rpow_sub_ge_sub_rpow hz_pos.le hzx.le hβ₀.le hβ₁.le
        have hlt1 : (x - z) ^ β ≤ 1 :=
          Real.rpow_le_one (sub_nonneg.mpr hzx.le) (by linarith [hz.1, hy_abs]) hβ₀.le
        linarith
    have hprod := mul_le_mul hpow_z hexp_z (Real.exp_nonneg _) (by positivity)
    exact (hdd z hzL).trans (by
      calc ω₂ * z ^ (p + 2 * β - 2) * Real.exp (-z ^ β)
          = ω₂ * (z ^ (p + 2 * β - 2) * Real.exp (-z ^ β)) := by ring
        _ ≤ ω₂ * ((2 ^ |p + 2 * β - 2| * x ^ (p + 2 * β - 2)) *
              (Real.exp 1 * Real.exp (-x ^ β))) := mul_le_mul_of_nonneg_left hprod hω₂.le
        _ = M₂ := by dsimp only [M₂]; ring)
  have hbd := nonlocalInnerOp_le_of_secondDiff_le hJ zero_lt_one
    (hJ.integrableOn_inner_of_contDiffOn_Icc (x := x) zero_lt_one hc2.contDiffOn) hdiff
  rw [← MeasureTheory.integral_Icc_eq_integral_Ioo] at hbd
  have hM₂_nn : 0 ≤ M₂ := by dsimp only [M₂]; positivity
  have hJ1_bd : (M₂ / 2) * ∫ y in Set.Icc (-1 : ℝ) 1, y ^ 2 * J y ≤ M₂ * J₁ := by
    linarith [mul_le_mul_of_nonneg_left hK.integral_sq_Icc_le (div_nonneg hM₂_nn zero_le_two)]
  have hC₁_nn : 0 ≤ ω₂ * J₁ * (2 ^ |p + 2 * β - 2| * Real.exp 1) := by
    have := hK.J₁_pos; positivity
  have hpow_step : x ^ (p + 2 * β - 2) ≤ x ^ (p + β - 1) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hMJ : nonlocalInnerOp J 1 (twSuperW β p L) x ≤
      (ω₂ * J₁ * (2 ^ |p + 2 * β - 2| * Real.exp 1)) * x ^ (p + 2 * β - 2) * Real.exp (-x ^ β) :=
    (hbd.trans hJ1_bd).trans_eq (by dsimp only [M₂]; ring)
  exact hMJ.trans (by gcongr)

private lemma exists_nonlocalPVOp_twSuperW_zone3 {J Z : ℝ → ℝ} {J₀ J₁ R₀ β p : ℝ}
    (hK : IsDecayKernelHyp J Z J₀ J₁ R₀) (hZ : ∀ z ≥ 1, Z z ≤ Real.exp (-z ^ β))
    (hβ₀ : 0 < β) (hβ₁ : β < 1) (hp_ge : 2 - 2 * β ≤ p) :
    ∃ L_z3 > max 2 ((p / β) ^ (1 / β) + 1), ∀ L ≥ L_z3,
      (∀ x ≥ L - 1 / 4, twTailDeriv β p L x < 0) ∧ 0 < twBumpScale β p L ∧
      (∃ ω₁ > 0, ∃ ω₂ > 0, ∃ C_D > 0, ∀ x ≥ 2 * L,
        deriv (twSuperW β p L) x ≤ -ω₁ * x ^ (p + β - 1) * Real.exp (-x ^ β) ∧
        0 ≤ deriv (deriv (twSuperW β p L)) x ∧
        deriv (deriv (twSuperW β p L)) x ≤ ω₂ * x ^ (p + 2 * β - 2) * Real.exp (-x ^ β) ∧
        nonlocalPVOp J (twSuperW β p L) x ≤ C_D * x ^ (p + β - 1) * Real.exp (-x ^ β)) := by
  have hp_pos : 0 < p := by linarith
  have h1β : 0 < 1 - β := sub_pos.mpr hβ₁
  obtain ⟨L_b, _, hLb⟩ := exists_L_twBumpScale_pos hβ₀ hβ₁ hp_pos
  obtain ⟨L_a, _, hLa⟩ := exists_twSuperW_tail_asymp hβ₀ hp_pos
  obtain ⟨L_s1, _, C_s1, hCs1_pos, hLs1⟩ := exists_split_subexp_integral_bound hβ₀ hβ₁ zero_le_one
  obtain ⟨L_sp, _, C_sp, hCsp_pos, hLsp⟩ := exists_split_subexp_integral_bound hβ₀ hβ₁ hp_pos.le
  obtain ⟨_, _, C_tail, hCtail_pos, htail_exp⟩ := exists_subexp_tail_bounds hβ₀ hβ₁
  let L_z3 : ℝ := max (max L_b L_a) (max (max L_s1 L_sp) (max 2 ((p / β) ^ (1 / β) + 1) + 1))
  have hLz3_gt : max 2 ((p / β) ^ (1 / β) + 1) < L_z3 :=
    lt_of_lt_of_le (lt_add_one _) ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨L_z3, hLz3_gt, fun L hL ↦ ?_⟩
  have hL2 : 2 ≤ L := (le_max_left _ _).trans (hLz3_gt.le.trans hL)
  have hL1 : 1 ≤ L := by linarith
  have hCL_pos : 0 < twCL β p L := twCL_pos (by linarith)
  obtain ⟨hc_pos, htail_neg⟩ := hLb L (((le_max_left _ _).trans (le_max_left _ _)).trans hL)
  obtain ⟨ω₁, hω₁, ω₂, hω₂, hasymp⟩ := hLa L (((le_max_right _ _).trans (le_max_left _ _)).trans hL)
  have hL_Ls1 : L_s1 ≤ L :=
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hL
  have hL_Lsp : L_sp ≤ L :=
    (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hL
  have hconv := convexOn_twSuperW_Ici (β := β) (p := p) hL1 fun x hx ↦ (hasymp x hx).2.2.1
  have hJ := isSymmetricLevyKernel_of_decay hK
  have hanti := strictAnti_twSuperW hL1 hc_pos htail_neg
  have hmem := twSuperW_mem_Ioo hL1 hc_pos htail_neg
  have hc2 := contDiff_two_twSuperW (β := β) (p := p) hL1
  let C₁ : ℝ := ω₂ * J₁ * (2 ^ |p + 2 * β - 2| * Real.exp 1)
  let C₃ : ℝ := 2 * β * twCL β p L * J₀ * C_s1
  let C₄ : ℝ := J₀ * twCL β p L * C_sp
  let C₅ : ℝ := J₀ * C_tail * Real.exp (L ^ β)
  have hC_pos : 0 < C₁ + C₃ + C₄ + C₅ := by have := hK.J₀_pos; have := hK.J₁_pos; positivity
  refine ⟨htail_neg, hc_pos, ω₁, hω₁, ω₂, hω₂, C₁ + C₃ + C₄ + C₅, hC_pos, fun x hx ↦ ?_⟩
  have hx1 : 1 ≤ x := by linarith
  have hxpos : 0 < x := by linarith
  have hx_asymp := hasymp x (by linarith)
  refine ⟨hx_asymp.2.1, hx_asymp.2.2.1, hx_asymp.2.2.2, ?_⟩
  have hint_out := hJ.integrableOn_outer_diff x zero_lt_one hc2.continuous.aestronglyMeasurable
    ⟨1, fun y ↦ by rw [abs_of_pos (hmem y).1]; exact (hmem y).2.le⟩
  rw [nonlocalPVOp_def, nonlocalOuterOp_eq_Iic_add_Ici zero_lt_one hint_out]
  let g : ℝ → ℝ := fun y ↦ (twSuperW β p L (x - y) - twSuperW β p L x) * J y
  have hg_Ici : IntegrableOn g (Set.Ici (1 : ℝ)) volume :=
    hint_out.mono_set fun _ hy ↦ le_trans hy (le_abs_self _)
  have hsub_3 : Set.Icc 1 (x / 2) ⊆ Set.Ici (1 : ℝ) := fun _ hy ↦ hy.1
  have hsub_4 : Set.Ioc (x / 2) (x - L) ⊆ Set.Ici (1 : ℝ) := fun y hy ↦ by
    change 1 ≤ y; linarith [hy.1]
  have hsub_5 : Set.Ioi (x - L) ⊆ Set.Ici (1 : ℝ) := fun y (hy : x - L < y) ↦ by
    change 1 ≤ y; linarith
  have hIci_split : ∫ y in Set.Ici (1 : ℝ), g y =
      ((∫ y in Set.Icc 1 (x / 2), g y) + ∫ y in Set.Ioc (x / 2) (x - L), g y) +
        ∫ y in Set.Ioi (x - L), g y := by
    have hset : Set.Ici (1 : ℝ) =
        (Set.Icc 1 (x / 2) ∪ Set.Ioc (x / 2) (x - L)) ∪ Set.Ioi (x - L) := by
      rw [Set.Icc_union_Ioc_eq_Icc (by linarith) (by linarith),
        Set.Icc_union_Ioi_eq_Ici (by linarith)]
    have hdisj1 : Disjoint (Set.Icc (1 : ℝ) (x / 2)) (Set.Ioc (x / 2) (x - L)) :=
      Set.disjoint_left.mpr fun _ (h1 : _ ≤ _ ∧ _) (h2 : _ < _ ∧ _) ↦ h2.1.not_ge h1.2
    have hdisj2 : Disjoint (Set.Icc (1 : ℝ) (x / 2) ∪ Set.Ioc (x / 2) (x - L)) (Set.Ioi (x - L)) :=
      Set.disjoint_left.mpr fun _ h1 (h2 : x - L < _) ↦
        h1.elim (fun (ha : _ ≤ _ ∧ _) ↦ h2.not_ge (ha.2.trans (by linarith)))
          fun (hb : _ < _ ∧ _) ↦ h2.not_ge hb.2
    rw [hset, setIntegral_union hdisj2 measurableSet_Ioi
        ((hg_Ici.mono_set hsub_3).union (hg_Ici.mono_set hsub_4)) (hg_Ici.mono_set hsub_5),
      setIntegral_union hdisj1 measurableSet_Ioc (hg_Ici.mono_set hsub_3) (hg_Ici.mono_set hsub_4)]
  have hI₁ : ∫ y in Set.Iic (-1 : ℝ), g y ≤ 0 :=
    setIntegral_nonpos measurableSet_Iic fun y (hy : y ≤ -1) ↦
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hanti.antitone (by linarith))) (hK.nonneg_J y)
  have hI₂ := nonlocalInnerOp_twSuperW_zone3 hK hβ₀ hβ₁ hL2 hω₂ hx fun z hz ↦ (hasymp z hz).2.2.2
  have hI₃ : ∫ y in Set.Icc 1 (x / 2), g y ≤ C₃ * x ^ (p + β - 1) * Real.exp (-x ^ β) := by
    have hmono3 : ∫ y in Set.Icc 1 (x / 2), g y ≤ (2 * β * twCL β p L * J₀) *
        ∫ y in Set.Icc 1 (x / 2),
          y ^ (1 : ℝ) * (x - y) ^ (p + β - 1) * Real.exp (-y ^ β - (x - y) ^ β) := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on (hg_Ici.mono_set hsub_3)
        (integrableOn_subexp_kernel_Icc hβ₀ zero_le_one (by linarith))
        measurableSet_Icc fun y hy ↦ ?_
      have hxyL : L ≤ x - y := by linarith [hy.2]
      have hconv_inc := convexOn_sub_shift_le_neg_mul_deriv hconv (by linarith : L ≤ x) hxyL
        (hc2.differentiable (by simp)).differentiableAt
      have hdiff_ub : twSuperW β p L (x - y) - twSuperW β p L x ≤
          y * (2 * β * twCL β p L * (x - y) ^ (p + β - 1) * Real.exp (-(x - y) ^ β)) := by
        linarith [mul_le_mul_of_nonneg_left
          (show -deriv (twSuperW β p L) (x - y) ≤
              2 * β * twCL β p L * (x - y) ^ (p + β - 1) * Real.exp (-(x - y) ^ β) by
            linarith [(hasymp (x - y) hxyL).1]) (by linarith [hy.1] : 0 ≤ y)]
      have hJ_ub := (hK.le_mul_Z hy.1).trans (mul_le_mul_of_nonneg_left (hZ y hy.1) hK.J₀_pos.le)
      have hm := mul_le_mul hdiff_ub hJ_ub (hK.nonneg_J y)
        (mul_nonneg (by linarith [hy.1]) (mul_nonneg (mul_nonneg (by positivity)
          (Real.rpow_nonneg (by linarith [hy.2]) _)) (Real.exp_nonneg _)))
      dsimp only [g]; refine hm.trans_eq ?_
      rw [Real.rpow_one, sub_eq_add_neg (-y ^ β), Real.exp_add]; ring
    have hcov3 := integral_Icc_subexp_cov (q := 1) (r := p + β - 1) (a := 1) (x := x)
      hβ₀ zero_le_one (by linarith) le_rfl (by linarith)
    have hcoeff_nn : 0 ≤ 2 * β * twCL β p L * J₀ := by have := hK.J₀_pos; positivity
    have hpow_comb : x ^ (1 + (p + β - 1) + 1) * x ^ (-(1 + 1 : ℝ)) = x ^ (p + β - 1) := by
      rw [← Real.rpow_add hxpos]; congr 1; ring
    have hm := hmono3.trans (mul_le_mul_of_nonneg_left
      (hcov3.trans (mul_le_mul_of_nonneg_left (hLs1 x (by linarith)) (by positivity))) hcoeff_nn)
    refine hm.trans_eq ?_
    rw [show (2 * β * twCL β p L * J₀) * (x ^ (1 + (p + β - 1) + 1) * Real.exp (-x ^ β) *
      (C_s1 * x ^ (-(1 + 1 : ℝ)))) = C₃ * (x ^ (1 + (p + β - 1) + 1) *
      x ^ (-(1 + 1 : ℝ))) * Real.exp (-x ^ β) by dsimp only [C₃]; ring, hpow_comb]
  have hI₄ : ∫ y in Set.Ioc (x / 2) (x - L), g y ≤ C₄ * x ^ (p + β - 1) * Real.exp (-x ^ β) := by
    have hmono4 : ∫ y in Set.Ioc (x / 2) (x - L), g y ≤ (J₀ * twCL β p L) *
        ∫ y in Set.Ioc (x / 2) (x - L),
          y ^ (0 : ℝ) * (x - y) ^ p * Real.exp (-y ^ β - (x - y) ^ β) := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on (hg_Ici.mono_set hsub_4)
        ((integrableOn_subexp_kernel_Icc hβ₀ le_rfl hp_pos.le).mono_set Set.Ioc_subset_Icc_self)
        measurableSet_Ioc fun y hy ↦ ?_
      have hy1 : 1 ≤ y := by linarith [hy.1]
      have hxyL : L ≤ x - y := by linarith [hy.2]
      have hJ_ub := (hK.le_mul_Z hy1).trans (mul_le_mul_of_nonneg_left (hZ y hy1) hK.J₀_pos.le)
      have hw_ub : twSuperW β p L (x - y) - twSuperW β p L x ≤
          twCL β p L * (x - y) ^ p * Real.exp (-(x - y) ^ β) := by
        rw [twSuperW_eq_right hL1 hxyL]; linarith [(hmem x).1]
      have hm := mul_le_mul hw_ub hJ_ub (hK.nonneg_J y)
        (mul_nonneg (mul_nonneg hCL_pos.le (Real.rpow_nonneg (by linarith) p)) (Real.exp_nonneg _))
      dsimp only [g]; refine hm.trans_eq ?_
      rw [Real.rpow_zero, one_mul, sub_eq_add_neg (-y ^ β), Real.exp_add]; ring
    have hsub_u : ∫ y in Set.Ioc (x / 2) (x - L),
          y ^ (0 : ℝ) * (x - y) ^ p * Real.exp (-y ^ β - (x - y) ^ β) =
        ∫ u in Set.Icc L (x / 2), u ^ p * (x - u) ^ (0 : ℝ) * Real.exp (-u ^ β - (x - u) ^ β) := by
      rw [← intervalIntegral.integral_of_le (by linarith),
        MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
      have h := intervalIntegral.integral_comp_sub_left
        (f := fun u : ℝ ↦ u ^ p * Real.exp (-(x - u) ^ β - u ^ β)) (a := x / 2) (b := x - L) x
      rw [show x - (x - L) = L by ring, show x - x / 2 = x / 2 by ring] at h
      refine ((intervalIntegral.integral_congr fun y _ ↦ by
        simp [Real.rpow_zero, sub_sub_cancel]).trans h).trans
        (intervalIntegral.integral_congr fun u _ ↦ by
          simp [Real.rpow_zero, sub_eq_add_neg, add_comm])
    have hcov4 : ∫ y in Set.Ioc (x / 2) (x - L),
          y ^ (0 : ℝ) * (x - y) ^ p * Real.exp (-y ^ β - (x - y) ^ β) ≤
        x ^ (p + 1) * Real.exp (-x ^ β) * ∫ z in Set.Icc (1 / x) (1 / 2),
          z ^ p * Real.exp (-x ^ β * (z ^ β + (1 - z) ^ β - 1)) := by
      rw [hsub_u]; simpa [add_zero] using
        integral_Icc_subexp_cov (q := p) (r := 0) (a := L) (x := x) hβ₀ hp_pos.le le_rfl hL1
          (by linarith)
    have hpow4 : x ^ (p + 1) * x ^ (-(p + 1)) = 1 := by
      rw [← Real.rpow_add hxpos, add_neg_cancel, Real.rpow_zero]
    have hC4_nn : 0 ≤ C₄ := by have := hK.J₀_pos; positivity
    have h1_le : 1 ≤ x ^ (p + β - 1) := Real.one_le_rpow hx1 (by linarith)
    have hm4 : ∫ y in Set.Ioc (x / 2) (x - L), g y ≤
        C₄ * (x ^ (p + 1) * x ^ (-(p + 1))) * Real.exp (-x ^ β) :=
      (hmono4.trans (mul_le_mul_of_nonneg_left
        (hcov4.trans (mul_le_mul_of_nonneg_left (hLsp x (by linarith)) (by positivity)))
        (mul_nonneg hK.J₀_pos.le hCL_pos.le))).trans_eq (by dsimp only [C₄]; ring)
    rw [hpow4] at hm4
    exact hm4.trans (by gcongr)
  have hI₅ : ∫ y in Set.Ioi (x - L), g y ≤ C₅ * x ^ (p + β - 1) * Real.exp (-x ^ β) := by
    have hxL1 : 1 ≤ x - L := by linarith
    have hint_exp5 : IntegrableOn (fun y : ℝ ↦ J₀ * Real.exp (-y ^ β)) (Set.Ioi (x - L)) volume :=
      ((by simpa using integrableOn_rpow_mul_exp_neg_rpow hβ₀ 0 :
        IntegrableOn (fun y : ℝ ↦ Real.exp (-y ^ β)) (Set.Ici (1 : ℝ)) volume).mono_set
        fun _ hy ↦ hxL1.trans hy.out.le).const_mul J₀
    have hmono5 : ∫ y in Set.Ioi (x - L), g y ≤ J₀ * ∫ y in Set.Ioi (x - L), Real.exp (-y ^ β) := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on (hg_Ici.mono_set hsub_5) hint_exp5 measurableSet_Ioi fun y hy ↦ ?_
      have hy1 : 1 ≤ y := hxL1.trans hy.out.le
      dsimp only [g]
      exact (mul_le_of_le_one_left (hK.nonneg_J y)
        (by linarith [(hmem (x - y)).2, (hmem x).1])).trans
        ((hK.le_mul_Z hy1).trans (mul_le_mul_of_nonneg_left (hZ y hy1) hK.J₀_pos.le))
    have hexp_le : Real.exp (-(x - L) ^ β) ≤ Real.exp (L ^ β) * Real.exp (-x ^ β) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have hsub := rpow_sub_ge_sub_rpow (by linarith : (0 : ℝ) ≤ x - L) (by linarith : x - L ≤ x)
        hβ₀.le hβ₁.le
      rw [show x - (x - L) = L by ring] at hsub; linarith
    have hprod5 : (x - L) ^ (1 - β) * Real.exp (-(x - L) ^ β) ≤
        x ^ (1 - β) * (Real.exp (L ^ β) * Real.exp (-x ^ β)) :=
      mul_le_mul (Real.rpow_le_rpow (by linarith) (by linarith) h1β.le) hexp_le
        (Real.exp_nonneg _) (Real.rpow_nonneg hxpos.le _)
    have hpow_p : x ^ (1 - β) ≤ x ^ (p + β - 1) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    have hC₅_nn : 0 ≤ C₅ := by have := hK.J₀_pos; positivity
    have h5a := (hmono5.trans (mul_le_mul_of_nonneg_left
      (htail_exp (x - L) hxL1).2 hK.J₀_pos.le)).trans_eq (by ring :
      J₀ * (C_tail * (x - L) ^ (1 - β) * Real.exp (-(x - L) ^ β)) =
        J₀ * C_tail * ((x - L) ^ (1 - β) * Real.exp (-(x - L) ^ β)))
    have h5b : ∫ y in Set.Ioi (x - L), g y ≤ C₅ * x ^ (1 - β) * Real.exp (-x ^ β) :=
      h5a.trans ((mul_le_mul_of_nonneg_left hprod5
        (mul_nonneg hK.J₀_pos.le hCtail_pos.le)).trans_eq (by dsimp only [C₅]; ring))
    exact h5b.trans (by gcongr)
  change nonlocalInnerOp J 1 (twSuperW β p L) x +
      ((∫ y in Set.Iic (-1 : ℝ), g y) + ∫ y in Set.Ici (1 : ℝ), g y) ≤
    (C₁ + C₃ + C₄ + C₅) * x ^ (p + β - 1) * Real.exp (-x ^ β)
  rw [hIci_split]; linarith

/-! ### Section 5: Lemma `\ref{utr}` (`\eqref{eti}`) and Full-Range `β ≥ 1/(α+1)` Reduction -/

/-- Uniform travelling-wave super-solution estimate for sub-exponential dispersal kernels:
for `α > 0`, `1 / (α + 1) ≤ β < 1`, `p ≥ 2 - 2 * β`, a decay kernel with sub-exponential tail
`Z z ≤ exp (-z ^ β)` for `z ≥ 1`, and a logarithmic Allee reaction `f`, there exist
`L > max 1 ((p / β) ^ (1 / β))` and `c₀ > 0` such that `twSuperW β p L` is a smooth strictly
decreasing super-solution uniformly for all `ε ∈ [0, 1]`. -/
theorem exists_twSuperW_supersol {J Z f : ℝ → ℝ} {J₀ J₁ R₀ α β r K ξ₀ p : ℝ}
    (hα : 0 < α) (hβ_lo : 1 / (α + 1) ≤ β) (hβ_hi : β < 1)
    (hK : IsDecayKernelHyp J Z J₀ J₁ R₀)
    (hZ : ∀ z ≥ 1, Z z ≤ Real.exp (-z ^ β))
    (hf : IsLogAlleeReaction f α r K ξ₀)
    (hp : 2 - 2 * β ≤ p) :
    ∃ L > max 1 ((p / β) ^ (1 / β)), ∃ c₀ > 0,
      StrictAnti (twSuperW β p L) ∧
      ContDiff ℝ 2 (twSuperW β p L) ∧
      (∀ x : ℝ, twSuperW β p L x ∈ Set.Ioo 0 1) ∧
      (∀ x : ℝ, deriv (twSuperW β p L) x < 0) ∧
      Tendsto (twSuperW β p L) atBot (nhds 1) ∧
      Tendsto (twSuperW β p L) atTop (nhds 0) ∧
      ∀ ε ∈ Set.Icc (0 : ℝ) 1, ∀ x : ℝ,
        ε * deriv (deriv (twSuperW β p L)) x + nonlocalPVOp J (twSuperW β p L) x +
          c₀ * deriv (twSuperW β p L) x + f (twSuperW β p L x) ≤ 0 := by
  have hβ₀ : 0 < β := lt_of_lt_of_le (div_pos zero_lt_one (by linarith)) hβ_lo
  have hp_pos : 0 < p := by linarith
  obtain ⟨L_z3, hLz3_gt, hLz3⟩ := exists_nonlocalPVOp_twSuperW_zone3 hK hZ hβ₀ hβ_hi hp
  have h1mhalf : 0 < 1 - (1 / 2 : ℝ) ^ β :=
    sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) hβ₀)
  have hlog_dom : Tendsto (fun x : ℝ ↦ p * Real.log x / x ^ β) atTop (nhds 0) := by
    have h0 := (tendsto_log_rpow_div_rpow_atTop 1 hβ₀).const_mul p
    rw [mul_zero] at h0
    refine h0.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x _; rw [Real.rpow_one, mul_div_assoc]
  rcases Filter.eventually_atTop.mp (hlog_dom.eventually (gt_mem_nhds (half_pos h1mhalf)))
    with ⟨L_log, hLlog⟩
  let L : ℝ := max L_z3 L_log
  have hL_gt : max 1 ((p / β) ^ (1 / β)) < L :=
    lt_of_le_of_lt (max_le (le_trans (by norm_num) (le_max_left _ _))
      (le_trans (by linarith) (le_max_right _ _))) (hLz3_gt.trans_le (le_max_left _ _))
  have hL2 : 2 ≤ L := (le_max_left _ _).trans (hLz3_gt.le.trans (le_max_left _ _))
  have hL1 : 1 ≤ L := by linarith
  have hLpos : 0 < L := by linarith
  obtain ⟨htail_neg, hc_pos, ω₁, hω₁, ω₂, hω₂, C_D, hCD_pos, hz3⟩ := hLz3 L (le_max_left _ _)
  have hanti := strictAnti_twSuperW hL1 hc_pos htail_neg
  have hc2 := contDiff_two_twSuperW (β := β) (p := p) hL1
  have hmem := twSuperW_mem_Ioo hL1 hc_pos htail_neg
  have hneg := deriv_twSuperW_neg hL1 hc_pos htail_neg
  have hJ := isSymmetricLevyKernel_of_decay hK
  obtain ⟨M_f, _, hMf⟩ := hf.le_mul_one_sub
  let c_left : ℝ := (∫ y in Set.Ici (1 : ℝ), J y) + M_f
  obtain ⟨_, M₂, _, hM₂_nn, _, hM₂⟩ := exists_twSuperW_deriv_bounds (p := p) hβ₀ hL1
  let C_8 : ℝ := (M₂ / 2) * (∫ y in Set.Icc (-1 : ℝ) 1, y ^ 2 * J y) +
      2 * 1 * ∫ y in {y : ℝ | 1 ≤ |y|}, J y
  have hC8_bd : ∀ x : ℝ, nonlocalPVOp J (twSuperW β p L) x ≤ C_8 := fun x ↦
    (le_abs_self _).trans (hJ.abs_nonlocalPVOp_le hc2
      (fun y ↦ by rw [abs_of_pos (hmem y).1]; exact (hmem y).2.le) hM₂)
  obtain ⟨x_m, _, hxm_min⟩ := isCompact_Icc.exists_isMinOn
    (show (Set.Icc (-2 : ℝ) (2 * L)).Nonempty from ⟨0, by linarith, by linarith⟩)
    ((hc2.continuous_deriv (by norm_num)).neg).continuousOn
  let m_d : ℝ := -deriv (twSuperW β p L) x_m
  have hmd_pos : 0 < m_d := neg_pos.mpr (hneg x_m)
  let c_mid : ℝ := (M₂ + max C_8 0 + r) / m_d
  let γ_log : ℝ := (1 - (1 / 2 : ℝ) ^ β) / 2
  have hγ_pos : 0 < γ_log := half_pos h1mhalf
  let C_5 : ℝ := r * twCL β p L / γ_log ^ α
  have hC₅_pos : 0 < C_5 :=
    div_pos (mul_pos hf.r_pos (twCL_pos hLpos)) (Real.rpow_pos_of_pos hγ_pos α)
  let c_right : ℝ := (ω₂ + C_D + C_5) / ω₁
  let c₀ : ℝ := max (max c_left c_mid) (max c_right 1)
  have hc₀_pos : 0 < c₀ := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨L, hL_gt, c₀, hc₀_pos, hanti, hc2, hmem, hneg,
    tendsto_twSuperW_atBot hL1, tendsto_twSuperW_atTop hβ₀ hL1, fun ε hε x ↦ ?_⟩
  rcases le_or_gt x (-2) with hx1 | hx1
  · have hD1 := nonlocalPVOp_twSuperW_zone1 hK hL1 hc_pos htail_neg hx1
    have hf1 : f (twSuperW β p L x) ≤ M_f * Real.exp x := by
      have hm := hMf (twSuperW β p L x) ⟨(hmem x).1.le, (hmem x).2.le⟩
      rw [twSuperW_eq_left hL1 (by linarith)] at hm ⊢; linarith
    have hε_term : ε * deriv (deriv (twSuperW β p L)) x ≤ 0 := by
      rw [deriv_deriv_twSuperW_eq_left hL1 (by linarith)]
      exact mul_nonpos_of_nonneg_of_nonpos hε.1 (neg_nonpos.mpr (Real.exp_nonneg x))
    rw [deriv_twSuperW_eq_left hL1 (by linarith)]
    have hneg_c : c₀ * (-Real.exp x) ≤ -c_left * Real.exp x := by
      linarith [mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_max_left _ _) : c_left ≤ c₀) (Real.exp_nonneg x)]
    dsimp only [c_left] at hneg_c; linarith
  · rcases lt_or_ge x (2 * L) with hx2 | hx2
    · have hε_term : ε * deriv (deriv (twSuperW β p L)) x ≤ M₂ :=
        (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hM₂ x)) hε.1).trans
          ((mul_le_mul_of_nonneg_right hε.2 hM₂_nn).trans_eq (one_mul M₂))
      have hD2 : nonlocalPVOp J (twSuperW β p L) x ≤ max C_8 0 := (hC8_bd x).trans (le_max_left _ _)
      have hf2 : f (twSuperW β p L x) ≤ r := hf.le_r ⟨(hmem x).1.le, (hmem x).2.le⟩
      have hd_le : deriv (twSuperW β p L) x ≤ -m_d := by
        have hmin : (-deriv (twSuperW β p L)) x_m ≤ (-deriv (twSuperW β p L)) x :=
          hxm_min ⟨hx1.le, hx2.le⟩
        change m_d ≤ -deriv (twSuperW β p L) x at hmin
        linarith
      have hmid_mul : M₂ + max C_8 0 + r ≤ c₀ * m_d := by
        have hm := mul_le_mul_of_nonneg_right
          ((le_max_right _ _).trans (le_max_left _ _) : c_mid ≤ c₀) hmd_pos.le
        rwa [div_mul_cancel₀ _ hmd_pos.ne'] at hm
      linarith [mul_le_mul_of_nonneg_left hd_le hc₀_pos.le]
    · obtain ⟨hd_ub, hdd_nn, hdd_ub, hD3⟩ := hz3 x hx2
      have hx1_ge : 1 ≤ x := by linarith
      have hx_pos : 0 < x := by linarith
      have hxL : L ≤ x := by linarith
      have h1log_ge : γ_log * x ^ β ≤ 1 - Real.log (twSuperW β p L x) := by
        rw [twSuperW_eq_right hL1 hxL, twCL_def]
        have h1me : 0 < (1 / 2 : ℝ) * (1 - Real.exp (-1)) :=
          mul_pos (by norm_num) one_sub_exp_neg_one_pos
        have hlog_eq : Real.log (1 / 2 * (1 - Real.exp (-1)) * L ^ (-p) * Real.exp (L ^ β) *
            x ^ p * Real.exp (-x ^ β)) =
            Real.log (1 / 2 * (1 - Real.exp (-1))) + (-p) * Real.log L + L ^ β +
              p * Real.log x - x ^ β := by
          rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
            Real.log_mul (by positivity) (Real.rpow_pos_of_pos hx_pos p).ne',
            Real.log_mul (by positivity) (Real.exp_pos _).ne',
            Real.log_mul h1me.ne' (Real.rpow_pos_of_pos hLpos (-p)).ne',
            Real.log_rpow hLpos, Real.log_exp, Real.log_rpow hx_pos, Real.log_exp]; ring
        rw [hlog_eq]
        have hlog_c_nonpos := Real.log_nonpos h1me.le (by linarith [Real.exp_pos (-1)])
        have hLβ_le : L ^ β ≤ (1 / 2 : ℝ) ^ β * x ^ β := by
          rw [← Real.mul_rpow (by norm_num) hx_pos.le]
          exact Real.rpow_le_rpow hLpos.le (by linarith) hβ₀.le
        have hplog_le : p * Real.log x ≤ γ_log * x ^ β :=
          (div_le_iff₀ (Real.rpow_pos_of_pos hx_pos β)).mp
            (hLlog x (le_trans (le_max_right L_z3 L_log) (by linarith))).le
        have hneg_pL : 0 ≤ p * Real.log L := mul_nonneg hp_pos.le (Real.log_nonneg hL1)
        dsimp only [γ_log] at *; linarith
      have hf3 : f (twSuperW β p L x) ≤ C_5 * x ^ (p + β - 1) * Real.exp (-x ^ β) := by
        have hden_ge : γ_log ^ α * x ^ (α * β) ≤ (1 - Real.log (twSuperW β p L x)) ^ α := by
          have h1 := Real.rpow_le_rpow
            (mul_nonneg hγ_pos.le (Real.rpow_nonneg hx_pos.le β)) h1log_ge hα.le
          rwa [Real.mul_rpow hγ_pos.le (Real.rpow_nonneg hx_pos.le β),
            ← Real.rpow_mul hx_pos.le, mul_comm β α] at h1
        have hdiv := div_le_div_of_nonneg_left (mul_nonneg hf.r_pos.le (hmem x).1.le)
          (mul_pos (Real.rpow_pos_of_pos hγ_pos α) (Real.rpow_pos_of_pos hx_pos _)) hden_ge
        have hrew : r * twSuperW β p L x / (γ_log ^ α * x ^ (α * β)) =
            C_5 * x ^ (p - α * β) * Real.exp (-x ^ β) := by
          rw [twSuperW_eq_right hL1 hxL]; dsimp only [C_5]
          calc r * (twCL β p L * x ^ p * Real.exp (-x ^ β)) / (γ_log ^ α * x ^ (α * β))
              = (r * twCL β p L / γ_log ^ α) * (x ^ p / x ^ (α * β)) * Real.exp (-x ^ β) := by ring
            _ = (r * twCL β p L / γ_log ^ α) * x ^ (p - α * β) * Real.exp (-x ^ β) := by
                rw [Real.rpow_sub hx_pos]
        have hpow_le : x ^ (p - α * β) ≤ x ^ (p + β - 1) := by
          have hba := (div_le_iff₀ (show (0 : ℝ) < α + 1 by linarith)).mp hβ_lo
          exact Real.rpow_le_rpow_of_exponent_le hx1_ge (by linarith)
        exact (((hf.upper_bound_one_sub_log ⟨(hmem x).1, (hmem x).2.le⟩).trans hdiv).trans_eq
          hrew).trans (by gcongr)
      have hε3 : ε * deriv (deriv (twSuperW β p L)) x ≤
          ω₂ * x ^ (p + β - 1) * Real.exp (-x ^ β) := by
        have hpow_le : x ^ (p + 2 * β - 2) ≤ x ^ (p + β - 1) :=
          Real.rpow_le_rpow_of_exponent_le hx1_ge (by linarith)
        exact ((mul_le_mul_of_nonneg_right hε.2 hdd_nn).trans_eq (one_mul _)).trans
          (hdd_ub.trans (by gcongr))
      have hcr_mul : ω₂ + C_D + C_5 ≤ c₀ * ω₁ := by
        have hm := mul_le_mul_of_nonneg_right
          ((le_max_left _ _).trans (le_max_right _ _) : c_right ≤ c₀) hω₁.le
        rwa [div_mul_cancel₀ _ hω₁.ne'] at hm
      have hcd3 : c₀ * deriv (twSuperW β p L) x ≤
          -(c₀ * ω₁) * x ^ (p + β - 1) * Real.exp (-x ^ β) := by
        linarith [mul_le_mul_of_nonneg_left hd_ub hc₀_pos.le]
      have hfinal : (-(c₀ * ω₁) + (ω₂ + C_D + C_5)) *
          (x ^ (p + β - 1) * Real.exp (-x ^ β)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith)
          (mul_nonneg (Real.rpow_nonneg hx_pos.le _) (Real.exp_nonneg _))
      linarith

/-- Full-range travelling-wave super-solution reduction for any `β ≥ 1 / (α + 1)`, covering the
super-exponential regime `β ≥ 1` by monotone reduction to an exponent `β' ∈ [1 / (α + 1), 1)`. -/
theorem exists_twSuperW_supersol_of_ge {J Z f : ℝ → ℝ} {J₀ J₁ R₀ α β r K ξ₀ : ℝ}
    (hα : 0 < α) (hβ_lo : 1 / (α + 1) ≤ β)
    (hK : IsDecayKernelHyp J Z J₀ J₁ R₀)
    (hZ : ∀ z ≥ 1, Z z ≤ Real.exp (-z ^ β))
    (hf : IsLogAlleeReaction f α r K ξ₀) :
    ∃ β' ∈ Set.Ico (1 / (α + 1)) 1, ∃ p > 0, ∃ L > max 1 ((p / β') ^ (1 / β')), ∃ c₀ > 0,
      StrictAnti (twSuperW β' p L) ∧
      ContDiff ℝ 2 (twSuperW β' p L) ∧
      (∀ x : ℝ, twSuperW β' p L x ∈ Set.Ioo 0 1) ∧
      (∀ x : ℝ, deriv (twSuperW β' p L) x < 0) ∧
      Tendsto (twSuperW β' p L) atBot (nhds 1) ∧
      Tendsto (twSuperW β' p L) atTop (nhds 0) ∧
      ∀ ε ∈ Set.Icc (0 : ℝ) 1, ∀ x : ℝ,
        ε * deriv (deriv (twSuperW β' p L)) x + nonlocalPVOp J (twSuperW β' p L) x +
          c₀ * deriv (twSuperW β' p L) x + f (twSuperW β' p L x) ≤ 0 := by
  let β' : ℝ := if β < 1 then β else max (1 / (α + 1)) (1 / 2)
  have h1a_lt : 1 / (α + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hβ'_lo : 1 / (α + 1) ≤ β' := by
    dsimp only [β']; split_ifs <;> [exact hβ_lo; exact le_max_left _ _]
  have hβ'_hi : β' < 1 := by
    dsimp only [β']; split_ifs with h
    · exact h
    · exact max_lt h1a_lt (by norm_num)
  have hβ'_le : β' ≤ β := by
    dsimp only [β']; split_ifs with h
    · exact le_rfl
    · exact (max_lt h1a_lt (by norm_num : (1 / 2 : ℝ) < 1)).le.trans (le_of_not_gt h)
  have hZ' : ∀ z ≥ 1, Z z ≤ Real.exp (-z ^ β') := fun z hz ↦
    (hZ z hz).trans (Real.exp_le_exp.mpr
      (neg_le_neg (Real.rpow_le_rpow_of_exponent_le hz hβ'_le)))
  obtain ⟨L, hL, c₀, hc₀, hrest⟩ :=
    exists_twSuperW_supersol hα hβ'_lo hβ'_hi hK hZ' hf (p := 2 - 2 * β') le_rfl
  exact ⟨β', ⟨hβ'_lo, hβ'_hi⟩, 2 - 2 * β', by linarith, L, hL, c₀, hc₀, hrest⟩

end Papers.arxiv_2412_06505.TravellingWave
end
