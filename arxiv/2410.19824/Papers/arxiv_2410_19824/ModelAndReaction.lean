module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivia Chandrasekhar, Christopher K. R. T.
   Jones, Blake Barker, Rodman Linn, "The impact of a wind switch on the stability of traveling
   fronts in a reaction-diffusion model of fire propagation", arXiv:2410.19824 (v1),
   https://arxiv.org/abs/2410.19824. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.BistableTravelingWave.Existence

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Combustion Reaction-Diffusion Model and Constant-Wind Traveling Fronts

Formalization of Sections 2–4 of Chandrasekhar, Jones, Barker, and Linn (`arXiv:2410.19824v1`):
the one-dimensional fire-layer temperature PDE
$$
  \frac{\partial u}{\partial t} = \frac{\partial^2 u}{\partial x^2}
    - w \frac{\partial u}{\partial x} + v^* r(u) - l u,
$$
the Arrhenius combustion rate $r(u) = e^{-1/u}$ for $u > 0$ ($0$ for $u \le 0$), the bistability
threshold $v^* > e \cdot l$ yielding three equilibria $0 = u_0 < u_1 < 1 < u_2$, and the affine
rescaling bridge to `ODE.IsCompactIntervalBistable` and `ODE.bistableWaveSpeed` establishing
existence, uniqueness, and negative wave speed $\hat{c} < 0$ in the constant-wind regime.

## Main declarations

* `Papers.arxiv_2410_19824.arrheniusRate`, `Papers.arxiv_2410_19824.arrheniusRateDeriv`,
  `Papers.arxiv_2410_19824.hasDerivAt_arrheniusRate`,
  `Papers.arxiv_2410_19824.contDiff_one_arrheniusRate`,
  `Papers.arxiv_2410_19824.lipschitzWith_arrheniusRate`.
* `Papers.arxiv_2410_19824.fireReaction`, `Papers.arxiv_2410_19824.fireReactionDeriv`,
  `Papers.arxiv_2410_19824.IsFirePDEModelSol`,
  `Papers.arxiv_2410_19824.isFirePDEModelSol_traveling_iff`.
* `Papers.arxiv_2410_19824.fireReaction_neg_of_lt_exp_mul`,
  `Papers.arxiv_2410_19824.exists_unique_bistable_roots_fireReaction`.
* `Papers.arxiv_2410_19824.IsFireBistableNonlinearity`,
  `Papers.arxiv_2410_19824.isFireBistableNonlinearity_fireReaction`,
  `Papers.arxiv_2410_19824.rescaledReaction`,
  `Papers.arxiv_2410_19824.isCompactIntervalBistable_rescaledReaction`.
* `Papers.arxiv_2410_19824.IsConstantWindFront`, `Papers.arxiv_2410_19824.constWindSpeed`,
  `Papers.arxiv_2410_19824.constWindProfile`,
  `Papers.arxiv_2410_19824.exists_unique_isConstantWindFront`,
  `Papers.arxiv_2410_19824.constWindSpeed_neg_iff`,
  `Papers.arxiv_2410_19824.benchmark_fireReaction_bistable`.

## Source correspondence

* Section 2, eqs. (1)–(2):
  `arrheniusRate`, `fireReaction`, `IsFirePDEModelSol`.
* Section 3, eqs. (3)–(6):
  `isFirePDEModelSol_traveling_iff`, `fireReaction_neg_of_lt_exp_mul`,
  `exists_unique_bistable_roots_fireReaction`.
* Section 4, eqs. (7)–(9):
  `IsConstantWindFront`, `constWindSpeed`, `constWindProfile`,
  `exists_unique_isConstantWindFront`, `constWindSpeed_neg_iff`.

## Formalization Notes

None in Sections 2–4.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped NNReal

noncomputable section

namespace Papers.arxiv_2410_19824

/-! ### 1. Arrhenius Combustion Rate and Regularity -/

section Arrhenius

/-- Piecewise Arrhenius combustion rate `r(u) = exp (-1 / u)` for `u > 0` and `0` for `u ≤ 0`. -/
def arrheniusRate (u : ℝ) : ℝ :=
  if 0 < u then Real.exp (-1 / u) else 0

/-- Function-level defining equation for `arrheniusRate`. -/
theorem arrheniusRate_def :
    arrheniusRate = fun u ↦ if 0 < u then Real.exp (-1 / u) else 0 := rfl

@[simp, grind =]
theorem arrheniusRate_of_pos {u : ℝ} (hu : 0 < u) :
    arrheniusRate u = Real.exp (-1 / u) := ite_eq_left_iff.mpr fun h ↦ absurd hu h

@[simp, grind =]
theorem arrheniusRate_of_nonpos {u : ℝ} (hu : u ≤ 0) :
    arrheniusRate u = 0 := ite_eq_right_iff.mpr fun h ↦ absurd hu (not_le.mpr h)

theorem arrheniusRate_zero : arrheniusRate 0 = 0 := arrheniusRate_of_nonpos le_rfl

theorem arrheniusRate_nonneg (u : ℝ) : 0 ≤ arrheniusRate u := by
  by_cases hu : 0 < u
  · rw [arrheniusRate_of_pos hu]; exact (Real.exp_pos _).le
  · rw [arrheniusRate_of_nonpos (not_lt.mp hu)]

theorem arrheniusRate_lt_one (u : ℝ) : arrheniusRate u < 1 := by
  by_cases hu : 0 < u
  · rw [arrheniusRate_of_pos hu]
    exact Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hu)
  · rw [arrheniusRate_of_nonpos (not_lt.mp hu)]; exact zero_lt_one

/-- Derivative `r'(u) = u⁻² exp (-1 / u)` for `u > 0` and `0` for `u ≤ 0`. -/
def arrheniusRateDeriv (u : ℝ) : ℝ :=
  if 0 < u then Real.exp (-1 / u) / u ^ 2 else 0

/-- Function-level defining equation for `arrheniusRateDeriv`. -/
theorem arrheniusRateDeriv_def :
    arrheniusRateDeriv = fun u ↦ if 0 < u then Real.exp (-1 / u) / u ^ 2 else 0 := rfl

@[simp, grind =]
theorem arrheniusRateDeriv_of_pos {u : ℝ} (hu : 0 < u) :
    arrheniusRateDeriv u = Real.exp (-1 / u) / u ^ 2 := ite_eq_left_iff.mpr fun h ↦ absurd hu h

@[simp, grind =]
theorem arrheniusRateDeriv_of_nonpos {u : ℝ} (hu : u ≤ 0) :
    arrheniusRateDeriv u = 0 := ite_eq_right_iff.mpr fun h ↦ absurd hu (not_le.mpr h)

theorem arrheniusRateDeriv_zero : arrheniusRateDeriv 0 = 0 := arrheniusRateDeriv_of_nonpos le_rfl

theorem arrheniusRateDeriv_nonneg (u : ℝ) : 0 ≤ arrheniusRateDeriv u := by
  by_cases hu : 0 < u
  · rw [arrheniusRateDeriv_of_pos hu]; positivity
  · rw [arrheniusRateDeriv_of_nonpos (not_lt.mp hu)]

private lemma inv_cubed_mul_exp_neg_le_six {x : ℝ} (hx : 0 < x) :
    x ^ 3 * Real.exp (-x) ≤ 6 := by
  have hsum := Real.sum_le_exp_of_nonneg hx.le 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
  norm_num at hsum
  have hexp : x ^ 3 / 6 ≤ Real.exp x := by
    have : 0 ≤ 1 + x + x ^ 2 / 2 := by positivity
    linarith
  rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos x)]
  linarith

theorem arrheniusRateDeriv_le_two (u : ℝ) : arrheniusRateDeriv u ≤ 2 := by
  by_cases hu : 0 < u
  · rw [arrheniusRateDeriv_of_pos hu]
    set x : ℝ := 1 / u
    have hx : 0 < x := div_pos one_pos hu
    have heq : Real.exp (-1 / u) / u ^ 2 = x ^ 2 * Real.exp (-x) := by
      dsimp [x]; field_simp [hu.ne']
    rw [heq]
    have hsum := Real.sum_le_exp_of_nonneg hx.le 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
    norm_num at hsum
    have hexp : x ^ 2 / 2 ≤ Real.exp x := by
      have : 0 ≤ 1 + x := by positivity
      linarith
    rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos x)]
    linarith
  · rw [arrheniusRateDeriv_of_nonpos (not_lt.mp hu)]; norm_num

private lemma hasDerivAt_arrheniusRate_pos {u : ℝ} (hu : 0 < u) :
    HasDerivAt arrheniusRate (arrheniusRateDeriv u) u := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -1 / t) (1 / u ^ 2) u := by
    refine (((hasDerivAt_inv hu.ne').const_mul (-1 : ℝ)).congr_of_eventuallyEq
      (.of_forall fun t ↦ by ring)).congr_deriv ?_
    ring
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-1 / t)) (Real.exp (-1 / u) * (1 / u ^ 2)) u :=
    h1.exp
  refine (h2.congr_of_eventuallyEq (eventually_of_mem (Ioi_mem_nhds hu) fun t ht ↦
    arrheniusRate_of_pos ht)).congr_deriv ?_
  rw [arrheniusRateDeriv_of_pos hu]; ring

private lemma hasDerivAt_arrheniusRate_zero : HasDerivAt arrheniusRate 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhds]
  intro ε hε
  refine eventually_nhdsWithin_iff.mpr
    (Metric.eventually_nhds_iff.mpr ⟨ε / 2, by positivity, fun u hu hne ↦ ?_⟩)
  rw [slope_def_field, arrheniusRate_zero, sub_zero, sub_zero, dist_zero_right, Real.norm_eq_abs]
  rcases lt_trichotomy u 0 with hneg | rfl | hpos
  · simp [arrheniusRate_of_nonpos hneg.le, hε]
  · exact absurd rfl hne
  · rw [arrheniusRate_of_pos hpos, abs_of_pos (div_pos (Real.exp_pos _) hpos)]
    have h2 : Real.exp (-1 / u) / u ^ 2 ≤ 2 := by
      simpa [arrheniusRateDeriv_of_pos hpos] using arrheniusRateDeriv_le_two u
    have hbd : Real.exp (-1 / u) / u ≤ 2 * u := by
      have hmul := mul_le_mul_of_nonneg_left h2 hpos.le
      have heq : u * (Real.exp (-1 / u) / u ^ 2) = Real.exp (-1 / u) / u := by
        field_simp [hpos.ne']
      linarith
    rw [Real.dist_eq, sub_zero, abs_of_pos hpos] at hu
    linarith

/-- Pointwise differentiability of `arrheniusRate` at every `u ∈ ℝ`. -/
theorem hasDerivAt_arrheniusRate (u : ℝ) :
    HasDerivAt arrheniusRate (arrheniusRateDeriv u) u := by
  rcases lt_trichotomy u 0 with hneg | rfl | hpos
  · rw [arrheniusRateDeriv_of_nonpos hneg.le]
    exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq
      (eventually_of_mem (Iio_mem_nhds hneg) fun _ ht ↦ arrheniusRate_of_nonpos ht.le)
  · rw [arrheniusRateDeriv_zero]; exact hasDerivAt_arrheniusRate_zero
  · exact hasDerivAt_arrheniusRate_pos hpos

/-- `deriv arrheniusRate = arrheniusRateDeriv` everywhere on `ℝ`. -/
theorem deriv_arrheniusRate (u : ℝ) : deriv arrheniusRate u = arrheniusRateDeriv u :=
  (hasDerivAt_arrheniusRate u).deriv

private lemma continuousAt_arrheniusRateDeriv_zero : ContinuousAt arrheniusRateDeriv 0 := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨ε / 6, by positivity, fun u hu ↦ ?_⟩
  rw [arrheniusRateDeriv_zero, Real.dist_eq, sub_zero,
    abs_of_nonneg (arrheniusRateDeriv_nonneg u)]
  rcases le_or_gt u 0 with hle | hpos
  · simp [arrheniusRateDeriv_of_nonpos hle, hε]
  · rw [arrheniusRateDeriv_of_pos hpos]
    set x : ℝ := 1 / u
    have hx : 0 < x := div_pos one_pos hpos
    have h6 := inv_cubed_mul_exp_neg_le_six hx
    have hsq : Real.exp (-1 / u) / u ^ 2 = u * (x ^ 3 * Real.exp (-x)) := by
      dsimp [x]; field_simp [hpos.ne']
    rw [Real.dist_eq, sub_zero, abs_of_pos hpos] at hu
    have hbd : Real.exp (-1 / u) / u ^ 2 ≤ 6 * u := by
      rw [hsq]; nlinarith
    linarith

/-- Continuity of `arrheniusRateDeriv` on `ℝ`. -/
theorem continuous_arrheniusRateDeriv : Continuous arrheniusRateDeriv := by
  rw [continuous_iff_continuousAt]; intro u
  rcases lt_trichotomy u 0 with hneg | rfl | hpos
  · refine (continuousAt_const (x := u) (y := (0 : ℝ))).congr
      (eventually_of_mem (Iio_mem_nhds hneg) fun _ ht ↦ ?_)
    rw [arrheniusRateDeriv_of_nonpos ht.le]
  · exact continuousAt_arrheniusRateDeriv_zero
  · have hcont : ContinuousAt (fun t : ℝ ↦ Real.exp (-1 / t) / t ^ 2) u := by
      have h1 : ContinuousAt (fun t : ℝ ↦ -1 / t) u :=
        continuousAt_const.div continuousAt_id hpos.ne'
      exact (Real.continuous_exp.continuousAt.comp h1).div
        (continuousAt_id.pow 2) (pow_ne_zero 2 hpos.ne')
    exact hcont.congr (eventually_of_mem (Ioi_mem_nhds hpos) fun _ ht ↦
      (arrheniusRateDeriv_of_pos ht).symm)

/-- `arrheniusRate` is continuously differentiable (`C¹`) on `ℝ`. -/
theorem contDiff_one_arrheniusRate : ContDiff ℝ 1 arrheniusRate := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun u ↦ (hasDerivAt_arrheniusRate u).differentiableAt, ?_⟩
  rw [show deriv arrheniusRate = arrheniusRateDeriv from funext deriv_arrheniusRate]
  exact continuous_arrheniusRateDeriv

/-- `arrheniusRate` is globally `2`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_arrheniusRate : LipschitzWith 2 arrheniusRate :=
  lipschitzWith_of_nnNorm_deriv_le (contDiff_one_arrheniusRate.differentiable one_ne_zero)
    fun u ↦ by
      rw [deriv_arrheniusRate, Real.nnNorm_of_nonneg (arrheniusRateDeriv_nonneg u)]
      exact_mod_cast arrheniusRateDeriv_le_two u

end Arrhenius

/-! ### 2. Fire Reaction Term, PDE Model, and Traveling-Wave Reduction -/

section FireModel

/-- Net combustion reaction term `f(u, v*) = v* r(u) - l u`. -/
def fireReaction (vStar l u : ℝ) : ℝ :=
  vStar * arrheniusRate u - l * u

/-- Function-level defining equation for `fireReaction`. -/
theorem fireReaction_def (vStar l : ℝ) :
    fireReaction vStar l = fun u ↦ vStar * arrheniusRate u - l * u := rfl

@[simp, grind =]
theorem fireReaction_apply (vStar l u : ℝ) :
    fireReaction vStar l u = vStar * arrheniusRate u - l * u := rfl

theorem fireReaction_zero (vStar l : ℝ) : fireReaction vStar l 0 = 0 := by
  simp [fireReaction_apply]

/-- Derivative `f'(u, v*) = v* r'(u) - l` of the combustion reaction term. -/
def fireReactionDeriv (vStar l u : ℝ) : ℝ :=
  vStar * arrheniusRateDeriv u - l

/-- Function-level defining equation for `fireReactionDeriv`. -/
theorem fireReactionDeriv_def (vStar l : ℝ) :
    fireReactionDeriv vStar l = fun u ↦ vStar * arrheniusRateDeriv u - l := rfl

@[simp, grind =]
theorem fireReactionDeriv_apply (vStar l u : ℝ) :
    fireReactionDeriv vStar l u = vStar * arrheniusRateDeriv u - l := rfl

theorem fireReactionDeriv_zero (vStar l : ℝ) : fireReactionDeriv vStar l 0 = -l := by
  simp [fireReactionDeriv_apply]

theorem hasDerivAt_fireReaction (vStar l u : ℝ) :
    HasDerivAt (fireReaction vStar l) (fireReactionDeriv vStar l u) u := by
  have h1 : HasDerivAt (fun t : ℝ ↦ vStar * arrheniusRate t) (vStar * arrheniusRateDeriv u) u :=
    (hasDerivAt_arrheniusRate u).const_mul vStar
  have h2 : HasDerivAt (fun t : ℝ ↦ l * t) l u := by
    simpa using (hasDerivAt_id u).const_mul l
  exact h1.sub h2

theorem deriv_fireReaction (vStar l u : ℝ) :
    deriv (fireReaction vStar l) u = fireReactionDeriv vStar l u :=
  (hasDerivAt_fireReaction vStar l u).deriv

theorem contDiff_one_fireReaction (vStar l : ℝ) : ContDiff ℝ 1 (fireReaction vStar l) := by
  rw [fireReaction_def]
  exact (contDiff_const.mul contDiff_one_arrheniusRate).sub (contDiff_const.mul contDiff_id)

theorem lipschitzWith_fireReaction (vStar l : ℝ) :
    LipschitzWith (2 * ‖vStar‖₊ + ‖l‖₊) (fireReaction vStar l) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, fireReaction_apply, fireReaction_apply]
  have hdiff : (vStar * arrheniusRate x - l * x) - (vStar * arrheniusRate y - l * y) =
      vStar * (arrheniusRate x - arrheniusRate y) - l * (x - y) := by ring
  rw [hdiff]
  have hr : |arrheniusRate x - arrheniusRate y| ≤ 2 * |x - y| := by
    simpa [Real.dist_eq] using lipschitzWith_arrheniusRate.dist_le_mul x y
  have h1 : |vStar * (arrheniusRate x - arrheniusRate y)| ≤ 2 * |vStar| * |x - y| := by
    rw [abs_mul]; nlinarith [abs_nonneg vStar]
  have h2 : |l * (x - y)| = |l| * |x - y| := abs_mul l (x - y)
  have htri := abs_sub (vStar * (arrheniusRate x - arrheniusRate y)) (l * (x - y))
  simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat, coe_nnNorm, Real.norm_eq_abs]
  linarith

/-- A space-time temperature field `u : ℝ → ℝ → ℝ` (written `u x t`) solves the 1D fire-layer
reaction-diffusion-advection PDE `∂ₜ u = ∂ₓₓ u - w ∂ₓ u + v* r(u) - l u`. -/
def IsFirePDEModelSol (vStar l : ℝ) (w u : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t : ℝ,
    HasDerivAt (fun s ↦ u x s)
      (deriv (deriv (fun y ↦ u y t)) x - w x t * deriv (fun y ↦ u y t) x +
        fireReaction vStar l (u x t)) t ∧
    HasDerivAt (fun y ↦ u y t) (deriv (fun y ↦ u y t) x) x ∧
    HasDerivAt (fun y ↦ deriv (fun y' ↦ u y' t) y) (deriv (deriv (fun y' ↦ u y' t)) x) x

theorem isFirePDEModelSol_def (vStar l : ℝ) (w u : ℝ → ℝ → ℝ) :
    IsFirePDEModelSol vStar l w u =
      (∀ x t : ℝ,
        HasDerivAt (fun s ↦ u x s)
          (deriv (deriv (fun y ↦ u y t)) x - w x t * deriv (fun y ↦ u y t) x +
            fireReaction vStar l (u x t)) t ∧
        HasDerivAt (fun y ↦ u y t) (deriv (fun y ↦ u y t) x) x ∧
        HasDerivAt (fun y ↦ deriv (fun y' ↦ u y' t) y) (deriv (deriv (fun y' ↦ u y' t)) x) x) :=
  rfl

/-- Traveling-wave reduction: for `U(x, t) = u(x - c t)` and co-moving wind `w(x, t) = w₀(x - c t)`,
`U` solves the fire-layer PDE if and only if `-u''(z) - (c - w₀(z)) u'(z) = f(u(z))` for all `z`. -/
theorem isFirePDEModelSol_traveling_iff {vStar l c : ℝ} {w₀ u : ℝ → ℝ}
    (hu : ContDiff ℝ 2 u) :
    IsFirePDEModelSol vStar l (fun x t ↦ w₀ (x - c * t)) (fun x t ↦ u (x - c * t)) ↔
      ∀ z : ℝ, -deriv (deriv u) z - (c - w₀ z) * deriv u z = fireReaction vStar l (u z) := by
  have hu1 : Differentiable ℝ u := hu.differentiable (by decide)
  have hu2 : Differentiable ℝ (deriv u) :=
    (contDiff_succ_iff_deriv.mp hu).2.2.differentiable one_ne_zero
  have hdx : ∀ t y : ℝ, deriv (fun y' ↦ u (y' - c * t)) y = deriv u (y - c * t) := fun t y ↦ by
    simpa [Function.comp_def] using ((hu1 (y - c * t)).hasDerivAt.comp y
      ((hasDerivAt_id y).sub_const (c * t))).deriv
  have hdxx : ∀ t x : ℝ,
      deriv (deriv (fun y' ↦ u (y' - c * t))) x = deriv (deriv u) (x - c * t) := fun t x ↦ by
    rw [show deriv (fun y' ↦ u (y' - c * t)) = fun y ↦ deriv u (y - c * t) from funext (hdx t)]
    simpa [Function.comp_def] using ((hu2 (x - c * t)).hasDerivAt.comp x
      ((hasDerivAt_id x).sub_const (c * t))).deriv
  have hdt : ∀ x t : ℝ, HasDerivAt (fun s ↦ u (x - c * s)) (-c * deriv u (x - c * t)) t :=
    fun x t ↦ by
      have harg : HasDerivAt (fun s ↦ x - c * s) (-c) t := by
        simpa using ((hasDerivAt_id t).const_mul c).const_sub x
      simpa [Function.comp_def, mul_comm] using (hu1 (x - c * t)).hasDerivAt.comp t harg
  constructor
  · intro hsol z
    obtain ⟨ht, _, _⟩ := hsol z 0
    have heq := (hdt z 0).unique ht
    rw [hdx 0 z, hdxx 0 z] at heq
    simp only [mul_zero, sub_zero] at heq
    linarith
  · intro hode x t
    refine ⟨(hdt x t).congr_deriv ?_, ?_, ?_⟩
    · rw [hdx t x, hdxx t x]
      linarith [hode (x - c * t)]
    · rw [hdx t x]
      simpa [Function.comp_def] using (hu1 (x - c * t)).hasDerivAt.comp x
        ((hasDerivAt_id x).sub_const (c * t))
    · have hfn : deriv (fun y' ↦ u (y' - c * t)) = fun y ↦ deriv u (y - c * t) := funext (hdx t)
      have hd2 : HasDerivAt (fun y ↦ deriv u (y - c * t)) (deriv (deriv u) (x - c * t)) x := by
        simpa [Function.comp_def] using (hu2 (x - c * t)).hasDerivAt.comp x
          ((hasDerivAt_id x).sub_const (c * t))
      rw [hfn]
      simpa [hd2.deriv] using hd2

end FireModel

/-! ### 3. Bistability Threshold and Equilibria of the Combustion Nonlinearity -/

section BistabilityRoots

private noncomputable def scaledArrhenius (u : ℝ) : ℝ :=
  Real.exp (-1 / u) / u

private lemma hasDerivAt_scaledArrhenius {u : ℝ} (hu : 0 < u) :
    HasDerivAt scaledArrhenius ((1 - u) * Real.exp (-1 / u) / u ^ 3) u := by
  have h0 : HasDerivAt (fun t : ℝ ↦ -1 / t) (1 / u ^ 2) u := by
    refine (((hasDerivAt_inv hu.ne').const_mul (-1 : ℝ)).congr_of_eventuallyEq
      (.of_forall fun t ↦ by ring)).congr_deriv ?_
    ring
  refine (h0.exp.div (hasDerivAt_id u) hu.ne').congr_deriv ?_
  simp only [id_eq]
  field_simp [hu.ne']

private lemma strictMonoOn_scaledArrhenius : StrictMonoOn scaledArrhenius (Ioc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioc 0 1)
    (fun u hu ↦ ((Real.continuous_exp.continuousAt.comp
      (continuousAt_const.div continuousAt_id hu.1.ne')).div continuousAt_id
      hu.1.ne').continuousWithinAt)
    fun u hu ↦ ?_
  rw [interior_Ioc] at hu
  rw [(hasDerivAt_scaledArrhenius hu.1).deriv]
  exact div_pos (mul_pos (sub_pos.mpr hu.2) (Real.exp_pos _)) (pow_pos hu.1 3)

private lemma strictAntiOn_scaledArrhenius : StrictAntiOn scaledArrhenius (Ici 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 1)
    (fun u (hu : 1 ≤ u) ↦ ((Real.continuous_exp.continuousAt.comp
      (continuousAt_const.div continuousAt_id (zero_lt_one.trans_le hu).ne')).div continuousAt_id
      (zero_lt_one.trans_le hu).ne').continuousWithinAt)
    fun u hu ↦ ?_
  rw [interior_Ici] at hu
  rw [(hasDerivAt_scaledArrhenius (zero_lt_one.trans hu)).deriv]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr hu) (Real.exp_pos _))
    (pow_pos (zero_lt_one.trans hu) 3)

private lemma scaledArrhenius_one : scaledArrhenius 1 = Real.exp (-1) := by
  simp [scaledArrhenius]

private lemma scaledArrhenius_le_exp_neg_one {u : ℝ} (hu : 0 < u) :
    scaledArrhenius u ≤ Real.exp (-1) := by
  rcases le_or_gt u 1 with hle | hgt
  · rw [← scaledArrhenius_one]
    exact strictMonoOn_scaledArrhenius.monotoneOn ⟨hu, hle⟩ ⟨zero_lt_one, le_rfl⟩ hle
  · rw [← scaledArrhenius_one]
    exact strictAntiOn_scaledArrhenius.antitoneOn le_rfl hgt.le hgt.le

/-- Below the bistability threshold `v* < exp 1 * l`, the combustion reaction `fireReaction vStar l`
is strictly negative for all `u > 0` (no auto-ignition or burning equilibrium exists). -/
theorem fireReaction_neg_of_lt_exp_mul {vStar l u : ℝ} (hv0 : 0 ≤ vStar)
    (hv : vStar < Real.exp 1 * l) (hu : 0 < u) :
    fireReaction vStar l u < 0 := by
  rw [fireReaction_apply, arrheniusRate_of_pos hu]
  have h1 : Real.exp (-1 / u) ≤ Real.exp (-1) * u :=
    (div_le_iff₀ hu).mp (scaledArrhenius_le_exp_neg_one hu)
  have h2 : vStar * Real.exp (-1 / u) ≤ vStar * (Real.exp (-1) * u) :=
    mul_le_mul_of_nonneg_left h1 hv0
  have h3 : vStar * Real.exp (-1) < l := by
    rw [Real.exp_neg, mul_inv_lt_iff₀ (Real.exp_pos 1), mul_comm l]
    exact hv
  nlinarith

/-- Above the bistability threshold `v* > exp 1 * l`, `fireReaction vStar l` has unique roots
`u₁ ∈ (0, 1)` (auto-ignition temperature) and `u₂ ∈ (1, v* / l + 1)` (maximum temperature),
with `f'(0) < 0`, `f'(u₁) > 0`, `f'(u₂) < 0`, `f < 0` on `(0, u₁)`, `f > 0` on `(u₁, u₂)`,
and `f < 0` on `(u₂, ∞)`. -/
theorem exists_unique_bistable_roots_fireReaction {vStar l : ℝ} (hl : 0 < l)
    (hv : Real.exp 1 * l < vStar) :
    ∃ u₁ u₂ : ℝ,
      0 < u₁ ∧ u₁ < 1 ∧ 1 < u₂ ∧
      fireReaction vStar l 0 = 0 ∧
      fireReaction vStar l u₁ = 0 ∧
      fireReaction vStar l u₂ = 0 ∧
      fireReactionDeriv vStar l 0 < 0 ∧
      0 < fireReactionDeriv vStar l u₁ ∧
      fireReactionDeriv vStar l u₂ < 0 ∧
      (∀ u ∈ Ioo 0 u₁, fireReaction vStar l u < 0) ∧
      (∀ u ∈ Ioo u₁ u₂, 0 < fireReaction vStar l u) ∧
      (∀ u ∈ Ioi u₂, fireReaction vStar l u < 0) := by
  have hv_pos : 0 < vStar := lt_trans (mul_pos (Real.exp_pos 1) hl) hv
  have hf1_pos : 0 < fireReaction vStar l 1 := by
    rw [fireReaction_apply, arrheniusRate_of_pos zero_lt_one, neg_div, one_div, inv_one, mul_one,
      Real.exp_neg, sub_pos, lt_mul_inv_iff₀ (Real.exp_pos 1)]
    linarith [mul_comm (Real.exp 1) l]
  have hcont : Continuous (fireReaction vStar l) :=
    (contDiff_one_fireReaction vStar l).continuous
  let uL : ℝ := min (1 / 2) (l / (4 * vStar))
  have huL_pos : 0 < uL := lt_min (by norm_num) (by positivity)
  have huL_lt1 : uL < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hf_uL_neg : fireReaction vStar l uL < 0 := by
    rw [fireReaction_apply, arrheniusRate_of_pos huL_pos]
    have h2 : Real.exp (-1 / uL) ≤ 2 * uL ^ 2 := by
      have := arrheniusRateDeriv_le_two uL
      rw [arrheniusRateDeriv_of_pos huL_pos, div_le_iff₀ (pow_pos huL_pos 2)] at this
      exact this
    have huL_le : 4 * vStar * uL ≤ l := by
      have : uL ≤ l / (4 * vStar) := min_le_right _ _
      rw [le_div_iff₀ (by positivity)] at this
      linarith
    have hbd : vStar * Real.exp (-1 / uL) ≤ (l / 2) * uL := by
      calc vStar * Real.exp (-1 / uL)
          ≤ vStar * (2 * uL ^ 2) := mul_le_mul_of_nonneg_left h2 hv_pos.le
        _ = (4 * vStar * uL) * (uL / 2) := by ring
        _ ≤ l * (uL / 2) := mul_le_mul_of_nonneg_right huL_le (by positivity)
        _ = (l / 2) * uL := by ring
    have hlu : 0 < l * uL := mul_pos hl huL_pos
    linarith
  obtain ⟨u₁, hu₁_mem, hfu₁⟩ := intermediate_value_Icc huL_lt1.le hcont.continuousOn
    ⟨hf_uL_neg.le, hf1_pos.le⟩
  have hu₁_pos : 0 < u₁ := huL_pos.trans_le hu₁_mem.1
  have hu₁_lt1 : u₁ < 1 := lt_of_le_of_ne hu₁_mem.2 fun h ↦ by rw [h] at hfu₁; linarith
  let uR : ℝ := vStar / l + 1
  have huR_gt1 : 1 < uR := by dsimp [uR]; linarith [div_pos hv_pos hl]
  have hf_uR_neg : fireReaction vStar l uR < 0 := by
    rw [fireReaction_apply, arrheniusRate_of_pos (zero_lt_one.trans huR_gt1)]
    have hlt1 := arrheniusRate_lt_one uR
    rw [arrheniusRate_of_pos (zero_lt_one.trans huR_gt1)] at hlt1
    have : l * uR = vStar + l := by dsimp [uR]; field_simp [hl.ne']
    nlinarith
  obtain ⟨u₂, hu₂_mem, hfu₂⟩ := intermediate_value_Icc' huR_gt1.le hcont.continuousOn
    ⟨hf_uR_neg.le, hf1_pos.le⟩
  have hu₂_gt1 : 1 < u₂ := lt_of_le_of_ne hu₂_mem.1 fun h ↦ by rw [← h] at hfu₂; linarith
  have hsc₁ : scaledArrhenius u₁ = l / vStar := by
    rw [fireReaction_apply, arrheniusRate_of_pos hu₁_pos] at hfu₁
    dsimp [scaledArrhenius]
    rw [div_eq_div_iff hu₁_pos.ne' hv_pos.ne']
    linarith [show vStar * Real.exp (-1 / u₁) = Real.exp (-1 / u₁) * vStar by ring]
  have hsc₂ : scaledArrhenius u₂ = l / vStar := by
    rw [fireReaction_apply, arrheniusRate_of_pos (zero_lt_one.trans hu₂_gt1)] at hfu₂
    dsimp [scaledArrhenius]
    rw [div_eq_div_iff (zero_lt_one.trans hu₂_gt1).ne' hv_pos.ne']
    linarith [show vStar * Real.exp (-1 / u₂) = Real.exp (-1 / u₂) * vStar by ring]
  have hd₁ : 0 < fireReactionDeriv vStar l u₁ := by
    rw [fireReactionDeriv_apply, arrheniusRateDeriv_of_pos hu₁_pos]
    have heq : vStar * (Real.exp (-1 / u₁) / u₁ ^ 2) = vStar * scaledArrhenius u₁ / u₁ := by
      dsimp [scaledArrhenius]; field_simp [hu₁_pos.ne']
    rw [heq, hsc₁, mul_div_cancel₀ _ hv_pos.ne', lt_sub_iff_add_lt, zero_add, lt_div_iff₀ hu₁_pos]
    nlinarith
  have hd₂ : fireReactionDeriv vStar l u₂ < 0 := by
    rw [fireReactionDeriv_apply, arrheniusRateDeriv_of_pos (zero_lt_one.trans hu₂_gt1)]
    have hu₂_pos := zero_lt_one.trans hu₂_gt1
    have heq : vStar * (Real.exp (-1 / u₂) / u₂ ^ 2) = vStar * scaledArrhenius u₂ / u₂ := by
      dsimp [scaledArrhenius]; field_simp [hu₂_pos.ne']
    rw [heq, hsc₂, mul_div_cancel₀ _ hv_pos.ne', sub_neg, div_lt_iff₀ hu₂_pos]
    nlinarith
  have hsign : ∀ {u : ℝ} (hu : 0 < u),
      (fireReaction vStar l u < 0 ↔ scaledArrhenius u < l / vStar) ∧
      (0 < fireReaction vStar l u ↔ l / vStar < scaledArrhenius u) := fun {u} hu ↦ by
    rw [fireReaction_apply, arrheniusRate_of_pos hu]
    dsimp [scaledArrhenius]
    constructor
    · rw [sub_neg, div_lt_div_iff₀ hu hv_pos, mul_comm]
    · rw [sub_pos, div_lt_div_iff₀ hv_pos hu]; constructor <;> intro h <;> nlinarith
  refine ⟨u₁, u₂, hu₁_pos, hu₁_lt1, hu₂_gt1, fireReaction_zero vStar l, hfu₁, hfu₂,
    by simp [hl], hd₁, hd₂, ?_, ?_, ?_⟩
  · intro u hu
    rw [(hsign hu.1).1, ← hsc₁]
    exact strictMonoOn_scaledArrhenius ⟨hu.1, hu.2.le.trans hu₁_lt1.le⟩
      ⟨hu₁_pos, hu₁_lt1.le⟩ hu.2
  · intro u hu
    rw [(hsign (hu₁_pos.trans hu.1)).2]
    rcases le_or_gt u 1 with hle | hgt
    · rw [← hsc₁]
      exact strictMonoOn_scaledArrhenius ⟨hu₁_pos, hu₁_lt1.le⟩
        ⟨hu₁_pos.trans hu.1, hle⟩ hu.1
    · rw [← hsc₂]
      exact strictAntiOn_scaledArrhenius hgt.le hu₂_gt1.le hu.2
  · intro u hu
    rw [(hsign ((zero_lt_one.trans hu₂_gt1).trans hu)).1, ← hsc₂]
    exact strictAntiOn_scaledArrhenius hu₂_gt1.le (hu₂_gt1.le.trans hu.le) hu

end BistabilityRoots

/-! ### 4. Affine Rescaling Bridge and Constant-Wind Traveling Fronts -/

section ConstantWindBridge

/-- A combustion nonlinearity `f : ℝ → ℝ` is bistable with ignition threshold `u₁ ∈ (0, u₂)` and
upper equilibrium `u₂ > 0` if `f ∈ C¹(ℝ)` is globally Lipschitz, vanishes at `{0, u₁, u₂}` with
`f'(0) < 0`, `f'(u₁) > 0`, `f'(u₂) < 0`, and satisfies `f < 0` on `(0, u₁)`, `f > 0` on `(u₁, u₂)`,
and `f < 0` on `(u₂, ∞)`. -/
def IsFireBistableNonlinearity (f : ℝ → ℝ) (u₁ u₂ : ℝ) : Prop :=
  0 < u₁ ∧ u₁ < u₂ ∧ ContDiff ℝ 1 f ∧ (∃ K : ℝ≥0, LipschitzWith K f) ∧
    f 0 = 0 ∧ f u₁ = 0 ∧ f u₂ = 0 ∧
    deriv f 0 < 0 ∧ 0 < deriv f u₁ ∧ deriv f u₂ < 0 ∧
    (∀ u ∈ Ioo 0 u₁, f u < 0) ∧
    (∀ u ∈ Ioo u₁ u₂, 0 < f u) ∧
    (∀ u ∈ Ioi u₂, f u < 0)

theorem isFireBistableNonlinearity_def (f : ℝ → ℝ) (u₁ u₂ : ℝ) :
    IsFireBistableNonlinearity f u₁ u₂ =
      (0 < u₁ ∧ u₁ < u₂ ∧ ContDiff ℝ 1 f ∧ (∃ K : ℝ≥0, LipschitzWith K f) ∧
        f 0 = 0 ∧ f u₁ = 0 ∧ f u₂ = 0 ∧
        deriv f 0 < 0 ∧ 0 < deriv f u₁ ∧ deriv f u₂ < 0 ∧
        (∀ u ∈ Ioo 0 u₁, f u < 0) ∧
        (∀ u ∈ Ioo u₁ u₂, 0 < f u) ∧
        (∀ u ∈ Ioi u₂, f u < 0)) := rfl

@[simp, grind =]
theorem isFireBistableNonlinearity_iff {f : ℝ → ℝ} {u₁ u₂ : ℝ} :
    IsFireBistableNonlinearity f u₁ u₂ ↔
      0 < u₁ ∧ u₁ < u₂ ∧ ContDiff ℝ 1 f ∧ (∃ K : ℝ≥0, LipschitzWith K f) ∧
        f 0 = 0 ∧ f u₁ = 0 ∧ f u₂ = 0 ∧
        deriv f 0 < 0 ∧ 0 < deriv f u₁ ∧ deriv f u₂ < 0 ∧
        (∀ u ∈ Ioo 0 u₁, f u < 0) ∧
        (∀ u ∈ Ioo u₁ u₂, 0 < f u) ∧
        (∀ u ∈ Ioi u₂, f u < 0) := Iff.rfl

/-- For `l > 0` and `v* > exp 1 * l`, `fireReaction vStar l` satisfies
`IsFireBistableNonlinearity` at its auto-ignition and maximum-temperature equilibria `u₁, u₂`. -/
theorem isFireBistableNonlinearity_fireReaction {vStar l : ℝ} (hl : 0 < l)
    (hv : Real.exp 1 * l < vStar) :
    ∃ u₁ u₂ : ℝ, 0 < u₁ ∧ u₁ < 1 ∧ 1 < u₂ ∧
      IsFireBistableNonlinearity (fireReaction vStar l) u₁ u₂ := by
  obtain ⟨u₁, u₂, hu₁0, hu₁1, hu₂1, hf0, hfu₁, hfu₂, hd0, hdu₁, hdu₂, hneg1, hpos, hneg2⟩ :=
    exists_unique_bistable_roots_fireReaction hl hv
  refine ⟨u₁, u₂, hu₁0, hu₁1, hu₂1, hu₁0, hu₁1.trans hu₂1,
    contDiff_one_fireReaction vStar l, ⟨_, lipschitzWith_fireReaction vStar l⟩,
    hf0, hfu₁, hfu₂, ?_, ?_, ?_, hneg1, hpos, hneg2⟩
  · rwa [deriv_fireReaction]
  · rwa [deriv_fireReaction]
  · rwa [deriv_fireReaction]

/-- Rescaled reaction function `x ↦ f(u₂ * x) / u₂` mapping `[0, u₂]` onto `[0, 1]`. -/
def rescaledReaction (f : ℝ → ℝ) (u₂ x : ℝ) : ℝ :=
  f (u₂ * x) / u₂

theorem rescaledReaction_def (f : ℝ → ℝ) (u₂ : ℝ) :
    rescaledReaction f u₂ = fun x ↦ f (u₂ * x) / u₂ := rfl

@[simp, grind =]
theorem rescaledReaction_apply (f : ℝ → ℝ) (u₂ x : ℝ) :
    rescaledReaction f u₂ x = f (u₂ * x) / u₂ := rfl

theorem deriv_rescaledReaction {f : ℝ → ℝ} (hf : Differentiable ℝ f) {u₂ : ℝ} (hu₂ : u₂ ≠ 0)
    (x : ℝ) : deriv (rescaledReaction f u₂) x = deriv f (u₂ * x) := by
  have h1 : HasDerivAt (fun t : ℝ ↦ f (u₂ * t) / u₂) (deriv f (u₂ * x) * u₂ / u₂) x := by
    have hmul : HasDerivAt (fun t : ℝ ↦ u₂ * t) u₂ x := by
      simpa using (hasDerivAt_id x).const_mul u₂
    exact ((hf (u₂ * x)).hasDerivAt.comp x hmul).div_const u₂
  rw [rescaledReaction_def, h1.deriv, mul_div_cancel_right₀ _ hu₂]

/-- Rescaling `f` by `u₂` produces a `ODE.IsCompactIntervalBistable` nonlinearity on `[0, 1]`
with threshold `η = u₁ / u₂`. -/
theorem isCompactIntervalBistable_rescaledReaction {f : ℝ → ℝ} {u₁ u₂ : ℝ}
    (hf : IsFireBistableNonlinearity f u₁ u₂) :
    ODE.IsCompactIntervalBistable (rescaledReaction f u₂) (u₁ / u₂) := by
  obtain ⟨hu₁0, hu₁u₂, hcd, _, hf0, hfu₁, hfu₂, hd0, hdu₁, hdu₂, _, _, _⟩ :=
    isFireBistableNonlinearity_iff.mp hf
  have hu₂0 : 0 < u₂ := hu₁0.trans hu₁u₂
  have hdiff := hcd.differentiable one_ne_zero
  have hcd_rsc : ContDiff ℝ 1 (rescaledReaction f u₂) := by
    rw [rescaledReaction_def]
    exact (hcd.comp (contDiff_const.mul contDiff_id)).div_const u₂
  have hdw : ∀ x ∈ Icc (0 : ℝ) 1,
      derivWithin (rescaledReaction f u₂) (Icc 0 1) x = deriv f (u₂ * x) := fun x hx ↦ by
    rw [((hcd_rsc.differentiable one_ne_zero x).hasDerivAt.hasDerivWithinAt).derivWithin
      (uniqueDiffOn_Icc zero_lt_one x hx), deriv_rescaledReaction hdiff hu₂0.ne' x]
  refine ⟨div_pos hu₁0 hu₂0, (div_lt_one hu₂0).mpr hu₁u₂, hcd_rsc.contDiffOn, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [rescaledReaction_apply, div_eq_zero_iff, or_iff_left hu₂0.ne']
    constructor
    · intro hfx
      by_cases hx0 : x = 0; · exact Or.inl hx0
      by_cases hxη : x = u₁ / u₂; · exact Or.inr (Or.inl hxη)
      by_cases hx1 : x = 1; · exact Or.inr (Or.inr hx1)
      have hx_pos : 0 < u₂ * x := mul_pos hu₂0 (lt_of_le_of_ne hx.1 (Ne.symm hx0))
      have hx_lt_u₂ : u₂ * x < u₂ := by nlinarith [lt_of_le_of_ne hx.2 hx1]
      have hx_ne_u₁ : u₂ * x ≠ u₁ := fun heq ↦
        hxη ((eq_div_iff hu₂0.ne').mpr (by linarith))
      rcases lt_or_gt_of_ne hx_ne_u₁ with hlt | hgt
      · linarith [hf.2.2.2.2.2.2.2.2.2.2.1 (u₂ * x) ⟨hx_pos, hlt⟩]
      · linarith [hf.2.2.2.2.2.2.2.2.2.2.2.1 (u₂ * x) ⟨hgt, hx_lt_u₂⟩]
    · rintro (rfl | rfl | rfl)
      · simp [hf0]
      · simp [mul_div_cancel₀ _ hu₂0.ne', hfu₁]
      · simp [hfu₂]
  · rw [hdw 0 (left_mem_Icc.mpr zero_le_one), mul_zero]; exact hd0
  · rw [hdw (u₁ / u₂) ⟨(div_pos hu₁0 hu₂0).le, ((div_lt_one hu₂0).mpr hu₁u₂).le⟩,
      mul_div_cancel₀ _ hu₂0.ne']; exact hdu₁
  · rw [hdw 1 (right_mem_Icc.mpr zero_le_one), mul_one]; exact hdu₂

/-- A constant-wind traveling front `(c, u)` connecting `(0, 0)` at `-∞` to `(u₂, 0)` at `+∞`
for `-u'' - c u' = f(u)`. -/
def IsConstantWindFront (f : ℝ → ℝ) (u₂ c : ℝ) (u : ℝ → ℝ) : Prop :=
  ODE.IsDampedSecondOrderSolution f c u ∧
    (∀ z : ℝ, u z ∈ Ioo 0 u₂) ∧
    (∀ z : ℝ, 0 < deriv u z) ∧
    Tendsto u atBot (𝓝 0) ∧
    Tendsto u atTop (𝓝 u₂) ∧
    Tendsto (deriv u) atBot (𝓝 0) ∧
    Tendsto (deriv u) atTop (𝓝 0)

theorem isConstantWindFront_def (f : ℝ → ℝ) (u₂ c : ℝ) (u : ℝ → ℝ) :
    IsConstantWindFront f u₂ c u =
      (ODE.IsDampedSecondOrderSolution f c u ∧
        (∀ z : ℝ, u z ∈ Ioo 0 u₂) ∧
        (∀ z : ℝ, 0 < deriv u z) ∧
        Tendsto u atBot (𝓝 0) ∧
        Tendsto u atTop (𝓝 u₂) ∧
        Tendsto (deriv u) atBot (𝓝 0) ∧
        Tendsto (deriv u) atTop (𝓝 0)) := rfl

/-- Exact scaling equivalence between `IsConstantWindFront f u₂ c u` and
`ODE.IsBistableTravelingWave (rescaledReaction f u₂) c (fun z ↦ u z / u₂)`. -/
theorem isConstantWindFront_iff_isBistableTravelingWave {f : ℝ → ℝ} {u₂ c : ℝ} {u : ℝ → ℝ}
    (hu₂ : 0 < u₂) :
    IsConstantWindFront f u₂ c u ↔
      ODE.IsBistableTravelingWave (rescaledReaction f u₂) c (fun z ↦ u z / u₂) := by
  let v : ℝ → ℝ := fun z ↦ u z / u₂
  have hdv : deriv v = fun z ↦ deriv u z / u₂ := funext fun z ↦ by
    dsimp [v]; rw [deriv_div_const]
  have hsol_iff : ODE.IsDampedSecondOrderSolution f c u ↔
      ODE.IsDampedSecondOrderSolution (rescaledReaction f u₂) c v := by
    constructor
    · intro hsol z
      have h1 : HasDerivAt v (deriv u z / u₂) z := (hsol.hasDerivAt z).div_const u₂
      rw [hdv]
      refine ⟨h1, ((hsol.hasDerivAt_deriv z).div_const u₂).congr_deriv ?_⟩
      rw [rescaledReaction_apply, mul_div_cancel₀ _ hu₂.ne']
      ring
    · intro hsol z
      have h1 : HasDerivAt (fun t ↦ v t * u₂) (deriv v z * u₂) z :=
        (hsol.hasDerivAt z).mul_const u₂
      have hu_eq : (fun t ↦ v t * u₂) = u := funext fun t ↦ div_mul_cancel₀ _ hu₂.ne'
      rw [hu_eq, hdv, div_mul_cancel₀ _ hu₂.ne'] at h1
      refine ⟨h1, ?_⟩
      have h2 : HasDerivAt (fun t ↦ deriv v t * u₂)
          ((-c * deriv v z - rescaledReaction f u₂ (v z)) * u₂) z :=
        (hsol.hasDerivAt_deriv z).mul_const u₂
      have hdu_eq : (fun t ↦ deriv v t * u₂) = deriv u :=
        funext fun t ↦ by rw [hdv, div_mul_cancel₀ _ hu₂.ne']
      rw [hdu_eq, hdv, rescaledReaction_apply, mul_div_cancel₀ _ hu₂.ne'] at h2
      refine h2.congr_deriv ?_
      field_simp [hu₂.ne']
  constructor
  · rintro ⟨hsol, hmem, hdpos, hbot, htop, hdbot, hdtop⟩
    rw [ODE.isBistableTravelingWave_iff, ODE.isUnitIntervalTravelingWave_iff]
    refine ⟨⟨hsol_iff.mp hsol, fun z ↦ ⟨div_pos (hmem z).1 hu₂, (div_lt_one hu₂).mpr (hmem z).2⟩,
      by simpa [v] using hbot.div_const u₂,
      by simpa [v, div_self hu₂.ne'] using htop.div_const u₂⟩,
      fun z ↦ by rw [hdv]; exact div_pos (hdpos z) hu₂,
      by rw [hdv]; simpa using hdbot.div_const u₂,
      by rw [hdv]; simpa using hdtop.div_const u₂⟩
  · intro hv
    rw [ODE.isBistableTravelingWave_iff, ODE.isUnitIntervalTravelingWave_iff] at hv
    obtain ⟨⟨hsol, hmem, hbot, htop⟩, hdpos, hdbot, hdtop⟩ := hv
    refine ⟨hsol_iff.mpr hsol,
      fun z ↦ ⟨(div_pos_iff_of_pos_right hu₂).mp (hmem z).1, (div_lt_one hu₂).mp (hmem z).2⟩,
      fun z ↦ by have := hdpos z; rw [hdv] at this; exact (div_pos_iff_of_pos_right hu₂).mp this,
      by simpa [v, div_mul_cancel₀ _ hu₂.ne'] using hbot.mul_const u₂,
      by simpa [v, div_mul_cancel₀ _ hu₂.ne'] using htop.mul_const u₂,
      ?_, ?_⟩
    · rw [hdv] at hdbot
      simpa [div_mul_cancel₀ _ hu₂.ne'] using hdbot.mul_const u₂
    · rw [hdv] at hdtop
      simpa [div_mul_cancel₀ _ hu₂.ne'] using hdtop.mul_const u₂

/-- Unique constant-wind traveling wave speed `ĉ` for a bistable combustion nonlinearity `f`. -/
def constWindSpeed (f : ℝ → ℝ) (u₁ u₂ : ℝ) : ℝ :=
  ODE.bistableWaveSpeed (rescaledReaction f u₂) (u₁ / u₂)

theorem constWindSpeed_def (f : ℝ → ℝ) (u₁ u₂ : ℝ) :
    constWindSpeed f u₁ u₂ = ODE.bistableWaveSpeed (rescaledReaction f u₂) (u₁ / u₂) := rfl

/-- Unique constant-wind traveling front profile `û` normalized at `û(0) = u₁`. -/
def constWindProfile (f : ℝ → ℝ) (u₁ u₂ z : ℝ) : ℝ :=
  u₂ * ODE.bistableWaveProfile (rescaledReaction f u₂) (u₁ / u₂) z

theorem constWindProfile_def (f : ℝ → ℝ) (u₁ u₂ : ℝ) :
    constWindProfile f u₁ u₂ =
      fun z ↦ u₂ * ODE.bistableWaveProfile (rescaledReaction f u₂) (u₁ / u₂) z := rfl

theorem isConstantWindFront_constWindProfile {f : ℝ → ℝ} {u₁ u₂ : ℝ}
    (hf : IsFireBistableNonlinearity f u₁ u₂) :
    IsConstantWindFront f u₂ (constWindSpeed f u₁ u₂) (constWindProfile f u₁ u₂) := by
  have hu₂ : 0 < u₂ := hf.1.trans hf.2.1
  rw [isConstantWindFront_iff_isBistableTravelingWave hu₂]
  have heq : (fun z ↦ constWindProfile f u₁ u₂ z / u₂) =
      ODE.bistableWaveProfile (rescaledReaction f u₂) (u₁ / u₂) := funext fun z ↦ by
    dsimp [constWindProfile]; exact mul_div_cancel_left₀ _ hu₂.ne'
  rw [heq]
  exact ODE.isBistableTravelingWave_bistableWaveProfile
    (isCompactIntervalBistable_rescaledReaction hf)

theorem constWindProfile_zero {f : ℝ → ℝ} {u₁ u₂ : ℝ}
    (hf : IsFireBistableNonlinearity f u₁ u₂) :
    constWindProfile f u₁ u₂ 0 = u₁ := by
  have hu₂ : 0 < u₂ := hf.1.trans hf.2.1
  dsimp [constWindProfile]
  rw [ODE.bistableWaveProfile_zero (isCompactIntervalBistable_rescaledReaction hf),
    mul_div_cancel₀ _ hu₂.ne']

/-- Existence and uniqueness of the constant-wind traveling front normalized at `u(0) = u₁`. -/
theorem exists_unique_isConstantWindFront {f : ℝ → ℝ} {u₁ u₂ : ℝ}
    (hf : IsFireBistableNonlinearity f u₁ u₂) :
    ∃! p : ℝ × (ℝ → ℝ), IsConstantWindFront f u₂ p.1 p.2 ∧ p.2 0 = u₁ := by
  have hu₂ : 0 < u₂ := hf.1.trans hf.2.1
  refine ⟨(constWindSpeed f u₁ u₂, constWindProfile f u₁ u₂),
    ⟨isConstantWindFront_constWindProfile hf, constWindProfile_zero hf⟩, ?_⟩
  rintro ⟨c', u'⟩ ⟨hu', hu'0⟩
  dsimp only at hu' hu'0
  have hrsc := isCompactIntervalBistable_rescaledReaction hf
  have hbw' := (isConstantWindFront_iff_isBistableTravelingWave hu₂).mp hu'
  have hbw0 := (isConstantWindFront_iff_isBistableTravelingWave hu₂).mp
    (isConstantWindFront_constWindProfile hf)
  have hv0 : (fun z ↦ u' z / u₂) 0 = u₁ / u₂ := by simp [hu'0]
  have hv1 : (fun z ↦ constWindProfile f u₁ u₂ z / u₂) 0 = u₁ / u₂ := by
    simp [constWindProfile_zero hf]
  obtain ⟨_, _, hunique⟩ := ODE.exists_unique_bistableTravelingWave hrsc
  have hpair := (hunique (c', fun z ↦ u' z / u₂) ⟨hbw', hv0⟩).trans
    (hunique (constWindSpeed f u₁ u₂, fun z ↦ constWindProfile f u₁ u₂ z / u₂)
      ⟨hbw0, hv1⟩).symm
  rw [Prod.mk.injEq] at hpair ⊢
  refine ⟨hpair.1, funext fun z ↦ ?_⟩
  have hz := congrFun hpair.2 z
  exact (div_left_inj₀ hu₂.ne').mp hz

/-- Negative constant-wind wave speed criterion (`ĉ < 0 ↔ ∫₀^{u₂} f(u) du > 0`):
when combustion energy dominates heat loss, the fire front propagates into unburned fuel
(`ĉ < 0`). -/
theorem constWindSpeed_neg_iff {f : ℝ → ℝ} {u₁ u₂ : ℝ}
    (hf : IsFireBistableNonlinearity f u₁ u₂) :
    constWindSpeed f u₁ u₂ < 0 ↔ 0 < ∫ u in (0 : ℝ)..u₂, f u := by
  have hu₂ : 0 < u₂ := hf.1.trans hf.2.1
  dsimp [constWindSpeed]
  rw [ODE.bistableWaveSpeed_neg_iff (isCompactIntervalBistable_rescaledReaction hf)]
  have hint : ∫ x in (0 : ℝ)..1, rescaledReaction f u₂ x =
      (∫ u in (0 : ℝ)..u₂, f u) / u₂ ^ 2 := by
    have hcomp := intervalIntegral.integral_comp_mul_left
      (fun u ↦ f u / u₂) hu₂.ne' (a := (0 : ℝ)) (b := 1)
    simp only [mul_zero, mul_one, smul_eq_mul] at hcomp
    calc ∫ x in (0 : ℝ)..1, rescaledReaction f u₂ x
        = ∫ x in (0 : ℝ)..1, f (u₂ * x) / u₂ := rfl
      _ = u₂⁻¹ * (∫ x in (0 : ℝ)..u₂, f x / u₂) := hcomp
      _ = (∫ u in (0 : ℝ)..u₂, f u) / u₂ ^ 2 := by
        rw [intervalIntegral.integral_div]; ring
  rw [hint, div_pos_iff_of_pos_right (pow_pos hu₂ 2)]

/-- Benchmark parameter verification (`v* = 0.1`, `l = 0.02688` from Fig. 4):
`v* > exp 1 * l`, so `fireReaction 0.1 0.02688` admits three equilibria `0 < u₁ < 1 < u₂` and a
unique constant-wind traveling front. -/
theorem benchmark_fireReaction_bistable :
    ∃ u₁ u₂ : ℝ, 0 < u₁ ∧ u₁ < 1 ∧ 1 < u₂ ∧
      IsFireBistableNonlinearity (fireReaction (1 / 10) (2688 / 100000)) u₁ u₂ ∧
      ∃! p : ℝ × (ℝ → ℝ),
        IsConstantWindFront (fireReaction (1 / 10) (2688 / 100000)) u₂ p.1 p.2 ∧ p.2 0 = u₁ := by
  have hl : (0 : ℝ) < 2688 / 100000 := by norm_num
  have hthird : (2 / 3 : ℝ) ≤ Real.exp (-1 / 3) := by
    linarith [Real.add_one_le_exp (-1 / 3 : ℝ)]
  have hcube : (8 / 27 : ℝ) ≤ Real.exp (-1) := by
    calc (8 / 27 : ℝ) = (2 / 3 : ℝ) ^ 3 := by norm_num
      _ ≤ Real.exp (-1 / 3) ^ 3 := pow_le_pow_left₀ (by norm_num) hthird 3
      _ = Real.exp (3 * (-1 / 3)) := (Real.exp_nat_mul (-1 / 3) 3).symm
      _ = Real.exp (-1) := by norm_num
  have hexp : Real.exp 1 ≤ 27 / 8 := by
    rw [Real.exp_neg, inv_eq_one_div, le_div_iff₀ (Real.exp_pos 1)] at hcube
    linarith
  have hv : Real.exp 1 * (2688 / 100000) < 1 / 10 := by nlinarith
  obtain ⟨u₁, u₂, hu₁0, hu₁1, hu₂1, hfb⟩ := isFireBistableNonlinearity_fireReaction hl hv
  exact ⟨u₁, u₂, hu₁0, hu₁1, hu₂1, hfb, exists_unique_isConstantWindFront hfb⟩

end ConstantWindBridge

end Papers.arxiv_2410_19824
