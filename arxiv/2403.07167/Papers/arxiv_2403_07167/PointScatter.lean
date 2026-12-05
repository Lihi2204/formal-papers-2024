module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunyue Elita Li, Feng Zhu, Jizhong Yang,
   "Stationary phase analysis of ambient noise cross-correlations: Focusing on non-ballistic
   arrivals", arXiv:2403.07167 (v1), https://arxiv.org/abs/2403.07167v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.StrictConvexSpace
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.Normed.Module.Ray
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Point Scatterer Stationary Phase Analysis (Section 2.3.1)

Formalization of Section 2.3.1 ("Single point scatter in a homogeneous medium") and Figures
`fig:Point` and `fig:Pt_SPZ` of Li, Zhu, and Yang, *Stationary phase analysis of ambient noise
cross-correlations: Focusing on non-ballistic arrivals*, `arXiv:2403.07167v1`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions and results

- `Papers.arxiv_2403_07167.planarPoint`, `Papers.arxiv_2403_07167.planarDist`: 2D receiver
  and scatterer geometry in `EuclideanSpace ℝ (Fin 2)` and Euclidean distance, with
  `planarDist_eq_dist` identifying `planarDist` with `dist` in `EuclideanSpace ℝ (Fin 2)`.
- `Papers.arxiv_2403_07167.primReceiver1Time`, `Papers.arxiv_2403_07167.primScatterTime`,
  `Papers.arxiv_2403_07167.sctReceiver2Time`, `Papers.arxiv_2403_07167.sctReceiver1Time`:
  primary and single-scattered arrival times at receivers `R₁ = (x₁, 0)` and `R₂ = (x₂, 0)`.
- `Papers.arxiv_2403_07167.primPlaneWave`, `Papers.arxiv_2403_07167.sctCircularWave`:
  monochromatic primary plane wave and scattered circular wave, with cross-correlation relations
  (`primSctCorr_eq`,
  `sctCrossTalkCorr_eq`).
- `Papers.arxiv_2403_07167.pointScatterPhase`: cross-correlation phase
  `t_{R₂}^{u₂} - t_{R₁}^{u₁}`, exact derivative
  (`hasDerivAt_pointScatterPhase`), true stationary phase characterization
  (`pointScatterPhase_deriv_eq_zero_iff`, `pointScatterPhase_deriv_eq_zero_iff_tan`,
  `pointScatterPhase_stationary_cot_eq`), polar angle parameterization `θ = ψ + π / 2`
  (`pointScatterPhase_stationary_at_angle`), and
  reverse-direction arrival lag (`pointScatterPhase_reverse_eq`).
- `Papers.arxiv_2403_07167.scatterCrossTalkPhase`: scattered-wave self-interference phase
  `t_{R₂}^{u₂} - t_{R₁}^{u₂}`, proved angle-independent
  (`scatterCrossTalkPhase_eq`), stationary for all angles (`hasDerivAt_scatterCrossTalkPhase`),
  and strictly precursory for distinct receivers and off-axis scatterers
  (`abs_scatterCrossTalkPhase_lt_ballistic`).

## Formalization Notes

In `agujournaltemplate.tex`, line 270
prints `(x_s - x_1)\sin\theta + y_s\sin\theta = 0` before concluding
`\tan\theta = -(x_s - x_1)/y_s` on line 271. The first term is a typographical error for
`(x_s - x_1)\cos\theta`, since `\partial_{\theta} \sin\theta = \cos\theta`. Theorem
`pointScatterPhase_deriv_eq_zero_iff` proves the corrected stationary phase condition, and
`pointScatterPhase_lit_typo_counterexample` constructs an explicit counterexample at
`x₁ = 0`, `xₛ = 1`, `yₛ = 1`, `v = 1`, `θ = -(π / 4)` where the true derivative vanishes while
`(xₛ - x₁) * sin θ + yₛ * sin θ ≠ 0`.
-/

public section

noncomputable section

namespace Papers.arxiv_2403_07167

section Geometry

/-- A point `(x, y)` in the 2D Euclidean plane `EuclideanSpace ℝ (Fin 2)`. -/
def planarPoint (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

/-- Definitional equation for `planarPoint`. -/
theorem planarPoint_def :
    planarPoint = fun x y : ℝ => WithLp.toLp 2 ![x, y] := by
  rfl

/-- First coordinate of `planarPoint x y`. -/
@[simp]
theorem planarPoint_apply_zero (x y : ℝ) :
    planarPoint x y 0 = x := by
  rw [planarPoint_def]
  rfl

/-- Second coordinate of `planarPoint x y`. -/
@[simp]
theorem planarPoint_apply_one (x y : ℝ) :
    planarPoint x y 1 = y := by
  rw [planarPoint_def]
  rfl

/-- Receiver `R₁` located at `(x₁, 0)` on the `x`-axis. -/
def receiver1Point (x₁ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  planarPoint x₁ 0

/-- Definitional equation for `receiver1Point`. -/
theorem receiver1Point_def :
    receiver1Point = fun x₁ : ℝ => planarPoint x₁ 0 := by
  rfl

/-- Application lemma for `receiver1Point`. -/
@[simp]
theorem receiver1Point_apply (x₁ : ℝ) :
    receiver1Point x₁ = planarPoint x₁ 0 := by
  rfl

/-- Receiver `R₂` located at `(x₂, 0)` on the `x`-axis. -/
def receiver2Point (x₂ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  planarPoint x₂ 0

/-- Definitional equation for `receiver2Point`. -/
theorem receiver2Point_def :
    receiver2Point = fun x₂ : ℝ => planarPoint x₂ 0 := by
  rfl

/-- Application lemma for `receiver2Point`. -/
@[simp]
theorem receiver2Point_apply (x₂ : ℝ) :
    receiver2Point x₂ = planarPoint x₂ 0 := by
  rfl

/-- Euclidean distance in the 2D plane between `(xₐ, yₐ)` and `(xᵦ, yᵦ)`. -/
def planarDist (xₐ yₐ xᵦ yᵦ : ℝ) : ℝ :=
  Real.sqrt ((xᵦ - xₐ) ^ 2 + (yᵦ - yₐ) ^ 2)

/-- Definitional equation for `planarDist`. -/
theorem planarDist_def :
    planarDist = fun xₐ yₐ xᵦ yᵦ : ℝ => Real.sqrt ((xᵦ - xₐ) ^ 2 + (yᵦ - yₐ) ^ 2) := by
  rfl

/-- Application lemma for `planarDist`. -/
@[simp]
theorem planarDist_apply (xₐ yₐ xᵦ yᵦ : ℝ) :
    planarDist xₐ yₐ xᵦ yᵦ = Real.sqrt ((xᵦ - xₐ) ^ 2 + (yᵦ - yₐ) ^ 2) := by
  rfl

/-- `planarDist` coincides with `dist` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem planarDist_eq_dist (xₐ yₐ xᵦ yᵦ : ℝ) :
    planarDist xₐ yₐ xᵦ yᵦ = dist (planarPoint xₐ yₐ) (planarPoint xᵦ yᵦ) := by
  rw [planarDist_apply, EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]
  rw [show (planarPoint xₐ yₐ 0 - planarPoint xᵦ yᵦ 0) ^ 2 +
      (planarPoint xₐ yₐ 1 - planarPoint xᵦ yᵦ 1) ^ 2 =
      (xᵦ - xₐ) ^ 2 + (yᵦ - yₐ) ^ 2 by
    simp only [planarPoint_apply_zero, planarPoint_apply_one]
    ring]

/-- `planarDist` is symmetric in its two point arguments. -/
theorem planarDist_comm (xₐ yₐ xᵦ yᵦ : ℝ) :
    planarDist xₐ yₐ xᵦ yᵦ = planarDist xᵦ yᵦ xₐ yₐ := by
  rw [planarDist_eq_dist, planarDist_eq_dist, dist_comm]

/-- `planarDist` between `(x, 0)` and `(x', 0)` on the `x`-axis equals `|x' - x|`. -/
theorem planarDist_xAxis (x x' : ℝ) :
    planarDist x 0 x' 0 = |x' - x| := by
  rw [planarDist_apply]
  simp only [sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  exact Real.sqrt_sq_eq_abs (x' - x)

end Geometry

section ArrivalTimes

/-- Arrival time `t_{R₁}^{u₁}` of the primary plane wave at receiver `R₁ = (x₁, 0)`. -/
def primReceiver1Time (v x₁ θ : ℝ) : ℝ :=
  x₁ * Real.sin θ / v

/-- Definitional equation for `primReceiver1Time`. -/
theorem primReceiver1Time_def :
    primReceiver1Time = fun v x₁ θ : ℝ => x₁ * Real.sin θ / v := by
  rfl

/-- Application lemma for `primReceiver1Time`. -/
@[simp]
theorem primReceiver1Time_apply (v x₁ θ : ℝ) :
    primReceiver1Time v x₁ θ = x₁ * Real.sin θ / v := by
  rfl

/-- Arrival time `t_{s}^{u₁}` of the primary plane wave at the point scatterer `s = (xₛ, yₛ)`. -/
def primScatterTime (v xₛ yₛ θ : ℝ) : ℝ :=
  xₛ * Real.sin θ / v + yₛ * Real.sin (θ - Real.pi / 2) / v

/-- Definitional equation for `primScatterTime`. -/
theorem primScatterTime_def :
    primScatterTime = fun v xₛ yₛ θ : ℝ =>
      xₛ * Real.sin θ / v + yₛ * Real.sin (θ - Real.pi / 2) / v := by
  rfl

/-- Application lemma for `primScatterTime`. -/
@[simp]
theorem primScatterTime_apply (v xₛ yₛ θ : ℝ) :
    primScatterTime v xₛ yₛ θ = xₛ * Real.sin θ / v + yₛ * Real.sin (θ - Real.pi / 2) / v := by
  rfl

/-- Equivalent cosine form of `primScatterTime`:
`t_{s}^{u₁} = (xₛ sin θ - yₛ cos θ) / v`. -/
theorem primScatterTime_eq (v xₛ yₛ θ : ℝ) :
    primScatterTime v xₛ yₛ θ = (xₛ * Real.sin θ - yₛ * Real.cos θ) / v := by
  rw [primScatterTime_apply, Real.sin_sub_pi_div_two]
  ring

/-- Inner-product representation of `t_s^{u₁} - t_{R₁}^{u₁}` in `EuclideanSpace ℝ (Fin 2)` using
the propagation unit vector `(sin θ, -cos θ)`. -/
theorem primScatterTime_sub_primReceiver1Time_eq_inner (v x₁ xₛ yₛ θ : ℝ) :
    primScatterTime v xₛ yₛ θ - primReceiver1Time v x₁ θ =
      inner ℝ (planarPoint (Real.sin θ) (-Real.cos θ))
        (planarPoint xₛ yₛ - receiver1Point x₁) / v := by
  rw [primScatterTime_eq, primReceiver1Time_apply, receiver1Point_apply, planarPoint_def]
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
    PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    sub_zero]
  ring

/-- Arrival time `t_{R₂}^{u₂}` of the scattered circular wave at receiver `R₂ = (x₂, 0)`. -/
def sctReceiver2Time (v x₂ xₛ yₛ θ : ℝ) : ℝ :=
  primScatterTime v xₛ yₛ θ + planarDist xₛ yₛ x₂ 0 / v

/-- Definitional equation for `sctReceiver2Time`. -/
theorem sctReceiver2Time_def :
    sctReceiver2Time = fun v x₂ xₛ yₛ θ : ℝ =>
      primScatterTime v xₛ yₛ θ + planarDist xₛ yₛ x₂ 0 / v := by
  rfl

/-- Application lemma for `sctReceiver2Time`. -/
@[simp]
theorem sctReceiver2Time_apply (v x₂ xₛ yₛ θ : ℝ) :
    sctReceiver2Time v x₂ xₛ yₛ θ =
      primScatterTime v xₛ yₛ θ + planarDist xₛ yₛ x₂ 0 / v := by
  rfl

/-- Arrival time `t_{R₁}^{u₂}` of the scattered circular wave at receiver `R₁ = (x₁, 0)`. -/
def sctReceiver1Time (v x₁ xₛ yₛ θ : ℝ) : ℝ :=
  primScatterTime v xₛ yₛ θ + planarDist xₛ yₛ x₁ 0 / v

/-- Definitional equation for `sctReceiver1Time`. -/
theorem sctReceiver1Time_def :
    sctReceiver1Time = fun v x₁ xₛ yₛ θ : ℝ =>
      primScatterTime v xₛ yₛ θ + planarDist xₛ yₛ x₁ 0 / v := by
  rfl

/-- Application lemma for `sctReceiver1Time`. -/
@[simp]
theorem sctReceiver1Time_apply (v x₁ xₛ yₛ θ : ℝ) :
    sctReceiver1Time v x₁ xₛ yₛ θ =
      primScatterTime v xₛ yₛ θ + planarDist xₛ yₛ x₁ 0 / v := by
  rfl

end ArrivalTimes

section WaveFields

/-- Primary plane wavefield `u₁(x, y, t) = exp(-i ω (t - (x sin θ + y sin(θ - π/2))/v))`
(`\label{prim-src}` along the `x`-axis `y = 0`). -/
def primPlaneWave (ω v x y θ t : ℝ) : ℂ :=
  Complex.exp (-Complex.I * ω * ↑(t - primScatterTime v x y θ))

/-- Definitional equation for `primPlaneWave`. -/
theorem primPlaneWave_def :
    primPlaneWave = fun ω v x y θ t : ℝ =>
      Complex.exp (-Complex.I * ω * ↑(t - primScatterTime v x y θ)) := by
  rfl

/-- Application lemma for `primPlaneWave`. -/
@[simp]
theorem primPlaneWave_apply (ω v x y θ t : ℝ) :
    primPlaneWave ω v x y θ t =
      Complex.exp (-Complex.I * ω * ↑(t - primScatterTime v x y θ)) := by
  rfl

/-- Along the receiver line `y = 0`, `primPlaneWave` reduces to
`exp(-i ω (t - x sin θ / v))`. -/
theorem primPlaneWave_xAxis (ω v x θ t : ℝ) :
    primPlaneWave ω v x 0 θ t =
      Complex.exp (-Complex.I * ω * ↑(t - x * Real.sin θ / v)) := by
  rw [primPlaneWave_apply, primScatterTime_apply, zero_mul, zero_div, add_zero]

/-- Scattered circular wavefield `u₂(x, y, t) = α_{ps} exp(-i ω (t - t_s^{u₁} - d_s/v))`
emitted by the point scatterer at `(xₛ, yₛ)`. -/
def sctCircularWave (α : ℂ) (ω v xₛ yₛ x y θ t : ℝ) : ℂ :=
  α * Complex.exp
    (-Complex.I * ω * ↑(t - (primScatterTime v xₛ yₛ θ + planarDist xₛ yₛ x y / v)))

/-- Definitional equation for `sctCircularWave`. -/
theorem sctCircularWave_def :
    sctCircularWave = fun (α : ℂ) (ω v xₛ yₛ x y θ t : ℝ) =>
      α * Complex.exp
        (-Complex.I * ω * ↑(t - (primScatterTime v xₛ yₛ θ + planarDist xₛ yₛ x y / v))) := by
  rfl

/-- Application lemma for `sctCircularWave`. -/
@[simp]
theorem sctCircularWave_apply (α : ℂ) (ω v xₛ yₛ x y θ t : ℝ) :
    sctCircularWave α ω v xₛ yₛ x y θ t =
      α * Complex.exp
        (-Complex.I * ω * ↑(t - (primScatterTime v xₛ yₛ θ + planarDist xₛ yₛ x y / v))) := by
  rfl

/-- At receiver `R₂ = (x₂, 0)`, the scattered wave arrival phase matches `sctReceiver2Time`. -/
theorem sctCircularWave_at_receiver2 (α : ℂ) (ω v x₂ xₛ yₛ θ t : ℝ) :
    sctCircularWave α ω v xₛ yₛ x₂ 0 θ t =
      α * Complex.exp (-Complex.I * ω * ↑(t - sctReceiver2Time v x₂ xₛ yₛ θ)) := by
  rfl

/-- At receiver `R₁ = (x₁, 0)`, the scattered wave arrival phase matches `sctReceiver1Time`. -/
theorem sctCircularWave_at_receiver1 (α : ℂ) (ω v x₁ xₛ yₛ θ t : ℝ) :
    sctCircularWave α ω v xₛ yₛ x₁ 0 θ t =
      α * Complex.exp (-Complex.I * ω * ↑(t - sctReceiver1Time v x₁ xₛ yₛ θ)) := by
  rfl

end WaveFields

section PrimaryScatteredPhase

/-- Cross-correlation phase `φ_{cc}^{u₁,u₂} = t_{R₂}^{u₂} - t_{R₁}^{u₁}` between the primary
wave at `R₁` and the scattered wave at `R₂`. -/
def pointScatterPhase (v x₁ x₂ xₛ yₛ θ : ℝ) : ℝ :=
  sctReceiver2Time v x₂ xₛ yₛ θ - primReceiver1Time v x₁ θ

/-- Definitional equation for `pointScatterPhase`. -/
theorem pointScatterPhase_def :
    pointScatterPhase = fun v x₁ x₂ xₛ yₛ θ : ℝ =>
      sctReceiver2Time v x₂ xₛ yₛ θ - primReceiver1Time v x₁ θ := by
  rfl

/-- Application lemma for `pointScatterPhase`. -/
@[simp]
theorem pointScatterPhase_apply (v x₁ x₂ xₛ yₛ θ : ℝ) :
    pointScatterPhase v x₁ x₂ xₛ yₛ θ =
      sctReceiver2Time v x₂ xₛ yₛ θ - primReceiver1Time v x₁ θ := by
  rfl

/-- Algebraic form of `pointScatterPhase`:
`(xₛ - x₁) sin θ / v - yₛ cos θ / v + d_{s,R₂} / v`. -/
theorem pointScatterPhase_eq (v x₁ x₂ xₛ yₛ θ : ℝ) :
    pointScatterPhase v x₁ x₂ xₛ yₛ θ =
      (xₛ - x₁) * Real.sin θ / v - yₛ * Real.cos θ / v + planarDist xₛ yₛ x₂ 0 / v := by
  rw [pointScatterPhase_apply, sctReceiver2Time_apply, primScatterTime_eq,
    primReceiver1Time_apply]
  ring

/-- Time-lagged cross-correlation factor between `u₁(R₁, t)` and `u₂(R₂, t + τ)` equals
`α * exp(-i ω (τ - pointScatterPhase v x₁ x₂ xₛ yₛ θ))`. -/
theorem primSctCorr_eq (α : ℂ) (ω v x₁ x₂ xₛ yₛ θ t τ : ℝ) :
    starRingEnd ℂ (primPlaneWave ω v x₁ 0 θ t) * sctCircularWave α ω v xₛ yₛ x₂ 0 θ (t + τ) =
      α * Complex.exp (-Complex.I * ω * ↑(τ - pointScatterPhase v x₁ x₂ xₛ yₛ θ)) := by
  rw [primPlaneWave_xAxis, sctCircularWave_at_receiver2, pointScatterPhase_apply,
    ← primReceiver1Time_apply, ← Complex.exp_conj]
  simp only [map_mul, map_neg, Complex.conj_I, neg_neg, Complex.conj_ofReal]
  rw [mul_left_comm, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- Exact derivative of `pointScatterPhase` with respect to wavefront angle `θ`:
`∂(φ_{cc}^{u₁,u₂})/∂θ = ((xₛ - x₁) cos θ + yₛ sin θ) / v`. -/
theorem hasDerivAt_pointScatterPhase (v x₁ x₂ xₛ yₛ θ : ℝ) :
    HasDerivAt (pointScatterPhase v x₁ x₂ xₛ yₛ)
      (((xₛ - x₁) * Real.cos θ + yₛ * Real.sin θ) / v) θ := by
  have h_eq : pointScatterPhase v x₁ x₂ xₛ yₛ = fun t =>
      (xₛ - x₁) * Real.sin t / v - yₛ * Real.cos t / v + planarDist xₛ yₛ x₂ 0 / v := by
    ext t
    exact pointScatterPhase_eq v x₁ x₂ xₛ yₛ t
  rw [h_eq]
  have h1 : HasDerivAt (fun t => (xₛ - x₁) * Real.sin t / v)
      ((xₛ - x₁) * Real.cos θ / v) θ := by
    simpa [mul_comm, mul_div_assoc] using
      (((Real.hasDerivAt_sin θ).const_mul (xₛ - x₁)).div_const v)
  have h2 : HasDerivAt (fun t => yₛ * Real.cos t / v)
      (yₛ * (-Real.sin θ) / v) θ := by
    simpa [mul_div_assoc] using
      (((Real.hasDerivAt_cos θ).const_mul yₛ).div_const v)
  have h3 : HasDerivAt (fun _ : ℝ => planarDist xₛ yₛ x₂ 0 / v) 0 θ :=
    hasDerivAt_const θ _
  convert (h1.sub h2).add h3 using 1
  ring

/-- Formula for `deriv (pointScatterPhase v x₁ x₂ xₛ yₛ) θ`. -/
theorem deriv_pointScatterPhase (v x₁ x₂ xₛ yₛ θ : ℝ) :
    deriv (pointScatterPhase v x₁ x₂ xₛ yₛ) θ =
      ((xₛ - x₁) * Real.cos θ + yₛ * Real.sin θ) / v :=
  (hasDerivAt_pointScatterPhase v x₁ x₂ xₛ yₛ θ).deriv

/-- Repaired stationary phase condition for `\label{stn-phi-PS}` (for `v ≠ 0`):
`∂φ_{cc}^{u₁,u₂}/∂θ = 0 ↔ (xₛ - x₁) cos θ + yₛ sin θ = 0`. -/
theorem pointScatterPhase_deriv_eq_zero_iff {v : ℝ} (hv : v ≠ 0) (x₁ x₂ xₛ yₛ θ : ℝ) :
    deriv (pointScatterPhase v x₁ x₂ xₛ yₛ) θ = 0 ↔
      (xₛ - x₁) * Real.cos θ + yₛ * Real.sin θ = 0 := by
  rw [deriv_pointScatterPhase, div_eq_zero_iff]
  exact ⟨fun h => h.resolve_right hv, fun h => Or.inl h⟩

/-- Tangent form of the stationary phase condition (line 271 of the source, for `v ≠ 0`,
`yₛ ≠ 0`, and `cos θ ≠ 0`): `∂φ_{cc}^{u₁,u₂}/∂θ = 0 ↔ tan θ = -((xₛ - x₁) / yₛ)`. -/
theorem pointScatterPhase_deriv_eq_zero_iff_tan {v yₛ θ : ℝ} (hv : v ≠ 0) (hy : yₛ ≠ 0)
    (hcos : Real.cos θ ≠ 0) (x₁ x₂ xₛ : ℝ) :
    deriv (pointScatterPhase v x₁ x₂ xₛ yₛ) θ = 0 ↔
      Real.tan θ = -((xₛ - x₁) / yₛ) := by
  rw [pointScatterPhase_deriv_eq_zero_iff hv, Real.tan_eq_sin_div_cos]
  constructor
  · intro h
    have hmul : Real.sin θ * yₛ = -(xₛ - x₁) * Real.cos θ := by linarith
    calc
      Real.sin θ / Real.cos θ = (Real.sin θ * yₛ) / (Real.cos θ * yₛ) := by
        field_simp [hcos, hy]
      _ = (-(xₛ - x₁) * Real.cos θ) / (Real.cos θ * yₛ) := by rw [hmul]
      _ = -((xₛ - x₁) / yₛ) := by
        field_simp [hcos, hy]
  · intro h
    have h' : Real.sin θ / Real.cos θ = -(xₛ - x₁) / yₛ := by
      rw [h, neg_div]
    have hmul : Real.sin θ * yₛ = -(xₛ - x₁) * Real.cos θ := by
      calc
        Real.sin θ * yₛ = (Real.sin θ / Real.cos θ) * Real.cos θ * yₛ := by
          field_simp [hcos]
        _ = (-(xₛ - x₁) / yₛ) * Real.cos θ * yₛ := by rw [h']
        _ = -(xₛ - x₁) * Real.cos θ := by field_simp [hy]
    linarith

/-- Cotangent characterization of stationary angles:
for `v ≠ 0` and `yₛ ≠ 0`, `∂φ_{cc}^{u₁,u₂}/∂θ = 0` implies `cos θ ≠ 0` and
`cot (θ - π / 2) = (xₛ - x₁) / yₛ`. -/
theorem pointScatterPhase_stationary_cot_eq {v yₛ : ℝ} (hv : v ≠ 0) (hy : yₛ ≠ 0)
    (x₁ x₂ xₛ θ : ℝ) (hstat : deriv (pointScatterPhase v x₁ x₂ xₛ yₛ) θ = 0) :
    Real.cos θ ≠ 0 ∧ Real.cot (θ - Real.pi / 2) = (xₛ - x₁) / yₛ := by
  have hcond : (xₛ - x₁) * Real.cos θ + yₛ * Real.sin θ = 0 :=
    (pointScatterPhase_deriv_eq_zero_iff hv x₁ x₂ xₛ yₛ θ).mp hstat
  have hcos : Real.cos θ ≠ 0 := by
    intro hc
    have hsin0 : Real.sin θ = 0 := by
      have hys : yₛ * Real.sin θ = 0 := by
        simpa [hc] using hcond
      exact (mul_eq_zero.mp hys).resolve_left hy
    have hpy : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
    rw [hc, hsin0] at hpy
    norm_num at hpy
  refine ⟨hcos, ?_⟩
  rw [Real.cot_eq_cos_div_sin, Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two]
  have hmul : Real.sin θ * yₛ = (xₛ - x₁) * (-Real.cos θ) := by linarith
  calc
    Real.sin θ / -Real.cos θ = (Real.sin θ * yₛ) / (-Real.cos θ * yₛ) := by
      field_simp [hcos, hy]
    _ = ((xₛ - x₁) * (-Real.cos θ)) / (-Real.cos θ * yₛ) := by rw [hmul]
    _ = (xₛ - x₁) / yₛ := by
      field_simp [hcos, hy]

/-- Counterexample to the literal misprint `(xₛ - x₁) sin θ + yₛ sin θ = 0` on line 270: at `x₁
= 0`, `xₛ = 1`, `yₛ = 1`, `v = 1`, `θ = -(π / 4)`, the true
derivative and repaired equation vanish while the printed expression is `-√2 ≠ 0`. -/
theorem pointScatterPhase_lit_typo_counterexample :
    deriv (pointScatterPhase 1 0 2 1 1) (-(Real.pi / 4)) = 0 ∧
      (1 - 0 : ℝ) * Real.cos (-(Real.pi / 4)) + 1 * Real.sin (-(Real.pi / 4)) = 0 ∧
      (1 - 0 : ℝ) * Real.sin (-(Real.pi / 4)) + 1 * Real.sin (-(Real.pi / 4)) ≠ 0 := by
  have hcos : Real.cos (-(Real.pi / 4)) = Real.sqrt 2 / 2 := by
    rw [Real.cos_neg, Real.cos_pi_div_four]
  have hsin : Real.sin (-(Real.pi / 4)) = -(Real.sqrt 2 / 2) := by
    rw [Real.sin_neg, Real.sin_pi_div_four]
  refine ⟨?_, ?_, ?_⟩
  · rw [deriv_pointScatterPhase, hcos, hsin]
    ring
  · rw [hcos, hsin]
    ring
  · rw [hsin]
    have hsqrt : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
    linarith

/-- Polar angle parameterization `\label{R1-PS-line}` and `\label{Single-GF}`:
if `ψ` is the angle of `s - R₁` (`xₛ - x₁ = d₁ cos ψ`, `yₛ = d₁ sin ψ` where
`d₁ = planarDist xₛ yₛ x₁ 0`) and `θ = ψ + π / 2`, then:
1. `cos (θ - π / 2) / sin (θ - π / 2) = (xₛ - x₁) / yₛ` whenever `yₛ ≠ 0`
   (i.e. `cot ψ = (xₛ - x₁) / yₛ = cot(θ - π / 2)`),
2. `deriv (pointScatterPhase v x₁ x₂ xₛ yₛ) θ = 0` (stationary phase), and
3. `pointScatterPhase v x₁ x₂ xₛ yₛ θ = (d_{s,R₁} + d_{s,R₂}) / v`. -/
theorem pointScatterPhase_stationary_at_angle {v x₁ x₂ xₛ yₛ ψ : ℝ}
    (hx : xₛ - x₁ = planarDist xₛ yₛ x₁ 0 * Real.cos ψ)
    (hy : yₛ = planarDist xₛ yₛ x₁ 0 * Real.sin ψ) :
    (yₛ ≠ 0 → Real.cos (ψ + Real.pi / 2 - Real.pi / 2) /
        Real.sin (ψ + Real.pi / 2 - Real.pi / 2) = (xₛ - x₁) / yₛ) ∧
      deriv (pointScatterPhase v x₁ x₂ xₛ yₛ) (ψ + Real.pi / 2) = 0 ∧
      pointScatterPhase v x₁ x₂ xₛ yₛ (ψ + Real.pi / 2) =
        (planarDist xₛ yₛ x₁ 0 + planarDist xₛ yₛ x₂ 0) / v := by
  refine ⟨?_, ?_, ?_⟩
  · intro hy0
    have hd_ne : planarDist xₛ yₛ x₁ 0 ≠ 0 := by
      intro hd0
      rw [hd0, zero_mul] at hy
      exact hy0 hy
    have hsin_ne : Real.sin ψ ≠ 0 := by
      intro hs0
      rw [hs0, mul_zero] at hy
      exact hy0 hy
    rw [add_sub_cancel_right]
    calc
      Real.cos ψ / Real.sin ψ =
          (planarDist xₛ yₛ x₁ 0 * Real.cos ψ) / (planarDist xₛ yₛ x₁ 0 * Real.sin ψ) := by
        field_simp [hd_ne, hsin_ne]
      _ = (xₛ - x₁) / yₛ := by rw [← hx, ← hy]
  · rw [deriv_pointScatterPhase, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    have hzero : (xₛ - x₁) * (-Real.sin ψ) + yₛ * Real.cos ψ = 0 := by
      let d₁ : ℝ := planarDist xₛ yₛ x₁ 0
      have hx' : xₛ - x₁ = d₁ * Real.cos ψ := hx
      have hy' : yₛ = d₁ * Real.sin ψ := hy
      rw [hx', hy']
      ring
    rw [hzero, zero_div]
  · rw [pointScatterPhase_eq, Real.sin_add_pi_div_two, Real.cos_add_pi_div_two]
    have hdot : (xₛ - x₁) * Real.cos ψ - yₛ * (-Real.sin ψ) = planarDist xₛ yₛ x₁ 0 := by
      let d₁ : ℝ := planarDist xₛ yₛ x₁ 0
      have hx' : xₛ - x₁ = d₁ * Real.cos ψ := hx
      have hy' : yₛ = d₁ * Real.sin ψ := hy
      calc
        (xₛ - x₁) * Real.cos ψ - yₛ * (-Real.sin ψ)
          = (d₁ * Real.cos ψ) * Real.cos ψ - (d₁ * Real.sin ψ) * (-Real.sin ψ) := by
            rw [hx', hy']
        _ = d₁ * (Real.cos ψ ^ 2 + Real.sin ψ ^ 2) := by ring
        _ = d₁ := by rw [Real.cos_sq_add_sin_sq, mul_one]
    calc
      (xₛ - x₁) * Real.cos ψ / v - yₛ * (-Real.sin ψ) / v + planarDist xₛ yₛ x₂ 0 / v
        = ((xₛ - x₁) * Real.cos ψ - yₛ * (-Real.sin ψ) + planarDist xₛ yₛ x₂ 0) / v := by ring
      _ = (planarDist xₛ yₛ x₁ 0 + planarDist xₛ yₛ x₂ 0) / v := by rw [hdot]

/-- Reverse-direction stationary phase:
for a primary wave propagating along `R₂ → s` with propagation unit vector `(cos φ, sin φ)`
where `xₛ - x₂ = d₂ cos φ` and `yₛ = d₂ sin φ` (`d₂ = planarDist xₛ yₛ x₂ 0`), the
cross-correlation lag `t_{R₂}^{u₁} - t_{R₁}^{u₂}` is stationary at the wavefront angle
`θ = φ + π / 2` (or equivalently `θ_neg = φ - π / 2` with negative-`x` propagation normal
`(-sin θ_neg, cos θ_neg)` as in line 285) and equals `-((d_{s,R₁} + d_{s,R₂}) / v)`. -/
theorem pointScatterPhase_reverse_eq {v x₁ x₂ xₛ yₛ φ : ℝ}
    (hx : xₛ - x₂ = planarDist xₛ yₛ x₂ 0 * Real.cos φ)
    (hy : yₛ = planarDist xₛ yₛ x₂ 0 * Real.sin φ) :
    deriv (fun θ => primReceiver1Time v x₂ θ - sctReceiver1Time v x₁ xₛ yₛ θ)
        (φ + Real.pi / 2) = 0 ∧
      primReceiver1Time v x₂ (φ + Real.pi / 2) - sctReceiver1Time v x₁ xₛ yₛ (φ + Real.pi / 2) =
        -((planarDist xₛ yₛ x₁ 0 + planarDist xₛ yₛ x₂ 0) / v) ∧
      (-primReceiver1Time v x₂ (φ - Real.pi / 2)) -
          (-primScatterTime v xₛ yₛ (φ - Real.pi / 2) + planarDist xₛ yₛ x₁ 0 / v) =
        -((planarDist xₛ yₛ x₁ 0 + planarDist xₛ yₛ x₂ 0) / v) := by
  have h_eq : (fun θ => primReceiver1Time v x₂ θ - sctReceiver1Time v x₁ xₛ yₛ θ) = fun θ =>
      -((xₛ - x₂) * Real.sin θ / v - yₛ * Real.cos θ / v) - planarDist xₛ yₛ x₁ 0 / v := by
    ext θ
    rw [primReceiver1Time_apply, sctReceiver1Time_apply, primScatterTime_eq]
    ring
  have hd : HasDerivAt (fun θ => primReceiver1Time v x₂ θ - sctReceiver1Time v x₁ xₛ yₛ θ)
      (-(((xₛ - x₂) * Real.cos (φ + Real.pi / 2) + yₛ * Real.sin (φ + Real.pi / 2)) / v))
      (φ + Real.pi / 2) := by
    rw [h_eq]
    have h1 : HasDerivAt (fun θ => (xₛ - x₂) * Real.sin θ / v)
        ((xₛ - x₂) * Real.cos (φ + Real.pi / 2) / v) (φ + Real.pi / 2) := by
      simpa [mul_comm, mul_div_assoc] using
        (((Real.hasDerivAt_sin (φ + Real.pi / 2)).const_mul (xₛ - x₂)).div_const v)
    have h2 : HasDerivAt (fun θ => yₛ * Real.cos θ / v)
        (yₛ * (-Real.sin (φ + Real.pi / 2)) / v) (φ + Real.pi / 2) := by
      simpa [mul_div_assoc] using
        (((Real.hasDerivAt_cos (φ + Real.pi / 2)).const_mul yₛ).div_const v)
    have h3 : HasDerivAt (fun _ : ℝ => planarDist xₛ yₛ x₁ 0 / v) 0 (φ + Real.pi / 2) :=
      hasDerivAt_const _ _
    convert ((h1.sub h2).neg).sub h3 using 1
    ring
  have hdot : (xₛ - x₂) * Real.cos φ + yₛ * Real.sin φ = planarDist xₛ yₛ x₂ 0 := by
    let d₂ : ℝ := planarDist xₛ yₛ x₂ 0
    have hx' : xₛ - x₂ = d₂ * Real.cos φ := hx
    have hy' : yₛ = d₂ * Real.sin φ := hy
    calc
      (xₛ - x₂) * Real.cos φ + yₛ * Real.sin φ
        = (d₂ * Real.cos φ) * Real.cos φ + (d₂ * Real.sin φ) * Real.sin φ := by rw [hx', hy']
      _ = d₂ * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
      _ = d₂ := by rw [Real.cos_sq_add_sin_sq, mul_one]
  have hlag : x₂ * Real.cos φ / v -
      ((xₛ * Real.cos φ + yₛ * Real.sin φ) / v + planarDist xₛ yₛ x₁ 0 / v) =
      -((planarDist xₛ yₛ x₁ 0 + planarDist xₛ yₛ x₂ 0) / v) := by
    calc
      x₂ * Real.cos φ / v -
          ((xₛ * Real.cos φ + yₛ * Real.sin φ) / v + planarDist xₛ yₛ x₁ 0 / v)
        = (-((xₛ - x₂) * Real.cos φ + yₛ * Real.sin φ) - planarDist xₛ yₛ x₁ 0) / v := by ring
      _ = (-(planarDist xₛ yₛ x₂ 0) - planarDist xₛ yₛ x₁ 0) / v := by rw [hdot]
      _ = -((planarDist xₛ yₛ x₁ 0 + planarDist xₛ yₛ x₂ 0) / v) := by ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hd.deriv, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    have hzero : (xₛ - x₂) * (-Real.sin φ) + yₛ * Real.cos φ = 0 := by
      let d₂ : ℝ := planarDist xₛ yₛ x₂ 0
      have hx' : xₛ - x₂ = d₂ * Real.cos φ := hx
      have hy' : yₛ = d₂ * Real.sin φ := hy
      rw [hx', hy']
      ring
    rw [hzero, zero_div, neg_zero]
  · rw [primReceiver1Time_apply, sctReceiver1Time_apply, primScatterTime_eq,
      Real.sin_add_pi_div_two, Real.cos_add_pi_div_two]
    simpa [sub_neg_eq_add] using hlag
  · rw [primReceiver1Time_apply, primScatterTime_eq, Real.sin_sub_pi_div_two,
      Real.cos_sub_pi_div_two]
    have hrewrite :
        (-(x₂ * (-Real.cos φ) / v)) -
            (-((xₛ * (-Real.cos φ) - yₛ * Real.sin φ) / v) + planarDist xₛ yₛ x₁ 0 / v) =
          x₂ * Real.cos φ / v -
            ((xₛ * Real.cos φ + yₛ * Real.sin φ) / v + planarDist xₛ yₛ x₁ 0 / v) := by
      ring
    rw [hrewrite]
    exact hlag

end PrimaryScatteredPhase

section CrossTalk

/-- Scattered-wave self-interference cross-talk phase
`φ_{cc}^{u₂,u₂} = t_{R₂}^{u₂} - t_{R₁}^{u₂}` between the scattered wave recorded at `R₁` and
the same scattered wave recorded at `R₂`. -/
def scatterCrossTalkPhase (v x₁ x₂ xₛ yₛ θ : ℝ) : ℝ :=
  sctReceiver2Time v x₂ xₛ yₛ θ - sctReceiver1Time v x₁ xₛ yₛ θ

/-- Definitional equation for `scatterCrossTalkPhase`. -/
theorem scatterCrossTalkPhase_def :
    scatterCrossTalkPhase = fun v x₁ x₂ xₛ yₛ θ : ℝ =>
      sctReceiver2Time v x₂ xₛ yₛ θ - sctReceiver1Time v x₁ xₛ yₛ θ := by
  rfl

/-- Application lemma for `scatterCrossTalkPhase`. -/
@[simp]
theorem scatterCrossTalkPhase_apply (v x₁ x₂ xₛ yₛ θ : ℝ) :
    scatterCrossTalkPhase v x₁ x₂ xₛ yₛ θ =
      sctReceiver2Time v x₂ xₛ yₛ θ - sctReceiver1Time v x₁ xₛ yₛ θ := by
  rfl

/-- Exact formula for `scatterCrossTalkPhase`:
`φ_{cc}^{u₂,u₂} = d_{s,R₂} / v - d_{s,R₁} / v`, independent of the primary angle `θ`. -/
theorem scatterCrossTalkPhase_eq (v x₁ x₂ xₛ yₛ θ : ℝ) :
    scatterCrossTalkPhase v x₁ x₂ xₛ yₛ θ =
      planarDist xₛ yₛ x₂ 0 / v - planarDist xₛ yₛ x₁ 0 / v := by
  rw [scatterCrossTalkPhase_apply, sctReceiver2Time_apply, sctReceiver1Time_apply]
  ring

/-- Time-lagged self-interference cross-correlation between `u₂(R₁, t)` and `u₂(R₂, t + τ)` has
amplitude `‖α‖^2` (`O(α_{ps}^2)`) and phase lag `scatterCrossTalkPhase`. -/
theorem sctCrossTalkCorr_eq (α : ℂ) (ω v x₁ x₂ xₛ yₛ θ t τ : ℝ) :
    starRingEnd ℂ (sctCircularWave α ω v xₛ yₛ x₁ 0 θ t) *
        sctCircularWave α ω v xₛ yₛ x₂ 0 θ (t + τ) =
      ↑(‖α‖ ^ 2) *
        Complex.exp (-Complex.I * ω * ↑(τ - scatterCrossTalkPhase v x₁ x₂ xₛ yₛ θ)) := by
  rw [sctCircularWave_at_receiver1, sctCircularWave_at_receiver2, scatterCrossTalkPhase_apply]
  rw [map_mul, ← Complex.exp_conj]
  simp only [map_mul, map_neg, Complex.conj_I, neg_neg, Complex.conj_ofReal]
  have hα : starRingEnd ℂ α * α = ↑(‖α‖ ^ 2) := by
    rw [mul_comm, Complex.mul_conj']
    norm_cast
  calc
    starRingEnd ℂ α * Complex.exp (Complex.I * ↑ω * ↑(t - sctReceiver1Time v x₁ xₛ yₛ θ)) *
        (α * Complex.exp (-Complex.I * ↑ω * ↑(t + τ - sctReceiver2Time v x₂ xₛ yₛ θ)))
      = (starRingEnd ℂ α * α) *
          (Complex.exp (Complex.I * ↑ω * ↑(t - sctReceiver1Time v x₁ xₛ yₛ θ)) *
            Complex.exp (-Complex.I * ↑ω * ↑(t + τ - sctReceiver2Time v x₂ xₛ yₛ θ))) := by
        ring
    _ = ↑(‖α‖ ^ 2) * Complex.exp (-Complex.I * ω *
          ↑(τ - (sctReceiver2Time v x₂ xₛ yₛ θ - sctReceiver1Time v x₁ xₛ yₛ θ))) := by
        rw [hα, ← Complex.exp_add]
        congr 2
        push_cast
        ring

/-- All-angle stationarity of the scattered-wave cross-talk phase (`fig:Pt_SPZ`):
the derivative with respect to `θ` is `0` for every angle `θ : ℝ`. -/
theorem hasDerivAt_scatterCrossTalkPhase (v x₁ x₂ xₛ yₛ θ : ℝ) :
    HasDerivAt (fun t => scatterCrossTalkPhase v x₁ x₂ xₛ yₛ t) 0 θ := by
  have h_eq : (fun t => scatterCrossTalkPhase v x₁ x₂ xₛ yₛ t) =
      fun _ => planarDist xₛ yₛ x₂ 0 / v - planarDist xₛ yₛ x₁ 0 / v := by
    ext t
    exact scatterCrossTalkPhase_eq v x₁ x₂ xₛ yₛ t
  rw [h_eq]
  exact hasDerivAt_const θ _

/-- Non-strict ballistic bound on the cross-talk phase for any `v > 0`. -/
theorem abs_scatterCrossTalkPhase_le_ballistic {v : ℝ} (hv : 0 < v)
    (x₁ x₂ xₛ yₛ θ : ℝ) :
    |scatterCrossTalkPhase v x₁ x₂ xₛ yₛ θ| ≤ |x₂ - x₁| / v := by
  rw [scatterCrossTalkPhase_eq, ← sub_div, abs_div, abs_of_pos hv]
  refine div_le_div_of_nonneg_right ?_ hv.le
  rw [planarDist_eq_dist, planarDist_eq_dist, ← planarDist_xAxis x₁ x₂, planarDist_eq_dist]
  have htri : |dist (planarPoint xₛ yₛ) (planarPoint x₂ 0) -
      dist (planarPoint xₛ yₛ) (planarPoint x₁ 0)| ≤
      dist (planarPoint x₁ 0) (planarPoint x₂ 0) := by
    simpa [dist_comm] using
      abs_dist_sub_le (planarPoint x₂ 0) (planarPoint x₁ 0) (planarPoint xₛ yₛ)
  exact htri

/-- Strictly precursory arrival bound (`\label{Single-GF-XT}`, line 302):
for `v > 0`, distinct receivers (`x₁ ≠ x₂`), and an off-axis scatterer (`yₛ ≠ 0`),
the scattered-wave cross-talk phase arrives strictly earlier than the ballistic wave:
`|scatterCrossTalkPhase v x₁ x₂ xₛ yₛ θ| < |x₂ - x₁| / v`. -/
theorem abs_scatterCrossTalkPhase_lt_ballistic {v x₁ x₂ yₛ : ℝ} (hv : 0 < v)
    (hx : x₁ ≠ x₂) (hy : yₛ ≠ 0) (xₛ θ : ℝ) :
    |scatterCrossTalkPhase v x₁ x₂ xₛ yₛ θ| < |x₂ - x₁| / v := by
  rw [scatterCrossTalkPhase_eq, ← sub_div, abs_div, abs_of_pos hv]
  refine div_lt_div_of_pos_right ?_ hv
  let u : EuclideanSpace ℝ (Fin 2) := planarPoint xₛ yₛ - receiver2Point x₂
  let w : EuclideanSpace ℝ (Fin 2) := planarPoint xₛ yₛ - receiver1Point x₁
  have hnot : ¬SameRay ℝ u w := by
    intro hsame
    have hu_ne : u ≠ 0 := by
      intro h0
      have h1 : u 1 = 0 := by simp [h0]
      simp only [u, receiver2Point_apply, PiLp.sub_apply, planarPoint_apply_one, sub_zero] at h1
      exact hy h1
    have hw_ne : w ≠ 0 := by
      intro h0
      have h1 : w 1 = 0 := by simp [h0]
      simp only [w, receiver1Point_apply, PiLp.sub_apply, planarPoint_apply_one, sub_zero] at h1
      exact hy h1
    obtain ⟨r₁, r₂, hr₁, hr₂, hsmul⟩ := hsame.exists_pos hu_ne hw_ne
    have hcoord1 : (r₁ • u) 1 = (r₂ • w) 1 :=
      congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) hsmul
    have hcoord0 : (r₁ • u) 0 = (r₂ • w) 0 :=
      congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) hsmul
    have hr_eq : r₁ = r₂ := by
      have hy_eq : r₁ * yₛ = r₂ * yₛ := by
        simpa [u, w, receiver1Point_apply, receiver2Point_apply] using hcoord1
      exact mul_right_cancel₀ hy hy_eq
    subst hr_eq
    have hx_eq : r₁ * (xₛ - x₂) = r₁ * (xₛ - x₁) := by
      simpa [u, w, receiver1Point_apply, receiver2Point_apply] using hcoord0
    have hxs : xₛ - x₂ = xₛ - x₁ := mul_left_cancel₀ hr₁.ne' hx_eq
    exact hx (by linarith)
  have hstrict : |‖u‖ - ‖w‖| < ‖u - w‖ := abs_lt_norm_sub_of_not_sameRay hnot
  have hu_norm : ‖u‖ = planarDist xₛ yₛ x₂ 0 := by
    dsimp only [u]
    rw [receiver2Point_apply, ← dist_eq_norm, ← planarDist_eq_dist]
  have hw_norm : ‖w‖ = planarDist xₛ yₛ x₁ 0 := by
    dsimp only [w]
    rw [receiver1Point_apply, ← dist_eq_norm, ← planarDist_eq_dist]
  have huw_norm : ‖u - w‖ = |x₂ - x₁| := by
    have hsub : u - w = receiver1Point x₁ - receiver2Point x₂ := by
      simp only [u, w]
      abel
    rw [hsub, receiver1Point_apply, receiver2Point_apply, ← dist_eq_norm, ← planarDist_eq_dist,
      planarDist_xAxis]
  simpa [hu_norm, hw_norm, huw_norm] using hstrict

/-- Post-ballistic scattered arrival (`fig:Pt_SPZ`): for `v > 0` and an off-axis scatterer
(`yₛ ≠ 0`), the stationary single-scattered lag `(d_{s,R₁} + d_{s,R₂}) / v` strictly exceeds
the direct ballistic travel time `|x₂ - x₁| / v`. -/
theorem ballistic_lt_pointScatterPhase_stationary {v yₛ : ℝ} (hv : 0 < v) (hy : yₛ ≠ 0)
    (x₁ x₂ xₛ : ℝ) :
    |x₂ - x₁| / v < (planarDist xₛ yₛ x₁ 0 + planarDist xₛ yₛ x₂ 0) / v := by
  refine div_lt_div_of_pos_right ?_ hv
  let u : EuclideanSpace ℝ (Fin 2) := planarPoint xₛ yₛ - receiver1Point x₁
  let w : EuclideanSpace ℝ (Fin 2) := receiver2Point x₂ - planarPoint xₛ yₛ
  have hnot : ¬SameRay ℝ u w := by
    intro hsame
    have hu_ne : u ≠ 0 := by
      intro h0
      have h1 : u 1 = 0 := by simp [h0]
      simp only [u, receiver1Point_apply, PiLp.sub_apply, planarPoint_apply_one, sub_zero] at h1
      exact hy h1
    have hw_ne : w ≠ 0 := by
      intro h0
      have h1 : w 1 = 0 := by simp [h0]
      simp only [w, receiver2Point_apply, PiLp.sub_apply, planarPoint_apply_one, zero_sub,
        neg_eq_zero] at h1
      exact hy h1
    obtain ⟨r₁, r₂, hr₁, hr₂, hsmul⟩ := hsame.exists_pos hu_ne hw_ne
    have hcoord1 : (r₁ • u) 1 = (r₂ • w) 1 :=
      congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) hsmul
    have hsum_zero : (r₁ + r₂) * yₛ = 0 := by
      have h' : r₁ * yₛ = r₂ * (-yₛ) := by
        simpa [u, w, receiver1Point_apply, receiver2Point_apply] using hcoord1
      linarith
    have hr_pos : r₁ + r₂ ≠ 0 := (add_pos hr₁ hr₂).ne'
    exact hy ((mul_eq_zero.mp hsum_zero).resolve_left hr_pos)
  have hstrict : ‖u + w‖ < ‖u‖ + ‖w‖ := norm_add_lt_of_not_sameRay hnot
  have hu_norm : ‖u‖ = planarDist xₛ yₛ x₁ 0 := by
    dsimp only [u]
    rw [receiver1Point_apply, ← dist_eq_norm, ← planarDist_eq_dist]
  have hw_norm : ‖w‖ = planarDist xₛ yₛ x₂ 0 := by
    dsimp only [w]
    rw [receiver2Point_apply, ← dist_eq_norm, dist_comm, ← planarDist_eq_dist]
  have huw_norm : ‖u + w‖ = |x₂ - x₁| := by
    have hadd : u + w = receiver2Point x₂ - receiver1Point x₁ := by
      simp only [u, w]
      abel
    rw [hadd, receiver1Point_apply, receiver2Point_apply, ← dist_eq_norm, dist_comm,
      ← planarDist_eq_dist, planarDist_xAxis]
  simpa [hu_norm, hw_norm, huw_norm] using hstrict

end CrossTalk

end Papers.arxiv_2403_07167

end

end
