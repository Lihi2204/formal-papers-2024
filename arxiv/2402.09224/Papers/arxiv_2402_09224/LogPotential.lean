module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bogdan Petraszczuk, "Prescribing
   singularities of weak solutions of a nonlinear elliptic system in the plane",
   arXiv:2402.09224, https://arxiv.org/abs/2402.09224, DOI:
   https://doi.org/10.1007/s00209-025-03851-2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_09224.FrehseSystem

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.InnerProductSpace.Harmonic.LogNorm
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Logarithmic Singularity Potentials and Classical Punctured-Ball Solutions

This file defines the unit-circle ansatz `u = (sin(log f), cos(log f))` and the finite and
infinite multi-pole logarithmic potentials `f_N` and `f` introduced in `arXiv:2402.09224`,
together with their explicit Fréchet derivatives and classical PDE properties away from the poles.

Whenever `f` is positive and harmonic at `x`, the unit-circle map `u = (sin(log f), cos(log f))`
satisfies `‖Du x‖_HS² = f(x)⁻² ‖∇f(x)‖²` and solves Frehse's elliptic system
`Δ u = F(u, Du)` classically at `x`. In particular, each finite-pole approximation `u^N` is `C^∞`
and solves `Δ u^N = F(u^N, Du^N)` classically on `B(0, r) \ P^N`, and Frehse's 1973 map
`u(x) = (sin(log log ‖x‖⁻¹), cos(log log ‖x‖⁻¹))` is `C^∞` and solves `Δ u = F(u, Du)`
classically on `B(0, e⁻¹) \ {0}`.

## Main declarations

* `Papers.«arxiv-2402.09224».sinCosLogMap`, `Papers.«arxiv-2402.09224».sinCosLogFDeriv`: the
  unit-circle logarithmic ansatz and its candidate Fréchet derivative operator.
* `Papers.«arxiv-2402.09224».frehseMap`: Frehse's 1973 origin-singular map on `B(0, e⁻¹)`.
* `Papers.«arxiv-2402.09224».logNormInvFDeriv`, `Papers.«arxiv-2402.09224».logPotentialPartial`,
  `Papers.«arxiv-2402.09224».logPotentialPartialFDeriv`,
  `Papers.«arxiv-2402.09224».logPotential`, `Papers.«arxiv-2402.09224».logPotentialFDeriv`,
  `Papers.«arxiv-2402.09224».prescribedSingularityApprox`,
  `Papers.«arxiv-2402.09224».prescribedSingularityApproxFDeriv`,
  `Papers.«arxiv-2402.09224».prescribedSingularitySol`,
  `Papers.«arxiv-2402.09224».prescribedSingularityFDeriv`: finite and infinite logarithmic
  singularity potentials, their Fréchet derivatives, and the corresponding maps into `ℝ²`.
* `Papers.«arxiv-2402.09224».hasFDerivAt_sinCosLogMap`,
  `Papers.«arxiv-2402.09224».sq_hilbertSchmidtNorm_fderiv_sinCosLogMap`,
  `Papers.«arxiv-2402.09224».laplacian_sinCosLogMap_of_laplacian_eq_zero`: classical chain-rule,
  Hilbert–Schmidt gradient-norm, and Laplacian PDE identities for `sinCosLogMap f`.
* `Papers.«arxiv-2402.09224».hasFDerivAt_log_norm_inv`,
  `Papers.«arxiv-2402.09224».norm_logNormInvFDeriv`,
  `Papers.«arxiv-2402.09224».hasFDerivAt_logPotentialPartial`,
  `Papers.«arxiv-2402.09224».norm_fderiv_logPotentialPartial_le`: exact derivative formula and
  operator-norm bound for `log(‖x - c‖⁻¹)` and `logPotentialPartial`.
* `Papers.«arxiv-2402.09224».logPotentialPartial_pos`,
  `Papers.«arxiv-2402.09224».harmonicOnNhd_logPotentialPartial`,
  `Papers.«arxiv-2402.09224».contDiffOn_prescribedSingularityApprox`,
  `Papers.«arxiv-2402.09224».sq_hilbertSchmidtNorm_fderiv_prescribedSingularityApprox_le`,
  `Papers.«arxiv-2402.09224».laplacian_prescribedSingularityApprox`,
  `Papers.«arxiv-2402.09224».contDiffOn_frehseMap`,
  `Papers.«arxiv-2402.09224».laplacian_frehseMap`: positivity, harmonicity, smoothness, gradient
  bounds, and classical PDE satisfaction on punctured balls.

## Source correspondence

* `\label{Frehse function}` (`main.tex`, line 86): `Papers.«arxiv-2402.09224».frehseMap`,
  `Papers.«arxiv-2402.09224».contDiffOn_frehseMap`,
  `Papers.«arxiv-2402.09224».laplacian_frehseMap`.
* `\label{Our function u}` (`main.tex`, lines 146–159): `Papers.«arxiv-2402.09224».logPotential`,
  `Papers.«arxiv-2402.09224».logPotentialPartial`,
  `Papers.«arxiv-2402.09224».prescribedSingularitySol`,
  `Papers.«arxiv-2402.09224».prescribedSingularityApprox`.
* `\label{Length of gradient of u}` (`main.tex`, lines 178–182):
  `Papers.«arxiv-2402.09224».sq_hilbertSchmidtNorm_fderiv_sinCosLogMap`,
  `Papers.«arxiv-2402.09224».sq_hilbertSchmidtNorm_fderiv_prescribedSingularityApprox`.
* `\label{final differential equation 1}` and `\label{final differential equation 2}` (`main.tex`,
  lines 185–196): `Papers.«arxiv-2402.09224».laplacian_sinCosLogMap_of_laplacian_eq_zero`,
  `Papers.«arxiv-2402.09224».laplacian_prescribedSingularityApprox`.

## Formalization notes

* Intermediate display in Equation (3.3) (`main.tex`, line 186):
  the paper writes `sin(log f_N)` in place of `cos(log f_N)` in the `f_N⁻¹ Δ f_N` coefficient of
  `Δ u_1^N`, which vanishes on `B_r \ P^N` since `Δ f_N = 0`.
* Formula for `∂_α f` (`main.tex`, line 205): the paper writes `+(x - p_i)_α / |x - p_i|^2`
  without the minus sign from differentiating `log(|x - p_i|⁻¹)`; this sign does not affect
  `|∇ f|^2`. `logNormInvFDeriv` records the exact derivative `-(‖x - c‖ ^ 2)⁻¹ • innerSL ℝ (x - c)`.
-/

public section

noncomputable section

open InnerProductSpace Laplacian MeasureTheory TauCeti TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Topology

namespace Papers.arxiv_2402_09224

/-! ### Unit-circle ansatz maps and candidate Fréchet derivatives -/

/-- The unit-circle logarithmic map `x ↦ (sin(log(f x)), cos(log(f x)))` sending a scalar
potential `f` on `ℝ²` into the unit circle in `ℝ²`. -/
def sinCosLogMap (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.sin (Real.log (f x)), Real.cos (Real.log (f x))]

/-- Explicit coordinate-vector formula for `sinCosLogMap`. -/
theorem sinCosLogMap_def (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    sinCosLogMap f x =
      WithLp.toLp 2 ![Real.sin (Real.log (f x)), Real.cos (Real.log (f x))] := by
  rfl

@[simp, grind =]
theorem sinCosLogMap_apply_zero (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    sinCosLogMap f x 0 = Real.sin (Real.log (f x)) := by
  rfl

@[simp, grind =]
theorem sinCosLogMap_apply_one (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    sinCosLogMap f x 1 = Real.cos (Real.log (f x)) := by
  rfl

@[simp, grind =]
theorem norm_sinCosLogMap (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖sinCosLogMap f x‖ = 1 := by
  rw [← Real.sqrt_sq (norm_nonneg _), PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp [Real.sin_sq_add_cos_sq]

/-- Candidate Fréchet derivative operator
`v ↦ (f x)⁻¹ • (df x v) • (cos(log(f x)), -sin(log(f x)))` for `sinCosLogMap f`. -/
def sinCosLogFDeriv (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (df : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (f x)⁻¹ • (df x).smulRight
    (WithLp.toLp 2 ![Real.cos (Real.log (f x)), -Real.sin (Real.log (f x))])

/-- Explicit operator formula for `sinCosLogFDeriv`. -/
theorem sinCosLogFDeriv_def (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (df : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    sinCosLogFDeriv f df x =
      (f x)⁻¹ • (df x).smulRight
        (WithLp.toLp 2 ![Real.cos (Real.log (f x)), -Real.sin (Real.log (f x))]) := by
  rfl

@[simp, grind =]
theorem sinCosLogFDeriv_apply (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (df : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
    (x v : EuclideanSpace ℝ (Fin 2)) :
    sinCosLogFDeriv f df x v =
      ((f x)⁻¹ * df x v) •
        WithLp.toLp 2 ![Real.cos (Real.log (f x)), -Real.sin (Real.log (f x))] := by
  simp [sinCosLogFDeriv_def, smul_smul]

/-- Pointwise congruence in the derivative argument of `sinCosLogFDeriv`. -/
theorem sinCosLogFDeriv_congr {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {df₁ df₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (h : df₁ x = df₂ x) :
    sinCosLogFDeriv f df₁ x = sinCosLogFDeriv f df₂ x := by
  simp [sinCosLogFDeriv_def, h]

/-- Coordinate expansion of the squared Hilbert–Schmidt norm of `sinCosLogFDeriv f df x`. -/
theorem sq_hilbertSchmidtNorm_sinCosLogFDeriv_eq_sum (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (df : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (sinCosLogFDeriv f df x).hilbertSchmidtNorm ^ 2 =
      (f x)⁻¹ ^ 2 * ∑ i : Fin 2, df x (EuclideanSpace.single i 1) ^ 2 := by
  have hw : ‖(WithLp.toLp 2
      ![Real.cos (Real.log (f x)), -Real.sin (Real.log (f x))] :
        EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp [Real.cos_sq_add_sin_sq]
  rw [sq_hilbertSchmidtNorm_plane, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sinCosLogFDeriv_apply, norm_smul, mul_pow, hw, mul_one, Real.norm_eq_abs, sq_abs, mul_pow]

/-- Exact squared Hilbert–Schmidt norm of `sinCosLogFDeriv f df x`:
`‖sinCosLogFDeriv f df x‖_HS² = (f x)⁻¹ ^ 2 * ‖df x‖²`. -/
theorem sq_hilbertSchmidtNorm_sinCosLogFDeriv (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (df : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (sinCosLogFDeriv f df x).hilbertSchmidtNorm ^ 2 = (f x)⁻¹ ^ 2 * ‖df x‖ ^ 2 := by
  rw [sq_hilbertSchmidtNorm_sinCosLogFDeriv_eq_sum]
  congr 1
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let w := (toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm (df x)
  have hw : ‖w‖ = ‖df x‖ := (toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.norm_map (df x)
  rw [← hw, ← b.sum_sq_inner_left w]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : ⟪w, b i⟫_ℝ = df x (EuclideanSpace.single i 1) := by
    rw [← toDual_apply_apply]
    simp [w, b]
  rw [hi]

/-- Exact Hilbert–Schmidt norm of `sinCosLogFDeriv f df x`:
`‖sinCosLogFDeriv f df x‖_HS = |(f x)⁻¹| * ‖df x‖`. -/
theorem hilbertSchmidtNorm_sinCosLogFDeriv (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (df : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (sinCosLogFDeriv f df x).hilbertSchmidtNorm = |(f x)⁻¹| * ‖df x‖ := by
  rw [← Real.sqrt_sq (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _),
    sq_hilbertSchmidtNorm_sinCosLogFDeriv,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg _)]

/-- Operator-norm bound `‖sinCosLogFDeriv f df x‖ ≤ |(f x)⁻¹| * ‖df x‖`. -/
theorem norm_sinCosLogFDeriv_le (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (df : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ‖sinCosLogFDeriv f df x‖ ≤ |(f x)⁻¹| * ‖df x‖ :=
  (norm_le_hilbertSchmidtNorm_plane _).trans (hilbertSchmidtNorm_sinCosLogFDeriv f df x).le

/-! ### Frehse's map and multi-pole logarithmic potentials -/

/-- Frehse's 1973 two-dimensional bounded discontinuous example
`x ↦ (sin(log(log(‖x‖⁻¹))), cos(log(log(‖x‖⁻¹))))`. -/
def frehseMap (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  sinCosLogMap (fun y ↦ Real.log (‖y‖⁻¹)) x

/-- Unfolding formula for `frehseMap` in terms of `sinCosLogMap`. -/
theorem frehseMap_def (x : EuclideanSpace ℝ (Fin 2)) :
    frehseMap x = sinCosLogMap (fun y ↦ Real.log (‖y‖⁻¹)) x := by
  rfl

@[simp, grind =]
theorem frehseMap_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    frehseMap x 0 = Real.sin (Real.log (Real.log (‖x‖⁻¹))) := by
  rfl

@[simp, grind =]
theorem frehseMap_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    frehseMap x 1 = Real.cos (Real.log (Real.log (‖x‖⁻¹))) := by
  rfl

@[simp, grind =]
theorem norm_frehseMap (x : EuclideanSpace ℝ (Fin 2)) : ‖frehseMap x‖ = 1 :=
  norm_sinCosLogMap _ x

/-- Fréchet derivative covector `v ↦ -(‖x - c‖ ^ 2)⁻¹ * ⟪x - c, v⟫` of `y ↦ log(‖y - c‖⁻¹)` at
`x ≠ c`. -/
def logNormInvFDeriv (c x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  -(‖x - c‖ ^ 2)⁻¹ • innerSL ℝ (x - c)

/-- Explicit formula for `logNormInvFDeriv`. -/
theorem logNormInvFDeriv_def (c x : EuclideanSpace ℝ (Fin 2)) :
    logNormInvFDeriv c x = -(‖x - c‖ ^ 2)⁻¹ • innerSL ℝ (x - c) := by
  rfl

@[simp, grind =]
theorem logNormInvFDeriv_apply (c x v : EuclideanSpace ℝ (Fin 2)) :
    logNormInvFDeriv c x v = -(‖x - c‖ ^ 2)⁻¹ * ⟪x - c, v⟫_ℝ := by
  rw [logNormInvFDeriv_def, smul_apply, innerSL_apply_apply, smul_eq_mul]

/-- Exact operator norm `‖logNormInvFDeriv c x‖ = ‖x - c‖⁻¹` for `x ≠ c`. -/
theorem norm_logNormInvFDeriv {c x : EuclideanSpace ℝ (Fin 2)} (hxc : x ≠ c) :
    ‖logNormInvFDeriv c x‖ = ‖x - c‖⁻¹ := by
  have hpos : 0 < ‖x - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hxc)
  rw [logNormInvFDeriv_def, norm_smul, Real.norm_eq_abs, abs_neg, abs_inv,
    abs_of_nonneg (sq_nonneg _), innerSL_apply_norm, sq, mul_inv, mul_assoc,
    inv_mul_cancel₀ hpos.ne', mul_one]

/-- Exact Fréchet derivative of `y ↦ log(‖y - c‖⁻¹)` at any `x ≠ c`. -/
theorem hasFDerivAt_log_norm_inv {c x : EuclideanSpace ℝ (Fin 2)} (hxc : x ≠ c) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.log (‖y - c‖⁻¹))
      (logNormInvFDeriv c x) x := by
  have hnorm_sq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y - c‖ ^ 2)
      (2 • innerSL ℝ (x - c)) x :=
    ((hasFDerivAt_id x).sub_const c).norm_sq
  have hpos : 0 < ‖x - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hxc)
  have hsq_ne : ‖x - c‖ ^ 2 ≠ 0 := pow_ne_zero 2 hpos.ne'
  have hlog := ((Real.hasDerivAt_log hsq_ne).comp_hasFDerivAt x hnorm_sq).const_smul (-(2⁻¹ : ℝ))
  convert hlog using 1
  · funext y
    simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul, Real.log_inv, Real.log_pow,
      Nat.cast_ofNat]
    ring
  · ext v
    simp only [smul_apply, smul_eq_mul, logNormInvFDeriv_apply, innerSL_apply_apply]
    ring

/-- `fderiv` formula for `y ↦ log(‖y - c‖⁻¹)` at any `x ≠ c`. -/
theorem fderiv_log_norm_inv {c x : EuclideanSpace ℝ (Fin 2)} (hxc : x ≠ c) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.log (‖y - c‖⁻¹)) x =
      logNormInvFDeriv c x :=
  (hasFDerivAt_log_norm_inv hxc).fderiv

/-- Finite `N`-term logarithmic potential `f_N(x) = ∑_{i < N} a_i log(‖x - p_i‖⁻¹)`. -/
def logPotentialPartial (a : ℕ → ℝ) (p : ℕ → EuclideanSpace ℝ (Fin 2)) (N : ℕ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ i ∈ Finset.range N, a i * Real.log (‖x - p i‖⁻¹)

/-- Explicit finite-sum formula for `logPotentialPartial`. -/
theorem logPotentialPartial_def (a : ℕ → ℝ) (p : ℕ → EuclideanSpace ℝ (Fin 2)) (N : ℕ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    logPotentialPartial a p N x = ∑ i ∈ Finset.range N, a i * Real.log (‖x - p i‖⁻¹) := by
  rfl

@[simp, grind =]
theorem logPotentialPartial_zero (a : ℕ → ℝ) (p : ℕ → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    logPotentialPartial a p 0 x = 0 := by
  simp [logPotentialPartial_def]

/-- Step recurrence `f_{N+1}(x) = f_N(x) + a_N log(‖x - p_N‖⁻¹)`. -/
theorem logPotentialPartial_succ (a : ℕ → ℝ) (p : ℕ → EuclideanSpace ℝ (Fin 2)) (N : ℕ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    logPotentialPartial a p (N + 1) x =
      logPotentialPartial a p N x + a N * Real.log (‖x - p N‖⁻¹) := by
  rw [logPotentialPartial_def, logPotentialPartial_def, Finset.sum_range_succ]

/-- Fréchet derivative sum `df_N(x) = ∑_{i < N} a_i • logNormInvFDeriv (p_i) x` of
`logPotentialPartial a p N`. -/
def logPotentialPartialFDeriv (a : ℕ → ℝ) (p : ℕ → EuclideanSpace ℝ (Fin 2)) (N : ℕ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  ∑ i ∈ Finset.range N, a i • logNormInvFDeriv (p i) x

/-- Explicit finite-sum formula for `logPotentialPartialFDeriv`. -/
theorem logPotentialPartialFDeriv_def (a : ℕ → ℝ) (p : ℕ → EuclideanSpace ℝ (Fin 2)) (N : ℕ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    logPotentialPartialFDeriv a p N x = ∑ i ∈ Finset.range N, a i • logNormInvFDeriv (p i) x := by
  rfl

/-- Exact Fréchet derivative of `logPotentialPartial a p N` away from the puncture finset `P^N`. -/
theorem hasFDerivAt_logPotentialPartial (a : ℕ → ℝ) (p : ℕ → EuclideanSpace ℝ (Fin 2)) (N : ℕ)
    {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∉ ((Finset.range N).image p : Set (EuclideanSpace ℝ (Fin 2)))) :
    HasFDerivAt (logPotentialPartial a p N) (logPotentialPartialFDeriv a p N x) x := by
  have heq : logPotentialPartial a p N =
      fun y ↦ ∑ i ∈ Finset.range N, a i * Real.log (‖y - p i‖⁻¹) :=
    funext (logPotentialPartial_def a p N)
  rw [heq, logPotentialPartialFDeriv_def]
  refine HasFDerivAt.fun_sum fun i hi ↦ ?_
  have hne : x ≠ p i := fun hxeq ↦
    hx (Finset.mem_coe.2 (Finset.mem_image.2 ⟨i, hi, hxeq.symm⟩))
  convert (hasFDerivAt_log_norm_inv hne).const_smul (a i) using 1

/-- `fderiv` formula for `logPotentialPartial a p N` away from `P^N`. -/
theorem fderiv_logPotentialPartial (a : ℕ → ℝ) (p : ℕ → EuclideanSpace ℝ (Fin 2)) (N : ℕ)
    {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∉ ((Finset.range N).image p : Set (EuclideanSpace ℝ (Fin 2)))) :
    fderiv ℝ (logPotentialPartial a p N) x = logPotentialPartialFDeriv a p N x :=
  (hasFDerivAt_logPotentialPartial a p N hx).fderiv

/-- Operator-norm bound `‖fderiv ℝ (logPotentialPartial a p N) x‖ ≤ ∑_{i < N} |a_i| ‖x - p_i‖⁻¹`
away from `P^N`. -/
theorem norm_fderiv_logPotentialPartial_le (a : ℕ → ℝ) (p : ℕ → EuclideanSpace ℝ (Fin 2)) (N : ℕ)
    {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∉ ((Finset.range N).image p : Set (EuclideanSpace ℝ (Fin 2)))) :
    ‖fderiv ℝ (logPotentialPartial a p N) x‖ ≤
      ∑ i ∈ Finset.range N, |a i| * ‖x - p i‖⁻¹ := by
  rw [fderiv_logPotentialPartial a p N hx, logPotentialPartialFDeriv_def]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  have hne : x ≠ p i := fun hxeq ↦
    hx (Finset.mem_coe.2 (Finset.mem_image.2 ⟨i, hi, hxeq.symm⟩))
  rw [norm_smul, Real.norm_eq_abs, norm_logNormInvFDeriv hne]

/-- Infinite logarithmic potential `f(x) = ∑'_{i : ℕ} a_i log(‖x - p_i‖⁻¹)`. -/
def logPotential (a : ℕ → ℝ) (p : ℕ → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑' i : ℕ, a i * Real.log (‖x - p i‖⁻¹)

/-- Explicit `tsum` formula for `logPotential`. -/
theorem logPotential_def (a : ℕ → ℝ) (p : ℕ → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    logPotential a p x = ∑' i : ℕ, a i * Real.log (‖x - p i‖⁻¹) := by
  rfl

/-- Whenever the logarithmic series at `x` is summable, `logPotentialPartial a p N x` converges to
`logPotential a p x` as `N → ∞`. -/
theorem tendsto_logPotentialPartial_of_summable {a : ℕ → ℝ}
    {p : ℕ → EuclideanSpace ℝ (Fin 2)} {x : EuclideanSpace ℝ (Fin 2)}
    (hs : Summable fun i : ℕ ↦ a i * Real.log (‖x - p i‖⁻¹)) :
    Filter.Tendsto (fun N ↦ logPotentialPartial a p N x) Filter.atTop
      (𝓝 (logPotential a p x)) := by
  simpa [logPotentialPartial_def, logPotential_def] using hs.hasSum.tendsto_sum_nat

/-- Infinite Fréchet derivative series `df(x) = ∑'_{i : ℕ} a_i • logNormInvFDeriv (p_i) x` of
`logPotential a p`. -/
def logPotentialFDeriv (a : ℕ → ℝ) (p : ℕ → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  ∑' i : ℕ, a i • logNormInvFDeriv (p i) x

/-- Explicit `tsum` formula for `logPotentialFDeriv`. -/
theorem logPotentialFDeriv_def (a : ℕ → ℝ) (p : ℕ → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    logPotentialFDeriv a p x = ∑' i : ℕ, a i • logNormInvFDeriv (p i) x := by
  rfl

/-- Whenever the operator-valued derivative series at `x` is summable,
`logPotentialPartialFDeriv a p N x` converges to `logPotentialFDeriv a p x` in operator norm. -/
theorem tendsto_logPotentialPartialFDeriv_of_summable {a : ℕ → ℝ}
    {p : ℕ → EuclideanSpace ℝ (Fin 2)} {x : EuclideanSpace ℝ (Fin 2)}
    (hs : Summable fun i : ℕ ↦ a i • logNormInvFDeriv (p i) x) :
    Filter.Tendsto (fun N ↦ logPotentialPartialFDeriv a p N x) Filter.atTop
      (𝓝 (logPotentialFDeriv a p x)) := by
  simpa [logPotentialPartialFDeriv_def, logPotentialFDeriv_def] using hs.hasSum.tendsto_sum_nat

/-- Finite-pole approximate map `u^N = sinCosLogMap (logPotentialPartial a p N)`. -/
def prescribedSingularityApprox (a : ℕ → ℝ) (p : ℕ → EuclideanSpace ℝ (Fin 2)) (N : ℕ) :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  sinCosLogMap (logPotentialPartial a p N)

/-- Unfolding formula for `prescribedSingularityApprox`. -/
theorem prescribedSingularityApprox_def (a : ℕ → ℝ) (p : ℕ → EuclideanSpace ℝ (Fin 2))
    (N : ℕ) :
    prescribedSingularityApprox a p N = sinCosLogMap (logPotentialPartial a p N) := by
  rfl

/-- Pointwise evaluation of `prescribedSingularityApprox` via `sinCosLogMap`. -/
theorem prescribedSingularityApprox_apply (a : ℕ → ℝ) (p : ℕ → EuclideanSpace ℝ (Fin 2))
    (N : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    prescribedSingularityApprox a p N x = sinCosLogMap (logPotentialPartial a p N) x := by
  rfl

@[simp, grind =]
theorem prescribedSingularityApprox_apply_zero (a : ℕ → ℝ)
    (p : ℕ → EuclideanSpace ℝ (Fin 2)) (N : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    prescribedSingularityApprox a p N x 0 =
      Real.sin (Real.log (logPotentialPartial a p N x)) := by
  rfl

@[simp, grind =]
theorem prescribedSingularityApprox_apply_one (a : ℕ → ℝ)
    (p : ℕ → EuclideanSpace ℝ (Fin 2)) (N : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    prescribedSingularityApprox a p N x 1 =
      Real.cos (Real.log (logPotentialPartial a p N x)) := by
  rfl

@[simp, grind =]
theorem norm_prescribedSingularityApprox (a : ℕ → ℝ) (p : ℕ → EuclideanSpace ℝ (Fin 2))
    (N : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖prescribedSingularityApprox a p N x‖ = 1 :=
  norm_sinCosLogMap _ x

/-- Candidate Fréchet derivative `Du^N` of `prescribedSingularityApprox a p N`. -/
def prescribedSingularityApproxFDeriv (a : ℕ → ℝ) (p : ℕ → EuclideanSpace ℝ (Fin 2)) (N : ℕ) :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  sinCosLogFDeriv (logPotentialPartial a p N) (logPotentialPartialFDeriv a p N)

/-- Unfolding formula for `prescribedSingularityApproxFDeriv`. -/
theorem prescribedSingularityApproxFDeriv_def (a : ℕ → ℝ) (p : ℕ → EuclideanSpace ℝ (Fin 2))
    (N : ℕ) :
    prescribedSingularityApproxFDeriv a p N =
      sinCosLogFDeriv (logPotentialPartial a p N) (logPotentialPartialFDeriv a p N) := by
  rfl

@[simp, grind =]
theorem prescribedSingularityApproxFDeriv_apply (a : ℕ → ℝ)
    (p : ℕ → EuclideanSpace ℝ (Fin 2)) (N : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    prescribedSingularityApproxFDeriv a p N x =
      sinCosLogFDeriv (logPotentialPartial a p N) (logPotentialPartialFDeriv a p N) x := by
  rfl

/-- Prescribed-singularity candidate map `u = sinCosLogMap (logPotential a p)`. -/
def prescribedSingularitySol (a : ℕ → ℝ) (p : ℕ → EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  sinCosLogMap (logPotential a p)

/-- Unfolding formula for `prescribedSingularitySol`. -/
theorem prescribedSingularitySol_def (a : ℕ → ℝ) (p : ℕ → EuclideanSpace ℝ (Fin 2)) :
    prescribedSingularitySol a p = sinCosLogMap (logPotential a p) := by
  rfl

/-- Pointwise evaluation of `prescribedSingularitySol` via `sinCosLogMap`. -/
theorem prescribedSingularitySol_apply (a : ℕ → ℝ) (p : ℕ → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    prescribedSingularitySol a p x = sinCosLogMap (logPotential a p) x := by
  rfl

@[simp, grind =]
theorem prescribedSingularitySol_apply_zero (a : ℕ → ℝ)
    (p : ℕ → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    prescribedSingularitySol a p x 0 = Real.sin (Real.log (logPotential a p x)) := by
  rfl

@[simp, grind =]
theorem prescribedSingularitySol_apply_one (a : ℕ → ℝ)
    (p : ℕ → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    prescribedSingularitySol a p x 1 = Real.cos (Real.log (logPotential a p x)) := by
  rfl

@[simp, grind =]
theorem norm_prescribedSingularitySol (a : ℕ → ℝ) (p : ℕ → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    ‖prescribedSingularitySol a p x‖ = 1 :=
  norm_sinCosLogMap _ x

/-- Candidate weak Fréchet derivative `Du` of `prescribedSingularitySol a p`. -/
def prescribedSingularityFDeriv (a : ℕ → ℝ) (p : ℕ → EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  sinCosLogFDeriv (logPotential a p) (logPotentialFDeriv a p)

/-- Unfolding formula for `prescribedSingularityFDeriv`. -/
theorem prescribedSingularityFDeriv_def (a : ℕ → ℝ) (p : ℕ → EuclideanSpace ℝ (Fin 2)) :
    prescribedSingularityFDeriv a p =
      sinCosLogFDeriv (logPotential a p) (logPotentialFDeriv a p) := by
  rfl

@[simp, grind =]
theorem prescribedSingularityFDeriv_apply (a : ℕ → ℝ)
    (p : ℕ → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    prescribedSingularityFDeriv a p x =
      sinCosLogFDeriv (logPotential a p) (logPotentialFDeriv a p) x := by
  rfl

/-! ### Classical derivatives, Hilbert–Schmidt gradient identity, and Laplacian PDE -/

/-- Chain rule for `sinCosLogMap f` at any point where `f` is differentiable and nonzero. -/
theorem hasFDerivAt_sinCosLogMap {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hf : DifferentiableAt ℝ f x) (hfx : f x ≠ 0) :
    HasFDerivAt (sinCosLogMap f) (sinCosLogFDeriv f (fderiv ℝ f) x) x := by
  have hlog : HasFDerivAt (Real.log ∘ f) ((f x)⁻¹ • fderiv ℝ f x) x :=
    (Real.hasDerivAt_log hfx).comp_hasFDerivAt x hf.hasFDerivAt
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp 2]
  simp_rw [hasFDerivWithinAt_univ]
  rw [Fin.forall_fin_two]
  refine ⟨?_, ?_⟩
  · refine ((Real.hasDerivAt_sin (Real.log (f x))).comp_hasFDerivAt x hlog).congr_fderiv ?_
    ext v
    rw [smul_apply, smul_apply, ContinuousLinearMap.comp_apply, PiLp.proj_apply,
      sinCosLogFDeriv_apply]
    simp only [PiLp.smul_apply, Matrix.cons_val_zero, smul_eq_mul]
    ring
  · refine ((Real.hasDerivAt_cos (Real.log (f x))).comp_hasFDerivAt x hlog).congr_fderiv ?_
    ext v
    rw [smul_apply, smul_apply, ContinuousLinearMap.comp_apply, PiLp.proj_apply,
      sinCosLogFDeriv_apply]
    simp only [PiLp.smul_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul]
    ring

/-- Fréchet derivative of `sinCosLogMap f` at a point where `f` is differentiable and nonzero. -/
theorem fderiv_sinCosLogMap {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hf : DifferentiableAt ℝ f x) (hfx : f x ≠ 0) :
    fderiv ℝ (sinCosLogMap f) x = sinCosLogFDeriv f (fderiv ℝ f) x :=
  (hasFDerivAt_sinCosLogMap hf hfx).fderiv

/-- Squared Hilbert–Schmidt norm of the Fréchet derivative of `sinCosLogMap f`:
`‖D(sinCosLogMap f) x‖_HS² = (f x)⁻¹ ^ 2 * ‖∇f x‖²`. -/
theorem sq_hilbertSchmidtNorm_fderiv_sinCosLogMap {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hf : DifferentiableAt ℝ f x) (hfx : f x ≠ 0) :
    (fderiv ℝ (sinCosLogMap f) x).hilbertSchmidtNorm ^ 2 = (f x)⁻¹ ^ 2 * ‖∇ f x‖ ^ 2 := by
  rw [fderiv_sinCosLogMap hf hfx, sq_hilbertSchmidtNorm_sinCosLogFDeriv]
  have hgrad : ‖fderiv ℝ f x‖ = ‖∇ f x‖ := by
    simpa [toDual_gradient] using (toDual ℝ (EuclideanSpace ℝ (Fin 2))).norm_map (∇ f x)
  rw [hgrad]

/-- `C^n` regularity of `sinCosLogMap f` at any point where `f` is `C^n` and nonzero. -/
theorem contDiffAt_sinCosLogMap {n : WithTop ℕ∞} {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hf : ContDiffAt ℝ n f x) (hfx : f x ≠ 0) :
    ContDiffAt ℝ n (sinCosLogMap f) x := by
  have hlog : ContDiffAt ℝ n (fun y ↦ Real.log (f y)) x :=
    (Real.contDiffAt_log.2 hfx).comp x hf
  rw [contDiffAt_piLp 2]
  intro i
  fin_cases i
  · exact Real.contDiff_sin.contDiffAt.comp x hlog
  · exact Real.contDiff_cos.contDiffAt.comp x hlog

/-- Classical PDE identity for `sinCosLogMap f`: if `f` is `C²` at `x`, `f x ≠ 0`, and `Δ f x = 0`,
then `sinCosLogMap f` solves Frehse's elliptic system
`Δ (sinCosLogMap f) x = frehseNonlinearity (sinCosLogMap f x) (fderiv ℝ (sinCosLogMap f) x)`. -/
theorem laplacian_sinCosLogMap_of_laplacian_eq_zero {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hf : ContDiffAt ℝ 2 f x) (hfx : f x ≠ 0)
    (hΔf : Δ f x = 0) :
    Δ (sinCosLogMap f) x =
      frehseNonlinearity (sinCosLogMap f x) (fderiv ℝ (sinCosLogMap f) x) := by
  have hfd : DifferentiableAt ℝ f x := hf.differentiableAt (by norm_num)
  have hu_c2 : ContDiffAt ℝ 2 (sinCosLogMap f) x := contDiffAt_sinCosLogMap hf hfx
  have hlog_c2 : ContDiffAt ℝ 2 (Real.log ∘ f) x := (Real.contDiffAt_log.2 hfx).comp x hf
  have hd2_log : deriv (deriv Real.log) (f x) = -((f x)⁻¹ ^ 2) := by
    rw [Real.deriv_log', deriv_inv, inv_pow]
  have hΔlog : Δ (Real.log ∘ f) x = -((f x)⁻¹ ^ 2 * ‖∇ f x‖ ^ 2) := by
    rw [(Real.contDiffAt_log.2 hfx).laplacian_comp hf, hd2_log, Real.deriv_log, hΔf]
    ring
  have hgrad_log : ‖∇ (Real.log ∘ f) x‖ ^ 2 = (f x)⁻¹ ^ 2 * ‖∇ f x‖ ^ 2 := by
    have hfderiv_log : fderiv ℝ (Real.log ∘ f) x = (f x)⁻¹ • fderiv ℝ f x :=
      ((Real.hasDerivAt_log hfx).comp_hasFDerivAt x hfd.hasFDerivAt).fderiv
    have hn1 : ‖fderiv ℝ (Real.log ∘ f) x‖ = ‖∇ (Real.log ∘ f) x‖ := by
      simpa [toDual_gradient] using
        (toDual ℝ (EuclideanSpace ℝ (Fin 2))).norm_map (∇ (Real.log ∘ f) x)
    have hn2 : ‖fderiv ℝ f x‖ = ‖∇ f x‖ := by
      simpa [toDual_gradient] using (toDual ℝ (EuclideanSpace ℝ (Fin 2))).norm_map (∇ f x)
    rw [← hn1, ← hn2, hfderiv_log, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hhs : (fderiv ℝ (sinCosLogMap f) x).hilbertSchmidtNorm ^ 2 =
      (f x)⁻¹ ^ 2 * ‖∇ f x‖ ^ 2 :=
    sq_hilbertSchmidtNorm_fderiv_sinCosLogMap hfd hfx
  have hd2_sin (t : ℝ) : deriv (deriv Real.sin) t = -Real.sin t := by
    rw [Real.deriv_sin, Real.deriv_cos]
  have hd2_cos (t : ℝ) : deriv (deriv Real.cos) t = -Real.cos t := by
    have hdcos : deriv Real.cos = -Real.sin := funext fun _ ↦ Real.deriv_cos
    rw [hdcos, deriv.neg, Real.deriv_sin]
  have hproj (i : Fin 2) : (Δ (sinCosLogMap f) x) i = Δ (fun y ↦ sinCosLogMap f y i) x := by
    simpa only [PiLp.proj_apply, Function.comp_def] using
      (hu_c2.laplacian_CLM_comp_left (l := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) i)).symm
  ext i
  revert i
  rw [Fin.forall_fin_two]
  refine ⟨?_, ?_⟩
  · rw [hproj 0]
    have hcomp0 : (fun y ↦ sinCosLogMap f y 0) = Real.sin ∘ (Real.log ∘ f) :=
      funext (sinCosLogMap_apply_zero f)
    rw [hcomp0, Real.contDiff_sin.contDiffAt.laplacian_comp hlog_c2, hd2_sin, Real.deriv_sin,
      hgrad_log, hΔlog, frehseNonlinearity_apply_zero, norm_sinCosLogMap, hhs]
    simp only [Function.comp_apply, sinCosLogMap_apply_zero, sinCosLogMap_apply_one]
    ring
  · rw [hproj 1]
    have hcomp1 : (fun y ↦ sinCosLogMap f y 1) = Real.cos ∘ (Real.log ∘ f) :=
      funext (sinCosLogMap_apply_one f)
    rw [hcomp1, Real.contDiff_cos.contDiffAt.laplacian_comp hlog_c2, hd2_cos, Real.deriv_cos,
      hgrad_log, hΔlog, frehseNonlinearity_apply_one, norm_sinCosLogMap, hhs]
    simp only [Function.comp_apply, sinCosLogMap_apply_zero, sinCosLogMap_apply_one]
    ring

/-! ### Classical punctured-ball properties of `logPotentialPartial`, `u^N`, and `frehseMap` -/

/-- Twice `e⁻¹` is strictly less than `1`. -/
theorem two_mul_exp_neg_one_lt_one : 2 * Real.exp (-1) < 1 := by
  have he : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hpos : 0 < Real.exp 1 := Real.exp_pos 1
  rw [Real.exp_neg]
  exact (mul_lt_iff_lt_one_right hpos).mp (by field_simp [hpos.ne']; linarith)

/-- Any radius `r < e⁻¹` satisfies the diameter condition `2 * r < 1`. -/
theorem two_mul_lt_one_of_lt_exp_neg_one {r : ℝ} (hr : r < Real.exp (-1)) : 2 * r < 1 :=
  (mul_lt_mul_of_pos_left hr two_pos).trans two_mul_exp_neg_one_lt_one

private lemma log_inv_two_mul_lt_log_inv_norm_sub {p : ℕ → EuclideanSpace ℝ (Fin 2)}
    {N j : ℕ} {r : ℝ} {x : EuclideanSpace ℝ (Fin 2)} (hj : j < N)
    (hp : ∀ k < N, p k ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r)
    (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r \
      ((Finset.range N).image p : Set (EuclideanSpace ℝ (Fin 2)))) :
    Real.log ((2 * r)⁻¹) < Real.log (‖x - p j‖⁻¹) := by
  have hxr : ‖x‖ < r := by simpa using hx.1
  have hpjr : ‖p j‖ < r := by simpa using hp j hj
  have hne : x ≠ p j := fun hxeq ↦
    hx.2 (Finset.mem_coe.2 (Finset.mem_image.2 ⟨j, Finset.mem_range.2 hj, hxeq.symm⟩))
  have hpos : 0 < ‖x - p j‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hlt : ‖x - p j‖ < 2 * r := by
    calc ‖x - p j‖ ≤ ‖x‖ + ‖p j‖ := norm_sub_le x (p j)
      _ < r + r := add_lt_add hxr hpjr
      _ = 2 * r := by ring
  exact Real.log_lt_log (inv_pos.2 (hpos.trans hlt)) (inv_strictAnti₀ hpos hlt)

/-- Single-pole lower bound `a_i * log((2 r)⁻¹) ≤ logPotentialPartial a p N x` on the punctured
ball `B(0, r) \ P^N` whenever `2 * r < 1`, `a_j ≥ 0`, and `p_j ∈ B(0, r)` for all `j < N`. -/
theorem mul_log_inv_two_mul_le_logPotentialPartial {a : ℕ → ℝ}
    {p : ℕ → EuclideanSpace ℝ (Fin 2)} {N i : ℕ} {r : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hi : i < N) (hr : 2 * r < 1) (ha : ∀ j < N, 0 ≤ a j)
    (hp : ∀ j < N, p j ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r)
    (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r \
      ((Finset.range N).image p : Set (EuclideanSpace ℝ (Fin 2)))) :
    a i * Real.log ((2 * r)⁻¹) ≤ logPotentialPartial a p N x := by
  have hr0 : 0 < r := (norm_nonneg x).trans_lt (by simpa using hx.1)
  have hlog2r_pos : 0 < Real.log ((2 * r)⁻¹) :=
    Real.log_pos ((one_lt_inv₀ (by positivity)).2 hr)
  rw [logPotentialPartial_def]
  have hterm : a i * Real.log ((2 * r)⁻¹) ≤ a i * Real.log (‖x - p i‖⁻¹) :=
    mul_le_mul_of_nonneg_left
      (log_inv_two_mul_lt_log_inv_norm_sub hi hp hx).le (ha i hi)
  refine hterm.trans
    (Finset.single_le_sum (f := fun j ↦ a j * Real.log (‖x - p j‖⁻¹))
      (fun j hj ↦ ?_) (Finset.mem_range.2 hi))
  have hjN : j < N := Finset.mem_range.1 hj
  exact mul_nonneg (ha j hjN)
    (hlog2r_pos.trans (log_inv_two_mul_lt_log_inv_norm_sub hjN hp hx)).le

/-- Strict positivity `0 < logPotentialPartial a p N x` on the punctured ball `B(0, r) \ P^N`
for `0 < N`, `2 * r < 1`, positive weights `a_i > 0`, and poles `p_i ∈ B(0, r)`. -/
theorem logPotentialPartial_pos {a : ℕ → ℝ} {p : ℕ → EuclideanSpace ℝ (Fin 2)} {N : ℕ}
    {r : ℝ} {x : EuclideanSpace ℝ (Fin 2)} (hN : 0 < N) (hr : 2 * r < 1)
    (ha : ∀ i < N, 0 < a i)
    (hp : ∀ i < N, p i ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r)
    (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r \
      ((Finset.range N).image p : Set (EuclideanSpace ℝ (Fin 2)))) :
    0 < logPotentialPartial a p N x := by
  have hr0 : 0 < r := (norm_nonneg x).trans_lt (by simpa using hx.1)
  have hlog2r_pos : 0 < Real.log ((2 * r)⁻¹) :=
    Real.log_pos ((one_lt_inv₀ (by positivity)).2 hr)
  exact (mul_pos (ha 0 hN) hlog2r_pos).trans_le
    (mul_log_inv_two_mul_le_logPotentialPartial hN hr (fun j hj ↦ (ha j hj).le) hp hx)

/-- Smoothness (`C^n` for every `n : WithTop ℕ∞`, in particular `C^∞`) of
`logPotentialPartial a p N` away from the puncture finset `(Finset.range N).image p`. -/
theorem contDiffAt_logPotentialPartial {n : WithTop ℕ∞} (a : ℕ → ℝ)
    (p : ℕ → EuclideanSpace ℝ (Fin 2)) (N : ℕ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∉ ((Finset.range N).image p : Set (EuclideanSpace ℝ (Fin 2)))) :
    ContDiffAt ℝ n (logPotentialPartial a p N) x := by
  have heq : logPotentialPartial a p N =
      fun y ↦ ∑ i ∈ Finset.range N, a i * Real.log (‖y - p i‖⁻¹) :=
    funext (logPotentialPartial_def a p N)
  rw [heq]
  refine ContDiffAt.sum fun i hi ↦ contDiffAt_const.mul ?_
  have hne : x ≠ p i := fun hxeq ↦
    hx (Finset.mem_coe.2 (Finset.mem_image.2 ⟨i, hi, hxeq.symm⟩))
  have hsq_ne : ‖x - p i‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 hne))
  have hsq_smooth : ContDiffAt ℝ n (fun y ↦ ‖y - p i‖ ^ 2) x :=
    ((contDiff_id.sub contDiff_const).norm_sq ℝ).contDiffAt
  have hhalf : ContDiffAt ℝ n (fun y ↦ -(2⁻¹ * Real.log (‖y - p i‖ ^ 2))) x :=
    (contDiffAt_const.mul ((Real.contDiffAt_log.2 hsq_ne).comp x hsq_smooth)).neg
  refine hhalf.congr_of_eventuallyEq ?_
  filter_upwards [eventually_ne_nhds hne] with y hy
  simp only [Real.log_inv, Real.log_pow, Nat.cast_ofNat]
  ring

/-- Pointwise harmonicity of `logPotentialPartial a p N` away from the puncture finset
`(Finset.range N).image p`. -/
theorem harmonicAt_logPotentialPartial (a : ℕ → ℝ) (p : ℕ → EuclideanSpace ℝ (Fin 2))
    (N : ℕ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∉ ((Finset.range N).image p : Set (EuclideanSpace ℝ (Fin 2)))) :
    HarmonicAt (logPotentialPartial a p N) x := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  induction N with
  | zero =>
      have h0 : logPotentialPartial a p 0 = fun _ ↦ (0 : ℝ) :=
        funext (logPotentialPartial_zero a p)
      rw [h0]
      exact harmonicAt_const 0
  | succ m ih =>
      have hsub : x ∉ ((Finset.range m).image p : Set (EuclideanSpace ℝ (Fin 2))) := fun hm ↦
        hx (Finset.coe_subset.2
          (Finset.image_subset_image (Finset.range_mono (Nat.le_succ m))) hm)
      have hne : x ≠ p m := fun hxeq ↦
        hx (Finset.mem_coe.2
          (Finset.mem_image.2 ⟨m, Finset.mem_range.2 (Nat.lt_succ_self m), hxeq.symm⟩))
      have hterm : HarmonicAt (fun y ↦ a m * Real.log (‖y - p m‖⁻¹)) x := by
        have h1 := ((harmonicAt_log_norm_sub_of_finrank_eq_two hfin hne).const_smul (c := a m)).neg
        convert h1 using 1
        ext y
        simp [Real.log_inv]
      have hsucc : logPotentialPartial a p (m + 1) =
          logPotentialPartial a p m + fun y ↦ a m * Real.log (‖y - p m‖⁻¹) :=
        funext (logPotentialPartial_succ a p m)
      rw [hsucc]
      exact (ih hsub).add hterm

/-- `logPotentialPartial a p N` is harmonic on the punctured ball `B(0, r) \ P^N`. -/
theorem harmonicOnNhd_logPotentialPartial (a : ℕ → ℝ) (p : ℕ → EuclideanSpace ℝ (Fin 2))
    (N : ℕ) (r : ℝ) :
    HarmonicOnNhd (logPotentialPartial a p N)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r \
        ((Finset.range N).image p : Set (EuclideanSpace ℝ (Fin 2)))) :=
  fun _ hx ↦ harmonicAt_logPotentialPartial a p N hx.2

/-- Smoothness (`C^∞`) of the finite-pole approximation `prescribedSingularityApprox a p N` on
the punctured ball `B(0, r) \ P^N`. -/
theorem contDiffOn_prescribedSingularityApprox {a : ℕ → ℝ}
    {p : ℕ → EuclideanSpace ℝ (Fin 2)} {N : ℕ} {r : ℝ} (hN : 0 < N) (hr : 2 * r < 1)
    (ha : ∀ i < N, 0 < a i)
    (hp : ∀ i < N, p i ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r) :
    ContDiffOn ℝ ∞ (prescribedSingularityApprox a p N)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r \
        ((Finset.range N).image p : Set (EuclideanSpace ℝ (Fin 2)))) := by
  intro x hx
  have hf_smooth : ContDiffAt ℝ ∞ (logPotentialPartial a p N) x :=
    contDiffAt_logPotentialPartial a p N hx.2
  have hf_ne : logPotentialPartial a p N x ≠ 0 :=
    (logPotentialPartial_pos hN hr ha hp hx).ne'
  exact (contDiffAt_sinCosLogMap hf_smooth hf_ne).contDiffWithinAt

/-- Pointwise Fréchet derivative of `prescribedSingularityApprox a p N` on the punctured ball
`B(0, r) \ P^N`. -/
theorem hasFDerivAt_prescribedSingularityApprox {a : ℕ → ℝ}
    {p : ℕ → EuclideanSpace ℝ (Fin 2)} {N : ℕ} {r : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hN : 0 < N) (hr : 2 * r < 1) (ha : ∀ i < N, 0 < a i)
    (hp : ∀ i < N, p i ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r)
    (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r \
      ((Finset.range N).image p : Set (EuclideanSpace ℝ (Fin 2)))) :
    HasFDerivAt (prescribedSingularityApprox a p N)
      (prescribedSingularityApproxFDeriv a p N x) x := by
  have hf_diff : DifferentiableAt ℝ (logPotentialPartial a p N) x :=
    (harmonicAt_logPotentialPartial a p N hx.2).1.differentiableAt (by norm_num)
  have hf_ne : logPotentialPartial a p N x ≠ 0 :=
    (logPotentialPartial_pos hN hr ha hp hx).ne'
  rw [prescribedSingularityApprox_def, prescribedSingularityApproxFDeriv_apply,
    sinCosLogFDeriv_congr (fderiv_logPotentialPartial a p N hx.2).symm]
  exact hasFDerivAt_sinCosLogMap hf_diff hf_ne

/-- Formula for `fderiv ℝ (prescribedSingularityApprox a p N) x` on the punctured ball
`B(0, r) \ P^N`. -/
theorem fderiv_prescribedSingularityApprox {a : ℕ → ℝ}
    {p : ℕ → EuclideanSpace ℝ (Fin 2)} {N : ℕ} {r : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hN : 0 < N) (hr : 2 * r < 1) (ha : ∀ i < N, 0 < a i)
    (hp : ∀ i < N, p i ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r)
    (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r \
      ((Finset.range N).image p : Set (EuclideanSpace ℝ (Fin 2)))) :
    fderiv ℝ (prescribedSingularityApprox a p N) x =
      prescribedSingularityApproxFDeriv a p N x :=
  (hasFDerivAt_prescribedSingularityApprox hN hr ha hp hx).fderiv

/-- Squared Hilbert–Schmidt norm of `fderiv ℝ (prescribedSingularityApprox a p N) x` on the
punctured ball `B(0, r) \ P^N`. -/
theorem sq_hilbertSchmidtNorm_fderiv_prescribedSingularityApprox {a : ℕ → ℝ}
    {p : ℕ → EuclideanSpace ℝ (Fin 2)} {N : ℕ} {r : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hN : 0 < N) (hr : 2 * r < 1) (ha : ∀ i < N, 0 < a i)
    (hp : ∀ i < N, p i ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r)
    (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r \
      ((Finset.range N).image p : Set (EuclideanSpace ℝ (Fin 2)))) :
    (fderiv ℝ (prescribedSingularityApprox a p N) x).hilbertSchmidtNorm ^ 2 =
      (logPotentialPartial a p N x)⁻¹ ^ 2 * ‖∇ (logPotentialPartial a p N) x‖ ^ 2 := by
  have hf_diff : DifferentiableAt ℝ (logPotentialPartial a p N) x :=
    (harmonicAt_logPotentialPartial a p N hx.2).1.differentiableAt (by norm_num)
  have hf_ne : logPotentialPartial a p N x ≠ 0 :=
    (logPotentialPartial_pos hN hr ha hp hx).ne'
  exact sq_hilbertSchmidtNorm_fderiv_sinCosLogMap hf_diff hf_ne

/-- Pointwise upper bound on the squared Hilbert–Schmidt norm of
`fderiv ℝ (prescribedSingularityApprox a p N) x` in terms of `(logPotentialPartial a p N x)⁻¹ ^ 2`
and `(∑ i < N, a i * ‖x - p i‖⁻¹) ^ 2`. -/
theorem sq_hilbertSchmidtNorm_fderiv_prescribedSingularityApprox_le {a : ℕ → ℝ}
    {p : ℕ → EuclideanSpace ℝ (Fin 2)} {N : ℕ} {r : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hN : 0 < N) (hr : 2 * r < 1) (ha : ∀ i < N, 0 < a i)
    (hp : ∀ i < N, p i ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r)
    (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r \
      ((Finset.range N).image p : Set (EuclideanSpace ℝ (Fin 2)))) :
    (fderiv ℝ (prescribedSingularityApprox a p N) x).hilbertSchmidtNorm ^ 2 ≤
      (logPotentialPartial a p N x)⁻¹ ^ 2 *
        (∑ i ∈ Finset.range N, a i * ‖x - p i‖⁻¹) ^ 2 := by
  rw [sq_hilbertSchmidtNorm_fderiv_prescribedSingularityApprox hN hr ha hp hx]
  have hgrad : ‖∇ (logPotentialPartial a p N) x‖ = ‖fderiv ℝ (logPotentialPartial a p N) x‖ := by
    simpa [toDual_gradient] using
      ((toDual ℝ (EuclideanSpace ℝ (Fin 2))).norm_map (∇ (logPotentialPartial a p N) x)).symm
  rw [hgrad]
  have hle : ‖fderiv ℝ (logPotentialPartial a p N) x‖ ≤
      ∑ i ∈ Finset.range N, a i * ‖x - p i‖⁻¹ := by
    refine (norm_fderiv_logPotentialPartial_le a p N hx.2).trans_eq ?_
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [abs_of_pos (ha i (Finset.mem_range.1 hi))]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hle 2) (sq_nonneg _)

/-- Classical satisfaction of Frehse's elliptic system `Δ u^N = F(u^N, D u^N)` by
`prescribedSingularityApprox a p N` at every point of the punctured ball `B(0, r) \ P^N`. -/
theorem laplacian_prescribedSingularityApprox {a : ℕ → ℝ}
    {p : ℕ → EuclideanSpace ℝ (Fin 2)} {N : ℕ} {r : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hN : 0 < N) (hr : 2 * r < 1) (ha : ∀ i < N, 0 < a i)
    (hp : ∀ i < N, p i ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r)
    (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r \
      ((Finset.range N).image p : Set (EuclideanSpace ℝ (Fin 2)))) :
    Δ (prescribedSingularityApprox a p N) x =
      frehseNonlinearity (prescribedSingularityApprox a p N x)
        (fderiv ℝ (prescribedSingularityApprox a p N) x) := by
  have hharm := harmonicAt_logPotentialPartial a p N hx.2
  have hf_ne : logPotentialPartial a p N x ≠ 0 :=
    (logPotentialPartial_pos hN hr ha hp hx).ne'
  exact laplacian_sinCosLogMap_of_laplacian_eq_zero hharm.1 hf_ne hharm.2.eq_of_nhds

/-! ### Specialization to Frehse's `N = 1, p = 0, a = 1` map on `B(0, e⁻¹) \ {0}` -/

@[simp, grind =]
theorem logPotentialPartial_one_zero (x : EuclideanSpace ℝ (Fin 2)) :
    logPotentialPartial (fun _ ↦ 1) (fun _ ↦ 0) 1 x = Real.log (‖x‖⁻¹) := by
  simp [logPotentialPartial_def]

/-- Frehse's map `frehseMap` is the `N = 1`, `a ≡ 1`, `p ≡ 0` case of
`prescribedSingularityApprox`. -/
theorem prescribedSingularityApprox_one_zero :
    prescribedSingularityApprox (fun _ ↦ 1) (fun _ ↦ 0) 1 = frehseMap := by
  funext x
  rw [prescribedSingularityApprox_def, frehseMap_def]
  congr 1
  ext y
  exact logPotentialPartial_one_zero y

/-- Frehse's map `frehseMap` is smooth (`C^∞`) on the punctured ball `B(0, e⁻¹) \ {0}`. -/
theorem contDiffOn_frehseMap :
    ContDiffOn ℝ ∞ frehseMap
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (Real.exp (-1)) \ {0}) := by
  have himg : (((Finset.range 1).image
      (fun _ : ℕ ↦ (0 : EuclideanSpace ℝ (Fin 2))) : Finset _) :
      Set (EuclideanSpace ℝ (Fin 2))) = {0} := by simp
  rw [← prescribedSingularityApprox_one_zero, ← himg]
  exact contDiffOn_prescribedSingularityApprox Nat.one_pos two_mul_exp_neg_one_lt_one
    (fun _ _ ↦ zero_lt_one) (fun _ _ ↦ Metric.mem_ball_self (Real.exp_pos (-1)))

/-- Frehse's map `frehseMap` solves `Δ u = F(u, D u)` classically at every point of the punctured
ball `B(0, e⁻¹) \ {0}`. -/
theorem laplacian_frehseMap {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (Real.exp (-1)) \ {0}) :
    Δ frehseMap x = frehseNonlinearity (frehseMap x) (fderiv ℝ frehseMap x) := by
  have himg : (((Finset.range 1).image
      (fun _ : ℕ ↦ (0 : EuclideanSpace ℝ (Fin 2))) : Finset _) :
      Set (EuclideanSpace ℝ (Fin 2))) = {0} := by simp
  rw [← prescribedSingularityApprox_one_zero]
  exact laplacian_prescribedSingularityApprox Nat.one_pos two_mul_exp_neg_one_lt_one
    (fun _ _ ↦ zero_lt_one) (fun _ _ ↦ Metric.mem_ball_self (Real.exp_pos (-1)))
    (by rwa [himg])

end Papers.arxiv_2402_09224
