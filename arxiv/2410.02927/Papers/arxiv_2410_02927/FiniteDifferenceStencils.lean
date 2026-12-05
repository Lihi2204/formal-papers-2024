module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Víctor González-Tabernero, José Germán
   López-Salas, Manuel Jesús Castro-Díaz, José Antonio García-Rodríguez, "Boundary Treatment for
   High-Order IMEX Runge–Kutta Local Discontinuous Galerkin Schemes for Multidimensional
   Nonlinear Parabolic PDEs", arXiv:2410.02927, https://arxiv.org/abs/2410.02927, DOI:
   https://doi.org/10.1137/23m1612184. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.CentralDifference
public import PaperLib.NumericalAnalysis.FiniteDifference.CenteredExpansion.Taylor

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Boundary and Mixed-Derivative Finite-Difference Stencils for IMEX-LDG Boundary Treatment

This module formalizes the 1D and 2D finite-difference stencils used in the high-order IMEX
Runge--Kutta Local Discontinuous Galerkin (LDG) boundary treatment of V. González-Tabernero,
J. G. López-Salas, M. J. Castro-Díaz, and J. A. García-Rodríguez,
*Boundary Treatment for High-Order IMEX Runge--Kutta Local Discontinuous Galerkin Schemes for
Multidimensional Nonlinear Parabolic PDEs* (`arXiv:2410.02927`,
`main.tex`), covering:

1. **1D boundary and interior stencils** (`\label{remark:finiteDiff}`, Section 5.4 Footnote 1,
   `\label{sm:2d_4th}`): forward/backward first-derivative stencils `fdForward1`, `fdBackward1`
   ($\mathcal{O}(\Delta x)$ for $C^2$, affine-exact), forward/backward second-derivative boundary
   stencils `fdForward2`, `fdBackward2` ($\mathcal{O}(\Delta x)$ for $C^3$, quadratic-exact), and
   the centered second-derivative stencil `fdCentered2` (`evenCenteredDiff 1`,
   `truncatedArsinhLaplacian1D 1`, `CentralDifference.centralDiff2`; $\mathcal{O}(\Delta x^2)$ for
   $C^4$, cubic-exact).
2. **2D one-sided and mixed third-derivative stencils** (`\label{sm:2d_4th}`): 3-point one-sided
   stencils `fdOneSidedForwardY`, `fdOneSidedBackwardY`, `fdOneSidedForwardX`,
   `fdOneSidedBackwardX`, and south-boundary mixed stencils `fdMixedSouthInterior`,
   `fdMixedSWCorner`, `fdMixedSECorner`, with algebraic factorizations, exactness on bivariate
   polynomials of bidegree $\le (2, 2)$, $\mathcal{O}(h^2)$ convergence along $(c_x h, c_y h)$
   for $f_x \in C^4(\mathbb{R}^2)$ (or $u \in C^5$ with $f_x = \partial_x u$), and $o(h)$
   convergence for $f_x \in C^3(\mathbb{R}^2)$ plus a $C^3$ sharpness witness.
3. **Source erratum analysis and non-vacuity witnesses**: `fdMixedSWCornerUnrepaired` evaluates to
   $-3 / (\Delta x \, \Delta y) \ne 0$ on $f_x \equiv 1$, whereas `fdMixedSWCorner` annihilates
   constants and recovers $\partial_x \partial_y (x y^2) = 2 y$.

## Main declarations

* `fdForward1`, `fdBackward1`, `fdForward2`, `fdBackward2`,
  `fdCentered2`, `fdCentered2_eq_evenCenteredDiff`, `fdForward1_sub_deriv_isBigO`,
  `fdBackward1_sub_deriv_isBigO`, `fdForward2_sub_iteratedDeriv_two_isBigO`,
  `fdBackward2_sub_iteratedDeriv_two_isBigO`, `fdCentered2_sub_iteratedDeriv_two_isBigO`.
* `fdOneSidedForwardY`, `fdOneSidedBackwardY`,
  `fdOneSidedForwardX`, `fdOneSidedBackwardX`, `fdMixedSouthInterior`, `fdMixedSWCorner`,
  `fdMixedSECorner`, `fdMixedSWCornerUnrepaired`.
* `fdMixedSouthInterior_eq`, `fdMixedSWCorner_eq`,
  `fdMixedSECorner_eq`, `fdMixedSouthInterior_bivariate_poly_eq`,
  `fdMixedSWCorner_bivariate_poly_eq`, `fdMixedSECorner_bivariate_poly_eq`.
* `fdMixedSouthInterior_sub_mixedDeriv_isBigO`,
  `fdMixedSWCorner_sub_mixedDeriv_isBigO`, `fdMixedSECorner_sub_mixedDeriv_isBigO`,
  `fdMixedSWCornerUnrepaired_const_one`, `fdMixedSWCorner_witness_mul_sq`,
  `exists_contDiff_three_not_fdMixedSouthInterior_isBigO_sq`.

## Source correspondence

`main.tex` (`arXiv:2410.02927`):
* Remark 3.4 (`\label{remark:finiteDiff}`, lines 392--405): `fdForward2`, `fdBackward2`,
  `fdForward2_sub_iteratedDeriv_two_isBigO`, `fdBackward2_sub_iteratedDeriv_two_isBigO`.
* Section 5.4 Footnote 1 (line 777): `fdForward1`, `fdBackward1`, `fdForward1_sub_deriv_isBigO`,
  `fdBackward1_sub_deriv_isBigO`, `fdForward1_iteratedDeriv_sub_isBigO`,
  `fdForward2_iteratedDeriv_sub_isBigO`.
* Appendix C.4 (`\label{sm:2d_4th}`, lines 1263--1293): `fdCentered2`,
  `fdCentered2_eq_evenCenteredDiff`, `fdCentered2_sub_iteratedDeriv_two_isBigO`,
  `fdOneSidedForwardY`, `fdOneSidedBackwardY`, `fdOneSidedForwardX`, `fdOneSidedBackwardX`,
  `fdMixedSouthInterior`, `fdMixedSWCorner`, `fdMixedSECorner`, `fdMixedSWCornerUnrepaired`,
  `fdMixedSouthInterior_eq`, `fdMixedSWCorner_eq`, `fdMixedSECorner_eq`,
  `fdMixedSouthInterior_sub_mixedDeriv_isBigO`, `fdMixedSWCorner_sub_mixedDeriv_isBigO`,
  `fdMixedSECorner_sub_mixedDeriv_isBigO`, `fdMixedSWCornerUnrepaired_const_one`,
  `fdMixedSWCorner_witness_mul_sq`.

-/

@[expose] public section

open Filter NumericalAnalysis Set
open scoped Asymptotics Topology

namespace Papers.arxiv_2410_02927

/-! ### Private Asymptotic and Taylor Helpers -/

private lemma tendsto_add_mul_nhds (x c : ℝ) : Tendsto (fun h : ℝ ↦ x + c * h) (𝓝 0) (𝓝 x) := by
  have hc : Continuous (fun h : ℝ ↦ x + c * h) :=
    continuous_const.add (continuous_const.mul continuous_id)
  simpa using hc.tendsto 0

private lemma taylor_shift_isBigO {f : ℝ → ℝ} {N : ℕ} (hf : ContDiff ℝ (N + 1) f) (x c : ℝ) :
    (fun h : ℝ ↦ f (x + c * h) - ∑ r ∈ Finset.range (N + 1),
      ((r.factorial : ℝ)⁻¹ * iteratedDeriv r f x) * (c * h) ^ r)
      =O[𝓝 0] (fun h : ℝ ↦ h ^ (N + 1)) := by
  have htay_O : (fun y : ℝ ↦ f y - taylorWithinEval f N univ x y) =O[𝓝 x]
      (fun y : ℝ ↦ (y - x) ^ (N + 1)) := by
    refine ((taylor_isLittleO_univ hf).isBigO.add ((Asymptotics.isBigO_refl _ _).const_mul_left
      (((N + 1).factorial : ℝ)⁻¹ * iteratedDeriv (N + 1) f x))).congr_left fun y ↦ ?_
    rw [taylorWithinEval_succ, iteratedDerivWithin_univ, smul_eq_mul, Nat.factorial_succ]
    push_cast; ring
  have hpow : (fun h : ℝ ↦ (x + c * h - x) ^ (N + 1)) =O[𝓝 0] (fun h : ℝ ↦ h ^ (N + 1)) := by
    simpa [add_sub_cancel_left, mul_pow] using
      (Asymptotics.isBigO_refl (fun h : ℝ ↦ h ^ (N + 1)) (𝓝 0)).const_mul_left (c ^ (N + 1))
  refine ((htay_O.comp_tendsto (tendsto_add_mul_nhds x c)).trans hpow).congr_left fun _ ↦ ?_
  simp only [Function.comp_apply, taylor_within_apply]; congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [iteratedDerivWithin_univ, add_sub_cancel_left, smul_eq_mul]; ring

private lemma taylor_shift_isLittleO {f : ℝ → ℝ} {N : ℕ} (hf : ContDiff ℝ N f) (x c : ℝ) :
    (fun h : ℝ ↦ f (x + c * h) - ∑ r ∈ Finset.range (N + 1),
      ((r.factorial : ℝ)⁻¹ * iteratedDeriv r f x) * (c * h) ^ r)
      =o[𝓝 0] (fun h : ℝ ↦ h ^ N) := by
  have hpow : (fun h : ℝ ↦ (x + c * h - x) ^ N) =O[𝓝 0] (fun h : ℝ ↦ h ^ N) := by
    simpa [add_sub_cancel_left, mul_pow] using
      (Asymptotics.isBigO_refl (fun h : ℝ ↦ h ^ N) (𝓝 0)).const_mul_left (c ^ N)
  refine (((taylor_isLittleO_univ hf).comp_tendsto (tendsto_add_mul_nhds x c)).trans_isBigO
    hpow).congr_left fun _ ↦ ?_
  simp only [Function.comp_apply, taylor_within_apply]; congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [iteratedDerivWithin_univ, add_sub_cancel_left, smul_eq_mul]; ring

private lemma isBigO_div_pow {q num : ℝ → ℝ} {c L : ℝ} {k m : ℕ} (hkm : k ≤ m)
    (hq : ∀ h : ℝ, h ≠ 0 → q h - L = (num h - L * (c * h ^ k)) / (c * h ^ k))
    (hnum : (fun h : ℝ ↦ num h - L * (c * h ^ k)) =O[𝓝 0] (fun h : ℝ ↦ h ^ m)) :
    (fun h : ℝ ↦ q h - L) =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ (m - k)) := by
  have hmul := (Asymptotics.isBigO_refl (fun h : ℝ ↦ (c * h ^ k)⁻¹) (𝓝[≠] 0)).mul
    (hnum.mono nhdsWithin_le_nhds)
  refine (hmul.congr' ?_ ?_).trans ((Asymptotics.isBigO_refl _ _).const_mul_left c⁻¹)
  · filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0); rw [hq h hh, div_eq_inv_mul]
  · filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    rw [show h ^ m = h ^ k * h ^ (m - k) by rw [← pow_add, Nat.add_sub_cancel' hkm], mul_inv,
      mul_assoc, ← mul_assoc (h ^ k)⁻¹, inv_mul_cancel₀ (pow_ne_zero k hh), one_mul]

private lemma isLittleO_div_pow {q num : ℝ → ℝ} {c L : ℝ} {k m : ℕ} (hkm : k ≤ m)
    (hq : ∀ h : ℝ, h ≠ 0 → q h - L = (num h - L * (c * h ^ k)) / (c * h ^ k))
    (hnum : (fun h : ℝ ↦ num h - L * (c * h ^ k)) =o[𝓝 0] (fun h : ℝ ↦ h ^ m)) :
    (fun h : ℝ ↦ q h - L) =o[𝓝[≠] 0] (fun h : ℝ ↦ h ^ (m - k)) := by
  have hmul := (Asymptotics.isBigO_refl (fun h : ℝ ↦ (c * h ^ k)⁻¹) (𝓝[≠] 0)).mul_isLittleO
    (hnum.mono nhdsWithin_le_nhds)
  refine (hmul.congr' ?_ ?_).trans_isBigO ((Asymptotics.isBigO_refl _ _).const_mul_left c⁻¹)
  · filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0); rw [hq h hh, div_eq_inv_mul]
  · filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    rw [show h ^ m = h ^ k * h ^ (m - k) by rw [← pow_add, Nat.add_sub_cancel' hkm], mul_inv,
      mul_assoc, ← mul_assoc (h ^ k)⁻¹, inv_mul_cancel₀ (pow_ne_zero k hh), one_mul]

private lemma tendsto_neg_nhdsWithin_zero_ne : Tendsto (fun dx : ℝ ↦ -dx) (𝓝[≠] 0) (𝓝[≠] 0) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨by simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_iff.mpr <| Eventually.of_forall fun _ h ↦ neg_ne_zero.mpr h⟩

private lemma deriv_quadratic (A B C x : ℝ) :
    deriv (fun t : ℝ ↦ A * t ^ 2 + B * t + C) x = 2 * A * x + B := by
  have hd := (((hasDerivAt_pow 2 x).const_mul A).fun_add
    ((hasDerivAt_id x).const_mul B)).add_const C
  exact hd.deriv.trans (by norm_num; ring)

/-! ### 1. 1D Boundary & Interior Stencils (`remark:finiteDiff`, Section 5.4, `sm:2d_4th`) -/

section Stencils1D

/-- First-order forward finite-difference approximation `(f (x + dx) - f x) / dx`. -/
noncomputable def fdForward1 (dx : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ := (f (x + dx) - f x) / dx
lemma fdForward1_def (dx : ℝ) (f : ℝ → ℝ) : fdForward1 dx f = fun x ↦ (f (x + dx) - f x) / dx :=
  rfl
@[simp, grind =] lemma fdForward1_apply (dx : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    fdForward1 dx f x = (f (x + dx) - f x) / dx := rfl

/-- First-order backward finite-difference approximation `(f x - f (x - dx)) / dx`. -/
noncomputable def fdBackward1 (dx : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ := (f x - f (x - dx)) / dx
lemma fdBackward1_def (dx : ℝ) (f : ℝ → ℝ) : fdBackward1 dx f = fun x ↦ (f x - f (x - dx)) / dx :=
  rfl
@[simp, grind =] lemma fdBackward1_apply (dx : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    fdBackward1 dx f x = (f x - f (x - dx)) / dx := rfl

/-- First-order forward boundary approximation `(f (x + 2 * dx) - 2 * f (x + dx) + f x) / dx ^ 2`
to the second derivative. -/
noncomputable def fdForward2 (dx : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (f (x + 2 * dx) - 2 * f (x + dx) + f x) / dx ^ 2
lemma fdForward2_def (dx : ℝ) (f : ℝ → ℝ) :
    fdForward2 dx f = fun x ↦ (f (x + 2 * dx) - 2 * f (x + dx) + f x) / dx ^ 2 := rfl
@[simp, grind =] lemma fdForward2_apply (dx : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    fdForward2 dx f x = (f (x + 2 * dx) - 2 * f (x + dx) + f x) / dx ^ 2 := rfl

/-- First-order backward boundary approximation `(f x - 2 * f (x - dx) + f (x - 2 * dx)) / dx ^ 2`
to the second derivative. -/
noncomputable def fdBackward2 (dx : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (f x - 2 * f (x - dx) + f (x - 2 * dx)) / dx ^ 2
lemma fdBackward2_def (dx : ℝ) (f : ℝ → ℝ) :
    fdBackward2 dx f = fun x ↦ (f x - 2 * f (x - dx) + f (x - 2 * dx)) / dx ^ 2 := rfl
@[simp, grind =] lemma fdBackward2_apply (dx : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    fdBackward2 dx f x = (f x - 2 * f (x - dx) + f (x - 2 * dx)) / dx ^ 2 := rfl

/-- Second-order centered approximation `(f (x + dx) - 2 * f x + f (x - dx)) / dx ^ 2` to the
second derivative. -/
noncomputable def fdCentered2 (dx : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (f (x + dx) - 2 * f x + f (x - dx)) / dx ^ 2
lemma fdCentered2_def (dx : ℝ) (f : ℝ → ℝ) :
    fdCentered2 dx f = fun x ↦ (f (x + dx) - 2 * f x + f (x - dx)) / dx ^ 2 := rfl
@[simp, grind =] lemma fdCentered2_apply (dx : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    fdCentered2 dx f x = (f (x + dx) - 2 * f x + f (x - dx)) / dx ^ 2 := rfl

/-- Step-negation identity linking `fdBackward1` and `fdForward1`. -/
theorem fdBackward1_eq_fdForward1_neg (dx : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    fdBackward1 dx f x = fdForward1 (-dx) f x := by
  simp only [fdBackward1_apply, fdForward1_apply, ← sub_eq_add_neg]; ring

/-- Step-negation identity linking `fdBackward2` and `fdForward2`. -/
theorem fdBackward2_eq_fdForward2_neg (dx : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    fdBackward2 dx f x = fdForward2 (-dx) f x := by
  simp only [fdBackward2_apply, fdForward2_apply,
    show x + 2 * -dx = x - 2 * dx by ring, show x + -dx = x - dx by ring]; ring

/-- Identification of `fdCentered2` with `evenCenteredDiff 1`. -/
theorem fdCentered2_eq_evenCenteredDiff (dx : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    fdCentered2 dx f x = evenCenteredDiff 1 dx f x / dx ^ 2 := by
  rw [fdCentered2_apply, evenCenteredDiff_one, nsmul_eq_mul, Nat.cast_ofNat]

/-- Identification of `fdCentered2` with `truncatedArsinhLaplacian1D 1`. -/
theorem fdCentered2_eq_truncatedArsinhLaplacian1D (dx : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    fdCentered2 dx f x = truncatedArsinhLaplacian1D 1 dx f x := by
  rw [fdCentered2_eq_evenCenteredDiff, truncatedArsinhLaplacian1D_def]
  simp [arsinhHalfSqCoeff_one, zpow_neg, zpow_ofNat, div_eq_mul_inv, mul_comm]

/-- Bridge equating `fdCentered2` with `CentralDifference.centralDiff2` on real functions coerced to
`ℂ`. -/
theorem ofReal_fdCentered2_eq_centralDiff2 (dx : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    (fdCentered2 dx f x : ℂ) = CentralDifference.centralDiff2 (fun t ↦ (f t : ℂ)) x dx := by
  rw [fdCentered2_apply, CentralDifference.centralDiff2_apply]; push_cast; rfl

/-- Factorization of `fdForward2` as the forward difference of `fdForward1`. -/
theorem fdForward2_eq_fdForward1_diff (dx : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    fdForward2 dx f x = (fdForward1 dx f (x + dx) - fdForward1 dx f x) / dx := by
  rcases eq_or_ne dx 0 with rfl | hdx
  · simp
  · simp only [fdForward2_apply, fdForward1_apply, show x + dx + dx = x + 2 * dx by ring]
    field_simp [hdx]; ring

/-- Factorization of `fdCentered2` as the difference quotient of `fdForward1` and
`fdBackward1`. -/
theorem fdCentered2_eq_fdForward1_sub_fdBackward1 (dx : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    fdCentered2 dx f x = (fdForward1 dx f x - fdBackward1 dx f x) / dx := by
  rcases eq_or_ne dx 0 with rfl | hdx
  · simp
  · simp only [fdCentered2_apply, fdForward1_apply, fdBackward1_apply]; field_simp [hdx]; ring

/-- Exactness of `fdForward1` on affine functions for `dx ≠ 0`. -/
theorem fdForward1_affine (a b : ℝ) {dx : ℝ} (hdx : dx ≠ 0) (x : ℝ) :
    fdForward1 dx (fun t ↦ a * t + b) x = a ∧
      fdForward1 dx (fun t ↦ a * t + b) x = deriv (fun t ↦ a * t + b) x := by
  have hval : fdForward1 dx (fun t ↦ a * t + b) x = a := by
    rw [fdForward1_apply]; field_simp [hdx]; ring
  exact ⟨hval, by rw [hval]; simp⟩

/-- Exactness of `fdBackward1` on affine functions for `dx ≠ 0`. -/
theorem fdBackward1_affine (a b : ℝ) {dx : ℝ} (hdx : dx ≠ 0) (x : ℝ) :
    fdBackward1 dx (fun t ↦ a * t + b) x = a ∧
      fdBackward1 dx (fun t ↦ a * t + b) x = deriv (fun t ↦ a * t + b) x := by
  rw [fdBackward1_eq_fdForward1_neg]; exact fdForward1_affine a b (neg_ne_zero.mpr hdx) x

private lemma iteratedDeriv_two_cubic (a b c d x : ℝ) :
    iteratedDeriv 2 (fun t : ℝ ↦ a * t ^ 3 + b * t ^ 2 + c * t + d) x = 6 * a * x + 2 * b := by
  have hd1 : deriv (fun t : ℝ ↦ a * t ^ 3 + b * t ^ 2 + c * t + d) =
      fun t : ℝ ↦ 3 * a * t ^ 2 + 2 * b * t + c := by
    ext t
    have h1 := ((((hasDerivAt_pow 3 t).const_mul a).fun_add
      ((hasDerivAt_pow 2 t).const_mul b)).fun_add ((hasDerivAt_id t).const_mul c)).add_const d
    exact h1.deriv.trans (by norm_num; ring)
  rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one, hd1,
    deriv_quadratic (3 * a) (2 * b) c x]; ring

/-- Exactness of `fdForward2` on quadratic polynomials for `dx ≠ 0`. -/
theorem fdForward2_quadratic (a b c : ℝ) {dx : ℝ} (hdx : dx ≠ 0) (x : ℝ) :
    fdForward2 dx (fun t ↦ a * t ^ 2 + b * t + c) x = 2 * a ∧
      fdForward2 dx (fun t ↦ a * t ^ 2 + b * t + c) x =
        iteratedDeriv 2 (fun t ↦ a * t ^ 2 + b * t + c) x := by
  have hval : fdForward2 dx (fun t ↦ a * t ^ 2 + b * t + c) x = 2 * a := by
    rw [fdForward2_apply]; field_simp [hdx]; ring
  exact ⟨hval, hval.trans (by simpa using (iteratedDeriv_two_cubic 0 a b c x).symm)⟩

/-- Exactness of `fdBackward2` on quadratic polynomials for `dx ≠ 0`. -/
theorem fdBackward2_quadratic (a b c : ℝ) {dx : ℝ} (hdx : dx ≠ 0) (x : ℝ) :
    fdBackward2 dx (fun t ↦ a * t ^ 2 + b * t + c) x = 2 * a ∧
      fdBackward2 dx (fun t ↦ a * t ^ 2 + b * t + c) x =
        iteratedDeriv 2 (fun t ↦ a * t ^ 2 + b * t + c) x := by
  rw [fdBackward2_eq_fdForward2_neg]; exact fdForward2_quadratic a b c (neg_ne_zero.mpr hdx) x

/-- Exactness of `fdCentered2` on cubic polynomials for `dx ≠ 0`. -/
theorem fdCentered2_cubic (a b c d : ℝ) {dx : ℝ} (hdx : dx ≠ 0) (x : ℝ) :
    fdCentered2 dx (fun t ↦ a * t ^ 3 + b * t ^ 2 + c * t + d) x = 6 * a * x + 2 * b ∧
      fdCentered2 dx (fun t ↦ a * t ^ 3 + b * t ^ 2 + c * t + d) x =
        iteratedDeriv 2 (fun t ↦ a * t ^ 3 + b * t ^ 2 + c * t + d) x := by
  have hval : fdCentered2 dx (fun t ↦ a * t ^ 3 + b * t ^ 2 + c * t + d) x =
      6 * a * x + 2 * b := by rw [fdCentered2_apply]; field_simp [hdx]; ring
  exact ⟨hval, hval.trans (iteratedDeriv_two_cubic a b c d x).symm⟩

/-- Exactness of `fdCentered2` on quadratic polynomials for `dx ≠ 0`. -/
theorem fdCentered2_quadratic (a b c : ℝ) {dx : ℝ} (hdx : dx ≠ 0) (x : ℝ) :
    fdCentered2 dx (fun t ↦ a * t ^ 2 + b * t + c) x = 2 * a ∧
      fdCentered2 dx (fun t ↦ a * t ^ 2 + b * t + c) x =
        iteratedDeriv 2 (fun t ↦ a * t ^ 2 + b * t + c) x := by
  simpa using fdCentered2_cubic 0 a b c hdx x

/-- First-order $\mathcal{O}(\Delta x)$ accuracy of `fdForward1` for $C^2$ functions. -/
theorem fdForward1_sub_deriv_isBigO {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (x : ℝ) :
    (fun dx : ℝ ↦ fdForward1 dx f x - deriv f x) =O[𝓝[≠] 0] id := by
  have hnum : (fun dx : ℝ ↦ (f (x + dx) - f x) - deriv f x * (1 * dx ^ 1)) =O[𝓝 0]
      (fun dx : ℝ ↦ dx ^ 2) :=
    (taylor_shift_isBigO (N := 1) hf x 1).congr_left fun _ ↦ by
      simp [Finset.sum_range_succ, Nat.factorial]; ring
  exact (isBigO_div_pow (q := fun dx ↦ fdForward1 dx f x) (c := 1) (k := 1) (m := 2) (by omega)
    (fun dx hdx ↦ by change (f (x + dx) - f x) / dx - deriv f x = _; field_simp [hdx])
    hnum).congr_right fun _ ↦ by simp [id]

/-- First-order $\mathcal{O}(\Delta x)$ accuracy of `fdBackward1` for $C^2$ functions. -/
theorem fdBackward1_sub_deriv_isBigO {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (x : ℝ) :
    (fun dx : ℝ ↦ fdBackward1 dx f x - deriv f x) =O[𝓝[≠] 0] id :=
  ((fdForward1_sub_deriv_isBigO hf x).comp_tendsto tendsto_neg_nhdsWithin_zero_ne).congr
    (fun dx ↦ by change fdForward1 (-dx) f x - deriv f x = _; rw [fdBackward1_eq_fdForward1_neg])
    (fun _ ↦ rfl) |>.trans (by simpa using (Asymptotics.isBigO_refl (id : ℝ → ℝ) (𝓝[≠] 0)).neg_left)

/-- First-order $\mathcal{O}(\Delta x)$ accuracy of `fdForward2` for $C^3$ functions. -/
theorem fdForward2_sub_iteratedDeriv_two_isBigO {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (x : ℝ) :
    (fun dx : ℝ ↦ fdForward2 dx f x - iteratedDeriv 2 f x) =O[𝓝[≠] 0] id := by
  have hnum : (fun dx : ℝ ↦ (f (x + 2 * dx) - 2 * f (x + dx) + f x) -
      iteratedDeriv 2 f x * (1 * dx ^ 2)) =O[𝓝 0] (fun dx : ℝ ↦ dx ^ 3) :=
    ((taylor_shift_isBigO (N := 2) hf x 2).sub
      ((taylor_shift_isBigO (N := 2) hf x 1).const_mul_left 2)).add
      ((Asymptotics.isBigO_refl _ _).const_mul_left 0) |>.congr_left fun _ ↦ by
        simp [Finset.sum_range_succ, Nat.factorial]; ring
  exact (isBigO_div_pow (q := fun dx ↦ fdForward2 dx f x) (c := 1) (k := 2) (m := 3) (by omega)
    (fun dx hdx ↦ by
      change (f (x + 2 * dx) - 2 * f (x + dx) + f x) / dx ^ 2 - iteratedDeriv 2 f x = _
      field_simp [hdx]) hnum).congr_right fun _ ↦ by simp [id]

/-- First-order $\mathcal{O}(\Delta x)$ accuracy of `fdBackward2` for $C^3$ functions. -/
theorem fdBackward2_sub_iteratedDeriv_two_isBigO {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (x : ℝ) :
    (fun dx : ℝ ↦ fdBackward2 dx f x - iteratedDeriv 2 f x) =O[𝓝[≠] 0] id :=
  ((fdForward2_sub_iteratedDeriv_two_isBigO hf x).comp_tendsto
    tendsto_neg_nhdsWithin_zero_ne).congr
    (fun dx ↦ by
      change fdForward2 (-dx) f x - iteratedDeriv 2 f x = _; rw [fdBackward2_eq_fdForward2_neg])
    (fun _ ↦ rfl) |>.trans (by simpa using (Asymptotics.isBigO_refl (id : ℝ → ℝ) (𝓝[≠] 0)).neg_left)

/-- Second-order $\mathcal{O}(\Delta x^2)$ accuracy of `fdCentered2` for $C^4$ functions, derived
from `truncatedArsinhLaplacian1D_sub_deriv2_isBigO`. -/
theorem fdCentered2_sub_iteratedDeriv_two_isBigO {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f) (x : ℝ) :
    (fun dx : ℝ ↦ fdCentered2 dx f x - iteratedDeriv 2 f x) =O[𝓝[≠] 0] (fun dx ↦ dx ^ 2) := by
  have hu : ContDiff ℝ (2 * 1 + 2 : ℕ) f := by convert hf using 2
  simpa only [fdCentered2_eq_truncatedArsinhLaplacian1D, mul_one] using
    truncatedArsinhLaplacian1D_sub_deriv2_isBigO (p := 1) le_rfl hu x

/-- First-order approximation of $u^{(4)}(x)$ via `fdForward1 dx (iteratedDeriv 3 u) x` for
$u \in C^5$. -/
theorem fdForward1_iteratedDeriv_sub_isBigO {u : ℝ → ℝ} (hu : ContDiff ℝ 5 u) (x : ℝ) :
    (fun dx : ℝ ↦ fdForward1 dx (iteratedDeriv 3 u) x - iteratedDeriv 4 u x) =O[𝓝[≠] 0] id := by
  have hcd : ContDiff ℝ 2 (iteratedDeriv 3 u) := by
    rw [iteratedDeriv_eq_iterate]; exact hu.iterate_deriv' 2 3
  simpa only [show (4 : ℕ) = 3 + 1 by rfl, iteratedDeriv_succ] using
    fdForward1_sub_deriv_isBigO hcd x

/-- First-order approximation of $u^{(5)}(x)$ via `fdForward2 dx (iteratedDeriv 3 u) x` for
$u \in C^6$. -/
theorem fdForward2_iteratedDeriv_sub_isBigO {u : ℝ → ℝ} (hu : ContDiff ℝ 6 u) (x : ℝ) :
    (fun dx : ℝ ↦ fdForward2 dx (iteratedDeriv 3 u) x - iteratedDeriv 5 u x) =O[𝓝[≠] 0] id := by
  have hcd : ContDiff ℝ 3 (iteratedDeriv 3 u) := by
    rw [iteratedDeriv_eq_iterate]; exact hu.iterate_deriv' 3 3
  have h5 : iteratedDeriv 2 (iteratedDeriv 3 u) x = iteratedDeriv 5 u x := by
    simp only [iteratedDeriv_eq_iterate, ← Function.iterate_add_apply]
  simpa only [h5] using fdForward2_sub_iteratedDeriv_two_isBigO hcd x

end Stencils1D

/-! ### 2. 2D One-Sided Stencils and South-Boundary Mixed Stencils (`sm:2d_4th`) -/

section Stencils2D

/-- Second-order one-sided forward difference in `y`:
`(-g x (y + 2 * dy) + 4 * g x (y + dy) - 3 * g x y) / (2 * dy)`. -/
noncomputable def fdOneSidedForwardY (dy : ℝ) (g : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  (-g x (y + 2 * dy) + 4 * g x (y + dy) - 3 * g x y) / (2 * dy)
lemma fdOneSidedForwardY_def (dy : ℝ) (g : ℝ → ℝ → ℝ) : fdOneSidedForwardY dy g =
    fun x y ↦ (-g x (y + 2 * dy) + 4 * g x (y + dy) - 3 * g x y) / (2 * dy) := rfl
@[simp, grind =] lemma fdOneSidedForwardY_apply (dy : ℝ) (g : ℝ → ℝ → ℝ) (x y : ℝ) :
    fdOneSidedForwardY dy g x y = (-g x (y + 2 * dy) + 4 * g x (y + dy) - 3 * g x y) / (2 * dy) :=
  rfl

/-- Second-order one-sided backward difference in `y`:
`(3 * g x y - 4 * g x (y - dy) + g x (y - 2 * dy)) / (2 * dy)`. -/
noncomputable def fdOneSidedBackwardY (dy : ℝ) (g : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  (3 * g x y - 4 * g x (y - dy) + g x (y - 2 * dy)) / (2 * dy)
lemma fdOneSidedBackwardY_def (dy : ℝ) (g : ℝ → ℝ → ℝ) : fdOneSidedBackwardY dy g =
    fun x y ↦ (3 * g x y - 4 * g x (y - dy) + g x (y - 2 * dy)) / (2 * dy) := rfl
@[simp, grind =] lemma fdOneSidedBackwardY_apply (dy : ℝ) (g : ℝ → ℝ → ℝ) (x y : ℝ) :
    fdOneSidedBackwardY dy g x y =
      (3 * g x y - 4 * g x (y - dy) + g x (y - 2 * dy)) / (2 * dy) := rfl

/-- Second-order one-sided forward difference in `x`:
`(-g (x + 2 * dx) y + 4 * g (x + dx) y - 3 * g x y) / (2 * dx)`. -/
noncomputable def fdOneSidedForwardX (dx : ℝ) (g : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  (-g (x + 2 * dx) y + 4 * g (x + dx) y - 3 * g x y) / (2 * dx)
lemma fdOneSidedForwardX_def (dx : ℝ) (g : ℝ → ℝ → ℝ) : fdOneSidedForwardX dx g =
    fun x y ↦ (-g (x + 2 * dx) y + 4 * g (x + dx) y - 3 * g x y) / (2 * dx) := rfl
@[simp, grind =] lemma fdOneSidedForwardX_apply (dx : ℝ) (g : ℝ → ℝ → ℝ) (x y : ℝ) :
    fdOneSidedForwardX dx g x y = (-g (x + 2 * dx) y + 4 * g (x + dx) y - 3 * g x y) / (2 * dx) :=
  rfl

/-- Second-order one-sided backward difference in `x`:
`(3 * g x y - 4 * g (x - dx) y + g (x - 2 * dx) y) / (2 * dx)`. -/
noncomputable def fdOneSidedBackwardX (dx : ℝ) (g : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  (3 * g x y - 4 * g (x - dx) y + g (x - 2 * dx) y) / (2 * dx)
lemma fdOneSidedBackwardX_def (dx : ℝ) (g : ℝ → ℝ → ℝ) : fdOneSidedBackwardX dx g =
    fun x y ↦ (3 * g x y - 4 * g (x - dx) y + g (x - 2 * dx) y) / (2 * dx) := rfl
@[simp, grind =] lemma fdOneSidedBackwardX_apply (dx : ℝ) (g : ℝ → ℝ → ℝ) (x y : ℝ) :
    fdOneSidedBackwardX dx g x y =
      (3 * g x y - 4 * g (x - dx) y + g (x - 2 * dx) y) / (2 * dx) := rfl

/-- Step-negation identity linking `fdOneSidedBackwardY` and `fdOneSidedForwardY`. -/
theorem fdOneSidedBackwardY_eq_fdOneSidedForwardY_neg (dy : ℝ) (g : ℝ → ℝ → ℝ) (x y : ℝ) :
    fdOneSidedBackwardY dy g x y = fdOneSidedForwardY (-dy) g x y := by
  simp only [fdOneSidedBackwardY_apply, fdOneSidedForwardY_apply,
    show y + 2 * -dy = y - 2 * dy by ring, show y + -dy = y - dy by ring]; ring

/-- Step-negation identity linking `fdOneSidedBackwardX` and `fdOneSidedForwardX`. -/
theorem fdOneSidedBackwardX_eq_fdOneSidedForwardX_neg (dx : ℝ) (g : ℝ → ℝ → ℝ) (x y : ℝ) :
    fdOneSidedBackwardX dx g x y = fdOneSidedForwardX (-dx) g x y := by
  simp only [fdOneSidedBackwardX_apply, fdOneSidedForwardX_apply,
    show x + 2 * -dx = x - 2 * dx by ring, show x + -dx = x - dx by ring]; ring

/-- Coordinate-swap identity linking `fdOneSidedForwardX` and `fdOneSidedForwardY`. -/
theorem fdOneSidedForwardX_eq_fdOneSidedForwardY_swap (dx : ℝ) (g : ℝ → ℝ → ℝ) (x y : ℝ) :
    fdOneSidedForwardX dx g x y = fdOneSidedForwardY dx (fun y' x' ↦ g x' y') y x := rfl

/-- Second-order $\mathcal{O}(\Delta y^2)$ accuracy of `fdOneSidedForwardY` for $C^3$ slices. -/
theorem fdOneSidedForwardY_sub_deriv_isBigO {g : ℝ → ℝ → ℝ} {x : ℝ}
    (hg : ContDiff ℝ 3 (g x)) (y : ℝ) :
    (fun dy : ℝ ↦ fdOneSidedForwardY dy g x y - deriv (g x) y) =O[𝓝[≠] 0] (fun dy ↦ dy ^ 2) := by
  have hnum : (fun dy : ℝ ↦ (-g x (y + 2 * dy) + 4 * g x (y + dy) - 3 * g x y) -
      deriv (g x) y * (2 * dy ^ 1)) =O[𝓝 0] (fun dy : ℝ ↦ dy ^ 3) :=
    (((taylor_shift_isBigO (N := 2) hg y 2).neg_left).add
      ((taylor_shift_isBigO (N := 2) hg y 1).const_mul_left 4)).add
      ((Asymptotics.isBigO_refl _ _).const_mul_left 0) |>.congr_left fun _ ↦ by
        simp [Finset.sum_range_succ, Nat.factorial]; ring
  simpa using isBigO_div_pow (q := fun dy ↦ fdOneSidedForwardY dy g x y) (c := 2) (k := 1) (m := 3)
    (by omega) (fun dy hdy ↦ by
      change (-g x (y + 2 * dy) + 4 * g x (y + dy) - 3 * g x y) / (2 * dy) - deriv (g x) y = _
      field_simp [hdy]) hnum

/-- Second-order $\mathcal{O}(\Delta y^2)$ accuracy of `fdOneSidedBackwardY` for $C^3$ slices. -/
theorem fdOneSidedBackwardY_sub_deriv_isBigO {g : ℝ → ℝ → ℝ} {x : ℝ}
    (hg : ContDiff ℝ 3 (g x)) (y : ℝ) :
    (fun dy : ℝ ↦ fdOneSidedBackwardY dy g x y - deriv (g x) y) =O[𝓝[≠] 0] (fun dy ↦ dy ^ 2) :=
  ((fdOneSidedForwardY_sub_deriv_isBigO hg y).comp_tendsto tendsto_neg_nhdsWithin_zero_ne).congr
    (fun dy ↦ by
      change fdOneSidedForwardY (-dy) g x y - deriv (g x) y = _
      rw [fdOneSidedBackwardY_eq_fdOneSidedForwardY_neg]) (fun _ ↦ by simp)

/-- Second-order $\mathcal{O}(\Delta x^2)$ accuracy of `fdOneSidedForwardX` for $C^3$ slices. -/
theorem fdOneSidedForwardX_sub_deriv_isBigO {g : ℝ → ℝ → ℝ} {y : ℝ}
    (hg : ContDiff ℝ 3 (fun x' ↦ g x' y)) (x : ℝ) :
    (fun dx : ℝ ↦ fdOneSidedForwardX dx g x y - deriv (fun x' ↦ g x' y) x) =O[𝓝[≠] 0]
      (fun dx ↦ dx ^ 2) :=
  fdOneSidedForwardY_sub_deriv_isBigO (g := fun y' x' ↦ g x' y') hg x

/-- Second-order $\mathcal{O}(\Delta x^2)$ accuracy of `fdOneSidedBackwardX` for $C^3$ slices. -/
theorem fdOneSidedBackwardX_sub_deriv_isBigO {g : ℝ → ℝ → ℝ} {y : ℝ}
    (hg : ContDiff ℝ 3 (fun x' ↦ g x' y)) (x : ℝ) :
    (fun dx : ℝ ↦ fdOneSidedBackwardX dx g x y - deriv (fun x' ↦ g x' y) x) =O[𝓝[≠] 0]
      (fun dx ↦ dx ^ 2) :=
  fdOneSidedBackwardY_sub_deriv_isBigO (g := fun y' x' ↦ g x' y') hg x

/-- South-boundary interior mixed 3rd-derivative stencil for `∂_x ∂_y fx`. -/
noncomputable def fdMixedSouthInterior (dx dy : ℝ) (fx : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  (-fx (x + dx) (y + 2 * dy) + 4 * fx (x + dx) (y + dy) - 3 * fx (x + dx) y +
    fx (x - dx) (y + 2 * dy) - 4 * fx (x - dx) (y + dy) + 3 * fx (x - dx) y) / (4 * dx * dy)
lemma fdMixedSouthInterior_def (dx dy : ℝ) (fx : ℝ → ℝ → ℝ) : fdMixedSouthInterior dx dy fx =
    fun x y ↦ (-fx (x + dx) (y + 2 * dy) + 4 * fx (x + dx) (y + dy) - 3 * fx (x + dx) y +
      fx (x - dx) (y + 2 * dy) - 4 * fx (x - dx) (y + dy) + 3 * fx (x - dx) y) /
        (4 * dx * dy) := rfl
@[simp, grind =] lemma fdMixedSouthInterior_apply (dx dy : ℝ) (fx : ℝ → ℝ → ℝ) (x y : ℝ) :
    fdMixedSouthInterior dx dy fx x y = (-fx (x + dx) (y + 2 * dy) + 4 * fx (x + dx) (y + dy) -
      3 * fx (x + dx) y + fx (x - dx) (y + 2 * dy) - 4 * fx (x - dx) (y + dy) +
        3 * fx (x - dx) y) / (4 * dx * dy) := rfl

/-- Repaired south-west corner mixed 3rd-derivative stencil for `∂_x ∂_y fx` (with
`+ 4 * fx (x + dx) (y + dy)` in the middle row). -/
noncomputable def fdMixedSWCorner (dx dy : ℝ) (fx : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  -((-fx (x + 2 * dx) (y + 2 * dy) + 4 * fx (x + 2 * dx) (y + dy) - 3 * fx (x + 2 * dx) y) /
      (4 * dx * dy)) +
    4 * ((-fx (x + dx) (y + 2 * dy) + 4 * fx (x + dx) (y + dy) - 3 * fx (x + dx) y) /
      (4 * dx * dy)) -
    3 * ((-fx x (y + 2 * dy) + 4 * fx x (y + dy) - 3 * fx x y) / (4 * dx * dy))
lemma fdMixedSWCorner_def (dx dy : ℝ) (fx : ℝ → ℝ → ℝ) : fdMixedSWCorner dx dy fx = fun x y ↦
    -((-fx (x + 2 * dx) (y + 2 * dy) + 4 * fx (x + 2 * dx) (y + dy) - 3 * fx (x + 2 * dx) y) /
        (4 * dx * dy)) +
      4 * ((-fx (x + dx) (y + 2 * dy) + 4 * fx (x + dx) (y + dy) - 3 * fx (x + dx) y) /
        (4 * dx * dy)) -
      3 * ((-fx x (y + 2 * dy) + 4 * fx x (y + dy) - 3 * fx x y) / (4 * dx * dy)) := rfl
@[simp, grind =] lemma fdMixedSWCorner_apply (dx dy : ℝ) (fx : ℝ → ℝ → ℝ) (x y : ℝ) :
    fdMixedSWCorner dx dy fx x y = -((-fx (x + 2 * dx) (y + 2 * dy) +
        4 * fx (x + 2 * dx) (y + dy) - 3 * fx (x + 2 * dx) y) / (4 * dx * dy)) +
      4 * ((-fx (x + dx) (y + 2 * dy) + 4 * fx (x + dx) (y + dy) - 3 * fx (x + dx) y) /
        (4 * dx * dy)) -
      3 * ((-fx x (y + 2 * dy) + 4 * fx x (y + dy) - 3 * fx x y) / (4 * dx * dy)) := rfl

/-- South-east corner mixed 3rd-derivative stencil for `∂_x ∂_y fx`. -/
noncomputable def fdMixedSECorner (dx dy : ℝ) (fx : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  3 * ((-fx x (y + 2 * dy) + 4 * fx x (y + dy) - 3 * fx x y) / (4 * dx * dy)) -
    4 * ((-fx (x - dx) (y + 2 * dy) + 4 * fx (x - dx) (y + dy) - 3 * fx (x - dx) y) /
      (4 * dx * dy)) +
    (-fx (x - 2 * dx) (y + 2 * dy) + 4 * fx (x - 2 * dx) (y + dy) - 3 * fx (x - 2 * dx) y) /
      (4 * dx * dy)
lemma fdMixedSECorner_def (dx dy : ℝ) (fx : ℝ → ℝ → ℝ) : fdMixedSECorner dx dy fx = fun x y ↦
    3 * ((-fx x (y + 2 * dy) + 4 * fx x (y + dy) - 3 * fx x y) / (4 * dx * dy)) -
      4 * ((-fx (x - dx) (y + 2 * dy) + 4 * fx (x - dx) (y + dy) - 3 * fx (x - dx) y) /
        (4 * dx * dy)) +
      (-fx (x - 2 * dx) (y + 2 * dy) + 4 * fx (x - 2 * dx) (y + dy) - 3 * fx (x - 2 * dx) y) /
        (4 * dx * dy) := rfl
@[simp, grind =] lemma fdMixedSECorner_apply (dx dy : ℝ) (fx : ℝ → ℝ → ℝ) (x y : ℝ) :
    fdMixedSECorner dx dy fx x y =
      3 * ((-fx x (y + 2 * dy) + 4 * fx x (y + dy) - 3 * fx x y) / (4 * dx * dy)) -
        4 * ((-fx (x - dx) (y + 2 * dy) + 4 * fx (x - dx) (y + dy) - 3 * fx (x - dx) y) /
          (4 * dx * dy)) +
        (-fx (x - 2 * dx) (y + 2 * dy) + 4 * fx (x - 2 * dx) (y + dy) - 3 * fx (x - 2 * dx) y) /
          (4 * dx * dy) := rfl

/-- Unrepaired literal south-west corner formula from the source paper (with
`+ fx (x + dx) (y + dy)` in the middle row instead of `+ 4 * fx (x + dx) (y + dy)`). -/
noncomputable def fdMixedSWCornerUnrepaired (dx dy : ℝ) (fx : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  -((-fx (x + 2 * dx) (y + 2 * dy) + 4 * fx (x + 2 * dx) (y + dy) - 3 * fx (x + 2 * dx) y) /
      (4 * dx * dy)) +
    4 * ((-fx (x + dx) (y + 2 * dy) + fx (x + dx) (y + dy) - 3 * fx (x + dx) y) /
      (4 * dx * dy)) -
    3 * ((-fx x (y + 2 * dy) + 4 * fx x (y + dy) - 3 * fx x y) / (4 * dx * dy))
lemma fdMixedSWCornerUnrepaired_def (dx dy : ℝ) (fx : ℝ → ℝ → ℝ) :
    fdMixedSWCornerUnrepaired dx dy fx = fun x y ↦
      -((-fx (x + 2 * dx) (y + 2 * dy) + 4 * fx (x + 2 * dx) (y + dy) - 3 * fx (x + 2 * dx) y) /
          (4 * dx * dy)) +
        4 * ((-fx (x + dx) (y + 2 * dy) + fx (x + dx) (y + dy) - 3 * fx (x + dx) y) /
          (4 * dx * dy)) -
        3 * ((-fx x (y + 2 * dy) + 4 * fx x (y + dy) - 3 * fx x y) / (4 * dx * dy)) := rfl
@[simp, grind =] lemma fdMixedSWCornerUnrepaired_apply (dx dy : ℝ) (fx : ℝ → ℝ → ℝ) (x y : ℝ) :
    fdMixedSWCornerUnrepaired dx dy fx x y = -((-fx (x + 2 * dx) (y + 2 * dy) +
        4 * fx (x + 2 * dx) (y + dy) - 3 * fx (x + 2 * dx) y) / (4 * dx * dy)) +
      4 * ((-fx (x + dx) (y + 2 * dy) + fx (x + dx) (y + dy) - 3 * fx (x + dx) y) /
        (4 * dx * dy)) -
      3 * ((-fx x (y + 2 * dy) + 4 * fx x (y + dy) - 3 * fx x y) / (4 * dx * dy)) := rfl

/-- Factorization of `fdMixedSouthInterior` as centered $x$-difference of `fdOneSidedForwardY`. -/
theorem fdMixedSouthInterior_eq {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0) (fx : ℝ → ℝ → ℝ)
    (x y : ℝ) :
    fdMixedSouthInterior dx dy fx x y =
      (fdOneSidedForwardY dy fx (x + dx) y - fdOneSidedForwardY dy fx (x - dx) y) / (2 * dx) := by
  simp only [fdMixedSouthInterior_apply, fdOneSidedForwardY_apply]; field_simp [hdx, hdy]; ring

/-- Factorization of `fdMixedSWCorner` as `fdOneSidedForwardX` of `fdOneSidedForwardY`. -/
theorem fdMixedSWCorner_eq {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0) (fx : ℝ → ℝ → ℝ)
    (x y : ℝ) :
    fdMixedSWCorner dx dy fx x y = fdOneSidedForwardX dx (fdOneSidedForwardY dy fx) x y := by
  simp only [fdMixedSWCorner_apply, fdOneSidedForwardX_apply, fdOneSidedForwardY_apply]
  field_simp [hdx, hdy]; ring

/-- Factorization of `fdMixedSECorner` as `fdOneSidedBackwardX` of `fdOneSidedForwardY`. -/
theorem fdMixedSECorner_eq {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0) (fx : ℝ → ℝ → ℝ)
    (x y : ℝ) :
    fdMixedSECorner dx dy fx x y = fdOneSidedBackwardX dx (fdOneSidedForwardY dy fx) x y := by
  simp only [fdMixedSECorner_apply, fdOneSidedBackwardX_apply, fdOneSidedForwardY_apply]
  field_simp [hdx, hdy]; ring

/-- Step-negation identity linking `fdMixedSECorner` and `fdMixedSWCorner`. -/
theorem fdMixedSECorner_eq_fdMixedSWCorner_neg {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0)
    (fx : ℝ → ℝ → ℝ) (x y : ℝ) :
    fdMixedSECorner dx dy fx x y = fdMixedSWCorner (-dx) dy fx x y := by
  rw [fdMixedSECorner_eq hdx hdy, fdMixedSWCorner_eq (neg_ne_zero.mpr hdx) hdy,
    fdOneSidedBackwardX_eq_fdOneSidedForwardX_neg]

private lemma mixedDeriv_bivariate_poly (c : ℕ → ℕ → ℝ) (x y : ℝ) :
    let P : ℝ → ℝ → ℝ := fun u v ↦
      ∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3, c i j * u ^ i * v ^ j
    deriv (fun u ↦ deriv (P u) y) x =
      4 * c 2 2 * x * y + 2 * c 2 1 * x + 2 * c 1 2 * y + c 1 1 := by
  intro P
  have hPy : ∀ u : ℝ, deriv (P u) y = (2 * c 2 2 * y + c 2 1) * u ^ 2 +
      (2 * c 1 2 * y + c 1 1) * u + (2 * c 0 2 * y + c 0 1) := fun u ↦ by
    have hp : P u = fun v ↦ (c 2 2 * u ^ 2 + c 1 2 * u + c 0 2) * v ^ 2 +
        (c 2 1 * u ^ 2 + c 1 1 * u + c 0 1) * v + (c 2 0 * u ^ 2 + c 1 0 * u + c 0 0) := by
      ext v; simp only [P, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      ring
    rw [hp, deriv_quadratic]; ring
  rw [funext hPy, deriv_quadratic]; ring

/-- Exactness of `fdMixedSouthInterior` on bivariate polynomials of degree `≤ 2` in each variable
(`dx ≠ 0`, `dy ≠ 0`). -/
theorem fdMixedSouthInterior_bivariate_poly_eq (c : ℕ → ℕ → ℝ) {dx dy : ℝ}
    (hdx : dx ≠ 0) (hdy : dy ≠ 0) (x y : ℝ) :
    fdMixedSouthInterior dx dy
      (fun u v ↦ ∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3, c i j * u ^ i * v ^ j) x y =
      deriv (fun u ↦ deriv (fun v ↦
        ∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3, c i j * u ^ i * v ^ j) y) x := by
  rw [mixedDeriv_bivariate_poly c x y, fdMixedSouthInterior_apply]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  field_simp [hdx, hdy]; ring

/-- Exactness of `fdMixedSWCorner` on bivariate polynomials of degree `≤ 2` in each variable
(`dx ≠ 0`, `dy ≠ 0`). -/
theorem fdMixedSWCorner_bivariate_poly_eq (c : ℕ → ℕ → ℝ) {dx dy : ℝ}
    (hdx : dx ≠ 0) (hdy : dy ≠ 0) (x y : ℝ) :
    fdMixedSWCorner dx dy
      (fun u v ↦ ∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3, c i j * u ^ i * v ^ j) x y =
      deriv (fun u ↦ deriv (fun v ↦
        ∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3, c i j * u ^ i * v ^ j) y) x := by
  rw [mixedDeriv_bivariate_poly c x y, fdMixedSWCorner_apply]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  field_simp [hdx, hdy]; ring

/-- Exactness of `fdMixedSECorner` on bivariate polynomials of degree `≤ 2` in each variable
(`dx ≠ 0`, `dy ≠ 0`). -/
theorem fdMixedSECorner_bivariate_poly_eq (c : ℕ → ℕ → ℝ) {dx dy : ℝ}
    (hdx : dx ≠ 0) (hdy : dy ≠ 0) (x y : ℝ) :
    fdMixedSECorner dx dy
      (fun u v ↦ ∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3, c i j * u ^ i * v ^ j) x y =
      deriv (fun u ↦ deriv (fun v ↦
        ∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3, c i j * u ^ i * v ^ j) y) x := by
  rw [mixedDeriv_bivariate_poly c x y, fdMixedSECorner_apply]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  field_simp [hdx, hdy]; ring

end Stencils2D

/-! ### 3. Asymptotic Accuracy of 2D Mixed Third-Derivative Stencils -/

section MixedConvergence2D

private lemma iteratedDeriv_comp_add_smul {n : ℕ} {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ n F)
    (p v : ℝ × ℝ) :
    ∀ r ≤ n, ∀ t : ℝ,
      iteratedDeriv r (fun h : ℝ ↦ F (p + h • v)) t =
        iteratedFDeriv ℝ r F (p + t • v) (fun _ ↦ v) := by
  intro r hr; induction r with
  | zero => intro t; simp [iteratedFDeriv_zero_apply]
  | succ r ih =>
    intro t
    have hcd : ContDiffAt ℝ (r + 1) F (p + t • v) := (hF.of_le (by exact_mod_cast hr)).contDiffAt
    rw [iteratedDeriv_succ, funext (ih (by omega))]; exact hcd.deriv_fderiv_add_smul

private lemma iteratedFDeriv_two_apply_basis {fx : ℝ → ℝ → ℝ}
    (hfx : ContDiff ℝ 2 (Function.uncurry fx)) (x y cx cy : ℝ) :
    iteratedFDeriv ℝ 2 (Function.uncurry fx) (x, y) ![(cx, 0), (0, cy)] =
      cx * cy * deriv (fun x' ↦ deriv (fx x') y) x := by
  let F : ℝ × ℝ → ℝ := Function.uncurry fx
  have h1 : ∀ x' : ℝ, deriv (fx x') y = fderiv ℝ F (x', y) (0, 1) := fun x' ↦ by
    have hd : DifferentiableAt ℝ F (x', y) :=
      (hfx.of_le one_le_two).differentiable one_ne_zero (x', y)
    have hc : HasDerivAt (fun y' : ℝ ↦ (x', y')) (0, 1) y :=
      (hasDerivAt_const y x').prodMk (hasDerivAt_id' y)
    exact (hd.hasFDerivAt.comp_hasDerivAt y hc).deriv
  have hdf : DifferentiableAt ℝ (fderiv ℝ F) (x, y) :=
    (hfx.fderiv_right (by norm_num)).differentiable one_ne_zero (x, y)
  have hderiv_xy : deriv (fun x' ↦ deriv (fx x') y) x =
      fderiv ℝ (fderiv ℝ F) (x, y) (1, 0) (0, 1) := by
    rw [funext h1]
    have hc : HasDerivAt (fun x' : ℝ ↦ (x', y)) (1, 0) x :=
      (hasDerivAt_id' x).prodMk (hasDerivAt_const x y)
    exact (((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp (x, y)
      hdf.hasFDerivAt).comp_hasDerivAt x hc).deriv
  rw [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_zero, hderiv_xy]
  have hcx : (cx, (0 : ℝ)) = cx • ((1 : ℝ), (0 : ℝ)) := by ext <;> simp
  have hcy : ((0 : ℝ), cy) = cy • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  rw [hcx, hcy, map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul]; ring

private lemma iteratedFDeriv_apply_linear_comb {r : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin r ↦ ℝ × ℝ) ℝ) (e₁ e₂ : ℝ × ℝ) (a b : ℝ) :
    M (fun _ ↦ a • e₁ + b • e₂) = ∑ s : Finset (Fin r),
      a ^ s.card * b ^ (r - s.card) * M (s.piecewise (fun _ ↦ e₁) (fun _ ↦ e₂)) := by
  change M.toMultilinearMap ((fun _ : Fin r ↦ a • e₁) + (fun _ : Fin r ↦ b • e₂)) = _
  rw [M.toMultilinearMap.map_add_univ]; refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hsmul : s.piecewise (fun _ : Fin r ↦ a • e₁) (fun _ : Fin r ↦ b • e₂) =
      fun i ↦ (if i ∈ s then a else b) • s.piecewise (fun _ ↦ e₁) (fun _ ↦ e₂) i := by
    funext i; by_cases hi : i ∈ s <;> simp [hi]
  have hf1 : (Finset.univ.filter fun i : Fin r ↦ i ∈ s) = s := by ext; simp
  have hf2 : (Finset.univ.filter fun i : Fin r ↦ i ∉ s) = sᶜ := by ext; simp
  change M.toMultilinearMap (s.piecewise _ _) = _
  rw [hsmul, M.toMultilinearMap.map_smul_univ, smul_eq_mul]
  simp only [RingHom.id_apply]
  rw [Finset.prod_ite, hf1, hf2, Finset.prod_const, Finset.prod_const, Finset.card_compl,
    Fintype.card_fin]; rfl

private def MixedMoments (W : List (ℝ × ℝ × ℝ)) : Prop :=
  (W.map fun t ↦ t.1).sum = 0 ∧ (W.map fun t ↦ t.1 * t.2.1).sum = 0 ∧
  (W.map fun t ↦ t.1 * t.2.2).sum = 0 ∧ (W.map fun t ↦ t.1 * t.2.1 ^ 2).sum = 0 ∧
  (W.map fun t ↦ t.1 * t.2.2 ^ 2).sum = 0 ∧ (W.map fun t ↦ t.1 * t.2.1 * t.2.2).sum = 4 ∧
  (W.map fun t ↦ t.1 * t.2.1 ^ 3).sum = 0 ∧ (W.map fun t ↦ t.1 * t.2.1 ^ 2 * t.2.2).sum = 0 ∧
  (W.map fun t ↦ t.1 * t.2.1 * t.2.2 ^ 2).sum = 0 ∧ (W.map fun t ↦ t.1 * t.2.2 ^ 3).sum = 0

private lemma sum_stencil_taylor_poly {fx : ℝ → ℝ → ℝ}
    (hfx : ContDiff ℝ 3 (Function.uncurry fx)) (x y cx cy : ℝ)
    (W : List (ℝ × ℝ × ℝ)) (hm : MixedMoments W) (h : ℝ) :
    (W.map fun t ↦ t.1 * ∑ r ∈ Finset.range 4, ((r.factorial : ℝ)⁻¹ * iteratedDeriv r
      (fun s : ℝ ↦ Function.uncurry fx
        ((x, y) + s • (t.2.1 • (cx, (0 : ℝ)) + t.2.2 • ((0 : ℝ), cy)))) (0 : ℝ)) * h ^ r).sum =
      4 * (cx * cy * deriv (fun x' ↦ deriv (fx x') y) x) * h ^ 2 := by
  rcases hm with ⟨h00, h10, h01, h20, h02, h11, h30, h21, h12, h03⟩
  let F := Function.uncurry fx; let e₁ : ℝ × ℝ := (cx, 0); let e₂ : ℝ × ℝ := (0, cy)
  let c (r : ℕ) (s : Finset (Fin r)) : ℝ := ((r.factorial : ℝ)⁻¹ *
    iteratedFDeriv ℝ r F (x, y) (s.piecewise (fun _ ↦ e₁) (fun _ ↦ e₂))) * h ^ r
  have hterm : ∀ r ∈ Finset.range 4, ∀ t : ℝ × ℝ × ℝ, ((r.factorial : ℝ)⁻¹ * iteratedDeriv r
      (fun s : ℝ ↦ F ((x, y) + s • (t.2.1 • e₁ + t.2.2 • e₂))) (0 : ℝ)) * h ^ r =
      ∑ s : Finset (Fin r), (t.2.1 ^ s.card * t.2.2 ^ (r - s.card)) * c r s := fun r hr t ↦ by
    rw [iteratedDeriv_comp_add_smul (n := 3) hfx (x, y) _ r
      (by rw [Finset.mem_range] at hr; omega) (0 : ℝ), zero_smul, add_zero,
      iteratedFDeriv_apply_linear_comb, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ ↦ by dsimp [c]; ring
  have hexpand : ∀ W' : List (ℝ × ℝ × ℝ), (W'.map fun t ↦ t.1 * ∑ r ∈ Finset.range 4,
        ∑ s : Finset (Fin r), (t.2.1 ^ s.card * t.2.2 ^ (r - s.card)) * c r s).sum =
      ∑ r ∈ Finset.range 4, ∑ s : Finset (Fin r),
        (W'.map fun t ↦ t.1 * (t.2.1 ^ s.card * t.2.2 ^ (r - s.card))).sum * c r s := by
    intro W'; induction W' with
    | nil => simp
    | cons t W' ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ ↦ by ring
  have hcongr : (W.map fun t ↦ t.1 * ∑ r ∈ Finset.range 4, ((r.factorial : ℝ)⁻¹ * iteratedDeriv r
        (fun s : ℝ ↦ F ((x, y) + s • (t.2.1 • e₁ + t.2.2 • e₂))) (0 : ℝ)) * h ^ r) =
      W.map fun t ↦ t.1 * ∑ r ∈ Finset.range 4,
        ∑ s : Finset (Fin r), (t.2.1 ^ s.card * t.2.2 ^ (r - s.card)) * c r s :=
    List.map_congr_left fun t _ ↦ by
      congr 1; exact Finset.sum_congr rfl fun r hr ↦ hterm r hr t
  dsimp only [F, e₁, e₂] at hcongr ⊢
  rw [hcongr, hexpand, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  have h0 : ∑ s : Finset (Fin 0),
      (W.map fun t ↦ t.1 * (t.2.1 ^ s.card * t.2.2 ^ (0 - s.card))).sum * c 0 s = 0 :=
    Finset.sum_eq_zero fun s _ ↦ by simp [Finset.eq_empty_of_isEmpty s, h00]
  have h1 : ∑ s : Finset (Fin 1),
      (W.map fun t ↦ t.1 * (t.2.1 ^ s.card * t.2.2 ^ (1 - s.card))).sum * c 1 s = 0 :=
    Finset.sum_eq_zero fun s _ ↦ by
      have hle : s.card ≤ 1 := by simpa using s.card_le_univ
      rcases (by omega : s.card = 0 ∨ s.card = 1) with hc | hc <;> simp [hc, h01, h10]
  have h3 : ∑ s : Finset (Fin 3),
      (W.map fun t ↦ t.1 * (t.2.1 ^ s.card * t.2.2 ^ (3 - s.card))).sum * c 3 s = 0 :=
    Finset.sum_eq_zero fun s _ ↦ by
      have hle : s.card ≤ 3 := by simpa using s.card_le_univ
      have h12' : (W.map fun t ↦ t.1 * (t.2.1 * t.2.2 ^ 2)).sum = 0 := by
        simpa only [mul_assoc] using h12
      have h21' : (W.map fun t ↦ t.1 * (t.2.1 ^ 2 * t.2.2)).sum = 0 := by
        simpa only [mul_assoc] using h21
      rcases (by omega : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 ∨ s.card = 3) with
        hc | hc | hc | hc <;> simp [hc, h03, h12', h21', h30]
  rw [h0, h1, h3, zero_add, add_zero]
  have hfin2 : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, Finset.univ} := by decide
  have hp0 : (({0} : Finset (Fin 2)).piecewise (fun _ ↦ e₁) (fun _ ↦ e₂)) =
      ![(cx, 0), (0, cy)] := by funext i; fin_cases i <;> rfl
  have hp1 : (({1} : Finset (Fin 2)).piecewise (fun _ ↦ e₁) (fun _ ↦ e₂)) =
      ![(0, cy), (cx, 0)] := by funext i; fin_cases i <;> rfl
  have hsymm : iteratedFDeriv ℝ 2 F (x, y) ![(0, cy), (cx, 0)] =
      iteratedFDeriv ℝ 2 F (x, y) ![(cx, 0), (0, cy)] := by
    rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_zero]
    have hca : ContDiffAt ℝ 3 F (x, y) := hfx.contDiffAt
    exact (ContDiffAt.isSymmSndFDerivAt hca (by norm_num)).eq _ _
  have h11' : (W.map fun t ↦ t.1 * (t.2.1 * t.2.2)).sum = 4 := by simpa only [mul_assoc] using h11
  rw [hfin2, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [c, Finset.card_empty, pow_zero, tsub_zero, one_mul, h02, zero_mul,
    Finset.card_singleton, pow_one, show 2 - 1 = 1 by rfl, h11', hp0, hp1, hsymm,
    Finset.card_univ, Fintype.card_fin, tsub_self, mul_one, h20, add_zero]
  rw [iteratedFDeriv_two_apply_basis (hfx.of_le (by norm_num)) x y cx cy]
  norm_num [Nat.factorial]; ring

private lemma stencil_taylor_residual_eq {fx : ℝ → ℝ → ℝ}
    (hfx : ContDiff ℝ 3 (Function.uncurry fx)) (x y cx cy : ℝ)
    (W : List (ℝ × ℝ × ℝ)) (hm : MixedMoments W) (h : ℝ) :
    (W.map fun t ↦ t.1 * fx (x + t.2.1 * (cx * h)) (y + t.2.2 * (cy * h))).sum -
      deriv (fun x' ↦ deriv (fx x') y) x * (4 * cx * cy * h ^ 2) =
    (W.map fun t ↦ t.1 * (fx (x + t.2.1 * (cx * h)) (y + t.2.2 * (cy * h)) -
      ∑ r ∈ Finset.range 4, ((r.factorial : ℝ)⁻¹ * iteratedDeriv r (fun s : ℝ ↦
        Function.uncurry fx ((x, y) + s • (t.2.1 • (cx, (0 : ℝ)) + t.2.2 • ((0 : ℝ), cy))))
          (0 : ℝ)) * h ^ r)).sum := by
  have hpoly := sum_stencil_taylor_poly hfx x y cx cy W hm h
  have hsplit : ∀ L' : List (ℝ × ℝ × ℝ), (L'.map fun t ↦ t.1 * (fx (x + t.2.1 * (cx * h))
        (y + t.2.2 * (cy * h)) - ∑ r ∈ Finset.range 4, ((r.factorial : ℝ)⁻¹ * iteratedDeriv r
          (fun s : ℝ ↦ Function.uncurry fx
            ((x, y) + s • (t.2.1 • (cx, (0 : ℝ)) + t.2.2 • ((0 : ℝ), cy)))) (0 : ℝ)) *
              h ^ r)).sum =
      (L'.map fun t ↦ t.1 * fx (x + t.2.1 * (cx * h)) (y + t.2.2 * (cy * h))).sum -
      (L'.map fun t ↦ t.1 * ∑ r ∈ Finset.range 4, ((r.factorial : ℝ)⁻¹ * iteratedDeriv r
        (fun s : ℝ ↦ Function.uncurry fx
          ((x, y) + s • (t.2.1 • (cx, (0 : ℝ)) + t.2.2 • ((0 : ℝ), cy)))) (0 : ℝ)) *
            h ^ r).sum := by
    intro L'; induction L' with
    | nil => simp
    | cons t L' ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  rw [hsplit W, hpoly]; ring

private lemma stencil_arg_eq (fx : ℝ → ℝ → ℝ) (x y cx cy a b h : ℝ) :
    fx (x + a * (cx * h)) (y + b * (cy * h)) = Function.uncurry fx
      ((x, y) + (0 + 1 * h) • (a • (cx, (0 : ℝ)) + b • ((0 : ℝ), cy))) := by
  have harg : (x, y) + (0 + 1 * h) • (a • (cx, (0 : ℝ)) + b • ((0 : ℝ), cy)) =
      (x + a * (cx * h), y + b * (cy * h)) := by ext <;> simp <;> ring
  exact congrArg (Function.uncurry fx) harg.symm

private lemma isBigO_list_sum {α : Type*} {l : Filter α} {g : α → ℝ} :
    ∀ L : List (α → ℝ), (∀ f ∈ L, f =O[l] g) → (fun x ↦ (L.map (fun f ↦ f x)).sum) =O[l] g
  | [], _ => by simpa using Asymptotics.isBigO_zero g l
  | f :: L, h => by
    simp only [List.map_cons, List.sum_cons]
    exact (h f (by simp)).add (isBigO_list_sum L fun f' hf' ↦ h f' (by simp [hf']))

private lemma isLittleO_list_sum {α : Type*} {l : Filter α} {g : α → ℝ} :
    ∀ L : List (α → ℝ), (∀ f ∈ L, f =o[l] g) → (fun x ↦ (L.map (fun f ↦ f x)).sum) =o[l] g
  | [], _ => by simp
  | f :: L, h => by
    simp only [List.map_cons, List.sum_cons]
    exact (h f (by simp)).add (isLittleO_list_sum L fun f' hf' ↦ h f' (by simp [hf']))

private noncomputable def stencilTaylorRem (fx : ℝ → ℝ → ℝ) (x y cx cy : ℝ)
    (t : ℝ × ℝ × ℝ) (h : ℝ) : ℝ :=
  t.1 * (fx (x + t.2.1 * (cx * h)) (y + t.2.2 * (cy * h)) -
    ∑ r ∈ Finset.range 4, ((r.factorial : ℝ)⁻¹ * iteratedDeriv r (fun s : ℝ ↦ Function.uncurry fx
      ((x, y) + s • (t.2.1 • (cx, (0 : ℝ)) + t.2.2 • ((0 : ℝ), cy)))) (0 : ℝ)) * h ^ r)

private lemma stencilTaylorRem_isBigO {fx : ℝ → ℝ → ℝ}
    (hfx : ContDiff ℝ 4 (Function.uncurry fx)) (x y cx cy : ℝ) (t : ℝ × ℝ × ℝ) :
    stencilTaylorRem fx x y cx cy t =O[𝓝 0] (fun h ↦ h ^ 4) := by
  have hcd : ContDiff ℝ (3 + 1) (fun s : ℝ ↦ Function.uncurry fx
      ((x, y) + s • (t.2.1 • (cx, (0 : ℝ)) + t.2.2 • ((0 : ℝ), cy)))) :=
    hfx.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  refine ((taylor_shift_isBigO (N := 3) hcd 0 1).const_mul_left t.1).congr_left fun h ↦ ?_
  simp only [stencilTaylorRem, stencil_arg_eq fx x y cx cy t.2.1 t.2.2 h, one_mul]

private lemma stencilTaylorRem_isLittleO {fx : ℝ → ℝ → ℝ}
    (hfx : ContDiff ℝ 3 (Function.uncurry fx)) (x y cx cy : ℝ) (t : ℝ × ℝ × ℝ) :
    stencilTaylorRem fx x y cx cy t =o[𝓝 0] (fun h ↦ h ^ 3) := by
  have hcd : ContDiff ℝ 3 (fun s : ℝ ↦ Function.uncurry fx
      ((x, y) + s • (t.2.1 • (cx, (0 : ℝ)) + t.2.2 • ((0 : ℝ), cy)))) :=
    hfx.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  refine ((taylor_shift_isLittleO (N := 3) hcd 0 1).const_mul_left t.1).congr_left fun h ↦ ?_
  simp only [stencilTaylorRem, stencil_arg_eq fx x y cx cy t.2.1 t.2.2 h, one_mul]

private lemma mixed_stencil_isBigO {fx : ℝ → ℝ → ℝ}
    (hfx : ContDiff ℝ 4 (Function.uncurry fx)) {cx cy : ℝ} (hcx : cx ≠ 0) (hcy : cy ≠ 0)
    (x y : ℝ) (op : ℝ → ℝ → (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ) (W : List (ℝ × ℝ × ℝ)) (hm : MixedMoments W)
    (hop : ∀ h : ℝ, h ≠ 0 → op (cx * h) (cy * h) fx x y = (W.map fun t ↦
      t.1 * fx (x + t.2.1 * (cx * h)) (y + t.2.2 * (cy * h))).sum / (4 * (cx * h) * (cy * h))) :
    (fun h : ℝ ↦ op (cx * h) (cy * h) fx x y - deriv (fun x' ↦ deriv (fx x') y) x) =O[𝓝[≠] 0]
      (fun h ↦ h ^ 2) := by
  have hsum_O : (fun h : ℝ ↦ (W.map fun t ↦ t.1 * fx (x + t.2.1 * (cx * h))
      (y + t.2.2 * (cy * h))).sum - deriv (fun x' ↦ deriv (fx x') y) x * (4 * cx * cy * h ^ 2))
      =O[𝓝 0] (fun h ↦ h ^ 4) :=
    (isBigO_list_sum (W.map fun t h ↦ stencilTaylorRem fx x y cx cy t h) fun f hf ↦ by
      rcases List.mem_map.mp hf with ⟨t, _, rfl⟩
      exact stencilTaylorRem_isBigO hfx x y cx cy t).congr_left fun h ↦ by
        have hres := stencil_taylor_residual_eq (hfx.of_le (by norm_num)) x y cx cy W hm h
        simp only [List.map_map, Function.comp_def, stencilTaylorRem] at hres ⊢; exact hres.symm
  have hc4 : 4 * cx * cy ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hcx) hcy
  simpa only [show (4 - 2 : ℕ) = 2 by rfl] using
    isBigO_div_pow (c := 4 * cx * cy) (k := 2) (m := 4) (by omega) (fun h hh ↦ by
      rw [hop h hh, show 4 * (cx * h) * (cy * h) = 4 * cx * cy * h ^ 2 by ring, sub_div,
        mul_div_cancel_right₀ _ (mul_ne_zero hc4 (pow_ne_zero 2 hh))]) hsum_O

private lemma mixed_stencil_isLittleO_contDiff_three {fx : ℝ → ℝ → ℝ}
    (hfx : ContDiff ℝ 3 (Function.uncurry fx)) {cx cy : ℝ} (hcx : cx ≠ 0) (hcy : cy ≠ 0)
    (x y : ℝ) (op : ℝ → ℝ → (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ) (W : List (ℝ × ℝ × ℝ)) (hm : MixedMoments W)
    (hop : ∀ h : ℝ, h ≠ 0 → op (cx * h) (cy * h) fx x y = (W.map fun t ↦
      t.1 * fx (x + t.2.1 * (cx * h)) (y + t.2.2 * (cy * h))).sum / (4 * (cx * h) * (cy * h))) :
    (fun h : ℝ ↦ op (cx * h) (cy * h) fx x y - deriv (fun x' ↦ deriv (fx x') y) x) =o[𝓝[≠] 0]
      id := by
  have hsum_o : (fun h : ℝ ↦ (W.map fun t ↦ t.1 * fx (x + t.2.1 * (cx * h))
      (y + t.2.2 * (cy * h))).sum - deriv (fun x' ↦ deriv (fx x') y) x * (4 * cx * cy * h ^ 2))
      =o[𝓝 0] (fun h ↦ h ^ 3) :=
    (isLittleO_list_sum (W.map fun t h ↦ stencilTaylorRem fx x y cx cy t h) fun f hf ↦ by
      rcases List.mem_map.mp hf with ⟨t, _, rfl⟩
      exact stencilTaylorRem_isLittleO hfx x y cx cy t).congr_left fun h ↦ by
        have hres := stencil_taylor_residual_eq hfx x y cx cy W hm h
        simp only [List.map_map, Function.comp_def, stencilTaylorRem] at hres ⊢; exact hres.symm
  have hc4 : 4 * cx * cy ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hcx) hcy
  exact (isLittleO_div_pow (q := fun h ↦ op (cx * h) (cy * h) fx x y)
    (c := 4 * cx * cy) (k := 2) (m := 3) (by omega) (fun h hh ↦ by
      rw [hop h hh, show 4 * (cx * h) * (cy * h) = 4 * cx * cy * h ^ 2 by ring, sub_div,
        mul_div_cancel_right₀ _ (mul_ne_zero hc4 (pow_ne_zero 2 hh))])
    hsum_o).congr_right fun _ ↦ by simp [id]

private def weightsSouthInterior : List (ℝ × ℝ × ℝ) :=
  [(-1, 1, 2), (4, 1, 1), (-3, 1, 0), (1, -1, 2), (-4, -1, 1), (3, -1, 0)]
private def weightsSWCorner : List (ℝ × ℝ × ℝ) :=
  [(1, 2, 2), (-4, 2, 1), (3, 2, 0), (-4, 1, 2), (16, 1, 1), (-12, 1, 0),
   (3, 0, 2), (-12, 0, 1), (9, 0, 0)]
private def weightsSECorner : List (ℝ × ℝ × ℝ) :=
  [(-3, 0, 2), (12, 0, 1), (-9, 0, 0), (4, -1, 2), (-16, -1, 1), (12, -1, 0),
   (-1, -2, 2), (4, -2, 1), (-3, -2, 0)]

private lemma weightsSouthInterior_moments : MixedMoments weightsSouthInterior := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [weightsSouthInterior]
private lemma weightsSWCorner_moments : MixedMoments weightsSWCorner := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [weightsSWCorner]
private lemma weightsSECorner_moments : MixedMoments weightsSECorner := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [weightsSECorner]

private lemma fdMixedSouthInterior_weights (dx dy : ℝ) (fx : ℝ → ℝ → ℝ) (x y : ℝ) :
    fdMixedSouthInterior dx dy fx x y = (weightsSouthInterior.map
      fun t ↦ t.1 * fx (x + t.2.1 * dx) (y + t.2.2 * dy)).sum / (4 * dx * dy) := by
  simp only [fdMixedSouthInterior_apply, weightsSouthInterior, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil]; ring_nf

private lemma fdMixedSWCorner_weights (dx dy : ℝ) (fx : ℝ → ℝ → ℝ) (x y : ℝ) :
    fdMixedSWCorner dx dy fx x y = (weightsSWCorner.map
      fun t ↦ t.1 * fx (x + t.2.1 * dx) (y + t.2.2 * dy)).sum / (4 * dx * dy) := by
  simp only [fdMixedSWCorner_apply, weightsSWCorner, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil]; ring_nf

private lemma fdMixedSECorner_weights (dx dy : ℝ) (fx : ℝ → ℝ → ℝ) (x y : ℝ) :
    fdMixedSECorner dx dy fx x y = (weightsSECorner.map
      fun t ↦ t.1 * fx (x + t.2.1 * dx) (y + t.2.2 * dy)).sum / (4 * dx * dy) := by
  simp only [fdMixedSECorner_apply, weightsSECorner, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil]; ring_nf

/-- Second-order $\mathcal{O}(h^2)$ convergence of `fdMixedSouthInterior` along
$(c_x h, c_y h)$ for $f_x \in C^4(\mathbb{R}^2)$. -/
theorem fdMixedSouthInterior_sub_mixedDeriv_isBigO {fx : ℝ → ℝ → ℝ}
    (hfx : ContDiff ℝ 4 (Function.uncurry fx)) {cx cy : ℝ} (hcx : cx ≠ 0) (hcy : cy ≠ 0)
    (x y : ℝ) :
    (fun h : ℝ ↦ fdMixedSouthInterior (cx * h) (cy * h) fx x y -
      deriv (fun x' ↦ deriv (fx x') y) x) =O[𝓝[≠] 0] (fun h ↦ h ^ 2) :=
  mixed_stencil_isBigO hfx hcx hcy x y fdMixedSouthInterior weightsSouthInterior
    weightsSouthInterior_moments (fun _ _ ↦ fdMixedSouthInterior_weights _ _ fx x y)

/-- Second-order $\mathcal{O}(h^2)$ convergence of the repaired `fdMixedSWCorner` along
$(c_x h, c_y h)$ for $f_x \in C^4(\mathbb{R}^2)$. -/
theorem fdMixedSWCorner_sub_mixedDeriv_isBigO {fx : ℝ → ℝ → ℝ}
    (hfx : ContDiff ℝ 4 (Function.uncurry fx)) {cx cy : ℝ} (hcx : cx ≠ 0) (hcy : cy ≠ 0)
    (x y : ℝ) :
    (fun h : ℝ ↦ fdMixedSWCorner (cx * h) (cy * h) fx x y -
      deriv (fun x' ↦ deriv (fx x') y) x) =O[𝓝[≠] 0] (fun h ↦ h ^ 2) :=
  mixed_stencil_isBigO hfx hcx hcy x y fdMixedSWCorner weightsSWCorner
    weightsSWCorner_moments (fun _ _ ↦ fdMixedSWCorner_weights _ _ fx x y)

/-- Second-order $\mathcal{O}(h^2)$ convergence of `fdMixedSECorner` along
$(c_x h, c_y h)$ for $f_x \in C^4(\mathbb{R}^2)$. -/
theorem fdMixedSECorner_sub_mixedDeriv_isBigO {fx : ℝ → ℝ → ℝ}
    (hfx : ContDiff ℝ 4 (Function.uncurry fx)) {cx cy : ℝ} (hcx : cx ≠ 0) (hcy : cy ≠ 0)
    (x y : ℝ) :
    (fun h : ℝ ↦ fdMixedSECorner (cx * h) (cy * h) fx x y -
      deriv (fun x' ↦ deriv (fx x') y) x) =O[𝓝[≠] 0] (fun h ↦ h ^ 2) :=
  mixed_stencil_isBigO hfx hcx hcy x y fdMixedSECorner weightsSECorner
    weightsSECorner_moments (fun _ _ ↦ fdMixedSECorner_weights _ _ fx x y)

/-- Little-o first-order $o(h)$ convergence of `fdMixedSouthInterior` when $f_x \in C^3$
(matching $u \in C^4$ with $f_x = \partial_x u$). -/
theorem fdMixedSouthInterior_sub_mixedDeriv_isLittleO_of_contDiff_three {fx : ℝ → ℝ → ℝ}
    (hfx : ContDiff ℝ 3 (Function.uncurry fx)) {cx cy : ℝ} (hcx : cx ≠ 0) (hcy : cy ≠ 0)
    (x y : ℝ) :
    (fun h : ℝ ↦ fdMixedSouthInterior (cx * h) (cy * h) fx x y -
      deriv (fun x' ↦ deriv (fx x') y) x) =o[𝓝[≠] 0] id :=
  mixed_stencil_isLittleO_contDiff_three hfx hcx hcy x y fdMixedSouthInterior weightsSouthInterior
    weightsSouthInterior_moments (fun _ _ ↦ fdMixedSouthInterior_weights _ _ fx x y)

/-- Little-o first-order $o(h)$ convergence of `fdMixedSWCorner` when $f_x \in C^3$. -/
theorem fdMixedSWCorner_sub_mixedDeriv_isLittleO_of_contDiff_three {fx : ℝ → ℝ → ℝ}
    (hfx : ContDiff ℝ 3 (Function.uncurry fx)) {cx cy : ℝ} (hcx : cx ≠ 0) (hcy : cy ≠ 0)
    (x y : ℝ) :
    (fun h : ℝ ↦ fdMixedSWCorner (cx * h) (cy * h) fx x y -
      deriv (fun x' ↦ deriv (fx x') y) x) =o[𝓝[≠] 0] id :=
  mixed_stencil_isLittleO_contDiff_three hfx hcx hcy x y fdMixedSWCorner weightsSWCorner
    weightsSWCorner_moments (fun _ _ ↦ fdMixedSWCorner_weights _ _ fx x y)

/-- Little-o first-order $o(h)$ convergence of `fdMixedSECorner` when $f_x \in C^3$. -/
theorem fdMixedSECorner_sub_mixedDeriv_isLittleO_of_contDiff_three {fx : ℝ → ℝ → ℝ}
    (hfx : ContDiff ℝ 3 (Function.uncurry fx)) {cx cy : ℝ} (hcx : cx ≠ 0) (hcy : cy ≠ 0)
    (x y : ℝ) :
    (fun h : ℝ ↦ fdMixedSECorner (cx * h) (cy * h) fx x y -
      deriv (fun x' ↦ deriv (fx x') y) x) =o[𝓝[≠] 0] id :=
  mixed_stencil_isLittleO_contDiff_three hfx hcx hcy x y fdMixedSECorner weightsSECorner
    weightsSECorner_moments (fun _ _ ↦ fdMixedSECorner_weights _ _ fx x y)

/-- Clairaut symmetry of the mixed partial derivative $\partial_x \partial_y f_x =
\partial_y \partial_x f_x$ for $f_x \in C^2(\mathbb{R}^2)$, proved via
`CentralDifference.deriv_snd_deriv_fst_eq`. -/
theorem mixedDeriv_comm {fx : ℝ → ℝ → ℝ} (hfx : ContDiff ℝ 2 (Function.uncurry fx)) (x y : ℝ) :
    deriv (fun x' ↦ deriv (fx x') y) x = deriv (fun y' ↦ deriv (fun x' ↦ fx x' y') x) y :=
  (CentralDifference.deriv_snd_deriv_fst_eq hfx x y).symm

/-- Connection to the primal PDE solution $u \in C^5(\mathbb{R}^2)$: for
`fx x' y' := deriv (fun s ↦ u s y') x'`, `Function.uncurry fx` is $C^4$ and `fdMixedSouthInterior`
converges at rate $\mathcal{O}(h^2)$ to $\partial_x \partial_y u_x(x, y)$. -/
theorem fdMixedSouthInterior_u_sub_isBigO {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 5 (Function.uncurry u)) {cx cy : ℝ} (hcx : cx ≠ 0) (hcy : cy ≠ 0)
    (x y : ℝ) :
    (fun h : ℝ ↦ fdMixedSouthInterior (cx * h) (cy * h)
        (fun x' y' ↦ deriv (fun s ↦ u s y') x') x y -
      deriv (fun x' ↦ deriv (fun y' ↦ deriv (fun s ↦ u s y') x') y) x) =O[𝓝[≠] 0]
      (fun h ↦ h ^ 2) := by
  have hux : ContDiff ℝ 4 (Function.uncurry fun x' y' ↦ deriv (fun s ↦ u s y') x') := by
    have heq : (Function.uncurry fun x' y' ↦ deriv (fun s ↦ u s y') x') =
        fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry u) p (1, 0) := by
      ext ⟨x', y'⟩
      have hd : DifferentiableAt ℝ (Function.uncurry u) (x', y') :=
        (hu.of_le (by norm_num)).differentiable one_ne_zero (x', y')
      have hc : HasDerivAt (fun s : ℝ ↦ (s, y')) (1, 0) x' :=
        (hasDerivAt_id' x').prodMk (hasDerivAt_const x' y')
      exact (hd.hasFDerivAt.comp_hasDerivAt x' hc).deriv
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp
      (hu.fderiv_right (by norm_num))
  exact fdMixedSouthInterior_sub_mixedDeriv_isBigO hux hcx hcy x y

end MixedConvergence2D

/-! ### 4. Source Erratum Counterexample, $C^3$ Sharpness, and Non-Vacuity Witnesses -/

section ErrataAndWitnesses

/-- Erratum counterexample for the literal south-west corner formula `fdMixedSWCornerUnrepaired`:
on the constant field `fun _ _ ↦ 1`, it evaluates to `-3 / (dx * dy) ≠ 0` whenever `dx ≠ 0` and
`dy ≠ 0`. -/
theorem fdMixedSWCornerUnrepaired_const_one {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0) (x y : ℝ) :
    fdMixedSWCornerUnrepaired dx dy (fun _ _ ↦ 1) x y = -3 / (dx * dy) ∧
      fdMixedSWCornerUnrepaired dx dy (fun _ _ ↦ 1) x y ≠ 0 := by
  have hval : fdMixedSWCornerUnrepaired dx dy (fun _ _ ↦ 1) x y = -3 / (dx * dy) := by
    rw [fdMixedSWCornerUnrepaired_apply]; field_simp [hdx, hdy]; ring
  exact ⟨hval, by rw [hval]; exact div_ne_zero (by norm_num) (mul_ne_zero hdx hdy)⟩

/-- The repaired south-west corner formula `fdMixedSWCorner` annihilates constant fields. -/
theorem fdMixedSWCorner_const_one (dx dy x y : ℝ) :
    fdMixedSWCorner dx dy (fun _ _ ↦ 1) x y = 0 := by rw [fdMixedSWCorner_apply]; ring

/-- Non-vacuity witness: `fdMixedSWCorner` recovers `∂_x ∂_y (x * y^2) = 2 * y` identically
whenever `dx ≠ 0` and `dy ≠ 0`. -/
theorem fdMixedSWCorner_witness_mul_sq {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0) (x y : ℝ) :
    fdMixedSWCorner dx dy (fun u v ↦ u * v ^ 2) x y = 2 * y ∧
      fdMixedSWCorner dx dy (fun u v ↦ u * v ^ 2) x y =
        deriv (fun x' ↦ deriv (fun y' ↦ x' * y' ^ 2) y) x := by
  have hval : fdMixedSWCorner dx dy (fun u v ↦ u * v ^ 2) x y = 2 * y := by
    rw [fdMixedSWCorner_apply]; field_simp [hdx, hdy]; ring
  have hy : ∀ x' : ℝ, deriv (fun y' : ℝ ↦ x' * y' ^ 2) y = 2 * x' * y := fun x' ↦ by
    have heq : (fun y' : ℝ ↦ x' * y' ^ 2) = fun y' ↦ x' * y' ^ 2 + 0 * y' + 0 := by ext; ring
    rw [heq, deriv_quadratic]; ring
  have hd : deriv (fun x' : ℝ ↦ deriv (fun y' : ℝ ↦ x' * y' ^ 2) y) x = 2 * y := by
    simp only [hy]
    have heq : (fun x' : ℝ ↦ 2 * x' * y) = fun x' ↦ 0 * x' ^ 2 + (2 * y) * x' + 0 := by ext; ring
    rw [heq, deriv_quadratic]; ring
  exact ⟨hval, hval.trans hd.symm⟩

private lemma hasDerivAt_pow_succ_mul_sqrt (k : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ s ^ (k + 1) * Real.sqrt s)
      (((k : ℝ) + 3 / 2) * (t ^ k * Real.sqrt t)) t := by
  rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
  · have hev : (fun s : ℝ ↦ s ^ (k + 1) * Real.sqrt s) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (Iio_mem_nhds ht_neg) fun s hs ↦ by
        dsimp only; rw [Real.sqrt_eq_zero'.mpr (le_of_lt hs), mul_zero]
    simpa [Real.sqrt_eq_zero'.mpr ht_neg.le] using
      (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [Real.sqrt_zero, mul_zero, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hlim : Tendsto (fun s : ℝ ↦ s ^ k * Real.sqrt s) (𝓝[≠] 0) (𝓝 0) := by
      have hc : Continuous (fun s : ℝ ↦ s ^ k * Real.sqrt s) :=
        (continuous_pow k).mul Real.continuous_sqrt
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 0)
    simp only [zero_pow (by omega : k + 1 ≠ 0), zero_mul, sub_zero, smul_eq_mul,
      inv_mul_eq_div, zero_add]
    rw [pow_succ', mul_assoc, mul_div_cancel_left₀ _ hs]
  · refine ((hasDerivAt_pow (k + 1) t).mul (Real.hasDerivAt_sqrt ht_pos.ne')).congr_deriv ?_
    field_simp [Real.sqrt_ne_zero'.mpr ht_pos]
    rw [Nat.add_sub_cancel, Real.sq_sqrt ht_pos.le]; push_cast; rw [pow_succ]; ring

private lemma contDiff_three_cube_mul_sqrt : ContDiff ℝ 3 (fun t : ℝ ↦ t ^ 3 * Real.sqrt t) := by
  have hd0 : Differentiable ℝ (fun t : ℝ ↦ t * Real.sqrt t) := fun t ↦ by
    have h := hasDerivAt_pow_succ_mul_sqrt 0 t; simp only [zero_add, pow_one] at h
    exact h.differentiableAt
  have hc1 : ContDiff ℝ 1 (fun t : ℝ ↦ t * Real.sqrt t) := by
    rw [contDiff_one_iff_deriv, show deriv (fun t : ℝ ↦ t * Real.sqrt t) =
      fun t ↦ (3 / 2 : ℝ) * Real.sqrt t from
        funext fun t ↦ by simpa using (hasDerivAt_pow_succ_mul_sqrt 0 t).deriv]
    exact ⟨hd0, continuous_const.mul Real.continuous_sqrt⟩
  have hc2 : ContDiff ℝ 2 (fun t : ℝ ↦ t ^ 2 * Real.sqrt t) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun t ↦ (hasDerivAt_pow_succ_mul_sqrt 1 t).differentiableAt, fun h ↦ by simp at h, ?_⟩
    rw [show deriv (fun t : ℝ ↦ t ^ 2 * Real.sqrt t) = fun t ↦ (5 / 2 : ℝ) * (t * Real.sqrt t)
      from funext fun t ↦ by rw [(hasDerivAt_pow_succ_mul_sqrt 1 t).deriv]; norm_num]
    exact hc1.const_smul (5 / 2 : ℝ)
  rw [show (3 : WithTop ℕ∞) = 2 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_pow_succ_mul_sqrt 2 t).differentiableAt, fun h ↦ by simp at h, ?_⟩
  rw [show deriv (fun t : ℝ ↦ t ^ 3 * Real.sqrt t) = fun t ↦ (7 / 2 : ℝ) * (t ^ 2 * Real.sqrt t)
    from funext fun t ↦ by rw [(hasDerivAt_pow_succ_mul_sqrt 2 t).deriv]; norm_num]
  exact hc2.const_smul (7 / 2 : ℝ)

/-- Sharpness witness for the $C^4$ hypothesis: there exists $f_x \in C^3(\mathbb{R}^2)$ such
that `fdMixedSouthInterior h h fx 0 0 - ∂_x ∂_y fx 0 0` is not $\mathcal{O}(h^2)$ as
$h \to 0$, $h \ne 0$. -/
theorem exists_contDiff_three_not_fdMixedSouthInterior_isBigO_sq :
    ∃ fx : ℝ → ℝ → ℝ, ContDiff ℝ 3 (Function.uncurry fx) ∧
      ¬ (fun h : ℝ ↦ fdMixedSouthInterior h h fx 0 0 -
        deriv (fun x' ↦ deriv (fx x') 0) 0) =O[𝓝[≠] 0] (fun h ↦ h ^ 2) := by
  let g : ℝ → ℝ := fun t ↦ t ^ 3 * Real.sqrt t
  let fx : ℝ → ℝ → ℝ := fun x y ↦ g (x + y)
  refine ⟨fx, contDiff_three_cube_mul_sqrt.comp (contDiff_fst.add contDiff_snd), fun hO ↦ ?_⟩
  have hderiv0 : deriv (fun x' ↦ deriv (fx x') 0) 0 = 0 := by
    have hy : ∀ x' : ℝ, deriv (fx x') 0 = (7 / 2 : ℝ) * (x' ^ 2 * Real.sqrt x') := fun x' ↦ by
      have hcomp : HasDerivAt ((fun s : ℝ ↦ s ^ 3 * Real.sqrt s) ∘ (fun y' ↦ x' + y'))
          ((7 / 2 : ℝ) * (x' ^ 2 * Real.sqrt x')) 0 := by
        have h1 := (hasDerivAt_pow_succ_mul_sqrt 2 (x' + 0)).comp 0 ((hasDerivAt_id 0).const_add x')
        convert h1 using 1; norm_num
      simpa [fx, g, Function.comp_def] using hcomp.deriv
    simp only [hy]
    simpa [Real.sqrt_zero] using ((hasDerivAt_pow_succ_mul_sqrt 1 0).const_mul (7 / 2 : ℝ)).deriv
  let K : ℝ := (-27 * Real.sqrt 3 + 32 * Real.sqrt 2 - 2) / 4
  have hK_lt : K < -1 / 2 := by
    have hsq : (32 * Real.sqrt 2) ^ 2 < (27 * Real.sqrt 3) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num
    have hlt : 32 * Real.sqrt 2 < 27 * Real.sqrt 3 := by
      nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg 3]
    linarith [show K = (-27 * Real.sqrt 3 + 32 * Real.sqrt 2 - 2) / 4 from rfl]
  have heval : ∀ h : ℝ, 0 < h → fdMixedSouthInterior h h fx 0 0 = K * h * Real.sqrt h :=
    fun h hh ↦ by
      rw [fdMixedSouthInterior_apply]
      simp only [fx, g, zero_add, zero_sub, show h + 2 * h = 3 * h by ring,
        show h + h = 2 * h by ring, show -h + 2 * h = h by ring, show -h + h = 0 by ring,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3) h,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) h,
        Real.sqrt_eq_zero'.mpr (by linarith : -h ≤ 0), Real.sqrt_zero, mul_zero, sub_zero, add_zero]
      field_simp [hh.ne']; ring
  obtain ⟨C, hC_pos, hC⟩ := hO.exists_pos
  obtain ⟨δ, hδpos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp hC.bound
  let ε : ℝ := min (δ / 2) (1 / (16 * (C + 1) ^ 2))
  have hε_pos : 0 < ε := by positivity
  have hbd : ‖fdMixedSouthInterior ε ε fx 0 0 - 0‖ ≤ C * ‖ε ^ 2‖ := by
    have h0 : ‖fdMixedSouthInterior ε ε fx 0 0 - deriv (fun x' ↦ deriv (fx x') 0) 0‖ ≤
        C * ‖ε ^ 2‖ :=
      hδ ⟨by rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hε_pos.le]
             exact (min_le_left _ _).trans_lt (half_lt_self hδpos), hε_pos.ne'⟩
    rwa [show deriv (fun x' ↦ deriv (fx x') 0) 0 = 0 from hderiv0] at h0
  rw [sub_zero, heval ε hε_pos, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (pow_pos hε_pos 2), abs_mul, abs_mul, abs_of_pos hε_pos,
    abs_of_nonneg (Real.sqrt_nonneg ε), abs_of_neg (by linarith)] at hbd
  have hle_sqrt : -K ≤ C * Real.sqrt ε := by
    have hsq : ε * Real.sqrt ε * Real.sqrt ε = ε ^ 2 := by
      rw [mul_assoc, Real.mul_self_sqrt hε_pos.le, sq]
    have hmul : -K * ε * Real.sqrt ε ≤ C * (ε * Real.sqrt ε * Real.sqrt ε) := by rw [hsq]; exact hbd
    have hpos_e : 0 < ε * Real.sqrt ε := mul_pos hε_pos (Real.sqrt_pos.mpr hε_pos)
    nlinarith
  have hsqrt_le : Real.sqrt ε ≤ 1 / (4 * (C + 1)) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 1 / (4 * (C + 1)))]
    exact Real.sqrt_le_sqrt ((min_le_right _ _).trans_eq (by field_simp; ring))
  have hfinal : -K ≤ C / (4 * (C + 1)) :=
    hle_sqrt.trans (by rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hsqrt_le hC_pos.le)
  have hlt1 : C / (4 * (C + 1)) < 1 / 4 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  linarith

end ErrataAndWitnesses

end Papers.arxiv_2410_02927
