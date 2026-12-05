module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Apel, Philipp Zilk, "Isogeometric
   analysis of the Laplace eigenvalue problem on circular sectors: Regularity properties, graded
   meshes & variational crimes", arXiv:2402.16589, https://arxiv.org/abs/2402.16589, DOI:
   https://doi.org/10.1016/j.camwa.2024.09.018. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2402.16589/README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.BesselInterlacing
public import Papers.arxiv_2402_16589.SectorGeometry

import Mathlib.Data.Nat.Pairing

/-!
# Analytical Eigenmodes and Eigenvalues on Circular Sectors

This module formalizes Section 2.2 (and the explicit half-integer slit-disk formulas of
Section 2.4) of T. Apel and P. Zilk, *Isogeometric analysis of the Laplace eigenvalue problem on
circular sectors: Regularity properties, graded meshes & variational crimes* (`arXiv:2402.16589`):
angular and radial separation-of-variables ODEs (`\label{EquationForPhi}`, `\label{EquationForR}`,
`\label{eq: Bessel's equation}`), Remark 1 angular derivative bounds, exact polar and Cartesian
eigenfunctions (`\label{eq: formula eigenfunctions}`, `\label{eq: formula eigenvalues}`), smooth
integer-order identification with `Real.unitDiskBesselCosMode`, half-integer slit-disk roots
$\mu_{1/2, m} = m\pi$, zero interlacing, divergence, and the ascending spectrum enumeration
`sectorSortedEigenfreq` and `sectorSortedEigenvalue` (`\label{eq: sequence of eigenvalues}`).

## Main declarations

* `Papers.«arxiv-2402.16589».angularEigenvalue`, `Papers.«arxiv-2402.16589».angularEigenmode`,
  `Papers.«arxiv-2402.16589».angularEigenmode_ode`,
  `Papers.«arxiv-2402.16589».abs_iteratedDeriv_angularEigenmode_le`.
* `Papers.«arxiv-2402.16589».sectorEigenfreq`, `Papers.«arxiv-2402.16589».sectorEigenvalue`,
  `Papers.«arxiv-2402.16589».radialEigenmode`, `Papers.«arxiv-2402.16589».radialEigenmode_ode`.
* `Papers.«arxiv-2402.16589».sectorEigenfunctionPolar`,
  `Papers.«arxiv-2402.16589».sectorEigenfunction`,
  `Papers.«arxiv-2402.16589».sectorEigenfunction_eq_unitDiskBesselCosMode`,
  `Papers.«arxiv-2402.16589».sectorEigenfreq_two_pi_one`.
* `Papers.«arxiv-2402.16589».finite_sectorEigenfreq_le`,
  `Papers.«arxiv-2402.16589».sectorSortedMode`,
  `Papers.«arxiv-2402.16589».sectorSortedEigenfreq`,
  `Papers.«arxiv-2402.16589».sectorSortedEigenvalue`.

## Source correspondence

In `2024_ApelZilk_CAMWA_preprint.tex` (`arXiv:2402.16589`):

* Section 2.2 (`\label{EquationForR}`, `\label{EquationForPhi}`, `\label{eq: Bessel's equation}`,
  `\label{eq: formula eigenfunctions}`, `\label{eq: formula eigenvalues}`,
  `\label{eq: sequence of eigenvalues}`, lines 253–320): `angularEigenvalue`, `angularEigenmode`,
  `sectorEigenfreq`, `sectorEigenvalue`, `radialEigenmode`, `sectorEigenfunctionPolar`,
  `sectorEigenfunction`, `sectorSortedEigenfreq`, `sectorSortedEigenvalue`.
* Section 2.3 Remark 1 (`\label{remark: product form of eigenfunctions}`,
  `\label{eq: product representation of the eigenfunctions}`, lines 325–333 & 427–432):
  `abs_iteratedDeriv_angularEigenmode_le`, `sectorEigenfunction_zero`.
* Section 2.4 (lines 500–531): `sectorOrder_two_pi`, `besselJOrderZero_one_half`,
  `sectorEigenfreq_two_pi_one`, `besselJ_sectorOrder_two_pi_one`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal Topology

namespace Papers.arxiv_2402_16589

/-! ### Angular Sturm–Liouville problem and uniform derivative bounds -/

section AngularODE

/-- Angular separation constant `σ_k = ν_k² = (k π / ω)²` of the circular sector. -/
def angularEigenvalue (ω : ℝ) (k : ℕ) : ℝ := (sectorOrder ω k) ^ 2

/-- Unapplied unfolding of `angularEigenvalue`. -/
theorem angularEigenvalue_def :
    angularEigenvalue = fun (ω : ℝ) (k : ℕ) ↦ (sectorOrder ω k) ^ 2 := by rfl

@[simp, grind =]
theorem angularEigenvalue_apply (ω : ℝ) (k : ℕ) :
    angularEigenvalue ω k = (sectorOrder ω k) ^ 2 := by rfl

/-- Vanishing of `angularEigenvalue` at `k = 0`. -/
theorem angularEigenvalue_zero (ω : ℝ) : angularEigenvalue ω 0 = 0 := by
  simp [angularEigenvalue_apply]

/-- Nonnegativity of `angularEigenvalue`. -/
theorem angularEigenvalue_nonneg (ω : ℝ) (k : ℕ) : 0 ≤ angularEigenvalue ω k :=
  sq_nonneg (sectorOrder ω k)

/-- Strict positivity of `angularEigenvalue ω k` for `0 < ω` and `0 < k`. -/
theorem angularEigenvalue_pos {ω : ℝ} (hω : 0 < ω) {k : ℕ} (hk : 0 < k) :
    0 < angularEigenvalue ω k :=
  pow_pos (sectorOrder_pos hω hk) 2

/-- Angular eigenmode `Φ_k(φ) = cos(ν_k φ)` satisfying Neumann conditions at `φ = 0` and `φ = ω`. -/
def angularEigenmode (ω : ℝ) (k : ℕ) (φ : ℝ) : ℝ := Real.cos (sectorOrder ω k * φ)

/-- Unapplied unfolding of `angularEigenmode`. -/
theorem angularEigenmode_def :
    angularEigenmode = fun (ω : ℝ) (k : ℕ) (φ : ℝ) ↦ Real.cos (sectorOrder ω k * φ) := by rfl

@[simp, grind =]
theorem angularEigenmode_apply (ω : ℝ) (k : ℕ) (φ : ℝ) :
    angularEigenmode ω k φ = Real.cos (sectorOrder ω k * φ) := by rfl

/-- At `k = 0`, the angular eigenmode is identically `1`. -/
theorem angularEigenmode_zero_order (ω φ : ℝ) : angularEigenmode ω 0 φ = 1 := by
  simp [angularEigenmode_apply]

/-- Smoothness (`C^∞`) of `angularEigenmode ω k` on all of `ℝ`. -/
@[fun_prop]
theorem contDiff_angularEigenmode {n : WithTop ℕ∞} (ω : ℝ) (k : ℕ) :
    ContDiff ℝ n (angularEigenmode ω k) := by
  rw [show angularEigenmode ω k = fun φ : ℝ ↦ Real.cos (sectorOrder ω k * φ) from
    funext (angularEigenmode_apply ω k)]
  fun_prop

/-- First derivative of `angularEigenmode ω k` as `HasDerivAt`. -/
theorem hasDerivAt_angularEigenmode (ω : ℝ) (k : ℕ) (φ : ℝ) :
    HasDerivAt (angularEigenmode ω k) (-sectorOrder ω k * Real.sin (sectorOrder ω k * φ)) φ := by
  rw [show angularEigenmode ω k = fun ψ : ℝ ↦ Real.cos (sectorOrder ω k * ψ) from
    funext (angularEigenmode_apply ω k)]
  simpa [mul_comm, neg_mul] using ((hasDerivAt_id φ).const_mul (sectorOrder ω k)).cos

/-- Pointwise first derivative of `angularEigenmode ω k`. -/
theorem deriv_angularEigenmode (ω : ℝ) (k : ℕ) (φ : ℝ) :
    deriv (angularEigenmode ω k) φ = -sectorOrder ω k * Real.sin (sectorOrder ω k * φ) :=
  (hasDerivAt_angularEigenmode ω k φ).deriv

/-- Pointwise second derivative of `angularEigenmode ω k`. -/
theorem deriv_deriv_angularEigenmode (ω : ℝ) (k : ℕ) (φ : ℝ) :
    deriv (deriv (angularEigenmode ω k)) φ = -angularEigenvalue ω k * angularEigenmode ω k φ := by
  rw [show deriv (angularEigenmode ω k) =
      fun ψ : ℝ ↦ -sectorOrder ω k * Real.sin (sectorOrder ω k * ψ) from
    funext (deriv_angularEigenmode ω k)]
  refine ((((hasDerivAt_id φ).const_mul (sectorOrder ω k)).sin.const_mul
    (-sectorOrder ω k)).congr_deriv ?_).deriv
  simp [angularEigenvalue_apply, angularEigenmode_apply]; ring

/-- Angular boundary value problem `\label{EquationForPhi}`:
`Φ_k''(φ) + σ_k Φ_k(φ) = 0`, `Φ_k'(0) = 0`, and `Φ_k'(ω) = 0` for `ω ≠ 0`. -/
theorem angularEigenmode_ode {ω : ℝ} (hω : ω ≠ 0) (k : ℕ) (φ : ℝ) :
    deriv (deriv (angularEigenmode ω k)) φ + angularEigenvalue ω k * angularEigenmode ω k φ = 0 ∧
      deriv (angularEigenmode ω k) 0 = 0 ∧ deriv (angularEigenmode ω k) ω = 0 := by
  refine ⟨by rw [deriv_deriv_angularEigenmode]; ring, by simp [deriv_angularEigenmode], ?_⟩
  rw [deriv_angularEigenmode, sectorOrder_apply, div_mul_cancel₀ _ hω, Real.sin_nat_mul_pi,
    mul_zero]

/-- Exact `l`-th derivative formula for `angularEigenmode ω k`. -/
theorem iteratedDeriv_angularEigenmode (ω : ℝ) (k l : ℕ) (φ : ℝ) :
    iteratedDeriv l (angularEigenmode ω k) φ =
      (sectorOrder ω k) ^ l * Real.cos (sectorOrder ω k * φ + (l : ℝ) * (Real.pi / 2)) := by
  induction l generalizing φ with
  | zero => simp [angularEigenmode_apply]
  | succ l ih =>
    rw [iteratedDeriv_succ, funext (ih ·)]
    have hlin : HasDerivAt (fun ψ : ℝ ↦ sectorOrder ω k * ψ + (l : ℝ) * (Real.pi / 2))
        (sectorOrder ω k) φ := by
      simpa using ((hasDerivAt_id φ).const_mul (sectorOrder ω k)).add_const
        ((l : ℝ) * (Real.pi / 2))
    refine (hlin.cos.const_mul ((sectorOrder ω k) ^ l)).deriv.trans ?_
    rw [show sectorOrder ω k * φ + ((l + 1 : ℕ) : ℝ) * (Real.pi / 2) =
      (sectorOrder ω k * φ + (l : ℝ) * (Real.pi / 2)) + Real.pi / 2 by push_cast; ring,
      Real.cos_add_pi_div_two, pow_succ]
    ring

/-- Uniform `L^∞` bound `|Φ_k^{(l)}(φ)| ≤ ν_k^l` on all derivatives of `angularEigenmode`
(Remark 1, `\label{remark: product form of eigenfunctions}`). -/
theorem abs_iteratedDeriv_angularEigenmode_le {ω : ℝ} (hω : 0 ≤ ω) (k l : ℕ) (φ : ℝ) :
    |iteratedDeriv l (angularEigenmode ω k) φ| ≤ (sectorOrder ω k) ^ l := by
  rw [iteratedDeriv_angularEigenmode, abs_mul,
    abs_of_nonneg (pow_nonneg (sectorOrder_nonneg hω k) l)]
  exact mul_le_of_le_one_right (pow_nonneg (sectorOrder_nonneg hω k) l) (Real.abs_cos_le_one _)

end AngularODE

/-! ### Eigenfrequencies, eigenvalues, and the radial Bessel ODE -/

section RadialODE

/-- Exact sector eigenfrequency `μ_{ν_k, m} = ω_{ν_k, m}`, the `m`-th positive root of `J_{ν_k}`
(anchored at `0` for `m = 0`). -/
def sectorEigenfreq (ω : ℝ) (k m : ℕ) : ℝ := Real.besselJOrderZero (sectorOrder ω k) m

/-- Unapplied unfolding of `sectorEigenfreq`. -/
theorem sectorEigenfreq_def :
    sectorEigenfreq = fun (ω : ℝ) (k m : ℕ) ↦ Real.besselJOrderZero (sectorOrder ω k) m := by rfl

@[simp, grind =]
theorem sectorEigenfreq_apply (ω : ℝ) (k m : ℕ) :
    sectorEigenfreq ω k m = Real.besselJOrderZero (sectorOrder ω k) m := by rfl

/-- Exact Laplace eigenvalue `λ_{ν_k, m} = μ_{ν_k, m}²` (`\label{eq: formula eigenvalues}`). -/
def sectorEigenvalue (ω : ℝ) (k m : ℕ) : ℝ := (sectorEigenfreq ω k m) ^ 2

/-- Unapplied unfolding of `sectorEigenvalue`. -/
theorem sectorEigenvalue_def :
    sectorEigenvalue = fun (ω : ℝ) (k m : ℕ) ↦ (sectorEigenfreq ω k m) ^ 2 := by rfl

@[simp, grind =]
theorem sectorEigenvalue_apply (ω : ℝ) (k m : ℕ) :
    sectorEigenvalue ω k m = (sectorEigenfreq ω k m) ^ 2 := by rfl

/-- Nonnegativity of `sectorEigenfreq ω k m` for `0 ≤ ω`. -/
theorem sectorEigenfreq_nonneg {ω : ℝ} (hω : 0 ≤ ω) (k m : ℕ) : 0 ≤ sectorEigenfreq ω k m :=
  Real.besselJOrderZero_nonneg (by linarith [sectorOrder_nonneg hω k]) m

/-- Strict positivity of `sectorEigenfreq ω k m` for `0 ≤ ω` and `1 ≤ m`. -/
theorem sectorEigenfreq_pos {ω : ℝ} (hω : 0 ≤ ω) (k : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    0 < sectorEigenfreq ω k m :=
  Real.besselJOrderZero_pos (by linarith [sectorOrder_nonneg hω k]) hm

/-- Strict positivity of `sectorEigenvalue ω k m` for `0 ≤ ω` and `1 ≤ m`. -/
theorem sectorEigenvalue_pos {ω : ℝ} (hω : 0 ≤ ω) (k : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    0 < sectorEigenvalue ω k m :=
  pow_pos (sectorEigenfreq_pos hω k hm) 2

/-- Square-root relation `√(λ_{ν_k, m}) = μ_{ν_k, m}` (`\label{eq: formula eigenvalues}`). -/
theorem sqrt_sectorEigenvalue {ω : ℝ} (hω : 0 ≤ ω) (k m : ℕ) :
    Real.sqrt (sectorEigenvalue ω k m) = sectorEigenfreq ω k m := by
  rw [sectorEigenvalue_apply, Real.sqrt_sq (sectorEigenfreq_nonneg hω k m)]

/-- Strict monotonicity of `m ↦ sectorEigenfreq ω k m` for `0 ≤ ω`. -/
theorem strictMono_sectorEigenfreq {ω : ℝ} (hω : 0 ≤ ω) (k : ℕ) :
    StrictMono (sectorEigenfreq ω k) :=
  Real.strictMono_besselJOrderZero (by linarith [sectorOrder_nonneg hω k])

/-- Strict monotonicity of `m ↦ sectorEigenvalue ω k m` for `0 ≤ ω`. -/
theorem strictMono_sectorEigenvalue {ω : ℝ} (hω : 0 ≤ ω) (k : ℕ) :
    StrictMono (sectorEigenvalue ω k) := fun a _ hab ↦
  pow_lt_pow_left₀ (strictMono_sectorEigenfreq hω k hab) (sectorEigenfreq_nonneg hω k a)
    two_ne_zero

/-- Radial eigenmode factor `R(r) = J_{ν_k}(μ_{ν_k, m} r)`. -/
def radialEigenmode (ω : ℝ) (k m : ℕ) (r : ℝ) : ℝ :=
  Real.besselJ (sectorOrder ω k) (sectorEigenfreq ω k m * r)

/-- Unapplied unfolding of `radialEigenmode`. -/
theorem radialEigenmode_def :
    radialEigenmode = fun (ω : ℝ) (k m : ℕ) (r : ℝ) ↦
      Real.besselJ (sectorOrder ω k) (sectorEigenfreq ω k m * r) := by rfl

@[simp, grind =]
theorem radialEigenmode_apply (ω : ℝ) (k m : ℕ) (r : ℝ) :
    radialEigenmode ω k m r = Real.besselJ (sectorOrder ω k) (sectorEigenfreq ω k m * r) := by rfl

/-- Origin value of `radialEigenmode`: `1` if `k = 0`, and `0` if `k > 0` (`0 < ω`). -/
theorem radialEigenmode_zero {ω : ℝ} (hω : 0 < ω) (k m : ℕ) :
    radialEigenmode ω k m 0 = if k = 0 then 1 else 0 := by
  rw [radialEigenmode_apply, mul_zero, Real.besselJ_zero]
  by_cases hk : k = 0
  · subst hk; simp
  · simp [hk, hω.ne']

/-- Power-series expansion of `radialEigenmode` (Section 2.2, line 292). -/
theorem hasSum_radialEigenmode (ω : ℝ) (k m : ℕ) (r : ℝ) :
    HasSum (fun j : ℕ ↦ (-1 : ℝ) ^ j *
        (sectorEigenfreq ω k m * r / 2) ^ (2 * (j : ℝ) + sectorOrder ω k) /
        ((j.factorial : ℝ) * Real.Gamma ((j : ℝ) + sectorOrder ω k + 1)))
      (radialEigenmode ω k m r) :=
  Real.hasSum_besselJ (sectorOrder ω k) (sectorEigenfreq ω k m * r)

/-- Homogeneous outer Dirichlet condition `R(1) = 0` for `0 ≤ ω` and `1 ≤ m`. -/
theorem radialEigenmode_one {ω : ℝ} (hω : 0 ≤ ω) (k : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    radialEigenmode ω k m 1 = 0 := by
  rw [radialEigenmode_apply, mul_one, sectorEigenfreq_apply]
  exact Real.besselJ_besselJOrderZero (by linarith [sectorOrder_nonneg hω k]) hm

/-- Rescaled Bessel differential equation `\label{eq: Bessel's equation}` at order `ν_k`. -/
theorem bessel_ode_sectorOrder (ω : ℝ) (k : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ρ ^ 2 * deriv (deriv (Real.besselJ (sectorOrder ω k))) ρ +
      ρ * deriv (Real.besselJ (sectorOrder ω k)) ρ +
      (ρ ^ 2 - angularEigenvalue ω k) * Real.besselJ (sectorOrder ω k) ρ = 0 := by
  rw [angularEigenvalue_apply]; exact Real.sq_mul_deriv_deriv_besselJ_add (sectorOrder ω k) hρ

/-- First radial derivative chain-rule identity `R'(r) = μ J_{ν_k}'(μ r)` on `(0, ∞)`. -/
theorem hasDerivAt_radialEigenmode {ω : ℝ} (hω : 0 ≤ ω) (k : ℕ) {m : ℕ} (hm : 1 ≤ m)
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (radialEigenmode ω k m)
      (sectorEigenfreq ω k m *
        deriv (Real.besselJ (sectorOrder ω k)) (sectorEigenfreq ω k m * r)) r := by
  have hμr : 0 < sectorEigenfreq ω k m * r := mul_pos (sectorEigenfreq_pos hω k hm) hr
  rw [show radialEigenmode ω k m = fun s : ℝ ↦
      Real.besselJ (sectorOrder ω k) (sectorEigenfreq ω k m * s) from
    funext (radialEigenmode_apply ω k m)]
  exact (((Real.hasDerivAt_besselJ (sectorOrder ω k) hμr).differentiableAt.hasDerivAt.comp r
    (by simpa using (hasDerivAt_id r).const_mul (sectorEigenfreq ω k m)))).congr_deriv
    (mul_comm _ _)

/-- Pointwise first derivative of `radialEigenmode` on `(0, ∞)`. -/
theorem deriv_radialEigenmode {ω : ℝ} (hω : 0 ≤ ω) (k : ℕ) {m : ℕ} (hm : 1 ≤ m)
    {r : ℝ} (hr : 0 < r) :
    deriv (radialEigenmode ω k m) r =
      sectorEigenfreq ω k m *
        deriv (Real.besselJ (sectorOrder ω k)) (sectorEigenfreq ω k m * r) :=
  (hasDerivAt_radialEigenmode hω k hm hr).deriv

/-- Second radial derivative as `HasDerivAt` on `(0, ∞)`. -/
theorem hasDerivAt_deriv_radialEigenmode {ω : ℝ} (hω : 0 ≤ ω) (k : ℕ) {m : ℕ} (hm : 1 ≤ m)
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (deriv (radialEigenmode ω k m))
      (sectorEigenvalue ω k m *
        deriv (deriv (Real.besselJ (sectorOrder ω k))) (sectorEigenfreq ω k m * r)) r := by
  set ν := sectorOrder ω k; set μ := sectorEigenfreq ω k m
  have hμr : 0 < μ * r := mul_pos (sectorEigenfreq_pos hω k hm) hr
  have hev1 : deriv (radialEigenmode ω k m) =ᶠ[𝓝 r]
      fun s : ℝ ↦ μ * (deriv (Real.besselJ ν) ∘ (μ * ·)) s := by
    filter_upwards [eventually_gt_nhds hr] with s hs using deriv_radialEigenmode hω k hm hs
  have hevJ : deriv (Real.besselJ ν) =ᶠ[𝓝 (μ * r)]
      fun y : ℝ ↦ (Real.besselJ (ν - 1) - Real.besselJ (ν + 1)) y / 2 := by
    filter_upwards [eventually_gt_nhds hμr] with y hy using Real.deriv_besselJ_eq_sub_div ν hy
  have hdJ : DifferentiableAt ℝ (deriv (Real.besselJ ν)) (μ * r) :=
    (((Real.hasDerivAt_besselJ_div (ν - 1) hμr).sub
      (Real.hasDerivAt_besselJ_div (ν + 1) hμr)).div_const 2).congr_of_eventuallyEq
      hevJ |>.differentiableAt
  rw [sectorEigenvalue_apply]
  exact (((hdJ.hasDerivAt.comp r (by simpa using (hasDerivAt_id r).const_mul μ)).const_mul
    μ).congr_deriv (by ring)).congr_of_eventuallyEq hev1

/-- Pointwise second derivative chain-rule identity `R''(r) = μ² J_{ν_k}''(μ r)` on `(0, ∞)`. -/
theorem deriv_deriv_radialEigenmode {ω : ℝ} (hω : 0 ≤ ω) (k : ℕ) {m : ℕ} (hm : 1 ≤ m)
    {r : ℝ} (hr : 0 < r) :
    deriv (deriv (radialEigenmode ω k m)) r =
      sectorEigenvalue ω k m *
        deriv (deriv (Real.besselJ (sectorOrder ω k))) (sectorEigenfreq ω k m * r) :=
  (hasDerivAt_deriv_radialEigenmode hω k hm hr).deriv

/-- Radial boundary value problem `\label{EquationForR}`: for `0 ≤ ω`, `1 ≤ m`, and `0 < r`,
`r² R''(r) + r R'(r) + (λ_{ν_k, m} r² - σ_k) R(r) = 0` and `R(1) = 0`. -/
theorem radialEigenmode_ode {ω : ℝ} (hω : 0 ≤ ω) (k : ℕ) {m : ℕ} (hm : 1 ≤ m)
    {r : ℝ} (hr : 0 < r) :
    r ^ 2 * deriv (deriv (radialEigenmode ω k m)) r +
        r * deriv (radialEigenmode ω k m) r +
        (sectorEigenvalue ω k m * r ^ 2 - angularEigenvalue ω k) * radialEigenmode ω k m r = 0 ∧
      radialEigenmode ω k m 1 = 0 := by
  refine ⟨?_, radialEigenmode_one hω k hm⟩
  have hb := bessel_ode_sectorOrder ω k (mul_pos (sectorEigenfreq_pos hω k hm) hr)
  rw [deriv_deriv_radialEigenmode hω k hm hr, deriv_radialEigenmode hω k hm hr,
    radialEigenmode_apply, sectorEigenvalue_apply]
  linear_combination hb

end RadialODE

/-! ### Exact eigenfunctions in polar and Cartesian coordinates and `ω = 2π` closed forms -/

section PolarAndCartesianModes

/-- Exact Laplace eigenfunction in polar coordinates
`u_{ν_k, m}(r, φ) = J_{ν_k}(μ_{ν_k, m} r) cos(ν_k φ)` (`\label{eq: formula eigenfunctions}`,
`\label{eq: product representation of the eigenfunctions}`). -/
def sectorEigenfunctionPolar (ω : ℝ) (k m : ℕ) (r φ : ℝ) : ℝ :=
  radialEigenmode ω k m r * angularEigenmode ω k φ

/-- Unapplied unfolding of `sectorEigenfunctionPolar`. -/
theorem sectorEigenfunctionPolar_def :
    sectorEigenfunctionPolar = fun (ω : ℝ) (k m : ℕ) (r φ : ℝ) ↦
      radialEigenmode ω k m r * angularEigenmode ω k φ := by rfl

@[simp, grind =]
theorem sectorEigenfunctionPolar_apply (ω : ℝ) (k m : ℕ) (r φ : ℝ) :
    sectorEigenfunctionPolar ω k m r φ = radialEigenmode ω k m r * angularEigenmode ω k φ := by rfl

/-- Outer circular Dirichlet boundary condition `u_{ν_k, m}(1, φ) = 0` in polar coordinates. -/
theorem sectorEigenfunctionPolar_one {ω : ℝ} (hω : 0 ≤ ω) (k : ℕ) {m : ℕ} (hm : 1 ≤ m) (φ : ℝ) :
    sectorEigenfunctionPolar ω k m 1 φ = 0 := by
  rw [sectorEigenfunctionPolar_apply, radialEigenmode_one hω k hm, zero_mul]

/-- Straight-leg Neumann boundary conditions `∂_φ u_{ν_k, m}(r, 0) = 0` and
`∂_φ u_{ν_k, m}(r, ω) = 0` (`ω ≠ 0`) in polar coordinates. -/
theorem deriv_sectorEigenfunctionPolar_boundary {ω : ℝ} (hω : ω ≠ 0) (k m : ℕ) (r : ℝ) :
    deriv (sectorEigenfunctionPolar ω k m r) 0 = 0 ∧
      deriv (sectorEigenfunctionPolar ω k m r) ω = 0 := by
  rw [show sectorEigenfunctionPolar ω k m r =
      fun φ : ℝ ↦ radialEigenmode ω k m r * angularEigenmode ω k φ from
    funext (sectorEigenfunctionPolar_apply ω k m r)]
  refine ⟨by rw [((hasDerivAt_angularEigenmode ω k 0).const_mul _).deriv]; simp, ?_⟩
  rw [((hasDerivAt_angularEigenmode ω k ω).const_mul _).deriv, sectorOrder_apply,
    div_mul_cancel₀ _ hω, Real.sin_nat_mul_pi]; ring

/-- Exact Laplace eigenfunction on `EuclideanSpace ℝ (Fin 2)` in Cartesian coordinates:
`u_{ν_k, m}(x) = J_{ν_k}(μ_{ν_k, m} ‖x‖) cos(ν_k sectorAngle x)`. -/
def sectorEigenfunction (ω : ℝ) (k m : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  radialEigenmode ω k m ‖x‖ * angularEigenmode ω k (sectorAngle x)

/-- Unapplied unfolding of `sectorEigenfunction`. -/
theorem sectorEigenfunction_def :
    sectorEigenfunction = fun (ω : ℝ) (k m : ℕ) (x : EuclideanSpace ℝ (Fin 2)) ↦
      radialEigenmode ω k m ‖x‖ * angularEigenmode ω k (sectorAngle x) := by rfl

@[simp, grind =]
theorem sectorEigenfunction_apply (ω : ℝ) (k m : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    sectorEigenfunction ω k m x =
      radialEigenmode ω k m ‖x‖ * angularEigenmode ω k (sectorAngle x) := by rfl

/-- Value of `sectorEigenfunction` at the conical vertex `0`: `1` if `k = 0`, and `0` if `k > 0`
(Section 2.3, lines 428–431). -/
theorem sectorEigenfunction_zero {ω : ℝ} (hω : 0 < ω) (k m : ℕ) :
    sectorEigenfunction ω k m 0 = if k = 0 then 1 else 0 := by
  rw [sectorEigenfunction_apply, norm_zero, radialEigenmode_zero hω]
  by_cases hk : k = 0
  · subst hk; simp
  · simp [hk]

/-- Polar evaluation `sectorEigenfunction ω k m (polarPoint r φ) = sectorEigenfunctionPolar`
for `0 < r` and `φ ∈ (0, 2π)`. -/
theorem sectorEigenfunction_polarPoint {r φ : ℝ} (hr : 0 < r) (hφ : φ ∈ Ioo 0 (2 * Real.pi))
    (ω : ℝ) (k m : ℕ) :
    sectorEigenfunction ω k m (polarPoint r φ) = sectorEigenfunctionPolar ω k m r φ := by
  rw [sectorEigenfunction_apply, sectorEigenfunctionPolar_apply, norm_polarPoint_of_nonneg hr.le,
    sectorAngle_polarPoint hr hφ]

/-- Vanishing of `sectorEigenfunction ω k m` on the entire outer Dirichlet boundary `Γ_D`. -/
theorem sectorEigenfunction_eq_zero_of_mem_dirichletBoundary {ω : ℝ} (hω : 0 ≤ ω) (k : ℕ)
    {m : ℕ} (hm : 1 ≤ m) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ dirichletBoundary ω) :
    sectorEigenfunction ω k m x = 0 := by
  rcases mem_dirichletBoundary_iff.1 hx with ⟨φ, _, _, rfl⟩
  rw [sectorEigenfunction_apply, norm_polarPoint_of_nonneg zero_le_one,
    radialEigenmode_one hω k hm, zero_mul]

/-- Global integer-order identification: whenever `ν_k = n` (`n : ℕ`), `sectorEigenfunction ω k m`
coincides with the globally `C^∞` mode `Real.unitDiskBesselCosMode n (sectorEigenfreq ω k m)` at
every point `x : EuclideanSpace ℝ (Fin 2)` (including `0` and the positive real axis). -/
theorem sectorEigenfunction_eq_unitDiskBesselCosMode {ω : ℝ} {k n : ℕ}
    (hn : sectorOrder ω k = (n : ℝ)) (m : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    sectorEigenfunction ω k m x = Real.unitDiskBesselCosMode n (sectorEigenfreq ω k m) x := by
  conv_rhs => rw [← polarPoint_norm_sectorAngle x]
  rw [polarPoint_def, Real.unitDiskBesselCosMode_polar, sectorEigenfunction_apply,
    radialEigenmode_apply, angularEigenmode_apply, hn]

/-- Angular order `ν_k = k / 2` for the slit unit disk `ω = 2π` (Section 2.4, line 500). -/
theorem sectorOrder_two_pi (k : ℕ) : sectorOrder (2 * Real.pi) k = (k : ℝ) / 2 := by
  rw [sectorOrder_apply]; field_simp [Real.pi_ne_zero]

/-- Explicit positive roots `j_{1/2, m} = m π` of `J_{1/2}(z) = √(2 / (π z)) sin z`. -/
theorem besselJOrderZero_one_half (m : ℕ) :
    Real.besselJOrderZero (1 / 2) m = (m : ℝ) * Real.pi := by
  have hν : (-1 : ℝ) < 1 / 2 := by norm_num
  have hs_mono : StrictMono (fun n : ℕ ↦ (n : ℝ) * Real.pi) := fun a b hab ↦
    mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hab) Real.pi_pos
  have hex : ∀ r > 0, Real.besselJ (1 / 2) r = 0 ↔ ∃ n : ℕ, 1 ≤ n ∧ r = (n : ℝ) * Real.pi := by
    intro r hr
    rw [Real.besselJ_one_half hr, mul_eq_zero,
      or_iff_right (Real.sqrt_pos.mpr (by positivity)).ne', Real.sin_eq_zero_iff]
    refine ⟨?_, fun ⟨n, _, hnr⟩ ↦ ⟨(n : ℤ), by rw [hnr]; push_cast; rfl⟩⟩
    rintro ⟨z, hz⟩
    have hz_pos : (0 : ℝ) < (z : ℝ) := pos_of_mul_pos_left (hz ▸ hr) Real.pi_pos.le
    have hz_int : (0 : ℤ) < z := Int.cast_lt (R := ℝ).mp (by simpa using hz_pos)
    lift z to ℕ using hz_int.le
    exact ⟨z, by omega, by simpa using hz.symm⟩
  have hrange : range (fun n : ℕ ↦ (n : ℝ) * Real.pi) =
      range (Real.besselJOrderZero (1 / 2)) := by
    ext r; simp only [mem_range]
    refine ⟨?_, ?_⟩
    · rintro ⟨n, rfl⟩
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact ⟨0, by simp⟩
      · have hr : 0 < (n : ℝ) * Real.pi := mul_pos (Nat.cast_pos.mpr hn) Real.pi_pos
        obtain ⟨k, _, hk⟩ := (Real.besselJ_eq_zero_iff_exists_besselJOrderZero hν hr).mp
          ((hex _ hr).mpr ⟨n, hn, rfl⟩)
        exact ⟨k, hk.symm⟩
    · rintro ⟨k, rfl⟩
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact ⟨0, by simp⟩
      · obtain ⟨n, _, hn⟩ := (hex _ (Real.besselJOrderZero_pos hν hk)).mp
          (Real.besselJ_besselJOrderZero hν hk)
        exact ⟨n, hn.symm⟩
  exact congrFun ((hs_mono.range_inj_of_wellFoundedLT
    (Real.strictMono_besselJOrderZero hν)).mp hrange).symm m

/-- Explicit eigenfrequencies `μ_{1/2, m} = m π` for the slit unit disk `ω = 2π` (Section 2.4,
Table 1 and line 529). -/
theorem sectorEigenfreq_two_pi_one (m : ℕ) :
    sectorEigenfreq (2 * Real.pi) 1 m = (m : ℝ) * Real.pi := by
  rw [sectorEigenfreq_apply, sectorOrder_two_pi, Nat.cast_one, besselJOrderZero_one_half]

/-- Explicit eigenvalues `λ_{1/2, m} = (m π)²` for the slit unit disk `ω = 2π`. -/
theorem sectorEigenvalue_two_pi_one (m : ℕ) :
    sectorEigenvalue (2 * Real.pi) 1 m = ((m : ℝ) * Real.pi) ^ 2 := by
  rw [sectorEigenvalue_apply, sectorEigenfreq_two_pi_one]

/-- Explicit closed form of `J_{ν_1}(z) = √(2 / (π z)) sin z` at `ω = 2π` (Section 2.4,
line 529). -/
theorem besselJ_sectorOrder_two_pi_one {z : ℝ} (hz : 0 < z) :
    Real.besselJ (sectorOrder (2 * Real.pi) 1) z =
      Real.sqrt (2 / (Real.pi * z)) * Real.sin z := by
  rw [sectorOrder_two_pi, Nat.cast_one, Real.besselJ_one_half hz]

end PolarAndCartesianModes

/-! ### Zero interlacing, divergence, and ascending sorted eigenvalue sequence -/

section SpectrumAndSorting

/-- Consecutive-order Bessel zero interlacing `μ_{ν_k, m} < μ_{ν_k + 1, m} < μ_{ν_k, m + 1}`
(Section 2.2, line 310). -/
theorem besselJOrderZero_sectorOrder_lt_add_one_lt_succ {ω : ℝ} (hω : 0 ≤ ω) (k : ℕ)
    {m : ℕ} (hm : 1 ≤ m) :
    Real.besselJOrderZero (sectorOrder ω k) m <
        Real.besselJOrderZero (sectorOrder ω k + 1) m ∧
      Real.besselJOrderZero (sectorOrder ω k + 1) m <
        Real.besselJOrderZero (sectorOrder ω k) (m + 1) :=
  Real.besselJOrderZero_lt_add_one_lt_succ (by linarith [sectorOrder_nonneg hω k]) hm

/-- Divergence `μ_{ν_k, m} → ∞` as `m → ∞` for fixed `k` (Section 2.2, line 314). -/
theorem tendsto_sectorEigenfreq_atTop_right {ω : ℝ} (hω : 0 ≤ ω) (k : ℕ) :
    Tendsto (fun m : ℕ ↦ sectorEigenfreq ω k m) atTop atTop :=
  Real.tendsto_besselJOrderZero_atTop (by linarith [sectorOrder_nonneg hω k])

/-- Lower bound `√((m - 1/4)² + ν_k²) ≤ μ_{ν_k, m}` for `0 ≤ ω` and `1 ≤ m`. -/
theorem sqrt_le_sectorEigenfreq {ω : ℝ} (hω : 0 ≤ ω) (k : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    Real.sqrt (((m : ℝ) - 1 / 4) ^ 2 + (sectorOrder ω k) ^ 2) ≤ sectorEigenfreq ω k m :=
  Real.sqrt_sub_quarter_sq_add_sq_le_besselJOrderZero (sectorOrder_nonneg hω k) hm

/-- Divergence `μ_{ν_k, m} → ∞` as `k → ∞` for fixed `m ≥ 1` and `0 < ω` (Section 2.2, line 314). -/
theorem tendsto_sectorEigenfreq_atTop_left {ω : ℝ} (hω : 0 < ω) {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun k : ℕ ↦ sectorEigenfreq ω k m) atTop atTop := by
  refine tendsto_atTop_mono (fun k ↦ ?_)
    ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const Real.pi_pos |>.atTop_div_const hω)
  calc (k : ℝ) * Real.pi / ω = Real.sqrt ((sectorOrder ω k) ^ 2) := by
        rw [sectorOrder_apply, Real.sqrt_sq (div_nonneg (by positivity) hω.le)]
    _ ≤ Real.sqrt (((m : ℝ) - 1 / 4) ^ 2 + (sectorOrder ω k) ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ((m : ℝ) - 1 / 4)])
    _ ≤ sectorEigenfreq ω k m := sqrt_le_sectorEigenfreq hω.le k hm

/-- For `0 < ω` and every `R : ℝ`, only finitely many index pairs `(k, m)` with `1 ≤ m` satisfy
`sectorEigenfreq ω k m ≤ R`. -/
theorem finite_sectorEigenfreq_le {ω : ℝ} (hω : 0 < ω) (R : ℝ) :
    {p : ℕ × ℕ | 1 ≤ p.2 ∧ sectorEigenfreq ω p.1 p.2 ≤ R}.Finite := by
  by_cases hR : R < 0
  · exact Set.Finite.subset Set.finite_empty fun p hp ↦ by
      linarith [sectorEigenfreq_pos hω.le p.1 hp.1, hp.2]
  push Not at hR
  refine ((finite_lt_nat (⌊R * ω / Real.pi⌋₊ + 1)).prod
    (finite_lt_nat (⌊R + 1⌋₊ + 1))).subset fun ⟨k, m⟩ ⟨hm, hle⟩ ↦ ?_
  have hlow := (sqrt_le_sectorEigenfreq hω.le k hm).trans hle
  have hk_le : sectorOrder ω k ≤ R :=
    (Real.sqrt_sq (sectorOrder_nonneg hω.le k)).symm.le.trans <|
      (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ((m : ℝ) - 1 / 4)])).trans hlow
  have hm_nn : 0 ≤ (m : ℝ) - 1 / 4 := by linarith [Nat.one_le_cast (α := ℝ).mpr hm]
  have hm_le : (m : ℝ) - 1 / 4 ≤ R :=
    (Real.sqrt_sq hm_nn).symm.le.trans <|
      (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (sectorOrder ω k)])).trans hlow
  refine ⟨Nat.lt_succ_of_le (Nat.le_floor ?_), Nat.lt_succ_of_le (Nat.le_floor (by linarith))⟩
  rw [sectorOrder_apply, div_le_iff₀ hω] at hk_le
  rwa [le_div_iff₀ Real.pi_pos]

private def rawMode (i : ℕ) : ℕ × ℕ := ((Nat.unpair i).1, (Nat.unpair i).2 + 1)

private lemma rawMode_injective : Function.Injective rawMode := fun i j hij ↦ by
  have hp : Nat.unpair i = Nat.unpair j :=
    Prod.ext (Prod.mk.inj hij).1 (Nat.add_right_cancel (Prod.mk.inj hij).2)
  rw [← Nat.pair_unpair i, ← Nat.pair_unpair j, hp]

private def rawFreq (ω : ℝ) (i : ℕ) : ℝ := sectorEigenfreq ω (rawMode i).1 (rawMode i).2

private lemma finite_rawFreq_le {ω : ℝ} (hω : 0 < ω) (R : ℝ) :
    {i : ℕ | rawFreq ω i ≤ R}.Finite :=
  ((finite_sectorEigenfreq_le hω R).preimage rawMode_injective.injOn).subset fun _ hi ↦
    ⟨Nat.le_add_left 1 _, hi⟩

private lemma exists_min_outside {ω : ℝ} (hω : 0 < ω) (U : Finset ℕ) :
    ∃ i : ℕ, i ∉ U ∧ ∀ j : ℕ, j ∉ U → rawFreq ω i ≤ rawFreq ω j := by
  obtain ⟨i₀, hi₀⟩ := Infinite.exists_notMem_finset U
  let S : Set ℕ := {j : ℕ | j ∉ U ∧ rawFreq ω j ≤ rawFreq ω i₀}
  have hS_fin : S.Finite := (finite_rawFreq_le hω (rawFreq ω i₀)).subset fun _ hj ↦ hj.2
  obtain ⟨i, hi_mem, hi_min⟩ := Finset.exists_min_image hS_fin.toFinset (rawFreq ω)
    ⟨i₀, hS_fin.mem_toFinset.mpr ⟨hi₀, le_rfl⟩⟩
  obtain ⟨hi_notU, hi_le⟩ := hS_fin.mem_toFinset.mp hi_mem
  refine ⟨i, hi_notU, fun j hj ↦ ?_⟩
  by_cases hj_le : rawFreq ω j ≤ rawFreq ω i₀
  · exact hi_min j (hS_fin.mem_toFinset.mpr ⟨hj, hj_le⟩)
  · exact hi_le.trans (le_of_not_ge hj_le)

private def nextIdx (ω : ℝ) (U : Finset ℕ) : ℕ :=
  if h : 0 < ω then Classical.choose (exists_min_outside h U) else 0

private lemma nextIdx_spec {ω : ℝ} (hω : 0 < ω) (U : Finset ℕ) :
    nextIdx ω U ∉ U ∧ ∀ j : ℕ, j ∉ U → rawFreq ω (nextIdx ω U) ≤ rawFreq ω j := by
  simp only [nextIdx, hω, ↓reduceDIte]
  exact Classical.choose_spec (exists_min_outside hω U)

private def pickedSet (ω : ℝ) : ℕ → Finset ℕ
  | 0 => ∅
  | n + 1 => insert (nextIdx ω (pickedSet ω n)) (pickedSet ω n)

private def pickedIdx (ω : ℝ) (n : ℕ) : ℕ := nextIdx ω (pickedSet ω n)

private lemma mem_pickedSet_iff {ω : ℝ} {i n : ℕ} :
    i ∈ pickedSet ω n ↔ ∃ a < n, pickedIdx ω a = i := by
  induction n with
  | zero => simp [pickedSet]
  | succ n ih =>
    rw [pickedSet, Finset.mem_insert, ih]
    exact ⟨fun h ↦ h.elim (fun hi ↦ ⟨n, Nat.lt_succ_self n, hi.symm⟩)
        fun ⟨a, ha, hai⟩ ↦ ⟨a, Nat.lt_succ_of_lt ha, hai⟩,
      fun ⟨a, ha, hai⟩ ↦ (Nat.lt_succ_iff_lt_or_eq.mp ha).elim
        (fun hlt ↦ Or.inr ⟨a, hlt, hai⟩) fun h ↦ Or.inl (hai.symm.trans (h ▸ rfl))⟩

private lemma injective_pickedIdx {ω : ℝ} (hω : 0 < ω) : Function.Injective (pickedIdx ω) := by
  intro a b hab
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exact ((nextIdx_spec hω (pickedSet ω b)).1 (mem_pickedSet_iff.mpr ⟨a, hlt, hab⟩)).elim
  · rfl
  · exact ((nextIdx_spec hω (pickedSet ω a)).1 (mem_pickedSet_iff.mpr ⟨b, hgt, hab.symm⟩)).elim

private lemma tendsto_rawFreq_pickedIdx {ω : ℝ} (hω : 0 < ω) :
    Tendsto (fun n : ℕ ↦ rawFreq ω (pickedIdx ω n)) atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun R ↦ ?_
  obtain ⟨N, hN⟩ := ((finite_rawFreq_le hω R).preimage (injective_pickedIdx hω).injOn).bddAbove
  refine ⟨N + 1, fun n hn ↦ ?_⟩
  by_contra hlt
  have hmem : n ∈ pickedIdx ω ⁻¹' {i : ℕ | rawFreq ω i ≤ R} := by simp [le_of_not_ge hlt]
  exact absurd (hN hmem) (by omega)

private lemma surjective_pickedIdx {ω : ℝ} (hω : 0 < ω) : Function.Surjective (pickedIdx ω) := by
  intro i; by_contra hnot
  have hle : ∀ n : ℕ, rawFreq ω (pickedIdx ω n) ≤ rawFreq ω i := fun n ↦
    (nextIdx_spec hω (pickedSet ω n)).2 i fun hm ↦
      let ⟨a, _, ha⟩ := mem_pickedSet_iff.mp hm; hnot ⟨a, ha⟩
  obtain ⟨n, hn⟩ := (tendsto_atTop_atTop.mp (tendsto_rawFreq_pickedIdx hω)) (rawFreq ω i + 1)
  linarith [hle n, hn n le_rfl]

/-- Mode-index enumeration `(k_n, m_n)` ordering all sector eigenmodes `(k, m)` (`1 ≤ m`) in
nondecreasing order of eigenfrequency. -/
def sectorSortedMode (ω : ℝ) (n : ℕ) : ℕ × ℕ := rawMode (pickedIdx ω n)

/-- The radial root index `(sectorSortedMode ω n).2` is always at least `1`. -/
theorem one_le_snd_sectorSortedMode (ω : ℝ) (n : ℕ) : 1 ≤ (sectorSortedMode ω n).2 :=
  Nat.le_add_left 1 _

/-- Injectivity of `sectorSortedMode ω` for `0 < ω`. -/
theorem injective_sectorSortedMode {ω : ℝ} (hω : 0 < ω) :
    Function.Injective (sectorSortedMode ω) := rawMode_injective.comp (injective_pickedIdx hω)

/-- Surjectivity of `sectorSortedMode ω` onto `{p : ℕ × ℕ | 1 ≤ p.2}` for `0 < ω`. -/
theorem range_sectorSortedMode {ω : ℝ} (hω : 0 < ω) :
    range (sectorSortedMode ω) = {p : ℕ × ℕ | 1 ≤ p.2} := by
  ext ⟨k, m⟩; simp only [mem_range, mem_ofPred_eq]
  refine ⟨fun ⟨n, hn⟩ ↦ by have h1 := one_le_snd_sectorSortedMode ω n; rwa [hn] at h1, fun hm ↦ ?_⟩
  obtain ⟨n, hn⟩ := surjective_pickedIdx hω (Nat.pair k (m - 1))
  exact ⟨n, by change rawMode (pickedIdx ω n) = (k, m); rw [hn, rawMode, Nat.unpair_pair]; ext <;>
    [rfl; omega]⟩

/-- Ascending enumeration `(ω_n)_{n ∈ ℕ}` of sector eigenfrequencies
(`\label{eq: sequence of eigenvalues}`). -/
def sectorSortedEigenfreq (ω : ℝ) (n : ℕ) : ℝ :=
  sectorEigenfreq ω (sectorSortedMode ω n).1 (sectorSortedMode ω n).2

/-- Unapplied unfolding of `sectorSortedEigenfreq`. -/
theorem sectorSortedEigenfreq_def :
    sectorSortedEigenfreq = fun (ω : ℝ) (n : ℕ) ↦
      sectorEigenfreq ω (sectorSortedMode ω n).1 (sectorSortedMode ω n).2 := by rfl

@[simp, grind =]
theorem sectorSortedEigenfreq_apply (ω : ℝ) (n : ℕ) :
    sectorSortedEigenfreq ω n =
      sectorEigenfreq ω (sectorSortedMode ω n).1 (sectorSortedMode ω n).2 := by rfl

/-- Ascending enumeration `(λ_n)_{n ∈ ℕ}` of sector eigenvalues
(`\label{eq: sequence of eigenvalues}`). -/
def sectorSortedEigenvalue (ω : ℝ) (n : ℕ) : ℝ := (sectorSortedEigenfreq ω n) ^ 2

/-- Unapplied unfolding of `sectorSortedEigenvalue`. -/
theorem sectorSortedEigenvalue_def :
    sectorSortedEigenvalue = fun (ω : ℝ) (n : ℕ) ↦ (sectorSortedEigenfreq ω n) ^ 2 := by rfl

@[simp, grind =]
theorem sectorSortedEigenvalue_apply (ω : ℝ) (n : ℕ) :
    sectorSortedEigenvalue ω n = (sectorSortedEigenfreq ω n) ^ 2 := by rfl

/-- Identification of `sectorSortedEigenvalue ω n` with `sectorEigenvalue` at `sectorSortedMode`. -/
theorem sectorSortedEigenvalue_eq_sectorEigenvalue (ω : ℝ) (n : ℕ) :
    sectorSortedEigenvalue ω n =
      sectorEigenvalue ω (sectorSortedMode ω n).1 (sectorSortedMode ω n).2 := by
  rw [sectorSortedEigenvalue_apply, sectorSortedEigenfreq_apply, sectorEigenvalue_apply]

/-- Strict positivity `0 < sectorSortedEigenfreq ω n` for `0 ≤ ω`. -/
theorem sectorSortedEigenfreq_pos {ω : ℝ} (hω : 0 ≤ ω) (n : ℕ) : 0 < sectorSortedEigenfreq ω n :=
  sectorEigenfreq_pos hω _ (one_le_snd_sectorSortedMode ω n)

/-- Strict positivity `0 < sectorSortedEigenvalue ω n` for `0 ≤ ω`. -/
theorem sectorSortedEigenvalue_pos {ω : ℝ} (hω : 0 ≤ ω) (n : ℕ) : 0 < sectorSortedEigenvalue ω n :=
  pow_pos (sectorSortedEigenfreq_pos hω n) 2

/-- Square-root relation `√(sectorSortedEigenvalue ω n) = sectorSortedEigenfreq ω n` for `0 ≤ ω`. -/
theorem sqrt_sectorSortedEigenvalue {ω : ℝ} (hω : 0 ≤ ω) (n : ℕ) :
    Real.sqrt (sectorSortedEigenvalue ω n) = sectorSortedEigenfreq ω n := by
  rw [sectorSortedEigenvalue_apply, Real.sqrt_sq (sectorSortedEigenfreq_pos hω n).le]

/-- Nondecreasing ordering `Monotone (sectorSortedEigenfreq ω)` for `0 < ω`. -/
theorem monotone_sectorSortedEigenfreq {ω : ℝ} (hω : 0 < ω) :
    Monotone (sectorSortedEigenfreq ω) :=
  monotone_nat_of_le_succ fun n ↦ (nextIdx_spec hω (pickedSet ω n)).2 (pickedIdx ω (n + 1))
    fun hm ↦ (nextIdx_spec hω (pickedSet ω (n + 1))).1 (Finset.mem_insert_of_mem hm)

/-- Nondecreasing ordering `Monotone (sectorSortedEigenvalue ω)` for `0 < ω`. -/
theorem monotone_sectorSortedEigenvalue {ω : ℝ} (hω : 0 < ω) :
    Monotone (sectorSortedEigenvalue ω) := fun a _ hab ↦
  pow_le_pow_left₀ (sectorSortedEigenfreq_pos hω.le a).le
    (monotone_sectorSortedEigenfreq hω hab) 2

/-- Divergence `sectorSortedEigenfreq ω n → ∞` as `n → ∞` for `0 < ω`. -/
theorem tendsto_sectorSortedEigenfreq_atTop {ω : ℝ} (hω : 0 < ω) :
    Tendsto (sectorSortedEigenfreq ω) atTop atTop := tendsto_rawFreq_pickedIdx hω

/-- Divergence `sectorSortedEigenvalue ω n → ∞` as `n → ∞` for `0 < ω`. -/
theorem tendsto_sectorSortedEigenvalue_atTop {ω : ℝ} (hω : 0 < ω) :
    Tendsto (sectorSortedEigenvalue ω) atTop atTop := by
  rw [show sectorSortedEigenvalue ω = fun n : ℕ ↦ (sectorSortedEigenfreq ω n) ^ 2 from
    funext (sectorSortedEigenvalue_apply ω)]
  exact (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp (tendsto_sectorSortedEigenfreq_atTop hω)

/-- Exhaustiveness of `sectorSortedEigenfreq ω`: its range is `{sectorEigenfreq ω k m | 1 ≤ m}`. -/
theorem range_sectorSortedEigenfreq {ω : ℝ} (hω : 0 < ω) :
    range (sectorSortedEigenfreq ω) = {μ : ℝ | ∃ k m : ℕ, 1 ≤ m ∧ μ = sectorEigenfreq ω k m} := by
  ext μ; simp only [mem_range, mem_ofPred_eq]
  refine ⟨fun ⟨n, hn⟩ ↦ ⟨_, _, one_le_snd_sectorSortedMode ω n, hn.symm⟩, fun ⟨k, m, hm, hμ⟩ ↦ ?_⟩
  obtain ⟨n, hn⟩ : (k, m) ∈ range (sectorSortedMode ω) := by rwa [range_sectorSortedMode hω]
  exact ⟨n, by rw [sectorSortedEigenfreq_apply, hn, hμ]⟩

/-- Exhaustiveness of `sectorSortedEigenvalue ω` onto `{sectorEigenvalue ω k m | 1 ≤ m}`. -/
theorem range_sectorSortedEigenvalue {ω : ℝ} (hω : 0 < ω) :
    range (sectorSortedEigenvalue ω) =
      {lam : ℝ | ∃ k m : ℕ, 1 ≤ m ∧ lam = sectorEigenvalue ω k m} := by
  ext lam; simp only [mem_range, mem_ofPred_eq]
  refine ⟨fun ⟨n, hn⟩ ↦ ⟨_, _, one_le_snd_sectorSortedMode ω n,
    hn.symm.trans (sectorSortedEigenvalue_eq_sectorEigenvalue ω n)⟩, fun ⟨k, m, hm, hl⟩ ↦ ?_⟩
  obtain ⟨n, hn⟩ : (k, m) ∈ range (sectorSortedMode ω) := by rwa [range_sectorSortedMode hω]
  exact ⟨n, by rw [sectorSortedEigenvalue_eq_sectorEigenvalue, hn, hl]⟩

end SpectrumAndSorting

end Papers.arxiv_2402_16589

end
