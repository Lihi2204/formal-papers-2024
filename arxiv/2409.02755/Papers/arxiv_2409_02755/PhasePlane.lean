module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shikun Cui, Dmitry E. Pelinovsky,
   "Stability of standing periodic waves in the massive Thirring model", arXiv:2409.02755 (v1),
   https://arxiv.org/abs/2409.02755. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2409_02755.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Phase-Plane Analysis and Standing-Wave Classification for the Massive Thirring Model

This module establishes the polar and cylinder reductions of the standing-wave ODE system for
the massive Thirring model under $V = \bar{U}$, proves conservation of the spatial Hamiltonian
level function $B(\theta, \xi) = -2\omega\xi - \xi^2 - 2\xi\cos\theta$ and dynamical invariance
of the zero-amplitude line $\Gamma_0 = \{\xi = 0\}$, classifies all equilibrium points on
$[0, 2\pi) \times \mathbb{R}$ and on the physical half-cylinder $[0, 2\pi) \times [0, \infty)$,
computes the linearization trace and determinant to classify centers and saddles across
$\omega \in \mathbb{R}$, and establishes global trajectory bounds together with the full
level-curve classification across parameter regions $\mathrm{I}$–$\mathrm{IV}$.

## Main declarations

- `polarProfileV_eq_conj`, `spatialHamiltonian_polarProfile`,
  `isStandingWaveODE_polarProfile_of_isPolarODE`, `isPolarODE_at_of_isStandingWaveODE`,
  `isXiThetaODE_of_isPolarODE`: polar and cylinder ODE reductions.
- `deriv_levelFunction_eq_zero`, `levelFunction_const`, `isXiThetaODE_zero_xi`,
  `xi_eq_zero_of_isXiThetaODE`, `xi_nonneg_of_isXiThetaODE`: conserved level function and
  invariance of $\Gamma_0$.
- `IsXiThetaEquilibrium`, `eqPointPPlus`, `eqPointPMinus`, `eqPointQPlus`, `eqPointQMinus`,
  `xiThetaEquilibrium_classification`, `xiThetaEquilibrium_nonneg_xi_classification`:
  equilibrium point families and cylinder classification.
- `xiThetaLinearMatrix`, `IsCenterEquilibrium`, `IsSaddleEquilibrium`,
  `trace_xiThetaLinearMatrix_eq_zero`, `det_xiThetaLinearMatrix_eq`,
  `stabilityPoints_classification`: linearization and center/saddle classification.
- `xi_bounds_on_levelSet`, `isXiThetaODE_xi_bounded`, `levelBranchPlus`, `levelBranchMinus`,
  `no_levelCurve_in_regionIV`, `levelCurveSolutions_classification`,
  `exists_turningPoints_on_periodic_orbits`: global bounds and level-curve classification.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2409_02755

open Complex

/-! ### Polar and Cylinder System Reductions -/

/-- Under the polar ansatz, `V(x)` is the complex conjugate of `U(x)`. -/
theorem polarProfileV_eq_conj (zeta theta : ℝ → ℝ) (x : ℝ) :
    polarProfileV zeta theta x = starRingEnd ℂ (polarProfileU zeta theta x) := by
  rw [polarProfileU_apply, polarProfileV_apply, map_mul, Complex.conj_ofReal]
  rw [← Complex.exp_conj]
  congr 2; rw [map_mul, Complex.conj_I, map_div₀, Complex.conj_ofReal, map_ofNat]

private lemma normSq_exp_mul_I_half (t : ℝ) :
    Complex.normSq (Complex.exp (I * ((t : ℂ) / 2))) = 1 := by
  rw [show I * ((t : ℂ) / 2) = ((t / 2 : ℝ) : ℂ) * I by push_cast; ring,
    Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]

/-- On polar profiles `(U, V)`, the spatial Hamiltonian equals `levelFunction` at
`\xi = \zeta^2`. -/
theorem spatialHamiltonian_polarProfile (omega : ℝ) (zeta theta : ℝ → ℝ) (x : ℝ) :
    spatialHamiltonian omega (polarProfileU zeta theta x) (polarProfileV zeta theta x) =
      levelFunction omega (theta x) (zeta x ^ 2) := by
  rw [polarProfileV_eq_conj, spatialHamiltonian_conj]
  have hnormU : Complex.normSq (polarProfileU zeta theta x) = zeta x ^ 2 := by
    rw [polarProfileU_apply, Complex.normSq_mul, Complex.normSq_ofReal, normSq_exp_mul_I_half]
    ring
  have hsqU : (polarProfileU zeta theta x ^ 2).re = zeta x ^ 2 * Real.cos (theta x) := by
    rw [polarProfileU_apply, mul_pow, ← Complex.exp_nat_mul,
      show (2 : ℕ) * (I * ((theta x : ℂ) / 2)) = ((theta x : ℂ) * I) by push_cast; ring,
      show ((zeta x : ℂ) ^ 2) = ((zeta x ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, mul_add, ← mul_assoc,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, zero_mul, sub_zero, add_zero]
  rw [hnormU, hsqU, levelFunction_def]; ring

private lemma hasDerivAt_polarProfileU {zeta theta : ℝ → ℝ} {x : ℝ}
    (hzeta : DifferentiableAt ℝ zeta x) (htheta : DifferentiableAt ℝ theta x) :
    HasDerivAt (polarProfileU zeta theta)
      ((((deriv zeta x : ℝ) : ℂ) +
          (zeta x : ℂ) * (I * (((deriv theta x : ℝ) : ℂ) / 2))) *
        Complex.exp (I * ((theta x : ℂ) / 2))) x := by
  rw [funext (polarProfileU_apply zeta theta)]
  have hz : HasDerivAt (fun y ↦ (zeta y : ℂ)) ((deriv zeta x : ℝ) : ℂ) x :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hzeta.hasDerivAt
  have ht : HasDerivAt (fun y ↦ (theta y : ℂ)) ((deriv theta x : ℝ) : ℂ) x :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x htheta.hasDerivAt
  convert hz.mul ((ht.div_const 2).const_mul I).cexp using 1; ring

private lemma polarStandingWave_eq_U {omega : ℝ} {zeta theta : ℝ → ℝ} {x : ℝ}
    (hzeta : DifferentiableAt ℝ zeta x) (htheta : DifferentiableAt ℝ theta x) :
    I * deriv (polarProfileU zeta theta) x + (omega : ℂ) * polarProfileU zeta theta x +
      polarProfileV zeta theta x +
      (Complex.normSq (polarProfileV zeta theta x) : ℂ) * polarProfileU zeta theta x =
    Complex.exp (I * ((theta x : ℂ) / 2)) *
      (((zeta x * (-(1 / 2 : ℝ) * deriv theta x + omega + Real.cos (theta x) +
          zeta x ^ 2) : ℝ) : ℂ) +
        I * ((deriv zeta x - zeta x * Real.sin (theta x) : ℝ) : ℂ)) := by
  have hd := hasDerivAt_polarProfileU hzeta htheta
  have hnormV : Complex.normSq (polarProfileV zeta theta x) = zeta x ^ 2 := by
    rw [polarProfileV_eq_conj, Complex.normSq_conj, polarProfileU_apply, Complex.normSq_mul,
      Complex.normSq_ofReal, normSq_exp_mul_I_half]; ring
  have hexp : Complex.exp (-I * ((theta x : ℂ) / 2)) =
      Complex.exp (((-theta x : ℝ) : ℂ) * I) * Complex.exp (I * ((theta x : ℂ) / 2)) := by
    rw [← Complex.exp_add]; push_cast; ring_nf
  have hV : polarProfileV zeta theta x =
      (zeta x : ℂ) * ((Real.cos (theta x) : ℂ) - I * (Real.sin (theta x) : ℂ)) *
        Complex.exp (I * ((theta x : ℂ) / 2)) := by
    rw [polarProfileV_apply, hexp, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]; push_cast; ring
  rw [hd.deriv, polarProfileU_apply, hnormV, hV]; push_cast; ring_nf; rw [Complex.I_sq]; ring

private lemma polarStandingWave_eq_V {omega : ℝ} {zeta theta : ℝ → ℝ} {x : ℝ}
    (hzeta : DifferentiableAt ℝ zeta x) (htheta : DifferentiableAt ℝ theta x) :
    -I * deriv (polarProfileV zeta theta) x + (omega : ℂ) * polarProfileV zeta theta x +
      polarProfileU zeta theta x +
      (Complex.normSq (polarProfileU zeta theta x) : ℂ) * polarProfileV zeta theta x =
    starRingEnd ℂ (I * deriv (polarProfileU zeta theta) x +
      (omega : ℂ) * polarProfileU zeta theta x + polarProfileV zeta theta x +
      (Complex.normSq (polarProfileV zeta theta x) : ℂ) * polarProfileU zeta theta x) := by
  have hU := (hasDerivAt_polarProfileU hzeta htheta).differentiableAt
  have hdV : deriv (polarProfileV zeta theta) x =
      starRingEnd ℂ (deriv (polarProfileU zeta theta) x) := by
    rw [funext (polarProfileV_eq_conj zeta theta)]
    exact (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x hU.hasDerivAt).deriv
  rw [hdV, polarProfileV_eq_conj, Complex.normSq_conj]
  simp only [map_add, map_mul, Complex.conj_I, Complex.conj_ofReal]
  rw [← polarProfileV_eq_conj, polarProfileV_eq_conj, Complex.conj_conj]

/-- Any solution `(\zeta, \theta)` of `IsPolarODE` lifts to a standing-wave ODE solution
`(U, V)`. -/
theorem isStandingWaveODE_polarProfile_of_isPolarODE
    {omega : ℝ} {zeta theta : ℝ → ℝ} (h : IsPolarODE omega zeta theta) :
    IsStandingWaveODE omega (polarProfileU zeta theta) (polarProfileV zeta theta) := by
  rw [isPolarODE_def] at h; rw [isStandingWaveODE_def]; intro x
  rcases h x with ⟨hzeta, htheta, hdz, hdt⟩
  have hU := (hasDerivAt_polarProfileU hzeta htheta).differentiableAt
  have hV : DifferentiableAt ℝ (polarProfileV zeta theta) x := by
    rw [funext (polarProfileV_eq_conj zeta theta)]
    exact (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x hU.hasDerivAt).differentiableAt
  have heqU : I * deriv (polarProfileU zeta theta) x + (omega : ℂ) * polarProfileU zeta theta x +
      polarProfileV zeta theta x +
      (Complex.normSq (polarProfileV zeta theta x) : ℂ) * polarProfileU zeta theta x = 0 := by
    rw [polarStandingWave_eq_U hzeta htheta,
      show -(1 / 2 : ℝ) * deriv theta x + omega + Real.cos (theta x) + zeta x ^ 2 = 0 by
        linarith, show deriv zeta x - zeta x * Real.sin (theta x) = 0 by linarith]; simp
  exact ⟨hU, hV, heqU, by rw [polarStandingWave_eq_V hzeta htheta, heqU, map_zero]⟩

/-- Local converse to the polar reduction: at any point `x` where `\zeta` and `\theta` are
differentiable and `\zeta(x) \neq 0`, a standing-wave ODE solution `(U, V)` satisfies the
polar ODE system at `x`. -/
theorem isPolarODE_at_of_isStandingWaveODE
    {omega : ℝ} {zeta theta : ℝ → ℝ} {x : ℝ}
    (hzeta : DifferentiableAt ℝ zeta x) (htheta : DifferentiableAt ℝ theta x)
    (hne : zeta x ≠ 0)
    (h : IsStandingWaveODE omega (polarProfileU zeta theta) (polarProfileV zeta theta)) :
    deriv zeta x = zeta x * Real.sin (theta x) ∧
      deriv theta x = 2 * Real.cos (theta x) + 2 * zeta x ^ 2 + 2 * omega := by
  rw [isStandingWaveODE_def] at h; rcases h x with ⟨_, _, heqU, _⟩
  rw [polarStandingWave_eq_U hzeta htheta] at heqU
  have hmul := congr_arg (fun z ↦ Complex.exp (-I * ((theta x : ℂ) / 2)) * z) heqU
  rw [← mul_assoc, ← Complex.exp_add,
    show -I * ((theta x : ℂ) / 2) + I * ((theta x : ℂ) / 2) = 0 by ring, Complex.exp_zero,
    one_mul, mul_zero] at hmul
  have him := congr_arg Complex.im hmul; have hre := congr_arg Complex.re hmul
  simp only [Complex.add_im, Complex.add_re, Complex.ofReal_im, Complex.ofReal_re,
    Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.zero_im,
    Complex.zero_re] at him hre
  rcases mul_eq_zero.mp (by linarith : zeta x * (-(1 / 2 : ℝ) * deriv theta x + omega +
      Real.cos (theta x) + zeta x ^ 2) = 0) with hz0 | hlin
  · exact absurd hz0 hne
  · exact ⟨by linarith, by linarith⟩

/-- Global converse to the polar reduction when `\zeta` never vanishes. -/
theorem isPolarODE_of_isStandingWaveODE_polarProfile
    {omega : ℝ} {zeta theta : ℝ → ℝ}
    (hzeta : Differentiable ℝ zeta) (htheta : Differentiable ℝ theta)
    (hne : ∀ x : ℝ, zeta x ≠ 0)
    (h : IsStandingWaveODE omega (polarProfileU zeta theta) (polarProfileV zeta theta)) :
    IsPolarODE omega zeta theta := by
  rw [isPolarODE_def]; intro x
  rcases isPolarODE_at_of_isStandingWaveODE (hzeta x) (htheta x) (hne x) h with ⟨h1, h2⟩
  exact ⟨hzeta x, htheta x, h1, h2⟩

/-- Passing to `\xi = \zeta^2` transforms any solution of `IsPolarODE` into a solution of
`IsXiThetaODE`. -/
theorem isXiThetaODE_of_isPolarODE {omega : ℝ} {zeta theta : ℝ → ℝ}
    (h : IsPolarODE omega zeta theta) :
    IsXiThetaODE omega (fun x ↦ zeta x ^ 2) theta := by
  rw [isPolarODE_def] at h; rw [isXiThetaODE_def]; intro x
  rcases h x with ⟨hzeta, htheta, hdz, hdt⟩
  have hdxi : HasDerivAt (fun y ↦ zeta y ^ 2) (2 * zeta x ^ (2 - 1) * deriv zeta x) x :=
    hzeta.hasDerivAt.pow 2
  exact ⟨hdxi.differentiableAt, htheta, by rw [hdxi.deriv, hdz]; ring, by linarith⟩

/-- Along any solution of `IsXiThetaODE`, the derivative of `levelFunction` vanishes
identically. -/
theorem deriv_levelFunction_eq_zero {omega : ℝ} {xi theta : ℝ → ℝ}
    (h : IsXiThetaODE omega xi theta) (x : ℝ) :
    deriv (fun y ↦ levelFunction omega (theta y) (xi y)) x = 0 := by
  rw [isXiThetaODE_def] at h; rcases h x with ⟨hxi, htheta, hdxi, hdtheta⟩
  have hcos := (Real.hasDerivAt_cos (theta x)).comp x htheta.hasDerivAt
  have htot : HasDerivAt (fun y ↦ levelFunction omega (theta y) (xi y))
      (-2 * omega * deriv xi x - 2 * xi x ^ (2 - 1) * deriv xi x -
        ((2 * deriv xi x) * Real.cos (theta x) +
          (2 * xi x) * (-Real.sin (theta x) * deriv theta x))) x := by
    rw [show (fun y ↦ levelFunction omega (theta y) (xi y)) =
        fun y ↦ -2 * omega * xi y - xi y ^ 2 - 2 * xi y * Real.cos (theta y) from
      funext fun y ↦ levelFunction_def omega (theta y) (xi y)]
    exact ((hxi.hasDerivAt.const_mul (-2 * omega)).sub (hxi.hasDerivAt.pow 2)).sub
      ((hxi.hasDerivAt.const_mul 2).mul hcos)
  rw [htot.deriv, hdxi, hdtheta]; ring

/-- `levelFunction` is constant along every solution of `IsXiThetaODE`. -/
theorem levelFunction_const {omega : ℝ} {xi theta : ℝ → ℝ}
    (h : IsXiThetaODE omega xi theta) (x y : ℝ) :
    levelFunction omega (theta x) (xi x) = levelFunction omega (theta y) (xi y) := by
  have hdiff : Differentiable ℝ (fun z ↦ levelFunction omega (theta z) (xi z)) := by
    rw [show (fun z ↦ levelFunction omega (theta z) (xi z)) =
        fun z ↦ -2 * omega * xi z - xi z ^ 2 - 2 * xi z * Real.cos (theta z) from
      funext fun z ↦ levelFunction_def omega (theta z) (xi z)]
    intro z; rcases (isXiThetaODE_def omega xi theta).mp h z with ⟨hxi, htheta, _⟩
    exact ((hxi.const_mul (-2 * omega)).sub (hxi.pow 2)).sub ((hxi.const_mul 2).mul
      ((Real.hasDerivAt_cos (theta z)).comp z htheta.hasDerivAt).differentiableAt)
  exact is_const_of_deriv_eq_zero hdiff (deriv_levelFunction_eq_zero h) x y

/-- Solutions of `IsXiThetaODE` on the invariant line `\Gamma_0 = \{ \xi = 0 \}` are
characterized by `\theta' = 2\omega + 2\cos\theta`. -/
theorem isXiThetaODE_zero_xi (omega : ℝ) (theta : ℝ → ℝ) :
    IsXiThetaODE omega (fun _ ↦ 0) theta ↔ ∀ x : ℝ,
      DifferentiableAt ℝ theta x ∧ deriv theta x = 2 * omega + 2 * Real.cos (theta x) := by
  rw [isXiThetaODE_def]
  exact ⟨fun h x ↦ ⟨(h x).2.1, by simpa using (h x).2.2.2⟩,
    fun h x ↦ ⟨differentiableAt_const 0, (h x).1, by simp, by linarith [(h x).2]⟩⟩

/-- Dynamical invariance of `\Gamma_0 = \{ \xi = 0 \}`: any solution of `IsXiThetaODE` vanishing
at one point vanishes everywhere. -/
theorem xi_eq_zero_of_isXiThetaODE {omega : ℝ} {xi theta : ℝ → ℝ}
    (h : IsXiThetaODE omega xi theta) {x0 : ℝ} (h0 : xi x0 = 0) :
    ∀ x : ℝ, xi x = 0 := by
  rw [isXiThetaODE_def] at h
  have hcont : Continuous xi := continuous_iff_continuousAt.mpr fun z ↦ (h z).1.continuousAt
  let S : Set ℝ := {z : ℝ | xi z = 0}
  have hopen : IsOpen S := by
    rw [Metric.isOpen_iff]; intro y hy; refine ⟨1 / 4, by norm_num, fun z hz ↦ ?_⟩
    obtain ⟨t0, ht0_mem, ht0_max⟩ := (isCompact_closedBall y (1 / 4)).exists_isMaxOn
      (Metric.nonempty_closedBall.mpr (by norm_num)) hcont.norm.continuousOn
    have hderiv_le : ∀ u ∈ Metric.closedBall y (1 / 4), ‖deriv xi u‖ ≤ 2 * ‖xi t0‖ := by
      intro u hu; rcases h u with ⟨_, _, hdx, _⟩; rw [hdx, Real.norm_eq_abs]
      calc |2 * xi u * Real.sin (theta u)| = 2 * ‖xi u‖ * |Real.sin (theta u)| := by
            simp [abs_mul, Real.norm_eq_abs]
        _ ≤ 2 * ‖xi t0‖ * 1 := by gcongr; exacts [ht0_max hu, Real.abs_sin_le_one (theta u)]
        _ = 2 * ‖xi t0‖ := mul_one _
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (fun u _ ↦ (h u).1) hderiv_le
      (convex_closedBall y (1 / 4)) (Metric.mem_closedBall_self (by norm_num)) ht0_mem
    have hy0 : xi y = 0 := hy; rw [hy0, sub_zero] at hmvt
    have ht0_dist : ‖t0 - y‖ ≤ 1 / 4 := mem_closedBall_iff_norm.mp ht0_mem
    have ht0_norm : ‖xi t0‖ = 0 := by have hnn : 0 ≤ ‖xi t0‖ := norm_nonneg _; nlinarith
    exact norm_eq_zero.mp (le_antisymm
      ((ht0_max (Metric.ball_subset_closedBall hz)).trans ht0_norm.le) (norm_nonneg _))
  have huniv : S = Set.univ :=
    IsClopen.eq_univ ⟨isClosed_eq hcont continuous_const, hopen⟩ ⟨x0, h0⟩
  intro x; change x ∈ S; rw [huniv]; trivial

/-- Positive invariance of the upper half-cylinder `\xi \ge 0` under `IsXiThetaODE`. -/
theorem xi_nonneg_of_isXiThetaODE {omega : ℝ} {xi theta : ℝ → ℝ}
    (h : IsXiThetaODE omega xi theta) {x0 : ℝ} (h0 : 0 ≤ xi x0) :
    ∀ x : ℝ, 0 ≤ xi x := by
  intro x; by_contra hlt; push Not at hlt
  have hcont : Continuous xi := continuous_iff_continuousAt.mpr fun z ↦
    ((isXiThetaODE_def omega xi theta).mp h z).1.continuousAt
  obtain ⟨z, _, hz0⟩ := intermediate_value_uIcc hcont.continuousOn
    (Set.Icc_subset_uIcc ⟨hlt.le, h0⟩)
  exact hlt.ne (xi_eq_zero_of_isXiThetaODE h hz0 x)

/-! ### Equilibrium Points on the Cylinder -/

/-- Equilibrium condition for the cylinder system `IsXiThetaODE`:
`\xi \sin \theta = 0` and `\omega + \xi + \cos \theta = 0`. -/
def IsXiThetaEquilibrium (omega theta xi : ℝ) : Prop :=
  xi * Real.sin theta = 0 ∧ omega + xi + Real.cos theta = 0

theorem isXiThetaEquilibrium_def (omega theta xi : ℝ) :
    IsXiThetaEquilibrium omega theta xi ↔
      xi * Real.sin theta = 0 ∧ omega + xi + Real.cos theta = 0 := Iff.rfl

/-- Constant functions `(\theta_0, \xi_0)` solve `IsXiThetaODE` if and only if
`IsXiThetaEquilibrium omega theta0 xi0`. -/
theorem isXiThetaODE_const_iff (omega theta0 xi0 : ℝ) :
    IsXiThetaODE omega (fun _ ↦ xi0) (fun _ ↦ theta0) ↔
      IsXiThetaEquilibrium omega theta0 xi0 := by
  rw [isXiThetaODE_def, isXiThetaEquilibrium_def]
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ x ↦
    ⟨differentiableAt_const xi0, differentiableAt_const theta0, ?_, ?_⟩⟩
  · rcases h 0 with ⟨_, _, h1, h2⟩; simp only [deriv_const] at h1 h2
    exact ⟨by linarith, by linarith⟩
  · simp only [deriv_const]; linarith
  · simp only [deriv_const]; linarith

/-- Equilibrium family `P_+(\omega) = (0, -(1 + \omega))`. -/
def eqPointPPlus (omega : ℝ) : ℝ × ℝ := (0, -(1 + omega))

/-- Equilibrium family `P_-(\omega) = (\pi, 1 - \omega)`. -/
def eqPointPMinus (omega : ℝ) : ℝ × ℝ := (Real.pi, 1 - omega)

/-- Equilibrium family `Q_+(\omega) = (\arccos(-\omega), 0)` for `|\omega| \le 1`. -/
def eqPointQPlus (omega : ℝ) : ℝ × ℝ := (Real.arccos (-omega), 0)

/-- Equilibrium family `Q_-(\omega) = (2\pi - \arccos(-\omega), 0)` for `|\omega| \le 1`. -/
def eqPointQMinus (omega : ℝ) : ℝ × ℝ := (2 * Real.pi - Real.arccos (-omega), 0)

@[simp] theorem eqPointPPlus_fst (omega : ℝ) : (eqPointPPlus omega).1 = 0 := rfl
@[simp] theorem eqPointPPlus_snd (omega : ℝ) : (eqPointPPlus omega).2 = -(1 + omega) := rfl
@[simp] theorem eqPointPMinus_fst (omega : ℝ) : (eqPointPMinus omega).1 = Real.pi := rfl
@[simp] theorem eqPointPMinus_snd (omega : ℝ) : (eqPointPMinus omega).2 = 1 - omega := rfl
@[simp] theorem eqPointQPlus_fst (omega : ℝ) :
    (eqPointQPlus omega).1 = Real.arccos (-omega) := rfl
@[simp] theorem eqPointQPlus_snd (omega : ℝ) : (eqPointQPlus omega).2 = 0 := rfl
@[simp] theorem eqPointQMinus_fst (omega : ℝ) :
    (eqPointQMinus omega).1 = 2 * Real.pi - Real.arccos (-omega) := rfl
@[simp] theorem eqPointQMinus_snd (omega : ℝ) : (eqPointQMinus omega).2 = 0 := rfl

/-- At `\omega = -1`, `Q_+(-1)` coalesces with `P_+(-1) = (0, 0)`. -/
theorem eqPointQPlus_neg_one : eqPointQPlus (-1) = eqPointPPlus (-1) := by ext <;> simp

/-- At `\omega = -1`, `Q_-(-1) = (2\pi, 0)`, which identifies with `P_+(-1)` modulo `2\pi`. -/
theorem eqPointQMinus_neg_one : eqPointQMinus (-1) = (2 * Real.pi, 0) := by ext <;> simp

/-- At `\omega = 1`, `Q_+(1)` coalesces with `P_-(1) = (\pi, 0)`. -/
theorem eqPointQPlus_one : eqPointQPlus 1 = eqPointPMinus 1 := by ext <;> simp

/-- At `\omega = 1`, `Q_-(1)` coalesces with `P_-(1) = (\pi, 0)`. -/
theorem eqPointQMinus_one : eqPointQMinus 1 = eqPointPMinus 1 := by ext <;> simp; ring

private lemma cos_arccos_neg {omega : ℝ} (h : -1 ≤ omega ∧ omega ≤ 1) :
    Real.cos (Real.arccos (-omega)) = -omega := Real.cos_arccos (by linarith) (by linarith)

theorem eqPointPPlus_isEquilibrium (omega : ℝ) :
    IsXiThetaEquilibrium omega (eqPointPPlus omega).1 (eqPointPPlus omega).2 := by
  rw [isXiThetaEquilibrium_def]; simp

theorem eqPointPMinus_isEquilibrium (omega : ℝ) :
    IsXiThetaEquilibrium omega (eqPointPMinus omega).1 (eqPointPMinus omega).2 := by
  rw [isXiThetaEquilibrium_def]; simp

theorem eqPointQPlus_isEquilibrium {omega : ℝ} (h : -1 ≤ omega ∧ omega ≤ 1) :
    IsXiThetaEquilibrium omega (eqPointQPlus omega).1 (eqPointQPlus omega).2 := by
  rw [isXiThetaEquilibrium_def]; simp [cos_arccos_neg h]

theorem eqPointQMinus_isEquilibrium {omega : ℝ} (h : -1 ≤ omega ∧ omega ≤ 1) :
    IsXiThetaEquilibrium omega (eqPointQMinus omega).1 (eqPointQMinus omega).2 := by
  rw [isXiThetaEquilibrium_def]; simp [Real.cos_two_pi_sub, cos_arccos_neg h]

private lemma sin_eq_zero_of_mem_Ico {theta : ℝ} (h0 : 0 ≤ theta) (h2pi : theta < 2 * Real.pi)
    (hsin : Real.sin theta = 0) : theta = 0 ∨ theta = Real.pi := by
  obtain ⟨k, rfl⟩ := Real.sin_eq_zero_iff.mp hsin; have hpi : 0 < Real.pi := Real.pi_pos
  have hk0 : 0 ≤ k := by
    by_contra hk; push Not at hk
    have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk
    nlinarith
  have hk2 : k < 2 := by
    by_contra hk; push Not at hk
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · exact Or.inl (by simp)
  · exact Or.inr (by simp)

private lemma cos_eq_iff_of_mem_Ico {theta c : ℝ} (h0 : 0 ≤ theta) (h2pi : theta < 2 * Real.pi)
    (hc1 : -1 ≤ c) (hc2 : c ≤ 1) :
    Real.cos theta = c ↔ theta = Real.arccos c ∨ theta = 2 * Real.pi - Real.arccos c := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.elim (fun h ↦ by rw [h, Real.cos_arccos hc1 hc2])
    (fun h ↦ by rw [h, Real.cos_two_pi_sub, Real.cos_arccos hc1 hc2])⟩
  rcases le_total theta Real.pi with hpi | hpi
  · exact Or.inl (by rw [← h, Real.arccos_cos h0 hpi])
  · have ha : Real.arccos c = 2 * Real.pi - theta := by
      rw [← h, ← Real.cos_two_pi_sub theta, Real.arccos_cos (by linarith) (by linarith)]
    exact Or.inr (by linarith)

/-- Complete classification of equilibrium points in the cylinder `[0, 2\pi) \times \mathbb{R}`
for all `\omega \in \mathbb{R}`. -/
theorem xiThetaEquilibrium_classification (omega theta xi : ℝ)
    (htheta : 0 ≤ theta ∧ theta < 2 * Real.pi) :
    IsXiThetaEquilibrium omega theta xi ↔
      (theta, xi) = eqPointPPlus omega ∨
      (theta, xi) = eqPointPMinus omega ∨
      (-1 ≤ omega ∧ omega ≤ 1 ∧ (theta, xi) = eqPointQPlus omega) ∨
      (-1 < omega ∧ omega ≤ 1 ∧ (theta, xi) = eqPointQMinus omega) := by
  constructor
  · intro h; rw [isXiThetaEquilibrium_def] at h; rcases h with ⟨hmul, hsum⟩
    rcases mul_eq_zero.mp hmul with hxi0 | hsin0
    · have hw : -1 ≤ omega ∧ omega ≤ 1 :=
        ⟨by linarith [Real.cos_le_one theta], by linarith [Real.neg_one_le_cos theta]⟩
      rcases (cos_eq_iff_of_mem_Ico htheta.1 htheta.2 (by linarith) (by linarith)).mp
          (by linarith : Real.cos theta = -omega) with hqp | hqm
      · exact Or.inr (Or.inr (Or.inl ⟨hw.1, hw.2, Prod.ext hqp hxi0⟩))
      · rcases eq_or_lt_of_le hw.1 with rfl | hwm1
        · simp only [neg_neg, Real.arccos_one, sub_zero] at hqm; exact absurd hqm htheta.2.ne
        · exact Or.inr (Or.inr (Or.inr ⟨hwm1, hw.2, Prod.ext hqm hxi0⟩))
    · rcases sin_eq_zero_of_mem_Ico htheta.1 htheta.2 hsin0 with rfl | rfl
      · exact Or.inl (Prod.ext rfl
          (by simp only [eqPointPPlus_snd, Real.cos_zero] at *; linarith))
      · exact Or.inr (Or.inl (Prod.ext rfl
          (by simp only [eqPointPMinus_snd, Real.cos_pi] at *; linarith)))
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h1, h2, hqp⟩ | ⟨_, h2, hqm⟩)
    · exact eqPointPPlus_isEquilibrium omega
    · exact eqPointPMinus_isEquilibrium omega
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hqp; exact eqPointQPlus_isEquilibrium ⟨h1, h2⟩
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hqm
      exact eqPointQMinus_isEquilibrium ⟨by linarith, h2⟩

/-- When `|\omega| \le 1`, equilibrium points in `[0, 2\pi) \times \mathbb{R}` belong to
`\{P_+, P_-, Q_+, Q_-\}` (with `Q_-(-1) = (2\pi, 0)` outside `[0, 2\pi)`). -/
theorem xiThetaEquilibrium_iff_of_abs_le_one {omega : ℝ} (hw : -1 ≤ omega ∧ omega ≤ 1)
    (theta xi : ℝ) (htheta : 0 ≤ theta ∧ theta < 2 * Real.pi) :
    IsXiThetaEquilibrium omega theta xi ↔
      (theta, xi) = eqPointPPlus omega ∨ (theta, xi) = eqPointPMinus omega ∨
      (theta, xi) = eqPointQPlus omega ∨ (-1 < omega ∧ (theta, xi) = eqPointQMinus omega) := by
  rw [xiThetaEquilibrium_classification omega theta xi htheta]; simp [hw.1, hw.2]

/-- When `|\omega| > 1`, the only equilibrium points in `[0, 2\pi) \times \mathbb{R}` are
`P_+(\omega)` and `P_-(\omega)`. -/
theorem xiThetaEquilibrium_iff_of_abs_gt_one {omega : ℝ} (hw : 1 < |omega|) (theta xi : ℝ)
    (htheta : 0 ≤ theta ∧ theta < 2 * Real.pi) :
    IsXiThetaEquilibrium omega theta xi ↔
      (theta, xi) = eqPointPPlus omega ∨ (theta, xi) = eqPointPMinus omega := by
  rw [xiThetaEquilibrium_classification omega theta xi htheta]
  have hnot : ¬ (-1 ≤ omega ∧ omega ≤ 1) := fun h ↦ (abs_le.mpr h).not_gt hw
  refine ⟨?_, fun h ↦ h.elim Or.inl (Or.inr ∘ Or.inl)⟩
  rintro (h | h | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩) <;>
    first | exact Or.inl h | exact Or.inr h | exact absurd ⟨by linarith, h2⟩ hnot

/-- Classification of equilibrium points in the physical half-cylinder
`[0, 2\pi) \times [0, \infty)`. In particular, no equilibrium points exist for `\omega > 1`. -/
theorem xiThetaEquilibrium_nonneg_xi_classification (omega theta xi : ℝ)
    (htheta : 0 ≤ theta ∧ theta < 2 * Real.pi) (hxi : 0 ≤ xi) :
    IsXiThetaEquilibrium omega theta xi ↔
      (omega ≤ -1 ∧ (theta, xi) = eqPointPPlus omega) ∨
      (omega ≤ 1 ∧ (theta, xi) = eqPointPMinus omega) ∨
      (-1 < omega ∧ omega < 1 ∧
        ((theta, xi) = eqPointQPlus omega ∨ (theta, xi) = eqPointQMinus omega)) := by
  rw [xiThetaEquilibrium_classification omega theta xi htheta]
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro (hp | hm | ⟨h1, h2, hqp⟩ | ⟨h1, h2, hqm⟩)
    · obtain ⟨_, rfl⟩ := Prod.ext_iff.mp hp
      exact Or.inl ⟨by simp only [eqPointPPlus_snd] at hxi; linarith, hp⟩
    · obtain ⟨_, rfl⟩ := Prod.ext_iff.mp hm
      exact Or.inr (Or.inl ⟨by simp only [eqPointPMinus_snd] at hxi; linarith, hm⟩)
    · rcases eq_or_lt_of_le h1 with rfl | h1lt
      · exact Or.inl ⟨le_rfl, hqp.trans eqPointQPlus_neg_one⟩
      · rcases eq_or_lt_of_le h2 with rfl | h2lt
        · exact Or.inr (Or.inl ⟨le_rfl, hqp.trans eqPointQPlus_one⟩)
        · exact Or.inr (Or.inr ⟨h1lt, h2lt, Or.inl hqp⟩)
    · rcases eq_or_lt_of_le h2 with rfl | h2lt
      · exact Or.inr (Or.inl ⟨le_rfl, hqm.trans eqPointQMinus_one⟩)
      · exact Or.inr (Or.inr ⟨h1, h2lt, Or.inr hqm⟩)
  · rcases h with ⟨_, hp⟩ | ⟨_, hm⟩ | ⟨h1, h2, hqp | hqm⟩ <;>
      first | exact Or.inl hp | exact Or.inr (Or.inl hm) |
        exact Or.inr (Or.inr (Or.inl ⟨h1.le, h2.le, hqp⟩)) |
        exact Or.inr (Or.inr (Or.inr ⟨h1, h2.le, hqm⟩))

/-! ### Linearization and Center/Saddle Classification -/

/-- Coefficient matrix `A(\theta_0, \xi_0)` of the linearized cylinder system around
`(\theta_0, \xi_0)`. -/
def xiThetaLinearMatrix (theta0 xi0 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (2 : ℝ) • Matrix.of fun (i j : Fin 2) ↦
    match i, j with
    | 0, 0 => Real.sin theta0
    | 0, 1 => xi0 * Real.cos theta0
    | 1, 0 => 1
    | 1, 1 => -Real.sin theta0

@[simp] theorem xiThetaLinearMatrix_00 (theta0 xi0 : ℝ) :
    xiThetaLinearMatrix theta0 xi0 0 0 = 2 * Real.sin theta0 := by simp [xiThetaLinearMatrix]
@[simp] theorem xiThetaLinearMatrix_01 (theta0 xi0 : ℝ) :
    xiThetaLinearMatrix theta0 xi0 0 1 = 2 * (xi0 * Real.cos theta0) := by
  simp [xiThetaLinearMatrix]
@[simp] theorem xiThetaLinearMatrix_10 (theta0 xi0 : ℝ) :
    xiThetaLinearMatrix theta0 xi0 1 0 = 2 := by simp [xiThetaLinearMatrix]
@[simp] theorem xiThetaLinearMatrix_11 (theta0 xi0 : ℝ) :
    xiThetaLinearMatrix theta0 xi0 1 1 = 2 * -Real.sin theta0 := by simp [xiThetaLinearMatrix]

/-- An equilibrium point `(\theta_0, \xi_0)` is a linear center when `\det A > 0`. -/
def IsCenterEquilibrium (theta0 xi0 : ℝ) : Prop :=
  0 < Matrix.det (xiThetaLinearMatrix theta0 xi0)

/-- An equilibrium point `(\theta_0, \xi_0)` is a linear saddle when `\det A < 0`. -/
def IsSaddleEquilibrium (theta0 xi0 : ℝ) : Prop :=
  Matrix.det (xiThetaLinearMatrix theta0 xi0) < 0

theorem isCenterEquilibrium_def (theta0 xi0 : ℝ) :
    IsCenterEquilibrium theta0 xi0 ↔ 0 < Matrix.det (xiThetaLinearMatrix theta0 xi0) := Iff.rfl

theorem isSaddleEquilibrium_def (theta0 xi0 : ℝ) :
    IsSaddleEquilibrium theta0 xi0 ↔ Matrix.det (xiThetaLinearMatrix theta0 xi0) < 0 := Iff.rfl

/-- The trace of the linearization matrix vanishes identically. -/
theorem trace_xiThetaLinearMatrix_eq_zero (theta0 xi0 : ℝ) :
    Matrix.trace (xiThetaLinearMatrix theta0 xi0) = 0 := by
  simp [Matrix.trace, Fin.sum_univ_two]

/-- The determinant of the linearization matrix is
`-4 (\sin^2 \theta_0 + \xi_0 \cos \theta_0)`. -/
theorem det_xiThetaLinearMatrix_eq (theta0 xi0 : ℝ) :
    Matrix.det (xiThetaLinearMatrix theta0 xi0) =
      -4 * (Real.sin theta0 ^ 2 + xi0 * Real.cos theta0) := by
  rw [Matrix.det_fin_two, xiThetaLinearMatrix_00, xiThetaLinearMatrix_01,
    xiThetaLinearMatrix_10, xiThetaLinearMatrix_11]; ring

theorem det_xiThetaLinearMatrix_eqPointPPlus (omega : ℝ) :
    Matrix.det (xiThetaLinearMatrix (eqPointPPlus omega).1 (eqPointPPlus omega).2) =
      4 * (1 + omega) := by rw [det_xiThetaLinearMatrix_eq]; simp; ring

theorem det_xiThetaLinearMatrix_eqPointPMinus (omega : ℝ) :
    Matrix.det (xiThetaLinearMatrix (eqPointPMinus omega).1 (eqPointPMinus omega).2) =
      4 * (1 - omega) := by rw [det_xiThetaLinearMatrix_eq]; simp; ring

private lemma sin_sq_arccos_neg {omega : ℝ} (h : -1 ≤ omega ∧ omega ≤ 1) :
    Real.sin (Real.arccos (-omega)) ^ 2 = 1 - omega ^ 2 := by
  have hsc := Real.sin_sq_add_cos_sq (Real.arccos (-omega))
  rw [cos_arccos_neg h] at hsc; linarith

theorem det_xiThetaLinearMatrix_eqPointQPlus {omega : ℝ} (h : -1 ≤ omega ∧ omega ≤ 1) :
    Matrix.det (xiThetaLinearMatrix (eqPointQPlus omega).1 (eqPointQPlus omega).2) =
      -4 * (1 - omega ^ 2) := by
  rw [det_xiThetaLinearMatrix_eq, eqPointQPlus_fst, eqPointQPlus_snd, zero_mul, add_zero,
    sin_sq_arccos_neg h]

theorem det_xiThetaLinearMatrix_eqPointQMinus {omega : ℝ} (h : -1 ≤ omega ∧ omega ≤ 1) :
    Matrix.det (xiThetaLinearMatrix (eqPointQMinus omega).1 (eqPointQMinus omega).2) =
      -4 * (1 - omega ^ 2) := by
  rw [det_xiThetaLinearMatrix_eq, eqPointQMinus_fst, eqPointQMinus_snd, zero_mul, add_zero,
    Real.sin_two_pi_sub, neg_sq, sin_sq_arccos_neg h]

/-- Complete center/saddle classification of equilibrium points across the three parameter
regimes `\omega > 1`, `\omega \in (-1, 1)`, and `\omega < -1`. -/
theorem stabilityPoints_classification (omega : ℝ) :
    (1 < omega →
      IsCenterEquilibrium (eqPointPPlus omega).1 (eqPointPPlus omega).2 ∧
      IsSaddleEquilibrium (eqPointPMinus omega).1 (eqPointPMinus omega).2) ∧
    (-1 < omega ∧ omega < 1 →
      IsCenterEquilibrium (eqPointPPlus omega).1 (eqPointPPlus omega).2 ∧
      IsCenterEquilibrium (eqPointPMinus omega).1 (eqPointPMinus omega).2 ∧
      IsSaddleEquilibrium (eqPointQPlus omega).1 (eqPointQPlus omega).2 ∧
      IsSaddleEquilibrium (eqPointQMinus omega).1 (eqPointQMinus omega).2) ∧
    (omega < -1 →
      IsSaddleEquilibrium (eqPointPPlus omega).1 (eqPointPPlus omega).2 ∧
      IsCenterEquilibrium (eqPointPMinus omega).1 (eqPointPMinus omega).2) := by
  simp only [isCenterEquilibrium_def, isSaddleEquilibrium_def,
    det_xiThetaLinearMatrix_eqPointPPlus, det_xiThetaLinearMatrix_eqPointPMinus]
  refine ⟨fun hw ↦ ⟨by linarith, by linarith⟩, fun hw ↦ ?_, fun hw ↦ ⟨by linarith, by linarith⟩⟩
  have hle : -1 ≤ omega ∧ omega ≤ 1 := ⟨hw.1.le, hw.2.le⟩
  rw [det_xiThetaLinearMatrix_eqPointQPlus hle, det_xiThetaLinearMatrix_eqPointQMinus hle]
  have hsq : 0 < 1 - omega ^ 2 := by nlinarith
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-! ### Level-Set Bounds and Phase-Portrait Classification -/

/-- A priori two-sided quadratic inequalities and explicit upper bound on `\xi \ge 0` along any
level set `levelFunction omega theta xi = b`. -/
theorem xi_bounds_on_levelSet {omega theta xi b : ℝ}
    (hB : levelFunction omega theta xi = b) (hxi : 0 ≤ xi) :
    (1 + omega) ^ 2 - (xi + omega + 1) ^ 2 ≤ b ∧
    b ≤ (1 - omega) ^ 2 - (xi + omega - 1) ^ 2 ∧
    xi ≤ 1 - omega + Real.sqrt ((1 - omega) ^ 2 - b) := by
  rw [levelFunction_def] at hB
  have hmul1 : xi * Real.cos theta ≤ xi := by
    simpa using mul_le_mul_of_nonneg_left (Real.cos_le_one theta) hxi
  have hmul2 : -xi ≤ xi * Real.cos theta := by
    simpa using mul_le_mul_of_nonneg_left (Real.neg_one_le_cos theta) hxi
  have hsqrt : xi + omega - 1 ≤ Real.sqrt ((1 - omega) ^ 2 - b) :=
    (le_abs_self _).trans_eq (Real.sqrt_sq_eq_abs _).symm |>.trans
      (Real.sqrt_le_sqrt (by linarith))
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Global boundedness of all `\xi \ge 0` trajectories of `IsXiThetaODE`. -/
theorem isXiThetaODE_xi_bounded {omega : ℝ} {xi theta : ℝ → ℝ}
    (h : IsXiThetaODE omega xi theta) {x0 : ℝ} (hxi0 : 0 ≤ xi x0) :
    ∀ x : ℝ, 0 ≤ xi x ∧
      xi x ≤ 1 - omega +
        Real.sqrt ((1 - omega) ^ 2 - levelFunction omega (theta x0) (xi x0)) := by
  intro x; have hxi : 0 ≤ xi x := xi_nonneg_of_isXiThetaODE h hxi0 x
  exact ⟨hxi, (xi_bounds_on_levelSet (levelFunction_const h x x0) hxi).2.2⟩

/-- Quadratic characterization of the level equation `levelFunction omega theta xi = b`. -/
theorem levelFunction_eq_iff_quadratic (omega theta xi b : ℝ) :
    levelFunction omega theta xi = b ↔
      xi ^ 2 + 2 * (omega + Real.cos theta) * xi + b = 0 := by
  rw [levelFunction_def]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Upper branch `\xi_+(\theta)` of the level curve `B(\theta, \xi) = b`. -/
def levelBranchPlus (omega b theta : ℝ) : ℝ :=
  -(omega + Real.cos theta) + Real.sqrt ((omega + Real.cos theta) ^ 2 - b)

/-- Lower branch `\xi_-(\theta)` of the level curve `B(\theta, \xi) = b`. -/
def levelBranchMinus (omega b theta : ℝ) : ℝ :=
  -(omega + Real.cos theta) - Real.sqrt ((omega + Real.cos theta) ^ 2 - b)

@[simp] theorem levelBranchPlus_apply (omega b theta : ℝ) :
    levelBranchPlus omega b theta =
      -(omega + Real.cos theta) + Real.sqrt ((omega + Real.cos theta) ^ 2 - b) := rfl

@[simp] theorem levelBranchMinus_apply (omega b theta : ℝ) :
    levelBranchMinus omega b theta =
      -(omega + Real.cos theta) - Real.sqrt ((omega + Real.cos theta) ^ 2 - b) := rfl

private lemma sqrt_sq_of_nonpos {x : ℝ} (hx : x ≤ 0) : Real.sqrt (x ^ 2) = -x := by
  rw [← neg_sq]; exact Real.sqrt_sq (by linarith)

private lemma abs_lt_sqrt_sq_sub {b : ℝ} (p : ℝ) (hb : b < 0) :
    |p| < Real.sqrt (p ^ 2 - b) := by
  rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg p) (by linarith)

private lemma disc_le_sq_of_le_neg {b p : ℝ} (hb : 0 < b) (hp : p ≤ -Real.sqrt b) :
    b ≤ p ^ 2 := by
  have h1 : Real.sqrt b ≤ -p := by linarith
  have h2 : Real.sqrt b ^ 2 ≤ (-p) ^ 2 := by nlinarith [Real.sqrt_nonneg b]
  rw [Real.sq_sqrt hb.le] at h2; linarith

private lemma levelFunction_eq_iff_branches {omega theta xi b : ℝ}
    (hdisc : b ≤ (omega + Real.cos theta) ^ 2) :
    levelFunction omega theta xi = b ↔
      xi = levelBranchPlus omega b theta ∨ xi = levelBranchMinus omega b theta := by
  rw [levelFunction_eq_iff_quadratic,
    show (xi ^ 2 + 2 * (omega + Real.cos theta) * xi + b = 0 ↔
      (xi + (omega + Real.cos theta)) ^ 2 = (omega + Real.cos theta) ^ 2 - b) from
      ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩,
    ← Real.sq_sqrt (by linarith : 0 ≤ (omega + Real.cos theta) ^ 2 - b),
    sq, sq, mul_self_eq_mul_self_iff]
  constructor <;> rintro (h | h) <;> [left; right; left; right] <;>
    simp only [levelBranchPlus_apply, levelBranchMinus_apply] at * <;> linarith

private lemma cos_le_iff_of_mem_Ico {theta c : ℝ} (h0 : 0 ≤ theta) (h2pi : theta < 2 * Real.pi)
    (hc1 : -1 ≤ c) (hc2 : c ≤ 1) :
    Real.cos theta ≤ c ↔ Real.arccos c ≤ theta ∧ theta ≤ 2 * Real.pi - Real.arccos c := by
  set a := Real.arccos c
  have ha : a ∈ Set.Icc 0 Real.pi := ⟨Real.arccos_nonneg c, Real.arccos_le_pi c⟩
  have hcos_a : Real.cos a = c := Real.cos_arccos hc1 hc2
  rcases le_total theta Real.pi with hpi | hpi
  · rw [← hcos_a, Real.strictAntiOn_cos.le_iff_ge ⟨h0, hpi⟩ ha]
    exact ⟨fun hat ↦ ⟨hat, by linarith [ha.2]⟩, And.left⟩
  · rw [← Real.cos_two_pi_sub theta, ← hcos_a,
      Real.strictAntiOn_cos.le_iff_ge ⟨by linarith, by linarith⟩ ha]
    exact ⟨fun hat ↦ ⟨by linarith [ha.2], by linarith⟩, fun h ↦ by linarith [h.2]⟩

private lemma cos_lt_iff_of_mem_Ico {theta c : ℝ} (h0 : 0 ≤ theta) (h2pi : theta < 2 * Real.pi)
    (hc1 : -1 ≤ c) (hc2 : c ≤ 1) :
    Real.cos theta < c ↔ Real.arccos c < theta ∧ theta < 2 * Real.pi - Real.arccos c := by
  set a := Real.arccos c
  have ha : a ∈ Set.Icc 0 Real.pi := ⟨Real.arccos_nonneg c, Real.arccos_le_pi c⟩
  have hcos_a : Real.cos a = c := Real.cos_arccos hc1 hc2
  rcases le_total theta Real.pi with hpi | hpi
  · rw [← hcos_a, Real.strictAntiOn_cos.lt_iff_gt ⟨h0, hpi⟩ ha]
    exact ⟨fun hat ↦ ⟨hat, by linarith⟩, And.left⟩
  · rw [← Real.cos_two_pi_sub theta, ← hcos_a,
      Real.strictAntiOn_cos.lt_iff_gt ⟨by linarith, by linarith⟩ ha]
    exact ⟨fun hat ↦ ⟨by linarith, by linarith⟩, fun h ↦ by linarith [h.2]⟩

/-- General characterization of `levelFunction omega theta xi = b` on `\xi \ge 0` in terms of
the sign of `b` and the branches `levelBranchPlus`, `levelBranchMinus`. -/
theorem levelCurve_nonneg_xi_iff (omega b theta xi : ℝ) (hxi : 0 ≤ xi) :
    (b < 0 → (levelFunction omega theta xi = b ↔ xi = levelBranchPlus omega b theta)) ∧
    (b = 0 → (levelFunction omega theta xi = 0 ↔
      xi = 0 ∨ (omega + Real.cos theta < 0 ∧ xi = -2 * (omega + Real.cos theta)))) ∧
    (0 < b → (levelFunction omega theta xi = b ↔
      omega + Real.cos theta ≤ -Real.sqrt b ∧
      (xi = levelBranchPlus omega b theta ∨ xi = levelBranchMinus omega b theta))) := by
  set p : ℝ := omega + Real.cos theta
  refine ⟨fun hb ↦ ?_, fun hb ↦ ?_, fun hb ↦ ?_⟩
  · rw [levelFunction_eq_iff_branches (by nlinarith [sq_nonneg p])]
    have hmin_neg : -(omega + Real.cos theta) - Real.sqrt ((omega + Real.cos theta) ^ 2 - b) <
        0 := by
      have h1 := lt_of_le_of_lt (neg_le_abs p) (abs_lt_sqrt_sq_sub p hb)
      change -p - Real.sqrt (p ^ 2 - b) < 0; linarith
    rw [levelBranchMinus_apply]; exact ⟨fun h ↦ h.elim id (fun h ↦ by linarith), Or.inl⟩
  · subst hb
    rw [levelFunction_eq_iff_quadratic,
      show xi ^ 2 + 2 * p * xi + 0 = xi * (xi + 2 * p) by ring, mul_eq_zero]
    refine ⟨?_, fun h ↦ h.elim Or.inl (fun ⟨_, h⟩ ↦ Or.inr (by linarith))⟩
    rintro (rfl | h); · exact Or.inl rfl
    rcases eq_or_lt_of_le hxi with rfl | hxipos
    · exact Or.inl rfl
    · exact Or.inr ⟨by linarith, by linarith⟩
  · refine ⟨fun hB ↦ ?_, fun ⟨hp_bound, hbr⟩ ↦
      (levelFunction_eq_iff_branches (disc_le_sq_of_le_neg hb hp_bound)).mpr hbr⟩
    have hsq : (xi + p) ^ 2 = p ^ 2 - b := by
      rw [levelFunction_eq_iff_quadratic] at hB; linarith
    have hb_le : b ≤ p ^ 2 := by nlinarith [sq_nonneg (xi + p)]
    have hp_neg : p < 0 := by
      by_contra hp0; push Not at hp0
      have : p ^ 2 ≤ (xi + p) ^ 2 := by nlinarith
      linarith
    exact ⟨by linarith [(Real.sqrt_le_sqrt hb_le).trans_eq (sqrt_sq_of_nonpos hp_neg.le)],
      (levelFunction_eq_iff_branches hb_le).mp hB⟩

/-- Non-existence of `\xi \ge 0` level-curve solutions in `RegionIV`. -/
theorem no_levelCurve_in_regionIV {b omega : ℝ} (hIV : RegionIV b omega)
    (theta xi : ℝ) (hxi : 0 ≤ xi) :
    levelFunction omega theta xi ≠ b := by
  rw [regionIV_def] at hIV
  rcases hIV with ⟨hb, hw | ⟨hw1, hbm⟩⟩
  · intro hB
    have hp := ((levelCurve_nonneg_xi_iff omega b theta xi hxi).2.2 hb).mp hB |>.1
    linarith [Real.neg_one_le_cos theta, Real.sqrt_pos.mpr hb]
  · intro hB
    have hhigh := (xi_bounds_on_levelSet hB hxi).2.1
    nlinarith [sq_nonneg (xi + omega - 1)]

/-- Branch positivity and ordering on `RegionI`, `RegionII`, and `RegionIII`. -/
theorem levelBranch_pos_and_order {omega b theta : ℝ} :
    (b < 0 → 0 < levelBranchPlus omega b theta) ∧
    (0 < b → omega + Real.cos theta ≤ -Real.sqrt b →
      0 < levelBranchMinus omega b theta ∧
      levelBranchMinus omega b theta ≤ levelBranchPlus omega b theta) ∧
    (0 < b → omega + Real.cos theta < -Real.sqrt b →
      levelBranchMinus omega b theta < levelBranchPlus omega b theta) := by
  set p : ℝ := omega + Real.cos theta
  refine ⟨fun hb ↦ ?_, fun hb hp ↦ ?_, fun hb hp ↦ ?_⟩
  · rw [levelBranchPlus_apply, neg_add_eq_sub]
    exact sub_pos.mpr (lt_of_le_of_lt (le_abs_self _) (abs_lt_sqrt_sq_sub _ hb))
  · have hsqrt_pos := Real.sqrt_pos.mpr hb; have hsq := disc_le_sq_of_le_neg hb hp
    have hdisc_lt : Real.sqrt (p ^ 2 - b) < -p :=
      (Real.sqrt_lt_sqrt (by linarith) (by linarith)).trans_eq (Real.sqrt_sq (by linarith))
    rw [levelBranchMinus_apply, levelBranchPlus_apply]
    exact ⟨by linarith, by linarith [Real.sqrt_nonneg (p ^ 2 - b)]⟩
  · have hsqrt_pos := Real.sqrt_pos.mpr hb
    have h1 : Real.sqrt b < -p := by linarith
    have h2 : Real.sqrt b ^ 2 < (-p) ^ 2 := by nlinarith
    rw [Real.sq_sqrt hb.le] at h2
    have hdisc_pos := Real.sqrt_pos.mpr (by linarith : 0 < p ^ 2 - b)
    rw [levelBranchMinus_apply, levelBranchPlus_apply]; linarith

private lemma regionII_arccos_bounds {b omega : ℝ} (hII : RegionII b omega) :
    0 < b ∧ -1 < -(omega + Real.sqrt b) ∧ -(omega + Real.sqrt b) < 1 ∧
      0 < Real.arccos (-(omega + Real.sqrt b)) ∧
      Real.arccos (-(omega + Real.sqrt b)) < Real.pi := by
  rw [regionII_iff, regionIIA_def, regionIIB_def] at hII
  have hb : 0 < b := by
    rcases hII with ⟨hb0, _⟩ | ⟨h1p, _⟩ | ⟨rfl, _⟩ <;>
      first | exact hb0 | exact lt_of_le_of_lt (sq_nonneg _) h1p |
        exact sq_pos_of_pos (by linarith)
  have hlt1m : Real.sqrt b < 1 - omega := by
    rcases hII with ⟨_, _, hw1, hbm, _⟩ | ⟨_, hbm, hw0⟩ | ⟨rfl, _, hw0⟩
    · exact (Real.sqrt_lt_sqrt hb.le hbm).trans_eq (Real.sqrt_sq (by linarith))
    · exact (Real.sqrt_lt_sqrt hb.le hbm).trans_eq (Real.sqrt_sq (by linarith))
    · rw [Real.sqrt_sq (by linarith)]; linarith
  have hgt_m1 : -(1 + omega) < Real.sqrt b := by
    rcases hII with ⟨_, hwm1, _, _, _⟩ | ⟨h1p, _, _⟩ | ⟨rfl, hwm1, _⟩
    · linarith [Real.sqrt_pos.mpr hb]
    · rcases le_total 0 (1 + omega) with h0 | h0
      · linarith [Real.sqrt_pos.mpr hb]
      · exact (sqrt_sq_of_nonpos h0).symm.trans_lt (Real.sqrt_lt_sqrt (sq_nonneg _) h1p)
    · rw [Real.sqrt_sq (by linarith)]; linarith
  exact ⟨hb, by linarith, by linarith,
    Real.arccos_pos.mpr (by linarith), Real.arccos_lt_pi.mpr (by linarith)⟩

private lemma levelCurve_zero_iff {omega theta xi : ℝ}
    (htheta : 0 ≤ theta ∧ theta < 2 * Real.pi) (hxi : 0 ≤ xi) :
    (omega < -1 →
      (levelFunction omega theta xi = 0 ↔ xi = 0 ∨ xi = -2 * (omega + Real.cos theta))) ∧
    (omega = -1 →
      (levelFunction (-1) theta xi = 0 ↔
        xi = 0 ∨ (0 < theta ∧ xi = 2 * (1 - Real.cos theta)))) ∧
    (-1 < omega ∧ omega < 1 →
      (levelFunction omega theta xi = 0 ↔
        xi = 0 ∨ (Real.arccos (-omega) < theta ∧
          theta < 2 * Real.pi - Real.arccos (-omega) ∧
          xi = -2 * (omega + Real.cos theta)))) ∧
    (1 ≤ omega → (levelFunction omega theta xi = 0 ↔ xi = 0)) := by
  have h0 := (levelCurve_nonneg_xi_iff omega 0 theta xi hxi).2.1 rfl
  refine ⟨fun hwm1 ↦ ?_, fun hwm1 ↦ ?_, fun hw ↦ ?_, fun hw1 ↦ ?_⟩
  · rw [h0]; simp [show omega + Real.cos theta < 0 by linarith [Real.cos_le_one theta]]
  · subst hwm1; rw [h0,
      show (-1 + Real.cos theta < 0 ↔ Real.cos theta < 1) from
        ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩,
      cos_lt_iff_of_mem_Ico htheta.1 htheta.2 (by norm_num) (by norm_num)]
    simp only [Real.arccos_one, sub_zero, and_iff_left htheta.2]
    rw [show -2 * (-1 + Real.cos theta) = 2 * (1 - Real.cos theta) by ring]
  · rw [h0, show (omega + Real.cos theta < 0 ↔ Real.cos theta < -omega) from
      ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩,
      cos_lt_iff_of_mem_Ico htheta.1 htheta.2 (by linarith) (by linarith)]
    simp [and_assoc]
  · rw [h0]; simp [show ¬ (omega + Real.cos theta < 0) by linarith [Real.neg_one_le_cos theta]]

/-- Complete classification of level-curve solutions
`(theta, xi) \in [0, 2\pi) \times [0, \infty)` across parameter regions `\mathrm{I}`,
`\mathrm{II}`, `\mathrm{III}`, `\mathrm{IV}` and their boundary curves `b = 0`,
`b = (1 + \omega)^2`, and `b = (1 - \omega)^2`. -/
theorem levelCurveSolutions_classification (omega b theta xi : ℝ)
    (htheta : 0 ≤ theta ∧ theta < 2 * Real.pi) (hxi : 0 ≤ xi) :
    (RegionI b omega →
      (levelFunction omega theta xi = b ↔ xi = levelBranchPlus omega b theta)) ∧
    (RegionII b omega →
      (levelFunction omega theta xi = b ↔
        (Real.arccos (-(omega + Real.sqrt b)) ≤ theta ∧
          theta ≤ 2 * Real.pi - Real.arccos (-(omega + Real.sqrt b))) ∧
        (xi = levelBranchPlus omega b theta ∨ xi = levelBranchMinus omega b theta))) ∧
    (RegionIII b omega →
      (levelFunction omega theta xi = b ↔
        xi = levelBranchPlus omega b theta ∨ xi = levelBranchMinus omega b theta)) ∧
    (RegionIV b omega → levelFunction omega theta xi ≠ b) ∧
    (b = 0 →
      (omega < -1 →
        (levelFunction omega theta xi = 0 ↔ xi = 0 ∨ xi = -2 * (omega + Real.cos theta))) ∧
      (omega = -1 →
        (levelFunction (-1) theta xi = 0 ↔
          xi = 0 ∨ (0 < theta ∧ xi = 2 * (1 - Real.cos theta)))) ∧
      (-1 < omega ∧ omega < 1 →
        (levelFunction omega theta xi = 0 ↔
          xi = 0 ∨ (Real.arccos (-omega) < theta ∧
            theta < 2 * Real.pi - Real.arccos (-omega) ∧
            xi = -2 * (omega + Real.cos theta)))) ∧
      (1 ≤ omega → (levelFunction omega theta xi = 0 ↔ xi = 0))) ∧
    (omega < -1 → b = (1 + omega) ^ 2 →
      (levelFunction omega theta xi = (1 + omega) ^ 2 ↔
        (theta = 0 ∧ xi = -(1 + omega)) ∨
        (0 < theta ∧
          (xi = levelBranchPlus omega ((1 + omega) ^ 2) theta ∨
            xi = levelBranchMinus omega ((1 + omega) ^ 2) theta)))) ∧
    (omega ≤ 1 → b = (1 - omega) ^ 2 →
      (levelFunction omega theta xi = (1 - omega) ^ 2 ↔
        (theta, xi) = eqPointPMinus omega ∨ (omega = 1 ∧ xi = 0))) := by
  refine ⟨fun hI ↦ ?_, fun hII ↦ ?_, fun hIII ↦ ?_, fun hIV ↦ ?_,
    fun hb0 ↦ by subst hb0; exact levelCurve_zero_iff htheta hxi,
    fun hwm1 hb1p ↦ ?_, fun hw1 hb1m ↦ ?_⟩
  · exact (levelCurve_nonneg_xi_iff omega b theta xi hxi).1 ((regionI_def b omega).mp hI)
  · rcases regionII_arccos_bounds hII with ⟨hb, hc1, hc2, _⟩
    rw [(levelCurve_nonneg_xi_iff omega b theta xi hxi).2.2 hb,
      show (omega + Real.cos theta ≤ -Real.sqrt b ↔
        Real.cos theta ≤ -(omega + Real.sqrt b)) from
        ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩,
      cos_le_iff_of_mem_Ico htheta.1 htheta.2 hc1.le hc2.le]
  · rw [regionIII_def] at hIII; rcases hIII with ⟨hb, hbm, hwm1⟩
    rw [(levelCurve_nonneg_xi_iff omega b theta xi hxi).2.2 hb]
    have hsqrt := (Real.sqrt_lt_sqrt hb.le hbm).trans_eq (sqrt_sq_of_nonpos (by linarith))
    exact and_iff_right (by linarith [Real.cos_le_one theta])
  · exact no_levelCurve_in_regionIV hIV theta xi hxi
  · subst hb1p
    rw [(levelCurve_nonneg_xi_iff omega ((1 + omega) ^ 2) theta xi hxi).2.2
        (sq_pos_of_ne_zero (by linarith)), sqrt_sq_of_nonpos (by linarith)]
    have hp : omega + Real.cos theta ≤ -(-(1 + omega)) := by linarith [Real.cos_le_one theta]
    simp only [hp, true_and]
    rcases eq_or_lt_of_le htheta.1 with rfl | htpos
    · simp only [lt_irrefl, false_and, or_false, true_and, levelBranchPlus_apply,
        levelBranchMinus_apply, Real.cos_zero,
        show (omega + 1) ^ 2 - (1 + omega) ^ 2 = 0 by ring, Real.sqrt_zero]
      exact ⟨fun h ↦ h.elim (fun h ↦ by linarith) (fun h ↦ by linarith),
        fun h ↦ Or.inl (by linarith)⟩
    · simp [htpos, htpos.ne']
  · subst hb1m
    rcases eq_or_lt_of_le hw1 with rfl | hwlt
    · rw [sub_self, zero_pow two_ne_zero, (levelCurve_nonneg_xi_iff 1 0 theta xi hxi).2.1 rfl]
      simp only [show ¬ (1 + Real.cos theta < 0) by linarith [Real.neg_one_le_cos theta],
        false_and, or_false]
      refine ⟨fun h ↦ Or.inr ⟨trivial, h⟩, fun h ↦ h.elim (fun hp ↦ ?_) And.right⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hp; norm_num
    · rw [(levelCurve_nonneg_xi_iff omega ((1 - omega) ^ 2) theta xi hxi).2.2
          (sq_pos_of_pos (by linarith)), Real.sqrt_sq (by linarith)]
      have hiff : omega + Real.cos theta ≤ -(1 - omega) ↔ theta = Real.pi := by
        rw [show (omega + Real.cos theta ≤ -(1 - omega) ↔ Real.cos theta ≤ -1) from
          ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩,
          cos_le_iff_of_mem_Ico htheta.1 htheta.2 (by norm_num) (by norm_num)]
        simp only [Real.arccos_neg_one, show 2 * Real.pi - Real.pi = Real.pi by ring]
        exact ⟨fun ⟨a, b⟩ ↦ le_antisymm b a, fun h ↦ ⟨h.ge, h.le⟩⟩
      rw [hiff]; simp only [hwlt.ne, false_and, or_false]
      refine ⟨?_, fun hp ↦ ?_⟩
      · rintro ⟨rfl, hbr⟩
        simp only [levelBranchPlus_apply, levelBranchMinus_apply, Real.cos_pi,
          show (omega + -1) ^ 2 - (1 - omega) ^ 2 = 0 by ring, Real.sqrt_zero] at hbr
        rcases hbr with h | h <;> exact Prod.ext rfl (by simp; linarith)
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hp; refine ⟨rfl, Or.inl ?_⟩
        simp [show (omega + -1) ^ 2 - (1 - omega) ^ 2 = 0 by ring]; ring

/-- Explicit turning-point solutions on every periodic family in `RegionI`, `RegionII`, and
`RegionIII`. -/
theorem exists_turningPoints_on_periodic_orbits (omega b : ℝ) :
    (RegionI b omega →
      levelFunction omega 0 (levelBranchPlus omega b 0) = b ∧
      0 < levelBranchPlus omega b 0 ∧
      levelFunction omega Real.pi (levelBranchPlus omega b Real.pi) = b ∧
      0 < levelBranchPlus omega b Real.pi) ∧
    (RegionII b omega →
      let theta0 := Real.arccos (-(omega + Real.sqrt b))
      0 < theta0 ∧ theta0 < Real.pi ∧
      levelFunction omega theta0 (Real.sqrt b) = b ∧
      levelFunction omega (2 * Real.pi - theta0) (Real.sqrt b) = b ∧
      0 < Real.sqrt b ∧
      omega + Real.sqrt b + Real.cos theta0 = 0 ∧
      levelFunction omega Real.pi (levelBranchPlus omega b Real.pi) = b ∧
      levelFunction omega Real.pi (levelBranchMinus omega b Real.pi) = b) ∧
    (RegionIII b omega →
      levelFunction omega 0 (levelBranchPlus omega b 0) = b ∧
      levelFunction omega 0 (levelBranchMinus omega b 0) = b ∧
      levelFunction omega Real.pi (levelBranchPlus omega b Real.pi) = b ∧
      levelFunction omega Real.pi (levelBranchMinus omega b Real.pi) = b ∧
      0 < levelBranchMinus omega b 0 ∧
      levelBranchMinus omega b 0 < levelBranchPlus omega b 0) := by
  refine ⟨fun hI ↦ ?_, fun hII ↦ ?_, fun hIII ↦ ?_⟩
  · have hb : b < 0 := (regionI_def b omega).mp hI
    exact ⟨(levelFunction_eq_iff_branches (by nlinarith [sq_nonneg (omega + Real.cos 0)])).mpr
        (Or.inl rfl), levelBranch_pos_and_order.1 hb,
      (levelFunction_eq_iff_branches (by nlinarith [sq_nonneg (omega + Real.cos Real.pi)])).mpr
        (Or.inl rfl), levelBranch_pos_and_order.1 hb⟩
  · rcases regionII_arccos_bounds hII with ⟨hb, hc1, hc2, ht0, htpi⟩
    set theta0 := Real.arccos (-(omega + Real.sqrt b))
    have hcos : Real.cos theta0 = -(omega + Real.sqrt b) := Real.cos_arccos hc1.le hc2.le
    have hsq : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb.le
    have hdisc_pi := disc_le_sq_of_le_neg hb
      (show omega + Real.cos Real.pi ≤ -Real.sqrt b by rw [Real.cos_pi]; linarith)
    refine ⟨ht0, htpi,
      (levelFunction_eq_iff_quadratic omega theta0 (Real.sqrt b) b).mpr
        (by rw [hcos]; linarith),
      (levelFunction_eq_iff_quadratic omega (2 * Real.pi - theta0) (Real.sqrt b) b).mpr
        (by rw [Real.cos_two_pi_sub, hcos]; linarith),
      Real.sqrt_pos.mpr hb, by linarith,
      (levelFunction_eq_iff_branches hdisc_pi).mpr (Or.inl rfl),
      (levelFunction_eq_iff_branches hdisc_pi).mpr (Or.inr rfl)⟩
  · rw [regionIII_def] at hIII; rcases hIII with ⟨hb, hbm, hwm1⟩
    have hsqrt := (Real.sqrt_lt_sqrt hb.le hbm).trans_eq (sqrt_sq_of_nonpos (by linarith))
    have hp0 : omega + Real.cos 0 < -Real.sqrt b := by rw [Real.cos_zero]; linarith
    have hdisc0 := disc_le_sq_of_le_neg hb hp0.le
    have hdisc_pi := disc_le_sq_of_le_neg hb
      (show omega + Real.cos Real.pi ≤ -Real.sqrt b by rw [Real.cos_pi]; linarith)
    exact ⟨(levelFunction_eq_iff_branches hdisc0).mpr (Or.inl rfl),
      (levelFunction_eq_iff_branches hdisc0).mpr (Or.inr rfl),
      (levelFunction_eq_iff_branches hdisc_pi).mpr (Or.inl rfl),
      (levelFunction_eq_iff_branches hdisc_pi).mpr (Or.inr rfl),
      (levelBranch_pos_and_order.2.1 hb hp0.le).1,
      levelBranch_pos_and_order.2.2 hb hp0⟩

end Papers.arxiv_2409_02755

end
