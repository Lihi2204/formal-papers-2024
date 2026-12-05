module

/- Source paper attribution (adapted work):
Title: A novel splitting strategy to accelerate solving generalized eigenvalue problem from
  Kohn--Sham density functional theory
Authors: Yang Kuang, Guanghui Hu
Source: arXiv:2411.04661 (2024-11-07), https://arxiv.org/abs/2411.04661v1
Copyright: Copyright (c) 2024 Yang Kuang, Guanghui Hu
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2411_04661.Defs
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Hydrogen Radial Benchmark Orbitals and Core--Valence Orbital Splitting

This module formalizes the analytical benchmark calculations and molecular orbital splitting
structures of Section 3.1 (`subsec:split`, `tab:split-mole`) of Yang Kuang and Guanghui Hu
(`arXiv:2411.04661v1`):

1. **Second derivatives and radial hydrogen eigenvalue ODE** (`radialHydrogenResidual`): explicit
   second derivatives of `radialHydrogen1s`, `radialHydrogen2sPaper`, `radialHydrogen2sNorm`, and
   `radialHydrogen2p`, together with exact verification that they satisfy the radial Kohn--Sham /
   Schrödinger eigenvalue equation
   $-\frac{1}{2} u''(r) + \left(\frac{\ell(\ell+1)}{2r^2} - \frac{1}{r}\right) u(r)
   = \varepsilon u(r)$
   for $(n,\ell,\varepsilon) \in \{(1,0,-1/2), (2,0,-1/8), (2,1,-1/8)\}$ on $(0, \infty)$.
2. **Exact $L^2(0,\infty)$ norms, erratum proof, and orthogonality**: evaluation of
   $\int_0^\infty u(r)^2\,\mathrm{d}r$ and $\int_0^\infty \psi_{1s}(r)\psi_{2s}(r)\,\mathrm{d}r$
   via the Euler Gamma integral (`Real.integral_rpow_mul_exp_neg_mul_Ioi`), showing that
   $\int_0^\infty \psi_{1s}^2 = \int_0^\infty \psi_{2s,\mathrm{norm}}^2
   = \int_0^\infty \psi_{2p}^2 = 1$
   and $\int_0^\infty \psi_{1s}\psi_{2s,\mathrm{norm}} = 0$, whereas the printed formula
   `radialHydrogen2sPaper` has squared $L^2(0,\infty)$ norm $1/2 \neq 1$.
3. **Near-origin regularity hierarchy and core--valence splitting** (`CoreValenceSplit`): strict
   ordering $|\psi_{2p}'(0)| < |\psi_{2s,\mathrm{norm}}'(0)| < |\psi_{1s}'(0)|$ motivating separate
   meshes for core and valence states, additive orbital-count and electron-density decomposition
   for core--valence partitions, and concrete splitting instances for $\mathrm{LiH}$,
   $\mathrm{BeH}_2$, $\mathrm{H}_2\mathrm{O}$, and $\mathrm{C}_6\mathrm{H}_6$ (`tab:split-mole`).

## Main declarations

* `radialHydrogenResidual`, `radialHydrogenResidual_def`, `radialHydrogenResidual_apply`,
  `radialHydrogenResidual_zero`, `radialHydrogenResidual_smul`, `radialHydrogenResidual_add`.
* `deriv2_radialHydrogen1s`, `deriv2_radialHydrogen2sPaper`, `deriv2_radialHydrogen2sNorm`,
  `deriv2_radialHydrogen2p`.
* `radialHydrogenResidual_1s`, `radialHydrogenResidual_2sPaper`,
  `radialHydrogenResidual_2sNorm`, `radialHydrogenResidual_2p`.
* `integral_radialHydrogen1s_sq`, `integral_radialHydrogen2sPaper_sq`,
  `integral_radialHydrogen2sPaper_sq_ne_one`, `integral_radialHydrogen2sNorm_sq`,
  `integral_radialHydrogen2p_sq`, `integral_radialHydrogen1s_mul_2sPaper`,
  `integral_radialHydrogen1s_mul_2sNorm`.
* `abs_deriv_radialHydrogen2p_zero_lt_2sNorm`, `abs_deriv_radialHydrogen2sNorm_zero_lt_1s`,
  `abs_deriv_radialHydrogen_zero_chain`.
* `CoreValenceSplit`, `CoreValenceSplit.p_eq_add`, `CoreValenceSplit.two_mul_p₁_eq`,
  `CoreValenceSplit.electronDensity_eq_add`, `lihCoreValenceSplit`, `beh2CoreValenceSplit`,
  `h2oCoreValenceSplit`, `c6h6CoreValenceSplit`.

## Source correspondence

* Section 3.1 (`subsec:split`, hydrogen eigenvalue equation and radial orbitals):
  `radialHydrogenResidual`, `deriv2_radialHydrogen1s`, `deriv2_radialHydrogen2sPaper`,
  `deriv2_radialHydrogen2sNorm`, `deriv2_radialHydrogen2p`, `radialHydrogenResidual_1s`,
  `radialHydrogenResidual_2sPaper`, `radialHydrogenResidual_2sNorm`, `radialHydrogenResidual_2p`,
  `integral_radialHydrogen1s_sq`, `integral_radialHydrogen2sNorm_sq`,
  `integral_radialHydrogen2p_sq`, `integral_radialHydrogen1s_mul_2sNorm`,
  `abs_deriv_radialHydrogen2p_zero_lt_2sNorm`, `abs_deriv_radialHydrogen2sNorm_zero_lt_1s`.
* Section 3.1 (`subsec:split`, `tab:split-mole`, molecular core--valence splitting):
  `CoreValenceSplit`, `CoreValenceSplit.p_eq_add`, `CoreValenceSplit.electronDensity_eq_add`,
  `lihCoreValenceSplit`, `beh2CoreValenceSplit`, `h2oCoreValenceSplit`, `c6h6CoreValenceSplit`.

## Formalization Notes

* In Section 3.1 (`subsec:split`) of `arXiv:2411.04661v1`, the displayed hydrogen $2s$ reduced
  radial wavefunction $\psi_{2s}(r) = \frac{r}{2} e^{-r/2}(1 - \frac{1}{2}r)$ carries prefactor
  $1/2$ instead of $1/\sqrt{2}$. Theorems `integral_radialHydrogen2sPaper_sq` and
  `integral_radialHydrogen2sPaper_sq_ne_one` prove
  $\int_0^\infty \psi_{2s}(r)^2\,\mathrm{d}r = 1/2$,
  while `integral_radialHydrogen2sNorm_sq` proves unit normalization for `radialHydrogen2sNorm`.
-/

public section
noncomputable section

namespace Papers.arxiv_2411_04661

open Filter MeasureTheory Set Topology

/-! ### 1. Radial Hydrogen Eigenvalue Differential Operator -/

/-- Residual of the 1D radial hydrogen eigenvalue equation with angular momentum quantum number `ℓ`
and energy eigenvalue `ε`:
$$-\frac{1}{2} u''(r) + \left(\frac{\ell(\ell+1)}{2r^2} - \frac{1}{r}\right) u(r)
  - \varepsilon u(r).$$ -/
@[expose] def radialHydrogenResidual (ℓ : ℕ) (ε : ℝ) (u : ℝ → ℝ) (r : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * deriv (deriv u) r +
    (((ℓ * (ℓ + 1) : ℕ) : ℝ) / (2 * r ^ 2) - 1 / r) * u r - ε * u r

/-- Function-level unfolding equation for `radialHydrogenResidual`. -/
theorem radialHydrogenResidual_def (ℓ : ℕ) (ε : ℝ) (u : ℝ → ℝ) :
    radialHydrogenResidual ℓ ε u = fun r ↦
      -(1 / 2 : ℝ) * deriv (deriv u) r +
        (((ℓ * (ℓ + 1) : ℕ) : ℝ) / (2 * r ^ 2) - 1 / r) * u r - ε * u r :=
  rfl

@[simp, grind =]
theorem radialHydrogenResidual_apply (ℓ : ℕ) (ε : ℝ) (u : ℝ → ℝ) (r : ℝ) :
    radialHydrogenResidual ℓ ε u r =
      -(1 / 2 : ℝ) * deriv (deriv u) r +
        (((ℓ * (ℓ + 1) : ℕ) : ℝ) / (2 * r ^ 2) - 1 / r) * u r - ε * u r :=
  rfl

/-- Evaluating `radialHydrogenResidual` on the zero function gives `0`. -/
theorem radialHydrogenResidual_zero (ℓ : ℕ) (ε : ℝ) (r : ℝ) :
    radialHydrogenResidual ℓ ε 0 r = 0 := by
  simp [radialHydrogenResidual_apply]

/-- Scalar homogeneity of `radialHydrogenResidual` at `r` when `u` is twice differentiable at `r`.
-/
theorem radialHydrogenResidual_smul (ℓ : ℕ) (ε c : ℝ) {u : ℝ → ℝ} {r : ℝ}
    (hu : Differentiable ℝ u) (hdu : DifferentiableAt ℝ (deriv u) r) :
    radialHydrogenResidual ℓ ε (c • u) r = c * radialHydrogenResidual ℓ ε u r := by
  have hd : deriv (c • u) = c • deriv u := funext fun x ↦ deriv_const_smul c (hu x)
  rw [radialHydrogenResidual_apply, radialHydrogenResidual_apply, hd,
    deriv_const_smul c hdu, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

/-- Additivity of `radialHydrogenResidual` at `r` for twice differentiable functions `u` and `v`.
-/
theorem radialHydrogenResidual_add (ℓ : ℕ) (ε : ℝ) {u v : ℝ → ℝ} {r : ℝ}
    (hu : Differentiable ℝ u) (hv : Differentiable ℝ v)
    (hdu : DifferentiableAt ℝ (deriv u) r) (hdv : DifferentiableAt ℝ (deriv v) r) :
    radialHydrogenResidual ℓ ε (u + v) r =
      radialHydrogenResidual ℓ ε u r + radialHydrogenResidual ℓ ε v r := by
  have hd : deriv (u + v) = deriv u + deriv v := funext fun x ↦ deriv_add (hu x) (hv x)
  simp only [radialHydrogenResidual_apply, hd, deriv_add hdu hdv, Pi.add_apply]
  ring

/-! ### 2. Second Derivatives and Exact Eigenfunction Verification -/

private theorem hasDerivAt_exp_neg_half (r : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.exp (-x / 2)) (-(1 / 2 : ℝ) * Real.exp (-r / 2)) r := by
  refine (((hasDerivAt_id r).neg.div_const 2).exp).congr_deriv ?_
  dsimp only [id_eq, Pi.neg_apply]
  ring

/-- Explicit second derivative of `radialHydrogen1s`:
$\psi_{1s}''(r) = 2(r - 2)e^{-r}$. -/
theorem deriv2_radialHydrogen1s (r : ℝ) :
    deriv (deriv radialHydrogen1s) r = 2 * (r - 2) * Real.exp (-r) := by
  have hd : HasDerivAt (deriv radialHydrogen1s) (2 * (r - 2) * Real.exp (-r)) r := by
    rw [show deriv radialHydrogen1s = fun x ↦ (2 * (1 - x)) * Real.exp (-x) from
      funext deriv_radialHydrogen1s]
    have hlin : HasDerivAt (fun x : ℝ ↦ 2 * (1 - x)) (-2) r := by
      refine (((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id r)).const_mul 2).congr_deriv ?_
      ring
    refine (hlin.mul (hasDerivAt_id r).neg.exp).congr_deriv ?_
    dsimp only [id_eq, Pi.neg_apply]
    ring
  exact hd.deriv

/-- Explicit second derivative of `radialHydrogen2sPaper`:
$\psi_{2s}''(r) = \frac{-r^2 + 10r - 16}{16} e^{-r/2}$. -/
theorem deriv2_radialHydrogen2sPaper (r : ℝ) :
    deriv (deriv radialHydrogen2sPaper) r = ((-r ^ 2 + 10 * r - 16) / 16) * Real.exp (-r / 2) := by
  have hd : HasDerivAt (deriv radialHydrogen2sPaper)
      (((-r ^ 2 + 10 * r - 16) / 16) * Real.exp (-r / 2)) r := by
    rw [show deriv radialHydrogen2sPaper =
      fun x ↦ ((x ^ 2 - 6 * x + 4) / 8) * Real.exp (-x / 2) from
      funext deriv_radialHydrogen2sPaper]
    have hpoly : HasDerivAt (fun x : ℝ ↦ (x ^ 2 - 6 * x + 4) / 8) ((2 * r - 6) / 8) r := by
      refine (((((hasDerivAt_pow 2 r).sub ((hasDerivAt_id r).const_mul 6)).add
        (hasDerivAt_const r (4 : ℝ)))).div_const 8).congr_deriv ?_
      ring
    exact (hpoly.mul (hasDerivAt_exp_neg_half r)).congr_deriv (by ring)
  exact hd.deriv

/-- Explicit second derivative of `radialHydrogen2sNorm`:
$\psi_{2s,\mathrm{norm}}''(r) = \frac{-r^2 + 10r - 16}{8\sqrt{2}} e^{-r/2}$. -/
theorem deriv2_radialHydrogen2sNorm (r : ℝ) :
    deriv (deriv radialHydrogen2sNorm) r =
      ((-r ^ 2 + 10 * r - 16) / (8 * Real.sqrt 2)) * Real.exp (-r / 2) := by
  have hd : HasDerivAt (deriv radialHydrogen2sNorm)
      (((-r ^ 2 + 10 * r - 16) / (8 * Real.sqrt 2)) * Real.exp (-r / 2)) r := by
    rw [show deriv radialHydrogen2sNorm =
      fun x ↦ ((x ^ 2 - 6 * x + 4) / (4 * Real.sqrt 2)) * Real.exp (-x / 2) from
      funext deriv_radialHydrogen2sNorm]
    have hpoly : HasDerivAt (fun x : ℝ ↦ (x ^ 2 - 6 * x + 4) / (4 * Real.sqrt 2))
        ((2 * r - 6) / (4 * Real.sqrt 2)) r := by
      refine (((((hasDerivAt_pow 2 r).sub ((hasDerivAt_id r).const_mul 6)).add
        (hasDerivAt_const r (4 : ℝ)))).div_const (4 * Real.sqrt 2)).congr_deriv ?_
      ring
    refine (hpoly.mul (hasDerivAt_exp_neg_half r)).congr_deriv ?_
    have h2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
    field_simp [h2]
    ring
  exact hd.deriv

/-- Explicit second derivative of `radialHydrogen2p`:
$\psi_{2p}''(r) = \frac{r^2 - 8r + 8}{8\sqrt{6}} e^{-r/2}$. -/
theorem deriv2_radialHydrogen2p (r : ℝ) :
    deriv (deriv radialHydrogen2p) r =
      ((r ^ 2 - 8 * r + 8) / (8 * Real.sqrt 6)) * Real.exp (-r / 2) := by
  have hd : HasDerivAt (deriv radialHydrogen2p)
      (((r ^ 2 - 8 * r + 8) / (8 * Real.sqrt 6)) * Real.exp (-r / 2)) r := by
    rw [show deriv radialHydrogen2p =
      fun x ↦ (x * (4 - x) / (4 * Real.sqrt 6)) * Real.exp (-x / 2) from
      funext deriv_radialHydrogen2p]
    have hpoly : HasDerivAt (fun x : ℝ ↦ x * (4 - x) / (4 * Real.sqrt 6))
        ((4 - 2 * r) / (4 * Real.sqrt 6)) r := by
      refine (((hasDerivAt_id r).mul ((hasDerivAt_const r (4 : ℝ)).sub (hasDerivAt_id r))).div_const
        (4 * Real.sqrt 6)).congr_deriv ?_
      dsimp only [id_eq, Pi.sub_apply]
      ring
    refine (hpoly.mul (hasDerivAt_exp_neg_half r)).congr_deriv ?_
    have h6 : Real.sqrt 6 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    field_simp [h6]
    ring
  exact hd.deriv

/-- `radialHydrogen1s` solves the radial hydrogen equation with $\ell = 0$ and ground-state energy
$\varepsilon_{1s} = -1/2$ for all $r > 0$. -/
theorem radialHydrogenResidual_1s {r : ℝ} (hr : 0 < r) :
    radialHydrogenResidual 0 (-1 / 2) radialHydrogen1s r = 0 := by
  rw [radialHydrogenResidual_apply, deriv2_radialHydrogen1s, radialHydrogen1s_def]
  have hr0 : r ≠ 0 := hr.ne'
  field_simp [hr0]
  ring

/-- `radialHydrogen2sPaper` solves the radial hydrogen equation with $\ell = 0$ and energy
$\varepsilon_{2s} = -1/8$ for all $r > 0$. -/
theorem radialHydrogenResidual_2sPaper {r : ℝ} (hr : 0 < r) :
    radialHydrogenResidual 0 (-1 / 8) radialHydrogen2sPaper r = 0 := by
  rw [radialHydrogenResidual_apply, deriv2_radialHydrogen2sPaper, radialHydrogen2sPaper_def]
  have hr0 : r ≠ 0 := hr.ne'
  field_simp [hr0]
  ring

/-- `radialHydrogen2sNorm` solves the radial hydrogen equation with $\ell = 0$ and energy
$\varepsilon_{2s} = -1/8$ for all $r > 0$. -/
theorem radialHydrogenResidual_2sNorm {r : ℝ} (hr : 0 < r) :
    radialHydrogenResidual 0 (-1 / 8) radialHydrogen2sNorm r = 0 := by
  rw [radialHydrogenResidual_apply, deriv2_radialHydrogen2sNorm, radialHydrogen2sNorm_def]
  have hr0 : r ≠ 0 := hr.ne'
  have h2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
  field_simp [hr0, h2]
  ring

/-- `radialHydrogen2p` solves the radial hydrogen equation with $\ell = 1$ and energy
$\varepsilon_{2p} = -1/8$ for all $r > 0$. -/
theorem radialHydrogenResidual_2p {r : ℝ} (hr : 0 < r) :
    radialHydrogenResidual 1 (-1 / 8) radialHydrogen2p r = 0 := by
  rw [radialHydrogenResidual_apply, deriv2_radialHydrogen2p, radialHydrogen2p_def]
  have hr0 : r ≠ 0 := hr.ne'
  have h6 : Real.sqrt 6 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  field_simp [hr0, h6]
  ring

/-! ### 3. Exact $L^2(0,\infty)$ Norms, Erratum Proof, and Orthogonality -/

private theorem integrableOn_pow_mul_exp_neg_mul_Ioi (n : ℕ) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun r : ℝ ↦ r ^ n * Real.exp (-(c * r))) (Set.Ioi 0) := by
  have hc2 : 0 < c / 2 := half_pos hc
  refine integrable_of_isBigO_exp_neg hc2 (by fun_prop) ?_
  have htend : Tendsto (fun r : ℝ ↦ r ^ n * Real.exp (-(c / 2) * r)) atTop (𝓝 0) := by
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp
      (tendsto_id.const_mul_atTop hc2)
    have h2 : (fun r : ℝ ↦ r ^ n * Real.exp (-(c / 2) * r)) =
        fun r : ℝ ↦ (2 / c) ^ n * (((c / 2) * r) ^ n * Real.exp (-((c / 2) * r))) := by
      ext r
      have hc0 : c ≠ 0 := hc.ne'
      rw [← mul_assoc, ← mul_pow]
      congr 2
      · field_simp [hc0]
      · ring
    rw [h2]
    simpa using h1.const_mul ((2 / c) ^ n)
  have hprod : (fun r : ℝ ↦ r ^ n * Real.exp (-(c * r))) =
      fun r : ℝ ↦ (r ^ n * Real.exp (-(c / 2) * r)) * Real.exp (-(c / 2) * r) := by
    ext r
    rw [mul_assoc, ← Real.exp_add]
    ring_nf
  rw [hprod]
  simpa using (htend.isBigO_one ℝ).mul
    (Asymptotics.isBigO_refl (fun r : ℝ ↦ Real.exp (-(c / 2) * r)) atTop)

private theorem integral_pow_mul_exp_neg_mul_Ioi (n : ℕ) {c : ℝ} (hc : 0 < c) :
    ∫ r in Set.Ioi (0 : ℝ), r ^ n * Real.exp (-(c * r)) = (n.factorial : ℝ) / c ^ (n + 1) := by
  have h1 := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (n : ℝ) + 1) (r := c) (by positivity) hc
  rw [add_sub_cancel_right, Real.Gamma_nat_eq_factorial] at h1
  have hcongr : (∫ r in Set.Ioi (0 : ℝ), r ^ n * Real.exp (-(c * r))) =
      ∫ r in Set.Ioi (0 : ℝ), r ^ (n : ℝ) * Real.exp (-(c * r)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    rw [Real.rpow_natCast]
  rw [hcongr, h1, ← Nat.cast_add_one, Real.rpow_natCast, one_div, inv_pow, div_eq_inv_mul]

/-- The $1s$ radial orbital has unit $L^2(0,\infty)$ norm:
$\int_0^\infty \psi_{1s}(r)^2\,\mathrm{d}r = 1$. -/
theorem integral_radialHydrogen1s_sq :
    ∫ r in Set.Ioi (0 : ℝ), (radialHydrogen1s r) ^ 2 = 1 := by
  have hfn : (fun r : ℝ ↦ (radialHydrogen1s r) ^ 2) =
      fun r : ℝ ↦ 4 * (r ^ 2 * Real.exp (-(2 * r))) := by
    ext r
    rw [radialHydrogen1s_def]
    calc
      (2 * r * Real.exp (-r)) ^ 2 = 4 * r ^ 2 * (Real.exp (-r) * Real.exp (-r)) := by ring
      _ = 4 * (r ^ 2 * Real.exp (-(2 * r))) := by rw [← Real.exp_add]; ring_nf
  rw [hfn, integral_const_mul, integral_pow_mul_exp_neg_mul_Ioi 2 zero_lt_two]
  norm_num [Nat.factorial]

/-- The literal printed formula `radialHydrogen2sPaper` from Section 3.1 (`subsec:split`) has
squared $L^2(0,\infty)$ norm $1/2$ rather than $1$. -/
theorem integral_radialHydrogen2sPaper_sq :
    ∫ r in Set.Ioi (0 : ℝ), (radialHydrogen2sPaper r) ^ 2 = 1 / 2 := by
  let f2 : ℝ → ℝ := fun r ↦ (1 / 4 : ℝ) * (r ^ 2 * Real.exp (-(1 * r)))
  let f3 : ℝ → ℝ := fun r ↦ (1 / 4 : ℝ) * (r ^ 3 * Real.exp (-(1 * r)))
  let f4 : ℝ → ℝ := fun r ↦ (1 / 16 : ℝ) * (r ^ 4 * Real.exp (-(1 * r)))
  have hfn : (fun r : ℝ ↦ (radialHydrogen2sPaper r) ^ 2) = fun r : ℝ ↦ (f2 r - f3 r) + f4 r := by
    ext r
    simp only [f2, f3, f4]
    rw [radialHydrogen2sPaper_def]
    calc
      ((r / 2) * Real.exp (-r / 2) * (1 - r / 2)) ^ 2 =
          ((1 / 4 : ℝ) * r ^ 2 - (1 / 4 : ℝ) * r ^ 3 + (1 / 16 : ℝ) * r ^ 4) *
            (Real.exp (-r / 2) * Real.exp (-r / 2)) := by ring
      _ = ((1 / 4 : ℝ) * (r ^ 2 * Real.exp (-(1 * r))) -
            (1 / 4 : ℝ) * (r ^ 3 * Real.exp (-(1 * r)))) +
            (1 / 16 : ℝ) * (r ^ 4 * Real.exp (-(1 * r))) := by
          rw [← Real.exp_add]
          ring_nf
  have h2 : IntegrableOn f2 (Set.Ioi 0) :=
    (integrableOn_pow_mul_exp_neg_mul_Ioi 2 zero_lt_one).const_mul _
  have h3 : IntegrableOn f3 (Set.Ioi 0) :=
    (integrableOn_pow_mul_exp_neg_mul_Ioi 3 zero_lt_one).const_mul _
  have h4 : IntegrableOn f4 (Set.Ioi 0) :=
    (integrableOn_pow_mul_exp_neg_mul_Ioi 4 zero_lt_one).const_mul _
  rw [hfn, integral_add (f := fun r ↦ f2 r - f3 r) (g := f4) (h2.sub h3) h4,
    integral_sub (f := f2) (g := f3) h2 h3]
  simp only [f2, f3, f4, integral_const_mul,
    integral_pow_mul_exp_neg_mul_Ioi 2 zero_lt_one,
    integral_pow_mul_exp_neg_mul_Ioi 3 zero_lt_one,
    integral_pow_mul_exp_neg_mul_Ioi 4 zero_lt_one]
  norm_num [Nat.factorial]

/-- Disproof of unit $L^2(0,\infty)$ normalization for the literal printed expression
`radialHydrogen2sPaper` in Section 3.1 (`subsec:split`). -/
theorem integral_radialHydrogen2sPaper_sq_ne_one :
    ∫ r in Set.Ioi (0 : ℝ), (radialHydrogen2sPaper r) ^ 2 ≠ 1 := by
  rw [integral_radialHydrogen2sPaper_sq]
  norm_num

/-- The normalized $2s$ radial orbital `radialHydrogen2sNorm` has unit $L^2(0,\infty)$ norm:
$\int_0^\infty \psi_{2s,\mathrm{norm}}(r)^2\,\mathrm{d}r = 1$. -/
theorem integral_radialHydrogen2sNorm_sq :
    ∫ r in Set.Ioi (0 : ℝ), (radialHydrogen2sNorm r) ^ 2 = 1 := by
  have hfn : (fun r : ℝ ↦ (radialHydrogen2sNorm r) ^ 2) =
      fun r : ℝ ↦ 2 * (radialHydrogen2sPaper r) ^ 2 := by
    ext r
    rw [radialHydrogen2sNorm_eq_sqrt_two_mul, mul_pow, Real.sq_sqrt zero_le_two]
  rw [hfn, integral_const_mul, integral_radialHydrogen2sPaper_sq]
  norm_num

/-- The $2p$ radial orbital has unit $L^2(0,\infty)$ norm:
$\int_0^\infty \psi_{2p}(r)^2\,\mathrm{d}r = 1$. -/
theorem integral_radialHydrogen2p_sq :
    ∫ r in Set.Ioi (0 : ℝ), (radialHydrogen2p r) ^ 2 = 1 := by
  have hfn : (fun r : ℝ ↦ (radialHydrogen2p r) ^ 2) =
      fun r : ℝ ↦ (1 / 24 : ℝ) * (r ^ 4 * Real.exp (-(1 * r))) := by
    ext r
    rw [radialHydrogen2p_def]
    have hsq : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    calc
      ((r ^ 2 / (2 * Real.sqrt 6)) * Real.exp (-r / 2)) ^ 2 =
          (r ^ 4 / (4 * Real.sqrt 6 ^ 2)) * (Real.exp (-r / 2) * Real.exp (-r / 2)) := by ring
      _ = (1 / 24 : ℝ) * (r ^ 4 * Real.exp (-(1 * r))) := by
          rw [hsq, ← Real.exp_add]
          ring_nf
  rw [hfn, integral_const_mul, integral_pow_mul_exp_neg_mul_Ioi 4 zero_lt_one]
  norm_num [Nat.factorial]

/-- $L^2(0,\infty)$ orthogonality of `radialHydrogen1s` and `radialHydrogen2sPaper`. -/
theorem integral_radialHydrogen1s_mul_2sPaper :
    ∫ r in Set.Ioi (0 : ℝ), radialHydrogen1s r * radialHydrogen2sPaper r = 0 := by
  have hc : (0 : ℝ) < 3 / 2 := by norm_num
  let g2 : ℝ → ℝ := fun r ↦ r ^ 2 * Real.exp (-((3 / 2 : ℝ) * r))
  let g3 : ℝ → ℝ := fun r ↦ (1 / 2 : ℝ) * (r ^ 3 * Real.exp (-((3 / 2 : ℝ) * r)))
  have hfn : (fun r : ℝ ↦ radialHydrogen1s r * radialHydrogen2sPaper r) =
      fun r : ℝ ↦ g2 r - g3 r := by
    ext r
    simp only [g2, g3]
    rw [radialHydrogen1s_def, radialHydrogen2sPaper_def]
    calc
      (2 * r * Real.exp (-r)) * ((r / 2) * Real.exp (-r / 2) * (1 - r / 2)) =
          (r ^ 2 - (1 / 2 : ℝ) * r ^ 3) * (Real.exp (-r) * Real.exp (-r / 2)) := by ring
      _ = (r ^ 2 * Real.exp (-((3 / 2 : ℝ) * r))) -
            (1 / 2 : ℝ) * (r ^ 3 * Real.exp (-((3 / 2 : ℝ) * r))) := by
          rw [← Real.exp_add]
          ring_nf
  have h2 : IntegrableOn g2 (Set.Ioi 0) :=
    integrableOn_pow_mul_exp_neg_mul_Ioi 2 hc
  have h3 : IntegrableOn g3 (Set.Ioi 0) :=
    (integrableOn_pow_mul_exp_neg_mul_Ioi 3 hc).const_mul _
  rw [hfn, integral_sub (f := g2) (g := g3) h2 h3]
  simp only [g2, g3, integral_const_mul,
    integral_pow_mul_exp_neg_mul_Ioi 2 hc, integral_pow_mul_exp_neg_mul_Ioi 3 hc]
  norm_num [Nat.factorial]

/-- $L^2(0,\infty)$ orthogonality of the normalized $1s$ and $2s$ radial orbitals:
$\int_0^\infty \psi_{1s}(r)\psi_{2s,\mathrm{norm}}(r)\,\mathrm{d}r = 0$. -/
theorem integral_radialHydrogen1s_mul_2sNorm :
    ∫ r in Set.Ioi (0 : ℝ), radialHydrogen1s r * radialHydrogen2sNorm r = 0 := by
  have hfn : (fun r : ℝ ↦ radialHydrogen1s r * radialHydrogen2sNorm r) =
      fun r : ℝ ↦ Real.sqrt 2 * (radialHydrogen1s r * radialHydrogen2sPaper r) := by
    ext r
    rw [radialHydrogen2sNorm_eq_sqrt_two_mul]
    ring
  rw [hfn, integral_const_mul, integral_radialHydrogen1s_mul_2sPaper, mul_zero]

/-! ### 4. Near-Origin Derivative Profile and Core--Valence Splitting -/

/-- At the origin $r = 0$, the $2p$ radial orbital has strictly smaller derivative magnitude than
the normalized $2s$ radial orbital:
$|\psi_{2p}'(0)| = 0 < 1/\sqrt{2} = |\psi_{2s,\mathrm{norm}}'(0)|$. -/
theorem abs_deriv_radialHydrogen2p_zero_lt_2sNorm :
    |deriv radialHydrogen2p 0| < |deriv radialHydrogen2sNorm 0| := by
  rw [deriv_radialHydrogen2p_zero, deriv_radialHydrogen2sNorm_zero, abs_zero,
    abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr zero_lt_two))]
  exact inv_pos.mpr (Real.sqrt_pos.mpr zero_lt_two)

/-- At the origin $r = 0$, the normalized $2s$ radial orbital has strictly smaller derivative
magnitude than the $1s$ core orbital:
$|\psi_{2s,\mathrm{norm}}'(0)| = 1/\sqrt{2} < 2 = |\psi_{1s}'(0)|$. -/
theorem abs_deriv_radialHydrogen2sNorm_zero_lt_1s :
    |deriv radialHydrogen2sNorm 0| < |deriv radialHydrogen1s 0| := by
  rw [deriv_radialHydrogen2sNorm_zero, deriv_radialHydrogen1s_zero,
    abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr zero_lt_two)),
    abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
  have h1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  have h2 : (Real.sqrt 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
  linarith

/-- Strict three-state derivative hierarchy at the origin $r = 0$:
$|\psi_{2p}'(0)| < |\psi_{2s,\mathrm{norm}}'(0)| < |\psi_{1s}'(0)|$. -/
theorem abs_deriv_radialHydrogen_zero_chain :
    |deriv radialHydrogen2p 0| < |deriv radialHydrogen2sNorm 0| ∧
      |deriv radialHydrogen2sNorm 0| < |deriv radialHydrogen1s 0| :=
  ⟨abs_deriv_radialHydrogen2p_zero_lt_2sNorm, abs_deriv_radialHydrogen2sNorm_zero_lt_1s⟩

/-- Core--valence electron and occupied-orbital partition of a molecular system, modeling the
doubly-occupied core-electron grouping of Section 3.1 (`subsec:split`, `tab:split-mole`). -/
@[ext]
structure CoreValenceSplit where
  /-- Total number of electrons $N_{\mathrm{ele}}$. -/
  nEle : ℕ
  /-- Number of core electrons $N_{\mathrm{core}}$. -/
  nCoreEle : ℕ
  /-- Number of valence electrons $N_{\mathrm{val}}$. -/
  nValenceEle : ℕ
  /-- Total number of occupied spatial Kohn--Sham orbitals $p$. -/
  p : ℕ
  /-- Number of core occupied spatial orbitals $p_1$. -/
  p₁ : ℕ
  /-- Number of valence occupied spatial orbitals $p_2$. -/
  p₂ : ℕ
  /-- Conservation of electron number $N_{\mathrm{core}} + N_{\mathrm{val}} = N_{\mathrm{ele}}$. -/
  hEle : nCoreEle + nValenceEle = nEle
  /-- Closed-shell pairing of core electrons (two per core orbital). -/
  hCoreEven : Even nCoreEle
  /-- Total occupied spatial orbital count $p = N_{\mathrm{occ}}(N_{\mathrm{ele}})$. -/
  hp : p = occOrbitalCount nEle
  /-- Core occupied spatial orbital count $p_1 = N_{\mathrm{occ}}(N_{\mathrm{core}})$. -/
  hp₁ : p₁ = occOrbitalCount nCoreEle
  /-- Valence occupied spatial orbital count $p_2 = N_{\mathrm{occ}}(N_{\mathrm{val}})$. -/
  hp₂ : p₂ = occOrbitalCount nValenceEle

/-- Because the core shell is closed (`Even s.nCoreEle`), the total occupied orbital count splits
additively as $p = p_1 + p_2$. -/
theorem CoreValenceSplit.p_eq_add (s : CoreValenceSplit) : s.p = s.p₁ + s.p₂ := by
  rcases s.hCoreEven with ⟨k, hk⟩
  have hp := s.hp
  have hp₁ := s.hp₁
  have hp₂ := s.hp₂
  have hele := s.hEle
  rw [occOrbitalCount_eq_div] at hp hp₁ hp₂
  omega

/-- Each core orbital is doubly occupied: $2 p_1 = N_{\mathrm{core}}$. -/
theorem CoreValenceSplit.two_mul_p₁_eq (s : CoreValenceSplit) : 2 * s.p₁ = s.nCoreEle := by
  rw [s.hp₁]
  exact two_mul_occOrbitalCount_eq_of_even s.hCoreEven

/-- Additive decomposition of the molecular electron density
$\rho = \rho_{\mathrm{core}} + \rho_{\mathrm{val}}$ across the `p₁` core orbitals and `p₂`
valence orbitals of a `CoreValenceSplit`. -/
theorem CoreValenceSplit.electronDensity_eq_add (s : CoreValenceSplit) (f : Fin s.p → ℝ)
    (ψ : Fin s.p → EuclideanSpace ℝ (Fin 3) → ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    electronDensity s.p f ψ r =
      electronDensity s.p₁ (fun l ↦ f (Fin.cast s.p_eq_add.symm (Fin.castAdd s.p₂ l)))
        (fun l ↦ ψ (Fin.cast s.p_eq_add.symm (Fin.castAdd s.p₂ l))) r +
        electronDensity s.p₂ (fun l ↦ f (Fin.cast s.p_eq_add.symm (Fin.natAdd s.p₁ l)))
          (fun l ↦ ψ (Fin.cast s.p_eq_add.symm (Fin.natAdd s.p₁ l))) r := by
  let f' : Fin (s.p₁ + s.p₂) → ℝ := fun l ↦ f (Fin.cast s.p_eq_add.symm l)
  let ψ' : Fin (s.p₁ + s.p₂) → EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun l ↦ ψ (Fin.cast s.p_eq_add.symm l)
  have hcast : electronDensity s.p f ψ r = electronDensity (s.p₁ + s.p₂) f' ψ' r := by
    simp only [electronDensity_apply, f', ψ']
    refine (Fintype.sum_equiv (finCongr s.p_eq_add.symm)
      (fun l ↦ f' l * (ψ' l r) ^ 2) (fun l ↦ f l * (ψ l r) ^ 2) fun l ↦ ?_).symm
    rfl
  rw [hcast]
  exact electronDensity_add_split s.p₁ s.p₂ f' ψ' r

/-- Core--valence orbital splitting for $\mathrm{LiH}$ (`tab:split-mole`:
$N_{\mathrm{ele}} = 4$, $2$ core electrons from $\mathrm{Li}\ 1s$, $2$ valence electrons,
$p = 2 = 1 + 1$). -/
@[expose] def lihCoreValenceSplit : CoreValenceSplit where
  nEle := 4
  nCoreEle := 2
  nValenceEle := 2
  p := 2
  p₁ := 1
  p₂ := 1
  hEle := rfl
  hCoreEven := ⟨1, rfl⟩
  hp := by rw [occOrbitalCount_eq_div]
  hp₁ := by rw [occOrbitalCount_eq_div]
  hp₂ := by rw [occOrbitalCount_eq_div]

/-- Core--valence orbital splitting for $\mathrm{BeH}_2$ (`tab:split-mole`:
$N_{\mathrm{ele}} = 6$, $2$ core electrons from $\mathrm{Be}\ 1s$, $4$ valence electrons,
$p = 3 = 1 + 2$). -/
@[expose] def beh2CoreValenceSplit : CoreValenceSplit where
  nEle := 6
  nCoreEle := 2
  nValenceEle := 4
  p := 3
  p₁ := 1
  p₂ := 2
  hEle := rfl
  hCoreEven := ⟨1, rfl⟩
  hp := by rw [occOrbitalCount_eq_div]
  hp₁ := by rw [occOrbitalCount_eq_div]
  hp₂ := by rw [occOrbitalCount_eq_div]

/-- Core--valence orbital splitting for $\mathrm{H}_2\mathrm{O}$ (`tab:split-mole`:
$N_{\mathrm{ele}} = 10$, $2$ core electrons from $\mathrm{O}\ 1s$, $8$ valence electrons,
$p = 5 = 1 + 4$). -/
@[expose] def h2oCoreValenceSplit : CoreValenceSplit where
  nEle := 10
  nCoreEle := 2
  nValenceEle := 8
  p := 5
  p₁ := 1
  p₂ := 4
  hEle := rfl
  hCoreEven := ⟨1, rfl⟩
  hp := by rw [occOrbitalCount_eq_div]
  hp₁ := by rw [occOrbitalCount_eq_div]
  hp₂ := by rw [occOrbitalCount_eq_div]

/-- Core--valence orbital splitting for benzene $\mathrm{C}_6\mathrm{H}_6$ (`tab:split-mole`:
$N_{\mathrm{ele}} = 42$, $12$ core electrons from six $\mathrm{C}\ 1s^2$ shells, $30$ valence
electrons, $p = 21 = 6 + 15$). -/
@[expose] def c6h6CoreValenceSplit : CoreValenceSplit where
  nEle := 42
  nCoreEle := 12
  nValenceEle := 30
  p := 21
  p₁ := 6
  p₂ := 15
  hEle := rfl
  hCoreEven := ⟨6, rfl⟩
  hp := by rw [occOrbitalCount_eq_div]
  hp₁ := by rw [occOrbitalCount_eq_div]
  hp₂ := by rw [occOrbitalCount_eq_div]

end Papers.arxiv_2411_04661
