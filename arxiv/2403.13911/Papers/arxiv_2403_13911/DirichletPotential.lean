module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Changxiao Nigel Shen, Antoine Cerfon,
Sriramkrishnan Muralikrishnan, "A particle-in-Fourier method with semi-discrete energy
conservation for non-periodic boundary conditions", arXiv:2403.13911 (v3),
https://arxiv.org/abs/2403.13911. Original paper copyright (c) 2024 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Analysis.Complex.Poisson
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.InnerProductSpace.Harmonic.HarmonicContOnCl
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import PaperLib.NumericalAnalysis.Approximation.Trapezoidal
public import TauCeti.Analysis.Complex.Poisson.Integral

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.Complex.Harmonic.Poisson
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Convolution
import TauCeti.MeasureTheory.Integral.PolarCoord

/-!
# Potential-Theoretic Dirichlet Splitting, Disk Poisson Formulas, and Mollified Boundary Reduction

This module formalizes the potential-theoretic Dirichlet boundary value theory and unit-disk
boundary integral quadrature in Shen, Cerfon, and Muralikrishnan (`arXiv:2403.13911v3`, §3.3 and
§4.4) for coupling gridless free-space particle-in-Fourier solvers with harmonic Laplace solvers:

1. **General Dirichlet splitting**: decomposing $\Delta \varphi = -\rho$ in $\Omega$, $\varphi = f$
   on $\partial \Omega$ on any finite-dimensional real inner product space into a free-space
   potential $\varphi^P$ and a harmonic correction $\varphi^H$ with boundary data $f - \varphi^P$.
2. **Unit-disk Poisson integral and harmonic electric field**: representation of $\varphi^H$ via
   `TauCeti.planarPoissonIntegral` and explicit boundary integrals for
   $(E_x^H, E_y^H) = (-\partial_x \varphi^H, -\partial_y \varphi^H)$ on the open unit disk, proved
   by differentiating `TauCeti.planarPoissonIntegral` under the integral sign.
3. **Boundary trapezoidal quadrature and §4.4 benchmarks**: $N_B$-point periodic trapezoidal rules
   (in $0$-indexed and $1$-indexed forms), bridge to `intervalIntegral.compositeTrapezoidal`,
   convergence for continuous data and $O(N_B^{-2})$ error bounds for $C^2$ data, exact recovery on
   $u(x, y) = x^2 - y^2 + 2$, and the $D_{0.5}(0)$ conducting-cylinder Dirichlet benchmarks
   $f_1 = 0$ and $f_2(x, y) = y$.
4. **Harmonic mean-value boundary reduction for mollified potentials**: radial normalized shape
   functions (inhabited by an explicit $C^\infty$ bump witness `radialSmoothShape R` for $R > 0$),
   exactness $(h \star S)(x) = h(x)$ on harmonic functions via polar coordinates and the harmonic
   mean-value theorem, preservation of $(\varphi \star S)|_{\partial D_1(0)} = f$ and
   $(\varphi^P \star S)|_{\partial D_1(0)} = \varphi^P$ when
   $\mathrm{supp}(\rho) \subseteq D_{1-R}(0)$, the mollified splitting $\psi = \psi^P + \psi^H$
   with $\psi^H = \varphi^H$ on $D_1(0)$, the mollified harmonic electric field $\mathcal{E}^H$,
   and $U_E^H = \frac{q}{2} \sum_j (\varphi^H \star S)(X_j) = \frac{q}{2} \sum_j \psi^H(X_j)$.

## Main declarations

* `dirichlet_potential_splitting`, `dirichlet_potential_splitting_unitDisk`,
  `dirichlet_splitting_halfDisk`
* `eq_planarPoissonIntegral_of_harmonicContOnCl`, `harmonic_eq_planarPoissonIntegral_sub`,
  `diskElectricFieldX`, `diskElectricFieldY`, `hasDerivAt_planarPoissonIntegral_x`,
  `hasDerivAt_planarPoissonIntegral_y`
* `diskBoundaryNode`, `diskPoissonTrap`, `diskElectricFieldXTrap`, `diskElectricFieldYTrap`
* `manufacturedHarmonic2D`, `cylinderGroundedBC`, `cylinderBiasedBC`
* `IsRadialNormalizedShape`, `radialSmoothShape`, `mollified_dirichlet_problem`,
  `mollified_harmonic_eq_on_ball`, `hasDerivAt_mollified_harmonic_electricFieldX`,
  `hasDerivAt_mollified_harmonic_electricFieldY`,
  `harmonic_electrostatic_energy_eq_sum_mollifiedHarmonic`

## Source correspondence

`arXiv:2403.13911v3`, §3.3 (`\label{abc}`) and §4.4:
* §3.3, Eqs. (33)–(36) (`\label{eq:Dirichlet_goal}`, `\label{eq:Laplace_BC}`):
  `dirichlet_potential_splitting`, `dirichlet_potential_splitting_unitDisk`.
* §3.3, Eq. (37) (`\label{eq:lap}`): `eq_planarPoissonIntegral_of_harmonicContOnCl`,
  `harmonic_eq_planarPoissonIntegral_sub` (via `TauCeti.planarPoissonIntegral`).
* §3.3, Eqs. (38)–(39) (`\label{eq:EE1}`, `\label{eq:EE2}`):
  `diskElectricKernelX`, `diskElectricKernelY`, `diskElectricFieldX`, `diskElectricFieldY`,
  `hasDerivAt_planarPoissonIntegral_x`, `hasDerivAt_planarPoissonIntegral_y`,
  `hasDerivAt_harmonic_electricFieldX`, `hasDerivAt_harmonic_electricFieldY`.
* §3.3, Eqs. (40)–(42) (`\label{eq:nlap}`, `\label{eq:nEE1}`, `\label{eq:nEE2}`):
  `diskBoundaryNode`, `sum_Icc_diskBoundaryNode_eq_sum_range`, `diskPoissonTrap`,
  `diskElectricFieldXTrap`, `diskElectricFieldYTrap`, `diskPoissonTrap_eq_compositeTrapezoidal`,
  `diskElectricFieldXTrap_eq_compositeTrapezoidal`,
  `diskElectricFieldYTrap_eq_compositeTrapezoidal`, `tendsto_diskPoissonTrap`,
  `tendsto_diskElectricFieldXTrap`, `tendsto_diskElectricFieldYTrap`,
  `exists_sq_error_bound_diskPoissonTrap`, `exists_sq_error_bound_diskElectricFieldXTrap`,
  `exists_sq_error_bound_diskElectricFieldYTrap`.
* §3.3, Eqs. (43)–(51) (`\label{eq:Poisson_psi_noBC}`, `\label{eq:Poisson_psi}`, `\label{eq:pot}`):
  `IsRadialNormalizedShape`, `radialSmoothShape`, `mollified_dirichlet_problem`,
  `isRadialNormalizedShape_radialSmoothShape`, `harmonic_convolution_radialShape_eq_closedBall`,
  `harmonic_convolution_radialShape_eq`, `harmonicOnNhd_ball_of_sphere_of_laplacian_eq_neg`,
  `mollified_potential_eq_boundary_on_sphere`, `laplacian_mollified_potential_eq_neg_convolution`,
  `mollified_dirichlet_splitting`, `mollified_freeSpace_eq_on_sphere`,
  `mollified_harmonic_eq_on_ball`.
* §3.3, Eqs. (52)–(55) and mollified harmonic field $\mathcal{E}^H$:
  `hasDerivAt_mollified_harmonic_electricFieldX`, `hasDerivAt_mollified_harmonic_electricFieldY`,
  `harmonic_electrostatic_energy_eq_sum_convolution`, `harmonic_electrostatic_energy_eq_sum`,
  `harmonic_electrostatic_energy_eq_sum_mollifiedHarmonic`.
* §4.4, Eqs. (113)–(114) (manufactured harmonic test $u(x, y) = x^2 - y^2 + 2$):
  `manufacturedHarmonic2D`, `harmonicOnNhd_manufacturedHarmonic2D`,
  `manufacturedHarmonic2D_sin_add_cos_I`, `planarPoissonIntegral_manufacturedHarmonic2D`,
  `diskElectricFieldX_manufacturedHarmonic2D`, `diskElectricFieldY_manufacturedHarmonic2D`.
* §4.4, Eqs. (115)–(116) ($D_{0.5}(0)$ conducting-cylinder Dirichlet benchmarks $f_1 = 0$ and
  $f_2(x, y) = y$): `cylinderGroundedBC`, `cylinderBiasedBC`,
  `dirichlet_splitting_halfDisk`, `harmonicOnNhd_cylinderGroundedBC`,
  `harmonicOnNhd_cylinderBiasedBC`, `hasDerivAt_cylinderBiasedBC_x`,
  `hasDerivAt_cylinderBiasedBC_y`.
-/

public section

open Complex Filter InnerProductSpace Laplacian MeasureTheory Metric Real Set
open scoped Convolution ContDiff Interval Topology

namespace Papers.arxiv_2403_13911

/-! ### 1. General Potential-Theoretic Dirichlet Splitting -/

section GeneralSplitting

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Potential-theoretic Dirichlet splitting** on a finite-dimensional real inner product space:
if `φP` is $C^2$ on `Ω` with `Δ φP = -ρ`, `φH` is harmonic on a neighborhood of `Ω`, and
`φH = f - φP` on `frontier Ω`, then `φ := φP + φH` is $C^2$ on `Ω` with `Δ φ = -ρ` and satisfies
`φ = f` on `frontier Ω`. -/
theorem dirichlet_potential_splitting {φP φH f ρ : E → ℝ} {Ω : Set E}
    (hP : ∀ x ∈ Ω, ContDiffAt ℝ 2 φP x ∧ Δ φP x = -ρ x)
    (hH : HarmonicOnNhd φH Ω)
    (hBC : ∀ z ∈ frontier Ω, φH z = f z - φP z) :
    (∀ x ∈ Ω, ContDiffAt ℝ 2 (φP + φH) x ∧ Δ (φP + φH) x = -ρ x) ∧
      (∀ z ∈ frontier Ω, (φP + φH) z = f z) := by
  refine ⟨fun x hx ↦ ?_, fun z hz ↦ by simp only [Pi.add_apply, hBC z hz, add_sub_cancel]⟩
  obtain ⟨hP_cd, hP_lap⟩ := hP x hx
  have hH_at : HarmonicAt φH x := hH x hx
  refine ⟨hP_cd.add hH_at.1, ?_⟩
  rw [hP_cd.laplacian_add hH_at.1, hP_lap, hH_at.2.eq_of_nhds, Pi.zero_apply, add_zero]

end GeneralSplitting

/-- **Unit-disk Dirichlet potential splitting**: if `φP` solves `Δ φP = -ρ` on
`Metric.ball (0 : ℂ) 1` and `φH` is harmonic on a neighborhood of `Metric.ball (0 : ℂ) 1` with
`φH = f - φP` on `Metric.sphere (0 : ℂ) 1`, then `φP + φH` solves `Δ φ = -ρ` on the open unit
disk and equals `f` on the unit circle. -/
theorem dirichlet_potential_splitting_unitDisk {φP φH f ρ : ℂ → ℝ}
    (hP : ∀ x ∈ ball (0 : ℂ) 1, ContDiffAt ℝ 2 φP x ∧ Δ φP x = -ρ x)
    (hH : HarmonicOnNhd φH (ball (0 : ℂ) 1))
    (hBC : ∀ z ∈ sphere (0 : ℂ) 1, φH z = f z - φP z) :
    (∀ x ∈ ball (0 : ℂ) 1, ContDiffAt ℝ 2 (φP + φH) x ∧ Δ (φP + φH) x = -ρ x) ∧
      (∀ z ∈ sphere (0 : ℂ) 1, (φP + φH) z = f z) := by
  have hfr : frontier (ball (0 : ℂ) 1) = sphere (0 : ℂ) 1 := frontier_ball (0 : ℂ) one_ne_zero
  simpa only [hfr] using
    dirichlet_potential_splitting (Ω := ball (0 : ℂ) 1) hP hH (by simpa only [hfr] using hBC)

/-! ### 2. Unit-Disk Poisson Integral and Harmonic Electric Field Components -/

/-- Any function harmonic on the open unit disk and continuous on its closure is reproduced inside
`Metric.ball (0 : ℂ) 1` by `TauCeti.planarPoissonIntegral`. -/
theorem eq_planarPoissonIntegral_of_harmonicContOnCl {φH : ℂ → ℝ}
    (hH : HarmonicContOnCl φH (ball (0 : ℂ) 1)) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    φH w = TauCeti.planarPoissonIntegral φH 0 1 w := by
  rw [TauCeti.planarPoissonIntegral_def]
  exact (hH.circleAverage_poissonKernel_smul hw).symm

/-- **Unit-disk Poisson integral formula for the harmonic correction**: if `φH` is harmonic on
`Metric.ball (0 : ℂ) 1`, continuous on its closure, and satisfies `φH z = f z - φP z` on
`Metric.sphere (0 : ℂ) 1`, then `φH w = TauCeti.planarPoissonIntegral (f - φP) 0 1 w` for every
`w ∈ Metric.ball (0 : ℂ) 1`. -/
theorem harmonic_eq_planarPoissonIntegral_sub {φH f φP : ℂ → ℝ}
    (hH : HarmonicContOnCl φH (ball (0 : ℂ) 1))
    (hBC : ∀ z ∈ sphere (0 : ℂ) 1, φH z = f z - φP z)
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    φH w = TauCeti.planarPoissonIntegral (f - φP) 0 1 w :=
  (eq_planarPoissonIntegral_of_harmonicContOnCl hH hw).trans
    (TauCeti.planarPoissonIntegral_congr_sphere fun z hz ↦ hBC z (by rwa [abs_one] at hz))

/-- Horizontal electric-field kernel
$\frac{x((u - x)^2 + (v - y)^2) - (1 - (x^2 + y^2))(u - x)}{((u - x)^2 + (v - y)^2)^2}$. -/
noncomputable def diskElectricKernelX (x y u v : ℝ) : ℝ :=
  (x * ((u - x) ^ 2 + (v - y) ^ 2) - (1 - (x ^ 2 + y ^ 2)) * (u - x)) /
    ((u - x) ^ 2 + (v - y) ^ 2) ^ 2

/-- Definitional unfolding of `Papers.arxiv_2403_13911.diskElectricKernelX`. -/
theorem diskElectricKernelX_def (x y u v : ℝ) :
    diskElectricKernelX x y u v =
      (x * ((u - x) ^ 2 + (v - y) ^ 2) - (1 - (x ^ 2 + y ^ 2)) * (u - x)) /
        ((u - x) ^ 2 + (v - y) ^ 2) ^ 2 := by rfl

/-- Vertical electric-field kernel
$\frac{y((u - x)^2 + (v - y)^2) - (1 - (x^2 + y^2))(v - y)}{((u - x)^2 + (v - y)^2)^2}$. -/
noncomputable def diskElectricKernelY (x y u v : ℝ) : ℝ :=
  (y * ((u - x) ^ 2 + (v - y) ^ 2) - (1 - (x ^ 2 + y ^ 2)) * (v - y)) /
    ((u - x) ^ 2 + (v - y) ^ 2) ^ 2

/-- Definitional unfolding of `Papers.arxiv_2403_13911.diskElectricKernelY`. -/
theorem diskElectricKernelY_def (x y u v : ℝ) :
    diskElectricKernelY x y u v =
      (y * ((u - x) ^ 2 + (v - y) ^ 2) - (1 - (x ^ 2 + y ^ 2)) * (v - y)) /
        ((u - x) ^ 2 + (v - y) ^ 2) ^ 2 := by rfl

@[simp, grind =]
theorem diskElectricKernelY_eq_swap (x y u v : ℝ) :
    diskElectricKernelY x y u v = diskElectricKernelX y x v u := by
  simp only [diskElectricKernelX_def, diskElectricKernelY_def]; ring

/-- Pointwise partial derivative of the planar Poisson kernel in `x` when `(u, v) ≠ (x, y)`. -/
theorem hasDerivAt_poissonKernel_coord_x {x y u v : ℝ}
    (hne : (u - x) ^ 2 + (v - y) ^ 2 ≠ 0) :
    HasDerivAt (fun x' : ℝ ↦ (1 - (x' ^ 2 + y ^ 2)) / ((u - x') ^ 2 + (v - y) ^ 2))
      (-2 * diskElectricKernelX x y u v) x := by
  have hnum : HasDerivAt (fun x' : ℝ ↦ 1 - (x' ^ 2 + y ^ 2)) (-2 * x) x := by
    convert ((hasDerivAt_pow 2 x).add_const (y ^ 2)).const_sub 1 using 1; ring
  have hden : HasDerivAt (fun x' : ℝ ↦ (u - x') ^ 2 + (v - y) ^ 2) (-2 * (u - x)) x := by
    have h1 : HasDerivAt (fun x' : ℝ ↦ u - x') (-1) x := by
      simpa using (hasDerivAt_id' x).const_sub u
    convert (h1.mul h1).add_const ((v - y) ^ 2) using 1
    · ext x'; dsimp only [Pi.mul_apply]; ring
    · ring
  convert hnum.div hden hne using 1
  rw [diskElectricKernelX_def]; ring

/-- Pointwise partial derivative of the planar Poisson kernel in `y` when `(u, v) ≠ (x, y)`. -/
theorem hasDerivAt_poissonKernel_coord_y {x y u v : ℝ}
    (hne : (u - x) ^ 2 + (v - y) ^ 2 ≠ 0) :
    HasDerivAt (fun y' : ℝ ↦ (1 - (x ^ 2 + y' ^ 2)) / ((u - x) ^ 2 + (v - y') ^ 2))
      (-2 * diskElectricKernelY x y u v) y := by
  have h := hasDerivAt_poissonKernel_coord_x (x := y) (y := x) (u := v) (v := u)
    (by rwa [add_comm])
  rw [← diskElectricKernelY_eq_swap] at h
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by dsimp only; ring)

/-- Horizontal harmonic electric-field component $E_x^H(x, y) = -\partial_x \varphi^H(x, y)$ given
by $\frac{1}{\pi} \int_0^{2\pi} K_x(x, y, \cos\theta, \sin\theta) g(e^{i\theta})\,d\theta$. -/
noncomputable def diskElectricFieldX (g : ℂ → ℝ) (x y : ℝ) : ℝ :=
  Real.pi⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
    diskElectricKernelX x y (Real.cos θ) (Real.sin θ) * g (circleMap 0 1 θ)

/-- Definitional unfolding of `Papers.arxiv_2403_13911.diskElectricFieldX`. -/
theorem diskElectricFieldX_def (g : ℂ → ℝ) (x y : ℝ) :
    diskElectricFieldX g x y =
      Real.pi⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        diskElectricKernelX x y (Real.cos θ) (Real.sin θ) * g (circleMap 0 1 θ) := by rfl

/-- Vertical harmonic electric-field component $E_y^H(x, y) = -\partial_y \varphi^H(x, y)$ given
by $\frac{1}{\pi} \int_0^{2\pi} K_y(x, y, \cos\theta, \sin\theta) g(e^{i\theta})\,d\theta$. -/
noncomputable def diskElectricFieldY (g : ℂ → ℝ) (x y : ℝ) : ℝ :=
  Real.pi⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
    diskElectricKernelY x y (Real.cos θ) (Real.sin θ) * g (circleMap 0 1 θ)

/-- Definitional unfolding of `Papers.arxiv_2403_13911.diskElectricFieldY`. -/
theorem diskElectricFieldY_def (g : ℂ → ℝ) (x y : ℝ) :
    diskElectricFieldY g x y =
      Real.pi⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        diskElectricKernelY x y (Real.cos θ) (Real.sin θ) * g (circleMap 0 1 θ) := by rfl

private lemma norm_sq_ofReal_add_mul_I (x y : ℝ) :
    ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]

private lemma ofReal_add_mul_I_mem_ball_one {x y : ℝ} (hxy : x ^ 2 + y ^ 2 < 1) :
    (x : ℂ) + (y : ℂ) * Complex.I ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff]
  have hsq : ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 < 1 ^ 2 := by
    simpa [norm_sq_ofReal_add_mul_I] using hxy
  nlinarith [norm_nonneg ((x : ℂ) + (y : ℂ) * Complex.I)]

private lemma circleMap_zero_one_eq_cos_add_sin_I (θ : ℝ) :
    circleMap 0 1 θ = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
  simp [circleMap, Complex.exp_mul_I]

private lemma cos_sub_sq_add_sin_sub_sq_ne_zero {x y : ℝ} (hxy : x ^ 2 + y ^ 2 < 1) (θ : ℝ) :
    (Real.cos θ - x) ^ 2 + (Real.sin θ - y) ^ 2 ≠ 0 := by
  have hw : (x : ℂ) + (y : ℂ) * Complex.I ∈ ball (0 : ℂ) 1 := ofReal_add_mul_I_mem_ball_one hxy
  have hsub : circleMap 0 1 θ - ((x : ℂ) + (y : ℂ) * Complex.I) =
      ((Real.cos θ - x : ℝ) : ℂ) + ((Real.sin θ - y : ℝ) : ℂ) * Complex.I := by
    rw [circleMap_zero_one_eq_cos_add_sin_I]; push_cast; ring
  rw [← norm_sq_ofReal_add_mul_I, ← hsub]
  refine pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h ↦ ?_))
  exact (mem_ball_zero_iff.mp hw).ne (by simp [← h])

private lemma herglotz_deriv_re_im (x y θ : ℝ) :
    let q : ℂ := 2 * circleMap 0 1 θ /
      (circleMap 0 1 θ - ((x : ℂ) + (y : ℂ) * Complex.I)) ^ 2
    q.re = -2 * diskElectricKernelX x y (Real.cos θ) (Real.sin θ) ∧
      (Complex.I * q).re = -2 * diskElectricKernelY x y (Real.cos θ) (Real.sin θ) := by
  set u : ℝ := Real.cos θ
  set v : ℝ := Real.sin θ
  have huv : u ^ 2 + v ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  let z : ℂ := (u : ℂ) + (v : ℂ) * Complex.I
  let w : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
  have hsq : (z - w) ^ 2 =
      (((u - x) ^ 2 - (v - y) ^ 2 : ℝ) : ℂ) + ((2 * (u - x) * (v - y) : ℝ) : ℂ) * Complex.I := by
    dsimp only [z, w]; push_cast; ring_nf; simp [Complex.I_sq]; ring
  have hnsq : Complex.normSq ((z - w) ^ 2) = ((u - x) ^ 2 + (v - y) ^ 2) ^ 2 := by
    rw [hsq, Complex.normSq_add_mul_I]; ring
  have hnum : 2 * z = ((2 * u : ℝ) : ℂ) + ((2 * v : ℝ) : ℂ) * Complex.I := by
    dsimp only [z]; push_cast; ring
  dsimp only
  rw [circleMap_zero_one_eq_cos_add_sin_I]
  change (2 * z / (z - w) ^ 2).re = -2 * diskElectricKernelX x y u v ∧
    (Complex.I * (2 * z / (z - w) ^ 2)).re = -2 * diskElectricKernelY x y u v
  refine ⟨?_, ?_⟩
  · rw [Complex.div_re, hnsq, hnum, hsq, diskElectricKernelX_def]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.add_im, Complex.mul_im, ← add_div, ← mul_div_assoc]
    congr 1; linear_combination 2 * (u - x) * huv
  · rw [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub,
      Complex.div_im, hnsq, hnum, hsq, diskElectricKernelY_def]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.add_im, Complex.mul_im, ← sub_div, ← neg_div, ← mul_div_assoc]
    congr 1; linear_combination 2 * (v - y) * huv

private lemma hasDerivAt_planarPoissonIntegral_along {g : ℂ → ℝ}
    (hg : ContinuousOn g (sphere (0 : ℂ) 1)) {t₀ : ℝ} {path : ℝ → ℂ} {v : ℂ}
    (hp : HasDerivAt path v t₀) (hmem : path t₀ ∈ ball (0 : ℂ) 1) :
    HasDerivAt (fun t : ℝ ↦ TauCeti.planarPoissonIntegral g 0 1 (path t))
      ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (v * (2 * circleMap 0 1 θ / (circleMap 0 1 θ - path t₀) ^ 2)).re *
          g (circleMap 0 1 θ)) t₀ := by
  let w₀ : ℂ := path t₀
  have hw₀_not : w₀ ∉ sphere (0 : ℂ) |(1 : ℝ)| := by
    rw [abs_one, mem_sphere_zero_iff_norm]; exact (mem_ball_zero_iff.mp hmem).ne
  have hg_ci : CircleIntegrable g 0 1 := hg.circleIntegrable zero_le_one
  have hgC_cont : ContinuousOn (fun ζ : ℂ ↦ (g ζ : ℂ)) (sphere (0 : ℂ) 1) :=
    Complex.continuous_ofReal.comp_continuousOn hg
  have hH := hasDerivAt_circleAverage_herglotzRieszKernel_smul
    (hgC_cont.circleIntegrable zero_le_one) hw₀_not
  have hcomp := (Complex.reCLM.hasFDerivAt.comp w₀
    (hH.hasFDerivAt.restrictScalars ℝ)).comp_hasDerivAt t₀ hp
  have heq : (fun t : ℝ ↦ (Real.circleAverage
        (fun ζ ↦ herglotzRieszKernel 0 (path t) ζ • (g ζ : ℂ)) 0 1).re)
      =ᶠ[𝓝 t₀] (fun t : ℝ ↦ TauCeti.planarPoissonIntegral g 0 1 (path t)) := by
    filter_upwards [hp.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hmem)] with t ht
    have ht_not : path t ∉ sphere (0 : ℂ) |(1 : ℝ)| := by
      rw [abs_one, mem_sphere_zero_iff_norm]; exact (mem_ball_zero_iff.mp ht).ne
    rw [re_circleAverage_herglotzRieszKernel_smul hg_ci ht_not,
      ← poissonKernel_eq_re_herglotzRieszKernel, ← TauCeti.planarPoissonIntegral_def]
  have hd_cont : ContinuousOn
      (fun ζ : ℂ ↦ v • ((2 * ζ / (ζ - w₀) ^ 2) • (g ζ : ℂ))) (sphere (0 : ℂ) 1) := by
    have hk : ContinuousOn (fun ζ : ℂ ↦ 2 * ζ / (ζ - w₀) ^ 2) (sphere (0 : ℂ) 1) := by
      refine ContinuousOn.div (by fun_prop) ((continuousOn_id.sub continuousOn_const).pow 2) ?_
      intro ζ hζ
      refine pow_ne_zero 2 (sub_ne_zero.mpr ?_)
      rintro rfl
      exact hw₀_not (by simpa using hζ)
    exact (hk.smul hgC_cont).const_smul v
  have hval : (Complex.reCLM.comp
        ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
          (Real.circleAverage (fun ζ ↦ (2 * ζ / (ζ - w₀) ^ 2) • (g ζ : ℂ)) 0 1)).restrictScalars
          ℝ)) v =
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (v * (2 * circleMap 0 1 θ / (circleMap 0 1 θ - w₀) ^ 2)).re * g (circleMap 0 1 θ) := by
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.smulRight_apply, one_apply_eq_self]
    rw [← Real.circleAverage_fun_smul,
      ← Complex.reCLM.circleAverage_comp_comm (hd_cont.circleIntegrable zero_le_one),
      Real.circleAverage_def, smul_eq_mul]
    congr 1
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp only [Function.comp_apply, Complex.reCLM_apply, smul_eq_mul, ← mul_assoc,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  exact (hval ▸ hcomp).congr_of_eventuallyEq heq.symm

/-- **Differentiation of the unit-disk Poisson integral in $x$**: for any `g : ℂ → ℝ` continuous
on the unit circle and `(x, y)` with `x ^ 2 + y ^ 2 < 1`,
$\partial_x (\mathrm{planarPoissonIntegral}\,g\,0\,1)(x + i y) = -E_x^H(x, y)$. -/
theorem hasDerivAt_planarPoissonIntegral_x {g : ℂ → ℝ}
    (hg : ContinuousOn g (sphere (0 : ℂ) 1)) {x y : ℝ} (hxy : x ^ 2 + y ^ 2 < 1) :
    HasDerivAt (fun x' : ℝ ↦ TauCeti.planarPoissonIntegral g 0 1 (x' + y * Complex.I))
      (-diskElectricFieldX g x y) x := by
  have hp : HasDerivAt (fun x' : ℝ ↦ (x' : ℂ) + (y : ℂ) * Complex.I) (1 : ℂ) x := by
    convert (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((y : ℂ) * Complex.I) using 1 <;>
      simp [Complex.ofRealCLM_apply]
  convert hasDerivAt_planarPoissonIntegral_along hg hp (ofReal_add_mul_I_mem_ball_one hxy) using 1
  have hint := intervalIntegral.integral_congr (μ := volume) (a := 0) (b := 2 * Real.pi) fun θ _ ↦
    show ((1 : ℂ) * (2 * circleMap 0 1 θ /
        (circleMap 0 1 θ - ((x : ℂ) + (y : ℂ) * Complex.I)) ^ 2)).re * g (circleMap 0 1 θ) =
      (-2 : ℝ) * (diskElectricKernelX x y (Real.cos θ) (Real.sin θ) * g (circleMap 0 1 θ)) by
      rw [one_mul, (herglotz_deriv_re_im x y θ).1]; ring
  rw [diskElectricFieldX_def, hint, intervalIntegral.integral_const_mul]; ring

/-- **Differentiation of the unit-disk Poisson integral in $y$**: for any `g : ℂ → ℝ` continuous
on the unit circle and `(x, y)` with `x ^ 2 + y ^ 2 < 1`,
$\partial_y (\mathrm{planarPoissonIntegral}\,g\,0\,1)(x + i y) = -E_y^H(x, y)$. -/
theorem hasDerivAt_planarPoissonIntegral_y {g : ℂ → ℝ}
    (hg : ContinuousOn g (sphere (0 : ℂ) 1)) {x y : ℝ} (hxy : x ^ 2 + y ^ 2 < 1) :
    HasDerivAt (fun y' : ℝ ↦ TauCeti.planarPoissonIntegral g 0 1 (x + y' * Complex.I))
      (-diskElectricFieldY g x y) y := by
  have hp : HasDerivAt (fun y' : ℝ ↦ (x : ℂ) + (y' : ℂ) * Complex.I) Complex.I y := by
    convert ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const Complex.I).const_add (x : ℂ)
      using 1 <;> simp [Complex.ofRealCLM_apply]
  convert hasDerivAt_planarPoissonIntegral_along hg hp (ofReal_add_mul_I_mem_ball_one hxy) using 1
  have hint := intervalIntegral.integral_congr (μ := volume) (a := 0) (b := 2 * Real.pi) fun θ _ ↦
    show (Complex.I * (2 * circleMap 0 1 θ /
        (circleMap 0 1 θ - ((x : ℂ) + (y : ℂ) * Complex.I)) ^ 2)).re * g (circleMap 0 1 θ) =
      (-2 : ℝ) * (diskElectricKernelY x y (Real.cos θ) (Real.sin θ) * g (circleMap 0 1 θ)) by
      rw [(herglotz_deriv_re_im x y θ).2]; ring
  rw [diskElectricFieldY_def, hint, intervalIntegral.integral_const_mul]; ring

/-- For a harmonic function `φH` continuous up to the unit circle with boundary data `f - φP`,
$E_x^H(x, y) = -\partial_x \varphi^H(x + i y)$ on the open unit disk. -/
theorem hasDerivAt_harmonic_electricFieldX {φH f φP : ℂ → ℝ}
    (hH : HarmonicContOnCl φH (ball (0 : ℂ) 1))
    (hBC : ∀ z ∈ sphere (0 : ℂ) 1, φH z = f z - φP z) {x y : ℝ} (hxy : x ^ 2 + y ^ 2 < 1) :
    HasDerivAt (fun x' : ℝ ↦ φH (x' + y * Complex.I)) (-diskElectricFieldX (f - φP) x y) x := by
  have hcont : ContinuousOn (f - φP) (sphere (0 : ℂ) 1) :=
    (hH.continuousOn_ball.mono sphere_subset_closedBall).congr fun z hz ↦ (hBC z hz).symm
  refine (hasDerivAt_planarPoissonIntegral_x hcont hxy).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt ((continuous_pow 2).add continuous_const) continuous_const).mem_nhds
    hxy] with _ hx' using harmonic_eq_planarPoissonIntegral_sub hH hBC
      (ofReal_add_mul_I_mem_ball_one hx')

/-- For a harmonic function `φH` continuous up to the unit circle with boundary data `f - φP`,
$E_y^H(x, y) = -\partial_y \varphi^H(x + i y)$ on the open unit disk. -/
theorem hasDerivAt_harmonic_electricFieldY {φH f φP : ℂ → ℝ}
    (hH : HarmonicContOnCl φH (ball (0 : ℂ) 1))
    (hBC : ∀ z ∈ sphere (0 : ℂ) 1, φH z = f z - φP z) {x y : ℝ} (hxy : x ^ 2 + y ^ 2 < 1) :
    HasDerivAt (fun y' : ℝ ↦ φH (x + y' * Complex.I)) (-diskElectricFieldY (f - φP) x y) y := by
  have hcont : ContinuousOn (f - φP) (sphere (0 : ℂ) 1) :=
    (hH.continuousOn_ball.mono sphere_subset_closedBall).congr fun z hz ↦ (hBC z hz).symm
  refine (hasDerivAt_planarPoissonIntegral_y hcont hxy).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt (continuous_const.add (continuous_pow 2)) continuous_const).mem_nhds
    hxy] with _ hy' using harmonic_eq_planarPoissonIntegral_sub hH hBC
      (ofReal_add_mul_I_mem_ball_one hy')

/-! ### 3. Equispaced Boundary Trapezoidal Quadrature and Manufactured Harmonic Test -/

/-- The $j$-th equispaced quadrature node $z_j = e^{2\pi i j / N_B}$ on the unit circle. -/
noncomputable def diskBoundaryNode (NB j : ℕ) : ℂ :=
  circleMap 0 1 (2 * Real.pi * (j : ℝ) / (NB : ℝ))

/-- Definitional unfolding of `Papers.arxiv_2403_13911.diskBoundaryNode`. -/
theorem diskBoundaryNode_def (NB j : ℕ) :
    diskBoundaryNode NB j = circleMap 0 1 (2 * Real.pi * (j : ℝ) / (NB : ℝ)) := by rfl

@[simp, grind =]
theorem diskBoundaryNode_zero_index (NB : ℕ) : diskBoundaryNode NB 0 = 1 := by
  rw [diskBoundaryNode_def]; simp [circleMap]

/-- By $2\pi$-periodicity of `circleMap`, the $N_B$-th boundary node equals `1` when `NB ≠ 0`. -/
theorem diskBoundaryNode_self {NB : ℕ} (hNB : NB ≠ 0) : diskBoundaryNode NB NB = 1 := by
  rw [diskBoundaryNode_def, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hNB)]
  simp [circleMap]

/-- Every boundary node `diskBoundaryNode NB j` lies on `Metric.sphere (0 : ℂ) 1`. -/
theorem diskBoundaryNode_mem_sphere (NB j : ℕ) :
    diskBoundaryNode NB j ∈ sphere (0 : ℂ) 1 :=
  circleMap_mem_sphere 0 zero_le_one _

@[simp, grind =]
theorem re_diskBoundaryNode (NB j : ℕ) :
    (diskBoundaryNode NB j).re = Real.cos (2 * Real.pi * (j : ℝ) / (NB : ℝ)) := by
  rw [diskBoundaryNode_def, circleMap_zero_one_eq_cos_add_sin_I]
  simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im]; ring

@[simp, grind =]
theorem im_diskBoundaryNode (NB j : ℕ) :
    (diskBoundaryNode NB j).im = Real.sin (2 * Real.pi * (j : ℝ) / (NB : ℝ)) := by
  rw [diskBoundaryNode_def, circleMap_zero_one_eq_cos_add_sin_I]
  simp only [add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im]; ring

/-- **Equivalence of $1$-indexed and $0$-indexed boundary sums**: for `1 ≤ NB` and `F : ℂ → α` in
an additive commutative monoid, summing `F (diskBoundaryNode NB j)` over `Finset.Icc 1 NB` equals
summing over `Finset.range NB`. -/
theorem sum_Icc_diskBoundaryNode_eq_sum_range {α : Type*} [AddCommMonoid α]
    {NB : ℕ} (hNB : 1 ≤ NB) (F : ℂ → α) :
    ∑ j ∈ Finset.Icc 1 NB, F (diskBoundaryNode NB j) =
      ∑ j ∈ Finset.range NB, F (diskBoundaryNode NB j) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hNB
  have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Ico 1 (m + 1)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
  have hrange : Finset.range (m + 1) = insert 0 (Finset.Ico 1 (m + 1)) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hIcc, hrange, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    diskBoundaryNode_self (Nat.succ_ne_zero m), diskBoundaryNode_zero_index]

/-- Equispaced $N_B$-point trapezoidal approximation to `TauCeti.planarPoissonIntegral`. -/
noncomputable def diskPoissonTrap (NB : ℕ) (g : ℂ → ℝ) (w : ℂ) : ℝ :=
  (1 / (NB : ℝ)) * ∑ j ∈ Finset.range NB,
    ((1 - ‖w‖ ^ 2) / ‖diskBoundaryNode NB j - w‖ ^ 2) * g (diskBoundaryNode NB j)

/-- Definitional unfolding of `Papers.arxiv_2403_13911.diskPoissonTrap`. -/
theorem diskPoissonTrap_def (NB : ℕ) (g : ℂ → ℝ) (w : ℂ) :
    diskPoissonTrap NB g w =
      (1 / (NB : ℝ)) * ∑ j ∈ Finset.range NB,
        ((1 - ‖w‖ ^ 2) / ‖diskBoundaryNode NB j - w‖ ^ 2) * g (diskBoundaryNode NB j) := by rfl

/-- $1$-indexed boundary-sum representation of `Papers.arxiv_2403_13911.diskPoissonTrap` for `1 ≤
NB`. -/
theorem diskPoissonTrap_eq_sum_Icc {NB : ℕ} (hNB : 1 ≤ NB) (g : ℂ → ℝ) (w : ℂ) :
    diskPoissonTrap NB g w =
      (1 / (NB : ℝ)) * ∑ j ∈ Finset.Icc 1 NB,
        ((1 - ‖w‖ ^ 2) / ‖diskBoundaryNode NB j - w‖ ^ 2) * g (diskBoundaryNode NB j) := by
  rw [diskPoissonTrap_def, sum_Icc_diskBoundaryNode_eq_sum_range hNB
    (fun z ↦ ((1 - ‖w‖ ^ 2) / ‖z - w‖ ^ 2) * g z)]

/-- Equispaced $N_B$-point trapezoidal approximation to
`Papers.arxiv_2403_13911.diskElectricFieldX`. -/
noncomputable def diskElectricFieldXTrap (NB : ℕ) (g : ℂ → ℝ) (x y : ℝ) : ℝ :=
  (2 / (NB : ℝ)) * ∑ j ∈ Finset.range NB,
    diskElectricKernelX x y (diskBoundaryNode NB j).re (diskBoundaryNode NB j).im *
      g (diskBoundaryNode NB j)

/-- Definitional unfolding of `Papers.arxiv_2403_13911.diskElectricFieldXTrap`. -/
theorem diskElectricFieldXTrap_def (NB : ℕ) (g : ℂ → ℝ) (x y : ℝ) :
    diskElectricFieldXTrap NB g x y =
      (2 / (NB : ℝ)) * ∑ j ∈ Finset.range NB,
        diskElectricKernelX x y (diskBoundaryNode NB j).re (diskBoundaryNode NB j).im *
          g (diskBoundaryNode NB j) := by rfl

/-- $1$-indexed boundary-sum representation of `Papers.arxiv_2403_13911.diskElectricFieldXTrap`
for
`1 ≤ NB`. -/
theorem diskElectricFieldXTrap_eq_sum_Icc {NB : ℕ} (hNB : 1 ≤ NB) (g : ℂ → ℝ) (x y : ℝ) :
    diskElectricFieldXTrap NB g x y =
      (2 / (NB : ℝ)) * ∑ j ∈ Finset.Icc 1 NB,
        diskElectricKernelX x y (diskBoundaryNode NB j).re (diskBoundaryNode NB j).im *
          g (diskBoundaryNode NB j) := by
  rw [diskElectricFieldXTrap_def, sum_Icc_diskBoundaryNode_eq_sum_range hNB
    (fun z ↦ diskElectricKernelX x y z.re z.im * g z)]

/-- Equispaced $N_B$-point trapezoidal approximation to
`Papers.arxiv_2403_13911.diskElectricFieldY`. -/
noncomputable def diskElectricFieldYTrap (NB : ℕ) (g : ℂ → ℝ) (x y : ℝ) : ℝ :=
  (2 / (NB : ℝ)) * ∑ j ∈ Finset.range NB,
    diskElectricKernelY x y (diskBoundaryNode NB j).re (diskBoundaryNode NB j).im *
      g (diskBoundaryNode NB j)

/-- Definitional unfolding of `Papers.arxiv_2403_13911.diskElectricFieldYTrap`. -/
theorem diskElectricFieldYTrap_def (NB : ℕ) (g : ℂ → ℝ) (x y : ℝ) :
    diskElectricFieldYTrap NB g x y =
      (2 / (NB : ℝ)) * ∑ j ∈ Finset.range NB,
        diskElectricKernelY x y (diskBoundaryNode NB j).re (diskBoundaryNode NB j).im *
          g (diskBoundaryNode NB j) := by rfl

/-- $1$-indexed boundary-sum representation of `Papers.arxiv_2403_13911.diskElectricFieldYTrap`
for
`1 ≤ NB`. -/
theorem diskElectricFieldYTrap_eq_sum_Icc {NB : ℕ} (hNB : 1 ≤ NB) (g : ℂ → ℝ) (x y : ℝ) :
    diskElectricFieldYTrap NB g x y =
      (2 / (NB : ℝ)) * ∑ j ∈ Finset.Icc 1 NB,
        diskElectricKernelY x y (diskBoundaryNode NB j).re (diskBoundaryNode NB j).im *
          g (diskBoundaryNode NB j) := by
  rw [diskElectricFieldYTrap_def, sum_Icc_diskBoundaryNode_eq_sum_range hNB
    (fun z ↦ diskElectricKernelY x y z.re z.im * g z)]

/-- When `F (2 * Real.pi) = F 0` and `1 ≤ NB`, `compositeTrapezoidal F 0 (2 * Real.pi) NB` reduces
to `(2 * Real.pi / NB) * ∑ j ∈ Finset.range NB, F (2 * Real.pi * j / NB)`. -/
theorem compositeTrapezoidal_two_pi_eq_sum_range {F : ℝ → ℝ} (hper : F (2 * Real.pi) = F 0)
    {NB : ℕ} (hNB : 1 ≤ NB) :
    intervalIntegral.compositeTrapezoidal F 0 (2 * Real.pi) NB =
      (2 * Real.pi / (NB : ℝ)) *
        ∑ j ∈ Finset.range NB, F (2 * Real.pi * (j : ℝ) / (NB : ℝ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hNB
  rw [intervalIntegral.compositeTrapezoidal_eq_step_mul_sum_Ico F 0 (2 * Real.pi)
    (Nat.succ_ne_zero m), intervalIntegral.trapezoidalStep_def, sub_zero, hper]
  have havg : (F 0 + F 0) / 2 = F (2 * Real.pi * ((0 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) := by simp
  have hnode : ∀ k : ℕ,
      intervalIntegral.trapezoidalNode 0 (2 * Real.pi) (m + 1) k =
        2 * Real.pi * (k : ℝ) / ((m + 1 : ℕ) : ℝ) := fun k ↦ by
    rw [intervalIntegral.trapezoidalNode_def, intervalIntegral.trapezoidalStep_def]; ring
  simp_rw [hnode]
  have hrange : Finset.range (m + 1) = insert 0 (Finset.Ico 1 (m + 1)) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hrange, Finset.sum_insert (by simp), havg]

/-- **Bridge from `diskPoissonTrap` to `intervalIntegral.compositeTrapezoidal`** for `1 ≤ NB`. -/
theorem diskPoissonTrap_eq_compositeTrapezoidal {NB : ℕ} (hNB : 1 ≤ NB) (g : ℂ → ℝ) (w : ℂ) :
    diskPoissonTrap NB g w =
      (2 * Real.pi)⁻¹ *
        intervalIntegral.compositeTrapezoidal
          (fun θ ↦ ((1 - ‖w‖ ^ 2) / ‖circleMap 0 1 θ - w‖ ^ 2) * g (circleMap 0 1 θ))
          0 (2 * Real.pi) NB := by
  have hp : circleMap 0 1 (2 * Real.pi) = circleMap 0 1 0 := by simpa using periodic_circleMap 0 1 0
  rw [compositeTrapezoidal_two_pi_eq_sum_range (by rw [hp]) hNB, diskPoissonTrap_def]
  simp_rw [diskBoundaryNode_def]
  have hpi : (2 * Real.pi) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  field_simp [hpi]

/-- **Bridge from `diskElectricFieldXTrap` to `intervalIntegral.compositeTrapezoidal`** for
`1 ≤ NB`. -/
theorem diskElectricFieldXTrap_eq_compositeTrapezoidal {NB : ℕ} (hNB : 1 ≤ NB) (g : ℂ → ℝ)
    (x y : ℝ) :
    diskElectricFieldXTrap NB g x y = Real.pi⁻¹ * intervalIntegral.compositeTrapezoidal
      (fun θ ↦ diskElectricKernelX x y (Real.cos θ) (Real.sin θ) * g (circleMap 0 1 θ))
      0 (2 * Real.pi) NB := by
  have hp : circleMap 0 1 (2 * Real.pi) = circleMap 0 1 0 := by simpa using periodic_circleMap 0 1 0
  rw [compositeTrapezoidal_two_pi_eq_sum_range
    (by rw [hp, Real.cos_two_pi, Real.sin_two_pi, Real.cos_zero, Real.sin_zero]) hNB,
    diskElectricFieldXTrap_def]
  simp_rw [re_diskBoundaryNode, im_diskBoundaryNode, diskBoundaryNode_def]
  field_simp [Real.pi_ne_zero]

/-- **Bridge from `diskElectricFieldYTrap` to `intervalIntegral.compositeTrapezoidal`** for
`1 ≤ NB`. -/
theorem diskElectricFieldYTrap_eq_compositeTrapezoidal {NB : ℕ} (hNB : 1 ≤ NB) (g : ℂ → ℝ)
    (x y : ℝ) :
    diskElectricFieldYTrap NB g x y = Real.pi⁻¹ * intervalIntegral.compositeTrapezoidal
      (fun θ ↦ diskElectricKernelY x y (Real.cos θ) (Real.sin θ) * g (circleMap 0 1 θ))
      0 (2 * Real.pi) NB := by
  have hp : circleMap 0 1 (2 * Real.pi) = circleMap 0 1 0 := by simpa using periodic_circleMap 0 1 0
  rw [compositeTrapezoidal_two_pi_eq_sum_range
    (by rw [hp, Real.cos_two_pi, Real.sin_two_pi, Real.cos_zero, Real.sin_zero]) hNB,
    diskElectricFieldYTrap_def]
  simp_rw [re_diskBoundaryNode, im_diskBoundaryNode, diskBoundaryNode_def]
  field_simp [Real.pi_ne_zero]

private lemma tendsto_compositeTrapezoidal_two_pi {F : ℝ → ℝ}
    (hF : ContinuousOn F (Icc 0 (2 * Real.pi))) :
    Tendsto (fun n ↦ intervalIntegral.compositeTrapezoidal F 0 (2 * Real.pi) n) atTop
      (𝓝 (∫ θ in (0 : ℝ)..(2 * Real.pi), F θ)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  have h2pi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  obtain ⟨δ, hδ, huc⟩ :=
    Metric.uniformContinuousOn_iff.mp (isCompact_Icc.uniformContinuousOn_of_continuous hF)
      (ε / (4 * Real.pi)) (div_pos hε (by positivity))
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * Real.pi / δ)
  refine ⟨max N₀ 1, fun n hn ↦ ?_⟩
  have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right N₀ 1).trans hn)
  have hn_ne : n ≠ 0 := hn_pos.ne'
  have hstep_lt : intervalIntegral.trapezoidalStep 0 (2 * Real.pi) n < δ := by
    rw [intervalIntegral.trapezoidalStep_def, sub_zero, div_lt_iff₀ (Nat.cast_pos.mpr hn_pos)]
    linarith [(div_lt_iff₀ hδ).mp (hN₀.trans_le (Nat.cast_le.mpr ((le_max_left N₀ 1).trans hn)))]
  let x : ℕ → ℝ := intervalIntegral.trapezoidalNode 0 (2 * Real.pi) n
  have hsub : ∀ k < n, Icc (x k) (x (k + 1)) ⊆ Icc 0 (2 * Real.pi) := fun k hk ↦
    Icc_subset_Icc (intervalIntegral.trapezoidalNode_mem_Icc h2pi.le hn_ne hk.le).1
      (intervalIntegral.trapezoidalNode_mem_Icc h2pi.le hn_ne hk).2
  have hsplit : ∫ θ in (0 : ℝ)..(2 * Real.pi), F θ =
      ∑ k ∈ Finset.range n, ∫ θ in x k..x (k + 1), F θ := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (a := x) (n := n) (f := F)
      fun k hk ↦ (hF.mono (hsub k hk)).intervalIntegrable_of_Icc (μ := volume)
        (intervalIntegral.trapezoidalNode_mono h2pi.le n (Nat.le_succ k))
    simpa only [x, intervalIntegral.trapezoidalNode_zero,
      intervalIntegral.trapezoidalNode_self 0 (2 * Real.pi) hn_ne] using h.symm
  rw [Real.dist_eq, abs_sub_comm, hsplit, intervalIntegral.compositeTrapezoidal_def,
    ← Finset.sum_sub_distrib]
  have hpanel : ∀ k ∈ Finset.range n,
      |(∫ θ in x k..x (k + 1), F θ) - intervalIntegral.trapezoidalRule F (x k) (x (k + 1))| ≤
        intervalIntegral.trapezoidalStep 0 (2 * Real.pi) n * (ε / (4 * Real.pi)) := by
    intro k hk
    have hk_lt : k < n := Finset.mem_range.mp hk
    have hle : x k ≤ x (k + 1) := intervalIntegral.trapezoidalNode_mono h2pi.le n (Nat.le_succ k)
    have htrap_eq : intervalIntegral.trapezoidalRule F (x k) (x (k + 1)) =
        ∫ _θ in x k..x (k + 1), (F (x k) + F (x (k + 1))) / 2 := by
      rw [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.trapezoidalRule_def]; ring
    have hintF : IntervalIntegrable F volume (x k) (x (k + 1)) :=
      (hF.mono (hsub k hk_lt)).intervalIntegrable_of_Icc hle
    rw [htrap_eq, ← intervalIntegral.integral_sub hintF intervalIntegrable_const]
    refine (intervalIntegral.abs_integral_le_integral_abs hle).trans
      ((intervalIntegral.integral_mono_on (g := fun _ ↦ ε / (4 * Real.pi)) hle
        (hintF.sub intervalIntegrable_const).abs intervalIntegrable_const fun θ hθ ↦ ?_).trans_eq
        ?_)
    · have hlen := intervalIntegral.trapezoidalNode_succ_sub 0 (2 * Real.pi) n k
      have hsub_k := hsub k hk_lt
      have hF1 : |F θ - F (x k)| < ε / (4 * Real.pi) := by
        refine Real.dist_eq _ _ ▸ huc θ (hsub_k hθ) (x k) (hsub_k ⟨le_rfl, hle⟩) ?_
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hθ.1)]; linarith [hθ.2]
      have hF2 : |F θ - F (x (k + 1))| < ε / (4 * Real.pi) := by
        refine Real.dist_eq _ _ ▸ huc θ (hsub_k hθ) (x (k + 1)) (hsub_k ⟨hle, le_rfl⟩) ?_
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hθ.2)]; linarith [hθ.1]
      rw [show F θ - (F (x k) + F (x (k + 1))) / 2 =
          (F θ - F (x k)) / 2 + (F θ - F (x (k + 1))) / 2 by ring]
      refine (abs_add_le _ _).trans ?_; rw [abs_div, abs_div, abs_two]; linarith
    · rw [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.trapezoidalNode_succ_sub]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ((Finset.sum_le_sum hpanel).trans_lt ?_)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    intervalIntegral.trapezoidalStep_def, sub_zero]
  have heq : (n : ℝ) * (2 * Real.pi / (n : ℝ) * (ε / (4 * Real.pi))) = ε / 2 := by
    field_simp [hn_ne, Real.pi_ne_zero]; ring
  exact heq.trans_lt (half_lt_self hε)

private lemma tendsto_const_mul_trap {Q : ℕ → ℝ} {c : ℝ} {K g_θ : ℝ → ℝ}
    (hK : ContinuousOn K (Icc 0 (2 * Real.pi))) (hg : ContinuousOn g_θ (Icc 0 (2 * Real.pi)))
    (heq : ∀ NB ≥ 1, Q NB = c *
      intervalIntegral.compositeTrapezoidal (fun θ ↦ K θ * g_θ θ) 0 (2 * Real.pi) NB) :
    Tendsto Q atTop (𝓝 (c * ∫ θ in (0 : ℝ)..(2 * Real.pi), K θ * g_θ θ)) := by
  refine ((tendsto_compositeTrapezoidal_two_pi (hK.mul hg)).const_mul c).congr' ?_
  filter_upwards [Filter.Ici_mem_atTop 1] with NB hNB using (heq NB hNB).symm

private lemma exists_sq_error_const_mul_trap {Q : ℕ → ℝ} {c : ℝ} (hc : 0 < c) {H : ℝ → ℝ}
    (hH : ContDiff ℝ 2 H)
    (heq : ∀ NB ≥ 1, Q NB = c * intervalIntegral.compositeTrapezoidal H 0 (2 * Real.pi) NB) :
    ∃ C ≥ 0, ∀ NB ≥ 1, |(c * ∫ θ in (0 : ℝ)..(2 * Real.pi), H θ) - Q NB| ≤ C / (NB : ℝ) ^ 2 := by
  have h1 : ContDiff ℝ 1 (deriv H) :=
    (contDiff_succ_iff_deriv.mp ((show (2 : WithTop ℕ∞) = 1 + 1 by norm_num) ▸ hH)).2.2
  have h2_cont : Continuous (deriv (deriv H)) := (contDiff_one_iff_deriv.mp h1).2
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_bound_of_continuousOn
    h2_cont.continuousOn
  refine ⟨c * (max B 0 * (2 * Real.pi) ^ 3 / 12), by positivity, fun NB hNB ↦ ?_⟩
  have hle := intervalIntegral.abs_integral_sub_compositeTrapezoidal_le Real.two_pi_pos.le
    (Nat.succ_le_iff.mp hNB) (fun θ _ ↦ (hH.differentiable two_ne_zero θ).hasDerivAt)
    (fun θ _ ↦ (h1.differentiable one_ne_zero θ).hasDerivAt)
    (h2_cont.intervalIntegrable 0 (2 * Real.pi))
    fun θ hθ ↦ (Real.norm_eq_abs _ ▸ hB θ hθ).trans (le_max_left B 0)
  rw [heq NB hNB, ← mul_sub, abs_mul, abs_of_pos hc, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa only [sub_zero, div_div] using hle) hc.le

private lemma planarPoissonIntegral_zero_one_eq (g : ℂ → ℝ) (w : ℂ) :
    TauCeti.planarPoissonIntegral g 0 1 w =
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((1 - ‖w‖ ^ 2) / ‖circleMap 0 1 θ - w‖ ^ 2) * g (circleMap 0 1 θ) := by
  rw [TauCeti.planarPoissonIntegral_def, Real.circleAverage_def, smul_eq_mul]
  exact congrArg ((2 * Real.pi)⁻¹ * ·) (intervalIntegral.integral_congr fun θ _ ↦
    by simp [poissonKernel_def])

/-- **Convergence of `diskPoissonTrap`**: for any `g : ℂ → ℝ` continuous on the unit circle and
`w ∈ Metric.ball (0 : ℂ) 1`, `diskPoissonTrap NB g w` converges to
`TauCeti.planarPoissonIntegral g 0 1 w`. -/
theorem tendsto_diskPoissonTrap {g : ℂ → ℝ} (hg : ContinuousOn g (sphere (0 : ℂ) 1))
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    Tendsto (fun NB ↦ diskPoissonTrap NB g w) atTop
      (𝓝 (TauCeti.planarPoissonIntegral g 0 1 w)) := by
  have hne : ∀ θ : ℝ, ‖circleMap 0 1 θ - w‖ ^ 2 ≠ 0 := fun θ ↦
    pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h ↦
      (mem_ball_zero_iff.mp hw).ne (by simp [← h])))
  rw [planarPoissonIntegral_zero_one_eq]
  exact tendsto_const_mul_trap
    (ContinuousOn.div continuousOn_const
      (((continuous_circleMap 0 1).sub continuous_const).norm.pow 2).continuousOn fun θ _ ↦ hne θ)
    (hg.comp (continuous_circleMap 0 1).continuousOn
      fun θ _ ↦ circleMap_mem_sphere 0 zero_le_one θ)
    fun _ hNB ↦ diskPoissonTrap_eq_compositeTrapezoidal hNB g w

/-- **Convergence of `diskElectricFieldXTrap`** for `g` continuous on the unit circle and
`x ^ 2 + y ^ 2 < 1`. -/
theorem tendsto_diskElectricFieldXTrap {g : ℂ → ℝ} (hg : ContinuousOn g (sphere (0 : ℂ) 1))
    {x y : ℝ} (hxy : x ^ 2 + y ^ 2 < 1) :
    Tendsto (fun NB ↦ diskElectricFieldXTrap NB g x y) atTop
      (𝓝 (diskElectricFieldX g x y)) := by
  rw [diskElectricFieldX_def]
  refine tendsto_const_mul_trap ?_ (hg.comp (continuous_circleMap 0 1).continuousOn
    fun θ _ ↦ circleMap_mem_sphere 0 zero_le_one θ)
    fun _ hNB ↦ diskElectricFieldXTrap_eq_compositeTrapezoidal hNB g x y
  simp only [diskElectricKernelX_def]
  exact ContinuousOn.div (by fun_prop) (by fun_prop) fun θ _ ↦
    pow_ne_zero 2 (cos_sub_sq_add_sin_sub_sq_ne_zero hxy θ)

/-- **Convergence of `diskElectricFieldYTrap`** for `g` continuous on the unit circle and
`x ^ 2 + y ^ 2 < 1`. -/
theorem tendsto_diskElectricFieldYTrap {g : ℂ → ℝ} (hg : ContinuousOn g (sphere (0 : ℂ) 1))
    {x y : ℝ} (hxy : x ^ 2 + y ^ 2 < 1) :
    Tendsto (fun NB ↦ diskElectricFieldYTrap NB g x y) atTop
      (𝓝 (diskElectricFieldY g x y)) := by
  rw [diskElectricFieldY_def]
  refine tendsto_const_mul_trap ?_ (hg.comp (continuous_circleMap 0 1).continuousOn
    fun θ _ ↦ circleMap_mem_sphere 0 zero_le_one θ)
    fun _ hNB ↦ diskElectricFieldYTrap_eq_compositeTrapezoidal hNB g x y
  simp only [diskElectricKernelY_def]
  exact ContinuousOn.div (by fun_prop) (by fun_prop) fun θ _ ↦
    pow_ne_zero 2 (cos_sub_sq_add_sin_sub_sq_ne_zero hxy θ)

/-- **Second-order $O(N_B^{-2})$ error bound for `diskPoissonTrap`** when `θ ↦ g (circleMap 0 1 θ)`
is $C^2$ and `w ∈ Metric.ball (0 : ℂ) 1`. -/
theorem exists_sq_error_bound_diskPoissonTrap {g : ℂ → ℝ}
    (hg : ContDiff ℝ 2 (fun θ : ℝ ↦ g (circleMap 0 1 θ)))
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ∃ C ≥ 0, ∀ NB ≥ 1,
      |TauCeti.planarPoissonIntegral g 0 1 w - diskPoissonTrap NB g w| ≤ C / (NB : ℝ) ^ 2 := by
  have hden_ne : ∀ θ : ℝ, ‖circleMap 0 1 θ - w‖ ^ 2 ≠ 0 := fun θ ↦
    pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h ↦
      (mem_ball_zero_iff.mp hw).ne (by simp [← h])))
  have hker : ContDiff ℝ 2 (fun θ : ℝ ↦ (1 - ‖w‖ ^ 2) / ‖circleMap 0 1 θ - w‖ ^ 2) := by
    refine contDiff_const.div ((contDiff_norm_sq ℝ).comp ?_) hden_ne
    simp only [circleMap_zero_one_eq_cos_add_sin_I, ← Complex.ofRealCLM_apply]; fun_prop
  rw [planarPoissonIntegral_zero_one_eq]
  exact exists_sq_error_const_mul_trap (inv_pos.mpr Real.two_pi_pos) (hker.mul hg)
    fun _ hNB ↦ diskPoissonTrap_eq_compositeTrapezoidal hNB g w

/-- **Second-order $O(N_B^{-2})$ error bound for `diskElectricFieldXTrap`** when
`θ ↦ g (circleMap 0 1 θ)` is $C^2$ and `x ^ 2 + y ^ 2 < 1`. -/
theorem exists_sq_error_bound_diskElectricFieldXTrap {g : ℂ → ℝ}
    (hg : ContDiff ℝ 2 (fun θ : ℝ ↦ g (circleMap 0 1 θ)))
    {x y : ℝ} (hxy : x ^ 2 + y ^ 2 < 1) :
    ∃ C ≥ 0, ∀ NB ≥ 1,
      |diskElectricFieldX g x y - diskElectricFieldXTrap NB g x y| ≤ C / (NB : ℝ) ^ 2 := by
  have hker : ContDiff ℝ 2 (fun θ : ℝ ↦ diskElectricKernelX x y (Real.cos θ) (Real.sin θ)) := by
    simp only [diskElectricKernelX_def]
    exact ContDiff.div (by fun_prop) (by fun_prop) fun θ ↦
      pow_ne_zero 2 (cos_sub_sq_add_sin_sub_sq_ne_zero hxy θ)
  rw [diskElectricFieldX_def]
  exact exists_sq_error_const_mul_trap (inv_pos.mpr Real.pi_pos) (hker.mul hg)
    fun _ hNB ↦ diskElectricFieldXTrap_eq_compositeTrapezoidal hNB g x y

/-- **Second-order $O(N_B^{-2})$ error bound for `diskElectricFieldYTrap`** when
`θ ↦ g (circleMap 0 1 θ)` is $C^2$ and `x ^ 2 + y ^ 2 < 1`. -/
theorem exists_sq_error_bound_diskElectricFieldYTrap {g : ℂ → ℝ}
    (hg : ContDiff ℝ 2 (fun θ : ℝ ↦ g (circleMap 0 1 θ)))
    {x y : ℝ} (hxy : x ^ 2 + y ^ 2 < 1) :
    ∃ C ≥ 0, ∀ NB ≥ 1,
      |diskElectricFieldY g x y - diskElectricFieldYTrap NB g x y| ≤ C / (NB : ℝ) ^ 2 := by
  have hker : ContDiff ℝ 2 (fun θ : ℝ ↦ diskElectricKernelY x y (Real.cos θ) (Real.sin θ)) := by
    simp only [diskElectricKernelY_def]
    exact ContDiff.div (by fun_prop) (by fun_prop) fun θ ↦
      pow_ne_zero 2 (cos_sub_sq_add_sin_sub_sq_ne_zero hxy θ)
  rw [diskElectricFieldY_def]
  exact exists_sq_error_const_mul_trap (inv_pos.mpr Real.pi_pos) (hker.mul hg)
    fun _ hNB ↦ diskElectricFieldYTrap_eq_compositeTrapezoidal hNB g x y

/-- Manufactured harmonic benchmark potential $u(z) = (\mathrm{Re}\,z)^2 - (\mathrm{Im}\,z)^2 + 2$.
-/
def manufacturedHarmonic2D (z : ℂ) : ℝ :=
  z.re ^ 2 - z.im ^ 2 + 2

/-- Definitional unfolding of `Papers.arxiv_2403_13911.manufacturedHarmonic2D`. -/
theorem manufacturedHarmonic2D_def (z : ℂ) :
    manufacturedHarmonic2D z = z.re ^ 2 - z.im ^ 2 + 2 := by rfl

@[simp, grind =]
theorem manufacturedHarmonic2D_ofReal_add_mul_I (x y : ℝ) :
    manufacturedHarmonic2D ((x : ℂ) + (y : ℂ) * Complex.I) = x ^ 2 - y ^ 2 + 2 := by
  simp [manufacturedHarmonic2D_def]

/-- `Papers.arxiv_2403_13911.manufacturedHarmonic2D` is the real part of $z \mapsto z^2 + 2$. -/
theorem manufacturedHarmonic2D_eq_re_sq_add_two (z : ℂ) :
    manufacturedHarmonic2D z = (z ^ 2 + 2).re := by
  simp [manufacturedHarmonic2D_def, sq]

private lemma laplacian_clm_eq_zero (L : ℂ →L[ℝ] ℝ) (z : ℂ) : Δ (⇑L) z = 0 := by
  have h1 : fderiv ℝ (⇑L) = fun _ : ℂ ↦ L := funext fun _ ↦ L.fderiv
  rw [TauCeti.laplacian_eq_traceL, h1]
  simp [fderiv_fun_const]

/-- **Harmonicity of the manufactured benchmark**: `manufacturedHarmonic2D` is harmonic on `ℂ`. -/
theorem harmonicOnNhd_manufacturedHarmonic2D :
    HarmonicOnNhd manufacturedHarmonic2D Set.univ := by
  let reSq : ℂ → ℝ := fun w ↦ Complex.reCLM w * Complex.reCLM w
  let imSq : ℂ → ℝ := fun w ↦ Complex.imCLM w * Complex.imCLM w
  have hfun : manufacturedHarmonic2D = (reSq - imSq) + fun _ : ℂ ↦ (2 : ℝ) := by
    ext w; simp [manufacturedHarmonic2D_def, reSq, imSq, sq]
  have hre_cd : ContDiff ℝ 2 reSq := Complex.reCLM.contDiff.mul Complex.reCLM.contDiff
  have him_cd : ContDiff ℝ 2 imSq := Complex.imCLM.contDiff.mul Complex.imCLM.contDiff
  have hcd : ContDiff ℝ 2 manufacturedHarmonic2D := hfun ▸ (hre_cd.sub him_cd).add contDiff_const
  refine fun _ _ ↦ ⟨hcd.contDiffAt, Eventually.of_forall fun z ↦ ?_⟩
  have hΔre : Δ reSq z = 2 := by
    simpa [reSq, laplacian_clm_eq_zero, Complex.reCLM.fderiv] using
      Complex.reCLM.contDiff.contDiffAt.laplacian_fun_mul_complex
        Complex.reCLM.contDiff.contDiffAt (x := z)
  have hΔim : Δ imSq z = 2 := by
    simpa [imSq, laplacian_clm_eq_zero, Complex.imCLM.fderiv] using
      Complex.imCLM.contDiff.contDiffAt.laplacian_fun_mul_complex
        Complex.imCLM.contDiff.contDiffAt (x := z)
  have hsub_cd : ContDiffAt ℝ 2 (reSq - imSq) z := hre_cd.contDiffAt.sub him_cd.contDiffAt
  have hconst_cd : ContDiffAt ℝ 2 (fun _ : ℂ ↦ (2 : ℝ)) z := contDiff_const.contDiffAt
  rw [Pi.zero_apply, hfun, hsub_cd.laplacian_add hconst_cd,
    hre_cd.contDiffAt.laplacian_sub him_cd.contDiffAt,
    hΔre, hΔim, laplacian_const, Pi.zero_apply, sub_self, add_zero]

/-- Boundary parameterization identity for `manufacturedHarmonic2D` at $(\sin\theta, \cos\theta)$.
-/
theorem manufacturedHarmonic2D_sin_add_cos_I (θ : ℝ) :
    manufacturedHarmonic2D (Real.sin θ + Real.cos θ * Complex.I) =
      Real.sin θ ^ 2 - Real.cos θ ^ 2 + 2 := by
  exact_mod_cast manufacturedHarmonic2D_ofReal_add_mul_I (Real.sin θ) (Real.cos θ)

/-- **Exact Poisson-integral recovery of `manufacturedHarmonic2D`** on `Metric.ball (0 : ℂ) 1`. -/
theorem planarPoissonIntegral_manufacturedHarmonic2D {x y : ℝ} (hxy : x ^ 2 + y ^ 2 < 1) :
    TauCeti.planarPoissonIntegral manufacturedHarmonic2D 0 1 (x + y * Complex.I) =
      x ^ 2 - y ^ 2 + 2 := by
  have hcl : HarmonicContOnCl manufacturedHarmonic2D (ball (0 : ℂ) 1) :=
    (harmonicOnNhd_manufacturedHarmonic2D.mono (subset_univ _)).harmonicContOnCl
  rw [← eq_planarPoissonIntegral_of_harmonicContOnCl hcl (ofReal_add_mul_I_mem_ball_one hxy)]
  exact_mod_cast manufacturedHarmonic2D_ofReal_add_mul_I x y

/-- **Exact horizontal electric field of `manufacturedHarmonic2D`** on `Metric.ball (0 : ℂ) 1`. -/
theorem diskElectricFieldX_manufacturedHarmonic2D {x y : ℝ} (hxy : x ^ 2 + y ^ 2 < 1) :
    diskElectricFieldX manufacturedHarmonic2D x y = -2 * x := by
  have hd1 := hasDerivAt_planarPoissonIntegral_x
    (harmonicOnNhd_manufacturedHarmonic2D.continuousOn.mono (subset_univ _)) hxy
  have heq : (fun x' : ℝ ↦
        TauCeti.planarPoissonIntegral manufacturedHarmonic2D 0 1 (x' + y * Complex.I))
      =ᶠ[𝓝 x] (fun x' : ℝ ↦ x' ^ 2 - y ^ 2 + 2) := by
    filter_upwards [(isOpen_lt ((continuous_pow 2).add continuous_const) continuous_const).mem_nhds
      hxy] with _ hx' using planarPoissonIntegral_manufacturedHarmonic2D hx'
  have hd2 : HasDerivAt (fun x' : ℝ ↦ x' ^ 2 - y ^ 2 + 2) (2 * x) x := by
    convert (((hasDerivAt_pow 2 x).sub_const (y ^ 2)).add_const 2) using 1; ring
  linarith [(hd1.congr_of_eventuallyEq heq.symm).unique hd2]

/-- **Exact vertical electric field of `manufacturedHarmonic2D`** on `Metric.ball (0 : ℂ) 1`. -/
theorem diskElectricFieldY_manufacturedHarmonic2D {x y : ℝ} (hxy : x ^ 2 + y ^ 2 < 1) :
    diskElectricFieldY manufacturedHarmonic2D x y = 2 * y := by
  have hd1 := hasDerivAt_planarPoissonIntegral_y
    (harmonicOnNhd_manufacturedHarmonic2D.continuousOn.mono (subset_univ _)) hxy
  have heq : (fun y' : ℝ ↦
        TauCeti.planarPoissonIntegral manufacturedHarmonic2D 0 1 (x + y' * Complex.I))
      =ᶠ[𝓝 y] (fun y' : ℝ ↦ x ^ 2 - y' ^ 2 + 2) := by
    filter_upwards [(isOpen_lt (continuous_const.add (continuous_pow 2)) continuous_const).mem_nhds
      hxy] with _ hy' using planarPoissonIntegral_manufacturedHarmonic2D hy'
  have hd2 : HasDerivAt (fun y' : ℝ ↦ x ^ 2 - y' ^ 2 + 2) (-2 * y) y := by
    convert (((hasDerivAt_pow 2 y).const_sub (x ^ 2)).add_const 2) using 1; ring
  linarith [(hd1.congr_of_eventuallyEq heq.symm).unique hd2]

/-! ### 4. Harmonic Mean-Value Boundary Reduction for Mollified Potentials -/

/-- A continuous radially symmetric unit-mass particle shape function `S : ℂ → ℝ` supported inside
`Metric.ball (0 : ℂ) R` (`0 < R`). -/
def IsRadialNormalizedShape (R : ℝ) (S : ℂ → ℝ) : Prop :=
  0 < R ∧ Continuous S ∧ (∃ s : ℝ → ℝ, ∀ z : ℂ, S z = s ‖z‖) ∧
    Function.support S ⊆ ball (0 : ℂ) R ∧ ∫ z : ℂ, S z = 1

/-- Definitional unfolding of `Papers.arxiv_2403_13911.IsRadialNormalizedShape`. -/
theorem isRadialNormalizedShape_def (R : ℝ) (S : ℂ → ℝ) :
    IsRadialNormalizedShape R S =
      (0 < R ∧ Continuous S ∧ (∃ s : ℝ → ℝ, ∀ z : ℂ, S z = s ‖z‖) ∧
        Function.support S ⊆ ball (0 : ℂ) R ∧ ∫ z : ℂ, S z = 1) := by rfl

@[simp, grind =]
theorem isRadialNormalizedShape_iff {R : ℝ} {S : ℂ → ℝ} :
    IsRadialNormalizedShape R S ↔
      0 < R ∧ Continuous S ∧ (∃ s : ℝ → ℝ, ∀ z : ℂ, S z = s ‖z‖) ∧
        Function.support S ⊆ ball (0 : ℂ) R ∧ ∫ z : ℂ, S z = 1 := by rfl

namespace IsRadialNormalizedShape

theorem pos {R : ℝ} {S : ℂ → ℝ} (hS : IsRadialNormalizedShape R S) : 0 < R := hS.1
theorem continuous {R : ℝ} {S : ℂ → ℝ} (hS : IsRadialNormalizedShape R S) : Continuous S := hS.2.1
theorem exists_radial {R : ℝ} {S : ℂ → ℝ} (hS : IsRadialNormalizedShape R S) :
    ∃ s : ℝ → ℝ, ∀ z : ℂ, S z = s ‖z‖ := hS.2.2.1
theorem support_subset {R : ℝ} {S : ℂ → ℝ} (hS : IsRadialNormalizedShape R S) :
    Function.support S ⊆ ball (0 : ℂ) R := hS.2.2.2.1
theorem integral_eq_one {R : ℝ} {S : ℂ → ℝ} (hS : IsRadialNormalizedShape R S) :
    ∫ z : ℂ, S z = 1 := hS.2.2.2.2

theorem hasCompactSupport {R : ℝ} {S : ℂ → ℝ} (hS : IsRadialNormalizedShape R S) :
    HasCompactSupport S :=
  (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset (isClosed_tsupport S)
    ((closure_mono hS.support_subset).trans closure_ball_subset_closedBall)

theorem integrable {R : ℝ} {S : ℂ → ℝ} (hS : IsRadialNormalizedShape R S) :
    Integrable S volume :=
  hS.continuous.integrable_of_hasCompactSupport hS.hasCompactSupport

theorem neg_eq {R : ℝ} {S : ℂ → ℝ} (hS : IsRadialNormalizedShape R S) (z : ℂ) :
    S (-z) = S z := by
  obtain ⟨s, hs⟩ := hS.exists_radial; rw [hs (-z), hs z, norm_neg]

end IsRadialNormalizedShape

private noncomputable def rawRadialBump (R : ℝ) (z : ℂ) : ℝ :=
  Real.smoothTransition (4 * ((R / 2) ^ 2 - ‖z‖ ^ 2) / (3 * (R / 2) ^ 2))

private lemma contDiff_rawRadialBump (R : ℝ) {n : ℕ∞} : ContDiff ℝ n (rawRadialBump R) :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul (contDiff_const.sub (contDiff_norm_sq ℝ))).div_const (3 * (R / 2) ^ 2))

private lemma support_rawRadialBump {R : ℝ} (hR : 0 < R) :
    Function.support (rawRadialBump R) = ball (0 : ℂ) (R / 2) := by
  ext z
  rw [Function.mem_support, ne_eq, rawRadialBump, Real.smoothTransition.zero_iff_nonpos, not_le,
    mem_ball_zero_iff, div_pos_iff_of_pos_right (by positivity : 0 < 3 * (R / 2) ^ 2),
    mul_pos_iff_of_pos_left (by norm_num : (0 : ℝ) < 4), sub_pos]
  exact ⟨fun h ↦ by nlinarith [norm_nonneg z], fun h ↦ by nlinarith [norm_nonneg z]⟩

private lemma integral_rawRadialBump_pos {R : ℝ} (hR : 0 < R) :
    0 < ∫ z : ℂ, rawRadialBump R z := by
  have hcs : HasCompactSupport (rawRadialBump R) :=
    (isCompact_closedBall (0 : ℂ) (R / 2)).of_isClosed_subset (isClosed_tsupport _)
      (by rw [tsupport, support_rawRadialBump hR]; exact closure_ball_subset_closedBall)
  have hnn : (0 : ℂ → ℝ) ≤ rawRadialBump R := fun _ ↦ Real.smoothTransition.nonneg _
  rw [integral_pos_iff_support_of_nonneg hnn
    ((contDiff_rawRadialBump R (n := 0)).continuous.integrable_of_hasCompactSupport hcs),
    support_rawRadialBump hR]
  exact Metric.measure_ball_pos volume 0 (half_pos hR)

/-- Concrete $C^\infty$ radially symmetric unit-mass shape function supported in
`Metric.closedBall (0 : ℂ) (R / 2) ⊆ Metric.ball (0 : ℂ) R` for `0 < R`. -/
noncomputable def radialSmoothShape (R : ℝ) (z : ℂ) : ℝ :=
  (∫ w : ℂ, Real.smoothTransition (4 * ((R / 2) ^ 2 - ‖w‖ ^ 2) / (3 * (R / 2) ^ 2)))⁻¹ *
    Real.smoothTransition (4 * ((R / 2) ^ 2 - ‖z‖ ^ 2) / (3 * (R / 2) ^ 2))

/-- Definitional unfolding of `Papers.arxiv_2403_13911.radialSmoothShape`. -/
theorem radialSmoothShape_def (R : ℝ) (z : ℂ) :
    radialSmoothShape R z =
      (∫ w : ℂ, Real.smoothTransition (4 * ((R / 2) ^ 2 - ‖w‖ ^ 2) / (3 * (R / 2) ^ 2)))⁻¹ *
        Real.smoothTransition (4 * ((R / 2) ^ 2 - ‖z‖ ^ 2) / (3 * (R / 2) ^ 2)) := by rfl

/-- `Papers.arxiv_2403_13911.radialSmoothShape R` is smooth of class $C^\infty$ on `ℂ`. -/
theorem contDiff_radialSmoothShape (R : ℝ) : ContDiff ℝ ∞ (radialSmoothShape R) :=
  contDiff_const.mul (contDiff_rawRadialBump R (n := ⊤))

/-- For `0 < R`, `tsupport (radialSmoothShape R) ⊆ Metric.ball (0 : ℂ) R`. -/
theorem tsupport_radialSmoothShape_subset_ball {R : ℝ} (hR : 0 < R) :
    tsupport (radialSmoothShape R) ⊆ ball (0 : ℂ) R := by
  have hint_ne :
      (∫ w : ℂ, Real.smoothTransition (4 * ((R / 2) ^ 2 - ‖w‖ ^ 2) / (3 * (R / 2) ^ 2))) ≠ 0 :=
    (integral_rawRadialBump_pos hR).ne'
  have hsupp : Function.support (radialSmoothShape R) = ball (0 : ℂ) (R / 2) := by
    rw [← support_rawRadialBump hR]
    ext z; simp [radialSmoothShape, rawRadialBump, hint_ne]
  rw [tsupport, hsupp]
  exact closure_ball_subset_closedBall.trans (closedBall_subset_ball (half_lt_self hR))

/-- **Non-vacuity of `IsRadialNormalizedShape`**: for every `0 < R`, `radialSmoothShape R` is a
radially symmetric normalized shape function supported in `Metric.ball (0 : ℂ) R`. -/
theorem isRadialNormalizedShape_radialSmoothShape {R : ℝ} (hR : 0 < R) :
    IsRadialNormalizedShape R (radialSmoothShape R) := by
  have hint_pos : 0 < ∫ w : ℂ, rawRadialBump R w := integral_rawRadialBump_pos hR
  refine ⟨hR, (contDiff_radialSmoothShape R).continuous,
    ⟨fun r ↦ (∫ w : ℂ, rawRadialBump R w)⁻¹ *
      Real.smoothTransition (4 * ((R / 2) ^ 2 - r ^ 2) / (3 * (R / 2) ^ 2)), fun _ ↦ rfl⟩,
    (subset_tsupport _).trans (tsupport_radialSmoothShape_subset_ball hR), ?_⟩
  change ∫ z : ℂ, (∫ w : ℂ, rawRadialBump R w)⁻¹ * rawRadialBump R z = 1
  rw [integral_const_mul, inv_mul_cancel₀ hint_pos.ne']

/-- **Harmonic mean-value convolution theorem (closed-disk version)**: if `S` is a radial
normalized shape function of radius `R` and `h : ℂ → ℝ` is harmonic on a neighborhood of
`Metric.closedBall x R`, then `(h ⋆ S) x = h x`. -/
theorem harmonic_convolution_radialShape_eq_closedBall {R : ℝ} {S h : ℂ → ℝ} {x : ℂ}
    (hS : IsRadialNormalizedShape R S) (hh : HarmonicOnNhd h (closedBall x R)) :
    (h ⋆ S) x = h x := by
  obtain ⟨s, hs⟩ := hS.exists_radial
  have hR : 0 < R := hS.pos
  have hann : {z : ℂ | 0 ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ R} = closedBall (0 : ℂ) R := by ext z; simp
  have hconv_eq : (h ⋆ S) x = ∫ y in closedBall (0 : ℂ) R, h (x + y) * S y := by
    rw [convolution_eq_swap, ← integral_neg_eq_self]
    simp only [sub_neg_eq_add, ContinuousLinearMap.lsmul_apply, smul_eq_mul, hS.neg_eq]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_).symm
    rw [Function.notMem_support.mp
      (fun hm ↦ hy (ball_subset_closedBall (hS.support_subset hm))), mul_zero]
  have hint1_eq : ∫ y in closedBall (0 : ℂ) R, S y = 1 := by
    rw [← hS.integral_eq_one]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦
      Function.notMem_support.mp fun hm ↦ hy (ball_subset_closedBall (hS.support_subset hm))
  have hh_cont : ContinuousOn (fun y : ℂ ↦ h (x + y) * S y) (closedBall (0 : ℂ) R) :=
    (hh.continuousOn.comp (continuous_const.add continuous_id).continuousOn fun y hy ↦ by
      simpa [mem_closedBall, dist_eq_norm] using mem_closedBall_zero_iff.mp hy).mul
      hS.continuous.continuousOn
  have hpolar_h := TauCeti.integral_annulus_eq_integral_circleMap (z₀ := (0 : ℂ)) le_rfl hR.le
    (by simpa only [hann] using hh_cont)
  have hpolar_S := TauCeti.integral_annulus_eq_integral_circleMap (z₀ := (0 : ℂ)) le_rfl hR.le
    (by simpa only [hann] using hS.continuous.continuousOn)
  rw [hann] at hpolar_h hpolar_S
  have hslice_S : ∀ r ∈ uIoc (0 : ℝ) R,
      r • ∫ θ in -Real.pi..Real.pi, S (circleMap 0 r θ) = 2 * Real.pi * r * S (r : ℂ) := by
    intro r _
    have hconst : ∀ θ : ℝ, S (circleMap 0 r θ) = S (r : ℂ) := fun θ ↦ by
      rw [hs, hs, norm_circleMap_zero, Complex.norm_real, Real.norm_eq_abs]
    simp_rw [hconst, intervalIntegral.integral_const, smul_eq_mul]; ring
  have hslice_h : ∀ r ∈ uIoc (0 : ℝ) R,
      r • ∫ θ in -Real.pi..Real.pi, h (x + circleMap 0 r θ) * S (circleMap 0 r θ) =
        h x * (2 * Real.pi * r * S (r : ℂ)) := by
    intro r hr
    rw [uIoc_of_le hR.le] at hr
    have hconst : ∀ θ : ℝ,
        h (x + circleMap 0 r θ) * S (circleMap 0 r θ) = h (circleMap x r θ) * S (r : ℂ) := by
      intro θ
      rw [show x + circleMap 0 r θ = circleMap x r θ by simp [circleMap],
        hs, hs, norm_circleMap_zero, Complex.norm_real, Real.norm_eq_abs]
    simp_rw [hconst, intervalIntegral.integral_mul_const, smul_eq_mul]
    have hper : Function.Periodic (fun θ ↦ h (circleMap x r θ)) (2 * Real.pi) :=
      fun θ ↦ by simp [periodic_circleMap x r θ]
    have hshift : ∫ θ in -Real.pi..Real.pi, h (circleMap x r θ) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), h (circleMap x r θ) := by
      simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] using
        hper.intervalIntegral_add_eq (-Real.pi) 0
    have hmval : Real.circleAverage h x r = h x := by
      refine (hh.mono ?_).circleAverage_eq
      rw [abs_of_nonneg hr.1.le]; exact closedBall_subset_closedBall hr.2
    rw [Real.circleAverage_def, smul_eq_mul] at hmval
    rw [hshift, (inv_mul_eq_iff_eq_mul₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero)).mp hmval]; ring
  rw [hconv_eq, hpolar_h, intervalIntegral.integral_congr_ae (ae_of_all _ hslice_h),
    intervalIntegral.integral_const_mul]
  have hS_rad_int : ∫ r in (0 : ℝ)..R, 2 * Real.pi * r * S (r : ℂ) = 1 := by
    rw [← intervalIntegral.integral_congr_ae (ae_of_all _ hslice_S), ← hpolar_S, hint1_eq]
  rw [hS_rad_int, mul_one]

private lemma exists_radius_lt_of_tsupport_subset_ball {R : ℝ} {S : ℂ → ℝ}
    (hS : IsRadialNormalizedShape R S) (hsupp : tsupport S ⊆ ball (0 : ℂ) R) :
    ∃ r ∈ Ioo 0 R, tsupport S ⊆ closedBall (0 : ℂ) r := by
  have hne : (tsupport S).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hzero : S = 0 := funext fun z ↦ by
      by_contra hz; exact Set.notMem_empty z (hemp ▸ subset_tsupport S hz)
    have h1 := hS.integral_eq_one; simp [hzero] at h1
  obtain ⟨z₀, hz₀, hmax⟩ := hS.hasCompactSupport.exists_isMaxOn hne continuous_norm.continuousOn
  have hz₀_lt : ‖z₀‖ < R := mem_ball_zero_iff.mp (hsupp hz₀)
  let r : ℝ := (max ‖z₀‖ (R / 2) + R) / 2
  refine ⟨r, ⟨by dsimp [r]; linarith [hS.pos, le_max_right ‖z₀‖ (R / 2)],
    by dsimp [r]; linarith [max_lt hz₀_lt (half_lt_self hS.pos)]⟩, fun z hz ↦ ?_⟩
  rw [mem_closedBall_zero_iff]
  have hz_le : ‖z‖ ≤ ‖z₀‖ := isMaxOn_iff.mp hmax z hz
  dsimp [r]; linarith [hz_le, le_max_left ‖z₀‖ (R / 2)]

/-- **Harmonic mean-value convolution theorem (open-disk version)**: if `S` is a radial normalized
shape function with `tsupport S ⊆ Metric.ball (0 : ℂ) R` and `h : ℂ → ℝ` is harmonic on
`Metric.ball x R`, then `(h ⋆ S) x = h x`. -/
theorem harmonic_convolution_radialShape_eq {R : ℝ} {S h : ℂ → ℝ} {x : ℂ}
    (hS : IsRadialNormalizedShape R S) (hsupp : tsupport S ⊆ ball (0 : ℂ) R)
    (hh : HarmonicOnNhd h (ball x R)) :
    (h ⋆ S) x = h x := by
  obtain ⟨r, ⟨hr0, hrR⟩, hr_sub⟩ := exists_radius_lt_of_tsupport_subset_ball hS hsupp
  let r' : ℝ := (r + R) / 2
  have hS' : IsRadialNormalizedShape r' S :=
    ⟨by dsimp [r']; linarith, hS.continuous, hS.exists_radial,
      (subset_tsupport S).trans (hr_sub.trans (closedBall_subset_ball (by dsimp [r']; linarith))),
      hS.integral_eq_one⟩
  exact harmonic_convolution_radialShape_eq_closedBall hS'
    (hh.mono (closedBall_subset_ball (by dsimp [r']; linarith)))

/-- **Harmonicity of $\varphi$ in the boundary collar** $\bigcup_{x \in C_1(0)} D_R(x)$: if
`φ : ℂ → ℝ` is $C^2$ on `Metric.ball (0 : ℂ) (1 + R)`, `Δ φ = -ρ` on
`Metric.ball (0 : ℂ) (1 + R)`, and `ρ z = 0` whenever `1 - R ≤ ‖z‖`, then `φ` is harmonic on
`Metric.ball x R` for every `x ∈ Metric.sphere (0 : ℂ) 1`. -/
theorem harmonicOnNhd_ball_of_sphere_of_laplacian_eq_neg {R : ℝ} {φ ρ : ℂ → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (ball (0 : ℂ) (1 + R)))
    (hPoisson : ∀ z ∈ ball (0 : ℂ) (1 + R), Δ φ z = -ρ z)
    (hρ_supp : ∀ z : ℂ, 1 - R ≤ ‖z‖ → ρ z = 0) :
    ∀ x ∈ sphere (0 : ℂ) 1, HarmonicOnNhd φ (ball x R) := by
  intro x hx y hy
  have hx_norm : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
  have hyx : ‖y - x‖ < R := mem_ball_iff_norm.mp hy
  let A : Set ℂ := {w : ℂ | 1 - R < ‖w‖ ∧ ‖w‖ < 1 + R}
  have hA_open : IsOpen A :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hyA : y ∈ A := by
    have htri1 : ‖x‖ ≤ ‖y‖ + ‖x - y‖ := by simpa only [add_sub_cancel] using norm_add_le y (x - y)
    have htri2 : ‖y‖ ≤ ‖x‖ + ‖y - x‖ := by simpa only [add_sub_cancel] using norm_add_le x (y - x)
    rw [hx_norm, norm_sub_rev] at htri1
    exact ⟨by linarith, by linarith⟩
  refine ⟨hφ.contDiffAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hyA.2)), ?_⟩
  filter_upwards [hA_open.mem_nhds hyA] with w hw
  rw [Pi.zero_apply, hPoisson w (mem_ball_zero_iff.mpr hw.2), hρ_supp w hw.1.le, neg_zero]

/-- **Boundary value preservation under radial mollification**: if `S` is a radial normalized
shape function with `tsupport S ⊆ Metric.ball (0 : ℂ) R`, `φ` is $C^2$ on
`Metric.ball (0 : ℂ) (1 + R)` solving `Δ φ = -ρ` on `Metric.ball (0 : ℂ) (1 + R)` with `ρ = 0`
for `1 - R ≤ ‖z‖`, and `φ = f` on the unit circle, then `(φ ⋆ S) x = f x` for every
`x ∈ Metric.sphere (0 : ℂ) 1`. -/
theorem mollified_potential_eq_boundary_on_sphere {R : ℝ} {S φ ρ f : ℂ → ℝ}
    (hS : IsRadialNormalizedShape R S)
    (hsupp : tsupport S ⊆ ball (0 : ℂ) R) (hφ : ContDiffOn ℝ 2 φ (ball (0 : ℂ) (1 + R)))
    (hPoisson : ∀ z ∈ ball (0 : ℂ) (1 + R), Δ φ z = -ρ z)
    (hρ_supp : ∀ z : ℂ, 1 - R ≤ ‖z‖ → ρ z = 0)
    (hBC : ∀ z ∈ sphere (0 : ℂ) 1, φ z = f z) :
    ∀ x ∈ sphere (0 : ℂ) 1, (φ ⋆ S) x = f x := fun x hx ↦ by
  rw [harmonic_convolution_radialShape_eq hS hsupp
    (harmonicOnNhd_ball_of_sphere_of_laplacian_eq_neg hφ hPoisson hρ_supp x hx), hBC x hx]

/-- **Interior Poisson equation for $\psi = \varphi \star S$**: if `S` is a radial normalized
shape function of radius `R`, `φ` is $C^2$ on `Metric.ball (0 : ℂ) (1 + R)`, and `Δ φ = -ρ` on
`Metric.ball (0 : ℂ) (1 + R)`, then `φ ⋆ S` is $C^2$ at every `x ∈ Metric.ball (0 : ℂ) 1` and
satisfies `Δ (φ ⋆ S) x = -(ρ ⋆ S) x`. -/
theorem laplacian_mollified_potential_eq_neg_convolution {R : ℝ} {S φ ρ : ℂ → ℝ}
    (hS : IsRadialNormalizedShape R S) (hφ : ContDiffOn ℝ 2 φ (ball (0 : ℂ) (1 + R)))
    (hPoisson : ∀ z ∈ ball (0 : ℂ) (1 + R), Δ φ z = -ρ z) :
    ∀ x ∈ ball (0 : ℂ) 1, ContDiffAt ℝ 2 (φ ⋆ S) x ∧ Δ (φ ⋆ S) x = -(ρ ⋆ S) x := by
  intro x hx
  have hR : 0 < R := hS.pos
  have hx_lt : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  let δ : ℝ := (1 - ‖x‖) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hx_lt)
  let rIn : ℝ := 1 + R - δ
  let rOut : ℝ := 1 + R - δ / 2
  have hrIn_pos : 0 < rIn := by dsimp only [rIn, δ]; linarith [norm_nonneg x]
  have hrIn_lt : rIn < rOut := by dsimp only [rIn, rOut]; linarith
  have hrOut_lt : rOut < 1 + R := by dsimp only [rOut]; linarith
  let χ : ContDiffBump (0 : ℂ) := ⟨rIn, rOut, hrIn_pos, hrIn_lt⟩
  let φc : ℂ → ℝ := fun z ↦ χ z * φ z
  have hφc_cd : ContDiff ℝ 2 φc := by
    refine contDiff_iff_contDiffAt.mpr fun z ↦ ?_
    by_cases hz : z ∈ ball (0 : ℂ) (1 + R)
    · exact χ.contDiff.contDiffAt.mul (hφ.contDiffAt (isOpen_ball.mem_nhds hz))
    · have hz_out : rOut < ‖z‖ := lt_of_lt_of_le hrOut_lt (not_lt.mp (mem_ball_zero_iff.not.mp hz))
      have hev0 : φc =ᶠ[𝓝 z] 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz_out] with w hw
        have hnot : w ∉ Function.support χ := by
          rw [χ.support_eq, mem_ball_zero_iff]; exact not_lt.mpr hw.le
        simp [φc, Function.notMem_support.mp hnot]
      exact contDiffAt_const.congr_of_eventuallyEq hev0
  have hφc_cs : HasCompactSupport φc := χ.hasCompactSupport.mul_right
  have hφc_eq : ∀ z ∈ closedBall (0 : ℂ) rIn, φc z = φ z := fun z hz ↦ by
    dsimp only [φc]; rw [χ.one_of_mem_closedBall hz, one_mul]
  have hS_loc : LocallyIntegrable S volume := hS.continuous.locallyIntegrable
  have hconv_cd : ContDiff ℝ 2 (S ⋆ φc) :=
    hφc_cs.contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hS_loc hφc_cd
  have hconv_lap : Δ (S ⋆ φc) = S ⋆ Δ φc :=
    hφc_cs.laplacian_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hS_loc hφc_cd
  have hagree : ∀ y ∈ ball x δ, (φ ⋆ S) y = (S ⋆ φc) y := fun y hy ↦ by
    rw [convolution_eq_swap, convolution_def]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    by_cases ht : S t = 0
    · simp [ht]
    · have ht_ball : ‖t‖ < R := mem_ball_zero_iff.mp (hS.support_subset ht)
      have hyx : ‖y - x‖ < δ := mem_ball_iff_norm.mp hy
      have hyt_le : ‖y - t‖ ≤ rIn := by
        have htri : ‖y - t‖ ≤ ‖y - x‖ + (‖x‖ + ‖t‖) :=
          (norm_sub_le y t).trans (by
            have h1 : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by
              simpa only [sub_add_cancel] using norm_add_le (y - x) x
            linarith)
        dsimp only [rIn, δ] at hyx ⊢; linarith
      rw [hφc_eq (y - t) (mem_closedBall_zero_iff.mpr hyt_le), mul_comm]
  have hev : (φ ⋆ S) =ᶠ[𝓝 x] (S ⋆ φc) := by
    filter_upwards [ball_mem_nhds x hδ] with y hy using hagree y hy
  refine ⟨hconv_cd.contDiffAt.congr_of_eventuallyEq hev, ?_⟩
  rw [(InnerProductSpace.laplacian_congr_nhds hev).eq_of_nhds, hconv_lap, convolution_def,
    convolution_eq_swap]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  rw [← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  dsimp only
  by_cases ht : S t = 0
  · simp [ht]
  · have ht_ball : ‖t‖ < R := mem_ball_zero_iff.mp (hS.support_subset ht)
    have hxt_in : ‖x - t‖ < rIn := by
      have htri : ‖x - t‖ ≤ ‖x‖ + ‖t‖ := norm_sub_le x t
      dsimp only [rIn, δ]; linarith
    have hxt_ball : x - t ∈ ball (0 : ℂ) (1 + R) :=
      mem_ball_zero_iff.mpr (hxt_in.trans (hrIn_lt.trans hrOut_lt))
    have hφc_nhds : φc =ᶠ[𝓝 (x - t)] φ := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hxt_in)] with w hw
      exact hφc_eq w (ball_subset_closedBall hw)
    rw [(InnerProductSpace.laplacian_congr_nhds hφc_nhds).eq_of_nhds, hPoisson (x - t) hxt_ball]
    ring

/-- **Mollified Dirichlet boundary value problem**: under radial mollification by `S` with
`tsupport S ⊆ Metric.ball (0 : ℂ) R` and source support inside `‖z‖ < 1 - R`, `ψ := φ ⋆ S` solves
`Δ ψ = -(ρ ⋆ S)` in `Metric.ball (0 : ℂ) 1` with `ψ = f` on `Metric.sphere (0 : ℂ) 1`. -/
theorem mollified_dirichlet_problem {R : ℝ} {S φ ρ f : ℂ → ℝ}
    (hS : IsRadialNormalizedShape R S)
    (hsupp : tsupport S ⊆ ball (0 : ℂ) R) (hφ : ContDiffOn ℝ 2 φ (ball (0 : ℂ) (1 + R)))
    (hPoisson : ∀ z ∈ ball (0 : ℂ) (1 + R), Δ φ z = -ρ z)
    (hρ_supp : ∀ z : ℂ, 1 - R ≤ ‖z‖ → ρ z = 0)
    (hBC : ∀ z ∈ sphere (0 : ℂ) 1, φ z = f z) :
    (∀ x ∈ ball (0 : ℂ) 1, ContDiffAt ℝ 2 (φ ⋆ S) x ∧ Δ (φ ⋆ S) x = -(ρ ⋆ S) x) ∧
      (∀ z ∈ sphere (0 : ℂ) 1, (φ ⋆ S) z = f z) :=
  ⟨laplacian_mollified_potential_eq_neg_convolution hS hφ hPoisson,
    mollified_potential_eq_boundary_on_sphere hS hsupp hφ hPoisson hρ_supp hBC⟩

/-- **Harmonic splitting of the mollified Dirichlet potential** $\psi = \psi^P + \psi^H$: if `φP`
is $C^2$ on `Metric.ball (0 : ℂ) (1 + R)` with `Δ φP = -ρ` on `Metric.ball (0 : ℂ) (1 + R)`, `S`
is a radial normalized shape function of radius `R`, and `ψH` is harmonic on `Metric.ball (0 : ℂ) 1`
with boundary values `ψH = f - (φP ⋆ S)` on `Metric.sphere (0 : ℂ) 1`, then `(φP ⋆ S) + ψH`
solves `Δ ψ = -(ρ ⋆ S)` on `Metric.ball (0 : ℂ) 1` and equals `f` on `Metric.sphere (0 : ℂ) 1`. -/
theorem mollified_dirichlet_splitting {R : ℝ} {S φP ψH ρ f : ℂ → ℝ}
    (hS : IsRadialNormalizedShape R S) (hφP : ContDiffOn ℝ 2 φP (ball (0 : ℂ) (1 + R)))
    (hPoissonP : ∀ z ∈ ball (0 : ℂ) (1 + R), Δ φP z = -ρ z)
    (hψH : HarmonicOnNhd ψH (ball (0 : ℂ) 1))
    (hBC : ∀ z ∈ sphere (0 : ℂ) 1, ψH z = f z - (φP ⋆ S) z) :
    (∀ x ∈ ball (0 : ℂ) 1, ContDiffAt ℝ 2 ((φP ⋆ S) + ψH) x ∧ Δ ((φP ⋆ S) + ψH) x = -(ρ ⋆ S) x) ∧
      (∀ z ∈ sphere (0 : ℂ) 1, ((φP ⋆ S) + ψH) z = f z) :=
  dirichlet_potential_splitting_unitDisk
    (laplacian_mollified_potential_eq_neg_convolution hS hφP hPoissonP) hψH hBC

/-- **Harmonic electrostatic energy convolution identity**: for particles `X : Fin Np → ℂ`
confined to `‖X j‖ ≤ 1 - R`, a radial normalized shape function `S` with
`tsupport S ⊆ Metric.ball (0 : ℂ) R`, and `φH` harmonic on `Metric.ball (0 : ℂ) 1`,
$\frac{1}{2} \int_{D_1(0)} \left(\sum_j q S(X_j - x)\right) \varphi^H(x)\,dx =
\frac{q}{2} \sum_j (\varphi^H \star S)(X_j)$. -/
theorem harmonic_electrostatic_energy_eq_sum_convolution {Np : ℕ} {X : Fin Np → ℂ} {R q : ℝ}
    {S φH : ℂ → ℝ} (hX : ∀ j, ‖X j‖ ≤ 1 - R) (hS : IsRadialNormalizedShape R S)
    (hsupp : tsupport S ⊆ ball (0 : ℂ) R) (hφH : HarmonicOnNhd φH (ball (0 : ℂ) 1)) :
    (1 / 2 : ℝ) * ∫ x in ball (0 : ℂ) 1, (∑ j : Fin Np, q * S (X j - x)) * φH x =
      (q / 2) * ∑ j : Fin Np, (φH ⋆ S) (X j) := by
  have hterm_int : ∀ j : Fin Np,
      IntegrableOn (fun x : ℂ ↦ q * (S (X j - x) * φH x)) (ball (0 : ℂ) 1) volume := by
    intro j
    let K : Set ℂ := (fun x : ℂ ↦ X j - x) ⁻¹' tsupport S
    have hK_comp : IsCompact K :=
      (Homeomorph.subLeft (X j)).isCompact_preimage.mpr hS.hasCompactSupport
    have hK_sub : K ⊆ ball (0 : ℂ) 1 := fun x hx ↦ by
      have htri : ‖x‖ ≤ ‖X j‖ + ‖X j - x‖ := by
        simpa only [sub_sub_cancel] using norm_sub_le (X j) (X j - x)
      exact mem_ball_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp (hsupp hx), hX j])
    have hcs : HasCompactSupport (fun x : ℂ ↦ q * (S (X j - x) * φH x)) :=
      HasCompactSupport.intro hK_comp fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx]
    have hts : tsupport (fun x : ℂ ↦ S (X j - x) * φH x) ⊆ ball (0 : ℂ) 1 :=
      (closure_minimal
        (fun x hx ↦ show X j - x ∈ tsupport S from
          subset_tsupport S fun h0 ↦ Function.mem_support.mp hx (by simp [h0]))
        hK_comp.isClosed).trans hK_sub
    have hcont : Continuous (fun x : ℂ ↦ q * (S (X j - x) * φH x)) :=
      continuous_const.mul
        (((hS.continuous.comp (continuous_const.sub continuous_id)).continuousOn.mul
          hφH.continuousOn).continuous_of_tsupport_subset isOpen_ball hts)
    exact (hcont.integrable_of_hasCompactSupport hcs).integrableOn
  have hterm_eval : ∀ j : Fin Np,
      ∫ x in ball (0 : ℂ) 1, q * (S (X j - x) * φH x) = q * (φH ⋆ S) (X j) := by
    intro j
    rw [integral_const_mul]
    congr 1
    have hcompl : ∀ x ∉ ball (0 : ℂ) 1, S (X j - x) * φH x = 0 := fun x hx ↦ by
      have hnot : X j - x ∉ ball (0 : ℂ) R := fun hmem ↦ by
        have htri : ‖x‖ ≤ ‖X j‖ + ‖X j - x‖ := by
          simpa only [sub_sub_cancel] using norm_sub_le (X j) (X j - x)
        exact hx (mem_ball_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hmem, hX j]))
      rw [Function.notMem_support.mp (fun hs ↦ hnot (hS.support_subset hs)), zero_mul]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hcompl, convolution_def]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by simp [mul_comm])
  have hsum_eq : ∀ x : ℂ,
      (∑ j : Fin Np, q * S (X j - x)) * φH x = ∑ j : Fin Np, q * (S (X j - x) * φH x) :=
    fun x ↦ (Finset.sum_mul _ _ _).trans (Finset.sum_congr rfl fun _ _ ↦ by ring)
  simp_rw [hsum_eq]
  rw [integral_finsetSum Finset.univ fun j _ ↦ hterm_int j]
  simp_rw [hterm_eval, ← Finset.mul_sum]; ring

private lemma harmonic_convolution_eq_of_norm_le {R : ℝ} {S φH : ℂ → ℝ} {w : ℂ}
    (hS : IsRadialNormalizedShape R S) (hsupp : tsupport S ⊆ ball (0 : ℂ) R)
    (hφH : HarmonicOnNhd φH (ball (0 : ℂ) 1)) (hw : ‖w‖ ≤ 1 - R) :
    (φH ⋆ S) w = φH w := by
  refine harmonic_convolution_radialShape_eq hS hsupp (hφH.mono fun z hz ↦ ?_)
  have htri : ‖z‖ ≤ ‖w‖ + ‖z - w‖ := by simpa only [add_sub_cancel] using norm_add_le w (z - w)
  exact mem_ball_zero_iff.mpr (by linarith [mem_ball_iff_norm.mp hz, hw])

/-- **Harmonic electrostatic energy evaluation via the mean-value theorem**: under the hypotheses
of `Papers.arxiv_2403_13911.harmonic_electrostatic_energy_eq_sum_convolution`, the harmonic
potential energy reduces directly to $\frac{q}{2} \sum_j \varphi^H(X_j)$. -/
theorem harmonic_electrostatic_energy_eq_sum {Np : ℕ} {X : Fin Np → ℂ} {R q : ℝ}
    {S φH : ℂ → ℝ} (hX : ∀ j, ‖X j‖ ≤ 1 - R) (hS : IsRadialNormalizedShape R S)
    (hsupp : tsupport S ⊆ ball (0 : ℂ) R) (hφH : HarmonicOnNhd φH (ball (0 : ℂ) 1)) :
    (1 / 2 : ℝ) * ∫ x in ball (0 : ℂ) 1, (∑ j : Fin Np, q * S (X j - x)) * φH x =
      (q / 2) * ∑ j : Fin Np, φH (X j) := by
  rw [harmonic_electrostatic_energy_eq_sum_convolution hX hS hsupp hφH]
  exact congrArg ((q / 2) * ·)
    (Finset.sum_congr rfl fun j _ ↦ harmonic_convolution_eq_of_norm_le hS hsupp hφH (hX j))

/-- **Free-space potential boundary invariance under radial mollification**: if `S` is a radial
normalized shape function with `tsupport S ⊆ Metric.ball (0 : ℂ) R` and `φP` is $C^2$ on
`Metric.ball (0 : ℂ) (1 + R)` solving `Δ φP = -ρ` on `Metric.ball (0 : ℂ) (1 + R)` with
`ρ z = 0` for `1 - R ≤ ‖z‖`, then `(φP ⋆ S) z = φP z` on `Metric.sphere (0 : ℂ) 1`. -/
theorem mollified_freeSpace_eq_on_sphere {R : ℝ} {S φP ρ : ℂ → ℝ}
    (hS : IsRadialNormalizedShape R S) (hsupp : tsupport S ⊆ ball (0 : ℂ) R)
    (hφP : ContDiffOn ℝ 2 φP (ball (0 : ℂ) (1 + R)))
    (hPoissonP : ∀ z ∈ ball (0 : ℂ) (1 + R), Δ φP z = -ρ z)
    (hρ_supp : ∀ z : ℂ, 1 - R ≤ ‖z‖ → ρ z = 0) :
    ∀ z ∈ sphere (0 : ℂ) 1, (φP ⋆ S) z = φP z :=
  mollified_potential_eq_boundary_on_sphere hS hsupp hφP hPoissonP hρ_supp fun _ _ ↦ rfl

/-- **Coincidence of mollified and unmollified harmonic corrections**: when `ρ` vanishes on
`1 - R ≤ ‖z‖` and `φH`, `ψH` are harmonic on `Metric.ball (0 : ℂ) 1` and continuous on its closure
with unit-circle data `f - φP` and `f - (φP ⋆ S)`, `ψH = φH` on `Metric.ball (0 : ℂ) 1` and
`(φH ⋆ S) x = ψH x` whenever `‖x‖ ≤ 1 - R`. -/
theorem mollified_harmonic_eq_on_ball {R : ℝ} {S φP ρ f φH ψH : ℂ → ℝ}
    (hS : IsRadialNormalizedShape R S) (hsupp : tsupport S ⊆ ball (0 : ℂ) R)
    (hφP : ContDiffOn ℝ 2 φP (ball (0 : ℂ) (1 + R)))
    (hPoissonP : ∀ z ∈ ball (0 : ℂ) (1 + R), Δ φP z = -ρ z)
    (hρ_supp : ∀ z : ℂ, 1 - R ≤ ‖z‖ → ρ z = 0)
    (hφH : HarmonicContOnCl φH (ball (0 : ℂ) 1)) (hψH : HarmonicContOnCl ψH (ball (0 : ℂ) 1))
    (hBCφ : ∀ z ∈ sphere (0 : ℂ) 1, φH z = f z - φP z)
    (hBCψ : ∀ z ∈ sphere (0 : ℂ) 1, ψH z = f z - (φP ⋆ S) z) :
    (∀ w ∈ ball (0 : ℂ) 1, ψH w = φH w) ∧
      (∀ x : ℂ, ‖x‖ ≤ 1 - R → (φH ⋆ S) x = ψH x) := by
  have heq : ∀ w ∈ ball (0 : ℂ) 1, ψH w = φH w := fun w hw ↦ by
    rw [harmonic_eq_planarPoissonIntegral_sub hψH hBCψ hw,
      harmonic_eq_planarPoissonIntegral_sub hφH hBCφ hw]
    exact TauCeti.planarPoissonIntegral_congr_sphere fun z hz ↦ by
      simp only [Pi.sub_apply,
        mollified_freeSpace_eq_on_sphere hS hsupp hφP hPoissonP hρ_supp z (by rwa [abs_one] at hz)]
  refine ⟨heq, fun x hx ↦ ?_⟩
  rw [harmonic_convolution_eq_of_norm_le hS hsupp hφH.harmonicOnNhd hx,
    heq x (mem_ball_zero_iff.mpr (by linarith [hS.pos]))]

/-- **Harmonic electrostatic energy in terms of $\psi^H$**: for particles `X : Fin Np → ℂ` in
`‖X j‖ ≤ 1 - R` under the hypotheses of `Papers.arxiv_2403_13911.mollified_harmonic_eq_on_ball`,
$\frac{1}{2} \int_{D_1(0)} \left(\sum_j q S(X_j - x)\right) \varphi^H(x)\,dx =
\frac{q}{2} \sum_j \psi^H(X_j)$. -/
theorem harmonic_electrostatic_energy_eq_sum_mollifiedHarmonic {Np : ℕ} {X : Fin Np → ℂ}
    {R q : ℝ} {S φP ρ f φH ψH : ℂ → ℝ} (hX : ∀ j : Fin Np, ‖X j‖ ≤ 1 - R)
    (hS : IsRadialNormalizedShape R S) (hsupp : tsupport S ⊆ ball (0 : ℂ) R)
    (hφP : ContDiffOn ℝ 2 φP (ball (0 : ℂ) (1 + R)))
    (hPoissonP : ∀ z ∈ ball (0 : ℂ) (1 + R), Δ φP z = -ρ z)
    (hρ_supp : ∀ z : ℂ, 1 - R ≤ ‖z‖ → ρ z = 0)
    (hφH : HarmonicContOnCl φH (ball (0 : ℂ) 1)) (hψH : HarmonicContOnCl ψH (ball (0 : ℂ) 1))
    (hBCφ : ∀ z ∈ sphere (0 : ℂ) 1, φH z = f z - φP z)
    (hBCψ : ∀ z ∈ sphere (0 : ℂ) 1, ψH z = f z - (φP ⋆ S) z) :
    (1 / 2 : ℝ) * ∫ x in ball (0 : ℂ) 1, (∑ j : Fin Np, q * S (X j - x)) * φH x =
      (q / 2) * ∑ j : Fin Np, ψH (X j) := by
  rw [harmonic_electrostatic_energy_eq_sum_convolution hX hS hsupp hφH.harmonicOnNhd]
  exact congrArg ((q / 2) * ·) (Finset.sum_congr rfl fun j _ ↦
    (mollified_harmonic_eq_on_ball hS hsupp hφP hPoissonP hρ_supp hφH hψH hBCφ hBCψ).2
      (X j) (hX j))

private lemma sq_lt_one_and_norm_le_of_sq_lt_sub {R x y : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    (hxy : x ^ 2 + y ^ 2 < (1 - R) ^ 2) :
    x ^ 2 + y ^ 2 < 1 ∧ ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ≤ 1 - R := by
  have hsq : ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 < (1 - R) ^ 2 := by
    simpa [norm_sq_ofReal_add_mul_I] using hxy
  exact ⟨by nlinarith, by nlinarith [norm_nonneg ((x : ℂ) + (y : ℂ) * Complex.I)]⟩

/-- **Horizontal mollified harmonic electric field**: for `R < 1` and `x ^ 2 + y ^ 2 < (1 - R) ^ 2`,
$\partial_x (\varphi^H \star S)(x + i y) =
-\mathrm{diskElectricFieldX}\,(f - (\varphi^P \star S))\,x\,y$. -/
theorem hasDerivAt_mollified_harmonic_electricFieldX {R : ℝ} {S φP ρ f φH : ℂ → ℝ}
    (hS : IsRadialNormalizedShape R S) (hsupp : tsupport S ⊆ ball (0 : ℂ) R) (hR1 : R < 1)
    (hφP : ContDiffOn ℝ 2 φP (ball (0 : ℂ) (1 + R)))
    (hPoissonP : ∀ z ∈ ball (0 : ℂ) (1 + R), Δ φP z = -ρ z)
    (hρ_supp : ∀ z : ℂ, 1 - R ≤ ‖z‖ → ρ z = 0) (hφH : HarmonicContOnCl φH (ball (0 : ℂ) 1))
    (hBCφ : ∀ z ∈ sphere (0 : ℂ) 1, φH z = f z - φP z) {x y : ℝ}
    (hxy : x ^ 2 + y ^ 2 < (1 - R) ^ 2) :
    HasDerivAt (fun x' : ℝ ↦ (φH ⋆ S) (x' + y * Complex.I))
      (-diskElectricFieldX (f - (φP ⋆ S)) x y) x := by
  have hBCψ : ∀ z ∈ sphere (0 : ℂ) 1, φH z = f z - (φP ⋆ S) z := fun z hz ↦ by
    rw [hBCφ z hz, mollified_freeSpace_eq_on_sphere hS hsupp hφP hPoissonP hρ_supp z hz]
  refine (hasDerivAt_harmonic_electricFieldX hφH hBCψ
    (sq_lt_one_and_norm_le_of_sq_lt_sub hS.pos hR1 hxy).1).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt ((continuous_pow 2).add continuous_const) continuous_const).mem_nhds
    hxy] with x' hx' using harmonic_convolution_eq_of_norm_le hS hsupp hφH.harmonicOnNhd
      (sq_lt_one_and_norm_le_of_sq_lt_sub hS.pos hR1 hx').2

/-- **Vertical mollified harmonic electric field**: for `R < 1` and `x ^ 2 + y ^ 2 < (1 - R) ^ 2`,
$\partial_y (\varphi^H \star S)(x + i y) =
-\mathrm{diskElectricFieldY}\,(f - (\varphi^P \star S))\,x\,y$. -/
theorem hasDerivAt_mollified_harmonic_electricFieldY {R : ℝ} {S φP ρ f φH : ℂ → ℝ}
    (hS : IsRadialNormalizedShape R S) (hsupp : tsupport S ⊆ ball (0 : ℂ) R) (hR1 : R < 1)
    (hφP : ContDiffOn ℝ 2 φP (ball (0 : ℂ) (1 + R)))
    (hPoissonP : ∀ z ∈ ball (0 : ℂ) (1 + R), Δ φP z = -ρ z)
    (hρ_supp : ∀ z : ℂ, 1 - R ≤ ‖z‖ → ρ z = 0) (hφH : HarmonicContOnCl φH (ball (0 : ℂ) 1))
    (hBCφ : ∀ z ∈ sphere (0 : ℂ) 1, φH z = f z - φP z) {x y : ℝ}
    (hxy : x ^ 2 + y ^ 2 < (1 - R) ^ 2) :
    HasDerivAt (fun y' : ℝ ↦ (φH ⋆ S) (x + y' * Complex.I))
      (-diskElectricFieldY (f - (φP ⋆ S)) x y) y := by
  have hBCψ : ∀ z ∈ sphere (0 : ℂ) 1, φH z = f z - (φP ⋆ S) z := fun z hz ↦ by
    rw [hBCφ z hz, mollified_freeSpace_eq_on_sphere hS hsupp hφP hPoissonP hρ_supp z hz]
  refine (hasDerivAt_harmonic_electricFieldY hφH hBCψ
    (sq_lt_one_and_norm_le_of_sq_lt_sub hS.pos hR1 hxy).1).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt (continuous_const.add (continuous_pow 2)) continuous_const).mem_nhds
    hxy] with y' hy' using harmonic_convolution_eq_of_norm_le hS hsupp hφH.harmonicOnNhd
      (sq_lt_one_and_norm_le_of_sq_lt_sub hS.pos hR1 hy').2

/-! ### 5. Conducting-Cylinder Dirichlet Benchmarks on the Half-Radius Disk -/

/-- Grounded conducting-cylinder Dirichlet boundary potential $f_1(z) = 0$. -/
def cylinderGroundedBC : ℂ → ℝ := fun _ ↦ 0

/-- Definitional unfolding of `Papers.arxiv_2403_13911.cylinderGroundedBC`. -/
theorem cylinderGroundedBC_def (z : ℂ) : cylinderGroundedBC z = 0 := by rfl

@[simp, grind =]
theorem cylinderGroundedBC_apply (z : ℂ) : cylinderGroundedBC z = 0 := by rfl

/-- Vertically biased conducting-cylinder Dirichlet boundary potential $f_2(z) = \mathrm{Im}\,z$. -/
def cylinderBiasedBC (z : ℂ) : ℝ := z.im

/-- Definitional unfolding of `Papers.arxiv_2403_13911.cylinderBiasedBC`. -/
theorem cylinderBiasedBC_def (z : ℂ) : cylinderBiasedBC z = z.im := by rfl

@[simp, grind =]
theorem cylinderBiasedBC_apply (z : ℂ) : cylinderBiasedBC z = z.im := by rfl

/-- **Half-radius disk Dirichlet potential splitting**: if `φP` solves `Δ φP = -ρ` on
`Metric.ball (0 : ℂ) (1 / 2)` and `φH` is harmonic on a neighborhood of
`Metric.ball (0 : ℂ) (1 / 2)` with `φH = f - φP` on `Metric.sphere (0 : ℂ) (1 / 2)`, then
`φP + φH` solves `Δ φ = -ρ` on `Metric.ball (0 : ℂ) (1 / 2)` and equals `f` on
`Metric.sphere (0 : ℂ) (1 / 2)`. -/
theorem dirichlet_splitting_halfDisk {φP φH f ρ : ℂ → ℝ}
    (hP : ∀ x ∈ ball (0 : ℂ) (1 / 2), ContDiffAt ℝ 2 φP x ∧ Δ φP x = -ρ x)
    (hH : HarmonicOnNhd φH (ball (0 : ℂ) (1 / 2)))
    (hBC : ∀ z ∈ sphere (0 : ℂ) (1 / 2), φH z = f z - φP z) :
    (∀ x ∈ ball (0 : ℂ) (1 / 2), ContDiffAt ℝ 2 (φP + φH) x ∧ Δ (φP + φH) x = -ρ x) ∧
      (∀ z ∈ sphere (0 : ℂ) (1 / 2), (φP + φH) z = f z) := by
  have hfr : frontier (ball (0 : ℂ) (1 / 2)) = sphere (0 : ℂ) (1 / 2) :=
    frontier_ball (0 : ℂ) (by norm_num)
  simpa only [hfr] using
    dirichlet_potential_splitting (Ω := ball (0 : ℂ) (1 / 2)) hP hH (by simpa only [hfr] using hBC)

/-- **Harmonicity of `cylinderGroundedBC`**: $f_1(z) = 0$ is harmonic on `ℂ`. -/
theorem harmonicOnNhd_cylinderGroundedBC : HarmonicOnNhd cylinderGroundedBC Set.univ := by
  exact harmonicOnNhd_const 0

/-- **Harmonicity of `cylinderBiasedBC`**: $f_2(z) = \mathrm{Im}\,z$ is harmonic on `ℂ`. -/
theorem harmonicOnNhd_cylinderBiasedBC : HarmonicOnNhd cylinderBiasedBC Set.univ := by
  change HarmonicOnNhd (⇑Complex.imCLM) Set.univ
  exact fun _ _ ↦ ⟨Complex.imCLM.contDiff.contDiffAt,
    Eventually.of_forall fun z ↦ by rw [Pi.zero_apply, laplacian_clm_eq_zero]⟩

/-- **Horizontal derivative of `cylinderBiasedBC`**: $\partial_x f_2(x + i y) = 0$, giving zero
horizontal electric field $-\partial_x f_2 = 0$. -/
theorem hasDerivAt_cylinderBiasedBC_x (x y : ℝ) :
    HasDerivAt (fun x' : ℝ ↦ cylinderBiasedBC (x' + y * Complex.I)) 0 x :=
  (hasDerivAt_const x y).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by simp)

/-- **Vertical derivative of `cylinderBiasedBC`**: $\partial_y f_2(x + i y) = 1$, giving constant
vertical electric field $-\partial_y f_2 = -1$. -/
theorem hasDerivAt_cylinderBiasedBC_y (x y : ℝ) :
    HasDerivAt (fun y' : ℝ ↦ cylinderBiasedBC (x + y' * Complex.I)) 1 y :=
  (hasDerivAt_id y).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by simp)

end Papers.arxiv_2403_13911
