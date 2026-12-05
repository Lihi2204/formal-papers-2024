module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nanyi Zheng, Xiaofeng Cai, Jing-Mei Qiu,
   Jianxian Qiu, "Non-splitting Eulerian-Lagrangian WENO schemes for two-dimensional nonlinear
   convection-diffusion equations", arXiv:2406.01479, https://arxiv.org/abs/2406.01479. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Nonlinear PDE Benchmark Models: Guiding-Center Vlasov and 2D Incompressible Navier–Stokes

Formalization of the analytical properties, incompressibility, periodicity, zero-mean conditions,
and printed-versus-repaired equation analyses for the two nonlinear benchmark models in Section 3.2
of Zheng, Cai, Qiu, and Qiu (`arXiv:2406.01479v1`):
1. Guiding-center Vlasov / Kelvin–Helmholtz instability model;
2. Two-dimensional incompressible Navier–Stokes equations in vorticity–streamfunction form.

## Main declarations

* `Papers.arxiv_2406_01479.guidingCenterVelX`,
  `Papers.arxiv_2406_01479.guidingCenterVelY`,
  `Papers.arxiv_2406_01479.guidingCenter_incompressible`,
  `Papers.arxiv_2406_01479.khiInitialDensity`,
  `Papers.arxiv_2406_01479.khiInitialDensity_periodic`,
  `Papers.arxiv_2406_01479.integral_khiInitialDensity`.
* `Papers.arxiv_2406_01479.taylorGreenVorticity`,
  `Papers.arxiv_2406_01479.taylorGreenStream`,
  `Papers.arxiv_2406_01479.periodic_poisson_grad_eq`,
  `Papers.arxiv_2406_01479.printed_ns_taylorGreen_counterexample`,
  `Papers.arxiv_2406_01479.taylorGreen_exact_solution`,
  `Papers.arxiv_2406_01479.vortexPatchInit`,
  `Papers.arxiv_2406_01479.integral_vortexPatchInit`.

## Source correspondence

* `numerical.tex`, Section 3.2:
  * Example 3.3: guiding-center Vlasov $\mathbf{E}^\perp$
    drift and Kelvin–Helmholtz initial density.
  * Example 3.4:
    2D incompressible Navier–Stokes Taylor–Green vortex and vortex-patch initial datum.

## Formalization Notes

* In `\label{eq:INS}` (`arXiv:2406.01479v1`, Section 3.2), the velocity recovery law is printed as
  $(u, v) = (\psi_y, \psi_x)$ rather than $(u, v) = (-\psi_y, \psi_x)$. By periodic Poisson
  gradient uniqueness (`Papers.arxiv_2406_01479.periodic_poisson_grad_eq`), for every
  $\nu \in \mathbb{R}$ and every doubly $2\pi$-periodic $C^2$ streamfunction satisfying
  $\Delta \psi(\cdot, \cdot, 0) = \omega(\cdot, \cdot, 0)$ for `\label{eq:INS_init1}`, the
  printed velocity has divergence $2 \ne 0$ at $(0, 0, 0)$ and leaves residual $-2 \ne 0$ in the
  vorticity equation at $(\pi/4, \pi/4, 0)$. With $(u, v) = (-\psi_y, \psi_x)$,
  `Papers.arxiv_2406_01479.taylorGreenVorticity` and
  `Papers.arxiv_2406_01479.taylorGreenStream` satisfy the full Navier–Stokes
  vorticity–streamfunction system identically for all $\nu \in \mathbb{R}$.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2406_01479

open MeasureTheory Set

/-! ### Private two-dimensional calculus helpers -/

private lemma hasDerivAt_slice_fst {Φ : ℝ × ℝ → ℝ} {x y : ℝ}
    (hΦ : DifferentiableAt ℝ Φ (x, y)) :
    HasDerivAt (fun x' ↦ Φ (x', y)) (fderiv ℝ Φ (x, y) (1, 0)) x :=
  hΦ.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))

private lemma hasDerivAt_slice_snd {Φ : ℝ × ℝ → ℝ} {x y : ℝ}
    (hΦ : DifferentiableAt ℝ Φ (x, y)) :
    HasDerivAt (fun y' ↦ Φ (x, y')) (fderiv ℝ Φ (x, y) (0, 1)) y :=
  hΦ.hasFDerivAt.comp_hasDerivAt y ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))

private lemma hasDerivAt_deriv_snd_fst {Φ : ℝ × ℝ → ℝ} (hΦ : ContDiff ℝ 2 Φ) (x y : ℝ) :
    HasDerivAt (fun x' ↦ deriv (fun y' ↦ Φ (x', y')) y)
      ((fderiv ℝ (fderiv ℝ Φ) (x, y) (1, 0)) (0, 1)) x := by
  rw [show (fun x' ↦ deriv (fun y' ↦ Φ (x', y')) y) = fun x' ↦ fderiv ℝ Φ (x', y) (0, 1) from
    funext fun x' ↦ (hasDerivAt_slice_snd (hΦ.differentiable two_ne_zero (x', y))).deriv]
  have hdf : DifferentiableAt ℝ (fderiv ℝ Φ) (x, y) :=
    (hΦ.contDiffAt.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp_hasDerivAt x
    (hdf.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x y)))

private lemma hasDerivAt_deriv_fst_snd {Φ : ℝ × ℝ → ℝ} (hΦ : ContDiff ℝ 2 Φ) (x y : ℝ) :
    HasDerivAt (fun y' ↦ deriv (fun x' ↦ Φ (x', y')) x)
      ((fderiv ℝ (fderiv ℝ Φ) (x, y) (0, 1)) (1, 0)) y := by
  rw [show (fun y' ↦ deriv (fun x' ↦ Φ (x', y')) x) = fun y' ↦ fderiv ℝ Φ (x, y') (1, 0) from
    funext fun y' ↦ (hasDerivAt_slice_fst (hΦ.differentiable two_ne_zero (x, y'))).deriv]
  have hdf : DifferentiableAt ℝ (fderiv ℝ Φ) (x, y) :=
    (hΦ.contDiffAt.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp_hasDerivAt y
    (hdf.hasFDerivAt.comp_hasDerivAt y ((hasDerivAt_const y x).prodMk (hasDerivAt_id y)))

private lemma mixed_partial_eq {Φ : ℝ × ℝ → ℝ} (hΦ : ContDiff ℝ 2 Φ) (x y : ℝ) :
    deriv (fun x' ↦ deriv (fun y' ↦ Φ (x', y')) y) x =
      deriv (fun y' ↦ deriv (fun x' ↦ Φ (x', y')) x) y := by
  rw [(hasDerivAt_deriv_snd_fst hΦ x y).deriv, (hasDerivAt_deriv_fst_snd hΦ x y).deriv]
  exact hΦ.contDiffAt.isSymmSndFDerivAt (by simp) (1, 0) (0, 1)

/-! ### Guiding-center Vlasov / Kelvin–Helmholtz instability model -/

/-- Horizontal $\mathbf{E}^\perp$ velocity component $E_1^\perp(x, y) = -\Phi_y(x, y)$ of the
guiding-center Vlasov model `\label{eq:GC}`. -/
def guidingCenterVelX (Φ : ℝ × ℝ → ℝ) (x y : ℝ) : ℝ :=
  -deriv (fun y' ↦ Φ (x, y')) y

theorem guidingCenterVelX_def (Φ : ℝ × ℝ → ℝ) (x y : ℝ) :
    guidingCenterVelX Φ x y = -deriv (fun y' ↦ Φ (x, y')) y := rfl

/-- Vertical $\mathbf{E}^\perp$ velocity component $E_2^\perp(x, y) = \Phi_x(x, y)$ of the
guiding-center Vlasov model `\label{eq:GC}`. -/
def guidingCenterVelY (Φ : ℝ × ℝ → ℝ) (x y : ℝ) : ℝ :=
  deriv (fun x' ↦ Φ (x', y)) x

theorem guidingCenterVelY_def (Φ : ℝ × ℝ → ℝ) (x y : ℝ) :
    guidingCenterVelY Φ x y = deriv (fun x' ↦ Φ (x', y)) x := rfl

/-- Exact pointwise incompressibility $\partial_x E_1^\perp + \partial_y E_2^\perp = 0$ of the
guiding-center $\mathbf{E} \times \mathbf{B}$ drift field for every $C^2$ electrostatic potential
$\Phi : \mathbb{R}^2 \to \mathbb{R}$ by Clairaut mixed-partial symmetry. -/
theorem guidingCenter_incompressible {Φ : ℝ × ℝ → ℝ} (hΦ : ContDiff ℝ 2 Φ) (x y : ℝ) :
    deriv (fun x' ↦ guidingCenterVelX Φ x' y) x +
      deriv (fun y' ↦ guidingCenterVelY Φ x y') y = 0 := by
  have hx : (fun x' ↦ guidingCenterVelX Φ x' y) = fun x' ↦ -deriv (fun y' ↦ Φ (x', y')) y := rfl
  have hy : (fun y' ↦ guidingCenterVelY Φ x y') = fun y' ↦ deriv (fun x' ↦ Φ (x', y')) x := rfl
  rw [hx, hy, deriv.fun_neg, mixed_partial_eq hΦ x y, neg_add_cancel]

/-- Kelvin–Helmholtz instability initial charge density
$\rho(x, y, 0) = \sin(y) + \frac{15}{1000}\cos(x / 2)$ of `\label{GC_KHI}` on $[0, 4\pi] \times
[0, 2\pi]$. -/
def khiInitialDensity (x y : ℝ) : ℝ :=
  Real.sin y + (15 / 1000) * Real.cos (x / 2)

theorem khiInitialDensity_def (x y : ℝ) :
    khiInitialDensity x y = Real.sin y + (15 / 1000) * Real.cos (x / 2) := rfl

/-- Joint $C^\infty$ smoothness of `Papers.arxiv_2406_01479.khiInitialDensity` on
$\mathbb{R} \times \mathbb{R}$. -/
theorem contDiff_khiInitialDensity : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ khiInitialDensity p.1 p.2) :=
  (Real.contDiff_sin.comp contDiff_snd).add
    (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_fst.div_const 2)))

/-- $(4\pi, 2\pi)$-periodicity of `Papers.arxiv_2406_01479.khiInitialDensity` on $[0, 4\pi] \times
[0, 2\pi]$. -/
theorem khiInitialDensity_periodic (x y : ℝ) :
    khiInitialDensity (x + 4 * Real.pi) y = khiInitialDensity x y ∧
      khiInitialDensity x (y + 2 * Real.pi) = khiInitialDensity x y := by
  refine ⟨?_, by rw [khiInitialDensity_def, khiInitialDensity_def, Real.sin_add_two_pi]⟩
  rw [khiInitialDensity_def, khiInitialDensity_def,
    show (x + 4 * Real.pi) / 2 = x / 2 + 2 * Real.pi by ring, Real.cos_add_two_pi]

/-- Exact zero total charge $\int_0^{4\pi}\int_0^{2\pi} \rho(x, y, 0)\,dy\,dx = 0$ of
`Papers.arxiv_2406_01479.khiInitialDensity` over $[0, 4\pi] \times [0, 2\pi]$. -/
theorem integral_khiInitialDensity :
    ∫ x in (0 : ℝ)..(4 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi), khiInitialDensity x y = 0 := by
  have hyInt : ∀ x : ℝ, ∫ y in (0 : ℝ)..(2 * Real.pi), khiInitialDensity x y =
      2 * Real.pi * ((15 / 1000) * Real.cos (x / 2)) := fun x ↦ by
    have hd : ∀ y ∈ uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun s ↦ -Real.cos s + s * ((15 / 1000) * Real.cos (x / 2)))
          (khiInitialDensity x y) y := fun y _ ↦
      ((Real.hasDerivAt_cos y).neg.add
        ((hasDerivAt_id y).mul_const ((15 / 1000) * Real.cos (x / 2)))).congr_deriv
        (by rw [khiInitialDensity_def]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_sin.add continuous_const).intervalIntegrable 0 (2 * Real.pi))]
    simp [Real.cos_two_pi]
  simp_rw [hyInt]
  have hd : ∀ x ∈ uIcc (0 : ℝ) (4 * Real.pi),
      HasDerivAt (fun s ↦ 2 * Real.pi * ((15 / 1000) * (2 * Real.sin (s / 2))))
        (2 * Real.pi * ((15 / 1000) * Real.cos (x / 2))) x := fun x _ ↦
    ((((by simpa using ((hasDerivAt_id x).div_const 2).sin :
      HasDerivAt (fun s ↦ Real.sin (s / 2)) (Real.cos (x / 2) * (1 / 2)) x).const_mul 2).const_mul
      (15 / 1000)).const_mul (2 * Real.pi)).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_const.mul (continuous_const.mul
      (Real.continuous_cos.comp (continuous_id.div_const 2)))).intervalIntegrable 0 (4 * Real.pi))]
  simp [show (4 * Real.pi) / 2 = 2 * Real.pi by ring]

/-! ### Two-dimensional incompressible Navier–Stokes equations -/

/-- Exact Taylor–Green vorticity $\omega(x, y, t) = -2\sin(x)\sin(y)\exp(-2 t \nu)$ of
`\label{eq:INS_init1}` (`arXiv:2406.01479v1`, Section 3.2). -/
def taylorGreenVorticity (ν x y t : ℝ) : ℝ := -2 * Real.sin x * Real.sin y * Real.exp (-2 * t * ν)

theorem taylorGreenVorticity_def (ν x y t : ℝ) :
    taylorGreenVorticity ν x y t = -2 * Real.sin x * Real.sin y * Real.exp (-2 * t * ν) := rfl

/-- Associated Taylor–Green streamfunction $\psi(x, y, t) = \sin(x)\sin(y)\exp(-2 t \nu)$
satisfying $\Delta \psi = \omega$. -/
def taylorGreenStream (ν x y t : ℝ) : ℝ := Real.sin x * Real.sin y * Real.exp (-2 * t * ν)

theorem taylorGreenStream_def (ν x y t : ℝ) :
    taylorGreenStream ν x y t = Real.sin x * Real.sin y * Real.exp (-2 * t * ν) := rfl

/-- Smoothness of `Papers.arxiv_2406_01479.taylorGreenVorticity` in $(x, y, t)$. -/
theorem contDiff_taylorGreenVorticity (ν : ℝ) :
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ × ℝ ↦ taylorGreenVorticity ν p.1 p.2.1 p.2.2) :=
  (((contDiff_const.mul (Real.contDiff_sin.comp contDiff_fst)).mul
    (Real.contDiff_sin.comp (contDiff_fst.comp contDiff_snd))).mul
    (Real.contDiff_exp.comp
      ((contDiff_const.mul (contDiff_snd.comp contDiff_snd)).mul contDiff_const)))

/-- Smoothness of `Papers.arxiv_2406_01479.taylorGreenStream` in $(x, y, t)$. -/
theorem contDiff_taylorGreenStream (ν : ℝ) :
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ × ℝ ↦ taylorGreenStream ν p.1 p.2.1 p.2.2) :=
  (((Real.contDiff_sin.comp contDiff_fst).mul
    (Real.contDiff_sin.comp (contDiff_fst.comp contDiff_snd))).mul
    (Real.contDiff_exp.comp
      ((contDiff_const.mul (contDiff_snd.comp contDiff_snd)).mul contDiff_const)))

private lemma hasDerivAt_deriv_fst_fst {Φ : ℝ × ℝ → ℝ} (hΦ : ContDiff ℝ 2 Φ) (x y : ℝ) :
    HasDerivAt (fun x' ↦ deriv (fun x'' ↦ Φ (x'', y)) x')
      ((fderiv ℝ (fderiv ℝ Φ) (x, y) (1, 0)) (1, 0)) x := by
  rw [show (fun x' ↦ deriv (fun x'' ↦ Φ (x'', y)) x') = fun x' ↦ fderiv ℝ Φ (x', y) (1, 0) from
    funext fun x' ↦ (hasDerivAt_slice_fst (hΦ.differentiable two_ne_zero (x', y))).deriv]
  have hdf : DifferentiableAt ℝ (fderiv ℝ Φ) (x, y) :=
    (hΦ.contDiffAt.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp_hasDerivAt x
    (hdf.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x y)))

private lemma hasDerivAt_deriv_snd_snd {Φ : ℝ × ℝ → ℝ} (hΦ : ContDiff ℝ 2 Φ) (x y : ℝ) :
    HasDerivAt (fun y' ↦ deriv (fun y'' ↦ Φ (x, y'')) y')
      ((fderiv ℝ (fderiv ℝ Φ) (x, y) (0, 1)) (0, 1)) y := by
  rw [show (fun y' ↦ deriv (fun y'' ↦ Φ (x, y'')) y') = fun y' ↦ fderiv ℝ Φ (x, y') (0, 1) from
    funext fun y' ↦ (hasDerivAt_slice_snd (hΦ.differentiable two_ne_zero (x, y'))).deriv]
  have hdf : DifferentiableAt ℝ (fderiv ℝ Φ) (x, y) :=
    (hΦ.contDiffAt.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp_hasDerivAt y
    (hdf.hasFDerivAt.comp_hasDerivAt y ((hasDerivAt_const y x).prodMk (hasDerivAt_id y)))

private lemma continuous_slice_fst {Φ : ℝ × ℝ → ℝ} (hΦ : ContDiff ℝ 2 Φ) :
    Continuous (fun p : ℝ × ℝ ↦ deriv (fun x' ↦ Φ (x', p.2)) p.1) := by
  rw [show (fun p : ℝ × ℝ ↦ deriv (fun x' ↦ Φ (x', p.2)) p.1) = fun p ↦ fderiv ℝ Φ p (1, 0) from
    funext fun p ↦ (hasDerivAt_slice_fst (hΦ.differentiable two_ne_zero p)).deriv]
  exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp
    (hΦ.continuous_fderiv two_ne_zero)

private lemma continuous_slice_snd {Φ : ℝ × ℝ → ℝ} (hΦ : ContDiff ℝ 2 Φ) :
    Continuous (fun p : ℝ × ℝ ↦ deriv (fun y' ↦ Φ (p.1, y')) p.2) :=
  (continuous_slice_fst (hΦ.comp (contDiff_snd.prodMk contDiff_fst))).comp continuous_swap

private lemma continuous_second_deriv_fst {Φ : ℝ × ℝ → ℝ} (hΦ : ContDiff ℝ 2 Φ) :
    Continuous (fun p : ℝ × ℝ ↦ deriv (fun x' ↦ deriv (fun x'' ↦ Φ (x'', p.2)) x') p.1) := by
  rw [show (fun p : ℝ × ℝ ↦ deriv (fun x' ↦ deriv (fun x'' ↦ Φ (x'', p.2)) x') p.1) =
      fun p ↦ fderiv ℝ (fderiv ℝ Φ) p (1, 0) (1, 0) from
    funext fun p ↦ (hasDerivAt_deriv_fst_fst hΦ p.1 p.2).deriv]
  have hc2 := (hΦ.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuous_fderiv
    one_ne_zero
  exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp
    ((ContinuousLinearMap.apply ℝ ((ℝ × ℝ) →L[ℝ] ℝ) ((1 : ℝ), (0 : ℝ))).continuous.comp hc2)

private lemma continuous_second_deriv_snd {Φ : ℝ × ℝ → ℝ} (hΦ : ContDiff ℝ 2 Φ) :
    Continuous (fun p : ℝ × ℝ ↦ deriv (fun y' ↦ deriv (fun y'' ↦ Φ (p.1, y'')) y') p.2) :=
  (continuous_second_deriv_fst (hΦ.comp (contDiff_snd.prodMk contDiff_fst))).comp continuous_swap

private lemma periodic_deriv_fst_x {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hperX : ∀ x y, f (x + 2 * Real.pi, y) = f (x, y)) (x y : ℝ) :
    deriv (fun x' ↦ f (x', y)) (x + 2 * Real.pi) = deriv (fun x' ↦ f (x', y)) x := by
  have h1 := hasDerivAt_slice_fst (hf.differentiable two_ne_zero (x + 2 * Real.pi, y))
  have h2 : HasDerivAt (fun x' ↦ f (x', y)) (fderiv ℝ f (x + 2 * Real.pi, y) (1, 0)) x := by
    have hfun : (fun x' ↦ f (x', y)) ∘ (fun x' ↦ x' + 2 * Real.pi) = fun x' ↦ f (x', y) :=
      funext (hperX · y)
    simpa [hfun] using h1.comp x ((hasDerivAt_id x).add_const (2 * Real.pi))
  have h3 := hasDerivAt_slice_fst (hf.differentiable two_ne_zero (x, y))
  exact h1.deriv.trans ((h2.unique h3).trans h3.deriv.symm)

private lemma periodic_deriv_snd_y {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hperY : ∀ x y, f (x, y + 2 * Real.pi) = f (x, y)) (x y : ℝ) :
    deriv (fun y' ↦ f (x, y')) (y + 2 * Real.pi) = deriv (fun y' ↦ f (x, y')) y :=
  periodic_deriv_fst_x (hf.comp (contDiff_snd.prodMk contDiff_fst))
    (fun y' x' ↦ hperY x' y') y x

private lemma intervalIntegral_pos_of_pos {h : ℝ → ℝ} (hh : Continuous h)
    (hnn : ∀ t, 0 ≤ h t) {t0 : ℝ} (ht0 : t0 ∈ Ioo (0 : ℝ) (2 * Real.pi)) (hpos : 0 < h t0) :
    0 < ∫ t in (0 : ℝ)..(2 * Real.pi), h t :=
  (intervalIntegral.integral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ hnn) (hh.intervalIntegrable _ _)).2 ⟨by positivity,
    (((isOpen_lt continuous_const hh).inter isOpen_Ioo).measure_pos volume ⟨t0, hpos, ht0⟩).trans_le
      (measure_mono fun t ht ↦ ⟨Function.mem_support.mpr ht.1.ne', Ioo_subset_Ioc_self ht.2⟩)⟩

private lemma continuous_nonneg_double_integral_eq_zero {g : ℝ → ℝ → ℝ}
    (hg : Continuous g.uncurry) (hnn : ∀ x y, 0 ≤ g x y)
    (hzero : ∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi), g x y = 0) :
    ∀ x ∈ Icc (0 : ℝ) (2 * Real.pi), ∀ y ∈ Icc (0 : ℝ) (2 * Real.pi), g x y = 0 := by
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hopen : ∀ x ∈ Ioo (0 : ℝ) (2 * Real.pi), ∀ y ∈ Ioo (0 : ℝ) (2 * Real.pi), g x y = 0 := by
    intro x hx y hy; by_contra hne
    have hy_pos := intervalIntegral_pos_of_pos
      (hg.comp (continuous_const.prodMk continuous_id)) (hnn x) hy
      (lt_of_le_of_ne (hnn x y) (Ne.symm hne))
    have houter : Continuous (fun x' ↦ ∫ y' in (0 : ℝ)..(2 * Real.pi), g x' y' ∂volume) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (μ := volume) hg 0 (2 * Real.pi)
    exact (intervalIntegral_pos_of_pos houter
      (fun x' ↦ intervalIntegral.integral_nonneg h2pi fun y' _ ↦ hnn x' y') hx hy_pos).ne' hzero
  have hcl : closure (Ioo (0 : ℝ) (2 * Real.pi) ×ˢ Ioo (0 : ℝ) (2 * Real.pi)) =
      Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) (2 * Real.pi) := by
    rw [closure_prod_eq, closure_Ioo (ne_of_lt (by positivity : (0 : ℝ) < 2 * Real.pi))]
  have hcl_sub : Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) (2 * Real.pi) ⊆ g.uncurry ⁻¹' {0} := by
    rw [← hcl]
    exact (isClosed_singleton.preimage hg).closure_subset_iff.mpr fun p hp ↦ hopen p.1 hp.1 p.2 hp.2
  exact fun x hx y hy ↦ hcl_sub (show (x, y) ∈ Icc 0 (2 * Real.pi) ×ˢ Icc 0 (2 * Real.pi) from
    ⟨hx, hy⟩)

private lemma periodic_shift_1d {g : ℝ → ℝ} (hg : ∀ t, g (t + 2 * Real.pi) = g t) (t : ℝ) :
    ∃ t0 ∈ Icc (0 : ℝ) (2 * Real.pi), g t = g t0 := by
  have hshift : ∀ k : ℤ, ∀ a : ℝ, g (a + k * (2 * Real.pi)) = g a := fun k ↦ by
    induction k using Int.induction_on with
    | zero => intro a; simp
    | succ k ih =>
      intro a
      rw [show a + (((k : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi) =
        (a + (k : ℤ) * (2 * Real.pi)) + 2 * Real.pi by push_cast; ring, hg]
      exact ih a
    | pred k ih =>
      intro a
      have heq : a + (((-(k : ℤ) - 1 : ℤ) : ℝ)) * (2 * Real.pi) + 2 * Real.pi =
          a + (((-(k : ℤ) : ℤ) : ℝ)) * (2 * Real.pi) := by push_cast; ring
      rw [← hg (a + (((-(k : ℤ) - 1 : ℤ) : ℝ)) * (2 * Real.pi)), heq, ih]
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  let k : ℤ := ⌊t / (2 * Real.pi)⌋
  have h1 : (k : ℝ) * (2 * Real.pi) ≤ t := (le_div_iff₀ h2pi_pos).mp (Int.floor_le _)
  have h2 : t < ((k : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ h2pi_pos).mp (Int.lt_floor_add_one _)
  refine ⟨t - k * (2 * Real.pi), ⟨by linarith, by linarith⟩, ?_⟩
  rw [show t - k * (2 * Real.pi) = t + ((-k : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
    hshift (-k)]

private lemma periodic_poisson_energy_zero {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hperX : ∀ x y, φ (x + 2 * Real.pi, y) = φ (x, y))
    (hperY : ∀ x y, φ (x, y + 2 * Real.pi) = φ (x, y))
    (hlap : ∀ x y,
      deriv (fun x' ↦ deriv (fun x'' ↦ φ (x'', y)) x') x +
        deriv (fun y' ↦ deriv (fun y'' ↦ φ (x, y'')) y') y = 0) :
    ∀ x y, deriv (fun x' ↦ φ (x', y)) x = 0 ∧ deriv (fun y' ↦ φ (x, y')) y = 0 := by
  let φx : ℝ × ℝ → ℝ := fun p ↦ deriv (fun x' ↦ φ (x', p.2)) p.1
  let φy : ℝ × ℝ → ℝ := fun p ↦ deriv (fun y' ↦ φ (p.1, y')) p.2
  have hcont_φx : Continuous φx := continuous_slice_fst hφ
  have hcont_φy : Continuous φy := continuous_slice_snd hφ
  have hper_φxX := periodic_deriv_fst_x hφ hperX
  have hper_φyY := periodic_deriv_snd_y hφ hperY
  have hper_φxY : ∀ x y, φx (x, y + 2 * Real.pi) = φx (x, y) := fun x y ↦ by
    change deriv (fun x' ↦ φ (x', y + 2 * Real.pi)) x = deriv (fun x' ↦ φ (x', y)) x
    rw [show (fun x' ↦ φ (x', y + 2 * Real.pi)) = fun x' ↦ φ (x', y) from funext (hperY · y)]
  have hper_φyX : ∀ x y, φy (x + 2 * Real.pi, y) = φy (x, y) := fun x y ↦ by
    change deriv (fun y' ↦ φ (x + 2 * Real.pi, y')) y = deriv (fun y' ↦ φ (x, y')) y
    rw [show (fun y' ↦ φ (x + 2 * Real.pi, y')) = fun y' ↦ φ (x, y') from funext (hperX x ·)]
  let dxFun : ℝ → ℝ → ℝ :=
    fun x y ↦ φx (x, y) ^ 2 + φ (x, y) * deriv (fun x' ↦ deriv (fun x'' ↦ φ (x'', y)) x') x
  let dyFun : ℝ → ℝ → ℝ :=
    fun x y ↦ φy (x, y) ^ 2 + φ (x, y) * deriv (fun y' ↦ deriv (fun y'' ↦ φ (x, y'')) y') y
  have hdx_deriv : ∀ x y, HasDerivAt (fun x' ↦ φ (x', y) * φx (x', y)) (dxFun x y) x := fun x y ↦ by
    have hd1 := (hasDerivAt_slice_fst (hφ.differentiable two_ne_zero (x, y))).congr_deriv
      ((hasDerivAt_slice_fst (hφ.differentiable two_ne_zero (x, y))).deriv.symm)
    have hd2 := hasDerivAt_deriv_fst_fst hφ x y; rw [← hd2.deriv] at hd2
    exact (hd1.fun_mul hd2).congr_deriv (by dsimp [dxFun, φx]; ring)
  have hdy_deriv : ∀ x y, HasDerivAt (fun y' ↦ φ (x, y') * φy (x, y')) (dyFun x y) y := fun x y ↦ by
    have hd1 := (hasDerivAt_slice_snd (hφ.differentiable two_ne_zero (x, y))).congr_deriv
      ((hasDerivAt_slice_snd (hφ.differentiable two_ne_zero (x, y))).deriv.symm)
    have hd2 := hasDerivAt_deriv_snd_snd hφ x y; rw [← hd2.deriv] at hd2
    exact (hd1.fun_mul hd2).congr_deriv (by dsimp [dyFun, φy]; ring)
  have hcont_dx : Continuous dxFun.uncurry :=
    (hcont_φx.pow 2).add (hφ.continuous.mul (continuous_second_deriv_fst hφ))
  have hcont_dy : Continuous dyFun.uncurry :=
    (hcont_φy.pow 2).add (hφ.continuous.mul (continuous_second_deriv_snd hφ))
  have hdx_int : ∀ y, ∫ x in (0 : ℝ)..(2 * Real.pi), dxFun x y = 0 := fun y ↦ by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hdx_deriv x y)
      ((hcont_dx.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)]
    change φ (2 * Real.pi, y) * φx (2 * Real.pi, y) - φ (0, y) * φx (0, y) = 0
    have hpx : φx (0 + 2 * Real.pi, y) = φx (0, y) := hper_φxX 0 y
    have hfx : φ (0 + 2 * Real.pi, y) = φ (0, y) := hperX 0 y
    simp only [zero_add] at hpx hfx; rw [hfx, hpx, sub_self]
  have hdy_int : ∀ x, ∫ y in (0 : ℝ)..(2 * Real.pi), dyFun x y = 0 := fun x ↦ by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hdy_deriv x y)
      ((hcont_dy.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)]
    change φ (x, 2 * Real.pi) * φy (x, 2 * Real.pi) - φ (x, 0) * φy (x, 0) = 0
    have hpy : φy (x, 0 + 2 * Real.pi) = φy (x, 0) := hper_φyY x 0
    have hfy : φ (x, 0 + 2 * Real.pi) = φ (x, 0) := hperY x 0
    simp only [zero_add] at hpy hfy; rw [hfy, hpy, sub_self]
  have h_int_dx : IntegrableOn dxFun.uncurry (uIoc 0 (2 * Real.pi) ×ˢ uIoc 0 (2 * Real.pi)) := by
    rw [uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    exact ((hcont_dx.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self))
  have hzero_box : ∫ x in (0 : ℝ)..(2 * Real.pi),
      ∫ y in (0 : ℝ)..(2 * Real.pi), (φx (x, y) ^ 2 + φy (x, y) ^ 2) = 0 := by
    have hsum : ∫ x in (0 : ℝ)..(2 * Real.pi),
        ∫ y in (0 : ℝ)..(2 * Real.pi), (φx (x, y) ^ 2 + φy (x, y) ^ 2) =
        (∫ y in (0 : ℝ)..(2 * Real.pi), ∫ x in (0 : ℝ)..(2 * Real.pi), dxFun x y) +
        (∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi), dyFun x y) := by
      rw [← intervalIntegral_intervalIntegral_swap h_int_dx, ← intervalIntegral.integral_add]
      · refine intervalIntegral.integral_congr fun x _ ↦ ?_
        rw [← intervalIntegral.integral_add]
        · refine intervalIntegral.integral_congr fun y _ ↦ ?_
          dsimp [dxFun, dyFun]
          calc φx (x, y) ^ 2 + φy (x, y) ^ 2
              = φ (x, y) * (deriv (fun x' ↦ deriv (fun x'' ↦ φ (x'', y)) x') x +
                  deriv (fun y' ↦ deriv (fun y'' ↦ φ (x, y'')) y') y) +
                (φx (x, y) ^ 2 + φy (x, y) ^ 2) := by rw [hlap x y, mul_zero, zero_add]
            _ = _ := by ring
        · exact (hcont_dx.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
        · exact (hcont_dy.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
      · exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (μ := volume) (f := dxFun) hcont_dx 0 (2 * Real.pi)).intervalIntegrable 0 (2 * Real.pi)
          (μ := volume)
      · exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (μ := volume) (f := dyFun) hcont_dy 0 (2 * Real.pi)).intervalIntegrable 0 (2 * Real.pi)
          (μ := volume)
    simp only [hdx_int, hdy_int, intervalIntegral.integral_zero, add_zero] at hsum
    exact hsum
  have hcont_en : Continuous (Function.uncurry fun x y ↦ φx (x, y) ^ 2 + φy (x, y) ^ 2) :=
    (hcont_φx.pow 2).add (hcont_φy.pow 2)
  have hzero_box_all := continuous_nonneg_double_integral_eq_zero
    (g := fun x y ↦ φx (x, y) ^ 2 + φy (x, y) ^ 2) hcont_en
    (fun x y ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)) hzero_box
  intro x y
  obtain ⟨x0, hx0, hxEq⟩ := periodic_shift_1d (g := fun a ↦ φx (a, y) ^ 2 + φy (a, y) ^ 2)
    (fun a ↦ by
      have h1 : φx (a + 2 * Real.pi, y) = φx (a, y) := hper_φxX a y
      rw [h1, hper_φyX a y]) x
  obtain ⟨y0, hy0, hyEq⟩ := periodic_shift_1d (g := fun b ↦ φx (x0, b) ^ 2 + φy (x0, b) ^ 2)
    (fun b ↦ by
      have h2 : φy (x0, b + 2 * Real.pi) = φy (x0, b) := hper_φyY x0 b
      rw [hper_φxY x0 b, h2]) y
  have hsq : φx (x, y) ^ 2 + φy (x, y) ^ 2 = 0 :=
    hxEq.trans (hyEq.trans (hzero_box_all x0 hx0 y0 hy0))
  exact ⟨by nlinarith [sq_nonneg (φx (x, y)), sq_nonneg (φy (x, y))],
    by nlinarith [sq_nonneg (φx (x, y)), sq_nonneg (φy (x, y))]⟩

/-- Periodic Poisson gradient uniqueness lemma: if $\psi_1, \psi_2 : \mathbb{R}^2 \to \mathbb{R}$
are $C^2$, doubly $2\pi$-periodic, and satisfy $\Delta \psi_1 = \Delta \psi_2$ everywhere on
$\mathbb{R}^2$, then $\partial_x \psi_1 = \partial_x \psi_2$ and $\partial_y \psi_1 =
\partial_y \psi_2$ everywhere on $\mathbb{R}^2$. -/
theorem periodic_poisson_grad_eq {ψ₁ ψ₂ : ℝ × ℝ → ℝ}
    (hψ₁ : ContDiff ℝ 2 ψ₁) (hψ₂ : ContDiff ℝ 2 ψ₂)
    (hper₁X : ∀ x y, ψ₁ (x + 2 * Real.pi, y) = ψ₁ (x, y))
    (hper₁Y : ∀ x y, ψ₁ (x, y + 2 * Real.pi) = ψ₁ (x, y))
    (hper₂X : ∀ x y, ψ₂ (x + 2 * Real.pi, y) = ψ₂ (x, y))
    (hper₂Y : ∀ x y, ψ₂ (x, y + 2 * Real.pi) = ψ₂ (x, y))
    (hlap : ∀ x y,
      deriv (fun x' ↦ deriv (fun x'' ↦ ψ₁ (x'', y)) x') x +
        deriv (fun y' ↦ deriv (fun y'' ↦ ψ₁ (x, y'')) y') y =
      deriv (fun x' ↦ deriv (fun x'' ↦ ψ₂ (x'', y)) x') x +
        deriv (fun y' ↦ deriv (fun y'' ↦ ψ₂ (x, y'')) y') y) :
    ∀ x y,
      deriv (fun x' ↦ ψ₁ (x', y)) x = deriv (fun x' ↦ ψ₂ (x', y)) x ∧
        deriv (fun y' ↦ ψ₁ (x, y')) y = deriv (fun y' ↦ ψ₂ (x, y')) y := by
  let φ : ℝ × ℝ → ℝ := fun p ↦ ψ₁ p - ψ₂ p
  have hdx_sub : ∀ x y, deriv (fun x' ↦ φ (x', y)) x =
      deriv (fun x' ↦ ψ₁ (x', y)) x - deriv (fun x' ↦ ψ₂ (x', y)) x := fun x y ↦ by
    have h1 := hasDerivAt_slice_fst (hψ₁.differentiable two_ne_zero (x, y))
    have h2 := hasDerivAt_slice_fst (hψ₂.differentiable two_ne_zero (x, y))
    rw [(h1.fun_sub h2).deriv, h1.deriv, h2.deriv]
  have hdy_sub : ∀ x y, deriv (fun y' ↦ φ (x, y')) y =
      deriv (fun y' ↦ ψ₁ (x, y')) y - deriv (fun y' ↦ ψ₂ (x, y')) y := fun x y ↦ by
    have h1 := hasDerivAt_slice_snd (hψ₁.differentiable two_ne_zero (x, y))
    have h2 := hasDerivAt_slice_snd (hψ₂.differentiable two_ne_zero (x, y))
    rw [(h1.fun_sub h2).deriv, h1.deriv, h2.deriv]
  have hlapφ : ∀ x y,
      deriv (fun x' ↦ deriv (fun x'' ↦ φ (x'', y)) x') x +
        deriv (fun y' ↦ deriv (fun y'' ↦ φ (x, y'')) y') y = 0 := fun x y ↦ by
    rw [show (fun x' ↦ deriv (fun x'' ↦ φ (x'', y)) x') = _ from funext fun x' ↦ hdx_sub x' y,
      show (fun y' ↦ deriv (fun y'' ↦ φ (x, y'')) y') = _ from funext fun y' ↦ hdy_sub x y',
      deriv_fun_sub (hasDerivAt_deriv_fst_fst hψ₁ x y).differentiableAt
        (hasDerivAt_deriv_fst_fst hψ₂ x y).differentiableAt,
      deriv_fun_sub (hasDerivAt_deriv_snd_snd hψ₁ x y).differentiableAt
        (hasDerivAt_deriv_snd_snd hψ₂ x y).differentiableAt]
    linarith [hlap x y]
  have hzero := periodic_poisson_energy_zero (hψ₁.sub hψ₂)
    (fun x y ↦ by change ψ₁ (x + 2 * Real.pi, y) - ψ₂ (x + 2 * Real.pi, y) = ψ₁ (x, y) - ψ₂ (x, y)
                  rw [hper₁X, hper₂X])
    (fun x y ↦ by change ψ₁ (x, y + 2 * Real.pi) - ψ₂ (x, y + 2 * Real.pi) = ψ₁ (x, y) - ψ₂ (x, y)
                  rw [hper₁Y, hper₂Y]) hlapφ
  exact fun x y ↦ ⟨sub_eq_zero.mp ((hdx_sub x y).symm.trans (hzero x y).1),
    sub_eq_zero.mp ((hdy_sub x y).symm.trans (hzero x y).2)⟩

private lemma sin_sin_second_derivs (c x y : ℝ) :
    HasDerivAt (fun x' ↦ c * Real.sin x' * Real.sin y) (c * Real.cos x * Real.sin y) x ∧
      HasDerivAt (fun y' ↦ c * Real.sin x * Real.sin y') (c * Real.sin x * Real.cos y) y ∧
      deriv (fun x' ↦ deriv (fun x'' ↦ c * Real.sin x'' * Real.sin y) x') x =
        -c * Real.sin x * Real.sin y ∧
      deriv (fun y' ↦ deriv (fun y'' ↦ c * Real.sin x * Real.sin y'') y') y =
        -c * Real.sin x * Real.sin y := by
  have hx1 : ∀ x', HasDerivAt (fun x'' ↦ c * Real.sin x'' * Real.sin y)
      (c * Real.cos x' * Real.sin y) x' := fun x' ↦
    (((Real.hasDerivAt_sin x').const_mul c).mul_const (Real.sin y)).congr_deriv (by ring)
  have hy1 : ∀ y', HasDerivAt (fun y'' ↦ c * Real.sin x * Real.sin y'')
      (c * Real.sin x * Real.cos y') y' := fun y' ↦
    ((Real.hasDerivAt_sin y').const_mul (c * Real.sin x)).congr_deriv (by ring)
  have hx2 : HasDerivAt (fun x' ↦ c * Real.cos x' * Real.sin y)
      (-c * Real.sin x * Real.sin y) x :=
    (((Real.hasDerivAt_cos x).const_mul c).mul_const (Real.sin y)).congr_deriv (by ring)
  have hy2 : HasDerivAt (fun y' ↦ c * Real.sin x * Real.cos y')
      (-c * Real.sin x * Real.sin y) y :=
    ((Real.hasDerivAt_cos y).const_mul (c * Real.sin x)).congr_deriv (by ring)
  refine ⟨hx1 x, hy1 y, ?_, ?_⟩
  · rw [show (fun x' ↦ deriv (fun x'' ↦ c * Real.sin x'' * Real.sin y) x') =
      fun x' ↦ c * Real.cos x' * Real.sin y from funext fun x' ↦ (hx1 x').deriv, hx2.deriv]
  · rw [show (fun y' ↦ deriv (fun y'' ↦ c * Real.sin x * Real.sin y'') y') =
      fun y' ↦ c * Real.sin x * Real.cos y' from funext fun y' ↦ (hy1 y').deriv, hy2.deriv]

private lemma taylorGreenStream_laplacian (ν x y t : ℝ) :
    deriv (fun x' ↦ deriv (fun x'' ↦ taylorGreenStream ν x'' y t) x') x +
      deriv (fun y' ↦ deriv (fun y'' ↦ taylorGreenStream ν x y'' t) y') y =
      taylorGreenVorticity ν x y t := by
  have hxEq : (fun x'' ↦ taylorGreenStream ν x'' y t) =
      fun x'' ↦ Real.exp (-2 * t * ν) * Real.sin x'' * Real.sin y :=
    funext fun x'' ↦ by rw [taylorGreenStream_def]; ring
  have hyEq : (fun y'' ↦ taylorGreenStream ν x y'' t) =
      fun y'' ↦ Real.exp (-2 * t * ν) * Real.sin x * Real.sin y'' :=
    funext fun y'' ↦ by rw [taylorGreenStream_def]; ring
  obtain ⟨_, _, hxx, hyy⟩ := sin_sin_second_derivs (Real.exp (-2 * t * ν)) x y
  rw [show (fun x' ↦ deriv (fun x'' ↦ taylorGreenStream ν x'' y t) x') =
      fun x' ↦ deriv (fun x'' ↦ Real.exp (-2 * t * ν) * Real.sin x'' * Real.sin y) x' from
      funext fun x' ↦ congrArg (fun g ↦ deriv g x') hxEq,
    show (fun y' ↦ deriv (fun y'' ↦ taylorGreenStream ν x y'' t) y') =
      fun y' ↦ deriv (fun y'' ↦ Real.exp (-2 * t * ν) * Real.sin x * Real.sin y'') y' from
      funext fun y' ↦ congrArg (fun g ↦ deriv g y') hyEq, hxx, hyy, taylorGreenVorticity_def]
  ring

/-- Universal counterexample for `\label{eq:INS}` (`arXiv:2406.01479v1`, Section 3.2): under the
printed velocity recovery law $(u, v) = (\psi_y, \psi_x)$, for EVERY viscosity $\nu \in \mathbb{R}$
(in particular $\nu = 1/100$) and EVERY doubly $2\pi$-periodic $C^2$ streamfunction $\psi$ solving
$\Delta \psi(\cdot, \cdot, 0) = \omega(\cdot, \cdot, 0)$ for `\label{eq:INS_init1}`, the printed
velocity is not divergence-free at $(0, 0, 0)$ (having divergence $2 \ne 0$), and the Taylor–Green
vorticity fails $\omega_t + (u \omega)_x + (v \omega)_y = \nu(\omega_{xx} + \omega_{yy})$ at
$(\pi/4, \pi/4, 0)$ with residual $-2 \ne 0$. -/
theorem printed_ns_taylorGreen_counterexample (ν : ℝ) (ψ : ℝ → ℝ → ℝ → ℝ)
    (hψ0 : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ ψ p.1 p.2 0))
    (hperX : ∀ x y, ψ (x + 2 * Real.pi) y 0 = ψ x y 0)
    (hperY : ∀ x y, ψ x (y + 2 * Real.pi) 0 = ψ x y 0)
    (hpoisson : ∀ x y,
      deriv (fun x' ↦ deriv (fun x'' ↦ ψ x'' y 0) x') x +
        deriv (fun y' ↦ deriv (fun y'' ↦ ψ x y'' 0) y') y =
      taylorGreenVorticity ν x y 0) :
    let u := fun x y t ↦ deriv (fun y' ↦ ψ x y' t) y
    let v := fun x y t ↦ deriv (fun x' ↦ ψ x' y t) x
    let ω := taylorGreenVorticity ν
    (deriv (fun x' ↦ u x' 0 0) 0 + deriv (fun y' ↦ v 0 y' 0) 0 = 2 ∧
      deriv (fun x' ↦ u x' 0 0) 0 + deriv (fun y' ↦ v 0 y' 0) 0 ≠ 0) ∧
    ((deriv (fun t' ↦ ω (Real.pi / 4) (Real.pi / 4) t') 0 +
        deriv (fun x' ↦ u x' (Real.pi / 4) 0 * ω x' (Real.pi / 4) 0) (Real.pi / 4) +
        deriv (fun y' ↦ v (Real.pi / 4) y' 0 * ω (Real.pi / 4) y' 0) (Real.pi / 4)) -
      ν * (deriv (fun x' ↦ deriv (fun x'' ↦ ω x'' (Real.pi / 4) 0) x') (Real.pi / 4) +
        deriv (fun y' ↦ deriv (fun y'' ↦ ω (Real.pi / 4) y'' 0) y') (Real.pi / 4)) = -2 ∧
      deriv (fun t' ↦ ω (Real.pi / 4) (Real.pi / 4) t') 0 +
        deriv (fun x' ↦ u x' (Real.pi / 4) 0 * ω x' (Real.pi / 4) 0) (Real.pi / 4) +
        deriv (fun y' ↦ v (Real.pi / 4) y' 0 * ω (Real.pi / 4) y' 0) (Real.pi / 4) ≠
      ν * (deriv (fun x' ↦ deriv (fun x'' ↦ ω x'' (Real.pi / 4) 0) x') (Real.pi / 4) +
        deriv (fun y' ↦ deriv (fun y'' ↦ ω (Real.pi / 4) y'' 0) y') (Real.pi / 4))) := by
  intro u v ω
  have hψTG : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ taylorGreenStream ν p.1 p.2 0) :=
    ((contDiff_taylorGreenStream ν).of_le (by simp)).comp
      (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))
  have hgrad := periodic_poisson_grad_eq hψ0 hψTG hperX hperY
    (fun x y ↦ by simp [taylorGreenStream_def]) (fun x y ↦ by simp [taylorGreenStream_def])
    (fun x y ↦ by rw [hpoisson, taylorGreenStream_laplacian])
  have huEq : ∀ x y, u x y 0 = Real.sin x * Real.cos y := fun x y ↦ by
    dsimp [u]; rw [(hgrad x y).2]
    exact (by simpa [taylorGreenStream_def] using
      (Real.hasDerivAt_sin y).const_mul (Real.sin x) :
      HasDerivAt (fun y' ↦ taylorGreenStream ν x y' 0) (Real.sin x * Real.cos y) y).deriv
  have hvEq : ∀ x y, v x y 0 = Real.cos x * Real.sin y := fun x y ↦ by
    dsimp [v]; rw [(hgrad x y).1]
    exact (by simpa [taylorGreenStream_def] using
      (Real.hasDerivAt_sin x).mul_const (Real.sin y) :
      HasDerivAt (fun x' ↦ taylorGreenStream ν x' y 0) (Real.cos x * Real.sin y) x).deriv
  have hdiv : deriv (fun x' ↦ u x' 0 0) 0 + deriv (fun y' ↦ v 0 y' 0) 0 = 2 := by
    rw [show (fun x' ↦ u x' 0 0) = Real.sin from funext fun x' ↦ by
        rw [huEq, Real.cos_zero, mul_one],
      show (fun y' ↦ v 0 y' 0) = Real.sin from funext fun y' ↦ by
        rw [hvEq, Real.cos_zero, one_mul], Real.deriv_sin, Real.cos_zero]; norm_num
  have hs4 : Real.sin (Real.pi / 4) ^ 2 = 1 / 2 := by
    rw [Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hcs4 : Real.cos (Real.pi / 4) * Real.sin (Real.pi / 4) = 1 / 2 := by
    rw [Real.cos_pi_div_four, Real.sin_pi_div_four]; ring_nf; norm_num
  have hω_eval : ∀ x y, ω x y 0 = -2 * Real.sin x * Real.sin y := fun x y ↦ by
    simp [ω, taylorGreenVorticity_def]
  have hωt : deriv (fun t' ↦ ω (Real.pi / 4) (Real.pi / 4) t') 0 = 2 * ν := by
    have hd : HasDerivAt (fun t' ↦ ω (Real.pi / 4) (Real.pi / 4) t')
        (-2 * Real.sin (Real.pi / 4) * Real.sin (Real.pi / 4) * (-2 * ν)) 0 := by
      simpa [ω, taylorGreenVorticity_def, mul_assoc] using
        (by simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (-2)).mul_const ν :
          HasDerivAt (fun t' ↦ -2 * t' * ν) (-2 * ν) 0).exp.const_mul
          (-2 * Real.sin (Real.pi / 4) * Real.sin (Real.pi / 4))
    rw [hd.deriv, show -2 * Real.sin (Real.pi / 4) * Real.sin (Real.pi / 4) * (-2 * ν) =
      4 * ν * Real.sin (Real.pi / 4) ^ 2 by ring, hs4]; ring
  have hd_neg_sin_sq : deriv (fun s ↦ -(Real.sin s ^ 2)) (Real.pi / 4) = -1 := by
    have hd : HasDerivAt (fun s ↦ -(Real.sin s ^ 2))
        (-(2 * Real.sin (Real.pi / 4) * Real.cos (Real.pi / 4))) (Real.pi / 4) :=
      ((Real.hasDerivAt_sin (Real.pi / 4)).fun_pow 2).fun_neg.congr_deriv (by ring)
    rw [hd.deriv]; linarith [hcs4]
  have hdx_conv :
      deriv (fun x' ↦ u x' (Real.pi / 4) 0 * ω x' (Real.pi / 4) 0) (Real.pi / 4) = -1 := by
    rw [show (fun x' ↦ u x' (Real.pi / 4) 0 * ω x' (Real.pi / 4) 0) =
        fun x' ↦ -(Real.sin x' ^ 2) from funext fun x' ↦ by
      rw [huEq, hω_eval, show Real.sin x' * Real.cos (Real.pi / 4) *
        (-2 * Real.sin x' * Real.sin (Real.pi / 4)) =
        -2 * Real.sin x' ^ 2 * (Real.cos (Real.pi / 4) * Real.sin (Real.pi / 4)) by ring, hcs4]
      ring, hd_neg_sin_sq]
  have hdy_conv :
      deriv (fun y' ↦ v (Real.pi / 4) y' 0 * ω (Real.pi / 4) y' 0) (Real.pi / 4) = -1 := by
    rw [show (fun y' ↦ v (Real.pi / 4) y' 0 * ω (Real.pi / 4) y' 0) =
        fun y' ↦ -(Real.sin y' ^ 2) from funext fun y' ↦ by
      rw [hvEq, hω_eval, show Real.cos (Real.pi / 4) * Real.sin y' *
        (-2 * Real.sin (Real.pi / 4) * Real.sin y') =
        -2 * Real.sin y' ^ 2 * (Real.cos (Real.pi / 4) * Real.sin (Real.pi / 4)) by ring, hcs4]
      ring, hd_neg_sin_sq]
  obtain ⟨_, _, hωxx0, hωyy0⟩ := sin_sin_second_derivs (-2) (Real.pi / 4) (Real.pi / 4)
  have hωxx : deriv (fun x' ↦ deriv (fun x'' ↦ ω x'' (Real.pi / 4) 0) x') (Real.pi / 4) = 1 := by
    rw [show (fun x' ↦ deriv (fun x'' ↦ ω x'' (Real.pi / 4) 0) x') =
        fun x' ↦ deriv (fun x'' ↦ (-2) * Real.sin x'' * Real.sin (Real.pi / 4)) x' from
        funext fun x' ↦ congrArg (fun g ↦ deriv g x') (funext fun x'' ↦ hω_eval x'' _), hωxx0,
      show - -2 * Real.sin (Real.pi / 4) * Real.sin (Real.pi / 4) =
        2 * Real.sin (Real.pi / 4) ^ 2 by ring, hs4]; norm_num
  have hωyy : deriv (fun y' ↦ deriv (fun y'' ↦ ω (Real.pi / 4) y'' 0) y') (Real.pi / 4) = 1 := by
    rw [show (fun y' ↦ deriv (fun y'' ↦ ω (Real.pi / 4) y'' 0) y') =
        fun y' ↦ deriv (fun y'' ↦ (-2) * Real.sin (Real.pi / 4) * Real.sin y'') y' from
        funext fun y' ↦ congrArg (fun g ↦ deriv g y') (funext fun y'' ↦ hω_eval _ y''), hωyy0,
      show - -2 * Real.sin (Real.pi / 4) * Real.sin (Real.pi / 4) =
        2 * Real.sin (Real.pi / 4) ^ 2 by ring, hs4]; norm_num
  have hres : (deriv (fun t' ↦ ω (Real.pi / 4) (Real.pi / 4) t') 0 +
      deriv (fun x' ↦ u x' (Real.pi / 4) 0 * ω x' (Real.pi / 4) 0) (Real.pi / 4) +
      deriv (fun y' ↦ v (Real.pi / 4) y' 0 * ω (Real.pi / 4) y' 0) (Real.pi / 4)) -
    ν * (deriv (fun x' ↦ deriv (fun x'' ↦ ω x'' (Real.pi / 4) 0) x') (Real.pi / 4) +
      deriv (fun y' ↦ deriv (fun y'' ↦ ω (Real.pi / 4) y'' 0) y') (Real.pi / 4)) = -2 := by
    rw [hωt, hdx_conv, hdy_conv, hωxx, hωyy]; ring
  exact ⟨⟨hdiv, by rw [hdiv]; norm_num⟩, ⟨hres, fun heq ↦ by
    rw [heq, sub_self] at hres; norm_num at hres⟩⟩

/-- Sharp repaired exact solution theorem for the two-dimensional incompressible Navier–Stokes
equations in vorticity–streamfunction form: with the standard velocity recovery $(u, v) =
(-\psi_y, \psi_x)$, for every $\nu \in \mathbb{R}$, `taylorGreenVorticity` and `taylorGreenStream`
are doubly $2\pi$-periodic, vanish on $\partial([0, 2\pi]^2)$, and satisfy $\Delta \psi = \omega$,
$v_x - u_y = \omega$, $u_x + v_y = 0$, and $\omega_t + (u \omega)_x + (v \omega)_y = \nu(\omega_{xx}
+ \omega_{yy})$ everywhere on $\mathbb{R}^3$. -/
theorem taylorGreen_exact_solution (ν : ℝ) :
    let ω := taylorGreenVorticity ν
    let ψ := taylorGreenStream ν
    let u := fun x y t ↦ -deriv (fun y' ↦ ψ x y' t) y
    let v := fun x y t ↦ deriv (fun x' ↦ ψ x' y t) x
    (∀ x y t, ω (x + 2 * Real.pi) y t = ω x y t ∧ ω x (y + 2 * Real.pi) t = ω x y t ∧
      ψ (x + 2 * Real.pi) y t = ψ x y t ∧ ψ x (y + 2 * Real.pi) t = ψ x y t) ∧
    (∀ x y t, ((x = 0 ∨ x = 2 * Real.pi) ∨ (y = 0 ∨ y = 2 * Real.pi)) →
      ω x y t = 0 ∧ ψ x y t = 0) ∧
    (∀ x y t,
      deriv (fun x' ↦ deriv (fun x'' ↦ ψ x'' y t) x') x +
        deriv (fun y' ↦ deriv (fun y'' ↦ ψ x y'' t) y') y = ω x y t ∧
      deriv (fun x' ↦ v x' y t) x - deriv (fun y' ↦ u x y' t) y = ω x y t ∧
      deriv (fun x' ↦ u x' y t) x + deriv (fun y' ↦ v x y' t) y = 0 ∧
      deriv (fun t' ↦ ω x y t') t +
        deriv (fun x' ↦ u x' y t * ω x' y t) x +
        deriv (fun y' ↦ v x y' t * ω x y' t) y =
        ν * (deriv (fun x' ↦ deriv (fun x'' ↦ ω x'' y t) x') x +
          deriv (fun y' ↦ deriv (fun y'' ↦ ω x y'' t) y') y)) := by
  intro ω ψ u v
  refine ⟨fun x y t ↦ by simp [ω, ψ, taylorGreenVorticity_def, taylorGreenStream_def],
    fun x y t hb ↦ by rcases hb with (rfl | rfl) | (rfl | rfl) <;>
      simp [ω, ψ, taylorGreenVorticity_def, taylorGreenStream_def], fun x y t ↦ ?_⟩
  let E := Real.exp (-2 * t * ν)
  have huEq : ∀ x' y', u x' y' t = -Real.sin x' * Real.cos y' * E := fun x' y' ↦ by
    dsimp [u]
    have hd : HasDerivAt (fun y'' ↦ ψ x' y'' t) (Real.sin x' * Real.cos y' * E) y' := by
      simpa [ψ, taylorGreenStream_def, E] using
        ((Real.hasDerivAt_sin y').const_mul (Real.sin x')).mul_const E
    rw [hd.deriv]; ring
  have hvEq : ∀ x' y', v x' y' t = Real.cos x' * Real.sin y' * E := fun x' y' ↦ by
    dsimp [v]
    have hd : HasDerivAt (fun x'' ↦ ψ x'' y' t) (Real.cos x' * Real.sin y' * E) x' := by
      simpa [ψ, taylorGreenStream_def, E] using
        ((Real.hasDerivAt_sin x').mul_const (Real.sin y')).mul_const E
    exact hd.deriv
  have hux : HasDerivAt (fun x' ↦ u x' y t) (-Real.cos x * Real.cos y * E) x := by
    rw [show (fun x' ↦ u x' y t) = fun x' ↦ -Real.sin x' * Real.cos y * E from funext (huEq · y)]
    exact (((Real.hasDerivAt_sin x).neg.mul_const (Real.cos y)).mul_const E).congr_deriv (by ring)
  have huy : HasDerivAt (fun y' ↦ u x y' t) (Real.sin x * Real.sin y * E) y := by
    rw [show (fun y' ↦ u x y' t) = fun y' ↦ -Real.sin x * Real.cos y' * E from funext (huEq x ·)]
    exact (((Real.hasDerivAt_cos y).const_mul (-Real.sin x)).mul_const E).congr_deriv (by ring)
  have hvx : HasDerivAt (fun x' ↦ v x' y t) (-Real.sin x * Real.sin y * E) x := by
    rw [show (fun x' ↦ v x' y t) = fun x' ↦ Real.cos x' * Real.sin y * E from funext (hvEq · y)]
    exact (((Real.hasDerivAt_cos x).mul_const (Real.sin y)).mul_const E).congr_deriv (by ring)
  have hvy : HasDerivAt (fun y' ↦ v x y' t) (Real.cos x * Real.cos y * E) y := by
    rw [show (fun y' ↦ v x y' t) = fun y' ↦ Real.cos x * Real.sin y' * E from funext (hvEq x ·)]
    exact (((Real.hasDerivAt_sin y).const_mul (Real.cos x)).mul_const E).congr_deriv (by ring)
  have hωEqX : (fun x'' ↦ ω x'' y t) = fun x'' ↦ (-2 * E) * Real.sin x'' * Real.sin y :=
    funext fun _ ↦ by dsimp [ω, E]; rw [taylorGreenVorticity_def]; ring
  have hωEqY : (fun y'' ↦ ω x y'' t) = fun y'' ↦ (-2 * E) * Real.sin x * Real.sin y'' :=
    funext fun _ ↦ by dsimp [ω, E]; rw [taylorGreenVorticity_def]; ring
  obtain ⟨hωx, hωy, hωxx, hωyy⟩ := sin_sin_second_derivs (-2 * E) x y
  have hωx' : HasDerivAt (fun x'' ↦ ω x'' y t) ((-2 * E) * Real.cos x * Real.sin y) x := by
    rwa [hωEqX]
  have hωy' : HasDerivAt (fun y'' ↦ ω x y'' t) ((-2 * E) * Real.sin x * Real.cos y) y := by
    rwa [hωEqY]
  have hωt : HasDerivAt (fun t' ↦ ω x y t') (4 * ν * Real.sin x * Real.sin y * E) t :=
    ((by simpa using ((hasDerivAt_id t).const_mul (-2)).mul_const ν :
      HasDerivAt (fun t' ↦ -2 * t' * ν) (-2 * ν) t).exp.const_mul
      (-2 * Real.sin x * Real.sin y)).congr_deriv (by dsimp [E]; ring)
  refine ⟨taylorGreenStream_laplacian ν x y t, ?_, ?_, ?_⟩
  · rw [hvx.deriv, huy.deriv, show ω x y t = -2 * Real.sin x * Real.sin y * E from rfl]; ring
  · rw [hux.deriv, hvy.deriv]; ring
  · rw [hωt.deriv, (hux.fun_mul hωx').deriv, (hvy.fun_mul hωy').deriv,
      show (fun x' ↦ deriv (fun x'' ↦ ω x'' y t) x') =
        fun x' ↦ deriv (fun x'' ↦ (-2 * E) * Real.sin x'' * Real.sin y) x' from
        funext fun x' ↦ congrArg (fun g ↦ deriv g x') hωEqX, hωxx,
      show (fun y' ↦ deriv (fun y'' ↦ ω x y'' t) y') =
        fun y' ↦ deriv (fun y'' ↦ (-2 * E) * Real.sin x * Real.sin y'') y' from
        funext fun y' ↦ congrArg (fun g ↦ deriv g y') hωEqY, hωyy,
      huEq x y, hvEq x y, show ω x y t = -2 * Real.sin x * Real.sin y * E from rfl]; ring

/-- Vortex-patch initial vorticity datum `\label{eq:ini_vpp}` on $[0, 2\pi]^2$: $-1$ on
$[\pi/2, 3\pi/2] \times [\pi/4, 3\pi/4]$, $+1$ on $[\pi/2, 3\pi/2] \times [5\pi/4, 7\pi/4]$, and
$0$ otherwise. -/
def vortexPatchInit (x y : ℝ) : ℝ :=
  if Real.pi / 2 ≤ x ∧ x ≤ 3 * Real.pi / 2 ∧ Real.pi / 4 ≤ y ∧ y ≤ 3 * Real.pi / 4 then -1
  else if Real.pi / 2 ≤ x ∧ x ≤ 3 * Real.pi / 2 ∧ 5 * Real.pi / 4 ≤ y ∧ y ≤ 7 * Real.pi / 4 then 1
  else 0

theorem vortexPatchInit_def (x y : ℝ) :
    vortexPatchInit x y =
      if Real.pi / 2 ≤ x ∧ x ≤ 3 * Real.pi / 2 ∧ Real.pi / 4 ≤ y ∧ y ≤ 3 * Real.pi / 4 then -1
      else if Real.pi / 2 ≤ x ∧ x ≤ 3 * Real.pi / 2 ∧ 5 * Real.pi / 4 ≤ y ∧ y ≤ 7 * Real.pi / 4
        then 1
      else 0 := rfl

/-- Reflection anti-symmetry $\omega_0(x, 2\pi - y) = -\omega_0(x, y)$ of
`Papers.arxiv_2406_01479.vortexPatchInit` about the horizontal midline $y = \pi$. -/
theorem vortexPatchInit_reflect_y (x y : ℝ) :
    vortexPatchInit x (2 * Real.pi - y) = -vortexPatchInit x y := by
  rw [vortexPatchInit_def, vortexPatchInit_def]
  by_cases hx : Real.pi / 2 ≤ x ∧ x ≤ 3 * Real.pi / 2
  · by_cases hy1 : Real.pi / 4 ≤ y ∧ y ≤ 3 * Real.pi / 4
    · rw [ite_eq_right (fun h ↦ absurd h (fun hc ↦ by linarith [Real.pi_pos, hy1.2, hc.2.2.1])),
        ite_eq_left ⟨hx.1, hx.2, by linarith [hy1.2], by linarith [hy1.1]⟩,
        ite_eq_left ⟨hx.1, hx.2, hy1⟩]; norm_num
    · by_cases hy2 : 5 * Real.pi / 4 ≤ y ∧ y ≤ 7 * Real.pi / 4
      · rw [ite_eq_left ⟨hx.1, hx.2, by linarith [hy2.2], by linarith [hy2.1]⟩,
          ite_eq_right (fun h ↦ absurd ⟨h.2.2.1, h.2.2.2⟩ hy1),
          ite_eq_left ⟨hx.1, hx.2, hy2⟩]
      · rw [ite_eq_right (fun h ↦ absurd ⟨by linarith [h.2.2.2], by linarith [h.2.2.1]⟩ hy2),
          ite_eq_right (fun h ↦ absurd ⟨by linarith [h.2.2.2], by linarith [h.2.2.1]⟩ hy1),
          ite_eq_right (fun h ↦ absurd ⟨h.2.2.1, h.2.2.2⟩ hy1),
          ite_eq_right (fun h ↦ absurd ⟨h.2.2.1, h.2.2.2⟩ hy2)]; norm_num
  · rw [ite_eq_right (fun h ↦ absurd ⟨h.1, h.2.1⟩ hx),
      ite_eq_right (fun h ↦ absurd ⟨h.1, h.2.1⟩ hx),
      ite_eq_right (fun h ↦ absurd ⟨h.1, h.2.1⟩ hx),
      ite_eq_right (fun h ↦ absurd ⟨h.1, h.2.1⟩ hx)]; norm_num

/-- Exact zero net vorticity $\int_0^{2\pi}\int_0^{2\pi} \omega_0(x, y)\,dy\,dx = 0$ of the
vortex-patch initial datum `\label{eq:ini_vpp}` over $[0, 2\pi]^2$. -/
theorem integral_vortexPatchInit :
    ∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi), vortexPatchInit x y = 0 := by
  have hy_zero : ∀ x : ℝ, ∫ y in (0 : ℝ)..(2 * Real.pi), vortexPatchInit x y = 0 := fun x ↦ by
    have hrefl : ∫ y in (0 : ℝ)..(2 * Real.pi), vortexPatchInit x (2 * Real.pi - y) =
        ∫ y in (0 : ℝ)..(2 * Real.pi), vortexPatchInit x y := by
      simp [intervalIntegral.integral_comp_sub_left]
    have hneg : ∫ y in (0 : ℝ)..(2 * Real.pi), vortexPatchInit x (2 * Real.pi - y) =
        -∫ y in (0 : ℝ)..(2 * Real.pi), vortexPatchInit x y := by
      simp_rw [vortexPatchInit_reflect_y, intervalIntegral.integral_neg]
    linarith
  simp [hy_zero]


end Papers.arxiv_2406_01479
