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
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Linear PDE Benchmark Models: Swirling Deformation Flow and 0D2V Fokker–Planck

Formalization of the analytical properties, conservation identities, Gaussian velocity moments,
and printed-versus-repaired equation analyses for the two linear benchmark models in Section 3.1 of
Zheng, Cai, Qiu, and Qiu (`arXiv:2406.01479v1`):
1. Two-dimensional swirling deformation flow (Eqs. (3.1)–(3.3));
2. 0D2V Lenard–Bernstein linearized Fokker–Planck equation (Eqs. (3.4)–(3.5), Table 3.3).

## Main declarations

* `Papers.arxiv_2406_01479.swirlingTimeModulation`,
  `Papers.arxiv_2406_01479.swirlingVelocityX`,
  `Papers.arxiv_2406_01479.swirlingVelocityY`,
  `Papers.arxiv_2406_01479.swirlingVelocity_incompressible`,
  `Papers.arxiv_2406_01479.swirling_conservative_iff_advective`,
  `Papers.arxiv_2406_01479.swirlingVelocity_vanishes_on_boundary`,
  `Papers.arxiv_2406_01479.swirlingCosineBell`,
  `Papers.arxiv_2406_01479.continuous_swirlingCosineBell`.
* `Papers.arxiv_2406_01479.printedLBFPResidual`,
  `Papers.arxiv_2406_01479.printedMaxwellian2D`,
  `Papers.arxiv_2406_01479.lbfpResidual`,
  `Papers.arxiv_2406_01479.gaussianMaxwellian2D`,
  `Papers.arxiv_2406_01479.printedLBFPResidual_printedMaxwellian2D_ne_zero`,
  `Papers.arxiv_2406_01479.lbfpResidual_printedMaxwellian2D_ne_zero`,
  `Papers.arxiv_2406_01479.printedLBFPResidual_gaussianMaxwellian2D_ne_zero`,
  `Papers.arxiv_2406_01479.lbfpResidual_gaussianMaxwellian2D`,
  `Papers.arxiv_2406_01479.integral_gaussianMaxwellian2D`,
  `Papers.arxiv_2406_01479.integral_vx_mul_gaussianMaxwellian2D`,
  `Papers.arxiv_2406_01479.integral_vy_mul_gaussianMaxwellian2D`,
  `Papers.arxiv_2406_01479.integral_doubleGaussianMaxwellian2D`.

## Source correspondence

* `numerical.tex`, Section 3.1:
  * Example 3.1: swirling deformation velocity field and cosine-bell datum.
  * Example 3.2 (Eqs. (3.4)–(3.5)): 0D2V Lenard–Bernstein Fokker–Planck equation and Maxwellian
    equilibria.

## Formalization notes

* In Eq. (3.4) and Eq. (3.5) (`arXiv:2406.01479v1`, Section 3.1), the printed Fokker–Planck
  equation has a `+` sign on the $v_x$-drift term alongside a `-` sign on the $v_y$-drift term,
  and the printed Maxwellian has a `+` sign inside the exponential argument. Under the paper's
  parameters ($\epsilon = 1$, $R = 1/6$, $T = 3$, $D = 1/2$, $n = \pi$,
  $\overline{v}_x = \overline{v}_y = 1$), neither combination vanishes at $(1, 1, 0) \in
  [-2\pi, 2\pi]^2 \times \{0\}$ (`printedLBFPResidual` on `printedMaxwellian2D` evaluates to
  $-2$, `lbfpResidual` on `printedMaxwellian2D` evaluates to $-4$, and `printedLBFPResidual`
  on `gaussianMaxwellian2D` evaluates to $2$). Restoring the standard `-` sign on both drift
  terms and inside the exponential produces a smooth integrable equilibrium solving `lbfpResidual =
  0` identically with mass $n$ and bulk momentum $(n \overline{v}_x, n \overline{v}_y)$.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2406_01479

open MeasureTheory Set

/-! ### Swirling deformation flow -/

/-- Time-periodic modulation factor $g(t) = \cos(\pi t / T)$ of the two-dimensional swirling
deformation velocity field. -/
def swirlingTimeModulation (T t : ℝ) : ℝ :=
  Real.cos (Real.pi * t / T)

theorem swirlingTimeModulation_def (T t : ℝ) :
    swirlingTimeModulation T t = Real.cos (Real.pi * t / T) := rfl

@[simp, grind =]
theorem swirlingTimeModulation_zero (T : ℝ) : swirlingTimeModulation T 0 = 1 := by
  simp [swirlingTimeModulation]

/-- Smoothness of `Papers.arxiv_2406_01479.swirlingTimeModulation` in time for any parameter
$T$. -/
theorem contDiff_swirlingTimeModulation (T : ℝ) : ContDiff ℝ ⊤ (swirlingTimeModulation T) :=
  Real.contDiff_cos.comp ((contDiff_const.mul contDiff_id).div_const T)

/-- At half the period $t = T / 2$ ($T \neq 0$), the swirling modulation factor vanishes. -/
theorem swirlingTimeModulation_half {T : ℝ} (hT : T ≠ 0) :
    swirlingTimeModulation T (T / 2) = 0 := by
  rw [swirlingTimeModulation_def, show Real.pi * (T / 2) / T = Real.pi / 2 by field_simp,
    Real.cos_pi_div_two]

/-- At the full period $t = T$ ($T \neq 0$), the swirling modulation factor equals $-1$. -/
theorem swirlingTimeModulation_self {T : ℝ} (hT : T ≠ 0) : swirlingTimeModulation T T = -1 := by
  rw [swirlingTimeModulation_def, show Real.pi * T / T = Real.pi by field_simp, Real.cos_pi]

/-- Full-period anti-symmetry $g(T - t) = -g(t)$ of
`Papers.arxiv_2406_01479.swirlingTimeModulation` for every nonzero period parameter $T \neq 0$. -/
theorem swirlingTimeModulation_sub_self {T : ℝ} (hT : T ≠ 0) (t : ℝ) :
    swirlingTimeModulation T (T - t) = -swirlingTimeModulation T t := by
  rw [swirlingTimeModulation_def, swirlingTimeModulation_def,
    show Real.pi * (T - t) / T = Real.pi - Real.pi * t / T by field_simp, Real.cos_pi_sub]

/-- Specialization of `Papers.arxiv_2406_01479.swirlingTimeModulation_sub_self` to the benchmark
period $T = 3 / 2$. -/
theorem swirlingTimeModulation_three_halves_sub (t : ℝ) :
    swirlingTimeModulation (3 / 2) (3 / 2 - t) = -swirlingTimeModulation (3 / 2) t :=
  swirlingTimeModulation_sub_self (by norm_num) t

/-- Zero net time integral $\int_0^T \cos(\pi t / T)\,dt = 0$ over $[0, T]$ for every $T \neq 0$,
ensuring full-period flow reversal of the swirling deformation velocity field. -/
theorem integral_swirlingTimeModulation {T : ℝ} (hT : T ≠ 0) :
    ∫ t in (0 : ℝ)..T, swirlingTimeModulation T t = 0 := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hd : ∀ t ∈ uIcc (0 : ℝ) T,
      HasDerivAt (fun s ↦ T / Real.pi * Real.sin (Real.pi * s / T))
        (swirlingTimeModulation T t) t := fun t _ ↦
    (((Real.hasDerivAt_sin (Real.pi * t / T)).comp t
      (by simpa using ((hasDerivAt_id t).const_mul Real.pi).div_const T :
        HasDerivAt (fun s ↦ Real.pi * s / T) (Real.pi / T) t)).const_mul
      (T / Real.pi)).congr_deriv (by rw [swirlingTimeModulation_def]; field_simp)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((contDiff_swirlingTimeModulation T).continuous.intervalIntegrable 0 T)]
  simp [show Real.pi * T / T = Real.pi by field_simp]

/-- Zero net time integral of `Papers.arxiv_2406_01479.swirlingTimeModulation` at the benchmark
period $T = 3 / 2$. -/
theorem integral_swirlingTimeModulation_three_halves :
    ∫ t in (0 : ℝ)..(3 / 2), swirlingTimeModulation (3 / 2) t = 0 :=
  integral_swirlingTimeModulation (by norm_num)

/-- Horizontal velocity component $a(x, y, t) = -2\pi \cos^2(x/2) \sin(y) g(t)$ of the swirling
deformation flow. -/
def swirlingVelocityX (T x y t : ℝ) : ℝ :=
  -(2 * Real.pi * Real.cos (x / 2) ^ 2 * Real.sin y * swirlingTimeModulation T t)

theorem swirlingVelocityX_def (T x y t : ℝ) : swirlingVelocityX T x y t =
    -(2 * Real.pi * Real.cos (x / 2) ^ 2 * Real.sin y * swirlingTimeModulation T t) := rfl

/-- Vertical velocity component $b(x, y, t) = 2\pi \sin(x) \cos^2(y/2) g(t)$ of the swirling
deformation flow. -/
def swirlingVelocityY (T x y t : ℝ) : ℝ :=
  2 * Real.pi * Real.sin x * Real.cos (y / 2) ^ 2 * swirlingTimeModulation T t

theorem swirlingVelocityY_def (T x y t : ℝ) : swirlingVelocityY T x y t =
    2 * Real.pi * Real.sin x * Real.cos (y / 2) ^ 2 * swirlingTimeModulation T t := rfl

/-- Joint $C^\infty$ smoothness of `Papers.arxiv_2406_01479.swirlingVelocityX` in $(x, y, t)$. -/
theorem contDiff_swirlingVelocityX (T : ℝ) :
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ × ℝ ↦ swirlingVelocityX T p.1 p.2.1 p.2.2) :=
  ((((contDiff_const.mul ((Real.contDiff_cos.comp (contDiff_fst.div_const 2)).pow 2)).mul
    (Real.contDiff_sin.comp (contDiff_fst.comp contDiff_snd))).mul
    ((contDiff_swirlingTimeModulation T).comp (contDiff_snd.comp contDiff_snd))).neg)

/-- Joint $C^\infty$ smoothness of `Papers.arxiv_2406_01479.swirlingVelocityY` in $(x, y, t)$. -/
theorem contDiff_swirlingVelocityY (T : ℝ) :
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ × ℝ ↦ swirlingVelocityY T p.1 p.2.1 p.2.2) :=
  (((contDiff_const.mul (Real.contDiff_sin.comp contDiff_fst)).mul
    ((Real.contDiff_cos.comp ((contDiff_fst.comp contDiff_snd).div_const 2)).pow 2)).mul
    ((contDiff_swirlingTimeModulation T).comp (contDiff_snd.comp contDiff_snd)))

private lemma hasDerivAt_cos_half_sq (s : ℝ) :
    HasDerivAt (fun r ↦ Real.cos (r / 2) ^ 2) (-Real.sin s / 2) s := by
  have h1 : HasDerivAt (fun r ↦ Real.cos (r / 2)) (-Real.sin (s / 2) * (1 / 2)) s :=
    (by simpa using (hasDerivAt_id s).div_const 2 : HasDerivAt (fun r : ℝ ↦ r / 2) (1 / 2) s).cos
  refine (h1.pow 2).congr_deriv ?_
  have hsin : Real.sin s = 2 * Real.sin (s / 2) * Real.cos (s / 2) := by
    conv_lhs => rw [show s = 2 * (s / 2) by ring, Real.sin_two_mul]
  rw [hsin]; ring

/-- Exact horizontal partial derivative $\partial_x a(x, y, t) = \pi \sin(x) \sin(y) g(t)$ of
`Papers.arxiv_2406_01479.swirlingVelocityX`. -/
theorem hasDerivAt_swirlingVelocityX_x (T x y t : ℝ) :
    HasDerivAt (fun x' ↦ swirlingVelocityX T x' y t)
      (Real.pi * Real.sin x * Real.sin y * swirlingTimeModulation T t) x :=
  ((((hasDerivAt_cos_half_sq x).const_mul (2 * Real.pi)).mul_const (Real.sin y)).mul_const
    (swirlingTimeModulation T t)).neg.congr_deriv (by ring)

/-- Differentiability of `Papers.arxiv_2406_01479.swirlingVelocityX` in the $x$-coordinate. -/
theorem differentiable_swirlingVelocityX_x (T y t : ℝ) :
    Differentiable ℝ (fun x ↦ swirlingVelocityX T x y t) :=
  fun x ↦ (hasDerivAt_swirlingVelocityX_x T x y t).differentiableAt

/-- Exact vertical partial derivative $\partial_y b(x, y, t) = -\pi \sin(x) \sin(y) g(t)$ of
`Papers.arxiv_2406_01479.swirlingVelocityY`. -/
theorem hasDerivAt_swirlingVelocityY_y (T x y t : ℝ) :
    HasDerivAt (fun y' ↦ swirlingVelocityY T x y' t)
      (-(Real.pi * Real.sin x * Real.sin y * swirlingTimeModulation T t)) y :=
  (((hasDerivAt_cos_half_sq y).const_mul (2 * Real.pi * Real.sin x)).mul_const
    (swirlingTimeModulation T t)).congr_deriv (by ring)

/-- Differentiability of `Papers.arxiv_2406_01479.swirlingVelocityY` in the $y$-coordinate. -/
theorem differentiable_swirlingVelocityY_y (T x t : ℝ) :
    Differentiable ℝ (fun y ↦ swirlingVelocityY T x y t) :=
  fun y ↦ (hasDerivAt_swirlingVelocityY_y T x y t).differentiableAt

/-- Exact pointwise incompressibility $\partial_x a + \partial_y b = 0$ of the swirling deformation
velocity field on all of $\mathbb{R}^2 \times \mathbb{R}$. -/
theorem swirlingVelocity_incompressible (T x y t : ℝ) :
    deriv (fun x' ↦ swirlingVelocityX T x' y t) x +
      deriv (fun y' ↦ swirlingVelocityY T x y' t) y = 0 := by
  rw [(hasDerivAt_swirlingVelocityX_x T x y t).deriv,
    (hasDerivAt_swirlingVelocityY_y T x y t).deriv]
  ring

/-- Because the swirling velocity field is divergence-free, the conservative flux divergence
$\partial_x(a u) + \partial_y(b u)$ coincides with the nonconservative advective operator
$a \partial_x u + b \partial_y u$ for every spatially differentiable state $u$. -/
theorem swirling_flux_div_eq_advective (T : ℝ) {u : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hux : DifferentiableAt ℝ (fun x' ↦ u x' y t) x)
    (huy : DifferentiableAt ℝ (fun y' ↦ u x y' t) y) :
    deriv (fun x' ↦ swirlingVelocityX T x' y t * u x' y t) x +
      deriv (fun y' ↦ swirlingVelocityY T x y' t * u x y' t) y =
      swirlingVelocityX T x y t * deriv (fun x' ↦ u x' y t) x +
        swirlingVelocityY T x y t * deriv (fun y' ↦ u x y' t) y := by
  rw [((hasDerivAt_swirlingVelocityX_x T x y t).fun_mul hux.hasDerivAt).deriv,
    ((hasDerivAt_swirlingVelocityY_y T x y t).fun_mul huy.hasDerivAt).deriv]
  ring

/-- Equivalence between the conservative flux form and the advective transport form of the
swirling deformation PDE at any point where $u$ is spatially differentiable. -/
theorem swirling_conservative_iff_advective (T : ℝ) {u : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hux : DifferentiableAt ℝ (fun x' ↦ u x' y t) x)
    (huy : DifferentiableAt ℝ (fun y' ↦ u x y' t) y) :
    deriv (fun t' ↦ u x y t') t +
        deriv (fun x' ↦ swirlingVelocityX T x' y t * u x' y t) x +
        deriv (fun y' ↦ swirlingVelocityY T x y' t * u x y' t) y = 0 ↔
      deriv (fun t' ↦ u x y t') t +
        swirlingVelocityX T x y t * deriv (fun x' ↦ u x' y t) x +
        swirlingVelocityY T x y t * deriv (fun y' ↦ u x y' t) y = 0 := by
  rw [add_assoc, swirling_flux_div_eq_advective T hux huy, ← add_assoc]

@[simp, grind =]
theorem swirlingVelocityX_pi (T y t : ℝ) : swirlingVelocityX T Real.pi y t = 0 := by
  simp [swirlingVelocityX]

@[simp, grind =]
theorem swirlingVelocityX_neg_pi (T y t : ℝ) : swirlingVelocityX T (-Real.pi) y t = 0 := by
  simp [swirlingVelocityX, neg_div]

@[simp, grind =]
theorem swirlingVelocityY_pi (T x t : ℝ) : swirlingVelocityY T x Real.pi t = 0 := by
  simp [swirlingVelocityY]

@[simp, grind =]
theorem swirlingVelocityY_neg_pi (T x t : ℝ) : swirlingVelocityY T x (-Real.pi) t = 0 := by
  simp [swirlingVelocityY, neg_div]

/-- Zero normal velocity across all four boundary edges of $[-\pi, \pi]^2$: $a(\pm \pi, y, t) = 0$
on the vertical walls and $b(x, \pm \pi, t) = 0$ on the horizontal walls, and in fact both velocity
components vanish on $\partial([-\pi, \pi]^2)$. -/
theorem swirlingVelocity_vanishes_on_boundary (T x y t : ℝ)
    (hb : (x = -Real.pi ∨ x = Real.pi) ∨ (y = -Real.pi ∨ y = Real.pi)) :
    swirlingVelocityX T x y t = 0 ∧ swirlingVelocityY T x y t = 0 := by
  rcases hb with (rfl | rfl) | (rfl | rfl) <;>
    simp [swirlingVelocityX, swirlingVelocityY, neg_div]

/-- Time-reversal symmetry of the swirling velocity field under $t \mapsto T - t$ ($T \neq 0$). -/
theorem swirlingVelocity_sub_self {T : ℝ} (hT : T ≠ 0) (x y t : ℝ) :
    swirlingVelocityX T x y (T - t) = -swirlingVelocityX T x y t ∧
      swirlingVelocityY T x y (T - t) = -swirlingVelocityY T x y t := by
  simp only [swirlingVelocityX_def, swirlingVelocityY_def, swirlingTimeModulation_sub_self hT]
  constructor <;> ring

/-- Euclidean distance $r^b(x, y) = \sqrt{(x - \frac{3}{10}\pi)^2 + y^2}$ from the center
$(\frac{3}{10}\pi, 0)$ of the swirling cosine-bell initial condition. -/
def swirlingBellDist (x y : ℝ) : ℝ :=
  Real.sqrt ((x - 3 / 10 * Real.pi) ^ 2 + y ^ 2)

theorem swirlingBellDist_def (x y : ℝ) :
    swirlingBellDist x y = Real.sqrt ((x - 3 / 10 * Real.pi) ^ 2 + y ^ 2) := rfl

/-- Nonnegativity of `Papers.arxiv_2406_01479.swirlingBellDist`, with radicand
$(x - x_0^b)^2 + y^2 \ge 0$ everywhere on $\mathbb{R}^2$. -/
theorem swirlingBellDist_nonneg (x y : ℝ) : 0 ≤ swirlingBellDist x y := Real.sqrt_nonneg _

@[simp, grind =]
theorem swirlingBellDist_center : swirlingBellDist (3 / 10 * Real.pi) 0 = 0 := by
  simp [swirlingBellDist]

/-- Continuity of `Papers.arxiv_2406_01479.swirlingBellDist` on $\mathbb{R} \times \mathbb{R}$. -/
theorem continuous_swirlingBellDist : Continuous (fun p : ℝ × ℝ ↦ swirlingBellDist p.1 p.2) :=
  Real.continuous_sqrt.comp
    (((continuous_fst.sub continuous_const).pow 2).add (continuous_snd.pow 2))

/-- Smooth cosine-bell initial condition
$u(x, y, 0) = r_0^b \cos(r^b(x,y) \pi / (2 r_0^b))^6$ for $r^b(x,y) < r_0^b = \frac{3}{10}\pi$ and
$0$ otherwise, centered at $(\frac{3}{10}\pi, 0)$. -/
def swirlingCosineBell (x y : ℝ) : ℝ :=
  if swirlingBellDist x y < 3 / 10 * Real.pi then
    3 / 10 * Real.pi *
      Real.cos (swirlingBellDist x y * Real.pi / (2 * (3 / 10 * Real.pi))) ^ 6
  else 0

theorem swirlingCosineBell_def (x y : ℝ) :
    swirlingCosineBell x y =
      if swirlingBellDist x y < 3 / 10 * Real.pi then
        3 / 10 * Real.pi *
          Real.cos (swirlingBellDist x y * Real.pi / (2 * (3 / 10 * Real.pi))) ^ 6
      else 0 := rfl

/-- Global nonnegativity $0 \le u(x, y, 0)$ of `Papers.arxiv_2406_01479.swirlingCosineBell`. -/
theorem swirlingCosineBell_nonneg (x y : ℝ) : 0 ≤ swirlingCosineBell x y := by
  rw [swirlingCosineBell_def]
  split_ifs
  · exact mul_nonneg (by positivity) (Even.pow_nonneg (by decide) _)
  · exact le_rfl

/-- Sharp upper bound $u(x, y, 0) \le \frac{3}{10}\pi$ on
`Papers.arxiv_2406_01479.swirlingCosineBell`. -/
theorem swirlingCosineBell_le (x y : ℝ) : swirlingCosineBell x y ≤ 3 / 10 * Real.pi := by
  rw [swirlingCosineBell_def]
  have hpi : (0 : ℝ) ≤ 3 / 10 * Real.pi := by positivity
  split_ifs
  · have heven : Even 6 := by decide
    have hpow : Real.cos (swirlingBellDist x y * Real.pi / (2 * (3 / 10 * Real.pi))) ^ 6 ≤ 1 := by
      rw [← heven.pow_abs]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _)
    nlinarith
  · exact hpi

/-- Peak value $u(\frac{3}{10}\pi, 0, 0) = \frac{3}{10}\pi$ attained at the center of the cosine
bell. -/
@[simp, grind =]
theorem swirlingCosineBell_center : swirlingCosineBell (3 / 10 * Real.pi) 0 = 3 / 10 * Real.pi := by
  rw [swirlingCosineBell_def, swirlingBellDist_center]
  simp [show (0 : ℝ) < 3 / 10 * Real.pi by positivity]

/-- `Papers.arxiv_2406_01479.swirlingCosineBell` vanishes identically outside the open disk of
radius $\frac{3}{10}\pi$ around $(\frac{3}{10}\pi, 0)$. -/
theorem swirlingCosineBell_eq_zero_of_le {x y : ℝ}
    (h : 3 / 10 * Real.pi ≤ swirlingBellDist x y) : swirlingCosineBell x y = 0 := by
  rw [swirlingCosineBell_def]; simp [not_lt.mpr h]

/-- `Papers.arxiv_2406_01479.swirlingCosineBell` vanishes on the entire boundary of
$[-\pi, \pi]^2$. -/
theorem swirlingCosineBell_vanishes_on_boundary {x y : ℝ}
    (hb : (x = -Real.pi ∨ x = Real.pi) ∨ (y = -Real.pi ∨ y = Real.pi)) :
    swirlingCosineBell x y = 0 := by
  apply swirlingCosineBell_eq_zero_of_le
  rw [swirlingBellDist_def]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hrad : (3 / 10 * Real.pi) ^ 2 ≤ (x - 3 / 10 * Real.pi) ^ 2 + y ^ 2 := by
    rcases hb with (rfl | rfl) | (rfl | rfl)
    · nlinarith [sq_nonneg y]
    · nlinarith [sq_nonneg y]
    · nlinarith [sq_nonneg (x - 3 / 10 * Real.pi)]
    · nlinarith [sq_nonneg (x - 3 / 10 * Real.pi)]
  simpa [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 3 / 10 * Real.pi)] using Real.sqrt_le_sqrt hrad

/-- Continuity of `Papers.arxiv_2406_01479.swirlingCosineBell` on $\mathbb{R} \times \mathbb{R}$.
-/
theorem continuous_swirlingCosineBell :
    Continuous (fun p : ℝ × ℝ ↦ swirlingCosineBell p.1 p.2) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hbd_zero : ∀ d : ℝ, d = 3 / 10 * Real.pi →
      3 / 10 * Real.pi * Real.cos (d * Real.pi / (2 * (3 / 10 * Real.pi))) ^ 6 = 0 := fun d hd ↦ by
    rw [show d * Real.pi / (2 * (3 / 10 * Real.pi)) = Real.pi / 2 by rw [hd]; field_simp,
      Real.cos_pi_div_two]; norm_num
  have hinner : Continuous (fun p : ℝ × ℝ ↦
      3 / 10 * Real.pi *
        Real.cos (swirlingBellDist p.1 p.2 * Real.pi / (2 * (3 / 10 * Real.pi))) ^ 6) :=
    continuous_const.mul ((Real.continuous_cos.comp
      ((continuous_swirlingBellDist.mul continuous_const).div_const _)).pow 6)
  have heq : (fun p : ℝ × ℝ ↦ swirlingCosineBell p.1 p.2) = fun p : ℝ × ℝ ↦
      if swirlingBellDist p.1 p.2 ≤ 3 / 10 * Real.pi then
        3 / 10 * Real.pi *
          Real.cos (swirlingBellDist p.1 p.2 * Real.pi / (2 * (3 / 10 * Real.pi))) ^ 6
      else 0 := funext fun p ↦ by
    rw [swirlingCosineBell_def]
    rcases lt_trichotomy (swirlingBellDist p.1 p.2) (3 / 10 * Real.pi) with hlt | hbd | hgt
    · simp [hlt, hlt.le]
    · simp only [hbd, lt_self_iff_false, ↓reduceIte, le_refl]
      exact (hbd_zero (swirlingBellDist p.1 p.2) hbd).symm.trans (by rw [hbd])
    · simp [not_lt.mpr hgt.le, not_le.mpr hgt]
  rw [heq]
  exact Continuous.if_le hinner continuous_const continuous_swirlingBellDist continuous_const
    fun p hp ↦ hbd_zero _ hp

/-! ### 0D2V Lenard–Bernstein linearized Fokker–Planck equation -/

/-- Printed residual operator of Eq. (3.4) (`arXiv:2406.01479v1`, Section 3.1):
$f_t + \frac{1}{\epsilon}((v_x - \overline{v}_x)f)_{v_x}
- \frac{1}{\epsilon}((v_y - \overline{v}_y)f)_{v_y}
- \frac{D}{\epsilon}(f_{v_x v_x} + f_{v_y v_y})$,
with `+` on the $v_x$-drift term and `-` on the $v_y$-drift term. -/
def printedLBFPResidual (ε D vxBar vyBar : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (vx vy t : ℝ) : ℝ :=
  deriv (fun t' ↦ f vx vy t') t +
    (1 / ε) * deriv (fun vx' ↦ (vx' - vxBar) * f vx' vy t) vx -
    (1 / ε) * deriv (fun vy' ↦ (vy' - vyBar) * f vx vy' t) vy -
    (1 / ε) * D *
      (deriv (fun vx' ↦ deriv (fun vx'' ↦ f vx'' vy t) vx') vx +
        deriv (fun vy' ↦ deriv (fun vy'' ↦ f vx vy'' t) vy') vy)

theorem printedLBFPResidual_def (ε D vxBar vyBar : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (vx vy t : ℝ) :
    printedLBFPResidual ε D vxBar vyBar f vx vy t =
      deriv (fun t' ↦ f vx vy t') t +
        (1 / ε) * deriv (fun vx' ↦ (vx' - vxBar) * f vx' vy t) vx -
        (1 / ε) * deriv (fun vy' ↦ (vy' - vyBar) * f vx vy' t) vy -
        (1 / ε) * D *
          (deriv (fun vx' ↦ deriv (fun vx'' ↦ f vx'' vy t) vx') vx +
            deriv (fun vy' ↦ deriv (fun vy'' ↦ f vx vy'' t) vy') vy) := rfl

/-- Repaired standard 0D2V Lenard–Bernstein linearized Fokker–Planck residual operator with `-` on
both drift terms:
$f_t - \frac{1}{\epsilon}((v_x - \overline{v}_x)f)_{v_x}
- \frac{1}{\epsilon}((v_y - \overline{v}_y)f)_{v_y}
- \frac{D}{\epsilon}(f_{v_x v_x} + f_{v_y v_y})$. -/
def lbfpResidual (ε D vxBar vyBar : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (vx vy t : ℝ) : ℝ :=
  deriv (fun t' ↦ f vx vy t') t -
    (1 / ε) * deriv (fun vx' ↦ (vx' - vxBar) * f vx' vy t) vx -
    (1 / ε) * deriv (fun vy' ↦ (vy' - vyBar) * f vx vy' t) vy -
    (1 / ε) * D *
      (deriv (fun vx' ↦ deriv (fun vx'' ↦ f vx'' vy t) vx') vx +
        deriv (fun vy' ↦ deriv (fun vy'' ↦ f vx vy'' t) vy') vy)

theorem lbfpResidual_def (ε D vxBar vyBar : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (vx vy t : ℝ) :
    lbfpResidual ε D vxBar vyBar f vx vy t =
      deriv (fun t' ↦ f vx vy t') t -
        (1 / ε) * deriv (fun vx' ↦ (vx' - vxBar) * f vx' vy t) vx -
        (1 / ε) * deriv (fun vy' ↦ (vy' - vyBar) * f vx vy' t) vy -
        (1 / ε) * D *
          (deriv (fun vx' ↦ deriv (fun vx'' ↦ f vx'' vy t) vx') vx +
            deriv (fun vy' ↦ deriv (fun vy'' ↦ f vx vy'' t) vy') vy) := rfl

/-- Printed Maxwellian formula of Eq. (3.5) (`arXiv:2406.01479v1`, Section 3.1)
carrying a `+` sign inside the exponential argument:
$\frac{n}{2\pi R T}\exp(((v_x - \overline{v}_x)^2 + (v_y - \overline{v}_y)^2)/(2RT))$. -/
def printedMaxwellian2D (n R T vxBar vyBar vx vy : ℝ) : ℝ :=
  n / (2 * Real.pi * R * T) *
    Real.exp (((vx - vxBar) ^ 2 + (vy - vyBar) ^ 2) / (2 * R * T))

theorem printedMaxwellian2D_def (n R T vxBar vyBar vx vy : ℝ) :
    printedMaxwellian2D n R T vxBar vyBar vx vy =
      n / (2 * Real.pi * R * T) *
        Real.exp (((vx - vxBar) ^ 2 + (vy - vyBar) ^ 2) / (2 * R * T)) := rfl

/-- Standard two-dimensional Gaussian Maxwellian equilibrium
$f_M(v_x, v_y) = \frac{n}{2\pi R T}
\exp\left(-\frac{(v_x - \overline{v}_x)^2 + (v_y - \overline{v}_y)^2}{2RT}\right)$. -/
def gaussianMaxwellian2D (n R T vxBar vyBar vx vy : ℝ) : ℝ :=
  n / (2 * Real.pi * R * T) *
    Real.exp (-(((vx - vxBar) ^ 2 + (vy - vyBar) ^ 2) / (2 * R * T)))

theorem gaussianMaxwellian2D_def (n R T vxBar vyBar vx vy : ℝ) :
    gaussianMaxwellian2D n R T vxBar vyBar vx vy =
      n / (2 * Real.pi * R * T) *
        Real.exp (-(((vx - vxBar) ^ 2 + (vy - vyBar) ^ 2) / (2 * R * T))) := rfl

/-- Joint $C^\infty$ smoothness of `Papers.arxiv_2406_01479.gaussianMaxwellian2D` on
$\mathbb{R} \times \mathbb{R}$. -/
theorem contDiff_gaussianMaxwellian2D (n R T vxBar vyBar : ℝ) :
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ gaussianMaxwellian2D n R T vxBar vyBar p.1 p.2) := by
  have hexp : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦
      -(((p.1 - vxBar) ^ 2 + (p.2 - vyBar) ^ 2) / (2 * R * T))) :=
    ((((contDiff_fst.sub contDiff_const).pow 2).add
      ((contDiff_snd.sub contDiff_const).pow 2)).div_const (2 * R * T)).neg
  exact contDiff_const.mul (Real.contDiff_exp.comp hexp)

private lemma gen_maxwellian_slice_derivs (s c C a b x : ℝ) (hC : C ≠ 0) :
    let F := fun u ↦ a * Real.exp (s * (((u - c) ^ 2 + b) / (2 * C)))
    deriv (fun u ↦ (u - c) * F u) x = (1 + s * (x - c) ^ 2 / C) * F x ∧
      deriv (fun u ↦ deriv F u) x = (s / C + s ^ 2 * (x - c) ^ 2 / C ^ 2) * F x := by
  intro F
  have hF : ∀ u, HasDerivAt F ((s * (u - c) / C) * F u) u := fun u ↦ by
    have hsq : HasDerivAt (fun r ↦ (r - c) ^ 2) (2 * (u - c)) u :=
      (((hasDerivAt_id u).sub_const c).fun_pow 2).congr_deriv (by simp)
    exact ((((hsq.add_const b).div_const (2 * C)).const_mul s).exp.const_mul a).congr_deriv
      (by dsimp [F]; field_simp)
  have h1 : deriv (fun u ↦ (u - c) * F u) x = (1 + s * (x - c) ^ 2 / C) * F x := by
    have hd : HasDerivAt (fun u ↦ (u - c) * F u) (F x + (x - c) * (s * (x - c) / C * F x)) x := by
      simpa using ((hasDerivAt_id x).sub_const c).fun_mul (hF x)
    rw [hd.deriv]; field_simp
  have h2 : deriv (fun u ↦ deriv F u) x = (s / C + s ^ 2 * (x - c) ^ 2 / C ^ 2) * F x := by
    rw [show (fun u ↦ deriv F u) = fun u ↦ (s * (u - c) / C) * F u from
      funext fun u ↦ (hF u).deriv]
    have hlin : HasDerivAt (fun u ↦ s * (u - c) / C) (s / C) x := by
      simpa using (((hasDerivAt_id x).sub_const c).const_mul s).div_const C
    rw [(hlin.fun_mul (hF x)).deriv]; field_simp
  exact ⟨h1, h2⟩

private lemma maxwellian2D_derivs_of_eq {F : ℝ → ℝ → ℝ} {s n R T vxBar vyBar : ℝ}
    (hR : R ≠ 0) (hT : T ≠ 0)
    (hF : ∀ x y, F x y = n / (2 * Real.pi * R * T) *
      Real.exp (s * (((x - vxBar) ^ 2 + (y - vyBar) ^ 2) / (2 * (R * T)))))
    (vx vy : ℝ) :
    deriv (fun x ↦ (x - vxBar) * F x vy) vx = (1 + s * (vx - vxBar) ^ 2 / (R * T)) * F vx vy ∧
      deriv (fun y ↦ (y - vyBar) * F vx y) vy = (1 + s * (vy - vyBar) ^ 2 / (R * T)) * F vx vy ∧
      deriv (fun x ↦ deriv (fun x' ↦ F x' vy) x) vx =
        (s / (R * T) + s ^ 2 * (vx - vxBar) ^ 2 / (R * T) ^ 2) * F vx vy ∧
      deriv (fun y ↦ deriv (fun y' ↦ F vx y') y) vy =
        (s / (R * T) + s ^ 2 * (vy - vyBar) ^ 2 / (R * T) ^ 2) * F vx vy := by
  have hRT : R * T ≠ 0 := mul_ne_zero hR hT
  obtain ⟨hdx, hdxx⟩ := gen_maxwellian_slice_derivs s vxBar (R * T)
    (n / (2 * Real.pi * R * T)) ((vy - vyBar) ^ 2) vx hRT
  obtain ⟨hdy, hdyy⟩ := gen_maxwellian_slice_derivs s vyBar (R * T)
    (n / (2 * Real.pi * R * T)) ((vx - vxBar) ^ 2) vy hRT
  have hxEq : (fun x ↦ F x vy) = fun x ↦ n / (2 * Real.pi * R * T) *
      Real.exp (s * (((x - vxBar) ^ 2 + (vy - vyBar) ^ 2) / (2 * (R * T)))) :=
    funext fun x ↦ hF x vy
  have hyEq : (fun y ↦ F vx y) = fun y ↦ n / (2 * Real.pi * R * T) *
      Real.exp (s * (((y - vyBar) ^ 2 + (vx - vxBar) ^ 2) / (2 * (R * T)))) :=
    funext fun y ↦ by rw [hF vx y, add_comm ((vx - vxBar) ^ 2)]
  have hfxv : (fun u ↦ n / (2 * Real.pi * R * T) *
      Real.exp (s * (((u - vxBar) ^ 2 + (vy - vyBar) ^ 2) / (2 * (R * T))))) vx = F vx vy :=
    (hF vx vy).symm
  have hfyv : (fun u ↦ n / (2 * Real.pi * R * T) *
      Real.exp (s * (((u - vyBar) ^ 2 + (vx - vxBar) ^ 2) / (2 * (R * T))))) vy = F vx vy :=
    by dsimp; rw [hF vx vy, add_comm ((vx - vxBar) ^ 2)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show (fun x ↦ (x - vxBar) * F x vy) = _ from
      funext fun x ↦ congrArg ((x - vxBar) * ·) (congr_fun hxEq x)]; exact hdx.trans (by rw [hfxv])
  · rw [show (fun y ↦ (y - vyBar) * F vx y) = _ from
      funext fun y ↦ congrArg ((y - vyBar) * ·) (congr_fun hyEq y)]; exact hdy.trans (by rw [hfyv])
  · rw [show (fun x ↦ deriv (fun x' ↦ F x' vy) x) = _ from
      funext fun x ↦ congrArg (fun g ↦ deriv g x) hxEq]; exact hdxx.trans (by rw [hfxv])
  · rw [show (fun y ↦ deriv (fun y' ↦ F vx y') y) = _ from
      funext fun y ↦ congrArg (fun g ↦ deriv g y) hyEq]; exact hdyy.trans (by rw [hfyv])

/-- Verification that the paper's stated parameters for Eq. (3.4) and
Eq. (3.5) satisfy $v_{th} = \sqrt{2RT} = \sqrt{2D} = 1$ and $(1, 1) \in
[-2\pi, 2\pi]^2$. -/
theorem lbfp_paper_parameters :
    Real.sqrt (2 * ((1 : ℝ) / 6) * 3) = 1 ∧
      Real.sqrt (2 * ((1 : ℝ) / 2)) = 1 ∧
      ((1 : ℝ), (1 : ℝ)) ∈ Set.Icc (-2 * Real.pi) (2 * Real.pi) ×ˢ
        Set.Icc (-2 * Real.pi) (2 * Real.pi) :=
  ⟨by norm_num, by norm_num,
    ⟨⟨by linarith [Real.two_le_pi], by linarith [Real.two_le_pi]⟩,
      ⟨by linarith [Real.two_le_pi], by linarith [Real.two_le_pi]⟩⟩⟩

/-- Counterexample for Eq. (3.4) + Eq. (3.5) verbatim (`arXiv:2406.01479v1`,
Section 3.1): under the paper's parameters ($\epsilon = 1, R = 1/6, T = 3, D = 1/2, n = \pi,
\overline{v}_x = \overline{v}_y = 1$), evaluating `printedLBFPResidual` on `printedMaxwellian2D`
at $(v_x, v_y, t) = (1, 1, 0) \in [-2\pi, 2\pi]^2 \times \{0\}$ gives $-2 \ne 0$. -/
theorem printedLBFPResidual_printedMaxwellian2D_ne_zero :
    printedLBFPResidual 1 (1 / 2) 1 1
        (fun vx vy _ ↦ printedMaxwellian2D Real.pi (1 / 6) 3 1 1 vx vy) 1 1 0 = -2 ∧
      printedLBFPResidual 1 (1 / 2) 1 1
        (fun vx vy _ ↦ printedMaxwellian2D Real.pi (1 / 6) 3 1 1 vx vy) 1 1 0 ≠ 0 := by
  obtain ⟨hdx, hdy, hdxx, hdyy⟩ := maxwellian2D_derivs_of_eq
    (F := printedMaxwellian2D Real.pi (1 / 6) 3 1 1) (s := 1) (n := Real.pi)
    (R := 1 / 6) (T := 3) (vxBar := 1) (vyBar := 1) (by norm_num) (by norm_num)
    (fun x y ↦ by rw [printedMaxwellian2D_def]; ring_nf) 1 1
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h1 : printedMaxwellian2D Real.pi (1 / 6) 3 1 1 1 1 = 1 := by
    rw [printedMaxwellian2D_def]; field_simp; norm_num
  have hval : printedLBFPResidual 1 (1 / 2) 1 1
      (fun vx vy _ ↦ printedMaxwellian2D Real.pi (1 / 6) 3 1 1 vx vy) 1 1 0 = -2 := by
    rw [printedLBFPResidual_def, deriv_const, hdx, hdy, hdxx, hdyy, h1]; norm_num
  exact ⟨hval, by rw [hval]; norm_num⟩

/-- Counterexample for Eq. (3.5) (`arXiv:2406.01479v1`, Section 3.1) inside the
repaired Lenard–Bernstein operator: under the paper's parameters, evaluating `lbfpResidual` on
`printedMaxwellian2D` at $(v_x, v_y, t) = (1, 1, 0) \in [-2\pi, 2\pi]^2 \times \{0\}$ gives
$-4 \ne 0$. -/
theorem lbfpResidual_printedMaxwellian2D_ne_zero :
    lbfpResidual 1 (1 / 2) 1 1
        (fun vx vy _ ↦ printedMaxwellian2D Real.pi (1 / 6) 3 1 1 vx vy) 1 1 0 = -4 ∧
      lbfpResidual 1 (1 / 2) 1 1
        (fun vx vy _ ↦ printedMaxwellian2D Real.pi (1 / 6) 3 1 1 vx vy) 1 1 0 ≠ 0 := by
  obtain ⟨hdx, hdy, hdxx, hdyy⟩ := maxwellian2D_derivs_of_eq
    (F := printedMaxwellian2D Real.pi (1 / 6) 3 1 1) (s := 1) (n := Real.pi)
    (R := 1 / 6) (T := 3) (vxBar := 1) (vyBar := 1) (by norm_num) (by norm_num)
    (fun x y ↦ by rw [printedMaxwellian2D_def]; ring_nf) 1 1
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h1 : printedMaxwellian2D Real.pi (1 / 6) 3 1 1 1 1 = 1 := by
    rw [printedMaxwellian2D_def]; field_simp; norm_num
  have hval : lbfpResidual 1 (1 / 2) 1 1
      (fun vx vy _ ↦ printedMaxwellian2D Real.pi (1 / 6) 3 1 1 vx vy) 1 1 0 = -4 := by
    rw [lbfpResidual_def, deriv_const, hdx, hdy, hdxx, hdyy, h1]; norm_num
  exact ⟨hval, by rw [hval]; norm_num⟩

/-- Counterexample for Eq. (3.4) (`arXiv:2406.01479v1`, Section 3.1) applied to the
standard Gaussian Maxwellian: under the paper's parameters, evaluating `printedLBFPResidual` on
`gaussianMaxwellian2D` at $(v_x, v_y, t) = (1, 1, 0) \in [-2\pi, 2\pi]^2 \times \{0\}$ gives
$2 \ne 0$. -/
theorem printedLBFPResidual_gaussianMaxwellian2D_ne_zero :
    printedLBFPResidual 1 (1 / 2) 1 1
        (fun vx vy _ ↦ gaussianMaxwellian2D Real.pi (1 / 6) 3 1 1 vx vy) 1 1 0 = 2 ∧
      printedLBFPResidual 1 (1 / 2) 1 1
        (fun vx vy _ ↦ gaussianMaxwellian2D Real.pi (1 / 6) 3 1 1 vx vy) 1 1 0 ≠ 0 := by
  obtain ⟨hdx, hdy, hdxx, hdyy⟩ := maxwellian2D_derivs_of_eq
    (F := gaussianMaxwellian2D Real.pi (1 / 6) 3 1 1) (s := -1) (n := Real.pi)
    (R := 1 / 6) (T := 3) (vxBar := 1) (vyBar := 1) (by norm_num) (by norm_num)
    (fun x y ↦ by rw [gaussianMaxwellian2D_def]; ring_nf) 1 1
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h1 : gaussianMaxwellian2D Real.pi (1 / 6) 3 1 1 1 1 = 1 := by
    rw [gaussianMaxwellian2D_def]; field_simp; norm_num
  have hval : printedLBFPResidual 1 (1 / 2) 1 1
      (fun vx vy _ ↦ gaussianMaxwellian2D Real.pi (1 / 6) 3 1 1 vx vy) 1 1 0 = 2 := by
    rw [printedLBFPResidual_def, deriv_const, hdx, hdy, hdxx, hdyy, h1]; norm_num
  exact ⟨hval, by rw [hval]; norm_num⟩

/-- Sharp repaired equilibrium theorem for the 0D2V Lenard–Bernstein linearized Fokker–Planck
equation: for all nonzero parameters $\epsilon \neq 0$, $R \neq 0$, $T \neq 0$ with $D = R T$
and arbitrary $n, \overline{v}_x, \overline{v}_y \in \mathbb{R}$, the standard Maxwellian
`Papers.arxiv_2406_01479.gaussianMaxwellian2D` solves `lbfpResidual` identically at every point
$(v_x, v_y, t) \in \mathbb{R}^3$. -/
theorem lbfpResidual_gaussianMaxwellian2D {ε R T : ℝ} (hε : ε ≠ 0) (hR : R ≠ 0) (hT : T ≠ 0)
    (n vxBar vyBar vx vy t : ℝ) :
    lbfpResidual ε (R * T) vxBar vyBar
      (fun x y _ ↦ gaussianMaxwellian2D n R T vxBar vyBar x y) vx vy t = 0 := by
  obtain ⟨hdx, hdy, hdxx, hdyy⟩ := maxwellian2D_derivs_of_eq
    (F := gaussianMaxwellian2D n R T vxBar vyBar) (s := -1) (n := n)
    (vxBar := vxBar) (vyBar := vyBar) hR hT
    (fun x y ↦ by rw [gaussianMaxwellian2D_def]; ring_nf) vx vy
  rw [lbfpResidual_def, deriv_const, hdx, hdy, hdxx, hdyy]
  field_simp; ring

/-- Specialization of `Papers.arxiv_2406_01479.lbfpResidual_gaussianMaxwellian2D` to the paper's
parameters $\epsilon = 1, R = 1/6, T = 3, D = 1/2, n = \pi, \overline{v}_x = \overline{v}_y = 1$.
-/
theorem lbfpResidual_gaussianMaxwellian2D_paper (vx vy t : ℝ) :
    lbfpResidual 1 (1 / 2) 1 1
      (fun x y _ ↦ gaussianMaxwellian2D Real.pi (1 / 6) 3 1 1 x y) vx vy t = 0 := by
  rw [show (1 / 2 : ℝ) = (1 / 6) * 3 by norm_num]
  exact lbfpResidual_gaussianMaxwellian2D one_ne_zero (by norm_num) (by norm_num)
    Real.pi 1 1 vx vy t

private lemma gaussianMaxwellian2D_factor (n R T vxBar vyBar vx vy : ℝ) :
    gaussianMaxwellian2D n R T vxBar vyBar vx vy =
      (n / (2 * Real.pi * R * T)) *
        (Real.exp (-(1 / (2 * R * T)) * (vx - vxBar) ^ 2) *
          Real.exp (-(1 / (2 * R * T)) * (vy - vyBar) ^ 2)) := by
  rw [gaussianMaxwellian2D_def, ← Real.exp_add]; congr 2; ring

private lemma integrable_gaussianMaxwellian2D {R T : ℝ} (hR : 0 < R) (hT : 0 < T)
    (n vxBar vyBar : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ gaussianMaxwellian2D n R T vxBar vyBar p.1 p.2) := by
  have hb : 0 < 1 / (2 * R * T) := by positivity
  refine ((((integrable_exp_neg_mul_sq hb).comp_sub_right vxBar).mul_prod
    ((integrable_exp_neg_mul_sq hb).comp_sub_right vyBar)).const_mul
    (n / (2 * Real.pi * R * T))).congr ?_
  filter_upwards with p; rw [gaussianMaxwellian2D_factor]

private lemma integral_sub_right_real (f : ℝ → ℝ) (c : ℝ) :
    ∫ x : ℝ, f (x - c) = ∫ x : ℝ, f x := by
  simpa [sub_eq_add_neg] using integral_add_right_eq_self f (-c)

private lemma integral_mul_exp_shift {b c : ℝ} (hb : 0 < b) :
    ∫ x : ℝ, x * Real.exp (-b * (x - c) ^ 2) = c * Real.sqrt (Real.pi / b) := by
  have hodd : ∫ x : ℝ, (x - c) * Real.exp (-b * (x - c) ^ 2) = 0 := by
    rw [integral_sub_right_real (fun u : ℝ ↦ u * Real.exp (-b * u ^ 2)) c]
    have heq := integral_neg_eq_self (fun u : ℝ ↦ u * Real.exp (-b * u ^ 2)) volume
    have hneg : ∫ u : ℝ, u * Real.exp (-b * u ^ 2) =
        -∫ u : ℝ, (-u) * Real.exp (-b * (-u) ^ 2) := by
      rw [← integral_neg]; congr 1; ext u; simp
    linarith
  rw [show (fun x : ℝ ↦ x * Real.exp (-b * (x - c) ^ 2)) =
      fun x ↦ (x - c) * Real.exp (-b * (x - c) ^ 2) + c * Real.exp (-b * (x - c) ^ 2) from
    funext fun x ↦ by ring,
    integral_add ((integrable_mul_exp_neg_mul_sq hb).comp_sub_right c)
      (((integrable_exp_neg_mul_sq hb).comp_sub_right c).const_mul c),
    hodd, zero_add, integral_const_mul,
    integral_sub_right_real (fun x : ℝ ↦ Real.exp (-b * x ^ 2)) c, integral_gaussian]

private lemma sqrt_pi_div_gaussian_sq {R T : ℝ} (hR : 0 < R) (hT : 0 < T) :
    Real.sqrt (Real.pi / (1 / (2 * R * T))) * Real.sqrt (Real.pi / (1 / (2 * R * T))) =
      2 * Real.pi * R * T := by
  rw [← Real.sqrt_mul (by positivity)]
  have hpos : (0 : ℝ) ≤ 2 * Real.pi * R * T := by positivity
  rw [show Real.pi / (1 / (2 * R * T)) * (Real.pi / (1 / (2 * R * T))) =
    (2 * Real.pi * R * T) ^ 2 by field_simp, Real.sqrt_sq hpos]

/-- Exact total mass $\iint_{\mathbb{R}^2} f_M(v_x, v_y)\,dv_x\,dv_y = n$ of
`Papers.arxiv_2406_01479.gaussianMaxwellian2D` whenever $R > 0$ and $T > 0$. -/
theorem integral_gaussianMaxwellian2D {R T : ℝ} (hR : 0 < R) (hT : 0 < T) (n vxBar vyBar : ℝ) :
    ∫ p : ℝ × ℝ, gaussianMaxwellian2D n R T vxBar vyBar p.1 p.2 = n := by
  have heq : (fun p : ℝ × ℝ ↦ gaussianMaxwellian2D n R T vxBar vyBar p.1 p.2) =
      fun p : ℝ × ℝ ↦ (n / (2 * Real.pi * R * T)) *
        (Real.exp (-(1 / (2 * R * T)) * (p.1 - vxBar) ^ 2) *
          Real.exp (-(1 / (2 * R * T)) * (p.2 - vyBar) ^ 2)) :=
    funext fun p ↦ gaussianMaxwellian2D_factor n R T vxBar vyBar p.1 p.2
  rw [heq, integral_const_mul, Measure.volume_eq_prod,
    integral_prod_mul (fun x : ℝ ↦ Real.exp (-(1 / (2 * R * T)) * (x - vxBar) ^ 2))
      (fun y : ℝ ↦ Real.exp (-(1 / (2 * R * T)) * (y - vyBar) ^ 2)),
    integral_sub_right_real (fun x : ℝ ↦ Real.exp (-(1 / (2 * R * T)) * x ^ 2)) vxBar,
    integral_sub_right_real (fun y : ℝ ↦ Real.exp (-(1 / (2 * R * T)) * y ^ 2)) vyBar,
    integral_gaussian, sqrt_pi_div_gaussian_sq hR hT]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

/-- Exact $v_x$-momentum $\iint_{\mathbb{R}^2} v_x f_M(v_x, v_y)\,dv_x\,dv_y = n \overline{v}_x$
of `Papers.arxiv_2406_01479.gaussianMaxwellian2D` for $R > 0$ and $T > 0$. -/
theorem integral_vx_mul_gaussianMaxwellian2D {R T : ℝ} (hR : 0 < R) (hT : 0 < T)
    (n vxBar vyBar : ℝ) :
    ∫ p : ℝ × ℝ, p.1 * gaussianMaxwellian2D n R T vxBar vyBar p.1 p.2 = n * vxBar := by
  have hb : 0 < 1 / (2 * R * T) := by positivity
  have heq : (fun p : ℝ × ℝ ↦ p.1 * gaussianMaxwellian2D n R T vxBar vyBar p.1 p.2) =
      fun p : ℝ × ℝ ↦ (n / (2 * Real.pi * R * T)) *
        ((p.1 * Real.exp (-(1 / (2 * R * T)) * (p.1 - vxBar) ^ 2)) *
          Real.exp (-(1 / (2 * R * T)) * (p.2 - vyBar) ^ 2)) :=
    funext fun p ↦ by rw [gaussianMaxwellian2D_factor]; ring
  rw [heq, integral_const_mul, Measure.volume_eq_prod,
    integral_prod_mul (fun x : ℝ ↦ x * Real.exp (-(1 / (2 * R * T)) * (x - vxBar) ^ 2))
      (fun y : ℝ ↦ Real.exp (-(1 / (2 * R * T)) * (y - vyBar) ^ 2)),
    integral_mul_exp_shift hb,
    integral_sub_right_real (fun y : ℝ ↦ Real.exp (-(1 / (2 * R * T)) * y ^ 2)) vyBar,
    integral_gaussian, show n / (2 * Real.pi * R * T) *
      (vxBar * Real.sqrt (Real.pi / (1 / (2 * R * T))) * Real.sqrt (Real.pi / (1 / (2 * R * T)))) =
      n / (2 * Real.pi * R * T) * vxBar *
      (Real.sqrt (Real.pi / (1 / (2 * R * T))) * Real.sqrt (Real.pi / (1 / (2 * R * T)))) by ring,
    sqrt_pi_div_gaussian_sq hR hT]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

/-- Exact $v_y$-momentum $\iint_{\mathbb{R}^2} v_y f_M(v_x, v_y)\,dv_x\,dv_y = n \overline{v}_y$
of `Papers.arxiv_2406_01479.gaussianMaxwellian2D` for $R > 0$ and $T > 0$. -/
theorem integral_vy_mul_gaussianMaxwellian2D {R T : ℝ} (hR : 0 < R) (hT : 0 < T)
    (n vxBar vyBar : ℝ) :
    ∫ p : ℝ × ℝ, p.2 * gaussianMaxwellian2D n R T vxBar vyBar p.1 p.2 = n * vyBar := by
  have hb : 0 < 1 / (2 * R * T) := by positivity
  have heq : (fun p : ℝ × ℝ ↦ p.2 * gaussianMaxwellian2D n R T vxBar vyBar p.1 p.2) =
      fun p : ℝ × ℝ ↦ (n / (2 * Real.pi * R * T)) *
        (Real.exp (-(1 / (2 * R * T)) * (p.1 - vxBar) ^ 2) *
          (p.2 * Real.exp (-(1 / (2 * R * T)) * (p.2 - vyBar) ^ 2))) :=
    funext fun p ↦ by rw [gaussianMaxwellian2D_factor]; ring
  rw [heq, integral_const_mul, Measure.volume_eq_prod,
    integral_prod_mul (fun x : ℝ ↦ Real.exp (-(1 / (2 * R * T)) * (x - vxBar) ^ 2))
      (fun y : ℝ ↦ y * Real.exp (-(1 / (2 * R * T)) * (y - vyBar) ^ 2)),
    integral_sub_right_real (fun x : ℝ ↦ Real.exp (-(1 / (2 * R * T)) * x ^ 2)) vxBar,
    integral_gaussian, integral_mul_exp_shift hb, show n / (2 * Real.pi * R * T) *
      (Real.sqrt (Real.pi / (1 / (2 * R * T))) *
        (vyBar * Real.sqrt (Real.pi / (1 / (2 * R * T))))) = n / (2 * Real.pi * R * T) * vyBar *
      (Real.sqrt (Real.pi / (1 / (2 * R * T))) * Real.sqrt (Real.pi / (1 / (2 * R * T)))) by ring,
    sqrt_pi_div_gaussian_sq hR hT]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

/-- Exact total mass $n_1 + n_2$ of a bi-Maxwellian superposition $f_{M1} + f_{M2}$ as in
Table 3.3 (`arXiv:2406.01479v1`, Section 3.1). -/
theorem integral_doubleGaussianMaxwellian2D {R T₁ T₂ : ℝ} (hR : 0 < R) (hT₁ : 0 < T₁)
    (hT₂ : 0 < T₂) (n₁ n₂ vxBar₁ vyBar₁ vxBar₂ vyBar₂ : ℝ) :
    ∫ p : ℝ × ℝ,
      gaussianMaxwellian2D n₁ R T₁ vxBar₁ vyBar₁ p.1 p.2 +
        gaussianMaxwellian2D n₂ R T₂ vxBar₂ vyBar₂ p.1 p.2 =
      n₁ + n₂ := by
  rw [integral_add (integrable_gaussianMaxwellian2D hR hT₁ n₁ vxBar₁ vyBar₁)
      (integrable_gaussianMaxwellian2D hR hT₂ n₂ vxBar₂ vyBar₂),
    integral_gaussianMaxwellian2D hR hT₁, integral_gaussianMaxwellian2D hR hT₂]


end Papers.arxiv_2406_01479
