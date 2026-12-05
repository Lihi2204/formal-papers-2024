module

/- Source paper provenance (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiazhong Mei and J. Nathan Kutz,
   "Long Sequence Decoder Network for Mobile Sensing", arXiv:2407.10338 (v1),
   https://arxiv.org/abs/2407.10338v1. Dedicated to the public domain under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   definitions, derivations, and statement-discrepancy counterexamples formalized in Lean 4; no
   endorsement by the original authors is implied.
-/
public import PaperLib.Analysis.PDE.IncompressibleFluid

import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Double-Gyre Flow, Incompressibility, Vorticity, and Passive Mobile Sensors (`arXiv:2407.10338`)

Formalization of the time-dependent double-gyre dynamical system and passive mobile sensor model
from Section 3.1 (Double Gyre) of Jiazhong Mei and J. Nathan Kutz, *Long Sequence Decoder Network
for Mobile Sensing* (`3-results.tex`, lines 29–55,
`arXiv:2407.10338v1`).

## Main declarations

* `MobileSensing.DoubleGyreParams`, `MobileSensing.paperDoubleGyreParams`,
  `MobileSensing.doubleGyreDomain`: parameter triple $(A, \omega, \varepsilon)$, paper values
  $(1/2, 2\pi, 1/4)$, and closed bounded rectangle $[0, 2] \times [0, 1] \subset \mathbb{R}^2$.
* `MobileSensing.doubleGyreF`, `MobileSensing.doubleGyreFx`, `MobileSensing.doubleGyreFxx`:
  spatial modulation $f(x, t) = \varepsilon \sin(\omega t) x^2 + x - 2\varepsilon \sin(\omega t) x$,
  first and second $x$-derivatives, boundary values, and periodicity.
* `MobileSensing.doubleGyrePsi`: stream function $\psi(x, y, t) = A \sin(\pi f(x, t)) \sin(\pi y)$,
  partial derivatives, boundary vanishing on $[0, 2] \times [0, 1]$, and time-periodicity.
* `MobileSensing.doubleGyreVelocity`,
  `MobileSensing.isClassicalDivergenceFreeOn_doubleGyreVelocity`: Hamiltonian velocity
  $(-\partial_y \psi, \partial_x \psi)$ on `EuclideanSpace ℝ (Fin 2)`, differentiability, classical
  divergence-freeness via `TauCeti.PDE.IsClassicalDivergenceFreeOn`, and no-penetration conditions.
* `MobileSensing.doubleGyreVorticity`: exact scalar vorticity $\zeta = \partial_x v_y -
  \partial_y v_x = \Delta \psi$, proved equal to the curl derivative difference and $\Delta \psi$.
* `MobileSensing.IsPassiveSensorTrajectory`: passive sensor trajectories with stagnation
  witnesses, stream-function conservation at $\varepsilon = 0$, and speed bounds.
* `MobileSensing.doubleGyreVelocityPrinted`,
  `MobileSensing.erratum_doubleGyreVelocityPrinted_ne_streamDeriv`,
  `MobileSensing.erratum_doubleGyreVelocityPrinted_not_divergenceFree`,
  `MobileSensing.erratum_paperDoubleGyre_speed_gt_pi_mul_A`: compiled counterexamples for the two
  discrepancies in `3-results.tex`.

## Source correspondence

* `3-results.tex`, Section 3.1 (lines 29–55):
  * Eq. (9) (lines 33–38): `DoubleGyreParams`, `doubleGyreDomain`, `doubleGyreF`, `doubleGyreFx`,
    `doubleGyreFxx`, `doubleGyrePsi`.
  * Line 39: `paperDoubleGyreParams`, `doubleGyreVelocity_paper_add_one`,
    `norm_doubleGyreVelocity_le_of_eps_zero`, `norm_doubleGyreVelocity_le_on_domain`,
    `erratum_paperDoubleGyre_speed_gt_pi_mul_A`.
  * Line 40: `doubleGyreVorticity`, `doubleGyreVorticity_eq_curl_deriv`,
    `doubleGyreVorticity_eq_laplacian`.
  * Line 42: `IsPassiveSensorTrajectory`.
  * Eq. (10) (lines 44–49): `doubleGyreVelocity`, `isClassicalDivergenceFreeOn_doubleGyreVelocity`,
    `doubleGyreVelocityPrinted`, `erratum_doubleGyreVelocityPrinted_ne_streamDeriv`,
    `erratum_doubleGyreVelocityPrinted_not_divergenceFree`.

## Formalization Notes

1. `3-results.tex`, Eq. (10) (line 47) prints a minus sign in the second velocity component,
   $-\pi A \cos(\pi f(x,t)) \sin(\pi y) \, df/dx$, contradicting $+\partial\psi/\partial x$ on
   line 46 and breaking incompressibility (`pointwiseDiv` at `(0, 0, 0)` equals $-\pi^2 \ne 0$).
2. `3-results.tex`, line 39 states for $(A, \omega, \varepsilon) = (0.5, 2\pi, 0.25)$ that the
   flow has period $1$ and max velocity $\pi A \approx 1.57$. The time period is $1$ and the max
   speed at $\varepsilon = 0$ is $\pi A$, but at $\varepsilon = 0.25$ the point $(2, 1/2) \in
   [0, 2] \times [0, 1]$ at $t = 1/4$ attains speed $(3/2)\pi A > \pi A$, the sharp maximum.
-/

@[expose] public section

noncomputable section

namespace MobileSensing

open InnerProductSpace Laplacian Set
open scoped Topology

/-! ### 1. Parameters and Spatial Domain -/

section ParamsAndDomain

/-- Parameters $(A, \omega, \varepsilon)$ governing the double-gyre stream function, forcing
frequency, and time-periodic horizontal perturbation amplitude. -/
@[ext]
structure DoubleGyreParams where
  /-- Stream-function amplitude $A$. -/
  A : ℝ
  /-- Angular forcing frequency $\omega$. -/
  ω : ℝ
  /-- Perturbation amplitude $\varepsilon$ in the spatial modulation function $f(x, t)$. -/
  ε : ℝ

/-- Parameter values $A = 1/2$, $\omega = 2\pi$, $\varepsilon = 1/4$ for the double-gyre flow. -/
def paperDoubleGyreParams : DoubleGyreParams := ⟨1 / 2, 2 * Real.pi, 1 / 4⟩

theorem paperDoubleGyreParams_def :
    paperDoubleGyreParams = ⟨1 / 2, 2 * Real.pi, 1 / 4⟩ := rfl
@[simp, grind =] theorem paperDoubleGyreParams_A : paperDoubleGyreParams.A = 1 / 2 := rfl
@[simp, grind =] theorem paperDoubleGyreParams_ω : paperDoubleGyreParams.ω = 2 * Real.pi := rfl
@[simp, grind =] theorem paperDoubleGyreParams_ε : paperDoubleGyreParams.ε = 1 / 4 := rfl

/-- The rectangular spatial domain $[0, 2] \times [0, 1] \subseteq \mathbb{R}^2$ in
`EuclideanSpace ℝ (Fin 2)`. -/
def doubleGyreDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {q | 0 ≤ q 0 ∧ q 0 ≤ 2 ∧ 0 ≤ q 1 ∧ q 1 ≤ 1}

theorem doubleGyreDomain_def :
    doubleGyreDomain = {q : EuclideanSpace ℝ (Fin 2) | 0 ≤ q 0 ∧ q 0 ≤ 2 ∧ 0 ≤ q 1 ∧ q 1 ≤ 1} :=
  rfl

@[simp, grind =] theorem mem_doubleGyreDomain_iff {q : EuclideanSpace ℝ (Fin 2)} :
    q ∈ doubleGyreDomain ↔ 0 ≤ q 0 ∧ q 0 ≤ 2 ∧ 0 ≤ q 1 ∧ q 1 ≤ 1 := Iff.rfl

/-- The double-gyre domain $[0, 2] \times [0, 1]$ is closed in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isClosed_doubleGyreDomain : IsClosed doubleGyreDomain := by
  have h0 : Continuous fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have h1 : Continuous fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  exact (isClosed_le continuous_const h0).inter ((isClosed_le h0 continuous_const).inter
    ((isClosed_le continuous_const h1).inter (isClosed_le h1 continuous_const)))

/-- The double-gyre domain $[0, 2] \times [0, 1]$ is compact in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isCompact_doubleGyreDomain : IsCompact doubleGyreDomain := by
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 3).of_isClosed_subset
    isClosed_doubleGyreDomain fun q hq ↦ ?_
  rw [mem_doubleGyreDomain_iff] at hq
  rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg q) (by norm_num),
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  nlinarith

/-- The origin $(0, 0)$ belongs to `[0, 2] × [0, 1]`. -/
theorem zero_mem_doubleGyreDomain : (0 : EuclideanSpace ℝ (Fin 2)) ∈ doubleGyreDomain := by simp

end ParamsAndDomain

/-! ### 2. Spatial Modulation Function $f(x, t)$ and Derivatives -/

section ModulationFunction

/-- Time-periodic spatial modulation function
$f(x, t) = \varepsilon \sin(\omega t) x^2 + x - 2 \varepsilon \sin(\omega t) x$. -/
def doubleGyreF (p : DoubleGyreParams) (x t : ℝ) : ℝ :=
  p.ε * Real.sin (p.ω * t) * x ^ 2 + x - 2 * p.ε * Real.sin (p.ω * t) * x

theorem doubleGyreF_def (p : DoubleGyreParams) (x t : ℝ) :
    doubleGyreF p x t =
      p.ε * Real.sin (p.ω * t) * x ^ 2 + x - 2 * p.ε * Real.sin (p.ω * t) * x := rfl

/-- First spatial derivative
$\partial_x f(x, t) = 2 \varepsilon \sin(\omega t) x + 1 - 2 \varepsilon \sin(\omega t)$. -/
def doubleGyreFx (p : DoubleGyreParams) (x t : ℝ) : ℝ :=
  2 * p.ε * Real.sin (p.ω * t) * x + 1 - 2 * p.ε * Real.sin (p.ω * t)

theorem doubleGyreFx_def (p : DoubleGyreParams) (x t : ℝ) :
    doubleGyreFx p x t =
      2 * p.ε * Real.sin (p.ω * t) * x + 1 - 2 * p.ε * Real.sin (p.ω * t) := rfl

/-- Second spatial derivative $\partial_x^2 f(x, t) = 2 \varepsilon \sin(\omega t)$. -/
def doubleGyreFxx (p : DoubleGyreParams) (t : ℝ) : ℝ := 2 * p.ε * Real.sin (p.ω * t)

theorem doubleGyreFxx_def (p : DoubleGyreParams) (t : ℝ) :
    doubleGyreFxx p t = 2 * p.ε * Real.sin (p.ω * t) := rfl

/-- Exact spatial derivative of `doubleGyreF p · t` at $x$. -/
theorem hasDerivAt_doubleGyreF (p : DoubleGyreParams) (x t : ℝ) :
    HasDerivAt (fun s ↦ doubleGyreF p s t) (doubleGyreFx p x t) x := by
  have h1 : HasDerivAt (fun s : ℝ ↦ p.ε * Real.sin (p.ω * t) * s ^ 2)
      (p.ε * Real.sin (p.ω * t) * (2 * x)) x := by
    simpa using (hasDerivAt_pow 2 x).const_mul (p.ε * Real.sin (p.ω * t))
  have h2 := (hasDerivAt_id x).const_mul (2 * p.ε * Real.sin (p.ω * t))
  exact ((h1.add (hasDerivAt_id x)).sub h2).congr_deriv (by simp [doubleGyreFx_def]; ring)

/-- Exact spatial derivative of `doubleGyreFx p · t` at $x$. -/
theorem hasDerivAt_doubleGyreFx (p : DoubleGyreParams) (x t : ℝ) :
    HasDerivAt (fun s ↦ doubleGyreFx p s t) (doubleGyreFxx p t) x := by
  have h1 := (hasDerivAt_id x).const_mul (2 * p.ε * Real.sin (p.ω * t))
  exact ((h1.add_const 1).sub_const (2 * p.ε * Real.sin (p.ω * t))).congr_deriv
    (by simp [doubleGyreFxx_def])

@[simp, grind =] theorem doubleGyreF_zero (p : DoubleGyreParams) (t : ℝ) :
    doubleGyreF p 0 t = 0 := by simp [doubleGyreF_def]

@[simp, grind =] theorem doubleGyreF_two (p : DoubleGyreParams) (t : ℝ) :
    doubleGyreF p 2 t = 2 := by simp only [doubleGyreF_def]; ring

/-- When $\varepsilon = 0$, the modulation function reduces to $f(x, t) = x$. -/
theorem doubleGyreF_eq_of_eps_zero {p : DoubleGyreParams} (hε : p.ε = 0) (x t : ℝ) :
    doubleGyreF p x t = x := by simp [doubleGyreF_def, hε]

/-- Factored form $\partial_x f(x, t) = 1 + 2 \varepsilon \sin(\omega t) (x - 1)$. -/
theorem doubleGyreFx_eq_one_add (p : DoubleGyreParams) (x t : ℝ) :
    doubleGyreFx p x t = 1 + 2 * p.ε * Real.sin (p.ω * t) * (x - 1) := by
  simp only [doubleGyreFx_def]; ring

/-- When $\varepsilon = 0$, the spatial derivative satisfies $\partial_x f(x, t) = 1$. -/
theorem doubleGyreFx_eq_one_of_eps_zero {p : DoubleGyreParams} (hε : p.ε = 0) (x t : ℝ) :
    doubleGyreFx p x t = 1 := by simp [doubleGyreFx_def, hε]

/-- On $[0, 2]$, $|\partial_x f(x, t)| \le 1 + 2 |\varepsilon|$ for all $t \in \mathbb{R}$. -/
theorem abs_doubleGyreFx_le (p : DoubleGyreParams) {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) (t : ℝ) :
    |doubleGyreFx p x t| ≤ 1 + 2 * |p.ε| := by
  rw [doubleGyreFx_eq_one_add]
  have h1 : |x - 1| ≤ 1 := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  calc |1 + 2 * p.ε * Real.sin (p.ω * t) * (x - 1)|
      ≤ |1| + |2 * p.ε * Real.sin (p.ω * t) * (x - 1)| := abs_add_le _ _
    _ = 1 + 2 * |p.ε| * |Real.sin (p.ω * t)| * |x - 1| := by
        simp only [abs_one, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    _ ≤ 1 + 2 * |p.ε| * 1 * 1 := by gcongr; exact Real.abs_sin_le_one (p.ω * t)
    _ = 1 + 2 * |p.ε| := by ring

private lemma sin_omega_add_period (ω t : ℝ) (hω : ω ≠ 0) :
    Real.sin (ω * (t + 2 * Real.pi / ω)) = Real.sin (ω * t) := by
  have harg : ω * (t + 2 * Real.pi / ω) = ω * t + 2 * Real.pi := by field_simp [hω]
  rw [harg, Real.sin_add_two_pi]

private lemma paper_omega_ne_zero : paperDoubleGyreParams.ω ≠ 0 := by
  simp [paperDoubleGyreParams_ω, Real.pi_ne_zero]

private lemma paper_period_eq_one : (2 * Real.pi / paperDoubleGyreParams.ω : ℝ) = 1 := by
  simp [paperDoubleGyreParams_ω]

/-- When $\omega \ne 0$, $f(x, t)$ is periodic in time with period $2\pi / \omega$. -/
theorem doubleGyreF_add_period (p : DoubleGyreParams) (hω : p.ω ≠ 0) (x t : ℝ) :
    doubleGyreF p x (t + 2 * Real.pi / p.ω) = doubleGyreF p x t := by
  simp only [doubleGyreF_def, sin_omega_add_period p.ω t hω]

/-- When $\omega \ne 0$, $\partial_x f(x, t)$ is periodic in time with period $2\pi / \omega$. -/
theorem doubleGyreFx_add_period (p : DoubleGyreParams) (hω : p.ω ≠ 0) (x t : ℝ) :
    doubleGyreFx p x (t + 2 * Real.pi / p.ω) = doubleGyreFx p x t := by
  simp only [doubleGyreFx_def, sin_omega_add_period p.ω t hω]

/-- When $\omega \ne 0$, $\partial_x^2 f(x, t)$ is periodic in time with period $2\pi / \omega$. -/
theorem doubleGyreFxx_add_period (p : DoubleGyreParams) (hω : p.ω ≠ 0) (t : ℝ) :
    doubleGyreFxx p (t + 2 * Real.pi / p.ω) = doubleGyreFxx p t := by
  simp only [doubleGyreFxx_def, sin_omega_add_period p.ω t hω]

/-- For `paperDoubleGyreParams`, $f(x, t)$ has time period $1$. -/
theorem doubleGyreF_paper_add_one (x t : ℝ) :
    doubleGyreF paperDoubleGyreParams x (t + 1) = doubleGyreF paperDoubleGyreParams x t := by
  simpa [paper_period_eq_one] using
    doubleGyreF_add_period paperDoubleGyreParams paper_omega_ne_zero x t

/-- For `paperDoubleGyreParams`, $\partial_x f(x, t)$ has time period $1$. -/
theorem doubleGyreFx_paper_add_one (x t : ℝ) :
    doubleGyreFx paperDoubleGyreParams x (t + 1) =
      doubleGyreFx paperDoubleGyreParams x t := by
  simpa [paper_period_eq_one] using
    doubleGyreFx_add_period paperDoubleGyreParams paper_omega_ne_zero x t

end ModulationFunction

/-! ### 3. Stream Function $\psi(x, y, t)$ -/

section StreamFunction

/-- Double-gyre stream function $\psi(x, y, t) = A \sin(\pi f(x, t)) \sin(\pi y)$. -/
def doubleGyrePsi (p : DoubleGyreParams) (x y t : ℝ) : ℝ :=
  p.A * Real.sin (Real.pi * doubleGyreF p x t) * Real.sin (Real.pi * y)

theorem doubleGyrePsi_def (p : DoubleGyreParams) (x y t : ℝ) :
    doubleGyrePsi p x y t =
      p.A * Real.sin (Real.pi * doubleGyreF p x t) * Real.sin (Real.pi * y) := rfl

private lemma hasDerivAt_sin_pi_f (p : DoubleGyreParams) (x t : ℝ) :
    HasDerivAt (fun s ↦ Real.sin (Real.pi * doubleGyreF p s t))
      (Real.pi * Real.cos (Real.pi * doubleGyreF p x t) * doubleGyreFx p x t) x :=
  ((hasDerivAt_doubleGyreF p x t).const_mul Real.pi).sin.congr_deriv (by ring)

private lemma hasDerivAt_cos_pi_f (p : DoubleGyreParams) (x t : ℝ) :
    HasDerivAt (fun s ↦ Real.cos (Real.pi * doubleGyreF p s t))
      (-Real.pi * Real.sin (Real.pi * doubleGyreF p x t) * doubleGyreFx p x t) x :=
  ((hasDerivAt_doubleGyreF p x t).const_mul Real.pi).cos.congr_deriv (by ring)

private lemma hasDerivAt_sin_pi (y : ℝ) :
    HasDerivAt (fun s ↦ Real.sin (Real.pi * s)) (Real.pi * Real.cos (Real.pi * y)) y :=
  (((hasDerivAt_id y).const_mul Real.pi).sin).congr_deriv (by simp; ring)

private lemma hasDerivAt_cos_pi (y : ℝ) :
    HasDerivAt (fun s ↦ Real.cos (Real.pi * s)) (-Real.pi * Real.sin (Real.pi * y)) y :=
  (((hasDerivAt_id y).const_mul Real.pi).cos).congr_deriv (by simp; ring)

/-- Exact partial derivative $\partial_x \psi(x, y, t) = \pi A \cos(\pi f(x, t)) \sin(\pi y)
\partial_x f(x, t)$. -/
theorem hasDerivAt_doubleGyrePsi_x (p : DoubleGyreParams) (x y t : ℝ) :
    HasDerivAt (fun s ↦ doubleGyrePsi p s y t)
      (Real.pi * p.A * Real.cos (Real.pi * doubleGyreF p x t) * Real.sin (Real.pi * y) *
        doubleGyreFx p x t) x :=
  (((hasDerivAt_sin_pi_f p x t).const_mul p.A).mul_const (Real.sin (Real.pi * y))).congr_deriv
    (by ring)

/-- Exact partial derivative $\partial_y \psi(x, y, t) = \pi A \sin(\pi f(x, t)) \cos(\pi y)$. -/
theorem hasDerivAt_doubleGyrePsi_y (p : DoubleGyreParams) (x y t : ℝ) :
    HasDerivAt (fun s ↦ doubleGyrePsi p x s t)
      (Real.pi * p.A * Real.sin (Real.pi * doubleGyreF p x t) * Real.cos (Real.pi * y)) y :=
  ((hasDerivAt_sin_pi y).const_mul (p.A * Real.sin (Real.pi * doubleGyreF p x t))).congr_deriv
    (by ring)

@[simp, grind =] theorem doubleGyrePsi_zero_left (p : DoubleGyreParams) (y t : ℝ) :
    doubleGyrePsi p 0 y t = 0 := by simp [doubleGyrePsi_def]
@[simp, grind =] theorem doubleGyrePsi_two_left (p : DoubleGyreParams) (y t : ℝ) :
    doubleGyrePsi p 2 y t = 0 := by simp [doubleGyrePsi_def, mul_comm Real.pi 2]
@[simp, grind =] theorem doubleGyrePsi_zero_right (p : DoubleGyreParams) (x t : ℝ) :
    doubleGyrePsi p x 0 t = 0 := by simp [doubleGyrePsi_def]
@[simp, grind =] theorem doubleGyrePsi_one_right (p : DoubleGyreParams) (x t : ℝ) :
    doubleGyrePsi p x 1 t = 0 := by simp [doubleGyrePsi_def]

/-- The stream function $\psi$ vanishes on all four sides of $[0, 2] \times [0, 1]$. -/
theorem doubleGyrePsi_eq_zero_on_boundary (p : DoubleGyreParams)
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q 0 = 0 ∨ q 0 = 2 ∨ q 1 = 0 ∨ q 1 = 1) (t : ℝ) :
    doubleGyrePsi p (q 0) (q 1) t = 0 := by
  rcases hq with h | h | h | h <;> simp [h]

/-- When $\omega \ne 0$, $\psi(x, y, t)$ is periodic in time with period $2\pi / \omega$. -/
theorem doubleGyrePsi_add_period (p : DoubleGyreParams) (hω : p.ω ≠ 0) (x y t : ℝ) :
    doubleGyrePsi p x y (t + 2 * Real.pi / p.ω) = doubleGyrePsi p x y t := by
  simp only [doubleGyrePsi_def, doubleGyreF_add_period p hω]

/-- For `paperDoubleGyreParams`, $\psi(x, y, t)$ has time period $1$. -/
theorem doubleGyrePsi_paper_add_one (x y t : ℝ) :
    doubleGyrePsi paperDoubleGyreParams x y (t + 1) =
      doubleGyrePsi paperDoubleGyreParams x y t := by
  simp only [doubleGyrePsi_def, doubleGyreF_paper_add_one]

end StreamFunction

/-! ### 4. Hamiltonian Velocity Field, Incompressibility, and Boundary Conditions -/

section VelocityField

/-- True incompressible Hamiltonian double-gyre velocity field
$v(x, y, t) = (-\partial_y \psi, +\partial_x \psi)$ on `EuclideanSpace ℝ (Fin 2)`. -/
def doubleGyreVelocity (p : DoubleGyreParams) (t : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![-(Real.pi * p.A * Real.sin (Real.pi * doubleGyreF p (q 0) t) * Real.cos (Real.pi * q 1)),
      Real.pi * p.A * Real.cos (Real.pi * doubleGyreF p (q 0) t) * Real.sin (Real.pi * q 1) *
        doubleGyreFx p (q 0) t]

theorem doubleGyreVelocity_def (p : DoubleGyreParams) (t : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    doubleGyreVelocity p t q =
      WithLp.toLp 2
        ![-(Real.pi * p.A * Real.sin (Real.pi * doubleGyreF p (q 0) t) *
            Real.cos (Real.pi * q 1)),
          Real.pi * p.A * Real.cos (Real.pi * doubleGyreF p (q 0) t) *
            Real.sin (Real.pi * q 1) * doubleGyreFx p (q 0) t] := rfl

@[simp, grind =] theorem doubleGyreVelocity_apply_zero (p : DoubleGyreParams) (t : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) :
    doubleGyreVelocity p t q 0 =
      -(Real.pi * p.A * Real.sin (Real.pi * doubleGyreF p (q 0) t) *
        Real.cos (Real.pi * q 1)) := rfl

@[simp, grind =] theorem doubleGyreVelocity_apply_one (p : DoubleGyreParams) (t : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) :
    doubleGyreVelocity p t q 1 =
      Real.pi * p.A * Real.cos (Real.pi * doubleGyreF p (q 0) t) *
        Real.sin (Real.pi * q 1) * doubleGyreFx p (q 0) t := rfl

/-- The velocity components equal $(-\partial_y \psi, +\partial_x \psi)$. -/
theorem doubleGyreVelocity_eq_streamDerivs (p : DoubleGyreParams) (t : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) :
    doubleGyreVelocity p t q =
      WithLp.toLp 2
        ![-deriv (fun s ↦ doubleGyrePsi p (q 0) s t) (q 1),
          deriv (fun s ↦ doubleGyrePsi p s (q 1) t) (q 0)] := by
  ext i; fin_cases i
  · simp [(hasDerivAt_doubleGyrePsi_y p (q 0) (q 1) t).deriv]
  · simp [(hasDerivAt_doubleGyrePsi_x p (q 0) (q 1) t).deriv]

private lemma hasFDerivAt_sep {φ η : ℝ → ℝ} {φ' η' : ℝ} {q : EuclideanSpace ℝ (Fin 2)}
    (hφ : HasDerivAt φ φ' (q 0)) (hη : HasDerivAt η η' (q 1)) :
    HasFDerivAt (fun r : EuclideanSpace ℝ (Fin 2) ↦ φ (r 0) * η (r 1))
      ((φ' * η (q 1)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (φ (q 0) * η') • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) q := by
  have hm : HasFDerivAt (fun r : EuclideanSpace ℝ (Fin 2) ↦ φ (r 0) * η (r 1))
      (φ (q 0) • (η' • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) +
        η (q 1) • (φ' • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))) q :=
    (hφ.comp_hasFDerivAt q (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt).mul
      (hη.comp_hasFDerivAt q (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt)
  rw [show φ (q 0) • (η' • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) +
      η (q 1) • (φ' • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) =
      ((φ' * η (q 1)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (φ (q 0) * η') • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) by
      ext v; simp; ring] at hm
  exact hm

private lemma hasFDerivAt_vec2 {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {L₀ L₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ} {q : EuclideanSpace ℝ (Fin 2)}
    (h0 : HasFDerivAt (fun r ↦ u r 0) L₀ q) (h1 : HasFDerivAt (fun r ↦ u r 1) L₁ q) :
    HasFDerivAt u
      (L₀.smulRight (EuclideanSpace.single (0 : Fin 2) 1) +
        L₁.smulRight (EuclideanSpace.single (1 : Fin 2) 1)) q := by
  have hu : u = fun r ↦ u r 0 • EuclideanSpace.single (0 : Fin 2) 1 +
      u r 1 • EuclideanSpace.single (1 : Fin 2) 1 :=
    funext fun r ↦ by ext i; fin_cases i <;> simp
  rw [hu]; exact (h0.smul_const _).add (h1.smul_const _)

private lemma pointwiseDiv_of_hasFDerivAt_vec2
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {L₀ L₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ} {q : EuclideanSpace ℝ (Fin 2)}
    (h0 : HasFDerivAt (fun r ↦ u r 0) L₀ q) (h1 : HasFDerivAt (fun r ↦ u r 1) L₁ q) :
    TauCeti.PDE.pointwiseDiv u q =
      L₀ (EuclideanSpace.single (0 : Fin 2) 1) + L₁ (EuclideanSpace.single (1 : Fin 2) 1) := by
  rw [TauCeti.PDE.pointwiseDiv_apply, (hasFDerivAt_vec2 h0 h1).fderiv]
  change LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
      ((L₀ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ).smulRight (EuclideanSpace.single (0 : Fin 2) 1) +
        (L₁ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ).smulRight (EuclideanSpace.single (1 : Fin 2) 1)) =
    L₀ (EuclideanSpace.single (0 : Fin 2) 1) + L₁ (EuclideanSpace.single (1 : Fin 2) 1)
  rw [map_add, LinearMap.trace_smulRight, LinearMap.trace_smulRight]; rfl

private lemma hasDerivAt_vel_x0 (p : DoubleGyreParams) (x t : ℝ) :
    HasDerivAt (fun s ↦ -(Real.pi * p.A * Real.sin (Real.pi * doubleGyreF p s t)))
      (-(Real.pi ^ 2 * p.A * Real.cos (Real.pi * doubleGyreF p x t) *
        doubleGyreFx p x t)) x :=
  ((hasDerivAt_sin_pi_f p x t).const_mul (Real.pi * p.A)).neg.congr_deriv (by ring)

private lemma hasDerivAt_vel_x1 (p : DoubleGyreParams) (x t : ℝ) :
    HasDerivAt (fun s ↦ Real.pi * p.A * Real.cos (Real.pi * doubleGyreF p s t) *
        doubleGyreFx p s t)
      (Real.pi * p.A * Real.cos (Real.pi * doubleGyreF p x t) * doubleGyreFxx p t -
        Real.pi ^ 2 * p.A * Real.sin (Real.pi * doubleGyreF p x t) *
          doubleGyreFx p x t ^ 2) x :=
  (((hasDerivAt_cos_pi_f p x t).const_mul (Real.pi * p.A)).mul
    (hasDerivAt_doubleGyreFx p x t)).congr_deriv (by ring)

private lemma hasFDerivAt_vel_coord0 (p : DoubleGyreParams) (t : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun r ↦ doubleGyreVelocity p t r 0)
      ((-(Real.pi ^ 2 * p.A * Real.cos (Real.pi * doubleGyreF p (q 0) t) *
          doubleGyreFx p (q 0) t) * Real.cos (Real.pi * q 1)) •
          EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (-(Real.pi * p.A * Real.sin (Real.pi * doubleGyreF p (q 0) t)) *
          (-Real.pi * Real.sin (Real.pi * q 1))) •
          EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) q := by
  have hfun : (fun r : EuclideanSpace ℝ (Fin 2) ↦ doubleGyreVelocity p t r 0) =
      fun r ↦ (-(Real.pi * p.A * Real.sin (Real.pi * doubleGyreF p (r 0) t))) *
        Real.cos (Real.pi * r 1) := by ext r; simp [doubleGyreVelocity_apply_zero]
  rw [hfun]
  exact hasFDerivAt_sep (hasDerivAt_vel_x0 p (q 0) t) (hasDerivAt_cos_pi (q 1))

private lemma hasFDerivAt_vel_coord1 (p : DoubleGyreParams) (t : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun r ↦ doubleGyreVelocity p t r 1)
      (((Real.pi * p.A * Real.cos (Real.pi * doubleGyreF p (q 0) t) * doubleGyreFxx p t -
          Real.pi ^ 2 * p.A * Real.sin (Real.pi * doubleGyreF p (q 0) t) *
            doubleGyreFx p (q 0) t ^ 2) * Real.sin (Real.pi * q 1)) •
          EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        ((Real.pi * p.A * Real.cos (Real.pi * doubleGyreF p (q 0) t) *
          doubleGyreFx p (q 0) t) * (Real.pi * Real.cos (Real.pi * q 1))) •
          EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) q := by
  have hfun : (fun r : EuclideanSpace ℝ (Fin 2) ↦ doubleGyreVelocity p t r 1) =
      fun r ↦ (Real.pi * p.A * Real.cos (Real.pi * doubleGyreF p (r 0) t) *
        doubleGyreFx p (r 0) t) * Real.sin (Real.pi * r 1) := by
    ext r; simp [doubleGyreVelocity_apply_one]; ring
  rw [hfun]
  exact hasFDerivAt_sep (hasDerivAt_vel_x1 p (q 0) t) (hasDerivAt_sin_pi (q 1))

/-- The double-gyre velocity field is everywhere Fréchet differentiable in space. -/
theorem differentiable_doubleGyreVelocity (p : DoubleGyreParams) (t : ℝ) :
    Differentiable ℝ (doubleGyreVelocity p t) := fun q ↦
  (hasFDerivAt_vec2 (hasFDerivAt_vel_coord0 p t q)
    (hasFDerivAt_vel_coord1 p t q)).differentiableAt

/-- The double-gyre velocity field has identically zero pointwise divergence everywhere. -/
theorem pointwiseDiv_doubleGyreVelocity (p : DoubleGyreParams) (t : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.PDE.pointwiseDiv (doubleGyreVelocity p t) q = 0 := by
  rw [pointwiseDiv_of_hasFDerivAt_vec2 (hasFDerivAt_vel_coord0 p t q)
    (hasFDerivAt_vel_coord1 p t q)]
  simp; ring

/-- The double-gyre velocity field is classically divergence-free on all of $\mathbb{R}^2$. -/
theorem isClassicalDivergenceFreeOn_doubleGyreVelocity (p : DoubleGyreParams) (t : ℝ) :
    TauCeti.PDE.IsClassicalDivergenceFreeOn Set.univ (doubleGyreVelocity p t) :=
  ⟨(differentiable_doubleGyreVelocity p t).differentiableOn,
    fun q _ ↦ pointwiseDiv_doubleGyreVelocity p t q⟩

/-- When $\omega \ne 0$, the double-gyre velocity field has time period $2\pi / \omega$. -/
theorem doubleGyreVelocity_add_period (p : DoubleGyreParams) (hω : p.ω ≠ 0) (t : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) :
    doubleGyreVelocity p (t + 2 * Real.pi / p.ω) q = doubleGyreVelocity p t q := by
  ext i; fin_cases i <;> simp [doubleGyreF_add_period p hω, doubleGyreFx_add_period p hω]

/-- For `paperDoubleGyreParams`, the double-gyre velocity field has time period $1$. -/
theorem doubleGyreVelocity_paper_add_one (t : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    doubleGyreVelocity paperDoubleGyreParams (t + 1) q =
      doubleGyreVelocity paperDoubleGyreParams t q := by
  ext i; fin_cases i <;> simp [doubleGyreF_paper_add_one, doubleGyreFx_paper_add_one]

/-- No-penetration boundary condition on the vertical walls $x = 0$ and $x = 2$: $v_0 = 0$. -/
theorem doubleGyreVelocity_zero_noPenetration_x (p : DoubleGyreParams) (t : ℝ)
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q 0 = 0 ∨ q 0 = 2) :
    doubleGyreVelocity p t q 0 = 0 := by
  rcases hq with h | h <;> simp [h, mul_comm Real.pi 2]

/-- No-penetration boundary condition on the horizontal walls $y = 0$ and $y = 1$: $v_1 = 0$. -/
theorem doubleGyreVelocity_zero_noPenetration_y (p : DoubleGyreParams) (t : ℝ)
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q 1 = 0 ∨ q 1 = 1) :
    doubleGyreVelocity p t q 1 = 0 := by
  rcases hq with h | h <;> simp [h]

/-- The origin $(0, 0)$ is a permanent stagnation point of the double-gyre velocity field. -/
theorem doubleGyreVelocity_eq_zero_at_zero (p : DoubleGyreParams) (t : ℝ) :
    doubleGyreVelocity p t 0 = 0 := by
  ext i; fin_cases i <;> simp

end VelocityField

/-! ### 5. Exact 2D Vorticity and Stream-Function Laplacian -/

section Vorticity

/-- Exact scalar vorticity $\zeta(x, y, t) = \partial_x v_1 - \partial_y v_0 = \Delta \psi$ of
the double-gyre flow. -/
def doubleGyreVorticity (p : DoubleGyreParams) (x y t : ℝ) : ℝ :=
  Real.pi * p.A * Real.cos (Real.pi * doubleGyreF p x t) * Real.sin (Real.pi * y) *
      doubleGyreFxx p t -
    Real.pi ^ 2 * p.A * Real.sin (Real.pi * doubleGyreF p x t) * Real.sin (Real.pi * y) *
      (doubleGyreFx p x t ^ 2 + 1)

theorem doubleGyreVorticity_def (p : DoubleGyreParams) (x y t : ℝ) :
    doubleGyreVorticity p x y t =
      Real.pi * p.A * Real.cos (Real.pi * doubleGyreF p x t) * Real.sin (Real.pi * y) *
          doubleGyreFxx p t -
        Real.pi ^ 2 * p.A * Real.sin (Real.pi * doubleGyreF p x t) * Real.sin (Real.pi * y) *
          (doubleGyreFx p x t ^ 2 + 1) := rfl

/-- Exact horizontal derivative $\partial_x v_1(x, y, t) = \partial_x^2 \psi(x, y, t)$. -/
theorem hasDerivAt_doubleGyreVelocity_one_x (p : DoubleGyreParams) (x y t : ℝ) :
    HasDerivAt (fun s ↦ doubleGyreVelocity p t (WithLp.toLp 2 ![s, y]) 1)
      (Real.pi * p.A * Real.cos (Real.pi * doubleGyreF p x t) * Real.sin (Real.pi * y) *
          doubleGyreFxx p t -
        Real.pi ^ 2 * p.A * Real.sin (Real.pi * doubleGyreF p x t) * Real.sin (Real.pi * y) *
          doubleGyreFx p x t ^ 2) x := by
  have h : (fun s ↦ doubleGyreVelocity p t (WithLp.toLp 2 ![s, y]) 1) =
      fun s ↦ (Real.pi * p.A * Real.cos (Real.pi * doubleGyreF p s t) *
        doubleGyreFx p s t) * Real.sin (Real.pi * y) := by ext s; simp; ring
  rw [h]
  exact ((hasDerivAt_vel_x1 p x t).mul_const (Real.sin (Real.pi * y))).congr_deriv (by ring)

/-- Exact vertical derivative $\partial_y v_0(x, y, t) = -\partial_y^2 \psi(x, y, t)$. -/
theorem hasDerivAt_doubleGyreVelocity_zero_y (p : DoubleGyreParams) (x y t : ℝ) :
    HasDerivAt (fun s ↦ doubleGyreVelocity p t (WithLp.toLp 2 ![x, s]) 0)
      (Real.pi ^ 2 * p.A * Real.sin (Real.pi * doubleGyreF p x t) * Real.sin (Real.pi * y)) y := by
  have h : (fun s ↦ doubleGyreVelocity p t (WithLp.toLp 2 ![x, s]) 0) =
      fun s ↦ (-(Real.pi * p.A * Real.sin (Real.pi * doubleGyreF p x t))) *
        Real.cos (Real.pi * s) := by ext s; simp
  rw [h]
  exact ((hasDerivAt_cos_pi y).const_mul
    (-(Real.pi * p.A * Real.sin (Real.pi * doubleGyreF p x t)))).congr_deriv (by ring)

/-- The double-gyre vorticity equals the 2D curl $\partial_x v_1 - \partial_y v_0$. -/
theorem doubleGyreVorticity_eq_curl_deriv (p : DoubleGyreParams) (x y t : ℝ) :
    doubleGyreVorticity p x y t =
      deriv (fun s ↦ doubleGyreVelocity p t (WithLp.toLp 2 ![s, y]) 1) x -
        deriv (fun s ↦ doubleGyreVelocity p t (WithLp.toLp 2 ![x, s]) 0) y := by
  rw [(hasDerivAt_doubleGyreVelocity_one_x p x y t).deriv,
    (hasDerivAt_doubleGyreVelocity_zero_y p x y t).deriv, doubleGyreVorticity_def]
  ring

/-- The double-gyre vorticity equals $\partial_x^2 \psi + \partial_y^2 \psi$ via second
coordinate derivatives. -/
theorem doubleGyreVorticity_eq_laplacian_deriv (p : DoubleGyreParams) (x y t : ℝ) :
    doubleGyreVorticity p x y t =
      deriv (fun s ↦ deriv (fun u ↦ doubleGyrePsi p u y t) s) x +
        deriv (fun s ↦ deriv (fun v ↦ doubleGyrePsi p x v t) s) y := by
  have hx : (fun s ↦ deriv (fun u ↦ doubleGyrePsi p u y t) s) =
      fun s ↦ doubleGyreVelocity p t (WithLp.toLp 2 ![s, y]) 1 := by
    ext s; simp [(hasDerivAt_doubleGyrePsi_x p s y t).deriv]
  have hy : (fun s ↦ deriv (fun v ↦ doubleGyrePsi p x v t) s) =
      -(fun s ↦ doubleGyreVelocity p t (WithLp.toLp 2 ![x, s]) 0) := by
    ext s; simp [(hasDerivAt_doubleGyrePsi_y p x s t).deriv]
  rw [hx, hy, deriv.neg, doubleGyreVorticity_eq_curl_deriv, sub_eq_add_neg]

private lemma fderiv_doubleGyrePsi_space (p : DoubleGyreParams) (t : ℝ) :
    fderiv ℝ (fun r : EuclideanSpace ℝ (Fin 2) ↦ doubleGyrePsi p (r 0) (r 1) t) =
      fun r ↦ doubleGyreVelocity p t r 1 • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (-doubleGyreVelocity p t r 0) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) := by
  ext1 r
  have hsep : (fun u : EuclideanSpace ℝ (Fin 2) ↦ doubleGyrePsi p (u 0) (u 1) t) =
      fun u ↦ (p.A * Real.sin (Real.pi * doubleGyreF p (u 0) t)) * Real.sin (Real.pi * u 1) := by
    ext u; simp [doubleGyrePsi_def]
  rw [hsep, (hasFDerivAt_sep ((hasDerivAt_sin_pi_f p (r 0) t).const_mul p.A)
    (hasDerivAt_sin_pi (r 1)) (q := r)).fderiv]
  ext v; simp [doubleGyreVelocity_apply_zero, doubleGyreVelocity_apply_one]; ring

/-- The double-gyre vorticity equals the coordinate-free Euclidean Laplacian $\Delta \psi$ on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem doubleGyreVorticity_eq_laplacian (p : DoubleGyreParams) (t : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) :
    doubleGyreVorticity p (q 0) (q 1) t =
      Δ (fun r : EuclideanSpace ℝ (Fin 2) ↦ doubleGyrePsi p (r 0) (r 1) t) q := by
  have hD : DifferentiableAt ℝ
      (fderiv ℝ (fun r : EuclideanSpace ℝ (Fin 2) ↦ doubleGyrePsi p (r 0) (r 1) t)) q := by
    rw [fderiv_doubleGyrePsi_space]
    exact (((hasFDerivAt_vel_coord1 p t q).smul_const _).add
      ((hasFDerivAt_vel_coord0 p t q).neg.smul_const _)).differentiableAt
  have hdir (b : EuclideanSpace ℝ (Fin 2)) : HasFDerivAt
      (fun y ↦ fderiv ℝ (fun r : EuclideanSpace ℝ (Fin 2) ↦ doubleGyrePsi p (r 0) (r 1) t) y b)
      (b 0 • fderiv ℝ (fun r ↦ doubleGyreVelocity p t r 1) q -
        b 1 • fderiv ℝ (fun r ↦ doubleGyreVelocity p t r 0) q) q := by
    have hfun : (fun y ↦ fderiv ℝ
        (fun r : EuclideanSpace ℝ (Fin 2) ↦ doubleGyrePsi p (r 0) (r 1) t) y b) =
        fun y ↦ b 0 * doubleGyreVelocity p t y 1 - b 1 * doubleGyreVelocity p t y 0 := by
      ext y; rw [fderiv_doubleGyrePsi_space]; simp; ring
    rw [hfun, (hasFDerivAt_vel_coord1 p t q).fderiv, (hasFDerivAt_vel_coord0 p t q).fderiv]
    exact ((hasFDerivAt_vel_coord1 p t q).const_mul (b 0)).sub
      ((hasFDerivAt_vel_coord0 p t q).const_mul (b 1))
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 2) ℝ) hD,
    Fin.sum_univ_two, (hdir _).fderiv, (hdir _).fderiv,
    (hasFDerivAt_vel_coord1 p t q).fderiv, (hasFDerivAt_vel_coord0 p t q).fderiv]
  simp [doubleGyreVorticity_def]; ring

/-- For `paperDoubleGyreParams`, the vorticity field has time period $1$. -/
theorem doubleGyreVorticity_paper_add_one (x y t : ℝ) :
    doubleGyreVorticity paperDoubleGyreParams x y (t + 1) =
      doubleGyreVorticity paperDoubleGyreParams x y t := by
  have hfxx : doubleGyreFxx paperDoubleGyreParams (t + 1) =
      doubleGyreFxx paperDoubleGyreParams t := by
    simpa [paper_period_eq_one] using
      doubleGyreFxx_add_period paperDoubleGyreParams paper_omega_ne_zero t
  simp only [doubleGyreVorticity_def, doubleGyreF_paper_add_one, doubleGyreFx_paper_add_one, hfxx]

end Vorticity

/-! ### 6. Passive Mobile Sensor Trajectories and Speed Bounds -/

section TrajectoriesAndSpeed

/-- Predicate that $\gamma : \mathbb{R} \to \mathbb{R}^2$ is a passive mobile sensor trajectory
advected by the double-gyre flow: $\gamma'(t) = v(\gamma(t), t)$ for all $t \in \mathbb{R}$. -/
def IsPassiveSensorTrajectory (p : DoubleGyreParams)
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ t, HasDerivAt γ (doubleGyreVelocity p t (γ t)) t

theorem isPassiveSensorTrajectory_def (p : DoubleGyreParams)
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsPassiveSensorTrajectory p γ = (∀ t, HasDerivAt γ (doubleGyreVelocity p t (γ t)) t) := rfl

@[grind =] theorem isPassiveSensorTrajectory_iff {p : DoubleGyreParams}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} :
    IsPassiveSensorTrajectory p γ ↔ ∀ t, HasDerivAt γ (doubleGyreVelocity p t (γ t)) t := Iff.rfl

/-- The constant origin trajectory $t \mapsto (0, 0)$ is a passive mobile sensor trajectory in
`doubleGyreDomain` for every parameter choice $p$. -/
theorem isPassiveSensorTrajectory_zero (p : DoubleGyreParams) :
    IsPassiveSensorTrajectory p (fun _ ↦ 0) ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ doubleGyreDomain :=
  ⟨isPassiveSensorTrajectory_iff.mpr fun t ↦ by
    simpa [doubleGyreVelocity_eq_zero_at_zero p t] using
      hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin 2)), zero_mem_doubleGyreDomain⟩

/-- When $\varepsilon = 0$, the left gyre center $(1/2, 1/2)$ is a stationary passive sensor
trajectory in `doubleGyreDomain`. -/
theorem isPassiveSensorTrajectory_gyreCenter_of_eps_zero {p : DoubleGyreParams} (hε : p.ε = 0) :
    IsPassiveSensorTrajectory p (fun _ ↦ WithLp.toLp 2 ![1 / 2, 1 / 2]) ∧
      WithLp.toLp 2 ![(1 : ℝ) / 2, 1 / 2] ∈ doubleGyreDomain := by
  refine ⟨isPassiveSensorTrajectory_iff.mpr fun t ↦ ?_, by norm_num⟩
  have hv : doubleGyreVelocity p t (WithLp.toLp 2 ![1 / 2, 1 / 2]) = 0 := by
    have hcos : Real.cos (Real.pi * (2 : ℝ)⁻¹) = 0 := by
      rw [show Real.pi * (2 : ℝ)⁻¹ = Real.pi / 2 by ring, Real.cos_pi_div_two]
    ext i; fin_cases i
    · dsimp; simp [hcos]
    · dsimp; simp [doubleGyreF_eq_of_eps_zero hε, hcos]
  rw [hv]; exact hasDerivAt_const t _

/-- When $\varepsilon = 0$, the stream function $\psi$ is conserved along every passive mobile
sensor trajectory. -/
theorem doubleGyrePsi_const_along_trajectory_of_eps_zero {p : DoubleGyreParams} (hε : p.ε = 0)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ : IsPassiveSensorTrajectory p γ) (t : ℝ) :
    doubleGyrePsi p (γ t 0) (γ t 1) t = doubleGyrePsi p (γ 0 0) (γ 0 1) 0 := by
  have hderiv : ∀ s, HasDerivAt (fun τ ↦ doubleGyrePsi p (γ τ 0) (γ τ 1) τ) 0 s := by
    intro s
    have hγ0 : HasDerivAt (fun τ ↦ γ τ 0) (doubleGyreVelocity p s (γ s) 0) s :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt s (hγ s)
    have hγ1 : HasDerivAt (fun τ ↦ γ τ 1) (doubleGyreVelocity p s (γ s) 1) s :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt s (hγ s)
    have hsin0 : HasDerivAt (fun τ ↦ Real.sin (Real.pi * γ τ 0))
        (Real.pi * Real.cos (Real.pi * γ s 0) * doubleGyreVelocity p s (γ s) 0) s :=
      ((hγ0.const_mul Real.pi).sin).congr_deriv (by ring)
    have hsin1 : HasDerivAt (fun τ ↦ Real.sin (Real.pi * γ τ 1))
        (Real.pi * Real.cos (Real.pi * γ s 1) * doubleGyreVelocity p s (γ s) 1) s :=
      ((hγ1.const_mul Real.pi).sin).congr_deriv (by ring)
    have hpsi : (fun τ ↦ doubleGyrePsi p (γ τ 0) (γ τ 1) τ) =
        fun τ ↦ p.A * Real.sin (Real.pi * γ τ 0) * Real.sin (Real.pi * γ τ 1) := by
      ext τ; simp [doubleGyrePsi_def, doubleGyreF_eq_of_eps_zero hε]
    rw [hpsi]
    refine ((hsin0.const_mul p.A).mul hsin1).congr_deriv ?_
    simp [doubleGyreVelocity_apply_zero, doubleGyreVelocity_apply_one,
      doubleGyreF_eq_of_eps_zero hε, doubleGyreFx_eq_one_of_eps_zero hε]; ring
  exact is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
    (fun s ↦ (hderiv s).deriv) t 0

/-- Exact squared Euclidean speed of the double-gyre velocity field. -/
theorem norm_doubleGyreVelocity_sq (p : DoubleGyreParams) (t : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) :
    ‖doubleGyreVelocity p t q‖ ^ 2 =
      (Real.pi * p.A) ^ 2 *
        (Real.sin (Real.pi * doubleGyreF p (q 0) t) ^ 2 * Real.cos (Real.pi * q 1) ^ 2 +
          Real.cos (Real.pi * doubleGyreF p (q 0) t) ^ 2 * Real.sin (Real.pi * q 1) ^ 2 *
            doubleGyreFx p (q 0) t ^ 2) := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, doubleGyreVelocity_apply_zero,
    doubleGyreVelocity_apply_one]; ring

/-- When $\varepsilon = 0$, the flow speed is globally bounded by $\pi |A|$. -/
theorem norm_doubleGyreVelocity_le_of_eps_zero {p : DoubleGyreParams} (hε : p.ε = 0) (t : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) :
    ‖doubleGyreVelocity p t q‖ ≤ Real.pi * |p.A| := by
  have hsq : ‖doubleGyreVelocity p t q‖ ^ 2 ≤ (Real.pi * |p.A|) ^ 2 := by
    rw [norm_doubleGyreVelocity_sq, doubleGyreF_eq_of_eps_zero hε,
      doubleGyreFx_eq_one_of_eps_zero hε, one_pow, mul_one]
    have h1 := mul_le_mul_of_nonneg_left (Real.cos_sq_le_one (Real.pi * q 1))
      (sq_nonneg (Real.sin (Real.pi * q 0)))
    have h2 := mul_le_mul_of_nonneg_left (Real.sin_sq_le_one (Real.pi * q 1))
      (sq_nonneg (Real.cos (Real.pi * q 0)))
    have htrig : Real.sin (Real.pi * q 0) ^ 2 * Real.cos (Real.pi * q 1) ^ 2 +
        Real.cos (Real.pi * q 0) ^ 2 * Real.sin (Real.pi * q 1) ^ 2 ≤ 1 := by
      linarith [Real.sin_sq_add_cos_sq (Real.pi * q 0)]
    calc (Real.pi * p.A) ^ 2 * _ ≤ (Real.pi * p.A) ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left htrig (sq_nonneg _)
      _ = (Real.pi * |p.A|) ^ 2 := by rw [mul_one, mul_pow, mul_pow, sq_abs]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg Real.pi_pos.le (abs_nonneg _))).mp hsq

/-- When $\varepsilon = 0$, the bound $\pi |A|$ is attained at $(0, 1/2) \in [0, 2] \times
[0, 1]$. -/
theorem norm_doubleGyreVelocity_attained_of_eps_zero {p : DoubleGyreParams} (hε : p.ε = 0)
    (t : ℝ) :
    ‖doubleGyreVelocity p t (WithLp.toLp 2 ![0, 1 / 2])‖ = Real.pi * |p.A| := by
  have hsq : ‖doubleGyreVelocity p t (WithLp.toLp 2 ![0, 1 / 2])‖ ^ 2 = (Real.pi * |p.A|) ^ 2 := by
    rw [norm_doubleGyreVelocity_sq]
    have hq0 : (WithLp.toLp 2 ![(0 : ℝ), 1 / 2]) 0 = 0 := rfl
    have hq1 : (WithLp.toLp 2 ![(0 : ℝ), 1 / 2]) 1 = 1 / 2 := rfl
    rw [hq0, hq1, doubleGyreF_eq_of_eps_zero hε, doubleGyreFx_eq_one_of_eps_zero hε,
      mul_zero, Real.sin_zero, Real.cos_zero,
      show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    simp [mul_pow, sq_abs]
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg Real.pi_pos.le (abs_nonneg _))).mp hsq

/-- General speed upper bound on $[0, 2] \times [0, 1]$: $\|v(p, t, q)\| \le
(1 + 2 |\varepsilon|) \pi |A|$. -/
theorem norm_doubleGyreVelocity_le_on_domain (p : DoubleGyreParams) (t : ℝ)
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ doubleGyreDomain) :
    ‖doubleGyreVelocity p t q‖ ≤ (1 + 2 * |p.ε|) * Real.pi * |p.A| := by
  rw [mem_doubleGyreDomain_iff] at hq
  have hfx_sq : doubleGyreFx p (q 0) t ^ 2 ≤ (1 + 2 * |p.ε|) ^ 2 := by
    rw [← sq_abs (doubleGyreFx p (q 0) t)]
    exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr (abs_doubleGyreFx_le p hq.1 hq.2.1 t)
  have h1_le : (1 : ℝ) ≤ (1 + 2 * |p.ε|) ^ 2 := by nlinarith [abs_nonneg p.ε]
  have ha := mul_le_mul_of_nonneg_left ((Real.cos_sq_le_one (Real.pi * q 1)).trans h1_le)
    (sq_nonneg (Real.sin (Real.pi * doubleGyreF p (q 0) t)))
  have hsin_fx : Real.sin (Real.pi * q 1) ^ 2 * doubleGyreFx p (q 0) t ^ 2 ≤
      1 * (1 + 2 * |p.ε|) ^ 2 :=
    mul_le_mul (Real.sin_sq_le_one _) hfx_sq (sq_nonneg _) (by positivity)
  have hb := mul_le_mul_of_nonneg_left (by simpa using hsin_fx)
    (sq_nonneg (Real.cos (Real.pi * doubleGyreF p (q 0) t)))
  rw [← mul_assoc] at hb
  have htrig : Real.sin (Real.pi * doubleGyreF p (q 0) t) ^ 2 * Real.cos (Real.pi * q 1) ^ 2 +
      Real.cos (Real.pi * doubleGyreF p (q 0) t) ^ 2 * Real.sin (Real.pi * q 1) ^ 2 *
        doubleGyreFx p (q 0) t ^ 2 ≤ (1 + 2 * |p.ε|) ^ 2 := by
    calc _ ≤ _ + _ := add_le_add ha hb
      _ = (1 + 2 * |p.ε|) ^ 2 := by rw [← add_mul, Real.sin_sq_add_cos_sq, one_mul]
  have hsq : ‖doubleGyreVelocity p t q‖ ^ 2 ≤ ((1 + 2 * |p.ε|) * Real.pi * |p.A|) ^ 2 := by
    rw [norm_doubleGyreVelocity_sq]
    calc (Real.pi * p.A) ^ 2 * _ ≤ (Real.pi * p.A) ^ 2 * (1 + 2 * |p.ε|) ^ 2 :=
          mul_le_mul_of_nonneg_left htrig (sq_nonneg _)
      _ = ((1 + 2 * |p.ε|) * Real.pi * |p.A|) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, sq_abs]; ring
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Sharp speed upper bound $(3 / 2) \pi A$ on $[0, 2] \times [0, 1]$ for
`paperDoubleGyreParams`. -/
theorem norm_doubleGyreVelocity_paper_le_on_domain (t : ℝ) {q : EuclideanSpace ℝ (Fin 2)}
    (hq : q ∈ doubleGyreDomain) :
    ‖doubleGyreVelocity paperDoubleGyreParams t q‖ ≤
      (3 / 2) * (Real.pi * paperDoubleGyreParams.A) := by
  have h := norm_doubleGyreVelocity_le_on_domain paperDoubleGyreParams t hq
  have hA : |paperDoubleGyreParams.A| = paperDoubleGyreParams.A := by norm_num
  have hε : |paperDoubleGyreParams.ε| = 1 / 4 := by norm_num
  rw [hA, hε] at h; linarith

end TrajectoriesAndSpeed

/-! ### 7. Compiled-Source Discrepancies (Counterexamples) -/

section SourceDiscrepancies

/-- Velocity formula as printed in `3-results.tex`, line 47, which carries a minus sign in the
second component instead of $+\partial_x \psi$. -/
def doubleGyreVelocityPrinted (p : DoubleGyreParams) (t : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![-(Real.pi * p.A * Real.sin (Real.pi * doubleGyreF p (q 0) t) * Real.cos (Real.pi * q 1)),
      -(Real.pi * p.A * Real.cos (Real.pi * doubleGyreF p (q 0) t) * Real.sin (Real.pi * q 1) *
        doubleGyreFx p (q 0) t)]

theorem doubleGyreVelocityPrinted_def (p : DoubleGyreParams) (t : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) :
    doubleGyreVelocityPrinted p t q =
      WithLp.toLp 2
        ![-(Real.pi * p.A * Real.sin (Real.pi * doubleGyreF p (q 0) t) *
            Real.cos (Real.pi * q 1)),
          -(Real.pi * p.A * Real.cos (Real.pi * doubleGyreF p (q 0) t) *
            Real.sin (Real.pi * q 1) * doubleGyreFx p (q 0) t)] := rfl

@[simp, grind =] theorem doubleGyreVelocityPrinted_apply_zero (p : DoubleGyreParams) (t : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) :
    doubleGyreVelocityPrinted p t q 0 =
      -(Real.pi * p.A * Real.sin (Real.pi * doubleGyreF p (q 0) t) *
        Real.cos (Real.pi * q 1)) := rfl

@[simp, grind =] theorem doubleGyreVelocityPrinted_apply_one (p : DoubleGyreParams) (t : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) :
    doubleGyreVelocityPrinted p t q 1 =
      -(Real.pi * p.A * Real.cos (Real.pi * doubleGyreF p (q 0) t) *
        Real.sin (Real.pi * q 1) * doubleGyreFx p (q 0) t) := rfl

/-- The printed velocity field is everywhere Fréchet differentiable in space. -/
theorem differentiable_doubleGyreVelocityPrinted (p : DoubleGyreParams) (t : ℝ) :
    Differentiable ℝ (doubleGyreVelocityPrinted p t) := fun q ↦ by
  have h1 : HasFDerivAt (fun r ↦ doubleGyreVelocityPrinted p t r 1) _ q :=
    (hasFDerivAt_vel_coord1 p t q).neg
  exact (hasFDerivAt_vec2 (u := doubleGyreVelocityPrinted p t)
    (hasFDerivAt_vel_coord0 p t q) h1).differentiableAt

/-- Exact pointwise divergence of `doubleGyreVelocityPrinted` at $(q, t)$: $\nabla \cdot
v_{\mathrm{printed}} = -2 \pi^2 A \cos(\pi f(q_0, t)) \cos(\pi q_1) \partial_x f(q_0, t)$. -/
theorem pointwiseDiv_doubleGyreVelocityPrinted (p : DoubleGyreParams) (t : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.PDE.pointwiseDiv (doubleGyreVelocityPrinted p t) q =
      -2 * Real.pi ^ 2 * p.A * Real.cos (Real.pi * doubleGyreF p (q 0) t) *
        Real.cos (Real.pi * q 1) * doubleGyreFx p (q 0) t := by
  have h1 : HasFDerivAt (fun r ↦ doubleGyreVelocityPrinted p t r 1) _ q :=
    (hasFDerivAt_vel_coord1 p t q).neg
  rw [pointwiseDiv_of_hasFDerivAt_vec2 (u := doubleGyreVelocityPrinted p t)
    (hasFDerivAt_vel_coord0 p t q) h1]
  simp; ring

/-- Counterexample to the printed second component formula: for `paperDoubleGyreParams` at
$t = 0$ and $q = (0, 1/2) \in [0, 2] \times [0, 1]$, the printed second component is $-\pi / 2$
whereas $\partial_x \psi = +\pi / 2 \ne -\pi / 2$. -/
theorem erratum_doubleGyreVelocityPrinted_ne_streamDeriv :
    let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1 / 2]
    q ∈ doubleGyreDomain ∧
    doubleGyreVelocityPrinted paperDoubleGyreParams 0 q 1 = -(Real.pi / 2) ∧
    deriv (fun s ↦ doubleGyrePsi paperDoubleGyreParams s (q 1) 0) (q 0) = Real.pi / 2 ∧
    doubleGyreVelocityPrinted paperDoubleGyreParams 0 q 1 ≠
      deriv (fun s ↦ doubleGyrePsi paperDoubleGyreParams s (q 1) 0) (q 0) := by
  dsimp only
  have hmem : WithLp.toLp 2 ![(0 : ℝ), 1 / 2] ∈ doubleGyreDomain := by
    rw [mem_doubleGyreDomain_iff]; norm_num
  have hq0 : (WithLp.toLp 2 ![(0 : ℝ), 1 / 2]) 0 = 0 := rfl
  have hq1 : (WithLp.toLp 2 ![(0 : ℝ), 1 / 2]) 1 = 1 / 2 := rfl
  have hfx0 : doubleGyreFx paperDoubleGyreParams 0 0 = 1 := by simp [doubleGyreFx_def]
  have hsin : Real.sin (Real.pi * (1 / 2 : ℝ)) = 1 := by
    rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  have hprinted : doubleGyreVelocityPrinted paperDoubleGyreParams 0
      (WithLp.toLp 2 ![0, 1 / 2]) 1 = -(Real.pi / 2) := by
    rw [doubleGyreVelocityPrinted_apply_one, hq0, hq1, doubleGyreF_zero, mul_zero,
      Real.cos_zero, hfx0, hsin, paperDoubleGyreParams_A]; ring
  have hderiv : deriv (fun s ↦ doubleGyrePsi paperDoubleGyreParams s
      ((WithLp.toLp 2 ![(0 : ℝ), 1 / 2]) 1) 0) ((WithLp.toLp 2 ![(0 : ℝ), 1 / 2]) 0) =
      Real.pi / 2 := by
    rw [hq0, hq1, (hasDerivAt_doubleGyrePsi_x paperDoubleGyreParams 0 (1 / 2) 0).deriv,
      doubleGyreF_zero, mul_zero, Real.cos_zero, hfx0, hsin, paperDoubleGyreParams_A]; ring
  have hne : doubleGyreVelocityPrinted paperDoubleGyreParams 0 (WithLp.toLp 2 ![0, 1 / 2]) 1 ≠
      deriv (fun s ↦ doubleGyrePsi paperDoubleGyreParams s
        ((WithLp.toLp 2 ![(0 : ℝ), 1 / 2]) 1) 0) ((WithLp.toLp 2 ![(0 : ℝ), 1 / 2]) 0) := by
    rw [hprinted, hderiv]; linarith [Real.pi_pos]
  exact ⟨hmem, hprinted, hderiv, hne⟩

/-- Counterexample showing `doubleGyreVelocityPrinted` fails incompressibility: at
`paperDoubleGyreParams` and $t = 0$, its divergence at $(0, 0) \in [0, 2] \times [0, 1]$ is
$-\pi^2 \ne 0$, so it is neither classically divergence-free on $\mathbb{R}^2$ nor on
`doubleGyreDomain`. -/
theorem erratum_doubleGyreVelocityPrinted_not_divergenceFree :
    TauCeti.PDE.pointwiseDiv (doubleGyreVelocityPrinted paperDoubleGyreParams 0) 0 =
      -Real.pi ^ 2 ∧
    TauCeti.PDE.pointwiseDiv (doubleGyreVelocityPrinted paperDoubleGyreParams 0) 0 ≠ 0 ∧
    ¬ TauCeti.PDE.IsClassicalDivergenceFreeOn Set.univ
      (doubleGyreVelocityPrinted paperDoubleGyreParams 0) ∧
    ¬ TauCeti.PDE.IsClassicalDivergenceFreeOn doubleGyreDomain
      (doubleGyreVelocityPrinted paperDoubleGyreParams 0) := by
  have hdiv : TauCeti.PDE.pointwiseDiv (doubleGyreVelocityPrinted paperDoubleGyreParams 0) 0 =
      -Real.pi ^ 2 := by
    rw [pointwiseDiv_doubleGyreVelocityPrinted]; simp [doubleGyreFx_def]; ring
  have hne :
      TauCeti.PDE.pointwiseDiv (doubleGyreVelocityPrinted paperDoubleGyreParams 0) 0 ≠ 0 := by
    rw [hdiv]; exact neg_ne_zero.mpr (pow_ne_zero 2 Real.pi_ne_zero)
  exact ⟨hdiv, hne,
    fun h ↦ hne (h.pointwiseDiv_eq_zero (Set.mem_univ 0)),
    fun h ↦ hne (h.pointwiseDiv_eq_zero zero_mem_doubleGyreDomain)⟩

/-- Counterexample to the max-velocity claim for `paperDoubleGyreParams`: at $q = (2, 1/2) \in
[0, 2] \times [0, 1]$ and $t = 1/4$, we have $f(2, 1/4) = 2$, $\partial_x f(2, 1/4) = 3/2$, and
$\|v(2, 1/2, 1/4)\| = (3 / 2) \pi A > \pi A$. -/
theorem erratum_paperDoubleGyre_speed_gt_pi_mul_A :
    let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1 / 2]
    q ∈ doubleGyreDomain ∧
    doubleGyreF paperDoubleGyreParams 2 (1 / 4) = 2 ∧
    doubleGyreFx paperDoubleGyreParams 2 (1 / 4) = 3 / 2 ∧
    ‖doubleGyreVelocity paperDoubleGyreParams (1 / 4) q‖ =
      (3 / 2) * (Real.pi * paperDoubleGyreParams.A) ∧
    Real.pi * paperDoubleGyreParams.A <
      ‖doubleGyreVelocity paperDoubleGyreParams (1 / 4) q‖ := by
  dsimp only
  have hmem : WithLp.toLp 2 ![(2 : ℝ), 1 / 2] ∈ doubleGyreDomain := by
    rw [mem_doubleGyreDomain_iff]; norm_num
  have hsin : Real.sin (paperDoubleGyreParams.ω * (1 / 4)) = 1 := by
    rw [paperDoubleGyreParams_ω, show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring,
      Real.sin_pi_div_two]
  have hf : doubleGyreF paperDoubleGyreParams 2 (1 / 4) = 2 := by
    rw [doubleGyreF_def, hsin, paperDoubleGyreParams_ε]; norm_num
  have hfx : doubleGyreFx paperDoubleGyreParams 2 (1 / 4) = 3 / 2 := by
    rw [doubleGyreFx_def, hsin, paperDoubleGyreParams_ε]; norm_num
  have hnorm : ‖doubleGyreVelocity paperDoubleGyreParams (1 / 4)
      (WithLp.toLp 2 ![2, 1 / 2])‖ = (3 / 2) * (Real.pi * paperDoubleGyreParams.A) := by
    have hsq : ‖doubleGyreVelocity paperDoubleGyreParams (1 / 4)
        (WithLp.toLp 2 ![2, 1 / 2])‖ ^ 2 =
        ((3 / 2) * (Real.pi * paperDoubleGyreParams.A)) ^ 2 := by
      rw [norm_doubleGyreVelocity_sq]
      change (Real.pi * paperDoubleGyreParams.A) ^ 2 *
          (Real.sin (Real.pi * doubleGyreF paperDoubleGyreParams 2 (1 / 4)) ^ 2 *
              Real.cos (Real.pi * (1 / 2)) ^ 2 +
            Real.cos (Real.pi * doubleGyreF paperDoubleGyreParams 2 (1 / 4)) ^ 2 *
              Real.sin (Real.pi * (1 / 2)) ^ 2 *
              doubleGyreFx paperDoubleGyreParams 2 (1 / 4) ^ 2) = _
      rw [hf, hfx, show Real.pi * 2 = 2 * Real.pi by ring,
        show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_two_pi, Real.cos_two_pi,
        Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
    have hpi : 0 ≤ Real.pi := Real.pi_pos.le
    have hA : 0 ≤ paperDoubleGyreParams.A := by norm_num
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hgt : Real.pi * paperDoubleGyreParams.A <
      ‖doubleGyreVelocity paperDoubleGyreParams (1 / 4) (WithLp.toLp 2 ![2, 1 / 2])‖ := by
    rw [hnorm, paperDoubleGyreParams_A]; nlinarith [Real.pi_pos]
  exact ⟨hmem, hf, hfx, hnorm, hgt⟩

end SourceDiscrepancies

end MobileSensing

end
