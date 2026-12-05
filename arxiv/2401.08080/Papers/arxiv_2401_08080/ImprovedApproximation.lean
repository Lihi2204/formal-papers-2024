module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Costa, "Approximations of the
   integral of a class of sinusoidal composite functions", arXiv:2401.08080 (v1),
   https://arxiv.org/abs/2401.08080v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08080.ErrorAnalysis

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Improved Approximation $C_2(x)$ and Affine-Argument Scaling

This module formalizes the improved approximation $C_2(x)$ using a position-dependent periodic
multiplier $k_2(x)$ and the affine-argument scaling extension to $A\cos(\cos(mx + q))$:
1. **Differential equation for the exact multiplier**:
   equivalence between $C(x) = k(x)\tilde{P}(x) + L(x)$ and the linear first-order ODE
   $\cos(\cos(x)) = k'(x)\tilde{P}(x) + k(x)\tilde{P}'(x) + J_0(1)$.
2. **Cosine-interpolated multiplier $k_2(x)$ and improved approximation $C_2(x)$**:
   $k_2(x) = \frac{k_a - k_b}{2}\cos(2x) + \frac{k_a + k_b}{2}$ interpolating $k_2(t\pi) = k_a$
   and $k_2(t\pi + \frac{\pi}{2}) = k_b$, smoothness, parity, periodicity, and exact derivative
   matching $C_2'(x) = \cos(\cos(x))$ on the entire extremal lattice $D = \{t\frac{\pi}{2} \mid t
   \in \mathbb{Z}\}$, together with zero error at half-period endpoints and a uniform error bound.
3. **Affine-argument scaling**:
   reduction of $\int_l^u A\cos(\cos(mx + q))\,\mathrm{d}x$ ($m \neq 0$) to
   $\frac{A}{m}\int_{ml + q}^{mu + q} \cos(\cos(y))\,\mathrm{d}y$ and scaling of the approximation
   errors for $\frac{A}{m}C_1(mx + q)$ and $\frac{A}{m}C_2(mx + q)$ by $|A| / |m|$.

## Main declarations

* **Exact multiplier ODE**:
  `hasDerivAt_mul_periodicPart_add_linearPart`, `cos_cos_eq_deriv_scale_on_Ioo`,
  `exactIntegral_eq_mul_periodicPart_add_linearPart_of_ode`.
* **Cosine-interpolated multiplier $k_2(x)$**:
  `scaleSecond`, `scaleSecond_def`, `scaleSecond_zero`, `scaleSecond_int_mul_pi`,
  `scaleSecond_pi_div_two`, `scaleSecond_int_mul_pi_add_pi_div_two`,
  `scaleSecond_neg`, `periodic_scaleSecond_pi`, `contDiff_scaleSecond`,
  `hasDerivAt_scaleSecond`, `deriv_scaleSecond`, `scaleSecond_mem_Icc`.
* **Improved approximation $C_2(x)$ and error properties**:
  `approxSecond`, `approxSecond_def`, `approxSecond_eq_formula`,
  `approxSecond_zero`, `approxSecond_neg`, `periodic_approxSecond_sub_linearPart`,
  `contDiff_approxSecond`, `hasDerivAt_approxSecond`, `deriv_approxSecond`,
  `deriv_approxSecond_int_mul_pi`, `deriv_approxSecond_int_mul_pi_add_pi_div_two`,
  `deriv_approxSecond_eq_cosCos_on_D`,
  `approxSecondError`, `approxSecondError_def`, `approxSecondError_nonneg`,
  `approxSecondError_symm`, `approxSecondError_self`, `approxSecondError_eq_exactIntegral`,
  `approxSecond_int_mul_pi_div_two`, `approxSecondError_int_mul_pi_div_two`,
  `abs_exactIntegral_sub_approxSecond_lt`, `approxSecondError_lt`.
* **Affine-argument scaling for $A\cos(\cos(mx + q))$**:
  `affineCosCos`, `affineCosCos_def`,
  `approxFirstAffine`, `approxFirstAffine_def`,
  `approxSecondAffine`, `approxSecondAffine_def`,
  `intervalIntegral_affineCosCos`,
  `abs_integral_affineCosCos_sub_approxFirstAffine_eq`,
  `abs_integral_affineCosCos_sub_approxFirstAffine_lt`,
  `abs_integral_affineCosCos_sub_approxSecondAffine_eq`,
  `abs_integral_affineCosCos_sub_approxSecondAffine_lt`.

## Source correspondence

* Alberto Costa, *"Approximations of the integral of a class of sinusoidal composite functions"*,
  `arXiv:2401.08080v1`, Section 3 (`\label{sec:comcos}`, lines 404–427) and Section 5
  (`\label{sec:concl}`, line 550):
  * Differential equation $\cos(\cos(x)) = k'(x)\tilde{P}(x) + k(x)\tilde{P}'(x) + J_0(1)$
    (line 408):
    `hasDerivAt_mul_periodicPart_add_linearPart`, `cos_cos_eq_deriv_scale_on_Ioo`,
    `exactIntegral_eq_mul_periodicPart_add_linearPart_of_ode`.
  * Interpolation constraints $k(t\pi) = k_a$ and $k(t\pi + \frac{\pi}{2}) = k_b$ and explicit
    cosine formula (lines 413–419):
    `scaleSecond`, `scaleSecond_int_mul_pi`, `scaleSecond_int_mul_pi_add_pi_div_two`,
    `scaleSecond_mem_Icc`.
  * Second complete approximation $C_2(x)$ (`\label{finalcos2}`, line 424):
    `approxSecond`, `approxSecond_eq_formula`, `deriv_approxSecond_int_mul_pi`,
    `deriv_approxSecond_int_mul_pi_add_pi_div_two`, `deriv_approxSecond_eq_cosCos_on_D`,
    `approxSecondError_int_mul_pi_div_two`, `approxSecondError_lt`.
  * Affine-argument extension to $A\cos(\cos(mx + q))$ (Section 5, line 550):
    `affineCosCos`, `approxFirstAffine`, `approxSecondAffine`,
    `intervalIntegral_affineCosCos`,
    `abs_integral_affineCosCos_sub_approxFirstAffine_eq`,
    `abs_integral_affineCosCos_sub_approxFirstAffine_lt`,
    `abs_integral_affineCosCos_sub_approxSecondAffine_eq`,
    `abs_integral_affineCosCos_sub_approxSecondAffine_lt`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_08080

open Filter MeasureTheory Set
open scoped ContDiff Topology

/-! ### 1. Differential Equation for the Exact Periodic Multiplier -/

/-- Product-rule derivative identity for $t \mapsto \kappa(t)\tilde{P}(t) + L(t)$: if $\kappa$
has derivative $\kappa'$ at $x$, then
$(\kappa \tilde{P} + L)'(x) = \kappa' \tilde{P}(x) + \kappa(x)\tilde{P}'(x) + J_0(1)$. -/
theorem hasDerivAt_mul_periodicPart_add_linearPart {κ : ℝ → ℝ} {κ' x : ℝ}
    (hκ : HasDerivAt κ κ' x) :
    HasDerivAt (fun t ↦ κ t * periodicPart t + linearPart t)
      (κ' * periodicPart x + κ x * deriv periodicPart x + Real.besselJ 0 1) x := by
  have hp : HasDerivAt periodicPart (deriv periodicPart x) x :=
    (hasDerivAt_periodicPart x).deriv ▸ hasDerivAt_periodicPart x
  exact ((hκ.mul hp).add (hasDerivAt_linearPart x)).congr_deriv (by ring)

/-- Forward ODE implication: if $C(x) = \kappa(x)\tilde{P}(x) + L(x)$ on an open interval
$(a, b)$ and $\kappa$ is differentiable on $(a, b)$, then
$\cos(\cos(x)) = \kappa'(x)\tilde{P}(x) + \kappa(x)\tilde{P}'(x) + J_0(1)$ for every
$x \in (a, b)$. -/
theorem cos_cos_eq_deriv_scale_on_Ioo {κ : ℝ → ℝ} {a b : ℝ}
    (hκ : ∀ x ∈ Ioo a b, DifferentiableAt ℝ κ x)
    (heq : ∀ x ∈ Ioo a b, exactIntegral x = κ x * periodicPart x + linearPart x) :
    ∀ x ∈ Ioo a b,
      Real.cos (Real.cos x) =
        deriv κ x * periodicPart x + κ x * deriv periodicPart x + Real.besselJ 0 1 := by
  intro x hx
  have h1 : HasDerivAt (fun t ↦ κ t * periodicPart t + linearPart t)
      (deriv κ x * periodicPart x + κ x * deriv periodicPart x + Real.besselJ 0 1) x :=
    hasDerivAt_mul_periodicPart_add_linearPart (hκ x hx).hasDerivAt
  have h2 : HasDerivAt (fun t ↦ κ t * periodicPart t + linearPart t) (Real.cos (Real.cos x)) x :=
    (hasDerivAt_exactIntegral x).congr_of_eventuallyEq
      (eventually_of_mem (mem_nhds_iff.mpr ⟨Ioo a b, Subset.rfl, isOpen_Ioo, hx⟩)
        fun y hy ↦ (heq y hy).symm)
  exact h2.unique h1

/-- Converse ODE uniqueness: if $\kappa$ is differentiable on $\mathbb{R}$ and satisfies
$\cos(\cos(x)) = \kappa'(x)\tilde{P}(x) + \kappa(x)\tilde{P}'(x) + J_0(1)$ everywhere on
$\mathbb{R}$, then $C(x) = \kappa(x)\tilde{P}(x) + L(x)$ for all $x \in \mathbb{R}$. -/
theorem exactIntegral_eq_mul_periodicPart_add_linearPart_of_ode {κ : ℝ → ℝ}
    (hκ : Differentiable ℝ κ)
    (hode : ∀ x : ℝ,
      Real.cos (Real.cos x) =
        deriv κ x * periodicPart x + κ x * deriv periodicPart x + Real.besselJ 0 1) :
    ∀ x : ℝ, exactIntegral x = κ x * periodicPart x + linearPart x := by
  let H : ℝ → ℝ := fun x ↦ exactIntegral x - (κ x * periodicPart x + linearPart x)
  have hH_deriv : ∀ x : ℝ, HasDerivAt H 0 x := fun x ↦ by
    have h1 := hasDerivAt_exactIntegral x
    have h2 := hasDerivAt_mul_periodicPart_add_linearPart (hκ x).hasDerivAt
    exact (h1.sub h2).congr_deriv (by linarith [hode x])
  have hconst : ∀ x : ℝ, H x = H 0 := fun x ↦
    is_const_of_deriv_eq_zero (fun y ↦ (hH_deriv y).differentiableAt)
      (fun y ↦ (hH_deriv y).deriv) x 0
  have hH0 : H 0 = 0 := by simp [H]
  intro x
  have hHx : H x = 0 := (hconst x).trans hH0
  dsimp only [H] at hHx
  linarith

/-! ### 2. Cosine-Interpolated Multiplier $k_2(x)$ and Improved Approximation $C_2(x)$ -/

/-- Position-dependent periodic scaling function
$k_2(x) = \frac{k_a - k_b}{2}\cos(2x) + \frac{k_a + k_b}{2}$ interpolating $k_a$ on $D_a$ and
$k_b$ on $D_b$. -/
noncomputable def scaleSecond (x : ℝ) : ℝ :=
  ((scaleKa - scaleKb) / 2) * Real.cos (2 * x) + (scaleKa + scaleKb) / 2

theorem scaleSecond_def (x : ℝ) :
    scaleSecond x = ((scaleKa - scaleKb) / 2) * Real.cos (2 * x) + (scaleKa + scaleKb) / 2 :=
  rfl

@[simp]
theorem scaleSecond_zero : scaleSecond 0 = scaleKa := by
  rw [scaleSecond_def, mul_zero, Real.cos_zero]
  ring

/-- Interpolation on $D_a = \{t \pi \mid t \in \mathbb{Z}\}$: $k_2(t\pi) = k_a$ for every
$t \in \mathbb{Z}$. -/
theorem scaleSecond_int_mul_pi (t : ℤ) : scaleSecond (t * Real.pi) = scaleKa := by
  rw [scaleSecond_def]
  have hcos : Real.cos (2 * (t * Real.pi)) = 1 := by
    have harg : 2 * ((t : ℝ) * Real.pi) = (t : ℝ) * (2 * Real.pi) := by ring
    rw [harg, Real.cos_int_mul_two_pi]
  rw [hcos]
  ring

@[simp]
theorem scaleSecond_pi_div_two : scaleSecond (Real.pi / 2) = scaleKb := by
  rw [scaleSecond_def, show 2 * (Real.pi / 2) = Real.pi by ring, Real.cos_pi]
  ring

/-- Interpolation on $D_b = \{t \pi + \frac{\pi}{2} \mid t \in \mathbb{Z}\}$:
$k_2(t\pi + \frac{\pi}{2}) = k_b$ for every $t \in \mathbb{Z}$. -/
theorem scaleSecond_int_mul_pi_add_pi_div_two (t : ℤ) :
    scaleSecond (t * Real.pi + Real.pi / 2) = scaleKb := by
  rw [scaleSecond_def]
  have hcos : Real.cos (2 * (t * Real.pi + Real.pi / 2)) = -1 := by
    have harg : 2 * ((t : ℝ) * Real.pi + Real.pi / 2) = Real.pi + (t : ℝ) * (2 * Real.pi) := by
      ring
    rw [harg, Real.cos_add_int_mul_two_pi, Real.cos_pi]
  rw [hcos]
  ring

/-- Evenness $k_2(-x) = k_2(x)$ for all $x \in \mathbb{R}$. -/
theorem scaleSecond_neg (x : ℝ) : scaleSecond (-x) = scaleSecond x := by
  rw [scaleSecond_def, scaleSecond_def, show 2 * (-x) = -(2 * x) by ring, Real.cos_neg]

/-- $\pi$-periodicity of $k_2(x)$. -/
theorem periodic_scaleSecond_pi : Function.Periodic scaleSecond Real.pi := fun x ↦ by
  rw [scaleSecond_def, scaleSecond_def, show 2 * (x + Real.pi) = 2 * x + 2 * Real.pi by ring,
    Real.cos_add_two_pi]

/-- Smoothness ($C^\infty$) of $k_2(x)$ on $\mathbb{R}$. -/
theorem contDiff_scaleSecond : ContDiff ℝ ∞ scaleSecond := by
  rw [funext scaleSecond_def]
  exact (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))).add
    contDiff_const

/-- Derivative identity $k_2'(x) = -(k_a - k_b)\sin(2x)$ for all $x \in \mathbb{R}$. -/
theorem hasDerivAt_scaleSecond (x : ℝ) :
    HasDerivAt scaleSecond (-(scaleKa - scaleKb) * Real.sin (2 * x)) x := by
  rw [funext scaleSecond_def]
  have h2x : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := by
    simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
  have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos (2 * t)) (-Real.sin (2 * x) * 2) x :=
    (Real.hasDerivAt_cos (2 * x)).comp x h2x
  exact ((hcos.const_mul ((scaleKa - scaleKb) / 2)).add_const ((scaleKa + scaleKb) / 2)).congr_deriv
    (by ring)

/-- Pointwise `deriv` formula $k_2'(x) = -(k_a - k_b)\sin(2x)$. -/
theorem deriv_scaleSecond (x : ℝ) :
    deriv scaleSecond x = -(scaleKa - scaleKb) * Real.sin (2 * x) :=
  (hasDerivAt_scaleSecond x).deriv

/-- Range enclosure $k_2(x) \in [k_b, k_a]$ for every $x \in \mathbb{R}$. -/
theorem scaleSecond_mem_Icc (x : ℝ) : scaleSecond x ∈ Icc scaleKb scaleKa := by
  rw [scaleSecond_def]
  have hdiff : 0 ≤ (scaleKa - scaleKb) / 2 := by linarith [scaleKb_lt_scaleKa]
  have hlo := Real.neg_one_le_cos (2 * x)
  have hhi := Real.cos_le_one (2 * x)
  constructor <;> nlinarith

/-- Second complete approximation
$C_2(x) = k_2(x)\tilde{P}(x) + L(x) =
\left(\frac{k_a - k_b}{2}\cos(2x) + \frac{k_a + k_b}{2}\right)
\left(-\frac{\sin(\cos(x))}{\sin(x)} + \sin(1)\cot(x)\right) + J_0(1)x$. -/
noncomputable def approxSecond (x : ℝ) : ℝ :=
  scaleSecond x * periodicPart x + linearPart x

theorem approxSecond_def (x : ℝ) :
    approxSecond x = scaleSecond x * periodicPart x + linearPart x := rfl

/-- Explicit closed-form formula for $C_2(x)$. -/
theorem approxSecond_eq_formula (x : ℝ) :
    approxSecond x =
      ((scaleKa - scaleKb) / 2 * Real.cos (2 * x) + (scaleKa + scaleKb) / 2) *
        (-Real.sin (Real.cos x) / Real.sin x + Real.sin 1 * Real.cot x) +
        Real.besselJ 0 1 * x := by
  rw [approxSecond_def, scaleSecond_def, periodicPart_def, linearPart_def]

@[simp]
theorem approxSecond_zero : approxSecond 0 = 0 := by
  rw [approxSecond_def, periodicPart_zero, linearPart_zero, mul_zero, add_zero]

/-- Oddness $C_2(-x) = -C_2(x)$ for all $x \in \mathbb{R}$. -/
theorem approxSecond_neg (x : ℝ) : approxSecond (-x) = -approxSecond x := by
  rw [approxSecond_def, approxSecond_def, scaleSecond_neg, periodicPart_neg, linearPart_neg]
  ring

/-- $\pi$-periodicity of the periodic component $C_2(x) - L(x) = k_2(x)\tilde{P}(x)$. -/
theorem periodic_approxSecond_sub_linearPart :
    Function.Periodic (fun x ↦ approxSecond x - linearPart x) Real.pi := fun x ↦ by
  dsimp only
  rw [approxSecond_def, approxSecond_def, periodic_scaleSecond_pi x, periodic_periodicPart_pi x]
  ring

/-- Smoothness ($C^\infty$) of $C_2(x)$ on $\mathbb{R}$. -/
theorem contDiff_approxSecond : ContDiff ℝ ∞ approxSecond := by
  rw [funext approxSecond_def]
  exact (contDiff_scaleSecond.mul contDiff_periodicPart).add contDiff_linearPart

/-- Global derivative identity
$C_2'(x) = -(k_a - k_b)\sin(2x)\tilde{P}(x) + k_2(x)\tilde{P}'(x) + J_0(1)$ for all
$x \in \mathbb{R}$. -/
theorem hasDerivAt_approxSecond (x : ℝ) :
    HasDerivAt approxSecond
      (-(scaleKa - scaleKb) * Real.sin (2 * x) * periodicPart x +
        scaleSecond x * deriv periodicPart x + Real.besselJ 0 1) x := by
  rw [funext approxSecond_def]
  exact hasDerivAt_mul_periodicPart_add_linearPart (hasDerivAt_scaleSecond x)

/-- Pointwise `deriv` formula for $C_2'(x)$. -/
theorem deriv_approxSecond (x : ℝ) :
    deriv approxSecond x =
      -(scaleKa - scaleKb) * Real.sin (2 * x) * periodicPart x +
        scaleSecond x * deriv periodicPart x + Real.besselJ 0 1 :=
  (hasDerivAt_approxSecond x).deriv

/-- Exact derivative matching $C_2'(t\pi) = \cos(\cos(t\pi))$ at every point of
$D_a = \{t \pi \mid t \in \mathbb{Z}\}$. -/
theorem deriv_approxSecond_int_mul_pi (t : ℤ) :
    deriv approxSecond (t * Real.pi) = Real.cos (Real.cos (t * Real.pi)) := by
  rw [deriv_approxSecond, periodicPart_int_mul_pi t, scaleSecond_int_mul_pi t, mul_zero, zero_add]
  have hd := (deriv_scale_periodicPart_add_linearPart_eq_at_int_mul_pi scaleKa t).mpr rfl
  have h1 : HasDerivAt (fun x ↦ scaleKa * periodicPart x + linearPart x)
      (scaleKa * deriv periodicPart (t * Real.pi) + Real.besselJ 0 1) (t * Real.pi) := by
    simpa using hasDerivAt_mul_periodicPart_add_linearPart (hasDerivAt_const (t * Real.pi) scaleKa)
  rw [h1.deriv] at hd
  exact hd

/-- Exact derivative matching $C_2'(t\pi + \frac{\pi}{2}) = \cos(\cos(t\pi + \frac{\pi}{2}))$ at
every point of $D_b = \{t \pi + \frac{\pi}{2} \mid t \in \mathbb{Z}\}$. -/
theorem deriv_approxSecond_int_mul_pi_add_pi_div_two (t : ℤ) :
    deriv approxSecond (t * Real.pi + Real.pi / 2) =
      Real.cos (Real.cos (t * Real.pi + Real.pi / 2)) := by
  let x₀ : ℝ := t * Real.pi + Real.pi / 2
  have hp0 : periodicPart x₀ = 0 :=
    (periodicPart_eq_zero_iff x₀).mpr ⟨2 * t + 1, by dsimp only [x₀]; push_cast; ring⟩
  rw [deriv_approxSecond]
  change -(scaleKa - scaleKb) * Real.sin (2 * x₀) * periodicPart x₀ +
      scaleSecond x₀ * deriv periodicPart x₀ + Real.besselJ 0 1 = Real.cos (Real.cos x₀)
  rw [hp0, mul_zero, zero_add, scaleSecond_int_mul_pi_add_pi_div_two t]
  have hd :=
    (deriv_scale_periodicPart_add_linearPart_eq_at_int_mul_pi_add_half scaleKb t).mpr rfl
  have h1 : HasDerivAt (fun x ↦ scaleKb * periodicPart x + linearPart x)
      (scaleKb * deriv periodicPart x₀ + Real.besselJ 0 1) x₀ := by
    simpa using hasDerivAt_mul_periodicPart_add_linearPart (hasDerivAt_const x₀ scaleKb)
  rw [h1.deriv] at hd
  exact hd

/-- Exact derivative matching $C_2'(t \frac{\pi}{2}) = \cos(\cos(t \frac{\pi}{2}))$ across the
entire extremal lattice $D = \{t \frac{\pi}{2} \mid t \in \mathbb{Z}\}$. -/
theorem deriv_approxSecond_eq_cosCos_on_D (t : ℤ) :
    deriv approxSecond (t * (Real.pi / 2)) = Real.cos (Real.cos (t * (Real.pi / 2))) := by
  rcases Int.even_or_odd t with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have harg : ((k + k : ℤ) : ℝ) * (Real.pi / 2) = k * Real.pi := by push_cast; ring
    rw [harg]
    exact deriv_approxSecond_int_mul_pi k
  · have harg : ((2 * k + 1 : ℤ) : ℝ) * (Real.pi / 2) = k * Real.pi + Real.pi / 2 := by
      push_cast; ring
    rw [harg]
    exact deriv_approxSecond_int_mul_pi_add_pi_div_two k

/-- Definite-integral approximation error
$\epsilon_2(l, u) = \left|\int_l^u \cos(\cos(x))\,\mathrm{d}x - C_2(u) + C_2(l)\right|$
for the improved approximation $C_2$. -/
noncomputable def approxSecondError (l u : ℝ) : ℝ :=
  |(∫ x in l..u, Real.cos (Real.cos x)) - approxSecond u + approxSecond l|

theorem approxSecondError_def (l u : ℝ) :
    approxSecondError l u =
      |(∫ x in l..u, Real.cos (Real.cos x)) - approxSecond u + approxSecond l| := rfl

/-- Nonnegativity of `approxSecondError l u`. -/
theorem approxSecondError_nonneg (l u : ℝ) : 0 ≤ approxSecondError l u :=
  abs_nonneg _

/-- Symmetry $\epsilon_2(u, l) = \epsilon_2(l, u)$ under swapping integration endpoints. -/
theorem approxSecondError_symm (l u : ℝ) : approxSecondError u l = approxSecondError l u := by
  rw [approxSecondError_def, approxSecondError_def, intervalIntegral.integral_symm l u, ← abs_neg]
  congr 1
  ring

@[simp]
theorem approxSecondError_self (x : ℝ) : approxSecondError x x = 0 := by
  simp [approxSecondError_def]

/-- Exact antiderivative error formula
$\epsilon_2(l, u) = |C(u) - C(l) - C_2(u) + C_2(l)|$. -/
theorem approxSecondError_eq_exactIntegral (l u : ℝ) :
    approxSecondError l u =
      |exactIntegral u - exactIntegral l - approxSecond u + approxSecond l| := by
  rw [approxSecondError_def, intervalIntegral_cos_cos]

/-- Exact agreement $C_2(h \frac{\pi}{2}) = C(h \frac{\pi}{2})$ at every half-period node
$h \frac{\pi}{2}$ ($h \in \mathbb{Z}$). -/
theorem approxSecond_int_mul_pi_div_two (h : ℤ) :
    approxSecond (h * (Real.pi / 2)) = exactIntegral (h * (Real.pi / 2)) := by
  rw [approxSecond_def, periodicPart_int_mul_pi_div_two h, mul_zero, zero_add,
    exactIntegral_int_mul_pi_div_two h]

/-- Zero definite-integral error $\epsilon_2(h_1 \frac{\pi}{2}, h_2 \frac{\pi}{2}) = 0$ between
any two half-period nodes ($h_1, h_2 \in \mathbb{Z}$). -/
theorem approxSecondError_int_mul_pi_div_two (h₁ h₂ : ℤ) :
    approxSecondError (h₁ * (Real.pi / 2)) (h₂ * (Real.pi / 2)) = 0 := by
  rw [approxSecondError_eq_exactIntegral, approxSecond_int_mul_pi_div_two h₁,
    approxSecond_int_mul_pi_div_two h₂]
  norm_num

private lemma abs_deriv_exactIntegral_sub_approxSecond_le (t : ℝ) :
    |deriv (fun x ↦ exactIntegral x - approxSecond x) t| ≤ (122 : ℝ) / 10000 := by
  have hd2 : HasDerivAt (fun x ↦ exactIntegral x - approxSecond x)
      (Real.cos (Real.cos t) -
        (-(scaleKa - scaleKb) * Real.sin (2 * t) * periodicPart t +
          scaleSecond t * deriv periodicPart t + Real.besselJ 0 1)) t :=
    (hasDerivAt_exactIntegral t).sub (hasDerivAt_approxSecond t)
  have hd1 : HasDerivAt (fun x ↦ exactIntegral x - approxFirst x)
      (Real.cos (Real.cos t) - (scaleK * deriv periodicPart t + Real.besselJ 0 1)) t :=
    (hasDerivAt_exactIntegral t).sub (hasDerivAt_approxFirst t)
  have h1 : |Real.cos (Real.cos t) - (scaleK * deriv periodicPart t + Real.besselJ 0 1)| ≤
      (31 : ℝ) / 10000 := by
    rw [← hd1.deriv]
    exact abs_deriv_exactIntegral_sub_approxFirst_le t
  have h2 : |(scaleKa - scaleKb) * Real.sin (2 * t) * periodicPart t| ≤ (21 : ℝ) / 10000 := by
    rw [abs_mul, abs_mul, abs_of_pos (sub_pos.mpr scaleKb_lt_scaleKa)]
    have hsin2 : |Real.sin (2 * t)| ≤ 1 := Real.abs_sin_le_one _
    have hp_abs : |periodicPart t| ≤ 1 / 6 := by
      rw [periodicPart_eq_sin_mul_cos_mul_kernel, abs_mul, abs_mul]
      have hs : |Real.sin t| ≤ 1 := Real.abs_sin_le_one _
      have hc : |Real.cos t| ≤ 1 := Real.abs_cos_le_one _
      have hv : Real.cos t ^ 2 ∈ Icc (0 : ℝ) 1 :=
        ⟨sq_nonneg _, by nlinarith [Real.sin_sq_add_cos_sq t, sq_nonneg (Real.sin t)]⟩
      have hlo := sinResidualKernel_ge_poly4_add_term4 hv
      have hhi := sinResidualKernel_neg hv
      rw [sinResidualPoly4_eq, sinResidualTerm_four_eq] at hlo
      have hv0 := hv.1
      have hv1 := hv.2
      have hv2_nn : 0 ≤ (Real.cos t ^ 2) ^ 2 := sq_nonneg _
      have hv3_nn : 0 ≤ (Real.cos t ^ 2) ^ 3 := by positivity
      have hv4_nn : 0 ≤ (Real.cos t ^ 2) ^ 4 := by positivity
      have hv2_le : (Real.cos t ^ 2) ^ 2 ≤ 1 := by nlinarith
      have hv3_le : (Real.cos t ^ 2) ^ 3 ≤ 1 := by nlinarith
      have hv4_le : (Real.cos t ^ 2) ^ 4 ≤ 1 := by nlinarith
      have hk_abs : |sinResidualKernel (Real.cos t ^ 2)| ≤ 1 / 6 := by
        rw [abs_of_neg hhi]
        linarith
      have hsc : |Real.sin t| * |Real.cos t| ≤ 1 := by
        nlinarith [abs_nonneg (Real.sin t), abs_nonneg (Real.cos t)]
      nlinarith [abs_nonneg (sinResidualKernel (Real.cos t ^ 2))]
    have hdiff := scaleKa_sub_scaleKb_lt
    have hdiff_nn : 0 ≤ scaleKa - scaleKb := sub_nonneg.mpr scaleKb_lt_scaleKa.le
    have h12 : (scaleKa - scaleKb) * |Real.sin (2 * t)| ≤ (12356 : ℝ) / 1000000 := by
      nlinarith [abs_nonneg (Real.sin (2 * t))]
    nlinarith [abs_nonneg (periodicPart t)]
  have h3 : |(scaleSecond t - scaleK) * deriv periodicPart t| ≤ (7 : ℝ) / 1000 := by
    rw [abs_mul]
    have hsk := abs_sub_scaleK_le_of_mem_Icc (scaleSecond_mem_Icc t)
    have hdp_abs : |deriv periodicPart t| ≤ 1 := by
      rw [deriv_periodicPart, abs_le]
      have hcos_abs := abs_le.mp (Real.abs_cos_le_one (Real.cos t))
      have hcos_nn : 0 ≤ Real.cos (Real.cos t) :=
        Real.cos_nonneg_of_mem_Icc
          ⟨by linarith [Real.neg_one_le_cos t, Real.two_le_pi],
           by linarith [Real.cos_le_one t, Real.two_le_pi]⟩
      have hsin_gt := sin_one_gt
      have hsin_lt := sin_one_lt
      have hv : Real.cos t ^ 2 ∈ Icc (0 : ℝ) 1 :=
        ⟨sq_nonneg _, by nlinarith [Real.sin_sq_add_cos_sq t, sq_nonneg (Real.sin t)]⟩
      have hphi_hi := (sinResidualKernel_neg hv).le
      have hphi_lo := sinResidualKernel_ge_poly4_add_term4 hv
      rw [sinResidualPoly4_eq, sinResidualTerm_four_eq] at hphi_lo
      have hv0 := hv.1
      have hv1 := hv.2
      have hv2_nn : 0 ≤ (Real.cos t ^ 2) ^ 2 := sq_nonneg _
      have hv3_nn : 0 ≤ (Real.cos t ^ 2) ^ 3 := by positivity
      have hv4_nn : 0 ≤ (Real.cos t ^ 2) ^ 4 := by positivity
      have hv2_le : (Real.cos t ^ 2) ^ 2 ≤ 1 := by nlinarith
      have hv3_le : (Real.cos t ^ 2) ^ 3 ≤ 1 := by nlinarith
      have hv4_le : (Real.cos t ^ 2) ^ 4 ≤ 1 := by nlinarith
      have hphi_ge : -1 / 6 ≤ sinResidualKernel (Real.cos t ^ 2) := by linarith
      have hprod_hi : Real.cos t ^ 2 * sinResidualKernel (Real.cos t ^ 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hv0 hphi_hi
      have hprod_lo : -1 / 6 ≤ Real.cos t ^ 2 * sinResidualKernel (Real.cos t ^ 2) := by nlinarith
      constructor <;> linarith
    have hdiff := scaleKa_sub_scaleKb_lt
    have hdiff_nn : 0 ≤ scaleKa - scaleKb := sub_nonneg.mpr scaleKb_lt_scaleKa.le
    nlinarith [abs_nonneg (scaleSecond t - scaleK), abs_nonneg (deriv periodicPart t)]
  have hrew : Real.cos (Real.cos t) -
      (-(scaleKa - scaleKb) * Real.sin (2 * t) * periodicPart t +
        scaleSecond t * deriv periodicPart t + Real.besselJ 0 1) =
      (Real.cos (Real.cos t) - (scaleK * deriv periodicPart t + Real.besselJ 0 1)) +
        ((scaleKa - scaleKb) * Real.sin (2 * t) * periodicPart t) +
        (-((scaleSecond t - scaleK) * deriv periodicPart t)) := by ring
  have htri1 := abs_add_le
    ((Real.cos (Real.cos t) - (scaleK * deriv periodicPart t + Real.besselJ 0 1)) +
      ((scaleKa - scaleKb) * Real.sin (2 * t) * periodicPart t))
    (-((scaleSecond t - scaleK) * deriv periodicPart t))
  have htri2 := abs_add_le
    (Real.cos (Real.cos t) - (scaleK * deriv periodicPart t + Real.besselJ 0 1))
    ((scaleKa - scaleKb) * Real.sin (2 * t) * periodicPart t)
  rw [hd2.deriv, hrew]
  rw [abs_neg] at htri1
  linarith

/-- Unconditional global pointwise error bound $|C(x) - C_2(x)| < 10^{-2}$ for every
$x \in \mathbb{R}$. -/
theorem abs_exactIntegral_sub_approxSecond_lt (x : ℝ) :
    |exactIntegral x - approxSecond x| < (1 : ℝ) / 100 := by
  let E : ℝ → ℝ := fun t ↦ exactIntegral t - approxSecond t
  have hE_odd : ∀ t, E (-t) = -E t := fun t ↦ by
    dsimp only [E]
    rw [exactIntegral_neg, approxSecond_neg]
    ring
  have hE_per : Function.Periodic E Real.pi := fun t ↦ by
    have h1 := periodic_exactIntegral_sub_linearPart t
    have h2 := periodic_approxSecond_sub_linearPart t
    dsimp only [E]
    linarith
  have hE_zero : E 0 = 0 := by simp [E]
  have hE_half : E (Real.pi / 2) = 0 := by
    have h1 := approxSecond_int_mul_pi_div_two 1
    dsimp only [E]
    simp only [Int.cast_one, one_mul] at h1
    linarith
  have hE_diff : Differentiable ℝ E := fun t ↦
    ((hasDerivAt_exactIntegral t).sub (hasDerivAt_approxSecond t)).differentiableAt
  have hpi : Real.pi < (315 : ℝ) / 100 := by linarith [Real.pi_lt_d2]
  have hE_bound_Icc : ∀ y ∈ Icc (0 : ℝ) (Real.pi / 2), |E y| < (1 : ℝ) / 100 := by
    intro y hy
    rcases le_total y (Real.pi / 4) with hle | hge
    · have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
        (fun t _ ↦ hE_diff t) (fun t _ ↦ abs_deriv_exactIntegral_sub_approxSecond_le t)
        (convex_Icc 0 (Real.pi / 4)) ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨hy.1, hle⟩
      rw [hE_zero, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg hy.1] at hmvt
      linarith
    · have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
        (fun t _ ↦ hE_diff t) (fun t _ ↦ abs_deriv_exactIntegral_sub_approxSecond_le t)
        (convex_Icc (Real.pi / 4) (Real.pi / 2)) ⟨hge, hy.2⟩
        ⟨by linarith [Real.pi_pos], le_rfl⟩
      rw [hE_half, zero_sub, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr hy.2)] at hmvt
      linarith
  let n : ℤ := ⌊x / Real.pi⌋
  let r : ℝ := x - n * Real.pi
  have hr_nn : 0 ≤ r := by
    have hle := Int.floor_le (x / Real.pi)
    rw [le_div_iff₀ Real.pi_pos] at hle
    dsimp only [r, n]
    linarith
  have hr_lt : r < Real.pi := by
    have hlt := Int.lt_floor_add_one (x / Real.pi)
    rw [div_lt_iff₀ Real.pi_pos] at hlt
    dsimp only [r, n]
    linarith
  have hx_eq : E x = E r := by
    have hx_split : x = r + n * Real.pi := by dsimp only [r]; ring
    rw [hx_split, hE_per.int_mul n r]
  change |E x| < (1 : ℝ) / 100
  rw [hx_eq]
  rcases le_total r (Real.pi / 2) with hle | hgt
  · exact hE_bound_Icc r ⟨hr_nn, hle⟩
  · have hsym : E (Real.pi - r) = -E r := by
      have harg : Real.pi - r = -r + Real.pi := by ring
      rw [harg, hE_per (-r), hE_odd r]
    have habs : |E r| = |E (Real.pi - r)| := by rw [hsym, abs_neg]
    rw [habs]
    exact hE_bound_Icc (Real.pi - r) ⟨by linarith, by linarith⟩

/-- Unconditional global definite-integral error bound
$\epsilon_2(l, u) = \left|\int_l^u \cos(\cos(x))\,\mathrm{d}x - C_2(u) + C_2(l)\right| <
2 \cdot 10^{-2}$ valid for all $l, u \in \mathbb{R}$. -/
theorem approxSecondError_lt (l u : ℝ) :
    approxSecondError l u < (2 : ℝ) / 100 := by
  rw [approxSecondError_eq_exactIntegral]
  have hsplit : exactIntegral u - exactIntegral l - approxSecond u + approxSecond l =
      (exactIntegral u - approxSecond u) - (exactIntegral l - approxSecond l) := by ring
  rw [hsplit]
  have htri : |(exactIntegral u - approxSecond u) - (exactIntegral l - approxSecond l)| ≤
      |exactIntegral u - approxSecond u| + |exactIntegral l - approxSecond l| := abs_sub _ _
  linarith [abs_exactIntegral_sub_approxSecond_lt u, abs_exactIntegral_sub_approxSecond_lt l]

/-! ### 3. Affine-Argument Scaling for $A \cos(\cos(m x + q))$ -/

/-- Scaled and phase-shifted integrand $x \mapsto A \cos(\cos(m x + q))$
($A, m, q \in \mathbb{R}$). -/
noncomputable def affineCosCos (A m q x : ℝ) : ℝ :=
  A * Real.cos (Real.cos (m * x + q))

theorem affineCosCos_def (A m q x : ℝ) :
    affineCosCos A m q x = A * Real.cos (Real.cos (m * x + q)) := rfl

/-- Scaled first approximation $\frac{A}{m} C_1(m x + q)$ for the antiderivative of
$A \cos(\cos(m x + q))$ ($m \neq 0$). -/
noncomputable def approxFirstAffine (A m q x : ℝ) : ℝ :=
  (A / m) * approxFirst (m * x + q)

theorem approxFirstAffine_def (A m q x : ℝ) :
    approxFirstAffine A m q x = (A / m) * approxFirst (m * x + q) := rfl

/-- Scaled second approximation $\frac{A}{m} C_2(m x + q)$ for the antiderivative of
$A \cos(\cos(m x + q))$ ($m \neq 0$). -/
noncomputable def approxSecondAffine (A m q x : ℝ) : ℝ :=
  (A / m) * approxSecond (m * x + q)

theorem approxSecondAffine_def (A m q x : ℝ) :
    approxSecondAffine A m q x = (A / m) * approxSecond (m * x + q) := rfl

/-- Exact affine change-of-variables identity
$\int_l^u A \cos(\cos(m x + q))\,\mathrm{d}x =
\frac{A}{m} \int_{ml + q}^{mu + q} \cos(\cos(y))\,\mathrm{d}y$ for all $m \neq 0$. -/
theorem intervalIntegral_affineCosCos {m : ℝ} (hm : m ≠ 0) (A q l u : ℝ) :
    ∫ x in l..u, affineCosCos A m q x =
      (A / m) * ∫ y in (m * l + q)..(m * u + q), Real.cos (Real.cos y) := by
  have hcomp := intervalIntegral.integral_comp_mul_add
    (f := fun y : ℝ ↦ Real.cos (Real.cos y)) hm q (a := l) (b := u)
  rw [funext (affineCosCos_def A m q), intervalIntegral.integral_const_mul, hcomp, smul_eq_mul]
  ring

/-- Exact error scaling for $\frac{A}{m} C_1(m x + q)$ ($m \neq 0$):
$\left|\int_l^u A \cos(\cos(m x + q))\,\mathrm{d}x -
\left(\frac{A}{m} C_1(m u + q) - \frac{A}{m} C_1(m l + q)\right)\right| =
\frac{|A|}{|m|} \epsilon(m l + q, m u + q)$. -/
theorem abs_integral_affineCosCos_sub_approxFirstAffine_eq {m : ℝ} (hm : m ≠ 0) (A q l u : ℝ) :
    |(∫ x in l..u, affineCosCos A m q x) -
        (approxFirstAffine A m q u - approxFirstAffine A m q l)| =
      (|A| / |m|) * approxFirstError (m * l + q) (m * u + q) := by
  rw [intervalIntegral_affineCosCos hm, approxFirstAffine_def, approxFirstAffine_def,
    approxFirstError_def]
  have hfac :
      (A / m) * (∫ y in (m * l + q)..(m * u + q), Real.cos (Real.cos y)) -
        ((A / m) * approxFirst (m * u + q) - (A / m) * approxFirst (m * l + q)) =
      (A / m) *
        ((∫ y in (m * l + q)..(m * u + q), Real.cos (Real.cos y)) -
          approxFirst (m * u + q) + approxFirst (m * l + q)) := by ring
  rw [hfac, abs_mul, abs_div]

/-- Uniform error bound for $\frac{A}{m} C_1(m x + q)$ ($m \neq 0$):
$\left|\int_l^u A \cos(\cos(m x + q))\,\mathrm{d}x -
\left(\frac{A}{m} C_1(m u + q) - \frac{A}{m} C_1(m l + q)\right)\right| \le
\frac{|A|}{|m|} \cdot 9.6 \cdot 10^{-4}$. -/
theorem abs_integral_affineCosCos_sub_approxFirstAffine_le {m : ℝ} (hm : m ≠ 0) (A q l u : ℝ) :
    |(∫ x in l..u, affineCosCos A m q x) -
        (approxFirstAffine A m q u - approxFirstAffine A m q l)| ≤
      (|A| / |m|) * ((96 : ℝ) / 100000) := by
  rw [abs_integral_affineCosCos_sub_approxFirstAffine_eq hm]
  exact mul_le_mul_of_nonneg_left (approxFirstError_lt _ _).le (by positivity)

/-- Exact error scaling for $\frac{A}{m} C_2(m x + q)$ ($m \neq 0$):
$\left|\int_l^u A \cos(\cos(m x + q))\,\mathrm{d}x -
\left(\frac{A}{m} C_2(m u + q) - \frac{A}{m} C_2(m l + q)\right)\right| =
\frac{|A|}{|m|} \epsilon_2(m l + q, m u + q)$. -/
theorem abs_integral_affineCosCos_sub_approxSecondAffine_eq {m : ℝ} (hm : m ≠ 0) (A q l u : ℝ) :
    |(∫ x in l..u, affineCosCos A m q x) -
        (approxSecondAffine A m q u - approxSecondAffine A m q l)| =
      (|A| / |m|) * approxSecondError (m * l + q) (m * u + q) := by
  rw [intervalIntegral_affineCosCos hm, approxSecondAffine_def, approxSecondAffine_def,
    approxSecondError_def]
  have hfac :
      (A / m) * (∫ y in (m * l + q)..(m * u + q), Real.cos (Real.cos y)) -
        ((A / m) * approxSecond (m * u + q) - (A / m) * approxSecond (m * l + q)) =
      (A / m) *
        ((∫ y in (m * l + q)..(m * u + q), Real.cos (Real.cos y)) -
          approxSecond (m * u + q) + approxSecond (m * l + q)) := by ring
  rw [hfac, abs_mul, abs_div]

/-- Uniform error bound for $\frac{A}{m} C_2(m x + q)$ ($m \neq 0$):
$\left|\int_l^u A \cos(\cos(m x + q))\,\mathrm{d}x -
\left(\frac{A}{m} C_2(m u + q) - \frac{A}{m} C_2(m l + q)\right)\right| \le
\frac{|A|}{|m|} \cdot 2 \cdot 10^{-2}$. -/
theorem abs_integral_affineCosCos_sub_approxSecondAffine_le {m : ℝ} (hm : m ≠ 0) (A q l u : ℝ) :
    |(∫ x in l..u, affineCosCos A m q x) -
        (approxSecondAffine A m q u - approxSecondAffine A m q l)| ≤
      (|A| / |m|) * ((2 : ℝ) / 100) := by
  rw [abs_integral_affineCosCos_sub_approxSecondAffine_eq hm]
  exact mul_le_mul_of_nonneg_left (approxSecondError_lt _ _).le (by positivity)

end Papers.arxiv_2401_08080
