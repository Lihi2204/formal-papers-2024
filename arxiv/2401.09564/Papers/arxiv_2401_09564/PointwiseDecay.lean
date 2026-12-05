module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Alonso-Orán, Rafael
   Granero-Belinchón, "Well-posedness and decay for a nonlinear propagation wave model in
   atmospheric flows", arXiv:2401.09564, https://arxiv.org/abs/2401.09564. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_09564.Defs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.Compact

/-!
# Mean-Zero Conservation and Pointwise $L^\infty$ Decay

This module formalizes the conservation of the zero-mean property and the pointwise maximum
principle ($L^\infty(\Omega)$ decay) in Section 2 of Diego Alonso-Orán and Rafael
Granero-Belinchón, *Well-posedness and decay for a nonlinear propagation wave model in atmospheric
flows*, `arXiv:2401.09564v1` (`main.tex`:197–201 and 221–293).

## Main declarations

* `Papers.«arxiv-2401.09564».integral_deriv_eq_zero_of_periodic`,
  `Papers.«arxiv-2401.09564».integral_mul_deriv_eq_zero_of_periodic`: 1D periodicity identities
  $\int_0^{2\pi} g'(x) \, dx = 0$ and $\int_0^{2\pi} g(x) g'(x) \, dx = 0$.
* `Papers.«arxiv-2401.09564».channelIntegral_partX_eq_zero`,
  `Papers.«arxiv-2401.09564».channelIntegral_mul_partX_eq_zero`,
  `Papers.«arxiv-2401.09564».channelIntegral_nonlocalT_eq_zero`,
  `Papers.«arxiv-2401.09564».channelIntegral_nonlocalT_mul_partY_eq_neg`,
  `Papers.«arxiv-2401.09564».channelIntegral_laplacian2D_eq_zero`: spatial integral cancellation
  identities on $\Omega$.
* `Papers.«arxiv-2401.09564».mean_zero_evolution_ode`,
  `Papers.«arxiv-2401.09564».hasZeroMean_conserved`: mean-zero evolution equation
  `\label{mean:zero:eq}` and conservation `\label{mean:zero:evol}`.
* `Papers.«arxiv-2401.09564».spatialMax`, `Papers.«arxiv-2401.09564».spatialMin`: spatial extrema
  $M(t) = \max_{z \in \overline{\Omega}} u(t, z)$ and
  $m(t) = \min_{z \in \overline{\Omega}} u(t, z)$.
* `Papers.«arxiv-2401.09564».abs_spatialMax_sub_le`,
  `Papers.«arxiv-2401.09564».abs_spatialMin_sub_le`: Lipschitz continuity of $M(t)$ and $m(t)$.
* `Papers.«arxiv-2401.09564».deriv_spatialMax_eq_partT`,
  `Papers.«arxiv-2401.09564».deriv_spatialMin_eq_partT`: envelope derivative formula
  $M'(t) = \partial_t u(t, \overline{z}_t)$ (`\label{adg19}`) and
  $m'(t) = \partial_t u(t, \underline{z}_t)$.
* `Papers.«arxiv-2401.09564».deriv_spatialMax_nonpos_of_pde`,
  `Papers.«arxiv-2401.09564».deriv_spatialMin_nonneg_of_pde`,
  `Papers.«arxiv-2401.09564».spatialMax_le_init`,
  `Papers.«arxiv-2401.09564».init_le_spatialMin`,
  `Papers.«arxiv-2401.09564».linfNorm_decay_le_init`: monotonicity of $M(t), m(t)$
  (`\label{est:max1}`, `\label{est:min1}`) and $L^\infty(\Omega)$ decay
  $\|u(t)\|_{L^\infty(\Omega)} \le \|u_0\|_{L^\infty(\Omega)}$ (`\label{decrease:Linf}`,
  `\label{thm1}`).
* `Papers.«arxiv-2401.09564».isXPeriodic_partX`,
  `Papers.«arxiv-2401.09564».isXPeriodic_partY`: horizontal $2\pi$-periodicity of $\partial_x f$
  and $\partial_y f$.
* `Papers.«arxiv-2401.09564».deriv_deriv_nonpos_of_isLocalMax`,
  `Papers.«arxiv-2401.09564».deriv_deriv_nonneg_of_isLocalMin`,
  `Papers.«arxiv-2401.09564».laplacian2D_nonpos_of_isMax_strip`,
  `Papers.«arxiv-2401.09564».laplacian2D_nonneg_of_isMin_strip`: second-derivative and 2D Laplacian
  signs at local extrema on the horizontal strip $\mathbb{R} \times [0, 1]$.
* `Papers.«arxiv-2401.09564».continuous_uncurry_of_isAtmosphericWaveSolution`,
  `Papers.«arxiv-2401.09564».spatialMax_le_init_of_beta_zero`,
  `Papers.«arxiv-2401.09564».init_le_spatialMin_of_beta_zero`,
  `Papers.«arxiv-2401.09564».linfNorm_le_init_of_beta_zero`: unconditional $\beta = 0$ maximum
  and minimum principles and $L^\infty(\Omega)$ contraction directly from
  `IsAtmosphericWaveSolution`.
-/

public section

namespace Papers.arxiv_2401_09564

open MeasureTheory Set Real intervalIntegral Topology

/-! ### 1D and 2D Integration-by-Parts & Periodicity Identities (`main.tex`:223–237) -/

/-- If $g : \mathbb{R} \to \mathbb{R}$ is differentiable on $[0, 2\pi]$ with integrable derivative
and satisfies $g(2\pi) = g(0)$, then $\int_0^{2\pi} g'(x) \, dx = 0$. -/
theorem integral_deriv_eq_zero_of_periodic {g : ℝ → ℝ}
    (hdiff : ∀ x ∈ uIcc (0 : ℝ) (2 * π), DifferentiableAt ℝ g x)
    (hint : IntervalIntegrable (deriv g) volume 0 (2 * π))
    (hper : g (2 * π) = g 0) :
    ∫ x in (0 : ℝ)..(2 * π), deriv g x = 0 := by
  rw [intervalIntegral.integral_deriv_eq_sub hdiff hint, hper, sub_self]

/-- If $g : \mathbb{R} \to \mathbb{R}$ has derivative $g'$ on $[0, 2\pi]$ with $g(2\pi) = g(0)$,
then $\int_0^{2\pi} g'(x) \, dx = 0$. -/
private theorem integral_eq_zero_of_hasDerivAt_periodic {g g' : ℝ → ℝ}
    (hderiv : ∀ x ∈ uIcc (0 : ℝ) (2 * π), HasDerivAt g (g' x) x)
    (hint : IntervalIntegrable g' volume 0 (2 * π))
    (hper : g (2 * π) = g 0) :
    ∫ x in (0 : ℝ)..(2 * π), g' x = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, hper, sub_self]

/-- If $g : \mathbb{R} \to \mathbb{R}$ is differentiable on $[0, 2\pi]$ with $g(2\pi) = g(0)$ and
$x \mapsto g(x) g'(x)$ is integrable on $[0, 2\pi]$, then
$\int_0^{2\pi} g(x) g'(x) \, dx = 0$. -/
theorem integral_mul_deriv_eq_zero_of_periodic {g : ℝ → ℝ}
    (hdiff : ∀ x ∈ uIcc (0 : ℝ) (2 * π), DifferentiableAt ℝ g x)
    (hint : IntervalIntegrable (fun x ↦ g x * deriv g x) volume 0 (2 * π))
    (hper : g (2 * π) = g 0) :
    ∫ x in (0 : ℝ)..(2 * π), g x * deriv g x = 0 := by
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) (2 * π),
      HasDerivAt (fun s ↦ (1 / 2 : ℝ) * g s ^ 2) (g x * deriv g x) x := by
    intro x hx
    have hg : HasDerivAt g (deriv g x) x := (hdiff x hx).hasDerivAt
    have hsq : HasDerivAt (fun s ↦ g s ^ 2) (2 * g x ^ (2 - 1) * deriv g x) x :=
      hg.pow 2
    have hmul : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * g s ^ 2)
        ((1 / 2 : ℝ) * (2 * g x ^ (2 - 1) * deriv g x)) x :=
      hsq.const_mul (1 / 2 : ℝ)
    convert hmul using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, hper, sub_self]

/-- On each horizontal slice $y \in \mathbb{R}$, a horizontally $2\pi$-periodic function $u$
satisfies $\int_0^{2\pi} \partial_x u(x, y) \, dx = 0$. -/
theorem horizontal_integral_partX_eq_zero {u : ℝ × ℝ → ℝ} (hper : IsXPeriodic u) (y : ℝ)
    (hdiff : ∀ x ∈ uIcc (0 : ℝ) (2 * π), DifferentiableAt ℝ (fun x ↦ u (x, y)) x)
    (hint : IntervalIntegrable (fun x ↦ partX u (x, y)) volume 0 (2 * π)) :
    ∫ x in (0 : ℝ)..(2 * π), partX u (x, y) = 0 := by
  simp_rw [partX_def] at hint ⊢
  exact integral_deriv_eq_zero_of_periodic hdiff hint (hper.eval_two_pi y)

/-- On each horizontal slice $y \in \mathbb{R}$, a horizontally $2\pi$-periodic function $u$
satisfies $\int_0^{2\pi} u(x, y) \partial_x u(x, y) \, dx = 0$. -/
theorem horizontal_integral_mul_partX_eq_zero {u : ℝ × ℝ → ℝ} (hper : IsXPeriodic u) (y : ℝ)
    (hdiff : ∀ x ∈ uIcc (0 : ℝ) (2 * π), DifferentiableAt ℝ (fun x ↦ u (x, y)) x)
    (hint : IntervalIntegrable (fun x ↦ u (x, y) * partX u (x, y)) volume 0 (2 * π)) :
    ∫ x in (0 : ℝ)..(2 * π), u (x, y) * partX u (x, y) = 0 := by
  simp_rw [partX_def] at hint ⊢
  exact integral_mul_deriv_eq_zero_of_periodic hdiff hint (hper.eval_two_pi y)

/-- If $u$ is $2\pi$-periodic in $x$ and differentiation commutes with the vertical integral
$\int_0^1 u(x, y) \, dy$, then $\int_\Omega \partial_x u(z) \, dz = 0$. -/
theorem channelIntegral_partX_eq_zero {u : ℝ × ℝ → ℝ} (hper : IsXPeriodic u)
    (hderiv : ∀ x ∈ uIcc (0 : ℝ) (2 * π),
      HasDerivAt (fun s ↦ ∫ y in (0 : ℝ)..1, u (s, y))
        (∫ y in (0 : ℝ)..1, partX u (x, y)) x)
    (hint : IntervalIntegrable (fun x ↦ ∫ y in (0 : ℝ)..1, partX u (x, y)) volume 0 (2 * π)) :
    channelIntegral (partX u) = 0 := by
  rw [channelIntegral_def]
  refine integral_eq_zero_of_hasDerivAt_periodic hderiv hint ?_
  congr 1
  ext y
  exact hper.eval_two_pi y

/-- First term cancellation on the right-hand side of `\label{mean:zero:eq}` (`main.tex`:226–228):
if $u$ is $2\pi$-periodic in $x$, then $\int_\Omega u(z) \partial_x u(z) \, dz = 0$. -/
theorem channelIntegral_mul_partX_eq_zero {u : ℝ × ℝ → ℝ} (hper : IsXPeriodic u)
    (hderiv : ∀ x ∈ uIcc (0 : ℝ) (2 * π),
      HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ∫ y in (0 : ℝ)..1, u (s, y) ^ 2)
        (∫ y in (0 : ℝ)..1, u (x, y) * partX u (x, y)) x)
    (hint : IntervalIntegrable (fun x ↦ ∫ y in (0 : ℝ)..1, u (x, y) * partX u (x, y))
      volume 0 (2 * π)) :
    channelIntegral (fun z ↦ u z * partX u z) = 0 := by
  rw [channelIntegral_def]
  refine integral_eq_zero_of_hasDerivAt_periodic hderiv hint ?_
  congr 2
  ext y
  rw [hper.eval_two_pi y]

/-- Commuted-product variant of `channelIntegral_mul_partX_eq_zero`:
$\int_\Omega \partial_x u(z) u(z) \, dz = 0$ (`main.tex`:229). -/
theorem channelIntegral_partX_mul_eq_zero {u : ℝ × ℝ → ℝ} (hper : IsXPeriodic u)
    (hderiv : ∀ x ∈ uIcc (0 : ℝ) (2 * π),
      HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ∫ y in (0 : ℝ)..1, u (s, y) ^ 2)
        (∫ y in (0 : ℝ)..1, u (x, y) * partX u (x, y)) x)
    (hint : IntervalIntegrable (fun x ↦ ∫ y in (0 : ℝ)..1, u (x, y) * partX u (x, y))
      volume 0 (2 * π)) :
    channelIntegral (fun z ↦ partX u z * u z) = 0 := by
  have hcomm : (fun z ↦ partX u z * u z) = (fun z ↦ u z * partX u z) := by
    ext z
    ring
  rw [hcomm]
  exact channelIntegral_mul_partX_eq_zero hper hderiv hint

/-- Fifth term cancellation on the right-hand side of `\label{mean:zero:eq}` (`main.tex`:231):
if $u$ is $2\pi$-periodic in $x$, then $\int_\Omega Tu(z) \, dz = 0$. -/
theorem channelIntegral_nonlocalT_eq_zero {u : ℝ × ℝ → ℝ} (hper : IsXPeriodic u)
    (hderiv : ∀ x ∈ uIcc (0 : ℝ) (2 * π),
      HasDerivAt (fun s ↦ ∫ y in (0 : ℝ)..1, ∫ ξ in (0 : ℝ)..y, u (s, ξ))
        (∫ y in (0 : ℝ)..1, nonlocalT u (x, y)) x)
    (hint : IntervalIntegrable (fun x ↦ ∫ y in (0 : ℝ)..1, nonlocalT u (x, y))
      volume 0 (2 * π)) :
    channelIntegral (nonlocalT u) = 0 := by
  rw [channelIntegral_def]
  refine integral_eq_zero_of_hasDerivAt_periodic hderiv hint ?_
  congr 1
  ext y
  congr 1
  ext ξ
  exact hper.eval_two_pi ξ

/-- Scalar multiple $\beta \int_\Omega Tu(z) \, dz = 0$ (`main.tex`:231). -/
theorem beta_mul_channelIntegral_nonlocalT_eq_zero (β : ℝ) {u : ℝ × ℝ → ℝ} (hper : IsXPeriodic u)
    (hderiv : ∀ x ∈ uIcc (0 : ℝ) (2 * π),
      HasDerivAt (fun s ↦ ∫ y in (0 : ℝ)..1, ∫ ξ in (0 : ℝ)..y, u (s, ξ))
        (∫ y in (0 : ℝ)..1, nonlocalT u (x, y)) x)
    (hint : IntervalIntegrable (fun x ↦ ∫ y in (0 : ℝ)..1, nonlocalT u (x, y))
      volume 0 (2 * π)) :
    β * channelIntegral (nonlocalT u) = 0 := by
  rw [channelIntegral_nonlocalT_eq_zero hper hderiv hint, mul_zero]

/-- Vertical integration by parts on $[0, 1]$ for $Tu \cdot \partial_y u$ using the Dirichlet
boundary condition $u(x, 0) = u(x, 1) = 0$ and $\partial_y (Tu) = \partial_x u$
(`main.tex`:228–229):
$\int_0^1 Tu(x, y) \partial_y u(x, y) \, dy = -\int_0^1 \partial_x u(x, y) u(x, y) \, dy$. -/
theorem vertical_integral_nonlocalT_mul_partY_eq_neg {u : ℝ × ℝ → ℝ}
    (hbc : HasChannelDirichletBC u) (x : ℝ)
    (hcont_ux : Continuous fun ξ ↦ partX u (x, ξ))
    (hdiff_uy : ∀ y ∈ uIcc (0 : ℝ) 1, DifferentiableAt ℝ (fun y ↦ u (x, y)) y)
    (hint1 : IntervalIntegrable (fun y ↦ nonlocalT u (x, y) * partY u (x, y)) volume 0 1)
    (hint2 : IntervalIntegrable (fun y ↦ partX u (x, y) * u (x, y)) volume 0 1) :
    (∫ y in (0 : ℝ)..1, nonlocalT u (x, y) * partY u (x, y)) =
      -(∫ y in (0 : ℝ)..1, partX u (x, y) * u (x, y)) := by
  have hprod : ∀ y ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ nonlocalT u (x, s) * u (x, s))
        (partX u (x, y) * u (x, y) + nonlocalT u (x, y) * partY u (x, y)) y := by
    intro y hy
    have hT : HasDerivAt (fun s ↦ nonlocalT u (x, s)) (partX u (x, y)) y := by
      simp_rw [nonlocalT_def]
      exact intervalIntegral.integral_hasDerivAt_right
        (hcont_ux.intervalIntegrable 0 y)
        (hcont_ux.stronglyMeasurableAtFilter volume (𝓝 y))
        hcont_ux.continuousAt
    have hu : HasDerivAt (fun s ↦ u (x, s)) (partY u (x, y)) y := by
      rw [partY_def]
      exact (hdiff_uy y hy).hasDerivAt
    exact hT.mul hu
  have hsum_zero :
      (∫ y in (0 : ℝ)..1,
        (partX u (x, y) * u (x, y) + nonlocalT u (x, y) * partY u (x, y))) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprod (hint2.add hint1)]
    rw [hbc.eval_one x, hbc.eval_zero x, mul_zero, mul_zero, sub_self]
  rw [intervalIntegral.integral_add hint2 hint1] at hsum_zero
  linarith

/-- Two-dimensional integration by parts for the nonlocal convective term (`main.tex`:229):
$\int_\Omega Tu(z) \partial_y u(z) \, dz = -\int_\Omega \partial_x u(z) u(z) \, dz$. -/
theorem channelIntegral_nonlocalT_mul_partY_eq_neg {u : ℝ × ℝ → ℝ}
    (hbc : HasChannelDirichletBC u)
    (hcont_ux : ∀ x : ℝ, Continuous fun ξ ↦ partX u (x, ξ))
    (hdiff_uy : ∀ x : ℝ, ∀ y ∈ uIcc (0 : ℝ) 1, DifferentiableAt ℝ (fun y ↦ u (x, y)) y)
    (hint1 : ∀ x : ℝ,
      IntervalIntegrable (fun y ↦ nonlocalT u (x, y) * partY u (x, y)) volume 0 1)
    (hint2 : ∀ x : ℝ,
      IntervalIntegrable (fun y ↦ partX u (x, y) * u (x, y)) volume 0 1) :
    channelIntegral (fun z ↦ nonlocalT u z * partY u z) =
      -channelIntegral (fun z ↦ partX u z * u z) := by
  rw [channelIntegral_def, channelIntegral_def, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  exact vertical_integral_nonlocalT_mul_partY_eq_neg hbc x (hcont_ux x) (hdiff_uy x)
    (hint1 x) (hint2 x)

/-- Second term cancellation on the right-hand side of `\label{mean:zero:eq}` (`main.tex`:229):
$\int_\Omega Tu(z) \partial_y u(z) \, dz = 0$. -/
theorem channelIntegral_nonlocalT_mul_partY_eq_zero {u : ℝ × ℝ → ℝ}
    (hper : IsXPeriodic u) (hbc : HasChannelDirichletBC u)
    (hcont_ux : ∀ x : ℝ, Continuous fun ξ ↦ partX u (x, ξ))
    (hdiff_uy : ∀ x : ℝ, ∀ y ∈ uIcc (0 : ℝ) 1, DifferentiableAt ℝ (fun y ↦ u (x, y)) y)
    (hint1 : ∀ x : ℝ,
      IntervalIntegrable (fun y ↦ nonlocalT u (x, y) * partY u (x, y)) volume 0 1)
    (hint2 : ∀ x : ℝ,
      IntervalIntegrable (fun y ↦ partX u (x, y) * u (x, y)) volume 0 1)
    (hderiv : ∀ x ∈ uIcc (0 : ℝ) (2 * π),
      HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ∫ y in (0 : ℝ)..1, u (s, y) ^ 2)
        (∫ y in (0 : ℝ)..1, u (x, y) * partX u (x, y)) x)
    (hint_x : IntervalIntegrable (fun x ↦ ∫ y in (0 : ℝ)..1, u (x, y) * partX u (x, y))
      volume 0 (2 * π)) :
    channelIntegral (fun z ↦ nonlocalT u z * partY u z) = 0 := by
  rw [channelIntegral_nonlocalT_mul_partY_eq_neg hbc hcont_ux hdiff_uy hint1 hint2,
    channelIntegral_partX_mul_eq_zero hper hderiv hint_x, neg_zero]

/-- Third term cancellation on the right-hand side of `\label{mean:zero:eq}` (`main.tex`:228):
if $\int_\Omega \partial_{xx} u(z) \, dz = 0$ (by horizontal periodicity) and the net vertical
boundary flux $\int_0^{2\pi} (\partial_y u(x, 1) - \partial_y u(x, 0)) \, dx = 0$, then
$\int_\Omega \Delta u(z) \, dz = 0$. -/
theorem channelIntegral_laplacian2D_eq_zero {u : ℝ × ℝ → ℝ}
    (hxx : channelIntegral (partXX u) = 0)
    (hdiff_yy : ∀ x : ℝ, ∀ y ∈ uIcc (0 : ℝ) 1, DifferentiableAt ℝ (fun y ↦ partY u (x, y)) y)
    (hint_xx : ∀ x : ℝ, IntervalIntegrable (fun y ↦ partXX u (x, y)) volume 0 1)
    (hint_yy : ∀ x : ℝ, IntervalIntegrable (fun y ↦ partYY u (x, y)) volume 0 1)
    (hint_x_xx : IntervalIntegrable (fun x ↦ ∫ y in (0 : ℝ)..1, partXX u (x, y))
      volume 0 (2 * π))
    (hint_x_yy : IntervalIntegrable (fun x ↦ ∫ y in (0 : ℝ)..1, partYY u (x, y))
      volume 0 (2 * π))
    (hflux : (∫ x in (0 : ℝ)..(2 * π), (partY u (x, 1) - partY u (x, 0))) = 0) :
    channelIntegral (laplacian2D u) = 0 := by
  have hyy_slice : ∀ x : ℝ,
      (∫ y in (0 : ℝ)..1, partYY u (x, y)) = partY u (x, 1) - partY u (x, 0) := by
    intro x
    have hint_yy_x := hint_yy x
    simp_rw [partYY_def, partY_def (partY u)] at hint_yy_x ⊢
    exact intervalIntegral.integral_deriv_eq_sub (hdiff_yy x) hint_yy_x
  have hsplit : channelIntegral (laplacian2D u) =
      channelIntegral (partXX u) + channelIntegral (partYY u) := by
    rw [channelIntegral_def, channelIntegral_def, channelIntegral_def,
      ← intervalIntegral.integral_add hint_x_xx hint_x_yy]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp_rw [laplacian2D_def]
    exact intervalIntegral.integral_add (hint_xx x) (hint_yy x)
  have hyy : channelIntegral (partYY u) = 0 := by
    rw [channelIntegral_def]
    have hcongr : (∫ x in (0 : ℝ)..(2 * π), ∫ y in (0 : ℝ)..1, partYY u (x, y)) =
        ∫ x in (0 : ℝ)..(2 * π), (partY u (x, 1) - partY u (x, 0)) :=
      intervalIntegral.integral_congr fun x _ ↦ hyy_slice x
    rw [hcongr, hflux]
  rw [hsplit, hxx, hyy, add_zero]

/-- Mean-zero evolution equation `\label{mean:zero:eq}` (`main.tex`:226, 233): when the four
nonlinear, nonlocal, and diffusive spatial integrals vanish, the spatial mean
$I(t) = \int_\Omega u(t, z) \, dz$ satisfies $I'(t) = \alpha I(t)$. -/
theorem mean_zero_evolution_ode (μ α β : ℝ) (u : ℝ → ℝ × ℝ → ℝ) (t : ℝ)
    (hbalance : deriv (fun s ↦ channelIntegral (u s)) t =
      -channelIntegral (fun z ↦ u t z * partX (u t) z) +
        channelIntegral (fun z ↦ nonlocalT (u t) z * partY (u t) z) +
        μ * channelIntegral (laplacian2D (u t)) +
        α * channelIntegral (u t) -
        β * channelIntegral (nonlocalT (u t)))
    (h1 : channelIntegral (fun z ↦ u t z * partX (u t) z) = 0)
    (h2 : channelIntegral (fun z ↦ nonlocalT (u t) z * partY (u t) z) = 0)
    (h3 : channelIntegral (laplacian2D (u t)) = 0)
    (h5 : channelIntegral (nonlocalT (u t)) = 0) :
    deriv (fun s ↦ channelIntegral (u s)) t = α * channelIntegral (u t) := by
  rw [hbalance, h1, h2, h3, h5]
  ring

/-- Conservation of the zero-mean property (`\label{mean:zero:evol}`, `main.tex`:233–236):
if $I(s) = \int_\Omega u(s, z) \, dz$ satisfies $I'(s) = \alpha I(s)$ on $[0, t]$ and
$u(0, \cdot)$ has zero spatial mean, then $u(t, \cdot)$ has zero spatial mean. -/
theorem hasZeroMean_conserved (α : ℝ) {u : ℝ → ℝ × ℝ → ℝ} {t : ℝ}
    (h0 : HasZeroMean (u 0))
    (hode : ∀ s ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun τ ↦ channelIntegral (u τ)) (α * channelIntegral (u s)) s) :
    HasZeroMean (u t) := by
  rw [hasZeroMean_iff] at h0 ⊢
  let F : ℝ → ℝ := fun τ ↦ channelIntegral (u τ) * Real.exp (-α * τ)
  have hF_deriv : ∀ s ∈ uIcc (0 : ℝ) t, HasDerivAt F 0 s := by
    intro s hs
    have hI := hode s hs
    have hexp : HasDerivAt (fun τ ↦ Real.exp (-α * τ))
        (Real.exp (-α * s) * (-α)) s := by
      have hlin : HasDerivAt (fun τ ↦ -α * τ) (-α) s := by
        simpa using (hasDerivAt_id s).const_mul (-α)
      exact hlin.exp
    have hmul := hI.mul hexp
    convert hmul using 1
    ring
  have hFTC : (∫ s in (0 : ℝ)..t, (0 : ℝ)) = F t - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hFTC
  have hFt : F t = F 0 := by linarith
  have hF0 : F 0 = 0 := by
    dsimp [F]
    rw [h0, zero_mul]
  rw [hF0] at hFt
  dsimp [F] at hFt
  exact (mul_eq_zero.mp hFt).resolve_right (Real.exp_ne_zero (-α * t))

/-! ### Pointwise Spatial Extrema $M(t), m(t)$ and Envelope Identities (`main.tex`:238–293) -/

/-- The spatial maximum $M(t) = \sup_{z \in \overline{\Omega}} u(t, z)$ (equation (9),
`main.tex`:240). -/
noncomputable def spatialMax (u : ℝ → ℝ × ℝ → ℝ) (t : ℝ) : ℝ :=
  sSup (u t '' closedChannelDomain)

theorem spatialMax_def (u : ℝ → ℝ × ℝ → ℝ) (t : ℝ) :
    spatialMax u t = sSup (u t '' closedChannelDomain) := by
  rfl

/-- The spatial minimum $m(t) = \inf_{z \in \overline{\Omega}} u(t, z)$ (equation (10),
`main.tex`:241). -/
noncomputable def spatialMin (u : ℝ → ℝ × ℝ → ℝ) (t : ℝ) : ℝ :=
  sInf (u t '' closedChannelDomain)

theorem spatialMin_def (u : ℝ → ℝ × ℝ → ℝ) (t : ℝ) :
    spatialMin u t = sInf (u t '' closedChannelDomain) := by
  rfl

/-- Every point $z \in \overline{\Omega}$ satisfies $u(t, z) \le M(t)$ when $u(t, \cdot)$ is
continuous on $\overline{\Omega}$. -/
theorem le_spatialMax {u : ℝ → ℝ × ℝ → ℝ} (t : ℝ) {z : ℝ × ℝ}
    (hz : z ∈ closedChannelDomain) (hcont : ContinuousOn (u t) closedChannelDomain) :
    u t z ≤ spatialMax u t := by
  rw [spatialMax_def]
  exact le_csSup (isCompact_closedChannelDomain.image_of_continuousOn hcont).bddAbove
    ⟨z, hz, rfl⟩

/-- Every point $z \in \overline{\Omega}$ satisfies $m(t) \le u(t, z)$ when $u(t, \cdot)$ is
continuous on $\overline{\Omega}$. -/
theorem spatialMin_le {u : ℝ → ℝ × ℝ → ℝ} (t : ℝ) {z : ℝ × ℝ}
    (hz : z ∈ closedChannelDomain) (hcont : ContinuousOn (u t) closedChannelDomain) :
    spatialMin u t ≤ u t z := by
  rw [spatialMin_def]
  exact csInf_le (isCompact_closedChannelDomain.image_of_continuousOn hcont).bddBelow
    ⟨z, hz, rfl⟩

/-- By compactness of $\overline{\Omega}$, a continuous profile $u(t, \cdot)$ attains its maximum
$M(t) = u(t, \overline{z}_t)$ at some point $\overline{z}_t \in \overline{\Omega}$
(`main.tex`:240). -/
theorem exists_attains_spatialMax {u : ℝ → ℝ × ℝ → ℝ} (t : ℝ)
    (hcont : ContinuousOn (u t) closedChannelDomain) :
    ∃ z ∈ closedChannelDomain, u t z = spatialMax u t := by
  rw [spatialMax_def]
  exact (isCompact_closedChannelDomain.image_of_continuousOn hcont).sSup_mem
    (closedChannelDomain_nonempty.image (u t))

/-- By compactness of $\overline{\Omega}$, a continuous profile $u(t, \cdot)$ attains its minimum
$m(t) = u(t, \underline{z}_t)$ at some point $\underline{z}_t \in \overline{\Omega}$
(`main.tex`:241). -/
theorem exists_attains_spatialMin {u : ℝ → ℝ × ℝ → ℝ} (t : ℝ)
    (hcont : ContinuousOn (u t) closedChannelDomain) :
    ∃ z ∈ closedChannelDomain, u t z = spatialMin u t := by
  rw [spatialMin_def]
  exact (isCompact_closedChannelDomain.image_of_continuousOn hcont).sInf_mem
    (closedChannelDomain_nonempty.image (u t))

/-- Under the homogeneous Dirichlet boundary condition $u(t, x, 0) = u(t, x, 1) = 0$, the spatial
maximum satisfies $M(t) \ge 0$ (`main.tex`:289). -/
theorem spatialMax_nonneg_of_dirichletBC {u : ℝ → ℝ × ℝ → ℝ} (t : ℝ)
    (hbc : HasChannelDirichletBC (u t)) (hcont : ContinuousOn (u t) closedChannelDomain) :
    0 ≤ spatialMax u t := by
  have h0 : ((0 : ℝ), (0 : ℝ)) ∈ closedChannelDomain := by
    rw [mem_closedChannelDomain_iff]
    exact ⟨⟨le_rfl, by positivity⟩, ⟨le_rfl, zero_le_one⟩⟩
  have hle := le_spatialMax t h0 hcont
  rw [hbc.eval_zero 0] at hle
  exact hle

/-- Under the homogeneous Dirichlet boundary condition $u(t, x, 0) = u(t, x, 1) = 0$, the spatial
minimum satisfies $m(t) \le 0$ (`main.tex`:289). -/
theorem spatialMin_nonpos_of_dirichletBC {u : ℝ → ℝ × ℝ → ℝ} (t : ℝ)
    (hbc : HasChannelDirichletBC (u t)) (hcont : ContinuousOn (u t) closedChannelDomain) :
    spatialMin u t ≤ 0 := by
  have h0 : ((0 : ℝ), (0 : ℝ)) ∈ closedChannelDomain := by
    rw [mem_closedChannelDomain_iff]
    exact ⟨⟨le_rfl, by positivity⟩, ⟨le_rfl, zero_le_one⟩⟩
  have hle := spatialMin_le t h0 hcont
  rw [hbc.eval_zero 0] at hle
  exact hle

/-- Lipschitz estimate for the spatial maximum $M(t)$ (`main.tex`:244–255): if
$|u(t, z) - u(s, z)| \le K |t - s|$ for all $z \in \overline{\Omega}$, then
$|M(t) - M(s)| \le K |t - s|$. -/
theorem abs_spatialMax_sub_le {u : ℝ → ℝ × ℝ → ℝ} {t s K : ℝ}
    (hcont_t : ContinuousOn (u t) closedChannelDomain)
    (hcont_s : ContinuousOn (u s) closedChannelDomain)
    (hlip : ∀ z ∈ closedChannelDomain, |u t z - u s z| ≤ K * |t - s|) :
    |spatialMax u t - spatialMax u s| ≤ K * |t - s| := by
  obtain ⟨zt, hzt, hMt⟩ := exists_attains_spatialMax t hcont_t
  obtain ⟨zs, hzs, hMs⟩ := exists_attains_spatialMax s hcont_s
  have h1 : spatialMax u t - spatialMax u s ≤ K * |t - s| := by
    have h_le_Ms : u s zt ≤ spatialMax u s := le_spatialMax s hzt hcont_s
    have h_diff : spatialMax u t - spatialMax u s ≤ u t zt - u s zt := by linarith
    exact le_trans h_diff (le_trans (le_abs_self _) (hlip zt hzt))
  have h2 : spatialMax u s - spatialMax u t ≤ K * |t - s| := by
    have h_le_Mt : u t zs ≤ spatialMax u t := le_spatialMax t hzs hcont_t
    have h_diff : spatialMax u s - spatialMax u t ≤ u s zs - u t zs := by linarith
    have habs : u s zs - u t zs ≤ |u t zs - u s zs| := by
      rw [abs_sub_comm]
      exact le_abs_self _
    exact le_trans h_diff (le_trans habs (hlip zs hzs))
  exact abs_sub_le_iff.mpr ⟨h1, h2⟩

/-- Lipschitz estimate for the spatial minimum $m(t)$ (`main.tex`:258): if
$|u(t, z) - u(s, z)| \le K |t - s|$ for all $z \in \overline{\Omega}$, then
$|m(t) - m(s)| \le K |t - s|$. -/
theorem abs_spatialMin_sub_le {u : ℝ → ℝ × ℝ → ℝ} {t s K : ℝ}
    (hcont_t : ContinuousOn (u t) closedChannelDomain)
    (hcont_s : ContinuousOn (u s) closedChannelDomain)
    (hlip : ∀ z ∈ closedChannelDomain, |u t z - u s z| ≤ K * |t - s|) :
    |spatialMin u t - spatialMin u s| ≤ K * |t - s| := by
  obtain ⟨zt, hzt, hmt⟩ := exists_attains_spatialMin t hcont_t
  obtain ⟨zs, hzs, hms⟩ := exists_attains_spatialMin s hcont_s
  have h1 : spatialMin u t - spatialMin u s ≤ K * |t - s| := by
    have h_mt_le : spatialMin u t ≤ u t zs := spatialMin_le t hzs hcont_t
    have h_diff : spatialMin u t - spatialMin u s ≤ u t zs - u s zs := by linarith
    exact le_trans h_diff (le_trans (le_abs_self _) (hlip zs hzs))
  have h2 : spatialMin u s - spatialMin u t ≤ K * |t - s| := by
    have h_ms_le : spatialMin u s ≤ u s zt := spatialMin_le s hzt hcont_s
    have h_diff : spatialMin u s - spatialMin u t ≤ u s zt - u t zt := by linarith
    have habs : u s zt - u t zt ≤ |u t zt - u s zt| := by
      rw [abs_sub_comm]
      exact le_abs_self _
    exact le_trans h_diff (le_trans habs (hlip zt hzt))
  exact abs_sub_le_iff.mpr ⟨h1, h2⟩

/-- Envelope derivative identity for the spatial maximum (`\label{adg19}`, `main.tex`:261–272):
if $M(t) = u(t, \overline{z}_t)$ with $\overline{z}_t \in \overline{\Omega}$ and $M$ and
$s \mapsto u(s, \overline{z}_t)$ are differentiable at $t$, then
$M'(t) = \partial_t u(t, \overline{z}_t)$. -/
theorem deriv_spatialMax_eq_partT {u : ℝ → ℝ × ℝ → ℝ} {t : ℝ} {zbar : ℝ × ℝ}
    (hzbar : zbar ∈ closedChannelDomain)
    (hatt : u t zbar = spatialMax u t)
    (hcont : ∀ s : ℝ, ContinuousOn (u s) closedChannelDomain)
    (hdiff_M : DifferentiableAt ℝ (spatialMax u) t)
    (hdiff_u : DifferentiableAt ℝ (fun s ↦ u s zbar) t) :
    deriv (spatialMax u) t = partT u t zbar := by
  have hmax : IsLocalMax (fun s ↦ u s zbar - spatialMax u s) t := by
    refine Filter.Eventually.of_forall fun s ↦ ?_
    dsimp
    rw [hatt, sub_self]
    linarith [le_spatialMax s hzbar (hcont s)]
  have hderiv : HasDerivAt (fun s ↦ u s zbar - spatialMax u s)
      (partT u t zbar - deriv (spatialMax u) t) t := by
    rw [partT_def]
    exact hdiff_u.hasDerivAt.sub hdiff_M.hasDerivAt
  have hzero : partT u t zbar - deriv (spatialMax u) t = 0 := by
    rw [← hderiv.deriv]
    exact hmax.deriv_eq_zero
  linarith

/-- Envelope derivative identity for the spatial minimum (`main.tex`:276):
if $m(t) = u(t, \underline{z}_t)$ with $\underline{z}_t \in \overline{\Omega}$ and $m$ and
$s \mapsto u(s, \underline{z}_t)$ are differentiable at $t$, then
$m'(t) = \partial_t u(t, \underline{z}_t)$. -/
theorem deriv_spatialMin_eq_partT {u : ℝ → ℝ × ℝ → ℝ} {t : ℝ} {zunder : ℝ × ℝ}
    (hzunder : zunder ∈ closedChannelDomain)
    (hatt : u t zunder = spatialMin u t)
    (hcont : ∀ s : ℝ, ContinuousOn (u s) closedChannelDomain)
    (hdiff_m : DifferentiableAt ℝ (spatialMin u) t)
    (hdiff_u : DifferentiableAt ℝ (fun s ↦ u s zunder) t) :
    deriv (spatialMin u) t = partT u t zunder := by
  have hmin : IsLocalMin (fun s ↦ u s zunder - spatialMin u s) t := by
    refine Filter.Eventually.of_forall fun s ↦ ?_
    dsimp
    rw [hatt, sub_self]
    linarith [spatialMin_le s hzunder (hcont s)]
  have hderiv : HasDerivAt (fun s ↦ u s zunder - spatialMin u s)
      (partT u t zunder - deriv (spatialMin u) t) t := by
    rw [partT_def]
    exact hdiff_u.hasDerivAt.sub hdiff_m.hasDerivAt
  have hzero : partT u t zunder - deriv (spatialMin u) t = 0 := by
    rw [← hderiv.deriv]
    exact hmin.deriv_eq_zero
  linarith

/-! ### Vanishing Gradient at Interior Extrema and Pointwise Maximum Principle -/

/-- At an interior maximum $\overline{z} \in \Omega$, the horizontal partial derivative vanishes:
$\partial_x f(\overline{z}) = 0$ (`main.tex`:278). -/
theorem partX_eq_zero_of_isMaxOn_channelDomain {f : ℝ × ℝ → ℝ} {zbar : ℝ × ℝ}
    (hzbar : zbar ∈ channelDomain) (hmax : ∀ z ∈ closedChannelDomain, f z ≤ f zbar) :
    partX f zbar = 0 := by
  rw [mem_channelDomain_iff] at hzbar
  have hloc : IsLocalMax (fun x ↦ f (x, zbar.2)) zbar.1 := by
    filter_upwards [Ioo_mem_nhds hzbar.1.1 hzbar.1.2] with x hx
    have hmem : (x, zbar.2) ∈ closedChannelDomain := by
      rw [mem_closedChannelDomain_iff]
      exact ⟨⟨le_of_lt hx.1, le_of_lt hx.2⟩, ⟨le_of_lt hzbar.2.1, le_of_lt hzbar.2.2⟩⟩
    exact hmax (x, zbar.2) hmem
  rw [partX_def]
  exact hloc.deriv_eq_zero

/-- At an interior maximum $\overline{z} \in \Omega$, the vertical partial derivative vanishes:
$\partial_y f(\overline{z}) = 0$ (`main.tex`:278). -/
theorem partY_eq_zero_of_isMaxOn_channelDomain {f : ℝ × ℝ → ℝ} {zbar : ℝ × ℝ}
    (hzbar : zbar ∈ channelDomain) (hmax : ∀ z ∈ closedChannelDomain, f z ≤ f zbar) :
    partY f zbar = 0 := by
  rw [mem_channelDomain_iff] at hzbar
  have hloc : IsLocalMax (fun y ↦ f (zbar.1, y)) zbar.2 := by
    filter_upwards [Ioo_mem_nhds hzbar.2.1 hzbar.2.2] with y hy
    have hmem : (zbar.1, y) ∈ closedChannelDomain := by
      rw [mem_closedChannelDomain_iff]
      exact ⟨⟨le_of_lt hzbar.1.1, le_of_lt hzbar.1.2⟩, ⟨le_of_lt hy.1, le_of_lt hy.2⟩⟩
    exact hmax (zbar.1, y) hmem
  rw [partY_def]
  exact hloc.deriv_eq_zero

/-- At an interior minimum $\underline{z} \in \Omega$, the horizontal partial derivative vanishes:
$\partial_x f(\underline{z}) = 0$. -/
theorem partX_eq_zero_of_isMinOn_channelDomain {f : ℝ × ℝ → ℝ} {zunder : ℝ × ℝ}
    (hzunder : zunder ∈ channelDomain) (hmin : ∀ z ∈ closedChannelDomain, f zunder ≤ f z) :
    partX f zunder = 0 := by
  rw [mem_channelDomain_iff] at hzunder
  have hloc : IsLocalMin (fun x ↦ f (x, zunder.2)) zunder.1 := by
    filter_upwards [Ioo_mem_nhds hzunder.1.1 hzunder.1.2] with x hx
    have hmem : (x, zunder.2) ∈ closedChannelDomain := by
      rw [mem_closedChannelDomain_iff]
      exact ⟨⟨le_of_lt hx.1, le_of_lt hx.2⟩, ⟨le_of_lt hzunder.2.1, le_of_lt hzunder.2.2⟩⟩
    exact hmin (x, zunder.2) hmem
  rw [partX_def]
  exact hloc.deriv_eq_zero

/-- At an interior minimum $\underline{z} \in \Omega$, the vertical partial derivative vanishes:
$\partial_y f(\underline{z}) = 0$. -/
theorem partY_eq_zero_of_isMinOn_channelDomain {f : ℝ × ℝ → ℝ} {zunder : ℝ × ℝ}
    (hzunder : zunder ∈ channelDomain) (hmin : ∀ z ∈ closedChannelDomain, f zunder ≤ f z) :
    partY f zunder = 0 := by
  rw [mem_channelDomain_iff] at hzunder
  have hloc : IsLocalMin (fun y ↦ f (zunder.1, y)) zunder.2 := by
    filter_upwards [Ioo_mem_nhds hzunder.2.1 hzunder.2.2] with y hy
    have hmem : (zunder.1, y) ∈ closedChannelDomain := by
      rw [mem_closedChannelDomain_iff]
      exact ⟨⟨le_of_lt hzunder.1.1, le_of_lt hzunder.1.2⟩, ⟨le_of_lt hy.1, le_of_lt hy.2⟩⟩
    exact hmin (zunder.1, y) hmem
  rw [partY_def]
  exact hloc.deriv_eq_zero

/-- Dissipative sign of $M'(t)$ (`main.tex`:278–279, with $\beta = 0$ per
`README.md#formalization-notes`): at an
interior spatial maximum $\overline{z}_t \in \Omega$ where $M(t) = u(t, \overline{z}_t) \ge 0$ and
$\Delta u(t, \overline{z}_t) \le 0$, the convective terms $u u_x$ and $Tu \, u_y$ vanish and
$M'(t) = \mu \Delta u(t, \overline{z}_t) + \alpha M(t) \le 0$ for $\mu \ge 0$ and $\alpha \le 0$. -/
theorem deriv_spatialMax_nonpos_of_pde {μ α : ℝ} {u₀ : ℝ × ℝ → ℝ} {u : ℝ → ℝ × ℝ → ℝ}
    (hsol : IsAtmosphericWaveSolution μ α 0 u₀ u) (hμ : 0 ≤ μ) (hα : α ≤ 0)
    {t : ℝ} (ht : 0 ≤ t) {zbar : ℝ × ℝ} (hzbar : zbar ∈ channelDomain)
    (hatt : u t zbar = spatialMax u t)
    (hcont : ∀ s : ℝ, ContinuousOn (u s) closedChannelDomain)
    (hdiff_M : DifferentiableAt ℝ (spatialMax u) t)
    (hlap : laplacian2D (u t) zbar ≤ 0) :
    deriv (spatialMax u) t ≤ 0 := by
  have hzbar_closed : zbar ∈ closedChannelDomain :=
    channelDomain_subset_closedChannelDomain hzbar
  have hmax : ∀ z ∈ closedChannelDomain, u t z ≤ u t zbar := by
    intro z hz
    rw [hatt]
    exact le_spatialMax t hz (hcont t)
  have hux : partX (u t) zbar = 0 := partX_eq_zero_of_isMaxOn_channelDomain hzbar hmax
  have huy : partY (u t) zbar = 0 := partY_eq_zero_of_isMaxOn_channelDomain hzbar hmax
  have hpde := hsol.pde t ht zbar hzbar_closed
  rw [hux, huy, mul_zero, mul_zero, zero_mul, add_zero, sub_zero, sub_zero] at hpde
  have hM_nonneg : 0 ≤ spatialMax u t :=
    spatialMax_nonneg_of_dirichletBC t (hsol.dirichletBC t ht) (hcont t)
  rw [deriv_spatialMax_eq_partT hzbar_closed hatt hcont hdiff_M
    (hsol.timeDifferentiable zbar t ht), hpde, hatt]
  have h1 : μ * laplacian2D (u t) zbar ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hμ hlap
  have h2 : α * spatialMax u t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hα hM_nonneg
  linarith

/-- Dissipative sign of $m'(t)$ (`main.tex`:284–286, with $\beta = 0$ per
`README.md#formalization-notes`): at an
interior spatial minimum $\underline{z}_t \in \Omega$ where
$m(t) = u(t, \underline{z}_t) \le 0$ and $\Delta u(t, \underline{z}_t) \ge 0$, the convective
terms $u u_x$ and $Tu \, u_y$ vanish and
$m'(t) = \mu \Delta u(t, \underline{z}_t) + \alpha m(t) \ge 0$ for $\mu \ge 0$ and
$\alpha \le 0$. -/
theorem deriv_spatialMin_nonneg_of_pde {μ α : ℝ} {u₀ : ℝ × ℝ → ℝ} {u : ℝ → ℝ × ℝ → ℝ}
    (hsol : IsAtmosphericWaveSolution μ α 0 u₀ u) (hμ : 0 ≤ μ) (hα : α ≤ 0)
    {t : ℝ} (ht : 0 ≤ t) {zunder : ℝ × ℝ} (hzunder : zunder ∈ channelDomain)
    (hatt : u t zunder = spatialMin u t)
    (hcont : ∀ s : ℝ, ContinuousOn (u s) closedChannelDomain)
    (hdiff_m : DifferentiableAt ℝ (spatialMin u) t)
    (hlap : 0 ≤ laplacian2D (u t) zunder) :
    0 ≤ deriv (spatialMin u) t := by
  have hzunder_closed : zunder ∈ closedChannelDomain :=
    channelDomain_subset_closedChannelDomain hzunder
  have hmin : ∀ z ∈ closedChannelDomain, u t zunder ≤ u t z := by
    intro z hz
    rw [hatt]
    exact spatialMin_le t hz (hcont t)
  have hux : partX (u t) zunder = 0 := partX_eq_zero_of_isMinOn_channelDomain hzunder hmin
  have huy : partY (u t) zunder = 0 := partY_eq_zero_of_isMinOn_channelDomain hzunder hmin
  have hpde := hsol.pde t ht zunder hzunder_closed
  rw [hux, huy, mul_zero, mul_zero, zero_mul, add_zero, sub_zero, sub_zero] at hpde
  have hm_nonpos : spatialMin u t ≤ 0 :=
    spatialMin_nonpos_of_dirichletBC t (hsol.dirichletBC t ht) (hcont t)
  rw [deriv_spatialMin_eq_partT hzunder_closed hatt hcont hdiff_m
    (hsol.timeDifferentiable zunder t ht), hpde, hatt]
  have h1 : 0 ≤ μ * laplacian2D (u t) zunder := mul_nonneg hμ hlap
  have h2 : 0 ≤ α * spatialMin u t := mul_nonneg_of_nonpos_of_nonpos hα hm_nonpos
  linarith

/-- Monotonicity bound $M(t) \le M(0)$ (`\label{est:max1}`, `main.tex`:282) when $M'(s) \le 0$ on
$(0, t)$. -/
theorem spatialMax_le_init {u : ℝ → ℝ × ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hcont : ContinuousOn (spatialMax u) (Icc 0 t))
    (hdiff : DifferentiableOn ℝ (spatialMax u) (Ioo 0 t))
    (hnonpos : ∀ s ∈ Ioo 0 t, deriv (spatialMax u) s ≤ 0) :
    spatialMax u t ≤ spatialMax u 0 := by
  have hant : AntitoneOn (spatialMax u) (Icc 0 t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hcont ?_ ?_
    · simpa [interior_Icc] using hdiff
    · intro s hs
      rw [interior_Icc] at hs
      exact hnonpos s hs
  exact hant (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht

/-- Monotonicity bound $m(0) \le m(t)$ (`\label{est:min1}`, `main.tex`:286) when $m'(s) \ge 0$ on
$(0, t)$. -/
theorem init_le_spatialMin {u : ℝ → ℝ × ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hcont : ContinuousOn (spatialMin u) (Icc 0 t))
    (hdiff : DifferentiableOn ℝ (spatialMin u) (Ioo 0 t))
    (hnonneg : ∀ s ∈ Ioo 0 t, 0 ≤ deriv (spatialMin u) s) :
    spatialMin u 0 ≤ spatialMin u t := by
  have hmono : MonotoneOn (spatialMin u) (Icc 0 t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) hcont ?_ ?_
    · simpa [interior_Icc] using hdiff
    · intro s hs
      rw [interior_Icc] at hs
      exact hnonneg s hs
  exact hmono (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht

/-- Combining $M(t) \le M(0)$ (`\label{est:max1}`) and $m(t) \ge m(0)$ (`\label{est:min1}`) yields
the $L^\infty(\Omega)$ contraction $\|u(t)\|_{L^\infty(\Omega)} \le \|u_0\|_{L^\infty(\Omega)}$
(`\label{decrease:Linf}`, `main.tex`:291, and first claim of `\label{thm1}`, `main.tex`:200). -/
theorem linfNorm_le_of_spatialMax_spatialMin_bounds {u₀ : ℝ × ℝ → ℝ} {u : ℝ → ℝ × ℝ → ℝ}
    {t : ℝ} (hinit : ∀ z : ℝ × ℝ, u 0 z = u₀ z)
    (hcont₀ : ContinuousOn u₀ closedChannelDomain)
    (hcont_t : ContinuousOn (u t) closedChannelDomain)
    (hM : spatialMax u t ≤ spatialMax u 0)
    (hm : spatialMin u 0 ≤ spatialMin u t) :
    linfNorm (u t) ≤ linfNorm u₀ := by
  have hcont_u0 : ContinuousOn (u 0) closedChannelDomain := by
    have heq : u 0 = u₀ := funext hinit
    rw [heq]
    exact hcont₀
  have hbdd₀ : BddAbove ((fun z ↦ |u₀ z|) '' closedChannelDomain) :=
    (isCompact_closedChannelDomain.image_of_continuousOn hcont₀.abs).bddAbove
  have hM0_le : spatialMax u 0 ≤ linfNorm u₀ := by
    rw [spatialMax_def]
    refine csSup_le (closedChannelDomain_nonempty.image (u 0)) ?_
    rintro _ ⟨z, hz, rfl⟩
    rw [hinit z]
    exact le_trans (le_abs_self (u₀ z)) (abs_le_linfNorm hz hbdd₀)
  have hm0_ge : -linfNorm u₀ ≤ spatialMin u 0 := by
    rw [spatialMin_def]
    refine le_csInf (closedChannelDomain_nonempty.image (u 0)) ?_
    rintro _ ⟨z, hz, rfl⟩
    rw [hinit z]
    have habs := abs_le_linfNorm hz hbdd₀
    linarith [neg_abs_le (u₀ z)]
  rw [linfNorm_def]
  refine csSup_le (closedChannelDomain_nonempty.image (fun z ↦ |u t z|)) ?_
  rintro _ ⟨z, hz, rfl⟩
  have h_upper : u t z ≤ linfNorm u₀ :=
    le_trans (le_spatialMax t hz hcont_t) (le_trans hM hM0_le)
  have h_lower : -linfNorm u₀ ≤ u t z :=
    le_trans hm0_ge (le_trans hm (spatialMin_le t hz hcont_t))
  exact abs_le.mpr ⟨h_lower, h_upper⟩

/-- Pointwise $L^\infty(\Omega)$ decay theorem (`\label{decrease:Linf}`, `main.tex`:291, and first
part of `Theorem 1`, `main.tex`:200): when $M'(s) \le 0$ and $m'(s) \ge 0$ on $(0, t)$,
$\|u(t)\|_{L^\infty(\Omega)} \le \|u_0\|_{L^\infty(\Omega)}$. -/
theorem linfNorm_decay_le_init {u₀ : ℝ × ℝ → ℝ} {u : ℝ → ℝ × ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hinit : ∀ z : ℝ × ℝ, u 0 z = u₀ z)
    (hcont₀ : ContinuousOn u₀ closedChannelDomain)
    (hcont_t : ContinuousOn (u t) closedChannelDomain)
    (hcont_M : ContinuousOn (spatialMax u) (Icc 0 t))
    (hdiff_M : DifferentiableOn ℝ (spatialMax u) (Ioo 0 t))
    (hderiv_M : ∀ s ∈ Ioo 0 t, deriv (spatialMax u) s ≤ 0)
    (hcont_m : ContinuousOn (spatialMin u) (Icc 0 t))
    (hdiff_m : DifferentiableOn ℝ (spatialMin u) (Ioo 0 t))
    (hderiv_m : ∀ s ∈ Ioo 0 t, 0 ≤ deriv (spatialMin u) s) :
    linfNorm (u t) ≤ linfNorm u₀ :=
  linfNorm_le_of_spatialMax_spatialMin_bounds hinit hcont₀ hcont_t
    (spatialMax_le_init ht hcont_M hdiff_M hderiv_M)
    (init_le_spatialMin ht hcont_m hdiff_m hderiv_m)

/-! ### Periodicity Propagation and Second-Derivative Signs at Extrema -/

/-- If $f : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ is horizontally $2\pi$-periodic and
horizontally differentiable everywhere, then $\partial_x f$ is horizontally $2\pi$-periodic. -/
theorem isXPeriodic_partX {f : ℝ × ℝ → ℝ} (hf : IsXPeriodic f)
    (hdiff : ∀ y : ℝ, Differentiable ℝ (fun x ↦ f (x, y))) :
    IsXPeriodic (partX f) := by
  rw [isXPeriodic_iff] at hf ⊢
  intro x y
  rw [partX_def, partX_def]
  have hshift : HasDerivAt (fun s ↦ f (s + 2 * π, y))
      (deriv (fun s ↦ f (s, y)) (x + 2 * π)) x := by
    have h1 : HasDerivAt (fun s ↦ f (s, y))
        (deriv (fun s ↦ f (s, y)) (x + 2 * π)) (x + 2 * π) :=
      (hdiff y (x + 2 * π)).hasDerivAt
    have h2 : HasDerivAt (fun s : ℝ ↦ s + 2 * π) 1 x := (hasDerivAt_id x).add_const (2 * π)
    have hcomp := h1.comp x h2
    rw [mul_one] at hcomp
    exact hcomp
  have heq : (fun s ↦ f (s + 2 * π, y)) = (fun s ↦ f (s, y)) := by
    ext s
    exact hf s y
  rw [heq] at hshift
  exact hshift.deriv.symm

/-- If $f : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ is horizontally $2\pi$-periodic, then
$\partial_y f$ is horizontally $2\pi$-periodic. -/
theorem isXPeriodic_partY {f : ℝ × ℝ → ℝ} (hf : IsXPeriodic f) :
    IsXPeriodic (partY f) := by
  rw [isXPeriodic_iff] at hf ⊢
  intro x y
  rw [partY_def, partY_def]
  congr 1
  ext s
  exact hf x s

/-- Second-derivative test at a 1D local maximum: if $g$ has a local maximum at $x_0$ and is
$C^2$ at $x_0$, then $g''(x_0) \le 0$. -/
theorem deriv_deriv_nonpos_of_isLocalMax {g : ℝ → ℝ} {x₀ : ℝ}
    (hmax : IsLocalMax g x₀) (hcont : ContDiffAt ℝ 2 g x₀) :
    deriv (deriv g) x₀ ≤ 0 := by
  by_contra! hpos
  have hd1 : deriv g x₀ = 0 := hmax.deriv_eq_zero
  have hc1 : ContDiffAt ℝ 1 (deriv g) x₀ :=
    hcont.derivWithin (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hd2 : HasDerivAt (deriv g) (deriv (deriv g) x₀) x₀ :=
    (hc1.differentiableAt (by simp)).hasDerivAt
  have htend : Filter.Tendsto (slope (deriv g) x₀) (𝓝[>] x₀) (𝓝 (deriv (deriv g) x₀)) :=
    (hasDerivAt_iff_tendsto_slope.mp hd2).mono_left (nhdsGT_le_nhdsNE x₀)
  have hslope_pos : ∀ᶠ x in 𝓝[>] x₀, 0 < slope (deriv g) x₀ x :=
    htend.eventually (Ioi_mem_nhds hpos)
  have hderiv_pos : ∀ᶠ x in 𝓝[>] x₀, 0 < deriv g x := by
    filter_upwards [hslope_pos, self_mem_nhdsWithin] with x hsx hxgt
    rw [slope_def_field, hd1, sub_zero] at hsx
    have hsub : 0 < x - x₀ := sub_pos.mpr hxgt
    have hmul := mul_pos hsx hsub
    rwa [div_mul_cancel₀ _ (ne_of_gt hsub)] at hmul
  have hcont_ev : ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ 2 g x :=
    hcont.eventually (by norm_num : (2 : WithTop ℕ∞) ≠ ↑(⊤ : ℕ∞))
  have hdiff_ev : ∀ᶠ x in 𝓝 x₀, DifferentiableAt ℝ g x :=
    hcont_ev.mono fun x hx ↦ hx.differentiableAt (by simp)
  have hmax_gt : ∀ᶠ x in 𝓝[>] x₀, g x ≤ g x₀ := hmax.filter_mono nhdsWithin_le_nhds
  have hdiff_gt : ∀ᶠ x in 𝓝[>] x₀, DifferentiableAt ℝ g x :=
    hdiff_ev.filter_mono nhdsWithin_le_nhds
  have hall : ∀ᶠ x in 𝓝[>] x₀, g x ≤ g x₀ ∧ DifferentiableAt ℝ g x ∧ 0 < deriv g x :=
    hmax_gt.and (hdiff_gt.and hderiv_pos)
  obtain ⟨b, hb_gt, hb_sub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hall
  have hcont_Icc : ContinuousOn g (Icc x₀ b) := by
    intro y hy
    rcases eq_or_lt_of_le hy.1 with rfl | hy_gt
    · exact (hcont.differentiableAt (by simp)).continuousAt.continuousWithinAt
    · exact (hb_sub ⟨hy_gt, hy.2⟩).2.1.continuousAt.continuousWithinAt
  have hderiv_Ioo : ∀ y ∈ Ioo x₀ b, HasDerivAt g (deriv g y) y := by
    intro y hy
    exact (hb_sub ⟨hy.1, le_of_lt hy.2⟩).2.1.hasDerivAt
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g (deriv g) hb_gt hcont_Icc hderiv_Ioo
  have hgb_le : g b ≤ g x₀ := (hb_sub ⟨hb_gt, le_rfl⟩).1
  have hderiv_c_pos : 0 < deriv g c := (hb_sub ⟨hc_mem.1, le_of_lt hc_mem.2⟩).2.2
  have hderiv_c_nonpos : deriv g c ≤ 0 := by
    rw [hc_eq]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hgb_le) (sub_nonneg.mpr (le_of_lt hb_gt))
  linarith

/-- Second-derivative test at a 1D local minimum: if $g$ has a local minimum at $x_0$ and is
$C^2$ at $x_0$, then $g''(x_0) \ge 0$. -/
theorem deriv_deriv_nonneg_of_isLocalMin {g : ℝ → ℝ} {x₀ : ℝ}
    (hmin : IsLocalMin g x₀) (hcont : ContDiffAt ℝ 2 g x₀) :
    0 ≤ deriv (deriv g) x₀ := by
  have hmax : deriv (deriv (-g)) x₀ ≤ 0 :=
    deriv_deriv_nonpos_of_isLocalMax hmin.neg hcont.neg
  have hderiv_neg_fun : deriv (-g) = -deriv g := by
    ext x
    exact deriv.neg
  rw [hderiv_neg_fun, deriv.neg] at hmax
  linarith

/-- At an interior maximum $z \in \mathbb{R} \times (0, 1)$ over the horizontal strip
$\mathbb{R} \times [0, 1]$, a $C^2$ function satisfies $\Delta f(z) \le 0$. -/
theorem laplacian2D_nonpos_of_isMax_strip {f : ℝ × ℝ → ℝ} {z : ℝ × ℝ}
    (hz : z.2 ∈ Ioo (0 : ℝ) 1) (hf : ContDiff ℝ 2 f)
    (hmax : ∀ w : ℝ × ℝ, w.2 ∈ Icc (0 : ℝ) 1 → f w ≤ f z) :
    laplacian2D f z ≤ 0 := by
  have hz_closed : z.2 ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hz
  have hxx : partXX f z ≤ 0 := by
    let gx : ℝ → ℝ := fun x ↦ f (x, z.2)
    have hgx_max : IsLocalMax gx z.1 :=
      Filter.Eventually.of_forall fun x ↦ hmax (x, z.2) hz_closed
    have hgx_cont : ContDiffAt ℝ 2 gx z.1 :=
      (hf.comp (contDiff_id.prodMk contDiff_const)).contDiffAt
    have hle := deriv_deriv_nonpos_of_isLocalMax hgx_max hgx_cont
    rw [partXX_def]
    simp_rw [partX_def]
    exact hle
  have hyy : partYY f z ≤ 0 := by
    let gy : ℝ → ℝ := fun y ↦ f (z.1, y)
    have hgy_max : IsLocalMax gy z.2 := by
      filter_upwards [Ioo_mem_nhds hz.1 hz.2] with y hy
      exact hmax (z.1, y) (Ioo_subset_Icc_self hy)
    have hgy_cont : ContDiffAt ℝ 2 gy z.2 :=
      (hf.comp (contDiff_const.prodMk contDiff_id)).contDiffAt
    have hle := deriv_deriv_nonpos_of_isLocalMax hgy_max hgy_cont
    rw [partYY_def]
    simp_rw [partY_def]
    exact hle
  rw [laplacian2D_def]
  exact add_nonpos hxx hyy

/-- At an interior minimum $z \in \mathbb{R} \times (0, 1)$ over the horizontal strip
$\mathbb{R} \times [0, 1]$, a $C^2$ function satisfies $\Delta f(z) \ge 0$. -/
theorem laplacian2D_nonneg_of_isMin_strip {f : ℝ × ℝ → ℝ} {z : ℝ × ℝ}
    (hz : z.2 ∈ Ioo (0 : ℝ) 1) (hf : ContDiff ℝ 2 f)
    (hmin : ∀ w : ℝ × ℝ, w.2 ∈ Icc (0 : ℝ) 1 → f z ≤ f w) :
    0 ≤ laplacian2D f z := by
  have hz_closed : z.2 ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hz
  have hxx : 0 ≤ partXX f z := by
    let gx : ℝ → ℝ := fun x ↦ f (x, z.2)
    have hgx_min : IsLocalMin gx z.1 :=
      Filter.Eventually.of_forall fun x ↦ hmin (x, z.2) hz_closed
    have hgx_cont : ContDiffAt ℝ 2 gx z.1 :=
      (hf.comp (contDiff_id.prodMk contDiff_const)).contDiffAt
    have hle := deriv_deriv_nonneg_of_isLocalMin hgx_min hgx_cont
    rw [partXX_def]
    simp_rw [partX_def]
    exact hle
  have hyy : 0 ≤ partYY f z := by
    let gy : ℝ → ℝ := fun y ↦ f (z.1, y)
    have hgy_min : IsLocalMin gy z.2 := by
      filter_upwards [Ioo_mem_nhds hz.1 hz.2] with y hy
      exact hmin (z.1, y) (Ioo_subset_Icc_self hy)
    have hgy_cont : ContDiffAt ℝ 2 gy z.2 :=
      (hf.comp (contDiff_const.prodMk contDiff_id)).contDiffAt
    have hle := deriv_deriv_nonneg_of_isLocalMin hgy_min hgy_cont
    rw [partYY_def]
    simp_rw [partY_def]
    exact hle
  rw [laplacian2D_def]
  exact add_nonneg hxx hyy

/-! ### Unconditional $\beta = 0$ Pointwise Maximum Principle (`main.tex`:278–292) -/

/-- For any solution $u$ of `IsAtmosphericWaveSolution`, $(t, z) \mapsto u(t, z)$ is jointly
continuous on $[0, \infty) \times \mathbb{R}^2$, recovered from $u(0, z)$ and $\partial_t u$ via
the Fundamental Theorem of Calculus. -/
theorem continuous_uncurry_of_isAtmosphericWaveSolution {μ α β : ℝ} {u₀ : ℝ × ℝ → ℝ}
    {u : ℝ → ℝ × ℝ → ℝ} (hsol : IsAtmosphericWaveSolution μ α β u₀ u) :
    ContinuousOn (Function.uncurry u) (Ici (0 : ℝ) ×ˢ (univ : Set (ℝ × ℝ))) := by
  let F : ℝ × (ℝ × ℝ) → ℝ := fun p ↦ u 0 p.2 + ∫ τ in (0 : ℝ)..p.1, partT u τ p.2
  have hu0_cont : Continuous (fun p : ℝ × (ℝ × ℝ) ↦ u 0 p.2) :=
    (hsol.spatialSmooth 0 le_rfl).continuous.comp continuous_snd
  have hI_cont : Continuous (fun p : ℝ × (ℝ × ℝ) ↦ ∫ τ in (0 : ℝ)..p.1, partT u τ p.2) := by
    rw [continuous_iff_continuousAt]
    rintro ⟨s₀, z₀⟩
    let a : ℝ := -|s₀| - 1
    let b : ℝ := |s₀| + 1
    have ha0 : (0 : ℝ) ∈ Ioo a b := by
      refine ⟨?_, ?_⟩ <;> linarith [abs_nonneg s₀]
    have hs0 : s₀ ∈ Ioo a b := by
      refine ⟨?_, ?_⟩ <;> linarith [neg_abs_le s₀, le_abs_self s₀]
    have hab : a ≤ b := le_of_lt (lt_trans ha0.1 ha0.2)
    let K : Set (ℝ × (ℝ × ℝ)) := Icc a b ×ˢ Metric.closedBall z₀ 1
    have hK_comp : IsCompact K := isCompact_Icc.prod (isCompact_closedBall z₀ 1)
    have hbdd : BddAbove ((fun p : ℝ × (ℝ × ℝ) ↦ |partT u p.1 p.2|) '' K) :=
      (hK_comp.image_of_continuousOn hsol.continuous_partT.abs.continuousOn).bddAbove
    obtain ⟨M, hM⟩ := hbdd
    have hM_bound : ∀ p ∈ K, |partT u p.1 p.2| ≤ M := fun p hp ↦ hM ⟨p, hp, rfl⟩
    have hF_meas : ∀ z : ℝ × ℝ,
        AEStronglyMeasurable (fun τ ↦ partT u τ z) (volume.restrict (uIoc a b)) := by
      intro z
      exact (hsol.continuous_partT.comp
        (continuous_id.prodMk continuous_const)).aestronglyMeasurable
    have h_bound : ∀ᶠ z in 𝓝 z₀, ∀ᵐ τ ∂volume.restrict (uIoc a b),
        ‖partT u τ z‖ ≤ M := by
      refine Filter.eventually_of_mem (Metric.closedBall_mem_nhds z₀ zero_lt_one) fun z hz ↦ ?_
      refine ae_restrict_of_forall_mem measurableSet_uIoc fun τ hτ ↦ ?_
      rw [uIoc_of_le hab] at hτ
      have hmem : (τ, z) ∈ K := ⟨⟨le_of_lt hτ.1, hτ.2⟩, hz⟩
      simpa [Real.norm_eq_abs] using hM_bound (τ, z) hmem
    have h_cont : ∀ᵐ τ ∂volume.restrict (uIoc a b),
        ContinuousAt (fun z ↦ partT u τ z) z₀ :=
      Filter.Eventually.of_forall fun τ ↦
        (hsol.continuous_partT.comp (continuous_const.prodMk continuous_id)).continuousAt
    have hcat := intervalIntegral.continuousAt_parametric_primitive_of_dominated
      (μ := volume) (fun _ ↦ M) a b hF_meas h_bound intervalIntegrable_const
      h_cont ha0 hs0 (measure_singleton s₀)
    exact ContinuousAt.comp (f := Prod.swap)
      (g := fun q : (ℝ × ℝ) × ℝ ↦ ∫ τ in (0 : ℝ)..q.2, partT u τ q.1)
      hcat continuous_swap.continuousAt
  have hF_cont : Continuous F := hu0_cont.add hI_cont
  have hEq : Set.EqOn (Function.uncurry u) F (Ici (0 : ℝ) ×ˢ (univ : Set (ℝ × ℝ))) := by
    rintro ⟨s, z⟩ ⟨hs, _⟩
    have hdiff : ∀ τ ∈ uIcc (0 : ℝ) s, DifferentiableAt ℝ (fun τ ↦ u τ z) τ := by
      intro τ hτ
      rw [uIcc_of_le hs] at hτ
      exact hsol.timeDifferentiable z τ hτ.1
    have hint : IntervalIntegrable (fun τ ↦ partT u τ z) volume 0 s :=
      (hsol.continuous_partT.comp
        (continuous_id.prodMk continuous_const)).intervalIntegrable 0 s
    simp_rw [partT_def] at hint
    have hftc : (∫ τ in (0 : ℝ)..s, partT u τ z) = u s z - u 0 z := by
      simp_rw [partT_def]
      exact intervalIntegral.integral_deriv_eq_sub hdiff hint
    change u s z = u 0 z + ∫ τ in (0 : ℝ)..s, partT u τ z
    linarith
  exact hF_cont.continuousOn.congr hEq

/-- Unconditional pointwise upper maximum principle for $\beta = 0$ (`\label{est:max1}`,
`main.tex`:282, with $\beta = 0$ per `README.md#formalization-notes`): any solution of
`IsAtmosphericWaveSolution`
with $\mu \ge 0$, $\alpha \le 0$, and $\beta = 0$ satisfies $M(t) \le M(0)$ for all $t \ge 0$. -/
theorem spatialMax_le_init_of_beta_zero {μ α : ℝ} (hμ : 0 ≤ μ) (hα : α ≤ 0)
    {u₀ : ℝ × ℝ → ℝ} {u : ℝ → ℝ × ℝ → ℝ}
    (hsol : IsAtmosphericWaveSolution μ α 0 u₀ u) {t : ℝ} (ht : 0 ≤ t) :
    spatialMax u t ≤ spatialMax u 0 := by
  by_contra! hlt
  have ht_pos : 0 < t := by
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · exact (lt_irrefl _ hlt).elim
    · exact ht_pos
  let ε : ℝ := (spatialMax u t - spatialMax u 0) / (2 * t)
  have hε_pos : 0 < ε := div_pos (sub_pos.mpr hlt) (mul_pos two_pos ht_pos)
  have hεt : ε * t = (spatialMax u t - spatialMax u 0) / 2 := by
    dsimp [ε]
    have ht_ne : t ≠ 0 := ne_of_gt ht_pos
    field_simp
  have hgap : spatialMax u 0 < spatialMax u t - ε * t := by
    rw [hεt]
    linarith
  let K : Set (ℝ × (ℝ × ℝ)) := Icc 0 t ×ˢ closedChannelDomain
  let Φ : ℝ × (ℝ × ℝ) → ℝ := fun p ↦ u p.1 p.2 - ε * p.1
  have hK_compact : IsCompact K := isCompact_Icc.prod isCompact_closedChannelDomain
  have hcont_u_t : ContinuousOn (u t) closedChannelDomain :=
    (hsol.spatialSmooth t ht).continuous.continuousOn
  have hcont_u_0 : ContinuousOn (u 0) closedChannelDomain :=
    (hsol.spatialSmooth 0 le_rfl).continuous.continuousOn
  obtain ⟨zt, hzt_mem, hzt_eq⟩ := exists_attains_spatialMax t hcont_u_t
  have hK_ne : K.Nonempty := ⟨(t, zt), right_mem_Icc.mpr ht, hzt_mem⟩
  have hΦ_cont : ContinuousOn Φ K := by
    have hu_cont : ContinuousOn (Function.uncurry u) K :=
      (continuous_uncurry_of_isAtmosphericWaveSolution hsol).mono
        (Set.prod_mono Icc_subset_Ici_self (subset_univ _))
    exact hu_cont.sub (continuous_const.mul continuous_fst).continuousOn
  obtain ⟨⟨sStar, zStar⟩, hmem_K, hmax_K⟩ := hK_compact.exists_isMaxOn hK_ne hΦ_cont
  obtain ⟨hsStar_mem, hzStar_mem⟩ := Set.mem_prod.mp hmem_K
  dsimp at hsStar_mem hzStar_mem
  have hstrict : spatialMax u 0 < u sStar zStar - ε * sStar := by
    have hle := hmax_K (Set.mk_mem_prod (right_mem_Icc.mpr ht) hzt_mem)
    dsimp [Φ] at hle
    rw [hzt_eq] at hle
    exact lt_of_lt_of_le hgap hle
  have hsStar_pos : 0 < sStar := by
    rcases eq_or_lt_of_le hsStar_mem.1 with hs0 | hs_pos
    · exfalso
      rw [← hs0, mul_zero, sub_zero] at hstrict
      exact not_le_of_gt hstrict (le_spatialMax 0 hzStar_mem hcont_u_0)
    · exact hs_pos
  have hM0_nonneg : 0 ≤ spatialMax u 0 :=
    spatialMax_nonneg_of_dirichletBC 0 (hsol.dirichletBC 0 le_rfl) hcont_u_0
  have hu_pos : 0 < u sStar zStar := by
    have hεs_pos : 0 < ε * sStar := mul_pos hε_pos hsStar_pos
    linarith
  have hzStar_y_Ioo : zStar.2 ∈ Ioo (0 : ℝ) 1 := by
    have hy_Icc : zStar.2 ∈ Icc (0 : ℝ) 1 := (mem_closedChannelDomain_iff.mp hzStar_mem).2
    have hy0 : zStar.2 ≠ 0 := by
      intro hy0
      have hbc := (hsol.dirichletBC sStar hsStar_mem.1).eval_zero zStar.1
      have hzero : u sStar zStar = 0 := by
        calc u sStar zStar = u sStar (zStar.1, zStar.2) := rfl
          _ = u sStar (zStar.1, 0) := by rw [hy0]
          _ = 0 := hbc
      linarith
    have hy1 : zStar.2 ≠ 1 := by
      intro hy1
      have hbc := (hsol.dirichletBC sStar hsStar_mem.1).eval_one zStar.1
      have hzero : u sStar zStar = 0 := by
        calc u sStar zStar = u sStar (zStar.1, zStar.2) := rfl
          _ = u sStar (zStar.1, 1) := by rw [hy1]
          _ = 0 := hbc
      linarith
    exact ⟨lt_of_le_of_ne hy_Icc.1 hy0.symm, lt_of_le_of_ne hy_Icc.2 hy1⟩
  have hstrip : ∀ w : ℝ × ℝ, w.2 ∈ Icc (0 : ℝ) 1 → u sStar w ≤ u sStar zStar := by
    intro w hw
    have hper : Function.Periodic (fun x ↦ u sStar (x, w.2)) (2 * π) :=
      fun x ↦ (isXPeriodic_iff.mp (hsol.xPeriodic sStar hsStar_mem.1)) x w.2
    obtain ⟨x', hx'_Ico, hx'_eq⟩ := hper.exists_mem_Ico₀ (by positivity) w.1
    have hx'w_mem : (x', w.2) ∈ closedChannelDomain := by
      rw [mem_closedChannelDomain_iff]
      exact ⟨⟨hx'_Ico.1, le_of_lt hx'_Ico.2⟩, hw⟩
    have hle := hmax_K (Set.mk_mem_prod hsStar_mem hx'w_mem)
    dsimp [Φ] at hle
    have hw_eq : u sStar w = u sStar (x', w.2) := hx'_eq
    linarith
  have hux : partX (u sStar) zStar = 0 := by
    have hloc : IsLocalMax (fun x ↦ u sStar (x, zStar.2)) zStar.1 :=
      Filter.Eventually.of_forall fun x ↦ hstrip (x, zStar.2) (Ioo_subset_Icc_self hzStar_y_Ioo)
    rw [partX_def]
    exact hloc.deriv_eq_zero
  have huy : partY (u sStar) zStar = 0 := by
    have hloc : IsLocalMax (fun y ↦ u sStar (zStar.1, y)) zStar.2 := by
      filter_upwards [Ioo_mem_nhds hzStar_y_Ioo.1 hzStar_y_Ioo.2] with y hy
      exact hstrip (zStar.1, y) (Ioo_subset_Icc_self hy)
    rw [partY_def]
    exact hloc.deriv_eq_zero
  have hlap : laplacian2D (u sStar) zStar ≤ 0 :=
    laplacian2D_nonpos_of_isMax_strip hzStar_y_Ioo
      ((hsol.spatialSmooth sStar hsStar_mem.1).of_le (by norm_num)) hstrip
  have hut_ge : ε ≤ partT u sStar zStar := by
    let ψ : ℝ → ℝ := fun s ↦ u s zStar - ε * s
    have hloc_max : IsLocalMaxOn ψ (Icc 0 sStar) sStar :=
      eventually_nhdsWithin_of_forall fun s hs ↦
        hmax_K (Set.mk_mem_prod ⟨hs.1, le_trans hs.2 hsStar_mem.2⟩ hzStar_mem)
    have hderiv_ψ : HasDerivAt ψ (partT u sStar zStar - ε) sStar := by
      rw [partT_def]
      have h1 := (hsol.timeDifferentiable zStar sStar hsStar_mem.1).hasDerivAt
      have h2 := (hasDerivAt_id sStar).const_mul ε
      rw [mul_one] at h2
      exact h1.fun_sub h2
    have hcone : -sStar ∈ posTangentConeAt (Icc 0 sStar) sStar := by
      have hseg : segment ℝ sStar 0 ⊆ Icc 0 sStar := by
        rw [segment_symm, segment_eq_Icc (le_of_lt hsStar_pos)]
      simpa using sub_mem_posTangentConeAt_of_segment_subset hseg
    have hfderiv := hloc_max.hasFDerivWithinAt_nonpos
      hderiv_ψ.hasFDerivAt.hasFDerivWithinAt hcone
    simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at hfderiv
    nlinarith
  have hpde := hsol.pde sStar hsStar_mem.1 zStar hzStar_mem
  rw [hux, huy, mul_zero, mul_zero, zero_mul, add_zero, sub_zero, sub_zero] at hpde
  have hdiff_term : μ * laplacian2D (u sStar) zStar ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hμ hlap
  have hdamp_term : α * u sStar zStar ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hα (le_of_lt hu_pos)
  linarith

/-- Unconditional pointwise lower minimum principle for $\beta = 0$ (`\label{est:min1}`,
`main.tex`:286, with $\beta = 0$ per `README.md#formalization-notes`): any solution of
`IsAtmosphericWaveSolution`
with $\mu \ge 0$, $\alpha \le 0$, and $\beta = 0$ satisfies $m(0) \le m(t)$ for all $t \ge 0$. -/
theorem init_le_spatialMin_of_beta_zero {μ α : ℝ} (hμ : 0 ≤ μ) (hα : α ≤ 0)
    {u₀ : ℝ × ℝ → ℝ} {u : ℝ → ℝ × ℝ → ℝ}
    (hsol : IsAtmosphericWaveSolution μ α 0 u₀ u) {t : ℝ} (ht : 0 ≤ t) :
    spatialMin u 0 ≤ spatialMin u t := by
  by_contra! hlt
  have ht_pos : 0 < t := by
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · exact (lt_irrefl _ hlt).elim
    · exact ht_pos
  let ε : ℝ := (spatialMin u 0 - spatialMin u t) / (2 * t)
  have hε_pos : 0 < ε := div_pos (sub_pos.mpr hlt) (mul_pos two_pos ht_pos)
  have hεt : ε * t = (spatialMin u 0 - spatialMin u t) / 2 := by
    dsimp [ε]
    have ht_ne : t ≠ 0 := ne_of_gt ht_pos
    field_simp
  have hgap : spatialMin u t + ε * t < spatialMin u 0 := by
    rw [hεt]
    linarith
  let K : Set (ℝ × (ℝ × ℝ)) := Icc 0 t ×ˢ closedChannelDomain
  let Φ : ℝ × (ℝ × ℝ) → ℝ := fun p ↦ u p.1 p.2 + ε * p.1
  have hK_compact : IsCompact K := isCompact_Icc.prod isCompact_closedChannelDomain
  have hcont_u_t : ContinuousOn (u t) closedChannelDomain :=
    (hsol.spatialSmooth t ht).continuous.continuousOn
  have hcont_u_0 : ContinuousOn (u 0) closedChannelDomain :=
    (hsol.spatialSmooth 0 le_rfl).continuous.continuousOn
  obtain ⟨zt, hzt_mem, hzt_eq⟩ := exists_attains_spatialMin t hcont_u_t
  have hK_ne : K.Nonempty := ⟨(t, zt), right_mem_Icc.mpr ht, hzt_mem⟩
  have hΦ_cont : ContinuousOn Φ K := by
    have hu_cont : ContinuousOn (Function.uncurry u) K :=
      (continuous_uncurry_of_isAtmosphericWaveSolution hsol).mono
        (Set.prod_mono Icc_subset_Ici_self (subset_univ _))
    exact hu_cont.add (continuous_const.mul continuous_fst).continuousOn
  obtain ⟨⟨sStar, zStar⟩, hmem_K, hmin_K⟩ := hK_compact.exists_isMinOn hK_ne hΦ_cont
  obtain ⟨hsStar_mem, hzStar_mem⟩ := Set.mem_prod.mp hmem_K
  dsimp at hsStar_mem hzStar_mem
  have hstrict : u sStar zStar + ε * sStar < spatialMin u 0 := by
    have hle := hmin_K (Set.mk_mem_prod (right_mem_Icc.mpr ht) hzt_mem)
    dsimp [Φ] at hle
    rw [hzt_eq] at hle
    exact lt_of_le_of_lt hle hgap
  have hsStar_pos : 0 < sStar := by
    rcases eq_or_lt_of_le hsStar_mem.1 with hs0 | hs_pos
    · exfalso
      rw [← hs0, mul_zero, add_zero] at hstrict
      exact not_le_of_gt hstrict (spatialMin_le 0 hzStar_mem hcont_u_0)
    · exact hs_pos
  have hm0_nonpos : spatialMin u 0 ≤ 0 :=
    spatialMin_nonpos_of_dirichletBC 0 (hsol.dirichletBC 0 le_rfl) hcont_u_0
  have hu_neg : u sStar zStar < 0 := by
    have hεs_pos : 0 < ε * sStar := mul_pos hε_pos hsStar_pos
    linarith
  have hzStar_y_Ioo : zStar.2 ∈ Ioo (0 : ℝ) 1 := by
    have hy_Icc : zStar.2 ∈ Icc (0 : ℝ) 1 := (mem_closedChannelDomain_iff.mp hzStar_mem).2
    have hy0 : zStar.2 ≠ 0 := by
      intro hy0
      have hbc := (hsol.dirichletBC sStar hsStar_mem.1).eval_zero zStar.1
      have hzero : u sStar zStar = 0 := by
        calc u sStar zStar = u sStar (zStar.1, zStar.2) := rfl
          _ = u sStar (zStar.1, 0) := by rw [hy0]
          _ = 0 := hbc
      linarith
    have hy1 : zStar.2 ≠ 1 := by
      intro hy1
      have hbc := (hsol.dirichletBC sStar hsStar_mem.1).eval_one zStar.1
      have hzero : u sStar zStar = 0 := by
        calc u sStar zStar = u sStar (zStar.1, zStar.2) := rfl
          _ = u sStar (zStar.1, 1) := by rw [hy1]
          _ = 0 := hbc
      linarith
    exact ⟨lt_of_le_of_ne hy_Icc.1 hy0.symm, lt_of_le_of_ne hy_Icc.2 hy1⟩
  have hstrip : ∀ w : ℝ × ℝ, w.2 ∈ Icc (0 : ℝ) 1 → u sStar zStar ≤ u sStar w := by
    intro w hw
    have hper : Function.Periodic (fun x ↦ u sStar (x, w.2)) (2 * π) :=
      fun x ↦ (isXPeriodic_iff.mp (hsol.xPeriodic sStar hsStar_mem.1)) x w.2
    obtain ⟨x', hx'_Ico, hx'_eq⟩ := hper.exists_mem_Ico₀ (by positivity) w.1
    have hx'w_mem : (x', w.2) ∈ closedChannelDomain := by
      rw [mem_closedChannelDomain_iff]
      exact ⟨⟨hx'_Ico.1, le_of_lt hx'_Ico.2⟩, hw⟩
    have hle := hmin_K (Set.mk_mem_prod hsStar_mem hx'w_mem)
    dsimp [Φ] at hle
    have hw_eq : u sStar w = u sStar (x', w.2) := hx'_eq
    linarith
  have hux : partX (u sStar) zStar = 0 := by
    have hloc : IsLocalMin (fun x ↦ u sStar (x, zStar.2)) zStar.1 :=
      Filter.Eventually.of_forall fun x ↦ hstrip (x, zStar.2) (Ioo_subset_Icc_self hzStar_y_Ioo)
    rw [partX_def]
    exact hloc.deriv_eq_zero
  have huy : partY (u sStar) zStar = 0 := by
    have hloc : IsLocalMin (fun y ↦ u sStar (zStar.1, y)) zStar.2 := by
      filter_upwards [Ioo_mem_nhds hzStar_y_Ioo.1 hzStar_y_Ioo.2] with y hy
      exact hstrip (zStar.1, y) (Ioo_subset_Icc_self hy)
    rw [partY_def]
    exact hloc.deriv_eq_zero
  have hlap : 0 ≤ laplacian2D (u sStar) zStar :=
    laplacian2D_nonneg_of_isMin_strip hzStar_y_Ioo
      ((hsol.spatialSmooth sStar hsStar_mem.1).of_le (by norm_num)) hstrip
  have hut_le : partT u sStar zStar ≤ -ε := by
    let ψ : ℝ → ℝ := fun s ↦ u s zStar + ε * s
    have hloc_min : IsLocalMinOn ψ (Icc 0 sStar) sStar :=
      eventually_nhdsWithin_of_forall fun s hs ↦
        hmin_K (Set.mk_mem_prod ⟨hs.1, le_trans hs.2 hsStar_mem.2⟩ hzStar_mem)
    have hderiv_ψ : HasDerivAt ψ (partT u sStar zStar + ε) sStar := by
      rw [partT_def]
      have h1 := (hsol.timeDifferentiable zStar sStar hsStar_mem.1).hasDerivAt
      have h2 := (hasDerivAt_id sStar).const_mul ε
      rw [mul_one] at h2
      exact h1.fun_add h2
    have hcone : -sStar ∈ posTangentConeAt (Icc 0 sStar) sStar := by
      have hseg : segment ℝ sStar 0 ⊆ Icc 0 sStar := by
        rw [segment_symm, segment_eq_Icc (le_of_lt hsStar_pos)]
      simpa using sub_mem_posTangentConeAt_of_segment_subset hseg
    have hfderiv := hloc_min.hasFDerivWithinAt_nonneg
      hderiv_ψ.hasFDerivAt.hasFDerivWithinAt hcone
    simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at hfderiv
    nlinarith
  have hpde := hsol.pde sStar hsStar_mem.1 zStar hzStar_mem
  rw [hux, huy, mul_zero, mul_zero, zero_mul, add_zero, sub_zero, sub_zero] at hpde
  have hdiff_term : 0 ≤ μ * laplacian2D (u sStar) zStar :=
    mul_nonneg hμ hlap
  have hdamp_term : 0 ≤ α * u sStar zStar :=
    mul_nonneg_of_nonpos_of_nonpos hα (le_of_lt hu_neg)
  linarith

/-- Unconditional $L^\infty(\Omega)$ contraction (`\label{decrease:Linf}`, `main.tex`:291, and
first claim of `\label{thm1}`, `main.tex`:200, with $\beta = 0$ per
`README.md#formalization-notes`): any solution
of `IsAtmosphericWaveSolution` with $\mu \ge 0$, $\alpha \le 0$, and $\beta = 0$ satisfies
$\|u(t)\|_{L^\infty(\Omega)} \le \|u_0\|_{L^\infty(\Omega)}$ for all $t \ge 0$. -/
theorem linfNorm_le_init_of_beta_zero {μ α : ℝ} (hμ : 0 ≤ μ) (hα : α ≤ 0)
    {u₀ : ℝ × ℝ → ℝ} {u : ℝ → ℝ × ℝ → ℝ}
    (hsol : IsAtmosphericWaveSolution μ α 0 u₀ u) {t : ℝ} (ht : 0 ≤ t) :
    linfNorm (u t) ≤ linfNorm u₀ :=
  linfNorm_le_of_spatialMax_spatialMin_bounds hsol.init
    ((hsol.spatialSmooth 0 le_rfl).continuous.continuousOn.congr fun z _ ↦ (hsol.init z).symm)
    (hsol.spatialSmooth t ht).continuous.continuousOn
    (spatialMax_le_init_of_beta_zero hμ hα hsol ht)
    (init_le_spatialMin_of_beta_zero hμ hα hsol ht)

end Papers.arxiv_2401_09564
