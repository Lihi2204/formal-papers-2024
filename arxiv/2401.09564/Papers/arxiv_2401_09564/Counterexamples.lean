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
public import Papers.arxiv_2401_09564.PointwiseDecay
public import Papers.arxiv_2401_09564.WienerSpaces
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Counterexamples and Intended-Domain Non-Vacuity Witnesses

This module provides compiling mathematical counterexamples documenting two statement discrepancies
in `arXiv:2401.09564v1` (recorded in `README.md#formalization-notes`), together with an
explicit non-trivial family of global zero-mean classical solutions witnessing joint satisfiability
of the paper's solution and energy-regularity structures on $\Omega = (0, 2\pi) \times (0, 1)$.

## Main declarations

* `Papers.arxiv_2401_09564.betaCounterexampleDatum`: smooth, horizontally $2\pi$-periodic,
  Dirichlet-boundary, zero-mean initial datum on $\Omega$:
  $$u_0(x, y) = -\cos x \sin(\pi y) + \delta \sin x \sin^2(2\pi y) \sin(\pi y).$$
* `Papers.arxiv_2401_09564.betaCounterexampleDatum_isMaxOn`: for $|\delta| \le 1 / 4$, $u_0$
  attains its global maximum $\|u_0\|_{L^\infty(\Omega)} = 1$ at the interior point
  $\overline{z}_0 = (\pi, 1 / 2) \in \Omega$.
* `Papers.arxiv_2401_09564.nonlocalT_betaCounterexampleDatum_at_max`: at the interior maximum
  $\overline{z}_0 = (\pi, 1 / 2)$, $Tu_0(\pi, 1 / 2) = -\frac{8 \delta}{15 \pi} \ne 0$.
* `Papers.arxiv_2401_09564.pointwise_max_deriv_pos_when_beta_ne_zero`: for any $\beta \ne 0$,
  there exist parameters $\mu > 0$, $\alpha \le 0$ and a smooth zero-mean Dirichlet datum $u_0$
  attaining its global maximum $M(0) = 1 > 0$ at $\overline{z}_0 = (\pi, 1 / 2) \in \Omega$ such
  that the PDE time derivative $\mu \Delta u_0(\overline{z}_0) + \alpha u_0(\overline{z}_0) -
  \beta Tu_0(\overline{z}_0)$ is strictly positive, refuting $M'(t) \le 0$ (`main.tex`:279) when
  $\beta \ne 0$.
* `Papers.arxiv_2401_09564.sineModeDatum`: the single Fourier–sine mode
  $u(x, y) = \sin x \sin(\pi y)$.
* `Papers.arxiv_2401_09564.nonlocalT_sineModeDatum_eq`: explicit evaluation
  $Tu(x, y) = \frac{\cos x}{\pi} (1 - \cos(\pi y))$.
* `Papers.arxiv_2401_09564.nonlocalT_sineModeDatum_top_boundary_ne_zero`: at the top boundary
  $y = 1$, $Tu(0, 1) = \frac{2}{\pi} \ne 0$, whereas every absolutely summable Fourier–sine series
  in $\tilde{\mathcal{A}}^0(\Omega)$ vanishes at $y = 1$, refuting the diagonal sine-series formula
  $\widehat{Tu}(n, m) = \frac{n}{m} \hat{u}(n, m)$ (`main.tex`:391).
* `Papers.arxiv_2401_09564.verticalShearSolution`: explicit non-trivial global zero-mean
  classical solution $u(t, x, y) = A e^{-(4\pi^2 \mu - \alpha) t} \sin(2\pi y)$ on $\Omega$.
* `Papers.arxiv_2401_09564.verticalShearSolution_isAtmosphericWaveSolution`: proof that
  `verticalShearSolution` satisfies `IsAtmosphericWaveSolution`, `HasZeroMean`, and non-triviality.

## Source correspondence

* Section 2, Eqs. (12)–(14) (`main.tex`:278–292) and Theorem 1: pointwise maximum principle and
  $L^\infty$ decay.
* Section 3 (`main.tex`:391) and Theorem 2: Fourier–sine representation of $Tu$ in
  $\tilde{\mathcal{A}}^s(\Omega)$.
-/

public section

namespace Papers.arxiv_2401_09564

open MeasureTheory Set Real intervalIntegral

/-! ### Counterexample 1: Pointwise Maximum Principle Fails When $\beta \ne 0$ -/

/-- Smooth, horizontally $2\pi$-periodic, Dirichlet-boundary, zero-mean initial datum on $\Omega$:
$$u_0(x, y) = -\cos x \sin(\pi y) + \delta \sin x \sin^2(2\pi y) \sin(\pi y).$$
At the interior point $\overline{z}_0 = (\pi, 1 / 2) \in \Omega$, $u_0(\pi, 1 / 2) = 1$, which is
the global maximum of $u_0$ on $\overline{\Omega}$ whenever $|\delta| \le 1 / 4$. -/
noncomputable def betaCounterexampleDatum (δ : ℝ) (z : ℝ × ℝ) : ℝ :=
  -Real.cos z.1 * Real.sin (π * z.2) +
    δ * Real.sin z.1 * Real.sin (2 * π * z.2) ^ 2 * Real.sin (π * z.2)

theorem betaCounterexampleDatum_def (δ : ℝ) (z : ℝ × ℝ) :
    betaCounterexampleDatum δ z =
      -Real.cos z.1 * Real.sin (π * z.2) +
        δ * Real.sin z.1 * Real.sin (2 * π * z.2) ^ 2 * Real.sin (π * z.2) := by
  rfl

/-- The interior point $\overline{z}_0 = (\pi, 1 / 2)$ belongs to the open channel domain
$\Omega = (0, 2\pi) \times (0, 1)$. -/
theorem maxPoint_mem_channelDomain : (π, (1 / 2 : ℝ)) ∈ channelDomain := by
  rw [mem_channelDomain_iff]
  refine ⟨⟨pi_pos, by linarith [pi_pos]⟩, ⟨by norm_num, by norm_num⟩⟩

/-- The interior point $\overline{z}_0 = (\pi, 1 / 2)$ belongs to the closed channel domain
$\overline{\Omega} = [0, 2\pi] \times [0, 1]$. -/
theorem maxPoint_mem_closedChannelDomain : (π, (1 / 2 : ℝ)) ∈ closedChannelDomain :=
  channelDomain_subset_closedChannelDomain maxPoint_mem_channelDomain

/-- `betaCounterexampleDatum δ` is $2\pi$-periodic in the horizontal variable $x$. -/
theorem isXPeriodic_betaCounterexampleDatum (δ : ℝ) :
    IsXPeriodic (betaCounterexampleDatum δ) := by
  rw [isXPeriodic_iff]
  intro x y
  simp only [betaCounterexampleDatum, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- `betaCounterexampleDatum δ` satisfies the homogeneous Dirichlet boundary condition
$u_0(x, 0) = u_0(x, 1) = 0$ on $\partial \Omega$. -/
theorem hasChannelDirichletBC_betaCounterexampleDatum (δ : ℝ) :
    HasChannelDirichletBC (betaCounterexampleDatum δ) := by
  rw [hasChannelDirichletBC_iff]
  intro x
  simp [betaCounterexampleDatum]

/-- `betaCounterexampleDatum δ` has zero spatial mean $\int_\Omega u_0(z) \, dz = 0$. -/
theorem hasZeroMean_betaCounterexampleDatum (δ : ℝ) :
    HasZeroMean (betaCounterexampleDatum δ) := by
  rw [hasZeroMean_iff, channelIntegral_def]
  have hcos : (∫ x in (0 : ℝ)..(2 * π), Real.cos x) = 0 := by
    rw [integral_cos]
    simp
  have hsin : (∫ x in (0 : ℝ)..(2 * π), Real.sin x) = 0 := by
    rw [integral_sin]
    simp
  let I₁ : ℝ := ∫ y in (0 : ℝ)..1, Real.sin (π * y)
  let I₂ : ℝ := ∫ y in (0 : ℝ)..1, Real.sin (2 * π * y) ^ 2 * Real.sin (π * y)
  have hinner : ∀ x : ℝ,
      (∫ y in (0 : ℝ)..1, betaCounterexampleDatum δ (x, y)) =
        (-I₁) * Real.cos x + (δ * I₂) * Real.sin x := by
    intro x
    have hc1 : Continuous fun y : ℝ ↦ Real.sin (π * y) := by fun_prop
    have hc2 : Continuous fun y : ℝ ↦ Real.sin (2 * π * y) ^ 2 * Real.sin (π * y) := by
      fun_prop
    have heq : (fun y : ℝ ↦ betaCounterexampleDatum δ (x, y)) =
        fun y : ℝ ↦ (-Real.cos x) * Real.sin (π * y) +
          (δ * Real.sin x) * (Real.sin (2 * π * y) ^ 2 * Real.sin (π * y)) := by
      ext y
      simp only [betaCounterexampleDatum]
      ring
    rw [heq, intervalIntegral.integral_add (hc1.const_mul _ |>.intervalIntegrable 0 1)
      (hc2.const_mul _ |>.intervalIntegrable 0 1)]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    change (-Real.cos x) * I₁ + (δ * Real.sin x) * I₂ =
      (-I₁) * Real.cos x + (δ * I₂) * Real.sin x
    ring
  simp_rw [hinner]
  rw [intervalIntegral.integral_add
    ((continuous_cos.const_mul _).intervalIntegrable 0 (2 * π))
    ((continuous_sin.const_mul _).intervalIntegrable 0 (2 * π))]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hcos, hsin]
  ring

/-- At $\overline{z}_0 = (\pi, 1 / 2)$, `betaCounterexampleDatum δ` equals $1$. -/
theorem betaCounterexampleDatum_at_maxPoint (δ : ℝ) :
    betaCounterexampleDatum δ (π, (1 / 2 : ℝ)) = 1 := by
  rw [betaCounterexampleDatum_def]
  dsimp only
  have h1 : π * (1 / 2 : ℝ) = π / 2 := by ring
  have h2 : 2 * π * (1 / 2 : ℝ) = π := by ring
  rw [h1, h2, Real.cos_pi, Real.sin_pi_div_two, Real.sin_pi]
  ring

/-- For $|\delta| \le 1 / 4$, $|u_0(z)| \le 1$ at every point $z \in \mathbb{R} \times \mathbb{R}$,
and hence $u_0$ attains its global maximum $1$ on $\overline{\Omega}$ at
$\overline{z}_0 = (\pi, 1 / 2)$. -/
theorem abs_betaCounterexampleDatum_le_one {δ : ℝ} (hδ : |δ| ≤ 1 / 4) (z : ℝ × ℝ) :
    |betaCounterexampleDatum δ z| ≤ 1 := by
  let s : ℝ := Real.sin (π * z.2)
  let c : ℝ := Real.cos (π * z.2)
  have hs2c2 : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq (π * z.2)
  have hs_le : s ^ 2 ≤ 1 := by nlinarith [sq_nonneg c]
  have hc_le : c ^ 2 ≤ 1 := by nlinarith [sq_nonneg s]
  have hsin2 : Real.sin (2 * π * z.2) = 2 * s * c := by
    have h2 : 2 * π * z.2 = 2 * (π * z.2) := by ring
    rw [h2, Real.sin_two_mul]
  let A : ℝ := -s
  let B : ℝ := δ * Real.sin (2 * π * z.2) ^ 2 * s
  have hval : betaCounterexampleDatum δ z = A * Real.cos z.1 + B * Real.sin z.1 := by
    simp only [betaCounterexampleDatum, A, B, s]
    ring
  have hcs : (betaCounterexampleDatum δ z) ^ 2 ≤ A ^ 2 + B ^ 2 := by
    rw [hval]
    have hsc : Real.cos z.1 ^ 2 + Real.sin z.1 ^ 2 = 1 := by
      rw [add_comm]
      exact Real.sin_sq_add_cos_sq z.1
    have hdiff :
        (Real.cos z.1 ^ 2 + Real.sin z.1 ^ 2) * (A ^ 2 + B ^ 2) -
          (A * Real.cos z.1 + B * Real.sin z.1) ^ 2 =
            (A * Real.sin z.1 - B * Real.cos z.1) ^ 2 := by
      ring
    rw [hsc, one_mul] at hdiff
    linarith [sq_nonneg (A * Real.sin z.1 - B * Real.cos z.1)]
  have hδ2 : δ ^ 2 ≤ 1 / 16 := by
    have habs : |δ| ^ 2 ≤ (1 / 4 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg δ) hδ 2
    rw [sq_abs] at habs
    linarith
  have hB2 : B ^ 2 = 16 * δ ^ 2 * (s ^ 2) ^ 3 * (c ^ 2) ^ 2 := by
    simp only [B, hsin2]
    ring
  have hs6 : (s ^ 2) ^ 3 ≤ 1 := by
    have h0 : 0 ≤ s ^ 2 := sq_nonneg s
    nlinarith [sq_nonneg (s ^ 2 - 1)]
  have hc4 : (c ^ 2) ^ 2 ≤ c ^ 2 := by
    nlinarith [sq_nonneg c]
  have hB2_le : B ^ 2 ≤ c ^ 2 := by
    rw [hB2]
    have h1 : 16 * δ ^ 2 ≤ 1 := by linarith
    have h2 : 0 ≤ (s ^ 2) ^ 3 := by positivity
    have h3 : 0 ≤ (c ^ 2) ^ 2 := by positivity
    have h4 : 16 * δ ^ 2 * (s ^ 2) ^ 3 ≤ 1 := by nlinarith
    nlinarith
  have hsq_le : (betaCounterexampleDatum δ z) ^ 2 ≤ 1 := by
    have hA2 : A ^ 2 = s ^ 2 := by simp [A]
    linarith
  exact abs_le_one_iff_mul_self_le_one.mpr (by simpa [sq] using hsq_le)

/-- For $|\delta| \le 1 / 4$, `betaCounterexampleDatum δ` attains its global maximum on
$\overline{\Omega}$ at the interior point $\overline{z}_0 = (\pi, 1 / 2) \in \Omega$. -/
theorem betaCounterexampleDatum_isMaxOn {δ : ℝ} (hδ : |δ| ≤ 1 / 4) :
    IsMaxOn (betaCounterexampleDatum δ) closedChannelDomain (π, (1 / 2 : ℝ)) := by
  intro z _
  rw [betaCounterexampleDatum_at_maxPoint]
  exact le_trans (le_abs_self _) (abs_betaCounterexampleDatum_le_one hδ z)

/-- Horizontal partial derivative of `betaCounterexampleDatum δ`:
$$\partial_x u_0(x, y) = \sin x \sin(\pi y) + \delta \cos x \sin^2(2\pi y) \sin(\pi y).$$ -/
theorem partX_betaCounterexampleDatum (δ : ℝ) (z : ℝ × ℝ) :
    partX (betaCounterexampleDatum δ) z =
      Real.sin z.1 * Real.sin (π * z.2) +
        δ * Real.cos z.1 * Real.sin (2 * π * z.2) ^ 2 * Real.sin (π * z.2) := by
  rw [partX_def]
  have h1 : HasDerivAt (fun x : ℝ ↦ -Real.cos x * Real.sin (π * z.2))
      (Real.sin z.1 * Real.sin (π * z.2)) z.1 := by
    simpa using (Real.hasDerivAt_cos z.1).neg.mul_const (Real.sin (π * z.2))
  have h2 : HasDerivAt
      (fun x : ℝ ↦ δ * Real.sin x * Real.sin (2 * π * z.2) ^ 2 * Real.sin (π * z.2))
      (δ * Real.cos z.1 * Real.sin (2 * π * z.2) ^ 2 * Real.sin (π * z.2)) z.1 := by
    have h2' :=
      (((Real.hasDerivAt_sin z.1).const_mul δ).mul_const (Real.sin (2 * π * z.2) ^ 2)).mul_const
        (Real.sin (π * z.2))
    exact h2'
  exact (h1.add h2).deriv

/-- Evaluate the vertical definite integral
$\int_0^{1/2} \sin^2(2\pi \xi) \sin(\pi \xi) \, d\xi = \frac{8}{15 \pi}$. -/
theorem integral_sin_two_pi_sq_mul_sin_pi_half :
    (∫ ξ in (0 : ℝ)..(1 / 2 : ℝ), Real.sin (2 * π * ξ) ^ 2 * Real.sin (π * ξ)) =
      8 / (15 * π) := by
  let F : ℝ → ℝ := fun ξ ↦
    (4 / π) * (-Real.cos (π * ξ) ^ 3 / 3 + Real.cos (π * ξ) ^ 5 / 5)
  have hpi : π ≠ 0 := pi_ne_zero
  have hderiv : ∀ ξ ∈ uIcc (0 : ℝ) (1 / 2 : ℝ),
      HasDerivAt F (Real.sin (2 * π * ξ) ^ 2 * Real.sin (π * ξ)) ξ := by
    intro ξ _
    have hlin : HasDerivAt (fun t : ℝ ↦ π * t) π ξ := by
      simpa using (hasDerivAt_id ξ).const_mul π
    have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos (π * t)) (-Real.sin (π * ξ) * π) ξ :=
      (Real.hasDerivAt_cos (π * ξ)).comp ξ hlin
    have hpow3 : HasDerivAt (fun t : ℝ ↦ Real.cos (π * t) ^ 3)
        (((3 : ℕ) : ℝ) * Real.cos (π * ξ) ^ (3 - 1) * (-Real.sin (π * ξ) * π)) ξ :=
      hcos.pow 3
    have hpow5 : HasDerivAt (fun t : ℝ ↦ Real.cos (π * t) ^ 5)
        (((5 : ℕ) : ℝ) * Real.cos (π * ξ) ^ (5 - 1) * (-Real.sin (π * ξ) * π)) ξ :=
      hcos.pow 5
    have hcomb := ((hpow3.neg.div_const 3).add (hpow5.div_const 5)).const_mul (4 / π)
    refine hcomb.congr_deriv ?_
    have hsin2 : Real.sin (2 * π * ξ) = 2 * Real.sin (π * ξ) * Real.cos (π * ξ) := by
      have h2 : 2 * π * ξ = 2 * (π * ξ) := by ring
      rw [h2, Real.sin_two_mul]
    have hsc : Real.sin (π * ξ) ^ 2 = 1 - Real.cos (π * ξ) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (π * ξ)]
    rw [hsin2]
    push_cast
    calc
      (4 / π) * (-(3 * Real.cos (π * ξ) ^ (3 - 1) * (-Real.sin (π * ξ) * π)) / 3 +
          (5 * Real.cos (π * ξ) ^ (5 - 1) * (-Real.sin (π * ξ) * π)) / 5)
        = (4 / π) * π * (1 - Real.cos (π * ξ) ^ 2) *
            Real.cos (π * ξ) ^ 2 * Real.sin (π * ξ) := by ring
      _ = 4 * Real.sin (π * ξ) ^ 2 * Real.cos (π * ξ) ^ 2 * Real.sin (π * ξ) := by
        rw [div_mul_cancel₀ 4 hpi, hsc]
      _ = (2 * Real.sin (π * ξ) * Real.cos (π * ξ)) ^ 2 * Real.sin (π * ξ) := by ring
  have hint : IntervalIntegrable
      (fun ξ : ℝ ↦ Real.sin (2 * π * ξ) ^ 2 * Real.sin (π * ξ)) volume 0 (1 / 2 : ℝ) :=
    (by fun_prop : Continuous fun ξ : ℝ ↦
      Real.sin (2 * π * ξ) ^ 2 * Real.sin (π * ξ)).intervalIntegrable 0 (1 / 2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hhalf : π * (1 / 2 : ℝ) = π / 2 := by ring
  simp only [F, hhalf, Real.cos_pi_div_two, mul_zero, Real.cos_zero]
  ring

/-- At the interior global maximum $\overline{z}_0 = (\pi, 1 / 2) \in \Omega$, the nonlocal operator
$Tu_0(\pi, 1 / 2)$ does not vanish:
$$Tu_0(\pi, 1 / 2) = -\frac{8 \delta}{15 \pi}.$$ -/
theorem nonlocalT_betaCounterexampleDatum_at_max (δ : ℝ) :
    nonlocalT (betaCounterexampleDatum δ) (π, (1 / 2 : ℝ)) = -(8 * δ) / (15 * π) := by
  rw [nonlocalT_def]
  have hfun : (fun ξ : ℝ ↦ partX (betaCounterexampleDatum δ) (π, ξ)) =
      fun ξ : ℝ ↦ (-δ) * (Real.sin (2 * π * ξ) ^ 2 * Real.sin (π * ξ)) := by
    ext ξ
    rw [partX_betaCounterexampleDatum]
    simp only [Real.sin_pi, zero_mul, zero_add, Real.cos_pi]
    ring
  rw [hfun, intervalIntegral.integral_const_mul, integral_sin_two_pi_sq_mul_sin_pi_half]
  ring

/-- The Laplacian of `betaCounterexampleDatum δ` at the interior maximum
$\overline{z}_0 = (\pi, 1 / 2)$ is $-(1 + \pi^2) < 0$. -/
theorem laplacian2D_betaCounterexampleDatum_at_max (δ : ℝ) :
    laplacian2D (betaCounterexampleDatum δ) (π, (1 / 2 : ℝ)) = -(1 + π ^ 2) := by
  rw [laplacian2D_def, partXX_def, partYY_def]
  have h1 : π * (1 / 2 : ℝ) = π / 2 := by ring
  have h2 : 2 * π * (1 / 2 : ℝ) = π := by ring
  have hxx : partX (partX (betaCounterexampleDatum δ)) (π, (1 / 2 : ℝ)) = -1 := by
    rw [partX_def]
    have hfun : (fun x : ℝ ↦ partX (betaCounterexampleDatum δ) (x, (1 / 2 : ℝ))) =
        fun x : ℝ ↦ Real.sin x := by
      ext x
      rw [partX_betaCounterexampleDatum]
      dsimp only
      rw [h1, h2, Real.sin_pi_div_two, Real.sin_pi]
      ring
    rw [hfun, Real.deriv_sin, Real.cos_pi]
  have hy_slice : (fun y : ℝ ↦ betaCounterexampleDatum δ (π, y)) =
      fun y : ℝ ↦ Real.sin (π * y) := by
    ext y
    simp [betaCounterexampleDatum]
  have hy_deriv : ∀ y : ℝ, partY (betaCounterexampleDatum δ) (π, y) =
      π * Real.cos (π * y) := by
    intro y
    rw [partY_def, hy_slice]
    have hlin : HasDerivAt (fun t : ℝ ↦ π * t) π y := by
      simpa using (hasDerivAt_id y).const_mul π
    have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (π * t)) (Real.cos (π * y) * π) y :=
      (Real.hasDerivAt_sin (π * y)).comp y hlin
    rw [hsin.deriv]
    ring
  have hyy : partY (partY (betaCounterexampleDatum δ)) (π, (1 / 2 : ℝ)) = -(π ^ 2) := by
    rw [partY_def]
    have hfun2 : (fun y : ℝ ↦ partY (betaCounterexampleDatum δ) (π, y)) =
        fun y : ℝ ↦ π * Real.cos (π * y) := funext hy_deriv
    rw [hfun2]
    have hlin : HasDerivAt (fun t : ℝ ↦ π * t) π (1 / 2 : ℝ) := by
      simpa using (hasDerivAt_id (1 / 2 : ℝ)).const_mul π
    have hcos : HasDerivAt (fun t : ℝ ↦ π * Real.cos (π * t))
        (π * (-Real.sin (π * (1 / 2 : ℝ)) * π)) (1 / 2 : ℝ) :=
      ((Real.hasDerivAt_cos (π * (1 / 2 : ℝ))).comp (1 / 2 : ℝ) hlin).const_mul π
    rw [hcos.deriv, h1, Real.sin_pi_div_two]
    ring
  rw [hxx, hyy]
  ring

/-- **Counterexample to the unconditional pointwise maximum principle when $\beta \ne 0$**
(`main.tex`:278–283 & Theorem 1):
For every nonzero parameter $\beta \ne 0$, there exist physical parameters $\mu > 0$, $\alpha \le 0$
and a smooth, horizontally $2\pi$-periodic, Dirichlet-boundary, zero-mean initial datum $u_0$ on
$\Omega$ attaining its strict positive global maximum $M(0) = u_0(\pi, 1 / 2) = 1$ at the interior
point $\overline{z}_0 = (\pi, 1 / 2) \in \Omega$, such that the PDE right-hand side at
$\overline{z}_0$,
$$\mu \Delta u_0(\overline{z}_0) + \alpha u_0(\overline{z}_0) - \beta Tu_0(\overline{z}_0) > 0,$$
is strictly positive, violating $M'(0) \le 0$. -/
theorem pointwise_max_deriv_pos_when_beta_ne_zero {β : ℝ} (hβ : β ≠ 0) :
    ∃ (μ α : ℝ) (u₀ : ℝ × ℝ → ℝ),
      0 < μ ∧ α ≤ 0 ∧
      IsXPeriodic u₀ ∧ HasChannelDirichletBC u₀ ∧ HasZeroMean u₀ ∧
      IsMaxOn u₀ closedChannelDomain (π, (1 / 2 : ℝ)) ∧
      u₀ (π, (1 / 2 : ℝ)) = 1 ∧
      0 < μ * laplacian2D u₀ (π, (1 / 2 : ℝ)) + α * u₀ (π, (1 / 2 : ℝ)) -
        β * nonlocalT u₀ (π, (1 / 2 : ℝ)) := by
  let δ : ℝ := if 0 < β then (1 / 4 : ℝ) else -(1 / 4 : ℝ)
  have hδ : |δ| ≤ 1 / 4 := by
    dsimp [δ]
    split_ifs <;> norm_num
  have hβδ_pos : 0 < β * δ := by
    dsimp [δ]
    split_ifs with hpos
    · linarith
    · have hneg : β < 0 := lt_of_le_of_ne (not_lt.mp hpos) hβ
      linarith
  have hpi : 0 < π := pi_pos
  have hterm_pos : 0 < (8 * (β * δ)) / (15 * π) := by
    positivity
  let μ : ℝ := ((8 * (β * δ)) / (15 * π)) / (2 * (1 + π ^ 2))
  have hμ_pos : 0 < μ := by
    dsimp [μ]
    positivity
  refine ⟨μ, 0, betaCounterexampleDatum δ, hμ_pos, le_rfl,
    isXPeriodic_betaCounterexampleDatum δ,
    hasChannelDirichletBC_betaCounterexampleDatum δ,
    hasZeroMean_betaCounterexampleDatum δ,
    betaCounterexampleDatum_isMaxOn hδ,
    betaCounterexampleDatum_at_maxPoint δ, ?_⟩
  rw [laplacian2D_betaCounterexampleDatum_at_max, betaCounterexampleDatum_at_maxPoint,
    nonlocalT_betaCounterexampleDatum_at_max]
  have h1pi2 : 1 + π ^ 2 ≠ 0 := by positivity
  have hcalc :
      μ * -(1 + π ^ 2) + 0 * 1 - β * (-(8 * δ) / (15 * π)) =
        (8 * (β * δ)) / (15 * π) / 2 := by
    dsimp [μ]
    field_simp
    ring
  rw [hcalc]
  linarith

/-! ### Counterexample 2: Fourier–Sine Nonlocal Operator Formula (`main.tex`:391) -/

/-- The single real Fourier–sine mode $u(x, y) = \sin x \sin(\pi y)$ on $\Omega$. -/
noncomputable def sineModeDatum (z : ℝ × ℝ) : ℝ :=
  Real.sin z.1 * Real.sin (π * z.2)

theorem sineModeDatum_def (z : ℝ × ℝ) :
    sineModeDatum z = Real.sin z.1 * Real.sin (π * z.2) := by
  rfl

/-- `sineModeDatum` is $2\pi$-periodic in $x$, vanishes on $\partial \Omega$, and has zero mean on
$\Omega$. -/
theorem sineModeDatum_properties :
    IsXPeriodic sineModeDatum ∧ HasChannelDirichletBC sineModeDatum ∧
      HasZeroMean sineModeDatum := by
  refine ⟨?_, ?_, ?_⟩
  · rw [isXPeriodic_iff]
    intro x y
    simp [sineModeDatum, Real.sin_add_two_pi]
  · rw [hasChannelDirichletBC_iff]
    intro x
    simp [sineModeDatum]
  · rw [hasZeroMean_iff, channelIntegral_def]
    have hinner : ∀ x : ℝ,
        (∫ y in (0 : ℝ)..1, sineModeDatum (x, y)) =
          (∫ y in (0 : ℝ)..1, Real.sin (π * y)) * Real.sin x := by
      intro x
      simp only [sineModeDatum, intervalIntegral.integral_const_mul, mul_comm]
    simp_rw [hinner, intervalIntegral.integral_const_mul, integral_sin]
    simp

/-- Horizontal partial derivative of `sineModeDatum`:
$$\partial_x (\sin x \sin(\pi y)) = \cos x \sin(\pi y).$$ -/
theorem partX_sineModeDatum (z : ℝ × ℝ) :
    partX sineModeDatum z = Real.cos z.1 * Real.sin (π * z.2) := by
  rw [partX_def]
  have h : HasDerivAt (fun x : ℝ ↦ Real.sin x * Real.sin (π * z.2))
      (Real.cos z.1 * Real.sin (π * z.2)) z.1 :=
    (Real.hasDerivAt_sin z.1).mul_const (Real.sin (π * z.2))
  exact h.deriv

/-- Explicit formula for $T(\sin x \sin(\pi y))$ on $\Omega$:
$$T(\sin x \sin(\pi y))(x, y) = \frac{\cos x}{\pi} (1 - \cos(\pi y)).$$ -/
theorem nonlocalT_sineModeDatum_eq (z : ℝ × ℝ) :
    nonlocalT sineModeDatum z = (Real.cos z.1 / π) * (1 - Real.cos (π * z.2)) := by
  rw [nonlocalT_def]
  have hfun : (fun ξ : ℝ ↦ partX sineModeDatum (z.1, ξ)) =
      fun ξ : ℝ ↦ Real.cos z.1 * Real.sin (π * ξ) := by
    ext ξ
    exact partX_sineModeDatum (z.1, ξ)
  rw [hfun, intervalIntegral.integral_const_mul]
  let F : ℝ → ℝ := fun ξ ↦ -Real.cos (π * ξ) / π
  have hpi : π ≠ 0 := pi_ne_zero
  have hderiv : ∀ ξ ∈ uIcc (0 : ℝ) z.2, HasDerivAt F (Real.sin (π * ξ)) ξ := by
    intro ξ _
    have hlin : HasDerivAt (fun t : ℝ ↦ π * t) π ξ := by
      simpa using (hasDerivAt_id ξ).const_mul π
    have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos (π * t)) (-Real.sin (π * ξ) * π) ξ :=
      (Real.hasDerivAt_cos (π * ξ)).comp ξ hlin
    have hF : HasDerivAt F (-(-Real.sin (π * ξ) * π) / π) ξ :=
      hcos.neg.div_const π
    refine hF.congr_deriv ?_
    field_simp
  have hint : IntervalIntegrable (fun ξ : ℝ ↦ Real.sin (π * ξ)) volume 0 z.2 :=
    (by fun_prop : Continuous fun ξ : ℝ ↦ Real.sin (π * ξ)).intervalIntegrable 0 z.2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F, mul_zero, Real.cos_zero]
  ring

/-- **Counterexample to the diagonal Fourier–sine formula for $Tu$** (`main.tex`:391):
At the top boundary $y = 1$ and $x = 0$, $T(\sin x \sin(\pi y))(0, 1) = \frac{2}{\pi} \ne 0$,
whereas every function synthesized from an absolutely summable Fourier–sine series
`fourierSineSeries uhat` in $\tilde{\mathcal{A}}^0(\Omega)$ vanishes identically at $y = 1$. -/
theorem nonlocalT_sineModeDatum_top_boundary_ne_zero :
    nonlocalT sineModeDatum (0, 1) = 2 / π ∧
    nonlocalT sineModeDatum (0, 1) ≠ 0 ∧
    ∀ uhat : SineFourierMode → ℂ, (fourierSineSeries uhat (0, 1)).re = 0 := by
  have hval : nonlocalT sineModeDatum (0, 1) = 2 / π := by
    rw [nonlocalT_sineModeDatum_eq]
    simp only [Real.cos_zero, mul_one, Real.cos_pi]
    ring
  refine ⟨hval, ?_, ?_⟩
  · rw [hval]
    exact div_ne_zero two_ne_zero pi_ne_zero
  · intro uhat
    rw [fourierSineSeries_at_y_one]
    rfl

/-! ### Intended-Domain Non-Vacuity: Explicit Non-Trivial Global Classical Solution -/

/-- Explicit non-trivial global classical solution family on $\Omega = (0, 2\pi) \times (0, 1)$:
$$u(t, x, y) = A e^{-(4\pi^2 \mu - \alpha) t} \sin(2\pi y).$$
Because the vertical wavenumber $m = 2$ is even, $\int_0^1 \sin(2\pi y) \, dy = 0$, so this family
is horizontally $2\pi$-periodic, satisfies the homogeneous Dirichlet boundary condition on
$\partial \Omega$, has zero spatial mean on $\Omega$, and solves the full nonlinear atmospheric
wave PDE `\label{eq:new31}` globally in time for all parameters $\mu, \alpha, \beta \in \mathbb{R}$.
-/
noncomputable def verticalShearSolution (μ α A : ℝ) (t : ℝ) (z : ℝ × ℝ) : ℝ :=
  A * Real.exp (-(4 * π ^ 2 * μ - α) * t) * Real.sin (2 * π * z.2)

theorem verticalShearSolution_def (μ α A : ℝ) (t : ℝ) (z : ℝ × ℝ) :
    verticalShearSolution μ α A t z =
      A * Real.exp (-(4 * π ^ 2 * μ - α) * t) * Real.sin (2 * π * z.2) := by
  rfl

/-- Horizontal partial derivative of `verticalShearSolution` vanishes identically. -/
theorem partX_verticalShearSolution (μ α A t : ℝ) (z : ℝ × ℝ) :
    partX (verticalShearSolution μ α A t) z = 0 := by
  rw [partX_def]
  simp [verticalShearSolution]

/-- Second horizontal partial derivative of `verticalShearSolution` vanishes identically. -/
theorem partXX_verticalShearSolution (μ α A t : ℝ) (z : ℝ × ℝ) :
    partXX (verticalShearSolution μ α A t) z = 0 := by
  rw [partXX_def]
  have h : partX (verticalShearSolution μ α A t) = fun _ ↦ 0 :=
    funext (partX_verticalShearSolution μ α A t)
  rw [h, partX_zero]

/-- The nonlocal operator $T$ applied to `verticalShearSolution` vanishes identically. -/
theorem nonlocalT_verticalShearSolution (μ α A t : ℝ) (z : ℝ × ℝ) :
    nonlocalT (verticalShearSolution μ α A t) z = 0 := by
  rw [nonlocalT_def]
  simp [partX_verticalShearSolution]

/-- Vertical partial derivative of `verticalShearSolution`. -/
theorem partY_verticalShearSolution (μ α A t : ℝ) (z : ℝ × ℝ) :
    partY (verticalShearSolution μ α A t) z =
      2 * π * A * Real.exp (-(4 * π ^ 2 * μ - α) * t) * Real.cos (2 * π * z.2) := by
  rw [partY_def]
  have hfun : (fun y : ℝ ↦ verticalShearSolution μ α A t (z.1, y)) =
      fun y : ℝ ↦ (A * Real.exp (-(4 * π ^ 2 * μ - α) * t)) * Real.sin (2 * π * y) := by
    ext y
    rfl
  rw [hfun]
  have hlin : HasDerivAt (fun y : ℝ ↦ 2 * π * y) (2 * π) z.2 := by
    simpa using (hasDerivAt_id z.2).const_mul (2 * π)
  have hsin : HasDerivAt (fun y : ℝ ↦ Real.sin (2 * π * y))
      (Real.cos (2 * π * z.2) * (2 * π)) z.2 :=
    (Real.hasDerivAt_sin (2 * π * z.2)).comp z.2 hlin
  have hmul := hsin.const_mul (A * Real.exp (-(4 * π ^ 2 * μ - α) * t))
  rw [hmul.deriv]
  ring

/-- Second vertical partial derivative of `verticalShearSolution`:
$$\partial_{yy} u(t, z) = -4\pi^2 u(t, z).$$ -/
theorem partYY_verticalShearSolution (μ α A t : ℝ) (z : ℝ × ℝ) :
    partYY (verticalShearSolution μ α A t) z =
      -(4 * π ^ 2) * verticalShearSolution μ α A t z := by
  rw [partYY_def, partY_def]
  have hfun : (fun y : ℝ ↦ partY (verticalShearSolution μ α A t) (z.1, y)) =
      fun y : ℝ ↦ (2 * π * A * Real.exp (-(4 * π ^ 2 * μ - α) * t)) * Real.cos (2 * π * y) := by
    ext y
    exact partY_verticalShearSolution μ α A t (z.1, y)
  rw [hfun]
  have hlin : HasDerivAt (fun y : ℝ ↦ 2 * π * y) (2 * π) z.2 := by
    simpa using (hasDerivAt_id z.2).const_mul (2 * π)
  have hcos : HasDerivAt (fun y : ℝ ↦ Real.cos (2 * π * y))
      (-Real.sin (2 * π * z.2) * (2 * π)) z.2 :=
    (Real.hasDerivAt_cos (2 * π * z.2)).comp z.2 hlin
  have hmul := hcos.const_mul (2 * π * A * Real.exp (-(4 * π ^ 2 * μ - α) * t))
  rw [hmul.deriv, verticalShearSolution_def]
  ring

/-- Time derivative of `verticalShearSolution`:
$$\partial_t u(t, z) = -(4\pi^2 \mu - \alpha) u(t, z).$$ -/
theorem partT_verticalShearSolution (μ α A t : ℝ) (z : ℝ × ℝ) :
    partT (verticalShearSolution μ α A) t z =
      -(4 * π ^ 2 * μ - α) * verticalShearSolution μ α A t z := by
  rw [partT_def]
  let c : ℝ := -(4 * π ^ 2 * μ - α)
  have hlin : HasDerivAt (fun s : ℝ ↦ c * s) c t := by
    simpa using (hasDerivAt_id t).const_mul c
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (c * s))
      (Real.exp (c * t) * c) t :=
    (Real.hasDerivAt_exp (c * t)).comp t hlin
  have hmul : HasDerivAt (fun s : ℝ ↦ verticalShearSolution μ α A s z)
      (A * (Real.exp (c * t) * c) * Real.sin (2 * π * z.2)) t := by
    simpa [verticalShearSolution, c, mul_assoc] using
      (hexp.const_mul A).mul_const (Real.sin (2 * π * z.2))
  rw [hmul.deriv, verticalShearSolution_def]
  dsimp [c]
  ring

/-- `verticalShearSolution` is a genuine non-trivial zero-mean classical solution of the
atmospheric wave model `\label{eq:new31}`–`\label{bc:3}` for any $A \ne 0$. -/
theorem verticalShearSolution_isAtmosphericWaveSolution (μ α β A : ℝ) (hA : A ≠ 0) :
    IsAtmosphericWaveSolution μ α β (verticalShearSolution μ α A 0)
      (verticalShearSolution μ α A) ∧
    HasZeroMean (verticalShearSolution μ α A 0) ∧
    verticalShearSolution μ α A 0 (π, (1 / 4 : ℝ)) = A ∧
    verticalShearSolution μ α A 0 (π, (1 / 4 : ℝ)) ≠ 0 := by
  have hval : verticalShearSolution μ α A 0 (π, (1 / 4 : ℝ)) = A := by
    rw [verticalShearSolution_def]
    dsimp only
    have hq : 2 * π * (1 / 4 : ℝ) = π / 2 := by ring
    rw [hq, mul_zero, Real.exp_zero, Real.sin_pi_div_two]
    ring
  refine ⟨?_, ?_, hval, ?_⟩
  · refine
      { init := fun _ ↦ rfl
        xPeriodic := fun t _ ↦ by
          rw [isXPeriodic_iff]
          intro x y
          simp [verticalShearSolution]
        dirichletBC := fun t _ ↦ by
          rw [hasChannelDirichletBC_iff]
          intro x
          simp [verticalShearSolution]
        spatialSmooth := fun t _ ↦ by
          unfold verticalShearSolution
          fun_prop
        timeDifferentiable := fun z t _ ↦ by
          have hlin : DifferentiableAt ℝ (fun s : ℝ ↦ -(4 * π ^ 2 * μ - α) * s) t := by
            fun_prop
          unfold verticalShearSolution
          fun_prop
        continuous_partT := by
          have hfun : (fun p : ℝ × (ℝ × ℝ) ↦ partT (verticalShearSolution μ α A) p.1 p.2) =
              fun p : ℝ × (ℝ × ℝ) ↦
                -(4 * π ^ 2 * μ - α) *
                  (A * Real.exp (-(4 * π ^ 2 * μ - α) * p.1) * Real.sin (2 * π * p.2.2)) := by
            ext p
            rw [partT_verticalShearSolution, verticalShearSolution_def]
          rw [hfun]
          fun_prop
        pde := fun t _ z _ ↦ by
          rw [partT_verticalShearSolution, partX_verticalShearSolution,
            nonlocalT_verticalShearSolution, laplacian2D_def,
            partXX_verticalShearSolution, partYY_verticalShearSolution]
          ring }
  · rw [hasZeroMean_iff, channelIntegral_def]
    have hiy : (∫ y in (0 : ℝ)..1, Real.sin (2 * π * y)) = 0 := by
      let F : ℝ → ℝ := fun y ↦ -Real.cos (2 * π * y) / (2 * π)
      have h2pi : 2 * π ≠ 0 := by positivity
      have hderiv : ∀ y ∈ uIcc (0 : ℝ) 1, HasDerivAt F (Real.sin (2 * π * y)) y := by
        intro y _
        have hlin : HasDerivAt (fun t : ℝ ↦ 2 * π * t) (2 * π) y := by
          simpa using (hasDerivAt_id y).const_mul (2 * π)
        have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos (2 * π * t))
            (-Real.sin (2 * π * y) * (2 * π)) y :=
          (Real.hasDerivAt_cos (2 * π * y)).comp y hlin
        refine (hcos.neg.div_const (2 * π)).congr_deriv ?_
        field_simp
      have hint : IntervalIntegrable (fun y : ℝ ↦ Real.sin (2 * π * y)) volume 0 1 :=
        (by fun_prop : Continuous fun y : ℝ ↦ Real.sin (2 * π * y)).intervalIntegrable 0 1
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
      simp [F]
    have hinner : ∀ x : ℝ,
        (∫ y in (0 : ℝ)..1, verticalShearSolution μ α A 0 (x, y)) = 0 := by
      intro x
      simp only [verticalShearSolution, mul_zero, Real.exp_zero, mul_one,
        intervalIntegral.integral_const_mul, hiy]
    simp_rw [hinner, intervalIntegral.integral_zero]
  · rw [hval]
    exact hA

end Papers.arxiv_2401_09564
