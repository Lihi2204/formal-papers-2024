module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haojie Hou, Xicheng Zhang, "Heat kernel
   estimates for nonlocal kinetic operators", arXiv:2410.18614,
   https://arxiv.org/abs/2410.18614. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2410_18614/README.md.
-/

public import Papers.arxiv_2410_18614.HeatKernelBasics

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# Fourier Symbol Representations of the Nonlocal Kinetic Operators

Quadratic Lévy-exponent growth bounds, time-monotonicity of $\mathrm{Re}\,\phi_\nu(t, w)$, and
Fourier-integral formulas for $\mathscr{K}_\nu$ and $\mathscr{K}_\nu^*$ acting on the kinetic
transition density $p_t^\nu(z_0, z)$ for Haojie Hou and Xicheng Zhang, *"Heat kernel estimates for
nonlocal kinetic operators"* (`arXiv:2410.18614`), proved in Lean with standard Lean axioms.

## Main declarations

* `norm_kineticLevyExponent_le`: quadratic bound $\|\psi_\nu(\zeta)\| \le C_\nu (\|\zeta\|^2 + 1)$.
* `re_kineticFourierExponent_mono_time`: monotonicity of $t \mapsto \mathrm{Re}\,\phi_\nu(t, w)$.
* `kineticOperator_kineticTransitionDensity_eq`: Fourier representation of $\mathscr{K}_\nu$ on
  $y \mapsto p_t^\nu(y, z)$.
* `dualKineticOperator_kineticTransitionDensity_eq`: Fourier representation of $\mathscr{K}_\nu^*$
  on $z \mapsto p_t^\nu(z_0, z)$.

## Source correspondence

* `Heat-Kernel-Estimate-11.18.tex`:
  * Section 1.1: nonlocal kinetic operators $\mathscr{K}_\nu$ (`L258`) and $\mathscr{K}_\nu^*$
    (`L270`) on $p_t^\nu(z_0, z)$.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal FourierTransform Nat NNReal Real RealInnerProductSpace Topology

namespace Papers.arxiv_2410_18614

section KineticHeatKernelOperators

variable {d : ℕ}
local notation "Ed" => EuclideanSpace ℝ (Fin d)

/-! ### Quadratic Lévy-integrand bounds and time monotonicity of $\mathrm{Re}\,\phi_\nu$ -/

private lemma norm_one_sub_cexp_I_mul_le_abs (θ : ℝ) :
    ‖1 - Complex.exp (Complex.I * (θ : ℂ))‖ ≤ |θ| := by
  have hftc : Complex.exp (Complex.I * (θ : ℂ)) - 1 =
      ∫ u in (0 : ℝ)..θ, Complex.I * Complex.exp (Complex.I * (u : ℂ)) := by
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) θ,
        HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ)))
          (Complex.I * Complex.exp (Complex.I * (u : ℂ))) u := fun u _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ Complex.I * (s : ℂ)) Complex.I u := by
        simpa [mul_one] using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul Complex.I
      exact (Complex.hasDerivAt_exp (Complex.I * (u : ℂ))).comp u h1 |>.congr_deriv (mul_comm _ _)
    have hcont : Continuous (fun u : ℝ ↦ Complex.I * Complex.exp (Complex.I * (u : ℂ))) := by
      fun_prop
    simpa [Complex.exp_zero] using
      (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 θ)).symm
  rw [norm_sub_rev, hftc]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) fun u _ ↦ ?_).trans ?_
  · rw [norm_mul, Complex.norm_I, one_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  · simp

private lemma norm_one_sub_cexp_I_mul_add_I_mul_le_sq (θ : ℝ) :
    ‖1 - Complex.exp (Complex.I * (θ : ℂ)) + Complex.I * (θ : ℂ)‖ ≤ θ ^ 2 := by
  have hftc : Complex.exp (Complex.I * (θ : ℂ)) - 1 - Complex.I * (θ : ℂ) =
      ∫ u in (0 : ℝ)..θ, Complex.I * (Complex.exp (Complex.I * (u : ℂ)) - 1) := by
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) θ,
        HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ)) - 1 - Complex.I * (s : ℂ))
          (Complex.I * (Complex.exp (Complex.I * (u : ℂ)) - 1)) u := fun u _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ Complex.I * (s : ℂ)) Complex.I u := by
        simpa [mul_one] using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul Complex.I
      have h2 := ((Complex.hasDerivAt_exp (Complex.I * (u : ℂ))).comp u h1).sub_const 1
      refine (h2.sub h1).congr_deriv ?_
      ring
    have hcont : Continuous (fun u : ℝ ↦
        Complex.I * (Complex.exp (Complex.I * (u : ℂ)) - 1)) := by fun_prop
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
      (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 θ)).symm
  have heq : 1 - Complex.exp (Complex.I * (θ : ℂ)) + Complex.I * (θ : ℂ) =
      -(Complex.exp (Complex.I * (θ : ℂ)) - 1 - Complex.I * (θ : ℂ)) := by ring
  rw [heq, norm_neg, hftc]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := |θ|) fun u hu ↦ ?_).trans ?_
  · rw [norm_mul, Complex.norm_I, one_mul, norm_sub_rev]
    refine (norm_one_sub_cexp_I_mul_le_abs u).trans ?_
    rcases le_or_gt 0 θ with hθ | hθ
    · rw [Set.uIoc_of_le hθ] at hu
      rw [abs_of_pos hu.1, abs_of_nonneg hθ]; exact hu.2
    · rw [Set.uIoc_of_ge hθ.le] at hu
      rw [abs_of_nonpos hu.2, abs_of_neg hθ]; linarith [hu.1]
  · simp [sq]

private lemma norm_levyIntegrand_le (ζ x : Ed) :
    ‖1 - Complex.exp (Complex.I * (⟪ζ, x⟫ : ℂ)) +
        (closedBall (0 : Ed) 1).indicator (fun y ↦ Complex.I * (⟪ζ, y⟫ : ℂ)) x‖ ≤
      2 * (‖ζ‖ ^ 2 + 1) * min 1 (‖x‖ ^ 2) := by
  by_cases hx : x ∈ closedBall (0 : Ed) 1
  · have hx1 : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hx
    have hmin : min (1 : ℝ) (‖x‖ ^ 2) = ‖x‖ ^ 2 :=
      min_eq_right (by nlinarith [norm_nonneg x])
    rw [Set.indicator_of_mem hx, hmin]
    have h1 := norm_one_sub_cexp_I_mul_add_I_mul_le_sq ⟪ζ, x⟫
    have hcs : ⟪ζ, x⟫ ^ 2 ≤ ‖ζ‖ ^ 2 * ‖x‖ ^ 2 := by
      have h := abs_real_inner_le_norm ζ x
      nlinarith [abs_nonneg ⟪ζ, x⟫, sq_abs ⟪ζ, x⟫, norm_nonneg ζ, norm_nonneg x]
    nlinarith [sq_nonneg ‖x‖, sq_nonneg ‖ζ‖]
  · have hx1 : 1 < ‖x‖ := by simpa [Metric.mem_closedBall, not_le] using hx
    have hmin : min (1 : ℝ) (‖x‖ ^ 2) = 1 := min_eq_left (by nlinarith)
    rw [Set.indicator_of_notMem hx, add_zero, hmin, mul_one]
    have h2 : ‖1 - Complex.exp (Complex.I * (⟪ζ, x⟫ : ℂ))‖ ≤ 2 := by
      calc ‖1 - Complex.exp (Complex.I * (⟪ζ, x⟫ : ℂ))‖
          ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (Complex.I * (⟪ζ, x⟫ : ℂ))‖ := norm_sub_le _ _
        _ = 2 := by
            rw [norm_one, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
            norm_num
    nlinarith [sq_nonneg ‖ζ‖]

private lemma integrable_fullLevyIntegrand {ν : Measure Ed} (hν : IsLevyMeasure ν) (ζ : Ed) :
    Integrable (fun x : Ed ↦ 1 - Complex.exp (Complex.I * (⟪ζ, x⟫ : ℂ)) +
      (closedBall (0 : Ed) 1).indicator (fun y ↦ Complex.I * (⟪ζ, y⟫ : ℂ)) x) ν :=
  (hν.integrable_min_one_norm_sq.const_mul (2 * (‖ζ‖ ^ 2 + 1))).mono'
    (((by fun_prop : Measurable fun x : Ed ↦ 1 - Complex.exp (Complex.I * (⟪ζ, x⟫ : ℂ))).add
      ((by fun_prop : Measurable fun y : Ed ↦ Complex.I * (⟪ζ, y⟫ : ℂ)).indicator
        measurableSet_closedBall)).aestronglyMeasurable)
    (ae_of_all _ fun x ↦ norm_levyIntegrand_le ζ x)

/-- Quadratic growth bound $\|\psi_\nu(\zeta)\| \le C_\nu (\|\zeta\|^2 + 1)$ for any Lévy measure
$\nu$. -/
theorem norm_kineticLevyExponent_le {ν : Measure Ed} (hν : IsLevyMeasure ν) (ζ : Ed) :
    ‖kineticLevyExponent ν ζ‖ ≤
      2 * (∫ x : Ed, min 1 (‖x‖ ^ 2) ∂ν) * (‖ζ‖ ^ 2 + 1) := by
  rw [kineticLevyExponent_def]
  calc ‖∫ x : Ed, (1 - Complex.exp (Complex.I * (⟪ζ, x⟫ : ℂ)) +
          (closedBall (0 : Ed) 1).indicator (fun y ↦ Complex.I * (⟪ζ, y⟫ : ℂ)) x) ∂ν‖
      ≤ ∫ x : Ed, ‖1 - Complex.exp (Complex.I * (⟪ζ, x⟫ : ℂ)) +
          (closedBall (0 : Ed) 1).indicator (fun y ↦ Complex.I * (⟪ζ, y⟫ : ℂ)) x‖ ∂ν :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ x : Ed, (2 * (‖ζ‖ ^ 2 + 1)) * min 1 (‖x‖ ^ 2) ∂ν :=
        integral_mono (integrable_fullLevyIntegrand hν ζ).norm
          (hν.integrable_min_one_norm_sq.const_mul _) fun x ↦ norm_levyIntegrand_le ζ x
    _ = 2 * (∫ x : Ed, min 1 (‖x‖ ^ 2) ∂ν) * (‖ζ‖ ^ 2 + 1) := by
        rw [integral_const_mul]; ring

/-- Monotonicity of $t \mapsto \mathrm{Re}\,\phi_\nu(t, w)$ for any Lévy measure $\nu$:
$\mathrm{Re}\,\phi_\nu(t_1, w) \le \mathrm{Re}\,\phi_\nu(t_2, w)$ whenever $t_1 \le t_2$. -/
theorem re_kineticFourierExponent_mono_time {ν : Measure Ed} (hν : IsLevyMeasure ν)
    {t₁ t₂ : ℝ} (ht₁₂ : t₁ ≤ t₂) (w : PhaseSpace d) :
    (kineticFourierExponent ν t₁ w).re ≤ (kineticFourierExponent ν t₂ w).re := by
  have hcont : Continuous (fun s : ℝ ↦ kineticLevyExponent ν (s • phasePos w + phaseVel w)) :=
    (continuous_kineticLevyExponent hν).comp (by fun_prop)
  have hsplit : kineticFourierExponent ν t₂ w =
      kineticFourierExponent ν t₁ w +
        ∫ s in t₁..t₂, kineticLevyExponent ν (s • phasePos w + phaseVel w) := by
    rw [kineticFourierExponent_def, kineticFourierExponent_def,
      ← intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable 0 t₁) (hcont.intervalIntegrable t₁ t₂)]
  rw [hsplit, Complex.add_re]
  have hre_comm := (Complex.reCLM.intervalIntegral_comp_comm
    (hcont.intervalIntegrable (μ := volume) t₁ t₂)).symm
  dsimp only [Function.comp_def, Complex.reCLM_apply] at hre_comm
  rw [hre_comm]
  have hnn : 0 ≤ ∫ s in t₁..t₂, (kineticLevyExponent ν (s • phasePos w + phaseVel w)).re :=
    intervalIntegral.integral_nonneg ht₁₂ fun s _ ↦ re_kineticLevyExponent_nonneg hν _
  exact le_add_of_nonneg_right hnn

/-! ### Directional spatial/velocity derivatives of `kineticHeatKernel` in Fourier form -/

private lemma hasDerivAt_kineticHeatKernel_line (hd : 1 ≤ d) {α : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ)
    {t : ℝ} (ht : 0 < t) (y h : PhaseSpace d) :
    HasDerivAt (fun r : ℝ ↦ kineticHeatKernel (stableLikeLevyMeasure α κ) t (y + r • h))
      (((2 * Real.pi) ^ (2 * d))⁻¹ *
        (∫ w : PhaseSpace d,
          (-Complex.I * (⟪w, h⟫ : ℂ)) *
            Complex.exp (-Complex.I * (⟪w, y⟫ : ℂ)) *
            Complex.exp (-kineticFourierExponent (stableLikeLevyMeasure α κ) t w)).re) 0 := by
  let ν := stableLikeLevyMeasure α κ
  have hν := isLevyMeasure_stableLikeLevyMeasure hd hα0 hα2 hκ
  have hdom_ball : (smallJumpMeasure0 α κ).restrict (closedBall (0 : Ed) 1) ≤ ν :=
    Measure.restrict_le_self.trans (by rw [smallJumpMeasure0_def]; exact Measure.restrict_le_self)
  let F : ℝ → PhaseSpace d → ℂ := fun r w ↦
    Complex.exp (-Complex.I * (⟪w, y + r • h⟫ : ℂ)) *
      Complex.exp (-kineticFourierExponent ν t w)
  let F' : ℝ → PhaseSpace d → ℂ := fun r w ↦
    (-Complex.I * (⟪w, h⟫ : ℂ)) *
      Complex.exp (-Complex.I * (⟪w, y + r • h⟫ : ℂ)) *
      Complex.exp (-kineticFourierExponent ν t w)
  let bnd : PhaseSpace d → ℝ := fun w ↦
    ‖h‖ * (‖w‖ * ‖Complex.exp (-kineticFourierExponent ν t w)‖)
  have hbnd_int : Integrable bnd volume := by
    have h1 := integrable_pow_mul_cexp_neg_kineticFourierExponent hd hα0 hα2 hκ
      zero_lt_one le_rfl hν hdom_ball ht 1
    simpa [bnd, pow_one] using h1.const_mul ‖h‖
  have hF_meas : ∀ r : ℝ, AEStronglyMeasurable (F r) volume := fun r ↦
    (((Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_id.inner continuous_const)))).mul
      (Complex.continuous_exp.comp (continuous_kineticFourierExponent hν t).neg))
      |>.measurable.aestronglyMeasurable)
  have hF_int0 : Integrable (F 0) volume := by
    refine (integrable_cexp_neg_kineticFourierExponent hd hα0 hα2 hκ zero_lt_one le_rfl
      hν hdom_ball ht).norm.mono' (hF_meas 0) (ae_of_all _ fun w ↦ ?_)
    change ‖Complex.exp (-Complex.I * (⟪w, y + (0 : ℝ) • h⟫ : ℂ)) *
        Complex.exp (-kineticFourierExponent ν t w)‖ ≤ _
    rw [norm_mul, show -Complex.I * (⟪w, y + (0 : ℝ) • h⟫ : ℂ) =
      ((-⟪w, y + (0 : ℝ) • h⟫ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
  have hF'_meas0 : AEStronglyMeasurable (F' 0) volume :=
    ((((continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_id.inner continuous_const))).mul
      (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_id.inner continuous_const))))).mul
      (Complex.continuous_exp.comp (continuous_kineticFourierExponent hν t).neg))
      |>.measurable.aestronglyMeasurable)
  have hdiff : ∀ w : PhaseSpace d, ∀ r ∈ (univ : Set ℝ), HasDerivAt (F · w) (F' r w) r := by
    intro w r _
    have hlin : HasDerivAt (fun s : ℝ ↦ -Complex.I * (⟪w, y + s • h⟫ : ℂ))
        (-Complex.I * (⟪w, h⟫ : ℂ)) r := by
      have heq : (fun s : ℝ ↦ -Complex.I * (⟪w, y + s • h⟫ : ℂ)) =
          fun s : ℝ ↦ -Complex.I * (⟪w, y⟫ : ℂ) + (s : ℂ) * (-Complex.I * (⟪w, h⟫ : ℂ)) := by
        ext s; rw [inner_add_right, real_inner_smul_right]; push_cast; ring
      rw [heq]
      simpa [one_mul] using
        ((Complex.ofRealCLM.hasDerivAt (x := r)).mul_const (-Complex.I * (⟪w, h⟫ : ℂ))).const_add
          (-Complex.I * (⟪w, y⟫ : ℂ))
    exact (((Complex.hasDerivAt_exp _).comp r hlin).mul_const
      (Complex.exp (-kineticFourierExponent ν t w))).congr_deriv (by dsimp [F']; ring)
  have hbound : ∀ w : PhaseSpace d, ∀ r ∈ (univ : Set ℝ), ‖F' r w‖ ≤ bnd w := by
    intro w r _
    change ‖(-Complex.I * (⟪w, h⟫ : ℂ)) *
        Complex.exp (-Complex.I * (⟪w, y + r • h⟫ : ℂ)) *
        Complex.exp (-kineticFourierExponent ν t w)‖ ≤
      ‖h‖ * (‖w‖ * ‖Complex.exp (-kineticFourierExponent ν t w)‖)
    rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, show -Complex.I * (⟪w, y + r • h⟫ : ℂ) =
        ((-⟪w, y + r • h⟫ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    calc |⟪w, h⟫| * ‖Complex.exp (-kineticFourierExponent ν t w)‖
        ≤ (‖w‖ * ‖h‖) * ‖Complex.exp (-kineticFourierExponent ν t w)‖ :=
          mul_le_mul_of_nonneg_right (abs_real_inner_le_norm w h) (norm_nonneg _)
      _ = ‖h‖ * (‖w‖ * ‖Complex.exp (-kineticFourierExponent ν t w)‖) := by ring
  obtain ⟨_, hd_int⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le Filter.univ_mem
    (Filter.Eventually.of_forall hF_meas) hF_int0 hF'_meas0
    (ae_of_all _ hbound) hbnd_int (ae_of_all _ hdiff)
  have hd_re : HasDerivAt (fun r : ℝ ↦ (∫ w : PhaseSpace d, F r w).re)
      (∫ w : PhaseSpace d, F' 0 w).re 0 :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hd_int
  have hfun : (fun r : ℝ ↦ kineticHeatKernel ν t (y + r • h)) =
      fun r : ℝ ↦ ((2 * Real.pi) ^ (2 * d))⁻¹ * (∫ w : PhaseSpace d, F r w).re := by
    ext r; rw [kineticHeatKernel_eq_fourier_integral]
  rw [hfun]
  refine (hd_re.const_mul (((2 * Real.pi) ^ (2 * d))⁻¹)).congr_deriv ?_
  congr 2
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  change (-Complex.I * (⟪w, h⟫ : ℂ)) *
      Complex.exp (-Complex.I * (⟪w, y + (0 : ℝ) • h⟫ : ℂ)) *
      Complex.exp (-kineticFourierExponent ν t w) = _
  rw [zero_smul, add_zero]

/-! ### Fourier representations of `kineticOperator` and `dualKineticOperator` -/

/-- Fourier-integral formula for `kineticOperator` acting in the backward variable $z_0$ on
$p_t^\nu(z_0, z)$. -/
theorem kineticOperator_kineticTransitionDensity_eq (hd : 1 ≤ d) {α : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ)
    {t : ℝ} (ht : 0 < t) (z₀ z : PhaseSpace d) :
    kineticOperator (stableLikeLevyMeasure α κ)
        (fun y ↦ kineticTransitionDensity (stableLikeLevyMeasure α κ) t y z) z₀ =
      ((2 * Real.pi) ^ (2 * d))⁻¹ *
        (∫ w : PhaseSpace d,
          (Complex.I * (⟪phasePos w, phaseVel z₀⟫ : ℂ) -
              kineticLevyExponent (stableLikeLevyMeasure α κ) (t • phasePos w + phaseVel w)) *
            Complex.exp (-Complex.I * (⟪w, z - galileanShift t z₀⟫ : ℂ)) *
            Complex.exp (-kineticFourierExponent (stableLikeLevyMeasure α κ) t w)).re := by
  let ν := stableLikeLevyMeasure α κ
  have hν := isLevyMeasure_stableLikeLevyMeasure hd hα0 hα2 hκ
  have hdom_ball : (smallJumpMeasure0 α κ).restrict (closedBall (0 : Ed) 1) ≤ ν :=
    Measure.restrict_le_self.trans (by rw [smallJumpMeasure0_def]; exact Measure.restrict_le_self)
  let y := z - galileanShift t z₀
  -- Drift term: fderiv in x₀ along v₀
  let gx : Ed → ℝ := fun x₀' ↦
    kineticTransitionDensity ν t (phaseVec x₀' (phaseVel z₀)) z
  have hdrift : fderiv ℝ gx (phasePos z₀) (phaseVel z₀) =
      ((2 * Real.pi) ^ (2 * d))⁻¹ *
        (∫ w : PhaseSpace d,
          (Complex.I * (⟪phasePos w, phaseVel z₀⟫ : ℂ)) *
            Complex.exp (-Complex.I * (⟪w, y⟫ : ℂ)) *
            Complex.exp (-kineticFourierExponent ν t w)).re := by
    have hgx_smooth : ContDiff ℝ (⊤ : ℕ∞) gx := by
      have heq : gx = fun x₀' ↦ (fun q ↦ kineticTransitionDensity ν t q z)
          (phaseVec x₀' (phaseVel z₀)) := rfl
      rw [heq]
      exact (contDiff_kineticTransitionDensity_left hd hα0 hα2 hκ ht z).comp
        (ContDiff.phaseVec contDiff_id contDiff_const)
    have hgx_fd : HasFDerivAt gx (fderiv ℝ gx (phasePos z₀))
        (phasePos z₀ + (0 : ℝ) • phaseVel z₀) := by
      rw [zero_smul, add_zero]
      exact (hgx_smooth.differentiable (by simp) _).hasFDerivAt
    have hlin : HasDerivAt (fun r : ℝ ↦ phasePos z₀ + r • phaseVel z₀) (phaseVel z₀) 0 := by
      simpa [one_smul] using
        ((hasDerivAt_id (0 : ℝ)).smul_const (phaseVel z₀)).const_add (phasePos z₀)
    have hpath_eq : (gx ∘ fun r : ℝ ↦ phasePos z₀ + r • phaseVel z₀) =
        fun r : ℝ ↦ kineticHeatKernel ν t (y + r • phaseVec (-phaseVel z₀) 0) := by
      ext r
      change kineticTransitionDensity ν t (phaseVec (phasePos z₀ + r • phaseVel z₀) (phaseVel z₀)) z
        = _
      rw [kineticTransitionDensity_def]
      congr 1; ext <;> simp [y, galileanShift_def]; ring
    have hd1 := hgx_fd.comp_hasDerivAt 0 hlin
    rw [hpath_eq] at hd1
    rw [hd1.unique (hasDerivAt_kineticHeatKernel_line hd hα0 hα2 hκ ht y
      (phaseVec (-phaseVel z₀) 0))]
    congr 2
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    have hin : ⟪w, phaseVec (-phaseVel z₀) 0⟫ = -⟪phasePos w, phaseVel z₀⟫ := by
      rw [← phaseVec_phasePos_phaseVel w, inner_phaseVec, inner_neg_right, inner_zero_right,
        add_zero]; rfl
    change (-Complex.I * (⟪w, phaseVec (-phaseVel z₀) 0⟫ : ℂ)) *
        Complex.exp (-Complex.I * (⟪w, y⟫ : ℂ)) *
        Complex.exp (-kineticFourierExponent ν t w) =
      (Complex.I * (⟪phasePos w, phaseVel z₀⟫ : ℂ)) *
        Complex.exp (-Complex.I * (⟪w, y⟫ : ℂ)) *
        Complex.exp (-kineticFourierExponent ν t w)
    rw [hin]; push_cast; ring
  -- Velocity generator term in v₀
  let gv : Ed → ℝ := fun v₀' ↦
    kineticTransitionDensity ν t (phaseVec (phasePos z₀) v₀') z
  have hgv_fderiv : ∀ u : Ed, fderiv ℝ gv (phaseVel z₀) u =
      ((2 * Real.pi) ^ (2 * d))⁻¹ *
        (∫ w : PhaseSpace d,
          (Complex.I * (⟪t • phasePos w + phaseVel w, u⟫ : ℂ)) *
            Complex.exp (-Complex.I * (⟪w, y⟫ : ℂ)) *
            Complex.exp (-kineticFourierExponent ν t w)).re := fun u ↦ by
    have hgv_smooth : ContDiff ℝ (⊤ : ℕ∞) gv :=
      (contDiff_kineticTransitionDensity_left hd hα0 hα2 hκ ht z).comp
        (ContDiff.phaseVec contDiff_const contDiff_id)
    have hgv_fd : HasFDerivAt gv (fderiv ℝ gv (phaseVel z₀))
        (phaseVel z₀ + (0 : ℝ) • u) := by
      rw [zero_smul, add_zero]
      exact (hgv_smooth.differentiable (by simp) _).hasFDerivAt
    have hlin : HasDerivAt (fun r : ℝ ↦ phaseVel z₀ + r • u) u 0 := by
      simpa [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add (phaseVel z₀)
    have hpath_eq : (gv ∘ fun r : ℝ ↦ phaseVel z₀ + r • u) =
        fun r : ℝ ↦ kineticHeatKernel ν t (y + r • phaseVec (-(t • u)) (-u)) := by
      ext r
      change kineticTransitionDensity ν t (phaseVec (phasePos z₀) (phaseVel z₀ + r • u)) z = _
      rw [kineticTransitionDensity_def]
      congr 1; ext <;> simp [y, galileanShift_def, smul_add, smul_smul, mul_comm t r] <;> ring
    have hd1 := hgv_fd.comp_hasDerivAt 0 hlin
    rw [hpath_eq] at hd1
    rw [hd1.unique (hasDerivAt_kineticHeatKernel_line hd hα0 hα2 hκ ht y
      (phaseVec (-(t • u)) (-u)))]
    congr 2
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    have hin : ⟪w, phaseVec (-(t • u)) (-u)⟫ = -⟪t • phasePos w + phaseVel w, u⟫ := by
      rw [← phaseVec_phasePos_phaseVel w, inner_phaseVec, inner_neg_right, inner_neg_right,
        inner_add_left, real_inner_smul_left, real_inner_smul_right]
      simp only [phasePos_phaseVec, phaseVel_phaseVec]
      ring
    change (-Complex.I * (⟪w, phaseVec (-(t • u)) (-u)⟫ : ℂ)) *
        Complex.exp (-Complex.I * (⟪w, y⟫ : ℂ)) *
        Complex.exp (-kineticFourierExponent ν t w) =
      (Complex.I * (⟪t • phasePos w + phaseVel w, u⟫ : ℂ)) *
        Complex.exp (-Complex.I * (⟪w, y⟫ : ℂ)) *
        Complex.exp (-kineticFourierExponent ν t w)
    rw [hin]; push_cast; ring
  -- Joint Fubini swap over (w, u) ∈ PhaseSpace d × Ed
  let H : PhaseSpace d → Ed → ℂ := fun w u ↦
    -(1 - Complex.exp (Complex.I * (⟪t • phasePos w + phaseVel w, u⟫ : ℂ)) +
        (closedBall (0 : Ed) 1).indicator
          (fun q ↦ Complex.I * (⟪t • phasePos w + phaseVel w, q⟫ : ℂ)) u) *
      Complex.exp (-Complex.I * (⟪w, y⟫ : ℂ)) *
      Complex.exp (-kineticFourierExponent ν t w)
  have hH_int : Integrable (Function.uncurry H) (volume.prod ν) := by
    have := sigmaFinite_of_isLevyMeasure hν
    let domW : PhaseSpace d → ℝ := fun w ↦
      2 * ((t + 1) ^ 2 * ‖w‖ ^ 2 + 1) * ‖Complex.exp (-kineticFourierExponent ν t w)‖
    have hdomW_int : Integrable domW volume := by
      have hm0 := integrable_pow_mul_cexp_neg_kineticFourierExponent hd hα0 hα2 hκ
        zero_lt_one le_rfl hν hdom_ball ht 0
      have hm2 := integrable_pow_mul_cexp_neg_kineticFourierExponent hd hα0 hα2 hκ
        zero_lt_one le_rfl hν hdom_ball ht 2
      refine ((hm2.const_mul (2 * (t + 1) ^ 2)).add (hm0.const_mul 2)).congr
        (ae_of_all _ fun w ↦ ?_)
      dsimp [domW]; simp only [pow_zero, one_mul]; ring
    have hm_prod : Measurable (Function.uncurry H) := by
      have hζ_cont : Continuous (fun p : PhaseSpace d × Ed ↦
          Complex.I * (⟪t • phasePos p.1 + phaseVel p.1, p.2⟫ : ℂ)) :=
        continuous_const.mul (Complex.continuous_ofReal.comp
          (((continuous_phasePos.comp continuous_fst).const_smul t |>.add
            (continuous_phaseVel.comp continuous_fst)).inner continuous_snd))
      have h_ind : (fun a : PhaseSpace d × Ed ↦
          (closedBall (0 : Ed) 1).indicator
            (fun q ↦ Complex.I * (⟪t • phasePos a.1 + phaseVel a.1, q⟫ : ℂ)) a.2) =
          (univ ×ˢ closedBall (0 : Ed) 1).indicator (fun p : PhaseSpace d × Ed ↦
            Complex.I * (⟪t • phasePos p.1 + phaseVel p.1, p.2⟫ : ℂ)) := by
        ext ⟨w, u⟩
        by_cases hu : u ∈ closedBall (0 : Ed) 1 <;> simp [hu]
      refine (((measurable_const.sub (Complex.continuous_exp.comp hζ_cont).measurable).add ?_)
        |>.neg.mul
        (Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_fst.inner continuous_const)))).measurable).mul
        ((Complex.continuous_exp.comp
          (continuous_kineticFourierExponent hν t).neg).comp continuous_fst).measurable
      rw [h_ind]
      exact hζ_cont.measurable.indicator (MeasurableSet.univ.prod measurableSet_closedBall)
    refine (hdomW_int.mul_prod hν.integrable_min_one_norm_sq).mono'
      hm_prod.aestronglyMeasurable (ae_of_all _ fun ⟨w, u⟩ ↦ ?_)
    change ‖-(1 - Complex.exp (Complex.I * (⟪t • phasePos w + phaseVel w, u⟫ : ℂ)) +
        (closedBall (0 : Ed) 1).indicator
          (fun q ↦ Complex.I * (⟪t • phasePos w + phaseVel w, q⟫ : ℂ)) u) *
      Complex.exp (-Complex.I * (⟪w, y⟫ : ℂ)) *
      Complex.exp (-kineticFourierExponent ν t w)‖ ≤
      (2 * ((t + 1) ^ 2 * ‖w‖ ^ 2 + 1) * ‖Complex.exp (-kineticFourierExponent ν t w)‖) *
        min 1 (‖u‖ ^ 2)
    rw [norm_mul, norm_mul, norm_neg, show -Complex.I * (⟪w, y⟫ : ℂ) =
      ((-⟪w, y⟫ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    have hζ_le : ‖t • phasePos w + phaseVel w‖ ^ 2 ≤ (t + 1) ^ 2 * ‖w‖ ^ 2 := by
      have h1 : ‖t • phasePos w + phaseVel w‖ ≤ (t + 1) * ‖w‖ := by
        calc ‖t • phasePos w + phaseVel w‖
            ≤ ‖t • phasePos w‖ + ‖phaseVel w‖ := norm_add_le _ _
          _ = t * ‖phasePos w‖ + ‖phaseVel w‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
          _ ≤ t * ‖w‖ + ‖w‖ := by
              gcongr
              · exact norm_phasePos_le w
              · exact norm_phaseVel_le w
          _ = (t + 1) * ‖w‖ := by ring
      exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq (mul_pow _ _ 2)
    calc ‖1 - Complex.exp (Complex.I * (⟪t • phasePos w + phaseVel w, u⟫ : ℂ)) +
            (closedBall (0 : Ed) 1).indicator
              (fun q ↦ Complex.I * (⟪t • phasePos w + phaseVel w, q⟫ : ℂ)) u‖ *
          ‖Complex.exp (-kineticFourierExponent ν t w)‖
        ≤ (2 * (‖t • phasePos w + phaseVel w‖ ^ 2 + 1) * min 1 (‖u‖ ^ 2)) *
            ‖Complex.exp (-kineticFourierExponent ν t w)‖ :=
          mul_le_mul_of_nonneg_right (norm_levyIntegrand_le _ u) (norm_nonneg _)
      _ ≤ (2 * ((t + 1) ^ 2 * ‖w‖ ^ 2 + 1) * min 1 (‖u‖ ^ 2)) *
            ‖Complex.exp (-kineticFourierExponent ν t w)‖ := by
          gcongr
      _ = 2 * ((t + 1) ^ 2 * ‖w‖ ^ 2 + 1) * ‖Complex.exp (-kineticFourierExponent ν t w)‖ *
            min 1 (‖u‖ ^ 2) := by ring
  have := sigmaFinite_of_isLevyMeasure hν
  have hswap := integral_integral_swap hH_int
  have hpt_u : ∀ u : Ed,
      gv (phaseVel z₀ + u) - gv (phaseVel z₀) -
          (closedBall (0 : Ed) 1).indicator (fun q ↦ fderiv ℝ gv (phaseVel z₀) q) u =
        ((2 * Real.pi) ^ (2 * d))⁻¹ * (∫ w : PhaseSpace d, H w u).re := fun u ↦ by
    have hexp_int : ∀ z' : PhaseSpace d, Integrable (fun w : PhaseSpace d ↦
        Complex.exp (-Complex.I * (⟪w, z'⟫ : ℂ)) *
          Complex.exp (-kineticFourierExponent ν t w)) volume := fun z' ↦ by
      refine (integrable_cexp_neg_kineticFourierExponent hd hα0 hα2 hκ zero_lt_one le_rfl
        hν hdom_ball ht).norm.mono'
        (((Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_id.inner continuous_const)))).mul
          (Complex.continuous_exp.comp (continuous_kineticFourierExponent hν t).neg))
          |>.measurable.aestronglyMeasurable)
        (ae_of_all _ fun w ↦ by
          change ‖Complex.exp (-Complex.I * (⟪w, z'⟫ : ℂ)) *
              Complex.exp (-kineticFourierExponent ν t w)‖ ≤ _
          rw [norm_mul, show -Complex.I * (⟪w, z'⟫ : ℂ) =
            ((-⟪w, z'⟫ : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, one_mul])
    have hshift_u : z - galileanShift t (phaseVec (phasePos z₀) (phaseVel z₀ + u)) =
        y + phaseVec (-(t • u)) (-u) := by
      ext <;> simp [y, galileanShift_def, smul_add] <;> ring
    have hgv_u : gv (phaseVel z₀ + u) =
        ((2 * Real.pi) ^ (2 * d))⁻¹ *
          (∫ w : PhaseSpace d,
            Complex.exp (-Complex.I * (⟪w, y + phaseVec (-(t • u)) (-u)⟫ : ℂ)) *
              Complex.exp (-kineticFourierExponent ν t w)).re := by
      change kineticTransitionDensity ν t (phaseVec (phasePos z₀) (phaseVel z₀ + u)) z = _
      rw [kineticTransitionDensity_def, hshift_u, kineticHeatKernel_eq_fourier_integral]
    have hgv_0 : gv (phaseVel z₀) =
        ((2 * Real.pi) ^ (2 * d))⁻¹ *
          (∫ w : PhaseSpace d,
            Complex.exp (-Complex.I * (⟪w, y⟫ : ℂ)) *
              Complex.exp (-kineticFourierExponent ν t w)).re := by
      change kineticTransitionDensity ν t (phaseVec (phasePos z₀) (phaseVel z₀)) z = _
      rw [kineticTransitionDensity_def, phaseVec_phasePos_phaseVel,
        kineticHeatKernel_eq_fourier_integral]
    have hin_w : ∀ w : PhaseSpace d,
        -Complex.I * (⟪w, y + phaseVec (-(t • u)) (-u)⟫ : ℂ) =
          Complex.I * (⟪t • phasePos w + phaseVel w, u⟫ : ℂ) +
            (-Complex.I * (⟪w, y⟫ : ℂ)) := fun w ↦ by
      have hw_u : ⟪w, phaseVec (-(t • u)) (-u)⟫ = -⟪t • phasePos w + phaseVel w, u⟫ := by
        rw [← phaseVec_phasePos_phaseVel w, inner_phaseVec, inner_neg_right, inner_neg_right,
          inner_add_left, real_inner_smul_left, real_inner_smul_right]
        simp only [phasePos_phaseVec, phaseVel_phaseVec]
        ring
      rw [inner_add_right, hw_u]
      push_cast; ring
    by_cases hu : u ∈ closedBall (0 : Ed) 1
    · rw [Set.indicator_of_mem hu, hgv_u, hgv_0, hgv_fderiv u]
      have hfd_int : Integrable (fun w : PhaseSpace d ↦
          (Complex.I * (⟪t • phasePos w + phaseVel w, u⟫ : ℂ)) *
            Complex.exp (-Complex.I * (⟪w, y⟫ : ℂ)) *
            Complex.exp (-kineticFourierExponent ν t w)) volume := by
        have hm1 := integrable_pow_mul_cexp_neg_kineticFourierExponent hd hα0 hα2 hκ
          zero_lt_one le_rfl hν hdom_ball ht 1
        refine (hm1.const_mul ((t + 1) * ‖u‖)).mono'
          ((((continuous_const.mul (Complex.continuous_ofReal.comp
            (((continuous_phasePos.const_smul t).add continuous_phaseVel).inner
              continuous_const))).mul
            (Complex.continuous_exp.comp
              (continuous_const.mul (Complex.continuous_ofReal.comp
                (continuous_id.inner continuous_const))))).mul
            (Complex.continuous_exp.comp (continuous_kineticFourierExponent hν t).neg))
            |>.measurable.aestronglyMeasurable)
          (ae_of_all _ fun w ↦ by
            change ‖(Complex.I * (⟪t • phasePos w + phaseVel w, u⟫ : ℂ)) *
                Complex.exp (-Complex.I * (⟪w, y⟫ : ℂ)) *
                Complex.exp (-kineticFourierExponent ν t w)‖ ≤
              ((t + 1) * ‖u‖) * (‖w‖ ^ 1 * ‖Complex.exp (-kineticFourierExponent ν t w)‖)
            rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
              Real.norm_eq_abs, show -Complex.I * (⟪w, y⟫ : ℂ) =
                ((-⟪w, y⟫ : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I, mul_one, pow_one]
            have h1 : |⟪t • phasePos w + phaseVel w, u⟫| ≤ (t + 1) * ‖u‖ * ‖w‖ := by
              calc |⟪t • phasePos w + phaseVel w, u⟫|
                  ≤ ‖t • phasePos w + phaseVel w‖ * ‖u‖ := abs_real_inner_le_norm _ _
                _ ≤ ((t * ‖w‖ + ‖w‖)) * ‖u‖ := by
                    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg u)
                    calc ‖t • phasePos w + phaseVel w‖
                        ≤ ‖t • phasePos w‖ + ‖phaseVel w‖ := norm_add_le _ _
                      _ = t * ‖phasePos w‖ + ‖phaseVel w‖ := by
                          rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
                      _ ≤ t * ‖w‖ + ‖w‖ := add_le_add
                          (mul_le_mul_of_nonneg_left (norm_phasePos_le w) ht.le)
                          (norm_phaseVel_le w)
                _ = (t + 1) * ‖u‖ * ‖w‖ := by ring
            calc |⟪t • phasePos w + phaseVel w, u⟫| *
                  ‖Complex.exp (-kineticFourierExponent ν t w)‖
                ≤ ((t + 1) * ‖u‖ * ‖w‖) * ‖Complex.exp (-kineticFourierExponent ν t w)‖ :=
                  mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
              _ = (t + 1) * ‖u‖ * (‖w‖ * ‖Complex.exp (-kineticFourierExponent ν t w)‖) := by
                  ring)
      have hcomb : (∫ w : PhaseSpace d,
            Complex.exp (-Complex.I * (⟪w, y + phaseVec (-(t • u)) (-u)⟫ : ℂ)) *
              Complex.exp (-kineticFourierExponent ν t w)) -
          (∫ w : PhaseSpace d,
            Complex.exp (-Complex.I * (⟪w, y⟫ : ℂ)) *
              Complex.exp (-kineticFourierExponent ν t w)) -
          (∫ w : PhaseSpace d,
            (Complex.I * (⟪t • phasePos w + phaseVel w, u⟫ : ℂ)) *
              Complex.exp (-Complex.I * (⟪w, y⟫ : ℂ)) *
              Complex.exp (-kineticFourierExponent ν t w)) =
          ∫ w : PhaseSpace d, H w u := by
        rw [← integral_sub (hexp_int _) (hexp_int _),
          ← integral_sub
            (show Integrable (fun w : PhaseSpace d ↦
              Complex.exp (-Complex.I * (⟪w, y + phaseVec (-(t • u)) (-u)⟫ : ℂ)) *
                Complex.exp (-kineticFourierExponent ν t w) -
              Complex.exp (-Complex.I * (⟪w, y⟫ : ℂ)) *
                Complex.exp (-kineticFourierExponent ν t w)) volume from
              (hexp_int _).sub (hexp_int _)) hfd_int]
        refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
        change Complex.exp (-Complex.I * (⟪w, y + phaseVec (-(t • u)) (-u)⟫ : ℂ)) *
              Complex.exp (-kineticFourierExponent ν t w) -
            Complex.exp (-Complex.I * (⟪w, y⟫ : ℂ)) *
              Complex.exp (-kineticFourierExponent ν t w) -
            (Complex.I * (⟪t • phasePos w + phaseVel w, u⟫ : ℂ)) *
              Complex.exp (-Complex.I * (⟪w, y⟫ : ℂ)) *
              Complex.exp (-kineticFourierExponent ν t w) =
          -(1 - Complex.exp (Complex.I * (⟪t • phasePos w + phaseVel w, u⟫ : ℂ)) +
              (closedBall (0 : Ed) 1).indicator
                (fun q ↦ Complex.I * (⟪t • phasePos w + phaseVel w, q⟫ : ℂ)) u) *
            Complex.exp (-Complex.I * (⟪w, y⟫ : ℂ)) *
            Complex.exp (-kineticFourierExponent ν t w)
        rw [Set.indicator_of_mem hu, hin_w w, Complex.exp_add]; ring
      have hre_eq := congrArg Complex.re hcomb
      simp only [Complex.sub_re] at hre_eq
      linear_combination ((2 * Real.pi) ^ (2 * d))⁻¹ * hre_eq
    · rw [Set.indicator_of_notMem hu, sub_zero, hgv_u, hgv_0]
      have hcomb : (∫ w : PhaseSpace d,
            Complex.exp (-Complex.I * (⟪w, y + phaseVec (-(t • u)) (-u)⟫ : ℂ)) *
              Complex.exp (-kineticFourierExponent ν t w)) -
          (∫ w : PhaseSpace d,
            Complex.exp (-Complex.I * (⟪w, y⟫ : ℂ)) *
              Complex.exp (-kineticFourierExponent ν t w)) =
          ∫ w : PhaseSpace d, H w u := by
        rw [← integral_sub (hexp_int _) (hexp_int _)]
        refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
        change Complex.exp (-Complex.I * (⟪w, y + phaseVec (-(t • u)) (-u)⟫ : ℂ)) *
              Complex.exp (-kineticFourierExponent ν t w) -
            Complex.exp (-Complex.I * (⟪w, y⟫ : ℂ)) *
              Complex.exp (-kineticFourierExponent ν t w) =
          -(1 - Complex.exp (Complex.I * (⟪t • phasePos w + phaseVel w, u⟫ : ℂ)) +
              (closedBall (0 : Ed) 1).indicator
                (fun q ↦ Complex.I * (⟪t • phasePos w + phaseVel w, q⟫ : ℂ)) u) *
            Complex.exp (-Complex.I * (⟪w, y⟫ : ℂ)) *
            Complex.exp (-kineticFourierExponent ν t w)
        rw [Set.indicator_of_notMem hu, add_zero, hin_w w, Complex.exp_add]; ring
      have hre_eq := congrArg Complex.re hcomb
      simp only [Complex.sub_re] at hre_eq
      linear_combination ((2 * Real.pi) ^ (2 * d))⁻¹ * hre_eq
  have hgen : velocityLevyGenerator ν gv (phaseVel z₀) =
      ((2 * Real.pi) ^ (2 * d))⁻¹ *
        (∫ w : PhaseSpace d,
          (-kineticLevyExponent ν (t • phasePos w + phaseVel w)) *
            Complex.exp (-Complex.I * (⟪w, y⟫ : ℂ)) *
            Complex.exp (-kineticFourierExponent ν t w)).re := by
    rw [velocityLevyGenerator_def]
    simp_rw [hpt_u]
    rw [integral_const_mul]
    congr 1
    have hint_u : Integrable (fun u : Ed ↦ ∫ w : PhaseSpace d, H w u) ν :=
      hH_int.swap.integral_prod_left
    have hre_comm := Complex.reCLM.integral_comp_comm hint_u
    dsimp only [Function.comp_def, Complex.reCLM_apply] at hre_comm
    rw [hre_comm, ← hswap]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    have hpull : (fun u : Ed ↦ H w u) = fun u : Ed ↦
        -(1 - Complex.exp (Complex.I * (⟪t • phasePos w + phaseVel w, u⟫ : ℂ)) +
          (closedBall (0 : Ed) 1).indicator
            (fun q ↦ Complex.I * (⟪t • phasePos w + phaseVel w, q⟫ : ℂ)) u) *
          (Complex.exp (-Complex.I * (⟪w, y⟫ : ℂ)) *
            Complex.exp (-kineticFourierExponent ν t w)) := by
      ext u
      change -(1 - Complex.exp (Complex.I * (⟪t • phasePos w + phaseVel w, u⟫ : ℂ)) +
          (closedBall (0 : Ed) 1).indicator
            (fun q ↦ Complex.I * (⟪t • phasePos w + phaseVel w, q⟫ : ℂ)) u) *
        Complex.exp (-Complex.I * (⟪w, y⟫ : ℂ)) *
        Complex.exp (-kineticFourierExponent ν t w) = _
      ring
    change ∫ u : Ed, H w u ∂ν =
      (-kineticLevyExponent ν (t • phasePos w + phaseVel w)) *
        Complex.exp (-Complex.I * (⟪w, y⟫ : ℂ)) *
        Complex.exp (-kineticFourierExponent ν t w)
    rw [hpull, integral_mul_const, integral_neg, ← kineticLevyExponent_def]; ring
  rw [kineticOperator_def]
  change velocityLevyGenerator ν gv (phaseVel z₀) + fderiv ℝ gx (phasePos z₀) (phaseVel z₀) = _
  rw [hgen, hdrift]
  have hint1 : Integrable (fun w : PhaseSpace d ↦
      (-kineticLevyExponent ν (t • phasePos w + phaseVel w)) *
        Complex.exp (-Complex.I * (⟪w, y⟫ : ℂ)) *
        Complex.exp (-kineticFourierExponent ν t w)) volume := by
    have h1 := hH_int.integral_prod_left
    refine h1.congr (ae_of_all _ fun w ↦ ?_)
    have hpull : (fun u : Ed ↦ H w u) = fun u : Ed ↦
        -(1 - Complex.exp (Complex.I * (⟪t • phasePos w + phaseVel w, u⟫ : ℂ)) +
          (closedBall (0 : Ed) 1).indicator
            (fun q ↦ Complex.I * (⟪t • phasePos w + phaseVel w, q⟫ : ℂ)) u) *
          (Complex.exp (-Complex.I * (⟪w, y⟫ : ℂ)) *
            Complex.exp (-kineticFourierExponent ν t w)) := by
      ext u
      change -(1 - Complex.exp (Complex.I * (⟪t • phasePos w + phaseVel w, u⟫ : ℂ)) +
          (closedBall (0 : Ed) 1).indicator
            (fun q ↦ Complex.I * (⟪t • phasePos w + phaseVel w, q⟫ : ℂ)) u) *
        Complex.exp (-Complex.I * (⟪w, y⟫ : ℂ)) *
        Complex.exp (-kineticFourierExponent ν t w) = _
      ring
    change ∫ u : Ed, H w u ∂ν =
      (-kineticLevyExponent ν (t • phasePos w + phaseVel w)) *
        Complex.exp (-Complex.I * (⟪w, y⟫ : ℂ)) *
        Complex.exp (-kineticFourierExponent ν t w)
    rw [hpull, integral_mul_const, integral_neg, ← kineticLevyExponent_def]; ring
  have hint2 : Integrable (fun w : PhaseSpace d ↦
      (Complex.I * (⟪phasePos w, phaseVel z₀⟫ : ℂ)) *
        Complex.exp (-Complex.I * (⟪w, y⟫ : ℂ)) *
        Complex.exp (-kineticFourierExponent ν t w)) volume := by
    have hm1 := integrable_pow_mul_cexp_neg_kineticFourierExponent hd hα0 hα2 hκ
      zero_lt_one le_rfl hν hdom_ball ht 1
    refine (hm1.const_mul ‖phaseVel z₀‖).mono'
      ((((continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_phasePos.inner continuous_const))).mul
        (Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_id.inner continuous_const))))).mul
        (Complex.continuous_exp.comp (continuous_kineticFourierExponent hν t).neg))
        |>.measurable.aestronglyMeasurable)
      (ae_of_all _ fun w ↦ by
        change ‖(Complex.I * (⟪phasePos w, phaseVel z₀⟫ : ℂ)) *
            Complex.exp (-Complex.I * (⟪w, y⟫ : ℂ)) *
            Complex.exp (-kineticFourierExponent ν t w)‖ ≤
          ‖phaseVel z₀‖ * (‖w‖ ^ 1 * ‖Complex.exp (-kineticFourierExponent ν t w)‖)
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs, show -Complex.I * (⟪w, y⟫ : ℂ) =
            ((-⟪w, y⟫ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one, pow_one]
        calc |⟪phasePos w, phaseVel z₀⟫| * ‖Complex.exp (-kineticFourierExponent ν t w)‖
            ≤ (‖phasePos w‖ * ‖phaseVel z₀‖) *
                ‖Complex.exp (-kineticFourierExponent ν t w)‖ :=
              mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg _)
          _ ≤ (‖w‖ * ‖phaseVel z₀‖) * ‖Complex.exp (-kineticFourierExponent ν t w)‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (norm_phasePos_le w) (norm_nonneg _)) (norm_nonneg _)
          _ = ‖phaseVel z₀‖ * (‖w‖ * ‖Complex.exp (-kineticFourierExponent ν t w)‖) := by ring)
  have hsum := integral_add hint1 hint2
  have hre_sum := congrArg Complex.re hsum
  simp only [Complex.add_re] at hre_sum
  rw [← mul_add, ← hre_sum]
  congr 2
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  change (-kineticLevyExponent ν (t • phasePos w + phaseVel w)) *
      Complex.exp (-Complex.I * (⟪w, y⟫ : ℂ)) *
      Complex.exp (-kineticFourierExponent ν t w) +
    (Complex.I * (⟪phasePos w, phaseVel z₀⟫ : ℂ)) *
      Complex.exp (-Complex.I * (⟪w, y⟫ : ℂ)) *
      Complex.exp (-kineticFourierExponent ν t w) =
    (Complex.I * (⟪phasePos w, phaseVel z₀⟫ : ℂ) -
        kineticLevyExponent ν (t • phasePos w + phaseVel w)) *
      Complex.exp (-Complex.I * (⟪w, y⟫ : ℂ)) *
      Complex.exp (-kineticFourierExponent ν t w)
  ring

/-- Fourier-integral formula for `dualKineticOperator` acting in the forward variable $z$ on
$p_t^\nu(z_0, z)$. -/
theorem dualKineticOperator_kineticTransitionDensity_eq (hd : 1 ≤ d) {α : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ)
    {t : ℝ} (ht : 0 < t) (z₀ z : PhaseSpace d) :
    dualKineticOperator (stableLikeLevyMeasure α κ)
        (kineticTransitionDensity (stableLikeLevyMeasure α κ) t z₀) z =
      ((2 * Real.pi) ^ (2 * d))⁻¹ *
        (∫ w : PhaseSpace d,
          (Complex.I * (⟪phasePos w, phaseVel z⟫ : ℂ) -
              kineticLevyExponent (stableLikeLevyMeasure α κ) (phaseVel w)) *
            Complex.exp (-Complex.I * (⟪w, z - galileanShift t z₀⟫ : ℂ)) *
            Complex.exp (-kineticFourierExponent (stableLikeLevyMeasure α κ) t w)).re := by
  let ν := stableLikeLevyMeasure α κ
  have hν := isLevyMeasure_stableLikeLevyMeasure hd hα0 hα2 hκ
  have hdom_ball : (smallJumpMeasure0 α κ).restrict (closedBall (0 : Ed) 1) ≤ ν :=
    Measure.restrict_le_self.trans (by rw [smallJumpMeasure0_def]; exact Measure.restrict_le_self)
  let y := z - galileanShift t z₀
  -- Spatial drift term: -fderiv in x along v
  let gx : Ed → ℝ := fun x' ↦
    kineticTransitionDensity ν t z₀ (phaseVec x' (phaseVel z))
  have hdrift : fderiv ℝ gx (phasePos z) (phaseVel z) =
      ((2 * Real.pi) ^ (2 * d))⁻¹ *
        (∫ w : PhaseSpace d,
          (-Complex.I * (⟪phasePos w, phaseVel z⟫ : ℂ)) *
            Complex.exp (-Complex.I * (⟪w, y⟫ : ℂ)) *
            Complex.exp (-kineticFourierExponent ν t w)).re := by
    have hgx_smooth : ContDiff ℝ (⊤ : ℕ∞) gx :=
      (contDiff_kineticTransitionDensity_right hd hα0 hα2 hκ ht z₀).comp
        (ContDiff.phaseVec contDiff_id contDiff_const)
    have hgx_fd : HasFDerivAt gx (fderiv ℝ gx (phasePos z))
        (phasePos z + (0 : ℝ) • phaseVel z) := by
      rw [zero_smul, add_zero]
      exact (hgx_smooth.differentiable (by simp) _).hasFDerivAt
    have hlin : HasDerivAt (fun r : ℝ ↦ phasePos z + r • phaseVel z) (phaseVel z) 0 := by
      simpa [one_smul] using
        ((hasDerivAt_id (0 : ℝ)).smul_const (phaseVel z)).const_add (phasePos z)
    have hpath_eq : (gx ∘ fun r : ℝ ↦ phasePos z + r • phaseVel z) =
        fun r : ℝ ↦ kineticHeatKernel ν t (y + r • phaseVec (phaseVel z) 0) := by
      ext r
      change kineticTransitionDensity ν t z₀ (phaseVec (phasePos z + r • phaseVel z) (phaseVel z))
        = _
      rw [kineticTransitionDensity_def]
      congr 1; ext <;> simp [y, galileanShift_def]; ring
    have hd1 := hgx_fd.comp_hasDerivAt 0 hlin
    rw [hpath_eq] at hd1
    rw [hd1.unique (hasDerivAt_kineticHeatKernel_line hd hα0 hα2 hκ ht y
      (phaseVec (phaseVel z) 0))]
    congr 2
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    have hin : ⟪w, phaseVec (phaseVel z) 0⟫ = ⟪phasePos w, phaseVel z⟫ := by
      rw [← phaseVec_phasePos_phaseVel w, inner_phaseVec, inner_zero_right, add_zero]; rfl
    change (-Complex.I * (⟪w, phaseVec (phaseVel z) 0⟫ : ℂ)) *
        Complex.exp (-Complex.I * (⟪w, y⟫ : ℂ)) *
        Complex.exp (-kineticFourierExponent ν t w) =
      (-Complex.I * (⟪phasePos w, phaseVel z⟫ : ℂ)) *
        Complex.exp (-Complex.I * (⟪w, y⟫ : ℂ)) *
        Complex.exp (-kineticFourierExponent ν t w)
    rw [hin]
  -- Velocity generator wrt ν.map Neg.neg
  let gv : Ed → ℝ := fun v' ↦
    kineticTransitionDensity ν t z₀ (phaseVec (phasePos z) v')
  have hgv_fderiv : ∀ u : Ed, fderiv ℝ gv (phaseVel z) u =
      ((2 * Real.pi) ^ (2 * d))⁻¹ *
        (∫ w : PhaseSpace d,
          (-Complex.I * (⟪phaseVel w, u⟫ : ℂ)) *
            Complex.exp (-Complex.I * (⟪w, y⟫ : ℂ)) *
            Complex.exp (-kineticFourierExponent ν t w)).re := fun u ↦ by
    have hgv_smooth : ContDiff ℝ (⊤ : ℕ∞) gv :=
      (contDiff_kineticTransitionDensity_right hd hα0 hα2 hκ ht z₀).comp
        (ContDiff.phaseVec contDiff_const contDiff_id)
    have hgv_fd : HasFDerivAt gv (fderiv ℝ gv (phaseVel z))
        (phaseVel z + (0 : ℝ) • u) := by
      rw [zero_smul, add_zero]
      exact (hgv_smooth.differentiable (by simp) _).hasFDerivAt
    have hlin : HasDerivAt (fun r : ℝ ↦ phaseVel z + r • u) u 0 := by
      simpa [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add (phaseVel z)
    have hpath_eq : (gv ∘ fun r : ℝ ↦ phaseVel z + r • u) =
        fun r : ℝ ↦ kineticHeatKernel ν t (y + r • phaseVec 0 u) := by
      ext r
      change kineticTransitionDensity ν t z₀ (phaseVec (phasePos z) (phaseVel z + r • u)) = _
      rw [kineticTransitionDensity_def]
      congr 1; ext <;> simp [y, galileanShift_def]; ring
    have hd1 := hgv_fd.comp_hasDerivAt 0 hlin
    rw [hpath_eq] at hd1
    rw [hd1.unique (hasDerivAt_kineticHeatKernel_line hd hα0 hα2 hκ ht y (phaseVec 0 u))]
    congr 2
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    have hin : ⟪w, phaseVec 0 u⟫ = ⟪phaseVel w, u⟫ := by
      rw [← phaseVec_phasePos_phaseVel w, inner_phaseVec, inner_zero_right, zero_add]; rfl
    change (-Complex.I * (⟪w, phaseVec 0 u⟫ : ℂ)) *
        Complex.exp (-Complex.I * (⟪w, y⟫ : ℂ)) *
        Complex.exp (-kineticFourierExponent ν t w) =
      (-Complex.I * (⟪phaseVel w, u⟫ : ℂ)) *
        Complex.exp (-Complex.I * (⟪w, y⟫ : ℂ)) *
        Complex.exp (-kineticFourierExponent ν t w)
    rw [hin]
  let H : PhaseSpace d → Ed → ℂ := fun w u ↦
    -(1 - Complex.exp (Complex.I * (⟪phaseVel w, u⟫ : ℂ)) +
        (closedBall (0 : Ed) 1).indicator (fun q ↦ Complex.I * (⟪phaseVel w, q⟫ : ℂ)) u) *
      Complex.exp (-Complex.I * (⟪w, y⟫ : ℂ)) *
      Complex.exp (-kineticFourierExponent ν t w)
  have hH_int : Integrable (Function.uncurry H) (volume.prod ν) := by
    have := sigmaFinite_of_isLevyMeasure hν
    let domW : PhaseSpace d → ℝ := fun w ↦
      2 * (‖w‖ ^ 2 + 1) * ‖Complex.exp (-kineticFourierExponent ν t w)‖
    have hdomW_int : Integrable domW volume := by
      have hm0 := integrable_pow_mul_cexp_neg_kineticFourierExponent hd hα0 hα2 hκ
        zero_lt_one le_rfl hν hdom_ball ht 0
      have hm2 := integrable_pow_mul_cexp_neg_kineticFourierExponent hd hα0 hα2 hκ
        zero_lt_one le_rfl hν hdom_ball ht 2
      refine ((hm2.const_mul 2).add (hm0.const_mul 2)).congr (ae_of_all _ fun w ↦ ?_)
      dsimp [domW]; simp only [pow_zero, one_mul]; ring
    have hm_prod : Measurable (Function.uncurry H) := by
      have hζ_cont : Continuous (fun p : PhaseSpace d × Ed ↦
          Complex.I * (⟪phaseVel p.1, p.2⟫ : ℂ)) :=
        continuous_const.mul (Complex.continuous_ofReal.comp
          ((continuous_phaseVel.comp continuous_fst).inner continuous_snd))
      have h_ind : (fun a : PhaseSpace d × Ed ↦
          (closedBall (0 : Ed) 1).indicator (fun q ↦ Complex.I * (⟪phaseVel a.1, q⟫ : ℂ)) a.2) =
          (univ ×ˢ closedBall (0 : Ed) 1).indicator (fun p : PhaseSpace d × Ed ↦
            Complex.I * (⟪phaseVel p.1, p.2⟫ : ℂ)) := by
        ext ⟨w, u⟩
        by_cases hu : u ∈ closedBall (0 : Ed) 1 <;> simp [hu]
      refine (((measurable_const.sub (Complex.continuous_exp.comp hζ_cont).measurable).add ?_)
        |>.neg.mul
        (Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_fst.inner continuous_const)))).measurable).mul
        ((Complex.continuous_exp.comp
          (continuous_kineticFourierExponent hν t).neg).comp continuous_fst).measurable
      rw [h_ind]
      exact hζ_cont.measurable.indicator (MeasurableSet.univ.prod measurableSet_closedBall)
    refine (hdomW_int.mul_prod hν.integrable_min_one_norm_sq).mono'
      hm_prod.aestronglyMeasurable (ae_of_all _ fun ⟨w, u⟩ ↦ ?_)
    change ‖-(1 - Complex.exp (Complex.I * (⟪phaseVel w, u⟫ : ℂ)) +
        (closedBall (0 : Ed) 1).indicator (fun q ↦ Complex.I * (⟪phaseVel w, q⟫ : ℂ)) u) *
      Complex.exp (-Complex.I * (⟪w, y⟫ : ℂ)) *
      Complex.exp (-kineticFourierExponent ν t w)‖ ≤
      (2 * (‖w‖ ^ 2 + 1) * ‖Complex.exp (-kineticFourierExponent ν t w)‖) *
        min 1 (‖u‖ ^ 2)
    rw [norm_mul, norm_mul, norm_neg, show -Complex.I * (⟪w, y⟫ : ℂ) =
      ((-⟪w, y⟫ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    calc ‖1 - Complex.exp (Complex.I * (⟪phaseVel w, u⟫ : ℂ)) +
            (closedBall (0 : Ed) 1).indicator (fun q ↦ Complex.I * (⟪phaseVel w, q⟫ : ℂ)) u‖ *
          ‖Complex.exp (-kineticFourierExponent ν t w)‖
        ≤ (2 * (‖phaseVel w‖ ^ 2 + 1) * min 1 (‖u‖ ^ 2)) *
            ‖Complex.exp (-kineticFourierExponent ν t w)‖ :=
          mul_le_mul_of_nonneg_right (norm_levyIntegrand_le _ u) (norm_nonneg _)
      _ ≤ (2 * (‖w‖ ^ 2 + 1) * min 1 (‖u‖ ^ 2)) *
            ‖Complex.exp (-kineticFourierExponent ν t w)‖ := by
          gcongr; exact norm_phaseVel_le w
      _ = 2 * (‖w‖ ^ 2 + 1) * ‖Complex.exp (-kineticFourierExponent ν t w)‖ *
            min 1 (‖u‖ ^ 2) := by ring
  have := sigmaFinite_of_isLevyMeasure hν
  have hswap := integral_integral_swap hH_int
  let genInt : Ed → ℝ := fun q ↦
    gv (phaseVel z + q) - gv (phaseVel z) -
      (closedBall (0 : Ed) 1).indicator (fun r ↦ fderiv ℝ gv (phaseVel z) r) q
  have hpt_neg : ∀ u : Ed,
      genInt (-u) = ((2 * Real.pi) ^ (2 * d))⁻¹ * (∫ w : PhaseSpace d, H w u).re := fun u ↦ by
    have hexp_int : ∀ z' : PhaseSpace d, Integrable (fun w : PhaseSpace d ↦
        Complex.exp (-Complex.I * (⟪w, z'⟫ : ℂ)) *
          Complex.exp (-kineticFourierExponent ν t w)) volume := fun z' ↦ by
      refine (integrable_cexp_neg_kineticFourierExponent hd hα0 hα2 hκ zero_lt_one le_rfl
        hν hdom_ball ht).norm.mono'
        (((Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_id.inner continuous_const)))).mul
          (Complex.continuous_exp.comp (continuous_kineticFourierExponent hν t).neg))
          |>.measurable.aestronglyMeasurable)
        (ae_of_all _ fun w ↦ by
          change ‖Complex.exp (-Complex.I * (⟪w, z'⟫ : ℂ)) *
              Complex.exp (-kineticFourierExponent ν t w)‖ ≤ _
          rw [norm_mul, show -Complex.I * (⟪w, z'⟫ : ℂ) =
            ((-⟪w, z'⟫ : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, one_mul])
    have hshift_u : phaseVec (phasePos z) (phaseVel z + (-u)) - galileanShift t z₀ =
        y + phaseVec 0 (-u) := by
      ext <;> simp [y, galileanShift_def]; ring
    have hgv_u : gv (phaseVel z + (-u)) =
        ((2 * Real.pi) ^ (2 * d))⁻¹ *
          (∫ w : PhaseSpace d,
            Complex.exp (-Complex.I * (⟪w, y + phaseVec 0 (-u)⟫ : ℂ)) *
              Complex.exp (-kineticFourierExponent ν t w)).re := by
      change kineticTransitionDensity ν t z₀ (phaseVec (phasePos z) (phaseVel z + (-u))) = _
      rw [kineticTransitionDensity_def, hshift_u, kineticHeatKernel_eq_fourier_integral]
    have hgv_0 : gv (phaseVel z) =
        ((2 * Real.pi) ^ (2 * d))⁻¹ *
          (∫ w : PhaseSpace d,
            Complex.exp (-Complex.I * (⟪w, y⟫ : ℂ)) *
              Complex.exp (-kineticFourierExponent ν t w)).re := by
      change kineticTransitionDensity ν t z₀ (phaseVec (phasePos z) (phaseVel z)) = _
      rw [kineticTransitionDensity_def, phaseVec_phasePos_phaseVel,
        kineticHeatKernel_eq_fourier_integral]
    have hin_w : ∀ w : PhaseSpace d,
        -Complex.I * (⟪w, y + phaseVec 0 (-u)⟫ : ℂ) =
          Complex.I * (⟪phaseVel w, u⟫ : ℂ) + (-Complex.I * (⟪w, y⟫ : ℂ)) := fun w ↦ by
      have hw_u : ⟪w, phaseVec 0 (-u)⟫ = -⟪phaseVel w, u⟫ := by
        rw [← phaseVec_phasePos_phaseVel w, inner_phaseVec, inner_zero_right, zero_add,
          inner_neg_right]; rfl
      rw [inner_add_right, hw_u]
      push_cast; ring
    have hmem_neg : -u ∈ closedBall (0 : Ed) 1 ↔ u ∈ closedBall (0 : Ed) 1 := by
      simp [Metric.mem_closedBall]
    by_cases hu : u ∈ closedBall (0 : Ed) 1
    · change gv (phaseVel z + (-u)) - gv (phaseVel z) -
          (closedBall (0 : Ed) 1).indicator (fun r ↦ fderiv ℝ gv (phaseVel z) r) (-u) = _
      rw [Set.indicator_of_mem (hmem_neg.2 hu), ContinuousLinearMap.map_neg, hgv_u, hgv_0,
        hgv_fderiv u]
      have hfd_int : Integrable (fun w : PhaseSpace d ↦
          (-Complex.I * (⟪phaseVel w, u⟫ : ℂ)) *
            Complex.exp (-Complex.I * (⟪w, y⟫ : ℂ)) *
            Complex.exp (-kineticFourierExponent ν t w)) volume := by
        have hm1 := integrable_pow_mul_cexp_neg_kineticFourierExponent hd hα0 hα2 hκ
          zero_lt_one le_rfl hν hdom_ball ht 1
        refine (hm1.const_mul ‖u‖).mono'
          ((((continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_phaseVel.inner continuous_const))).mul
            (Complex.continuous_exp.comp
              (continuous_const.mul (Complex.continuous_ofReal.comp
                (continuous_id.inner continuous_const))))).mul
            (Complex.continuous_exp.comp (continuous_kineticFourierExponent hν t).neg))
            |>.measurable.aestronglyMeasurable)
          (ae_of_all _ fun w ↦ by
            change ‖(-Complex.I * (⟪phaseVel w, u⟫ : ℂ)) *
                Complex.exp (-Complex.I * (⟪w, y⟫ : ℂ)) *
                Complex.exp (-kineticFourierExponent ν t w)‖ ≤
              ‖u‖ * (‖w‖ ^ 1 * ‖Complex.exp (-kineticFourierExponent ν t w)‖)
            rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
              Complex.norm_real, Real.norm_eq_abs, show -Complex.I * (⟪w, y⟫ : ℂ) =
                ((-⟪w, y⟫ : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I, mul_one, pow_one]
            calc |⟪phaseVel w, u⟫| * ‖Complex.exp (-kineticFourierExponent ν t w)‖
                ≤ (‖w‖ * ‖u‖) * ‖Complex.exp (-kineticFourierExponent ν t w)‖ :=
                  mul_le_mul_of_nonneg_right
                    ((abs_real_inner_le_norm _ _).trans
                      (mul_le_mul_of_nonneg_right (norm_phaseVel_le w) (norm_nonneg u)))
                    (norm_nonneg _)
              _ = ‖u‖ * (‖w‖ * ‖Complex.exp (-kineticFourierExponent ν t w)‖) := by ring)
      have hcomb : (∫ w : PhaseSpace d,
            Complex.exp (-Complex.I * (⟪w, y + phaseVec 0 (-u)⟫ : ℂ)) *
              Complex.exp (-kineticFourierExponent ν t w)) -
          (∫ w : PhaseSpace d,
            Complex.exp (-Complex.I * (⟪w, y⟫ : ℂ)) *
              Complex.exp (-kineticFourierExponent ν t w)) +
          (∫ w : PhaseSpace d,
            (-Complex.I * (⟪phaseVel w, u⟫ : ℂ)) *
              Complex.exp (-Complex.I * (⟪w, y⟫ : ℂ)) *
              Complex.exp (-kineticFourierExponent ν t w)) =
          ∫ w : PhaseSpace d, H w u := by
        rw [← integral_sub (hexp_int _) (hexp_int _),
          ← integral_add
            (show Integrable (fun w : PhaseSpace d ↦
              Complex.exp (-Complex.I * (⟪w, y + phaseVec 0 (-u)⟫ : ℂ)) *
                Complex.exp (-kineticFourierExponent ν t w) -
              Complex.exp (-Complex.I * (⟪w, y⟫ : ℂ)) *
                Complex.exp (-kineticFourierExponent ν t w)) volume from
              (hexp_int _).sub (hexp_int _)) hfd_int]
        refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
        change Complex.exp (-Complex.I * (⟪w, y + phaseVec 0 (-u)⟫ : ℂ)) *
              Complex.exp (-kineticFourierExponent ν t w) -
            Complex.exp (-Complex.I * (⟪w, y⟫ : ℂ)) *
              Complex.exp (-kineticFourierExponent ν t w) +
            (-Complex.I * (⟪phaseVel w, u⟫ : ℂ)) *
              Complex.exp (-Complex.I * (⟪w, y⟫ : ℂ)) *
              Complex.exp (-kineticFourierExponent ν t w) =
          -(1 - Complex.exp (Complex.I * (⟪phaseVel w, u⟫ : ℂ)) +
              (closedBall (0 : Ed) 1).indicator (fun q ↦ Complex.I * (⟪phaseVel w, q⟫ : ℂ)) u) *
            Complex.exp (-Complex.I * (⟪w, y⟫ : ℂ)) *
            Complex.exp (-kineticFourierExponent ν t w)
        rw [Set.indicator_of_mem hu, hin_w w, Complex.exp_add]; ring
      have hre_eq := congrArg Complex.re hcomb
      simp only [Complex.add_re, Complex.sub_re] at hre_eq
      linear_combination ((2 * Real.pi) ^ (2 * d))⁻¹ * hre_eq
    · change gv (phaseVel z + (-u)) - gv (phaseVel z) -
          (closedBall (0 : Ed) 1).indicator (fun r ↦ fderiv ℝ gv (phaseVel z) r) (-u) = _
      rw [Set.indicator_of_notMem (mt hmem_neg.1 hu), sub_zero, hgv_u, hgv_0]
      have hcomb : (∫ w : PhaseSpace d,
            Complex.exp (-Complex.I * (⟪w, y + phaseVec 0 (-u)⟫ : ℂ)) *
              Complex.exp (-kineticFourierExponent ν t w)) -
          (∫ w : PhaseSpace d,
            Complex.exp (-Complex.I * (⟪w, y⟫ : ℂ)) *
              Complex.exp (-kineticFourierExponent ν t w)) =
          ∫ w : PhaseSpace d, H w u := by
        rw [← integral_sub (hexp_int _) (hexp_int _)]
        refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
        change Complex.exp (-Complex.I * (⟪w, y + phaseVec 0 (-u)⟫ : ℂ)) *
              Complex.exp (-kineticFourierExponent ν t w) -
            Complex.exp (-Complex.I * (⟪w, y⟫ : ℂ)) *
              Complex.exp (-kineticFourierExponent ν t w) =
          -(1 - Complex.exp (Complex.I * (⟪phaseVel w, u⟫ : ℂ)) +
              (closedBall (0 : Ed) 1).indicator (fun q ↦ Complex.I * (⟪phaseVel w, q⟫ : ℂ)) u) *
            Complex.exp (-Complex.I * (⟪w, y⟫ : ℂ)) *
            Complex.exp (-kineticFourierExponent ν t w)
        rw [Set.indicator_of_notMem hu, add_zero, hin_w w, Complex.exp_add]; ring
      have hre_eq := congrArg Complex.re hcomb
      simp only [Complex.sub_re] at hre_eq
      linear_combination ((2 * Real.pi) ^ (2 * d))⁻¹ * hre_eq
  have hgv_meas : Measurable genInt := by
    have hgv_cont : Continuous gv :=
      (contDiff_kineticTransitionDensity_right hd hα0 hα2 hκ ht z₀).continuous.comp
        (Continuous.phaseVec continuous_const continuous_id)
    exact ((hgv_cont.comp (continuous_const.add continuous_id)).sub continuous_const).measurable
      |>.sub ((fderiv ℝ gv (phaseVel z)).continuous.measurable.indicator measurableSet_closedBall)
  have hint_u : Integrable (fun u : Ed ↦ ∫ w : PhaseSpace d, H w u) ν :=
    hH_int.swap.integral_prod_left
  have hgen : velocityLevyGenerator (ν.map Neg.neg) gv (phaseVel z) =
      ((2 * Real.pi) ^ (2 * d))⁻¹ *
        (∫ w : PhaseSpace d,
          (-kineticLevyExponent ν (phaseVel w)) *
            Complex.exp (-Complex.I * (⟪w, y⟫ : ℂ)) *
            Complex.exp (-kineticFourierExponent ν t w)).re := by
    rw [velocityLevyGenerator_def]
    change ∫ q : Ed, genInt q ∂(ν.map Neg.neg) = _
    rw [integral_map measurable_neg.aemeasurable hgv_meas.aestronglyMeasurable]
    simp_rw [hpt_neg]
    rw [integral_const_mul]
    congr 1
    have hre_comm := Complex.reCLM.integral_comp_comm hint_u
    dsimp only [Function.comp_def, Complex.reCLM_apply] at hre_comm
    rw [hre_comm, ← hswap]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    have hpull : (fun u : Ed ↦ H w u) = fun u : Ed ↦
        -(1 - Complex.exp (Complex.I * (⟪phaseVel w, u⟫ : ℂ)) +
          (closedBall (0 : Ed) 1).indicator (fun q ↦ Complex.I * (⟪phaseVel w, q⟫ : ℂ)) u) *
          (Complex.exp (-Complex.I * (⟪w, y⟫ : ℂ)) *
            Complex.exp (-kineticFourierExponent ν t w)) := by
      ext u
      change -(1 - Complex.exp (Complex.I * (⟪phaseVel w, u⟫ : ℂ)) +
          (closedBall (0 : Ed) 1).indicator (fun q ↦ Complex.I * (⟪phaseVel w, q⟫ : ℂ)) u) *
        Complex.exp (-Complex.I * (⟪w, y⟫ : ℂ)) *
        Complex.exp (-kineticFourierExponent ν t w) = _
      ring
    change ∫ u : Ed, H w u ∂ν =
      (-kineticLevyExponent ν (phaseVel w)) *
        Complex.exp (-Complex.I * (⟪w, y⟫ : ℂ)) *
        Complex.exp (-kineticFourierExponent ν t w)
    rw [hpull, integral_mul_const, integral_neg, ← kineticLevyExponent_def]; ring
  rw [dualKineticOperator_def]
  change velocityLevyGenerator (ν.map Neg.neg) gv (phaseVel z) -
    fderiv ℝ gx (phasePos z) (phaseVel z) = _
  rw [hgen, hdrift]
  have hint1 : Integrable (fun w : PhaseSpace d ↦
      (-kineticLevyExponent ν (phaseVel w)) *
        Complex.exp (-Complex.I * (⟪w, y⟫ : ℂ)) *
        Complex.exp (-kineticFourierExponent ν t w)) volume := by
    have h1 := hH_int.integral_prod_left
    refine h1.congr (ae_of_all _ fun w ↦ ?_)
    have hpull : (fun u : Ed ↦ H w u) = fun u : Ed ↦
        -(1 - Complex.exp (Complex.I * (⟪phaseVel w, u⟫ : ℂ)) +
          (closedBall (0 : Ed) 1).indicator (fun q ↦ Complex.I * (⟪phaseVel w, q⟫ : ℂ)) u) *
          (Complex.exp (-Complex.I * (⟪w, y⟫ : ℂ)) *
            Complex.exp (-kineticFourierExponent ν t w)) := by
      ext u
      change -(1 - Complex.exp (Complex.I * (⟪phaseVel w, u⟫ : ℂ)) +
          (closedBall (0 : Ed) 1).indicator (fun q ↦ Complex.I * (⟪phaseVel w, q⟫ : ℂ)) u) *
        Complex.exp (-Complex.I * (⟪w, y⟫ : ℂ)) *
        Complex.exp (-kineticFourierExponent ν t w) = _
      ring
    change ∫ u : Ed, H w u ∂ν =
      (-kineticLevyExponent ν (phaseVel w)) *
        Complex.exp (-Complex.I * (⟪w, y⟫ : ℂ)) *
        Complex.exp (-kineticFourierExponent ν t w)
    rw [hpull, integral_mul_const, integral_neg, ← kineticLevyExponent_def]; ring
  have hint2 : Integrable (fun w : PhaseSpace d ↦
      (-Complex.I * (⟪phasePos w, phaseVel z⟫ : ℂ)) *
        Complex.exp (-Complex.I * (⟪w, y⟫ : ℂ)) *
        Complex.exp (-kineticFourierExponent ν t w)) volume := by
    have hm1 := integrable_pow_mul_cexp_neg_kineticFourierExponent hd hα0 hα2 hκ
      zero_lt_one le_rfl hν hdom_ball ht 1
    refine (hm1.const_mul ‖phaseVel z‖).mono'
      ((((continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_phasePos.inner continuous_const))).mul
        (Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_id.inner continuous_const))))).mul
        (Complex.continuous_exp.comp (continuous_kineticFourierExponent hν t).neg))
        |>.measurable.aestronglyMeasurable)
      (ae_of_all _ fun w ↦ by
        change ‖(-Complex.I * (⟪phasePos w, phaseVel z⟫ : ℂ)) *
            Complex.exp (-Complex.I * (⟪w, y⟫ : ℂ)) *
            Complex.exp (-kineticFourierExponent ν t w)‖ ≤
          ‖phaseVel z‖ * (‖w‖ ^ 1 * ‖Complex.exp (-kineticFourierExponent ν t w)‖)
        rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs, show -Complex.I * (⟪w, y⟫ : ℂ) =
            ((-⟪w, y⟫ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one, pow_one]
        calc |⟪phasePos w, phaseVel z⟫| * ‖Complex.exp (-kineticFourierExponent ν t w)‖
            ≤ (‖w‖ * ‖phaseVel z‖) * ‖Complex.exp (-kineticFourierExponent ν t w)‖ :=
              mul_le_mul_of_nonneg_right
                ((abs_real_inner_le_norm _ _).trans
                  (mul_le_mul_of_nonneg_right (norm_phasePos_le w) (norm_nonneg _)))
                (norm_nonneg _)
          _ = ‖phaseVel z‖ * (‖w‖ * ‖Complex.exp (-kineticFourierExponent ν t w)‖) := by ring)
  have hsub := integral_sub hint1 hint2
  have hre_sub := congrArg Complex.re hsub
  simp only [Complex.sub_re] at hre_sub
  rw [← mul_sub, ← hre_sub]
  congr 2
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  change (-kineticLevyExponent ν (phaseVel w)) *
      Complex.exp (-Complex.I * (⟪w, y⟫ : ℂ)) *
      Complex.exp (-kineticFourierExponent ν t w) -
    (-Complex.I * (⟪phasePos w, phaseVel z⟫ : ℂ)) *
      Complex.exp (-Complex.I * (⟪w, y⟫ : ℂ)) *
      Complex.exp (-kineticFourierExponent ν t w) =
    (Complex.I * (⟪phasePos w, phaseVel z⟫ : ℂ) -
        kineticLevyExponent ν (phaseVel w)) *
      Complex.exp (-Complex.I * (⟪w, y⟫ : ℂ)) *
      Complex.exp (-kineticFourierExponent ν t w)
  ring


end KineticHeatKernelOperators

end Papers.arxiv_2410_18614
