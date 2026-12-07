module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei D. Polyanin, Nikolay A. Kudryashov,
   "Exact solutions and reductions of nonlinear Schr\"odinger equations with delay",
   arXiv:2411.19349 (v2), https://arxiv.org/abs/2411.19349v2. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_19349.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# General Exact Solutions and Reductions of Nonlinear Schrödinger Equations with Delay

Formalizes Sections 3.1, 3.2, and 3.3 (including Remarks 3 and 4) of `arXiv:2411.19349v2`:
1. Constant-amplitude traveling waves `u(x, t) = C₁ exp(i (C₂ x + C₃ + (F(C₁, C₁) - k C₂²) t))`.
2. Time-periodic solutions `r = r₀(x)`, `φ = C₁ t + θ(x)`, angular momentum first integral
   `r₀² θ_x = C₂`, autonomous radial ODE, energy first integral, and implicit quadrature.
3. Generalized separable solutions `r = r₀(t)`, `φ = a(t) x² + b(t) x + c(t)`, the four-equation
   ODE/DDE system, quadrature family `r₀(t) = C₃ / √(t + C₁)`, variable-delay extension `τ(t)`,
   and logarithmic specialization for `F(|u|, |ū|) = b |ū|²`.

## Main declarations

- `Papers.arxiv_2411_19349.travelingWaveConstAmp`, `travelingWaveConstAmp_isVarSol`,
  `travelingWaveConstAmp_isSol`
- `Papers.arxiv_2411_19349.IsTimePeriodicSpatialAmpSystem`, `timePeriodic_isVarSol_of_system`,
  `timePeriodic_isSol_of_system`, `timePeriodic_phase_first_integral`,
  `timePeriodic_phase_quadrature`, `timePeriodic_radial_ode_of_system`,
  `timePeriodic_isVarSol_of_radial_ode`
- `Papers.arxiv_2411_19349.radialPotentialPrimitive`, `timePeriodic_radial_energy_deriv`,
  `timePeriodic_radial_energy_const`, `timePeriodic_radial_quadrature_pos`,
  `timePeriodic_radial_quadrature_neg`
- `Papers.arxiv_2411_19349.IsGenSepTimeAmpVarSystemOn`, `genSepTimeAmp_isVarSolOn_of_system`,
  `genSepTimeAmp_isSolOn_of_system`, `genSepTimeAmpQuadratureAmp`,
  `genSepTimeAmpQuadraturePhase`, `genSepTimeAmpQuadrature_isVarSolOn`,
  `genSepTimeAmpQuadrature_isSolOn`, `genSepTimeAmpCubicPhase`, `genSepTimeAmpCubic_isSolOn`

## Source correspondence

- `main.tex` (`arXiv:2411.19349v2`), Section 3.1 (`\label{eq05ab}`,
  lines 397–410), Section 3.2 (`\label{eq05}`–`\label{eq08**}`, Remark 3, lines 411–456), and
  Section 3.3 (`\label{eq09}`–`\label{eq12}`, Remark 4, lines 457–504).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_19349

/-! ### Private Polar and Elementary Calculus Helpers -/

private lemma norm_polarAnsatz_of_nonneg {r φ : ℝ → ℝ → ℝ} {x t : ℝ} (hr : 0 ≤ r x t) :
    ‖polarAnsatz r φ x t‖ = r x t := by
  rw [polarAnsatz_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr,
    Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma hasDerivAt_polar_1d {r φ : ℝ → ℝ} {t : ℝ}
    (hr : DifferentiableAt ℝ r t) (hφ : DifferentiableAt ℝ φ t) :
    HasDerivAt (fun s ↦ (r s : ℂ) * Complex.exp ((φ s : ℂ) * Complex.I))
      ((((deriv r t : ℝ) : ℂ) + Complex.I * (r t : ℂ) * ((deriv φ t : ℝ) : ℂ)) *
        Complex.exp ((φ t : ℂ) * Complex.I)) t := by
  convert hr.hasDerivAt.ofReal_comp.mul
    (hφ.hasDerivAt.ofReal_comp.mul_const Complex.I).cexp using 1; ring

private lemma hasDerivAt_polarAnsatz_t {r φ : ℝ → ℝ → ℝ} {x t : ℝ}
    (hr : DifferentiableAt ℝ (fun s ↦ r x s) t) (hφ : DifferentiableAt ℝ (fun s ↦ φ x s) t) :
    HasDerivAt (fun s ↦ polarAnsatz r φ x s)
      (((rdt r x t : ℂ) + Complex.I * (r x t : ℂ) * (rdt φ x t : ℂ)) *
        Complex.exp ((φ x t : ℂ) * Complex.I)) t := by
  rw [rdt_apply, rdt_apply]; simpa only [← polarAnsatz_apply] using hasDerivAt_polar_1d hr hφ

private lemma hasDerivAt_polarAnsatz_x {r φ : ℝ → ℝ → ℝ} {y t : ℝ}
    (hr : DifferentiableAt ℝ (fun z ↦ r z t) y) (hφ : DifferentiableAt ℝ (fun z ↦ φ z t) y) :
    HasDerivAt (fun z ↦ polarAnsatz r φ z t)
      (((rdx r y t : ℂ) + Complex.I * (r y t : ℂ) * (rdx φ y t : ℂ)) *
        Complex.exp ((φ y t : ℂ) * Complex.I)) y := by
  rw [rdx_apply, rdx_apply]; simpa only [← polarAnsatz_apply] using hasDerivAt_polar_1d hr hφ

private lemma hasDerivAt_dx_polarAnsatz_x {r φ : ℝ → ℝ → ℝ} {x t : ℝ}
    (hr_all : ∀ y : ℝ, DifferentiableAt ℝ (fun z ↦ r z t) y)
    (hφ_all : ∀ y : ℝ, DifferentiableAt ℝ (fun z ↦ φ z t) y)
    (hrx : DifferentiableAt ℝ (fun y ↦ rdx r y t) x)
    (hφx : DifferentiableAt ℝ (fun y ↦ rdx φ y t) x) : HasDerivAt (fun y ↦ dx (polarAnsatz r φ) y t)
      ((((rdxx r x t : ℂ) - (r x t : ℂ) * (rdx φ x t : ℂ) ^ 2) +
          Complex.I * (2 * (rdx r x t : ℂ) * (rdx φ x t : ℂ) + (r x t : ℂ) * (rdxx φ x t : ℂ))) *
        Complex.exp ((φ x t : ℂ) * Complex.I)) x := by
  have hmulI := ((hr_all x).hasDerivAt.ofReal_comp.mul hφx.hasDerivAt.ofReal_comp).const_mul
    Complex.I
  change HasDerivAt (fun y ↦ Complex.I * ((r y t : ℂ) * (rdx φ y t : ℂ))) _ x at hmulI
  simp only [← mul_assoc] at hmulI
  have hcoeff := hrx.hasDerivAt.ofReal_comp.add hmulI
  rw [← rdxx_apply, ← rdxx_apply, ← rdx_apply] at hcoeff
  have hexp : HasDerivAt (fun y ↦ Complex.exp ((φ y t : ℂ) * Complex.I))
      (Complex.exp ((φ x t : ℂ) * Complex.I) * ((rdx φ x t : ℂ) * Complex.I)) x := by
    rw [rdx_apply]; exact ((hφ_all x).hasDerivAt.ofReal_comp.mul_const Complex.I).cexp
  have hprod := hcoeff.mul hexp
  change HasDerivAt (fun y ↦ ((rdx r y t : ℂ) + Complex.I * (r y t : ℂ) * (rdx φ y t : ℂ)) *
      Complex.exp ((φ y t : ℂ) * Complex.I)) _ x at hprod
  have heq : (fun y ↦ ((rdx r y t : ℂ) + Complex.I * (r y t : ℂ) * (rdx φ y t : ℂ)) *
      Complex.exp ((φ y t : ℂ) * Complex.I)) = (fun y ↦ dx (polarAnsatz r φ) y t) :=
    funext fun y ↦ by rw [dx_apply, (hasDerivAt_polarAnsatz_x (hr_all y) (hφ_all y)).deriv]
  rw [heq] at hprod; convert hprod using 1; dsimp only [Pi.add_apply]
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination -(r x t : ℂ) * (rdx φ x t : ℂ) ^ 2 *
    Complex.exp ((φ x t : ℂ) * Complex.I) * hI

private lemma polar_pointwise_to_delayNlsVar {k : ℝ} {τ : ℝ → ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    {r φ : ℝ → ℝ → ℝ} {x t : ℝ} (hr0 : 0 ≤ r x t) (hrd0 : 0 ≤ r x (t - τ x t))
    (hr_t : DifferentiableAt ℝ (fun s ↦ r x s) t) (hφ_t : DifferentiableAt ℝ (fun s ↦ φ x s) t)
    (hr_all : ∀ y : ℝ, DifferentiableAt ℝ (fun z ↦ r z t) y)
    (hφ_all : ∀ y : ℝ, DifferentiableAt ℝ (fun z ↦ φ z t) y)
    (hrx : DifferentiableAt ℝ (fun y ↦ rdx r y t) x)
    (hφx : DifferentiableAt ℝ (fun y ↦ rdx φ y t) x)
    (hres1 : polarRealVarSystemRes1 k τ F r φ x t = 0) (hres2 : polarRealSystemRes2 k r φ x t = 0) :
    DifferentiableAt ℝ (fun s ↦ polarAnsatz r φ x s) t ∧
    DifferentiableAt ℝ (fun y ↦ polarAnsatz r φ y t) x ∧
    DifferentiableAt ℝ (fun y ↦ dx (polarAnsatz r φ) y t) x ∧
    delayNlsVarResidual k τ F (polarAnsatz r φ) x t = 0 := by
  have hdt := hasDerivAt_polarAnsatz_t hr_t hφ_t
  have hdxx := hasDerivAt_dx_polarAnsatz_x hr_all hφ_all hrx hφx
  refine ⟨hdt.differentiableAt, (hasDerivAt_polarAnsatz_x (hr_all x) (hφ_all x)).differentiableAt,
    hdxx.differentiableAt, ?_⟩
  rw [delayNlsVarResidual_apply, dt_apply, dxx_apply, hdt.deriv, hdxx.deriv,
    norm_polarAnsatz_of_nonneg hr0, norm_polarAnsatz_of_nonneg hrd0, polarAnsatz_apply]
  have hdecomp : Complex.I * (((rdt r x t : ℂ) + Complex.I * (r x t : ℂ) * (rdt φ x t : ℂ)) *
          Complex.exp ((φ x t : ℂ) * Complex.I)) +
        (k : ℂ) * ((((rdxx r x t : ℂ) - (r x t : ℂ) * (rdx φ x t : ℂ) ^ 2) +
            Complex.I * (2 * (rdx r x t : ℂ) * (rdx φ x t : ℂ) + (r x t : ℂ) * (rdxx φ x t : ℂ))) *
          Complex.exp ((φ x t : ℂ) * Complex.I)) + (F (r x t) (r x (t - τ x t)) : ℂ) *
          ((r x t : ℂ) * Complex.exp ((φ x t : ℂ) * Complex.I)) =
      ((polarRealVarSystemRes1 k τ F r φ x t : ℂ) +
        Complex.I * (polarRealSystemRes2 k r φ x t : ℂ)) *
        Complex.exp ((φ x t : ℂ) * Complex.I) := by
    rw [polarRealVarSystemRes1_apply, polarRealSystemRes2_apply]; push_cast
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination (r x t : ℂ) * (rdt φ x t : ℂ) * Complex.exp ((φ x t : ℂ) * Complex.I) * hI
  rw [hdecomp, hres1, hres2]; simp

private lemma hasDerivAt_const_div_linear {α β C₁ t : ℝ} (hα : α ≠ 0) (ht : t + C₁ ≠ 0) :
    HasDerivAt (fun s ↦ β / (α * (s + C₁))) (-β / (α * (t + C₁) ^ 2)) t := by
  have hlin : HasDerivAt (fun s ↦ s + C₁) 1 t := by simpa using (hasDerivAt_id t).add_const C₁
  rw [show (fun s ↦ β / (α * (s + C₁))) = fun s ↦ β * (α * (s + C₁))⁻¹ from
    funext fun s ↦ div_eq_mul_inv β (α * (s + C₁))]
  convert ((hlin.const_mul α).inv (mul_ne_zero hα ht)).const_mul β using 1; field_simp [hα, ht]

private lemma hasDerivAt_const_div_sqrt_linear {C₁ C₃ t : ℝ} (ht : 0 < t + C₁) :
    HasDerivAt (fun s ↦ C₃ / Real.sqrt (s + C₁)) (-C₃ / (2 * (t + C₁) * Real.sqrt (t + C₁))) t := by
  have ht_ne : t + C₁ ≠ 0 := ne_of_gt ht
  have hsqrt_ne : Real.sqrt (t + C₁) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr ht)
  have hlin : HasDerivAt (fun s ↦ s + C₁) 1 t := by simpa using (hasDerivAt_id t).add_const C₁
  rw [show (fun s ↦ C₃ / Real.sqrt (s + C₁)) = fun s ↦ C₃ * (Real.sqrt (s + C₁))⁻¹ from
    funext fun s ↦ div_eq_mul_inv C₃ (Real.sqrt (s + C₁))]
  convert ((HasDerivAt.sqrt hlin ht_ne).inv hsqrt_ne).const_mul C₃ using 1
  field_simp [hsqrt_ne, ht_ne]; rw [Real.sq_sqrt (le_of_lt ht)]

private lemma isConst_on_convex_of_deriv_eq_zero {f : ℝ → ℝ} {S : Set ℝ} {x₀ x : ℝ}
    (hS : Convex ℝ S) (hx₀ : x₀ ∈ S) (hx : x ∈ S)
    (hdiff : ∀ y ∈ S, DifferentiableAt ℝ f y ∧ deriv f y = 0) : f x = f x₀ := by
  have hsub := (Convex.ordConnected hS).uIcc_subset hx₀ hx
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := f) (f' := fun _ ↦ (0 : ℝ))
    (fun y hy ↦ by rw [← (hdiff y (hsub hy)).2]; exact (hdiff y (hsub hy)).1.hasDerivAt)
    intervalIntegrable_const
  simp at hint; linarith

/-! ### Section 3.1: Traveling Wave Solutions with Constant Amplitude -/

/-- Constant-amplitude traveling wave `u(x, t) = C₁ exp(i (C₂ x + C₃ + (F(C₁, C₁) - k C₂²) t))`. -/
@[expose] noncomputable def travelingWaveConstAmp (k : ℝ) (F : ℝ → ℝ → ℝ)
    (C₁ C₂ C₃ x t : ℝ) : ℂ :=
  polarAnsatz (fun _ _ ↦ C₁) (fun y s ↦ C₂ * y + C₃ + (F C₁ C₁ - k * C₂ ^ 2) * s) x t

@[simp, grind =]
theorem travelingWaveConstAmp_apply (k : ℝ) (F : ℝ → ℝ → ℝ) (C₁ C₂ C₃ x t : ℝ) :
    travelingWaveConstAmp k F C₁ C₂ C₃ x t = polarAnsatz (fun _ _ ↦ C₁)
        (fun y s ↦ C₂ * y + C₃ + (F C₁ C₁ - k * C₂ ^ 2) * s) x t := rfl

/-- Constant-amplitude traveling waves solve the variable-delay polar PDE system globally. -/
theorem travelingWaveConstAmp_isPolarVarSol (k : ℝ) (τ : ℝ → ℝ → ℝ) (F : ℝ → ℝ → ℝ)
    (C₁ C₂ C₃ : ℝ) : IsPolarVarSystemSolOn k τ F Set.univ (fun _ _ ↦ C₁)
      (fun y s ↦ C₂ * y + C₃ + (F C₁ C₁ - k * C₂ ^ 2) * s) := by
  rw [isPolarVarSystemSolOn_def]; intro x t _
  have hφ_t : HasDerivAt (fun s ↦ C₂ * x + C₃ + (F C₁ C₁ - k * C₂ ^ 2) * s)
      (F C₁ C₁ - k * C₂ ^ 2) t := by
    simpa using ((hasDerivAt_id t).const_mul (F C₁ C₁ - k * C₂ ^ 2)).const_add (C₂ * x + C₃)
  have hφ_x : ∀ s y : ℝ, HasDerivAt (fun z ↦ C₂ * z + C₃ + (F C₁ C₁ - k * C₂ ^ 2) * s) C₂ y := by
    intro s y; simpa using (((hasDerivAt_id y).const_mul C₂).add_const C₃).add_const
      ((F C₁ C₁ - k * C₂ ^ 2) * s)
  have hr0 : ∀ s : ℝ, (fun y : ℝ ↦ rdx (fun _ _ ↦ C₁) y s) = fun _ ↦ 0 :=
    fun s ↦ funext fun y ↦ by rw [rdx_apply, deriv_const]
  have hφC₂ : ∀ s : ℝ, (fun y : ℝ ↦ rdx (fun z u ↦ C₂ * z + C₃ + (F C₁ C₁ - k * C₂ ^ 2) * u) y s) =
      fun _ ↦ C₂ := fun s ↦ funext fun y ↦ by rw [rdx_apply]; exact (hφ_x s y).deriv
  refine ⟨differentiableAt_const C₁, hφ_t.differentiableAt, differentiableAt_const C₁,
    by rw [hr0]; exact differentiableAt_const 0, (hφ_x t x).differentiableAt,
    by rw [hφC₂]; exact differentiableAt_const C₂, ?_, ?_⟩
  · rw [polarRealVarSystemRes1_apply, rdt_apply, rdxx_apply, rdx_apply, hφ_t.deriv, hr0,
      deriv_const, (hφ_x t x).deriv]; ring
  · rw [polarRealSystemRes2_apply, rdt_apply, rdxx_apply, rdx_apply, deriv_const, deriv_const,
      hφC₂, deriv_const]; ring

/-- Constant-amplitude traveling waves solve the constant-delay polar PDE system globally. -/
theorem travelingWaveConstAmp_isPolarSol (k τ : ℝ) (F : ℝ → ℝ → ℝ) (C₁ C₂ C₃ : ℝ) :
    IsPolarSystemSol k τ F (fun _ _ ↦ C₁) (fun y s ↦ C₂ * y + C₃ + (F C₁ C₁ - k * C₂ ^ 2) * s) := by
  rw [isPolarSystemSol_def, isPolarSystemSolOn_def]
  have h := travelingWaveConstAmp_isPolarVarSol k (fun _ _ ↦ τ) F C₁ C₂ C₃
  rw [isPolarVarSystemSolOn_def] at h; exact h

/-- For `0 ≤ C₁`, `travelingWaveConstAmp k F C₁ C₂ C₃` solves the variable-delay NLS globally. -/
theorem travelingWaveConstAmp_isVarSol {C₁ : ℝ} (hC₁ : 0 ≤ C₁)
    (k : ℝ) (τ : ℝ → ℝ → ℝ) (F : ℝ → ℝ → ℝ) (C₂ C₃ : ℝ) :
    IsDelayNlsVarSol k τ F (travelingWaveConstAmp k F C₁ C₂ C₃) := by
  rw [isDelayNlsVarSol_def, isDelayNlsVarSolOn_def]; intro x t _
  have hpol := travelingWaveConstAmp_isPolarVarSol k τ F C₁ C₂ C₃
  rw [isPolarVarSystemSolOn_def] at hpol
  obtain ⟨hr_t, hφ_t, _, hrx, _, hφx, hres1, hres2⟩ := hpol x t trivial
  exact polar_pointwise_to_delayNlsVar hC₁ hC₁ hr_t hφ_t (fun _ ↦ differentiableAt_const C₁)
    (fun y ↦ (hpol y t trivial).2.2.2.2.1) hrx hφx hres1 hres2

/-- For `0 ≤ C₁`, `travelingWaveConstAmp k F C₁ C₂ C₃` solves the constant-delay NLS globally. -/
theorem travelingWaveConstAmp_isSol {C₁ : ℝ} (hC₁ : 0 ≤ C₁) (k τ : ℝ) (F : ℝ → ℝ → ℝ) (C₂ C₃ : ℝ) :
    IsDelayNlsSol k τ F (travelingWaveConstAmp k F C₁ C₂ C₃) := by
  rw [isDelayNlsSol_def, ← isDelayNlsVarSolOn_const_iff]
  exact travelingWaveConstAmp_isVarSol hC₁ k (fun _ _ ↦ τ) F C₂ C₃

/-! ### Section 3.2: Time-Periodic Solutions with Spatially Varying Amplitude -/

/-- Spatial ODE system for time-periodic solutions `r(x, t) = r₀(x)`, `φ(x, t) = C₁ t + θ(x)`. -/
@[expose] def IsTimePeriodicSpatialAmpSystem (k C₁ : ℝ) (F : ℝ → ℝ → ℝ) (r₀ θ : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, DifferentiableAt ℝ r₀ x ∧ DifferentiableAt ℝ (deriv r₀) x ∧
    DifferentiableAt ℝ θ x ∧ DifferentiableAt ℝ (deriv θ) x ∧
    k * deriv (deriv r₀) x - k * r₀ x * (deriv θ x) ^ 2 - C₁ * r₀ x + F (r₀ x) (r₀ x) * r₀ x = 0 ∧
    2 * deriv r₀ x * deriv θ x + r₀ x * deriv (deriv θ) x = 0

theorem isTimePeriodicSpatialAmpSystem_def (k C₁ : ℝ) (F : ℝ → ℝ → ℝ) (r₀ θ : ℝ → ℝ) :
    IsTimePeriodicSpatialAmpSystem k C₁ F r₀ θ =
      ∀ x : ℝ, DifferentiableAt ℝ r₀ x ∧ DifferentiableAt ℝ (deriv r₀) x ∧
        DifferentiableAt ℝ θ x ∧ DifferentiableAt ℝ (deriv θ) x ∧
        k * deriv (deriv r₀) x - k * r₀ x * (deriv θ x) ^ 2 - C₁ * r₀ x +
          F (r₀ x) (r₀ x) * r₀ x = 0 ∧
        2 * deriv r₀ x * deriv θ x + r₀ x * deriv (deriv θ) x = 0 := rfl

/-- Any solution `(r₀, θ)` of the spatial ODE system solves the variable-delay polar PDE. -/
theorem timePeriodic_isPolarVarSol_of_system {k C₁ : ℝ} {τ : ℝ → ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    {r₀ θ : ℝ → ℝ} (hsys : IsTimePeriodicSpatialAmpSystem k C₁ F r₀ θ) :
    IsPolarVarSystemSolOn k τ F Set.univ (fun x _ ↦ r₀ x) (fun x t ↦ C₁ * t + θ x) := by
  rw [isTimePeriodicSpatialAmpSystem_def] at hsys; rw [isPolarVarSystemSolOn_def]; intro x t _
  obtain ⟨hr₀, hr₀', hθ, hθ', heq1, heq2⟩ := hsys x
  have hφ_t : HasDerivAt (fun s ↦ C₁ * s + θ x) C₁ t := by
    simpa using ((hasDerivAt_id t).const_mul C₁).add_const (θ x)
  have hrdx_val : ∀ y s : ℝ, rdx (fun z _ ↦ r₀ z) y s = deriv r₀ y := fun y s ↦ rdx_apply _ y s
  have hφdx_val : ∀ y s : ℝ, rdx (fun z u ↦ C₁ * u + θ z) y s = deriv θ y :=
    fun y s ↦ by rw [rdx_apply, deriv_const_add]
  refine ⟨differentiableAt_const (r₀ x), hφ_t.differentiableAt, hr₀,
    by simp only [hrdx_val]; exact hr₀', (hθ.hasDerivAt.const_add (C₁ * t)).differentiableAt,
    by simp only [hφdx_val]; exact hθ', ?_, ?_⟩
  · rw [polarRealVarSystemRes1_apply, rdt_apply, rdxx_apply, hφ_t.deriv]
    simp only [hrdx_val, hφdx_val]; linarith [heq1]
  · rw [polarRealSystemRes2_apply, rdt_apply, rdxx_apply, deriv_const]
    simp only [hrdx_val, hφdx_val]
    linarith [show k * (2 * deriv r₀ x * deriv θ x + r₀ x * deriv (deriv θ) x) = 0 by
      rw [heq2, mul_zero]]

/-- Any solution `(r₀, θ)` of the spatial ODE system solves the constant-delay polar PDE. -/
theorem timePeriodic_isPolarSol_of_system {k τ C₁ : ℝ} {F : ℝ → ℝ → ℝ}
    {r₀ θ : ℝ → ℝ} (hsys : IsTimePeriodicSpatialAmpSystem k C₁ F r₀ θ) :
    IsPolarSystemSol k τ F (fun x _ ↦ r₀ x) (fun x t ↦ C₁ * t + θ x) := by
  rw [isPolarSystemSol_def, isPolarSystemSolOn_def]
  have h := timePeriodic_isPolarVarSol_of_system (τ := fun _ _ ↦ τ) hsys
  rw [isPolarVarSystemSolOn_def] at h; exact h

/-- Nonnegative solutions `(r₀, θ)` of the spatial ODE system solve the variable-delay NLS. -/
theorem timePeriodic_isVarSol_of_system {k C₁ : ℝ} {τ : ℝ → ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    {r₀ θ : ℝ → ℝ} (hsys : IsTimePeriodicSpatialAmpSystem k C₁ F r₀ θ)
    (hr_nonneg : ∀ x : ℝ, 0 ≤ r₀ x) :
    IsDelayNlsVarSol k τ F (polarAnsatz (fun x _ ↦ r₀ x) (fun x t ↦ C₁ * t + θ x)) := by
  rw [isDelayNlsVarSol_def, isDelayNlsVarSolOn_def]; intro x t _
  have hpol := timePeriodic_isPolarVarSol_of_system (τ := τ) hsys
  rw [isPolarVarSystemSolOn_def] at hpol
  obtain ⟨hr_t, hφ_t, _, hrx, _, hφx, hres1, hres2⟩ := hpol x t trivial
  exact polar_pointwise_to_delayNlsVar (hr_nonneg x) (hr_nonneg x) hr_t hφ_t
    (fun y ↦ (hsys y).1) (fun y ↦ (hpol y t trivial).2.2.2.2.1) hrx hφx hres1 hres2

/-- Constant-delay specialization of `timePeriodic_isVarSol_of_system`. -/
theorem timePeriodic_isSol_of_system {k τ C₁ : ℝ} {F : ℝ → ℝ → ℝ}
    {r₀ θ : ℝ → ℝ} (hsys : IsTimePeriodicSpatialAmpSystem k C₁ F r₀ θ)
    (hr_nonneg : ∀ x : ℝ, 0 ≤ r₀ x) :
    IsDelayNlsSol k τ F (polarAnsatz (fun x _ ↦ r₀ x) (fun x t ↦ C₁ * t + θ x)) := by
  rw [isDelayNlsSol_def, ← isDelayNlsVarSolOn_const_iff]
  exact timePeriodic_isVarSol_of_system hsys hr_nonneg

/-- Differential conservation law: along `2 r₀' θ' + r₀ θ'' = 0`, `deriv (r₀² θ') x = 0`. -/
theorem timePeriodic_phase_first_integral_deriv {r₀ θ : ℝ → ℝ} {x : ℝ}
    (hr₀ : DifferentiableAt ℝ r₀ x) (hθ' : DifferentiableAt ℝ (deriv θ) x)
    (heq : 2 * deriv r₀ x * deriv θ x + r₀ x * deriv (deriv θ) x = 0) :
    deriv (fun y ↦ (r₀ y) ^ 2 * deriv θ y) x = 0 := by
  have hsq : HasDerivAt (fun y ↦ (r₀ y) ^ 2) (2 * r₀ x * deriv r₀ x) x := by
    convert hr₀.hasDerivAt.pow 2 using 1; simp only [Nat.reduceSubDiff, pow_one]; ring
  have hprod := hsq.mul hθ'.hasDerivAt
  change HasDerivAt (fun y ↦ (r₀ y) ^ 2 * deriv θ y) _ x at hprod
  rw [hprod.deriv]; linear_combination r₀ x * heq

/-- On any convex set `S`, `r₀(x)² θ'(x)` is constant, so `θ'(x) = C₂ r₀(x)⁻²` for `r₀(x) ≠ 0`. -/
theorem timePeriodic_phase_first_integral {r₀ θ : ℝ → ℝ} {S : Set ℝ} {x₀ x : ℝ}
    (hS : Convex ℝ S) (hx₀ : x₀ ∈ S) (hx : x ∈ S)
    (hdiff : ∀ y ∈ S, DifferentiableAt ℝ r₀ y ∧ DifferentiableAt ℝ (deriv θ) y ∧
      2 * deriv r₀ y * deriv θ y + r₀ y * deriv (deriv θ) y = 0) :
    (r₀ x) ^ 2 * deriv θ x = (r₀ x₀) ^ 2 * deriv θ x₀ ∧
    (r₀ x ≠ 0 → deriv θ x = ((r₀ x₀) ^ 2 * deriv θ x₀) * (r₀ x)⁻¹ ^ 2) := by
  have hconst := isConst_on_convex_of_deriv_eq_zero (f := fun y ↦ (r₀ y) ^ 2 * deriv θ y) hS hx₀ hx
    fun y hy ↦ ⟨(hdiff y hy).1.pow 2 |>.mul (hdiff y hy).2.1,
      timePeriodic_phase_first_integral_deriv (hdiff y hy).1 (hdiff y hy).2.1 (hdiff y hy).2.2⟩
  refine ⟨hconst, fun hr₀x ↦ ?_⟩
  calc deriv θ x = ((r₀ x) ^ 2 * deriv θ x) * (r₀ x)⁻¹ ^ 2 := by field_simp [hr₀x]
    _ = ((r₀ x₀) ^ 2 * deriv θ x₀) * (r₀ x)⁻¹ ^ 2 := by rw [hconst]

/-- Quadrature formula `θ(x) = C₂ ∫_{x₀}^x r₀(y)⁻² dy + θ(x₀)` on `[[x₀, x]]`. -/
theorem timePeriodic_phase_quadrature {r₀ θ : ℝ → ℝ} {C₂ x₀ x : ℝ}
    (hr₀_cont : ContinuousOn r₀ (Set.uIcc x₀ x)) (hθ : ∀ y ∈ Set.uIcc x₀ x,
      DifferentiableAt ℝ θ y ∧ r₀ y ≠ 0 ∧ deriv θ y = C₂ * (r₀ y)⁻¹ ^ 2) :
    θ x = C₂ * (∫ y in x₀..x, (r₀ y)⁻¹ ^ 2) + θ x₀ := by
  have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := θ)
    (f' := fun y ↦ C₂ * (r₀ y)⁻¹ ^ 2)
    (fun y hy ↦ by rw [← (hθ y hy).2.2]; exact (hθ y hy).1.hasDerivAt)
    (((hr₀_cont.inv₀ (fun y hy ↦ (hθ y hy).2.1)).pow 2).const_mul C₂).intervalIntegrable
  rw [intervalIntegral.integral_const_mul] at hsub; linarith

/-- Substituting `θ'(x) = C₂ r₀(x)⁻²` reduces the radial ODE to
`k r₀'' - k C₂² r₀⁻³ - C₁ r₀ + F(r₀, r₀) r₀ = 0`. -/
theorem timePeriodic_radial_ode_of_system {k C₁ C₂ : ℝ} {F : ℝ → ℝ → ℝ}
    {r₀ θ : ℝ → ℝ} {x : ℝ} (hr₀ : r₀ x ≠ 0) (hθ' : deriv θ x = C₂ * (r₀ x)⁻¹ ^ 2)
    (heq : k * deriv (deriv r₀) x - k * r₀ x * (deriv θ x) ^ 2 - C₁ * r₀ x +
      F (r₀ x) (r₀ x) * r₀ x = 0) : k * deriv (deriv r₀) x - k * C₂ ^ 2 * (r₀ x)⁻¹ ^ 3 - C₁ * r₀ x +
      F (r₀ x) (r₀ x) * r₀ x = 0 := by
  rw [hθ'] at heq
  have halg : r₀ x * (C₂ * (r₀ x)⁻¹ ^ 2) ^ 2 = C₂ ^ 2 * (r₀ x)⁻¹ ^ 3 := by field_simp [hr₀]
  rw [mul_assoc k (r₀ x), halg, ← mul_assoc k] at heq; exact heq

/-- Reconstructing `θ(x) = C₂ ∫_{x₀}^x r₀(y)⁻² dy + C₃` from a positive solution `r₀` of the
autonomous radial ODE yields a global variable-delay NLS solution (Remark 3). -/
theorem timePeriodic_isVarSol_of_radial_ode {k C₁ C₂ C₃ x₀ : ℝ} {τ : ℝ → ℝ → ℝ}
    {F : ℝ → ℝ → ℝ} {r₀ : ℝ → ℝ} (hr₀_cont : Continuous r₀) (hr₀_pos : ∀ x : ℝ, 0 < r₀ x)
    (hr₀_ode : ∀ x : ℝ, DifferentiableAt ℝ r₀ x ∧ DifferentiableAt ℝ (deriv r₀) x ∧
      k * deriv (deriv r₀) x - k * C₂ ^ 2 * (r₀ x)⁻¹ ^ 3 - C₁ * r₀ x + F (r₀ x) (r₀ x) * r₀ x = 0) :
    IsDelayNlsVarSol k τ F (polarAnsatz (fun x _ ↦ r₀ x)
        (fun x t ↦ C₁ * t + (C₂ * (∫ y in x₀..x, (r₀ y)⁻¹ ^ 2) + C₃))) := by
  let θ : ℝ → ℝ := fun x ↦ C₂ * (∫ y in x₀..x, (r₀ y)⁻¹ ^ 2) + C₃
  have hinv_cont : Continuous (fun y : ℝ ↦ (r₀ y)⁻¹ ^ 2) :=
    (hr₀_cont.inv₀ (fun y ↦ ne_of_gt (hr₀_pos y))).pow 2
  have hθ_deriv : ∀ x : ℝ, HasDerivAt θ (C₂ * (r₀ x)⁻¹ ^ 2) x := fun x ↦ by
    have hint := intervalIntegral.integral_hasDerivAt_right (hinv_cont.intervalIntegrable x₀ x)
      (hinv_cont.stronglyMeasurableAtFilter _ _) hinv_cont.continuousAt
    simpa [θ] using (hint.const_mul C₂).add_const C₃
  have hsys : IsTimePeriodicSpatialAmpSystem k C₁ F r₀ θ := by
    rw [isTimePeriodicSpatialAmpSystem_def]; intro x
    obtain ⟨hr₀, hr₀', hode⟩ := hr₀_ode x; have hr₀ne : r₀ x ≠ 0 := ne_of_gt (hr₀_pos x)
    have hθ'eq : deriv θ = fun y ↦ C₂ * (r₀ y)⁻¹ ^ 2 := funext fun y ↦ (hθ_deriv y).deriv
    have hθ'' : HasDerivAt (deriv θ) (-2 * C₂ * (r₀ x)⁻¹ ^ 3 * deriv r₀ x) x := by
      rw [hθ'eq]; convert ((hr₀.hasDerivAt.inv hr₀ne).pow 2).const_mul C₂ using 1
      simp only [Nat.reduceSubDiff, pow_one, Pi.inv_apply]; ring
    refine ⟨hr₀, hr₀', (hθ_deriv x).differentiableAt, hθ''.differentiableAt, ?_, ?_⟩
    · rw [(hθ_deriv x).deriv]
      have halg : r₀ x * (C₂ * (r₀ x)⁻¹ ^ 2) ^ 2 = C₂ ^ 2 * (r₀ x)⁻¹ ^ 3 := by field_simp [hr₀ne]
      rw [mul_assoc k (r₀ x), halg, ← mul_assoc k]; exact hode
    · rw [(hθ_deriv x).deriv, hθ''.deriv]; field_simp [hr₀ne]; ring
  exact timePeriodic_isVarSol_of_system hsys (fun x ↦ le_of_lt (hr₀_pos x))

/-- Potential primitive `Φ(r₀_ref, ρ) = ∫_{r₀_ref}^ρ s F(s, s) ds`. -/
@[expose] noncomputable def radialPotentialPrimitive (F : ℝ → ℝ → ℝ) (r₀_ref ρ : ℝ) : ℝ :=
  ∫ s in r₀_ref..ρ, s * F s s

theorem radialPotentialPrimitive_def (F : ℝ → ℝ → ℝ) (r₀_ref ρ : ℝ) :
    radialPotentialPrimitive F r₀_ref ρ = ∫ s in r₀_ref..ρ, s * F s s := rfl

private lemma hasDerivAt_radialEnergy {k C₁ C₂ r₀_ref : ℝ}
    {F : ℝ → ℝ → ℝ} (hF : Continuous (Function.uncurry F)) {r₀ : ℝ → ℝ} {x : ℝ}
    (hr₀ : DifferentiableAt ℝ r₀ x) (hr₀' : DifferentiableAt ℝ (deriv r₀) x) (hr₀_ne : r₀ x ≠ 0) :
    HasDerivAt (fun y ↦ (deriv r₀ y) ^ 2 - (C₁ / k) * (r₀ y) ^ 2 +
      C₂ ^ 2 * (r₀ y)⁻¹ ^ 2 + (2 / k) * radialPotentialPrimitive F r₀_ref (r₀ y))
      (2 * deriv r₀ x * deriv (deriv r₀) x - (C₁ / k) * (2 * r₀ x * deriv r₀ x) +
        C₂ ^ 2 * (-2 * (r₀ x)⁻¹ ^ 3 * deriv r₀ x) +
        (2 / k) * (r₀ x * F (r₀ x) (r₀ x) * deriv r₀ x)) x := by
  have h1 : HasDerivAt (fun y ↦ (deriv r₀ y) ^ 2) (2 * deriv r₀ x * deriv (deriv r₀) x) x := by
    convert hr₀'.hasDerivAt.pow 2 using 1; simp only [Nat.reduceSubDiff, pow_one]; ring
  have h2 : HasDerivAt (fun y ↦ (C₁ / k) * (r₀ y) ^ 2) ((C₁ / k) * (2 * r₀ x * deriv r₀ x)) x := by
    convert (hr₀.hasDerivAt.pow 2).const_mul (C₁ / k) using 1
    simp only [Nat.reduceSubDiff, pow_one]; ring
  have h3 : HasDerivAt (fun y ↦ C₂ ^ 2 * (r₀ y)⁻¹ ^ 2)
      (C₂ ^ 2 * (-2 * (r₀ x)⁻¹ ^ 3 * deriv r₀ x)) x := by
    convert ((hr₀.hasDerivAt.inv hr₀_ne).pow 2).const_mul (C₂ ^ 2) using 1
    simp only [Nat.reduceSubDiff, pow_one, Pi.inv_apply]; ring
  have hpot_cont : Continuous (fun s : ℝ ↦ s * F s s) :=
    continuous_id.mul (hF.comp (continuous_id.prodMk continuous_id))
  have hprim := intervalIntegral.integral_hasDerivAt_right
    (hpot_cont.intervalIntegrable r₀_ref (r₀ x))
    (hpot_cont.stronglyMeasurableAtFilter _ _) hpot_cont.continuousAt
  exact ((h1.sub h2).add h3).add ((hprim.comp x hr₀.hasDerivAt).const_mul (2 / k))

/-- Energy first integral derivative along the autonomous radial ODE (`k ≠ 0`, `r₀(x) ≠ 0`). -/
theorem timePeriodic_radial_energy_deriv {k C₁ C₂ r₀_ref : ℝ} (hk : k ≠ 0)
    {F : ℝ → ℝ → ℝ} (hF : Continuous (Function.uncurry F)) {r₀ : ℝ → ℝ} {x : ℝ}
    (hr₀ : DifferentiableAt ℝ r₀ x) (hr₀' : DifferentiableAt ℝ (deriv r₀) x) (hr₀_ne : r₀ x ≠ 0)
    (hode : k * deriv (deriv r₀) x - k * C₂ ^ 2 * (r₀ x)⁻¹ ^ 3 - C₁ * r₀ x +
      F (r₀ x) (r₀ x) * r₀ x = 0) : deriv (fun y ↦ (deriv r₀ y) ^ 2 - (C₁ / k) * (r₀ y) ^ 2 +
      C₂ ^ 2 * (r₀ y)⁻¹ ^ 2 + (2 / k) * radialPotentialPrimitive F r₀_ref (r₀ y)) x = 0 := by
  rw [(hasDerivAt_radialEnergy hF hr₀ hr₀' hr₀_ne).deriv]
  calc 2 * deriv r₀ x * deriv (deriv r₀) x - (C₁ / k) * (2 * r₀ x * deriv r₀ x) +
        C₂ ^ 2 * (-2 * (r₀ x)⁻¹ ^ 3 * deriv r₀ x) + (2 / k) * (r₀ x * F (r₀ x) (r₀ x) * deriv r₀ x)
      = (2 * deriv r₀ x / k) * (k * deriv (deriv r₀) x - k * C₂ ^ 2 * (r₀ x)⁻¹ ^ 3 -
          C₁ * r₀ x + F (r₀ x) (r₀ x) * r₀ x) := by field_simp [hk]; ring
    _ = 0 := by rw [hode, mul_zero]

/-- On any convex set `S`, the radial energy is constant, yielding `(r₀')² = G(r₀)`. -/
theorem timePeriodic_radial_energy_const {k C₁ C₂ r₀_ref : ℝ} (hk : k ≠ 0)
    {F : ℝ → ℝ → ℝ} (hF : Continuous (Function.uncurry F))
    {r₀ : ℝ → ℝ} {S : Set ℝ} {x₀ x : ℝ} (hS : Convex ℝ S) (hx₀ : x₀ ∈ S) (hx : x ∈ S)
    (hdiff : ∀ y ∈ S, DifferentiableAt ℝ r₀ y ∧ DifferentiableAt ℝ (deriv r₀) y ∧ r₀ y ≠ 0 ∧
      k * deriv (deriv r₀) y - k * C₂ ^ 2 * (r₀ y)⁻¹ ^ 3 - C₁ * r₀ y + F (r₀ y) (r₀ y) * r₀ y = 0) :
    (deriv r₀ x) ^ 2 = (C₁ / k) * (r₀ x) ^ 2 - C₂ ^ 2 * (r₀ x)⁻¹ ^ 2 -
      (2 / k) * radialPotentialPrimitive F r₀_ref (r₀ x) +
      ((deriv r₀ x₀) ^ 2 - (C₁ / k) * (r₀ x₀) ^ 2 + C₂ ^ 2 * (r₀ x₀)⁻¹ ^ 2 +
        (2 / k) * radialPotentialPrimitive F r₀_ref (r₀ x₀)) := by
  let E : ℝ → ℝ := fun y ↦ (deriv r₀ y) ^ 2 - (C₁ / k) * (r₀ y) ^ 2 +
    C₂ ^ 2 * (r₀ y)⁻¹ ^ 2 + (2 / k) * radialPotentialPrimitive F r₀_ref (r₀ y)
  have hconst : E x = E x₀ := isConst_on_convex_of_deriv_eq_zero (f := E) hS hx₀ hx fun y hy ↦ by
    obtain ⟨hr₀, hr₀', hr₀_ne, hode⟩ := hdiff y hy
    exact ⟨(hasDerivAt_radialEnergy hF hr₀ hr₀' hr₀_ne).differentiableAt,
      timePeriodic_radial_energy_deriv hk hF hr₀ hr₀' hr₀_ne hode⟩
  dsimp [E] at hconst; linarith

private lemma radial_quadrature_signed {k C₁ C₂ C₄ r₀_ref x₀ x₁ sgn : ℝ}
    {F : ℝ → ℝ → ℝ} (hF : Continuous (Function.uncurry F)) {r₀ : ℝ → ℝ}
    (hr₀'_cont : ContinuousOn (deriv r₀) (Set.uIcc x₀ x₁))
    (hr₀_diff : ∀ y ∈ Set.uIcc x₀ x₁, DifferentiableAt ℝ r₀ y)
    (hr₀_ne : ∀ y ∈ Set.uIcc x₀ x₁, r₀ y ≠ 0) (hr₀_ne_deriv : ∀ y ∈ Set.uIcc x₀ x₁, deriv r₀ y ≠ 0)
    (hsgn : ∀ y ∈ Set.uIcc x₀ x₁, |deriv r₀ y|⁻¹ * deriv r₀ y = sgn)
    (henergy : ∀ y ∈ Set.uIcc x₀ x₁, (deriv r₀ y) ^ 2 = (C₁ / k) * (r₀ y) ^ 2 -
      C₂ ^ 2 * (r₀ y)⁻¹ ^ 2 - (2 / k) * radialPotentialPrimitive F r₀_ref (r₀ y) + C₄) :
    (∫ ρ in r₀ x₀..r₀ x₁, ((C₁ / k) * ρ ^ 2 - C₂ ^ 2 * ρ⁻¹ ^ 2 -
      (2 / k) * radialPotentialPrimitive F r₀_ref ρ + C₄) ^ (-(1 / 2 : ℝ))) = sgn * (x₁ - x₀) := by
  have hpot_cont : Continuous (fun s : ℝ ↦ s * F s s) :=
    continuous_id.mul (hF.comp (continuous_id.prodMk continuous_id))
  have hprim_cont : Continuous (radialPotentialPrimitive F r₀_ref) :=
    continuous_iff_continuousAt.mpr fun ρ ↦
      (intervalIntegral.integral_hasDerivAt_right (hpot_cont.intervalIntegrable r₀_ref ρ)
        (hpot_cont.stronglyMeasurableAtFilter _ _) hpot_cont.continuousAt).continuousAt
  have hG_pos : ∀ ρ ∈ r₀ '' Set.uIcc x₀ x₁, 0 < (C₁ / k) * ρ ^ 2 - C₂ ^ 2 * ρ⁻¹ ^ 2 -
      (2 / k) * radialPotentialPrimitive F r₀_ref ρ + C₄ := by
    rintro _ ⟨y, hy, rfl⟩; rw [← henergy y hy]; exact sq_pos_of_ne_zero (hr₀_ne_deriv y hy)
  have hg_cont : ContinuousOn (fun ρ ↦ ((C₁ / k) * ρ ^ 2 - C₂ ^ 2 * ρ⁻¹ ^ 2 -
      (2 / k) * radialPotentialPrimitive F r₀_ref ρ + C₄) ^ (-(1 / 2 : ℝ)))
      (r₀ '' Set.uIcc x₀ x₁) :=
    ContinuousOn.rpow_const ((((continuousOn_id.pow 2).const_mul (C₁ / k)).sub
      (((continuousOn_id.inv₀ (by rintro _ ⟨y, hy, rfl⟩; exact hr₀_ne y hy)).pow 2).const_mul
        (C₂ ^ 2))).sub (hprim_cont.continuousOn.const_mul (2 / k)) |>.add continuousOn_const)
      (fun ρ hρ ↦ Or.inl (ne_of_gt (hG_pos ρ hρ)))
  rw [← intervalIntegral.integral_comp_mul_deriv' (f := r₀) (f' := deriv r₀)
    (fun y hy ↦ (hr₀_diff y hy).hasDerivAt) hr₀'_cont hg_cont]; simp only [Function.comp_def]
  have hint_eq : Set.EqOn (fun y ↦ ((C₁ / k) * (r₀ y) ^ 2 - C₂ ^ 2 * (r₀ y)⁻¹ ^ 2 -
      (2 / k) * radialPotentialPrimitive F r₀_ref (r₀ y) + C₄) ^ (-(1 / 2 : ℝ)) *
      deriv r₀ y) (fun _ ↦ sgn) (Set.uIcc x₀ x₁) := fun y hy ↦ by
    dsimp only; rw [← henergy y hy, Real.rpow_neg (sq_nonneg _), ← Real.sqrt_eq_rpow,
      Real.sqrt_sq_eq_abs, hsgn y hy]
  rw [intervalIntegral.integral_congr hint_eq, intervalIntegral.integral_const, smul_eq_mul,
    mul_comm]

/-- Implicit quadrature formula (increasing branch `r₀' > 0`) on `[x₀, x₁]`. -/
theorem timePeriodic_radial_quadrature_pos {k C₁ C₂ C₄ r₀_ref x₀ x₁ : ℝ}
    {F : ℝ → ℝ → ℝ} (hF : Continuous (Function.uncurry F)) {r₀ : ℝ → ℝ}
    (hr₀'_cont : ContinuousOn (deriv r₀) (Set.uIcc x₀ x₁))
    (hr₀_diff : ∀ y ∈ Set.uIcc x₀ x₁, DifferentiableAt ℝ r₀ y)
    (hr₀_ne : ∀ y ∈ Set.uIcc x₀ x₁, r₀ y ≠ 0) (hr₀_pos_deriv : ∀ y ∈ Set.uIcc x₀ x₁, 0 < deriv r₀ y)
    (henergy : ∀ y ∈ Set.uIcc x₀ x₁, (deriv r₀ y) ^ 2 = (C₁ / k) * (r₀ y) ^ 2 -
      C₂ ^ 2 * (r₀ y)⁻¹ ^ 2 - (2 / k) * radialPotentialPrimitive F r₀_ref (r₀ y) + C₄) :
    (∫ ρ in r₀ x₀..r₀ x₁, ((C₁ / k) * ρ ^ 2 - C₂ ^ 2 * ρ⁻¹ ^ 2 -
      (2 / k) * radialPotentialPrimitive F r₀_ref ρ + C₄) ^ (-(1 / 2 : ℝ))) = x₁ - x₀ := by
  have h := radial_quadrature_signed (sgn := 1) hF hr₀'_cont hr₀_diff hr₀_ne
    (fun y hy ↦ ne_of_gt (hr₀_pos_deriv y hy)) (fun y hy ↦ by
      rw [abs_of_pos (hr₀_pos_deriv y hy), inv_mul_cancel₀ (ne_of_gt (hr₀_pos_deriv y hy))]) henergy
  simpa using h

/-- Implicit quadrature formula (decreasing branch `r₀' < 0`) on `[x₀, x₁]`. -/
theorem timePeriodic_radial_quadrature_neg {k C₁ C₂ C₄ r₀_ref x₀ x₁ : ℝ}
    {F : ℝ → ℝ → ℝ} (hF : Continuous (Function.uncurry F)) {r₀ : ℝ → ℝ}
    (hr₀'_cont : ContinuousOn (deriv r₀) (Set.uIcc x₀ x₁))
    (hr₀_diff : ∀ y ∈ Set.uIcc x₀ x₁, DifferentiableAt ℝ r₀ y)
    (hr₀_ne : ∀ y ∈ Set.uIcc x₀ x₁, r₀ y ≠ 0) (hr₀_neg_deriv : ∀ y ∈ Set.uIcc x₀ x₁, deriv r₀ y < 0)
    (henergy : ∀ y ∈ Set.uIcc x₀ x₁, (deriv r₀ y) ^ 2 = (C₁ / k) * (r₀ y) ^ 2 -
      C₂ ^ 2 * (r₀ y)⁻¹ ^ 2 - (2 / k) * radialPotentialPrimitive F r₀_ref (r₀ y) + C₄) :
    (∫ ρ in r₀ x₀..r₀ x₁, ((C₁ / k) * ρ ^ 2 - C₂ ^ 2 * ρ⁻¹ ^ 2 -
      (2 / k) * radialPotentialPrimitive F r₀_ref ρ + C₄) ^ (-(1 / 2 : ℝ))) = -(x₁ - x₀) := by
  have h := radial_quadrature_signed (sgn := -1) hF hr₀'_cont hr₀_diff hr₀_ne
    (fun y hy ↦ ne_of_lt (hr₀_neg_deriv y hy)) (fun y hy ↦ by
      rw [abs_of_neg (hr₀_neg_deriv y hy)]; field_simp [ne_of_lt (hr₀_neg_deriv y hy)]) henergy
  simpa using h

/-! ### Section 3.3: Generalized Separable Solutions with Time-Dependent Amplitude -/

/-- Four-equation ODE/DDE system for `r(x, t) = r₀(t)`, `φ(x, t) = a(t) x² + b(t) x + c(t)`. -/
@[expose] def IsGenSepTimeAmpVarSystemOn (k : ℝ) (τ : ℝ → ℝ) (F : ℝ → ℝ → ℝ)
    (T : Set ℝ) (r₀ a b c : ℝ → ℝ) : Prop :=
  ∀ t ∈ T, DifferentiableAt ℝ r₀ t ∧ DifferentiableAt ℝ a t ∧
    DifferentiableAt ℝ b t ∧ DifferentiableAt ℝ c t ∧
    deriv a t = -4 * k * (a t) ^ 2 ∧ deriv b t = -4 * k * a t * b t ∧
    deriv c t = -k * (b t) ^ 2 + F (r₀ t) (r₀ (t - τ t)) ∧ deriv r₀ t = -2 * k * a t * r₀ t

theorem isGenSepTimeAmpVarSystemOn_def (k : ℝ) (τ : ℝ → ℝ) (F : ℝ → ℝ → ℝ)
    (T : Set ℝ) (r₀ a b c : ℝ → ℝ) : IsGenSepTimeAmpVarSystemOn k τ F T r₀ a b c =
      ∀ t ∈ T, DifferentiableAt ℝ r₀ t ∧ DifferentiableAt ℝ a t ∧
        DifferentiableAt ℝ b t ∧ DifferentiableAt ℝ c t ∧
        deriv a t = -4 * k * (a t) ^ 2 ∧ deriv b t = -4 * k * a t * b t ∧
        deriv c t = -k * (b t) ^ 2 + F (r₀ t) (r₀ (t - τ t)) ∧
        deriv r₀ t = -2 * k * a t * r₀ t := rfl

/-- Any solution `(r₀, a, b, c)` of the ODE/DDE system solves the variable-delay polar PDE. -/
theorem genSepTimeAmp_isPolarVarSolOn_of_system {k : ℝ} {τ : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {r₀ a b c : ℝ → ℝ}
    (hsys : IsGenSepTimeAmpVarSystemOn k τ F { t | ∃ x, (x, t) ∈ D } r₀ a b c) :
    IsPolarVarSystemSolOn k (fun _ s ↦ τ s) F D
      (fun _ t ↦ r₀ t) (fun x t ↦ a t * x ^ 2 + b t * x + c t) := by
  rw [isGenSepTimeAmpVarSystemOn_def] at hsys; rw [isPolarVarSystemSolOn_def]; intro x t hxt
  obtain ⟨hr₀, ha, hb, hc, hda, hdb, hdc, hdr₀⟩ := hsys t ⟨x, hxt⟩
  have hφ_x : ∀ s y : ℝ, HasDerivAt (fun z ↦ a s * z ^ 2 + b s * z + c s)
      (2 * a s * y + b s) y := fun s y ↦
    (((hasDerivAt_pow 2 y).const_mul (a s)).add ((hasDerivAt_id y).const_mul (b s))).add_const
      (c s) |>.congr_deriv (by simp only [Nat.reduceSubDiff, pow_one]; ring)
  have hrdx_val : ∀ y s : ℝ, rdx (fun _ u ↦ r₀ u) y s = 0 :=
    fun y s ↦ by rw [rdx_apply, deriv_const]
  have hφdx_val : ∀ y s : ℝ, rdx (fun z u ↦ a u * z ^ 2 + b u * z + c u) y s = 2 * a s * y + b s :=
    fun y s ↦ by rw [rdx_apply]; exact (hφ_x s y).deriv
  have hφdxx : HasDerivAt (fun y ↦ 2 * a t * y + b t) (2 * a t) x := by
    simpa using ((hasDerivAt_id x).const_mul (2 * a t)).add_const (b t)
  refine ⟨hr₀, ((ha.mul_const (x ^ 2)).add (hb.mul_const x)).add hc, differentiableAt_const (r₀ t),
    by simp only [hrdx_val]; exact differentiableAt_const 0, (hφ_x t x).differentiableAt,
    by simp only [hφdx_val]; exact hφdxx.differentiableAt, ?_, ?_⟩
  · rw [polarRealVarSystemRes1_apply, rdt_apply, rdxx_apply]
    simp only [hrdx_val, hφdx_val, deriv_const]
    have hφdt_val : deriv (fun s ↦ a s * x ^ 2 + b s * x + c s) t =
        deriv a t * x ^ 2 + deriv b t * x + deriv c t :=
      (((ha.hasDerivAt.mul_const (x ^ 2)).add (hb.hasDerivAt.mul_const x)).add hc.hasDerivAt).deriv
    rw [hφdt_val, hda, hdb, hdc]; ring
  · rw [polarRealSystemRes2_apply, rdt_apply, rdxx_apply]
    simp only [hrdx_val, hφdx_val, hφdxx.deriv, hdr₀]; ring

/-- Nonnegative solutions `(r₀, a, b, c)` of the ODE/DDE system solve the variable-delay NLS. -/
theorem genSepTimeAmp_isVarSolOn_of_system {k : ℝ} {τ : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {r₀ a b c : ℝ → ℝ}
    (hsys : IsGenSepTimeAmpVarSystemOn k τ F { t | ∃ x, (x, t) ∈ D } r₀ a b c)
    (hr_nonneg : ∀ x t : ℝ, (x, t) ∈ D → 0 ≤ r₀ t ∧ 0 ≤ r₀ (t - τ t)) :
    IsDelayNlsVarSolOn k (fun _ s ↦ τ s) F D
      (polarAnsatz (fun _ t ↦ r₀ t) (fun x t ↦ a t * x ^ 2 + b t * x + c t)) := by
  rw [isDelayNlsVarSolOn_def]; intro x t hxt
  have hpol := genSepTimeAmp_isPolarVarSolOn_of_system hsys
  rw [isPolarVarSystemSolOn_def] at hpol
  obtain ⟨hr_t, hφ_t, _, hrx, _, hφx, hres1, hres2⟩ := hpol x t hxt
  exact polar_pointwise_to_delayNlsVar (hr_nonneg x t hxt).1 (hr_nonneg x t hxt).2 hr_t hφ_t
    (fun _ ↦ differentiableAt_const (r₀ t))
    (fun y ↦ (((differentiableAt_id.pow 2).const_mul (a t)).add
      (differentiableAt_id.const_mul (b t))).add_const (c t)) hrx hφx hres1 hres2

/-- Constant-delay specialization of `genSepTimeAmp_isVarSolOn_of_system`. -/
theorem genSepTimeAmp_isSolOn_of_system {k τ₀ : ℝ} {F : ℝ → ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {r₀ a b c : ℝ → ℝ}
    (hsys : IsGenSepTimeAmpVarSystemOn k (fun _ ↦ τ₀) F { t | ∃ x, (x, t) ∈ D } r₀ a b c)
    (hr_nonneg : ∀ x t : ℝ, (x, t) ∈ D → 0 ≤ r₀ t ∧ 0 ≤ r₀ (t - τ₀)) : IsDelayNlsSolOn k τ₀ F D
      (polarAnsatz (fun _ t ↦ r₀ t) (fun x t ↦ a t * x ^ 2 + b t * x + c t)) := by
  rw [← isDelayNlsVarSolOn_const_iff]; exact genSepTimeAmp_isVarSolOn_of_system hsys hr_nonneg

private lemma genSep_quad_base_odes {k C₁ C₂ C₃ t : ℝ} (hk : k ≠ 0) (ht : 0 < t + C₁) :
    let r₀ : ℝ → ℝ := fun s ↦ C₃ / Real.sqrt (s + C₁)
    let a : ℝ → ℝ := fun s ↦ 1 / (4 * k * (s + C₁))
    let b : ℝ → ℝ := fun s ↦ C₂ / (2 * k * (s + C₁))
    DifferentiableAt ℝ r₀ t ∧ DifferentiableAt ℝ a t ∧ DifferentiableAt ℝ b t ∧
    HasDerivAt (fun s ↦ C₂ ^ 2 / (4 * k * (s + C₁))) (-C₂ ^ 2 / (4 * k * (t + C₁) ^ 2)) t ∧
    deriv a t = -4 * k * (a t) ^ 2 ∧ deriv b t = -4 * k * a t * b t ∧
    -C₂ ^ 2 / (4 * k * (t + C₁) ^ 2) = -k * (b t) ^ 2 ∧ deriv r₀ t = -2 * k * a t * r₀ t := by
  intro r₀ a b
  have ht_ne : t + C₁ ≠ 0 := ne_of_gt ht
  have hsqrt_ne : Real.sqrt (t + C₁) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr ht)
  have h4k : 4 * k ≠ 0 := mul_ne_zero (by norm_num) hk
  have hr₀_d := hasDerivAt_const_div_sqrt_linear (C₃ := C₃) ht
  have ha_d := hasDerivAt_const_div_linear (α := 4 * k) (β := 1) h4k ht_ne
  have hb_d :=
    hasDerivAt_const_div_linear (α := 2 * k) (β := C₂) (mul_ne_zero (by norm_num) hk) ht_ne
  refine ⟨hr₀_d.differentiableAt, ha_d.differentiableAt, hb_d.differentiableAt,
    hasDerivAt_const_div_linear (α := 4 * k) (β := C₂ ^ 2) h4k ht_ne, ?_, ?_, ?_, ?_⟩
  · rw [ha_d.deriv]; dsimp [a]; field_simp [hk, ht_ne]
  · rw [hb_d.deriv]; dsimp [a, b]; field_simp [hk, ht_ne]
  · dsimp [b]; field_simp [hk, ht_ne]; ring
  · rw [hr₀_d.deriv]; dsimp [a, r₀]; field_simp [hk, ht_ne, hsqrt_ne]; ring

/-- Explicit amplitude `r₀(t) = C₃ / √(t + C₁)` for the generalized separable quadrature family. -/
@[expose] noncomputable def genSepTimeAmpQuadratureAmp (C₁ C₃ t : ℝ) : ℝ :=
  C₃ / Real.sqrt (t + C₁)

/-- Explicit quadrature phase
`φ(x, t) = (x + C₂)² / (4 k (t + C₁)) + ∫_{t₀}^t F(r₀(s), r₀(s - τ(s))) ds + C₄`. -/
@[expose] noncomputable def genSepTimeAmpQuadraturePhase (k : ℝ) (τ : ℝ → ℝ) (F : ℝ → ℝ → ℝ)
    (C₁ C₂ C₃ C₄ t₀ x t : ℝ) : ℝ :=
  (x + C₂) ^ 2 / (4 * k * (t + C₁)) +
    (∫ s in t₀..t, F (C₃ / Real.sqrt (s + C₁)) (C₃ / Real.sqrt (s - τ s + C₁))) + C₄

@[simp, grind =]
theorem genSepTimeAmpQuadratureAmp_apply (C₁ C₃ t : ℝ) :
    genSepTimeAmpQuadratureAmp C₁ C₃ t = C₃ / Real.sqrt (t + C₁) := rfl

@[simp, grind =]
theorem genSepTimeAmpQuadraturePhase_apply (k : ℝ) (τ : ℝ → ℝ) (F : ℝ → ℝ → ℝ)
    (C₁ C₂ C₃ C₄ t₀ x t : ℝ) : genSepTimeAmpQuadraturePhase k τ F C₁ C₂ C₃ C₄ t₀ x t =
      (x + C₂) ^ 2 / (4 * k * (t + C₁)) +
        (∫ s in t₀..t, F (C₃ / Real.sqrt (s + C₁)) (C₃ / Real.sqrt (s - τ s + C₁))) + C₄ := rfl

private lemma genSep_quad_ansatz_eq {k C₁ C₂ C₃ : ℝ} (hk : k ≠ 0) (ψ : ℝ → ℝ) :
    polarAnsatz (fun _ t ↦ genSepTimeAmpQuadratureAmp C₁ C₃ t)
      (fun x t ↦ (x + C₂) ^ 2 / (4 * k * (t + C₁)) + ψ t) =
    polarAnsatz (fun _ t ↦ C₃ / Real.sqrt (t + C₁)) (fun x t ↦ (1 / (4 * k * (t + C₁))) * x ^ 2 +
        (C₂ / (2 * k * (t + C₁))) * x + (C₂ ^ 2 / (4 * k * (t + C₁)) + ψ t)) := by
  ext x t; rw [polarAnsatz_apply, polarAnsatz_apply, genSepTimeAmpQuadratureAmp_apply]
  congr 2; congr 1; exact congrArg Complex.ofReal (by field_simp [hk]; ring)

/-- Explicit quadrature solution of the variable-delay nonlinear Schrödinger equation (Remark 4). -/
theorem genSepTimeAmpQuadrature_isVarSolOn {k C₁ C₂ C₃ C₄ t₀ : ℝ} (hk : k ≠ 0) (hC₃ : 0 ≤ C₃)
    {τ : ℝ → ℝ} (hτ : Continuous τ) {F : ℝ → ℝ → ℝ} (hF : Continuous (Function.uncurry F))
    (hdom : ∀ x t : ℝ, (x, t) ∈ { p : ℝ × ℝ | 0 < p.2 + C₁ ∧ 0 < p.2 - τ p.2 + C₁ } →
      ∀ s ∈ Set.uIcc t₀ t, 0 < s + C₁ ∧ 0 < s - τ s + C₁) : IsDelayNlsVarSolOn k (fun _ s ↦ τ s) F
      { p : ℝ × ℝ | 0 < p.2 + C₁ ∧ 0 < p.2 - τ p.2 + C₁ }
      (polarAnsatz (fun _ t ↦ genSepTimeAmpQuadratureAmp C₁ C₃ t)
        (genSepTimeAmpQuadraturePhase k τ F C₁ C₂ C₃ C₄ t₀)) := by
  let D : Set (ℝ × ℝ) := { p : ℝ × ℝ | 0 < p.2 + C₁ ∧ 0 < p.2 - τ p.2 + C₁ }
  let g : ℝ → ℝ := fun s ↦ F (C₃ / Real.sqrt (s + C₁)) (C₃ / Real.sqrt (s - τ s + C₁))
  let c : ℝ → ℝ := fun t ↦ C₂ ^ 2 / (4 * k * (t + C₁)) + (∫ s in t₀..t, g s) + C₄
  have hsys : IsGenSepTimeAmpVarSystemOn k τ F { t | ∃ x, (x, t) ∈ D }
      (fun t ↦ C₃ / Real.sqrt (t + C₁)) (fun t ↦ 1 / (4 * k * (t + C₁)))
      (fun t ↦ C₂ / (2 * k * (t + C₁))) c := by
    rw [isGenSepTimeAmpVarSystemOn_def]; rintro t ⟨x, ht1, ht2⟩; dsimp [D] at ht1 ht2
    obtain ⟨hr₀, ha, hb, hc1_d, hda, hdb, hcb, hdr₀⟩ :=
      genSep_quad_base_odes (C₂ := C₂) (C₃ := C₃) hk ht1
    have hg_cont_at : ∀ s : ℝ, 0 < s + C₁ → 0 < s - τ s + C₁ → ContinuousAt g s := fun s hs1 hs2 ↦
      hF.continuousAt.comp ((continuousAt_const.div (Real.continuous_sqrt.continuousAt.comp
            (continuous_id.add continuous_const).continuousAt)
            (ne_of_gt (Real.sqrt_pos.mpr hs1))).prodMk
          (continuousAt_const.div (Real.continuous_sqrt.continuousAt.comp
            ((continuous_id.sub hτ).add continuous_const).continuousAt)
            (ne_of_gt (Real.sqrt_pos.mpr hs2))))
    have hc_deriv : HasDerivAt c (-C₂ ^ 2 / (4 * k * (t + C₁) ^ 2) + g t) t := by
      simpa [c] using (hc1_d.add (intervalIntegral.integral_hasDerivAt_right
        (ContinuousOn.intervalIntegrable fun s hs ↦
          let ⟨hs1, hs2⟩ := hdom x t ⟨ht1, ht2⟩ s hs; (hg_cont_at s hs1 hs2).continuousWithinAt)
        (ContinuousOn.stronglyMeasurableAtFilter
          ((isOpen_lt continuous_const (continuous_id.add continuous_const)).inter
            (isOpen_lt continuous_const ((continuous_id.sub hτ).add continuous_const)))
          (fun s hs ↦ (hg_cont_at s hs.1 hs.2).continuousWithinAt) t ⟨ht1, ht2⟩)
        (hg_cont_at t ht1 ht2))).add_const C₄
    refine ⟨hr₀, ha, hb, hc_deriv.differentiableAt, hda, hdb, ?_, hdr₀⟩; rw [hc_deriv.deriv, hcb]
  rw [show genSepTimeAmpQuadraturePhase k τ F C₁ C₂ C₃ C₄ t₀ =
      fun x t ↦ (x + C₂) ^ 2 / (4 * k * (t + C₁)) + ((∫ s in t₀..t, g s) + C₄) from
      funext fun x ↦ funext fun t ↦ by rw [genSepTimeAmpQuadraturePhase_apply]; ring,
    genSep_quad_ansatz_eq hk]
  convert genSepTimeAmp_isVarSolOn_of_system hsys
    (fun _ t _ ↦ ⟨div_nonneg hC₃ (Real.sqrt_nonneg _), div_nonneg hC₃ (Real.sqrt_nonneg _)⟩) using 2
  ext x t; dsimp [c]; ring

/-- Constant-delay specialization of `genSepTimeAmpQuadrature_isVarSolOn`. -/
theorem genSepTimeAmpQuadrature_isSolOn {k C₁ C₂ C₃ C₄ t₀ τ₀ : ℝ} (hk : k ≠ 0) (hC₃ : 0 ≤ C₃)
    {F : ℝ → ℝ → ℝ} (hF : Continuous (Function.uncurry F))
    (hdom : ∀ x t : ℝ, (x, t) ∈ { p : ℝ × ℝ | 0 < p.2 + C₁ ∧ 0 < p.2 - τ₀ + C₁ } →
      ∀ s ∈ Set.uIcc t₀ t, 0 < s + C₁ ∧ 0 < s - τ₀ + C₁) : IsDelayNlsSolOn k τ₀ F
      { p : ℝ × ℝ | 0 < p.2 + C₁ ∧ 0 < p.2 - τ₀ + C₁ }
      (polarAnsatz (fun _ t ↦ genSepTimeAmpQuadratureAmp C₁ C₃ t)
        (genSepTimeAmpQuadraturePhase k (fun _ ↦ τ₀) F C₁ C₂ C₃ C₄ t₀)) := by
  rw [← isDelayNlsVarSolOn_const_iff]
  exact genSepTimeAmpQuadrature_isVarSolOn hk hC₃ continuous_const hF hdom

/-- Elementary logarithmic phase `(x + C₂)² / (4 k (t + C₁)) + b C₃² ln(t - τ₀ + C₁) + C₄`. -/
@[expose] noncomputable def genSepTimeAmpCubicPhase (k b C₁ C₂ C₃ C₄ τ₀ x t : ℝ) : ℝ :=
  (x + C₂) ^ 2 / (4 * k * (t + C₁)) + b * C₃ ^ 2 * Real.log (t - τ₀ + C₁) + C₄

@[simp, grind =]
theorem genSepTimeAmpCubicPhase_apply (k b C₁ C₂ C₃ C₄ τ₀ x t : ℝ) :
    genSepTimeAmpCubicPhase k b C₁ C₂ C₃ C₄ τ₀ x t =
      (x + C₂) ^ 2 / (4 * k * (t + C₁)) + b * C₃ ^ 2 * Real.log (t - τ₀ + C₁) + C₄ := rfl

/-- Elementary exact solution for the cubic delay potential `F(|u|, |ū|) = b |ū|²`. -/
theorem genSepTimeAmpCubic_isSolOn {k b C₁ C₂ C₃ C₄ τ₀ : ℝ} (hk : k ≠ 0) (hC₃ : 0 ≤ C₃) :
    IsDelayNlsSolOn k τ₀ (cubicDelayPot1 b) { p : ℝ × ℝ | 0 < p.2 + C₁ ∧ 0 < p.2 - τ₀ + C₁ }
      (polarAnsatz (fun _ t ↦ genSepTimeAmpQuadratureAmp C₁ C₃ t)
        (genSepTimeAmpCubicPhase k b C₁ C₂ C₃ C₄ τ₀)) := by
  let D : Set (ℝ × ℝ) := { p : ℝ × ℝ | 0 < p.2 + C₁ ∧ 0 < p.2 - τ₀ + C₁ }
  let c : ℝ → ℝ := fun t ↦
    C₂ ^ 2 / (4 * k * (t + C₁)) + b * C₃ ^ 2 * Real.log (t - τ₀ + C₁) + C₄
  have hsys : IsGenSepTimeAmpVarSystemOn k (fun _ ↦ τ₀) (cubicDelayPot1 b)
      { t | ∃ x, (x, t) ∈ D } (fun t ↦ C₃ / Real.sqrt (t + C₁))
      (fun t ↦ 1 / (4 * k * (t + C₁))) (fun t ↦ C₂ / (2 * k * (t + C₁))) c := by
    rw [isGenSepTimeAmpVarSystemOn_def]; rintro t ⟨_, ht1, ht2⟩; dsimp [D] at ht1 ht2
    obtain ⟨hr₀, ha, hb, hc1_d, hda, hdb, hcb, hdr₀⟩ :=
      genSep_quad_base_odes (C₂ := C₂) (C₃ := C₃) hk ht1
    have hlin2 : HasDerivAt (fun s ↦ s - τ₀ + C₁) 1 t := by
      simpa using ((hasDerivAt_id t).sub_const τ₀).add_const C₁
    have hc_deriv : HasDerivAt c
        (-C₂ ^ 2 / (4 * k * (t + C₁) ^ 2) + b * C₃ ^ 2 * (1 / (t - τ₀ + C₁))) t := by
      simpa [c] using (hc1_d.add ((hlin2.log (ne_of_gt ht2)).const_mul (b * C₃ ^ 2))).add_const C₄
    refine ⟨hr₀, ha, hb, hc_deriv.differentiableAt, hda, hdb, ?_, hdr₀⟩
    rw [hc_deriv.deriv, hcb, cubicDelayPot1_apply, div_pow C₃ _ 2, Real.sq_sqrt (le_of_lt ht2)]
    field_simp [ne_of_gt ht2]
  rw [show genSepTimeAmpCubicPhase k b C₁ C₂ C₃ C₄ τ₀ = fun x t ↦
      (x + C₂) ^ 2 / (4 * k * (t + C₁)) + (b * C₃ ^ 2 * Real.log (t - τ₀ + C₁) + C₄) from
      funext fun x ↦ funext fun t ↦ by rw [genSepTimeAmpCubicPhase_apply]; ring,
    genSep_quad_ansatz_eq hk]
  convert genSepTimeAmp_isSolOn_of_system hsys
    (fun _ t _ ↦ ⟨div_nonneg hC₃ (Real.sqrt_nonneg _), div_nonneg hC₃ (Real.sqrt_nonneg _)⟩) using 2
  ext x t; dsimp [c]; ring

end Papers.arxiv_2411_19349
