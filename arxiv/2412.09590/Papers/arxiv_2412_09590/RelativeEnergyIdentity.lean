module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhishek Chaudhary, Ujjwal Koley, Emil
   Wiedemann, "Dissipative measure-valued solutions and weak-strong uniqueness for the Euler
   alignment system", arXiv:2412.09590, https://arxiv.org/abs/2412.09590, DOI:
   https://doi.org/10.1007/s00028-025-01150-1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2412.09590/README.md.
-/

public import Papers.arxiv_2412_09590.RelativeEnergyBounds

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Relative Energy Identity for the Euler Alignment System

This module defines the nonlocal relative dissipation `nonlocalRelDiss` and remainder functionals
`reTermI1`–`reTermI4`, proves integrability and a.e. boundedness of `relativeEnergy` and
`nonlocalRelDiss`, and derives the Section 4.1 relative energy inequality (`\eqref{RE100}`)
comparing a dissipative measure-valued solution `[\nu, \mathcal{D}]` with a smooth classical
solution `(r, \mathbf{U})` of the Euler alignment system on `(0, T) \times \mathbb{T}^d`, all under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2412.09590».nonlocalRelDiss`,
  `Papers.«arxiv-2412.09590».reTermI1`, `Papers.«arxiv-2412.09590».reTermI2`,
  `Papers.«arxiv-2412.09590».reTermI3`, `Papers.«arxiv-2412.09590».reTermI4`: nonlocal relative
  dissipation and the four remainder functionals in `\eqref{RE100}`.
- `Papers.«arxiv-2412.09590».integrableOn_relativeEnergy`,
  `Papers.«arxiv-2412.09590».exists_relativeEnergy_ae_le`,
  `Papers.«arxiv-2412.09590».integrableOn_nonlocalRelDiss_integrand`: integrability and a.e.
  boundedness of the relative energy and nonlocal dissipation functionals.
- `Papers.«arxiv-2412.09590».integrableOn_add_mul_of_bdd`,
  `Papers.«arxiv-2412.09590».slice_relativeEnergy_expand`: integrability of the defect weight
  product and slicewise algebraic decomposition of `relativeEnergy`.

## Source correspondence

- `arXiv:2412.09590` (`main.tex`), Section 4.1
  (`\eqref{RE1}`–`\eqref{RE9}`, `\eqref{today 001}`–`\eqref{today 003}`, `\eqref{RE100}`).
  See `README.md` (`## Formalization Notes`, Note 4) for the sign and `1/2`-factor adjustments in
  `reTermI2` and `reTermI4`.
-/

public section

namespace Papers.arxiv_2412_09590

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### 1. Nonlocal relative dissipation, remainder functionals, and $L^\infty_t$ bounds -/

/-- Nonlocal relative alignment dissipation functional
$\int_0^\tau \int_{\mathbb{T}^d \times \mathbb{T}^d} \langle \nu^2_{t,x,y};
s s' |(\mathbf{v} - \mathbf{v}') - (\mathbf{U}(t, x) - \mathbf{U}(t, y))|^2 \rangle
\kappa_\lambda(x - y)\,dx\,dy\,dt$. -/
noncomputable def nonlocalRelDiss {d : ℕ} (lam : ℝ)
    (ν : ℝ × PeriodicTorus d → Measure (StateSpace d))
    (U : ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)) (τ : ℝ) : ℝ :=
  ∫ t in Ioo 0 τ, ∫ p : PeriodicTorus d × PeriodicTorus d,
    youngPairing (binaryTensorYoungMeasure ν (t, p)) (fun w ↦
      stateDensity w.1 * stateDensity w.2 *
        ‖(stateVel w.1 - stateVel w.2) - (U t p.1 - U t p.2)‖ ^ 2) *
      periodicFracKernel lam (p.1 - p.2)

lemma nonlocalRelDiss_def {d : ℕ} (lam : ℝ)
    (ν : ℝ × PeriodicTorus d → Measure (StateSpace d))
    (U : ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    nonlocalRelDiss lam ν U τ =
      ∫ t in Ioo 0 τ, ∫ p : PeriodicTorus d × PeriodicTorus d,
        youngPairing (binaryTensorYoungMeasure ν (t, p)) (fun w ↦
          stateDensity w.1 * stateDensity w.2 *
            ‖(stateVel w.1 - stateVel w.2) - (U t p.1 - U t p.2)‖ ^ 2) *
          periodicFracKernel lam (p.1 - p.2) := by rfl

theorem nonlocalRelDiss_nonneg {d : ℕ} (lam : ℝ)
    (ν : ℝ × PeriodicTorus d → Measure (StateSpace d))
    (U : ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    0 ≤ nonlocalRelDiss lam ν U τ := by
  rw [nonlocalRelDiss_def]
  refine setIntegral_nonneg measurableSet_Ioo fun t _ ↦ integral_nonneg fun p ↦
    mul_nonneg ?_ (periodicFracKernel_nonneg lam _)
  rw [youngPairing_apply]
  exact integral_nonneg fun w ↦
    mul_nonneg (mul_nonneg (stateDensity_nonneg w.1) (stateDensity_nonneg w.2)) (sq_nonneg _)

/-- First relative energy remainder term $I_1(\tau)$ from `\eqref{RE100}`:
$\int_0^\tau \int_{\mathbb{T}^d} \langle \nu_{t,x}; s (\mathbf{v} - \mathbf{U}(t, x)) \cdot
\nabla \mathbf{U}(t, x) \cdot (\mathbf{U}(t, x) - \mathbf{v}) \rangle\,dx\,dt$. -/
noncomputable def reTermI1 {d : ℕ} (ν : ℝ × PeriodicTorus d → Measure (StateSpace d))
    (U : ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)) (τ : ℝ) : ℝ :=
  ∫ t in Ioo 0 τ, ∫ x : PeriodicTorus d,
    youngPairing (ν (t, x)) (fun z ↦ stateDensity z *
      ⟪torusConvDeriv (U t) x (stateVel z - U t x), U t x - stateVel z⟫)

lemma reTermI1_def {d : ℕ} (ν : ℝ × PeriodicTorus d → Measure (StateSpace d))
    (U : ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    reTermI1 ν U τ = ∫ t in Ioo 0 τ, ∫ x : PeriodicTorus d,
      youngPairing (ν (t, x)) (fun z ↦ stateDensity z *
        ⟪torusConvDeriv (U t) x (stateVel z - U t x), U t x - stateVel z⟫) := by rfl

/-- Second relative energy remainder term $I_2(\tau)$ from `\eqref{RE7}` and `\eqref{RE100}`
(with exact minus sign):
$-\int_0^\tau \int_{\mathbb{T}^d} \langle \nu_{t,x}; p(s \mid r(t, x)) \rangle
\,\mathrm{div}\,\mathbf{U}(t, x)\,dx\,dt$. -/
noncomputable def reTermI2 {d : ℕ} (γ : ℝ)
    (ν : ℝ × PeriodicTorus d → Measure (StateSpace d))
    (r : ℝ → PeriodicTorus d → ℝ)
    (U : ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)) (τ : ℝ) : ℝ :=
  - ∫ t in Ioo 0 τ, ∫ x : PeriodicTorus d,
    youngPairing (ν (t, x)) (fun z ↦ relativePressure γ (stateDensity z) (r t x)) *
      torusDiv (U t) x

lemma reTermI2_def {d : ℕ} (γ : ℝ)
    (ν : ℝ × PeriodicTorus d → Measure (StateSpace d))
    (r : ℝ → PeriodicTorus d → ℝ)
    (U : ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    reTermI2 γ ν r U τ = - ∫ t in Ioo 0 τ, ∫ x : PeriodicTorus d,
      youngPairing (ν (t, x)) (fun z ↦ relativePressure γ (stateDensity z) (r t x)) *
        torusDiv (U t) x := by rfl

/-- Third relative energy remainder term $I_3(\tau)$ from `\eqref{today 003}` and
`\eqref{RE100}`:
$\int_0^\tau \int_{\mathbb{T}^d} \langle \nu_{t,x}; (s - r(t, x)) (\mathbf{U}(t, x) -
\mathbf{v}) \rangle \cdot \mathrm{P.V.}\int_{\mathbb{T}^d} (\mathbf{U}(t, y) -
\mathbf{U}(t, x)) \kappa_\lambda(x - y) r(t, y)\,dy\,dx\,dt$. -/
noncomputable def reTermI3 {d : ℕ} (lam : ℝ)
    (ν : ℝ × PeriodicTorus d → Measure (StateSpace d))
    (r : ℝ → PeriodicTorus d → ℝ)
    (U : ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)) (τ : ℝ) : ℝ :=
  ∫ t in Ioo 0 τ, ∫ x : PeriodicTorus d,
    youngPairing (ν (t, x)) (fun z ↦
      (stateDensity z - r t x) * ⟪U t x - stateVel z, alignmentForcePV lam (r t) (U t) x⟫)

lemma reTermI3_def {d : ℕ} (lam : ℝ)
    (ν : ℝ × PeriodicTorus d → Measure (StateSpace d))
    (r : ℝ → PeriodicTorus d → ℝ)
    (U : ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    reTermI3 lam ν r U τ = ∫ t in Ioo 0 τ, ∫ x : PeriodicTorus d,
      youngPairing (ν (t, x)) (fun z ↦
        (stateDensity z - r t x) *
          ⟪U t x - stateVel z, alignmentForcePV lam (r t) (U t) x⟫) := by rfl

/-- Fourth relative energy remainder term $I_4(\tau)$ from `\eqref{RE9}` and `\eqref{RE100}`
(preserving the exact factor $-1/2$):
$-\frac{1}{2} \int_0^\tau \int_{\mathbb{T}^d \times \mathbb{T}^d} \langle \nu^2_{t,x,y};
(s s' - r(t, x) r(t, y)) \langle \mathbf{U}(t, x) - \mathbf{U}(t, y),
(\mathbf{v} - \mathbf{v}') - (\mathbf{U}(t, x) - \mathbf{U}(t, y)) \rangle \rangle
\kappa_\lambda(x - y)\,dx\,dy\,dt$. -/
noncomputable def reTermI4 {d : ℕ} (lam : ℝ)
    (ν : ℝ × PeriodicTorus d → Measure (StateSpace d))
    (r : ℝ → PeriodicTorus d → ℝ)
    (U : ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)) (τ : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * ∫ t in Ioo 0 τ, ∫ p : PeriodicTorus d × PeriodicTorus d,
    youngPairing (binaryTensorYoungMeasure ν (t, p)) (fun w ↦
      (stateDensity w.1 * stateDensity w.2 - r t p.1 * r t p.2) *
        ⟪U t p.1 - U t p.2,
          (stateVel w.1 - stateVel w.2) - (U t p.1 - U t p.2)⟫) *
      periodicFracKernel lam (p.1 - p.2)

lemma reTermI4_def {d : ℕ} (lam : ℝ)
    (ν : ℝ × PeriodicTorus d → Measure (StateSpace d))
    (r : ℝ → PeriodicTorus d → ℝ)
    (U : ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    reTermI4 lam ν r U τ = -(1 / 2 : ℝ) * ∫ t in Ioo 0 τ, ∫ p : PeriodicTorus d × PeriodicTorus d,
      youngPairing (binaryTensorYoungMeasure ν (t, p)) (fun w ↦
        (stateDensity w.1 * stateDensity w.2 - r t p.1 * r t p.2) *
          ⟪U t p.1 - U t p.2,
            (stateVel w.1 - stateVel w.2) - (U t p.1 - U t p.2)⟫) *
        periodicFracKernel lam (p.1 - p.2) := by rfl

/-- Zero-extension of `f : ℝ → PeriodicTorus d → E` outside `[0, T] × 𝕋^d`. -/
noncomputable def restrictIcc {d : ℕ} {E : Type*} [Zero E] (T : ℝ)
    (f : ℝ → PeriodicTorus d → E) : ℝ × PeriodicTorus d → E :=
  (Icc 0 T ×ˢ (univ : Set (PeriodicTorus d))).indicator (uncurry f)

lemma measurable_restrictIcc {d : ℕ} {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] [Zero E] {T : ℝ} {f : ℝ → PeriodicTorus d → E}
    (hf : ContinuousOn (uncurry f) (Icc 0 T ×ˢ univ)) : Measurable (restrictIcc T f) :=
  measurable_indicator_Icc_of_continuousOn hf

lemma restrictIcc_eq {d : ℕ} {E : Type*} [Zero E] {T : ℝ}
    {f : ℝ → PeriodicTorus d → E} {t : ℝ} (ht : t ∈ Icc 0 T) (x : PeriodicTorus d) :
    restrictIcc T f (t, x) = f t x :=
  indicator_of_mem (⟨ht, mem_univ x⟩ : (t, x) ∈ Icc 0 T ×ˢ univ) _

private lemma measurable_restrictIcc_sub {d : ℕ} {T : ℝ}
    {U : ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
    (hU : ContinuousOn (uncurry U) (Icc 0 T ×ˢ univ)) :
    Measurable (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦
      restrictIcc T U (q.1, q.2.1) - restrictIcc T U (q.1, q.2.2)) := by
  have hU_m := measurable_restrictIcc hU
  exact (hU_m.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).sub
    (hU_m.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))

lemma relativeEnergy_pairing_integrableOn_and_bdd {d : ℕ} {T lam γ : ℝ}
    (hT : 0 < T) (hγ : 2 ≤ γ) {ν₀ : PeriodicTorus d → Measure (StateSpace d)}
    {ν : ℝ × PeriodicTorus d → Measure (StateSpace d)} {D : ℝ → ℝ}
    (hsol : IsDissipativeMeasureValuedSol T lam γ ν₀ ν D)
    {r : ℝ → PeriodicTorus d → ℝ} {U : ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
    (hsmooth : IsSmoothEulerAlignmentSol T lam γ r U) :
    ∃ K ≥ 0, (∀ᵐ t ∂volume.restrict (Ioo 0 T),
        Integrable (fun x : PeriodicTorus d ↦
          youngPairing (ν (t, x)) (relativeEnergyIntegrand γ (r t) (U t) x)) volume ∧
        relativeEnergy γ (fun x ↦ ν (t, x)) (r t) (U t) ≤ K) ∧
      IntegrableOn (fun t ↦ relativeEnergy γ (fun x ↦ ν (t, x)) (r t) (U t))
        (Ioo 0 T) volume := by
  have hγ1 : 1 < γ := by linarith
  obtain ⟨r_min, r_max, hr_min_pos, _, hr_mm⟩ := exists_r_min_max_of_isSmooth hT hsmooth
  obtain ⟨MU, _, hMU⟩ := hsmooth.U_c1.torusC1Norm_bdd hT.le
  have hr_m := measurable_restrictIcc hsmooth.r_c1.continuousOn
  have hU_m := measurable_restrictIcc hsmooth.U_c1.continuousOn
  let F_ext : ℝ × PeriodicTorus d → StateSpace d → ℝ := fun q z ↦
    (1 / 2 : ℝ) * stateDensity z * ‖stateVel z - restrictIcc T U q‖ ^ 2 +
      relativePressurePotential γ (stateDensity z) (restrictIcc T r q)
  have hF_car : IsCaratheodoryIntegrand F_ext :=
    ⟨fun z ↦ ((measurable_const (a := (1 / 2 : ℝ) * stateDensity z)).mul
        ((measurable_const (a := stateVel z).sub hU_m).norm.pow_const 2)).add
        ((continuous_relativePressurePotential hγ1.le).measurable.comp
          (measurable_const.prodMk hr_m)),
      fun _ ↦ ((continuous_const.mul (continuous_stateDensity d)).mul
        (((continuous_stateVel d).sub continuous_const).norm.pow 2)).add
        ((continuous_relativePressurePotential hγ1.le).comp
          ((continuous_stateDensity d).prodMk continuous_const))⟩
  have hF_eq : ∀ t ∈ Icc 0 T, ∀ x z,
      relativeEnergyIntegrand γ (r t) (U t) x z = F_ext (t, x) z := fun t ht x z ↦ by
    simp [F_ext, relativeEnergyIntegrand_def, restrictIcc_eq ht x]
  set C₁ : ℝ := max 1 (MU ^ 2 + (γ - 1)⁻¹ + r_max ^ γ)
  have hbd : ∀ t ∈ Icc 0 T, ∀ x z,
      |relativeEnergyIntegrand γ (r t) (U t) x z| ≤
        C₁ * stateGrowth γ z + (0 : ℝ) * ‖stateVel z‖ ^ 2 := fun t ht x z ↦ by
    have hrx : 0 < r t x := hr_min_pos.trans_le (hr_mm t ht x).1
    have hUx := (norm_le_torusC1Norm (hsmooth.U_c1.isC1Torus ht) x).trans (hMU t ht)
    rw [abs_of_nonneg (relativeEnergyIntegrand_nonneg hγ1 hrx z), zero_mul, add_zero,
      relativeEnergyIntegrand_def]
    have hsq : ‖stateVel z - U t x‖ ^ 2 ≤ 2 * ‖stateVel z‖ ^ 2 + 2 * MU ^ 2 := by
      have := norm_sub_le (stateVel z) (U t x)
      nlinarith [sq_nonneg (‖stateVel z‖ - ‖U t x‖), norm_nonneg (stateVel z),
        norm_nonneg (U t x), norm_nonneg (stateVel z - U t x)]
    have hs := stateDensity_nonneg z
    have hvel : (1 / 2 : ℝ) * stateDensity z * ‖stateVel z - U t x‖ ^ 2 ≤
        stateDensity z * ‖stateVel z‖ ^ 2 + MU ^ 2 * (1 + stateDensity z ^ γ) := by
      nlinarith [self_le_one_add_rpow (by linarith : 1 ≤ γ) hs, sq_nonneg MU]
    have hpres : relativePressurePotential γ (stateDensity z) (r t x) ≤
        (γ - 1)⁻¹ * stateDensity z ^ γ + r_max ^ γ := by
      rw [relativePressurePotential_eq_sub_add_pressure hγ1 hrx.le,
        pressurePotential_of_nonneg hs, div_eq_inv_mul, pressure_of_nonneg hrx.le]
      have hsp := mul_nonneg hs (pressurePotentialDeriv_nonneg hγ1 (r t x))
      have hrp := Real.rpow_le_rpow hrx.le (hr_mm t ht x).2 (by linarith : 0 ≤ γ)
      linarith
    have hsum : stateDensity z * ‖stateVel z‖ ^ 2 + MU ^ 2 * (1 + stateDensity z ^ γ) +
        ((γ - 1)⁻¹ * stateDensity z ^ γ + r_max ^ γ) ≤ C₁ * stateGrowth γ z := by
      have h1 : 1 ≤ C₁ := le_max_left _ _
      have h2 : MU ^ 2 + (γ - 1)⁻¹ + r_max ^ γ ≤ C₁ := le_max_right _ _
      rw [stateGrowth_def]
      nlinarith [Real.rpow_nonneg hs γ, mul_nonneg hs (sq_nonneg ‖stateVel z‖), sq_nonneg MU,
        show (0 : ℝ) ≤ (γ - 1)⁻¹ by positivity,
        Real.rpow_nonneg (hrx.le.trans (hr_mm t ht x).2) γ]
    linarith
  obtain ⟨K, hK0, hslice, hint_prod⟩ := integrableOn_youngPairing_of_bound hT (by linarith) hsol
    hF_car hF_eq (le_trans zero_le_one (le_max_left _ _)) le_rfl hbd
  refine ⟨K, hK0, ?_, ?_⟩
  · filter_upwards [hslice] with t ⟨_, hx_int, hnorm⟩
    refine ⟨hx_int, ?_⟩
    rw [relativeEnergy_def]
    exact (integral_mono hx_int hx_int.norm fun _ ↦ Real.le_norm_self _).trans hnorm
  · rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ] at hint_prod
    rw [IntegrableOn]; simp_rw [relativeEnergy_def]; exact hint_prod.integral_prod_left

/-- Space-time `IntegrableOn` regularity of
`t ↦ relativeEnergy γ (fun x ↦ ν (t, x)) (r t) (U t)` on `(0, T)`. -/
theorem integrableOn_relativeEnergy {d : ℕ} {T lam γ : ℝ} (hT : 0 < T) (hγ : 2 ≤ γ)
    {ν₀ : PeriodicTorus d → Measure (StateSpace d)}
    {ν : ℝ × PeriodicTorus d → Measure (StateSpace d)} {D : ℝ → ℝ}
    (hsol : IsDissipativeMeasureValuedSol T lam γ ν₀ ν D)
    {r : ℝ → PeriodicTorus d → ℝ} {U : ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
    (hsmooth : IsSmoothEulerAlignmentSol T lam γ r U) :
    IntegrableOn (fun t ↦ relativeEnergy γ (fun x ↦ ν (t, x)) (r t) (U t))
      (Ioo 0 T) volume :=
  (relativeEnergy_pairing_integrableOn_and_bdd hT hγ hsol hsmooth).choose_spec.2.2

/-- Uniform $L^\infty(0, T)$ bound on the relative energy functional for a dissipative
measure-valued solution against a smooth solution. -/
theorem exists_relativeEnergy_ae_le {d : ℕ} {T lam γ : ℝ} (hT : 0 < T) (hγ : 2 ≤ γ)
    {ν₀ : PeriodicTorus d → Measure (StateSpace d)}
    {ν : ℝ × PeriodicTorus d → Measure (StateSpace d)} {D : ℝ → ℝ}
    (hsol : IsDissipativeMeasureValuedSol T lam γ ν₀ ν D)
    {r : ℝ → PeriodicTorus d → ℝ} {U : ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
    (hsmooth : IsSmoothEulerAlignmentSol T lam γ r U) :
    ∃ M ≥ 0, ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      relativeEnergy γ (fun x ↦ ν (t, x)) (r t) (U t) ≤ M := by
  obtain ⟨K, hK0, hslice, _⟩ := relativeEnergy_pairing_integrableOn_and_bdd hT hγ hsol hsmooth
  exact ⟨K, hK0, hslice.mono fun _ h ↦ h.2⟩

private lemma integrableOn_binaryTensor_mul_kernel_of_car {d : ℕ} [NeZero d] {T lam γ : ℝ}
    (hT : 0 < T) (hlam : lam ∈ Ioo 0 1) (hγ : 2 ≤ γ)
    {ν₀ : PeriodicTorus d → Measure (StateSpace d)}
    {ν : ℝ × PeriodicTorus d → Measure (StateSpace d)} {D : ℝ → ℝ}
    (hsol : IsDissipativeMeasureValuedSol T lam γ ν₀ ν D)
    {r : ℝ → PeriodicTorus d → ℝ} {U : ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
    (hsmooth : IsSmoothEulerAlignmentSol T lam γ r U)
    {G : ℝ → PeriodicTorus d × PeriodicTorus d → StateSpace d × StateSpace d → ℝ}
    {G_ext : ℝ × PeriodicTorus d × PeriodicTorus d → StateSpace d × StateSpace d → ℝ}
    (hG_car : IsCaratheodoryIntegrand G_ext)
    (hG_eq : ∀ t ∈ Icc 0 T, ∀ p w, G t p w = G_ext (t, p) w)
    (C_diss C_lip : ℝ) (hC_diss : 0 ≤ C_diss) (hC_lip : 0 ≤ C_lip)
    (hG_bd : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ p : PeriodicTorus d × PeriodicTorus d ∂volume,
      ∀ᵐ w ∂binaryTensorYoungMeasure ν (t, p),
        |G t p w| ≤
          C_diss * (stateDensity w.1 * stateDensity w.2 * ‖stateVel w.1 - stateVel w.2‖ ^ 2) +
          C_lip * (stateDensity w.1 * stateDensity w.2 * ‖U t p.1 - U t p.2‖ ^ 2)) :
    (∀ᵐ t ∂volume.restrict (Ioo 0 T), Integrable (fun p : PeriodicTorus d × PeriodicTorus d ↦
      youngPairing (binaryTensorYoungMeasure ν (t, p)) (G t p) *
        periodicFracKernel lam (p.1 - p.2)) volume) ∧
    IntegrableOn (uncurry fun t (p : PeriodicTorus d × PeriodicTorus d) ↦
      youngPairing (binaryTensorYoungMeasure ν (t, p)) (G t p) *
        periodicFracKernel lam (p.1 - p.2)) (Ioo 0 T ×ˢ univ) volume := by
  obtain ⟨_, _, hbdd_E⟩ := hsol.energy_bdd
  obtain ⟨_, _, hbdd_v⟩ := hsol.vel_sq_bdd
  have hG_int : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ∀ᵐ p : PeriodicTorus d × PeriodicTorus d ∂volume,
        Integrable (G t p) (binaryTensorYoungMeasure ν (t, p)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hbdd_E, hbdd_v, hG_bd] with
      t ht ⟨htE, _, _⟩ ⟨htV, _, _⟩ htbd
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae htE,
      Measure.quasiMeasurePreserving_snd.ae htE,
      Measure.quasiMeasurePreserving_fst.ae htV,
      Measure.quasiMeasurePreserving_snd.ae htV, htbd] with p hpE1 hpE2 hpV1 hpV2 hpbd
    have := hsol.young_ν.isProbabilityMeasure (t, p.1)
    have := hsol.young_ν.isProbabilityMeasure (t, p.2)
    obtain ⟨hss, hdv, _⟩ := integrable_binaryTensor_moments hγ hpE1 hpE2 hpV1 hpV2
    have hcont : Continuous (G t p) :=
      (hG_car.continuous_snd (t, p)).congr fun w ↦ (hG_eq t (Ioo_subset_Icc_self ht) p w).symm
    rw [binaryTensorYoungMeasure_apply] at hpbd ⊢
    refine ((hdv.const_mul C_diss).add
      ((hss.mul_const (‖U t p.1 - U t p.2‖ ^ 2)).const_mul C_lip)).mono'
      hcont.aestronglyMeasurable (hpbd.mono fun w hw ↦ ?_)
    rw [Real.norm_eq_abs, Pi.add_apply]; exact hw
  exact integrableOn_binaryTensor_mul_kernel_of_bound hT hlam hγ hsol hsmooth hG_car hG_eq
    hG_int hC_diss hC_lip hG_bd

/-- Space-time integrability of the nonlocal relative dissipation integrand on
`(0, T) × 𝕋^d × 𝕋^d`. -/
theorem integrableOn_nonlocalRelDiss_integrand {d : ℕ} [NeZero d] {T lam γ : ℝ}
    (hT : 0 < T) (hlam : lam ∈ Ioo 0 1) (hγ : 2 ≤ γ)
    {ν₀ : PeriodicTorus d → Measure (StateSpace d)}
    {ν : ℝ × PeriodicTorus d → Measure (StateSpace d)} {D : ℝ → ℝ}
    (hsol : IsDissipativeMeasureValuedSol T lam γ ν₀ ν D)
    {r : ℝ → PeriodicTorus d → ℝ} {U : ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
    (hsmooth : IsSmoothEulerAlignmentSol T lam γ r U) :
    IntegrableOn (uncurry fun t (p : PeriodicTorus d × PeriodicTorus d) ↦
      youngPairing (binaryTensorYoungMeasure ν (t, p)) (fun w ↦
        stateDensity w.1 * stateDensity w.2 *
          ‖(stateVel w.1 - stateVel w.2) - (U t p.1 - U t p.2)‖ ^ 2) *
        periodicFracKernel lam (p.1 - p.2)) (Ioo 0 T ×ˢ univ) volume := by
  let dU_ext : ℝ × PeriodicTorus d × PeriodicTorus d → EuclideanSpace ℝ (Fin d) :=
    fun q ↦ restrictIcc T U (q.1, q.2.1) - restrictIcc T U (q.1, q.2.2)
  have hdU_m : Measurable dU_ext := measurable_restrictIcc_sub hsmooth.U_c1.continuousOn
  let G : ℝ → PeriodicTorus d × PeriodicTorus d → StateSpace d × StateSpace d → ℝ :=
    fun t p w ↦ stateDensity w.1 * stateDensity w.2 *
      ‖(stateVel w.1 - stateVel w.2) - (U t p.1 - U t p.2)‖ ^ 2
  let G_ext : ℝ × PeriodicTorus d × PeriodicTorus d → StateSpace d × StateSpace d → ℝ :=
    fun q w ↦ stateDensity w.1 * stateDensity w.2 * ‖(stateVel w.1 - stateVel w.2) - dU_ext q‖ ^ 2
  have hG_car : IsCaratheodoryIntegrand G_ext :=
    ⟨fun _ ↦ measurable_const.mul ((measurable_const.sub hdU_m).norm.pow_const 2),
      fun _ ↦ (((continuous_stateDensity d).comp continuous_fst).mul
        ((continuous_stateDensity d).comp continuous_snd)).mul
        ((((continuous_stateVel d).comp continuous_fst).sub
          ((continuous_stateVel d).comp continuous_snd)).sub continuous_const |>.norm.pow 2)⟩
  have hG_eq : ∀ t ∈ Icc 0 T, ∀ p w, G t p w = G_ext (t, p) w :=
    fun t ht p w ↦ by simp only [G, G_ext, dU_ext, restrictIcc_eq ht]
  obtain ⟨_, hmain⟩ := integrableOn_binaryTensor_mul_kernel_of_car hT hlam hγ hsol hsmooth hG_car
    hG_eq 2 2 zero_le_two zero_le_two (Eventually.of_forall fun t ↦ Eventually.of_forall fun p ↦
      Eventually.of_forall fun w ↦ by
        have hs := mul_nonneg (stateDensity_nonneg w.1) (stateDensity_nonneg w.2)
        rw [abs_of_nonneg (mul_nonneg hs (sq_nonneg _))]
        have htri := norm_sub_le (stateVel w.1 - stateVel w.2) (U t p.1 - U t p.2)
        have hsq : ‖(stateVel w.1 - stateVel w.2) - (U t p.1 - U t p.2)‖ ^ 2 ≤
            2 * ‖stateVel w.1 - stateVel w.2‖ ^ 2 + 2 * ‖U t p.1 - U t p.2‖ ^ 2 := by
          nlinarith [sq_nonneg (‖stateVel w.1 - stateVel w.2‖ - ‖U t p.1 - U t p.2‖),
            norm_nonneg (stateVel w.1 - stateVel w.2), norm_nonneg (U t p.1 - U t p.2),
            norm_nonneg ((stateVel w.1 - stateVel w.2) - (U t p.1 - U t p.2))]
        nlinarith)
  exact hmain

/-! ### 2. Integrability of remainder functionals, slice pairings, and defect weights -/

lemma continuousOn_alignmentForcePV_re {d : ℕ} [NeZero d] {T lam γ : ℝ}
    (hlam : lam ∈ Ioo 0 1) {r : ℝ → PeriodicTorus d → ℝ}
    {U : ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
    (hsmooth : IsSmoothEulerAlignmentSol T lam γ r U) (hT : 0 ≤ T) :
    ContinuousOn (uncurry fun t x ↦ alignmentForcePV lam (r t) (U t) x) (Icc 0 T ×ˢ univ) := by
  obtain ⟨Mr, hMr0, hMr⟩ := hsmooth.r_c1.torusC1Norm_bdd hT
  obtain ⟨MU, _, hMU⟩ := hsmooth.U_c1.torusC1Norm_bdd hT
  obtain ⟨MU2, _, hMU2⟩ := hsmooth.U_c2_bdd
  set C : ℝ := (1 / 2 : ℝ) * Mr * MU2 + Mr * MU
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous fun q : (Icc 0 T ×ˢ (univ : Set (PeriodicTorus d))) ↦
    alignmentForcePV lam (r q.1.1) (U q.1.1) q.1.2
  simp_rw [alignmentForcePV_def]
  refine continuous_of_dominated
    (bound := fun z ↦ C * (‖torusCenteredRep z‖ ^ 2 * periodicFracKernel lam z))
    (fun q ↦ (integrable_alignmentForceSymIntegrand hlam.1 hlam.2
      (hsmooth.r_c1.isC1Torus q.2.1) (hsmooth.U_c2 q.1.1 q.2.1) q.1.2).aestronglyMeasurable)
    (fun q ↦ Eventually.of_forall fun z ↦ ?_)
    ((integrable_norm_sq_mul_periodicFracKernel hlam.1 hlam.2).const_mul C)
    (Eventually.of_forall fun z ↦ ?_)
  · refine (norm_alignmentForceSymIntegrand_le (hsmooth.r_c1.isC1Torus q.2.1)
      (hsmooth.U_c2 q.1.1 q.2.1) q.1.2 z).trans ?_
    refine mul_le_mul_of_nonneg_right ?_
      (mul_nonneg (sq_nonneg _) (periodicFracKernel_nonneg _ _))
    have h1 := hMr q.1.1 q.2.1; have h2 := hMU q.1.1 q.2.1; have h3 := hMU2 q.1.1 q.2.1
    have hU20 := torusC2Bound_nonneg (hsmooth.U_c2 q.1.1 q.2.1)
    have hU10 := torusC1Norm_nonneg (hsmooth.U_c1.isC1Torus q.2.1)
    refine add_le_add ?_ (mul_le_mul h1 h2 hU10 hMr0)
    rw [mul_assoc, mul_assoc (1 / 2 : ℝ)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul h1 h3 hU20 hMr0) (by positivity)
  · have hadd : Continuous fun q : (Icc 0 T ×ˢ (univ : Set (PeriodicTorus d))) ↦
        (q.1.1, q.1.2 + z) := (continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_snd.comp continuous_subtype_val).add continuous_const)
    have hsub : Continuous fun q : (Icc 0 T ×ˢ (univ : Set (PeriodicTorus d))) ↦
        (q.1.1, q.1.2 - z) := (continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_snd.comp continuous_subtype_val).sub continuous_const)
    have hr_add : Continuous fun q : (Icc 0 T ×ˢ (univ : Set (PeriodicTorus d))) ↦
        r q.1.1 (q.1.2 + z) :=
      hsmooth.r_c1.continuousOn.comp_continuous hadd fun q ↦ ⟨q.2.1, mem_univ _⟩
    have hr_sub : Continuous fun q : (Icc 0 T ×ˢ (univ : Set (PeriodicTorus d))) ↦
        r q.1.1 (q.1.2 - z) :=
      hsmooth.r_c1.continuousOn.comp_continuous hsub fun q ↦ ⟨q.2.1, mem_univ _⟩
    have hU_add : Continuous fun q : (Icc 0 T ×ˢ (univ : Set (PeriodicTorus d))) ↦
        U q.1.1 (q.1.2 + z) :=
      hsmooth.U_c1.continuousOn.comp_continuous hadd fun q ↦ ⟨q.2.1, mem_univ _⟩
    have hU_sub : Continuous fun q : (Icc 0 T ×ˢ (univ : Set (PeriodicTorus d))) ↦
        U q.1.1 (q.1.2 - z) :=
      hsmooth.U_c1.continuousOn.comp_continuous hsub fun q ↦ ⟨q.2.1, mem_univ _⟩
    have hU_id : Continuous fun q : (Icc 0 T ×ˢ (univ : Set (PeriodicTorus d))) ↦
        U q.1.1 q.1.2 :=
      hsmooth.U_c1.continuousOn.comp_continuous continuous_subtype_val fun q ↦ ⟨q.2.1, mem_univ _⟩
    simp only [alignmentForceSymIntegrand_def]
    exact (continuous_const (y := (1 / 2 : ℝ) * periodicFracKernel lam z)).smul
      ((hr_add.smul (hU_add.sub hU_id)).add (hr_sub.smul (hU_sub.sub hU_id)))

private lemma integrable_torus_of_continuous {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {f : PeriodicTorus d → E} (hf : Continuous f) : Integrable f volume :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma continuousOn_bdd {d : ℕ} {T : ℝ} (hT : 0 ≤ T) {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → PeriodicTorus d → E} (hf : ContinuousOn (uncurry f) (Icc 0 T ×ˢ univ)) :
    ∃ M ≥ 0, ∀ t ∈ Icc 0 T, ∀ x : PeriodicTorus d, ‖f t x‖ ≤ M := by
  obtain ⟨p, _, hp⟩ := (isCompact_Icc.prod isCompact_univ).exists_isMaxOn
    ⟨(0, 0), ⟨⟨le_rfl, hT⟩, mem_univ _⟩⟩ hf.norm
  exact ⟨‖f p.1 p.2‖, norm_nonneg _,
    fun t ht x ↦ hp (⟨ht, mem_univ x⟩ : (t, x) ∈ Icc 0 T ×ˢ univ)⟩

private lemma integrableOn_youngPairing_torusConvDeriv_aux {d : ℕ} {T lam γ : ℝ} (hT : 0 < T)
    (hγ : 2 ≤ γ) {ν₀ : PeriodicTorus d → Measure (StateSpace d)}
    {ν : ℝ × PeriodicTorus d → Measure (StateSpace d)} {D : ℝ → ℝ}
    (hsol : IsDissipativeMeasureValuedSol T lam γ ν₀ ν D)
    {U : ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)} (hU : IsC1SpaceTime T U)
    (a₁ b₁ a₂ b₂ : ℝ) :
    IntegrableOn (uncurry fun t x ↦ youngPairing (ν (t, x)) (fun z ↦ stateDensity z *
      ⟪torusConvDeriv (U t) x (a₁ • stateVel z + b₁ • U t x),
        a₂ • stateVel z + b₂ • U t x⟫)) (Ioo 0 T ×ˢ univ) volume := by
  obtain ⟨MU, hMU0, hMU⟩ := hU.torusC1Norm_bdd hT.le
  let dU_m : Fin d → ℝ × PeriodicTorus d → EuclideanSpace ℝ (Fin d) :=
    fun j ↦ restrictIcc T fun t x ↦ torusPartDeriv j (U t) x
  have hU_m := measurable_restrictIcc hU.continuousOn
  have hdU_m : ∀ j, Measurable (dU_m j) :=
    fun j ↦ measurable_restrictIcc (hU.continuousOn_torusPartDeriv j)
  let F_ext : ℝ × PeriodicTorus d → StateSpace d → ℝ := fun q z ↦ stateDensity z *
    ⟪∑ j : Fin d, (a₁ * stateVel z j + b₁ * restrictIcc T U q j) • dU_m j q,
      a₂ • stateVel z + b₂ • restrictIcc T U q⟫
  have hF_car : IsCaratheodoryIntegrand F_ext := by
    refine ⟨fun z ↦ ?_, fun q ↦ ?_⟩
    · refine measurable_const.mul ((Continuous.inner (𝕜 := ℝ) continuous_fst
        continuous_snd).measurable.comp (Measurable.prodMk ?_ ?_))
      · exact Finset.measurable_sum Finset.univ fun j _ ↦
          ((measurable_const.add ((measurable_const (a := b₁)).mul
            ((EuclideanSpace.proj j).continuous.measurable.comp hU_m))).smul (hdU_m j))
      · exact (measurable_const (a := a₂ • stateVel z)).add
          ((measurable_const (a := b₂)).smul hU_m)
    · have hsum : ∀ s : Finset (Fin d), Continuous fun z : StateSpace d ↦
          ∑ j ∈ s, (a₁ * stateVel z j + b₁ * restrictIcc T U q j) • dU_m j q := by
        intro s; induction s using Finset.induction_on with
        | empty => simp [continuous_const]
        | insert j s hj ih =>
          simp_rw [Finset.sum_insert hj]
          exact (((continuous_const.mul ((EuclideanSpace.proj j).continuous.comp
            (continuous_stateVel d))).add continuous_const).smul continuous_const).add ih
      have hvec : Continuous fun z : StateSpace d ↦
          a₂ • stateVel z + b₂ • restrictIcc T U q :=
        ((continuous_const (y := a₂)).smul (continuous_stateVel d)).add continuous_const
      exact (continuous_stateDensity d).mul (Continuous.inner (𝕜 := ℝ) (hsum Finset.univ) hvec)
  have hF_eq : ∀ t ∈ Icc 0 T, ∀ x z,
      stateDensity z * ⟪torusConvDeriv (U t) x (a₁ • stateVel z + b₁ • U t x),
        a₂ • stateVel z + b₂ • U t x⟫ = F_ext (t, x) z := fun t ht x z ↦ by
    simp only [F_ext, dU_m, restrictIcc_eq ht, torusConvDeriv_def, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]
  set C₁ : ℝ := MU * ((a₁ ^ 2 + a₂ ^ 2) + (b₁ ^ 2 + b₂ ^ 2) * MU ^ 2)
  have hbd : ∀ t ∈ Icc 0 T, ∀ x z,
      |stateDensity z * ⟪torusConvDeriv (U t) x (a₁ • stateVel z + b₁ • U t x),
        a₂ • stateVel z + b₂ • U t x⟫| ≤
        C₁ * stateGrowth γ z + (0 : ℝ) * ‖stateVel z‖ ^ 2 := fun t ht x z ↦ by
    have hs := stateDensity_nonneg z
    have hMU_t := hMU t ht
    have hUx := (norm_le_torusC1Norm (hU.isC1Torus ht) x).trans hMU_t
    have hcd := (norm_torusConvDeriv_le (hU.isC1Torus ht) x (a₁ • stateVel z + b₁ • U t x)).trans
      (mul_le_mul_of_nonneg_right hMU_t (norm_nonneg _))
    have hn1 : ‖a₁ • stateVel z + b₁ • U t x‖ ≤ |a₁| * ‖stateVel z‖ + |b₁| * MU :=
      (norm_add_le _ _).trans (add_le_add (by rw [norm_smul, Real.norm_eq_abs])
        (by rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left hUx (abs_nonneg _)))
    have hn2 : ‖a₂ • stateVel z + b₂ • U t x‖ ≤ |a₂| * ‖stateVel z‖ + |b₂| * MU :=
      (norm_add_le _ _).trans (add_le_add (by rw [norm_smul, Real.norm_eq_abs])
        (by rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left hUx (abs_nonneg _)))
    have hpq : (|a₁| * ‖stateVel z‖ + |b₁| * MU) * (|a₂| * ‖stateVel z‖ + |b₂| * MU) ≤
        (a₁ ^ 2 + a₂ ^ 2) * ‖stateVel z‖ ^ 2 + (b₁ ^ 2 + b₂ ^ 2) * MU ^ 2 := by
      nlinarith [sq_nonneg ((|a₁| * ‖stateVel z‖ + |b₁| * MU) -
          (|a₂| * ‖stateVel z‖ + |b₂| * MU)),
        sq_nonneg (|a₁| * ‖stateVel z‖ - |b₁| * MU), sq_nonneg (|a₂| * ‖stateVel z‖ - |b₂| * MU),
        sq_abs a₁, sq_abs b₁, sq_abs a₂, sq_abs b₂]
    have hin : |⟪torusConvDeriv (U t) x (a₁ • stateVel z + b₁ • U t x),
        a₂ • stateVel z + b₂ • U t x⟫| ≤
        MU * ((a₁ ^ 2 + a₂ ^ 2) * ‖stateVel z‖ ^ 2 + (b₁ ^ 2 + b₂ ^ 2) * MU ^ 2) := by
      calc _ ≤ ‖torusConvDeriv (U t) x (a₁ • stateVel z + b₁ • U t x)‖ *
              ‖a₂ • stateVel z + b₂ • U t x‖ := abs_real_inner_le_norm _ _
        _ ≤ (MU * (|a₁| * ‖stateVel z‖ + |b₁| * MU)) * (|a₂| * ‖stateVel z‖ + |b₂| * MU) :=
            mul_le_mul (hcd.trans (mul_le_mul_of_nonneg_left hn1 hMU0)) hn2
              (norm_nonneg _) (by positivity)
        _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hpq hMU0
    have hs1 : stateDensity z ≤ stateGrowth γ z := by
      rw [stateGrowth_def]
      linarith [self_le_one_add_rpow (by linarith : 1 ≤ γ) hs,
        mul_nonneg hs (sq_nonneg ‖stateVel z‖)]
    have hk1 : stateDensity z * ‖stateVel z‖ ^ 2 ≤ stateGrowth γ z := by
      rw [stateGrowth_def]; linarith [Real.rpow_nonneg hs γ]
    rw [abs_mul, abs_of_nonneg hs, zero_mul, add_zero]
    calc stateDensity z * |⟪torusConvDeriv (U t) x (a₁ • stateVel z + b₁ • U t x),
            a₂ • stateVel z + b₂ • U t x⟫|
        ≤ stateDensity z * (MU * ((a₁ ^ 2 + a₂ ^ 2) * ‖stateVel z‖ ^ 2 +
            (b₁ ^ 2 + b₂ ^ 2) * MU ^ 2)) := mul_le_mul_of_nonneg_left hin hs
      _ = MU * ((a₁ ^ 2 + a₂ ^ 2) * (stateDensity z * ‖stateVel z‖ ^ 2) +
            (b₁ ^ 2 + b₂ ^ 2) * MU ^ 2 * stateDensity z) := by ring
      _ ≤ C₁ * stateGrowth γ z := by
          dsimp [C₁]
          nlinarith [mul_le_mul_of_nonneg_left hk1 (add_nonneg (sq_nonneg a₁) (sq_nonneg a₂)),
            hs1, mul_nonneg hMU0 (add_nonneg (sq_nonneg a₁) (sq_nonneg a₂)),
            mul_nonneg hMU0
              (mul_nonneg (add_nonneg (sq_nonneg b₁) (sq_nonneg b₂)) (sq_nonneg MU))]
  obtain ⟨_, _, _, hmain⟩ := integrableOn_youngPairing_of_bound hT (by linarith) hsol hF_car hF_eq
    (by positivity) le_rfl hbd
  exact hmain

/-- Integrability of the `reTermI1` space-time integrand on `(0, T) × 𝕋^d`. -/
theorem integrableOn_reTermI1_integrand {d : ℕ} {T lam γ : ℝ} (hT : 0 < T) (hγ : 2 ≤ γ)
    {ν₀ : PeriodicTorus d → Measure (StateSpace d)}
    {ν : ℝ × PeriodicTorus d → Measure (StateSpace d)} {D : ℝ → ℝ}
    (hsol : IsDissipativeMeasureValuedSol T lam γ ν₀ ν D)
    {r : ℝ → PeriodicTorus d → ℝ} {U : ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
    (hsmooth : IsSmoothEulerAlignmentSol T lam γ r U) :
    IntegrableOn (uncurry fun t x ↦
      youngPairing (ν (t, x)) (fun z ↦ stateDensity z *
        ⟪torusConvDeriv (U t) x (stateVel z - U t x), U t x - stateVel z⟫))
      (Ioo 0 T ×ˢ univ) volume := by
  have h := integrableOn_youngPairing_torusConvDeriv_aux hT hγ hsol hsmooth.U_c1 1 (-1) (-1) 1
  refine h.congr_fun (fun ⟨t, x⟩ _ ↦ ?_) (measurableSet_Ioo.prod MeasurableSet.univ)
  dsimp only [uncurry]; congr 1; funext z
  simp only [one_smul, neg_one_smul, ← sub_eq_add_neg, neg_add_eq_sub]

lemma integrableOn_youngConvDeriv_self {d : ℕ} {T lam γ : ℝ} (hT : 0 < T) (hγ : 2 ≤ γ)
    {ν₀ : PeriodicTorus d → Measure (StateSpace d)}
    {ν : ℝ × PeriodicTorus d → Measure (StateSpace d)} {D : ℝ → ℝ}
    (hsol : IsDissipativeMeasureValuedSol T lam γ ν₀ ν D)
    {U : ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)} (hU : IsC1SpaceTime T U) :
    IntegrableOn (uncurry fun t x ↦ youngPairing (ν (t, x)) (fun z ↦
      stateDensity z * ⟪torusConvDeriv (U t) x (stateVel z), stateVel z⟫))
      (Ioo 0 T ×ˢ univ) volume := by
  have h := integrableOn_youngPairing_torusConvDeriv_aux hT hγ hsol hU 1 0 1 0
  refine h.congr_fun (fun ⟨t, x⟩ _ ↦ ?_) (measurableSet_Ioo.prod MeasurableSet.univ)
  dsimp only [uncurry]; congr 1; funext z; simp

private lemma integrableOn_youngPairing_state_mul_coeff {d : ℕ} {T lam γ : ℝ} (hT : 0 < T)
    (hγ : 2 ≤ γ) {ν₀ : PeriodicTorus d → Measure (StateSpace d)}
    {ν : ℝ × PeriodicTorus d → Measure (StateSpace d)} {D : ℝ → ℝ}
    (hsol : IsDissipativeMeasureValuedSol T lam γ ν₀ ν D)
    {g : ℝ → ℝ → ℝ} (hg : Continuous fun q : ℝ × ℝ ↦ g q.1 q.2)
    {a c : ℝ → PeriodicTorus d → ℝ}
    (ha : ContinuousOn (uncurry a) (Icc 0 T ×ˢ univ))
    (hc : ContinuousOn (uncurry c) (Icc 0 T ×ˢ univ))
    {Cg : ℝ} (hCg0 : 0 ≤ Cg)
    (hg_bd : ∀ t ∈ Icc 0 T, ∀ (x : PeriodicTorus d) (z : StateSpace d),
      |g (stateDensity z) (a t x)| ≤ Cg * stateGrowth γ z) :
    IntegrableOn (uncurry fun t x ↦
      youngPairing (ν (t, x)) (fun z ↦ g (stateDensity z) (a t x)) * c t x)
      (Ioo 0 T ×ˢ univ) volume := by
  obtain ⟨MC, hMC0, hMC⟩ := continuousOn_bdd hT.le hc
  let F_ext : ℝ × PeriodicTorus d → StateSpace d → ℝ :=
    fun q z ↦ g (stateDensity z) (restrictIcc T a q) * restrictIcc T c q
  have hF_car : IsCaratheodoryIntegrand F_ext :=
    ⟨fun _ ↦ (hg.measurable.comp (measurable_const.prodMk (measurable_restrictIcc ha))).mul
        (measurable_restrictIcc hc),
      fun _ ↦ (hg.comp ((continuous_stateDensity d).prodMk continuous_const)).mul
        continuous_const⟩
  have hF_eq : ∀ t ∈ Icc 0 T, ∀ x z, g (stateDensity z) (a t x) * c t x = F_ext (t, x) z :=
    fun t ht x z ↦ by simp only [F_ext, restrictIcc_eq ht]
  have hbd : ∀ t ∈ Icc 0 T, ∀ (x : PeriodicTorus d) (z : StateSpace d),
      |g (stateDensity z) (a t x) * c t x| ≤
        (Cg * MC) * stateGrowth γ z + (0 : ℝ) * ‖stateVel z‖ ^ 2 := fun t ht x z ↦ by
    rw [abs_mul, zero_mul, add_zero]
    exact (mul_le_mul (hg_bd t ht x z) (hMC t ht x) (abs_nonneg _)
      (mul_nonneg hCg0 (stateGrowth_nonneg γ z))).trans_eq (by ring)
  obtain ⟨_, _, _, hmain⟩ := integrableOn_youngPairing_of_bound hT (by linarith) hsol hF_car hF_eq
    (mul_nonneg hCg0 hMC0) le_rfl hbd
  refine hmain.congr_fun (fun ⟨t, x⟩ _ ↦ ?_) (measurableSet_Ioo.prod MeasurableSet.univ)
  dsimp only [uncurry]; rw [youngPairing_mul_const]

/-- Integrability of the `reTermI2` space-time integrand on `(0, T) × 𝕋^d`. -/
theorem integrableOn_reTermI2_integrand {d : ℕ} {T lam γ : ℝ} (hT : 0 < T) (hγ : 2 ≤ γ)
    {ν₀ : PeriodicTorus d → Measure (StateSpace d)}
    {ν : ℝ × PeriodicTorus d → Measure (StateSpace d)} {D : ℝ → ℝ}
    (hsol : IsDissipativeMeasureValuedSol T lam γ ν₀ ν D)
    {r : ℝ → PeriodicTorus d → ℝ} {U : ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
    (hsmooth : IsSmoothEulerAlignmentSol T lam γ r U) :
    IntegrableOn (uncurry fun t x ↦
      youngPairing (ν (t, x)) (fun z ↦ relativePressure γ (stateDensity z) (r t x)) *
        torusDiv (U t) x) (Ioo 0 T ×ˢ univ) volume := by
  have hγ1 : 1 < γ := by linarith
  obtain ⟨r_min, r_max, hr_min_pos, hr_le, hr_mm⟩ := exists_r_min_max_of_isSmooth hT hsmooth
  have hr_max0 : 0 ≤ r_max := hr_min_pos.le.trans hr_le
  refine integrableOn_youngPairing_state_mul_coeff hT hγ hsol
    (continuous_relativePressure hγ1.le) hsmooth.r_c1.continuousOn
    hsmooth.U_c1.continuousOn_torusDiv (Cg := 1 + (γ - 1) * r_max ^ γ) (by positivity)
    fun t ht x z ↦ ?_
  have hs := stateDensity_nonneg z
  have hrx : 0 < r t x := hr_min_pos.trans_le (hr_mm t ht x).1
  rw [abs_relativePressure_eq_mul_relativePressurePotential hγ1 hs hrx,
    relativePressurePotential_eq_sub_add_pressure hγ1 hrx.le,
    pressurePotential_of_nonneg hs, pressure_of_nonneg hrx.le]
  have hsp := mul_nonneg hs (pressurePotentialDeriv_nonneg hγ1 (r t x))
  have hrpow := Real.rpow_le_rpow hrx.le (hr_mm t ht x).2 (by linarith : 0 ≤ γ)
  have hsub : (γ - 1) * (stateDensity z ^ γ / (γ - 1)) = stateDensity z ^ γ := by
    field_simp [(by linarith : γ - 1 ≠ 0)]
  have := mul_nonneg (by linarith : 0 ≤ γ - 1) hsp
  have := Real.rpow_nonneg hs γ; have := mul_nonneg hs (sq_nonneg ‖stateVel z‖)
  have := mul_nonneg (by linarith : 0 ≤ γ - 1) (Real.rpow_nonneg hr_max0 γ)
  rw [stateGrowth_def]; nlinarith

/-- Integrability of the `reTermI3` space-time integrand on `(0, T) × 𝕋^d`. -/
theorem integrableOn_reTermI3_integrand {d : ℕ} {T lam γ : ℝ} (hT : 0 < T) (hlam : lam ∈ Ioo 0 1)
    (hγ : 2 ≤ γ) {ν₀ : PeriodicTorus d → Measure (StateSpace d)}
    {ν : ℝ × PeriodicTorus d → Measure (StateSpace d)} {D : ℝ → ℝ}
    (hsol : IsDissipativeMeasureValuedSol T lam γ ν₀ ν D)
    {r : ℝ → PeriodicTorus d → ℝ} {U : ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
    (hsmooth : IsSmoothEulerAlignmentSol T lam γ r U) :
    IntegrableOn (uncurry fun t x ↦
      youngPairing (ν (t, x)) (fun z ↦ (stateDensity z - r t x) *
        ⟪U t x - stateVel z, alignmentForcePV lam (r t) (U t) x⟫))
      (Ioo 0 T ×ˢ univ) volume := by
  by_cases hd : d = 0
  · subst hd
    have h0 : uncurry (fun t x ↦ youngPairing (ν (t, x)) (fun z ↦ (stateDensity z - r t x) *
        ⟪U t x - stateVel z, alignmentForcePV lam (r t) (U t) x⟫)) = 0 := by
      ext ⟨t, x⟩
      have hv : ∀ v : EuclideanSpace ℝ (Fin 0), v = 0 := fun v ↦ by ext i; exact Fin.elim0 i
      simp [hv (alignmentForcePV lam (r t) (U t) x), youngPairing_apply]
    rw [h0]; exact integrableOn_zero
  · have : NeZero d := ⟨hd⟩
    obtain ⟨_, r_max, hr_min_pos, hr_le, hr_mm⟩ := exists_r_min_max_of_isSmooth hT hsmooth
    have hr_max0 : 0 ≤ r_max := hr_min_pos.le.trans hr_le
    obtain ⟨MU, hMU0, hMU⟩ := hsmooth.U_c1.torusC1Norm_bdd hT.le
    obtain ⟨F_bd, hF_bd0, hF_bd⟩ := exists_norm_alignmentForcePV_le hT.le hlam hsmooth
    let F_ext : ℝ × PeriodicTorus d → StateSpace d → ℝ := fun q z ↦
      (stateDensity z - restrictIcc T r q) *
        ⟪restrictIcc T U q - stateVel z,
          restrictIcc T (fun t x ↦ alignmentForcePV lam (r t) (U t) x) q⟫
    have hF_car : IsCaratheodoryIntegrand F_ext :=
      ⟨fun _ ↦ (measurable_const.sub (measurable_restrictIcc hsmooth.r_c1.continuousOn)).mul
          ((Continuous.inner (𝕜 := ℝ) continuous_fst continuous_snd).measurable.comp
            (((measurable_restrictIcc hsmooth.U_c1.continuousOn).sub measurable_const).prodMk
              (measurable_restrictIcc (continuousOn_alignmentForcePV_re hlam hsmooth hT.le)))),
        fun _ ↦ ((continuous_stateDensity d).sub continuous_const).mul
          (Continuous.inner (𝕜 := ℝ) (continuous_const.sub (continuous_stateVel d))
            continuous_const)⟩
    have hF_eq : ∀ t ∈ Icc 0 T, ∀ x z,
        (stateDensity z - r t x) * ⟪U t x - stateVel z, alignmentForcePV lam (r t) (U t) x⟫ =
          F_ext (t, x) z := fun t ht x z ↦ by simp only [F_ext, restrictIcc_eq ht]
    set C₁ : ℝ := F_bd * ((1 / 2 : ℝ) + MU + r_max * (1 + MU))
    set C₂ : ℝ := F_bd * r_max
    have hbd : ∀ t ∈ Icc 0 T, ∀ x z,
        |(stateDensity z - r t x) * ⟪U t x - stateVel z, alignmentForcePV lam (r t) (U t) x⟫| ≤
          C₁ * stateGrowth γ z + C₂ * ‖stateVel z‖ ^ 2 := fun t ht x z ↦ by
      have hs := stateDensity_nonneg z
      have hr0 : 0 ≤ r t x := (hr_min_pos.trans_le (hr_mm t ht x).1).le
      have hUx := (norm_le_torusC1Norm (hsmooth.U_c1.isC1Torus ht) x).trans (hMU t ht)
      have hsr : |stateDensity z - r t x| ≤ stateDensity z + r_max :=
        (abs_sub _ _).trans (by
          rw [abs_of_nonneg hs, abs_of_nonneg hr0]; linarith [(hr_mm t ht x).2])
      have huv : |⟪U t x - stateVel z, alignmentForcePV lam (r t) (U t) x⟫| ≤
          F_bd * (‖stateVel z‖ + MU) := by
        calc _ ≤ ‖U t x - stateVel z‖ * ‖alignmentForcePV lam (r t) (U t) x‖ :=
              abs_real_inner_le_norm _ _
          _ ≤ (‖U t x‖ + ‖stateVel z‖) * F_bd :=
              mul_le_mul (norm_sub_le _ _) (hF_bd t ht x) (norm_nonneg _) (by positivity)
          _ ≤ F_bd * (‖stateVel z‖ + MU) := by nlinarith
      have hsv := stateDensity_mul_norm_stateVel_le (by linarith : 1 ≤ γ) z
      have h1_le : 1 ≤ stateGrowth γ z := by
        rw [stateGrowth_def]
        linarith [Real.rpow_nonneg hs γ, mul_nonneg hs (sq_nonneg ‖stateVel z‖)]
      have hs1 : stateDensity z ≤ stateGrowth γ z := by
        rw [stateGrowth_def]
        linarith [self_le_one_add_rpow (by linarith : 1 ≤ γ) hs,
          mul_nonneg hs (sq_nonneg ‖stateVel z‖)]
      have hv1 : ‖stateVel z‖ ≤ stateGrowth γ z + ‖stateVel z‖ ^ 2 := by
        nlinarith [sq_nonneg (1 - ‖stateVel z‖)]
      rw [abs_mul]
      calc |stateDensity z - r t x| * |⟪U t x - stateVel z, alignmentForcePV lam (r t) (U t) x⟫|
          ≤ (stateDensity z + r_max) * (F_bd * (‖stateVel z‖ + MU)) :=
            mul_le_mul hsr huv (abs_nonneg _) (by positivity)
        _ = F_bd * (stateDensity z * ‖stateVel z‖ + MU * stateDensity z +
              r_max * ‖stateVel z‖ + r_max * MU) := by ring
        _ ≤ C₁ * stateGrowth γ z + C₂ * ‖stateVel z‖ ^ 2 := by
            dsimp [C₁, C₂]
            nlinarith [mul_le_mul_of_nonneg_left hs1 hMU0, mul_le_mul_of_nonneg_left hv1 hr_max0,
              mul_le_mul_of_nonneg_left h1_le (mul_nonneg hr_max0 hMU0)]
    obtain ⟨_, _, _, hmain⟩ := integrableOn_youngPairing_of_bound hT (by linarith) hsol
      hF_car hF_eq (by positivity) (by positivity) hbd
    exact hmain

private lemma ae_binaryTensor_rr_le_mul_density {d : ℕ} {T lam γ : ℝ} (hT : 0 < T)
    {ν₀ : PeriodicTorus d → Measure (StateSpace d)}
    {ν : ℝ × PeriodicTorus d → Measure (StateSpace d)} {D : ℝ → ℝ}
    (hsol : IsDissipativeMeasureValuedSol T lam γ ν₀ ν D)
    {r : ℝ → PeriodicTorus d → ℝ} {U : ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
    (hsmooth : IsSmoothEulerAlignmentSol T lam γ r U) :
    ∃ K ≥ 0, ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ p : PeriodicTorus d × PeriodicTorus d ∂volume,
      ∀ᵐ w ∂binaryTensorYoungMeasure ν (t, p),
        0 ≤ r t p.1 ∧ 0 ≤ r t p.2 ∧
        r t p.1 * r t p.2 ≤ K * (stateDensity w.1 * stateDensity w.2) := by
  obtain ⟨r_min, r_max, hr_min_pos, _, hr_mm⟩ := exists_r_min_max_of_isSmooth hT hsmooth
  obtain ⟨c_ρ, hc_pos, hsupp⟩ := hsol.support_binaryTensor_subset
  refine ⟨r_max ^ 2 / c_ρ ^ 2, by positivity, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hsupp] with t ht ht_supp
  have ht_cc := Ioo_subset_Icc_self ht
  filter_upwards [ht_supp] with p hp_supp
  have := hsol.young_ν.isProbabilityMeasure (t, p.1)
  have := hsol.young_ν.isProbabilityMeasure (t, p.2)
  have h0 : binaryTensorYoungMeasure ν (t, p)
      {w : StateSpace d × StateSpace d | c_ρ ≤ stateDensity w.1 ∧ c_ρ ≤ stateDensity w.2}ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr hp_supp)
      (Measure.measure_compl_support (μ := binaryTensorYoungMeasure ν (t, p)))
  have hae_w : ∀ᵐ w ∂binaryTensorYoungMeasure ν (t, p),
      c_ρ ≤ stateDensity w.1 ∧ c_ρ ≤ stateDensity w.2 := ae_iff.mpr h0
  filter_upwards [hae_w] with w ⟨hw1, hw2⟩
  have hr1 : 0 ≤ r t p.1 := (hr_min_pos.trans_le (hr_mm t ht_cc p.1).1).le
  have hr2 : 0 ≤ r t p.2 := (hr_min_pos.trans_le (hr_mm t ht_cc p.2).1).le
  have hrr : r t p.1 * r t p.2 ≤ r_max ^ 2 := by
    have := (hr_mm t ht_cc p.1).2; have := (hr_mm t ht_cc p.2).2; nlinarith
  have hss : c_ρ ^ 2 ≤ stateDensity w.1 * stateDensity w.2 := by nlinarith
  refine ⟨hr1, hr2, ?_⟩
  calc r t p.1 * r t p.2 ≤ r_max ^ 2 := hrr
    _ = (r_max ^ 2 / c_ρ ^ 2) * c_ρ ^ 2 := by field_simp [hc_pos.ne']
    _ ≤ (r_max ^ 2 / c_ρ ^ 2) * (stateDensity w.1 * stateDensity w.2) :=
        mul_le_mul_of_nonneg_left hss (by positivity)

private lemma integrableOn_binaryTensor_diff_inner_aux {d : ℕ} [NeZero d] {T lam γ : ℝ}
    (hT : 0 < T) (hlam : lam ∈ Ioo 0 1) (hγ : 2 ≤ γ)
    {ν₀ : PeriodicTorus d → Measure (StateSpace d)}
    {ν : ℝ × PeriodicTorus d → Measure (StateSpace d)} {D : ℝ → ℝ}
    (hsol : IsDissipativeMeasureValuedSol T lam γ ν₀ ν D)
    {r : ℝ → PeriodicTorus d → ℝ} {U : ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
    (hsmooth : IsSmoothEulerAlignmentSol T lam γ r U)
    {a : ℝ → PeriodicTorus d × PeriodicTorus d → StateSpace d × StateSpace d → ℝ}
    {a_ext : ℝ × PeriodicTorus d × PeriodicTorus d → StateSpace d × StateSpace d → ℝ}
    (ha_car : IsCaratheodoryIntegrand a_ext)
    (ha_eq : ∀ t ∈ Icc 0 T, ∀ p w, a t p w = a_ext (t, p) w)
    {M_a : ℝ} (hM_a : 0 ≤ M_a)
    (ha_bd : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ p : PeriodicTorus d × PeriodicTorus d ∂volume,
      ∀ᵐ w ∂binaryTensorYoungMeasure ν (t, p),
        |a t p w| ≤ M_a * (stateDensity w.1 * stateDensity w.2)) :
    (∀ᵐ t ∂volume.restrict (Ioo 0 T), Integrable (fun p : PeriodicTorus d × PeriodicTorus d ↦
      youngPairing (binaryTensorYoungMeasure ν (t, p)) (fun w ↦ a t p w *
        ⟪U t p.1 - U t p.2, (stateVel w.1 - stateVel w.2) - (U t p.1 - U t p.2)⟫) *
        periodicFracKernel lam (p.1 - p.2)) volume) ∧
    IntegrableOn (uncurry fun t (p : PeriodicTorus d × PeriodicTorus d) ↦
      youngPairing (binaryTensorYoungMeasure ν (t, p)) (fun w ↦ a t p w *
        ⟪U t p.1 - U t p.2, (stateVel w.1 - stateVel w.2) - (U t p.1 - U t p.2)⟫) *
        periodicFracKernel lam (p.1 - p.2)) (Ioo 0 T ×ˢ univ) volume := by
  let dU_ext : ℝ × PeriodicTorus d × PeriodicTorus d → EuclideanSpace ℝ (Fin d) :=
    fun q ↦ restrictIcc T U (q.1, q.2.1) - restrictIcc T U (q.1, q.2.2)
  have hdU_m : Measurable dU_ext := measurable_restrictIcc_sub hsmooth.U_c1.continuousOn
  let G : ℝ → PeriodicTorus d × PeriodicTorus d → StateSpace d × StateSpace d → ℝ :=
    fun t p w ↦ a t p w * ⟪U t p.1 - U t p.2, (stateVel w.1 - stateVel w.2) - (U t p.1 - U t p.2)⟫
  let G_ext : ℝ × PeriodicTorus d × PeriodicTorus d → StateSpace d × StateSpace d → ℝ :=
    fun q w ↦ a_ext q w * ⟪dU_ext q, (stateVel w.1 - stateVel w.2) - dU_ext q⟫
  have hG_car : IsCaratheodoryIntegrand G_ext :=
    ⟨fun w ↦ (ha_car.measurable_fst w).mul ((Continuous.inner (𝕜 := ℝ) continuous_fst
        continuous_snd).measurable.comp (hdU_m.prodMk (measurable_const.sub hdU_m))),
      fun q ↦ (ha_car.continuous_snd q).mul (Continuous.inner (𝕜 := ℝ) continuous_const
        ((((continuous_stateVel d).comp continuous_fst).sub
          ((continuous_stateVel d).comp continuous_snd)).sub continuous_const))⟩
  have hG_ext_eq : ∀ t ∈ Icc 0 T, ∀ p w, G t p w = G_ext (t, p) w :=
    fun t ht p w ↦ by simp only [G, G_ext, dU_ext, restrictIcc_eq ht, ha_eq t ht p w]
  exact integrableOn_binaryTensor_mul_kernel_of_car hT hlam hγ hsol hsmooth hG_car hG_ext_eq
    (M_a / 2) (3 * M_a / 2) (by positivity) (by positivity)
    (ha_bd.mono fun t ht ↦ ht.mono fun p hp ↦ hp.mono fun w ha_w ↦ by
      have hs := mul_nonneg (stateDensity_nonneg w.1) (stateDensity_nonneg w.2)
      have h1 := abs_real_inner_le_norm (U t p.1 - U t p.2)
        ((stateVel w.1 - stateVel w.2) - (U t p.1 - U t p.2))
      have h2 : ‖(stateVel w.1 - stateVel w.2) - (U t p.1 - U t p.2)‖ ≤
          ‖stateVel w.1 - stateVel w.2‖ + ‖U t p.1 - U t p.2‖ := norm_sub_le _ _
      have hcs : |⟪U t p.1 - U t p.2, (stateVel w.1 - stateVel w.2) - (U t p.1 - U t p.2)⟫| ≤
          (1 / 2 : ℝ) * ‖stateVel w.1 - stateVel w.2‖ ^ 2 +
            (3 / 2 : ℝ) * ‖U t p.1 - U t p.2‖ ^ 2 := by
        nlinarith [sq_nonneg (‖stateVel w.1 - stateVel w.2‖ - ‖U t p.1 - U t p.2‖),
          norm_nonneg (U t p.1 - U t p.2)]
      rw [abs_mul]
      exact (mul_le_mul ha_w hcs (abs_nonneg _) (mul_nonneg hM_a hs)).trans_eq (by ring))

/-- Integrability of the `reTermI4` space-time integrand on `(0, T) × 𝕋^d × 𝕋^d`. -/
theorem integrableOn_reTermI4_integrand {d : ℕ} {T lam γ : ℝ} (hT : 0 < T) (hlam : lam ∈ Ioo 0 1)
    (hγ : 2 ≤ γ) {ν₀ : PeriodicTorus d → Measure (StateSpace d)}
    {ν : ℝ × PeriodicTorus d → Measure (StateSpace d)} {D : ℝ → ℝ}
    (hsol : IsDissipativeMeasureValuedSol T lam γ ν₀ ν D)
    {r : ℝ → PeriodicTorus d → ℝ} {U : ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
    (hsmooth : IsSmoothEulerAlignmentSol T lam γ r U) :
    IntegrableOn (uncurry fun t (p : PeriodicTorus d × PeriodicTorus d) ↦
      youngPairing (binaryTensorYoungMeasure ν (t, p)) (fun w ↦
        (stateDensity w.1 * stateDensity w.2 - r t p.1 * r t p.2) *
          ⟪U t p.1 - U t p.2,
            (stateVel w.1 - stateVel w.2) - (U t p.1 - U t p.2)⟫) *
        periodicFracKernel lam (p.1 - p.2)) (Ioo 0 T ×ˢ univ) volume := by
  by_cases hd : d = 0
  · subst hd
    have h0 : uncurry (fun t (p : PeriodicTorus 0 × PeriodicTorus 0) ↦
        youngPairing (binaryTensorYoungMeasure ν (t, p)) (fun w ↦
          (stateDensity w.1 * stateDensity w.2 - r t p.1 * r t p.2) *
            ⟪U t p.1 - U t p.2,
              (stateVel w.1 - stateVel w.2) - (U t p.1 - U t p.2)⟫) *
          periodicFracKernel lam (p.1 - p.2)) = 0 := by
      ext ⟨t, p⟩
      have hv : ∀ v : EuclideanSpace ℝ (Fin 0), v = 0 := fun v ↦ by ext i; exact Fin.elim0 i
      simp [hv (U t p.1 - U t p.2), youngPairing_apply]
    rw [h0]; exact integrableOn_zero
  · have : NeZero d := ⟨hd⟩
    obtain ⟨K, hK0, hrr_le⟩ := ae_binaryTensor_rr_le_mul_density hT hsol hsmooth
    have hr_m := measurable_restrictIcc hsmooth.r_c1.continuousOn
    let a_ext : ℝ × PeriodicTorus d × PeriodicTorus d → StateSpace d × StateSpace d → ℝ :=
      fun q w ↦ stateDensity w.1 * stateDensity w.2 -
        restrictIcc T r (q.1, q.2.1) * restrictIcc T r (q.1, q.2.2)
    have ha_car : IsCaratheodoryIntegrand a_ext :=
      ⟨fun _ ↦ measurable_const.sub
          ((hr_m.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
            (hr_m.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))),
        fun _ ↦ (((continuous_stateDensity d).comp continuous_fst).mul
          ((continuous_stateDensity d).comp continuous_snd)).sub continuous_const⟩
    have ha_eq : ∀ t ∈ Icc 0 T, ∀ (p : PeriodicTorus d × PeriodicTorus d) w,
        stateDensity w.1 * stateDensity w.2 - r t p.1 * r t p.2 = a_ext (t, p) w :=
      fun t ht p w ↦ by simp only [a_ext, restrictIcc_eq ht]
    refine (integrableOn_binaryTensor_diff_inner_aux hT hlam hγ hsol hsmooth ha_car ha_eq
      (M_a := 1 + K) (by positivity) ?_).2
    refine hrr_le.mono fun t ht ↦ ht.mono fun p hp ↦ hp.mono fun w ⟨hr1, hr2, hrr⟩ ↦ ?_
    have hss := mul_nonneg (stateDensity_nonneg w.1) (stateDensity_nonneg w.2)
    calc |stateDensity w.1 * stateDensity w.2 - r t p.1 * r t p.2|
        ≤ stateDensity w.1 * stateDensity w.2 + r t p.1 * r t p.2 :=
          (abs_sub _ _).trans_eq (by rw [abs_of_nonneg hss, abs_of_nonneg (mul_nonneg hr1 hr2)])
      _ ≤ (1 + K) * (stateDensity w.1 * stateDensity w.2) := by linarith

lemma integrableOn_Ioo_slices {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]
    {T τ : ℝ} (hτ : τ ∈ Ioo 0 T) {f : ℝ → α → ℝ}
    (hf : IntegrableOn (uncurry f) (Ioo 0 T ×ˢ univ) (volume.prod μ)) :
    Integrable (fun t ↦ ∫ x, f t x ∂μ) (volume.restrict (Ioo 0 τ)) ∧
      ∀ᵐ t ∂volume.restrict (Ioo 0 τ), Integrable (f t) μ := by
  have hfτ : Integrable (uncurry f) ((volume.restrict (Ioo 0 τ)).prod μ) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    exact hf.mono_set (prod_mono (Ioo_subset_Ioo_right hτ.2.le) Subset.rfl)
  exact ⟨hfτ.integral_prod_left, (integrable_prod_iff hfτ.aestronglyMeasurable).mp hfτ |>.1⟩

lemma ae_Ioo_of_le {T τ : ℝ} (hτ : τ ≤ T) {P : ℝ → Prop}
    (hP : ∀ᵐ t ∂volume.restrict (Ioo 0 T), P t) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 τ), P t :=
  ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right hτ) le_rfl) hP

lemma integrableOn_youngDensity_mul {d : ℕ} {T lam γ : ℝ} (hT : 0 < T) (hγ : 2 ≤ γ)
    {ν₀ : PeriodicTorus d → Measure (StateSpace d)}
    {ν : ℝ × PeriodicTorus d → Measure (StateSpace d)} {D : ℝ → ℝ}
    (hsol : IsDissipativeMeasureValuedSol T lam γ ν₀ ν D)
    {c : ℝ → PeriodicTorus d → ℝ} (hc : ContinuousOn (uncurry c) (Icc 0 T ×ˢ univ)) :
    IntegrableOn (uncurry fun t x ↦ youngDensity (ν (t, x)) * c t x)
      (Ioo 0 T ×ˢ univ) volume := by
  have hm := integrableOn_youngPairing_state_mul_coeff hT hγ hsol
    (g := fun s _ ↦ s) continuous_fst (a := fun _ _ ↦ (0 : ℝ))
    continuousOn_const hc zero_le_one fun t ht x z ↦ by
      have hs := stateDensity_nonneg z
      rw [abs_of_nonneg hs, one_mul, stateGrowth_def]
      linarith [self_le_one_add_rpow (by linarith : 1 ≤ γ) hs,
        mul_nonneg hs (sq_nonneg ‖stateVel z‖)]
  refine hm.congr_fun (fun ⟨t, x⟩ _ ↦ ?_) (measurableSet_Ioo.prod MeasurableSet.univ)
  dsimp only [uncurry]; rw [youngDensity_def]

lemma integrableOn_youngPressure_mul {d : ℕ} {T lam γ : ℝ} (hT : 0 < T) (hγ : 2 ≤ γ)
    {ν₀ : PeriodicTorus d → Measure (StateSpace d)}
    {ν : ℝ × PeriodicTorus d → Measure (StateSpace d)} {D : ℝ → ℝ}
    (hsol : IsDissipativeMeasureValuedSol T lam γ ν₀ ν D)
    {c : ℝ → PeriodicTorus d → ℝ} (hc : ContinuousOn (uncurry c) (Icc 0 T ×ˢ univ)) :
    IntegrableOn (uncurry fun t x ↦
      youngPairing (ν (t, x)) (fun z ↦ pressure γ (stateDensity z)) * c t x)
      (Ioo 0 T ×ˢ univ) volume :=
  integrableOn_youngPairing_state_mul_coeff hT hγ hsol
    (g := fun s _ ↦ pressure γ s) ((continuous_pressure (by linarith)).comp continuous_fst)
    (a := fun _ _ ↦ (0 : ℝ)) continuousOn_const hc zero_le_one fun t ht x z ↦ by
      have hs := stateDensity_nonneg z
      rw [abs_of_nonneg (pressure_nonneg γ _), pressure_of_nonneg hs, one_mul, stateGrowth_def]
      linarith [mul_nonneg hs (sq_nonneg ‖stateVel z‖)]

lemma integrable_Ioo_inner_youngMomentum {d : ℕ} {T lam γ : ℝ} (hT : 0 < T) (hγ : 2 ≤ γ)
    {ν₀ : PeriodicTorus d → Measure (StateSpace d)}
    {ν : ℝ × PeriodicTorus d → Measure (StateSpace d)} {D : ℝ → ℝ}
    (hsol : IsDissipativeMeasureValuedSol T lam γ ν₀ ν D)
    {b : ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
    (hb : ContinuousOn (uncurry b) (Icc 0 T ×ˢ univ)) :
    (∀ᵐ t ∂volume.restrict (Ioo 0 T),
      Integrable (fun x : PeriodicTorus d ↦ ⟪youngMomentum (ν (t, x)), b t x⟫) volume ∧
      ∫ x : PeriodicTorus d, ⟪youngMomentum (ν (t, x)), b t x⟫ =
        ∫ x : PeriodicTorus d, youngPairing (ν (t, x))
          (fun z ↦ ⟪stateDensity z • stateVel z, b t x⟫)) ∧
    IntegrableOn (fun t ↦ ∫ x : PeriodicTorus d, ⟪youngMomentum (ν (t, x)), b t x⟫)
      (Ioo 0 T) volume := by
  obtain ⟨MB, hMB0, hMB⟩ := continuousOn_bdd hT.le hb
  let F_ext : ℝ × PeriodicTorus d → StateSpace d → ℝ :=
    fun q z ↦ ⟪stateDensity z • stateVel z, restrictIcc T b q⟫
  have hF_car : IsCaratheodoryIntegrand F_ext :=
    ⟨fun _ ↦ (Continuous.inner (𝕜 := ℝ) continuous_const continuous_id).measurable.comp
        (measurable_restrictIcc hb),
      fun _ ↦ Continuous.inner (𝕜 := ℝ)
        ((continuous_stateDensity d).smul (continuous_stateVel d)) continuous_const⟩
  have hF_eq : ∀ t ∈ Icc 0 T, ∀ x z,
      ⟪stateDensity z • stateVel z, b t x⟫ = F_ext (t, x) z :=
    fun t ht x z ↦ by simp only [F_ext, restrictIcc_eq ht]
  have hbd : ∀ t ∈ Icc 0 T, ∀ (x : PeriodicTorus d) (z : StateSpace d),
      |⟪stateDensity z • stateVel z, b t x⟫| ≤
        (MB / 2) * stateGrowth γ z + (0 : ℝ) * ‖stateVel z‖ ^ 2 := fun t ht x z ↦ by
    have hs := stateDensity_nonneg z
    have hsv := stateDensity_mul_norm_stateVel_le (by linarith : 1 ≤ γ) z
    rw [zero_mul, add_zero]
    calc _ ≤ ‖stateDensity z • stateVel z‖ * ‖b t x‖ := abs_real_inner_le_norm _ _
      _ ≤ (stateDensity z * ‖stateVel z‖) * MB := by
          rw [norm_smul, Real.norm_of_nonneg hs]
          exact mul_le_mul_of_nonneg_left (hMB t ht x) (mul_nonneg hs (norm_nonneg _))
      _ ≤ (MB / 2) * stateGrowth γ z := by nlinarith
  obtain ⟨_, _, hslice, hmain⟩ := integrableOn_youngPairing_of_bound hT (by linarith) hsol hF_car
    hF_eq (by positivity) le_rfl hbd
  obtain ⟨_, _, hbdd_E⟩ := hsol.energy_bdd
  have hslice_eq : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      Integrable (fun x : PeriodicTorus d ↦ ⟪youngMomentum (ν (t, x)), b t x⟫) volume ∧
      ∫ x : PeriodicTorus d, ⟪youngMomentum (ν (t, x)), b t x⟫ =
        ∫ x : PeriodicTorus d, youngPairing (ν (t, x))
          (fun z ↦ ⟪stateDensity z • stateVel z, b t x⟫) := by
    filter_upwards [hslice, hbdd_E] with t ⟨_, hx_int, _⟩ ⟨htE_z, _, _⟩
    have hae_eq : (fun x : PeriodicTorus d ↦ ⟪youngMomentum (ν (t, x)), b t x⟫) =ᵐ[volume]
        fun x ↦ youngPairing (ν (t, x)) (fun z ↦ ⟪stateDensity z • stateVel z, b t x⟫) := by
      filter_upwards [htE_z] with x hxE
      have := hsol.young_ν.isProbabilityMeasure (t, x)
      obtain ⟨_, _, hsv, _⟩ := integrable_state_moments_of_energy hγ hxE
      rw [youngMomentum_def, inner_youngVecPairing hsv]
    exact ⟨hx_int.congr hae_eq.symm, integral_congr_ae hae_eq⟩
  have hpair_t : IntegrableOn (fun t ↦ ∫ x : PeriodicTorus d,
      youngPairing (ν (t, x)) (fun z ↦ ⟪stateDensity z • stateVel z, b t x⟫))
      (Ioo 0 T) volume := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ] at hmain
    exact hmain.integral_prod_left
  exact ⟨hslice_eq, hpair_t.congr (hslice_eq.mono fun _ h ↦ h.2.symm)⟩

lemma integrableOn_binaryTensor_mom_kernel {d : ℕ} [NeZero d] {T lam γ : ℝ}
    (hT : 0 < T) (hlam : lam ∈ Ioo 0 1) (hγ : 2 ≤ γ)
    {ν₀ : PeriodicTorus d → Measure (StateSpace d)}
    {ν : ℝ × PeriodicTorus d → Measure (StateSpace d)} {D : ℝ → ℝ}
    (hsol : IsDissipativeMeasureValuedSol T lam γ ν₀ ν D)
    {r : ℝ → PeriodicTorus d → ℝ} {U : ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
    (hsmooth : IsSmoothEulerAlignmentSol T lam γ r U) :
    IntegrableOn (uncurry fun t (p : PeriodicTorus d × PeriodicTorus d) ↦
      youngPairing (binaryTensorYoungMeasure ν (t, p)) (fun w ↦
        stateDensity w.1 * stateDensity w.2 * ⟪stateVel w.1 - stateVel w.2, U t p.1 - U t p.2⟫) *
        periodicFracKernel lam (p.1 - p.2)) (Ioo 0 T ×ˢ univ) volume := by
  let dU_ext : ℝ × PeriodicTorus d × PeriodicTorus d → EuclideanSpace ℝ (Fin d) :=
    fun q ↦ restrictIcc T U (q.1, q.2.1) - restrictIcc T U (q.1, q.2.2)
  have hdU_m : Measurable dU_ext := measurable_restrictIcc_sub hsmooth.U_c1.continuousOn
  let G : ℝ → PeriodicTorus d × PeriodicTorus d → StateSpace d × StateSpace d → ℝ :=
    fun t p w ↦ stateDensity w.1 * stateDensity w.2 *
      ⟪stateVel w.1 - stateVel w.2, U t p.1 - U t p.2⟫
  let G_ext : ℝ × PeriodicTorus d × PeriodicTorus d → StateSpace d × StateSpace d → ℝ :=
    fun q w ↦ stateDensity w.1 * stateDensity w.2 * ⟪stateVel w.1 - stateVel w.2, dU_ext q⟫
  have hG_car : IsCaratheodoryIntegrand G_ext :=
    ⟨fun _ ↦ measurable_const.mul
        ((Continuous.inner (𝕜 := ℝ) continuous_const continuous_id).measurable.comp hdU_m),
      fun _ ↦ (((continuous_stateDensity d).comp continuous_fst).mul
        ((continuous_stateDensity d).comp continuous_snd)).mul
        (Continuous.inner (𝕜 := ℝ) (((continuous_stateVel d).comp continuous_fst).sub
          ((continuous_stateVel d).comp continuous_snd)) continuous_const)⟩
  have hG_eq : ∀ t ∈ Icc 0 T, ∀ (p : PeriodicTorus d × PeriodicTorus d) w,
      G t p w = G_ext (t, p) w := fun t ht p w ↦ by simp only [G, G_ext, dU_ext, restrictIcc_eq ht]
  obtain ⟨_, hmain⟩ := integrableOn_binaryTensor_mul_kernel_of_car hT hlam hγ hsol hsmooth hG_car
    hG_eq (1 / 2 : ℝ) (1 / 2 : ℝ) (by positivity) (by positivity)
    (Eventually.of_forall fun t ↦ Eventually.of_forall fun p ↦ Eventually.of_forall fun w ↦ by
      have hs := mul_nonneg (stateDensity_nonneg w.1) (stateDensity_nonneg w.2)
      have h1 := abs_real_inner_le_norm (stateVel w.1 - stateVel w.2) (U t p.1 - U t p.2)
      have hcs : |⟪stateVel w.1 - stateVel w.2, U t p.1 - U t p.2⟫| ≤
          (1 / 2 : ℝ) * ‖stateVel w.1 - stateVel w.2‖ ^ 2 +
            (1 / 2 : ℝ) * ‖U t p.1 - U t p.2‖ ^ 2 := by
        nlinarith [sq_nonneg (‖stateVel w.1 - stateVel w.2‖ - ‖U t p.1 - U t p.2‖)]
      rw [abs_mul, abs_of_nonneg hs]
      exact (mul_le_mul_of_nonneg_left hcs hs).trans_eq (by ring))
  exact hmain

lemma integrableOn_binaryTensor_rr_diff_kernel {d : ℕ} [NeZero d] {T lam γ : ℝ}
    (hT : 0 < T) (hlam : lam ∈ Ioo 0 1) (hγ : 2 ≤ γ)
    {ν₀ : PeriodicTorus d → Measure (StateSpace d)}
    {ν : ℝ × PeriodicTorus d → Measure (StateSpace d)} {D : ℝ → ℝ}
    (hsol : IsDissipativeMeasureValuedSol T lam γ ν₀ ν D)
    {r : ℝ → PeriodicTorus d → ℝ} {U : ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
    (hsmooth : IsSmoothEulerAlignmentSol T lam γ r U) :
    (∀ᵐ t ∂volume.restrict (Ioo 0 T), Integrable (fun p : PeriodicTorus d × PeriodicTorus d ↦
      youngPairing (binaryTensorYoungMeasure ν (t, p)) (fun w ↦
        r t p.1 * r t p.2 * ⟪U t p.1 - U t p.2,
          (stateVel w.1 - stateVel w.2) - (U t p.1 - U t p.2)⟫) *
        periodicFracKernel lam (p.1 - p.2)) volume) ∧
    IntegrableOn (uncurry fun t (p : PeriodicTorus d × PeriodicTorus d) ↦
      youngPairing (binaryTensorYoungMeasure ν (t, p)) (fun w ↦
        r t p.1 * r t p.2 * ⟪U t p.1 - U t p.2,
          (stateVel w.1 - stateVel w.2) - (U t p.1 - U t p.2)⟫) *
        periodicFracKernel lam (p.1 - p.2)) (Ioo 0 T ×ˢ univ) volume := by
  obtain ⟨K, hK0, hrr_le⟩ := ae_binaryTensor_rr_le_mul_density hT hsol hsmooth
  have hr_m := measurable_restrictIcc hsmooth.r_c1.continuousOn
  let a_ext : ℝ × PeriodicTorus d × PeriodicTorus d → StateSpace d × StateSpace d → ℝ :=
    fun q _ ↦ restrictIcc T r (q.1, q.2.1) * restrictIcc T r (q.1, q.2.2)
  have ha_car : IsCaratheodoryIntegrand a_ext :=
    ⟨fun _ ↦ (hr_m.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
        (hr_m.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))),
      fun _ ↦ continuous_const⟩
  have ha_eq : ∀ t ∈ Icc 0 T, ∀ (p : PeriodicTorus d × PeriodicTorus d)
      (w : StateSpace d × StateSpace d), r t p.1 * r t p.2 = a_ext (t, p) w :=
    fun t ht p _ ↦ by simp only [a_ext, restrictIcc_eq ht]
  refine integrableOn_binaryTensor_diff_inner_aux hT hlam hγ hsol hsmooth ha_car ha_eq
    (M_a := K) hK0 (hrr_le.mono fun _ ht ↦ ht.mono fun _ hp ↦ hp.mono fun _ ⟨hr1, hr2, hrr⟩ ↦ by
      rwa [abs_of_nonneg (mul_nonneg hr1 hr2)])

/-- Integrability of the defect-weight product $(\chi(t) + \xi(t)) \mathcal{D}(t)$ on $(0, T)$. -/
theorem integrableOn_add_mul_of_bdd {T : ℝ} {χ ξ D : ℝ → ℝ}
    (hχ : IntegrableOn χ (Ioo 0 T) volume) (hξ : IntegrableOn ξ (Ioo 0 T) volume)
    (hD_meas : AEStronglyMeasurable D (volume.restrict (Ioo 0 T)))
    (hD_nn : ∀ᵐ t ∂volume.restrict (Ioo 0 T), 0 ≤ D t)
    (hD_bdd : ∃ M ≥ 0, ∀ᵐ t ∂volume.restrict (Ioo 0 T), D t ≤ M) :
    IntegrableOn (fun t ↦ (χ t + ξ t) * D t) (Ioo 0 T) volume := by
  obtain ⟨M_D, hMD0, hMD⟩ := hD_bdd
  refine (((hχ.add hξ).norm).const_mul M_D).mono' ((hχ.aestronglyMeasurable.add
    hξ.aestronglyMeasurable).mul hD_meas) ?_
  filter_upwards [hD_nn, hMD] with t ht0 htM
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ht0, Pi.add_apply, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left htM (abs_nonneg _)).trans_eq (mul_comm _ _)

theorem slice_relativeEnergy_expand {d : ℕ} {γ : ℝ} (hγ : 2 ≤ γ)
    {ν_slice : PeriodicTorus d → Measure (StateSpace d)} (hν : IsYoungMeasure ν_slice)
    (hE_z : ∀ᵐ x : PeriodicTorus d ∂volume, Integrable (energyIntegrand γ) (ν_slice x))
    (hE_x : Integrable (fun x : PeriodicTorus d ↦
      youngPairing (ν_slice x) (energyIntegrand γ)) volume)
    {r_s : PeriodicTorus d → ℝ} {U_s : PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
    (hr_c1 : IsC1Torus r_s) (hU_c1 : IsC1Torus U_s) (hr_pos : ∀ x, 0 < r_s x) :
    Integrable (fun x : PeriodicTorus d ↦
      youngPairing (ν_slice x) (relativeEnergyIntegrand γ r_s U_s x)) volume ∧
    Integrable (fun x : PeriodicTorus d ↦
      youngDensity (ν_slice x) * ((1 / 2 : ℝ) * ‖U_s x‖ ^ 2)) volume ∧
    Integrable (fun x : PeriodicTorus d ↦
      youngDensity (ν_slice x) * pressurePotentialDeriv γ (r_s x)) volume ∧
    Integrable (fun x : PeriodicTorus d ↦ ⟪youngMomentum (ν_slice x), U_s x⟫) volume ∧
    Integrable (fun x : PeriodicTorus d ↦ pressure γ (r_s x)) volume ∧
    relativeEnergy γ ν_slice r_s U_s =
      (∫ x : PeriodicTorus d, youngPairing (ν_slice x) (energyIntegrand γ)) -
        (∫ x : PeriodicTorus d, ⟪youngMomentum (ν_slice x), U_s x⟫) +
        (∫ x : PeriodicTorus d, youngDensity (ν_slice x) * ((1 / 2 : ℝ) * ‖U_s x‖ ^ 2)) -
        (∫ x : PeriodicTorus d, youngDensity (ν_slice x) * pressurePotentialDeriv γ (r_s x)) +
        ∫ x : PeriodicTorus d, pressure γ (r_s x) := by
  have hγ1 : 1 < γ := by linarith
  have hP'0_cont : Continuous fun x : PeriodicTorus d ↦ pressurePotentialDeriv γ (r_s x) :=
    (continuous_pressurePotentialDeriv (by linarith)).comp hr_c1.continuous
  obtain ⟨MP, hMP⟩ := (isCompact_range hP'0_cont.norm).bddAbove
  let g₀ : PeriodicTorus d → ℝ := fun x ↦
    1 + max (2 : ℝ) (γ - 1) * youngPairing (ν_slice x) (energyIntegrand γ)
  have hg₀_int : Integrable g₀ volume :=
    (integrable_const (1 : ℝ)).add (hE_x.const_mul (max (2 : ℝ) (γ - 1)))
  have hg₀_nn : ∀ x, 0 ≤ g₀ x := fun x ↦ add_nonneg zero_le_one (mul_nonneg (by positivity) (by
    rw [youngPairing_apply]; exact integral_nonneg fun z ↦ energyIntegrand_nonneg hγ1 z))
  have hmom_x : ∀ᵐ x : PeriodicTorus d ∂volume,
      Integrable (@stateDensity d) (ν_slice x) ∧
      Integrable (fun z : StateSpace d ↦ stateDensity z • stateVel z) (ν_slice x) ∧
      youngDensity (ν_slice x) ≤ g₀ x ∧
      ‖youngMomentum (ν_slice x)‖ ≤ (1 / 2 : ℝ) * g₀ x := by
    filter_upwards [hE_z] with x hxE
    have := hν.isProbabilityMeasure x
    have hE' : Integrable (fun z : StateSpace d ↦
        stateDensity z ^ γ + stateDensity z * ‖stateVel z‖ ^ 2) (ν_slice x) := by
      refine (hxE.const_mul (max (2 : ℝ) (γ - 1))).mono'
        (((continuous_stateDensity d).rpow_const fun _ ↦ Or.inr (by linarith)).add
          ((continuous_stateDensity d).mul ((continuous_stateVel d).norm.pow 2))
        ).aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
      have hs := stateDensity_nonneg z
      rw [Real.norm_of_nonneg (add_nonneg (Real.rpow_nonneg hs γ) (mul_nonneg hs (sq_nonneg _))),
        energyIntegrand_def, pressurePotential_of_nonneg hs]
      have h1 : stateDensity z ^ γ = (γ - 1) * (stateDensity z ^ γ / (γ - 1)) := by
        field_simp [(by linarith : γ - 1 ≠ 0)]
      nlinarith [le_max_left (2 : ℝ) (γ - 1), le_max_right (2 : ℝ) (γ - 1),
        div_nonneg (Real.rpow_nonneg hs γ) (by linarith : 0 ≤ γ - 1),
        mul_nonneg hs (sq_nonneg ‖stateVel z‖)]
    obtain ⟨hsg_int, hs_int, hsv_int, _⟩ := integrable_state_moments_of_energy hγ hE'
    have hsg_le : youngPairing (ν_slice x) (@stateGrowth d γ) ≤ g₀ x := by
      calc youngPairing (ν_slice x) (@stateGrowth d γ)
          ≤ youngPairing (ν_slice x) (fun z ↦ 1 + max (2 : ℝ) (γ - 1) * energyIntegrand γ z) :=
            youngPairing_mono_ae hsg_int ((integrable_const 1).add (hxE.const_mul _))
              (Eventually.of_forall (stateGrowth_le_one_add_energyIntegrand hγ1))
        _ = g₀ x := by
            rw [youngPairing_add (integrable_const 1) (hxE.const_mul _),
              youngPairing_const, youngPairing_const_mul]
    have hs_le : youngDensity (ν_slice x) ≤ g₀ x := by
      rw [youngDensity_def]
      refine (youngPairing_mono_ae hs_int hsg_int (Eventually.of_forall fun z ↦ ?_)).trans hsg_le
      rw [stateGrowth_def]
      linarith [self_le_one_add_rpow (by linarith : 1 ≤ γ) (stateDensity_nonneg z),
        mul_nonneg (stateDensity_nonneg z) (sq_nonneg ‖stateVel z‖)]
    have hsv_le : ‖youngMomentum (ν_slice x)‖ ≤ (1 / 2 : ℝ) * g₀ x := by
      rw [youngMomentum_def, youngVecPairing_def]
      refine (norm_integral_le_integral_norm _).trans ((integral_mono hsv_int.norm
        (hsg_int.const_mul (1 / 2 : ℝ)) fun z ↦ ?_).trans ?_)
      · rw [norm_smul, Real.norm_of_nonneg (stateDensity_nonneg z)]
        exact stateDensity_mul_norm_stateVel_le (by linarith) z
      · rw [integral_const_mul, ← youngPairing_apply]
        exact mul_le_mul_of_nonneg_left hsg_le (by positivity)
    exact ⟨hs_int, hsv_int, hs_le, hsv_le⟩
  have hm_s : StronglyMeasurable fun x : PeriodicTorus d ↦ youngDensity (ν_slice x) := by
    simp_rw [youngDensity_def]
    exact hν.stronglyMeasurable_youngPairing (continuous_stateDensity d).stronglyMeasurable
  have hs0 : ∀ x, 0 ≤ youngDensity (ν_slice x) := fun x ↦ by
    rw [youngDensity_def, youngPairing_apply]; exact integral_nonneg fun z ↦ stateDensity_nonneg z
  have h1_int : Integrable (fun x : PeriodicTorus d ↦
      youngDensity (ν_slice x) * ((1 / 2 : ℝ) * ‖U_s x‖ ^ 2)) volume := by
    refine (hg₀_int.const_mul ((1 / 2 : ℝ) * torusC1Norm U_s ^ 2)).mono'
      (hm_s.aestronglyMeasurable.mul
        ((continuous_const.mul (hU_c1.continuous.norm.pow 2)).aestronglyMeasurable)) ?_
    filter_upwards [hmom_x] with x ⟨_, _, hs_le, _⟩
    rw [Real.norm_of_nonneg (mul_nonneg (hs0 x) (by positivity))]
    have hU2 : (1 / 2 : ℝ) * ‖U_s x‖ ^ 2 ≤ (1 / 2 : ℝ) * torusC1Norm U_s ^ 2 :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (norm_le_torusC1Norm hU_c1 x) 2) (by positivity)
    exact (mul_le_mul hs_le hU2 (by positivity) (hg₀_nn x)).trans_eq (mul_comm _ _)
  have h2_int : Integrable (fun x : PeriodicTorus d ↦
      youngDensity (ν_slice x) * pressurePotentialDeriv γ (r_s x)) volume := by
    refine (hg₀_int.const_mul MP).mono'
      (hm_s.aestronglyMeasurable.mul hP'0_cont.aestronglyMeasurable) ?_
    filter_upwards [hmom_x] with x ⟨_, _, hs_le, _⟩
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hs0 x)]
    exact (mul_le_mul hs_le (hMP ⟨x, rfl⟩) (abs_nonneg _) (hg₀_nn x)).trans_eq (mul_comm _ _)
  have h3_int : Integrable (fun x : PeriodicTorus d ↦
      ⟪youngMomentum (ν_slice x), U_s x⟫) volume := by
    have hm_m : StronglyMeasurable fun x : PeriodicTorus d ↦
        youngPairing (ν_slice x) (fun z ↦ ⟪stateDensity z • stateVel z, U_s x⟫) :=
      hν.stronglyMeasurable_youngPairing_caratheodory
        ⟨fun _ ↦ (Continuous.inner (𝕜 := ℝ) continuous_const hU_c1.continuous).measurable,
          fun _ ↦ Continuous.inner (𝕜 := ℝ)
            ((continuous_stateDensity d).smul (continuous_stateVel d)) continuous_const⟩
    have h3_eq : (fun x : PeriodicTorus d ↦ ⟪youngMomentum (ν_slice x), U_s x⟫) =ᵐ[volume]
        fun x ↦ youngPairing (ν_slice x) (fun z ↦ ⟪stateDensity z • stateVel z, U_s x⟫) := by
      filter_upwards [hmom_x] with x ⟨_, hsv_int, _, _⟩
      rw [youngMomentum_def, inner_youngVecPairing hsv_int]
    refine (hg₀_int.const_mul ((1 / 2 : ℝ) * torusC1Norm U_s)).mono'
      (hm_m.aestronglyMeasurable.congr h3_eq.symm) ?_
    filter_upwards [hmom_x] with x ⟨_, _, _, hm_le⟩
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul hm_le (norm_le_torusC1Norm hU_c1 x)
      (norm_nonneg _) (mul_nonneg (by positivity) (hg₀_nn x))).trans_eq (by ring))
  have h4_int : Integrable (fun x : PeriodicTorus d ↦ pressure γ (r_s x)) volume :=
    integrable_torus_of_continuous ((continuous_pressure (by linarith)).comp hr_c1.continuous)
  have h_re_ae : (fun x : PeriodicTorus d ↦
      youngPairing (ν_slice x) (relativeEnergyIntegrand γ r_s U_s x)) =ᵐ[volume]
      fun x ↦ youngPairing (ν_slice x) (energyIntegrand γ) - ⟪youngMomentum (ν_slice x), U_s x⟫ +
        youngDensity (ν_slice x) * ((1 / 2 : ℝ) * ‖U_s x‖ ^ 2) -
        youngDensity (ν_slice x) * pressurePotentialDeriv γ (r_s x) + pressure γ (r_s x) := by
    filter_upwards [hE_z, hmom_x] with x hxE ⟨hs_int, hsv_int, _, _⟩
    have := hν.isProbabilityMeasure x
    have hi_in : Integrable (fun z : StateSpace d ↦ ⟪stateDensity z • stateVel z, U_s x⟫)
        (ν_slice x) :=
      ((innerSL ℝ (U_s x)).integrable_comp hsv_int).congr
        (Eventually.of_forall fun z ↦ by simp only [innerSL_apply_apply, real_inner_comm])
    have hs1 : Integrable (fun z ↦ energyIntegrand γ z - ⟪stateDensity z • stateVel z, U_s x⟫)
        (ν_slice x) := hxE.sub hi_in
    have hs2 : Integrable (fun z ↦ energyIntegrand γ z - ⟪stateDensity z • stateVel z, U_s x⟫ +
        stateDensity z * ((1 / 2 : ℝ) * ‖U_s x‖ ^ 2)) (ν_slice x) := hs1.add (hs_int.mul_const _)
    have hs3 : Integrable (fun z ↦ energyIntegrand γ z - ⟪stateDensity z • stateVel z, U_s x⟫ +
        stateDensity z * ((1 / 2 : ℝ) * ‖U_s x‖ ^ 2) -
        stateDensity z * pressurePotentialDeriv γ (r_s x)) (ν_slice x) :=
      hs2.sub (hs_int.mul_const _)
    have hpt : ∀ z, relativeEnergyIntegrand γ r_s U_s x z =
        energyIntegrand γ z - ⟪stateDensity z • stateVel z, U_s x⟫ +
          stateDensity z * ((1 / 2 : ℝ) * ‖U_s x‖ ^ 2) -
          stateDensity z * pressurePotentialDeriv γ (r_s x) + pressure γ (r_s x) := fun z ↦ by
      rw [relativeEnergyIntegrand_expand hγ1 (hr_pos x).le z]; ring
    rw [youngPairing_apply]; simp_rw [hpt]
    rw [integral_add hs3 (integrable_const _), integral_sub hs2 (hs_int.mul_const _),
      integral_add hs1 (hs_int.mul_const _), integral_sub hxE hi_in, integral_mul_const,
      integral_mul_const, integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    simp_rw [← youngPairing_apply, ← youngDensity_def, ← inner_youngVecPairing hsv_int,
      ← youngMomentum_def]
  have hs1 : Integrable (fun x ↦ youngPairing (ν_slice x) (energyIntegrand γ) -
      ⟪youngMomentum (ν_slice x), U_s x⟫) volume := hE_x.sub h3_int
  have hs2 : Integrable (fun x ↦ youngPairing (ν_slice x) (energyIntegrand γ) -
      ⟪youngMomentum (ν_slice x), U_s x⟫ +
      youngDensity (ν_slice x) * ((1 / 2 : ℝ) * ‖U_s x‖ ^ 2)) volume := hs1.add h1_int
  have hs3 : Integrable (fun x ↦ youngPairing (ν_slice x) (energyIntegrand γ) -
      ⟪youngMomentum (ν_slice x), U_s x⟫ +
      youngDensity (ν_slice x) * ((1 / 2 : ℝ) * ‖U_s x‖ ^ 2) -
      youngDensity (ν_slice x) * pressurePotentialDeriv γ (r_s x)) volume := hs2.sub h2_int
  refine ⟨(hs3.add h4_int).congr h_re_ae.symm, h1_int, h2_int, h3_int, h4_int, ?_⟩
  rw [relativeEnergy_def, integral_congr_ae h_re_ae, integral_add hs3 h4_int,
    integral_sub hs2 h2_int, integral_add hs1 h1_int, integral_sub hE_x h3_int]

end Papers.arxiv_2412_09590
