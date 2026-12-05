module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhishek Chaudhary, Ujjwal Koley, Emil
   Wiedemann, "Dissipative measure-valued solutions and weak-strong uniqueness for the Euler
   alignment system", arXiv:2412.09590 (v1), https://arxiv.org/abs/2412.09590, DOI:
   https://doi.org/10.1007/s00028-025-01150-1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2412.09590/README.md.
-/

public import Papers.arxiv_2412_09590.RelativeEnergyIdentity

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Derivation of the Relative Energy Inequality (`\eqref{RE100}`)

This module derives the Section 4.1 relative energy inequality (`\eqref{RE1}`–`\eqref{RE100}`)
comparing a dissipative measure-valued solution `[\nu, \mathcal{D}]` with a smooth classical
solution `(r, \mathbf{U})` of the Euler alignment system on `(0, T) \times \mathbb{T}^d`, combining
the energy inequality (`\eqref{dmvEI}`), momentum defect equation tested against `\mathbf{U}`,
continuity defect equation tested against `\tfrac{1}{2}|\mathbf{U}|^2` and `P'(r)`, smooth pressure
time evolution, and principal-value symmetrization (`pv_symmetrization_slice`), all under standard
Lean axioms.

## Main declarations

- `Papers.«arxiv-2412.09590».relative_energy_inequality`: the sharp Section 4.1 relative energy
  inequality (`\eqref{RE100}`).

## Source correspondence

- `arXiv:2412.09590v1` (`main.tex`), Section 4.1
  (`\eqref{RE1}`–`\eqref{RE100}`).

## Formalization notes

- Preserves the exact minus sign on `reTermI2` from `\eqref{RE7}` and exact `-1/2` factor on
  `reTermI4` (which were typographically altered in `\eqref{RE8}`–`\eqref{RE9}`).
-/

public section

namespace Papers.arxiv_2412_09590

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

lemma integrable_add_fn {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun x ↦ f x + g x) μ :=
  hf.add hg

lemma integrable_sub_fn {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun x ↦ f x - g x) μ :=
  hf.sub hg

lemma integrable_neg_fn {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : Integrable f μ) :
    Integrable (fun x ↦ -f x) μ :=
  hf.neg

lemma integrable_const_mul_fn {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (c : ℝ) {f : α → ℝ} (hf : Integrable f μ) :
    Integrable (fun x ↦ c * f x) μ :=
  hf.const_mul c

lemma integral_add_fn {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    (∫ x, f x ∂μ) + (∫ x, g x ∂μ) = ∫ x, (f x + g x) ∂μ :=
  (integral_add hf hg).symm

lemma integral_sub_fn {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    (∫ x, f x ∂μ) - (∫ x, g x ∂μ) = ∫ x, (f x - g x) ∂μ :=
  (integral_sub hf hg).symm

lemma integral_neg_fn {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : α → ℝ) : -(∫ x, f x ∂μ) = ∫ x, (-f x) ∂μ :=
  (integral_neg f).symm

lemma integral_const_mul_fn {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (c : ℝ) (f : α → ℝ) : c * (∫ x, f x ∂μ) = ∫ x, c * f x ∂μ :=
  (integral_const_mul c f).symm

private lemma continuous_sum_univ {X ι E : Type*} [TopologicalSpace X] [Fintype ι]
    [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E] {f : ι → X → E}
    (hf : ∀ i, Continuous (f i)) : Continuous (fun x ↦ ∑ i : ι, f i x) := by
  classical
  have h : ∀ s : Finset ι, Continuous (fun x ↦ ∑ i ∈ s, f i x) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact (hf a).add ih
  exact h Finset.univ

lemma continuous_relativeEnergyIntegrand_state {d : ℕ} {γ : ℝ} (hγ : 1 ≤ γ)
    (r_s : PeriodicTorus d → ℝ) (U_s : PeriodicTorus d → EuclideanSpace ℝ (Fin d))
    (x : PeriodicTorus d) :
    Continuous (relativeEnergyIntegrand γ r_s U_s x) := by
  rw [funext (relativeEnergyIntegrand_def γ r_s U_s x)]
  exact (((continuous_const.mul (continuous_stateDensity d)).mul
    (((continuous_stateVel d).sub continuous_const).norm.pow 2)).add
    ((continuous_relativePressurePotential hγ).comp
      ((continuous_stateDensity d).prodMk continuous_const)))

private lemma continuous_torusConvDeriv_state {d : ℕ}
    (U_s : PeriodicTorus d → EuclideanSpace ℝ (Fin d)) (x : PeriodicTorus d)
    (v_fn : StateSpace d → EuclideanSpace ℝ (Fin d)) (hv : Continuous v_fn) :
    Continuous (fun z : StateSpace d ↦ torusConvDeriv U_s x (v_fn z)) := by
  have heq : (fun z : StateSpace d ↦ torusConvDeriv U_s x (v_fn z)) = fun z ↦
      ∑ j : Fin d, ⟪v_fn z, EuclideanSpace.single j (1 : ℝ)⟫ • torusPartDeriv j U_s x := by
    ext z i; simp [torusConvDeriv_def, EuclideanSpace.inner_single_right]
  rw [heq]
  exact continuous_sum_univ fun j ↦
    (Continuous.inner (𝕜 := ℝ) hv
      (continuous_const (y := EuclideanSpace.single j (1 : ℝ)))).smul continuous_const

private lemma norm_sub_sq_le_two {E : Type*} [SeminormedAddCommGroup E] (v u : E) {C : ℝ}
    (hu : ‖u‖ ≤ C) : ‖v - u‖ ^ 2 ≤ 2 * ‖v‖ ^ 2 + 2 * C ^ 2 := by
  have h1 : ‖v - u‖ ≤ ‖v‖ + C := (norm_sub_le v u).trans (add_le_add le_rfl hu)
  have hC : 0 ≤ C := (norm_nonneg u).trans hu
  have h2 : (‖v - u‖) ^ 2 ≤ (‖v‖ + C) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h3 : (‖v‖ + C) ^ 2 ≤ 2 * ‖v‖ ^ 2 + 2 * C ^ 2 := by linarith [sq_nonneg (‖v‖ - C)]
  exact h2.trans h3

private lemma stateDensity_mul_sub_sq_le_stateGrowth {d : ℕ} {γ : ℝ} (hγ : 1 ≤ γ)
    {u : EuclideanSpace ℝ (Fin d)} {C : ℝ} (hu : ‖u‖ ≤ C) (z : StateSpace d) :
    stateDensity z * ‖stateVel z - u‖ ^ 2 ≤ (2 + 2 * C ^ 2) * stateGrowth γ z := by
  have hs := stateDensity_nonneg z
  have hsg1 : stateDensity z ≤ stateGrowth γ z := by
    rw [stateGrowth_def]
    linarith [self_le_one_add_rpow hγ hs, mul_nonneg hs (sq_nonneg ‖stateVel z‖)]
  have hsg2 : stateDensity z * ‖stateVel z‖ ^ 2 ≤ stateGrowth γ z := by
    rw [stateGrowth_def]; linarith [Real.rpow_nonneg hs γ]
  calc stateDensity z * ‖stateVel z - u‖ ^ 2
      ≤ stateDensity z * (2 * ‖stateVel z‖ ^ 2 + 2 * C ^ 2) :=
        mul_le_mul_of_nonneg_left (norm_sub_sq_le_two (stateVel z) u hu) hs
    _ = 2 * (stateDensity z * ‖stateVel z‖ ^ 2) + (2 * C ^ 2) * stateDensity z := by ring
    _ ≤ 2 * stateGrowth γ z + (2 * C ^ 2) * stateGrowth γ z :=
        add_le_add (mul_le_mul_of_nonneg_left hsg2 zero_le_two)
          (mul_le_mul_of_nonneg_left hsg1 (by positivity))
    _ = (2 + 2 * C ^ 2) * stateGrowth γ z := by ring

lemma integrable_relativeEnergyIntegrand_slice {d : ℕ} {μ : Measure (StateSpace d)}
    [IsProbabilityMeasure μ] {γ : ℝ} (hγ : 1 < γ)
    (hxE : Integrable (fun z : StateSpace d ↦
      stateDensity z ^ γ + stateDensity z * ‖stateVel z‖ ^ 2) μ)
    (hxV : Integrable (fun z : StateSpace d ↦ ‖stateVel z‖ ^ 2) μ)
    {r_s : PeriodicTorus d → ℝ} {U_s : PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
    (hU_c1 : IsC1Torus U_s) {x : PeriodicTorus d} (hrx : 0 < r_s x) :
    Integrable (relativeEnergyIntegrand γ r_s U_s x) μ := by
  set C := torusC1Norm U_s
  have hrx_pow : 0 ≤ (r_s x) ^ γ := Real.rpow_nonneg hrx.le γ
  refine integrable_of_state_bound (C₁ := 1 + C ^ 2 + (γ - 1)⁻¹ + (r_s x) ^ γ) (C₂ := 0)
    (by linarith) hxE hxV (continuous_relativeEnergyIntegrand_state hγ.le r_s U_s x)
    (add_nonneg (add_nonneg (add_nonneg zero_le_one (sq_nonneg C)) (by positivity)) hrx_pow)
    le_rfl fun z ↦ ?_
  have hs := stateDensity_nonneg z
  rw [zero_mul, add_zero, abs_of_nonneg (relativeEnergyIntegrand_nonneg hγ hrx z),
    relativeEnergyIntegrand_def, relativePressurePotential_eq_sub_add_pressure hγ hrx.le,
    pressurePotential_of_nonneg hs, div_eq_inv_mul (stateDensity z ^ γ) (γ - 1),
    pressure_of_nonneg hrx.le]
  have hk : (1 / 2 : ℝ) * stateDensity z * ‖stateVel z - U_s x‖ ^ 2 ≤
      (1 + C ^ 2) * stateGrowth γ z := by
    have := mul_le_mul_of_nonneg_left
      (stateDensity_mul_sub_sq_le_stateGrowth hγ.le (norm_le_torusC1Norm hU_c1 x) z)
      (by positivity : (0 : ℝ) ≤ 1 / 2)
    linarith
  have hsg_one : 1 ≤ stateGrowth γ z := by
    rw [stateGrowth_def]
    linarith [Real.rpow_nonneg hs γ, mul_nonneg hs (sq_nonneg ‖stateVel z‖)]
  have hsg_pow : stateDensity z ^ γ ≤ stateGrowth γ z := by
    rw [stateGrowth_def]; linarith [mul_nonneg hs (sq_nonneg ‖stateVel z‖)]
  have hp1 := mul_le_mul_of_nonneg_left hsg_pow (show (0 : ℝ) ≤ (γ - 1)⁻¹ by positivity)
  have hp2 := mul_le_mul_of_nonneg_left hsg_one hrx_pow
  have hsp := mul_nonneg hs (pressurePotentialDeriv_nonneg hγ (r_s x))
  linarith

private lemma integrable_convDeriv_diff_slice {d : ℕ} {μ : Measure (StateSpace d)}
    [IsProbabilityMeasure μ] {γ : ℝ} (hγ : 1 ≤ γ)
    (hxE : Integrable (fun z : StateSpace d ↦
      stateDensity z ^ γ + stateDensity z * ‖stateVel z‖ ^ 2) μ)
    (hxV : Integrable (fun z : StateSpace d ↦ ‖stateVel z‖ ^ 2) μ)
    {U_s : PeriodicTorus d → EuclideanSpace ℝ (Fin d)} (hU_c1 : IsC1Torus U_s)
    (x : PeriodicTorus d) :
    Integrable (fun z : StateSpace d ↦ stateDensity z *
      ⟪torusConvDeriv U_s x (stateVel z - U_s x), U_s x - stateVel z⟫) μ := by
  set C := torusC1Norm U_s
  have hC0 : 0 ≤ C := torusC1Norm_nonneg hU_c1
  refine integrable_of_state_bound (C₁ := C * (2 + 2 * C ^ 2)) (C₂ := 0) (by linarith) hxE hxV
    ((continuous_stateDensity d).mul (Continuous.inner (𝕜 := ℝ)
      (continuous_torusConvDeriv_state U_s x (fun z ↦ stateVel z - U_s x)
        ((continuous_stateVel d).sub continuous_const))
      (continuous_const.sub (continuous_stateVel d))))
    (mul_nonneg hC0 (by positivity)) le_rfl fun z ↦ ?_
  have hs := stateDensity_nonneg z
  have hcd := norm_torusConvDeriv_le hU_c1 x (stateVel z - U_s x)
  rw [zero_mul, add_zero, abs_mul, abs_of_nonneg hs]
  have hin : |⟪torusConvDeriv U_s x (stateVel z - U_s x), U_s x - stateVel z⟫| ≤
      C * ‖stateVel z - U_s x‖ ^ 2 := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [norm_sub_rev (U_s x) (stateVel z)]
    exact (mul_le_mul_of_nonneg_right hcd (norm_nonneg _)).trans_eq (by ring)
  calc stateDensity z * |⟪torusConvDeriv U_s x (stateVel z - U_s x), U_s x - stateVel z⟫|
      ≤ C * (stateDensity z * ‖stateVel z - U_s x‖ ^ 2) :=
        (mul_le_mul_of_nonneg_left hin hs).trans_eq (by ring)
    _ ≤ C * ((2 + 2 * C ^ 2) * stateGrowth γ z) :=
        mul_le_mul_of_nonneg_left
          (stateDensity_mul_sub_sq_le_stateGrowth hγ (norm_le_torusC1Norm hU_c1 x) z) hC0
    _ = (C * (2 + 2 * C ^ 2)) * stateGrowth γ z := by ring

private lemma pointwise_local_relEnergy_algebra {d : ℕ} {T lam γ : ℝ} (hγ : 1 < γ)
    {r : ℝ → PeriodicTorus d → ℝ} {U : ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
    (hsmooth : IsSmoothEulerAlignmentSol T lam γ r U) {t : ℝ} (ht : t ∈ Ioo 0 T)
    (x : PeriodicTorus d) (z : StateSpace d) :
    -(⟪stateDensity z • stateVel z, spaceTimeDt T U t x⟫ +
        stateDensity z * ⟪torusConvDeriv (U t) x (stateVel z), stateVel z⟫ +
        pressure γ (stateDensity z) * torusDiv (U t) x) +
      (stateDensity z * spaceTimeDt T (fun s y ↦ (1 / 2 : ℝ) * ‖U s y‖ ^ 2) t x +
        ⟪stateDensity z • stateVel z, torusGrad (fun y ↦ (1 / 2 : ℝ) * ‖U t y‖ ^ 2) x⟫) -
      (stateDensity z * spaceTimeDt T (fun s y ↦ pressurePotentialDeriv γ (r s y)) t x +
        ⟪stateDensity z • stateVel z, torusGrad (fun y ↦ pressurePotentialDeriv γ (r t y)) x⟫) +
      (pressure γ (r t x) - r t x * pressureDeriv γ (r t x)) * torusDiv (U t) x =
    stateDensity z * ⟪torusConvDeriv (U t) x (stateVel z - U t x), U t x - stateVel z⟫ -
      relativePressure γ (stateDensity z) (r t x) * torusDiv (U t) x +
      (stateDensity z - r t x) * ⟪U t x - stateVel z, alignmentForcePV lam (r t) (U t) x⟫ +
      r t x * ⟪U t x - stateVel z, alignmentForcePV lam (r t) (U t) x⟫ := by
  have ht_cc : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
  have hr_c1 := hsmooth.r_c1.isC1Torus ht_cc
  have hU_c1 := hsmooth.U_c1.isC1Torus ht_cc
  have hrx : 0 < r t x := hsmooth.r_pos t ht_cc x
  have hdt_r : spaceTimeDt T r t x =
      -(⟪torusGrad (r t) x, U t x⟫ + r t x * torusDiv (U t) x) := by
    have hc := hsmooth.continuity_eq t ht_cc x
    rw [torusDiv_smul hr_c1 hU_c1 x] at hc; linarith
  have hgrad_p : (r t x)⁻¹ • torusGrad (fun y ↦ pressure γ (r t y)) x =
      (pressureDeriv γ (r t x) / r t x) • torusGrad (r t) x := by
    rw [torusGrad_comp_scalar hr_c1 (differentiableAt_pressure hrx), deriv_pressure hrx,
      smul_smul, div_eq_inv_mul]
  have hdt_U : spaceTimeDt T U t x = alignmentForcePV lam (r t) (U t) x -
      torusConvDeriv (U t) x (U t x) -
      (pressureDeriv γ (r t x) / r t x) • torusGrad (r t) x := by
    have hm := hsmooth.momentum_eq t ht_cc x
    rw [hgrad_p] at hm
    calc spaceTimeDt T U t x
        = (spaceTimeDt T U t x + torusConvDeriv (U t) x (U t x) +
            (pressureDeriv γ (r t x) / r t x) • torusGrad (r t) x) -
          torusConvDeriv (U t) x (U t x) -
          (pressureDeriv γ (r t x) / r t x) • torusGrad (r t) x := by abel
      _ = _ := by rw [hm]
  simp_rw [real_inner_smul_left]
  rw [spaceTimeDt_norm_sq hsmooth.U_c1 ht x,
    ← inner_torusConvDeriv_self hU_c1 x (stateVel z),
    spaceTimeDt_pressurePotentialDeriv hγ hsmooth.r_c1 hsmooth.r_pos ht x, hdt_r,
    torusGrad_pressurePotentialDeriv hγ hsmooth.r_c1 hsmooth.r_pos ht_cc x,
    real_inner_smul_right, hdt_U, torusConvDeriv_sub, relativePressure_def]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_right,
    real_inner_comm (torusGrad (r t) x) (U t x)]
  have hdiv_r : (pressureDeriv γ (r t x) / r t x) * (r t x * torusDiv (U t) x) =
      pressureDeriv γ (r t x) * torusDiv (U t) x := by field_simp [hrx.ne']
  rw [show (pressureDeriv γ (r t x) / r t x) *
      -(⟪torusGrad (r t) x, U t x⟫ + r t x * torusDiv (U t) x) =
      -(pressureDeriv γ (r t x) / r t x) * ⟪torusGrad (r t) x, U t x⟫ -
        (pressureDeriv γ (r t x) / r t x) * (r t x * torusDiv (U t) x) by ring, hdiv_r]
  rw [real_inner_comm (stateVel z) (torusConvDeriv (U t) x (U t x)),
    real_inner_comm (U t x) (torusConvDeriv (U t) x (U t x))]
  ring

private lemma pointwise_nonlocal_relEnergy_algebra {d : ℕ} (s s' r1 r2 : ℝ)
    (dv dU : EuclideanSpace ℝ (Fin d)) :
    -(1 / 2 : ℝ) * (s * s' * ‖dv‖ ^ 2) +
      (1 / 2 : ℝ) * (s * s' * ⟪dv, dU⟫) +
      (1 / 2 : ℝ) * (r1 * r2 * ⟪dU, dv - dU⟫) =
    -(1 / 2 : ℝ) * (s * s' * ‖dv - dU‖ ^ 2) -
      (1 / 2 : ℝ) * ((s * s' - r1 * r2) * ⟪dU, dv - dU⟫) := by
  rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm dU dv]
  ring

/-- **Relative energy inequality** (`\eqref{RE100}`, Section 4.1):
For any dissipative measure-valued solution $[\nu, \mathcal{D}]$ and any smooth classical solution
$(r, \mathbf{U})$ of the Euler alignment system on $(0, T) \times \mathbb{T}^d$, there exist
nonnegative $L^1(0, T)$ weights $\chi, \xi$ and a constant $C_{\mathrm{def}} \ge 0$ such that
$(\chi + \xi)\mathcal{D} \in L^1(0, T)$ and `\eqref{RE100}` holds for a.e. $\tau \in (0, T)$. -/
theorem relative_energy_inequality {d : ℕ} [NeZero d] {T lam γ : ℝ}
    (hT : 0 < T) (hlam : lam ∈ Ioo 0 1) (hγ : 2 ≤ γ)
    {ν₀ : PeriodicTorus d → Measure (StateSpace d)}
    {ν : ℝ × PeriodicTorus d → Measure (StateSpace d)} {D : ℝ → ℝ}
    (hsol : IsDissipativeMeasureValuedSol T lam γ ν₀ ν D)
    {r : ℝ → PeriodicTorus d → ℝ} {U : ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
    (hsmooth : IsSmoothEulerAlignmentSol T lam γ r U) :
    ∃ (χ ξ : ℝ → ℝ) (C_def : ℝ),
      0 ≤ C_def ∧
      IntegrableOn χ (Ioo 0 T) volume ∧
      IntegrableOn ξ (Ioo 0 T) volume ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), 0 ≤ χ t ∧ 0 ≤ ξ t) ∧
      IntegrableOn (fun t ↦ (χ t + ξ t) * D t) (Ioo 0 T) volume ∧
      ∀ᵐ τ ∂volume.restrict (Ioo 0 T),
        relativeEnergy γ (fun x ↦ ν (τ, x)) (r τ) (U τ) +
          (1 / 2 : ℝ) * nonlocalRelDiss lam ν U τ + D τ ≤
        relativeEnergy γ ν₀ (r 0) (U 0) +
          reTermI1 ν U τ + reTermI2 γ ν r U τ +
          reTermI3 lam ν r U τ + reTermI4 lam ν r U τ +
          C_def * ∫ t in Ioo 0 τ, (χ t + ξ t) * D t := by
  have hγ1 : 1 < γ := by linarith
  obtain ⟨r_min, _, hr_min_pos, _, hr_mm⟩ := exists_r_min_max_of_isSmooth hT hsmooth
  let ψK : ℝ → PeriodicTorus d → ℝ := fun t x ↦ (1 / 2 : ℝ) * ‖U t x‖ ^ 2
  let ψP : ℝ → PeriodicTorus d → ℝ := fun t x ↦ pressurePotentialDeriv γ (r t x)
  have hψK : IsC1SpaceTime T ψK := isC1SpaceTime_half_norm_sq hsmooth.U_c1
  have hψP : IsC1SpaceTime T ψP :=
    isC1SpaceTime_pressurePotentialDeriv hγ1 hr_min_pos hsmooth.r_c1 fun t ht x ↦ (hr_mm t ht x).1
  obtain ⟨rC, χ, hχ_int, hχ_nn, hcont_eq⟩ := hsol.continuity_defect
  obtain ⟨rM, ξ, hξ_int, hξ_nn, hmom_eq⟩ := hsol.momentum_defect
  obtain ⟨hdefK_int, hdefK_bd, hcontK⟩ := hcont_eq ψK hψK
  obtain ⟨hdefP_int, hdefP_bd, hcontP⟩ := hcont_eq ψP hψP
  obtain ⟨hdefM_int, hdefM_bd, hmomU⟩ := hmom_eq U hsmooth.U_c1
  obtain ⟨MU, hMU0, hMU⟩ := hsmooth.U_c1.torusC1Norm_bdd hT.le
  obtain ⟨MK, _, hMK⟩ := hψK.torusC1Norm_bdd hT.le
  obtain ⟨MP, _, hMP⟩ := hψP.torusC1Norm_bdd hT.le
  set C_def : ℝ := max MU (MK + MP)
  have hC_def0 : 0 ≤ C_def := le_max_of_le_left hMU0
  have hD_prod_int :=
    integrableOn_add_mul_of_bdd hχ_int hξ_int hsol.D_meas hsol.D_nonneg hsol.D_bdd
  refine ⟨χ, ξ, C_def, hC_def0, hχ_int, hξ_int, hχ_nn.and hξ_nn, hD_prod_int, ?_⟩
  have hI1_prod := integrableOn_reTermI1_integrand hT hγ hsol hsmooth
  have hI2_prod := integrableOn_reTermI2_integrand hT hγ hsol hsmooth
  have hI3_prod := integrableOn_reTermI3_integrand hT hlam hγ hsol hsmooth
  have hI4_prod := integrableOn_reTermI4_integrand hT hlam hγ hsol hsmooth
  have hND_prod := integrableOn_nonlocalRelDiss_integrand hT hlam hγ hsol hsmooth
  have h_dtU := integrable_Ioo_inner_youngMomentum hT hγ hsol hsmooth.U_c1.continuousOn_spaceTimeDt
  have h_cd := integrableOn_youngConvDeriv_self hT hγ hsol hsmooth.U_c1
  have h_pdiv := integrableOn_youngPressure_mul hT hγ hsol hsmooth.U_c1.continuousOn_torusDiv
  have h_dtK := integrableOn_youngDensity_mul hT hγ hsol hψK.continuousOn_spaceTimeDt
  have h_gK := integrable_Ioo_inner_youngMomentum hT hγ hsol hψK.continuousOn_torusGrad
  have h_dtP := integrableOn_youngDensity_mul hT hγ hsol hψP.continuousOn_spaceTimeDt
  have h_gP := integrable_Ioo_inner_youngMomentum hT hγ hsol hψP.continuousOn_torusGrad
  have h_mker := integrableOn_binaryTensor_mom_kernel hT hlam hγ hsol hsmooth
  have h_rr := integrableOn_binaryTensor_rr_diff_kernel hT hlam hγ hsol hsmooth
  have h_rA : IntegrableOn (uncurry fun t x ↦ youngPairing (ν (t, x)) (fun z ↦
      r t x * ⟪U t x - stateVel z, alignmentForcePV lam (r t) (U t) x⟫))
      (Ioo 0 T ×ˢ univ) volume := by
    obtain ⟨r_min2, r_max, hr_min2_pos, hr_le, hr_mm2⟩ := exists_r_min_max_of_isSmooth hT hsmooth
    obtain ⟨MU1, hMU10, hMU1⟩ := hsmooth.U_c1.torusC1Norm_bdd hT.le
    obtain ⟨F_bd, hF_bd0, hF_bd⟩ := exists_norm_alignmentForcePV_le hT.le hlam hsmooth
    let F_ext : ℝ × PeriodicTorus d → StateSpace d → ℝ := fun q z ↦
      restrictIcc T r q * ⟪restrictIcc T U q - stateVel z,
        restrictIcc T (fun t x ↦ alignmentForcePV lam (r t) (U t) x) q⟫
    have hF_car : IsCaratheodoryIntegrand F_ext :=
      ⟨fun _ ↦ (measurable_restrictIcc hsmooth.r_c1.continuousOn).mul
          ((Continuous.inner (𝕜 := ℝ) continuous_fst continuous_snd).measurable.comp
            (((measurable_restrictIcc hsmooth.U_c1.continuousOn).sub measurable_const).prodMk
              (measurable_restrictIcc (continuousOn_alignmentForcePV_re hlam hsmooth hT.le)))),
        fun _ ↦ continuous_const.mul (Continuous.inner (𝕜 := ℝ)
          (continuous_const.sub (continuous_stateVel d)) continuous_const)⟩
    have hr_max0 : 0 ≤ r_max := hr_min2_pos.le.trans hr_le
    exact (integrableOn_youngPairing_of_bound hT (by linarith) hsol hF_car
      (fun t ht x z ↦ by simp only [F_ext, restrictIcc_eq ht])
      (C₁ := r_max * F_bd * (1 + MU1)) (C₂ := r_max * F_bd) (by positivity) (by positivity)
      fun t ht x z ↦ by
        have hrx0 : 0 ≤ r t x := (hsmooth.r_pos t ht x).le
        have hrxM : r t x ≤ r_max := (hr_mm2 t ht x).2
        have hUx := (norm_le_torusC1Norm (hsmooth.U_c1.isC1Torus ht) x).trans (hMU1 t ht)
        have h1g : 1 ≤ stateGrowth γ z := by
          rw [stateGrowth_def]
          linarith [Real.rpow_nonneg (stateDensity_nonneg z) γ,
            mul_nonneg (stateDensity_nonneg z) (sq_nonneg ‖stateVel z‖)]
        have hv1 : ‖stateVel z‖ - 1 ≤ ‖stateVel z‖ ^ 2 := by
          nlinarith [sq_nonneg (‖stateVel z‖ - 1 / 2)]
        have hrf0 : 0 ≤ r_max * F_bd := mul_nonneg hr_max0 hF_bd0
        rw [abs_mul, abs_of_nonneg hrx0]
        calc r t x * |⟪U t x - stateVel z, alignmentForcePV lam (r t) (U t) x⟫|
            ≤ r_max * ((MU1 + ‖stateVel z‖) * F_bd) :=
              mul_le_mul hrxM ((abs_real_inner_le_norm _ _).trans
                (mul_le_mul ((norm_sub_le _ _).trans (add_le_add hUx le_rfl))
                  (hF_bd t ht x) (norm_nonneg _) (add_nonneg hMU10 (norm_nonneg _))))
                (abs_nonneg _) hr_max0
          _ = (r_max * F_bd * (1 + MU1)) * 1 + (r_max * F_bd) * (‖stateVel z‖ - 1) := by ring
          _ ≤ (r_max * F_bd * (1 + MU1)) * stateGrowth γ z +
                (r_max * F_bd) * ‖stateVel z‖ ^ 2 :=
              add_le_add (mul_le_mul_of_nonneg_left h1g (mul_nonneg hrf0 (by linarith)))
                (mul_le_mul_of_nonneg_left hv1 hrf0)).choose_spec.2.2
  obtain ⟨_, _, hbdd_E⟩ := hsol.energy_bdd
  obtain ⟨_, _, hbdd_v⟩ := hsol.vel_sq_bdd
  have hE_slice : ∀ᵐ τ ∂volume.restrict (Ioo 0 T),
      ∀ᵐ x : PeriodicTorus d ∂volume, Integrable (energyIntegrand γ) (ν (τ, x)) := by
    filter_upwards [hbdd_E] with τ ⟨hτ_z, _, _⟩
    filter_upwards [hτ_z] with x hx
    have := hsol.young_ν.isProbabilityMeasure (τ, x)
    exact (integrable_state_moments_of_energy hγ hx).2.2.2
  have hE_int_slice : ∀ᵐ τ ∂volume.restrict (Ioo 0 T),
      Integrable (fun x : PeriodicTorus d ↦
        youngPairing (ν (τ, x)) (energyIntegrand γ)) volume := by
    filter_upwards [hbdd_E, hE_slice] with τ ⟨_, hτ_x, _⟩ hτ_z
    refine (hτ_x.const_mul (max (1 / 2 : ℝ) (γ - 1)⁻¹)).mono'
      ((hsol.young_ν.comp_measurable (measurable_const.prodMk measurable_id)
        ).stronglyMeasurable_youngPairing
        (continuous_energyIntegrand (by linarith)).stronglyMeasurable).aestronglyMeasurable ?_
    filter_upwards [hτ_z] with x hxE
    rw [Real.norm_of_nonneg (by
      rw [youngPairing_apply]; exact integral_nonneg fun z ↦ energyIntegrand_nonneg hγ1 z)]
    have hsum : Integrable (fun z : StateSpace d ↦
        stateDensity z ^ γ + stateDensity z * ‖stateVel z‖ ^ 2) (ν (τ, x)) := by
      have := hsol.young_ν.isProbabilityMeasure (τ, x)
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
    rw [← youngPairing_const_mul]
    refine youngPairing_mono_ae hxE (hsum.const_mul _) (Eventually.of_forall fun z ↦ ?_)
    have hs := stateDensity_nonneg z
    rw [energyIntegrand_def, pressurePotential_of_nonneg hs,
      div_eq_inv_mul (stateDensity z ^ γ) (γ - 1)]
    have h1 := mul_le_mul_of_nonneg_right (le_max_left (1 / 2 : ℝ) (γ - 1)⁻¹)
      (mul_nonneg hs (sq_nonneg ‖stateVel z‖))
    have h2 := mul_le_mul_of_nonneg_right (le_max_right (1 / 2 : ℝ) (γ - 1)⁻¹)
      (Real.rpow_nonneg hs γ)
    linarith
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hsol.energy_ineq, hcontK, hcontP, hmomU,
    hE_slice, hE_int_slice] with τ hτ hE_in hK_eq hP_eq hM_eq hτE_z hτE_x
  have hτ_cc : τ ∈ Icc 0 T := Ioo_subset_Icc_self hτ
  have h0_cc : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hexp_τ := (slice_relativeEnergy_expand (ν_slice := fun x ↦ ν (τ, x)) hγ
    (hsol.young_ν.comp_measurable (measurable_const.prodMk measurable_id)) hτE_z hτE_x
    (hsmooth.r_c1.isC1Torus hτ_cc) (hsmooth.U_c1.isC1Torus hτ_cc)
    (hsmooth.r_pos τ hτ_cc)).2.2.2.2.2
  have hexp_0 := (slice_relativeEnergy_expand hγ hsol.young_ν₀ hsol.init_energy_integrable.1
    hsol.init_energy_integrable.2 (hsmooth.r_c1.isC1Torus h0_cc)
    (hsmooth.U_c1.isC1Torus h0_cc) (hsmooth.r_pos 0 h0_cc)).2.2.2.2.2
  have hp_ftc : (∫ x : PeriodicTorus d, pressure γ (r τ x)) -
      (∫ x : PeriodicTorus d, pressure γ (r 0 x)) =
      ∫ t in Ioo 0 τ, ∫ x : PeriodicTorus d,
        (pressure γ (r t x) - r t x * pressureDeriv γ (r t x)) * torusDiv (U t) x := by
    rw [integral_pressure_sub_eq hT hγ1 hsmooth hτ_cc]
    exact setIntegral_congr_fun measurableSet_Ioo fun t ht ↦
      integral_pressureDeriv_mul_spaceTimeDt hγ1 hsmooth ⟨ht.1, ht.2.trans hτ.2⟩
  obtain ⟨hi_I1, hs_I1⟩ := integrableOn_Ioo_slices hτ hI1_prod
  obtain ⟨hi_I2, hs_I2⟩ := integrableOn_Ioo_slices hτ hI2_prod
  obtain ⟨hi_I3, hs_I3⟩ := integrableOn_Ioo_slices hτ hI3_prod
  obtain ⟨hi_I4, hs_I4⟩ := integrableOn_Ioo_slices hτ hI4_prod
  obtain ⟨hi_ND, hs_ND⟩ := integrableOn_Ioo_slices hτ hND_prod
  obtain ⟨hi_ediss, hs_ediss⟩ := integrableOn_Ioo_slices hτ hsol.nonlocal_diss_integrable
  obtain ⟨hi_mker, hs_mker⟩ := integrableOn_Ioo_slices hτ h_mker
  obtain ⟨hi_rr, hs_rr⟩ := integrableOn_Ioo_slices hτ h_rr.2
  obtain ⟨hi_rA, hs_rA⟩ := integrableOn_Ioo_slices hτ h_rA
  obtain ⟨hi_cd, hs_cd⟩ := integrableOn_Ioo_slices hτ h_cd
  obtain ⟨hi_pdiv, hs_pdiv⟩ := integrableOn_Ioo_slices hτ h_pdiv
  obtain ⟨hi_dtK, hs_dtK⟩ := integrableOn_Ioo_slices hτ h_dtK
  obtain ⟨hi_dtP, hs_dtP⟩ := integrableOn_Ioo_slices hτ h_dtP
  have hi_dtU : Integrable (fun t ↦ ∫ x, ⟪youngMomentum (ν (t, x)), spaceTimeDt T U t x⟫)
      (volume.restrict (Ioo 0 τ)) := h_dtU.2.mono_set (Ioo_subset_Ioo_right hτ.2.le)
  have hi_gK : Integrable (fun t ↦ ∫ x, ⟪youngMomentum (ν (t, x)), torusGrad (ψK t) x⟫)
      (volume.restrict (Ioo 0 τ)) := h_gK.2.mono_set (Ioo_subset_Ioo_right hτ.2.le)
  have hi_gP : Integrable (fun t ↦ ∫ x, ⟪youngMomentum (ν (t, x)), torusGrad (ψP t) x⟫)
      (volume.restrict (Ioo 0 τ)) := h_gP.2.mono_set (Ioo_subset_Ioo_right hτ.2.le)
  have hi_pr : Integrable (fun t ↦ ∫ x : PeriodicTorus d,
      (pressure γ (r t x) - r t x * pressureDeriv γ (r t x)) * torusDiv (U t) x)
      (volume.restrict (Ioo 0 τ)) := by
    have hcont_pr : ContinuousOn (uncurry fun t x ↦
        (pressure γ (r t x) - r t x * pressureDeriv γ (r t x)) * torusDiv (U t) x)
        (Icc 0 T ×ˢ univ) :=
      (((hsmooth.r_c1.comp_contDiff (contDiff_pressure hγ1)).continuousOn.sub
        (hsmooth.r_c1.continuousOn.mul
          ((continuous_pressureDeriv hγ1.le).comp_continuousOn hsmooth.r_c1.continuousOn))).mul
        hsmooth.U_c1.continuousOn_torusDiv)
    have hp := (hcont_pr.integrableOn_compact (μ := volume)
      (isCompact_Icc.prod isCompact_univ)).mono_set
      (prod_mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hτ.2.le)) Subset.rfl)
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ] at hp
    exact hp.integral_prod_left
  have hloc_ae : ∀ᵐ t ∂volume.restrict (Ioo 0 τ),
      -(∫ x, (⟪youngMomentum (ν (t, x)), spaceTimeDt T U t x⟫ +
          youngPairing (ν (t, x)) (fun z ↦
            stateDensity z * ⟪torusConvDeriv (U t) x (stateVel z), stateVel z⟫) +
          youngPairing (ν (t, x)) (fun z ↦ pressure γ (stateDensity z)) * torusDiv (U t) x)) +
        (∫ x, (youngDensity (ν (t, x)) * spaceTimeDt T ψK t x +
          ⟪youngMomentum (ν (t, x)), torusGrad (ψK t) x⟫)) -
        (∫ x, (youngDensity (ν (t, x)) * spaceTimeDt T ψP t x +
          ⟪youngMomentum (ν (t, x)), torusGrad (ψP t) x⟫)) +
        (∫ x, (pressure γ (r t x) - r t x * pressureDeriv γ (r t x)) * torusDiv (U t) x) =
      (∫ x, youngPairing (ν (t, x)) (fun z ↦ stateDensity z *
          ⟪torusConvDeriv (U t) x (stateVel z - U t x), U t x - stateVel z⟫)) -
        (∫ x, youngPairing (ν (t, x)) (fun z ↦ relativePressure γ (stateDensity z) (r t x)) *
          torusDiv (U t) x) +
        (∫ x, youngPairing (ν (t, x)) (fun z ↦ (stateDensity z - r t x) *
          ⟪U t x - stateVel z, alignmentForcePV lam (r t) (U t) x⟫)) +
        (1 / 2 : ℝ) * ∫ p : PeriodicTorus d × PeriodicTorus d,
          youngPairing (binaryTensorYoungMeasure ν (t, p)) (fun w ↦
            r t p.1 * r t p.2 * ⟪U t p.1 - U t p.2,
              (stateVel w.1 - stateVel w.2) - (U t p.1 - U t p.2)⟫) *
            periodicFracKernel lam (p.1 - p.2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_Ioo_of_le hτ.2.le hbdd_E,
      ae_Ioo_of_le hτ.2.le hbdd_v, ae_Ioo_of_le hτ.2.le h_dtU.1, ae_Ioo_of_le hτ.2.le h_gK.1,
      ae_Ioo_of_le hτ.2.le h_gP.1, hs_cd, hs_pdiv, hs_dtK, hs_dtP,
      hs_I1, hs_I2, hs_I3, hs_rA, hs_rr] with
      t ht ⟨htE_z, _, _⟩ ⟨htV_z, htV_x, _⟩ ⟨hdtU_x, _⟩ ⟨hgK_x, _⟩ ⟨hgP_x, _⟩
      hcd_x hpdiv_x hdtK_x hdtP_x hI1_x hI2_x hI3_x hrA_x hrr_p
    have htT : t ∈ Ioo 0 T := ⟨ht.1, ht.2.trans hτ.2⟩
    have ht_cc : t ∈ Icc 0 T := Ioo_subset_Icc_self htT
    have hpr_x : Integrable (fun x : PeriodicTorus d ↦
        (pressure γ (r t x) - r t x * pressureDeriv γ (r t x)) * torusDiv (U t) x) volume :=
      (((hsmooth.r_c1.isC1Torus ht_cc).continuous |>
        (continuous_pressure (by linarith : 0 ≤ γ)).comp).sub
        ((hsmooth.r_c1.isC1Torus ht_cc).continuous.mul
          ((continuous_pressureDeriv hγ1.le).comp
            (hsmooth.r_c1.isC1Torus ht_cc).continuous)) |>.mul
        (hsmooth.U_c1.continuousOn_torusDiv.comp_continuous
          (continuous_const.prodMk continuous_id) fun _ ↦ ⟨ht_cc, mem_univ _⟩)
        ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    set haL := integrable_neg_fn (integrable_add_fn (integrable_add_fn hdtU_x hcd_x) hpdiv_x)
    set haK := integrable_add_fn hdtK_x hgK_x
    set haP := integrable_add_fn hdtP_x hgP_x
    rw [← pv_symmetrization_slice hlam hsol.young_ν hsmooth ht_cc htV_z htV_x hrr_p]
    rw [integral_neg_fn, integral_add_fn haL haK,
      integral_sub_fn (integrable_add_fn haL haK) haP,
      integral_add_fn (integrable_sub_fn (integrable_add_fn haL haK) haP) hpr_x,
      integral_sub_fn hI1_x hI2_x, integral_add_fn (integrable_sub_fn hI1_x hI2_x) hI3_x,
      integral_add_fn (integrable_add_fn (integrable_sub_fn hI1_x hI2_x) hI3_x) hrA_x]
    refine integral_congr_ae (htE_z.mp (htV_z.mono fun x hxV hxE ↦ ?_))
    dsimp only
    have := hsol.young_ν.isProbabilityMeasure (t, x)
    obtain ⟨_, hs_int, hsv_int, _⟩ := integrable_state_moments_of_energy hγ hxE
    obtain ⟨hvel_int, _⟩ := integrable_stateVel_of_sq hxV
    have hip_int : Integrable (fun z : StateSpace d ↦ pressure γ (stateDensity z)) (ν (t, x)) := by
      refine hxE.mono' ((continuous_pressure (by linarith)).comp
        (continuous_stateDensity d)).aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
      have hs := stateDensity_nonneg z
      rw [Real.norm_of_nonneg (pressure_nonneg γ _), pressure_of_nonneg hs]
      exact le_add_of_nonneg_right (mul_nonneg hs (sq_nonneg _))
    have hicd_int : Integrable (fun z : StateSpace d ↦
        stateDensity z * ⟪torusConvDeriv (U t) x (stateVel z), stateVel z⟫) (ν (t, x)) := by
      refine (hxE.const_mul (torusC1Norm (U t))).mono'
        ((continuous_stateDensity d).mul (Continuous.inner (𝕜 := ℝ)
          (continuous_torusConvDeriv_state (U t) x stateVel (continuous_stateVel d))
          (continuous_stateVel d))).aestronglyMeasurable
        (Eventually.of_forall fun z ↦ ?_)
      have hs := stateDensity_nonneg z
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hs]
      have h1 := (abs_real_inner_le_norm (torusConvDeriv (U t) x (stateVel z)) (stateVel z)).trans
        (mul_le_mul_of_nonneg_right
          (norm_torusConvDeriv_le (hsmooth.U_c1.isC1Torus ht_cc) x (stateVel z))
          (norm_nonneg (stateVel z)))
      calc stateDensity z * |⟪torusConvDeriv (U t) x (stateVel z), stateVel z⟫|
          ≤ torusC1Norm (U t) * (stateDensity z * ‖stateVel z‖ ^ 2) :=
            (mul_le_mul_of_nonneg_left h1 hs).trans_eq (by ring)
        _ ≤ torusC1Norm (U t) * (stateDensity z ^ γ + stateDensity z * ‖stateVel z‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.rpow_nonneg hs γ))
              (torusC1Norm_nonneg (hsmooth.U_c1.isC1Torus ht_cc))
    have hi_dtU_z : Integrable
        (fun z : StateSpace d ↦ ⟪stateDensity z • stateVel z, spaceTimeDt T U t x⟫) (ν (t, x)) :=
      ((innerSL ℝ (spaceTimeDt T U t x)).integrable_comp hsv_int).congr
        (Eventually.of_forall fun z ↦ by simp only [innerSL_apply_apply, real_inner_comm])
    have hi_gK_z : Integrable
        (fun z : StateSpace d ↦ ⟪stateDensity z • stateVel z, torusGrad (ψK t) x⟫) (ν (t, x)) :=
      ((innerSL ℝ (torusGrad (ψK t) x)).integrable_comp hsv_int).congr
        (Eventually.of_forall fun z ↦ by simp only [innerSL_apply_apply, real_inner_comm])
    have hi_gP_z : Integrable
        (fun z : StateSpace d ↦ ⟪stateDensity z • stateVel z, torusGrad (ψP t) x⟫) (ν (t, x)) :=
      ((innerSL ℝ (torusGrad (ψP t) x)).integrable_comp hsv_int).congr
        (Eventually.of_forall fun z ↦ by simp only [innerSL_apply_apply, real_inner_comm])
    have hi_I1_z := integrable_convDeriv_diff_slice hγ1.le hxE hxV
      (hsmooth.U_c1.isC1Torus ht_cc) x
    have hi_I2_z : Integrable (fun z : StateSpace d ↦
        relativePressure γ (stateDensity z) (r t x) * torusDiv (U t) x) (ν (t, x)) :=
      ((hip_int.sub ((hs_int.sub (integrable_const (r t x))).const_mul
        (pressureDeriv γ (r t x)))).sub (integrable_const (pressure γ (r t x)))).mul_const
        (torusDiv (U t) x) |>.congr
        (Eventually.of_forall fun z ↦ by simp [relativePressure_def])
    have hi_rA_z : Integrable (fun z : StateSpace d ↦
        r t x * ⟪U t x - stateVel z, alignmentForcePV lam (r t) (U t) x⟫) (ν (t, x)) :=
      (((innerSL ℝ (alignmentForcePV lam (r t) (U t) x)).integrable_comp
        ((integrable_const (U t x)).sub hvel_int)).const_mul (r t x)).congr
        (Eventually.of_forall fun z ↦ by
          simp only [Pi.sub_apply, innerSL_apply_apply, real_inner_comm])
    have hi_sA_z : Integrable (fun z : StateSpace d ↦
        stateDensity z * ⟪U t x - stateVel z, alignmentForcePV lam (r t) (U t) x⟫) (ν (t, x)) := by
      have h1 := hs_int.mul_const ⟪U t x, alignmentForcePV lam (r t) (U t) x⟫
      have h2 : Integrable
          (fun z : StateSpace d ↦ ⟪stateDensity z • stateVel z, alignmentForcePV lam (r t) (U t) x⟫)
          (ν (t, x)) :=
        ((innerSL ℝ (alignmentForcePV lam (r t) (U t) x)).integrable_comp hsv_int).congr
          (Eventually.of_forall fun z ↦ by simp only [innerSL_apply_apply, real_inner_comm])
      exact (h1.sub h2).congr (Eventually.of_forall fun z ↦ by
        simp only [Pi.sub_apply, inner_sub_left, real_inner_smul_left]; ring)
    have hi_I3_z : Integrable (fun z : StateSpace d ↦ (stateDensity z - r t x) *
        ⟪U t x - stateVel z, alignmentForcePV lam (r t) (U t) x⟫) (ν (t, x)) :=
      (hi_sA_z.sub hi_rA_z).congr (Eventually.of_forall fun z ↦ by
        dsimp only [Pi.sub_apply]; ring)
    simp only [youngDensity_def, youngMomentum_def, inner_youngVecPairing hsv_int,
      ← youngPairing_mul_const]
    have hconst_p : (pressure γ (r t x) - r t x * pressureDeriv γ (r t x)) * torusDiv (U t) x =
        youngPairing (ν (t, x)) (fun _ ↦
          (pressure γ (r t x) - r t x * pressureDeriv γ (r t x)) * torusDiv (U t) x) :=
      (youngPairing_const (ν (t, x)) _).symm
    have hcomb_lhs :
        -(youngPairing (ν (t, x)) (fun z ↦ ⟪stateDensity z • stateVel z, spaceTimeDt T U t x⟫) +
            youngPairing (ν (t, x)) (fun z ↦
              stateDensity z * ⟪torusConvDeriv (U t) x (stateVel z), stateVel z⟫) +
            youngPairing (ν (t, x)) (fun z ↦ pressure γ (stateDensity z) * torusDiv (U t) x)) +
          (youngPairing (ν (t, x)) (fun z ↦ stateDensity z * spaceTimeDt T ψK t x) +
            youngPairing (ν (t, x)) (fun z ↦ ⟪stateDensity z • stateVel z, torusGrad (ψK t) x⟫)) -
          (youngPairing (ν (t, x)) (fun z ↦ stateDensity z * spaceTimeDt T ψP t x) +
            youngPairing (ν (t, x)) (fun z ↦ ⟪stateDensity z • stateVel z, torusGrad (ψP t) x⟫)) +
          youngPairing (ν (t, x)) (fun _ ↦
            (pressure γ (r t x) - r t x * pressureDeriv γ (r t x)) * torusDiv (U t) x) =
        youngPairing (ν (t, x)) (fun z ↦
          -(⟪stateDensity z • stateVel z, spaceTimeDt T U t x⟫ +
              stateDensity z * ⟪torusConvDeriv (U t) x (stateVel z), stateVel z⟫ +
              pressure γ (stateDensity z) * torusDiv (U t) x) +
            (stateDensity z * spaceTimeDt T ψK t x +
              ⟪stateDensity z • stateVel z, torusGrad (ψK t) x⟫) -
            (stateDensity z * spaceTimeDt T ψP t x +
              ⟪stateDensity z • stateVel z, torusGrad (ψP t) x⟫) +
            (pressure γ (r t x) - r t x * pressureDeriv γ (r t x)) * torusDiv (U t) x) := by
      simp only [youngPairing_apply]
      have hhip : Integrable (fun z ↦ pressure γ (stateDensity z) * torusDiv (U t) x) (ν (t, x)) :=
        hip_int.mul_const (torusDiv (U t) x)
      have hhk0 : Integrable (fun z ↦ stateDensity z * spaceTimeDt T ψK t x) (ν (t, x)) :=
        hs_int.mul_const (spaceTimeDt T ψK t x)
      have hhp0 : Integrable (fun z ↦ stateDensity z * spaceTimeDt T ψP t x) (ν (t, x)) :=
        hs_int.mul_const (spaceTimeDt T ψP t x)
      have hm1 := integrable_add_fn hi_dtU_z hicd_int
      have hm2 := integrable_add_fn hm1 hhip
      have hk1 := integrable_add_fn hhk0 hi_gK_z
      have hp1 := integrable_add_fn hhp0 hi_gP_z
      have hs1 := integrable_add_fn (integrable_neg_fn hm2) hk1
      have hs2 := integrable_sub_fn hs1 hp1
      rw [integral_add_fn hi_dtU_z hicd_int, integral_add_fn hm1 hhip, integral_neg_fn,
        integral_add_fn hhk0 hi_gK_z, integral_add_fn hhp0 hi_gP_z,
        integral_add_fn (integrable_neg_fn hm2) hk1,
        integral_sub_fn hs1 hp1, integral_add_fn hs2 (integrable_const _)]
    have hcomb_rhs :
        youngPairing (ν (t, x)) (fun z ↦ stateDensity z *
            ⟪torusConvDeriv (U t) x (stateVel z - U t x), U t x - stateVel z⟫) -
          youngPairing (ν (t, x)) (fun z ↦
            relativePressure γ (stateDensity z) (r t x) * torusDiv (U t) x) +
          youngPairing (ν (t, x)) (fun z ↦ (stateDensity z - r t x) *
            ⟪U t x - stateVel z, alignmentForcePV lam (r t) (U t) x⟫) +
          youngPairing (ν (t, x)) (fun z ↦
            r t x * ⟪U t x - stateVel z, alignmentForcePV lam (r t) (U t) x⟫) =
        youngPairing (ν (t, x)) (fun z ↦
          stateDensity z * ⟪torusConvDeriv (U t) x (stateVel z - U t x), U t x - stateVel z⟫ -
            relativePressure γ (stateDensity z) (r t x) * torusDiv (U t) x +
            (stateDensity z - r t x) * ⟪U t x - stateVel z, alignmentForcePV lam (r t) (U t) x⟫ +
            r t x * ⟪U t x - stateVel z, alignmentForcePV lam (r t) (U t) x⟫) := by
      simp only [youngPairing_apply]
      have hr1 : Integrable (fun z ↦ stateDensity z *
          ⟪torusConvDeriv (U t) x (stateVel z - U t x), U t x - stateVel z⟫ -
          relativePressure γ (stateDensity z) (r t x) * torusDiv (U t) x) (ν (t, x)) :=
        hi_I1_z.sub hi_I2_z
      have hr2 : Integrable (fun z ↦ (stateDensity z *
          ⟪torusConvDeriv (U t) x (stateVel z - U t x), U t x - stateVel z⟫ -
          relativePressure γ (stateDensity z) (r t x) * torusDiv (U t) x) +
          (stateDensity z - r t x) *
            ⟪U t x - stateVel z, alignmentForcePV lam (r t) (U t) x⟫) (ν (t, x)) :=
        hr1.add hi_I3_z
      rw [integral_add hr2 hi_rA_z, integral_add hr1 hi_I3_z, integral_sub hi_I1_z hi_I2_z]
    rw [hconst_p, hcomb_lhs, hcomb_rhs]
    congr 1; funext z
    exact pointwise_local_relEnergy_algebra hγ1 hsmooth htT x z
  have hnonloc_ae : ∀ᵐ t ∂volume.restrict (Ioo 0 τ),
      -(1 / 2 : ℝ) * (∫ p : PeriodicTorus d × PeriodicTorus d,
          youngPairing (binaryTensorYoungMeasure ν (t, p)) (fun w ↦
            stateDensity w.1 * stateDensity w.2 * ‖stateVel w.1 - stateVel w.2‖ ^ 2) *
            periodicFracKernel lam (p.1 - p.2)) +
        (1 / 2 : ℝ) * (∫ p : PeriodicTorus d × PeriodicTorus d,
          youngPairing (binaryTensorYoungMeasure ν (t, p)) (fun w ↦
            stateDensity w.1 * stateDensity w.2 *
              ⟪stateVel w.1 - stateVel w.2, U t p.1 - U t p.2⟫) *
            periodicFracKernel lam (p.1 - p.2)) +
        (1 / 2 : ℝ) * (∫ p : PeriodicTorus d × PeriodicTorus d,
          youngPairing (binaryTensorYoungMeasure ν (t, p)) (fun w ↦
            r t p.1 * r t p.2 * ⟪U t p.1 - U t p.2,
              (stateVel w.1 - stateVel w.2) - (U t p.1 - U t p.2)⟫) *
            periodicFracKernel lam (p.1 - p.2)) =
      -(1 / 2 : ℝ) * (∫ p : PeriodicTorus d × PeriodicTorus d,
          youngPairing (binaryTensorYoungMeasure ν (t, p)) (fun w ↦
            stateDensity w.1 * stateDensity w.2 *
              ‖(stateVel w.1 - stateVel w.2) - (U t p.1 - U t p.2)‖ ^ 2) *
            periodicFracKernel lam (p.1 - p.2)) -
        (1 / 2 : ℝ) * (∫ p : PeriodicTorus d × PeriodicTorus d,
          youngPairing (binaryTensorYoungMeasure ν (t, p)) (fun w ↦
            (stateDensity w.1 * stateDensity w.2 - r t p.1 * r t p.2) *
              ⟪U t p.1 - U t p.2,
                (stateVel w.1 - stateVel w.2) - (U t p.1 - U t p.2)⟫) *
            periodicFracKernel lam (p.1 - p.2)) := by
    filter_upwards [ae_Ioo_of_le hτ.2.le hbdd_E, ae_Ioo_of_le hτ.2.le hbdd_v,
      hs_ediss, hs_mker, hs_rr, hs_ND, hs_I4] with
      t ⟨htE_z, _, _⟩ ⟨htV_z, _, _⟩ hed hm hr_p hnd hi4
    simp_rw [integral_const_mul_fn]
    rw [integral_add_fn (integrable_const_mul_fn _ hed) (integrable_const_mul_fn _ hm),
      integral_add_fn
        (integrable_add_fn (integrable_const_mul_fn _ hed) (integrable_const_mul_fn _ hm))
        (integrable_const_mul_fn _ hr_p),
      integral_sub_fn (integrable_const_mul_fn _ hnd) (integrable_const_mul_fn _ hi4)]
    refine integral_congr_ae <| (Measure.quasiMeasurePreserving_fst.ae htE_z).mp <|
      (Measure.quasiMeasurePreserving_snd.ae htE_z).mp <|
      (Measure.quasiMeasurePreserving_fst.ae htV_z).mp <|
      (Measure.quasiMeasurePreserving_snd.ae htV_z).mono fun p hpV2 hpV1 hpE2 hpE1 ↦ ?_
    dsimp only
    have := hsol.young_ν.isProbabilityMeasure (t, p.1)
    have := hsol.young_ν.isProbabilityMeasure (t, p.2)
    have : IsProbabilityMeasure (binaryTensorYoungMeasure ν (t, p)) := by
      rw [binaryTensorYoungMeasure_def]
      exact (hsol.young_ν.fiberBinaryTensorMeasure).isProbabilityMeasure (t, p)
    obtain ⟨hss, hdv, _⟩ := integrable_binaryTensor_moments hγ hpE1 hpE2 hpV1 hpV2
    obtain ⟨hv1, _⟩ := integrable_stateVel_of_sq hpV1
    obtain ⟨hv2, _⟩ := integrable_stateVel_of_sq hpV2
    set dU := U t p.1 - U t p.2
    have hss' : Integrable (fun w : StateSpace d × StateSpace d ↦
        stateDensity w.1 * stateDensity w.2) (binaryTensorYoungMeasure ν (t, p)) := by
      rw [binaryTensorYoungMeasure_apply]; exact hss
    have hdv' : Integrable (fun w : StateSpace d × StateSpace d ↦
        stateDensity w.1 * stateDensity w.2 * ‖stateVel w.1 - stateVel w.2‖ ^ 2)
        (binaryTensorYoungMeasure ν (t, p)) := by
      rw [binaryTensorYoungMeasure_apply]; exact hdv
    have hm_w : Integrable (fun w : StateSpace d × StateSpace d ↦
        stateDensity w.1 * stateDensity w.2 * ⟪stateVel w.1 - stateVel w.2, dU⟫)
        (binaryTensorYoungMeasure ν (t, p)) := by
      refine (hdv'.add (hss'.mul_const (‖dU‖ ^ 2))).mono'
        ((((continuous_stateDensity d).comp continuous_fst).mul
          ((continuous_stateDensity d).comp continuous_snd)).mul
          (Continuous.inner (𝕜 := ℝ) (((continuous_stateVel d).comp continuous_fst).sub
            ((continuous_stateVel d).comp continuous_snd)) continuous_const)).aestronglyMeasurable
        (Eventually.of_forall fun w ↦ ?_)
      have hs := mul_nonneg (stateDensity_nonneg w.1) (stateDensity_nonneg w.2)
      rw [Pi.add_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg hs]
      have h1 := abs_real_inner_le_norm (stateVel w.1 - stateVel w.2) dU
      nlinarith [sq_nonneg (‖stateVel w.1 - stateVel w.2‖ - ‖dU‖)]
    have hrr_w : Integrable (fun w : StateSpace d × StateSpace d ↦
        r t p.1 * r t p.2 * ⟪dU, (stateVel w.1 - stateVel w.2) - dU⟫)
        (binaryTensorYoungMeasure ν (t, p)) := by
      have hi1 : Integrable (fun w : StateSpace d × StateSpace d ↦ ⟪dU, stateVel w.1⟫)
          (binaryTensorYoungMeasure ν (t, p)) := by
        rw [binaryTensorYoungMeasure_apply]
        exact (((innerSL ℝ dU).integrable_comp hv1).congr (Eventually.of_forall fun _ ↦ rfl)
          ).comp_fst (ν := ν (t, p.2))
      have hi2 : Integrable (fun w : StateSpace d × StateSpace d ↦ ⟪dU, stateVel w.2⟫)
          (binaryTensorYoungMeasure ν (t, p)) := by
        rw [binaryTensorYoungMeasure_apply]
        exact (((innerSL ℝ dU).integrable_comp hv2).congr (Eventually.of_forall fun _ ↦ rfl)
          ).comp_snd (μ := ν (t, p.1))
      exact (((hi1.sub hi2).sub (integrable_const ⟪dU, dU⟫)).const_mul (r t p.1 * r t p.2)).congr
        (Eventually.of_forall fun w ↦ by simp [inner_sub_right])
    have hnd_w : Integrable (fun w : StateSpace d × StateSpace d ↦
        stateDensity w.1 * stateDensity w.2 * ‖(stateVel w.1 - stateVel w.2) - dU‖ ^ 2)
        (binaryTensorYoungMeasure ν (t, p)) :=
      ((hdv'.sub (hm_w.const_mul 2)).add (hss'.mul_const (‖dU‖ ^ 2))).congr
        (Eventually.of_forall fun w ↦ by
          dsimp only [Pi.add_apply, Pi.sub_apply]
          rw [norm_sub_sq_real (stateVel w.1 - stateVel w.2) dU]; ring)
    have hi4_w : Integrable (fun w : StateSpace d × StateSpace d ↦
        (stateDensity w.1 * stateDensity w.2 - r t p.1 * r t p.2) *
          ⟪dU, (stateVel w.1 - stateVel w.2) - dU⟫)
        (binaryTensorYoungMeasure ν (t, p)) := by
      have hss_in : Integrable (fun w : StateSpace d × StateSpace d ↦
          stateDensity w.1 * stateDensity w.2 * ⟪dU, (stateVel w.1 - stateVel w.2) - dU⟫)
          (binaryTensorYoungMeasure ν (t, p)) :=
        (hm_w.sub (hss'.mul_const ⟪dU, dU⟫)).congr (Eventually.of_forall fun w ↦ by
          dsimp only [Pi.sub_apply]
          rw [inner_sub_right dU (stateVel w.1 - stateVel w.2) dU,
            real_inner_comm (stateVel w.1 - stateVel w.2) dU]; ring)
      exact (hss_in.sub hrr_w).congr (Eventually.of_forall fun w ↦ by
        dsimp only [Pi.sub_apply]; ring)
    have hpull : (-(1 / 2 : ℝ) * (youngPairing (binaryTensorYoungMeasure ν (t, p)) fun w ↦
            stateDensity w.1 * stateDensity w.2 * ‖stateVel w.1 - stateVel w.2‖ ^ 2) +
          (1 / 2 : ℝ) * (youngPairing (binaryTensorYoungMeasure ν (t, p)) fun w ↦
            stateDensity w.1 * stateDensity w.2 * ⟪stateVel w.1 - stateVel w.2, dU⟫) +
          (1 / 2 : ℝ) * (youngPairing (binaryTensorYoungMeasure ν (t, p)) fun w ↦
            r t p.1 * r t p.2 * ⟪dU, (stateVel w.1 - stateVel w.2) - dU⟫)) =
        (-(1 / 2 : ℝ) * (youngPairing (binaryTensorYoungMeasure ν (t, p)) fun w ↦
            stateDensity w.1 * stateDensity w.2 * ‖(stateVel w.1 - stateVel w.2) - dU‖ ^ 2) -
          (1 / 2 : ℝ) * (youngPairing (binaryTensorYoungMeasure ν (t, p)) fun w ↦
            (stateDensity w.1 * stateDensity w.2 - r t p.1 * r t p.2) *
              ⟪dU, (stateVel w.1 - stateVel w.2) - dU⟫)) := by
      simp only [youngPairing_apply, ← integral_const_mul]
      rw [integral_add_fn (integrable_const_mul_fn _ hdv') (integrable_const_mul_fn _ hm_w),
        integral_add_fn
          (integrable_add_fn (integrable_const_mul_fn _ hdv') (integrable_const_mul_fn _ hm_w))
          (integrable_const_mul_fn _ hrr_w),
        integral_sub_fn (integrable_const_mul_fn _ hnd_w) (integrable_const_mul_fn _ hi4_w)]
      congr 1; funext w
      exact pointwise_nonlocal_relEnergy_algebra (stateDensity w.1) (stateDensity w.2)
        (r t p.1) (r t p.2) (stateVel w.1 - stateVel w.2) dU
    calc -(1 / 2 : ℝ) * ((youngPairing (binaryTensorYoungMeasure ν (t, p)) fun w ↦
            stateDensity w.1 * stateDensity w.2 * ‖stateVel w.1 - stateVel w.2‖ ^ 2) *
            periodicFracKernel lam (p.1 - p.2)) +
          (1 / 2 : ℝ) * ((youngPairing (binaryTensorYoungMeasure ν (t, p)) fun w ↦
            stateDensity w.1 * stateDensity w.2 * ⟪stateVel w.1 - stateVel w.2, dU⟫) *
            periodicFracKernel lam (p.1 - p.2)) +
          (1 / 2 : ℝ) * ((youngPairing (binaryTensorYoungMeasure ν (t, p)) fun w ↦
            r t p.1 * r t p.2 * ⟪dU, (stateVel w.1 - stateVel w.2) - dU⟫) *
            periodicFracKernel lam (p.1 - p.2))
        = (-(1 / 2 : ℝ) * (youngPairing (binaryTensorYoungMeasure ν (t, p)) fun w ↦
              stateDensity w.1 * stateDensity w.2 * ‖stateVel w.1 - stateVel w.2‖ ^ 2) +
            (1 / 2 : ℝ) * (youngPairing (binaryTensorYoungMeasure ν (t, p)) fun w ↦
              stateDensity w.1 * stateDensity w.2 * ⟪stateVel w.1 - stateVel w.2, dU⟫) +
            (1 / 2 : ℝ) * (youngPairing (binaryTensorYoungMeasure ν (t, p)) fun w ↦
              r t p.1 * r t p.2 * ⟪dU, (stateVel w.1 - stateVel w.2) - dU⟫)) *
            periodicFracKernel lam (p.1 - p.2) := by ring
      _ = (-(1 / 2 : ℝ) * (youngPairing (binaryTensorYoungMeasure ν (t, p)) fun w ↦
              stateDensity w.1 * stateDensity w.2 * ‖(stateVel w.1 - stateVel w.2) - dU‖ ^ 2) -
            (1 / 2 : ℝ) * (youngPairing (binaryTensorYoungMeasure ν (t, p)) fun w ↦
              (stateDensity w.1 * stateDensity w.2 - r t p.1 * r t p.2) *
                ⟪dU, (stateVel w.1 - stateVel w.2) - dU⟫)) *
            periodicFracKernel lam (p.1 - p.2) := by rw [hpull]
      _ = _ := by ring
  have hdef_le : (-∫ t in Ioo 0 τ, momentumDefectPairing (rM t) (U t)) +
      (∫ t in Ioo 0 τ, continuityDefectPairing (rC t) (ψK t)) -
      (∫ t in Ioo 0 τ, continuityDefectPairing (rC t) (ψP t)) ≤
      C_def * ∫ t in Ioo 0 τ, (χ t + ξ t) * D t := by
    have hm_i := hdefM_int.mono_set (Ioo_subset_Ioo_right hτ.2.le)
    have hk_i := hdefK_int.mono_set (Ioo_subset_Ioo_right hτ.2.le)
    have hp_i := hdefP_int.mono_set (Ioo_subset_Ioo_right hτ.2.le)
    have hd_i := integrable_const_mul_fn C_def (hD_prod_int.mono_set (Ioo_subset_Ioo_right hτ.2.le))
    rw [integral_neg_fn, integral_add_fn (integrable_neg_fn hm_i) hk_i,
      integral_sub_fn (integrable_add_fn (integrable_neg_fn hm_i) hk_i) hp_i,
      integral_const_mul_fn]
    refine integral_mono_ae
      (integrable_sub_fn (integrable_add_fn (integrable_neg_fn hm_i) hk_i) hp_i) hd_i ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_Ioo_of_le hτ.2.le hχ_nn,
      ae_Ioo_of_le hτ.2.le hξ_nn, ae_Ioo_of_le hτ.2.le hsol.D_nonneg,
      ae_Ioo_of_le hτ.2.le hdefM_bd, ae_Ioo_of_le hτ.2.le hdefK_bd,
      ae_Ioo_of_le hτ.2.le hdefP_bd] with t ht hχ0 hξ0 hD0 hm_b hk_b hp_b
    have ht_cc : t ∈ Icc 0 T := ⟨ht.1.le, ht.2.le.trans hτ.2.le⟩
    have h1 : -momentumDefectPairing (rM t) (U t) ≤ C_def * (ξ t * D t) := by
      calc -momentumDefectPairing (rM t) (U t)
          ≤ |momentumDefectPairing (rM t) (U t)| := neg_le_abs _
        _ ≤ ξ t * D t * MU := hm_b.trans
            (mul_le_mul_of_nonneg_left (hMU t ht_cc) (mul_nonneg hξ0 hD0))
        _ ≤ ξ t * D t * C_def := mul_le_mul_of_nonneg_left (le_max_left _ _) (mul_nonneg hξ0 hD0)
        _ = C_def * (ξ t * D t) := by ring
    have h2 : continuityDefectPairing (rC t) (ψK t) - continuityDefectPairing (rC t) (ψP t) ≤
        C_def * (χ t * D t) := by
      calc continuityDefectPairing (rC t) (ψK t) - continuityDefectPairing (rC t) (ψP t)
          ≤ |continuityDefectPairing (rC t) (ψK t)| + |continuityDefectPairing (rC t) (ψP t)| := by
            linarith [le_abs_self (continuityDefectPairing (rC t) (ψK t)),
              neg_le_abs (continuityDefectPairing (rC t) (ψP t))]
        _ ≤ χ t * D t * MK + χ t * D t * MP := add_le_add
            (hk_b.trans (mul_le_mul_of_nonneg_left (hMK t ht_cc) (mul_nonneg hχ0 hD0)))
            (hp_b.trans (mul_le_mul_of_nonneg_left (hMP t ht_cc) (mul_nonneg hχ0 hD0)))
        _ = χ t * D t * (MK + MP) := by ring
        _ ≤ χ t * D t * C_def := mul_le_mul_of_nonneg_left (le_max_right _ _) (mul_nonneg hχ0 hD0)
        _ = C_def * (χ t * D t) := by ring
    linarith
  have hloc_int_eq :
      -(∫ t in Ioo 0 τ, ∫ x, (⟪youngMomentum (ν (t, x)), spaceTimeDt T U t x⟫ +
          youngPairing (ν (t, x)) (fun z ↦
            stateDensity z * ⟪torusConvDeriv (U t) x (stateVel z), stateVel z⟫) +
          youngPairing (ν (t, x)) (fun z ↦ pressure γ (stateDensity z)) * torusDiv (U t) x)) +
        (∫ t in Ioo 0 τ, ∫ x, (youngDensity (ν (t, x)) * spaceTimeDt T ψK t x +
          ⟪youngMomentum (ν (t, x)), torusGrad (ψK t) x⟫)) -
        (∫ t in Ioo 0 τ, ∫ x, (youngDensity (ν (t, x)) * spaceTimeDt T ψP t x +
          ⟪youngMomentum (ν (t, x)), torusGrad (ψP t) x⟫)) +
        (∫ t in Ioo 0 τ, ∫ x,
          (pressure γ (r t x) - r t x * pressureDeriv γ (r t x)) * torusDiv (U t) x) =
      reTermI1 ν U τ + reTermI2 γ ν r U τ + reTermI3 lam ν r U τ +
        (1 / 2 : ℝ) * ∫ t in Ioo 0 τ, ∫ p : PeriodicTorus d × PeriodicTorus d,
          youngPairing (binaryTensorYoungMeasure ν (t, p)) (fun w ↦
            r t p.1 * r t p.2 * ⟪U t p.1 - U t p.2,
              (stateVel w.1 - stateVel w.2) - (U t p.1 - U t p.2)⟫) *
            periodicFracKernel lam (p.1 - p.2) := by
    have hiM : Integrable (fun t ↦ ∫ x, (⟪youngMomentum (ν (t, x)), spaceTimeDt T U t x⟫ +
        youngPairing (ν (t, x)) (fun z ↦
          stateDensity z * ⟪torusConvDeriv (U t) x (stateVel z), stateVel z⟫) +
        youngPairing (ν (t, x)) (fun z ↦ pressure γ (stateDensity z)) * torusDiv (U t) x))
        (volume.restrict (Ioo 0 τ)) := by
      refine ((hi_dtU.add hi_cd).add hi_pdiv).congr ?_
      filter_upwards [ae_Ioo_of_le hτ.2.le h_dtU.1, hs_cd, hs_pdiv] with t ⟨h1, _⟩ h2 h3
      dsimp only [Pi.add_apply]
      rw [integral_add_fn h1 h2, integral_add_fn (integrable_add_fn h1 h2) h3]
    have hiK : Integrable (fun t ↦ ∫ x, (youngDensity (ν (t, x)) * spaceTimeDt T ψK t x +
        ⟪youngMomentum (ν (t, x)), torusGrad (ψK t) x⟫)) (volume.restrict (Ioo 0 τ)) := by
      refine (hi_dtK.add hi_gK).congr ?_
      filter_upwards [hs_dtK, ae_Ioo_of_le hτ.2.le h_gK.1] with t h1 ⟨h2, _⟩
      exact (integral_add h1 h2).symm
    have hiP : Integrable (fun t ↦ ∫ x, (youngDensity (ν (t, x)) * spaceTimeDt T ψP t x +
        ⟪youngMomentum (ν (t, x)), torusGrad (ψP t) x⟫)) (volume.restrict (Ioo 0 τ)) := by
      refine (hi_dtP.add hi_gP).congr ?_
      filter_upwards [hs_dtP, ae_Ioo_of_le hτ.2.le h_gP.1] with t h1 ⟨h2, _⟩
      exact (integral_add h1 h2).symm
    rw [reTermI1_def, reTermI2_def, reTermI3_def, integral_neg_fn, integral_const_mul_fn,
      integral_add_fn (integrable_neg_fn hiM) hiK,
      integral_sub_fn (integrable_add_fn (integrable_neg_fn hiM) hiK) hiP,
      integral_add_fn (integrable_sub_fn (integrable_add_fn (integrable_neg_fn hiM) hiK) hiP) hi_pr,
      integral_neg_fn (fun t ↦ ∫ x,
        youngPairing (ν (t, x)) (fun z ↦ relativePressure γ (stateDensity z) (r t x)) *
          torusDiv (U t) x),
      integral_add_fn hi_I1 (integrable_neg_fn hi_I2),
      integral_add_fn (integrable_add_fn hi_I1 (integrable_neg_fn hi_I2)) hi_I3,
      integral_add_fn (integrable_add_fn (integrable_add_fn hi_I1 (integrable_neg_fn hi_I2)) hi_I3)
        (integrable_const_mul_fn _ hi_rr)]
    refine integral_congr_ae (hloc_ae.mono fun t ht ↦ ?_)
    dsimp only; linarith
  have hnonloc_int_eq :
      -(1 / 2 : ℝ) * (∫ t in Ioo 0 τ, ∫ p : PeriodicTorus d × PeriodicTorus d,
          youngPairing (binaryTensorYoungMeasure ν (t, p)) (fun w ↦
            stateDensity w.1 * stateDensity w.2 * ‖stateVel w.1 - stateVel w.2‖ ^ 2) *
            periodicFracKernel lam (p.1 - p.2)) +
        (1 / 2 : ℝ) * (∫ t in Ioo 0 τ, ∫ p : PeriodicTorus d × PeriodicTorus d,
          youngPairing (binaryTensorYoungMeasure ν (t, p)) (fun w ↦
            stateDensity w.1 * stateDensity w.2 *
              ⟪stateVel w.1 - stateVel w.2, U t p.1 - U t p.2⟫) *
            periodicFracKernel lam (p.1 - p.2)) +
        (1 / 2 : ℝ) * (∫ t in Ioo 0 τ, ∫ p : PeriodicTorus d × PeriodicTorus d,
          youngPairing (binaryTensorYoungMeasure ν (t, p)) (fun w ↦
            r t p.1 * r t p.2 * ⟪U t p.1 - U t p.2,
              (stateVel w.1 - stateVel w.2) - (U t p.1 - U t p.2)⟫) *
            periodicFracKernel lam (p.1 - p.2)) =
      -(1 / 2 : ℝ) * nonlocalRelDiss lam ν U τ + reTermI4 lam ν r U τ := by
    rw [nonlocalRelDiss_def, reTermI4_def,
      integral_const_mul_fn (-(1 / 2 : ℝ)), integral_const_mul_fn (1 / 2 : ℝ),
      integral_const_mul_fn (1 / 2 : ℝ), integral_const_mul_fn (-(1 / 2 : ℝ)),
      integral_const_mul_fn (-(1 / 2 : ℝ)),
      integral_add_fn (integrable_const_mul_fn _ hi_ediss) (integrable_const_mul_fn _ hi_mker),
      integral_add_fn
        (integrable_add_fn (integrable_const_mul_fn _ hi_ediss) (integrable_const_mul_fn _ hi_mker))
        (integrable_const_mul_fn _ hi_rr),
      integral_add_fn (integrable_const_mul_fn _ hi_ND) (integrable_const_mul_fn _ hi_I4)]
    refine integral_congr_ae (hnonloc_ae.mono fun t ht ↦ ?_)
    dsimp only
    linarith
  dsimp only [ψK, ψP] at hK_eq hP_eq hloc_int_eq
  linarith [hexp_τ, hexp_0, hE_in, hM_eq, hK_eq, hP_eq, hp_ftc, hloc_int_eq, hnonloc_int_eq,
    hdef_le]

/-! ### 2. Step 1 remainder bound (`reTermI1 + reTermI2`) -/

private lemma abs_torusDiv_le_torusC1Norm {d : ℕ}
    {u : PeriodicTorus d → EuclideanSpace ℝ (Fin d)} (hu : IsC1Torus u) (x : PeriodicTorus d) :
    |torusDiv u x| ≤ torusC1Norm u := by
  rw [torusDiv_def]
  calc |∑ i : Fin d, torusPartDeriv i u x i|
      ≤ ∑ i : Fin d, |torusPartDeriv i u x i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin d, ‖torusPartDeriv i u x‖ := Finset.sum_le_sum fun i _ ↦ by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (torusPartDeriv i u x) i
    _ ≤ torusC1Norm u := sum_norm_torusPartDeriv_le_torusC1Norm hu x

/-- **Step 1** (`\eqref{today101}`): Linear relative-energy bound on $I_1(\tau) + I_2(\tau)$. -/
theorem reTermI1_add_reTermI2_le {d : ℕ} {T lam γ : ℝ} (hT : 0 < T) (hγ : 2 ≤ γ)
    {ν₀ : PeriodicTorus d → Measure (StateSpace d)}
    {ν : ℝ × PeriodicTorus d → Measure (StateSpace d)} {D : ℝ → ℝ}
    (hsol : IsDissipativeMeasureValuedSol T lam γ ν₀ ν D)
    {r : ℝ → PeriodicTorus d → ℝ} {U : ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
    (hsmooth : IsSmoothEulerAlignmentSol T lam γ r U) :
    ∃ C₁₂ ≥ 0, ∀ τ ∈ Ioo 0 T,
      reTermI1 ν U τ + reTermI2 γ ν r U τ ≤
        C₁₂ * ∫ t in Ioo 0 τ, relativeEnergy γ (fun x ↦ ν (t, x)) (r t) (U t) := by
  have hγ1 : 1 < γ := by linarith
  obtain ⟨MU, hMU0, hMU⟩ := hsmooth.U_c1.torusC1Norm_bdd hT.le
  set C₁₂ : ℝ := max (2 * MU) ((γ - 1) * MU)
  have hC₁₂ : 0 ≤ C₁₂ := le_max_of_le_left (by positivity)
  have hI1_prod := integrableOn_reTermI1_integrand hT hγ hsol hsmooth
  have hI2_prod := integrableOn_reTermI2_integrand hT hγ hsol hsmooth
  obtain ⟨_, _, hre_slice, hre_int⟩ :=
    relativeEnergy_pairing_integrableOn_and_bdd hT hγ hsol hsmooth
  obtain ⟨_, _, hbdd_E⟩ := hsol.energy_bdd
  obtain ⟨_, _, hbdd_v⟩ := hsol.vel_sq_bdd
  refine ⟨C₁₂, hC₁₂, fun τ hτ ↦ ?_⟩
  obtain ⟨hi_I1, hs_I1⟩ := integrableOn_Ioo_slices hτ hI1_prod
  obtain ⟨hi_I2, hs_I2⟩ := integrableOn_Ioo_slices hτ hI2_prod
  have hi_re : Integrable (fun t ↦ relativeEnergy γ (fun x ↦ ν (t, x)) (r t) (U t))
      (volume.restrict (Ioo 0 τ)) := hre_int.mono_set (Ioo_subset_Ioo_right hτ.2.le)
  rw [reTermI1_def, reTermI2_def, integral_neg_fn,
    integral_add_fn hi_I1 (integrable_neg_fn hi_I2), integral_const_mul_fn]
  refine integral_mono_ae (integrable_add_fn hi_I1 (integrable_neg_fn hi_I2))
    (integrable_const_mul_fn C₁₂ hi_re) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_Ioo_of_le hτ.2.le hre_slice,
    ae_Ioo_of_le hτ.2.le hbdd_E, ae_Ioo_of_le hτ.2.le hbdd_v, hs_I1, hs_I2] with
    t ht ⟨hre_x, _⟩ ⟨htE_z, _, _⟩ ⟨htV_z, _, _⟩ hI1_x hI2_x
  have ht_cc : t ∈ Icc 0 T := ⟨ht.1.le, ht.2.le.trans hτ.2.le⟩
  have hU_c1 := hsmooth.U_c1.isC1Torus ht_cc
  have hMU_t := hMU t ht_cc
  rw [relativeEnergy_def, integral_neg_fn,
    integral_add_fn hI1_x (integrable_neg_fn hI2_x), integral_const_mul_fn]
  refine integral_mono_ae (integrable_add_fn hI1_x (integrable_neg_fn hI2_x))
    (integrable_const_mul_fn C₁₂ hre_x) ?_
  filter_upwards [htE_z, htV_z] with x hxE hxV
  have := hsol.young_ν.isProbabilityMeasure (t, x)
  obtain ⟨_, hs_int, _, hE_int⟩ := integrable_state_moments_of_energy hγ hxE
  have hrx : 0 < r t x := hsmooth.r_pos t ht_cc x
  have hi1_z := integrable_convDeriv_diff_slice hγ1.le hxE hxV hU_c1 x
  have hip_z : Integrable (fun z : StateSpace d ↦
      relativePressure γ (stateDensity z) (r t x) * torusDiv (U t) x) (ν (t, x)) := by
    have hp0 : Integrable (fun z : StateSpace d ↦ pressure γ (stateDensity z)) (ν (t, x)) :=
      hxE.mono' ((continuous_pressure (by linarith)).comp
        (continuous_stateDensity d)).aestronglyMeasurable (Eventually.of_forall fun z ↦ by
          rw [Real.norm_of_nonneg (pressure_nonneg γ _), pressure_of_nonneg (stateDensity_nonneg z)]
          exact le_add_of_nonneg_right (mul_nonneg (stateDensity_nonneg z) (sq_nonneg _)))
    exact (((hp0.sub ((hs_int.sub (integrable_const (r t x))).const_mul
      (pressureDeriv γ (r t x)))).sub (integrable_const (pressure γ (r t x)))).mul_const
      (torusDiv (U t) x)).congr
      (Eventually.of_forall fun z ↦ by simp [relativePressure_def])
  have hre_z := integrable_relativeEnergyIntegrand_slice hγ1 hxE hxV hU_c1 hrx
  rw [← youngPairing_mul_const, youngPairing_apply, youngPairing_apply, youngPairing_apply,
    integral_neg_fn, integral_add_fn hi1_z (integrable_neg_fn hip_z), integral_const_mul_fn]
  refine integral_mono (integrable_add_fn hi1_z (integrable_neg_fn hip_z))
    (integrable_const_mul_fn C₁₂ hre_z) fun z ↦ ?_
  have hs := stateDensity_nonneg z
  have h1 : stateDensity z * ⟪torusConvDeriv (U t) x (stateVel z - U t x), U t x - stateVel z⟫ ≤
      (2 * MU) * ((1 / 2 : ℝ) * stateDensity z * ‖stateVel z - U t x‖ ^ 2) := by
    have hcd := (norm_torusConvDeriv_le hU_c1 x (stateVel z - U t x)).trans
      (mul_le_mul_of_nonneg_right hMU_t (norm_nonneg _))
    have hin : ⟪torusConvDeriv (U t) x (stateVel z - U t x), U t x - stateVel z⟫ ≤
        MU * ‖stateVel z - U t x‖ ^ 2 := by
      calc _ ≤ |⟪torusConvDeriv (U t) x (stateVel z - U t x), U t x - stateVel z⟫| :=
            le_abs_self _
        _ ≤ ‖torusConvDeriv (U t) x (stateVel z - U t x)‖ * ‖stateVel z - U t x‖ := by
            simpa [norm_sub_rev] using
              abs_real_inner_le_norm (torusConvDeriv (U t) x (stateVel z - U t x))
                (U t x - stateVel z)
        _ ≤ MU * ‖stateVel z - U t x‖ ^ 2 :=
            (mul_le_mul_of_nonneg_right hcd (norm_nonneg _)).trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_left hin hs).trans_eq (by ring)
  have h2 : -(relativePressure γ (stateDensity z) (r t x) * torusDiv (U t) x) ≤
      ((γ - 1) * MU) * relativePressurePotential γ (stateDensity z) (r t x) := by
    have hdiv := (abs_torusDiv_le_torusC1Norm hU_c1 x).trans hMU_t
    calc -(relativePressure γ (stateDensity z) (r t x) * torusDiv (U t) x)
        ≤ |relativePressure γ (stateDensity z) (r t x) * torusDiv (U t) x| := neg_le_abs _
      _ = ((γ - 1) * relativePressurePotential γ (stateDensity z) (r t x)) *
            |torusDiv (U t) x| := by
          rw [abs_mul, abs_relativePressure_eq_mul_relativePressurePotential hγ1 hs hrx]
      _ ≤ ((γ - 1) * relativePressurePotential γ (stateDensity z) (r t x)) * MU :=
          mul_le_mul_of_nonneg_left hdiv
            (mul_nonneg (by linarith) (relativePressurePotential_nonneg hγ1 hs hrx))
      _ = _ := by ring
  rw [relativeEnergyIntegrand_def]
  have hk0 : 0 ≤ (1 / 2 : ℝ) * stateDensity z * ‖stateVel z - U t x‖ ^ 2 := by positivity
  have hp0 := relativePressurePotential_nonneg hγ1 hs hrx
  have hm1 : 2 * MU ≤ C₁₂ := le_max_left _ _
  have hm2 : (γ - 1) * MU ≤ C₁₂ := le_max_right _ _
  nlinarith

end Papers.arxiv_2412_09590
