module

public import PaperLib.Analysis.LaplaceTransform.AbateWhitt.DiniFourier
public import PaperLib.Analysis.PDE.ViscousBurgers
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2409_19240.Defs
public import Papers.arxiv_2409_19240.HopfColeAndBVP

import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import PaperLib.NumericalAnalysis.Approximation.ExponentialKernel
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Operational Solution, Cauchy–Schlömilch Kernel Transform, and Green Identity

Formalizes the second half of Section 2 (`(eq17)–(eq28)`, L243–374) of Kwassi Anani and
Mensah Folly-Gbetoula, *"Exact solution to a class of problems for the Burgers' equation on
bounded intervals"* (`arXiv:2409.19240`):

1. **Cauchy–Schlömilch heat-kernel Laplace transform `(eq18)` / `(eq20)–(eq21)`**:
   pointwise transform via `MeasureTheory.integral_Ioi_exp_neg_sq_sub_div_sq`, Fubini
   derivation of `realLaplaceTransform (kernelHeatInit a b l₁ l₂ φ x) p =
   laplaceSourceKernel a b p l₁ l₂ φ x`, its `b = 0` specialization, and the Duhamel
   time-convolution Laplace transform identity for `kernelHeatSource`.
2. **Spatial regularity and ODE of `laplaceSourceKernel` `(eq21)`**:
   split integral representation on `[l₁, l₂]`, `HasDerivAt` / `HasDerivWithinAt` formulas
   yielding `laplaceSourceKernelDeriv`, endpoint relations `R_x(l₁) = (q/a) R(l₁)` and
   `R_x(l₂) = -(q/a) R(l₂)`, and the second-order ODE `-a^2 R''(x) + (b + p) R(x) = H(x)`.
3. **Green-identity derivation, exactness, and time-domain recovery `(eq17)`/`(eq19)`/`(eq28)`**:
   * Forward theorem `isLaplaceTwoPointBVP_implies_operationalSol`: any solution of
     `IsLaplaceTwoPointBVP` satisfies the corrected $4\times 4$ boundary system
     `boundaryMatrix *ᵥ boundaryVec = boundaryRhs`, `(eq17)`, and `(eq28)`.
   * Converse theorem `operationalSol_isLaplaceTwoPointBVP`: any solution of the $4\times 4$
     boundary system induces `operationalSol` solving `IsLaplaceTwoPointBVP` and `(eq28)`.
   * Boundary ratio identities `(eq23)` and corrected `(eq24)` when `b = 0`, `g₁p = g₂p = 0`,
     `β₁ = β₂ = 2 a^2`.
   * Time-domain Burgers recovery `(eq27)` via `eq_of_laplace_eq_of_continuousOn`
     (Lerch's uniqueness theorem).

## Source correspondence

* Equations `(eq17)–(eq28)` (`Anani_Folly_elsarticle-template-num_R1.tex`, L243–374).
-/

noncomputable section

public section

namespace Papers.arxiv_2409_19240

open Filter MeasureTheory Set Topology
open scoped Real

/-! ### 1. Cauchy–Schlömilch heat-kernel Laplace transform `(eq18)`, `(eq20) ↔ (eq21)` -/

section KernelLaplaceTransform

private lemma integral_Ioi_exp_neg_sq_sub_div_sq_scaled {ω μ : ℝ} (hω : 0 < ω) (hμ : 0 ≤ μ) :
    ∫ t in Ioi (0 : ℝ),
      (Real.exp (-ω * t) / Real.sqrt t) * Real.exp (-μ ^ 2 / t) =
      Real.sqrt (Real.pi / ω) * Real.exp (-2 * Real.sqrt ω * μ) := by
  let f : ℝ → ℝ := fun s ↦ s ^ 2 / ω
  have hf_deriv : ∀ s ∈ Ioi (0 : ℝ), HasDerivWithinAt f (2 * s / ω) (Ioi 0) s := by
    intro s _
    have hs : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
    exact ((hs.div_const ω).congr_deriv (by ring)).hasDerivWithinAt
  have hf_inj : InjOn f (Ioi 0) := by
    intro s hs t ht hst
    have hsq : s ^ 2 = t ^ 2 := by
      dsimp [f] at hst
      field_simp [hω.ne'] at hst
      exact hst
    nlinarith [mem_Ioi.mp hs, mem_Ioi.mp ht]
  have hf_img : f '' Ioi 0 = Ioi 0 := by
    ext t
    simp only [mem_image, mem_Ioi, f]
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact div_pos (sq_pos_of_pos hs) hω
    · intro ht
      refine ⟨Real.sqrt (ω * t), Real.sqrt_pos.mpr (mul_pos hω ht), ?_⟩
      rw [Real.sq_sqrt (mul_pos hω ht).le]
      field_simp [hω.ne']
  have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hf_deriv hf_inj
    (fun t ↦ (Real.exp (-ω * t) / Real.sqrt t) * Real.exp (-μ ^ 2 / t))
  rw [hf_img] at hcov
  rw [hcov]
  have hcongr : ∫ s in Ioi (0 : ℝ),
      |(2 * s / ω)| • ((Real.exp (-ω * f s) / Real.sqrt (f s)) * Real.exp (-μ ^ 2 / f s)) =
      (2 / Real.sqrt ω) *
        ∫ s in Ioi (0 : ℝ), Real.exp (-s ^ 2 - (Real.sqrt ω * μ) ^ 2 / s ^ 2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    have hs_pos : 0 < s := mem_Ioi.mp hs
    have hsq_pos : 0 < Real.sqrt ω := Real.sqrt_pos.mpr hω
    have hsqrt_f : Real.sqrt (f s) = s / Real.sqrt ω := by
      dsimp [f]; rw [Real.sqrt_div (sq_nonneg s), Real.sqrt_sq hs_pos.le]
    have harg1 : -ω * f s = -s ^ 2 := by dsimp [f]; field_simp [hω.ne']
    have harg2 : -μ ^ 2 / f s = -(Real.sqrt ω * μ) ^ 2 / s ^ 2 := by
      dsimp [f]; rw [mul_pow, Real.sq_sqrt hω.le]; field_simp [hω.ne', hs_pos.ne']
    have hsub : Real.exp (-s ^ 2) * Real.exp (-(Real.sqrt ω * μ) ^ 2 / s ^ 2) =
        Real.exp (-s ^ 2 - (Real.sqrt ω * μ) ^ 2 / s ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have hω_sq : ω = Real.sqrt ω * Real.sqrt ω := (Real.mul_self_sqrt hω.le).symm
    rw [smul_eq_mul, abs_of_pos (by positivity : 0 < 2 * s / ω), hsqrt_f, harg1, harg2]
    have hlhs : (2 * s / ω) * ((Real.exp (-s ^ 2) / (s / Real.sqrt ω)) *
          Real.exp (-(Real.sqrt ω * μ) ^ 2 / s ^ 2)) =
        (2 * Real.sqrt ω / ω) *
          (Real.exp (-s ^ 2) * Real.exp (-(Real.sqrt ω * μ) ^ 2 / s ^ 2)) := by
      field_simp [hs_pos.ne', hsq_pos.ne', hω.ne']
    rw [hlhs, hsub]
    have hdiv_sq : 2 * Real.sqrt ω / ω = 2 / Real.sqrt ω := by
      conv_lhs => rhs; rw [hω_sq]
      field_simp [hsq_pos.ne']
    rw [hdiv_sq]
  rw [hcongr, integral_Ioi_exp_neg_sq_sub_div_sq (mul_nonneg (Real.sqrt_nonneg ω) hμ),
    Real.sqrt_div Real.pi_pos.le ω, mul_assoc (-2 : ℝ) (Real.sqrt ω) μ]
  ring

/-- **Pointwise Cauchy–Schlömilch heat-kernel Laplace transform**: for `a > 0`, `0 < b + p`,
and any `d : ℝ`,
`∫ t in Ioi 0, exp(-p t) * (exp(-b t) / (2 a √(π t)) * exp(-d^2 / (4 a^2 t)))`
`= 1 / (2 a √(b + p)) * exp(-|d| √(b + p) / a)`. -/
theorem realLaplaceTransform_kernel_pointwise {a b p : ℝ} (ha : 0 < a) (hp : 0 < b + p) (d : ℝ) :
    (∫ t in Ioi (0 : ℝ),
      Real.exp (-p * t) *
        (Real.exp (-b * t) / (2 * a * Real.sqrt (Real.pi * t)) *
          Real.exp (-d ^ 2 / (4 * a ^ 2 * t)))) =
      1 / (2 * a * Real.sqrt (b + p)) * Real.exp (-|d| * Real.sqrt (b + p) / a) := by
  have hrewrite : ∀ t ∈ Ioi (0 : ℝ),
      Real.exp (-p * t) *
        (Real.exp (-b * t) / (2 * a * Real.sqrt (Real.pi * t)) *
          Real.exp (-d ^ 2 / (4 * a ^ 2 * t))) =
      (1 / (2 * a * Real.sqrt Real.pi)) *
        ((Real.exp (-(b + p) * t) / Real.sqrt t) *
          Real.exp (-(|d| / (2 * a)) ^ 2 / t)) := by
    intro t ht
    rw [Real.sqrt_mul Real.pi_pos.le t]
    have hexp_bp : Real.exp (-p * t) * Real.exp (-b * t) = Real.exp (-(b + p) * t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hd_sq : (|d| / (2 * a)) ^ 2 = d ^ 2 / (4 * a ^ 2) := by
      rw [div_pow, sq_abs]
      ring
    have hexp_d : -d ^ 2 / (4 * a ^ 2 * t) = -(|d| / (2 * a)) ^ 2 / t := by
      rw [hd_sq]
      ring
    rw [hexp_d]
    calc Real.exp (-p * t) *
          (Real.exp (-b * t) / (2 * a * (Real.sqrt Real.pi * Real.sqrt t)) *
            Real.exp (-(|d| / (2 * a)) ^ 2 / t))
      _ = (1 / (2 * a * Real.sqrt Real.pi)) *
            (((Real.exp (-p * t) * Real.exp (-b * t)) / Real.sqrt t) *
              Real.exp (-(|d| / (2 * a)) ^ 2 / t)) := by ring
      _ = (1 / (2 * a * Real.sqrt Real.pi)) *
            ((Real.exp (-(b + p) * t) / Real.sqrt t) * Real.exp (-(|d| / (2 * a)) ^ 2 / t)) := by
          rw [hexp_bp]
  rw [setIntegral_congr_fun measurableSet_Ioi hrewrite, integral_const_mul,
    integral_Ioi_exp_neg_sq_sub_div_sq_scaled hp (div_nonneg (abs_nonneg d) (by positivity))]
  have hsq_pi : Real.sqrt (Real.pi / (b + p)) = Real.sqrt Real.pi / Real.sqrt (b + p) :=
    Real.sqrt_div Real.pi_pos.le (b + p)
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have harg : -2 * Real.sqrt (b + p) * (|d| / (2 * a)) = -|d| * Real.sqrt (b + p) / a := by
    field_simp [ha.ne']
  rw [hsq_pi, harg]
  field_simp [ha.ne', hpi_ne]

private lemma integrableOn_kernel_pointwise {a b p : ℝ} (ha : 0 < a) (hp : 0 < b + p) (d : ℝ) :
    IntegrableOn
      (fun t ↦ Real.exp (-p * t) *
        (Real.exp (-b * t) / (2 * a * Real.sqrt (Real.pi * t)) *
          Real.exp (-d ^ 2 / (4 * a ^ 2 * t)))) (Ioi 0) := by
  have hmeas : AEStronglyMeasurable
      (fun t ↦ Real.exp (-p * t) *
        (Real.exp (-b * t) / (2 * a * Real.sqrt (Real.pi * t)) *
          Real.exp (-d ^ 2 / (4 * a ^ 2 * t))))
      (volume.restrict (Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro t ht
    have ht_pos : 0 < t := mem_Ioi.mp ht
    have ht0 : t ≠ 0 := ht_pos.ne'
    have hsqrt_ne : Real.sqrt (Real.pi * t) ≠ 0 :=
      (Real.sqrt_pos.mpr (mul_pos Real.pi_pos ht_pos)).ne'
    have hc1 : ContinuousAt (fun s ↦ Real.exp (-p * s)) t := by fun_prop
    have hc2 : ContinuousAt (fun s ↦ Real.exp (-b * s) / (2 * a * Real.sqrt (Real.pi * s))) t :=
      ContinuousAt.div (by fun_prop)
        (continuousAt_const.mul (Continuous.continuousAt (by fun_prop)))
        (mul_ne_zero (by positivity) hsqrt_ne)
    have hc3 : ContinuousAt (fun s ↦ Real.exp (-d ^ 2 / (4 * a ^ 2 * s))) t :=
      Real.continuous_exp.continuousAt.comp
        (continuousAt_const.div (continuousAt_const.mul continuousAt_id)
          (mul_ne_zero (by positivity) ht0))
    exact (hc1.mul (hc2.mul hc3)).continuousWithinAt
  have h1 : IntegrableOn (fun t ↦ Real.exp (-(b + p) * t) / Real.sqrt t) (Ioi 0) := by
    have h_left : IntegrableOn (fun t ↦ Real.exp (-(b + p) * t) / Real.sqrt t) (Ioc 0 1) := by
      have h_sqrt_int : IntegrableOn (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) (Ioc 0 1) :=
        (intervalIntegral.intervalIntegrable_rpow' (r := -(1 / 2 : ℝ)) (a := 0) (b := 1)
          (by norm_num)).1
      have hm1 : AEStronglyMeasurable (fun t ↦ Real.exp (-(b + p) * t) / Real.sqrt t)
          (volume.restrict (Ioc 0 1)) := by
        refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioc
        exact (ContinuousAt.div (by fun_prop) (Continuous.continuousAt (by fun_prop))
          (Real.sqrt_pos.mpr ht.1).ne').continuousWithinAt
      refine (h_sqrt_int.const_mul 1).mono' hm1 ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht_pos : 0 < t := ht.1
      have hle : Real.exp (-(b + p) * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hp, ht_pos])
      rw [Real.norm_of_nonneg (by positivity), one_mul, div_eq_mul_inv,
        Real.sqrt_eq_rpow, ← Real.rpow_neg ht_pos.le]
      exact mul_le_of_le_one_left (Real.rpow_nonneg ht_pos.le _) hle
    have h_right : IntegrableOn (fun t ↦ Real.exp (-(b + p) * t) / Real.sqrt t) (Ioi 1) := by
      have hm2 : AEStronglyMeasurable (fun t ↦ Real.exp (-(b + p) * t) / Real.sqrt t)
          (volume.restrict (Ioi 1)) := by
        refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioi
        exact (ContinuousAt.div (by fun_prop) (Continuous.continuousAt (by fun_prop))
          (Real.sqrt_pos.mpr (lt_trans zero_lt_one (mem_Ioi.mp ht))).ne').continuousWithinAt
      refine (integrableOn_exp_mul_Ioi (by linarith : -(b + p) < 0) 1).mono' hm2 ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hsqrt1 : 1 ≤ Real.sqrt t := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (mem_Ioi.mp ht).le
      rw [Real.norm_of_nonneg (by positivity)]
      exact div_le_self (Real.exp_pos _).le hsqrt1
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact h_left.union h_right
  refine (h1.const_mul (1 / (2 * a * Real.sqrt Real.pi))).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht_pos : 0 < t := mem_Ioi.mp ht
  have hexp_le : Real.exp (-d ^ 2 / (4 * a ^ 2 * t)) ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg d)) (by positivity))
  rw [Real.norm_of_nonneg (by positivity), Real.sqrt_mul Real.pi_pos.le t,
    show Real.exp (-p * t) * (Real.exp (-b * t) / (2 * a * (Real.sqrt Real.pi * Real.sqrt t)) *
        Real.exp (-d ^ 2 / (4 * a ^ 2 * t))) = (1 / (2 * a * Real.sqrt Real.pi)) *
      ((Real.exp (-p * t) * Real.exp (-b * t)) / Real.sqrt t) *
      Real.exp (-d ^ 2 / (4 * a ^ 2 * t)) by ring,
    show Real.exp (-p * t) * Real.exp (-b * t) = Real.exp (-(b + p) * t) by
      rw [← Real.exp_add]; congr 1; ring]
  exact mul_le_of_le_one_right (by positivity) hexp_le

private lemma continuousOn_heatKernel_tau {a b : ℝ} (ha : 0 < a) (x : ℝ) :
    ContinuousOn (fun q : ℝ × ℝ ↦
      Real.exp (-b * q.1) / (2 * a * Real.sqrt (Real.pi * q.1)) *
        Real.exp (-((q.2 - x) ^ 2) / (4 * a ^ 2 * q.1))) (Ioi 0 ×ˢ univ) := by
  intro ⟨τ, ξ⟩ ⟨hτ, _⟩
  have hτ_pos : 0 < τ := mem_Ioi.mp hτ
  have hsqrt_ne : Real.sqrt (Real.pi * τ) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hτ_pos)).ne'
  have hc1 : ContinuousAt (fun q : ℝ × ℝ ↦
      Real.exp (-b * q.1) / (2 * a * Real.sqrt (Real.pi * q.1))) (τ, ξ) :=
    ContinuousAt.div (by fun_prop) (continuousAt_const.mul (Continuous.continuousAt (by fun_prop)))
      (mul_ne_zero (by positivity) hsqrt_ne)
  have hc2 : ContinuousAt (fun q : ℝ × ℝ ↦ Real.exp (-((q.2 - x) ^ 2) / (4 * a ^ 2 * q.1)))
      (τ, ξ) :=
    Real.continuous_exp.continuousAt.comp
      (ContinuousAt.div (by fun_prop) (continuousAt_const.mul continuousAt_fst)
        (mul_ne_zero (by positivity) hτ_pos.ne'))
  exact (hc1.mul hc2).continuousWithinAt

private lemma heatKernel_le_base {a b : ℝ} (ha : 0 < a) {τ d : ℝ} (hτ : 0 < τ) :
    |Real.exp (-b * τ) / (2 * a * Real.sqrt (Real.pi * τ)) *
      Real.exp (-d ^ 2 / (4 * a ^ 2 * τ))| ≤
      Real.exp (-b * τ) / (2 * a * Real.sqrt (Real.pi * τ)) := by
  have hexp_le : Real.exp (-d ^ 2 / (4 * a ^ 2 * τ)) ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  rw [abs_of_pos (by positivity)]
  exact mul_le_of_le_one_right (by positivity) hexp_le

private lemma continuousOn_heatKernel_init_integrand {a b p l₁ l₂ : ℝ} (ha : 0 < a)
    {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc l₁ l₂)) (x : ℝ) :
    ContinuousOn (fun q : ℝ × ℝ ↦
      Real.exp (-p * q.1) * (Real.exp (-b * q.1) / (2 * a * Real.sqrt (Real.pi * q.1))) *
        (φ q.2 * Real.exp (-((q.2 - x) ^ 2) / (4 * a ^ 2 * q.1)))) (Ioi 0 ×ˢ Icc l₁ l₂) := by
  have hk := continuousOn_heatKernel_tau (b := b) ha x
  have hc1 : ContinuousOn (fun q : ℝ × ℝ ↦ Real.exp (-p * q.1)) (Ioi 0 ×ˢ Icc l₁ l₂) :=
    Continuous.continuousOn (by fun_prop)
  have hc2 : ContinuousOn (fun q : ℝ × ℝ ↦
      Real.exp (-b * q.1) / (2 * a * Real.sqrt (Real.pi * q.1)) *
        Real.exp (-((q.2 - x) ^ 2) / (4 * a ^ 2 * q.1))) (Ioi 0 ×ˢ Icc l₁ l₂) :=
    hk.mono (prod_mono Subset.rfl (subset_univ _))
  have hc3 : ContinuousOn (fun q : ℝ × ℝ ↦ φ q.2) (Ioi 0 ×ˢ Icc l₁ l₂) :=
    hφ.comp continuous_snd.continuousOn (fun _ h ↦ h.2)
  have heq : (fun q : ℝ × ℝ ↦
      Real.exp (-p * q.1) * (Real.exp (-b * q.1) / (2 * a * Real.sqrt (Real.pi * q.1))) *
        (φ q.2 * Real.exp (-((q.2 - x) ^ 2) / (4 * a ^ 2 * q.1)))) =
      fun q : ℝ × ℝ ↦
        Real.exp (-p * q.1) * (Real.exp (-b * q.1) / (2 * a * Real.sqrt (Real.pi * q.1)) *
          Real.exp (-((q.2 - x) ^ 2) / (4 * a ^ 2 * q.1))) * φ q.2 := funext fun _ ↦ by ring
  rw [heq]; exact (hc1.mul hc2).mul hc3

/-- **Laplace transform of initial-data heat kernel `(eq18)` / `(eq20) ↔ (eq21)`**:
for `a > 0`, `l₁ ≤ l₂`, `0 < b + p`, and `φ` continuous on `[l₁, l₂]`,
`realLaplaceTransform (kernelHeatInit a b l₁ l₂ φ x) p = laplaceSourceKernel a b p l₁ l₂ φ x`. -/
theorem realLaplaceTransform_kernelHeatInit {a b p l₁ l₂ : ℝ} (ha : 0 < a) (hl : l₁ ≤ l₂)
    (hp : 0 < b + p) {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc l₁ l₂)) (x : ℝ) :
    LaplaceTransform.realLaplaceTransform (kernelHeatInit a b l₁ l₂ φ x) p =
      laplaceSourceKernel a b p l₁ l₂ φ x := by
  rw [LaplaceTransform.realLaplaceTransform_def, laplaceSourceKernel_apply]
  let F : ℝ → ℝ → ℝ := fun t ξ ↦
    (Real.exp (-p * t) * (Real.exp (-b * t) / (2 * a * Real.sqrt (Real.pi * t)))) *
      (φ ξ * Real.exp (-((ξ - x) ^ 2) / (4 * a ^ 2 * t)))
  have hF_rew : (∫ t in Ioi (0 : ℝ), Real.exp (-p * t) * kernelHeatInit a b l₁ l₂ φ x t) =
      ∫ t in Ioi (0 : ℝ), ∫ ξ in l₁..l₂, F t ξ := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    dsimp only [F]
    rw [kernelHeatInit_def, intervalIntegral.integral_const_mul, ← mul_assoc]
  obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ
  set M := max M0 0
  have hM : ∀ ξ ∈ Icc l₁ l₂, |φ ξ| ≤ M := fun ξ hξ ↦ (hM0 ξ hξ).trans (le_max_left _ _)
  have h_prod_int : Integrable (Function.uncurry F)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (uIoc l₁ l₂))) := by
    have h_meas : AEStronglyMeasurable (Function.uncurry F)
        ((volume.restrict (Ioi 0)).prod (volume.restrict (uIoc l₁ l₂))) := by
      rw [Measure.prod_restrict]
      have hsub : (Ioi (0 : ℝ) ×ˢ uIoc l₁ l₂) ⊆ Ioi 0 ×ˢ Icc l₁ l₂ := by
        rw [uIoc_of_le hl]; exact prod_mono Subset.rfl Ioc_subset_Icc_self
      exact ((continuousOn_heatKernel_init_integrand ha hφ x).mono hsub).aestronglyMeasurable
        (measurableSet_Ioi.prod measurableSet_uIoc)
    let dom1 : ℝ → ℝ := fun t ↦ M * (Real.exp (-p * t) *
        (Real.exp (-b * t) / (2 * a * Real.sqrt (Real.pi * t)) *
          Real.exp (-((0 : ℝ) ^ 2) / (4 * a ^ 2 * t))))
    have h_dom : Integrable (fun q : ℝ × ℝ ↦ dom1 q.1 * (1 : ℝ))
        ((volume.restrict (Ioi 0)).prod (volume.restrict (uIoc l₁ l₂))) :=
      ((integrableOn_kernel_pointwise ha hp 0).const_mul M).mul_prod
        (integrableOn_const (by rw [Real.volume_uIoc]; exact ENNReal.ofReal_ne_top))
    refine h_dom.mono' h_meas ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_uIoc)] with ⟨t, ξ⟩ hq
    have ht_pos : 0 < t := mem_Ioi.mp hq.1
    have hξ : ξ ∈ Icc l₁ l₂ := by
      have := hq.2; rw [uIoc_of_le hl] at this; exact Ioc_subset_Icc_self this
    have hexp_le : Real.exp (-((ξ - x) ^ 2) / (4 * a ^ 2 * t)) ≤ 1 := Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
    have h0_exp : Real.exp (-((0 : ℝ) ^ 2) / (4 * a ^ 2 * t)) = 1 := by simp
    simp only [Function.uncurry_apply_pair, Real.norm_eq_abs, dom1, mul_one, h0_exp]
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_pos (by positivity : 0 < Real.exp (-b * t) / (2 * a * Real.sqrt (Real.pi * t))),
      abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-p * t) * (Real.exp (-b * t) / (2 * a * Real.sqrt (Real.pi * t))) *
          (|φ ξ| * Real.exp (-((ξ - x) ^ 2) / (4 * a ^ 2 * t)))
      _ ≤ Real.exp (-p * t) * (Real.exp (-b * t) / (2 * a * Real.sqrt (Real.pi * t))) *
          (M * 1) := by gcongr; exact hM ξ hξ
      _ = M * (Real.exp (-p * t) * (Real.exp (-b * t) / (2 * a * Real.sqrt (Real.pi * t)))) := by
          ring
  have h_swap : (∫ t in Ioi (0 : ℝ), ∫ ξ in l₁..l₂, F t ξ) =
      ∫ ξ in l₁..l₂, ∫ t in Ioi (0 : ℝ), F t ξ :=
    (intervalIntegral_integral_swap (μ := volume.restrict (Ioi 0))
      (a := l₁) (b := l₂) (f := fun ξ t ↦ F t ξ)
      (by rw [← integrable_swap_iff]; exact h_prod_int)).symm
  rw [hF_rew, h_swap]
  refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
  rw [show (fun t ↦ F t ξ) = fun t ↦ φ ξ * (Real.exp (-p * t) *
        (Real.exp (-b * t) / (2 * a * Real.sqrt (Real.pi * t)) *
          Real.exp (-((ξ - x) ^ 2) / (4 * a ^ 2 * t)))) by ext t; dsimp [F]; ring,
    integral_const_mul, realLaplaceTransform_kernel_pointwise ha hp (ξ - x)]
  ring

/-- `b = 0` specialization of `realLaplaceTransform_kernelHeatInit`: `(eq20) ↔ (eq21)`. -/
theorem realLaplaceTransform_kernelHeatInit_zero {a p l₁ l₂ : ℝ} (ha : 0 < a) (hl : l₁ ≤ l₂)
    (hp : 0 < p) {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc l₁ l₂)) (x : ℝ) :
    LaplaceTransform.realLaplaceTransform (kernelHeatInit a 0 l₁ l₂ φ x) p =
      laplaceSourceKernel a 0 p l₁ l₂ φ x :=
  realLaplaceTransform_kernelHeatInit ha hl (by linarith) hφ x

private lemma integrableOn_kernel_pointwise_mul_C {a b p : ℝ} (ha : 0 < a) (hp : 0 < b + p)
    (C : ℝ) :
    IntegrableOn
      (fun τ ↦ C * (Real.exp (-p * τ) *
        (Real.exp (-b * τ) / (2 * a * Real.sqrt (Real.pi * τ))))) (Ioi 0) := by
  have heq : (fun τ ↦ C * (Real.exp (-p * τ) *
        (Real.exp (-b * τ) / (2 * a * Real.sqrt (Real.pi * τ))))) =
      fun τ ↦ C * (Real.exp (-p * τ) *
        (Real.exp (-b * τ) / (2 * a * Real.sqrt (Real.pi * τ)) *
          Real.exp (-(0 : ℝ) ^ 2 / (4 * a ^ 2 * τ)))) := funext fun τ ↦ by simp
  rw [heq]; exact (integrableOn_kernel_pointwise ha hp 0).const_mul C

private lemma integrableOn_kernelHeatInit_mul {a b p l₁ l₂ : ℝ} (ha : 0 < a) (hl : l₁ ≤ l₂)
    (hp : 0 < b + p) {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc l₁ l₂)) (x : ℝ) :
    IntegrableOn (fun t ↦ Real.exp (-p * t) * kernelHeatInit a b l₁ l₂ φ x t) (Ioi 0) := by
  obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ
  set M := max M0 0
  have hM : ∀ ξ ∈ Icc l₁ l₂, |φ ξ| ≤ M := fun ξ hξ ↦ (hM0 ξ hξ).trans (le_max_left _ _)
  let G : ℝ → ℝ → ℝ := fun t ξ ↦
    Real.exp (-p * t) * (Real.exp (-b * t) / (2 * a * Real.sqrt (Real.pi * t))) *
      (φ ξ * Real.exp (-((ξ - x) ^ 2) / (4 * a ^ 2 * t)))
  have hG_meas : AEStronglyMeasurable (Function.uncurry G)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (uIoc l₁ l₂))) := by
    rw [Measure.prod_restrict]
    have hsub : Ioi (0 : ℝ) ×ˢ uIoc l₁ l₂ ⊆ Ioi 0 ×ˢ Icc l₁ l₂ := by
      rw [uIoc_of_le hl]; exact prod_mono Subset.rfl Ioc_subset_Icc_self
    exact ((continuousOn_heatKernel_init_integrand ha hφ x).mono hsub).aestronglyMeasurable
      (measurableSet_Ioi.prod measurableSet_uIoc)
  have hm : AEStronglyMeasurable (fun t ↦ Real.exp (-p * t) * kernelHeatInit a b l₁ l₂ φ x t)
      (volume.restrict (Ioi 0)) := by
    rw [show (fun t ↦ Real.exp (-p * t) * kernelHeatInit a b l₁ l₂ φ x t) =
        fun t ↦ ∫ ξ in uIoc l₁ l₂, G t ξ by
      ext t; rw [kernelHeatInit_def, ← mul_assoc, ← intervalIntegral.integral_const_mul,
        intervalIntegral.integral_of_le hl, uIoc_of_le hl]]
    exact AEStronglyMeasurable.integral_prod_right' hG_meas
  refine (integrableOn_kernel_pointwise_mul_C ha hp (M * (l₂ - l₁))).mono' hm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht_pos : 0 < t := mem_Ioi.mp ht
  rw [Real.norm_eq_abs, kernelHeatInit_def, ← mul_assoc, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ Real.exp (-p * t) *
      (Real.exp (-b * t) / (2 * a * Real.sqrt (Real.pi * t))))]
  have hint_bd : |∫ ξ in l₁..l₂, φ ξ * Real.exp (-((ξ - x) ^ 2) / (4 * a ^ 2 * t))| ≤
      M * (l₂ - l₁) := by
    have hn : ‖∫ ξ in l₁..l₂, φ ξ * Real.exp (-((ξ - x) ^ 2) / (4 * a ^ 2 * t))‖ ≤
        M * |l₂ - l₁| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun ξ hξ ↦ ?_
      rw [uIoc_of_le hl] at hξ
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hexp1 : Real.exp (-((ξ - x) ^ 2) / (4 * a ^ 2 * t)) ≤ 1 := Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
      exact (mul_le_of_le_one_right (abs_nonneg _) hexp1).trans (hM ξ (Ioc_subset_Icc_self hξ))
    rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hl)] at hn
  calc Real.exp (-p * t) * (Real.exp (-b * t) / (2 * a * Real.sqrt (Real.pi * t))) *
        |∫ ξ in l₁..l₂, φ ξ * Real.exp (-((ξ - x) ^ 2) / (4 * a ^ 2 * t))|
    _ ≤ Real.exp (-p * t) * (Real.exp (-b * t) / (2 * a * Real.sqrt (Real.pi * t))) *
          (M * (l₂ - l₁)) := mul_le_mul_of_nonneg_left hint_bd (by positivity)
    _ = M * (l₂ - l₁) * (Real.exp (-p * t) *
          (Real.exp (-b * t) / (2 * a * Real.sqrt (Real.pi * t)))) := by ring

/-- **Laplace transform of the full Duhamel Green-kernel expression `(eq18)`**:
if `a > 0`, `l₁ ≤ l₂`, `0 < b + p`, `φ` is continuous on `[l₁, l₂]`, `f(ξ, θ)` is jointly
continuous on `[l₁, l₂] × [0, ∞)` and satisfies the exponential growth bound
`|f ξ θ| ≤ C * exp(p₀ * θ)` with `p₀ < p`, then
`realLaplaceTransform (kernelHeatSource a b l₁ l₂ φ f x) p =`
`laplaceSourceKernel a b p l₁ l₂ (fun ξ ↦ φ ξ + realLaplaceTransform (f ξ) p) x`. -/
theorem realLaplaceTransform_kernelHeatSource {a b p p₀ l₁ l₂ C : ℝ} (ha : 0 < a) (hl : l₁ ≤ l₂)
    (hp : 0 < b + p) (hpp₀ : p₀ < p) {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc l₁ l₂))
    {f : ℝ → ℝ → ℝ} (hf_cont : ContinuousOn (Function.uncurry f) (Icc l₁ l₂ ×ˢ Ici 0))
    (hf_bd : ∀ ξ ∈ Icc l₁ l₂, ∀ θ ∈ Ici (0 : ℝ), |f ξ θ| ≤ C * Real.exp (p₀ * θ)) (x : ℝ) :
    LaplaceTransform.realLaplaceTransform (kernelHeatSource a b l₁ l₂ φ f x) p =
      laplaceSourceKernel a b p l₁ l₂
        (fun ξ ↦ φ ξ + LaplaceTransform.realLaplaceTransform (f ξ) p) x := by
  let k : ℝ → ℝ → ℝ := fun τ d ↦
    Real.exp (-b * τ) / (2 * a * Real.sqrt (Real.pi * τ)) *
      Real.exp (-d ^ 2 / (4 * a ^ 2 * τ))
  let D : ℝ → ℝ := fun t ↦
    1 / (2 * a * Real.sqrt Real.pi) *
      ∫ θ in (0 : ℝ)..t, ∫ ξ in l₁..l₂,
        Real.exp (-b * (t - θ)) / Real.sqrt (t - θ) *
          Real.exp (-((ξ - x) ^ 2) / (4 * a ^ 2 * (t - θ))) * f ξ θ
  have hD_rew : ∀ t ∈ Ioi (0 : ℝ),
      D t = ∫ θ in Ioo 0 t, ∫ ξ in l₁..l₂, k (t - θ) (ξ - x) * f ξ θ := by
    intro t ht
    have ht_pos : 0 < t := mem_Ioi.mp ht
    dsimp only [D]
    rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le ht_pos.le,
      integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
    dsimp only [k]
    rw [Real.sqrt_mul Real.pi_pos.le (t - θ)]
    ring
  have hkernel_int := integrableOn_kernelHeatInit_mul ha hl hp hφ x
  let g3 : ℝ × ℝ × ℝ → ℝ := fun ⟨τ, θ, ξ⟩ ↦
    Real.exp (-p * (τ + θ)) * (k τ (ξ - x) * f ξ θ)
  have hg3_int : Integrable g3
      ((volume.restrict (Ioi 0)).prod
        ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioc l₁ l₂)))) := by
    have hcont3 : ContinuousOn g3 (Ioi 0 ×ˢ Ioi 0 ×ˢ Icc l₁ l₂) := by
      have hk := continuousOn_heatKernel_tau (b := b) ha x
      have hc1 : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ Real.exp (-p * (q.1 + q.2.1)))
          (Ioi 0 ×ˢ Ioi 0 ×ˢ Icc l₁ l₂) :=
        Continuous.continuousOn (by fun_prop)
      have hc2 : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ k q.1 (q.2.2 - x))
          (Ioi 0 ×ˢ Ioi 0 ×ˢ Icc l₁ l₂) :=
        hk.comp (continuous_fst.prodMk continuous_snd.snd).continuousOn
          (fun _ hq ↦ ⟨hq.1, mem_univ _⟩)
      have hc3 : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ f q.2.2 q.2.1)
          (Ioi 0 ×ˢ Ioi 0 ×ˢ Icc l₁ l₂) :=
        hf_cont.comp (continuous_snd.snd.prodMk continuous_snd.fst).continuousOn
          (fun _ hq ↦ ⟨hq.2.2, mem_Ici.mpr (mem_Ioi.mp hq.2.1).le⟩)
      exact hc1.mul (hc2.mul hc3)
    have hsub3 : Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) ×ˢ Ioc l₁ l₂ ⊆
        Ioi 0 ×ˢ Ioi 0 ×ˢ Icc l₁ l₂ :=
      prod_mono Subset.rfl (prod_mono Subset.rfl Ioc_subset_Icc_self)
    have hmeas3 : AEStronglyMeasurable g3
        ((volume.restrict (Ioi 0)).prod
          ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioc l₁ l₂)))) := by
      rw [Measure.prod_restrict, Measure.prod_restrict, ← Measure.volume_eq_prod,
        ← Measure.volume_eq_prod]
      exact (hcont3.mono hsub3).aestronglyMeasurable
        (measurableSet_Ioi.prod (measurableSet_Ioi.prod measurableSet_Ioc))
    let domA : ℝ → ℝ := fun τ ↦
      Real.exp (-p * τ) * (Real.exp (-b * τ) / (2 * a * Real.sqrt (Real.pi * τ)))
    let domB : ℝ × ℝ → ℝ := fun q ↦ (C * Real.exp (-(p - p₀) * q.1)) * (1 : ℝ)
    have hdomA : Integrable domA (volume.restrict (Ioi 0)) :=
      (integrableOn_kernel_pointwise_mul_C ha hp 1).congr_fun
        (fun τ _ ↦ by dsimp only [domA]; rw [one_mul]) measurableSet_Ioi
    have hdomB_const : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (volume.restrict (Ioc l₁ l₂)) :=
      integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    have hdomB : Integrable domB ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioc l₁ l₂))) :=
      ((integrableOn_exp_mul_Ioi (by linarith : -(p - p₀) < 0) 0).const_mul C).mul_prod hdomB_const
    refine (hdomA.mul_prod hdomB).mono' hmeas3 ?_
    rw [Measure.prod_restrict, Measure.prod_restrict, ← Measure.volume_eq_prod,
      ← Measure.volume_eq_prod]
    filter_upwards [ae_restrict_mem
      (measurableSet_Ioi.prod (measurableSet_Ioi.prod measurableSet_Ioc))] with ⟨τ, θ, ξ⟩ hq
    have hexp_p : Real.exp (-p * (τ + θ)) = Real.exp (-p * τ) * Real.exp (-p * θ) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp_p₀ : Real.exp (-p * θ) * Real.exp (p₀ * θ) = Real.exp (-(p - p₀) * θ) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [Real.norm_eq_abs]
    dsimp only [g3, domA, domB]
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), hexp_p, mul_one]
    calc Real.exp (-p * τ) * Real.exp (-p * θ) * (|k τ (ξ - x)| * |f ξ θ|)
      _ ≤ Real.exp (-p * τ) * Real.exp (-p * θ) *
            ((Real.exp (-b * τ) / (2 * a * Real.sqrt (Real.pi * τ))) *
              (C * Real.exp (p₀ * θ))) := by
          gcongr
          · exact heatKernel_le_base ha hq.1
          · exact hf_bd ξ (Ioc_subset_Icc_self hq.2.2) θ (mem_Ici.mpr (mem_Ioi.mp hq.2.1).le)
      _ = Real.exp (-p * τ) * (Real.exp (-b * τ) / (2 * a * Real.sqrt (Real.pi * τ))) *
            (C * Real.exp (-(p - p₀) * θ)) := by rw [← hexp_p₀]; ring
  let g_ext : ℝ × ℝ → ℝ := fun q ↦
    Set.indicator (Ioi 0 ×ˢ Ioi 0) (fun q' ↦ ∫ ξ in l₁..l₂, g3 (q'.1, q'.2, ξ)) q
  have hg2_int : Integrable (fun q : ℝ × ℝ ↦ ∫ ξ in l₁..l₂, g3 (q.1, q.2, ξ))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
    have hg3_assoc : Integrable (fun q : (ℝ × ℝ) × ℝ ↦ g3 (q.1.1, q.1.2, q.2))
        (((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))).prod
          (volume.restrict (Ioc l₁ l₂))) :=
      (measurePreserving_prodAssoc (volume.restrict (Ioi 0))
        (volume.restrict (Ioi 0)) (volume.restrict (Ioc l₁ l₂))).integrable_comp_emb
        MeasurableEquiv.prodAssoc.measurableEmbedding |>.mpr hg3_int
    refine hg3_assoc.integral_prod_left.congr ?_
    filter_upwards with ⟨τ, θ⟩; exact (intervalIntegral.integral_of_le hl).symm
  have hg_ext_int : Integrable g_ext (volume.prod volume) := by
    change Integrable
      ((Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)).indicator (fun q ↦ ∫ ξ in l₁..l₂, g3 (q.1, q.2, ξ)))
      (volume.prod volume)
    rw [integrable_indicator_iff (measurableSet_Ioi.prod measurableSet_Ioi), IntegrableOn,
      ← Measure.prod_restrict]
    exact hg2_int
  let shear_sub : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
    { toFun := fun q ↦ (q.1 - q.2, q.2)
      invFun := fun q ↦ (q.1 + q.2, q.2)
      left_inv := fun ⟨_, _⟩ ↦ by simp
      right_inv := fun ⟨_, _⟩ ↦ by simp
      measurable_toFun := (measurable_fst.sub measurable_snd).prodMk measurable_snd
      measurable_invFun := (measurable_fst.add measurable_snd).prodMk measurable_snd }
  have hmp_sub : MeasurePreserving shear_sub (volume.prod volume) (volume.prod volume) :=
    measurePreserving_sub_prod volume volume
  let Φ_full : ℝ × ℝ → ℝ := fun q ↦ g_ext (shear_sub q)
  have hΦ_full_int : Integrable Φ_full (volume.prod volume) :=
    (hmp_sub.integrable_comp_emb shear_sub.measurableEmbedding).mpr hg_ext_int
  have hΦ_int_prod_eq : ∫ q, Φ_full q ∂(volume.prod volume) = ∫ q, g_ext q ∂(volume.prod volume) :=
    hmp_sub.integral_comp shear_sub.measurableEmbedding g_ext
  have h_eq_t : ∀ t : ℝ,
      ∫ θ, Φ_full (t, θ) = Set.indicator (Ioi 0) (fun s ↦ Real.exp (-p * s) * D s) t := by
    intro t
    by_cases ht : 0 < t
    · rw [Set.indicator_of_mem ht, hD_rew t ht, ← integral_const_mul]
      have h_integrand : (fun θ ↦ Φ_full (t, θ)) = (Ioo (0 : ℝ) t).indicator
          (fun θ ↦ Real.exp (-p * t) * ∫ ξ in l₁..l₂, k (t - θ) (ξ - x) * f ξ θ) := by
        ext θ
        simp only [Φ_full, shear_sub, g_ext, Set.indicator, mem_prod, mem_Ioi, mem_Ioo,
          MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
        by_cases hθ : 0 < θ ∧ θ < t
        · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨sub_pos.mpr hθ.2, hθ.1⟩),
            ite_eq_left_iff.mpr fun h ↦ False.elim (h hθ), ← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
          dsimp only [g3]; ring_nf
        · have hneg : ¬(0 < t - θ ∧ 0 < θ) := fun ⟨h1, h2⟩ ↦ hθ ⟨h2, by linarith⟩
          rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hneg h),
            ite_eq_right_iff.mpr fun h ↦ False.elim (hθ h)]
      rw [h_integrand, integral_indicator measurableSet_Ioo]
    · rw [Set.indicator_of_notMem ht]
      have hz : ∀ θ, Φ_full (t, θ) = 0 := fun θ ↦ by
        simp only [Φ_full, shear_sub, g_ext, Set.indicator, mem_prod, mem_Ioi,
          MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
        split_ifs with h
        · exfalso; exact ht (by linarith [h.1, h.2])
        · rfl
      simp [hz]
  have hD_int : IntegrableOn (fun t ↦ Real.exp (-p * t) * D t) (Ioi 0) := by
    refine (hΦ_full_int.integral_prod_left.integrableOn (s := Ioi 0)).congr_fun ?_ measurableSet_Ioi
    intro t ht; change ∫ θ, Φ_full (t, θ) = Real.exp (-p * t) * D t
    rw [h_eq_t t, Set.indicator_of_mem ht]
  have hD_lap :
      LaplaceTransform.realLaplaceTransform D p =
        laplaceSourceKernel a b p l₁ l₂
          (fun ξ ↦ LaplaceTransform.realLaplaceTransform (f ξ) p) x := by
    rw [LaplaceTransform.realLaplaceTransform_def]
    have h_D_lhs : ∫ t in Ioi (0 : ℝ), Real.exp (-p * t) * D t =
        ∫ q, Φ_full q ∂(volume.prod volume) := by
      rw [integral_prod _ hΦ_full_int]
      have h_ind : (fun t ↦ ∫ θ, Φ_full (t, θ)) =
          Set.indicator (Ioi 0) (fun s ↦ Real.exp (-p * s) * D s) := funext h_eq_t
      rw [h_ind, integral_indicator measurableSet_Ioi]
    rw [h_D_lhs, hΦ_int_prod_eq]
    have h_gext_eq : ∫ q, g_ext q ∂(volume.prod volume) =
        ∫ q, Set.indicator (Ioi 0 ×ˢ Ioi 0) (fun q' ↦ ∫ ξ in l₁..l₂, g3 (q'.1, q'.2, ξ)) q
          ∂(volume.prod volume) := rfl
    rw [h_gext_eq, integral_indicator (measurableSet_Ioi.prod measurableSet_Ioi),
      ← Measure.prod_restrict]
    have hg3_assoc :
        Integrable (fun q : (ℝ × ℝ) × ℝ ↦ g3 (q.1.1, q.1.2, q.2))
          (((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))).prod
            (volume.restrict (uIoc l₁ l₂))) := by
      rw [uIoc_of_le hl]
      exact (measurePreserving_prodAssoc (volume.restrict (Ioi 0))
        (volume.restrict (Ioi 0)) (volume.restrict (Ioc l₁ l₂))).integrable_comp_emb
        MeasurableEquiv.prodAssoc.measurableEmbedding |>.mpr hg3_int
    have h_sw1 : (∫ q, (∫ ξ in l₁..l₂, g3 (q.1, q.2, ξ))
          ∂((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0)))) =
        ∫ ξ in l₁..l₂, ∫ q, g3 (q.1, q.2, ξ)
          ∂((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
      rw [← intervalIntegral_integral_swap
        (μ := (volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0)))
        (a := l₁) (b := l₂) (f := fun ξ q ↦ g3 (q.1, q.2, ξ)) hg3_assoc.swap]
    rw [h_sw1, laplaceSourceKernel_apply]
    refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
    rw [uIcc_of_le hl] at hξ
    have hξ_pair : Integrable (fun q : ℝ × ℝ ↦ g3 (q.1, q.2, ξ))
        ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
      have hm_ξ : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ g3 (q.1, q.2, ξ))
          ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
        rw [Measure.prod_restrict]
        have hcont_ξ : ContinuousOn (fun q : ℝ × ℝ ↦ g3 (q.1, q.2, ξ)) (Ioi 0 ×ˢ Ioi 0) := by
          have hk := continuousOn_heatKernel_tau (b := b) ha x
          have hc1 : ContinuousOn (fun q : ℝ × ℝ ↦ Real.exp (-p * (q.1 + q.2)))
              (Ioi 0 ×ˢ Ioi 0) := Continuous.continuousOn (by fun_prop)
          have hc2 : ContinuousOn (fun q : ℝ × ℝ ↦ k q.1 (ξ - x)) (Ioi 0 ×ˢ Ioi 0) :=
            hk.comp (continuous_fst.prodMk continuous_const).continuousOn
              (fun _ hq ↦ ⟨hq.1, mem_univ _⟩)
          have hc3 : ContinuousOn (fun q : ℝ × ℝ ↦ f ξ q.2) (Ioi 0 ×ˢ Ioi 0) :=
            hf_cont.comp (continuous_const.prodMk continuous_snd).continuousOn
              (fun _ hq ↦ ⟨hξ, mem_Ici.mpr (mem_Ioi.mp hq.2).le⟩)
          exact hc1.mul (hc2.mul hc3)
        exact hcont_ξ.aestronglyMeasurable (measurableSet_Ioi.prod measurableSet_Ioi)
      have ha1 : Integrable (fun τ ↦ Real.exp (-p * τ) *
          (Real.exp (-b * τ) / (2 * a * Real.sqrt (Real.pi * τ)))) (volume.restrict (Ioi 0)) :=
        (integrableOn_kernel_pointwise_mul_C ha hp 1).congr_fun
          (fun τ _ ↦ one_mul _) measurableSet_Ioi
      have ha2 : Integrable (fun θ ↦ C * Real.exp (-(p - p₀) * θ)) (volume.restrict (Ioi 0)) :=
        (integrableOn_exp_mul_Ioi (by linarith : -(p - p₀) < 0) 0).const_mul C
      refine (ha1.mul_prod ha2).mono' hm_ξ ?_
      rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with ⟨τ, θ⟩ hq
      have hexp_p : Real.exp (-p * (τ + θ)) = Real.exp (-p * τ) * Real.exp (-p * θ) := by
        rw [← Real.exp_add]; congr 1; ring
      have hexp_p₀ : Real.exp (-p * θ) * Real.exp (p₀ * θ) = Real.exp (-(p - p₀) * θ) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [Real.norm_eq_abs]; dsimp only [g3]
      rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), hexp_p]
      calc Real.exp (-p * τ) * Real.exp (-p * θ) * (|k τ (ξ - x)| * |f ξ θ|)
        _ ≤ Real.exp (-p * τ) * Real.exp (-p * θ) *
              ((Real.exp (-b * τ) / (2 * a * Real.sqrt (Real.pi * τ))) *
                (C * Real.exp (p₀ * θ))) := by
            gcongr
            · exact heatKernel_le_base ha hq.1
            · exact hf_bd ξ hξ θ (mem_Ici.mpr (mem_Ioi.mp hq.2).le)
        _ = (Real.exp (-p * τ) * (Real.exp (-b * τ) / (2 * a * Real.sqrt (Real.pi * τ)))) *
              (C * Real.exp (-(p - p₀) * θ)) := by rw [← hexp_p₀]; ring
    rw [integral_prod _ hξ_pair]
    have hξ_eq : (fun τ ↦ ∫ θ in Ioi (0 : ℝ), g3 (τ, θ, ξ)) = fun τ ↦
        (Real.exp (-p * τ) * k τ (ξ - x)) * LaplaceTransform.realLaplaceTransform (f ξ) p := by
      ext τ; rw [LaplaceTransform.realLaplaceTransform_def, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun θ _ ↦ ?_
      dsimp only [g3]; rw [show Real.exp (-p * (τ + θ)) = Real.exp (-p * τ) * Real.exp (-p * θ) by
        rw [← Real.exp_add]; congr 1; ring]; ring
    rw [hξ_eq, integral_mul_const, realLaplaceTransform_kernel_pointwise ha hp (ξ - x)]; ring
  have hsum_eq : kernelHeatSource a b l₁ l₂ φ f x = fun t ↦ kernelHeatInit a b l₁ l₂ φ x t + D t :=
    funext fun t ↦ kernelHeatSource_def a b l₁ l₂ φ f x t
  rw [hsum_eq, realLaplaceTransform_add hkernel_int hD_int,
    realLaplaceTransform_kernelHeatInit ha hl hp hφ x, hD_lap,
    laplaceSourceKernel_apply, laplaceSourceKernel_apply, laplaceSourceKernel_apply]
  have hcont_exp : Continuous (fun ξ : ℝ ↦ Real.exp (-|ξ - x| * Real.sqrt (b + p) / a)) := by
    fun_prop
  have hint_init : IntervalIntegrable
      (fun ξ ↦ φ ξ / (2 * a * Real.sqrt (b + p)) *
        Real.exp (-|ξ - x| * Real.sqrt (b + p) / a)) volume l₁ l₂ :=
    (((hφ.mono (by rw [uIcc_of_le hl])).div_const _).mul hcont_exp.continuousOn).intervalIntegrable
  have hF_cont : ContinuousOn
      (fun ξ ↦ LaplaceTransform.realLaplaceTransform (f ξ) p) (Icc l₁ l₂) := by
    intro ξ₀ hξ₀
    have hev_meas : ∀ᶠ ξ in 𝓝[Icc l₁ l₂] ξ₀,
        AEStronglyMeasurable (fun θ ↦ Real.exp (-p * θ) * f ξ θ)
          (volume.restrict (Ioi 0)) := by
      filter_upwards [self_mem_nhdsWithin] with ξ hξ
      exact ((Continuous.continuousOn (by fun_prop)).mul
        (hf_cont.comp (continuousOn_const.prodMk continuousOn_id)
          fun θ hθ ↦ ⟨hξ, mem_Ici.mpr (mem_Ioi.mp hθ).le⟩)).aestronglyMeasurable measurableSet_Ioi
    have hbound_int : IntegrableOn (fun θ ↦ C * Real.exp (-(p - p₀) * θ)) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi (by linarith : -(p - p₀) < 0) 0).const_mul C
    have hbound : ∀ᶠ ξ in 𝓝[Icc l₁ l₂] ξ₀, ∀ᵐ θ ∂(volume.restrict (Ioi 0)),
        ‖Real.exp (-p * θ) * f ξ θ‖ ≤ C * Real.exp (-(p - p₀) * θ) := by
      filter_upwards [self_mem_nhdsWithin] with ξ hξ
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with θ hθ
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc Real.exp (-p * θ) * |f ξ θ|
        _ ≤ Real.exp (-p * θ) * (C * Real.exp (p₀ * θ)) :=
            mul_le_mul_of_nonneg_left (hf_bd ξ hξ θ (mem_Ici.mpr (mem_Ioi.mp hθ).le))
              (Real.exp_pos _).le
        _ = C * Real.exp (-(p - p₀) * θ) := by
            rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
    have hcont_θ : ∀ᵐ θ ∂(volume.restrict (Ioi 0)),
        ContinuousWithinAt (fun ξ ↦ Real.exp (-p * θ) * f ξ θ) (Icc l₁ l₂) ξ₀ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with θ hθ
      refine continuousWithinAt_const.mul ?_
      exact ContinuousWithinAt.comp (s := Icc l₁ l₂) (t := Icc l₁ l₂ ×ˢ Ici 0)
        (f := fun ξ ↦ (ξ, θ))
        (hf_cont (ξ₀, θ) ⟨hξ₀, mem_Ici.mpr (mem_Ioi.mp hθ).le⟩)
        (continuousWithinAt_id.prodMk continuousWithinAt_const)
        (fun _ hξ ↦ ⟨hξ, mem_Ici.mpr (mem_Ioi.mp hθ).le⟩)
    exact MeasureTheory.continuousWithinAt_of_dominated hev_meas hbound hbound_int hcont_θ
  have hint_src : IntervalIntegrable
      (fun ξ ↦ LaplaceTransform.realLaplaceTransform (f ξ) p / (2 * a * Real.sqrt (b + p)) *
        Real.exp (-|ξ - x| * Real.sqrt (b + p) / a)) volume l₁ l₂ :=
    (((hF_cont.mono (by rw [uIcc_of_le hl])).div_const _).mul
      hcont_exp.continuousOn).intervalIntegrable
  rw [← intervalIntegral.integral_add hint_init hint_src]
  refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
  ring



end KernelLaplaceTransform

/-! ### 2. Spatial regularity and second-order ODE of `laplaceSourceKernel` `(eq21)` -/

section LaplaceKernelRegularity

private lemma laplaceSourceKernel_split {a b p l₁ l₂ : ℝ}
    {H : ℝ → ℝ} (hH : ContinuousOn H (Icc l₁ l₂)) {x : ℝ} (hx : x ∈ Icc l₁ l₂) :
    let q := Real.sqrt (b + p)
    laplaceSourceKernel a b p l₁ l₂ H x =
      1 / (2 * a * q) *
        (Real.exp (-q * x / a) * (∫ ξ in l₁..x, H ξ * Real.exp (q * ξ / a)) +
         Real.exp (q * x / a) * (∫ ξ in x..l₂, H ξ * Real.exp (-q * ξ / a))) := by
  intro q
  rw [laplaceSourceKernel_apply]
  have hint1 : IntervalIntegrable
      (fun ξ ↦ H ξ / (2 * a * q) * Real.exp (-|ξ - x| * q / a)) volume l₁ x :=
    ((hH.mono (uIcc_subset_Icc ⟨le_rfl, hx.1.trans hx.2⟩ hx)).div_const (2 * a * q) |>.mul
      (Continuous.continuousOn (by fun_prop))).intervalIntegrable
  have hint2 : IntervalIntegrable
      (fun ξ ↦ H ξ / (2 * a * q) * Real.exp (-|ξ - x| * q / a)) volume x l₂ :=
    ((hH.mono (uIcc_subset_Icc hx ⟨hx.1.trans hx.2, le_rfl⟩)).div_const (2 * a * q) |>.mul
      (Continuous.continuousOn (by fun_prop))).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hleft : ∫ ξ in l₁..x, H ξ / (2 * a * q) * Real.exp (-|ξ - x| * q / a) =
      1 / (2 * a * q) * (Real.exp (-q * x / a) * ∫ ξ in l₁..x, H ξ * Real.exp (q * ξ / a)) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
    rw [uIcc_of_le hx.1] at hξ
    have hξx : ξ - x ≤ 0 := sub_nonpos.mpr hξ.2
    rw [abs_of_nonpos hξx]
    have hexp : Real.exp (-(-(ξ - x)) * q / a) =
        Real.exp (-q * x / a) * Real.exp (q * ξ / a) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]; ring
  have hright : ∫ ξ in x..l₂, H ξ / (2 * a * q) * Real.exp (-|ξ - x| * q / a) =
      1 / (2 * a * q) * (Real.exp (q * x / a) * ∫ ξ in x..l₂, H ξ * Real.exp (-q * ξ / a)) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
    rw [uIcc_of_le hx.2] at hξ
    rw [abs_of_nonneg (sub_nonneg.mpr hξ.1)]
    have hexp : Real.exp (-(ξ - x) * q / a) = Real.exp (q * x / a) * Real.exp (-q * ξ / a) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]; ring
  rw [hleft, hright]; ring

private lemma laplaceSourceKernelDeriv_split {a b p l₁ l₂ : ℝ} {H : ℝ → ℝ} {x : ℝ} :
    let q := Real.sqrt (b + p)
    laplaceSourceKernelDeriv a b p l₁ l₂ H x =
      1 / (2 * a ^ 2) *
        (Real.exp (q * x / a) * (∫ ξ in x..l₂, H ξ * Real.exp (-q * ξ / a)) -
         Real.exp (-q * x / a) * (∫ ξ in l₁..x, H ξ * Real.exp (q * ξ / a))) := by
  intro q
  rw [laplaceSourceKernelDeriv_apply, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  congr 2
  · refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
    have hexp : Real.exp (-(ξ - x) * q / a) = Real.exp (q * x / a) * Real.exp (-q * ξ / a) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]; ring
  · refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
    have hexp : Real.exp (-(x - ξ) * q / a) = Real.exp (-q * x / a) * Real.exp (q * ξ / a) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]; ring

/-- Within `[l₁, l₂]`, `laplaceSourceKernel` has derivative `laplaceSourceKernelDeriv`
whenever `a ≠ 0`, `0 < b + p`, and `H` is continuous on `[l₁, l₂]`. -/
theorem hasDerivWithinAt_laplaceSourceKernel {a b p l₁ l₂ : ℝ} (ha : a ≠ 0) (hl : l₁ ≤ l₂)
    (hp : 0 < b + p) {H : ℝ → ℝ} (hH : ContinuousOn H (Icc l₁ l₂)) {x : ℝ}
    (hx : x ∈ Icc l₁ l₂) :
    HasDerivWithinAt (laplaceSourceKernel a b p l₁ l₂ H)
      (laplaceSourceKernelDeriv a b p l₁ l₂ H x) (Icc l₁ l₂) x := by
  set q := Real.sqrt (b + p)
  have hq : 0 < q := Real.sqrt_pos.mpr hp
  let F1 : ℝ → ℝ := fun y ↦ ∫ ξ in l₁..y, H ξ * Real.exp (q * ξ / a)
  let F2 : ℝ → ℝ := fun y ↦ ∫ ξ in y..l₂, H ξ * Real.exp (-q * ξ / a)
  let S : ℝ → ℝ := fun y ↦
    1 / (2 * a * q) * (Real.exp (-q * y / a) * F1 y + Real.exp (q * y / a) * F2 y)
  have heq : EqOn S (laplaceSourceKernel a b p l₁ l₂ H) (Icc l₁ l₂) :=
    fun y hy ↦ (laplaceSourceKernel_split hH hy).symm
  have _ : Fact (x ∈ Icc l₁ l₂) := ⟨hx⟩
  have hcont1 : ContinuousOn (fun ξ ↦ H ξ * Real.exp (q * ξ / a)) (Icc l₁ l₂) :=
    hH.mul (Continuous.continuousOn (by fun_prop))
  have hcont2 : ContinuousOn (fun ξ ↦ H ξ * Real.exp (-q * ξ / a)) (Icc l₁ l₂) :=
    hH.mul (Continuous.continuousOn (by fun_prop))
  have hF1 : HasDerivWithinAt F1 (H x * Real.exp (q * x / a)) (Icc l₁ l₂) x :=
    intervalIntegral.integral_hasDerivWithinAt_right
      ((hcont1.mono (uIcc_subset_Icc ⟨le_rfl, hl⟩ hx)).intervalIntegrable)
      (hcont1.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x) (hcont1 x hx)
  have hF2 : HasDerivWithinAt F2 (-(H x * Real.exp (-q * x / a))) (Icc l₁ l₂) x :=
    intervalIntegral.integral_hasDerivWithinAt_left
      ((hcont2.mono (uIcc_subset_Icc hx ⟨hl, le_rfl⟩)).intervalIntegrable)
      (hcont2.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x) (hcont2 x hx)
  have he1 : HasDerivWithinAt (fun y ↦ Real.exp (-q * y / a))
      (Real.exp (-q * x / a) * (-q / a)) (Icc l₁ l₂) x :=
    ((((hasDerivAt_id x).const_mul (-q)).div_const a).congr_deriv (by ring)).exp.hasDerivWithinAt
  have he2 : HasDerivWithinAt (fun y ↦ Real.exp (q * y / a))
      (Real.exp (q * x / a) * (q / a)) (Icc l₁ l₂) x :=
    ((((hasDerivAt_id x).const_mul q).div_const a).congr_deriv (by ring)).exp.hasDerivWithinAt
  have hS : HasDerivWithinAt S (laplaceSourceKernelDeriv a b p l₁ l₂ H x) (Icc l₁ l₂) x := by
    refine (((he1.mul hF1).add (he2.mul hF2)).const_mul (1 / (2 * a * q))).congr_deriv ?_
    rw [laplaceSourceKernelDeriv_split]
    dsimp [F1, F2]
    have hexp1 : Real.exp (-q * x / a) * Real.exp (q * x / a) = 1 := by
      rw [← Real.exp_add, show -q * x / a + q * x / a = 0 by ring, Real.exp_zero]
    have hexp2 : Real.exp (q * x / a) * Real.exp (-q * x / a) = 1 := by
      rw [mul_comm]; exact hexp1
    have hl1 : (∫ ξ in l₁..x, H ξ * Real.exp (Real.sqrt (b + p) * ξ / a)) = F1 x := rfl
    have hr1 : (∫ ξ in x..l₂, H ξ * Real.exp (-Real.sqrt (b + p) * ξ / a)) = F2 x := rfl
    have her : Real.exp (Real.sqrt (b + p) * x / a) = Real.exp (q * x / a) := rfl
    have hel : Real.exp (-Real.sqrt (b + p) * x / a) = Real.exp (-q * x / a) := rfl
    rw [hl1, hr1, her, hel]
    dsimp [F1, F2]; field_simp [ha, hq.ne']
    linear_combination (H x) * hexp1 - (H x) * hexp2
  exact hS.congr_of_eventuallyEq_of_mem (heq.symm.eventuallyEq_of_mem self_mem_nhdsWithin) hx

/-- On the open interior `(l₁, l₂)`, `laplaceSourceKernel` has full two-sided derivative
`laplaceSourceKernelDeriv`. -/
theorem hasDerivAt_laplaceSourceKernel {a b p l₁ l₂ : ℝ} (ha : a ≠ 0) (hp : 0 < b + p)
    {H : ℝ → ℝ} (hH : ContinuousOn H (Icc l₁ l₂)) {x : ℝ} (hx : x ∈ Ioo l₁ l₂) :
    HasDerivAt (laplaceSourceKernel a b p l₁ l₂ H)
      (laplaceSourceKernelDeriv a b p l₁ l₂ H x) x :=
  (hasDerivWithinAt_laplaceSourceKernel ha (hx.1.trans hx.2).le hp hH
    (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)

/-- Continuity of `laplaceSourceKernel` on `[l₁, l₂]`. -/
theorem continuousOn_laplaceSourceKernel {a b p l₁ l₂ : ℝ} (ha : a ≠ 0) (hl : l₁ ≤ l₂)
    (hp : 0 < b + p) {H : ℝ → ℝ} (hH : ContinuousOn H (Icc l₁ l₂)) :
    ContinuousOn (laplaceSourceKernel a b p l₁ l₂ H) (Icc l₁ l₂) :=
  fun _ hx ↦ (hasDerivWithinAt_laplaceSourceKernel ha hl hp hH hx).continuousWithinAt

/-- Continuity of `laplaceSourceKernelDeriv` on `[l₁, l₂]`. -/
theorem continuousOn_laplaceSourceKernelDeriv {a b p l₁ l₂ : ℝ} (_ha : a ≠ 0) (hl : l₁ ≤ l₂)
    (_hp : 0 < b + p) {H : ℝ → ℝ} (hH : ContinuousOn H (Icc l₁ l₂)) :
    ContinuousOn (laplaceSourceKernelDeriv a b p l₁ l₂ H) (Icc l₁ l₂) := by
  set q := Real.sqrt (b + p)
  have hcont1 : ContinuousOn (fun ξ ↦ H ξ * Real.exp (q * ξ / a)) (Icc l₁ l₂) :=
    hH.mul (Continuous.continuousOn (by fun_prop))
  have hcont2 : ContinuousOn (fun ξ ↦ H ξ * Real.exp (-q * ξ / a)) (Icc l₁ l₂) :=
    hH.mul (Continuous.continuousOn (by fun_prop))
  have hF1 : ContinuousOn (fun y ↦ ∫ ξ in l₁..y, H ξ * Real.exp (q * ξ / a)) (Icc l₁ l₂) := by
    rw [← uIcc_of_le hl] at hcont1 ⊢
    exact intervalIntegral.continuousOn_primitive_interval hcont1.integrableOn_Icc
  have hF2 : ContinuousOn (fun y ↦ ∫ ξ in y..l₂, H ξ * Real.exp (-q * ξ / a)) (Icc l₁ l₂) := by
    rw [← uIcc_of_le hl] at hcont2 ⊢
    exact intervalIntegral.continuousOn_primitive_interval_left hcont2.integrableOn_Icc
  have hS : ContinuousOn (fun y ↦ 1 / (2 * a ^ 2) *
      (Real.exp (q * y / a) * (∫ ξ in y..l₂, H ξ * Real.exp (-q * ξ / a)) -
       Real.exp (-q * y / a) * (∫ ξ in l₁..y, H ξ * Real.exp (q * ξ / a)))) (Icc l₁ l₂) :=
    continuousOn_const.mul
      (((Continuous.continuousOn (by fun_prop)).mul hF2).sub
       ((Continuous.continuousOn (by fun_prop)).mul hF1))
  exact hS.congr fun y _ ↦ (laplaceSourceKernelDeriv_split (a := a) (b := b) (p := p)).symm ▸ rfl

/-- Left endpoint relation `R_x(l₁) = (√(b + p) / a) * R(l₁)` when `l₁ ≤ l₂`. -/
theorem laplaceSourceKernelDeriv_left {a b p l₁ l₂ : ℝ} (ha : a ≠ 0) (hl : l₁ ≤ l₂)
    (hp : 0 < b + p) (H : ℝ → ℝ) :
    laplaceSourceKernelDeriv a b p l₁ l₂ H l₁ =
      (Real.sqrt (b + p) / a) * laplaceSourceKernel a b p l₁ l₂ H l₁ := by
  have hq : Real.sqrt (b + p) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  rw [laplaceSourceKernelDeriv_apply, laplaceSourceKernel_apply, intervalIntegral.integral_same,
    sub_zero, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
  rw [uIcc_of_le hl] at hξ
  rw [abs_of_nonneg (sub_nonneg.mpr hξ.1)]; field_simp [ha, hq]

/-- Right endpoint relation `R_x(l₂) = -(√(b + p) / a) * R(l₂)` when `l₁ ≤ l₂`. -/
theorem laplaceSourceKernelDeriv_right {a b p l₁ l₂ : ℝ} (ha : a ≠ 0) (hl : l₁ ≤ l₂)
    (hp : 0 < b + p) (H : ℝ → ℝ) :
    laplaceSourceKernelDeriv a b p l₁ l₂ H l₂ =
      -(Real.sqrt (b + p) / a) * laplaceSourceKernel a b p l₁ l₂ H l₂ := by
  have hq : Real.sqrt (b + p) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  rw [laplaceSourceKernelDeriv_apply, laplaceSourceKernel_apply, intervalIntegral.integral_same,
    zero_sub, mul_neg, neg_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  congr 1; refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
  rw [uIcc_of_le hl] at hξ
  rw [abs_of_nonpos (sub_nonpos.mpr hξ.2),
    show -(-(ξ - l₂)) * Real.sqrt (b + p) / a = -(l₂ - ξ) * Real.sqrt (b + p) / a by ring]
  field_simp [ha, hq]

/-- Second derivative of `laplaceSourceKernel` on `(l₁, l₂)`:
`HasDerivAt (laplaceSourceKernelDeriv a b p l₁ l₂ H) ((b + p) / a^2 * R(x) - H(x) / a^2) x`,
giving `-a^2 R''(x) + (b + p) R(x) = H(x)` for `x ∈ (l₁, l₂)`. -/
theorem hasDerivAt_laplaceSourceKernelDeriv {a b p l₁ l₂ : ℝ} (ha : a ≠ 0) (hp : 0 < b + p)
    {H : ℝ → ℝ} (hH : ContinuousOn H (Icc l₁ l₂)) {x : ℝ} (hx : x ∈ Ioo l₁ l₂) :
    HasDerivAt (laplaceSourceKernelDeriv a b p l₁ l₂ H)
      (((b + p) / a ^ 2) * laplaceSourceKernel a b p l₁ l₂ H x - H x / a ^ 2) x := by
  set q := Real.sqrt (b + p)
  have hq : 0 < q := Real.sqrt_pos.mpr hp
  have hl : l₁ ≤ l₂ := (hx.1.trans hx.2).le
  let F1 : ℝ → ℝ := fun y ↦ ∫ ξ in l₁..y, H ξ * Real.exp (q * ξ / a)
  let F2 : ℝ → ℝ := fun y ↦ ∫ ξ in y..l₂, H ξ * Real.exp (-q * ξ / a)
  let S : ℝ → ℝ := fun y ↦
    1 / (2 * a ^ 2) * (Real.exp (q * y / a) * F2 y - Real.exp (-q * y / a) * F1 y)
  have heq : S = laplaceSourceKernelDeriv a b p l₁ l₂ H :=
    funext fun y ↦ (laplaceSourceKernelDeriv_split (a := a) (b := b) (p := p)).symm
  have _ : Fact (x ∈ Icc l₁ l₂) := ⟨Ioo_subset_Icc_self hx⟩
  have hcont1 : ContinuousOn (fun ξ ↦ H ξ * Real.exp (q * ξ / a)) (Icc l₁ l₂) :=
    hH.mul (Continuous.continuousOn (by fun_prop))
  have hcont2 : ContinuousOn (fun ξ ↦ H ξ * Real.exp (-q * ξ / a)) (Icc l₁ l₂) :=
    hH.mul (Continuous.continuousOn (by fun_prop))
  have hF1 : HasDerivAt F1 (H x * Real.exp (q * x / a)) x :=
    (intervalIntegral.integral_hasDerivWithinAt_right
      ((hcont1.mono (uIcc_subset_Icc ⟨le_rfl, hl⟩ (Ioo_subset_Icc_self hx))).intervalIntegrable)
      (hcont1.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x)
      (hcont1 x (Ioo_subset_Icc_self hx))).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  have hF2 : HasDerivAt F2 (-(H x * Real.exp (-q * x / a))) x :=
    (intervalIntegral.integral_hasDerivWithinAt_left
      ((hcont2.mono (uIcc_subset_Icc (Ioo_subset_Icc_self hx) ⟨hl, le_rfl⟩)).intervalIntegrable)
      (hcont2.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x)
      (hcont2 x (Ioo_subset_Icc_self hx))).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  have he1 : HasDerivAt (fun y ↦ Real.exp (-q * y / a)) (Real.exp (-q * x / a) * (-q / a)) x :=
    ((((hasDerivAt_id x).const_mul (-q)).div_const a).congr_deriv (by ring)).exp
  have he2 : HasDerivAt (fun y ↦ Real.exp (q * y / a)) (Real.exp (q * x / a) * (q / a)) x :=
    ((((hasDerivAt_id x).const_mul q).div_const a).congr_deriv (by ring)).exp
  rw [← heq]
  refine (((he2.mul hF2).sub (he1.mul hF1)).const_mul (1 / (2 * a ^ 2))).congr_deriv ?_
  rw [laplaceSourceKernel_split hH (Ioo_subset_Icc_self hx)]
  have hq_eq : q = Real.sqrt (b + p) := rfl
  have hq2 : q ^ 2 = b + p := Real.sq_sqrt hp.le
  have hexp_mul : Real.exp (q * x / a) * Real.exp (-q * x / a) = 1 := by
    rw [← Real.exp_add, show q * x / a + -q * x / a = 0 by ring, Real.exp_zero]
  have hexp_mul' : Real.exp (-q * x / a) * Real.exp (q * x / a) = 1 := by
    rw [mul_comm]; exact hexp_mul
  dsimp [F1, F2]
  rw [← hq_eq, ← hq2]
  field_simp [ha, hq.ne']
  have hneg : Real.exp (-(q * x / a)) = Real.exp (-q * x / a) := by congr 1; ring
  rw [hneg]
  linear_combination -(a * H x) * hexp_mul - (a * H x) * hexp_mul'

/-- Second-order inhomogeneous ODE satisfied by `laplaceSourceKernel` on `(l₁, l₂)`:
`-a^2 R''(x) + (b + p) R(x) = H(x)`. -/
theorem ode_laplaceSourceKernel {a b p l₁ l₂ : ℝ} (ha : a ≠ 0) (hp : 0 < b + p)
    {H : ℝ → ℝ} (hH : ContinuousOn H (Icc l₁ l₂)) {x : ℝ} (hx : x ∈ Ioo l₁ l₂) :
    -(a ^ 2) * deriv (deriv (laplaceSourceKernel a b p l₁ l₂ H)) x +
      (b + p) * laplaceSourceKernel a b p l₁ l₂ H x = H x := by
  have hev : deriv (laplaceSourceKernel a b p l₁ l₂ H) =ᶠ[𝓝 x]
      laplaceSourceKernelDeriv a b p l₁ l₂ H := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact (hasDerivAt_laplaceSourceKernel ha hp hH hy).deriv
  rw [hev.deriv_eq, (hasDerivAt_laplaceSourceKernelDeriv ha hp hH hx).deriv]
  field_simp [ha]; ring

end LaplaceKernelRegularity

/-! ### 3. Green-identity derivation `(eq17)`/`(eq19)`/`(eq28)`, system `(eq22)`, and `(eq27)` -/

section OperationalBVPAndRecovery

private lemma deriv_sub_mul_exp {a q : ℝ} {U : ℝ → ℝ} {y : ℝ}
    (hU : HasDerivAt U (deriv U y) y) (hU' : HasDerivAt (deriv U) (deriv (deriv U) y) y) :
    HasDerivAt
      (fun ξ ↦ (deriv U ξ * Real.exp (q * ξ / a) - U ξ * (q / a) * Real.exp (q * ξ / a)))
      ((deriv (deriv U) y - (q / a) ^ 2 * U y) * Real.exp (q * y / a)) y := by
  have he : HasDerivAt (fun ξ ↦ Real.exp (q * ξ / a)) (Real.exp (q * y / a) * (q / a)) y :=
    ((((hasDerivAt_id y).const_mul q).div_const a).congr_deriv (by ring)).exp
  exact ((hU'.mul he).sub ((hU.mul_const (q / a)).mul he)).congr_deriv (by ring)

private lemma deriv_sub_mul_exp_neg {a q : ℝ} {U : ℝ → ℝ} {y : ℝ}
    (hU : HasDerivAt U (deriv U y) y) (hU' : HasDerivAt (deriv U) (deriv (deriv U) y) y) :
    HasDerivAt
      (fun ξ ↦ (deriv U ξ * Real.exp (-q * ξ / a) + U ξ * (q / a) * Real.exp (-q * ξ / a)))
      ((deriv (deriv U) y - (q / a) ^ 2 * U y) * Real.exp (-q * y / a)) y := by
  have he : HasDerivAt (fun ξ ↦ Real.exp (-q * ξ / a)) (Real.exp (-q * y / a) * (-q / a)) y :=
    ((((hasDerivAt_id y).const_mul (-q)).div_const a).congr_deriv (by ring)).exp
  exact ((hU'.mul he).add ((hU.mul_const (q / a)).mul he)).congr_deriv (by ring)

private lemma hasDerivAt_exp_sub_right (a q l₂ x : ℝ) :
    HasDerivAt (fun y ↦ Real.exp (-(l₂ - y) * q / a))
      (Real.exp (-(l₂ - x) * q / a) * (q / a)) x :=
  ((((hasDerivAt_const x l₂).sub (hasDerivAt_id x)).neg.mul_const q).div_const a).congr_deriv
    (by ring) |>.exp

private lemma hasDerivAt_exp_sub_left (a q l₁ x : ℝ) :
    HasDerivAt (fun y ↦ Real.exp (-(y - l₁) * q / a))
      (Real.exp (-(x - l₁) * q / a) * (-q / a)) x :=
  ((((hasDerivAt_id x).sub (hasDerivAt_const x l₁)).neg.mul_const q).div_const a).congr_deriv
    (by ring) |>.exp

/-- **Green-identity representation (forward theorem for `(eq17)`, `(eq22)`, `(eq28)`)**:
if `U` solves `IsLaplaceTwoPointBVP a b p l₁ l₂ α₁ β₁ α₂ β₂ g₁p g₂p H U` with `0 < b + p` and
`H` continuous on `[l₁, l₂]`, then:
1. `boundaryMatrix a b p l₁ l₂ α₁ β₁ α₂ β₂ *ᵥ boundaryVec l₁ l₂ U`
   `= boundaryRhs g₁p g₂p (R l₁) (R l₂)` (corrected `(eq22)`),
2. `∀ x ∈ Icc l₁ l₂, U x = operationalSol ... R x` (`(eq17)` / `(eq19)`), and
3. `∀ x ∈ Ioo l₁ l₂, deriv U x = operationalSolDeriv ... Rx x` (`(eq28)`). -/
theorem isLaplaceTwoPointBVP_implies_operationalSol
    {a b p l₁ l₂ α₁ β₁ α₂ β₂ g₁p g₂p : ℝ} {H U : ℝ → ℝ}
    (hU : IsLaplaceTwoPointBVP a b p l₁ l₂ α₁ β₁ α₂ β₂ g₁p g₂p H U)
    (hp : 0 < b + p) (hH : ContinuousOn H (Icc l₁ l₂)) :
    let R := laplaceSourceKernel a b p l₁ l₂ H
    let Rx := laplaceSourceKernelDeriv a b p l₁ l₂ H
    Matrix.mulVec (boundaryMatrix a b p l₁ l₂ α₁ β₁ α₂ β₂) (boundaryVec l₁ l₂ U) =
        boundaryRhs g₁p g₂p (R l₁) (R l₂) ∧
      (∀ x ∈ Icc l₁ l₂,
        U x = operationalSol a b p l₁ l₂ (U l₁) (deriv U l₁) (U l₂) (deriv U l₂) R x) ∧
      (∀ x ∈ Ioo l₁ l₂,
        deriv U x = operationalSolDeriv a b p l₁ l₂
          (U l₁) (deriv U l₁) (U l₂) (deriv U l₂) Rx x) := by
  intro R Rx
  rw [isLaplaceTwoPointBVP_iff] at hU
  rcases hU with ⟨ha, hl, _, _, hU_cont, hUx_cont, hU_diff, hode, hbc₁, hbc₂⟩
  set q := Real.sqrt (b + p)
  have hq : 0 < q := Real.sqrt_pos.mpr hp
  have hq_eq : q = Real.sqrt (b + p) := rfl
  have hq2 : q ^ 2 = b + p := Real.sq_sqrt hp.le
  have hq2' : a ^ 2 * (q / a) ^ 2 = b + p := by rw [div_pow, ← hq2]; field_simp [ha]
  have h_green_left : ∀ x ∈ Icc l₁ l₂,
      ∫ ξ in l₁..x, H ξ * Real.exp (q * ξ / a) =
        -(a ^ 2) * ((deriv U x - (q / a) * U x) * Real.exp (q * x / a) -
          (deriv U l₁ - (q / a) * U l₁) * Real.exp (q * l₁ / a)) := by
    intro x hx
    let F : ℝ → ℝ := fun ξ ↦
      -(a ^ 2) * (deriv U ξ * Real.exp (q * ξ / a) - U ξ * (q / a) * Real.exp (q * ξ / a))
    have hF_cont : ContinuousOn F (Icc l₁ x) := by
      have hsub : Icc l₁ x ⊆ Icc l₁ l₂ := Icc_subset_Icc_right hx.2
      exact continuousOn_const.mul
        (((hUx_cont.mono hsub).mul (Continuous.continuousOn (by fun_prop))).sub
         (((hU_cont.mono hsub).mul continuousOn_const).mul (Continuous.continuousOn (by fun_prop))))
    have hF_deriv : ∀ ξ ∈ Ioo l₁ x, HasDerivAt F (H ξ * Real.exp (q * ξ / a)) ξ := by
      intro ξ hξ
      have hξ' : ξ ∈ Ioo l₁ l₂ := ⟨hξ.1, hξ.2.trans_le hx.2⟩
      refine ((deriv_sub_mul_exp (hU_diff ξ (Ioo_subset_Icc_self hξ')).hasDerivAt
        (hode ξ hξ').1.hasDerivAt).const_mul (-(a ^ 2))).congr_deriv ?_
      calc -(a ^ 2) * ((deriv (deriv U) ξ - (q / a) ^ 2 * U ξ) * Real.exp (q * ξ / a))
        _ = (-(a ^ 2) * deriv (deriv U) ξ + (a ^ 2 * (q / a) ^ 2) * U ξ) *
              Real.exp (q * ξ / a) := by ring
        _ = H ξ * Real.exp (q * ξ / a) := by rw [hq2', (hode ξ hξ').2]
    have hint : IntervalIntegrable (fun ξ ↦ H ξ * Real.exp (q * ξ / a)) volume l₁ x :=
      ((hH.mono (uIcc_subset_Icc ⟨le_rfl, hl.le⟩ hx)).mul
        (Continuous.continuousOn (by fun_prop))).intervalIntegrable
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1 hF_cont hF_deriv hint]
    dsimp [F]; ring
  have h_green_right : ∀ x ∈ Icc l₁ l₂,
      ∫ ξ in x..l₂, H ξ * Real.exp (-q * ξ / a) =
        -(a ^ 2) * ((deriv U l₂ + (q / a) * U l₂) * Real.exp (-q * l₂ / a) -
          (deriv U x + (q / a) * U x) * Real.exp (-q * x / a)) := by
    intro x hx
    let G : ℝ → ℝ := fun ξ ↦
      -(a ^ 2) * (deriv U ξ * Real.exp (-q * ξ / a) + U ξ * (q / a) * Real.exp (-q * ξ / a))
    have hG_cont : ContinuousOn G (Icc x l₂) := by
      have hsub : Icc x l₂ ⊆ Icc l₁ l₂ := Icc_subset_Icc_left hx.1
      exact continuousOn_const.mul
        (((hUx_cont.mono hsub).mul (Continuous.continuousOn (by fun_prop))).add
         (((hU_cont.mono hsub).mul continuousOn_const).mul (Continuous.continuousOn (by fun_prop))))
    have hG_deriv : ∀ ξ ∈ Ioo x l₂, HasDerivAt G (H ξ * Real.exp (-q * ξ / a)) ξ := by
      intro ξ hξ
      have hξ' : ξ ∈ Ioo l₁ l₂ := ⟨hx.1.trans_lt hξ.1, hξ.2⟩
      refine ((deriv_sub_mul_exp_neg (hU_diff ξ (Ioo_subset_Icc_self hξ')).hasDerivAt
        (hode ξ hξ').1.hasDerivAt).const_mul (-(a ^ 2))).congr_deriv ?_
      calc -(a ^ 2) * ((deriv (deriv U) ξ - (q / a) ^ 2 * U ξ) * Real.exp (-q * ξ / a))
        _ = (-(a ^ 2) * deriv (deriv U) ξ + (a ^ 2 * (q / a) ^ 2) * U ξ) *
              Real.exp (-q * ξ / a) := by ring
        _ = H ξ * Real.exp (-q * ξ / a) := by rw [hq2', (hode ξ hξ').2]
    have hint : IntervalIntegrable (fun ξ ↦ H ξ * Real.exp (-q * ξ / a)) volume x l₂ :=
      ((hH.mono (uIcc_subset_Icc hx ⟨hl.le, le_rfl⟩)).mul
        (Continuous.continuousOn (by fun_prop))).intervalIntegrable
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.2 hG_cont hG_deriv hint]
    dsimp [G]; ring
  have h_op : ∀ x ∈ Icc l₁ l₂,
      U x = operationalSol a b p l₁ l₂ (U l₁) (deriv U l₁) (U l₂) (deriv U l₂) R x := by
    intro x hx
    have hR := laplaceSourceKernel_split (a := a) (b := b) (p := p) hH hx
    dsimp only [R]
    change U x = operationalSol a b p l₁ l₂ (U l₁) (deriv U l₁) (U l₂) (deriv U l₂)
      (laplaceSourceKernel a b p l₁ l₂ H) x
    rw [operationalSol_apply, hR, h_green_left x hx, h_green_right x hx]; dsimp only; rw [← hq_eq]
    have he1 : Real.exp (-q * x / a) * Real.exp (q * x / a) = 1 := by
      rw [← Real.exp_add, show -q * x / a + q * x / a = 0 by ring, Real.exp_zero]
    have he2 : Real.exp (q * x / a) * Real.exp (-q * x / a) = 1 := by rw [mul_comm]; exact he1
    have heL : Real.exp (-q * x / a) * Real.exp (q * l₁ / a) = Real.exp (-(x - l₁) * q / a) := by
      rw [← Real.exp_add]; congr 1; ring
    have heR : Real.exp (q * x / a) * Real.exp (-q * l₂ / a) = Real.exp (-(l₂ - x) * q / a) := by
      rw [← Real.exp_add]; congr 1; ring
    calc U x
      _ = (1 / (2 * q) * Real.exp (-(l₂ - x) * q / a) * (U l₂ * q + a * deriv U l₂) +
            1 / (2 * q) * Real.exp (-(x - l₁) * q / a) * (U l₁ * q - a * deriv U l₁)) +
          1 / (2 * a * q) *
            (-(a ^ 2) * ((deriv U x - q / a * U x) *
                (Real.exp (-q * x / a) * Real.exp (q * x / a)) -
              (deriv U l₁ - q / a * U l₁) * (Real.exp (-q * x / a) * Real.exp (q * l₁ / a))) +
             -(a ^ 2) * ((deriv U l₂ + q / a * U l₂) *
                (Real.exp (q * x / a) * Real.exp (-q * l₂ / a)) -
              (deriv U x + q / a * U x) * (Real.exp (q * x / a) * Real.exp (-q * x / a)))) := by
          rw [he1, he2, heL, heR]; field_simp [ha, hq.ne']; ring
      _ = _ := by ring
  refine ⟨?_, h_op, ?_⟩
  · ext i; fin_cases i
    · simpa [boundaryMatrix_apply, boundaryVec_apply, boundaryRhs_apply, Matrix.mulVec,
        dotProduct, Fin.sum_univ_four] using hbc₁
    · simpa [boundaryMatrix_apply, boundaryVec_apply, boundaryRhs_apply, Matrix.mulVec,
        dotProduct, Fin.sum_univ_four] using hbc₂
    · have h1 := h_op l₁ (left_mem_Icc.mpr hl.le)
      rw [operationalSol_apply] at h1; dsimp only at h1; rw [← hq_eq] at h1
      have hz : Real.exp (-(l₁ - l₁) * q / a) = 1 := by simp
      rw [hz, mul_one] at h1
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.isValue,
        boundaryMatrix_apply, boundaryVec_apply, boundaryRhs_apply, boundaryChi_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [← hq_eq]
      change 1 / 2 * U l₁ + a / (2 * q) * deriv U l₁ +
          -Real.exp (-(l₂ - l₁) * q / a) / 2 * U l₂ +
          -a * Real.exp (-(l₂ - l₁) * q / a) / (2 * q) * deriv U l₂ = R l₁
      have h1' := congrArg (fun z ↦ (2 * q) * z) h1
      field_simp [hq.ne'] at h1' ⊢
      linarith
    · have h2 := h_op l₂ (right_mem_Icc.mpr hl.le)
      rw [operationalSol_apply] at h2; dsimp only at h2; rw [← hq_eq] at h2
      have hz : Real.exp (-(l₂ - l₂) * q / a) = 1 := by simp
      rw [hz, mul_one] at h2
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.isValue,
        boundaryMatrix_apply, boundaryVec_apply, boundaryRhs_apply, boundaryChi_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [← hq_eq]
      change -Real.exp (-(l₂ - l₁) * q / a) / 2 * U l₁ +
          a * Real.exp (-(l₂ - l₁) * q / a) / (2 * q) * deriv U l₁ +
          1 / 2 * U l₂ + -a / (2 * q) * deriv U l₂ = R l₂
      have h2' := congrArg (fun z ↦ (2 * q) * z) h2
      field_simp [hq.ne'] at h2' ⊢
      linarith
  · intro x hx
    have h_op_ev : U =ᶠ[𝓝 x]
        operationalSol a b p l₁ l₂ (U l₁) (deriv U l₁) (U l₂) (deriv U l₂) R :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) fun y hy ↦
        h_op y (Ioo_subset_Icc_self hy)
    rw [h_op_ev.deriv_eq]
    have hR := hasDerivAt_laplaceSourceKernel ha hp hH hx
    have hop_deriv : HasDerivAt
        (operationalSol a b p l₁ l₂ (U l₁) (deriv U l₁) (U l₂) (deriv U l₂) R)
        (operationalSolDeriv a b p l₁ l₂ (U l₁) (deriv U l₁) (U l₂) (deriv U l₂) Rx x) x := by
      have hsum := (((hasDerivAt_exp_sub_right a q l₂ x).const_mul (1 / (2 * q))).mul_const
          (U l₂ * q + a * deriv U l₂)).add
        ((((hasDerivAt_exp_sub_left a q l₁ x).const_mul (1 / (2 * q))).mul_const
          (U l₁ * q - a * deriv U l₁))) |>.add hR
      refine hsum.congr_deriv ?_
      rw [operationalSolDeriv_apply]; dsimp only; rw [← hq_eq]
      dsimp only [Rx]; field_simp [ha, hq.ne']; ring
    exact hop_deriv.deriv

private lemma hasDerivAt_operationalSol_exp {a b p l₁ l₂ u₁ du₁ u₂ du₂ : ℝ} {R : ℝ → ℝ}
    {x : ℝ} (hR : HasDerivAt R (deriv R x) x) :
    let q := Real.sqrt (b + p)
    HasDerivAt (operationalSol a b p l₁ l₂ u₁ du₁ u₂ du₂ R)
      ((1 / (2 * q)) * (Real.exp (-(l₂ - x) * q / a) * (q / a)) * (u₂ * q + a * du₂) +
        (1 / (2 * q)) * (Real.exp (-(x - l₁) * q / a) * (-q / a)) * (u₁ * q - a * du₁) +
        deriv R x) x := by
  intro q
  have hU_eq : operationalSol a b p l₁ l₂ u₁ du₁ u₂ du₂ R = fun y ↦
      (1 / (2 * q)) * Real.exp (-(l₂ - y) * q / a) * (u₂ * q + a * du₂) +
        (1 / (2 * q)) * Real.exp (-(y - l₁) * q / a) * (u₁ * q - a * du₁) + R y :=
    funext fun y ↦ operationalSol_apply a b p l₁ l₂ u₁ du₁ u₂ du₂ R y
  rw [hU_eq]
  exact (((hasDerivAt_exp_sub_right a q l₂ x).const_mul (1 / (2 * q))).mul_const
      (u₂ * q + a * du₂)).add
    (((hasDerivAt_exp_sub_left a q l₁ x).const_mul (1 / (2 * q))).mul_const
      (u₁ * q - a * du₁)) |>.add hR

/-- Full two-sided `HasDerivAt` of `laplaceSourceKernel` at every point `x ∈ [l₁, l₂]` when
`a ≠ 0`, `l₁ < l₂`, `0 < b + p`, and `H` is continuous on `[l₁, l₂]`. At `l₁` and `l₂`, the
outside-interval branch matches `laplaceSourceKernelDeriv`. -/
theorem hasDerivAt_laplaceSourceKernel_of_mem_Icc {a b p l₁ l₂ : ℝ} (ha : a ≠ 0) (hl : l₁ < l₂)
    (hp : 0 < b + p) {H : ℝ → ℝ} (hH : ContinuousOn H (Icc l₁ l₂)) {x : ℝ}
    (hx : x ∈ Icc l₁ l₂) :
    HasDerivAt (laplaceSourceKernel a b p l₁ l₂ H)
      (laplaceSourceKernelDeriv a b p l₁ l₂ H x) x := by
  by_cases hIoo : x ∈ Ioo l₁ l₂
  · exact hasDerivAt_laplaceSourceKernel ha hp hH hIoo
  · have h_end : x = l₁ ∨ x = l₂ := by
      rcases eq_or_lt_of_le hx.1 with h1 | h1
      · exact Or.inl h1.symm
      · rcases eq_or_lt_of_le hx.2 with h2 | h2
        · exact Or.inr h2
        · exact False.elim (hIoo ⟨h1, h2⟩)
    set q := Real.sqrt (b + p)
    rcases h_end with hx1 | hx2
    · rw [hx1]
      have hIcc_deriv : HasDerivWithinAt (laplaceSourceKernel a b p l₁ l₂ H)
          (laplaceSourceKernelDeriv a b p l₁ l₂ H l₁) (Ici l₁) l₁ :=
        (hasDerivWithinAt_laplaceSourceKernel ha hl.le hp hH (left_mem_Icc.mpr hl.le))
          |>.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hl)
      have hIic_eq : EqOn (fun y ↦ Real.exp (q * y / a) *
            laplaceSourceKernel a b p l₁ l₂ H l₁ * Real.exp (-q * l₁ / a))
          (laplaceSourceKernel a b p l₁ l₂ H) (Iic l₁) := by
        intro y hy; dsimp only
        rw [laplaceSourceKernel_apply, laplaceSourceKernel_apply,
          ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_mul_const]
        refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
        rw [uIcc_of_le hl.le] at hξ
        rw [abs_of_nonneg (sub_nonneg.mpr (le_trans hy hξ.1)), abs_of_nonneg (sub_nonneg.mpr hξ.1)]
        have hexp : Real.exp (q * y / a) * Real.exp (-(ξ - l₁) * q / a) *
            Real.exp (-q * l₁ / a) = Real.exp (-(ξ - y) * q / a) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        calc Real.exp (q * y / a) *
              (H ξ / (2 * a * q) * Real.exp (-(ξ - l₁) * q / a)) * Real.exp (-q * l₁ / a)
          _ = H ξ / (2 * a * q) *
                (Real.exp (q * y / a) * Real.exp (-(ξ - l₁) * q / a) * Real.exp (-q * l₁ / a)) := by
              ring
          _ = H ξ / (2 * a * q) * Real.exp (-(ξ - y) * q / a) := by rw [hexp]
      have hlin : HasDerivAt (fun y ↦ Real.exp (q * y / a)) (Real.exp (q * l₁ / a) * (q / a)) l₁ :=
        ((((hasDerivAt_id l₁).const_mul q).div_const a).congr_deriv (by ring)).exp
      have hIic_deriv : HasDerivWithinAt (laplaceSourceKernel a b p l₁ l₂ H)
          (laplaceSourceKernelDeriv a b p l₁ l₂ H l₁) (Iic l₁) l₁ := by
        have hd := ((hlin.mul_const (laplaceSourceKernel a b p l₁ l₂ H l₁)).mul_const
          (Real.exp (-q * l₁ / a))).hasDerivWithinAt.congr_of_eventuallyEq_of_mem
          (hIic_eq.symm.eventuallyEq_of_mem self_mem_nhdsWithin) (mem_Iic.mpr le_rfl)
        refine hd.congr_deriv ?_
        rw [laplaceSourceKernelDeriv_left ha hl.le hp H]
        have he1 : Real.exp (q * l₁ / a) * Real.exp (-q * l₁ / a) = 1 := by
          rw [← Real.exp_add, show q * l₁ / a + -q * l₁ / a = 0 by ring, Real.exp_zero]
        linear_combination (q / a * laplaceSourceKernel a b p l₁ l₂ H l₁) * he1
      have hunion := hIic_deriv.union hIcc_deriv
      rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
    · rw [hx2]
      have hIcc_deriv : HasDerivWithinAt (laplaceSourceKernel a b p l₁ l₂ H)
          (laplaceSourceKernelDeriv a b p l₁ l₂ H l₂) (Iic l₂) l₂ :=
        (hasDerivWithinAt_laplaceSourceKernel ha hl.le hp hH (right_mem_Icc.mpr hl.le))
          |>.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE hl)
      have hIci_eq : EqOn (fun y ↦ Real.exp (-q * y / a) *
            laplaceSourceKernel a b p l₁ l₂ H l₂ * Real.exp (q * l₂ / a))
          (laplaceSourceKernel a b p l₁ l₂ H) (Ici l₂) := by
        intro y hy; dsimp only
        rw [laplaceSourceKernel_apply, laplaceSourceKernel_apply,
          ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_mul_const]
        refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
        rw [uIcc_of_le hl.le] at hξ
        rw [abs_of_nonpos (sub_nonpos.mpr (le_trans hξ.2 hy)), abs_of_nonpos (sub_nonpos.mpr hξ.2)]
        have hexp : Real.exp (-q * y / a) * Real.exp (-(-(ξ - l₂)) * q / a) *
            Real.exp (q * l₂ / a) = Real.exp (-(-(ξ - y)) * q / a) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        calc Real.exp (-q * y / a) *
              (H ξ / (2 * a * q) * Real.exp (-(-(ξ - l₂)) * q / a)) * Real.exp (q * l₂ / a)
          _ = H ξ / (2 * a * q) *
                (Real.exp (-q * y / a) * Real.exp (-(-(ξ - l₂)) * q / a) *
                  Real.exp (q * l₂ / a)) := by ring
          _ = H ξ / (2 * a * q) * Real.exp (-(-(ξ - y)) * q / a) := by rw [hexp]
      have hlin : HasDerivAt (fun y ↦ Real.exp (-q * y / a))
          (Real.exp (-q * l₂ / a) * (-q / a)) l₂ :=
        ((((hasDerivAt_id l₂).const_mul (-q)).div_const a).congr_deriv (by ring)).exp
      have hIci_deriv : HasDerivWithinAt (laplaceSourceKernel a b p l₁ l₂ H)
          (laplaceSourceKernelDeriv a b p l₁ l₂ H l₂) (Ici l₂) l₂ := by
        have hd := ((hlin.mul_const (laplaceSourceKernel a b p l₁ l₂ H l₂)).mul_const
          (Real.exp (q * l₂ / a))).hasDerivWithinAt.congr_of_eventuallyEq_of_mem
          (hIci_eq.symm.eventuallyEq_of_mem self_mem_nhdsWithin) (mem_Ici.mpr le_rfl)
        refine hd.congr_deriv ?_
        rw [laplaceSourceKernelDeriv_right ha hl.le hp H]
        have he1 : Real.exp (-q * l₂ / a) * Real.exp (q * l₂ / a) = 1 := by
          rw [← Real.exp_add, show -q * l₂ / a + q * l₂ / a = 0 by ring, Real.exp_zero]
        linear_combination -(q / a * laplaceSourceKernel a b p l₁ l₂ H l₂) * he1
      have hunion := hIcc_deriv.union hIci_deriv
      rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hunion

/-- **Converse / Exactness theorem for `(eq17)`, `(eq22)`, and `(eq28)`**:
given `a ≠ 0`, `l₁ < l₂`, `0 < b + p`, nondegenerate Robin coefficients `αᵢ^2 + βᵢ^2 ≠ 0`,
continuous `H` on `[l₁, l₂]`, and a solution `[u₁, du₁, u₂, du₂]` of the corrected `4 × 4`
boundary system `boundaryMatrix *ᵥ ![u₁, du₁, u₂, du₂] = boundaryRhs g₁p g₂p (R l₁) (R l₂)`,
`operationalSol ... R` matches `u₁, du₁, u₂, du₂` at endpoints, solves `IsLaplaceTwoPointBVP`,
and has derivative `operationalSolDeriv` on `[l₁, l₂]`. -/
theorem operationalSol_isLaplaceTwoPointBVP
    {a b p l₁ l₂ α₁ β₁ α₂ β₂ g₁p g₂p u₁ du₁ u₂ du₂ : ℝ} {H : ℝ → ℝ}
    (ha : a ≠ 0) (hl : l₁ < l₂) (hp : 0 < b + p)
    (h₁ : α₁ ^ 2 + β₁ ^ 2 ≠ 0) (h₂ : α₂ ^ 2 + β₂ ^ 2 ≠ 0)
    (hH : ContinuousOn H (Icc l₁ l₂))
    (hsys : Matrix.mulVec (boundaryMatrix a b p l₁ l₂ α₁ β₁ α₂ β₂) ![u₁, du₁, u₂, du₂] =
      boundaryRhs g₁p g₂p
        (laplaceSourceKernel a b p l₁ l₂ H l₁)
        (laplaceSourceKernel a b p l₁ l₂ H l₂)) :
    let R := laplaceSourceKernel a b p l₁ l₂ H
    let Rx := laplaceSourceKernelDeriv a b p l₁ l₂ H
    let U := operationalSol a b p l₁ l₂ u₁ du₁ u₂ du₂ R
    U l₁ = u₁ ∧ deriv U l₁ = du₁ ∧ U l₂ = u₂ ∧ deriv U l₂ = du₂ ∧
      IsLaplaceTwoPointBVP a b p l₁ l₂ α₁ β₁ α₂ β₂ g₁p g₂p H U ∧
      (∀ x ∈ Icc l₁ l₂, deriv U x = operationalSolDeriv a b p l₁ l₂ u₁ du₁ u₂ du₂ Rx x) := by
  intro R Rx U
  set q := Real.sqrt (b + p)
  have hq : 0 < q := Real.sqrt_pos.mpr hp
  have hq_eq : q = Real.sqrt (b + p) := rfl
  have hq2 : q ^ 2 = b + p := Real.sq_sqrt hp.le
  have hrow0 : α₁ * u₁ + β₁ * du₁ = g₁p := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four, boundaryMatrix_apply,
      boundaryRhs_apply] using congrFun hsys 0
  have hrow1 : α₂ * u₂ + β₂ * du₂ = g₂p := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four, boundaryMatrix_apply,
      boundaryRhs_apply] using congrFun hsys 1
  have hrow2 : 1 / 2 * u₁ + a / (2 * q) * du₁ +
      (-Real.exp (-(l₂ - l₁) * q / a) / 2) * u₂ +
      (-a * Real.exp (-(l₂ - l₁) * q / a) / (2 * q)) * du₂ = R l₁ := by
    dsimp only [R]
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four, boundaryMatrix_apply,
      boundaryRhs_apply, boundaryChi_apply, q] using congrFun hsys 2
  have hrow3 : (-Real.exp (-(l₂ - l₁) * q / a) / 2) * u₁ +
      (a * Real.exp (-(l₂ - l₁) * q / a) / (2 * q)) * du₁ +
      1 / 2 * u₂ + (-a / (2 * q)) * du₂ = R l₂ := by
    dsimp only [R]
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four, boundaryMatrix_apply,
      boundaryRhs_apply, boundaryChi_apply, q] using congrFun hsys 3
  have hU_deriv_all : ∀ x ∈ Icc l₁ l₂,
      HasDerivAt U (operationalSolDeriv a b p l₁ l₂ u₁ du₁ u₂ du₂ Rx x) x := by
    intro x hx
    have hR := hasDerivAt_laplaceSourceKernel_of_mem_Icc ha hl hp hH hx
    have hsum := hasDerivAt_operationalSol_exp (a := a) (b := b) (p := p) (l₁ := l₁) (l₂ := l₂)
      (u₁ := u₁) (du₁ := du₁) (u₂ := u₂) (du₂ := du₂)
      (hR.congr_deriv hR.deriv.symm)
    refine hsum.congr_deriv ?_
    rw [hR.deriv, operationalSolDeriv_apply]; dsimp only; rw [← hq_eq]
    field_simp [ha, hq.ne']; ring
  have hderiv_eq : ∀ x ∈ Icc l₁ l₂,
      deriv U x = operationalSolDeriv a b p l₁ l₂ u₁ du₁ u₂ du₂ Rx x :=
    fun x hx ↦ (hU_deriv_all x hx).deriv
  have hU_l₁ : U l₁ = u₁ := by
    dsimp only [U]
    rw [operationalSol_apply]; dsimp only; rw [← hq_eq]
    have hz : Real.exp (-(l₁ - l₁) * q / a) = 1 := by simp
    rw [hz, mul_one]
    have h1 := congrArg (fun z ↦ (2 * q) * z) hrow2
    field_simp [hq.ne'] at h1 ⊢; linarith
  have hU_l₂ : U l₂ = u₂ := by
    dsimp only [U]
    rw [operationalSol_apply]; dsimp only; rw [← hq_eq]
    have hz : Real.exp (-(l₂ - l₂) * q / a) = 1 := by simp
    rw [hz, mul_one]
    have h1 := congrArg (fun z ↦ (2 * q) * z) hrow3
    field_simp [hq.ne'] at h1 ⊢; linarith
  have hdU_l₁ : deriv U l₁ = du₁ := by
    rw [hderiv_eq l₁ (left_mem_Icc.mpr hl.le), operationalSolDeriv_apply]; dsimp only; rw [← hq_eq]
    have hz : Real.exp (-(l₁ - l₁) * q / a) = 1 := by simp
    rw [hz, mul_one]; dsimp only [Rx]
    rw [laplaceSourceKernelDeriv_left ha hl.le hp H, ← hq_eq]
    have hR1 : q * R l₁ = q * (1 / 2 * u₁ + a / (2 * q) * du₁ +
        (-Real.exp (-(l₂ - l₁) * q / a) / 2) * u₂ +
        (-a * Real.exp (-(l₂ - l₁) * q / a) / (2 * q)) * du₂) := by rw [← hrow2]
    rw [show q / a * R l₁ = (q * R l₁) / a by ring, hR1]
    field_simp [ha, hq.ne']; ring
  have hdU_l₂ : deriv U l₂ = du₂ := by
    rw [hderiv_eq l₂ (right_mem_Icc.mpr hl.le), operationalSolDeriv_apply]; dsimp only; rw [← hq_eq]
    have hz : Real.exp (-(l₂ - l₂) * q / a) = 1 := by simp
    rw [hz, mul_one]; dsimp only [Rx]
    rw [laplaceSourceKernelDeriv_right ha hl.le hp H, ← hq_eq]
    have hR2 : q * R l₂ = q * ((-Real.exp (-(l₂ - l₁) * q / a) / 2) * u₁ +
        (a * Real.exp (-(l₂ - l₁) * q / a) / (2 * q)) * du₁ + 1 / 2 * u₂ +
        (-a / (2 * q)) * du₂) := by rw [← hrow3]
    rw [show -(q / a) * R l₂ = -(q * R l₂) / a by ring, hR2]
    field_simp [ha, hq.ne']; ring
  refine ⟨hU_l₁, hdU_l₁, hU_l₂, hdU_l₂, ?_, hderiv_eq⟩
  have hU_cont : ContinuousOn U (Icc l₁ l₂) :=
    fun x hx ↦ (hU_deriv_all x hx).continuousAt.continuousWithinAt
  have hUx_cont : ContinuousOn (deriv U) (Icc l₁ l₂) := by
    have h_op_cont : ContinuousOn (operationalSolDeriv a b p l₁ l₂ u₁ du₁ u₂ du₂ Rx)
        (Icc l₁ l₂) :=
      ((continuousOn_const.mul (Continuous.continuousOn (by fun_prop))).mul continuousOn_const).sub
        ((continuousOn_const.mul (Continuous.continuousOn (by fun_prop))).mul continuousOn_const)
      |>.add (continuousOn_laplaceSourceKernelDeriv ha hl.le hp hH)
    exact h_op_cont.congr fun x hx ↦ hderiv_eq x hx
  refine isLaplaceTwoPointBVP_iff.mpr
    ⟨ha, hl, h₁, h₂, hU_cont, hUx_cont, fun x hx ↦ (hU_deriv_all x hx).differentiableAt,
      fun x hx ↦ ?_, ?_, ?_⟩
  · have h_ev : deriv U =ᶠ[𝓝 x] operationalSolDeriv a b p l₁ l₂ u₁ du₁ u₂ du₂ Rx :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) fun y hy ↦
        hderiv_eq y (Ioo_subset_Icc_self hy)
    have h_op_d2 := (((hasDerivAt_exp_sub_right a q l₂ x).const_mul (1 / (2 * a))).mul_const
        (u₂ * q + a * du₂)).sub
      (((hasDerivAt_exp_sub_left a q l₁ x).const_mul (1 / (2 * a))).mul_const
        (u₁ * q - a * du₁)) |>.add
      (hasDerivAt_laplaceSourceKernelDeriv ha hp hH hx)
    have h_op_eq : operationalSolDeriv a b p l₁ l₂ u₁ du₁ u₂ du₂ Rx = fun y ↦
        (1 / (2 * a)) * Real.exp (-(l₂ - y) * q / a) * (u₂ * q + a * du₂) -
          (1 / (2 * a)) * Real.exp (-(y - l₁) * q / a) * (u₁ * q - a * du₁) + Rx y :=
      funext fun y ↦ operationalSolDeriv_apply a b p l₁ l₂ u₁ du₁ u₂ du₂ Rx y
    have hd2 : HasDerivAt (deriv U)
        ((1 / (2 * a)) * (Real.exp (-(l₂ - x) * q / a) * (q / a)) * (u₂ * q + a * du₂) -
          (1 / (2 * a)) * (Real.exp (-(x - l₁) * q / a) * (-q / a)) * (u₁ * q - a * du₁) +
          ((b + p) / a ^ 2 * R x - H x / a ^ 2)) x := by
      rw [h_op_eq] at h_ev
      exact h_op_d2.congr_of_eventuallyEq h_ev
    refine ⟨hd2.differentiableAt, ?_⟩
    rw [hd2.deriv]; dsimp only [U]; rw [operationalSol_apply]; dsimp only; rw [← hq_eq, ← hq2]
    field_simp [ha]; ring
  · rw [hU_l₁, hdU_l₁, hrow0]
  · rw [hU_l₂, hdU_l₂, hrow1]

/-- Left boundary ratio `(eq23)`: when `b = 0`, `β₁ = 2 * a^2`, and `g₁p = 0`, if `U l₁ ≠ 0`
then `deriv U l₁ / U l₁ = -α₁ / (2 * a^2)`. -/
theorem laplace_robin_ratio_left {a p l₁ l₂ α₁ α₂ : ℝ} {φ U : ℝ → ℝ}
    (ha : a ≠ 0) (hU : IsHeatLaplaceTwoPointBVP a p l₁ l₂ α₁ α₂ φ U) (hUl₁ : U l₁ ≠ 0) :
    deriv U l₁ / U l₁ = -α₁ / (2 * a ^ 2) := by
  have hbc : α₁ * U l₁ + (2 * a ^ 2) * deriv U l₁ = 0 :=
    (isLaplaceTwoPointBVP_iff.mp (isHeatLaplaceTwoPointBVP_iff.mp hU)).2.2.2.2.2.2.2.2.1
  have h2a : (2 * a ^ 2 : ℝ) ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 ha)
  rw [div_eq_div_iff hUl₁ h2a]; linarith

/-- Corrected right boundary ratio `(eq24)`: when `b = 0`, `β₂ = 2 * a^2`, and `g₂p = 0`, if
`U l₂ ≠ 0` then `deriv U l₂ / U l₂ = -α₂ / (2 * a^2)` (correcting the denominator `U l₁` printed
in `(eq24)` of the source manuscript). -/
theorem laplace_robin_ratio_right {a p l₁ l₂ α₁ α₂ : ℝ} {φ U : ℝ → ℝ}
    (ha : a ≠ 0) (hU : IsHeatLaplaceTwoPointBVP a p l₁ l₂ α₁ α₂ φ U) (hUl₂ : U l₂ ≠ 0) :
    deriv U l₂ / U l₂ = -α₂ / (2 * a ^ 2) := by
  have hbc : α₂ * U l₂ + (2 * a ^ 2) * deriv U l₂ = 0 :=
    (isLaplaceTwoPointBVP_iff.mp (isHeatLaplaceTwoPointBVP_iff.mp hU)).2.2.2.2.2.2.2.2.2
  have h2a : (2 * a ^ 2 : ℝ) ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 ha)
  rw [div_eq_div_iff hUl₂ h2a]; linarith

/-- **Time-domain Hopf–Cole Laplace recovery `(eq27)` via Lerch's uniqueness theorem**:
if `u`, `ux` and reference profiles `u'`, `ux'` are continuous in `t ∈ (0, ∞)` at `x`,
have integrable Laplace weights at `p₀`, and satisfy matching `realLaplaceTransform` identities
for all `p ≥ p₀`, then `u x t = u' x t` and `ux x t = ux' x t` for all `t > 0`, and consequently
`hopfColeLaplaceRatio a u ux x t = -2 * a^2 * ux' x t / u' x t = coleHopfTransform (a^2) u' x t`
whenever `deriv (u' · t) x = ux' x t`. -/
theorem hopfColeLaplaceRatio_eq_of_laplace_eq {a p₀ : ℝ} {u ux u' ux' : ℝ → ℝ → ℝ}
    {U Ux : ℝ → ℝ} {x : ℝ}
    (hu_cont : ContinuousOn (fun t ↦ u x t) (Ioi 0))
    (hu'_cont : ContinuousOn (fun t ↦ u' x t) (Ioi 0))
    (hux_cont : ContinuousOn (fun t ↦ ux x t) (Ioi 0))
    (hux'_cont : ContinuousOn (fun t ↦ ux' x t) (Ioi 0))
    (hu_int : IntegrableOn (fun t ↦ Real.exp (-(p₀ * t)) * u x t) (Ioi 0))
    (hu'_int : IntegrableOn (fun t ↦ Real.exp (-(p₀ * t)) * u' x t) (Ioi 0))
    (hux_int : IntegrableOn (fun t ↦ Real.exp (-(p₀ * t)) * ux x t) (Ioi 0))
    (hux'_int : IntegrableOn (fun t ↦ Real.exp (-(p₀ * t)) * ux' x t) (Ioi 0))
    (hU : ∀ p ≥ p₀, LaplaceTransform.realLaplaceTransform (u x) p = U p)
    (hU' : ∀ p ≥ p₀, LaplaceTransform.realLaplaceTransform (u' x) p = U p)
    (hUx : ∀ p ≥ p₀, LaplaceTransform.realLaplaceTransform (ux x) p = Ux p)
    (hUx' : ∀ p ≥ p₀, LaplaceTransform.realLaplaceTransform (ux' x) p = Ux p) :
    (∀ t ∈ Ioi (0 : ℝ), u x t = u' x t ∧ ux x t = ux' x t) ∧
      (∀ t ∈ Ioi (0 : ℝ),
        hopfColeLaplaceRatio a u ux x t = -2 * a ^ 2 * ux' x t / u' x t) ∧
      (∀ t ∈ Ioi (0 : ℝ), deriv (fun y ↦ u' y t) x = ux' x t →
        hopfColeLaplaceRatio a u ux x t = TauCeti.PDE.coleHopfTransform (a ^ 2) u' x t) := by
  have hu_eq : EqOn (u x) (u' x) (Ioi 0) :=
    eq_of_laplace_eq_of_continuousOn hu_cont hu'_cont hu_int hu'_int fun p hp ↦ by
      have h := (hU p hp).trans (hU' p hp).symm
      simpa only [LaplaceTransform.realLaplaceTransform_def, neg_mul] using h
  have hux_eq : EqOn (ux x) (ux' x) (Ioi 0) :=
    eq_of_laplace_eq_of_continuousOn hux_cont hux'_cont hux_int hux'_int fun p hp ↦ by
      have h := (hUx p hp).trans (hUx' p hp).symm
      simpa only [LaplaceTransform.realLaplaceTransform_def, neg_mul] using h
  refine ⟨fun t ht ↦ ⟨hu_eq ht, hux_eq ht⟩, fun t ht ↦ ?_, fun t ht hdx ↦ ?_⟩
  · rw [hopfColeLaplaceRatio_apply, hu_eq ht, hux_eq ht]
  · rw [hopfColeLaplaceRatio_apply, TauCeti.PDE.coleHopfTransform_apply, hu_eq ht, hux_eq ht, hdx]

end OperationalBVPAndRecovery

end Papers.arxiv_2409_19240
