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

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# Heat Kernel Scaling and Pointwise Lévy–Itô Convolution Identities

Anisotropic scaling `(2.2)`, pointwise Fourier–Fubini convolution and
iterated-derivative convolution formulas, and
the half-time Markov shear convolution for Haojie Hou and Xicheng Zhang, *"Heat kernel estimates
for nonlocal kinetic operators"* (`arXiv:2410.18614`), proved in Lean with standard Lean axioms.

## Main declarations

* **Anisotropic scaling**: `kineticHeatKernel_scaled`.
* **Pointwise Fourier–Fubini convolutions**:
  `iteratedFDeriv_kineticHeatKernel_conv_measure`, `kineticHeatKernel_conv_measure`,
  `kineticHeatKernel_eq_expect_smallJumpDensity`,
  `iteratedFDeriv_kineticHeatKernel_eq_expect_smallJumpDensity`,
  `smallJumpDensity_eq_expect_split_radius_const_one`,
  `iteratedFDeriv_smallJumpDensity_eq_expect_split_kernel`,
  `smallJumpDensity_eq_expect_split_kernel`, `smallJumpDensity_one_eq_half_time_conv`.

## Source correspondence

* `Heat-Kernel-Estimate-11.18.tex`:
  * Section 2: `\label{Scaling}` `(2.2)`, and
    the half-time Markov shear convolution in Lemma 2.5.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal FourierTransform Nat NNReal Real RealInnerProductSpace Topology

namespace Papers.arxiv_2410_18614

open scoped Papers.arxiv_2410_18614

section ScalingAndConvolutions

variable {d : ℕ}
local notation "Ed" => EuclideanSpace ℝ (Fin d)

/-! ### Anisotropic scaling `(2.2)` -/

/-- **Anisotropic scaling of `kineticHeatKernel` (`\label{Scaling}`, equation `(2.2)`)**:
$p_{\lambda t}^\nu(z) = \lambda^{-(2/\alpha + 1)d} p_t^{\nu_\lambda}(\mathbb{T}_\lambda^\alpha z)$
for all $\lambda > 0$, $t > 0$, and $z \in \mathbb{R}^{2d}$. -/
theorem kineticHeatKernel_scaled (hd : 1 ≤ d) {α lam : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (hlam : 0 < lam) {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ) {t : ℝ} (ht : 0 < t)
    (z : PhaseSpace d) :
    kineticHeatKernel (stableLikeLevyMeasure α κ) (lam * t) z =
      lam ^ (-((2 / α + 1) * (d : ℝ))) *
        kineticHeatKernel (stableLikeLevyMeasure α (scaledKernel α lam κ)) t
          (kineticScale α lam z) := by
  let hκ_sc := isStableLikeKernel_scaledKernel (α := α) hlam hκ
  let ν := stableLikeLevyMeasure α κ
  let ν_sc := stableLikeLevyMeasure α (scaledKernel α lam κ)
  have hν := isLevyMeasure_stableLikeLevyMeasure hd hα0 hα2 hκ
  have hν_sc := isLevyMeasure_stableLikeLevyMeasure hd hα0 hα2 hκ_sc
  let F : PhaseSpace d → ℂ := fun w ↦
    Complex.exp (-Complex.I * (⟪w, z⟫ : ℂ)) *
      Complex.exp (-kineticFourierExponent ν (lam * t) w)
  have hF_int : Integrable F volume := by
    refine (integrable_cexp_neg_kineticFourierExponent hd hα0 hα2 hκ zero_lt_one le_rfl hν
      (Measure.restrict_le_self.trans
        (by rw [smallJumpMeasure0_def]; exact Measure.restrict_le_self))
      (mul_pos hlam ht)).norm.mono'
      (((Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_id.inner continuous_const)))).mul
        (Complex.continuous_exp.comp (continuous_kineticFourierExponent hν (lam * t)).neg))
        |>.measurable.aestronglyMeasurable)
      (ae_of_all _ fun w ↦ by
        change ‖Complex.exp (-Complex.I * (⟪w, z⟫ : ℂ)) *
            Complex.exp (-kineticFourierExponent ν (lam * t) w)‖ ≤ _
        rw [norm_mul, show -Complex.I * (⟪w, z⟫ : ℂ) = ((-⟪w, z⟫ : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul])
  let G : PhaseSpace d → ℂ := fun w' ↦
    Complex.exp (-Complex.I * (⟪w', kineticScale α lam z⟫ : ℂ)) *
      Complex.exp (-kineticFourierExponent ν_sc t w')
  have hG_int : Integrable G volume := by
    refine (integrable_cexp_neg_kineticFourierExponent hd hα0 hα2 hκ_sc zero_lt_one le_rfl hν_sc
      (Measure.restrict_le_self.trans
        (by rw [smallJumpMeasure0_def]; exact Measure.restrict_le_self))
      ht).norm.mono'
      (((Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_id.inner continuous_const)))).mul
        (Complex.continuous_exp.comp (continuous_kineticFourierExponent hν_sc t).neg))
        |>.measurable.aestronglyMeasurable)
      (ae_of_all _ fun w' ↦ by
        change ‖Complex.exp (-Complex.I * (⟪w', kineticScale α lam z⟫ : ℂ)) *
            Complex.exp (-kineticFourierExponent ν_sc t w')‖ ≤ _
        rw [norm_mul, show -Complex.I * (⟪w', kineticScale α lam z⟫ : ℂ) =
          ((-⟪w', kineticScale α lam z⟫ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, one_mul])
  have hFG : ∀ w' : PhaseSpace d, F (kineticScale α lam w') = G w' := fun w' ↦ by
    have hinner : ⟪kineticScale α lam w', z⟫ = ⟪w', kineticScale α lam z⟫ := by
      rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
      simp only [kineticScale_def, phaseVec_def, real_inner_smul_left, real_inner_smul_right,
        phasePos_def, phaseVel_def]
    have hexp_eq : kineticFourierExponent ν (lam * t) (kineticScale α lam w') =
        kineticFourierExponent ν_sc t w' := by
      rw [kineticFourierExponent_def, kineticFourierExponent_def]
      have hsub := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := t)
        (f := fun u ↦ kineticLevyExponent ν
          (u • phasePos (kineticScale α lam w') + phaseVel (kineticScale α lam w'))) hlam.ne'
      rw [mul_zero] at hsub
      have hsub' : ∫ x in (0 : ℝ)..lam * t,
          kineticLevyExponent ν
            (x • phasePos (kineticScale α lam w') + phaseVel (kineticScale α lam w')) =
          (lam : ℂ) * ∫ x in (0 : ℝ)..t,
            kineticLevyExponent ν
              ((lam * x) • phasePos (kineticScale α lam w') +
                phaseVel (kineticScale α lam w')) := by
        rw [hsub, Complex.real_smul, Complex.ofReal_inv,
          mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 hlam.ne')]
      rw [hsub', ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [kineticLevyExponent_scaled hd hα0 hα2 hlam hκ]
      congr 1
      simp only [phasePos_kineticScale, phaseVel_kineticScale, smul_add, smul_smul]
      have hc1 : lam ^ (1 / α) * (lam * s * lam ^ (-(1 / α) - 1)) = s := by
        calc lam ^ (1 / α) * (lam * s * lam ^ (-(1 / α) - 1))
            = s * (lam ^ (1 / α) * lam ^ (1 : ℝ) * lam ^ (-(1 / α) - 1)) := by
              rw [Real.rpow_one]; ring
          _ = s * lam ^ (1 / α + 1 + (-(1 / α) - 1)) := by
              rw [← Real.rpow_add hlam, ← Real.rpow_add hlam]
          _ = s := by
              rw [show (1 / α : ℝ) + 1 + (-(1 / α) - 1) = 0 by ring, Real.rpow_zero, mul_one]
      have hc2 : lam ^ (1 / α) * lam ^ (-(1 / α)) = 1 := by
        rw [← Real.rpow_add hlam, add_neg_cancel, Real.rpow_zero]
      rw [hc1, hc2, one_smul]
    change Complex.exp (-Complex.I * (⟪kineticScale α lam w', z⟫ : ℂ)) *
        Complex.exp (-kineticFourierExponent ν (lam * t) (kineticScale α lam w')) =
      Complex.exp (-Complex.I * (⟪w', kineticScale α lam z⟫ : ℂ)) *
        Complex.exp (-kineticFourierExponent ν_sc t w')
    rw [hinner, hexp_eq]
  let r₁ : ℝ := lam ^ (-(1 / α) - 1)
  let r₂ : ℝ := lam ^ (-(1 / α))
  have hr₁ : 0 < r₁ := Real.rpow_pos_of_pos hlam _
  have hr₂ : 0 < r₂ := Real.rpow_pos_of_pos hlam _
  have hjac : ∫ w : PhaseSpace d, F w =
      (lam ^ (-((2 / α + 1) * (d : ℝ))) : ℝ) • ∫ w' : PhaseSpace d, G w' := by
    rw [integral_phaseSpace_eq hF_int, integral_phaseSpace_eq hG_int]
    have hstep1 : ∀ ξ : Ed, ∫ η : Ed, F (phaseVec ξ η) =
        r₂ ^ d • ∫ η' : Ed, F (phaseVec ξ (r₂ • η')) := fun ξ ↦ by
      have hs := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure Ed)
        (fun η ↦ F (phaseVec ξ η)) (inv_nonneg.2 hr₂.le)
      rw [finrank_euclideanSpace_fin, inv_inv] at hs
      have := congrArg ((r₂ ^ d : ℝ) • ·) hs
      rw [smul_smul, inv_pow, mul_inv_cancel₀ (pow_ne_zero d hr₂.ne'), one_smul] at this
      exact this.symm
    simp_rw [hstep1, integral_smul]
    have hstep2 : ∫ ξ : Ed, ∫ η' : Ed, F (phaseVec ξ (r₂ • η')) =
        r₁ ^ d • ∫ ξ' : Ed, ∫ η' : Ed, F (phaseVec (r₁ • ξ') (r₂ • η')) := by
      have hs := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure Ed)
        (fun ξ ↦ ∫ η' : Ed, F (phaseVec ξ (r₂ • η'))) (inv_nonneg.2 hr₁.le)
      rw [finrank_euclideanSpace_fin, inv_inv] at hs
      have := congrArg ((r₁ ^ d : ℝ) • ·) hs
      rw [smul_smul, inv_pow, mul_inv_cancel₀ (pow_ne_zero d hr₁.ne'), one_smul] at this
      exact this.symm
    rw [hstep2, smul_smul]
    have hprod_r : r₂ ^ d * r₁ ^ d = lam ^ (-((2 / α + 1) * (d : ℝ))) := by
      dsimp [r₁, r₂]
      rw [← Real.rpow_natCast (lam ^ (-(1 / α))) d,
        ← Real.rpow_natCast (lam ^ (-(1 / α) - 1)) d,
        ← Real.rpow_mul hlam.le, ← Real.rpow_mul hlam.le, ← Real.rpow_add hlam]
      congr 1; ring
    rw [hprod_r]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun ξ' ↦ integral_congr_ae (ae_of_all _ fun η' ↦ ?_))
    dsimp only
    have hsc : kineticScale α lam (phaseVec ξ' η') = phaseVec (r₁ • ξ') (r₂ • η') := by
      rw [kineticScale_phaseVec]
    rw [← hsc]
    exact hFG (phaseVec ξ' η')
  rw [kineticHeatKernel_eq_fourier_integral, kineticHeatKernel_eq_fourier_integral]
  change ((2 * Real.pi) ^ (2 * d))⁻¹ * (∫ w : PhaseSpace d, F w).re =
    lam ^ (-((2 / α + 1) * (d : ℝ))) *
      (((2 * Real.pi) ^ (2 * d))⁻¹ * (∫ w' : PhaseSpace d, G w').re)
  rw [hjac, Complex.smul_re, smul_eq_mul]
  ring

/-! ### Pointwise Fourier–Fubini convolution and derivative identities -/

/-- **General pointwise Fourier–Fubini iterated-derivative convolution formula**: if
$\phi_{\nu_3}(t, w) = \phi_{\nu_1}(t, w) + \varphi_2(w)$ where $\mathrm{charFun}\,\mu_2(w) =
\exp(-\varphi_2(w))$ for a finite measure $\mu_2$, then for every $j \in \mathbb{N}$ and every
$z \in \mathbb{R}^{2d}$,
$\nabla^j p_t^{\nu_3}(z) = \int_{\mathbb{R}^{2d}} \nabla^j p_t^{\nu_1}(z - y)\,\mu_2(\mathrm{d}y)$,
and $y \mapsto \nabla^j p_t^{\nu_1}(z - y)$ is $\mu_2$-integrable. -/
theorem iteratedFDeriv_kineticHeatKernel_conv_measure {μ₂ : Measure (PhaseSpace d)}
    [IsFiniteMeasure μ₂] {ν₁ ν₃ : Measure Ed} {t : ℝ} {φ₂ : PhaseSpace d → ℂ}
    (hν₁ : IsLevyMeasure ν₁) (hν₃ : IsLevyMeasure ν₃)
    (hint₁ : ∀ m : ℕ, Integrable (fun w : PhaseSpace d ↦
      ‖w‖ ^ m * ‖Complex.exp (-kineticFourierExponent ν₁ t w)‖) volume)
    (hchar₂ : ∀ w : PhaseSpace d, charFun μ₂ w = Complex.exp (-φ₂ w))
    (hsum : ∀ w : PhaseSpace d,
      kineticFourierExponent ν₃ t w = kineticFourierExponent ν₁ t w + φ₂ w)
    (j : ℕ) (z : PhaseSpace d) :
    Integrable (fun y : PhaseSpace d ↦ iteratedFDeriv ℝ j (kineticHeatKernel ν₁ t) (z - y)) μ₂ ∧
      iteratedFDeriv ℝ j (kineticHeatKernel ν₃ t) z =
        ∫ y : PhaseSpace d, iteratedFDeriv ℝ j (kineticHeatKernel ν₁ t) (z - y) ∂μ₂ := by
  let F₁ : PhaseSpace d → ℂ := fun v ↦
    Complex.exp (-kineticFourierExponent ν₁ t ((2 * Real.pi) • v))
  let F₃ : PhaseSpace d → ℂ := fun v ↦
    Complex.exp (-kineticFourierExponent ν₃ t ((2 * Real.pi) • v))
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hF₁_cont : Continuous F₁ :=
    Complex.continuous_exp.comp
      ((continuous_kineticFourierExponent hν₁ t).comp (continuous_const_smul _)).neg
  have hF₃_cont : Continuous F₃ :=
    Complex.continuous_exp.comp
      ((continuous_kineticFourierExponent hν₃ t).comp (continuous_const_smul _)).neg
  have hF₁_mom : ∀ (n : ℕ), n ≤ (⊤ : ℕ∞) → Integrable (fun v ↦ ‖v‖ ^ n * ‖F₁ v‖) volume := by
    intro n _
    have hn := (hint₁ n).comp_smul h2pi_pos.ne'
    refine (hn.const_mul ((2 * Real.pi) ^ n)⁻¹).congr (ae_of_all _ fun v ↦ ?_)
    change ((2 * Real.pi) ^ n)⁻¹ * (‖(2 * Real.pi) • v‖ ^ n * ‖F₁ v‖) = ‖v‖ ^ n * ‖F₁ v‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos h2pi_pos]
    have hpow2pi : (2 * Real.pi * ‖v‖) ^ n = (2 * Real.pi) ^ n * ‖v‖ ^ n := mul_pow _ _ n
    rw [hpow2pi, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero n h2pi_pos.ne'), one_mul]
  have hF₃_eq : ∀ v : PhaseSpace d, F₃ v = F₁ v * charFun μ₂ ((2 * Real.pi) • v) := fun v ↦ by
    dsimp [F₃, F₁]
    rw [hsum ((2 * Real.pi) • v), neg_add, Complex.exp_add, hchar₂ ((2 * Real.pi) • v)]
  have hcf_le : ∀ v : PhaseSpace d, ‖charFun μ₂ ((2 * Real.pi) • v)‖ ≤ μ₂.real univ :=
    fun v ↦ norm_charFun_le _
  have hF₃_mom : ∀ (n : ℕ), n ≤ (⊤ : ℕ∞) → Integrable (fun v ↦ ‖v‖ ^ n * ‖F₃ v‖) volume := by
    intro n hn
    refine ((hF₁_mom n hn).const_mul (μ₂.real univ)).mono'
      ((continuous_norm.measurable.pow_const n).mul hF₃_cont.norm.measurable).aestronglyMeasurable
      (ae_of_all _ fun v ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg v) n) (norm_nonneg _)), hF₃_eq v,
      norm_mul]
    calc ‖v‖ ^ n * (‖F₁ v‖ * ‖charFun μ₂ ((2 * Real.pi) • v)‖)
        ≤ ‖v‖ ^ n * (‖F₁ v‖ * μ₂.real univ) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hcf_le v) (norm_nonneg _)) (pow_nonneg (norm_nonneg v) n)
      _ = μ₂.real univ * (‖v‖ ^ n * ‖F₁ v‖) := by ring
  have hk₁_smooth : ContDiff ℝ (⊤ : ℕ∞) (kineticHeatKernel ν₁ t) := by
    rw [kineticHeatKernel_eq_re_fourier]
    exact Complex.reCLM.contDiff.comp (Real.contDiff_fourier (N := (⊤ : ℕ∞)) hF₁_mom)
  have hk₁_bdd : ∀ y : PhaseSpace d,
      ‖iteratedFDeriv ℝ j (kineticHeatKernel ν₁ t) (z - y)‖ ≤
        (2 * Real.pi) ^ j * ∫ v : PhaseSpace d, ‖v‖ ^ j * ‖F₁ v‖ := fun y ↦ by
    have hiter₁ : iteratedFDeriv ℝ j (kineticHeatKernel ν₁ t) (z - y) =
        Complex.reCLM.compContinuousMultilinearMap
          (iteratedFDeriv ℝ j (𝓕 F₁) (z - y)) := by
      rw [kineticHeatKernel_eq_re_fourier]
      exact Complex.reCLM.iteratedFDeriv_comp_left
        ((Real.contDiff_fourier (N := (⊤ : ℕ∞)) hF₁_mom).contDiffAt)
        (WithTop.coe_le_coe.2 le_top)
    rw [hiter₁]
    have hre_norm : ‖Complex.reCLM‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun c ↦ by
        simpa using Complex.abs_re_le_norm c
    calc ‖Complex.reCLM.compContinuousMultilinearMap (iteratedFDeriv ℝ j (𝓕 F₁) (z - y))‖
        ≤ 1 * ‖iteratedFDeriv ℝ j (𝓕 F₁) (z - y)‖ :=
          (Complex.reCLM.norm_compContinuousMultilinearMap_le _).trans
            (mul_le_mul_of_nonneg_right hre_norm (norm_nonneg _))
      _ = ‖𝓕 (fun v ↦ VectorFourier.fourierPowSMulRight (innerSL ℝ) F₁ v j) (z - y)‖ := by
          rw [one_mul, Real.iteratedFDeriv_fourier hF₁_mom
            (hF₁_cont.comp_aestronglyMeasurable measurable_id.aestronglyMeasurable) le_top]
      _ ≤ ∫ v : PhaseSpace d, ‖VectorFourier.fourierPowSMulRight (innerSL ℝ) F₁ v j‖ :=
          Real.norm_fourier_le_integral_norm _ _
      _ ≤ ∫ v : PhaseSpace d, (2 * Real.pi) ^ j * (‖v‖ ^ j * ‖F₁ v‖) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
            ((hF₁_mom j le_top).const_mul _) (ae_of_all _ fun v ↦ ?_)
          calc ‖VectorFourier.fourierPowSMulRight (innerSL ℝ) F₁ v j‖
              ≤ (2 * Real.pi * ‖innerSL (E := PhaseSpace d) ℝ‖) ^ j * ‖v‖ ^ j * ‖F₁ v‖ :=
                VectorFourier.norm_fourierPowSMulRight_le (innerSL ℝ) F₁ v j
            _ ≤ (2 * Real.pi * 1) ^ j * ‖v‖ ^ j * ‖F₁ v‖ := by
                gcongr; exact norm_innerSL_le _
            _ = (2 * Real.pi) ^ j * (‖v‖ ^ j * ‖F₁ v‖) := by ring
      _ = (2 * Real.pi) ^ j * ∫ v : PhaseSpace d, ‖v‖ ^ j * ‖F₁ v‖ := integral_const_mul _ _
  have hint_iter_μ₂ : Integrable
      (fun y : PhaseSpace d ↦ iteratedFDeriv ℝ j (kineticHeatKernel ν₁ t) (z - y)) μ₂ :=
    Integrable.of_bound
      ((hk₁_smooth.continuous_iteratedFDeriv (WithTop.coe_le_coe.2 le_top))
        |>.comp_aestronglyMeasurable (measurable_const.sub measurable_id).aestronglyMeasurable)
      ((2 * Real.pi) ^ j * ∫ v : PhaseSpace d, ‖v‖ ^ j * ‖F₁ v‖)
      (ae_of_all _ hk₁_bdd)
  refine ⟨hint_iter_μ₂, ?_⟩
  ext m
  rw [ContinuousMultilinearMap.integral_apply hint_iter_μ₂ m]
  have hiter_eval : ∀ (ν : Measure Ed) (F : PhaseSpace d → ℂ)
      (hF_m : ∀ (n : ℕ), n ≤ (⊤ : ℕ∞) → Integrable (fun v ↦ ‖v‖ ^ n * ‖F v‖) volume)
      (hF_c : Continuous F)
      (hF_def : F = fun v ↦ Complex.exp (-kineticFourierExponent ν t ((2 * Real.pi) • v)))
      (x : PhaseSpace d),
      iteratedFDeriv ℝ j (kineticHeatKernel ν t) x m =
        (∫ v : PhaseSpace d, Complex.exp (↑(-2 * Real.pi * ⟪v, x⟫) * Complex.I) *
          ((-(2 * Real.pi * Complex.I)) ^ j * (∏ i : Fin j, (⟪v, m i⟫ : ℂ)) * F v)).re := by
    intro ν F hF_m hF_c hF_def x
    have hk_eq : kineticHeatKernel ν t = fun x' ↦ Complex.reCLM (𝓕 F x') := by
      rw [kineticHeatKernel_eq_re_fourier, hF_def]
    have h1 : iteratedFDeriv ℝ j (kineticHeatKernel ν t) x =
        Complex.reCLM.compContinuousMultilinearMap (iteratedFDeriv ℝ j (𝓕 F) x) := by
      rw [hk_eq]
      exact Complex.reCLM.iteratedFDeriv_comp_left
        ((Real.contDiff_fourier (N := (⊤ : ℕ∞)) hF_m).contDiffAt)
        (WithTop.coe_le_coe.2 le_top)
    have hpow_int : Integrable
        (fun v : PhaseSpace d ↦ VectorFourier.fourierPowSMulRight (innerSL ℝ) F v j) volume := by
      refine ((hF_m j le_top).const_mul ((2 * Real.pi * ‖innerSL (E := PhaseSpace d) ℝ‖) ^ j))
        |>.mono'
        ((hF_c.fourierPowSMulRight (innerSL ℝ) j).comp_aestronglyMeasurable
          measurable_id.aestronglyMeasurable)
        (ae_of_all _ fun v ↦ ?_)
      exact (VectorFourier.norm_fourierPowSMulRight_le (innerSL ℝ) F v j).trans_eq (by ring)
    rw [h1]
    change (iteratedFDeriv ℝ j (𝓕 F) x m).re = _
    rw [Real.iteratedFDeriv_fourier hF_m
      (hF_c.comp_aestronglyMeasurable measurable_id.aestronglyMeasurable) le_top]
    have hm_apply := Real.fourierIntegral_continuousMultilinearMap_apply'
      (L := innerSL ℝ) (m := m) (w := x) hpow_int
    change (VectorFourier.fourierIntegral 𝐞 volume (innerSL ℝ).toLinearMap₁₂
        (fun v ↦ VectorFourier.fourierPowSMulRight (innerSL ℝ) F v j) x m).re = _
    rw [hm_apply]
    change (𝓕 (fun v ↦ VectorFourier.fourierPowSMulRight (innerSL ℝ) F v j m) x).re = _
    rw [Real.fourier_eq']
    congr 1
    refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
    dsimp only
    rw [smul_eq_mul, VectorFourier.fourierPowSMulRight_apply]
    simp only [smul_eq_mul, Complex.real_smul, Complex.ofReal_prod]
    have hin : ∀ i : Fin j, (((innerSL ℝ) v) (m i) : ℂ) = (⟪v, m i⟫ : ℂ) := fun _ ↦ rfl
    simp_rw [hin]
    ring
  rw [hiter_eval ν₃ F₃ hF₃_mom hF₃_cont rfl z]
  simp_rw [fun y ↦ hiter_eval ν₁ F₁ hF₁_mom hF₁_cont rfl (z - y)]
  let P_m : PhaseSpace d → ℂ := fun v ↦
    (-(2 * Real.pi * Complex.I)) ^ j * (∏ i : Fin j, (⟪v, m i⟫ : ℂ)) * F₁ v
  have hPm_cont : Continuous P_m :=
    (by fun_prop : Continuous fun v : PhaseSpace d ↦
      (-(2 * Real.pi * Complex.I)) ^ j * ∏ i : Fin j, (⟪v, m i⟫ : ℂ)).mul hF₁_cont
  have hPm_int : Integrable P_m volume := by
    let C_m : ℝ := (2 * Real.pi) ^ j * ∏ i : Fin j, ‖m i‖
    refine ((hF₁_mom j le_top).const_mul C_m).mono'
      hPm_cont.measurable.aestronglyMeasurable
      (ae_of_all _ fun v ↦ ?_)
    change ‖(-(2 * Real.pi * Complex.I)) ^ j * (∏ i : Fin j, (⟪v, m i⟫ : ℂ)) * F₁ v‖ ≤
      C_m * (‖v‖ ^ j * ‖F₁ v‖)
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_mul, norm_mul, Complex.norm_two,
      Complex.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, norm_prod]
    have hprod_le : ∏ i : Fin j, ‖(⟪v, m i⟫ : ℂ)‖ ≤ ‖v‖ ^ j * ∏ i : Fin j, ‖m i‖ := by
      calc ∏ i : Fin j, ‖(⟪v, m i⟫ : ℂ)‖
          ≤ ∏ i : Fin j, (‖v‖ * ‖m i‖) := by
            gcongr with i
            rw [Complex.norm_real, Real.norm_eq_abs]
            exact abs_real_inner_le_norm v (m i)
        _ = ‖v‖ ^ j * ∏ i : Fin j, ‖m i‖ := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    calc ((2 * Real.pi) ^ j * ∏ i : Fin j, ‖(⟪v, m i⟫ : ℂ)‖) * ‖F₁ v‖
        ≤ ((2 * Real.pi) ^ j * (‖v‖ ^ j * ∏ i : Fin j, ‖m i‖)) * ‖F₁ v‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hprod_le (by positivity)) (norm_nonneg _)
      _ = C_m * (‖v‖ ^ j * ‖F₁ v‖) := by dsimp [C_m]; ring
  let H : PhaseSpace d → PhaseSpace d → ℂ := fun v y ↦
    Complex.exp (↑(-2 * Real.pi * ⟪v, z - y⟫) * Complex.I) * P_m v
  have hH_int : Integrable (Function.uncurry H) (volume.prod μ₂) := by
    refine (hPm_int.comp_fst μ₂).norm.mono'
      (((Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp
          (continuous_const.mul (continuous_fst.inner
            (continuous_const.sub continuous_snd)))).mul continuous_const)).mul
        (hPm_cont.comp continuous_fst)).measurable.aestronglyMeasurable)
      (ae_of_all _ fun p ↦ ?_)
    change ‖Complex.exp (↑(-2 * Real.pi * ⟪p.1, z - p.2⟫) * Complex.I) * P_m p.1‖ ≤ ‖P_m p.1‖
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hswap := integral_integral_swap hH_int
  have hlhs : ∫ v : PhaseSpace d, Complex.exp (↑(-2 * Real.pi * ⟪v, z⟫) * Complex.I) *
      ((-(2 * Real.pi * Complex.I)) ^ j * (∏ i : Fin j, (⟪v, m i⟫ : ℂ)) * F₃ v) =
      ∫ v : PhaseSpace d, ∫ y : PhaseSpace d, H v y ∂μ₂ := by
    refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
    dsimp only
    rw [hF₃_eq v, charFun_apply]
    have hpull : Complex.exp (↑(-2 * Real.pi * ⟪v, z⟫) * Complex.I) *
        ((-(2 * Real.pi * Complex.I)) ^ j * (∏ i : Fin j, (⟪v, m i⟫ : ℂ)) *
          (F₁ v * ∫ y : PhaseSpace d,
            Complex.exp ((⟪y, (2 * Real.pi) • v⟫ : ℂ) * Complex.I) ∂μ₂)) =
        (Complex.exp (↑(-2 * Real.pi * ⟪v, z⟫) * Complex.I) * P_m v) *
          ∫ y : PhaseSpace d,
            Complex.exp ((⟪y, (2 * Real.pi) • v⟫ : ℂ) * Complex.I) ∂μ₂ := by
      dsimp [P_m]; ring
    rw [hpull, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    change (Complex.exp (↑(-2 * Real.pi * ⟪v, z⟫) * Complex.I) * P_m v) *
        Complex.exp ((⟪y, (2 * Real.pi) • v⟫ : ℂ) * Complex.I) =
      Complex.exp (↑(-2 * Real.pi * ⟪v, z - y⟫) * Complex.I) * P_m v
    rw [← mul_rotate, ← Complex.exp_add]
    have hexp_arg : (⟪y, (2 * Real.pi) • v⟫ : ℂ) * Complex.I +
        ↑(-2 * Real.pi * ⟪v, z⟫) * Complex.I =
        ↑(-2 * Real.pi * ⟪v, z - y⟫) * Complex.I := by
      rw [real_inner_smul_right, real_inner_comm v y, inner_sub_right]
      push_cast; ring
    rw [hexp_arg]
  rw [hlhs, hswap]
  have hint_outer : Integrable (fun y : PhaseSpace d ↦ ∫ v : PhaseSpace d, H v y) μ₂ :=
    hH_int.swap.integral_prod_left
  have hre_comm := (Complex.reCLM.integral_comp_comm hint_outer).symm
  dsimp only [Function.comp_def, Complex.reCLM_apply] at hre_comm
  exact hre_comm

/-- Pointwise ($j = 0$) Fourier–Fubini convolution identity
$p_t^{\nu_3}(z) = \int_{\mathbb{R}^{2d}} p_t^{\nu_1}(z - y)\,\mu_2(\mathrm{d}y)$. -/
theorem kineticHeatKernel_conv_measure {μ₂ : Measure (PhaseSpace d)}
    [IsFiniteMeasure μ₂] {ν₁ ν₃ : Measure Ed} {t : ℝ} {φ₂ : PhaseSpace d → ℂ}
    (hν₁ : IsLevyMeasure ν₁) (hν₃ : IsLevyMeasure ν₃)
    (hint₁ : ∀ m : ℕ, Integrable (fun w : PhaseSpace d ↦
      ‖w‖ ^ m * ‖Complex.exp (-kineticFourierExponent ν₁ t w)‖) volume)
    (hchar₂ : ∀ w : PhaseSpace d, charFun μ₂ w = Complex.exp (-φ₂ w))
    (hsum : ∀ w : PhaseSpace d,
      kineticFourierExponent ν₃ t w = kineticFourierExponent ν₁ t w + φ₂ w)
    (z : PhaseSpace d) :
    Integrable (fun y : PhaseSpace d ↦ kineticHeatKernel ν₁ t (z - y)) μ₂ ∧
      kineticHeatKernel ν₃ t z =
        ∫ y : PhaseSpace d, kineticHeatKernel ν₁ t (z - y) ∂μ₂ := by
  obtain ⟨hint0, heq0⟩ :=
    iteratedFDeriv_kineticHeatKernel_conv_measure hν₁ hν₃ hint₁ hchar₂ hsum 0 z
  let ev0 := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 ↦ PhaseSpace d) ℝ 0
  have hint_s : Integrable (fun y : PhaseSpace d ↦ kineticHeatKernel ν₁ t (z - y)) μ₂ := by
    simpa [ev0, iteratedFDeriv_zero_apply] using ev0.integrable_comp hint0
  refine ⟨hint_s, ?_⟩
  have h1 := congrArg ev0 heq0
  rw [← ev0.integral_comp_comm hint0] at h1
  simpa [ev0, iteratedFDeriv_zero_apply] using h1

private lemma kineticFourierExponent_add_of_isLevyMeasure {ν₁ ν₂ : Measure Ed}
    (h₁ : IsLevyMeasure ν₁) (h₂ : IsLevyMeasure ν₂) (t : ℝ) (w : PhaseSpace d) :
    kineticFourierExponent (ν₁ + ν₂) t w =
      kineticFourierExponent ν₁ t w + kineticFourierExponent ν₂ t w := by
  have hint_part : ∀ {μp : Measure Ed} (hμp : IsLevyMeasure μp) (ζ : Ed),
      Integrable (fun x : Ed ↦ 1 - Complex.exp (Complex.I * (⟪ζ, x⟫ : ℂ)) +
        (closedBall (0 : Ed) 1).indicator (fun y ↦ Complex.I * (⟪ζ, y⟫ : ℂ)) x) μp := by
    intro μp hμp ζ
    have hsph : Integrable (fun x : Ed ↦
        (sphere (0 : Ed) 1).indicator (fun y ↦ Complex.I * (⟪ζ, y⟫ : ℂ)) x) μp :=
      (hμp.integrable_min_one_norm_sq.const_mul ‖ζ‖).mono'
        ((by fun_prop : Measurable fun y : Ed ↦ Complex.I * (⟪ζ, y⟫ : ℂ)).indicator
          isClosed_sphere.measurableSet).aestronglyMeasurable (ae_of_all _ fun x ↦ by
          by_cases hx : x ∈ sphere (0 : Ed) 1
          · have hx1 : ‖x‖ = 1 := by simpa using hx
            rw [Set.indicator_of_mem hx, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
              Real.norm_eq_abs, hx1, one_pow, min_self, mul_one]
            simpa [hx1] using abs_real_inner_le_norm ζ x
          · simp only [Set.indicator_of_notMem hx, norm_zero]
            exact mul_nonneg (norm_nonneg ζ) (le_min zero_le_one (sq_nonneg _)))
    refine (hμp.integrable_ballLevyIntegrand ζ |>.add hsph).congr (ae_of_all _ fun x ↦ ?_)
    change ballLevyIntegrand ζ x +
        (sphere (0 : Ed) 1).indicator (fun y ↦ Complex.I * (⟪ζ, y⟫ : ℂ)) x =
      1 - Complex.exp (Complex.I * (⟪ζ, x⟫ : ℂ)) +
        (closedBall (0 : Ed) 1).indicator (fun y ↦ Complex.I * (⟪ζ, y⟫ : ℂ)) x
    by_cases hx : ‖x‖ < 1
    · have hb : x ∈ ball (0 : Ed) 1 := by simp [Metric.mem_ball, hx]
      have hc : x ∈ closedBall (0 : Ed) 1 := by simp [Metric.mem_closedBall, hx.le]
      have hs : x ∉ sphere (0 : Ed) 1 := by simp [hx.ne]
      rw [ballLevyIntegrand_def, Set.indicator_of_mem hb, Set.indicator_of_mem hc,
        Set.indicator_of_notMem hs]; ring
    · by_cases hx1 : ‖x‖ = 1
      · have hb : x ∉ ball (0 : Ed) 1 := by simp [Metric.mem_ball, not_lt.1 hx]
        have hc : x ∈ closedBall (0 : Ed) 1 := by simp [Metric.mem_closedBall, hx1.le]
        have hs : x ∈ sphere (0 : Ed) 1 := by simp [hx1]
        rw [ballLevyIntegrand_def, Set.indicator_of_notMem hb, Set.indicator_of_mem hc,
          Set.indicator_of_mem hs]; ring
      · have hgt : 1 < ‖x‖ := lt_of_le_of_ne (not_lt.1 hx) (Ne.symm hx1)
        have hb : x ∉ ball (0 : Ed) 1 := by simp [Metric.mem_ball, not_lt.1 hx]
        have hc : x ∉ closedBall (0 : Ed) 1 := by simp [Metric.mem_closedBall, not_le.2 hgt]
        have hs : x ∉ sphere (0 : Ed) 1 := by simp [hx1]
        rw [ballLevyIntegrand_def, Set.indicator_of_notMem hb, Set.indicator_of_notMem hc,
          Set.indicator_of_notMem hs]; ring
  have hψ_add : ∀ ζ : Ed, kineticLevyExponent (ν₁ + ν₂) ζ =
      kineticLevyExponent ν₁ ζ + kineticLevyExponent ν₂ ζ := fun ζ ↦ by
    rw [kineticLevyExponent_def, integral_add_measure (hint_part h₁ ζ) (hint_part h₂ ζ),
      ← kineticLevyExponent_def, ← kineticLevyExponent_def]
  simp_rw [kineticFourierExponent_def, hψ_add]
  exact intervalIntegral.integral_add
    (((continuous_kineticLevyExponent h₁).comp
      (by fun_prop : Continuous fun s : ℝ ↦ s • phasePos w + phaseVel w)).intervalIntegrable 0 t)
    (((continuous_kineticLevyExponent h₂).comp
      (by fun_prop : Continuous fun s : ℝ ↦ s • phasePos w + phaseVel w)).intervalIntegrable 0 t)

/-- **Pointwise Lévy–Itô convolution** and derivative identity: for all
$t > 0$, $j \in \mathbb{N}$, and $z \in \mathbb{R}^{2d}$,
$p_t^\nu(z) = \mathbb{E}[q_t(z - Z_t^{(1)})]$ and
$\nabla^j p_t^\nu(z) = \mathbb{E}[\nabla^j q_t(z - Z_t^{(1)})]$. -/
theorem kineticHeatKernel_eq_expect_smallJumpDensity (hd : 1 ≤ d) {α : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ)
    {t : ℝ} (ht : 0 < t) (z : PhaseSpace d) :
    let P := @smallJumpPrmLaw d (largeJumpMeasure1 α κ)
      (largeJumpMeasure1_isFiniteMeasure hd hα0 hα2 hκ).toSigmaFinite
    Integrable (fun ω ↦
      smallJumpDensity α κ t (z - kineticPath (fun s ↦ prmFiniteJumpPath s ω) t)) P ∧
    kineticHeatKernel (stableLikeLevyMeasure α κ) t z =
      ∫ ω, smallJumpDensity α κ t (z - kineticPath (fun s ↦ prmFiniteJumpPath s ω) t) ∂P := by
  have := largeJumpMeasure1_isFiniteMeasure hd hα0 hα2 hκ
  have hm1 := measurable_kineticPath_prmFiniteJumpPath (d := d) ht.le
  let μ₂ := (smallJumpPrmLaw (largeJumpMeasure1 α κ)).map
    (fun ω ↦ kineticPath (fun s ↦ prmFiniteJumpPath s ω) t)
  have : IsProbabilityMeasure μ₂ :=
    ⟨by rw [Measure.map_apply hm1 .univ, preimage_univ, measure_univ]⟩
  have hcb0 : ∫ y in closedBall (0 : Ed) 1, y ∂largeJumpMeasure1 α κ = 0 := by
    rw [Measure.restrict_eq_zero.2 (by
      rw [largeJumpMeasure1_def, Measure.restrict_apply measurableSet_closedBall,
        inter_compl_self, measure_empty]), integral_zero_measure]
  have hν₀ := isLevyMeasure_smallJumpMeasure0 hd hα0 hα2 hκ
  have hν₁ := isLevyMeasure_largeJumpMeasure1 hd hα0 hα2 hκ
  have hν := isLevyMeasure_stableLikeLevyMeasure hd hα0 hα2 hκ
  obtain ⟨hint_y, heq_y⟩ := kineticHeatKernel_conv_measure (μ₂ := μ₂) hν₀ hν
    (integrable_pow_mul_cexp_neg_kineticFourierExponent hd hα0 hα2 hκ zero_lt_one le_rfl hν₀
      Measure.restrict_le_self ht)
    (charFun_kineticPath_prmFiniteJumpPath (largeJumpMeasure1 α κ) hcb0 hν₁ ht.le)
    (fun w ↦ by
      rw [← smallJumpMeasure0_add_largeJumpMeasure1 α κ,
        kineticFourierExponent_add_of_isLevyMeasure hν₀ hν₁ t w]) z
  refine ⟨(integrable_map_measure hint_y.aestronglyMeasurable hm1.aemeasurable).1 hint_y, ?_⟩
  rw [heq_y, integral_map hm1.aemeasurable hint_y.aestronglyMeasurable]
  rfl

/-- Iterated-derivative version of `\label{Identity}`:
$\nabla^j p_t^\nu(z) = \mathbb{E}[\nabla^j q_t(z - Z_t^{(1)})]$ for all $j \in \mathbb{N}$. -/
theorem iteratedFDeriv_kineticHeatKernel_eq_expect_smallJumpDensity (hd : 1 ≤ d) {α : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ)
    {t : ℝ} (ht : 0 < t) (j : ℕ) (z : PhaseSpace d) :
    let P := @smallJumpPrmLaw d (largeJumpMeasure1 α κ)
      (largeJumpMeasure1_isFiniteMeasure hd hα0 hα2 hκ).toSigmaFinite
    Integrable (fun ω ↦
      iteratedFDeriv ℝ j (smallJumpDensity α κ t)
        (z - kineticPath (fun s ↦ prmFiniteJumpPath s ω) t)) P ∧
    iteratedFDeriv ℝ j (kineticHeatKernel (stableLikeLevyMeasure α κ) t) z =
      ∫ ω, iteratedFDeriv ℝ j (smallJumpDensity α κ t)
        (z - kineticPath (fun s ↦ prmFiniteJumpPath s ω) t) ∂P := by
  have := largeJumpMeasure1_isFiniteMeasure hd hα0 hα2 hκ
  have hm1 := measurable_kineticPath_prmFiniteJumpPath (d := d) ht.le
  let μ₂ := (smallJumpPrmLaw (largeJumpMeasure1 α κ)).map
    (fun ω ↦ kineticPath (fun s ↦ prmFiniteJumpPath s ω) t)
  have : IsProbabilityMeasure μ₂ :=
    ⟨by rw [Measure.map_apply hm1 .univ, preimage_univ, measure_univ]⟩
  have hcb0 : ∫ y in closedBall (0 : Ed) 1, y ∂largeJumpMeasure1 α κ = 0 := by
    rw [Measure.restrict_eq_zero.2 (by
      rw [largeJumpMeasure1_def, Measure.restrict_apply measurableSet_closedBall,
        inter_compl_self, measure_empty]), integral_zero_measure]
  have hν₀ := isLevyMeasure_smallJumpMeasure0 hd hα0 hα2 hκ
  have hν₁ := isLevyMeasure_largeJumpMeasure1 hd hα0 hα2 hκ
  have hν := isLevyMeasure_stableLikeLevyMeasure hd hα0 hα2 hκ
  obtain ⟨hint_y, heq_y⟩ := iteratedFDeriv_kineticHeatKernel_conv_measure (μ₂ := μ₂) hν₀ hν
    (integrable_pow_mul_cexp_neg_kineticFourierExponent hd hα0 hα2 hκ zero_lt_one le_rfl hν₀
      Measure.restrict_le_self ht)
    (charFun_kineticPath_prmFiniteJumpPath (largeJumpMeasure1 α κ) hcb0 hν₁ ht.le)
    (fun w ↦ by
      rw [← smallJumpMeasure0_add_largeJumpMeasure1 α κ,
        kineticFourierExponent_add_of_isLevyMeasure hν₀ hν₁ t w]) j z
  refine ⟨(integrable_map_measure hint_y.aestronglyMeasurable hm1.aemeasurable).1 hint_y, ?_⟩
  rw [heq_y, integral_map hm1.aemeasurable hint_y.aestronglyMeasurable]
  rfl

/-- **Pointwise radius-splitting convolution (`\label{GH8}` in Lemma 2.5)** for
$\kappa \equiv 1$ (and general $\kappa$) when $\nu^{(0)} = \nu_{0,0} + \nu_{0,1}$ across radius
$0 < r_0 \le 1$ (provided $\int_{\|x\|\le 1} x\,\nu_{0,1}(\mathrm{d}x) = 0$, e.g. when $\kappa$ is
even such as $\kappa \equiv 1$):
$q_1(z) = \mathbb{E}[q_1^{(0)}(z - Z_1^{(0,1)})]$. -/
theorem smallJumpDensity_eq_expect_split_radius_const_one (hd : 1 ≤ d) {α : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) {r₀ : ℝ} (hr₀ : 0 < r₀) (hr₀1 : r₀ ≤ 1)
    (z : PhaseSpace d) :
    let ν₀ := smallJumpMeasure0 α (fun _ : Ed ↦ (1 : ℝ))
    let ν₀₀ := ν₀.restrict (closedBall (0 : Ed) r₀)
    let ν₀₁ := ν₀.restrict {x : Ed | r₀ < ‖x‖}
    let hfin : IsFiniteMeasure ν₀₁ :=
      ⟨lt_of_le_of_lt (by dsimp [ν₀₁, ν₀]; rw [Measure.restrict_apply_univ, smallJumpMeasure0_def]
                          exact Measure.restrict_apply_le _ _)
        (measure_norm_gt_lt_top_of_isLevyMeasure
          (isLevyMeasure_stableLikeLevyMeasure hd hα0 hα2 (isStableLikeKernel_const_one hd)) hr₀)⟩
    let P := @smallJumpPrmLaw d ν₀₁ hfin.toSigmaFinite
    Integrable (fun ω ↦
      kineticHeatKernel ν₀₀ 1 (z - kineticPath (fun s ↦ prmFiniteJumpPath s ω) 1)) P ∧
    smallJumpDensity α (fun _ : Ed ↦ (1 : ℝ)) 1 z =
      ∫ ω, kineticHeatKernel ν₀₀ 1 (z - kineticPath (fun s ↦ prmFiniteJumpPath s ω) 1) ∂P := by
  let h1_ker := isStableLikeKernel_const_one hd
  let ν₀ := smallJumpMeasure0 α (fun _ : Ed ↦ (1 : ℝ))
  let ν₀₀ := ν₀.restrict (closedBall (0 : Ed) r₀)
  let ν₀₁ := ν₀.restrict {x : Ed | r₀ < ‖x‖}
  have hL0 := isLevyMeasure_smallJumpMeasure0 hd hα0 hα2 h1_ker
  have hL00 : IsLevyMeasure ν₀₀ :=
    ⟨le_antisymm ((Measure.restrict_apply_le _ _).trans hL0.1.le) bot_le,
      (lintegral_mono' Measure.restrict_le_self le_rfl).trans_lt hL0.2⟩
  have hL01 : IsLevyMeasure ν₀₁ :=
    ⟨le_antisymm ((Measure.restrict_apply_le _ _).trans hL0.1.le) bot_le,
      (lintegral_mono' Measure.restrict_le_self le_rfl).trans_lt hL0.2⟩
  have : IsFiniteMeasure ν₀₁ :=
    ⟨lt_of_le_of_lt (by dsimp [ν₀₁, ν₀]; rw [Measure.restrict_apply_univ, smallJumpMeasure0_def]
                        exact Measure.restrict_apply_le _ _)
      (measure_norm_gt_lt_top_of_isLevyMeasure
        (isLevyMeasure_stableLikeLevyMeasure hd hα0 hα2 h1_ker) hr₀)⟩
  have hm1 := measurable_kineticPath_prmFiniteJumpPath (d := d) zero_le_one
  let μ₂ := (smallJumpPrmLaw ν₀₁).map (fun ω ↦ kineticPath (fun s ↦ prmFiniteJumpPath s ω) 1)
  have : IsProbabilityMeasure μ₂ :=
    ⟨by rw [Measure.map_apply hm1 .univ, preimage_univ, measure_univ]⟩
  have hchar_ann := hasCharExponent_prmFiniteJumpPath_annulus hd hα0 hα2 h1_ker hr₀
  have hchar₂ : ∀ w : PhaseSpace d, charFun μ₂ w =
      Complex.exp (-kineticFourierExponent ν₀₁ 1 w) := fun w ↦ by
    rw [charFun_apply, integral_map hm1.aemeasurable (by fun_prop)]
    have h1 := charFun_kineticPath_of_hasCharExponent hchar_ann
      (continuous_kineticLevyExponent hL01)
      (iIndepFun_prmFiniteJumpPath_increments ν₀₁) (ae_of_all _ isCadlag_prmFiniteJumpPath)
      measurable_prmFiniteJumpPath (phasePos w) (phaseVel w) zero_le_one
    rw [kineticFourierExponent_def, ← h1]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    rw [phaseVec_phasePos_phaseVel, real_inner_comm _ w, mul_comm _ Complex.I]
  have hcompl : (closedBall (0 : Ed) r₀)ᶜ = {x : Ed | r₀ < ‖x‖} := by
    ext x; simp [Metric.mem_closedBall, dist_zero_right]
  have hsum_meas : ν₀₀ + ν₀₁ = ν₀ := by
    dsimp [ν₀₀, ν₀₁]; rw [← hcompl]
    exact Measure.restrict_add_restrict_compl measurableSet_closedBall
  obtain ⟨hint_y, heq_y⟩ := kineticHeatKernel_conv_measure (μ₂ := μ₂) hL00 hL0
    (integrable_pow_mul_cexp_neg_kineticFourierExponent hd hα0 hα2 h1_ker hr₀ hr₀1 hL00
      le_rfl zero_lt_one)
    hchar₂
    (fun w ↦ by
      rw [show smallJumpMeasure0 α (fun _ : Ed ↦ (1 : ℝ)) = ν₀₀ + ν₀₁ from hsum_meas.symm,
        kineticFourierExponent_add_of_isLevyMeasure hL00 hL01 1 w]) z
  refine ⟨(integrable_map_measure hint_y.aestronglyMeasurable hm1.aemeasurable).1 hint_y, ?_⟩
  rw [smallJumpDensity_def, heq_y, integral_map hm1.aemeasurable hint_y.aestronglyMeasurable]

/-- **Pointwise kernel-splitting iterated-derivative convolution (`\label{GH9}` and Theorem 1.1(ii)
input)** when $1 \le \kappa_0$: for every $j \in \mathbb{N}$ and $z \in \mathbb{R}^{2d}$,
$\nabla^j q_1(z) = \mathbb{E}[\nabla^j q_1^{(1)}(z - Z_1^{(0,1)})]$, where
$q_1^{(1)} = \mathrm{smallJumpDensity}\,\alpha\,1\,1$ and $\nu_{0,1}$ has kernel $\kappa - 1$. -/
theorem iteratedFDeriv_smallJumpDensity_eq_expect_split_kernel (hd : 1 ≤ d) {α : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ) (hκ₀ : 1 ≤ hκ.κ₀)
    (j : ℕ) (z : PhaseSpace d) :
    let ν₀₁ := smallJumpMeasure0 α (fun x : Ed ↦ κ x - 1)
    let hsh01 := isLevyMeasure_and_shell_bound_smallJumpMeasure0 hd hα0 hα2
      (g := fun x : Ed ↦ κ x - 1) (hκ.measurable_κ.sub measurable_const)
      (by linarith [hκ.κ₀_le_κ₁] : 0 ≤ hκ.κ₁) (fun x ↦ by linarith [hκ.upper x])
    let P := @smallJumpPrmLaw d ν₀₁ (sigmaFinite_of_isLevyMeasure hsh01.1)
    Integrable (fun ω ↦
      iteratedFDeriv ℝ j (smallJumpDensity α (fun _ : Ed ↦ (1 : ℝ)) 1)
        (z - kineticPath (fun s ↦ smallJumpLevyPath ν₀₁ s ω) 1)) P ∧
    iteratedFDeriv ℝ j (smallJumpDensity α κ 1) z =
      ∫ ω, iteratedFDeriv ℝ j (smallJumpDensity α (fun _ : Ed ↦ (1 : ℝ)) 1)
        (z - kineticPath (fun s ↦ smallJumpLevyPath ν₀₁ s ω) 1) ∂P := by
  let h1_ker := isStableLikeKernel_const_one hd
  let ν₀ := smallJumpMeasure0 α κ
  let ν₀₀ := smallJumpMeasure0 α (fun _ : Ed ↦ (1 : ℝ))
  let ν₀₁ := smallJumpMeasure0 α (fun x : Ed ↦ κ x - 1)
  have hL0 := isLevyMeasure_smallJumpMeasure0 hd hα0 hα2 hκ
  have hL00 := isLevyMeasure_smallJumpMeasure0 hd hα0 hα2 h1_ker
  have hsh01 := isLevyMeasure_and_shell_bound_smallJumpMeasure0 hd hα0 hα2
    (g := fun x : Ed ↦ κ x - 1) (hκ.measurable_κ.sub measurable_const)
    (by linarith [hκ.κ₀_le_κ₁] : 0 ≤ hκ.κ₁) (fun x ↦ by linarith [hκ.upper x])
  obtain ⟨C₀₁, hC₀₁, hs01⟩ := hsh01.2.2
  have := sigmaFinite_of_isLevyMeasure hsh01.1
  have hm01 := measurable_kineticPath_smallJumpLevyPath ν₀₁ zero_le_one
  let μ₂ := (smallJumpPrmLaw ν₀₁).map
    (fun ω ↦ kineticPath (fun s ↦ smallJumpLevyPath ν₀₁ s ω) 1)
  have : IsProbabilityMeasure μ₂ :=
    ⟨by rw [Measure.map_apply hm01 .univ, preimage_univ, measure_univ]⟩
  have hadd_meas : ν₀₀ + ν₀₁ = ν₀ := by
    ext s hs
    have hd1 : Measurable fun w : Ed ↦
        ENNReal.ofReal (if w = 0 then 0 else (1 : ℝ) * ‖w‖ ^ (-(d + α : ℝ))) :=
      Measurable.ennreal_ofReal (Measurable.ite (measurableSet_singleton 0) measurable_const
        (measurable_const.mul (continuous_norm.measurable.pow_const _)))
    dsimp [ν₀₀, ν₀₁, ν₀]
    rw [add_apply, smallJumpMeasure0_def, smallJumpMeasure0_def, smallJumpMeasure0_def,
      Measure.restrict_apply hs, Measure.restrict_apply hs, Measure.restrict_apply hs,
      stableLikeLevyMeasure_def, stableLikeLevyMeasure_def, stableLikeLevyMeasure_def,
      withDensity_apply _ (hs.inter measurableSet_closedBall),
      withDensity_apply _ (hs.inter measurableSet_closedBall),
      withDensity_apply _ (hs.inter measurableSet_closedBall),
      ← lintegral_add_left hd1]
    refine setLIntegral_congr_fun (hs.inter measurableSet_closedBall) fun w _ ↦ ?_
    by_cases hw : w = 0
    · simp [hw]
    · have h1_nn : 0 ≤ (1 : ℝ) * ‖w‖ ^ (-(d + α : ℝ)) := by positivity
      have h2_nn : 0 ≤ (κ w - 1) * ‖w‖ ^ (-(d + α : ℝ)) :=
        mul_nonneg (sub_nonneg.2 (hκ₀.trans (hκ.lower w))) (Real.rpow_nonneg (norm_nonneg w) _)
      simp only [hw, ↓reduceIte, ← ENNReal.ofReal_add h1_nn h2_nn]
      congr 1; ring
  obtain ⟨hint_y, heq_y⟩ := iteratedFDeriv_kineticHeatKernel_conv_measure (μ₂ := μ₂) hL00 hL0
    (integrable_pow_mul_cexp_neg_kineticFourierExponent hd hα0 hα2 h1_ker zero_lt_one le_rfl
      hL00 Measure.restrict_le_self zero_lt_one)
    (charFun_kineticPath_smallJumpLevyPath hsh01.1 hsh01.2.1
      (mul_nonneg (by linarith [hκ.κ₀_le_κ₁]) hC₀₁) (sub_pos.2 hα2) hs01 zero_le_one)
    (fun w ↦ by
      rw [show smallJumpMeasure0 α κ = ν₀₀ + ν₀₁ from hadd_meas.symm,
        kineticFourierExponent_add_of_isLevyMeasure hL00 hsh01.1 1 w]) j z
  have hsd0 : smallJumpDensity α (fun _ : Ed ↦ (1 : ℝ)) 1 = kineticHeatKernel ν₀₀ 1 := rfl
  have hsd1 : smallJumpDensity α κ 1 = kineticHeatKernel ν₀ 1 := rfl
  rw [hsd0, hsd1]
  refine ⟨(integrable_map_measure hint_y.aestronglyMeasurable hm01.aemeasurable).1 hint_y, ?_⟩
  rw [heq_y, integral_map hm01.aemeasurable hint_y.aestronglyMeasurable]

/-- Pointwise ($j = 0$) kernel-splitting identity (`\label{GH9}` in Lemma 2.6):
$q_1(z) = \mathbb{E}[q_1^{(1)}(z - Z_1^{(0,1)})]$ when $1 \le \kappa_0$. -/
theorem smallJumpDensity_eq_expect_split_kernel (hd : 1 ≤ d) {α : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ) (hκ₀ : 1 ≤ hκ.κ₀)
    (z : PhaseSpace d) :
    let ν₀₁ := smallJumpMeasure0 α (fun x : Ed ↦ κ x - 1)
    let hsh01 := isLevyMeasure_and_shell_bound_smallJumpMeasure0 hd hα0 hα2
      (g := fun x : Ed ↦ κ x - 1) (hκ.measurable_κ.sub measurable_const)
      (by linarith [hκ.κ₀_le_κ₁] : 0 ≤ hκ.κ₁) (fun x ↦ by linarith [hκ.upper x])
    let P := @smallJumpPrmLaw d ν₀₁ (sigmaFinite_of_isLevyMeasure hsh01.1)
    Integrable (fun ω ↦
      smallJumpDensity α (fun _ : Ed ↦ (1 : ℝ)) 1
        (z - kineticPath (fun s ↦ smallJumpLevyPath ν₀₁ s ω) 1)) P ∧
    smallJumpDensity α κ 1 z =
      ∫ ω, smallJumpDensity α (fun _ : Ed ↦ (1 : ℝ)) 1
        (z - kineticPath (fun s ↦ smallJumpLevyPath ν₀₁ s ω) 1) ∂P := by
  let ν₀₁ := smallJumpMeasure0 α (fun x : Ed ↦ κ x - 1)
  have hsh01 := isLevyMeasure_and_shell_bound_smallJumpMeasure0 hd hα0 hα2
    (g := fun x : Ed ↦ κ x - 1) (hκ.measurable_κ.sub measurable_const)
    (by linarith [hκ.κ₀_le_κ₁] : 0 ≤ hκ.κ₁) (fun x ↦ by linarith [hκ.upper x])
  have := sigmaFinite_of_isLevyMeasure hsh01.1
  obtain ⟨hint0, heq0⟩ := iteratedFDeriv_smallJumpDensity_eq_expect_split_kernel hd hα0 hα2
    hκ hκ₀ 0 z
  let ev0 := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 ↦ PhaseSpace d) ℝ 0
  have hint_s : Integrable (fun ω ↦
      smallJumpDensity α (fun _ : Ed ↦ (1 : ℝ)) 1
        (z - kineticPath (fun s ↦ smallJumpLevyPath ν₀₁ s ω) 1))
      (smallJumpPrmLaw ν₀₁) := by
    simpa [ev0, iteratedFDeriv_zero_apply] using ev0.integrable_comp hint0
  refine ⟨hint_s, ?_⟩
  have h1 := congrArg ev0 heq0
  rw [← ev0.integral_comp_comm hint0] at h1
  simpa [ev0, iteratedFDeriv_zero_apply] using h1

/-- **Half-time Markov shear convolution** (`L1009` in proof of Lemma 2.5):
$q_1(z) = \int_{\mathbb{R}^{2d}} q_{1/2}(z') \, q_{1/2}(z - \theta_{1/2}(z'))\,\mathrm{d}z'$. -/
theorem smallJumpDensity_one_eq_half_time_conv (hd : 1 ≤ d) {α : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ)
    (z : PhaseSpace d) :
    Integrable (fun z' : PhaseSpace d ↦
      smallJumpDensity α κ (1 / 2) z' *
        smallJumpDensity α κ (1 / 2) (z - galileanShift (1 / 2) z')) volume ∧
    smallJumpDensity α κ 1 z =
      ∫ z' : PhaseSpace d,
        smallJumpDensity α κ (1 / 2) z' *
          smallJumpDensity α κ (1 / 2) (z - galileanShift (1 / 2) z') := by
  let ν₀ := smallJumpMeasure0 α κ
  have hsh := isLevyMeasure_and_shell_bound_smallJumpMeasure0 hd hα0 hα2 hκ.measurable_κ
    (lt_of_lt_of_le hκ.κ₀_pos hκ.κ₀_le_κ₁).le hκ.upper
  obtain ⟨C₀, hC₀_nn, hshell⟩ := hsh.2.2
  have := sigmaFinite_of_isLevyMeasure hsh.1
  have hhalf_pos : (0 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨hdens_half, hnn_half, _, _⟩ := hasDensity_smallJumpLevyPath hd hα0 hα2 hκ hhalf_pos
  let μ_half := (smallJumpPrmLaw ν₀).map
    (fun ω ↦ kineticPath (fun s ↦ smallJumpLevyPath ν₀ s ω) (1 / 2 : ℝ))
  have : IsProbabilityMeasure μ_half :=
    ⟨by rw [Measure.map_apply (measurable_kineticPath_smallJumpLevyPath ν₀ hhalf_pos.le) .univ,
        preimage_univ, measure_univ]⟩
  have hgs_meas : Measurable (galileanShift (d := d) (1 / 2 : ℝ)) :=
    (galileanShiftMeasurableEquiv (1 / 2 : ℝ)).measurable
  let μ₂ := μ_half.map (galileanShift (1 / 2 : ℝ))
  have : IsProbabilityMeasure μ₂ :=
    ⟨by rw [Measure.map_apply hgs_meas .univ, preimage_univ, measure_univ]⟩
  let φ₂ : PhaseSpace d → ℂ := fun w ↦
    kineticFourierExponent ν₀ (1 / 2 : ℝ)
      (phaseVec (phasePos w) ((1 / 2 : ℝ) • phasePos w + phaseVel w))
  have hchar₂ : ∀ w : PhaseSpace d, charFun μ₂ w = Complex.exp (-φ₂ w) := fun w ↦ by
    rw [charFun_apply, integral_map hgs_meas.aemeasurable (by fun_prop)]
    have hinner : ∀ z' : PhaseSpace d,
        ⟪galileanShift (1 / 2 : ℝ) z', w⟫ =
          ⟪z', phaseVec (phasePos w) ((1 / 2 : ℝ) • phasePos w + phaseVel w)⟫ := fun z' ↦ by
      rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
      simp only [galileanShift_def, phaseVec_def, inner_add_left, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, phasePos_def, phaseVel_def]
      ring
    simp_rw [hinner, ← charFun_apply]
    exact charFun_kineticPath_smallJumpLevyPath hsh.1 hsh.2.1
      (mul_nonneg (lt_of_lt_of_le hκ.κ₀_pos hκ.κ₀_le_κ₁).le hC₀_nn) (sub_pos.2 hα2)
      hshell hhalf_pos.le _
  have hsum : ∀ w : PhaseSpace d,
      kineticFourierExponent ν₀ 1 w = kineticFourierExponent ν₀ (1 / 2 : ℝ) w + φ₂ w := fun w ↦ by
    have hcont := continuous_kineticLevyExponent hsh.1
    have hint : ∀ a b : ℝ, IntervalIntegrable
        (fun s : ℝ ↦ kineticLevyExponent ν₀ (s • phasePos w + phaseVel w)) volume a b :=
      fun a b ↦ (hcont.comp
        (by fun_prop : Continuous fun s : ℝ ↦ s • phasePos w + phaseVel w)).intervalIntegrable a b
    dsimp [φ₂]
    rw [kineticFourierExponent_def, kineticFourierExponent_def, kineticFourierExponent_def,
      ← intervalIntegral.integral_add_adjacent_intervals (hint 0 (1 / 2)) (hint (1 / 2) 1)]
    congr 1
    have hshift := intervalIntegral.integral_comp_add_right
      (fun s : ℝ ↦ kineticLevyExponent ν₀ (s • phasePos w + phaseVel w)) (1 / 2 : ℝ)
      (a := 0) (b := 1 / 2)
    rw [zero_add, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num] at hshift
    rw [← hshift]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp only [phasePos_phaseVec, phaseVel_phaseVec, add_smul]
    congr 1; abel
  -- Note kineticHeatKernel ν₃ 1 z = ∫ y, kineticHeatKernel ν₁ (1/2) (z - y) ∂μ₂ via time-1 wrapper:
  let F₁ : PhaseSpace d → ℂ := fun v ↦
    Complex.exp (-kineticFourierExponent ν₀ (1 / 2 : ℝ) ((2 * Real.pi) • v))
  let F₃ : PhaseSpace d → ℂ := fun v ↦
    Complex.exp (-kineticFourierExponent ν₀ 1 ((2 * Real.pi) • v))
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hF₁_int : Integrable F₁ volume :=
    (integrable_cexp_neg_kineticFourierExponent hd hα0 hα2 hκ zero_lt_one le_rfl hsh.1
      Measure.restrict_le_self hhalf_pos).comp_smul h2pi_pos.ne'
  have hF₁_cont : Continuous F₁ :=
    Complex.continuous_exp.comp
      ((continuous_kineticFourierExponent hsh.1 (1 / 2 : ℝ)).comp (continuous_const_smul _)).neg
  let H : PhaseSpace d → PhaseSpace d → ℂ := fun v y ↦
    Complex.exp (↑(-2 * Real.pi * ⟪v, z - y⟫) * Complex.I) * F₁ v
  have hH_int : Integrable (Function.uncurry H) (volume.prod μ₂) :=
    (hF₁_int.comp_fst μ₂).norm.mono'
      (((Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp
          (continuous_const.mul (continuous_fst.inner
            (continuous_const.sub continuous_snd)))).mul continuous_const)).mul
        (hF₁_cont.comp continuous_fst)).measurable.aestronglyMeasurable)
      (ae_of_all _ fun p ↦ by
        change ‖Complex.exp (↑(-2 * Real.pi * ⟪p.1, z - p.2⟫) * Complex.I) * F₁ p.1‖ ≤ ‖F₁ p.1‖
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])
  have hswap := integral_integral_swap hH_int
  have hq_eq : smallJumpDensity α κ 1 z =
      ∫ y : PhaseSpace d, smallJumpDensity α κ (1 / 2 : ℝ) (z - y) ∂μ₂ := by
    rw [smallJumpDensity_def, kineticHeatKernel_eq_re_fourier]
    dsimp only
    rw [Complex.reCLM_apply, Real.fourier_eq']
    have hlhs : ∫ v : PhaseSpace d, Complex.exp (↑(-2 * Real.pi * ⟪v, z⟫) * Complex.I) • F₃ v =
        ∫ v : PhaseSpace d, ∫ y : PhaseSpace d, H v y ∂μ₂ := by
      refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
      dsimp only
      have hf3 : F₃ v = F₁ v * charFun μ₂ ((2 * Real.pi) • v) := by
        dsimp [F₃, F₁]
        rw [hsum ((2 * Real.pi) • v), neg_add, Complex.exp_add, hchar₂ ((2 * Real.pi) • v)]
      rw [smul_eq_mul, hf3, charFun_apply, ← mul_assoc, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      change Complex.exp (↑(-2 * Real.pi * ⟪v, z⟫) * Complex.I) * F₁ v *
          Complex.exp ((⟪y, (2 * Real.pi) • v⟫ : ℂ) * Complex.I) =
        Complex.exp (↑(-2 * Real.pi * ⟪v, z - y⟫) * Complex.I) * F₁ v
      rw [← mul_rotate, ← Complex.exp_add]
      have hexp_arg : (⟪y, (2 * Real.pi) • v⟫ : ℂ) * Complex.I +
          ↑(-2 * Real.pi * ⟪v, z⟫) * Complex.I =
          ↑(-2 * Real.pi * ⟪v, z - y⟫) * Complex.I := by
        rw [real_inner_smul_right, real_inner_comm v y, inner_sub_right]
        push_cast; ring
      rw [hexp_arg]
    change (∫ v : PhaseSpace d, Complex.exp (↑(-2 * Real.pi * ⟪v, z⟫) * Complex.I) • F₃ v).re = _
    have hint_outer : Integrable (fun y : PhaseSpace d ↦ ∫ v : PhaseSpace d, H v y) μ₂ :=
      hH_int.swap.integral_prod_left
    have hre_comm := (Complex.reCLM.integral_comp_comm hint_outer).symm
    dsimp only [Function.comp_def, Complex.reCLM_apply] at hre_comm
    rw [hlhs, hswap, hre_comm]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [smallJumpDensity_def, kineticHeatKernel_eq_re_fourier]
    dsimp only
    rw [Complex.reCLM_apply, Real.fourier_eq']
    simp [H, F₁, ν₀, smul_eq_mul]
  have hint_μ₂ : Integrable (fun y : PhaseSpace d ↦
      smallJumpDensity α κ (1 / 2 : ℝ) (z - y)) μ₂ := by
    have hint_outer : Integrable (fun y : PhaseSpace d ↦ ∫ v : PhaseSpace d, H v y) μ₂ :=
      hH_int.swap.integral_prod_left
    have h1 := Complex.reCLM.integrable_comp hint_outer
    refine h1.congr (ae_of_all _ fun y ↦ ?_)
    dsimp only [Function.comp_def]
    rw [smallJumpDensity_def, kineticHeatKernel_eq_re_fourier]
    dsimp only
    rw [Complex.reCLM_apply, Real.fourier_eq']
    simp [H, F₁, ν₀, smul_eq_mul]
  have hint_μhalf : Integrable (fun z' : PhaseSpace d ↦
      smallJumpDensity α κ (1 / 2 : ℝ) (z - galileanShift (1 / 2 : ℝ) z')) μ_half :=
    (integrable_map_measure hint_μ₂.aestronglyMeasurable hgs_meas.aemeasurable).1 hint_μ₂
  have hm_dens : Measurable (fun z' : PhaseSpace d ↦
      ENNReal.ofReal (smallJumpDensity α κ (1 / 2 : ℝ) z')) :=
    ENNReal.measurable_ofReal.comp
      (contDiff_smallJumpDensity hd hα0 hα2 hκ hhalf_pos).continuous.measurable
  have hint_wd := hint_μhalf
  dsimp only [μ_half, ν₀] at hint_wd
  rw [hdens_half] at hint_wd
  have hint_vol : Integrable (fun z' : PhaseSpace d ↦
      smallJumpDensity α κ (1 / 2 : ℝ) z' *
        smallJumpDensity α κ (1 / 2 : ℝ) (z - galileanShift (1 / 2 : ℝ) z')) volume := by
    have h2 := (integrable_withDensity_iff hm_dens (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)).1
      hint_wd
    refine h2.congr (ae_of_all _ fun z' ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hnn_half z'), mul_comm]
  refine ⟨hint_vol, ?_⟩
  rw [hq_eq, integral_map hgs_meas.aemeasurable hint_μ₂.aestronglyMeasurable]
  dsimp only [μ_half, ν₀]
  rw [hdens_half,
    integral_withDensity_eq_integral_toReal_smul hm_dens
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)
      (fun z' ↦ smallJumpDensity α κ (1 / 2 : ℝ) (z - galileanShift (1 / 2 : ℝ) z'))]
  refine integral_congr_ae (ae_of_all _ fun z' ↦ ?_)
  change (ENNReal.ofReal (smallJumpDensity α κ (1 / 2 : ℝ) z')).toReal •
      smallJumpDensity α κ (1 / 2 : ℝ) (z - galileanShift (1 / 2 : ℝ) z') =
    smallJumpDensity α κ (1 / 2 : ℝ) z' *
      smallJumpDensity α κ (1 / 2 : ℝ) (z - galileanShift (1 / 2 : ℝ) z')
  rw [ENNReal.toReal_ofReal (hnn_half z'), smul_eq_mul]


end ScalingAndConvolutions

end Papers.arxiv_2410_18614
