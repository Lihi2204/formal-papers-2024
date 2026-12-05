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

public import Papers.arxiv_2410_18614.FourierDensity
public import Papers.arxiv_2410_18614.LevyItoSplitting
public import Papers.arxiv_2410_18614.Witnesses

import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Bochner.CharFun.Inversion
import TauCeti.Analysis.Bochner.Fourier.Convention
import TauCeti.Analysis.Bochner.Fourier.Nonneg

/-!
# Kinetic Heat Kernel Regularity, Positivity, and Law Density Representations

Fourier-analytic construction of the kinetic heat kernel $p_t^\nu(z)$, transition density
$p_t^\nu(z_0, z) = p_t^\nu(z - \theta_t(z_0))$, and small-jump density $q_t(z)$,
establishing $C^\infty$ smoothness, nonnegativity, unit total mass, probability-law
representations, and strict origin positivity for symmetric truncated small jumps for Haojie Hou
and Xicheng Zhang, *"Heat kernel estimates for nonlocal kinetic operators"* (`arXiv:2410.18614`),
proved in Lean with standard Lean axioms.

## Main declarations

* **Heat kernel and densities**: `kineticHeatKernel`, `kineticTransitionDensity`,
  `smallJumpDensity`, `kineticHeatKernel_eq_fourier_integral`, `contDiff_kineticHeatKernel`,
  `contDiff_smallJumpDensity`.
* **Smooth mixed-derivative bounds**: `norm_mixedSpaceVelFDeriv_le_iteratedFDeriv_of_contDiff`,
  `norm_mixedSpaceVelFDeriv_comp_scale_of_contDiff`.
* **Positivity, unit integral, and law representations**:
  `hasDensity_velocityLevyPath`, `kineticHeatKernel_nonneg`, `integrable_kineticHeatKernel`,
  `integral_kineticHeatKernel_eq_one`, `integral_kineticPathFrom_velocityLevyPath`,
  `hasDensity_smallJumpLevyPath`, `smallJumpDensity_nonneg`,
  `kineticHeatKernel_smallJump_const_one_restrict_zero_pos`.

## Source correspondence

* `Heat-Kernel-Estimate-11.18.tex`:
  * Section 1.1 & Section 1.3: `\label{DQ1}`, `\label{DY1}`.
  * Section 2: Fourier inversion, smoothness, nonnegativity, and `\label{LB-q}` origin positivity.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal FourierTransform Nat NNReal Real RealInnerProductSpace Topology

namespace Papers.arxiv_2410_18614

open scoped Papers.arxiv_2410_18614

section HeatKernelDefs

variable {d : ℕ}
local notation "Ed" => EuclideanSpace ℝ (Fin d)

/-- Real dimension of `PhaseSpace d` is $2d$. -/
theorem finrank_phaseSpace (d : ℕ) : Module.finrank ℝ (PhaseSpace d) = 2 * d := by
  rw [(phaseEquiv d).toLinearEquiv.finrank_eq, Module.finrank_prod,
    finrank_euclideanSpace_fin, two_mul]

/-- Kinetic heat kernel $p_t^\nu(z)$ at the origin on `PhaseSpace d`, defined via the inverse
Fourier transform of $v \mapsto \exp(-\phi_\nu(t, (-2\pi)v))$ in Mathlib's $2\pi$ convention so
that $p_t^\nu(z) = (2\pi)^{-2d}\,\mathrm{Re}\int_{\mathbb{R}^{2d}} e^{-i\langle w, z\rangle}
e^{-\phi_\nu(t, w)}\,\mathrm{d}w$. -/
@[expose] def kineticHeatKernel (ν : Measure Ed) (t : ℝ) (z : PhaseSpace d) : ℝ :=
  (𝓕⁻ (fun v : PhaseSpace d ↦
    Complex.exp (-kineticFourierExponent ν t ((-2 * Real.pi) • v))) z).re

theorem kineticHeatKernel_def (ν : Measure Ed) (t : ℝ) (z : PhaseSpace d) :
    kineticHeatKernel ν t z =
      (𝓕⁻ (fun v : PhaseSpace d ↦
        Complex.exp (-kineticFourierExponent ν t ((-2 * Real.pi) • v))) z).re := rfl

/-- Two-point kinetic transition density $p_t^\nu(z_0, z) = p_t^\nu(z - \theta_t(z_0))$. -/
@[expose] def kineticTransitionDensity (ν : Measure Ed) (t : ℝ) (z₀ z : PhaseSpace d) : ℝ :=
  kineticHeatKernel ν t (z - galileanShift t z₀)

theorem kineticTransitionDensity_def (ν : Measure Ed) (t : ℝ) (z₀ z : PhaseSpace d) :
    kineticTransitionDensity ν t z₀ z = kineticHeatKernel ν t (z - galileanShift t z₀) := rfl

@[simp, grind =]
theorem kineticTransitionDensity_zero_left (ν : Measure Ed) (t : ℝ) (z : PhaseSpace d) :
    kineticTransitionDensity ν t 0 z = kineticHeatKernel ν t z := by
  simp [kineticTransitionDensity_def]

/-- Small-jump kinetic heat-kernel density $q_t(z) = p_t^{\nu^{(0)}}(z)$ associated with
`smallJumpMeasure0 α κ`. -/
@[expose] def smallJumpDensity (α : ℝ) (κ : Ed → ℝ) (t : ℝ) (z : PhaseSpace d) : ℝ :=
  kineticHeatKernel (smallJumpMeasure0 α κ) t z

theorem smallJumpDensity_def (α : ℝ) (κ : Ed → ℝ) (t : ℝ) (z : PhaseSpace d) :
    smallJumpDensity α κ t z = kineticHeatKernel (smallJumpMeasure0 α κ) t z := rfl

/-- Exact $(2\pi)^{-2d}$ Fourier inversion integral formula for `kineticHeatKernel`:
$p_t^\nu(z) = (2\pi)^{-2d}\,\mathrm{Re}\int_{\mathbb{R}^{2d}} e^{-i\langle w, z\rangle}
e^{-\phi_\nu(t, w)}\,\mathrm{d}w$. -/
theorem kineticHeatKernel_eq_fourier_integral (ν : Measure Ed) (t : ℝ) (z : PhaseSpace d) :
    kineticHeatKernel ν t z =
      ((2 * Real.pi) ^ (2 * d))⁻¹ *
        (∫ w : PhaseSpace d, Complex.exp (-Complex.I * (⟪w, z⟫ : ℂ)) *
          Complex.exp (-kineticFourierExponent ν t w)).re := by
  let g : PhaseSpace d → ℂ := fun w ↦
    Complex.exp (-Complex.I * (⟪w, z⟫ : ℂ)) * Complex.exp (-kineticFourierExponent ν t w)
  have hcomp := Measure.integral_comp_smul (volume : Measure (PhaseSpace d)) g (-2 * Real.pi)
  have hpow : |((-2 * Real.pi) ^ Module.finrank ℝ (PhaseSpace d))⁻¹| =
      ((2 * Real.pi) ^ (2 * d))⁻¹ := by
    rw [finrank_phaseSpace, abs_inv, abs_pow, abs_mul, abs_neg, abs_two,
      abs_of_pos Real.pi_pos]
  rw [hpow] at hcomp
  rw [kineticHeatKernel_def, Real.fourierInv_eq']
  have heq : (∫ v : PhaseSpace d, Complex.exp (↑(2 * Real.pi * ⟪v, z⟫) * Complex.I) •
      Complex.exp (-kineticFourierExponent ν t ((-2 * Real.pi) • v))) =
      ∫ v : PhaseSpace d, g ((-2 * Real.pi) • v) := by
    refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
    change Complex.exp (↑(2 * Real.pi * ⟪v, z⟫) * Complex.I) •
        Complex.exp (-kineticFourierExponent ν t ((-2 * Real.pi) • v)) =
      Complex.exp (-Complex.I * (⟪(-2 * Real.pi) • v, z⟫ : ℂ)) *
        Complex.exp (-kineticFourierExponent ν t ((-2 * Real.pi) • v))
    rw [smul_eq_mul, real_inner_smul_left]
    congr 2
    push_cast
    ring
  rw [heq, hcomp, Complex.smul_re, smul_eq_mul]

/-- Representation of `kineticHeatKernel` via the forward Fourier transform `𝓕`. -/
theorem kineticHeatKernel_eq_re_fourier (ν : Measure Ed) (t : ℝ) :
    kineticHeatKernel ν t =
      fun z ↦ (Complex.reCLM (𝓕 (fun v : PhaseSpace d ↦
        Complex.exp (-kineticFourierExponent ν t ((2 * Real.pi) • v))) z)) := by
  ext z
  rw [kineticHeatKernel_def, Real.fourierInv_eq_fourier_comp_neg, Complex.reCLM_apply]
  have hf : (fun x : PhaseSpace d ↦
      Complex.exp (-kineticFourierExponent ν t ((-2 * Real.pi) • -x))) =
      fun v ↦ Complex.exp (-kineticFourierExponent ν t ((2 * Real.pi) • v)) := by
    ext x
    rw [smul_neg, ← neg_smul, show -(-2 * Real.pi) = 2 * Real.pi by ring]
  rw [hf]

/-! ### Smooth ($C^\infty$) mixed-derivative bounds on `PhaseSpace d` -/

/-- Pointwise bound $\|\nabla_x^{j_x} \nabla_v^{j_v} f(z)\| \le \|\nabla^{j_x + j_v} f(z)\|$
for $C^\infty$ functions (`ContDiff ℝ (⊤ : ℕ∞) f`) on `PhaseSpace d`. -/
theorem norm_mixedSpaceVelFDeriv_le_iteratedFDeriv_of_contDiff (jx jv : ℕ) {f : PhaseSpace d → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (z : PhaseSpace d) :
    ‖mixedSpaceVelFDeriv jx jv f z‖ ≤ ‖iteratedFDeriv ℝ (jx + jv) f z‖ :=
  norm_mixedSpaceVelFDeriv_le_iteratedFDeriv jx jv hf z

/-- Anisotropic scaling identity for mixed space-velocity Fréchet derivatives of $C^\infty$
functions (`ContDiff ℝ (⊤ : ℕ∞) f`). -/
theorem norm_mixedSpaceVelFDeriv_comp_scale_of_contDiff (jx jv : ℕ) {f : PhaseSpace d → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (a b : ℝ) (z : PhaseSpace d) :
    ‖mixedSpaceVelFDeriv jx jv (fun w ↦ f (phaseVec (a • phasePos w) (b • phaseVel w))) z‖ =
      |a| ^ jx * |b| ^ jv *
        ‖mixedSpaceVelFDeriv jx jv f (phaseVec (a • phasePos z) (b • phaseVel z))‖ :=
  norm_mixedSpaceVelFDeriv_comp_scale jx jv hf a b z

/-! ### Uniform coercivity and stretched-exponential moment integrability -/

/-- Real part formula
$\mathrm{Re}\,\psi_\nu(\zeta) = \int (1 - \cos\langle \zeta, x\rangle)\,\nu(dx)$
for any Lévy measure $\nu$. -/
theorem re_kineticLevyExponent_eq {ν : Measure Ed} (hν : IsLevyMeasure ν) (ζ : Ed) :
    (kineticLevyExponent ν ζ).re = ∫ x, (1 - Real.cos ⟪ζ, x⟫) ∂ν := by
  have hball : Integrable (ballLevyIntegrand ζ) ν := hν.integrable_ballLevyIntegrand ζ
  have hsph : Integrable (fun x : Ed ↦
      (sphere (0 : Ed) 1).indicator (fun y ↦ Complex.I * (⟪ζ, y⟫ : ℂ)) x) ν :=
    (hν.integrable_min_one_norm_sq.const_mul ‖ζ‖).mono'
      ((by fun_prop : Measurable fun y : Ed ↦ Complex.I * (⟪ζ, y⟫ : ℂ)).indicator
        isClosed_sphere.measurableSet).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        by_cases hx : x ∈ sphere (0 : Ed) 1
        · have hx1 : ‖x‖ = 1 := by simpa using hx
          rw [Set.indicator_of_mem hx, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
            Real.norm_eq_abs, hx1, one_pow, min_self, mul_one]
          simpa [hx1] using abs_real_inner_le_norm ζ x
        · simp only [Set.indicator_of_notMem hx, norm_zero]
          exact mul_nonneg (norm_nonneg ζ) (le_min zero_le_one (sq_nonneg _)))
  have hsum : (fun x : Ed ↦ 1 - Complex.exp (Complex.I * (⟪ζ, x⟫ : ℂ)) +
      (closedBall (0 : Ed) 1).indicator (fun y ↦ Complex.I * (⟪ζ, y⟫ : ℂ)) x) =
      fun x ↦ ballLevyIntegrand ζ x +
        (sphere (0 : Ed) 1).indicator (fun y ↦ Complex.I * (⟪ζ, y⟫ : ℂ)) x := by
    ext x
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
  rw [kineticLevyExponent_def, hsum, integral_add hball hsph, Complex.add_re]
  have h1 : (∫ x, ballLevyIntegrand ζ x ∂ν).re = ∫ x, (1 - Real.cos ⟪ζ, x⟫) ∂ν := by
    have hre : (∫ x, ballLevyIntegrand ζ x ∂ν).re = ∫ x, (ballLevyIntegrand ζ x).re ∂ν := by
      simpa using (Complex.reCLM.integral_comp_comm hball).symm
    rw [hre]
    exact integral_congr_ae (ae_of_all _ fun x ↦ re_ballLevyIntegrand ζ x)
  have h2 : (∫ x, (sphere (0 : Ed) 1).indicator
      (fun y ↦ Complex.I * (⟪ζ, y⟫ : ℂ)) x ∂ν).re = 0 := by
    have hre : (∫ x, (sphere (0 : Ed) 1).indicator
        (fun y ↦ Complex.I * (⟪ζ, y⟫ : ℂ)) x ∂ν).re =
        ∫ x, ((sphere (0 : Ed) 1).indicator
          (fun y ↦ Complex.I * (⟪ζ, y⟫ : ℂ)) x).re ∂ν := by
      simpa using (Complex.reCLM.integral_comp_comm hsph).symm
    rw [hre]
    refine integral_eq_zero_of_ae (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ sphere (0 : Ed) 1
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx]
  rw [h1, h2, add_zero]

/-- Uniform coercivity bound for $\mathrm{Re}\,\phi_{\nu^{(0)}}(1, w)$ with
constant $c' > 0$ depending only on $d$ and $\alpha$ (independent of $\kappa$). -/
theorem re_kineticFourierExponent_smallJump_ge_uniform (hd : 1 ≤ d) {α : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ) (w : PhaseSpace d),
      c' * hκ.κ₀ * min (‖w‖ ^ 2) (‖w‖ ^ α) ≤
        (kineticFourierExponent (smallJumpMeasure0 α κ) 1 w).re :=
  re_kineticFourierExponent_smallJump_ge hd hα0 hα2

/-- Coercivity bound for any Lévy measure $\nu$ dominating a radius-$r_0$ small-jump ball
`(smallJumpMeasure0 α κ).restrict (closedBall 0 r₀)` ($0 < r_0 \le 1$) at time $t > 0$. -/
theorem re_kineticFourierExponent_ge_of_dom_ball (hd : 1 ≤ d) {α : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hr₀1 : r₀ ≤ 1)
    {ν : Measure Ed} (hν : IsLevyMeasure ν)
    (hν_dom : (smallJumpMeasure0 α κ).restrict (closedBall (0 : Ed) r₀) ≤ ν)
    {t : ℝ} (ht : 0 < t) :
    ∃ c_t : ℝ, 0 < c_t ∧ ∀ w : PhaseSpace d,
      0 ≤ (kineticFourierExponent ν t w).re ∧
        (1 ≤ ‖w‖ → c_t * ‖w‖ ^ α ≤ (kineticFourierExponent ν t w).re) := by
  obtain ⟨c', hc'_pos, hc'⟩ := re_kineticFourierExponent_smallJump_ge_uniform hd hα0 hα2
  let h1_ker : IsStableLikeKernel (fun _ : Ed ↦ (1 : ℝ)) := isStableLikeKernel_const_one hd
  have hν_one := isLevyMeasure_smallJumpMeasure0 hd hα0 hα2 h1_ker
  let ν_r := (smallJumpMeasure0 α κ).restrict (closedBall (0 : Ed) r₀)
  have hL0 := isLevyMeasure_smallJumpMeasure0 hd hα0 hα2 hκ
  have hL_r : IsLevyMeasure ν_r :=
    ⟨le_antisymm ((Measure.restrict_apply_le _ _).trans hL0.1.le) bot_le,
      (lintegral_mono' Measure.restrict_le_self le_rfl).trans_lt hL0.2⟩
  -- Compare Re ψ_{ν_r}(ζ) ≥ κ₀ r₀^{-α} Re ψ_{ν_{1,0}}(r₀ • ζ) by rescaling x = r₀ • y
  have hψ_scale : ∀ ζ : Ed,
      hκ.κ₀ * r₀ ^ (-α) *
          (kineticLevyExponent (smallJumpMeasure0 α (fun _ : Ed ↦ (1 : ℝ))) (r₀ • ζ)).re ≤
        (kineticLevyExponent ν_r ζ).re := fun ζ ↦ by
    rw [re_kineticLevyExponent_eq hν_one (r₀ • ζ), re_kineticLevyExponent_eq hL_r ζ]
    have hd1 : Measurable fun y : Ed ↦
        ENNReal.ofReal (if y = 0 then 0 else (1 : ℝ) * ‖y‖ ^ (-(d + α : ℝ))) :=
      Measurable.ennreal_ofReal (Measurable.ite (measurableSet_singleton 0) measurable_const
        (measurable_const.mul (continuous_norm.measurable.pow_const _)))
    have hdk : Measurable fun x : Ed ↦
        ENNReal.ofReal (if x = 0 then 0 else κ x * ‖x‖ ^ (-(d + α : ℝ))) :=
      Measurable.ennreal_ofReal (Measurable.ite (measurableSet_singleton 0) measurable_const
        (hκ.measurable_κ.mul (continuous_norm.measurable.pow_const _)))
    have hcb_inter : closedBall (0 : Ed) 1 ∩ closedBall (0 : Ed) r₀ = closedBall (0 : Ed) r₀ :=
      inter_eq_right.2 (Metric.closedBall_subset_closedBall hr₀1)
    have hνr_eq : ν_r = (stableLikeLevyMeasure α κ).restrict (closedBall (0 : Ed) r₀) := by
      dsimp [ν_r]; rw [smallJumpMeasure0_def, Measure.restrict_restrict measurableSet_closedBall,
        inter_comm, hcb_inter]
    have hint_r := hL_r.integrable_one_sub_cos ζ
    rw [hνr_eq, stableLikeLevyMeasure_def, restrict_withDensity measurableSet_closedBall,
      integrable_withDensity_iff hdk (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hint_r
    have hint_1 := hν_one.integrable_one_sub_cos (r₀ • ζ)
    rw [smallJumpMeasure0_def, stableLikeLevyMeasure_def,
      restrict_withDensity measurableSet_closedBall,
      integrable_withDensity_iff hd1 (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hint_1
    rw [hνr_eq, smallJumpMeasure0_def, stableLikeLevyMeasure_def, stableLikeLevyMeasure_def,
      setIntegral_withDensity_eq_setIntegral_toReal_smul hd1
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) _ measurableSet_closedBall,
      setIntegral_withDensity_eq_setIntegral_toReal_smul hdk
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) _ measurableSet_closedBall]
    let g₀ : Ed → ℝ := (closedBall (0 : Ed) r₀).indicator fun x ↦
      (if x = 0 then 0 else hκ.κ₀ * ‖x‖ ^ (-(d + α : ℝ))) * (1 - Real.cos ⟪ζ, x⟫)
    have hg₀_le : ∫ x in closedBall (0 : Ed) r₀,
        (if x = 0 then 0 else hκ.κ₀ * ‖x‖ ^ (-(d + α : ℝ))) * (1 - Real.cos ⟪ζ, x⟫) ≤
        ∫ x in closedBall (0 : Ed) r₀,
          (ENNReal.ofReal (if x = 0 then 0 else κ x * ‖x‖ ^ (-(d + α : ℝ)))).toReal •
            (1 - Real.cos ⟪ζ, x⟫) := by
      have hg₀_int : IntegrableOn (fun x : Ed ↦
          (if x = 0 then 0 else hκ.κ₀ * ‖x‖ ^ (-(d + α : ℝ))) * (1 - Real.cos ⟪ζ, x⟫))
          (closedBall (0 : Ed) r₀) volume := by
        refine (hint_r.congr (ae_of_all _ fun x ↦ mul_comm _ _)).mono' ?_ (ae_of_all _ fun x ↦ ?_)
        · exact ((Measurable.ite (measurableSet_singleton 0) measurable_const
            (measurable_const.mul (continuous_norm.measurable.pow_const _))).mul
            (continuous_const.sub (Real.continuous_cos.comp
              (continuous_const.inner continuous_id))).measurable).aestronglyMeasurable.restrict
        · by_cases hx0 : x = 0
          · simp [hx0]
          · have hcos_nn : 0 ≤ 1 - Real.cos ⟪ζ, x⟫ := sub_nonneg.2 (Real.cos_le_one _)
            rw [ite_eq_right hx0, ite_eq_right hx0, Real.norm_of_nonneg
              (mul_nonneg (mul_nonneg hκ.κ₀_pos.le (Real.rpow_nonneg (norm_nonneg x) _)) hcos_nn),
              ENNReal.toReal_ofReal (mul_nonneg (hκ.κ₀_pos.le.trans (hκ.lower x))
                (Real.rpow_nonneg (norm_nonneg x) _))]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (hκ.lower x) (Real.rpow_nonneg (norm_nonneg x) _))
              hcos_nn
      refine setIntegral_mono_on hg₀_int (hint_r.congr (ae_of_all _ fun x ↦ mul_comm _ _))
        measurableSet_closedBall fun x _ ↦ ?_
      by_cases hx0 : x = 0
      · simp [hx0]
      · have hcos_nn : 0 ≤ 1 - Real.cos ⟪ζ, x⟫ := sub_nonneg.2 (Real.cos_le_one _)
        rw [ite_eq_right hx0, ite_eq_right hx0, ENNReal.toReal_ofReal
          (mul_nonneg (hκ.κ₀_pos.le.trans (hκ.lower x)) (Real.rpow_nonneg (norm_nonneg x) _)),
          smul_eq_mul]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hκ.lower x) (Real.rpow_nonneg (norm_nonneg x) _)) hcos_nn
    refine le_trans ?_ hg₀_le
    rw [← integral_indicator measurableSet_closedBall,
      ← integral_indicator measurableSet_closedBall]
    have hsmul' : ∫ x : Ed, g₀ x = r₀ ^ d * ∫ y : Ed, g₀ (r₀ • y) := by
      have hs2 := Measure.integral_comp_smul_of_nonneg (volume : Measure Ed) g₀ r₀ (hR := hr₀.le)
      rw [finrank_euclideanSpace_fin, smul_eq_mul] at hs2
      have := congrArg (r₀ ^ d * ·) hs2
      rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero d hr₀.ne'), one_mul] at this
      exact this.symm
    rw [hsmul']
    refine le_of_eq ?_
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    have hmem : r₀ • y ∈ closedBall (0 : Ed) r₀ ↔ y ∈ closedBall (0 : Ed) 1 := by
      simp only [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos hr₀]
      exact ⟨fun h ↦ (mul_le_iff_le_one_right hr₀).1 h,
        fun h ↦ (mul_le_iff_le_one_right hr₀).2 h⟩
    by_cases hy : y ∈ closedBall (0 : Ed) 1
    · have hyr : r₀ • y ∈ closedBall (0 : Ed) r₀ := hmem.2 hy
      dsimp [g₀]
      rw [Set.indicator_of_mem hy, Set.indicator_of_mem hyr]
      by_cases hy0 : y = 0
      · simp [hy0]
      · have hyr0 : r₀ • y ≠ 0 := smul_ne_zero hr₀.ne' hy0
        rw [ite_eq_right hy0, ite_eq_right hyr0, one_mul, ENNReal.toReal_ofReal
          (Real.rpow_nonneg (norm_nonneg y) _), norm_smul, Real.norm_eq_abs,
          abs_of_pos hr₀, Real.mul_rpow hr₀.le (norm_nonneg y), real_inner_smul_left,
          real_inner_smul_right]
        have hrpow : r₀ ^ d * r₀ ^ (-(d + α : ℝ)) = r₀ ^ (-α) := by
          rw [← Real.rpow_natCast r₀ d, ← Real.rpow_add hr₀]
          congr 1; ring
        calc hκ.κ₀ * r₀ ^ (-α) * (‖y‖ ^ (-(d + α : ℝ)) * (1 - Real.cos (r₀ * ⟪ζ, y⟫)))
            = hκ.κ₀ * (r₀ ^ d * r₀ ^ (-(d + α : ℝ))) * ‖y‖ ^ (-(d + α : ℝ)) *
                (1 - Real.cos (r₀ * ⟪ζ, y⟫)) := by rw [hrpow]; ring
          _ = r₀ ^ d * (hκ.κ₀ * (r₀ ^ (-(d + α : ℝ)) * ‖y‖ ^ (-(d + α : ℝ))) *
                (1 - Real.cos (r₀ * ⟪ζ, y⟫))) := by ring
    · have hyr : r₀ • y ∉ closedBall (0 : Ed) r₀ := fun h ↦ hy (hmem.1 h)
      dsimp [g₀]
      rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hyr, mul_zero, mul_zero]
  have hψ_dom : ∀ ζ : Ed, (kineticLevyExponent ν_r ζ).re ≤ (kineticLevyExponent ν ζ).re :=
    fun ζ ↦ by
      rw [re_kineticLevyExponent_eq hL_r ζ, re_kineticLevyExponent_eq hν ζ]
      have hl1 := ofReal_integral_eq_lintegral_ofReal (hL_r.integrable_one_sub_cos ζ)
        (ae_of_all _ fun x ↦ sub_nonneg.2 (Real.cos_le_one _))
      have hl2 := ofReal_integral_eq_lintegral_ofReal (hν.integrable_one_sub_cos ζ)
        (ae_of_all _ fun x ↦ sub_nonneg.2 (Real.cos_le_one _))
      have hlint : ∫⁻ x, ENNReal.ofReal (1 - Real.cos ⟪ζ, x⟫) ∂ν_r ≤
          ∫⁻ x, ENNReal.ofReal (1 - Real.cos ⟪ζ, x⟫) ∂ν := lintegral_mono' hν_dom le_rfl
      rw [← hl1, ← hl2] at hlint
      exact (ENNReal.ofReal_le_ofReal_iff
        (integral_nonneg fun x ↦ sub_nonneg.2 (Real.cos_le_one _))).1 hlint
  let a : ℝ := r₀ * min t 1
  have ha_pos : 0 < a := mul_pos hr₀ (lt_min ht zero_lt_one)
  have hr₀_rpow : 0 < r₀ ^ (-α) := Real.rpow_pos_of_pos hr₀ (-α)
  have hmin_a : 0 < min (a ^ 2) (a ^ α) :=
    lt_min (sq_pos_of_pos ha_pos) (Real.rpow_pos_of_pos ha_pos α)
  let c_t : ℝ := c' * hκ.κ₀ * r₀ ^ (-α) * t * min (a ^ 2) (a ^ α)
  have hct_pos : 0 < c_t :=
    mul_pos (mul_pos (mul_pos (mul_pos hc'_pos hκ.κ₀_pos) hr₀_rpow) ht) hmin_a
  refine ⟨c_t, hct_pos, fun w ↦ ?_⟩
  rw [kineticFourierExponent_eq_smul_one, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  let wt := phaseVec (t • phasePos w) (phaseVel w)
  have hcont_1 := continuous_kineticLevyExponent hν_one
  have hcont_ν := continuous_kineticLevyExponent hν
  have hre_ν : (kineticFourierExponent ν 1 wt).re =
      ∫ s in (0 : ℝ)..1, (kineticLevyExponent ν (s • phasePos wt + phaseVel wt)).re := by
    rw [kineticFourierExponent_def]
    simpa using (Complex.reCLM.intervalIntegral_comp_comm
      ((hcont_ν.comp (by fun_prop : Continuous fun s : ℝ ↦ s • phasePos wt + phaseVel wt))
        |>.intervalIntegrable 0 1)).symm
  have hre_1 : (kineticFourierExponent (smallJumpMeasure0 α (fun _ : Ed ↦ (1 : ℝ))) 1
      (r₀ • wt)).re =
      ∫ s in (0 : ℝ)..1,
        (kineticLevyExponent (smallJumpMeasure0 α (fun _ : Ed ↦ (1 : ℝ)))
          (r₀ • (s • phasePos wt + phaseVel wt))).re := by
    rw [kineticFourierExponent_def]
    have hcongr : ∫ s in (0 : ℝ)..1,
          kineticLevyExponent (smallJumpMeasure0 α (fun _ : Ed ↦ (1 : ℝ)))
            (s • phasePos (r₀ • wt) + phaseVel (r₀ • wt)) =
        ∫ s in (0 : ℝ)..1,
          kineticLevyExponent (smallJumpMeasure0 α (fun _ : Ed ↦ (1 : ℝ)))
            (r₀ • (s • phasePos wt + phaseVel wt)) :=
      intervalIntegral.integral_congr fun s _ ↦ by
        congr 1; simp [smul_add, smul_comm r₀ s]
    rw [hcongr]
    simpa using (Complex.reCLM.intervalIntegral_comp_comm
      ((hcont_1.comp
        (by fun_prop : Continuous fun s : ℝ ↦ r₀ • (s • phasePos wt + phaseVel wt)))
        |>.intervalIntegrable 0 1)).symm
  have hint_1 := (Complex.continuous_re.comp (hcont_1.comp
    (by fun_prop : Continuous fun s : ℝ ↦ r₀ • (s • phasePos wt + phaseVel wt))))
    |>.intervalIntegrable (μ := volume) 0 1
  have hint_ν := (Complex.continuous_re.comp (hcont_ν.comp
    (by fun_prop : Continuous fun s : ℝ ↦ s • phasePos wt + phaseVel wt)))
    |>.intervalIntegrable (μ := volume) 0 1
  have hbound_wt : c' * hκ.κ₀ * r₀ ^ (-α) * min (‖r₀ • wt‖ ^ 2) (‖r₀ • wt‖ ^ α) ≤
      (kineticFourierExponent ν 1 wt).re := by
    have hc1 := hc' h1_ker (r₀ • wt)
    have hk0_one : h1_ker.κ₀ = 1 := rfl
    rw [hk0_one, mul_one] at hc1
    calc c' * hκ.κ₀ * r₀ ^ (-α) * min (‖r₀ • wt‖ ^ 2) (‖r₀ • wt‖ ^ α)
        = (hκ.κ₀ * r₀ ^ (-α)) * (c' * min (‖r₀ • wt‖ ^ 2) (‖r₀ • wt‖ ^ α)) := by ring
      _ ≤ (hκ.κ₀ * r₀ ^ (-α)) *
            (kineticFourierExponent (smallJumpMeasure0 α (fun _ : Ed ↦ (1 : ℝ))) 1 (r₀ • wt)).re :=
          mul_le_mul_of_nonneg_left hc1 (mul_nonneg hκ.κ₀_pos.le hr₀_rpow.le)
      _ = ∫ s in (0 : ℝ)..1, hκ.κ₀ * r₀ ^ (-α) *
            (kineticLevyExponent (smallJumpMeasure0 α (fun _ : Ed ↦ (1 : ℝ)))
              (r₀ • (s • phasePos wt + phaseVel wt))).re := by
          rw [hre_1, intervalIntegral.integral_const_mul]
      _ ≤ ∫ s in (0 : ℝ)..1,
            (kineticLevyExponent ν (s • phasePos wt + phaseVel wt)).re :=
          intervalIntegral.integral_mono_on zero_le_one (hint_1.const_mul _) hint_ν
            fun s _ ↦ (hψ_scale _).trans (hψ_dom _)
      _ = (kineticFourierExponent ν 1 wt).re := hre_ν.symm
  have hmin_wt_nn : 0 ≤ min (‖r₀ • wt‖ ^ 2) (‖r₀ • wt‖ ^ α) :=
    le_min (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
  refine ⟨mul_nonneg ht.le (le_trans (mul_nonneg
    (mul_nonneg (mul_nonneg hc'_pos.le hκ.κ₀_pos.le) hr₀_rpow.le) hmin_wt_nn) hbound_wt),
    fun hw1 ↦ ?_⟩
  have hwt_norm : a * ‖w‖ ≤ ‖r₀ • wt‖ := by
    have hm_nn : 0 ≤ min t 1 := le_min ht.le zero_le_one
    have hsq : (min t 1 * ‖w‖) ^ 2 ≤ ‖wt‖ ^ 2 := by
      rw [mul_pow, norm_phaseSpace_sq w, norm_phaseVec_sq, norm_smul, Real.norm_eq_abs,
        abs_of_pos ht, mul_pow]
      have ht_le : (min t 1) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hm_nn (min_le_left t 1) 2
      have h1_le : (min t 1) ^ 2 ≤ 1 := by
        simpa using pow_le_pow_left₀ hm_nn (min_le_right t 1) 2
      nlinarith [sq_nonneg ‖phasePos w‖, sq_nonneg ‖phaseVel w‖]
    have h1 : min t 1 * ‖w‖ ≤ ‖wt‖ :=
      le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg wt) hsq
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr₀]
    dsimp [a]
    nlinarith
  have hmin_ge : min (a ^ 2) (a ^ α) * ‖w‖ ^ α ≤ min (‖r₀ • wt‖ ^ 2) (‖r₀ • wt‖ ^ α) := by
    have hw_pos : 0 < ‖w‖ := lt_of_lt_of_le zero_lt_one hw1
    have h1 : a ^ 2 * ‖w‖ ^ α ≤ ‖r₀ • wt‖ ^ 2 := by
      calc a ^ 2 * ‖w‖ ^ α
          ≤ a ^ 2 * ‖w‖ ^ ((2 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hw1 (by exact_mod_cast hα2.le)) (sq_nonneg a)
        _ = (a * ‖w‖) ^ 2 := by rw [Real.rpow_natCast]; dsimp [a]; ring
        _ ≤ ‖r₀ • wt‖ ^ 2 := pow_le_pow_left₀ (by positivity) hwt_norm 2
    have h2 : a ^ α * ‖w‖ ^ α ≤ ‖r₀ • wt‖ ^ α := by
      rw [← Real.mul_rpow ha_pos.le hw_pos.le]
      exact Real.rpow_le_rpow (by positivity) hwt_norm hα0.le
    exact le_min ((mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans h1)
      ((mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans h2)
  calc c_t * ‖w‖ ^ α
      = t * (c' * hκ.κ₀ * r₀ ^ (-α) * (min (a ^ 2) (a ^ α) * ‖w‖ ^ α)) := by dsimp [c_t]; ring
    _ ≤ t * (c' * hκ.κ₀ * r₀ ^ (-α) * min (‖r₀ • wt‖ ^ 2) (‖r₀ • wt‖ ^ α)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmin_ge
          (mul_nonneg (mul_nonneg hc'_pos.le hκ.κ₀_pos.le) hr₀_rpow.le)) ht.le
    _ ≤ t * (kineticFourierExponent ν 1 wt).re :=
        mul_le_mul_of_nonneg_left hbound_wt ht.le

/-- Stretched-exponential polynomial moments `w ↦ ‖w‖^m * exp(-c * ‖w‖^α)` are integrable on
`PhaseSpace d` for all $c > 0$, $\alpha > 0$, and $m \in \mathbb{N}$. -/
theorem integrable_pow_mul_exp_neg_rpow {α c : ℝ} (hα0 : 0 < α) (hc : 0 < c) (m : ℕ) :
    Integrable (fun w : PhaseSpace d ↦ ‖w‖ ^ m * Real.exp (-c * ‖w‖ ^ α)) volume := by
  let r : ℝ := (2 * d + 1 : ℕ)
  have hfin : (Module.finrank ℝ (PhaseSpace d) : ℝ) < r := by
    rw [finrank_phaseSpace]; dsimp [r]; exact_mod_cast Nat.lt_succ_self (2 * d)
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hdom_base : Integrable (fun w : PhaseSpace d ↦ (1 + ‖w‖) ^ (-r)) volume :=
    integrable_one_add_norm hfin
  let N : ℕ := Nat.ceil ((m + r) / α) + 1
  have hN_ge : (m : ℝ) + r ≤ (N : ℝ) * α := by
    have h1 : (m + r) / α ≤ (N : ℝ) := by
      dsimp [N]; push_cast
      linarith [Nat.le_ceil ((m + r) / α)]
    rwa [div_le_iff₀ hα0] at h1
  let B : ℝ := max (2 ^ r) (2 ^ r * (N ! : ℝ) / c ^ N)
  have hmeas_int : Measurable (fun w : PhaseSpace d ↦
      ‖w‖ ^ m * Real.exp (-c * ‖w‖ ^ α)) :=
    (continuous_norm.measurable.pow_const m).mul
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul (continuous_norm.measurable.pow_const α)))
  refine (hdom_base.const_mul B).mono' hmeas_int.aestronglyMeasurable (ae_of_all _ fun w ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg w) m) (Real.exp_pos _).le)]
  by_cases hw1 : ‖w‖ ≤ 1
  · have hpow1 : ‖w‖ ^ m ≤ 1 := pow_le_one₀ (norm_nonneg w) hw1
    have hexp1 : Real.exp (-c * ‖w‖ ^ α) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [Real.rpow_nonneg (norm_nonneg w) α])
    have h1w : (1 + ‖w‖) ^ r ≤ 2 ^ r :=
      Real.rpow_le_rpow (by positivity) (by linarith) hr_pos.le
    have hinv : (2 ^ r)⁻¹ ≤ (1 + ‖w‖) ^ (-r) := by
      rw [Real.rpow_neg (by positivity)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _) h1w
    calc ‖w‖ ^ m * Real.exp (-c * ‖w‖ ^ α)
        ≤ 1 * 1 := mul_le_mul hpow1 hexp1 (Real.exp_pos _).le zero_le_one
      _ = 2 ^ r * (2 ^ r)⁻¹ := by
          rw [one_mul, ← mul_inv_cancel₀ (Real.rpow_pos_of_pos zero_lt_two r).ne']
      _ ≤ B * (1 + ‖w‖) ^ (-r) :=
          mul_le_mul (le_max_left _ _) hinv (by positivity)
            (le_trans (by positivity) (le_max_left _ _))
  · push Not at hw1
    have hw_pos : 0 < ‖w‖ := zero_lt_one.trans hw1
    have hfac := Real.pow_div_factorial_le_exp (c * ‖w‖ ^ α)
      (mul_nonneg hc.le (Real.rpow_nonneg hw_pos.le α)) N
    have hcN_pos : 0 < c ^ N := pow_pos hc N
    have hwN_pos : 0 < ‖w‖ ^ ((N : ℝ) * α) := Real.rpow_pos_of_pos hw_pos _
    have hpow_eq : (c * ‖w‖ ^ α) ^ N = c ^ N * ‖w‖ ^ ((N : ℝ) * α) := by
      rw [mul_pow, ← Real.rpow_natCast (‖w‖ ^ α) N, ← Real.rpow_mul hw_pos.le, mul_comm α]
    have hexp_le : Real.exp (-c * ‖w‖ ^ α) ≤ (N ! : ℝ) / (c ^ N * ‖w‖ ^ ((N : ℝ) * α)) := by
      rw [neg_mul, Real.exp_neg, inv_eq_one_div,
        div_le_div_iff₀ (Real.exp_pos _) (mul_pos hcN_pos hwN_pos), one_mul, ← hpow_eq]
      exact (div_le_iff₀ (Nat.cast_pos.2 (Nat.factorial_pos N))).1 hfac |>.trans_eq (mul_comm _ _)
    have h1w : (1 + ‖w‖) ^ r ≤ 2 ^ r * ‖w‖ ^ r := by
      rw [← Real.mul_rpow zero_le_two hw_pos.le]
      exact Real.rpow_le_rpow (by positivity) (by linarith) hr_pos.le
    have hmr_le : ‖w‖ ^ m * (1 + ‖w‖) ^ r ≤ 2 ^ r * ‖w‖ ^ ((N : ℝ) * α) := by
      calc ‖w‖ ^ m * (1 + ‖w‖) ^ r
          ≤ ‖w‖ ^ m * (2 ^ r * ‖w‖ ^ r) := mul_le_mul_of_nonneg_left h1w (by positivity)
        _ = 2 ^ r * (‖w‖ ^ (m : ℝ) * ‖w‖ ^ r) := by rw [← Real.rpow_natCast ‖w‖ m]; ring
        _ = 2 ^ r * ‖w‖ ^ ((m : ℝ) + r) := by rw [← Real.rpow_add hw_pos]
        _ ≤ 2 ^ r * ‖w‖ ^ ((N : ℝ) * α) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hw1.le hN_ge)
              (by positivity)
    calc ‖w‖ ^ m * Real.exp (-c * ‖w‖ ^ α)
        ≤ ‖w‖ ^ m * ((N ! : ℝ) / (c ^ N * ‖w‖ ^ ((N : ℝ) * α))) :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ ≤ (2 ^ r * (N ! : ℝ) / c ^ N) * (1 + ‖w‖) ^ (-r) := by
          have h1wr_pos : 0 < (1 + ‖w‖) ^ r := Real.rpow_pos_of_pos (by positivity) r
          rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, le_div_iff₀ h1wr_pos]
          have hstep1 : ‖w‖ ^ m * ((N ! : ℝ) / (c ^ N * ‖w‖ ^ ((N : ℝ) * α))) * (1 + ‖w‖) ^ r =
              ((N ! : ℝ) * (‖w‖ ^ m * (1 + ‖w‖) ^ r)) / (c ^ N * ‖w‖ ^ ((N : ℝ) * α)) := by ring
          have hstep2 : 2 ^ r * (N ! : ℝ) / c ^ N =
              ((N ! : ℝ) * (2 ^ r * ‖w‖ ^ ((N : ℝ) * α))) / (c ^ N * ‖w‖ ^ ((N : ℝ) * α)) := by
            field_simp [hcN_pos.ne', hwN_pos.ne']
          rw [hstep1, hstep2]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hmr_le (by positivity))
            (mul_pos hcN_pos hwN_pos).le
      _ ≤ B * (1 + ‖w‖) ^ (-r) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- Continuity of $w \mapsto \phi_\nu(t, w)$ for any Lévy measure $\nu$ and $t \in \mathbb{R}$. -/
theorem continuous_kineticFourierExponent {ν : Measure Ed} (hν : IsLevyMeasure ν) (t : ℝ) :
    Continuous (kineticFourierExponent ν t) := by
  let f : PhaseSpace d × ℝ → ℂ := fun p ↦
    kineticLevyExponent ν (p.2 • phasePos p.1 + phaseVel p.1)
  have hf : Continuous f :=
    (continuous_kineticLevyExponent hν).comp
      ((continuous_snd.smul (continuous_phasePos.comp continuous_fst)).add
        (continuous_phaseVel.comp continuous_fst))
  exact contDiff_zero.1
    ((contDiff_zero.2 hf).parametric_intervalIntegral (μ := volume) (a := 0) (b := t))

/-- Polynomial moments `w ↦ ‖w‖^m * ‖exp(-φ_ν(t, w))‖` are integrable for every $t > 0$ and every
Lévy measure $\nu$ dominating `(smallJumpMeasure0 α κ).restrict (closedBall 0 r₀)`. -/
theorem integrable_pow_mul_cexp_neg_kineticFourierExponent (hd : 1 ≤ d) {α : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hr₀1 : r₀ ≤ 1)
    {ν : Measure Ed} (hν : IsLevyMeasure ν)
    (hν_dom : (smallJumpMeasure0 α κ).restrict (closedBall (0 : Ed) r₀) ≤ ν)
    {t : ℝ} (ht : 0 < t) (m : ℕ) :
    Integrable (fun w : PhaseSpace d ↦
      ‖w‖ ^ m * ‖Complex.exp (-kineticFourierExponent ν t w)‖) volume := by
  obtain ⟨c_t, hct_pos, hct⟩ :=
    re_kineticFourierExponent_ge_of_dom_ball hd hα0 hα2 hκ hr₀ hr₀1 hν hν_dom ht
  have hcont_φ := continuous_kineticFourierExponent hν t
  have hcb_int : Integrable
      ((closedBall (0 : PhaseSpace d) 1).indicator fun _ : PhaseSpace d ↦ (1 : ℝ)) volume :=
    (integrableOn_const (isCompact_closedBall (0 : PhaseSpace d) 1).measure_lt_top.ne)
      |>.integrable_indicator measurableSet_closedBall
  have hmeas_m : Measurable (fun w : PhaseSpace d ↦
      ‖w‖ ^ m * ‖Complex.exp (-kineticFourierExponent ν t w)‖) :=
    (continuous_norm.measurable.pow_const m).mul
      (Complex.continuous_exp.comp hcont_φ.neg).norm.measurable
  refine (hcb_int.add (integrable_pow_mul_exp_neg_rpow hα0 hct_pos m)).mono'
    hmeas_m.aestronglyMeasurable
    (ae_of_all _ fun w ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg w) m) (norm_nonneg _)),
    Complex.norm_exp, Complex.neg_re]
  by_cases hw : w ∈ closedBall (0 : PhaseSpace d) 1
  · have hw1 : ‖w‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
    dsimp only [Pi.add_apply]
    rw [Set.indicator_of_mem hw]
    have hpow1 : ‖w‖ ^ m ≤ 1 := pow_le_one₀ (norm_nonneg w) hw1
    have hexp1 : Real.exp (-(kineticFourierExponent ν t w).re) ≤ 1 :=
      Real.exp_le_one_iff.2 (by linarith [(hct w).1])
    calc ‖w‖ ^ m * Real.exp (-(kineticFourierExponent ν t w).re)
        ≤ 1 * 1 := mul_le_mul hpow1 hexp1 (Real.exp_pos _).le zero_le_one
      _ ≤ 1 + ‖w‖ ^ m * Real.exp (-c_t * ‖w‖ ^ α) := by
          linarith [mul_nonneg (pow_nonneg (norm_nonneg w) m) (Real.exp_pos (-c_t * ‖w‖ ^ α)).le]
  · have hw1 : 1 < ‖w‖ := by
      simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hw
    dsimp only [Pi.add_apply]
    rw [Set.indicator_of_notMem hw, zero_add]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (by linarith [(hct w).2 hw1.le]))
      (pow_nonneg (norm_nonneg w) m)

/-- Integrability of $w \mapsto \exp(-\phi_\nu(t, w))$ for $t > 0$ under ball domination. -/
theorem integrable_cexp_neg_kineticFourierExponent (hd : 1 ≤ d) {α : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hr₀1 : r₀ ≤ 1)
    {ν : Measure Ed} (hν : IsLevyMeasure ν)
    (hν_dom : (smallJumpMeasure0 α κ).restrict (closedBall (0 : Ed) r₀) ≤ ν)
    {t : ℝ} (ht : 0 < t) :
    Integrable (fun w : PhaseSpace d ↦ Complex.exp (-kineticFourierExponent ν t w)) volume := by
  have h0 := integrable_pow_mul_cexp_neg_kineticFourierExponent hd hα0 hα2 hκ hr₀ hr₀1 hν
    hν_dom ht 0
  simp only [pow_zero, one_mul] at h0
  exact h0.mono'
    ((Complex.continuous_exp.comp (continuous_kineticFourierExponent hν t).neg).measurable
      |>.aestronglyMeasurable)
    (ae_of_all _ fun _ ↦ le_rfl)

/-! ### $C^\infty$ smoothness, Bochner positivity, and `withDensity` laws -/

/-- $C^\infty$ smoothness of `kineticHeatKernel ν t` for $t > 0$ whenever $\nu$ dominates a
radius-$r_0$ small-jump ball. -/
theorem contDiff_kineticHeatKernel_of_dom_ball (hd : 1 ≤ d) {α : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hr₀1 : r₀ ≤ 1)
    {ν : Measure Ed} (hν : IsLevyMeasure ν)
    (hν_dom : (smallJumpMeasure0 α κ).restrict (closedBall (0 : Ed) r₀) ≤ ν)
    {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ (⊤ : ℕ∞) (kineticHeatKernel ν t) := by
  rw [kineticHeatKernel_eq_re_fourier]
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  refine Complex.reCLM.contDiff.comp (Real.contDiff_fourier (N := (⊤ : ℕ∞)) fun n _ ↦ ?_)
  have hn := (integrable_pow_mul_cexp_neg_kineticFourierExponent hd hα0 hα2 hκ hr₀ hr₀1 hν
    hν_dom ht n).comp_smul h2pi_pos.ne'
  refine (hn.const_mul ((2 * Real.pi) ^ n)⁻¹).congr (ae_of_all _ fun v ↦ ?_)
  change ((2 * Real.pi) ^ n)⁻¹ *
      (‖(2 * Real.pi) • v‖ ^ n * ‖Complex.exp (-kineticFourierExponent ν t ((2 * Real.pi) • v))‖) =
    ‖v‖ ^ n * ‖Complex.exp (-kineticFourierExponent ν t ((2 * Real.pi) • v))‖
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos h2pi_pos]
  have hpow2pi : (2 * Real.pi * ‖v‖) ^ n = (2 * Real.pi) ^ n * ‖v‖ ^ n := mul_pow _ _ n
  rw [hpow2pi, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero n h2pi_pos.ne'), one_mul]

/-- $C^\infty$ smoothness of `kineticHeatKernel (stableLikeLevyMeasure α κ) t` for $t > 0$. -/
theorem contDiff_kineticHeatKernel (hd : 1 ≤ d) {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ) {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ (⊤ : ℕ∞) (kineticHeatKernel (stableLikeLevyMeasure α κ) t) :=
  contDiff_kineticHeatKernel_of_dom_ball hd hα0 hα2 hκ zero_lt_one le_rfl
    (isLevyMeasure_stableLikeLevyMeasure hd hα0 hα2 hκ)
    (Measure.restrict_le_self.trans (by rw [smallJumpMeasure0_def]; exact Measure.restrict_le_self))
    ht

/-- $C^\infty$ smoothness of `smallJumpDensity α κ t` for $t > 0$. -/
theorem contDiff_smallJumpDensity (hd : 1 ≤ d) {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ) {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ (⊤ : ℕ∞) (smallJumpDensity α κ t) :=
  contDiff_kineticHeatKernel_of_dom_ball hd hα0 hα2 hκ zero_lt_one le_rfl
    (isLevyMeasure_smallJumpMeasure0 hd hα0 hα2 hκ) Measure.restrict_le_self ht

/-- $C^\infty$ smoothness of $z \mapsto p_t^\nu(z_0, z)$ in the forward variable $z$. -/
theorem contDiff_kineticTransitionDensity_right (hd : 1 ≤ d) {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ) {t : ℝ} (ht : 0 < t) (z₀ : PhaseSpace d) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ kineticTransitionDensity (stableLikeLevyMeasure α κ) t z₀ z) :=
  (contDiff_kineticHeatKernel hd hα0 hα2 hκ ht).comp (contDiff_id.sub contDiff_const)

/-- $C^\infty$ smoothness of $z_0 \mapsto p_t^\nu(z_0, z)$ in the backward variable $z_0$. -/
theorem contDiff_kineticTransitionDensity_left (hd : 1 ≤ d) {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ) {t : ℝ} (ht : 0 < t) (z : PhaseSpace d) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z₀ ↦ kineticTransitionDensity (stableLikeLevyMeasure α κ) t z₀ z) := by
  have hgs : ContDiff ℝ (⊤ : ℕ∞) (galileanShift (d := d) t) := by
    rw [funext (galileanShift_def t)]
    exact ContDiff.phaseVec (contDiff_phasePos.add (contDiff_phaseVel.const_smul t))
      contDiff_phaseVel
  exact (contDiff_kineticHeatKernel hd hα0 hα2 hκ ht).comp (contDiff_const.sub hgs)

/-- General Bochner–Fourier density theorem: if a probability measure $\mu$ on `PhaseSpace d`
has characteristic function $\exp(-\phi_\nu(t, w))$ and $\exp(-\phi_\nu(t, \cdot)) \in L^1$, then
$\mu$ has Lebesgue density `kineticHeatKernel ν t`, which is everywhere nonnegative, integrable,
and integrates to $1$. -/
theorem kineticHeatKernel_props_of_charFun {μ : Measure (PhaseSpace d)} [IsProbabilityMeasure μ]
    {ν : Measure Ed} {t : ℝ}
    (hchar : ∀ w : PhaseSpace d, charFun μ w = Complex.exp (-kineticFourierExponent ν t w))
    (hint : Integrable (fun w : PhaseSpace d ↦ Complex.exp (-kineticFourierExponent ν t w))
      volume) :
    μ = volume.withDensity (fun z ↦ ENNReal.ofReal (kineticHeatKernel ν t z)) ∧
      (∀ z : PhaseSpace d, 0 ≤ kineticHeatKernel ν t z) ∧
      Integrable (kineticHeatKernel ν t) volume ∧
      ∫ z : PhaseSpace d, kineticHeatKernel ν t z = 1 := by
  have hint_cf : Integrable (charFun μ) volume :=
    hint.congr (ae_of_all _ fun w ↦ (hchar w).symm)
  have hfun_eq : (fun v : PhaseSpace d ↦ charFun μ ((-2 * Real.pi) • v)) =
      fun v ↦ Complex.exp (-kineticFourierExponent ν t ((-2 * Real.pi) • v)) :=
    funext fun v ↦ hchar ((-2 * Real.pi) • v)
  have hdens : μ = volume.withDensity (fun z ↦ ENNReal.ofReal (kineticHeatKernel ν t z)) := by
    have h1 := Measure.eq_withDensity_re_fourierInv_charFun hint_cf
    have hkeq : (fun x : PhaseSpace d ↦
        ENNReal.ofReal (𝓕⁻ (fun v ↦ charFun μ ((-2 * Real.pi) • v)) x).re) =
        fun z ↦ ENNReal.ofReal (kineticHeatKernel ν t z) := by
      ext z; rw [kineticHeatKernel_def, hfun_eq]
    rwa [hkeq] at h1
  have hnn : ∀ z : PhaseSpace d, 0 ≤ kineticHeatKernel ν t z := fun z ↦ by
    rw [kineticHeatKernel_def, ← hfun_eq]
    exact TauCeti.fourierInv_re_nonneg_of_posSemidef _
      TauCeti.posSemidef_charFun_neg_two_pi_smul_sub
      (TauCeti.continuous_charFun_of_opensMeasurableSpace.comp (continuous_const_smul _)) z
  have hint_k : Integrable (kineticHeatKernel ν t) volume := by
    have h1 := (TauCeti.integrable_fourierInv_of_posSemidef _
      TauCeti.posSemidef_charFun_neg_two_pi_smul_sub
      (hint_cf.comp_smul TauCeti.neg_two_pi_ne_zero)
      (TauCeti.continuous_charFun_of_opensMeasurableSpace.comp (continuous_const_smul _))).re
    have hkeq : kineticHeatKernel ν t =
        fun z ↦ (𝓕⁻ (fun v : PhaseSpace d ↦ charFun μ ((-2 * Real.pi) • v)) z).re := by
      ext z; rw [kineticHeatKernel_def, hfun_eq]
    rwa [hkeq]
  have hone : ∫ z : PhaseSpace d, kineticHeatKernel ν t z = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnn) hint_k.aestronglyMeasurable]
    have huniv : (volume.withDensity
        (fun z : PhaseSpace d ↦ ENNReal.ofReal (kineticHeatKernel ν t z))) univ = 1 := by
      rw [← hdens, measure_univ]
    rw [withDensity_apply _ .univ, Measure.restrict_univ] at huniv
    simp [huniv]
  exact ⟨hdens, hnn, hint_k, hone⟩

/-- **Law density representation** for the full kinetic Lévy process $Z_t$:
for all $t > 0$, $\mathrm{Law}(Z_t) = p_t^\nu(z)\,\mathrm{d}z$, $p_t^\nu \ge 0$, $p_t^\nu \in L^1$,
and $\int_{\mathbb{R}^{2d}} p_t^\nu(z)\,\mathrm{d}z = 1$. -/
theorem hasDensity_velocityLevyPath (hd : 1 ≤ d) {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ) {t : ℝ} (ht : 0 < t) :
    let ν := stableLikeLevyMeasure α κ
    let P := @smallJumpPrmLaw d ν
      (sigmaFinite_of_isLevyMeasure (isLevyMeasure_stableLikeLevyMeasure hd hα0 hα2 hκ))
    P.map (fun ω ↦ kineticPath (fun s ↦ velocityLevyPath α κ s ω) t) =
        volume.withDensity (fun z ↦ ENNReal.ofReal (kineticHeatKernel ν t z)) ∧
      (∀ z : PhaseSpace d, 0 ≤ kineticHeatKernel ν t z) ∧
      Integrable (kineticHeatKernel ν t) volume ∧
      ∫ z : PhaseSpace d, kineticHeatKernel ν t z = 1 := by
  let ν := stableLikeLevyMeasure α κ
  have hν := isLevyMeasure_stableLikeLevyMeasure hd hα0 hα2 hκ
  have := sigmaFinite_of_isLevyMeasure hν
  have hm_kin : Measurable fun ω ↦ kineticPath (fun s ↦ velocityLevyPath α κ s ω) t := by
    rw [funext (kineticPath_velocityLevyPath_eq α κ ht.le)]
    exact ((measurable_kineticPath_smallJumpLevyPath _ ht.le).comp measurable_smallJumpProj).add
      ((measurable_kineticPath_prmFiniteJumpPath ht.le).comp measurable_largeJumpProj)
  have : IsProbabilityMeasure ((smallJumpPrmLaw ν).map
      (fun ω ↦ kineticPath (fun s ↦ velocityLevyPath α κ s ω) t)) :=
    ⟨by rw [Measure.map_apply hm_kin .univ, preimage_univ, measure_univ]⟩
  exact kineticHeatKernel_props_of_charFun
    (charFun_kineticPath_velocityLevyPath hd hα0 hα2 hκ ht.le)
    (integrable_cexp_neg_kineticFourierExponent hd hα0 hα2 hκ zero_lt_one le_rfl hν
      (Measure.restrict_le_self.trans
        (by rw [smallJumpMeasure0_def]; exact Measure.restrict_le_self)) ht)

theorem kineticHeatKernel_nonneg (hd : 1 ≤ d) {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ) {t : ℝ} (ht : 0 < t) (z : PhaseSpace d) :
    0 ≤ kineticHeatKernel (stableLikeLevyMeasure α κ) t z :=
  (hasDensity_velocityLevyPath hd hα0 hα2 hκ ht).2.1 z

theorem integrable_kineticHeatKernel (hd : 1 ≤ d) {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ) {t : ℝ} (ht : 0 < t) :
    Integrable (kineticHeatKernel (stableLikeLevyMeasure α κ) t) volume :=
  (hasDensity_velocityLevyPath hd hα0 hα2 hκ ht).2.2.1

theorem integral_kineticHeatKernel_eq_one (hd : 1 ≤ d) {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ) {t : ℝ} (ht : 0 < t) :
    ∫ z : PhaseSpace d, kineticHeatKernel (stableLikeLevyMeasure α κ) t z = 1 :=
  (hasDensity_velocityLevyPath hd hα0 hα2 hκ ht).2.2.2

/-- Expectation formula $\mathbb{E}[f(Z_t(z_0))] = \int_{\mathbb{R}^{2d}} f(z) p_t^\nu(z_0, z)\,dz$
for any starting point $z_0 \in \mathbb{R}^{2d}$. -/
theorem integral_kineticPathFrom_velocityLevyPath (hd : 1 ≤ d) {α : ℝ} (hα0 : 0 < α)
    (hα2 : α < 2) {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ) {t : ℝ} (ht : 0 < t)
    (z₀ : PhaseSpace d) {f : PhaseSpace d → ℝ}
    (hf : Integrable (fun z ↦ f z * kineticTransitionDensity (stableLikeLevyMeasure α κ) t z₀ z)
      volume) :
    ∫ ω, f (kineticPathFrom z₀ (fun s ↦ velocityLevyPath α κ s ω) t)
        ∂@smallJumpPrmLaw d (stableLikeLevyMeasure α κ)
          (sigmaFinite_of_isLevyMeasure (isLevyMeasure_stableLikeLevyMeasure hd hα0 hα2 hκ)) =
      ∫ z : PhaseSpace d, f z * kineticTransitionDensity (stableLikeLevyMeasure α κ) t z₀ z := by
  have := sigmaFinite_of_isLevyMeasure (isLevyMeasure_stableLikeLevyMeasure hd hα0 hα2 hκ)
  obtain ⟨hdens, hnn, _, _⟩ := hasDensity_velocityLevyPath hd hα0 hα2 hκ ht
  have hm_kin : Measurable fun ω ↦ kineticPath (fun s ↦ velocityLevyPath α κ s ω) t := by
    rw [funext (kineticPath_velocityLevyPath_eq α κ ht.le)]
    exact ((measurable_kineticPath_smallJumpLevyPath _ ht.le).comp measurable_smallJumpProj).add
      ((measurable_kineticPath_prmFiniteJumpPath ht.le).comp measurable_largeJumpProj)
  have hshift := integral_add_left_eq_self (μ := (volume : Measure (PhaseSpace d)))
    (fun z : PhaseSpace d ↦ f z * kineticTransitionDensity (stableLikeLevyMeasure α κ) t z₀ z)
    (galileanShift t z₀)
  have hm_dens : Measurable (fun y : PhaseSpace d ↦
      ENNReal.ofReal (kineticHeatKernel (stableLikeLevyMeasure α κ) t y)) :=
    ENNReal.measurable_ofReal.comp
      (contDiff_kineticHeatKernel hd hα0 hα2 hκ ht).continuous.measurable
  have hf_wd : Integrable (fun y : PhaseSpace d ↦ f (galileanShift t z₀ + y))
      (volume.withDensity fun y ↦
        ENNReal.ofReal (kineticHeatKernel (stableLikeLevyMeasure α κ) t y)) := by
    rw [integrable_withDensity_iff hm_dens (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have hf_sh : Integrable (fun y : PhaseSpace d ↦
        f (galileanShift t z₀ + y) *
          kineticTransitionDensity (stableLikeLevyMeasure α κ) t z₀
            (galileanShift t z₀ + y)) volume :=
      hf.comp_add_left (galileanShift t z₀)
    refine hf_sh.congr (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hnn y), kineticTransitionDensity_def, add_sub_cancel_left]
  have hmap := integral_map hm_kin.aemeasurable (f := fun y ↦ f (galileanShift t z₀ + y))
    (hdens ▸ hf_wd.aestronglyMeasurable)
  simp_rw [kineticPathFrom_def]
  rw [← hmap, hdens,
    integral_withDensity_eq_integral_toReal_smul hm_dens
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)
      (fun y ↦ f (galileanShift t z₀ + y)), ← hshift]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  change (ENNReal.ofReal (kineticHeatKernel (stableLikeLevyMeasure α κ) t y)).toReal •
      f (galileanShift t z₀ + y) =
    f (galileanShift t z₀ + y) *
      kineticTransitionDensity (stableLikeLevyMeasure α κ) t z₀ (galileanShift t z₀ + y)
  rw [ENNReal.toReal_ofReal (hnn y), smul_eq_mul, mul_comm, kineticTransitionDensity_def,
    add_sub_cancel_left]

/-- **Law density representation** for the small-jump kinetic Lévy process $Z_t^{(0)}$ ($t > 0$). -/
theorem hasDensity_smallJumpLevyPath (hd : 1 ≤ d) {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ) {t : ℝ} (ht : 0 < t) :
    let ν₀ := smallJumpMeasure0 α κ
    let P := @smallJumpPrmLaw d ν₀
      (sigmaFinite_of_isLevyMeasure (isLevyMeasure_smallJumpMeasure0 hd hα0 hα2 hκ))
    P.map (fun ω ↦ kineticPath (fun s ↦ smallJumpLevyPath ν₀ s ω) t) =
        volume.withDensity (fun z ↦ ENNReal.ofReal (smallJumpDensity α κ t z)) ∧
      (∀ z : PhaseSpace d, 0 ≤ smallJumpDensity α κ t z) ∧
      Integrable (smallJumpDensity α κ t) volume ∧
      ∫ z : PhaseSpace d, smallJumpDensity α κ t z = 1 := by
  let ν₀ := smallJumpMeasure0 α κ
  have hsh := isLevyMeasure_and_shell_bound_smallJumpMeasure0 hd hα0 hα2 hκ.measurable_κ
    (lt_of_lt_of_le hκ.κ₀_pos hκ.κ₀_le_κ₁).le hκ.upper
  obtain ⟨C₀, hC₀_nn, hshell⟩ := hsh.2.2
  have := sigmaFinite_of_isLevyMeasure hsh.1
  have : IsProbabilityMeasure ((smallJumpPrmLaw ν₀).map
      (fun ω ↦ kineticPath (fun s ↦ smallJumpLevyPath ν₀ s ω) t)) :=
    ⟨by rw [Measure.map_apply (measurable_kineticPath_smallJumpLevyPath ν₀ ht.le) .univ,
        preimage_univ, measure_univ]⟩
  exact kineticHeatKernel_props_of_charFun
    (charFun_kineticPath_smallJumpLevyPath hsh.1 hsh.2.1
      (mul_nonneg (lt_of_lt_of_le hκ.κ₀_pos hκ.κ₀_le_κ₁).le hC₀_nn) (sub_pos.2 hα2) hshell ht.le)
    (integrable_cexp_neg_kineticFourierExponent hd hα0 hα2 hκ zero_lt_one le_rfl hsh.1
      Measure.restrict_le_self ht)

theorem smallJumpDensity_nonneg (hd : 1 ≤ d) {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ) {t : ℝ} (ht : 0 < t) (z : PhaseSpace d) :
    0 ≤ smallJumpDensity α κ t z :=
  (hasDensity_smallJumpLevyPath hd hα0 hα2 hκ ht).2.1 z

theorem integrable_smallJumpDensity (hd : 1 ≤ d) {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ) {t : ℝ} (ht : 0 < t) :
    Integrable (smallJumpDensity α κ t) volume :=
  (hasDensity_smallJumpLevyPath hd hα0 hα2 hκ ht).2.2.1

theorem integral_smallJumpDensity_eq_one (hd : 1 ≤ d) {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ) {t : ℝ} (ht : 0 < t) :
    ∫ z : PhaseSpace d, smallJumpDensity α κ t z = 1 :=
  (hasDensity_smallJumpLevyPath hd hα0 hα2 hκ ht).2.2.2

/-- Law density and nonnegativity for the radius-$r_0$ truncated small-jump kinetic process
`ν₀₀ = (smallJumpMeasure0 α κ).restrict (closedBall 0 r₀)` ($0 < r_0 \le 1$). -/
theorem hasDensity_smallJump_restrict (hd : 1 ≤ d) {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ) {r₀ : ℝ} (hr₀ : 0 < r₀) (hr₀1 : r₀ ≤ 1)
    {t : ℝ} (ht : 0 < t) :
    let ν₀₀ := (smallJumpMeasure0 α κ).restrict (closedBall (0 : Ed) r₀)
    let hsf : SigmaFinite ν₀₀ := sigmaFinite_of_isLevyMeasure
      ⟨le_antisymm ((Measure.restrict_apply_le _ _).trans
          (isLevyMeasure_smallJumpMeasure0 hd hα0 hα2 hκ).1.le) bot_le,
        (lintegral_mono' Measure.restrict_le_self le_rfl).trans_lt
          (isLevyMeasure_smallJumpMeasure0 hd hα0 hα2 hκ).2⟩
    (@smallJumpPrmLaw d ν₀₀ hsf).map
        (fun ω ↦ kineticPath (fun s ↦ smallJumpLevyPath ν₀₀ s ω) t) =
        volume.withDensity (fun z ↦ ENNReal.ofReal (kineticHeatKernel ν₀₀ t z)) ∧
      (∀ z : PhaseSpace d, 0 ≤ kineticHeatKernel ν₀₀ t z) ∧
      Integrable (kineticHeatKernel ν₀₀ t) volume ∧
      ∫ z : PhaseSpace d, kineticHeatKernel ν₀₀ t z = 1 := by
  let ν₀ := smallJumpMeasure0 α κ
  let ν₀₀ := ν₀.restrict (closedBall (0 : Ed) r₀)
  have hsh := isLevyMeasure_and_shell_bound_smallJumpMeasure0 hd hα0 hα2 hκ.measurable_κ
    (lt_of_lt_of_le hκ.κ₀_pos hκ.κ₀_le_κ₁).le hκ.upper
  obtain ⟨C₀, hC₀_nn, hshell⟩ := hsh.2.2
  have hL00 : IsLevyMeasure ν₀₀ :=
    ⟨le_antisymm ((Measure.restrict_apply_le _ _).trans hsh.1.1.le) bot_le,
      (lintegral_mono' Measure.restrict_le_self le_rfl).trans_lt hsh.1.2⟩
  have := sigmaFinite_of_isLevyMeasure hL00
  have hsupp00 : ν₀₀ (closedBall (0 : Ed) 1)ᶜ = 0 :=
    le_antisymm ((Measure.restrict_apply_le _ _).trans hsh.2.1.le) bot_le
  have hshell00 : ∀ k : ℕ, ∫ x in dyadicJumpShell k, ‖x‖ ^ 2 ∂ν₀₀ ≤
      (hκ.κ₁ * C₀) * ((2 : ℝ)⁻¹ ^ k) ^ (2 - α) := fun k ↦ by
    have hle : ∫ x in dyadicJumpShell k, ‖x‖ ^ 2 ∂ν₀₀ ≤
        ∫ x in dyadicJumpShell k, ‖x‖ ^ 2 ∂ν₀ := by
      have hsq := integrable_norm_sq_of_isLevyMeasure_closedBall hsh.1 hsh.2.1
      rw [← integral_indicator (measurableSet_dyadicJumpShell k),
        ← integral_indicator (measurableSet_dyadicJumpShell k)]
      exact integral_mono_measure Measure.restrict_le_self
        (ae_of_all _ fun x ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) x)
        (hsq.indicator (measurableSet_dyadicJumpShell k))
    exact hle.trans (hshell k)
  have : IsProbabilityMeasure ((smallJumpPrmLaw ν₀₀).map
      (fun ω ↦ kineticPath (fun s ↦ smallJumpLevyPath ν₀₀ s ω) t)) :=
    ⟨by rw [Measure.map_apply (measurable_kineticPath_smallJumpLevyPath ν₀₀ ht.le) .univ,
        preimage_univ, measure_univ]⟩
  exact kineticHeatKernel_props_of_charFun
    (charFun_kineticPath_smallJumpLevyPath hL00 hsupp00
      (mul_nonneg (lt_of_lt_of_le hκ.κ₀_pos hκ.κ₀_le_κ₁).le hC₀_nn) (sub_pos.2 hα2) hshell00 ht.le)
    (integrable_cexp_neg_kineticFourierExponent hd hα0 hα2 hκ hr₀ hr₀1 hL00 le_rfl ht)

/-- Strict positivity $q_1^{(0)}(0) > 0$ at the origin for the symmetric radius-$r_0$ truncated
small-jump density when $\kappa \equiv 1$ (`\label{LB-q}` input in Lemma 2.5). -/
theorem kineticHeatKernel_smallJump_const_one_restrict_zero_pos (hd : 1 ≤ d) {α : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) {r₀ : ℝ} (hr₀ : 0 < r₀) (hr₀1 : r₀ ≤ 1) :
    0 < kineticHeatKernel
      ((smallJumpMeasure0 α (fun _ : Ed ↦ (1 : ℝ))).restrict (closedBall (0 : Ed) r₀)) 1 0 := by
  have : NeZero d := ⟨by omega⟩
  let h1_ker : IsStableLikeKernel (fun _ : Ed ↦ (1 : ℝ)) := isStableLikeKernel_const_one hd
  let ν₀₀ := (smallJumpMeasure0 α (fun _ : Ed ↦ (1 : ℝ))).restrict (closedBall (0 : Ed) r₀)
  have hL0 := isLevyMeasure_smallJumpMeasure0 hd hα0 hα2 h1_ker
  have hL00 : IsLevyMeasure ν₀₀ :=
    ⟨le_antisymm ((Measure.restrict_apply_le _ _).trans hL0.1.le) bot_le,
      (lintegral_mono' Measure.restrict_le_self le_rfl).trans_lt hL0.2⟩
  -- Symmetry x ↦ -x makes Im ψ_{ν₀₀}(ζ) = 0 for all ζ
  have him_ψ : ∀ ζ : Ed, (kineticLevyExponent ν₀₀ ζ).im = 0 := fun ζ ↦ by
    have hd1 : Measurable fun x : Ed ↦
        ENNReal.ofReal (if x = 0 then 0 else (1 : ℝ) * ‖x‖ ^ (-(d + α : ℝ))) :=
      Measurable.ennreal_ofReal (Measurable.ite (measurableSet_singleton 0) measurable_const
        (measurable_const.mul (continuous_norm.measurable.pow_const _)))
    have hcb_inter : closedBall (0 : Ed) 1 ∩ closedBall (0 : Ed) r₀ = closedBall (0 : Ed) r₀ :=
      inter_eq_right.2 (Metric.closedBall_subset_closedBall hr₀1)
    have hν00_eq : ν₀₀ =
        (stableLikeLevyMeasure α (fun _ : Ed ↦ (1 : ℝ))).restrict (closedBall (0 : Ed) r₀) := by
      dsimp [ν₀₀]; rw [smallJumpMeasure0_def, Measure.restrict_restrict measurableSet_closedBall,
        inter_comm, hcb_inter]
    have hint_g : Integrable (fun x : Ed ↦ 1 - Complex.exp (Complex.I * (⟪ζ, x⟫ : ℂ)) +
        (closedBall (0 : Ed) 1).indicator (fun y ↦ Complex.I * (⟪ζ, y⟫ : ℂ)) x) ν₀₀ := by
      refine (hL00.integrable_ballLevyIntegrand ζ).congr ?_
      have hsph0 : ν₀₀ (sphere (0 : Ed) 1) = 0 := by
        refine le_antisymm ?_ bot_le
        calc ν₀₀ (sphere (0 : Ed) 1)
            ≤ stableLikeLevyMeasure α (fun _ : Ed ↦ (1 : ℝ)) (sphere (0 : Ed) 1) := by
              rw [hν00_eq]; exact Measure.restrict_apply_le _ _
          _ = 0 := by
              rw [stableLikeLevyMeasure_def, withDensity_apply _ isClosed_sphere.measurableSet]
              exact setLIntegral_measure_zero _ _ (Measure.addHaar_sphere volume 0 1)
      have hae_ns : ∀ᵐ x ∂ν₀₀, x ∉ sphere (0 : Ed) 1 := by
        rw [ae_iff]; simpa only [not_not, ofPred_mem_eq] using hsph0
      filter_upwards [hae_ns] with x hx
      by_cases hb : ‖x‖ < 1
      · have h1 : x ∈ ball (0 : Ed) 1 := by simpa using hb
        have h2 : x ∈ closedBall (0 : Ed) 1 := by simpa using hb.le
        rw [ballLevyIntegrand_def, Set.indicator_of_mem h1, Set.indicator_of_mem h2]
      · have hx_ne1 : ‖x‖ ≠ 1 := by simpa using hx
        have hgt : 1 < ‖x‖ := lt_of_le_of_ne (not_lt.1 hb) (Ne.symm hx_ne1)
        have h1 : x ∉ ball (0 : Ed) 1 := by simpa using hb
        have h2 : x ∉ closedBall (0 : Ed) 1 := by
          simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hgt
        rw [ballLevyIntegrand_def, Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
    have him_comm : (∫ x, (1 - Complex.exp (Complex.I * (⟪ζ, x⟫ : ℂ)) +
        (closedBall (0 : Ed) 1).indicator (fun y ↦ Complex.I * (⟪ζ, y⟫ : ℂ)) x) ∂ν₀₀).im =
        ∫ x, (1 - Complex.exp (Complex.I * (⟪ζ, x⟫ : ℂ)) +
          (closedBall (0 : Ed) 1).indicator (fun y ↦ Complex.I * (⟪ζ, y⟫ : ℂ)) x).im ∂ν₀₀ := by
      simpa using (Complex.imCLM.integral_comp_comm hint_g).symm
    rw [kineticLevyExponent_def, him_comm]
    have hae_cb : ∀ᵐ x ∂ν₀₀, x ∈ closedBall (0 : Ed) 1 := by
      rw [hν00_eq, ae_restrict_iff' measurableSet_closedBall]
      exact ae_of_all _ fun x hx ↦ Metric.closedBall_subset_closedBall hr₀1 hx
    have him_eq : ∫ x, (1 - Complex.exp (Complex.I * (⟪ζ, x⟫ : ℂ)) +
        (closedBall (0 : Ed) 1).indicator (fun y ↦ Complex.I * (⟪ζ, y⟫ : ℂ)) x).im ∂ν₀₀ =
        ∫ x in closedBall (0 : Ed) r₀,
          (if x = 0 then 0 else ‖x‖ ^ (-(d + α : ℝ))) * (-Real.sin ⟪ζ, x⟫ + ⟪ζ, x⟫) := by
      have hcongr : ∫ x, (1 - Complex.exp (Complex.I * (⟪ζ, x⟫ : ℂ)) +
          (closedBall (0 : Ed) 1).indicator (fun y ↦ Complex.I * (⟪ζ, y⟫ : ℂ)) x).im ∂ν₀₀ =
          ∫ x, (-Real.sin ⟪ζ, x⟫ + ⟪ζ, x⟫) ∂ν₀₀ := by
        refine integral_congr_ae (hae_cb.mono fun x hx ↦ ?_)
        dsimp only
        rw [Set.indicator_of_mem hx]
        simp [mul_comm Complex.I, Complex.exp_mul_I, Complex.sin_ofReal_re]
      rw [hcongr, hν00_eq, stableLikeLevyMeasure_def,
        setIntegral_withDensity_eq_setIntegral_toReal_smul hd1
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) _ measurableSet_closedBall]
      refine setIntegral_congr_fun measurableSet_closedBall fun x _ ↦ ?_
      by_cases hx0 : x = 0
      · simp [hx0]
      · simp [hx0, ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg x) _)]
    rw [him_eq, ← integral_indicator measurableSet_closedBall]
    let oddF : Ed → ℝ := (closedBall (0 : Ed) r₀).indicator fun x ↦
      (if x = 0 then 0 else ‖x‖ ^ (-(d + α : ℝ))) * (-Real.sin ⟪ζ, x⟫ + ⟪ζ, x⟫)
    change ∫ x : Ed, oddF x = 0
    have hneg := integral_neg_eq_self oddF (volume : Measure Ed)
    have hodd : ∀ x : Ed, oddF (-x) = -oddF x := fun x ↦ by
      have hmem : -x ∈ closedBall (0 : Ed) r₀ ↔ x ∈ closedBall (0 : Ed) r₀ := by
        simp [Metric.mem_closedBall]
      by_cases hx : x ∈ closedBall (0 : Ed) r₀
      · dsimp [oddF]
        rw [Set.indicator_of_mem (hmem.2 hx), Set.indicator_of_mem hx]
        by_cases hx0 : x = 0
        · simp [hx0]
        · simp only [neg_eq_zero, hx0, ↓reduceIte, norm_neg, inner_neg_right, Real.sin_neg]
          ring
      · dsimp [oddF]
        rw [Set.indicator_of_notMem (mt hmem.1 hx), Set.indicator_of_notMem hx, neg_zero]
    simp_rw [hodd, integral_neg] at hneg
    linarith
  have him_φ : ∀ w : PhaseSpace d, (kineticFourierExponent ν₀₀ 1 w).im = 0 := fun w ↦ by
    rw [kineticFourierExponent_def]
    have hcont := continuous_kineticLevyExponent hL00
    have hcomm : (∫ s in (0 : ℝ)..1,
        kineticLevyExponent ν₀₀ (s • phasePos w + phaseVel w)).im =
        ∫ s in (0 : ℝ)..1,
          (kineticLevyExponent ν₀₀ (s • phasePos w + phaseVel w)).im := by
      simpa using (Complex.imCLM.intervalIntegral_comp_comm
        ((hcont.comp (by fun_prop : Continuous fun s : ℝ ↦ s • phasePos w + phaseVel w))
          |>.intervalIntegrable (μ := volume) 0 1)).symm
    rw [hcomm]
    simp [him_ψ]
  rw [kineticHeatKernel_eq_fourier_integral]
  have hint_cexp := integrable_cexp_neg_kineticFourierExponent hd hα0 hα2 h1_ker hr₀ hr₀1
    hL00 le_rfl zero_lt_one
  have hre_int : (∫ w : PhaseSpace d, Complex.exp (-Complex.I * (⟪w, (0 : PhaseSpace d)⟫ : ℂ)) *
      Complex.exp (-kineticFourierExponent ν₀₀ 1 w)).re =
      ∫ w : PhaseSpace d, Real.exp (-(kineticFourierExponent ν₀₀ 1 w).re) := by
    have h0_in : (fun w : PhaseSpace d ↦
        Complex.exp (-Complex.I * (⟪w, (0 : PhaseSpace d)⟫ : ℂ)) *
          Complex.exp (-kineticFourierExponent ν₀₀ 1 w)) =
        fun w ↦ Complex.exp (-kineticFourierExponent ν₀₀ 1 w) := by
      ext w; simp
    have hre_comm : (∫ w : PhaseSpace d, Complex.exp (-kineticFourierExponent ν₀₀ 1 w)).re =
        ∫ w : PhaseSpace d, (Complex.exp (-kineticFourierExponent ν₀₀ 1 w)).re := by
      simpa using (Complex.reCLM.integral_comp_comm hint_cexp).symm
    rw [h0_in, hre_comm]
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    simp only [Complex.exp_re, Complex.neg_re, Complex.neg_im, him_φ w,
      neg_zero, Real.cos_zero, mul_one]
  rw [hre_int]
  have hint_real : Integrable (fun w : PhaseSpace d ↦
      Real.exp (-(kineticFourierExponent ν₀₀ 1 w).re)) volume := by
    simpa [Complex.norm_exp] using hint_cexp.norm
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : PhaseSpace d) 1).exists_bound_of_continuousOn
    (Complex.continuous_re.comp (continuous_kineticFourierExponent hL00 1)).continuousOn
  have hball_pos : 0 < volume.real (ball (0 : PhaseSpace d) 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne'
      (measure_ball_lt_top).ne
  have hlow : volume.real (ball (0 : PhaseSpace d) 1) * Real.exp (-M) ≤
      ∫ w : PhaseSpace d, Real.exp (-(kineticFourierExponent ν₀₀ 1 w).re) := by
    calc volume.real (ball (0 : PhaseSpace d) 1) * Real.exp (-M)
        = ∫ _w in ball (0 : PhaseSpace d) 1, Real.exp (-M) := by
          rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ w in ball (0 : PhaseSpace d) 1, Real.exp (-(kineticFourierExponent ν₀₀ 1 w).re) := by
          refine setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
            hint_real.integrableOn measurableSet_ball fun w hw ↦ Real.exp_le_exp.2 ?_
          have h1 : |(kineticFourierExponent ν₀₀ 1 w).re| ≤ M := by
            simpa [Real.norm_eq_abs] using hM w (ball_subset_closedBall hw)
          linarith [(abs_le.1 h1).2]
      _ ≤ ∫ w : PhaseSpace d, Real.exp (-(kineticFourierExponent ν₀₀ 1 w).re) :=
          setIntegral_le_integral hint_real (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
  exact mul_pos (inv_pos.2 (pow_pos (by positivity) _)) (lt_of_lt_of_le (by positivity) hlow)

end HeatKernelDefs

end Papers.arxiv_2410_18614
