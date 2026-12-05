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

import Papers.arxiv_2410_18614.HeatKernelConvolutions
import Papers.arxiv_2410_18614.HeatKernelUpperBound

/-!
# Main Two-Sided Heat Kernel & Gradient Estimates and Logarithmic Gradient Bound

Full general-time ($t > 0$) and general-ellipticity ($\kappa_0 > 0$) two-sided heat kernel bounds,
mixed space-velocity gradient bounds, logarithmic gradient bound, and concrete witness
instantiations for Haojie Hou and Xicheng Zhang, *"Heat kernel estimates for nonlocal kinetic
operators"* (`arXiv:2410.18614`), proved in Lean with standard Lean axioms.

## Main declarations

* **Full anisotropic & kernel-amplitude scaling**:
  `kineticHeatKernel_const_mul_kernel`, `kineticHeatKernel_const_mul_kernel_eq_one`,
  `normedScaledKernel`, `isStableLikeKernel_normedScaledKernel`,
  `kineticHeatKernel_eq_normedScaledKernel_one`
* **Lower bound & strict positivity**:
  `kineticHeatKernel_lowerBound`, `kineticTransitionDensity_lowerBound`,
  `kineticHeatKernel_pos`, `kineticTransitionDensity_pos`
* **Upper bound & mixed-derivative estimates**:
  `norm_mixedSpaceVelFDeriv_kineticHeatKernel_le`,
  `norm_mixedSpaceVelFDeriv_kineticTransitionDensity_le`,
  `kineticHeatKernel_upperBound`, `kineticHeatKernel_bounds`,
  `kineticTransitionDensity_bounds`
* **Logarithmic gradient estimate (Remark 1.3, `L321`)**:
  `norm_fderiv_log_kineticHeatKernel_le`
* **Concrete non-degenerate witnesses**:
  `isotropic_kineticHeatKernel_bounds`,
  `nonSymmKernel2D_kineticHeatKernel_bounds`

## Source correspondence

* `Heat-Kernel-Estimate-11.18.tex`:
  * Section 1.1: **Theorem 1.1** and **Remark 1.3**
    (`L321`).
  * Section 2: `\label{Scaling}` (`L515`) and conclusion of proof of Theorem 1.1 (`L1298`).
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal FourierTransform Nat NNReal Real RealInnerProductSpace Topology

namespace Papers.arxiv_2410_18614

open scoped Papers.arxiv_2410_18614

section MainHeatKernelResults

variable {d : ℕ}
local notation "Ed" => EuclideanSpace ℝ (Fin d)

/-! ### Mixed-Derivative Constant-Multiple, Translation, and Measurability Lemmas -/

private lemma iteratedFDeriv_phaseVec_pos_smooth' (jx : ℕ) {f : PhaseSpace d → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (x₀ v : Ed) :
    iteratedFDeriv ℝ jx (fun x ↦ f (phaseVec x v)) x₀ =
      (iteratedFDeriv ℝ jx f (phaseVec x₀ v)).compContinuousLinearMap
        fun _ ↦ (phaseInlLI d).toContinuousLinearMap := by
  let g : Ed → ℝ := fun u ↦ f (phaseVec x₀ v + phaseInlLI d u)
  have hsh : (fun x ↦ f (phaseVec x v)) = fun x ↦ g (x - x₀) := by
    ext x
    change f (phaseVec x v) = f (phaseVec x₀ v + phaseInlLI d (x - x₀))
    congr 1; ext <;> simp
  rw [hsh]
  change iteratedFDeriv ℝ jx (fun x ↦ g (x - x₀)) x₀ = _
  rw [iteratedFDeriv_comp_sub (f := g) jx x₀ x₀, sub_self]
  have hshift := (phaseInlLI d).toContinuousLinearMap.iteratedFDeriv_comp_right (n := (⊤ : ℕ∞))
    (f := fun w ↦ f (phaseVec x₀ v + w)) (hf.comp (contDiff_const.add contDiff_id)) 0 (i := jx)
    (WithTop.coe_le_coe.2 le_top)
  simpa [g, Function.comp_def, iteratedFDeriv_comp_add_left] using hshift

/-- Scaling `f` by a real constant `c` scales `‖mixedSpaceVelFDeriv jx jv f z‖` by `|c|`. -/
theorem norm_mixedSpaceVelFDeriv_const_mul (jx jv : ℕ) {f : PhaseSpace d → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (c : ℝ) (z : PhaseSpace d) :
    ‖mixedSpaceVelFDeriv jx jv (fun w ↦ c * f w) z‖ =
      |c| * ‖mixedSpaceVelFDeriv jx jv f z‖ := by
  have hx : ∀ v : Ed,
      iteratedFDeriv ℝ jx (fun x ↦ c * f (phaseVec x v)) (phasePos z) =
        c • iteratedFDeriv ℝ jx (fun x ↦ f (phaseVec x v)) (phasePos z) := fun v ↦ by
    have hcont_x : ContDiff ℝ jx (fun x ↦ f (phaseVec x v)) :=
      (hf.comp (ContDiff.phaseVec contDiff_id contDiff_const)).of_le
        (WithTop.coe_le_coe.2 le_top)
    exact iteratedFDeriv_const_smul_apply' (a := c) hcont_x.contDiffAt
  let Rx : ContinuousMultilinearMap ℝ (fun _ : Fin jx ↦ PhaseSpace d) ℝ →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin jx ↦ Ed) ℝ :=
    ContinuousMultilinearMap.compContinuousLinearMapL fun _ ↦ (phaseInlLI d).toContinuousLinearMap
  let h : Ed → ContinuousMultilinearMap ℝ (fun _ : Fin jx ↦ Ed) ℝ :=
    fun v ↦ iteratedFDeriv ℝ jx (fun x ↦ f (phaseVec x v)) (phasePos z)
  have hh_smooth : ContDiff ℝ (⊤ : ℕ∞) h := by
    have hEq : h = fun v ↦ Rx (iteratedFDeriv ℝ jx f (phaseVec (phasePos z) v)) := by
      ext v m
      exact congrArg (· m) (iteratedFDeriv_phaseVec_pos_smooth' jx hf (phasePos z) v)
    rw [hEq]
    exact Rx.contDiff.comp ((hf.iteratedFDeriv_right (m := (⊤ : ℕ∞)) (by simp)).comp
      (ContDiff.phaseVec contDiff_const contDiff_id))
  rw [mixedSpaceVelFDeriv_def, funext hx,
    iteratedFDeriv_const_smul_apply'
      ((hh_smooth.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt),
    norm_smul, Real.norm_eq_abs, ← mixedSpaceVelFDeriv_def]

/-- Translation invariance of `‖mixedSpaceVelFDeriv jx jv‖`:
`‖∇_x^{jx} ∇_v^{jv} (w ↦ f (w - z₀)) z‖ = ‖∇_x^{jx} ∇_v^{jv} f (z - z₀)‖`. -/
theorem norm_mixedSpaceVelFDeriv_comp_sub (jx jv : ℕ) (f : PhaseSpace d → ℝ)
    (z₀ z : PhaseSpace d) :
    ‖mixedSpaceVelFDeriv jx jv (fun w ↦ f (w - z₀)) z‖ =
      ‖mixedSpaceVelFDeriv jx jv f (z - z₀)‖ := by
  have hx : ∀ v : Ed,
      iteratedFDeriv ℝ jx (fun x ↦ f (phaseVec x v - z₀)) (phasePos z) =
        iteratedFDeriv ℝ jx (fun x ↦ f (phaseVec x (v - phaseVel z₀)))
          (phasePos z - phasePos z₀) := fun v ↦ by
    have hpt : (fun x : Ed ↦ f (phaseVec x v - z₀)) =
        fun x ↦ f (phaseVec (x - phasePos z₀) (v - phaseVel z₀)) :=
      funext fun _ ↦ rfl
    rw [hpt]
    exact iteratedFDeriv_comp_sub (f := fun x ↦ f (phaseVec x (v - phaseVel z₀)))
      jx (phasePos z₀) (phasePos z)
  rw [mixedSpaceVelFDeriv_def, funext hx]
  let g : Ed → ContinuousMultilinearMap ℝ (fun _ : Fin jx ↦ Ed) ℝ :=
    fun u ↦ iteratedFDeriv ℝ jx (fun x ↦ f (phaseVec x u)) (phasePos (z - z₀))
  have hg : (fun v ↦ iteratedFDeriv ℝ jx (fun x ↦ f (phaseVec x (v - phaseVel z₀)))
      (phasePos z - phasePos z₀)) = fun v ↦ g (v - phaseVel z₀) := rfl
  rw [hg, iteratedFDeriv_comp_sub (f := g) jv (phaseVel z₀) (phaseVel z),
    mixedSpaceVelFDeriv_def, phaseVel_sub]

/-- Measurability of `z ↦ ‖mixedSpaceVelFDeriv jx jv f z‖` for smooth `f`. -/
theorem measurable_norm_mixedSpaceVelFDeriv {f : PhaseSpace d → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (jx jv : ℕ) :
    Measurable fun z : PhaseSpace d ↦ ‖mixedSpaceVelFDeriv jx jv f z‖ := by
  let Rx : ContinuousMultilinearMap ℝ (fun _ : Fin jx ↦ PhaseSpace d) ℝ →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin jx ↦ Ed) ℝ :=
    ContinuousMultilinearMap.compContinuousLinearMapL fun _ ↦ (phaseInlLI d).toContinuousLinearMap
  have hcont_iter : ContDiff ℝ (⊤ : ℕ∞) (iteratedFDeriv ℝ jx f) :=
    hf.iteratedFDeriv_right (m := (⊤ : ℕ∞)) (by simp)
  have heq : (fun z : PhaseSpace d ↦ mixedSpaceVelFDeriv jx jv f z) = fun z ↦
      Rx.compContinuousMultilinearMap
        ((iteratedFDeriv ℝ jv (iteratedFDeriv ℝ jx f) z).compContinuousLinearMap
          fun _ ↦ (phaseInrLI d).toContinuousLinearMap) := by
    ext z m₁ m₂
    let h : Ed → ContinuousMultilinearMap ℝ (fun _ : Fin jx ↦ PhaseSpace d) ℝ :=
      fun u ↦ iteratedFDeriv ℝ jx f (z + phaseInrLI d u)
    have hfun : (fun v ↦ iteratedFDeriv ℝ jx (fun x ↦ f (phaseVec x v)) (phasePos z)) =
        Rx ∘ fun v ↦ h (v - phaseVel z) := by
      ext v k
      rw [iteratedFDeriv_phaseVec_pos_smooth' jx hf (phasePos z) v]
      have hpt : phaseVec (phasePos z) v = z + phaseInrLI d (v - phaseVel z) := by ext <;> simp
      simp only [comp_apply, Rx, h, ContinuousMultilinearMap.compContinuousLinearMapL_apply, hpt]
    have hcont_v : ContDiff ℝ (⊤ : ℕ∞) (fun v ↦ h (v - phaseVel z)) :=
      hcont_iter.comp (contDiff_const.add ((phaseInrLI d).toContinuousLinearMap.contDiff.comp
        (contDiff_id.sub contDiff_const)))
    have h1 : mixedSpaceVelFDeriv jx jv f z =
        Rx.compContinuousMultilinearMap
          ((iteratedFDeriv ℝ jv (iteratedFDeriv ℝ jx f) z).compContinuousLinearMap
            fun _ ↦ (phaseInrLI d).toContinuousLinearMap) := by
      rw [mixedSpaceVelFDeriv_def, hfun,
        Rx.iteratedFDeriv_comp_left hcont_v.contDiffAt (WithTop.coe_le_coe.2 le_top),
        iteratedFDeriv_comp_sub (f := h) jv (phaseVel z) (phaseVel z), sub_self]
      congr 1
      have hshift := (phaseInrLI d).toContinuousLinearMap.iteratedFDeriv_comp_right (n := (⊤ : ℕ∞))
        (f := fun w ↦ iteratedFDeriv ℝ jx f (z + w))
        (hcont_iter.comp (contDiff_const.add contDiff_id)) 0 (i := jv)
        (WithTop.coe_le_coe.2 le_top)
      simpa [h, Function.comp_def, iteratedFDeriv_comp_add_left] using hshift
    rw [h1]
  simp_rw [congrFun heq]
  let Ry : ContinuousMultilinearMap ℝ (fun _ : Fin jv ↦ PhaseSpace d)
        (ContinuousMultilinearMap ℝ (fun _ : Fin jx ↦ PhaseSpace d) ℝ) →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin jv ↦ Ed)
        (ContinuousMultilinearMap ℝ (fun _ : Fin jx ↦ PhaseSpace d) ℝ) :=
    ContinuousMultilinearMap.compContinuousLinearMapL
      (fun _ : Fin jv ↦ (phaseInrLI d).toContinuousLinearMap)
  let Rz := ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin jv ↦ Ed)
    (ContinuousMultilinearMap ℝ (fun _ : Fin jx ↦ PhaseSpace d) ℝ)
    (ContinuousMultilinearMap ℝ (fun _ : Fin jx ↦ Ed) ℝ) Rx
  exact (Continuous.norm (Rz.continuous.comp (Ry.continuous.comp
    (hcont_iter.continuous_iteratedFDeriv (WithTop.coe_le_coe.2 le_top))))).measurable

/-! ### Kernel-Amplitude & Anisotropic Scaling (`\label{Scaling}`, `.tex` L515) -/

/-- Multiplying a stable-like kernel $\kappa$ by $\lambda > 0$ yields a stable-like kernel with
bounds $\lambda \kappa_0 \le \lambda \kappa \le \lambda \kappa_1$. -/
def isStableLikeKernel_const_mul {lam : ℝ} (hlam : 0 < lam) {κ : Ed → ℝ}
    (hκ : IsStableLikeKernel κ) : IsStableLikeKernel (fun w ↦ lam * κ w) where
  κ₀ := lam * hκ.κ₀
  κ₁ := lam * hκ.κ₁
  κ₀_pos := mul_pos hlam hκ.κ₀_pos
  κ₀_le_κ₁ := mul_le_mul_of_nonneg_left hκ.κ₀_le_κ₁ hlam.le
  measurable_κ := measurable_const.mul hκ.measurable_κ
  lower w := mul_le_mul_of_nonneg_left (hκ.lower w) hlam.le
  upper w := mul_le_mul_of_nonneg_left (hκ.upper w) hlam.le
  balance r hr := by
    have heq : (fun θ : sphere (0 : Ed) 1 ↦ (lam * κ (r • θ.1)) • θ.1) =
        fun θ ↦ lam • (κ (r • θ.1) • θ.1) := funext fun _ ↦ mul_smul _ _ _
    rw [heq, integral_smul, hκ.balance r hr, smul_zero]

/-- Multiplying the kernel $\kappa$ by $\lambda \ge 0$ scales `stableLikeLevyMeasure α` by
`ENNReal.ofReal lam`. -/
theorem stableLikeLevyMeasure_const_mul (α : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (κ : Ed → ℝ) :
    stableLikeLevyMeasure α (fun w : Ed ↦ lam * κ w) =
      ENNReal.ofReal lam • stableLikeLevyMeasure α κ := by
  ext s hs
  rw [stableLikeLevyMeasure_def, stableLikeLevyMeasure_def, smul_apply, smul_eq_mul,
    withDensity_apply _ hs, withDensity_apply _ hs,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun hs fun w _ ↦ ?_
  by_cases hw : w = 0
  · simp [hw]
  · simp only [hw, ↓reduceIte, mul_assoc, ENNReal.ofReal_mul hlam]

/-- First scaling equality:
$p_t^{\lambda \nu}(x, v) = \lambda^d \, p_{\lambda t}^\nu(\lambda x, v)$ for all $\lambda, t > 0$
and $z = (x, v) \in \mathbb{R}^{2d}$. -/
theorem kineticHeatKernel_const_mul_kernel (hd : 1 ≤ d) {α lam : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) (hlam : 0 < lam) {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ)
    {t : ℝ} (ht : 0 < t) (z : PhaseSpace d) :
    kineticHeatKernel (stableLikeLevyMeasure α (fun w ↦ lam * κ w)) t z =
      lam ^ d * kineticHeatKernel (stableLikeLevyMeasure α κ) (lam * t)
        (phaseVec (lam • phasePos z) (phaseVel z)) := by
  let hκ_m := isStableLikeKernel_const_mul hlam hκ
  let ν := stableLikeLevyMeasure α κ
  let ν_m := stableLikeLevyMeasure α (fun w ↦ lam * κ w)
  have hν := isLevyMeasure_stableLikeLevyMeasure hd hα0 hα2 hκ
  have hν_m := isLevyMeasure_stableLikeLevyMeasure hd hα0 hα2 hκ_m
  have hψ_mul : ∀ ζ : Ed, kineticLevyExponent ν_m ζ = (lam : ℂ) * kineticLevyExponent ν ζ := by
    intro ζ
    have hsm : ν_m = ENNReal.ofReal lam • ν := stableLikeLevyMeasure_const_mul α hlam.le κ
    rw [kineticLevyExponent_def, hsm, integral_smul_measure, ENNReal.toReal_ofReal hlam.le,
      Complex.real_smul, ← kineticLevyExponent_def]
  let z_sc : PhaseSpace d := phaseVec (lam • phasePos z) (phaseVel z)
  let F : PhaseSpace d → ℂ := fun w ↦
    Complex.exp (-Complex.I * (⟪w, z⟫ : ℂ)) * Complex.exp (-kineticFourierExponent ν_m t w)
  let G : PhaseSpace d → ℂ := fun w' ↦
    Complex.exp (-Complex.I * (⟪w', z_sc⟫ : ℂ)) *
      Complex.exp (-kineticFourierExponent ν (lam * t) w')
  have hF_int : Integrable F volume := by
    refine (integrable_cexp_neg_kineticFourierExponent hd hα0 hα2 hκ_m zero_lt_one le_rfl hν_m
      (Measure.restrict_le_self.trans
        (by rw [smallJumpMeasure0_def]; exact Measure.restrict_le_self)) ht).norm.mono'
      (((Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_id.inner continuous_const)))).mul
        (Complex.continuous_exp.comp (continuous_kineticFourierExponent hν_m t).neg))
        |>.measurable.aestronglyMeasurable)
      (ae_of_all _ fun w ↦ by
        change ‖Complex.exp (-Complex.I * (⟪w, z⟫ : ℂ)) *
            Complex.exp (-kineticFourierExponent ν_m t w)‖ ≤ _
        rw [norm_mul, show -Complex.I * (⟪w, z⟫ : ℂ) = ((-⟪w, z⟫ : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul])
  have hG_int : Integrable G volume := by
    refine (integrable_cexp_neg_kineticFourierExponent hd hα0 hα2 hκ zero_lt_one le_rfl hν
      (Measure.restrict_le_self.trans
        (by rw [smallJumpMeasure0_def]; exact Measure.restrict_le_self))
      (mul_pos hlam ht)).norm.mono'
      (((Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_id.inner continuous_const)))).mul
        (Complex.continuous_exp.comp (continuous_kineticFourierExponent hν (lam * t)).neg))
        |>.measurable.aestronglyMeasurable)
      (ae_of_all _ fun w' ↦ by
        change ‖Complex.exp (-Complex.I * (⟪w', z_sc⟫ : ℂ)) *
            Complex.exp (-kineticFourierExponent ν (lam * t) w')‖ ≤ _
        rw [norm_mul, show -Complex.I * (⟪w', z_sc⟫ : ℂ) =
          ((-⟪w', z_sc⟫ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, one_mul])
  have hFG : ∀ ξ' η' : Ed, F (phaseVec (lam • ξ') η') = G (phaseVec ξ' η') := fun ξ' η' ↦ by
    have hin : ⟪phaseVec (lam • ξ') η', z⟫ = ⟪phaseVec ξ' η', z_sc⟫ := by
      dsimp only [z_sc]
      rw [← phaseVec_phasePos_phaseVel z, inner_phaseVec, inner_phaseVec,
        real_inner_smul_left, real_inner_smul_right, phaseVec_phasePos_phaseVel]
    have hexp : kineticFourierExponent ν_m t (phaseVec (lam • ξ') η') =
        kineticFourierExponent ν (lam * t) (phaseVec ξ' η') := by
      rw [kineticFourierExponent_def, kineticFourierExponent_def]
      simp only [phasePos_phaseVec, phaseVel_phaseVec, hψ_mul]
      rw [intervalIntegral.integral_const_mul]
      have hcongr : (∫ s in (0 : ℝ)..t, kineticLevyExponent ν (s • (lam • ξ') + η')) =
          ∫ s in (0 : ℝ)..t, kineticLevyExponent ν ((lam * s) • ξ' + η') :=
        intervalIntegral.integral_congr fun s _ ↦ by rw [smul_smul, mul_comm s lam]
      have hsub := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := t)
        (f := fun u ↦ kineticLevyExponent ν (u • ξ' + η')) hlam.ne'
      rw [mul_zero] at hsub
      rw [hcongr, hsub, Complex.real_smul, Complex.ofReal_inv,
        mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 hlam.ne')]
    change Complex.exp (-Complex.I * (⟪phaseVec (lam • ξ') η', z⟫ : ℂ)) *
        Complex.exp (-kineticFourierExponent ν_m t (phaseVec (lam • ξ') η')) =
      Complex.exp (-Complex.I * (⟪phaseVec ξ' η', z_sc⟫ : ℂ)) *
        Complex.exp (-kineticFourierExponent ν (lam * t) (phaseVec ξ' η'))
    rw [hin, hexp]
  have hjac : ∫ w : PhaseSpace d, F w = (lam ^ d : ℝ) • ∫ w' : PhaseSpace d, G w' := by
    rw [integral_phaseSpace_eq hF_int, integral_phaseSpace_eq hG_int]
    have hs := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure Ed)
      (fun ξ ↦ ∫ η : Ed, F (phaseVec ξ η)) (inv_nonneg.2 hlam.le)
    rw [finrank_euclideanSpace_fin, inv_inv] at hs
    have h1 := congrArg ((lam ^ d : ℝ) • ·) hs
    rw [smul_smul, inv_pow, mul_inv_cancel₀ (pow_ne_zero d hlam.ne'), one_smul] at h1
    rw [h1.symm]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun ξ' ↦
      integral_congr_ae (ae_of_all _ fun η' ↦ hFG ξ' η'))
  rw [kineticHeatKernel_eq_fourier_integral, kineticHeatKernel_eq_fourier_integral]
  change ((2 * Real.pi) ^ (2 * d))⁻¹ * (∫ w : PhaseSpace d, F w).re =
    lam ^ d * (((2 * Real.pi) ^ (2 * d))⁻¹ * (∫ w' : PhaseSpace d, G w').re)
  rw [hjac, Complex.smul_re, smul_eq_mul]
  ring

/-- Second scaling equality:
$p_t^{\lambda \nu}(x, v) = \lambda^d (\lambda t)^{-2d/\alpha - d}
p_1^{\nu_{\lambda t}}(\mathbb{T}_{\lambda t}^\alpha(\lambda x, v))$. -/
theorem kineticHeatKernel_const_mul_kernel_eq_one (hd : 1 ≤ d) {α lam : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) (hlam : 0 < lam) {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ)
    {t : ℝ} (ht : 0 < t) (z : PhaseSpace d) :
    kineticHeatKernel (stableLikeLevyMeasure α (fun w ↦ lam * κ w)) t z =
      lam ^ d * (lam * t) ^ (-((2 / α + 1) * (d : ℝ))) *
        kineticHeatKernel (stableLikeLevyMeasure α (scaledKernel α (lam * t) κ)) 1
          (kineticScale α (lam * t) (phaseVec (lam • phasePos z) (phaseVel z))) := by
  have h1 := kineticHeatKernel_const_mul_kernel hd hα0 hα2 hlam hκ ht z
  have h2 := kineticHeatKernel_scaled hd hα0 hα2 (mul_pos hlam ht) hκ zero_lt_one
    (phaseVec (lam • phasePos z) (phaseVel z))
  rw [mul_one] at h2
  rw [h1, h2, mul_assoc]

/-- Normalized unit-lower-bound rescaled kernel
$\tilde{\kappa}_{\kappa_0 t}(w) := \kappa_0^{-1} \kappa((\kappa_0 t)^{1/\alpha} w)$, which
satisfies $1 \le \tilde{\kappa}_{\kappa_0 t} \le \kappa_1 / \kappa_0$. -/
def normedScaledKernel (α : ℝ) {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ) (t : ℝ) : Ed → ℝ :=
  scaledKernel α (hκ.κ₀ * t) (fun w ↦ hκ.κ₀⁻¹ * κ w)

/-- `normedScaledKernel α hκ t` satisfies `IsStableLikeKernel` with $\kappa_0' = 1$ and
$\kappa_1' = \kappa_1 / \kappa_0$. -/
def isStableLikeKernel_normedScaledKernel {α : ℝ} {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ)
    {t : ℝ} (ht : 0 < t) : IsStableLikeKernel (normedScaledKernel α hκ t) where
  κ₀ := 1
  κ₁ := hκ.κ₁ / hκ.κ₀
  κ₀_pos := zero_lt_one
  κ₀_le_κ₁ := (one_le_div hκ.κ₀_pos).2 hκ.κ₀_le_κ₁
  measurable_κ :=
    (measurable_const.mul hκ.measurable_κ).comp
      (measurable_id.const_smul ((hκ.κ₀ * t) ^ (1 / α)))
  lower w := by
    rw [normedScaledKernel, scaledKernel_def]
    exact (inv_mul_cancel₀ hκ.κ₀_pos.ne').symm.trans_le
      (mul_le_mul_of_nonneg_left (hκ.lower _) (inv_nonneg.2 hκ.κ₀_pos.le))
  upper w := by
    rw [normedScaledKernel, scaledKernel_def, show hκ.κ₁ / hκ.κ₀ = hκ.κ₀⁻¹ * hκ.κ₁ from
      div_eq_inv_mul _ _]
    exact mul_le_mul_of_nonneg_left (hκ.upper _) (inv_nonneg.2 hκ.κ₀_pos.le)
  balance r hr := by
    have h1 := isStableLikeKernel_scaledKernel (α := α) (mul_pos hκ.κ₀_pos ht)
      (isStableLikeKernel_const_mul (inv_pos.2 hκ.κ₀_pos) hκ)
    exact h1.balance r hr

/-- Master scaling reduction (`\label{Scaling}` + `\label{Con3}`): for every
`IsStableLikeKernel κ`, $t > 0$, and $z \in \mathbb{R}^{2d}$,
$$p_t^\nu(z) = \kappa_0^{-2d/\alpha} \, t^{-2d/\alpha - d} \,
p_1^{\tilde{\nu}_{\kappa_0 t}}(\kappa_0^{-1/\alpha} \mathbb{T}_t^\alpha z).$$ -/
theorem kineticHeatKernel_eq_normedScaledKernel_one (hd : 1 ≤ d) {α : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ)
    {t : ℝ} (ht : 0 < t) (z : PhaseSpace d) :
    kineticHeatKernel (stableLikeLevyMeasure α κ) t z =
      hκ.κ₀ ^ (-(2 * (d : ℝ) / α)) * t ^ (-(2 * (d : ℝ) / α) - (d : ℝ)) *
        kineticHeatKernel (stableLikeLevyMeasure α (normedScaledKernel α hκ t)) 1
          (hκ.κ₀ ^ (-(1 / α)) • kineticScale α t z) := by
  have hk₀_pos : 0 < hκ.κ₀ := hκ.κ₀_pos
  let hκ_inv := isStableLikeKernel_const_mul (inv_pos.2 hk₀_pos) hκ
  have hfun_κ : (fun w : Ed ↦ hκ.κ₀ * (hκ.κ₀⁻¹ * κ w)) = κ := by
    ext w; rw [← mul_assoc, mul_inv_cancel₀ hk₀_pos.ne', one_mul]
  have hsc := kineticHeatKernel_const_mul_kernel_eq_one hd hα0 hα2 hk₀_pos hκ_inv ht z
  rw [hfun_κ] at hsc
  have hpref : hκ.κ₀ ^ d * (hκ.κ₀ * t) ^ (-((2 / α + 1) * (d : ℝ))) =
      hκ.κ₀ ^ (-(2 * (d : ℝ) / α)) * t ^ (-(2 * (d : ℝ) / α) - (d : ℝ)) := by
    rw [Real.mul_rpow hk₀_pos.le ht.le, ← Real.rpow_natCast hκ.κ₀ d, ← mul_assoc,
      ← Real.rpow_add hk₀_pos]
    congr 1
    · congr 1; ring
    · congr 1; ring
  have harg : kineticScale α (hκ.κ₀ * t) (phaseVec (hκ.κ₀ • phasePos z) (phaseVel z)) =
      hκ.κ₀ ^ (-(1 / α)) • kineticScale α t z := by
    have hx : (hκ.κ₀ * t) ^ (-(1 / α) - 1) * hκ.κ₀ =
        hκ.κ₀ ^ (-(1 / α)) * t ^ (-(1 / α) - 1) := by
      calc (hκ.κ₀ * t) ^ (-(1 / α) - 1) * hκ.κ₀
          = (hκ.κ₀ ^ (-(1 / α) - 1) * hκ.κ₀ ^ (1 : ℝ)) * t ^ (-(1 / α) - 1) := by
            rw [Real.mul_rpow hk₀_pos.le ht.le, Real.rpow_one]; ring
        _ = hκ.κ₀ ^ (-(1 / α)) * t ^ (-(1 / α) - 1) := by
            rw [← Real.rpow_add hk₀_pos]; congr 2; ring
    have hv : (hκ.κ₀ * t) ^ (-(1 / α)) = hκ.κ₀ ^ (-(1 / α)) * t ^ (-(1 / α)) :=
      Real.mul_rpow hk₀_pos.le ht.le
    ext i <;> simp only [kineticScale_def, phasePos_smul, phaseVel_smul,
      phasePos_phaseVec, phaseVel_phaseVec, smul_smul, hx, hv]
  rw [hsc, hpref, harg]
  rfl

/-! ### Lower Bound & Strict Positivity -/

/-- Heat kernel lower bound: there exists $C = C(d, \alpha) > 0$ such that for
every `IsStableLikeKernel κ`, every $t > 0$, and every $z \in \mathbb{R}^{2d}$,
$$p_t^\nu(z) \ge C \, \kappa_0^{-2d/\alpha} \, e^{-c_0^* (\kappa_1 / \kappa_0)} \,
t^{-2d/\alpha - d} \, \mathcal{N}_{d + \alpha}(\kappa_0^{-1/\alpha} \mathbb{T}_t^\alpha z).$$ -/
theorem kineticHeatKernel_lowerBound (hd : 1 ≤ d) {α : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ)
      {t : ℝ}, 0 < t → ∀ z : PhaseSpace d,
        C * hκ.κ₀ ^ (-(2 * (d : ℝ) / α)) *
          Real.exp (-cZeroStar d α * (hκ.κ₁ / hκ.κ₀)) *
          t ^ (-(2 * (d : ℝ) / α) - (d : ℝ)) *
          kineticKernelN ((d : ℝ) + α) (hκ.κ₀ ^ (-(1 / α)) • kineticScale α t z) ≤
        kineticHeatKernel (stableLikeLevyMeasure α κ) t z := by
  obtain ⟨C, hC_pos, hlow1⟩ := kineticHeatKernel_one_lowerBound hd hα0 hα2
  refine ⟨C, hC_pos, fun {κ} hκ {t} ht z ↦ ?_⟩
  let hκ_n := isStableLikeKernel_normedScaledKernel (α := α) hκ ht
  have h1 := hlow1 hκ_n le_rfl (hκ.κ₀ ^ (-(1 / α)) • kineticScale α t z)
  have hk₁_eq : hκ_n.κ₁ = hκ.κ₁ / hκ.κ₀ := rfl
  rw [hk₁_eq] at h1
  rw [kineticHeatKernel_eq_normedScaledKernel_one hd hα0 hα2 hκ ht z]
  have hpref_nn : 0 ≤ hκ.κ₀ ^ (-(2 * (d : ℝ) / α)) * t ^ (-(2 * (d : ℝ) / α) - (d : ℝ)) :=
    mul_nonneg (Real.rpow_nonneg hκ.κ₀_pos.le _) (Real.rpow_nonneg ht.le _)
  calc C * hκ.κ₀ ^ (-(2 * (d : ℝ) / α)) *
          Real.exp (-cZeroStar d α * (hκ.κ₁ / hκ.κ₀)) *
          t ^ (-(2 * (d : ℝ) / α) - (d : ℝ)) *
          kineticKernelN ((d : ℝ) + α) (hκ.κ₀ ^ (-(1 / α)) • kineticScale α t z)
      = (hκ.κ₀ ^ (-(2 * (d : ℝ) / α)) * t ^ (-(2 * (d : ℝ) / α) - (d : ℝ))) *
          (C * Real.exp (-cZeroStar d α * (hκ.κ₁ / hκ.κ₀)) *
            kineticKernelN ((d : ℝ) + α) (hκ.κ₀ ^ (-(1 / α)) • kineticScale α t z)) := by ring
    _ ≤ (hκ.κ₀ ^ (-(2 * (d : ℝ) / α)) * t ^ (-(2 * (d : ℝ) / α) - (d : ℝ))) *
          kineticHeatKernel (stableLikeLevyMeasure α (normedScaledKernel α hκ t)) 1
            (hκ.κ₀ ^ (-(1 / α)) • kineticScale α t z) :=
        mul_le_mul_of_nonneg_left h1 hpref_nn

/-- Two-point transition density lower bound (`\label{DQ1}` + `\label{TSE1}`) for
$p_t^\nu(z_0, z) = p_t^\nu(z - \theta_t z_0)$. -/
theorem kineticTransitionDensity_lowerBound (hd : 1 ≤ d) {α : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ)
      {t : ℝ}, 0 < t → ∀ z₀ z : PhaseSpace d,
        C * hκ.κ₀ ^ (-(2 * (d : ℝ) / α)) *
          Real.exp (-cZeroStar d α * (hκ.κ₁ / hκ.κ₀)) *
          t ^ (-(2 * (d : ℝ) / α) - (d : ℝ)) *
          kineticKernelN ((d : ℝ) + α)
            (hκ.κ₀ ^ (-(1 / α)) • kineticScale α t (z - galileanShift t z₀)) ≤
        kineticTransitionDensity (stableLikeLevyMeasure α κ) t z₀ z := by
  obtain ⟨C, hC_pos, hlow⟩ := kineticHeatKernel_lowerBound hd hα0 hα2
  exact ⟨C, hC_pos, fun {κ} hκ {t} ht z₀ z ↦ hlow hκ ht (z - galileanShift t z₀)⟩

/-- Strict positivity of the kinetic heat kernel $p_t^\nu(z) > 0$ for all $t > 0$ and
$z \in \mathbb{R}^{2d}$. -/
theorem kineticHeatKernel_pos (hd : 1 ≤ d) {α : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ)
    {t : ℝ} (ht : 0 < t) (z : PhaseSpace d) :
    0 < kineticHeatKernel (stableLikeLevyMeasure α κ) t z := by
  obtain ⟨C, hC_pos, hlow⟩ := kineticHeatKernel_lowerBound hd hα0 hα2
  have hk₀_pos : 0 < hκ.κ₀ := hκ.κ₀_pos
  exact lt_of_lt_of_le
    (mul_pos
      (mul_pos
        (mul_pos (mul_pos hC_pos (Real.rpow_pos_of_pos hk₀_pos _)) (Real.exp_pos _))
        (Real.rpow_pos_of_pos ht _))
      (kineticKernelN_pos _ _))
    (hlow hκ ht z)

/-- Strict positivity of the two-point transition density $p_t^\nu(z_0, z) > 0$ for all $t > 0$ and
$z_0, z \in \mathbb{R}^{2d}$. -/
theorem kineticTransitionDensity_pos (hd : 1 ≤ d) {α : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ)
    {t : ℝ} (ht : 0 < t) (z₀ z : PhaseSpace d) :
    0 < kineticTransitionDensity (stableLikeLevyMeasure α κ) t z₀ z :=
  kineticHeatKernel_pos hd hα0 hα2 hκ ht (z - galileanShift t z₀)

/-! ### Upper Bound & Mixed-Derivative Estimates -/

/-- Mixed-derivative upper bound: for any $j_x, j_v \in \mathbb{N}$, there exists
$C = C(d, \alpha, j_x, j_v) > 0$ such that for every `IsStableLikeKernel κ`, every $t > 0$, and
every $z \in \mathbb{R}^{2d}$,
$$\|\nabla_x^{j_x} \nabla_v^{j_v} p_t^\nu(z)\| \le
C \, \kappa_0^{-(2d + j_x + j_v)/\alpha} \,
\left(\frac{\kappa_1}{\kappa_0}\right)^{3 + 4d + 3\alpha} \,
t^{-(2d + j_x + j_v)/\alpha - j_x - d} \,
\mathcal{N}_{d + \alpha}(\kappa_0^{-1/\alpha} \mathbb{T}_t^\alpha z).$$ -/
theorem norm_mixedSpaceVelFDeriv_kineticHeatKernel_le (hd : 1 ≤ d) {α : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) (jx jv : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ)
      {t : ℝ}, 0 < t → ∀ z : PhaseSpace d,
        ‖mixedSpaceVelFDeriv jx jv (kineticHeatKernel (stableLikeLevyMeasure α κ) t) z‖ ≤
          C * hκ.κ₀ ^ (-((2 * (d : ℝ) + (jx : ℝ) + (jv : ℝ)) / α)) *
            (hκ.κ₁ / hκ.κ₀) ^ (3 + 4 * (d : ℝ) + 3 * α) *
            t ^ (-((2 * (d : ℝ) + (jx : ℝ) + (jv : ℝ)) / α) - (jx : ℝ) - (d : ℝ)) *
            kineticKernelN ((d : ℝ) + α) (hκ.κ₀ ^ (-(1 / α)) • kineticScale α t z) := by
  obtain ⟨C, hC_pos, hup1⟩ := norm_iteratedFDeriv_kineticHeatKernel_one_le hd hα0 hα2 (jx + jv)
  refine ⟨C, hC_pos, fun {κ} hκ {t} ht z ↦ ?_⟩
  have hk₀_pos : 0 < hκ.κ₀ := hκ.κ₀_pos
  let hκ_n := isStableLikeKernel_normedScaledKernel (α := α) hκ ht
  let p₁ : PhaseSpace d → ℝ :=
    kineticHeatKernel (stableLikeLevyMeasure α (normedScaledKernel α hκ t)) 1
  have hp₁_smooth : ContDiff ℝ (⊤ : ℕ∞) p₁ :=
    contDiff_kineticHeatKernel hd hα0 hα2 hκ_n zero_lt_one
  let c_pref : ℝ := hκ.κ₀ ^ (-(2 * (d : ℝ) / α)) * t ^ (-(2 * (d : ℝ) / α) - (d : ℝ))
  have hc_pos : 0 < c_pref := mul_pos (Real.rpow_pos_of_pos hk₀_pos _) (Real.rpow_pos_of_pos ht _)
  let a : ℝ := hκ.κ₀ ^ (-(1 / α)) * t ^ (-(1 / α) - 1)
  let b : ℝ := hκ.κ₀ ^ (-(1 / α)) * t ^ (-(1 / α))
  have ha_pos : 0 < a := mul_pos (Real.rpow_pos_of_pos hk₀_pos _) (Real.rpow_pos_of_pos ht _)
  have hb_pos : 0 < b := mul_pos (Real.rpow_pos_of_pos hk₀_pos _) (Real.rpow_pos_of_pos ht _)
  have harg_eq : ∀ w : PhaseSpace d,
      phaseVec (a • phasePos w) (b • phaseVel w) =
        hκ.κ₀ ^ (-(1 / α)) • kineticScale α t w := fun w ↦ by
    ext i <;> simp [a, b, kineticScale_def, smul_smul]
  have hfun_eq : kineticHeatKernel (stableLikeLevyMeasure α κ) t =
      fun w ↦ c_pref * p₁ (phaseVec (a • phasePos w) (b • phaseVel w)) := by
    ext w
    rw [harg_eq w]
    exact kineticHeatKernel_eq_normedScaledKernel_one hd hα0 hα2 hκ ht w
  have hg_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun w ↦ p₁ (phaseVec (a • phasePos w) (b • phaseVel w))) :=
    hp₁_smooth.comp (ContDiff.phaseVec (contDiff_phasePos.const_smul a)
      (contDiff_phaseVel.const_smul b))
  rw [hfun_eq, norm_mixedSpaceVelFDeriv_const_mul jx jv hg_smooth c_pref z, abs_of_pos hc_pos,
    norm_mixedSpaceVelFDeriv_comp_scale_of_contDiff jx jv hp₁_smooth a b z,
    abs_of_pos ha_pos, abs_of_pos hb_pos, harg_eq z]
  have hdom_iter : ‖mixedSpaceVelFDeriv jx jv p₁ (hκ.κ₀ ^ (-(1 / α)) • kineticScale α t z)‖ ≤
      C * (hκ.κ₁ / hκ.κ₀) ^ (3 + 4 * (d : ℝ) + 3 * α) *
        kineticKernelN ((d : ℝ) + α) (hκ.κ₀ ^ (-(1 / α)) • kineticScale α t z) :=
    (norm_mixedSpaceVelFDeriv_le_iteratedFDeriv_of_contDiff jx jv hp₁_smooth _).trans
      (hup1 hκ_n le_rfl _)
  have hscale_prod : c_pref * (a ^ jx * b ^ jv) =
      hκ.κ₀ ^ (-((2 * (d : ℝ) + (jx : ℝ) + (jv : ℝ)) / α)) *
        t ^ (-((2 * (d : ℝ) + (jx : ℝ) + (jv : ℝ)) / α) - (jx : ℝ) - (d : ℝ)) := by
    dsimp [c_pref, a, b]
    rw [mul_pow, mul_pow,
      ← Real.rpow_natCast (hκ.κ₀ ^ (-(1 / α))) jx, ← Real.rpow_mul hk₀_pos.le,
      ← Real.rpow_natCast (t ^ (-(1 / α) - 1)) jx, ← Real.rpow_mul ht.le,
      ← Real.rpow_natCast (hκ.κ₀ ^ (-(1 / α))) jv, ← Real.rpow_mul hk₀_pos.le,
      ← Real.rpow_natCast (t ^ (-(1 / α))) jv, ← Real.rpow_mul ht.le]
    calc hκ.κ₀ ^ (-(2 * (d : ℝ) / α)) * t ^ (-(2 * (d : ℝ) / α) - (d : ℝ)) *
            (hκ.κ₀ ^ (-(1 / α) * (jx : ℝ)) * t ^ ((-(1 / α) - 1) * (jx : ℝ)) *
              (hκ.κ₀ ^ (-(1 / α) * (jv : ℝ)) * t ^ (-(1 / α) * (jv : ℝ))))
        = (hκ.κ₀ ^ (-(2 * (d : ℝ) / α)) * hκ.κ₀ ^ (-(1 / α) * (jx : ℝ)) *
              hκ.κ₀ ^ (-(1 / α) * (jv : ℝ))) *
            (t ^ (-(2 * (d : ℝ) / α) - (d : ℝ)) * t ^ ((-(1 / α) - 1) * (jx : ℝ)) *
              t ^ (-(1 / α) * (jv : ℝ))) := by ring
      _ = hκ.κ₀ ^ (-((2 * (d : ℝ) + (jx : ℝ) + (jv : ℝ)) / α)) *
            t ^ (-((2 * (d : ℝ) + (jx : ℝ) + (jv : ℝ)) / α) - (jx : ℝ) - (d : ℝ)) := by
          rw [← Real.rpow_add hk₀_pos, ← Real.rpow_add hk₀_pos,
            ← Real.rpow_add ht, ← Real.rpow_add ht]
          congr 1 <;> [congr 1; congr 1] <;> field_simp [hα0.ne'] <;> ring
  calc c_pref * (a ^ jx * b ^ jv *
          ‖mixedSpaceVelFDeriv jx jv p₁ (hκ.κ₀ ^ (-(1 / α)) • kineticScale α t z)‖)
      = (c_pref * (a ^ jx * b ^ jv)) *
          ‖mixedSpaceVelFDeriv jx jv p₁ (hκ.κ₀ ^ (-(1 / α)) • kineticScale α t z)‖ := by ring
    _ ≤ (hκ.κ₀ ^ (-((2 * (d : ℝ) + (jx : ℝ) + (jv : ℝ)) / α)) *
          t ^ (-((2 * (d : ℝ) + (jx : ℝ) + (jv : ℝ)) / α) - (jx : ℝ) - (d : ℝ))) *
          (C * (hκ.κ₁ / hκ.κ₀) ^ (3 + 4 * (d : ℝ) + 3 * α) *
            kineticKernelN ((d : ℝ) + α) (hκ.κ₀ ^ (-(1 / α)) • kineticScale α t z)) := by
        rw [hscale_prod]
        exact mul_le_mul_of_nonneg_left hdom_iter (by positivity)
    _ = C * hκ.κ₀ ^ (-((2 * (d : ℝ) + (jx : ℝ) + (jv : ℝ)) / α)) *
          (hκ.κ₁ / hκ.κ₀) ^ (3 + 4 * (d : ℝ) + 3 * α) *
          t ^ (-((2 * (d : ℝ) + (jx : ℝ) + (jv : ℝ)) / α) - (jx : ℝ) - (d : ℝ)) *
          kineticKernelN ((d : ℝ) + α) (hκ.κ₀ ^ (-(1 / α)) • kineticScale α t z) := by ring

/-- Two-point mixed-derivative upper bound (`\label{DQ1}` + `\label{TSE3}`) for
$p_t^\nu(z_0, z) = p_t^\nu(z - \theta_t z_0)$. -/
theorem norm_mixedSpaceVelFDeriv_kineticTransitionDensity_le (hd : 1 ≤ d) {α : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) (jx jv : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ)
      {t : ℝ}, 0 < t → ∀ z₀ z : PhaseSpace d,
        ‖mixedSpaceVelFDeriv jx jv
            (kineticTransitionDensity (stableLikeLevyMeasure α κ) t z₀) z‖ ≤
          C * hκ.κ₀ ^ (-((2 * (d : ℝ) + (jx : ℝ) + (jv : ℝ)) / α)) *
            (hκ.κ₁ / hκ.κ₀) ^ (3 + 4 * (d : ℝ) + 3 * α) *
            t ^ (-((2 * (d : ℝ) + (jx : ℝ) + (jv : ℝ)) / α) - (jx : ℝ) - (d : ℝ)) *
            kineticKernelN ((d : ℝ) + α)
              (hκ.κ₀ ^ (-(1 / α)) • kineticScale α t (z - galileanShift t z₀)) := by
  obtain ⟨C, hC_pos, hup⟩ := norm_mixedSpaceVelFDeriv_kineticHeatKernel_le hd hα0 hα2 jx jv
  refine ⟨C, hC_pos, fun {κ} hκ {t} ht z₀ z ↦ ?_⟩
  have heq : kineticTransitionDensity (stableLikeLevyMeasure α κ) t z₀ =
      fun w ↦ kineticHeatKernel (stableLikeLevyMeasure α κ) t (w - galileanShift t z₀) := rfl
  rw [heq, norm_mixedSpaceVelFDeriv_comp_sub]
  exact hup hκ ht (z - galileanShift t z₀)

/-- Scalar heat kernel upper bound ($j_x = j_v = 0$ of `\label{TSE3}`):
$p_t^\nu(z) \le C \, \kappa_0^{-2d/\alpha} \, (\kappa_1 / \kappa_0)^{3 + 4d + 3\alpha} \,
t^{-2d/\alpha - d} \, \mathcal{N}_{d + \alpha}(\kappa_0^{-1/\alpha} \mathbb{T}_t^\alpha z)$. -/
theorem kineticHeatKernel_upperBound (hd : 1 ≤ d) {α : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ)
      {t : ℝ}, 0 < t → ∀ z : PhaseSpace d,
        kineticHeatKernel (stableLikeLevyMeasure α κ) t z ≤
          C * hκ.κ₀ ^ (-(2 * (d : ℝ) / α)) *
            (hκ.κ₁ / hκ.κ₀) ^ (3 + 4 * (d : ℝ) + 3 * α) *
            t ^ (-(2 * (d : ℝ) / α) - (d : ℝ)) *
            kineticKernelN ((d : ℝ) + α) (hκ.κ₀ ^ (-(1 / α)) • kineticScale α t z) := by
  obtain ⟨C, hC_pos, hup⟩ := norm_mixedSpaceVelFDeriv_kineticHeatKernel_le hd hα0 hα2 0 0
  refine ⟨C, hC_pos, fun {κ} hκ {t} ht z ↦ ?_⟩
  have h0 := hup hκ ht z
  rw [norm_mixedSpaceVelFDeriv_zero_zero,
    abs_of_pos (kineticHeatKernel_pos hd hα0 hα2 hκ ht z)] at h0
  simpa using h0

/-- Full two-sided scalar heat kernel estimate (`\label{TSE1}` and `\label{TSE3}` at
$j_x = j_v = 0$) for $p_t^\nu(z)$. -/
theorem kineticHeatKernel_bounds (hd : 1 ≤ d) {α : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) :
    ∃ C₀ C₁ : ℝ, 0 < C₀ ∧ 0 < C₁ ∧ ∀ {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ)
      {t : ℝ}, 0 < t → ∀ z : PhaseSpace d,
        C₀ * hκ.κ₀ ^ (-(2 * (d : ℝ) / α)) *
          Real.exp (-cZeroStar d α * (hκ.κ₁ / hκ.κ₀)) *
          t ^ (-(2 * (d : ℝ) / α) - (d : ℝ)) *
          kineticKernelN ((d : ℝ) + α) (hκ.κ₀ ^ (-(1 / α)) • kineticScale α t z) ≤
        kineticHeatKernel (stableLikeLevyMeasure α κ) t z ∧
        kineticHeatKernel (stableLikeLevyMeasure α κ) t z ≤
          C₁ * hκ.κ₀ ^ (-(2 * (d : ℝ) / α)) *
            (hκ.κ₁ / hκ.κ₀) ^ (3 + 4 * (d : ℝ) + 3 * α) *
            t ^ (-(2 * (d : ℝ) / α) - (d : ℝ)) *
            kineticKernelN ((d : ℝ) + α) (hκ.κ₀ ^ (-(1 / α)) • kineticScale α t z) := by
  obtain ⟨C₀, hC₀, hlow⟩ := kineticHeatKernel_lowerBound hd hα0 hα2
  obtain ⟨C₁, hC₁, hup⟩ := kineticHeatKernel_upperBound hd hα0 hα2
  exact ⟨C₀, C₁, hC₀, hC₁, fun {κ} hκ {t} ht z ↦ ⟨hlow hκ ht z, hup hκ ht z⟩⟩

/-- Full two-sided transition density estimate (`\label{DQ1}` + `\label{TSE1}` + `\label{TSE3}`)
for $p_t^\nu(z_0, z) = p_t^\nu(z - \theta_t z_0)$. -/
theorem kineticTransitionDensity_bounds (hd : 1 ≤ d) {α : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) :
    ∃ C₀ C₁ : ℝ, 0 < C₀ ∧ 0 < C₁ ∧ ∀ {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ)
      {t : ℝ}, 0 < t → ∀ z₀ z : PhaseSpace d,
        C₀ * hκ.κ₀ ^ (-(2 * (d : ℝ) / α)) *
          Real.exp (-cZeroStar d α * (hκ.κ₁ / hκ.κ₀)) *
          t ^ (-(2 * (d : ℝ) / α) - (d : ℝ)) *
          kineticKernelN ((d : ℝ) + α)
            (hκ.κ₀ ^ (-(1 / α)) • kineticScale α t (z - galileanShift t z₀)) ≤
        kineticTransitionDensity (stableLikeLevyMeasure α κ) t z₀ z ∧
        kineticTransitionDensity (stableLikeLevyMeasure α κ) t z₀ z ≤
          C₁ * hκ.κ₀ ^ (-(2 * (d : ℝ) / α)) *
            (hκ.κ₁ / hκ.κ₀) ^ (3 + 4 * (d : ℝ) + 3 * α) *
            t ^ (-(2 * (d : ℝ) / α) - (d : ℝ)) *
            kineticKernelN ((d : ℝ) + α)
              (hκ.κ₀ ^ (-(1 / α)) • kineticScale α t (z - galileanShift t z₀)) := by
  obtain ⟨C₀, C₁, hC₀, hC₁, hb⟩ := kineticHeatKernel_bounds hd hα0 hα2
  exact ⟨C₀, C₁, hC₀, hC₁, fun {κ} hκ {t} ht z₀ z ↦ hb hκ ht (z - galileanShift t z₀)⟩

/-! ### Logarithmic Gradient Estimate (Remark 1.3, `L321`) -/

/-- Logarithmic gradient estimate: there exists $C = C(d, \alpha) > 0$ such that for every
`IsStableLikeKernel κ`, every $t > 0$, and every $z = (x, v) \in \mathbb{R}^{2d}$,
$$t^{1/\alpha + 1} \|\nabla_x \log p_t^\nu(z)\| + t^{1/\alpha} \|\nabla_v \log p_t^\nu(z)\| \le
C \, \kappa_0^{-1/\alpha} \, e^{c_0^* (\kappa_1 / \kappa_0)} \,
\left(\frac{\kappa_1}{\kappa_0}\right)^{3 + 4d + 3\alpha}.$$ -/
theorem norm_fderiv_log_kineticHeatKernel_le (hd : 1 ≤ d) {α : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ)
      {t : ℝ}, 0 < t → ∀ z : PhaseSpace d,
        t ^ (1 / α + 1) *
            ‖fderiv ℝ (fun x : Ed ↦
              Real.log (kineticHeatKernel (stableLikeLevyMeasure α κ) t
                (phaseVec x (phaseVel z)))) (phasePos z)‖ +
          t ^ (1 / α) *
            ‖fderiv ℝ (fun v : Ed ↦
              Real.log (kineticHeatKernel (stableLikeLevyMeasure α κ) t
                (phaseVec (phasePos z) v))) (phaseVel z)‖ ≤
          C * hκ.κ₀ ^ (-(1 / α)) *
            Real.exp (cZeroStar d α * (hκ.κ₁ / hκ.κ₀)) *
            (hκ.κ₁ / hκ.κ₀) ^ (3 + 4 * (d : ℝ) + 3 * α) := by
  obtain ⟨C₀, hC₀_pos, hlow⟩ := kineticHeatKernel_lowerBound hd hα0 hα2
  obtain ⟨C_x, hCx_pos, hup_x⟩ := norm_mixedSpaceVelFDeriv_kineticHeatKernel_le hd hα0 hα2 1 0
  obtain ⟨C_v, hCv_pos, hup_v⟩ := norm_mixedSpaceVelFDeriv_kineticHeatKernel_le hd hα0 hα2 0 1
  set C_log : ℝ := (C_x + C_v) / C₀ with hClog_def
  refine ⟨C_log, div_pos (add_pos hCx_pos hCv_pos) hC₀_pos, fun {κ} hκ {t} ht z ↦ ?_⟩
  let ν := stableLikeLevyMeasure α κ
  let p := kineticHeatKernel ν t
  have hk₀_pos : 0 < hκ.κ₀ := hκ.κ₀_pos
  have hp_pos : 0 < p z := kineticHeatKernel_pos hd hα0 hα2 hκ ht z
  have hp_smooth : ContDiff ℝ (⊤ : ℕ∞) p := contDiff_kineticHeatKernel hd hα0 hα2 hκ ht
  have hdiff_x : DifferentiableAt ℝ (fun x : Ed ↦ p (phaseVec x (phaseVel z))) (phasePos z) :=
    ((hp_smooth.comp (ContDiff.phaseVec contDiff_id contDiff_const)).differentiable
      (by simp)).differentiableAt
  have hdiff_v : DifferentiableAt ℝ (fun v : Ed ↦ p (phaseVec (phasePos z) v)) (phaseVel z) :=
    ((hp_smooth.comp (ContDiff.phaseVec contDiff_const contDiff_id)).differentiable
      (by simp)).differentiableAt
  have hp_z_eq : p (phaseVec (phasePos z) (phaseVel z)) = p z := by
    rw [phaseVec_phasePos_phaseVel]
  have hlog_x : ‖fderiv ℝ (fun x : Ed ↦ Real.log (p (phaseVec x (phaseVel z)))) (phasePos z)‖ =
      ‖mixedSpaceVelFDeriv 1 0 p z‖ / p z := by
    rw [fderiv.log hdiff_x (by rw [hp_z_eq]; exact hp_pos.ne'), hp_z_eq, norm_smul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.2 hp_pos), norm_mixedSpaceVelFDeriv_one_zero,
      div_eq_inv_mul]
  have hlog_v : ‖fderiv ℝ (fun v : Ed ↦ Real.log (p (phaseVec (phasePos z) v))) (phaseVel z)‖ =
      ‖mixedSpaceVelFDeriv 0 1 p z‖ / p z := by
    rw [fderiv.log hdiff_v (by rw [hp_z_eq]; exact hp_pos.ne'), hp_z_eq, norm_smul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.2 hp_pos), norm_mixedSpaceVelFDeriv_zero_one,
      div_eq_inv_mul]
  rw [hlog_x, hlog_v]
  let w_sc := hκ.κ₀ ^ (-(1 / α)) • kineticScale α t z
  let N_val := kineticKernelN ((d : ℝ) + α) w_sc
  have hN_pos : 0 < N_val := kineticKernelN_pos _ _
  have hx_bound : t ^ (1 / α + 1) * ‖mixedSpaceVelFDeriv 1 0 p z‖ ≤
      C_x * hκ.κ₀ ^ (-((2 * (d : ℝ) + 1) / α)) *
        (hκ.κ₁ / hκ.κ₀) ^ (3 + 4 * (d : ℝ) + 3 * α) *
        t ^ (-(2 * (d : ℝ) / α) - (d : ℝ)) * N_val := by
    have h1 := mul_le_mul_of_nonneg_left (hup_x hκ ht z) (Real.rpow_nonneg ht.le (1 / α + 1))
    refine h1.trans_eq ?_
    simp only [Nat.cast_one, Nat.cast_zero, add_zero]
    have ht_eq : t ^ (1 / α + 1) * t ^ (-((2 * (d : ℝ) + 1) / α) - 1 - (d : ℝ)) =
        t ^ (-(2 * (d : ℝ) / α) - (d : ℝ)) := by
      rw [← Real.rpow_add ht]; congr 1; field_simp [hα0.ne']; ring
    calc t ^ (1 / α + 1) *
            (C_x * hκ.κ₀ ^ (-((2 * (d : ℝ) + 1) / α)) *
              (hκ.κ₁ / hκ.κ₀) ^ (3 + 4 * (d : ℝ) + 3 * α) *
              t ^ (-((2 * (d : ℝ) + 1) / α) - 1 - (d : ℝ)) * N_val)
        = C_x * hκ.κ₀ ^ (-((2 * (d : ℝ) + 1) / α)) *
            (hκ.κ₁ / hκ.κ₀) ^ (3 + 4 * (d : ℝ) + 3 * α) *
            (t ^ (1 / α + 1) * t ^ (-((2 * (d : ℝ) + 1) / α) - 1 - (d : ℝ))) * N_val := by ring
      _ = _ := by rw [ht_eq]
  have hv_bound : t ^ (1 / α) * ‖mixedSpaceVelFDeriv 0 1 p z‖ ≤
      C_v * hκ.κ₀ ^ (-((2 * (d : ℝ) + 1) / α)) *
        (hκ.κ₁ / hκ.κ₀) ^ (3 + 4 * (d : ℝ) + 3 * α) *
        t ^ (-(2 * (d : ℝ) / α) - (d : ℝ)) * N_val := by
    have h1 := mul_le_mul_of_nonneg_left (hup_v hκ ht z) (Real.rpow_nonneg ht.le (1 / α))
    refine h1.trans_eq ?_
    simp only [Nat.cast_zero, Nat.cast_one, add_zero, sub_zero]
    have ht_eq : t ^ (1 / α) * t ^ (-((2 * (d : ℝ) + 1) / α) - (d : ℝ)) =
        t ^ (-(2 * (d : ℝ) / α) - (d : ℝ)) := by
      rw [← Real.rpow_add ht]; congr 1; field_simp [hα0.ne']; ring
    calc t ^ (1 / α) *
            (C_v * hκ.κ₀ ^ (-((2 * (d : ℝ) + 1) / α)) *
              (hκ.κ₁ / hκ.κ₀) ^ (3 + 4 * (d : ℝ) + 3 * α) *
              t ^ (-((2 * (d : ℝ) + 1) / α) - (d : ℝ)) * N_val)
        = C_v * hκ.κ₀ ^ (-((2 * (d : ℝ) + 1) / α)) *
            (hκ.κ₁ / hκ.κ₀) ^ (3 + 4 * (d : ℝ) + 3 * α) *
            (t ^ (1 / α) * t ^ (-((2 * (d : ℝ) + 1) / α) - (d : ℝ))) * N_val := by ring
      _ = _ := by rw [ht_eq]
  let L_den : ℝ := C₀ * hκ.κ₀ ^ (-(2 * (d : ℝ) / α)) *
    Real.exp (-cZeroStar d α * (hκ.κ₁ / hκ.κ₀)) *
    t ^ (-(2 * (d : ℝ) / α) - (d : ℝ)) * N_val
  have hL_pos : 0 < L_den :=
    mul_pos (mul_pos (mul_pos (mul_pos hC₀_pos (Real.rpow_pos_of_pos hk₀_pos _))
      (Real.exp_pos _)) (Real.rpow_pos_of_pos ht _)) hN_pos
  have hp_ge_L : L_den ≤ p z := hlow hκ ht z
  have hsum_num : t ^ (1 / α + 1) * ‖mixedSpaceVelFDeriv 1 0 p z‖ +
        t ^ (1 / α) * ‖mixedSpaceVelFDeriv 0 1 p z‖ ≤
      (C_log * hκ.κ₀ ^ (-(1 / α)) *
        Real.exp (cZeroStar d α * (hκ.κ₁ / hκ.κ₀)) *
        (hκ.κ₁ / hκ.κ₀) ^ (3 + 4 * (d : ℝ) + 3 * α)) * L_den := by
    have hk_split : hκ.κ₀ ^ (-((2 * (d : ℝ) + 1) / α)) =
        hκ.κ₀ ^ (-(1 / α)) * hκ.κ₀ ^ (-(2 * (d : ℝ) / α)) := by
      rw [← Real.rpow_add hk₀_pos]; congr 1; field_simp [hα0.ne']; ring
    have hexp_cancel : Real.exp (cZeroStar d α * (hκ.κ₁ / hκ.κ₀)) *
        Real.exp (-cZeroStar d α * (hκ.κ₁ / hκ.κ₀)) = 1 := by
      rw [← Real.exp_add, show cZeroStar d α * (hκ.κ₁ / hκ.κ₀) +
        -cZeroStar d α * (hκ.κ₁ / hκ.κ₀) = 0 by ring, Real.exp_zero]
    calc t ^ (1 / α + 1) * ‖mixedSpaceVelFDeriv 1 0 p z‖ +
            t ^ (1 / α) * ‖mixedSpaceVelFDeriv 0 1 p z‖
        ≤ (C_x + C_v) * hκ.κ₀ ^ (-((2 * (d : ℝ) + 1) / α)) *
            (hκ.κ₁ / hκ.κ₀) ^ (3 + 4 * (d : ℝ) + 3 * α) *
            t ^ (-(2 * (d : ℝ) / α) - (d : ℝ)) * N_val := by
          have h := add_le_add hx_bound hv_bound
          linarith only [h]
      _ = (C_log * hκ.κ₀ ^ (-(1 / α)) *
            Real.exp (cZeroStar d α * (hκ.κ₁ / hκ.κ₀)) *
            (hκ.κ₁ / hκ.κ₀) ^ (3 + 4 * (d : ℝ) + 3 * α)) * L_den := by
          dsimp only [L_den]
          rw [hClog_def, hk_split]
          calc (C_x + C_v) * (hκ.κ₀ ^ (-(1 / α)) * hκ.κ₀ ^ (-(2 * (d : ℝ) / α))) *
                  (hκ.κ₁ / hκ.κ₀) ^ (3 + 4 * (d : ℝ) + 3 * α) *
                  t ^ (-(2 * (d : ℝ) / α) - (d : ℝ)) * N_val
              = ((C_x + C_v) / C₀ * C₀) * hκ.κ₀ ^ (-(1 / α)) *
                  hκ.κ₀ ^ (-(2 * (d : ℝ) / α)) *
                  (Real.exp (cZeroStar d α * (hκ.κ₁ / hκ.κ₀)) *
                    Real.exp (-cZeroStar d α * (hκ.κ₁ / hκ.κ₀))) *
                  (hκ.κ₁ / hκ.κ₀) ^ (3 + 4 * (d : ℝ) + 3 * α) *
                  t ^ (-(2 * (d : ℝ) / α) - (d : ℝ)) * N_val := by
                rw [div_mul_cancel₀ _ hC₀_pos.ne', hexp_cancel, mul_one]; ring
            _ = _ := by ring
  calc t ^ (1 / α + 1) * (‖mixedSpaceVelFDeriv 1 0 p z‖ / p z) +
          t ^ (1 / α) * (‖mixedSpaceVelFDeriv 0 1 p z‖ / p z)
      = (t ^ (1 / α + 1) * ‖mixedSpaceVelFDeriv 1 0 p z‖ +
          t ^ (1 / α) * ‖mixedSpaceVelFDeriv 0 1 p z‖) / p z := by ring
    _ ≤ (t ^ (1 / α + 1) * ‖mixedSpaceVelFDeriv 1 0 p z‖ +
          t ^ (1 / α) * ‖mixedSpaceVelFDeriv 0 1 p z‖) / L_den :=
        div_le_div_of_nonneg_left (by positivity) hL_pos hp_ge_L
    _ ≤ C_log * hκ.κ₀ ^ (-(1 / α)) *
          Real.exp (cZeroStar d α * (hκ.κ₁ / hκ.κ₀)) *
          (hκ.κ₁ / hκ.κ₀) ^ (3 + 4 * (d : ℝ) + 3 * α) :=
        (div_le_iff₀ hL_pos).2 hsum_num

/-! ### Concrete Non-Degenerate Witnesses Instantiating the Heat Kernel Bounds -/

/-- Unconditional isotropic fractional Kolmogorov heat kernel bounds ($\kappa \equiv 1$): for every
$d \ge 1$ and $\alpha \in (0, 2)$, the isotropic stable Lévy measure
$\nu_1(\mathrm{d}x) = \|x\|^{-(d + \alpha)}\,\mathrm{d}x$ satisfies
$$C_0 \, t^{-2d/\alpha - d} \, \mathcal{N}_{d + \alpha}(\mathbb{T}_t^\alpha z) \le
p_t^{\nu_1}(z) \le
C_1 \, t^{-2d/\alpha - d} \, \mathcal{N}_{d + \alpha}(\mathbb{T}_t^\alpha z)$$
for all $t > 0$ and $z \in \mathbb{R}^{2d}$. -/
theorem isotropic_kineticHeatKernel_bounds (hd : 1 ≤ d) {α : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) :
    ∃ C₀ C₁ : ℝ, 0 < C₀ ∧ 0 < C₁ ∧ ∀ {t : ℝ}, 0 < t → ∀ z : PhaseSpace d,
      C₀ * t ^ (-(2 * (d : ℝ) / α) - (d : ℝ)) *
        kineticKernelN ((d : ℝ) + α) (kineticScale α t z) ≤
      kineticHeatKernel (stableLikeLevyMeasure α (fun _ : Ed ↦ (1 : ℝ))) t z ∧
      kineticHeatKernel (stableLikeLevyMeasure α (fun _ : Ed ↦ (1 : ℝ))) t z ≤
        C₁ * t ^ (-(2 * (d : ℝ) / α) - (d : ℝ)) *
          kineticKernelN ((d : ℝ) + α) (kineticScale α t z) := by
  obtain ⟨B₀, B₁, hB₀_pos, hB₁_pos, hb⟩ := kineticHeatKernel_bounds hd hα0 hα2
  let h1 := isStableLikeKernel_const_one hd
  have hk₀ : h1.κ₀ = 1 := rfl
  have hk₁ : h1.κ₁ = 1 := rfl
  refine ⟨B₀ * Real.exp (-cZeroStar d α), B₁, mul_pos hB₀_pos (Real.exp_pos _), hB₁_pos,
    fun {t} ht z ↦ ?_⟩
  have h := hb h1 ht z
  simpa [hk₀, hk₁, mul_assoc] using h

/-- Unconditional non-symmetric 2D stable-like kinetic heat kernel witness: the concrete
non-symmetric polar kernel `nonSymmKernel2D` ($\kappa(x) = 2 + \cos(3\theta) \in [1, 3]$ on
$\mathbb{R}^2$, satisfying $\kappa(x) \ne \kappa(-x)$) satisfies `IsStableLikeKernel` and its
associated kinetic heat kernel satisfies two-sided $\mathcal{N}_{2 + \alpha}$ bounds
unconditionally for all $\alpha \in (0, 2)$, $t > 0$, and $z \in \mathbb{R}^4$. -/
theorem nonSymmKernel2D_kineticHeatKernel_bounds {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    (∃ x : EuclideanSpace ℝ (Fin 2), nonSymmKernel2D (-x) ≠ nonSymmKernel2D x) ∧
    ∃ C₀ C₁ : ℝ, 0 < C₀ ∧ 0 < C₁ ∧ ∀ {t : ℝ}, 0 < t → ∀ z : PhaseSpace 2,
      C₀ * t ^ (-(4 / α) - 2) * kineticKernelN (2 + α) (kineticScale α t z) ≤
        kineticHeatKernel (stableLikeLevyMeasure α nonSymmKernel2D) t z ∧
      kineticHeatKernel (stableLikeLevyMeasure α nonSymmKernel2D) t z ≤
        C₁ * t ^ (-(4 / α) - 2) * kineticKernelN (2 + α) (kineticScale α t z) := by
  refine ⟨exists_nonSymmKernel2D_asym, ?_⟩
  have hd2 : 1 ≤ (2 : ℕ) := by decide
  obtain ⟨B₀, B₁, hB₀_pos, hB₁_pos, hb⟩ := kineticHeatKernel_bounds hd2 hα0 hα2
  let hns := isStableLikeKernel_nonSymmKernel2D
  have hk₀ : hns.κ₀ = 1 := rfl
  have hk₁ : hns.κ₁ = 3 := rfl
  set C₀ : ℝ := B₀ * Real.exp (-cZeroStar 2 α * 3) with hC₀_def
  set C₁ : ℝ := B₁ * (3 : ℝ) ^ (11 + 3 * α) with hC₁_def
  refine ⟨C₀, C₁, mul_pos hB₀_pos (Real.exp_pos _), mul_pos hB₁_pos (by positivity),
    fun {t} ht z ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := hb hns ht z
  rw [hk₀, hk₁] at hlo hhi
  simp only [Real.one_rpow, one_smul, div_one] at hlo hhi
  norm_num at hlo hhi
  refine ⟨?_, ?_⟩
  · rw [hC₀_def, show -cZeroStar 2 α * 3 = -(cZeroStar 2 α * 3) by ring]
    exact hlo
  · rw [hC₁_def]
    exact hhi

end MainHeatKernelResults

end Papers.arxiv_2410_18614
