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

public import Papers.arxiv_2410_18614.HeatKernelOperators

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# Kolmogorov and Fokker–Planck PDEs for the Nonlocal Kinetic Heat Kernel

Pointwise classical time-differentiability and nonlocal kinetic PDEs (`L254`, `L270`) together with
Dirac initial-data weak convergence (`L266`) as $t \to 0^+$ for Haojie Hou and Xicheng Zhang,
*"Heat kernel estimates for nonlocal kinetic operators"* (`arXiv:2410.18614`), proved in Lean with
standard Lean axioms.

## Main declarations

* **Backward Kolmogorov PDE (`L254`)**:
  `hasDerivAt_kineticTransitionDensity_backward`:
  $\partial_t p_t^\nu(z_0, z) = \mathscr{K}_\nu(p_t^\nu(\cdot, z))(z_0)$ for all $t > 0$ and
  $z_0, z \in \mathbb{R}^{2d}$.
* **Forward Fokker–Planck PDE (`L270`)**:
  `hasDerivAt_kineticTransitionDensity_forward`:
  $\partial_t p_t^\nu(z_0, z) = \mathscr{K}_\nu^*(p_t^\nu(z_0, \cdot))(z)$ for all $t > 0$ and
  $z_0, z \in \mathbb{R}^{2d}$.
* **Origin heat equation**:
  `hasDerivAt_kineticHeatKernel`:
  $\partial_t p_t^\nu(z) = \mathscr{K}_\nu^*(p_t^\nu)(z)$ for all $t > 0$ and
  $z \in \mathbb{R}^{2d}$.
* **Dirac initial-data weak convergence (`L266`)**:
  `tendsto_integral_kineticTransitionDensity_nhdsGT_zero`:
  $\lim_{t \to 0^+} \int_{\mathbb{R}^{2d}} f(z) p_t^\nu(z_0, z)\,\mathrm{d}z = f(z_0)$ for bounded
  continuous $f : \mathbb{R}^{2d} \to \mathbb{R}$.

## Source correspondence

* `Heat-Kernel-Estimate-11.18.tex`:
  * Section 1.1: fundamental solution equations `\partial_t p_t(z_0, z) = \mathscr{K}_\nu^* p_t`
    (`L270`), Kolmogorov generator equation (`L254`), and `\label{DY1}` (`L266`).
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal FourierTransform Nat NNReal Real RealInnerProductSpace Topology

namespace Papers.arxiv_2410_18614

section KineticHeatKernelPDE

variable {d : ℕ}
local notation "Ed" => EuclideanSpace ℝ (Fin d)

/-! ### Backward Kolmogorov and Forward Fokker–Planck PDEs (`L254`, `L270`) -/

/-- **Backward Kolmogorov PDE (`L254`)**: for every $t > 0$ and $z_0, z \in \mathbb{R}^{2d}$,
$\partial_t p_t^\nu(z_0, z) = \mathscr{K}_\nu(p_t^\nu(\cdot, z))(z_0)$. -/
theorem hasDerivAt_kineticTransitionDensity_backward (hd : 1 ≤ d) {α : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ)
    {t : ℝ} (ht : 0 < t) (z₀ z : PhaseSpace d) :
    HasDerivAt (fun s : ℝ ↦ kineticTransitionDensity (stableLikeLevyMeasure α κ) s z₀ z)
      (kineticOperator (stableLikeLevyMeasure α κ)
        (fun y ↦ kineticTransitionDensity (stableLikeLevyMeasure α κ) t y z) z₀) t := by
  let ν := stableLikeLevyMeasure α κ
  have hν := isLevyMeasure_stableLikeLevyMeasure hd hα0 hα2 hκ
  have hdom_ball : (smallJumpMeasure0 α κ).restrict (closedBall (0 : Ed) 1) ≤ ν :=
    Measure.restrict_le_self.trans (by rw [smallJumpMeasure0_def]; exact Measure.restrict_le_self)
  have ht2 : 0 < t / 2 := half_pos ht
  let F : ℝ → PhaseSpace d → ℂ := fun s w ↦
    Complex.exp (-Complex.I * (⟪w, z - galileanShift s z₀⟫ : ℂ)) *
      Complex.exp (-kineticFourierExponent ν s w)
  let F' : ℝ → PhaseSpace d → ℂ := fun s w ↦
    (Complex.I * (⟪phasePos w, phaseVel z₀⟫ : ℂ) -
        kineticLevyExponent ν (s • phasePos w + phaseVel w)) *
      Complex.exp (-Complex.I * (⟪w, z - galileanShift s z₀⟫ : ℂ)) *
      Complex.exp (-kineticFourierExponent ν s w)
  let M_ν : ℝ := 2 * ∫ x : Ed, min 1 (‖x‖ ^ 2) ∂ν
  let bnd : PhaseSpace d → ℝ := fun w ↦
    (‖phaseVel z₀‖ * ‖w‖ + M_ν * ((2 * t + 1) ^ 2 * ‖w‖ ^ 2 + 1)) *
      ‖Complex.exp (-kineticFourierExponent ν (t / 2) w)‖
  have hbnd_int : Integrable bnd volume := by
    have hm0 := integrable_pow_mul_cexp_neg_kineticFourierExponent hd hα0 hα2 hκ
      zero_lt_one le_rfl hν hdom_ball ht2 0
    have hm1 := integrable_pow_mul_cexp_neg_kineticFourierExponent hd hα0 hα2 hκ
      zero_lt_one le_rfl hν hdom_ball ht2 1
    have hm2 := integrable_pow_mul_cexp_neg_kineticFourierExponent hd hα0 hα2 hκ
      zero_lt_one le_rfl hν hdom_ball ht2 2
    refine (((hm1.const_mul ‖phaseVel z₀‖).add
      (hm2.const_mul (M_ν * (2 * t + 1) ^ 2))).add (hm0.const_mul M_ν)).congr
      (ae_of_all _ fun w ↦ ?_)
    dsimp [bnd]; simp only [pow_zero, pow_one, one_mul]; ring
  have hs_nhds : Ioo (t / 2) (2 * t) ∈ 𝓝 t :=
    Ioo_mem_nhds (by linarith) (by linarith)
  have hF_meas : ∀ s : ℝ, AEStronglyMeasurable (F s) volume := fun s ↦
    (((Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_id.inner continuous_const)))).mul
      (Complex.continuous_exp.comp (continuous_kineticFourierExponent hν s).neg))
      |>.measurable.aestronglyMeasurable)
  have hF_int_t : Integrable (F t) volume := by
    refine (integrable_cexp_neg_kineticFourierExponent hd hα0 hα2 hκ zero_lt_one le_rfl
      hν hdom_ball ht).norm.mono' (hF_meas t) (ae_of_all _ fun w ↦ ?_)
    change ‖Complex.exp (-Complex.I * (⟪w, z - galileanShift t z₀⟫ : ℂ)) *
        Complex.exp (-kineticFourierExponent ν t w)‖ ≤ _
    rw [norm_mul, show -Complex.I * (⟪w, z - galileanShift t z₀⟫ : ℂ) =
      ((-⟪w, z - galileanShift t z₀⟫ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
  have hF'_meas_t : AEStronglyMeasurable (F' t) volume :=
    (((((continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_phasePos.inner continuous_const))).sub
      ((continuous_kineticLevyExponent hν).comp
        ((continuous_phasePos.const_smul t).add continuous_phaseVel))).mul
      (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_id.inner continuous_const))))).mul
      (Complex.continuous_exp.comp (continuous_kineticFourierExponent hν t).neg))
      |>.measurable.aestronglyMeasurable)
  have hdiff : ∀ w : PhaseSpace d, ∀ s ∈ Ioo (t / 2) (2 * t), HasDerivAt (F · w) (F' s w) s := by
    intro w s _
    have hd_osc : HasDerivAt
        (fun r : ℝ ↦ Complex.exp (-Complex.I * (⟪w, z - galileanShift r z₀⟫ : ℂ)))
        ((Complex.I * (⟪phasePos w, phaseVel z₀⟫ : ℂ)) *
          Complex.exp (-Complex.I * (⟪w, z - galileanShift s z₀⟫ : ℂ))) s := by
      have hlin : HasDerivAt (fun r : ℝ ↦ -Complex.I * (⟪w, z - galileanShift r z₀⟫ : ℂ))
          (Complex.I * (⟪phasePos w, phaseVel z₀⟫ : ℂ)) s := by
        have heq : (fun r : ℝ ↦ -Complex.I * (⟪w, z - galileanShift r z₀⟫ : ℂ)) =
            fun r : ℝ ↦ -Complex.I * (⟪w, z - z₀⟫ : ℂ) +
              (r : ℂ) * (Complex.I * (⟪phasePos w, phaseVel z₀⟫ : ℂ)) := by
          ext r
          have hgs : z - galileanShift r z₀ = (z - z₀) - r • phaseVec (phaseVel z₀) 0 := by
            ext <;> simp [galileanShift_def]; abel
          rw [hgs, inner_sub_right, real_inner_smul_right, ← phaseVec_phasePos_phaseVel w,
            inner_phaseVec, inner_zero_right, add_zero, phaseVec_phasePos_phaseVel]
          push_cast; ring
        rw [heq]
        simpa [one_mul] using
          (((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const
            (Complex.I * (⟪phasePos w, phaseVel z₀⟫ : ℂ))).const_add
            (-Complex.I * (⟪w, z - z₀⟫ : ℂ)))
      exact ((Complex.hasDerivAt_exp _).comp s hlin).congr_deriv (mul_comm _ _)
    have hd_phi : HasDerivAt (fun r : ℝ ↦ -kineticFourierExponent ν r w)
        (-kineticLevyExponent ν (s • phasePos w + phaseVel w)) s := by
      have hcont : Continuous (fun u : ℝ ↦
          kineticLevyExponent ν (u • phasePos w + phaseVel w)) :=
        (continuous_kineticLevyExponent hν).comp (by fun_prop)
      exact (hcont.integral_hasStrictDerivAt 0 s).hasDerivAt.neg
    have hd_exp_phi : HasDerivAt (fun r : ℝ ↦ Complex.exp (-kineticFourierExponent ν r w))
        ((-kineticLevyExponent ν (s • phasePos w + phaseVel w)) *
          Complex.exp (-kineticFourierExponent ν s w)) s :=
      ((Complex.hasDerivAt_exp _).comp s hd_phi).congr_deriv (mul_comm _ _)
    exact (hd_osc.mul hd_exp_phi).congr_deriv (by dsimp [F']; ring)
  have hbound : ∀ w : PhaseSpace d, ∀ s ∈ Ioo (t / 2) (2 * t), ‖F' s w‖ ≤ bnd w := by
    intro w s hs
    have hs_pos : 0 < s := lt_trans ht2 hs.1
    change ‖(Complex.I * (⟪phasePos w, phaseVel z₀⟫ : ℂ) -
        kineticLevyExponent ν (s • phasePos w + phaseVel w)) *
      Complex.exp (-Complex.I * (⟪w, z - galileanShift s z₀⟫ : ℂ)) *
      Complex.exp (-kineticFourierExponent ν s w)‖ ≤
      (‖phaseVel z₀‖ * ‖w‖ + M_ν * ((2 * t + 1) ^ 2 * ‖w‖ ^ 2 + 1)) *
        ‖Complex.exp (-kineticFourierExponent ν (t / 2) w)‖
    rw [norm_mul, norm_mul, show -Complex.I * (⟪w, z - galileanShift s z₀⟫ : ℂ) =
      ((-⟪w, z - galileanShift s z₀⟫ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    have hexp_mono : ‖Complex.exp (-kineticFourierExponent ν s w)‖ ≤
        ‖Complex.exp (-kineticFourierExponent ν (t / 2) w)‖ := by
      rw [Complex.norm_exp, Complex.norm_exp, Complex.neg_re, Complex.neg_re]
      exact Real.exp_le_exp.2 (neg_le_neg (re_kineticFourierExponent_mono_time hν hs.1.le w))
    have h1 : ‖Complex.I * (⟪phasePos w, phaseVel z₀⟫ : ℂ) -
        kineticLevyExponent ν (s • phasePos w + phaseVel w)‖ ≤
        ‖phaseVel z₀‖ * ‖w‖ + M_ν * ((2 * t + 1) ^ 2 * ‖w‖ ^ 2 + 1) := by
      have ha : ‖Complex.I * (⟪phasePos w, phaseVel z₀⟫ : ℂ)‖ ≤ ‖phaseVel z₀‖ * ‖w‖ := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
          mul_comm ‖phaseVel z₀‖]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (norm_phasePos_le w) (norm_nonneg _))
      have hζ : ‖s • phasePos w + phaseVel w‖ ^ 2 ≤ (2 * t + 1) ^ 2 * ‖w‖ ^ 2 := by
        have hsn : ‖s • phasePos w + phaseVel w‖ ≤ (2 * t + 1) * ‖w‖ := by
          calc ‖s • phasePos w + phaseVel w‖
              ≤ ‖s • phasePos w‖ + ‖phaseVel w‖ := norm_add_le _ _
            _ = s * ‖phasePos w‖ + ‖phaseVel w‖ := by
                rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos]
            _ ≤ (2 * t) * ‖w‖ + ‖w‖ := add_le_add
                (mul_le_mul hs.2.le (norm_phasePos_le w) (norm_nonneg _) (by positivity))
                (norm_phaseVel_le w)
            _ = (2 * t + 1) * ‖w‖ := by ring
        exact (pow_le_pow_left₀ (norm_nonneg _) hsn 2).trans_eq (mul_pow _ _ 2)
      have hM_nn : 0 ≤ M_ν := by
        dsimp [M_ν]
        exact mul_nonneg zero_le_two
          (integral_nonneg fun x ↦ le_min zero_le_one (sq_nonneg _))
      have hb : ‖kineticLevyExponent ν (s • phasePos w + phaseVel w)‖ ≤
          M_ν * ((2 * t + 1) ^ 2 * ‖w‖ ^ 2 + 1) :=
        (norm_kineticLevyExponent_le hν _).trans
          (mul_le_mul_of_nonneg_left (by linarith) hM_nn)
      exact (norm_sub_le _ _).trans (add_le_add ha hb)
    have hM_nn : 0 ≤ M_ν := by
      dsimp [M_ν]
      exact mul_nonneg zero_le_two (integral_nonneg fun x ↦ le_min zero_le_one (sq_nonneg _))
    exact mul_le_mul h1 hexp_mono (norm_nonneg _) (by positivity)
  obtain ⟨_, hd_int⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds
    (Filter.Eventually.of_forall hF_meas) hF_int_t hF'_meas_t
    (ae_of_all _ hbound) hbnd_int (ae_of_all _ hdiff)
  have hd_re : HasDerivAt (fun s : ℝ ↦ (∫ w : PhaseSpace d, F s w).re)
      (∫ w : PhaseSpace d, F' t w).re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hd_int
  have hfun : (fun s : ℝ ↦ kineticTransitionDensity ν s z₀ z) =
      fun s : ℝ ↦ ((2 * Real.pi) ^ (2 * d))⁻¹ * (∫ w : PhaseSpace d, F s w).re := by
    ext s; rw [kineticTransitionDensity_def, kineticHeatKernel_eq_fourier_integral]
  rw [hfun, kineticOperator_kineticTransitionDensity_eq hd hα0 hα2 hκ ht z₀ z]
  exact hd_re.const_mul (((2 * Real.pi) ^ (2 * d))⁻¹)

/-- **Forward Fokker–Planck PDE (`L270`)**: for every $t > 0$ and $z_0, z \in \mathbb{R}^{2d}$,
$\partial_t p_t^\nu(z_0, z) = \mathscr{K}_\nu^*(p_t^\nu(z_0, \cdot))(z)$. -/
theorem hasDerivAt_kineticTransitionDensity_forward (hd : 1 ≤ d) {α : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ)
    {t : ℝ} (ht : 0 < t) (z₀ z : PhaseSpace d) :
    HasDerivAt (fun s : ℝ ↦ kineticTransitionDensity (stableLikeLevyMeasure α κ) s z₀ z)
      (dualKineticOperator (stableLikeLevyMeasure α κ)
        (kineticTransitionDensity (stableLikeLevyMeasure α κ) t z₀) z) t := by
  let ν := stableLikeLevyMeasure α κ
  have hν := isLevyMeasure_stableLikeLevyMeasure hd hα0 hα2 hκ
  have hdom_ball : (smallJumpMeasure0 α κ).restrict (closedBall (0 : Ed) 1) ≤ ν :=
    Measure.restrict_le_self.trans (by rw [smallJumpMeasure0_def]; exact Measure.restrict_le_self)
  have ht2 : 0 < t / 2 := half_pos ht
  -- Shear change of variables w = (ξ, η̃ - s•ξ) removes t-dependence inside ψ_ν!
  let swapEquiv : PhaseSpace d ≃ₗᵢ[ℝ] PhaseSpace d :=
    { toFun := fun w ↦ phaseVec (phaseVel w) (phasePos w)
      invFun := fun w ↦ phaseVec (phaseVel w) (phasePos w)
      left_inv := fun w ↦ by ext <;> simp
      right_inv := fun w ↦ by ext <;> simp
      map_add' := fun a b ↦ by ext <;> simp
      map_smul' := fun c a ↦ by ext <;> simp
      norm_map' := fun w ↦ by
        change ‖phaseVec (phaseVel w) (phasePos w)‖ = ‖w‖
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_phaseVec_sq, norm_phaseSpace_sq,
          add_comm] }
  let shearEquiv : ℝ → PhaseSpace d ≃ᵐ PhaseSpace d := fun s ↦
    (swapEquiv.toHomeomorph.toMeasurableEquiv.trans (galileanShiftMeasurableEquiv (-s))).trans
      swapEquiv.toHomeomorph.toMeasurableEquiv
  let shearInv : ℝ → PhaseSpace d → PhaseSpace d := fun s w' ↦
    phaseVec (phasePos w') (phaseVel w' - s • phasePos w')
  have hshear_eq : ∀ s : ℝ, shearInv s = ⇑(shearEquiv s) := fun s ↦ by
    funext w'
    change shearInv s w' = swapEquiv (galileanShift (-s) (swapEquiv w'))
    ext <;> simp [shearInv, swapEquiv, galileanShift_def, sub_eq_add_neg]
  have hmp_shear : ∀ s : ℝ, MeasurePreserving (shearInv s) volume volume := fun s ↦ by
    rw [hshear_eq s]
    exact (swapEquiv.measurePreserving.comp (measurePreserving_galileanShift (-s))).comp
      swapEquiv.measurePreserving
  have hsh_emb : ∀ s : ℝ, MeasurableEmbedding (shearInv s) := fun s ↦ by
    rw [hshear_eq s]; exact (shearEquiv s).measurableEmbedding
  let negPosEquiv : PhaseSpace d ≃ₗᵢ[ℝ] PhaseSpace d :=
    { toFun := fun w' ↦ phaseVec (-phasePos w') (phaseVel w')
      invFun := fun w' ↦ phaseVec (-phasePos w') (phaseVel w')
      left_inv := fun w' ↦ by ext <;> simp
      right_inv := fun w' ↦ by ext <;> simp
      map_add' := fun a b ↦ by ext <;> simp; abel
      map_smul' := fun c a ↦ by ext <;> simp [smul_neg]
      norm_map' := fun w' ↦ by
        change ‖phaseVec (-phasePos w') (phaseVel w')‖ = ‖w'‖
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_phaseVec_sq, norm_phaseSpace_sq,
          norm_neg] }
  let G : ℝ → PhaseSpace d → ℂ := fun s w' ↦
    Complex.exp (-Complex.I * (⟪phasePos w', phasePos z - phasePos z₀ - s • phaseVel z⟫ : ℂ) -
        Complex.I * (⟪phaseVel w', phaseVel z - phaseVel z₀⟫ : ℂ)) *
      Complex.exp (-(∫ u in (0 : ℝ)..s, kineticLevyExponent ν (phaseVel w' - u • phasePos w')))
  let G' : ℝ → PhaseSpace d → ℂ := fun s w' ↦
    (Complex.I * (⟪phasePos w', phaseVel z⟫ : ℂ) -
        kineticLevyExponent ν (phaseVel w' - s • phasePos w')) * G s w'
  -- Algebraic identity G s w' = F_orig s (shearInv s w')
  have hG_eq_comp : ∀ s : ℝ, ∀ w' : PhaseSpace d,
      (Complex.exp (-Complex.I * (⟪shearInv s w', z - galileanShift s z₀⟫ : ℂ)) *
        Complex.exp (-kineticFourierExponent ν s (shearInv s w'))) = G s w' := fun s w' ↦ by
    have hin : -Complex.I *
          (⟪phaseVec (phasePos w') (phaseVel w' - s • phasePos w'),
              z - galileanShift s z₀⟫ : ℂ) =
        -Complex.I * (⟪phasePos w', phasePos z - phasePos z₀ - s • phaseVel z⟫ : ℂ) -
          Complex.I * (⟪phaseVel w', phaseVel z - phaseVel z₀⟫ : ℂ) := by
      have hgs : z - galileanShift s z₀ =
          phaseVec (phasePos z - phasePos z₀ - s • phaseVel z₀) (phaseVel z - phaseVel z₀) := by
        ext <;> simp [galileanShift_def]; abel
      rw [hgs, inner_phaseVec]
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
      push_cast; ring
    have hphi : kineticFourierExponent ν s
          (phaseVec (phasePos w') (phaseVel w' - s • phasePos w')) =
        ∫ u in (0 : ℝ)..s, kineticLevyExponent ν (phaseVel w' - u • phasePos w') := by
      rw [kineticFourierExponent_def]
      have hsub := intervalIntegral.integral_comp_sub_left
        (fun u : ℝ ↦ kineticLevyExponent ν (phaseVel w' - u • phasePos w')) s (a := 0) (b := s)
      rw [sub_self, sub_zero] at hsub
      rw [← hsub]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      congr 1
      simp only [phasePos_phaseVec, phaseVel_phaseVec, sub_smul]
      abel
    change Complex.exp (-Complex.I *
          (⟪phaseVec (phasePos w') (phaseVel w' - s • phasePos w'),
              z - galileanShift s z₀⟫ : ℂ)) *
        Complex.exp (-kineticFourierExponent ν s
          (phaseVec (phasePos w') (phaseVel w' - s • phasePos w'))) =
      Complex.exp (-Complex.I * (⟪phasePos w', phasePos z - phasePos z₀ - s • phaseVel z⟫ : ℂ) -
        Complex.I * (⟪phaseVel w', phaseVel z - phaseVel z₀⟫ : ℂ)) *
        Complex.exp (-(∫ u in (0 : ℝ)..s, kineticLevyExponent ν (phaseVel w' - u • phasePos w')))
    rw [hin, hphi]
  -- Dominator using negPosEquiv at s = t / 2
  have hphi_neg : ∀ s : ℝ, ∀ w' : PhaseSpace d,
      (∫ u in (0 : ℝ)..s, kineticLevyExponent ν (phaseVel w' - u • phasePos w')) =
        kineticFourierExponent ν s (negPosEquiv w') := fun s w' ↦ by
    rw [kineticFourierExponent_def]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    congr 1; simp [negPosEquiv, sub_eq_add_neg, smul_neg, add_comm]
  let M_ν : ℝ := 2 * ∫ x : Ed, min 1 (‖x‖ ^ 2) ∂ν
  let bnd : PhaseSpace d → ℝ := fun w' ↦
    (‖phaseVel z‖ * ‖negPosEquiv w'‖ + M_ν * ((2 * t + 1) ^ 2 * ‖negPosEquiv w'‖ ^ 2 + 1)) *
      ‖Complex.exp (-kineticFourierExponent ν (t / 2) (negPosEquiv w'))‖
  have hbnd_int : Integrable bnd volume := by
    have hm0 := integrable_pow_mul_cexp_neg_kineticFourierExponent hd hα0 hα2 hκ
      zero_lt_one le_rfl hν hdom_ball ht2 0
    have hm1 := integrable_pow_mul_cexp_neg_kineticFourierExponent hd hα0 hα2 hκ
      zero_lt_one le_rfl hν hdom_ball ht2 1
    have hm2 := integrable_pow_mul_cexp_neg_kineticFourierExponent hd hα0 hα2 hκ
      zero_lt_one le_rfl hν hdom_ball ht2 2
    have hbase : Integrable (fun w : PhaseSpace d ↦
        (‖phaseVel z‖ * ‖w‖ + M_ν * ((2 * t + 1) ^ 2 * ‖w‖ ^ 2 + 1)) *
          ‖Complex.exp (-kineticFourierExponent ν (t / 2) w)‖) volume := by
      refine (((hm1.const_mul ‖phaseVel z‖).add
        (hm2.const_mul (M_ν * (2 * t + 1) ^ 2))).add (hm0.const_mul M_ν)).congr
        (ae_of_all _ fun w ↦ ?_)
      simp only [Pi.add_apply, pow_zero, pow_one, one_mul, ν]; ring
    exact (negPosEquiv.measurePreserving.integrable_comp_emb
      negPosEquiv.toHomeomorph.measurableEmbedding).2 hbase
  have hs_nhds : Ioo (t / 2) (2 * t) ∈ 𝓝 t :=
    Ioo_mem_nhds (by linarith) (by linarith)
  have hG_meas : ∀ s : ℝ, AEStronglyMeasurable (G s) volume := fun s ↦ by
    have heq : G s = fun w' ↦
        Complex.exp (-Complex.I * (⟪phasePos w', phasePos z - phasePos z₀ - s • phaseVel z⟫ : ℂ) -
          Complex.I * (⟪phaseVel w', phaseVel z - phaseVel z₀⟫ : ℂ)) *
          Complex.exp (-kineticFourierExponent ν s (negPosEquiv w')) := by
      ext w'; dsimp [G]; rw [hphi_neg]
    rw [heq]
    exact (((Complex.continuous_exp.comp
      ((continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_phasePos.inner continuous_const))).sub
        (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_phaseVel.inner continuous_const))))).mul
      (Complex.continuous_exp.comp
        ((continuous_kineticFourierExponent hν s).comp negPosEquiv.continuous).neg))
      |>.measurable.aestronglyMeasurable)
  have hG_int : ∀ {s : ℝ}, 0 < s → Integrable (G s) volume := fun {s} hs ↦ by
    have hbase := integrable_cexp_neg_kineticFourierExponent hd hα0 hα2 hκ zero_lt_one le_rfl
      hν hdom_ball hs
    have hcomp : Integrable (fun w' : PhaseSpace d ↦
        Complex.exp (-kineticFourierExponent ν s (negPosEquiv w'))) volume :=
      (negPosEquiv.measurePreserving.integrable_comp_emb
        negPosEquiv.toHomeomorph.measurableEmbedding).2 hbase
    refine hcomp.norm.mono' (hG_meas s) (ae_of_all _ fun w' ↦ ?_)
    dsimp [G]
    rw [hphi_neg, norm_mul]
    have hosc : ‖Complex.exp
        (-Complex.I * (⟪phasePos w', phasePos z - phasePos z₀ - s • phaseVel z⟫ : ℂ) -
          Complex.I * (⟪phaseVel w', phaseVel z - phaseVel z₀⟫ : ℂ))‖ = 1 := by
      rw [show -Complex.I * (⟪phasePos w', phasePos z - phasePos z₀ - s • phaseVel z⟫ : ℂ) -
          Complex.I * (⟪phaseVel w', phaseVel z - phaseVel z₀⟫ : ℂ) =
        ((-⟪phasePos w', phasePos z - phasePos z₀ - s • phaseVel z⟫ -
          ⟪phaseVel w', phaseVel z - phaseVel z₀⟫ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [hosc, one_mul]
  have hG'_meas_t : AEStronglyMeasurable (G' t) volume :=
    ((((continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_phasePos.inner continuous_const))).sub
      ((continuous_kineticLevyExponent hν).comp
        (continuous_phaseVel.sub (continuous_phasePos.const_smul t))))
        |>.measurable.aestronglyMeasurable)
      |>.mul (hG_meas t))
  have hdiff : ∀ w' : PhaseSpace d, ∀ s ∈ Ioo (t / 2) (2 * t), HasDerivAt (G · w') (G' s w') s := by
    intro w' s _
    have hd_osc : HasDerivAt
        (fun r : ℝ ↦ Complex.exp
          (-Complex.I * (⟪phasePos w', phasePos z - phasePos z₀ - r • phaseVel z⟫ : ℂ) -
            Complex.I * (⟪phaseVel w', phaseVel z - phaseVel z₀⟫ : ℂ)))
        ((Complex.I * (⟪phasePos w', phaseVel z⟫ : ℂ)) *
          Complex.exp
            (-Complex.I * (⟪phasePos w', phasePos z - phasePos z₀ - s • phaseVel z⟫ : ℂ) -
              Complex.I * (⟪phaseVel w', phaseVel z - phaseVel z₀⟫ : ℂ))) s := by
      have hlin : HasDerivAt
          (fun r : ℝ ↦
            -Complex.I * (⟪phasePos w', phasePos z - phasePos z₀ - r • phaseVel z⟫ : ℂ) -
              Complex.I * (⟪phaseVel w', phaseVel z - phaseVel z₀⟫ : ℂ))
          (Complex.I * (⟪phasePos w', phaseVel z⟫ : ℂ)) s := by
        have heq : (fun r : ℝ ↦
            -Complex.I * (⟪phasePos w', phasePos z - phasePos z₀ - r • phaseVel z⟫ : ℂ) -
              Complex.I * (⟪phaseVel w', phaseVel z - phaseVel z₀⟫ : ℂ)) =
            fun r : ℝ ↦
              (-Complex.I * (⟪phasePos w', phasePos z - phasePos z₀⟫ : ℂ) -
                Complex.I * (⟪phaseVel w', phaseVel z - phaseVel z₀⟫ : ℂ)) +
                (r : ℂ) * (Complex.I * (⟪phasePos w', phaseVel z⟫ : ℂ)) := by
          ext r; rw [inner_sub_right, real_inner_smul_right]; push_cast; ring
        rw [heq]
        simpa [one_mul] using
          (((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const
            (Complex.I * (⟪phasePos w', phaseVel z⟫ : ℂ))).const_add
            (-Complex.I * (⟪phasePos w', phasePos z - phasePos z₀⟫ : ℂ) -
              Complex.I * (⟪phaseVel w', phaseVel z - phaseVel z₀⟫ : ℂ)))
      exact ((Complex.hasDerivAt_exp _).comp s hlin).congr_deriv (mul_comm _ _)
    have hd_phi : HasDerivAt
        (fun r : ℝ ↦ -(∫ u in (0 : ℝ)..r, kineticLevyExponent ν (phaseVel w' - u • phasePos w')))
        (-kineticLevyExponent ν (phaseVel w' - s • phasePos w')) s := by
      have hcont : Continuous (fun u : ℝ ↦
          kineticLevyExponent ν (phaseVel w' - u • phasePos w')) :=
        (continuous_kineticLevyExponent hν).comp (by fun_prop)
      exact (hcont.integral_hasStrictDerivAt 0 s).hasDerivAt.neg
    have hd_exp : HasDerivAt
        (fun r : ℝ ↦ Complex.exp
          (-(∫ u in (0 : ℝ)..r, kineticLevyExponent ν (phaseVel w' - u • phasePos w'))))
        ((-kineticLevyExponent ν (phaseVel w' - s • phasePos w')) *
          Complex.exp
            (-(∫ u in (0 : ℝ)..s, kineticLevyExponent ν (phaseVel w' - u • phasePos w')))) s :=
      ((Complex.hasDerivAt_exp _).comp s hd_phi).congr_deriv (mul_comm _ _)
    exact (hd_osc.mul hd_exp).congr_deriv (by dsimp [G', G]; ring)
  have hbound : ∀ w' : PhaseSpace d, ∀ s ∈ Ioo (t / 2) (2 * t), ‖G' s w'‖ ≤ bnd w' := by
    intro w' s hs
    have hs_pos : 0 < s := lt_trans ht2 hs.1
    have hnorm_eq : ‖negPosEquiv w'‖ = ‖w'‖ := negPosEquiv.norm_map w'
    change ‖(Complex.I * (⟪phasePos w', phaseVel z⟫ : ℂ) -
          kineticLevyExponent ν (phaseVel w' - s • phasePos w')) *
        (Complex.exp
            (-Complex.I * (⟪phasePos w', phasePos z - phasePos z₀ - s • phaseVel z⟫ : ℂ) -
              Complex.I * (⟪phaseVel w', phaseVel z - phaseVel z₀⟫ : ℂ)) *
          Complex.exp
            (-(∫ u in (0 : ℝ)..s, kineticLevyExponent ν (phaseVel w' - u • phasePos w'))))‖ ≤
      (‖phaseVel z‖ * ‖negPosEquiv w'‖ + M_ν * ((2 * t + 1) ^ 2 * ‖negPosEquiv w'‖ ^ 2 + 1)) *
        ‖Complex.exp (-kineticFourierExponent ν (t / 2) (negPosEquiv w'))‖
    rw [← mul_assoc, hphi_neg, norm_mul, norm_mul, hnorm_eq]
    have hosc : ‖Complex.exp
        (-Complex.I * (⟪phasePos w', phasePos z - phasePos z₀ - s • phaseVel z⟫ : ℂ) -
          Complex.I * (⟪phaseVel w', phaseVel z - phaseVel z₀⟫ : ℂ))‖ = 1 := by
      rw [show -Complex.I * (⟪phasePos w', phasePos z - phasePos z₀ - s • phaseVel z⟫ : ℂ) -
          Complex.I * (⟪phaseVel w', phaseVel z - phaseVel z₀⟫ : ℂ) =
        ((-⟪phasePos w', phasePos z - phasePos z₀ - s • phaseVel z⟫ -
          ⟪phaseVel w', phaseVel z - phaseVel z₀⟫ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [hosc, mul_one]
    have hexp_mono : ‖Complex.exp (-kineticFourierExponent ν s (negPosEquiv w'))‖ ≤
        ‖Complex.exp (-kineticFourierExponent ν (t / 2) (negPosEquiv w'))‖ := by
      rw [Complex.norm_exp, Complex.norm_exp, Complex.neg_re, Complex.neg_re]
      exact Real.exp_le_exp.2 (neg_le_neg
        (re_kineticFourierExponent_mono_time hν hs.1.le (negPosEquiv w')))
    have hM_nn : 0 ≤ M_ν := by
      dsimp [M_ν]
      exact mul_nonneg zero_le_two (integral_nonneg fun x ↦ le_min zero_le_one (sq_nonneg _))
    have h1 : ‖Complex.I * (⟪phasePos w', phaseVel z⟫ : ℂ) -
        kineticLevyExponent ν (phaseVel w' - s • phasePos w')‖ ≤
        ‖phaseVel z‖ * ‖w'‖ + M_ν * ((2 * t + 1) ^ 2 * ‖w'‖ ^ 2 + 1) := by
      have ha : ‖Complex.I * (⟪phasePos w', phaseVel z⟫ : ℂ)‖ ≤ ‖phaseVel z‖ * ‖w'‖ := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
          mul_comm ‖phaseVel z‖]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (norm_phasePos_le w') (norm_nonneg _))
      have hζ : ‖phaseVel w' - s • phasePos w'‖ ^ 2 ≤ (2 * t + 1) ^ 2 * ‖w'‖ ^ 2 := by
        have hsn : ‖phaseVel w' - s • phasePos w'‖ ≤ (2 * t + 1) * ‖w'‖ := by
          calc ‖phaseVel w' - s • phasePos w'‖
              ≤ ‖phaseVel w'‖ + ‖s • phasePos w'‖ := norm_sub_le _ _
            _ = ‖phaseVel w'‖ + s * ‖phasePos w'‖ := by
                rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos]
            _ ≤ ‖w'‖ + (2 * t) * ‖w'‖ := add_le_add (norm_phaseVel_le w')
                (mul_le_mul hs.2.le (norm_phasePos_le w') (norm_nonneg _) (by positivity))
            _ = (2 * t + 1) * ‖w'‖ := by ring
        exact (pow_le_pow_left₀ (norm_nonneg _) hsn 2).trans_eq (mul_pow _ _ 2)
      have hb : ‖kineticLevyExponent ν (phaseVel w' - s • phasePos w')‖ ≤
          M_ν * ((2 * t + 1) ^ 2 * ‖w'‖ ^ 2 + 1) :=
        (norm_kineticLevyExponent_le hν _).trans
          (mul_le_mul_of_nonneg_left (by linarith) hM_nn)
      exact (norm_sub_le _ _).trans (add_le_add ha hb)
    exact mul_le_mul h1 hexp_mono (norm_nonneg _) (by positivity)
  obtain ⟨hG'_int, hd_int⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds
    (Filter.Eventually.of_forall hG_meas) (hG_int ht) hG'_meas_t
    (ae_of_all _ hbound) hbnd_int (ae_of_all _ hdiff)
  have hd_re : HasDerivAt (fun s : ℝ ↦ (∫ w' : PhaseSpace d, G s w').re)
      (∫ w' : PhaseSpace d, G' t w').re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hd_int
  have hd_scaled := hd_re.const_mul (((2 * Real.pi) ^ (2 * d))⁻¹)
  -- Match values on (t/2, 2t) and match derivative at t via shearInv
  have hev_eq : (fun s : ℝ ↦ ((2 * Real.pi) ^ (2 * d))⁻¹ * (∫ w' : PhaseSpace d, G s w').re) =ᶠ[𝓝 t]
      (fun s : ℝ ↦ kineticTransitionDensity ν s z₀ z) := by
    filter_upwards [hs_nhds] with s _
    rw [kineticTransitionDensity_def, kineticHeatKernel_eq_fourier_integral]
    congr 2
    symm
    rw [← (hmp_shear s).integral_comp (hsh_emb s)]
    exact integral_congr_ae (ae_of_all _ fun w' ↦ hG_eq_comp s w')
  have hderiv_eq : ((2 * Real.pi) ^ (2 * d))⁻¹ * (∫ w' : PhaseSpace d, G' t w').re =
      dualKineticOperator ν (kineticTransitionDensity ν t z₀) z := by
    rw [dualKineticOperator_kineticTransitionDensity_eq hd hα0 hα2 hκ ht z₀ z]
    congr 2
    symm
    rw [← (hmp_shear t).integral_comp (hsh_emb t)]
    refine integral_congr_ae (ae_of_all _ fun w' ↦ ?_)
    dsimp only [G']
    rw [← hG_eq_comp t w']
    simp only [shearInv, phasePos_phaseVec, phaseVel_phaseVec, ν]
    ring
  rw [← hderiv_eq]
  exact hd_scaled.congr_of_eventuallyEq hev_eq.symm

/-- **Origin forward Fokker–Planck PDE**: for every $t > 0$ and $z \in \mathbb{R}^{2d}$,
$\partial_t p_t^\nu(z) = \mathscr{K}_\nu^*(p_t^\nu)(z)$. -/
theorem hasDerivAt_kineticHeatKernel (hd : 1 ≤ d) {α : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ)
    {t : ℝ} (ht : 0 < t) (z : PhaseSpace d) :
    HasDerivAt (fun s : ℝ ↦ kineticHeatKernel (stableLikeLevyMeasure α κ) s z)
      (dualKineticOperator (stableLikeLevyMeasure α κ)
        (kineticHeatKernel (stableLikeLevyMeasure α κ) t) z) t := by
  let ν := stableLikeLevyMeasure α κ
  have h0 := hasDerivAt_kineticTransitionDensity_forward hd hα0 hα2 hκ ht 0 z
  have hfun : (fun s : ℝ ↦ kineticTransitionDensity ν s 0 z) =
      fun s : ℝ ↦ kineticHeatKernel ν s z := by
    ext s; simp [kineticTransitionDensity_def]
  have hfun_t : kineticTransitionDensity ν t 0 =
      kineticHeatKernel ν t := by
    ext y; simp [kineticTransitionDensity_def]
  rwa [hfun, hfun_t] at h0

/-! ### Dirac initial-data weak convergence (`L266`) as $t \to 0^+$ -/

/-- **Weak convergence to $\delta_{z_0}$ as $t \to 0^+$ (`L266`)**: for every starting point
$z_0 \in \mathbb{R}^{2d}$ and every bounded continuous $f : \mathbb{R}^{2d} \to \mathbb{R}$,
$\lim_{t \to 0^+} \int_{\mathbb{R}^{2d}} f(z) \, p_t^\nu(z_0, z)\,\mathrm{d}z = f(z_0)$. -/
theorem tendsto_integral_kineticTransitionDensity_nhdsGT_zero (hd : 1 ≤ d) {α : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ)
    (z₀ : PhaseSpace d) {f : PhaseSpace d → ℝ} (hf_cont : Continuous f)
    (hf_bdd : ∃ B : ℝ, ∀ z : PhaseSpace d, ‖f z‖ ≤ B) :
    Tendsto (fun t : ℝ ↦
      ∫ z : PhaseSpace d, f z * kineticTransitionDensity (stableLikeLevyMeasure α κ) t z₀ z)
      (𝓝[>] 0) (𝓝 (f z₀)) := by
  let ν := stableLikeLevyMeasure α κ
  have hν := isLevyMeasure_stableLikeLevyMeasure hd hα0 hα2 hκ
  have := sigmaFinite_of_isLevyMeasure hν
  obtain ⟨B, hB⟩ := hf_bdd
  let B₀ : ℝ := max B 0
  have hB₀ : ∀ z : PhaseSpace d, ‖f z‖ ≤ B₀ := fun z ↦ (hB z).trans (le_max_left B 0)
  -- Express integral as expectation E[f(Z_t(z₀))] for all t > 0
  have hev_eq : (fun t : ℝ ↦ ∫ ω,
      f (kineticPathFrom z₀ (fun s ↦ velocityLevyPath α κ s ω) t) ∂smallJumpPrmLaw ν) =ᶠ[𝓝[>] 0]
      (fun t : ℝ ↦ ∫ z : PhaseSpace d, f z * kineticTransitionDensity ν t z₀ z) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    refine integral_kineticPathFrom_velocityLevyPath hd hα0 hα2 hκ ht z₀ ?_
    have hk_int : Integrable (fun z ↦ kineticTransitionDensity ν t z₀ z) volume := by
      rw [funext (kineticTransitionDensity_def ν t z₀)]
      exact (integrable_kineticHeatKernel hd hα0 hα2 hκ ht).comp_sub_right (galileanShift t z₀)
    refine (hk_int.const_mul B₀).mono'
      ((hf_cont.mul
        (contDiff_kineticTransitionDensity_right hd hα0 hα2 hκ ht z₀).continuous)
          |>.measurable.aestronglyMeasurable)
      (ae_of_all _ fun z ↦ ?_)
    change ‖f z * kineticTransitionDensity ν t z₀ z‖ ≤ B₀ * kineticTransitionDensity ν t z₀ z
    rw [kineticTransitionDensity_def, norm_mul, Real.norm_of_nonneg
      (kineticHeatKernel_nonneg hd hα0 hα2 hκ ht (z - galileanShift t z₀))]
    exact mul_le_mul_of_nonneg_right (hB₀ z)
      (kineticHeatKernel_nonneg hd hα0 hα2 hκ ht (z - galileanShift t z₀))
  -- Apply dominated convergence on (smallJumpPrmLaw ν) as t → 0⁺
  have htend_exp : Tendsto (fun t : ℝ ↦ ∫ ω,
      f (kineticPathFrom z₀ (fun s ↦ velocityLevyPath α κ s ω) t) ∂smallJumpPrmLaw ν)
      (𝓝[>] 0) (𝓝 (∫ _ω, f z₀ ∂smallJumpPrmLaw ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ B₀) ?_ ?_
      (integrable_const B₀) ?_
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have hm_kin : Measurable fun ω ↦ kineticPath (fun s ↦ velocityLevyPath α κ s ω) t := by
        rw [funext (kineticPath_velocityLevyPath_eq α κ ht.le)]
        exact ((measurable_kineticPath_smallJumpLevyPath _ ht.le).comp measurable_smallJumpProj).add
          ((measurable_kineticPath_prmFiniteJumpPath ht.le).comp measurable_largeJumpProj)
      exact (hf_cont.measurable.comp ((measurable_const.add hm_kin))).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun t ↦ ae_of_all _ fun ω ↦ hB₀ _
    · refine ae_of_all _ fun ω ↦ ?_
      let L : ℝ → Ed := fun s ↦ velocityLevyPath α κ s ω
      have hL0 : L 0 = 0 := by simp [L, velocityLevyPath_def]
      have hcad := isCadlag_velocityLevyPath α κ ω
      have hL_tend : Tendsto L (𝓝[>] 0) (𝓝 0) := by
        have hrc : Tendsto (fun u : ℝ≥0 ↦ L (u : ℝ)) (𝓝[>] 0) (𝓝 0) := by
          have h := (hcad.isRightContinuous 0).tendsto
          rw [NNReal.coe_zero] at h
          change Tendsto (fun u : ℝ≥0 ↦ L (u : ℝ)) (𝓝[>] 0) (𝓝 (L 0)) at h
          rwa [hL0] at h
        have hmap_nn : Tendsto Real.toNNReal (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ≥0)) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
          · simpa [Real.toNNReal_zero] using
              (continuous_real_toNNReal.continuousAt (x := (0 : ℝ))).tendsto.mono_left
                nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
            exact Real.toNNReal_pos.2 ht
        exact (hrc.comp hmap_nn).congr' (by
          filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
          simp [Real.coe_toNNReal t ht.le])
      have hint_tend : Tendsto (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, L s) (𝓝[>] 0) (𝓝 0) := by
        have hball : {s : ℝ | ‖L s‖ < 1} ∈ 𝓝[>] (0 : ℝ) := by
          have := hL_tend (Metric.ball_mem_nhds 0 zero_lt_one)
          filter_upwards [this] with s hs
          simpa using hs
        rw [Metric.mem_nhdsWithin_iff] at hball
        obtain ⟨δ, hδ_pos, hδ⟩ := hball
        refine squeeze_zero_norm' ?_ (by
          simpa using ((continuous_id.continuousAt (x := (0 : ℝ))).tendsto.mono_left
            (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))))
        filter_upwards [Ioo_mem_nhdsGT hδ_pos] with t ht
        refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) fun s hs ↦ ?_).trans ?_
        · rw [Set.uIoc_of_le ht.1.le] at hs
          have hs_mem : s ∈ Metric.ball (0 : ℝ) δ ∩ Ioi 0 := by
            refine ⟨?_, hs.1⟩
            rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs.1]
            exact lt_of_le_of_lt hs.2 ht.2
          exact (hδ hs_mem).le
        · rw [sub_zero, abs_of_pos ht.1, one_mul]; exact le_rfl
      have hgs_tend : Tendsto (fun t : ℝ ↦ galileanShift t z₀) (𝓝[>] 0) (𝓝 z₀) := by
        have hcont_gs : Continuous (fun t : ℝ ↦ galileanShift t z₀) := by
          have heq : (fun t : ℝ ↦ galileanShift t z₀) =
              fun t : ℝ ↦ phaseVec (phasePos z₀ + t • phaseVel z₀) (phaseVel z₀) :=
            funext fun t ↦ galileanShift_def t z₀
          rw [heq]
          exact Continuous.phaseVec
            (continuous_const.add (continuous_id.smul continuous_const)) continuous_const
        simpa [galileanShift_zero] using
          (hcont_gs.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      have hZ_tend : Tendsto (fun t : ℝ ↦ kineticPathFrom z₀ L t) (𝓝[>] 0) (𝓝 z₀) := by
        have hk_tend : Tendsto (fun t : ℝ ↦ kineticPath L t) (𝓝[>] 0) (𝓝 0) := by
          have h0_eq : (0 : PhaseSpace d) = phaseVec 0 0 := by ext <;> simp
          rw [h0_eq]
          exact ((phaseVecCLM d).continuous.tendsto (0, 0)).comp (hint_tend.prodMk_nhds hL_tend)
        simpa [kineticPathFrom_def, add_zero] using hgs_tend.add hk_tend
      exact hf_cont.continuousAt.tendsto.comp hZ_tend
  have hconst_int : ∫ _ω, f z₀ ∂smallJumpPrmLaw ν = f z₀ := by
    rw [integral_const, probReal_univ, one_smul]
  rw [hconst_int] at htend_exp
  exact htend_exp.congr' hev_eq

end KineticHeatKernelPDE

end Papers.arxiv_2410_18614
