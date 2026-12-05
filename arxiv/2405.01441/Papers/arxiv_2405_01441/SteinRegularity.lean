module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas A. Courtade, Max Fathi, "Stability
   of the Poincaré–Korn Inequality", arXiv:2405.01441, https://arxiv.org/abs/2405.01441, DOI:
   https://doi.org/10.1007/s00205-025-02127-7. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_01441.BarbourRegularity

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Centered Potential Bridge, Stein's Poisson PDE, and Uncentered Divergence

Potential-gradient bridge, Stein's Poisson PDE for Barbour's solution, and uncentered integral
divergence witnesses (`main.tex` lines 474--499, Lemma 3) for Thomas A. Courtade and Max Fathi,
*Stability of the Poincaré--Korn inequality* (`arXiv:2405.01441v1`), proved under standard Lean
axioms.

## Main declarations

- `traceCLM`, `traceCLM_apply`: continuous linear trace on $E \to_L[\mathbb{R}] E$.
- `integrable_stdGaussian_of_hessian_le`, `continuous_ouSemigroup_time`,
  `integrableOn_ouSemigroup_sub_integral`: Gaussian and improper time-integrability of
  $P_t f(x) - \int_E f\,d\gamma$.
- `differentiable_barbourPotential`, `gradient_barbourPotential`,
  `gradient_integral_ouSemigroup_of_integral_zero`: gradient identity $\nabla \Psi_f = \varphi_f$.
- `barbourSol_stein_pde`: $C^2$ regularity, Jacobian symmetry, and Stein's Poisson PDE.
- `not_integrableOn_ouSemigroup_const_one`,
  `exists_affine_integrable_not_integrableOn_ouSemigroup`: uncentered integral divergence
  counterexamples (`main.tex` line 477).
-/

public section

noncomputable section

namespace Papers.arxiv_2405_01441

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal RealInnerProductSpace

section BarbourPDE

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
/-- Continuous linear trace functional $\mathrm{Tr} : (E \to_L[\mathbb{R}] E) \to_L[\mathbb{R}]
\mathbb{R}$ evaluated in the standard orthonormal basis. -/
def traceCLM : (E →L[ℝ] E) →L[ℝ] ℝ :=
  ∑ i : Fin (Module.finrank ℝ E),
    (innerSL ℝ (stdOrthonormalBasis ℝ E i)).comp
      (ContinuousLinearMap.apply ℝ E (stdOrthonormalBasis ℝ E i))

omit [MeasurableSpace E] [BorelSpace E] in
/-- Definitional identification `traceCLM L = LinearMap.trace ℝ E L.toLinearMap`. -/
theorem traceCLM_apply (L : E →L[ℝ] E) :
    traceCLM L = LinearMap.trace ℝ E L.toLinearMap := by
  dsimp [traceCLM]
  simp only [sum_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    innerSL_apply_apply]
  simpa using (LinearMap.trace_adjoint_comp_eq_sum_inner LinearMap.id L.toLinearMap
    (stdOrthonormalBasis ℝ E)).symm

private lemma integrable_norm1_stdGaussian : Integrable (fun z : E ↦ ‖z‖) (stdGaussian E) := by
  simpa using integrable_norm_pow_stdGaussian (E := E) 1

private lemma integrable_quad_add_norm (a b c R : ℝ) :
    Integrable (fun z : E ↦ a + b * (R + ‖z‖) + c * (R + ‖z‖) ^ 2) (stdGaussian E) :=
  (((integrable_const a).add ((integrable_const_add_norm_pow_stdGaussian 1 R).const_mul b)).add
    ((integrable_const_add_norm_pow_stdGaussian 2 R).const_mul c)).congr
    (ae_of_all _ fun z ↦ by dsimp; ring)

/-- Any $f \in C^2(E, \mathbb{R})$ with uniformly bounded Hilbert--Schmidt Hessian is
`stdGaussian E`-integrable. -/
theorem integrable_stdGaussian_of_hessian_le {f : E → ℝ} {M : ℝ} (hf : ContDiff ℝ 2 f)
    (hH : ∀ y, TauCeti.PDE.eucHsSq (fderiv ℝ (gradient f) y) ≤ M) :
    Integrable f (stdGaussian E) := by
  have hquad := abs_le_quadratic_of_eucHsSq_le hf hH
  have h2 := integrable_norm_pow_stdGaussian (E := E) 2
  refine (((integrable_const |f 0|).add (integrable_norm1_stdGaussian.const_mul
    ‖gradient f 0‖)).add (h2.const_mul ((1 / 2) * (Real.sqrt M + 1)))).mono'
    hf.continuous.aestronglyMeasurable (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs]; exact hquad z)

private lemma integrable_ou_slice_f {f : E → ℝ} {M : ℝ} (hf : ContDiff ℝ 2 f)
    (hH : ∀ y, TauCeti.PDE.eucHsSq (fderiv ℝ (gradient f) y) ≤ M) {t : ℝ} (ht : 0 ≤ t)
    (x : E) :
    Integrable (fun z ↦ f (Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • z))
      (stdGaussian E) := by
  have hquad := abs_le_quadratic_of_eucHsSq_le hf hH
  refine (integrable_quad_add_norm |f 0| ‖gradient f 0‖ ((1 / 2) * (Real.sqrt M + 1)) ‖x‖).mono'
    (hf.continuous.comp (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs]
  have hny := ou_arg_norm_le ht x z
  exact (hquad _).trans (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hny (norm_nonneg _)))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hny 2) (by positivity)))

/-- Time continuity of $t \mapsto P_t f(x)$ for $f \in C^2(E, \mathbb{R})$ with bounded Hessian. -/
theorem continuous_ouSemigroup_time {f : E → ℝ} {M : ℝ} (hf : ContDiff ℝ 2 f)
    (hH : ∀ y, TauCeti.PDE.eucHsSq (fderiv ℝ (gradient f) y) ≤ M) (x : E) :
    Continuous fun t : ℝ ↦ ouSemigroup t f x := by
  have hquad := abs_le_quadratic_of_eucHsSq_le hf hH
  rw [continuous_iff_continuousAt]
  intro t₀
  simp_rw [ouSemigroup_def]
  let R : ℝ := Real.exp (|t₀| + 1) * ‖x‖
  let dom : E → ℝ := fun z ↦
    |f 0| + ‖gradient f 0‖ * (R + ‖z‖) + (1 / 2) * (Real.sqrt M + 1) * (R + ‖z‖) ^ 2
  refine tendsto_integral_filter_of_dominated_convergence dom
    (Eventually.of_forall fun t ↦ (hf.continuous.comp (by fun_prop)).aestronglyMeasurable)
    ?_ (integrable_quad_add_norm |f 0| ‖gradient f 0‖ ((1 / 2) * (Real.sqrt M + 1)) R)
    (ae_of_all _ fun z ↦ (hf.continuous.comp (by fun_prop : Continuous fun t : ℝ ↦
      Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • z)).continuousAt)
  filter_upwards [Metric.ball_mem_nhds t₀ zero_lt_one] with t ht
  refine ae_of_all _ fun z ↦ ?_
  rw [Real.norm_eq_abs]
  have hlt : |t - t₀| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using ht
  have hexp : Real.exp (-t) ≤ Real.exp (|t₀| + 1) :=
    Real.exp_le_exp.mpr (by linarith [neg_abs_le t₀, abs_sub_comm t t₀, abs_le.mp hlt.le])
  have hny : ‖Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • z‖ ≤ R + ‖z‖ := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_right hexp (norm_nonneg x)
    · rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      simpa using mul_le_mul_of_nonneg_right (ouSigma_le_one t) (norm_nonneg z)
  exact (hquad _).trans (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hny (norm_nonneg _)))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hny 2) (by positivity)))

/-- **Time-integrability of the centered Ornstein--Uhlenbeck semigroup**
$t \mapsto P_t f(x) - \int_E f \, d\gamma$ on $(0, \infty)$ for $f \in C^2(E, \mathbb{R})$ with
bounded Hessian. -/
theorem integrableOn_ouSemigroup_sub_integral {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hH : ∃ M, ∀ y, TauCeti.PDE.eucHsSq (fderiv ℝ (gradient f) y) ≤ M) (x : E) :
    IntegrableOn (fun t ↦ ouSemigroup t f x - ∫ z, f z ∂stdGaussian E) (Ioi 0) volume := by
  obtain ⟨M, hM⟩ := hH
  have hgnorm := norm_gradient_le_of_eucHsSq_le hf hM
  have hdf : Differentiable ℝ f := hf.differentiable (by decide)
  have hf_int : Integrable f (stdGaussian E) := integrable_stdGaussian_of_hessian_le hf hM
  let q (z : E) : ℝ := (‖gradient f 0‖ + Real.sqrt M * (‖x‖ + 2 * ‖z‖)) * (‖x‖ + ‖z‖)
  have hq_int : Integrable q (stdGaussian E) := by
    have h2 := integrable_norm_pow_stdGaussian (E := E) 2
    refine (((integrable_const (‖gradient f 0‖ * ‖x‖ + Real.sqrt M * ‖x‖ ^ 2)).add
      (integrable_norm1_stdGaussian.const_mul (‖gradient f 0‖ + 3 * Real.sqrt M * ‖x‖))).add
      (h2.const_mul (2 * Real.sqrt M))).congr (ae_of_all _ fun z ↦ ?_)
    dsimp [q]; ring
  let K : ℝ := ∫ z, q z ∂stdGaussian E
  refine ((integrableOn_exp_neg_c_Ioi zero_lt_one).const_mul K).mono'
    (((continuous_ouSemigroup_time hf hM x).sub continuous_const).aestronglyMeasurable) ?_
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
  have ht0 : 0 < t := ht
  let α := Real.exp (-t)
  let σ := Real.sqrt (1 - Real.exp (-2 * t))
  have h1_sub_σ : 1 - σ ≤ Real.exp (-t) := by
    have hnn : 0 ≤ 1 - Real.exp (-2 * t) := by
      linarith [(Real.exp_lt_one_iff.mpr (by linarith : -2 * t < 0)).le]
    have hsq : σ ^ 2 = 1 - Real.exp (-2 * t) := Real.sq_sqrt hnn
    have h1σ : 0 ≤ 1 - σ := sub_nonneg.mpr (ouSigma_le_one t)
    have hle1 : 1 - σ ≤ 1 - σ ^ 2 := by
      nlinarith [mul_nonneg h1σ (Real.sqrt_nonneg (1 - Real.exp (-2 * t)))]
    have hle2 : Real.exp (-2 * t) ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by linarith)
    linarith
  have hpt (z : E) : |f (α • x + σ • z) - f z| ≤ Real.exp (-t) * q z := by
    let u := α • x + σ • z
    have hu_bd : ‖u‖ ≤ ‖x‖ + ‖z‖ := ou_arg_norm_le ht0.le x z
    have hmvt : ‖f u - f z‖ ≤ (‖gradient f 0‖ + Real.sqrt M * (‖x‖ + 2 * ‖z‖)) * ‖u - z‖ := by
      refine (convex_closedBall (0 : E) (‖x‖ + 2 * ‖z‖)).norm_image_sub_le_of_norm_fderiv_le
        (fun w _ ↦ hdf w) (fun w hw ↦ ?_)
        (by simp only [Metric.mem_closedBall, dist_zero_right]; linarith [hu_bd, norm_nonneg x,
          norm_nonneg z])
        (by simp only [Metric.mem_closedBall, dist_zero_right]; linarith [norm_nonneg x,
          norm_nonneg z])
      have hw_le : ‖w‖ ≤ ‖x‖ + 2 * ‖z‖ := by simpa [Metric.mem_closedBall] using hw
      rw [show ‖fderiv ℝ f w‖ = ‖gradient f w‖ by simp [gradient]]
      exact (hgnorm w).trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hw_le (Real.sqrt_nonneg M)))
    have hdiff_u : ‖u - z‖ ≤ Real.exp (-t) * (‖x‖ + ‖z‖) := by
      rw [show u - z = α • x - (1 - σ) • z by dsimp [u]; module]
      calc ‖α • x - (1 - σ) • z‖ ≤ ‖α • x‖ + ‖(1 - σ) • z‖ := norm_sub_le _ _
        _ = Real.exp (-t) * ‖x‖ + (1 - σ) * ‖z‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
              Real.norm_of_nonneg (sub_nonneg.mpr (ouSigma_le_one t))]
        _ ≤ Real.exp (-t) * ‖x‖ + Real.exp (-t) * ‖z‖ :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_right h1_sub_σ (norm_nonneg z))
        _ = Real.exp (-t) * (‖x‖ + ‖z‖) := by ring
    rw [Real.norm_eq_abs] at hmvt
    have hfin : |f u - f z| ≤
        (‖gradient f 0‖ + Real.sqrt M * (‖x‖ + 2 * ‖z‖)) * (Real.exp (-t) * (‖x‖ + ‖z‖)) :=
      hmvt.trans (mul_le_mul_of_nonneg_left hdiff_u (by positivity))
    exact hfin.trans_eq (by dsimp [q]; ring)
  have hsub_eq : ouSemigroup t f x - ∫ z, f z ∂stdGaussian E =
      ∫ z, (f (α • x + σ • z) - f z) ∂stdGaussian E := by
    rw [ouSemigroup_def, ← integral_sub (integrable_ou_slice_f hf hM ht0.le x) hf_int]
  rw [Real.norm_eq_abs, hsub_eq, show -(1 * t) = -t by ring, mul_comm K]
  calc |∫ z, (f (α • x + σ • z) - f z) ∂stdGaussian E|
      ≤ ∫ z, |f (α • x + σ • z) - f z| ∂stdGaussian E := abs_integral_le_integral_abs
    _ ≤ ∫ z, Real.exp (-t) * q z ∂stdGaussian E :=
        integral_mono ((hq_int.const_mul (Real.exp (-t))).mono'
          (((hf.continuous.comp (by fun_prop)).sub hf.continuous).abs.aestronglyMeasurable)
          (ae_of_all _ fun z ↦ by rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hpt z))
          (hq_int.const_mul (Real.exp (-t))) hpt
    _ = Real.exp (-t) * K := integral_const_mul _ _

/-- **Differentiability and gradient bridge for `barbourPotential`** (`main.tex` line 477): for
$f \in C^2(E, \mathbb{R})$ with bounded Hessian,
`barbourPotential f` is Fréchet differentiable everywhere and
$\nabla(\mathrm{barbourPotential}\;f)(x) = \varphi_f(x)$. -/
theorem differentiable_barbourPotential {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hH : ∃ M, ∀ y, TauCeti.PDE.eucHsSq (fderiv ℝ (gradient f) y) ≤ M) :
    Differentiable ℝ (barbourPotential f) ∧
      ∀ x, gradient (barbourPotential f) x = barbourSol f x := by
  obtain ⟨M, hM⟩ := hH
  have hgnorm := norm_gradient_le_of_eucHsSq_le hf hM
  have hfderiv_poly : ∀ y, ‖fderiv ℝ f y‖ ≤ (‖gradient f 0‖ + Real.sqrt M) * (1 + ‖y‖) ^ 1 := by
    intro y
    rw [show ‖fderiv ℝ f y‖ = ‖gradient f y‖ by simp [gradient], pow_one]
    nlinarith [hgnorm y, norm_nonneg (gradient f 0), Real.sqrt_nonneg M, norm_nonneg y]
  let F (x : E) (t : ℝ) : ℝ := ouSemigroup t f x - ∫ z, f z ∂stdGaussian E
  let F' (x : E) (t : ℝ) : StrongDual ℝ E :=
    Real.exp (-t) •
      ∫ z, fderiv ℝ f (Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • z) ∂stdGaussian E
  have hint_F' (x : E) : IntegrableOn (F' x) (Ioi 0) volume := by
    simpa [F'] using integrableOn_barbourGen_of_poly zero_lt_one
      (hf.continuous_fderiv (by decide)) (by positivity) hfderiv_poly x
  have hbp_eq : barbourPotential f = fun x ↦ ∫ t in Ioi (0 : ℝ), F x t :=
    funext fun x ↦ barbourPotential_def f x
  have hfd_all (x₀ : E) :
      HasFDerivAt (barbourPotential f) (∫ t in Ioi (0 : ℝ), F' x₀ t) x₀ := by
    rw [hbp_eq]
    let K : ℝ := (‖gradient f 0‖ + Real.sqrt M) *
      ∫ z : E, (1 + (‖x₀‖ + 1) + ‖z‖) ^ 1 ∂stdGaussian E
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := F) (F' := F')
      (s := Metric.ball x₀ 1) (Metric.ball_mem_nhds x₀ zero_lt_one)
      (Eventually.of_forall fun x ↦
        (integrableOn_ouSemigroup_sub_integral hf ⟨M, hM⟩ x).aestronglyMeasurable)
      (integrableOn_ouSemigroup_sub_integral hf ⟨M, hM⟩ x₀)
      (hint_F' x₀).aestronglyMeasurable
      ?_
      (MeasureTheory.IntegrableOn.congr_fun (g := fun t : ℝ ↦ K * Real.exp (-t))
        ((integrableOn_exp_neg_c_Ioi zero_lt_one).const_mul K)
        (fun t _ ↦ by simp) measurableSet_Ioi)
      ?_
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht x hx
      have hx_le : ‖x‖ ≤ ‖x₀‖ + 1 := by
        have hd : ‖x - x₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
        linarith [norm_le_norm_sub_add x x₀]
      dsimp [F']
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm K]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      refine ((integrable_gaussian_poly_slice (hf.continuous_fderiv (by decide))
        (by positivity) hfderiv_poly (le_of_lt ht) x).2).trans ?_
      refine mul_le_mul_of_nonneg_left (integral_mono
        (integrable_const_add_norm_pow_stdGaussian 1 (1 + ‖x‖))
        (integrable_const_add_norm_pow_stdGaussian 1 (1 + (‖x₀‖ + 1))) fun z ↦ ?_) (by positivity)
      exact pow_le_pow_left₀ (by positivity) (by linarith) 1
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t _ x _
      exact (hasFDerivAt_ouSemigroup t hf hM x).1.sub_const _
  refine ⟨fun x ↦ (hfd_all x).differentiableAt, fun x ↦ ?_⟩
  let toVec : StrongDual ℝ E →L[ℝ] E :=
    (InnerProductSpace.toDual ℝ E).symm.toLinearIsometry.toContinuousLinearMap
  rw [gradient, (hfd_all x).fderiv]
  change toVec (∫ t in Ioi (0 : ℝ), F' x t) = barbourSol f x
  rw [← toVec.integral_comp_comm (hint_F' x), barbourSol_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  dsimp [F']
  rw [map_smul]
  congr 1
  have hint_z := (integrable_gaussian_poly_slice (hf.continuous_fderiv (by decide))
    (by positivity) hfderiv_poly (le_of_lt ht) x).1
  exact (toVec.integral_comp_comm hint_z).symm

/-- Explicit gradient identity `gradient (barbourPotential f) x = barbourSol f x`. -/
theorem gradient_barbourPotential {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hH : ∃ M, ∀ y, TauCeti.PDE.eucHsSq (fderiv ℝ (gradient f) y) ≤ M) (x : E) :
    gradient (barbourPotential f) x = barbourSol f x :=
  (differentiable_barbourPotential hf hH).2 x

/-- When $\int_E f \, d\gamma = 0$, the literal uncentered Barbour formula
$\nabla \int_0^\infty P_t f(x) \, dt = \varphi_f(x)$ holds on the nose. -/
theorem gradient_integral_ouSemigroup_of_integral_zero {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hH : ∃ M, ∀ y, TauCeti.PDE.eucHsSq (fderiv ℝ (gradient f) y) ≤ M)
    (hmean : ∫ z, f z ∂stdGaussian E = 0) (x : E) :
    gradient (fun y ↦ ∫ t in Set.Ioi (0 : ℝ), ouSemigroup t f y) x = barbourSol f x := by
  have heq : (fun y ↦ ∫ t in Set.Ioi (0 : ℝ), ouSemigroup t f y) = barbourPotential f := by
    ext y; simp [barbourPotential_def, hmean]
  rw [heq]
  exact gradient_barbourPotential hf hH x

/-- **Stein's Poisson PDE and Jacobian representation for Barbour's solution**
(`main.tex` lines 481, 498): for $f \in C^2(E, \mathbb{R})$ with bounded
Hessian, $\varphi_f \in C^2(E, E)$, $\nabla \varphi_f(x) = \int_0^\infty e^{-2t} P_t(\nabla^2 f)(x)
\, dt$ is self-adjoint, and $f(x) - \int_E f \, d\gamma = \langle x, \varphi_f(x) \rangle -
\mathrm{Tr}(\nabla \varphi_f(x))$. -/
theorem barbourSol_stein_pde {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hH : ∃ M, ∀ y, TauCeti.PDE.eucHsSq (fderiv ℝ (gradient f) y) ≤ M) :
    ContDiff ℝ 2 (barbourSol f) ∧
      (∀ x, ContinuousLinearMap.adjoint (fderiv ℝ (barbourSol f) x) =
        fderiv ℝ (barbourSol f) x) ∧
      (∀ x, fderiv ℝ (barbourSol f) x =
        ∫ t in Set.Ioi (0 : ℝ),
          Real.exp (-2 * t) •
            ∫ z, fderiv ℝ (gradient f)
              (Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • z) ∂stdGaussian E) ∧
      (∀ x, f x - ∫ z, f z ∂stdGaussian E =
        ⟪x, barbourSol f x⟫_ℝ -
          LinearMap.trace ℝ E (fderiv ℝ (barbourSol f) x).toLinearMap) := by
  obtain ⟨M, hM⟩ := hH
  have hM0 : 0 ≤ M := (TauCeti.PDE.eucHsSq_nonneg _).trans (hM 0)
  have hcd2 : ContDiff ℝ 2 (barbourSol f) := by
    refine contDiff_barbourSol (by decide) hf ⟨Real.sqrt M, fun y ↦ ?_⟩
    rw [multilinearHsNorm_def, multilinearHsSq_iteratedFDeriv_two_scalar hf y]
    exact Real.sqrt_le_sqrt (hM y)
  have hgrad_cd1 : ContDiff ℝ 1 (gradient f) :=
    (((InnerProductSpace.toDual ℝ E).symm.toLinearIsometry.toContinuousLinearMap).contDiff.comp
      (hf.fderiv_right (m := 1) (by decide)))
  have hdG_poly : ∀ y, ‖fderiv ℝ (gradient f) y‖ ≤ Real.sqrt M * (1 + ‖y‖) ^ 0 := fun y ↦ by
    simpa using norm_fderiv_gradient_le_of_eucHsSq_le hM y
  let J (x : E) : E →L[ℝ] E := ∫ t in Ioi (0 : ℝ), Real.exp (-2 * t) •
    ∫ z, fderiv ℝ (gradient f) (Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • z)
      ∂stdGaussian E
  have hfderiv_eq (x : E) : fderiv ℝ (barbourSol f) x = J x := by
    have hfd := (hasFDerivAt_barbourGen_direct zero_lt_one hgrad_cd1 (Real.sqrt_nonneg M)
      hdG_poly x).fderiv
    rw [barbourSol_eq_barbourGen, hfd, barbourGen_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    congr 2; ring
  have hsymm_hess (y u v : E) :
      ⟪fderiv ℝ (gradient f) y u, v⟫_ℝ = ⟪u, fderiv ℝ (gradient f) y v⟫_ℝ := by
    have hsymm : IsSymmSndFDerivAt ℝ f y := (hf.contDiffAt (x := y)).isSymmSndFDerivAt (by simp)
    have hcomp (w₁ w₂ : E) :
        ⟪fderiv ℝ (gradient f) y w₁, w₂⟫_ℝ = fderiv ℝ (fderiv ℝ f) y w₁ w₂ := by
      have h1 : HasFDerivAt (fun y' ↦ ⟪gradient f y', w₂⟫_ℝ)
          ((innerSL ℝ w₂).comp (fderiv ℝ (gradient f) y)) y :=
        ((innerSL ℝ w₂).hasFDerivAt.comp y (hgrad_cd1.differentiable one_ne_zero
          y).hasFDerivAt).congr_of_eventuallyEq
          (Eventually.of_forall fun y' ↦ real_inner_comm w₂ (gradient f y'))
      have h2 : (fun y' ↦ ⟪gradient f y', w₂⟫_ℝ) = fun y' ↦ fderiv ℝ f y' w₂ := by
        ext y'; simp [gradient]
      have h3 : HasFDerivAt (fun y' ↦ fderiv ℝ f y' w₂)
          ((ContinuousLinearMap.apply ℝ ℝ w₂).comp (fderiv ℝ (fderiv ℝ f) y)) y :=
        (ContinuousLinearMap.apply ℝ ℝ w₂).hasFDerivAt.comp y
          ((hf.fderiv_right (m := 1) (by decide)).differentiable one_ne_zero y).hasFDerivAt
      have heq := congrArg (fun L : E →L[ℝ] ℝ ↦ L w₁) ((h2 ▸ h1).unique h3)
      simpa [ContinuousLinearMap.comp_apply, real_inner_comm] using heq
    rw [hcomp u v, hsymm.eq u v, ← hcomp v u, real_inner_comm]
  have hadj (x : E) :
      ContinuousLinearMap.adjoint (fderiv ℝ (barbourSol f) x) = fderiv ℝ (barbourSol f) x := by
    let arg_x (t : ℝ) (z : E) : E := Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • z
    let biInner (u v : E) : (E →L[ℝ] E) →L[ℝ] ℝ :=
      (innerSL ℝ v).comp (ContinuousLinearMap.apply ℝ E u)
    have hint_t' : IntegrableOn (fun t : ℝ ↦ Real.exp (-2 * t) •
        ∫ z, fderiv ℝ (gradient f) (arg_x t z) ∂stdGaussian E) (Ioi 0) volume :=
      (integrableOn_barbourGen_of_poly (by norm_num : (0 : ℝ) < 2)
        (hgrad_cd1.continuous_fderiv one_ne_zero) (Real.sqrt_nonneg M) hdG_poly x).congr_fun
        (fun t _ ↦ by dsimp [arg_x]; congr 2; ring) measurableSet_Ioi
    ext u
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left, hfderiv_eq x]
    have heval (w₁ w₂ : E) : ⟪J x w₁, w₂⟫_ℝ = ∫ t in Ioi (0 : ℝ), Real.exp (-2 * t) *
        ∫ z, ⟪fderiv ℝ (gradient f) (arg_x t z) w₁, w₂⟫_ℝ ∂stdGaussian E := by
      have hc1 := ((biInner w₁ w₂).integral_comp_comm hint_t').symm
      have hlhs : ⟪J x w₁, w₂⟫_ℝ = biInner w₁ w₂ (J x) := by simp [biInner, real_inner_comm]
      rw [hlhs, hc1]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      rw [map_smul, smul_eq_mul]
      congr 1
      have hint_z := (integrable_gaussian_poly_slice (hgrad_cd1.continuous_fderiv one_ne_zero)
        (Real.sqrt_nonneg M) hdG_poly (le_of_lt ht) x).1
      exact ((biInner w₁ w₂).integral_comp_comm hint_z).symm.trans
        (integral_congr_ae (ae_of_all _ fun z ↦ by simp [biInner, real_inner_comm, arg_x]))
    rw [real_inner_comm, heval v u, heval u v]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ congrArg _
      (integral_congr_ae (ae_of_all _ fun z ↦ (hsymm_hess _ v u).trans (real_inner_comm _ _)))
  refine ⟨hcd2, hadj, hfderiv_eq, fun x ↦ ?_⟩
  have hgnorm := norm_gradient_le_of_eucHsSq_le hf hM
  have hquad := abs_le_quadratic_of_eucHsSq_le hf hM
  have hdf : Differentiable ℝ f := hf.differentiable (by decide)
  let σt (t : ℝ) : ℝ := Real.sqrt (1 - Real.exp (-2 * t))
  let arg (t : ℝ) (z : E) : E := Real.exp (-t) • x + σt t • z
  let g (t : ℝ) : ℝ := ouSemigroup t f x
  let g' (t : ℝ) : ℝ :=
    -⟪x, Real.exp (-t) • ∫ z, gradient f (arg t z) ∂stdGaussian E⟫_ℝ +
      traceCLM (Real.exp (-2 * t) • ∫ z, fderiv ℝ (gradient f) (arg t z) ∂stdGaussian E)
  have hg_cont0 : ContinuousWithinAt g (Ici 0) 0 :=
    (continuous_ouSemigroup_time hf hM x).continuousWithinAt
  have hg_top : Tendsto g atTop (𝓝 (∫ z, f z ∂stdGaussian E)) := by
    dsimp only [g]; simp_rw [ouSemigroup_def]
    let dom : E → ℝ := fun z ↦
      |f 0| + ‖gradient f 0‖ * (‖x‖ + ‖z‖) + (1 / 2) * (Real.sqrt M + 1) * (‖x‖ + ‖z‖) ^ 2
    refine tendsto_integral_filter_of_dominated_convergence dom
      (Eventually.of_forall fun t ↦ (hf.continuous.comp (by fun_prop)).aestronglyMeasurable)
      ?_ (integrable_quad_add_norm |f 0| ‖gradient f 0‖ ((1 / 2) * (Real.sqrt M + 1)) ‖x‖)
      (ae_of_all _ fun z ↦ ?_)
    · filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht
      refine ae_of_all _ fun z ↦ ?_
      rw [Real.norm_eq_abs]
      have hny := ou_arg_norm_le ht x z
      exact (hquad _).trans (add_le_add (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hny (norm_nonneg _)))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hny 2) (by positivity)))
    · have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
      have harg : Tendsto (fun t : ℝ ↦ arg t z) atTop (𝓝 z) := by
        simpa [arg, σt] using (hexp0.smul_const x).add (tendsto_ouSigma_atTop.smul_const z)
      exact hf.continuous.continuousAt.tendsto.comp harg
  have hderiv_g : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt g (g' t) t := by
    intro t₀ ht₀
    have ht₀_pos : 0 < t₀ := ht₀
    let δ : ℝ := t₀ / 2
    have hδ_pos : 0 < δ := half_pos ht₀_pos
    let σ_min : ℝ := σt δ
    have hσ_min_pos : 0 < σ_min := Real.sqrt_pos.mpr (by
      linarith [Real.exp_lt_one_iff.mpr (by linarith : -2 * δ < 0)])
    let Ft (t : ℝ) (z : E) : ℝ := f (arg t z)
    let Ft' (t : ℝ) (z : E) : ℝ :=
      ⟪gradient f (arg t z), -(Real.exp (-t) • x) + (Real.exp (-2 * t) / σt t) • z⟫_ℝ
    let bnd : E → ℝ := fun z ↦
      (‖gradient f 0‖ + Real.sqrt M * (‖x‖ + ‖z‖)) * (‖x‖ + σ_min⁻¹ * ‖z‖)
    have hbnd_int : Integrable bnd (stdGaussian E) := by
      have h2 := integrable_norm_pow_stdGaussian (E := E) 2
      refine (((integrable_const ((‖gradient f 0‖ + Real.sqrt M * ‖x‖) * ‖x‖)).add
        (integrable_norm1_stdGaussian.const_mul ((‖gradient f 0‖ + Real.sqrt M * ‖x‖) * σ_min⁻¹ +
          Real.sqrt M * ‖x‖))).add
        (h2.const_mul (Real.sqrt M * σ_min⁻¹))).congr (ae_of_all _ fun z ↦ by dsimp [bnd]; ring)
    have hp := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := Ft) (F' := Ft')
      (s := Metric.ball t₀ δ) (Metric.ball_mem_nhds t₀ hδ_pos)
      (Eventually.of_forall fun t ↦ (hf.continuous.comp (by fun_prop)).aestronglyMeasurable)
      (integrable_ou_slice_f hf hM ht₀_pos.le x)
      (((hgrad_cd1.continuous.comp (by fun_prop)).inner (by fun_prop)).aestronglyMeasurable)
      (ae_of_all _ fun z t ht ↦ ?_) hbnd_int (ae_of_all _ fun z t ht ↦ ?_)).2
    · have hp' : HasDerivAt g (∫ z, Ft' t₀ z ∂stdGaussian E) t₀ := by
        dsimp only [g]; simp_rw [ouSemigroup_def]; exact hp
      refine hp'.congr_deriv ?_
      let α := Real.exp (-t₀); let σ := σt t₀
      have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (by
        linarith [Real.exp_lt_one_iff.mpr (by linarith : -2 * t₀ < 0)])
      let V (z : E) : E := gradient f (arg t₀ z)
      have hV_diff : Differentiable ℝ V := (hgrad_cd1.differentiable one_ne_zero).comp (by fun_prop)
      have hV_lin (z : E) : ‖V z‖ ≤ (‖gradient f 0‖ + Real.sqrt M * ‖x‖) + Real.sqrt M * ‖z‖ := by
        have h := (hgnorm (arg t₀ z)).trans (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (ou_arg_norm_le ht₀_pos.le x z) (Real.sqrt_nonneg M)))
        linarith
      have hfderiv_V (z : E) : fderiv ℝ V z = σ • fderiv ℝ (gradient f) (arg t₀ z) := by
        have haff : HasFDerivAt (fun z' : E ↦ α • x + σ • z') (σ • ContinuousLinearMap.id ℝ E) z :=
          ((ContinuousLinearMap.id ℝ E).hasFDerivAt.const_smul σ).const_add (α • x)
        refine (((hgrad_cd1.differentiable one_ne_zero _).hasFDerivAt.comp z haff).fderiv).trans ?_
        ext w; dsimp [arg, α, σ]; simp
      have hdV_bd (z : E) : ‖fderiv ℝ V z‖ ≤ Real.sqrt M := by
        rw [hfderiv_V z, norm_smul, Real.norm_of_nonneg hσ_pos.le]
        exact (mul_le_mul (ouSigma_le_one t₀) (norm_fderiv_gradient_le_of_eucHsSq_le hM _)
          (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      have hV_int : Integrable V (stdGaussian E) := (hasFDerivAt_ouSemigroup t₀ hf hM x).2
      have h1_int : Integrable (fun z ↦ ⟪V z, -(α • x)⟫_ℝ) (stdGaussian E) :=
        ((innerSL ℝ (-(α • x))).integrable_comp hV_int).congr
          (ae_of_all _ fun z ↦ real_inner_comm _ _)
      have h2_int : Integrable (fun z ↦ (Real.exp (-2 * t₀) / σ) * ⟪z, V z⟫_ℝ) (stdGaussian E) := by
        have hn2 := integrable_norm_pow_stdGaussian (E := E) 2
        refine (((integrable_norm1_stdGaussian.const_mul (‖gradient f 0‖ + Real.sqrt M * ‖x‖)).add
          (hn2.const_mul (Real.sqrt M))).const_mul |Real.exp (-2 * t₀) / σ|).mono'
          (((continuous_id.inner hV_diff.continuous).const_mul _).aestronglyMeasurable)
          (ae_of_all _ fun z ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul]
        refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans ?_) (abs_nonneg _)
        exact (mul_le_mul_of_nonneg_left (hV_lin z) (norm_nonneg z)).trans_eq (by dsimp; ring)
      have hsplit : ∫ z, Ft' t₀ z ∂stdGaussian E = (∫ z, ⟪V z, -(α • x)⟫_ℝ ∂stdGaussian E) +
          (Real.exp (-2 * t₀) / σ) * ∫ z, ⟪z, V z⟫_ℝ ∂stdGaussian E := by
        rw [← integral_const_mul, ← integral_add h1_int h2_int]
        exact integral_congr_ae (ae_of_all _ fun z ↦ by
          dsimp [Ft', V, α, σ]; rw [inner_add_right, inner_smul_right, real_inner_comm (V z) z])
      have hibp := integral_inner_stdGaussian_eq_trace hV_diff (by positivity)
        (Real.sqrt_nonneg M) hV_lin hdV_bd
      have hpart1 : ∫ z, ⟪V z, -(α • x)⟫_ℝ ∂stdGaussian E =
          -⟪x, α • ∫ z, V z ∂stdGaussian E⟫_ℝ := by
        have h := (integral_congr_ae (ae_of_all _ fun z ↦
          show ⟪V z, -(α • x)⟫_ℝ = innerSL ℝ (-(α • x)) (V z) from
            real_inner_comm _ _)).trans ((innerSL ℝ (-(α • x))).integral_comp_comm hV_int)
        simpa [inner_smul_right] using h
      have hpart2 : (Real.exp (-2 * t₀) / σ) * ∫ z, ⟪z, V z⟫_ℝ ∂stdGaussian E =
          traceCLM (Real.exp (-2 * t₀) •
            ∫ z, fderiv ℝ (gradient f) (arg t₀ z) ∂stdGaussian E) := by
        rw [hibp]
        have hint_hess := (integrable_gaussian_poly_slice
          (hgrad_cd1.continuous_fderiv one_ne_zero) (Real.sqrt_nonneg M) hdG_poly
          ht₀_pos.le x).1
        have htr_z : ∫ z, LinearMap.trace ℝ E (fderiv ℝ V z).toLinearMap ∂stdGaussian E =
            σ * traceCLM (∫ z, fderiv ℝ (gradient f) (arg t₀ z) ∂stdGaussian E) := by
          rw [((traceCLM (E := E)).integral_comp_comm hint_hess).symm, ← integral_const_mul]
          refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
          dsimp only
          rw [← traceCLM_apply (fderiv ℝ V z), hfderiv_V z, map_smul, smul_eq_mul]
        rw [htr_z, map_smul, smul_eq_mul]
        field_simp [hσ_pos.ne']
      rw [hsplit, hpart1, hpart2]
    · have hlt : |t - t₀| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using ht
      have ht_gt : δ < t := by dsimp only [δ] at hlt ⊢; linarith [(abs_lt.mp hlt).1]
      have ht_pos : 0 < t := hδ_pos.trans ht_gt
      have hσ_ge : σ_min ≤ σt t := Real.sqrt_le_sqrt (by
        linarith [Real.exp_le_exp.mpr (by linarith [ht_gt] : -2 * t ≤ -2 * δ)])
      dsimp [Ft']
      calc |⟪gradient f (arg t z), -(Real.exp (-t) • x) + (Real.exp (-2 * t) / σt t) • z⟫_ℝ|
          ≤ ‖gradient f (arg t z)‖ * ‖-(Real.exp (-t) • x) + (Real.exp (-2 * t) / σt t) • z‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ (‖gradient f 0‖ + Real.sqrt M * (‖x‖ + ‖z‖)) * (‖x‖ + σ_min⁻¹ * ‖z‖) := by
            refine mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity)
            · exact (hgnorm _).trans (add_le_add le_rfl
                (mul_le_mul_of_nonneg_left (ou_arg_norm_le ht_pos.le x z) (Real.sqrt_nonneg M)))
            · have hexp1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
              have hexp2 : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
              have hdiv : Real.exp (-2 * t) / σt t ≤ σ_min⁻¹ :=
                ((div_le_div_of_nonneg_right hexp2 (Real.sqrt_nonneg _)).trans
                  (one_div_le_one_div_of_le hσ_min_pos hσ_ge)).trans_eq (one_div σ_min)
              refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
              · rw [norm_neg, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
                simpa using mul_le_mul_of_nonneg_right hexp1 (norm_nonneg x)
              · rw [norm_smul, Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le
                  (Real.sqrt_nonneg _))]
                exact mul_le_mul_of_nonneg_right hdiv (norm_nonneg z)
    · have hlt : |t - t₀| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using ht
      have ht_pos : 0 < t := hδ_pos.trans (by dsimp only [δ] at hlt ⊢; linarith [(abs_lt.mp hlt).1])
      have hexp_d : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t :=
        ((hasDerivAt_id t).neg.exp).congr_deriv (by simp)
      have harg_d : HasDerivAt (fun s : ℝ ↦ arg s z)
          (-(Real.exp (-t) • x) + (Real.exp (-2 * t) / σt t) • z) t :=
        ((hexp_d.smul_const x).add ((hasDerivAt_ouSigma ht_pos).smul_const z)).congr_deriv
          (by rw [neg_smul])
      have hcomp := (hdf _).hasFDerivAt.comp_hasDerivAt t harg_d
      simpa [Function.comp_def, Ft, Ft', inner_gradient_left, neg_mul] using hcomp
  have hg_poly : ∀ y, ‖gradient f y‖ ≤ (‖gradient f 0‖ + Real.sqrt M) * (1 + ‖y‖) ^ 1 := by
    intro y; rw [pow_one]
    nlinarith [hgnorm y, norm_nonneg (gradient f 0), Real.sqrt_nonneg M, norm_nonneg y]
  have hint_b1 : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) •
      ∫ z, gradient f (arg t z) ∂stdGaussian E) (Ioi 0) volume := by
    dsimp [arg, σt]
    simpa using integrableOn_barbourGen_of_poly zero_lt_one hgrad_cd1.continuous (by positivity)
      hg_poly x
  have hint_b2 : IntegrableOn (fun t : ℝ ↦ Real.exp (-2 * t) •
      ∫ z, fderiv ℝ (gradient f) (arg t z) ∂stdGaussian E) (Ioi 0) volume :=
    (integrableOn_barbourGen_of_poly (by norm_num : (0 : ℝ) < 2)
      (hgrad_cd1.continuous_fderiv one_ne_zero) (Real.sqrt_nonneg M) hdG_poly x).congr_fun
      (fun t _ ↦ by dsimp [arg, σt]; congr 2; ring) measurableSet_Ioi
  have hint_g'1 : IntegrableOn (fun t : ℝ ↦ -⟪x, Real.exp (-t) •
      ∫ z, gradient f (arg t z) ∂stdGaussian E⟫_ℝ) (Ioi 0) volume :=
    ((innerSL ℝ x).integrable_comp hint_b1).neg
  have hint_g'2 : IntegrableOn (fun t : ℝ ↦ traceCLM (Real.exp (-2 * t) •
      ∫ z, fderiv ℝ (gradient f) (arg t z) ∂stdGaussian E)) (Ioi 0) volume :=
    (traceCLM (E := E)).integrable_comp hint_b2
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hg_cont0 hderiv_g
    (hint_g'1.add hint_g'2) hg_top
  rw [integral_add hint_g'1 hint_g'2] at hftc
  have hi1 : ∫ t in Ioi (0 : ℝ), -⟪x, Real.exp (-t) •
      ∫ z, gradient f (arg t z) ∂stdGaussian E⟫_ℝ = -⟪x, barbourSol f x⟫_ℝ := by
    rw [integral_neg, barbourSol_def]
    exact congrArg Neg.neg ((innerSL ℝ x).integral_comp_comm hint_b1)
  have hi2 : ∫ t in Ioi (0 : ℝ), traceCLM (Real.exp (-2 * t) •
      ∫ z, fderiv ℝ (gradient f) (arg t z) ∂stdGaussian E) =
      LinearMap.trace ℝ E (fderiv ℝ (barbourSol f) x).toLinearMap := by
    rw [← traceCLM_apply, hfderiv_eq x]
    exact (traceCLM (E := E)).integral_comp_comm hint_b2
  have hg0 : g 0 = f x := ouSemigroup_zero f x
  rw [hi1, hi2, hg0] at hftc
  linarith

omit [BorelSpace E] in
/-- **Counterexample to uncentered integral convergence (`main.tex` line 477)** for the constant
function $f \equiv 1 \in L^1(\gamma)$: at every
$x \in E$, $t \mapsto P_t f(x)$ is not integrable on $(0, \infty)$. -/
theorem not_integrableOn_ouSemigroup_const_one (x : E) :
    Integrable (fun _ : E ↦ (1 : ℝ)) (stdGaussian E) ∧
      ¬ IntegrableOn (fun t ↦ ouSemigroup t (fun _ : E ↦ (1 : ℝ)) x) (Set.Ioi 0) volume := by
  refine ⟨integrable_const 1, ?_⟩
  simp only [ouSemigroup_const]
  rw [integrableOn_const_iff]
  simp [Real.volume_Ioi]

/-- **Non-constant affine counterexample to uncentered integral convergence** on any nontrivial
finite-dimensional real inner product space $E$: there exists a non-constant smooth affine function
$f \in L^1(\gamma)$ with uniformly vanishing Hessian such that $t \mapsto P_t f(x)$ fails to be
integrable on $(0, \infty)$ at every $x \in E$. -/
theorem exists_affine_integrable_not_integrableOn_ouSemigroup [Nontrivial E] :
    ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧ ¬ (∃ c, f = Function.const E c) ∧
      Integrable f (stdGaussian E) ∧
      (∀ y, TauCeti.PDE.eucHsSq (fderiv ℝ (gradient f) y) = 0) ∧
      ∀ x : E, ¬ IntegrableOn (fun t ↦ ouSemigroup t f x) (Set.Ioi 0) volume := by
  obtain ⟨v, hv⟩ := exists_norm_eq E zero_le_one
  let f : E → ℝ := fun y ↦ 1 + ⟪y, v⟫_ℝ
  have hf_eq : f = fun y ↦ 1 + innerSL ℝ v y := funext fun y ↦ by simp [f, real_inner_comm]
  have hf_cd : ContDiff ℝ ∞ f := by rw [hf_eq]; exact contDiff_const.add (innerSL ℝ v).contDiff
  have hnot_const : ¬ (∃ c, f = Function.const E c) := by
    rintro ⟨c, hc⟩
    have h0 := congrFun hc 0
    have hv1 := congrFun hc v
    simp only [f, Function.const_apply, inner_zero_left, add_zero, real_inner_self_eq_norm_sq,
      hv, one_pow] at h0 hv1
    linarith
  have hf_int : Integrable f (stdGaussian E) := by
    refine ((integrable_const 1).add integrable_norm1_stdGaussian).mono'
      hf_cd.continuous.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs]
    exact (abs_add_le _ _).trans (by
      simpa [hv] using add_le_add (by norm_num : |(1 : ℝ)| ≤ 1) (abs_real_inner_le_norm z v))
  have hgrad_f : gradient f = fun _ ↦ v := by
    refine gradient_eq fun y ↦ ?_
    rw [hasGradientAt_iff_hasFDerivAt,
      show InnerProductSpace.toDual ℝ E v = innerSL ℝ v by ext w; simp]
    exact ((hasFDerivAt_const (1 : ℝ) y).add (innerSL ℝ v).hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ by simp [f, real_inner_comm]) |>.congr_fderiv (by ext w; simp)
  have hhess0 (y : E) : TauCeti.PDE.eucHsSq (fderiv ℝ (gradient f) y) = 0 := by
    rw [hgrad_f, fderiv_const_apply, TauCeti.PDE.eucHsSq_zero]
  refine ⟨f, hf_cd, hnot_const, hf_int, hhess0, fun x hint ↦ ?_⟩
  have hou (t : ℝ) : ouSemigroup t f x = 1 + Real.exp (-t) * ⟪x, v⟫_ℝ := by
    have hz_id := (isProbIsotropicMeasure_stdGaussian E).isCenteredMeasure.integrable_id
    have hz_mean : ∫ z : E, ⟪z, v⟫_ℝ ∂stdGaussian E = 0 := by
      have hm := (isProbIsotropicMeasure_stdGaussian E).isCenteredMeasure.integral_id
      simpa [real_inner_comm, hm] using (innerSL ℝ v).integral_comp_comm hz_id
    have hz_int : Integrable (fun z : E ↦ ⟪z, v⟫_ℝ) (stdGaussian E) :=
      ((innerSL ℝ v).integrable_comp hz_id).congr (ae_of_all _ fun z ↦ real_inner_comm _ _)
    rw [ouSemigroup_def, show (fun z : E ↦
        f (Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • z)) =
        fun z ↦ (1 + Real.exp (-t) * ⟪x, v⟫_ℝ) +
          Real.sqrt (1 - Real.exp (-2 * t)) * ⟪z, v⟫_ℝ from by
      ext z; dsimp [f]; simp [inner_add_left, inner_smul_left]; ring]
    rw [integral_add (integrable_const _) (hz_int.const_mul _),
      integral_const, integral_const_mul, hz_mean, mul_zero, add_zero]
    simp
  have hint_exp : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * ⟪x, v⟫_ℝ) (Ioi 0) volume :=
    MeasureTheory.IntegrableOn.congr_fun
      ((integrableOn_exp_neg_c_Ioi zero_lt_one).mul_const ⟪x, v⟫_ℝ)
      (fun t _ ↦ by simp) measurableSet_Ioi
  have hint_one : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioi 0) volume :=
    (hint.sub hint_exp).congr_fun (fun t _ ↦ by rw [Pi.sub_apply, hou t]; ring) measurableSet_Ioi
  exact (not_integrableOn_ouSemigroup_const_one x).2
    (by simp only [ouSemigroup_const]; exact hint_one)

end BarbourPDE

end Papers.arxiv_2405_01441
