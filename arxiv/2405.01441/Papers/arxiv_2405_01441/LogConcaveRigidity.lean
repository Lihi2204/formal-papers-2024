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

public import Papers.arxiv_2405_01441.StrongLogConcaveIBP

import PaperLib.MeasureTheory.Integral.StrongLogConcave.Basic
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.SubgradientImage
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Log-Concave Hessian Rigidity and $1$-Lipschitz Gaussian Transport Rigidity

Gaussian rigidity theorems for $1$-strongly log-concave densities and $1$-Lipschitz Gaussian
pushforwards over finite-dimensional real inner product spaces, together with hypothesis-sharpness
counterexamples, for Thomas A. Courtade and Max Fathi, *Stability of the Poincaré--Korn
inequality* (`arXiv:2405.01441v1`, `main.tex`), proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2405_01441.integral_norm_sq_le_finrank_of_strongConvexOn_one`: unconditional
  trace bound $\int \|x\|^2\,d\mu \le \dim_{\mathbb{R}} E$ for centered $1$-strongly log-concave
  measures.
- `Papers.arxiv_2405_01441.eq_stdGaussian_of_strongConvexOn_one_of_finrank_le`,
  `Papers.arxiv_2405_01441.eq_stdGaussian_of_strongConvexOn_one`: non-smooth $1$-strongly
  log-concave Gaussian rigidity under trace optimality and under probabilistic isotropy.
- `Papers.arxiv_2405_01441.eq_stdGaussian_of_hessian_ge_id_of_finrank_le`,
  `Papers.arxiv_2405_01441.eq_stdGaussian_of_hessian_ge_id`,
  `Papers.arxiv_2405_01441.eq_stdGaussian_of_fderiv2_ge_norm_sq_of_finrank_le`,
  `Papers.arxiv_2405_01441.eq_stdGaussian_of_fderiv2_ge_norm_sq`: $C^2$ Hessian Gaussian
  rigidity and exact quadratic potential identification.
- `Papers.arxiv_2405_01441.exists_linearIsometryEquiv_of_lipschitzWith_one_map_of_finrank_le`,
  `Papers.arxiv_2405_01441.eq_stdGaussian_of_lipschitzWith_one_map`: $1$-Lipschitz Gaussian
  transport rigidity via Hilbert polarization.
- `Papers.arxiv_2405_01441.exists_hessian_ge_id_not_centered_ne_stdGaussian`,
  `Papers.arxiv_2405_01441.exists_hessian_ge_id_centered_not_isotropic_ne_stdGaussian`,
  `Papers.arxiv_2405_01441.exists_logConcave_probIsotropic_ne_stdGaussian`: sharpness witnesses
  on any `[Nontrivial E]` refuting the conclusion when centering, isotropy, or uniform convexity
  $\nabla^2 \varphi \ge \mathrm{Id}$ is dropped.

## Source correspondence

- `main.tex`:
  - Proposition 2 (`\label{prop_conj_triviale}`, lines 123--125): `eq_stdGaussian_of_hessian_ge_id`,
    `eq_stdGaussian_of_fderiv2_ge_norm_sq`, `eq_stdGaussian_of_strongConvexOn_one`, and their
    trace-optimality strengthenings.
  - Appendix A (`lines 579--591`, $1$-Lipschitz transport rigidity argument):
    `eq_stdGaussian_of_lipschitzWith_one_map`,
    `exists_linearIsometryEquiv_of_lipschitzWith_one_map_of_finrank_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_01441

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal

/-! ### 1. Log-Concave Hessian Rigidity -/

section RigidityTheorems

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma eq_logConcaveMeasure_of_isProbabilityMeasure {κ : ℝ} {φ : E → ℝ}
    (hκ : 0 < κ) (hφ : StrongConvexOn Set.univ κ φ)
    (hprob : IsProbabilityMeasure (volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-φ x))))) :
    (∫ x : E, Real.exp (-φ x) = 1) ∧
      volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-φ x))) = logConcaveMeasure φ := by
  have hint : Integrable (fun x : E ↦ Real.exp (-φ x)) volume := hφ.integrable_exp_neg hκ
  have huniv := hprob.measure_univ
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)] at huniv
  have hint_nn : 0 ≤ ∫ x : E, Real.exp (-φ x) := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  have h1 : ∫ x : E, Real.exp (-φ x) = 1 := by
    have := congr_arg ENNReal.toReal huniv
    simpa [ENNReal.toReal_ofReal hint_nn] using this
  refine ⟨h1, ?_⟩
  rw [logConcaveMeasure_def]
  refine congr_arg (Measure.withDensity volume) (funext fun x ↦ ?_)
  rw [logConcaveDensity_apply, logConcavePartition_def, h1, inv_one, one_mul]

private lemma integral_withDensity_exp_neg {φ : E → ℝ} (hcont : Continuous φ) (f : E → ℝ) :
    ∫ x : E, f x ∂(volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-φ x)))) =
      ∫ x : E, f x * Real.exp (-φ x) := by
  have hmeas : Measurable (fun x : E ↦ ENNReal.ofReal (Real.exp (-φ x))) :=
    (Real.continuous_exp.comp hcont.neg).measurable.ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hmeas (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, mul_comm]

private lemma integrable_withDensity_exp_neg_iff {φ : E → ℝ} (hcont : Continuous φ) (f : E → ℝ) :
    Integrable f (volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-φ x)))) ↔
      Integrable (fun x : E ↦ f x * Real.exp (-φ x)) volume := by
  have hmeas : Measurable (fun x : E ↦ ENNReal.ofReal (Real.exp (-φ x))) :=
    (Real.continuous_exp.comp hcont.neg).measurable.ennreal_ofReal
  rw [integrable_withDensity_iff_integrable_smul' hmeas (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integrable_congr (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, mul_comm]

private lemma subgradient_gap_identity {φ : E → ℝ} (hφ : StrongConvexOn Set.univ 1 φ)
    (hcent : IsCenteredMeasure (volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-φ x))))) :
    ∃ g₀ : E,
      (∀ x : E, 0 ≤ (φ x - (1 / 2 : ℝ) * ‖x‖ ^ 2) - φ 0 - ⟪g₀, x⟫_ℝ) ∧
      Integrable (fun x : E ↦
        ((φ x - (1 / 2 : ℝ) * ‖x‖ ^ 2) - φ 0 - ⟪g₀, x⟫_ℝ) * Real.exp (-φ x)) volume ∧
      ∫ x : E, ((φ x - (1 / 2 : ℝ) * ‖x‖ ^ 2) - φ 0 - ⟪g₀, x⟫_ℝ) * Real.exp (-φ x) ≤
        (Module.finrank ℝ E : ℝ) -
          ∫ x : E, ‖x‖ ^ 2 ∂(volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-φ x)))) := by
  set μ : Measure E := volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-φ x)))
  have hprob : IsProbabilityMeasure μ := hcent.isProbabilityMeasure
  obtain ⟨hZ1, hμ_lc⟩ := eq_logConcaveMeasure_of_isProbabilityMeasure zero_lt_one hφ hprob
  set ψ : E → ℝ := fun x ↦ φ x - (1 / 2 : ℝ) * ‖x‖ ^ 2
  have hψ : ConvexOn ℝ Set.univ ψ := strongConvexOn_univ_iff_convexOn_sub_norm_sq.mp hφ
  have hφ_cont : Continuous φ := hφ.continuous_of_univ
  have hψ_cont : Continuous ψ := hφ_cont.sub (continuous_const.mul (continuous_norm.pow 2))
  obtain ⟨g₀, hg₀⟩ := hψ.exists_forall_add_inner_le isOpen_univ (mem_univ (0 : E))
  have hψ0 : ψ 0 = φ 0 := by simp [ψ]
  have hgap_nn : ∀ x : E, 0 ≤ ψ x - φ 0 - ⟪g₀, x⟫_ℝ := fun x ↦ by
    have hx := hg₀ x (mem_univ x)
    rw [hψ0, sub_zero, real_inner_comm] at hx
    linarith
  obtain ⟨hint_gradφ, hval_gradφ⟩ := integral_inner_gradient_mul_exp_neg_eq zero_lt_one hφ
  rw [hZ1, mul_one] at hval_gradφ
  have hmem2 : MemLp (id : E → E) 2 μ := by
    have hμ_eq_lc : μ = logConcaveMeasure φ := hμ_lc
    rw [hμ_eq_lc]
    exact hφ.memLp_id_two_logConcaveMeasure zero_lt_one
  have hint_sq_μ : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ := hmem2.integrable_norm_pow two_ne_zero
  have hint_sq : Integrable (fun x : E ↦ ‖x‖ ^ 2 * Real.exp (-φ x)) volume :=
    (integrable_withDensity_exp_neg_iff hφ_cont _).mp hint_sq_μ
  have hint_lin_μ : Integrable (fun x : E ↦ ⟪g₀, x⟫_ℝ) μ :=
    ((innerSL ℝ g₀).integrable_comp hcent.integrable_id : _)
  have hint_lin : Integrable (fun x : E ↦ ⟪g₀, x⟫_ℝ * Real.exp (-φ x)) volume :=
    (integrable_withDensity_exp_neg_iff hφ_cont _).mp hint_lin_μ
  have hlin_zero : ∫ x : E, ⟪g₀, x⟫_ℝ * Real.exp (-φ x) = 0 := by
    rw [← integral_withDensity_exp_neg hφ_cont]
    simpa [real_inner_comm] using hcent.integral_inner g₀
  let rhs : E → ℝ := fun x ↦
    ⟪gradient φ x, x⟫_ℝ * Real.exp (-φ x) - ⟪g₀, x⟫_ℝ * Real.exp (-φ x) -
      ‖x‖ ^ 2 * Real.exp (-φ x)
  have hrhs_int : Integrable rhs volume := (hint_gradφ.sub hint_lin).sub hint_sq
  have hdom_ae : ∀ᵐ x : E ∂volume,
      (ψ x - φ 0 - ⟪g₀, x⟫_ℝ) * Real.exp (-φ x) ≤ rhs x := by
    filter_upwards [hψ.ae_differentiableAt_of_mem] with x hx_mem
    have hx : DifferentiableAt ℝ ψ x := hx_mem (mem_univ x)
    have htan := hψ.inner_gradient_sub_le hx 0
    rw [hψ0, zero_sub, inner_neg_right] at htan
    have hq_grad : HasGradientAt (fun z : E ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      refine ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (1 / 2 : ℝ)).congr_fderiv ?_
      ext v; simp [InnerProductSpace.toDual_apply_apply]
    have hφ_eq : φ = fun z : E ↦ ψ z + (1 / 2 : ℝ) * ‖z‖ ^ 2 := by ext z; simp [ψ]
    have hgrad_add : gradient φ x = gradient ψ x + x := by
      refine HasGradientAt.gradient ?_
      rw [hasGradientAt_iff_hasFDerivAt, hφ_eq]
      exact (hx.hasGradientAt.hasFDerivAt.add hq_grad.hasFDerivAt).congr_fderiv (map_add _ _ _).symm
    have hpt : ψ x - φ 0 - ⟪g₀, x⟫_ℝ ≤ ⟪gradient φ x, x⟫_ℝ - ⟪g₀, x⟫_ℝ - ‖x‖ ^ 2 := by
      rw [hgrad_add, inner_add_left, real_inner_self_eq_norm_sq]; linarith
    have hmul := mul_le_mul_of_nonneg_right hpt (Real.exp_pos (-φ x)).le
    simpa only [rhs, sub_mul] using hmul
  let gap : E → ℝ := fun x ↦ (ψ x - φ 0 - ⟪g₀, x⟫_ℝ) * Real.exp (-φ x)
  have hgap_cont : Continuous gap :=
    ((hψ_cont.sub continuous_const).sub (continuous_const.inner continuous_id)).mul
      (Real.continuous_exp.comp hφ_cont.neg)
  have hgap_int : Integrable gap volume := by
    refine hrhs_int.mono' hgap_cont.aestronglyMeasurable ?_
    filter_upwards [hdom_ae] with x hx
    have hnn : 0 ≤ gap x := mul_nonneg (hgap_nn x) (Real.exp_pos _).le
    rw [Real.norm_of_nonneg hnn]
    exact hx
  refine ⟨g₀, hgap_nn, hgap_int, ?_⟩
  calc ∫ x : E, gap x
      ≤ ∫ x : E, rhs x := integral_mono_ae hgap_int hrhs_int hdom_ae
    _ = (∫ x : E, ⟪gradient φ x, x⟫_ℝ * Real.exp (-φ x)) -
          (∫ x : E, ⟪g₀, x⟫_ℝ * Real.exp (-φ x)) -
          ∫ x : E, ‖x‖ ^ 2 * Real.exp (-φ x) := by
        have h12_int : Integrable
            (fun z : E ↦ ⟪gradient φ z, z⟫_ℝ * Real.exp (-φ z) - ⟪g₀, z⟫_ℝ * Real.exp (-φ z))
            volume := hint_gradφ.sub hint_lin
        change ∫ x : E,
            ((fun z ↦ ⟪gradient φ z, z⟫_ℝ * Real.exp (-φ z) - ⟪g₀, z⟫_ℝ * Real.exp (-φ z)) x -
              ‖x‖ ^ 2 * Real.exp (-φ x)) = _
        rw [integral_sub h12_int hint_sq, integral_sub hint_gradφ hint_lin]
    _ = (Module.finrank ℝ E : ℝ) - ∫ x : E, ‖x‖ ^ 2 ∂μ := by
        rw [hval_gradφ, hlin_zero, sub_zero, integral_withDensity_exp_neg hφ_cont]

/-- **Unconditional trace bound for centered $1$-strongly log-concave measures**: if
$\varphi : E \to \mathbb{R}$ is $1$-strongly convex and
$d\mu = e^{-\varphi}\,dx$ is a centered probability measure, then
$\int_E \|x\|^2\,d\mu(x) \le \dim_{\mathbb{R}} E$. -/
theorem integral_norm_sq_le_finrank_of_strongConvexOn_one {φ : E → ℝ}
    (hφ : StrongConvexOn Set.univ 1 φ)
    (hμ : IsCenteredMeasure (volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-φ x))))) :
    ∫ x : E, ‖x‖ ^ 2 ∂(volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-φ x)))) ≤
      Module.finrank ℝ E := by
  obtain ⟨g₀, hnn, _, hle⟩ := subgradient_gap_identity hφ hμ
  have hint_nn : 0 ≤ ∫ x : E,
      ((φ x - (1 / 2 : ℝ) * ‖x‖ ^ 2) - φ 0 - ⟪g₀, x⟫_ℝ) * Real.exp (-φ x) :=
    integral_nonneg fun x ↦ mul_nonneg (hnn x) (Real.exp_pos _).le
  linarith

/-- **Non-smooth $1$-strongly log-concave Gaussian rigidity under trace optimality**: if
$\varphi : E \to \mathbb{R}$ is $1$-strongly convex and
$d\mu = e^{-\varphi}\,dx$ is a centered probability measure satisfying
$\dim_{\mathbb{R}} E \le \int_E \|x\|^2\,d\mu(x)$, then $\mu = \mathrm{stdGaussian}\,E$ and
$\varphi(x) = \frac{1}{2}\|x\|^2 + \frac{\dim_{\mathbb{R}} E}{2}\log(2\pi)$ for all $x \in E$. -/
theorem eq_stdGaussian_of_strongConvexOn_one_of_finrank_le {φ : E → ℝ}
    (hφ : StrongConvexOn Set.univ 1 φ)
    (hμ : IsCenteredMeasure (volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-φ x)))))
    (htrace : (Module.finrank ℝ E : ℝ) ≤
      ∫ x : E, ‖x‖ ^ 2 ∂(volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-φ x))))) :
    volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-φ x))) = stdGaussian E ∧
      ∀ x : E, φ x = (1 / 2 : ℝ) * ‖x‖ ^ 2 +
        (Module.finrank ℝ E : ℝ) / 2 * Real.log (2 * Real.pi) := by
  set μ : Measure E := volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-φ x)))
  have hprob : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  obtain ⟨g₀, hnn, hgap_int, hle⟩ := subgradient_gap_identity hφ hμ
  let gap : E → ℝ := fun x ↦ ((φ x - (1 / 2 : ℝ) * ‖x‖ ^ 2) - φ 0 - ⟪g₀, x⟫_ℝ) * Real.exp (-φ x)
  have hgap_nn : ∀ x : E, 0 ≤ gap x := fun x ↦ mul_nonneg (hnn x) (Real.exp_pos _).le
  have hgap_cont : Continuous gap := by
    have hc := hφ.continuous_of_univ
    exact (((hc.sub (continuous_const.mul (continuous_norm.pow 2))).sub continuous_const).sub
      (continuous_const.inner continuous_id)).mul (Real.continuous_exp.comp hc.neg)
  have hint_zero : ∫ x : E, gap x = 0 :=
    le_antisymm (hle.trans (by linarith)) (integral_nonneg hgap_nn)
  have hgap_ae : gap =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg hgap_nn hgap_int).mp hint_zero
  have hgap_eq : ∀ x : E, gap x = 0 := fun x₀ ↦ by
    by_contra hne
    have hpos : 0 < gap x₀ := lt_of_le_of_ne (hgap_nn x₀) (Ne.symm hne)
    let U : Set E := {x : E | gap x₀ / 2 < gap x}
    have hU_open : IsOpen U := isOpen_lt continuous_const hgap_cont
    have hU_pos : 0 < volume U := hU_open.measure_pos volume ⟨x₀, by simp [U]; linarith⟩
    have hU_zero : volume U = 0 :=
      measure_mono_null (fun x (hx : gap x₀ / 2 < gap x) ↦ (by linarith : gap x ≠ 0))
        (ae_iff.mp hgap_ae)
    exact hU_pos.ne' hU_zero
  have hφ_quad : ∀ x : E, φ x = φ 0 + ⟪g₀, x⟫_ℝ + (1 / 2 : ℝ) * ‖x‖ ^ 2 := fun x ↦ by
    have hx := mul_eq_zero.mp (hgap_eq x)
    rcases hx with hlin | hexp
    · linarith
    · exact absurd hexp (Real.exp_pos _).ne'
  set d := Module.finrank ℝ E
  set α : ℝ := Real.exp (-φ 0 + (1 / 2 : ℝ) * ‖g₀‖ ^ 2) * (2 * Real.pi) ^ ((d : ℝ) / 2)
  have hα_pos : 0 < α := mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (by positivity) _)
  set ν : Measure E := (stdGaussian E).map (· + (-g₀))
  have hν_prob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have hμ_smul : μ = ENNReal.ofReal α • ν := by
    have hν_dens : ν = volume.withDensity fun x ↦
        ENNReal.ofReal ((2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖x - (-g₀)‖ ^ 2 / 2)) := by
      rw [show ν = (stdGaussian E).map (· + (-g₀)) from rfl,
        TauCeti.Probability.stdGaussian_eq_withDensity_norm E, Measure.map_add_right_withDensity]
    rw [hν_dens, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
    refine congr_arg (Measure.withDensity volume) (funext fun x ↦ ?_)
    dsimp only [Pi.smul_apply, smul_eq_mul]
    rw [← ENNReal.ofReal_mul hα_pos.le]
    congr 1
    have hrpow_cancel : (2 * Real.pi) ^ ((d : ℝ) / 2) * (2 * Real.pi) ^ (-(d : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add (by positivity : 0 < 2 * Real.pi)]
      have hexp0 : (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 := by ring
      rw [hexp0, Real.rpow_zero]
    have hsq_complete : (-φ 0 + (1 / 2 : ℝ) * ‖g₀‖ ^ 2) + (-‖x - (-g₀)‖ ^ 2 / 2) = -φ x := by
      rw [hφ_quad x, sub_neg_eq_add, norm_add_sq_real, real_inner_comm x g₀]
      ring
    exact (calc α * ((2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖x - (-g₀)‖ ^ 2 / 2))
        = Real.exp (-φ 0 + (1 / 2 : ℝ) * ‖g₀‖ ^ 2) *
            ((2 * Real.pi) ^ ((d : ℝ) / 2) * (2 * Real.pi) ^ (-(d : ℝ) / 2)) *
            Real.exp (-‖x - (-g₀)‖ ^ 2 / 2) := by simp only [α]; ring
      _ = Real.exp ((-φ 0 + (1 / 2 : ℝ) * ‖g₀‖ ^ 2) + (-‖x - (-g₀)‖ ^ 2 / 2)) := by
            rw [hrpow_cancel, mul_one, ← Real.exp_add]
      _ = Real.exp (-φ x) := by rw [hsq_complete]).symm
  have hα_one : α = 1 := by
    have hu := congr_arg (fun m : Measure E ↦ (m Set.univ).toReal) hμ_smul
    simp only [measure_univ, smul_apply, smul_eq_mul, mul_one, ENNReal.toReal_one,
      ENNReal.toReal_ofReal hα_pos.le] at hu
    exact hu.symm
  have hμ_eq_ν : μ = ν := by rw [hμ_smul, hα_one, ENNReal.ofReal_one, one_smul]
  have hg₀_zero : g₀ = 0 := by
    have hmean := hμ.integral_id
    have hm_shift : AEMeasurable (fun x : E ↦ x + -g₀) (stdGaussian E) := by fun_prop
    rw [hμ_eq_ν, show (∫ x : E, x ∂ν) = ∫ x : E, id x ∂((stdGaussian E).map (fun x : E ↦ x + -g₀))
      from rfl, integral_map hm_shift aestronglyMeasurable_id] at hmean
    simp only [id_eq] at hmean
    have hadd_int : ∫ y : E, (y + -g₀) ∂(stdGaussian E) = -g₀ := by
      have hid_int : Integrable (fun y : E ↦ y) (stdGaussian E) :=
        (isCenteredMeasure_stdGaussian E).integrable_id
      rw [integral_add hid_int (integrable_const _),
        show (∫ y : E, y ∂stdGaussian E) = 0 from integral_id_stdGaussian,
        integral_const, probReal_univ, one_smul, zero_add]
    exact neg_eq_zero.mp (hadd_int.symm.trans hmean)
  have hμ_std : μ = stdGaussian E := by
    rw [hμ_eq_ν]; simp [ν, hg₀_zero]
  have hφ0_eq : φ 0 = (d : ℝ) / 2 * Real.log (2 * Real.pi) := by
    have hα_val : Real.exp (-φ 0 + (1 / 2 : ℝ) * ‖g₀‖ ^ 2) * (2 * Real.pi) ^ ((d : ℝ) / 2) = 1 :=
      hα_one
    rw [hg₀_zero, norm_zero, sq, mul_zero, mul_zero, add_zero] at hα_val
    have hexp_eq : Real.exp (-φ 0) = Real.exp (-(d : ℝ) / 2 * Real.log (2 * Real.pi)) := by
      have hinv : Real.exp (-φ 0) = ((2 * Real.pi) ^ ((d : ℝ) / 2))⁻¹ :=
        eq_inv_of_mul_eq_one_left hα_val
      rw [hinv, ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
        Real.rpow_def_of_pos (by positivity : 0 < 2 * Real.pi)]
      congr 1; ring
    linarith [Real.exp_injective hexp_eq]
  refine ⟨hμ_std, fun x ↦ ?_⟩
  rw [hφ_quad x, hg₀_zero, inner_zero_left, add_zero, hφ0_eq, add_comm]

/-- **Non-smooth $1$-strongly log-concave Gaussian rigidity**: if $\varphi : E \to \mathbb{R}$ is
$1$-strongly convex and $d\mu = e^{-\varphi}\,dx$ is probabilistically isotropic, then
$\mu = \mathrm{stdGaussian}\,E$ and
$\varphi(x) = \frac{1}{2}\|x\|^2 + \frac{\dim_{\mathbb{R}} E}{2}\log(2\pi)$ for all $x \in E$. -/
theorem eq_stdGaussian_of_strongConvexOn_one {φ : E → ℝ} (hφ : StrongConvexOn Set.univ 1 φ)
    (hμ : IsProbIsotropicMeasure (volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-φ x))))) :
    volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-φ x))) = stdGaussian E ∧
      ∀ x : E, φ x = (1 / 2 : ℝ) * ‖x‖ ^ 2 +
        (Module.finrank ℝ E : ℝ) / 2 * Real.log (2 * Real.pi) :=
  eq_stdGaussian_of_strongConvexOn_one_of_finrank_le hφ hμ.isCenteredMeasure
    hμ.integral_norm_sq.symm.le

/-- **$C^2$ Hessian Gaussian rigidity under trace optimality**: if $\varphi \in C^2(E)$ satisfies
$\langle D(\nabla \varphi)(x) v, v\rangle \ge \|v\|^2$ for all $x, v \in E$, and
$d\mu = e^{-\varphi}\,dx$ is centered with $\dim_{\mathbb{R}} E \le \int_E \|x\|^2\,d\mu(x)$, then
$\mu = \mathrm{stdGaussian}\,E$ and
$\varphi(x) = \frac{1}{2}\|x\|^2 + \frac{\dim_{\mathbb{R}} E}{2}\log(2\pi)$ for all $x \in E$. -/
theorem eq_stdGaussian_of_hessian_ge_id_of_finrank_le {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hhess : ∀ x v : E, ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (gradient φ) x v, v⟫_ℝ)
    (hμ : IsCenteredMeasure (volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-φ x)))))
    (htrace : (Module.finrank ℝ E : ℝ) ≤
      ∫ x : E, ‖x‖ ^ 2 ∂(volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-φ x))))) :
    volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-φ x))) = stdGaussian E ∧
      ∀ x : E, φ x = (1 / 2 : ℝ) * ‖x‖ ^ 2 +
        (Module.finrank ℝ E : ℝ) / 2 * Real.log (2 * Real.pi) :=
  eq_stdGaussian_of_strongConvexOn_one_of_finrank_le (strongConvexOn_one_of_hessian_ge_id hφ hhess)
    hμ htrace

/-- **$C^2$ Hessian Gaussian rigidity**: if $\varphi \in C^2(E)$ satisfies
$\langle D(\nabla \varphi)(x) v, v\rangle \ge \|v\|^2$ for all $x, v \in E$, and
$d\mu = e^{-\varphi}\,dx$ is probabilistically isotropic, then $\mu = \mathrm{stdGaussian}\,E$ and
$\varphi(x) = \frac{1}{2}\|x\|^2 + \frac{\dim_{\mathbb{R}} E}{2}\log(2\pi)$ for all $x \in E$. -/
theorem eq_stdGaussian_of_hessian_ge_id {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hhess : ∀ x v : E, ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (gradient φ) x v, v⟫_ℝ)
    (hμ : IsProbIsotropicMeasure (volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-φ x))))) :
    volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-φ x))) = stdGaussian E ∧
      ∀ x : E, φ x = (1 / 2 : ℝ) * ‖x‖ ^ 2 +
        (Module.finrank ℝ E : ℝ) / 2 * Real.log (2 * Real.pi) :=
  eq_stdGaussian_of_strongConvexOn_one (strongConvexOn_one_of_hessian_ge_id hφ hhess) hμ

/-- **Bilinear second-derivative Gaussian rigidity under trace optimality**: if $\varphi \in C^2(E)$
satisfies $D^2 \varphi(x)(v, v) \ge \|v\|^2$ for all $x, v \in E$, and $d\mu = e^{-\varphi}\,dx$ is
centered with $\dim_{\mathbb{R}} E \le \int_E \|x\|^2\,d\mu(x)$, then
$\mu = \mathrm{stdGaussian}\,E$ and
$\varphi(x) = \frac{1}{2}\|x\|^2 + \frac{\dim_{\mathbb{R}} E}{2}\log(2\pi)$ for all $x \in E$. -/
theorem eq_stdGaussian_of_fderiv2_ge_norm_sq_of_finrank_le {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hhess : ∀ x v : E, ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ φ) x v v)
    (hμ : IsCenteredMeasure (volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-φ x)))))
    (htrace : (Module.finrank ℝ E : ℝ) ≤
      ∫ x : E, ‖x‖ ^ 2 ∂(volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-φ x))))) :
    volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-φ x))) = stdGaussian E ∧
      ∀ x : E, φ x = (1 / 2 : ℝ) * ‖x‖ ^ 2 +
        (Module.finrank ℝ E : ℝ) / 2 * Real.log (2 * Real.pi) :=
  eq_stdGaussian_of_strongConvexOn_one_of_finrank_le
    (strongConvexOn_one_of_fderiv2_ge_norm_sq hφ hhess) hμ htrace

/-- **Bilinear second-derivative Gaussian rigidity**: if $\varphi \in C^2(E)$ satisfies
$D^2 \varphi(x)(v, v) \ge \|v\|^2$ for all $x, v \in E$, and $d\mu = e^{-\varphi}\,dx$ is
probabilistically isotropic, then $\mu = \mathrm{stdGaussian}\,E$ and
$\varphi(x) = \frac{1}{2}\|x\|^2 + \frac{\dim_{\mathbb{R}} E}{2}\log(2\pi)$ for all $x \in E$. -/
theorem eq_stdGaussian_of_fderiv2_ge_norm_sq {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hhess : ∀ x v : E, ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ φ) x v v)
    (hμ : IsProbIsotropicMeasure (volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-φ x))))) :
    volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-φ x))) = stdGaussian E ∧
      ∀ x : E, φ x = (1 / 2 : ℝ) * ‖x‖ ^ 2 +
        (Module.finrank ℝ E : ℝ) / 2 * Real.log (2 * Real.pi) :=
  eq_stdGaussian_of_strongConvexOn_one (strongConvexOn_one_of_fderiv2_ge_norm_sq hφ hhess) hμ

end RigidityTheorems

/-! ### 2. $1$-Lipschitz Gaussian Transport Rigidity -/

section LipschitzTransportRigidity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma integrable_and_integral_prod_norm_sub_sq {γ : Measure E} [IsProbabilityMeasure γ]
    {f : E → E} (hf_cont : Continuous f) (hf1 : Integrable f γ)
    (hf2 : Integrable (fun x : E ↦ ‖f x‖ ^ 2) γ) (hmean : ∫ x : E, f x ∂γ = 0) :
    Integrable (fun p : E × E ↦ ‖f p.1 - f p.2‖ ^ 2) (γ.prod γ) ∧
      ∫ p : E × E, ‖f p.1 - f p.2‖ ^ 2 ∂(γ.prod γ) = 2 * ∫ x : E, ‖f x‖ ^ 2 ∂γ := by
  have h1 : Integrable (fun p : E × E ↦ ‖f p.1‖ ^ 2) (γ.prod γ) :=
    (measurePreserving_fst (μ := γ) (ν := γ)).integrable_comp hf2.aestronglyMeasurable |>.2 hf2
  have h2 : Integrable (fun p : E × E ↦ ‖f p.2‖ ^ 2) (γ.prod γ) :=
    (measurePreserving_snd (μ := γ) (ν := γ)).integrable_comp hf2.aestronglyMeasurable |>.2 hf2
  have h12 : Integrable (fun p : E × E ↦ 2 * ⟪f p.1, f p.2⟫_ℝ) (γ.prod γ) := by
    refine (h1.add h2).mono'
      (continuous_const.mul ((hf_cont.comp continuous_fst).inner
        (hf_cont.comp continuous_snd))).aestronglyMeasurable
      (ae_of_all _ fun p ↦ ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    have hcs : |⟪f p.1, f p.2⟫_ℝ| ≤ ‖f p.1‖ * ‖f p.2‖ := abs_real_inner_le_norm _ _
    nlinarith [sq_nonneg (‖f p.1‖ - ‖f p.2‖)]
  have hexp : ∀ p : E × E, ‖f p.1 - f p.2‖ ^ 2 =
      (‖f p.1‖ ^ 2 - 2 * ⟪f p.1, f p.2⟫_ℝ) + ‖f p.2‖ ^ 2 := fun p ↦ norm_sub_sq_real _ _
  have h1_sub_12 : Integrable (fun p : E × E ↦ ‖f p.1‖ ^ 2 - 2 * ⟪f p.1, f p.2⟫_ℝ) (γ.prod γ) :=
    h1.sub h12
  have hint : Integrable (fun p : E × E ↦ ‖f p.1 - f p.2‖ ^ 2) (γ.prod γ) := by
    simp_rw [hexp]; exact h1_sub_12.add h2
  refine ⟨hint, ?_⟩
  simp_rw [hexp]
  rw [integral_add h1_sub_12 h2, integral_sub h1 h12,
    integral_prod _ h1, integral_prod _ h2, integral_prod _ h12]
  have hi1 : ∫ x : E, (∫ _y : E, ‖f x‖ ^ 2 ∂γ) ∂γ = ∫ x : E, ‖f x‖ ^ 2 ∂γ := by
    simp [integral_const, probReal_univ]
  have hi2 : ∫ _x : E, (∫ y : E, ‖f y‖ ^ 2 ∂γ) ∂γ = ∫ y : E, ‖f y‖ ^ 2 ∂γ := by
    simp [integral_const, probReal_univ]
  have hi12 : ∫ x : E, (∫ y : E, 2 * ⟪f x, f y⟫_ℝ ∂γ) ∂γ = 0 := by
    refine integral_eq_zero_of_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [integral_const_mul]
    have hcomm := (innerSL ℝ (f x)).integral_comp_comm hf1
    simp only [innerSL_apply_apply] at hcomm
    rw [hcomm, hmean, inner_zero_right, mul_zero, Pi.zero_apply]
  rw [hi1, hi2, hi12]; ring

/-- **$1$-Lipschitz Gaussian transport rigidity under trace optimality**: if $T : E \to E$ is
$1$-Lipschitz and the pushforward $\mu = T_\#(\mathrm{stdGaussian}\,E)$ is centered with
$\dim_{\mathbb{R}} E \le \int_E \|z\|^2\,d\mu(z)$, then $T$ is a linear isometry equivalence
(`LinearIsometryEquiv ℝ E E`), $T(0) = 0$, and $\mu = \mathrm{stdGaussian}\,E$. -/
theorem exists_linearIsometryEquiv_of_lipschitzWith_one_map_of_finrank_le {T : E → E}
    (hT : LipschitzWith 1 T) (hcent : IsCenteredMeasure ((stdGaussian E).map T))
    (htrace : (Module.finrank ℝ E : ℝ) ≤ ∫ z : E, ‖z‖ ^ 2 ∂((stdGaussian E).map T)) :
    (∀ x y : E, ‖T x - T y‖ = ‖x - y‖) ∧ T 0 = 0 ∧
      (∃ L : E ≃ₗᵢ[ℝ] E, ∀ x : E, T x = L x) ∧
      (stdGaussian E).map T = stdGaussian E := by
  set γ : Measure E := stdGaussian E
  have hT_cont : Continuous T := hT.continuous
  have hT_lip : ∀ x y : E, ‖T x - T y‖ ≤ ‖x - y‖ := fun x y ↦ by
    simpa [dist_eq_norm] using hT.dist_le_mul x y
  have hid2 : Integrable (fun x : E ↦ ‖x‖ ^ 2) γ :=
    (isLogConcaveMeasure_stdGaussian E).integrable_norm_pow 2
  have hT2 : Integrable (fun x : E ↦ ‖T x‖ ^ 2) γ := by
    refine ((hid2.const_mul 2).add (integrable_const (2 * ‖T 0‖ ^ 2))).mono'
      (hT_cont.norm.pow 2).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    simp only [Pi.add_apply, Real.norm_of_nonneg (sq_nonneg _)]
    have htri : ‖T x‖ ≤ ‖x‖ + ‖T 0‖ := by
      calc ‖T x‖ = ‖(T x - T 0) + T 0‖ := by rw [sub_add_cancel]
        _ ≤ ‖T x - T 0‖ + ‖T 0‖ := norm_add_le _ _
        _ ≤ ‖x‖ + ‖T 0‖ := by simpa using add_le_add_right (hT_lip x 0) ‖T 0‖
    have hsq : ‖T x‖ ^ 2 ≤ (‖x‖ + ‖T 0‖) ^ 2 :=
      sq_le_sq₀ (norm_nonneg _) (by positivity) |>.mpr htri
    nlinarith [sq_nonneg (‖x‖ - ‖T 0‖)]
  have hT1 : Integrable T γ :=
    (integrable_map_measure aestronglyMeasurable_id hT_cont.measurable.aemeasurable).mp
      hcent.integrable_id
  have hT_mean : ∫ x : E, T x ∂γ = 0 := by
    have hm := hcent.integral_id
    rw [show (∫ x : E, x ∂(γ.map T)) = ∫ x : E, id x ∂(γ.map T) from rfl,
      integral_map hT_cont.measurable.aemeasurable aestronglyMeasurable_id] at hm
    simpa only [id_eq] using hm
  have hT_sq_ge : (Module.finrank ℝ E : ℝ) ≤ ∫ x : E, ‖T x‖ ^ 2 ∂γ := by
    rwa [integral_map (f := fun z : E ↦ ‖z‖ ^ 2) hT_cont.measurable.aemeasurable
      (continuous_norm.pow 2).aestronglyMeasurable] at htrace
  obtain ⟨hid_prod_int, hid_prod_val⟩ := integrable_and_integral_prod_norm_sub_sq
    continuous_id (isCenteredMeasure_stdGaussian E).integrable_id hid2 integral_id_stdGaussian
  obtain ⟨hT_prod_int, hT_prod_val⟩ := integrable_and_integral_prod_norm_sub_sq
    hT_cont hT1 hT2 hT_mean
  simp only [id_eq] at hid_prod_int hid_prod_val
  have hid_sq : ∫ x : E, ‖x‖ ^ 2 ∂γ = Module.finrank ℝ E :=
    (isProbIsotropicMeasure_stdGaussian E).integral_norm_sq
  rw [hid_sq] at hid_prod_val
  let Δ : E × E → ℝ := fun p ↦ ‖p.1 - p.2‖ ^ 2 - ‖T p.1 - T p.2‖ ^ 2
  have hΔ_nn : ∀ p : E × E, 0 ≤ Δ p := fun p ↦
    sub_nonneg.mpr (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr (hT_lip p.1 p.2))
  have hΔ_int : Integrable Δ (γ.prod γ) := hid_prod_int.sub hT_prod_int
  have hΔ_int_zero : ∫ p : E × E, Δ p ∂(γ.prod γ) = 0 := by
    refine le_antisymm ?_ (integral_nonneg hΔ_nn)
    rw [integral_sub hid_prod_int hT_prod_int, hid_prod_val, hT_prod_val]
    linarith
  have hΔ_ae : Δ =ᵐ[γ.prod γ] 0 := (integral_eq_zero_iff_of_nonneg hΔ_nn hΔ_int).mp hΔ_int_zero
  have hΔ_cont : Continuous Δ :=
    ((continuous_fst.sub continuous_snd).norm.pow 2).sub
      (((hT_cont.comp continuous_fst).sub (hT_cont.comp continuous_snd)).norm.pow 2)
  have hΔ_zero : ∀ p : E × E, Δ p = 0 := fun p₀ ↦ by
    by_contra hne
    have hpos : 0 < Δ p₀ := lt_of_le_of_ne (hΔ_nn p₀) (Ne.symm hne)
    let W : Set (E × E) := {p : E × E | Δ p₀ / 2 < Δ p}
    have hW_open : IsOpen W := isOpen_lt continuous_const hΔ_cont
    obtain ⟨U, V, hU, hV, hp₀U, hp₀V, hUV⟩ := isOpen_prod_iff.mp hW_open p₀.1 p₀.2
      (by simp [W]; linarith)
    have hxU : p₀.1 ∈ γ.support := by rw [TauCeti.Probability.support_stdGaussian E]; trivial
    have hyV : p₀.2 ∈ γ.support := by rw [TauCeti.Probability.support_stdGaussian E]; trivial
    have hU_pos : 0 < γ U := (Measure.mem_support_iff_forall p₀.1).mp hxU U (hU.mem_nhds hp₀U)
    have hV_pos : 0 < γ V := (Measure.mem_support_iff_forall p₀.2).mp hyV V (hV.mem_nhds hp₀V)
    have hW_pos : 0 < (γ.prod γ) W :=
      (ENNReal.mul_pos hU_pos.ne' hV_pos.ne').trans_le
        (by rw [← Measure.prod_prod]; exact measure_mono hUV)
    have hW_zero : (γ.prod γ) W = 0 :=
      measure_mono_null (fun p (hp : Δ p₀ / 2 < Δ p) ↦ (by linarith : Δ p ≠ 0))
        (ae_iff.mp hΔ_ae)
    exact hW_pos.ne' hW_zero
  have hisom : ∀ x y : E, ‖T x - T y‖ = ‖x - y‖ := fun x y ↦ by
    have hsq : ‖T x - T y‖ ^ 2 = ‖x - y‖ ^ 2 := by linarith [hΔ_zero (x, y)]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  let S : E → E := fun x ↦ T x - T 0
  have hS0 : S 0 = 0 := sub_self _
  have hS_dist : ∀ x y : E, ‖S x - S y‖ = ‖x - y‖ := fun x y ↦ by
    have hsub : S x - S y = T x - T y := by simp only [S]; abel
    rw [hsub, hisom]
  have hS_norm : ∀ x : E, ‖S x‖ = ‖x‖ := fun x ↦ by
    simpa [hS0] using hS_dist x 0
  have hS_inner : ∀ x y : E, ⟪S x, S y⟫_ℝ = ⟪x, y⟫_ℝ := fun x y ↦ by
    have hsq := congr_arg (· ^ 2) (hS_dist x y)
    rw [norm_sub_sq_real (S x) (S y), norm_sub_sq_real x y, hS_norm x, hS_norm y] at hsq
    linarith
  have hS_lin_comb : ∀ (a : ℝ) (x y : E), S (a • x + y) = a • S x + S y := fun a x y ↦ by
    suffices ‖S (a • x + y) - (a • S x + S y)‖ ^ 2 = 0 by
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp this))
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
      inner_smul_left, inner_smul_right, hS_inner, RCLike.conj_to_real]
    ring
  let S_lin : E →ₗ[ℝ] E :=
    { toFun := S
      map_add' := fun x y ↦ by simpa using hS_lin_comb 1 x y
      map_smul' := fun a x ↦ by simpa [hS0] using hS_lin_comb a x 0 }
  have hS_inj : Function.Injective S_lin := fun x y hxy ↦ by
    have hn : ‖x - y‖ = 0 := by rw [← hS_dist x y]; change ‖S_lin x - S_lin y‖ = 0; simp [hxy]
    exact sub_eq_zero.mp (norm_eq_zero.mp hn)
  let L : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.mk
    (LinearEquiv.ofBijective S_lin ⟨hS_inj, LinearMap.injective_iff_surjective.mp hS_inj⟩) hS_norm
  have hT_aff : ∀ x : E, T x = L x + T 0 := fun x ↦ by
    change T x = T x - T 0 + T 0; abel
  have hT0_zero : T 0 = 0 := by
    let Lc : E →L[ℝ] E := L.toContinuousLinearEquiv.toContinuousLinearMap
    have hexp_eq : (fun x : E ↦ T x) = fun x ↦ Lc x + T 0 := funext hT_aff
    have hid1 : Integrable (id : E → E) γ := (isCenteredMeasure_stdGaussian E).integrable_id
    have hLc_int : Integrable (fun x : E ↦ Lc x) γ := Lc.integrable_comp hid1
    have hm := hT_mean
    rw [hexp_eq, integral_add hLc_int (integrable_const _),
      show (∫ x : E, Lc x ∂γ) = ∫ x : E, Lc (id x) ∂γ from rfl,
      Lc.integral_comp_comm hid1,
      show ∫ x : E, id x ∂γ = 0 from integral_id_stdGaussian, map_zero, zero_add,
      integral_const, probReal_univ, one_smul] at hm
    exact hm
  have hT_eq_L : ∀ x : E, T x = L x := fun x ↦ by rw [hT_aff x, hT0_zero, add_zero]
  have hmap_eq : γ.map T = γ := by
    rw [show T = (L : E → E) from funext hT_eq_L]
    exact stdGaussian_map L
  exact ⟨hisom, hT0_zero, ⟨L, hT_eq_L⟩, hmap_eq⟩

/-- **$1$-Lipschitz Gaussian transport rigidity**: if $T : E \to E$ is $1$-Lipschitz and the
pushforward $\mu = T_\#(\mathrm{stdGaussian}\,E)$ is probabilistically isotropic, then $T$ is a
linear isometry equivalence (`LinearIsometryEquiv ℝ E E`), $T(0) = 0$, and
$\mu = \mathrm{stdGaussian}\,E$. -/
theorem eq_stdGaussian_of_lipschitzWith_one_map {T : E → E} (hT : LipschitzWith 1 T)
    (hμ : IsProbIsotropicMeasure ((stdGaussian E).map T)) :
    (∀ x y : E, ‖T x - T y‖ = ‖x - y‖) ∧ T 0 = 0 ∧
      (∃ L : E ≃ₗᵢ[ℝ] E, ∀ x : E, T x = L x) ∧
      (stdGaussian E).map T = stdGaussian E :=
  exists_linearIsometryEquiv_of_lipschitzWith_one_map_of_finrank_le hT hμ.isCenteredMeasure
    hμ.integral_norm_sq.symm.le

end LipschitzTransportRigidity

/-! ### 3. Hypothesis-Sharpness Witnesses (`[Nontrivial E]`) -/

section SharpnessWitnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- **Sharpness of centering**: on any nontrivial finite-dimensional real inner product space $E$,
there exists $\varphi \in C^2(E)$ such that $\nabla^2 \varphi = \mathrm{Id}$ everywhere,
$d\mu = e^{-\varphi}\,dx$ is a probability measure with unit directional variances
$\mathrm{Var}_\mu(\langle \cdot, v\rangle) = \|v\|^2$ and
$\dim_{\mathbb{R}} E \le \int_E \|x\|^2\,d\mu(x)$, yet $\mu$ is not centered and
$\mu \ne \mathrm{stdGaussian}\,E$. -/
theorem exists_hessian_ge_id_not_centered_ne_stdGaussian :
    ∃ φ : E → ℝ, ContDiff ℝ 2 φ ∧
      (∀ x v : E, ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (gradient φ) x v, v⟫_ℝ) ∧
      IsProbabilityMeasure (volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-φ x)))) ∧
      (∀ v : E, variance (fun x : E ↦ ⟪x, v⟫_ℝ)
        (volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-φ x)))) = ‖v‖ ^ 2) ∧
      ((Module.finrank ℝ E : ℝ) ≤
        ∫ x : E, ‖x‖ ^ 2 ∂(volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-φ x))))) ∧
      ¬ IsCenteredMeasure (volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-φ x)))) ∧
      volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-φ x))) ≠ stdGaussian E := by
  obtain ⟨a, ha⟩ := exists_ne (0 : E)
  set d := Module.finrank ℝ E
  let φ : E → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x - a‖ ^ 2 + (d : ℝ) / 2 * Real.log (2 * Real.pi)
  have hφ_cd : ContDiff ℝ 2 φ :=
    (contDiff_const.mul ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const))).add
      contDiff_const
  have hgrad_φ : gradient φ = fun x ↦ x - a := by
    ext1 x
    refine HasGradientAt.gradient ?_
    rw [hasGradientAt_iff_hasFDerivAt]
    have hsub_fd : HasFDerivAt (fun y : E ↦ y - a) (ContinuousLinearMap.id ℝ E) x :=
      (hasFDerivAt_id (𝕜 := ℝ) x).sub_const a
    have hf1 : HasFDerivAt (fun y : E ↦ (1 / 2 : ℝ) * ‖y - a‖ ^ 2)
        ((1 / 2 : ℝ) • ((2 • innerSL ℝ (x - a)).comp (ContinuousLinearMap.id ℝ E))) x :=
      ((hasStrictFDerivAt_norm_sq (x - a)).hasFDerivAt.comp x hsub_fd).const_mul (1 / 2 : ℝ)
    refine (hf1.add (hasFDerivAt_const ((d : ℝ) / 2 * Real.log (2 * Real.pi)) x)).congr_fderiv ?_
    ext v; simp
  have hhess : ∀ x v : E, ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (gradient φ) x v, v⟫_ℝ := fun x v ↦ by
    have hfd : HasFDerivAt (fun y : E ↦ y - a) (ContinuousLinearMap.id ℝ E) x :=
      (hasFDerivAt_id (𝕜 := ℝ) x).sub_const a
    rw [hgrad_φ, hfd.fderiv, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq]
  set μ : Measure E := volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-φ x)))
  have hm_add_a : AEMeasurable (fun x : E ↦ x + a) (stdGaussian E) := by fun_prop
  have hμ_eq : μ = (stdGaussian E).map (fun x : E ↦ x + a) := by
    rw [show μ = volume.withDensity _ from rfl,
      TauCeti.Probability.stdGaussian_eq_withDensity_norm E, Measure.map_add_right_withDensity]
    refine congr_arg (Measure.withDensity volume) (funext fun x ↦ congr_arg ENNReal.ofReal ?_)
    rw [Real.rpow_def_of_pos (by positivity : 0 < 2 * Real.pi), ← Real.exp_add]
    congr 1; simp only [φ]; ring
  have hprob : IsProbabilityMeasure μ := by
    rw [hμ_eq]
    exact (Measure.isProbabilityMeasure_map_iff hm_add_a).mpr inferInstance
  have hvar : ∀ v : E, variance (fun x : E ↦ ⟪x, v⟫_ℝ) μ = ‖v‖ ^ 2 := fun v ↦ by
    rw [hμ_eq, variance_map (X := fun x : E ↦ ⟪x, v⟫_ℝ)
      (continuous_id.inner continuous_const).measurable.aemeasurable hm_add_a]
    have hcomp : ((fun x : E ↦ ⟪x, v⟫_ℝ) ∘ (fun x : E ↦ x + a)) =
        fun y : E ↦ ⟪y, v⟫_ℝ + ⟪a, v⟫_ℝ := by
      ext y; simp [inner_add_left]
    have hin_asm : AEStronglyMeasurable (fun y : E ↦ ⟪y, v⟫_ℝ) (stdGaussian E) := by fun_prop
    rw [hcomp, variance_add_const hin_asm]
    have hv := variance_of_integral_eq_zero (μ := stdGaussian E)
      (X := fun y : E ↦ ⟪y, v⟫_ℝ) hin_asm.aemeasurable
      ((isCenteredMeasure_stdGaussian E).integral_inner v)
    rw [hv]
    exact ((isProbIsotropicMeasure_def _).mp (isProbIsotropicMeasure_stdGaussian E)).2.2 v
  have htrace : (d : ℝ) ≤ ∫ x : E, ‖x‖ ^ 2 ∂μ := by
    rw [hμ_eq, integral_map (f := fun x : E ↦ ‖x‖ ^ 2) hm_add_a
      (continuous_norm.pow 2).aestronglyMeasurable]
    have hexp : (fun y : E ↦ ‖y + a‖ ^ 2) =
        fun y : E ↦ (‖y‖ ^ 2 + 2 * ⟪a, y⟫_ℝ) + ‖a‖ ^ 2 := by
      ext y; rw [norm_add_sq_real, real_inner_comm y a]
    have hy2 : Integrable (fun y : E ↦ ‖y‖ ^ 2) (stdGaussian E) :=
      (isLogConcaveMeasure_stdGaussian E).integrable_norm_pow 2
    have hya : Integrable (fun y : E ↦ 2 * ⟪a, y⟫_ℝ) (stdGaussian E) :=
      ((innerSL ℝ a).integrable_comp (isCenteredMeasure_stdGaussian E).integrable_id).const_mul 2
    have hy2_add : Integrable (fun y : E ↦ ‖y‖ ^ 2 + 2 * ⟪a, y⟫_ℝ) (stdGaussian E) := hy2.add hya
    have hmean_a : ∫ y : E, ⟪a, y⟫_ℝ ∂(stdGaussian E) = 0 := by
      simpa [real_inner_comm] using (isCenteredMeasure_stdGaussian E).integral_inner a
    change (d : ℝ) ≤ ∫ y : E, ‖y + a‖ ^ 2 ∂(stdGaussian E)
    rw [hexp, integral_add hy2_add (integrable_const _), integral_add hy2 hya,
      integral_const_mul, (isProbIsotropicMeasure_stdGaussian E).integral_norm_sq, hmean_a,
      mul_zero, add_zero, integral_const, probReal_univ, one_smul]
    linarith [sq_nonneg ‖a‖]
  have hmean_μ : ∫ x : E, x ∂μ = a := by
    have hid_int : Integrable (fun y : E ↦ y) (stdGaussian E) :=
      (isCenteredMeasure_stdGaussian E).integrable_id
    rw [hμ_eq, show (∫ x : E, x ∂((stdGaussian E).map (fun x : E ↦ x + a))) =
      ∫ x : E, id x ∂((stdGaussian E).map (fun x : E ↦ x + a)) from rfl,
      integral_map hm_add_a aestronglyMeasurable_id]
    simp only [id_eq]
    rw [integral_add hid_int (integrable_const _),
      show (∫ y : E, y ∂stdGaussian E) = 0 from integral_id_stdGaussian,
      zero_add, integral_const, probReal_univ, one_smul]
  have hnot_cent : ¬ IsCenteredMeasure μ := fun hc ↦ ha (hmean_μ.symm.trans hc.integral_id)
  have hne_std : μ ≠ stdGaussian E := fun heq ↦
    hnot_cent (heq ▸ isCenteredMeasure_stdGaussian E)
  exact ⟨φ, hφ_cd, hhess, hprob, hvar, htrace, hnot_cent, hne_std⟩

/-- **Sharpness of isotropy**: on any nontrivial finite-dimensional real inner product space $E$,
there exists $\varphi \in C^2(E)$ satisfying $\nabla^2 \varphi \ge \mathrm{Id}$ everywhere such that
$d\mu = e^{-\varphi}\,dx$ is a centered probability measure, yet $\mu$ is not probabilistically
isotropic and $\mu \ne \mathrm{stdGaussian}\,E$. -/
theorem exists_hessian_ge_id_centered_not_isotropic_ne_stdGaussian :
    ∃ φ : E → ℝ, ContDiff ℝ 2 φ ∧
      (∀ x v : E, ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (gradient φ) x v, v⟫_ℝ) ∧
      IsCenteredMeasure (volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-φ x)))) ∧
      ¬ IsProbIsotropicMeasure (volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-φ x)))) ∧
      volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-φ x))) ≠ stdGaussian E := by
  set d := Module.finrank ℝ E
  have hd_pos : 0 < d := Module.finrank_pos
  let φ : E → ℝ := fun x ↦ 2 * ‖x‖ ^ 2 + (d : ℝ) / 2 * Real.log (Real.pi / 2)
  have hφ_cd : ContDiff ℝ 2 φ :=
    (contDiff_const.mul (contDiff_norm_sq ℝ)).add contDiff_const
  have hgrad_φ : gradient φ = fun x ↦ (4 : ℝ) • x := by
    ext1 x
    refine HasGradientAt.gradient ?_
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul 2).add
      (hasFDerivAt_const ((d : ℝ) / 2 * Real.log (Real.pi / 2)) x)).congr_fderiv ?_
    ext v; simp [InnerProductSpace.toDual_apply_apply]; ring
  have hhess : ∀ x v : E, ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (gradient φ) x v, v⟫_ℝ := fun x v ↦ by
    have hfd : HasFDerivAt (fun y : E ↦ (4 : ℝ) • y)
        ((4 : ℝ) • ContinuousLinearMap.id ℝ E) x := (hasFDerivAt_id x).const_smul (4 : ℝ)
    rw [hgrad_φ, hfd.fderiv, smul_apply, ContinuousLinearMap.id_apply,
      inner_smul_left, real_inner_self_eq_norm_sq]
    simp only [RCLike.conj_to_real]
    nlinarith [sq_nonneg ‖v‖]
  set μ : Measure E := volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-φ x)))
  let A_lin : E ≃ₗ[ℝ] E := LinearEquiv.smulOfNeZero ℝ E (1 / 2 : ℝ) (by norm_num)
  let A : E ≃L[ℝ] E := A_lin.toContinuousLinearEquiv
  have hμ_eq : μ = (stdGaussian E).map (fun x : E ↦ (1 / 2 : ℝ) • x) := by
    have hfun : (fun x : E ↦ (1 / 2 : ℝ) • x) = fun x : E ↦ (0 : E) + A x := by
      ext x; simp [A, A_lin]
    rw [show μ = volume.withDensity _ from rfl, hfun,
      TauCeti.Probability.stdGaussian_eq_withDensity_norm E,
      Measure.map_affine_withDensity volume A 0]
    refine congr_arg (Measure.withDensity volume) (funext fun y ↦ ?_)
    have hA_coe : (A : E →ₗ[ℝ] E) = (1 / 2 : ℝ) • LinearMap.id := by ext x; simp [A, A_lin]
    have hdet : |(LinearMap.det (A : E →ₗ[ℝ] E))⁻¹| = (2 : ℝ) ^ d := by
      have hhalf : ((1 / 2 : ℝ) ^ d)⁻¹ = (2 : ℝ) ^ d := by rw [← inv_pow]; norm_num
      rw [hA_coe, LinearMap.det_smul, LinearMap.det_id, mul_one, hhalf,
        abs_of_pos (pow_pos two_pos d)]
    have hsymm : A.symm (y - 0) = (2 : ℝ) • y := by
      apply A.injective
      change (1 / 2 : ℝ) • A.symm (y - 0) = (1 / 2 : ℝ) • ((2 : ℝ) • y)
      have happ : (1 / 2 : ℝ) • A.symm (y - 0) = A (A.symm (y - 0)) := rfl
      rw [happ, A.apply_symm_apply, sub_zero, smul_smul]; norm_num
    rw [hdet, hsymm, ← ENNReal.ofReal_mul (pow_nonneg two_pos.le d)]
    congr 1
    have h2pow : (2 : ℝ) ^ d = Real.exp ((d : ℝ) * Real.log 2) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos two_pos, mul_comm]
    have hrpow : (2 * Real.pi) ^ (-(d : ℝ) / 2) =
        Real.exp (-(d : ℝ) / 2 * Real.log (2 * Real.pi)) := by
      rw [Real.rpow_def_of_pos (by positivity : 0 < 2 * Real.pi), mul_comm]
    have hnorm2 : -‖(2 : ℝ) • y‖ ^ 2 / 2 = -2 * ‖y‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg two_pos.le]; ring
    rw [h2pow, hrpow, hnorm2, ← Real.exp_add, ← Real.exp_add]
    congr 1
    rw [Real.log_mul two_ne_zero Real.pi_ne_zero]
    simp only [φ, Real.log_div Real.pi_ne_zero two_ne_zero]
    ring
  have hcent : IsCenteredMeasure μ := by
    rw [hμ_eq]
    exact (isCenteredMeasure_stdGaussian E).map_linearMap ((1 / 2 : ℝ) • LinearMap.id)
  have hsq_μ : ∫ x : E, ‖x‖ ^ 2 ∂μ = (1 / 4 : ℝ) * (d : ℝ) := by
    have hm_half : AEMeasurable (fun x : E ↦ (1 / 2 : ℝ) • x) (stdGaussian E) := by fun_prop
    rw [hμ_eq, integral_map (f := fun x : E ↦ ‖x‖ ^ 2) hm_half
      (continuous_norm.pow 2).aestronglyMeasurable]
    have hpull : (fun x : E ↦ ‖(1 / 2 : ℝ) • x‖ ^ 2) = fun x : E ↦ (1 / 4 : ℝ) * ‖x‖ ^ 2 := by
      ext x; rw [norm_smul, Real.norm_of_nonneg (by positivity)]; ring
    change ∫ x : E, ‖(1 / 2 : ℝ) • x‖ ^ 2 ∂(stdGaussian E) = (1 / 4 : ℝ) * (d : ℝ)
    rw [hpull, integral_const_mul, (isProbIsotropicMeasure_stdGaussian E).integral_norm_sq]
  have hnot_iso : ¬ IsProbIsotropicMeasure μ := fun hiso ↦ by
    have hd_eq := hsq_μ.symm.trans hiso.integral_norm_sq
    have hd_pos' : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
    linarith
  have hne_std : μ ≠ stdGaussian E := fun heq ↦
    hnot_iso (heq ▸ isProbIsotropicMeasure_stdGaussian E)
  exact ⟨φ, hφ_cd, hhess, hcent, hnot_iso, hne_std⟩

/-- **Sharpness of uniform convexity ($\nabla^2 \varphi \ge \mathrm{Id}$)**: on any nontrivial
finite-dimensional real inner product space $E$, there exists a log-concave, centered,
probabilistically isotropic probability measure $\mu$ on $E$ (obtained by transporting
`MeasureTheory.centeredExpMeasure`) such that $\mu \ne \mathrm{stdGaussian}\,E$. -/
theorem exists_logConcave_probIsotropic_ne_stdGaussian :
    ∃ μ : Measure E, IsLogConcaveMeasure μ ∧ IsProbIsotropicMeasure μ ∧ μ ≠ stdGaussian E := by
  set d := Module.finrank ℝ E
  have hd_pos : 0 < d := Module.finrank_pos
  let e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] E := (stdOrthonormalBasis ℝ E).repr.symm
  let ec : EuclideanSpace ℝ (Fin d) →L[ℝ] E :=
    e.toContinuousLinearEquiv.toContinuousLinearMap
  let μ : Measure E := (centeredExpMeasure d).map e
  have hm_ae : AEMeasurable e (centeredExpMeasure d) := e.continuous.measurable.aemeasurable
  have hlc : IsLogConcaveMeasure μ := by
    obtain ⟨hprob, f, hf_meas, hf_lc, hcf⟩ :=
      (isLogConcaveMeasure_def _).mp (isLogConcaveMeasure_centeredExpMeasure d)
    rw [isLogConcaveMeasure_def]
    refine ⟨(Measure.isProbabilityMeasure_map_iff hm_ae).mpr hprob,
      fun x ↦ f (e.symm x), hf_meas.comp e.symm.continuous.measurable,
      TauCeti.logConcave_def.mpr fun x y a b ha hb hab ↦ ?_, ?_⟩
    · simp only [map_add, map_smul]; exact hf_lc.rpow_mul_rpow_le ha hb hab
    · let me : EuclideanSpace ℝ (Fin d) ≃ᵐ E :=
        e.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
      have hcoe : (e : EuclideanSpace ℝ (Fin d) → E) = me := rfl
      change (centeredExpMeasure d).map e = _
      rw [hcf, hcoe, MeasurableEquiv.map_withDensity]
      simp only [me, Homeomorph.toMeasurableEquiv_coe, Homeomorph.toMeasurableEquiv_symm_coe,
        ContinuousLinearEquiv.coe_toHomeomorph, LinearIsometryEquiv.coe_toContinuousLinearEquiv]
      rw [e.measurePreserving.map_eq]
      rfl
  have hiso : IsProbIsotropicMeasure μ := by
    obtain ⟨hc, hm2, hsec⟩ :=
      (isProbIsotropicMeasure_def _).mp (isProbIsotropicMeasure_centeredExpMeasure d)
    have hcent_μ : IsCenteredMeasure μ := by
      refine ⟨(Measure.isProbabilityMeasure_map_iff hm_ae).mpr hc.isProbabilityMeasure,
        (integrable_map_measure aestronglyMeasurable_id hm_ae).mpr
          (ec.integrable_comp hc.integrable_id), ?_⟩
      rw [show (∫ x : E, x ∂μ) = ∫ x : E, id x ∂((centeredExpMeasure d).map e) from rfl,
        integral_map (f := id) hm_ae aestronglyMeasurable_id]
      simpa [ec, hc.integral_id] using ec.integral_comp_comm hc.integrable_id
    rw [isProbIsotropicMeasure_def]
    refine ⟨hcent_μ, (memLp_map_measure_iff aestronglyMeasurable_id hm_ae).mpr
      (hm2.continuousLinearMap_comp ec), fun v ↦ ?_⟩
    rw [show μ = (centeredExpMeasure d).map e from rfl,
      integral_map (f := fun x : E ↦ ⟪x, v⟫_ℝ ^ 2) hm_ae
        ((continuous_id.inner continuous_const).pow 2).aestronglyMeasurable]
    have hcomp : (fun y ↦ ⟪e y, v⟫_ℝ ^ 2) = fun y ↦ ⟪y, e.symm v⟫_ℝ ^ 2 := by
      ext y; rw [e.inner_map_eq_flip]
    rw [hcomp, hsec (e.symm v), e.symm.norm_map]
  have hvar_μ : variance (fun x : E ↦ ‖x‖ ^ 2) μ = 8 * (d : ℝ) := by
    rw [show μ = (centeredExpMeasure d).map e from rfl,
      variance_map (X := fun x : E ↦ ‖x‖ ^ 2)
        (continuous_norm.pow 2).measurable.aemeasurable hm_ae]
    have hcomp : ((fun x : E ↦ ‖x‖ ^ 2) ∘ e) = fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2 := by
      ext y; simp [e.norm_map]
    rw [hcomp, variance_norm_sq_centeredExpMeasure]
  have hvar_std : variance (fun x : E ↦ ‖x‖ ^ 2) (stdGaussian E) = 2 * (d : ℝ) := by
    have hv := variance_norm_sq_linearMap_stdGaussian (LinearMap.id : E →ₗ[ℝ] E)
    have hadj : LinearMap.adjoint (LinearMap.id : E →ₗ[ℝ] E) ∘ₗ LinearMap.id = LinearMap.id := by
      apply LinearMap.ext; intro u; apply ext_inner_right ℝ; intro v
      rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left]; rfl
    simpa [hadj, d] using hv
  have hne : μ ≠ stdGaussian E := fun heq ↦ by
    have hveq : 8 * (d : ℝ) = 2 * (d : ℝ) := hvar_μ.symm.trans (heq ▸ hvar_std)
    have hd_pos' : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
    linarith
  exact ⟨μ, hlc, hiso, hne⟩

end SharpnessWitnesses

end Papers.arxiv_2405_01441
