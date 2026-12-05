module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suliang Si, "Increasing stability in the
   n-dimensional inverse source problem with multi-frequencies", arXiv:2402.15976 (v1),
   https://arxiv.org/abs/2402.15976v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_15976.RellichIdentity

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Topology.Algebra.InfiniteSum.Order
import TauCeti.Analysis.Fourier.FourierCoeffOn
import TauCeti.MeasureTheory.Function.AreaFormula.Integral

/-!
# Exterior Rellich Normal-Derivative Uniqueness on Origin-Centered Spheres

This module proves that any outgoing exterior Helmholtz solution $v$ outside $B_R \subset
\mathbb{R}^n$ ($n \ge 1$, $R > 0$, $k > 0$) with homogeneous Dirichlet trace $v = 0$ on
$\partial B_R$ has vanishing outward normal derivative $\partial_\nu v = 0$ on $\partial B_R$.
This establishes well-definedness of the exterior Helmholtz Dirichlet-to-Neumann operator
$\mathcal{B}_k$ and its agreement with $\partial_\nu u$ on $\partial B_R$ for whole-space
radiated wave fields supported inside $B_R$.

## Main declarations

* `Papers.arxiv_2402_15976.radialDeriv_eq_zero_on_sphere_of_exterior_zero`: if
  `IsExteriorHelmholtzSolution R k 0 v` holds for $R > 0$ and $k > 0$ in dimension $n \ge 1$,
  then `radialDeriv v x = 0` for every $x \in \partial B_R$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2402.15976v1`):
* `\label{u2}` and Dirichlet-to-Neumann boundary reduction (`main.tex:131-146`, `205-210`).

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2402_15976

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set
open scoped ContDiff ENNReal Real Topology

private def IsRealExteriorZero {n : ℕ} (R k : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  (∀ x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R, ContDiffAt ℝ 2 u x) ∧
    (∀ x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R, Δ u x + k ^ 2 * u x = 0) ∧
    (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) R, u x = 0) ∧
    Tendsto (fun ρ : ℝ ↦ ∫ x in Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) ρ,
      ((fderiv ℝ u x (‖x‖⁻¹ • x)) ^ 2 + k ^ 2 * u x ^ 2) ∂μHE[n - 1]) atTop (𝓝 0)

/-! ### Two-Dimensional ($n = 2$) Wirtinger and Circular-Mean Positivity -/

private def circleParam (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![Real.cos θ, Real.sin θ]

private def circleParamDeriv (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-Real.sin θ, Real.cos θ]

private lemma norm_circleParam (θ : ℝ) : ‖circleParam θ‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have h0 : circleParam θ 0 = Real.cos θ := rfl
  have h1 : circleParam θ 1 = Real.sin θ := rfl
  rw [h0, h1, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, Real.cos_sq_add_sin_sq,
    Real.sqrt_one]

private lemma norm_circleParamDeriv (θ : ℝ) : ‖circleParamDeriv θ‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have h0 : circleParamDeriv θ 0 = -Real.sin θ := rfl
  have h1 : circleParamDeriv θ 1 = Real.cos θ := rfl
  rw [h0, h1, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  have hsq : (-Real.sin θ) ^ 2 + Real.cos θ ^ 2 = 1 := by
    linear_combination Real.cos_sq_add_sin_sq θ
  rw [hsq, Real.sqrt_one]

private lemma hasDerivAt_circleParam (θ : ℝ) :
    HasDerivAt circleParam (circleParamDeriv θ) θ := by
  have heq : circleParam = fun t ↦
      Real.cos t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        Real.sin t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext t i
    fin_cases i <;> simp [circleParam]
  have hd_eq : circleParamDeriv θ =
      (-Real.sin θ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        Real.cos θ • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext i
    fin_cases i <;> simp [circleParamDeriv]
  rw [heq, hd_eq]
  exact ((Real.hasDerivAt_cos θ).smul_const _).fun_add ((Real.hasDerivAt_sin θ).smul_const _)

private lemma injOn_circleParam_Ioo : InjOn circleParam (Set.Ioo 0 (2 * Real.pi)) := by
  intro θ₁ h₁ θ₂ h₂ heq
  have hcos : Real.cos θ₁ = Real.cos θ₂ := congrArg (fun v ↦ v 0) heq
  have hsin : Real.sin θ₁ = Real.sin θ₂ := congrArg (fun v ↦ v 1) heq
  have hexp : Complex.exp ((θ₁ : ℂ) * Complex.I) = Complex.exp ((θ₂ : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
  rw [Complex.exp_eq_exp_iff_exists_int] at hexp
  rcases hexp with ⟨m, hm⟩
  have him : θ₁ = θ₂ + (m : ℝ) * (2 * Real.pi) := by
    have h := congrArg Complex.im hm
    simpa [mul_assoc, mul_comm, mul_left_comm] using h
  have hdiff : |θ₁ - θ₂| < 2 * Real.pi := by
    rw [abs_lt]
    constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
  have hm0 : m = 0 := by
    by_contra hm_ne
    have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm_ne
    have habs : 2 * Real.pi ≤ |θ₁ - θ₂| := by
      have heq_d : θ₁ - θ₂ = (m : ℝ) * (2 * Real.pi) := by linarith
      rw [heq_d, abs_mul, abs_of_pos (mul_pos two_pos Real.pi_pos)]
      nlinarith [Real.pi_pos]
    linarith
  subst hm0
  simp only [Int.cast_zero, zero_mul, add_zero] at him
  exact him

private lemma image_circleParam_Ioo :
    circleParam '' Set.Ioo 0 (2 * Real.pi) =
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 \ {circleParam 0} := by
  ext y
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    refine ⟨mem_sphere_zero_iff_norm.mpr (norm_circleParam θ), ?_⟩
    intro h0
    have hcos : Real.cos θ = 1 := by
      have := congrArg (fun v ↦ v 0) h0
      simpa [circleParam] using this
    have hsin : Real.sin θ = 0 := by
      have := congrArg (fun v ↦ v 1) h0
      simpa [circleParam] using this
    have hexp : Complex.exp ((θ : ℂ) * Complex.I) = Complex.exp (0 : ℂ) := by
      rw [Complex.exp_mul_I, Complex.exp_zero]
      have hc : Complex.cos (θ : ℂ) = 1 := by exact_mod_cast hcos
      have hs : Complex.sin (θ : ℂ) = 0 := by exact_mod_cast hsin
      rw [hc, hs]; simp
    rw [Complex.exp_eq_exp_iff_exists_int] at hexp
    rcases hexp with ⟨m, hm⟩
    have him : θ = (m : ℝ) * (2 * Real.pi) := by
      have h := congrArg Complex.im hm
      simpa [mul_assoc, mul_comm, mul_left_comm] using h
    rcases lt_trichotomy m 0 with hm_neg | rfl | hm_pos
    · have hm_le : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm_neg
      nlinarith [hθ.1, Real.pi_pos]
    · simp at him; linarith [hθ.1]
    · have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
      nlinarith [hθ.2, Real.pi_pos]
  · rintro ⟨hy_sph, hy_ne⟩
    have hy_norm : ‖y‖ = 1 := mem_sphere_zero_iff_norm.mp hy_sph
    let z : ℂ := (y 0 : ℂ) + (y 1 : ℂ) * Complex.I
    have hz_re : z.re = y 0 := by simp [z]
    have hz_im : z.im = y 1 := by simp [z]
    have hz_norm : ‖z‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_apply, hz_re, hz_im]
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two] at hy_norm
      simpa [Real.norm_eq_abs, sq_abs, sq] using hy_norm
    have hz_ne_one : z ≠ 1 := by
      intro hz1
      apply hy_ne
      ext i
      fin_cases i
      · have := congrArg Complex.re hz1
        simpa [hz_re, circleParam] using this
      · have := congrArg Complex.im hz1
        simpa [hz_im, circleParam] using this
    have hz_ne_zero : z ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hz_norm; norm_num at hz_norm
    have hcos_arg : Real.cos z.arg = y 0 := by
      have h := Complex.cos_arg hz_ne_zero
      rwa [hz_re, hz_norm, div_one] at h
    have hsin_arg : Real.sin z.arg = y 1 := by
      have h := Complex.sin_arg z
      rwa [hz_im, hz_norm, div_one] at h
    have harg_ne_zero : z.arg ≠ 0 := by
      intro ha0
      rw [Complex.arg_eq_zero_iff] at ha0
      have hy0_nn : 0 ≤ y 0 := by linarith [ha0.1, hz_re]
      have hy1_zero : y 1 = 0 := by linarith [ha0.2, hz_im]
      have hy0_one : y 0 = 1 := by
        have hsq : y 0 ^ 2 + y 1 ^ 2 = 1 := by
          have h := congrArg (· ^ 2) hz_norm
          rw [Complex.sq_norm, Complex.normSq_apply, hz_re, hz_im] at h
          linarith
        rw [hy1_zero] at hsq
        nlinarith
      apply hz_ne_one
      apply Complex.ext <;> simp [z, hy0_one, hy1_zero]
    rcases lt_or_gt_of_ne harg_ne_zero with hneg | hpos
    · refine ⟨z.arg + 2 * Real.pi, ?_, ?_⟩
      · constructor
        · linarith [Complex.neg_pi_lt_arg z, Real.pi_pos]
        · linarith
      · ext i
        fin_cases i
        · change Real.cos (z.arg + 2 * Real.pi) = y 0
          rw [Real.cos_add_two_pi, hcos_arg]
        · change Real.sin (z.arg + 2 * Real.pi) = y 1
          rw [Real.sin_add_two_pi, hsin_arg]
    · refine ⟨z.arg, ⟨hpos, ?_⟩, ?_⟩
      · linarith [Complex.arg_le_pi z, Real.pi_pos]
      · ext i
        fin_cases i
        · exact hcos_arg
        · exact hsin_arg

private lemma setIntegral_sphere_dim_two_eq_Ioo {r : ℝ} (hr : 0 < r)
    {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg : ContinuousOn g (Metric.sphere 0 r)) :
    ∫ x in Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) r, g x ∂μHE[1] =
      r * ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), g (r • circleParam θ) := by
  let E2 := EuclideanSpace ℝ (Fin 2)
  rw [TauCeti.setIntegral_sphere_eq_smul_setIntegral_sphere_zero_one 1 (0 : E2) hr g,
    pow_one, smul_eq_mul]
  congr 1
  simp only [zero_add]
  have hg1 : ContinuousOn (fun u : E2 ↦ g (r • u)) (Metric.sphere 0 1) :=
    hg.comp (continuous_const_smul r).continuousOn fun u hu ↦ by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg hr.le,
        mem_sphere_zero_iff_norm.mp hu, mul_one]
  have hint1 : IntegrableOn (fun u : E2 ↦ g (r • u)) (Metric.sphere 0 1) μHE[1] :=
    integrableOn_sphere_of_continuousOn (n := 2) zero_lt_one hg1
  have hnull_pt : (μHE[1] : Measure E2) {circleParam 0} = 0 := by
    rcases Measure.euclideanHausdorffMeasure_zero_or_top zero_lt_one
      ({circleParam 0} : Set E2) with h | h
    · exact h
    · exfalso
      rw [Measure.euclideanHausdorffMeasure_zero, Measure.hausdorffMeasure_zero_singleton] at h
      exact ENNReal.one_ne_top h
  have hunion : Metric.sphere (0 : E2) 1 =
      (Metric.sphere (0 : E2) 1 \ {circleParam 0}) ∪ {circleParam 0} := by
    ext x
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
    by_cases hx : x = circleParam 0
    · subst hx
      exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ mem_sphere_zero_iff_norm.mpr (norm_circleParam 0)⟩
    · exact ⟨fun h ↦ Or.inl ⟨h, hx⟩, fun h ↦ h.resolve_right hx |>.1⟩
  have hdisj : Disjoint (Metric.sphere (0 : E2) 1 \ {circleParam 0}) {circleParam 0} :=
    Set.disjoint_sdiff_left
  rw [hunion, setIntegral_union hdisj (measurableSet_singleton _)
    (hint1.mono_set Set.sdiff_subset)
    (hint1.mono_set (Set.singleton_subset_iff.mpr
      (mem_sphere_zero_iff_norm.mpr (norm_circleParam 0)))),
    setIntegral_measure_zero _ hnull_pt, add_zero, ← image_circleParam_Ioo]
  have hd : ∀ θ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi), DifferentiableAt ℝ circleParam θ :=
    fun θ _ ↦ (hasDerivAt_circleParam θ).differentiableAt
  have hinj_fd : ∀ θ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi),
      Function.Injective (fderiv ℝ circleParam θ) := by
    intro θ _ a b hab
    rw [← toSpanSingleton_deriv, (hasDerivAt_circleParam θ).deriv] at hab
    have hne : circleParamDeriv θ ≠ 0 := by
      intro h0
      have := norm_circleParamDeriv θ
      rw [h0, norm_zero] at this
      norm_num at this
    exact smul_left_injective ℝ hne hab
  have hdet1 : ∀ θ : ℝ, (fderiv ℝ circleParam θ).normDet = 1 := by
    intro θ
    have hlin : (fderiv ℝ circleParam θ : ℝ →ₗ[ℝ] E2) =
        (LinearIsometry.toSpanSingleton ℝ E2 (norm_circleParamDeriv θ)).toLinearMap := by
      ext t
      rw [← toSpanSingleton_deriv, (hasDerivAt_circleParam θ).deriv]
      rfl
    rw [hlin, LinearIsometry.normDet_eq_one]
  have harea := TauCeti.integral_image_eq_integral_normDet_fderiv_smul measurableSet_Ioo hd hinj_fd
    injOn_circleParam_Ioo (fun u ↦ g (r • u))
  rw [Module.finrank_self] at harea
  rw [harea]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
  rw [hdet1 θ, one_smul]

private lemma wirtinger_Ioo_two_pi {g : ℝ → ℝ}
    (hg : ContDiff ℝ 1 g) (hper : Function.Periodic g (2 * Real.pi))
    (hmean : ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), g θ = 0) :
    (∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), g θ ^ 2) ≤
      ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), (deriv g θ) ^ 2 := by
  let T : ℝ := 2 * Real.pi
  have hT_pos : 0 < T := mul_pos two_pos Real.pi_pos
  have : Fact (0 < T) := ⟨hT_pos⟩
  have h0T : (0 : ℝ) < 0 + T := lt_add_of_pos_right 0 hT_pos
  let f : ℝ → ℂ := fun θ ↦ (g θ : ℂ)
  have hf_c1 : ContDiff ℝ 1 f := Complex.ofRealCLM.contDiff.comp hg
  have hf_per : Function.Periodic f T := fun θ ↦ congrArg Complex.ofReal (hper θ)
  have hdf_eq : iteratedDeriv 1 f = fun θ ↦ Complex.ofReal (deriv g θ) := by
    ext θ
    rw [iteratedDeriv_one]
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ
      (hg.differentiable one_ne_zero θ).hasDerivAt).deriv
  have hf_L2 : MemLp f 2 (volume.restrict (Set.Ioc 0 (0 + T))) := by
    have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) (0 + T))) :=
      ⟨by simp [Real.volume_Ioc, ENNReal.ofReal_lt_top]⟩
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 0 + T)).bddAbove_image
      hf_c1.continuous.norm.continuousOn
    exact MemLp.of_bound
      (hf_c1.continuous.continuousOn.aestronglyMeasurable measurableSet_Ioc) B
      ((ae_restrict_mem measurableSet_Ioc).mono fun θ hθ ↦
        hB ⟨θ, Set.Ioc_subset_Icc_self hθ, rfl⟩)
  let df : ℝ → ℂ := iteratedDeriv 1 f
  have hdf_cont : Continuous df := by
    dsimp only [df]
    rw [hdf_eq]
    exact Complex.continuous_ofReal.comp (hg.continuous_deriv le_rfl)
  have hdf_L2 : MemLp df 2 (volume.restrict (Set.Ioc 0 (0 + T))) := by
    have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) (0 + T))) :=
      ⟨by simp [Real.volume_Ioc, ENNReal.ofReal_lt_top]⟩
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 0 + T)).bddAbove_image
      hdf_cont.norm.continuousOn
    exact MemLp.of_bound
      (hdf_cont.continuousOn.aestronglyMeasurable measurableSet_Ioc) B
      ((ae_restrict_mem measurableSet_Ioc).mono fun θ hθ ↦
        hB ⟨θ, Set.Ioc_subset_Icc_self hθ, rfl⟩)
  have hsum_f := hasSum_sq_fourierCoeffOn h0T hf_L2
  have hsum_df := hasSum_sq_fourierCoeffOn h0T hdf_L2
  have hcoeff0 : fourierCoeffOn h0T f 0 = 0 := by
    rw [fourierCoeffOn_eq_integral]
    simp only [neg_zero, fourier_zero, one_smul]
    rw [intervalIntegral.integral_of_le h0T.le, zero_add,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have hc : ∫ x in Set.Ioo 0 T, (g x : ℂ) = ((∫ x in Set.Ioo 0 T, g x : ℝ) : ℂ) :=
      integral_complex_ofReal
    dsimp only [f]
    rw [hc, hmean, Complex.ofReal_zero, smul_zero]
  have hterm_le : ∀ m : ℤ,
      ‖fourierCoeffOn h0T f m‖ ^ 2 ≤ ‖fourierCoeffOn h0T df m‖ ^ 2 := by
    intro m
    rcases eq_or_ne m 0 with rfl | hm
    · rw [hcoeff0]; simp
    · have hrec := TauCeti.fourierCoeffOn_iteratedDeriv (T := T) hf_c1 hf_per 0 m le_rfl
      have hfactor : ‖(2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) / (T : ℂ)) ^ 1‖ = |(m : ℝ)| := by
        have hT_ne : (2 * (Real.pi : ℂ)) ≠ 0 := by
          exact_mod_cast hT_pos.ne'
        have hsimp : 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) / (T : ℂ) =
            Complex.I * (m : ℂ) := by
          dsimp only [T]; push_cast; field_simp [hT_ne]
        rw [pow_one, hsimp, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]
      dsimp only [df]
      rw [hrec, norm_mul, hfactor, mul_pow]
      have hm1 : (1 : ℝ) ≤ |(m : ℝ)| ^ 2 := by
        have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
        nlinarith
      nlinarith [sq_nonneg ‖fourierCoeffOn h0T f m‖]
  have hle_sum := hasSum_le hterm_le hsum_f hsum_df
  simp only [zero_add, sub_zero, smul_eq_mul] at hle_sum
  have hle_ivl : (∫ x in (0 : ℝ)..T, ‖f x‖ ^ 2) ≤ ∫ x in (0 : ℝ)..T, ‖df x‖ ^ 2 :=
    le_of_mul_le_mul_left hle_sum (inv_pos.mpr hT_pos)
  rw [intervalIntegral.integral_of_le hT_pos.le, intervalIntegral.integral_of_le hT_pos.le,
    MeasureTheory.integral_Ioc_eq_integral_Ioo,
    MeasureTheory.integral_Ioc_eq_integral_Ioo] at hle_ivl
  have hnorm_f : ∀ θ : ℝ, ‖f θ‖ ^ 2 = g θ ^ 2 := fun θ ↦ by
    simp [f, Real.norm_eq_abs, sq_abs]
  have hnorm_df : ∀ θ : ℝ, ‖df θ‖ ^ 2 = (deriv g θ) ^ 2 := fun θ ↦ by
    have hθ := congrFun hdf_eq θ
    dsimp only [df]
    rw [hθ]
    simp [Real.norm_eq_abs, sq_abs]
  simpa [hnorm_f, hnorm_df, T] using hle_ivl

private lemma setIntegral_annulus_dim_two_eq_Ioo {R s : ℝ} (hR : 0 < R) (hRs : R < s)
    {h : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hh : ContinuousOn h
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) s \
        Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R)) :
    ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) s \
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R, h x =
      ∫ r in Set.Ioo R s,
        r * ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), h (r • circleParam θ) := by
  let E2 := EuclideanSpace ℝ (Fin 2)
  have hs_pos : 0 < s := hR.trans hRs
  let A : Set E2 := Metric.ball (0 : E2) s \ Metric.closedBall (0 : E2) R
  have hA_meas : MeasurableSet A := measurableSet_ball.diff measurableSet_closedBall
  have hA_sub : A ⊆ Metric.closedBall (0 : E2) s \ Metric.ball (0 : E2) R :=
    fun x hx ↦ ⟨Metric.ball_subset_closedBall hx.1,
      fun hb ↦ hx.2 (Metric.ball_subset_closedBall hb)⟩
  obtain ⟨B, hB⟩ :=
    ((isCompact_closedBall (0 : E2) s).diff Metric.isOpen_ball).bddAbove_image hh.norm
  have hA_int : IntegrableOn (A.indicator h) (Metric.ball 0 s) volume := by
    have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : E2) s)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    have hmeas_A : AEStronglyMeasurable h (volume.restrict A) :=
      (hh.mono hA_sub).aestronglyMeasurable hA_meas
    have hmeas : AEStronglyMeasurable (A.indicator h)
        (volume.restrict (Metric.ball (0 : E2) s)) :=
      ((aestronglyMeasurable_indicator_iff hA_meas).mpr hmeas_A).restrict
    refine Integrable.of_bound hmeas (max B 0) (ae_of_all _ fun x ↦ ?_)
    by_cases hxA : x ∈ A
    · rw [Set.indicator_of_mem hxA]
      exact (hB ⟨x, hA_sub hxA, rfl⟩).trans (le_max_left B 0)
    · rw [Set.indicator_of_notMem hxA, norm_zero]
      exact le_max_right B 0
  have hball_inter : Metric.ball (0 : E2) s ∩ A = A :=
    Set.inter_eq_self_of_subset_right Set.sdiff_subset
  have hlhs : ∫ x in A, h x = ∫ x in Metric.ball (0 : E2) s, A.indicator h x := by
    rw [setIntegral_indicator hA_meas, hball_inter]
  rw [hlhs, TauCeti.setIntegral_ball_zero_eq_integral_Ioo hA_int, finrank_euclideanSpace_fin]
  let σ := (volume : Measure E2).toSphere
  let ψ : ℝ → ℝ := fun r ↦
    r ^ (2 - 1) • ∫ θ' : Metric.sphere (0 : E2) 1, A.indicator h (r • (θ' : E2)) ∂σ
  have hind_ψ : Set.EqOn ψ ((Set.Ioo R s).indicator ψ) (Set.Ioo 0 s) := by
    intro r hr
    by_cases hr_in : r ∈ Set.Ioo R s
    · exact (Set.indicator_of_mem hr_in ψ).symm
    · rw [Set.indicator_of_notMem hr_in]
      have hr_le : r ≤ R := not_lt.mp fun hgt ↦ hr_in ⟨hgt, hr.2⟩
      have h0 : ∀ θ' : Metric.sphere (0 : E2) 1, A.indicator h (r • (θ' : E2)) = 0 := by
        intro θ'
        have hnotA : r • (θ' : E2) ∉ A := by
          intro hm
          apply hm.2
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr.1.le,
            mem_sphere_zero_iff_norm.mp θ'.2, mul_one]
          exact hr_le
        exact Set.indicator_of_notMem hnotA h
      simp [ψ, h0]
  have hIoo_inter : Set.Ioo (0 : ℝ) s ∩ Set.Ioo R s = Set.Ioo R s :=
    Set.inter_eq_self_of_subset_right fun r hr ↦ ⟨hR.trans hr.1, hr.2⟩
  change ∫ r in Set.Ioo 0 s, ψ r = _
  rw [setIntegral_congr_fun measurableSet_Ioo hind_ψ, setIntegral_indicator measurableSet_Ioo,
    hIoo_inter]
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
  have hr_pos : 0 < r := hR.trans hr.1
  have hmemA : ∀ θ' : Metric.sphere (0 : E2) 1, r • (θ' : E2) ∈ A := by
    intro θ'
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hr_pos.le,
        mem_sphere_zero_iff_norm.mp θ'.2, mul_one]
      exact hr.2
    · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr_pos.le,
        mem_sphere_zero_iff_norm.mp θ'.2, mul_one]
      exact not_le_of_gt hr.1
  have hω_eq : (∫ θ' : Metric.sphere (0 : E2) 1, A.indicator h (r • (θ' : E2)) ∂σ) =
      ∫ θ' : Metric.sphere (0 : E2) 1, h (r • (θ' : E2)) ∂σ := by
    refine integral_congr_ae (ae_of_all _ fun θ' ↦ Set.indicator_of_mem (hmemA θ') h)
  have hcont_sph : ContinuousOn h (Metric.sphere (0 : E2) r) :=
    hh.mono fun x hx ↦
      ⟨by rw [mem_closedBall_zero_iff, mem_sphere_zero_iff_norm.mp hx]; exact hr.2.le,
       by rw [Metric.mem_ball, dist_zero_right, mem_sphere_zero_iff_norm.mp hx]
          exact not_lt_of_ge hr.1.le⟩
  dsimp only [ψ]
  rw [hω_eq, smul_eq_mul, ← setIntegral_sphere_eq_toSphere hr_pos h,
    setIntegral_sphere_dim_two_eq_Ioo hr_pos hcont_sph]

private lemma sq_integral_Ioo_two_pi_le {g : ℝ → ℝ}
    (hg : Continuous g) :
    (∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), g θ) ^ 2 ≤
      (2 * Real.pi) * ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), g θ ^ 2 := by
  let S : Set ℝ := Set.Ioo 0 (2 * Real.pi)
  have h2pi_pos : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  have : IsFiniteMeasure (volume.restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ]; dsimp [S]; rw [Real.volume_Ioo]
        exact ENNReal.ofReal_lt_top⟩
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).bddAbove_image
    hg.norm.continuousOn
  have hg_int : IntegrableOn g S volume :=
    Integrable.of_bound hg.aestronglyMeasurable B
      ((ae_restrict_mem measurableSet_Ioo).mono fun θ hθ ↦ hB ⟨θ, ⟨hθ.1.le, hθ.2.le⟩, rfl⟩)
  obtain ⟨B2, hB2⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).bddAbove_image
    (hg.pow 2).norm.continuousOn
  have hg2_int : IntegrableOn (fun θ ↦ g θ ^ 2) S volume :=
    Integrable.of_bound (hg.pow 2).aestronglyMeasurable B2
      ((ae_restrict_mem measurableSet_Ioo).mono fun θ hθ ↦ hB2 ⟨θ, ⟨hθ.1.le, hθ.2.le⟩, rfl⟩)
  let c : ℝ := (2 * Real.pi)⁻¹ * ∫ θ in S, g θ
  have hnonneg : 0 ≤ ∫ θ in S, (g θ - c) ^ 2 :=
    setIntegral_nonneg measurableSet_Ioo fun θ _ ↦ sq_nonneg _
  have hexp : ∀ θ : ℝ, (g θ - c) ^ 2 = (g θ ^ 2 - 2 * c * g θ) + c ^ 2 := fun θ ↦ by ring
  simp_rw [hexp] at hnonneg
  have hc_int : IntegrableOn (fun _ : ℝ ↦ c ^ 2) S volume := integrable_const _
  have hsub_int : IntegrableOn (fun θ ↦ g θ ^ 2 - 2 * c * g θ) S volume :=
    hg2_int.sub (hg_int.const_mul (2 * c))
  rw [integral_add hsub_int hc_int,
    integral_sub hg2_int (hg_int.const_mul (2 * c)), integral_const_mul,
    MeasureTheory.integral_const, Measure.real, Measure.restrict_apply_univ,
    Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal h2pi_pos.le, smul_eq_mul] at hnonneg
  have hcalc : (2 * Real.pi) * (-2 * c * (∫ θ in S, g θ) + 2 * Real.pi * c ^ 2) =
      -(∫ θ in S, g θ) ^ 2 := by
    dsimp only [c]
    field_simp [h2pi_pos.ne']
    ring
  nlinarith [hnonneg, hcalc, Real.pi_pos]

private lemma circularMean_eq_zero_dim_two {R k : ℝ} (hR : 0 < R) (hk : 0 < k)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : IsRealExteriorZero R k u) :
    ∀ r > R, ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), u (r • circleParam θ) = 0 := by
  rcases hu with ⟨hu_c2, hu_pde, hu_bd, hu_rad⟩
  let E2 := EuclideanSpace ℝ (Fin 2)
  have hc_cp : Continuous circleParam :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_circleParam t).continuousAt
  let m : ℝ → ℝ := fun r ↦ ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), u (r • circleParam θ)
  let p : ℝ → ℝ := fun r ↦
    r * ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), fderiv ℝ u (r • circleParam θ) (circleParam θ)
  -- Differentiate `m` under the integral sign at any `r > R`.
  have hm_deriv : ∀ r > R, HasDerivAt m (p r / r) r := by
    intro r hr
    have hr_pos : 0 < r := hR.trans hr
    let δ : ℝ := (r - R) / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have hcomp_ann : IsCompact (Metric.closedBall (0 : E2) (r + δ) \
        Metric.ball (0 : E2) (r - δ)) :=
      (isCompact_closedBall 0 (r + δ)).diff Metric.isOpen_ball
    have hdu_cont : ContinuousOn (fun x : E2 ↦ ‖fderiv ℝ u x‖)
        (Metric.closedBall (0 : E2) (r + δ) \ Metric.ball (0 : E2) (r - δ)) := by
      intro x hx
      have hxb : x ∉ Metric.ball (0 : E2) R := by
        intro h
        have hlt : ‖x‖ < R := by simpa using Metric.mem_ball.mp h
        have hge : r - δ ≤ ‖x‖ := by
          have hn := hx.2
          rw [Metric.mem_ball, dist_zero_right] at hn
          linarith
        dsimp [δ] at hge
        linarith
      exact (((hu_c2 x hxb).fderiv_right (m := 0) (by norm_num)).continuousAt.norm)
        |>.continuousWithinAt
    obtain ⟨B, hB⟩ := hcomp_ann.bddAbove_image hdu_cont
    let bound : ℝ → ℝ := fun _ ↦ max B 0
    have hF_meas : ∀ᶠ s in 𝓝 r, AEStronglyMeasurable (fun θ ↦ u (s • circleParam θ))
        (volume.restrict (Set.Ioo 0 (2 * Real.pi))) := by
      filter_upwards [Metric.ball_mem_nhds r hδ] with s hs
      rw [Metric.mem_ball, Real.dist_eq] at hs
      have hs_gt : R < s := by dsimp [δ] at hs; linarith [abs_lt.mp hs |>.1]
      have hcont_s : Continuous fun θ : ℝ ↦ u (s • circleParam θ) := by
        rw [continuous_iff_continuousAt]
        intro θ
        have hxb : s • circleParam θ ∉ Metric.ball (0 : E2) R := by
          rw [Metric.mem_ball, dist_zero_right, norm_smul, norm_circleParam, mul_one,
            Real.norm_of_nonneg (hR.trans hs_gt).le]
          exact not_lt_of_ge hs_gt.le
        exact ContinuousAt.comp (f := fun t ↦ s • circleParam t) (hu_c2 _ hxb).continuousAt
          (((continuous_const_smul s).comp hc_cp).continuousAt)
      exact hcont_s.aestronglyMeasurable
    have hcont_r : Continuous fun θ : ℝ ↦ u (r • circleParam θ) := by
      rw [continuous_iff_continuousAt]
      intro θ
      have hxb : r • circleParam θ ∉ Metric.ball (0 : E2) R := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, norm_circleParam, mul_one,
          Real.norm_of_nonneg hr_pos.le]
        exact not_lt_of_ge hr.le
      exact ContinuousAt.comp (f := fun t ↦ r • circleParam t) (hu_c2 _ hxb).continuousAt
        (((continuous_const_smul r).comp hc_cp).continuousAt)
    have hF_int : Integrable (fun θ ↦ u (r • circleParam θ))
        (volume.restrict (Set.Ioo 0 (2 * Real.pi))) := by
      have : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi))) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
      obtain ⟨C₀, hC₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).bddAbove_image
        hcont_r.norm.continuousOn
      exact Integrable.of_bound hcont_r.aestronglyMeasurable C₀
        ((ae_restrict_mem measurableSet_Ioo).mono fun θ hθ ↦
          hC₀ ⟨θ, ⟨hθ.1.le, hθ.2.le⟩, rfl⟩)
    have hF'_meas : AEStronglyMeasurable
        (fun θ ↦ fderiv ℝ u (r • circleParam θ) (circleParam θ))
        (volume.restrict (Set.Ioo 0 (2 * Real.pi))) := by
      have hcont : Continuous fun θ : ℝ ↦ fderiv ℝ u (r • circleParam θ) (circleParam θ) := by
        rw [continuous_iff_continuousAt]
        intro θ
        have hxb : r • circleParam θ ∉ Metric.ball (0 : E2) R := by
          rw [Metric.mem_ball, dist_zero_right, norm_smul, norm_circleParam, mul_one,
            Real.norm_of_nonneg hr_pos.le]
          exact not_lt_of_ge hr.le
        exact (ContinuousAt.comp (f := fun t ↦ r • circleParam t)
          ((hu_c2 _ hxb).fderiv_right (m := 0) (by norm_num)).continuousAt
          (((continuous_const_smul r).comp hc_cp).continuousAt)).clm_apply hc_cp.continuousAt
      exact hcont.aestronglyMeasurable
    have h_bound : ∀ᵐ θ ∂volume.restrict (Set.Ioo 0 (2 * Real.pi)),
        ∀ s ∈ Metric.ball r δ,
          ‖fderiv ℝ u (s • circleParam θ) (circleParam θ)‖ ≤ bound θ := by
      refine ae_of_all _ fun θ s hs ↦ ?_
      rw [Metric.mem_ball, Real.dist_eq] at hs
      have hs_pos : 0 < s := by dsimp [δ] at hs; linarith [abs_lt.mp hs |>.1]
      have hmem : s • circleParam θ ∈
          Metric.closedBall (0 : E2) (r + δ) \ Metric.ball (0 : E2) (r - δ) := by
        refine ⟨?_, ?_⟩
        · rw [mem_closedBall_zero_iff, norm_smul, norm_circleParam, mul_one,
            Real.norm_of_nonneg hs_pos.le]
          linarith [abs_lt.mp hs |>.2]
        · rw [Metric.mem_ball, dist_zero_right, norm_smul, norm_circleParam, mul_one,
            Real.norm_of_nonneg hs_pos.le]
          linarith [abs_lt.mp hs |>.1]
      calc
        ‖fderiv ℝ u (s • circleParam θ) (circleParam θ)‖ ≤
            ‖fderiv ℝ u (s • circleParam θ)‖ * ‖circleParam θ‖ :=
          ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderiv ℝ u (s • circleParam θ)‖ := by rw [norm_circleParam, mul_one]
        _ ≤ B := hB ⟨s • circleParam θ, hmem, rfl⟩
        _ ≤ bound θ := le_max_left B 0
    have hbound_int : Integrable bound (volume.restrict (Set.Ioo 0 (2 * Real.pi))) := by
      have : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi))) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
      exact integrable_const _
    have h_diff : ∀ᵐ θ ∂volume.restrict (Set.Ioo 0 (2 * Real.pi)),
        ∀ s ∈ Metric.ball r δ,
          HasDerivAt (fun t ↦ u (t • circleParam θ))
            (fderiv ℝ u (s • circleParam θ) (circleParam θ)) s := by
      refine ae_of_all _ fun θ s hs ↦ ?_
      rw [Metric.mem_ball, Real.dist_eq] at hs
      have hs_gt : R < s := by dsimp [δ] at hs; linarith [abs_lt.mp hs |>.1]
      have hxb : s • circleParam θ ∉ Metric.ball (0 : E2) R := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, norm_circleParam, mul_one,
          Real.norm_of_nonneg (hR.trans hs_gt).le]
        exact not_lt_of_ge hs_gt.le
      have hd_u := ((hu_c2 _ hxb).differentiableAt (by norm_num)).hasFDerivAt
      have hsm : HasDerivAt (fun t : ℝ ↦ t • circleParam θ) (circleParam θ) s := by
        simpa using (hasDerivAt_id s).smul_const (circleParam θ)
      exact hd_u.comp_hasDerivAt s hsm
    have hd_m := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds r hδ) hF_meas hF_int hF'_meas h_bound hbound_int h_diff).2
    have hp_div : p r / r =
        ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), fderiv ℝ u (r • circleParam θ) (circleParam θ) :=
      mul_div_cancel_left₀ _ hr_pos.ne'
    rwa [hp_div]
  -- Globally continuous extension `m_ext` coinciding with `m` on `[R, +∞)`.
  let U : ℝ × ℝ → ℝ := fun q ↦ u (max q.1 R • circleParam q.2)
  have hU_cont : Continuous U := by
    rw [continuous_iff_continuousAt]
    intro q
    have hxb : max q.1 R • circleParam q.2 ∉ Metric.ball (0 : E2) R := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, norm_circleParam, mul_one,
        Real.norm_of_nonneg (hR.le.trans (le_max_right q.1 R))]
      exact not_lt_of_ge (le_max_right q.1 R)
    have hsm : Continuous (fun q' : ℝ × ℝ ↦ max q'.1 R • circleParam q'.2) :=
      continuous_smul.comp ((continuous_fst.max continuous_const).prodMk
        (hc_cp.comp continuous_snd))
    exact ContinuousAt.comp (f := fun q' : ℝ × ℝ ↦ max q'.1 R • circleParam q'.2)
      (hu_c2 _ hxb).continuousAt hsm.continuousAt
  let m_ext : ℝ → ℝ := fun s ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), U (s, θ)
  have hm_ext_cont : Continuous m_ext :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hU_cont 0 (2 * Real.pi)
  have hm_ext_eq : ∀ s ≥ R, m_ext s = m s := by
    intro s hs
    dsimp only [m_ext, m]
    rw [intervalIntegral.integral_of_le (mul_pos two_pos Real.pi_pos).le,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
    simp [U, max_eq_left hs]
  have hm_cont : ContinuousOn m (Set.Ici R) :=
    hm_ext_cont.continuousOn.congr fun s hs ↦ (hm_ext_eq s hs).symm
  -- Apply `gaussGreen_annulus` to `∇u` to get `p s = p R - k ^ 2 * ∫ t in R..s, t * m_ext t`.
  let gradField : E2 → E2 := fun x ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm fun j ↦
    fderiv ℝ u x (EuclideanSpace.single j 1)
  have hgrad_c1 : ∀ x ∉ Metric.ball (0 : E2) R, ContDiffAt ℝ 1 gradField x := by
    intro x hx
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp x
      (contDiffAt_pi.mpr fun j ↦ ?_)
    exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).contDiff.contDiffAt.comp x
      ((hu_c2 x hx).fderiv_right (m := 1) (by norm_num))
  have hp_eq_sph : ∀ s ≥ R,
      p s = ∫ x in Metric.sphere (0 : E2) s, fderiv ℝ u x (‖x‖⁻¹ • x) ∂μHE[1] := by
    intro s hs
    have hs_pos : 0 < s := hR.trans_le hs
    have hcont_rd : ContinuousOn (fun x : E2 ↦ fderiv ℝ u x (‖x‖⁻¹ • x))
        (Metric.sphere 0 s) := by
      intro x hx
      have hxb : x ∉ Metric.ball (0 : E2) R := by
        rw [Metric.mem_ball, dist_zero_right, mem_sphere_zero_iff_norm.mp hx]
        exact not_lt_of_ge hs
      have hx_ne : x ≠ 0 :=
        ne_of_apply_ne norm (by rw [mem_sphere_zero_iff_norm.mp hx, norm_zero]; exact hs_pos.ne')
      exact ((((hu_c2 x hxb).fderiv_right (m := 0) (by norm_num)).continuousAt).clm_apply
        (((continuousAt_id.norm).inv₀ (norm_ne_zero_iff.mpr hx_ne)).smul
          continuousAt_id)).continuousWithinAt
    rw [setIntegral_sphere_dim_two_eq_Ioo hs_pos hcont_rd]
    dsimp only [p]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
    have hnorm : ‖s • circleParam θ‖ = s := by
      rw [norm_smul, norm_circleParam, mul_one, Real.norm_of_nonneg hs_pos.le]
    rw [hnorm, smul_smul, inv_mul_cancel₀ hs_pos.ne', one_smul]
  have hp_integral : ∀ s ≥ R, p s = p R - k ^ 2 * ∫ t in R..s, t * m_ext t := by
    intro s hs
    rcases hs.eq_or_lt with rfl | hRs
    · simp
    · have hgg := (gaussGreen_annulus hR hRs hgrad_c1).2
      have hflux_g : ∀ x : E2, ⟪gradField x, ‖x‖⁻¹ • x⟫_ℝ = fderiv ℝ u x (‖x‖⁻¹ • x) := by
        intro x
        have hexp : ‖x‖⁻¹ • x = ∑ j : Fin 2, (‖x‖⁻¹ • x) j • EuclideanSpace.single j 1 := by
          refine ((EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr (‖x‖⁻¹ • x)).symm.trans ?_
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]
        conv_rhs => rw [hexp, map_sum]
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hgj : gradField x j = fderiv ℝ u x (EuclideanSpace.single j 1) := rfl
        rw [hgj, ContinuousLinearMap.map_smul, smul_eq_mul]
        simp
      simp_rw [hflux_g] at hgg
      rw [← hp_eq_sph s hs, ← hp_eq_sph R le_rfl] at hgg
      have hdiv_g : ∀ x ∈ Metric.ball (0 : E2) s \ Metric.closedBall (0 : E2) R,
          coordDivergence gradField x = -k ^ 2 * u x := by
        intro x hx
        have hxb : x ∉ Metric.ball (0 : E2) R := fun h ↦ hx.2 (Metric.ball_subset_closedBall h)
        rw [coordDivergence_apply]
        have hlap := laplacian_real_eq_sum_coord_second_at (hu_c2 x hxb)
        have hpde : Δ u x = -k ^ 2 * u x := by linear_combination hu_pde x hx.2
        have hsum : (∑ j : Fin 2, fderiv ℝ (fun y ↦ gradField y j) x
            (EuclideanSpace.single j 1)) = Δ u x := hlap.symm
        rw [hsum, hpde]
      rw [setIntegral_congr_fun (measurableSet_ball.diff measurableSet_closedBall) hdiv_g,
        integral_const_mul] at hgg
      have hcont_u_ann : ContinuousOn u
          (Metric.closedBall (0 : E2) s \ Metric.ball (0 : E2) R) :=
        fun x hx ↦ (hu_c2 x hx.2).continuousAt.continuousWithinAt
      rw [setIntegral_annulus_dim_two_eq_Ioo hR hRs hcont_u_ann] at hgg
      have hivl : (∫ t in R..s, t * m_ext t) = ∫ t in Set.Ioo R s, t * m t := by
        rw [intervalIntegral.integral_of_le hs, MeasureTheory.integral_Ioc_eq_integral_Ioo]
        refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
        rw [hm_ext_eq t ht.1.le]
      dsimp only [m] at hivl
      rw [← hivl] at hgg
      linarith
  have hp_cont : ContinuousOn p (Set.Ici R) := by
    have hcont_rhs : Continuous (fun s : ℝ ↦ p R - k ^ 2 * ∫ t in R..s, t * m_ext t) := by
      have hint_cont : Continuous (fun s : ℝ ↦ ∫ t in R..s, t * m_ext t) :=
        intervalIntegral.continuous_primitive
          (fun a b ↦ (continuous_id.mul hm_ext_cont).intervalIntegrable a b) R
      exact continuous_const.sub (continuous_const.mul hint_cont)
    exact hcont_rhs.continuousOn.congr fun s hs ↦ hp_integral s hs
  have hp_deriv : ∀ r > R, HasDerivAt p (-k ^ 2 * (r * m r)) r := by
    intro r hr
    let rhs : ℝ → ℝ := fun s ↦ p R - k ^ 2 * ∫ t in R..s, t * m_ext t
    have hcont_tm : Continuous (fun t : ℝ ↦ t * m_ext t) := continuous_id.mul hm_ext_cont
    have hd_ivl : HasDerivAt (fun s ↦ ∫ t in R..s, t * m_ext t) (r * m_ext r) r :=
      intervalIntegral.integral_hasDerivAt_right (hcont_tm.intervalIntegrable R r)
        (hcont_tm.stronglyMeasurableAtFilter volume (𝓝 r)) hcont_tm.continuousAt
    have hd_rhs : HasDerivAt rhs (-k ^ 2 * (r * m r)) r := by
      have h := (hasDerivAt_const r (p R)).fun_sub (hd_ivl.const_mul (k ^ 2))
      rw [hm_ext_eq r hr.le] at h
      simpa [rhs] using h
    have heq : p =ᶠ[𝓝 r] rhs := by
      filter_upwards [Ioi_mem_nhds hr] with s hs
      exact hp_integral s hs.le
    exact hd_rhs.congr_of_eventuallyEq heq
  -- Monotone radial Lyapunov function `L r = exp (-(4 k r)⁻¹) * Q₀ r` on `[R, +∞)`.
  let Q₀ : ℝ → ℝ := fun r ↦ r⁻¹ * (p r + m r / 2) ^ 2 + k ^ 2 * r * m r ^ 2
  let L : ℝ → ℝ := fun r ↦ Real.exp (-(4 * k * r)⁻¹) * Q₀ r
  have hQ₀_cont : ContinuousOn Q₀ (Set.Ici R) := by
    have hinv : ContinuousOn (fun r : ℝ ↦ r⁻¹) (Set.Ici R) :=
      continuousOn_id.inv₀ fun r hr ↦ (hR.trans_le hr).ne'
    exact (hinv.mul ((hp_cont.add (hm_cont.div_const 2)).pow 2)).add
      ((continuousOn_const.mul continuousOn_id).mul (hm_cont.pow 2))
  have hL_cont : ContinuousOn L (Set.Ici R) := by
    have hexp_c : ContinuousOn (fun r : ℝ ↦ Real.exp (-(4 * k * r)⁻¹)) (Set.Ici R) :=
      Real.continuous_exp.comp_continuousOn
        (((continuousOn_const.mul continuousOn_id).inv₀ fun r hr ↦
          (mul_pos (by positivity) (hR.trans_le hr)).ne').neg)
    exact hexp_c.mul hQ₀_cont
  have hL_deriv : ∀ r > R,
      HasDerivAt L
        (Real.exp (-(4 * k * r)⁻¹) *
          ((p r + m r / 2 - k * r * m r) ^ 2 / (4 * k * r ^ 3))) r := by
    intro r hr
    have hr_pos : 0 < r := hR.trans hr
    have h4kr : 4 * k * r ≠ 0 := (mul_pos (by positivity) hr_pos).ne'
    have hd_exp : HasDerivAt (fun s ↦ Real.exp (-(4 * k * s)⁻¹))
        (Real.exp (-(4 * k * r)⁻¹) * ((4 * k * r ^ 2)⁻¹)) r := by
      have h1 : HasDerivAt (fun s : ℝ ↦ -(4 * k * s)⁻¹) ((4 * k * r ^ 2)⁻¹) r := by
        have h := ((hasDerivAt_inv h4kr).comp r ((hasDerivAt_id r).const_mul (4 * k))).fun_neg
        refine h.congr_deriv ?_
        field_simp [hk.ne', hr_pos.ne']
      simpa [mul_comm] using h1.exp
    have hd_Q₀ : HasDerivAt Q₀ (-(m r * (p r + m r / 2)) / (2 * r ^ 2)) r := by
      have hd_r_inv : HasDerivAt (fun s : ℝ ↦ s⁻¹) (-(r ^ 2)⁻¹) r := hasDerivAt_inv hr_pos.ne'
      have hpm1 := (hp_deriv r hr).fun_add ((hm_deriv r hr).div_const 2)
      have hd_pm : HasDerivAt (fun s : ℝ ↦ (p s + m s / 2) * (p s + m s / 2))
          (2 * (p r + m r / 2) * (-k ^ 2 * (r * m r) + (p r / r) / 2)) r :=
        (hpm1.fun_mul hpm1).congr_deriv (by ring)
      have hm1 := hm_deriv r hr
      have hd_m2 : HasDerivAt (fun s : ℝ ↦ m s * m s) (2 * m r * (p r / r)) r :=
        (hm1.fun_mul hm1).congr_deriv (by ring)
      have hd_kr : HasDerivAt (fun s : ℝ ↦ k ^ 2 * s) (k ^ 2) r := by
        simpa using (hasDerivAt_id r).const_mul (k ^ 2)
      have hall := (hd_r_inv.fun_mul hd_pm).fun_add (hd_kr.fun_mul hd_m2)
      have hQ₀_eq : Q₀ = fun s : ℝ ↦
          s⁻¹ * ((p s + m s / 2) * (p s + m s / 2)) + k ^ 2 * s * (m s * m s) := by
        ext s; dsimp [Q₀]; ring
      rw [hQ₀_eq]
      refine hall.congr_deriv ?_
      field_simp [hr_pos.ne']
      ring
    have hprod := hd_exp.fun_mul hd_Q₀
    refine hprod.congr_deriv ?_
    dsimp only [Q₀]
    field_simp [hr_pos.ne', hk.ne']
    ring
  have hL_mono : MonotoneOn L (Set.Ici R) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici R) hL_cont ?_ ?_
    · rw [interior_Ici]
      exact fun r hr ↦ (hL_deriv r hr).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro r hr
      rw [(hL_deriv r hr).deriv]
      have hr_pos : 0 < r := hR.trans hr
      positivity
  -- Show `L ρ → 0` as `ρ → +∞` via Cauchy–Schwarz on `sphere 0 ρ`.
  let Esph : ℝ → ℝ := fun ρ ↦
    ∫ x in Metric.sphere (0 : E2) ρ,
      ((fderiv ℝ u x (‖x‖⁻¹ • x)) ^ 2 + k ^ 2 * u x ^ 2) ∂μHE[1]
  have hL_le_Esph : ∀ ρ ≥ max R 1,
      0 ≤ L ρ ∧ L ρ ≤ (4 * Real.pi + (2 * Real.pi / k ^ 2) * (1 / 2 + k ^ 2)) * Esph ρ := by
    intro ρ hρ
    have hρR : R ≤ ρ := (le_max_left R 1).trans hρ
    have hρ1 : 1 ≤ ρ := (le_max_right R 1).trans hρ
    have hρ_pos : 0 < ρ := zero_lt_one.trans_le hρ1
    have hL_nn : 0 ≤ L ρ := by
      dsimp only [L, Q₀]
      positivity
    refine ⟨hL_nn, ?_⟩
    have hcont_u_θ : Continuous (fun θ : ℝ ↦ u (ρ • circleParam θ)) := by
      rw [continuous_iff_continuousAt]
      intro θ
      have hxb : ρ • circleParam θ ∉ Metric.ball (0 : E2) R := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, norm_circleParam, mul_one,
          Real.norm_of_nonneg hρ_pos.le]
        exact not_lt_of_ge hρR
      exact ContinuousAt.comp (f := fun t ↦ ρ • circleParam t) (hu_c2 _ hxb).continuousAt
        (((continuous_const_smul ρ).comp hc_cp).continuousAt)
    have hcont_du_θ : Continuous (fun θ : ℝ ↦ fderiv ℝ u (ρ • circleParam θ) (circleParam θ)) := by
      rw [continuous_iff_continuousAt]
      intro θ
      have hxb : ρ • circleParam θ ∉ Metric.ball (0 : E2) R := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, norm_circleParam, mul_one,
          Real.norm_of_nonneg hρ_pos.le]
        exact not_lt_of_ge hρR
      exact (ContinuousAt.comp (f := fun t ↦ ρ • circleParam t)
        ((hu_c2 _ hxb).fderiv_right (m := 0) (by norm_num)).continuousAt
        (((continuous_const_smul ρ).comp hc_cp).continuousAt)).clm_apply hc_cp.continuousAt
    have hm_cs : ρ * m ρ ^ 2 ≤
        (2 * Real.pi) * (ρ * ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), u (ρ • circleParam θ) ^ 2) := by
      have h := sq_integral_Ioo_two_pi_le hcont_u_θ
      dsimp only [m]
      nlinarith
    have hp_cs : ρ⁻¹ * p ρ ^ 2 ≤
        (2 * Real.pi) * (ρ * ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
          (fderiv ℝ u (ρ • circleParam θ) (circleParam θ)) ^ 2) := by
      have h := sq_integral_Ioo_two_pi_le hcont_du_θ
      have hp_sq : ρ⁻¹ * p ρ ^ 2 =
          ρ * (∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
            fderiv ℝ u (ρ • circleParam θ) (circleParam θ)) ^ 2 := by
        dsimp only [p]
        field_simp [hρ_pos.ne']
      rw [hp_sq]
      nlinarith
    have hEsph_polar : Esph ρ =
        ρ * ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
          ((fderiv ℝ u (ρ • circleParam θ) (circleParam θ)) ^ 2 +
            k ^ 2 * u (ρ • circleParam θ) ^ 2) := by
      have hcont_E : ContinuousOn
          (fun x : E2 ↦ (fderiv ℝ u x (‖x‖⁻¹ • x)) ^ 2 + k ^ 2 * u x ^ 2)
          (Metric.sphere 0 ρ) := by
        intro x hx
        have hxb : x ∉ Metric.ball (0 : E2) R := by
          rw [Metric.mem_ball, dist_zero_right, mem_sphere_zero_iff_norm.mp hx]
          exact not_lt_of_ge hρR
        have hx_ne : x ≠ 0 :=
          ne_of_apply_ne norm (by rw [mem_sphere_zero_iff_norm.mp hx, norm_zero]; exact hρ_pos.ne')
        have hc1 := (((hu_c2 x hxb).fderiv_right (m := 0) (by norm_num)).continuousAt).clm_apply
          (((continuousAt_id.norm).inv₀ (norm_ne_zero_iff.mpr hx_ne)).smul continuousAt_id)
        have hc2 := (hu_c2 x hxb).continuousAt
        exact ((hc1.pow 2).add (continuousAt_const.mul (hc2.pow 2))).continuousWithinAt
      dsimp only [Esph]
      rw [setIntegral_sphere_dim_two_eq_Ioo hρ_pos hcont_E]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
      have hnorm : ‖ρ • circleParam θ‖ = ρ := by
        rw [norm_smul, norm_circleParam, mul_one, Real.norm_of_nonneg hρ_pos.le]
      rw [hnorm, smul_smul, inv_mul_cancel₀ hρ_pos.ne', one_smul]
    have : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi))) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
    obtain ⟨Bu, hBu⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).bddAbove_image
      (hcont_u_θ.pow 2).norm.continuousOn
    have hint_u2 : IntegrableOn (fun θ ↦ u (ρ • circleParam θ) ^ 2)
        (Set.Ioo 0 (2 * Real.pi)) volume :=
      Integrable.of_bound (hcont_u_θ.pow 2).aestronglyMeasurable Bu
        ((ae_restrict_mem measurableSet_Ioo).mono fun θ hθ ↦ hBu ⟨θ, ⟨hθ.1.le, hθ.2.le⟩, rfl⟩)
    obtain ⟨Bdu, hBdu⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).bddAbove_image
      (hcont_du_θ.pow 2).norm.continuousOn
    have hint_du2 : IntegrableOn (fun θ ↦ (fderiv ℝ u (ρ • circleParam θ) (circleParam θ)) ^ 2)
        (Set.Ioo 0 (2 * Real.pi)) volume :=
      Integrable.of_bound (hcont_du_θ.pow 2).aestronglyMeasurable Bdu
        ((ae_restrict_mem measurableSet_Ioo).mono fun θ hθ ↦ hBdu ⟨θ, ⟨hθ.1.le, hθ.2.le⟩, rfl⟩)
    have hdu_le_E : ρ * (∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
          (fderiv ℝ u (ρ • circleParam θ) (circleParam θ)) ^ 2) ≤ Esph ρ := by
      rw [hEsph_polar, integral_add hint_du2 (hint_u2.const_mul (k ^ 2))]
      have hnn : 0 ≤ ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), k ^ 2 * u (ρ • circleParam θ) ^ 2 :=
        setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ by positivity
      nlinarith
    have hu_le_E : ρ * (∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), u (ρ • circleParam θ) ^ 2) ≤
        Esph ρ / k ^ 2 := by
      rw [hEsph_polar, integral_add hint_du2 (hint_u2.const_mul (k ^ 2)), integral_const_mul]
      have hnn : 0 ≤ ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
          (fderiv ℝ u (ρ • circleParam θ) (circleParam θ)) ^ 2 :=
        setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _
      have hk2_pos : 0 < k ^ 2 := sq_pos_of_pos hk
      rw [le_div_iff₀ hk2_pos]
      nlinarith
    have hexp_le1 : Real.exp (-(4 * k * ρ)⁻¹) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    have hQ₀_nn : 0 ≤ Q₀ ρ := by dsimp only [Q₀]; positivity
    have hQ₀_bound : Q₀ ρ ≤ 2 * (ρ⁻¹ * p ρ ^ 2) + (1 / 2 + k ^ 2) * (ρ * m ρ ^ 2) := by
      have hsq : (p ρ + m ρ / 2) ^ 2 ≤ 2 * p ρ ^ 2 + m ρ ^ 2 / 2 := by
        nlinarith [sq_nonneg (p ρ - m ρ / 2)]
      have h1 : ρ⁻¹ * (p ρ + m ρ / 2) ^ 2 ≤ 2 * (ρ⁻¹ * p ρ ^ 2) + (ρ⁻¹ / 2) * m ρ ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr hρ_pos.le)
        linarith
      have hρ_inv_le : ρ⁻¹ ≤ ρ := by
        have hinv1 : ρ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hρ1
        linarith
      have h2 : (ρ⁻¹ / 2) * m ρ ^ 2 ≤ (1 / 2) * (ρ * m ρ ^ 2) := by
        nlinarith [sq_nonneg (m ρ)]
      dsimp only [Q₀]
      linarith
    have hL_le_Q₀ : L ρ ≤ Q₀ ρ := by
      dsimp only [L]
      nlinarith
    have hm_bound : ρ * m ρ ^ 2 ≤ (2 * Real.pi / k ^ 2) * Esph ρ := by
      have h1 := mul_le_mul_of_nonneg_left hu_le_E (mul_pos two_pos Real.pi_pos).le
      have h2 : (2 * Real.pi) * (Esph ρ / k ^ 2) = (2 * Real.pi / k ^ 2) * Esph ρ := by ring
      linarith
    have hp_bound : ρ⁻¹ * p ρ ^ 2 ≤ (2 * Real.pi) * Esph ρ := by
      linarith [mul_le_mul_of_nonneg_left hdu_le_E (mul_pos two_pos Real.pi_pos).le, hp_cs]
    nlinarith [hL_le_Q₀, hQ₀_bound, hp_bound, hm_bound, sq_nonneg k, Real.pi_pos]
  have hL_tendsto : Tendsto L atTop (𝓝 0) := by
    let Ck : ℝ := 4 * Real.pi + (2 * Real.pi / k ^ 2) * (1 / 2 + k ^ 2)
    have h0 : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
    have hup : Tendsto (fun ρ : ℝ ↦ Ck * Esph ρ) atTop (𝓝 0) := by
      have h1 : Tendsto (fun ρ : ℝ ↦ Ck * Esph ρ) atTop (𝓝 (Ck * 0)) := hu_rad.const_mul Ck
      rwa [mul_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h0 hup ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (max R 1)] with ρ hρ
      exact (hL_le_Esph ρ hρ).1
    · filter_upwards [Filter.eventually_ge_atTop (max R 1)] with ρ hρ
      exact (hL_le_Esph ρ hρ).2
  -- Conclude `L r = 0`, hence `m r = 0`, for every `r > R`.
  intro r hr
  have hr_pos : 0 < r := hR.trans hr
  have hLr_le : L r ≤ 0 := by
    refine ge_of_tendsto hL_tendsto ?_
    filter_upwards [Filter.eventually_ge_atTop r] with ρ hρ
    exact hL_mono hr.le (hr.le.trans hρ) hρ
  have hLr_nn : 0 ≤ L r := by dsimp only [L, Q₀]; positivity
  have hLr_zero : L r = 0 := le_antisymm hLr_le hLr_nn
  have hQ₀_zero : Q₀ r = 0 :=
    (mul_eq_zero.mp hLr_zero).resolve_left (Real.exp_pos _).ne'
  have hkr_pos : 0 < k ^ 2 * r := mul_pos (sq_pos_of_pos hk) hr_pos
  have hm2_le : k ^ 2 * r * m r ^ 2 ≤ 0 := by
    dsimp only [Q₀] at hQ₀_zero
    nlinarith [sq_nonneg (p r + m r / 2), inv_nonneg.mpr hr_pos.le]
  have hm2_zero : m r ^ 2 = 0 := by nlinarith
  exact sq_eq_zero_iff.mp hm2_zero

private lemma nonneg_integral_rellichDiv_dim_two {R k ρ : ℝ} (hR : 0 < R) (hk : 0 < k)
    (hRρ : R < ρ) {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : IsRealExteriorZero R k u) :
    0 ≤ ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ρ \
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R,
      coordDivergence (rellichField k u) x := by
  rcases hu with ⟨hu_c2, hu_pde, hu_bd, hu_rad⟩
  let E2 := EuclideanSpace ℝ (Fin 2)
  have hcont_div : ContinuousOn (coordDivergence (rellichField k u))
      (Metric.closedBall (0 : E2) ρ \ Metric.ball (0 : E2) R) := by
    rw [coordDivergence_def]
    refine continuousOn_finsetSum Finset.univ fun j _ x hx ↦ ?_
    have hc1 := contDiffAt_rellichField (k := k) hR hx.2 (hu_c2 x hx.2)
    have hcomp_c1 : ContDiffAt ℝ 1 (fun y : E2 ↦ rellichField k u y j) x :=
      ((PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin 2 ↦ ℝ) j).contDiff (n := 1)).contDiffAt.comp
        x hc1
    exact (((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).contDiff.contDiffAt.comp x
      (hcomp_c1.fderiv_right (m := 0) le_rfl)).continuousAt).continuousWithinAt
  rw [setIntegral_annulus_dim_two_eq_Ioo hR hRρ hcont_div]
  refine setIntegral_nonneg measurableSet_Ioo fun r hr ↦ ?_
  have hr_pos : 0 < r := hR.trans hr.1
  refine mul_nonneg hr_pos.le ?_
  -- Define the `2π`-periodic slice `gr θ = u (r • circleParam θ)`.
  let gr : ℝ → ℝ := fun θ ↦ u (r • circleParam θ)
  have hcp_c1 : ContDiff ℝ 1 circleParam := by
    have heq : circleParam = fun t ↦
        Real.cos t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          Real.sin t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      ext t i; fin_cases i <;> simp [circleParam]
    rw [heq]
    exact (Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)
  have hgr_c1 : ContDiff ℝ 1 gr := by
    rw [contDiff_iff_contDiffAt]
    intro θ
    have hxb : r • circleParam θ ∉ Metric.ball (0 : E2) R := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, norm_circleParam, mul_one,
        Real.norm_of_nonneg hr_pos.le]
      exact not_lt_of_ge hr.1.le
    have hsm : ContDiff ℝ 1 (fun t ↦ r • circleParam t) :=
      ((ContinuousLinearMap.lsmul ℝ ℝ (E := E2) r).contDiff (n := 1)).comp hcp_c1
    exact ((hu_c2 _ hxb).of_le one_le_two).comp θ hsm.contDiffAt
  have hgr_per : Function.Periodic gr (2 * Real.pi) := by
    intro θ
    dsimp only [gr]
    congr 2
    ext i
    fin_cases i
    · change Real.cos (θ + 2 * Real.pi) = Real.cos θ
      exact Real.cos_add_two_pi θ
    · change Real.sin (θ + 2 * Real.pi) = Real.sin θ
      exact Real.sin_add_two_pi θ
  have hgr_mean : ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), gr θ = 0 :=
    circularMean_eq_zero_dim_two hR hk ⟨hu_c2, hu_pde, hu_bd, hu_rad⟩ r hr.1
  have hwirt := wirtinger_Ioo_two_pi hgr_c1 hgr_per hgr_mean
  -- Pointwise identity for `coordDivergence (rellichField k u) (r • circleParam θ)`.
  have hpt : ∀ θ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi),
      coordDivergence (rellichField k u) (r • circleParam θ) =
        (r ^ 3)⁻¹ * (2 * (deriv gr θ) ^ 2 - (1 / 2) * gr θ ^ 2) := by
    intro θ _
    let x : E2 := r • circleParam θ
    have hx_norm : ‖x‖ = r := by
      dsimp only [x]
      rw [norm_smul, norm_circleParam, mul_one, Real.norm_of_nonneg hr_pos.le]
    have hxcb : x ∉ Metric.closedBall (0 : E2) R := by
      rw [mem_closedBall_zero_iff, hx_norm]
      exact not_le_of_gt hr.1
    have hxb : x ∉ Metric.ball (0 : E2) R := fun h ↦ hxcb (Metric.ball_subset_closedBall h)
    rw [coordDivergence_rellichField hR hxcb (hu_c2 x hxb) (hu_pde x hxcb), hx_norm]
    let g0 : ℝ := fderiv ℝ u x (EuclideanSpace.single 0 1)
    let g1 : ℝ := fderiv ℝ u x (EuclideanSpace.single 1 1)
    have hderiv_gr : deriv gr θ = r * (-g0 * Real.sin θ + g1 * Real.cos θ) := by
      have hd_inner : HasDerivAt (fun t ↦ r • circleParam t) (r • circleParamDeriv θ) θ :=
        (hasDerivAt_circleParam θ).const_smul r
      have hd_comp : HasDerivAt gr (fderiv ℝ u x (r • circleParamDeriv θ)) θ :=
        ((hu_c2 x hxb).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt θ hd_inner
      rw [hd_comp.deriv, ContinuousLinearMap.map_smul, smul_eq_mul]
      congr 1
      have hexp : circleParamDeriv θ =
          (-Real.sin θ) • EuclideanSpace.single (0 : Fin 2) 1 +
            Real.cos θ • EuclideanSpace.single (1 : Fin 2) 1 := by
        ext i; fin_cases i <;> simp [circleParamDeriv]
      rw [hexp, map_add, ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul,
        smul_eq_mul, smul_eq_mul]
      dsimp only [g0, g1]; ring
    have hrd_x : fderiv ℝ u x (r⁻¹ • x) = g0 * Real.cos θ + g1 * Real.sin θ := by
      have hr_x : r⁻¹ • x = circleParam θ := by
        dsimp only [x]; rw [smul_smul, inv_mul_cancel₀ hr_pos.ne', one_smul]
      have hexp : circleParam θ =
          Real.cos θ • EuclideanSpace.single (0 : Fin 2) 1 +
            Real.sin θ • EuclideanSpace.single (1 : Fin 2) 1 := by
        ext i; fin_cases i <;> simp [circleParam]
      rw [hr_x, hexp, map_add, ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul,
        smul_eq_mul, smul_eq_mul]
      dsimp only [g0, g1]; ring
    have hsum2 : (∑ i : Fin 2, (fderiv ℝ u x (EuclideanSpace.single i 1)) ^ 2) =
        g0 ^ 2 + g1 ^ 2 := Fin.sum_univ_two _
    have hlagrange : g0 ^ 2 + g1 ^ 2 - (g0 * Real.cos θ + g1 * Real.sin θ) ^ 2 =
        (-g0 * Real.sin θ + g1 * Real.cos θ) ^ 2 := by
      linear_combination (g0 ^ 2 + g1 ^ 2) * (Real.cos_sq_add_sin_sq θ).symm
    rw [hsum2, hrd_x, hlagrange, hderiv_gr]
    dsimp only [gr, x]
    push_cast
    field_simp [hr_pos.ne']
    ring
  rw [setIntegral_congr_fun measurableSet_Ioo hpt, integral_const_mul]
  refine mul_nonneg (inv_nonneg.mpr (pow_nonneg hr_pos.le 3)) ?_
  have : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi))) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  obtain ⟨B1, hB1⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).bddAbove_image
    ((hgr_c1.continuous_deriv le_rfl).pow 2).norm.continuousOn
  have hint_dg2 : IntegrableOn (fun θ ↦ (deriv gr θ) ^ 2) (Set.Ioo 0 (2 * Real.pi)) volume :=
    Integrable.of_bound ((hgr_c1.continuous_deriv le_rfl).pow 2).aestronglyMeasurable B1
      ((ae_restrict_mem measurableSet_Ioo).mono fun θ hθ ↦ hB1 ⟨θ, ⟨hθ.1.le, hθ.2.le⟩, rfl⟩)
  obtain ⟨B2, hB2⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).bddAbove_image
    (hgr_c1.continuous.pow 2).norm.continuousOn
  have hint_g2 : IntegrableOn (fun θ ↦ gr θ ^ 2) (Set.Ioo 0 (2 * Real.pi)) volume :=
    Integrable.of_bound (hgr_c1.continuous.pow 2).aestronglyMeasurable B2
      ((ae_restrict_mem measurableSet_Ioo).mono fun θ hθ ↦ hB2 ⟨θ, ⟨hθ.1.le, hθ.2.le⟩, rfl⟩)
  rw [integral_sub (hint_dg2.const_mul 2) (hint_g2.const_mul (1 / 2)),
    integral_const_mul, integral_const_mul]
  have hnn_g2 : 0 ≤ ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), gr θ ^ 2 :=
    setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _
  linarith [hwirt, hnn_g2]

/-! ### Step 4: Main Exterior Normal-Derivative Uniqueness Theorem -/

private lemma real_radialDeriv_eq_zero_on_sphere {n : ℕ} [NeZero n]
    {R k : ℝ} (hR : 0 < R) (hk : 0 < k)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsRealExteriorZero R k u) :
    ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) R, fderiv ℝ u x (‖x‖⁻¹ • x) = 0 := by
  let E := EuclideanSpace ℝ (Fin n)
  have hu_all := hu
  rcases hu with ⟨hu_c2, hu_pde, hu_bd, hu_rad⟩
  -- First show `∫_{sphere 0 R} (fderiv ℝ u x (‖x‖⁻¹ • x)) ^ 2 ≤ C * Esph ρ` for `ρ ≥ max (R+1) 1`.
  let C_flux : ℝ := 1 + ((n : ℝ) - 1) / (2 * k) + ((n : ℝ) - 1) / (2 * k ^ 2)
  let I_R : ℝ := ∫ x in Metric.sphere (0 : E) R, (fderiv ℝ u x (‖x‖⁻¹ • x)) ^ 2 ∂μHE[n - 1]
  have hI_R_le : ∀ ρ ≥ max (R + 1) 1,
      I_R ≤ C_flux * ∫ x in Metric.sphere (0 : E) ρ,
        ((fderiv ℝ u x (‖x‖⁻¹ • x)) ^ 2 + k ^ 2 * u x ^ 2) ∂μHE[n - 1] := by
    intro ρ hρ
    have hRρ : R < ρ := by linarith [le_max_left (R + 1) 1]
    have hρ1 : 1 ≤ ρ := (le_max_right (R + 1) 1).trans hρ
    have hρ_pos : 0 < ρ := zero_lt_one.trans_le hρ1
    have hgg := (gaussGreen_annulus hR hRρ fun x hx ↦
      contDiffAt_rellichField (k := k) hR hx (hu_c2 x hx)).2
    -- Nonnegativity of the annulus divergence integral in all dimensions `n ≥ 1`.
    have hvol_nn : 0 ≤ ∫ x in Metric.ball (0 : E) ρ \ Metric.closedBall (0 : E) R,
        coordDivergence (rellichField k u) x := by
      rcases eq_or_ne n 2 with rfl | hn2
      · exact nonneg_integral_rellichDiv_dim_two hR hk hRρ hu_all
      · refine setIntegral_nonneg (measurableSet_ball.diff measurableSet_closedBall) fun x hx ↦ ?_
        have hxb : x ∉ Metric.ball (0 : E) R := fun h ↦ hx.2 (Metric.ball_subset_closedBall h)
        rw [coordDivergence_rellichField hR hx.2 (hu_c2 x hxb) (hu_pde x hx.2)]
        have hcs : 0 ≤ (∑ i : Fin n, (fderiv ℝ u x (EuclideanSpace.single i 1)) ^ 2) -
            (fderiv ℝ u x (‖x‖⁻¹ • x)) ^ 2 :=
          sub_nonneg.mpr (radial_sq_le_sum_coord_fderiv_sq u x)
        have hn_coeff : 0 ≤ ((n : ℝ) - 1) * ((n : ℝ) - 3) := by
          have hn_pos : 1 ≤ n := NeZero.pos n
          have hcases : n = 1 ∨ 3 ≤ n := by omega
          rcases hcases with rfl | hn3
          · norm_num
          · have h1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
              have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
              linarith
            have h3 : (0 : ℝ) ≤ (n : ℝ) - 3 := by
              have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
              linarith
            exact mul_nonneg h1 h3
        exact add_nonneg
          (mul_nonneg (mul_nonneg two_pos.le (inv_nonneg.mpr (norm_nonneg x))) hcs)
          (mul_nonneg (mul_nonneg (div_nonneg hn_coeff two_pos.le)
            (inv_nonneg.mpr (pow_nonneg (norm_nonneg x) 3))) (sq_nonneg (u x)))
    -- Inner boundary integral equals `I_R`.
    have hbd_R : (∫ x in Metric.sphere (0 : E) R,
          ⟪rellichField k u x, ‖x‖⁻¹ • x⟫_ℝ ∂μHE[n - 1]) = I_R := by
      refine setIntegral_congr_fun Metric.isClosed_sphere.measurableSet fun x hx ↦ ?_
      have hx_ne : x ≠ 0 :=
        ne_of_apply_ne norm (by rw [mem_sphere_zero_iff_norm.mp hx, norm_zero]; exact hR.ne')
      have hu_diff_sph : ∀ y ∈ Metric.sphere (0 : E) R, DifferentiableAt ℝ u y := fun y hy ↦
        (hu_c2 y (by rw [Metric.mem_ball, dist_zero_right, mem_sphere_zero_iff_norm.mp hy]; simp))
          |>.differentiableAt (by norm_num)
      rw [flux_rellichField_eq hx_ne, hu_bd x hx,
        sum_coord_fderiv_sq_eq_radial_sq_on_sphere hR hu_diff_sph hu_bd hx]
      ring
    -- Outer boundary integral is bounded by `C_flux * Esph ρ`.
    have hpt_ρ : ∀ x ∈ Metric.sphere (0 : E) ρ,
        ⟪rellichField k u x, ‖x‖⁻¹ • x⟫_ℝ ≤
          C_flux * ((fderiv ℝ u x (‖x‖⁻¹ • x)) ^ 2 + k ^ 2 * u x ^ 2) := by
      intro x hx
      have hnorm : ‖x‖ = ρ := mem_sphere_zero_iff_norm.mp hx
      have hx_ne : x ≠ 0 :=
        ne_of_apply_ne norm (by rw [hnorm, norm_zero]; exact hρ_pos.ne')
      rw [flux_rellichField_eq hx_ne, hnorm]
      let dr : ℝ := fderiv ℝ u x (ρ⁻¹ • x)
      have hcs := radial_sq_le_sum_coord_fderiv_sq u x
      rw [hnorm] at hcs
      have hn1_nn : 0 ≤ (n : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast NeZero.pos n
        linarith
      have hρ_inv_le1 : ρ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hρ1
      have hρ2_inv_le1 : (ρ ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
      have hamgm : u x * dr ≤ (dr ^ 2 + k ^ 2 * u x ^ 2) / (2 * k) := by
        rw [le_div_iff₀ (mul_pos two_pos hk)]
        nlinarith [sq_nonneg (dr - k * u x)]
      have hterm1 : ((n : ℝ) - 1) * ρ⁻¹ * u x * dr ≤
          (((n : ℝ) - 1) / (2 * k)) * (dr ^ 2 + k ^ 2 * u x ^ 2) := by
        have h1 : ρ⁻¹ * (u x * dr) ≤ (dr ^ 2 + k ^ 2 * u x ^ 2) / (2 * k) := by
          have hnn : 0 ≤ (dr ^ 2 + k ^ 2 * u x ^ 2) / (2 * k) := by positivity
          calc
            ρ⁻¹ * (u x * dr) ≤ ρ⁻¹ * ((dr ^ 2 + k ^ 2 * u x ^ 2) / (2 * k)) :=
              mul_le_mul_of_nonneg_left hamgm (inv_nonneg.mpr hρ_pos.le)
            _ ≤ 1 * ((dr ^ 2 + k ^ 2 * u x ^ 2) / (2 * k)) :=
              mul_le_mul_of_nonneg_right hρ_inv_le1 hnn
            _ = (dr ^ 2 + k ^ 2 * u x ^ 2) / (2 * k) := one_mul _
        have h2 := mul_le_mul_of_nonneg_left h1 hn1_nn
        linarith [show ((n : ℝ) - 1) * ((dr ^ 2 + k ^ 2 * u x ^ 2) / (2 * k)) =
          (((n : ℝ) - 1) / (2 * k)) * (dr ^ 2 + k ^ 2 * u x ^ 2) by ring,
          show ((n : ℝ) - 1) * (ρ⁻¹ * (u x * dr)) =
          ((n : ℝ) - 1) * ρ⁻¹ * u x * dr by ring]
      have hterm2 : (((n : ℝ) - 1) / 2) * (ρ ^ 2)⁻¹ * u x ^ 2 ≤
          (((n : ℝ) - 1) / (2 * k ^ 2)) * (dr ^ 2 + k ^ 2 * u x ^ 2) := by
        have hu2_le : u x ^ 2 ≤ (dr ^ 2 + k ^ 2 * u x ^ 2) / k ^ 2 := by
          rw [le_div_iff₀ (sq_pos_of_pos hk)]
          nlinarith [sq_nonneg dr]
        have h1 : (ρ ^ 2)⁻¹ * u x ^ 2 ≤ (dr ^ 2 + k ^ 2 * u x ^ 2) / k ^ 2 := by
          have hnn : 0 ≤ (dr ^ 2 + k ^ 2 * u x ^ 2) / k ^ 2 := by positivity
          calc
            (ρ ^ 2)⁻¹ * u x ^ 2 ≤ (ρ ^ 2)⁻¹ * ((dr ^ 2 + k ^ 2 * u x ^ 2) / k ^ 2) :=
              mul_le_mul_of_nonneg_left hu2_le (inv_nonneg.mpr (sq_nonneg ρ))
            _ ≤ 1 * ((dr ^ 2 + k ^ 2 * u x ^ 2) / k ^ 2) :=
              mul_le_mul_of_nonneg_right hρ2_inv_le1 hnn
            _ = (dr ^ 2 + k ^ 2 * u x ^ 2) / k ^ 2 := one_mul _
        have h2 := mul_le_mul_of_nonneg_left h1 (div_nonneg hn1_nn two_pos.le)
        linarith [show (((n : ℝ) - 1) / 2) * ((dr ^ 2 + k ^ 2 * u x ^ 2) / k ^ 2) =
          (((n : ℝ) - 1) / (2 * k ^ 2)) * (dr ^ 2 + k ^ 2 * u x ^ 2) by ring,
          show (((n : ℝ) - 1) / 2) * ((ρ ^ 2)⁻¹ * u x ^ 2) =
          (((n : ℝ) - 1) / 2) * (ρ ^ 2)⁻¹ * u x ^ 2 by ring]
      dsimp only [C_flux, dr] at *
      linarith [hcs, hterm1, hterm2]
    have hcont_flux : ContinuousOn (fun x : E ↦ ⟪rellichField k u x, ‖x‖⁻¹ • x⟫_ℝ)
        (Metric.sphere 0 ρ) := by
      intro x hx
      have hxb : x ∉ Metric.ball (0 : E) R := by
        rw [Metric.mem_ball, dist_zero_right, mem_sphere_zero_iff_norm.mp hx]
        exact not_lt_of_ge hRρ.le
      have hx_ne : x ≠ 0 :=
        ne_of_apply_ne norm (by rw [mem_sphere_zero_iff_norm.mp hx, norm_zero]; exact hρ_pos.ne')
      exact ((contDiffAt_rellichField hR hxb (hu_c2 x hxb)).continuousAt.inner
        (((continuousAt_id.norm).inv₀ (norm_ne_zero_iff.mpr hx_ne)).smul
          continuousAt_id)).continuousWithinAt
    have hcont_E : ContinuousOn
        (fun x : E ↦ (fderiv ℝ u x (‖x‖⁻¹ • x)) ^ 2 + k ^ 2 * u x ^ 2)
        (Metric.sphere 0 ρ) := by
      intro x hx
      have hxb : x ∉ Metric.ball (0 : E) R := by
        rw [Metric.mem_ball, dist_zero_right, mem_sphere_zero_iff_norm.mp hx]
        exact not_lt_of_ge hRρ.le
      have hx_ne : x ≠ 0 :=
        ne_of_apply_ne norm (by rw [mem_sphere_zero_iff_norm.mp hx, norm_zero]; exact hρ_pos.ne')
      have hc1 := (((hu_c2 x hxb).fderiv_right (m := 0) (by norm_num)).continuousAt).clm_apply
        (((continuousAt_id.norm).inv₀ (norm_ne_zero_iff.mpr hx_ne)).smul continuousAt_id)
      have hc2 := (hu_c2 x hxb).continuousAt
      exact ((hc1.pow 2).add (continuousAt_const.mul (hc2.pow 2))).continuousWithinAt
    have hbd_ρ_le : (∫ x in Metric.sphere (0 : E) ρ,
          ⟪rellichField k u x, ‖x‖⁻¹ • x⟫_ℝ ∂μHE[n - 1]) ≤
        C_flux * ∫ x in Metric.sphere (0 : E) ρ,
          ((fderiv ℝ u x (‖x‖⁻¹ • x)) ^ 2 + k ^ 2 * u x ^ 2) ∂μHE[n - 1] := by
      rw [← integral_const_mul]
      exact setIntegral_mono_on
        (integrableOn_sphere_of_continuousOn hρ_pos hcont_flux)
        ((integrableOn_sphere_of_continuousOn hρ_pos hcont_E).const_mul C_flux)
        Metric.isClosed_sphere.measurableSet hpt_ρ
    linarith [hgg, hvol_nn, hbd_R, hbd_ρ_le]
  have hI_R_le_zero : I_R ≤ 0 := by
    have htend : Tendsto
        (fun ρ : ℝ ↦ C_flux * ∫ x in Metric.sphere (0 : E) ρ,
          ((fderiv ℝ u x (‖x‖⁻¹ • x)) ^ 2 + k ^ 2 * u x ^ 2) ∂μHE[n - 1])
        atTop (𝓝 0) := by
      simpa using hu_rad.const_mul C_flux
    refine ge_of_tendsto htend ?_
    filter_upwards [Filter.eventually_ge_atTop (max (R + 1) 1)] with ρ hρ
    exact hI_R_le ρ hρ
  have hI_R_nn : 0 ≤ I_R :=
    setIntegral_nonneg Metric.isClosed_sphere.measurableSet fun _ _ ↦ sq_nonneg _
  have hI_R_zero : I_R = 0 := le_antisymm hI_R_le_zero hI_R_nn
  have hcont_rd2 : ContinuousOn (fun x : E ↦ (fderiv ℝ u x (‖x‖⁻¹ • x)) ^ 2)
      (Metric.sphere 0 R) := by
    intro x hx
    have hxb : x ∉ Metric.ball (0 : E) R := by
      rw [Metric.mem_ball, dist_zero_right, mem_sphere_zero_iff_norm.mp hx]; simp
    have hx_ne : x ≠ 0 :=
      ne_of_apply_ne norm (by rw [mem_sphere_zero_iff_norm.mp hx, norm_zero]; exact hR.ne')
    exact (((((hu_c2 x hxb).fderiv_right (m := 0) (by norm_num)).continuousAt).clm_apply
      (((continuousAt_id.norm).inv₀ (norm_ne_zero_iff.mpr hx_ne)).smul
        continuousAt_id)).pow 2).continuousWithinAt
  have hsq_zero := eq_zero_on_sphere_of_nonneg_of_setIntegral_eq_zero hR hcont_rd2
    (fun _ _ ↦ sq_nonneg _) hI_R_zero
  intro x hx
  exact sq_eq_zero_iff.mp (hsq_zero x hx)

/-- Outgoing exterior Helmholtz normal-derivative uniqueness on $\partial B_R$: any exterior
solution $v$ of $\Delta v + k^2 v = 0$ outside $B_R \subset \mathbb{R}^n$ ($n \ge 1$, $R > 0$,
$k > 0$) satisfying $v = 0$ on $\partial B_R$ and the outgoing Sommerfeld radiation condition has
$\partial_\nu v = 0$ identically on $\partial B_R$. -/
theorem radialDeriv_eq_zero_on_sphere_of_exterior_zero {n : ℕ} [NeZero n]
    {R k : ℝ} (hR : 0 < R) (hk : 0 < k)
    {v : EuclideanSpace ℝ (Fin n) → ℂ}
    (hv : IsExteriorHelmholtzSolution R k 0 v) :
    ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) R, radialDeriv v x = 0 := by
  let E := EuclideanSpace ℝ (Fin n)
  have htend_v := tendsto_sphere_energy_zero_of_exterior_zero hR hv
  rcases isExteriorHelmholtzSolution_iff.mp hv with ⟨hv_c2, hv_pde, hv_bd, -⟩
  let uRe : E → ℝ := fun x ↦ (v x).re
  let uIm : E → ℝ := fun x ↦ (v x).im
  -- Verify `IsRealExteriorZero` for any real linear functional `L : ℂ →L[ℝ] ℝ` applied to `v`.
  have hproj : ∀ L : ℂ →L[ℝ] ℝ, (∀ z : ℂ, |L z| ≤ ‖z‖) →
      IsRealExteriorZero R k (fun x ↦ L (v x)) := by
    intro L hL_norm
    have hL_c2 : ∀ x ∉ Metric.ball (0 : E) R, ContDiffAt ℝ 2 (fun y ↦ L (v y)) x :=
      fun x hx ↦ L.contDiff.contDiffAt.comp x (hv_c2 x hx)
    have hL_fd : ∀ x ∉ Metric.ball (0 : E) R, ∀ w : E,
        fderiv ℝ (fun y ↦ L (v y)) x w = L (fderiv ℝ v x w) := by
      intro x hx w
      have hd := (L.hasFDerivAt.comp x
        ((hv_c2 x hx).differentiableAt (by norm_num)).hasFDerivAt).fderiv
      exact DFunLike.congr_fun hd w
    refine ⟨hL_c2, ?_, ?_, ?_⟩
    · intro x hxcb
      have hxb : x ∉ Metric.ball (0 : E) R := fun h ↦ hxcb (Metric.ball_subset_closedBall h)
      rw [laplacian_real_eq_sum_coord_second_at (hL_c2 x hxb)]
      have hsecond : ∀ j : Fin n,
          fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ L (v z)) y (EuclideanSpace.single j 1)) x
            (EuclideanSpace.single j 1) =
            L (fderiv ℝ (fun y ↦ fderiv ℝ v y (EuclideanSpace.single j 1)) x
              (EuclideanSpace.single j 1)) := by
        intro j
        let ej := EuclideanSpace.single j (1 : ℝ)
        have heq : (fun y : E ↦ fderiv ℝ (fun z ↦ L (v z)) y ej) =ᶠ[𝓝 x]
            fun y ↦ L (fderiv ℝ v y ej) := by
          filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hxcb] with y hy
          exact hL_fd y (fun hb ↦ hy (Metric.ball_subset_closedBall hb)) ej
        rw [heq.fderiv_eq]
        let eval_j : (E →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ ej
        have hd_vj : DifferentiableAt ℝ (fun y ↦ fderiv ℝ v y ej) x :=
          (eval_j.contDiff.contDiffAt.comp x ((hv_c2 x hxb).fderiv_right (by norm_num)))
            |>.differentiableAt one_ne_zero
        exact DFunLike.congr_fun (L.hasFDerivAt.comp x hd_vj.hasFDerivAt).fderiv ej
      rw [Finset.sum_congr rfl fun j _ ↦ hsecond j, ← map_sum,
        ← laplacian_eq_sum_coord_second_at (hv_c2 x hxb)]
      have hpde_L := congrArg L (hv_pde x hxcb)
      have hmul_k : L ((k : ℂ) ^ 2 * v x) = k ^ 2 * L (v x) := by
        have hsmul : (k : ℂ) ^ 2 * v x = (k ^ 2 : ℝ) • v x := by
          rw [Complex.real_smul]; push_cast; rfl
        rw [hsmul, ContinuousLinearMap.map_smul, smul_eq_mul]
      rw [map_add, hmul_k, map_zero] at hpde_L
      exact hpde_L
    · intro x hx
      dsimp only
      rw [hv_bd x hx]; simp
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_v ?_ ?_
      · filter_upwards [Filter.eventually_gt_atTop R] with ρ _
        exact setIntegral_nonneg Metric.isClosed_sphere.measurableSet fun _ _ ↦ by positivity
      · filter_upwards [Filter.eventually_gt_atTop R] with ρ hρ
        have hρ_pos : 0 < ρ := hR.trans hρ
        have hcont_L : ContinuousOn
            (fun x : E ↦ (fderiv ℝ (fun y ↦ L (v y)) x (‖x‖⁻¹ • x)) ^ 2 + k ^ 2 * (L (v x)) ^ 2)
            (Metric.sphere 0 ρ) := by
          intro x hx
          have hxb : x ∉ Metric.ball (0 : E) R := by
            rw [Metric.mem_ball, dist_zero_right, mem_sphere_zero_iff_norm.mp hx]
            exact not_lt_of_ge hρ.le
          have hx_ne : x ≠ 0 :=
            ne_of_apply_ne norm
              (by rw [mem_sphere_zero_iff_norm.mp hx, norm_zero]; exact hρ_pos.ne')
          have hc1 := (((hL_c2 x hxb).fderiv_right (m := 0) (by norm_num)).continuousAt).clm_apply
            (((continuousAt_id.norm).inv₀ (norm_ne_zero_iff.mpr hx_ne)).smul continuousAt_id)
          have hc2 := (hL_c2 x hxb).continuousAt
          exact ((hc1.pow 2).add (continuousAt_const.mul (hc2.pow 2))).continuousWithinAt
        have hcont_v : ContinuousOn
            (fun x : E ↦ ‖radialDeriv v x‖ ^ 2 + k ^ 2 * ‖v x‖ ^ 2)
            (Metric.sphere 0 ρ) := by
          simp_rw [radialDeriv_apply]
          intro x hx
          have hxb : x ∉ Metric.ball (0 : E) R := by
            rw [Metric.mem_ball, dist_zero_right, mem_sphere_zero_iff_norm.mp hx]
            exact not_lt_of_ge hρ.le
          have hx_ne : x ≠ 0 :=
            ne_of_apply_ne norm
              (by rw [mem_sphere_zero_iff_norm.mp hx, norm_zero]; exact hρ_pos.ne')
          have hc1 := (((hv_c2 x hxb).fderiv_right (m := 0) (by norm_num)).continuousAt).clm_apply
            (((continuousAt_id.norm).inv₀ (norm_ne_zero_iff.mpr hx_ne)).smul continuousAt_id)
          have hc2 := (hv_c2 x hxb).continuousAt
          exact ((hc1.norm.pow 2).add (continuousAt_const.mul (hc2.norm.pow 2))).continuousWithinAt
        refine setIntegral_mono_on
          (integrableOn_sphere_of_continuousOn hρ_pos hcont_L)
          (integrableOn_sphere_of_continuousOn hρ_pos hcont_v)
          Metric.isClosed_sphere.measurableSet fun x hx ↦ ?_
        have hxb : x ∉ Metric.ball (0 : E) R := by
          rw [Metric.mem_ball, dist_zero_right, mem_sphere_zero_iff_norm.mp hx]
          exact not_lt_of_ge hρ.le
        rw [hL_fd x hxb (‖x‖⁻¹ • x), ← radialDeriv_apply]
        have h1 : (L (radialDeriv v x)) ^ 2 ≤ ‖radialDeriv v x‖ ^ 2 := by
          rw [← sq_abs (L _)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hL_norm _) 2
        have h2 : (L (v x)) ^ 2 ≤ ‖v x‖ ^ 2 := by
          rw [← sq_abs (L _)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hL_norm _) 2
        nlinarith [sq_nonneg k]
  have hRe_zero := real_radialDeriv_eq_zero_on_sphere hR hk
    (hproj Complex.reCLM fun z ↦ Complex.abs_re_le_norm z)
  have hIm_zero := real_radialDeriv_eq_zero_on_sphere hR hk
    (hproj Complex.imCLM fun z ↦ Complex.abs_im_le_norm z)
  intro x hx
  have hxb : x ∉ Metric.ball (0 : E) R := by
    rw [Metric.mem_ball, dist_zero_right, mem_sphere_zero_iff_norm.mp hx]; simp
  have hre : (radialDeriv v x).re = 0 := by
    rw [radialDeriv_apply]
    have hd := (Complex.reCLM.hasFDerivAt.comp x
      ((hv_c2 x hxb).differentiableAt (by norm_num)).hasFDerivAt).fderiv
    have h1 := DFunLike.congr_fun hd (‖x‖⁻¹ • x)
    exact h1.symm.trans (hRe_zero x hx)
  have him : (radialDeriv v x).im = 0 := by
    rw [radialDeriv_apply]
    have hd := (Complex.imCLM.hasFDerivAt.comp x
      ((hv_c2 x hxb).differentiableAt (by norm_num)).hasFDerivAt).fderiv
    have h1 := DFunLike.congr_fun hd (‖x‖⁻¹ • x)
    exact h1.symm.trans (hIm_zero x hx)
  exact Complex.ext hre him

end Papers.arxiv_2402_15976
