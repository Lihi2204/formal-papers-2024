module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Wacker, "Perspectives on locally
   weighted ensemble Kalman methods", arXiv:2402.00027, https://arxiv.org/abs/2402.00027.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2402_00027.KernelAndMoments
public import Papers.arxiv_2402_00027.MeanFieldLimit
public import Papers.arxiv_2402_00027.MeanFieldSecondOrderLimit

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Pi
import Papers.arxiv_2402_00027.GaussianMoments

/-!
# Sharpness Counterexamples for Small-Bandwidth Regularity and Large-Bandwidth Quadratic Limit

Constructive 1D (`EuclideanSpace ℝ (Fin 1)`) counterexamples establishing the necessity of the
pointwise support (`0 < ρ x`), density continuity (`ContinuousAt ρ x`), and integrability
hypotheses in Lemma 6(1) (`SmallBandwidthLimit`), together with an explicit Gaussian quadratic
counterexample to the literal equation $A_x^{(2)} = 0$ (for $\underline{A}_x^{(2)}$ as
$r \to \infty$) at `article_v4.tex:504`.

## Main declarations

* `Papers.arxiv_2402_00027.exists_outside_support_not_tendsto_meanFieldCenteredLinApprox_nhdsGT`:
  omitting `0 < ρ x` in Lemma 6(1) breaks small-bandwidth convergence even when `ν = ρ dLeb` is a
  compactly supported probability measure with `0 ≤ ρ ≤ 1`, `ContinuousAt ρ x` holds, and `A` is
  globally bounded and `C^1` (`Differentiable ℝ A`).
* `Papers.arxiv_2402_00027.exists_discontinuous_density_not_tendsto_meanFieldCenteredLinApprox`:
  omitting `ContinuousAt ρ x` in Lemma 6(1) breaks small-bandwidth convergence even when `0 < ρ x`,
  `0 ≤ ρ ≤ 1`, `IsProbabilityMeasure ν`, and `Differentiable ℝ A` hold.
* `Papers.arxiv_2402_00027.not_integrable_gaussianKernel_exp_quartic`: omitting `A ∈ L^1(ν)` or
  sub-Gaussian growth control causes local Gaussian feature integrals to diverge at finite
  bandwidths `r ≥ 1` for `ν = N(0, 1)` and smooth `A(z) = exp((z 0)^4)`.
* `Papers.arxiv_2402_00027.exists_absCont_probMeasure_not_tendsto_meanFieldQuadApprox_atTop_zero`:
  for `ν = N(0, 1)` and `A(z) = ‖z‖^2`, `meanFieldQuadApprox` converges to `1 ≠ 0` as `r → ∞` for
  every `(x, ξ)`.

## Source correspondence

Corresponds to `article_v4.tex` (`arXiv:2402.00027v3`), Section 3.3
(Lemma `Properties of the mean field approximation`, lines 496–525).
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2402_00027

section LimitCounterexamples

private abbrev E1 := EuclideanSpace ℝ (Fin 1)

private def e1Basis : E1 := EuclideanSpace.single 0 (1 : ℝ)

private lemma eq_coord_smul_e1Basis (z : E1) : z = z.ofLp 0 • e1Basis := by
  refine PiLp.ext fun i ↦ ?_
  fin_cases i
  simp [e1Basis]

private lemma norm_e1Basis : ‖e1Basis‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one]
  simp [e1Basis]

private lemma inner_e1Basis_self : ⟪e1Basis, e1Basis⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_e1Basis, one_pow]

private lemma norm_e1_eq_abs (z : E1) : ‖z‖ = |z.ofLp 0| := by
  conv_lhs => rw [eq_coord_smul_e1Basis z]
  rw [norm_smul, norm_e1Basis, mul_one, Real.norm_eq_abs]

private lemma inner_e1_eq_mul (u v : E1) : ⟪u, v⟫_ℝ = u.ofLp 0 * v.ofLp 0 := by
  conv_lhs => rw [eq_coord_smul_e1Basis u, eq_coord_smul_e1Basis v]
  rw [real_inner_smul_left, real_inner_smul_right, inner_e1Basis_self, mul_one]

private def toLp1Equiv : (Fin 1 → ℝ) ≃ᵐ E1 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm.toHomeomorph.toMeasurableEquiv

private lemma integrable_e1_of_real {φ : ℝ → ℝ} (hφ : Integrable φ volume) :
    Integrable (fun z : E1 ↦ φ (z.ofLp 0)) volume := by
  rw [← (PiLp.volume_preserving_toLp (Fin 1)).integrable_comp_emb toLp1Equiv.measurableEmbedding]
  have hfn : ((fun z : E1 ↦ φ (z.ofLp 0)) ∘ WithLp.toLp 2) =
      fun y : Fin 1 → ℝ ↦ ∏ i : Fin 1, φ (y i) := by
    ext y; simp
  rw [hfn]
  change Integrable (fun y : Fin 1 → ℝ ↦ ∏ i : Fin 1, φ (y i)) (Measure.pi fun _ ↦ volume)
  exact Integrable.fintype_prod fun _ ↦ hφ

private lemma integral_e1_eq_real (φ : ℝ → ℝ) :
    (∫ z : E1, φ (z.ofLp 0)) = ∫ t : ℝ, φ t := by
  rw [← (PiLp.volume_preserving_toLp (Fin 1)).integral_comp toLp1Equiv.measurableEmbedding]
  have hfn : (fun y : Fin 1 → ℝ ↦ φ ((WithLp.toLp 2 y).ofLp 0)) =
      fun y : Fin 1 → ℝ ↦ ∏ i : Fin 1, φ (y i) := by
    ext y; simp
  rw [hfn]
  change (∫ y : Fin 1 → ℝ, (∏ i : Fin 1, φ (y i)) ∂(Measure.pi fun _ ↦ volume)) = ∫ t : ℝ, φ t
  rw [integral_fintype_prod_eq_prod]
  simp

private lemma integral_withDensity_e1 {ρ : E1 → ℝ} (hρ_meas : Measurable ρ)
    (hρ_nn : ∀ z, 0 ≤ ρ z) {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (φ : E1 → G) :
    ∫ z, φ z ∂(volume.withDensity (fun z ↦ ENNReal.ofReal (ρ z))) = ∫ z, ρ z • φ z := by
  rw [integral_withDensity_eq_integral_toReal_smul hρ_meas.ennreal_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (Eventually.of_forall fun z ↦ by
    dsimp only; rw [ENNReal.toReal_ofReal (hρ_nn z)])

private lemma integrable_withDensity_e1_iff {ρ : E1 → ℝ} (hρ_meas : Measurable ρ)
    (hρ_nn : ∀ z, 0 ≤ ρ z) {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (φ : E1 → G) :
    Integrable φ (volume.withDensity (fun z ↦ ENNReal.ofReal (ρ z))) ↔
      Integrable (fun z ↦ ρ z • φ z) volume := by
  rw [integrable_withDensity_iff_integrable_smul' hρ_meas.ennreal_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integrable_congr (Eventually.of_forall fun z ↦ by
    dsimp only; rw [ENNReal.toReal_ofReal (hρ_nn z)])

private lemma isProbMeasure_withDensity_of_integral_one {ρ : E1 → ℝ} (_hρ_meas : Measurable ρ)
    (hρ_nn : ∀ z, 0 ≤ ρ z) (hρ_int : Integrable ρ volume) (hρ_one : ∫ z, ρ z = 1) :
    IsProbabilityMeasure (volume.withDensity (fun z ↦ ENNReal.ofReal (ρ z))) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hρ_int (Eventually.of_forall hρ_nn),
    hρ_one, ENNReal.ofReal_one]

private lemma meanFieldWeight_normalizedGaussian_eq_gaussian (d : ℕ) {r : ℝ} (hr : 0 < r)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) (x z : EuclideanSpace ℝ (Fin d)) :
    meanFieldWeight (normalizedGaussianKernel d r) ν x z =
      meanFieldWeight (gaussianKernel r) ν x z := by
  simp only [meanFieldWeight_apply, normalizedGaussianKernel_apply, gaussianKernel_apply,
    integral_const_mul]
  exact mul_div_mul_left _ _ (by positivity)

private lemma gaussianKernel_le_one {d : ℕ} {r : ℝ} (hr : 0 < r)
    (z w : EuclideanSpace ℝ (Fin d)) : gaussianKernel r z w ≤ 1 := by
  rw [gaussianKernel_apply, Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by linarith)

private lemma integral_gaussianKernel_pos {d : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν]
    {r : ℝ} (hr : 0 < r) (z : EuclideanSpace ℝ (Fin d)) :
    0 < ∫ w, gaussianKernel r z w ∂ν := by
  have hint : Integrable (gaussianKernel r z) ν := by
    have hcont : Continuous (fun w : EuclideanSpace ℝ (Fin d) ↦ gaussianKernel r z w) := by
      simp only [gaussianKernel_apply]; fun_prop
    refine Integrable.of_bound hcont.aestronglyMeasurable 1 (Eventually.of_forall fun w ↦ ?_)
    rw [Real.norm_of_nonneg (by simp only [gaussianKernel_apply]; positivity)]
    exact gaussianKernel_le_one hr z w
  have hnn : 0 ≤ᵐ[ν] fun w ↦ gaussianKernel r z w :=
    Eventually.of_forall fun _ ↦ by simp only [gaussianKernel_apply]; positivity
  refine lt_of_le_of_ne (integral_nonneg_of_ae hnn) (Ne.symm fun h0 ↦ ?_)
  have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnn hint).mp h0
  have huniv : ν Set.univ = 0 := measure_mono_null
    (fun w _ ↦ by simp only [gaussianKernel_apply]; exact (Real.exp_pos _).ne') hae0
  exact one_ne_zero ((measure_univ (μ := ν)).symm.trans huniv)

private lemma ring_inverse_smul_one {R : Type*} [Ring R] [Algebra ℝ R] {c : ℝ} (hc : c ≠ 0) :
    Ring.inverse (c • (1 : R)) = c⁻¹ • (1 : R) := by
  let u : Rˣ := ⟨c • 1, c⁻¹ • 1,
    by rw [smul_mul_smul_comm, mul_inv_cancel₀ hc, one_smul, one_mul],
    by rw [smul_mul_smul_comm, inv_mul_cancel₀ hc, one_smul, one_mul]⟩
  exact Ring.inverse_unit u

/-! ### Counterexamples 1 & 2: Omitted `0 < ρ x` and `ContinuousAt ρ x` in Lemma 6(1) -/

private def cubicStep (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if t < 1 then 3 * t ^ 2 - 2 * t ^ 3 else 1

private lemma cubicStep_bounds (t : ℝ) : 0 ≤ cubicStep t ∧ cubicStep t ≤ 1 := by
  unfold cubicStep
  split_ifs with h0 h1
  · exact ⟨le_rfl, zero_le_one⟩
  · have ht0 : 0 < t := lt_of_not_ge h0
    have hdiff : 1 - (3 * t ^ 2 - 2 * t ^ 3) = (t - 1) ^ 2 * (2 * t + 1) := by ring
    exact ⟨by nlinarith, by nlinarith [sq_nonneg (t - 1)]⟩
  · exact ⟨zero_le_one, le_rfl⟩

private lemma hasDerivAt_cubicStep (t : ℝ) :
    HasDerivAt cubicStep (if t ≤ 0 then 0 else if t < 1 then 6 * t - 6 * t ^ 2 else 0) t := by
  rcases lt_trichotomy t 0 with ht0 | rfl | ht0
  · have hev : cubicStep =ᶠ[𝓝 t] fun _ ↦ 0 := by
      filter_upwards [gt_mem_nhds ht0] with s hs; simp [cubicStep, hs.le]
    simp only [ht0.le, ↓reduceIte]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · have hc0 : cubicStep 0 = 0 := by unfold cubicStep; norm_num
    simp only [le_refl, ↓reduceIte, hasDerivAt_iff_isLittleO_nhds_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hrad : 0 < min 1 (c / 5) := lt_min zero_lt_one (div_pos hc (by norm_num))
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hrad] with h hh
    have hlt1 : |h| < 1 := lt_of_lt_of_le (by simpa using hh) (min_le_left _ _)
    have hltc : |h| < c / 5 := lt_of_lt_of_le (by simpa using hh) (min_le_right _ _)
    rw [zero_add, hc0, sub_zero, smul_zero, sub_zero]
    unfold cubicStep
    split_ifs with hle0 hlt1'
    · rw [norm_zero, Real.norm_eq_abs]; exact mul_nonneg hc.le (abs_nonneg h)
    · rw [Real.norm_eq_abs, Real.norm_eq_abs]
      have hh_pos : 0 < h := lt_of_not_ge hle0
      have habs : |3 * h ^ 2 - 2 * h ^ 3| ≤ 5 * h ^ 2 := by
        calc |3 * h ^ 2 - 2 * h ^ 3| ≤ |3 * h ^ 2| + |2 * h ^ 3| := abs_sub _ _
          _ = 3 * h ^ 2 + 2 * h ^ 3 := by
              rw [abs_of_pos (by positivity), abs_of_pos (by positivity)]
          _ ≤ 5 * h ^ 2 := by nlinarith
      calc |3 * h ^ 2 - 2 * h ^ 3| ≤ 5 * h ^ 2 := habs
        _ = (5 * |h|) * |h| := by rw [abs_of_pos hh_pos]; ring
        _ ≤ c * |h| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg h)
    · exfalso; linarith [(abs_lt.mp hlt1).2]
  · rcases lt_trichotomy t 1 with ht1 | rfl | ht1
    · have hev : cubicStep =ᶠ[𝓝 t] fun s ↦ 3 * s ^ 2 - 2 * s ^ 3 := by
        filter_upwards [Ioo_mem_nhds ht0 ht1] with s ⟨hs0, hs1⟩
        simp [cubicStep, not_le.mpr hs0, hs1]
      simp only [not_le.mpr ht0, ht1, ↓reduceIte]
      have hd : HasDerivAt (fun s : ℝ ↦ 3 * s ^ 2 - 2 * s ^ 3) (6 * t - 6 * t ^ 2) t := by
        convert ((hasDerivAt_pow 2 t).const_mul 3).sub ((hasDerivAt_pow 3 t).const_mul 2) using 1
        ring
      exact hd.congr_of_eventuallyEq hev
    · have hc1 : cubicStep 1 = 1 := by unfold cubicStep; norm_num
      simp only [show ¬(1 : ℝ) ≤ 0 by norm_num, lt_irrefl, ↓reduceIte,
        hasDerivAt_iff_isLittleO_nhds_zero]
      rw [Asymptotics.isLittleO_iff]
      intro c hc
      have hrad : 0 < min 1 (c / 5) := lt_min zero_lt_one (div_pos hc (by norm_num))
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hrad] with h hh
      have hlt1 : |h| < 1 := lt_of_lt_of_le (by simpa using hh) (min_le_left _ _)
      have hltc : |h| < c / 5 := lt_of_lt_of_le (by simpa using hh) (min_le_right _ _)
      have h1h_pos : 0 < 1 + h := by linarith [(abs_lt.mp hlt1).1]
      rw [hc1, smul_zero, sub_zero]
      unfold cubicStep
      simp only [not_le.mpr h1h_pos, ↓reduceIte]
      split_ifs with hlt
      · rw [Real.norm_eq_abs, Real.norm_eq_abs]
        have hpoly : 3 * (1 + h) ^ 2 - 2 * (1 + h) ^ 3 - 1 = -3 * h ^ 2 - 2 * h ^ 3 := by ring
        rw [hpoly]
        have hh_neg : h < 0 := by linarith
        have hcube_nn : 0 ≤ -2 * h ^ 3 := by nlinarith [sq_nonneg h]
        have habs : |-3 * h ^ 2 - 2 * h ^ 3| ≤ 5 * h ^ 2 := by
          calc |-3 * h ^ 2 - 2 * h ^ 3|
              = |-(3 * h ^ 2) - 2 * h ^ 3| := by ring_nf
            _ ≤ |-(3 * h ^ 2)| + |2 * h ^ 3| := abs_sub _ _
            _ = 3 * h ^ 2 + (-2 * h ^ 3) := by
                rw [abs_neg, abs_of_nonneg (by positivity), abs_of_nonpos (by nlinarith)]; ring
            _ ≤ 5 * h ^ 2 := by nlinarith [abs_lt.mp hlt1]
        calc |-3 * h ^ 2 - 2 * h ^ 3| ≤ 5 * h ^ 2 := habs
          _ = (5 * |h|) * |h| := by rw [← sq_abs]; ring
          _ ≤ c * |h| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg h)
      · rw [sub_self, norm_zero, Real.norm_eq_abs]; exact mul_nonneg hc.le (abs_nonneg h)
    · have hev : cubicStep =ᶠ[𝓝 t] fun _ ↦ 1 := by
        filter_upwards [lt_mem_nhds ht1] with s hs
        have hs0 : ¬ s ≤ 0 := by linarith
        have hs1 : ¬ s < 1 := not_lt.mpr hs.le
        simp [cubicStep, hs0, hs1]
      simp only [show ¬ t ≤ 0 by linarith, not_lt.mpr ht1.le, ↓reduceIte]
      exact (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hev

private def rhoUnif12 (z : E1) : ℝ :=
  (Set.Icc (1 : ℝ) 2).indicator (fun _ ↦ 1) (z.ofLp 0)

private lemma rhoUnif12_props :
    Measurable rhoUnif12 ∧ (∀ z, 0 ≤ rhoUnif12 z) ∧ (∀ z, rhoUnif12 z ≤ 1) ∧
    Integrable rhoUnif12 volume ∧ (∫ z, rhoUnif12 z = 1) ∧ ContinuousAt rhoUnif12 0 ∧
    rhoUnif12 0 = 0 := by
  have hmeas_coord : Measurable (fun z : E1 ↦ z.ofLp 0) :=
    (EuclideanSpace.proj (0 : Fin 1) : E1 →L[ℝ] ℝ).continuous.measurable
  have hmeas : Measurable rhoUnif12 :=
    (measurable_const.indicator measurableSet_Icc).comp hmeas_coord
  have hnn : ∀ z, 0 ≤ rhoUnif12 z := fun z ↦ by
    unfold rhoUnif12; by_cases h : z.ofLp 0 ∈ Set.Icc (1 : ℝ) 2 <;> simp [h]
  have hle1 : ∀ z, rhoUnif12 z ≤ 1 := fun z ↦ by
    unfold rhoUnif12; by_cases h : z.ofLp 0 ∈ Set.Icc (1 : ℝ) 2 <;> simp [h]
  have hint1D : Integrable ((Set.Icc (1 : ℝ) 2).indicator fun _ ↦ (1 : ℝ)) volume :=
    (integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
  have hint : Integrable rhoUnif12 volume := integrable_e1_of_real hint1D
  have hint_val : ∫ z, rhoUnif12 z = 1 := by
    rw [show (∫ z, rhoUnif12 z) = ∫ z : E1, (Set.Icc (1 : ℝ) 2).indicator (fun _ ↦ (1 : ℝ))
      (z.ofLp 0) from rfl, integral_e1_eq_real, integral_indicator measurableSet_Icc,
      integral_const, smul_eq_mul, mul_one]
    simp [Measure.real, Real.volume_Icc]; norm_num
  have hcont0 : ContinuousAt rhoUnif12 0 := by
    refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [Metric.ball_mem_nhds (0 : E1) (by norm_num : (0 : ℝ) < 1 / 2)] with z hz
    have hlt : |z.ofLp 0| < 1 / 2 := by
      rw [← norm_e1_eq_abs]; simpa [Metric.mem_ball, dist_zero_right] using hz
    have hnot : z.ofLp 0 ∉ Set.Icc (1 : ℝ) 2 := fun hmem ↦ by
      linarith [hmem.1, (abs_lt.mp hlt).2]
    simp [rhoUnif12, hnot]
  exact ⟨hmeas, hnn, hle1, hint, hint_val, hcont0, by simp [rhoUnif12]⟩

private lemma unif12_mean_and_linApprox_const {r : ℝ} (hr : 0 < r) (ξ : E1) :
    let ν := volume.withDensity (fun z ↦ ENNReal.ofReal (rhoUnif12 z))
    let A : E1 → ℝ := fun z ↦ cubicStep (z.ofLp 0)
    1 ≤ (meanFieldMean (meanFieldWeight (normalizedGaussianKernel 1 r) ν) ν 0).ofLp 0 ∧
    meanFieldCenteredLinApprox (meanFieldWeight (normalizedGaussianKernel 1 r) ν) ν A 0 ξ = 1 := by
  intro ν A
  obtain ⟨hmeas, hnn, hle1, hint, hint_val, _, _⟩ := rhoUnif12_props
  have : IsProbabilityMeasure ν :=
    isProbMeasure_withDensity_of_integral_one hmeas hnn hint hint_val
  let κr := meanFieldWeight (normalizedGaussianKernel 1 r) ν
  have hZr_pos : 0 < ∫ y, gaussianKernel r 0 y ∂ν := integral_gaussianKernel_pos ν hr 0
  have hκ_eq : ∀ z, κr 0 z = (∫ y, gaussianKernel r 0 y ∂ν)⁻¹ * gaussianKernel r 0 z := fun z ↦ by
    dsimp only [κr]
    rw [meanFieldWeight_normalizedGaussian_eq_gaussian 1 hr, meanFieldWeight_apply, div_eq_inv_mul]
  have hκ_nn : ∀ z, 0 ≤ κr 0 z := fun z ↦ by
    rw [hκ_eq z]; exact mul_nonneg (inv_nonneg.mpr hZr_pos.le)
      (by simp only [gaussianKernel_apply]; positivity)
  have hκ_int_vol : Integrable (fun z ↦ rhoUnif12 z * κr 0 z) volume := by
    have hrew : (fun z ↦ rhoUnif12 z * κr 0 z) =
        fun z ↦ (∫ y, gaussianKernel r 0 y ∂ν)⁻¹ * (gaussianKernel r 0 z * rhoUnif12 z) := by
      funext z; rw [hκ_eq z]; ring
    rw [hrew]
    refine (hint.mono' ?_ (Eventually.of_forall fun z ↦ ?_)).const_mul _
    · have hc : Continuous (fun z : E1 ↦ gaussianKernel r 0 z) := by
        simp only [gaussianKernel_apply]; fun_prop
      exact hc.aestronglyMeasurable.mul hmeas.aestronglyMeasurable
    · have hk0 : 0 ≤ gaussianKernel r 0 z := by simp only [gaussianKernel_apply]; positivity
      rw [Real.norm_of_nonneg (mul_nonneg hk0 (hnn z))]
      exact mul_le_of_le_one_left (hnn z) (gaussianKernel_le_one hr 0 z)
  have hκ_one : ∫ z, rhoUnif12 z * κr 0 z = 1 := by
    simp only [← smul_eq_mul]
    rw [← integral_withDensity_e1 hmeas hnn (fun z ↦ κr 0 z)]
    have hrew : (fun z ↦ κr 0 z) =
        fun z ↦ (∫ y, gaussianKernel r 0 y ∂ν)⁻¹ * gaussianKernel r 0 z := funext hκ_eq
    rw [hrew, integral_const_mul, inv_mul_cancel₀ hZr_pos.ne']
  have hmean_ge : 1 ≤ (meanFieldMean κr ν 0).ofLp 0 := by
    have hcoord : (meanFieldMean κr ν 0).ofLp 0 = ∫ z, rhoUnif12 z * (κr 0 z * z.ofLp 0) := by
      rw [meanFieldMean_apply, integral_withDensity_e1 hmeas hnn]
      have hrew : (fun z : E1 ↦ rhoUnif12 z • (κr 0 z • z)) =
          fun z ↦ (rhoUnif12 z * (κr 0 z * z.ofLp 0)) • e1Basis := by
        funext z
        conv_lhs => arg 2; arg 2; rw [eq_coord_smul_e1Basis z]
        rw [smul_smul, smul_smul, mul_assoc]
      rw [hrew, integral_smul_const, PiLp.smul_apply,
        show e1Basis.ofLp 0 = 1 by simp [e1Basis], smul_eq_mul, mul_one]
    have hc_κ0 : Continuous (fun z : E1 ↦ κr 0 z) := by
      rw [funext hκ_eq]
      have hc : Continuous (fun z : E1 ↦ gaussianKernel r 0 z) := by
        simp only [gaussianKernel_apply]; fun_prop
      exact continuous_const.mul hc
    have hint_z : Integrable (fun z ↦ rhoUnif12 z * (κr 0 z * z.ofLp 0)) volume := by
      refine (hκ_int_vol.const_mul 2).mono'
        (hmeas.aestronglyMeasurable.mul
          (hc_κ0.aestronglyMeasurable.mul
            (EuclideanSpace.proj (0 : Fin 1) : E1 →L[ℝ] ℝ).continuous.aestronglyMeasurable))
        (Eventually.of_forall fun z ↦ ?_)
      dsimp only
      by_cases hz : z.ofLp 0 ∈ Set.Icc (1 : ℝ) 2
      · have hr1 : rhoUnif12 z = 1 := by simp [rhoUnif12, hz]
        rw [hr1, one_mul, Real.norm_of_nonneg (mul_nonneg (hκ_nn z) (by linarith [hz.1]))]
        nlinarith [hz.2, hκ_nn z]
      · have hr0 : rhoUnif12 z = 0 := by simp [rhoUnif12, hz]
        simp [hr0]
    rw [hcoord, ← hκ_one]
    refine integral_mono hκ_int_vol hint_z fun z ↦ ?_
    dsimp only
    by_cases hz : z.ofLp 0 ∈ Set.Icc (1 : ℝ) 2
    · exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (hκ_nn z) hz.1) (hnn z)
    · have hr0 : rhoUnif12 z = 0 := by simp [rhoUnif12, hz]
      simp [hr0]
  have hA_supp : ∀ z, rhoUnif12 z * (κr 0 z * A z) = rhoUnif12 z * κr 0 z := fun z ↦ by
    by_cases hz : z.ofLp 0 ∈ Set.Icc (1 : ℝ) 2
    · have hAz : A z = 1 := by
        dsimp only [A, cubicStep]
        have h1 : ¬ z.ofLp 0 ≤ 0 := by linarith [hz.1]
        have h2 : ¬ z.ofLp 0 < 1 := not_lt.mpr hz.1
        simp [h1, h2]
      rw [hAz, mul_one]
    · have hr0 : rhoUnif12 z = 0 := by simp [rhoUnif12, hz]
      simp [hr0]
  have hμA_eq : meanFieldFeatureMean κr ν A 0 = 1 := by
    rw [meanFieldFeatureMean_apply, integral_withDensity_e1 hmeas hnn]
    simp only [smul_eq_mul]
    simp_rw [hA_supp]
    exact hκ_one
  have hcross_zero : meanFieldFeatureParamCovOp κr ν A 0 = 0 := by
    rw [meanFieldFeatureParamCovOp_apply, hμA_eq, integral_withDensity_e1 hmeas hnn]
    have hzero_pt : (fun z : E1 ↦ rhoUnif12 z • (κr 0 z •
        (innerSL ℝ (z - meanFieldMean κr ν 0)).smulRight (A z - 1))) = 0 := by
      funext z
      by_cases hz : z.ofLp 0 ∈ Set.Icc (1 : ℝ) 2
      · have hAz : A z = 1 := by
          dsimp only [A, cubicStep]
          have h1 : ¬ z.ofLp 0 ≤ 0 := by linarith [hz.1]
          have h2 : ¬ z.ofLp 0 < 1 := not_lt.mpr hz.1
          simp [h1, h2]
        rw [hAz, sub_self, ContinuousLinearMap.smulRight_zero, smul_zero, smul_zero]; rfl
      · have hr0 : rhoUnif12 z = 0 := by simp [rhoUnif12, hz]
        rw [hr0, zero_smul]; rfl
    rw [hzero_pt, Pi.zero_def, integral_zero]
  have hD_zero : meanFieldApproxDeriv κr ν A 0 = 0 := by
    rw [meanFieldApproxDeriv_def, hcross_zero, ContinuousLinearMap.zero_comp]
  have hA_μ : A (meanFieldMean κr ν 0) = 1 := by
    dsimp only [A, cubicStep]
    have h1 : ¬ (meanFieldMean κr ν 0).ofLp 0 ≤ 0 := by linarith [hmean_ge]
    have h2 : ¬ (meanFieldMean κr ν 0).ofLp 0 < 1 := not_lt.mpr hmean_ge
    simp only [h1, h2, ↓reduceIte]
  have hlin : meanFieldCenteredLinApprox κr ν A 0 ξ = 1 := by
    rw [meanFieldCenteredLinApprox_apply, hA_μ, hD_zero, zero_apply, add_zero]
  exact ⟨hmean_ge, hlin⟩

/-- Sharpness of `0 < ρ x` in Lemma 6(1): there exist a bounded non-negative Lebesgue probability
density `ρ` (`0 ≤ ρ ≤ 1`) continuous at `x = 0` with `ρ 0 = 0` (`0 ∉ supp ν = [1, 2]`), and a
globally bounded `C^1` forward map `A : EuclideanSpace ℝ (Fin 1) → ℝ` (`0 ≤ A ≤ 1`,
`Differentiable ℝ A`, `A ∈ L^1(ν)`) with `HasFDerivAt A 0 0` and `A 0 = 0`, such that as `r ↘ 0`
neither `meanFieldMean` converges to `0` nor `meanFieldCenteredLinApprox` converges to
`A 0 + 0 (ξ - 0) = 0` for any `ξ`. -/
theorem exists_outside_support_not_tendsto_meanFieldCenteredLinApprox_nhdsGT :
    ∃ (ρ : EuclideanSpace ℝ (Fin 1) → ℝ) (A : EuclideanSpace ℝ (Fin 1) → ℝ),
      let ν := volume.withDensity (fun z ↦ ENNReal.ofReal (ρ z))
      Measurable ρ ∧ (∀ z, 0 ≤ ρ z) ∧ (∀ z, ρ z ≤ 1) ∧ Integrable ρ volume ∧
      IsProbabilityMeasure ν ∧ ContinuousAt ρ 0 ∧
      Differentiable ℝ A ∧ (∀ z, 0 ≤ A z ∧ A z ≤ 1) ∧ Integrable A ν ∧
      HasFDerivAt A (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) 0 ∧
      ¬ Tendsto (fun r ↦ meanFieldMean (meanFieldWeight (normalizedGaussianKernel 1 r) ν) ν 0)
          (𝓝[>] 0) (𝓝 0) ∧
      ∀ ξ, ¬ Tendsto (fun r ↦ meanFieldCenteredLinApprox
          (meanFieldWeight (normalizedGaussianKernel 1 r) ν) ν A 0 ξ)
          (𝓝[>] 0) (𝓝 (A 0 + (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) (ξ - 0))) := by
  obtain ⟨hmeas, hnn, hle1, hint, hint_val, hcont0, _⟩ := rhoUnif12_props
  let ν := volume.withDensity (fun z ↦ ENNReal.ofReal (rhoUnif12 z))
  have hprob : IsProbabilityMeasure ν :=
    isProbMeasure_withDensity_of_integral_one hmeas hnn hint hint_val
  let A : E1 → ℝ := fun z ↦ cubicStep (z.ofLp 0)
  have hA_fderiv : ∀ z : E1, HasFDerivAt A
      ((if z.ofLp 0 ≤ 0 then 0 else if z.ofLp 0 < 1 then 6 * z.ofLp 0 - 6 * z.ofLp 0 ^ 2 else 0) •
        (EuclideanSpace.proj (0 : Fin 1) : E1 →L[ℝ] ℝ)) z := fun z ↦
    (hasDerivAt_cubicStep ((EuclideanSpace.proj (0 : Fin 1) : E1 →L[ℝ] ℝ) z)).comp_hasFDerivAt z
      (EuclideanSpace.proj (0 : Fin 1) : E1 →L[ℝ] ℝ).hasFDerivAt
  have hA_diff : Differentiable ℝ A := fun z ↦ (hA_fderiv z).differentiableAt
  have hA_diff0 : HasFDerivAt A (0 : E1 →L[ℝ] ℝ) 0 := by
    have h0 := hA_fderiv 0
    simpa using h0
  have hA_int : Integrable A ν := by
    have := hprob
    refine (integrable_const (1 : ℝ)).mono' hA_diff.continuous.aestronglyMeasurable
      (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (cubicStep_bounds _).1]
    exact (cubicStep_bounds _).2
  refine ⟨rhoUnif12, A, hmeas, hnn, hle1, hint, hprob, hcont0, hA_diff,
    fun z ↦ cubicStep_bounds (z.ofLp 0), hA_int, hA_diff0, ?_, fun ξ ↦ ?_⟩
  · intro hlim
    obtain ⟨r, hr0, hr_dist⟩ := (Eventually.and eventually_mem_nhdsWithin
      (Metric.tendsto_nhds.mp hlim (1 / 2) (by norm_num))).exists
    have hge1 := (unif12_mean_and_linApprox_const hr0 0).1
    have hnorm : ‖meanFieldMean (meanFieldWeight (normalizedGaussianKernel 1 r) ν) ν 0‖ < 1 / 2 :=
      by simpa [dist_zero_right] using hr_dist
    rw [norm_e1_eq_abs] at hnorm
    linarith [le_abs_self (meanFieldMean (meanFieldWeight (normalizedGaussianKernel 1 r) ν) ν 0
      |>.ofLp 0)]
  · intro hlim
    have hA0 : A 0 + (0 : E1 →L[ℝ] ℝ) (ξ - 0) = 0 := by simp [A, cubicStep]
    rw [hA0] at hlim
    have hev1 : (fun r ↦ meanFieldCenteredLinApprox
        (meanFieldWeight (normalizedGaussianKernel 1 r) ν) ν A 0 ξ) =ᶠ[𝓝[>] 0] fun _ ↦ 1 :=
      eventually_mem_nhdsWithin.mono fun _ hr ↦ (unif12_mean_and_linApprox_const hr ξ).2
    have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique (tendsto_const_nhds.congr' hev1.symm) hlim
    norm_num at h10

/-- Sharpness of `ContinuousAt ρ x` in Lemma 6(1): modifying `rhoUnif12` on the Lebesgue-null
singleton `{0}` so that `ρ 0 = 1 > 0` satisfies `Measurable ρ`, `0 ≤ ρ ≤ 1`,
`IsProbabilityMeasure ν`, `0 < ρ 0`, and `Differentiable ℝ A`, yet `meanFieldMean` and
`meanFieldCenteredLinApprox` still fail to converge to `0` and `A 0 + DA (ξ - 0)` as `r ↘ 0`. -/
theorem exists_discontinuous_density_not_tendsto_meanFieldCenteredLinApprox :
    ∃ (ρ : EuclideanSpace ℝ (Fin 1) → ℝ) (A : EuclideanSpace ℝ (Fin 1) → ℝ),
      let ν := volume.withDensity (fun z ↦ ENNReal.ofReal (ρ z))
      Measurable ρ ∧ (∀ z, 0 ≤ ρ z) ∧ (∀ z, ρ z ≤ 1) ∧ Integrable ρ volume ∧
      IsProbabilityMeasure ν ∧ 0 < ρ 0 ∧
      Differentiable ℝ A ∧ (∀ z, 0 ≤ A z ∧ A z ≤ 1) ∧ Integrable A ν ∧
      HasFDerivAt A (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) 0 ∧
      ¬ Tendsto (fun r ↦ meanFieldMean (meanFieldWeight (normalizedGaussianKernel 1 r) ν) ν 0)
          (𝓝[>] 0) (𝓝 0) ∧
      ∀ ξ, ¬ Tendsto (fun r ↦ meanFieldCenteredLinApprox
          (meanFieldWeight (normalizedGaussianKernel 1 r) ν) ν A 0 ξ)
          (𝓝[>] 0) (𝓝 (A 0 + (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) (ξ - 0))) := by
  classical
  obtain ⟨hmeas0, hnn0, hle10, hint0, hint_val0, _, _⟩ := rhoUnif12_props
  let ρ : E1 → ℝ := fun z ↦ if z = 0 then 1 else rhoUnif12 z
  have hae : ρ =ᵐ[volume] rhoUnif12 := by
    have h0 : volume ({0} : Set E1) = 0 := measure_singleton (0 : E1)
    rw [EventuallyEq, ae_iff]
    refine measure_mono_null (fun z hz ↦ ?_) h0
    by_cases hz0 : z = 0
    · exact hz0
    · exfalso; exact hz (by simp [ρ, hz0])
  have hν_eq : volume.withDensity (fun z ↦ ENNReal.ofReal (ρ z)) =
      volume.withDensity (fun z ↦ ENNReal.ofReal (rhoUnif12 z)) :=
    withDensity_congr_ae (hae.mono fun z hz ↦ by dsimp only; rw [hz])
  have hmeas : Measurable ρ := Measurable.ite (measurableSet_singleton 0) measurable_const hmeas0
  have hnn : ∀ z, 0 ≤ ρ z := fun z ↦ by dsimp [ρ]; split_ifs <;> [exact zero_le_one; exact hnn0 z]
  have hle1 : ∀ z, ρ z ≤ 1 := fun z ↦ by dsimp [ρ]; split_ifs <;> [exact le_rfl; exact hle10 z]
  have hint : Integrable ρ volume := hint0.congr hae.symm
  let A1 : E1 → ℝ := fun z ↦ cubicStep (z.ofLp 0)
  have hA1_fderiv : ∀ z : E1, HasFDerivAt A1
      ((if z.ofLp 0 ≤ 0 then 0 else if z.ofLp 0 < 1 then 6 * z.ofLp 0 - 6 * z.ofLp 0 ^ 2 else 0) •
        (EuclideanSpace.proj (0 : Fin 1) : E1 →L[ℝ] ℝ)) z := fun z ↦
    (hasDerivAt_cubicStep ((EuclideanSpace.proj (0 : Fin 1) : E1 →L[ℝ] ℝ) z)).comp_hasFDerivAt z
      (EuclideanSpace.proj (0 : Fin 1) : E1 →L[ℝ] ℝ).hasFDerivAt
  have hA1_diff : Differentiable ℝ A1 := fun z ↦ (hA1_fderiv z).differentiableAt
  have hA1_diff0 : HasFDerivAt A1 (0 : E1 →L[ℝ] ℝ) 0 := by simpa using hA1_fderiv 0
  have hprob : IsProbabilityMeasure (volume.withDensity (fun z ↦ ENNReal.ofReal (ρ z))) := by
    rw [hν_eq]; exact isProbMeasure_withDensity_of_integral_one hmeas0 hnn0 hint0 hint_val0
  have hA1_int : Integrable A1 (volume.withDensity (fun z ↦ ENNReal.ofReal (ρ z))) := by
    have := hprob
    refine (integrable_const (1 : ℝ)).mono' hA1_diff.continuous.aestronglyMeasurable
      (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (cubicStep_bounds _).1]; exact (cubicStep_bounds _).2
  refine ⟨ρ, A1, hmeas, hnn, hle1, hint, hprob, by simp [ρ], hA1_diff,
    fun z ↦ cubicStep_bounds (z.ofLp 0), hA1_int, hA1_diff0, ?_, fun ξ ↦ ?_⟩
  · rw [hν_eq]; intro hlim
    obtain ⟨r, hr0, hr_dist⟩ := (Eventually.and eventually_mem_nhdsWithin
      (Metric.tendsto_nhds.mp hlim (1 / 2) (by norm_num))).exists
    have hge1 := (unif12_mean_and_linApprox_const hr0 0).1
    have hnorm := norm_e1_eq_abs
      (meanFieldMean (meanFieldWeight (normalizedGaussianKernel 1 r)
        (volume.withDensity fun z ↦ ENNReal.ofReal (rhoUnif12 z)))
        (volume.withDensity fun z ↦ ENNReal.ofReal (rhoUnif12 z)) 0)
    have hlt : ‖meanFieldMean (meanFieldWeight (normalizedGaussianKernel 1 r)
        (volume.withDensity fun z ↦ ENNReal.ofReal (rhoUnif12 z)))
        (volume.withDensity fun z ↦ ENNReal.ofReal (rhoUnif12 z)) 0‖ < 1 / 2 :=
      by simpa [dist_zero_right] using hr_dist
    rw [hnorm] at hlt
    linarith [le_abs_self (meanFieldMean (meanFieldWeight (normalizedGaussianKernel 1 r)
      (volume.withDensity fun z ↦ ENNReal.ofReal (rhoUnif12 z)))
      (volume.withDensity fun z ↦ ENNReal.ofReal (rhoUnif12 z)) 0 |>.ofLp 0)]
  · rw [hν_eq]; intro hlim
    have hA0 : A1 0 + (0 : E1 →L[ℝ] ℝ) (ξ - 0) = 0 := by simp [A1, cubicStep]
    rw [hA0] at hlim
    have hev1 : (fun r ↦ meanFieldCenteredLinApprox
        (meanFieldWeight (normalizedGaussianKernel 1 r)
          (volume.withDensity fun z ↦ ENNReal.ofReal (rhoUnif12 z)))
        (volume.withDensity fun z ↦ ENNReal.ofReal (rhoUnif12 z)) A1 0 ξ) =ᶠ[𝓝[>] 0] fun _ ↦ 1 :=
      eventually_mem_nhdsWithin.mono fun _ hr ↦ (unif12_mean_and_linApprox_const hr ξ).2
    have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique (tendsto_const_nhds.congr' hev1.symm) hlim
    norm_num at h10

/-! ### Counterexample 3: Divergence of Local Gaussian Feature Integral Without Growth Control -/

/-- Without `A ∈ L^1(ν)` or sub-Gaussian growth control, even when `ν = N(0, 1)` is the smooth
standard Gaussian probability measure (`normalizedGaussianKernel 1 1 0`) and
`A(z) = Real.exp ((z 0) ^ 4)` is `C^∞` on `EuclideanSpace ℝ (Fin 1)`, the local Gaussian
feature-mean integrand `z ↦ normalizedGaussianKernel 1 r 0 z * A z` fails to be `ν`-integrable for
every bandwidth `r ≥ 1`. -/
theorem not_integrable_gaussianKernel_exp_quartic {r : ℝ} (hr : 1 ≤ r) :
    let ν := volume.withDensity (fun z : EuclideanSpace ℝ (Fin 1) ↦
      ENNReal.ofReal (normalizedGaussianKernel 1 1 0 z))
    ¬ Integrable (fun z : EuclideanSpace ℝ (Fin 1) ↦
        normalizedGaussianKernel 1 r 0 z * Real.exp (z.ofLp 0 ^ 4)) ν := by
  intro ν hint
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hc_k1 : Continuous (fun z : E1 ↦ normalizedGaussianKernel 1 1 0 z) := by
    simp only [normalizedGaussianKernel_apply]; fun_prop
  have hk1_nn : ∀ z : E1, 0 ≤ normalizedGaussianKernel 1 1 0 z := fun z ↦ by
    simp only [normalizedGaussianKernel_apply]; positivity
  rw [integrable_withDensity_e1_iff hc_k1.measurable hk1_nn] at hint
  set f : E1 → ℝ := fun z ↦ normalizedGaussianKernel 1 1 0 z *
    (normalizedGaussianKernel 1 r 0 z * Real.exp (z.ofLp 0 ^ 4))
  have hf_int : Integrable f volume := hint
  have hf_nn : ∀ z, 0 ≤ f z := fun z ↦ by
    dsimp only [f]; exact mul_nonneg (hk1_nn z)
      (mul_nonneg (by simp only [normalizedGaussianKernel_apply]; positivity) (Real.exp_nonneg _))
  let c : ℝ := (2 * Real.pi * 1) ^ (-(1 : ℝ) / 2) * (2 * Real.pi * r) ^ (-(1 : ℝ) / 2)
  have hc_pos : 0 < c := by dsimp [c]; positivity
  obtain ⟨N, hN⟩ := exists_nat_gt ((∫ z, f z) / c)
  have hchar_int1D : Integrable ((Set.Icc (2 : ℝ) (2 + (N : ℝ))).indicator fun _ ↦ c) volume :=
    (integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
  have hchar_int : Integrable (fun z : E1 ↦
      (Set.Icc (2 : ℝ) (2 + (N : ℝ))).indicator (fun _ ↦ c) (z.ofLp 0)) volume :=
    integrable_e1_of_real hchar_int1D
  have hle_int : (∫ z : E1,
      (Set.Icc (2 : ℝ) (2 + (N : ℝ))).indicator (fun _ ↦ c) (z.ofLp 0)) ≤ ∫ z, f z := by
    refine integral_mono hchar_int hf_int fun z ↦ ?_
    dsimp only
    by_cases hz : z.ofLp 0 ∈ Set.Icc (2 : ℝ) (2 + (N : ℝ))
    · rw [Set.indicator_of_mem hz]
      have ht2 : 2 ≤ z.ofLp 0 := hz.1
      have hnorm_sq : ‖(0 : E1) - z‖ ^ 2 = z.ofLp 0 ^ 2 := by
        rw [zero_sub, norm_neg, norm_e1_eq_abs, sq_abs]
      have hexp_ge1 : 1 ≤ Real.exp (-z.ofLp 0 ^ 2 / 2) *
          (Real.exp (-z.ofLp 0 ^ 2 / (2 * r)) * Real.exp (z.ofLp 0 ^ 4)) := by
        rw [← Real.exp_add, ← Real.exp_add, Real.one_le_exp_iff]
        have h1 : z.ofLp 0 ^ 2 / (2 * r) ≤ z.ofLp 0 ^ 2 / 2 :=
          div_le_div_of_nonneg_left (sq_nonneg _) zero_lt_two (by linarith)
        have h2 : z.ofLp 0 ^ 2 ≤ z.ofLp 0 ^ 4 := by
          calc z.ofLp 0 ^ 2 = 1 * z.ofLp 0 ^ 2 := (one_mul _).symm
            _ ≤ z.ofLp 0 ^ 2 * z.ofLp 0 ^ 2 :=
                mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
            _ = z.ofLp 0 ^ 4 := by ring
        have hrew : -z.ofLp 0 ^ 2 / 2 + (-z.ofLp 0 ^ 2 / (2 * r) + z.ofLp 0 ^ 4) =
            z.ofLp 0 ^ 4 - z.ofLp 0 ^ 2 / 2 - z.ofLp 0 ^ 2 / (2 * r) := by ring
        linarith
      dsimp only [f, c]
      simp only [normalizedGaussianKernel_apply, Nat.cast_one, hnorm_sq, mul_one]
      calc (2 * Real.pi) ^ (-(1 : ℝ) / 2) * (2 * Real.pi * r) ^ (-(1 : ℝ) / 2)
          = ((2 * Real.pi) ^ (-(1 : ℝ) / 2) * (2 * Real.pi * r) ^ (-(1 : ℝ) / 2)) * 1 :=
            (mul_one _).symm
        _ ≤ ((2 * Real.pi) ^ (-(1 : ℝ) / 2) * (2 * Real.pi * r) ^ (-(1 : ℝ) / 2)) *
              (Real.exp (-z.ofLp 0 ^ 2 / 2) *
                (Real.exp (-z.ofLp 0 ^ 2 / (2 * r)) * Real.exp (z.ofLp 0 ^ 4))) :=
            mul_le_mul_of_nonneg_left hexp_ge1 (by positivity)
        _ = _ := by ring
    · rw [Set.indicator_of_notMem hz]; exact hf_nn z
  have hval : (∫ z : E1,
      (Set.Icc (2 : ℝ) (2 + (N : ℝ))).indicator (fun _ ↦ c) (z.ofLp 0)) = c * (N : ℝ) := by
    rw [integral_e1_eq_real, integral_indicator measurableSet_Icc, integral_const, smul_eq_mul]
    have hvol : (volume.restrict (Set.Icc (2 : ℝ) (2 + (N : ℝ)))).real Set.univ = (N : ℝ) := by
      simp [Measure.real, Real.volume_Icc]
    rw [hvol, mul_comm]
  rw [hval] at hle_int
  have hlt : ∫ z, f z < c * (N : ℝ) := by
    have := (div_lt_iff₀ hc_pos).mp hN
    linarith
  linarith

/-! ### Counterexample 4: `meanFieldQuadApprox` Does Not Vanish as `r → ∞` -/

/-- Counterexample to the literal equation `A_x^{(2)} = 0` (as `r → ∞`) at `article_v4.tex:504`:
for the standard Gaussian probability measure `ν = N(0, 1)` on `EuclideanSpace ℝ (Fin 1)`
(`MemLp id 2 ν`, `IsUnit C_0`) and smooth quadratic map `A(z) = ‖z‖^2` (`MemLp A 2 ν`),
`meanFieldQuadApprox` converges to `1` (not `0`) as `r → ∞` for every `(x, ξ)`. -/
theorem exists_absCont_probMeasure_not_tendsto_meanFieldQuadApprox_atTop_zero :
    ∃ (ρ : EuclideanSpace ℝ (Fin 1) → ℝ) (A : EuclideanSpace ℝ (Fin 1) → ℝ),
      let ν := volume.withDensity (fun z ↦ ENNReal.ofReal (ρ z))
      Continuous ρ ∧ (∀ z, 0 < ρ z) ∧ IsProbabilityMeasure ν ∧
      MemLp id 2 ν ∧ MemLp A 2 ν ∧ IsUnit (meanFieldCovOp (fun _ _ ↦ 1) ν 0) ∧
      (∀ x ξ, Tendsto (fun r ↦ meanFieldQuadApprox
          (meanFieldWeight (normalizedGaussianKernel 1 r) ν) ν A x ξ) atTop (𝓝 1)) ∧
      (∀ x ξ, ¬ Tendsto (fun r ↦ meanFieldQuadApprox
          (meanFieldWeight (normalizedGaussianKernel 1 r) ν) ν A x ξ) atTop (𝓝 0)) := by
  let ρ : E1 → ℝ := fun z ↦ normalizedGaussianKernel 1 1 0 z
  let ν : Measure E1 := volume.withDensity (fun z ↦ ENNReal.ofReal (ρ z))
  let A : E1 → ℝ := fun z ↦ ‖z‖ ^ 2
  have hρ_cont : Continuous ρ := by simp only [ρ, normalizedGaussianKernel_apply]; fun_prop
  have hρ_pos : ∀ z, 0 < ρ z := fun z ↦ by
    simp only [ρ, normalizedGaussianKernel_apply]; positivity
  have hρ_nn : ∀ z, 0 ≤ ρ z := fun z ↦ (hρ_pos z).le
  have hprob : IsProbabilityMeasure ν :=
    isProbMeasure_withDensity_of_integral_one hρ_cont.measurable hρ_nn
      (integrable_standardGaussian 1) (integral_standardGaussian_eq_one 1)
  have := hprob
  have hid2 : MemLp id 2 ν := by
    refine (memLp_two_iff_integrable_sq_norm continuous_id.aestronglyMeasurable).mpr ?_
    rw [integrable_withDensity_e1_iff hρ_cont.measurable hρ_nn]
    exact (integrable_norm_pow_mul_standardGaussian 1 2).congr
      (Eventually.of_forall fun z ↦ by dsimp [ρ]; ring)
  have hA2 : MemLp A 2 ν := by
    have hcA : Continuous A := by dsimp [A]; fun_prop
    refine (memLp_two_iff_integrable_sq_norm hcA.aestronglyMeasurable).mpr ?_
    rw [integrable_withDensity_e1_iff hρ_cont.measurable hρ_nn]
    refine (integrable_norm_pow_mul_standardGaussian 1 4).congr (Eventually.of_forall fun z ↦ ?_)
    dsimp [ρ, A]
    rw [sq_abs]
    ring
  have hμ0 : meanFieldMean (fun _ _ ↦ 1) ν 0 = 0 := by
    rw [meanFieldMean_apply, integral_withDensity_e1 hρ_cont.measurable hρ_nn]
    simpa [ρ] using integral_standardGaussian_smul_id 1
  have hC0 : meanFieldCovOp (fun _ _ ↦ 1) ν 0 = 1 := by
    rw [meanFieldCovOp_apply, hμ0, integral_withDensity_e1 hρ_cont.measurable hρ_nn]
    simpa [ρ] using integral_standardGaussian_smul_inner_smulRight 1
  have hunit : IsUnit (meanFieldCovOp (fun _ _ ↦ 1) ν 0) := by rw [hC0]; exact isUnit_one
  have hμA0 : meanFieldFeatureMean (fun _ _ ↦ 1) ν A 0 = 1 := by
    have hid_op := integral_standardGaussian_smul_inner_smulRight 1
    have h1 : ⟪(1 : E1 →L[ℝ] E1) e1Basis, e1Basis⟫_ℝ = 1 := by
      rw [one_apply_eq_self, inner_e1Basis_self]
    rw [← hid_op] at h1
    have hint_op : Integrable (fun w : E1 ↦
        normalizedGaussianKernel 1 1 0 w • (innerSL ℝ w).smulRight w) volume := by
      refine (integrable_norm_pow_mul_standardGaussian 1 2).mono'
        (Continuous.aestronglyMeasurable (by simp only [normalizedGaussianKernel_apply]; fun_prop))
        (Eventually.of_forall fun w ↦ ?_)
      rw [norm_smul, Real.norm_of_nonneg (hρ_nn w), mul_comm, sq]
      refine mul_le_mul_of_nonneg_right ?_ (hρ_nn w)
      refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg w) (norm_nonneg w))
        fun v ↦ ?_
      simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
      rw [norm_smul, Real.norm_eq_abs]
      calc |⟪w, v⟫_ℝ| * ‖w‖ ≤ (‖w‖ * ‖v‖) * ‖w‖ :=
            mul_le_mul_of_nonneg_right (abs_real_inner_le_norm w v) (norm_nonneg w)
        _ = (‖w‖ * ‖w‖) * ‖v‖ := by ring
    have hv_int : Integrable (fun w : E1 ↦
        (normalizedGaussianKernel 1 1 0 w • (innerSL ℝ w).smulRight w) e1Basis) volume :=
      (ContinuousLinearMap.apply ℝ E1 e1Basis).integrable_comp hint_op
    rw [ContinuousLinearMap.integral_apply hint_op e1Basis, real_inner_comm e1Basis _,
      ← innerSL_apply_apply ℝ e1Basis, ← (innerSL ℝ e1Basis).integral_comp_comm hv_int] at h1
    rw [meanFieldFeatureMean_apply, integral_withDensity_e1 hρ_cont.measurable hρ_nn]
    refine Eq.trans ?_ h1
    refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    simp only [ρ, A, smul_eq_mul, smul_apply, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, real_inner_smul_right, inner_e1_eq_mul]
    have he0 : e1Basis.ofLp 0 = 1 := by simp [e1Basis]
    rw [norm_e1_eq_abs, sq_abs, he0]; ring
  have hD0 : meanFieldApproxDeriv (fun _ _ ↦ 1) ν A 0 = 0 := by
    have hcross0 : meanFieldFeatureParamCovOp (fun _ _ ↦ 1) ν A 0 = 0 := by
      rw [meanFieldFeatureParamCovOp_apply, hμ0, hμA0,
        integral_withDensity_e1 hρ_cont.measurable hρ_nn]
      simp only [one_smul]
      refine ContinuousLinearMap.ext fun v ↦ ?_
      have hint_c : Integrable (fun z : E1 ↦ ρ z •
          (innerSL ℝ (z - 0)).smulRight (A z - 1)) volume := by
        refine ((integrable_norm_pow_mul_standardGaussian 1 3).add
          (integrable_norm_pow_mul_standardGaussian 1 1)).mono'
          (Continuous.aestronglyMeasurable
            (by simp only [ρ, A, normalizedGaussianKernel_apply]; fun_prop))
          (Eventually.of_forall fun z ↦ ?_)
        dsimp only [Pi.add_apply, ρ, A]
        rw [norm_smul, Real.norm_of_nonneg (hρ_nn z), sub_zero]
        have hop : ‖(innerSL ℝ z).smulRight (‖z‖ ^ 2 - 1)‖ ≤ ‖z‖ * (‖z‖ ^ 2 + 1) := by
          refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
          simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
          rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
          have habs : |‖z‖ ^ 2 - 1| ≤ ‖z‖ ^ 2 + 1 :=
            (abs_sub _ _).trans (by rw [abs_of_nonneg (sq_nonneg _), abs_one])
          calc |⟪z, u⟫_ℝ| * |‖z‖ ^ 2 - 1|
              ≤ (‖z‖ * ‖u‖) * (‖z‖ ^ 2 + 1) :=
                mul_le_mul (abs_real_inner_le_norm z u) habs (abs_nonneg _) (by positivity)
            _ = (‖z‖ * (‖z‖ ^ 2 + 1)) * ‖u‖ := by ring
        calc normalizedGaussianKernel 1 1 0 z * ‖(innerSL ℝ z).smulRight (‖z‖ ^ 2 - 1)‖
            ≤ normalizedGaussianKernel 1 1 0 z * (‖z‖ * (‖z‖ ^ 2 + 1)) :=
              mul_le_mul_of_nonneg_left hop (hρ_nn z)
          _ = ‖z‖ ^ 3 * normalizedGaussianKernel 1 1 0 z +
                ‖z‖ ^ 1 * normalizedGaussianKernel 1 1 0 z := by ring
      rw [ContinuousLinearMap.integral_apply hint_c v, zero_apply]
      have hrew : (fun z : E1 ↦ (ρ z • (innerSL ℝ (z - 0)).smulRight (A z - 1)) v) =
          fun z : E1 ↦ normalizedGaussianKernel 1 1 0 z * (z.ofLp 0 * v.ofLp 0) *
            (z.ofLp 0 ^ 2 - 1) := by
        funext z
        simp only [ρ, A, sub_zero, smul_apply, ContinuousLinearMap.smulRight_apply,
          innerSL_apply_apply, smul_eq_mul, inner_e1_eq_mul, norm_e1_eq_abs, sq_abs]
        ring
      let g1D : ℝ → ℝ := fun t ↦
        ((2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-t ^ 2 / 2)) *
          (t * v.ofLp 0) * (t ^ 2 - 1)
      have hg1D_eq : (∫ z : E1, normalizedGaussianKernel 1 1 0 z * (z.ofLp 0 * v.ofLp 0) *
          (z.ofLp 0 ^ 2 - 1)) = ∫ t : ℝ, g1D t := by
        rw [← integral_e1_eq_real g1D]
        refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
        simp only [g1D, normalizedGaussianKernel_apply, Nat.cast_one, mul_one, zero_sub,
          norm_neg, norm_e1_eq_abs, sq_abs]
      rw [hrew, hg1D_eq]
      have hsym := (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
        (MeasurableEquiv.neg ℝ).measurableEmbedding g1D
      have hodd : (fun t : ℝ ↦ g1D (-t)) = fun t ↦ -g1D t := by
        funext t; dsimp only [g1D]
        have ht2 : (-t) ^ 2 = t ^ 2 := by ring
        rw [ht2]; ring
      rw [hodd, integral_neg] at hsym
      linarith
    rw [meanFieldApproxDeriv_def, hcross0, ContinuousLinearMap.zero_comp]
  have hlim1 : ∀ x ξ : E1, Tendsto (fun r ↦ meanFieldQuadApprox
      (meanFieldWeight (normalizedGaussianKernel 1 r) ν) ν A x ξ) atTop (𝓝 1) := fun x ξ ↦ by
    have h := tendsto_meanFieldQuadApprox_atTop ν hid2 hA2 hunit x ξ
    rw [meanFieldLinApprox_apply, hμA0, hD0, zero_apply, add_zero] at h
    exact h
  refine ⟨ρ, A, hρ_cont, hρ_pos, hprob, hid2, hA2, hunit, hlim1, fun x ξ h0 ↦ ?_⟩
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique (hlim1 x ξ) h0
  norm_num at h10

end LimitCounterexamples

end Papers.arxiv_2402_00027
