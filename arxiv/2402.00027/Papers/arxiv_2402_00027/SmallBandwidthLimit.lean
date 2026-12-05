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

import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Papers.arxiv_2402_00027.GaussianMoments

/-!
# Small-Bandwidth Gaussian Concentration Asymptotics (`r ↘ 0`)

Rigorous Laplace-concentration asymptotics for the mean-field local moments, approximate
derivative $\underline{D}_{\kappa_r} A(x)$, and centered linear approximation
$\underline{\widetilde{A}}_x(\xi)$ as the Gaussian kernel bandwidth $r \searrow 0$, proved under
sharp local regularity at $x$ and global $L^1(\nu)$ integrability (without any global Lipschitz,
compact-support, or global density-boundedness restriction).

## Main declarations

* `Papers.arxiv_2402_00027.tendsto_meanFieldCenteredLinApprox_nhdsGT`: for any finite-dimensional
  Euclidean space `EuclideanSpace ℝ (Fin d)`, Lebesgue-absolutely-continuous measure
  `ν = volume.withDensity (fun z ↦ ENNReal.ofReal (ρ z))` with measurable, non-negative, Lebesgue
  integrable density `ρ` that is continuous at `x` with `0 < ρ x`, and any `ν`-integrable forward
  map `A : EuclideanSpace ℝ (Fin d) → F` Fréchet differentiable at `x` with derivative `DA`, as
  `r ↘ 0`:
  1. `meanFieldMean (meanFieldWeight (normalizedGaussianKernel d r) ν) ν x → x`,
  2. `meanFieldApproxDeriv (meanFieldWeight (normalizedGaussianKernel d r) ν) ν A x → DA`, and
  3. `meanFieldCenteredLinApprox (meanFieldWeight (normalizedGaussianKernel d r) ν) ν A x ξ →
      A x + DA (ξ - x)`.
* `Papers.arxiv_2402_00027.tendsto_meanFieldCenteredLinApprox_nhdsGT_of_polyGrowth`: polynomial
  growth specialization covering polynomial and smooth nonlinear forward maps (`u^2`, Himmelblau,
  `x + 0.75 x^2`, `‖u‖^2`, `sin x`, etc.) whenever `ν` has finite `q`-th moment.
* `Papers.arxiv_2402_00027.tendsto_meanFieldFeatureMean_nhdsGT`: small-bandwidth convergence of
  the locally weighted feature mean $\underline{\mu}_A^{\kappa_r}(x) \to A(x)$.
* `Papers.arxiv_2402_00027.tendsto_meanFieldLinApprox_nhdsGT`: small-bandwidth convergence of the
  uncentered mean-field linear approximation $\underline{A}_x(\xi) \to A(x) + DA(\xi - x)$.

## Source correspondence

Corresponds to `article_v4.tex` (`arXiv:2402.00027v3`):
* Section 3.3 (`sec:func_approx`, Lemma `Properties of the mean field approximation`, item 1,
  lines 496–525): `tendsto_meanFieldCenteredLinApprox_nhdsGT`,
  `tendsto_meanFieldCenteredLinApprox_nhdsGT_of_polyGrowth`,
  `tendsto_meanFieldFeatureMean_nhdsGT`, `tendsto_meanFieldLinApprox_nhdsGT`.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2402_00027

section SmallBandwidthLimit

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private lemma norm_smulRight_inner_le {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (u : E) (v : G) :
    ‖(innerSL ℝ u).smulRight v‖ ≤ ‖u‖ * ‖v‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun w ↦ ?_
  simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  rw [norm_smul, Real.norm_eq_abs]
  calc |⟪u, w⟫_ℝ| * ‖v‖ ≤ (‖u‖ * ‖w‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg _)
    _ = (‖u‖ * ‖v‖) * ‖w‖ := by ring

private lemma tendsto_inner_smulRight {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {α : Type*} {l : Filter α}
    {u : α → E} {u₀ : E} (hu : Tendsto u l (𝓝 u₀))
    {v : α → G} {v₀ : G} (hv : Tendsto v l (𝓝 v₀)) :
    Tendsto (fun a ↦ (innerSL ℝ (u a)).smulRight (v a)) l (𝓝 ((innerSL ℝ u₀).smulRight v₀)) := by
  rw [Metric.tendsto_nhds] at hu hv ⊢
  intro ε hε
  let M : ℝ := ‖u₀‖ + ‖v₀‖ + 2
  have hM : 0 < M := by dsimp [M]; positivity
  let δ : ℝ := min 1 (ε / (3 * M))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
  filter_upwards [hu δ hδ, hv δ hδ] with a hua hva
  rw [dist_eq_norm] at hua hva ⊢
  have hv_le : ‖v a‖ ≤ M := by
    have h1 : ‖v a‖ ≤ ‖v a - v₀‖ + ‖v₀‖ := by
      calc ‖v a‖ = ‖(v a - v₀) + v₀‖ := by abel_nf
        _ ≤ ‖v a - v₀‖ + ‖v₀‖ := norm_add_le _ _
    have h2 : δ ≤ 1 := min_le_left _ _
    dsimp [M]; linarith [norm_nonneg u₀]
  have hu₀_le : ‖u₀‖ ≤ M := by dsimp [M]; linarith [norm_nonneg v₀]
  have hδ_le : δ ≤ ε / (3 * M) := min_le_right _ _
  have hsplit : (innerSL ℝ (u a)).smulRight (v a) - (innerSL ℝ u₀).smulRight v₀ =
      (innerSL ℝ (u a - u₀)).smulRight (v a) + (innerSL ℝ u₀).smulRight (v a - v₀) := by
    refine ContinuousLinearMap.ext fun w ↦ ?_
    simp [sub_smul, smul_sub]
  rw [hsplit]
  have ht1 : ‖u a - u₀‖ * ‖v a‖ ≤ (ε / (3 * M)) * M :=
    mul_le_mul (le_trans hua.le hδ_le) hv_le (norm_nonneg _) (by positivity)
  have ht2 : ‖u₀‖ * ‖v a - v₀‖ ≤ M * (ε / (3 * M)) :=
    mul_le_mul hu₀_le (le_trans hva.le hδ_le) (norm_nonneg _) hM.le
  have hsum : (ε / (3 * M)) * M + M * (ε / (3 * M)) = 2 * ε / 3 := by field_simp; ring
  calc ‖(innerSL ℝ (u a - u₀)).smulRight (v a) + (innerSL ℝ u₀).smulRight (v a - v₀)‖
      ≤ ‖u a - u₀‖ * ‖v a‖ + ‖u₀‖ * ‖v a - v₀‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_smulRight_inner_le _ _)
          (norm_smulRight_inner_le _ _))
    _ ≤ (ε / (3 * M)) * M + M * (ε / (3 * M)) := add_le_add ht1 ht2
    _ = 2 * ε / 3 := hsum
    _ < ε := by linarith

private lemma continuous_inner_smulRight {X E G : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {u : X → E} {v : X → G} (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun x ↦ (innerSL ℝ (u x)).smulRight (v x)) :=
  continuous_iff_continuousAt.mpr fun x ↦
    tendsto_inner_smulRight (hu.tendsto x) (hv.tendsto x)

private def densityMeasure (d : ℕ) (ρ : EuclideanSpace ℝ (Fin d) → ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  volume.withDensity (fun z ↦ ENNReal.ofReal (ρ z))

private lemma smul_ring_inverse_inv_smul {R : Type*} [Ring R] [Algebra ℝ R]
    {r : ℝ} (hr : r ≠ 0) (C : R) :
    r • Ring.inverse C = Ring.inverse (r⁻¹ • C) := by
  by_cases hC : IsUnit C
  · obtain ⟨u, rfl⟩ := hC
    have hmul1 : (r⁻¹ • (u : R)) * (r • ((u⁻¹ : Rˣ) : R)) = 1 := by
      rw [smul_mul_smul_comm, inv_mul_cancel₀ hr, one_smul, Units.mul_inv]
    have hmul2 : (r • ((u⁻¹ : Rˣ) : R)) * (r⁻¹ • (u : R)) = 1 := by
      rw [smul_mul_smul_comm, mul_inv_cancel₀ hr, one_smul, Units.inv_mul]
    let u' : Rˣ := ⟨r⁻¹ • (u : R), r • ((u⁻¹ : Rˣ) : R), hmul1, hmul2⟩
    have hu'_val : (u' : R) = r⁻¹ • (u : R) := rfl
    rw [← hu'_val, Ring.inverse_unit, Ring.inverse_unit]
    rfl
  · have hC' : ¬ IsUnit (r⁻¹ • C) := by
      rintro ⟨u', hu'⟩
      apply hC
      have hmul1 : C * (r⁻¹ • ((u'⁻¹ : Rˣ) : R)) = 1 := by
        calc C * (r⁻¹ • ((u'⁻¹ : Rˣ) : R))
            = (r • (r⁻¹ • C)) * (r⁻¹ • ((u'⁻¹ : Rˣ) : R)) := by
                rw [← smul_assoc, smul_eq_mul, mul_inv_cancel₀ hr, one_smul]
          _ = (r * r⁻¹) • ((r⁻¹ • C) * ((u'⁻¹ : Rˣ) : R)) := smul_mul_smul_comm _ _ _ _
          _ = 1 := by rw [mul_inv_cancel₀ hr, one_smul, ← hu', Units.mul_inv]
      have hmul2 : (r⁻¹ • ((u'⁻¹ : Rˣ) : R)) * C = 1 := by
        calc (r⁻¹ • ((u'⁻¹ : Rˣ) : R)) * C
            = (r⁻¹ • ((u'⁻¹ : Rˣ) : R)) * (r • (r⁻¹ • C)) := by
                rw [← smul_assoc, smul_eq_mul, mul_inv_cancel₀ hr, one_smul]
          _ = (r⁻¹ * r) • (((u'⁻¹ : Rˣ) : R) * (r⁻¹ • C)) := smul_mul_smul_comm _ _ _ _
          _ = 1 := by rw [inv_mul_cancel₀ hr, one_smul, ← hu', Units.inv_mul]
      exact ⟨⟨C, r⁻¹ • ((u'⁻¹ : Rˣ) : R), hmul1, hmul2⟩, rfl⟩
    rw [Ring.inverse_non_unit C hC, Ring.inverse_non_unit (r⁻¹ • C) hC', smul_zero]

private lemma integral_densityMeasure_eq {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_meas : Measurable ρ)
    (hρ_nonneg : ∀ z, 0 ≤ ρ z) (φ : EuclideanSpace ℝ (Fin d) → G) :
    ∫ z, φ z ∂(densityMeasure d ρ) = ∫ z, ρ z • φ z := by
  have hmeas : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦ ENNReal.ofReal (ρ z)) :=
    ENNReal.measurable_ofReal.comp hρ_meas
  dsimp [densityMeasure]
  rw [integral_withDensity_eq_integral_toReal_smul hmeas
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hρ_nonneg z)]

private lemma integrable_densityMeasure_iff {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_meas : Measurable ρ) (hρ_nonneg : ∀ z, 0 ≤ ρ z)
    (φ : EuclideanSpace ℝ (Fin d) → G) :
    Integrable φ (densityMeasure d ρ) ↔ Integrable (fun z ↦ ρ z • φ z) volume := by
  have hmeas : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦ ENNReal.ofReal (ρ z)) :=
    ENNReal.measurable_ofReal.comp hρ_meas
  dsimp [densityMeasure]
  rw [integrable_withDensity_iff_integrable_smul' hmeas
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integrable_congr (Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hρ_nonneg z)]

/-- Local regularity extraction at `x`: from `ContinuousAt ρ x`, `0 < ρ x`, and
`HasFDerivAt A DA x`, there exists a ball `Metric.ball x δ` (`0 < δ ≤ 1`) on which
`ρ x / 2 ≤ ρ z ≤ 2 * ρ x` and `‖A z - A x‖ ≤ (‖DA‖ + 1) * ‖z - x‖`. -/
private lemma exists_local_ball_bounds
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hρ_cont : ContinuousAt ρ x) (hρx : 0 < ρ x)
    {A : EuclideanSpace ℝ (Fin d) → F} {DA : EuclideanSpace ℝ (Fin d) →L[ℝ] F}
    (hA_diff : HasFDerivAt A DA x) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      (∀ z ∈ Metric.ball x δ, ρ x / 2 ≤ ρ z ∧ ρ z ≤ 2 * ρ x) ∧
      (∀ z ∈ Metric.ball x δ, ‖A z - A x‖ ≤ (‖DA‖ + 1) * ‖z - x‖) := by
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.continuousAt_iff.mp hρ_cont (ρ x / 2) (half_pos hρx)
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.eventually_nhds_iff_ball.mp (hA_diff.isLittleO.def zero_lt_one)
  refine ⟨min 1 (min δ₁ δ₂), lt_min zero_lt_one (lt_min hδ₁ hδ₂), min_le_left _ _, ?_, ?_⟩
  · intro z hz
    have hz₁ : dist z x < δ₁ :=
      lt_of_lt_of_le (Metric.mem_ball.mp hz) ((min_le_right _ _).trans (min_le_left _ _))
    have hd := hball₁ hz₁
    rw [Real.dist_eq] at hd
    exact ⟨by linarith [(abs_lt.mp hd).1], by linarith [(abs_lt.mp hd).2]⟩
  · intro z hz
    have hz₂ : z ∈ Metric.ball x δ₂ := Metric.mem_ball.mpr
      (lt_of_lt_of_le (Metric.mem_ball.mp hz) ((min_le_right _ _).trans (min_le_right _ _)))
    have hrem := hball₂ z hz₂
    have htri : ‖A z - A x‖ ≤ ‖A z - A x - DA (z - x)‖ + ‖DA (z - x)‖ := by
      calc ‖A z - A x‖ = ‖(A z - A x - DA (z - x)) + DA (z - x)‖ := by abel_nf
        _ ≤ _ := norm_add_le _ _
    linarith [ContinuousLinearMap.le_opNorm DA (z - x)]

private def smallBandwidthNormalizer (d : ℕ) (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) : ℝ :=
  ∫ z, normalizedGaussianKernel d r x z ∂(densityMeasure d ρ)

private lemma rho_smul_meanFieldWeight_smul {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) (r : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) (g : G) :
    ρ z • (meanFieldWeight (normalizedGaussianKernel d r) (densityMeasure d ρ) x z • g) =
      (smallBandwidthNormalizer d ρ x r)⁻¹ •
        (normalizedGaussianKernel d r x z • (ρ z • g)) := by
  rw [meanFieldWeight_apply, div_eq_inv_mul, ← smul_assoc, ← smul_assoc,
    ← smul_assoc, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  congr 1; dsimp only [smallBandwidthNormalizer]; ring

private lemma smallBandwidthNormalizer_pos
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_meas : Measurable ρ) (hρ_nonneg : ∀ z, 0 ≤ ρ z)
    (hρ_int : Integrable ρ volume) {x : EuclideanSpace ℝ (Fin d)}
    (hρ_cont : ContinuousAt ρ x) (hρx : 0 < ρ x) {r : ℝ} (hr : 0 < r) :
    0 < smallBandwidthNormalizer d ρ x r := by
  obtain ⟨δ, hδ0, _, hρ_ball, _⟩ :=
    exists_local_ball_bounds hρ_cont hρx (hasFDerivAt_const (0 : ℝ) x)
  dsimp only [smallBandwidthNormalizer]
  rw [integral_densityMeasure_eq hρ_meas hρ_nonneg]
  have hcomm : (fun z ↦ ρ z • normalizedGaussianKernel d r x z) =
      fun z ↦ normalizedGaussianKernel d r x z • ρ z := funext fun _ ↦ mul_comm _ _
  rw [hcomm]
  have hint : Integrable (fun z ↦ normalizedGaussianKernel d r x z • ρ z) volume :=
    integrable_kernel_smul_of_poly_dom hr hρ_meas.aestronglyMeasurable hρ_int hρ_nonneg
      (k := 0) fun z ↦ by rw [Real.norm_of_nonneg (hρ_nonneg z)]; linarith [hρ_nonneg z]
  have hK_le := setIntegral_le_integral (s := Metric.ball x δ) hint (Eventually.of_forall fun z ↦
    mul_nonneg (by simp only [normalizedGaussianKernel_apply]; positivity) (hρ_nonneg z))
  let c : ℝ := (2 * Real.pi * r) ^ (-(d : ℝ) / 2) * Real.exp (-δ ^ 2 / (2 * r)) * (ρ x / 2)
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hball_fin : volume (Metric.ball x δ) ≠ ⊤ := measure_ball_lt_top.ne
  have hball_pos : 0 < volume.real (Metric.ball x δ) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume x hδ0).ne' hball_fin
  have hlb : ∫ _ in Metric.ball x δ, c ≤
      ∫ z in Metric.ball x δ, normalizedGaussianKernel d r x z • ρ z := by
    refine setIntegral_mono_on (integrableOn_const hball_fin) hint.integrableOn measurableSet_ball
      fun z hz ↦ ?_
    have hzx : ‖x - z‖ < δ := by simpa [Metric.mem_ball, dist_comm, dist_eq_norm] using hz
    have hsq : ‖x - z‖ ^ 2 ≤ δ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hzx.le 2
    have hexp : Real.exp (-δ ^ 2 / (2 * r)) ≤ Real.exp (-‖x - z‖ ^ 2 / (2 * r)) := by
      rw [Real.exp_le_exp, div_le_div_iff_of_pos_right (by positivity)]; linarith
    dsimp only [c, smul_eq_mul]
    rw [normalizedGaussianKernel_apply]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hexp (by positivity)) (hρ_ball z hz).1
      (by positivity) (by positivity)
  have hconst_val : (∫ _ in Metric.ball x δ, c) = volume.real (Metric.ball x δ) * c := by
    rw [integral_const, smul_eq_mul]; simp [Measure.real]
  exact lt_of_lt_of_le (by rw [hconst_val]; positivity) (hlb.trans hK_le)

private lemma integral_meanFieldWeight_densityMeasure_eq_one
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_meas : Measurable ρ) (hρ_nonneg : ∀ z, 0 ≤ ρ z)
    (hρ_int : Integrable ρ volume) {x : EuclideanSpace ℝ (Fin d)}
    (hρ_cont : ContinuousAt ρ x) (hρx : 0 < ρ x) {r : ℝ} (hr : 0 < r) :
    ∫ z, meanFieldWeight (normalizedGaussianKernel d r) (densityMeasure d ρ) x z
      ∂(densityMeasure d ρ) = 1 := by
  have hZr_pos := smallBandwidthNormalizer_pos hρ_meas hρ_nonneg hρ_int hρ_cont hρx hr
  simp only [meanFieldWeight_apply, div_eq_inv_mul, integral_const_mul]
  exact inv_mul_cancel₀ hZr_pos.ne'

/-- Shared integrability and nonnegativity properties of `meanFieldWeight` at bandwidth `r > 0`. -/
private lemma integrable_meanFieldWeight_moments
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_meas : Measurable ρ) (hρ_nonneg : ∀ z, 0 ≤ ρ z)
    (hρ_int : Integrable ρ volume) {x : EuclideanSpace ℝ (Fin d)}
    (hρ_cont : ContinuousAt ρ x) (hρx : 0 < ρ x) {r : ℝ} (hr : 0 < r) :
    (∀ z, 0 ≤ meanFieldWeight (normalizedGaussianKernel d r) (densityMeasure d ρ) x z) ∧
    Integrable
      (fun z ↦ meanFieldWeight (normalizedGaussianKernel d r) (densityMeasure d ρ) x z)
      (densityMeasure d ρ) ∧
    Integrable
      (fun z ↦ meanFieldWeight (normalizedGaussianKernel d r) (densityMeasure d ρ) x z • (z - x))
      (densityMeasure d ρ) ∧
    Integrable
      (fun z ↦ meanFieldWeight (normalizedGaussianKernel d r) (densityMeasure d ρ) x z • z)
      (densityMeasure d ρ) := by
  have hZr_pos := smallBandwidthNormalizer_pos hρ_meas hρ_nonneg hρ_int hρ_cont hρx hr
  have hnn : ∀ z, 0 ≤ meanFieldWeight (normalizedGaussianKernel d r) (densityMeasure d ρ) x z :=
    fun z ↦ by
      rw [meanFieldWeight_apply]
      exact div_nonneg (by simp only [normalizedGaussianKernel_apply]; positivity) hZr_pos.le
  have hint_1 : Integrable
      (fun z ↦ meanFieldWeight (normalizedGaussianKernel d r) (densityMeasure d ρ) x z)
      (densityMeasure d ρ) := by
    rw [integrable_densityMeasure_iff hρ_meas hρ_nonneg]
    have hrew : (fun z ↦ ρ z •
        meanFieldWeight (normalizedGaussianKernel d r) (densityMeasure d ρ) x z) =
        fun z ↦ (smallBandwidthNormalizer d ρ x r)⁻¹ *
          (normalizedGaussianKernel d r x z • ρ z) := by
      funext z
      rw [meanFieldWeight_apply]
      dsimp only [smallBandwidthNormalizer, smul_eq_mul]
      ring
    rw [hrew]
    refine (integrable_kernel_smul_of_poly_dom hr hρ_meas.aestronglyMeasurable hρ_int hρ_nonneg
      (k := 0) fun z ↦ ?_).const_mul _
    rw [Real.norm_of_nonneg (hρ_nonneg z)]; linarith [hρ_nonneg z]
  have hint_zx : Integrable
      (fun z ↦ meanFieldWeight (normalizedGaussianKernel d r) (densityMeasure d ρ) x z • (z - x))
      (densityMeasure d ρ) := by
    rw [integrable_densityMeasure_iff hρ_meas hρ_nonneg]
    simp_rw [rho_smul_meanFieldWeight_smul]
    refine Integrable.smul (smallBandwidthNormalizer d ρ x r)⁻¹
      (integrable_kernel_smul_of_poly_dom hr
        (hρ_meas.aestronglyMeasurable.smul
          (continuous_id.sub continuous_const).aestronglyMeasurable)
        hρ_int hρ_nonneg (k := 1) fun z ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (hρ_nonneg z), norm_sub_rev, pow_one]
    nlinarith [hρ_nonneg z, norm_nonneg (x - z)]
  have hint_z : Integrable
      (fun z ↦ meanFieldWeight (normalizedGaussianKernel d r) (densityMeasure d ρ) x z • z)
      (densityMeasure d ρ) := by
    refine (hint_zx.add (hint_1.smul_const x)).congr (Eventually.of_forall fun z ↦ ?_)
    dsimp only [Pi.add_apply]; rw [← smul_add, sub_add_cancel]
  exact ⟨hnn, hint_1, hint_zx, hint_z⟩

private lemma smallBandwidthNormalizer_tendsto
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_meas : Measurable ρ) (hρ_nonneg : ∀ z, 0 ≤ ρ z)
    (hρ_int : Integrable ρ volume) {x : EuclideanSpace ℝ (Fin d)}
    (hρ_cont : ContinuousAt ρ x) (hρx : 0 < ρ x) :
    Tendsto (smallBandwidthNormalizer d ρ x) (𝓝[>] 0) (𝓝 (ρ x)) := by
  obtain ⟨δ, hδ0, hδ1, hρ_ball, _⟩ :=
    exists_local_ball_bounds hρ_cont hρx (hasFDerivAt_const (0 : ℝ) x)
  have hlap := tendsto_rescaled_gaussian_laplace (x := x) 0 (g := ρ) (g₀ := fun _ ↦ ρ x)
    hρ_meas.aestronglyMeasurable hρ_int hρ_nonneg
    (k := 0) (fun z ↦ by rw [Real.norm_of_nonneg (hρ_nonneg z)]; linarith [hρ_nonneg z])
    hδ0 hδ1 (by positivity : 0 ≤ 2 * ρ x)
    (fun z hz ↦ by
      rw [Real.norm_of_nonneg (hρ_nonneg z), pow_zero, mul_one]
      exact (hρ_ball z hz).2)
    (fun w ↦ by
      have harg : Tendsto (fun r : ℝ ↦ x + Real.sqrt r • w) (𝓝[>] 0) (𝓝 x) := by
        simpa using tendsto_const_nhds.add (tendsto_sqrt_nhdsGT_zero.smul_const w)
      simpa [Function.comp_def] using hρ_cont.tendsto.comp harg)
  have hcongr : smallBandwidthNormalizer d ρ x =ᶠ[𝓝[>] 0] fun r : ℝ ↦
      ((Real.sqrt r)⁻¹) ^ 0 • ∫ z, normalizedGaussianKernel d r x z • ρ z := by
    refine Eventually.of_forall fun r ↦ ?_
    dsimp only [smallBandwidthNormalizer]
    rw [integral_densityMeasure_eq hρ_meas hρ_nonneg, pow_zero, one_smul]
    exact integral_congr_ae (Eventually.of_forall fun z ↦
      mul_comm (ρ z) (normalizedGaussianKernel d r x z))
  rw [tendsto_congr' hcongr]
  have h1 : (∫ w : EuclideanSpace ℝ (Fin d), normalizedGaussianKernel d 1 0 w • ρ x) = ρ x := by
    simp only [smul_eq_mul]
    rw [integral_mul_const, integral_standardGaussian_eq_one, one_mul]
  exact h1 ▸ hlap

private lemma smallBandwidthSlope_tendsto
    {A : EuclideanSpace ℝ (Fin d) → F} {DA : EuclideanSpace ℝ (Fin d) →L[ℝ] F}
    {x : EuclideanSpace ℝ (Fin d)} (hA_diff : HasFDerivAt A DA x)
    (w : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun r : ℝ ↦ (Real.sqrt r)⁻¹ • (A (x + Real.sqrt r • w) - A x))
      (𝓝[>] 0) (𝓝 (DA w)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  by_cases hw : w = 0
  · subst hw; filter_upwards with r; simp [hε]
  · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hlo := hA_diff.isLittleO.def (div_pos (half_pos hε) hw_pos)
    have harg : Tendsto (fun r : ℝ ↦ x + Real.sqrt r • w) (𝓝[>] 0) (𝓝 x) := by
      simpa using tendsto_const_nhds.add (tendsto_sqrt_nhdsGT_zero.smul_const w)
    filter_upwards [eventually_mem_nhdsWithin, harg.eventually hlo] with r hr hbound
    rw [dist_eq_norm]
    have hsr_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
    have hsplit : (Real.sqrt r)⁻¹ • (A (x + Real.sqrt r • w) - A x) - DA w =
        (Real.sqrt r)⁻¹ • (A (x + Real.sqrt r • w) - A x - DA (Real.sqrt r • w)) := by
      rw [map_smul, smul_sub, smul_sub]
      congr 1
      · exact (smul_sub (Real.sqrt r)⁻¹ (A (x + Real.sqrt r • w)) (A x)).symm
      · rw [← smul_assoc, smul_eq_mul, inv_mul_cancel₀ hsr_pos.ne', one_smul]
    rw [hsplit, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsr_pos.le)]
    simp only [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hsr_pos.le] at hbound
    calc (Real.sqrt r)⁻¹ * ‖A (x + Real.sqrt r • w) - A x - DA (Real.sqrt r • w)‖
        ≤ (Real.sqrt r)⁻¹ * (ε / 2 / ‖w‖ * (Real.sqrt r * ‖w‖)) :=
          mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hsr_pos.le)
      _ = ((Real.sqrt r)⁻¹ * Real.sqrt r) * (‖w‖ * ‖w‖⁻¹) * (ε / 2) := by
          rw [div_eq_mul_inv]; ring
      _ = ε / 2 := by rw [inv_mul_cancel₀ hsr_pos.ne', mul_inv_cancel₀ hw_pos.ne', one_mul, one_mul]
      _ < ε := half_lt_self hε

private def smallBandwidthScaledMean (d : ℕ) (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) : EuclideanSpace ℝ (Fin d) :=
  (Real.sqrt r)⁻¹ •
    (meanFieldMean (meanFieldWeight (normalizedGaussianKernel d r) (densityMeasure d ρ))
      (densityMeasure d ρ) x - x)

private def smallBandwidthScaledFeatureMean (d : ℕ) (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (A : EuclideanSpace ℝ (Fin d) → F) (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) : F :=
  (Real.sqrt r)⁻¹ •
    (meanFieldFeatureMean (meanFieldWeight (normalizedGaussianKernel d r) (densityMeasure d ρ))
      (densityMeasure d ρ) A x - A x)

private lemma smallBandwidthScaledMean_tendsto
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_meas : Measurable ρ) (hρ_nonneg : ∀ z, 0 ≤ ρ z)
    (hρ_int : Integrable ρ volume) {x : EuclideanSpace ℝ (Fin d)}
    (hρ_cont : ContinuousAt ρ x) (hρx : 0 < ρ x) :
    Tendsto (smallBandwidthScaledMean d ρ x) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨δ, hδ0, hδ1, hρ_ball, _⟩ :=
    exists_local_ball_bounds hρ_cont hρx (hasFDerivAt_const (0 : ℝ) x)
  have hg_meas : AEStronglyMeasurable (fun z ↦ ρ z • (z - x)) volume :=
    hρ_meas.aestronglyMeasurable.smul (continuous_id.sub continuous_const).aestronglyMeasurable
  have hg_dom : ∀ z, ‖ρ z • (z - x)‖ ≤ (1 + ‖x - z‖ ^ 1) * ρ z := fun z ↦ by
    rw [norm_smul, Real.norm_of_nonneg (hρ_nonneg z), norm_sub_rev, pow_one]
    nlinarith [hρ_nonneg z, norm_nonneg (x - z)]
  have hlap := tendsto_rescaled_gaussian_laplace (x := x) 1
    (g := fun z ↦ ρ z • (z - x)) (g₀ := fun w ↦ ρ x • w)
    hg_meas hρ_int hρ_nonneg hg_dom hδ0 hδ1 (by positivity : 0 ≤ 2 * ρ x)
    (fun z hz ↦ by
      rw [norm_smul, Real.norm_of_nonneg (hρ_nonneg z), pow_one]
      exact mul_le_mul_of_nonneg_right (hρ_ball z hz).2 (norm_nonneg _))
    (fun w ↦ by
      have harg : Tendsto (fun r : ℝ ↦ x + Real.sqrt r • w) (𝓝[>] 0) (𝓝 x) := by
        simpa using tendsto_const_nhds.add (tendsto_sqrt_nhdsGT_zero.smul_const w)
      refine ((hρ_cont.tendsto.comp harg).smul_const w).congr' ?_
      filter_upwards [eventually_mem_nhdsWithin] with r hr
      have hsr_ne : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
      change ρ (x + Real.sqrt r • w) • w =
        ((Real.sqrt r)⁻¹ ^ 1) • (ρ (x + Real.sqrt r • w) • ((x + Real.sqrt r • w) - x))
      rw [pow_one, add_sub_cancel_left, smul_smul, smul_smul]
      congr 1
      field_simp [hsr_ne])
  have hlim0 : ∫ w : EuclideanSpace ℝ (Fin d),
      normalizedGaussianKernel d 1 0 w • (ρ x • w) = 0 := by
    have h1 : (fun w : EuclideanSpace ℝ (Fin d) ↦ normalizedGaussianKernel d 1 0 w • (ρ x • w)) =
        fun w ↦ ρ x • (normalizedGaussianKernel d 1 0 w • w) := funext fun _ ↦ smul_comm _ _ _
    rw [h1, integral_smul, integral_standardGaussian_smul_id, smul_zero]
  have hcongr : smallBandwidthScaledMean d ρ x =ᶠ[𝓝[>] 0] fun r : ℝ ↦
      (smallBandwidthNormalizer d ρ x r)⁻¹ •
        (((Real.sqrt r)⁻¹) ^ 1 •
          ∫ z, normalizedGaussianKernel d r x z • (ρ z • (z - x))) := by
    filter_upwards [eventually_mem_nhdsWithin] with r hr
    have hsum1 := integral_meanFieldWeight_densityMeasure_eq_one hρ_meas hρ_nonneg hρ_int
      hρ_cont hρx hr
    obtain ⟨_, hint_1, _, hint_z⟩ :=
      integrable_meanFieldWeight_moments hρ_meas hρ_nonneg hρ_int hρ_cont hρx hr
    have hsub_int :
        meanFieldMean (meanFieldWeight (normalizedGaussianKernel d r) (densityMeasure d ρ))
          (densityMeasure d ρ) x - x =
        ∫ z, meanFieldWeight (normalizedGaussianKernel d r) (densityMeasure d ρ) x z • (z - x)
          ∂(densityMeasure d ρ) := by
      have hx_eq : x = ∫ z,
          meanFieldWeight (normalizedGaussianKernel d r) (densityMeasure d ρ) x z • x
            ∂(densityMeasure d ρ) := by rw [integral_smul_const, hsum1, one_smul]
      rw [meanFieldMean_apply]
      conv_lhs => arg 2; rw [hx_eq]
      rw [← integral_sub hint_z (hint_1.smul_const x)]
      exact integral_congr_ae (Eventually.of_forall fun z ↦ (smul_sub _ _ _).symm)
    dsimp only [smallBandwidthScaledMean]
    rw [hsub_int, integral_densityMeasure_eq hρ_meas hρ_nonneg]
    simp_rw [rho_smul_meanFieldWeight_smul]
    rw [integral_smul, pow_one, smul_comm]
  rw [tendsto_congr' hcongr]
  have hZ := smallBandwidthNormalizer_tendsto hρ_meas hρ_nonneg hρ_int hρ_cont hρx
  have hlim := (hZ.inv₀ hρx.ne').smul (hlim0 ▸ hlap)
  rw [smul_zero] at hlim
  exact hlim

private lemma smallBandwidthMean_tendsto
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_meas : Measurable ρ) (hρ_nonneg : ∀ z, 0 ≤ ρ z)
    (hρ_int : Integrable ρ volume) {x : EuclideanSpace ℝ (Fin d)}
    (hρ_cont : ContinuousAt ρ x) (hρx : 0 < ρ x) :
    Tendsto
      (fun r ↦ meanFieldMean (meanFieldWeight (normalizedGaussianKernel d r) (densityMeasure d ρ))
        (densityMeasure d ρ) x)
      (𝓝[>] 0) (𝓝 x) := by
  have hδ := smallBandwidthScaledMean_tendsto hρ_meas hρ_nonneg hρ_int hρ_cont hρx
  have hdiff : Tendsto (fun r : ℝ ↦ Real.sqrt r • smallBandwidthScaledMean d ρ x r)
      (𝓝[>] 0) (𝓝 ((0 : ℝ) • (0 : EuclideanSpace ℝ (Fin d)))) :=
    tendsto_sqrt_nhdsGT_zero.smul hδ
  have hcongr : (fun r : ℝ ↦
      meanFieldMean (meanFieldWeight (normalizedGaussianKernel d r) (densityMeasure d ρ))
        (densityMeasure d ρ) x - x) =ᶠ[𝓝[>] 0]
      fun r : ℝ ↦ Real.sqrt r • smallBandwidthScaledMean d ρ x r := by
    refine eventually_mem_nhdsWithin.mono fun r hr ↦ ?_
    dsimp [smallBandwidthScaledMean]
    rw [← smul_assoc, smul_eq_mul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hr).ne', one_smul]
  have hsub0 : Tendsto (fun r : ℝ ↦
      meanFieldMean (meanFieldWeight (normalizedGaussianKernel d r) (densityMeasure d ρ))
        (densityMeasure d ρ) x - x) (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_congr' hcongr]; simpa using hdiff
  simpa using hsub0.add (tendsto_const_nhds (x := x))

private lemma smallBandwidthScaledFeatureMean_tendsto [CompleteSpace F]
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_meas : Measurable ρ) (hρ_nonneg : ∀ z, 0 ≤ ρ z)
    (hρ_int : Integrable ρ volume) {x : EuclideanSpace ℝ (Fin d)}
    (hρ_cont : ContinuousAt ρ x) (hρx : 0 < ρ x)
    {A : EuclideanSpace ℝ (Fin d) → F} (hA_int : Integrable A (densityMeasure d ρ))
    {DA : EuclideanSpace ℝ (Fin d) →L[ℝ] F} (hA_diff : HasFDerivAt A DA x) :
    Tendsto (smallBandwidthScaledFeatureMean d ρ A x) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨δ, hδ0, hδ1, hρ_ball, hA_ball⟩ := exists_local_ball_bounds hρ_cont hρx hA_diff
  have hρA_int : Integrable (fun z ↦ ρ z • A z) volume :=
    (integrable_densityMeasure_iff hρ_meas hρ_nonneg A).mp hA_int
  have hρAx_int : Integrable (fun z ↦ ρ z • A x) volume := hρ_int.smul_const (A x)
  have hg_int : Integrable (fun z ↦ ρ z • (A z - A x)) volume :=
    (hρA_int.sub hρAx_int).congr (Eventually.of_forall fun z ↦ (smul_sub _ _ _).symm)
  let Φ : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ ‖ρ z • (A z - A x)‖
  have hΦ_int : Integrable Φ volume := hg_int.norm
  have hg_dom : ∀ z, ‖ρ z • (A z - A x)‖ ≤ (1 + ‖x - z‖ ^ 0) * Φ z := fun z ↦ by
    dsimp [Φ]; linarith [norm_nonneg (ρ z • (A z - A x))]
  have hlap := tendsto_rescaled_gaussian_laplace (x := x) 1
    (g := fun z ↦ ρ z • (A z - A x)) (g₀ := fun w ↦ ρ x • DA w)
    hg_int.aestronglyMeasurable hΦ_int (fun _ ↦ norm_nonneg _) hg_dom
    hδ0 hδ1 (by positivity : 0 ≤ (2 * ρ x) * (‖DA‖ + 1))
    (fun z hz ↦ by
      rw [norm_smul, Real.norm_of_nonneg (hρ_nonneg z), pow_one, mul_assoc]
      exact mul_le_mul (hρ_ball z hz).2 (hA_ball z hz) (norm_nonneg _) (by positivity))
    (fun w ↦ by
      have harg : Tendsto (fun r : ℝ ↦ x + Real.sqrt r • w) (𝓝[>] 0) (𝓝 x) := by
        simpa using tendsto_const_nhds.add (tendsto_sqrt_nhdsGT_zero.smul_const w)
      refine ((hρ_cont.tendsto.comp harg).smul (smallBandwidthSlope_tendsto hA_diff w)).congr' ?_
      refine Eventually.of_forall fun r ↦ ?_
      change ρ (x + Real.sqrt r • w) • ((Real.sqrt r)⁻¹ • (A (x + Real.sqrt r • w) - A x)) =
        ((Real.sqrt r)⁻¹ ^ 1) • (ρ (x + Real.sqrt r • w) • (A (x + Real.sqrt r • w) - A x))
      rw [pow_one, smul_comm])
  have hlim0 : ∫ w : EuclideanSpace ℝ (Fin d),
      normalizedGaussianKernel d 1 0 w • (ρ x • DA w) = 0 := by
    have h1 : (fun w : EuclideanSpace ℝ (Fin d) ↦
        normalizedGaussianKernel d 1 0 w • (ρ x • DA w)) =
        fun w ↦ ρ x • DA (normalizedGaussianKernel d 1 0 w • w) := by
      funext w; rw [map_smul, smul_comm]
    have hint_w : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
        normalizedGaussianKernel d 1 0 w • w) volume := by
      refine (integrable_norm_pow_mul_standardGaussian d 1).mono' ?_
        (Eventually.of_forall fun w ↦ ?_)
      · have hc : Continuous (fun w : EuclideanSpace ℝ (Fin d) ↦
            normalizedGaussianKernel d 1 0 w • w) := by
          simp only [normalizedGaussianKernel_apply]; fun_prop
        exact hc.aestronglyMeasurable
      · have hk0 : 0 ≤ normalizedGaussianKernel d 1 0 w := by
          simp only [normalizedGaussianKernel_apply]; positivity
        rw [norm_smul, Real.norm_of_nonneg hk0, pow_one, mul_comm]
    rw [h1, integral_smul, DA.integral_comp_comm hint_w, integral_standardGaussian_smul_id,
      map_zero, smul_zero]
  have hcongr : smallBandwidthScaledFeatureMean d ρ A x =ᶠ[𝓝[>] 0] fun r : ℝ ↦
      (smallBandwidthNormalizer d ρ x r)⁻¹ •
        (((Real.sqrt r)⁻¹) ^ 1 •
          ∫ z, normalizedGaussianKernel d r x z • (ρ z • (A z - A x))) := by
    filter_upwards [eventually_mem_nhdsWithin] with r hr
    have hsum1 := integral_meanFieldWeight_densityMeasure_eq_one hρ_meas hρ_nonneg hρ_int
      hρ_cont hρx hr
    obtain ⟨_, hint_1, _, _⟩ :=
      integrable_meanFieldWeight_moments hρ_meas hρ_nonneg hρ_int hρ_cont hρx hr
    have hint_kA : Integrable (fun z ↦
        meanFieldWeight (normalizedGaussianKernel d r) (densityMeasure d ρ) x z • A z)
        (densityMeasure d ρ) := by
      rw [integrable_densityMeasure_iff hρ_meas hρ_nonneg]
      simp_rw [rho_smul_meanFieldWeight_smul]
      refine Integrable.smul (smallBandwidthNormalizer d ρ x r)⁻¹
        (integrable_kernel_smul_of_poly_dom hr hρA_int.aestronglyMeasurable hρA_int.norm
          (fun _ ↦ norm_nonneg _) (k := 0) fun z ↦ ?_)
      linarith [norm_nonneg (ρ z • A z)]
    have hsub_A :
        meanFieldFeatureMean (meanFieldWeight (normalizedGaussianKernel d r) (densityMeasure d ρ))
          (densityMeasure d ρ) A x - A x =
        ∫ z, meanFieldWeight (normalizedGaussianKernel d r) (densityMeasure d ρ) x z • (A z - A x)
          ∂(densityMeasure d ρ) := by
      have hAx_eq : A x = ∫ z,
          meanFieldWeight (normalizedGaussianKernel d r) (densityMeasure d ρ) x z • A x
            ∂(densityMeasure d ρ) := by rw [integral_smul_const, hsum1, one_smul]
      conv_lhs => rw [meanFieldFeatureMean_apply]; arg 2; rw [hAx_eq]
      rw [← integral_sub hint_kA (hint_1.smul_const (A x))]
      exact integral_congr_ae (Eventually.of_forall fun z ↦ (smul_sub _ _ _).symm)
    dsimp only [smallBandwidthScaledFeatureMean]
    rw [hsub_A, integral_densityMeasure_eq hρ_meas hρ_nonneg]
    simp_rw [rho_smul_meanFieldWeight_smul]
    rw [integral_smul, pow_one, smul_comm]
  rw [tendsto_congr' hcongr]
  have hZ := smallBandwidthNormalizer_tendsto hρ_meas hρ_nonneg hρ_int hρ_cont hρx
  have hlim := (hZ.inv₀ hρx.ne').smul (hlim0 ▸ hlap)
  rw [smul_zero] at hlim
  exact hlim

/-- Algebraic centering identity for weighted outer-product covariance/cross-covariance integrals:
shifting the center from `(μ_x, μ_B)` to `(x, b₀)` extracts the rank-one outer product
`(innerSL ℝ (μ_x - x)).smulRight (μ_B - b₀)`. -/
private lemma integral_cov_center_shift {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] (ν : Measure (EuclideanSpace ℝ (Fin d)))
    {wgt : EuclideanSpace ℝ (Fin d) → ℝ} (hwgt_nn : ∀ z, 0 ≤ wgt z) (hwgt_one : ∫ z, wgt z ∂ν = 1)
    {B : EuclideanSpace ℝ (Fin d) → G} (x : EuclideanSpace ℝ (Fin d)) (b₀ : G)
    (hint_1 : Integrable wgt ν)
    (hint_z : Integrable (fun z ↦ wgt z • z) ν)
    (hint_B : Integrable (fun z ↦ wgt z • B z) ν)
    (hint_zB : Integrable (fun z ↦ wgt z • (innerSL ℝ (z - x)).smulRight (B z - b₀)) ν) :
    let μx := ∫ z, wgt z • z ∂ν
    let μB := ∫ z, wgt z • B z ∂ν
    ∫ z, wgt z • (innerSL ℝ (z - μx)).smulRight (B z - μB) ∂ν =
      (∫ z, wgt z • (innerSL ℝ (z - x)).smulRight (B z - b₀) ∂ν) -
        (innerSL ℝ (μx - x)).smulRight (μB - b₀) := by
  intro μx μB
  set δx : EuclideanSpace ℝ (Fin d) := μx - x
  set δB : G := μB - b₀
  have hint_zx : Integrable (fun z ↦ wgt z • (z - x)) ν :=
    (hint_z.sub (hint_1.smul_const x)).congr (Eventually.of_forall fun z ↦ (smul_sub _ _ _).symm)
  have hint_Bb : Integrable (fun z ↦ wgt z • (B z - b₀)) ν :=
    (hint_B.sub (hint_1.smul_const b₀)).congr (Eventually.of_forall fun z ↦ (smul_sub _ _ _).symm)
  have hδx_eq : ∫ z, wgt z • (z - x) ∂ν = δx := by
    have h1 : (fun z ↦ wgt z • (z - x)) = fun z ↦ wgt z • z - wgt z • x :=
      funext fun z ↦ smul_sub _ _ _
    rw [h1, integral_sub hint_z (hint_1.smul_const x), integral_smul_const, hwgt_one, one_smul]
  have hδB_eq : ∫ z, wgt z • (B z - b₀) ∂ν = δB := by
    have h1 : (fun z ↦ wgt z • (B z - b₀)) = fun z ↦ wgt z • B z - wgt z • b₀ :=
      funext fun z ↦ smul_sub _ _ _
    rw [h1, integral_sub hint_B (hint_1.smul_const b₀), integral_smul_const, hwgt_one, one_smul]
  have ht2_int : Integrable (fun z ↦ wgt z • (innerSL ℝ (z - x)).smulRight δB) ν := by
    have hrew : (fun z ↦ wgt z • (innerSL ℝ (z - x)).smulRight δB) =
        fun z ↦ (innerSL ℝ (wgt z • (z - x))).smulRight δB := by
      funext z; refine ContinuousLinearMap.ext fun u ↦ ?_
      simp only [smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
        real_inner_smul_left, mul_smul]
    rw [hrew]
    refine (hint_zx.norm.const_mul ‖δB‖).mono'
      ((continuous_inner_smulRight continuous_id continuous_const).comp_aestronglyMeasurable
        hint_zx.aestronglyMeasurable)
      (Eventually.of_forall fun z ↦ ?_)
    calc ‖(innerSL ℝ (wgt z • (z - x))).smulRight δB‖
        ≤ ‖wgt z • (z - x)‖ * ‖δB‖ := norm_smulRight_inner_le _ _
      _ = ‖δB‖ * ‖wgt z • (z - x)‖ := mul_comm _ _
  have ht3_int : Integrable (fun z ↦ wgt z • (innerSL ℝ δx).smulRight (B z - b₀)) ν := by
    have hrew : (fun z ↦ wgt z • (innerSL ℝ δx).smulRight (B z - b₀)) =
        fun z ↦ (innerSL ℝ δx).smulRight (wgt z • (B z - b₀)) := by
      funext z; refine ContinuousLinearMap.ext fun u ↦ ?_
      simp only [smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
      exact smul_comm _ _ _
    rw [hrew]
    refine (hint_Bb.norm.const_mul ‖δx‖).mono'
      ((continuous_inner_smulRight continuous_const continuous_id).comp_aestronglyMeasurable
        hint_Bb.aestronglyMeasurable)
      (Eventually.of_forall fun z ↦ norm_smulRight_inner_le _ _)
  have ht4_int : Integrable (fun z ↦ wgt z • (innerSL ℝ δx).smulRight δB) ν :=
    hint_1.smul_const _
  have hpt : (fun z ↦ wgt z • (innerSL ℝ (z - μx)).smulRight (B z - μB)) =
      fun z ↦ ((wgt z • (innerSL ℝ (z - x)).smulRight (B z - b₀) -
          wgt z • (innerSL ℝ (z - x)).smulRight δB) -
          wgt z • (innerSL ℝ δx).smulRight (B z - b₀)) +
          wgt z • (innerSL ℝ δx).smulRight δB := by
    funext z; refine ContinuousLinearMap.ext fun u ↦ ?_
    have hzμ : z - μx = (z - x) - δx := by dsimp [δx]; abel
    have hBμ : B z - μB = (B z - b₀) - δB := by dsimp [δB]; abel
    rw [hzμ, hBμ]
    simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, inner_sub_left]
    module
  have hlhs_int : Integrable (fun z ↦ wgt z • (innerSL ℝ (z - μx)).smulRight (B z - μB)) ν := by
    rw [hpt]; exact ((hint_zB.sub ht2_int).sub ht3_int).add ht4_int
  have _ := hwgt_nn
  refine ContinuousLinearMap.ext fun u ↦ ?_
  rw [ContinuousLinearMap.integral_apply hlhs_int u, sub_apply,
    ContinuousLinearMap.integral_apply hint_zB u]
  have hu_pt : (fun z ↦ (wgt z • (innerSL ℝ (z - μx)).smulRight (B z - μB)) u) =
      fun z ↦ (((wgt z • (innerSL ℝ (z - x)).smulRight (B z - b₀)) u -
          ((innerSL ℝ u) (wgt z • (z - x))) • δB) -
          ⟪δx, u⟫_ℝ • (wgt z • (B z - b₀))) +
          wgt z • (⟪δx, u⟫_ℝ • δB) := by
    funext z
    have h1 := ContinuousLinearMap.ext_iff.mp (congrFun hpt z) u
    rw [h1]
    simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, real_inner_smul_right]
    rw [real_inner_comm u (z - x)]
    module
  have hu1 : Integrable (fun z ↦ (wgt z • (innerSL ℝ (z - x)).smulRight (B z - b₀)) u) ν :=
    (ContinuousLinearMap.apply ℝ G u).integrable_comp hint_zB
  have hu2 : Integrable (fun z ↦ ((innerSL ℝ u) (wgt z • (z - x))) • δB) ν :=
    ((innerSL ℝ u).integrable_comp hint_zx).smul_const δB
  have hu3 : Integrable (fun z ↦ ⟪δx, u⟫_ℝ • (wgt z • (B z - b₀))) ν := hint_Bb.smul _
  have hu4 : Integrable (fun z ↦ wgt z • (⟪δx, u⟫_ℝ • δB)) ν := hint_1.smul_const _
  have h12 := integral_sub hu1 hu2
  have h123 := integral_sub (hu1.sub hu2) hu3
  dsimp only [Pi.sub_apply] at h123
  have h1234 := integral_add ((hu1.sub hu2).sub hu3) hu4
  dsimp only [Pi.add_apply, Pi.sub_apply] at h1234
  rw [hu_pt, h1234, h123, h12, integral_smul_const, (innerSL ℝ u).integral_comp_comm hint_zx,
    hδx_eq, integral_smul, hδB_eq, integral_smul_const, hwgt_one, one_smul]
  simp only [innerSL_apply_apply, ContinuousLinearMap.smulRight_apply]
  rw [real_inner_comm u δx]
  abel

private lemma smallBandwidthCovOp_tendsto
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_meas : Measurable ρ) (hρ_nonneg : ∀ z, 0 ≤ ρ z)
    (hρ_int : Integrable ρ volume) {x : EuclideanSpace ℝ (Fin d)}
    (hρ_cont : ContinuousAt ρ x) (hρx : 0 < ρ x) :
    Tendsto (fun r : ℝ ↦
        r⁻¹ • meanFieldCovOp (meanFieldWeight (normalizedGaussianKernel d r) (densityMeasure d ρ))
          (densityMeasure d ρ) x)
      (𝓝[>] 0) (𝓝 (1 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))) ∧
    Tendsto (fun r : ℝ ↦
        r • Ring.inverse
          (meanFieldCovOp (meanFieldWeight (normalizedGaussianKernel d r) (densityMeasure d ρ))
            (densityMeasure d ρ) x))
      (𝓝[>] 0) (𝓝 (1 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))) := by
  obtain ⟨δ, hδ0, hδ1, hρ_ball, _⟩ :=
    exists_local_ball_bounds hρ_cont hρx (hasFDerivAt_const (0 : ℝ) x)
  have hZ := smallBandwidthNormalizer_tendsto hρ_meas hρ_nonneg hρ_int hρ_cont hρx
  have hδx := smallBandwidthScaledMean_tendsto hρ_meas hρ_nonneg hρ_int hρ_cont hρx
  let gcov : EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    fun z ↦ ρ z • (innerSL ℝ (z - x)).smulRight (z - x)
  have hg_meas : AEStronglyMeasurable gcov volume :=
    hρ_meas.aestronglyMeasurable.smul
      (continuous_inner_smulRight (continuous_id.sub continuous_const)
        (continuous_id.sub continuous_const)).aestronglyMeasurable
  have hg_dom : ∀ z, ‖gcov z‖ ≤ (1 + ‖x - z‖ ^ 2) * ρ z := fun z ↦ by
    dsimp [gcov]
    rw [norm_smul, Real.norm_of_nonneg (hρ_nonneg z)]
    have hop := norm_smulRight_inner_le (z - x) (z - x)
    rw [norm_sub_rev z x] at hop
    calc ρ z * ‖(innerSL ℝ (z - x)).smulRight (z - x)‖
        ≤ ρ z * (‖x - z‖ * ‖x - z‖) := mul_le_mul_of_nonneg_left hop (hρ_nonneg z)
      _ ≤ (1 + ‖x - z‖ ^ 2) * ρ z := by nlinarith [hρ_nonneg z]
  have hlap := tendsto_rescaled_gaussian_laplace (x := x) 2 (g := gcov)
    (g₀ := fun w ↦ ρ x • (innerSL ℝ w).smulRight w)
    hg_meas hρ_int hρ_nonneg hg_dom hδ0 hδ1 (by positivity : 0 ≤ 2 * ρ x)
    (fun z hz ↦ by
      dsimp [gcov]
      rw [norm_smul, Real.norm_of_nonneg (hρ_nonneg z), sq]
      exact mul_le_mul (hρ_ball z hz).2 (norm_smulRight_inner_le _ _)
        (norm_nonneg _) (by positivity))
    (fun w ↦ by
      have harg : Tendsto (fun r : ℝ ↦ x + Real.sqrt r • w) (𝓝[>] 0) (𝓝 x) := by
        simpa using tendsto_const_nhds.add (tendsto_sqrt_nhdsGT_zero.smul_const w)
      refine ((hρ_cont.tendsto.comp harg).smul_const ((innerSL ℝ w).smulRight w)).congr' ?_
      filter_upwards [eventually_mem_nhdsWithin] with r hr
      have hsr_ne : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
      refine ContinuousLinearMap.ext fun v ↦ ?_
      change (ρ (x + Real.sqrt r • w) • (innerSL ℝ w).smulRight w) v =
        (((Real.sqrt r)⁻¹ ^ 2) • gcov (x + Real.sqrt r • w)) v
      dsimp only [gcov]
      simp only [smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
        add_sub_cancel_left, real_inner_smul_left, smul_smul]
      congr 1
      symm
      calc (Real.sqrt r)⁻¹ ^ 2 * ρ (x + Real.sqrt r • w) * (Real.sqrt r * ⟪w, v⟫_ℝ * Real.sqrt r)
          = ((Real.sqrt r)⁻¹ * Real.sqrt r) ^ 2 * (ρ (x + Real.sqrt r • w) * ⟪w, v⟫_ℝ) := by ring
        _ = ρ (x + Real.sqrt r • w) * ⟪w, v⟫_ℝ := by rw [inv_mul_cancel₀ hsr_ne, one_pow, one_mul])
  have hlim_id : ∫ w : EuclideanSpace ℝ (Fin d),
      normalizedGaussianKernel d 1 0 w • (ρ x • (innerSL ℝ w).smulRight w) =
      ρ x • (1 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) := by
    have h1 : (fun w : EuclideanSpace ℝ (Fin d) ↦
        normalizedGaussianKernel d 1 0 w • (ρ x • (innerSL ℝ w).smulRight w)) =
        fun w ↦ ρ x • (normalizedGaussianKernel d 1 0 w • (innerSL ℝ w).smulRight w) :=
      funext fun _ ↦ smul_comm _ _ _
    rw [h1, integral_smul, integral_standardGaussian_smul_inner_smulRight]
  have hU_lim : Tendsto (fun r : ℝ ↦ (smallBandwidthNormalizer d ρ x r)⁻¹ •
      (((Real.sqrt r)⁻¹) ^ 2 • ∫ z, normalizedGaussianKernel d r x z • gcov z))
      (𝓝[>] 0) (𝓝 (1 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))) := by
    have h := (hZ.inv₀ hρx.ne').smul (hlim_id ▸ hlap)
    simpa [smul_smul, inv_mul_cancel₀ hρx.ne'] using h
  have hcov_tendsto : Tendsto (fun r : ℝ ↦
      r⁻¹ • meanFieldCovOp (meanFieldWeight (normalizedGaussianKernel d r) (densityMeasure d ρ))
        (densityMeasure d ρ) x)
      (𝓝[>] 0) (𝓝 (1 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))) := by
    have hcongr : (fun r : ℝ ↦
        r⁻¹ • meanFieldCovOp (meanFieldWeight (normalizedGaussianKernel d r) (densityMeasure d ρ))
          (densityMeasure d ρ) x) =ᶠ[𝓝[>] 0]
        fun r : ℝ ↦
          (smallBandwidthNormalizer d ρ x r)⁻¹ •
            (((Real.sqrt r)⁻¹) ^ 2 • ∫ z, normalizedGaussianKernel d r x z • gcov z) -
          (innerSL ℝ (smallBandwidthScaledMean d ρ x r)).smulRight
            (smallBandwidthScaledMean d ρ x r) := by
      filter_upwards [eventually_mem_nhdsWithin] with r hr
      have hsum1 := integral_meanFieldWeight_densityMeasure_eq_one hρ_meas hρ_nonneg hρ_int
        hρ_cont hρx hr
      obtain ⟨hwgt_nn, hint_1, _, hint_z⟩ :=
        integrable_meanFieldWeight_moments hρ_meas hρ_nonneg hρ_int hρ_cont hρx hr
      have hint_zz : Integrable
          (fun z ↦ meanFieldWeight (normalizedGaussianKernel d r) (densityMeasure d ρ) x z •
            (innerSL ℝ (z - x)).smulRight (z - x)) (densityMeasure d ρ) := by
        rw [integrable_densityMeasure_iff hρ_meas hρ_nonneg]
        simp_rw [rho_smul_meanFieldWeight_smul]
        exact Integrable.smul (smallBandwidthNormalizer d ρ x r)⁻¹
          (integrable_kernel_smul_of_poly_dom hr hg_meas hρ_int hρ_nonneg hg_dom)
      change r⁻¹ • meanFieldCovOp
          (meanFieldWeight (normalizedGaussianKernel d r) (densityMeasure d ρ))
          (densityMeasure d ρ) x = _
      rw [meanFieldCovOp_apply, meanFieldMean_apply,
        integral_cov_center_shift (densityMeasure d ρ) hwgt_nn hsum1 x x hint_1 hint_z hint_z
          hint_zz, smul_sub]
      congr 1
      · rw [integral_densityMeasure_eq hρ_meas hρ_nonneg]
        simp_rw [rho_smul_meanFieldWeight_smul]
        rw [integral_smul, inv_pow, Real.sq_sqrt hr.le, smul_comm]
      · refine ContinuousLinearMap.ext fun v ↦ ?_
        dsimp only [smallBandwidthScaledMean]
        simp only [smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
          real_inner_smul_left, smul_smul, meanFieldMean_apply]
        congr 1
        have hsq : (Real.sqrt r)⁻¹ * (Real.sqrt r)⁻¹ = r⁻¹ := by
          rw [← mul_inv, Real.mul_self_sqrt hr.le]
        let μr : EuclideanSpace ℝ (Fin d) :=
          ∫ z, meanFieldWeight (normalizedGaussianKernel d r) (densityMeasure d ρ) x z • z
            ∂(densityMeasure d ρ)
        change r⁻¹ * ⟪μr - x, v⟫_ℝ = (Real.sqrt r)⁻¹ * ⟪μr - x, v⟫_ℝ * (Real.sqrt r)⁻¹
        rw [← hsq]; ring
    rw [tendsto_congr' hcongr]
    simpa using hU_lim.sub (tendsto_inner_smulRight hδx hδx)
  have hinv_cov_tendsto : Tendsto (fun r : ℝ ↦
      r • Ring.inverse
        (meanFieldCovOp (meanFieldWeight (normalizedGaussianKernel d r) (densityMeasure d ρ))
          (densityMeasure d ρ) x))
      (𝓝[>] 0) (𝓝 (1 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))) := by
    have hinv_unit := (NormedRing.inverse_continuousAt
      (1 : (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))ˣ)).tendsto.comp hcov_tendsto
    have hcongr : (fun r : ℝ ↦ r • Ring.inverse
        (meanFieldCovOp (meanFieldWeight (normalizedGaussianKernel d r) (densityMeasure d ρ))
          (densityMeasure d ρ) x)) =ᶠ[𝓝[>] 0]
        fun r : ℝ ↦ Ring.inverse (r⁻¹ •
          meanFieldCovOp (meanFieldWeight (normalizedGaussianKernel d r) (densityMeasure d ρ))
            (densityMeasure d ρ) x) :=
      eventually_mem_nhdsWithin.mono fun _ hr ↦ smul_ring_inverse_inv_smul hr.ne' _
    rw [tendsto_congr' hcongr]; simpa [Ring.inverse_one, Function.comp_def] using hinv_unit
  exact ⟨hcov_tendsto, hinv_cov_tendsto⟩

private lemma smallBandwidthCrossCovOp_tendsto [CompleteSpace F]
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_meas : Measurable ρ) (hρ_nonneg : ∀ z, 0 ≤ ρ z)
    (hρ_int : Integrable ρ volume) {x : EuclideanSpace ℝ (Fin d)}
    (hρ_cont : ContinuousAt ρ x) (hρx : 0 < ρ x)
    {A : EuclideanSpace ℝ (Fin d) → F} (hA_int : Integrable A (densityMeasure d ρ))
    {DA : EuclideanSpace ℝ (Fin d) →L[ℝ] F} (hA_diff : HasFDerivAt A DA x) :
    Tendsto (fun r : ℝ ↦
        r⁻¹ • meanFieldFeatureParamCovOp
          (meanFieldWeight (normalizedGaussianKernel d r) (densityMeasure d ρ))
          (densityMeasure d ρ) A x)
      (𝓝[>] 0) (𝓝 DA) := by
  obtain ⟨δ, hδ0, hδ1, hρ_ball, hA_ball⟩ := exists_local_ball_bounds hρ_cont hρx hA_diff
  have hZ := smallBandwidthNormalizer_tendsto hρ_meas hρ_nonneg hρ_int hρ_cont hρx
  have hδx := smallBandwidthScaledMean_tendsto hρ_meas hρ_nonneg hρ_int hρ_cont hρx
  have hδA := smallBandwidthScaledFeatureMean_tendsto hρ_meas hρ_nonneg hρ_int hρ_cont hρx
    hA_int hA_diff
  have hρA_int : Integrable (fun z ↦ ρ z • A z) volume :=
    (integrable_densityMeasure_iff hρ_meas hρ_nonneg A).mp hA_int
  have hρAx_int : Integrable (fun z ↦ ρ z • A x) volume := hρ_int.smul_const (A x)
  have hgA_int : Integrable (fun z ↦ ρ z • (A z - A x)) volume :=
    (hρA_int.sub hρAx_int).congr (Eventually.of_forall fun z ↦ (smul_sub _ _ _).symm)
  let gcross : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] F) :=
    fun z ↦ ρ z • (innerSL ℝ (z - x)).smulRight (A z - A x)
  have hg_meas : AEStronglyMeasurable gcross volume := by
    have hsum_eq : gcross = fun z ↦ ∑ i : Fin d, (z - x).ofLp i •
        (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).smulRight (ρ z • (A z - A x)) := by
      funext z; refine ContinuousLinearMap.ext fun u ↦ ?_
      have hzx : z - x = ∑ i : Fin d, (z - x).ofLp i • EuclideanSpace.single i (1 : ℝ) := by
        refine PiLp.ext fun j ↦ ?_; simp [Pi.single_apply]
      dsimp only [gcross]
      conv_lhs => rw [hzx]
      simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply,
        ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, sum_inner,
        real_inner_smul_left]
      rw [Finset.sum_smul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [smul_smul]; congr 1; ring
    rw [hsum_eq]
    refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦ ?_
    have hc_coord : Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦ (z - x).ofLp i) :=
      (EuclideanSpace.proj i).continuous.comp (continuous_id.sub continuous_const)
    have hc_op : Continuous (fun v : F ↦
        (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).smulRight v) :=
      continuous_inner_smulRight continuous_const continuous_id
    exact hc_coord.aestronglyMeasurable.smul (hc_op.comp_aestronglyMeasurable
      hgA_int.aestronglyMeasurable)
  let Φ : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ ‖ρ z • (A z - A x)‖
  have hΦ_int : Integrable Φ volume := hgA_int.norm
  have hg_dom : ∀ z, ‖gcross z‖ ≤ (1 + ‖x - z‖ ^ 1) * Φ z := fun z ↦ by
    dsimp [gcross, Φ]
    rw [norm_smul, Real.norm_of_nonneg (hρ_nonneg z), norm_smul,
      Real.norm_of_nonneg (hρ_nonneg z), pow_one]
    have hop := norm_smulRight_inner_le (z - x) (A z - A x)
    rw [norm_sub_rev z x] at hop
    calc ρ z * ‖(innerSL ℝ (z - x)).smulRight (A z - A x)‖
        ≤ ρ z * (‖x - z‖ * ‖A z - A x‖) := mul_le_mul_of_nonneg_left hop (hρ_nonneg z)
      _ ≤ (1 + ‖x - z‖) * (ρ z * ‖A z - A x‖) := by
          nlinarith [mul_nonneg (hρ_nonneg z) (norm_nonneg (A z - A x))]
  have hlap := tendsto_rescaled_gaussian_laplace (x := x) 2 (g := gcross)
    (g₀ := fun w ↦ ρ x • (innerSL ℝ w).smulRight (DA w))
    hg_meas hΦ_int (fun _ ↦ norm_nonneg _) hg_dom
    hδ0 hδ1 (by positivity : 0 ≤ (2 * ρ x) * (‖DA‖ + 1))
    (fun z hz ↦ by
      dsimp [gcross]
      rw [norm_smul, Real.norm_of_nonneg (hρ_nonneg z), sq]
      calc ρ z * ‖(innerSL ℝ (z - x)).smulRight (A z - A x)‖
          ≤ (2 * ρ x) * (‖z - x‖ * ((‖DA‖ + 1) * ‖z - x‖)) :=
            mul_le_mul (hρ_ball z hz).2
              ((norm_smulRight_inner_le _ _).trans
                (mul_le_mul_of_nonneg_left (hA_ball z hz) (norm_nonneg _)))
              (norm_nonneg _) (by positivity)
        _ = (2 * ρ x) * (‖DA‖ + 1) * (‖z - x‖ * ‖z - x‖) := by ring)
    (fun w ↦ by
      have harg : Tendsto (fun r : ℝ ↦ x + Real.sqrt r • w) (𝓝[>] 0) (𝓝 x) := by
        simpa using tendsto_const_nhds.add (tendsto_sqrt_nhdsGT_zero.smul_const w)
      have hslope := smallBandwidthSlope_tendsto hA_diff w
      refine ((hρ_cont.tendsto.comp harg).smul
        (tendsto_inner_smulRight tendsto_const_nhds hslope)).congr' ?_
      filter_upwards [eventually_mem_nhdsWithin] with r hr
      have hsr_ne : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
      refine ContinuousLinearMap.ext fun v ↦ ?_
      change (ρ (x + Real.sqrt r • w) •
        (innerSL ℝ w).smulRight ((Real.sqrt r)⁻¹ • (A (x + Real.sqrt r • w) - A x))) v =
        (((Real.sqrt r)⁻¹ ^ 2) • gcross (x + Real.sqrt r • w)) v
      dsimp only [gcross]
      simp only [smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
        add_sub_cancel_left, real_inner_smul_left, smul_smul]
      congr 1
      symm
      calc (Real.sqrt r)⁻¹ ^ 2 * ρ (x + Real.sqrt r • w) * (Real.sqrt r * ⟪w, v⟫_ℝ)
          = ((Real.sqrt r)⁻¹ * Real.sqrt r) *
              (ρ (x + Real.sqrt r • w) * (⟪w, v⟫_ℝ * (Real.sqrt r)⁻¹)) := by ring
        _ = ρ (x + Real.sqrt r • w) * (⟪w, v⟫_ℝ * (Real.sqrt r)⁻¹) := by
            rw [inv_mul_cancel₀ hsr_ne, one_mul])
  have hlim_DA : ∫ w : EuclideanSpace ℝ (Fin d),
      normalizedGaussianKernel d 1 0 w • (ρ x • (innerSL ℝ w).smulRight (DA w)) =
      ρ x • DA := by
    have h1 : (fun w : EuclideanSpace ℝ (Fin d) ↦
        normalizedGaussianKernel d 1 0 w • (ρ x • (innerSL ℝ w).smulRight (DA w))) =
        fun w ↦ ρ x • (DA.comp (normalizedGaussianKernel d 1 0 w • (innerSL ℝ w).smulRight w)) := by
      funext w; refine ContinuousLinearMap.ext fun v ↦ ?_
      simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
        innerSL_apply_apply, map_smul]
      exact smul_comm _ _ _
    have hint_op : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
        normalizedGaussianKernel d 1 0 w • (innerSL ℝ w).smulRight w) volume := by
      refine (integrable_norm_pow_mul_standardGaussian d 2).mono' ?_
        (Eventually.of_forall fun w ↦ ?_)
      · have hc : Continuous (fun w : EuclideanSpace ℝ (Fin d) ↦
            normalizedGaussianKernel d 1 0 w • (innerSL ℝ w).smulRight w) := by
          simp only [normalizedGaussianKernel_apply]; fun_prop
        exact hc.aestronglyMeasurable
      · have hk0 : 0 ≤ normalizedGaussianKernel d 1 0 w := by
          simp only [normalizedGaussianKernel_apply]; positivity
        rw [norm_smul, Real.norm_of_nonneg hk0, mul_comm, sq]
        exact mul_le_mul_of_nonneg_right (norm_smulRight_inner_le w w) hk0
    have hcomm := (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) F DA).integral_comp_comm hint_op
    rw [h1, integral_smul]
    change ρ x • ∫ w : EuclideanSpace ℝ (Fin d),
      (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d))
        (EuclideanSpace ℝ (Fin d)) F DA)
        (normalizedGaussianKernel d 1 0 w • (innerSL ℝ w).smulRight w) = ρ x • DA
    rw [hcomm, integral_standardGaussian_smul_inner_smulRight]; rfl
  have hU_lim : Tendsto (fun r : ℝ ↦ (smallBandwidthNormalizer d ρ x r)⁻¹ •
      (((Real.sqrt r)⁻¹) ^ 2 • ∫ z, normalizedGaussianKernel d r x z • gcross z))
      (𝓝[>] 0) (𝓝 DA) := by
    have h := (hZ.inv₀ hρx.ne').smul (hlim_DA ▸ hlap)
    simpa [smul_smul, inv_mul_cancel₀ hρx.ne'] using h
  have hcongr : (fun r : ℝ ↦
      r⁻¹ • meanFieldFeatureParamCovOp
        (meanFieldWeight (normalizedGaussianKernel d r) (densityMeasure d ρ))
        (densityMeasure d ρ) A x) =ᶠ[𝓝[>] 0]
      fun r : ℝ ↦
        (smallBandwidthNormalizer d ρ x r)⁻¹ •
          (((Real.sqrt r)⁻¹) ^ 2 • ∫ z, normalizedGaussianKernel d r x z • gcross z) -
        (innerSL ℝ (smallBandwidthScaledMean d ρ x r)).smulRight
          (smallBandwidthScaledFeatureMean d ρ A x r) := by
    filter_upwards [eventually_mem_nhdsWithin] with r hr
    have hsum1 := integral_meanFieldWeight_densityMeasure_eq_one hρ_meas hρ_nonneg hρ_int
      hρ_cont hρx hr
    obtain ⟨hwgt_nn, hint_1, _, hint_z⟩ :=
      integrable_meanFieldWeight_moments hρ_meas hρ_nonneg hρ_int hρ_cont hρx hr
    have hint_kA : Integrable (fun z ↦
        meanFieldWeight (normalizedGaussianKernel d r) (densityMeasure d ρ) x z • A z)
        (densityMeasure d ρ) := by
      rw [integrable_densityMeasure_iff hρ_meas hρ_nonneg]
      simp_rw [rho_smul_meanFieldWeight_smul]
      refine Integrable.smul (smallBandwidthNormalizer d ρ x r)⁻¹
        (integrable_kernel_smul_of_poly_dom hr hρA_int.aestronglyMeasurable hρA_int.norm
          (fun _ ↦ norm_nonneg _) (k := 0) fun z ↦ ?_)
      linarith [norm_nonneg (ρ z • A z)]
    have hint_zA : Integrable (fun z ↦
        meanFieldWeight (normalizedGaussianKernel d r) (densityMeasure d ρ) x z •
          (innerSL ℝ (z - x)).smulRight (A z - A x)) (densityMeasure d ρ) := by
      rw [integrable_densityMeasure_iff hρ_meas hρ_nonneg]
      simp_rw [rho_smul_meanFieldWeight_smul]
      exact Integrable.smul (smallBandwidthNormalizer d ρ x r)⁻¹
        (integrable_kernel_smul_of_poly_dom hr hg_meas hΦ_int (fun _ ↦ norm_nonneg _) hg_dom)
    change r⁻¹ • meanFieldFeatureParamCovOp
        (meanFieldWeight (normalizedGaussianKernel d r) (densityMeasure d ρ))
        (densityMeasure d ρ) A x = _
    rw [meanFieldFeatureParamCovOp_apply, meanFieldMean_apply, meanFieldFeatureMean_apply,
      integral_cov_center_shift (densityMeasure d ρ) hwgt_nn hsum1 x (A x) hint_1 hint_z hint_kA
        hint_zA, smul_sub]
    congr 1
    · rw [integral_densityMeasure_eq hρ_meas hρ_nonneg]
      simp_rw [rho_smul_meanFieldWeight_smul]
      rw [integral_smul, inv_pow, Real.sq_sqrt hr.le, smul_comm]
    · refine ContinuousLinearMap.ext fun v ↦ ?_
      dsimp only [smallBandwidthScaledMean, smallBandwidthScaledFeatureMean]
      simp only [smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
        real_inner_smul_left, smul_smul, meanFieldMean_apply, meanFieldFeatureMean_apply]
      congr 1
      have hsq : (Real.sqrt r)⁻¹ * (Real.sqrt r)⁻¹ = r⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt hr.le]
      let μr : EuclideanSpace ℝ (Fin d) :=
        ∫ z, meanFieldWeight (normalizedGaussianKernel d r) (densityMeasure d ρ) x z • z
          ∂(densityMeasure d ρ)
      change r⁻¹ * ⟪μr - x, v⟫_ℝ = (Real.sqrt r)⁻¹ * ⟪μr - x, v⟫_ℝ * (Real.sqrt r)⁻¹
      rw [← hsq]; ring
  rw [tendsto_congr' hcongr]
  simpa using hU_lim.sub (tendsto_inner_smulRight hδx hδA)

private lemma tendsto_clm_comp_id {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {α : Type*} {l : Filter α}
    {T : α → E →L[ℝ] G} {T₀ : E →L[ℝ] G} (hT : Tendsto T l (𝓝 T₀))
    {S : α → E →L[ℝ] E} (hS : Tendsto S l (𝓝 (1 : E →L[ℝ] E))) :
    Tendsto (fun a ↦ (T a).comp (S a)) l (𝓝 T₀) := by
  rw [Metric.tendsto_nhds] at hT hS ⊢
  intro ε hε
  let M : ℝ := ‖T₀‖ + 2
  have hM : 0 < M := by dsimp [M]; positivity
  let δ : ℝ := min 1 (ε / (3 * M))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
  filter_upwards [hT δ hδ, hS δ hδ] with a haT haS
  rw [dist_eq_norm] at haT haS ⊢
  have hT₀_le : ‖T₀‖ ≤ M := by dsimp [M]; linarith [norm_nonneg T₀]
  have hδ_le : δ ≤ ε / (3 * M) := min_le_right _ _
  have hsplit : (T a).comp (S a) - T₀ =
      (T a - T₀).comp (S a) + T₀.comp (S a - 1) := by
    ext v; simp [sub_apply]
  have hsum : (ε / (3 * M)) * M + M * (ε / (3 * M)) = 2 * ε / 3 := by field_simp; ring
  have hS_le : ‖S a‖ ≤ M := by
    calc ‖S a‖ = ‖(S a - 1) + 1‖ := by abel_nf
      _ ≤ ‖S a - 1‖ + ‖(1 : E →L[ℝ] E)‖ := norm_add_le _ _
      _ ≤ 1 + 1 := add_le_add (le_trans haS.le (min_le_left _ _))
            ContinuousLinearMap.norm_id_le
      _ ≤ M := by dsimp [M]; linarith [norm_nonneg T₀]
  rw [hsplit]
  calc ‖(T a - T₀).comp (S a) + T₀.comp (S a - 1)‖
      ≤ ‖T a - T₀‖ * ‖S a‖ + ‖T₀‖ * ‖S a - 1‖ :=
        (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
          (ContinuousLinearMap.opNorm_comp_le _ _))
    _ ≤ (ε / (3 * M)) * M + M * (ε / (3 * M)) :=
        add_le_add (mul_le_mul (le_trans haT.le hδ_le) hS_le (norm_nonneg _) (by positivity))
          (mul_le_mul hT₀_le (le_trans haS.le hδ_le) (norm_nonneg _) hM.le)
    _ = 2 * ε / 3 := hsum
    _ < ε := by linarith

private lemma tendsto_clm_apply {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {α : Type*} {l : Filter α}
    {T : α → E →L[ℝ] G} {T₀ : E →L[ℝ] G} (hT : Tendsto T l (𝓝 T₀))
    {v : α → E} {v₀ : E} (hv : Tendsto v l (𝓝 v₀)) :
    Tendsto (fun a ↦ T a (v a)) l (𝓝 (T₀ v₀)) := by
  rw [Metric.tendsto_nhds] at hT hv ⊢
  intro ε hε
  let M : ℝ := ‖T₀‖ + ‖v₀‖ + 2
  have hM : 0 < M := by dsimp [M]; positivity
  let δ : ℝ := min 1 (ε / (3 * M))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
  filter_upwards [hT δ hδ, hv δ hδ] with a haT hav
  rw [dist_eq_norm] at haT hav ⊢
  have hv_le : ‖v a‖ ≤ M := by
    calc ‖v a‖ = ‖(v a - v₀) + v₀‖ := by abel_nf
      _ ≤ ‖v a - v₀‖ + ‖v₀‖ := norm_add_le _ _
      _ ≤ 1 + ‖v₀‖ := by linarith [le_trans hav.le (min_le_left _ _)]
      _ ≤ M := by dsimp [M]; linarith [norm_nonneg T₀]
  have hT₀_le : ‖T₀‖ ≤ M := by dsimp [M]; linarith [norm_nonneg v₀]
  have hδ_le : δ ≤ ε / (3 * M) := min_le_right _ _
  have hsplit : T a (v a) - T₀ v₀ = (T a - T₀) (v a) + T₀ (v a - v₀) := by
    simp [sub_apply, map_sub]
  have hsum : (ε / (3 * M)) * M + M * (ε / (3 * M)) = 2 * ε / 3 := by field_simp; ring
  rw [hsplit]
  calc ‖(T a - T₀) (v a) + T₀ (v a - v₀)‖
      ≤ ‖T a - T₀‖ * ‖v a‖ + ‖T₀‖ * ‖v a - v₀‖ :=
        (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.le_opNorm _ _)
          (ContinuousLinearMap.le_opNorm _ _))
    _ ≤ (ε / (3 * M)) * M + M * (ε / (3 * M)) :=
        add_le_add (mul_le_mul (le_trans haT.le hδ_le) hv_le (norm_nonneg _) (by positivity))
          (mul_le_mul hT₀_le (le_trans hav.le hδ_le) (norm_nonneg _) hM.le)
    _ = 2 * ε / 3 := hsum
    _ < ε := by linarith

private lemma smallBandwidthApproxDeriv_tendsto [CompleteSpace F]
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_meas : Measurable ρ) (hρ_nonneg : ∀ z, 0 ≤ ρ z)
    (hρ_int : Integrable ρ volume) {x : EuclideanSpace ℝ (Fin d)}
    (hρ_cont : ContinuousAt ρ x) (hρx : 0 < ρ x)
    {A : EuclideanSpace ℝ (Fin d) → F} (hA_int : Integrable A (densityMeasure d ρ))
    {DA : EuclideanSpace ℝ (Fin d) →L[ℝ] F} (hA_diff : HasFDerivAt A DA x) :
    Tendsto (fun r : ℝ ↦
        meanFieldApproxDeriv
          (meanFieldWeight (normalizedGaussianKernel d r) (densityMeasure d ρ))
          (densityMeasure d ρ) A x)
      (𝓝[>] 0) (𝓝 DA) := by
  have hinv_cov := (smallBandwidthCovOp_tendsto hρ_meas hρ_nonneg hρ_int hρ_cont hρx).2
  have hcross := smallBandwidthCrossCovOp_tendsto hρ_meas hρ_nonneg hρ_int hρ_cont hρx
    hA_int hA_diff
  have hcongr : (fun r : ℝ ↦
      meanFieldApproxDeriv
        (meanFieldWeight (normalizedGaussianKernel d r) (densityMeasure d ρ))
        (densityMeasure d ρ) A x) =ᶠ[𝓝[>] 0]
      fun r : ℝ ↦ (r⁻¹ • meanFieldFeatureParamCovOp
        (meanFieldWeight (normalizedGaussianKernel d r) (densityMeasure d ρ))
        (densityMeasure d ρ) A x).comp
        (r • Ring.inverse
          (meanFieldCovOp
            (meanFieldWeight (normalizedGaussianKernel d r) (densityMeasure d ρ))
            (densityMeasure d ρ) x)) := by
    refine eventually_mem_nhdsWithin.mono fun r hr ↦ ?_
    have hr_ne : r ≠ 0 := ne_of_gt hr
    dsimp only
    rw [meanFieldApproxDeriv_def]
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, smul_apply, map_smul, smul_smul,
      mul_inv_cancel₀ hr_ne, one_smul]
  rw [tendsto_congr' hcongr]
  exact tendsto_clm_comp_id hcross hinv_cov

/-- Small-bandwidth (`r ↘ 0`) Laplace concentration theorem for mean-field local moments,
approximate derivative $\underline{D}_{\kappa_r} A(x)$, and centered linear approximation
$\underline{\widetilde{A}}_x(\xi)$:
when $\nu = \rho \, d\mathrm{Leb}$ has a measurable, non-negative, Lebesgue-integrable density
$\rho$ that is continuous at $x$ with $\rho(x) > 0$, and $A \in L^1(\nu)$ is Fréchet differentiable
at $x$ with derivative $DA$ (requiring no global Lipschitz, compact-support, or global
density-boundedness condition), as $r \searrow 0$:
1. $\underline{\mu}^{\kappa_r}(x) \to x$,
2. $\underline{D}_{\kappa_r} A(x) \to DA$, and
3. $\underline{\widetilde{A}}_x(\xi) \to A(x) + DA(\xi - x)$. -/
theorem tendsto_meanFieldCenteredLinApprox_nhdsGT [CompleteSpace F]
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_meas : Measurable ρ)
    (hρ_nonneg : ∀ z, 0 ≤ ρ z) (hρ_int : Integrable ρ volume)
    {x : EuclideanSpace ℝ (Fin d)} (hρ_cont : ContinuousAt ρ x) (hρx : 0 < ρ x)
    {A : EuclideanSpace ℝ (Fin d) → F}
    (hA_int : Integrable A (volume.withDensity (fun z ↦ ENNReal.ofReal (ρ z))))
    {DA : EuclideanSpace ℝ (Fin d) →L[ℝ] F} (hA_diff : HasFDerivAt A DA x)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    let ν : Measure (EuclideanSpace ℝ (Fin d)) := volume.withDensity (fun z ↦ ENNReal.ofReal (ρ z))
    Tendsto (fun r ↦ meanFieldMean (meanFieldWeight (normalizedGaussianKernel d r) ν) ν x)
        (𝓝[>] 0) (𝓝 x) ∧
    Tendsto (fun r ↦ meanFieldApproxDeriv (meanFieldWeight (normalizedGaussianKernel d r) ν) ν A x)
        (𝓝[>] 0) (𝓝 DA) ∧
    Tendsto (fun r ↦ meanFieldCenteredLinApprox
        (meanFieldWeight (normalizedGaussianKernel d r) ν) ν A x ξ)
        (𝓝[>] 0) (𝓝 (A x + DA (ξ - x))) := by
  have hmean := smallBandwidthMean_tendsto hρ_meas hρ_nonneg hρ_int hρ_cont hρx
  have hderiv := smallBandwidthApproxDeriv_tendsto hρ_meas hρ_nonneg hρ_int hρ_cont hρx
    hA_int hA_diff
  refine ⟨hmean, hderiv, ?_⟩
  simp only [meanFieldCenteredLinApprox_apply]
  have hAx_lim : Tendsto (fun r : ℝ ↦
      A (meanFieldMean
        (meanFieldWeight (normalizedGaussianKernel d r) (densityMeasure d ρ))
        (densityMeasure d ρ) x))
      (𝓝[>] 0) (𝓝 (A x)) :=
    hA_diff.continuousAt.tendsto.comp hmean
  have hlin_lim : Tendsto (fun r : ℝ ↦
      meanFieldApproxDeriv
        (meanFieldWeight (normalizedGaussianKernel d r) (densityMeasure d ρ))
        (densityMeasure d ρ) A x
        (ξ - meanFieldMean
          (meanFieldWeight (normalizedGaussianKernel d r) (densityMeasure d ρ))
          (densityMeasure d ρ) x))
      (𝓝[>] 0) (𝓝 (DA (ξ - x))) :=
    tendsto_clm_apply hderiv (tendsto_const_nhds.sub hmean)
  exact hAx_lim.add hlin_lim

/-- Polynomial-growth specialization of `tendsto_meanFieldCenteredLinApprox_nhdsGT`: any measurable
map `A` satisfying a polynomial bound `‖A z‖ ≤ C * (1 + ‖z‖ ^ q)` (covering quadratic, quartic
Himmelblau, polynomial, and smooth nonlinear forward maps) satisfies the small-bandwidth Taylor
limit as `r ↘ 0` whenever `ν = ρ dLeb` has finite `q`-th moment and `ρ` is continuous and strictly
positive at `x`. -/
theorem tendsto_meanFieldCenteredLinApprox_nhdsGT_of_polyGrowth [CompleteSpace F]
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_meas : Measurable ρ)
    (hρ_nonneg : ∀ z, 0 ≤ ρ z) (hρ_int : Integrable ρ volume)
    {x : EuclideanSpace ℝ (Fin d)} (hρ_cont : ContinuousAt ρ x) (hρx : 0 < ρ x)
    {A : EuclideanSpace ℝ (Fin d) → F}
    (hA_meas : AEStronglyMeasurable A (volume.withDensity (fun z ↦ ENNReal.ofReal (ρ z))))
    {C : ℝ} {q : ℕ}
    (hq_int : Integrable (fun z ↦ ‖z‖ ^ q) (volume.withDensity (fun z ↦ ENNReal.ofReal (ρ z))))
    (hA_poly : ∀ z, ‖A z‖ ≤ C * (1 + ‖z‖ ^ q))
    {DA : EuclideanSpace ℝ (Fin d) →L[ℝ] F} (hA_diff : HasFDerivAt A DA x)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    let ν : Measure (EuclideanSpace ℝ (Fin d)) := volume.withDensity (fun z ↦ ENNReal.ofReal (ρ z))
    Tendsto (fun r ↦ meanFieldMean (meanFieldWeight (normalizedGaussianKernel d r) ν) ν x)
        (𝓝[>] 0) (𝓝 x) ∧
    Tendsto (fun r ↦ meanFieldApproxDeriv (meanFieldWeight (normalizedGaussianKernel d r) ν) ν A x)
        (𝓝[>] 0) (𝓝 DA) ∧
    Tendsto (fun r ↦ meanFieldCenteredLinApprox
        (meanFieldWeight (normalizedGaussianKernel d r) ν) ν A x ξ)
        (𝓝[>] 0) (𝓝 (A x + DA (ξ - x))) := by
  let ν : Measure (EuclideanSpace ℝ (Fin d)) := volume.withDensity (fun z ↦ ENNReal.ofReal (ρ z))
  have h1_int : Integrable (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) ν := by
    change Integrable (fun _ ↦ (1 : ℝ)) (densityMeasure d ρ)
    rw [integrable_densityMeasure_iff hρ_meas hρ_nonneg]
    simpa using hρ_int
  have hA_int : Integrable A ν := by
    refine ((h1_int.add hq_int).const_mul (max C 0)).mono' hA_meas (Eventually.of_forall fun z ↦ ?_)
    dsimp only [Pi.add_apply]
    have h1 : 0 ≤ 1 + ‖z‖ ^ q := by positivity
    calc ‖A z‖ ≤ C * (1 + ‖z‖ ^ q) := hA_poly z
      _ ≤ max C 0 * (1 + ‖z‖ ^ q) := mul_le_mul_of_nonneg_right (le_max_left C 0) h1
  exact tendsto_meanFieldCenteredLinApprox_nhdsGT hρ_meas hρ_nonneg hρ_int hρ_cont hρx
    hA_int hA_diff ξ

/-- As the Gaussian kernel bandwidth `r ↘ 0`, the locally weighted mean-field feature mean
`μ̲_A^{κ_r}(x)` converges to `A(x)`. -/
theorem tendsto_meanFieldFeatureMean_nhdsGT [CompleteSpace F]
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_meas : Measurable ρ)
    (hρ_nonneg : ∀ z, 0 ≤ ρ z) (hρ_int : Integrable ρ volume)
    {x : EuclideanSpace ℝ (Fin d)} (hρ_cont : ContinuousAt ρ x) (hρx : 0 < ρ x)
    {A : EuclideanSpace ℝ (Fin d) → F}
    (hA_int : Integrable A (volume.withDensity (fun z ↦ ENNReal.ofReal (ρ z))))
    {DA : EuclideanSpace ℝ (Fin d) →L[ℝ] F} (hA_diff : HasFDerivAt A DA x) :
    let ν : Measure (EuclideanSpace ℝ (Fin d)) := volume.withDensity (fun z ↦ ENNReal.ofReal (ρ z))
    Tendsto (fun r ↦ meanFieldFeatureMean (meanFieldWeight (normalizedGaussianKernel d r) ν) ν A x)
      (𝓝[>] 0) (𝓝 (A x)) := by
  have hδ := smallBandwidthScaledFeatureMean_tendsto hρ_meas hρ_nonneg hρ_int hρ_cont hρx
    hA_int hA_diff
  have hdiff : Tendsto (fun r : ℝ ↦ Real.sqrt r • smallBandwidthScaledFeatureMean d ρ A x r)
      (𝓝[>] 0) (𝓝 ((0 : ℝ) • (0 : F))) :=
    tendsto_sqrt_nhdsGT_zero.smul hδ
  have hcongr : (fun r : ℝ ↦
      meanFieldFeatureMean (meanFieldWeight (normalizedGaussianKernel d r) (densityMeasure d ρ))
        (densityMeasure d ρ) A x - A x) =ᶠ[𝓝[>] 0]
      fun r : ℝ ↦ Real.sqrt r • smallBandwidthScaledFeatureMean d ρ A x r := by
    refine eventually_mem_nhdsWithin.mono fun r hr ↦ ?_
    dsimp [smallBandwidthScaledFeatureMean]
    rw [← smul_assoc, smul_eq_mul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hr).ne', one_smul]
  have hsub0 : Tendsto (fun r : ℝ ↦
      meanFieldFeatureMean (meanFieldWeight (normalizedGaussianKernel d r) (densityMeasure d ρ))
        (densityMeasure d ρ) A x - A x) (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_congr' hcongr]; simpa using hdiff
  change Tendsto (fun r ↦
      meanFieldFeatureMean (meanFieldWeight (normalizedGaussianKernel d r) (densityMeasure d ρ))
        (densityMeasure d ρ) A x) (𝓝[>] 0) (𝓝 (A x))
  simpa using hsub0.add (tendsto_const_nhds (x := A x))

/-- As the Gaussian kernel bandwidth `r ↘ 0`, the uncentered mean-field linear approximation
`A̲_x(ξ)` converges to the first-order Taylor expansion `A(x) + DA(ξ - x)`. -/
theorem tendsto_meanFieldLinApprox_nhdsGT [CompleteSpace F]
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_meas : Measurable ρ)
    (hρ_nonneg : ∀ z, 0 ≤ ρ z) (hρ_int : Integrable ρ volume)
    {x : EuclideanSpace ℝ (Fin d)} (hρ_cont : ContinuousAt ρ x) (hρx : 0 < ρ x)
    {A : EuclideanSpace ℝ (Fin d) → F}
    (hA_int : Integrable A (volume.withDensity (fun z ↦ ENNReal.ofReal (ρ z))))
    {DA : EuclideanSpace ℝ (Fin d) →L[ℝ] F} (hA_diff : HasFDerivAt A DA x)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    let ν : Measure (EuclideanSpace ℝ (Fin d)) := volume.withDensity (fun z ↦ ENNReal.ofReal (ρ z))
    Tendsto (fun r ↦ meanFieldLinApprox (meanFieldWeight (normalizedGaussianKernel d r) ν) ν A x ξ)
      (𝓝[>] 0) (𝓝 (A x + DA (ξ - x))) := by
  have hfmean := tendsto_meanFieldFeatureMean_nhdsGT hρ_meas hρ_nonneg hρ_int hρ_cont hρx
    hA_int hA_diff
  obtain ⟨hmean, hderiv, _⟩ := tendsto_meanFieldCenteredLinApprox_nhdsGT hρ_meas hρ_nonneg hρ_int
    hρ_cont hρx hA_int hA_diff ξ
  simp only [meanFieldLinApprox_apply]
  exact hfmean.add (tendsto_clm_apply hderiv (tendsto_const_nhds.sub hmean))

end SmallBandwidthLimit

end Papers.arxiv_2402_00027
