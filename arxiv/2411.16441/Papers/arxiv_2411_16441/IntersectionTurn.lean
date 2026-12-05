module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gourab Ghatak, Sanjoy Kumar Jhawar, Martin
   Haenggi, "Line-constrained nearest-neighbor distance distributions and two-turn bounds for
   Poisson line Cox processes", arXiv:2411.16441 (v3), https://arxiv.org/abs/2411.16441. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticGeometry.PoissonLineProcess.Basic
public import PaperLib.Probability.StochasticGeometry.PoissonLineProcess.Cox
public import PaperLib.Probability.RandomMeasure.CoxRandomTest
public import Papers.arxiv_2411_16441.IntersectionTurnBranch
public import TauCeti.Probability.PointProcess.Poisson.Laplace

/-!
# Typical-Intersection One-Turn Distribution and Sharp Bounds (Section 4)

This module formalizes Theorem 4.2 (`thm:intersection-law`, eqs. `eq:SI`–`eq:FI`) and
Proposition 4.3 (`prop:intersection-bounds`, eqs. `eq:intersection-bounds`–`eq:simple-upper-bound`)
of `arXiv:2411.16441v3` directly on `IsTypicalIntersectionPLCP` and
`IsRandomAngleTypicalIntersectionPLCP` on `EuclideanSpace ℝ (Fin 2)`:

1. **Spatial Intensity Exponent and Closed-Form Survival / CDF**:
   - `spatialIntersectionExponent` and its identity
     `spatialIntersectionExponent_eq_mul_intersectionH` with $\lambda H(t, \theta)$.
   - Survival function `typicalIntersectionSurvival` and CDF `typicalIntersectionCDF` with
     monotonicity in $t$ and $\mu$.
2. **Theorem 4.2 (`thm:intersection-law`, eqs. `eq:SI`–`eq:FI`)**:
   - Conditional fixed-angle spatial laws `theorem4_2_conditional_survival`,
     `theorem4_2_conditional_survival_mu_zero`, and `theorem4_2_conditional_CDF`.
   - Full random-angle spatial laws `theorem4_2_typicalIntersection_survival`,
     `theorem4_2_typicalIntersection_survival_mu_zero`, and
     `theorem4_2_typicalIntersection_CDF` on `IsRandomAngleTypicalIntersectionPLCP`.
3. **Proposition 4.3 (`prop:intersection-bounds`, eqs. `eq:intersection-bounds`,
   `eq:simple-upper-bound`)**:
   - Analytical bounds `proposition4_3_intersection_bounds` and
     `proposition4_3_simple_upper_bound`.
   - Spatial corollaries `proposition4_3_spatial_intersection_bounds` and
     `proposition4_3_spatial_simple_upper_bound` on `IsRandomAngleTypicalIntersectionPLCP`.
-/

public section

namespace Papers.arxiv_2411_16441

open MeasureTheory ProbabilityTheory PaperLib PaperLib.ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology Papers.arxiv_2411_16441

/-! ## Spatial Intensity Exponent and Closed-Form Survival / CDF (`eq:SI`, `eq:FI`) -/

/-- Spatial intensity integral governing the residual-line void probability from the typical
intersection at angle `θ`:
$\Lambda(\lambda, \mu, t, \theta) = \lambda \int_{[0,\pi) \times \mathbb{R}}
\left(1 - e^{-\mu Z_{\mathrm{exact}}(t, \theta, \alpha, r)}\right)\,\mathrm{d}(\alpha, r)$. -/
noncomputable def spatialIntersectionExponent (lam mu t θ : ℝ) : ℝ :=
  lam * ∫ q in Ico (0 : ℝ) π ×ˢ (univ : Set ℝ),
    (1 - exp (-mu * exactSpatialVoidLength t θ q.1 q.2))

theorem spatialIntersectionExponent_def (lam mu t θ : ℝ) :
    spatialIntersectionExponent lam mu t θ =
      lam * ∫ q in Ico (0 : ℝ) π ×ˢ (univ : Set ℝ),
        (1 - exp (-mu * exactSpatialVoidLength t θ q.1 q.2)) := by
  unfold spatialIntersectionExponent; rfl

@[simp]
theorem spatialIntersectionExponent_mu_zero (lam t θ : ℝ) :
    spatialIntersectionExponent lam 0 t θ = 0 := by
  simp [spatialIntersectionExponent_def]

theorem spatialIntersectionExponent_eq_mul_intersectionH (lam : ℝ) {mu t : ℝ}
    (hmu : 0 ≤ mu) (ht : 0 ≤ t) (θ : ℝ) :
    spatialIntersectionExponent lam mu t θ = lam * intersectionH mu t θ := by
  rw [spatialIntersectionExponent_def, intersectionH_eq_setIntegral_exactSpatialVoidLength hmu ht]

theorem spatialIntersectionExponent_nonneg {lam mu t θ : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) :
    0 ≤ spatialIntersectionExponent lam mu t θ := by
  rw [spatialIntersectionExponent_def]
  refine mul_nonneg hlam (setIntegral_nonneg (measurableSet_Ico.prod MeasurableSet.univ) ?_)
  intro q _
  have h1 : exp (-mu * exactSpatialVoidLength t θ q.1 q.2) ≤ 1 :=
    exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hmu)
        (exactSpatialVoidLength_nonneg t θ q.1 q.2))
  linarith

theorem spatialIntersectionExponent_mono_t {lam mu θ : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) :
    Monotone (fun t ↦ spatialIntersectionExponent lam mu t θ) := by
  intro t₁ t₂ ht
  dsimp only
  rw [spatialIntersectionExponent_def, spatialIntersectionExponent_def]
  refine mul_le_mul_of_nonneg_left ?_ hlam
  refine setIntegral_mono_on
    (integrableOn_one_sub_exp_exactSpatialVoidLength mu t₁ θ hmu)
    (integrableOn_one_sub_exp_exactSpatialVoidLength mu t₂ θ hmu)
    (measurableSet_Ico.prod MeasurableSet.univ) fun q _ ↦ ?_
  have hZ := exactSpatialVoidLength_mono_t (θ := θ) (α := q.1) (r := q.2) ht
  linarith [exp_le_exp.mpr (by nlinarith : -mu * exactSpatialVoidLength t₂ θ q.1 q.2 ≤
    -mu * exactSpatialVoidLength t₁ θ q.1 q.2)]

theorem spatialIntersectionExponent_mono_mu {lam mu₁ mu₂ t θ : ℝ}
    (hlam : 0 ≤ lam) (hmu₁ : 0 ≤ mu₁) (hmu : mu₁ ≤ mu₂) :
    spatialIntersectionExponent lam mu₁ t θ ≤ spatialIntersectionExponent lam mu₂ t θ := by
  rw [spatialIntersectionExponent_def, spatialIntersectionExponent_def]
  refine mul_le_mul_of_nonneg_left ?_ hlam
  refine setIntegral_mono_on
    (integrableOn_one_sub_exp_exactSpatialVoidLength mu₁ t θ hmu₁)
    (integrableOn_one_sub_exp_exactSpatialVoidLength mu₂ t θ (hmu₁.trans hmu))
    (measurableSet_Ico.prod MeasurableSet.univ) fun q _ ↦ ?_
  have hZ := exactSpatialVoidLength_nonneg t θ q.1 q.2
  linarith [exp_le_exp.mpr (by nlinarith : -mu₂ * exactSpatialVoidLength t θ q.1 q.2 ≤
    -mu₁ * exactSpatialVoidLength t θ q.1 q.2)]

theorem spatialIntersectionExponent_le_mul_exclusionMeasure {lam mu t θ : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (ht : 0 ≤ t) (hθ : θ ∈ Icc 0 π) :
    spatialIntersectionExponent lam mu t θ ≤ lam * intersectionExclusionMeasure t θ := by
  rw [spatialIntersectionExponent_eq_mul_intersectionH lam hmu ht θ]
  exact mul_le_mul_of_nonneg_left (intersectionH_le_exclusionMeasure hmu ht hθ) hlam

/-- Survival function $S_{\mathrm{I}}(t) = \frac{1}{2} \int_0^\pi
\exp(-4\mu t - \lambda H(t, \theta)) \sin\theta\,\mathrm{d}\theta$ of the one-turn nearest-neighbor
distance $D_{\mathrm{I}}$ from the typical PLP intersection (Theorem 4.2, eq. `eq:SI`). -/
noncomputable def typicalIntersectionSurvival (lam mu t : ℝ) : ℝ :=
  (1 / 2) * ∫ θ in (0 : ℝ)..π, exp (-4 * mu * t - lam * intersectionH mu t θ) * sin θ

theorem typicalIntersectionSurvival_def (lam mu t : ℝ) :
    typicalIntersectionSurvival lam mu t =
      (1 / 2) * ∫ θ in (0 : ℝ)..π, exp (-4 * mu * t - lam * intersectionH mu t θ) * sin θ := by
  unfold typicalIntersectionSurvival; rfl

/-- Distribution function $F_{\mathrm{I}}(t) = 1 - S_{\mathrm{I}}(t)$ of the one-turn
nearest-neighbor distance $D_{\mathrm{I}}$ from the typical PLP intersection
(Theorem 4.2, eq. `eq:FI`). -/
noncomputable def typicalIntersectionCDF (lam mu t : ℝ) : ℝ :=
  1 - typicalIntersectionSurvival lam mu t

theorem typicalIntersectionCDF_def (lam mu t : ℝ) :
    typicalIntersectionCDF lam mu t = 1 - typicalIntersectionSurvival lam mu t := by
  unfold typicalIntersectionCDF; rfl

@[simp]
theorem typicalIntersectionSurvival_mu_zero (lam t : ℝ) :
    typicalIntersectionSurvival lam 0 t = 1 := by
  rw [typicalIntersectionSurvival_def]
  simp only [mul_zero, zero_mul, intersectionH_mu_zero, sub_zero, exp_zero, one_mul,
    integral_sin_zero_pi]
  norm_num

@[simp]
theorem typicalIntersectionCDF_mu_zero (lam t : ℝ) :
    typicalIntersectionCDF lam 0 t = 0 := by
  simp [typicalIntersectionCDF_def]

private theorem intervalIntegrable_typicalIntersectionSurvival_integrand
    {lam mu t : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (ht : 0 ≤ t) :
    IntervalIntegrable
      (fun θ : ℝ ↦ exp (-4 * mu * t - lam * intersectionH mu t θ) * sin θ) volume 0 π := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le pi_pos.le]
  have hmeas : Measurable fun θ : ℝ ↦
      exp (-4 * mu * t - lam * intersectionH mu t θ) * sin θ :=
    ((measurable_const.sub ((measurable_intersectionH hmu ht).const_mul lam)).exp).mul
      continuous_sin.measurable
  refine IntegrableOn.of_bound measure_Ioc_lt_top hmeas.aestronglyMeasurable 1
    (ae_of_all _ fun θ ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
  have hexp : exp (-4 * mu * t - lam * intersectionH mu t θ) ≤ 1 := by
    rw [exp_le_one_iff]
    have hH := intersectionH_nonneg hmu ht θ
    nlinarith
  have hsin : |sin θ| ≤ 1 := abs_sin_le_one θ
  calc
    exp (-4 * mu * t - lam * intersectionH mu t θ) * |sin θ| ≤ 1 * 1 :=
      mul_le_mul hexp hsin (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem typicalIntersectionSurvival_nonneg (lam mu t : ℝ) :
    0 ≤ typicalIntersectionSurvival lam mu t := by
  rw [typicalIntersectionSurvival_def]
  refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg pi_pos.le fun θ hθ ↦ ?_)
  exact mul_nonneg (exp_pos _).le (sin_nonneg_of_mem_Icc hθ)

theorem typicalIntersectionSurvival_antitone_t {lam mu t₁ t₂ : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (ht₁ : 0 ≤ t₁) (ht : t₁ ≤ t₂) :
    typicalIntersectionSurvival lam mu t₂ ≤ typicalIntersectionSurvival lam mu t₁ := by
  rw [typicalIntersectionSurvival_def, typicalIntersectionSurvival_def]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine intervalIntegral.integral_mono_on pi_pos.le
    (intervalIntegrable_typicalIntersectionSurvival_integrand hlam hmu (ht₁.trans ht))
    (intervalIntegrable_typicalIntersectionSurvival_integrand hlam hmu ht₁) fun θ hθ ↦ ?_
  have hH := intersectionH_mono_t hmu ht₁ ht θ
  have hexp : exp (-4 * mu * t₂ - lam * intersectionH mu t₂ θ) ≤
      exp (-4 * mu * t₁ - lam * intersectionH mu t₁ θ) :=
    exp_le_exp.mpr (by nlinarith)
  exact mul_le_mul_of_nonneg_right hexp (sin_nonneg_of_mem_Icc hθ)

theorem typicalIntersectionSurvival_antitone_mu {lam mu₁ mu₂ t : ℝ}
    (hlam : 0 ≤ lam) (hmu₁ : 0 ≤ mu₁) (hmu : mu₁ ≤ mu₂) (ht : 0 ≤ t) :
    typicalIntersectionSurvival lam mu₂ t ≤ typicalIntersectionSurvival lam mu₁ t := by
  rw [typicalIntersectionSurvival_def, typicalIntersectionSurvival_def]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine intervalIntegral.integral_mono_on pi_pos.le
    (intervalIntegrable_typicalIntersectionSurvival_integrand hlam (hmu₁.trans hmu) ht)
    (intervalIntegrable_typicalIntersectionSurvival_integrand hlam hmu₁ ht) fun θ hθ ↦ ?_
  have hH := intersectionH_mono_mu hmu₁ hmu ht θ
  have hexp : exp (-4 * mu₂ * t - lam * intersectionH mu₂ t θ) ≤
      exp (-4 * mu₁ * t - lam * intersectionH mu₁ t θ) :=
    exp_le_exp.mpr (by nlinarith)
  exact mul_le_mul_of_nonneg_right hexp (sin_nonneg_of_mem_Icc hθ)

theorem typicalIntersectionCDF_mono_t {lam mu t₁ t₂ : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (ht₁ : 0 ≤ t₁) (ht : t₁ ≤ t₂) :
    typicalIntersectionCDF lam mu t₁ ≤ typicalIntersectionCDF lam mu t₂ := by
  rw [typicalIntersectionCDF_def, typicalIntersectionCDF_def]
  linarith [typicalIntersectionSurvival_antitone_t hlam hmu ht₁ ht]

theorem typicalIntersectionCDF_mono_mu {lam mu₁ mu₂ t : ℝ}
    (hlam : 0 ≤ lam) (hmu₁ : 0 ≤ mu₁) (hmu : mu₁ ≤ mu₂) (ht : 0 ≤ t) :
    typicalIntersectionCDF lam mu₁ t ≤ typicalIntersectionCDF lam mu₂ t := by
  rw [typicalIntersectionCDF_def, typicalIntersectionCDF_def]
  linarith [typicalIntersectionSurvival_antitone_mu hlam hmu₁ hmu ht]

/-! ## Theorem 4.2: Conditional and Random-Angle Spatial One-Turn Laws -/

private theorem indepFun_void_xy_branches {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {lam mu θ t : ℝ}
    {Φ_L : Ω → Measure (ℝ × ℝ)} {Φ_branches : Ω → Measure (EuclideanSpace ℝ (Fin 2))}
    {Φ_x Φ_y : Ω → Measure ℝ}
    (h : IsTypicalIntersectionPLCP P lam mu θ Φ_L Φ_branches Φ_x Φ_y) (ht : 0 ≤ t)
    {E : Set (Measure (ℝ × ℝ) × EuclideanSpace ℝ (Fin 2))} (hE : MeasurableSet E)
    (hEB : E ⊆ univ ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) t)
    (hfin_B : ∀ᵐ ω ∂P, plcpDirectedMeasure mu (Φ_L ω)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) t) < ∞) :
    ∃ A_void : Set Ω, MeasurableSet A_void ∧
      (({ω | Φ_x ω (Icc (-t) t) = 0} ∩ {ω | Φ_y ω (Icc (-t) t) = 0} ∩
          {ω | Φ_branches ω {z | (Φ_L ω, z) ∈ E} = 0} : Set Ω) =ᵐ[P] A_void) ∧
      P.real A_void =
        exp (-4 * mu * t) * P.real {ω | Φ_branches ω {z | (Φ_L ω, z) ∈ E} = 0} := by
  have := h.isProbabilityMeasure
  let B := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) t
  have hB : MeasurableSet B := measurableSet_closedBall
  let S_1 : Set (Measure ℝ) := {η | η (Icc (-t) t) = 0}
  have hS1_meas : MeasurableSet S_1 :=
    (Measure.measurable_coe measurableSet_Icc) (measurableSet_singleton 0)
  let evalB (p : Measure (ℝ × ℝ) × Measure (EuclideanSpace ℝ (Fin 2))) : ℝ≥0∞ :=
    if p.2.restrict B univ < ∞ then (p.2.restrict B) {z | (p.1, z) ∈ E} else 0
  have hm_eval : Measurable evalB :=
    (measurable_finEval_set E hE).comp
      (measurable_fst.prodMk ((Measure.measurable_restrict_const hB).comp measurable_snd))
  let S_b : Set (Measure (ℝ × ℝ) × Measure (EuclideanSpace ℝ (Fin 2))) := {p | evalB p = 0}
  have hSb_meas : MeasurableSet S_b := hm_eval (measurableSet_singleton 0)
  let S_yb : Set (Measure ℝ × Measure (ℝ × ℝ) × Measure (EuclideanSpace ℝ (Fin 2))) :=
    S_1 ×ˢ S_b
  have hSyb_meas : MeasurableSet S_yb := hS1_meas.prod hSb_meas
  let A_void : Set Ω := Φ_x ⁻¹' S_1 ∩ (fun ω ↦ (Φ_y ω, Φ_L ω, Φ_branches ω)) ⁻¹' S_yb
  have hA_meas : MeasurableSet A_void :=
    (h.isLinePointProcess_x.measurable hS1_meas).inter
      ((h.isLinePointProcess_y.measurable.prodMk
        (h.isPlanarPoissonLineProcess.measurable.prodMk h.isDirectedPoisson.measurable_left))
        hSyb_meas)
  have hNB_lt : ∀ᵐ ω ∂P, Φ_branches ω B < ∞ := by
    have hlt := (h.isDirectedPoisson.isCoxProcess.restrict hB).ae_lt_top .univ (by
      filter_upwards [hfin_B] with ω hω
      simpa [Measure.restrict_apply_univ] using hω)
    filter_upwards [hlt] with ω hω
    simpa [Measure.restrict_apply_univ] using hω
  have hEx (μ_L : Measure (ℝ × ℝ)) : {z | (μ_L, z) ∈ E} ⊆ B := fun z hz ↦ (hEB hz).2
  have hEx_meas (μ_L : Measure (ℝ × ℝ)) : MeasurableSet {z | (μ_L, z) ∈ E} :=
    measurable_prodMk_left hE
  have hae_b :
      ({ω | Φ_branches ω {z | (Φ_L ω, z) ∈ E} = 0} : Set Ω) =ᵐ[P]
        ((fun ω ↦ (Φ_L ω, Φ_branches ω)) ⁻¹' S_b) := by
    filter_upwards [hNB_lt] with ω hω
    have hω' : (Φ_branches ω).restrict B univ < ∞ := by
      simpa [Measure.restrict_apply_univ] using hω
    change (Φ_branches ω {z | (Φ_L ω, z) ∈ E} = 0) ↔ (evalB (Φ_L ω, Φ_branches ω) = 0)
    simp only [evalB, hω', ↓reduceIte, Measure.restrict_apply (hEx_meas (Φ_L ω)),
      inter_eq_left.mpr (hEx (Φ_L ω))]
  have hae_A :
      ({ω | Φ_x ω (Icc (-t) t) = 0} ∩ {ω | Φ_y ω (Icc (-t) t) = 0} ∩
          {ω | Φ_branches ω {z | (Φ_L ω, z) ∈ E} = 0} : Set Ω) =ᵐ[P] A_void := by
    filter_upwards [hae_b] with ω hω
    change ((Φ_x ω (Icc (-t) t) = 0 ∧ Φ_y ω (Icc (-t) t) = 0) ∧
        Φ_branches ω {z | (Φ_L ω, z) ∈ E} = 0) ↔
      (Φ_x ω (Icc (-t) t) = 0 ∧ Φ_y ω (Icc (-t) t) = 0 ∧
        evalB (Φ_L ω, Φ_branches ω) = 0)
    rw [show (Φ_branches ω {z | (Φ_L ω, z) ∈ E} = 0) ↔
        (evalB (Φ_L ω, Φ_branches ω) = 0) from hω, and_assoc]
  have hfac1 :=
    (indepFun_iff_measure_inter_preimage_eq_mul.mp h.indepFun_x) S_1 S_yb hS1_meas hSyb_meas
  have hfac2 :=
    (indepFun_iff_measure_inter_preimage_eq_mul.mp h.indepFun_y) S_1 S_b hS1_meas hSb_meas
  have hpre_eq :
      ((fun ω ↦ (Φ_y ω, Φ_L ω, Φ_branches ω)) ⁻¹' S_yb) =
        Φ_y ⁻¹' S_1 ∩ (fun ω ↦ (Φ_L ω, Φ_branches ω)) ⁻¹' S_b := by
    ext ω; simp [S_yb]
  refine ⟨A_void, hA_meas, hae_A, ?_⟩
  have hSx_eq : Φ_x ⁻¹' S_1 = {ω | Φ_x ω (Icc (-t) t) = 0} := rfl
  have hSy_eq : Φ_y ⁻¹' S_1 = {ω | Φ_y ω (Icc (-t) t) = 0} := rfl
  change P.real (Φ_x ⁻¹' S_1 ∩ (fun ω ↦ (Φ_y ω, Φ_L ω, Φ_branches ω)) ⁻¹' S_yb) = _
  rw [Measure.real, hfac1, ENNReal.toReal_mul, hpre_eq, hfac2, ENNReal.toReal_mul,
    ← Measure.real_def, ← Measure.real_def, ← Measure.real_def, hSx_eq, hSy_eq,
    h.isLinePointProcess_x.void_prob_symmetric ht,
    h.isLinePointProcess_y.void_prob_symmetric ht, ← measureReal_congr hae_b, ← mul_assoc,
    ← Real.exp_add]
  congr 2
  ring

private theorem ae_cos_sub_ne_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Φ_L : Ω → Measure (ℝ × ℝ)} {lam : ℝ}
    (h : IsPlanarPoissonLineProcess P Φ_L lam) (θ : ℝ) :
    ∀ᵐ ω ∂P, ∀ q ∈ (Φ_L ω).positiveSingletons, cos (q.1 - θ) ≠ 0 := by
  let Z : Set ℝ := range (fun k : ℤ ↦ θ + (2 * k + 1) * π / 2)
  have hZ_count : Z.Countable := countable_range _
  have hZ_meas : MeasurableSet Z := hZ_count.measurableSet
  have hZ_vol : volume Z = 0 := hZ_count.measure_zero volume
  have hzero : ∀ᵐ ω ∂P, Φ_L ω (Z ×ˢ univ) = 0 := by
    refine h.ae_null_set_zero (hZ_meas.prod MeasurableSet.univ) ?_
    rw [def1PlpIntensity_def, smul_apply, smul_eq_mul, Measure.prod_prod,
      Measure.restrict_apply hZ_meas]
    have h0 : volume (Z ∩ Ico 0 π) = 0 := measure_mono_null inter_subset_left hZ_vol
    rw [h0, zero_mul, mul_zero]
  filter_upwards [h.ae_isSimple_full, hzero] with ω hsimp hωZ q hq
  intro hcos
  rw [cos_eq_zero_iff] at hcos
  obtain ⟨k, hk⟩ := hcos
  have hqZ : q ∈ Z ×ˢ univ := ⟨⟨k, by linarith⟩, mem_univ _⟩
  have h1q : 1 ≤ Φ_L ω {q} :=
    hsimp.1.one_le_apply ((Measure.mem_positiveSingletons_iff _ _).mp hq)
  have hle : (1 : ℝ≥0∞) ≤ Φ_L ω (Z ×ˢ univ) :=
    h1q.trans (measure_mono (singleton_subset_iff.mpr hqZ))
  rw [hωZ] at hle
  exact absurd hle (by norm_num)

private theorem lintegral_plcp_one_sub_exp_exact {mu t θ lam : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) :
    (∫⁻ q : ℝ × ℝ,
        1 - (ENNReal.expNeg (ENNReal.ofReal (mu * exactSpatialVoidLength t θ q.1 q.2)) : ℝ≥0∞)
          ∂def1PlpIntensity lam) =
      ENNReal.ofReal (spatialIntersectionExponent lam mu t θ) := by
  let S : Set (ℝ × ℝ) := Ico 0 π ×ˢ univ
  have hS_meas : MeasurableSet S := measurableSet_Ico.prod MeasurableSet.univ
  have hres : ((volume : Measure ℝ).restrict (Ico 0 π)).prod (volume : Measure ℝ) =
      ((volume : Measure ℝ).prod volume).restrict S := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [def1PlpIntensity_def, lintegral_smul_measure, hres, ← Measure.volume_eq_prod]
  let φ : ℝ × ℝ → ℝ := fun q ↦ 1 - exp (-mu * exactSpatialVoidLength t θ q.1 q.2)
  have hφ_eq :
      EqOn (fun q ↦ 1 - (ENNReal.expNeg
          (ENNReal.ofReal (mu * exactSpatialVoidLength t θ q.1 q.2)) : ℝ≥0∞))
        (fun q ↦ ENNReal.ofReal (φ q)) S := by
    intro q _
    have hnn : 0 ≤ mu * exactSpatialVoidLength t θ q.1 q.2 :=
      mul_nonneg hmu (exactSpatialVoidLength_nonneg t θ q.1 q.2)
    have hcoe : ENNReal.ofReal (mu * exactSpatialVoidLength t θ q.1 q.2) =
        (((mu * exactSpatialVoidLength t θ q.1 q.2).toNNReal : ℝ≥0) : ℝ≥0∞) := rfl
    dsimp only
    rw [hcoe, ENNReal.expNeg_coe, Real.coe_toNNReal _ hnn,
      show -(mu * exactSpatialVoidLength t θ q.1 q.2) =
          -mu * exactSpatialVoidLength t θ q.1 q.2 by ring]
    have h1_sub : (1 : ℝ≥0∞) - ENNReal.ofReal (exp (-mu * exactSpatialVoidLength t θ q.1 q.2)) =
        ENNReal.ofReal (1 - exp (-mu * exactSpatialVoidLength t θ q.1 q.2)) := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (exp_pos _).le]
    simpa [φ, ENNReal.ofReal] using h1_sub
  rw [setLIntegral_congr_fun hS_meas hφ_eq]
  have hφ_int : IntegrableOn φ S volume :=
    integrableOn_one_sub_exp_exactSpatialVoidLength mu t θ hmu
  have hφ_nn : ∀ᵐ q ∂volume.restrict S, 0 ≤ φ q := by
    refine ae_of_all _ fun q ↦ ?_
    have h1 : exp (-mu * exactSpatialVoidLength t θ q.1 q.2) ≤ 1 :=
      exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hmu)
          (exactSpatialVoidLength_nonneg t θ q.1 q.2))
    dsimp [φ]; linarith
  rw [← ofReal_integral_eq_lintegral_ofReal hφ_int hφ_nn, smul_eq_mul,
    ← ENNReal.ofReal_mul hlam, spatialIntersectionExponent_def]

/-- **Theorem 4.2 (Conditional Survival Probability Given $\Theta = \theta$)**
(`arXiv:2411.16441v3`, Section 4.2, proof of Theorem 4.2):
On any spatial fixed-angle typical-intersection PLCP
`IsTypicalIntersectionPLCP P lam mu θ Φ_L Φ_branches Φ_x Φ_y` with $\mu \ge 0$ and $t \ge 0$,
$\mathbb{P}(D_{\mathrm{I}} > t \mid \Theta = \theta) = \exp(-4\mu t - \lambda H(t, \theta))$. -/
theorem theorem4_2_conditional_survival {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {lam mu θ t : ℝ}
    {Φ_L : Ω → Measure (ℝ × ℝ)} {Φ_branches : Ω → Measure (EuclideanSpace ℝ (Fin 2))}
    {Φ_x Φ_y : Ω → Measure ℝ}
    (h : IsTypicalIntersectionPLCP P lam mu θ Φ_L Φ_branches Φ_x Φ_y)
    (hmu : 0 ≤ mu) (ht : 0 ≤ t) :
    P.real ({ω | Φ_x ω (Icc (-t) t) = 0} ∩ {ω | Φ_y ω (Icc (-t) t) = 0} ∩
        {ω | Φ_branches ω (intersectionBranchReachableSet t θ (Φ_L ω)) = 0}) =
      exp (-4 * mu * t - lam * intersectionH mu t θ) := by
  have := h.isProbabilityMeasure
  let B := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) t
  have hB : MeasurableSet B := measurableSet_closedBall
  obtain ⟨E, hE, hEB, hfin_B, hfin_box, hae_set⟩ :=
    exists_intersectionBranchWitness h.isPlanarPoissonLineProcess mu t θ
  obtain ⟨A_void, _, hae_A, hA_real⟩ :=
    indepFun_void_xy_branches h ht hE hEB hfin_B
  have hae_inter :
      ({ω | Φ_x ω (Icc (-t) t) = 0} ∩ {ω | Φ_y ω (Icc (-t) t) = 0} ∩
          {ω | Φ_branches ω (intersectionBranchReachableSet t θ (Φ_L ω)) = 0} : Set Ω) =ᵐ[P]
        ({ω | Φ_x ω (Icc (-t) t) = 0} ∩ {ω | Φ_y ω (Icc (-t) t) = 0} ∩
          {ω | Φ_branches ω {z | (Φ_L ω, z) ∈ E} = 0}) := by
    filter_upwards [hae_set] with ω hω
    change ((Φ_x ω (Icc (-t) t) = 0 ∧ Φ_y ω (Icc (-t) t) = 0) ∧
        Φ_branches ω (intersectionBranchReachableSet t θ (Φ_L ω)) = 0) ↔
      ((Φ_x ω (Icc (-t) t) = 0 ∧ Φ_y ω (Icc (-t) t) = 0) ∧
        Φ_branches ω {z | (Φ_L ω, z) ∈ E} = 0)
    rw [hω]
  rw [measureReal_congr hae_inter, measureReal_congr hae_A, hA_real]
  have hvoid_E :
      P {ω | Φ_branches ω {z | (Φ_L ω, z) ∈ E} = 0} =
        ∫⁻ ω, (ENNReal.expNeg (plcpDirectedMeasure mu (Φ_L ω) {z | (Φ_L ω, z) ∈ E}) : ℝ≥0∞)
          ∂P :=
    h.isDirectedPoisson.voidProb_randomSet_eq hB hfin_B hE hEB
  let g : ℝ × ℝ → ℝ≥0∞ := fun q ↦ ENNReal.ofReal (mu * exactSpatialVoidLength t θ q.1 q.2)
  have hg_meas : Measurable g :=
    ENNReal.measurable_ofReal.comp ((measurable_exactSpatialVoidLength t θ).const_mul mu)
  have hae_plcp : ∀ᵐ ω ∂P,
      plcpDirectedMeasure mu (Φ_L ω) {z | (Φ_L ω, z) ∈ E} = ∫⁻ q : ℝ × ℝ, g q ∂Φ_L ω := by
    filter_upwards [hae_set, hfin_box, h.isPlanarPoissonLineProcess.ae_isSimple_full,
      ae_cos_sub_ne_zero h.isPlanarPoissonLineProcess θ] with ω hω_set hω_box hsimp hcos2
    rcases hsimp with ⟨hint, _, hle1, hsupp, hpi2, _⟩
    have hmeas_E : MeasurableSet {z | (Φ_L ω, z) ∈ E} := measurable_prodMk_left hE
    rw [plcpDirectedMeasure_apply mu (Φ_L ω) hmeas_E,
      lintegral_eq_tsum_of_isSimple hint hle1 (Geometry.measurable_planarChordLengthENN hmeas_E),
      lintegral_eq_tsum_of_isSimple hint hle1 hg_meas,
      ← ENNReal.tsum_mul_left]
    simp_rw [← hω_set]
    refine tsum_congr fun q ↦ ?_
    have h1q : 1 ≤ Φ_L ω {(q : ℝ × ℝ)} :=
      hint.one_le_apply ((Measure.mem_positiveSingletons_iff _ _).mp q.2)
    have hq_ang : (q : ℝ × ℝ).1 ∈ Ico 0 π := by
      by_contra hnot
      have hsub : ({(q : ℝ × ℝ)} : Set (ℝ × ℝ)) ⊆ (Ico 0 π)ᶜ ×ˢ univ :=
        singleton_subset_iff.mpr ⟨hnot, mem_univ _⟩
      exact absurd (h1q.trans ((measure_mono hsub).trans hsupp.le)) (by norm_num)
    have hq_ne : (q : ℝ × ℝ).1 ≠ π / 2 := by
      intro heq
      have hsub : ({(q : ℝ × ℝ)} : Set (ℝ × ℝ)) ⊆ {π / 2} ×ˢ univ :=
        singleton_subset_iff.mpr ⟨heq, mem_univ _⟩
      exact absurd (h1q.trans ((measure_mono hsub).trans hpi2.le)) (by norm_num)
    have hq_cos1 : cos (q : ℝ × ℝ).1 ≠ 0 := by
      intro hc
      rcases cos_eq_zero_iff.mp hc with ⟨k, hk⟩
      have hk0 : k = 0 := by
        have : (-1 : ℤ) < k := by exact_mod_cast (by nlinarith [hq_ang.1, pi_pos] : (-1 : ℝ) < k)
        have : k < (1 : ℤ) := by exact_mod_cast (by nlinarith [hq_ang.2, pi_pos] : (k : ℝ) < 1)
        omega
      rw [hk0, Int.cast_zero] at hk
      exact hq_ne (by linarith)
    have hq_cos2 : cos ((q : ℝ × ℝ).1 - θ) ≠ 0 := hcos2 q q.2
    rw [planarChordLengthENN_intersectionBranchReachableSet ht hint hsupp hω_box q.2
        hq_ang hq_cos1 hq_cos2]
    dsimp only [g]
    rw [← ENNReal.ofReal_mul hmu]
  have hlap := h.isPlanarPoissonLineProcess.isPoissonRandomMeasure.laplaceFunctional_eq_expNeg
    hg_meas
  rw [Measure.laplaceFunctional_def] at hlap
  have hcongr_int :
      (∫⁻ ω, (ENNReal.expNeg (plcpDirectedMeasure mu (Φ_L ω) {z | (Φ_L ω, z) ∈ E}) : ℝ≥0∞)
          ∂P) =
        (ENNReal.expNeg
          (∫⁻ q : ℝ × ℝ, 1 - (ENNReal.expNeg (g q) : ℝ≥0∞) ∂def1PlpIntensity lam) : ℝ≥0∞) := by
    calc
      (∫⁻ ω, (ENNReal.expNeg (plcpDirectedMeasure mu (Φ_L ω) {z | (Φ_L ω, z) ∈ E}) : ℝ≥0∞)
            ∂P) =
          ∫⁻ ω, (ENNReal.expNeg (∫⁻ q : ℝ × ℝ, g q ∂Φ_L ω) : ℝ≥0∞) ∂P := by
        refine lintegral_congr_ae (hae_plcp.mono fun ω hω ↦ ?_)
        dsimp only
        rw [hω]
      _ = _ := hlap
  have hexp_eval :
      P.real {ω | Φ_branches ω {z | (Φ_L ω, z) ∈ E} = 0} =
        exp (-spatialIntersectionExponent lam mu t θ) := by
    rw [Measure.real, hvoid_E, hcongr_int,
      lintegral_plcp_one_sub_exp_exact h.lam_nonneg hmu]
    set X : ℝ := spatialIntersectionExponent lam mu t θ
    have hX_nn : 0 ≤ X := spatialIntersectionExponent_nonneg h.lam_nonneg hmu
    have hofReal : ENNReal.ofReal X = ((X.toNNReal : ℝ≥0) : ℝ≥0∞) := rfl
    rw [hofReal, ENNReal.expNeg_coe, ENNReal.coe_toReal, Real.coe_toNNReal _ (exp_pos _).le,
      Real.coe_toNNReal _ hX_nn]
  rw [hexp_eval, spatialIntersectionExponent_eq_mul_intersectionH lam hmu ht θ, ← Real.exp_add,
    sub_eq_add_neg]

/-- Conditional survival probability at $\mu = 0$: almost surely void (`P.real = 1`). -/
theorem theorem4_2_conditional_survival_mu_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {lam θ t : ℝ}
    {Φ_L : Ω → Measure (ℝ × ℝ)} {Φ_branches : Ω → Measure (EuclideanSpace ℝ (Fin 2))}
    {Φ_x Φ_y : Ω → Measure ℝ}
    (h : IsTypicalIntersectionPLCP P lam 0 θ Φ_L Φ_branches Φ_x Φ_y) (ht : 0 ≤ t) :
    P.real ({ω | Φ_x ω (Icc (-t) t) = 0} ∩ {ω | Φ_y ω (Icc (-t) t) = 0} ∩
        {ω | Φ_branches ω (intersectionBranchReachableSet t θ (Φ_L ω)) = 0}) = 1 := by
  rw [theorem4_2_conditional_survival h le_rfl ht, intersectionH_mu_zero]
  simp

/-- **Theorem 4.2 (Conditional CDF Given $\Theta = \theta$)** (`arXiv:2411.16441v3`, Section 4.2):
$\mathbb{P}(D_{\mathrm{I}} \le t \mid \Theta = \theta) =
  1 - \exp(-4\mu t - \lambda H(t, \theta))$. -/
theorem theorem4_2_conditional_CDF {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {lam mu θ t : ℝ}
    {Φ_L : Ω → Measure (ℝ × ℝ)} {Φ_branches : Ω → Measure (EuclideanSpace ℝ (Fin 2))}
    {Φ_x Φ_y : Ω → Measure ℝ}
    (h : IsTypicalIntersectionPLCP P lam mu θ Φ_L Φ_branches Φ_x Φ_y)
    (hmu : 0 ≤ mu) (ht : 0 ≤ t) :
    P.real {ω | Φ_x ω (Icc (-t) t) ≠ 0 ∨ Φ_y ω (Icc (-t) t) ≠ 0 ∨
        Φ_branches ω (intersectionBranchReachableSet t θ (Φ_L ω)) ≠ 0} =
      1 - exp (-4 * mu * t - lam * intersectionH mu t θ) := by
  have := h.isProbabilityMeasure
  obtain ⟨E, hE, hEB, hfin_B, _, hae_set⟩ :=
    exists_intersectionBranchWitness h.isPlanarPoissonLineProcess mu t θ
  obtain ⟨A_void, hA_meas, hae_A, _⟩ :=
    indepFun_void_xy_branches h ht hE hEB hfin_B
  have hae_void :
      ({ω | Φ_x ω (Icc (-t) t) = 0} ∩ {ω | Φ_y ω (Icc (-t) t) = 0} ∩
          {ω | Φ_branches ω (intersectionBranchReachableSet t θ (Φ_L ω)) = 0} : Set Ω) =ᵐ[P]
        A_void := by
    refine EventuallyEqSet.trans ?_ hae_A
    filter_upwards [hae_set] with ω hω
    change ((Φ_x ω (Icc (-t) t) = 0 ∧ Φ_y ω (Icc (-t) t) = 0) ∧
        Φ_branches ω (intersectionBranchReachableSet t θ (Φ_L ω)) = 0) ↔
      ((Φ_x ω (Icc (-t) t) = 0 ∧ Φ_y ω (Icc (-t) t) = 0) ∧
        Φ_branches ω {z | (Φ_L ω, z) ∈ E} = 0)
    rw [hω]
  have hae_compl :
      ({ω | Φ_x ω (Icc (-t) t) ≠ 0 ∨ Φ_y ω (Icc (-t) t) ≠ 0 ∨
          Φ_branches ω (intersectionBranchReachableSet t θ (Φ_L ω)) ≠ 0} : Set Ω) =ᵐ[P]
        A_voidᶜ := by
    filter_upwards [hae_void] with ω hω
    change (Φ_x ω (Icc (-t) t) ≠ 0 ∨ Φ_y ω (Icc (-t) t) ≠ 0 ∨
        Φ_branches ω (intersectionBranchReachableSet t θ (Φ_L ω)) ≠ 0) ↔ ω ∉ A_void
    have hnot : (¬ ((Φ_x ω (Icc (-t) t) = 0 ∧ Φ_y ω (Icc (-t) t) = 0) ∧
        Φ_branches ω (intersectionBranchReachableSet t θ (Φ_L ω)) = 0)) ↔ (ω ∉ A_void) :=
      not_congr hω
    rw [not_and_or, not_and_or, or_assoc] at hnot
    exact hnot
  rw [measureReal_congr hae_compl, measureReal_compl hA_meas,
    show P.real univ = 1 by simp [Measure.real], ← measureReal_congr hae_void,
    theorem4_2_conditional_survival h hmu ht]

/-- **Theorem 4.2 (`thm:intersection-law`, Survival Function `eq:SI`)** (`arXiv:2411.16441v3`,
Section 4.2): On any genuine spatial random-angle typical-intersection PLCP
`IsRandomAngleTypicalIntersectionPLCP P lam mu Θ Φ_L Φ_branches Φ_x Φ_y` with $\mu \ge 0$ and
$t \ge 0$, the exact one-turn survival probability equals
$S_{\mathrm{I}}(t) = \frac{1}{2} \int_0^\pi \exp(-4\mu t - \lambda H(t, \theta))
\sin\theta\,\mathrm{d}\theta$. -/
theorem theorem4_2_typicalIntersection_survival {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {lam mu t : ℝ} {Θ : Ω → ℝ}
    {Φ_L : Ω → Measure (ℝ × ℝ)} {Φ_branches : Ω → Measure (EuclideanSpace ℝ (Fin 2))}
    {Φ_x Φ_y : Ω → Measure ℝ}
    (h : IsRandomAngleTypicalIntersectionPLCP P lam mu Θ Φ_L Φ_branches Φ_x Φ_y)
    (hmu : 0 ≤ mu) (ht : 0 ≤ t) :
    P.real ({ω | Φ_x ω (Icc (-t) t) = 0} ∩ {ω | Φ_y ω (Icc (-t) t) = 0} ∩
        {ω | Φ_branches ω (intersectionBranchReachableSet t (Θ ω) (Φ_L ω)) = 0}) =
      typicalIntersectionSurvival lam mu t := by
  have := h.isProbabilityMeasure
  have := isProbabilityMeasure_intersectionAngleMeasure
  obtain ⟨S_joint, hS_meas, hae_rand, hae_fixed⟩ := exists_jointVoidMeasurableSet (t := t) h
  let ψ : Ω → Measure ℝ × Measure ℝ × Measure (ℝ × ℝ) × Measure (EuclideanSpace ℝ (Fin 2)) :=
    fun ω ↦ (Φ_x ω, Φ_y ω, Φ_L ω, Φ_branches ω)
  have hψ_meas : Measurable ψ :=
    h.isLinePointProcess_x.measurable.prodMk
      (h.isLinePointProcess_y.measurable.prodMk
        (h.isPlanarPoissonLineProcess.measurable.prodMk h.isDirectedPoisson.measurable_left))
  have hQ_prob : IsProbabilityMeasure (P.map ψ) :=
    (Measure.isProbabilityMeasure_map_iff hψ_meas.aemeasurable).mpr inferInstance
  have hprod_law : P.map (fun ω ↦ (Θ ω, ψ ω)) = intersectionAngleMeasure.prod (P.map ψ) := by
    have hind := (indepFun_iff_map_prod_eq_prod_map_map h.hasLaw_angle.aemeasurable
      hψ_meas.aemeasurable).mp h.indepFun_angle
    rw [hind, h.hasLaw_angle.map_eq]
  have hpair_aem : AEMeasurable (fun ω ↦ (Θ ω, ψ ω)) P :=
    h.hasLaw_angle.aemeasurable.prodMk hψ_meas.aemeasurable
  have hP_eval :
      P ((fun ω ↦ (Θ ω, ψ ω)) ⁻¹' S_joint) =
        ∫⁻ θ, ENNReal.ofReal (exp (-4 * mu * t - lam * intersectionH mu t θ))
          ∂intersectionAngleMeasure := by
    rw [← Measure.map_apply_of_aemeasurable hpair_aem hS_meas, hprod_law,
      Measure.prod_apply hS_meas]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_mem_Ioo_intersectionAngleMeasure] with θ hθ
    rw [Measure.map_apply hψ_meas (measurable_prodMk_left hS_meas),
      ← MeasureTheory.ofReal_measureReal, ← measureReal_congr (hae_fixed θ),
      theorem4_2_conditional_survival (h.toFixedAngle hθ) hmu ht]
  have hf_int : Integrable (fun θ ↦ exp (-4 * mu * t - lam * intersectionH mu t θ))
      intersectionAngleMeasure := by
    have hm : Measurable fun θ ↦ exp (-4 * mu * t - lam * intersectionH mu t θ) :=
      (measurable_const.sub ((measurable_intersectionH hmu ht).const_mul lam)).exp
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun θ ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_le_one_iff]
    have hH := intersectionH_nonneg hmu ht θ
    have hlam := h.lam_nonneg
    nlinarith
  have hf_nn : ∀ᵐ θ ∂intersectionAngleMeasure,
      0 ≤ exp (-4 * mu * t - lam * intersectionH mu t θ) :=
    ae_of_all _ fun _ ↦ (exp_pos _).le
  rw [measureReal_congr hae_rand, Measure.real, hP_eval,
    ← ofReal_integral_eq_lintegral_ofReal hf_int hf_nn,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ (exp_pos _).le),
    integral_intersectionAngleMeasure, typicalIntersectionSurvival_def,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  ring

/-- Random-angle survival probability at $\mu = 0$: almost surely void (`P.real = 1`). -/
theorem theorem4_2_typicalIntersection_survival_mu_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {lam t : ℝ} {Θ : Ω → ℝ}
    {Φ_L : Ω → Measure (ℝ × ℝ)} {Φ_branches : Ω → Measure (EuclideanSpace ℝ (Fin 2))}
    {Φ_x Φ_y : Ω → Measure ℝ}
    (h : IsRandomAngleTypicalIntersectionPLCP P lam 0 Θ Φ_L Φ_branches Φ_x Φ_y) (ht : 0 ≤ t) :
    P.real ({ω | Φ_x ω (Icc (-t) t) = 0} ∩ {ω | Φ_y ω (Icc (-t) t) = 0} ∩
        {ω | Φ_branches ω (intersectionBranchReachableSet t (Θ ω) (Φ_L ω)) = 0}) = 1 := by
  rw [theorem4_2_typicalIntersection_survival h le_rfl ht, typicalIntersectionSurvival_mu_zero]

/-- **Theorem 4.2 (`thm:intersection-law`, Distribution Function `eq:FI`)** (`arXiv:2411.16441v3`,
Section 4.2): On any genuine spatial random-angle typical-intersection PLCP
`IsRandomAngleTypicalIntersectionPLCP P lam mu Θ Φ_L Φ_branches Φ_x Φ_y` with $\mu \ge 0$ and
$t \ge 0$, the exact one-turn nearest-neighbor CDF equals
$F_{\mathrm{I}}(t) = 1 - S_{\mathrm{I}}(t)$. -/
theorem theorem4_2_typicalIntersection_CDF {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {lam mu t : ℝ} {Θ : Ω → ℝ}
    {Φ_L : Ω → Measure (ℝ × ℝ)} {Φ_branches : Ω → Measure (EuclideanSpace ℝ (Fin 2))}
    {Φ_x Φ_y : Ω → Measure ℝ}
    (h : IsRandomAngleTypicalIntersectionPLCP P lam mu Θ Φ_L Φ_branches Φ_x Φ_y)
    (hmu : 0 ≤ mu) (ht : 0 ≤ t) :
    P.real {ω | Φ_x ω (Icc (-t) t) ≠ 0 ∨ Φ_y ω (Icc (-t) t) ≠ 0 ∨
        Φ_branches ω (intersectionBranchReachableSet t (Θ ω) (Φ_L ω)) ≠ 0} =
      typicalIntersectionCDF lam mu t := by
  have := h.isProbabilityMeasure
  obtain ⟨S_joint, hS_meas, hae_rand, _⟩ := exists_jointVoidMeasurableSet (t := t) h
  let ψ : Ω → Measure ℝ × Measure ℝ × Measure (ℝ × ℝ) × Measure (EuclideanSpace ℝ (Fin 2)) :=
    fun ω ↦ (Φ_x ω, Φ_y ω, Φ_L ω, Φ_branches ω)
  have hψ_meas : Measurable ψ :=
    h.isLinePointProcess_x.measurable.prodMk
      (h.isLinePointProcess_y.measurable.prodMk
        (h.isPlanarPoissonLineProcess.measurable.prodMk h.isDirectedPoisson.measurable_left))
  have hpair_aem : AEMeasurable (fun ω ↦ (Θ ω, ψ ω)) P :=
    h.hasLaw_angle.aemeasurable.prodMk hψ_meas.aemeasurable
  have hmap_prob : IsProbabilityMeasure (P.map (fun ω ↦ (Θ ω, ψ ω))) :=
    (Measure.isProbabilityMeasure_map_iff hpair_aem).mpr inferInstance
  have hae_compl :
      ({ω | Φ_x ω (Icc (-t) t) ≠ 0 ∨ Φ_y ω (Icc (-t) t) ≠ 0 ∨
          Φ_branches ω (intersectionBranchReachableSet t (Θ ω) (Φ_L ω)) ≠ 0} : Set Ω) =ᵐ[P]
        (fun ω ↦ (Θ ω, ψ ω)) ⁻¹' S_jointᶜ := by
    filter_upwards [hae_rand] with ω hω
    change (Φ_x ω (Icc (-t) t) ≠ 0 ∨ Φ_y ω (Icc (-t) t) ≠ 0 ∨
        Φ_branches ω (intersectionBranchReachableSet t (Θ ω) (Φ_L ω)) ≠ 0) ↔
      (Θ ω, ψ ω) ∉ S_joint
    have hnot : (¬ ((Φ_x ω (Icc (-t) t) = 0 ∧ Φ_y ω (Icc (-t) t) = 0) ∧
        Φ_branches ω (intersectionBranchReachableSet t (Θ ω) (Φ_L ω)) = 0)) ↔
      ((Θ ω, ψ ω) ∉ S_joint) := not_congr hω
    rw [not_and_or, not_and_or, or_assoc] at hnot
    exact hnot
  have hcompl_real :
      P.real ((fun ω ↦ (Θ ω, ψ ω)) ⁻¹' S_jointᶜ) =
        1 - P.real ((fun ω ↦ (Θ ω, ψ ω)) ⁻¹' S_joint) := by
    rw [Measure.real, Measure.real,
      ← Measure.map_apply_of_aemeasurable hpair_aem hS_meas.compl,
      ← Measure.map_apply_of_aemeasurable hpair_aem hS_meas,
      ← Measure.real_def, ← Measure.real_def, measureReal_compl hS_meas,
      show (P.map (fun ω ↦ (Θ ω, ψ ω))).real univ = 1 by simp [Measure.real]]
  rw [measureReal_congr hae_compl, hcompl_real, ← measureReal_congr hae_rand,
    theorem4_2_typicalIntersection_survival h hmu ht, typicalIntersectionCDF_def]

/-! ## Proposition 4.3: Sharp Analytical and Spatial Contact-Distribution Bounds -/

/-- **Proposition 4.3 (`prop:intersection-bounds`, eq. `eq:intersection-bounds`)**
(`arXiv:2411.16441v3`, Section 4.3): For all $\lambda \ge 0$, $\mu \ge 0$, and $t \ge 0$,
$1 - e^{-4\mu t} \le F_{\mathrm{I}}(t) \le 1 - e^{-4\mu t} \frac{1}{2} \int_0^\pi
e^{-\lambda M(t, \theta)} \sin\theta\,\mathrm{d}\theta$. -/
theorem proposition4_3_intersection_bounds {lam mu t : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (ht : 0 ≤ t) :
    1 - exp (-4 * mu * t) ≤ typicalIntersectionCDF lam mu t ∧
      typicalIntersectionCDF lam mu t ≤
        1 - exp (-4 * mu * t) *
          ((1 / 2) * ∫ θ in (0 : ℝ)..π,
            exp (-lam * intersectionExclusionMeasure t θ) * sin θ) := by
  have hint_S := intervalIntegrable_typicalIntersectionSurvival_integrand hlam hmu ht
  have hint_sin : IntervalIntegrable (fun θ : ℝ ↦ exp (-4 * mu * t) * sin θ) volume 0 π :=
    (continuous_const.mul continuous_sin).intervalIntegrable _ _
  have hint_M : IntervalIntegrable
      (fun θ : ℝ ↦ exp (-4 * mu * t) * (exp (-lam * intersectionExclusionMeasure t θ) * sin θ))
      volume 0 π := by
    have hcont : Continuous fun θ : ℝ ↦
        exp (-4 * mu * t) * (exp (-lam * intersectionExclusionMeasure t θ) * sin θ) := by
      simp_rw [intersectionExclusionMeasure_def]
      exact continuous_const.mul
        ((Real.continuous_exp.comp (continuous_const.mul (continuous_const.mul
          ((continuous_sin.comp (continuous_id.div_const 2)).add
            (continuous_cos.comp (continuous_id.div_const 2)))))).mul continuous_sin)
    exact hcont.intervalIntegrable _ _
  constructor
  · have hS_le : typicalIntersectionSurvival lam mu t ≤ exp (-4 * mu * t) := by
      rw [typicalIntersectionSurvival_def]
      have hmono :
          (∫ θ in (0 : ℝ)..π, exp (-4 * mu * t - lam * intersectionH mu t θ) * sin θ) ≤
            ∫ θ in (0 : ℝ)..π, exp (-4 * mu * t) * sin θ := by
        refine intervalIntegral.integral_mono_on pi_pos.le hint_S hint_sin fun θ hθ ↦ ?_
        have hH := intersectionH_nonneg hmu ht θ
        have hexp : exp (-4 * mu * t - lam * intersectionH mu t θ) ≤ exp (-4 * mu * t) :=
          exp_le_exp.mpr (by nlinarith)
        exact mul_le_mul_of_nonneg_right hexp (sin_nonneg_of_mem_Icc hθ)
      rw [intervalIntegral.integral_const_mul, integral_sin_zero_pi] at hmono
      linarith
    rw [typicalIntersectionCDF_def]
    linarith
  · have hS_ge :
        exp (-4 * mu * t) *
          ((1 / 2) * ∫ θ in (0 : ℝ)..π,
            exp (-lam * intersectionExclusionMeasure t θ) * sin θ) ≤
          typicalIntersectionSurvival lam mu t := by
      rw [typicalIntersectionSurvival_def]
      have hmono :
          (∫ θ in (0 : ℝ)..π,
            exp (-4 * mu * t) * (exp (-lam * intersectionExclusionMeasure t θ) * sin θ)) ≤
            ∫ θ in (0 : ℝ)..π, exp (-4 * mu * t - lam * intersectionH mu t θ) * sin θ := by
        refine intervalIntegral.integral_mono_on pi_pos.le hint_M hint_S fun θ hθ ↦ ?_
        have hHM := intersectionH_le_exclusionMeasure hmu ht hθ
        have heq : exp (-4 * mu * t) * (exp (-lam * intersectionExclusionMeasure t θ) * sin θ) =
            exp (-4 * mu * t - lam * intersectionExclusionMeasure t θ) * sin θ := by
          rw [← mul_assoc, ← Real.exp_add]
          congr 2
          ring
        rw [heq]
        have hexp : exp (-4 * mu * t - lam * intersectionExclusionMeasure t θ) ≤
            exp (-4 * mu * t - lam * intersectionH mu t θ) :=
          exp_le_exp.mpr (by nlinarith)
        exact mul_le_mul_of_nonneg_right hexp (sin_nonneg_of_mem_Icc hθ)
      rw [intervalIntegral.integral_const_mul] at hmono
      linarith
    rw [typicalIntersectionCDF_def]
    linarith

/-- **Proposition 4.3 (`prop:intersection-bounds`, Simple Exponential Upper Bound
`eq:simple-upper-bound`)** (`arXiv:2411.16441v3`, Section 4.3): For all $\lambda \ge 0$,
$\mu \ge 0$, and $t \ge 0$,
$F_{\mathrm{I}}(t) \le 1 - \exp(-(4\mu + 4\sqrt{2}\lambda)t)$. -/
theorem proposition4_3_simple_upper_bound {lam mu t : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (ht : 0 ≤ t) :
    typicalIntersectionCDF lam mu t ≤ 1 - exp (-(4 * mu + 4 * √2 * lam) * t) := by
  have hbd := (proposition4_3_intersection_bounds hlam hmu ht).2
  have hint_const : IntervalIntegrable
      (fun θ : ℝ ↦ exp (-lam * (4 * √2 * t)) * sin θ) volume 0 π :=
    (continuous_const.mul continuous_sin).intervalIntegrable _ _
  have hint_M : IntervalIntegrable
      (fun θ : ℝ ↦ exp (-lam * intersectionExclusionMeasure t θ) * sin θ) volume 0 π := by
    have hcont : Continuous fun θ : ℝ ↦ exp (-lam * intersectionExclusionMeasure t θ) * sin θ := by
      simp_rw [intersectionExclusionMeasure_def]
      exact (Real.continuous_exp.comp (continuous_const.mul (continuous_const.mul
        ((continuous_sin.comp (continuous_id.div_const 2)).add
          (continuous_cos.comp (continuous_id.div_const 2)))))).mul continuous_sin
    exact hcont.intervalIntegrable _ _
  have hmono :
      (∫ θ in (0 : ℝ)..π, exp (-lam * (4 * √2 * t)) * sin θ) ≤
        ∫ θ in (0 : ℝ)..π, exp (-lam * intersectionExclusionMeasure t θ) * sin θ := by
    refine intervalIntegral.integral_mono_on pi_pos.le hint_const hint_M fun θ hθ ↦ ?_
    have hM := intersectionExclusionMeasure_le ht θ
    have hexp : exp (-lam * (4 * √2 * t)) ≤ exp (-lam * intersectionExclusionMeasure t θ) :=
      exp_le_exp.mpr (by nlinarith)
    exact mul_le_mul_of_nonneg_right hexp (sin_nonneg_of_mem_Icc hθ)
  rw [intervalIntegral.integral_const_mul, integral_sin_zero_pi] at hmono
  have hfac :
      exp (-(4 * mu + 4 * √2 * lam) * t) ≤
        exp (-4 * mu * t) *
          ((1 / 2) * ∫ θ in (0 : ℝ)..π,
            exp (-lam * intersectionExclusionMeasure t θ) * sin θ) := by
    have heq : exp (-(4 * mu + 4 * √2 * lam) * t) =
        exp (-4 * mu * t) * exp (-lam * (4 * √2 * t)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [heq]
    refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
    linarith
  linarith

/-- Spatial Corollary of Proposition 4.3 (`eq:intersection-bounds`) directly on
`IsRandomAngleTypicalIntersectionPLCP`. -/
theorem proposition4_3_spatial_intersection_bounds {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {lam mu t : ℝ} {Θ : Ω → ℝ}
    {Φ_L : Ω → Measure (ℝ × ℝ)} {Φ_branches : Ω → Measure (EuclideanSpace ℝ (Fin 2))}
    {Φ_x Φ_y : Ω → Measure ℝ}
    (h : IsRandomAngleTypicalIntersectionPLCP P lam mu Θ Φ_L Φ_branches Φ_x Φ_y)
    (hmu : 0 ≤ mu) (ht : 0 ≤ t) :
    1 - exp (-4 * mu * t) ≤
      P.real {ω | Φ_x ω (Icc (-t) t) ≠ 0 ∨ Φ_y ω (Icc (-t) t) ≠ 0 ∨
        Φ_branches ω (intersectionBranchReachableSet t (Θ ω) (Φ_L ω)) ≠ 0} ∧
      P.real {ω | Φ_x ω (Icc (-t) t) ≠ 0 ∨ Φ_y ω (Icc (-t) t) ≠ 0 ∨
        Φ_branches ω (intersectionBranchReachableSet t (Θ ω) (Φ_L ω)) ≠ 0} ≤
        1 - exp (-4 * mu * t) *
          ((1 / 2) * ∫ θ in (0 : ℝ)..π,
            exp (-lam * intersectionExclusionMeasure t θ) * sin θ) := by
  rw [theorem4_2_typicalIntersection_CDF h hmu ht]
  exact proposition4_3_intersection_bounds h.lam_nonneg hmu ht

/-- Spatial Corollary of Proposition 4.3 (`eq:simple-upper-bound`) directly on
`IsRandomAngleTypicalIntersectionPLCP`. -/
theorem proposition4_3_spatial_simple_upper_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {lam mu t : ℝ} {Θ : Ω → ℝ}
    {Φ_L : Ω → Measure (ℝ × ℝ)} {Φ_branches : Ω → Measure (EuclideanSpace ℝ (Fin 2))}
    {Φ_x Φ_y : Ω → Measure ℝ}
    (h : IsRandomAngleTypicalIntersectionPLCP P lam mu Θ Φ_L Φ_branches Φ_x Φ_y)
    (hmu : 0 ≤ mu) (ht : 0 ≤ t) :
    P.real {ω | Φ_x ω (Icc (-t) t) ≠ 0 ∨ Φ_y ω (Icc (-t) t) ≠ 0 ∨
        Φ_branches ω (intersectionBranchReachableSet t (Θ ω) (Φ_L ω)) ≠ 0} ≤
      1 - exp (-(4 * mu + 4 * √2 * lam) * t) := by
  rw [theorem4_2_typicalIntersection_CDF h hmu ht]
  exact proposition4_3_simple_upper_bound h.lam_nonneg hmu ht

end Papers.arxiv_2411_16441
