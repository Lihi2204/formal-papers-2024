module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoang Phuc Hau Luu, Hanlin Yu, Bernardo
   Williams, Petrus Mikkola, Marcelo Hartmann, Kai Puolamäki, Arto Klami,
   "Non-geodesically-convex optimization in the Wasserstein space", arXiv:2406.00502v1,
   https://arxiv.org/abs/2406.00502. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_00502.Defs
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2406_00502.SemiFBEuler
import Papers.arxiv_2406_00502.SubdiffCalculus
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

/-!
# Counterexample to Weak-Subgradient Generalized-Geodesic Inequality

This module constructs an explicit 2D counterexample on $\mathcal{P}_{2,\mathrm{abs}}(\mathbb{R}^2)$
showing that the generalized-geodesic subgradient inequality (`generalizedGeodesic_subgradient_ineq`
in `Papers.«arxiv-2406.00502».SemiFBEuler`) fails when strong Fréchet subdifferentiability
$\xi \in \partial_S \mathcal{G}(\mu)$ is weakened to ordinary Fréchet subdifferentiability
$\xi \in \partial_F^- \mathcal{G}(\mu)$, even for the identically zero functional
$\mathcal{G} \equiv 0$.

## Main declarations

* `Papers.«arxiv-2406.00502».exists_counterexample_weak_generalizedGeodesic_subgradient_ineq`

## Source correspondence

* `arXiv:2406.00502v1` (`plain.tex`, Appendix A): `\label{lem:generalgeoineq}` (lines 782–788).
-/

public section

namespace Papers.arxiv_2406_00502

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology Gradient InnerProductSpace

/-! ### Section 1: 1D quartic and cubic bump integrals and product decomposition on ℝ² -/

private noncomputable def bumpQuartic (t : ℝ) : ℝ :=
  if |t| ≤ 1 then (1 - t ^ 2) ^ 2 else 0

private lemma bumpQuartic_nonneg (t : ℝ) : 0 ≤ bumpQuartic t := by
  unfold bumpQuartic
  split_ifs
  · exact sq_nonneg _
  · exact le_rfl

private lemma bumpQuartic_eq_zero_of_one_lt_abs {t : ℝ} (ht : 1 < |t|) : bumpQuartic t = 0 := by
  simp [bumpQuartic, not_le.2 ht]

private lemma continuous_bumpQuartic : Continuous bumpQuartic := by
  refine continuous_iff_continuousAt.2 fun t ↦ ?_
  rcases lt_trichotomy |t| 1 with hlt | heq | hgt
  · have hev : bumpQuartic =ᶠ[𝓝 t] fun s ↦ (1 - s ^ 2) ^ 2 := by
      filter_upwards [(continuous_abs.tendsto t).eventually (gt_mem_nhds hlt)] with s hs
      simp [bumpQuartic, hs.le]
    exact ContinuousAt.congr (by fun_prop) hev.symm
  · have hval : bumpQuartic t = 0 := by
      have ht2 : t ^ 2 = 1 := by rw [← sq_abs, heq, one_pow]
      simp [bumpQuartic, heq, ht2]
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hpoly : ContinuousAt (fun s : ℝ ↦ (1 - s ^ 2) ^ 2) t := by fun_prop
    have hp0 : (1 - t ^ 2) ^ 2 = 0 := by
      have ht2 : t ^ 2 = 1 := by rw [← sq_abs, heq, one_pow]
      rw [ht2]
      norm_num
    obtain ⟨δ, hδ, hb⟩ := Metric.continuousAt_iff.1 hpoly ε hε
    refine ⟨δ, hδ, fun s hs ↦ ?_⟩
    rw [hval, Real.dist_eq, sub_zero]
    unfold bumpQuartic
    split_ifs with h
    · simpa [hp0, Real.dist_eq] using hb hs
    · simpa using hε
  · have hev : bumpQuartic =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [(continuous_abs.tendsto t).eventually (lt_mem_nhds hgt)] with s hs
      simp [bumpQuartic, not_le.2 hs]
    exact ContinuousAt.congr continuousAt_const hev.symm

private lemma integral_poly_mul_bumpQuartic (p F : ℝ → ℝ)
    (hF : ∀ t ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt F (p t * (1 - t ^ 2) ^ 2) t)
    (hp : Continuous p) :
    ∫ t : ℝ, p t * bumpQuartic t = F 1 - F (-1) := by
  have hsupp : ∀ t : ℝ, t ∉ Icc (-1 : ℝ) 1 → p t * bumpQuartic t = 0 := fun t ht ↦ by
    have habs : ¬ |t| ≤ 1 := fun h ↦ ht (abs_le.1 h)
    simp [bumpQuartic, habs]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
  have hcongr : EqOn (fun t : ℝ ↦ p t * bumpQuartic t)
      (fun t : ℝ ↦ p t * (1 - t ^ 2) ^ 2) (Icc (-1) 1) :=
    fun t ht ↦ by simp [bumpQuartic, abs_le.2 ht]
  rw [setIntegral_congr_fun measurableSet_Icc hcongr,
    ← MeasureTheory.restrict_Ioc_eq_restrict_Icc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hcont : Continuous fun t : ℝ ↦ p t * (1 - t ^ 2) ^ 2 :=
    hp.mul ((continuous_const.sub (continuous_id.pow 2)).pow 2)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable (-1) 1)

private lemma integral_bumpQuartic : ∫ t : ℝ, bumpQuartic t = 16 / 15 := by
  have heq : (fun t : ℝ ↦ bumpQuartic t) = fun t ↦ (1 : ℝ) * bumpQuartic t := by
    ext t
    ring
  rw [heq, integral_poly_mul_bumpQuartic (fun _ ↦ 1)
    (fun s ↦ s - 2 / 3 * s ^ 3 + 1 / 5 * s ^ 5) ?_ continuous_const]
  · norm_num
  · intro t _
    have h1 := hasDerivAt_id t
    have h3 := (hasDerivAt_pow 3 t).const_mul (2 / 3 : ℝ)
    have h5 := (hasDerivAt_pow 5 t).const_mul (1 / 5 : ℝ)
    refine ((h1.sub h3).add h5).congr_deriv ?_
    ring

private lemma integral_one_sub_sq_mul_bumpQuartic :
    ∫ t : ℝ, (1 - t ^ 2) * bumpQuartic t = 32 / 35 := by
  rw [integral_poly_mul_bumpQuartic (fun t : ℝ ↦ 1 - t ^ 2)
    (fun s ↦ s - s ^ 3 + 3 / 5 * s ^ 5 - 1 / 7 * s ^ 7) ?_ (by fun_prop)]
  · norm_num
  · intro t _
    have h1 := hasDerivAt_id t
    have h3 := hasDerivAt_pow 3 t
    have h5 := (hasDerivAt_pow 5 t).const_mul (3 / 5 : ℝ)
    have h7 := (hasDerivAt_pow 7 t).const_mul (1 / 7 : ℝ)
    refine (((h1.sub h3).add h5).sub h7).congr_deriv ?_
    ring

private lemma integral_sq_mul_bumpQuartic :
    ∫ t : ℝ, t ^ 2 * bumpQuartic t = 16 / 105 := by
  rw [integral_poly_mul_bumpQuartic (fun t : ℝ ↦ t ^ 2)
    (fun s ↦ 1 / 3 * s ^ 3 - 2 / 5 * s ^ 5 + 1 / 7 * s ^ 7) ?_ (by fun_prop)]
  · norm_num
  · intro t _
    have h3 := (hasDerivAt_pow 3 t).const_mul (1 / 3 : ℝ)
    have h5 := (hasDerivAt_pow 5 t).const_mul (2 / 5 : ℝ)
    have h7 := (hasDerivAt_pow 7 t).const_mul (1 / 7 : ℝ)
    refine ((h3.sub h5).add h7).congr_deriv ?_
    ring

private lemma integral_odd_cube_mul_bumpQuartic :
    ∫ t : ℝ, t * (1 - t ^ 2) * bumpQuartic t = 0 := by
  rw [integral_poly_mul_bumpQuartic (fun t : ℝ ↦ t * (1 - t ^ 2))
    (fun s ↦ -(1 - s ^ 2) ^ 4 / 8) ?_ (by fun_prop)]
  · norm_num
  · intro t _
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2) (-(2 * t)) t := by
      have hp : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      exact ((hasDerivAt_const t (1 : ℝ)).sub hp).congr_deriv (by ring)
    have h4 := ((h1.pow 4).neg).div_const 8
    refine h4.congr_deriv ?_
    simp only [Nat.cast_ofNat]
    ring

private lemma integral_odd_mul_bumpQuartic :
    ∫ t : ℝ, t * bumpQuartic t = 0 := by
  rw [integral_poly_mul_bumpQuartic (fun t : ℝ ↦ t)
    (fun s ↦ -(1 - s ^ 2) ^ 3 / 6) ?_ continuous_id]
  · norm_num
  · intro t _
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2) (-(2 * t)) t := by
      have hp : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      exact ((hasDerivAt_const t (1 : ℝ)).sub hp).congr_deriv (by ring)
    have h3 := ((h1.pow 3).neg).div_const 6
    refine h3.congr_deriv ?_
    simp only [Nat.cast_ofNat]
    ring

private noncomputable def bumpCubic (t : ℝ) : ℝ :=
  if |t| ≤ 1 then (1 - t ^ 2) ^ 3 else 0

private lemma bumpCubic_eq_zero_of_one_le_abs {t : ℝ} (ht : 1 ≤ |t|) : bumpCubic t = 0 := by
  unfold bumpCubic
  split_ifs with h
  · have heq : |t| = 1 := le_antisymm h ht
    have ht2 : t ^ 2 = 1 := by rw [← sq_abs, heq, one_pow]
    simp [ht2]
  · rfl

private lemma hasDerivAt_bumpCubic (t : ℝ) :
    HasDerivAt bumpCubic (-6 * t * bumpQuartic t) t := by
  rcases lt_trichotomy |t| 1 with hlt | heq | hgt
  · have hev : bumpCubic =ᶠ[𝓝 t] fun s ↦ (1 - s ^ 2) ^ 3 := by
      filter_upwards [(continuous_abs.tendsto t).eventually (gt_mem_nhds hlt)] with s hs
      simp [bumpCubic, hs.le]
    have hq : -6 * t * bumpQuartic t = 3 * (1 - t ^ 2) ^ 2 * (-(2 * t)) := by
      simp [bumpQuartic, hlt.le]
      ring
    rw [hq]
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2) (-(2 * t)) t := by
      have hp : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      exact ((hasDerivAt_const t (1 : ℝ)).sub hp).congr_deriv (by ring)
    exact (h1.pow 3).congr_deriv (by simp only [Nat.cast_ofNat])
  · have hval : bumpCubic t = 0 := bumpCubic_eq_zero_of_one_le_abs heq.ge
    have hq0 : -6 * t * bumpQuartic t = 0 := by
      have ht2 : t ^ 2 = 1 := by rw [← sq_abs, heq, one_pow]
      simp [bumpQuartic, heq, ht2]
    rw [hq0, hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have ht2 : t ^ 2 = 1 := by rw [← sq_abs, heq, one_pow]
    have hlim : Tendsto (fun s : ℝ ↦ -((s + t) * (1 - s ^ 2) ^ 2)) (𝓝 t) (𝓝 0) := by
      have h0 : -((t + t) * (1 - t ^ 2) ^ 2) = 0 := by rw [ht2]; ring
      rw [← h0]
      exact ContinuousAt.tendsto (by fun_prop)
    obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhds_nhds.1 hlim ε hε
    refine ⟨δ, hδ, fun s hs_ne hs_dist ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, slope_def_field, hval, sub_zero]
    unfold bumpCubic
    split_ifs with h
    · have hfac : (1 - s ^ 2) ^ 3 / (s - t) = -((s + t) * (1 - s ^ 2) ^ 2) := by
        have hst : s ^ 2 - 1 = (s - t) * (s + t) := by
          rw [show (1 : ℝ) = t ^ 2 from ht2.symm]
          ring
        have h1s : 1 - s ^ 2 = -(s - t) * (s + t) := by linarith
        have hne : s - t ≠ 0 := sub_ne_zero.2 hs_ne
        calc (1 - s ^ 2) ^ 3 / (s - t)
            = ((-(s - t) * (s + t)) * (1 - s ^ 2) ^ 2) / (s - t) := by rw [← h1s]; ring
          _ = -((s + t) * (1 - s ^ 2) ^ 2) := by field_simp [hne]
      rw [hfac]
      simpa [Real.dist_eq, sub_zero] using hball hs_dist
    · simpa [Real.dist_eq] using hε
  · have hev : bumpCubic =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [(continuous_abs.tendsto t).eventually (lt_mem_nhds hgt)] with s hs
      simp [bumpCubic, not_le.2 hs]
    have hq0 : -6 * t * bumpQuartic t = 0 := by simp [bumpQuartic, not_le.2 hgt]
    rw [hq0]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev

private lemma continuous_bumpCubic : Continuous bumpCubic :=
  continuous_iff_continuousAt.2 fun t ↦ (hasDerivAt_bumpCubic t).continuousAt

private noncomputable def eucTwoToProd : EucSpace 2 ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private lemma eucTwoToProd_apply (z : EucSpace 2) : eucTwoToProd z = (z 0, z 1) := rfl

private lemma measurePreserving_eucTwoToProd :
    MeasurePreserving eucTwoToProd (volume : Measure (EucSpace 2))
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
  (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

private noncomputable def vec2 (a b : ℝ) : EucSpace 2 :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![a, b]

private lemma vec2_zero (a b : ℝ) : vec2 a b 0 = a := rfl

private lemma vec2_one (a b : ℝ) : vec2 a b 1 = b := rfl

private lemma vec2_sub (a₁ b₁ a₂ b₂ : ℝ) :
    vec2 a₁ b₁ - vec2 a₂ b₂ = vec2 (a₁ - a₂) (b₁ - b₂) := by
  ext i
  fin_cases i <;> rfl

private lemma inner_vec2 (a₁ b₁ a₂ b₂ : ℝ) :
    ⟪vec2 a₁ b₁, vec2 a₂ b₂⟫_ℝ = a₁ * a₂ + b₁ * b₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [vec2_zero, vec2_one, mul_comm]

private lemma integral_eucTwo_eq_prod (f : EucSpace 2 → ℝ) :
    ∫ z : EucSpace 2, f z ∂volume =
      ∫ p : ℝ × ℝ, f (vec2 p.1 p.2) ∂((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
  have h := measurePreserving_eucTwoToProd.integral_comp' (fun p : ℝ × ℝ ↦ f (vec2 p.1 p.2))
  simp_rw [eucTwoToProd_apply] at h
  have hpt : (fun z : EucSpace 2 ↦ f (vec2 (z 0) (z 1))) = f := by
    ext z
    congr 1
    ext i
    fin_cases i <;> rfl
  rwa [hpt] at h

/-! ### Section 2: 2D bump law and normal vector field in (Tan_μ P₂(ℝ²))⊥ -/

private noncomputable def planarDensity (z : EucSpace 2) : ℝ :=
  (15 / 16 : ℝ) ^ 2 * bumpQuartic (z 0) * bumpQuartic (z 1)

private lemma planarDensity_nonneg (z : EucSpace 2) : 0 ≤ planarDensity z :=
  mul_nonneg (mul_nonneg (by positivity) (bumpQuartic_nonneg _)) (bumpQuartic_nonneg _)

private lemma continuous_planarDensity : Continuous planarDensity :=
  (continuous_const.mul (continuous_bumpQuartic.comp (EuclideanSpace.proj 0).continuous)).mul
    (continuous_bumpQuartic.comp (EuclideanSpace.proj 1).continuous)

private lemma planarDensity_eq_zero_of_two_lt_norm {z : EucSpace 2} (hz : 2 < ‖z‖) :
    planarDensity z = 0 := by
  have hsq : (z 0) ^ 2 + (z 1) ^ 2 = ‖z‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hgt : 1 < |z 0| ∨ 1 < |z 1| := by
    by_contra hle
    push Not at hle
    have h0 : (z 0) ^ 2 ≤ 1 := by
      have ha : |z 0| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (z 0), hle.1]
      rwa [sq_abs] at ha
    have h1 : (z 1) ^ 2 ≤ 1 := by
      have ha : |z 1| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (z 1), hle.2]
      rwa [sq_abs] at ha
    nlinarith
  rcases hgt with h0 | h1
  · simp [planarDensity, bumpQuartic_eq_zero_of_one_lt_abs h0]
  · simp [planarDensity, bumpQuartic_eq_zero_of_one_lt_abs h1]

private lemma hasCompactSupport_planarDensity : HasCompactSupport planarDensity :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : EucSpace 2) 2)
    fun z hz ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hlt
      push Not at hlt
      exact hz (planarDensity_eq_zero_of_two_lt_norm hlt)

private lemma integral_planarDensity :
    ∫ z : EucSpace 2, planarDensity z ∂volume = 1 := by
  rw [integral_eucTwo_eq_prod]
  have hfun : (fun p : ℝ × ℝ ↦ planarDensity (vec2 p.1 p.2)) =
      fun p ↦ ((15 / 16 : ℝ) ^ 2 * bumpQuartic p.1) * bumpQuartic p.2 := by
    ext p
    simp [planarDensity, vec2_zero, vec2_one, mul_assoc]
  have hm := MeasureTheory.integral_prod_mul (μ := (volume : Measure ℝ))
    (ν := (volume : Measure ℝ)) (fun x : ℝ ↦ (15 / 16 : ℝ) ^ 2 * bumpQuartic x) bumpQuartic
  change ∫ p : ℝ × ℝ, planarDensity (vec2 p.1 p.2) ∂(volume.prod volume) = 1
  rw [hfun, hm, integral_const_mul, integral_bumpQuartic]
  norm_num

private noncomputable def bumpMeasure2D : Measure (EucSpace 2) :=
  volume.withDensity fun z ↦ ENNReal.ofReal (planarDensity z)

private lemma isProbabilityMeasure_bumpMeasure2D : IsProbabilityMeasure bumpMeasure2D := by
  refine ⟨?_⟩
  rw [bumpMeasure2D, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint : Integrable planarDensity (volume : Measure (EucSpace 2)) :=
    continuous_planarDensity.integrable_of_hasCompactSupport hasCompactSupport_planarDensity
  rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall planarDensity_nonneg),
    integral_planarDensity, ENNReal.ofReal_one]

private lemma ae_norm_le_two_bumpMeasure2D : ∀ᵐ z ∂bumpMeasure2D, ‖z‖ ≤ 2 := by
  rw [ae_iff, bumpMeasure2D]
  have hcompl : {z : EucSpace 2 | ¬ ‖z‖ ≤ 2} = (Metric.closedBall (0 : EucSpace 2) 2)ᶜ := by
    ext z
    simp [Metric.mem_closedBall, dist_zero_right]
  have heq : (volume.withDensity fun z ↦ ENNReal.ofReal (planarDensity z))
      {z : EucSpace 2 | ¬ ‖z‖ ≤ 2} =
      (volume.withDensity fun z ↦ ENNReal.ofReal (planarDensity z))
        (Metric.closedBall (0 : EucSpace 2) 2)ᶜ := by
    rw [hcompl]
  rw [heq, withDensity_apply _ Metric.isClosed_closedBall.measurableSet.compl]
  refine (lintegral_eq_zero_iff (ENNReal.measurable_ofReal.comp
    continuous_planarDensity.measurable)).2 ?_
  refine (ae_restrict_mem Metric.isClosed_closedBall.measurableSet.compl).mono fun z hz ↦ ?_
  have hgt : 2 < ‖z‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  simp [planarDensity_eq_zero_of_two_lt_norm hgt]

private noncomputable def bumpProb2D : ProbabilityMeasure (EucSpace 2) :=
  ⟨bumpMeasure2D, isProbabilityMeasure_bumpMeasure2D⟩

private noncomputable def bumpWSpace : WSpace 2 :=
  TauCeti.WassersteinSpace.mk bumpProb2D <| by
    have _ : IsProbabilityMeasure bumpMeasure2D := isProbabilityMeasure_bumpMeasure2D
    change TauCeti.HasFiniteMoment 2 bumpMeasure2D
    have hmem : MemLp id 2 bumpMeasure2D :=
      (memLp_const (2 : ℝ)).mono' aestronglyMeasurable_id ae_norm_le_two_bumpMeasure2D
    have h0 := (TauCeti.hasFiniteMoment_map_iff_memLp_edist (μ := bumpMeasure2D)
      measurable_id.aemeasurable 0).2
      ((memLp_congr_eNorm hmem.aestronglyMeasurable
        (measurable_edist_left.comp measurable_id).aestronglyMeasurable
        (.of_forall fun z ↦ by simp [eDist_eq_eNorm_sub])).1 hmem)
    rwa [Measure.map_id] at h0

private lemma wMeasure_bumpWSpace : wMeasure bumpWSpace = bumpMeasure2D := by
  unfold bumpWSpace
  rw [wMeasure_mk]
  rfl

private lemma isAbsCont_bumpWSpace : IsAbsCont bumpWSpace := by
  rw [isAbsCont_iff, wMeasure_bumpWSpace, bumpMeasure2D]
  exact withDensity_absolutelyContinuous _ _

private lemma integral_bumpWSpace (f : EucSpace 2 → ℝ) :
    ∫ z, f z ∂(wMeasure bumpWSpace) = ∫ z, planarDensity z * f z ∂volume := by
  rw [wMeasure_bumpWSpace, bumpMeasure2D]
  have hwd := integral_withDensity_eq_integral_toReal_smul
    (μ := (volume : Measure (EucSpace 2)))
    (f := fun z ↦ ENNReal.ofReal (planarDensity z))
    (ENNReal.measurable_ofReal.comp continuous_planarDensity.measurable)
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top) f
  have heq : (fun z : EucSpace 2 ↦ (ENNReal.ofReal (planarDensity z)).toReal • f z) =
      fun z ↦ planarDensity z * f z := by
    ext z
    rw [ENNReal.toReal_ofReal (planarDensity_nonneg z), smul_eq_mul]
  calc ∫ z, f z ∂(volume.withDensity fun z ↦ ENNReal.ofReal (planarDensity z))
      = ∫ z, (ENNReal.ofReal (planarDensity z)).toReal • f z ∂volume := hwd
    _ = ∫ z, planarDensity z * f z ∂volume := by rw [heq]

private noncomputable def normalField2DFun (z : EucSpace 2) : EucSpace 2 :=
  vec2 (z 1 * (1 - (z 0) ^ 2)) (-z 0 * (1 - (z 1) ^ 2))

private lemma continuous_normalField2DFun : Continuous normalField2DFun := by
  have h0 : Continuous fun w : EucSpace 2 ↦ w 1 * (1 - (w 0) ^ 2) :=
    (EuclideanSpace.proj 1).continuous.mul
      (continuous_const.sub ((EuclideanSpace.proj 0).continuous.pow 2))
  have h1 : Continuous fun w : EucSpace 2 ↦ -w 0 * (1 - (w 1) ^ 2) :=
    (EuclideanSpace.proj 0).continuous.neg.mul
      (continuous_const.sub ((EuclideanSpace.proj 1).continuous.pow 2))
  have hvec : (fun w : EucSpace 2 ↦
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ![w 1 * (1 - (w 0) ^ 2), -w 0 * (1 - (w 1) ^ 2)]) =
      normalField2DFun := rfl
  rw [← hvec]
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
    (continuous_pi fun i ↦ by fin_cases i <;> [exact h0; exact h1])

private lemma memLp_normalField2DFun : MemLp normalField2DFun 2 (wMeasure bumpWSpace) := by
  have hae_ball : ∀ᵐ z ∂(wMeasure bumpWSpace), ‖z‖ ≤ 2 := by
    rw [wMeasure_bumpWSpace]
    exact ae_norm_le_two_bumpMeasure2D
  refine (memLp_const (20 : ℝ)).mono' continuous_normalField2DFun.aestronglyMeasurable ?_
  filter_upwards [hae_ball] with z hz
  have hz0 : (z 0) ^ 2 ≤ 4 := by
    have : (z 0) ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      linarith [sq_nonneg (z 1)]
    nlinarith [norm_nonneg z]
  have hz1 : (z 1) ^ 2 ≤ 4 := by
    have : (z 1) ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      linarith [sq_nonneg (z 0)]
    nlinarith [norm_nonneg z]
  have hsq : ‖normalField2DFun z‖ ^ 2 ≤ 20 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [normalField2DFun, vec2_zero, vec2_one]
    have hs0 : (1 - (z 0) ^ 2) ^ 2 ≤ 9 := by nlinarith
    have hs1 : (1 - (z 1) ^ 2) ^ 2 ≤ 9 := by nlinarith
    nlinarith [mul_le_mul hz1 hs0 (sq_nonneg _) (by positivity),
      mul_le_mul hz0 hs1 (sq_nonneg _) (by positivity)]
  nlinarith [norm_nonneg (normalField2DFun z)]

private noncomputable def normalField2DLp : Lp (EucSpace 2) 2 (wMeasure bumpWSpace) :=
  memLp_normalField2DFun.toLp normalField2DFun

private lemma normalField2DLp_mem_orthogonal :
    normalField2DLp ∈ (wassersteinTangentSpace bumpWSpace)ᗮ := by
  rw [wassersteinTangentSpace_def, TauCeti.mem_orthogonal_wassersteinTangentSpace_iff]
  intro φ hφ _
  have hae : (fun z ↦ fderiv ℝ φ z (normalField2DLp z)) =ᵐ[wMeasure bumpWSpace]
      fun z ↦ fderiv ℝ φ z (normalField2DFun z) := by
    filter_upwards [memLp_normalField2DFun.coeFn_toLp] with z hz
    have hzp : normalField2DLp z = normalField2DFun z := hz
    rw [hzp]
  rw [integral_congr_ae hae, integral_bumpWSpace, integral_eucTwo_eq_prod]
  let c : ℝ := (15 / 16 : ℝ) ^ 2 / 6
  let F₁ : ℝ × ℝ → ℝ := fun p ↦
    fderiv ℝ φ (vec2 p.1 p.2) (vec2 1 0) * bumpCubic p.1 * (6 * p.2 * bumpQuartic p.2) +
      φ (vec2 p.1 p.2) * (-6 * p.1 * bumpQuartic p.1) * (6 * p.2 * bumpQuartic p.2)
  let F₂ : ℝ × ℝ → ℝ := fun p ↦
    fderiv ℝ φ (vec2 p.1 p.2) (vec2 0 1) * bumpCubic p.2 * (6 * p.1 * bumpQuartic p.1) +
      φ (vec2 p.1 p.2) * (6 * p.1 * bumpQuartic p.1) * (-6 * p.2 * bumpQuartic p.2)
  have hintegrand : (fun p : ℝ × ℝ ↦ planarDensity (vec2 p.1 p.2) *
        fderiv ℝ φ (vec2 p.1 p.2) (normalField2DFun (vec2 p.1 p.2))) =
      fun p ↦ c * (F₁ p - F₂ p) := by
    ext p
    have hdec : normalField2DFun (vec2 p.1 p.2) =
        (p.2 * (1 - p.1 ^ 2)) • vec2 1 0 + (-p.1 * (1 - p.2 ^ 2)) • vec2 0 1 := by
      ext i
      fin_cases i <;> simp [normalField2DFun, vec2_zero, vec2_one]
    rw [hdec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    by_cases h0 : |p.1| ≤ 1 <;> by_cases h1 : |p.2| ≤ 1
    · simp only [planarDensity, F₁, F₂, vec2_zero, vec2_one, bumpQuartic, bumpCubic, c,
        h0, h1, ↓reduceIte]
      ring
    · have h0' : bumpQuartic p.2 = 0 := bumpQuartic_eq_zero_of_one_lt_abs (lt_of_not_ge h1)
      have hc' : bumpCubic p.2 = 0 := bumpCubic_eq_zero_of_one_le_abs (lt_of_not_ge h1).le
      simp [planarDensity, F₁, F₂, vec2_zero, vec2_one, h0', hc']
    · have h0' : bumpQuartic p.1 = 0 := bumpQuartic_eq_zero_of_one_lt_abs (lt_of_not_ge h0)
      have hc' : bumpCubic p.1 = 0 := bumpCubic_eq_zero_of_one_le_abs (lt_of_not_ge h0).le
      simp [planarDensity, F₁, F₂, vec2_zero, vec2_one, h0', hc']
    · have h0' : bumpQuartic p.1 = 0 := bumpQuartic_eq_zero_of_one_lt_abs (lt_of_not_ge h0)
      have hc' : bumpCubic p.1 = 0 := bumpCubic_eq_zero_of_one_le_abs (lt_of_not_ge h0).le
      simp [planarDensity, F₁, F₂, vec2_zero, vec2_one, h0', hc']
  have hf_cont : Continuous (fun z : EucSpace 2 ↦ fderiv ℝ φ z) :=
    hφ.continuous_fderiv (by simp)
  have hvec2_cont : Continuous (fun p : ℝ × ℝ ↦ vec2 p.1 p.2) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
      (continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_fst; exact continuous_snd])
  have hdf₁ : Continuous fun p : ℝ × ℝ ↦ fderiv ℝ φ (vec2 p.1 p.2) (vec2 1 0) :=
    (ContinuousLinearMap.apply ℝ ℝ (vec2 1 0)).continuous.comp (hf_cont.comp hvec2_cont)
  have hdf₂ : Continuous fun p : ℝ × ℝ ↦ fderiv ℝ φ (vec2 p.1 p.2) (vec2 0 1) :=
    (ContinuousLinearMap.apply ℝ ℝ (vec2 0 1)).continuous.comp (hf_cont.comp hvec2_cont)
  have hφ_vec : Continuous fun p : ℝ × ℝ ↦ φ (vec2 p.1 p.2) := hφ.continuous.comp hvec2_cont
  have hF₁_cont : Continuous F₁ :=
    ((hdf₁.mul (continuous_bumpCubic.comp continuous_fst)).mul
      ((continuous_const.mul continuous_snd).mul (continuous_bumpQuartic.comp continuous_snd))).add
      ((hφ_vec.mul ((continuous_const.mul continuous_fst).mul
        (continuous_bumpQuartic.comp continuous_fst))).mul
        ((continuous_const.mul continuous_snd).mul (continuous_bumpQuartic.comp continuous_snd)))
  have hF₂_cont : Continuous F₂ :=
    ((hdf₂.mul (continuous_bumpCubic.comp continuous_snd)).mul
      ((continuous_const.mul continuous_fst).mul (continuous_bumpQuartic.comp continuous_fst))).add
      ((hφ_vec.mul ((continuous_const.mul continuous_fst).mul
        (continuous_bumpQuartic.comp continuous_fst))).mul
        ((continuous_const.mul continuous_snd).mul (continuous_bumpQuartic.comp continuous_snd)))
  have hbox : IsCompact (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
  have hF₁_int : Integrable F₁ ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    refine hF₁_cont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hbox fun p hp ↦ ?_)
    by_contra hnot
    have hnot' : ¬ |p.1| ≤ 1 ∨ ¬ |p.2| ≤ 1 := by
      by_contra hboth
      push Not at hboth
      exact hnot ⟨abs_le.1 hboth.1, abs_le.1 hboth.2⟩
    rcases hnot' with h1 | h2
    · have hq1 : bumpQuartic p.1 = 0 := bumpQuartic_eq_zero_of_one_lt_abs (lt_of_not_ge h1)
      have hc1 : bumpCubic p.1 = 0 := bumpCubic_eq_zero_of_one_le_abs (lt_of_not_ge h1).le
      exact hp (by simp [F₁, hq1, hc1])
    · have hq2 : bumpQuartic p.2 = 0 := bumpQuartic_eq_zero_of_one_lt_abs (lt_of_not_ge h2)
      exact hp (by simp [F₁, hq2])
  have hF₂_int : Integrable F₂ ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    refine hF₂_cont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hbox fun p hp ↦ ?_)
    by_contra hnot
    have hnot' : ¬ |p.1| ≤ 1 ∨ ¬ |p.2| ≤ 1 := by
      by_contra hboth
      push Not at hboth
      exact hnot ⟨abs_le.1 hboth.1, abs_le.1 hboth.2⟩
    rcases hnot' with h1 | h2
    · have hq1 : bumpQuartic p.1 = 0 := bumpQuartic_eq_zero_of_one_lt_abs (lt_of_not_ge h1)
      exact hp (by simp [F₂, hq1])
    · have hq2 : bumpQuartic p.2 = 0 := bumpQuartic_eq_zero_of_one_lt_abs (lt_of_not_ge h2)
      have hc2 : bumpCubic p.2 = 0 := bumpCubic_eq_zero_of_one_le_abs (lt_of_not_ge h2).le
      exact hp (by simp [F₂, hq2, hc2])
  have hI₁ : ∫ p : ℝ × ℝ, F₁ p ∂((volume : Measure ℝ).prod (volume : Measure ℝ)) = 0 := by
    rw [integral_prod_symm _ hF₁_int]
    refine integral_eq_zero_of_ae (.of_forall fun y ↦ ?_)
    have hsupp : ∀ x : ℝ, x ∉ Icc (-1 : ℝ) 1 → F₁ (x, y) = 0 := fun x hx ↦ by
      have hnot : ¬ |x| ≤ 1 := fun h ↦ hx (abs_le.1 h)
      have hq : bumpQuartic x = 0 := bumpQuartic_eq_zero_of_one_lt_abs (lt_of_not_ge hnot)
      have hc : bumpCubic x = 0 := bumpCubic_eq_zero_of_one_le_abs (lt_of_not_ge hnot).le
      simp [F₁, hq, hc]
    change ∫ x : ℝ, F₁ (x, y) = 0
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp,
      ← MeasureTheory.restrict_Ioc_eq_restrict_Icc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    have hpull : (fun x : ℝ ↦ F₁ (x, y)) =
        fun x ↦ (6 * y * bumpQuartic y) *
          (fderiv ℝ φ (vec2 x y) (vec2 1 0) * bumpCubic x +
            φ (vec2 x y) * (-6 * x * bumpQuartic x)) := by
      ext x
      simp only [F₁]
      ring
    rw [hpull, intervalIntegral.integral_const_mul]
    have hderiv : ∀ x ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ φ (vec2 s y) * bumpCubic s)
          (fderiv ℝ φ (vec2 x y) (vec2 1 0) * bumpCubic x +
            φ (vec2 x y) * (-6 * x * bumpQuartic x)) x := by
      intro x _
      have hvec_d : HasDerivAt (fun s : ℝ ↦ vec2 s y) (vec2 1 0) x := by
        have hlin : (fun s : ℝ ↦ vec2 s y) = fun s : ℝ ↦ vec2 0 y + s • vec2 1 0 := by
          ext s i
          fin_cases i <;> simp [vec2_zero, vec2_one]
        rw [hlin]
        simpa using ((hasDerivAt_id x).smul_const (vec2 1 0)).const_add (vec2 0 y)
      have hφ_d : HasDerivAt (fun s : ℝ ↦ φ (vec2 s y)) (fderiv ℝ φ (vec2 x y) (vec2 1 0)) x :=
        (hφ.differentiable (by simp) (vec2 x y)).hasFDerivAt.comp_hasDerivAt x hvec_d
      exact hφ_d.mul (hasDerivAt_bumpCubic x)
    have hint_c : Continuous fun x : ℝ ↦
        fderiv ℝ φ (vec2 x y) (vec2 1 0) * bumpCubic x +
          φ (vec2 x y) * (-6 * x * bumpQuartic x) := by
      have hdf_x : Continuous fun x : ℝ ↦ fderiv ℝ φ (vec2 x y) (vec2 1 0) :=
        hdf₁.comp (continuous_id.prodMk continuous_const)
      have hφ_x : Continuous fun x : ℝ ↦ φ (vec2 x y) :=
        hφ_vec.comp (continuous_id.prodMk continuous_const)
      exact (hdf_x.mul continuous_bumpCubic).add
        (hφ_x.mul ((continuous_const.mul continuous_id).mul continuous_bumpQuartic))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint_c.intervalIntegrable (-1) 1),
      bumpCubic_eq_zero_of_one_le_abs (by norm_num : (1 : ℝ) ≤ |(1 : ℝ)|),
      bumpCubic_eq_zero_of_one_le_abs (by norm_num : (1 : ℝ) ≤ |(-1 : ℝ)|)]
    ring
  have hI₂ : ∫ p : ℝ × ℝ, F₂ p ∂((volume : Measure ℝ).prod (volume : Measure ℝ)) = 0 := by
    rw [integral_prod _ hF₂_int]
    refine integral_eq_zero_of_ae (.of_forall fun x ↦ ?_)
    have hsupp : ∀ y : ℝ, y ∉ Icc (-1 : ℝ) 1 → F₂ (x, y) = 0 := fun y hy ↦ by
      have hnot : ¬ |y| ≤ 1 := fun h ↦ hy (abs_le.1 h)
      have hq : bumpQuartic y = 0 := bumpQuartic_eq_zero_of_one_lt_abs (lt_of_not_ge hnot)
      have hc : bumpCubic y = 0 := bumpCubic_eq_zero_of_one_le_abs (lt_of_not_ge hnot).le
      simp [F₂, hq, hc]
    change ∫ y : ℝ, F₂ (x, y) = 0
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp,
      ← MeasureTheory.restrict_Ioc_eq_restrict_Icc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    have hpull : (fun y : ℝ ↦ F₂ (x, y)) =
        fun y ↦ (6 * x * bumpQuartic x) *
          (fderiv ℝ φ (vec2 x y) (vec2 0 1) * bumpCubic y +
            φ (vec2 x y) * (-6 * y * bumpQuartic y)) := by
      ext y
      simp only [F₂]
      ring
    rw [hpull, intervalIntegral.integral_const_mul]
    have hderiv : ∀ y ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ φ (vec2 x s) * bumpCubic s)
          (fderiv ℝ φ (vec2 x y) (vec2 0 1) * bumpCubic y +
            φ (vec2 x y) * (-6 * y * bumpQuartic y)) y := by
      intro y _
      have hvec_d : HasDerivAt (fun s : ℝ ↦ vec2 x s) (vec2 0 1) y := by
        have hlin : (fun s : ℝ ↦ vec2 x s) = fun s : ℝ ↦ vec2 x 0 + s • vec2 0 1 := by
          ext s i
          fin_cases i <;> simp [vec2_zero, vec2_one]
        rw [hlin]
        simpa using ((hasDerivAt_id y).smul_const (vec2 0 1)).const_add (vec2 x 0)
      have hφ_d : HasDerivAt (fun s : ℝ ↦ φ (vec2 x s)) (fderiv ℝ φ (vec2 x y) (vec2 0 1)) y :=
        (hφ.differentiable (by simp) (vec2 x y)).hasFDerivAt.comp_hasDerivAt y hvec_d
      exact hφ_d.mul (hasDerivAt_bumpCubic y)
    have hint_c : Continuous fun y : ℝ ↦
        fderiv ℝ φ (vec2 x y) (vec2 0 1) * bumpCubic y +
          φ (vec2 x y) * (-6 * y * bumpQuartic y) := by
      have hdf_y : Continuous fun y : ℝ ↦ fderiv ℝ φ (vec2 x y) (vec2 0 1) :=
        hdf₂.comp (continuous_const.prodMk continuous_id)
      have hφ_y : Continuous fun y : ℝ ↦ φ (vec2 x y) :=
        hφ_vec.comp (continuous_const.prodMk continuous_id)
      exact (hdf_y.mul continuous_bumpCubic).add
        (hφ_y.mul ((continuous_const.mul continuous_id).mul continuous_bumpQuartic))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint_c.intervalIntegrable (-1) 1),
      bumpCubic_eq_zero_of_one_le_abs (by norm_num : (1 : ℝ) ≤ |(1 : ℝ)|),
      bumpCubic_eq_zero_of_one_le_abs (by norm_num : (1 : ℝ) ≤ |(-1 : ℝ)|)]
    ring
  change ∫ p : ℝ × ℝ, planarDensity (vec2 p.1 p.2) *
      fderiv ℝ φ (vec2 p.1 p.2) (normalField2DFun (vec2 p.1 p.2)) ∂(volume.prod volume) = 0
  rw [hintegrand, integral_const_mul, integral_sub hF₁_int hF₂_int, hI₁, hI₂, sub_zero, mul_zero]

private lemma normalField2DLp_mem_frechetSubdiff_zero :
    normalField2DLp ∈ frechetSubdiff (fun _ : WSpace 2 ↦ (0 : EReal)) bumpWSpace := by
  have hconv : IsConvexAlongGeneralizedGeodesics (fun _ : WSpace 2 ↦ (0 : EReal)) := by
    rw [isConvexAlongGeneralizedGeodesics_def]
    intro _ _ _ _ _ _
    simp
  refine (mem_frechetSubdiff_iff_forall_optimalTransportMap
    (fun _ ↦ EReal.coe_ne_bot (0 : ℝ))
    hconv.isConvexAlongAbsContGeodesics
    (mem_effDom_iff.2 (EReal.coe_lt_top 0)) isAbsCont_bumpWSpace).2 fun ν _ ↦ ?_
  rw [isAbsCont_bumpWSpace.integral_inner_optimalTransportMap_sub_eq_zero_of_mem_orthogonal
    normalField2DLp_mem_orthogonal ν]
  simp

/-! ### Section 3: Explicit SPD linear maps and generalized-geodesic counterexample -/

private noncomputable def mapA : EucSpace 2 →L[ℝ] EucSpace 2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ vec2 (2 * z 0) (z 1)
      map_add' := fun z w ↦ by
        ext i
        fin_cases i
        · simp [vec2_zero]; ring
        · simp [vec2_one]
      map_smul' := fun c z ↦ by
        ext i
        fin_cases i
        · simp [vec2_zero]; ring
        · simp [vec2_one] }

private noncomputable def mapB : EucSpace 2 →L[ℝ] EucSpace 2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ vec2 (z 0 + z 1 / 2) (z 0 / 2 + z 1)
      map_add' := fun z w ↦ by
        ext i
        fin_cases i
        · simp [vec2_zero]; ring
        · simp [vec2_one]; ring
      map_smul' := fun c z ↦ by
        ext i
        fin_cases i
        · simp [vec2_zero]; ring
        · simp [vec2_one]; ring }

private noncomputable def mapAInv : EucSpace 2 →L[ℝ] EucSpace 2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ vec2 (z 0 / 2) (z 1)
      map_add' := fun z w ↦ by
        ext i
        fin_cases i
        · simp [vec2_zero]; ring
        · simp [vec2_one]
      map_smul' := fun c z ↦ by
        ext i
        fin_cases i
        · simp [vec2_zero]; ring
        · simp [vec2_one] }

private lemma mapA_apply (z : EucSpace 2) : mapA z = vec2 (2 * z 0) (z 1) := rfl

private lemma mapB_apply (z : EucSpace 2) : mapB z = vec2 (z 0 + z 1 / 2) (z 0 / 2 + z 1) := rfl

private lemma mapAInv_apply (z : EucSpace 2) : mapAInv z = vec2 (z 0 / 2) (z 1) := rfl

private lemma mapA_comp_mapAInv (z : EucSpace 2) : mapA (mapAInv z) = z := by
  rw [mapAInv_apply, mapA_apply]
  ext i
  fin_cases i
  · simp [vec2_zero]; ring
  · simp [vec2_one]

private lemma memLp_mapAInv : MemLp (fun z : EucSpace 2 ↦ mapAInv z) 2 (wMeasure bumpWSpace) := by
  refine ((memLp_id_wMeasure bumpWSpace).norm.const_mul ‖mapAInv‖).mono'
    mapAInv.continuous.aestronglyMeasurable (.of_forall fun z ↦ ?_)
  simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using mapAInv.le_opNorm z

private lemma isAbsCont_pushforward_mapAInv :
    IsAbsCont (pushforwardWSpace bumpWSpace (fun z ↦ mapAInv z)
      mapAInv.continuous.measurable.aemeasurable memLp_mapAInv) := by
  rw [isAbsCont_iff, wMeasure_pushforwardWSpace]
  have h1 : wMeasure bumpWSpace ≪ volume := isAbsCont_iff.1 isAbsCont_bumpWSpace
  have h2 : (volume : Measure (EucSpace 2)).map (fun z ↦ mapAInv z) ≪ volume := by
    let f : EucSpace 2 →ₗ[ℝ] EucSpace 2 := (mapAInv : EucSpace 2 →ₗ[ℝ] EucSpace 2)
    have hdet : LinearMap.det f ≠ 0 := by
      let b := PiLp.basisFun 2 ℝ (Fin 2)
      have hmat : LinearMap.toMatrix b b f = !![(1 / 2 : ℝ), 0; 0, 1] := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [f, b, LinearMap.toMatrix_apply, mapAInv_apply, vec2_zero, vec2_one,
            PiLp.basisFun_apply]
      have hd : (LinearMap.toMatrix b b f).det = 1 / 2 := by
        rw [hmat, Matrix.det_fin_two]
        norm_num
      rw [← LinearMap.det_toMatrix b f, hd]
      norm_num
    have heq : (volume : Measure (EucSpace 2)).map (fun z ↦ mapAInv z) =
        (volume : Measure (EucSpace 2)).map (f : EucSpace 2 → EucSpace 2) := rfl
    rw [heq, Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet]
    exact Measure.smul_absolutelyContinuous
  exact (h1.map mapAInv.continuous.measurable).trans h2

private lemma optimalTransportMap_mapA_ae_eq (ν : WSpace 2)
    (hν_eq : ν = pushforwardWSpace bumpWSpace (fun z ↦ mapAInv z)
      mapAInv.continuous.measurable.aemeasurable memLp_mapAInv)
    (hν_abs : IsAbsCont ν) :
    optimalTransportMap ν bumpWSpace =ᵐ[wMeasure ν] fun z ↦ mapA z := by
  symm
  refine hν_abs.optimalTransportMap_ae_eq_of_ae_mem_subdifferential ?_ ?_
  · refine ⟨mapA.continuous.measurable.aemeasurable, ?_⟩
    rw [hν_eq, wMeasure_pushforwardWSpace,
      Measure.map_map mapA.continuous.measurable mapAInv.continuous.measurable]
    have hcomp : ((fun z ↦ mapA z) ∘ fun z ↦ mapAInv z) = id := funext mapA_comp_mapAInv
    rw [hcomp, Measure.map_id]
  · refine ⟨fun z ↦ ((z 0 ^ 2 + (z 1 ^ 2) / 2 : ℝ) : EReal), .of_forall fun z ↦ ?_⟩
    rw [TauCeti.mem_subdifferential_coe_iff]
    intro w
    rw [innerₗ_apply_apply]
    have hdiff : w - z = vec2 (w 0 - z 0) (w 1 - z 1) := by
      ext i
      fin_cases i <;> simp [vec2_zero, vec2_one]
    rw [hdiff, mapA_apply, inner_vec2]
    nlinarith [sq_nonneg (w 0 - z 0), sq_nonneg (w 1 - z 1)]

private lemma optimalTransportMap_mapB_ae_eq (ν π : WSpace 2)
    (hν_abs : IsAbsCont ν)
    (hπ_eq : π = pushforwardWSpace ν (fun z ↦ mapB z)
      mapB.continuous.measurable.aemeasurable
      (((memLp_id_wMeasure ν).norm.const_mul ‖mapB‖).mono'
        mapB.continuous.aestronglyMeasurable (.of_forall fun z ↦ by
          simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using mapB.le_opNorm z))) :
    optimalTransportMap ν π =ᵐ[wMeasure ν] fun z ↦ mapB z := by
  symm
  refine hν_abs.optimalTransportMap_ae_eq_of_ae_mem_subdifferential ?_ ?_
  · refine ⟨mapB.continuous.measurable.aemeasurable, ?_⟩
    rw [hπ_eq, wMeasure_pushforwardWSpace]
  · refine ⟨fun z ↦ (((z 0 ^ 2 + z 0 * z 1 + z 1 ^ 2) / 2 : ℝ) : EReal), .of_forall fun z ↦ ?_⟩
    rw [TauCeti.mem_subdifferential_coe_iff]
    intro w
    rw [innerₗ_apply_apply]
    have hdiff : w - z = vec2 (w 0 - z 0) (w 1 - z 1) := by
      ext i
      fin_cases i <;> simp [vec2_zero, vec2_one]
    rw [hdiff, mapB_apply, inner_vec2]
    nlinarith [sq_nonneg (w 0 - z 0), sq_nonneg (w 1 - z 1),
      sq_nonneg ((w 0 - z 0) + (w 1 - z 1))]

/-- Counterexample showing that `StrongFrechetSubdiff` cannot be weakened to `frechetSubdiff` in
`generalizedGeodesic_subgradient_ineq` (`lem:generalgeoineq`): for $\mathcal{G} \equiv 0$ on
$\mathcal{P}_2(\mathbb{R}^2)$, there exist
$\mu, \nu, \pi \in \mathcal{P}_{2,\mathrm{abs}}(\mathbb{R}^2)$ and
$\xi \in \partial_F^- \mathcal{G}(\mu) \cap (\mathrm{Tan}_\mu \mathcal{P}_2(\mathbb{R}^2))^\perp$
such that
$\mathcal{G}(\mu) + \int \langle \xi \circ T_\nu^\mu, T_\nu^\pi - T_\nu^\mu \rangle\,d\nu
  > \mathcal{G}(\pi)$. -/
theorem exists_counterexample_weak_generalizedGeodesic_subgradient_ineq :
    ∃ (𝒢 : WSpace 2 → EReal) (ν μ π : WSpace 2)
      (ξ : Lp (EucSpace 2) 2 (wMeasure μ)),
      IsProperFunctional 𝒢 ∧
      LowerSemicontinuous 𝒢 ∧
      IsConvexAlongGeneralizedGeodesics 𝒢 ∧
      IsAbsCont ν ∧ IsAbsCont μ ∧ IsAbsCont π ∧
      ξ ∈ frechetSubdiff 𝒢 μ ∧
      𝒢 π < 𝒢 μ + ((∫ x, ⟪ξ (optimalTransportMap ν μ x),
        optimalTransportMap ν π x - optimalTransportMap ν μ x⟫_ℝ ∂(wMeasure ν) : ℝ) : EReal) := by
  let 𝒢 : WSpace 2 → EReal := fun _ ↦ 0
  have h𝒢_prop : IsProperFunctional 𝒢 :=
    isProperFunctional_iff.2 ⟨fun _ ↦ EReal.coe_ne_bot _,
      ⟨bumpWSpace, mem_effDom_iff.2 (EReal.coe_lt_top _)⟩⟩
  have h𝒢_lsc : LowerSemicontinuous 𝒢 := lowerSemicontinuous_const
  have h𝒢_conv : IsConvexAlongGeneralizedGeodesics 𝒢 := by
    rw [isConvexAlongGeneralizedGeodesics_def]
    intro _ _ _ _ _ _
    simp [𝒢]
  let ν : WSpace 2 := pushforwardWSpace bumpWSpace (fun z ↦ mapAInv z)
    mapAInv.continuous.measurable.aemeasurable memLp_mapAInv
  have hν_abs : IsAbsCont ν := isAbsCont_pushforward_mapAInv
  let hL2_B : MemLp (fun z : EucSpace 2 ↦ mapB z) 2 (wMeasure ν) :=
    ((memLp_id_wMeasure ν).norm.const_mul ‖mapB‖).mono'
      mapB.continuous.aestronglyMeasurable (.of_forall fun z ↦ by
        simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using mapB.le_opNorm z)
  let π : WSpace 2 := pushforwardWSpace ν (fun z ↦ mapB z)
    mapB.continuous.measurable.aemeasurable hL2_B
  have hπ_abs : IsAbsCont π := by
    rw [isAbsCont_iff, wMeasure_pushforwardWSpace]
    have h1 : wMeasure ν ≪ volume := isAbsCont_iff.1 hν_abs
    have h2 : (volume : Measure (EucSpace 2)).map (fun z ↦ mapB z) ≪ volume := by
      let f : EucSpace 2 →ₗ[ℝ] EucSpace 2 := (mapB : EucSpace 2 →ₗ[ℝ] EucSpace 2)
      have hdet : LinearMap.det f ≠ 0 := by
        let b := PiLp.basisFun 2 ℝ (Fin 2)
        have hmat : LinearMap.toMatrix b b f = !![(1 : ℝ), 1 / 2; 1 / 2, 1] := by
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp [f, b, LinearMap.toMatrix_apply, mapB_apply, vec2_zero, vec2_one,
              PiLp.basisFun_apply]
        have hd : (LinearMap.toMatrix b b f).det = 3 / 4 := by
          rw [hmat, Matrix.det_fin_two]
          norm_num
        rw [← LinearMap.det_toMatrix b f, hd]
        norm_num
      have heq : (volume : Measure (EucSpace 2)).map (fun z ↦ mapB z) =
          (volume : Measure (EucSpace 2)).map (f : EucSpace 2 → EucSpace 2) := rfl
      rw [heq, Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet]
      exact Measure.smul_absolutelyContinuous
    exact (h1.map mapB.continuous.measurable).trans h2
  have hT_A := optimalTransportMap_mapA_ae_eq ν rfl hν_abs
  have hT_B := optimalTransportMap_mapB_ae_eq ν π hν_abs rfl
  have hmp_inv : MeasurePreserving (fun z ↦ mapAInv z) (wMeasure bumpWSpace) (wMeasure ν) := by
    refine ⟨mapAInv.continuous.measurable, ?_⟩
    rw [wMeasure_pushforwardWSpace]
  have hae_ξ : normalField2DLp =ᵐ[wMeasure bumpWSpace] normalField2DFun :=
    memLp_normalField2DFun.coeFn_toLp
  have hae_comp : (fun x ↦ ⟪normalField2DLp (optimalTransportMap ν bumpWSpace x),
        optimalTransportMap ν π x - optimalTransportMap ν bumpWSpace x⟫_ℝ) =ᵐ[wMeasure ν]
      fun x ↦ ⟪normalField2DFun (mapA x), mapB x - mapA x⟫_ℝ := by
    have hmap_law : (wMeasure ν).map (fun x ↦ mapA x) = wMeasure bumpWSpace := by
      rw [wMeasure_pushforwardWSpace,
        Measure.map_map mapA.continuous.measurable mapAInv.continuous.measurable]
      have hcomp : ((fun z ↦ mapA z) ∘ fun z ↦ mapAInv z) = id := funext mapA_comp_mapAInv
      rw [hcomp, Measure.map_id]
    have hqmp : QuasiMeasurePreserving (fun x ↦ mapA x) (wMeasure ν) (wMeasure bumpWSpace) :=
      ⟨mapA.continuous.measurable.aemeasurable, hmap_law.symm ▸ Measure.AbsolutelyContinuous.rfl⟩
    filter_upwards [hT_A, hT_B, hqmp.ae hae_ξ] with x hxA hxB hxξ
    change normalField2DLp (mapA x) = normalField2DFun (mapA x) at hxξ
    rw [hxA, hxB, hxξ]
  have hint_pos :
      0 < ∫ x, ⟪normalField2DLp (optimalTransportMap ν bumpWSpace x),
        optimalTransportMap ν π x - optimalTransportMap ν bumpWSpace x⟫_ℝ ∂(wMeasure ν) := by
    have hcont_f : Continuous fun x : EucSpace 2 ↦
        ⟪normalField2DFun (mapA x), mapB x - mapA x⟫_ℝ :=
      (continuous_normalField2DFun.comp mapA.continuous).inner (mapB.continuous.sub mapA.continuous)
    rw [integral_congr_ae hae_comp, ← hmp_inv.map_eq,
      integral_map mapAInv.continuous.measurable.aemeasurable hcont_f.aestronglyMeasurable]
    have hpt : (fun w : EucSpace 2 ↦
          ⟪normalField2DFun (mapA (mapAInv w)), mapB (mapAInv w) - mapA (mapAInv w)⟫_ℝ) =
        fun w ↦ (w 1 ^ 2 * (1 - w 0 ^ 2)) / 2 - (w 0 ^ 2 * (1 - w 1 ^ 2)) / 4 -
          (w 0 * (1 - w 0 ^ 2)) * (w 1 / 2) := by
      ext w
      rw [mapA_comp_mapAInv, mapAInv_apply, mapB_apply]
      have hdiff : vec2 (vec2 (w 0 / 2) (w 1) 0 + vec2 (w 0 / 2) (w 1) 1 / 2)
            (vec2 (w 0 / 2) (w 1) 0 / 2 + vec2 (w 0 / 2) (w 1) 1) - w =
          vec2 (w 1 / 2 - w 0 / 2) (w 0 / 4) := by
        ext i
        fin_cases i <;> simp [vec2_zero, vec2_one] <;> ring
      rw [hdiff]
      simp only [normalField2DFun]
      rw [inner_vec2]
      ring
    rw [hpt, integral_bumpWSpace, integral_eucTwo_eq_prod]
    let c : ℝ := (15 / 16 : ℝ) ^ 2
    have hprod_eq : (fun p : ℝ × ℝ ↦ planarDensity (vec2 p.1 p.2) *
          ((p.2 ^ 2 * (1 - p.1 ^ 2)) / 2 - (p.1 ^ 2 * (1 - p.2 ^ 2)) / 4 -
            (p.1 * (1 - p.1 ^ 2)) * (p.2 / 2))) =
        fun p ↦ (c / 2 * ((1 - p.1 ^ 2) * bumpQuartic p.1)) * (p.2 ^ 2 * bumpQuartic p.2) -
          ((c / 4 * (p.1 ^ 2 * bumpQuartic p.1)) * ((1 - p.2 ^ 2) * bumpQuartic p.2) +
            (c / 2 * (p.1 * (1 - p.1 ^ 2) * bumpQuartic p.1)) * (p.2 * bumpQuartic p.2)) := by
      ext p
      simp only [planarDensity, c, vec2_zero, vec2_one]
      ring
    have hcont_1 : Continuous fun t : ℝ ↦ (1 - t ^ 2) * bumpQuartic t :=
      (continuous_const.sub (continuous_id.pow 2)).mul continuous_bumpQuartic
    have hcont_2 : Continuous fun t : ℝ ↦ t ^ 2 * bumpQuartic t :=
      (continuous_id.pow 2).mul continuous_bumpQuartic
    have hcont_3 : Continuous fun t : ℝ ↦ t * (1 - t ^ 2) * bumpQuartic t :=
      (continuous_id.mul (continuous_const.sub (continuous_id.pow 2))).mul continuous_bumpQuartic
    have hcont_4 : Continuous fun t : ℝ ↦ t * bumpQuartic t :=
      continuous_id.mul continuous_bumpQuartic
    have hcs : ∀ {g : ℝ → ℝ}, Continuous g → (∀ t : ℝ, 1 < |t| → g t = 0) →
        HasCompactSupport g := fun _ hzero ↦
      HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
        fun t ht ↦ by
          by_contra hnot
          have hlt : 1 < |t| := by
            by_contra hle
            push Not at hle
            exact hnot (abs_le.1 hle)
          exact ht (hzero t hlt)
    have hint_1 : Integrable (fun t : ℝ ↦ (1 - t ^ 2) * bumpQuartic t) volume :=
      hcont_1.integrable_of_hasCompactSupport
        (hcs hcont_1 fun t ht ↦ by simp [bumpQuartic_eq_zero_of_one_lt_abs ht])
    have hint_2 : Integrable (fun t : ℝ ↦ t ^ 2 * bumpQuartic t) volume :=
      hcont_2.integrable_of_hasCompactSupport
        (hcs hcont_2 fun t ht ↦ by simp [bumpQuartic_eq_zero_of_one_lt_abs ht])
    have hint_3 : Integrable (fun t : ℝ ↦ t * (1 - t ^ 2) * bumpQuartic t) volume :=
      hcont_3.integrable_of_hasCompactSupport
        (hcs hcont_3 fun t ht ↦ by simp [bumpQuartic_eq_zero_of_one_lt_abs ht])
    have hint_4 : Integrable (fun t : ℝ ↦ t * bumpQuartic t) volume :=
      hcont_4.integrable_of_hasCompactSupport
        (hcs hcont_4 fun t ht ↦ by simp [bumpQuartic_eq_zero_of_one_lt_abs ht])
    have hiA : Integrable (fun p : ℝ × ℝ ↦
          (c / 2 * ((1 - p.1 ^ 2) * bumpQuartic p.1)) * (p.2 ^ 2 * bumpQuartic p.2))
        ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
      (hint_1.const_mul (c / 2)).mul_prod hint_2
    have hiB : Integrable (fun p : ℝ × ℝ ↦
          (c / 4 * (p.1 ^ 2 * bumpQuartic p.1)) * ((1 - p.2 ^ 2) * bumpQuartic p.2))
        ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
      (hint_2.const_mul (c / 4)).mul_prod hint_1
    have hiC : Integrable (fun p : ℝ × ℝ ↦
          (c / 2 * (p.1 * (1 - p.1 ^ 2) * bumpQuartic p.1)) * (p.2 * bumpQuartic p.2))
        ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
      (hint_3.const_mul (c / 2)).mul_prod hint_4
    change 0 < ∫ p : ℝ × ℝ, planarDensity (vec2 p.1 p.2) *
        ((p.2 ^ 2 * (1 - p.1 ^ 2)) / 2 - (p.1 ^ 2 * (1 - p.2 ^ 2)) / 4 -
          (p.1 * (1 - p.1 ^ 2)) * (p.2 / 2)) ∂(volume.prod volume)
    have hsub_int := integral_sub hiA (hiB.add hiC)
    have hadd_int := integral_add hiB hiC
    simp only [Pi.add_apply] at hsub_int hadd_int
    rw [hprod_eq, hsub_int, hadd_int]
    have hm1 := MeasureTheory.integral_prod_mul (μ := (volume : Measure ℝ))
      (ν := (volume : Measure ℝ)) (fun x : ℝ ↦ c / 2 * ((1 - x ^ 2) * bumpQuartic x))
      (fun y : ℝ ↦ y ^ 2 * bumpQuartic y)
    have hm2 := MeasureTheory.integral_prod_mul (μ := (volume : Measure ℝ))
      (ν := (volume : Measure ℝ)) (fun x : ℝ ↦ c / 4 * (x ^ 2 * bumpQuartic x))
      (fun y : ℝ ↦ (1 - y ^ 2) * bumpQuartic y)
    have hm3 := MeasureTheory.integral_prod_mul (μ := (volume : Measure ℝ))
      (ν := (volume : Measure ℝ)) (fun x : ℝ ↦ c / 2 * (x * (1 - x ^ 2) * bumpQuartic x))
      (fun y : ℝ ↦ y * bumpQuartic y)
    rw [hm1, hm2, hm3, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_one_sub_sq_mul_bumpQuartic, integral_sq_mul_bumpQuartic,
      integral_odd_cube_mul_bumpQuartic, integral_odd_mul_bumpQuartic]
    dsimp only [c]
    norm_num
  refine ⟨𝒢, ν, bumpWSpace, π, normalField2DLp, h𝒢_prop, h𝒢_lsc, h𝒢_conv, hν_abs,
    isAbsCont_bumpWSpace, hπ_abs, normalField2DLp_mem_frechetSubdiff_zero, ?_⟩
  simp only [𝒢]
  rw [zero_add, ← EReal.coe_zero, EReal.coe_lt_coe_iff]
  exact hint_pos

end Papers.arxiv_2406_00502
