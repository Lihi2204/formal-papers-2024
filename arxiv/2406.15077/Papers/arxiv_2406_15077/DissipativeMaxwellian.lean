module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gayoung An, Jin Woo Jang, Donghyun Lee,
   "Quantitative pointwise estimates of the cooling process for inelastic Boltzmann equation",
   arXiv:2406.15077v2, https://arxiv.org/abs/2406.15077, DOI:
   https://doi.org/10.1007/s10955-025-03494-x. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2406.15077/README.md.
-/

public import Papers.arxiv_2406_15077.BoltzmannSolutions

import PaperLib.Analysis.MvPolynomial.FunkHecke
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Regular
import Papers.arxiv_2406_15077.GronwallBounds
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Mild Comparison Principle, Carleman Radon Bounds, and Dissipative Maxwellian Dominance

Mild comparison principle (`lemma_3_1`), Carleman-plane quadratic lower bounds, great-circle Radon
upper bound (`lintegral_sphereThree_planeMeasure_le`), and Maxwellian gain-loss dominance for
dissipative (`lemma_3_2_inelastic`) and bounded-density elastic (`lemma_3_2_repaired`) collisions,
formalized under standard Lean axioms from `arXiv:2406.15077v2` (Section 3, Lemmas 3.1–3.2).

## Main declarations

- `lemma_3_1`: mild comparison principle for `∂_t u ≤ Q(f, u)` outside `‖v‖ ≤ R`.
- `carlemanPlane_quadratic_bound`, `carlemanPlane_quadratic_bound_elastic`: Carleman coercivity.
- `lintegral_sphereThree_planeMeasure_le`: spherical average bound `2π ‖x - v₁‖⁻¹`.
- `lemma_3_2_inelastic`, `lemma_3_2_repaired_full`, `lemma_3_2_repaired`,
  `lemma_3_2_repaired_uniform`: dissipative (`0 < α < 1`) and `L^∞`-repaired (`0 < α ≤ 1`,
  matching Lemma 5 of Gamba–Panferov–Villani (2009)) Maxwellian dominance.

## Source correspondence

- `main.tex` (`arXiv:2406.15077v2`), Section 3:
  - Lemma 3.1 (lines 1027–1049): `lemma_3_1`.
  - Lemma 3.2 (lines 1053–1240): `lemma_3_2_inelastic`, `lemma_3_2_repaired`,
    `lemma_3_2_repaired_uniform`; see `ElasticCounterexample` for
    `lemma_3_2_counterexample_elastic_unbounded` and `lemma_3_2_no_uniform_radius_near_elastic`.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2406_15077
open KineticTransport MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal InnerProductSpace

local notation "R3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => UnitSphere 3
local notation "μS" => sphereMeasure 3
local notation "postV" => inelasticPostVel
local notation "pMeas" => planeMeasure
local notation "cPt" => carlemanPoint
local notation "collOp" => inelasticCollisionOp
local notation "gainOp" => inelasticGainOp
local notation "gainLI" => inelasticGainLIntegral
local notation "lossF" => inelasticLossFreq
local notation "ofR" => ENNReal.ofReal
local notation "T3" => (R3 × R3) × S2
local notation "μ3" => Measure.prod (Measure.prod (volume : Measure R3) (volume : Measure R3)) μS

/-! ### 1. Mild Comparison Principle -/

private lemma posPartSmooth_sub_eq_integral {δ t : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t) {y g : ℝ → ℝ}
    (hg : IntegrableOn g (Icc 0 t) volume) (hy : ∀ r ∈ Icc 0 t, y r = y 0 + ∫ s in 0..r, g s) :
    posPartSmooth δ (y t) - posPartSmooth δ (y 0) =
      ∫ s in (0 : ℝ)..t, posPartSmoothDeriv δ (y s) * g s := by
  rcases eq_or_lt_of_le ht with rfl | _; · simp
  let Φ := posPartSmooth δ
  have hg_int := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr
    (hg.mono_set Ioc_subset_Icc_self)
  have hy_ac : AbsolutelyContinuousOnInterval y 0 t :=
    ((ContDiffOn.absolutelyContinuousOnInterval (contDiffOn_const (c := y 0))).add
      (hg_int.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)).congr
      fun r hr ↦ by rw [uIcc_of_le ht] at hr; exact (hy r hr).symm
  have hΦ_lip : LipschitzWith 1 Φ := lipschitzWith_of_nnNorm_deriv_le
    (fun x ↦ (hasDerivAt_posPartSmooth hδ x).differentiableAt) fun x ↦ by
      rw [(hasDerivAt_posPartSmooth hδ x).deriv, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
        abs_of_nonneg (posPartSmoothDeriv_nonneg hδ x)]; exact posPartSmoothDeriv_le_one hδ x
  have hftc := (hΦ_lip.comp_absolutelyContinuousOnInterval hy_ac).integral_deriv_eq_sub
  dsimp only [Function.comp_apply, Φ] at hftc
  have hae : ∀ᵐ s : ℝ ∂volume, s ∈ uIoc 0 t →
      deriv (Φ ∘ y) s = posPartSmoothDeriv δ (y s) * g s := by
    filter_upwards [hg_int.ae_hasDerivAt_integral,
      show ∀ᵐ s : ℝ ∂volume, s ≠ t by simp [ae_iff, measure_singleton]] with s hs hst hsu
    rw [uIoc_of_le ht] at hsu; have hs_oo : s ∈ Ioo 0 t := ⟨hsu.1, lt_of_le_of_ne hsu.2 hst⟩
    have hs_uIcc : s ∈ uIcc 0 t := by rw [uIcc_of_le ht]; exact Ioo_subset_Icc_self hs_oo
    have hy_eq : y =ᶠ[𝓝 s] fun r ↦ y 0 + ∫ u in (0 : ℝ)..r, g u := Filter.eventuallyEq_of_mem
      (isOpen_Ioo.mem_nhds hs_oo) fun r hr ↦ hy r (Ioo_subset_Icc_self hr)
    exact ((hasDerivAt_posPartSmooth hδ (y s)).comp s
      (((hs hs_uIcc 0 left_mem_uIcc).const_add (y 0)).congr_of_eventuallyEq hy_eq)).deriv
  rw [← hftc]; exact intervalIntegral.integral_congr_ae hae

private lemma abs_inner_le_four_mul {v w n : R3} (hn : ‖n‖ = 1) :
    |⟪v - w, n⟫_ℝ| ≤ 4 * (1 + ‖w‖ ^ 2) * (1 + ‖v‖ ^ 2) := by
  have hk : |⟪v - w, n⟫_ℝ| ≤ ‖v‖ + ‖w‖ :=
    ((abs_real_inner_le_norm (v - w) n).trans_eq (by rw [hn, mul_one])).trans (norm_sub_le _ _)
  nlinarith [sq_nonneg (‖v‖ - 1), sq_nonneg (‖w‖ - 1), sq_nonneg ‖v‖, sq_nonneg ‖w‖]

private def cmpMaj (f u : R3 → ℝ) (q : T3) : ℝ :=
  4 * (f q.1.2 * (1 + ‖q.1.2‖ ^ 2)) * (|u q.1.1| * (1 + ‖q.1.1‖ ^ 2))

private def cmpIntegrand (f u : R3 → ℝ) (δ : ℝ) (q : T3) : ℝ :=
  |⟪q.1.1 - q.1.2, q.2.1⟫_ℝ| * f q.1.2 * (Ioo 0 δ).indicator id (u q.1.1)

private lemma cmpMaj_integrable {f u : R3 → ℝ}
    (hf : Integrable (fun v ↦ f v * (1 + ‖v‖ ^ 2)) volume)
    (hu : Integrable (fun v ↦ |u v| * (1 + ‖v‖ ^ 2)) volume) : Integrable (cmpMaj f u) μ3 :=
  (((hu.mul_prod hf).mul_prod (integrable_const (1 : ℝ))).const_mul 4).congr
    (ae_of_all _ fun q ↦ by dsimp only [cmpMaj]; ring)

private lemma cmpIntegrand_abs_le {f u : R3 → ℝ} (hf_nn : ∀ v, 0 ≤ f v) (δ : ℝ) (q : T3) :
    |cmpIntegrand f u δ q| ≤ cmpMaj f u q := by
  have hlin := abs_inner_le_four_mul (v := q.1.1) (w := q.1.2) (mem_sphere_zero_iff_norm.mp q.2.2)
  have hind : |(Ioo 0 δ).indicator id (u q.1.1)| ≤ |u q.1.1| :=
    by by_cases h : u q.1.1 ∈ Ioo 0 δ <;> simp [h]
  rw [cmpIntegrand, abs_mul, abs_mul, abs_abs, abs_of_nonneg (hf_nn q.1.2)]
  exact (mul_le_mul (mul_le_mul_of_nonneg_right hlin (hf_nn q.1.2)) hind (abs_nonneg _)
    (mul_nonneg (by positivity) (hf_nn q.1.2))).trans_eq (by dsimp only [cmpMaj]; ring)

private lemma cmpIntegrand_integrable {f u : R3 → ℝ} (hf_meas : Measurable f)
    (hu_meas : Measurable u) (hf_nn : ∀ v, 0 ≤ f v)
    (hf : Integrable (fun v ↦ f v * (1 + ‖v‖ ^ 2)) volume)
    (hu : Integrable (fun v ↦ |u v| * (1 + ‖v‖ ^ 2)) volume) (δ : ℝ) :
    Integrable (cmpIntegrand f u δ) μ3 := (cmpMaj_integrable hf hu).mono'
  (((by fun_prop : Continuous fun q : T3 ↦ |⟪q.1.1 - q.1.2, q.2.1⟫_ℝ|).measurable.mul
    (hf_meas.comp (continuous_snd.comp continuous_fst).measurable)).mul
    ((measurable_id.indicator measurableSet_Ioo).comp
      (hu_meas.comp (continuous_fst.comp continuous_fst).measurable))).aestronglyMeasurable
  (ae_of_all _ fun q ↦ by rw [Real.norm_eq_abs]; exact cmpIntegrand_abs_le hf_nn δ q)

private lemma cmpIntegrand_integral_bounds {f u : R3 → ℝ} (hf_meas : Measurable f)
    (hu_meas : Measurable u) (hf_nn : ∀ v, 0 ≤ f v) {Mf Mu : ℝ}
    (hf : Integrable (fun v ↦ f v * (1 + ‖v‖ ^ 2)) volume ∧ (∫ v, f v * (1 + ‖v‖ ^ 2)) ≤ Mf)
    (hu : Integrable (fun v ↦ |u v| * (1 + ‖v‖ ^ 2)) volume ∧ (∫ v, |u v| * (1 + ‖v‖ ^ 2)) ≤ Mu)
    (δ : ℝ) : 0 ≤ (1 / 2 : ℝ) * ∫ q, cmpIntegrand f u δ q ∂μ3 ∧
      (1 / 2 : ℝ) * ∫ q, cmpIntegrand f u δ q ∂μ3 ≤ 8 * Real.pi * Mf * Mu := by
  have hMf_nn : 0 ≤ Mf := (integral_nonneg fun v ↦ mul_nonneg (hf_nn v) (by positivity)).trans hf.2
  have hG_nn : 0 ≤ (1 / 2 : ℝ) * ∫ q, cmpIntegrand f u δ q ∂μ3 :=
    mul_nonneg (by positivity) (integral_nonneg fun q ↦ mul_nonneg (mul_nonneg (abs_nonneg _)
      (hf_nn _)) (Set.indicator_nonneg (fun (y : ℝ) (hy : y ∈ Ioo 0 δ) ↦ hy.1.le) _))
  have hmono := integral_mono (cmpIntegrand_integrable hf_meas hu_meas hf_nn hf.1 hu.1 δ)
    (cmpMaj_integrable hf.1 hu.1) fun q ↦ (le_abs_self _).trans (cmpIntegrand_abs_le hf_nn δ q)
  have hMaj_eval : (∫ q : T3, cmpMaj f u q ∂μ3) =
      4 * (4 * Real.pi) * (∫ v, f v * (1 + ‖v‖ ^ 2)) * (∫ v, |u v| * (1 + ‖v‖ ^ 2)) := by
    let Fp : R3 × R3 → ℝ := fun p ↦ (|u p.1| * (1 + ‖p.1‖ ^ 2)) * (f p.2 * (1 + ‖p.2‖ ^ 2))
    rw [show cmpMaj f u = fun q : T3 ↦ 4 * (Fp q.1 * (1 : ℝ)) from funext fun q ↦ by
        dsimp only [cmpMaj, Fp]; ring, integral_const_mul, integral_prod_mul
        (μ := volume.prod volume) (ν := μS) Fp (fun _ : S2 ↦ (1 : ℝ)), integral_prod_mul
        (μ := volume) (ν := volume) (fun v ↦ |u v| * (1 + ‖v‖ ^ 2))
        (fun v ↦ f v * (1 + ‖v‖ ^ 2)), integral_const, smul_eq_mul, mul_one, ← sphereArea_def,
      sphereArea_three]; ring
  have hprod_le := mul_le_mul hf.2 hu.2 (integral_nonneg fun _ ↦ by positivity) hMf_nn
  rw [hMaj_eval] at hmono; exact ⟨hG_nn, by nlinarith [Real.pi_pos]⟩

private lemma lemma_3_1_slice_le {α δ R : ℝ} (hα : 0 < α) (hδ : 0 < δ) {f u ws : R3 → ℝ}
    (hf_meas : Measurable f) (hu_meas : Measurable u) (hf_nn : ∀ v, 0 ≤ f v)
    (hf : Integrable (fun v ↦ f v * (1 + ‖v‖ ^ 2)) volume)
    (hu : Integrable (fun v ↦ |u v| * (1 + ‖v‖ ^ 2)) volume) (hws_int : Integrable ws volume)
    (hu_ball : ∀ᵐ v ∂volume, ‖v‖ ≤ R → u v ≤ 0)
    (hw_le : ∀ᵐ v ∂volume, R < ‖v‖ → ws v ≤ collOp α f u v) :
    (∫ v, ws v * posPartSmoothDeriv δ (u v)) ≤ (1 / 2 : ℝ) * ∫ q, cmpIntegrand f u δ q ∂μ3 := by
  let φ : R3 → ℝ := fun v ↦ posPartSmoothDeriv δ (u v)
  have hφ_meas : Measurable φ := (continuous_posPartSmoothDeriv hδ).measurable.comp hu_meas
  obtain ⟨hcoll_int, hcoll_eq⟩ := integral_inelasticCollisionOp_mul hα hf_meas hu_meas hφ_meas
    (hf.congr (ae_of_all _ fun v ↦ by dsimp only; rw [abs_of_nonneg (hf_nn v)])) hu fun v ↦ by
      rw [abs_of_nonneg (posPartSmoothDeriv_nonneg hδ _), one_mul]
      exact (posPartSmoothDeriv_le_one hδ _).trans (by linarith [norm_nonneg v])
  have hws_φ_int : Integrable (fun v ↦ ws v * φ v) volume := hws_int.abs.mono'
    (hws_int.aestronglyMeasurable.mul hφ_meas.aestronglyMeasurable) (ae_of_all _ fun v ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (posPartSmoothDeriv_nonneg hδ _)]
      exact mul_le_of_le_one_right (abs_nonneg _) (posPartSmoothDeriv_le_one hδ _))
  have hle_coll : (∫ v, ws v * φ v) ≤ ∫ v, collOp α f u v * φ v := by
    refine integral_mono_ae hws_φ_int hcoll_int ?_; filter_upwards [hu_ball, hw_le] with v hvb hvw
    rcases le_or_gt ‖v‖ R with hvR | hvR
    · dsimp only [φ]; rw [posPartSmoothDeriv_of_nonpos (hvb hvR), mul_zero, mul_zero]
    · exact mul_le_mul_of_nonneg_right (hvw hvR) (posPartSmoothDeriv_nonneg hδ _)
  refine hle_coll.trans ?_; rw [hcoll_eq]
  have hm2 : Continuous fun q : T3 ↦ postV α q.1.1 q.1.2 q.2.1 := by
    simp only [inelasticPostVel_def]; fun_prop
  have hsub_int : Integrable (fun q : T3 ↦ |⟪q.1.1 - q.1.2, q.2.1⟫_ℝ| * f q.1.2 * u q.1.1 *
      (φ (postV α q.1.1 q.1.2 q.2.1) - φ q.1.1)) μ3 := (cmpMaj_integrable hf hu).mono'
    (((((by fun_prop : Continuous fun q : T3 ↦ |⟪q.1.1 - q.1.2, q.2.1⟫_ℝ|).measurable.mul
      (hf_meas.comp (continuous_snd.comp continuous_fst).measurable)).mul
      (hu_meas.comp (continuous_fst.comp continuous_fst).measurable)).mul
      ((hφ_meas.comp hm2.measurable).sub
        (hφ_meas.comp (continuous_fst.comp continuous_fst).measurable))).aestronglyMeasurable)
    (ae_of_all _ fun q ↦ by
      have hlin := abs_inner_le_four_mul (v := q.1.1) (w := q.1.2)
        (mem_sphere_zero_iff_norm.mp q.2.2)
      have hφ_diff : |φ (postV α q.1.1 q.1.2 q.2.1) - φ q.1.1| ≤ 1 := abs_le.mpr
        ⟨by linarith [posPartSmoothDeriv_nonneg hδ (u (postV α q.1.1 q.1.2 q.2.1)),
              posPartSmoothDeriv_le_one hδ (u q.1.1)],
         by linarith [posPartSmoothDeriv_le_one hδ (u (postV α q.1.1 q.1.2 q.2.1)),
              posPartSmoothDeriv_nonneg hδ (u q.1.1)]⟩
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_abs, abs_of_nonneg (hf_nn q.1.2)]
      exact (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlin
        (hf_nn q.1.2)) (abs_nonneg _)) hφ_diff (abs_nonneg _)
        (mul_nonneg (mul_nonneg (by positivity) (hf_nn q.1.2)) (abs_nonneg _))).trans_eq
        (by dsimp only [cmpMaj]; ring))
  refine mul_le_mul_of_nonneg_left (integral_mono hsub_int (cmpIntegrand_integrable hf_meas hu_meas
    hf_nn hf hu δ) fun q ↦ ?_) (by positivity)
  rw [mul_assoc (|⟪q.1.1 - q.1.2, q.2.1⟫_ℝ| * f q.1.2)]
  exact mul_le_mul_of_nonneg_left (mul_sub_posPartSmoothDeriv_le hδ _ _)
    (mul_nonneg (abs_nonneg _) (hf_nn q.1.2))

/-- **Mild comparison principle**: if `u` is a mild subsolution to `∂_t u ≤ Q_α(f, u)` outside
`‖v‖ ≤ R` with `u(0, ·) ≤ 0` a.e. and `u(s, v) ≤ 0` a.e. on `‖v‖ ≤ R` for all `s ∈ [0, T]`, then
`u(t, v) ≤ 0` a.e. on `ℝ³` for every `t ∈ [0, T]`. -/
theorem lemma_3_1 {α : ℝ} (hα : 0 < α) {T R : ℝ} {f u w : ℝ → R3 → ℝ}
    (hf_meas : Measurable (Function.uncurry f)) (hu_meas : Measurable (Function.uncurry u))
    (hf_nn : ∀ t ∈ Icc 0 T, ∀ v, 0 ≤ f t v) (hf_L12 : ∃ M ≥ 0, ∀ t ∈ Icc 0 T,
      Integrable (fun v ↦ f t v * (1 + ‖v‖ ^ 2)) volume ∧ (∫ v, f t v * (1 + ‖v‖ ^ 2)) ≤ M)
    (hu_L12 : ∃ M ≥ 0, ∀ t ∈ Icc 0 T,
      Integrable (fun v ↦ |u t v| * (1 + ‖v‖ ^ 2)) volume ∧ (∫ v, |u t v| * (1 + ‖v‖ ^ 2)) ≤ M)
    (hw_int : Integrable (fun p : ℝ × R3 ↦ w p.1 p.2) ((volume.restrict (Icc 0 T)).prod volume))
    (hmild : ∀ᵐ v ∂volume, ∀ t ∈ Icc 0 T, u t v = u 0 v + ∫ s in (0 : ℝ)..t, w s v)
    (hu0 : ∀ᵐ v ∂volume, u 0 v ≤ 0) (hu_ball : ∀ s ∈ Icc 0 T, ∀ᵐ v ∂volume, ‖v‖ ≤ R → u s v ≤ 0)
    (hw_le : ∀ s ∈ Icc 0 T, ∀ᵐ v ∂volume, R < ‖v‖ → w s v ≤ collOp α (f s) (u s) v) :
    ∀ t ∈ Icc 0 T, ∀ᵐ v ∂volume, u t v ≤ 0 := by
  obtain ⟨Mf, _, hf_L12'⟩ := hf_L12; obtain ⟨Mu, _, hu_L12'⟩ := hu_L12; intro t ht
  have hfin_Icc : volume (Icc (0 : ℝ) t) < ⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  have hf_sl (s : ℝ) : Measurable (f s) := hf_meas.comp (measurable_const.prodMk measurable_id)
  have hu_sl (s : ℝ) : Measurable (u s) := hu_meas.comp (measurable_const.prodMk measurable_id)
  have hw_t := hw_int.mono_measure (Measure.prod_mono
    (Measure.restrict_mono (Icc_subset_Icc_right ht.2) le_rfl) le_rfl)
  have hmax_le (x : ℝ) (v : R3) : max x 0 ≤ |x| * (1 + ‖v‖ ^ 2) := (max_le (le_abs_self _)
    (abs_nonneg _)).trans (le_mul_of_one_le_right (abs_nonneg _) (by linarith [sq_nonneg ‖v‖]))
  let δ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1); have hδ_pos (n : ℕ) : 0 < δ n := by positivity
  let G : ℕ → ℝ → ℝ := fun n s ↦ (1 / 2 : ℝ) * ∫ q : T3, cmpIntegrand (f s) (u s) (δ n) q ∂μ3
  have hG_meas (n : ℕ) : Measurable (G n) := by
    have : SFinite (volume : Measure R3) := inferInstance; have : SFinite μS := inferInstance
    exact measurable_const.mul ((((by fun_prop : Continuous fun p : ℝ × T3 ↦
      |⟪p.2.1.1 - p.2.1.2, p.2.2.1⟫_ℝ|).measurable.mul (hf_meas.comp (by fun_prop : Continuous
        fun p : ℝ × T3 ↦ (p.1, p.2.1.2)).measurable)).mul ((measurable_id.indicator
        measurableSet_Ioo).comp (hu_meas.comp (by fun_prop : Continuous fun p : ℝ × T3 ↦
        (p.1, p.2.1.1)).measurable))).stronglyMeasurable.integral_prod_right' (ν := μ3)).measurable
  have hG_bd (n : ℕ) (s : ℝ) (hs : s ∈ Icc 0 T) : 0 ≤ G n s ∧ G n s ≤ 8 * Real.pi * Mf * Mu :=
    cmpIntegrand_integral_bounds (hf_sl s) (hu_sl s) (hf_nn s hs) (hf_L12' s hs)
      (hu_L12' s hs) (δ n)
  have hle_G (n : ℕ) : (∫ v, posPartSmooth (δ n) (u t v)) ≤ ∫ s in Icc 0 t, G n s := by
    let F : ℝ × R3 → ℝ := fun p ↦ w p.1 p.2 * posPartSmoothDeriv (δ n) (u p.1 p.2)
    have hF_int : Integrable F ((volume.restrict (Icc 0 t)).prod volume) := hw_t.abs.mono'
      (hw_t.aestronglyMeasurable.mul ((continuous_posPartSmoothDeriv (hδ_pos n)).measurable.comp
        hu_meas).aestronglyMeasurable) (ae_of_all _ fun p ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (posPartSmoothDeriv_nonneg (hδ_pos n) _)]
        exact mul_le_of_le_one_right (abs_nonneg _) (posPartSmoothDeriv_le_one (hδ_pos n) _))
    rw [show (∫ v, posPartSmooth (δ n) (u t v)) = ∫ p, F p ∂((volume.restrict (Icc 0 t)).prod
        volume) from by
      rw [integral_prod_symm _ hF_int]; refine integral_congr_ae ?_
      filter_upwards [hw_t.prod_left_ae, hmild, hu0] with v hgv hmv hu0v
      have heq := posPartSmooth_sub_eq_integral (hδ_pos n) ht.1 hgv
        fun r hr ↦ hmv r ⟨hr.1, hr.2.trans ht.2⟩
      rw [posPartSmooth_of_nonpos hu0v, sub_zero, intervalIntegral.integral_of_le ht.1,
        ← integral_Icc_eq_integral_Ioc] at heq
      rw [heq]; exact setIntegral_congr_fun measurableSet_Icc fun s _ ↦ by dsimp [F]; ring,
      integral_prod _ hF_int]
    refine integral_mono_ae hF_int.integral_prod_left ((integrableOn_const hfin_Icc.ne
      (C := 8 * Real.pi * Mf * Mu)).mono' (hG_meas n).aestronglyMeasurable (by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        rw [Real.norm_of_nonneg (hG_bd n s ⟨hs.1, hs.2.trans ht.2⟩).1]
        exact (hG_bd n s ⟨hs.1, hs.2.trans ht.2⟩).2)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, hw_t.prod_right_ae] with s hs hws
    have hst : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    exact lemma_3_1_slice_le hα (hδ_pos n) (hf_sl s) (hu_sl s) (hf_nn s hst)
      (hf_L12' s hst).1 (hu_L12' s hst).1 hws (hu_ball s hst) (hw_le s hst)
  have hLHS_tend := tendsto_integral_of_dominated_convergence (fun v ↦ |u t v| * (1 + ‖v‖ ^ 2))
    (fun n ↦ ((continuous_posPartSmooth (hδ_pos n)).measurable.comp (hu_sl t)).aestronglyMeasurable)
    (hu_L12' t ht).1 (fun n ↦ ae_of_all _ fun v ↦ by
      rw [Function.comp_apply, Real.norm_of_nonneg (posPartSmooth_nonneg (hδ_pos n) _)]
      exact (posPartSmooth_le_max (hδ_pos n) _).trans (hmax_le _ _))
    (ae_of_all _ fun v ↦ (tendsto_posPartSmooth_nhdsGT_zero (u t v)).comp
      (tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds), Eventually.of_forall hδ_pos⟩))
  have hG_tend (s : ℝ) (hs : s ∈ Icc 0 T) : Tendsto (fun n : ℕ ↦ G n s) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = (1 / 2 : ℝ) * ∫ _ : T3, (0 : ℝ) ∂μ3 by simp]
    refine Tendsto.const_mul (1 / 2 : ℝ) (tendsto_integral_of_dominated_convergence (cmpMaj (f s)
      (u s)) (fun n ↦ (cmpIntegrand_integrable (hf_sl s) (hu_sl s) (hf_nn s hs) (hf_L12' s hs).1
        (hu_L12' s hs).1 (δ n)).aestronglyMeasurable) (cmpMaj_integrable (hf_L12' s hs).1
      (hu_L12' s hs).1) (fun n ↦ ae_of_all _ fun q ↦ by
        rw [Real.norm_eq_abs]; exact cmpIntegrand_abs_le (hf_nn s hs) (δ n) q)
      (ae_of_all _ fun q ↦ by
        by_cases hu_pos : 0 < u s q.1.1
        · obtain ⟨N, hN⟩ := exists_nat_one_div_lt hu_pos
          refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
          have hle : δ n ≤ u s q.1.1 := (one_div_le_one_div_of_le (by positivity)
            (by linarith [show (N : ℝ) ≤ n from Nat.cast_le.mpr hn])).trans hN.le
          rw [cmpIntegrand, Set.indicator_of_notMem fun h : u s q.1.1 ∈ Ioo 0 (δ n) ↦
            not_lt_of_ge hle h.2, mul_zero]
        · exact tendsto_const_nhds.congr fun n ↦ by rw [cmpIntegrand, Set.indicator_of_notMem
            fun h : u s q.1.1 ∈ Ioo 0 (δ n) ↦ hu_pos h.1, mul_zero]))
  have hRHS_tend : Tendsto (fun n : ℕ ↦ ∫ s in Icc 0 t, G n s) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence (μ := volume.restrict (Icc 0 t))
      (F := G) (f := fun _ ↦ (0 : ℝ)) (fun _ ↦ 8 * Real.pi * Mf * Mu)
      (fun n ↦ (hG_meas n).aestronglyMeasurable) (integrableOn_const hfin_Icc.ne)
      (fun n ↦ by filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
                  rw [Real.norm_of_nonneg (hG_bd n s ⟨hs.1, hs.2.trans ht.2⟩).1]
                  exact (hG_bd n s ⟨hs.1, hs.2.trans ht.2⟩).2)
      (by filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
          exact hG_tend s ⟨hs.1, hs.2.trans ht.2⟩)
  have hmax_int : Integrable (fun v ↦ max (u t v) 0) volume := (hu_L12' t ht).1.mono'
    ((hu_sl t).max measurable_const).aestronglyMeasurable
    (ae_of_all _ fun v ↦ by rw [Real.norm_of_nonneg (le_max_right _ 0)]; exact hmax_le _ _)
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ le_max_right _ 0)
    hmax_int).mp (le_antisymm (le_of_tendsto_of_tendsto' hLHS_tend hRHS_tend hle_G)
      (integral_nonneg fun _ ↦ le_max_right _ 0))] with v hv
  exact (le_max_left (u t v) 0).trans_eq hv

/-! ### 2. Carleman-Plane Quadratic Lower Bounds and Great-Circle Radon Bound -/

private lemma sphere_ne_zero (ω : S2) : ω.1 ≠ 0 :=
  fun h ↦ by have h1 := mem_sphere_zero_iff_norm.mp ω.2; simp [h] at h1

private lemma inv_norm_smul_sphere (ω : S2) : ‖ω.1‖⁻¹ • ω.1 = ω.1 :=
  by rw [mem_sphere_zero_iff_norm.mp ω.2, inv_one, one_smul]

private lemma inner_add_smul_ortho {u y : R3} (hu : ‖u‖ = 1) (hy : ⟪u, y⟫_ℝ = 0)
    (v₁ : R3) (s : ℝ) : ⟪v₁ + s • u + y - v₁, u⟫_ℝ = s := by
  rw [show v₁ + s • u + y - v₁ = s • u + y by abel, inner_add_left, inner_smul_left,
    RCLike.conj_to_real, real_inner_self_eq_norm_sq, hu, one_pow, mul_one, real_inner_comm, hy,
    add_zero]

private lemma carleman_quadratic_identity (c q : ℝ) {v₁ w vStar : R3}
    (horth : ⟪vStar - (v₁ - q • w), w⟫_ℝ = 0) : c * (‖v₁ + w‖ ^ 2 + c * ‖vStar‖ ^ 2 - ‖v₁‖ ^ 2) =
      (c + 2 * c * q - 1) * ‖w‖ ^ 2 + ‖c • vStar + w‖ ^ 2 := by
  have hinner : ⟪v₁, w⟫_ℝ = ⟪vStar, w⟫_ℝ + q * ‖w‖ ^ 2 := by
    rw [inner_sub_left, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq] at horth; linarith
  rw [norm_add_sq_real, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    inner_smul_left, RCLike.conj_to_real, hinner]; ring

/-- Quadratic Carleman-plane lower bound: for `0 < β ≤ 1` and `vStar ∈ carlemanPlane β v v₁`,
`‖v‖² + 2‖vStar‖² - ‖v₁‖² ≥ (1 / 2) ‖v₁ - v‖²`. -/
theorem carlemanPlane_quadratic_bound {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1)
    {v v₁ vStar : R3} (hv : vStar ∈ carlemanPlane β v v₁) :
    (1 / 2 : ℝ) * ‖v₁ - v‖ ^ 2 ≤ ‖v‖ ^ 2 + 2 * ‖vStar‖ ^ 2 - ‖v₁‖ ^ 2 := by
  have horth : ⟪vStar - (v₁ - (1 / β - 1) • (v - v₁)), v - v₁⟫_ℝ = 0 := by
    rw [mem_carlemanPlane_iff] at hv
    rwa [← show cPt β v v₁ = v₁ - (1 / β - 1) • (v - v₁) by rw [carlemanPoint_def]; module]
  have hid := carleman_quadratic_identity 2 (1 / β - 1) horth
  rw [show v₁ + (v - v₁) = v by abel, norm_sub_rev v v₁] at hid
  have hsq : 1 * ‖v₁ - v‖ ^ 2 ≤ (2 + 2 * 2 * (1 / β - 1) - 1) * ‖v₁ - v‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith [(one_le_div hβ₀).mpr hβ₁]) (sq_nonneg _)
  linarith [sq_nonneg ‖(2 : ℝ) • vStar + (v - v₁)‖]

/-- Sharp elastic (`β = 1`) Carleman-plane lower bound: for `vStar ∈ carlemanPlane 1 v v₁`,
`‖v‖² + (6 / 5)‖vStar‖² - ‖v₁‖² ≥ (1 / 6) ‖v₁ - v‖²`. -/
theorem carlemanPlane_quadratic_bound_elastic {v v₁ vStar : R3}
    (hv : vStar ∈ carlemanPlane 1 v v₁) :
    (1 / 6 : ℝ) * ‖v₁ - v‖ ^ 2 ≤ ‖v‖ ^ 2 + (6 / 5 : ℝ) * ‖vStar‖ ^ 2 - ‖v₁‖ ^ 2 := by
  have horth : ⟪vStar - (v₁ - (0 : ℝ) • (v - v₁)), v - v₁⟫_ℝ = 0 := by
    rw [mem_carlemanPlane_iff, carlemanPoint_one] at hv; simpa only [zero_smul, sub_zero] using hv
  have hid := carleman_quadratic_identity (6 / 5 : ℝ) 0 horth
  rw [show v₁ + (v - v₁) = v by abel, norm_sub_rev v v₁] at hid
  linarith [sq_nonneg ‖(6 / 5 : ℝ) • vStar + (v - v₁)‖]

/-- Shifted Carleman-plane `6 / 5` quadratic coercivity bound holding for all `0 < β ≤ 1`:
`(1 / 6) ‖v₁ - v‖² ≤ ‖v‖² + (6 / 5) ‖vStar‖² - ‖v₁‖²` for `vStar ∈ carlemanPlane β v v₁`. -/
theorem carlemanPlane_quadratic_bound_six_fifths {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1)
    {v v₁ vStar : R3} (hv : vStar ∈ carlemanPlane β v v₁) :
    (1 / 6 : ℝ) * ‖v₁ - v‖ ^ 2 ≤ ‖v‖ ^ 2 + (6 / 5 : ℝ) * ‖vStar‖ ^ 2 - ‖v₁‖ ^ 2 := by
  have horth : ⟪vStar - (v₁ - (1 / β - 1) • (v - v₁)), v - v₁⟫_ℝ = 0 := by
    rw [mem_carlemanPlane_iff] at hv
    rwa [← show cPt β v v₁ = v₁ - (1 / β - 1) • (v - v₁) by rw [carlemanPoint_def]; module]
  have hid := carleman_quadratic_identity (6 / 5 : ℝ) (1 / β - 1) horth
  rw [show v₁ + (v - v₁) = v by abel, norm_sub_rev v v₁] at hid
  have hsq : (1 / 5 : ℝ) * ‖v₁ - v‖ ^ 2 ≤
      (6 / 5 + 2 * (6 / 5) * (1 / β - 1) - 1) * ‖v₁ - v‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith [(one_le_div hβ₀).mpr hβ₁]) (sq_nonneg _)
  linarith [sq_nonneg ‖(6 / 5 : ℝ) • vStar + (v - v₁)‖]

/-- Measurability of the affine-plane `lintegral` `a ↦ ∫⁻ x, H x ∂planeMeasure (P a) (u a)`
when `P, u` are measurable and `u a ≠ 0` everywhere. -/
theorem measurable_planeLIntegral_of_ne {α : Type*} [MeasurableSpace α]
    {P u : α → R3} (hP : Measurable P) (hu : Measurable u) (hne : ∀ a, u a ≠ 0)
    {H : R3 → ℝ≥0∞} (hH : Measurable H) : Measurable fun a ↦ ∫⁻ x, H x ∂pMeas (P a) (u a) := by
  let uhat : α → R3 := fun a ↦ ‖u a‖⁻¹ • u a; have huhat : Measurable uhat := hu.norm.inv.smul hu
  let K : α × R3 → ℝ≥0∞ := fun p ↦ if |⟪p.2 - P p.1, uhat p.1⟫_ℝ| < 1 / 2 then
    H (p.2 - ⟪p.2 - P p.1, uhat p.1⟫_ℝ • uhat p.1) else 0
  have hin : Measurable fun p : α × R3 ↦ ⟪p.2 - P p.1, uhat p.1⟫_ℝ := (continuous_fst.inner
    continuous_snd).measurable.comp ((measurable_snd.sub (hP.comp measurable_fst)).prodMk
    (huhat.comp measurable_fst))
  have hK : Measurable K := Measurable.ite
    ((isOpen_lt continuous_abs continuous_const).measurableSet.preimage hin)
    (hH.comp (measurable_snd.sub (hin.smul (huhat.comp measurable_fst)))) measurable_const
  rw [show (fun a ↦ ∫⁻ x, H x ∂pMeas (P a) (u a)) = fun a ↦ ∫⁻ x : R3, K (a, x) from
    funext fun a ↦ by
      have ha1 : ‖uhat a‖ = 1 := norm_smul_inv_norm (hne a)
      have hKa : Measurable fun x : R3 ↦ K (a, x) := hK.comp (measurable_const.prodMk measurable_id)
      rw [eq_comm, lintegral_eq_lintegral_planeMeasure (P := P a) (hne a) hKa]
      have hsl (s : ℝ) : (∫⁻ x, K (a, x) ∂pMeas (P a + s • uhat a) (u a)) =
          (Ioo (-(1 / 2) : ℝ) (1 / 2)).indicator (fun _ ↦ ∫⁻ x, H x ∂pMeas (P a) (u a)) s := by
        rw [lintegral_planeMeasure, lintegral_planeMeasure]
        have hpt (y : (Submodule.span ℝ {u a})ᗮ) : K (a, P a + s • uhat a + y.1) =
            if s ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) then H (P a + y.1) else 0 := by
          have hy0 : ⟪uhat a, y.1⟫_ℝ = 0 := by rw [show uhat a = ‖u a‖⁻¹ • u a from rfl,
            inner_smul_left, RCLike.conj_to_real,
            Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.2, mul_zero]
          dsimp only [K]; simp only [inner_add_smul_ortho ha1 hy0 (P a) s,
            show P a + s • uhat a + y.1 - s • uhat a = P a + y.1 by abel, abs_lt, mem_Ioo]
        simp_rw [hpt, Set.indicator_apply]; split_ifs <;> [rfl; exact lintegral_zero]
      rw [lintegral_congr hsl, lintegral_indicator measurableSet_Ioo, setLIntegral_const,
        Real.volume_Ioo, show (1 / 2 : ℝ) - -(1 / 2) = 1 by ring, ENNReal.ofReal_one, mul_one]]
  exact hK.lintegral_prod_right'

private lemma measurable_lintegral_planeMeasure_shift (v₁ : R3) (s : ℝ) {H : R3 → ℝ≥0∞}
    (hH : Measurable H) : Measurable fun ω : S2 ↦ ∫⁻ x, H x ∂pMeas (v₁ + s • ω.1) ω.1 :=
  measurable_planeLIntegral_of_ne
    (by fun_prop : Continuous fun ω : S2 ↦ v₁ + s • ω.1).measurable
    continuous_subtype_val.measurable sphere_ne_zero hH

private lemma planeGaussianApprox_shift_eq {j : ℝ} (hj : 0 ≤ j) (v₁ : R3) (s : ℝ) (ω : S2)
    (x : R3) : planeGaussianApprox j (v₁ + s • ω.1) ω.1 x =
      Real.sqrt (j / Real.pi) * Real.exp (-j * |⟪x - (v₁ + s • ω.1), ω.1⟫_ℝ| ^ 2) := by
  rw [planeGaussianApprox_def, planeDist_eq_abs_inner (sphere_ne_zero ω) x,
    inv_norm_smul_sphere, mul_pow, Real.sq_sqrt hj, sq_abs]; ring_nf

private lemma continuous_planeGaussianApprox_shift_prod (v₁ : R3) (s : ℝ) {j : ℝ} (hj : 0 ≤ j) :
    Continuous fun p : S2 × R3 ↦ planeGaussianApprox j (v₁ + s • p.1.1) p.1.1 p.2 := by
  rw [show (fun p : S2 × R3 ↦ planeGaussianApprox j (v₁ + s • p.1.1) p.1.1 p.2) = fun p ↦
      Real.sqrt (j / Real.pi) * Real.exp (-j * |⟪p.2 - (v₁ + s • p.1.1), p.1.1⟫_ℝ| ^ 2) from
    funext fun p ↦ planeGaussianApprox_shift_eq hj v₁ s p.1 p.2]
  fun_prop

private lemma integral_sphereThree_planeGaussianApprox_shift_le {j : ℝ} (hj : 0 < j) (v₁ : R3)
    (s : ℝ) {x : R3} (hx : x ≠ v₁) :
    (∫ ω : S2, planeGaussianApprox j (v₁ + s • ω.1) ω.1 x ∂μS) ≤ 2 * Real.pi * ‖x - v₁‖⁻¹ := by
  let r : ℝ := ‖x - v₁‖; have hr : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  let u : sphere (0 : R3) 1 :=
    ⟨r⁻¹ • (x - v₁), mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (sub_ne_zero.mpr hx))⟩
  let φ : ℝ → ℝ := fun t ↦ Real.sqrt (j / Real.pi) * Real.exp (-j * (r * t - s) ^ 2)
  have hcongr : (fun ω : S2 ↦ planeGaussianApprox j (v₁ + s • ω.1) ω.1 x) =
      fun ω : sphere (0 : R3) 1 ↦ φ ⟪u.1, ω.1⟫_ℝ := funext fun ω ↦ by
    have hux : x - v₁ = r • u.1 := by simp [u, r, smul_smul, hr.ne']
    have hω_in : ⟪s • ω.1, ω.1⟫_ℝ = s := by
      rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
        mem_sphere_zero_iff_norm.mp ω.2, one_pow, mul_one]
    have hinn : ⟪x - (v₁ + s • ω.1), ω.1⟫_ℝ = r * ⟪u.1, ω.1⟫_ℝ - s := by
      rw [show x - (v₁ + s • ω.1) = (x - v₁) - s • ω.1 by abel, inner_sub_left, hω_in, hux,
        inner_smul_left, RCLike.conj_to_real]
    rw [planeGaussianApprox_shift_eq hj.le v₁ s ω x, hinn, sq_abs]
  rw [sphereMeasure_def, hcongr, MvPolynomial.integral_toSphere_comp_inner_fin_three u
    ((by dsimp [φ]; fun_prop : Continuous φ).intervalIntegrable (-1) 1),
    intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  let ψ : ℝ → ℝ := fun y ↦ Real.sqrt (j / Real.pi) * Real.exp (-(j * r ^ 2) * y ^ 2)
  have hψ_int : Integrable ψ volume :=
    (integrable_exp_neg_mul_sq (b := j * r ^ 2) (by positivity)).const_mul _
  have hφ_eq : φ = fun t ↦ ψ (t - s / r) := funext fun t ↦ by
    dsimp only [φ, ψ]; congr 2; field_simp [hr.ne']
  have hφ_int : Integrable φ volume := hφ_eq ▸ hψ_int.comp_sub_right (s / r)
  have hle : (∫ t in Ioc (-1 : ℝ) 1, φ t) ≤ ∫ t : ℝ, φ t :=
    setIntegral_le_integral hφ_int (ae_of_all _ fun _ ↦ by dsimp [φ]; positivity)
  have heval : (∫ t : ℝ, φ t) = r⁻¹ := by
    rw [hφ_eq, integral_sub_right_eq_self ψ (s / r)]
    dsimp only [ψ]; rw [integral_const_mul, integral_gaussian (j * r ^ 2),
      ← Real.sqrt_mul (div_nonneg hj.le Real.pi_pos.le), show (j / Real.pi) * (Real.pi /
        (j * r ^ 2)) = (r⁻¹) ^ 2 by field_simp [hj.ne', Real.pi_pos.ne', hr.ne'],
      Real.sqrt_sq (inv_nonneg.mpr hr.le)]
  nlinarith [Real.pi_pos]

private lemma compactSupport_rpow_bound {g : R3 → ℝ} (hg_cont : Continuous g)
    (hg_supp : HasCompactSupport g) : ∃ M ≥ 0, ∃ R ≥ 1, ∃ C ≥ 0, (∀ x, g x ≤ M) ∧
      (∀ {x}, R ≤ ‖x‖ → g x = 0) ∧ ∀ x, g x ≤ C * (1 + ‖x‖ ^ 2) ^ (-(3 : ℝ) / 2) := by classical
  obtain ⟨M₀, hM₀⟩ := hg_supp.isCompact.exists_bound_of_continuousOn hg_cont.continuousOn
  obtain ⟨R₀, hR₀⟩ := hg_supp.isCompact.isBounded.subset_ball (0 : R3)
  let M : ℝ := max M₀ 0; let R : ℝ := max R₀ 1; have hM_nn : 0 ≤ M := le_max_right _ _
  have hg_M (x : R3) : g x ≤ M := if hx : x ∈ tsupport g then
      ((Real.norm_eq_abs (g x) ▸ le_abs_self _).trans (hM₀ x hx)).trans (le_max_left _ _)
    else (image_eq_zero_of_notMem_tsupport hx).trans_le hM_nn
  have hg_0 {x : R3} (hx : R ≤ ‖x‖) : g x = 0 := image_eq_zero_of_notMem_tsupport fun hxt ↦ by
    have hmem := hR₀ hxt; rw [mem_ball_zero_iff] at hmem; linarith [le_max_left R₀ 1]
  refine ⟨M, hM_nn, R, le_max_right _ _, M * (1 + R ^ 2) ^ ((3 : ℝ) / 2), by positivity, hg_M,
    hg_0, fun x ↦ ?_⟩; rcases lt_or_ge ‖x‖ R with hx | hx
  · have h1 : (1 + ‖x‖ ^ 2) ^ ((3 : ℝ) / 2) ≤ (1 + R ^ 2) ^ ((3 : ℝ) / 2) :=
      Real.rpow_le_rpow (by positivity) (by nlinarith [norm_nonneg x]) (by norm_num)
    exact (hg_M x).trans <| (le_mul_of_one_le_right hM_nn ((one_le_div (by positivity)).mpr h1))
      |>.trans_eq (by rw [show (-(3 : ℝ) / 2) = -(3 / 2 : ℝ) by ring, Real.rpow_neg (by positivity),
        div_eq_mul_inv]; ring)
  · rw [hg_0 hx]; positivity

private lemma lintegral_sphereThree_planeMeasure_shift_le_of_compactSupport (v₁ : R3) (s : ℝ)
    {g : R3 → ℝ} (hg_cont : Continuous g) (hg_supp : HasCompactSupport g) (hg_nn : ∀ x, 0 ≤ g x) :
    ∫⁻ ω : S2, (∫⁻ x, ofR (g x) ∂pMeas (v₁ + s • ω.1) ω.1) ∂μS ≤
      ofR (2 * Real.pi) * ∫⁻ x, ofR (g x) * ofR ‖x - v₁‖⁻¹ := by
  obtain ⟨M, _, R, _, C, _, hg_le_M, hg_zero, hg_rpow⟩ := compactSupport_rpow_bound hg_cont hg_supp
  have hg_int (ω : S2) (u : ℝ) : Integrable g (pMeas (v₁ + (s + u) • ω.1) ω.1) :=
    ((integrable_rpow_neg_planeMeasure (P := v₁ + (s + u) • ω.1) (sphere_ne_zero ω) (s := 3)
      (by norm_num)).const_mul C).mono' hg_cont.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (hg_nn x)]; exact hg_rpow x)
  have hint_j (j : ℕ) (ω : S2) :
      Integrable (fun x : R3 ↦ g x * planeGaussianApprox (j : ℝ) (v₁ + s • ω.1) ω.1 x) volume :=
    (hg_cont.mul ((continuous_planeGaussianApprox_shift_prod v₁ s (Nat.cast_nonneg j)).comp
      (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport hg_supp.mul_right
  have hlim_ω (ω : S2) : Tendsto (fun n : ℕ ↦
      ∫ x : R3, g x * planeGaussianApprox ((n + 1 : ℕ) : ℝ) (v₁ + s • ω.1) ω.1 x)
        atTop (𝓝 (∫ x, g x ∂pMeas (v₁ + s • ω.1) ω.1)) := by
    let φ : ℝ → ℝ := fun u ↦ ∫ x, g x ∂pMeas (v₁ + (s + u) • ω.1) ω.1
    have hφ_bdd (u : ℝ) : |φ u| ≤ C * (2 * Real.pi) := by
      rw [abs_of_nonneg (integral_nonneg hg_nn)]
      have h2 := integral_rpow_neg_planeMeasure_le (P := v₁ + (s + u) • ω.1) (sphere_ne_zero ω)
        (s := 3) (by norm_num); rw [show (3 : ℝ) - 2 = 1 by norm_num, div_one] at h2
      exact (integral_mono (hg_int ω u) ((integrable_rpow_neg_planeMeasure
        (P := v₁ + (s + u) • ω.1) (sphere_ne_zero ω) (s := 3) (by norm_num)).const_mul C)
          hg_rpow).trans
        (by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left h2 (by positivity))
    have hφ_cont : Continuous φ := by
      rw [continuous_iff_continuousAt]; intro u₀; let K := (Submodule.span ℝ {ω.1})ᗮ
      rw [show φ = fun u ↦ ∫ y : K, g (v₁ + (s + u) • ω.1 + y.1) from
        funext fun u ↦ integral_planeMeasure (v₁ + (s + u) • ω.1) ω.1 g]
      refine continuousAt_of_dominated (Eventually.of_forall fun u ↦ (hg_cont.comp
          (continuous_const.add continuous_subtype_val)).aestronglyMeasurable) ?_
        ((integrableOn_const (C := M) (isCompact_closedBall (0 : K)
          (R + ‖v₁‖ + |s| + |u₀| + 1)).measure_lt_top.ne).integrable_indicator
          isClosed_closedBall.measurableSet) (ae_of_all _ fun y ↦ hg_cont.continuousAt.comp
          (by fun_prop)); filter_upwards [Metric.ball_mem_nhds u₀ zero_lt_one] with u hu
      refine ae_of_all _ fun y ↦ ?_; rw [Real.norm_of_nonneg (hg_nn _)]
      by_cases hy : y ∈ closedBall (0 : K) (R + ‖v₁‖ + |s| + |u₀| + 1)
      · rw [Set.indicator_of_mem hy]; exact hg_le_M _
      · rw [Set.indicator_of_notMem hy, hg_zero]; rw [mem_closedBall_zero_iff, not_le] at hy
        rw [mem_ball, Real.dist_eq] at hu
        have hu1 : |u| ≤ |u₀| + 1 := by linarith [(abs_sub_abs_le_abs_sub u u₀).trans hu.le]
        have hsu : |s + u| ≤ |s| + |u₀| + 1 := by linarith [abs_add_le s u]
        have hω : ‖(s + u) • ω.1‖ = |s + u| := by
          rw [norm_smul, Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp ω.2, mul_one]
        have hy1 : ‖y.1‖ ≤ ‖v₁ + (s + u) • ω.1 + y.1‖ + ‖v₁‖ + |s + u| := by
          have hsub := norm_sub_le (v₁ + (s + u) • ω.1 + y.1) (v₁ + (s + u) • ω.1)
          rw [add_sub_cancel_left] at hsub; linarith [norm_add_le v₁ ((s + u) • ω.1), hω]
        change R + ‖v₁‖ + |s| + |u₀| + 1 < ‖y.1‖ at hy; linarith
    have hsplit (j : ℕ) : (∫ x : R3, g x * planeGaussianApprox (j : ℝ) (v₁ + s • ω.1) ω.1 x) =
        ∫ u : ℝ, Real.sqrt ((j : ℝ) / Real.pi) * Real.exp (-(j : ℝ) * u ^ 2) * φ u := by
      rw [integral_eq_integral_planeMeasure (P := v₁ + s • ω.1) (sphere_ne_zero ω) (hint_j j ω),
        inv_norm_smul_sphere]; refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      have hshift : v₁ + s • ω.1 + u • ω.1 = v₁ + (s + u) • ω.1 := by rw [add_smul, add_assoc]
      dsimp only [φ]; rw [integral_planeMeasure, integral_planeMeasure, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_); dsimp only
      rw [planeGaussianApprox_shift_eq (Nat.cast_nonneg j) v₁ s ω, inner_add_smul_ortho
        (mem_sphere_zero_iff_norm.mp ω.2) (Submodule.mem_orthogonal_singleton_iff_inner_right.mp
        y.2) (v₁ + s • ω.1) u, sq_abs, hshift]; ring
    have htend := (tendsto_integral_mul_gaussian_nat_atTop hφ_cont.measurable hφ_bdd
      hφ_cont.continuousAt).comp (tendsto_add_atTop_nat 1)
    rw [show φ 0 = ∫ x, g x ∂pMeas (v₁ + s • ω.1) ω.1 by dsimp only [φ]; simp] at htend
    exact htend.congr' (eventually_atTop.mpr ⟨0, fun n _ ↦ (hsplit (n + 1)).symm⟩)
  let F : ℕ → S2 → ℝ≥0∞ := fun n ω ↦
    ofR (∫ x : R3, g x * planeGaussianApprox ((n + 1 : ℕ) : ℝ) (v₁ + s • ω.1) ω.1 x)
  have hF_meas (n : ℕ) : Measurable (F n) := by
    have : SFinite (volume : Measure R3) := inferInstance
    exact ENNReal.measurable_ofReal.comp (((hg_cont.comp continuous_snd).mul
      (continuous_planeGaussianApprox_shift_prod v₁ s (by positivity))).stronglyMeasurable
      |>.integral_prod_right' (ν := volume)).measurable
  have hlim_ofReal (ω : S2) :
      (∫⁻ x, ofR (g x) ∂pMeas (v₁ + s • ω.1) ω.1) = liminf (fun n ↦ F n ω) atTop := by
    have h0 := hg_int ω 0; simp only [add_zero] at h0
    rw [← ofReal_integral_eq_lintegral_ofReal h0 (ae_of_all _ hg_nn)]
    exact ((ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hlim_ω ω)).liminf_eq).symm
  refine (by simp_rw [hlim_ofReal]; exact lintegral_liminf_le hF_meas :
      (∫⁻ ω : S2, ∫⁻ x, ofR (g x) ∂pMeas (v₁ + s • ω.1) ω.1 ∂μS) ≤
        liminf (fun n ↦ ∫⁻ ω : S2, F n ω ∂μS) atTop).trans
    (liminf_le_of_frequently_le' (Eventually.of_forall fun n ↦ ?_).frequently)
  let j : ℝ := ((n + 1 : ℕ) : ℝ); have hj : 0 < j := by positivity
  have hswap : (∫⁻ ω : S2, F n ω ∂μS) = ∫⁻ x : R3, ofR (g x) *
      ∫⁻ ω : S2, ofR (planeGaussianApprox j (v₁ + s • ω.1) ω.1 x) ∂μS := by
    have hKm : Measurable fun p : S2 × R3 ↦
        ofR (g p.2 * planeGaussianApprox j (v₁ + s • p.1.1) p.1.1 p.2) :=
      ENNReal.measurable_ofReal.comp ((hg_cont.comp continuous_snd).mul
        (continuous_planeGaussianApprox_shift_prod v₁ s hj.le)).measurable
    have hFn (ω : S2) : F n ω =
        ∫⁻ x : R3, ofR (g x * planeGaussianApprox j (v₁ + s • ω.1) ω.1 x) :=
      ofReal_integral_eq_lintegral_ofReal (hint_j (n + 1) ω) (ae_of_all _ fun x ↦ by
        dsimp only; rw [planeGaussianApprox_shift_eq hj.le]
        exact mul_nonneg (hg_nn x) (by positivity))
    simp_rw [hFn]; rw [lintegral_lintegral_swap hKm.aemeasurable]; exact lintegral_congr fun x ↦ by
      simp_rw [ENNReal.ofReal_mul (hg_nn x)]; exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  rw [hswap, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; refine lintegral_mono_ae ?_
  filter_upwards [show ∀ᵐ x : R3 ∂volume, x ≠ v₁ by
    rw [ae_iff, show {x : R3 | ¬ x ≠ v₁} = {v₁} by ext x; simp]; simp] with x hx
  have hω_int : Integrable (fun ω : S2 ↦ planeGaussianApprox j (v₁ + s • ω.1) ω.1 x) μS :=
    ((continuous_planeGaussianApprox_shift_prod v₁ s hj.le).comp (continuous_id.prodMk
      continuous_const)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← ofReal_integral_eq_lintegral_ofReal hω_int (ae_of_all _ fun ω ↦ by
    dsimp only; rw [planeGaussianApprox_shift_eq hj.le]; positivity)]
  exact (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal
    (integral_sphereThree_planeGaussianApprox_shift_le hj v₁ s hx)) zero_le).trans_eq
    (by rw [ENNReal.ofReal_mul (by positivity), mul_left_comm])

private lemma lintegral_sphereThree_planeMeasure_shift_le_isOpen (v₁ : R3) (s : ℝ) {U : Set R3}
    (hU : IsOpen U) :
    ∫⁻ ω : S2, pMeas (v₁ + s • ω.1) ω.1 U ∂μS ≤ ofR (2 * Real.pi) * ∫⁻ x in U, ofR ‖x - v₁‖⁻¹ := by
  let d : R3 → ℝ := if U = Set.univ then fun _ ↦ 1 else fun x ↦ Metric.infDist x Uᶜ
  have hd : Continuous d ∧ (∀ x, 0 ≤ d x) ∧ (∀ x, 0 < d x ↔ x ∈ U) := by
    by_cases h : U = Set.univ
    · subst h; simp [d, continuous_const]
    · have hne : Uᶜ.Nonempty := Set.nonempty_iff_ne_empty.mpr fun hc ↦
        h (Set.eq_univ_iff_forall.mpr fun z ↦ by rw [← Set.notMem_compl_iff, hc]; simp)
      simp [d, h, Metric.continuous_infDist_pt Uᶜ, Metric.infDist_nonneg,
        ← Metric.infDist_pos_iff_notMem_closure hne, hU.isClosed_compl.closure_eq]
  let g : ℕ → R3 → ℝ := fun n x ↦ max 0 (min 1 ((n + 1 : ℝ) - ‖x‖)) * min 1 ((n + 1 : ℝ) * d x)
  have hg_cont (n : ℕ) : Continuous (g n) := (continuous_const.max (continuous_const.min
    (continuous_const.sub continuous_norm))).mul (continuous_const.min (continuous_const.mul hd.1))
  have hg_supp (n : ℕ) : HasCompactSupport (g n) := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : R3) (n + 1)) fun x hx ↦ by
      rw [mem_closedBall_zero_iff]; by_contra hlt; push Not at hlt; apply hx; dsimp only [g]
      rw [max_eq_left ((min_le_right 1 _).trans (by linarith)), zero_mul]
  have hg_nn (n : ℕ) (x : R3) : 0 ≤ g n x :=
    mul_nonneg (le_max_left _ _) (le_min zero_le_one (mul_nonneg (by positivity) (hd.2.1 x)))
  have hg_mono : Monotone g := fun m n hmn x ↦ mul_le_mul (max_le_max_left 0 (min_le_min_left 1
    (by linarith [show (m : ℝ) ≤ n from Nat.cast_le.mpr hmn]))) (min_le_min_left 1
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hmn) (hd.2.1 x)))
    (le_min zero_le_one (mul_nonneg (by positivity) (hd.2.1 x))) (le_max_left _ _)
  have hsup (x : R3) : (⨆ n : ℕ, ofR (g n x)) = U.indicator (1 : R3 → ℝ≥0∞) x := by
    by_cases hx : x ∈ U
    · rw [Set.indicator_of_mem hx, Pi.one_apply]; have hdx : 0 < d x := (hd.2.2 x).mpr hx
      obtain ⟨N₁, hN₁⟩ := exists_nat_ge ‖x‖; obtain ⟨N₂, hN₂⟩ := exists_nat_ge (1 / d x)
      refine le_antisymm (iSup_le fun n ↦ ENNReal.ofReal_le_one.mpr ((mul_le_mul (max_le
        zero_le_one (min_le_left _ _)) (min_le_left _ _) (by positivity) zero_le_one).trans_eq
        (mul_one 1))) (le_iSup_of_le (max N₁ N₂) (le_of_eq ?_))
      have h2 : (1 : ℝ) ≤ ((max N₁ N₂ : ℕ) + 1 : ℝ) * d x := by
        have := (div_le_iff₀ hdx).mp (hN₂.trans (Nat.cast_le.mpr (le_max_right N₁ N₂))); linarith
      dsimp only [g]; rw [min_eq_left (by linarith [hN₁.trans (Nat.cast_le.mpr (le_max_left N₁
        N₂))] : (1 : ℝ) ≤ ((max N₁ N₂ : ℕ) + 1 : ℝ) - ‖x‖), max_eq_right zero_le_one,
        min_eq_left h2, mul_one, ENNReal.ofReal_one]
    · rw [Set.indicator_of_notMem hx]
      simp [g, le_antisymm (not_lt.mp ((hd.2.2 x).not.mpr hx)) (hd.2.1 x)]
  have h_meas_g (n : ℕ) : Measurable fun x : R3 ↦ ofR (g n x) :=
    ENNReal.measurable_ofReal.comp (hg_cont n).measurable
  have h_sup_LHS : (∫⁻ ω : S2, pMeas (v₁ + s • ω.1) ω.1 U ∂μS) =
      ⨆ n : ℕ, ∫⁻ ω : S2, (∫⁻ x, ofR (g n x) ∂pMeas (v₁ + s • ω.1) ω.1) ∂μS := by
    simp_rw [← lintegral_indicator_one hU.measurableSet, show U.indicator (1 : R3 → ℝ≥0∞) =
      fun x ↦ ⨆ n, ofR (g n x) from funext fun x ↦ (hsup x).symm, fun ω ↦ lintegral_iSup h_meas_g
      (fun _ _ h x ↦ ENNReal.ofReal_le_ofReal (hg_mono h x))]
    exact lintegral_iSup (fun n ↦ measurable_lintegral_planeMeasure_shift v₁ s (h_meas_g n))
      fun _ _ h _ ↦ lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (hg_mono h x)
  have hinv_meas : Measurable fun x : R3 ↦ ofR ‖x - v₁‖⁻¹ :=
    ENNReal.measurable_ofReal.comp (continuous_id.sub continuous_const).norm.measurable.inv
  have h_sup_RHS : (∫⁻ x in U, ofR ‖x - v₁‖⁻¹) = ⨆ n : ℕ, ∫⁻ x, ofR (g n x) * ofR ‖x - v₁‖⁻¹ := by
    rw [← lintegral_indicator hU.measurableSet, ← lintegral_iSup (f := fun n x ↦ ofR (g n x) *
      ofR ‖x - v₁‖⁻¹) (fun n ↦ (h_meas_g n).mul hinv_meas) (fun _ _ h x ↦
      mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hg_mono h x)) zero_le)]
    exact lintegral_congr fun x ↦ by
      rw [← ENNReal.iSup_mul, hsup x]; by_cases hx : x ∈ U <;> simp [hx]
  rw [h_sup_LHS, h_sup_RHS, ENNReal.mul_iSup]; exact iSup_mono fun n ↦
    lintegral_sphereThree_planeMeasure_shift_le_of_compactSupport v₁ s (hg_cont n) (hg_supp n)
      (hg_nn n)

private lemma lintegral_sphereThree_planeMeasure_shift_le_measurableSet (v₁ : R3) (s : ℝ)
    {S : Set R3} (hS : MeasurableSet S) :
    ∫⁻ ω : S2, pMeas (v₁ + s • ω.1) ω.1 S ∂μS ≤ ofR (2 * Real.pi) * ∫⁻ x in S, ofR ‖x - v₁‖⁻¹ := by
  let w : R3 → ℝ≥0∞ := fun x ↦ ofR ‖x - v₁‖⁻¹; let ν : Measure R3 := volume.withDensity w
  have hν_apply {A : Set R3} (hA : MeasurableSet A) : ν A = ∫⁻ x in A, w x := withDensity_apply w hA
  have hν_fin : IsLocallyFiniteMeasure ν := by
    refine ⟨fun x₀ ↦ ⟨ball x₀ 1, ball_mem_nhds x₀ zero_lt_one, ?_⟩⟩; let R : ℝ := ‖x₀ - v₁‖ + 1
    have hsub : ball x₀ 1 ⊆ ball v₁ R := fun y hy ↦ by
      rw [mem_ball, dist_eq_norm] at hy ⊢
      rw [show y - v₁ = (y - x₀) + (x₀ - v₁) by abel]; linarith [norm_add_le (y - x₀) (x₀ - v₁)]
    refine lt_of_le_of_lt (measure_mono hsub) ?_; rw [hν_apply measurableSet_ball]
    obtain ⟨hint, _⟩ := integrableOn_and_setIntegral_ball_inv_norm_sub v₁ (by positivity : 0 ≤ R)
    rw [show (∫⁻ x in ball v₁ R, w x) = ∫⁻ x in ball v₁ R, ‖‖v₁ - x‖⁻¹‖ₑ from
      setLIntegral_congr_fun measurableSet_ball fun x _ ↦ by dsimp only [w]; rw
        [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), norm_sub_rev]]
    exact hint.2
  have hν_reg : ν.WeaklyRegular :=
    @Measure.WeaklyRegular.of_pseudoMetrizableSpace_secondCountable_of_locallyFinite
      R3 _ _ _ _ _ ν hν_fin; rw [← hν_apply hS]; rcases eq_or_ne (ν S) ⊤ with htop | hfin
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']; exact le_top
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    let δ : ℝ≥0∞ := (ε : ℝ≥0∞) / ofR (2 * Real.pi)
    have hδ0 : δ ≠ 0 := (ENNReal.div_pos (ENNReal.coe_ne_zero.mpr hε.ne') ENNReal.ofReal_ne_top).ne'
    obtain ⟨U, hSU, hU, hU_lt⟩ := @Set.exists_isOpen_lt_add R3 _ ν _ hν_reg.toOuterRegular
      S hfin δ hδ0; refine (lintegral_mono fun ω ↦ measure_mono hSU).trans
      (((lintegral_sphereThree_planeMeasure_shift_le_isOpen v₁ s hU).trans
        (mul_le_mul_of_nonneg_left ((hν_apply hU.measurableSet).symm ▸ hU_lt.le) zero_le)).trans ?_)
    rw [mul_add, ENNReal.mul_div_cancel (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      ENNReal.ofReal_ne_top]

/-- **Shifted great-circle Radon bound on `UnitSphere 3`**: averaging the shifted hyperplane
measure `planeMeasure (v₁ + s • ω) ω` over unit normals `ω ∈ S²` is bounded pointwise by
`2π ‖x - v₁‖⁻¹` times Lebesgue measure on `ℝ³`, uniformly in `s : ℝ`. -/
theorem lintegral_sphereThree_planeMeasure_shift_le (v₁ : R3) (s : ℝ) {H : R3 → ℝ≥0∞}
    (hH : Measurable H) :
    ∫⁻ ω : S2, (∫⁻ x, H x ∂pMeas (v₁ + s • ω.1) ω.1) ∂μS ≤
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ x, H x * ENNReal.ofReal ‖x - v₁‖⁻¹ ∂volume := by
  have hinv_meas : Measurable fun y : R3 ↦ ofR ‖y - v₁‖⁻¹ :=
    ENNReal.measurable_ofReal.comp (continuous_id.sub continuous_const).norm.measurable.inv
  have h_sf (sf : SimpleFunc R3 ℝ≥0∞) :
      ∫⁻ ω : S2, (∫⁻ x, (sf x : ℝ≥0∞) ∂pMeas (v₁ + s • ω.1) ω.1) ∂μS ≤
        ofR (2 * Real.pi) * ∫⁻ x, (sf x : ℝ≥0∞) * ofR ‖x - v₁‖⁻¹ := by
    have hRHS_eq : (∫⁻ x, (sf x : ℝ≥0∞) * ofR ‖x - v₁‖⁻¹ ∂volume) =
        ∑ c ∈ sf.range, c * ∫⁻ x in sf ⁻¹' {c}, ofR ‖x - v₁‖⁻¹ := by
      rw [show (fun x : R3 ↦ (sf x : ℝ≥0∞) * ofR ‖x - v₁‖⁻¹) = fun x ↦ ∑ c ∈ sf.range,
          c * (sf ⁻¹' {c}).indicator (fun y ↦ ofR ‖y - v₁‖⁻¹) x from funext fun x ↦ by
        rw [Finset.sum_eq_single (sf x) (fun c _ hne ↦ by rw [Set.indicator_of_notMem
          (fun hm ↦ hne (Set.mem_singleton_iff.mp (Set.mem_preimage.mp hm)).symm), mul_zero])
        (fun h ↦ absurd (sf.mem_range_self x) h),
        Set.indicator_of_mem (Set.mem_preimage.mpr rfl)],
        lintegral_finsetSum' sf.range (fun c _ ↦ ((hinv_meas.indicator (sf.measurableSet_preimage
          {c})).const_mul c).aemeasurable)]
      exact Finset.sum_congr rfl fun c _ ↦ by rw [lintegral_const_mul c
        (hinv_meas.indicator (sf.measurableSet_preimage {c})),
        lintegral_indicator (sf.measurableSet_preimage {c})]
    have h_meas_c (c : ℝ≥0∞) : Measurable fun ω : S2 ↦ pMeas (v₁ + s • ω.1) ω.1 (sf ⁻¹' {c}) := by
      rw [show (fun ω : S2 ↦ pMeas (v₁ + s • ω.1) ω.1 (sf ⁻¹' {c})) = fun ω ↦
          ∫⁻ x, (sf ⁻¹' {c}).indicator (1 : R3 → ℝ≥0∞) x ∂pMeas (v₁ + s • ω.1) ω.1 from
        funext fun ω ↦ (lintegral_indicator_one (sf.measurableSet_preimage {c})).symm]
      exact measurable_lintegral_planeMeasure_shift v₁ s
        (measurable_const.indicator (sf.measurableSet_preimage {c}))
    simp_rw [show ∀ ω : S2, (∫⁻ x, (sf x : ℝ≥0∞) ∂pMeas (v₁ + s • ω.1) ω.1) = ∑ c ∈ sf.range,
      c * pMeas (v₁ + s • ω.1) ω.1 (sf ⁻¹' {c}) from fun ω ↦ by
        rw [SimpleFunc.lintegral_eq_lintegral]; rfl]
    rw [lintegral_finsetSum' sf.range (fun c _ ↦ ((h_meas_c c).const_mul c).aemeasurable),
      hRHS_eq, Finset.mul_sum]; refine Finset.sum_le_sum fun c _ ↦ ?_
    rw [lintegral_const_mul c (h_meas_c c), mul_left_comm]
    exact mul_le_mul_of_nonneg_left (lintegral_sphereThree_planeMeasure_shift_le_measurableSet v₁ s
      (sf.measurableSet_preimage {c})) zero_le
  let e := SimpleFunc.eapprox H
  have he_meas (n : ℕ) : Measurable (e n : R3 → ℝ≥0∞) := (e n).measurable
  have he_mono : Monotone fun n x ↦ (e n x : ℝ≥0∞) :=
    fun _ _ hmn x ↦ SimpleFunc.monotone_eapprox H hmn x
  have hLHS_sup : (∫⁻ ω : S2, (∫⁻ x, H x ∂pMeas (v₁ + s • ω.1) ω.1) ∂μS) =
      ⨆ n : ℕ, ∫⁻ ω : S2, (∫⁻ x, (e n x : ℝ≥0∞) ∂pMeas (v₁ + s • ω.1) ω.1) ∂μS := by
    simp_rw [show H = fun x ↦ ⨆ n, (e n x : ℝ≥0∞) from funext fun x ↦
        (SimpleFunc.iSup_eapprox_apply hH x).symm, fun ω ↦ lintegral_iSup he_meas he_mono]
    exact lintegral_iSup (fun n ↦ measurable_lintegral_planeMeasure_shift v₁ s (he_meas n))
      fun _ _ h _ ↦ lintegral_mono fun x ↦ he_mono h x
  have hRHS_sup : (∫⁻ x, H x * ofR ‖x - v₁‖⁻¹ ∂volume) =
      ⨆ n : ℕ, ∫⁻ x, (e n x : ℝ≥0∞) * ofR ‖x - v₁‖⁻¹ ∂volume := by
    rw [← lintegral_iSup (f := fun n x ↦ (e n x : ℝ≥0∞) * ofR ‖x - v₁‖⁻¹) (fun n ↦
      (he_meas n).mul hinv_meas) (fun _ _ h x ↦ mul_le_mul_of_nonneg_right (he_mono h x) zero_le)]
    exact lintegral_congr fun x ↦ by
      rw [← ENNReal.iSup_mul]; simp only [e, SimpleFunc.iSup_eapprox_apply hH x]
  rw [hLHS_sup, hRHS_sup, ENNReal.mul_iSup]; exact iSup_mono fun n ↦ h_sf (e n)

/-- **Great-circle Radon bound on `UnitSphere 3`**: averaging `planeMeasure v₁ ω` over all unit
normals `ω ∈ S²` is bounded pointwise by `2π ‖x - v₁‖⁻¹` times Lebesgue measure on `ℝ³`. -/
theorem lintegral_sphereThree_planeMeasure_le (v₁ : R3) {H : R3 → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ ω : S2, (∫⁻ x, H x ∂pMeas v₁ ω.1) ∂μS ≤
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ x, H x * ENNReal.ofReal ‖x - v₁‖⁻¹ ∂volume := by
  simpa using lintegral_sphereThree_planeMeasure_shift_le v₁ 0 hH

/-! ### 3. Maxwellian Gain-Loss Dominance -/

private lemma pi_mul_norm_le_lossFreq {f : R3 → ℝ} (hf_meas : Measurable f)
    (hf_nn : ∀ v, 0 ≤ f v) (hf_int : Integrable f volume) (hf_mass : (∫ v, f v) = 1)
    (hf_mom : ∀ i : Fin 3, (∫ v, f v * v i) = 0)
    (hf_nint : Integrable (fun v ↦ f v * ‖v‖) volume) (v₁ : R3) : Real.pi * ‖v₁‖ ≤ lossF f v₁ := by
  rcases eq_or_ne v₁ 0 with rfl | hv₁; · simpa using inelasticLossFreq_nonneg hf_nn 0
  let e : R3 := ‖v₁‖⁻¹ • v₁; have he1 : ‖e‖ = 1 := norm_smul_inv_norm hv₁
  have hve : ⟪v₁, e⟫_ℝ = ‖v₁‖ := by
    rw [inner_smul_right, real_inner_self_eq_norm_sq]; field_simp [norm_ne_zero_iff.mpr hv₁]
  have hcoord (i : Fin 3) : Integrable (fun w : R3 ↦ f w * w i) volume := hf_nint.mono'
    (hf_meas.mul (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i).measurable).aestronglyMeasurable
    (ae_of_all _ fun w ↦ by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_nn w)]
                            exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le w i) (hf_nn w))
  have hin_eq : (fun w : R3 ↦ f w * ⟪w, e⟫_ℝ) =
      fun w ↦ (e 0 * (f w * w 0) + e 1 * (f w * w 1)) + e 2 * (f w * w 2) := funext fun w ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_three]; simp only [RCLike.inner_apply, conj_trivial]; ring
  have hin_int : Integrable (fun w : R3 ↦ f w * ⟪w, e⟫_ℝ) volume := hin_eq ▸
    ((hcoord 0).const_mul (e 0) |>.add ((hcoord 1).const_mul (e 1))).add ((hcoord 2).const_mul _)
  have hin_zero : (∫ w : R3, f w * ⟪w, e⟫_ℝ) = 0 := by
    have h01 := integral_add ((hcoord 0).const_mul (e 0)) ((hcoord 1).const_mul (e 1))
    have h012 := integral_add (((hcoord 0).const_mul (e 0)).add ((hcoord 1).const_mul (e 1)))
      ((hcoord 2).const_mul (e 2))
    dsimp only [Pi.add_apply] at h01 h012; rw [hin_eq, h012, h01]
    simp only [integral_const_mul, hf_mom, mul_zero, add_zero]
  have hLHS_eq : (fun w : R3 ↦ f w * ⟪v₁ - w, e⟫_ℝ) = fun w ↦ ‖v₁‖ * f w - f w * ⟪w, e⟫_ℝ :=
    funext fun w ↦ by rw [inner_sub_left, hve]; ring
  have hLHS_int := ((hf_int.const_mul ‖v₁‖).sub hin_int).congr
    (ae_of_all _ fun w ↦ (congr_fun hLHS_eq w).symm)
  have hRHS_int : Integrable (fun w : R3 ↦ ‖v₁ - w‖ * f w) volume :=
    ((hf_int.const_mul ‖v₁‖).add hf_nint).mono' (((continuous_const.sub
      continuous_id).norm.measurable).mul hf_meas).aestronglyMeasurable (ae_of_all _ fun w ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (hf_nn w))]; dsimp only [Pi.add_apply]
        exact (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (hf_nn w)).trans_eq (by ring))
  have hle := integral_mono hLHS_int hRHS_int fun w ↦ (mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans_eq (by rw [he1, mul_one])))
    (hf_nn w)).trans_eq (mul_comm _ _)
  rw [hLHS_eq, integral_sub (hf_int.const_mul ‖v₁‖) hin_int, integral_const_mul, hf_mass, mul_one,
    hin_zero, sub_zero] at hle
  rw [inelasticLossFreq_def]; exact mul_le_mul_of_nonneg_left hle Real.pi_pos.le

private lemma integrable_mul_norm_of_exp {a : ℝ} (ha : 0 < a) {f : R3 → ℝ}
    (hf_meas : Measurable f) (hf_nn : ∀ v, 0 ≤ f v)
    (hf_exp : Integrable (fun v ↦ f v * Real.exp (2 * a * ‖v‖ ^ 2)) volume) :
    Integrable f volume ∧ Integrable (fun v ↦ f v * ‖v‖) volume := by
  refine ⟨hf_exp.mono' hf_meas.aestronglyMeasurable (ae_of_all _ fun v ↦ by
    rw [Real.norm_of_nonneg (hf_nn v)]; exact le_mul_of_one_le_right (hf_nn v)
      (Real.one_le_exp (by positivity))), (hf_exp.const_mul (1 + (2 * a)⁻¹)).mono'
      (hf_meas.mul continuous_norm.measurable).aestronglyMeasurable (ae_of_all _ fun v ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (hf_nn v) (norm_nonneg _))]
        have h1 : ‖v‖ ≤ 1 + ‖v‖ ^ 2 := by nlinarith [sq_nonneg (‖v‖ - 1)]
        have h2 : 1 + ‖v‖ ^ 2 ≤ (1 + (2 * a)⁻¹) * (1 + 2 * a * ‖v‖ ^ 2) := by
          have : (2 * a)⁻¹ * (2 * a * ‖v‖ ^ 2) = ‖v‖ ^ 2 := by field_simp [ha.ne']
          nlinarith [inv_pos.mpr (by positivity : 0 < 2 * a), sq_nonneg ‖v‖]
        have hbd : ‖v‖ ≤ (1 + (2 * a)⁻¹) * Real.exp (2 * a * ‖v‖ ^ 2) := h1.trans (h2.trans
          (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (2 * a * ‖v‖ ^ 2)])
            (by positivity)))
        exact (mul_le_mul_of_nonneg_left hbd (hf_nn v)).trans_eq (by ring))⟩

private lemma measurable_carlemanPlane_of_add (β : ℝ) (v₁ : R3) {H : R3 → ℝ≥0∞}
    (hH : Measurable H) : Measurable fun x : R3 ↦
      if x = 0 then (0 : ℝ≥0∞) else ∫⁻ vStar, H vStar ∂pMeas (cPt β (v₁ + x) v₁) x := by
  let e₀ : R3 := EuclideanSpace.single 0 (1 : ℝ)
  have he₀ : e₀ ≠ 0 := fun h ↦ by simpa [e₀] using congr_arg (fun z : R3 ↦ z 0) h
  let u' : R3 → R3 := fun x ↦ if x = 0 then e₀ else x
  have hm := measurable_planeLIntegral_of_ne (P := fun x : R3 ↦ cPt β (v₁ + x) v₁) (u := u')
    (by simp only [carlemanPoint_def]; exact (by fun_prop :
        Continuous fun x : R3 ↦ (1 / β) • v₁ - (1 / β - 1) • (v₁ + x)).measurable)
    (Measurable.ite (measurableSet_singleton 0) measurable_const measurable_id)
    (fun x ↦ by dsimp only [u']; split_ifs with h <;> [exact he₀; exact h]) hH
  rw [show (fun x : R3 ↦ if x = 0 then (0 : ℝ≥0∞) else ∫⁻ vStar, H vStar ∂pMeas
      (cPt β (v₁ + x) v₁) x) = fun x ↦ if x = 0 then (0 : ℝ≥0∞) else ∫⁻ vStar, H vStar ∂pMeas
      (cPt β (v₁ + x) v₁) (u' x) from funext fun x ↦ by by_cases hx : x = 0 <;> simp [u', hx]]
  exact Measurable.ite (measurableSet_singleton 0) measurable_const hm

private lemma measurable_maxwellian (a b : ℝ) : Measurable fun w : R3 ↦
    Real.exp (-a * ‖w‖ ^ 2 + b) := (Real.continuous_exp.comp ((continuous_const.mul
  (continuous_norm.pow 2)).add continuous_const)).measurable

private lemma measurable_mul_exp_sq {f : R3 → ℝ} (hf : Measurable f) (c : ℝ) :
    Measurable fun v : R3 ↦ f v * Real.exp (c * ‖v‖ ^ 2) :=
  hf.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2))).measurable

/-- Polar Carleman representation of the gain lintegral against a Maxwellian `exp (-a ‖w‖² + b)`. -/
theorem inelasticGainLIntegral_maxwellian_polar {α a b : ℝ} (hα : 0 < α)
    {f : R3 → ℝ} (hf_meas : Measurable f) (v₁ : R3) :
    gainLI α (fun w ↦ ofR (f w)) (fun w ↦ ofR (Real.exp (-a * ‖w‖ ^ 2 + b))) v₁ =
      ofR (1 / restitutionBeta α ^ 2) * ∫⁻ ω : S2, (∫⁻ r in Ioi (0 : ℝ),
        ofR (r * Real.exp (-a * ‖v₁ + r • ω.1‖ ^ 2 + b)) *
          ∫⁻ vStar, ofR (f vStar) ∂pMeas (cPt (restitutionBeta α) (v₁ + r • ω.1) v₁) ω.1) ∂μS := by
  let β := restitutionBeta α; let M : R3 → ℝ := fun w ↦ Real.exp (-a * ‖w‖ ^ 2 + b)
  have hM_meas : Measurable M := measurable_maxwellian a b
  rw [inelasticGainLIntegral_eq_carleman hα hf_meas.ennreal_ofReal hM_meas.ennreal_ofReal v₁]
  congr 1; rw [← (measurePreserving_add_left (volume : Measure R3) v₁).lintegral_comp_emb
    (Homeomorph.addLeft v₁).measurableEmbedding]
  let Φ : R3 → ℝ≥0∞ := fun x ↦ ofR (M (v₁ + x)) * ofR ‖x‖⁻¹ *
    if x = 0 then 0 else ∫⁻ vStar, ofR (f vStar) ∂pMeas (cPt β (v₁ + x) v₁) x
  have hΦ_meas : Measurable Φ := ((ENNReal.measurable_ofReal.comp (hM_meas.comp
    (continuous_const.add continuous_id).measurable)).mul (ENNReal.measurable_ofReal.comp
    continuous_norm.measurable.inv)).mul (measurable_carlemanPlane_of_add β v₁
    hf_meas.ennreal_ofReal)
  rw [show (fun x : R3 ↦ ofR (M (v₁ + x)) * ofR ‖v₁ - (v₁ + x)‖⁻¹ * ∫⁻ vStar, ofR (f vStar)
      ∂pMeas (cPt β (v₁ + x) v₁) ((v₁ + x) - v₁)) = Φ from funext fun x ↦ by
    dsimp only [Φ]; rw [show v₁ - (v₁ + x) = -x by abel, norm_neg, show (v₁ + x) - v₁ = x by abel]
    by_cases hx : x = 0 <;> simp [hx]]
  have hpol := TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi (μ := volume) hΦ_meas
  rw [finrank_euclideanSpace_fin, ← sphereMeasure_def] at hpol
  change _ = ∫⁻ ω : S2, _ ∂μS; rw [hpol]
  refine lintegral_congr fun ω ↦ setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  have hr_pos : 0 < r := hr; dsimp only [Φ]
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (smul_ne_zero hr_pos.ne' (sphere_ne_zero ω))),
    planeMeasure_smul_right hr_pos.ne', norm_smul, Real.norm_of_nonneg hr_pos.le,
    mem_sphere_zero_iff_norm.mp ω.2, mul_one, ← mul_assoc, ← mul_assoc]
  congr 1; dsimp only [M]
  rw [← ENNReal.ofReal_mul (sq_nonneg r),
    ← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg r) (Real.exp_pos _).le)]
  congr 1; field_simp [hr_pos.ne']

private lemma add_orthogonal_mem_carlemanPlane (β r : ℝ) (v₁ : R3) (ω : S2)
    (y : (Submodule.span ℝ {ω.1})ᗮ) :
    cPt β (v₁ + r • ω.1) v₁ + y.1 ∈ carlemanPlane β (v₁ + r • ω.1) v₁ := by
  rw [mem_carlemanPlane_iff, add_sub_cancel_left, show v₁ + r • ω.1 - v₁ = r • ω.1 by abel,
    inner_smul_right, (real_inner_comm _ _).trans
      (Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.2), mul_zero]

private lemma carleman_maxwellian_ofReal_le {a b c₁ c₂ : ℝ} (ha : 0 ≤ a) {r : ℝ} (hr : 0 < r)
    {v₁ vStar : R3} (ω : S2) {f_val : ℝ} (hf_nn : 0 ≤ f_val)
    (hquad : c₁ * ‖v₁ - (v₁ + r • ω.1)‖ ^ 2 ≤ ‖v₁ + r • ω.1‖ ^ 2 + c₂ * ‖vStar‖ ^ 2 - ‖v₁‖ ^ 2) :
    ofR (r * Real.exp (-a * ‖v₁ + r • ω.1‖ ^ 2 + b)) * ofR f_val ≤
      ofR (Real.exp (-a * ‖v₁‖ ^ 2 + b)) * ofR (r * Real.exp (-(a * c₁) * r ^ 2)) *
        ofR (f_val * Real.exp (c₂ * a * ‖vStar‖ ^ 2)) := by
  have hnr : ‖v₁ - (v₁ + r • ω.1)‖ = r := by rw [show v₁ - (v₁ + r • ω.1) = (-r) • ω.1 by module,
    norm_smul, mem_sphere_zero_iff_norm.mp ω.2, mul_one, Real.norm_eq_abs, abs_neg, abs_of_pos hr]
  rw [hnr] at hquad; rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]; refine ENNReal.ofReal_le_ofReal ?_
  have hexp : Real.exp (-a * ‖v₁ + r • ω.1‖ ^ 2 + b) = Real.exp (-a * ‖v₁‖ ^ 2 + b) *
      Real.exp (-a * (‖v₁ + r • ω.1‖ ^ 2 + c₂ * ‖vStar‖ ^ 2 - ‖v₁‖ ^ 2)) *
      Real.exp (c₂ * a * ‖vStar‖ ^ 2) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hexp_le := Real.exp_le_exp.mpr (by nlinarith :
    -a * (‖v₁ + r • ω.1‖ ^ 2 + c₂ * ‖vStar‖ ^ 2 - ‖v₁‖ ^ 2) ≤ -(a * c₁) * r ^ 2)
  calc r * Real.exp (-a * ‖v₁ + r • ω.1‖ ^ 2 + b) * f_val
      = r * (Real.exp (-a * ‖v₁‖ ^ 2 + b) * Real.exp (-a * (‖v₁ + r • ω.1‖ ^ 2 + c₂ * ‖vStar‖ ^ 2
          - ‖v₁‖ ^ 2)) * (f_val * Real.exp (c₂ * a * ‖vStar‖ ^ 2))) := by rw [hexp]; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        hexp_le (Real.exp_pos _).le) (by positivity)) hr.le).trans_eq (by ring)

private lemma mul_exp_neg_half_sq_le {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    r * Real.exp (-(a / 2) * r ^ 2) ≤ (Real.sqrt a)⁻¹ := by
  have hexp : a * r ^ 2 ≤ Real.exp ((a / 2) * r ^ 2) ^ 2 := by
    rw [← Real.exp_nat_mul]; push_cast
    rw [show 2 * ((a / 2) * r ^ 2) = a * r ^ 2 by ring]; linarith [Real.add_one_le_exp (a * r ^ 2)]
  have hsq := Real.sqrt_le_sqrt hexp
  rw [Real.sqrt_mul ha.le, Real.sqrt_sq hr.le, Real.sqrt_sq (Real.exp_pos _).le] at hsq
  calc r * Real.exp (-(a / 2) * r ^ 2)
      = (Real.sqrt a * r) * (Real.exp ((a / 2) * r ^ 2))⁻¹ * (Real.sqrt a)⁻¹ := by
        rw [neg_mul, Real.exp_neg]; field_simp [(Real.sqrt_pos.mpr ha).ne']
    _ ≤ Real.exp ((a / 2) * r ^ 2) * (Real.exp ((a / 2) * r ^ 2))⁻¹ * (Real.sqrt a)⁻¹ := by gcongr
    _ = (Real.sqrt a)⁻¹ := by field_simp [(Real.exp_pos _).ne']

private lemma collOp_maxwellian_nonpos_of_gain_le {α a b C₀ : ℝ} {f : R3 → ℝ}
    (hf_meas : Measurable f) (hf_nn : ∀ v, 0 ≤ f v) (hf_int : Integrable f volume)
    (hf_mass : (∫ v, f v) = 1) (hf_mom : ∀ i : Fin 3, (∫ v, f v * v i) = 0)
    (hf_nint : Integrable (fun v ↦ f v * ‖v‖) volume) {v₁ : R3} (hv₁ : C₀ < ‖v₁‖)
    (hgain : gainOp α f (fun w ↦ Real.exp (-a * ‖w‖ ^ 2 + b)) v₁ ≤
      Real.exp (-a * ‖v₁‖ ^ 2 + b) * (Real.pi * C₀)) :
    collOp α f (fun w ↦ Real.exp (-a * ‖w‖ ^ 2 + b)) v₁ ≤ 0 := by
  have hlt := (mul_le_mul_of_nonneg_left hv₁.le Real.pi_pos.le).trans
    (pi_mul_norm_le_lossFreq hf_meas hf_nn hf_int hf_mass hf_mom hf_nint v₁)
  rw [inelasticCollisionOp_def, sub_nonpos]
  exact hgain.trans (mul_le_mul_of_nonneg_left hlt (Real.exp_pos _).le)

private lemma lemma_3_2_inelastic_core {α a C : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (ha : 0 < a)
    (hC : 0 < C) {f : R3 → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ v, 0 ≤ f v)
    (hf_mass : (∫ v, f v) = 1) (hf_mom : ∀ i : Fin 3, (∫ v, f v * v i) = 0)
    (hf_exp_int : Integrable (fun v ↦ f v * Real.exp (2 * a * ‖v‖ ^ 2)) volume)
    (hf_exp_le : (∫ v, f v * Real.exp (2 * a * ‖v‖ ^ 2)) ≤ C) (b : ℝ) (v₁ : R3)
    (hv₁ : 4 * C / (restitutionBeta α ^ 2 * (1 / restitutionBeta α - 1) * Real.sqrt a) + 1 <
      ‖v₁‖) :
    gainLI α (fun w ↦ ofR (f w)) (fun w ↦ ofR (Real.exp (-a * ‖w‖ ^ 2 + b))) v₁ < ⊤ ∧
      collOp α f (fun w ↦ Real.exp (-a * ‖w‖ ^ 2 + b)) v₁ ≤ 0 := by
  let β := restitutionBeta α; have hβ₀ : 0 < β := by linarith [half_lt_restitutionBeta hα₀]
  have hβ₁ : β < 1 := by simp only [β, restitutionBeta_def]; linarith
  let q : ℝ := 1 / β - 1; have hq : 0 < q := sub_pos.mpr ((one_lt_div hβ₀).mpr hβ₁)
  obtain ⟨hf_int, hf_nint⟩ := integrable_mul_norm_of_exp ha hf_meas hf_nn hf_exp_int
  let g : R3 → ℝ := fun v ↦ f v * Real.exp (2 * a * ‖v‖ ^ 2)
  have hg_meas : Measurable g := measurable_mul_exp_sq hf_meas (2 * a)
  have hg_nn (v : R3) : 0 ≤ g v := mul_nonneg (hf_nn v) (Real.exp_pos _).le
  let M : R3 → ℝ := fun w ↦ Real.exp (-a * ‖w‖ ^ 2 + b)
  have hM_nn (w : R3) : 0 ≤ M w := (Real.exp_pos _).le
  have hω_bd (ω : S2) : (∫⁻ r in Ioi (0 : ℝ), ofR (r * M (v₁ + r • ω.1)) *
        ∫⁻ vStar, ofR (f vStar) ∂pMeas (cPt β (v₁ + r • ω.1) v₁) ω.1) ≤
      ofR (M v₁ * (Real.sqrt a)⁻¹ * (C / q)) := by
    have hr_bd (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) : ofR (r * M (v₁ + r • ω.1)) *
          (∫⁻ vStar, ofR (f vStar) ∂pMeas (cPt β (v₁ + r • ω.1) v₁) ω.1) ≤
        ofR (M v₁ * (Real.sqrt a)⁻¹) *
          ∫⁻ vStar, ofR (g vStar) ∂pMeas (cPt β (v₁ + r • ω.1) v₁) ω.1 := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _
        ENNReal.ofReal_ne_top, lintegral_planeMeasure, lintegral_planeMeasure]
      refine lintegral_mono fun y ↦ ?_; let vStar : R3 := cPt β (v₁ + r • ω.1) v₁ + y.1
      have hM_rel := carleman_maxwellian_ofReal_le (b := b) (c₁ := 1 / 2) (c₂ := 2) ha.le hr ω
        (hf_nn vStar) (carlemanPlane_quadratic_bound hβ₀ hβ₁.le
          (add_orthogonal_mem_carlemanPlane β r v₁ ω y))
      rw [show -(a * (1 / 2)) = -(a / 2) by ring] at hM_rel
      refine hM_rel.trans (mul_le_mul_of_nonneg_right ?_ zero_le)
      rw [← ENNReal.ofReal_mul (hM_nn v₁)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (mul_exp_neg_half_sq_le ha hr)
        (hM_nn v₁))
    have hstep1 := setLIntegral_mono_ae' (μ := volume) measurableSet_Ioi (ae_of_all volume hr_bd)
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hstep1; let φ : ℝ → ℝ := fun r ↦ -(q * r)
    have hcov := lintegral_image_eq_lintegral_abs_deriv_mul (f := φ) (f' := fun _ ↦ -q)
      (measurableSet_Ioi (a := (0 : ℝ))) (fun r _ ↦
        (((hasDerivAt_id r).const_mul q).neg.congr_deriv (by ring)).hasDerivWithinAt)
      (fun _ _ _ _ h ↦ mul_left_cancel₀ hq.ne' (neg_inj.mp h))
      fun s ↦ ∫⁻ vStar, ofR (g vStar) ∂pMeas (v₁ + s • ω.1) ω.1
    simp_rw [show ∀ r, v₁ + φ r • ω.1 = cPt β (v₁ + r • ω.1) v₁ from fun r ↦ by
      dsimp only [φ, q]; rw [carlemanPoint_def]; module, abs_neg, abs_of_pos hq,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hcov
    have hlin := (lintegral_eq_lintegral_planeMeasure (P := v₁) (sphere_ne_zero ω)
      hg_meas.ennreal_ofReal).symm.trans_le ((ofReal_integral_eq_lintegral_ofReal hf_exp_int
      (ae_of_all _ hg_nn)).symm ▸ ENNReal.ofReal_le_ofReal hf_exp_le)
    simp_rw [inv_norm_smul_sphere] at hlin
    have h1 : ofR q * (∫⁻ r in Ioi (0 : ℝ), ∫⁻ vStar, ofR (g vStar) ∂pMeas
        (cPt β (v₁ + r • ω.1) v₁) ω.1) ≤ ofR C := by
      rw [← hcov]; exact (setLIntegral_le_lintegral _ _).trans hlin
    have hcov_le : (∫⁻ r in Ioi (0 : ℝ),
          ∫⁻ vStar, ofR (g vStar) ∂pMeas (cPt β (v₁ + r • ω.1) v₁) ω.1) ≤ ofR (C / q) := by
      rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hq.le)]
      simpa only [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hq.le),
        inv_mul_cancel₀ hq.ne', ENNReal.ofReal_one, one_mul] using
        mul_le_mul_of_nonneg_left (a := ofR q⁻¹) h1 zero_le
    exact hstep1.trans ((mul_le_mul_of_nonneg_left hcov_le zero_le).trans_eq
      (ENNReal.ofReal_mul (by positivity)).symm)
  have hlint_le : gainLI α (fun w ↦ ofR (f w)) (fun w ↦ ofR (M w)) v₁ ≤
      ofR (M v₁ * (Real.pi * (4 * C / (β ^ 2 * q * Real.sqrt a)))) := by
    rw [inelasticGainLIntegral_maxwellian_polar hα₀ hf_meas v₁]
    calc ofR (1 / β ^ 2) * (∫⁻ ω : S2, (∫⁻ r in Ioi (0 : ℝ), ofR (r * M (v₁ + r • ω.1)) *
            ∫⁻ vStar, ofR (f vStar) ∂pMeas (cPt β (v₁ + r • ω.1) v₁) ω.1) ∂μS)
        ≤ ofR (1 / β ^ 2) * (∫⁻ _ : S2, ofR (M v₁ * (Real.sqrt a)⁻¹ * (C / q)) ∂μS) := by
          gcongr with ω; exact hω_bd ω
      _ = ofR (M v₁ * (Real.pi * (4 * C / (β ^ 2 * q * Real.sqrt a)))) := by
          rw [lintegral_const, ← ENNReal.ofReal_toReal (measure_ne_top μS Set.univ),
            ← Measure.real_def, ← sphereArea_def, sphereArea_three,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; field_simp [hβ₀.ne', hq.ne', (Real.sqrt_pos.mpr ha).ne']
  refine ⟨hlint_le.trans_lt ENNReal.ofReal_lt_top, collOp_maxwellian_nonpos_of_gain_le hf_meas
    hf_nn hf_int hf_mass hf_mom hf_nint (by dsimp only [β, q] at *; linarith)
    (inelasticGainOp_le_of_lintegral_le α hf_meas (measurable_maxwellian a b) hf_nn hM_nn
      (by positivity) hlint_le)⟩

/-- **Dissipative Maxwellian gain-loss dominance** (`0 < α < 1`): for a nonnegative measurable
density `f` of unit mass and zero mean momentum satisfying `∫ f(v) exp(2 a ‖v‖²) dv ≤ C`
(`a > 0`, `C > 0`), without any `L^∞` bound on `f`, there exists `R > 0` (independent of `b`)
such that `Q_α(f, exp(-a ‖·‖² + b))(v₁) ≤ 0` for all `b : ℝ` and all `‖v₁‖ > R`. -/
theorem lemma_3_2_inelastic {α a C : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (ha : 0 < a) (hC : 0 < C)
    {f : R3 → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ v, 0 ≤ f v)
    (hf_mass : (∫ v, f v) = 1) (hf_mom : ∀ i : Fin 3, (∫ v, f v * v i) = 0)
    (hf_exp_int : Integrable (fun v ↦ f v * Real.exp (2 * a * ‖v‖ ^ 2)) volume)
    (hf_exp_le : (∫ v, f v * Real.exp (2 * a * ‖v‖ ^ 2)) ≤ C) :
    ∃ R > 0, ∀ (b : ℝ) (v₁ : R3), R < ‖v₁‖ →
      collOp α f (fun w ↦ Real.exp (-a * ‖w‖ ^ 2 + b)) v₁ ≤ 0 := by
  let β := restitutionBeta α; have hβ₀ : 0 < β := by linarith [half_lt_restitutionBeta hα₀]
  have hβ₁ : β < 1 := by simp only [β, restitutionBeta_def]; linarith
  have hq : 0 < 1 / β - 1 := sub_pos.mpr ((one_lt_div hβ₀).mpr hβ₁)
  exact ⟨4 * C / (β ^ 2 * (1 / β - 1) * Real.sqrt a) + 1, by positivity, fun b v₁ hv₁ ↦
    (lemma_3_2_inelastic_core hα₀ hα₁ ha hC hf_meas hf_nn hf_mass hf_mom hf_exp_int hf_exp_le b v₁
      hv₁).2⟩

private lemma lintegral_Ioi_mul_exp_neg_div_six {a : ℝ} (ha : 0 < a) :
    (∫⁻ r in Ioi (0 : ℝ), ofR (r * Real.exp (-(a / 6) * r ^ 2))) = ofR (3 / a) := by
  let F : ℝ → ℝ := fun r ↦ -(3 / a) * Real.exp (-(a / 6) * r ^ 2)
  have hF (r : ℝ) : HasDerivAt F (r * Real.exp (-(a / 6) * r ^ 2)) r :=
    ((((hasDerivAt_pow 2 r).const_mul (-(a / 6))).exp).const_mul (-(3 / a))).congr_deriv
      (by simp; field_simp [ha.ne']; ring)
  have hFt : Tendsto F atTop (𝓝 0) := by simpa [F] using (Real.tendsto_exp_atBot.comp
    (Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr (by positivity : 0 < a / 6))
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))).const_mul (-(3 / a))
  have hint := integrableOn_Ioi_deriv_of_nonneg (hF 0).continuousAt.continuousWithinAt
    (fun r _ ↦ hF r) (fun r hr ↦ mul_nonneg hr.le (Real.exp_pos _).le) hFt
  have hev := integral_Ioi_of_hasDerivAt_of_tendsto (a := (0 : ℝ))
    (hF 0).continuousAt.continuousWithinAt (fun r _ ↦ hF r) hint hFt
  simp only [F, zero_pow (by norm_num : 2 ≠ 0), mul_zero, Real.exp_zero, mul_one,
    sub_neg_eq_add, zero_add] at hev
  rw [← ofReal_integral_eq_lintegral_ofReal hint (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r); positivity), hev]

private lemma lintegral_sphereThree_planeMeasure_maxwellian_shift {a C L : ℝ} (ha : 0 < a)
    (hL_nn : 0 ≤ L) {f : R3 → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ v, 0 ≤ f v)
    (hf_exp_int : Integrable (fun v ↦ f v * Real.exp (2 * a * ‖v‖ ^ 2)) volume)
    (hf_exp_le : (∫ v, f v * Real.exp (2 * a * ‖v‖ ^ 2)) ≤ C) (hf_L : ∀ᵐ w ∂volume, f w ≤ L)
    (v₁ : R3) (s : ℝ) : (∫⁻ ω : S2, ∫⁻ vStar,
        ofR (f vStar * Real.exp ((6 / 5 : ℝ) * a * ‖vStar‖ ^ 2)) ∂pMeas (v₁ + s • ω.1) ω.1 ∂μS) ≤
      ofR (2 * Real.pi) * (ofR C + ofR ((2 / 5 : ℝ) * L * (8 * Real.pi))) := by
  let g : R3 → ℝ := fun x ↦ f x * Real.exp ((6 / 5 : ℝ) * a * ‖x‖ ^ 2)
  have hg_nn (x : R3) : 0 ≤ g x := mul_nonneg (hf_nn x) (Real.exp_pos _).le
  refine (lintegral_sphereThree_planeMeasure_shift_le v₁ s (measurable_mul_exp_sq hf_meas
    ((6 / 5 : ℝ) * a)).ennreal_ofReal).trans (mul_le_mul_of_nonneg_left ?_ zero_le)
  let W : R3 → ℝ≥0∞ := (ball v₁ 1).indicator fun x ↦
    ofR ((2 / 5 : ℝ) * L * ‖x - v₁‖ ^ (-(5 / 2 : ℝ)))
  have hpt_ae : (fun x : R3 ↦ ofR (g x) * ofR ‖x - v₁‖⁻¹) ≤ᵐ[volume]
      fun x ↦ ofR (f x * Real.exp (2 * a * ‖x‖ ^ 2)) + W x := by
    filter_upwards [hf_L] with x hxL; by_cases hx_ball : x ∈ ball v₁ 1
    · by_cases hxv : x = v₁; · subst hxv; simp
      let p₁ : ℝ := f x * Real.exp (2 * a * ‖x‖ ^ 2); let p₂ : ℝ := f x * ‖x - v₁‖ ^ (-(5 / 2 : ℝ))
      have hp₁ : 0 ≤ p₁ := mul_nonneg (hf_nn x) (Real.exp_pos _).le
      have hyoung := Real.geom_mean_le_arith_mean2_weighted (by norm_num : (0 : ℝ) ≤ 3 / 5)
        (by norm_num : (0 : ℝ) ≤ 2 / 5) hp₁
        (mul_nonneg (hf_nn x) (Real.rpow_nonneg (norm_nonneg (x - v₁)) (-(5 / 2 : ℝ))))
        (by norm_num)
      have hlhs : p₁ ^ (3 / 5 : ℝ) * p₂ ^ (2 / 5 : ℝ) = g x * ‖x - v₁‖⁻¹ := by
        rw [Real.mul_rpow (hf_nn x) (Real.exp_pos _).le, Real.mul_rpow (hf_nn x)
          (Real.rpow_nonneg (norm_nonneg _) _), ← Real.exp_mul, ← Real.rpow_mul (norm_nonneg _),
          show (-(5 / 2 : ℝ)) * (2 / 5 : ℝ) = -1 by norm_num, Real.rpow_neg_one,
          show 2 * a * ‖x‖ ^ 2 * (3 / 5 : ℝ) = (6 / 5 : ℝ) * a * ‖x‖ ^ 2 by ring, ← mul_assoc,
          mul_right_comm ((f x) ^ (3 / 5 : ℝ)), mul_assoc ((f x) ^ (3 / 5 : ℝ)),
          ← mul_assoc _ _ (Real.exp _), ← Real.rpow_add' (hf_nn x) (by norm_num),
          show (3 / 5 : ℝ) + 2 / 5 = 1 by norm_num, Real.rpow_one]
      have hrhs : (3 / 5 : ℝ) * p₁ + (2 / 5 : ℝ) * p₂ ≤
          p₁ + (2 / 5 : ℝ) * L * ‖x - v₁‖ ^ (-(5 / 2 : ℝ)) := by
        nlinarith [mul_le_mul_of_nonneg_right hxL (Real.rpow_nonneg (norm_nonneg (x - v₁))
          (-(5 / 2 : ℝ)))]
      dsimp only [W]; rw [Set.indicator_of_mem hx_ball, ← ENNReal.ofReal_mul (hg_nn x),
        ← ENNReal.ofReal_add hp₁ (by positivity)]
      exact ENNReal.ofReal_le_ofReal (hlhs.symm.trans_le (hyoung.trans hrhs))
    · have hdist : 1 ≤ ‖x - v₁‖ := by simpa [mem_ball, dist_eq_norm] using hx_ball
      rw [← ENNReal.ofReal_mul (hg_nn x)]; refine (ENNReal.ofReal_le_ofReal ?_).trans le_self_add
      have hexp_le := Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ‖x‖] :
        (6 / 5 : ℝ) * a * ‖x‖ ^ 2 ≤ 2 * a * ‖x‖ ^ 2)
      exact (mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ hdist) (hg_nn x)).trans
        ((mul_one (g x)).symm ▸ mul_le_mul_of_nonneg_left hexp_le (hf_nn x))
  have hW_int : (∫⁻ x : R3, W x) = ofR ((2 / 5 : ℝ) * L * (8 * Real.pi)) := by
    dsimp only [W]; rw [lintegral_indicator measurableSet_ball]
    have hint_ball := ((TauCeti.integrableOn_norm_sub_rpow_ball (E := R3) (mu := volume)
      (s := -(5 / 2)) (by rw [finrank_euclideanSpace_fin]; norm_num) v₁ (R := 1)).congr_fun
      (fun x _ ↦ by rw [norm_sub_rev]) measurableSet_ball).const_mul ((2 / 5 : ℝ) * L)
    have heval_ball : (∫ x in ball v₁ 1, ‖x - v₁‖ ^ (-(5 / 2 : ℝ))) = 8 * Real.pi := by
      have h := TauCeti.integral_norm_sub_rpow_ball (E := R3) (mu := volume) (s := -(5 / 2))
        (by rw [finrank_euclideanSpace_fin]; norm_num) zero_le_one v₁
      simp_rw [norm_sub_rev v₁] at h
      rw [h, finrank_euclideanSpace_fin, Measure.real, EuclideanSpace.volume_ball_fin_three,
        ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal (by positivity),
        show ((3 : ℕ) : ℝ) + -(5 / 2 : ℝ) = 1 / 2 by norm_num, Real.one_rpow]; ring
    rw [← ofReal_integral_eq_lintegral_ofReal hint_ball (ae_restrict_of_ae (ae_of_all _ fun _ ↦
      by positivity)), integral_const_mul, heval_ball]
  refine (lintegral_mono_ae hpt_ae).trans ?_
  rw [lintegral_add_left (f := fun x : R3 ↦ ofR (f x * Real.exp (2 * a * ‖x‖ ^ 2)))
    (ENNReal.measurable_ofReal.comp (measurable_mul_exp_sq hf_meas (2 * a))), hW_int,
    ← ofReal_integral_eq_lintegral_ofReal hf_exp_int
      (ae_of_all _ fun x ↦ mul_nonneg (hf_nn x) (Real.exp_pos _).le)]
  exact add_le_add (ENNReal.ofReal_le_ofReal hf_exp_le) le_rfl

private lemma lemma_3_2_near_elastic_core {α a C L : ℝ} (hα_half : 1 / 2 < α) (hα₁ : α ≤ 1)
    (ha : 0 < a) (hC : 0 < C) (hL_nn : 0 ≤ L) {f : R3 → ℝ} (hf_meas : Measurable f)
    (hf_nn : ∀ v, 0 ≤ f v) (hf_mass : (∫ v, f v) = 1)
    (hf_mom : ∀ i : Fin 3, (∫ v, f v * v i) = 0)
    (hf_exp_int : Integrable (fun v ↦ f v * Real.exp (2 * a * ‖v‖ ^ 2)) volume)
    (hf_exp_le : (∫ v, f v * Real.exp (2 * a * ‖v‖ ^ 2)) ≤ C) (hf_L : ∀ᵐ w ∂volume, f w ≤ L)
    (b : ℝ) (v₁ : R3) (hv₁ : (12 / a) * (C + 16 * Real.pi / 5 * L) + 1 < ‖v₁‖) :
    gainLI α (fun w ↦ ofR (f w)) (fun w ↦ ofR (Real.exp (-a * ‖w‖ ^ 2 + b))) v₁ < ⊤ ∧
      collOp α f (fun w ↦ Real.exp (-a * ‖w‖ ^ 2 + b)) v₁ ≤ 0 := by
  have hα₀ : 0 < α := by linarith
  let β := restitutionBeta α
  have hβ_low : 3 / 4 < β := by simp only [β, restitutionBeta_def]; linarith
  have hβ₀ : 0 < β := by linarith
  have hβ₁ : β ≤ 1 := by simp only [β, restitutionBeta_def]; linarith
  have hinv_β_sq : 1 / β ^ 2 ≤ 2 := by rw [div_le_iff₀ (sq_pos_of_pos hβ₀)]; nlinarith
  obtain ⟨hf_int, hf_nint⟩ := integrable_mul_norm_of_exp ha hf_meas hf_nn hf_exp_int
  let M : R3 → ℝ := fun w ↦ Real.exp (-a * ‖w‖ ^ 2 + b)
  have hM_nn (w : R3) : 0 ≤ M w := (Real.exp_pos _).le
  let g : R3 → ℝ := fun x ↦ f x * Real.exp ((6 / 5 : ℝ) * a * ‖x‖ ^ 2)
  have hg_meas : Measurable g := measurable_mul_exp_sq hf_meas ((6 / 5 : ℝ) * a)
  let s : ℝ → ℝ := fun r ↦ -((1 / β - 1) * r)
  have hcPt (ω : S2) (r : ℝ) : cPt β (v₁ + r • ω.1) v₁ = v₁ + s r • ω.1 := by
    dsimp only [s]; rw [carlemanPoint_def]; module
  let F : S2 × ℝ → ℝ≥0∞ := fun p ↦ ofR (p.2 * Real.exp (-(a / 6) * p.2 ^ 2)) *
    ∫⁻ vStar, ofR (g vStar) ∂pMeas (v₁ + s p.2 • p.1.1) p.1.1
  have hF_meas : Measurable F := by
    have hr_m : Measurable fun p : S2 × ℝ ↦ ofR (p.2 * Real.exp (-(a / 6) * p.2 ^ 2)) :=
      ENNReal.measurable_ofReal.comp ((continuous_snd.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_snd.pow 2))))).measurable
    have hp_m : Measurable fun p : S2 × ℝ ↦
        ∫⁻ vStar, ofR (g vStar) ∂pMeas (v₁ + s p.2 • p.1.1) p.1.1 :=
      measurable_planeLIntegral_of_ne
        (continuous_const.add ((continuous_const.mul continuous_snd).neg.smul
          (continuous_subtype_val.comp continuous_fst))).measurable
        (continuous_subtype_val.comp continuous_fst).measurable
        (fun p ↦ sphere_ne_zero p.1) hg_meas.ennreal_ofReal
    exact hr_m.mul hp_m
  have hr_pt (ω : S2) {r : ℝ} (hr : r ∈ Ioi (0 : ℝ)) : ofR (r * M (v₁ + r • ω.1)) *
        (∫⁻ vStar, ofR (f vStar) ∂pMeas (cPt β (v₁ + r • ω.1) v₁) ω.1) ≤
      ofR (M v₁) * F (ω, r) := by
    rw [hcPt ω r, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    dsimp only [F]
    rw [← mul_assoc, ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      ENNReal.ofReal_ne_top), lintegral_planeMeasure, lintegral_planeMeasure]
    refine lintegral_mono fun y ↦ ?_
    have hmem : (v₁ + s r • ω.1) + y.1 ∈ carlemanPlane β (v₁ + r • ω.1) v₁ := by
      rw [← hcPt ω r]; exact add_orthogonal_mem_carlemanPlane β r v₁ ω y
    have hM_rel := carleman_maxwellian_ofReal_le (b := b) (c₁ := 1 / 6) (c₂ := 6 / 5) ha.le hr ω
      (hf_nn ((v₁ + s r • ω.1) + y.1)) (carlemanPlane_quadratic_bound_six_fifths hβ₀ hβ₁ hmem)
    rwa [show -(a * (1 / 6)) = -(a / 6) by ring] at hM_rel
  have hswap : (∫⁻ ω : S2, (∫⁻ r in Ioi (0 : ℝ), F (ω, r)) ∂μS) =
      ∫⁻ r in Ioi (0 : ℝ), ∫⁻ ω : S2, F (ω, r) ∂μS := by
    have : SFinite (volume.restrict (Ioi (0 : ℝ))) := inferInstance
    exact lintegral_lintegral_swap hF_meas.aemeasurable
  have hinner_le : (∫⁻ ω : S2, (∫⁻ r in Ioi (0 : ℝ), ofR (r * M (v₁ + r • ω.1)) *
        ∫⁻ vStar, ofR (f vStar) ∂pMeas (cPt β (v₁ + r • ω.1) v₁) ω.1) ∂μS) ≤
      ofR (M v₁) * (ofR (3 / a) * (ofR (2 * Real.pi) *
        (ofR C + ofR ((2 / 5 : ℝ) * L * (8 * Real.pi))))) := by
    calc (∫⁻ ω : S2, (∫⁻ r in Ioi (0 : ℝ), ofR (r * M (v₁ + r • ω.1)) *
            ∫⁻ vStar, ofR (f vStar) ∂pMeas (cPt β (v₁ + r • ω.1) v₁) ω.1) ∂μS)
        ≤ ∫⁻ ω : S2, (∫⁻ r in Ioi (0 : ℝ), ofR (M v₁) * F (ω, r)) ∂μS :=
          lintegral_mono fun ω ↦ setLIntegral_mono_ae' measurableSet_Ioi
            (ae_of_all _ fun r hr ↦ hr_pt ω hr)
      _ = ofR (M v₁) * ∫⁻ ω : S2, (∫⁻ r in Ioi (0 : ℝ), F (ω, r)) ∂μS := by
          simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ = ofR (M v₁) * ∫⁻ r in Ioi (0 : ℝ), (∫⁻ ω : S2, F (ω, r) ∂μS) ∂volume := by rw [hswap]
      _ ≤ ofR (M v₁) * ∫⁻ r in Ioi (0 : ℝ), ofR (r * Real.exp (-(a / 6) * r ^ 2)) *
            (ofR (2 * Real.pi) * (ofR C + ofR ((2 / 5 : ℝ) * L * (8 * Real.pi)))) := by
          refine mul_le_mul_of_nonneg_left (setLIntegral_mono_ae' measurableSet_Ioi
            (ae_of_all _ fun r _ ↦ ?_)) zero_le
          dsimp only [F]; rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact mul_le_mul_of_nonneg_left (lintegral_sphereThree_planeMeasure_maxwellian_shift ha
            hL_nn hf_meas hf_nn hf_exp_int hf_exp_le hf_L v₁ (s r)) zero_le
      _ = ofR (M v₁) * (ofR (3 / a) * (ofR (2 * Real.pi) *
            (ofR C + ofR ((2 / 5 : ℝ) * L * (8 * Real.pi))))) := by
          have hmeas_r : Measurable fun r : ℝ ↦ ofR (r * Real.exp (-(a / 6) * r ^ 2)) :=
            ENNReal.measurable_ofReal.comp (continuous_id.mul (Real.continuous_exp.comp
              (continuous_const.mul (continuous_pow 2)))).measurable
          rw [lintegral_mul_const _ hmeas_r, lintegral_Ioi_mul_exp_neg_div_six ha]
  have hlint_le : gainLI α (fun w ↦ ofR (f w)) (fun w ↦ ofR (M w)) v₁ ≤
      ofR (M v₁ * (Real.pi * ((12 / a) * (C + 16 * Real.pi / 5 * L)))) := by
    rw [inelasticGainLIntegral_maxwellian_polar hα₀ hf_meas v₁]
    calc ofR (1 / β ^ 2) * (∫⁻ ω : S2, (∫⁻ r in Ioi (0 : ℝ), ofR (r * M (v₁ + r • ω.1)) *
            ∫⁻ vStar, ofR (f vStar) ∂pMeas (cPt β (v₁ + r • ω.1) v₁) ω.1) ∂μS)
        ≤ ofR 2 * (ofR (M v₁) * (ofR (3 / a) * (ofR (2 * Real.pi) *
            (ofR C + ofR ((2 / 5 : ℝ) * L * (8 * Real.pi)))))) :=
          mul_le_mul (ENNReal.ofReal_le_ofReal hinv_β_sq) hinner_le zero_le zero_le
      _ = ofR (M v₁ * (Real.pi * ((12 / a) * (C + 16 * Real.pi / 5 * L)))) := by
          rw [← ENNReal.ofReal_add hC.le (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (hM_nn v₁),
            ← ENNReal.ofReal_mul (by norm_num)]
          congr 1; ring
  refine ⟨hlint_le.trans_lt ENNReal.ofReal_lt_top, collOp_maxwellian_nonpos_of_gain_le
    (C₀ := (12 / a) * (C + 16 * Real.pi / 5 * L)) hf_meas hf_nn hf_int hf_mass hf_mom hf_nint
    (by linarith) (inelasticGainOp_le_of_lintegral_le α hf_meas (measurable_maxwellian a b) hf_nn
      hM_nn (by positivity) hlint_le)⟩

/-- **General Maxwellian gain-loss dominance (full form)** (`0 < α ≤ 1`): provides `R > 0`
(independent of `b`) yielding both `gainLI < ⊤` and `Q_α(f, exp(-a ‖·‖² + b))(v₁) ≤ 0` for all
`‖v₁‖ > R`, assuming an a.e. `L^∞` bound when `α = 1`. -/
theorem lemma_3_2_repaired_full {α a C : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (ha : 0 < a) (hC : 0 < C)
    {f : R3 → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ v, 0 ≤ f v)
    (hf_mass : (∫ v, f v) = 1) (hf_mom : ∀ i : Fin 3, (∫ v, f v * v i) = 0)
    (hf_exp_int : Integrable (fun v ↦ f v * Real.exp (2 * a * ‖v‖ ^ 2)) volume)
    (hf_exp_le : (∫ v, f v * Real.exp (2 * a * ‖v‖ ^ 2)) ≤ C)
    (hL : α = 1 → ∃ L ≥ 0, ∀ᵐ w ∂volume, f w ≤ L) : ∃ R > 0, ∀ (b : ℝ) (v₁ : R3), R < ‖v₁‖ →
      gainLI α (fun w ↦ ofR (f w)) (fun w ↦ ofR (Real.exp (-a * ‖w‖ ^ 2 + b))) v₁ < ⊤ ∧
        collOp α f (fun w ↦ Real.exp (-a * ‖w‖ ^ 2 + b)) v₁ ≤ 0 := by
  rcases lt_or_eq_of_le hα₁ with hα_lt | rfl
  · let β := restitutionBeta α; have hβ₀ : 0 < β := by linarith [half_lt_restitutionBeta hα₀]
    have hβ₁ : β < 1 := by simp only [β, restitutionBeta_def]; linarith
    have hq : 0 < 1 / β - 1 := sub_pos.mpr ((one_lt_div hβ₀).mpr hβ₁)
    exact ⟨4 * C / (β ^ 2 * (1 / β - 1) * Real.sqrt a) + 1, by positivity, fun b v₁ hv₁ ↦
      lemma_3_2_inelastic_core hα₀ hα_lt ha hC hf_meas hf_nn hf_mass hf_mom hf_exp_int hf_exp_le b
        v₁ hv₁⟩
  obtain ⟨L, hL_nn, hf_L⟩ := hL rfl
  exact ⟨(12 / a) * (C + 16 * Real.pi / 5 * L) + 1, by positivity, fun b v₁ hv₁ ↦
    lemma_3_2_near_elastic_core (by norm_num) le_rfl ha hC hL_nn hf_meas hf_nn hf_mass hf_mom
      hf_exp_int hf_exp_le hf_L b v₁ hv₁⟩

/-- **General Maxwellian gain-loss dominance** (`0 < α ≤ 1`): for a nonnegative measurable density
`f` of unit mass and zero mean momentum satisfying `∫ f(v) exp(2 a ‖v‖²) dv ≤ C` (`a > 0`,
`C > 0`), assuming an a.e. `L^∞` bound `∃ L ≥ 0, ∀ᵐ w, f w ≤ L` when `α = 1`, there exists `R > 0`
(independent of `b`) such that `Q_α(f, exp(-a ‖·‖² + b))(v₁) ≤ 0` for all `b : ℝ` and all
`‖v₁‖ > R`. -/
theorem lemma_3_2_repaired {α a C : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (ha : 0 < a) (hC : 0 < C)
    {f : R3 → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ v, 0 ≤ f v)
    (hf_mass : (∫ v, f v) = 1) (hf_mom : ∀ i : Fin 3, (∫ v, f v * v i) = 0)
    (hf_exp_int : Integrable (fun v ↦ f v * Real.exp (2 * a * ‖v‖ ^ 2)) volume)
    (hf_exp_le : (∫ v, f v * Real.exp (2 * a * ‖v‖ ^ 2)) ≤ C)
    (hL : α = 1 → ∃ L ≥ 0, ∀ᵐ w ∂volume, f w ≤ L) : ∃ R > 0, ∀ (b : ℝ) (v₁ : R3), R < ‖v₁‖ →
      collOp α f (fun w ↦ Real.exp (-a * ‖w‖ ^ 2 + b)) v₁ ≤ 0 :=
  let ⟨R, hR, h⟩ := lemma_3_2_repaired_full hα₀ hα₁ ha hC hf_meas hf_nn hf_mass hf_mom
    hf_exp_int hf_exp_le hL
  ⟨R, hR, fun b v₁ hv₁ ↦ (h b v₁ hv₁).2⟩

/-- **Uniform-in-`α` and uniform-in-`f` Maxwellian gain-loss dominance** (`0 < α ≤ 1`): provides
a radius `R > 0` depending only on `a, C, L` (strictly independent of `α ∈ (0, 1]`, `f`, and `b`)
whenever `f` satisfies `∀ᵐ w, f w ≤ L` for `1 / 2 < α ≤ 1`, together with gain-lintegral
finiteness and nonpositivity of `Q_α(f, exp(-a ‖·‖² + b))` outside `‖v₁‖ ≤ R`. -/
theorem lemma_3_2_repaired_uniform {a C L : ℝ} (ha : 0 < a) (hC : 0 < C) (hL_nn : 0 ≤ L) :
    ∃ R > 0, ∀ {α : ℝ}, 0 < α → α ≤ 1 → ∀ {f : R3 → ℝ}, Measurable f → (∀ v, 0 ≤ f v) →
      (∫ v, f v) = 1 → (∀ i : Fin 3, (∫ v, f v * v i) = 0) →
      Integrable (fun v ↦ f v * Real.exp (2 * a * ‖v‖ ^ 2)) volume →
      (∫ v, f v * Real.exp (2 * a * ‖v‖ ^ 2)) ≤ C →
      (1 / 2 < α → ∀ᵐ w ∂volume, f w ≤ L) →
      ∀ (b : ℝ) (v₁ : R3), R < ‖v₁‖ →
        gainLI α (fun w ↦ ofR (f w)) (fun w ↦ ofR (Real.exp (-a * ‖w‖ ^ 2 + b))) v₁ < ⊤ ∧
          collOp α f (fun w ↦ Real.exp (-a * ‖w‖ ^ 2 + b)) v₁ ≤ 0 := by
  let R : ℝ := max (32 * C / Real.sqrt a + 1) ((12 / a) * (C + 16 * Real.pi / 5 * L) + 1)
  have hR : 0 < R := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨R, hR, fun {α} hα₀ hα₁ {f} hf_meas hf_nn hf_mass hf_mom hf_exp_int hf_exp_le hf_L
      b v₁ hv₁ ↦ ?_⟩
  rcases le_or_gt α (1 / 2) with hα_le | hα_gt
  · have hα_lt : α < 1 := hα_le.trans_lt (by norm_num)
    let β := restitutionBeta α
    have hβ_low : 1 / 2 < β := half_lt_restitutionBeta hα₀
    have hβ₀ : 0 < β := by linarith
    have hβ_hi : β ≤ 3 / 4 := by simp only [β, restitutionBeta_def]; linarith
    have hprod_ge : 1 / 8 ≤ β ^ 2 * (1 / β - 1) := by
      have heq : β ^ 2 * (1 / β - 1) = β * (1 - β) := by field_simp [hβ₀.ne']
      rw [heq]; nlinarith
    have hR_le : 4 * C / (β ^ 2 * (1 / β - 1) * Real.sqrt a) + 1 ≤ R := by
      have hden_ge : (1 / 8) * Real.sqrt a ≤ β ^ 2 * (1 / β - 1) * Real.sqrt a :=
        mul_le_mul_of_nonneg_right hprod_ge (Real.sqrt_nonneg a)
      have hdiv : 4 * C / (β ^ 2 * (1 / β - 1) * Real.sqrt a) ≤
          4 * C / ((1 / 8) * Real.sqrt a) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
      have h32 : 4 * C / ((1 / 8) * Real.sqrt a) = 32 * C / Real.sqrt a := by ring
      exact (add_le_add (hdiv.trans_eq h32) le_rfl).trans (le_max_left _ _)
    exact lemma_3_2_inelastic_core hα₀ hα_lt ha hC hf_meas hf_nn hf_mass hf_mom hf_exp_int
      hf_exp_le b v₁ (hR_le.trans_lt hv₁)
  · exact lemma_3_2_near_elastic_core hα_gt hα₁ ha hC hL_nn hf_meas hf_nn hf_mass hf_mom
      hf_exp_int hf_exp_le (hf_L hα_gt) b v₁ ((le_max_right _ _).trans_lt hv₁)

/-- **Dissipative Maxwellian gain-loss dominance (full `f`-uniform form)** (`0 < α < 1`):
provides `R > 0` depending only on `α, a, C` (strictly independent of `f` and `b`) yielding both
`gainLI < ⊤` and `Q_α(f, exp(-a ‖·‖² + b))(v₁) ≤ 0` for all `‖v₁‖ > R`, without any `L^∞`
bound on `f`. -/
theorem lemma_3_2_inelastic_full {α a C : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (ha : 0 < a)
    (hC : 0 < C) :
    ∃ R > 0, ∀ {f : R3 → ℝ}, Measurable f → (∀ v, 0 ≤ f v) → (∫ v, f v) = 1 →
      (∀ i : Fin 3, (∫ v, f v * v i) = 0) →
      Integrable (fun v ↦ f v * Real.exp (2 * a * ‖v‖ ^ 2)) volume →
      (∫ v, f v * Real.exp (2 * a * ‖v‖ ^ 2)) ≤ C →
      ∀ (b : ℝ) (v₁ : R3), R < ‖v₁‖ →
        gainLI α (fun w ↦ ofR (f w)) (fun w ↦ ofR (Real.exp (-a * ‖w‖ ^ 2 + b))) v₁ < ⊤ ∧
          collOp α f (fun w ↦ Real.exp (-a * ‖w‖ ^ 2 + b)) v₁ ≤ 0 := by
  let β := restitutionBeta α
  have hβ₀ : 0 < β := by linarith [half_lt_restitutionBeta hα₀]
  have hβ₁ : β < 1 := by simp only [β, restitutionBeta_def]; linarith
  have hq : 0 < 1 / β - 1 := sub_pos.mpr ((one_lt_div hβ₀).mpr hβ₁)
  exact ⟨4 * C / (β ^ 2 * (1 / β - 1) * Real.sqrt a) + 1, by positivity,
    fun {f} hf_meas hf_nn hf_mass hf_mom hf_exp_int hf_exp_le b v₁ hv₁ ↦
      lemma_3_2_inelastic_core hα₀ hα₁ ha hC hf_meas hf_nn hf_mass hf_mom hf_exp_int
        hf_exp_le b v₁ hv₁⟩

end Papers.arxiv_2406_15077
end
