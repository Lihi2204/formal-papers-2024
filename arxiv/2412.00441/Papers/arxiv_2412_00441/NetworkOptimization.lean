module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Taha Shah, Gourab Ghatak, Shobha
   Sundar Ram, "Fine Grained Analysis and Optimization of Large Scale Automotive Radar
   Networks", arXiv:2412.00441 (v1), https://arxiv.org/abs/2412.00441. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_00441.BinomialMomentsAndDetection
public import Papers.arxiv_2412_00441.MetaDistributionReconstruction
public import Papers.arxiv_2412_00441.PoissonLineSector

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Topology.Order.Compact

/-!
# Network Performance Bounds and Optimal Beamwidth

Formalizes Section 5.1 analytical results of `arXiv:2412.00441v1` (`main.tex:733-773`):
1. Expected successful detections lower bound `expectedSuccessfulDetectionsLB` (`lamV * l_k * p_D`).
2. Target-range monotonicity of `betaSFPrime`, `betaPrime`, `condSuccessFactor`,
   `plcpDetectionSuccessProb`, and `blcpDetectionSuccessProb`.
3. Wired sector detection lower bounds `expectedDetections_radarSector_ge_lb` and
   `expectedDetections_plp_ge_lb`.
4. Continuity with respect to radar beamwidth `Ω` and existence of an optimal beamwidth `Ω*` on
   any compact `[Ω_min, Ω_max] ⊆ (0, π / 2)` for both PLCP and BLCP networks
   (`exists_optimal_beamwidth_plp`, `exists_optimal_beamwidth_blp`).

Section 5.2 (mean local delay and optimal transmit probability `p*`) is formalized in
`Papers.«arxiv-2412.00441».MeanLocalDelay`.

## Source correspondence & errata

- `main.tex` (`arXiv:2412.00441v1`, Section 5.1,
  `main.tex:733-773`): `expectedSuccessfulDetectionsLB`, `betaSFPrime_mono_R`, `betaPrime_mono_R`,
  `condSuccessFactor_antitone_R`, `plcpDetectionSuccessProb_antitone_R`,
  `blcpDetectionSuccessProb_antitone_R`, `expectedDetections_radarSector_ge_lb`,
  `expectedDetections_plp_ge_lb`, `continuousOn_plcpDetectionSuccessProb_omega`,
  `exists_optimal_beamwidth_plp`, `continuousOn_blpSectorLengthIntegral_omega`,
  `continuousOn_blcpDetectionSuccessProb_omega`, `exists_optimal_beamwidth_blp`.
- Empirical plots (`Fig. 4`–`Fig. 8`, `main.tex:680-699, 752-762`) and conclusion prose
  (Section 6, `main.tex:858-864`) contain no further formal theorems.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2412_00441

/-! ### Section 5.1: Detection Monotonicity and Expected Successful Detections Lower Bound -/

/-- Analytical lower bound `n_{D, k} = n_k(R) * p_{D, k} = lamV * l_k * p_D` on the average
number of successful target detections inside a forward radar sector (`main.tex:733-736`). -/
def expectedSuccessfulDetectionsLB (lamV l_k p_D : ℝ) : ℝ :=
  lamV * l_k * p_D

/-- Defining equation for `expectedSuccessfulDetectionsLB`. -/
theorem expectedSuccessfulDetectionsLB_def (lamV l_k p_D : ℝ) :
    expectedSuccessfulDetectionsLB lamV l_k p_D = lamV * l_k * p_D := (rfl)

/-- For `β_SF ∈ [0, 1)`, `σ_bar > 0`, and `α ≥ 0`, `betaSFPrime` is monotone increasing in range
`R > 0`. -/
theorem betaSFPrime_mono_R {β_SF σ_bar α r₁ r₂ : ℝ} (hβ0 : 0 ≤ β_SF) (hβ1 : β_SF < 1)
    (hσ : 0 < σ_bar) (hα : 0 ≤ α) (hr1 : 0 < r₁) (hr : r₁ ≤ r₂) :
    betaSFPrime β_SF σ_bar r₁ α ≤ betaSFPrime β_SF σ_bar r₂ α := by
  rw [betaSFPrime_def, betaSFPrime_def]
  have hr2 : 0 < r₂ := hr1.trans_le hr
  have hden2 : 0 < σ_bar * r₂ ^ (-2 * α) * (1 - β_SF) :=
    mul_pos (mul_pos hσ (Real.rpow_pos_of_pos hr2 _)) (sub_pos.mpr hβ1)
  have hpow : r₂ ^ (-2 * α) ≤ r₁ ^ (-2 * α) :=
    Real.rpow_le_rpow_of_nonpos hr1 hr (by linarith)
  exact div_le_div_of_nonneg_left (by positivity) hden2 (by gcongr)

/-- For `β ≥ 0`, `σ_bar > 0`, and `α ≥ 0`, `betaPrime` is monotone increasing in range `R > 0`. -/
theorem betaPrime_mono_R {β σ_bar α r₁ r₂ : ℝ} (hβ : 0 ≤ β) (hσ : 0 < σ_bar) (hα : 0 ≤ α)
    (hr1 : 0 < r₁) (hr : r₁ ≤ r₂) :
    betaPrime β σ_bar r₁ α ≤ betaPrime β σ_bar r₂ α := by
  rw [betaPrime_def, betaPrime_def]
  have hr2 : 0 < r₂ := hr1.trans_le hr
  have hden2 : 0 < σ_bar * r₂ ^ (-2 * α) := mul_pos hσ (Real.rpow_pos_of_pos hr2 _)
  have hpow : r₂ ^ (-2 * α) ≤ r₁ ^ (-2 * α) :=
    Real.rpow_le_rpow_of_nonpos hr1 hr (by linarith)
  exact div_le_div_of_nonneg_left (by positivity) hden2 (by gcongr)

/-- Single-interferer conditional success factor `condSuccessFactor` is antitone in the effective
threshold `β' ≥ 0` when `p ≥ 0` and `w ≥ 0`. -/
theorem condSuccessFactor_antitone_beta {p α w β₁ β₂ : ℝ} (hp : 0 ≤ p) (hw : 0 ≤ w)
    (hβ1 : 0 ≤ β₁) (hβ : β₁ ≤ β₂) :
    condSuccessFactor p β₂ α w ≤ condSuccessFactor p β₁ α w := by
  rw [condSuccessFactor_def, condSuccessFactor_def]
  have hden1 : 0 < 1 + β₁ * w ^ (-α) :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hβ1 (Real.rpow_nonneg hw _))
  have hden_le : 1 + β₁ * w ^ (-α) ≤ 1 + β₂ * w ^ (-α) := by gcongr
  linarith [div_le_div_of_nonneg_left hp hden1 hden_le]

/-- Single-interferer conditional success factor at effective SIR threshold `betaPrime` is
antitone in target range `R > 0`. -/
theorem condSuccessFactor_antitone_R {p β σ_bar α w r₁ r₂ : ℝ} (hp : 0 ≤ p) (hβ : 0 ≤ β)
    (hσ : 0 < σ_bar) (hα : 0 ≤ α) (hw : 0 ≤ w) (hr1 : 0 < r₁) (hr : r₁ ≤ r₂) :
    condSuccessFactor p (betaPrime β σ_bar r₂ α) α w ≤
      condSuccessFactor p (betaPrime β σ_bar r₁ α) α w :=
  condSuccessFactor_antitone_beta hp hw (betaPrime_nonneg hβ hσ.le hr1.le)
    (betaPrime_mono_R hβ hσ hα hr1 hr)

private lemma intervalIntegrable_one_sub_cf_Icc {p β_SF' α : ℝ} {w : ℝ → ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hβ : 0 ≤ β_SF') (hw_meas : Measurable w)
    (hw : ∀ v, 0 ≤ w v) (a b : ℝ) :
    IntervalIntegrable (fun v ↦ 1 - condSuccessFactor p β_SF' α (w v)) volume a b := by
  rw [intervalIntegrable_iff]
  change IntegrableOn _ (Ioc (min a b) (max a b)) volume
  have hm : Measurable fun v ↦ 1 - condSuccessFactor p β_SF' α (w v) := by
    simp_rw [condSuccessFactor_def]
    exact measurable_const.sub ((measurable_const.div
      (measurable_const.add (measurable_const.mul (hw_meas.pow_const (-α))))).add
      measurable_const)
  refine (integrableOn_const (C := (1 : ℝ))
      (hs := (measure_Ioc_lt_top (μ := volume)).ne)).mono'
    hm.aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun v _ ↦ ?_))
  have h0 : 0 ≤ 1 - condSuccessFactor p β_SF' α (w v) :=
    sub_nonneg.mpr (condSuccessFactor_le_one hp0.le hβ (hw v))
  rw [Real.norm_of_nonneg h0]
  linarith [condSuccessFactor_nonneg (α := α) hp0.le hp1 hβ (hw v)]

private lemma intervalIntegrable_one_sub_cf_zero_Icc {p β_SF' α : ℝ} (hp0 : 0 < p)
    (hp1 : p ≤ 1) (hβ : 0 ≤ β_SF') (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun v ↦ 1 - condSuccessFactor p β_SF' α v) volume a b := by
  refine (intervalIntegrable_one_sub_cf_Icc (α := α) (w := fun v : ℝ ↦ max v 0) hp0 hp1 hβ
    (continuous_id.max continuous_const).measurable (fun _ ↦ le_max_right _ _) a b).congr
    fun v hv ↦ ?_
  rw [uIoc_of_le hab] at hv
  rw [max_eq_left (ha.trans hv.1.le)]

private lemma measurable_blcpInterferingDist (r₀ r θ : ℝ) :
    Measurable (blcpInterferingDist r₀ r θ) := by
  rw [show blcpInterferingDist r₀ r θ = _ from funext (blcpInterferingDist_def r₀ r θ)]
  fun_prop

private lemma measurable_plcpInterferingDist (r θ : ℝ) :
    Measurable (plcpInterferingDist r θ) := by
  rw [show plcpInterferingDist r θ = _ from funext (plcpInterferingDist_def r θ)]
  fun_prop

/-- Strict positivity of `plcpDetectionSuccessProb` under standard channel and measurability
hypotheses. -/
theorem plcpDetectionSuccessProb_pos {lamV lamL p β σ_bar R α R_P : ℝ} {a_P b_P : ℝ × ℝ → ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hβ : 0 ≤ β) (hσ : 0 < σ_bar) (hR : 0 < R)
    (ha_meas : Measurable a_P) (hb_meas : Measurable b_P) :
    0 < plcpDetectionSuccessProb lamV lamL p β σ_bar R α R_P a_P b_P := by
  have _ : IsProbabilityMeasure (plcpProb lamV lamL R_P) :=
    isProbabilityMeasure_plcpProb lamV lamL R_P
  have hβ' : 0 ≤ betaPrime β σ_bar R α := betaPrime_nonneg hβ hσ.le hR.le
  have hae := aemeasurable_plcpCondSuccessProb lamV lamL p (betaPrime β σ_bar R α) α R_P
    ha_meas hb_meas
  have hint : Integrable (plcpCondSuccessProb p (betaPrime β σ_bar R α) α R_P a_P b_P)
      (plcpProb lamV lamL R_P) :=
    Integrable.of_bound hae.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (plcpCondSuccessProb_pos ..).le]
      exact plcpCondSuccessProb_le_one hp0 hp1 hβ' a_P b_P ω)
  rw [plcpDetectionSuccessProb_def, integral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun ω ↦ (plcpCondSuccessProb_pos ..).le) hint]
  have hsupp : Function.support (plcpCondSuccessProb p (betaPrime β σ_bar R α) α R_P a_P b_P) =
      univ := eq_univ_iff_forall.mpr fun ω ↦ (plcpCondSuccessProb_pos ..).ne'
  simp [hsupp]

/-- Upper bound `plcpDetectionSuccessProb ≤ 1`. -/
theorem plcpDetectionSuccessProb_le_one (lamV lamL : ℝ) {p β σ_bar R α R_P : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hβ : 0 ≤ β) (hσ : 0 < σ_bar) (hR : 0 < R)
    (a_P b_P : ℝ × ℝ → ℝ) :
    plcpDetectionSuccessProb lamV lamL p β σ_bar R α R_P a_P b_P ≤ 1 := by
  have _ : IsProbabilityMeasure (plcpProb lamV lamL R_P) :=
    isProbabilityMeasure_plcpProb lamV lamL R_P
  have hβ' : 0 ≤ betaPrime β σ_bar R α := betaPrime_nonneg hβ hσ.le hR.le
  rw [plcpDetectionSuccessProb_def]
  by_cases hint : Integrable (plcpCondSuccessProb p (betaPrime β σ_bar R α) α R_P a_P b_P)
      (plcpProb lamV lamL R_P)
  · calc ∫ ω, plcpCondSuccessProb p (betaPrime β σ_bar R α) α R_P a_P b_P ω
          ∂(plcpProb lamV lamL R_P)
        ≤ ∫ _, (1 : ℝ) ∂(plcpProb lamV lamL R_P) :=
          integral_mono hint (integrable_const 1) fun ω ↦
            plcpCondSuccessProb_le_one hp0 hp1 hβ' a_P b_P ω
      _ = 1 := by simp
  · rw [integral_undef hint]; exact zero_le_one

private lemma stronglyMeasurable_intervalIntegral_one_sub_cf {p β_SF' α : ℝ}
    {a b : ℝ × ℝ → ℝ} (ha_meas : Measurable a) (hb_meas : Measurable b) (hab : ∀ x, a x ≤ b x) :
    StronglyMeasurable (fun x : ℝ × ℝ ↦ ∫ v in (a x)..(b x),
      (1 - condSuccessFactor p β_SF' α (plcpInterferingDist x.1 x.2 v))) := by
  let F : ℝ × ℝ → ℝ → ℝ := fun x v ↦
    if a x < v ∧ v ≤ b x then
      1 - condSuccessFactor p β_SF' α (plcpInterferingDist x.1 x.2 v) else 0
  have hF : Measurable (uncurry F) := Measurable.ite
    ((measurableSet_lt (ha_meas.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd (hb_meas.comp measurable_fst)))
    (by simp_rw [condSuccessFactor_def, plcpInterferingDist_def]; fun_prop) measurable_const
  rw [show (fun x : ℝ × ℝ ↦ ∫ v in (a x)..(b x),
      (1 - condSuccessFactor p β_SF' α (plcpInterferingDist x.1 x.2 v))) =
      fun x : ℝ × ℝ ↦ ∫ v : ℝ, F x v from funext fun x ↦ by
    rw [intervalIntegral.integral_of_le (hab x), ← integral_indicator measurableSet_Ioc]
    congr 1 with v; by_cases hv : a x < v ∧ v ≤ b x <;> simp [F, hv]]
  exact hF.stronglyMeasurable.integral_prod_right

private lemma plp_integrable_of_supp {lamL R_max M : ℝ} {g : ℝ × ℝ → ℝ}
    (hsm : StronglyMeasurable g) (hbd : ∀ x ∈ Ioc 0 R_max ×ˢ Ico 0 (2 * Real.pi), ‖g x‖ ≤ M)
    (hsupp : ∀ x : ℝ × ℝ, R_max < x.1 → g x = 0) :
    Integrable g (plpLineIntensity2D lamL) := by
  let S : Set (ℝ × ℝ) := Ioc 0 R_max ×ˢ Ico 0 (2 * Real.pi)
  have hS : MeasurableSet S := measurableSet_Ioc.prod measurableSet_Ico
  have hS_fin : (plpLineIntensity2D lamL) S < ∞ := by
    rw [plpLineIntensity2D_def, smul_apply, smul_eq_mul, Measure.restrict_apply hS]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top <| (measure_mono inter_subset_left).trans_lt ?_
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ico]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hae := plpLineIntensity2D_def lamL ▸
    Measure.ae_smul_measure (ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ico)) _
  rw [integrable_congr (g := S.indicator g) (hae.mono fun x hx ↦ by
    by_cases hxS : x ∈ S <;> simp only [hxS, indicator_of_mem, not_false_eq_true,
      indicator_of_notMem]
    exact hsupp x (not_le.mp fun h ↦ hxS ⟨⟨hx.1, h⟩, hx.2⟩)), integrable_indicator_iff hS]
  exact (integrableOn_const (C := M) (hs := hS_fin.ne)).mono' hsm.aestronglyMeasurable.restrict
    ((ae_restrict_iff' hS).mpr (ae_of_all _ hbd))

private lemma integrable_plp_one_sub_exp_one_sub_cf
    {lamV lamL p β_SF' α : ℝ} {a_P b_P : ℝ × ℝ → ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hβ : 0 ≤ β_SF') (hlamV : 0 ≤ lamV) (ha_meas : Measurable a_P) (hb_meas : Measurable b_P)
    (hab : ∀ x, a_P x ≤ b_P x)
    (hint_seg : Integrable (fun x : ℝ × ℝ ↦ min (b_P x - a_P x) 1) (plpLineIntensity2D lamL)) :
    Integrable (fun x : ℝ × ℝ ↦ 1 - Real.exp (- lamV * ∫ v in (a_P x)..(b_P x),
      (1 - condSuccessFactor p β_SF' α (plcpInterferingDist x.1 x.2 v))))
      (plpLineIntensity2D lamL) := by
  have hsm_int := stronglyMeasurable_intervalIntegral_one_sub_cf (p := p) (β_SF' := β_SF')
    (α := α) ha_meas hb_meas hab
  have hsm : StronglyMeasurable (fun x : ℝ × ℝ ↦ 1 - Real.exp (- lamV * ∫ v in (a_P x)..(b_P x),
      (1 - condSuccessFactor p β_SF' α (plcpInterferingDist x.1 x.2 v)))) :=
    ((continuous_sub_left (1 : ℝ)).comp
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).comp_stronglyMeasurable
      hsm_int
  refine (hint_seg.const_mul (max lamV 1)).mono' hsm.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  set I := ∫ v in (a_P x)..(b_P x),
    (1 - condSuccessFactor p β_SF' α (plcpInterferingDist x.1 x.2 v))
  have hi : IntervalIntegrable (fun v ↦
      1 - condSuccessFactor p β_SF' α (plcpInterferingDist x.1 x.2 v)) volume (a_P x) (b_P x) :=
    intervalIntegrable_one_sub_cf_Icc hp0 hp1 hβ (measurable_plcpInterferingDist x.1 x.2)
      (plcpInterferingDist_nonneg x.1 x.2) (a_P x) (b_P x)
  have hI0 : 0 ≤ I := intervalIntegral.integral_nonneg (hab x) fun v _ ↦
    sub_nonneg.mpr (condSuccessFactor_le_one hp0.le hβ (plcpInterferingDist_nonneg x.1 x.2 v))
  have hI1 : I ≤ b_P x - a_P x := by
    have hm := intervalIntegral.integral_mono_on (hab x) hi
      (intervalIntegrable_const (c := (1 : ℝ))) fun v _ ↦ by
        linarith [condSuccessFactor_nonneg (α := α) hp0.le hp1 hβ
          (plcpInterferingDist_nonneg x.1 x.2 v)]
    rwa [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hm
  have hnn : 0 ≤ 1 - Real.exp (- lamV * I) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlamV) hI0))
  rw [Real.norm_of_nonneg hnn]
  have hle_t : 1 - Real.exp (- lamV * I) ≤ lamV * (b_P x - a_P x) := by
    linarith [Real.add_one_le_exp (- lamV * I), mul_le_mul_of_nonneg_left hI1 hlamV]
  have hle_1 : 1 - Real.exp (- lamV * I) ≤ 1 := by linarith [Real.exp_pos (- lamV * I)]
  have hle_min : 1 - Real.exp (- lamV * I) ≤ min (lamV * (b_P x - a_P x)) 1 :=
    le_min hle_t hle_1
  rcases le_total (b_P x - a_P x) 1 with hba | hba
  · rw [min_eq_left hba]
    refine hle_min.trans ((min_le_left _ _).trans ?_)
    exact mul_le_mul_of_nonneg_right (le_max_left lamV 1) (sub_nonneg.mpr (hab x))
  · rw [min_eq_right hba, mul_one]
    exact hle_min.trans ((min_le_right _ _).trans (le_max_right lamV 1))

private lemma integrableOn_plp_outer_theta {lamV lamL p β_SF' α : ℝ} {a_P b_P : ℝ × ℝ → ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hβ : 0 ≤ β_SF') (hlamV : 0 ≤ lamV) (hlamL : 0 < lamL)
    (ha_meas : Measurable a_P) (hb_meas : Measurable b_P) (hab : ∀ x, a_P x ≤ b_P x)
    (hint_seg : Integrable (fun x : ℝ × ℝ ↦ min (b_P x - a_P x) 1) (plpLineIntensity2D lamL)) :
    IntegrableOn (fun r : ℝ ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (1 - Real.exp (- lamV * ∫ v in (a_P (r, θ))..(b_P (r, θ)),
        (1 - condSuccessFactor p β_SF' α (plcpInterferingDist r θ v))))) (Ioi 0) volume := by
  have h_int := integrable_plp_one_sub_exp_one_sub_cf (α := α) hp0 hp1 hβ hlamV
    ha_meas hb_meas hab hint_seg
  rw [plpLineIntensity2D_def, integrable_smul_measure (ENNReal.ofReal_pos.mpr hlamL).ne'
    ENNReal.ofReal_ne_top, Measure.volume_eq_prod, ← Measure.prod_restrict] at h_int
  have h_left := h_int.integral_prod_left
  refine h_left.congr (ae_of_all _ fun r ↦ ?_)
  dsimp only
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le Real.two_pi_pos.le]

private lemma intervalIntegrable_plp_theta {lamV p β_SF' α : ℝ} {a_P b_P : ℝ × ℝ → ℝ}
    (hp0 : 0 < p) (hβ : 0 ≤ β_SF') (hlamV : 0 ≤ lamV)
    (ha_meas : Measurable a_P) (hb_meas : Measurable b_P) (hab : ∀ x, a_P x ≤ b_P x) (r : ℝ) :
    IntervalIntegrable (fun θ : ℝ ↦ 1 - Real.exp (- lamV * ∫ v in (a_P (r, θ))..(b_P (r, θ)),
      (1 - condSuccessFactor p β_SF' α (plcpInterferingDist r θ v))))
      volume 0 (2 * Real.pi) := by
  rw [intervalIntegrable_iff]
  change IntegrableOn _ (Ioc (min 0 (2 * Real.pi)) (max 0 (2 * Real.pi))) volume
  have hsm_int := stronglyMeasurable_intervalIntegral_one_sub_cf (p := p) (β_SF' := β_SF')
    (α := α) ha_meas hb_meas hab
  have hsm : StronglyMeasurable (fun θ : ℝ ↦ 1 - Real.exp (- lamV *
      ∫ v in (a_P (r, θ))..(b_P (r, θ)),
        (1 - condSuccessFactor p β_SF' α (plcpInterferingDist r θ v)))) :=
    (((continuous_sub_left (1 : ℝ)).comp
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).comp_stronglyMeasurable
      hsm_int).comp_measurable (measurable_const.prodMk measurable_id)
  refine (integrableOn_const (C := (1 : ℝ))
      (hs := (measure_Ioc_lt_top (μ := volume)).ne)).mono'
    hsm.aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun θ _ ↦ ?_))
  have hI0 : 0 ≤ ∫ v in (a_P (r, θ))..(b_P (r, θ)),
      (1 - condSuccessFactor p β_SF' α (plcpInterferingDist r θ v)) :=
    intervalIntegral.integral_nonneg (hab (r, θ)) fun v _ ↦
      sub_nonneg.mpr (condSuccessFactor_le_one hp0.le hβ (plcpInterferingDist_nonneg r θ v))
  have hnn : 0 ≤ 1 - Real.exp (- lamV * ∫ v in (a_P (r, θ))..(b_P (r, θ)),
      (1 - condSuccessFactor p β_SF' α (plcpInterferingDist r θ v))) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlamV) hI0))
  rw [Real.norm_of_nonneg hnn]
  linarith [Real.exp_pos (- lamV * ∫ v in (a_P (r, θ))..(b_P (r, θ)),
    (1 - condSuccessFactor p β_SF' α (plcpInterferingDist r θ v)))]

/-- **Range antitonicity (`main.tex:738-743`)**: `plcpDetectionSuccessProb` is antitone in target
range `r > 0`. -/
theorem plcpDetectionSuccessProb_antitone_R
    {lamV lamL p β σ_bar α R_P r₁ r₂ : ℝ} {a_P b_P : ℝ × ℝ → ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hβ : 0 ≤ β) (hσ : 0 < σ_bar) (hα : 0 ≤ α)
    (hlamV : 0 ≤ lamV) (hlamL : 0 ≤ lamL) (hR_P : 0 < R_P)
    (ha_meas : Measurable a_P) (hb_meas : Measurable b_P) (hab : ∀ x, a_P x ≤ b_P x)
    (hint_seg : Integrable (fun x : ℝ × ℝ ↦ min (b_P x - a_P x) 1) (plpLineIntensity2D lamL))
    (hr1 : 0 < r₁) (hr : r₁ ≤ r₂) :
    plcpDetectionSuccessProb lamV lamL p β σ_bar r₂ α R_P a_P b_P ≤
      plcpDetectionSuccessProb lamV lamL p β σ_bar r₁ α R_P a_P b_P := by
  have hr2 : 0 < r₂ := hr1.trans_le hr
  rw [plcp_detectionSuccessProb_eq hp0 hp1 hβ hσ hr2 hlamV hlamL hR_P ha_meas hb_meas hab hint_seg,
    plcp_detectionSuccessProb_eq hp0 hp1 hβ hσ hr1 hlamV hlamL hR_P ha_meas hb_meas hab hint_seg,
    Real.exp_le_exp]
  have hβ1 : 0 ≤ betaPrime β σ_bar r₁ α := betaPrime_nonneg hβ hσ.le hr1.le
  have hβ2 : 0 ≤ betaPrime β σ_bar r₂ α := betaPrime_nonneg hβ hσ.le hr2.le
  have hego : ∫ v in (0 : ℝ)..R_P, (1 - condSuccessFactor p (betaPrime β σ_bar r₁ α) α v) ≤
      ∫ v in (0 : ℝ)..R_P, (1 - condSuccessFactor p (betaPrime β σ_bar r₂ α) α v) :=
    intervalIntegral.integral_mono_on hR_P.le
      (intervalIntegrable_one_sub_cf_zero_Icc hp0 hp1 hβ1 0 R_P le_rfl hR_P.le)
      (intervalIntegrable_one_sub_cf_zero_Icc hp0 hp1 hβ2 0 R_P le_rfl hR_P.le)
      fun v hv ↦ sub_le_sub_left (condSuccessFactor_antitone_R hp0.le hβ hσ hα hv.1 hr1 hr) 1
  rcases eq_or_lt_of_le hlamL with rfl | hlamL_pos
  · simp only [zero_mul, sub_zero]
    linarith [mul_le_mul_of_nonneg_left hego hlamV]
  · have hout1 := integrableOn_plp_outer_theta (α := α) hp0 hp1 hβ1 hlamV hlamL_pos
      ha_meas hb_meas hab hint_seg
    have hout2 := integrableOn_plp_outer_theta (α := α) hp0 hp1 hβ2 hlamV hlamL_pos
      ha_meas hb_meas hab hint_seg
    have hout_mono :
        (∫ r in Ioi (0 : ℝ), ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (1 - Real.exp (- lamV * ∫ v in (a_P (r, θ))..(b_P (r, θ)),
            (1 - condSuccessFactor p (betaPrime β σ_bar r₁ α) α (plcpInterferingDist r θ v))))) ≤
        (∫ r in Ioi (0 : ℝ), ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (1 - Real.exp (- lamV * ∫ v in (a_P (r, θ))..(b_P (r, θ)),
            (1 - condSuccessFactor p (betaPrime β σ_bar r₂ α) α
              (plcpInterferingDist r θ v))))) := by
      refine setIntegral_mono_on hout1 hout2 measurableSet_Ioi fun r _ ↦ ?_
      refine intervalIntegral.integral_mono_on Real.two_pi_pos.le
        (intervalIntegrable_plp_theta hp0 hβ1 hlamV ha_meas hb_meas hab r)
        (intervalIntegrable_plp_theta hp0 hβ2 hlamV ha_meas hb_meas hab r) fun θ _ ↦ ?_
      refine sub_le_sub_left (Real.exp_le_exp.mpr ?_) 1
      rw [neg_mul, neg_mul]
      refine neg_le_neg (mul_le_mul_of_nonneg_left ?_ hlamV)
      refine intervalIntegral.integral_mono_on (hab (r, θ))
        (intervalIntegrable_one_sub_cf_Icc hp0 hp1 hβ1 (measurable_plcpInterferingDist r θ)
          (plcpInterferingDist_nonneg r θ) (a_P (r, θ)) (b_P (r, θ)))
        (intervalIntegrable_one_sub_cf_Icc hp0 hp1 hβ2 (measurable_plcpInterferingDist r θ)
          (plcpInterferingDist_nonneg r θ) (a_P (r, θ)) (b_P (r, θ)))
        fun v _ ↦ sub_le_sub_left (condSuccessFactor_antitone_R hp0.le hβ hσ hα
          (plcpInterferingDist_nonneg r θ v) hr1 hr) 1
    linarith [mul_le_mul_of_nonneg_left hego hlamV,
      mul_le_mul_of_nonneg_left hout_mono hlamL_pos.le]

/-- Almost-everywhere measurability of `blcpCondSuccessProb` with respect to `blcpProb`. -/
theorem aemeasurable_blcpCondSuccessProb (n_B : ℕ) (lamV R_g p β_SF' α R_B r₀ : ℝ)
    {a_B b_B : ℝ × ℝ → ℝ} (hRg : 0 < R_g) (ha_meas : Measurable a_B) (hb_meas : Measurable b_B) :
    AEMeasurable (blcpCondSuccessProb n_B p β_SF' α R_B r₀ a_B b_B)
      (blcpProb n_B lamV R_g R_B) := by
  classical
  have := sigmaFinite_ofReal_smul (volume.restrict (Icc (0 : ℝ) R_B)) lamV
  have := isProbabilityMeasure_blpSingleStreetLaw (lamV := lamV) hRg
  let u₁ : ℝ → ℝ := (Icc (0 : ℝ) R_B).indicator (fun v ↦ Real.log (condSuccessFactor p β_SF' α v))
  have hu₁_meas : Measurable u₁ :=
    Measurable.indicator (by simp_rw [condSuccessFactor_def]; fun_prop) measurableSet_Icc
  have hf₁_meas : Measurable fun ω₁ : Measure ℝ ↦
      ∫ v in Icc 0 R_B, Real.log (condSuccessFactor p β_SF' α v) ∂ω₁ := by
    rw [show (fun ω₁ : Measure ℝ ↦
        ∫ v in Icc 0 R_B, Real.log (condSuccessFactor p β_SF' α v) ∂ω₁) =
        fun ω₁ ↦ ∫ v, u₁ v ∂(⟨id, measurable_id⟩ : Kernel (Measure ℝ) ℝ) ω₁ from
      funext fun ω₁ ↦ (integral_indicator measurableSet_Icc).symm]
    exact (hu₁_meas.stronglyMeasurable.integral_kernel
      (κ := (⟨id, measurable_id⟩ : Kernel (Measure ℝ) ℝ))).measurable
  let u_good : (ℝ × ℝ) × Measure ℝ → ℝ := fun q ↦ egoFinSet.indicator (fun η ↦
    ∫ v in Icc (a_B q.1) (b_B q.1),
      - Real.log (condSuccessFactor p β_SF' α (blcpInterferingDist r₀ q.1.1 q.1.2 v)) ∂η) q.2
  have hu_good_meas : Measurable u_good :=
    measurable_street_u_good (p := p) (β_SF' := β_SF') (α := α) (r₀ := r₀) ha_meas hb_meas
  have hsum_meas : Measurable fun ω₂ : Fin (n_B - 1) → ((ℝ × ℝ) × Measure ℝ) ↦
      ∑ i : Fin (n_B - 1), - u_good (ω₂ i) :=
    Finset.measurable_sum Finset.univ fun i _ ↦
      (hu_good_meas.comp (measurable_pi_apply i)).neg
  have hae_fin : ∀ᵐ ω₂ ∂(Measure.pi fun _ : Fin (n_B - 1) ↦ blpSingleStreetLaw lamV R_g),
      ∀ i, (ω₂ i).2 ∈ egoFinSet := ae_all_iff.mpr fun i ↦
    ((blpSingleStreetLaw_def lamV R_g ▸ Measure.quasiMeasurePreserving_snd).comp
      (measurePreserving_eval _ i).quasiMeasurePreserving).ae
      (ae_mem_egoFinSet_lineVehicleLaw lamV)
  have hprod_ae : (fun ω : Measure ℝ × (Fin (n_B - 1) → ((ℝ × ℝ) × Measure ℝ)) ↦
      Real.exp (∫ v in Icc 0 R_B, Real.log (condSuccessFactor p β_SF' α v) ∂ω.1 +
        ∑ i : Fin (n_B - 1), - u_good (ω.2 i))) =ᵐ[blcpProb n_B lamV R_g R_B]
      blcpCondSuccessProb n_B p β_SF' α R_B r₀ a_B b_B := by
    rw [blcpProb_def]
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hae_fin] with ω hω
    rw [blcpCondSuccessProb_def]
    congr 2
    exact Finset.sum_congr rfl fun i _ ↦ by simp [u_good, hω i, integral_neg]
  exact (((hf₁_meas.comp measurable_fst).add
    (hsum_meas.comp measurable_snd)).exp).aemeasurable.congr hprod_ae

/-- Strict positivity of `blcpDetectionSuccessProb` under standard channel and measurability
hypotheses. -/
theorem blcpDetectionSuccessProb_pos (n_B : ℕ) {lamV R_g p β σ_bar R α R_B r₀ : ℝ}
    {a_B b_B : ℝ × ℝ → ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hβ : 0 ≤ β) (hσ : 0 < σ_bar)
    (hR : 0 < R) (hRg : 0 < R_g) (ha_meas : Measurable a_B) (hb_meas : Measurable b_B) :
    0 < blcpDetectionSuccessProb n_B lamV R_g p β σ_bar R α R_B r₀ a_B b_B := by
  have _ : IsProbabilityMeasure (blcpProb n_B lamV R_g R_B) :=
    isProbabilityMeasure_blcpProb n_B hRg
  have hβ' : 0 ≤ betaPrime β σ_bar R α := betaPrime_nonneg hβ hσ.le hR.le
  have hae := aemeasurable_blcpCondSuccessProb n_B lamV R_g p (betaPrime β σ_bar R α) α R_B r₀
    hRg ha_meas hb_meas
  have hint : Integrable (blcpCondSuccessProb n_B p (betaPrime β σ_bar R α) α R_B r₀ a_B b_B)
      (blcpProb n_B lamV R_g R_B) :=
    Integrable.of_bound hae.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (blcpCondSuccessProb_pos ..).le]
      exact blcpCondSuccessProb_le_one hp0 hp1 hβ' a_B b_B ω)
  rw [blcpDetectionSuccessProb_def, integral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun ω ↦ (blcpCondSuccessProb_pos ..).le) hint]
  have hsupp : Function.support
      (blcpCondSuccessProb n_B p (betaPrime β σ_bar R α) α R_B r₀ a_B b_B) = univ :=
    eq_univ_iff_forall.mpr fun ω ↦ (blcpCondSuccessProb_pos ..).ne'
  simp [hsupp]

/-- Upper bound `blcpDetectionSuccessProb ≤ 1`. -/
theorem blcpDetectionSuccessProb_le_one (n_B : ℕ) {lamV R_g p β σ_bar R α R_B r₀ : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hβ : 0 ≤ β) (hσ : 0 < σ_bar) (hR : 0 < R) (hRg : 0 < R_g)
    (a_B b_B : ℝ × ℝ → ℝ) :
    blcpDetectionSuccessProb n_B lamV R_g p β σ_bar R α R_B r₀ a_B b_B ≤ 1 := by
  have _ : IsProbabilityMeasure (blcpProb n_B lamV R_g R_B) :=
    isProbabilityMeasure_blcpProb n_B hRg
  have hβ' : 0 ≤ betaPrime β σ_bar R α := betaPrime_nonneg hβ hσ.le hR.le
  rw [blcpDetectionSuccessProb_def]
  by_cases hint : Integrable
      (blcpCondSuccessProb n_B p (betaPrime β σ_bar R α) α R_B r₀ a_B b_B)
      (blcpProb n_B lamV R_g R_B)
  · calc ∫ ω, blcpCondSuccessProb n_B p (betaPrime β σ_bar R α) α R_B r₀ a_B b_B ω
          ∂(blcpProb n_B lamV R_g R_B)
        ≤ ∫ _, (1 : ℝ) ∂(blcpProb n_B lamV R_g R_B) :=
          integral_mono hint (integrable_const 1) fun ω ↦
            blcpCondSuccessProb_le_one hp0 hp1 hβ' a_B b_B ω
      _ = 1 := by simp
  · rw [integral_undef hint]; exact zero_le_one

private lemma stronglyMeasurable_intervalIntegral_one_sub_cf_blcp {p β_SF' α r₀ : ℝ}
    {a b : ℝ × ℝ → ℝ} (ha_meas : Measurable a) (hb_meas : Measurable b) (hab : ∀ x, a x ≤ b x) :
    StronglyMeasurable (fun x : ℝ × ℝ ↦ ∫ v in (a x)..(b x),
      (1 - condSuccessFactor p β_SF' α (blcpInterferingDist r₀ x.1 x.2 v))) := by
  let F : ℝ × ℝ → ℝ → ℝ := fun x v ↦
    if a x < v ∧ v ≤ b x then
      1 - condSuccessFactor p β_SF' α (blcpInterferingDist r₀ x.1 x.2 v) else 0
  have hF : Measurable (uncurry F) := Measurable.ite
    ((measurableSet_lt (ha_meas.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd (hb_meas.comp measurable_fst)))
    (by simp_rw [condSuccessFactor_def, blcpInterferingDist_def]; fun_prop) measurable_const
  rw [show (fun x : ℝ × ℝ ↦ ∫ v in (a x)..(b x),
      (1 - condSuccessFactor p β_SF' α (blcpInterferingDist r₀ x.1 x.2 v))) =
      fun x : ℝ × ℝ ↦ ∫ v : ℝ, F x v from funext fun x ↦ by
    rw [intervalIntegral.integral_of_le (hab x), ← integral_indicator measurableSet_Ioc]
    congr 1 with v; by_cases hv : a x < v ∧ v ≤ b x <;> simp [F, hv]]
  exact hF.stronglyMeasurable.integral_prod_right

private lemma blcp_exp_theta_integrable {lamV R_g p β_SF' α r₀ : ℝ} {a_B b_B : ℝ × ℝ → ℝ}
    (hp0 : 0 < p) (hβ : 0 ≤ β_SF') (hlamV : 0 ≤ lamV) (hRg : 0 < R_g)
    (ha_meas : Measurable a_B) (hb_meas : Measurable b_B) (hab : ∀ x, a_B x ≤ b_B x) :
    let g : ℝ → ℝ → ℝ := fun r θ ↦ Real.exp (- lamV * ∫ v in (a_B (r, θ))..(b_B (r, θ)),
      (1 - condSuccessFactor p β_SF' α (blcpInterferingDist r₀ r θ v)))
    (∀ r θ, 0 ≤ g r θ ∧ g r θ ≤ 1) ∧
      (∀ r, IntervalIntegrable (g r) volume 0 (2 * Real.pi)) ∧
      IntervalIntegrable (fun r ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), g r θ) volume 0 R_g := by
  intro g
  have hbd : ∀ r θ, 0 ≤ g r θ ∧ g r θ ≤ 1 := fun r θ ↦ by
    have hI0 : 0 ≤ ∫ v in (a_B (r, θ))..(b_B (r, θ)),
        (1 - condSuccessFactor p β_SF' α (blcpInterferingDist r₀ r θ v)) :=
      intervalIntegral.integral_nonneg (hab (r, θ)) fun v _ ↦
        sub_nonneg.mpr (condSuccessFactor_le_one hp0.le hβ (blcpInterferingDist_nonneg r₀ r θ v))
    exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlamV) hI0)⟩
  have hsm_int := stronglyMeasurable_intervalIntegral_one_sub_cf_blcp (p := p) (β_SF' := β_SF')
    (α := α) (r₀ := r₀) ha_meas hb_meas hab
  have hsm : StronglyMeasurable (uncurry g) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).comp_stronglyMeasurable hsm_int
  refine ⟨hbd, fun r ↦ (intervalIntegrable_iff_integrableOn_Icc_of_le Real.two_pi_pos.le).mpr <|
      (integrableOn_const (C := (1 : ℝ)) (hs := (measure_Icc_lt_top (μ := volume)).ne)).mono'
        (hsm.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        ((ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _ fun θ _ ↦ by
          rw [Real.norm_of_nonneg (hbd r θ).1]; exact (hbd r θ).2)), ?_⟩
  have hF : Measurable fun z : ℝ × ℝ ↦ if 0 < z.2 ∧ z.2 ≤ 2 * Real.pi then g z.1 z.2 else 0 :=
    Measurable.ite ((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)) hsm.measurable measurable_const
  have heq : (fun r ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), g r θ) =
      fun r ↦ ∫ θ, if 0 < θ ∧ θ ≤ 2 * Real.pi then g r θ else 0 := funext fun r ↦ by
    rw [intervalIntegral.integral_of_le Real.two_pi_pos.le, ← integral_indicator measurableSet_Ioc]
    congr 1 with θ; by_cases h : 0 < θ ∧ θ ≤ 2 * Real.pi <;> simp [g, h]
  refine (intervalIntegrable_iff_integrableOn_Icc_of_le hRg.le).mpr <|
    (integrableOn_const (C := 2 * Real.pi)
        (hs := (measure_Icc_lt_top (μ := volume)).ne)).mono'
      (heq ▸ hF.stronglyMeasurable.integral_prod_right).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _ fun r _ ↦ ?_))
  simpa only [Real.norm_eq_abs, sub_zero, one_mul, abs_of_pos Real.two_pi_pos] using
    intervalIntegral.norm_integral_le_of_norm_le_const (f := g r) (a := 0) (b := 2 * Real.pi)
      (C := 1) fun θ _ ↦ by rw [Real.norm_of_nonneg (hbd r θ).1]; exact (hbd r θ).2

/-- **Range antitonicity (`main.tex:743`)**: `blcpDetectionSuccessProb` is antitone in target
range `r > 0`. -/
theorem blcpDetectionSuccessProb_antitone_R
    (n_B : ℕ) {lamV R_g p β σ_bar α R_B r₀ r₁ r₂ : ℝ} {a_B b_B : ℝ × ℝ → ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hβ : 0 ≤ β) (hσ : 0 < σ_bar) (hα : 0 ≤ α)
    (hlamV : 0 ≤ lamV) (hRg : 0 < R_g) (hR_B : 0 < R_B)
    (ha_meas : Measurable a_B) (hb_meas : Measurable b_B) (hab : ∀ x, a_B x ≤ b_B x)
    (hr1 : 0 < r₁) (hr : r₁ ≤ r₂) :
    blcpDetectionSuccessProb n_B lamV R_g p β σ_bar r₂ α R_B r₀ a_B b_B ≤
      blcpDetectionSuccessProb n_B lamV R_g p β σ_bar r₁ α R_B r₀ a_B b_B := by
  have hr2 : 0 < r₂ := hr1.trans_le hr
  rw [blcp_detectionSuccessProb_eq hp0 hp1 hβ hσ hr2 hlamV hRg hR_B ha_meas hb_meas hab,
    blcp_detectionSuccessProb_eq hp0 hp1 hβ hσ hr1 hlamV hRg hR_B ha_meas hb_meas hab]
  have hβ1 : 0 ≤ betaPrime β σ_bar r₁ α := betaPrime_nonneg hβ hσ.le hr1.le
  have hβ2 : 0 ≤ betaPrime β σ_bar r₂ α := betaPrime_nonneg hβ hσ.le hr2.le
  have hego_le : Real.exp (- lamV * ∫ v in (0 : ℝ)..R_B,
        (1 - condSuccessFactor p (betaPrime β σ_bar r₂ α) α v)) ≤
      Real.exp (- lamV * ∫ v in (0 : ℝ)..R_B,
        (1 - condSuccessFactor p (betaPrime β σ_bar r₁ α) α v)) := by
    rw [Real.exp_le_exp, neg_mul, neg_mul, neg_le_neg_iff]
    refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on hR_B.le
      (intervalIntegrable_one_sub_cf_zero_Icc hp0 hp1 hβ1 0 R_B le_rfl hR_B.le)
      (intervalIntegrable_one_sub_cf_zero_Icc hp0 hp1 hβ2 0 R_B le_rfl hR_B.le)
      fun v hv ↦ sub_le_sub_left (condSuccessFactor_antitone_R hp0.le hβ hσ hα hv.1 hr1 hr) 1)
      hlamV
  obtain ⟨hbd1, hθ1, hr1_int⟩ := blcp_exp_theta_integrable (R_g := R_g) (r₀ := r₀)
    hp0 hβ1 hlamV hRg ha_meas hb_meas hab
  obtain ⟨hbd2, hθ2, hr2_int⟩ := blcp_exp_theta_integrable (R_g := R_g) (r₀ := r₀)
    hp0 hβ2 hlamV hRg ha_meas hb_meas hab
  have hstreet_nn : 0 ≤ (1 / (2 * Real.pi * R_g)) * ∫ r in (0 : ℝ)..R_g,
      ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.exp (- lamV * ∫ v in (a_B (r, θ))..(b_B (r, θ)),
        (1 - condSuccessFactor p (betaPrime β σ_bar r₂ α) α
          (blcpInterferingDist r₀ r θ v))) := by
    refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hRg.le fun r _ ↦ ?_)
    exact intervalIntegral.integral_nonneg Real.two_pi_pos.le fun θ _ ↦ (hbd2 r θ).1
  have hstreet_le : (1 / (2 * Real.pi * R_g)) * ∫ r in (0 : ℝ)..R_g,
        ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.exp (- lamV * ∫ v in (a_B (r, θ))..(b_B (r, θ)),
          (1 - condSuccessFactor p (betaPrime β σ_bar r₂ α) α
            (blcpInterferingDist r₀ r θ v))) ≤
      (1 / (2 * Real.pi * R_g)) * ∫ r in (0 : ℝ)..R_g,
        ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.exp (- lamV * ∫ v in (a_B (r, θ))..(b_B (r, θ)),
          (1 - condSuccessFactor p (betaPrime β σ_bar r₁ α) α
            (blcpInterferingDist r₀ r θ v))) := by
    refine mul_le_mul_of_nonneg_left
      (intervalIntegral.integral_mono_on hRg.le hr2_int hr1_int fun r _ ↦ ?_) (by positivity)
    refine intervalIntegral.integral_mono_on Real.two_pi_pos.le (hθ2 r) (hθ1 r) fun θ _ ↦ ?_
    rw [Real.exp_le_exp, neg_mul, neg_mul, neg_le_neg_iff]
    refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on (hab (r, θ))
      (intervalIntegrable_one_sub_cf_Icc hp0 hp1 hβ1 (measurable_blcpInterferingDist r₀ r θ)
        (blcpInterferingDist_nonneg r₀ r θ) (a_B (r, θ)) (b_B (r, θ)))
      (intervalIntegrable_one_sub_cf_Icc hp0 hp1 hβ2 (measurable_blcpInterferingDist r₀ r θ)
        (blcpInterferingDist_nonneg r₀ r θ) (a_B (r, θ)) (b_B (r, θ)))
      fun v _ ↦ sub_le_sub_left (condSuccessFactor_antitone_R hp0.le hβ hσ hα
        (blcpInterferingDist_nonneg r₀ r θ v) hr1 hr) 1) hlamV
  exact mul_le_mul hego_le (pow_le_pow_left₀ hstreet_nn hstreet_le (n_B - 1))
    (pow_nonneg hstreet_nn _) (Real.exp_pos _).le

private lemma expectedDetections_ge_lb {α₀ : Type*} [MeasurableSpace α₀]
    (μ : Measure α₀) (S : Set α₀) (ρ rFn : α₀ → ℝ) (p_det : ℝ → ℝ) (lamV R : ℝ)
    (hlamV : 0 ≤ lamV) (hρ0 : ∀ x ∈ S, 0 ≤ ρ x) (hρ_int : IntegrableOn ρ S μ)
    (hSm : MeasurableSet S)
    (hp_int : IntegrableOn (fun x ↦ lamV * ρ x * p_det (rFn x)) S μ)
    (hp_anti : ∀ x ∈ S, p_det R ≤ p_det (rFn x)) :
    expectedSuccessfulDetectionsLB lamV (∫ x in S, ρ x ∂μ) (p_det R) ≤
      ∫ x in S, lamV * ρ x * p_det (rFn x) ∂μ := by
  rw [expectedSuccessfulDetectionsLB_def]
  have hconst : lamV * (∫ x in S, ρ x ∂μ) * p_det R =
      ∫ x in S, lamV * ρ x * p_det R ∂μ := by
    rw [integral_mul_const, integral_const_mul]
  rw [hconst]
  exact setIntegral_mono_on ((hρ_int.const_mul lamV).mul_const (p_det R)) hp_int hSm
    fun x hx ↦ mul_le_mul_of_nonneg_left (hp_anti x hx) (mul_nonneg hlamV (hρ0 x hx))

/-- **Expected successful detections lower bound (`main.tex:733-736`, BLCP)**: integrating
`lamV * blpPlanarDensity * blcpDetectionSuccessProb(‖q - (0, r₀)‖)` over `radarSector r₀ R Ω` is
bounded below by `expectedSuccessfulDetectionsLB lamV (blpSectorLengthIntegral ...) (p_D(R))`. -/
theorem expectedDetections_radarSector_ge_lb
    (n_B : ℕ) {lamV R_g p β σ_bar α R_B r₀ R Ω : ℝ} {a_B b_B : ℝ × ℝ → ℝ}
    (hlamV : 0 ≤ lamV) (hRg : 0 < R_g) (hR : 0 < R) (hΩ0 : 0 < Ω) (hΩpi : Ω < Real.pi / 2)
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hβ : 0 ≤ β) (hσ : 0 < σ_bar) (hα : 0 ≤ α) (hR_B : 0 < R_B)
    (ha_meas : Measurable a_B) (hb_meas : Measurable b_B) (hab : ∀ x, a_B x ≤ b_B x) :
    expectedSuccessfulDetectionsLB lamV (blpSectorLengthIntegral n_B R_g r₀ R Ω)
        (blcpDetectionSuccessProb n_B lamV R_g p β σ_bar R α R_B r₀ a_B b_B) ≤
      ∫ q in radarSector r₀ R Ω, lamV * blpPlanarDensity n_B R_g (q 0) (q 1) *
        blcpDetectionSuccessProb n_B lamV R_g p β σ_bar
          ‖q - !₂[0, r₀]‖ α R_B r₀ a_B b_B := by
  let p_det : ℝ → ℝ := fun r ↦ blcpDetectionSuccessProb n_B lamV R_g p β σ_bar r α R_B r₀ a_B b_B
  let p_clamp : ℝ → ℝ := fun r ↦ if 0 < r then p_det r else 1
  have hp_anti : Antitone p_clamp := by
    intro r₁ r₂ hr
    by_cases h1 : 0 < r₁ <;> by_cases h2 : 0 < r₂ <;> simp only [p_clamp, h1, h2, ↓reduceIte]
    · exact blcpDetectionSuccessProb_antitone_R n_B hp0 hp1 hβ hσ hα hlamV hRg hR_B
        ha_meas hb_meas hab h1 hr
    · exact absurd (lt_of_lt_of_le h1 hr) h2
    · exact blcpDetectionSuccessProb_le_one n_B hp0 hp1 hβ hσ h2 hRg a_B b_B
    · exact le_rfl
  have hp_clamp_meas : Measurable p_clamp := hp_anti.measurable
  have hp_clamp_nn : ∀ r, 0 ≤ p_clamp r := fun r ↦ by
    dsimp only [p_clamp]
    split_ifs with hr
    · exact (blcpDetectionSuccessProb_pos n_B hp0 hp1 hβ hσ hr hRg ha_meas hb_meas).le
    · exact zero_le_one
  have hp_clamp_le : ∀ r, p_clamp r ≤ 1 := fun r ↦ by
    dsimp only [p_clamp]
    split_ifs with hr
    · exact blcpDetectionSuccessProb_le_one n_B hp0 hp1 hβ hσ hr hRg a_B b_B
    · exact le_rfl
  let S := radarSector r₀ R Ω
  have hSm : MeasurableSet S := by
    dsimp only [S]
    rw [radarSector_eq_forwardTargetSector]
    exact measurableSet_forwardTargetSector r₀ R Ω
  have hsub : S ⊆ Metric.closedBall !₂[0, r₀] R := fun q hq ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (mem_radarSector_iff.mp hq).2
  let ρ : EuclideanSpace ℝ (Fin 2) → ℝ := fun q ↦ blpPlanarDensity n_B R_g (q 0) (q 1)
  have hρ_cont : Continuous ρ := (continuous_blpPlanarDensity hRg).comp
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).prodMk
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1))
  have hρ_int : IntegrableOn ρ S volume :=
    (hρ_cont.continuousOn.integrableOn_compact (isCompact_closedBall _ R)).mono_set hsub
  have hρ_nn : ∀ q ∈ S, 0 ≤ ρ q := fun q _ ↦ blpPlanarDensity_nonneg n_B hRg _ _
  have hdist_meas : Measurable fun q : EuclideanSpace ℝ (Fin 2) ↦ ‖q - !₂[0, r₀]‖ :=
    (continuous_norm.comp (continuous_id.sub continuous_const)).measurable
  have hclamp_int : IntegrableOn (fun q ↦ lamV * ρ q * p_clamp ‖q - !₂[0, r₀]‖) S volume := by
    refine (hρ_int.const_mul lamV).mono'
      (((measurable_const.mul hρ_cont.measurable).mul
        (hp_clamp_meas.comp hdist_meas)).aestronglyMeasurable.restrict) ?_
    refine (ae_restrict_iff' hSm).mpr (ae_of_all _ fun q hq ↦ ?_)
    have hnn : 0 ≤ lamV * ρ q := mul_nonneg hlamV (hρ_nn q hq)
    rw [Real.norm_of_nonneg (mul_nonneg hnn (hp_clamp_nn _))]
    calc lamV * ρ q * p_clamp ‖q - !₂[0, r₀]‖
        ≤ lamV * ρ q * 1 := mul_le_mul_of_nonneg_left (hp_clamp_le _) hnn
      _ = lamV * ρ q := mul_one _
  have hdet_eq : ∀ q ∈ S, p_clamp ‖q - !₂[0, r₀]‖ = p_det ‖q - !₂[0, r₀]‖ := fun q hq ↦ by
    have hne : q ≠ !₂[0, r₀] := by
      have hq' := hq; dsimp only [S] at hq'; rw [radarSector_eq_forwardTargetSector] at hq'
      exact (mem_forwardTargetSector_iff.mp hq').1
    exact ite_eq_left (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  have hp_det_int : IntegrableOn (fun q ↦ lamV * ρ q * p_det ‖q - !₂[0, r₀]‖) S volume :=
    hclamp_int.congr_fun (fun q hq ↦ by dsimp only; rw [hdet_eq q hq]) hSm
  have hp_det_anti : ∀ q ∈ S, p_clamp R ≤ p_clamp ‖q - !₂[0, r₀]‖ :=
    fun q hq ↦ hp_anti (mem_radarSector_iff.mp hq).2
  have hge := expectedDetections_ge_lb volume S ρ (fun q ↦ ‖q - !₂[0, r₀]‖) p_clamp lamV R hlamV
    hρ_nn hρ_int hSm hclamp_int hp_det_anti
  rw [show p_clamp R = p_det R from ite_eq_left hR,
    integral_radarSector_blpPlanarDensity_eq n_B hRg hR hΩ0 hΩpi] at hge
  refine hge.trans_eq (setIntegral_congr_fun hSm fun q hq ↦ ?_)
  rw [hdet_eq q hq]

private lemma measurable_param_needle_uncurry :
    Measurable (fun p : (ℝ × ℝ) × ℝ ↦ (needleOrientedLine p.1.1 p.1.2).param p.2) := by
  have heq : (fun p : (ℝ × ℝ) × ℝ ↦ (needleOrientedLine p.1.1 p.1.2).param p.2) =
      fun p ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm
        ![p.1.2 * Real.cos p.1.1 - p.2 * Real.sin p.1.1,
          p.1.2 * Real.sin p.1.1 + p.2 * Real.cos p.1.1] := by
    ext p i; rw [param_needleOrientedLine_apply]; fin_cases i <;> rfl
  rw [heq]
  exact ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
    (continuous_pi fun i ↦ by fin_cases i <;> dsimp <;> fun_prop)).measurable

private lemma sector_preimage_subset_Icc (x : ℝ × ℝ) {R Ω : ℝ} (hR : 0 ≤ R) :
    {s : ℝ | (needleOrientedLine x.1 x.2).param s ∈ forwardTargetSector 0 R Ω} ⊆
      Icc (-R) R := by
  intro s hs
  rw [mem_ofPred_eq, mem_forwardTargetSector_iff] at hs
  have hnorm_sq : ‖(needleOrientedLine x.1 x.2).param s - !₂[0, 0]‖ ^ 2 = x.2 ^ 2 + s ^ 2 := by
    rw [param_needleOrientedLine_apply, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero,
      Real.norm_eq_abs, sq_abs]
    rw [Real.sq_sqrt (by positivity)]
    linear_combination x.2 ^ 2 * Real.cos_sq_add_sin_sq x.1 + s ^ 2 * Real.sin_sq_add_cos_sq x.1
  have hsq : x.2 ^ 2 + s ^ 2 ≤ R ^ 2 := by
    rw [← hnorm_sq]
    exact sq_le_sq' (by linarith [norm_nonneg ((needleOrientedLine x.1 x.2).param s - !₂[0, 0])])
      hs.2.2
  exact abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg x.2]) hR

private lemma antitone_ite_pos {p_det : ℝ → ℝ}
    (hp_anti : ∀ r₁ r₂, 0 < r₁ → r₁ ≤ r₂ → p_det r₂ ≤ p_det r₁)
    (hp_le : ∀ r, 0 < r → p_det r ≤ 1) :
    Antitone (fun r : ℝ ↦ if 0 < r then p_det r else 1) := by
  intro r₁ r₂ hr
  by_cases h1 : 0 < r₁ <;> by_cases h2 : 0 < r₂ <;> simp only [h1, h2, ↓reduceIte]
  · exact hp_anti r₁ r₂ h1 hr
  · exact absurd (lt_of_lt_of_le h1 hr) h2
  · exact hp_le r₂ h2
  · exact le_rfl

private lemma expectedDetections_plp_ego_ge {lamV R : ℝ}
    (hlamV : 0 ≤ lamV) (hR : 0 < R) (p_det : ℝ → ℝ)
    (hp_anti : ∀ r₁ r₂, 0 < r₁ → r₁ ≤ r₂ → p_det r₂ ≤ p_det r₁)
    (hp_nn : ∀ r, 0 < r → 0 ≤ p_det r) (hp_le : ∀ r, 0 < r → p_det r ≤ 1) :
    lamV * R * p_det R ≤ lamV * ∫ v in Ioc 0 R, p_det v := by
  let p_clamp : ℝ → ℝ := fun r ↦ if 0 < r then p_det r else 1
  have hp_clamp_anti : Antitone p_clamp := antitone_ite_pos hp_anti hp_le
  have hclamp_R : p_clamp R = p_det R := ite_eq_left hR
  have hego_int : IntegrableOn p_clamp (Ioc 0 R) volume :=
    (integrableOn_const (C := (1 : ℝ)) (hs := (measure_Ioc_lt_top (μ := volume)).ne)).mono'
      hp_clamp_anti.measurable.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun v _ ↦ by
        dsimp only [p_clamp]; split_ifs with hv
        · rw [Real.norm_of_nonneg (hp_nn v hv)]; exact hp_le v hv
        · norm_num))
  have hconst : ∫ _ in Ioc (0 : ℝ) R, p_det R = R * p_det R := by
    rw [setIntegral_const, Real.volume_real_Ioc_of_le hR.le, sub_zero, smul_eq_mul]
  have h1 : R * p_det R ≤ ∫ v in Ioc 0 R, p_clamp v := by
    rw [← hconst]
    refine setIntegral_mono_on (integrableOn_const (C := p_det R)
        (hs := (measure_Ioc_lt_top (μ := volume)).ne)) hego_int
      measurableSet_Ioc fun v hv ↦ hclamp_R ▸ hp_clamp_anti hv.2
  have h2 : ∫ v in Ioc 0 R, p_clamp v = ∫ v in Ioc 0 R, p_det v :=
    setIntegral_congr_fun measurableSet_Ioc fun v hv ↦ ite_eq_left hv.1
  rw [h2] at h1
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h1 hlamV

private lemma measurable_param_needle (θ r : ℝ) :
    Measurable (needleOrientedLine θ r).param := by
  have heq : (needleOrientedLine θ r).param = fun s : ℝ ↦
      (EuclideanSpace.equiv (Fin 2) ℝ).symm
        ![r * Real.cos θ - s * Real.sin θ, r * Real.sin θ + s * Real.cos θ] := by
    ext s i; rw [param_needleOrientedLine_apply]; fin_cases i <;> rfl
  rw [heq]
  exact ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
    (continuous_pi fun i ↦ by fin_cases i <;> dsimp <;> fun_prop)).measurable

private lemma measurableSet_sector_slice (θ r R Ω : ℝ) :
    MeasurableSet {s : ℝ | (needleOrientedLine θ r).param s ∈ forwardTargetSector 0 R Ω} :=
  (measurableSet_forwardTargetSector 0 R Ω).preimage (measurable_param_needle θ r)

private def sectorClampSlice (R Ω : ℝ) (p_clamp : ℝ → ℝ) (x : ℝ × ℝ) (s : ℝ) : ℝ :=
  {s : ℝ | (needleOrientedLine x.1 x.2).param s ∈ forwardTargetSector 0 R Ω}.indicator
    (fun s ↦ p_clamp ‖(needleOrientedLine x.1 x.2).param s‖) s

private lemma measurable_sectorClampSlice {R Ω : ℝ} {p_clamp : ℝ → ℝ}
    (hp_meas : Measurable p_clamp) :
    Measurable (uncurry (sectorClampSlice R Ω p_clamp)) := by
  let S : Set ((ℝ × ℝ) × ℝ) :=
    {q | (needleOrientedLine q.1.1 q.1.2).param q.2 ∈ forwardTargetSector 0 R Ω}
  have hSm : MeasurableSet S :=
    (measurableSet_forwardTargetSector 0 R Ω).preimage measurable_param_needle_uncurry
  have heq : uncurry (sectorClampSlice R Ω p_clamp) =
      S.indicator (fun q ↦ p_clamp ‖(needleOrientedLine q.1.1 q.1.2).param q.2‖) := by
    ext ⟨x, s⟩
    dsimp only [uncurry, sectorClampSlice]
    by_cases hs : (needleOrientedLine x.1 x.2).param s ∈ forwardTargetSector 0 R Ω
    · rw [Set.indicator_of_mem (show s ∈ _ from hs),
        Set.indicator_of_mem (show (x, s) ∈ S from hs)]
    · rw [Set.indicator_of_notMem (show s ∉ _ from hs),
        Set.indicator_of_notMem (show (x, s) ∉ S from hs)]
  rw [heq]
  exact (hp_meas.comp (continuous_norm.measurable.comp measurable_param_needle_uncurry)).indicator
    hSm

private lemma integrable_sectorClampSlice {R Ω : ℝ} (hR : 0 < R) {p_clamp : ℝ → ℝ}
    (hp_meas : Measurable p_clamp) (hp_nn : ∀ r, 0 ≤ p_clamp r) (hp_le : ∀ r, p_clamp r ≤ 1)
    (x : ℝ × ℝ) :
    Integrable (sectorClampSlice R Ω p_clamp x) volume := by
  have hm : Measurable (sectorClampSlice R Ω p_clamp x) :=
    (hp_meas.comp (continuous_norm.measurable.comp (measurable_param_needle x.1 x.2))).indicator
      (measurableSet_sector_slice x.1 x.2 R Ω)
  refine ((integrableOn_const (s := Icc (-R) R) (C := (1 : ℝ))
      (hs := (measure_Icc_lt_top (μ := volume)).ne)).integrable_indicator
    measurableSet_Icc).mono' hm.aestronglyMeasurable (ae_of_all _ fun s ↦ ?_)
  dsimp only [sectorClampSlice]
  by_cases hs : (needleOrientedLine x.1 x.2).param s ∈ forwardTargetSector 0 R Ω
  · have hs' : s ∈ {s : ℝ | (needleOrientedLine x.1 x.2).param s ∈ forwardTargetSector 0 R Ω} := hs
    rw [Set.indicator_of_mem hs', Set.indicator_of_mem (sector_preimage_subset_Icc x hR.le hs),
      Real.norm_of_nonneg (hp_nn _)]
    exact hp_le _
  · have hs' : s ∉ {s : ℝ | (needleOrientedLine x.1 x.2).param s ∈ forwardTargetSector 0 R Ω} := hs
    rw [Set.indicator_of_notMem hs', norm_zero]
    exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) s

private lemma sectorClampSlice_bounds {R Ω : ℝ} (hR : 0 < R) {p_clamp : ℝ → ℝ}
    (hp_meas : Measurable p_clamp) (hp_anti : Antitone p_clamp)
    (hp_nn : ∀ r, 0 ≤ p_clamp r) (hp_le : ∀ r, p_clamp r ≤ 1) (x : ℝ × ℝ) :
    p_clamp R * lineSegmentLengthInSector x.1 x.2 R Ω ≤
        ∫ s : ℝ, sectorClampSlice R Ω p_clamp x s ∧
      ‖∫ s : ℝ, sectorClampSlice R Ω p_clamp x s‖ ≤
        lineSegmentLengthInSector x.1 x.2 R Ω := by
  let Sx : Set ℝ := {s | (needleOrientedLine x.1 x.2).param s ∈ forwardTargetSector 0 R Ω}
  have hSx_meas : MeasurableSet Sx := measurableSet_sector_slice x.1 x.2 R Ω
  have hSx_fin : volume Sx < ∞ :=
    (measure_mono (sector_preimage_subset_Icc x hR.le)).trans_lt (measure_Icc_lt_top (μ := volume))
  have hf_int := integrable_sectorClampSlice (Ω := Ω) hR hp_meas hp_nn hp_le x
  have hzero_vec : (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) = 0 := by ext i; fin_cases i <;> rfl
  have hint_eq : (∫ s, sectorClampSlice R Ω p_clamp x s) =
      ∫ s in Sx, p_clamp ‖(needleOrientedLine x.1 x.2).param s‖ :=
    integral_indicator hSx_meas
  have hf_on : IntegrableOn (fun s ↦ p_clamp ‖(needleOrientedLine x.1 x.2).param s‖) Sx volume :=
    (integrable_indicator_iff hSx_meas).mp hf_int
  refine ⟨?_, ?_⟩
  · have hc : ∫ _ in Sx, p_clamp R = p_clamp R * lineSegmentLengthInSector x.1 x.2 R Ω := by
      rw [setIntegral_const, smul_eq_mul, mul_comm, lineSegmentLengthInSector_def]
    rw [hint_eq, ← hc]
    refine setIntegral_mono_on (integrableOn_const (C := p_clamp R) (hs := hSx_fin.ne)) hf_on
      hSx_meas fun s hs ↦ ?_
    have hs' := mem_forwardTargetSector_iff.mp hs
    rw [hzero_vec, sub_zero, sub_zero] at hs'
    exact hp_anti hs'.2.2
  · have hnn : 0 ≤ ∫ s, sectorClampSlice R Ω p_clamp x s :=
      integral_nonneg fun s ↦ Set.indicator_nonneg (fun _ _ ↦ hp_nn _) s
    rw [Real.norm_of_nonneg hnn]
    have h1 : (∫ s, sectorClampSlice R Ω p_clamp x s) ≤
        ∫ s, Sx.indicator (fun _ ↦ (1 : ℝ)) s := by
      refine integral_mono hf_int ((integrable_indicator_iff hSx_meas).mpr
        (integrableOn_const (C := (1 : ℝ)) (hs := hSx_fin.ne))) fun s ↦ ?_
      by_cases hs : s ∈ Sx
      · rw [sectorClampSlice, Set.indicator_of_mem hs, Set.indicator_of_mem hs]; exact hp_le _
      · rw [sectorClampSlice, Set.indicator_of_notMem hs, Set.indicator_of_notMem hs]
    refine h1.trans_eq ?_
    rw [integral_indicator hSx_meas, setIntegral_const, smul_eq_mul, mul_one,
      lineSegmentLengthInSector_def]

private lemma expectedDetections_plp_non_ego_clamp_ge {lamV lamL R Ω : ℝ}
    (hlamV : 0 ≤ lamV) (hR : 0 < R) (hΩ0 : 0 < Ω) (hΩ1 : Ω < Real.pi / 2)
    (p_clamp : ℝ → ℝ) (hp_meas : Measurable p_clamp) (hp_anti : Antitone p_clamp)
    (hp_nn : ∀ r, 0 ≤ p_clamp r) (hp_le : ∀ r, p_clamp r ≤ 1) :
    lamV * plpExpectedSectorLength lamL R Ω * p_clamp R ≤
      lamV * ∫ (x : ℝ × ℝ), (∫ s in
        {s : ℝ | (needleOrientedLine x.1 x.2).param s ∈ forwardTargetSector 0 R Ω},
        p_clamp ‖(needleOrientedLine x.1 x.2).param s‖)
        ∂(plpLineIntensity lamL) := by
  have hint_outer : Integrable (fun x : ℝ × ℝ ↦ ∫ s, sectorClampSlice R Ω p_clamp x s)
      (plpLineIntensity lamL) := by
    have hsm : AEStronglyMeasurable (fun x : ℝ × ℝ ↦ ∫ s, sectorClampSlice R Ω p_clamp x s)
        (plpLineIntensity lamL) :=
      ((measurable_sectorClampSlice hp_meas).stronglyMeasurable.integral_prod_right
        ).aestronglyMeasurable
    exact (integrable_lineSegmentLengthInSector_plpLineIntensity lamL hR.le hΩ0 hΩ1).mono' hsm
      (ae_of_all _ fun x ↦ (sectorClampSlice_bounds hR hp_meas hp_anti hp_nn hp_le x).2)
  have h1 : plpExpectedSectorLength lamL R Ω * p_clamp R ≤
      ∫ x, (∫ s, sectorClampSlice R Ω p_clamp x s) ∂(plpLineIntensity lamL) := by
    rw [mul_comm, plpExpectedSectorLength_def, ← integral_const_mul]
    exact integral_mono
      ((integrable_lineSegmentLengthInSector_plpLineIntensity lamL hR.le hΩ0 hΩ1).const_mul _)
      hint_outer fun x ↦ (sectorClampSlice_bounds hR hp_meas hp_anti hp_nn hp_le x).1
  have h2 : (∫ x, (∫ s, sectorClampSlice R Ω p_clamp x s) ∂(plpLineIntensity lamL)) =
      ∫ x, (∫ s in
        {s : ℝ | (needleOrientedLine x.1 x.2).param s ∈ forwardTargetSector 0 R Ω},
        p_clamp ‖(needleOrientedLine x.1 x.2).param s‖)
        ∂(plpLineIntensity lamL) := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    exact integral_indicator (measurableSet_sector_slice x.1 x.2 R Ω)
  rw [h2] at h1
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h1 hlamV

private lemma expectedDetections_plp_non_ego_ge {lamV lamL R Ω : ℝ}
    (hlamV : 0 ≤ lamV) (hR : 0 < R) (hΩ0 : 0 < Ω) (hΩ1 : Ω < Real.pi / 2)
    (p_det : ℝ → ℝ) (hp_anti : ∀ r₁ r₂, 0 < r₁ → r₁ ≤ r₂ → p_det r₂ ≤ p_det r₁)
    (hp_nn : ∀ r, 0 < r → 0 ≤ p_det r) (hp_le : ∀ r, 0 < r → p_det r ≤ 1) :
    lamV * plpExpectedSectorLength lamL R Ω * p_det R ≤
      lamV * ∫ (x : ℝ × ℝ), (∫ s in
        {s : ℝ | (needleOrientedLine x.1 x.2).param s ∈ forwardTargetSector 0 R Ω},
        p_det ‖(needleOrientedLine x.1 x.2).param s‖)
        ∂(plpLineIntensity lamL) := by
  let p_clamp : ℝ → ℝ := fun r ↦ if 0 < r then p_det r else 1
  have hp_anti_c : Antitone p_clamp := antitone_ite_pos hp_anti hp_le
  have hp_nn_c : ∀ r, 0 ≤ p_clamp r := fun r ↦ by
    dsimp only [p_clamp]; split_ifs with hr <;> [exact hp_nn r hr; exact zero_le_one]
  have hp_le_c : ∀ r, p_clamp r ≤ 1 := fun r ↦ by
    dsimp only [p_clamp]; split_ifs with hr <;> [exact hp_le r hr; exact le_rfl]
  have hge := expectedDetections_plp_non_ego_clamp_ge (lamL := lamL) hlamV hR hΩ0 hΩ1
    p_clamp hp_anti_c.measurable hp_anti_c hp_nn_c hp_le_c
  rw [show p_clamp R = p_det R from ite_eq_left hR] at hge
  refine hge.trans_eq (congr_arg (lamV * ·) (integral_congr_ae (ae_of_all _ fun x ↦ ?_)))
  refine setIntegral_congr_fun (measurableSet_sector_slice x.1 x.2 R Ω) fun s hs ↦ ?_
  have hs' := mem_forwardTargetSector_iff.mp hs
  have hzero_vec : (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) = 0 := by ext i; fin_cases i <;> rfl
  rw [hzero_vec, sub_zero] at hs'
  exact ite_eq_left (norm_pos_iff.mpr hs'.1)

private lemma expectedDetections_plp_aux {lamV lamL R Ω : ℝ}
    (hlamV : 0 ≤ lamV) (hR : 0 < R) (hΩ0 : 0 < Ω) (hΩ1 : Ω < Real.pi / 2)
    (p_det : ℝ → ℝ) (hp_anti : ∀ r₁ r₂, 0 < r₁ → r₁ ≤ r₂ → p_det r₂ ≤ p_det r₁)
    (hp_nn : ∀ r, 0 < r → 0 ≤ p_det r) (hp_le : ∀ r, 0 < r → p_det r ≤ 1) :
    expectedSuccessfulDetectionsLB lamV (plpPalmExpectedSectorLength lamL R Ω) (p_det R) ≤
      (lamV * ∫ v in Ioc 0 R, p_det v) +
        lamV * ∫ (x : ℝ × ℝ), (∫ s in
          {s : ℝ | (needleOrientedLine x.1 x.2).param s ∈ forwardTargetSector 0 R Ω},
          p_det ‖(needleOrientedLine x.1 x.2).param s‖)
          ∂(plpLineIntensity lamL) := by
  have hego_ge := expectedDetections_plp_ego_ge hlamV hR p_det hp_anti hp_nn hp_le
  have hnon_ego_ge :=
    expectedDetections_plp_non_ego_ge (lamL := lamL) hlamV hR hΩ0 hΩ1 p_det hp_anti hp_nn hp_le
  rw [expectedSuccessfulDetectionsLB_def, plpPalmExpectedSectorLength_def,
    lineSegmentLengthInSector_zero_zero hR hΩ0 hΩ1]
  have hsplit_lb : lamV * (plpExpectedSectorLength lamL R Ω + R) * p_det R =
      lamV * R * p_det R + lamV * plpExpectedSectorLength lamL R Ω * p_det R := by ring
  rw [hsplit_lb]
  exact add_le_add hego_ge hnon_ego_ge

/-- **Expected successful detections lower bound (`main.tex:733-736`, PLCP)**: integrating
`plcpDetectionSuccessProb` over ego-street targets in `(0, R]` and non-ego PLP lines inside
`forwardTargetSector 0 R Ω` is bounded below by
`expectedSuccessfulDetectionsLB lamV (plpPalmExpectedSectorLength lamL R Ω) (p_D(R))`. -/
theorem expectedDetections_plp_ge_lb
    {lamV lamL p β σ_bar α R_P R Ω : ℝ} {a_P b_P : ℝ × ℝ → ℝ}
    (hlamV : 0 ≤ lamV) (hlamL : 0 ≤ lamL) (hR : 0 < R) (hΩ0 : 0 < Ω) (hΩ1 : Ω < Real.pi / 2)
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hβ : 0 ≤ β) (hσ : 0 < σ_bar) (hα : 0 ≤ α) (hR_P : 0 < R_P)
    (ha_meas : Measurable a_P) (hb_meas : Measurable b_P) (hab : ∀ x, a_P x ≤ b_P x)
    (hint_seg : Integrable (fun x : ℝ × ℝ ↦ min (b_P x - a_P x) 1) (plpLineIntensity2D lamL)) :
    expectedSuccessfulDetectionsLB lamV (plpPalmExpectedSectorLength lamL R Ω)
        (plcpDetectionSuccessProb lamV lamL p β σ_bar R α R_P a_P b_P) ≤
      (lamV * ∫ v in Ioc 0 R, plcpDetectionSuccessProb lamV lamL p β σ_bar v α R_P a_P b_P) +
        lamV * ∫ (x : ℝ × ℝ), (∫ s in
          {s : ℝ | (needleOrientedLine x.1 x.2).param s ∈ forwardTargetSector 0 R Ω},
          plcpDetectionSuccessProb lamV lamL p β σ_bar
            ‖(needleOrientedLine x.1 x.2).param s‖ α R_P a_P b_P)
          ∂(plpLineIntensity lamL) :=
  expectedDetections_plp_aux hlamV hR hΩ0 hΩ1
    (fun r ↦ plcpDetectionSuccessProb lamV lamL p β σ_bar r α R_P a_P b_P)
    (fun _ _ hr1 hr ↦ plcpDetectionSuccessProb_antitone_R hp0 hp1 hβ hσ hα hlamV hlamL hR_P
      ha_meas hb_meas hab hint_seg hr1 hr)
    (fun _ hr ↦ (plcpDetectionSuccessProb_pos hp0 hp1 hβ hσ hr ha_meas hb_meas).le)
    (fun _ hr ↦ plcpDetectionSuccessProb_le_one lamV lamL hp0 hp1 hβ hσ hr a_P b_P)

/-! ### Section 5.1: Continuity and Existence of Optimal Beamwidth `Ω*` -/

/-- Continuity of `Ω ↦ plpPalmExpectedSectorLength lamL R Ω` on `[Ω_min, Ω_max] ⊆ (0, π/2)`. -/
theorem continuousOn_plpPalmExpectedSectorLength_omega
    {lamL R Ω_min Ω_max : ℝ} (hlamL : 0 ≤ lamL) (hR : 0 < R)
    (hΩ_min : 0 < Ω_min) (hΩ_max : Ω_max < Real.pi / 2) :
    ContinuousOn (fun Ω ↦ plpPalmExpectedSectorLength lamL R Ω) (Icc Ω_min Ω_max) := by
  have hc : ContinuousOn (fun Ω : ℝ ↦ lamL * Real.pi * Ω * R ^ 2 + R) (Icc Ω_min Ω_max) :=
    (by fun_prop : Continuous fun Ω : ℝ ↦ lamL * Real.pi * Ω * R ^ 2 + R).continuousOn
  refine hc.congr fun Ω hΩ ↦ ?_
  exact plp_palm_expected_sector_length hlamL hR (hΩ_min.trans_le hΩ.1) (hΩ.2.trans_lt hΩ_max)

/-- Continuity of `Ω ↦ plpExpectedTargetCount lamV lamL R Ω` on `[Ω_min, Ω_max] ⊆ (0, π/2)`. -/
theorem continuousOn_plpExpectedTargetCount_omega
    {lamV lamL R Ω_min Ω_max : ℝ} (hlamL : 0 ≤ lamL) (hR : 0 < R)
    (hΩ_min : 0 < Ω_min) (hΩ_max : Ω_max < Real.pi / 2) :
    ContinuousOn (fun Ω ↦ plpExpectedTargetCount lamV lamL R Ω) (Icc Ω_min Ω_max) := by
  simp_rw [plpExpectedTargetCount_def]
  exact continuousOn_const.mul
    (continuousOn_plpPalmExpectedSectorLength_omega hlamL hR hΩ_min hΩ_max)

private lemma norm_intervalIntegral_sub_le {g : ℝ → ℝ} {C : ℝ}
    (hbd : ∀ v, ‖g v‖ ≤ C) (hi : ∀ x y : ℝ, IntervalIntegrable g volume x y)
    (a₁ a₂ b₁ b₂ : ℝ) :
    ‖(∫ v in a₁..b₁, g v) - (∫ v in a₂..b₂, g v)‖ ≤ C * (|a₁ - a₂| + |b₁ - b₂|) := by
  have hsplit : (∫ v in a₁..b₁, g v) - (∫ v in a₂..b₂, g v) =
      (∫ v in b₂..b₁, g v) - (∫ v in a₂..a₁, g v) := by
    have h1 := intervalIntegral.integral_interval_sub_left (hi a₁ b₁) (hi a₁ b₂)
    have h2 : (∫ v in a₁..b₂, g v) - (∫ v in a₂..b₂, g v) = ∫ v in a₁..a₂, g v := by
      have hsym := intervalIntegral.integral_interval_sub_left (hi b₂ a₂) (hi b₂ a₁)
      rw [intervalIntegral.integral_symm a₂ b₂, intervalIntegral.integral_symm a₁ b₂] at hsym
      linarith
    have h3 : (∫ v in a₁..a₂, g v) = - (∫ v in a₂..a₁, g v) := intervalIntegral.integral_symm ..
    linarith
  rw [hsplit]
  refine (norm_sub_le _ _).trans ?_
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := b₂) (b := b₁) (f := g)
    (C := C) fun v _ ↦ hbd v
  have ha := intervalIntegral.norm_integral_le_of_norm_le_const (a := a₂) (b := a₁) (f := g)
    (C := C) fun v _ ↦ hbd v
  linarith [mul_add C |a₁ - a₂| |b₁ - b₂|]

private lemma continuousWithinAt_intervalIntegral_endpoints {g : ℝ → ℝ} {C : ℝ} (hC : 0 < C)
    (hbd : ∀ v, ‖g v‖ ≤ C) (hi : ∀ x y : ℝ, IntervalIntegrable g volume x y)
    {a b : ℝ → ℝ} {s : Set ℝ} {Ω₀ : ℝ}
    (ha : ContinuousWithinAt a s Ω₀) (hb : ContinuousWithinAt b s Ω₀) :
    ContinuousWithinAt (fun Ω ↦ ∫ v in (a Ω)..(b Ω), g v) s Ω₀ := by
  rw [Metric.continuousWithinAt_iff] at ha hb ⊢
  intro ε hε
  obtain ⟨δ₁, hδ₁, ha_lt⟩ := ha (ε / (2 * C)) (by positivity)
  obtain ⟨δ₂, hδ₂, hb_lt⟩ := hb (ε / (2 * C)) (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun Ω hΩs hdist ↦ ?_⟩
  rw [Real.dist_eq]
  refine (norm_intervalIntegral_sub_le hbd hi (a Ω) (a Ω₀) (b Ω) (b Ω₀)).trans_lt ?_
  have h1 : |a Ω - a Ω₀| < ε / (2 * C) := by
    simpa only [Real.dist_eq] using ha_lt hΩs (lt_of_lt_of_le hdist (min_le_left _ _))
  have h2 : |b Ω - b Ω₀| < ε / (2 * C) := by
    simpa only [Real.dist_eq] using hb_lt hΩs (lt_of_lt_of_le hdist (min_le_right _ _))
  have hsum : C * (|a Ω - a Ω₀| + |b Ω - b Ω₀|) < C * (ε / (2 * C) + ε / (2 * C)) :=
    mul_lt_mul_of_pos_left (add_lt_add h1 h2) hC
  have hC_eq : C * (ε / (2 * C) + ε / (2 * C)) = ε := by field_simp; ring
  exact hsum.trans_eq hC_eq

/-- Continuity of `Ω ↦ plcpDetectionSuccessProb ... (a_P Ω) (b_P Ω)` on `[Ω_min, Ω_max]` when
the interfering-segment bounds `(a_P Ω, b_P Ω)` vary continuously with `Ω` and have uniform compact
support in `x.1 ≤ R_max`. -/
theorem continuousOn_plcpDetectionSuccessProb_omega
    {lamV lamL p β σ_bar R α R_P Ω_min Ω_max R_max : ℝ} {a_P b_P : ℝ → ℝ × ℝ → ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hβ : 0 ≤ β) (hσ : 0 < σ_bar) (hR : 0 < R)
    (hlamV : 0 ≤ lamV) (hlamL : 0 ≤ lamL) (hR_P : 0 < R_P)
    (ha_meas : ∀ Ω ∈ Icc Ω_min Ω_max, Measurable (a_P Ω))
    (hb_meas : ∀ Ω ∈ Icc Ω_min Ω_max, Measurable (b_P Ω))
    (hab : ∀ Ω ∈ Icc Ω_min Ω_max, ∀ x, a_P Ω x ≤ b_P Ω x)
    (hsupp : ∀ Ω ∈ Icc Ω_min Ω_max, ∀ x : ℝ × ℝ, R_max < x.1 → a_P Ω x = b_P Ω x)
    (ha_cont : ∀ x : ℝ × ℝ, ContinuousOn (fun Ω ↦ a_P Ω x) (Icc Ω_min Ω_max))
    (hb_cont : ∀ x : ℝ × ℝ, ContinuousOn (fun Ω ↦ b_P Ω x) (Icc Ω_min Ω_max)) :
    ContinuousOn
      (fun Ω ↦ plcpDetectionSuccessProb lamV lamL p β σ_bar R α R_P (a_P Ω) (b_P Ω))
      (Icc Ω_min Ω_max) := by
  have hβ' : 0 ≤ betaPrime β σ_bar R α := betaPrime_nonneg hβ hσ.le hR.le
  let H : ℝ → ℝ × ℝ → ℝ := fun Ω x ↦
    1 - Real.exp (- lamV * ∫ v in (a_P Ω x)..(b_P Ω x),
      (1 - condSuccessFactor p (betaPrime β σ_bar R α) α (plcpInterferingDist x.1 x.2 v)))
  have hint_seg : ∀ Ω ∈ Icc Ω_min Ω_max,
      Integrable (fun x : ℝ × ℝ ↦ min (b_P Ω x - a_P Ω x) 1) (plpLineIntensity2D lamL) :=
    fun Ω hΩ ↦ plp_integrable_of_supp (R_max := R_max) (M := 1)
      (((hb_meas Ω hΩ).sub (ha_meas Ω hΩ)).min measurable_const).stronglyMeasurable
      (fun x _ ↦ by
        rw [Real.norm_of_nonneg (le_min (sub_nonneg.mpr (hab Ω hΩ x)) zero_le_one)]
        exact min_le_right _ _)
      fun x hx ↦ by simp [hsupp Ω hΩ x hx]
  have hint_H : ∀ Ω ∈ Icc Ω_min Ω_max, Integrable (H Ω) (plpLineIntensity2D lamL) :=
    fun Ω hΩ ↦ integrable_plp_one_sub_exp_one_sub_cf hp0 hp1 hβ' hlamV (ha_meas Ω hΩ)
      (hb_meas Ω hΩ) (hab Ω hΩ) (hint_seg Ω hΩ)
  let bound : ℝ × ℝ → ℝ := fun x ↦ if x.1 ≤ R_max then 1 else 0
  have hbound_int : Integrable bound (plpLineIntensity2D lamL) := by
    refine plp_integrable_of_supp (R_max := R_max) (M := 1) ?_ ?_ ?_
    · exact (Measurable.ite (measurableSet_le measurable_fst measurable_const)
        measurable_const measurable_const).stronglyMeasurable
    · intro x _
      dsimp only [bound]
      split_ifs <;> norm_num
    · intro x hx
      exact ite_eq_right_iff.mpr fun hle ↦ absurd hx (not_lt.mpr hle)
  have hcont_int : ContinuousOn (fun Ω ↦ ∫ x, H Ω x ∂(plpLineIntensity2D lamL))
      (Icc Ω_min Ω_max) := by
    intro Ω₀ hΩ₀
    refine MeasureTheory.continuousWithinAt_of_dominated (bound := bound) ?_ ?_ hbound_int ?_
    · filter_upwards [eventually_mem_nhdsWithin] with Ω hΩ
      exact (hint_H Ω hΩ).aestronglyMeasurable
    · filter_upwards [eventually_mem_nhdsWithin] with Ω hΩ
      refine ae_of_all _ fun x ↦ ?_
      dsimp only [H, bound]
      split_ifs with hx
      · have hI0 : 0 ≤ ∫ v in (a_P Ω x)..(b_P Ω x),
            (1 - condSuccessFactor p (betaPrime β σ_bar R α) α
              (plcpInterferingDist x.1 x.2 v)) :=
          intervalIntegral.integral_nonneg (hab Ω hΩ x) fun v _ ↦
            sub_nonneg.mpr (condSuccessFactor_le_one hp0.le hβ' (plcpInterferingDist_nonneg ..))
        have hnn : 0 ≤ 1 - Real.exp (- lamV * ∫ v in (a_P Ω x)..(b_P Ω x),
            (1 - condSuccessFactor p (betaPrime β σ_bar R α) α
              (plcpInterferingDist x.1 x.2 v))) :=
          sub_nonneg.mpr (Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlamV) hI0))
        rw [Real.norm_of_nonneg hnn]
        linarith [Real.exp_pos (- lamV * ∫ v in (a_P Ω x)..(b_P Ω x),
          (1 - condSuccessFactor p (betaPrime β σ_bar R α) α (plcpInterferingDist x.1 x.2 v)))]
      · rw [hsupp Ω hΩ x (not_le.mp hx), intervalIntegral.integral_same, mul_zero,
          Real.exp_zero, sub_self, norm_zero]
    · refine ae_of_all _ fun x ↦ ?_
      refine (Continuous.continuousAt
        (by fun_prop : Continuous fun y : ℝ ↦
          1 - Real.exp (-lamV * y))).comp_continuousWithinAt ?_
      refine continuousWithinAt_intervalIntegral_endpoints (C := 1) one_pos (fun v ↦ ?_)
        (fun y z ↦ intervalIntegrable_one_sub_cf_Icc hp0 hp1 hβ'
          (measurable_plcpInterferingDist x.1 x.2) (plcpInterferingDist_nonneg x.1 x.2) y z)
        (ha_cont x Ω₀ hΩ₀) (hb_cont x Ω₀ hΩ₀)
      have h0 : 0 ≤ 1 - condSuccessFactor p (betaPrime β σ_bar R α) α
          (plcpInterferingDist x.1 x.2 v) :=
        sub_nonneg.mpr (condSuccessFactor_le_one hp0.le hβ' (plcpInterferingDist_nonneg ..))
      rw [Real.norm_of_nonneg h0]
      linarith [condSuccessFactor_nonneg (α := α) hp0.le hp1 hβ'
        (plcpInterferingDist_nonneg x.1 x.2 v)]
  let ego : ℝ := - lamV * ∫ v in (0 : ℝ)..R_P,
    (1 - condSuccessFactor p (betaPrime β σ_bar R α) α v)
  have houter : ContinuousOn (fun Ω ↦ Real.exp (ego - ∫ x, H Ω x ∂(plpLineIntensity2D lamL)))
      (Icc Ω_min Ω_max) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.sub hcont_int)
  refine houter.congr fun Ω hΩ ↦ ?_
  rw [plcp_detectionSuccessProb_eq hp0 hp1 hβ hσ hR hlamV hlamL hR_P (ha_meas Ω hΩ)
    (hb_meas Ω hΩ) (hab Ω hΩ) (hint_seg Ω hΩ)]
  congr 1
  rw [integral_plpLineIntensity2D_eq hlamL (hint_H Ω hΩ), smul_eq_mul]

/-- **Optimal beamwidth existence (`main.tex:738-751`, PLCP)**: on any nonempty compact beamwidth
search interval `[Ω_min, Ω_max] ⊆ (0, π / 2)`, there exists an optimal beamwidth `Ω*` maximizing
the expected successful detections lower bound `expectedSuccessfulDetectionsLB`. -/
theorem exists_optimal_beamwidth_plp
    {lamV lamL p β σ_bar R α R_P Ω_min Ω_max R_max : ℝ} {a_P b_P : ℝ → ℝ × ℝ → ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hβ : 0 ≤ β) (hσ : 0 < σ_bar) (hR : 0 < R)
    (hlamV : 0 ≤ lamV) (hlamL : 0 ≤ lamL) (hR_P : 0 < R_P)
    (hΩ_min : 0 < Ω_min) (hΩ_le : Ω_min ≤ Ω_max) (hΩ_max : Ω_max < Real.pi / 2)
    (ha_meas : ∀ Ω ∈ Icc Ω_min Ω_max, Measurable (a_P Ω))
    (hb_meas : ∀ Ω ∈ Icc Ω_min Ω_max, Measurable (b_P Ω))
    (hab : ∀ Ω ∈ Icc Ω_min Ω_max, ∀ x, a_P Ω x ≤ b_P Ω x)
    (hsupp : ∀ Ω ∈ Icc Ω_min Ω_max, ∀ x : ℝ × ℝ, R_max < x.1 → a_P Ω x = b_P Ω x)
    (ha_cont : ∀ x : ℝ × ℝ, ContinuousOn (fun Ω ↦ a_P Ω x) (Icc Ω_min Ω_max))
    (hb_cont : ∀ x : ℝ × ℝ, ContinuousOn (fun Ω ↦ b_P Ω x) (Icc Ω_min Ω_max)) :
    ∃ Ω_opt ∈ Icc Ω_min Ω_max, IsMaxOn
      (fun Ω ↦ expectedSuccessfulDetectionsLB lamV (plpPalmExpectedSectorLength lamL R Ω)
        (plcpDetectionSuccessProb lamV lamL p β σ_bar R α R_P (a_P Ω) (b_P Ω)))
      (Icc Ω_min Ω_max) Ω_opt := by
  have hcont : ContinuousOn
      (fun Ω ↦ expectedSuccessfulDetectionsLB lamV (plpPalmExpectedSectorLength lamL R Ω)
        (plcpDetectionSuccessProb lamV lamL p β σ_bar R α R_P (a_P Ω) (b_P Ω)))
      (Icc Ω_min Ω_max) := by
    simp_rw [expectedSuccessfulDetectionsLB_def]
    exact (continuousOn_const.mul
      (continuousOn_plpPalmExpectedSectorLength_omega hlamL hR hΩ_min hΩ_max)).mul
      (continuousOn_plcpDetectionSuccessProb_omega hp0 hp1 hβ hσ hR hlamV hlamL hR_P
        ha_meas hb_meas hab hsupp ha_cont hb_cont)
  exact isCompact_Icc.exists_isMaxOn ⟨Ω_min, left_mem_Icc.mpr hΩ_le⟩ hcont

private lemma blpPlanarDensity_le (n_B : ℕ) {R_g : ℝ} (hRg : 0 < R_g) (x y : ℝ) :
    blpPlanarDensity n_B R_g x y ≤ (n_B : ℝ) / (2 * R_g) := by
  rw [blpPlanarDensity_def, blpRadialLineDensity_def]
  split_ifs with h
  · exact le_rfl
  · calc (n_B : ℝ) / (Real.pi * R_g) * Real.arcsin (R_g / √(x ^ 2 + y ^ 2))
        ≤ (n_B : ℝ) / (Real.pi * R_g) * (Real.pi / 2) :=
          mul_le_mul_of_nonneg_left (Real.arcsin_le_pi_div_two _) (by positivity)
      _ = (n_B : ℝ) / (2 * R_g) := by field_simp

/-- Continuity of `Ω ↦ blpSectorLengthIntegral n_B R_g r₀ R Ω` on `[Ω_min, Ω_max] ⊆ (0, π/2)`. -/
theorem continuousOn_blpSectorLengthIntegral_omega
    (n_B : ℕ) {R_g r₀ R Ω_min Ω_max : ℝ} (hRg : 0 < R_g) (hR : 0 ≤ R)
    (hΩ_min : 0 < Ω_min) (hΩ_max : Ω_max < Real.pi / 2) :
    ContinuousOn (fun Ω ↦ blpSectorLengthIntegral n_B R_g r₀ R Ω) (Icc Ω_min Ω_max) := by
  let M : ℝ := (n_B : ℝ) / (2 * R_g)
  have hM : 0 ≤ M := by positivity
  let F : ℝ → ℝ → ℝ := fun Ω x ↦
    ∫ y in (Real.cot Ω * x + r₀)..(√(R ^ 2 - x ^ 2) + r₀), blpPlanarDensity n_B R_g x y
  let u : ℝ → ℝ := fun Ω ↦ R * Real.sin Ω
  have hrho_bd : ∀ x v : ℝ, ‖blpPlanarDensity n_B R_g x v‖ ≤ M := fun x v ↦ by
    rw [Real.norm_of_nonneg (blpPlanarDensity_nonneg n_B hRg x v)]
    exact blpPlanarDensity_le n_B hRg x v
  have hF_diff_bd : ∀ Ω Ω₀ x : ℝ, x ∈ Icc 0 R →
      ‖F Ω x - F Ω₀ x‖ ≤ M * R * |Real.cot Ω - Real.cot Ω₀| := fun Ω Ω₀ x hx ↦ by
    have h1 := norm_intervalIntegral_sub_le (g := fun y ↦ blpPlanarDensity n_B R_g x y)
      (hrho_bd x) (fun a b ↦ ((continuous_blpPlanarDensity hRg).comp
        (continuous_const.prodMk continuous_id)).intervalIntegrable a b)
      (Real.cot Ω * x + r₀) (Real.cot Ω₀ * x + r₀)
      (√(R ^ 2 - x ^ 2) + r₀) (√(R ^ 2 - x ^ 2) + r₀)
    simp only [sub_self, abs_zero, add_zero] at h1
    have heq : |(Real.cot Ω * x + r₀) - (Real.cot Ω₀ * x + r₀)| =
        |Real.cot Ω - Real.cot Ω₀| * x := by
      rw [show (Real.cot Ω * x + r₀) - (Real.cot Ω₀ * x + r₀) =
          (Real.cot Ω - Real.cot Ω₀) * x by ring,
        abs_mul, abs_of_nonneg hx.1]
    rw [heq] at h1
    calc ‖F Ω x - F Ω₀ x‖ ≤ M * (|Real.cot Ω - Real.cot Ω₀| * x) := h1
      _ ≤ M * (|Real.cot Ω - Real.cot Ω₀| * R) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx.2 (abs_nonneg _)) hM
      _ = M * R * |Real.cot Ω - Real.cot Ω₀| := by ring
  have hF_bd : ∀ Ω₀ x : ℝ, x ∈ Icc 0 R → ‖F Ω₀ x‖ ≤ M * (1 + |Real.cot Ω₀|) * R :=
    fun Ω₀ x hx ↦ by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := Real.cot Ω₀ * x + r₀) (b := √(R ^ 2 - x ^ 2) + r₀)
        (f := fun y ↦ blpPlanarDensity n_B R_g x y) (C := M) fun y _ ↦ hrho_bd x y
      have hrt : √(R ^ 2 - x ^ 2) ≤ R := Real.sqrt_le_iff.mpr ⟨hR, by nlinarith [sq_nonneg x]⟩
      have habs : |√(R ^ 2 - x ^ 2) + r₀ - (Real.cot Ω₀ * x + r₀)| ≤
          (1 + |Real.cot Ω₀|) * R := by
        rw [show √(R ^ 2 - x ^ 2) + r₀ - (Real.cot Ω₀ * x + r₀) =
            √(R ^ 2 - x ^ 2) - Real.cot Ω₀ * x by ring]
        calc |√(R ^ 2 - x ^ 2) - Real.cot Ω₀ * x|
            ≤ |√(R ^ 2 - x ^ 2)| + |Real.cot Ω₀ * x| := abs_sub _ _
          _ = √(R ^ 2 - x ^ 2) + |Real.cot Ω₀| * x := by
              rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_mul, abs_of_nonneg hx.1]
          _ ≤ R + |Real.cot Ω₀| * R :=
              add_le_add hrt (mul_le_mul_of_nonneg_left hx.2 (abs_nonneg _))
          _ = (1 + |Real.cot Ω₀|) * R := by ring
      calc ‖F Ω₀ x‖ ≤ M * |√(R ^ 2 - x ^ 2) + r₀ - (Real.cot Ω₀ * x + r₀)| := h1
        _ ≤ M * ((1 + |Real.cot Ω₀|) * R) := mul_le_mul_of_nonneg_left habs hM
        _ = M * (1 + |Real.cot Ω₀|) * R := by ring
  have hu_mem : ∀ Ω ∈ Icc Ω_min Ω_max, u Ω ∈ Icc 0 R := fun Ω hΩ ↦ by
    have hsin0 : 0 ≤ Real.sin Ω :=
      (Real.sin_pos_of_pos_of_lt_pi (hΩ_min.trans_le hΩ.1)
        (by linarith [Real.pi_pos, hΩ.2])).le
    exact ⟨mul_nonneg hR hsin0, mul_le_of_le_one_right hR (Real.sin_le_one Ω)⟩
  have hcot_cont : ContinuousOn Real.cot (Icc Ω_min Ω_max) := by
    refine (Real.continuous_cos.continuousOn.div Real.continuous_sin.continuousOn
      fun Ω (hΩ : Ω ∈ Icc Ω_min Ω_max) ↦
        (Real.sin_pos_of_pos_of_lt_pi (hΩ_min.trans_le hΩ.1)
          (by linarith [Real.pi_pos, hΩ.2])).ne').congr fun Ω _ ↦
      Real.cot_eq_cos_div_sin Ω
  have hu_cont : ContinuousOn u (Icc Ω_min Ω_max) :=
    (continuous_const.mul Real.continuous_sin).continuousOn
  have hI_cont : ContinuousOn (fun Ω ↦ ∫ x in (0 : ℝ)..(u Ω), F Ω x) (Icc Ω_min Ω_max) := by
    intro Ω₀ hΩ₀
    rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
    let g_bd : ℝ → ℝ := fun Ω ↦
      M * R * |Real.cot Ω - Real.cot Ω₀| * R + M * (1 + |Real.cot Ω₀|) * R * |u Ω - u Ω₀|
    have hg_tend : Tendsto g_bd (𝓝[Icc Ω_min Ω_max] Ω₀) (𝓝 0) := by
      have h1 : Tendsto (fun Ω ↦ M * R * |Real.cot Ω - Real.cot Ω₀| * R)
          (𝓝[Icc Ω_min Ω_max] Ω₀) (𝓝 (M * R * |Real.cot Ω₀ - Real.cot Ω₀| * R)) :=
        ((continuousWithinAt_const.mul ((hcot_cont Ω₀ hΩ₀).sub continuousWithinAt_const).abs).mul
          continuousWithinAt_const)
      have h2 : Tendsto (fun Ω ↦ M * (1 + |Real.cot Ω₀|) * R * |u Ω - u Ω₀|)
          (𝓝[Icc Ω_min Ω_max] Ω₀) (𝓝 (M * (1 + |Real.cot Ω₀|) * R * |u Ω₀ - u Ω₀|)) :=
        continuousWithinAt_const.mul ((hu_cont Ω₀ hΩ₀).sub continuousWithinAt_const).abs
      simpa [g_bd] using h1.add h2
    refine squeeze_zero' (eventually_of_mem self_mem_nhdsWithin fun Ω _ ↦ norm_nonneg _)
      (eventually_of_mem self_mem_nhdsWithin fun Ω hΩ ↦ ?_) hg_tend
    have hsplit : (∫ x in (0 : ℝ)..(u Ω), F Ω x) - (∫ x in (0 : ℝ)..(u Ω₀), F Ω₀ x) =
        (∫ x in (0 : ℝ)..(u Ω), (F Ω x - F Ω₀ x)) +
          (∫ x in (u Ω₀)..(u Ω), F Ω₀ x) := by
      have hi1 := (continuous_blpSectorOuter (n_B := n_B) (r₀ := r₀) (R := R)
        (m := Real.cot Ω) hRg).intervalIntegrable (μ := volume) 0 (u Ω)
      have hi2 := (continuous_blpSectorOuter (n_B := n_B) (r₀ := r₀) (R := R)
        (m := Real.cot Ω₀) hRg).intervalIntegrable (μ := volume) 0 (u Ω)
      have hi3 := (continuous_blpSectorOuter (n_B := n_B) (r₀ := r₀) (R := R)
        (m := Real.cot Ω₀) hRg).intervalIntegrable (μ := volume) 0 (u Ω₀)
      have h12 := intervalIntegral.integral_sub hi1 hi2
      have h23 := intervalIntegral.integral_interval_sub_left hi2 hi3
      dsimp only [F] at h12 h23 ⊢
      linarith
    rw [hsplit]
    have hp1 : ‖∫ x in (0 : ℝ)..(u Ω), (F Ω x - F Ω₀ x)‖ ≤
        M * R * |Real.cot Ω - Real.cot Ω₀| * R := by
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := u Ω)
        (f := fun x ↦ F Ω x - F Ω₀ x) (C := M * R * |Real.cot Ω - Real.cot Ω₀|)
        fun x hx ↦ hF_diff_bd Ω Ω₀ x <| by
          rw [uIoc_of_le (hu_mem Ω hΩ).1] at hx
          exact ⟨hx.1.le, hx.2.trans (hu_mem Ω hΩ).2⟩
      rw [sub_zero, abs_of_nonneg (hu_mem Ω hΩ).1] at hnorm
      exact hnorm.trans (mul_le_mul_of_nonneg_left (hu_mem Ω hΩ).2 (by positivity))
    have hp2 : ‖∫ x in (u Ω₀)..(u Ω), F Ω₀ x‖ ≤
        M * (1 + |Real.cot Ω₀|) * R * |u Ω - u Ω₀| :=
      intervalIntegral.norm_integral_le_of_norm_le_const (a := u Ω₀) (b := u Ω)
        (f := F Ω₀) (C := M * (1 + |Real.cot Ω₀|) * R) fun x hx ↦
          hF_bd Ω₀ x (uIoc_subset_uIcc hx |> fun h ↦
            uIcc_subset_Icc (hu_mem Ω₀ hΩ₀) (hu_mem Ω hΩ) h)
    exact (norm_add_le _ _).trans (add_le_add hp1 hp2)
  exact ((continuousOn_const (c := (2 : ℝ))).mul hI_cont).congr fun Ω _ ↦
    blpSectorLengthIntegral_def n_B R_g r₀ R Ω

/-- Continuity of `Ω ↦ blpExpectedTargetCount lamV n_B R_g r₀ R Ω` on `[Ω_min, Ω_max]`. -/
theorem continuousOn_blpExpectedTargetCount_omega
    (lamV : ℝ) (n_B : ℕ) {R_g r₀ R Ω_min Ω_max : ℝ} (hRg : 0 < R_g) (hR : 0 < R)
    (hΩ_min : 0 < Ω_min) (hΩ_max : Ω_max < Real.pi / 2) :
    ContinuousOn (fun Ω ↦ blpExpectedTargetCount lamV n_B R_g r₀ R Ω) (Icc Ω_min Ω_max) := by
  have hc : ContinuousOn (fun Ω ↦ lamV * blpSectorLengthIntegral n_B R_g r₀ R Ω)
      (Icc Ω_min Ω_max) :=
    continuousOn_const.mul
      (continuousOn_blpSectorLengthIntegral_omega n_B (r₀ := r₀) hRg hR.le hΩ_min hΩ_max)
  refine hc.congr fun Ω hΩ ↦ ?_
  exact blpExpectedTargetCount_eq lamV n_B hRg hR (hΩ_min.trans_le hΩ.1) (hΩ.2.trans_lt hΩ_max)

/-- Continuity of `Ω ↦ blcpDetectionSuccessProb ... (a_B Ω) (b_B Ω)` on `[Ω_min, Ω_max]` when
the interfering-segment bounds `(a_B Ω, b_B Ω)` vary continuously with `Ω`. -/
theorem continuousOn_blcpDetectionSuccessProb_omega
    (n_B : ℕ) {lamV R_g p β σ_bar R α R_B r₀ Ω_min Ω_max : ℝ} {a_B b_B : ℝ → ℝ × ℝ → ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hβ : 0 ≤ β) (hσ : 0 < σ_bar) (hR : 0 < R)
    (hlamV : 0 ≤ lamV) (hRg : 0 < R_g) (hR_B : 0 < R_B)
    (ha_meas : ∀ Ω ∈ Icc Ω_min Ω_max, Measurable (a_B Ω))
    (hb_meas : ∀ Ω ∈ Icc Ω_min Ω_max, Measurable (b_B Ω))
    (hab : ∀ Ω ∈ Icc Ω_min Ω_max, ∀ x, a_B Ω x ≤ b_B Ω x)
    (ha_cont : ∀ x : ℝ × ℝ, ContinuousOn (fun Ω ↦ a_B Ω x) (Icc Ω_min Ω_max))
    (hb_cont : ∀ x : ℝ × ℝ, ContinuousOn (fun Ω ↦ b_B Ω x) (Icc Ω_min Ω_max)) :
    ContinuousOn
      (fun Ω ↦ blcpDetectionSuccessProb n_B lamV R_g p β σ_bar R α R_B r₀ (a_B Ω) (b_B Ω))
      (Icc Ω_min Ω_max) := by
  have _ : IsProbabilityMeasure (blpStreetLaw R_g) := isProbabilityMeasure_blpStreetLaw hRg
  have hβ' : 0 ≤ betaPrime β σ_bar R α := betaPrime_nonneg hβ hσ.le hR.le
  let G : ℝ → ℝ × ℝ → ℝ := fun Ω x ↦
    Real.exp (- lamV * ∫ v in (a_B Ω x)..(b_B Ω x),
      (1 - condSuccessFactor p (betaPrime β σ_bar R α) α (blcpInterferingDist r₀ x.1 x.2 v)))
  have hG_bd : ∀ Ω ∈ Icc Ω_min Ω_max, ∀ x, 0 ≤ G Ω x ∧ G Ω x ≤ 1 := fun Ω hΩ x ↦ by
    have hI0 : 0 ≤ ∫ v in (a_B Ω x)..(b_B Ω x),
        (1 - condSuccessFactor p (betaPrime β σ_bar R α) α (blcpInterferingDist r₀ x.1 x.2 v)) :=
      intervalIntegral.integral_nonneg (hab Ω hΩ x) fun v _ ↦
        sub_nonneg.mpr (condSuccessFactor_le_one hp0.le hβ' (blcpInterferingDist_nonneg ..))
    exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlamV) hI0)⟩
  have hG_int : ∀ Ω ∈ Icc Ω_min Ω_max, Integrable (G Ω) (blpStreetLaw R_g) := fun Ω hΩ ↦ by
    have hsm_int := stronglyMeasurable_intervalIntegral_one_sub_cf_blcp (p := p)
      (β_SF' := betaPrime β σ_bar R α) (α := α) (r₀ := r₀)
      (ha_meas Ω hΩ) (hb_meas Ω hΩ) (hab Ω hΩ)
    have hsm : StronglyMeasurable (G Ω) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).comp_stronglyMeasurable
        hsm_int
    refine Integrable.of_bound hsm.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (hG_bd Ω hΩ x).1]
    exact (hG_bd Ω hΩ x).2
  have hcont_int : ContinuousOn (fun Ω ↦ ∫ x, G Ω x ∂(blpStreetLaw R_g)) (Icc Ω_min Ω_max) := by
    intro Ω₀ hΩ₀
    refine MeasureTheory.continuousWithinAt_of_dominated (bound := fun _ ↦ (1 : ℝ)) ?_ ?_
      (integrable_const 1) ?_
    · filter_upwards [eventually_mem_nhdsWithin] with Ω hΩ
      exact (hG_int Ω hΩ).aestronglyMeasurable
    · filter_upwards [eventually_mem_nhdsWithin] with Ω hΩ
      exact ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (hG_bd Ω hΩ x).1]
        exact (hG_bd Ω hΩ x).2
    · refine ae_of_all _ fun x ↦ ?_
      refine (Continuous.continuousAt
        (by fun_prop : Continuous fun y : ℝ ↦
          Real.exp (-lamV * y))).comp_continuousWithinAt ?_
      refine continuousWithinAt_intervalIntegral_endpoints (C := 1) one_pos (fun v ↦ ?_)
        (fun y z ↦ intervalIntegrable_one_sub_cf_Icc hp0 hp1 hβ'
          (measurable_blcpInterferingDist r₀ x.1 x.2) (blcpInterferingDist_nonneg r₀ x.1 x.2) y z)
        (ha_cont x Ω₀ hΩ₀) (hb_cont x Ω₀ hΩ₀)
      have h0 : 0 ≤ 1 - condSuccessFactor p (betaPrime β σ_bar R α) α
          (blcpInterferingDist r₀ x.1 x.2 v) :=
        sub_nonneg.mpr (condSuccessFactor_le_one hp0.le hβ' (blcpInterferingDist_nonneg ..))
      rw [Real.norm_of_nonneg h0]
      linarith [condSuccessFactor_nonneg (α := α) hp0.le hp1 hβ'
        (blcpInterferingDist_nonneg r₀ x.1 x.2 v)]
  let ego : ℝ := Real.exp (- lamV * ∫ v in (0 : ℝ)..R_B,
    (1 - condSuccessFactor p (betaPrime β σ_bar R α) α v))
  have houter : ContinuousOn (fun Ω ↦ ego * (∫ x, G Ω x ∂(blpStreetLaw R_g)) ^ (n_B - 1))
      (Icc Ω_min Ω_max) :=
    continuousOn_const.mul (hcont_int.pow (n_B - 1))
  refine houter.congr fun Ω hΩ ↦ ?_
  rw [blcp_detectionSuccessProb_eq hp0 hp1 hβ hσ hR hlamV hRg hR_B (ha_meas Ω hΩ)
    (hb_meas Ω hΩ) (hab Ω hΩ)]
  dsimp only
  rw [integral_blpStreetLaw_eq hRg (hG_int Ω hΩ), smul_eq_mul]

/-- **Optimal beamwidth existence (`main.tex:743, 764-773`, BLCP)**: on any nonempty compact
beamwidth search interval `[Ω_min, Ω_max] ⊆ (0, π / 2)`, there exists an optimal beamwidth `Ω*`
maximizing `expectedSuccessfulDetectionsLB` for the BLCP network. -/
theorem exists_optimal_beamwidth_blp
    (n_B : ℕ) {lamV R_g p β σ_bar R α R_B r₀ Ω_min Ω_max : ℝ} {a_B b_B : ℝ → ℝ × ℝ → ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hβ : 0 ≤ β) (hσ : 0 < σ_bar) (hR : 0 < R)
    (hlamV : 0 ≤ lamV) (hRg : 0 < R_g) (hR_B : 0 < R_B)
    (hΩ_min : 0 < Ω_min) (hΩ_le : Ω_min ≤ Ω_max) (hΩ_max : Ω_max < Real.pi / 2)
    (ha_meas : ∀ Ω ∈ Icc Ω_min Ω_max, Measurable (a_B Ω))
    (hb_meas : ∀ Ω ∈ Icc Ω_min Ω_max, Measurable (b_B Ω))
    (hab : ∀ Ω ∈ Icc Ω_min Ω_max, ∀ x, a_B Ω x ≤ b_B Ω x)
    (ha_cont : ∀ x : ℝ × ℝ, ContinuousOn (fun Ω ↦ a_B Ω x) (Icc Ω_min Ω_max))
    (hb_cont : ∀ x : ℝ × ℝ, ContinuousOn (fun Ω ↦ b_B Ω x) (Icc Ω_min Ω_max)) :
    ∃ Ω_opt ∈ Icc Ω_min Ω_max, IsMaxOn
      (fun Ω ↦ expectedSuccessfulDetectionsLB lamV (blpSectorLengthIntegral n_B R_g r₀ R Ω)
        (blcpDetectionSuccessProb n_B lamV R_g p β σ_bar R α R_B r₀ (a_B Ω) (b_B Ω)))
      (Icc Ω_min Ω_max) Ω_opt := by
  have hcont : ContinuousOn
      (fun Ω ↦ expectedSuccessfulDetectionsLB lamV (blpSectorLengthIntegral n_B R_g r₀ R Ω)
        (blcpDetectionSuccessProb n_B lamV R_g p β σ_bar R α R_B r₀ (a_B Ω) (b_B Ω)))
      (Icc Ω_min Ω_max) := by
    simp_rw [expectedSuccessfulDetectionsLB_def]
    exact (continuousOn_const.mul
      (continuousOn_blpSectorLengthIntegral_omega n_B hRg hR.le hΩ_min hΩ_max)).mul
      (continuousOn_blcpDetectionSuccessProb_omega n_B hp0 hp1 hβ hσ hR hlamV hRg hR_B
        ha_meas hb_meas hab ha_cont hb_cont)
  exact isCompact_Icc.exists_isMaxOn ⟨Ω_min, left_mem_Icc.mpr hΩ_le⟩ hcont

end Papers.arxiv_2412_00441
