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

public import Papers.arxiv_2412_00441.NetworkOptimization

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.Compact

/-!
# Mean Local Delay and Optimal Transmit Probability

Formalizes Section 5.2 (and Remark 2) analytical results of `arXiv:2412.00441v1`
(`main.tex:614, 845-856`):
1. Mean local delay `meanLocalDelay p m_neg1 = (1 / p) * m_neg1` and its interpretation as the
   expected geometric first-success pulse count `(p * p_SF)⁻¹`
   (`meanLocalDelay_eq_integral_inv_effProb`).
2. Jensen / Cauchy-Schwarz lower bound `1 / (p * E[p_SF]) ≤ M_k` (`meanLocalDelay_ge_inv_prob`),
   specialized to PLCP and BLCP networks (`meanLocalDelay_plcp_ge_inv_prob`,
   `meanLocalDelay_blcp_ge_inv_prob`) using verified `-1`-th moment integrability and exact
   Lemma 3 / Lemma 4 formulas (`meanLocalDelay_plcp_eq`, `meanLocalDelay_blcp_eq`).
3. Continuity of mean local delay with respect to transmit probability `p` on any compact
   `[p_min, p_max] ⊆ (0, 1)` and existence of an optimal transmit probability `p*` minimizing
   `meanLocalDelay` for both PLCP and BLCP networks (`exists_optimal_transmitProb_plcp`,
   `exists_optimal_transmitProb_blcp`).

## Source correspondence

- `main.tex` (`arXiv:2412.00441v1`):
  - Remark 2 (`main.tex:614`) and Section 5.2 (`main.tex:845-856`): `meanLocalDelay`,
    `meanLocalDelay_eq_integral_inv_effProb`, `meanLocalDelay_ge_inv_prob`,
    `integrable_plcpCondSuccessProb_inv`, `meanLocalDelay_plcp_eq`,
    `meanLocalDelay_plcp_ge_inv_prob`, `integrable_blcpCondSuccessProb_inv`,
    `meanLocalDelay_blcp_eq`, `meanLocalDelay_blcp_ge_inv_prob`,
    `continuousOn_meanLocalDelay_plcp_p`, `exists_optimal_transmitProb_plcp`,
    `continuousOn_meanLocalDelay_blcp_p`, `exists_optimal_transmitProb_blcp`.
- Empirical optimization plots (`Fig. 8(a)-(d)`, `main.tex:824-856`) contain no additional
  analytical claims.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2412_00441

/-! ### Section 5.2: Mean Local Delay Definition and General Jensen Bound -/

/-- Mean local delay `M_k = (1 / p) * M_{-1, k}(β_SF)` representing the expected number of pulse
transmissions required for successful target detection under ALOHA transmit probability `p`
(`main.tex:614, 846`). -/
def meanLocalDelay (p m_neg1 : ℝ) : ℝ :=
  (1 / p) * m_neg1

/-- Defining equation for `meanLocalDelay`. -/
theorem meanLocalDelay_def (p m_neg1 : ℝ) :
    meanLocalDelay p m_neg1 = (1 / p) * m_neg1 := (rfl)

/-- **Bernoulli first-success geometric delay identity (`main.tex:847-848`)**: when transmission
attempts occur independently with probability `p ≠ 0`, `(1 / p) * ∫ p_SF⁻¹ dP` equals the
network expectation of the conditional geometric mean pulse count `(p * p_SF)⁻¹`. -/
theorem meanLocalDelay_eq_integral_inv_effProb {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (P : Measure Ω₀) {p : ℝ} {p_SF : Ω₀ → ℝ} (_hp : p ≠ 0) :
    meanLocalDelay p (∫ ω, (p_SF ω) ^ (-1 : ℝ) ∂P) =
      ∫ ω, (p * p_SF ω) ^ (-1 : ℝ) ∂P := by
  rw [meanLocalDelay_def, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  dsimp only
  rw [Real.rpow_neg_one, Real.rpow_neg_one, mul_inv_rev, mul_comm (p_SF ω)⁻¹, one_div]

/-- **Mean local delay Jensen lower bound (`main.tex:614, 846`)**: for any probability measure `P`,
`0 < p`, and strictly positive integrable `p_SF` with integrable reciprocal `(p_SF)⁻¹`,
`1 / (p * E[p_SF]) ≤ (1 / p) * E[p_SF⁻¹]`. -/
theorem meanLocalDelay_ge_inv_prob {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (P : Measure Ω₀) [IsProbabilityMeasure P] {p : ℝ} {p_SF : Ω₀ → ℝ}
    (hp : 0 < p) (hpos : ∀ ω, 0 < p_SF ω) (hint1 : Integrable p_SF P)
    (hint_inv : Integrable (fun ω ↦ (p_SF ω) ^ (-1 : ℝ)) P) :
    1 / (p * ∫ ω, p_SF ω ∂P) ≤ meanLocalDelay p (∫ ω, (p_SF ω) ^ (-1 : ℝ) ∂P) := by
  let M : ℝ := ∫ ω, p_SF ω ∂P
  have hM : 0 < M := by
    rw [integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun ω ↦ (hpos ω).le) hint1]
    have hsupp : Function.support p_SF = univ := eq_univ_iff_forall.mpr fun ω ↦ (hpos ω).ne'
    simp [hsupp]
  have hint_lin : Integrable (fun ω ↦ 2 / M - p_SF ω / M ^ 2) P :=
    (integrable_const _).sub (hint1.div_const _)
  have hpt : ∀ ω, 2 / M - p_SF ω / M ^ 2 ≤ (p_SF ω) ^ (-1 : ℝ) := fun ω ↦ by
    rw [Real.rpow_neg_one]
    have hden : 0 < p_SF ω * M ^ 2 := mul_pos (hpos ω) (sq_pos_of_pos hM)
    have hdiff : (p_SF ω)⁻¹ - (2 / M - p_SF ω / M ^ 2) =
        (p_SF ω - M) ^ 2 / (p_SF ω * M ^ 2) := by
      have hpω := (hpos ω).ne'
      have hM0 := hM.ne'
      field_simp; ring
    linarith [div_nonneg (sq_nonneg (p_SF ω - M)) hden.le]
  have hmono := integral_mono hint_lin hint_inv hpt
  have hlin_eq : ∫ ω, (2 / M - p_SF ω / M ^ 2) ∂P = 1 / M := by
    rw [integral_sub (integrable_const _) (hint1.div_const _), integral_const, probReal_univ,
      one_smul, integral_div]
    change 2 / M - M / M ^ 2 = 1 / M
    have hM0 := hM.ne'
    field_simp; ring
  rw [hlin_eq] at hmono
  rw [meanLocalDelay_def, one_div, mul_inv, ← one_div, ← one_div]
  exact mul_le_mul_of_nonneg_left hmono (one_div_nonneg.mpr hp.le)

/-! ### Integrability Helpers for `-1`-th Conditional Success Probability Moments -/

private lemma condSuccessFactor_inv_bounds {p β_SF' α w : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hβ : 0 ≤ β_SF') (hw : 0 ≤ w) :
    1 ≤ (condSuccessFactor p β_SF' α w) ^ (-1 : ℝ) ∧
      (condSuccessFactor p β_SF' α w) ^ (-1 : ℝ) ≤ (1 - p)⁻¹ := by
  rw [Real.rpow_neg_one]
  exact ⟨(one_le_inv₀ (condSuccessFactor_pos hp0 hp1.le hβ hw)).mpr
      (condSuccessFactor_le_one hp0.le hβ hw),
    inv_anti₀ (sub_pos.mpr hp1) (sub_le_condSuccessFactor hp0.le hβ hw)⟩

private lemma intervalIntegrable_one_sub_cf_inv_Icc {p β_SF' α : ℝ} {w : ℝ → ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hβ : 0 ≤ β_SF') (hw_meas : Measurable w)
    (hw : ∀ v, 0 ≤ w v) (a b : ℝ) :
    IntervalIntegrable (fun v ↦ 1 - (condSuccessFactor p β_SF' α (w v)) ^ (-1 : ℝ))
      volume a b := by
  rw [intervalIntegrable_iff]
  change IntegrableOn _ (Ioc (min a b) (max a b)) volume
  have hm : Measurable fun v ↦ 1 - (condSuccessFactor p β_SF' α (w v)) ^ (-1 : ℝ) := by
    simp_rw [Real.rpow_neg_one, condSuccessFactor_def]
    exact measurable_const.sub ((measurable_const.div
      (measurable_const.add (measurable_const.mul (hw_meas.pow_const (-α))))).add
      measurable_const).inv
  refine (integrableOn_const (C := (1 - p)⁻¹ - 1)
      (hs := (measure_Ioc_lt_top (μ := volume)).ne)).mono' hm.aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun v _ ↦ ?_))
  obtain ⟨hlo, hhi⟩ := condSuccessFactor_inv_bounds (α := α) hp0 hp1 hβ (hw v)
  have hnonpos : 1 - (condSuccessFactor p β_SF' α (w v)) ^ (-1 : ℝ) ≤ 0 := sub_nonpos.mpr hlo
  rw [Real.norm_of_nonpos hnonpos]
  linarith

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

private lemma measurable_plcpDist (r θ : ℝ) : Measurable (plcpInterferingDist r θ) := by
  rw [show plcpInterferingDist r θ = _ from funext (plcpInterferingDist_def r θ)]; fun_prop

private lemma measurable_blcpDist (r₀ r θ : ℝ) : Measurable (blcpInterferingDist r₀ r θ) := by
  rw [show blcpInterferingDist r₀ r θ = _ from funext (blcpInterferingDist_def r₀ r θ)]; fun_prop

private lemma stronglyMeasurable_intervalIntegral_inv_sub {p β_SF' α r₀ : ℝ}
    {a b : ℝ × ℝ → ℝ} (ha_meas : Measurable a) (hb_meas : Measurable b) (hab : ∀ x, a x ≤ b x) :
    StronglyMeasurable (fun x : ℝ × ℝ ↦ ∫ v in (a x)..(b x),
      ((condSuccessFactor p β_SF' α (blcpInterferingDist r₀ x.1 x.2 v)) ^ (-1 : ℝ) - 1)) := by
  let F : ℝ × ℝ → ℝ → ℝ := fun x v ↦
    {v : ℝ | a x < v ∧ v ≤ b x}.indicator
      (fun v ↦ (condSuccessFactor p β_SF' α (blcpInterferingDist r₀ x.1 x.2 v)) ^ (-1 : ℝ) - 1) v
  have hF : Measurable (uncurry F) := by
    have heq : uncurry F =
        ({q : (ℝ × ℝ) × ℝ | a q.1 < q.2 ∧ q.2 ≤ b q.1}).indicator
          (fun q ↦ (condSuccessFactor p β_SF' α (blcpInterferingDist r₀ q.1.1 q.1.2 q.2)) ^
            (-1 : ℝ) - 1) :=
      rfl
    rw [heq]
    refine Measurable.indicator ?_
      ((measurableSet_lt (ha_meas.comp measurable_fst) measurable_snd).inter
        (measurableSet_le measurable_snd (hb_meas.comp measurable_fst)))
    simp_rw [Real.rpow_neg_one, condSuccessFactor_def, blcpInterferingDist_def]; fun_prop
  rw [show (fun x : ℝ × ℝ ↦ ∫ v in (a x)..(b x), ((condSuccessFactor p β_SF' α
      (blcpInterferingDist r₀ x.1 x.2 v)) ^ (-1 : ℝ) - 1)) = fun x : ℝ × ℝ ↦ ∫ v : ℝ, F x v from
    funext fun x ↦ by
      rw [intervalIntegral.integral_of_le (hab x), ← integral_indicator measurableSet_Ioc]; rfl]
  exact hF.stronglyMeasurable.integral_prod_right

private lemma intervalIntegral_inv_sub_bounds {p β_SF' α r₀ r θ a b C : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hβ : 0 ≤ β_SF') (hab : a ≤ b) (hC : b - a ≤ C) :
    0 ≤ ∫ v in a..b,
        ((condSuccessFactor p β_SF' α (blcpInterferingDist r₀ r θ v)) ^ (-1 : ℝ) - 1) ∧
      ∫ v in a..b,
          ((condSuccessFactor p β_SF' α (blcpInterferingDist r₀ r θ v)) ^ (-1 : ℝ) - 1) ≤
        max C 0 * ((1 - p)⁻¹ - 1) := by
  have hlo : 0 ≤ ∫ v in a..b,
      ((condSuccessFactor p β_SF' α (blcpInterferingDist r₀ r θ v)) ^ (-1 : ℝ) - 1) :=
    intervalIntegral.integral_nonneg hab fun v _ ↦ sub_nonneg.mpr
      (condSuccessFactor_inv_bounds (α := α) hp0 hp1 hβ (blcpInterferingDist_nonneg r₀ r θ v)).1
  have hm := intervalIntegral.integral_mono_on hab
    (intervalIntegrable_condSuccessFactor_rpow_sub (α := α) hp0 hp1 hβ hab (-1))
    (intervalIntegrable_const (c := (1 - p)⁻¹ - 1)) fun v _ ↦ sub_le_sub_right
      (condSuccessFactor_inv_bounds (α := α) hp0 hp1 hβ (blcpInterferingDist_nonneg r₀ r θ v)).2 1
  rw [intervalIntegral.integral_const, smul_eq_mul] at hm
  have hhi : (1 - p)⁻¹ - 1 ≥ 0 := by
    have h1p : 0 < 1 - p := sub_pos.mpr hp1
    linarith [(one_le_inv₀ h1p).mpr (by linarith)]
  exact ⟨hlo, hm.trans (mul_le_mul_of_nonneg_right (hC.trans (le_max_left C 0)) hhi)⟩

private lemma neg_lamV_one_sub_inv_eq {p β_SF' α lamV : ℝ} {w : ℝ → ℝ} (a b : ℝ) :
    - lamV * ∫ v in a..b, (1 - (condSuccessFactor p β_SF' α (w v)) ^ (-1 : ℝ)) =
      lamV * ∫ v in a..b, ((condSuccessFactor p β_SF' α (w v)) ^ (-1 : ℝ) - 1) := by
  rw [neg_mul, ← mul_neg, ← intervalIntegral.integral_neg]; simp_rw [neg_sub]

/-! ### PLCP Mean Local Delay Formula and Lower Bound -/

/-- **PLCP `-1`-th moment integrability**: under `0 < p < 1` and bounded line-segment support,
`(plcpCondSuccessProb ...)^(-1)` is integrable under `plcpProb`. -/
theorem integrable_plcpCondSuccessProb_inv
    {lamV lamL p β_SF' α R_P C R_max : ℝ} {a_P b_P : ℝ × ℝ → ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hβ : 0 ≤ β_SF') (hlamV : 0 ≤ lamV) (hR_P : 0 < R_P)
    (ha_meas : Measurable a_P) (hb_meas : Measurable b_P) (hab : ∀ x, a_P x ≤ b_P x)
    (hC : ∀ x, b_P x - a_P x ≤ C) (hsupp : ∀ x : ℝ × ℝ, R_max < x.1 → a_P x = b_P x) :
    Integrable (fun ω ↦ (plcpCondSuccessProb p β_SF' α R_P a_P b_P ω) ^ (-1 : ℝ))
      (plcpProb lamV lamL R_P) := by
  classical
  have := sigmaFinite_ofReal_smul (volume.restrict (Icc (0 : ℝ) R_P)) lamV
  have := sigmaFinite_plcpIntensity lamV lamL
  let Λ_P : Measure ((ℝ × ℝ) × Measure ℝ) := plcpIntensity lamV lamL
  let P_P : Measure (Measure ((ℝ × ℝ) × Measure ℝ)) := Λ_P.poissonLaw
  have _ : IsProbabilityMeasure P_P := inferInstance
  let F_ego : Measure ℝ → ℝ := fun ω₁ ↦
    (Real.exp (∫ v in Icc 0 R_P, Real.log (condSuccessFactor p β_SF' α v) ∂ω₁)) ^ (-1 : ℝ)
  let F_lines : Measure ((ℝ × ℝ) × Measure ℝ) → ℝ := fun ω₂ ↦
    (Real.exp (∫ q, (∫ v in Icc (a_P q.1) (b_P q.1),
      Real.log (condSuccessFactor p β_SF' α (plcpInterferingDist q.1.1 q.1.2 v)) ∂q.2) ∂ω₂)) ^
      (-1 : ℝ)
  have hsplit : (fun ω ↦ (plcpCondSuccessProb p β_SF' α R_P a_P b_P ω) ^ (-1 : ℝ)) =
      fun ω ↦ F_ego ω.1 * F_lines ω.2 := by
    ext ω; simp only [plcpCondSuccessProb_def, F_ego, F_lines, Real.exp_add]
    exact Real.mul_rpow (Real.exp_pos _).le (Real.exp_pos _).le
  have hint_ego := (egoStreet_real_moment hp0 hp1 hβ hlamV hR_P (-1) (α := α)).1
  let U : (ℝ × ℝ) × Measure ℝ → ℝ := fun q ↦ egoFinSet.indicator (fun η ↦
    ∫ v in Icc (a_P q.1) (b_P q.1),
      - Real.log (condSuccessFactor p β_SF' α (plcpInterferingDist q.1.1 q.1.2 v)) ∂η) q.2
  have hU_meas : Measurable U := by
    simpa [U] using measurable_street_u_good (p := p) (β_SF' := β_SF') (α := α)
      (r₀ := 0) ha_meas hb_meas
  have hU0 : ∀ q, 0 ≤ U q := fun q ↦
    Set.indicator_nonneg (fun _ _ ↦ integral_nonneg fun _ ↦ neg_nonneg.mpr
      (log_condSuccessFactor_nonpos (α := α) hp0 hp1.le hβ (plcpInterferingDist_nonneg _ _ _))) _
  have hinner_mom : ∀ x : ℝ × ℝ,
      Integrable (fun η : Measure ℝ ↦ Real.exp (U (x, η)) - 1) (lineVehicleLaw lamV) ∧
        ∫ η : Measure ℝ, (Real.exp (U (x, η)) - 1) ∂(lineVehicleLaw lamV) =
          Real.exp (lamV * ∫ v in (a_P x)..(b_P x),
            ((condSuccessFactor p β_SF' α (plcpInterferingDist x.1 x.2 v)) ^ (-1 : ℝ) - 1)) -
            1 := by
    intro x
    obtain ⟨hint1, hmom1⟩ := lineVehicle_real_moment (w := plcpInterferingDist x.1 x.2)
      hp0 hp1 hβ hlamV (hab x) (measurable_plcpDist x.1 x.2)
      (plcpInterferingDist_nonneg x.1 x.2) (-1)
    have hae_η : (fun η : Measure ℝ ↦ Real.exp (U (x, η))) =ᵐ[lineVehicleLaw lamV]
        fun η : Measure ℝ ↦ (Real.exp (∫ v in Icc (a_P x) (b_P x),
          Real.log (condSuccessFactor p β_SF' α (plcpInterferingDist x.1 x.2 v)) ∂η)) ^
          (-1 : ℝ) := by
      filter_upwards [ae_mem_egoFinSet_lineVehicleLaw lamV] with η hη
      simp only [U, Set.indicator_of_mem hη]; rw [← Real.exp_mul]; congr 1
      rw [integral_neg]; ring
    have hint_exp : Integrable (fun η : Measure ℝ ↦ Real.exp (U (x, η)))
        (lineVehicleLaw lamV) :=
      hint1.congr hae_η.symm
    refine ⟨hint_exp.sub (integrable_const 1), ?_⟩
    rw [integral_sub hint_exp (integrable_const 1), integral_const, probReal_univ,
      smul_eq_mul, mul_one, integral_congr_ae hae_η, hmom1, neg_lamV_one_sub_inv_eq]
  have houter : Integrable (fun x : ℝ × ℝ ↦
      Real.exp (lamV * ∫ v in (a_P x)..(b_P x),
        ((condSuccessFactor p β_SF' α (plcpInterferingDist x.1 x.2 v)) ^ (-1 : ℝ) - 1)) - 1)
      (plpLineIntensity2D lamL) := by
    have hsm0 := stronglyMeasurable_intervalIntegral_inv_sub (p := p) (β_SF' := β_SF')
      (α := α) (r₀ := 0) ha_meas hb_meas hab
    simp_rw [blcpInterferingDist_zero] at hsm0
    refine plp_integrable_of_supp (lamL := lamL) (R_max := R_max)
      (M := Real.exp (lamV * (max C 0 * ((1 - p)⁻¹ - 1))) + 1)
      (((continuous_sub_right (1 : ℝ)).comp
        (Real.continuous_exp.comp (continuous_id.const_mul lamV))).comp_stronglyMeasurable hsm0)
      (fun x _ ↦ ?_) (fun x hx ↦ by simp [hsupp x hx])
    have hbd := (intervalIntegral_inv_sub_bounds (α := α) (r₀ := 0) (r := x.1) (θ := x.2)
      hp0 hp1 hβ (hab x) (hC x)).2
    simp only [blcpInterferingDist_zero] at hbd
    exact (norm_sub_le _ _).trans (add_le_add ((Real.norm_of_nonneg (Real.exp_pos _).le).le.trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hbd hlamV))) (by simp))
  have hU_int : Integrable (fun q ↦ Real.exp (U q) - 1) Λ_P := by
    refine ⟨(hU_meas.exp.sub measurable_const).aestronglyMeasurable, ?_⟩
    dsimp only [HasFiniteIntegral]
    have hen : (fun q ↦ ‖Real.exp (U q) - 1‖ₑ) = fun q ↦ ENNReal.ofReal (Real.exp (U q) - 1) := by
      ext q; rw [← ofReal_norm, Real.norm_of_nonneg (sub_nonneg.mpr (Real.one_le_exp (hU0 q)))]
    have hm_u : AEMeasurable (fun q ↦ ENNReal.ofReal (Real.exp (U q) - 1))
        ((plpLineIntensity2D lamL).prod (lineVehicleLaw lamV)) :=
      (hU_meas.exp.sub measurable_const).ennreal_ofReal.aemeasurable
    rw [hen]; dsimp only [Λ_P]; rw [plcpIntensity_def, lintegral_prod _ hm_u]
    have hlin_x : (fun x : ℝ × ℝ ↦
        ∫⁻ η : Measure ℝ, ENNReal.ofReal (Real.exp (U (x, η)) - 1) ∂(lineVehicleLaw lamV)) =
        fun x : ℝ × ℝ ↦ ENNReal.ofReal (Real.exp (lamV * ∫ v in (a_P x)..(b_P x),
          ((condSuccessFactor p β_SF' α (plcpInterferingDist x.1 x.2 v)) ^ (-1 : ℝ) - 1)) - 1) := by
      ext x
      rw [← ofReal_integral_eq_lintegral_ofReal (hinner_mom x).1
        (ae_of_all _ fun η ↦ sub_nonneg.mpr (Real.one_le_exp (hU0 (x, η)))), (hinner_mom x).2]
    rw [hlin_x]
    have hen2 : (fun x : ℝ × ℝ ↦ ENNReal.ofReal (Real.exp (lamV * ∫ v in (a_P x)..(b_P x),
        ((condSuccessFactor p β_SF' α (plcpInterferingDist x.1 x.2 v)) ^ (-1 : ℝ) - 1)) - 1)) =
        fun x : ℝ × ℝ ↦ ‖Real.exp (lamV * ∫ v in (a_P x)..(b_P x),
          ((condSuccessFactor p β_SF' α (plcpInterferingDist x.1 x.2 v)) ^ (-1 : ℝ) - 1)) -
          1‖ₑ := by
      ext x
      have hnn : 0 ≤ Real.exp (lamV * ∫ v in (a_P x)..(b_P x),
          ((condSuccessFactor p β_SF' α (plcpInterferingDist x.1 x.2 v)) ^ (-1 : ℝ) - 1)) - 1 := by
        rw [← (hinner_mom x).2]
        exact integral_nonneg fun η ↦ sub_nonneg.mpr (Real.one_le_exp (hU0 (x, η)))
      rw [← ofReal_norm, Real.norm_of_nonneg hnn]
    rw [hen2]; exact houter.2
  obtain ⟨hint_U_exp, _⟩ := poisson_exp_integral_nonneg (isPoissonRandomMeasure_poissonLaw Λ_P)
    hU_meas hU0 hU_int
  let Bad : Set ((ℝ × ℝ) × Measure ℝ) := (univ : Set (ℝ × ℝ)) ×ˢ egoFinSetᶜ
  have hae_bad := ae_measure_bad_eq_zero (Λ := Λ_P) (Bad := Bad)
    (MeasurableSet.univ.prod measurableSet_egoFinSet.compl)
    (by
      rw [show Λ_P = plcpIntensity lamV lamL from rfl, show Bad = univ ×ˢ egoFinSetᶜ from rfl,
        plcpIntensity_def, Measure.prod_prod, lineVehicleLaw_egoFinSet_compl, mul_zero])
  have hae_lines : (fun ω₂ ↦ Real.exp (∫ q, U q ∂ω₂)) =ᵐ[P_P] F_lines := by
    refine hae_bad.mono fun ω₂ hω₂ ↦ ?_
    have hae_q : (fun q : (ℝ × ℝ) × Measure ℝ ↦ ∫ v in Icc (a_P q.1) (b_P q.1),
        - Real.log (condSuccessFactor p β_SF' α (plcpInterferingDist q.1.1 q.1.2 v)) ∂q.2) =ᵐ[ω₂]
        U := by
      rw [EventuallyEq, ae_iff]; refine measure_mono_null (fun q hq ↦ ?_) hω₂
      by_contra hnot; have hmem : q.2 ∈ egoFinSet := by simpa [Bad] using hnot
      exact hq (by simp [U, hmem])
    have hint_eq : (∫ q, (∫ v in Icc (a_P q.1) (b_P q.1),
        Real.log (condSuccessFactor p β_SF' α (plcpInterferingDist q.1.1 q.1.2 v)) ∂q.2) ∂ω₂) =
        - ∫ q, U q ∂ω₂ := by
      rw [← integral_congr_ae hae_q, ← integral_neg]; congr 1 with q
      rw [integral_neg, neg_neg]
    dsimp only [F_lines]; rw [hint_eq, ← Real.exp_mul]; congr 1; ring
  have hint_lines : Integrable F_lines P_P := hint_U_exp.congr hae_lines
  rw [plcpProb_def, hsplit]
  exact Integrable.mul_prod hint_ego hint_lines

/-- **PLCP closed-form mean local delay (`main.tex:614, 846`)**: under `0 < p < 1` and bounded
interfering segment support, the PLCP mean local delay equals
`meanLocalDelay p (plcpMomentExpr ... (betaPrime β σ_bar R α) ... (-1 : ℂ)).re`. -/
theorem meanLocalDelay_plcp_eq
    {lamV lamL p β σ_bar R α R_P C R_max : ℝ} {a_P b_P : ℝ × ℝ → ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hβ : 0 ≤ β) (hσ : 0 < σ_bar) (hR : 0 < R)
    (hlamV : 0 ≤ lamV) (hlamL : 0 ≤ lamL) (hR_P : 0 < R_P)
    (ha_meas : Measurable a_P) (hb_meas : Measurable b_P) (hab : ∀ x, a_P x ≤ b_P x)
    (hC : ∀ x, b_P x - a_P x ≤ C) (hsupp : ∀ x : ℝ × ℝ, R_max < x.1 → a_P x = b_P x) :
    meanLocalDelay p (∫ ω, (plcpCondSuccessProb p (betaPrime β σ_bar R α) α R_P a_P b_P ω) ^
        (-1 : ℝ) ∂(plcpProb lamV lamL R_P)) =
      meanLocalDelay p
        (plcpMomentExpr lamV lamL p (betaPrime β σ_bar R α) α R_P a_P b_P (-1 : ℂ)).re := by
  have hβ' : 0 ≤ betaPrime β σ_bar R α := betaPrime_nonneg hβ hσ.le hR.le
  congr 1
  simpa only [Complex.ofReal_neg, Complex.ofReal_one] using
    plcp_real_moment_eq_of_bounded_support (C := C) (R_max := R_max) (α := α)
      hp0 hp1 hβ' hlamV hlamL hR_P ha_meas hb_meas hab hC hsupp (-1 : ℝ)

/-- **PLCP mean local delay Jensen lower bound (`main.tex:846-848`)**: the PLCP mean local delay
is bounded below by `1 / (p * plcpDetectionSuccessProb ...)`. -/
theorem meanLocalDelay_plcp_ge_inv_prob
    {lamV lamL p β σ_bar R α R_P C R_max : ℝ} {a_P b_P : ℝ × ℝ → ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hβ : 0 ≤ β) (hσ : 0 < σ_bar) (hR : 0 < R)
    (hlamV : 0 ≤ lamV) (hlamL : 0 ≤ lamL) (hR_P : 0 < R_P)
    (ha_meas : Measurable a_P) (hb_meas : Measurable b_P) (hab : ∀ x, a_P x ≤ b_P x)
    (hC : ∀ x, b_P x - a_P x ≤ C) (hsupp : ∀ x : ℝ × ℝ, R_max < x.1 → a_P x = b_P x) :
    1 / (p * plcpDetectionSuccessProb lamV lamL p β σ_bar R α R_P a_P b_P) ≤
      meanLocalDelay p
        (plcpMomentExpr lamV lamL p (betaPrime β σ_bar R α) α R_P a_P b_P (-1 : ℂ)).re := by
  have _ : IsProbabilityMeasure (plcpProb lamV lamL R_P) :=
    isProbabilityMeasure_plcpProb lamV lamL R_P
  have hβ' : 0 ≤ betaPrime β σ_bar R α := betaPrime_nonneg hβ hσ.le hR.le
  have hint1 : Integrable (plcpCondSuccessProb p (betaPrime β σ_bar R α) α R_P a_P b_P)
      (plcpProb lamV lamL R_P) :=
    Integrable.of_bound
      (aemeasurable_plcpCondSuccessProb lamV lamL p _ α R_P ha_meas hb_meas).aestronglyMeasurable
      1 (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (plcpCondSuccessProb_pos ..).le]
        exact plcpCondSuccessProb_le_one hp0 hp1.le hβ' a_P b_P ω)
  have hint_inv := integrable_plcpCondSuccessProb_inv (C := C) (R_max := R_max) (lamL := lamL)
    (α := α) hp0 hp1 hβ' hlamV hR_P ha_meas hb_meas hab hC hsupp
  rw [← meanLocalDelay_plcp_eq hp0 hp1 hβ hσ hR hlamV hlamL hR_P ha_meas hb_meas hab hC hsupp,
    plcpDetectionSuccessProb_def]
  exact meanLocalDelay_ge_inv_prob (plcpProb lamV lamL R_P) hp0
    (plcpCondSuccessProb_pos p _ α R_P a_P b_P) hint1 hint_inv

/-! ### BLCP Mean Local Delay Formula and Lower Bound -/

/-- **BLCP `-1`-th moment integrability**: under `0 < p < 1` and bounded line-segment length on
`[0, R_g] × [0, 2π)`, `(blcpCondSuccessProb ...)^(-1)` is integrable under `blcpProb`. -/
theorem integrable_blcpCondSuccessProb_inv
    {n_B : ℕ} {lamV R_g p β_SF' α R_B r₀ C : ℝ} {a_B b_B : ℝ × ℝ → ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hβ : 0 ≤ β_SF') (hlamV : 0 ≤ lamV)
    (hRg : 0 < R_g) (hR_B : 0 < R_B) (ha_meas : Measurable a_B) (hb_meas : Measurable b_B)
    (hab : ∀ x, a_B x ≤ b_B x)
    (hC : ∀ x ∈ Icc 0 R_g ×ˢ Ico 0 (2 * Real.pi), b_B x - a_B x ≤ C) :
    Integrable (fun ω ↦ (blcpCondSuccessProb n_B p β_SF' α R_B r₀ a_B b_B ω) ^ (-1 : ℝ))
      (blcpProb n_B lamV R_g R_B) := by
  classical
  have := sigmaFinite_ofReal_smul (volume.restrict (Icc (0 : ℝ) R_B)) lamV
  have := isProbabilityMeasure_blpStreetLaw hRg
  have := isProbabilityMeasure_blpSingleStreetLaw (lamV := lamV) hRg
  let f_ego : Measure ℝ → ℝ := fun ω₁ ↦
    (Real.exp (∫ v in Icc 0 R_B, Real.log (condSuccessFactor p β_SF' α v) ∂ω₁)) ^ (-1 : ℝ)
  let f_raw : (ℝ × ℝ) × Measure ℝ → ℝ := fun q ↦
    (Real.exp (∫ v in Icc (a_B q.1) (b_B q.1),
      Real.log (condSuccessFactor p β_SF' α (blcpInterferingDist r₀ q.1.1 q.1.2 v)) ∂q.2)) ^
      (-1 : ℝ)
  let u_good : (ℝ × ℝ) × Measure ℝ → ℝ := fun q ↦ egoFinSet.indicator (fun η ↦
    ∫ v in Icc (a_B q.1) (b_B q.1),
      - Real.log (condSuccessFactor p β_SF' α (blcpInterferingDist r₀ q.1.1 q.1.2 v)) ∂η) q.2
  let f_good : (ℝ × ℝ) × Measure ℝ → ℝ := fun q ↦ (Real.exp (- u_good q)) ^ (-1 : ℝ)
  have hsplit : (fun ω ↦ (blcpCondSuccessProb n_B p β_SF' α R_B r₀ a_B b_B ω) ^ (-1 : ℝ)) =
      fun ω ↦ f_ego ω.1 * (∏ i : Fin (n_B - 1), f_raw (ω.2 i)) := by
    ext ω; simp only [blcpCondSuccessProb_def, f_ego, f_raw, Real.exp_add]
    rw [Real.mul_rpow (Real.exp_pos _).le (Real.exp_pos _).le]; congr 1
    rw [← Real.exp_mul, Finset.sum_mul, Real.exp_sum]
    exact Finset.prod_congr rfl fun _ _ ↦ Real.exp_mul _ (-1 : ℝ)
  have hagree : ∀ q, q.2 ∈ egoFinSet → f_raw q = f_good q := fun q hq ↦ by
    simp only [f_raw, f_good, u_good, Set.indicator_of_mem hq, integral_neg, neg_neg]
  have hint_ego := (egoStreet_real_moment hp0 hp1 hβ hlamV hR_B (-1) (α := α)).1
  have hinner_mom : ∀ x : ℝ × ℝ, Integrable (fun η ↦ f_good (x, η)) (lineVehicleLaw lamV) ∧
      ∫ η, f_good (x, η) ∂(lineVehicleLaw lamV) = Real.exp (lamV * ∫ v in (a_B x)..(b_B x),
        ((condSuccessFactor p β_SF' α (blcpInterferingDist r₀ x.1 x.2 v)) ^ (-1 : ℝ) - 1)) := by
    intro x
    obtain ⟨h1, h2⟩ := lineVehicle_real_moment hp0 hp1 hβ hlamV (hab x)
      (measurable_blcpDist r₀ x.1 x.2) (blcpInterferingDist_nonneg r₀ x.1 x.2) (-1)
    have hae := (ae_mem_egoFinSet_lineVehicleLaw lamV).mono fun η hη ↦ hagree (x, η) hη
    exact ⟨h1.congr hae, by rw [← integral_congr_ae hae, h2, neg_lamV_one_sub_inv_eq]⟩
  have hint_outer : Integrable (fun x : ℝ × ℝ ↦ Real.exp (lamV * ∫ v in (a_B x)..(b_B x),
      ((condSuccessFactor p β_SF' α (blcpInterferingDist r₀ x.1 x.2 v)) ^ (-1 : ℝ) - 1)))
      (blpStreetLaw R_g) := by
    have hae := blpStreetLaw_def R_g ▸
      Measure.ae_smul_measure (ae_restrict_mem (measurableSet_Icc.prod measurableSet_Ico)) _
    refine Integrable.of_bound ((Real.continuous_exp.comp (continuous_id.const_mul lamV)
      ).comp_stronglyMeasurable (stronglyMeasurable_intervalIntegral_inv_sub (p := p)
        (β_SF' := β_SF') (α := α) (r₀ := r₀) ha_meas hb_meas hab)).aestronglyMeasurable
      (Real.exp (lamV * (max C 0 * ((1 - p)⁻¹ - 1)))) ?_
    filter_upwards [hae] with x hx
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_left
      (intervalIntegral_inv_sub_bounds hp0 hp1 hβ (hab x) (hC x hx)).2 hlamV
  have hf_good_int : Integrable f_good (blpSingleStreetLaw lamV R_g) := by
    have hm : Measurable f_good := (measurable_street_u_good (p := p) (β_SF' := β_SF') (α := α)
      (r₀ := r₀) ha_meas hb_meas).neg.exp.pow_const (-1 : ℝ)
    rw [blpSingleStreetLaw_def, integrable_prod_iff hm.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun x ↦ (hinner_mom x).1, hint_outer.congr (ae_of_all _ fun x ↦ ?_)⟩
    simp_rw [Real.norm_of_nonneg (show 0 ≤ f_good _ from Real.rpow_nonneg (Real.exp_pos _).le _),
      (hinner_mom x).2]
  have hpi_good : Integrable (fun ω₂ : Fin (n_B - 1) → ((ℝ × ℝ) × Measure ℝ) ↦
      ∏ i, f_good (ω₂ i)) (Measure.pi fun _ ↦ blpSingleStreetLaw lamV R_g) :=
    Integrable.fintype_prod fun _ ↦ hf_good_int
  have hae_fin : ∀ᵐ ω₂ ∂(Measure.pi fun _ : Fin (n_B - 1) ↦ blpSingleStreetLaw lamV R_g),
      ∀ i, (ω₂ i).2 ∈ egoFinSet := ae_all_iff.mpr fun i ↦
    ((blpSingleStreetLaw_def lamV R_g ▸ Measure.quasiMeasurePreserving_snd).comp
      (measurePreserving_eval _ i).quasiMeasurePreserving).ae
      (ae_mem_egoFinSet_lineVehicleLaw lamV)
  have hpi_raw : Integrable (fun ω₂ : Fin (n_B - 1) → ((ℝ × ℝ) × Measure ℝ) ↦
      ∏ i, f_raw (ω₂ i)) (Measure.pi fun _ ↦ blpSingleStreetLaw lamV R_g) :=
    hpi_good.congr (hae_fin.mono fun _ hω₂ ↦
      Finset.prod_congr rfl fun i _ ↦ (hagree _ (hω₂ i)).symm)
  rw [blcpProb_def, hsplit]
  exact Integrable.mul_prod hint_ego hpi_raw

/-- **BLCP closed-form mean local delay (`main.tex:614, 846, 854`)**: under `0 < p < 1` and bounded
interfering segment length on `[0, R_g] × [0, 2π)`, the BLCP mean local delay equals
`meanLocalDelay p (blcpMomentExpr ... (betaPrime β σ_bar R α) ... (-1 : ℂ)).re`. -/
theorem meanLocalDelay_blcp_eq
    {n_B : ℕ} {lamV R_g p β σ_bar R α R_B r₀ C : ℝ} {a_B b_B : ℝ × ℝ → ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hβ : 0 ≤ β) (hσ : 0 < σ_bar) (hR : 0 < R)
    (hlamV : 0 ≤ lamV) (hRg : 0 < R_g) (hR_B : 0 < R_B)
    (ha_meas : Measurable a_B) (hb_meas : Measurable b_B) (hab : ∀ x, a_B x ≤ b_B x)
    (hC : ∀ x ∈ Icc 0 R_g ×ˢ Ico 0 (2 * Real.pi), b_B x - a_B x ≤ C) :
    meanLocalDelay p (∫ ω, (blcpCondSuccessProb n_B p (betaPrime β σ_bar R α) α R_B r₀ a_B b_B ω) ^
        (-1 : ℝ) ∂(blcpProb n_B lamV R_g R_B)) =
      meanLocalDelay p
        (blcpMomentExpr n_B lamV R_g p (betaPrime β σ_bar R α) α R_B r₀ a_B b_B (-1 : ℂ)).re := by
  have hβ' : 0 ≤ betaPrime β σ_bar R α := betaPrime_nonneg hβ hσ.le hR.le
  congr 1
  simpa only [Complex.ofReal_neg, Complex.ofReal_one] using
    blcp_real_moment_eq_of_bounded (n_B := n_B) (C := C) (r₀ := r₀) (α := α)
      hp0 hp1 hβ' hlamV hRg hR_B ha_meas hb_meas hab hC (-1 : ℝ)

/-- **BLCP mean local delay Jensen lower bound (`main.tex:846-848, 854`)**: the BLCP mean local
delay is bounded below by `1 / (p * blcpDetectionSuccessProb ...)`. -/
theorem meanLocalDelay_blcp_ge_inv_prob
    {n_B : ℕ} {lamV R_g p β σ_bar R α R_B r₀ C : ℝ} {a_B b_B : ℝ × ℝ → ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hβ : 0 ≤ β) (hσ : 0 < σ_bar) (hR : 0 < R)
    (hlamV : 0 ≤ lamV) (hRg : 0 < R_g) (hR_B : 0 < R_B)
    (ha_meas : Measurable a_B) (hb_meas : Measurable b_B) (hab : ∀ x, a_B x ≤ b_B x)
    (hC : ∀ x ∈ Icc 0 R_g ×ˢ Ico 0 (2 * Real.pi), b_B x - a_B x ≤ C) :
    1 / (p * blcpDetectionSuccessProb n_B lamV R_g p β σ_bar R α R_B r₀ a_B b_B) ≤
      meanLocalDelay p
        (blcpMomentExpr n_B lamV R_g p (betaPrime β σ_bar R α) α R_B r₀ a_B b_B (-1 : ℂ)).re := by
  have _ : IsProbabilityMeasure (blcpProb n_B lamV R_g R_B) := isProbabilityMeasure_blcpProb n_B hRg
  have hβ' : 0 ≤ betaPrime β σ_bar R α := betaPrime_nonneg hβ hσ.le hR.le
  have hint1 : Integrable (blcpCondSuccessProb n_B p (betaPrime β σ_bar R α) α R_B r₀ a_B b_B)
      (blcpProb n_B lamV R_g R_B) :=
    Integrable.of_bound
      (aemeasurable_blcpCondSuccessProb n_B lamV R_g p _ α R_B r₀
        hRg ha_meas hb_meas).aestronglyMeasurable
      1 (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (blcpCondSuccessProb_pos ..).le]
        exact blcpCondSuccessProb_le_one hp0 hp1.le hβ' a_B b_B ω)
  have hint_inv := integrable_blcpCondSuccessProb_inv (n_B := n_B) (C := C) (r₀ := r₀) (α := α)
    hp0 hp1 hβ' hlamV hRg hR_B ha_meas hb_meas hab hC
  rw [← meanLocalDelay_blcp_eq hp0 hp1 hβ hσ hR hlamV hRg hR_B ha_meas hb_meas hab hC,
    blcpDetectionSuccessProb_def]
  exact meanLocalDelay_ge_inv_prob (blcpProb n_B lamV R_g R_B) hp0
    (blcpCondSuccessProb_pos n_B p _ α R_B r₀ a_B b_B) hint1 hint_inv

/-! ### Section 5.2: Continuity in Transmit Probability and Existence of `p*` -/

private lemma abs_cf_inv_sub_cf_inv_le {p_max β_SF' α w p₁ p₂ : ℝ}
    (hp1_nn : 0 ≤ p₁) (hp1_le : p₁ ≤ p_max) (hp2_nn : 0 ≤ p₂) (hp2_le : p₂ ≤ p_max)
    (hp_max : p_max < 1) (hβ : 0 ≤ β_SF') (hw : 0 ≤ w) :
    |(condSuccessFactor p₁ β_SF' α w) ^ (-1 : ℝ) -
        (condSuccessFactor p₂ β_SF' α w) ^ (-1 : ℝ)| ≤
      |p₁ - p₂| / (1 - p_max) ^ 2 := by
  rw [Real.rpow_neg_one, Real.rpow_neg_one, condSuccessFactor_def, condSuccessFactor_def]
  let u : ℝ := (1 + β_SF' * w ^ (-α))⁻¹
  have hden_ge : 1 ≤ 1 + β_SF' * w ^ (-α) := by linarith [mul_nonneg hβ (Real.rpow_nonneg hw (-α))]
  have hu0 : 0 < u := inv_pos.mpr (by linarith)
  have hu1 : u ≤ 1 := inv_le_one_of_one_le₀ hden_ge
  let c : ℝ := 1 - u
  have hc0 : 0 ≤ c := sub_nonneg.mpr hu1
  have hc1 : c ≤ 1 := by linarith
  have hc_eq : ∀ p : ℝ, p / (1 + β_SF' * w ^ (-α)) + (1 - p) = 1 - p * c := fun p ↦ by
    dsimp [c, u]; rw [div_eq_mul_inv]; ring
  rw [hc_eq p₁, hc_eq p₂]
  have hd1 : 1 - p_max ≤ 1 - p₁ * c := by nlinarith
  have hd2 : 1 - p_max ≤ 1 - p₂ * c := by nlinarith
  have h1p : 0 < 1 - p_max := sub_pos.mpr hp_max
  have hd1_pos : 0 < 1 - p₁ * c := h1p.trans_le hd1
  have hd2_pos : 0 < 1 - p₂ * c := h1p.trans_le hd2
  have hdiff : (1 - p₁ * c)⁻¹ - (1 - p₂ * c)⁻¹ =
      ((p₁ - p₂) * c) / ((1 - p₁ * c) * (1 - p₂ * c)) := by
    rw [eq_div_iff (mul_ne_zero hd1_pos.ne' hd2_pos.ne'), sub_mul]
    have hA : (1 - p₁ * c)⁻¹ * ((1 - p₁ * c) * (1 - p₂ * c)) = 1 - p₂ * c := by
      rw [← mul_assoc, inv_mul_cancel₀ hd1_pos.ne', one_mul]
    have hB : (1 - p₂ * c)⁻¹ * ((1 - p₁ * c) * (1 - p₂ * c)) = 1 - p₁ * c := by
      rw [mul_left_comm, inv_mul_cancel₀ hd2_pos.ne', mul_one]
    rw [hA, hB]; ring
  rw [hdiff, abs_div, abs_mul, abs_mul, abs_of_nonneg hc0, abs_of_pos hd1_pos, abs_of_pos hd2_pos]
  calc |p₁ - p₂| * c / ((1 - p₁ * c) * (1 - p₂ * c))
      ≤ |p₁ - p₂| * 1 / ((1 - p_max) * (1 - p_max)) := by gcongr
    _ = |p₁ - p₂| / (1 - p_max) ^ 2 := by rw [mul_one, sq]

private lemma continuousOn_intervalIntegral_one_sub_cf_inv_p
    {p_min p_max β_SF' α a b : ℝ} {w : ℝ → ℝ}
    (hp_min : 0 < p_min) (hp_max : p_max < 1) (hβ : 0 ≤ β_SF') (hab : a ≤ b)
    (hw_meas : Measurable w) (hw : ∀ v, 0 ≤ w v) :
    ContinuousOn
      (fun p ↦ ∫ v in a..b, (1 - (condSuccessFactor p β_SF' α (w v)) ^ (-1 : ℝ)))
      (Icc p_min p_max) := by
  intro p₀ hp₀
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  let K : ℝ := (b - a) / (1 - p_max) ^ 2
  have hK : 0 ≤ K := div_nonneg (sub_nonneg.mpr hab) (sq_nonneg _)
  have hbound_tend : Tendsto (fun p ↦ K * |p - p₀|) (𝓝[Icc p_min p_max] p₀) (𝓝 0) := by
    have h0 : K * |p₀ - p₀| = 0 := by simp
    rw [← h0]
    exact continuousWithinAt_const.mul ((continuousWithinAt_id.sub continuousWithinAt_const).abs)
  refine squeeze_zero' (eventually_of_mem self_mem_nhdsWithin fun _ _ ↦ norm_nonneg _)
    (eventually_of_mem self_mem_nhdsWithin fun p hp ↦ ?_) hbound_tend
  have hi1 := intervalIntegrable_one_sub_cf_inv_Icc (α := α) (hp_min.trans_le hp.1)
    (hp.2.trans_lt hp_max) hβ hw_meas hw a b
  have hi0 := intervalIntegrable_one_sub_cf_inv_Icc (α := α) (hp_min.trans_le hp₀.1)
    (hp₀.2.trans_lt hp_max) hβ hw_meas hw a b
  rw [Real.norm_eq_abs, ← intervalIntegral.integral_sub hi1 hi0]
  have hpt : ∀ v ∈ Icc a b,
      ‖(1 - (condSuccessFactor p β_SF' α (w v)) ^ (-1 : ℝ)) -
        (1 - (condSuccessFactor p₀ β_SF' α (w v)) ^ (-1 : ℝ))‖ ≤
        |p - p₀| / (1 - p_max) ^ 2 := fun v _ ↦ by
    rw [Real.norm_eq_abs, show (1 - (condSuccessFactor p β_SF' α (w v)) ^ (-1 : ℝ)) -
        (1 - (condSuccessFactor p₀ β_SF' α (w v)) ^ (-1 : ℝ)) =
        -((condSuccessFactor p β_SF' α (w v)) ^ (-1 : ℝ) -
          (condSuccessFactor p₀ β_SF' α (w v)) ^ (-1 : ℝ)) by ring, abs_neg]
    exact abs_cf_inv_sub_cf_inv_le (hp_min.trans_le hp.1).le hp.2
      (hp_min.trans_le hp₀.1).le hp₀.2 hp_max hβ (hw v)
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
    (C := |p - p₀| / (1 - p_max) ^ 2) fun v hv ↦ by
      rw [uIoc_of_le hab] at hv
      exact hpt v ⟨hv.1.le, hv.2⟩
  rw [Real.norm_eq_abs] at hnorm
  refine hnorm.trans_eq ?_
  rw [abs_of_nonneg (sub_nonneg.mpr hab)]
  dsimp [K]; ring

/-- **PLCP mean local delay continuity in transmit probability (`main.tex:846-853`)**: on any
compact search interval `[p_min, p_max] ⊆ (0, 1)`, `p ↦ meanLocalDelay p (plcpMomentExpr ... (-1))`
is continuous. -/
theorem continuousOn_meanLocalDelay_plcp_p
    {lamV lamL β σ_bar R α R_P p_min p_max C R_max : ℝ} {a_P b_P : ℝ × ℝ → ℝ}
    (hp_min : 0 < p_min) (hp_max : p_max < 1) (hβ : 0 ≤ β) (hσ : 0 < σ_bar) (hR : 0 < R)
    (hlamV : 0 ≤ lamV) (hlamL : 0 ≤ lamL) (hR_P : 0 < R_P)
    (ha_meas : Measurable a_P) (hb_meas : Measurable b_P) (hab : ∀ x, a_P x ≤ b_P x)
    (hC : ∀ x, b_P x - a_P x ≤ C) (hsupp : ∀ x : ℝ × ℝ, R_max < x.1 → a_P x = b_P x) :
    ContinuousOn
      (fun p ↦ meanLocalDelay p
        (plcpMomentExpr lamV lamL p (betaPrime β σ_bar R α) α R_P a_P b_P (-1 : ℂ)).re)
      (Icc p_min p_max) := by
  have hβ' : 0 ≤ betaPrime β σ_bar R α := betaPrime_nonneg hβ hσ.le hR.le
  let H : ℝ → ℝ × ℝ → ℝ := fun p x ↦ 1 - Real.exp (- lamV * ∫ v in (a_P x)..(b_P x),
    (1 - (condSuccessFactor p (betaPrime β σ_bar R α) α (plcpInterferingDist x.1 x.2 v)) ^
      (-1 : ℝ)))
  have hH_eq : ∀ p x, H p x = -(Real.exp (lamV * ∫ v in (a_P x)..(b_P x),
      ((condSuccessFactor p (betaPrime β σ_bar R α) α (plcpInterferingDist x.1 x.2 v)) ^
        (-1 : ℝ) - 1)) - 1) := fun p x ↦ by
    dsimp only [H]; rw [neg_lamV_one_sub_inv_eq]; ring
  have hH_int : ∀ p ∈ Icc p_min p_max, Integrable (H p) (plpLineIntensity2D lamL) := fun p hp ↦ by
    have hsm0 := stronglyMeasurable_intervalIntegral_inv_sub (p := p)
      (β_SF' := betaPrime β σ_bar R α) (α := α) (r₀ := 0) ha_meas hb_meas hab
    simp_rw [blcpInterferingDist_zero] at hsm0
    have hint_neg := plp_integrable_of_supp (lamL := lamL) (R_max := R_max)
      (M := Real.exp (lamV * (max C 0 * ((1 - p_max)⁻¹ - 1))) + 1)
      (((continuous_sub_right (1 : ℝ)).comp
        (Real.continuous_exp.comp (continuous_id.const_mul lamV))).comp_stronglyMeasurable hsm0)
      (fun x _ ↦ ?_) (fun x hx ↦ by simp [hsupp x hx])
    · exact hint_neg.neg.congr (ae_of_all _ fun x ↦ (hH_eq p x).symm)
    · have hbd := (intervalIntegral_inv_sub_bounds (α := α) (r₀ := 0) (r := x.1) (θ := x.2)
        (hp_min.trans_le hp.1) (hp.2.trans_lt hp_max) hβ' (hab x) (hC x)).2
      simp only [blcpInterferingDist_zero] at hbd
      have hinv_le : (1 - p)⁻¹ - 1 ≤ (1 - p_max)⁻¹ - 1 :=
        sub_le_sub_right (inv_anti₀ (sub_pos.mpr hp_max) (sub_le_sub_left hp.2 1)) 1
      have hmul : max C 0 * ((1 - p)⁻¹ - 1) ≤ max C 0 * ((1 - p_max)⁻¹ - 1) :=
        mul_le_mul_of_nonneg_left hinv_le (le_max_right C 0)
      exact (norm_sub_le _ _).trans (add_le_add ((Real.norm_of_nonneg (Real.exp_pos _).le).le.trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hbd.trans hmul) hlamV))) (by simp))
  let bound : ℝ × ℝ → ℝ := fun x ↦
    if x.1 ≤ R_max then 1 + Real.exp (lamV * (max C 0 * ((1 - p_max)⁻¹ - 1))) else 0
  have hbound_int : Integrable bound (plpLineIntensity2D lamL) := by
    refine plp_integrable_of_supp (lamL := lamL) (R_max := R_max)
      (M := 1 + Real.exp (lamV * (max C 0 * ((1 - p_max)⁻¹ - 1)))) ?_ ?_ ?_
    · exact (Measurable.ite (measurableSet_le measurable_fst measurable_const)
        measurable_const measurable_const).stronglyMeasurable
    · intro x _
      dsimp only [bound]
      split_ifs <;> [rw [Real.norm_of_nonneg (by positivity)]; (rw [norm_zero]; positivity)]
    · intro x hx; exact ite_eq_right_iff.mpr fun hle ↦ absurd hx (not_lt.mpr hle)
  have hcont_int : ContinuousOn (fun p ↦ ∫ x, H p x ∂(plpLineIntensity2D lamL))
      (Icc p_min p_max) := by
    intro p₀ hp₀
    refine MeasureTheory.continuousWithinAt_of_dominated (bound := bound) ?_ ?_ hbound_int ?_
    · filter_upwards [eventually_mem_nhdsWithin] with p hp
      exact (hH_int p hp).aestronglyMeasurable
    · filter_upwards [eventually_mem_nhdsWithin] with p hp
      refine ae_of_all _ fun x ↦ ?_
      dsimp only [bound]
      split_ifs with hx
      · have hbd := (intervalIntegral_inv_sub_bounds (α := α) (r₀ := 0) (r := x.1) (θ := x.2)
          (hp_min.trans_le hp.1) (hp.2.trans_lt hp_max) hβ' (hab x) (hC x)).2
        simp only [blcpInterferingDist_zero] at hbd
        have hinv_le : (1 - p)⁻¹ - 1 ≤ (1 - p_max)⁻¹ - 1 :=
          sub_le_sub_right (inv_anti₀ (sub_pos.mpr hp_max) (sub_le_sub_left hp.2 1)) 1
        have hmul : max C 0 * ((1 - p)⁻¹ - 1) ≤ max C 0 * ((1 - p_max)⁻¹ - 1) :=
          mul_le_mul_of_nonneg_left hinv_le (le_max_right C 0)
        dsimp only [H]
        rw [neg_lamV_one_sub_inv_eq]
        exact (norm_sub_le _ _).trans (add_le_add (by simp)
          ((Real.norm_of_nonneg (Real.exp_pos _).le).le.trans
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hbd.trans hmul) hlamV))))
      · dsimp only [H]
        rw [hsupp x (not_le.mp hx), intervalIntegral.integral_same, mul_zero,
          Real.exp_zero, sub_self, norm_zero]
    · refine ae_of_all _ fun x ↦ ?_
      refine (Continuous.continuousAt (by fun_prop : Continuous fun y : ℝ ↦
          1 - Real.exp (-lamV * y))).comp_continuousWithinAt ?_
      exact (continuousOn_intervalIntegral_one_sub_cf_inv_p hp_min hp_max hβ' (hab x)
        (measurable_plcpDist x.1 x.2) (plcpInterferingDist_nonneg x.1 x.2)) p₀ hp₀
  have hego_cont : ContinuousOn (fun p : ℝ ↦ - lamV * ∫ v in (0 : ℝ)..R_P,
      (1 - (condSuccessFactor p (betaPrime β σ_bar R α) α v) ^ (-1 : ℝ))) (Icc p_min p_max) := by
    have hw_cont := continuousOn_intervalIntegral_one_sub_cf_inv_p (w := fun v : ℝ ↦ max v 0)
      (α := α) hp_min hp_max hβ' hR_P.le (continuous_id.max continuous_const).measurable
      (fun _ ↦ le_max_right _ _)
    refine ((continuousOn_const (c := -lamV)).mul hw_cont).congr fun p _ ↦ ?_
    congr 1
    refine intervalIntegral.integral_congr fun v hv ↦ ?_
    rw [uIcc_of_le hR_P.le] at hv; rw [max_eq_left hv.1]
  have hinv_p : ContinuousOn (fun p : ℝ ↦ (1 : ℝ) / p) (Icc p_min p_max) :=
    continuousOn_const.div continuousOn_id fun p hp ↦ (hp_min.trans_le hp.1).ne'
  have houter : ContinuousOn (fun p : ℝ ↦ (1 / p) * Real.exp ((- lamV * ∫ v in (0 : ℝ)..R_P,
      (1 - (condSuccessFactor p (betaPrime β σ_bar R α) α v) ^ (-1 : ℝ))) -
      ∫ x, H p x ∂(plpLineIntensity2D lamL))) (Icc p_min p_max) :=
    hinv_p.mul (Real.continuous_exp.comp_continuousOn (hego_cont.sub hcont_int))
  refine houter.congr fun p hp ↦ ?_
  rw [meanLocalDelay_def]
  have hmom := plcpMomentExpr_ofReal (a_P := a_P) (b_P := b_P) (lamV := lamV) (lamL := lamL)
    (α := α) (hp_min.trans_le hp.1) (hp.2.trans_lt hp_max).le hβ' hR_P (-1 : ℝ)
  simp only [Complex.ofReal_neg, Complex.ofReal_one] at hmom
  rw [hmom, Complex.ofReal_re]
  congr 2
  rw [integral_plpLineIntensity2D_eq hlamL (hH_int p hp), smul_eq_mul]

/-- **Optimal transmit probability existence (`main.tex:846-853`, PLCP)**: on any nonempty
compact interval `[p_min, p_max] ⊆ (0, 1)`, there exists an optimal transmit probability `p*`
minimizing the PLCP mean local delay. -/
theorem exists_optimal_transmitProb_plcp
    {lamV lamL β σ_bar R α R_P p_min p_max C R_max : ℝ} {a_P b_P : ℝ × ℝ → ℝ}
    (hp_min : 0 < p_min) (hp_le : p_min ≤ p_max) (hp_max : p_max < 1)
    (hβ : 0 ≤ β) (hσ : 0 < σ_bar) (hR : 0 < R) (hlamV : 0 ≤ lamV) (hlamL : 0 ≤ lamL)
    (hR_P : 0 < R_P) (ha_meas : Measurable a_P) (hb_meas : Measurable b_P)
    (hab : ∀ x, a_P x ≤ b_P x) (hC : ∀ x, b_P x - a_P x ≤ C)
    (hsupp : ∀ x : ℝ × ℝ, R_max < x.1 → a_P x = b_P x) :
    ∃ p_opt ∈ Icc p_min p_max, IsMinOn
      (fun p ↦ meanLocalDelay p
        (plcpMomentExpr lamV lamL p (betaPrime β σ_bar R α) α R_P a_P b_P (-1 : ℂ)).re)
      (Icc p_min p_max) p_opt :=
  isCompact_Icc.exists_isMinOn ⟨p_min, left_mem_Icc.mpr hp_le⟩
    (continuousOn_meanLocalDelay_plcp_p hp_min hp_max hβ hσ hR hlamV hlamL hR_P
      ha_meas hb_meas hab hC hsupp)

/-- **BLCP mean local delay continuity in transmit probability (`main.tex:846, 854-856`)**: on any
compact search interval `[p_min, p_max] ⊆ (0, 1)`, `p ↦ meanLocalDelay p (blcpMomentExpr ... (-1))`
is continuous. -/
theorem continuousOn_meanLocalDelay_blcp_p
    {n_B : ℕ} {lamV R_g β σ_bar R α R_B r₀ p_min p_max C : ℝ} {a_B b_B : ℝ × ℝ → ℝ}
    (hp_min : 0 < p_min) (hp_max : p_max < 1) (hβ : 0 ≤ β) (hσ : 0 < σ_bar) (hR : 0 < R)
    (hlamV : 0 ≤ lamV) (hRg : 0 < R_g) (hR_B : 0 < R_B)
    (ha_meas : Measurable a_B) (hb_meas : Measurable b_B) (hab : ∀ x, a_B x ≤ b_B x)
    (hC : ∀ x ∈ Icc 0 R_g ×ˢ Ico 0 (2 * Real.pi), b_B x - a_B x ≤ C) :
    ContinuousOn
      (fun p ↦ meanLocalDelay p
        (blcpMomentExpr n_B lamV R_g p (betaPrime β σ_bar R α) α R_B r₀ a_B b_B (-1 : ℂ)).re)
      (Icc p_min p_max) := by
  have _ : IsProbabilityMeasure (blpStreetLaw R_g) := isProbabilityMeasure_blpStreetLaw hRg
  have hβ' : 0 ≤ betaPrime β σ_bar R α := betaPrime_nonneg hβ hσ.le hR.le
  let G : ℝ → ℝ × ℝ → ℝ := fun p x ↦ Real.exp (- lamV * ∫ v in (a_B x)..(b_B x),
    (1 - (condSuccessFactor p (betaPrime β σ_bar R α) α (blcpInterferingDist r₀ x.1 x.2 v)) ^
      (-1 : ℝ)))
  let M_bd : ℝ := Real.exp (lamV * (max C 0 * ((1 - p_max)⁻¹ - 1)))
  have hG_int : ∀ p ∈ Icc p_min p_max, Integrable (G p) (blpStreetLaw R_g) := fun p hp ↦ by
    have hae := blpStreetLaw_def R_g ▸
      Measure.ae_smul_measure (ae_restrict_mem (measurableSet_Icc.prod measurableSet_Ico)) _
    have hsm := (Real.continuous_exp.comp (continuous_id.const_mul lamV)).comp_stronglyMeasurable
      (stronglyMeasurable_intervalIntegral_inv_sub (p := p) (β_SF' := betaPrime β σ_bar R α)
        (α := α) (r₀ := r₀) ha_meas hb_meas hab)
    have hG_eq : G p = fun x ↦ Real.exp (lamV * ∫ v in (a_B x)..(b_B x),
        ((condSuccessFactor p (betaPrime β σ_bar R α) α
          (blcpInterferingDist r₀ x.1 x.2 v)) ^ (-1 : ℝ) - 1)) := by
      ext x; dsimp only [G]; rw [neg_lamV_one_sub_inv_eq]
    rw [hG_eq]
    refine Integrable.of_bound hsm.aestronglyMeasurable M_bd ?_
    filter_upwards [hae] with x hx
    have hbd := (intervalIntegral_inv_sub_bounds (α := α) (r₀ := r₀) (r := x.1) (θ := x.2)
      (hp_min.trans_le hp.1) (hp.2.trans_lt hp_max) hβ' (hab x) (hC x hx)).2
    have hinv_le : (1 - p)⁻¹ - 1 ≤ (1 - p_max)⁻¹ - 1 :=
      sub_le_sub_right (inv_anti₀ (sub_pos.mpr hp_max) (sub_le_sub_left hp.2 1)) 1
    have hmul : max C 0 * ((1 - p)⁻¹ - 1) ≤ max C 0 * ((1 - p_max)⁻¹ - 1) :=
      mul_le_mul_of_nonneg_left hinv_le (le_max_right C 0)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_left (hbd.trans hmul) hlamV
  have hcont_int : ContinuousOn (fun p ↦ ∫ x, G p x ∂(blpStreetLaw R_g)) (Icc p_min p_max) := by
    intro p₀ hp₀
    have hae := blpStreetLaw_def R_g ▸
      Measure.ae_smul_measure (ae_restrict_mem (measurableSet_Icc.prod measurableSet_Ico)) _
    refine MeasureTheory.continuousWithinAt_of_dominated (bound := fun _ ↦ M_bd) ?_ ?_
      (integrable_const M_bd) ?_
    · filter_upwards [eventually_mem_nhdsWithin] with p hp
      exact (hG_int p hp).aestronglyMeasurable
    · filter_upwards [eventually_mem_nhdsWithin] with p hp
      filter_upwards [hae] with x hx
      have hbd := (intervalIntegral_inv_sub_bounds (α := α) (r₀ := r₀) (r := x.1) (θ := x.2)
        (hp_min.trans_le hp.1) (hp.2.trans_lt hp_max) hβ' (hab x) (hC x hx)).2
      have hinv_le : (1 - p)⁻¹ - 1 ≤ (1 - p_max)⁻¹ - 1 :=
        sub_le_sub_right (inv_anti₀ (sub_pos.mpr hp_max) (sub_le_sub_left hp.2 1)) 1
      have hmul : max C 0 * ((1 - p)⁻¹ - 1) ≤ max C 0 * ((1 - p_max)⁻¹ - 1) :=
        mul_le_mul_of_nonneg_left hinv_le (le_max_right C 0)
      dsimp only [G]
      rw [neg_lamV_one_sub_inv_eq, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
      exact mul_le_mul_of_nonneg_left (hbd.trans hmul) hlamV
    · refine ae_of_all _ fun x ↦ ?_
      refine (Continuous.continuousAt (by fun_prop : Continuous fun y : ℝ ↦
          Real.exp (-lamV * y))).comp_continuousWithinAt ?_
      exact (continuousOn_intervalIntegral_one_sub_cf_inv_p hp_min hp_max hβ' (hab x)
        (measurable_blcpDist r₀ x.1 x.2) (blcpInterferingDist_nonneg r₀ x.1 x.2)) p₀ hp₀
  have hego_cont : ContinuousOn (fun p : ℝ ↦ Real.exp (- lamV * ∫ v in (0 : ℝ)..R_B,
      (1 - (condSuccessFactor p (betaPrime β σ_bar R α) α v) ^ (-1 : ℝ))))
      (Icc p_min p_max) := by
    have hw_cont := continuousOn_intervalIntegral_one_sub_cf_inv_p (w := fun v : ℝ ↦ max v 0)
      (α := α) hp_min hp_max hβ' hR_B.le (continuous_id.max continuous_const).measurable
      (fun _ ↦ le_max_right _ _)
    refine (Real.continuous_exp.comp_continuousOn
      ((continuousOn_const (c := -lamV)).mul hw_cont)).congr fun p _ ↦ ?_
    congr 2
    refine intervalIntegral.integral_congr fun v hv ↦ ?_
    rw [uIcc_of_le hR_B.le] at hv; rw [max_eq_left hv.1]
  have hinv_p : ContinuousOn (fun p : ℝ ↦ (1 : ℝ) / p) (Icc p_min p_max) :=
    continuousOn_const.div continuousOn_id fun p hp ↦ (hp_min.trans_le hp.1).ne'
  have houter : ContinuousOn (fun p : ℝ ↦ (1 / p) * ((Real.exp (- lamV * ∫ v in (0 : ℝ)..R_B,
      (1 - (condSuccessFactor p (betaPrime β σ_bar R α) α v) ^ (-1 : ℝ)))) *
      (∫ x, G p x ∂(blpStreetLaw R_g)) ^ (n_B - 1))) (Icc p_min p_max) :=
    hinv_p.mul (hego_cont.mul (hcont_int.pow (n_B - 1)))
  refine houter.congr fun p hp ↦ ?_
  rw [meanLocalDelay_def]
  have hmom := blcpMomentExpr_ofReal (n_B := n_B) (a_B := a_B) (b_B := b_B) (lamV := lamV)
    (R_g := R_g) (r₀ := r₀) (α := α) (hp_min.trans_le hp.1) (hp.2.trans_lt hp_max).le hβ'
    hR_B (-1 : ℝ)
  simp only [Complex.ofReal_neg, Complex.ofReal_one] at hmom
  rw [hmom, Complex.ofReal_re]
  congr 1
  rw [integral_blpStreetLaw_eq hRg (hG_int p hp), smul_eq_mul]

/-- **Optimal transmit probability existence (`main.tex:846, 854-856`, BLCP)**: on any nonempty
compact interval `[p_min, p_max] ⊆ (0, 1)`, there exists an optimal transmit probability `p*`
minimizing the BLCP mean local delay. -/
theorem exists_optimal_transmitProb_blcp
    {n_B : ℕ} {lamV R_g β σ_bar R α R_B r₀ p_min p_max C : ℝ} {a_B b_B : ℝ × ℝ → ℝ}
    (hp_min : 0 < p_min) (hp_le : p_min ≤ p_max) (hp_max : p_max < 1)
    (hβ : 0 ≤ β) (hσ : 0 < σ_bar) (hR : 0 < R) (hlamV : 0 ≤ lamV) (hRg : 0 < R_g)
    (hR_B : 0 < R_B) (ha_meas : Measurable a_B) (hb_meas : Measurable b_B)
    (hab : ∀ x, a_B x ≤ b_B x)
    (hC : ∀ x ∈ Icc 0 R_g ×ˢ Ico 0 (2 * Real.pi), b_B x - a_B x ≤ C) :
    ∃ p_opt ∈ Icc p_min p_max, IsMinOn
      (fun p ↦ meanLocalDelay p
        (blcpMomentExpr n_B lamV R_g p (betaPrime β σ_bar R α) α R_B r₀ a_B b_B (-1 : ℂ)).re)
      (Icc p_min p_max) p_opt :=
  isCompact_Icc.exists_isMinOn ⟨p_min, left_mem_Icc.mpr hp_le⟩
    (continuousOn_meanLocalDelay_blcp_p hp_min hp_max hβ hσ hR hlamV hRg hR_B
      ha_meas hb_meas hab hC)

end Papers.arxiv_2412_00441
