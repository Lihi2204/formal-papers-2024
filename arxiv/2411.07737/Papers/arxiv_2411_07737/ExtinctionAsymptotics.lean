module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. P. Zhiyanov, A. V. Shklyaev, "On
   Asymptotic Behavior of Extinction Moment of Critical Bisexual Branching Process in Random
   Environment", arXiv:2411.07737, https://arxiv.org/abs/2411.07737. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Papers.arxiv_2411_07737.Model
public import Papers.arxiv_2411_07737.RandomWalkHitting
public import TauCeti.Probability.Distributions.Levy.Basic
public import TauCeti.Probability.Distributions.Levy.Cdf

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.Floor
import Papers.arxiv_2411_07737.Auxiliary
import Papers.arxiv_2411_07737.QuenchedBounds
import Papers.arxiv_2411_07737.QuenchedStep
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Cdf

/-!
# Extinction-Moment Asymptotics of Critical BBPRE

Formalizes the limiting Lévy density `p_χ`, almost-sure finiteness of the extinction time `τ`,
the BBPRE specialization of Lemma 7 (`lemma:rw-descent-asymptotics`), the quenched residual tail
convergence (`eq:extinction-max`, `eq:extinction-shift`, `eq:extinction-theta`,
`eq:extinction-first-conv`), Lemma 9 (`lemma:existance`), Lemma 8 (`lemma:extinction`), and
Theorem 1 (`theorem:main`) from `arXiv:2411.07737v1`.

Main declarations:
- `extinctionLimitDensity`, `levyPDFReal_zero_inv_eq`,
  `levyMeasure_eq_withDensity_extinctionLimitDensity`,
  `cdf_levyMeasure_eq_integral_extinctionLimitDensity`
- `scaledExtinctionTime`, `scaledExtinctionTime_measurable`, `ae_extinctionTime_lt_top`
- `tendsto_bbpre_rwHittingTime_le_cdf_levy`, `tendsto_bbpre_rwScaledHittingTime_levyMeasure`
- `tendsto_measureReal_exists_lt_hittingTime_two_zeta_sub_xi_gt_zero`,
  `tendsto_measureReal_hittingTime_neg_xi_gt_zero`,
  `tendsto_measureReal_hittingTime_exp_neg_xi_gt_zero`,
  `tendsto_measureReal_hittingTime_rpow_gt_mul_exp_zero`,
  `tendsto_measureReal_quenched_bbpre_hittingTime_gt_two_mul_exp_gt_zero`,
  `tendsto_measureReal_bbpre_hittingTime_gt_two_mul_exp_zero`
- `tendsto_measureReal_bbpre_hittingTime_eq_zero`, `tendsto_measureReal_bbpre_hittingTime_pos`
- `tendsto_measureReal_quenched_bbpre_hittingTime_add_pos_le_gt_zero`,
  `tendsto_measureReal_bbpre_hittingTime_add_pos_zero`,
  `tendsto_measureReal_exists_hittingTime_bbpre_add_pos_zero`
- `tendsto_measureReal_extinctionTime_le_natCast_floor_cdf_levy`,
  `tendsto_measureReal_extinctionTime_le_cdf_levy`,
  `tendsto_measureReal_extinctionTime_le_integral_extinctionLimitDensity`,
  `tendsto_scaledExtinctionTime_levyMeasure`

Source correspondence (`arXiv:2411.07737v1`):
- `lemma:rw-descent-asymptotics`: `tendsto_bbpre_rwScaledHittingTime_levyMeasure`
- `eq:extinction-max`, `eq:extinction-shift`, `eq:extinction-theta`, `eq:extinction-first-conv`:
  `tendsto_measureReal_exists_lt_hittingTime_two_zeta_sub_xi_gt_zero`,
  `tendsto_measureReal_hittingTime_exp_neg_xi_gt_zero`,
  `tendsto_measureReal_hittingTime_rpow_gt_mul_exp_zero`,
  `tendsto_measureReal_bbpre_hittingTime_gt_two_mul_exp_zero`
- `lemma:extinction`, `lemma:existance`, `theorem:main`:
  `tendsto_measureReal_bbpre_hittingTime_add_pos_zero`,
  `tendsto_measureReal_bbpre_hittingTime_pos`, `tendsto_scaledExtinctionTime_levyMeasure`

Source discrepancies: in `eq:extinction-max` (`arXiv:2411.07737v1`), repaired Lemma 6 yields
`2 * zeta - xi` rather than `zeta - xi`; Lemmas 8–9 and Theorem 1 hold for all `0 < α < 1` via
Remark 1. All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2411_07737

/-! ### Closed-Form Density of the Limiting Lévy Law -/

section LimitingDensity

/-- Closed-form probability density function
`t ↦ (√(2 * π * σSq * t ^ 3))⁻¹ * exp (-(1 / (2 * σSq * t)))` for `t > 0` (and `0` for `t ≤ 0`)
of the limiting scaled extinction time `χ` in Theorem 1 and Lemma 7. -/
def extinctionLimitDensity (σSq t : ℝ) : ℝ :=
  if 0 < t then (√(2 * Real.pi * σSq * t ^ 3))⁻¹ * Real.exp (-(1 / (2 * σSq * t))) else 0

/-- Unfolding equality for `extinctionLimitDensity`. -/
theorem extinctionLimitDensity_def (σSq t : ℝ) :
    extinctionLimitDensity σSq t =
      if 0 < t then (√(2 * Real.pi * σSq * t ^ 3))⁻¹ * Real.exp (-(1 / (2 * σSq * t))) else 0 := by
  rfl

/-- Formula for `extinctionLimitDensity` on `(0, ∞)`. -/
theorem extinctionLimitDensity_of_pos {t : ℝ} (ht : 0 < t) (σSq : ℝ) :
    extinctionLimitDensity σSq t =
      (√(2 * Real.pi * σSq * t ^ 3))⁻¹ * Real.exp (-(1 / (2 * σSq * t))) := by
  rw [extinctionLimitDensity_def, ite_eq_left_iff.mpr fun h ↦ absurd ht h]

/-- Formula `extinctionLimitDensity σSq t = 0` on `(-∞, 0]`. -/
theorem extinctionLimitDensity_of_nonpos {t : ℝ} (ht : t ≤ 0) (σSq : ℝ) :
    extinctionLimitDensity σSq t = 0 := by
  rw [extinctionLimitDensity_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr ht)]

/-- Nonnegativity of `extinctionLimitDensity`. -/
theorem extinctionLimitDensity_nonneg (σSq t : ℝ) : 0 ≤ extinctionLimitDensity σSq t := by
  rw [extinctionLimitDensity_def]
  split_ifs
  · exact mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Real.exp_pos _).le
  · exact le_rfl

/-- Strict positivity of `extinctionLimitDensity` for `0 < σSq` and `0 < t`. -/
theorem extinctionLimitDensity_pos {σSq t : ℝ} (hσ : 0 < σSq) (ht : 0 < t) :
    0 < extinctionLimitDensity σSq t := by
  rw [extinctionLimitDensity_of_pos ht]
  exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))) (Real.exp_pos _)

/-- Measurability of `extinctionLimitDensity σSq`. -/
theorem measurable_extinctionLimitDensity (σSq : ℝ) :
    Measurable (extinctionLimitDensity σSq) := by
  rw [funext (extinctionLimitDensity_def σSq)]
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  exact ((Real.continuous_sqrt.measurable.comp
    (measurable_const.mul (measurable_id.pow_const 3))).inv).mul
    (Real.measurable_exp.comp ((measurable_const.div (measurable_const.mul measurable_id)).neg))

/-- Identification of `TauCeti.Probability.levyPDFReal 0 σSq⁻¹` with `extinctionLimitDensity σSq`
for `0 < σSq`. -/
theorem levyPDFReal_zero_inv_eq {σSq : ℝ} (hσ : 0 < σSq) (t : ℝ) :
    TauCeti.Probability.levyPDFReal 0 σSq⁻¹ t = extinctionLimitDensity σSq t := by
  rcases le_or_gt t 0 with ht | ht
  · rw [TauCeti.Probability.levyPDFReal_of_le ht, extinctionLimitDensity_of_nonpos ht]
  · rw [TauCeti.Probability.levyPDFReal_of_lt ht, extinctionLimitDensity_of_pos ht, sub_zero]
    have hsqrt_c : √(σSq⁻¹ / (2 * Real.pi)) = (√(2 * Real.pi * σSq))⁻¹ := by
      rw [div_eq_mul_inv, ← mul_inv, mul_comm σSq (2 * Real.pi), Real.sqrt_inv]
    have hrpow_t : t ^ (-(3 / 2 : ℝ)) = (√(t ^ 3))⁻¹ := by
      rw [Real.rpow_neg ht.le, Real.sqrt_eq_rpow, ← Real.rpow_natCast t 3, ← Real.rpow_mul ht.le]
      norm_num
    rw [hsqrt_c, hrpow_t, ← mul_inv, ← Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi * σSq),
      show -σSq⁻¹ / (2 * t) = -(1 / (2 * σSq * t)) by field_simp]

/-- Representation of the limiting Lévy law `TauCeti.Probability.levyMeasure 0 σSq⁻¹` via
`Measure.withDensity` of `extinctionLimitDensity σSq`. -/
theorem levyMeasure_eq_withDensity_extinctionLimitDensity {σSq : ℝ} (hσ : 0 < σSq) :
    TauCeti.Probability.levyMeasure 0 σSq⁻¹ =
      volume.withDensity (fun t ↦ ENNReal.ofReal (extinctionLimitDensity σSq t)) := by
  rw [TauCeti.Probability.levyMeasure_eq_withDensity]
  congr 1; ext t
  rw [TauCeti.Probability.levyPDF_eq_ofReal, levyPDFReal_zero_inv_eq hσ]

/-- Cumulative distribution function of `TauCeti.Probability.levyMeasure 0 σSq⁻¹` expressed as the
Bochner integral of `extinctionLimitDensity σSq` over `(-∞, x]`. -/
theorem cdf_levyMeasure_eq_integral_extinctionLimitDensity {σSq : ℝ} (hσ : 0 < σSq) (x : ℝ) :
    cdf (TauCeti.Probability.levyMeasure 0 σSq⁻¹) x =
      ∫ t in Set.Iic x, extinctionLimitDensity σSq t := by
  have _ := TauCeti.Probability.isProbabilityMeasure_levyMeasure (inv_pos.mpr hσ) 0
  rw [ProbabilityTheory.cdf_eq_real, measureReal_def,
    levyMeasure_eq_withDensity_extinctionLimitDensity hσ, withDensity_apply _ measurableSet_Iic,
    ← integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun t ↦ extinctionLimitDensity_nonneg σSq t)
      (measurable_extinctionLimitDensity σSq).aestronglyMeasurable]

end LimitingDensity

/-! ### Scaled Extinction Time -/

section ScaledExtinctionTime

/-- Normalized extinction time `((extinctionTime L F M η N ω).toNat : ℝ) / (Real.log N) ^ 2`
studied in Theorem 1 (`τ / ln^2 N`). -/
def scaledExtinctionTime {Ω : Type*} (L : ℕ → ℕ → ℝ → ℕ) (F M : ℕ → ℕ → Ω → ℕ)
    (η : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) : ℝ :=
  ((extinctionTime L F M η N ω).toNat : ℝ) / (Real.log N) ^ 2

/-- Unfolding equality for `scaledExtinctionTime`. -/
theorem scaledExtinctionTime_def {Ω : Type*} (L : ℕ → ℕ → ℝ → ℕ) (F M : ℕ → ℕ → Ω → ℕ)
    (η : ℕ → Ω → ℝ) (N : ℕ) :
    scaledExtinctionTime L F M η N =
      fun ω ↦ ((extinctionTime L F M η N ω).toNat : ℝ) / (Real.log N) ^ 2 := by rfl

/-- Applied unfolding equality for `scaledExtinctionTime`. -/
@[simp]
theorem scaledExtinctionTime_apply {Ω : Type*} (L : ℕ → ℕ → ℝ → ℕ) (F M : ℕ → ℕ → Ω → ℕ)
    (η : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) :
    scaledExtinctionTime L F M η N ω =
      ((extinctionTime L F M η N ω).toNat : ℝ) / (Real.log N) ^ 2 := by rfl

/-- Measurability of `(extinctionTime L F M η N ·).toNat`. -/
theorem extinctionTime_toNat_measurable {Ω : Type*} [MeasurableSpace Ω] {L : ℕ → ℕ → ℝ → ℕ}
    (hL_meas : ∀ x y : ℕ, Measurable (fun z ↦ L x y z))
    {F M : ℕ → ℕ → Ω → ℕ} (hF : ∀ n j : ℕ, Measurable (F n j))
    (hM : ∀ n j : ℕ, Measurable (M n j)) {η : ℕ → Ω → ℝ} (hη : ∀ n : ℕ, Measurable (η n))
    (N : ℕ) : Measurable (fun ω ↦ (extinctionTime L F M η N ω).toNat) := by
  have hext := extinctionTime_measurable hL_meas hF hM hη N
  refine measurable_to_countable' fun k ↦ ?_
  by_cases hk : k = 0
  · subst hk
    rw [show (fun ω ↦ (extinctionTime L F M η N ω).toNat) ⁻¹' {0} =
        extinctionTime L F M η N ⁻¹' {⊤} by
      ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff]
      refine ⟨fun h0 ↦ by_contra fun hne ↦ ?_, fun htop ↦ by simp [htop]⟩
      obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne
      have hpos := one_le_extinctionTime L F M η N ω
      rw [← hm, ENat.toNat_natCast] at h0; rw [← hm, h0] at hpos
      exact absurd hpos (by decide)]
    exact hext (MeasurableSet.singleton ⊤)
  · rw [show (fun ω ↦ (extinctionTime L F M η N ω).toNat) ⁻¹' {k} =
        extinctionTime L F M η N ⁻¹' {(k : ℕ∞)} by
      ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff]
      refine ⟨fun hto ↦ ?_, fun h ↦ by rw [h, ENat.toNat_natCast]⟩
      have hne : extinctionTime L F M η N ω ≠ ⊤ := fun htop ↦ by
        rw [htop, ENat.toNat_top] at hto; exact hk hto.symm
      obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne
      rw [← hm, ENat.toNat_natCast] at hto; rw [← hm, hto]]
    exact hext (MeasurableSet.singleton (k : ℕ∞))

/-- Measurability of `scaledExtinctionTime L F M η N`. -/
theorem scaledExtinctionTime_measurable {Ω : Type*} [MeasurableSpace Ω] {L : ℕ → ℕ → ℝ → ℕ}
    (hL_meas : ∀ x y : ℕ, Measurable (fun z ↦ L x y z))
    {F M : ℕ → ℕ → Ω → ℕ} (hF : ∀ n j : ℕ, Measurable (F n j))
    (hM : ∀ n j : ℕ, Measurable (M n j)) {η : ℕ → Ω → ℝ} (hη : ∀ n : ℕ, Measurable (η n))
    (N : ℕ) : Measurable (scaledExtinctionTime L F M η N) := by
  rw [scaledExtinctionTime_def]
  exact (measurable_from_top.comp (extinctionTime_toNat_measurable hL_meas hF hM hη N)).div_const _

end ScaledExtinctionTime

/-! ### Private Section-Free Helpers -/

private theorem xi_zero_eq_xiFn {Ω : Type*} (g : ℝ → ℝ → ℝ → ℝ) (κ : Kernel ℝ (ℕ × ℕ))
    (η : ℕ → Ω → ℝ) : xi g κ η 0 = fun ω ↦ xiFn g κ (η 0 ω) :=
  funext (xi_apply g κ η 0)

private theorem integral_xi_zero_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η : ℕ → Ω → ℝ} {g : ℝ → ℝ → ℝ → ℝ} {κ : Kernel ℝ (ℕ × ℕ)}
    (hCrit : IsCriticalNonDegenerate P η g κ) : ∫ ω, xi g κ η 0 ω ∂P = 0 := by
  simpa only [xi_apply] using hCrit.integral_xi_eq_zero

private theorem variance_xi_zero_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η : ℕ → Ω → ℝ} {g : ℝ → ℝ → ℝ → ℝ} {κ : Kernel ℝ (ℕ × ℕ)}
    (hCrit : IsCriticalNonDegenerate P η g κ) : 0 < Var[xi g κ η 0; P] := by
  rw [xi_zero_eq_xiFn]; exact hCrit.variance_xi_pos

private theorem tendsto_rwHittingThreshold_atBot {β : ℝ} (hβ : 1 < β) :
    Tendsto (fun K : ℕ ↦ rwHittingThreshold β K) atTop atBot := by
  have hlog : Tendsto (fun K : ℕ ↦ Real.log K) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hexp_pos : 0 < 1 - 2 / (1 + β) := by
    have : 2 / (1 + β) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    linarith
  have hrpow_zero : Tendsto (fun K : ℕ ↦ (Real.log K) ^ (2 / (1 + β) - 1)) atTop (𝓝 0) :=
    ((tendsto_rpow_neg_atTop hexp_pos).comp hlog).congr fun K ↦ by
      simp only [Function.comp_apply, neg_sub]
  have hfac : Tendsto (fun K : ℕ ↦ (Real.log K) ^ (2 / (1 + β) - 1) - 1) atTop (𝓝 (-1)) := by
    simpa only [zero_sub] using hrpow_zero.sub tendsto_const_nhds
  refine (Filter.Tendsto.atTop_mul_neg (by norm_num : (-1 : ℝ) < 0) hlog hfac).congr' ?_
  filter_upwards [Filter.Ici_mem_atTop 2] with K hK2
  have hlog_pos : 0 < Real.log K :=
    Real.log_pos (by exact_mod_cast Nat.lt_of_lt_of_le (by decide : 1 < 2) hK2)
  rw [rwHittingThreshold_def, mul_sub, mul_one, Real.rpow_sub hlog_pos, Real.rpow_one,
    mul_div_cancel₀ _ hlog_pos.ne']

private theorem measurable_quenched_prob {κ : Kernel ℝ (ℕ × ℕ)} [IsMarkovKernel κ]
    {S : Set ((ℕ → ℝ) × (ℕ → ℕ → ℕ × ℕ))} (hS : MeasurableSet S) :
    Measurable (fun e : ℕ → ℝ ↦ (offspringProductMeasure κ e).real {o | (e, o) ∈ S}) := by
  simp_rw [measureReal_def, ← offspringProductKernel_apply]
  exact (Kernel.measurable_kernel_prodMk_left (κ := offspringProductKernel κ) hS).ennreal_toReal

private theorem tendsto_log_sq_mul_measureReal_gt_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → ℝ} {β c : ℝ} (hβ : 1 < β) (hc : 0 < c)
    (hZ_meas : AEMeasurable Z P) (hZ_int : Integrable (fun ω ↦ |Z ω| ^ (1 + β)) P) :
    Tendsto (fun N : ℕ ↦ (Real.log N) ^ 2 *
        P.real {ω | c * (Real.log N) ^ (2 / (1 + β)) < Z ω})
      atTop (𝓝 0) := by
  have h1β_pos : 0 < 1 + β := by linarith
  have hu_top : Tendsto (fun N : ℕ ↦ c * (Real.log N) ^ (2 / (1 + β))) atTop atTop :=
    ((tendsto_rpow_atTop (div_pos two_pos h1β_pos)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).const_mul_atTop hc
  have htail := (tendsto_rpow_mul_measureReal_gt_zero h1β_pos hZ_meas hZ_int).comp hu_top
  have hmul : Tendsto (fun N : ℕ ↦ (c ^ (1 + β))⁻¹ *
      ((c * (Real.log N) ^ (2 / (1 + β))) ^ (1 + β) *
        P.real {ω | c * (Real.log N) ^ (2 / (1 + β)) < Z ω})) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using htail.const_mul (c ^ (1 + β))⁻¹
  refine hmul.congr' ?_
  filter_upwards [Filter.Ici_mem_atTop 2] with N hN2
  have hlog_pos : 0 < Real.log N :=
    Real.log_pos (by exact_mod_cast Nat.lt_of_lt_of_le (by decide : 1 < 2) hN2)
  have hc_pow_ne : c ^ (1 + β) ≠ 0 := (Real.rpow_pos_of_pos hc _).ne'
  rw [Real.mul_rpow hc.le (Real.rpow_nonneg hlog_pos.le _), ← Real.rpow_mul hlog_pos.le,
    div_mul_cancel₀ 2 h1β_pos.ne', Real.rpow_two]
  field_simp [hc_pow_ne]

private def hittingToNatEnv (g : ℝ → ℝ → ℝ → ℝ) (κ : Kernel ℝ (ℕ × ℕ)) (β : ℝ) (N : ℕ)
    (e : ℕ → ℝ) : ℕ :=
  (rwHittingTimeEnv β N (fun n ↦ xiFn g κ (e n))).toNat

private theorem hittingToNatEnv_comp_envSeq {Ω : Type*} (g : ℝ → ℝ → ℝ → ℝ)
    (κ : Kernel ℝ (ℕ × ℕ)) (η : ℕ → Ω → ℝ) (β : ℝ) (N : ℕ) (ω : Ω) :
    hittingToNatEnv g κ β N (envSeq η ω) = (rwHittingTime (xi g κ η) β N ω).toNat := by
  rw [hittingToNatEnv, rwHittingTime_eq_comap_env]
  simp only [envSeq_apply, xi_apply]

private theorem measurable_hittingToNatEnv {L : ℕ → ℕ → ℝ → ℕ}
    (hL_meas : ∀ x y : ℕ, Measurable (fun z ↦ L x y z)) {g : ℝ → ℝ → ℝ → ℝ}
    {lam rho : ℝ → ℝ} {α : ℝ} (hg : HasLipApproxMating L g lam rho α)
    (κ : Kernel ℝ (ℕ × ℕ)) (β : ℝ) (N : ℕ) : Measurable (hittingToNatEnv g κ β N) := by
  have heq : hittingToNatEnv g κ β N =
      fun e ↦ (rwHittingTime (fun n (s : ℕ → ℝ) ↦ xiFn g κ (s n)) β N e).toNat :=
    funext fun e ↦ by
      rw [hittingToNatEnv, ← rwHittingTime_eq_comap_env (fun n (s : ℕ → ℝ) ↦ xiFn g κ (s n))]
  rw [heq]
  exact rwHittingTime_toNat_measurable
    (fun n ↦ (hg.measurable_xiFn hL_meas κ).comp (measurable_pi_apply n)) β N

private theorem measurableSet_stopped_prod {L : ℕ → ℕ → ℝ → ℕ}
    (hL_meas : ∀ x y : ℕ, Measurable (fun z ↦ L x y z)) {g : ℝ → ℝ → ℝ → ℝ}
    {lam rho : ℝ → ℝ} {α : ℝ} (hg : HasLipApproxMating L g lam rho α)
    (κ : Kernel ℝ (ℕ × ℕ)) (β : ℝ) (N : ℕ)
    {S : ℕ → Set ((ℕ → ℝ) × (ℕ → ℕ → ℕ × ℕ))} (hS : ∀ t : ℕ, MeasurableSet (S t)) :
    MeasurableSet {p : (ℕ → ℝ) × (ℕ → ℕ → ℕ × ℕ) | p ∈ S (hittingToNatEnv g κ β N p.1)} := by
  rw [show {p : (ℕ → ℝ) × (ℕ → ℕ → ℕ × ℕ) | p ∈ S (hittingToNatEnv g κ β N p.1)} =
      ⋃ t : ℕ, {p | hittingToNatEnv g κ β N p.1 = t} ∩ S t by
    ext p; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    exact ⟨fun hp ↦ ⟨_, rfl, hp⟩, fun ⟨t, ht, hp⟩ ↦ ht.symm ▸ hp⟩]
  exact MeasurableSet.iUnion fun t ↦
    (((measurable_hittingToNatEnv hL_meas hg κ β N).comp measurable_fst)
      (MeasurableSet.singleton t)).inter (hS t)

private def quenchedResidualTailSet (L : ℕ → ℕ → ℝ → ℕ) (g : ℝ → ℝ → ℝ → ℝ)
    (κ : Kernel ℝ (ℕ × ℕ)) (β : ℝ) (N : ℕ) : Set ((ℕ → ℝ) × (ℕ → ℕ → ℕ × ℕ)) :=
  {p | (N : ℝ) * Real.exp (rwWalkEnv g κ p.1 (hittingToNatEnv g κ β N p.1)) ≤
    |(bbpreEnv L p.1 N (hittingToNatEnv g κ β N p.1) p.2 : ℝ) -
      (N : ℝ) * Real.exp (rwWalkEnv g κ p.1 (hittingToNatEnv g κ β N p.1))|}

private theorem measurableSet_quenchedResidualTailSet {L : ℕ → ℕ → ℝ → ℕ}
    (hL_meas : ∀ x y : ℕ, Measurable (fun z ↦ L x y z)) {g : ℝ → ℝ → ℝ → ℝ}
    {lam rho : ℝ → ℝ} {α β : ℝ} {κ : Kernel ℝ (ℕ × ℕ)}
    (hg : HasLipApproxMating L g lam rho α) (N : ℕ) :
    MeasurableSet (quenchedResidualTailSet L g κ β N) := by
  refine measurableSet_stopped_prod hL_meas hg κ β N
    (S := fun t ↦ {p | (N : ℝ) * Real.exp (rwWalkEnv g κ p.1 t) ≤
      |(bbpreEnv L p.1 N t p.2 : ℝ) - (N : ℝ) * Real.exp (rwWalkEnv g κ p.1 t)|}) fun t ↦ ?_
  have hw : Measurable (fun p : (ℕ → ℝ) × (ℕ → ℕ → ℕ × ℕ) ↦
      (N : ℝ) * Real.exp (rwWalkEnv g κ p.1 t)) :=
    measurable_const.mul (Real.measurable_exp.comp
      ((hg.measurable_rwWalkEnv hL_meas κ t).comp measurable_fst))
  exact measurableSet_le hw (continuous_abs.measurable.comp
    ((measurable_from_top.comp (bbpreEnv_uncurry_measurable hL_meas N t)).sub hw))

private def quenchedShiftedPosLeSet (L : ℕ → ℕ → ℝ → ℕ) (g : ℝ → ℝ → ℝ → ℝ)
    (κ : Kernel ℝ (ℕ × ℕ)) (β : ℝ) (N k : ℕ) : Set ((ℕ → ℝ) × (ℕ → ℕ → ℕ × ℕ)) :=
  {p | 0 < bbpreEnv L p.1 N (hittingToNatEnv g κ β N p.1 + k) p.2 ∧
    bbpreEnv L p.1 N (hittingToNatEnv g κ β N p.1) p.2 ≤
      ⌊(2 : ℝ) * (N : ℝ) * Real.exp (rwWalkEnv g κ p.1 (hittingToNatEnv g κ β N p.1))⌋₊}

private theorem measurableSet_quenchedShiftedPosLeSet {L : ℕ → ℕ → ℝ → ℕ}
    (hL_meas : ∀ x y : ℕ, Measurable (fun z ↦ L x y z)) {g : ℝ → ℝ → ℝ → ℝ}
    {lam rho : ℝ → ℝ} {α β : ℝ} {κ : Kernel ℝ (ℕ × ℕ)}
    (hg : HasLipApproxMating L g lam rho α) (N k : ℕ) :
    MeasurableSet (quenchedShiftedPosLeSet L g κ β N k) := by
  refine measurableSet_stopped_prod hL_meas hg κ β N
    (S := fun t ↦ {p | 0 < bbpreEnv L p.1 N (t + k) p.2 ∧
      bbpreEnv L p.1 N t p.2 ≤ ⌊(2 : ℝ) * (N : ℝ) * Real.exp (rwWalkEnv g κ p.1 t)⌋₊}) fun t ↦ ?_
  have hw : Measurable (fun p : (ℕ → ℝ) × (ℕ → ℕ → ℕ × ℕ) ↦
      (2 : ℝ) * (N : ℝ) * Real.exp (rwWalkEnv g κ p.1 t)) :=
    measurable_const.mul (Real.measurable_exp.comp
      ((hg.measurable_rwWalkEnv hL_meas κ t).comp measurable_fst))
  exact (measurableSet_lt measurable_const (bbpreEnv_uncurry_measurable hL_meas N (t + k))).inter
    (measurableSet_le (bbpreEnv_uncurry_measurable hL_meas N t) hw.nat_floor)

private theorem quenchedResidual_prob_le_of_bounds {L : ℕ → ℕ → ℝ → ℕ}
    (hL : IsSuperadditiveMating L) {g : ℝ → ℝ → ℝ → ℝ} {lam rho : ℝ → ℝ}
    {κ : Kernel ℝ (ℕ × ℕ)} [IsMarkovKernel κ] {α' β : ℝ}
    (hg' : HasLipApproxMating L g lam rho α') (hα'_half : 1 / 2 ≤ α')
    (h1_lt_inv : 1 < α'⁻¹) (hβ : 1 < β) {N t : ℕ} (hN3 : 3 ≤ N) (ht1 : 1 ≤ t) (e : ℕ → ℝ)
    (hg_pos : ∀ i < t, 0 < g (condMeanFst κ (e i)) (condMeanSnd κ (e i)) (e i))
    (he_beta : ∀ i < t, Integrable (fun p : ℕ × ℕ ↦ (p.1 : ℝ) ^ β) (κ (e i)) ∧
      Integrable (fun p : ℕ × ℕ ↦ (p.2 : ℝ) ^ β) (κ (e i)))
    (he_inv : ∀ i < t, Integrable (fun p : ℕ × ℕ ↦ (p.1 : ℝ) ^ α'⁻¹) (κ (e i)) ∧
      Integrable (fun p : ℕ × ℕ ↦ (p.2 : ℝ) ^ α'⁻¹) (κ (e i)))
    (hwalk_min : ∀ i < t, rwWalkEnv g κ e t ≤ rwWalkEnv g κ e (i + 1))
    (hlow : (Real.log N) ^ (2 / (1 + β)) - Real.log N + xiFn g κ (e (t - 1)) < rwWalkEnv g κ e t)
    (hmax_le : ∀ i < t, 2 * zetaFn lam rho κ α' (e i) - xiFn g κ (e i) ≤
      ((α'⁻¹ - 1) / 3) * (Real.log N) ^ (2 / (1 + β)))
    (hxi_le : -xiFn g κ (e (t - 1)) ≤ (1 / 3 : ℝ) * (Real.log N) ^ (2 / (1 + β))) :
    (offspringProductMeasure κ e).real
        {o | (N : ℝ) * Real.exp (rwWalkEnv g κ e t) ≤
          |(bbpreEnv L e N t o : ℝ) - (N : ℝ) * Real.exp (rwWalkEnv g κ e t)|} ≤
      stepBoundConst α' * (t : ℝ) ^ α'⁻¹ *
        Real.exp (-((α'⁻¹ - 1) / 3) * (Real.log N) ^ (2 / (1 + β))) := by
  let δ := α'⁻¹ - 1
  have hδ_pos : 0 < δ := sub_pos.mpr h1_lt_inv
  let u := (Real.log N) ^ (2 / (1 + β))
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  let M_exp := (N : ℝ) * Real.exp (rwWalkEnv g κ e t)
  have hM_pos : 0 < M_exp := mul_pos hN_pos (Real.exp_pos _)
  have hsub_rpow : {o : ℕ → ℕ → ℕ × ℕ | M_exp ≤ |(bbpreEnv L e N t o : ℝ) - M_exp|} ⊆
      {o | M_exp ^ α'⁻¹ ≤ |(bbpreEnv L e N t o : ℝ) - M_exp| ^ α'⁻¹} :=
    fun _ ho ↦ Real.rpow_le_rpow hM_pos.le ho (by positivity)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := offspringProductMeasure κ e)
    (f := fun o ↦ |(bbpreEnv L e N t o : ℝ) - M_exp| ^ α'⁻¹)
    (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    (integrable_bbpreEnv_sub_mul_exp_rpow hL hg' hα'_half hβ e N t hg_pos he_beta he_inv)
    (M_exp ^ α'⁻¹)
  have hlem6 : ∫ o, |(bbpreEnv L e N t o : ℝ) - M_exp| ^ α'⁻¹ ∂(offspringProductMeasure κ e) ≤
      stepBoundConst α' * (t : ℝ) ^ δ * M_exp *
        ∑ i ∈ Finset.range t, Real.exp (2 * zetaFn lam rho κ α' (e i) - xiFn g κ (e i) +
          δ * (rwWalkEnv g κ e t - rwWalkEnv g κ e (i + 1))) :=
    (integral_bbpreEnv_sub_mul_exp_rpow_le hL hg' hα'_half hβ e N t hg_pos he_beta he_inv).trans_eq
      (by dsimp only [δ, M_exp]; ring)
  have hsum_le : ∑ i ∈ Finset.range t, Real.exp (2 * zetaFn lam rho κ α' (e i) - xiFn g κ (e i) +
        δ * (rwWalkEnv g κ e t - rwWalkEnv g κ e (i + 1))) ≤
      (t : ℝ) * Real.exp ((δ / 3) * u) := by
    refine (Finset.sum_le_sum fun i hi ↦ Real.exp_le_exp.mpr ?_).trans_eq
      (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
    have hi_lt := Finset.mem_range.mp hi
    linarith [hmax_le i hi_lt,
      mul_nonpos_of_nonneg_of_nonpos hδ_pos.le (sub_nonpos.mpr (hwalk_min i hi_lt))]
  have hexp_eq : α'⁻¹ = 1 + δ := by dsimp [δ]; ring
  have h1δ_ne : 1 + δ ≠ 0 := by positivity
  have hM_rpow : M_exp ^ α'⁻¹ = M_exp * M_exp ^ δ := by
    rw [hexp_eq, Real.rpow_one_add' hM_pos.le h1δ_ne]
  have ht_pos : 0 < (t : ℝ) := by exact_mod_cast ht1
  have ht_rpow : (t : ℝ) ^ δ * (t : ℝ) = (t : ℝ) ^ α'⁻¹ := by
    rw [mul_comm, hexp_eq, Real.rpow_one_add' ht_pos.le h1δ_ne]
  have hpref_nn : 0 ≤ stepBoundConst α' * (t : ℝ) ^ δ * M_exp :=
    mul_nonneg (mul_nonneg (stepBoundConst_pos α').le (Real.rpow_nonneg ht_pos.le _)) hM_pos.le
  have hQ_mul : M_exp * (M_exp ^ δ * (offspringProductMeasure κ e).real
        {o | M_exp ≤ |(bbpreEnv L e N t o : ℝ) - M_exp|}) ≤
      M_exp * (stepBoundConst α' * (t : ℝ) ^ α'⁻¹ * Real.exp ((δ / 3) * u)) := by
    calc
      M_exp * (M_exp ^ δ * (offspringProductMeasure κ e).real
          {o | M_exp ≤ |(bbpreEnv L e N t o : ℝ) - M_exp|})
        = M_exp ^ α'⁻¹ * (offspringProductMeasure κ e).real
            {o | M_exp ≤ |(bbpreEnv L e N t o : ℝ) - M_exp|} := by rw [hM_rpow]; ring
      _ ≤ M_exp ^ α'⁻¹ * (offspringProductMeasure κ e).real
            {o | M_exp ^ α'⁻¹ ≤ |(bbpreEnv L e N t o : ℝ) - M_exp| ^ α'⁻¹} :=
          mul_le_mul_of_nonneg_left (measureReal_mono hsub_rpow) (by positivity)
      _ ≤ stepBoundConst α' * (t : ℝ) ^ δ * M_exp * ((t : ℝ) * Real.exp ((δ / 3) * u)) :=
          hmarkov.trans (hlem6.trans (mul_le_mul_of_nonneg_left hsum_le hpref_nn))
      _ = M_exp * (stepBoundConst α' * (t : ℝ) ^ α'⁻¹ * Real.exp ((δ / 3) * u)) := by
          rw [← ht_rpow]; ring
  have hdiv : (offspringProductMeasure κ e).real {o | M_exp ≤ |(bbpreEnv L e N t o : ℝ) - M_exp|} ≤
      stepBoundConst α' * (t : ℝ) ^ α'⁻¹ * (Real.exp ((δ / 3) * u) / M_exp ^ δ) :=
    ((le_div_iff₀' (Real.rpow_pos_of_pos hM_pos δ)).mpr
      (le_of_mul_le_mul_left hQ_mul hM_pos)).trans_eq (mul_div_assoc _ _ _)
  have hexp_div : Real.exp ((δ / 3) * u) / M_exp ^ δ ≤ Real.exp (-(δ / 3) * u) := by
    have hM_δ : M_exp ^ δ = Real.exp (δ * (Real.log N + rwWalkEnv g κ e t)) := by
      rw [← show Real.exp (Real.log N + rwWalkEnv g κ e t) = M_exp by
        rw [Real.exp_add, Real.exp_log hN_pos], ← Real.exp_mul, mul_comm]
    rw [hM_δ, ← Real.exp_sub]
    exact Real.exp_le_exp.mpr (by
      linarith [mul_lt_mul_of_pos_left (by linarith : u + xiFn g κ (e (t - 1)) <
        Real.log N + rwWalkEnv g κ e t) hδ_pos, mul_le_mul_of_nonneg_left hxi_le hδ_pos.le])
  exact hdiv.trans (mul_le_mul_of_nonneg_left hexp_div
    (mul_nonneg (stepBoundConst_pos α').le (Real.rpow_nonneg ht_pos.le _)))

/-! ### Almost-Sure Extinction, Lemma 7, Lemmas 8–9, and Theorem 1 -/

section BBPREAsymptotics

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {η : ℕ → Ω → ℝ} {F M : ℕ → ℕ → Ω → ℕ} {κ : Kernel ℝ (ℕ × ℕ)} [IsMarkovKernel κ]
  {L : ℕ → ℕ → ℝ → ℕ} {g : ℝ → ℝ → ℝ → ℝ} {lam rho : ℝ → ℝ} {α β : ℝ}

private theorem xi_measurable_of_bbpre (hP : IsBBPRE P η F M κ)
    (hL_meas : ∀ x y : ℕ, Measurable (fun z ↦ L x y z)) (hg : HasLipApproxMating L g lam rho α) :
    ∀ n : ℕ, Measurable (xi g κ η n) := by
  rw [xi_def]; exact fun n ↦ (hg.measurable_xiFn hL_meas κ).comp (hP.measurable_eta n)

private theorem memLp_two_xi_zero (hP : IsBBPRE P η F M κ)
    (hL_meas : ∀ x y : ℕ, Measurable (fun z ↦ L x y z)) (hg : HasLipApproxMating L g lam rho α)
    (hC5 : HasFiniteOffspringMoments P η κ β) (hEnv : HasFiniteEnvMoments P η lam rho g κ α β) :
    MemLp (xi g κ η 0) 2 P := by
  refine memLp_two_of_integrable_abs_rpow_one_add hC5.one_lt_beta.le
    (xi_measurable_of_bbpre hP hL_meas hg 0).aemeasurable ?_
  simpa only [xi_apply] using hEnv.integrable_xi_rpow

private theorem ae_bbpre_rwHittingTime_lt_top (hP : IsBBPRE P η F M κ)
    (hL_meas : ∀ x y : ℕ, Measurable (fun z ↦ L x y z)) (hg : HasLipApproxMating L g lam rho α)
    (hC5 : HasFiniteOffspringMoments P η κ β) (hEnv : HasFiniteEnvMoments P η lam rho g κ α β)
    (hCrit : IsCriticalNonDegenerate P η g κ) (N : ℕ) :
    ∀ᵐ ω ∂P, rwHittingTime (xi g κ η) β N ω < ⊤ :=
  ae_rwHittingTime_lt_top (hP.iIndepFun_xi hL_meas hg) (xi_measurable_of_bbpre hP hL_meas hg)
    (hP.identDistrib_xi hL_meas hg) (memLp_two_xi_zero hP hL_meas hg hC5 hEnv)
    (integral_xi_zero_eq_zero hCrit) (variance_xi_zero_pos hCrit) β N

/-- Almost-sure extinction of a critical BBPRE under Conditions C1–C7: for every initial number of
couples `N : ℕ`, `extinctionTime L F M η N ω < ⊤` holds `P`-almost everywhere. -/
theorem ae_extinctionTime_lt_top (hP : IsBBPRE P η F M κ) (hL : IsSuperadditiveMating L)
    (hL_meas : ∀ x y : ℕ, Measurable (fun z ↦ L x y z)) (hg : HasLipApproxMating L g lam rho α)
    (hC5 : HasFiniteOffspringMoments P η κ β) (hEnv : HasFiniteEnvMoments P η lam rho g κ α β)
    (hCrit : IsCriticalNonDegenerate P η g κ) (N : ℕ) :
    ∀ᵐ ω ∂P, extinctionTime L F M η N ω < ⊤ := by
  let S : Set ((ℕ → ℝ) × (ℕ → ℕ → ℕ × ℕ)) := ⋂ k : ℕ, {p | bbpreEnv L p.1 N (k + 1) p.2 = 0}ᶜ
  have hS : MeasurableSet S := MeasurableSet.iInter fun k ↦
    ((bbpreEnv_uncurry_measurable hL_meas N (k + 1)) (MeasurableSet.singleton 0)).compl
  let A : Set Ω := {ω | extinctionTime L F M η N ω = ⊤}
  have hA_eq : A = (fun ω ↦ (envSeq η ω, offspringArray F M ω)) ⁻¹' S := by
    ext ω
    simp only [A, S, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_iInter, Set.mem_compl_iff,
      extinctionTime_eq_top_iff, bbpre_eq_bbpreEnv]
    exact ⟨fun h k ↦ h (k + 1) (Nat.succ_pos k),
      fun h n hn1 ↦ Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) |>.elim fun k hk ↦ hk ▸ h k⟩
  let q : Ω → ℝ := fun ω ↦
    (offspringProductMeasure κ (envSeq η ω)).real {o | (envSeq η ω, o) ∈ S}
  have hq_meas : Measurable q := (measurable_quenched_prob hS).comp hP.measurable_envSeq
  have hq_int : Integrable q P :=
    (integrable_const (1 : ℝ)).mono' hq_meas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg measureReal_nonneg]
      simpa only [probReal_univ] using
        measureReal_mono (μ := offspringProductMeasure κ (envSeq η ω)) (Set.subset_univ _))
  have hPA_le : ∀ K : ℕ, P.real A ≤ (N : ℝ) * Real.exp (rwHittingThreshold β K) := fun K ↦ by
    have hae_bound : q ≤ᵐ[P] fun _ ↦ (N : ℝ) * Real.exp (rwHittingThreshold β K) := by
      filter_upwards [ae_bbpre_rwHittingTime_lt_top hP hL_meas hg hC5 hEnv hCrit K,
        hP.ae_forall_eta hC5.ae_integrable_rpow] with ω hθ_lt hmom
      let e := envSeq η ω
      let t := (rwHittingTime (xi g κ η) β K ω).toNat
      obtain ⟨ht1, hwalk_le, _⟩ :=
        rwHittingTime_eq_natCast_spec (ENat.natCast_toNat hθ_lt.ne).symm
      have hsub : {o : ℕ → ℕ → ℕ × ℕ | (e, o) ∈ S} ⊆
          {o | (1 : ℝ) ≤ (bbpreEnv L e N t o : ℝ)} := fun o ho ↦ by
        simp only [S, Set.mem_iInter, Set.mem_compl_iff, Set.mem_ofPred_eq] at ho ⊢
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
        rw [hk]; exact_mod_cast Nat.pos_of_ne_zero (ho k)
      have he_mom : ∀ i < t,
          Integrable (fun p : ℕ × ℕ ↦ (p.1 : ℝ) ^ β) (κ (e i)) ∧
            Integrable (fun p : ℕ × ℕ ↦ (p.2 : ℝ) ^ β) (κ (e i)) :=
        fun i _ ↦ by simpa only [e, envSeq_apply] using hmom i
      have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := offspringProductMeasure κ e)
        (f := fun o ↦ (bbpreEnv L e N t o : ℝ)) (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)
        (integrable_bbpreEnv hL hg hC5.one_lt_beta e N t he_mom) 1
      rw [one_mul] at hmarkov
      calc
        q ω ≤ (offspringProductMeasure κ e).real {o | (1 : ℝ) ≤ (bbpreEnv L e N t o : ℝ)} :=
          measureReal_mono hsub
        _ ≤ ∫ o, (bbpreEnv L e N t o : ℝ) ∂(offspringProductMeasure κ e) := hmarkov
        _ ≤ (N : ℝ) * Real.exp (rwWalkEnv g κ e t) :=
          integral_bbpreEnv_le hL hg hC5.one_lt_beta e N t he_mom
        _ ≤ (N : ℝ) * Real.exp (rwHittingThreshold β K) := by
          rw [← rwWalk_eq_rwWalkEnv g κ η t ω]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hwalk_le) (Nat.cast_nonneg N)
    rw [hA_eq, hP.measureReal_eq_integral_offspringProduct hS]
    exact (integral_mono_ae hq_int (integrable_const _) hae_bound).trans_eq
      (by rw [integral_const, probReal_univ, smul_eq_mul, one_mul])
  have htend : Tendsto (fun K : ℕ ↦ (N : ℝ) * Real.exp (rwHittingThreshold β K)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      (Real.tendsto_exp_atBot.comp (tendsto_rwHittingThreshold_atBot hC5.one_lt_beta)).const_mul
        (N : ℝ)
  have hPA0 : P.real A = 0 :=
    le_antisymm (ge_of_tendsto htend (Eventually.of_forall hPA_le)) measureReal_nonneg
  rw [ae_iff, show {ω | ¬ extinctionTime L F M η N ω < ⊤} = A by
    ext ω; simp only [Set.mem_ofPred_eq, not_lt, top_le_iff, A]]
  exact (measureReal_eq_zero_iff (measure_ne_top P A)).mp hPA0

/-! ### BBPRE Specialization of Lemma 7 (`lemma:rw-descent-asymptotics`) -/

/-- BBPRE specialization of Lemma 7 (`lemma:rw-descent-asymptotics`) in `ENat` floor form:
`P.real {ω | rwHittingTime (xi g κ η) β N ω ≤ ⌊x * (Real.log N) ^ 2⌋₊} →
  cdf (levyMeasure 0 (Var[fun ω ↦ xiFn g κ (η 0 ω); P])⁻¹) x` as `N → ∞`. -/
theorem tendsto_bbpre_rwHittingTime_le_natCast_floor_cdf_levy (hP : IsBBPRE P η F M κ)
    (hL_meas : ∀ x y : ℕ, Measurable (fun z ↦ L x y z)) (hg : HasLipApproxMating L g lam rho α)
    (hC5 : HasFiniteOffspringMoments P η κ β) (hEnv : HasFiniteEnvMoments P η lam rho g κ α β)
    (hCrit : IsCriticalNonDegenerate P η g κ) (x : ℝ) :
    Tendsto (fun N : ℕ ↦
        P.real {ω | rwHittingTime (xi g κ η) β N ω ≤ (⌊x * (Real.log N) ^ 2⌋₊ : ℕ∞)})
      atTop (𝓝 (cdf (TauCeti.Probability.levyMeasure 0
        (Var[fun ω ↦ xiFn g κ (η 0 ω); P])⁻¹) x)) := by
  rw [← xi_zero_eq_xiFn g κ η]
  exact tendsto_measureReal_rwHittingTime_le_natCast_floor_cdf_levy (hP.iIndepFun_xi hL_meas hg)
    (xi_measurable_of_bbpre hP hL_meas hg) (hP.identDistrib_xi hL_meas hg)
    (memLp_two_xi_zero hP hL_meas hg hC5 hEnv) (integral_xi_zero_eq_zero hCrit)
    (variance_xi_zero_pos hCrit) hC5.one_lt_beta x

/-- BBPRE specialization of Lemma 7 (`lemma:rw-descent-asymptotics`) in pointwise CDF form:
`P.real {ω | ((rwHittingTime (xi g κ η) β N ω).toNat : ℝ) ≤ x * (Real.log N) ^ 2} →
  cdf (levyMeasure 0 (Var[fun ω ↦ xiFn g κ (η 0 ω); P])⁻¹) x` as `N → ∞`. -/
theorem tendsto_bbpre_rwHittingTime_le_cdf_levy (hP : IsBBPRE P η F M κ)
    (hL_meas : ∀ x y : ℕ, Measurable (fun z ↦ L x y z)) (hg : HasLipApproxMating L g lam rho α)
    (hC5 : HasFiniteOffspringMoments P η κ β) (hEnv : HasFiniteEnvMoments P η lam rho g κ α β)
    (hCrit : IsCriticalNonDegenerate P η g κ) (x : ℝ) :
    Tendsto (fun N : ℕ ↦
        P.real {ω | ((rwHittingTime (xi g κ η) β N ω).toNat : ℝ) ≤ x * (Real.log N) ^ 2})
      atTop (𝓝 (cdf (TauCeti.Probability.levyMeasure 0
        (Var[fun ω ↦ xiFn g κ (η 0 ω); P])⁻¹) x)) := by
  rw [← xi_zero_eq_xiFn g κ η]
  exact tendsto_measureReal_rwHittingTime_le_cdf_levy (hP.iIndepFun_xi hL_meas hg)
    (xi_measurable_of_bbpre hP hL_meas hg) (hP.identDistrib_xi hL_meas hg)
    (memLp_two_xi_zero hP hL_meas hg hC5 hEnv) (integral_xi_zero_eq_zero hCrit)
    (variance_xi_zero_pos hCrit) hC5.one_lt_beta x

/-- Lemma 7 (`lemma:rw-descent-asymptotics`) for the associated log-mean walk of a critical BBPRE:
`rwScaledHittingTime (xi g κ η) β N` converges in distribution (`ProbabilityMeasure ℝ`) to
`TauCeti.Probability.levyMeasure 0 (Var[fun ω ↦ xiFn g κ (η 0 ω); P])⁻¹`. -/
theorem tendsto_bbpre_rwScaledHittingTime_levyMeasure (hP : IsBBPRE P η F M κ)
    (hL_meas : ∀ x y : ℕ, Measurable (fun z ↦ L x y z)) (hg : HasLipApproxMating L g lam rho α)
    (hC5 : HasFiniteOffspringMoments P η κ β) (hEnv : HasFiniteEnvMoments P η lam rho g κ α β)
    (hCrit : IsCriticalNonDegenerate P η g κ) :
    Tendsto (β := ProbabilityMeasure ℝ)
      (fun N : ℕ ↦ ⟨P.map (rwScaledHittingTime (xi g κ η) β N), inferInstance⟩)
      atTop
      (𝓝 ⟨TauCeti.Probability.levyMeasure 0 (Var[fun ω ↦ xiFn g κ (η 0 ω); P])⁻¹,
        TauCeti.Probability.isProbabilityMeasure_levyMeasure
          (inv_pos.mpr hCrit.variance_xi_pos) 0⟩) := by
  have h := tendsto_rwScaledHittingTime_levyMeasure (hP.iIndepFun_xi hL_meas hg)
    (xi_measurable_of_bbpre hP hL_meas hg) (hP.identDistrib_xi hL_meas hg)
    (memLp_two_xi_zero hP hL_meas hg hC5 hEnv) (integral_xi_zero_eq_zero hCrit)
    (variance_xi_zero_pos hCrit) hC5.one_lt_beta
  have heq : (⟨TauCeti.Probability.levyMeasure 0 (Var[xi g κ η 0; P])⁻¹,
      TauCeti.Probability.isProbabilityMeasure_levyMeasure
        (inv_pos.mpr (variance_xi_zero_pos hCrit)) 0⟩ : ProbabilityMeasure ℝ) =
      ⟨TauCeti.Probability.levyMeasure 0 (Var[fun ω ↦ xiFn g κ (η 0 ω); P])⁻¹,
        TauCeti.Probability.isProbabilityMeasure_levyMeasure
          (inv_pos.mpr hCrit.variance_xi_pos) 0⟩ :=
    Subtype.ext (by dsimp; rw [xi_zero_eq_xiFn])
  rwa [heq] at h

/-! ### Quenched Deviation Tail Convergence and Lemma 9 (`lemma:existance`) -/

private theorem tendsto_measureReal_exists_lt_hittingTime_gt_zero {xiSeq Z : ℕ → Ω → ℝ}
    (hxi_indep : iIndepFun xiSeq P) (hxi_meas : ∀ n : ℕ, Measurable (xiSeq n))
    (hxi_ident : ∀ n : ℕ, IdentDistrib (xiSeq n) (xiSeq 0) P P)
    (hxi_L2 : MemLp (xiSeq 0) 2 P) (hxi_mean : ∫ ω, xiSeq 0 ω ∂P = 0)
    (hxi_var : 0 < Var[xiSeq 0; P]) (hZ_meas : ∀ n : ℕ, Measurable (Z n))
    (hZ_ident : ∀ n : ℕ, IdentDistrib (Z n) (Z 0) P P) {c : ℝ} (hβ : 1 < β) (hc : 0 < c)
    (hZ_int : Integrable (fun ω ↦ |Z 0 ω| ^ (1 + β)) P) :
    Tendsto (fun N : ℕ ↦ P.real {ω | ∃ i < (rwHittingTime xiSeq β N ω).toNat,
        c * (Real.log N) ^ (2 / (1 + β)) < Z i ω})
      atTop (𝓝 0) := by
  let ν := TauCeti.Probability.levyMeasure 0 (Var[xiSeq 0; P])⁻¹
  refine tendsto_order.2 ⟨fun a ha ↦ Eventually.of_forall fun _ ↦ ha.trans_le measureReal_nonneg,
    fun ε hε ↦ ?_⟩
  have hcdf_top : Tendsto (fun x : ℝ ↦ 1 - cdf ν x) atTop (𝓝 0) := by
    simpa only [sub_self] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_cdf_levyMeasure_atTop (inv_pos.mpr hxi_var))
  obtain ⟨x, hx_pos, hx_tail⟩ : ∃ x : ℝ, 0 < x ∧ 1 - cdf ν x < ε / 2 := by
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp ((tendsto_order.1 hcdf_top).2 (ε / 2) (half_pos hε))
    exact ⟨max M₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1),
      hM₀ (max M₀ 1) (le_max_left _ _)⟩
  have hterm1 : Tendsto (fun N : ℕ ↦ x * ((Real.log N) ^ 2 *
      P.real {ω | c * (Real.log N) ^ (2 / (1 + β)) < Z 0 ω})) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_log_sq_mul_measureReal_gt_zero hβ hc (hZ_meas 0).aemeasurable hZ_int).const_mul x
  have hterm2 : Tendsto (fun N : ℕ ↦ 1 - P.real
      {ω | ((rwHittingTime xiSeq β N ω).toNat : ℝ) ≤ x * (Real.log N) ^ 2})
      atTop (𝓝 (1 - cdf ν x)) :=
    tendsto_const_nhds.sub (tendsto_measureReal_rwHittingTime_le_cdf_levy
      hxi_indep hxi_meas hxi_ident hxi_L2 hxi_mean hxi_var hβ x)
  filter_upwards [(tendsto_order.1 hterm1).2 (ε / 2) (half_pos hε),
    (tendsto_order.1 hterm2).2 (ε / 2) hx_tail] with N h1 h2
  let k := ⌊x * (Real.log N) ^ 2⌋₊
  let u := c * (Real.log N) ^ (2 / (1 + β))
  let H : Set Ω := {ω | ((rwHittingTime xiSeq β N ω).toNat : ℝ) ≤ x * (Real.log N) ^ 2}
  have hH_meas : MeasurableSet H := measurableSet_le
    (measurable_from_top.comp (rwHittingTime_toNat_measurable hxi_meas β N)) measurable_const
  have hsub : {ω | ∃ i < (rwHittingTime xiSeq β N ω).toNat, u < Z i ω} ⊆
      (⋃ i ∈ Finset.range k, {ω | u < Z i ω}) ∪ Hᶜ := fun ω ⟨i, hi, hZi⟩ ↦ by
    by_cases hω : ω ∈ H
    · exact Or.inl <| Set.mem_biUnion (Finset.mem_range.mpr
        (hi.trans_le ((Nat.le_floor_iff (mul_nonneg hx_pos.le (sq_nonneg _))).mpr hω))) hZi
    · exact Or.inr hω
  have hident_prob : ∀ i : ℕ, P.real {ω | u < Z i ω} = P.real {ω | u < Z 0 ω} := fun i ↦ by
    change P.real (Z i ⁻¹' Set.Ioi u) = P.real (Z 0 ⁻¹' Set.Ioi u)
    rw [← map_measureReal_apply (hZ_meas i) measurableSet_Ioi,
      ← map_measureReal_apply (hZ_meas 0) measurableSet_Ioi, (hZ_ident i).map_eq]
  have hunion_bound : P.real (⋃ i ∈ Finset.range k, {ω | u < Z i ω}) ≤
      x * ((Real.log N) ^ 2 * P.real {ω | u < Z 0 ω}) := by
    calc
      P.real (⋃ i ∈ Finset.range k, {ω | u < Z i ω})
        ≤ ∑ i ∈ Finset.range k, P.real {ω | u < Z i ω} := measureReal_biUnion_finset_le _ _
      _ = (k : ℝ) * P.real {ω | u < Z 0 ω} := by
          simp_rw [hident_prob, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (x * (Real.log N) ^ 2) * P.real {ω | u < Z 0 ω} :=
          mul_le_mul_of_nonneg_right (Nat.floor_le (mul_nonneg hx_pos.le (sq_nonneg _)))
            measureReal_nonneg
      _ = x * ((Real.log N) ^ 2 * P.real {ω | u < Z 0 ω}) := by ring
  calc
    P.real {ω | ∃ i < (rwHittingTime xiSeq β N ω).toNat, u < Z i ω}
      ≤ P.real ((⋃ i ∈ Finset.range k, {ω | u < Z i ω}) ∪ Hᶜ) := measureReal_mono hsub
    _ ≤ P.real (⋃ i ∈ Finset.range k, {ω | u < Z i ω}) + P.real Hᶜ := measureReal_union_le _ _
    _ = P.real (⋃ i ∈ Finset.range k, {ω | u < Z i ω}) + (1 - P.real H) := by
        rw [probReal_compl_eq_one_sub hH_meas]
    _ < ε / 2 + ε / 2 := add_lt_add (hunion_bound.trans_lt h1) h2
    _ = ε := add_halves ε

/-- Running-maximum tail convergence up to the hitting time (`eq:extinction-max`, repaired with
`2 * zeta`): for every `δ' > 0`,
`P.real {ω | ∃ i < (rwHittingTime (xi g κ η) β N ω).toNat,
  δ' * (Real.log N) ^ (2 / (1 + β)) < 2 * zeta lam rho κ α η i ω - xi g κ η i ω} → 0`
as `N → ∞`. -/
theorem tendsto_measureReal_exists_lt_hittingTime_two_zeta_sub_xi_gt_zero
    (hP : IsBBPRE P η F M κ) (hL_meas : ∀ x y : ℕ, Measurable (fun z ↦ L x y z))
    (hg : HasLipApproxMating L g lam rho α) (hC5 : HasFiniteOffspringMoments P η κ β)
    (hEnv : HasFiniteEnvMoments P η lam rho g κ α β) (hCrit : IsCriticalNonDegenerate P η g κ)
    {δ' : ℝ} (hδ' : 0 < δ') :
    Tendsto (fun N : ℕ ↦ P.real {ω | ∃ i < (rwHittingTime (xi g κ η) β N ω).toNat,
        δ' * (Real.log N) ^ (2 / (1 + β)) < 2 * zeta lam rho κ α η i ω - xi g κ η i ω})
      atTop (𝓝 0) := by
  let f : ℝ → ℝ := fun z ↦ 2 * zetaFn lam rho κ α z - xiFn g κ z
  have hf_meas : Measurable f :=
    ((hg.measurable_zetaFn κ).const_mul 2).sub (hg.measurable_xiFn hL_meas κ)
  let Z : ℕ → Ω → ℝ := fun i ω ↦ f (η i ω)
  have hZ_meas : ∀ i : ℕ, Measurable (Z i) := fun i ↦ hf_meas.comp (hP.measurable_eta i)
  have hZ_ident : ∀ i : ℕ, IdentDistrib (Z i) (Z 0) P P := fun i ↦ hP.identDistrib_comp hf_meas i
  have h1β : 1 ≤ 1 + β := by linarith [hC5.one_lt_beta]
  have hZ_int : Integrable (fun ω ↦ |Z 0 ω| ^ (1 + β)) P := by
    have hdom : Integrable (fun ω ↦ (2 : ℝ) ^ β *
        ((2 : ℝ) ^ (1 + β) * |zetaFn lam rho κ α (η 0 ω)| ^ (1 + β) +
          |xiFn g κ (η 0 ω)| ^ (1 + β))) P :=
      ((hEnv.integrable_zeta_rpow.const_mul ((2 : ℝ) ^ (1 + β))).add
        hEnv.integrable_xi_rpow).const_mul ((2 : ℝ) ^ β)
    refine hdom.mono' ((continuous_abs.rpow_const fun _ ↦ Or.inr (by positivity)).measurable.comp
      (hZ_meas 0)).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    have htri : |Z 0 ω| ≤ 2 * |zetaFn lam rho κ α (η 0 ω)| + |xiFn g κ (η 0 ω)| :=
      (abs_sub _ _).trans (by rw [abs_mul, abs_of_nonneg zero_le_two])
    calc
      |Z 0 ω| ^ (1 + β)
        ≤ (2 * |zetaFn lam rho κ α (η 0 ω)| + |xiFn g κ (η 0 ω)|) ^ (1 + β) :=
          Real.rpow_le_rpow (abs_nonneg _) htri (by positivity)
      _ ≤ (2 : ℝ) ^ ((1 + β) - 1) *
            ((2 * |zetaFn lam rho κ α (η 0 ω)|) ^ (1 + β) + |xiFn g κ (η 0 ω)| ^ (1 + β)) :=
          sum_two_rpow_le h1β (by positivity) (abs_nonneg _)
      _ = (2 : ℝ) ^ β * ((2 : ℝ) ^ (1 + β) * |zetaFn lam rho κ α (η 0 ω)| ^ (1 + β) +
            |xiFn g κ (η 0 ω)| ^ (1 + β)) := by
          rw [add_sub_cancel_left, Real.mul_rpow zero_le_two (abs_nonneg _)]
  refine (tendsto_measureReal_exists_lt_hittingTime_gt_zero
    (hP.iIndepFun_xi hL_meas hg) (xi_measurable_of_bbpre hP hL_meas hg)
    (hP.identDistrib_xi hL_meas hg) (memLp_two_xi_zero hP hL_meas hg hC5 hEnv)
    (integral_xi_zero_eq_zero hCrit) (variance_xi_zero_pos hCrit) hZ_meas hZ_ident
    hC5.one_lt_beta hδ' hZ_int).congr fun N ↦ ?_
  congr 1; ext ω; simp only [Z, f, zeta_apply, xi_apply]

/-- Overshoot tail convergence at the hitting step (`eq:extinction-shift`, linear form):
for every `c > 0`,
`P.real {ω | c * (Real.log N) ^ (2 / (1 + β)) <
  -xi g κ η ((rwHittingTime (xi g κ η) β N ω).toNat - 1) ω} → 0` as `N → ∞`. -/
theorem tendsto_measureReal_hittingTime_neg_xi_gt_zero (hP : IsBBPRE P η F M κ)
    (hL_meas : ∀ x y : ℕ, Measurable (fun z ↦ L x y z)) (hg : HasLipApproxMating L g lam rho α)
    (hC5 : HasFiniteOffspringMoments P η κ β) (hEnv : HasFiniteEnvMoments P η lam rho g κ α β)
    (hCrit : IsCriticalNonDegenerate P η g κ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun N : ℕ ↦ P.real {ω | c * (Real.log N) ^ (2 / (1 + β)) <
        -xi g κ η ((rwHittingTime (xi g κ η) β N ω).toNat - 1) ω})
      atTop (𝓝 0) := by
  let f : ℝ → ℝ := fun z ↦ -xiFn g κ z
  have hf_meas : Measurable f := (hg.measurable_xiFn hL_meas κ).neg
  let Z : ℕ → Ω → ℝ := fun i ω ↦ f (η i ω)
  have hZ_meas : ∀ i : ℕ, Measurable (Z i) := fun i ↦ hf_meas.comp (hP.measurable_eta i)
  have hZ_ident : ∀ i : ℕ, IdentDistrib (Z i) (Z 0) P P := fun i ↦ hP.identDistrib_comp hf_meas i
  have hZ_int : Integrable (fun ω ↦ |Z 0 ω| ^ (1 + β)) P := by
    simpa only [Z, f, abs_neg] using hEnv.integrable_xi_rpow
  have hmax := tendsto_measureReal_exists_lt_hittingTime_gt_zero
    (hP.iIndepFun_xi hL_meas hg) (xi_measurable_of_bbpre hP hL_meas hg)
    (hP.identDistrib_xi hL_meas hg) (memLp_two_xi_zero hP hL_meas hg hC5 hEnv)
    (integral_xi_zero_eq_zero hCrit) (variance_xi_zero_pos hCrit) hZ_meas hZ_ident
    hC5.one_lt_beta hc hZ_int
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmax
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) (Eventually.of_forall fun N ↦ ?_)
  let A : Set Ω := {ω | c * (Real.log N) ^ (2 / (1 + β)) <
    -xi g κ η ((rwHittingTime (xi g κ η) β N ω).toNat - 1) ω}
  let F_fin : Set Ω := {ω | rwHittingTime (xi g κ η) β N ω < ⊤}
  rw [measureReal_congr ((ae_bbpre_rwHittingTime_lt_top hP hL_meas hg hC5 hEnv hCrit N).mono
    fun _ hω ↦ ⟨fun h ↦ ⟨h, hω⟩, fun h ↦ h.1⟩ : A =ᵐ[P] (A ∩ F_fin))]
  refine measureReal_mono fun ω ⟨hA, hfin⟩ ↦ ?_
  simp only [A, Set.mem_ofPred_eq, xi_apply] at hA
  have ht1 := (rwHittingTime_eq_natCast_spec (ENat.natCast_toNat hfin.ne).symm).1
  exact ⟨(rwHittingTime (xi g κ η) β N ω).toNat - 1, by omega, hA⟩

/-- Exponential overshoot tail convergence (`eq:extinction-shift`) with `δ = α⁻¹ - 1` and
`δ' = (α⁻¹ - 1) / 3`:
`P.real {ω | exp (((α⁻¹ - 1) / 3) * (log N) ^ (2 / (1 + β))) <
  exp (-(α⁻¹ - 1) * xi g κ η ((rwHittingTime (xi g κ η) β N ω).toNat - 1) ω)} → 0`
as `N → ∞`. -/
theorem tendsto_measureReal_hittingTime_exp_neg_xi_gt_zero (hP : IsBBPRE P η F M κ)
    (hL_meas : ∀ x y : ℕ, Measurable (fun z ↦ L x y z)) (hg : HasLipApproxMating L g lam rho α)
    (hC5 : HasFiniteOffspringMoments P η κ β) (hEnv : HasFiniteEnvMoments P η lam rho g κ α β)
    (hCrit : IsCriticalNonDegenerate P η g κ) :
    Tendsto (fun N : ℕ ↦ P.real {ω |
        Real.exp (((α⁻¹ - 1) / 3) * (Real.log N) ^ (2 / (1 + β))) <
          Real.exp (-(α⁻¹ - 1) * xi g κ η ((rwHittingTime (xi g κ η) β N ω).toNat - 1) ω)})
      atTop (𝓝 0) := by
  have hδ_pos : 0 < α⁻¹ - 1 := sub_pos.mpr ((one_lt_inv₀ hg.alpha_pos).mpr hg.alpha_lt_one)
  refine (tendsto_measureReal_hittingTime_neg_xi_gt_zero hP hL_meas hg hC5 hEnv hCrit
    (c := 1 / 3) (by norm_num)).congr fun N ↦ ?_
  congr 1; ext ω; simp only [Set.mem_ofPred_eq, Real.exp_lt_exp]
  rw [← show (α⁻¹ - 1) * ((1 / 3) * (Real.log N) ^ (2 / (1 + β))) =
      ((α⁻¹ - 1) / 3) * (Real.log N) ^ (2 / (1 + β)) by ring,
    ← show (α⁻¹ - 1) * (-xi g κ η ((rwHittingTime (xi g κ η) β N ω).toNat - 1) ω) =
      -(α⁻¹ - 1) * xi g κ η ((rwHittingTime (xi g κ η) β N ω).toNat - 1) ω by ring]
  exact ⟨fun h ↦ mul_lt_mul_of_pos_left h hδ_pos, fun h ↦ by_contra fun hle ↦
    not_le.mpr h (mul_le_mul_of_nonneg_left (not_lt.mp hle) hδ_pos.le)⟩

/-- Polynomial-vs-subexponential hitting-time tail convergence (`eq:extinction-theta`):
for every `δ' > 0` and `x > 0`,
`P.real {ω | x * Real.exp (δ' * (Real.log N) ^ (2 / (1 + β))) <
  ((rwHittingTime (xi g κ η) β N ω).toNat : ℝ) ^ α⁻¹} → 0` as `N → ∞`. -/
theorem tendsto_measureReal_hittingTime_rpow_gt_mul_exp_zero (hP : IsBBPRE P η F M κ)
    (hL_meas : ∀ x y : ℕ, Measurable (fun z ↦ L x y z)) (hg : HasLipApproxMating L g lam rho α)
    (hC5 : HasFiniteOffspringMoments P η κ β) (hEnv : HasFiniteEnvMoments P η lam rho g κ α β)
    (hCrit : IsCriticalNonDegenerate P η g κ) {δ' x : ℝ} (hδ' : 0 < δ') (hx : 0 < x) :
    Tendsto (fun N : ℕ ↦ P.real {ω |
        x * Real.exp (δ' * (Real.log N) ^ (2 / (1 + β))) <
          ((rwHittingTime (xi g κ η) β N ω).toNat : ℝ) ^ α⁻¹})
      atTop (𝓝 0) := by
  let ν := TauCeti.Probability.levyMeasure 0 (Var[fun ω ↦ xiFn g κ (η 0 ω); P])⁻¹
  have hc_levy : 0 < (Var[fun ω ↦ xiFn g κ (η 0 ω); P])⁻¹ := inv_pos.mpr hCrit.variance_xi_pos
  have h1β_pos : 0 < 1 + β := by linarith [hC5.one_lt_beta]
  refine tendsto_order.2 ⟨fun a ha ↦ Eventually.of_forall fun _ ↦ ha.trans_le measureReal_nonneg,
    fun ε hε ↦ ?_⟩
  have hcdf_top : Tendsto (fun M₀ : ℝ ↦ 1 - cdf ν M₀) atTop (𝓝 0) := by
    simpa only [sub_self] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_cdf_levyMeasure_atTop hc_levy)
  obtain ⟨M₀, hM₀_pos, hM₀_tail⟩ : ∃ M₀ : ℝ, 0 < M₀ ∧ 1 - cdf ν M₀ < ε := by
    obtain ⟨B, hB⟩ := eventually_atTop.mp ((tendsto_order.1 hcdf_top).2 ε hε)
    exact ⟨max B 1, lt_of_lt_of_le zero_lt_one (le_max_right B 1), hB (max B 1) (le_max_left _ _)⟩
  have hz_top : Tendsto (fun N : ℕ ↦ (Real.log N) ^ (2 / (1 + β))) atTop atTop :=
    (tendsto_rpow_atTop (div_pos two_pos h1β_pos)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hdecay : Tendsto (fun N : ℕ ↦ M₀ ^ α⁻¹ *
      (((Real.log N) ^ (2 / (1 + β))) ^ ((1 + β) * α⁻¹) *
        Real.exp (-δ' * (Real.log N) ^ (2 / (1 + β))))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((1 + β) * α⁻¹) δ' hδ').comp
        hz_top).const_mul (M₀ ^ α⁻¹)
  have htail_hit : Tendsto (fun N : ℕ ↦ 1 - P.real
      {ω | ((rwHittingTime (xi g κ η) β N ω).toNat : ℝ) ≤ M₀ * (Real.log N) ^ 2})
      atTop (𝓝 (1 - cdf ν M₀)) :=
    tendsto_const_nhds.sub (tendsto_bbpre_rwHittingTime_le_cdf_levy hP hL_meas hg hC5 hEnv hCrit M₀)
  filter_upwards [Filter.Ici_mem_atTop 2, (tendsto_order.1 hdecay).2 x hx,
    (tendsto_order.1 htail_hit).2 ε hM₀_tail] with N hN2 hsmall hprob
  have hlog_pos : 0 < Real.log N :=
    Real.log_pos (by exact_mod_cast Nat.lt_of_lt_of_le (by decide : 1 < 2) hN2)
  let H : Set Ω := {ω | ((rwHittingTime (xi g κ η) β N ω).toNat : ℝ) ≤ M₀ * (Real.log N) ^ 2}
  have hH_meas : MeasurableSet H := measurableSet_le
    (measurable_from_top.comp
      (rwHittingTime_toNat_measurable (xi_measurable_of_bbpre hP hL_meas hg) β N))
    measurable_const
  have hcap : (M₀ * (Real.log N) ^ 2) ^ α⁻¹ <
      x * Real.exp (δ' * (Real.log N) ^ (2 / (1 + β))) := by
    have hrpow_eq : (M₀ * (Real.log N) ^ 2) ^ α⁻¹ =
        M₀ ^ α⁻¹ * ((Real.log N) ^ (2 / (1 + β))) ^ ((1 + β) * α⁻¹) := by
      rw [Real.mul_rpow hM₀_pos.le (sq_nonneg _), ← Real.rpow_two,
        ← Real.rpow_mul hlog_pos.le, ← Real.rpow_mul hlog_pos.le]
      congr 2; field_simp
    have hmul_exp := mul_lt_mul_of_pos_right hsmall
      (Real.exp_pos (δ' * (Real.log N) ^ (2 / (1 + β))))
    rwa [mul_assoc, mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one,
      ← hrpow_eq] at hmul_exp
  have hsub : {ω | x * Real.exp (δ' * (Real.log N) ^ (2 / (1 + β))) <
      ((rwHittingTime (xi g κ η) β N ω).toNat : ℝ) ^ α⁻¹} ⊆ Hᶜ := fun ω hω hH ↦ by
    simp only [H, Set.mem_ofPred_eq] at hω hH
    linarith [Real.rpow_le_rpow (Nat.cast_nonneg _) hH (inv_nonneg.mpr hg.alpha_pos.le)]
  exact ((measureReal_mono hsub).trans_eq (probReal_compl_eq_one_sub hH_meas)).trans_lt hprob

private theorem tendsto_integral_zero_of_bounded_of_measureReal_gt
    {f : ℕ → Ω → ℝ} (hf_meas : ∀ N : ℕ, Measurable (f N))
    (hf_nn : ∀ N ω, 0 ≤ f N ω) (hf_le_one : ∀ N ω, f N ω ≤ 1)
    (hf_prob : ∀ {r : ℝ}, 0 < r → Tendsto (fun N : ℕ ↦ P.real {ω | r < f N ω}) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ ∫ ω, f N ω ∂P) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha ↦ Eventually.of_forall fun N ↦
      ha.trans_le (integral_nonneg (hf_nn N)),
    fun ε hε ↦ ?_⟩
  filter_upwards [(tendsto_order.1 (hf_prob (half_pos hε))).2 (ε / 2) (half_pos hε)] with N hN
  let A : Set Ω := {ω | ε / 2 < f N ω}
  have hA_meas : MeasurableSet A := measurableSet_lt measurable_const (hf_meas N)
  have hf_int : Integrable (f N) P :=
    (integrable_const (1 : ℝ)).mono' (hf_meas N).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (hf_nn N ω)]; exact hf_le_one N ω)
  have hdom_int : Integrable (fun ω ↦ ε / 2 + A.indicator (fun _ ↦ (1 : ℝ)) ω) P :=
    (integrable_const (ε / 2)).add ((integrable_const (1 : ℝ)).indicator hA_meas)
  have hpt : ∀ ω : Ω, f N ω ≤ ε / 2 + A.indicator (fun _ ↦ (1 : ℝ)) ω := fun ω ↦ by
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω]; linarith [hf_le_one N ω]
    · rw [Set.indicator_of_notMem hω, add_zero]; exact not_lt.mp hω
  have hle := integral_mono hf_int hdom_int hpt
  rw [integral_add (integrable_const (ε / 2)) ((integrable_const (1 : ℝ)).indicator hA_meas),
    integral_const, probReal_univ, smul_eq_mul, one_mul, integral_indicator hA_meas,
    setIntegral_const, smul_eq_mul, mul_one] at hle
  have hPA : P.real A < ε / 2 := hN
  linarith

private theorem tendsto_measureReal_quenchedResidualTail_gt_zero
    (hP : IsBBPRE P η F M κ) (hL : IsSuperadditiveMating L)
    (hL_meas : ∀ x y : ℕ, Measurable (fun z ↦ L x y z)) (hg : HasLipApproxMating L g lam rho α)
    (hC5 : HasFiniteOffspringMoments P η κ β) (hEnv : HasFiniteEnvMoments P η lam rho g κ α β)
    (hCrit : IsCriticalNonDegenerate P η g κ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun N : ℕ ↦ P.real {ω | r <
        (offspringProductMeasure κ (envSeq η ω)).real
          {o | (envSeq η ω, o) ∈ quenchedResidualTailSet L g κ β N}})
      atTop (𝓝 0) := by
  obtain ⟨α', hmax, _, _, h1_lt_inv, _, hg', hEnv'⟩ :=
    exists_wlog_alpha_exponent (hP.measurable_eta 0).aemeasurable hg hC5 hEnv
  have hα'_half : 1 / 2 ≤ α' := (le_max_right α (1 / 2)).trans hmax
  let δ' : ℝ := (α'⁻¹ - 1) / 3
  have hδ'_pos : 0 < δ' := div_pos (sub_pos.mpr h1_lt_inv) three_pos
  let E₁ : ℕ → Set Ω := fun N ↦ {ω | ∃ i < (rwHittingTime (xi g κ η) β N ω).toNat,
    δ' * (Real.log N) ^ (2 / (1 + β)) < 2 * zeta lam rho κ α' η i ω - xi g κ η i ω}
  let E₂ : ℕ → Set Ω := fun N ↦ {ω | (1 / 3 : ℝ) * (Real.log N) ^ (2 / (1 + β)) <
    -xi g κ η ((rwHittingTime (xi g κ η) β N ω).toNat - 1) ω}
  let E₃ : ℕ → Set Ω := fun N ↦ {ω |
    (r / stepBoundConst α') * Real.exp (δ' * (Real.log N) ^ (2 / (1 + β))) <
      ((rwHittingTime (xi g κ η) β N ω).toNat : ℝ) ^ α'⁻¹}
  have hsum_lim : Tendsto (fun N : ℕ ↦ P.real (E₁ N) + P.real (E₂ N) + P.real (E₃ N))
      atTop (𝓝 0) := by
    simpa only [add_zero] using
      ((tendsto_measureReal_exists_lt_hittingTime_two_zeta_sub_xi_gt_zero
          hP hL_meas hg' hC5 hEnv' hCrit hδ'_pos).add
        (tendsto_measureReal_hittingTime_neg_xi_gt_zero
          hP hL_meas hg' hC5 hEnv' hCrit (c := 1 / 3) (by norm_num))).add
        (tendsto_measureReal_hittingTime_rpow_gt_mul_exp_zero
          hP hL_meas hg' hC5 hEnv' hCrit hδ'_pos (div_pos hr (stepBoundConst_pos α')))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_lim
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [Filter.Ici_mem_atTop 3] with N hN3
  let Q : Ω → ℝ := fun ω ↦ (offspringProductMeasure κ (envSeq η ω)).real
    {o | (envSeq η ω, o) ∈ quenchedResidualTailSet L g κ β N}
  let G : Set Ω := {ω | rwHittingTime (xi g κ η) β N ω < ⊤ ∧
    (∀ i : ℕ, 0 < g (condMeanFst κ (η i ω)) (condMeanSnd κ (η i ω)) (η i ω)) ∧
    (∀ i : ℕ, Integrable (fun p : ℕ × ℕ ↦ (p.1 : ℝ) ^ β) (κ (η i ω)) ∧
      Integrable (fun p : ℕ × ℕ ↦ (p.2 : ℝ) ^ β) (κ (η i ω))) ∧
    (∀ i : ℕ, Integrable (fun p : ℕ × ℕ ↦ (p.1 : ℝ) ^ α'⁻¹) (κ (η i ω)) ∧
      Integrable (fun p : ℕ × ℕ ↦ (p.2 : ℝ) ^ α'⁻¹) (κ (η i ω)))}
  have hae_G : ∀ᵐ ω ∂P, ω ∈ G := by
    filter_upwards [ae_bbpre_rwHittingTime_lt_top hP hL_meas hg' hC5 hEnv' hCrit N,
      hP.ae_forall_eta hEnv'.ae_g_pos, hP.ae_forall_eta hC5.ae_integrable_rpow,
      hP.ae_forall_eta hEnv'.ae_integrable_inv_alpha] with _ h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  rw [measureReal_congr (hae_G.mono fun _ hω ↦
    ⟨fun h ↦ ⟨h, hω⟩, fun h ↦ h.1⟩ : ({ω | r < Q ω} : Set Ω) =ᵐ[P] ({ω | r < Q ω} ∩ G))]
  have hsub : {ω | r < Q ω} ∩ G ⊆ (E₁ N ∪ E₂ N) ∪ E₃ N := by
    rintro ω ⟨hrQ, hθ_lt, hg_pos, hβ_int, hinv_int⟩
    by_contra hnot
    simp only [Set.mem_union, not_or] at hnot
    obtain ⟨⟨hnot1, hnot2⟩, hnot3⟩ := hnot
    let e := envSeq η ω
    let t := (rwHittingTime (xi g κ η) β N ω).toNat
    have ht1 := (rwHittingTime_eq_natCast_spec (ENat.natCast_toNat hθ_lt.ne).symm).1
    have hlow := rwHittingTime_lower_bound_of_lt_top hC5.one_lt_beta hN3 hθ_lt
    rw [rwHittingThreshold_def, rwWalk_eq_rwWalkEnv, xi_apply, ← envSeq_apply η ω] at hlow
    have hxi_le : -xiFn g κ (e (t - 1)) ≤ (1 / 3 : ℝ) * (Real.log N) ^ (2 / (1 + β)) := by
      simpa only [E₂, Set.mem_ofPred_eq, not_lt, xi_apply, e, envSeq_apply, t] using hnot2
    have h3 : (t : ℝ) ^ α'⁻¹ ≤
        (r / stepBoundConst α') * Real.exp (δ' * (Real.log N) ^ (2 / (1 + β))) := by
      simpa only [E₃, Set.mem_ofPred_eq, not_lt, t] using hnot3
    have hQ_bound := quenchedResidual_prob_le_of_bounds hL hg' hα'_half h1_lt_inv hC5.one_lt_beta
      hN3 ht1 e
      (fun i _ ↦ by simpa only [e, envSeq_apply] using hg_pos i)
      (fun i _ ↦ by simpa only [e, envSeq_apply] using hβ_int i)
      (fun i _ ↦ by simpa only [e, envSeq_apply] using hinv_int i)
      (fun i hi ↦ by
        rw [← rwWalk_eq_rwWalkEnv, ← rwWalk_eq_rwWalkEnv]
        exact rwWalk_toNat_rwHittingTime_le hC5.one_lt_beta hN3 hθ_lt (Nat.succ_le_of_lt hi))
      hlow
      (fun i hi ↦ by_contra fun hgt ↦ hnot1 ⟨i, hi, by
        simpa only [e, envSeq_apply, zeta_apply, xi_apply, δ'] using not_le.mp hgt⟩)
      hxi_le
    have h3_le : stepBoundConst α' * (t : ℝ) ^ α'⁻¹ *
        Real.exp (-δ' * (Real.log N) ^ (2 / (1 + β))) ≤ r := by
      have hmul : stepBoundConst α' * (t : ℝ) ^ α'⁻¹ ≤
          r * Real.exp (δ' * (Real.log N) ^ (2 / (1 + β))) :=
        (mul_le_mul_of_nonneg_left h3 (stepBoundConst_pos α').le).trans_eq
          (by field_simp [(stepBoundConst_pos α').ne'])
      have hmul2 := mul_le_mul_of_nonneg_right hmul
        (Real.exp_pos (-δ' * (Real.log N) ^ (2 / (1 + β)))).le
      have hsum0 : δ' * (Real.log N) ^ (2 / (1 + β)) + -δ' * (Real.log N) ^ (2 / (1 + β)) = 0 := by
        ring
      rwa [mul_assoc r, ← Real.exp_add, hsum0, Real.exp_zero, mul_one] at hmul2
    have hQ_eq : Q ω = (offspringProductMeasure κ e).real
        {o | (N : ℝ) * Real.exp (rwWalkEnv g κ e t) ≤
          |(bbpreEnv L e N t o : ℝ) - (N : ℝ) * Real.exp (rwWalkEnv g κ e t)|} := by
      dsimp only [Q, e, t]
      congr 1; ext o
      simp only [quenchedResidualTailSet, Set.mem_ofPred_eq, hittingToNatEnv_comp_envSeq]
    have hQ_le : Q ω ≤ r :=
      hQ_eq.trans_le (hQ_bound.trans (by simpa only [δ', neg_div] using h3_le))
    have hrQ' : r < Q ω := hrQ
    linarith
  linarith [measureReal_mono (μ := P) hsub, measureReal_union_le (μ := P) (E₁ N ∪ E₂ N) (E₃ N),
    measureReal_union_le (μ := P) (E₁ N) (E₂ N)]

private theorem tendsto_integral_quenchedResidualTail_zero
    (hP : IsBBPRE P η F M κ) (hL : IsSuperadditiveMating L)
    (hL_meas : ∀ x y : ℕ, Measurable (fun z ↦ L x y z)) (hg : HasLipApproxMating L g lam rho α)
    (hC5 : HasFiniteOffspringMoments P η κ β) (hEnv : HasFiniteEnvMoments P η lam rho g κ α β)
    (hCrit : IsCriticalNonDegenerate P η g κ) :
    Tendsto (fun N : ℕ ↦ ∫ ω, (offspringProductMeasure κ (envSeq η ω)).real
        {o | (envSeq η ω, o) ∈ quenchedResidualTailSet L g κ β N} ∂P)
      atTop (𝓝 0) :=
  tendsto_integral_zero_of_bounded_of_measureReal_gt
    (fun N ↦ (measurable_quenched_prob
      (measurableSet_quenchedResidualTailSet hL_meas hg N)).comp hP.measurable_envSeq)
    (fun _ _ ↦ measureReal_nonneg)
    (fun _ ω ↦ by
      simpa only [probReal_univ] using
        measureReal_mono (μ := offspringProductMeasure κ (envSeq η ω)) (Set.subset_univ _))
    (fun hr ↦ tendsto_measureReal_quenchedResidualTail_gt_zero hP hL hL_meas hg hC5 hEnv hCrit hr)

/-- Quenched upper-deviation convergence in probability (`eq:extinction-first-conv`):
for every `r > 0`, the quenched probability
`(offspringProductMeasure κ (envSeq η ω)).real {o | 2 * N * exp(S_θ) < bbpreEnv ... o}`
exceeds `r` with `P`-probability tending to `0` as `N → ∞`. -/
theorem tendsto_measureReal_quenched_bbpre_hittingTime_gt_two_mul_exp_gt_zero
    (hP : IsBBPRE P η F M κ) (hL : IsSuperadditiveMating L)
    (hL_meas : ∀ x y : ℕ, Measurable (fun z ↦ L x y z)) (hg : HasLipApproxMating L g lam rho α)
    (hC5 : HasFiniteOffspringMoments P η κ β) (hEnv : HasFiniteEnvMoments P η lam rho g κ α β)
    (hCrit : IsCriticalNonDegenerate P η g κ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun N : ℕ ↦ P.real {ω | r <
        (offspringProductMeasure κ (envSeq η ω)).real
          {o | (2 : ℝ) * (N : ℝ) *
              Real.exp (rwWalk (xi g κ η) ((rwHittingTime (xi g κ η) β N ω).toNat) ω) <
            (bbpreEnv L (envSeq η ω) N ((rwHittingTime (xi g κ η) β N ω).toNat) o : ℝ)}})
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_measureReal_quenchedResidualTail_gt_zero hP hL hL_meas hg hC5 hEnv hCrit hr)
    (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    (Eventually.of_forall fun N ↦ measureReal_mono fun ω hω ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  refine hω.trans_le (measureReal_mono fun o ho ↦ ?_)
  simp only [quenchedResidualTailSet, Set.mem_ofPred_eq, hittingToNatEnv_comp_envSeq,
    ← rwWalk_eq_rwWalkEnv] at ho ⊢
  refine le_trans ?_ (le_abs_self _)
  rw [mul_assoc (2 : ℝ)] at ho; linarith

/-- Unconditional upper-deviation probability convergence (`eq:extinction-first-conv` integrated):
`P.real {ω | 2 * N * exp(S_θ) < bbpre L F M η N θ.toNat ω} → 0` as `N → ∞`. -/
theorem tendsto_measureReal_bbpre_hittingTime_gt_two_mul_exp_zero
    (hP : IsBBPRE P η F M κ) (hL : IsSuperadditiveMating L)
    (hL_meas : ∀ x y : ℕ, Measurable (fun z ↦ L x y z)) (hg : HasLipApproxMating L g lam rho α)
    (hC5 : HasFiniteOffspringMoments P η κ β) (hEnv : HasFiniteEnvMoments P η lam rho g κ α β)
    (hCrit : IsCriticalNonDegenerate P η g κ) :
    Tendsto (fun N : ℕ ↦ P.real {ω |
        (2 : ℝ) * (N : ℝ) *
            Real.exp (rwWalk (xi g κ η) ((rwHittingTime (xi g κ η) β N ω).toNat) ω) <
          (bbpre L F M η N ((rwHittingTime (xi g κ η) β N ω).toNat) ω : ℝ)})
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_integral_quenchedResidualTail_zero hP hL hL_meas hg hC5 hEnv hCrit)
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) (Eventually.of_forall fun N ↦ ?_)
  rw [← hP.measureReal_eq_integral_offspringProduct
    (measurableSet_quenchedResidualTailSet hL_meas hg N)]
  refine measureReal_mono fun ω hω ↦ ?_
  simp only [Set.mem_preimage, quenchedResidualTailSet, Set.mem_ofPred_eq,
    hittingToNatEnv_comp_envSeq, ← rwWalk_eq_rwWalkEnv, ← bbpre_eq_bbpreEnv] at hω ⊢
  refine le_trans ?_ (le_abs_self _)
  rw [mul_assoc (2 : ℝ)] at hω; linarith

/-- Lemma 9 (`lemma:existance`), extinction-at-hitting-time form:
`P.real {ω | bbpre L F M η N ((rwHittingTime (xi g κ η) β N ω).toNat) ω = 0} → 0` as `N → ∞`. -/
theorem tendsto_measureReal_bbpre_hittingTime_eq_zero
    (hP : IsBBPRE P η F M κ) (hL : IsSuperadditiveMating L)
    (hL_meas : ∀ x y : ℕ, Measurable (fun z ↦ L x y z)) (hg : HasLipApproxMating L g lam rho α)
    (hC5 : HasFiniteOffspringMoments P η κ β) (hEnv : HasFiniteEnvMoments P η lam rho g κ α β)
    (hCrit : IsCriticalNonDegenerate P η g κ) :
    Tendsto (fun N : ℕ ↦ P.real {ω |
        bbpre L F M η N ((rwHittingTime (xi g κ η) β N ω).toNat) ω = 0})
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_integral_quenchedResidualTail_zero hP hL hL_meas hg hC5 hEnv hCrit)
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) (Eventually.of_forall fun N ↦ ?_)
  rw [← hP.measureReal_eq_integral_offspringProduct
    (measurableSet_quenchedResidualTailSet hL_meas hg N)]
  refine measureReal_mono fun ω hω ↦ ?_
  simp only [Set.mem_preimage, quenchedResidualTailSet, Set.mem_ofPred_eq,
    hittingToNatEnv_comp_envSeq, ← rwWalk_eq_rwWalkEnv, ← bbpre_eq_bbpreEnv] at hω ⊢
  rw [hω, Nat.cast_zero, zero_sub, abs_neg,
    abs_of_nonneg (mul_nonneg (Nat.cast_nonneg N) (Real.exp_pos _).le)]

/-- Lemma 9 (`lemma:existance`): the BBPRE survives up to the random walk hitting time `θ` with
probability tending to `1`, i.e.,
`P.real {ω | 0 < bbpre L F M η N ((rwHittingTime (xi g κ η) β N ω).toNat) ω} → 1` as `N → ∞`. -/
theorem tendsto_measureReal_bbpre_hittingTime_pos
    (hP : IsBBPRE P η F M κ) (hL : IsSuperadditiveMating L)
    (hL_meas : ∀ x y : ℕ, Measurable (fun z ↦ L x y z)) (hg : HasLipApproxMating L g lam rho α)
    (hC5 : HasFiniteOffspringMoments P η κ β) (hEnv : HasFiniteEnvMoments P η lam rho g κ α β)
    (hCrit : IsCriticalNonDegenerate P η g κ) :
    Tendsto (fun N : ℕ ↦ P.real {ω |
        0 < bbpre L F M η N ((rwHittingTime (xi g κ η) β N ω).toNat) ω})
      atTop (𝓝 1) := by
  have hsub : Tendsto (fun N : ℕ ↦ 1 - P.real {ω |
      bbpre L F M η N ((rwHittingTime (xi g κ η) β N ω).toNat) ω = 0}) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub
      (tendsto_measureReal_bbpre_hittingTime_eq_zero hP hL hL_meas hg hC5 hEnv hCrit)
  refine hsub.congr fun N ↦ ?_
  have hS : MeasurableSet {p : (ℕ → ℝ) × (ℕ → ℕ → ℕ × ℕ) |
      bbpreEnv L p.1 N (hittingToNatEnv g κ β N p.1) p.2 = 0} :=
    measurableSet_stopped_prod hL_meas hg κ β N
      (S := fun t ↦ {p | bbpreEnv L p.1 N t p.2 = 0})
      (fun t ↦ (bbpreEnv_uncurry_measurable hL_meas N t) (MeasurableSet.singleton 0))
  have hE_meas : MeasurableSet
      {ω | bbpre L F M η N ((rwHittingTime (xi g κ η) β N ω).toNat) ω = 0} := by
    rw [show {ω | bbpre L F M η N ((rwHittingTime (xi g κ η) β N ω).toNat) ω = 0} =
        (fun ω ↦ (envSeq η ω, offspringArray F M ω)) ⁻¹'
          {p | bbpreEnv L p.1 N (hittingToNatEnv g κ β N p.1) p.2 = 0} by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, hittingToNatEnv_comp_envSeq,
        bbpre_eq_bbpreEnv]]
    exact hS.preimage (hP.measurable_envSeq.prodMk hP.measurable_offspringArray)
  rw [show {ω | 0 < bbpre L F M η N ((rwHittingTime (xi g κ η) β N ω).toNat) ω} =
      {ω | bbpre L F M η N ((rwHittingTime (xi g κ η) β N ω).toNat) ω = 0}ᶜ by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Nat.pos_iff_ne_zero],
    probReal_compl_eq_one_sub hE_meas]

/-! ### Lemma 8 (`lemma:extinction`): Extinction Soon After the Hitting Time -/

/-- Quenched shifted-start extinction convergence in probability (`eq:extinction-second-conv`):
for every `ε > 0` and `r > 0`, letting `k N := ⌊ε * (Real.log N) ^ 2⌋₊`, the quenched probability
that `bbpreEnv` stays positive at `θ + k N` while bounded by `⌊2 * N * exp(S_θ)⌋₊` at `θ` exceeds
`r` with `P`-probability tending to `0` as `N → ∞`. -/
theorem tendsto_measureReal_quenched_bbpre_hittingTime_add_pos_le_gt_zero
    (hP : IsBBPRE P η F M κ) (hL : IsSuperadditiveMating L)
    (hL_meas : ∀ x y : ℕ, Measurable (fun z ↦ L x y z)) (hg : HasLipApproxMating L g lam rho α)
    (hC5 : HasFiniteOffspringMoments P η κ β) (hEnv : HasFiniteEnvMoments P η lam rho g κ α β)
    (hCrit : IsCriticalNonDegenerate P η g κ) {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) :
    Tendsto (fun N : ℕ ↦ P.real {ω | r <
        (offspringProductMeasure κ (envSeq η ω)).real
          {o | 0 < bbpreEnv L (envSeq η ω) N
              ((rwHittingTime (xi g κ η) β N ω).toNat + ⌊ε * (Real.log N) ^ 2⌋₊) o ∧
            bbpreEnv L (envSeq η ω) N ((rwHittingTime (xi g κ η) β N ω).toNat) o ≤
              ⌊(2 : ℝ) * (N : ℝ) *
                Real.exp (rwWalk (xi g κ η) ((rwHittingTime (xi g κ η) β N ω).toNat) ω)⌋₊}})
      atTop (𝓝 0) := by
  have hupper := tendsto_measureReal_exp_log_rpow_add_minWalkIncrement_gt_zero
    (hP.iIndepFun_xi hL_meas hg) (xi_measurable_of_bbpre hP hL_meas hg)
    (hP.identDistrib_xi hL_meas hg) (memLp_two_xi_zero hP hL_meas hg hC5 hEnv)
    (integral_xi_zero_eq_zero hCrit) (variance_xi_zero_pos hCrit) hC5.one_lt_beta hε (half_pos hr)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [Filter.Ici_mem_atTop 1] with N hN1
  let k := ⌊ε * (Real.log N) ^ 2⌋₊
  let Q₂ : Ω → ℝ := fun ω ↦ (offspringProductMeasure κ (envSeq η ω)).real
    {o | 0 < bbpreEnv L (envSeq η ω) N ((rwHittingTime (xi g κ η) β N ω).toNat + k) o ∧
      bbpreEnv L (envSeq η ω) N ((rwHittingTime (xi g κ η) β N ω).toNat) o ≤
        ⌊(2 : ℝ) * (N : ℝ) *
          Real.exp (rwWalk (xi g κ η) ((rwHittingTime (xi g κ η) β N ω).toNat) ω)⌋₊}
  let G : Set Ω := {ω | rwHittingTime (xi g κ η) β N ω < ⊤ ∧
    ∀ j : ℕ, Integrable (fun p : ℕ × ℕ ↦ (p.1 : ℝ) ^ β) (κ (η j ω)) ∧
      Integrable (fun p : ℕ × ℕ ↦ (p.2 : ℝ) ^ β) (κ (η j ω))}
  have hae_G : ∀ᵐ ω ∂P, ω ∈ G := by
    filter_upwards [ae_bbpre_rwHittingTime_lt_top hP hL_meas hg hC5 hEnv hCrit N,
      hP.ae_forall_eta hC5.ae_integrable_rpow] with _ h1 h2
    exact ⟨h1, h2⟩
  rw [measureReal_congr (hae_G.mono fun _ hω ↦
    ⟨fun h ↦ ⟨h, hω⟩, fun h ↦ h.1⟩ : ({ω | r < Q₂ ω} : Set Ω) =ᵐ[P] ({ω | r < Q₂ ω} ∩ G))]
  refine measureReal_mono fun ω ⟨hrQ, hθ_lt, hβ_int⟩ ↦ ?_
  let e := envSeq η ω
  let t := (rwHittingTime (xi g κ η) β N ω).toNat
  let M₀ := ⌊(2 : ℝ) * (N : ℝ) * Real.exp (rwWalkEnv g κ e t)⌋₊
  have hQ_bound := measureReal_bbpreEnv_add_pos_and_le hL hg hC5.one_lt_beta e N t k M₀
    (fun j _ ↦ by simpa only [e, envSeq_apply] using hβ_int j)
  have hinf_eq : (Finset.Iic k).inf' ⟨0, Finset.mem_Iic.mpr (Nat.zero_le k)⟩
      (fun i ↦ rwWalkEnv g κ e (t + i) - rwWalkEnv g κ e t) =
      minWalkIncrement (xi g κ η) t k ω := by
    rw [minWalkIncrement_eq_inf'_rwWalk_sub]
    simp_rw [rwWalk_eq_rwWalkEnv g κ η _ ω]; congr 1
    ext i; simp only [Finset.mem_Iic, Finset.mem_range, Nat.lt_succ_iff]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hwalk_le : rwWalkEnv g κ e t ≤ (Real.log N) ^ (2 / (1 + β)) - Real.log N := by
    rw [← rwWalk_eq_rwWalkEnv, ← rwHittingThreshold_def]
    exact (rwHittingTime_eq_natCast_spec (ENat.natCast_toNat hθ_lt.ne).symm).2.1
  have hM₀_le : (M₀ : ℝ) ≤ 2 * Real.exp ((Real.log N) ^ (2 / (1 + β))) := by
    have hprod : (2 : ℝ) * (N : ℝ) * Real.exp (rwWalkEnv g κ e t) =
        2 * Real.exp (Real.log N + rwWalkEnv g κ e t) := by
      rw [Real.exp_add, Real.exp_log hN_pos]; ring
    exact (Nat.floor_le (by positivity)).trans (hprod.trans_le
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) zero_le_two))
  have hQ_eq : Q₂ ω = (offspringProductMeasure κ e).real
      {o | 0 < bbpreEnv L e N (t + k) o ∧ bbpreEnv L e N t o ≤ M₀} := by
    simp only [Q₂, e, t, M₀, rwWalk_eq_rwWalkEnv]
  have hQ_le : Q₂ ω ≤ 2 * Real.exp ((Real.log N) ^ (2 / (1 + β)) +
      minWalkIncrement (xi g κ η) t k ω) := by
    rw [hQ_eq]; rw [hinf_eq] at hQ_bound
    have h1 := hQ_bound.trans (mul_le_mul_of_nonneg_right hM₀_le (Real.exp_pos _).le)
    exact h1.trans_eq (by rw [mul_assoc, ← Real.exp_add])
  have hrQ' : r < Q₂ ω := hrQ
  simp only [Set.mem_ofPred_eq]; linarith

/-- Lemma 8 (`lemma:extinction`): for every `ε > 0`, the BBPRE becomes extinct within
`⌊ε * (Real.log N) ^ 2⌋₊` generations after the random walk hitting time `θ` with probability
tending to `1`, i.e.,
`P.real {ω | 0 < bbpre L F M η N ((rwHittingTime (xi g κ η) β N ω).toNat +
  ⌊ε * (Real.log N) ^ 2⌋₊) ω} → 0` as `N → ∞`. -/
theorem tendsto_measureReal_bbpre_hittingTime_add_pos_zero
    (hP : IsBBPRE P η F M κ) (hL : IsSuperadditiveMating L)
    (hL_meas : ∀ x y : ℕ, Measurable (fun z ↦ L x y z)) (hg : HasLipApproxMating L g lam rho α)
    (hC5 : HasFiniteOffspringMoments P η κ β) (hEnv : HasFiniteEnvMoments P η lam rho g κ α β)
    (hCrit : IsCriticalNonDegenerate P η g κ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N : ℕ ↦ P.real {ω | 0 < bbpre L F M η N
        ((rwHittingTime (xi g κ η) β N ω).toNat + ⌊ε * (Real.log N) ^ 2⌋₊) ω})
      atTop (𝓝 0) := by
  have hfirst := tendsto_measureReal_bbpre_hittingTime_gt_two_mul_exp_zero
    hP hL hL_meas hg hC5 hEnv hCrit
  have hsecond : Tendsto (fun N : ℕ ↦ ∫ ω, (offspringProductMeasure κ (envSeq η ω)).real
      {o | (envSeq η ω, o) ∈
        quenchedShiftedPosLeSet L g κ β N ⌊ε * (Real.log N) ^ 2⌋₊} ∂P) atTop (𝓝 0) :=
    tendsto_integral_zero_of_bounded_of_measureReal_gt
      (fun N ↦ (measurable_quenched_prob
        (measurableSet_quenchedShiftedPosLeSet hL_meas hg N ⌊ε * (Real.log N) ^ 2⌋₊)).comp
        hP.measurable_envSeq)
      (fun _ _ ↦ measureReal_nonneg)
      (fun _ ω ↦ by
        simpa only [probReal_univ] using
          measureReal_mono (μ := offspringProductMeasure κ (envSeq η ω)) (Set.subset_univ _))
      (fun hr ↦ (tendsto_measureReal_quenched_bbpre_hittingTime_add_pos_le_gt_zero
        hP hL hL_meas hg hC5 hEnv hCrit hε hr).congr fun N ↦ by
        simp only [quenchedShiftedPosLeSet, Set.mem_ofPred_eq, hittingToNatEnv_comp_envSeq,
          ← rwWalk_eq_rwWalkEnv])
  have hsum := hfirst.add hsecond
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) (Eventually.of_forall fun N ↦ ?_)
  let k := ⌊ε * (Real.log N) ^ 2⌋₊
  rw [← hP.measureReal_eq_integral_offspringProduct
    (measurableSet_quenchedShiftedPosLeSet hL_meas hg N k)]
  let A₁ : Set Ω := {ω | (2 : ℝ) * (N : ℝ) *
      Real.exp (rwWalk (xi g κ η) ((rwHittingTime (xi g κ η) β N ω).toNat) ω) <
    (bbpre L F M η N ((rwHittingTime (xi g κ η) β N ω).toNat) ω : ℝ)}
  let A₂ : Set Ω := (fun ω ↦ (envSeq η ω, offspringArray F M ω)) ⁻¹'
    quenchedShiftedPosLeSet L g κ β N k
  have hsub : {ω | 0 < bbpre L F M η N ((rwHittingTime (xi g κ η) β N ω).toNat + k) ω} ⊆
      A₁ ∪ A₂ := fun ω hpos ↦ by
    by_cases hgt : ω ∈ A₁
    · exact Or.inl hgt
    · right
      simp only [A₁, Set.mem_ofPred_eq, not_lt] at hpos hgt
      simp only [A₂, Set.mem_preimage, quenchedShiftedPosLeSet, Set.mem_ofPred_eq,
        hittingToNatEnv_comp_envSeq, ← rwWalk_eq_rwWalkEnv, ← bbpre_eq_bbpreEnv]
      exact ⟨hpos, (Nat.le_floor_iff (by positivity)).mpr hgt⟩
  exact (measureReal_mono hsub).trans (measureReal_union_le A₁ A₂)

/-- `ℕ∞`-existential corollary of Lemma 8 (`lemma:extinction`): for every `ε > 0`,
`P.real {ω | ∃ t : ℕ, rwHittingTime (xi g κ η) β N ω = (t : ℕ∞) ∧
  0 < bbpre L F M η N (t + ⌊ε * (Real.log N) ^ 2⌋₊) ω} → 0` as `N → ∞`. -/
theorem tendsto_measureReal_exists_hittingTime_bbpre_add_pos_zero
    (hP : IsBBPRE P η F M κ) (hL : IsSuperadditiveMating L)
    (hL_meas : ∀ x y : ℕ, Measurable (fun z ↦ L x y z)) (hg : HasLipApproxMating L g lam rho α)
    (hC5 : HasFiniteOffspringMoments P η κ β) (hEnv : HasFiniteEnvMoments P η lam rho g κ α β)
    (hCrit : IsCriticalNonDegenerate P η g κ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N : ℕ ↦ P.real {ω | ∃ t : ℕ,
        rwHittingTime (xi g κ η) β N ω = (t : ℕ∞) ∧
          0 < bbpre L F M η N (t + ⌊ε * (Real.log N) ^ 2⌋₊) ω})
      atTop (𝓝 0) := by
  refine (tendsto_measureReal_bbpre_hittingTime_add_pos_zero
    hP hL hL_meas hg hC5 hEnv hCrit hε).congr fun N ↦ measureReal_congr ?_
  filter_upwards [ae_bbpre_rwHittingTime_lt_top hP hL_meas hg hC5 hEnv hCrit N] with ω hfin
  exact ⟨fun hpos ↦ ⟨_, (ENat.natCast_toNat hfin.ne).symm, hpos⟩,
    fun ⟨t, ht, hpos⟩ ↦ by simpa only [ht, ENat.toNat_natCast] using hpos⟩

/-! ### Theorem 1 (`theorem:main`): Asymptotic Extinction Law -/

/-- Theorem 1 (`theorem:main`) in `ENat` floor form: for every `x : ℝ`,
`P.real {ω | extinctionTime L F M η N ω ≤ ⌊x * (Real.log N) ^ 2⌋₊} →
  cdf (levyMeasure 0 (Var[fun ω ↦ xiFn g κ (η 0 ω); P])⁻¹) x` as `N → ∞`. -/
theorem tendsto_measureReal_extinctionTime_le_natCast_floor_cdf_levy
    (hP : IsBBPRE P η F M κ) (hL : IsSuperadditiveMating L)
    (hL_meas : ∀ x y : ℕ, Measurable (fun z ↦ L x y z)) (hg : HasLipApproxMating L g lam rho α)
    (hC5 : HasFiniteOffspringMoments P η κ β) (hEnv : HasFiniteEnvMoments P η lam rho g κ α β)
    (hCrit : IsCriticalNonDegenerate P η g κ) (x : ℝ) :
    Tendsto (fun N : ℕ ↦
        P.real {ω | extinctionTime L F M η N ω ≤ (⌊x * (Real.log N) ^ 2⌋₊ : ℕ∞)})
      atTop (𝓝 (cdf (TauCeti.Probability.levyMeasure 0
        (Var[fun ω ↦ xiFn g κ (η 0 ω); P])⁻¹) x)) := by
  let c := (Var[fun ω ↦ xiFn g κ (η 0 ω); P])⁻¹
  have hc_pos : 0 < c := inv_pos.mpr hCrit.variance_xi_pos
  rcases le_or_gt x 0 with hx | hx
  · rw [TauCeti.Probability.cdf_levyMeasure_eq hc_pos 0 x,
      ite_eq_left_iff.mpr fun h ↦ absurd hx h]
    refine tendsto_const_nhds.congr fun N ↦ ?_
    have hfl : ⌊x * (Real.log N) ^ 2⌋₊ = 0 :=
      Nat.floor_eq_zero.mpr (lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg hx (sq_nonneg _))
        zero_lt_one)
    rw [show {ω | extinctionTime L F M η N ω ≤ (⌊x * (Real.log N) ^ 2⌋₊ : ℕ∞)} = ∅ by
      ext ω
      simp only [hfl, Nat.cast_zero, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact extinctionTime_pos L F M η N ω, measureReal_empty]
  · let ν := TauCeti.Probability.levyMeasure 0 c
    have hL0 : ∀ z : ℝ, L 0 0 z = 0 := hg.L_zero_zero_eq_zero
    refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · let δ := cdf ν x - a
      have hδ_pos : 0 < δ := sub_pos.mpr ha
      obtain ⟨r, hr_pos, hr_cont⟩ := Metric.continuousAt_iff.mp
        ((continuous_cdf_levyMeasure hc_pos).continuousAt (x := x)) (δ / 2) (half_pos hδ_pos)
      let ε := min (r / 2) (x / 2)
      have hε_pos : 0 < ε := lt_min (half_pos hr_pos) (half_pos hx)
      have hxε_pos : 0 < x - ε := sub_pos.mpr ((min_le_right _ _).trans_lt (half_lt_self hx))
      have hcdf_close : a < cdf ν (x - ε) := by
        have hdist : dist (x - ε) x < r := by
          rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hε_pos]
          exact (min_le_left _ _).trans_lt (half_lt_self hr_pos)
        have hlt := hr_cont hdist
        rw [Real.dist_eq, abs_sub_lt_iff] at hlt
        dsimp [δ] at hlt; linarith
      have hlo_lim : Tendsto (fun N : ℕ ↦
          P.real {ω | rwHittingTime (xi g κ η) β N ω ≤ (⌊(x - ε) * (Real.log N) ^ 2⌋₊ : ℕ∞)} -
            P.real {ω | 0 < bbpre L F M η N
              ((rwHittingTime (xi g κ η) β N ω).toNat + ⌊ε * (Real.log N) ^ 2⌋₊) ω})
          atTop (𝓝 (cdf ν (x - ε))) := by
        simpa only [sub_zero] using
          (tendsto_bbpre_rwHittingTime_le_natCast_floor_cdf_levy
            hP hL_meas hg hC5 hEnv hCrit (x - ε)).sub
          (tendsto_measureReal_bbpre_hittingTime_add_pos_zero hP hL hL_meas hg hC5 hEnv hCrit
            hε_pos)
      filter_upwards [(tendsto_order.1 hlo_lim).1 a hcdf_close] with N hN_lo
      let m₁ := ⌊(x - ε) * (Real.log N) ^ 2⌋₊
      let k := ⌊ε * (Real.log N) ^ 2⌋₊
      have hfl_add : m₁ + k ≤ ⌊x * (Real.log N) ^ 2⌋₊ := by
        refine (Nat.le_floor_iff (mul_nonneg hx.le (sq_nonneg _))).mpr ?_
        push_cast
        linarith [Nat.floor_le (mul_nonneg hxε_pos.le (sq_nonneg (Real.log N))),
          Nat.floor_le (mul_nonneg hε_pos.le (sq_nonneg (Real.log N)))]
      have hsub : {ω | rwHittingTime (xi g κ η) β N ω ≤ (m₁ : ℕ∞)} ⊆
          {ω | extinctionTime L F M η N ω ≤ (⌊x * (Real.log N) ^ 2⌋₊ : ℕ∞)} ∪
            {ω | 0 < bbpre L F M η N ((rwHittingTime (xi g κ η) β N ω).toNat + k) ω} := by
        intro ω hθ_le
        simp only [Set.mem_ofPred_eq] at hθ_le
        by_cases hpos : 0 < bbpre L F M η N ((rwHittingTime (xi g κ η) β N ω).toNat + k) ω
        · exact Or.inr hpos
        · left
          have hfin : rwHittingTime (xi g κ η) β N ω < ⊤ :=
            lt_of_le_of_lt hθ_le (WithTop.coe_lt_top m₁)
          have ht_eq := ENat.natCast_toNat hfin.ne
          have ht1 := (rwHittingTime_eq_natCast_spec ht_eq.symm).1
          have ht_le : (rwHittingTime (xi g κ η) β N ω).toNat ≤ m₁ := by
            rw [← ht_eq] at hθ_le; exact_mod_cast hθ_le
          have hext_le : extinctionTime L F M η N ω ≤
              (((rwHittingTime (xi g κ η) β N ω).toNat + k : ℕ) : ℕ∞) :=
            (extinctionTime_le_iff hL0 F M η N (by omega) ω).mpr (Nat.eq_zero_of_not_pos hpos)
          exact hext_le.trans (by exact_mod_cast (Nat.add_le_add_right ht_le k).trans hfl_add)
      have hunion := (measureReal_mono (μ := P) hsub).trans (measureReal_union_le _ _)
      have hN_lo' : a < P.real {ω | rwHittingTime (xi g κ η) β N ω ≤ (m₁ : ℕ∞)} -
          P.real {ω | 0 < bbpre L F M η N ((rwHittingTime (xi g κ η) β N ω).toNat + k) ω} := hN_lo
      linarith
    · have hhi_lim : Tendsto (fun N : ℕ ↦
          P.real {ω | rwHittingTime (xi g κ η) β N ω ≤ (⌊x * (Real.log N) ^ 2⌋₊ : ℕ∞)} +
            P.real {ω | bbpre L F M η N ((rwHittingTime (xi g κ η) β N ω).toNat) ω = 0})
          atTop (𝓝 (cdf ν x)) := by
        simpa only [add_zero] using
          (tendsto_bbpre_rwHittingTime_le_natCast_floor_cdf_levy
            hP hL_meas hg hC5 hEnv hCrit x).add
          (tendsto_measureReal_bbpre_hittingTime_eq_zero hP hL hL_meas hg hC5 hEnv hCrit)
      filter_upwards [(tendsto_order.1 hhi_lim).2 b hb] with N hN_hi
      let E : Set Ω := {ω | extinctionTime L F M η N ω ≤ (⌊x * (Real.log N) ^ 2⌋₊ : ℕ∞)}
      let F_fin : Set Ω := {ω | rwHittingTime (xi g κ η) β N ω < ⊤}
      have hae : E =ᵐ[P] (E ∩ F_fin) :=
        (ae_bbpre_rwHittingTime_lt_top hP hL_meas hg hC5 hEnv hCrit N).mono fun _ hω ↦
          ⟨fun h ↦ ⟨h, hω⟩, fun h ↦ h.1⟩
      have hsub : E ∩ F_fin ⊆
          {ω | rwHittingTime (xi g κ η) β N ω ≤ (⌊x * (Real.log N) ^ 2⌋₊ : ℕ∞)} ∪
            {ω | bbpre L F M η N ((rwHittingTime (xi g κ η) β N ω).toNat) ω = 0} := by
        rintro ω ⟨hτ_le, hfin⟩
        by_cases hθ_le : rwHittingTime (xi g κ η) β N ω ≤ (⌊x * (Real.log N) ^ 2⌋₊ : ℕ∞)
        · exact Or.inl hθ_le
        · right
          have ht_eq := ENat.natCast_toNat hfin.ne
          have ht1 := (rwHittingTime_eq_natCast_spec ht_eq.symm).1
          have hτ_le_θ : extinctionTime L F M η N ω ≤
              ((rwHittingTime (xi g κ η) β N ω).toNat : ℕ∞) :=
            (hτ_le : extinctionTime L F M η N ω ≤ _).trans
              ((not_le.mp hθ_le).le.trans_eq ht_eq.symm)
          exact (extinctionTime_le_iff hL0 F M η N ht1 ω).mp hτ_le_θ
      calc
        P.real E = P.real (E ∩ F_fin) := measureReal_congr hae
        _ ≤ P.real ({ω | rwHittingTime (xi g κ η) β N ω ≤ (⌊x * (Real.log N) ^ 2⌋₊ : ℕ∞)} ∪
              {ω | bbpre L F M η N ((rwHittingTime (xi g κ η) β N ω).toNat) ω = 0}) :=
            measureReal_mono hsub
        _ ≤ P.real {ω | rwHittingTime (xi g κ η) β N ω ≤ (⌊x * (Real.log N) ^ 2⌋₊ : ℕ∞)} +
              P.real {ω | bbpre L F M η N ((rwHittingTime (xi g κ η) β N ω).toNat) ω = 0} :=
            measureReal_union_le _ _
        _ < b := hN_hi

/-- Theorem 1 (`theorem:main`) in pointwise CDF form: for every `x : ℝ`,
`P.real {ω | ((extinctionTime L F M η N ω).toNat : ℝ) ≤ x * (Real.log N) ^ 2} →
  cdf (levyMeasure 0 (Var[fun ω ↦ xiFn g κ (η 0 ω); P])⁻¹) x` as `N → ∞`. -/
theorem tendsto_measureReal_extinctionTime_le_cdf_levy
    (hP : IsBBPRE P η F M κ) (hL : IsSuperadditiveMating L)
    (hL_meas : ∀ x y : ℕ, Measurable (fun z ↦ L x y z)) (hg : HasLipApproxMating L g lam rho α)
    (hC5 : HasFiniteOffspringMoments P η κ β) (hEnv : HasFiniteEnvMoments P η lam rho g κ α β)
    (hCrit : IsCriticalNonDegenerate P η g κ) (x : ℝ) :
    Tendsto (fun N : ℕ ↦
        P.real {ω | ((extinctionTime L F M η N ω).toNat : ℝ) ≤ x * (Real.log N) ^ 2})
      atTop (𝓝 (cdf (TauCeti.Probability.levyMeasure 0
        (Var[fun ω ↦ xiFn g κ (η 0 ω); P])⁻¹) x)) := by
  rcases lt_or_ge x 0 with hx | hx
  · rw [TauCeti.Probability.cdf_levyMeasure_eq (inv_pos.mpr hCrit.variance_xi_pos) 0 x,
      ite_eq_left_iff.mpr fun h ↦ absurd hx.le h]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.Ici_mem_atTop 2] with N hN2
    have hneg : x * (Real.log N) ^ 2 < 0 := mul_neg_of_neg_of_pos hx
      (sq_pos_of_pos (Real.log_pos (by exact_mod_cast Nat.lt_of_lt_of_le (by decide : 1 < 2) hN2)))
    rw [show {ω | ((extinctionTime L F M η N ω).toNat : ℝ) ≤ x * (Real.log N) ^ 2} = ∅ by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le hneg (Nat.cast_nonneg _), measureReal_empty]
  · refine (tendsto_measureReal_extinctionTime_le_natCast_floor_cdf_levy
      hP hL hL_meas hg hC5 hEnv hCrit x).congr fun N ↦ ?_
    refine measureReal_congr
      ((ae_extinctionTime_lt_top hP hL hL_meas hg hC5 hEnv hCrit N).mono fun ω hω ↦ ?_)
    simp only [Set.mem_ofPred_eq, ← Nat.le_floor_iff (mul_nonneg hx (sq_nonneg _))]
    have hcast : ((extinctionTime L F M η N ω).toNat : ℕ∞) = extinctionTime L F M η N ω :=
      ENat.natCast_toNat hω.ne
    conv_lhs => rw [← hcast, Nat.cast_le]

/-- Theorem 1 (`theorem:main`) expressed directly via the density `extinctionLimitDensity`:
for every `x : ℝ`,
`P.real {ω | ((extinctionTime L F M η N ω).toNat : ℝ) ≤ x * (Real.log N) ^ 2} →
  ∫ t in Set.Iic x, extinctionLimitDensity (Var[fun ω ↦ xiFn g κ (η 0 ω); P]) t` as `N → ∞`. -/
theorem tendsto_measureReal_extinctionTime_le_integral_extinctionLimitDensity
    (hP : IsBBPRE P η F M κ) (hL : IsSuperadditiveMating L)
    (hL_meas : ∀ x y : ℕ, Measurable (fun z ↦ L x y z)) (hg : HasLipApproxMating L g lam rho α)
    (hC5 : HasFiniteOffspringMoments P η κ β) (hEnv : HasFiniteEnvMoments P η lam rho g κ α β)
    (hCrit : IsCriticalNonDegenerate P η g κ) (x : ℝ) :
    Tendsto (fun N : ℕ ↦
        P.real {ω | ((extinctionTime L F M η N ω).toNat : ℝ) ≤ x * (Real.log N) ^ 2})
      atTop (𝓝 (∫ t in Set.Iic x,
        extinctionLimitDensity (Var[fun ω ↦ xiFn g κ (η 0 ω); P]) t)) := by
  rw [← cdf_levyMeasure_eq_integral_extinctionLimitDensity hCrit.variance_xi_pos x]
  exact tendsto_measureReal_extinctionTime_le_cdf_levy hP hL hL_meas hg hC5 hEnv hCrit x

/-- Theorem 1 (`theorem:main`): for a critical BBPRE satisfying Conditions C1–C7, the scaled
extinction time `scaledExtinctionTime L F M η N` (`τ / ln^2 N`) converges in distribution in
`ProbabilityMeasure ℝ` as `N → ∞` to the Lévy law
`TauCeti.Probability.levyMeasure 0 (Var[fun ω ↦ xiFn g κ (η 0 ω); P])⁻¹` with density
`extinctionLimitDensity (Var[fun ω ↦ xiFn g κ (η 0 ω); P])`. -/
theorem tendsto_scaledExtinctionTime_levyMeasure
    (hP : IsBBPRE P η F M κ) (hL : IsSuperadditiveMating L)
    (hL_meas : ∀ x y : ℕ, Measurable (fun z ↦ L x y z)) (hg : HasLipApproxMating L g lam rho α)
    (hC5 : HasFiniteOffspringMoments P η κ β) (hEnv : HasFiniteEnvMoments P η lam rho g κ α β)
    (hCrit : IsCriticalNonDegenerate P η g κ) :
    Tendsto (β := ProbabilityMeasure ℝ)
      (fun N : ℕ ↦ ⟨P.map (scaledExtinctionTime L F M η N), inferInstance⟩)
      atTop
      (𝓝 ⟨TauCeti.Probability.levyMeasure 0 (Var[fun ω ↦ xiFn g κ (η 0 ω); P])⁻¹,
        TauCeti.Probability.isProbabilityMeasure_levyMeasure
          (inv_pos.mpr hCrit.variance_xi_pos) 0⟩) := by
  let hc := inv_pos.mpr hCrit.variance_xi_pos
  let μlevy : ProbabilityMeasure ℝ :=
    ⟨TauCeti.Probability.levyMeasure 0 (Var[fun ω ↦ xiFn g κ (η 0 ω); P])⁻¹,
      TauCeti.Probability.isProbabilityMeasure_levyMeasure hc 0⟩
  have _ : NullSingletonClass (μlevy : Measure ℝ) := nullSingletonClass_levyMeasure hc
  rw [MeasureTheory.ProbabilityMeasure.tendsto_iff_tendsto_cdf
    (μs := fun N : ℕ ↦ ⟨P.map (scaledExtinctionTime L F M η N), inferInstance⟩) (μ := μlevy)]
  intro x
  refine (tendsto_measureReal_extinctionTime_le_cdf_levy
    hP hL hL_meas hg hC5 hEnv hCrit x).congr' ?_
  filter_upwards [Filter.Ici_mem_atTop 2] with N hN2
  have hsq_pos : 0 < (Real.log N) ^ 2 :=
    sq_pos_of_pos (Real.log_pos (by exact_mod_cast Nat.lt_of_lt_of_le (by decide : 1 < 2) hN2))
  dsimp only [ProbabilityMeasure.coe_mk]
  rw [Measure.cdf_map P (scaledExtinctionTime L F M η N)
    (scaledExtinctionTime_measurable hL_meas hP.measurable_F hP.measurable_M
      hP.measurable_eta N).aemeasurable x]
  congr 1; ext ω
  simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq, scaledExtinctionTime_apply]
  exact (div_le_iff₀ hsq_pos).symm

end BBPREAsymptotics

end Papers.arxiv_2411_07737

end
