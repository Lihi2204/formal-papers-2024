module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin A. Rybakov, "Spectral
   Representation and Simulation of Fractional Brownian Motion", arXiv:2412.12207 (v2),
   https://arxiv.org/abs/2412.12207, DOI: https://doi.org/10.3390/computation13010019. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_12207.Defs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Fractional Integral Operators and Bounded $L^2(\mathbb{T})$ Operators

Establishes the analytic and operator-theoretic foundations of Rybakov's spectral method on
$\mathbb{T} = [0, T]$ (`arXiv:2412.12207v2`, *Computation* 2025, 13(1), 19). All results are
proved under standard Lean axioms.

## Main declarations

* Time-inversion & right-sided Riemann–Liouville operators: `timeInversionOp_involutive`,
  `riemannLiouvilleRightIntegral_congr`, `riemannLiouvilleRightIntegral_of_le`,
  `riemannLiouvilleRightIntegral_zero`, `riemannLiouvilleRightIntegral_const_smul`,
  `riemannLiouvilleRightIntegral_add`, `riemannLiouvilleIntegral_eq_timeInversion_comp`,
  `riemannLiouvilleRightIntegral_eq_timeInversion_comp`, `riemannLiouvilleIntegral_powerFun`.
* Schur/Young $L^2(\mathbb{T})$ integrability, boundedness ($T^\beta / \Gamma(\beta + 1)$),
  and fractional integration by parts: `integrable_rl_kernel_mul_prod`,
  `riemannLiouvilleIntegral_memLp`, `integral_sq_riemannLiouvilleIntegral_le`,
  `riemannLiouvilleRightIntegral_memLp`, `fractional_integration_by_parts`.
* Bundled bounded linear operators on `Lp ℝ 2 (timeMeasure T)`: `timeInversionCLM`,
  `timeInversionCLM_coeFn_ae`, `timeInversionCLM_involutive`, `timeInversionCLM_norm`,
  `timeInversionCLM_isSymmetric`, `fracIntLeftCLM`, `fracIntLeftCLM_coeFn_ae`,
  `fracIntRightCLM`, `fracIntRightCLM_eq_conj`, `fracIntRightCLM_coeFn_ae`, `mulPowerCLM`,
  `mulPowerCLM_coeFn_ae`.
* $L^2$ helpers: `memLp_toNNReal_Ioo`, `fbmCov_memLp_prod`.

## Source correspondence

`Rybakov_arXiv_v2.tex` (`arXiv:2412.12207v2`):
* Section 3 (`\label{secSpBasic}`): `\label{eqDefOperA}`, `\label{eqDefOperM}`,
  `\label{eqDefOperIFracL}`, `\label{eqDefOperIFracR}`.
* Section 6 (`\label{secSpOper}`): `\label{eqFracIntegralForPowerFunc}`,
  `\label{eqOperIFracLRConnection}`, and fractional integration by parts.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped NNReal ENNReal InnerProductSpace

namespace Papers.arxiv_2412_12207

/-! ### Auxiliary integral and measure-preserving helpers -/

section Helpers

private lemma integrableOn_sub_rpow_Ioo {β a b : ℝ} (hβ : 0 < β) (hab : a ≤ b) :
    IntegrableOn (fun τ : ℝ ↦ (b - τ) ^ (β - 1)) (Ioo a b) := by
  have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (β - 1)) volume 0 (b - a) :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have h1 : IntervalIntegrable (fun τ : ℝ ↦ (b - τ) ^ (β - 1)) volume a b := by
    simpa [sub_self] using (h0.comp_sub_left b).symm
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp h1

private lemma integral_sub_rpow_Ioo {β a b : ℝ} (hβ : 0 < β) (hab : a ≤ b) :
    ∫ τ in Ioo a b, (b - τ) ^ (β - 1) = (b - a) ^ β / β := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp [Real.zero_rpow hβ.ne']
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
      intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ (β - 1)) b, sub_self,
      integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hβ.ne', sub_zero]

private lemma integrableOn_rpow_sub_Ioo {β a b : ℝ} (hβ : 0 < β) (hab : a ≤ b) :
    IntegrableOn (fun t : ℝ ↦ (t - a) ^ (β - 1)) (Ioo a b) := by
  have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (β - 1)) volume 0 (b - a) :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have h1 : IntervalIntegrable (fun t : ℝ ↦ (t - a) ^ (β - 1)) volume a b := by
    simpa [sub_self] using h0.comp_sub_right a
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp h1

private lemma integral_rpow_sub_Ioo {β a b : ℝ} (hβ : 0 < β) (hab : a ≤ b) :
    ∫ t in Ioo a b, (t - a) ^ (β - 1) = (b - a) ^ β / β := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp [Real.zero_rpow hβ.ne']
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
      intervalIntegral.integral_comp_sub_right (fun u ↦ u ^ (β - 1)) a, sub_self,
      integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hβ.ne', sub_zero]

private lemma measurePreserving_sub_left_Ioo (T : ℝ) :
    MeasurePreserving (fun t : ℝ ↦ T - t)
      (volume.restrict (Ioo 0 T)) (volume.restrict (Ioo 0 T)) := by
  have hpre : (fun t : ℝ ↦ T - t) ⁻¹' Ioo 0 T = Ioo 0 T := by
    ext t; simp only [mem_preimage, mem_Ioo]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hmp := (Measure.measurePreserving_sub_left volume T).restrict_preimage
    (s := Ioo 0 T) measurableSet_Ioo
  rwa [hpre] at hmp

private lemma measurePreserving_toNNReal_Ioo (T : ℝ≥0) :
    MeasurePreserving Real.toNNReal (volume.restrict (Ioo (0 : ℝ) (T : ℝ))) (timeMeasure T) := by
  refine ⟨measurable_real_toNNReal, ?_⟩
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← map_coe_timeMeasure T,
    Measure.map_map measurable_real_toNNReal NNReal.continuous_coe.measurable]
  have hid : Real.toNNReal ∘ ((↑) : ℝ≥0 → ℝ) = id := funext fun _ ↦ Real.toNNReal_coe
  rw [hid, Measure.map_id]

private lemma ae_le_timeMeasure (T : ℝ≥0) : ∀ᵐ t ∂(timeMeasure T), t ≤ T := by
  have hm : MeasurableSet {t : ℝ≥0 | ¬ t ≤ T} :=
    (measurableSet_le measurable_id measurable_const).compl
  rw [ae_iff, timeMeasure_apply T hm]
  have h : {t : ℝ≥0 | ¬ t ≤ T} ∩ Ioc 0 T = ∅ := by
    ext t; simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioc, mem_empty_iff_false, iff_false]
    rintro ⟨h1, _, h2⟩; exact h1 h2
  rw [h, image_empty, measure_empty]

/-- Pulling an element `φ : Lp ℝ 2 (timeMeasure T)` back via `Real.toNNReal` lies in
$L^2((0, T))$. -/
theorem memLp_toNNReal_Ioo {T : ℝ≥0} (φ : Lp ℝ 2 (timeMeasure T)) :
    MemLp (fun t : ℝ ↦ φ t.toNNReal) 2 (volume.restrict (Ioo (0 : ℝ) (T : ℝ))) :=
  (Lp.memLp φ).comp_measurePreserving (measurePreserving_toNNReal_Ioo T)

private lemma norm_sq_Lp_timeMeasure {T : ℝ≥0} (φ : Lp ℝ 2 (timeMeasure T)) :
    ‖φ‖ ^ 2 = ∫ t in Ioo (0 : ℝ) (T : ℝ), (φ t.toNNReal) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, integral_timeMeasure_toNNReal]
  refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, sq]

/-- The fractional Brownian motion covariance function $R_H$ belongs to
$L^2([0, T]^2)$ for all $H > 0$. -/
theorem fbmCov_memLp_prod (T : ℝ≥0) {H : ℝ} (hH : 0 < H) :
    MemLp (fun p : ℝ≥0 × ℝ≥0 ↦ fbmCov H p.1 p.2) 2 ((timeMeasure T).prod (timeMeasure T)) := by
  have h2H : 0 < 2 * H := by positivity
  have hcont : Continuous (fun p : ℝ≥0 × ℝ≥0 ↦ fbmCov H p.1 p.2) := by
    have h1 : Continuous (fun p : ℝ≥0 × ℝ≥0 ↦ (p.1 : ℝ) ^ (2 * H)) :=
      (NNReal.continuous_coe.comp continuous_fst).rpow_const fun _ ↦ Or.inr h2H.le
    have h2 : Continuous (fun p : ℝ≥0 × ℝ≥0 ↦ (p.2 : ℝ) ^ (2 * H)) :=
      (NNReal.continuous_coe.comp continuous_snd).rpow_const fun _ ↦ Or.inr h2H.le
    have h3 : Continuous (fun p : ℝ≥0 × ℝ≥0 ↦ |(p.2 : ℝ) - (p.1 : ℝ)| ^ (2 * H)) :=
      ((NNReal.continuous_coe.comp continuous_snd).sub
        (NNReal.continuous_coe.comp continuous_fst)).abs.rpow_const fun _ ↦ Or.inr h2H.le
    have hmul : Continuous (fun p : ℝ≥0 × ℝ≥0 ↦
        (1 / 2 : ℝ) * ((p.1 : ℝ) ^ (2 * H) + (p.2 : ℝ) ^ (2 * H) -
          |(p.2 : ℝ) - (p.1 : ℝ)| ^ (2 * H))) :=
      continuous_const.mul ((h1.add h2).sub h3)
    simpa only [fbmCov_def] using hmul
  refine (memLp_const ((3 / 2 : ℝ) * (T : ℝ) ^ (2 * H))).mono' hcont.aestronglyMeasurable ?_
  have hfst : ∀ᵐ p : ℝ≥0 × ℝ≥0 ∂((timeMeasure T).prod (timeMeasure T)), p.1 ≤ T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_le_timeMeasure T)
  have hsnd : ∀ᵐ p : ℝ≥0 × ℝ≥0 ∂((timeMeasure T).prod (timeMeasure T)), p.2 ≤ T :=
    Measure.quasiMeasurePreserving_snd.ae (ae_le_timeMeasure T)
  filter_upwards [hfst, hsnd] with p hp1 hp2
  have h1 : (p.1 : ℝ) ^ (2 * H) ≤ (T : ℝ) ^ (2 * H) :=
    Real.rpow_le_rpow p.1.coe_nonneg (NNReal.coe_le_coe.mpr hp1) h2H.le
  have h2 : (p.2 : ℝ) ^ (2 * H) ≤ (T : ℝ) ^ (2 * H) :=
    Real.rpow_le_rpow p.2.coe_nonneg (NNReal.coe_le_coe.mpr hp2) h2H.le
  have h3 : |(p.2 : ℝ) - (p.1 : ℝ)| ^ (2 * H) ≤ (T : ℝ) ^ (2 * H) := by
    refine Real.rpow_le_rpow (abs_nonneg _) ?_ h2H.le
    rw [abs_le]
    constructor <;> linarith [p.1.coe_nonneg, p.2.coe_nonneg,
      NNReal.coe_le_coe.mpr hp1, NNReal.coe_le_coe.mpr hp2]
  rw [fbmCov_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have habs : |(p.1 : ℝ) ^ (2 * H) + (p.2 : ℝ) ^ (2 * H) - |(p.2 : ℝ) - (p.1 : ℝ)| ^ (2 * H)| ≤
      (p.1 : ℝ) ^ (2 * H) + (p.2 : ℝ) ^ (2 * H) + |(p.2 : ℝ) - (p.1 : ℝ)| ^ (2 * H) := by
    have hn1 : 0 ≤ (p.1 : ℝ) ^ (2 * H) := Real.rpow_nonneg p.1.coe_nonneg _
    have hn2 : 0 ≤ (p.2 : ℝ) ^ (2 * H) := Real.rpow_nonneg p.2.coe_nonneg _
    have hn3 : 0 ≤ |(p.2 : ℝ) - (p.1 : ℝ)| ^ (2 * H) := Real.rpow_nonneg (abs_nonneg _) _
    rw [abs_le]; constructor <;> linarith
  linarith

private lemma measurable_rl_kernel (β : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ if p.2 < p.1 then (p.1 - p.2) ^ (β - 1) else 0) :=
  Measurable.ite (isOpen_lt continuous_snd continuous_fst).measurableSet
    ((measurable_fst.sub measurable_snd).pow_const _) measurable_const

end Helpers

/-! ### Right-sided Riemann–Liouville integral, time-inversion conjugation, and power rule -/

section RightFractionalIntegral

/-- The time-inversion operator `timeInversionOp T` is an involution. -/
theorem timeInversionOp_involutive (T : ℝ) (φ : ℝ → ℝ) :
    timeInversionOp T (timeInversionOp T φ) = φ := by
  ext t; simp [timeInversionOp_apply]

/-- `riemannLiouvilleRightIntegral β T φ t` depends only on the values of `φ` on `Ioo t T`. -/
theorem riemannLiouvilleRightIntegral_congr {β T t : ℝ} {φ ψ : ℝ → ℝ} (h : EqOn φ ψ (Ioo t T)) :
    riemannLiouvilleRightIntegral β T φ t = riemannLiouvilleRightIntegral β T ψ t := by
  rw [riemannLiouvilleRightIntegral_def, riemannLiouvilleRightIntegral_def]
  exact setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ by rw [h hτ]

/-- Whenever `T ≤ t`, `riemannLiouvilleRightIntegral β T φ t = 0`. -/
theorem riemannLiouvilleRightIntegral_of_le {β T t : ℝ} (h : T ≤ t) (φ : ℝ → ℝ) :
    riemannLiouvilleRightIntegral β T φ t = 0 := by
  rw [riemannLiouvilleRightIntegral_def, Ioo_eq_empty_of_le h, setIntegral_empty]

/-- `riemannLiouvilleRightIntegral` maps the zero function to `0`. -/
@[simp]
theorem riemannLiouvilleRightIntegral_zero (β T t : ℝ) :
    riemannLiouvilleRightIntegral β T 0 t = 0 := by
  simp [riemannLiouvilleRightIntegral_def]

/-- `riemannLiouvilleRightIntegral` commutes with scalar multiplication. -/
@[simp]
theorem riemannLiouvilleRightIntegral_const_smul (β T c : ℝ) (φ : ℝ → ℝ) (t : ℝ) :
    riemannLiouvilleRightIntegral β T (c • φ) t =
      c * riemannLiouvilleRightIntegral β T φ t := by
  rw [riemannLiouvilleRightIntegral_def, riemannLiouvilleRightIntegral_def, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- Additivity of `riemannLiouvilleRightIntegral` on integrable functions. -/
theorem riemannLiouvilleRightIntegral_add {β T t : ℝ} {φ ψ : ℝ → ℝ}
    (hφ : IntegrableOn (fun τ ↦ ((τ - t) ^ (β - 1) / Real.Gamma β) * φ τ) (Ioo t T))
    (hψ : IntegrableOn (fun τ ↦ ((τ - t) ^ (β - 1) / Real.Gamma β) * ψ τ) (Ioo t T)) :
    riemannLiouvilleRightIntegral β T (φ + ψ) t =
      riemannLiouvilleRightIntegral β T φ t + riemannLiouvilleRightIntegral β T ψ t := by
  simp only [riemannLiouvilleRightIntegral_def, Pi.add_apply, mul_add]
  exact integral_add hφ hψ

/-- **Time-inversion conjugation** (`eqOperIFracLRConnection`):
$\mathcal{J}_{0+}^\beta = \mathcal{M} \circ \mathcal{J}_{T-}^\beta \circ \mathcal{M}$. -/
theorem riemannLiouvilleIntegral_eq_timeInversion_comp {β T t : ℝ} (φ : ℝ → ℝ) :
    riemannLiouvilleIntegral β 0 φ t =
      timeInversionOp T (riemannLiouvilleRightIntegral β T (timeInversionOp T φ)) t := by
  rcases le_or_gt t 0 with ht | ht
  · rw [riemannLiouvilleIntegral_of_le ht, timeInversionOp_apply,
      riemannLiouvilleRightIntegral_of_le (by linarith)]
  · rw [riemannLiouvilleIntegral_def, timeInversionOp_apply, riemannLiouvilleRightIntegral_def,
      ← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le ht.le,
      ← intervalIntegral.integral_of_le (by linarith : T - t ≤ T)]
    simp_rw [smul_eq_mul]
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun τ ↦ ((t - τ) ^ (β - 1) / Real.Gamma β) * φ τ) T (a := T - t) (b := T)
    simp only [sub_self, sub_sub_cancel] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    simp only [timeInversionOp_apply]
    rw [show t - (T - u) = u - (T - t) by ring]

/-- Symmetric time-inversion conjugation:
$\mathcal{J}_{T-}^\beta = \mathcal{M} \circ \mathcal{J}_{0+}^\beta \circ \mathcal{M}$. -/
theorem riemannLiouvilleRightIntegral_eq_timeInversion_comp {β T t : ℝ} (φ : ℝ → ℝ) :
    riemannLiouvilleRightIntegral β T φ t =
      timeInversionOp T (riemannLiouvilleIntegral β 0 (timeInversionOp T φ)) t := by
  have h := riemannLiouvilleIntegral_eq_timeInversion_comp (β := β) (T := T) (t := T - t)
    (timeInversionOp T φ)
  rw [timeInversionOp_involutive] at h
  simpa [timeInversionOp_apply] using h.symm

/-- **Action of left-sided Riemann–Liouville integral on power functions**
(`eqFracIntegralForPowerFunc`):
$(\mathcal{J}_{0+}^\beta f_\alpha)(t) = \frac{\Gamma(\alpha + 1)}{\Gamma(\alpha + \beta + 1)}
t^{\alpha + \beta}$. -/
theorem riemannLiouvilleIntegral_powerFun {β α t : ℝ} (hβ : 0 < β) (hα : -1 < α) (ht : 0 < t) :
    riemannLiouvilleIntegral β 0 (powerFun α) t =
      Real.Gamma (α + 1) / Real.Gamma (α + β + 1) * t ^ (α + β) := by
  have h := MeasureTheory.riemannLiouvilleIntegral_sub_rpow (α := β) (β := α) (a := 0) (x := t)
    hβ hα ht
  simp only [sub_zero] at h
  rw [powerFun_def, h, add_comm β α]

end RightFractionalIntegral

/-! ### Schur/Young $L^2$ integrability, boundedness, and fractional integration by parts -/

section L2FractionalBounds

private lemma integrable_rl_kernel_mul_sq_fst {β T : ℝ} (hβ : 0 < β) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioo 0 T))) :
    Integrable
      (fun p : ℝ × ℝ ↦ (if p.2 < p.1 then (p.1 - p.2) ^ (β - 1) else 0) * (f p.1) ^ 2)
      ((volume.restrict (Ioo 0 T)).prod (volume.restrict (Ioo 0 T))) := by
  set μ : Measure ℝ := volume.restrict (Ioo 0 T)
  have hK := measurable_rl_kernel β
  have hmeas : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ (if p.2 < p.1 then (p.1 - p.2) ^ (β - 1) else 0) * (f p.1) ^ 2)
      (μ.prod μ) :=
    hK.aestronglyMeasurable.mul ((hf.aestronglyMeasurable.comp_fst).pow 2)
  rw [integrable_prod_iff hmeas]
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hsub : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo_right ht.2.le
    have hint : Integrable ((Ioo 0 t).indicator fun τ ↦ (t - τ) ^ (β - 1) * (f t) ^ 2) μ := by
      rw [integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
        Measure.restrict_restrict_of_subset hsub]
      exact (integrableOn_sub_rpow_Ioo hβ ht.1.le).mul_const _
    refine hint.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    by_cases hτt : τ < t
    · simp [indicator_of_mem (show τ ∈ Ioo 0 t from ⟨hτ.1, hτt⟩), hτt]
    · simp [hτt]
  · refine ((hf.integrable_sq).const_mul (T ^ β / β)).mono'
      hmeas.norm.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hsub : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo_right ht.2.le
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have heq : ∫ τ, ‖(if τ < t then (t - τ) ^ (β - 1) else 0) * (f t) ^ 2‖ ∂μ =
        (t ^ β / β) * (f t) ^ 2 := by
      have h1 : ∫ τ, ‖(if τ < t then (t - τ) ^ (β - 1) else 0) * (f t) ^ 2‖ ∂μ =
          ∫ τ, (Ioo 0 t).indicator (fun τ ↦ (t - τ) ^ (β - 1) * (f t) ^ 2) τ ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
        by_cases hτt : τ < t
        · have hpos : 0 < (t - τ) ^ (β - 1) := Real.rpow_pos_of_pos (sub_pos.mpr hτt) _
          simp [hτt, indicator_of_mem (show τ ∈ Ioo 0 t from ⟨hτ.1, hτt⟩),
            Real.norm_of_nonneg (mul_nonneg hpos.le (sq_nonneg _))]
        · simp [hτt]
      rw [h1, integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub,
        integral_mul_const, integral_sub_rpow_Ioo hβ ht.1.le, sub_zero]
    rw [heq]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (Real.rpow_le_rpow ht.1.le ht.2.le hβ.le) hβ.le) (sq_nonneg _)

private lemma integrable_rl_kernel_mul_sq_snd {β T : ℝ} (hβ : 0 < β) {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Ioo 0 T))) :
    Integrable
      (fun p : ℝ × ℝ ↦ (if p.2 < p.1 then (p.1 - p.2) ^ (β - 1) else 0) * (g p.2) ^ 2)
      ((volume.restrict (Ioo 0 T)).prod (volume.restrict (Ioo 0 T))) := by
  set μ : Measure ℝ := volume.restrict (Ioo 0 T)
  have hK := measurable_rl_kernel β
  have hmeas : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ (if p.2 < p.1 then (p.1 - p.2) ^ (β - 1) else 0) * (g p.2) ^ 2)
      (μ.prod μ) :=
    hK.aestronglyMeasurable.mul ((hg.aestronglyMeasurable.comp_snd).pow 2)
  rw [integrable_prod_iff' hmeas]
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    have hsub : Ioo τ T ⊆ Ioo 0 T := Ioo_subset_Ioo_left hτ.1.le
    have hint : Integrable ((Ioo τ T).indicator fun t ↦ (t - τ) ^ (β - 1) * (g τ) ^ 2) μ := by
      rw [integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
        Measure.restrict_restrict_of_subset hsub]
      exact (integrableOn_rpow_sub_Ioo hβ hτ.2.le).mul_const _
    refine hint.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    by_cases hτt : τ < t
    · simp [indicator_of_mem (show t ∈ Ioo τ T from ⟨hτt, ht.2⟩), hτt]
    · simp [hτt]
  · refine ((hg.integrable_sq).const_mul (T ^ β / β)).mono'
      (hmeas.norm.comp_measurePreserving Measure.measurePreserving_swap).integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    have hsub : Ioo τ T ⊆ Ioo 0 T := Ioo_subset_Ioo_left hτ.1.le
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have heq : ∫ t, ‖(if τ < t then (t - τ) ^ (β - 1) else 0) * (g τ) ^ 2‖ ∂μ =
        ((T - τ) ^ β / β) * (g τ) ^ 2 := by
      have h1 : ∫ t, ‖(if τ < t then (t - τ) ^ (β - 1) else 0) * (g τ) ^ 2‖ ∂μ =
          ∫ t, (Ioo τ T).indicator (fun t ↦ (t - τ) ^ (β - 1) * (g τ) ^ 2) t ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        by_cases hτt : τ < t
        · have hpos : 0 < (t - τ) ^ (β - 1) := Real.rpow_pos_of_pos (sub_pos.mpr hτt) _
          simp [hτt, indicator_of_mem (show t ∈ Ioo τ T from ⟨hτt, ht.2⟩),
            Real.norm_of_nonneg (mul_nonneg hpos.le (sq_nonneg _))]
        · simp [hτt]
      rw [h1, integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub,
        integral_mul_const, integral_rpow_sub_Ioo hβ hτ.2.le]
    rw [heq]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right
        (Real.rpow_le_rpow (sub_nonneg.mpr hτ.2.le) (by linarith [hτ.1]) hβ.le) hβ.le) (sq_nonneg _)

/-- **Product-space $L^1$ integrability** of the Riemann–Liouville kernel against two $L^2(0, T)$
functions via Schur's test ($2|ab| \le a^2 + b^2$). -/
theorem integrable_rl_kernel_mul_prod {β T : ℝ} (hβ : 0 < β) {f g : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioo 0 T)))
    (hg : MemLp g 2 (volume.restrict (Ioo 0 T))) :
    IntegrableOn
      (fun p : ℝ × ℝ ↦ (if p.2 < p.1 then (p.1 - p.2) ^ (β - 1) else 0) * f p.1 * g p.2)
      (Ioo 0 T ×ˢ Ioo 0 T) := by
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
  set μ : Measure ℝ := volume.restrict (Ioo 0 T)
  have hK := measurable_rl_kernel β
  have hmeas : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ (if p.2 < p.1 then (p.1 - p.2) ^ (β - 1) else 0) * f p.1 * g p.2)
      (μ.prod μ) :=
    (hK.aestronglyMeasurable.mul hf.aestronglyMeasurable.comp_fst).mul
      hg.aestronglyMeasurable.comp_snd
  have hdom := ((integrable_rl_kernel_mul_sq_fst hβ hf).add
    (integrable_rl_kernel_mul_sq_snd hβ hg)).div_const 2
  refine hdom.mono' hmeas (.of_forall fun p ↦ ?_)
  set K := if p.2 < p.1 then (p.1 - p.2) ^ (β - 1) else 0
  have hK_nn : 0 ≤ K := by
    by_cases h : p.2 < p.1
    · simp only [K, h, ↓reduceIte]; exact (Real.rpow_pos_of_pos (sub_pos.mpr h) _).le
    · simp [K, h]
  rw [Real.norm_eq_abs, mul_assoc, abs_mul, abs_of_nonneg hK_nn]
  have hab : |f p.1 * g p.2| ≤ ((f p.1) ^ 2 + (g p.2) ^ 2) / 2 := by
    rcases le_total 0 (f p.1 * g p.2) with h | h
    · rw [abs_of_nonneg h]; nlinarith [sq_nonneg (f p.1 - g p.2)]
    · rw [abs_of_nonpos h]; nlinarith [sq_nonneg (f p.1 + g p.2)]
  calc K * |f p.1 * g p.2|
      ≤ K * (((f p.1) ^ 2 + (g p.2) ^ 2) / 2) := mul_le_mul_of_nonneg_left hab hK_nn
    _ = (K * (f p.1) ^ 2 + K * (g p.2) ^ 2) / 2 := by ring

private lemma riemannLiouvilleIntegral_aestronglyMeasurable {β T : ℝ} {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioo 0 T))) :
    AEStronglyMeasurable (riemannLiouvilleIntegral β 0 f) (volume.restrict (Ioo 0 T)) := by
  set μ : Measure ℝ := volume.restrict (Ioo 0 T)
  have hS : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} :=
    (isOpen_lt continuous_snd continuous_fst).measurableSet
  have hK : Measurable
      (fun p : ℝ × ℝ ↦ if p.2 < p.1 then (p.1 - p.2) ^ (β - 1) / Real.Gamma β else 0) :=
    Measurable.ite hS (((measurable_fst.sub measurable_snd).pow_const _).div_const _)
      measurable_const
  refine (hK.aestronglyMeasurable.mul hf.aestronglyMeasurable.comp_snd).integral_prod_right'.congr
    ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hsub : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo_right ht.2.le
  rw [riemannLiouvilleIntegral_def]
  dsimp only [Pi.mul_apply]
  have h1 : ∫ τ, (if τ < t then (t - τ) ^ (β - 1) / Real.Gamma β else 0) * f τ ∂μ =
      ∫ τ, (Ioo 0 t).indicator (fun τ ↦ ((t - τ) ^ (β - 1) / Real.Gamma β) * f τ) τ ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    by_cases hτt : τ < t
    · simp [hτt, indicator_of_mem (show τ ∈ Ioo 0 t from ⟨hτ.1, hτt⟩)]
    · simp [hτt]
  rw [h1, integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub]
  simp only [smul_eq_mul]

private lemma riemannLiouvilleIntegral_sq_ae_le {β T : ℝ} (hβ : 0 < β) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioo 0 T))) :
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      (riemannLiouvilleIntegral β 0 f t) ^ 2 ≤
        (T ^ β / (β * (Real.Gamma β) ^ 2)) *
          ∫ τ, (if τ < t then (t - τ) ^ (β - 1) else 0) * (f τ) ^ 2
            ∂(volume.restrict (Ioo 0 T)) := by
  set μ : Measure ℝ := volume.restrict (Ioo 0 T)
  have hint_prod := integrable_rl_kernel_mul_sq_snd hβ hf
  have hslice := (integrable_prod_iff hint_prod.aestronglyMeasurable).mp hint_prod |>.1
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hslice] with t ht ht_int
  have hsub : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo_right ht.2.le
  have hA_congr : (fun τ ↦ (if τ < t then (t - τ) ^ (β - 1) else 0) * (f τ) ^ 2) =ᵐ[μ]
      (Ioo 0 t).indicator (fun τ ↦ (t - τ) ^ (β - 1) * (f τ) ^ 2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    by_cases hτt : τ < t
    · simp [hτt, indicator_of_mem (show τ ∈ Ioo 0 t from ⟨hτ.1, hτt⟩)]
    · simp [hτt]
  have hA_eq : ∫ τ, (if τ < t then (t - τ) ^ (β - 1) else 0) * (f τ) ^ 2 ∂μ =
      ∫ τ in Ioo 0 t, (t - τ) ^ (β - 1) * (f τ) ^ 2 := by
    rw [integral_congr_ae hA_congr, integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict_of_subset hsub]
  have hA_int : IntegrableOn (fun τ ↦ (t - τ) ^ (β - 1) * (f τ) ^ 2) (Ioo 0 t) := by
    have h1 := ht_int.congr hA_congr
    rwa [integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
      Measure.restrict_restrict_of_subset hsub] at h1
  have hW_int : IntegrableOn (fun τ ↦ (t - τ) ^ (β - 1)) (Ioo 0 t) :=
    integrableOn_sub_rpow_Ioo hβ ht.1.le
  have hB_int : IntegrableOn (fun τ ↦ (t - τ) ^ (β - 1) * f τ) (Ioo 0 t) := by
    have hfm := hf.aestronglyMeasurable.mono_measure (Measure.restrict_mono hsub le_rfl)
    have hwm : Measurable (fun τ : ℝ ↦ (t - τ) ^ (β - 1)) :=
      (measurable_const.sub measurable_id).pow_const _
    refine ((hA_int.add hW_int).div_const 2).mono' (hwm.aestronglyMeasurable.mul hfm) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    have hw : 0 ≤ (t - τ) ^ (β - 1) := (Real.rpow_pos_of_pos (sub_pos.mpr hτ.2) _).le
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw]
    have hle : |f τ| ≤ ((f τ) ^ 2 + 1) / 2 := by
      rcases le_total 0 (f τ) with h | h
      · rw [abs_of_nonneg h]; nlinarith [sq_nonneg (f τ - 1)]
      · rw [abs_of_nonpos h]; nlinarith [sq_nonneg (f τ + 1)]
    calc (t - τ) ^ (β - 1) * |f τ|
        ≤ (t - τ) ^ (β - 1) * (((f τ) ^ 2 + 1) / 2) := mul_le_mul_of_nonneg_left hle hw
      _ = ((t - τ) ^ (β - 1) * (f τ) ^ 2 + (t - τ) ^ (β - 1)) / 2 := by ring
  set A := ∫ τ in Ioo 0 t, (t - τ) ^ (β - 1) * (f τ) ^ 2
  set B := ∫ τ in Ioo 0 t, (t - τ) ^ (β - 1) * f τ
  set W := ∫ τ in Ioo 0 t, (t - τ) ^ (β - 1)
  have hW_val : W = t ^ β / β := by
    simpa only [W, sub_zero] using integral_sub_rpow_Ioo hβ ht.1.le
  have hW_pos : 0 < W := by rw [hW_val]; exact div_pos (Real.rpow_pos_of_pos ht.1 β) hβ
  have hCS : B ^ 2 ≤ W * A := by
    set c := B / W
    have hquad_nn : 0 ≤ ∫ τ in Ioo 0 t, (t - τ) ^ (β - 1) * (f τ - c) ^ 2 :=
      setIntegral_nonneg measurableSet_Ioo fun τ hτ ↦
        mul_nonneg (Real.rpow_pos_of_pos (sub_pos.mpr hτ.2) _).le (sq_nonneg _)
    have hexpand :
        ∫ τ in Ioo 0 t, (t - τ) ^ (β - 1) * (f τ - c) ^ 2 = A - 2 * c * B + c ^ 2 * W := by
      have hcongr : EqOn (fun τ ↦ (t - τ) ^ (β - 1) * (f τ - c) ^ 2)
          (fun τ ↦ (t - τ) ^ (β - 1) * (f τ) ^ 2 - (2 * c) * ((t - τ) ^ (β - 1) * f τ) +
            c ^ 2 * (t - τ) ^ (β - 1)) (Ioo 0 t) := fun τ _ ↦ by ring
      have hAB : IntegrableOn
          (fun τ ↦ (t - τ) ^ (β - 1) * (f τ) ^ 2 - (2 * c) * ((t - τ) ^ (β - 1) * f τ))
          (Ioo 0 t) :=
        hA_int.sub (hB_int.const_mul (2 * c))
      rw [setIntegral_congr_fun measurableSet_Ioo hcongr,
        integral_add hAB (hW_int.const_mul (c ^ 2)),
        integral_sub hA_int (hB_int.const_mul (2 * c)), integral_const_mul, integral_const_mul]
    have hsimp : A - 2 * c * B + c ^ 2 * W = A - B ^ 2 / W := by
      simp only [c]; field_simp [hW_pos.ne']; ring
    have h0 : 0 ≤ A - B ^ 2 / W := by linarith [hquad_nn, hexpand, hsimp]
    exact (div_le_iff₀ hW_pos).mp (by linarith) |>.trans_eq (mul_comm A W)
  have hRL : riemannLiouvilleIntegral β 0 f t = B / Real.Gamma β := by
    rw [riemannLiouvilleIntegral_def, ← integral_div]
    refine setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
    rw [smul_eq_mul]; ring
  have hA_nn : 0 ≤ A := setIntegral_nonneg measurableSet_Ioo fun τ hτ ↦
    mul_nonneg (Real.rpow_pos_of_pos (sub_pos.mpr hτ.2) _).le (sq_nonneg _)
  rw [hRL, div_pow, hA_eq]
  calc B ^ 2 / (Real.Gamma β) ^ 2
      ≤ (W * A) / (Real.Gamma β) ^ 2 := div_le_div_of_nonneg_right hCS (sq_nonneg _)
    _ = (t ^ β / (β * (Real.Gamma β) ^ 2)) * A := by rw [hW_val]; ring
    _ ≤ (T ^ β / (β * (Real.Gamma β) ^ 2)) * A := by
        gcongr
        · exact ht.1.le
        · exact ht.2.le

/-- **Boundedness in $L^2(0, T)$** of the left-sided Riemann–Liouville fractional integral. -/
theorem riemannLiouvilleIntegral_memLp {β T : ℝ} (hβ : 0 < β) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioo 0 T))) :
    MemLp (riemannLiouvilleIntegral β 0 f) 2 (volume.restrict (Ioo 0 T)) := by
  rw [memLp_two_iff_integrable_sq (riemannLiouvilleIntegral_aestronglyMeasurable hf)]
  have hdom : Integrable
      (fun t ↦ (T ^ β / (β * (Real.Gamma β) ^ 2)) *
        ∫ τ, (if τ < t then (t - τ) ^ (β - 1) else 0) * (f τ) ^ 2
          ∂(volume.restrict (Ioo 0 T))) (volume.restrict (Ioo 0 T)) :=
    ((integrable_rl_kernel_mul_sq_snd hβ hf).integral_prod_left).const_mul _
  refine hdom.mono' ((riemannLiouvilleIntegral_aestronglyMeasurable hf).pow 2) ?_
  filter_upwards [riemannLiouvilleIntegral_sq_ae_le hβ hf] with t ht
  rw [Real.norm_of_nonneg (sq_nonneg _)]; exact ht

/-- **Quantitative $L^2(0, T)$ norm bound** for the left-sided Riemann–Liouville fractional
integral:
$\|\mathcal{J}_{0+}^\beta f\|_{L^2(0, T)}^2 \le (T^\beta / \Gamma(\beta + 1))^2
\|f\|_{L^2(0, T)}^2$. -/
theorem integral_sq_riemannLiouvilleIntegral_le {β T : ℝ} (hβ : 0 < β) (hT : 0 < T) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioo 0 T))) :
    ∫ t in Ioo 0 T, (riemannLiouvilleIntegral β 0 f t) ^ 2 ≤
      (T ^ β / Real.Gamma (β + 1)) ^ 2 * ∫ τ in Ioo 0 T, (f τ) ^ 2 := by
  set μ : Measure ℝ := volume.restrict (Ioo 0 T)
  have hG : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ
  have hint_prod := integrable_rl_kernel_mul_sq_snd hβ hf
  have hdom_int : Integrable
      (fun t ↦ (T ^ β / (β * (Real.Gamma β) ^ 2)) *
        ∫ τ, (if τ < t then (t - τ) ^ (β - 1) else 0) * (f τ) ^ 2 ∂μ) μ :=
    (hint_prod.integral_prod_left).const_mul _
  have hstep1 : ∫ t, (riemannLiouvilleIntegral β 0 f t) ^ 2 ∂μ ≤
      (T ^ β / (β * (Real.Gamma β) ^ 2)) *
        ∫ t, ∫ τ, (if τ < t then (t - τ) ^ (β - 1) else 0) * (f τ) ^ 2 ∂μ ∂μ := by
    rw [← integral_const_mul]
    exact integral_mono_ae (riemannLiouvilleIntegral_memLp hβ hf).integrable_sq hdom_int
      (riemannLiouvilleIntegral_sq_ae_le hβ hf)
  have hfub : ∫ t, ∫ τ, (if τ < t then (t - τ) ^ (β - 1) else 0) * (f τ) ^ 2 ∂μ ∂μ =
      ∫ τ, ((T - τ) ^ β / β) * (f τ) ^ 2 ∂μ := by
    rw [integral_integral_swap hint_prod]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    have hsub : Ioo τ T ⊆ Ioo 0 T := Ioo_subset_Ioo_left hτ.1.le
    have h1 : ∫ t, (if τ < t then (t - τ) ^ (β - 1) else 0) * (f τ) ^ 2 ∂μ =
        ∫ t, (Ioo τ T).indicator (fun t ↦ (t - τ) ^ (β - 1) * (f τ) ^ 2) t ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      by_cases hτt : τ < t
      · simp [hτt, indicator_of_mem (show t ∈ Ioo τ T from ⟨hτt, ht.2⟩)]
      · simp [hτt]
    rw [h1, integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub,
      integral_mul_const, integral_rpow_sub_Ioo hβ hτ.2.le]
  have hstep2 : ∫ τ, ((T - τ) ^ β / β) * (f τ) ^ 2 ∂μ ≤ (T ^ β / β) * ∫ τ, (f τ) ^ 2 ∂μ := by
    rw [← integral_const_mul]
    have hmeas_lhs : AEStronglyMeasurable (fun τ ↦ ((T - τ) ^ β / β) * (f τ) ^ 2) μ :=
      ((((measurable_const.sub measurable_id).pow_const β).div_const β).aestronglyMeasurable).mul
        (hf.aestronglyMeasurable.pow 2)
    have hbound : ∀ᵐ τ ∂μ, ((T - τ) ^ β / β) * (f τ) ^ 2 ≤ (T ^ β / β) * (f τ) ^ 2 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right
          (Real.rpow_le_rpow (sub_nonneg.mpr hτ.2.le) (by linarith [hτ.1]) hβ.le) hβ.le)
        (sq_nonneg _)
    have hint_lhs : Integrable (fun τ ↦ ((T - τ) ^ β / β) * (f τ) ^ 2) μ := by
      refine (hf.integrable_sq.const_mul (T ^ β / β)).mono' hmeas_lhs ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hbound] with τ hτ hle
      rw [Real.norm_of_nonneg (mul_nonneg
        (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hτ.2.le) β) hβ.le) (sq_nonneg _))]
      exact hle
    exact integral_mono_ae hint_lhs (hf.integrable_sq.const_mul _) hbound
  calc ∫ t, (riemannLiouvilleIntegral β 0 f t) ^ 2 ∂μ
      ≤ (T ^ β / (β * (Real.Gamma β) ^ 2)) * ((T ^ β / β) * ∫ τ, (f τ) ^ 2 ∂μ) := by
        refine hstep1.trans ?_; rw [hfub]; exact mul_le_mul_of_nonneg_left hstep2 (by positivity)
    _ = (T ^ β / Real.Gamma (β + 1)) ^ 2 * ∫ τ, (f τ) ^ 2 ∂μ := by
        rw [Real.Gamma_add_one hβ.ne']; field_simp [hβ.ne', hG.ne']

/-- **Boundedness in $L^2(0, T)$** of the right-sided Riemann–Liouville fractional integral. -/
theorem riemannLiouvilleRightIntegral_memLp {β T : ℝ} (hβ : 0 < β) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioo 0 T))) :
    MemLp (riemannLiouvilleRightIntegral β T f) 2 (volume.restrict (Ioo 0 T)) := by
  have hmp := measurePreserving_sub_left_Ioo T
  have heq : riemannLiouvilleRightIntegral β T f =
      (riemannLiouvilleIntegral β 0 (f ∘ fun t ↦ T - t)) ∘ (fun t ↦ T - t) := by
    ext t
    have h := riemannLiouvilleRightIntegral_eq_timeInversion_comp (β := β) (T := T) (t := t) f
    rw [timeInversionOp_apply, timeInversionOp_def] at h
    exact h
  rw [heq]
  exact (riemannLiouvilleIntegral_memLp hβ (hf.comp_measurePreserving hmp)).comp_measurePreserving
    hmp

/-- **Fractional integration by parts** on $L^2(0, T)$:
$\int_0^T f(t)\,(\mathcal{J}_{T-}^\beta g)(t)\,dt =
\int_0^T g(t)\,(\mathcal{J}_{0+}^\beta f)(t)\,dt$. -/
theorem fractional_integration_by_parts {β T : ℝ} (hβ : 0 < β) {f g : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioo 0 T)))
    (hg : MemLp g 2 (volume.restrict (Ioo 0 T))) :
    ∫ t in Ioo 0 T, f t * riemannLiouvilleRightIntegral β T g t =
      ∫ t in Ioo 0 T, g t * riemannLiouvilleIntegral β 0 f t := by
  set μ : Measure ℝ := volume.restrict (Ioo 0 T)
  have hint : Integrable
      (fun p : ℝ × ℝ ↦ (if p.2 < p.1 then (p.1 - p.2) ^ (β - 1) else 0) * g p.1 * f p.2)
      (μ.prod μ) := by
    have h := integrable_rl_kernel_mul_prod hβ hg hf
    rwa [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h
  have hlhs : ∫ t in Ioo 0 T, f t * riemannLiouvilleRightIntegral β T g t =
      (Real.Gamma β)⁻¹ *
        ∫ t, ∫ τ, (if t < τ then (τ - t) ^ (β - 1) else 0) * g τ * f t ∂μ ∂μ := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hsub : Ioo t T ⊆ Ioo 0 T := Ioo_subset_Ioo_left ht.1.le
    rw [riemannLiouvilleRightIntegral_def, ← integral_const_mul, ← integral_const_mul]
    have h1 : ∫ τ, (Real.Gamma β)⁻¹ *
        ((if t < τ then (τ - t) ^ (β - 1) else 0) * g τ * f t) ∂μ =
        ∫ τ, (Ioo t T).indicator
          (fun τ ↦ f t * (((τ - t) ^ (β - 1) / Real.Gamma β) * g τ)) τ ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
      by_cases htτ : t < τ
      · simp only [htτ, ↓reduceIte, indicator_of_mem (show τ ∈ Ioo t T from ⟨htτ, hτ.2⟩)]; ring
      · simp [htτ]
    rw [h1, integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub]
  have hrhs : ∫ τ in Ioo 0 T, g τ * riemannLiouvilleIntegral β 0 f τ =
      (Real.Gamma β)⁻¹ *
        ∫ τ, ∫ t, (if t < τ then (τ - t) ^ (β - 1) else 0) * g τ * f t ∂μ ∂μ := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
    have hsub : Ioo 0 τ ⊆ Ioo 0 T := Ioo_subset_Ioo_right hτ.2.le
    rw [riemannLiouvilleIntegral_def, ← integral_const_mul, ← integral_const_mul]
    have h1 : ∫ t, (Real.Gamma β)⁻¹ *
        ((if t < τ then (τ - t) ^ (β - 1) else 0) * g τ * f t) ∂μ =
        ∫ t, (Ioo 0 τ).indicator
          (fun t ↦ g τ * (((τ - t) ^ (β - 1) / Real.Gamma β) • f t)) t ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      by_cases htτ : t < τ
      · simp only [htτ, ↓reduceIte, indicator_of_mem (show t ∈ Ioo 0 τ from ⟨ht.1, htτ⟩),
          smul_eq_mul]; ring
      · simp [htτ]
    rw [h1, integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub]
  have hswap : Integrable
      (Function.uncurry fun t τ : ℝ ↦ (if t < τ then (τ - t) ^ (β - 1) else 0) * g τ * f t)
      (μ.prod μ) :=
    hint.swap
  rw [hlhs, hrhs, integral_integral_swap hswap]

end L2FractionalBounds

/-! ### Bounded linear operators on `Lp ℝ 2 (timeMeasure T)` -/

section BoundedOperators

private lemma ae_timeMeasure_zero {p : ℝ≥0 → Prop} : ∀ᵐ t ∂(timeMeasure 0), p t := by
  rw [ae_iff, timeMeasure_zero]
  simp

private lemma ae_timeMeasure_of_ae_Ioo {T : ℝ≥0} {p : ℝ → Prop}
    (h : ∀ᵐ x ∂(volume.restrict (Ioo (0 : ℝ) (T : ℝ))), p x) :
    ∀ᵐ (t : ℝ≥0) ∂(timeMeasure T), p (t : ℝ) := by
  have h1 : ∀ᵐ x ∂(Measure.map ((↑) : ℝ≥0 → ℝ) (timeMeasure T)), p x := by
    rw [map_coe_timeMeasure T, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact h
  exact ae_of_ae_map NNReal.continuous_coe.measurable.aemeasurable h1

private lemma measurePreserving_sub_timeMeasure (T : ℝ≥0) :
    MeasurePreserving (fun t : ℝ≥0 ↦ T - t) (timeMeasure T) (timeMeasure T) := by
  have hmeas : Measurable (fun t : ℝ≥0 ↦ T - t) := (continuous_const.sub continuous_id).measurable
  refine ⟨hmeas, ?_⟩
  have hmp1 := measurePreserving_toNNReal_Ioo T
  have hmp2 := measurePreserving_sub_left_Ioo (T : ℝ)
  have hcomp : MeasurePreserving (fun x : ℝ ↦ Real.toNNReal ((T : ℝ) - x))
      (volume.restrict (Ioo (0 : ℝ) (T : ℝ))) (timeMeasure T) := hmp1.comp hmp2
  have hae : (fun x : ℝ ↦ T - x.toNNReal) =ᵐ[volume.restrict (Ioo (0 : ℝ) (T : ℝ))]
      fun x : ℝ ↦ Real.toNNReal ((T : ℝ) - x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    ext
    simp [NNReal.coe_sub_def, Real.coe_toNNReal x hx.1.le, Real.coe_toNNReal']
  calc Measure.map (fun t : ℝ≥0 ↦ T - t) (timeMeasure T)
      = Measure.map (fun t : ℝ≥0 ↦ T - t)
          (Measure.map Real.toNNReal (volume.restrict (Ioo (0 : ℝ) (T : ℝ)))) := by
        rw [hmp1.map_eq]
    _ = Measure.map (fun x : ℝ ↦ T - x.toNNReal) (volume.restrict (Ioo (0 : ℝ) (T : ℝ))) :=
        Measure.map_map hmeas measurable_real_toNNReal
    _ = Measure.map (fun x : ℝ ↦ Real.toNNReal ((T : ℝ) - x))
          (volume.restrict (Ioo (0 : ℝ) (T : ℝ))) := Measure.map_congr hae
    _ = timeMeasure T := hcomp.map_eq

/-- Bounded time-inversion operator $\mathcal{M}$ on `Lp ℝ 2 (timeMeasure T)`. -/
def timeInversionCLM (T : ℝ≥0) : Lp ℝ 2 (timeMeasure T) →L[ℝ] Lp ℝ 2 (timeMeasure T) :=
  (Lp.compMeasurePreservingₗᵢ ℝ (fun t : ℝ≥0 ↦ T - t)
    (measurePreserving_sub_timeMeasure T)).toContinuousLinearMap

/-- Pointwise a.e. action of `timeInversionCLM T`. -/
theorem timeInversionCLM_coeFn_ae (T : ℝ≥0) (φ : Lp ℝ 2 (timeMeasure T)) :
    ∀ᵐ t ∂(timeMeasure T),
      timeInversionCLM T φ t = timeInversionOp (T : ℝ) (fun τ ↦ φ τ.toNNReal) (t : ℝ) := by
  filter_upwards [Lp.coeFn_compMeasurePreserving φ (measurePreserving_sub_timeMeasure T)] with t ht
  change (Lp.compMeasurePreserving (fun t : ℝ≥0 ↦ T - t)
    (measurePreserving_sub_timeMeasure T) φ) t = _
  rw [ht, Function.comp_apply, timeInversionOp_apply]
  congr 1

/-- `timeInversionCLM T` is an involution on `Lp ℝ 2 (timeMeasure T)`. -/
theorem timeInversionCLM_involutive (T : ℝ≥0) (φ : Lp ℝ 2 (timeMeasure T)) :
    timeInversionCLM T (timeInversionCLM T φ) = φ := by
  refine Lp.ext ?_
  have hmp := measurePreserving_sub_timeMeasure T
  filter_upwards [Lp.coeFn_compMeasurePreserving (timeInversionCLM T φ) hmp,
    hmp.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving φ hmp),
    ae_le_timeMeasure T] with t ht1 ht2 hle
  change (Lp.compMeasurePreserving (fun t : ℝ≥0 ↦ T - t) hmp (timeInversionCLM T φ)) t = φ t
  rw [ht1, Function.comp_apply]
  change (Lp.compMeasurePreserving (fun t : ℝ≥0 ↦ T - t) hmp φ) (T - t) = φ t
  rw [ht2, Function.comp_apply, tsub_tsub_cancel_of_le hle]

/-- `timeInversionCLM T` is an isometry on `Lp ℝ 2 (timeMeasure T)`. -/
theorem timeInversionCLM_norm (T : ℝ≥0) (φ : Lp ℝ 2 (timeMeasure T)) :
    ‖timeInversionCLM T φ‖ = ‖φ‖ :=
  (Lp.compMeasurePreservingₗᵢ ℝ (fun t : ℝ≥0 ↦ T - t)
    (measurePreserving_sub_timeMeasure T)).norm_map φ

/-- `timeInversionCLM T` is self-adjoint on `Lp ℝ 2 (timeMeasure T)`. -/
theorem timeInversionCLM_isSymmetric (T : ℝ≥0) (φ ψ : Lp ℝ 2 (timeMeasure T)) :
    ⟪timeInversionCLM T φ, ψ⟫_ℝ = ⟪φ, timeInversionCLM T ψ⟫_ℝ := by
  have hiso := (Lp.compMeasurePreservingₗᵢ ℝ (fun t : ℝ≥0 ↦ T - t)
    (measurePreserving_sub_timeMeasure T)).inner_map_map φ (timeInversionCLM T ψ)
  have hinv : (Lp.compMeasurePreservingₗᵢ ℝ (fun t : ℝ≥0 ↦ T - t)
      (measurePreserving_sub_timeMeasure T)) (timeInversionCLM T ψ) = ψ :=
    timeInversionCLM_involutive T ψ
  rw [hinv] at hiso
  exact hiso

private lemma fracIntLeft_memLp_timeMeasure (T : ℝ≥0) {β : ℝ} (hβ : 0 < β)
    (φ : Lp ℝ 2 (timeMeasure T)) :
    MemLp (fun t : ℝ≥0 ↦ riemannLiouvilleIntegral β 0 (fun τ ↦ φ τ.toNNReal) (t : ℝ)) 2
      (timeMeasure T) := by
  rcases eq_zero_or_pos T with rfl | _
  · exact (memLp_const (0 : ℝ)).ae_eq ae_timeMeasure_zero
  · exact memLp_comp_coe_timeMeasure_of_Ioo T
      (riemannLiouvilleIntegral_memLp hβ (memLp_toNNReal_Ioo φ))

private lemma rl_integrable_ae {β T : ℝ} (hβ : 0 < β) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioo 0 T))) :
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), RiemannLiouvilleIntegrable β 0 f t := by
  have hint := integrable_rl_kernel_mul_prod hβ (memLp_const (1 : ℝ)) hf
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hint
  have hs := (integrable_prod_iff hint.aestronglyMeasurable).mp hint |>.1
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hs] with t ht hst
  have hsub : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo_right ht.2.le
  rw [riemannLiouvilleIntegrable_iff]
  have h1 : Integrable ((Ioo 0 t).indicator fun τ ↦ (t - τ) ^ (β - 1) * f τ)
      (volume.restrict (Ioo 0 T)) := by
    refine hst.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    by_cases hτt : τ < t
    · simp [hτt, indicator_of_mem (show τ ∈ Ioo 0 t from ⟨hτ.1, hτt⟩)]
    · simp [hτt]
  rw [integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
    Measure.restrict_restrict_of_subset hsub] at h1
  refine (h1.div_const (Real.Gamma β)).congr (.of_forall fun τ ↦ ?_)
  dsimp only
  rw [smul_eq_mul]; ring

/-- Bounded left-sided Riemann–Liouville fractional integration operator $\mathcal{J}_{0+}^\beta$
on `Lp ℝ 2 (timeMeasure T)` for $\beta > 0$. -/
def fracIntLeftCLM (T : ℝ≥0) (β : ℝ) (hβ : 0 < β) :
    Lp ℝ 2 (timeMeasure T) →L[ℝ] Lp ℝ 2 (timeMeasure T) :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦
        (fracIntLeft_memLp_timeMeasure T hβ φ).toLp
          (fun t : ℝ≥0 ↦ riemannLiouvilleIntegral β 0 (fun τ ↦ φ τ.toNNReal) (t : ℝ))
      map_add' := fun φ ψ ↦ by
        rcases eq_zero_or_pos T with rfl | _
        · exact Lp.ext ae_timeMeasure_zero
        · refine Lp.ext ?_
          have hφψ_Ioo : (fun τ : ℝ ↦ (φ + ψ) τ.toNNReal) =ᵐ[volume.restrict (Ioo 0 (T : ℝ))]
              fun τ ↦ φ τ.toNNReal + ψ τ.toNNReal :=
            (measurePreserving_toNNReal_Ioo T).quasiMeasurePreserving.ae (Lp.coeFn_add φ ψ)
          have hIoo_ae : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) (T : ℝ))),
              riemannLiouvilleIntegral β 0 (fun τ ↦ (φ + ψ) τ.toNNReal) t =
                riemannLiouvilleIntegral β 0 (fun τ ↦ φ τ.toNNReal) t +
                  riemannLiouvilleIntegral β 0 (fun τ ↦ ψ τ.toNNReal) t := by
            filter_upwards [ae_restrict_mem measurableSet_Ioo,
              rl_integrable_ae hβ (memLp_toNNReal_Ioo φ),
              rl_integrable_ae hβ (memLp_toNNReal_Ioo ψ)] with t ht hrl1 hrl2
            have hsub : Ioo 0 t ⊆ Ioo 0 (T : ℝ) := Ioo_subset_Ioo_right ht.2.le
            have hcongr : riemannLiouvilleIntegral β 0 (fun τ ↦ (φ + ψ) τ.toNNReal) t =
                riemannLiouvilleIntegral β 0 (fun τ ↦ φ τ.toNNReal + ψ τ.toNNReal) t := by
              rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def]
              refine integral_congr_ae ?_
              filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hφψ_Ioo] with τ hτ
              rw [hτ]
            rw [hcongr]
            exact riemannLiouvilleIntegral_add hrl1 hrl2
          have htm_ae : ∀ᵐ (t : ℝ≥0) ∂(timeMeasure T),
              riemannLiouvilleIntegral β 0 (fun τ ↦ (φ + ψ) τ.toNNReal) (t : ℝ) =
                riemannLiouvilleIntegral β 0 (fun τ ↦ φ τ.toNNReal) (t : ℝ) +
                  riemannLiouvilleIntegral β 0 (fun τ ↦ ψ τ.toNNReal) (t : ℝ) :=
            ae_timeMeasure_of_ae_Ioo hIoo_ae
          filter_upwards [(fracIntLeft_memLp_timeMeasure T hβ (φ + ψ)).coeFn_toLp,
            (fracIntLeft_memLp_timeMeasure T hβ φ).coeFn_toLp,
            (fracIntLeft_memLp_timeMeasure T hβ ψ).coeFn_toLp,
            Lp.coeFn_add ((fracIntLeft_memLp_timeMeasure T hβ φ).toLp _)
              ((fracIntLeft_memLp_timeMeasure T hβ ψ).toLp _), htm_ae] with t h1 h2 h3 ha hteq
          rw [h1, ha, Pi.add_apply, h2, h3, hteq]
      map_smul' := fun c φ ↦ by
        rcases eq_zero_or_pos T with rfl | _
        · exact Lp.ext ae_timeMeasure_zero
        · refine Lp.ext ?_
          have hc_Ioo : (fun τ : ℝ ↦ (c • φ) τ.toNNReal) =ᵐ[volume.restrict (Ioo 0 (T : ℝ))]
              fun τ ↦ c * φ τ.toNNReal :=
            (measurePreserving_toNNReal_Ioo T).quasiMeasurePreserving.ae (Lp.coeFn_smul c φ)
          have hIoo_ae : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) (T : ℝ))),
              riemannLiouvilleIntegral β 0 (fun τ ↦ (c • φ) τ.toNNReal) t =
                c * riemannLiouvilleIntegral β 0 (fun τ ↦ φ τ.toNNReal) t := by
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
            have hsub : Ioo 0 t ⊆ Ioo 0 (T : ℝ) := Ioo_subset_Ioo_right ht.2.le
            have hcongr : riemannLiouvilleIntegral β 0 (fun τ ↦ (c • φ) τ.toNNReal) t =
                riemannLiouvilleIntegral β 0 (c • fun τ ↦ φ τ.toNNReal) t := by
              rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def]
              refine integral_congr_ae ?_
              filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hc_Ioo] with τ hτ
              simp only [Pi.smul_apply, smul_eq_mul, hτ]
            rw [hcongr, riemannLiouvilleIntegral_const_smul, smul_eq_mul]
          have htm_ae : ∀ᵐ (t : ℝ≥0) ∂(timeMeasure T),
              riemannLiouvilleIntegral β 0 (fun τ ↦ (c • φ) τ.toNNReal) (t : ℝ) =
                c * riemannLiouvilleIntegral β 0 (fun τ ↦ φ τ.toNNReal) (t : ℝ) :=
            ae_timeMeasure_of_ae_Ioo hIoo_ae
          filter_upwards [(fracIntLeft_memLp_timeMeasure T hβ (c • φ)).coeFn_toLp,
            (fracIntLeft_memLp_timeMeasure T hβ φ).coeFn_toLp,
            Lp.coeFn_smul c ((fracIntLeft_memLp_timeMeasure T hβ φ).toLp _), htm_ae] with
              t h1 h2 hs hteq
          simp only [RingHom.id_apply]
          rw [h1, hs, Pi.smul_apply, smul_eq_mul, h2, hteq] }
    ((T : ℝ) ^ β / Real.Gamma (β + 1)) fun φ ↦ by
      rcases eq_zero_or_pos T with rfl | hT
      · have h0 : ∀ x : Lp ℝ 2 (timeMeasure 0), ‖x‖ = 0 := fun x ↦ by
          rw [norm_eq_zero]; exact Lp.ext ae_timeMeasure_zero
        simp [h0]
      · have hT' : (0 : ℝ) < (T : ℝ) := NNReal.coe_pos.mpr hT
        have hC_nn : 0 ≤ (T : ℝ) ^ β / Real.Gamma (β + 1) :=
          div_nonneg (Real.rpow_nonneg hT'.le β) (Real.Gamma_pos_of_pos (by linarith)).le
        have hsq : ‖(fracIntLeft_memLp_timeMeasure T hβ φ).toLp
            (fun t : ℝ≥0 ↦ riemannLiouvilleIntegral β 0 (fun τ ↦ φ τ.toNNReal) (t : ℝ))‖ ^ 2 ≤
            ((T : ℝ) ^ β / Real.Gamma (β + 1) * ‖φ‖) ^ 2 := by
          rw [mul_pow, norm_sq_Lp_timeMeasure, norm_sq_Lp_timeMeasure]
          have hIoo := (measurePreserving_toNNReal_Ioo T).quasiMeasurePreserving.ae
            (fracIntLeft_memLp_timeMeasure T hβ φ).coeFn_toLp
          have heq : ∫ t in Ioo (0 : ℝ) (T : ℝ),
              (((fracIntLeft_memLp_timeMeasure T hβ φ).toLp
                (fun s : ℝ≥0 ↦ riemannLiouvilleIntegral β 0 (fun τ ↦ φ τ.toNNReal) (s : ℝ)))
                  t.toNNReal) ^ 2 =
              ∫ t in Ioo (0 : ℝ) (T : ℝ),
                (riemannLiouvilleIntegral β 0 (fun τ ↦ φ τ.toNNReal) t) ^ 2 := by
            refine integral_congr_ae ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo, hIoo] with t ht hteq
            rw [hteq, Real.coe_toNNReal t ht.1.le]
          rw [heq]
          exact integral_sq_riemannLiouvilleIntegral_le hβ hT' (memLp_toNNReal_Ioo φ)
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        nlinarith [norm_nonneg ((fracIntLeft_memLp_timeMeasure T hβ φ).toLp _),
          mul_nonneg hC_nn (norm_nonneg φ)]

/-- Pointwise a.e. action of `fracIntLeftCLM T β hβ`. -/
theorem fracIntLeftCLM_coeFn_ae (T : ℝ≥0) {β : ℝ} (hβ : 0 < β)
    (φ : Lp ℝ 2 (timeMeasure T)) :
    ∀ᵐ t ∂(timeMeasure T),
      fracIntLeftCLM T β hβ φ t =
        riemannLiouvilleIntegral β 0 (fun τ ↦ φ τ.toNNReal) (t : ℝ) :=
  (fracIntLeft_memLp_timeMeasure T hβ φ).coeFn_toLp

/-- Bounded right-sided Riemann–Liouville fractional integration operator $\mathcal{J}_{T-}^\beta$
on `Lp ℝ 2 (timeMeasure T)`, defined via time-inversion conjugation. -/
def fracIntRightCLM (T : ℝ≥0) (β : ℝ) (hβ : 0 < β) :
    Lp ℝ 2 (timeMeasure T) →L[ℝ] Lp ℝ 2 (timeMeasure T) :=
  (timeInversionCLM T).comp ((fracIntLeftCLM T β hβ).comp (timeInversionCLM T))

/-- Operator identity $\mathcal{J}_{T-}^\beta = \mathcal{M} \circ \mathcal{J}_{0+}^\beta \circ
\mathcal{M}$ on `Lp ℝ 2 (timeMeasure T)`. -/
theorem fracIntRightCLM_eq_conj (T : ℝ≥0) {β : ℝ} (hβ : 0 < β) :
    fracIntRightCLM T β hβ =
      (timeInversionCLM T).comp ((fracIntLeftCLM T β hβ).comp (timeInversionCLM T)) := by
  rfl

/-- Pointwise a.e. action of `fracIntRightCLM T β hβ`. -/
theorem fracIntRightCLM_coeFn_ae (T : ℝ≥0) {β : ℝ} (hβ : 0 < β)
    (φ : Lp ℝ 2 (timeMeasure T)) :
    ∀ᵐ t ∂(timeMeasure T),
      fracIntRightCLM T β hβ φ t =
        riemannLiouvilleRightIntegral β (T : ℝ) (fun τ ↦ φ τ.toNNReal) (t : ℝ) := by
  rcases eq_zero_or_pos T with rfl | _
  · exact ae_timeMeasure_zero
  · have hmp := measurePreserving_sub_timeMeasure T
    have h3_Ioo :
        (fun τ : ℝ ↦ (timeInversionCLM T φ) τ.toNNReal) =ᵐ[volume.restrict (Ioo 0 (T : ℝ))]
          timeInversionOp (T : ℝ) (fun s ↦ φ s.toNNReal) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo,
        (measurePreserving_toNNReal_Ioo T).quasiMeasurePreserving.ae
          (timeInversionCLM_coeFn_ae T φ)] with τ hτ hteq
      rw [hteq, Real.coe_toNNReal τ hτ.1.le]
    have hIoo_t : ∀ᵐ (t : ℝ≥0) ∂(timeMeasure T), 0 < (t : ℝ) ∧ (t : ℝ) < (T : ℝ) :=
      ae_timeMeasure_of_ae_Ioo (ae_restrict_mem measurableSet_Ioo)
    filter_upwards [timeInversionCLM_coeFn_ae T (fracIntLeftCLM T β hβ (timeInversionCLM T φ)),
      hmp.quasiMeasurePreserving.ae (fracIntLeftCLM_coeFn_ae T hβ (timeInversionCLM T φ)),
      hIoo_t] with t ht1 ht2 ⟨ht0, htT⟩
    change timeInversionCLM T (fracIntLeftCLM T β hβ (timeInversionCLM T φ)) t = _
    rw [ht1, timeInversionOp_apply]
    have hsub_nn : ((T : ℝ) - (t : ℝ)).toNNReal = T - t := by
      ext; simp [NNReal.coe_sub (NNReal.coe_le_coe.mp htT.le), sub_nonneg.mpr htT.le]
    rw [hsub_nn, ht2, NNReal.coe_sub (NNReal.coe_le_coe.mp htT.le)]
    have hsub_Ioo : Ioo 0 ((T : ℝ) - (t : ℝ)) ⊆ Ioo 0 (T : ℝ) :=
      Ioo_subset_Ioo_right (by linarith)
    have hcongr : riemannLiouvilleIntegral β 0
        (fun τ ↦ (timeInversionCLM T φ) τ.toNNReal) ((T : ℝ) - (t : ℝ)) =
        riemannLiouvilleIntegral β 0
          (timeInversionOp (T : ℝ) (fun s ↦ φ s.toNNReal)) ((T : ℝ) - (t : ℝ)) := by
      rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_Ioo h3_Ioo] with τ hτ
      rw [hτ]
    rw [hcongr]
    simpa only [timeInversionOp_apply] using
      (riemannLiouvilleRightIntegral_eq_timeInversion_comp (β := β) (T := (T : ℝ)) (t := (t : ℝ))
        (fun s ↦ φ s.toNNReal)).symm

private lemma mulPower_memLp_timeMeasure (T : ℝ≥0) {α : ℝ} (hα : 0 ≤ α)
    (φ : Lp ℝ 2 (timeMeasure T)) :
    MemLp (fun t : ℝ≥0 ↦ (t : ℝ) ^ α * φ t) 2 (timeMeasure T) := by
  have hmeas : AEStronglyMeasurable (fun t : ℝ≥0 ↦ (t : ℝ) ^ α * φ t) (timeMeasure T) :=
    ((measurable_coe_nnreal_real.pow_const α).aestronglyMeasurable).mul (Lp.aestronglyMeasurable φ)
  refine ((Lp.memLp φ).norm.const_mul ((T : ℝ) ^ α)).mono' hmeas ?_
  filter_upwards [ae_le_timeMeasure T] with t ht
  rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg t.coe_nonneg α)]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow t.coe_nonneg (NNReal.coe_le_coe.mpr ht) hα) (norm_nonneg _)

/-- Bounded power-multiplication operator $\mathcal{A}_{f_\alpha}$ on `Lp ℝ 2 (timeMeasure T)`
for $\alpha \ge 0$. -/
def mulPowerCLM (T : ℝ≥0) (α : ℝ) (hα : 0 ≤ α) :
    Lp ℝ 2 (timeMeasure T) →L[ℝ] Lp ℝ 2 (timeMeasure T) :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦
        (mulPower_memLp_timeMeasure T hα φ).toLp (fun t : ℝ≥0 ↦ (t : ℝ) ^ α * φ t)
      map_add' := fun φ ψ ↦ by
        refine Lp.ext ?_
        filter_upwards [(mulPower_memLp_timeMeasure T hα (φ + ψ)).coeFn_toLp,
          (mulPower_memLp_timeMeasure T hα φ).coeFn_toLp,
          (mulPower_memLp_timeMeasure T hα ψ).coeFn_toLp,
          Lp.coeFn_add ((mulPower_memLp_timeMeasure T hα φ).toLp _)
            ((mulPower_memLp_timeMeasure T hα ψ).toLp _),
          Lp.coeFn_add φ ψ] with t h1 h2 h3 h4 h5
        rw [h1, h4, Pi.add_apply, h2, h3, h5, Pi.add_apply, mul_add]
      map_smul' := fun c φ ↦ by
        refine Lp.ext ?_
        filter_upwards [(mulPower_memLp_timeMeasure T hα (c • φ)).coeFn_toLp,
          (mulPower_memLp_timeMeasure T hα φ).coeFn_toLp,
          Lp.coeFn_smul c ((mulPower_memLp_timeMeasure T hα φ).toLp _),
          Lp.coeFn_smul c φ] with t h1 h2 h3 h4
        simp only [RingHom.id_apply]
        rw [h1, h3, Pi.smul_apply, smul_eq_mul, h2, h4, Pi.smul_apply, smul_eq_mul]; ring }
    ((T : ℝ) ^ α) fun φ ↦ by
      have hC_nn : 0 ≤ (T : ℝ) ^ α := Real.rpow_nonneg T.coe_nonneg α
      have hsq : ‖(mulPower_memLp_timeMeasure T hα φ).toLp (fun t : ℝ≥0 ↦ (t : ℝ) ^ α * φ t)‖ ^ 2 ≤
          ((T : ℝ) ^ α * ‖φ‖) ^ 2 := by
        rw [mul_pow, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
          L2.inner_def, L2.inner_def, ← integral_const_mul]
        refine integral_mono_ae (L2.integrable_inner _ _) ((L2.integrable_inner φ φ).const_mul _) ?_
        filter_upwards [(mulPower_memLp_timeMeasure T hα φ).coeFn_toLp, ae_le_timeMeasure T] with
          t ht hle
        rw [ht, RCLike.inner_apply, RCLike.inner_apply, conj_trivial, conj_trivial]
        have hpow : (t : ℝ) ^ α ≤ (T : ℝ) ^ α :=
          Real.rpow_le_rpow t.coe_nonneg (NNReal.coe_le_coe.mpr hle) hα
        have hpow_nn : 0 ≤ (t : ℝ) ^ α := Real.rpow_nonneg t.coe_nonneg α
        have hsq_le : ((t : ℝ) ^ α) ^ 2 ≤ ((T : ℝ) ^ α) ^ 2 := by nlinarith
        calc (t : ℝ) ^ α * φ t * ((t : ℝ) ^ α * φ t)
            = ((t : ℝ) ^ α) ^ 2 * (φ t * φ t) := by ring
          _ ≤ ((T : ℝ) ^ α) ^ 2 * (φ t * φ t) :=
              mul_le_mul_of_nonneg_right hsq_le (mul_self_nonneg _)
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      nlinarith [norm_nonneg ((mulPower_memLp_timeMeasure T hα φ).toLp _),
        mul_nonneg hC_nn (norm_nonneg φ)]

/-- Pointwise a.e. action of `mulPowerCLM T α hα`. -/
theorem mulPowerCLM_coeFn_ae (T : ℝ≥0) {α : ℝ} (hα : 0 ≤ α) (φ : Lp ℝ 2 (timeMeasure T)) :
    ∀ᵐ t ∂(timeMeasure T), mulPowerCLM T α hα φ t = (t : ℝ) ^ α * φ t :=
  (mulPower_memLp_timeMeasure T hα φ).coeFn_toLp

end BoundedOperators

end Papers.arxiv_2412_12207
