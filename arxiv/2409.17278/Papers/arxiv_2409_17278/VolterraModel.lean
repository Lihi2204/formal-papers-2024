module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joan Ponce, Horst R. Thieme, "A
   Kermack--McKendrick type epidemic model with double threshold phenomenon (and a possible
   application to Covid-19)", arXiv:2409.17278 (v1), https://arxiv.org/abs/2409.17278v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2409_17278.Defs
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Volterra Integral Equation, Monotone Picard Engine, and Fixed-Resistance Final Size

This module formalizes the general Volterra integral operator, monotone Picard iteration,
Bielecki-weighted contraction uniqueness, and asymptotic final-size convergence, together with
their specialization to fixed host resistance $m$, for Joan Ponce and Horst R. Thieme,
*"A Kermack--McKendrick type epidemic model with double threshold phenomenon (and a possible
application to Covid-19)"* (`arXiv:2409.17278v1`), under standard Lean axioms.

## Main declarations

- `volterraOp`, `volterraIter`, `volterraCumForce`, `volterra_wellPosed`,
  `volterraIter_le_finalSizeIter`, `isLeast_volterraKernel_fixedPoint`, `volterra_finalSize_tendsto`
- `fixedVolterraOp_mono`, `fixedVolterraOp_monotoneOn`, `fixedVolterraOp_continuousOn`,
  `fixedVolterraOp_le_integral_add`, `tendstoUniformlyOn_fixedVolterraIter`,
  `continuousOn_fixedCumForce`, `monotoneOn_fixedCumForce`, `fixedCumForce_eq_fixedVolterraOp`,
  `eq_fixedCumForce_of_fixedVolterraOp`, `fixedCumForce_eq_of_le_resistance`,
  `fixedVolterraIter_le_finalSizeIter`, `isLeast_fixedKernel_fixedPoint`,
  `tendsto_fixedCumForce_atTop`

## Source correspondence

- `main.tex`, Sections 2.5 (`(eq:map)`, `(eq:kernel)`, Lemma
  `re:map`, Corollary `re:threshold-one`) and 3.2 (`(eq:model-Volt-int-final)`, `L848`--`L872`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_17278

open Filter MeasureTheory Set Topology
open scoped Interval

/-- General convolution Volterra operator
$\mathcal{G}_\Phi(J)(t) = \int_0^t \Phi(J(t - a)) \xi(a) \, da + J_0(t)$. -/
noncomputable def volterraOp (Φ ξ J₀ J : ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ a in (0 : ℝ)..t, Φ (J (t - a)) * ξ a) + J₀ t
@[simp, grind =] theorem volterraOp_apply (Φ ξ J₀ J : ℝ → ℝ) (t : ℝ) :
    volterraOp Φ ξ J₀ J t = (∫ a in (0 : ℝ)..t, Φ (J (t - a)) * ξ a) + J₀ t := by rfl

/-- Monotone Picard iteration $J_0, \mathcal{G}_\Phi(J_0), \dots$ for `volterraOp`. -/
noncomputable def volterraIter (Φ ξ J₀ : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => J₀
  | n + 1 => volterraOp Φ ξ J₀ (volterraIter Φ ξ J₀ n)
@[simp, grind =] theorem volterraIter_zero (Φ ξ J₀ : ℝ → ℝ) : volterraIter Φ ξ J₀ 0 = J₀ := by rfl
@[simp, grind =] theorem volterraIter_succ (Φ ξ J₀ : ℝ → ℝ) (n : ℕ) :
    volterraIter Φ ξ J₀ (n + 1) = volterraOp Φ ξ J₀ (volterraIter Φ ξ J₀ n) := by rfl

/-- Pointwise supremum $\sup_{n \in \mathbb{N}} J_n(t)$ of the general Volterra Picard iterates. -/
noncomputable def volterraCumForce (Φ ξ J₀ : ℝ → ℝ) (t : ℝ) : ℝ := ⨆ n : ℕ, volterraIter Φ ξ J₀ n t
@[simp, grind =] theorem volterraCumForce_apply (Φ ξ J₀ : ℝ → ℝ) (t : ℝ) :
    volterraCumForce Φ ξ J₀ t = ⨆ n : ℕ, volterraIter Φ ξ J₀ n t := by rfl

private lemma volterra_intervalIntegrable_max {Φ ξ J : ℝ → ℝ} (hΦ_lip : LipschitzWith 1 Φ)
    (hΦ_nonneg : ∀ y, 0 ≤ Φ y) (hΦ_le_one : ∀ y, Φ y ≤ 1) (hξ_nonneg : ∀ a ≥ 0, 0 ≤ ξ a)
    (hξ_int : ∀ t ≥ 0, IntegrableOn ξ (Icc 0 t) volume) (hJ : ContinuousOn J (Ici 0))
    {a b : ℝ} (t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (fun s ↦ Φ (J (max (t - s) 0)) * ξ s) volume a b := by
  have hT : 0 ≤ max a b := ha.trans (le_max_left a b)
  have hcont : Continuous (fun s ↦ Φ (J (max (t - s) 0))) :=
    hΦ_lip.continuous.comp (hJ.comp_continuous
      ((continuous_const.sub continuous_id).max continuous_const) fun _ ↦ le_max_right _ _)
  have hint : IntegrableOn (fun s ↦ Φ (J (max (t - s) 0)) * ξ s) (Icc 0 (max a b)) volume := by
    refine (hξ_int (max a b) hT).mono' ((hcont.aestronglyMeasurable.restrict).mul
      (hξ_int (max a b) hT).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem isClosed_Icc.measurableSet] with s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hΦ_nonneg _) (hξ_nonneg s hs.1))]
    exact mul_le_of_le_one_left (hξ_nonneg s hs.1) (hΦ_le_one _)
  exact (hint.mono_set fun s (hs : s ∈ uIcc a b) ↦
    ⟨(le_min ha hb).trans hs.1, hs.2⟩).intervalIntegrable

private lemma volterra_intervalIntegrable {Φ ξ J : ℝ → ℝ} (hΦ_lip : LipschitzWith 1 Φ)
    (hΦ_nonneg : ∀ y, 0 ≤ Φ y) (hΦ_le_one : ∀ y, Φ y ≤ 1) (hξ_nonneg : ∀ a ≥ 0, 0 ≤ ξ a)
    (hξ_int : ∀ t ≥ 0, IntegrableOn ξ (Icc 0 t) volume) (hJ : ContinuousOn J (Ici 0))
    {a b t : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbt : b ≤ t) :
    IntervalIntegrable (fun s ↦ Φ (J (t - s)) * ξ s) volume a b :=
  (volterra_intervalIntegrable_max hΦ_lip hΦ_nonneg hΦ_le_one hξ_nonneg hξ_int hJ t ha
    (ha.trans hab)).congr fun s hs ↦ by
      rw [uIoc_of_le hab] at hs; rw [max_eq_left (sub_nonneg.mpr (hs.2.trans hbt))]

private lemma volterraOp_mono {Φ ξ J₀ J J' : ℝ → ℝ} (hΦ_lip : LipschitzWith 1 Φ)
    (hΦ_mono : Monotone Φ) (hΦ_nonneg : ∀ y, 0 ≤ Φ y) (hΦ_le_one : ∀ y, Φ y ≤ 1)
    (hξ_nonneg : ∀ a ≥ 0, 0 ≤ ξ a) (hξ_int : ∀ t ≥ 0, IntegrableOn ξ (Icc 0 t) volume)
    (hJ : ContinuousOn J (Ici 0)) (hJ' : ContinuousOn J' (Ici 0))
    (hJJ' : ∀ s ≥ 0, J s ≤ J' s) {t : ℝ} (ht : 0 ≤ t) :
    volterraOp Φ ξ J₀ J t ≤ volterraOp Φ ξ J₀ J' t := by
  rw [volterraOp_apply, volterraOp_apply]
  exact add_le_add_left (intervalIntegral.integral_mono_on ht
    (volterra_intervalIntegrable hΦ_lip hΦ_nonneg hΦ_le_one hξ_nonneg hξ_int hJ le_rfl ht le_rfl)
    (volterra_intervalIntegrable hΦ_lip hΦ_nonneg hΦ_le_one hξ_nonneg hξ_int hJ' le_rfl ht le_rfl)
    fun a ha ↦ mul_le_mul_of_nonneg_right
      (hΦ_mono (hJJ' _ (sub_nonneg.mpr ha.2))) (hξ_nonneg a ha.1)) _

private lemma volterraOp_le_integral_add {Φ ξ J₀ J : ℝ → ℝ} (hΦ_lip : LipschitzWith 1 Φ)
    (hΦ_nonneg : ∀ y, 0 ≤ Φ y) (hΦ_le_one : ∀ y, Φ y ≤ 1) (hξ_nonneg : ∀ a ≥ 0, 0 ≤ ξ a)
    (hξ_int : ∀ t ≥ 0, IntegrableOn ξ (Icc 0 t) volume) (hJ : ContinuousOn J (Ici 0))
    {t : ℝ} (ht : 0 ≤ t) : volterraOp Φ ξ J₀ J t ≤ (∫ a in (0 : ℝ)..t, ξ a) + J₀ t := by
  rw [volterraOp_apply]
  exact add_le_add_left (intervalIntegral.integral_mono_on ht
    (volterra_intervalIntegrable hΦ_lip hΦ_nonneg hΦ_le_one hξ_nonneg hξ_int hJ le_rfl ht le_rfl)
    ((uIcc_of_le ht ▸ hξ_int t ht).intervalIntegrable)
    fun a ha ↦ mul_le_of_le_one_left (hξ_nonneg a ha.1) (hΦ_le_one _)) _

private lemma volterraOp_monotoneOn {Φ ξ J₀ J : ℝ → ℝ} (hΦ_lip : LipschitzWith 1 Φ)
    (hΦ_mono : Monotone Φ) (hΦ_nonneg : ∀ y, 0 ≤ Φ y) (hΦ_le_one : ∀ y, Φ y ≤ 1)
    (hξ_nonneg : ∀ a ≥ 0, 0 ≤ ξ a) (hξ_int : ∀ t ≥ 0, IntegrableOn ξ (Icc 0 t) volume)
    (hJ₀_mono : MonotoneOn J₀ (Ici 0)) (hJ : ContinuousOn J (Ici 0))
    (hJ_mono : MonotoneOn J (Ici 0)) : MonotoneOn (volterraOp Φ ξ J₀ J) (Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ h12
  rw [volterraOp_apply, volterraOp_apply,
    ← intervalIntegral.integral_add_adjacent_intervals
      (volterra_intervalIntegrable hΦ_lip hΦ_nonneg hΦ_le_one hξ_nonneg hξ_int hJ le_rfl ht₁ h12)
      (volterra_intervalIntegrable hΦ_lip hΦ_nonneg hΦ_le_one hξ_nonneg hξ_int hJ ht₁ h12 le_rfl)]
  linarith [hJ₀_mono ht₁ ht₂ h12,
    intervalIntegral.integral_mono_on ht₁
      (volterra_intervalIntegrable hΦ_lip hΦ_nonneg hΦ_le_one hξ_nonneg hξ_int hJ le_rfl ht₁ le_rfl)
      (volterra_intervalIntegrable hΦ_lip hΦ_nonneg hΦ_le_one hξ_nonneg hξ_int hJ le_rfl ht₁ h12)
      fun a ha ↦ mul_le_mul_of_nonneg_right
        (hΦ_mono (hJ_mono (sub_nonneg.mpr ha.2) (sub_nonneg.mpr (ha.2.trans h12))
          (sub_le_sub_right h12 a))) (hξ_nonneg a ha.1),
    intervalIntegral.integral_nonneg (μ := volume) h12 fun a ha ↦
      mul_nonneg (hΦ_nonneg (J (t₂ - a))) (hξ_nonneg a (ht₁.trans ha.1))]

private lemma volterraOp_continuousOn {Φ ξ J₀ J : ℝ → ℝ} (hΦ_lip : LipschitzWith 1 Φ)
    (hΦ_nonneg : ∀ y, 0 ≤ Φ y) (hΦ_le_one : ∀ y, Φ y ≤ 1) (hξ_nonneg : ∀ a ≥ 0, 0 ≤ ξ a)
    (hξ_int : ∀ t ≥ 0, IntegrableOn ξ (Icc 0 t) volume) (hJ₀_cont : ContinuousOn J₀ (Ici 0))
    (hJ : ContinuousOn J (Ici 0)) : ContinuousOn (volterraOp Φ ξ J₀ J) (Ici 0) := by
  rw [funext (volterraOp_apply Φ ξ J₀ J)]
  refine ContinuousOn.add (fun t₀ ht₀ ↦ ?_) hJ₀_cont
  have ht₀0 : 0 ≤ t₀ := ht₀
  have hpart1 : ContinuousAt (fun t ↦ ∫ a in (0 : ℝ)..t₀, Φ (J (max (t - a) 0)) * ξ a) t₀ := by
    simp_rw [intervalIntegral.integral_of_le ht₀0]
    refine continuousAt_of_dominated
      (Eventually.of_forall fun t ↦ (volterra_intervalIntegrable_max hΦ_lip hΦ_nonneg hΦ_le_one
        hξ_nonneg hξ_int hJ t le_rfl ht₀0).1.aestronglyMeasurable)
      (Eventually.of_forall fun _ ↦ ?_) ((hξ_int t₀ ht₀0).mono_set Ioc_subset_Icc_self)
      (ae_of_all _ fun a ↦ (((hΦ_lip.continuous.comp (hJ.comp_continuous
        ((continuous_id.sub continuous_const).max continuous_const) fun _ ↦ le_max_right _ _)).mul
        continuous_const).continuousAt))
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hΦ_nonneg _) (hξ_nonneg a ha.1.le))]
    exact mul_le_of_le_one_left (hξ_nonneg a ha.1.le) (hΦ_le_one _)
  have hξ_ind : Integrable (Set.indicator (Icc 0 (t₀ + 1)) ξ) volume :=
    (integrable_indicator_iff isClosed_Icc.measurableSet).mpr (hξ_int (t₀ + 1) (by linarith))
  have hprim : ContinuousAt (fun t ↦ ∫ a in t₀..t, Set.indicator (Icc 0 (t₀ + 1)) ξ a) t₀ :=
    (intervalIntegral.continuous_primitive (fun a b ↦ hξ_ind.intervalIntegrable) t₀).continuousAt
  have hpart2 : Tendsto (fun t ↦ ∫ a in t₀..t, Φ (J (max (t - a) 0)) * ξ a) (𝓝[Ici 0] t₀)
      (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using (hprim.mono_left nhdsWithin_le_nhds).norm)
    filter_upwards [inter_mem_nhdsWithin (Ici 0)
      (isOpen_Iio.mem_nhds (by linarith : t₀ < t₀ + 1))] with t ht
    have hbnd_ae : ∀ a ∈ uIcc t₀ t,
        ‖Φ (J (max (t - a) 0)) * ξ a‖ ≤ Set.indicator (Icc 0 (t₀ + 1)) ξ a := fun a ha ↦ by
      have ha_mem : a ∈ Icc 0 (t₀ + 1) := ⟨(le_min ht₀0 ht.1).trans ha.1,
        ha.2.trans (max_le (by linarith) ht.2.le)⟩
      rw [Set.indicator_of_mem ha_mem, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (hΦ_nonneg _) (hξ_nonneg a ha_mem.1))]
      exact mul_le_of_le_one_left (hξ_nonneg a ha_mem.1) (hΦ_le_one _)
    rcases le_total t₀ t with hle | hle
    · rw [abs_of_nonneg (intervalIntegral.integral_nonneg (μ := volume) hle fun a _ ↦
        Set.indicator_nonneg (fun s (hs : s ∈ Icc 0 (t₀ + 1)) ↦ hξ_nonneg s hs.1) a)]
      exact intervalIntegral.norm_integral_le_of_norm_le hle
        (ae_of_all _ fun a ha ↦ hbnd_ae a (uIcc_of_le hle ▸ Ioc_subset_Icc_self ha))
        hξ_ind.intervalIntegrable
    · rw [intervalIntegral.integral_symm t t₀ (f := fun a ↦ Φ (J (max (t - a) 0)) * ξ a), norm_neg,
        intervalIntegral.integral_symm t t₀, abs_neg,
        abs_of_nonneg (intervalIntegral.integral_nonneg (μ := volume) hle fun a _ ↦
          Set.indicator_nonneg (fun s (hs : s ∈ Icc 0 (t₀ + 1)) ↦ hξ_nonneg s hs.1) a)]
      exact intervalIntegral.norm_integral_le_of_norm_le hle
        (ae_of_all _ fun a ha ↦
          hbnd_ae a (uIcc_comm t t₀ ▸ uIcc_of_le hle ▸ Ioc_subset_Icc_self ha))
        hξ_ind.intervalIntegrable
  have hsum : ContinuousWithinAt
      (fun t ↦ (∫ a in (0 : ℝ)..t₀, Φ (J (max (t - a) 0)) * ξ a) +
        ∫ a in t₀..t, Φ (J (max (t - a) 0)) * ξ a) (Ici 0) t₀ := by
    simpa [ContinuousWithinAt] using (hpart1.mono_left nhdsWithin_le_nhds).add hpart2
  refine hsum.congr (fun t ht ↦ ?_) (by
    simp only [intervalIntegral.integral_same, add_zero]
    exact intervalIntegral.integral_congr fun a ha ↦ by
      rw [uIcc_of_le ht₀0] at ha; rw [max_eq_left (sub_nonneg.mpr ha.2)])
  rw [intervalIntegral.integral_add_adjacent_intervals
    (volterra_intervalIntegrable_max hΦ_lip hΦ_nonneg hΦ_le_one hξ_nonneg hξ_int hJ t le_rfl ht₀0)
    (volterra_intervalIntegrable_max hΦ_lip hΦ_nonneg hΦ_le_one hξ_nonneg hξ_int hJ t ht₀0 ht)]
  exact intervalIntegral.integral_congr fun a ha ↦ by
    rw [uIcc_of_le ht] at ha; rw [max_eq_left (sub_nonneg.mpr ha.2)]

private lemma exists_bielecki_weight {ξ : ℝ → ℝ} (hξ_nonneg : ∀ a ≥ 0, 0 ≤ ξ a)
    {T : ℝ} (hT : 0 ≤ T) (hξ_int : IntegrableOn ξ (Icc 0 T) volume) :
    ∃ lam > (0 : ℝ), (∫ a in (0 : ℝ)..T, Real.exp (-lam * a) * ξ a) ≤ 1 / 2 := by
  set F : ℕ → ℝ → ℝ := fun k a ↦ Real.exp (-((k + 1 : ℕ) : ℝ) * a) * ξ a
  have hlim : Tendsto (fun k : ℕ ↦ ∫ a in Ioc 0 T, F k a) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence (F := F) (f := fun _ ↦ (0 : ℝ)) ξ
      (fun _ ↦ (((Real.continuous_exp.comp
        (continuous_const.mul continuous_id)).aestronglyMeasurable.restrict).mul
        (hξ_int.mono_set Ioc_subset_Icc_self).aestronglyMeasurable))
      (hξ_int.mono_set Ioc_subset_Icc_self)
      (fun k ↦ by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
        simp only [F, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) (hξ_nonneg a ha.1.le))]
        exact mul_le_of_le_one_left (hξ_nonneg a ha.1.le)
          (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
            (neg_nonpos.mpr (Nat.cast_nonneg _)) ha.1.le)))
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
        have hpow : (fun k : ℕ ↦ F k a) = fun k : ℕ ↦ (Real.exp (-a)) ^ (k + 1) * ξ a := by
          ext k; simp only [F, ← Real.exp_nat_mul]; congr 2; ring
        rw [hpow]
        simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_nonneg _)
          (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha.1))).comp
          (tendsto_add_atTop_nat 1)).mul_const (ξ a))
  rcases (hlim.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < 1 / 2))).exists with ⟨k, hk⟩
  refine ⟨((k + 1 : ℕ) : ℝ), by positivity, ?_⟩
  rw [intervalIntegral.integral_of_le hT]; exact hk.le

private lemma bielecki_step {Φ ξ J₀ u v : ℝ → ℝ} (hΦ_lip : LipschitzWith 1 Φ)
    (hΦ_nonneg : ∀ y, 0 ≤ Φ y) (hΦ_le_one : ∀ y, Φ y ≤ 1) (hξ_nonneg : ∀ a ≥ 0, 0 ≤ ξ a)
    (hξ_int : ∀ t ≥ 0, IntegrableOn ξ (Icc 0 t) volume) (hu : ContinuousOn u (Ici 0))
    (hv : ContinuousOn v (Ici 0)) {T lam M : ℝ} (hT : 0 ≤ T) (hlam_pos : 0 < lam) (hM : 0 ≤ M)
    (hlam : (∫ a in (0 : ℝ)..T, Real.exp (-lam * a) * ξ a) ≤ 1 / 2)
    (huv : ∀ s ∈ Icc 0 T, Real.exp (-lam * s) * |u s - v s| ≤ M) :
    ∀ t ∈ Icc 0 T,
      Real.exp (-lam * t) * |volterraOp Φ ξ J₀ u t - volterraOp Φ ξ J₀ v t| ≤ (1 / 2) * M := by
  intro t ht
  have hexp_int : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T →
      IntervalIntegrable (fun s ↦ Real.exp (-lam * s) * ξ s) volume a b := fun a b ha hab hbT ↦ by
    have hcont : Continuous (fun s ↦ Real.exp (-lam * s)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id)
    have hint : IntegrableOn (fun s ↦ Real.exp (-lam * s) * ξ s) (Icc 0 T) volume := by
      refine (hξ_int T hT).mono'
        ((hcont.aestronglyMeasurable.restrict).mul (hξ_int T hT).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem isClosed_Icc.measurableSet] with s hs
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) (hξ_nonneg s hs.1))]
      exact mul_le_of_le_one_left (hξ_nonneg s hs.1)
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam_pos.le) hs.1))
    exact (hint.mono_set fun s (hs : s ∈ uIcc a b) ↦ by
      rw [uIcc_of_le hab] at hs; exact ⟨ha.trans hs.1, hs.2.trans hbT⟩).intervalIntegrable
  have hdiff : Real.exp (-lam * t) * (volterraOp Φ ξ J₀ u t - volterraOp Φ ξ J₀ v t) =
      ∫ a in (0 : ℝ)..t, Real.exp (-lam * t) * ((Φ (u (t - a)) - Φ (v (t - a))) * ξ a) := by
    rw [volterraOp_apply, volterraOp_apply, add_sub_add_right_eq_sub,
      ← intervalIntegral.integral_sub
        (volterra_intervalIntegrable hΦ_lip hΦ_nonneg hΦ_le_one hξ_nonneg hξ_int hu
          le_rfl ht.1 le_rfl)
        (volterra_intervalIntegrable hΦ_lip hΦ_nonneg hΦ_le_one hξ_nonneg hξ_int hv
          le_rfl ht.1 le_rfl),
      ← intervalIntegral.integral_const_mul]
    congr 1; ext a; ring
  rw [← abs_of_pos (Real.exp_pos (-lam * t)), ← abs_mul, hdiff, ← Real.norm_eq_abs]
  calc ‖∫ a in (0 : ℝ)..t, Real.exp (-lam * t) * ((Φ (u (t - a)) - Φ (v (t - a))) * ξ a)‖
      ≤ ∫ a in (0 : ℝ)..t, M * (Real.exp (-lam * a) * ξ a) := by
        refine intervalIntegral.norm_integral_le_of_norm_le ht.1 (ae_of_all _ fun a ha ↦ ?_)
          ((hexp_int 0 t le_rfl ht.1 ht.2).const_mul M)
        have hlip : |Φ (u (t - a)) - Φ (v (t - a))| ≤ |u (t - a) - v (t - a)| := by
          simpa [Real.dist_eq] using hΦ_lip.dist_le_mul (u (t - a)) (v (t - a))
        have hb_s := huv (t - a) ⟨sub_nonneg.mpr ha.2, (sub_le_self t ha.1.le).trans ht.2⟩
        have hexp_eq : Real.exp (-lam * t) = Real.exp (-lam * a) * Real.exp (-lam * (t - a)) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [norm_mul, norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hξ_nonneg a ha.1.le), hexp_eq]
        calc Real.exp (-lam * a) * Real.exp (-lam * (t - a)) *
              (|Φ (u (t - a)) - Φ (v (t - a))| * ξ a)
            = Real.exp (-lam * a) * (Real.exp (-lam * (t - a)) * |Φ (u (t - a)) - Φ (v (t - a))|) *
                ξ a := by ring
          _ ≤ Real.exp (-lam * a) * M * ξ a := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hlip
                (Real.exp_nonneg _)).trans hb_s) (Real.exp_nonneg _)) (hξ_nonneg a ha.1.le)
          _ = M * (Real.exp (-lam * a) * ξ a) := by ring
    _ = M * ∫ a in (0 : ℝ)..t, Real.exp (-lam * a) * ξ a := intervalIntegral.integral_const_mul _ _
    _ ≤ M * ∫ a in (0 : ℝ)..T, Real.exp (-lam * a) * ξ a := by
        refine mul_le_mul_of_nonneg_left ?_ hM
        rw [← intervalIntegral.integral_add_adjacent_intervals (hexp_int 0 t le_rfl ht.1 ht.2)
          (hexp_int t T ht.1 ht.2 le_rfl), le_add_iff_nonneg_right]
        exact intervalIntegral.integral_nonneg (μ := volume) ht.2 fun a ha ↦
          mul_nonneg (Real.exp_nonneg _) (hξ_nonneg a (ht.1.trans ha.1))
    _ ≤ (1 / 2) * M := by linarith [mul_le_mul_of_nonneg_left hlam hM]

private lemma volterraIter_continuousOn {Φ ξ J₀ : ℝ → ℝ} (hΦ_lip : LipschitzWith 1 Φ)
    (hΦ_nonneg : ∀ y, 0 ≤ Φ y) (hΦ_le_one : ∀ y, Φ y ≤ 1) (hξ_nonneg : ∀ a ≥ 0, 0 ≤ ξ a)
    (hξ_int : ∀ t ≥ 0, IntegrableOn ξ (Icc 0 t) volume) (hJ₀_cont : ContinuousOn J₀ (Ici 0)) :
    ∀ n, ContinuousOn (volterraIter Φ ξ J₀ n) (Ici 0)
  | 0 => volterraIter_zero Φ ξ J₀ ▸ hJ₀_cont
  | n + 1 => volterraIter_succ Φ ξ J₀ n ▸ volterraOp_continuousOn hΦ_lip hΦ_nonneg hΦ_le_one
      hξ_nonneg hξ_int hJ₀_cont
      (volterraIter_continuousOn hΦ_lip hΦ_nonneg hΦ_le_one hξ_nonneg hξ_int hJ₀_cont n)

private lemma volterra_iter_props {Φ ξ J₀ : ℝ → ℝ} (hΦ_lip : LipschitzWith 1 Φ)
    (hΦ_mono : Monotone Φ) (hΦ_nonneg : ∀ y, 0 ≤ Φ y) (hΦ_le_one : ∀ y, Φ y ≤ 1)
    (hξ_nonneg : ∀ a ≥ 0, 0 ≤ ξ a) (hξ_int : ∀ t ≥ 0, IntegrableOn ξ (Icc 0 t) volume)
    (hJ₀_cont : ContinuousOn J₀ (Ici 0)) (hJ₀_mono : MonotoneOn J₀ (Ici 0)) (n : ℕ) :
    ContinuousOn (volterraIter Φ ξ J₀ n) (Ici 0) ∧
      MonotoneOn (volterraIter Φ ξ J₀ n) (Ici 0) ∧
      (∀ t ≥ 0, volterraIter Φ ξ J₀ n t ≤ volterraIter Φ ξ J₀ (n + 1) t) ∧
      (∀ t ≥ 0, volterraIter Φ ξ J₀ n t ≤ (∫ a in (0 : ℝ)..t, ξ a) + J₀ t) := by
  induction n with
  | zero =>
    refine ⟨volterraIter_zero Φ ξ J₀ ▸ hJ₀_cont, volterraIter_zero Φ ξ J₀ ▸ hJ₀_mono,
      fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · rw [volterraIter_zero, volterraIter_succ, volterraOp_apply, le_add_iff_nonneg_left]
      exact intervalIntegral.integral_nonneg (μ := volume) ht fun a ha ↦
        mul_nonneg (hΦ_nonneg _) (hξ_nonneg a ha.1)
    · rw [volterraIter_zero, le_add_iff_nonneg_left]
      exact intervalIntegral.integral_nonneg (μ := volume) ht fun a ha ↦ hξ_nonneg a ha.1
  | succ n ih =>
    have hc : ContinuousOn (volterraIter Φ ξ J₀ (n + 1)) (Ici 0) :=
      volterraIter_succ Φ ξ J₀ n ▸
        volterraOp_continuousOn hΦ_lip hΦ_nonneg hΦ_le_one hξ_nonneg hξ_int hJ₀_cont ih.1
    exact ⟨hc, volterraIter_succ Φ ξ J₀ n ▸ volterraOp_monotoneOn hΦ_lip hΦ_mono hΦ_nonneg
        hΦ_le_one hξ_nonneg hξ_int hJ₀_mono ih.1 ih.2.1,
      fun t ht ↦ by
        rw [volterraIter_succ, volterraIter_succ]
        exact volterraOp_mono hΦ_lip hΦ_mono hΦ_nonneg hΦ_le_one hξ_nonneg hξ_int ih.1 hc ih.2.2.1
          ht,
      fun t ht ↦ volterraIter_succ Φ ξ J₀ n ▸
        volterraOp_le_integral_add hΦ_lip hΦ_nonneg hΦ_le_one hξ_nonneg hξ_int ih.1 ht⟩

/-- Well-posedness of the general Volterra equation on $[0, \infty)$: uniform convergence of
Picard iterates on compact intervals, continuity, monotonicity, fixed-point satisfaction, and
global uniqueness among continuous solutions. -/
theorem volterra_wellPosed {Φ ξ J₀ : ℝ → ℝ} (hΦ_lip : LipschitzWith 1 Φ)
    (hΦ_mono : Monotone Φ) (hΦ_nonneg : ∀ y, 0 ≤ Φ y) (hΦ_le_one : ∀ y, Φ y ≤ 1)
    (hξ_nonneg : ∀ a ≥ 0, 0 ≤ ξ a) (hξ_int : ∀ t ≥ 0, IntegrableOn ξ (Icc 0 t) volume)
    (hJ₀_cont : ContinuousOn J₀ (Ici 0)) (hJ₀_mono : MonotoneOn J₀ (Ici 0)) :
    (∀ T ≥ 0,
        TendstoUniformlyOn (volterraIter Φ ξ J₀) (volterraCumForce Φ ξ J₀) atTop (Icc 0 T)) ∧
      ContinuousOn (volterraCumForce Φ ξ J₀) (Ici 0) ∧
      MonotoneOn (volterraCumForce Φ ξ J₀) (Ici 0) ∧
      (∀ t ≥ 0, volterraCumForce Φ ξ J₀ t = volterraOp Φ ξ J₀ (volterraCumForce Φ ξ J₀) t) ∧
      (∀ u : ℝ → ℝ, ContinuousOn u (Ici 0) →
        (∀ t ≥ 0, u t = volterraOp Φ ξ J₀ u t) → ∀ t ≥ 0, u t = volterraCumForce Φ ξ J₀ t) := by
  have hp := volterra_iter_props hΦ_lip hΦ_mono hΦ_nonneg hΦ_le_one hξ_nonneg hξ_int
    hJ₀_cont hJ₀_mono
  have hpt_lim : ∀ t ≥ 0,
      Tendsto (fun n ↦ volterraIter Φ ξ J₀ n t) atTop (𝓝 (volterraCumForce Φ ξ J₀ t)) :=
    fun t ht ↦ volterraCumForce_apply Φ ξ J₀ t ▸
      tendsto_atTop_ciSup (monotone_nat_of_le_succ fun n ↦ (hp n).2.2.1 t ht)
        ⟨(∫ a in (0 : ℝ)..t, ξ a) + J₀ t, by rintro _ ⟨n, rfl⟩; exact (hp n).2.2.2 t ht⟩
  have hunif : ∀ T ≥ 0,
      TendstoUniformlyOn (volterraIter Φ ξ J₀) (volterraCumForce Φ ξ J₀) atTop (Icc 0 T) := by
    intro T hT
    rcases exists_bielecki_weight hξ_nonneg hT (hξ_int T hT) with ⟨lam, hlam_pos, hlam⟩
    have hw_cont : ContinuousOn
        (fun s ↦ Real.exp (-lam * s) * |volterraIter Φ ξ J₀ 1 s - volterraIter Φ ξ J₀ 0 s|)
        (Icc 0 T) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        (((hp 1).1.sub (hp 0).1).abs.mono Icc_subset_Ici_self)
    rcases isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT) hw_cont with ⟨s₀, _, hs₀⟩
    set M₀ := Real.exp (-lam * s₀) * |volterraIter Φ ξ J₀ 1 s₀ - volterraIter Φ ξ J₀ 0 s₀|
    have hM₀ : 0 ≤ M₀ := mul_nonneg (Real.exp_nonneg _) (abs_nonneg _)
    have hstep_n : ∀ n : ℕ, ∀ t ∈ Icc 0 T,
        Real.exp (-lam * t) * |volterraIter Φ ξ J₀ (n + 1) t - volterraIter Φ ξ J₀ n t| ≤
          (1 / 2 : ℝ) ^ n * M₀ := by
      intro n; induction n with
      | zero => intro t ht; rw [pow_zero, one_mul]; exact hs₀ ht
      | succ n ih =>
        intro t ht; rw [volterraIter_succ, volterraIter_succ (n := n)]
        exact (bielecki_step (J₀ := J₀) hΦ_lip hΦ_nonneg hΦ_le_one hξ_nonneg hξ_int
          (hp (n + 1)).1 (hp n).1 hT hlam_pos (mul_nonneg (by positivity) hM₀) hlam ih t ht)
          |>.trans_eq (by rw [pow_succ]; ring)
    set C := Real.exp (lam * T) * M₀
    have hC : 0 ≤ C := mul_nonneg (Real.exp_nonneg _) hM₀
    have hdiff_n : ∀ n : ℕ, ∀ t ∈ Icc 0 T,
        volterraIter Φ ξ J₀ (n + 1) t - volterraIter Φ ξ J₀ n t ≤ C * (1 / 2 : ℝ) ^ n := by
      intro n t ht
      have h1 := mul_le_mul_of_nonneg_left (hstep_n n t ht) (Real.exp_nonneg (lam * t))
      have h2 : |volterraIter Φ ξ J₀ (n + 1) t - volterraIter Φ ξ J₀ n t| =
          Real.exp (lam * t) * (Real.exp (-lam * t) *
            |volterraIter Φ ξ J₀ (n + 1) t - volterraIter Φ ξ J₀ n t|) := by
        rw [← mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_mul]
      calc volterraIter Φ ξ J₀ (n + 1) t - volterraIter Φ ξ J₀ n t
          ≤ Real.exp (lam * t) * ((1 / 2 : ℝ) ^ n * M₀) := (le_abs_self _).trans (h2 ▸ h1)
        _ ≤ C * (1 / 2 : ℝ) ^ n := (mul_le_mul_of_nonneg_right
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hlam_pos.le))
            (mul_nonneg (by positivity) hM₀)).trans_eq (by dsimp only [C]; ring)
    have htele : ∀ N m : ℕ, ∀ t ∈ Icc 0 T,
        volterraIter Φ ξ J₀ (N + m) t - volterraIter Φ ξ J₀ N t ≤
          C * (2 * (1 / 2 : ℝ) ^ N - 2 * (1 / 2 : ℝ) ^ (N + m)) := by
      intro N m; induction m with
      | zero => intro _ _; simp
      | succ m ih =>
        intro t ht
        have hsplit : volterraIter Φ ξ J₀ (N + (m + 1)) t - volterraIter Φ ξ J₀ N t =
            (volterraIter Φ ξ J₀ (N + m + 1) t - volterraIter Φ ξ J₀ (N + m) t) +
              (volterraIter Φ ξ J₀ (N + m) t - volterraIter Φ ξ J₀ N t) := by
          rw [← Nat.add_assoc]; ring
        rw [hsplit]
        exact (add_le_add (hdiff_n (N + m) t ht) (ih t ht)).trans_eq
          (by rw [← Nat.add_assoc, pow_succ]; ring)
    have htail : ∀ N : ℕ, ∀ t ∈ Icc 0 T,
        |volterraCumForce Φ ξ J₀ t - volterraIter Φ ξ J₀ N t| ≤ 2 * C * (1 / 2 : ℝ) ^ N := by
      intro N t ht
      have hge : volterraIter Φ ξ J₀ N t ≤ volterraCumForce Φ ξ J₀ t :=
        ge_of_tendsto (hpt_lim t ht.1) (eventually_ge_atTop N |>.mono fun k hk ↦
          (monotone_nat_of_le_succ fun n ↦ (hp n).2.2.1 t ht.1) hk)
      rw [abs_of_nonneg (sub_nonneg.mpr hge)]
      refine le_of_tendsto (((hpt_lim t ht.1).comp (tendsto_add_atTop_nat N)).sub_const _)
        (Eventually.of_forall fun m ↦ ?_)
      dsimp only [Function.comp_apply]; rw [Nat.add_comm]
      exact (htele N m t ht).trans
        (by linarith [mul_nonneg hC (by positivity : (0 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ (N + m))])
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    have h0 : Tendsto (fun N : ℕ ↦ 2 * C * (1 / 2 : ℝ) ^ N) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (2 * C)
    filter_upwards [h0.eventually (Iio_mem_nhds hε)] with N hN t ht
    rw [Real.dist_eq]; exact (htail N t ht).trans_lt hN
  have hcont : ContinuousOn (volterraCumForce Φ ξ J₀) (Ici 0) := fun t₀ ht₀ ↦
    (((hunif (t₀ + 1) (by linarith [mem_Ici.mp ht₀])).continuousOn
      (Eventually.of_forall fun n ↦ (hp n).1.mono Icc_subset_Ici_self).frequently)
      |>.continuousWithinAt ⟨ht₀, by linarith⟩).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset
        (inter_mem_nhdsWithin (Ici 0) (isOpen_Iio.mem_nhds (by linarith : t₀ < t₀ + 1)))
        fun x hx ↦ ⟨hx.1, hx.2.le⟩)
  have hmono : MonotoneOn (volterraCumForce Φ ξ J₀) (Ici 0) := fun t₁ ht₁ t₂ ht₂ h12 ↦
    le_of_tendsto_of_tendsto (hpt_lim t₁ ht₁) (hpt_lim t₂ ht₂)
      (Eventually.of_forall fun n ↦ (hp n).2.1 ht₁ ht₂ h12)
  have hfp : ∀ t ≥ 0,
      volterraCumForce Φ ξ J₀ t = volterraOp Φ ξ J₀ (volterraCumForce Φ ξ J₀) t := by
    intro t ht
    set G : ℕ → ℝ → ℝ := fun n a ↦ Φ (volterraIter Φ ξ J₀ n (t - a)) * ξ a
    have hGm : ∀ n, AEStronglyMeasurable (G n) (volume.restrict (Ioc 0 t)) := fun n ↦
      (volterra_intervalIntegrable hΦ_lip hΦ_nonneg hΦ_le_one hξ_nonneg
        hξ_int (hp n).1 le_rfl ht le_rfl).1.aestronglyMeasurable
    have hint_lim : Tendsto (fun n ↦ (∫ a in Ioc 0 t, G n a) + J₀ t) atTop
        (𝓝 (volterraOp Φ ξ J₀ (volterraCumForce Φ ξ J₀) t)) := by
      rw [volterraOp_apply, intervalIntegral.integral_of_le ht]
      refine (tendsto_integral_of_dominated_convergence (F := G) ξ hGm
        ((hξ_int t ht).mono_set Ioc_subset_Icc_self) (fun _ ↦ ?_) ?_).add_const (J₀ t)
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
        simp only [G, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (hΦ_nonneg _) (hξ_nonneg a ha.1.le))]
        exact mul_le_of_le_one_left (hξ_nonneg a ha.1.le) (hΦ_le_one _)
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
        exact ((hΦ_lip.continuous.tendsto _).comp
          (hpt_lim (t - a) (sub_nonneg.mpr ha.2))).mul_const (ξ a)
    exact tendsto_nhds_unique
      (((hpt_lim t ht).comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
        simp [G, Function.comp_apply, intervalIntegral.integral_of_le ht])
      hint_lim
  refine ⟨hunif, hcont, hmono, hfp, fun u hu_cont hu_fp t ht ↦ ?_⟩
  rcases exists_bielecki_weight hξ_nonneg ht (hξ_int t ht) with ⟨lam, hlam_pos, hlam⟩
  have hw_cont : ContinuousOn (fun s ↦ Real.exp (-lam * s) * |u s - volterraCumForce Φ ξ J₀ s|)
      (Icc 0 t) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      ((hu_cont.sub hcont).abs.mono Icc_subset_Ici_self)
  rcases isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht) hw_cont with ⟨s₀, hs₀, hs₀_max⟩
  have hstep := bielecki_step (J₀ := J₀) hΦ_lip hΦ_nonneg hΦ_le_one hξ_nonneg hξ_int hu_cont
    hcont ht hlam_pos (mul_nonneg (Real.exp_nonneg _) (abs_nonneg _)) hlam hs₀_max s₀ hs₀
  rw [← hu_fp s₀ hs₀.1, ← hfp s₀ hs₀.1] at hstep
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (nonpos_of_mul_nonpos_right
    ((hs₀_max ⟨ht, le_rfl⟩).trans (by linarith)) (Real.exp_pos _)))

/-- When $J_0(t) \le J_0^\infty$ for all $t \ge 0$, every Volterra Picard iterate is bounded above
by the corresponding scalar final-size iterate, and `volterraCumForce Φ ξ J₀ t` is bounded above by
`finalSizeCurve (fun y ↦ R₀ * Φ y) J₀_inf`. -/
theorem volterraIter_le_finalSizeIter {Φ ξ J₀ : ℝ → ℝ} {J₀_inf : ℝ} (hΦ_lip : LipschitzWith 1 Φ)
    (hΦ_mono : Monotone Φ) (hΦ_nonneg : ∀ y, 0 ≤ Φ y) (hΦ_le_one : ∀ y, Φ y ≤ 1)
    (hξ_nonneg : ∀ a ≥ 0, 0 ≤ ξ a) (hξ_int_Ici : IntegrableOn ξ (Ici 0) volume)
    (hJ₀_cont : ContinuousOn J₀ (Ici 0)) (hJ₀_le : ∀ t ≥ 0, J₀ t ≤ J₀_inf) :
    let R₀ := ∫ a in Ici (0 : ℝ), ξ a
    let F := fun y ↦ R₀ * Φ y
    (∀ n : ℕ, ∀ t ≥ 0, volterraIter Φ ξ J₀ n t ≤ finalSizeIter F n J₀_inf) ∧
      ∀ t ≥ 0, volterraCumForce Φ ξ J₀ t ≤ finalSizeCurve F J₀_inf := by
  intro R₀ F
  have hξ_int : ∀ t ≥ 0, IntegrableOn ξ (Icc 0 t) volume := fun _ _ ↦
    hξ_int_Ici.mono_set Icc_subset_Ici_self
  have hR₀_nn : 0 ≤ R₀ := setIntegral_nonneg measurableSet_Ici hξ_nonneg
  have hξ_le_R₀ : ∀ t ≥ 0, (∫ a in (0 : ℝ)..t, ξ a) ≤ R₀ := fun t ht ↦ by
    rw [intervalIntegral.integral_of_le ht]
    exact setIntegral_mono_set hξ_int_Ici
      ((ae_restrict_iff' measurableSet_Ici).mpr (ae_of_all _ hξ_nonneg))
      (Eventually.of_forall fun _ hx ↦ hx.1.le)
  have hiter_le : ∀ n : ℕ, ∀ t ≥ 0, volterraIter Φ ξ J₀ n t ≤ finalSizeIter F n J₀_inf := by
    intro n; induction n with
    | zero => intro t ht; rw [volterraIter_zero, finalSizeIter_zero]; exact hJ₀_le t ht
    | succ n ih =>
      intro t ht; rw [volterraIter_succ, volterraOp_apply, finalSizeIter_succ]
      refine add_le_add ?_ (hJ₀_le t ht)
      calc (∫ a in (0 : ℝ)..t, Φ (volterraIter Φ ξ J₀ n (t - a)) * ξ a)
          ≤ ∫ a in (0 : ℝ)..t, Φ (finalSizeIter F n J₀_inf) * ξ a :=
            intervalIntegral.integral_mono_on ht
              (volterra_intervalIntegrable hΦ_lip hΦ_nonneg hΦ_le_one hξ_nonneg hξ_int
                (volterraIter_continuousOn hΦ_lip hΦ_nonneg hΦ_le_one hξ_nonneg hξ_int hJ₀_cont n)
                le_rfl ht le_rfl)
              (((uIcc_of_le ht ▸ hξ_int t ht).intervalIntegrable).const_mul _)
              fun a ha ↦ mul_le_mul_of_nonneg_right
                (hΦ_mono (ih _ (sub_nonneg.mpr ha.2))) (hξ_nonneg a ha.1)
        _ = Φ (finalSizeIter F n J₀_inf) * ∫ a in (0 : ℝ)..t, ξ a :=
            intervalIntegral.integral_const_mul _ _
        _ ≤ F (finalSizeIter F n J₀_inf) := by
            dsimp only [F]; rw [mul_comm R₀]
            exact mul_le_mul_of_nonneg_left (hξ_le_R₀ t ht) (hΦ_nonneg _)
  have hz_bdd : BddAbove (range fun n ↦ finalSizeIter F n J₀_inf) := ⟨R₀ + J₀_inf, by
    rintro _ ⟨n, rfl⟩; dsimp only; cases n with
    | zero => rw [finalSizeIter_zero]; linarith
    | succ k => rw [finalSizeIter_succ]; linarith [mul_le_of_le_one_right hR₀_nn (hΦ_le_one
        (finalSizeIter F k J₀_inf))]⟩
  exact ⟨hiter_le, fun t ht ↦ by
    rw [volterraCumForce_apply, finalSizeCurve_apply]
    exact ciSup_le fun n ↦ (hiter_le n t ht).trans (le_ciSup hz_bdd n)⟩

/-- For a continuous, monotone response $\Phi : \mathbb{R} \to [0, 1]$ and $R_0, J_0^\infty \ge 0$,
`finalSizeCurve (fun y ↦ R₀ * Φ y) J₀_inf` is the least nonnegative solution of
$z = R_0 \Phi(z) + J_0^\infty$. -/
theorem isLeast_volterraKernel_fixedPoint {Φ : ℝ → ℝ} (hΦ_cont : Continuous Φ)
    (hΦ_mono : Monotone Φ) (hΦ_nonneg : ∀ y, 0 ≤ Φ y) (hΦ_le_one : ∀ y, Φ y ≤ 1)
    {R₀ J₀_inf : ℝ} (hR₀ : 0 ≤ R₀) (hJ₀_inf : 0 ≤ J₀_inf) :
    let F := fun y ↦ R₀ * Φ y
    IsLeast {z ∈ Ici 0 | z = F z + J₀_inf} (finalSizeCurve F J₀_inf) := by
  intro F
  have hF_nn : ∀ y, 0 ≤ F y := fun y ↦ mul_nonneg hR₀ (hΦ_nonneg y)
  have hF_le : ∀ y, F y ≤ R₀ := fun y ↦ mul_le_of_le_one_right hR₀ (hΦ_le_one y)
  have hF_mono : Monotone F := fun _ _ h12 ↦ mul_le_mul_of_nonneg_left (hΦ_mono h12) hR₀
  have hz_step : ∀ n : ℕ, finalSizeIter F n J₀_inf ≤ finalSizeIter F (n + 1) J₀_inf := fun n ↦ by
    induction n with
    | zero => rw [finalSizeIter_succ, finalSizeIter_zero]; linarith [hF_nn J₀_inf]
    | succ _ ih => rw [finalSizeIter_succ, finalSizeIter_succ]; linarith [hF_mono ih]
  have hz_bdd : BddAbove (range fun n ↦ finalSizeIter F n J₀_inf) := ⟨R₀ + J₀_inf, by
    rintro _ ⟨n, rfl⟩; dsimp only; cases n with
    | zero => rw [finalSizeIter_zero]; linarith
    | succ k => rw [finalSizeIter_succ]; linarith [hF_le (finalSizeIter F k J₀_inf)]⟩
  have hz_lim : Tendsto (fun n ↦ finalSizeIter F n J₀_inf) atTop (𝓝 (finalSizeCurve F J₀_inf)) :=
    finalSizeCurve_apply F J₀_inf ▸ tendsto_atTop_ciSup (monotone_nat_of_le_succ hz_step) hz_bdd
  have h0_le : J₀_inf ≤ finalSizeCurve F J₀_inf := by
    rw [finalSizeCurve_apply]; have h := le_ciSup hz_bdd 0; rwa [finalSizeIter_zero] at h
  have hz_fp : finalSizeCurve F J₀_inf = F (finalSizeCurve F J₀_inf) + J₀_inf :=
    tendsto_nhds_unique
      (by simpa only [finalSizeIter_succ, Function.comp_def] using
        (tendsto_add_atTop_iff_nat 1).mpr hz_lim)
      ((((hΦ_cont.const_mul R₀ : Continuous F).tendsto _).comp hz_lim).add_const J₀_inf
        |>.congr fun _ ↦ rfl)
  refine ⟨⟨hJ₀_inf.trans h0_le, hz_fp⟩, fun z ⟨_, hfix⟩ ↦ ?_⟩
  rw [finalSizeCurve_apply]; refine ciSup_le fun n ↦ ?_
  induction n with
  | zero => rw [finalSizeIter_zero]; linarith [hF_nn z]
  | succ _ ih => rw [finalSizeIter_succ, hfix]; exact add_le_add_left (hF_mono ih) _

/-- Asymptotic final-size convergence for the general Volterra equation: as $t \to \infty$,
`volterraCumForce Φ ξ J₀ t` converges to `finalSizeCurve (fun y ↦ R₀ * Φ y) J₀_inf`, which solves
the scalar final-size equation. -/
theorem volterra_finalSize_tendsto {Φ ξ J₀ : ℝ → ℝ} {J₀_inf : ℝ} (hΦ_lip : LipschitzWith 1 Φ)
    (hΦ_mono : Monotone Φ) (hΦ_nonneg : ∀ y, 0 ≤ Φ y) (hΦ_le_one : ∀ y, Φ y ≤ 1)
    (hξ_nonneg : ∀ a ≥ 0, 0 ≤ ξ a) (hξ_int_Ici : IntegrableOn ξ (Ici 0) volume)
    (hJ₀_cont : ContinuousOn J₀ (Ici 0)) (hJ₀_mono : MonotoneOn J₀ (Ici 0))
    (hJ₀_lim : Tendsto J₀ atTop (𝓝 J₀_inf)) :
    let R₀ := ∫ a in Ici (0 : ℝ), ξ a
    let F := fun y ↦ R₀ * Φ y
    Tendsto (volterraCumForce Φ ξ J₀) atTop (𝓝 (finalSizeCurve F J₀_inf)) ∧
      finalSizeCurve F J₀_inf = F (finalSizeCurve F J₀_inf) + J₀_inf := by
  intro R₀ F
  have hξ_int : ∀ t ≥ 0, IntegrableOn ξ (Icc 0 t) volume := fun _ _ ↦
    hξ_int_Ici.mono_set Icc_subset_Ici_self
  have hwp := volterra_wellPosed hΦ_lip hΦ_mono hΦ_nonneg hΦ_le_one hξ_nonneg hξ_int
    hJ₀_cont hJ₀_mono
  have hp := volterra_iter_props hΦ_lip hΦ_mono hΦ_nonneg hΦ_le_one hξ_nonneg hξ_int
    hJ₀_cont hJ₀_mono
  set J := volterraCumForce Φ ξ J₀
  have hJ₀_le : ∀ t ≥ 0, J₀ t ≤ J₀_inf := fun t ht ↦
    ge_of_tendsto hJ₀_lim (eventually_ge_atTop t |>.mono fun s hs ↦ hJ₀_mono ht (ht.trans hs) hs)
  have hR₀_nn : 0 ≤ R₀ := setIntegral_nonneg measurableSet_Ici hξ_nonneg
  have hdom := volterraIter_le_finalSizeIter hΦ_lip hΦ_mono hΦ_nonneg hΦ_le_one hξ_nonneg
    hξ_int_Ici hJ₀_cont hJ₀_le
  have hbdd_img : BddAbove (J '' Ici 0) :=
    ⟨finalSizeCurve F J₀_inf, by rintro _ ⟨t, ht, rfl⟩; exact hdom.2 t ht⟩
  have hne_img : (J '' Ici 0).Nonempty := ⟨J 0, 0, le_rfl, rfl⟩
  set J_inf := sSup (J '' Ici 0)
  have hJ_le_inf : ∀ t ≥ 0, J t ≤ J_inf := fun t ht ↦ le_csSup hbdd_img ⟨t, ht, rfl⟩
  have hJ_lim : Tendsto J atTop (𝓝 J_inf) := by
    rw [tendsto_order]; refine ⟨fun b hb ↦ ?_, fun b hb ↦ eventually_ge_atTop 0 |>.mono fun t ht ↦
      (hJ_le_inf t ht).trans_lt hb⟩
    rcases (lt_csSup_iff hbdd_img hne_img).mp hb with ⟨_, ⟨t₀, ht₀, rfl⟩, hbt₀⟩
    exact eventually_ge_atTop t₀ |>.mono fun t ht ↦ hbt₀.trans_le (hwp.2.2.1 ht₀ (ht₀.trans ht) ht)
  set K : ℝ → ℝ → ℝ := fun t a ↦ Set.indicator (Ioc 0 t) (fun s ↦ Φ (J (max (t - s) 0)) * ξ s) a
  have hK_lim : Tendsto (fun t ↦ ∫ a in Ici (0 : ℝ), K t a) atTop
      (𝓝 (∫ a in Ici (0 : ℝ), Φ J_inf * ξ a)) := by
    refine tendsto_integral_filter_of_dominated_convergence (F := K) ξ
      (eventually_ge_atTop (0 : ℝ) |>.mono fun t _ ↦ ?_)
      (eventually_ge_atTop (0 : ℝ) |>.mono fun t _ ↦ ?_) hξ_int_Ici ?_
    · exact (((hΦ_lip.continuous.comp (hwp.2.1.comp_continuous
        ((continuous_const.sub continuous_id).max continuous_const) fun _ ↦ le_max_right _ _))
        |>.aestronglyMeasurable.restrict).mul hξ_int_Ici.aestronglyMeasurable).indicator
        measurableSet_Ioc
    · filter_upwards [ae_restrict_mem measurableSet_Ici] with a ha
      by_cases hmem : a ∈ Ioc 0 t
      · simp only [K, Set.indicator_of_mem hmem, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (hΦ_nonneg _) (hξ_nonneg a ha))]
        exact mul_le_of_le_one_left (hξ_nonneg a ha) (hΦ_le_one _)
      · simp [K, Set.indicator_of_notMem hmem, hξ_nonneg a ha]
    · have hae0 : ∀ᵐ a : ℝ ∂volume, a ≠ 0 := by rw [ae_iff]; simp [measure_singleton]
      filter_upwards [ae_restrict_mem measurableSet_Ici, ae_restrict_of_ae hae0] with a ha hne
      have ha_pos : 0 < a := lt_of_le_of_ne ha hne.symm
      refine (((hΦ_lip.continuous.tendsto J_inf).comp
        (hJ_lim.comp (tendsto_atTop_add_const_right atTop (-a) tendsto_id))).mul_const (ξ a))
        |>.congr' (eventually_ge_atTop (a + 1) |>.mono fun t ht ↦ ?_)
      have hmem : a ∈ Ioc 0 t := ⟨ha_pos, by linarith⟩
      dsimp only [K, Function.comp_apply, id_eq]
      rw [Set.indicator_of_mem hmem, max_eq_left (by linarith), sub_eq_add_neg]
  have hK_eq_J : ∀ᶠ t in atTop, (∫ a in Ici (0 : ℝ), K t a) + J₀ t = J t :=
    eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ by
      have hinter : Ici (0 : ℝ) ∩ Ioc 0 t = Ioc 0 t := inter_eq_right.mpr fun _ hx ↦ hx.1.le
      rw [show (∫ a in Ici (0 : ℝ), K t a) = ∫ a in (0 : ℝ)..t, Φ (J (t - a)) * ξ a by
        simp only [K, setIntegral_indicator measurableSet_Ioc, hinter,
          intervalIntegral.integral_of_le ht]
        exact setIntegral_congr_fun measurableSet_Ioc fun a ha ↦ by
          rw [max_eq_left (sub_nonneg.mpr ha.2)], hwp.2.2.2.1 t ht, volterraOp_apply]
  have hJ_inf_fp : J_inf = F J_inf + J₀_inf := by
    have heq := tendsto_nhds_unique hJ_lim ((hK_lim.add hJ₀_lim).congr' hK_eq_J)
    rwa [integral_const_mul, mul_comm] at heq
  have hz_le_Jinf : ∀ n : ℕ, finalSizeIter F n J₀_inf ≤ J_inf := fun n ↦ by
    induction n with
    | zero =>
      rw [finalSizeIter_zero]
      refine le_of_tendsto hJ₀_lim (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ ?_)
      refine (?_ : J₀ t ≤ J t).trans (hJ_le_inf t ht)
      rw [show J t = ⨆ k : ℕ, volterraIter Φ ξ J₀ k t from volterraCumForce_apply Φ ξ J₀ t,
        ← congrFun (volterraIter_zero Φ ξ J₀) t]
      exact le_ciSup ⟨(∫ a in (0 : ℝ)..t, ξ a) + J₀ t,
        by rintro _ ⟨k, rfl⟩; exact (hp k).2.2.2 t ht⟩ 0
    | succ _ ih =>
      rw [finalSizeIter_succ, hJ_inf_fp]
      exact add_le_add_left (mul_le_mul_of_nonneg_left (hΦ_mono ih) hR₀_nn) _
  have hJinf_eq_z : J_inf = finalSizeCurve F J₀_inf :=
    le_antisymm (csSup_le hne_img <| by rintro _ ⟨t, ht, rfl⟩; exact hdom.2 t ht)
      (finalSizeCurve_apply F J₀_inf ▸ ciSup_le hz_le_Jinf)
  exact ⟨hJinf_eq_z ▸ hJ_lim, hJinf_eq_z ▸ hJ_inf_fp⟩

/-! ### Fixed-resistance Volterra equation and final-size limit -/

private lemma fixedVolterraOp_eq_volterraOp (ξ : ℝ → ℝ) (m : ℝ) (J₀ J : ℝ → ℝ) :
    fixedVolterraOp ξ m J₀ J = volterraOp (fun y ↦ skellam (posPart (y - m))) ξ J₀ J :=
  funext fun t ↦ by simp [fixedVolterraOp_apply, volterraOp_apply]

private lemma fixedVolterraIter_apply_eq (ξ : ℝ → ℝ) (m : ℝ) (J₀ : ℝ → ℝ) :
    ∀ n, fixedVolterraIter ξ m J₀ n = volterraIter (fun y ↦ skellam (posPart (y - m))) ξ J₀ n
  | 0 => (fixedVolterraIter_zero ξ m J₀).trans (volterraIter_zero _ ξ J₀).symm
  | n + 1 => by
      rw [fixedVolterraIter_succ, volterraIter_succ, fixedVolterraIter_apply_eq ξ m J₀ n,
        fixedVolterraOp_eq_volterraOp]

private lemma fixedCumForce_eq_volterraCumForce (ξ : ℝ → ℝ) (m : ℝ) (J₀ : ℝ → ℝ) :
    fixedCumForce ξ m J₀ = volterraCumForce (fun y ↦ skellam (posPart (y - m))) ξ J₀ :=
  funext fun t ↦ by simp [fixedCumForce_apply, volterraCumForce_apply, fixedVolterraIter_apply_eq]

private lemma fixedPhi_mono (m : ℝ) : Monotone (fun y ↦ skellam (posPart (y - m))) :=
  skellam_mono.comp (posPart_mono.comp fun _ _ hab ↦ sub_le_sub_right hab m)
private lemma fixedPhi_nonneg (m y : ℝ) : 0 ≤ skellam (posPart (y - m)) :=
  skellam_nonneg (posPart_nonneg _)
private lemma fixedPhi_le_one (m y : ℝ) : skellam (posPart (y - m)) ≤ 1 := skellam_le_one _

/-- Order-preservation of `fixedVolterraOp` on continuous functions on $[0, \infty)$. -/
theorem fixedVolterraOp_mono {ξ J₀ J J' : ℝ → ℝ} (m : ℝ) (hξ_nonneg : ∀ a ≥ 0, 0 ≤ ξ a)
    (hξ_int : ∀ t ≥ 0, IntegrableOn ξ (Icc 0 t) volume) (hJ : ContinuousOn J (Ici 0))
    (hJ' : ContinuousOn J' (Ici 0)) (hJJ' : ∀ t ≥ 0, J t ≤ J' t) {t : ℝ} (ht : 0 ≤ t) :
    fixedVolterraOp ξ m J₀ J t ≤ fixedVolterraOp ξ m J₀ J' t := by
  rw [fixedVolterraOp_eq_volterraOp, fixedVolterraOp_eq_volterraOp]
  exact volterraOp_mono (lipschitzWith_skellam_posPart m) (fixedPhi_mono m) (fixedPhi_nonneg m)
    (fixedPhi_le_one m) hξ_nonneg hξ_int hJ hJ' hJJ' ht

/-- `fixedVolterraOp` maps continuous increasing functions to increasing functions on
$[0, \infty)$. -/
theorem fixedVolterraOp_monotoneOn {ξ J₀ J : ℝ → ℝ} (m : ℝ) (hξ_nonneg : ∀ a ≥ 0, 0 ≤ ξ a)
    (hξ_int : ∀ t ≥ 0, IntegrableOn ξ (Icc 0 t) volume) (hJ₀_mono : MonotoneOn J₀ (Ici 0))
    (hJ : ContinuousOn J (Ici 0)) (hJ_mono : MonotoneOn J (Ici 0)) :
    MonotoneOn (fixedVolterraOp ξ m J₀ J) (Ici 0) :=
  fixedVolterraOp_eq_volterraOp ξ m J₀ J ▸ volterraOp_monotoneOn (lipschitzWith_skellam_posPart m)
    (fixedPhi_mono m) (fixedPhi_nonneg m) (fixedPhi_le_one m) hξ_nonneg hξ_int hJ₀_mono hJ hJ_mono

/-- `fixedVolterraOp` preserves continuity on $[0, \infty)$. -/
theorem fixedVolterraOp_continuousOn {ξ J₀ J : ℝ → ℝ} (m : ℝ) (hξ_nonneg : ∀ a ≥ 0, 0 ≤ ξ a)
    (hξ_int : ∀ t ≥ 0, IntegrableOn ξ (Icc 0 t) volume) (hJ₀_cont : ContinuousOn J₀ (Ici 0))
    (hJ : ContinuousOn J (Ici 0)) : ContinuousOn (fixedVolterraOp ξ m J₀ J) (Ici 0) :=
  fixedVolterraOp_eq_volterraOp ξ m J₀ J ▸ volterraOp_continuousOn (lipschitzWith_skellam_posPart m)
    (fixedPhi_nonneg m) (fixedPhi_le_one m) hξ_nonneg hξ_int hJ₀_cont hJ

/-- Upper bound $G(J)(t) \le \int_0^t \xi(a) \, da + J_0(t)$ on $[0, \infty)$. -/
theorem fixedVolterraOp_le_integral_add {ξ J₀ J : ℝ → ℝ} (m : ℝ) (hξ_nonneg : ∀ a ≥ 0, 0 ≤ ξ a)
    (hξ_int : ∀ t ≥ 0, IntegrableOn ξ (Icc 0 t) volume) (hJ : ContinuousOn J (Ici 0))
    {t : ℝ} (ht : 0 ≤ t) : fixedVolterraOp ξ m J₀ J t ≤ (∫ a in (0 : ℝ)..t, ξ a) + J₀ t :=
  fixedVolterraOp_eq_volterraOp ξ m J₀ J ▸ volterraOp_le_integral_add
    (lipschitzWith_skellam_posPart m) (fixedPhi_nonneg m) (fixedPhi_le_one m) hξ_nonneg hξ_int hJ ht

/-- Uniform convergence on $[0, T]$ of `fixedVolterraIter` to `fixedCumForce`. -/
theorem tendstoUniformlyOn_fixedVolterraIter {ξ J₀ : ℝ → ℝ} (m : ℝ)
    (hξ_nonneg : ∀ a ≥ 0, 0 ≤ ξ a) (hξ_int : ∀ t ≥ 0, IntegrableOn ξ (Icc 0 t) volume)
    (hJ₀_cont : ContinuousOn J₀ (Ici 0)) (hJ₀_mono : MonotoneOn J₀ (Ici 0)) {T : ℝ} (hT : 0 ≤ T) :
    TendstoUniformlyOn (fixedVolterraIter ξ m J₀) (fixedCumForce ξ m J₀) atTop (Icc 0 T) := by
  rw [funext (fixedVolterraIter_apply_eq ξ m J₀), fixedCumForce_eq_volterraCumForce]
  exact (volterra_wellPosed (lipschitzWith_skellam_posPart m) (fixedPhi_mono m)
    (fixedPhi_nonneg m) (fixedPhi_le_one m) hξ_nonneg hξ_int hJ₀_cont hJ₀_mono).1 T hT

/-- Continuity of `fixedCumForce ξ m J₀` on $[0, \infty)$. -/
theorem continuousOn_fixedCumForce {ξ J₀ : ℝ → ℝ} (m : ℝ) (hξ_nonneg : ∀ a ≥ 0, 0 ≤ ξ a)
    (hξ_int : ∀ t ≥ 0, IntegrableOn ξ (Icc 0 t) volume) (hJ₀_cont : ContinuousOn J₀ (Ici 0))
    (hJ₀_mono : MonotoneOn J₀ (Ici 0)) : ContinuousOn (fixedCumForce ξ m J₀) (Ici 0) :=
  fixedCumForce_eq_volterraCumForce ξ m J₀ ▸ (volterra_wellPosed (lipschitzWith_skellam_posPart m)
    (fixedPhi_mono m) (fixedPhi_nonneg m) (fixedPhi_le_one m) hξ_nonneg hξ_int hJ₀_cont
    hJ₀_mono).2.1

/-- Monotonicity of `fixedCumForce ξ m J₀` on $[0, \infty)$. -/
theorem monotoneOn_fixedCumForce {ξ J₀ : ℝ → ℝ} (m : ℝ) (hξ_nonneg : ∀ a ≥ 0, 0 ≤ ξ a)
    (hξ_int : ∀ t ≥ 0, IntegrableOn ξ (Icc 0 t) volume) (hJ₀_cont : ContinuousOn J₀ (Ici 0))
    (hJ₀_mono : MonotoneOn J₀ (Ici 0)) : MonotoneOn (fixedCumForce ξ m J₀) (Ici 0) :=
  fixedCumForce_eq_volterraCumForce ξ m J₀ ▸ (volterra_wellPosed (lipschitzWith_skellam_posPart m)
    (fixedPhi_mono m) (fixedPhi_nonneg m) (fixedPhi_le_one m) hξ_nonneg hξ_int hJ₀_cont
    hJ₀_mono).2.2.1

/-- Fixed-point equation for `fixedCumForce ξ m J₀` on $[0, \infty)$. -/
theorem fixedCumForce_eq_fixedVolterraOp {ξ J₀ : ℝ → ℝ} (m : ℝ) (hξ_nonneg : ∀ a ≥ 0, 0 ≤ ξ a)
    (hξ_int : ∀ t ≥ 0, IntegrableOn ξ (Icc 0 t) volume) (hJ₀_cont : ContinuousOn J₀ (Ici 0))
    (hJ₀_mono : MonotoneOn J₀ (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    fixedCumForce ξ m J₀ t = fixedVolterraOp ξ m J₀ (fixedCumForce ξ m J₀) t := by
  rw [fixedCumForce_eq_volterraCumForce, fixedVolterraOp_eq_volterraOp]
  exact (volterra_wellPosed (lipschitzWith_skellam_posPart m) (fixedPhi_mono m)
    (fixedPhi_nonneg m) (fixedPhi_le_one m) hξ_nonneg hξ_int hJ₀_cont hJ₀_mono).2.2.2.1 t ht

/-- Global uniqueness of continuous solutions to the fixed-resistance Volterra equation. -/
theorem eq_fixedCumForce_of_fixedVolterraOp {ξ J₀ u : ℝ → ℝ} (m : ℝ)
    (hξ_nonneg : ∀ a ≥ 0, 0 ≤ ξ a) (hξ_int : ∀ t ≥ 0, IntegrableOn ξ (Icc 0 t) volume)
    (hJ₀_cont : ContinuousOn J₀ (Ici 0)) (hJ₀_mono : MonotoneOn J₀ (Ici 0))
    (hu_cont : ContinuousOn u (Ici 0)) (hu_eq : ∀ t ≥ 0, u t = fixedVolterraOp ξ m J₀ u t)
    {t : ℝ} (ht : 0 ≤ t) : u t = fixedCumForce ξ m J₀ t :=
  fixedCumForce_eq_volterraCumForce ξ m J₀ ▸ (volterra_wellPosed (lipschitzWith_skellam_posPart m)
    (fixedPhi_mono m) (fixedPhi_nonneg m) (fixedPhi_le_one m) hξ_nonneg hξ_int hJ₀_cont
    hJ₀_mono).2.2.2.2 u hu_cont (fun s hs ↦ fixedVolterraOp_eq_volterraOp ξ m J₀ u ▸ hu_eq s hs)
    t ht

/-- When $J_0(t) \le m$ for all $t \ge 0$, no secondary infections occur and $J(t) = J_0(t)$. -/
theorem fixedCumForce_eq_of_le_resistance {ξ J₀ : ℝ → ℝ} {m : ℝ}
    (hJ₀_le : ∀ t ≥ 0, J₀ t ≤ m) {t : ℝ} (ht : 0 ≤ t) : fixedCumForce ξ m J₀ t = J₀ t := by
  have hiter : ∀ n : ℕ, ∀ s ≥ 0, fixedVolterraIter ξ m J₀ n s = J₀ s := fun n ↦ by
    induction n with
    | zero => intro _ _; rw [fixedVolterraIter_zero]
    | succ n ih =>
      intro s hs; rw [fixedVolterraIter_succ, fixedVolterraOp_apply,
        (intervalIntegral.integral_congr fun a ha ↦ by
          rw [uIcc_of_le hs] at ha; rw [ih (s - a) (sub_nonneg.mpr ha.2),
            posPart_of_nonpos (sub_nonpos.mpr (hJ₀_le _ (sub_nonneg.mpr ha.2))), skellam_zero,
            zero_mul]).trans intervalIntegral.integral_zero, zero_add]
  rw [fixedCumForce_apply]; simp_rw [hiter _ t ht, ciSup_const]

/-- Domination of `fixedVolterraIter` and `fixedCumForce` by the scalar final-size recursion. -/
theorem fixedVolterraIter_le_finalSizeIter {ξ J₀ : ℝ → ℝ} {m J₀_inf : ℝ}
    (hξ_nonneg : ∀ a ≥ 0, 0 ≤ ξ a) (hξ_int : IntegrableOn ξ (Ici 0) volume)
    (hJ₀_cont : ContinuousOn J₀ (Ici 0)) (hJ₀_le : ∀ t ≥ 0, J₀ t ≤ J₀_inf) :
    let R₀ := ∫ a in Ici (0 : ℝ), ξ a
    (∀ n : ℕ, ∀ t ≥ 0,
        fixedVolterraIter ξ m J₀ n t ≤ finalSizeIter (fixedKernel R₀ m) n J₀_inf) ∧
      ∀ t ≥ 0, fixedCumForce ξ m J₀ t ≤ finalSizeCurve (fixedKernel R₀ m) J₀_inf := by
  intro R₀; rw [funext (fixedVolterraIter_apply_eq ξ m J₀), fixedCumForce_eq_volterraCumForce,
    fixedKernel_def R₀ m]
  exact volterraIter_le_finalSizeIter (lipschitzWith_skellam_posPart m) (fixedPhi_mono m)
    (fixedPhi_nonneg m) (fixedPhi_le_one m) hξ_nonneg hξ_int hJ₀_cont hJ₀_le

/-- Least nonnegative fixed-point property of `finalSizeCurve (fixedKernel R₀ m) J₀_inf`. -/
theorem isLeast_fixedKernel_fixedPoint {R₀ J₀_inf : ℝ} (m : ℝ) (hR₀ : 0 ≤ R₀)
    (hJ₀_inf : 0 ≤ J₀_inf) : IsLeast {z ∈ Ici 0 | z = fixedKernel R₀ m z + J₀_inf}
      (finalSizeCurve (fixedKernel R₀ m) J₀_inf) :=
  fixedKernel_def R₀ m ▸ isLeast_volterraKernel_fixedPoint
    (lipschitzWith_skellam_posPart m).continuous (fixedPhi_mono m) (fixedPhi_nonneg m)
    (fixedPhi_le_one m) hR₀ hJ₀_inf

/-- Asymptotic convergence of `fixedCumForce` to `finalSizeCurve (fixedKernel R₀ m) J₀_inf`. -/
theorem tendsto_fixedCumForce_atTop {ξ J₀ : ℝ → ℝ} {m J₀_inf : ℝ}
    (hξ_nonneg : ∀ a ≥ 0, 0 ≤ ξ a) (hξ_int : IntegrableOn ξ (Ici 0) volume)
    (hJ₀_cont : ContinuousOn J₀ (Ici 0)) (hJ₀_mono : MonotoneOn J₀ (Ici 0))
    (hJ₀_lim : Tendsto J₀ atTop (𝓝 J₀_inf)) :
    let R₀ := ∫ a in Ici (0 : ℝ), ξ a
    Tendsto (fixedCumForce ξ m J₀) atTop (𝓝 (finalSizeCurve (fixedKernel R₀ m) J₀_inf)) ∧
      finalSizeCurve (fixedKernel R₀ m) J₀_inf =
        fixedKernel R₀ m (finalSizeCurve (fixedKernel R₀ m) J₀_inf) + J₀_inf := by
  intro R₀; rw [fixedCumForce_eq_volterraCumForce, fixedKernel_def R₀ m]
  exact volterra_finalSize_tendsto (lipschitzWith_skellam_posPart m) (fixedPhi_mono m)
    (fixedPhi_nonneg m) (fixedPhi_le_one m) hξ_nonneg hξ_int hJ₀_cont hJ₀_mono hJ₀_lim

end Papers.arxiv_2409_17278
