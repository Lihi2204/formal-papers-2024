module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Austin Brown, Jeffrey S. Rosenthal, "Upper
   and lower bounds on the subgeometric convergence of adaptive Markov chain Monte Carlo",
   arXiv:2411.17084, https://arxiv.org/abs/2411.17084. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_17084.UpperBounds

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Adaptive Independent Metropolis–Hastings Sampler: Kernel and Lower Bounds

This module formalizes the adaptive independent Metropolis–Hastings (IMH) sampler on $[0, \infty)$
with standard exponential target $\pi(dx) = e^{-x}\,\mathbf{1}_{[0, \infty)}(x)\,dx$ and lighter-
tailed exponential proposals $\gamma e^{-\gamma y}\,\mathbf{1}_{[0, \infty)}(y)\,dy$ for tuning
parameters $\gamma \in (\gamma_{\min}, \gamma_{\max})$ ($1 < \gamma_{\min} < \gamma_{\max}$),
from Austin Brown and Jeffrey S. Rosenthal, *Upper and lower bounds on the subgeometric convergence
of adaptive Markov chain Monte Carlo* (`arXiv:2411.17084`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2411_17084.imhTargetMeasure`, `Papers.arxiv_2411_17084.imhAcceptProb`,
  `Papers.arxiv_2411_17084.imhRejectProb`, `Papers.arxiv_2411_17084.imhKernel`:
  standard exponential target measure on `Ici (0 : ℝ)`, IMH acceptance and rejection functions,
  and parameterized IMH Markov kernel family with exact tail and detailed-balance stationarity.
* `Papers.arxiv_2411_17084.imh_exp_accept_integral_eq`,
  `Papers.arxiv_2411_17084.imhKernel_integral_exp_sub`,
  `Papers.arxiv_2411_17084.imhKernel_exp_drift_le`,
  `Papers.arxiv_2411_17084.proposition_lb_imh`,
  `Papers.arxiv_2411_17084.proposition_lb_imh_tv`,
  `Papers.arxiv_2411_17084.proposition_lb_imh_boundedWasserstein`:
  exact exponential-moment identity, uniform polynomial moment growth bound, and polynomial lower
  bounds uniformly over all adaptation plans and couplings.

## Source correspondence

* `subgeometric_adaptive_mcmc.tex`, `\label{section:toy_example}`
  (lines 829–968):
  - `\eqref{eq:mhi}` (lines 836–849): `imhTargetMeasure`, `imhAcceptProb`, `imhRejectProb`,
    `imhKernel`, `kernelAt_imhKernel_invariant`.
  - `\label{proposition:lb_imh}`, `\eqref{eq:mhi_identity}`, `\eqref{eq:mhi_drift}`
    (lines 852–937): `imh_exp_accept_integral_eq`, `imhKernel_integral_exp_sub`,
    `imhKernel_exp_drift_le`, `proposition_lb_imh`, `proposition_lb_imh_tv`,
    `proposition_lb_imh_boundedWasserstein`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace Papers.arxiv_2411_17084

/-! ### 1. Exponential Calculus and Subtype Measure Helpers on `Ici (0 : ℝ)` -/

section SubtypeMeasureHelpers

private lemma measurableEmbedding_coe_Ici :
    MeasurableEmbedding (Subtype.val : Ici (0 : ℝ) → ℝ) :=
  MeasurableEmbedding.subtype_coe measurableSet_Ici

private lemma map_coe_comap_Ici :
    (Measure.comap (Subtype.val : Ici (0 : ℝ) → ℝ) volume).map (Subtype.val : Ici (0 : ℝ) → ℝ) =
      volume.restrict (Ici (0 : ℝ)) := by
  rw [measurableEmbedding_coe_Ici.map_comap, Subtype.range_coe]

private instance instSigmaFiniteComapIci :
    SigmaFinite (Measure.comap (Subtype.val : Ici (0 : ℝ) → ℝ) volume) := by
  refine ⟨⟨⟨fun n ↦ {x : Ici (0 : ℝ) | x.1 ≤ n}, fun _ ↦ trivial, fun n ↦ ?_, ?_⟩⟩⟩
  · rw [measurableEmbedding_coe_Ici.comap_apply]
    have hsub : Subtype.val '' {x : Ici (0 : ℝ) | x.1 ≤ (n : ℝ)} = Icc (0 : ℝ) n := by
      ext y
      simp only [mem_image, mem_ofPred_eq, Subtype.exists, mem_Ici, mem_Icc]
      exact ⟨fun ⟨u, hu0, hun, huy⟩ ↦ ⟨huy ▸ hu0, huy ▸ hun⟩,
        fun ⟨hy0, hyn⟩ ↦ ⟨y, hy0, hyn, rfl⟩⟩
    rw [hsub, Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  · ext x
    simp only [mem_iUnion, mem_ofPred_eq, mem_univ, iff_true]
    exact exists_nat_ge x.1

lemma lintegral_comap_Ici_coe {h : ℝ → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ x : Ici (0 : ℝ), h x.1 ∂Measure.comap (Subtype.val : Ici (0 : ℝ) → ℝ) volume =
      ∫⁻ y in Ici (0 : ℝ), h y := by
  rw [← map_coe_comap_Ici, lintegral_map hh measurable_subtype_coe]

private lemma integrable_comap_Ici_coe {h : ℝ → ℝ} (hh : Measurable h) :
    Integrable (fun x : Ici (0 : ℝ) ↦ h x.1)
        (Measure.comap (Subtype.val : Ici (0 : ℝ) → ℝ) volume) ↔
      IntegrableOn h (Ici (0 : ℝ)) volume := by
  rw [IntegrableOn, ← map_coe_comap_Ici]
  exact (integrable_map_measure hh.aestronglyMeasurable measurable_subtype_coe.aemeasurable).symm

private lemma integral_comap_Ici_coe (h : ℝ → ℝ) :
    ∫ x : Ici (0 : ℝ), h x.1 ∂Measure.comap (Subtype.val : Ici (0 : ℝ) → ℝ) volume =
      ∫ y in Ici (0 : ℝ), h y := by
  by_cases hh : AEStronglyMeasurable h (volume.restrict (Ici (0 : ℝ)))
  · rw [← map_coe_comap_Ici] at hh ⊢
    exact (integral_map measurable_subtype_coe.aemeasurable hh).symm
  · rw [← map_coe_comap_Ici] at hh
    have hh' : ¬ AEStronglyMeasurable (fun x : Ici (0 : ℝ) ↦ h x.1)
        (Measure.comap (Subtype.val : Ici (0 : ℝ) → ℝ) volume) := fun hc ↦
      hh (measurableEmbedding_coe_Ici.aestronglyMeasurable_map_iff.mpr hc)
    rw [integral_non_aestronglyMeasurable hh', ← map_coe_comap_Ici,
      integral_non_aestronglyMeasurable hh]

/-- Improper integral $\int_a^\infty e^{-c y}\,dy = c^{-1} e^{-c a}$ and integrability on
$[a, \infty)$ for $c > 0$. -/
lemma integrableOn_and_integral_Ici_exp_neg_mul {c : ℝ} (hc : 0 < c) (a : ℝ) :
    IntegrableOn (fun y : ℝ ↦ Real.exp (-c * y)) (Ici a) volume ∧
      ∫ y in Ici a, Real.exp (-c * y) = c⁻¹ * Real.exp (-c * a) := by
  have heq_fn : (fun y : ℝ ↦ Real.exp (-c * y)) = fun y : ℝ ↦ Real.exp ((-c) * y) := by
    ext y; ring_nf
  have hint_Ioi : IntegrableOn (fun y : ℝ ↦ Real.exp (-c * y)) (Ioi a) volume := by
    rw [heq_fn]
    exact integrableOn_exp_mul_Ioi (neg_neg_of_pos hc) a
  have hint_Ici : IntegrableOn (fun y : ℝ ↦ Real.exp (-c * y)) (Ici a) volume := by
    rwa [IntegrableOn, ← restrict_Ioi_eq_restrict_Ici]
  refine ⟨hint_Ici, ?_⟩
  rw [integral_Ici_eq_integral_Ioi, heq_fn, integral_exp_mul_Ioi (neg_neg_of_pos hc) a]
  field_simp [hc.ne']

/-- Normalized exponential density integral $\int_0^\infty c e^{-c y}\,dy = 1$ for $c > 0$. -/
lemma integrableOn_and_integral_Ici_zero_mul_exp_neg {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun y : ℝ ↦ c * Real.exp (-c * y)) (Ici (0 : ℝ)) volume ∧
      ∫ y in Ici (0 : ℝ), c * Real.exp (-c * y) = 1 := by
  obtain ⟨hint, hval⟩ := integrableOn_and_integral_Ici_exp_neg_mul hc 0
  refine ⟨hint.const_mul c, ?_⟩
  rw [integral_Ici_eq_integral_Ioi] at hval ⊢
  rw [integral_const_mul, hval, mul_zero, Real.exp_zero, mul_one, mul_inv_cancel₀ hc.ne']

end SubtypeMeasureHelpers

/-! ### 2. Exponential Target Measure and IMH Kernel Family -/

section IMHKernel

/-- **Standard exponential target measure** $\pi(dx) = e^{-x}\,\mathbf{1}_{[0, \infty)}(x)\,dx$ on
`Ici (0 : ℝ)`. -/
def imhTargetMeasure : Measure (Ici (0 : ℝ)) :=
  (Measure.comap (Subtype.val : Ici (0 : ℝ) → ℝ) volume).withDensity
    (fun x ↦ ENNReal.ofReal (Real.exp (-x.1)))

/-- Unfolding formula for `imhTargetMeasure`. -/
theorem imhTargetMeasure_def :
    imhTargetMeasure =
      (Measure.comap (Subtype.val : Ici (0 : ℝ) → ℝ) volume).withDensity
        (fun x ↦ ENNReal.ofReal (Real.exp (-x.1))) :=
  rfl

/-- `imhTargetMeasure` is a probability measure on `Ici (0 : ℝ)`. -/
instance instIsProbabilityMeasureImhTargetMeasure : IsProbabilityMeasure imhTargetMeasure := by
  refine ⟨?_⟩
  rw [imhTargetMeasure, withDensity_apply _ .univ, Measure.restrict_univ,
    lintegral_comap_Ici_coe (h := fun y ↦ ENNReal.ofReal (Real.exp (-y))) (by fun_prop)]
  obtain ⟨hint, hval⟩ := integrableOn_and_integral_Ici_exp_neg_mul one_pos 0
  have heq : ∀ y : ℝ, Real.exp (-1 * y) = Real.exp (-y) := fun y ↦ by ring_nf
  simp_rw [heq] at hint hval
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
    hval]
  simp

/-- Integration of `fun x : Ici (0 : ℝ) ↦ f x.1` against `imhTargetMeasure` reduces to the
Lebesgue integral $\int_0^\infty f(y) e^{-y}\,dy$. -/
theorem integral_imhTargetMeasure_coe (f : ℝ → ℝ) :
    ∫ x : Ici (0 : ℝ), f x.1 ∂imhTargetMeasure =
      ∫ y in Ici (0 : ℝ), f y * Real.exp (-y) := by
  have hd_meas : Measurable (fun x : Ici (0 : ℝ) ↦ ENNReal.ofReal (Real.exp (-x.1))) := by
    fun_prop
  have hd_lt : ∀ x : Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-x.1)) < ⊤ :=
    fun _ ↦ ENNReal.ofReal_lt_top
  rw [imhTargetMeasure, integral_withDensity_eq_integral_toReal_smul hd_meas (ae_of_all _ hd_lt)]
  have hcongr : (fun x : Ici (0 : ℝ) ↦
      (ENNReal.ofReal (Real.exp (-x.1))).toReal • f x.1) =
      fun x : Ici (0 : ℝ) ↦ f x.1 * Real.exp (-x.1) := by
    ext x
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, mul_comm]
  rw [hcongr, integral_comap_Ici_coe (fun y ↦ f y * Real.exp (-y))]

/-- Integrability criterion for `fun x : Ici (0 : ℝ) ↦ f x.1` under `imhTargetMeasure`. -/
theorem integrable_imhTargetMeasure_coe {f : ℝ → ℝ} (hf : Measurable f) :
    Integrable (fun x : Ici (0 : ℝ) ↦ f x.1) imhTargetMeasure ↔
      IntegrableOn (fun y : ℝ ↦ f y * Real.exp (-y)) (Ici (0 : ℝ)) volume := by
  have hd_meas : Measurable (fun x : Ici (0 : ℝ) ↦ ENNReal.ofReal (Real.exp (-x.1))) := by
    fun_prop
  have hd_lt : ∀ x : Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-x.1)) < ⊤ :=
    fun _ ↦ ENNReal.ofReal_lt_top
  rw [imhTargetMeasure, integrable_withDensity_iff_integrable_smul' hd_meas (ae_of_all _ hd_lt)]
  have hcongr : (fun x : Ici (0 : ℝ) ↦
      (ENNReal.ofReal (Real.exp (-x.1))).toReal • f x.1) =
      fun x : Ici (0 : ℝ) ↦ f x.1 * Real.exp (-x.1) := by
    ext x
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, mul_comm]
  rw [hcongr, integrable_comap_Ici_coe (h := fun y ↦ f y * Real.exp (-y)) (hf.mul (by fun_prop))]

/-- **Exact exponential tail of `imhTargetMeasure`**: for all $r \ge 1$,
$\pi(\{x \ge 0 : e^x \ge r\}) = r^{-1}$. -/
theorem imhTargetMeasure_tail_exp {r : ℝ} (hr : 1 ≤ r) :
    imhTargetMeasure.real {x : Ici (0 : ℝ) | r ≤ Real.exp x.1} = r ^ (-1 : ℝ) := by
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hlog_nonneg : 0 ≤ Real.log r := Real.log_nonneg hr
  let S : Set (Ici (0 : ℝ)) := {x : Ici (0 : ℝ) | r ≤ Real.exp x.1}
  have hS_meas : MeasurableSet S := (Real.continuous_exp.comp continuous_subtype_val).measurable
    measurableSet_Ici
  have hind : ∀ x : Ici (0 : ℝ),
      S.indicator (1 : Ici (0 : ℝ) → ℝ≥0∞) x * ENNReal.ofReal (Real.exp (-x.1)) =
        (Ici (Real.log r)).indicator (fun y ↦ ENNReal.ofReal (Real.exp (-y))) x.1 := fun x ↦ by
    have hiff : r ≤ Real.exp x.1 ↔ Real.log r ≤ x.1 := by
      rw [← Real.log_le_log_iff hr_pos (Real.exp_pos x.1), Real.log_exp]
    by_cases hx : r ≤ Real.exp x.1
    · have hx' : x.1 ∈ Ici (Real.log r) := hiff.mp hx
      rw [indicator_of_mem hx, Pi.one_apply, one_mul, indicator_of_mem hx']
    · have hx' : x.1 ∉ Ici (Real.log r) := fun hm ↦ hx (hiff.mpr hm)
      rw [indicator_of_notMem hx, zero_mul, indicator_of_notMem hx']
  have hmeas_val : imhTargetMeasure S = ENNReal.ofReal (r ^ (-1 : ℝ)) := by
    rw [imhTargetMeasure, withDensity_apply _ hS_meas, ← lintegral_indicator hS_meas]
    have hcongr : (fun x : Ici (0 : ℝ) ↦
        S.indicator (fun x ↦ ENNReal.ofReal (Real.exp (-x.1))) x) =
        fun x : Ici (0 : ℝ) ↦
          (Ici (Real.log r)).indicator (fun y ↦ ENNReal.ofReal (Real.exp (-y))) x.1 := by
      ext x
      rw [← hind x]
      by_cases hx : x ∈ S <;> simp [hx]
    rw [hcongr, lintegral_comap_Ici_coe
        (h := (Ici (Real.log r)).indicator (fun y ↦ ENNReal.ofReal (Real.exp (-y))))
        (Measurable.indicator (by fun_prop) measurableSet_Ici),
      lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
      Ici_inter_Ici, max_eq_left hlog_nonneg]
    obtain ⟨hint, hval⟩ := integrableOn_and_integral_Ici_exp_neg_mul one_pos (Real.log r)
    have heq : ∀ y : ℝ, Real.exp (-1 * y) = Real.exp (-y) := fun y ↦ by ring_nf
    simp_rw [heq] at hint hval
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
      hval, inv_one, one_mul, Real.exp_neg, Real.exp_log hr_pos, Real.rpow_neg_one]
  rw [measureReal_def, hmeas_val, ENNReal.toReal_ofReal (Real.rpow_nonneg hr_pos.le _)]

/-- **IMH acceptance probability** $a_\gamma(x, y) = \min(\exp((\gamma - 1)(y - x)), 1)$. -/
def imhAcceptProb (γ x y : ℝ) : ℝ :=
  min (Real.exp ((γ - 1) * (y - x))) 1

/-- Unfolding formula for `imhAcceptProb`. -/
theorem imhAcceptProb_def (γ x y : ℝ) :
    imhAcceptProb γ x y = min (Real.exp ((γ - 1) * (y - x))) 1 :=
  rfl

/-- `imhAcceptProb γ x y` is nonnegative. -/
@[simp]
theorem imhAcceptProb_nonneg (γ x y : ℝ) : 0 ≤ imhAcceptProb γ x y :=
  le_min (Real.exp_pos _).le zero_le_one

/-- `imhAcceptProb γ x y ≤ 1`. -/
@[simp]
theorem imhAcceptProb_le_one (γ x y : ℝ) : imhAcceptProb γ x y ≤ 1 :=
  min_le_right _ _

/-- When $1 \le \gamma$ and $y \le x$, $a_\gamma(x, y) = \exp((\gamma - 1)(y - x))$. -/
theorem imhAcceptProb_of_le {γ x y : ℝ} (hγ : 1 ≤ γ) (hyx : y ≤ x) :
    imhAcceptProb γ x y = Real.exp ((γ - 1) * (y - x)) := by
  refine min_eq_left (Real.exp_le_one_iff.mpr ?_)
  exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hγ) (sub_nonpos.mpr hyx)

/-- When $1 \le \gamma$ and $x \le y$, $a_\gamma(x, y) = 1$. -/
theorem imhAcceptProb_of_ge {γ x y : ℝ} (hγ : 1 ≤ γ) (hxy : x ≤ y) :
    imhAcceptProb γ x y = 1 := by
  refine min_eq_right (Real.one_le_exp ?_)
  exact mul_nonneg (sub_nonneg.mpr hγ) (sub_nonneg.mpr hxy)

@[fun_prop]
theorem measurable_imhAcceptProb : Measurable (fun p : ℝ × ℝ × ℝ ↦ imhAcceptProb p.1 p.2.1 p.2.2) :=
  (((measurable_fst.sub measurable_const).mul
    (measurable_snd.snd.sub measurable_snd.fst)).exp).min measurable_const

/-- Pointwise detailed-balance symmetry
$e^{-x} a_\gamma(x, y) \gamma e^{-\gamma y} = e^{-y} a_\gamma(y, x) \gamma e^{-\gamma x}$. -/
theorem exp_neg_mul_imhAcceptProb_symm {γ : ℝ} (x y : ℝ) :
    Real.exp (-x) * imhAcceptProb γ x y * (γ * Real.exp (-γ * y)) =
      Real.exp (-y) * imhAcceptProb γ y x * (γ * Real.exp (-γ * x)) := by
  have h1 : ∀ u v : ℝ,
      Real.exp (-u) * imhAcceptProb γ u v * (γ * Real.exp (-γ * v)) =
        γ * min (Real.exp (-(v + γ * u))) (Real.exp (-(u + γ * v))) := fun u v ↦ by
    have hpos : 0 ≤ Real.exp (-u - γ * v) := (Real.exp_pos _).le
    have hcomb : Real.exp (-u) * Real.exp (-γ * v) = Real.exp (-u - γ * v) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (-u) * imhAcceptProb γ u v * (γ * Real.exp (-γ * v))
        = γ * (Real.exp (-u - γ * v) * min (Real.exp ((γ - 1) * (v - u))) 1) := by
          rw [imhAcceptProb_def, ← hcomb]; ring
      _ = γ * min (Real.exp (-u - γ * v) * Real.exp ((γ - 1) * (v - u)))
            (Real.exp (-u - γ * v) * 1) := by
          rw [mul_min_of_nonneg _ _ hpos]
      _ = γ * min (Real.exp (-(v + γ * u))) (Real.exp (-(u + γ * v))) := by
          rw [← Real.exp_add, mul_one]
          congr 2 <;> ring_nf
  rw [h1 x y, h1 y x, min_comm]

lemma integrableOn_imhAccept_proposal {γ : ℝ} (hγ : 0 < γ) (x : ℝ) :
    IntegrableOn (fun y : ℝ ↦ imhAcceptProb γ x y * (γ * Real.exp (-γ * y)))
      (Ici (0 : ℝ)) volume := by
  obtain ⟨hint, _⟩ := integrableOn_and_integral_Ici_zero_mul_exp_neg hγ
  have hm : Measurable (fun y : ℝ ↦ imhAcceptProb γ x y * (γ * Real.exp (-γ * y))) :=
    (measurable_imhAcceptProb.comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))).mul (by fun_prop)
  refine hint.mono' hm.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  have hpos : 0 ≤ imhAcceptProb γ x y * (γ * Real.exp (-γ * y)) :=
    mul_nonneg (imhAcceptProb_nonneg γ x y) (mul_nonneg hγ.le (Real.exp_pos _).le)
  rw [Real.norm_of_nonneg hpos]
  exact mul_le_of_le_one_left (mul_nonneg hγ.le (Real.exp_pos _).le) (imhAcceptProb_le_one γ x y)

private lemma integral_imhAccept_proposal_mem_Icc {γ : ℝ} (hγ : 0 < γ) (x : ℝ) :
    ∫ y in Ici (0 : ℝ), imhAcceptProb γ x y * (γ * Real.exp (-γ * y)) ∈ Icc (0 : ℝ) 1 := by
  refine ⟨setIntegral_nonneg measurableSet_Ici fun y _ ↦
    mul_nonneg (imhAcceptProb_nonneg γ x y) (mul_nonneg hγ.le (Real.exp_pos _).le), ?_⟩
  obtain ⟨hint, hval⟩ := integrableOn_and_integral_Ici_zero_mul_exp_neg hγ
  calc ∫ y in Ici (0 : ℝ), imhAcceptProb γ x y * (γ * Real.exp (-γ * y))
      ≤ ∫ y in Ici (0 : ℝ), γ * Real.exp (-γ * y) :=
        setIntegral_mono (integrableOn_imhAccept_proposal hγ x) hint fun y ↦
          mul_le_of_le_one_left (mul_nonneg hγ.le (Real.exp_pos _).le) (imhAcceptProb_le_one γ x y)
    _ = 1 := hval

/-- **IMH rejection probability**
$R_\gamma(x) = 1 - \int_0^\infty a_\gamma(x, y) \gamma e^{-\gamma y}\,dy$. -/
def imhRejectProb (γ x : ℝ) : ℝ :=
  1 - ∫ y in Ici (0 : ℝ), imhAcceptProb γ x y * (γ * Real.exp (-γ * y))

/-- Unfolding formula for `imhRejectProb`. -/
theorem imhRejectProb_def (γ x : ℝ) :
    imhRejectProb γ x =
      1 - ∫ y in Ici (0 : ℝ), imhAcceptProb γ x y * (γ * Real.exp (-γ * y)) :=
  rfl

/-- For $\gamma > 0$, $R_\gamma(x) \in [0, 1]$. -/
theorem imhRejectProb_mem_Icc {γ : ℝ} (hγ : 0 < γ) (x : ℝ) :
    imhRejectProb γ x ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := integral_imhAccept_proposal_mem_Icc hγ x
  exact ⟨sub_nonneg.mpr h1, sub_le_self 1 h0⟩

/-- Acceptance density on `Ici (0 : ℝ)` for the IMH kernel (exposed for `imhKernel` definition). -/
private def imhAcceptDensity (γ_min γ_max : ℝ)
    (p : Ioo γ_min γ_max × Ici (0 : ℝ)) (y : Ici (0 : ℝ)) : ℝ≥0∞ :=
  if 0 < p.1.1 then
    ENNReal.ofReal (imhAcceptProb p.1.1 p.2.1 y.1 * (p.1.1 * Real.exp (-p.1.1 * y.1)))
  else 0

private lemma measurable_imhAcceptDensity (γ_min γ_max : ℝ) :
    Measurable (Function.uncurry (imhAcceptDensity γ_min γ_max)) := by
  have hcond : MeasurableSet {q : (Ioo γ_min γ_max × Ici (0 : ℝ)) × Ici (0 : ℝ) | 0 < q.1.1.1} :=
    (measurable_subtype_coe.comp measurable_fst.fst) measurableSet_Ioi
  have hbranch : Measurable (fun q : (Ioo γ_min γ_max × Ici (0 : ℝ)) × Ici (0 : ℝ) ↦
      ENNReal.ofReal (imhAcceptProb q.1.1.1 q.1.2.1 q.2.1 *
        (q.1.1.1 * Real.exp (-q.1.1.1 * q.2.1)))) := by
    have hγ : Measurable (fun q : (Ioo γ_min γ_max × Ici (0 : ℝ)) × Ici (0 : ℝ) ↦ q.1.1.1) :=
      measurable_subtype_coe.comp measurable_fst.fst
    have hx : Measurable (fun q : (Ioo γ_min γ_max × Ici (0 : ℝ)) × Ici (0 : ℝ) ↦ q.1.2.1) :=
      measurable_subtype_coe.comp measurable_fst.snd
    have hy : Measurable (fun q : (Ioo γ_min γ_max × Ici (0 : ℝ)) × Ici (0 : ℝ) ↦ q.2.1) :=
      measurable_subtype_coe.comp measurable_snd
    exact ((measurable_imhAcceptProb.comp (hγ.prodMk (hx.prodMk hy))).mul
      (hγ.mul ((hγ.neg.mul hy).exp))).ennreal_ofReal
  exact Measurable.ite hcond hbranch measurable_const

private def imhRejectAtomWeight (γ_min γ_max : ℝ)
    (p : Ioo γ_min γ_max × Ici (0 : ℝ)) : ℝ≥0∞ :=
  if 0 < p.1.1 then ENNReal.ofReal (imhRejectProb p.1.1 p.2.1) else 1

private lemma lintegral_imhAcceptDensity_univ (γ_min γ_max : ℝ)
    (p : Ioo γ_min γ_max × Ici (0 : ℝ)) (hγ : 0 < p.1.1) :
    ∫⁻ y, imhAcceptDensity γ_min γ_max p y
        ∂Measure.comap (Subtype.val : Ici (0 : ℝ) → ℝ) volume =
      ENNReal.ofReal (∫ u in Ici (0 : ℝ),
        imhAcceptProb p.1.1 p.2.1 u * (p.1.1 * Real.exp (-p.1.1 * u))) := by
  have heq : (fun y : Ici (0 : ℝ) ↦ imhAcceptDensity γ_min γ_max p y) =
      fun y : Ici (0 : ℝ) ↦
        ENNReal.ofReal (imhAcceptProb p.1.1 p.2.1 y.1 * (p.1.1 * Real.exp (-p.1.1 * y.1))) := by
    ext y; simp [imhAcceptDensity, hγ]
  have hm : Measurable (fun u : ℝ ↦
      ENNReal.ofReal (imhAcceptProb p.1.1 p.2.1 u * (p.1.1 * Real.exp (-p.1.1 * u)))) :=
    ((measurable_imhAcceptProb.comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))).mul
        (by fun_prop)).ennreal_ofReal
  rw [heq, lintegral_comap_Ici_coe
      (h := fun u ↦ ENNReal.ofReal (imhAcceptProb p.1.1 p.2.1 u * (p.1.1 * Real.exp (-p.1.1 * u))))
      hm,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_imhAccept_proposal hγ p.2.1)
      (ae_of_all _ fun u ↦ mul_nonneg (imhAcceptProb_nonneg _ _ _)
        (mul_nonneg hγ.le (Real.exp_pos _).le))]

private lemma measurable_imhRejectAtomWeight (γ_min γ_max : ℝ) :
    Measurable (imhRejectAtomWeight γ_min γ_max) := by
  have hcond : MeasurableSet {p : Ioo γ_min γ_max × Ici (0 : ℝ) | 0 < p.1.1} :=
    (measurable_subtype_coe.comp measurable_fst) measurableSet_Ioi
  have hlint : Measurable (fun p : Ioo γ_min γ_max × Ici (0 : ℝ) ↦
      ∫⁻ y, imhAcceptDensity γ_min γ_max p y
        ∂Measure.comap (Subtype.val : Ici (0 : ℝ) → ℝ) volume) :=
    (measurable_imhAcceptDensity γ_min γ_max).lintegral_prod_right'
  have heq : imhRejectAtomWeight γ_min γ_max = fun p ↦
      if 0 < p.1.1 then
        ENNReal.ofReal (1 - (∫⁻ y, imhAcceptDensity γ_min γ_max p y
          ∂Measure.comap (Subtype.val : Ici (0 : ℝ) → ℝ) volume).toReal)
      else 1 := by
    ext p
    by_cases hγ : 0 < p.1.1
    · rw [imhRejectAtomWeight, ite_eq_left hγ, ite_eq_left hγ,
        lintegral_imhAcceptDensity_univ γ_min γ_max p hγ,
        ENNReal.toReal_ofReal (integral_imhAccept_proposal_mem_Icc hγ p.2.1).1, imhRejectProb_def]
    · simp [imhRejectAtomWeight, hγ]
  rw [heq]
  exact Measurable.ite hcond
    ((measurable_const.sub hlint.ennreal_toReal).ennreal_ofReal) measurable_const

/-- **Parameterized Independent Metropolis–Hastings Markov kernel** on
`Ioo γ_min γ_max × Ici (0 : ℝ)`: for $\gamma > 0$,
$P_\gamma(x, A) = \int_A a_\gamma(x, y) \gamma e^{-\gamma y}\,dy + R_\gamma(x)\,\delta_x(A)$
(totalized to $\delta_x$ if $\gamma \le 0$). -/
def imhKernel (γ_min γ_max : ℝ) :
    Kernel (Ioo γ_min γ_max × Ici (0 : ℝ)) (Ici (0 : ℝ)) where
  toFun p :=
    (Measure.comap (Subtype.val : Ici (0 : ℝ) → ℝ) volume).withDensity
        (fun y ↦ if 0 < p.1.1 then
          ENNReal.ofReal (imhAcceptProb p.1.1 p.2.1 y.1 * (p.1.1 * Real.exp (-p.1.1 * y.1)))
        else 0) +
      (if 0 < p.1.1 then ENNReal.ofReal (imhRejectProb p.1.1 p.2.1) else 1) • Measure.dirac p.2
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have h1 : Measurable (fun p : Ioo γ_min γ_max × Ici (0 : ℝ) ↦
        ((Measure.comap (Subtype.val : Ici (0 : ℝ) → ℝ) volume).withDensity
          (imhAcceptDensity γ_min γ_max p)) s) := by
      have heq : (fun p : Ioo γ_min γ_max × Ici (0 : ℝ) ↦
          ((Measure.comap (Subtype.val : Ici (0 : ℝ) → ℝ) volume).withDensity
            (imhAcceptDensity γ_min γ_max p)) s) =
          fun p ↦ ∫⁻ y, s.indicator (imhAcceptDensity γ_min γ_max p) y
            ∂Measure.comap (Subtype.val : Ici (0 : ℝ) → ℝ) volume := by
        ext p
        rw [withDensity_apply _ hs, ← lintegral_indicator hs]
      rw [heq]
      have hind_meas : Measurable (Function.uncurry
          fun (p : Ioo γ_min γ_max × Ici (0 : ℝ)) (y : Ici (0 : ℝ)) ↦
            s.indicator (imhAcceptDensity γ_min γ_max p) y) :=
        Measurable.ite (measurable_snd hs) (measurable_imhAcceptDensity γ_min γ_max)
          measurable_const
      exact hind_meas.lintegral_prod_right'
    have h2 : Measurable (fun p : Ioo γ_min γ_max × Ici (0 : ℝ) ↦
        (imhRejectAtomWeight γ_min γ_max p • Measure.dirac p.2) s) := by
      have heq : (fun p : Ioo γ_min γ_max × Ici (0 : ℝ) ↦
          (imhRejectAtomWeight γ_min γ_max p • Measure.dirac p.2) s) =
          fun p ↦ imhRejectAtomWeight γ_min γ_max p * s.indicator 1 p.2 := by
        ext p
        simp [Measure.dirac_apply' _ hs]
      rw [heq]
      exact (measurable_imhRejectAtomWeight γ_min γ_max).mul
        ((measurable_const.indicator hs).comp measurable_snd)
    exact h1.add h2

private lemma imhKernel_apply_def (γ_min γ_max : ℝ) (p : Ioo γ_min γ_max × Ici (0 : ℝ)) :
    imhKernel γ_min γ_max p =
      (Measure.comap (Subtype.val : Ici (0 : ℝ) → ℝ) volume).withDensity
          (imhAcceptDensity γ_min γ_max p) +
        imhRejectAtomWeight γ_min γ_max p • Measure.dirac p.2 :=
  rfl

/-- Evaluation formula for `imhKernel` when $0 < \gamma$. -/
theorem imhKernel_apply_of_pos {γ_min γ_max : ℝ}
    {γ : Ioo γ_min γ_max} (hγ : 0 < γ.1) (x : Ici (0 : ℝ)) :
    imhKernel γ_min γ_max (γ, x) =
      (Measure.comap (Subtype.val : Ici (0 : ℝ) → ℝ) volume).withDensity
        (fun y ↦ ENNReal.ofReal (imhAcceptProb γ.1 x.1 y.1 * (γ.1 * Real.exp (-γ.1 * y.1)))) +
        ENNReal.ofReal (imhRejectProb γ.1 x.1) • Measure.dirac x := by
  rw [imhKernel_apply_def]
  have hd : imhAcceptDensity γ_min γ_max (γ, x) =
      fun y ↦ ENNReal.ofReal (imhAcceptProb γ.1 x.1 y.1 * (γ.1 * Real.exp (-γ.1 * y.1))) := by
    ext y; simp [imhAcceptDensity, hγ]
  have hr : imhRejectAtomWeight γ_min γ_max (γ, x) = ENNReal.ofReal (imhRejectProb γ.1 x.1) := by
    simp [imhRejectAtomWeight, hγ]
  rw [hd, hr]

/-- `imhKernel γ_min γ_max` is a Markov kernel for all `γ_min, γ_max : ℝ`. -/
instance instIsMarkovKernelImhKernel (γ_min γ_max : ℝ) :
    IsMarkovKernel (imhKernel γ_min γ_max) := by
  refine ⟨fun p ↦ ⟨?_⟩⟩
  rw [imhKernel_apply_def, add_apply, withDensity_apply _ .univ, Measure.restrict_univ,
    smul_apply, smul_eq_mul, measure_univ, mul_one]
  by_cases hγ : 0 < p.1.1
  · rw [lintegral_imhAcceptDensity_univ γ_min γ_max p hγ]
    have hr : imhRejectAtomWeight γ_min γ_max p =
        ENNReal.ofReal (imhRejectProb p.1.1 p.2.1) := by
      simp [imhRejectAtomWeight, hγ]
    rw [hr, ← ENNReal.ofReal_add (integral_imhAccept_proposal_mem_Icc hγ p.2.1).1
      (imhRejectProb_mem_Icc hγ p.2.1).1]
    simp [imhRejectProb_def]
  · have hd : imhAcceptDensity γ_min γ_max p = 0 := by ext y; simp [imhAcceptDensity, hγ]
    have hr : imhRejectAtomWeight γ_min γ_max p = 1 := by simp [imhRejectAtomWeight, hγ]
    simp [hd, hr]

/-- **Detailed-balance stationarity of `imhTargetMeasure`**: for every tuning parameter
`γ : Ioo γ_min γ_max`,
`(kernelAt (imhKernel γ_min γ_max) γ) ∘ₘ imhTargetMeasure = imhTargetMeasure`. -/
theorem kernelAt_imhKernel_invariant (γ_min γ_max : ℝ) (γ : Ioo γ_min γ_max) :
    (kernelAt (imhKernel γ_min γ_max) γ) ∘ₘ imhTargetMeasure = imhTargetMeasure := by
  ext A hA
  rw [Measure.bind_apply hA (Kernel.aemeasurable _)]
  simp only [kernelAt_apply]
  by_cases hγ : 0 < γ.1
  · have hrow : ∀ x : Ici (0 : ℝ),
        imhKernel γ_min γ_max (γ, x) A =
          (∫⁻ y, A.indicator 1 y *
            ENNReal.ofReal (imhAcceptProb γ.1 x.1 y.1 * (γ.1 * Real.exp (-γ.1 * y.1)))
              ∂Measure.comap (Subtype.val : Ici (0 : ℝ) → ℝ) volume) +
          ENNReal.ofReal (imhRejectProb γ.1 x.1) * A.indicator 1 x := fun x ↦ by
      rw [imhKernel_apply_of_pos hγ x, add_apply, withDensity_apply _ hA,
        ← lintegral_indicator hA, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hA]
      congr 1
      refine lintegral_congr fun y ↦ ?_
      by_cases hy : y ∈ A <;> simp [hy]
    simp_rw [hrow]
    have hd_meas : Measurable (fun x : Ici (0 : ℝ) ↦ ENNReal.ofReal (Real.exp (-x.1))) := by
      fun_prop
    rw [imhTargetMeasure, lintegral_withDensity_eq_lintegral_mul _ hd_meas]
    · dsimp only [Pi.mul_apply]
      simp_rw [mul_add]
      have hm1_joint : Measurable (Function.uncurry
          fun (x y : Ici (0 : ℝ)) ↦ A.indicator (1 : Ici (0 : ℝ) → ℝ≥0∞) y *
            ENNReal.ofReal (Real.exp (-x.1) * imhAcceptProb γ.1 x.1 y.1 *
              (γ.1 * Real.exp (-γ.1 * y.1)))) := by
        have hγc : Measurable (fun _ : Ici (0 : ℝ) × Ici (0 : ℝ) ↦ γ.1) := measurable_const
        have hxc : Measurable (fun q : Ici (0 : ℝ) × Ici (0 : ℝ) ↦ q.1.1) :=
          measurable_subtype_coe.comp measurable_fst
        have hyc : Measurable (fun q : Ici (0 : ℝ) × Ici (0 : ℝ) ↦ q.2.1) :=
          measurable_subtype_coe.comp measurable_snd
        exact ((measurable_const.indicator hA).comp measurable_snd).mul
          (((hxc.neg.exp.mul (measurable_imhAcceptProb.comp (hγc.prodMk (hxc.prodMk hyc)))).mul
            (hγc.mul (hγc.neg.mul hyc).exp)).ennreal_ofReal)
      have hm2 : Measurable (fun x : Ici (0 : ℝ) ↦
          ENNReal.ofReal (Real.exp (-x.1)) *
            (ENNReal.ofReal (imhRejectProb γ.1 x.1) * A.indicator 1 x)) := by
        have hr_meas : Measurable (fun x : Ici (0 : ℝ) ↦
            ENNReal.ofReal (imhRejectProb γ.1 x.1)) := by
          have heq : (fun x : Ici (0 : ℝ) ↦ ENNReal.ofReal (imhRejectProb γ.1 x.1)) =
              fun x ↦ imhRejectAtomWeight γ_min γ_max (γ, x) := by
            ext x; simp [imhRejectAtomWeight, hγ]
          rw [heq]
          exact (measurable_imhRejectAtomWeight γ_min γ_max).comp
            (measurable_const.prodMk measurable_id)
        exact hd_meas.mul (hr_meas.mul (measurable_const.indicator hA))
      have hpull : ∀ x : Ici (0 : ℝ),
          ENNReal.ofReal (Real.exp (-x.1)) *
            (∫⁻ y, A.indicator 1 y *
              ENNReal.ofReal (imhAcceptProb γ.1 x.1 y.1 * (γ.1 * Real.exp (-γ.1 * y.1)))
                ∂Measure.comap (Subtype.val : Ici (0 : ℝ) → ℝ) volume) =
          ∫⁻ y, A.indicator 1 y *
            ENNReal.ofReal (Real.exp (-x.1) * imhAcceptProb γ.1 x.1 y.1 *
              (γ.1 * Real.exp (-γ.1 * y.1)))
              ∂Measure.comap (Subtype.val : Ici (0 : ℝ) → ℝ) volume := fun x ↦ by
        have hmy : Measurable (fun y : Ici (0 : ℝ) ↦
            A.indicator (1 : Ici (0 : ℝ) → ℝ≥0∞) y *
              ENNReal.ofReal (imhAcceptProb γ.1 x.1 y.1 * (γ.1 * Real.exp (-γ.1 * y.1)))) := by
          have hyc : Measurable (fun y : Ici (0 : ℝ) ↦ y.1) := measurable_subtype_coe
          exact (measurable_const.indicator hA).mul
            (((measurable_imhAcceptProb.comp
              (measurable_const.prodMk (measurable_const.prodMk hyc))).mul
                (measurable_const.mul (measurable_const.mul hyc).exp)).ennreal_ofReal)
        rw [← lintegral_const_mul _ hmy]
        refine lintegral_congr fun y ↦ ?_
        rw [← mul_left_comm (A.indicator 1 y),
          ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc]
      simp_rw [hpull]
      rw [lintegral_add_right _ hm2, lintegral_lintegral_swap hm1_joint.aemeasurable]
      have hsymm : ∀ y : Ici (0 : ℝ),
          (∫⁻ x, A.indicator 1 y *
            ENNReal.ofReal (Real.exp (-x.1) * imhAcceptProb γ.1 x.1 y.1 *
              (γ.1 * Real.exp (-γ.1 * y.1)))
              ∂Measure.comap (Subtype.val : Ici (0 : ℝ) → ℝ) volume) =
          ENNReal.ofReal (Real.exp (-y.1)) * A.indicator 1 y *
            ENNReal.ofReal (∫ u in Ici (0 : ℝ),
              imhAcceptProb γ.1 y.1 u * (γ.1 * Real.exp (-γ.1 * u))) := fun y ↦ by
        have hcongr : (fun x : Ici (0 : ℝ) ↦
            A.indicator (1 : Ici (0 : ℝ) → ℝ≥0∞) y *
              ENNReal.ofReal (Real.exp (-x.1) * imhAcceptProb γ.1 x.1 y.1 *
                (γ.1 * Real.exp (-γ.1 * y.1)))) =
            fun x : Ici (0 : ℝ) ↦
              (ENNReal.ofReal (Real.exp (-y.1)) * A.indicator 1 y) *
                ENNReal.ofReal (imhAcceptProb γ.1 y.1 x.1 * (γ.1 * Real.exp (-γ.1 * x.1))) := by
          ext x
          rw [exp_neg_mul_imhAcceptProb_symm x.1 y.1, mul_assoc (Real.exp (-y.1)),
            ENNReal.ofReal_mul (Real.exp_pos _).le]
          ring
        have hmx : Measurable (fun x : Ici (0 : ℝ) ↦
            ENNReal.ofReal (imhAcceptProb γ.1 y.1 x.1 * (γ.1 * Real.exp (-γ.1 * x.1)))) := by
          have hxc : Measurable (fun x : Ici (0 : ℝ) ↦ x.1) := measurable_subtype_coe
          exact (((measurable_imhAcceptProb.comp
            (measurable_const.prodMk (measurable_const.prodMk hxc))).mul
              (measurable_const.mul (measurable_const.mul hxc).exp)).ennreal_ofReal)
        rw [hcongr, lintegral_const_mul _ hmx]
        congr 1
        have hval := lintegral_imhAcceptDensity_univ γ_min γ_max (γ, y) hγ
        have heq : (fun x : Ici (0 : ℝ) ↦ imhAcceptDensity γ_min γ_max (γ, y) x) =
            fun x : Ici (0 : ℝ) ↦
              ENNReal.ofReal (imhAcceptProb γ.1 y.1 x.1 * (γ.1 * Real.exp (-γ.1 * x.1))) := by
          ext x; simp [imhAcceptDensity, hγ]
        rwa [heq] at hval
      simp_rw [hsymm]
      have hm1' : Measurable (fun y : Ici (0 : ℝ) ↦
          ENNReal.ofReal (Real.exp (-y.1)) * A.indicator 1 y *
            ENNReal.ofReal (∫ u in Ici (0 : ℝ),
              imhAcceptProb γ.1 y.1 u * (γ.1 * Real.exp (-γ.1 * u)))) := by
        have hint_m : Measurable (fun y : Ici (0 : ℝ) ↦
            ENNReal.ofReal (∫ u in Ici (0 : ℝ),
              imhAcceptProb γ.1 y.1 u * (γ.1 * Real.exp (-γ.1 * u)))) := by
          have heq : (fun y : Ici (0 : ℝ) ↦
              ENNReal.ofReal (∫ u in Ici (0 : ℝ),
                imhAcceptProb γ.1 y.1 u * (γ.1 * Real.exp (-γ.1 * u)))) =
              fun y ↦ ∫⁻ z, imhAcceptDensity γ_min γ_max (γ, y) z
                ∂Measure.comap (Subtype.val : Ici (0 : ℝ) → ℝ) volume := by
            ext y; exact (lintegral_imhAcceptDensity_univ γ_min γ_max (γ, y) hγ).symm
          rw [heq]
          exact ((measurable_imhAcceptDensity γ_min γ_max).lintegral_prod_right').comp
            (measurable_const.prodMk measurable_id)
        exact (hd_meas.mul (measurable_const.indicator hA)).mul hint_m
      rw [← lintegral_add_left hm1', withDensity_apply _ hA, ← lintegral_indicator hA]
      refine lintegral_congr fun y ↦ ?_
      have hsum : ENNReal.ofReal (∫ u in Ici (0 : ℝ),
            imhAcceptProb γ.1 y.1 u * (γ.1 * Real.exp (-γ.1 * u))) +
          ENNReal.ofReal (imhRejectProb γ.1 y.1) = 1 := by
        rw [← ENNReal.ofReal_add (integral_imhAccept_proposal_mem_Icc hγ y.1).1
          (imhRejectProb_mem_Icc hγ y.1).1]
        simp [imhRejectProb_def]
      calc ENNReal.ofReal (Real.exp (-y.1)) * A.indicator 1 y *
              ENNReal.ofReal (∫ u in Ici (0 : ℝ),
                imhAcceptProb γ.1 y.1 u * (γ.1 * Real.exp (-γ.1 * u))) +
            ENNReal.ofReal (Real.exp (-y.1)) *
              (ENNReal.ofReal (imhRejectProb γ.1 y.1) * A.indicator 1 y)
          = (ENNReal.ofReal (Real.exp (-y.1)) * A.indicator 1 y) *
              (ENNReal.ofReal (∫ u in Ici (0 : ℝ),
                imhAcceptProb γ.1 y.1 u * (γ.1 * Real.exp (-γ.1 * u))) +
                ENNReal.ofReal (imhRejectProb γ.1 y.1)) := by ring
        _ = ENNReal.ofReal (Real.exp (-y.1)) * A.indicator 1 y := by rw [hsum, mul_one]
        _ = A.indicator (fun z ↦ ENNReal.ofReal (Real.exp (-z.1))) y := by
            by_cases hy : y ∈ A <;> simp [hy]
    · refine Measurable.add ?_ ?_
      · have hmy : Measurable (Function.uncurry
            fun (x y : Ici (0 : ℝ)) ↦ A.indicator (1 : Ici (0 : ℝ) → ℝ≥0∞) y *
              ENNReal.ofReal (imhAcceptProb γ.1 x.1 y.1 * (γ.1 * Real.exp (-γ.1 * y.1)))) := by
          have hγc : Measurable (fun _ : Ici (0 : ℝ) × Ici (0 : ℝ) ↦ γ.1) := measurable_const
          have hxc : Measurable (fun q : Ici (0 : ℝ) × Ici (0 : ℝ) ↦ q.1.1) :=
            measurable_subtype_coe.comp measurable_fst
          have hyc : Measurable (fun q : Ici (0 : ℝ) × Ici (0 : ℝ) ↦ q.2.1) :=
            measurable_subtype_coe.comp measurable_snd
          exact ((measurable_const.indicator hA).comp measurable_snd).mul
            (((measurable_imhAcceptProb.comp (hγc.prodMk (hxc.prodMk hyc))).mul
              (hγc.mul (hγc.neg.mul hyc).exp)).ennreal_ofReal)
        exact hmy.lintegral_prod_right'
      · have hr_meas : Measurable (fun x : Ici (0 : ℝ) ↦
            ENNReal.ofReal (imhRejectProb γ.1 x.1)) := by
          have heq : (fun x : Ici (0 : ℝ) ↦ ENNReal.ofReal (imhRejectProb γ.1 x.1)) =
              fun x ↦ imhRejectAtomWeight γ_min γ_max (γ, x) := by
            ext x; simp [imhRejectAtomWeight, hγ]
          rw [heq]
          exact (measurable_imhRejectAtomWeight γ_min γ_max).comp
            (measurable_const.prodMk measurable_id)
        exact hr_meas.mul (measurable_const.indicator hA)
  · have hrow : ∀ x : Ici (0 : ℝ), imhKernel γ_min γ_max (γ, x) A = A.indicator 1 x := fun x ↦ by
      rw [imhKernel_apply_def, add_apply, withDensity_apply _ hA, smul_apply, smul_eq_mul]
      have hd : imhAcceptDensity γ_min γ_max (γ, x) = 0 := by ext y; simp [imhAcceptDensity, hγ]
      have hr : imhRejectAtomWeight γ_min γ_max (γ, x) = 1 := by
        simp [imhRejectAtomWeight, hγ]
      simp [hd, hr, Measure.dirac_apply' _ hA]
    simp_rw [hrow, lintegral_indicator_one hA]

/-- Integral of `fun y : Ici (0 : ℝ) ↦ f y.1` under `imhKernel γ_min γ_max (γ, x)` when
`0 < γ.1`. -/
theorem integral_imhKernel_coe_of_pos {γ_min γ_max : ℝ}
    {γ : Ioo γ_min γ_max} (hγ : 0 < γ.1) (x : Ici (0 : ℝ))
    {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_int : IntegrableOn (fun y : ℝ ↦
      f y * imhAcceptProb γ.1 x.1 y * (γ.1 * Real.exp (-γ.1 * y))) (Ici (0 : ℝ)) volume) :
    Integrable (fun y : Ici (0 : ℝ) ↦ f y.1) (imhKernel γ_min γ_max (γ, x)) ∧
      ∫ y, f y.1 ∂imhKernel γ_min γ_max (γ, x) =
        (∫ u in Ici (0 : ℝ), f u * imhAcceptProb γ.1 x.1 u * (γ.1 * Real.exp (-γ.1 * u))) +
        f x.1 * imhRejectProb γ.1 x.1 := by
  rw [imhKernel_apply_of_pos hγ x]
  let d : Ici (0 : ℝ) → ℝ≥0∞ :=
    fun y ↦ ENNReal.ofReal (imhAcceptProb γ.1 x.1 y.1 * (γ.1 * Real.exp (-γ.1 * y.1)))
  have hd_meas : Measurable d := by
    have hyc : Measurable (fun y : Ici (0 : ℝ) ↦ y.1) := measurable_subtype_coe
    exact (((measurable_imhAcceptProb.comp
      (measurable_const.prodMk (measurable_const.prodMk hyc))).mul
        (measurable_const.mul (measurable_const.mul hyc).exp)).ennreal_ofReal)
  have hd_lt : ∀ y : Ici (0 : ℝ), d y < ⊤ := fun _ ↦ ENNReal.ofReal_lt_top
  have heq_smul : (fun y : Ici (0 : ℝ) ↦ (d y).toReal • f y.1) =
      fun y : Ici (0 : ℝ) ↦
        f y.1 * imhAcceptProb γ.1 x.1 y.1 * (γ.1 * Real.exp (-γ.1 * y.1)) := by
    ext y
    have hnn : 0 ≤ imhAcceptProb γ.1 x.1 y.1 * (γ.1 * Real.exp (-γ.1 * y.1)) :=
      mul_nonneg (imhAcceptProb_nonneg _ _ _) (mul_nonneg hγ.le (Real.exp_pos _).le)
    rw [ENNReal.toReal_ofReal hnn, smul_eq_mul]
    ring
  have hprod_meas : Measurable (fun u : ℝ ↦
      f u * imhAcceptProb γ.1 x.1 u * (γ.1 * Real.exp (-γ.1 * u))) :=
    (hf_meas.mul
      (measurable_imhAcceptProb.comp
        (measurable_const.prodMk (measurable_const.prodMk measurable_id)))).mul (by fun_prop)
  have hint_wd : Integrable (fun y : Ici (0 : ℝ) ↦ f y.1)
      ((Measure.comap (Subtype.val : Ici (0 : ℝ) → ℝ) volume).withDensity d) := by
    rw [integrable_withDensity_iff_integrable_smul' hd_meas (ae_of_all _ hd_lt), heq_smul,
      integrable_comap_Ici_coe
        (h := fun u ↦ f u * imhAcceptProb γ.1 x.1 u * (γ.1 * Real.exp (-γ.1 * u))) hprod_meas]
    exact hf_int
  have hf_sub : Measurable (fun y : Ici (0 : ℝ) ↦ f y.1) := hf_meas.comp measurable_subtype_coe
  have hint_dirac : Integrable (fun y : Ici (0 : ℝ) ↦ f y.1)
      (ENNReal.ofReal (imhRejectProb γ.1 x.1) • Measure.dirac x) :=
    (integrable_dirac' hf_sub.stronglyMeasurable (by simp)).smul_measure ENNReal.ofReal_ne_top
  refine ⟨hint_wd.add_measure hint_dirac, ?_⟩
  change ∫ y, f y.1 ∂((Measure.comap (Subtype.val : Ici (0 : ℝ) → ℝ) volume).withDensity d +
    ENNReal.ofReal (imhRejectProb γ.1 x.1) • Measure.dirac x) = _
  rw [integral_add_measure hint_wd hint_dirac,
    integral_withDensity_eq_integral_toReal_smul hd_meas (ae_of_all _ hd_lt), heq_smul,
    integral_comap_Ici_coe (fun u ↦ f u * imhAcceptProb γ.1 x.1 u * (γ.1 * Real.exp (-γ.1 * u))),
    integral_smul_measure, integral_dirac' _ x hf_sub.stronglyMeasurable,
    ENNReal.toReal_ofReal (imhRejectProb_mem_Icc hγ x.1).1, smul_eq_mul, mul_comm]

/-- Centered expectation difference `(P_γ g)(x) - g(x)` for `imhKernel` when `0 < γ.1`. -/
theorem integral_imhKernel_sub_self {γ_min γ_max : ℝ}
    {γ : Ioo γ_min γ_max} (hγ : 0 < γ.1) (x : Ici (0 : ℝ))
    {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_int : IntegrableOn (fun y : ℝ ↦
      f y * imhAcceptProb γ.1 x.1 y * (γ.1 * Real.exp (-γ.1 * y))) (Ici (0 : ℝ)) volume) :
    Integrable (fun y : Ici (0 : ℝ) ↦ f y.1) (imhKernel γ_min γ_max (γ, x)) ∧
      (∫ y, f y.1 ∂imhKernel γ_min γ_max (γ, x)) - f x.1 =
        (∫ u in Ici (0 : ℝ), f u * imhAcceptProb γ.1 x.1 u * (γ.1 * Real.exp (-γ.1 * u))) -
          f x.1 * ∫ u in Ici (0 : ℝ), imhAcceptProb γ.1 x.1 u * (γ.1 * Real.exp (-γ.1 * u)) := by
  obtain ⟨hint, hval⟩ := integral_imhKernel_coe_of_pos hγ x hf_meas hf_int
  refine ⟨hint, ?_⟩
  rw [hval, imhRejectProb_def]
  ring

end IMHKernel

/-! ### 3. Exact Exponential Moment Identity and Lower Bounds (Proposition 9) -/

section LowerBoundIMH

/-- **Exact IMH exponential acceptance integral identity**: for $1 < \gamma$, $\alpha < \gamma$,
$\alpha \ne 1$, and $0 \le x$,
$$\int_0^\infty e^{\alpha y} a_\gamma(x, y) \gamma e^{-\gamma y}\,dy =
  \left(\frac{\gamma}{\alpha - 1} + \frac{\gamma}{\gamma - \alpha}\right) e^{-(\gamma - \alpha) x}
  - \frac{\gamma}{\alpha - 1} e^{-(\gamma - 1) x},$$
together with integrability on $[0, \infty)$. -/
theorem imh_exp_accept_integral_eq {γ α x : ℝ}
    (hγ : 1 < γ) (hαγ : α < γ) (hα1 : α ≠ 1) (hx : 0 ≤ x) :
    IntegrableOn (fun y : ℝ ↦ Real.exp (α * y) * imhAcceptProb γ x y * (γ * Real.exp (-γ * y)))
      (Ici (0 : ℝ)) volume ∧
    ∫ y in Ici (0 : ℝ), Real.exp (α * y) * imhAcceptProb γ x y * (γ * Real.exp (-γ * y)) =
      (γ / (α - 1) + γ / (γ - α)) * Real.exp (-(γ - α) * x) -
        (γ / (α - 1)) * Real.exp (-(γ - 1) * x) := by
  have hdiff_pos : 0 < γ - α := sub_pos.mpr hαγ
  have hα1_ne : α - 1 ≠ 0 := sub_ne_zero.mpr hα1
  let F : ℝ → ℝ := fun y ↦ Real.exp (α * y) * imhAcceptProb γ x y * (γ * Real.exp (-γ * y))
  have hsplit_set : Ici (0 : ℝ) = Icc 0 x ∪ Ioi x := (Icc_union_Ioi_eq_Ici hx).symm
  have hleft_eq : EqOn F
      (fun y : ℝ ↦ γ * Real.exp ((1 - γ) * x) * Real.exp ((α - 1) * y)) (Icc 0 x) :=
    fun y hy ↦ by
      dsimp only [F]
      rw [imhAcceptProb_of_le hγ.le hy.2]
      calc Real.exp (α * y) * Real.exp ((γ - 1) * (y - x)) * (γ * Real.exp (-γ * y))
          = γ * (Real.exp (α * y) * Real.exp ((γ - 1) * (y - x)) * Real.exp (-γ * y)) := by ring
        _ = γ * Real.exp (α * y + (γ - 1) * (y - x) + -γ * y) := by
            rw [← Real.exp_add, ← Real.exp_add]
        _ = γ * Real.exp ((1 - γ) * x + (α - 1) * y) := by congr 2; ring
        _ = γ * Real.exp ((1 - γ) * x) * Real.exp ((α - 1) * y) := by
            rw [Real.exp_add]; ring
  have hleft_cont : ContinuousOn
      (fun y : ℝ ↦ γ * Real.exp ((1 - γ) * x) * Real.exp ((α - 1) * y)) (Icc 0 x) := by fun_prop
  have hleft_int : IntegrableOn F (Icc 0 x) volume :=
    (hleft_cont.integrableOn_Icc).congr_fun hleft_eq.symm measurableSet_Icc
  have hleft_val : ∫ y in Icc 0 x, F y =
      (γ / (α - 1)) * Real.exp (-(γ - α) * x) - (γ / (α - 1)) * Real.exp (-(γ - 1) * x) := by
    rw [setIntegral_congr_fun measurableSet_Icc hleft_eq, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hx]
    have hderiv : ∀ y ∈ uIcc 0 x,
        HasDerivAt (fun u : ℝ ↦ (γ * Real.exp ((1 - γ) * x) / (α - 1)) * Real.exp ((α - 1) * u))
          (γ * Real.exp ((1 - γ) * x) * Real.exp ((α - 1) * y)) y := fun y _ ↦ by
      have hd := (((hasDerivAt_id y).const_mul (α - 1)).exp).const_mul
        (γ * Real.exp ((1 - γ) * x) / (α - 1))
      refine hd.congr_deriv ?_
      dsimp only [id_eq]
      field_simp [hα1_ne]
    have hint_iv : IntervalIntegrable
        (fun y : ℝ ↦ γ * Real.exp ((1 - γ) * x) * Real.exp ((α - 1) * y)) volume 0 x :=
      hleft_cont.intervalIntegrable_of_Icc hx
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_iv]
    have hexp1 : Real.exp ((1 - γ) * x) * Real.exp ((α - 1) * x) = Real.exp (-(γ - α) * x) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp2 : Real.exp ((1 - γ) * x) = Real.exp (-(γ - 1) * x) := by congr 1; ring
    rw [mul_zero, Real.exp_zero, mul_one]
    calc (γ * Real.exp ((1 - γ) * x) / (α - 1)) * Real.exp ((α - 1) * x) -
            γ * Real.exp ((1 - γ) * x) / (α - 1)
        = (γ / (α - 1)) * (Real.exp ((1 - γ) * x) * Real.exp ((α - 1) * x)) -
            (γ / (α - 1)) * Real.exp ((1 - γ) * x) := by ring
      _ = (γ / (α - 1)) * Real.exp (-(γ - α) * x) -
            (γ / (α - 1)) * Real.exp (-(γ - 1) * x) := by rw [hexp1, hexp2]
  have hright_eq : EqOn F (fun y : ℝ ↦ γ * Real.exp (-(γ - α) * y)) (Ioi x) := fun y hy ↦ by
    dsimp only [F]
    rw [imhAcceptProb_of_ge hγ.le (mem_Ioi.mp hy).le, mul_one]
    calc Real.exp (α * y) * (γ * Real.exp (-γ * y))
        = γ * (Real.exp (α * y) * Real.exp (-γ * y)) := by ring
      _ = γ * Real.exp (α * y + -γ * y) := by rw [← Real.exp_add]
      _ = γ * Real.exp (-(γ - α) * y) := by congr 2; ring
  obtain ⟨hint_tail_Ici, hval_tail_Ici⟩ := integrableOn_and_integral_Ici_exp_neg_mul hdiff_pos x
  have hint_tail : IntegrableOn (fun y : ℝ ↦ γ * Real.exp (-(γ - α) * y)) (Ioi x) volume := by
    rw [IntegrableOn, restrict_Ioi_eq_restrict_Ici]
    exact hint_tail_Ici.const_mul γ
  have hright_int : IntegrableOn F (Ioi x) volume :=
    hint_tail.congr_fun hright_eq.symm measurableSet_Ioi
  have hright_val : ∫ y in Ioi x, F y = (γ / (γ - α)) * Real.exp (-(γ - α) * x) := by
    rw [setIntegral_congr_fun measurableSet_Ioi hright_eq, integral_const_mul,
      ← integral_Ici_eq_integral_Ioi, hval_tail_Ici]
    ring
  have hint_all : IntegrableOn F (Ici 0) volume := by
    rw [hsplit_set]
    exact hleft_int.union hright_int
  refine ⟨hint_all, ?_⟩
  have hdisj : Disjoint (Icc (0 : ℝ) x) (Ioi x) :=
    (Iic_disjoint_Ioi le_rfl).mono_left Icc_subset_Iic_self
  change ∫ y in Ici (0 : ℝ), F y = _
  rw [hsplit_set, setIntegral_union hdisj measurableSet_Ioi hleft_int hright_int,
    hleft_val, hright_val]
  ring

/-- Acceptance probability integral specialization ($\alpha = 0$): for $1 < \gamma$ and $0 \le x$,
$$\int_0^\infty a_\gamma(x, y) \gamma e^{-\gamma y}\,dy =
  \gamma e^{(1 - \gamma) x} + (1 - \gamma) e^{-\gamma x}.$$ -/
theorem imh_accept_prob_integral_eq {γ x : ℝ} (hγ : 1 < γ) (hx : 0 ≤ x) :
    ∫ y in Ici (0 : ℝ), imhAcceptProb γ x y * (γ * Real.exp (-γ * y)) =
      γ * Real.exp ((1 - γ) * x) + (1 - γ) * Real.exp (-γ * x) := by
  have h0 := (imh_exp_accept_integral_eq hγ (lt_trans zero_lt_one hγ) zero_ne_one hx).2
  simp only [zero_mul, Real.exp_zero, one_mul, zero_sub, sub_zero,
    div_self (lt_trans zero_lt_one hγ).ne'] at h0
  have heq : Real.exp (-(γ - 1) * x) = Real.exp ((1 - γ) * x) := by congr 1; ring
  rw [h0, heq]
  ring

/-- **Exact IMH exponential-moment drift identity**: for $1 < \gamma$, $\alpha < \gamma$,
$\alpha \ne 1$, and $x \in [0, \infty)$,
$$(P_\gamma e^{\alpha \cdot})(x) - e^{\alpha x} =
  \left(\frac{\gamma}{\alpha - 1} + \frac{\gamma}{\gamma - \alpha} + \gamma - 1\right)
    e^{-(\gamma - \alpha) x}
  - \frac{\gamma}{\alpha - 1} e^{-(\gamma - 1) x}
  - \gamma e^{(1 + \alpha - \gamma) x}.$$ -/
theorem imhKernel_integral_exp_sub {γ_min γ_max α : ℝ}
    {γ : Ioo γ_min γ_max} (hγ : 1 < γ.1) (hαγ : α < γ.1) (hα1 : α ≠ 1) (x : Ici (0 : ℝ)) :
    Integrable (fun y : Ici (0 : ℝ) ↦ Real.exp (α * y.1)) (imhKernel γ_min γ_max (γ, x)) ∧
      (∫ y, Real.exp (α * y.1) ∂imhKernel γ_min γ_max (γ, x)) - Real.exp (α * x.1) =
        (γ.1 / (α - 1) + γ.1 / (γ.1 - α) + γ.1 - 1) * Real.exp (-(γ.1 - α) * x.1) -
          (γ.1 / (α - 1)) * Real.exp (-(γ.1 - 1) * x.1) -
          γ.1 * Real.exp ((1 + α - γ.1) * x.1) := by
  obtain ⟨hint_α, hval_α⟩ := imh_exp_accept_integral_eq hγ hαγ hα1 x.2
  have hval_0 := imh_accept_prob_integral_eq hγ x.2
  obtain ⟨hint, hsub⟩ := integral_imhKernel_sub_self (lt_trans zero_lt_one hγ) x
    (f := fun u : ℝ ↦ Real.exp (α * u)) (by fun_prop) hint_α
  refine ⟨hint, ?_⟩
  rw [hsub, hval_α, hval_0]
  have hp1 : Real.exp (α * x.1) * Real.exp ((1 - γ.1) * x.1) =
      Real.exp ((1 + α - γ.1) * x.1) := by
    rw [← Real.exp_add]; congr 1; ring
  have hp2 : Real.exp (α * x.1) * Real.exp (-γ.1 * x.1) =
      Real.exp (-(γ.1 - α) * x.1) := by
    rw [← Real.exp_add]; congr 1; ring
  calc (γ.1 / (α - 1) + γ.1 / (γ.1 - α)) * Real.exp (-(γ.1 - α) * x.1) -
          γ.1 / (α - 1) * Real.exp (-(γ.1 - 1) * x.1) -
          Real.exp (α * x.1) *
            (γ.1 * Real.exp ((1 - γ.1) * x.1) + (1 - γ.1) * Real.exp (-γ.1 * x.1))
      = (γ.1 / (α - 1) + γ.1 / (γ.1 - α)) * Real.exp (-(γ.1 - α) * x.1) -
          γ.1 / (α - 1) * Real.exp (-(γ.1 - 1) * x.1) -
          γ.1 * (Real.exp (α * x.1) * Real.exp ((1 - γ.1) * x.1)) -
          (1 - γ.1) * (Real.exp (α * x.1) * Real.exp (-γ.1 * x.1)) := by ring
    _ = (γ.1 / (α - 1) + γ.1 / (γ.1 - α) + γ.1 - 1) * Real.exp (-(γ.1 - α) * x.1) -
          γ.1 / (α - 1) * Real.exp (-(γ.1 - 1) * x.1) -
          γ.1 * Real.exp ((1 + α - γ.1) * x.1) := by
          rw [hp1, hp2]; ring

/-- **Uniform exponential-moment growth bound** for `α ∈ (1, γ_min)`:
$(P_\gamma e^{\alpha \cdot})(x) - e^{\alpha x} \le
  \frac{\gamma_{\max}}{\alpha - 1} + \frac{\gamma_{\min}}{\gamma_{\min} - \alpha} +
  \gamma_{\max} - 1$. -/
theorem imhKernel_exp_drift_le {γ_min γ_max α : ℝ}
    (hγ_min : 1 < γ_min) (hα : α ∈ Ioo 1 γ_min)
    (γ : Ioo γ_min γ_max) (x : Ici (0 : ℝ)) :
    Integrable (fun _ : Ici (0 : ℝ) ↦ Real.exp x.1 ^ α) (imhKernel γ_min γ_max (γ, x)) ∧
      Integrable (fun y : Ici (0 : ℝ) ↦ Real.exp y.1 ^ α) (imhKernel γ_min γ_max (γ, x)) ∧
      (∫ y, Real.exp y.1 ^ α ∂imhKernel γ_min γ_max (γ, x)) - Real.exp x.1 ^ α ≤
        γ_max / (α - 1) + γ_min / (γ_min - α) + γ_max - 1 := by
  have hγ1 : 1 < γ.1 := lt_trans hγ_min γ.2.1
  have hαγ : α < γ.1 := lt_trans hα.2 γ.2.1
  have hαm1_pos : 0 < α - 1 := sub_pos.mpr hα.1
  have hγmin_sub_pos : 0 < γ_min - α := sub_pos.mpr hα.2
  have hγ_sub_pos : 0 < γ.1 - α := sub_pos.mpr hαγ
  have hrpow : ∀ z : Ici (0 : ℝ), Real.exp z.1 ^ α = Real.exp (α * z.1) := fun z ↦ by
    rw [← Real.exp_mul, mul_comm]
  simp_rw [hrpow]
  obtain ⟨hint, hsub⟩ := imhKernel_integral_exp_sub hγ1 hαγ hα.1.ne' x
  refine ⟨integrable_const _, hint, ?_⟩
  rw [hsub]
  have hexp_le_one : Real.exp (-(γ.1 - α) * x.1) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ_sub_pos.le) x.2)
  have hc_pos : 0 ≤ γ.1 / (α - 1) + γ.1 / (γ.1 - α) + γ.1 - 1 := by
    have : 0 < γ.1 - 1 := sub_pos.mpr hγ1
    have : 0 < γ.1 := lt_trans zero_lt_one hγ1
    linarith [div_pos this hαm1_pos, div_pos this hγ_sub_pos]
  have hterm1 : (γ.1 / (α - 1) + γ.1 / (γ.1 - α) + γ.1 - 1) * Real.exp (-(γ.1 - α) * x.1) ≤
      γ.1 / (α - 1) + γ.1 / (γ.1 - α) + γ.1 - 1 :=
    mul_le_of_le_one_right hc_pos hexp_le_one
  have hfrac1 : γ.1 / (α - 1) ≤ γ_max / (α - 1) :=
    div_le_div_of_nonneg_right γ.2.2.le hαm1_pos.le
  have hfrac2 : γ.1 / (γ.1 - α) ≤ γ_min / (γ_min - α) := by
    rw [div_le_div_iff₀ hγ_sub_pos hγmin_sub_pos]
    nlinarith [γ.2.1]
  have hnonneg2 : 0 ≤ (γ.1 / (α - 1)) * Real.exp (-(γ.1 - 1) * x.1) :=
    mul_nonneg (div_nonneg (lt_trans zero_lt_one hγ1).le hαm1_pos.le) (Real.exp_pos _).le
  have hnonneg3 : 0 ≤ γ.1 * Real.exp ((1 + α - γ.1) * x.1) :=
    mul_nonneg (lt_trans zero_lt_one hγ1).le (Real.exp_pos _).le
  linarith [γ.2.2]

/-- Closed form of `subgeomRateInv` for a positive constant growth function $\phi \equiv c$:
$H_{w_0, c}^{-1}(t) = c t + w_0$ for $w_0 > 0$, $c > 0$, and $t \ge 0$. -/
theorem subgeomRateInv_const {w₀ c t : ℝ} (hw₀ : 0 < w₀) (hc : 0 < c) (ht : 0 ≤ t) :
    subgeomRateInv w₀ (fun _ ↦ c) t = c * t + w₀ := by
  have hconc : ConcaveOn ℝ (Ioi 0) (fun _ : ℝ ↦ c) := concaveOn_const c (convex_Ioi 0)
  have hpos : ∀ v > 0, 0 < (fun _ : ℝ ↦ c) v := fun _ _ ↦ hc
  have hw_ge : w₀ ≤ c * t + w₀ := le_add_of_nonneg_left (mul_nonneg hc.le ht)
  have hH : subgeomRateIntegral w₀ (fun _ ↦ c) (c * t + w₀) = t := by
    rw [subgeomRateIntegral_def, intervalIntegral.integral_const, smul_eq_mul]
    field_simp [hc.ne']
    ring
  have hinv := subgeomRateInv_subgeomRateIntegral hw₀ hconc hpos hw_ge
  rwa [hH] at hinv

/-- Specialization of `lowerBoundConst 1 1 α` for `α > 0`. -/
theorem lowerBoundConst_one_one {α : ℝ} (hα : 0 < α) :
    lowerBoundConst 1 1 α = α ^ (-1 / (α - 1)) - α ^ (-α / (α - 1)) := by
  rw [lowerBoundConst_def, Real.one_rpow, one_mul, one_div]
  rw [Real.inv_rpow hα.le, Real.inv_rpow hα.le, ← Real.rpow_neg hα.le, ← Real.rpow_neg hα.le,
    neg_div, neg_div]

private lemma imh_c_star_pos {γ_min γ_max α : ℝ}
    (hγ_min : 1 < γ_min) (hγ_lt : γ_min < γ_max) (hα : α ∈ Ioo 1 γ_min) :
    0 < γ_max / (α - 1) + γ_min / (γ_min - α) + γ_max - 1 := by
  have hαm1 : 0 < α - 1 := sub_pos.mpr hα.1
  have hγsub : 0 < γ_min - α := sub_pos.mpr hα.2
  have hγmax_pos : 0 < γ_max := lt_trans (lt_trans zero_lt_one hγ_min) hγ_lt
  have hγmin_pos : 0 < γ_min := lt_trans zero_lt_one hγ_min
  linarith [div_pos hγmax_pos hαm1, div_pos hγmin_pos hγsub]

private lemma imh_lb_setup {γ_min γ_max α : ℝ}
    (hγ_min : 1 < γ_min) (hγ_lt : γ_min < γ_max) (hα : α ∈ Ioo 1 γ_min) :
    let W : Ici (0 : ℝ) → ℝ := fun x ↦ Real.exp x.1
    let c_star : ℝ := γ_max / (α - 1) + γ_min / (γ_min - α) + γ_max - 1
    0 < c_star ∧
      (∀ x : Ici (0 : ℝ), 1 ≤ W x) ∧
      (∃ L : ℝ≥0, LipschitzWith L (fun x : Ici (0 : ℝ) ↦ Real.log (W x))) ∧
      (∀ r ≥ 1, 1 * r ^ (-1 : ℝ) ≤ imhTargetMeasure.real {x | r ≤ W x}) ∧
      (∀ (γ : Ioo γ_min γ_max) (x : Ici (0 : ℝ)),
        Integrable (fun y ↦ W y ^ α) (imhKernel γ_min γ_max (γ, x)) ∧
          (∫ y, W y ^ α ∂imhKernel γ_min γ_max (γ, x)) - W x ^ α ≤ c_star) := by
  refine ⟨imh_c_star_pos hγ_min hγ_lt hα, fun x ↦ Real.one_le_exp x.2, ⟨1, fun x y ↦ ?_⟩,
    fun r hr ↦ by rw [one_mul, imhTargetMeasure_tail_exp hr],
    fun γ x ↦ ⟨(imhKernel_exp_drift_le hγ_min hα γ x).2.1,
      (imhKernel_exp_drift_le hγ_min hα γ x).2.2⟩⟩
  simp [Real.log_exp, Subtype.edist_eq]

/-- **Polynomial weak-convergence coupling lower bound for the adaptive IMH sampler**: for
$1 < \gamma_{\min} < \gamma_{\max}$, $\alpha \in (1, \gamma_{\min})$, and $\varepsilon \in (0, 1)$,
with $M_* = \alpha^{-1/(\alpha - 1)} - \alpha^{-\alpha/(\alpha - 1)}$ and
$c_* = \frac{\gamma_{\max}}{\alpha - 1} + \frac{\gamma_{\min}}{\gamma_{\min} - \alpha} +
\gamma_{\max} - 1$, there exists $\delta_\varepsilon \in (0, 1)$ such that for all initial points
$(\gamma_0, x_0) \in (\gamma_{\min}, \gamma_{\max}) \times [0, \infty)$ and $t \in \mathbb{N}$,
every adaptation plan $Q$ and every coupling $\xi$ of the time-$t$ adaptive marginal with $\pi$
has $\delta_\varepsilon$-discrepancy probability at least
$(1 - \varepsilon) M_* / (c_* t + e^{\alpha x_0})^{1 / (\alpha - 1)}$. -/
theorem proposition_lb_imh {γ_min γ_max α ε : ℝ}
    (hγ_min : 1 < γ_min) (hγ_lt : γ_min < γ_max)
    (hα : α ∈ Ioo 1 γ_min) (hε : ε ∈ Ioo (0 : ℝ) 1) :
    let M_star : ℝ := α ^ (-1 / (α - 1)) - α ^ (-α / (α - 1))
    let c_star : ℝ := γ_max / (α - 1) + γ_min / (γ_min - α) + γ_max - 1
    ∃ δ_ε ∈ Ioo (0 : ℝ) 1,
      ∀ (γ₀ : Ioo γ_min γ_max) (x₀ : Ici (0 : ℝ)) (t : ℕ),
        (1 - ε) * M_star / (c_star * t + Real.exp (α * x₀.1)) ^ (1 / (α - 1)) ≤
          sInf ((fun Q : AdaptationPlan (Ioo γ_min γ_max) (Ici (0 : ℝ)) ↦
            sInf ((fun ξ : Measure (Ici (0 : ℝ) × Ici (0 : ℝ)) ↦
              ξ.real {p | δ_ε < dist p.1 p.2}) ''
                {ξ | TauCeti.IsCoupling ξ
                  (adaptiveMarginal (imhKernel γ_min γ_max) Q γ₀ x₀ t) imhTargetMeasure})) ''
            univ) := by
  dsimp only
  let c_star : ℝ := γ_max / (α - 1) + γ_min / (γ_min - α) + γ_max - 1
  obtain ⟨hc_pos, hW_ge, hW_lip, htail, hdrift⟩ := imh_lb_setup hγ_min hγ_lt hα
  obtain ⟨δ_ε, hδ_ε, hlb⟩ := theorem_weak_lb_with_target_tails (imhKernel γ_min γ_max)
    imhTargetMeasure hW_ge hW_lip ⟨zero_lt_one, le_rfl⟩ one_pos hα.1 htail
    (concaveOn_const c_star (convex_Ioi 0)) (fun _ _ ↦ hc_pos) hdrift hε
  refine ⟨δ_ε, hδ_ε, fun γ₀ x₀ t ↦ ?_⟩
  have hspec := hlb γ₀ x₀ t
  have hw₀ : Real.exp x₀.1 ^ α = Real.exp (α * x₀.1) := by rw [← Real.exp_mul, mul_comm]
  rw [lowerBoundConst_one_one (lt_trans zero_lt_one hα.1), hw₀,
    subgeomRateInv_const (Real.exp_pos _) hc_pos (Nat.cast_nonneg t)] at hspec
  exact hspec

/-- **Total-variation companion lower bound for the adaptive IMH sampler**: for all
$1 < \gamma_{\min} < \gamma_{\max}$ and $\alpha \in (1, \gamma_{\min})$,
$\inf_Q \|A_Q^{(t)}(\gamma_0, x_0, \cdot) - \pi\|_{\mathrm{TV}} \ge
M_* / (c_* t + e^{\alpha x_0})^{1 / (\alpha - 1)}$. -/
theorem proposition_lb_imh_tv {γ_min γ_max α : ℝ}
    (hγ_min : 1 < γ_min) (hγ_lt : γ_min < γ_max) (hα : α ∈ Ioo 1 γ_min)
    (γ₀ : Ioo γ_min γ_max) (x₀ : Ici (0 : ℝ)) (t : ℕ) :
    let M_star : ℝ := α ^ (-1 / (α - 1)) - α ^ (-α / (α - 1))
    let c_star : ℝ := γ_max / (α - 1) + γ_min / (γ_min - α) + γ_max - 1
    M_star / (c_star * t + Real.exp (α * x₀.1)) ^ (1 / (α - 1)) ≤
      sInf ((fun Q : AdaptationPlan (Ioo γ_min γ_max) (Ici (0 : ℝ)) ↦
        probTVDist (adaptiveMarginal (imhKernel γ_min γ_max) Q γ₀ x₀ t) imhTargetMeasure) ''
          univ) := by
  dsimp only
  let c_star : ℝ := γ_max / (α - 1) + γ_min / (γ_min - α) + γ_max - 1
  obtain ⟨hc_pos, hW_ge, _, htail, hdrift⟩ := imh_lb_setup hγ_min hγ_lt hα
  have hW_meas : Measurable (fun x : Ici (0 : ℝ) ↦ Real.exp x.1) :=
    Real.continuous_exp.measurable.comp measurable_subtype_coe
  have hlb := theorem_lb_with_target_tails (imhKernel γ_min γ_max) imhTargetMeasure
    hW_meas hW_ge ⟨zero_lt_one, le_rfl⟩ one_pos hα.1 htail
    (concaveOn_const c_star (convex_Ioi 0)) (fun _ _ ↦ hc_pos) hdrift γ₀ x₀ t
  have hw₀ : Real.exp x₀.1 ^ α = Real.exp (α * x₀.1) := by rw [← Real.exp_mul, mul_comm]
  rw [lowerBoundConst_one_one (lt_trans zero_lt_one hα.1), hw₀,
    subgeomRateInv_const (Real.exp_pos _) hc_pos (Nat.cast_nonneg t)] at hlb
  exact hlb

/-- **Bounded-Wasserstein companion lower bound for the adaptive IMH sampler**: for all
$1 < \gamma_{\min} < \gamma_{\max}$ and $\alpha \in (1, \gamma_{\min})$, there exists $M_w > 0$
such that $\inf_Q W_{|\cdot| \wedge 1}(A_Q^{(t)}(\gamma_0, x_0, \cdot), \pi) \ge
M_w / (c_* t + e^{\alpha x_0})^{1 / (\alpha - 1)}$ for all $t \in \mathbb{N}$. -/
theorem proposition_lb_imh_boundedWasserstein {γ_min γ_max α : ℝ}
    (hγ_min : 1 < γ_min) (hγ_lt : γ_min < γ_max) (hα : α ∈ Ioo 1 γ_min)
    (γ₀ : Ioo γ_min γ_max) (x₀ : Ici (0 : ℝ)) :
    let c_star : ℝ := γ_max / (α - 1) + γ_min / (γ_min - α) + γ_max - 1
    ∃ M_w > 0, ∀ t : ℕ,
      M_w / (c_star * t + Real.exp (α * x₀.1)) ^ (1 / (α - 1)) ≤
        sInf ((fun Q : AdaptationPlan (Ioo γ_min γ_max) (Ici (0 : ℝ)) ↦
          boundedWassersteinDist
            (adaptiveMarginal (imhKernel γ_min γ_max) Q γ₀ x₀ t) imhTargetMeasure) '' univ) := by
  dsimp only
  let c_star : ℝ := γ_max / (α - 1) + γ_min / (γ_min - α) + γ_max - 1
  obtain ⟨hc_pos, hW_ge, hW_lip, htail, hdrift⟩ := imh_lb_setup hγ_min hγ_lt hα
  obtain ⟨M_w, hM_w, hlb⟩ := boundedWassersteinDist_sInf_ge_of_target_tails
    (imhKernel γ_min γ_max) imhTargetMeasure hW_ge hW_lip ⟨zero_lt_one, le_rfl⟩ one_pos hα.1
    htail (concaveOn_const c_star (convex_Ioi 0)) (fun _ _ ↦ hc_pos) hdrift γ₀ x₀
  refine ⟨M_w, hM_w, fun t ↦ ?_⟩
  have hspec := hlb t
  have hw₀ : Real.exp x₀.1 ^ α = Real.exp (α * x₀.1) := by rw [← Real.exp_mul, mul_comm]
  rwa [hw₀, subgeomRateInv_const (Real.exp_pos _) hc_pos (Nat.cast_nonneg t)] at hspec

end LowerBoundIMH

end Papers.arxiv_2411_17084
