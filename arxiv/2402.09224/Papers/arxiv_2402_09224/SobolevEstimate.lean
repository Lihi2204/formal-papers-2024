module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bogdan Petraszczuk, "Prescribing
   singularities of weak solutions of a nonlinear elliptic system in the plane",
   arXiv:2402.09224, https://arxiv.org/abs/2402.09224, DOI:
   https://doi.org/10.1007/s00209-025-03851-2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Papers.arxiv_2402_09224.LogPotential

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Planar Radial Kernel Integrability and `W^{1,2}` Gradient Estimates

This file establishes the uniform radial integrability estimates on planar balls and the
pointwise and `L²` gradient bounds for the finite-pole approximations `u^N` and the infinite-pole
map `u = prescribedSingularitySol a p` from `arXiv:2402.09224`.

Using polar coordinates on `EuclideanSpace ℝ (Fin 2)` (`TauCeti.integrableOn_fun_norm_sub_addHaar`
and `TauCeti.setIntegral_ball_zero_eq_integral_Ioo`), we prove that for `0 < R < 1` and `1 < α`,
the singular radial kernel `x ↦ (‖x - c‖ ^ 2 * log(‖x - c‖⁻¹) ^ α)⁻¹` is integrable on `B(c, R)`
with an explicit integral bound independent of the center `c`. Taking `α = 7 / 6` and combining
Cauchy–Schwarz with the lower bound `f_N(x) ≥ (a_0 log((2r)⁻¹))^(5/12) (a_i log‖x - p_i‖⁻¹)^(7/12)`
yields an integrable dominator `Φ ∈ L¹(B(0, r))` bounding `‖Du^N(x)‖_HS²` uniformly in `N ≥ 1`,
as well as almost-everywhere and `L²(B(0, r))` convergence of `u^N → u` and `Du^N → Du`.

## Main declarations

* `Papers.«arxiv-2402.09224».integrableOn_norm_sub_inv_ball`,
  `Papers.«arxiv-2402.09224».integrableOn_log_norm_sub_inv_ball`,
  `Papers.«arxiv-2402.09224».integrableOn_inv_norm_sq_mul_log_rpow_ball`: planar integrability
  and explicit center-independent integral bounds for `‖x - c‖⁻¹`, `log(‖x - c‖⁻¹)`, and
  `(‖x - c‖ ^ 2 * log(‖x - c‖⁻¹) ^ α)⁻¹` (`1 < α`).
* `Papers.«arxiv-2402.09224».sq_hilbertSchmidtNorm_fderiv_approx_le_sum`: pointwise gradient
  bound for `u^N` on `B(0, r) \ P^N` with exponents `1 / 2`, `1 / 3`, and `7 / 6`.
* `Papers.«arxiv-2402.09224».sobolevDominator`,
  `Papers.«arxiv-2402.09224».integrableOn_sobolevDominator`: integrable `L¹(B(0, r))` dominator `Φ`
  for `‖Du^N‖_HS²` whenever `∑ a_i^(1/2) < ∞` and `∑ a_i^(1/3) < ∞`.
* `Papers.«arxiv-2402.09224».ae_tendsto_prescribedSingularityApprox`,
  `Papers.«arxiv-2402.09224».ae_tendsto_fderiv_prescribedSingularityApprox`,
  `Papers.«arxiv-2402.09224».tendsto_lintegral_enorm_sub_prescribedSingularityApprox`,
  `Papers.«arxiv-2402.09224».tendsto_lintegral_enorm_sub_fderiv_prescribedSingularityApprox`,
  `Papers.«arxiv-2402.09224».memLp_prescribedSingularitySol`,
  `Papers.«arxiv-2402.09224».memLp_prescribedSingularityFDeriv`: almost-everywhere and `L¹`/`L²`
  convergence and `L²`/`L^∞` membership on `B(0, r)`.

## Source correspondence

* `\label{first assumption}`, `\label{estimating of gradient of u}`, `\label{integral}`,
  `\label{second assumption}`, `\label{two conditions}` (`main.tex`, lines 217–280):
  `Papers.«arxiv-2402.09224».sq_hilbertSchmidtNorm_fderiv_approx_le_sum`,
  `Papers.«arxiv-2402.09224».sobolevDominator`,
  `Papers.«arxiv-2402.09224».integrableOn_sobolevDominator`.
* Dominated convergence step in Lemma 3.2 (`main.tex`, lines 362–377):
  `Papers.«arxiv-2402.09224».ae_tendsto_prescribedSingularityApprox`,
  `Papers.«arxiv-2402.09224».ae_tendsto_fderiv_prescribedSingularityApprox`,
  `Papers.«arxiv-2402.09224».tendsto_lintegral_enorm_sub_prescribedSingularityApprox`,
  `Papers.«arxiv-2402.09224».tendsto_lintegral_enorm_sub_fderiv_prescribedSingularityApprox`.

## Formalization notes

* Intermediate exponent notation in Lemma 3.1 (`main.tex`, lines 231–244): the proof in
  `main.tex` specializes to `p_1 = 0`, `a_1 = 1` (which does not hold when `0 ∉ K`, whereas
  `|x - p_0| < 2r < 1` holds for any `p_0 ∈ B(0, r)` when `2r < 1`) and writes `1 + 1/q` in
  place of `2/p + 1/q = 1 + 1/p` when applying Young's inequality. Here we factor
  `f_N(x)^2 = f_N(x)^(7/6) * f_N(x)^(5/6)` directly, obtaining the exact exponents `1/2`, `1/3`,
  and `7/6 = 1 + 1/6` for all `i < N` and all `p_0 ∈ B(0, r)` without Young's inequality.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2402_09224

/-! ### Planar radial kernel integrability and uniform bounds -/

private lemma integrableOn_and_setIntegral_radial_ball
    (c : EuclideanSpace ℝ (Fin 2)) {R : ℝ} {f : ℝ → ℝ}
    (hf : IntegrableOn (fun y : ℝ ↦ y * f y) (Set.Ioo 0 R) volume) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ f ‖x - c‖) (Metric.ball c R) volume ∧
      ∫ x in Metric.ball c R, f ‖x - c‖ =
        (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere.real Set.univ *
          ∫ s in Set.Ioo 0 R, s * f s := by
  have hint_c : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ f ‖x - c‖)
      (Metric.ball c R) volume := by
    refine (integrableOn_fun_norm_sub_addHaar (μ := volume) (f := f) (c := c) (r := R)).2 ?_
    simpa [finrank_euclideanSpace_fin] using hf
  have hint_0 : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ f ‖x‖)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R) volume := by
    have h0 := (integrableOn_fun_norm_sub_addHaar (μ := volume) (f := f)
      (c := (0 : EuclideanSpace ℝ (Fin 2))) (r := R)).2
      (by simpa [finrank_euclideanSpace_fin] using hf)
    exact h0.congr_fun (fun x _ ↦ by simp) Metric.isOpen_ball.measurableSet
  refine ⟨hint_c, ?_⟩
  have hmp : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin 2) ↦ x - c) volume volume :=
    measurePreserving_sub_right volume c
  have hpre : (fun x : EuclideanSpace ℝ (Fin 2) ↦ x - c) ⁻¹'
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R = Metric.ball c R := by
    ext x
    simp [Metric.mem_ball, dist_eq_norm]
  rw [← hpre, hmp.setIntegral_preimage_emb (Homeomorph.subRight c).measurableEmbedding
    (fun y : EuclideanSpace ℝ (Fin 2) ↦ f ‖y‖) (Metric.ball 0 R),
    setIntegral_ball_zero_eq_integral_Ioo (μ := volume) hint_0]
  simp only [finrank_euclideanSpace_fin, Nat.add_one_sub_one, pow_one, smul_eq_mul]
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  have hsphere : ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      f ‖s • (θ : EuclideanSpace ℝ (Fin 2))‖
        ∂((volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere) =
      (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere.real Set.univ * f s := by
    have hconst : ∀ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        f ‖s • (θ : EuclideanSpace ℝ (Fin 2))‖ = f s := fun θ ↦ by
      rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hs.1.le]
    simp_rw [hconst]
    rw [integral_const, smul_eq_mul]
  rw [hsphere]
  ring

/-- The inverse-distance kernel `x ↦ ‖x - c‖⁻¹` is integrable on `B(c, R)` (`0 < R`), with
integral bounded uniformly in `c`. -/
theorem integrableOn_norm_sub_inv_ball (c : EuclideanSpace ℝ (Fin 2)) {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x - c‖⁻¹) (Metric.ball c R) volume ∧
      ∫ x in Metric.ball c R, ‖x - c‖⁻¹ ≤
        (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere.real Set.univ * R := by
  have h1 : IntegrableOn (fun y : ℝ ↦ y * y⁻¹) (Set.Ioo 0 R) volume := by
    refine (integrableOn_const (C := (1 : ℝ)) (by simp)).congr_fun
      (fun y hy ↦ ?_) measurableSet_Ioo
    exact (mul_inv_cancel₀ hy.1.ne').symm
  obtain ⟨hint, heq⟩ := integrableOn_and_setIntegral_radial_ball c h1
  refine ⟨hint, heq.le.trans_eq ?_⟩
  congr 1
  have hcongr : ∫ s in Set.Ioo (0 : ℝ) R, s * s⁻¹ = ∫ _ in Set.Ioo (0 : ℝ) R, (1 : ℝ) :=
    setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ mul_inv_cancel₀ hs.1.ne'
  rw [hcongr, setIntegral_const, smul_eq_mul, mul_one, measureReal_def, Real.volume_Ioo,
    sub_zero, ENNReal.toReal_ofReal hR.le]

/-- For `0 < R < 1`, the logarithmic potential kernel `x ↦ log(‖x - c‖⁻¹)` is nonnegative on
`B(c, R)` and integrable there with an integral bound independent of `c`. -/
theorem integrableOn_log_norm_sub_inv_ball (c : EuclideanSpace ℝ (Fin 2)) {R : ℝ}
    (hR0 : 0 < R) (hR1 : R < 1) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.log (‖x - c‖⁻¹))
      (Metric.ball c R) volume ∧
      ∫ x in Metric.ball c R, Real.log (‖x - c‖⁻¹) ≤
        (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere.real Set.univ * R := by
  have h1 : IntegrableOn (fun y : ℝ ↦ y * Real.log (y⁻¹)) (Set.Ioo 0 R) volume := by
    refine (integrableOn_const (C := (1 : ℝ)) (by simp)).mono'
      (by fun_prop : Measurable fun y : ℝ ↦ y * Real.log (y⁻¹)).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioo).mono fun y hy ↦ ?_)
    have hy1 : 1 < y⁻¹ := (one_lt_inv₀ hy.1).2 (hy.2.trans hR1)
    have hlog_pos : 0 < Real.log (y⁻¹) := Real.log_pos hy1
    rw [Real.norm_of_nonneg (mul_nonneg hy.1.le hlog_pos.le)]
    calc y * Real.log (y⁻¹)
        ≤ y * (y⁻¹ - 1) := mul_le_mul_of_nonneg_left
          (Real.log_le_sub_one_of_pos (inv_pos.2 hy.1)) hy.1.le
      _ ≤ y * y⁻¹ := mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) hy.1.le
      _ = 1 := mul_inv_cancel₀ hy.1.ne'
  obtain ⟨hint, heq⟩ := integrableOn_and_setIntegral_radial_ball c h1
  refine ⟨hint, heq.le.trans ?_⟩
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  have hle : ∫ s in Set.Ioo (0 : ℝ) R, s * Real.log (s⁻¹) ≤
      ∫ _ in Set.Ioo (0 : ℝ) R, (1 : ℝ) := by
    refine setIntegral_mono_on h1 (integrableOn_const (C := (1 : ℝ)) (by simp))
      measurableSet_Ioo fun y hy ↦ ?_
    calc y * Real.log (y⁻¹)
        ≤ y * (y⁻¹ - 1) := mul_le_mul_of_nonneg_left
          (Real.log_le_sub_one_of_pos (inv_pos.2 hy.1)) hy.1.le
      _ ≤ y * y⁻¹ := mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) hy.1.le
      _ = 1 := mul_inv_cancel₀ hy.1.ne'
  refine hle.trans_eq ?_
  rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, Real.volume_Ioo, sub_zero,
    ENNReal.toReal_ofReal hR0.le]

/-- For `0 < R < 1` and `1 < α`, the critical planar log-weighted kernel
`x ↦ (‖x - c‖ ^ 2 * log(‖x - c‖⁻¹) ^ α)⁻¹` is integrable on `B(c, R)` with exact radial value
`volume.toSphere.real univ * ((α - 1)⁻¹ * log(R⁻¹) ^ (1 - α))`, independent of `c`. -/
theorem integrableOn_inv_norm_sq_mul_log_rpow_ball (c : EuclideanSpace ℝ (Fin 2))
    {R α : ℝ} (hR0 : 0 < R) (hR1 : R < 1) (hα : 1 < α) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦
        (‖x - c‖ ^ 2 * Real.log (‖x - c‖⁻¹) ^ α)⁻¹) (Metric.ball c R) volume ∧
      ∫ x in Metric.ball c R, (‖x - c‖ ^ 2 * Real.log (‖x - c‖⁻¹) ^ α)⁻¹ =
        (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere.real Set.univ *
          ((α - 1)⁻¹ * Real.log (R⁻¹) ^ (1 - α)) := by
  let G : ℝ → ℝ := fun y ↦ if y ≤ 0 then 0 else (α - 1)⁻¹ * Real.log (y⁻¹) ^ (1 - α)
  let g : ℝ → ℝ := fun y ↦ y * (y ^ 2 * Real.log (y⁻¹) ^ α)⁻¹
  have hα_pos : 0 < α - 1 := sub_pos.2 hα
  have hcont : ContinuousOn G (Set.Icc 0 R) := by
    intro y hy
    rcases eq_or_lt_of_le hy.1 with rfl | hy0
    · refine (continuousWithinAt_Ioi_iff_Ici.1 ?_).mono Set.Icc_subset_Ici_self
      have hG0 : G 0 = 0 := by simp [G]
      rw [ContinuousWithinAt, hG0]
      have hlim : Filter.Tendsto (fun t : ℝ ↦ (α - 1)⁻¹ * Real.log (t⁻¹) ^ (-(α - 1)))
          (𝓝[>] 0) (𝓝 0) := by
        simpa using ((tendsto_rpow_neg_atTop hα_pos).comp
          (Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero)).const_mul (α - 1)⁻¹
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      simp only [G, not_le.2 ht, ite_false, neg_sub]
    · have hlog_pos : 0 < Real.log (y⁻¹) :=
        Real.log_pos ((one_lt_inv₀ hy0).2 (hy.2.trans_lt hR1))
      have hcont_at : ContinuousAt (fun t : ℝ ↦ (α - 1)⁻¹ * Real.log (t⁻¹) ^ (1 - α)) y :=
        continuousAt_const.mul
          (((continuousAt_id.inv₀ hy0.ne').log (inv_ne_zero hy0.ne')).rpow_const
            (Or.inl hlog_pos.ne'))
      refine (hcont_at.congr_of_eventuallyEq ?_).continuousWithinAt
      filter_upwards [Ioi_mem_nhds hy0] with t (ht : 0 < t)
      simp [G, not_le.2 ht]
  have hderiv : ∀ y ∈ Set.Ioo 0 R, HasDerivAt G (g y) y := by
    intro y hy
    have hlog_pos : 0 < Real.log (y⁻¹) :=
      Real.log_pos ((one_lt_inv₀ hy.1).2 (hy.2.trans hR1))
    have hlog_deriv : HasDerivAt (fun t : ℝ ↦ Real.log (t⁻¹)) (-y⁻¹) y := by
      have h1 := (Real.hasDerivAt_log hy.1.ne').neg
      convert h1 using 1
      ext t
      simp [Real.log_inv]
    have hrpow := hlog_deriv.rpow_const (p := 1 - α) (Or.inl hlog_pos.ne')
    have hmul := hrpow.const_mul (α - 1)⁻¹
    refine (hmul.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Ioi_mem_nhds hy.1] with t (ht : 0 < t)
      simp [G, not_le.2 ht]
    · have h1m : 1 - α - 1 = -α := by ring
      have hcoeff : (α - 1)⁻¹ * (1 - α) = -1 := by
        rw [show 1 - α = -(α - 1) by ring, mul_neg, inv_mul_cancel₀ hα_pos.ne']
      simp only [g, h1m, Real.rpow_neg hlog_pos.le]
      calc (α - 1)⁻¹ * (-y⁻¹ * (1 - α) * (Real.log (y⁻¹) ^ α)⁻¹)
          = ((α - 1)⁻¹ * (1 - α)) * (-y⁻¹) * (Real.log (y⁻¹) ^ α)⁻¹ := by ring
        _ = (-1) * (-y⁻¹) * (Real.log (y⁻¹) ^ α)⁻¹ := by rw [hcoeff]
        _ = y * (y ^ 2 * Real.log (y⁻¹) ^ α)⁻¹ := by
            rw [sq, mul_inv, mul_inv]
            field_simp [hy.1.ne']
  have hnonneg : ∀ y ∈ Set.Ioo 0 R, 0 ≤ g y := by
    intro y hy
    have hlog_pos : 0 < Real.log (y⁻¹) :=
      Real.log_pos ((one_lt_inv₀ hy.1).2 (hy.2.trans hR1))
    exact mul_nonneg hy.1.le (inv_nonneg.2 (mul_nonneg (sq_nonneg y)
      (Real.rpow_nonneg hlog_pos.le _)))
  have hint_ioc : IntegrableOn g (Set.Ioc 0 R) volume :=
    intervalIntegral.integrableOn_deriv_of_nonneg hcont hderiv hnonneg
  have hint_ioo : IntegrableOn g (Set.Ioo 0 R) volume :=
    hint_ioc.mono_set Set.Ioo_subset_Ioc_self
  obtain ⟨hint, heq⟩ := integrableOn_and_setIntegral_radial_ball c hint_ioo
  refine ⟨hint, heq.trans ?_⟩
  congr 1
  have hint_ii : IntervalIntegrable g volume 0 R :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hR0.le).2 hint_ioc
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR0.le hcont hderiv hint_ii
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR0.le, hftc]
  simp [G, not_le.2 hR0]

/-! ### Pointwise gradient estimate and `L¹(B(0, r))` dominator -/

/-- Pointwise gradient estimate for `prescribedSingularityApprox a p N`: for `0 < N`, `0 < r`,
`2 * r < 1`, positive weights `a_i > 0`, and poles `p_i ∈ B(0, r)`, the squared Hilbert–Schmidt
norm of `fderiv ℝ (prescribedSingularityApprox a p N) x` on `B(0, r) \ P^N` is bounded by
`(a_0 log((2r)⁻¹))^(-(5/6)) * (∑_{i < N} a_i^(1/2)) * ∑_{i < N} a_i^(1/3) *
(‖x - p_i‖ ^ 2 * log(‖x - p_i‖⁻¹) ^ (7/6))⁻¹`. -/
theorem sq_hilbertSchmidtNorm_fderiv_approx_le_sum {a : ℕ → ℝ}
    {p : ℕ → EuclideanSpace ℝ (Fin 2)} {N : ℕ} {r : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hN : 0 < N) (hr0 : 0 < r) (hr : 2 * r < 1) (ha : ∀ i < N, 0 < a i)
    (hp : ∀ i < N, p i ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r)
    (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r \
      ((Finset.range N).image p : Set (EuclideanSpace ℝ (Fin 2)))) :
    (fderiv ℝ (prescribedSingularityApprox a p N) x).hilbertSchmidtNorm ^ 2 ≤
      (a 0 * Real.log ((2 * r)⁻¹)) ^ (-(5 / 6 : ℝ)) *
        (∑ i ∈ Finset.range N, a i ^ (1 / 2 : ℝ)) *
        ∑ i ∈ Finset.range N, a i ^ (1 / 3 : ℝ) *
          (‖x - p i‖ ^ 2 * Real.log (‖x - p i‖⁻¹) ^ (7 / 6 : ℝ))⁻¹ := by
  have hcs : (∑ i ∈ Finset.range N, a i * ‖x - p i‖⁻¹) ^ 2 ≤
      (∑ i ∈ Finset.range N, a i ^ (1 / 2 : ℝ)) *
        ∑ i ∈ Finset.range N, a i ^ (3 / 2 : ℝ) * (‖x - p i‖ ^ 2)⁻¹ := by
    have hsplit : ∑ i ∈ Finset.range N, a i * ‖x - p i‖⁻¹ =
        ∑ i ∈ Finset.range N, a i ^ (1 / 4 : ℝ) * (a i ^ (3 / 4 : ℝ) * ‖x - p i‖⁻¹) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [← mul_assoc, ← Real.rpow_add (ha i (Finset.mem_range.1 hi))]
      norm_num
    rw [hsplit]
    refine (Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N)
      (fun i ↦ a i ^ (1 / 4 : ℝ)) (fun i ↦ a i ^ (3 / 4 : ℝ) * ‖x - p i‖⁻¹)).trans_eq ?_
    congr 1
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (ha i (Finset.mem_range.1 hi)).le]
      norm_num
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (ha i (Finset.mem_range.1 hi)).le,
        inv_pow]
      norm_num
  have hlog2r_pos : 0 < Real.log ((2 * r)⁻¹) :=
    Real.log_pos ((one_lt_inv₀ (by positivity)).2 hr)
  have hfN_pos : 0 < logPotentialPartial a p N x := logPotentialPartial_pos hN hr ha hp hx
  have hfN_a0 : a 0 * Real.log ((2 * r)⁻¹) ≤ logPotentialPartial a p N x :=
    mul_log_inv_two_mul_le_logPotentialPartial hN hr (fun j hj ↦ (ha j hj).le) hp hx
  have hterm_le : ∀ i ∈ Finset.range N,
      (logPotentialPartial a p N x)⁻¹ ^ 2 * (a i ^ (3 / 2 : ℝ) * (‖x - p i‖ ^ 2)⁻¹) ≤
        (a 0 * Real.log ((2 * r)⁻¹)) ^ (-(5 / 6 : ℝ)) *
          (a i ^ (1 / 3 : ℝ) *
            (‖x - p i‖ ^ 2 * Real.log (‖x - p i‖⁻¹) ^ (7 / 6 : ℝ))⁻¹) := by
    intro i hi
    have hiN : i < N := Finset.mem_range.1 hi
    have hai : 0 < a i := ha i hiN
    have hne : x ≠ p i := fun hxeq ↦
      hx.2 (Finset.mem_coe.2 (Finset.mem_image.2 ⟨i, hi, hxeq.symm⟩))
    have hdist_pos : 0 < ‖x - p i‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    have hdist_lt : ‖x - p i‖ < 2 * r := by
      calc ‖x - p i‖ ≤ ‖x‖ + ‖p i‖ := norm_sub_le x (p i)
        _ < r + r := add_lt_add (by simpa using hx.1) (by simpa using hp i hiN)
        _ = 2 * r := by ring
    have hLi_pos : 0 < Real.log (‖x - p i‖⁻¹) :=
      hlog2r_pos.trans (Real.log_lt_log (inv_pos.2 (hdist_pos.trans hdist_lt))
        (inv_strictAnti₀ hdist_pos hdist_lt))
    have hfN_ai : a i * Real.log (‖x - p i‖⁻¹) ≤ logPotentialPartial a p N x := by
      rw [logPotentialPartial_def]
      refine Finset.single_le_sum (f := fun j ↦ a j * Real.log (‖x - p j‖⁻¹))
        (fun j hj ↦ ?_) hi
      have hjN : j < N := Finset.mem_range.1 hj
      have hnej : x ≠ p j := fun hxeq ↦
        hx.2 (Finset.mem_coe.2 (Finset.mem_image.2 ⟨j, hj, hxeq.symm⟩))
      have hdj_pos : 0 < ‖x - p j‖ := norm_pos_iff.2 (sub_ne_zero.2 hnej)
      have hdj_lt : ‖x - p j‖ < 2 * r := by
        calc ‖x - p j‖ ≤ ‖x‖ + ‖p j‖ := norm_sub_le x (p j)
          _ < r + r := add_lt_add (by simpa using hx.1) (by simpa using hp j hjN)
          _ = 2 * r := by ring
      exact mul_nonneg (ha j hjN).le
        (hlog2r_pos.trans (Real.log_lt_log (inv_pos.2 (hdj_pos.trans hdj_lt))
          (inv_strictAnti₀ hdj_pos hdj_lt))).le
    have hpow76 : (a i * Real.log (‖x - p i‖⁻¹)) ^ (7 / 6 : ℝ) ≤
        logPotentialPartial a p N x ^ (7 / 6 : ℝ) :=
      Real.rpow_le_rpow (mul_nonneg hai.le hLi_pos.le) hfN_ai (by norm_num)
    have hpow56 : (a 0 * Real.log ((2 * r)⁻¹)) ^ (5 / 6 : ℝ) ≤
        logPotentialPartial a p N x ^ (5 / 6 : ℝ) :=
      Real.rpow_le_rpow (mul_nonneg (ha 0 hN).le hlog2r_pos.le) hfN_a0 (by norm_num)
    have hfN_sq : (a i * Real.log (‖x - p i‖⁻¹)) ^ (7 / 6 : ℝ) *
        (a 0 * Real.log ((2 * r)⁻¹)) ^ (5 / 6 : ℝ) ≤ logPotentialPartial a p N x ^ 2 := by
      calc (a i * Real.log (‖x - p i‖⁻¹)) ^ (7 / 6 : ℝ) *
              (a 0 * Real.log ((2 * r)⁻¹)) ^ (5 / 6 : ℝ)
          ≤ logPotentialPartial a p N x ^ (7 / 6 : ℝ) *
              logPotentialPartial a p N x ^ (5 / 6 : ℝ) :=
            mul_le_mul hpow76 hpow56 (Real.rpow_nonneg (mul_nonneg (ha 0 hN).le hlog2r_pos.le) _)
              (Real.rpow_nonneg hfN_pos.le _)
        _ = logPotentialPartial a p N x ^ (2 : ℝ) := by
            rw [← Real.rpow_add hfN_pos]
            norm_num
        _ = logPotentialPartial a p N x ^ 2 := Real.rpow_natCast _ 2
    have hinv_le : (logPotentialPartial a p N x)⁻¹ ^ 2 ≤
        ((a i * Real.log (‖x - p i‖⁻¹)) ^ (7 / 6 : ℝ) *
          (a 0 * Real.log ((2 * r)⁻¹)) ^ (5 / 6 : ℝ))⁻¹ := by
      rw [inv_pow]
      exact inv_anti₀ (mul_pos (Real.rpow_pos_of_pos (mul_pos hai hLi_pos) _)
        (Real.rpow_pos_of_pos (mul_pos (ha 0 hN) hlog2r_pos) _)) hfN_sq
    calc (logPotentialPartial a p N x)⁻¹ ^ 2 * (a i ^ (3 / 2 : ℝ) * (‖x - p i‖ ^ 2)⁻¹)
        ≤ ((a i * Real.log (‖x - p i‖⁻¹)) ^ (7 / 6 : ℝ) *
            (a 0 * Real.log ((2 * r)⁻¹)) ^ (5 / 6 : ℝ))⁻¹ *
            (a i ^ (3 / 2 : ℝ) * (‖x - p i‖ ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_right hinv_le (by positivity)
      _ = (a 0 * Real.log ((2 * r)⁻¹)) ^ (-(5 / 6 : ℝ)) *
            (a i ^ (1 / 3 : ℝ) *
              (‖x - p i‖ ^ 2 * Real.log (‖x - p i‖⁻¹) ^ (7 / 6 : ℝ))⁻¹) := by
          rw [Real.mul_rpow hai.le hLi_pos.le,
            Real.rpow_neg (mul_nonneg (ha 0 hN).le hlog2r_pos.le),
            show a i ^ (3 / 2 : ℝ) = a i ^ (1 / 3 : ℝ) * a i ^ (7 / 6 : ℝ) by
              rw [← Real.rpow_add hai]; norm_num,
            mul_inv, mul_inv]
          field_simp [(Real.rpow_pos_of_pos hai (7 / 6 : ℝ)).ne']
  calc (fderiv ℝ (prescribedSingularityApprox a p N) x).hilbertSchmidtNorm ^ 2
      ≤ (logPotentialPartial a p N x)⁻¹ ^ 2 *
          (∑ i ∈ Finset.range N, a i * ‖x - p i‖⁻¹) ^ 2 :=
        sq_hilbertSchmidtNorm_fderiv_prescribedSingularityApprox_le hN hr ha hp hx
    _ ≤ (logPotentialPartial a p N x)⁻¹ ^ 2 *
          ((∑ i ∈ Finset.range N, a i ^ (1 / 2 : ℝ)) *
            ∑ i ∈ Finset.range N, a i ^ (3 / 2 : ℝ) * (‖x - p i‖ ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    _ = (∑ i ∈ Finset.range N, a i ^ (1 / 2 : ℝ)) *
          ∑ i ∈ Finset.range N,
            (logPotentialPartial a p N x)⁻¹ ^ 2 * (a i ^ (3 / 2 : ℝ) * (‖x - p i‖ ^ 2)⁻¹) := by
        rw [mul_left_comm, Finset.mul_sum]
    _ ≤ (∑ i ∈ Finset.range N, a i ^ (1 / 2 : ℝ)) *
          ∑ i ∈ Finset.range N,
            (a 0 * Real.log ((2 * r)⁻¹)) ^ (-(5 / 6 : ℝ)) *
              (a i ^ (1 / 3 : ℝ) *
                (‖x - p i‖ ^ 2 * Real.log (‖x - p i‖⁻¹) ^ (7 / 6 : ℝ))⁻¹) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_le)
          (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (ha i (Finset.mem_range.1 ‹_›)).le _)
    _ = _ := by
        rw [← Finset.mul_sum]
        ring

/-- Integrable `L¹(B(0, r))` dominator `Φ(x)` bounding `‖Du^N(x)‖_HS²` uniformly in `N ≥ 1`. -/
def sobolevDominator (a : ℕ → ℝ) (p : ℕ → EuclideanSpace ℝ (Fin 2)) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (a 0 * Real.log ((2 * r)⁻¹)) ^ (-(5 / 6 : ℝ)) * (∑' i : ℕ, a i ^ (1 / 2 : ℝ)) *
    ∑' i : ℕ, a i ^ (1 / 3 : ℝ) *
      (‖x - p i‖ ^ 2 * Real.log (‖x - p i‖⁻¹) ^ (7 / 6 : ℝ))⁻¹

/-- Explicit formula for `sobolevDominator`. -/
theorem sobolevDominator_def (a : ℕ → ℝ) (p : ℕ → EuclideanSpace ℝ (Fin 2)) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    sobolevDominator a p r x =
      (a 0 * Real.log ((2 * r)⁻¹)) ^ (-(5 / 6 : ℝ)) * (∑' i : ℕ, a i ^ (1 / 2 : ℝ)) *
        ∑' i : ℕ, a i ^ (1 / 3 : ℝ) *
          (‖x - p i‖ ^ 2 * Real.log (‖x - p i‖⁻¹) ^ (7 / 6 : ℝ))⁻¹ := by
  rfl

private lemma integrable_tsum_of_nonneg {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : ℕ → α → ℝ} (hg_nonneg : ∀ i x, 0 ≤ g i x)
    (hg_int : ∀ i, Integrable (g i) μ) (hsum : Summable fun i ↦ ∫ x, g i x ∂μ) :
    (∀ᵐ x ∂μ, Summable fun i ↦ g i x) ∧ Integrable (fun x ↦ ∑' i, g i x) μ := by
  have hf_meas : ∀ i, AEMeasurable (fun x ↦ ENNReal.ofReal (g i x)) μ :=
    fun i ↦ (hg_int i).aemeasurable.ennreal_ofReal
  have hlint : ∫⁻ x, ∑' i, ENNReal.ofReal (g i x) ∂μ =
      ENNReal.ofReal (∑' i, ∫ x, g i x ∂μ) := by
    rw [lintegral_tsum hf_meas, ENNReal.ofReal_tsum_of_nonneg
      (fun i ↦ integral_nonneg (hg_nonneg i)) hsum]
    refine tsum_congr fun i ↦ ?_
    exact (ofReal_integral_eq_lintegral_ofReal (hg_int i)
      (Filter.Eventually.of_forall (hg_nonneg i))).symm
  have hlt : ∫⁻ x, ∑' i, ENNReal.ofReal (g i x) ∂μ < ⊤ := by
    rw [hlint]
    exact ENNReal.ofReal_lt_top
  have hae : ∀ᵐ x ∂μ, Summable fun i ↦ g i x := by
    filter_upwards [ae_lt_top' (AEMeasurable.tsum hf_meas) hlt.ne] with x hx
    have hnn : Summable fun i ↦ (g i x).toNNReal :=
      ENNReal.tsum_coe_ne_top_iff_summable.1 hx.ne
    simpa [Real.coe_toNNReal _ (hg_nonneg _ x)] using NNReal.summable_coe.2 hnn
  refine ⟨hae, ?_⟩
  have hmeas : AEStronglyMeasurable (fun x ↦ ∑' i, g i x) μ :=
    (AEMeasurable.tsum (fun i ↦ (hg_int i).aemeasurable)).aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  rw [HasFiniteIntegral]
  have hcongr : (fun x ↦ ‖∑' i, g i x‖ₑ) =ᵐ[μ] fun x ↦ ∑' i, ENNReal.ofReal (g i x) := by
    filter_upwards [hae] with x hx
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (tsum_nonneg (fun i ↦ hg_nonneg i x)),
      ENNReal.ofReal_tsum_of_nonneg (fun i ↦ hg_nonneg i x) hx]
  rw [lintegral_congr_ae hcongr]
  exact hlt

private lemma summable_of_summable_rpow_half {a : ℕ → ℝ} (ha : ∀ i, 0 < a i)
    (ha2 : Summable fun i ↦ a i ^ (1 / 2 : ℝ)) : Summable a := by
  let M : ℝ := ∑' j : ℕ, a j ^ (1 / 2 : ℝ)
  refine Summable.of_nonneg_of_le (fun i ↦ (ha i).le) (fun i ↦ ?_) (ha2.mul_left M)
  have hle : a i ^ (1 / 2 : ℝ) ≤ M :=
    ha2.le_tsum i fun j _ ↦ Real.rpow_nonneg (ha j).le _
  calc a i = a i ^ (1 / 2 : ℝ) * a i ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add (ha i)]
        norm_num
    _ ≤ M * a i ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (ha i).le _)

private lemma ball_subset_ball_two_mul {c x : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hc : c ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r)
    (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r) :
    x ∈ Metric.ball c (2 * r) := by
  rw [Metric.mem_ball, dist_eq_norm]
  calc ‖x - c‖ ≤ ‖x‖ + ‖c‖ := norm_sub_le x c
    _ < r + r := add_lt_add (by simpa using hx) (by simpa using hc)
    _ = 2 * r := by ring

private lemma inv_norm_sq_mul_log_nonneg {c x : EuclideanSpace ℝ (Fin 2)} (h : ‖x - c‖ ≤ 1)
    (α : ℝ) :
    0 ≤ (‖x - c‖ ^ 2 * Real.log (‖x - c‖⁻¹) ^ α)⁻¹ := by
  rcases eq_or_ne x c with rfl | hxc
  · simp
  · have hpos : 0 < ‖x - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hxc)
    have hlog : 0 ≤ Real.log (‖x - c‖⁻¹) := Real.log_nonneg ((one_le_inv₀ hpos).2 h)
    exact inv_nonneg.2 (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hlog _))

/-- `sobolevDominator a p r` is nonnegative on `B(0, r)` when `2 * r < 1`. -/
theorem sobolevDominator_nonneg {a : ℕ → ℝ} {p : ℕ → EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hr : 2 * r < 1) (ha : ∀ i, 0 < a i)
    (hp : ∀ i, p i ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r)
    {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r) :
    0 ≤ sobolevDominator a p r x := by
  have hr0 : 0 < r := (norm_nonneg x).trans_lt (by simpa using hx)
  have hlog2r_pos : 0 < Real.log ((2 * r)⁻¹) :=
    Real.log_pos ((one_lt_inv₀ (by positivity)).2 hr)
  rw [sobolevDominator_def]
  refine mul_nonneg (mul_nonneg
    (Real.rpow_nonneg (mul_nonneg (ha 0).le hlog2r_pos.le) _)
    (tsum_nonneg fun i ↦ Real.rpow_nonneg (ha i).le _))
    (tsum_nonneg fun i ↦ mul_nonneg (Real.rpow_nonneg (ha i).le _)
      (inv_norm_sq_mul_log_nonneg ?_ _))
  have hlt : ‖x - p i‖ < 2 * r := by
    simpa [Metric.mem_ball, dist_eq_norm] using ball_subset_ball_two_mul (hp i) hx
  exact (hlt.trans hr).le

/-- Integrability of `sobolevDominator a p r` on `B(0, r)` when `0 < r`, `2 * r < 1`,
`∀ i, 0 < a i`, `∀ i, p i ∈ B(0, r)`, and `∑ a_i^(1/3) < ∞`. -/
theorem integrableOn_sobolevDominator {a : ℕ → ℝ} {p : ℕ → EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hr0 : 0 < r) (hr : 2 * r < 1) (ha : ∀ i, 0 < a i)
    (hp : ∀ i, p i ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r)
    (ha3 : Summable fun i ↦ a i ^ (1 / 3 : ℝ)) :
    IntegrableOn (sobolevDominator a p r)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r) volume := by
  let g : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun i ↦
    Set.indicator (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r) fun x ↦
      a i ^ (1 / 3 : ℝ) * (‖x - p i‖ ^ 2 * Real.log (‖x - p i‖⁻¹) ^ (7 / 6 : ℝ))⁻¹
  let Mr : ℝ := (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere.real Set.univ *
    (((7 / 6 : ℝ) - 1)⁻¹ * Real.log ((2 * r)⁻¹) ^ (1 - (7 / 6 : ℝ)))
  have hg_nonneg : ∀ i x, 0 ≤ g i x := by
    intro i x
    dsimp only [g]
    by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r
    · rw [Set.indicator_of_mem hx]
      have hlt : ‖x - p i‖ < 2 * r := by
        simpa [Metric.mem_ball, dist_eq_norm] using ball_subset_ball_two_mul (hp i) hx
      exact mul_nonneg (Real.rpow_nonneg (ha i).le _)
        (inv_norm_sq_mul_log_nonneg (hlt.trans hr).le _)
    · rw [Set.indicator_of_notMem hx]
  have hg_int : ∀ i, Integrable (g i)
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r)) := by
    intro i
    obtain ⟨hint, _⟩ := integrableOn_inv_norm_sq_mul_log_rpow_ball (p i)
      (by positivity : 0 < 2 * r) hr (by norm_num : (1 : ℝ) < 7 / 6)
    refine ((hint.mono_set (fun x hx ↦ ball_subset_ball_two_mul (hp i) hx)).const_mul
      (a i ^ (1 / 3 : ℝ))).congr ?_
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    simp [g, Set.indicator_of_mem hx]
  have hsum : Summable fun i ↦
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r, g i x := by
    refine Summable.of_nonneg_of_le (fun i ↦ integral_nonneg (hg_nonneg i))
      (fun i ↦ ?_) (ha3.mul_right Mr)
    obtain ⟨hint, heq⟩ := integrableOn_inv_norm_sq_mul_log_rpow_ball (p i)
      (by positivity : 0 < 2 * r) hr (by norm_num : (1 : ℝ) < 7 / 6)
    have hcongr : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r, g i x =
        a i ^ (1 / 3 : ℝ) * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r,
          (‖x - p i‖ ^ 2 * Real.log (‖x - p i‖⁻¹) ^ (7 / 6 : ℝ))⁻¹ := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun x hx ↦ ?_
      exact Set.indicator_of_mem hx _
    rw [hcongr]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (ha i).le _)
    refine (setIntegral_mono_set hint
      ((ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun x hx ↦ by
        rw [Metric.mem_ball, dist_eq_norm] at hx
        exact inv_norm_sq_mul_log_nonneg (hx.trans hr).le _)
      (Filter.Eventually.of_forall fun x hx ↦ ball_subset_ball_two_mul (hp i) hx)).trans_eq heq
  obtain ⟨_, htsum_int⟩ := integrable_tsum_of_nonneg hg_nonneg hg_int hsum
  refine (htsum_int.const_mul
    ((a 0 * Real.log ((2 * r)⁻¹)) ^ (-(5 / 6 : ℝ)) * ∑' i : ℕ, a i ^ (1 / 2 : ℝ))).congr ?_
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
  rw [sobolevDominator_def]
  congr 1
  refine tsum_congr fun i ↦ ?_
  exact Set.indicator_of_mem hx _

/-- Almost everywhere on `B(0, r)`, the squared Hilbert–Schmidt norm of
`fderiv ℝ (prescribedSingularityApprox a p N) x` is bounded by `sobolevDominator a p r x` for
all `N ≥ 1`. -/
theorem ae_sq_hilbertSchmidtNorm_fderiv_approx_le_sobolevDominator {a : ℕ → ℝ}
    {p : ℕ → EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hr0 : 0 < r) (hr : 2 * r < 1) (ha : ∀ i, 0 < a i)
    (hp : ∀ i, p i ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r)
    (ha2 : Summable fun i ↦ a i ^ (1 / 2 : ℝ))
    (ha3 : Summable fun i ↦ a i ^ (1 / 3 : ℝ)) :
    ∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r),
      ∀ N : ℕ, 0 < N →
        (fderiv ℝ (prescribedSingularityApprox a p N) x).hilbertSchmidtNorm ^ 2 ≤
          sobolevDominator a p r x := by
  let g : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun i ↦
    Set.indicator (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r) fun x ↦
      a i ^ (1 / 3 : ℝ) * (‖x - p i‖ ^ 2 * Real.log (‖x - p i‖⁻¹) ^ (7 / 6 : ℝ))⁻¹
  let Mr : ℝ := (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere.real Set.univ *
    (((7 / 6 : ℝ) - 1)⁻¹ * Real.log ((2 * r)⁻¹) ^ (1 - (7 / 6 : ℝ)))
  have hg_nonneg : ∀ i x, 0 ≤ g i x := by
    intro i x
    dsimp only [g]
    by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r
    · rw [Set.indicator_of_mem hx]
      have hlt : ‖x - p i‖ < 2 * r := by
        simpa [Metric.mem_ball, dist_eq_norm] using ball_subset_ball_two_mul (hp i) hx
      exact mul_nonneg (Real.rpow_nonneg (ha i).le _)
        (inv_norm_sq_mul_log_nonneg (hlt.trans hr).le _)
    · rw [Set.indicator_of_notMem hx]
  have hg_int : ∀ i, Integrable (g i)
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r)) := by
    intro i
    obtain ⟨hint, _⟩ := integrableOn_inv_norm_sq_mul_log_rpow_ball (p i)
      (by positivity : 0 < 2 * r) hr (by norm_num : (1 : ℝ) < 7 / 6)
    refine ((hint.mono_set (fun x hx ↦ ball_subset_ball_two_mul (hp i) hx)).const_mul
      (a i ^ (1 / 3 : ℝ))).congr ?_
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    simp [g, Set.indicator_of_mem hx]
  have hsum : Summable fun i ↦
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r, g i x := by
    refine Summable.of_nonneg_of_le (fun i ↦ integral_nonneg (hg_nonneg i))
      (fun i ↦ ?_) (ha3.mul_right Mr)
    obtain ⟨hint, heq⟩ := integrableOn_inv_norm_sq_mul_log_rpow_ball (p i)
      (by positivity : 0 < 2 * r) hr (by norm_num : (1 : ℝ) < 7 / 6)
    have hcongr : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r, g i x =
        a i ^ (1 / 3 : ℝ) * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r,
          (‖x - p i‖ ^ 2 * Real.log (‖x - p i‖⁻¹) ^ (7 / 6 : ℝ))⁻¹ := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun x hx ↦ ?_
      exact Set.indicator_of_mem hx _
    rw [hcongr]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (ha i).le _)
    refine (setIntegral_mono_set hint
      ((ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun x hx ↦ by
        rw [Metric.mem_ball, dist_eq_norm] at hx
        exact inv_norm_sq_mul_log_nonneg (hx.trans hr).le _)
      (Filter.Eventually.of_forall fun x hx ↦ ball_subset_ball_two_mul (hp i) hx)).trans_eq heq
  obtain ⟨hae_sum, _⟩ := integrable_tsum_of_nonneg hg_nonneg hg_int hsum
  have hnull : volume (Set.range p) = 0 := (Set.countable_range p).measure_zero volume
  have hae_not_range : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r),
      x ∉ Set.range p := by
    rw [ae_restrict_iff' Metric.isOpen_ball.measurableSet, ae_iff]
    exact measure_mono_null (fun x hx ↦ by by_contra hnot; exact hx (fun _ ↦ hnot)) hnull
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet, hae_not_range, hae_sum]
    with x hxB hx_not_p hx_sum N hN
  have hx_not_PN : x ∉ ((Finset.range N).image p : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro hmem
    rcases Finset.mem_image.1 (Finset.mem_coe.1 hmem) with ⟨i, _, rfl⟩
    exact hx_not_p (Set.mem_range_self i)
  refine (sq_hilbertSchmidtNorm_fderiv_approx_le_sum hN hr0 hr
    (fun i _ ↦ ha i) (fun i _ ↦ hp i) ⟨hxB, hx_not_PN⟩).trans ?_
  rw [sobolevDominator_def]
  have hlog2r_pos : 0 < Real.log ((2 * r)⁻¹) :=
    Real.log_pos ((one_lt_inv₀ (by positivity)).2 hr)
  have hsum2 : ∑ i ∈ Finset.range N, a i ^ (1 / 2 : ℝ) ≤ ∑' i : ℕ, a i ^ (1 / 2 : ℝ) :=
    ha2.sum_le_tsum (Finset.range N) (fun i _ ↦ Real.rpow_nonneg (ha i).le _)
  have hsum3_aux : ∑ i ∈ Finset.range N, g i x ≤ ∑' i : ℕ, g i x :=
    hx_sum.sum_le_tsum (Finset.range N) (fun i _ ↦ hg_nonneg i x)
  have hsum3 : ∑ i ∈ Finset.range N,
      a i ^ (1 / 3 : ℝ) * (‖x - p i‖ ^ 2 * Real.log (‖x - p i‖⁻¹) ^ (7 / 6 : ℝ))⁻¹ ≤
      ∑' i : ℕ, a i ^ (1 / 3 : ℝ) *
        (‖x - p i‖ ^ 2 * Real.log (‖x - p i‖⁻¹) ^ (7 / 6 : ℝ))⁻¹ := by
    dsimp only [g] at hsum3_aux
    convert hsum3_aux using 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Set.indicator_of_mem hxB]
    · refine tsum_congr fun i ↦ ?_
      simp [Set.indicator_of_mem hxB]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hsum2
      (Real.rpow_nonneg (mul_nonneg (ha 0).le hlog2r_pos.le) _))
    hsum3 (Finset.sum_nonneg fun i _ ↦ by
      have hlt : ‖x - p i‖ < 2 * r := by
        simpa [Metric.mem_ball, dist_eq_norm] using ball_subset_ball_two_mul (hp i) hxB
      exact mul_nonneg (Real.rpow_nonneg (ha i).le _)
        (inv_norm_sq_mul_log_nonneg (hlt.trans hr).le _))
    (mul_nonneg (Real.rpow_nonneg (mul_nonneg (ha 0).le hlog2r_pos.le) _)
      (tsum_nonneg fun i ↦ Real.rpow_nonneg (ha i).le _))

/-! ### Almost-everywhere and `L²(B(0, r))` convergence as `N → ∞` -/

/-- Almost everywhere on `B(0, r)`, the logarithmic potential series and its operator-valued
derivative series converge, with strictly positive potential `0 < logPotential a p x`. -/
theorem ae_tendsto_logPotential_and_fderiv {a : ℕ → ℝ} {p : ℕ → EuclideanSpace ℝ (Fin 2)}
    {r : ℝ} (hr0 : 0 < r) (hr : 2 * r < 1) (ha : ∀ i, 0 < a i)
    (hp : ∀ i, p i ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r)
    (ha2 : Summable fun i ↦ a i ^ (1 / 2 : ℝ)) :
    ∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r),
      x ∉ Set.range p ∧
      0 < logPotential a p x ∧
      Filter.Tendsto (fun N ↦ logPotentialPartial a p N x) Filter.atTop
        (𝓝 (logPotential a p x)) ∧
      Filter.Tendsto (fun N ↦ logPotentialPartialFDeriv a p N x) Filter.atTop
        (𝓝 (logPotentialFDeriv a p x)) := by
  have ha1 : Summable a := summable_of_summable_rpow_half ha ha2
  let g1 : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun i x ↦ a i * Real.log (‖x - p i‖⁻¹)
  let g2 : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun i x ↦ a i * ‖x - p i‖⁻¹
  have hg1_nonneg : ∀ i, ∀ᵐ x ∂volume.restrict (Metric.ball 0 r), 0 ≤ g1 i x := by
    intro i
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    rcases eq_or_ne x (p i) with rfl | hne
    · simp [g1]
    · have hpos : 0 < ‖x - p i‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
      have hlt : ‖x - p i‖ < 2 * r := by
        simpa [Metric.mem_ball, dist_eq_norm] using ball_subset_ball_two_mul (hp i) hx
      exact mul_nonneg (ha i).le
        (Real.log_pos ((one_lt_inv₀ hpos).2 (hlt.trans hr))).le
  have hg1_int : ∀ i, Integrable (g1 i) (volume.restrict (Metric.ball 0 r)) := by
    intro i
    obtain ⟨hint, _⟩ := integrableOn_log_norm_sub_inv_ball (p i) (by positivity : 0 < 2 * r) hr
    exact (hint.mono_set (fun x hx ↦ ball_subset_ball_two_mul (hp i) hx)).const_mul _
  have hg2_nonneg : ∀ i x, 0 ≤ g2 i x :=
    fun i x ↦ mul_nonneg (ha i).le (inv_nonneg.2 (norm_nonneg _))
  have hg2_int : ∀ i, Integrable (g2 i) (volume.restrict (Metric.ball 0 r)) := by
    intro i
    obtain ⟨hint, _⟩ := integrableOn_norm_sub_inv_ball (p i) (by positivity : 0 < 2 * r)
    exact (hint.mono_set (fun x hx ↦ ball_subset_ball_two_mul (hp i) hx)).const_mul _
  have hsum2 : Summable fun i ↦ ∫ x in Metric.ball 0 r, g2 i x := by
    refine Summable.of_nonneg_of_le (fun i ↦ integral_nonneg (hg2_nonneg i))
      (fun i ↦ ?_)
      (ha1.mul_right
        ((volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere.real Set.univ * (2 * r)))
    obtain ⟨hint, hle⟩ := integrableOn_norm_sub_inv_ball (p i) (by positivity : 0 < 2 * r)
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (ha i).le
    exact (setIntegral_mono_set hint
      (Filter.Eventually.of_forall fun _ ↦ inv_nonneg.2 (norm_nonneg _))
      (Filter.Eventually.of_forall fun x hx ↦ ball_subset_ball_two_mul (hp i) hx)).trans hle
  obtain ⟨hae_g2, _⟩ := integrable_tsum_of_nonneg hg2_nonneg hg2_int hsum2
  -- Also `g1 i x ≤ g2 i x` on `B(0, r)` since `log(t⁻¹) ≤ t⁻¹` for `t > 0`.
  have hnull : volume (Set.range p) = 0 := (Set.countable_range p).measure_zero volume
  have hae_not_range : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r),
      x ∉ Set.range p := by
    rw [ae_restrict_iff' Metric.isOpen_ball.measurableSet, ae_iff]
    exact measure_mono_null (fun x hx ↦ by by_contra hnot; exact hx (fun _ ↦ hnot)) hnull
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet, hae_not_range, hae_g2]
    with x hxB hx_not_p hx_sum2
  have hne : ∀ i, x ≠ p i := fun i hxeq ↦ hx_not_p ⟨i, hxeq.symm⟩
  have hg1_le_g2 : ∀ i, 0 ≤ g1 i x ∧ g1 i x ≤ g2 i x := by
    intro i
    have hpos : 0 < ‖x - p i‖ := norm_pos_iff.2 (sub_ne_zero.2 (hne i))
    have hlt : ‖x - p i‖ < 2 * r := by
      simpa [Metric.mem_ball, dist_eq_norm] using ball_subset_ball_two_mul (hp i) hxB
    have hlog_pos : 0 < Real.log (‖x - p i‖⁻¹) :=
      Real.log_pos ((one_lt_inv₀ hpos).2 (hlt.trans hr))
    refine ⟨mul_nonneg (ha i).le hlog_pos.le, mul_le_mul_of_nonneg_left ?_ (ha i).le⟩
    exact (Real.log_le_sub_one_of_pos (inv_pos.2 hpos)).trans (sub_le_self _ zero_le_one)
  have hx_sum1 : Summable fun i ↦ g1 i x :=
    Summable.of_nonneg_of_le (fun i ↦ (hg1_le_g2 i).1) (fun i ↦ (hg1_le_g2 i).2) hx_sum2
  have hx_sum_op : Summable fun i ↦ a i • logNormInvFDeriv (p i) x := by
    refine Summable.of_norm_bounded (g := fun i ↦ g2 i x) hx_sum2 fun i ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (ha i).le, norm_logNormInvFDeriv (hne i)]
  have hpos_f : 0 < logPotential a p x := by
    have h0pos : 0 < g1 0 x := by
      have hpos : 0 < ‖x - p 0‖ := norm_pos_iff.2 (sub_ne_zero.2 (hne 0))
      have hlt : ‖x - p 0‖ < 2 * r := by
        simpa [Metric.mem_ball, dist_eq_norm] using ball_subset_ball_two_mul (hp 0) hxB
      exact mul_pos (ha 0) (Real.log_pos ((one_lt_inv₀ hpos).2 (hlt.trans hr)))
    rw [logPotential_def]
    exact h0pos.trans_le (hx_sum1.le_tsum 0 fun i _ ↦ (hg1_le_g2 i).1)
  exact ⟨hx_not_p, hpos_f,
    tendsto_logPotentialPartial_of_summable hx_sum1,
    tendsto_logPotentialPartialFDeriv_of_summable hx_sum_op⟩

private lemma tendsto_sinCosLogMap_at {f : ℕ → ℝ} {f₀ : ℝ} (hf₀ : f₀ ≠ 0)
    (hf : Filter.Tendsto f Filter.atTop (𝓝 f₀)) :
    Filter.Tendsto (fun N ↦ WithLp.toLp 2 ![Real.sin (Real.log (f N)), Real.cos (Real.log (f N))])
      Filter.atTop (𝓝 (WithLp.toLp 2 ![Real.sin (Real.log f₀), Real.cos (Real.log f₀)])) := by
  have hlog : Filter.Tendsto (fun N ↦ Real.log (f N)) Filter.atTop (𝓝 (Real.log f₀)) :=
    (Real.continuousAt_log hf₀).tendsto.comp hf
  refine (PiLp.continuous_toLp 2 _).continuousAt.tendsto.comp ?_
  rw [tendsto_pi_nhds]
  intro i
  fin_cases i
  · exact (Real.continuous_sin.tendsto _).comp hlog
  · exact (Real.continuous_cos.tendsto _).comp hlog

private lemma tendsto_sinCosLogFDeriv_at
    {f : ℕ → ℝ} {f₀ : ℝ} (hf₀ : f₀ ≠ 0) (hf : Filter.Tendsto f Filter.atTop (𝓝 f₀))
    {df : ℕ → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ} {df₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ}
    (hdf : Filter.Tendsto df Filter.atTop (𝓝 df₀)) :
    Filter.Tendsto (fun N ↦ (f N)⁻¹ • (df N).smulRight
        (WithLp.toLp 2 ![Real.cos (Real.log (f N)), -Real.sin (Real.log (f N))]))
      Filter.atTop
      (𝓝 (f₀⁻¹ • df₀.smulRight
        (WithLp.toLp 2 ![Real.cos (Real.log f₀), -Real.sin (Real.log f₀)]))) := by
  have hinv : Filter.Tendsto (fun N ↦ (f N)⁻¹) Filter.atTop (𝓝 f₀⁻¹) := hf.inv₀ hf₀
  have hlog : Filter.Tendsto (fun N ↦ Real.log (f N)) Filter.atTop (𝓝 (Real.log f₀)) :=
    (Real.continuousAt_log hf₀).tendsto.comp hf
  let v : ℕ → EuclideanSpace ℝ (Fin 2) := fun N ↦
    WithLp.toLp 2 ![Real.cos (Real.log (f N)), -Real.sin (Real.log (f N))]
  let v₀ : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 ![Real.cos (Real.log f₀), -Real.sin (Real.log f₀)]
  have hv : Filter.Tendsto v Filter.atTop (𝓝 v₀) := by
    refine (PiLp.continuous_toLp 2 _).continuousAt.tendsto.comp ?_
    rw [tendsto_pi_nhds]
    intro i
    fin_cases i
    · exact (Real.continuous_cos.tendsto _).comp hlog
    · exact ((Real.continuous_sin.tendsto _).comp hlog).neg
  have hsmulR : Filter.Tendsto (fun N ↦ (df N).smulRight (v N)) Filter.atTop
      (𝓝 (df₀.smulRight v₀)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm_v : ∀ N, ‖v N‖ = 1 := fun N ↦ by
      rw [← Real.sqrt_sq (norm_nonneg _), PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp [v, Real.cos_sq_add_sin_sq]
    have hlim_rhs : Filter.Tendsto (fun N ↦ ‖df N - df₀‖ * 1 + ‖df₀‖ * ‖v N - v₀‖)
        Filter.atTop (𝓝 0) := by
      have h1 : Filter.Tendsto (fun N ↦ ‖df N - df₀‖ * 1) Filter.atTop (𝓝 0) := by
        simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hdf).mul_const (1 : ℝ)
      have h2 : Filter.Tendsto (fun N ↦ ‖df₀‖ * ‖v N - v₀‖) Filter.atTop (𝓝 0) := by
        simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hv).const_mul ‖df₀‖
      simpa using h1.add h2
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hlim_rhs
    have hdiff : (df N).smulRight (v N) - df₀.smulRight v₀ =
        (df N - df₀).smulRight (v N) + df₀.smulRight (v N - v₀) := by
      ext w
      simp [sub_smul, smul_sub]
    rw [hdiff]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [ContinuousLinearMap.norm_smulRight_apply, hnorm_v N]
    · rw [ContinuousLinearMap.norm_smulRight_apply]
  exact hinv.smul hsmulR

/-- Almost everywhere on `B(0, r)`, `prescribedSingularityApprox a p N x` converges to
`prescribedSingularitySol a p x` as `N → ∞`. -/
theorem ae_tendsto_prescribedSingularityApprox {a : ℕ → ℝ} {p : ℕ → EuclideanSpace ℝ (Fin 2)}
    {r : ℝ} (hr0 : 0 < r) (hr : 2 * r < 1) (ha : ∀ i, 0 < a i)
    (hp : ∀ i, p i ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r)
    (ha2 : Summable fun i ↦ a i ^ (1 / 2 : ℝ)) :
    ∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r),
      Filter.Tendsto (fun N ↦ prescribedSingularityApprox a p N x) Filter.atTop
        (𝓝 (prescribedSingularitySol a p x)) := by
  filter_upwards [ae_tendsto_logPotential_and_fderiv hr0 hr ha hp ha2] with x hx
  rcases hx with ⟨_, hpos, hf, _⟩
  simpa only [prescribedSingularityApprox_apply, prescribedSingularitySol_apply, sinCosLogMap_def]
    using tendsto_sinCosLogMap_at hpos.ne' hf

/-- Almost everywhere on `B(0, r)`, `prescribedSingularityApproxFDeriv a p N x` (and hence
`fderiv ℝ (prescribedSingularityApprox a p N) x`) converges to
`prescribedSingularityFDeriv a p x` in operator norm as `N → ∞`. -/
theorem ae_tendsto_fderiv_prescribedSingularityApprox {a : ℕ → ℝ}
    {p : ℕ → EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hr0 : 0 < r) (hr : 2 * r < 1) (ha : ∀ i, 0 < a i)
    (hp : ∀ i, p i ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r)
    (ha2 : Summable fun i ↦ a i ^ (1 / 2 : ℝ)) :
    (∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r),
      Filter.Tendsto (fun N ↦ prescribedSingularityApproxFDeriv a p N x) Filter.atTop
        (𝓝 (prescribedSingularityFDeriv a p x))) ∧
    (∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r),
      Filter.Tendsto (fun N ↦ fderiv ℝ (prescribedSingularityApprox a p N) x) Filter.atTop
        (𝓝 (prescribedSingularityFDeriv a p x))) := by
  have h1 : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r),
      Filter.Tendsto (fun N ↦ prescribedSingularityApproxFDeriv a p N x) Filter.atTop
        (𝓝 (prescribedSingularityFDeriv a p x)) := by
    filter_upwards [ae_tendsto_logPotential_and_fderiv hr0 hr ha hp ha2] with x hx
    rcases hx with ⟨_, hpos, hf, hdf⟩
    simpa only [prescribedSingularityApproxFDeriv_apply, prescribedSingularityFDeriv_apply,
      sinCosLogFDeriv_def] using tendsto_sinCosLogFDeriv_at hpos.ne' hf hdf
  refine ⟨h1, ?_⟩
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet,
    ae_tendsto_logPotential_and_fderiv hr0 hr ha hp ha2, h1] with x hxB hx hlim
  rcases hx with ⟨hx_not_p, _, _, _⟩
  refine hlim.congr fun N ↦ ?_
  rcases eq_or_ne N 0 with rfl | hN
  · have hzero : prescribedSingularityApprox a p 0 = fun _ ↦ WithLp.toLp 2 ![0, 1] := by
      funext y
      ext i
      fin_cases i <;> simp
    rw [hzero, fderiv_const_apply]
    ext v
    simp [prescribedSingularityApproxFDeriv_apply, sinCosLogFDeriv_apply,
      logPotentialPartialFDeriv_def]
  · have hx_not_PN : x ∉ ((Finset.range N).image p : Set (EuclideanSpace ℝ (Fin 2))) := by
      intro hmem
      rcases Finset.mem_image.1 (Finset.mem_coe.1 hmem) with ⟨i, _, rfl⟩
      exact hx_not_p (Set.mem_range_self i)
    exact (fderiv_prescribedSingularityApprox (Nat.pos_of_ne_zero hN) hr
      (fun i _ ↦ ha i) (fun i _ ↦ hp i) ⟨hxB, hx_not_PN⟩).symm

private lemma aestronglyMeasurable_prescribedSingularityApprox
    (a : ℕ → ℝ) (p : ℕ → EuclideanSpace ℝ (Fin 2)) (N : ℕ) (r : ℝ) :
    AEStronglyMeasurable (prescribedSingularityApprox a p N)
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r)) := by
  have hf_meas : Measurable (logPotentialPartial a p N) := by
    have heq : logPotentialPartial a p N =
        fun x ↦ ∑ i ∈ Finset.range N, a i * Real.log (‖x - p i‖⁻¹) :=
      funext (logPotentialPartial_def a p N)
    rw [heq]
    refine Finset.measurable_sum _ fun i _ ↦ ?_
    exact measurable_const.mul ((continuous_id.sub continuous_const).norm.measurable.inv.log)
  have heq_u : prescribedSingularityApprox a p N =
      fun x ↦ WithLp.toLp 2
        ![Real.sin (Real.log (logPotentialPartial a p N x)),
          Real.cos (Real.log (logPotentialPartial a p N x))] :=
    funext fun x ↦ by rw [prescribedSingularityApprox_apply, sinCosLogMap_def]
  rw [heq_u]
  refine (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable ?_ |>.aestronglyMeasurable
  refine Measurable.aemeasurable ?_
  rw [measurable_pi_iff]
  intro i
  fin_cases i
  · exact Real.measurable_sin.comp (Real.measurable_log.comp hf_meas)
  · exact Real.measurable_cos.comp (Real.measurable_log.comp hf_meas)

private lemma aestronglyMeasurable_prescribedSingularityApproxFDeriv
    (a : ℕ → ℝ) (p : ℕ → EuclideanSpace ℝ (Fin 2)) (N : ℕ) (r : ℝ) :
    AEStronglyMeasurable (prescribedSingularityApproxFDeriv a p N)
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r)) := by
  have hdf_meas : AEStronglyMeasurable (logPotentialPartialFDeriv a p N)
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r)) := by
    induction N with
    | zero =>
        have h0 : logPotentialPartialFDeriv a p 0 = fun _ ↦ 0 := by
          funext x
          simp [logPotentialPartialFDeriv_def]
        rw [h0]
        exact aestronglyMeasurable_const
    | succ m ih =>
        have hsucc : logPotentialPartialFDeriv a p (m + 1) =
            fun x ↦ logPotentialPartialFDeriv a p m x +
              (a m * -(‖x - p m‖ ^ 2)⁻¹) • innerSL ℝ (x - p m) := by
          funext x
          simp only [logPotentialPartialFDeriv_def, Finset.sum_range_succ, logNormInvFDeriv_def,
            smul_smul]
        rw [hsucc]
        have hs : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ a m * -(‖x - p m‖ ^ 2)⁻¹) :=
          measurable_const.mul
            (((continuous_id.sub continuous_const).norm.measurable.pow_const 2).inv.neg)
        have hclm : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ innerSL ℝ (x - p m)) :=
          (innerSL ℝ).continuous.comp (continuous_id.sub continuous_const)
        exact ih.add (hs.aemeasurable.smul hclm.measurable.aemeasurable).aestronglyMeasurable
  have hf_meas : Measurable (logPotentialPartial a p N) := by
    have heq : logPotentialPartial a p N =
        fun x ↦ ∑ i ∈ Finset.range N, a i * Real.log (‖x - p i‖⁻¹) :=
      funext (logPotentialPartial_def a p N)
    rw [heq]
    refine Finset.measurable_sum _ fun i _ ↦ ?_
    exact measurable_const.mul ((continuous_id.sub continuous_const).norm.measurable.inv.log)
  have hw_meas : AEStronglyMeasurable
      (fun x ↦ (WithLp.toLp 2
        ![Real.cos (Real.log (logPotentialPartial a p N x)),
          -Real.sin (Real.log (logPotentialPartial a p N x))] : EuclideanSpace ℝ (Fin 2)))
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r)) := by
    refine (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable ?_ |>.aestronglyMeasurable
    refine Measurable.aemeasurable ?_
    rw [measurable_pi_iff]
    intro i
    fin_cases i
    · exact Real.measurable_cos.comp (Real.measurable_log.comp hf_meas)
    · exact (Real.measurable_sin.comp (Real.measurable_log.comp hf_meas)).neg
  have hsmulR : AEStronglyMeasurable
      (fun x ↦ (logPotentialPartialFDeriv a p N x).smulRight
        (WithLp.toLp 2
          ![Real.cos (Real.log (logPotentialPartial a p N x)),
            -Real.sin (Real.log (logPotentialPartial a p N x))]))
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r)) :=
    (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 2))).aestronglyMeasurable_comp₂ hdf_meas hw_meas
  have hinv_meas : Measurable (fun x ↦ (logPotentialPartial a p N x)⁻¹) := hf_meas.inv
  have heq_du : prescribedSingularityApproxFDeriv a p N = fun x ↦
      (logPotentialPartial a p N x)⁻¹ • (logPotentialPartialFDeriv a p N x).smulRight
        (WithLp.toLp 2
          ![Real.cos (Real.log (logPotentialPartial a p N x)),
            -Real.sin (Real.log (logPotentialPartial a p N x))]) :=
    funext fun x ↦ by rw [prescribedSingularityApproxFDeriv_apply, sinCosLogFDeriv_def]
  rw [heq_du]
  exact (hinv_meas.aemeasurable.smul hsmulR.aemeasurable).aestronglyMeasurable

/-- `prescribedSingularitySol a p` belongs to `L²(B(0, r))` and `L^∞(B(0, r))`. -/
theorem memLp_prescribedSingularitySol {a : ℕ → ℝ} {p : ℕ → EuclideanSpace ℝ (Fin 2)}
    {r : ℝ} (hr0 : 0 < r) (hr : 2 * r < 1) (ha : ∀ i, 0 < a i)
    (hp : ∀ i, p i ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r)
    (ha2 : Summable fun i ↦ a i ^ (1 / 2 : ℝ)) :
    MemLp (prescribedSingularitySol a p) 2
        (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r)) ∧
      MemLp (prescribedSingularitySol a p) ∞
        (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r)) := by
  have hm : AEStronglyMeasurable (prescribedSingularitySol a p)
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r)) :=
    aestronglyMeasurable_of_tendsto_ae Filter.atTop
      (fun N ↦ aestronglyMeasurable_prescribedSingularityApprox a p N r)
      (ae_tendsto_prescribedSingularityApprox hr0 hr ha hp ha2)
  have htop : MemLp (prescribedSingularitySol a p) ∞
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r)) :=
    memLp_top_of_bound hm 1 (Filter.Eventually.of_forall fun x ↦ by simp)
  have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r)) :=
    ⟨by simp [measure_ball_lt_top]⟩
  exact ⟨htop.mono_exponent le_top, htop⟩

/-- `prescribedSingularityFDeriv a p` belongs to `L²(B(0, r))`. -/
theorem memLp_prescribedSingularityFDeriv {a : ℕ → ℝ} {p : ℕ → EuclideanSpace ℝ (Fin 2)}
    {r : ℝ} (hr0 : 0 < r) (hr : 2 * r < 1) (ha : ∀ i, 0 < a i)
    (hp : ∀ i, p i ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r)
    (ha2 : Summable fun i ↦ a i ^ (1 / 2 : ℝ))
    (ha3 : Summable fun i ↦ a i ^ (1 / 3 : ℝ)) :
    MemLp (prescribedSingularityFDeriv a p) 2
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r)) := by
  obtain ⟨hlim_du, hlim_fd⟩ := ae_tendsto_fderiv_prescribedSingularityApprox hr0 hr ha hp ha2
  have hm : AEStronglyMeasurable (prescribedSingularityFDeriv a p)
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r)) :=
    aestronglyMeasurable_of_tendsto_ae Filter.atTop
      (fun N ↦ aestronglyMeasurable_prescribedSingularityApproxFDeriv a p N r) hlim_du
  refine (memLp_two_iff_integrable_sq_norm hm).2 ?_
  have hdom := integrableOn_sobolevDominator hr0 hr ha hp ha3
  refine hdom.mono' (hm.norm.pow 2) ?_
  filter_upwards [ae_sq_hilbertSchmidtNorm_fderiv_approx_le_sobolevDominator hr0 hr ha hp ha2 ha3,
    hlim_fd] with x hle hlim
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hsq_lim : Filter.Tendsto
      (fun N ↦ (fderiv ℝ (prescribedSingularityApprox a p N) x).hilbertSchmidtNorm ^ 2)
      Filter.atTop (𝓝 ((prescribedSingularityFDeriv a p x).hilbertSchmidtNorm ^ 2)) :=
    continuous_sq_hilbertSchmidtNorm_plane.continuousAt.tendsto.comp hlim
  have hhs_le : (prescribedSingularityFDeriv a p x).hilbertSchmidtNorm ^ 2 ≤
      sobolevDominator a p r x :=
    le_of_tendsto hsq_lim (Filter.eventually_atTop.2 ⟨1, fun N hN ↦ hle N hN⟩)
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_le_hilbertSchmidtNorm_plane _) 2).trans hhs_le

/-- `L¹(B(0, r))` convergence of `prescribedSingularityApprox a p N` to
`prescribedSingularitySol a p` as `N → ∞`. -/
theorem tendsto_lintegral_enorm_sub_prescribedSingularityApprox {a : ℕ → ℝ}
    {p : ℕ → EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hr0 : 0 < r) (hr : 2 * r < 1) (ha : ∀ i, 0 < a i)
    (hp : ∀ i, p i ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r)
    (ha2 : Summable fun i ↦ a i ^ (1 / 2 : ℝ)) :
    Filter.Tendsto (fun N ↦ ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r,
        ‖prescribedSingularityApprox a p N x - prescribedSingularitySol a p x‖ₑ)
      Filter.atTop (𝓝 0) := by
  let μ := volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r)
  have hu_meas := (memLp_prescribedSingularitySol hr0 hr ha hp ha2).1.aestronglyMeasurable
  have hdom : Integrable (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (2 : ℝ)) μ :=
    integrableOn_const (C := (2 : ℝ)) measure_ball_lt_top.ne
  have hlim : Filter.Tendsto (fun N ↦ ∫ x,
      ‖prescribedSingularityApprox a p N x - prescribedSingularitySol a p x‖ ∂μ)
      Filter.atTop (𝓝 0) := by
    have h0 := tendsto_integral_of_dominated_convergence (fun _ ↦ (2 : ℝ))
      (fun N ↦ ((aestronglyMeasurable_prescribedSingularityApprox a p N r).sub hu_meas).norm)
      hdom
      (fun N ↦ Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        calc ‖prescribedSingularityApprox a p N x - prescribedSingularitySol a p x‖
            ≤ ‖prescribedSingularityApprox a p N x‖ + ‖prescribedSingularitySol a p x‖ :=
              norm_sub_le _ _
          _ = 1 + 1 := by simp
          _ = 2 := by norm_num)
      (by
        filter_upwards [ae_tendsto_prescribedSingularityApprox hr0 hr ha hp ha2] with x hx
        exact tendsto_iff_norm_sub_tendsto_zero.1 hx)
    rwa [integral_zero] at h0
  have heq : (fun N ↦ ∫⁻ x,
      ‖prescribedSingularityApprox a p N x - prescribedSingularitySol a p x‖ₑ ∂μ) =
      fun N ↦ ENNReal.ofReal (∫ x,
        ‖prescribedSingularityApprox a p N x - prescribedSingularitySol a p x‖ ∂μ) := by
    funext N
    have hint : Integrable
        (fun x ↦ prescribedSingularityApprox a p N x - prescribedSingularitySol a p x) μ :=
      hdom.mono' ((aestronglyMeasurable_prescribedSingularityApprox a p N r).sub hu_meas)
        (Filter.Eventually.of_forall fun x ↦ by
          calc ‖prescribedSingularityApprox a p N x - prescribedSingularitySol a p x‖
              ≤ ‖prescribedSingularityApprox a p N x‖ + ‖prescribedSingularitySol a p x‖ :=
                norm_sub_le _ _
            _ = 1 + 1 := by simp
            _ = 2 := by norm_num)
    exact (ofReal_integral_norm_eq_lintegral_eNorm hint).symm
  rw [heq]
  simpa using ENNReal.tendsto_ofReal hlim

/-- `L²` and `L¹` convergence of `fderiv ℝ (prescribedSingularityApprox a p N)` to
`prescribedSingularityFDeriv a p` on `B(0, r)` as `N → ∞`. -/
theorem tendsto_lintegral_enorm_sub_fderiv_prescribedSingularityApprox {a : ℕ → ℝ}
    {p : ℕ → EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hr0 : 0 < r) (hr : 2 * r < 1) (ha : ∀ i, 0 < a i)
    (hp : ∀ i, p i ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r)
    (ha2 : Summable fun i ↦ a i ^ (1 / 2 : ℝ))
    (ha3 : Summable fun i ↦ a i ^ (1 / 3 : ℝ)) :
    Filter.Tendsto (fun N ↦ ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r,
        ‖fderiv ℝ (prescribedSingularityApprox a p N) x -
          prescribedSingularityFDeriv a p x‖ ^ 2)
      Filter.atTop (𝓝 0) ∧
    Filter.Tendsto (fun N ↦ ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r,
        ‖fderiv ℝ (prescribedSingularityApprox a p N) x -
          prescribedSingularityFDeriv a p x‖ₑ)
      Filter.atTop (𝓝 0) := by
  let μ := volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r)
  obtain ⟨hlim_du, hlim_fd⟩ := ae_tendsto_fderiv_prescribedSingularityApprox hr0 hr ha hp ha2
  have hdu_meas := (memLp_prescribedSingularityFDeriv hr0 hr ha hp ha2 ha3).aestronglyMeasurable
  have hae_fd_eq : ∀ N, (fderiv ℝ (prescribedSingularityApprox a p N)) =ᵐ[μ]
      prescribedSingularityApproxFDeriv a p N := by
    intro N
    rcases eq_or_ne N 0 with rfl | hN
    · filter_upwards with x
      have hzero : prescribedSingularityApprox a p 0 = fun _ ↦ WithLp.toLp 2 ![0, 1] := by
        funext y; ext i; fin_cases i <;> simp
      rw [hzero, fderiv_const_apply]
      ext v
      simp [prescribedSingularityApproxFDeriv_apply, sinCosLogFDeriv_apply,
        logPotentialPartialFDeriv_def]
    · filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet,
        ae_tendsto_logPotential_and_fderiv hr0 hr ha hp ha2] with x hxB hx
      have hx_not_PN : x ∉ ((Finset.range N).image p : Set (EuclideanSpace ℝ (Fin 2))) := by
        intro hmem
        rcases Finset.mem_image.1 (Finset.mem_coe.1 hmem) with ⟨i, _, rfl⟩
        exact hx.1 (Set.mem_range_self i)
      exact fderiv_prescribedSingularityApprox (Nat.pos_of_ne_zero hN) hr
        (fun i _ ↦ ha i) (fun i _ ↦ hp i) ⟨hxB, hx_not_PN⟩
  have hfd_meas : ∀ N, AEStronglyMeasurable (fderiv ℝ (prescribedSingularityApprox a p N)) μ :=
    fun N ↦ (aestronglyMeasurable_prescribedSingularityApproxFDeriv a p N r).congr
      (hae_fd_eq N).symm
  have hdom_phi := integrableOn_sobolevDominator hr0 hr ha hp ha3
  have hae_le_phi := ae_sq_hilbertSchmidtNorm_fderiv_approx_le_sobolevDominator hr0 hr ha hp ha2 ha3
  have hdu_le_phi : ∀ᵐ x ∂μ,
      ‖prescribedSingularityFDeriv a p x‖ ^ 2 ≤ sobolevDominator a p r x := by
    filter_upwards [hae_le_phi, hlim_fd] with x hle hlim
    have hsq_lim : Filter.Tendsto
        (fun N ↦ (fderiv ℝ (prescribedSingularityApprox a p N) x).hilbertSchmidtNorm ^ 2)
        Filter.atTop (𝓝 ((prescribedSingularityFDeriv a p x).hilbertSchmidtNorm ^ 2)) :=
      continuous_sq_hilbertSchmidtNorm_plane.continuousAt.tendsto.comp hlim
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_le_hilbertSchmidtNorm_plane _) 2).trans
      (le_of_tendsto hsq_lim (Filter.eventually_atTop.2 ⟨1, fun N hN ↦ hle N hN⟩))
  let diff : ℕ → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    fun N x ↦ fderiv ℝ (prescribedSingularityApprox a p N) x - prescribedSingularityFDeriv a p x
  have hdiff_meas : ∀ N, AEStronglyMeasurable (diff N) μ := fun N ↦ (hfd_meas N).sub hdu_meas
  have hae_sq_bound : ∀ N, ∀ᵐ x ∂μ, ‖diff N x‖ ^ 2 ≤ 4 * sobolevDominator a p r x := by
    intro N
    rcases eq_or_ne N 0 with rfl | hN
    · filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet, hdu_le_phi]
        with x hxB hdu
      have hzero : prescribedSingularityApprox a p 0 = fun _ ↦ WithLp.toLp 2 ![0, 1] := by
        funext y; ext i; fin_cases i <;> simp
      dsimp only [diff]
      rw [hzero, fderiv_const_apply, zero_sub, norm_neg]
      linarith [sobolevDominator_nonneg hr ha hp hxB]
    · filter_upwards [hae_le_phi, hdu_le_phi] with x hle hdu
      have h1 : ‖fderiv ℝ (prescribedSingularityApprox a p N) x‖ ^ 2 ≤
          sobolevDominator a p r x :=
        (pow_le_pow_left₀ (norm_nonneg _) (norm_le_hilbertSchmidtNorm_plane _) 2).trans
          (hle N (Nat.pos_of_ne_zero hN))
      have htri : ‖diff N x‖ ≤
          ‖fderiv ℝ (prescribedSingularityApprox a p N) x‖ +
            ‖prescribedSingularityFDeriv a p x‖ := norm_sub_le _ _
      calc ‖diff N x‖ ^ 2
          ≤ (‖fderiv ℝ (prescribedSingularityApprox a p N) x‖ +
              ‖prescribedSingularityFDeriv a p x‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) htri 2
        _ ≤ 2 * (‖fderiv ℝ (prescribedSingularityApprox a p N) x‖ ^ 2 +
              ‖prescribedSingularityFDeriv a p x‖ ^ 2) := by
            nlinarith [sq_nonneg (‖fderiv ℝ (prescribedSingularityApprox a p N) x‖ -
              ‖prescribedSingularityFDeriv a p x‖)]
        _ ≤ 2 * (sobolevDominator a p r x + sobolevDominator a p r x) := by gcongr
        _ = 4 * sobolevDominator a p r x := by ring
  have hlim_sq : Filter.Tendsto (fun N ↦ ∫ x, ‖diff N x‖ ^ 2 ∂μ) Filter.atTop (𝓝 0) := by
    have h0 := tendsto_integral_of_dominated_convergence (fun x ↦ 4 * sobolevDominator a p r x)
      (fun N ↦ ((hdiff_meas N).norm.aemeasurable.pow_const 2).aestronglyMeasurable)
      (hdom_phi.const_mul 4)
      (fun N ↦ by
        filter_upwards [hae_sq_bound N] with x hx
        rwa [Real.norm_of_nonneg (sq_nonneg _)])
      (by
        filter_upwards [hlim_fd] with x hx
        have h0 : Filter.Tendsto (fun N ↦ ‖diff N x‖) Filter.atTop (𝓝 0) :=
          tendsto_iff_norm_sub_tendsto_zero.1 hx
        have hsq := (continuous_pow 2).continuousAt.tendsto.comp h0
        simpa only [Function.comp_def, zero_pow (by norm_num : 2 ≠ 0)] using hsq)
    rwa [integral_zero] at h0
  have hdom_l1 : Integrable (fun x ↦ 1 + 4 * sobolevDominator a p r x) μ :=
    (integrableOn_const (C := (1 : ℝ)) measure_ball_lt_top.ne).add (hdom_phi.const_mul 4)
  have hlim_l1 : Filter.Tendsto (fun N ↦ ∫ x, ‖diff N x‖ ∂μ) Filter.atTop (𝓝 0) := by
    have h0 := tendsto_integral_of_dominated_convergence
      (fun x ↦ 1 + 4 * sobolevDominator a p r x)
      (fun N ↦ (hdiff_meas N).norm)
      hdom_l1
      (fun N ↦ by
        filter_upwards [hae_sq_bound N] with x hx
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        nlinarith [sq_nonneg (‖diff N x‖ - 1)])
      (by
        filter_upwards [hlim_fd] with x hx
        exact tendsto_iff_norm_sub_tendsto_zero.1 hx)
    rwa [integral_zero] at h0
  refine ⟨hlim_sq, ?_⟩
  have heq : (fun N ↦ ∫⁻ x, ‖diff N x‖ₑ ∂μ) =
      fun N ↦ ENNReal.ofReal (∫ x, ‖diff N x‖ ∂μ) := by
    funext N
    have hint : Integrable (diff N) μ := by
      refine hdom_l1.mono' (hdiff_meas N) ?_
      filter_upwards [hae_sq_bound N] with x hx
      nlinarith [sq_nonneg (‖diff N x‖ - 1)]
    exact (ofReal_integral_norm_eq_lintegral_eNorm hint).symm
  rw [heq]
  simpa using ENNReal.tendsto_ofReal hlim_l1

end Papers.arxiv_2402_09224
