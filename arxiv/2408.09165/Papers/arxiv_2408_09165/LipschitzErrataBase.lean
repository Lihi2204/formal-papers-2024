module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: He Wang, Jizheng Huang, Yu Liu,
   "Boundedness of fractional integrals and fractional derivatives on Laguerre Lipschitz
   spaces", arXiv:2408.09165, https://arxiv.org/abs/2408.09165. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2408_09165/README.md.
-/

public import Papers.arxiv_2408_09165.Lipschitz

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Analytical Helpers for Semigroup Counterexamples (`\label{eq18.1}` and `\label{eq29}`)

Shared 1D closed forms, exact subordinator `L^1` derivative norms, open-set `L^∞` lower bounds,
and the first-order Laguerre Lipschitz estimate used by `LipschitzErrata.lean` to refute the
literal missing-factor forms of `\label{eq18.1}` and `\label{eq29}` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2408_09165.laguerreHeatSemigroup_exp_neg_mul`: exact 1D closed form of
  `T_s^0 (exp (-a * y 0))` for `a > 0`, `s > 0`, and `x ∈ posOrthant 1`.
* `Papers.arxiv_2408_09165.integral_abs_deriv_subordinatorDensity_eq` and
  `Papers.arxiv_2408_09165.integral_abs_iteratedDeriv_two_subordinatorDensity_eq`: exact
  `L^1((0, ∞))` norms of `∂_t g(t, ·)` and `∂_t^2 g(t, ·)`.
* `Papers.arxiv_2408_09165.eLpNorm_top_gt_of_open_nonempty_posOrthant`: open-set `L^∞(μ_α)`
  lower bound criterion via mutual absolute continuity with Lebesgue volume.
* `Papers.arxiv_2408_09165.integral_subordinatorDensity_inv_one_add_eq`: geometric-series
  expansion of `∫_0^∞ g(t, s) (1 + a (1 - e^{-s}))⁻¹ ds`.
* `Papers.arxiv_2408_09165.tExp`: the 1D heat-semigroup kernel profile
  `s ↦ (1 + a (1 - e^{-s}))⁻¹ exp (-a e^{-s} x₀ / (1 + a (1 - e^{-s})))`.
* `Papers.arxiv_2408_09165.hasLaguerreDerivBound_exp_neg_one`: explicit
  `HasLaguerreDerivBound` membership of `y ↦ exp (-y 0)` in `Lip_{1/400}(μ_0)`.

## Source correspondence

* Supports the counterexamples in `LipschitzErrata.lean` for literal Proposition 3.3
  (`main.tex:639-651`) and literal Proposition
  (`main.tex:1034-1037`).

## Formalization Notes

See `Papers/arxiv_2408_09165/LipschitzErrata.lean` and `README.md#formalization-notes`.
-/

public section

noncomputable section

open Finset Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Nat Topology

namespace Papers.arxiv_2408_09165

/-! ### 1. Shared 1D Closed Form and Exact Subordinator `L^1` Norms -/

/-- The exponential profile `y ↦ exp (-a * y 0)` (`a ≥ 0`) lies in `L^∞(μ_0)` on `(0, ∞)^1`. -/
theorem memLp_top_exp_neg_mul {a : ℝ} (ha : 0 ≤ a) :
    MemLp (fun y : Fin 1 → ℝ ↦ Real.exp (-a * y 0)) ⊤ (laguerreMeasureMulti (fun _ ↦ 0)) := by
  have hm : AEStronglyMeasurable (fun y : Fin 1 → ℝ ↦ Real.exp (-a * y 0))
      (laguerreMeasureMulti (fun _ ↦ 0)) :=
    ((Real.continuous_exp.comp (continuous_const.mul (continuous_apply 0))).measurable
      ).aestronglyMeasurable
  refine lt_of_le_of_lt (eLpNorm_le_of_ae_bound (p := (⊤ : ℝ≥0∞)) (C := 1) hm ?_) (by simp)
  filter_upwards [ae_mem_posOrthant_laguerreMeasureMulti (fun _ : Fin 1 ↦ (0 : ℝ))] with y hy
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (mem_posOrthant_iff.mp hy 0).le

/-- Exact 1D closed form of `T_s^0` on `y ↦ exp (-a * y 0)` (`a > 0`, `0 < s`,
`x ∈ posOrthant 1`). -/
theorem laguerreHeatSemigroup_exp_neg_mul {a s : ℝ} (ha : 0 < a) (hs : 0 < s)
    {x : Fin 1 → ℝ} (hx : x ∈ posOrthant 1) :
    laguerreHeatSemigroup (fun _ : Fin 1 ↦ 0) s (fun y ↦ Real.exp (-a * y 0)) x =
      (1 + a * (1 - Real.exp (-s)))⁻¹ *
        Real.exp (-a * Real.exp (-s) * x 0 / (1 + a * (1 - Real.exp (-s)))) := by
  have hα : ∀ i : Fin 1, -1 < (fun _ : Fin 1 ↦ (0 : ℝ)) i := fun _ ↦ by norm_num
  rw [laguerreHeatSemigroup_eq_setIntegral_posOrthant hα hs _ hx]
  let e := MeasurableEquiv.funUnique (Fin 1) ℝ
  have he_mp : MeasurePreserving e volume volume :=
    MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
  have hpre : e ⁻¹' Set.Ioi (0 : ℝ) = posOrthant 1 := by
    ext y
    simp only [Set.mem_preimage, Set.mem_Ioi, mem_posOrthant_iff, e,
      MeasurableEquiv.funUnique_apply]
    exact ⟨fun h i ↦ by rw [Fin.eq_zero i]; exact h, fun h ↦ h 0⟩
  set u : ℝ := x 0
  set r : ℝ := Real.exp (-s)
  have hu : 0 < u := mem_posOrthant_iff.mp hx 0
  have hr : 0 < r := Real.exp_pos (-s)
  have h1r : 0 < 1 - r := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs))
  have h1a : 0 < 1 + a * (1 - r) := by positivity
  set c : ℝ := a + (1 - r)⁻¹
  have hc : 0 < c := by positivity
  let ker1 : ℝ → ℝ := fun v ↦
    (1 - r)⁻¹ * Real.exp (-(r * u + v) / (1 - r)) *
      Real.besselI 0 (2 * Real.sqrt (r * u * v) / (1 - r)) * Real.exp (-a * v)
  have hker_eq : ∀ y : Fin 1 → ℝ,
      laguerreLebesgueHeatKernel (fun _ : Fin 1 ↦ 0) s x y * Real.exp (-a * y 0) =
        ker1 (e y) := fun y ↦ by
    have hy0 : y 0 = y default := congrArg y (Subsingleton.elim _ _)
    simp only [laguerreLebesgueHeatKernel_def, Fin.prod_univ_one, zero_div, pow_one, zero_mul,
      add_zero, Real.rpow_zero, one_mul, ker1, e, MeasurableEquiv.funUnique_apply, r, u, hy0]
    ring
  simp_rw [hker_eq]
  rw [← hpre, he_mp.setIntegral_preimage_emb e.measurableEmbedding ker1 (Set.Ioi 0)]
  let F : ℕ → ℝ → ℝ := fun j v ↦
    (1 - r)⁻¹ * Real.exp (-r * u / (1 - r)) *
      ((r * u / (1 - r) ^ 2) ^ j / ((j ! : ℝ) * (j ! : ℝ))) * (v ^ j * Real.exp (-(c * v)))
  have hF_sum : ∀ v ∈ Set.Ioi (0 : ℝ), ker1 v = ∑' j : ℕ, F j v := by
    intro v (hv : 0 < v)
    have hbes := (Real.hasSum_besselI_natCast 0 (2 * Real.sqrt (r * u * v) / (1 - r))).mul_left
      ((1 - r)⁻¹ * Real.exp (-(r * u + v) / (1 - r))) |>.mul_right (Real.exp (-a * v))
    simp only [Nat.cast_zero, add_zero] at hbes
    dsimp only [ker1]; rw [← hbes.tsum_eq]
    refine tsum_congr fun j ↦ ?_
    have harg : (2 * Real.sqrt (r * u * v) / (1 - r) / 2) ^ (2 * j) =
        (r * u / (1 - r) ^ 2) ^ j * v ^ j := by
      rw [show 2 * Real.sqrt (r * u * v) / (1 - r) / 2 = Real.sqrt (r * u * v) / (1 - r) by ring,
        pow_mul, div_pow, Real.sq_sqrt (by positivity),
        show r * u * v / (1 - r) ^ 2 = (r * u / (1 - r) ^ 2) * v by ring, mul_pow]
    have hexp : Real.exp (-(r * u + v) / (1 - r)) * Real.exp (-a * v) =
        Real.exp (-r * u / (1 - r)) * Real.exp (-(c * v)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp [c]; field_simp [h1r.ne']; ring
    rw [harg]; dsimp [F]
    rw [show (1 - r)⁻¹ * Real.exp (-(r * u + v) / (1 - r)) *
          ((r * u / (1 - r) ^ 2) ^ j * v ^ j / ((j ! : ℝ) * (j ! : ℝ))) * Real.exp (-a * v) =
        (1 - r)⁻¹ * (Real.exp (-(r * u + v) / (1 - r)) * Real.exp (-a * v)) *
          ((r * u / (1 - r) ^ 2) ^ j / ((j ! : ℝ) * (j ! : ℝ))) * v ^ j by ring, hexp]
    ring
  have hF_int (j : ℕ) : IntegrableOn (F j) (Set.Ioi 0) :=
    IntegrableOn.congr_fun
      ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi
        (a := (j : ℝ) + 1) (by positivity) hc).const_mul
        ((1 - r)⁻¹ * Real.exp (-r * u / (1 - r)) *
          ((r * u / (1 - r) ^ 2) ^ j / ((j ! : ℝ) * (j ! : ℝ)))))
      (fun v _ ↦ by simp only [F, add_sub_cancel_right, Real.rpow_natCast])
      measurableSet_Ioi
  have hF_eval (j : ℕ) :
      ∫ v in Set.Ioi (0 : ℝ), F j v =
        (1 + a * (1 - r))⁻¹ * Real.exp (-r * u / (1 - r)) *
          ((r * u / ((1 - r) * (1 + a * (1 - r)))) ^ j / (j ! : ℝ)) := by
    have hc_eq : c = (1 + a * (1 - r)) / (1 - r) := by dsimp [c]; field_simp [h1r.ne']; ring
    have hinv : (1 - r)⁻¹ / c = (1 + a * (1 - r))⁻¹ := by
      rw [hc_eq]; field_simp [h1r.ne', h1a.ne']
    have hpow : (r * u / (1 - r) ^ 2) ^ j / c ^ j =
        (r * u / ((1 - r) * (1 + a * (1 - r)))) ^ j := by
      rw [← div_pow, hc_eq]; congr 1; field_simp [h1r.ne', h1a.ne']
    have hj : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hint_pow : ∫ v in Set.Ioi (0 : ℝ), v ^ j * Real.exp (-(c * v)) =
        (j ! : ℝ) / (c ^ j * c) := by
      have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (j : ℝ) + 1) (by positivity) hc
      have hcongr : ∫ v in Set.Ioi (0 : ℝ), v ^ j * Real.exp (-(c * v)) =
          ∫ v in Set.Ioi (0 : ℝ), v ^ (((j : ℝ) + 1) - 1) * Real.exp (-(c * v)) :=
        setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ by
          rw [add_sub_cancel_right, Real.rpow_natCast]
      rw [hcongr, h, Real.Gamma_nat_eq_factorial,
        show (j : ℝ) + 1 = ((j + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
        one_div, inv_pow, pow_succ]
      ring
    dsimp [F]
    rw [integral_const_mul, hint_pow,
      show (1 - r)⁻¹ * Real.exp (-r * u / (1 - r)) *
          ((r * u / (1 - r) ^ 2) ^ j / ((j ! : ℝ) * (j ! : ℝ))) * ((j ! : ℝ) / (c ^ j * c)) =
        ((1 - r)⁻¹ / c) * Real.exp (-r * u / (1 - r)) *
          (((r * u / (1 - r) ^ 2) ^ j / c ^ j) / (j ! : ℝ)) * ((j ! : ℝ) / (j ! : ℝ)) by
        field_simp [hj, hc.ne', h1r.ne'],
      div_self hj, mul_one, hinv, hpow]
  have hexp_sum : HasSum (fun j : ℕ ↦ (r * u / ((1 - r) * (1 + a * (1 - r)))) ^ j / (j ! : ℝ))
      (Real.exp (r * u / ((1 - r) * (1 + a * (1 - r))))) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp _
  have hF_norm_sum : Summable fun j : ℕ ↦ ∫ v in Set.Ioi (0 : ℝ), ‖F j v‖ := by
    have heq : (fun j : ℕ ↦ ∫ v in Set.Ioi (0 : ℝ), ‖F j v‖) =
        fun j : ℕ ↦ (1 + a * (1 - r))⁻¹ * Real.exp (-r * u / (1 - r)) *
          ((r * u / ((1 - r) * (1 + a * (1 - r)))) ^ j / (j ! : ℝ)) := by
      ext j; rw [← hF_eval j]
      refine setIntegral_congr_fun measurableSet_Ioi fun v (hv : 0 < v) ↦ ?_
      rw [Real.norm_of_nonneg]; dsimp [F]; positivity
    rw [heq]; exact (hexp_sum.mul_left _).summable
  rw [setIntegral_congr_fun measurableSet_Ioi hF_sum,
    ← integral_tsum_of_summable_integral_norm hF_int hF_norm_sum]
  have htot := (hexp_sum.mul_left ((1 + a * (1 - r))⁻¹ * Real.exp (-r * u / (1 - r)))).tsum_eq
  simp_rw [hF_eval]; rw [htot, mul_assoc, ← Real.exp_add]
  congr 2; field_simp [h1r.ne', h1a.ne']; ring

private lemma integral_Ioc_of_hasDerivAt_of_tendsto' {b m : ℝ} (hb : 0 < b) {F F' : ℝ → ℝ}
    (hderiv : ∀ x ∈ Set.Ioc 0 b, HasDerivAt F (F' x) x)
    (hF'int : IntegrableOn F' (Set.Ioc 0 b)) (hF0 : Tendsto F (𝓝[>] 0) (𝓝 m)) :
    ∫ x in Set.Ioc 0 b, F' x = F b - m := by
  let a : ℕ → ℝ := fun n ↦ b / ((n : ℝ) + 2)
  have ha_pos (n : ℕ) : 0 < a n := by positivity
  have ha_le (n : ℕ) : a n ≤ b := div_le_self hb.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have ha_tend : Tendsto a atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hcov : MeasureTheory.AECover (volume.restrict (Set.Ioc 0 b)) atTop
      (fun n ↦ Set.Ioc (a n) b) :=
    MeasureTheory.aecover_Ioc_of_Ioc (μ := volume) ha_tend (tendsto_const_nhds (x := b))
  have hlim_lhs : Tendsto (fun n ↦ ∫ x in Set.Ioc (a n) b, F' x) atTop
      (𝓝 (∫ x in Set.Ioc 0 b, F' x)) := by
    refine (hcov.integral_tendsto_of_countably_generated hF'int).congr fun n ↦ ?_
    rw [Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc_left (ha_pos n).le)]
  have heq (n : ℕ) : ∫ x in Set.Ioc (a n) b, F' x = F b - F (a n) := by
    rw [← intervalIntegral.integral_of_le (ha_le n)]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx ↦ ?_)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (ha_le n)).mpr
        (hF'int.mono_set (Set.Ioc_subset_Ioc_left (ha_pos n).le)))
    rw [Set.uIcc_of_le (ha_le n)] at hx
    exact hderiv x ⟨lt_of_lt_of_le (ha_pos n) hx.1, hx.2⟩
  exact tendsto_nhds_unique (hlim_lhs.congr heq)
    (tendsto_const_nhds.sub (hF0.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within a
      ha_tend (.of_forall ha_pos))))

private lemma integral_Ioc_and_Ioi_of_hasDerivAt {m : ℝ} (hm : 0 < m) {f F : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ioi 0)) (hderiv : ∀ s > 0, HasDerivAt F (f s) s)
    (h0 : Tendsto F (𝓝[>] 0) (𝓝 0)) (hinf : Tendsto F atTop (𝓝 0)) :
    (∫ s in Set.Ioc 0 m, f s = F m) ∧ (∫ s in Set.Ioi m, f s = -F m) := by
  refine ⟨?_, ?_⟩
  · simpa using integral_Ioc_of_hasDerivAt_of_tendsto' hm (fun r hr ↦ hderiv r hr.1)
      (hf.mono_set Set.Ioc_subset_Ioi_self) h0
  · simpa using integral_Ioi_of_hasDerivAt_of_tendsto
      (hderiv m hm).continuousAt.continuousWithinAt
      (fun r (hr : m < r) ↦ hderiv r (hm.trans hr))
      (hf.mono_set (Set.Ioi_subset_Ioi hm.le)) hinf

private lemma tendsto_mul_rpow_neg_exp_neg_div_nhdsGT {c p A : ℝ} (hp : p < 2) (hA : 0 < A) :
    Tendsto (fun r : ℝ ↦ c * r ^ (-p) * Real.exp (-A / r)) (𝓝[>] 0) (𝓝 0) := by
  have hbd : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ‖c * r ^ (-p) * Real.exp (-A / r)‖ ≤ |c| * (2 / A ^ 2) * r ^ (2 - p) := by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    have hexp_le : Real.exp (-A / r) ≤ 2 * r ^ 2 / A ^ 2 := by
      have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ A / r) 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
        Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one,
        show ((2 : ℕ)! : ℝ) = 2 by norm_num] at hsum
      have h2 : (A / r) ^ 2 / 2 ≤ Real.exp (A / r) := by
        linarith [show 0 ≤ (1 : ℝ) + A / r by positivity]
      rw [show -A / r = -(A / r) by ring, Real.exp_neg]
      exact (inv_anti₀ (by positivity) h2).trans_eq (by field_simp [hr.ne', hA.ne'])
    have hr_eq : r ^ (-p) * r ^ 2 = r ^ (2 - p) := by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_add hr, Nat.cast_ofNat]; congr 1; ring
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr _),
      abs_of_pos (Real.exp_pos _)]
    calc |c| * r ^ (-p) * Real.exp (-A / r)
        ≤ |c| * r ^ (-p) * (2 * r ^ 2 / A ^ 2) := mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = |c| * (2 / A ^ 2) * (r ^ (-p) * r ^ 2) := by ring
      _ = _ := by rw [hr_eq]
  have hc : ContinuousAt (fun r : ℝ ↦ r ^ (2 - p)) 0 :=
    continuousAt_id.rpow continuousAt_const (Or.inr (by linarith))
  have ht : Tendsto (fun r : ℝ ↦ r ^ (2 - p)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow (by linarith : 2 - p ≠ 0)] using hc.tendsto.mono_left nhdsWithin_le_nhds
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using ht.const_mul (|c| * (2 / A ^ 2)))
      (.of_forall fun _ ↦ norm_nonneg _) hbd)

private lemma tendsto_mul_rpow_neg_exp_neg_div_atTop {c p A : ℝ} (hp : 0 < p) (hA : 0 ≤ A) :
    Tendsto (fun r : ℝ ↦ c * r ^ (-p) * Real.exp (-A / r)) atTop (𝓝 0) := by
  have hbd : ∀ᶠ r in atTop, ‖c * r ^ (-p) * Real.exp (-A / r)‖ ≤ |c| * r ^ (-p) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr _),
      abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hA) hr.le))
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (tendsto_rpow_neg_atTop hp).const_mul |c|)
      (.of_forall fun _ ↦ norm_nonneg _) hbd)

private lemma hasDerivAt_subordinatorDensity_left {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    HasDerivAt (fun u ↦ subordinatorDensity u s)
      ((2 * Real.sqrt Real.pi)⁻¹ * s ^ (-(3 / 2 : ℝ)) * (1 - t ^ 2 / (2 * s)) *
        Real.exp (-t ^ 2 / (4 * s))) t := by
  have hnhds : (fun u ↦ subordinatorDensity u s) =ᶠ[𝓝 t]
      fun u ↦ (2 * Real.sqrt Real.pi)⁻¹ * s ^ (-(3 / 2 : ℝ)) *
        (u * Real.exp (-u ^ 2 / (4 * s))) :=
    Filter.Eventually.mono (isOpen_Ioi.mem_nhds ht) fun u hu ↦ by
      dsimp only; rw [subordinatorDensity_eq_of_pos hu hs]; ring
  have hexp : HasDerivAt (fun u : ℝ ↦ -u ^ 2 / (4 * s)) (-(t / (2 * s))) t :=
    (((hasDerivAt_pow 2 t).const_mul (-(4 * s)⁻¹)).congr_of_eventuallyEq
      (.of_forall fun u ↦ by dsimp only; ring)).congr_deriv (by ring)
  refine ((((hasDerivAt_id t).mul hexp.exp).const_mul _).congr_deriv ?_).congr_of_eventuallyEq
    hnhds
  dsimp only [id_eq]; field_simp [hs.ne']; ring

private lemma deriv_subordinatorDensity_left {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    deriv (fun u ↦ subordinatorDensity u s) t =
      (2 * Real.sqrt Real.pi)⁻¹ * s ^ (-(3 / 2 : ℝ)) * (1 - t ^ 2 / (2 * s)) *
        Real.exp (-t ^ 2 / (4 * s)) :=
  (hasDerivAt_subordinatorDensity_left ht hs).deriv

private lemma hasDerivAt_antideriv_deriv_subordinatorDensity {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    HasDerivAt
      (fun r : ℝ ↦ -(Real.sqrt Real.pi)⁻¹ * r ^ (-(1 / 2 : ℝ)) * Real.exp (-t ^ 2 / (4 * r)))
      (deriv (fun u ↦ subordinatorDensity u s) t) s := by
  have hpow : HasDerivAt (fun r : ℝ ↦ r ^ (-(1 / 2 : ℝ)))
      (-(1 / 2 : ℝ) * s ^ (-(1 / 2 : ℝ) - 1)) s := hasDerivAt_rpow_const (Or.inl hs.ne')
  have hexp : HasDerivAt (fun r : ℝ ↦ -t ^ 2 / (4 * r)) (t ^ 2 / (4 * s ^ 2)) s :=
    (((hasDerivAt_inv hs.ne').const_mul (-t ^ 2 / 4)).congr_of_eventuallyEq
      (.of_forall fun r ↦ by ring)).congr_deriv (by ring)
  rw [deriv_subordinatorDensity_left ht hs]
  refine ((hpow.const_mul (-(Real.sqrt Real.pi)⁻¹)).mul hexp.exp).congr_deriv ?_
  have hs52 : s ^ (-(1 / 2 : ℝ) - 1) = s ^ (-(3 / 2 : ℝ)) := by congr 1; norm_num
  have hs12 : s ^ (-(1 / 2 : ℝ)) * s⁻¹ ^ 2 = s ^ (-(3 / 2 : ℝ)) * s⁻¹ := by
    have h32 : -(1 / 2 : ℝ) + -1 = -(3 / 2 : ℝ) := by norm_num
    rw [sq, ← mul_assoc]; nth_rw 1 [← Real.rpow_neg_one s]; rw [← Real.rpow_add hs, h32]
  rw [hs52, show t ^ 2 / (4 * s ^ 2) = (t ^ 2 / 4) * s⁻¹ ^ 2 by ring]
  calc -(Real.sqrt Real.pi)⁻¹ * (-(1 / 2 : ℝ) * s ^ (-(3 / 2 : ℝ))) * Real.exp (-t ^ 2 / (4 * s)) +
        -(Real.sqrt Real.pi)⁻¹ * s ^ (-(1 / 2 : ℝ)) *
          (Real.exp (-t ^ 2 / (4 * s)) * (t ^ 2 / 4 * s⁻¹ ^ 2))
      = ((2 * Real.sqrt Real.pi)⁻¹ * s ^ (-(3 / 2 : ℝ)) -
          (Real.sqrt Real.pi)⁻¹ * (t ^ 2 / 4) * (s ^ (-(1 / 2 : ℝ)) * s⁻¹ ^ 2)) *
          Real.exp (-t ^ 2 / (4 * s)) := by ring
    _ = _ := by rw [hs12]; ring

/-- Integrability of `s ↦ ∂_t g(t, s)` on `(0, ∞)` for `0 < t`. -/
theorem integrableOn_deriv_subordinatorDensity_Ioi {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun s ↦ deriv (fun u ↦ subordinatorDensity u s) t) (Set.Ioi 0) := by
  obtain ⟨_, _, hbd⟩ := exists_bound_integral_abs_iteratedDeriv_subordinatorDensity (k := 1) le_rfl
  simpa only [iteratedDeriv_one] using (hbd ht).1

private lemma integral_deriv_subordinatorDensity_split {t : ℝ} (ht : 0 < t) :
    (∫ s in Set.Ioc 0 (t ^ 2 / 2), deriv (fun u ↦ subordinatorDensity u s) t =
      -(Real.sqrt Real.pi)⁻¹ * (t ^ 2 / 2) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-t ^ 2 / (4 * (t ^ 2 / 2)))) ∧
    (∫ s in Set.Ioi (t ^ 2 / 2), deriv (fun u ↦ subordinatorDensity u s) t =
      -(-(Real.sqrt Real.pi)⁻¹ * (t ^ 2 / 2) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-t ^ 2 / (4 * (t ^ 2 / 2))))) := by
  refine integral_Ioc_and_Ioi_of_hasDerivAt (by positivity)
    (integrableOn_deriv_subordinatorDensity_Ioi ht)
    (fun r hr ↦ hasDerivAt_antideriv_deriv_subordinatorDensity ht hr) ?_ ?_
  · exact (tendsto_mul_rpow_neg_exp_neg_div_nhdsGT (c := -(Real.sqrt Real.pi)⁻¹)
      (p := (1 / 2 : ℝ)) (A := t ^ 2 / 4) (by norm_num) (by positivity)).congr fun r ↦ by
      congr 1; rw [neg_div, div_div, mul_comm 4 r]; ring
  · exact (tendsto_mul_rpow_neg_exp_neg_div_atTop (c := -(Real.sqrt Real.pi)⁻¹)
      (p := (1 / 2 : ℝ)) (A := t ^ 2 / 4) (by norm_num) (by positivity)).congr fun r ↦ by
      congr 1; rw [neg_div, div_div, mul_comm 4 r]; ring

/-- The integral `∫_0^∞ ∂_t g(t, s) ds` vanishes for all `t > 0`. -/
theorem integral_deriv_subordinatorDensity_eq_zero {t : ℝ} (ht : 0 < t) :
    ∫ s in Set.Ioi (0 : ℝ), deriv (fun u ↦ subordinatorDensity u s) t = 0 := by
  have hint := integrableOn_deriv_subordinatorDensity_Ioi ht
  obtain ⟨h1, h2⟩ := integral_deriv_subordinatorDensity_split ht
  rw [← Set.Ioc_union_Ioi_eq_Ioi (by positivity : (0 : ℝ) ≤ t ^ 2 / 2),
    setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set Set.Ioc_subset_Ioi_self)
      (hint.mono_set (Set.Ioi_subset_Ioi (by positivity))),
    h1, h2, add_neg_cancel]

/-- Exact `L^1((0, ∞))` norm of `∂_t g(t, ·)`:
`∫_0^∞ |∂_t g(t, s)| ds = 2 * √(2 / (π * e)) / t` for `0 < t`. -/
theorem integral_abs_deriv_subordinatorDensity_eq {t : ℝ} (ht : 0 < t) :
    ∫ s in Set.Ioi (0 : ℝ), |deriv (fun u ↦ subordinatorDensity u s) t| =
      2 * Real.sqrt (2 / (Real.pi * Real.exp 1)) / t := by
  have hint := integrableOn_deriv_subordinatorDensity_Ioi ht
  have hint_abs : IntegrableOn (fun s ↦ |deriv (fun u ↦ subordinatorDensity u s) t|)
      (Set.Ioi 0) := hint.abs
  have hm : 0 < t ^ 2 / 2 := by positivity
  obtain ⟨h1', h2'⟩ := integral_deriv_subordinatorDensity_split ht
  have hneg : Set.EqOn (fun s ↦ |deriv (fun u ↦ subordinatorDensity u s) t|)
      (fun s ↦ -deriv (fun u ↦ subordinatorDensity u s) t) (Set.Ioc 0 (t ^ 2 / 2)) := by
    intro s ⟨hs0, hsm⟩; dsimp only
    rw [deriv_subordinatorDensity_left ht hs0, abs_of_nonpos]
    have hfac : 1 - t ^ 2 / (2 * s) ≤ 0 := by rw [sub_nonpos, one_le_div (by positivity)]; linarith
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) hfac)
      (Real.exp_pos _).le
  have hpos : Set.EqOn (fun s ↦ |deriv (fun u ↦ subordinatorDensity u s) t|)
      (fun s ↦ deriv (fun u ↦ subordinatorDensity u s) t) (Set.Ioi (t ^ 2 / 2)) := by
    intro s (hs : t ^ 2 / 2 < s); have hs0 : 0 < s := hm.trans hs; dsimp only
    rw [deriv_subordinatorDensity_left ht hs0, abs_of_nonneg]
    have hfac : 0 ≤ 1 - t ^ 2 / (2 * s) := by rw [sub_nonneg, div_le_one (by positivity)]; linarith
    positivity
  have hval : -(-(Real.sqrt Real.pi)⁻¹ * (t ^ 2 / 2) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-t ^ 2 / (4 * (t ^ 2 / 2)))) =
      Real.sqrt (2 / (Real.pi * Real.exp 1)) / t := by
    have hpow : (t ^ 2 / 2) ^ (-(1 / 2 : ℝ)) = Real.sqrt 2 / t := by
      rw [Real.rpow_neg hm.le, ← Real.sqrt_eq_rpow, Real.sqrt_div (sq_nonneg t),
        Real.sqrt_sq ht.le, inv_div]
    have hexp1 : Real.exp (-t ^ 2 / (4 * (t ^ 2 / 2))) = (Real.sqrt (Real.exp 1))⁻¹ := by
      rw [show -t ^ 2 / (4 * (t ^ 2 / 2)) = -(1 / 2 : ℝ) by field_simp [ht.ne']; ring,
        Real.sqrt_eq_rpow, ← Real.rpow_neg (Real.exp_pos 1).le,
        Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp, one_mul]
    rw [neg_mul, neg_mul, neg_neg, hpow, hexp1, Real.sqrt_div zero_le_two,
      Real.sqrt_mul Real.pi_pos.le]; ring
  rw [← Set.Ioc_union_Ioi_eq_Ioi hm.le,
    setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint_abs.mono_set Set.Ioc_subset_Ioi_self) (hint_abs.mono_set (Set.Ioi_subset_Ioi hm.le)),
    setIntegral_congr_fun measurableSet_Ioc hneg, integral_neg, h1',
    setIntegral_congr_fun measurableSet_Ioi hpos, h2', hval]; ring

private lemma iteratedDeriv_two_subordinatorDensity_eq {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    iteratedDeriv 2 (fun u ↦ subordinatorDensity u s) t =
      t / (2 * Real.sqrt Real.pi) * s ^ (-(5 / 2 : ℝ)) * (t ^ 2 / (4 * s) - 3 / 2) *
        Real.exp (-t ^ 2 / (4 * s)) := by
  have h1 := hasDerivAt_subordinatorDensity_right ht hs
  have hnhds : (fun r ↦ subordinatorDensity t r) =ᶠ[𝓝 s]
      fun r ↦ (t / (2 * Real.sqrt Real.pi)) * r ^ (-(3 / 2 : ℝ)) *
        Real.exp (-t ^ 2 / (4 * r)) :=
    Filter.Eventually.mono (isOpen_Ioi.mem_nhds hs) fun _ hr ↦ subordinatorDensity_eq_of_pos ht hr
  have hpow : HasDerivAt (fun r : ℝ ↦ r ^ (-(3 / 2 : ℝ)))
      (-(3 / 2 : ℝ) * s ^ (-(3 / 2 : ℝ) - 1)) s := hasDerivAt_rpow_const (Or.inl hs.ne')
  have hexp : HasDerivAt (fun r : ℝ ↦ -t ^ 2 / (4 * r)) (t ^ 2 / (4 * s ^ 2)) s :=
    (((hasDerivAt_inv hs.ne').const_mul (-t ^ 2 / 4)).congr_of_eventuallyEq
      (.of_forall fun r ↦ by ring)).congr_deriv (by ring)
  rw [h1.unique (((hpow.const_mul (t / (2 * Real.sqrt Real.pi))).mul hexp.exp
    ).congr_of_eventuallyEq hnhds)]
  have hs52 : s ^ (-(3 / 2 : ℝ) - 1) = s ^ (-(5 / 2 : ℝ)) := by congr 1; norm_num
  have hs32 : s ^ (-(3 / 2 : ℝ)) * s⁻¹ ^ 2 = s ^ (-(5 / 2 : ℝ)) * s⁻¹ := by
    have h52 : -(3 / 2 : ℝ) + -1 = -(5 / 2 : ℝ) := by norm_num
    rw [sq, ← mul_assoc]; nth_rw 1 [← Real.rpow_neg_one s]; rw [← Real.rpow_add hs, h52]
  rw [hs52, show t ^ 2 / (4 * s ^ 2) = (t ^ 2 / 4) * s⁻¹ ^ 2 by ring]
  calc t / (2 * Real.sqrt Real.pi) * (-(3 / 2 : ℝ) * s ^ (-(5 / 2 : ℝ))) *
          Real.exp (-t ^ 2 / (4 * s)) +
        t / (2 * Real.sqrt Real.pi) * s ^ (-(3 / 2 : ℝ)) *
          (Real.exp (-t ^ 2 / (4 * s)) * (t ^ 2 / 4 * s⁻¹ ^ 2))
      = (t / (2 * Real.sqrt Real.pi) * (-(3 / 2 : ℝ) * s ^ (-(5 / 2 : ℝ))) +
          t / (2 * Real.sqrt Real.pi) * (t ^ 2 / 4) * (s ^ (-(3 / 2 : ℝ)) * s⁻¹ ^ 2)) *
          Real.exp (-t ^ 2 / (4 * s)) := by ring
    _ = _ := by rw [hs32]; ring

/-- Right-limit vanishing `g(t, s) → 0` as `s → 0+` (`0 < t`). -/
theorem tendsto_subordinatorDensity_nhdsGT {t : ℝ} (ht : 0 < t) :
    Tendsto (fun s : ℝ ↦ subordinatorDensity t s) (𝓝[>] 0) (𝓝 0) := by
  refine (tendsto_mul_rpow_neg_exp_neg_div_nhdsGT (c := t / (2 * Real.sqrt Real.pi))
    (p := (3 / 2 : ℝ)) (A := t ^ 2 / 4) (by norm_num) (by positivity)).congr'
    (Filter.Eventually.mono self_mem_nhdsWithin fun s (hs : 0 < s) ↦ ?_)
  dsimp only
  rw [subordinatorDensity_eq_of_pos ht hs, show -(t ^ 2 / 4) / s = -t ^ 2 / (4 * s) by ring]

/-- Infinity vanishing `g(t, s) → 0` as `s → +∞` (`0 < t`). -/
theorem tendsto_subordinatorDensity_atTop {t : ℝ} (ht : 0 < t) :
    Tendsto (fun s : ℝ ↦ subordinatorDensity t s) atTop (𝓝 0) := by
  refine (tendsto_mul_rpow_neg_exp_neg_div_atTop (c := t / (2 * Real.sqrt Real.pi))
    (p := (3 / 2 : ℝ)) (A := t ^ 2 / 4) (by norm_num) (by positivity)).congr'
    (Filter.Eventually.mono (eventually_gt_atTop 0) fun s hs ↦ ?_)
  dsimp only
  rw [subordinatorDensity_eq_of_pos ht hs, show -(t ^ 2 / 4) / s = -t ^ 2 / (4 * s) by ring]

/-- Integrability of `s ↦ ∂_t^2 g(t, s)` on `(0, ∞)` for `0 < t`. -/
theorem integrableOn_iteratedDeriv_two_subordinatorDensity_Ioi {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun s ↦ iteratedDeriv 2 (fun u ↦ subordinatorDensity u s) t) (Set.Ioi 0) := by
  obtain ⟨_, _, hbd⟩ :=
    exists_bound_integral_abs_iteratedDeriv_subordinatorDensity (k := 2) (by norm_num)
  exact (hbd ht).1

private lemma integral_iteratedDeriv_two_subordinatorDensity_split {t : ℝ} (ht : 0 < t) :
    (∫ s in Set.Ioc 0 (t ^ 2 / 6), iteratedDeriv 2 (fun u ↦ subordinatorDensity u s) t =
      subordinatorDensity t (t ^ 2 / 6)) ∧
    (∫ s in Set.Ioi (t ^ 2 / 6), iteratedDeriv 2 (fun u ↦ subordinatorDensity u s) t =
      -subordinatorDensity t (t ^ 2 / 6)) :=
  integral_Ioc_and_Ioi_of_hasDerivAt (by positivity)
    (integrableOn_iteratedDeriv_two_subordinatorDensity_Ioi ht)
    (fun s hs ↦ hasDerivAt_subordinatorDensity_right ht hs)
    (tendsto_subordinatorDensity_nhdsGT ht) (tendsto_subordinatorDensity_atTop ht)

/-- The integral `∫_0^∞ ∂_t^2 g(t, s) ds` vanishes for all `t > 0`. -/
theorem integral_iteratedDeriv_two_subordinatorDensity_eq_zero {t : ℝ} (ht : 0 < t) :
    ∫ s in Set.Ioi (0 : ℝ), iteratedDeriv 2 (fun u ↦ subordinatorDensity u s) t = 0 := by
  have hint := integrableOn_iteratedDeriv_two_subordinatorDensity_Ioi ht
  obtain ⟨h1, h2⟩ := integral_iteratedDeriv_two_subordinatorDensity_split ht
  rw [← Set.Ioc_union_Ioi_eq_Ioi (by positivity : (0 : ℝ) ≤ t ^ 2 / 6),
    setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set Set.Ioc_subset_Ioi_self)
      (hint.mono_set (Set.Ioi_subset_Ioi (by positivity))),
    h1, h2, add_neg_cancel]

/-- Exact `L^1((0, ∞))` norm of `∂_t^2 g(t, ·)`:
`∫_0^∞ |∂_t^2 g(t, s)| ds = 2 * √(54 / π) * e^{-3/2} / t^2` for `0 < t`. -/
theorem integral_abs_iteratedDeriv_two_subordinatorDensity_eq {t : ℝ} (ht : 0 < t) :
    ∫ s in Set.Ioi (0 : ℝ), |iteratedDeriv 2 (fun u ↦ subordinatorDensity u s) t| =
      2 * Real.sqrt (54 / Real.pi) * Real.exp (-(3 / 2 : ℝ)) / t ^ 2 := by
  have hint := integrableOn_iteratedDeriv_two_subordinatorDensity_Ioi ht
  have hint_abs : IntegrableOn
      (fun s ↦ |iteratedDeriv 2 (fun u ↦ subordinatorDensity u s) t|) (Set.Ioi 0) := hint.abs
  have hm : 0 < t ^ 2 / 6 := by positivity
  obtain ⟨h1', h2'⟩ := integral_iteratedDeriv_two_subordinatorDensity_split ht
  have hpos : Set.EqOn (fun s ↦ |iteratedDeriv 2 (fun u ↦ subordinatorDensity u s) t|)
      (fun s ↦ iteratedDeriv 2 (fun u ↦ subordinatorDensity u s) t) (Set.Ioc 0 (t ^ 2 / 6)) := by
    intro s ⟨hs0, hsm⟩; dsimp only
    rw [iteratedDeriv_two_subordinatorDensity_eq ht hs0, abs_of_nonneg]
    have hfac : 0 ≤ t ^ 2 / (4 * s) - 3 / 2 := by
      rw [sub_nonneg, div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    positivity
  have hneg : Set.EqOn (fun s ↦ |iteratedDeriv 2 (fun u ↦ subordinatorDensity u s) t|)
      (fun s ↦ -iteratedDeriv 2 (fun u ↦ subordinatorDensity u s) t) (Set.Ioi (t ^ 2 / 6)) := by
    intro s (hs : t ^ 2 / 6 < s); have hs0 : 0 < s := hm.trans hs; dsimp only
    rw [iteratedDeriv_two_subordinatorDensity_eq ht hs0, abs_of_nonpos]
    have hfac : t ^ 2 / (4 * s) - 3 / 2 ≤ 0 := by
      rw [sub_nonpos, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) hfac)
      (Real.exp_pos _).le
  have hval : 2 * subordinatorDensity t (t ^ 2 / 6) =
      2 * Real.sqrt (54 / Real.pi) * Real.exp (-(3 / 2 : ℝ)) / t ^ 2 := by
    rw [subordinatorDensity_eq_of_pos ht hm]
    have hpow : (t ^ 2 / 6) ^ (-(3 / 2 : ℝ)) = 6 * Real.sqrt 6 / t ^ 3 := by
      have h6 : (6 : ℝ) ^ (3 / 2 : ℝ) = 6 * Real.sqrt 6 := by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
          Real.rpow_one, Real.sqrt_eq_rpow]
      have ht2 : (t ^ 2) ^ (3 / 2 : ℝ) = t ^ 3 := by
        rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht.le, Nat.cast_ofNat,
          show (2 : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [Real.rpow_neg hm.le, Real.div_rpow (sq_nonneg t) (by norm_num), ht2, h6, inv_div]
    have hexp : Real.exp (-t ^ 2 / (4 * (t ^ 2 / 6))) = Real.exp (-(3 / 2 : ℝ)) := by
      congr 1; field_simp [ht.ne']; ring
    have h54 : Real.sqrt (54 / Real.pi) = 3 * Real.sqrt 6 / Real.sqrt Real.pi := by
      rw [Real.sqrt_div (by norm_num), show (54 : ℝ) = 3 ^ 2 * 6 by norm_num,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    rw [hpow, hexp, h54]; field_simp [ht.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']; ring
  rw [← Set.Ioc_union_Ioi_eq_Ioi hm.le,
    setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint_abs.mono_set Set.Ioc_subset_Ioi_self) (hint_abs.mono_set (Set.Ioi_subset_Ioi hm.le)),
    setIntegral_congr_fun measurableSet_Ioc hpos, h1',
    setIntegral_congr_fun measurableSet_Ioi hneg, integral_neg, h2', neg_neg, ← two_mul, hval]

/-! ### 2. Open-Set `L^∞` Lower Bound, Subordinator Exponential Integrals, and `tExp` -/

/-- If `|g x| ≥ M > B` on a nonempty open subset `U ⊆ posOrthant d`, then
`ENNReal.ofReal B < eLpNorm g ⊤ (laguerreMeasureMulti α)`. -/
theorem eLpNorm_top_gt_of_open_nonempty_posOrthant {d : ℕ} {α : Fin d → ℝ}
    (hα : ∀ i, -1 < α i) {g : (Fin d → ℝ) → ℝ}
    (hg : AEStronglyMeasurable g (laguerreMeasureMulti α))
    {U : Set (Fin d → ℝ)} (hU_sub : U ⊆ posOrthant d) (hU_open : IsOpen U)
    (hU_ne : U.Nonempty) {B M : ℝ} (hB0 : 0 ≤ B) (hBM : B < M) (hM : ∀ x ∈ U, M ≤ |g x|) :
    ENNReal.ofReal B < eLpNorm g ⊤ (laguerreMeasureMulti α) := by
  by_contra hle; push Not at hle
  have hess : eLpNormEssSup g (laguerreMeasureMulti α) ≤ ENNReal.ofReal B := by
    rwa [← eLpNorm_exponent_top hg]
  have hae : ∀ᵐ x ∂laguerreMeasureMulti α, |g x| ≤ B := by
    filter_upwards [ae_le_eLpNormEssSup (f := g) (μ := laguerreMeasureMulti α)] with x hx
    have hx' : ‖g x‖ₑ ≤ ENNReal.ofReal B := hx.trans hess
    rw [Real.eNorm_eq_ofReal_abs] at hx'
    exact (ENNReal.ofReal_le_ofReal_iff hB0).mp hx'
  have hnull_vol := (volume_posOrthant_absolutelyContinuous hα)
    (measure_mono_null (fun x hx ↦ not_le.mpr (lt_of_lt_of_le hBM (hM x hx))) (ae_iff.mp hae))
  rw [Measure.restrict_apply hU_open.measurableSet, Set.inter_eq_left.mpr hU_sub] at hnull_vol
  exact (hU_open.measure_pos volume hU_ne).ne' hnull_vol

/-- Monotonicity extraction `a ^ (1 / n) ≤ b` from `a ≤ b ^ n`. -/
theorem rpow_one_div_le_of_le_pow {a b : ℝ} {n : ℕ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hn : 0 < n) (hle : a ≤ b ^ n) : a ^ ((n : ℝ)⁻¹) ≤ b := by
  calc a ^ ((n : ℝ)⁻¹) ≤ (b ^ n) ^ ((n : ℝ)⁻¹) := Real.rpow_le_rpow ha hle (by positivity)
    _ = b := by
        rw [← Real.rpow_natCast b n, ← Real.rpow_mul hb, mul_inv_cancel₀ (by positivity),
          Real.rpow_one]

/-- Integrability of `subordinatorDensity t` on `(0, ∞)` for `0 < t`. -/
theorem integrableOn_subordinatorDensity {t : ℝ} (ht : 0 < t) :
    IntegrableOn (subordinatorDensity t) (Set.Ioi 0) := by
  have _ := isProbabilityMeasure_subordinatorMeasure ht
  simpa [smul_eq_mul, mul_one] using
    (integrable_subordinatorMeasure_iff t (f := fun _ ↦ (1 : ℝ))).mp (integrable_const 1)

/-- Integrability of `s ↦ subordinatorDensity t s * exp (-a * s)` on `(0, ∞)`. -/
theorem integrableOn_subordinatorDensity_mul_exp {t a : ℝ} (ht : 0 < t) (ha : 0 ≤ a) :
    IntegrableOn (fun s ↦ subordinatorDensity t s * Real.exp (-a * s)) (Set.Ioi 0) := by
  refine (integrableOn_subordinatorDensity ht).mono' ((measurable_subordinatorDensity t).mul
    (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))).aestronglyMeasurable
    ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
  rw [Real.norm_of_nonneg (mul_nonneg (subordinatorDensity_nonneg t s) (Real.exp_pos _).le)]
  exact mul_le_of_le_one_right (subordinatorDensity_nonneg t s)
    (Real.exp_le_one_iff.mpr (by nlinarith))

/-- Triangle inequality for dominated set integrals on `(0, ∞)`. -/
theorem abs_setIntegral_Ioi_le {f g : ℝ → ℝ} (hf : IntegrableOn f (Set.Ioi 0))
    (hg : IntegrableOn g (Set.Ioi 0)) (hfg : ∀ s > 0, |f s| ≤ g s) :
    |∫ s in Set.Ioi (0 : ℝ), f s| ≤ ∫ s in Set.Ioi (0 : ℝ), g s := by
  have h1 : |∫ s in Set.Ioi (0 : ℝ), f s| ≤ ∫ s in Set.Ioi (0 : ℝ), |f s| := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm f
  exact h1.trans (setIntegral_mono_on hf.abs hg measurableSet_Ioi hfg)

/-- Rearrangement `y * t^{k - β} ≤ A → y ≤ A * t^{-k + β}` for `t > 0`. -/
theorem abs_le_const_rpow_of_mul_le {t β A y : ℝ} {k : ℕ} (ht : 0 < t)
    (h : y * t ^ ((k : ℝ) - β) ≤ A) : y ≤ A * t ^ (-(k : ℝ) + β) := by
  have h1 := mul_le_mul_of_nonneg_right h (Real.rpow_pos_of_pos ht (-(k : ℝ) + β)).le
  rwa [mul_assoc, ← Real.rpow_add ht,
    show (k : ℝ) - β + (-(k : ℝ) + β) = 0 by ring, Real.rpow_zero, mul_one] at h1

/-- Geometric-series evaluation of `∫_0^∞ g(t, s) (1 + a (1 - exp (-s)))⁻¹ ds`. -/
theorem integral_subordinatorDensity_inv_one_add_eq {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    ∫ s in Set.Ioi (0 : ℝ), subordinatorDensity t s * (1 + a * (1 - Real.exp (-s)))⁻¹ =
      ∑' m : ℕ, (1 + a)⁻¹ * (a / (1 + a)) ^ m * Real.exp (-t * Real.sqrt m) := by
  have h1a : 0 < 1 + a := by positivity
  have hq0 : 0 ≤ a / (1 + a) := by positivity
  have hq1 : a / (1 + a) < 1 := (div_lt_one h1a).mpr (by linarith)
  let F : ℕ → ℝ → ℝ := fun m s ↦
    ((1 + a)⁻¹ * (a / (1 + a)) ^ m) * (subordinatorDensity t s * Real.exp (-(m : ℝ) * s))
  have hsum : ∀ s ∈ Set.Ioi (0 : ℝ),
      subordinatorDensity t s * (1 + a * (1 - Real.exp (-s)))⁻¹ = ∑' m : ℕ, F m s := by
    intro s (hs : 0 < s)
    have hqr : a / (1 + a) * Real.exp (-s) < 1 := by
      have := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs); nlinarith
    have hgeom := (hasSum_geometric_of_lt_one (by positivity) hqr).mul_left
      (subordinatorDensity t s * (1 + a)⁻¹)
    rw [show subordinatorDensity t s * (1 + a)⁻¹ * (1 - a / (1 + a) * Real.exp (-s))⁻¹ =
        subordinatorDensity t s * (1 + a * (1 - Real.exp (-s)))⁻¹ by
      rw [mul_assoc]; congr 1; rw [← mul_inv]; congr 1; field_simp [h1a.ne']; ring] at hgeom
    rw [← hgeom.tsum_eq]
    refine tsum_congr fun m ↦ ?_
    have hexp_m : Real.exp (-s) ^ m = Real.exp (-(m : ℝ) * s) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    dsimp [F]; rw [mul_pow, hexp_m]; ring
  have hF_eval (m : ℕ) :
      ∫ s in Set.Ioi (0 : ℝ), F m s =
        (1 + a)⁻¹ * (a / (1 + a)) ^ m * Real.exp (-t * Real.sqrt m) := by
    dsimp [F]; rw [integral_const_mul, integral_subordinatorDensity_mul_exp ht (Nat.cast_nonneg m)]
  have hF_norm_sum : Summable fun m : ℕ ↦ ∫ s in Set.Ioi (0 : ℝ), ‖F m s‖ := by
    have heq : (fun m : ℕ ↦ ∫ s in Set.Ioi (0 : ℝ), ‖F m s‖) =
        fun m : ℕ ↦ (1 + a)⁻¹ * (a / (1 + a)) ^ m * Real.exp (-t * Real.sqrt m) := by
      ext m; rw [← hF_eval m]
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity)
        (mul_nonneg (subordinatorDensity_nonneg t s) (Real.exp_pos _).le))]
    rw [heq]
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
      ((summable_geometric_of_lt_one hq0 hq1).mul_left (1 + a)⁻¹)
    exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) (Real.sqrt_nonneg _)))
  rw [setIntegral_congr_fun measurableSet_Ioi hsum, ← integral_tsum_of_summable_integral_norm
    (fun m ↦ (integrableOn_subordinatorDensity_mul_exp ht (Nat.cast_nonneg m)).const_mul _)
    hF_norm_sum]
  exact tsum_congr hF_eval

/-- Unfolding `poissonLaguerreSemigroup α t f x` for `t > 0` without leaving an `if`. -/
theorem poissonLaguerreSemigroup_of_pos' {d : ℕ} (α : Fin d → ℝ) {t : ℝ} (ht : 0 < t)
    (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    poissonLaguerreSemigroup α t f x =
      ∫ s in Set.Ioi (0 : ℝ), subordinatorDensity t s * laguerreHeatSemigroup α s f x := by
  rw [poissonLaguerreSemigroup_def, ite_eq_right_iff.mpr fun h ↦ False.elim (ht.not_ge h)]

/-- Explicit 1D heat-semigroup kernel profile
`s ↦ (1 + a (1 - exp (-s)))⁻¹ * exp (-a * exp (-s) * x₀ / (1 + a (1 - exp (-s))))`. -/
def tExp (a x₀ s : ℝ) : ℝ :=
  (1 + a * (1 - Real.exp (-s)))⁻¹ *
    Real.exp (-a * Real.exp (-s) * x₀ / (1 + a * (1 - Real.exp (-s))))

/-- Definitional unfolding of `tExp`. -/
theorem tExp_def (a x₀ s : ℝ) :
    tExp a x₀ s =
      (1 + a * (1 - Real.exp (-s)))⁻¹ *
        Real.exp (-a * Real.exp (-s) * x₀ / (1 + a * (1 - Real.exp (-s)))) := by
  rfl

/-- Lower bound `1 ≤ 1 + a (1 - exp (-s))` for `a ≥ 0`, `s ≥ 0`. -/
theorem tExp_denom_ge_one {a s : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) :
    1 ≤ 1 + a * (1 - Real.exp (-s)) := by
  have := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs); nlinarith

/-- Strict positivity `0 < tExp a x₀ s` for `a ≥ 0`, `s ≥ 0`. -/
theorem tExp_pos {a x₀ s : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) : 0 < tExp a x₀ s := by
  have hw := lt_of_lt_of_le zero_lt_one (tExp_denom_ge_one ha hs); dsimp [tExp]; positivity

/-- Upper bound `tExp a x₀ s ≤ (1 + a (1 - exp (-s)))⁻¹` for `a ≥ 0`, `x₀ ≥ 0`, `s ≥ 0`. -/
theorem tExp_le_inv {a x₀ s : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x₀) (hs : 0 ≤ s) :
    tExp a x₀ s ≤ (1 + a * (1 - Real.exp (-s)))⁻¹ := by
  have hw := lt_of_lt_of_le zero_lt_one (tExp_denom_ge_one ha hs); dsimp [tExp]
  refine mul_le_of_le_one_right (by positivity) ?_
  exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha)
      (Real.exp_pos _).le) hx) hw.le)

/-- Uniform upper bound `tExp a x₀ s ≤ 1` for `a ≥ 0`, `x₀ ≥ 0`, `s ≥ 0`. -/
theorem tExp_le_one {a x₀ s : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x₀) (hs : 0 ≤ s) :
    tExp a x₀ s ≤ 1 :=
  (tExp_le_inv ha hx hs).trans (inv_le_one_of_one_le₀ (tExp_denom_ge_one ha hs))

/-- Explicit `s`-derivative of `tExp a x₀` for `a ≥ 0`, `s ≥ 0`. -/
theorem hasDerivAt_tExp {a x₀ s : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) :
    HasDerivAt (tExp a x₀)
      (((1 + a) * (a * Real.exp (-s) * x₀ / (1 + a * (1 - Real.exp (-s)))) - a * Real.exp (-s)) *
          Real.exp (-a * Real.exp (-s) * x₀ / (1 + a * (1 - Real.exp (-s)))) /
        (1 + a * (1 - Real.exp (-s))) ^ 2) s := by
  have hw_ne : 1 + a * (1 - Real.exp (-s)) ≠ 0 :=
    (lt_of_lt_of_le zero_lt_one (tExp_denom_ge_one ha hs)).ne'
  have hr_d : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-s)) s :=
    (hasDerivAt_neg s).exp.congr_deriv (by ring)
  have hw_d : HasDerivAt (fun u : ℝ ↦ 1 + a * (1 - Real.exp (-u))) (a * Real.exp (-s)) s :=
    (((hr_d.const_sub 1).const_mul a).const_add 1).congr_deriv (by ring)
  have hw_inv : HasDerivAt (fun u : ℝ ↦ (1 + a * (1 - Real.exp (-u)))⁻¹)
      (-(a * Real.exp (-s)) / (1 + a * (1 - Real.exp (-s))) ^ 2) s :=
    hw_d.inv hw_ne
  have hnum_d : HasDerivAt (fun u : ℝ ↦ -a * Real.exp (-u) * x₀) (a * Real.exp (-s) * x₀) s :=
    ((hr_d.const_mul (-a)).mul_const x₀).congr_deriv (by ring)
  have harg_d : HasDerivAt
      (fun u : ℝ ↦ -a * Real.exp (-u) * x₀ / (1 + a * (1 - Real.exp (-u))))
      ((1 + a) * (a * Real.exp (-s) * x₀ / (1 + a * (1 - Real.exp (-s)))) /
        (1 + a * (1 - Real.exp (-s)))) s := by
    refine (hnum_d.div hw_d hw_ne).congr_deriv ?_
    field_simp [hw_ne]; ring
  refine (hw_inv.mul harg_d.exp).congr_deriv ?_
  field_simp [hw_ne]; ring

/-- Integrability of `s ↦ subordinatorDensity t s * tExp a x₀ s` on `(0, ∞)`. -/
theorem integrableOn_subordinatorDensity_mul_tExp {t a x₀ : ℝ} (ht : 0 < t)
    (ha : 0 ≤ a) (hx : 0 ≤ x₀) :
    IntegrableOn (fun s ↦ subordinatorDensity t s * tExp a x₀ s) (Set.Ioi 0) := by
  refine (integrableOn_subordinatorDensity ht).mono'
    ((measurable_subordinatorDensity t).aestronglyMeasurable.mul (ContinuousOn.aestronglyMeasurable
      (fun s hs ↦ (hasDerivAt_tExp ha (le_of_lt hs)).continuousAt.continuousWithinAt)
      measurableSet_Ioi)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
  rw [Real.norm_of_nonneg (mul_nonneg (subordinatorDensity_nonneg t s) (tExp_pos ha hs.le).le)]
  exact mul_le_of_le_one_right (subordinatorDensity_nonneg t s) (tExp_le_one ha hx hs.le)

/-- Integrability of `s ↦ ∂_t^k g(t, s) * (tExp a x₀ s - C)` on `(0, ∞)`. -/
theorem integrableOn_iteratedDeriv_subordinatorDensity_mul_tExp_sub {k : ℕ} {t a x₀ C : ℝ}
    (hker : IntegrableOn (fun s ↦ iteratedDeriv k (fun u ↦ subordinatorDensity u s) t) (Set.Ioi 0))
    (ha : 0 ≤ a) (hx : 0 ≤ x₀) :
    IntegrableOn (fun s ↦ iteratedDeriv k (fun u ↦ subordinatorDensity u s) t *
      (tExp a x₀ s - C)) (Set.Ioi 0) := by
  refine (hker.abs.const_mul (1 + |C|)).mono'
    (hker.aestronglyMeasurable.mul ((ContinuousOn.aestronglyMeasurable
      (fun s hs ↦ (hasDerivAt_tExp ha (le_of_lt hs)).continuousAt.continuousWithinAt)
      measurableSet_Ioi).sub (continuousOn_const.aestronglyMeasurable measurableSet_Ioi))) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
  have hbd : |tExp a x₀ s - C| ≤ 1 + |C| := by
    have hpos := (tExp_pos (x₀ := x₀) ha hs.le).le
    have hle := tExp_le_one ha hx hs.le
    calc |tExp a x₀ s - C| ≤ |tExp a x₀ s| + |C| := abs_sub _ _
      _ ≤ 1 + |C| := by rw [abs_of_nonneg hpos]; linarith
  rw [Real.norm_eq_abs, abs_mul, mul_comm (1 + |C|)]
  exact mul_le_mul_of_nonneg_left hbd (abs_nonneg _)

/-- Elementary bound `z * exp (-z) ≤ e⁻¹` for all `z : ℝ`. -/
theorem mul_exp_neg_le_inv_exp_one {z : ℝ} : z * Real.exp (-z) ≤ (Real.exp 1)⁻¹ := by
  have h1 : z ≤ Real.exp (z - 1) := by linarith [Real.add_one_le_exp (z - 1)]
  rw [Real.exp_sub] at h1
  calc z * Real.exp (-z) ≤ (Real.exp z / Real.exp 1) * Real.exp (-z) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-z)).le
    _ = (Real.exp 1)⁻¹ * (Real.exp z * Real.exp (-z)) := by ring
    _ = (Real.exp 1)⁻¹ := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- Specialization `T_s^0 (y ↦ exp (-y 0)) x = tExp 1 (x 0) s`. -/
theorem laguerreHeatSemigroup_exp_neg_one_eq {s : ℝ} (hs : 0 < s)
    {x : Fin 1 → ℝ} (hx : x ∈ posOrthant 1) :
    laguerreHeatSemigroup (fun _ : Fin 1 ↦ 0) s (fun y ↦ Real.exp (-y 0)) x =
      tExp 1 (x 0) s := by
  have heq : (fun y : Fin 1 → ℝ ↦ Real.exp (-y 0)) = fun y ↦ Real.exp (-1 * y 0) := by
    ext y; simp only [neg_mul, one_mul]
  rw [heq, laguerreHeatSemigroup_exp_neg_mul zero_lt_one hs hx]; simp [tExp]

/-! ### 3. Lipschitz Derivative Bound for `y ↦ exp (-y 0)` at `β = 1 / 400` -/

private lemma abs_deriv_tExp_one_le {x₀ s : ℝ} (hx : 0 ≤ x₀) (hs : 0 ≤ s) :
    |deriv (tExp 1 x₀) s| ≤ 1 := by
  rw [(hasDerivAt_tExp zero_le_one hs).deriv]
  set r : ℝ := Real.exp (-s); set w : ℝ := 1 + 1 * (1 - r); set z : ℝ := 1 * r * x₀ / w
  have hr0 : 0 < r := Real.exp_pos (-s)
  have hr1 : r ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs)
  have hw1 : 1 ≤ w := tExp_denom_ge_one zero_le_one hs
  have hz0 : 0 ≤ z := by positivity
  have h2 : (Real.exp 1)⁻¹ ≤ 1 / 2 := by
    rw [inv_eq_one_div, one_div_le (Real.exp_pos 1) (by norm_num)]; linarith [Real.exp_one_gt_two]
  have hz_exp : 2 * (z * Real.exp (-z)) ≤ 1 := by linarith [mul_exp_neg_le_inv_exp_one (z := z)]
  have hexpz0 : 0 < Real.exp (-z) := Real.exp_pos (-z)
  have hexpz1 : Real.exp (-z) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hz0)
  have hr_exp : r * Real.exp (-z) ≤ 1 := by nlinarith
  have hze0 : 0 ≤ z * Real.exp (-z) := mul_nonneg hz0 hexpz0.le
  have hre0 : 0 ≤ r * Real.exp (-z) := mul_nonneg hr0.le hexpz0.le
  have hnum : |((1 + 1) * z - 1 * r) * Real.exp (-z)| ≤ 1 := by
    rw [show ((1 + 1) * z - 1 * r) * Real.exp (-z) =
        2 * (z * Real.exp (-z)) - r * Real.exp (-z) by ring, abs_le]
    constructor <;> linarith
  rw [show -1 * r * x₀ / w = -z by dsimp [z]; ring, abs_div,
    abs_of_pos (sq_pos_of_pos (by linarith : 0 < w))]
  exact div_le_one_of_le₀ (hnum.trans (by nlinarith)) (sq_nonneg w)

private lemma abs_one_sub_two_mul_exp_neg_le {u : ℝ} (hu : 0 ≤ u) :
    |1 - 2 * u| * Real.exp (-u) ≤ 1 := by
  have hexp0 : 0 < Real.exp (-u) := Real.exp_pos (-u)
  have hexp1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)
  rcases le_or_gt u (1 / 2) with hu1 | hu1
  · rw [abs_of_nonneg (by linarith)]; nlinarith
  · rw [abs_of_neg (by linarith)]
    have h2 : (Real.exp 1)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div, one_div_le (Real.exp_pos 1) (by norm_num)]; linarith [Real.exp_one_gt_two]
    have hze := mul_exp_neg_le_inv_exp_one (z := u); nlinarith

private lemma abs_deriv_subordinatorDensity_le_rpow {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    |deriv (fun u ↦ subordinatorDensity u s) t| ≤
      (2 * Real.sqrt Real.pi)⁻¹ * s ^ (-(3 / 2 : ℝ)) := by
  rw [deriv_subordinatorDensity_left ht hs, abs_mul, abs_mul, abs_mul,
    abs_of_pos (by positivity : 0 < (2 * Real.sqrt Real.pi)⁻¹),
    abs_of_pos (Real.rpow_pos_of_pos hs _), abs_of_pos (Real.exp_pos _),
    show -t ^ 2 / (4 * s) = -(t ^ 2 / (4 * s)) by ring,
    show t ^ 2 / (2 * s) = 2 * (t ^ 2 / (4 * s)) by ring,
    show (2 * Real.sqrt Real.pi)⁻¹ * s ^ (-(3 / 2 : ℝ)) * |1 - 2 * (t ^ 2 / (4 * s))| *
        Real.exp (-(t ^ 2 / (4 * s))) =
      (2 * Real.sqrt Real.pi)⁻¹ * s ^ (-(3 / 2 : ℝ)) *
        (|1 - 2 * (t ^ 2 / (4 * s))| * Real.exp (-(t ^ 2 / (4 * s)))) by ring]
  exact mul_le_of_le_one_right (by positivity)
    (abs_one_sub_two_mul_exp_neg_le (u := t ^ 2 / (4 * s)) (by positivity))

private lemma two_rpow_one_div_200_le : (2 : ℝ) ^ (1 / 200 : ℝ) ≤ 201 / 200 := by
  have hpow : (2 : ℝ) ≤ (201 / 200 : ℝ) ^ 200 := by
    have h := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1 / 200) 200; norm_num at h ⊢
  simpa using rpow_one_div_le_of_le_pow (by norm_num) (by norm_num) (by norm_num : 0 < 200) hpow

/-- Explicit Lipschitz derivative bound `487 / 1000` for `y ↦ exp (-y 0)` at `β = 1 / 400`. -/
theorem hasLaguerreDerivBound_exp_neg_one :
    HasLaguerreDerivBound (fun _ : Fin 1 ↦ 0) (1 / 400) 1
      (fun y : Fin 1 → ℝ ↦ Real.exp (-y 0)) (487 / 1000) := by
  refine (hasLaguerreDerivBound_def _ _ _ _ _).mpr ⟨by norm_num, fun {t} ht {x} hx ↦ ?_⟩
  have hα : ∀ i : Fin 1, -1 < (fun _ : Fin 1 ↦ (0 : ℝ)) i := fun _ ↦ by norm_num
  have hf_mem := memLp_top_exp_neg_mul zero_le_one
  have hf_eq : (fun y : Fin 1 → ℝ ↦ Real.exp (-y 0)) = fun y ↦ Real.exp (-1 * y 0) := by
    ext y; simp only [neg_mul, one_mul]
  have hx0 : 0 < x 0 := mem_posOrthant_iff.mp hx 0
  rw [hf_eq, iteratedDeriv_poissonLaguerreSemigroup_eq_integral hα 1 ht (hf_eq ▸ hf_mem) hx]
  have hint_g := integrableOn_deriv_subordinatorDensity_Ioi ht
  have hint_g1 : IntegrableOn (fun s ↦ iteratedDeriv 1 (fun u ↦ subordinatorDensity u s) t)
      (Set.Ioi 0) := by simpa only [iteratedDeriv_one] using hint_g
  have hint_tExp := integrableOn_iteratedDeriv_subordinatorDensity_mul_tExp_sub
    (a := 1) (C := 0) hint_g1 zero_le_one hx0.le
  have heq_sub (C : ℝ) :
      ∫ s in Set.Ioi (0 : ℝ), iteratedDeriv 1 (fun u ↦ subordinatorDensity u s) t *
          laguerreHeatSemigroup (fun _ : Fin 1 ↦ 0) s (fun y ↦ Real.exp (-1 * y 0)) x =
        ∫ s in Set.Ioi (0 : ℝ),
          deriv (fun u ↦ subordinatorDensity u s) t * (tExp 1 (x 0) s - C) := by
    have h0 : ∫ s in Set.Ioi (0 : ℝ), deriv (fun u ↦ subordinatorDensity u s) t * C = 0 := by
      rw [integral_mul_const, integral_deriv_subordinatorDensity_eq_zero ht, zero_mul]
    rw [show (∫ s in Set.Ioi (0 : ℝ), iteratedDeriv 1 (fun u ↦ subordinatorDensity u s) t *
          laguerreHeatSemigroup (fun _ : Fin 1 ↦ 0) s (fun y ↦ Real.exp (-1 * y 0)) x) =
        (∫ s in Set.Ioi (0 : ℝ), iteratedDeriv 1 (fun u ↦ subordinatorDensity u s) t *
          laguerreHeatSemigroup (fun _ : Fin 1 ↦ 0) s (fun y ↦ Real.exp (-1 * y 0)) x) -
          ∫ s in Set.Ioi (0 : ℝ), deriv (fun u ↦ subordinatorDensity u s) t * C by
        rw [h0, sub_zero],
      ← integral_sub]
    · refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
      rw [iteratedDeriv_one, laguerreHeatSemigroup_exp_neg_mul zero_lt_one hs hx]
      dsimp [tExp]; ring
    · refine hint_tExp.congr_fun (fun s (hs : 0 < s) ↦ ?_) measurableSet_Ioi
      dsimp only; rw [laguerreHeatSemigroup_exp_neg_mul zero_lt_one hs hx, sub_zero]; rfl
    · exact hint_g.mul_const C
  rcases le_or_gt (1 / 4 : ℝ) t with ht_ge | ht_lt
  · rw [heq_sub (1 / 2)]
    have hint_sub : IntegrableOn (fun s ↦
        deriv (fun u ↦ subordinatorDensity u s) t * (tExp 1 (x 0) s - 1 / 2)) (Set.Ioi 0) := by
      simpa only [iteratedDeriv_one] using
        integrableOn_iteratedDeriv_subordinatorDensity_mul_tExp_sub (a := 1) (C := 1 / 2) hint_g1
          zero_le_one hx0.le
    have hbd_int := abs_setIntegral_Ioi_le hint_sub (hint_g.abs.mul_const (1 / 2)) fun s hs ↦ by
      rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have := tExp_pos (x₀ := x 0) zero_le_one hs.le
      have := tExp_le_one zero_le_one hx0.le hs.le
      rw [abs_le]; constructor <;> linarith
    rw [integral_mul_const, integral_abs_deriv_subordinatorDensity_eq ht] at hbd_int
    have hle_t : t ^ (-(1 / 400 : ℝ)) ≤ (201 / 200 : ℝ) := by
      have h4 : (1 / 4 : ℝ) ^ (-(1 / 400 : ℝ)) = (2 : ℝ) ^ (1 / 200 : ℝ) := by
        rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv,
          show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        congr 1; norm_num
      calc t ^ (-(1 / 400 : ℝ)) ≤ (1 / 4 : ℝ) ^ (-(1 / 400 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by norm_num) ht_ge (by norm_num)
        _ = (2 : ℝ) ^ (1 / 200 : ℝ) := h4
        _ ≤ 201 / 200 := two_rpow_one_div_200_le
    have hconst : Real.sqrt (2 / (Real.pi * Real.exp 1)) * (201 / 200) ≤ 487 / 1000 := by
      have hpe : (3.14 : ℝ) * 2.7182818283 ≤ Real.pi * Real.exp 1 := by
        gcongr
        · exact Real.pi_gt_d2.le
        · exact Real.exp_one_gt_d9.le
      have hsq : 2 / (Real.pi * Real.exp 1) ≤ (487 / 1000 * (200 / 201)) ^ 2 := by
        rw [div_le_iff₀ (mul_pos Real.pi_pos (Real.exp_pos 1))]; nlinarith
      exact Real.sqrt_le_iff.mpr ⟨by norm_num, hsq⟩ |> fun h ↦ by nlinarith
    refine abs_le_const_rpow_of_mul_le (k := 1) ht ?_; rw [Nat.cast_one]
    calc |∫ s in Set.Ioi (0 : ℝ), deriv (fun u ↦ subordinatorDensity u s) t *
            (tExp 1 (x 0) s - 1 / 2)| * t ^ ((1 : ℝ) - 1 / 400)
        ≤ (2 * Real.sqrt (2 / (Real.pi * Real.exp 1)) / t * (1 / 2)) *
            t ^ ((1 : ℝ) - 1 / 400) := mul_le_mul_of_nonneg_right hbd_int (by positivity)
      _ = Real.sqrt (2 / (Real.pi * Real.exp 1)) * (t⁻¹ * t ^ ((1 : ℝ) - 1 / 400)) := by ring
      _ = Real.sqrt (2 / (Real.pi * Real.exp 1)) * t ^ (-(1 / 400 : ℝ)) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add ht]; congr 2; norm_num
      _ ≤ Real.sqrt (2 / (Real.pi * Real.exp 1)) * (201 / 200) :=
          mul_le_mul_of_nonneg_left hle_t (Real.sqrt_nonneg _)
      _ ≤ 487 / 1000 := hconst
  · rw [heq_sub (tExp 1 (x 0) 0)]
    have hint_sub : IntegrableOn (fun s ↦
        deriv (fun u ↦ subordinatorDensity u s) t * (tExp 1 (x 0) s - tExp 1 (x 0) 0))
        (Set.Ioi 0) := by
      simpa only [iteratedDeriv_one] using
        integrableOn_iteratedDeriv_subordinatorDensity_mul_tExp_sub (a := 1) (C := tExp 1 (x 0) 0)
          hint_g1 zero_le_one hx0.le
    have hint_abs : IntegrableOn (fun s ↦
        |deriv (fun u ↦ subordinatorDensity u s) t * (tExp 1 (x 0) s - tExp 1 (x 0) 0)|)
        (Set.Ioi 0) := hint_sub.abs
    have hsplit : ∫ s in Set.Ioi (0 : ℝ),
          |deriv (fun u ↦ subordinatorDensity u s) t * (tExp 1 (x 0) s - tExp 1 (x 0) 0)| =
        (∫ s in Set.Ioc (0 : ℝ) 1,
          |deriv (fun u ↦ subordinatorDensity u s) t * (tExp 1 (x 0) s - tExp 1 (x 0) 0)|) +
        (∫ s in Set.Ioi (1 : ℝ),
          |deriv (fun u ↦ subordinatorDensity u s) t * (tExp 1 (x 0) s - tExp 1 (x 0) 0)|) := by
      rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one, setIntegral_union Set.Ioc_disjoint_Ioi_same
        measurableSet_Ioi (hint_abs.mono_set Set.Ioc_subset_Ioi_self)
        (hint_abs.mono_set (Set.Ioi_subset_Ioi zero_le_one))]
    have hnorm_le := (abs_setIntegral_Ioi_le hint_sub hint_abs fun _ _ ↦ le_rfl).trans_eq hsplit
    have hIoc : ∫ s in Set.Ioc (0 : ℝ) 1,
          |deriv (fun u ↦ subordinatorDensity u s) t * (tExp 1 (x 0) s - tExp 1 (x 0) 0)| ≤
        (Real.sqrt Real.pi)⁻¹ := by
      have hint_dom : IntegrableOn (fun s : ℝ ↦ (2 * Real.sqrt Real.pi)⁻¹ * s ^ (-(1 / 2 : ℝ)))
          (Set.Ioc 0 1) := by
        rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
        exact (intervalIntegral.intervalIntegrable_rpow'
          (by norm_num : -(1 : ℝ) < -(1 / 2))).const_mul _
      refine (setIntegral_mono_on (hint_abs.mono_set Set.Ioc_subset_Ioi_self) hint_dom
        measurableSet_Ioc fun s ⟨hs0, _⟩ ↦ ?_).trans_eq ?_
      · have hmvt : |tExp 1 (x 0) s - tExp 1 (x 0) 0| ≤ s := by
          simpa [Real.norm_eq_abs, sub_zero, one_mul] using
            norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := s) (f := tExp 1 (x 0))
              (f' := deriv (tExp 1 (x 0))) (C := 1)
              (fun r hr ↦ (hasDerivAt_tExp (x₀ := x 0)
                zero_le_one hr.1).differentiableAt.hasDerivAt.hasDerivWithinAt)
              (fun r hr ↦ by rw [Real.norm_eq_abs]; exact abs_deriv_tExp_one_le hx0.le hr.1)
              s (right_mem_Icc.mpr hs0.le)
        have hs_eq : s ^ (-(3 / 2 : ℝ)) * s = s ^ (-(1 / 2 : ℝ)) := by
          nth_rw 2 [← Real.rpow_one s]; rw [← Real.rpow_add hs0]; congr 1; norm_num
        rw [abs_mul]
        calc |deriv (fun u ↦ subordinatorDensity u s) t| * |tExp 1 (x 0) s - tExp 1 (x 0) 0|
            ≤ |deriv (fun u ↦ subordinatorDensity u s) t| * s :=
              mul_le_mul_of_nonneg_left hmvt (abs_nonneg _)
          _ ≤ ((2 * Real.sqrt Real.pi)⁻¹ * s ^ (-(3 / 2 : ℝ))) * s :=
              mul_le_mul_of_nonneg_right (abs_deriv_subordinatorDensity_le_rpow ht hs0) hs0.le
          _ = (2 * Real.sqrt Real.pi)⁻¹ * s ^ (-(1 / 2 : ℝ)) := by rw [mul_assoc, hs_eq]
      · rw [integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one,
          integral_rpow (Or.inl (by norm_num : -(1 : ℝ) < -(1 / 2)))]; norm_num; ring
    have hIoi : ∫ s in Set.Ioi (1 : ℝ),
          |deriv (fun u ↦ subordinatorDensity u s) t * (tExp 1 (x 0) s - tExp 1 (x 0) 0)| ≤
        (Real.sqrt Real.pi)⁻¹ := by
      have hint_dom : IntegrableOn (fun s : ℝ ↦ (2 * Real.sqrt Real.pi)⁻¹ * s ^ (-(3 / 2 : ℝ)))
          (Set.Ioi 1) :=
        (integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) zero_lt_one).const_mul _
      refine (setIntegral_mono_on (hint_abs.mono_set (Set.Ioi_subset_Ioi zero_le_one)) hint_dom
        measurableSet_Ioi fun s (hs : 1 < s) ↦ ?_).trans_eq ?_
      · have hdiff1 : |tExp 1 (x 0) s - tExp 1 (x 0) 0| ≤ 1 := by
          have := tExp_pos (x₀ := x 0) zero_le_one (zero_lt_one.trans hs).le
          have := tExp_le_one zero_le_one hx0.le (zero_lt_one.trans hs).le
          have := tExp_pos (x₀ := x 0) zero_le_one le_rfl
          have := tExp_le_one zero_le_one hx0.le le_rfl
          rw [abs_le]; constructor <;> linarith
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_left hdiff1 (abs_nonneg _)).trans
          ((mul_one _).trans_le (abs_deriv_subordinatorDensity_le_rpow ht (zero_lt_one.trans hs)))
      · rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1)
          zero_lt_one]; norm_num; ring
    have hpow_le : t ^ ((1 : ℝ) - 1 / 400) ≤ 201 / 800 := by
      have h4 : (1 / 4 : ℝ) ^ ((1 : ℝ) - 1 / 400) = (1 / 4 : ℝ) * (2 : ℝ) ^ (1 / 200 : ℝ) := by
        rw [show (1 : ℝ) - 1 / 400 = 1 + -(1 / 400 : ℝ) by norm_num, Real.rpow_add (by norm_num),
          Real.rpow_one, one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv,
          show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        congr 2; norm_num
      calc t ^ ((1 : ℝ) - 1 / 400) ≤ (1 / 4 : ℝ) ^ ((1 : ℝ) - 1 / 400) :=
            Real.rpow_le_rpow ht.le ht_lt.le (by norm_num)
        _ = (1 / 4 : ℝ) * (2 : ℝ) ^ (1 / 200 : ℝ) := h4
        _ ≤ (1 / 4 : ℝ) * (201 / 200) :=
            mul_le_mul_of_nonneg_left two_rpow_one_div_200_le (by norm_num)
        _ = 201 / 800 := by norm_num
    have hsqrt_le : 2 * (Real.sqrt Real.pi)⁻¹ ≤ 113 / 100 := by
      have hpi := Real.pi_gt_d2
      have hsq : (200 / 113 : ℝ) ≤ Real.sqrt Real.pi := Real.le_sqrt_of_sq_le (by nlinarith)
      calc 2 * (Real.sqrt Real.pi)⁻¹ ≤ 2 * (113 / 200) := by
            gcongr; exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
        _ = 113 / 100 := by norm_num
    refine abs_le_const_rpow_of_mul_le (k := 1) ht ?_; rw [Nat.cast_one]
    calc |∫ s in Set.Ioi (0 : ℝ), deriv (fun u ↦ subordinatorDensity u s) t *
            (tExp 1 (x 0) s - tExp 1 (x 0) 0)| * t ^ ((1 : ℝ) - 1 / 400)
        ≤ (2 * (Real.sqrt Real.pi)⁻¹) * t ^ ((1 : ℝ) - 1 / 400) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ (113 / 100) * (201 / 800) := mul_le_mul hsqrt_le hpow_le (by positivity) (by norm_num)
      _ ≤ 487 / 1000 := by norm_num

end Papers.arxiv_2408_09165
