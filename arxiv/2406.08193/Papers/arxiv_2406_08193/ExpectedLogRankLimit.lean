module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milad Sefidgaran, Abdellatif Zaidi, Piotr
   Krasnowski, "Minimal Communication-Cost Statistical Learning", arXiv:2406.08193 (v1),
   https://arxiv.org/abs/2406.08193v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_08193.ExpectedLogRankRace

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Expected Log-Rank KL Upper Bound for Ordered Random Coding

This module completes the expected log-rank proof (`Theis & Yosri 2022`, Theorem 3.2; `main.tex`,
Section V Part iii, line 328) by reducing `orcIndexLaw` to the unordered exponential race,
applying conditional Jensen inequality over the remaining $M - 1$ candidates, passing to the
$M \to \infty$ dominated convergence limit, and establishing the elementary two-tangent KL bound
`expectedLogRank_orcIndexLaw_le`.

## Main declarations

* `Papers.arxiv_2406_08193.expectedLogRank_orcIndexLaw_le`

## Source correspondence

* `main.tex`, Section V Part iii (line 328).
-/

public section

noncomputable section

namespace Papers.arxiv_2406_08193

open MeasureTheory ProbabilityTheory Real Set InformationTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory Papers.arxiv_2406_08193

section ExpectedLogRankLimit

variable {W : Type*} [MeasurableSpace W]

private lemma expSurvive_tail_bound (P : Kernel W W) (Q : Measure W) [IsProbabilityMeasure Q]
    (w : W) [IsProbabilityMeasure (P w)] (hac : P w ≪ Q) :
    ∃ t₀ θ : ℝ, 0 < t₀ ∧ 0 < θ ∧ θ < 1 ∧
      (∀ t : ℝ, 0 ≤ t → t ≤ t₀ → expSurvive P Q w t ≤ Real.exp (-t / 4)) ∧
      (∀ t : ℝ, t₀ ≤ t → expSurvive P Q w t ≤ θ) := by
  have hint1 : Integrable (rnDensity P Q w) Q := by
    simpa using (integrable_mul_rnDensity_iff P Q w hac (g := fun _ ↦ (1 : ℝ))).mpr
      (integrable_const 1)
  have h1 : ∫ x, rnDensity P Q w x ∂Q = 1 := integral_rnDensity P Q w hac
  let A : ℕ → Set W := fun n ↦ {x : W | rnDensity P Q w x ≤ (n : ℝ)}
  have hA_meas : ∀ n : ℕ, MeasurableSet (A n) := fun n ↦
    measurableSet_le (measurable_rnDensity P Q w) measurable_const
  have hmono : Monotone A := fun m n hmn x hx ↦ by
    simp only [A, mem_ofPred_eq] at hx ⊢
    exact hx.trans (Nat.cast_le.mpr hmn)
  have hUnion : ⋃ n : ℕ, A n = univ := by
    ext x; simp only [mem_iUnion, A, mem_ofPred_eq, mem_univ, iff_true]
    exact exists_nat_ge _
  have htend := MeasureTheory.tendsto_setIntegral_of_monotone hA_meas hmono
    (by rw [hUnion]; exact hint1.integrableOn)
  rw [hUnion, setIntegral_univ, h1] at htend
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp htend (1 / 2) (by norm_num)
  set n := max N₀ 1
  have hge_half : 1 / 2 ≤ ∫ x in A n, rnDensity P Q w x ∂Q := by
    have hd := hN₀ n (le_max_left _ _)
    rw [Real.dist_eq, abs_lt] at hd
    linarith
  set t₀ : ℝ := ((n : ℝ))⁻¹
  have ht₀_pos : 0 < t₀ :=
    inv_pos.mpr (Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right _ _)))
  have hbound : ∀ t : ℝ, 0 ≤ t → t ≤ t₀ → expSurvive P Q w t ≤ 1 - t / 4 := by
    intro t ht0 htt0
    have hint_e : Integrable (fun c ↦ Real.exp (-(t * rnDensity P Q w c))) Q :=
      Integrable.of_mem_Icc 0 1 (Real.measurable_exp.comp
        (measurable_const.mul (measurable_rnDensity P Q w)).neg).aemeasurable
        (ae_of_all _ fun c ↦ ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
          (neg_nonpos.mpr (mul_nonneg ht0 (rnDensity_nonneg P Q w c)))⟩)
    let ub : W → ℝ := fun c ↦ if c ∈ A n then 1 - (t / 2) * rnDensity P Q w c else 1
    have hub_int : Integrable ub Q := by
      have hub_eq : ub = (fun _ ↦ (1 : ℝ)) -
          (A n).indicator (fun c ↦ (t / 2) * rnDensity P Q w c) := by
        ext c; by_cases hc : c ∈ A n <;> simp [ub, hc, Set.indicator]
      rw [hub_eq]
      exact (integrable_const 1).sub
        ((hint1.const_mul (t / 2)).indicator (hA_meas n))
    have hpt : ∀ c : W, Real.exp (-(t * rnDensity P Q w c)) ≤ ub c := fun c ↦ by
      dsimp only [ub]
      split_ifs with hc
      · set s := t * rnDensity P Q w c
        have hs0 : 0 ≤ s := mul_nonneg ht0 (rnDensity_nonneg P Q w c)
        have hs1 : s ≤ 1 := by
          calc t * rnDensity P Q w c ≤ t₀ * (n : ℝ) :=
                mul_le_mul htt0 hc (rnDensity_nonneg P Q w c) ht₀_pos.le
            _ = 1 := inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by positivity))
        have hexp : Real.exp (-s) = (Real.exp s)⁻¹ := Real.exp_neg s
        have h1s : 1 + s ≤ Real.exp s := by linarith [Real.add_one_le_exp s]
        have hprod : 1 ≤ (1 + s) * (1 - s / 2) := by nlinarith
        have hmul_exp : 1 ≤ (1 - s / 2) * Real.exp s := by
          calc (1 : ℝ) ≤ (1 + s) * (1 - s / 2) := hprod
            _ ≤ Real.exp s * (1 - s / 2) := mul_le_mul_of_nonneg_right h1s (by linarith)
            _ = (1 - s / 2) * Real.exp s := by ring
        have hinv : (Real.exp s)⁻¹ ≤ 1 - s / 2 :=
          (inv_le_iff_one_le_mul₀ (Real.exp_pos s)).mpr hmul_exp
        rw [hexp]; linarith
      · exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht0 (rnDensity_nonneg P Q w c)))
    rw [expSurvive_def, max_eq_left ht0]
    calc ∫ c, Real.exp (-(t * rnDensity P Q w c)) ∂Q
        ≤ ∫ c, ub c ∂Q := integral_mono hint_e hub_int hpt
      _ = 1 - (t / 2) * ∫ c in A n, rnDensity P Q w c ∂Q := by
          have hub_eq : ub = (fun _ ↦ (1 : ℝ)) -
              (A n).indicator (fun c ↦ (t / 2) * rnDensity P Q w c) := by
            ext c; by_cases hc : c ∈ A n <;> simp [ub, hc, Set.indicator]
          rw [hub_eq, integral_sub' (integrable_const 1)
            ((hint1.const_mul (t / 2)).indicator (hA_meas n)),
            integral_const, probReal_univ, one_smul, integral_indicator (hA_meas n),
            integral_const_mul]
      _ ≤ 1 - (t / 2) * (1 / 2) :=
          sub_le_sub_left (mul_le_mul_of_nonneg_left hge_half (by linarith)) 1
      _ = 1 - t / 4 := by ring
  set θ := expSurvive P Q w t₀
  have hθ_pos : 0 < θ := expSurvive_pos P Q w t₀
  have hθ_lt1 : θ < 1 := by
    have h14 := hbound t₀ ht₀_pos.le le_rfl
    linarith
  refine ⟨t₀, θ, ht₀_pos, hθ_pos, hθ_lt1, fun t ht0 htt0 ↦ ?_, fun t htt0 ↦
    expSurvive_antitone P Q w htt0⟩
  calc expSurvive P Q w t ≤ 1 - t / 4 := hbound t ht0 htt0
    _ ≤ Real.exp (-t / 4) := by linarith [Real.add_one_le_exp (-t / 4)]

private lemma tendsto_expSurvive_div_nat (P : Kernel W W) (Q : Measure W)
    [IsProbabilityMeasure Q] (w : W) {u : ℝ} (hu : 0 < u) :
    Filter.Tendsto (fun m : ℕ ↦ expSurvive P Q w (u / ((m : ℝ) + 1)))
      Filter.atTop (nhds 1) := by
  have h_eq : (fun m : ℕ ↦ expSurvive P Q w (u / ((m : ℝ) + 1))) =
      fun m : ℕ ↦ ∫ c : W, Real.exp (-(u / ((m : ℝ) + 1) * rnDensity P Q w c)) ∂Q := by
    ext m
    rw [expSurvive_def, max_eq_left (div_pos hu (Nat.cast_add_one_pos m)).le]
  rw [h_eq]
  have hlim : Filter.Tendsto (fun m : ℕ ↦
      ∫ c : W, Real.exp (-(u / ((m : ℝ) + 1) * rnDensity P Q w c)) ∂Q)
      Filter.atTop (nhds (∫ _ : W, (1 : ℝ) ∂Q)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (Filter.Eventually.of_forall fun m ↦ (Real.measurable_exp.comp
        (measurable_const.mul (measurable_rnDensity P Q w)).neg).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun m ↦ ae_of_all _ fun c ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
        exact neg_nonpos.mpr (mul_nonneg (div_nonneg hu.le (Nat.cast_add_one_pos m).le)
          (rnDensity_nonneg P Q w c)))
      (integrable_const 1)
      (ae_of_all _ fun c ↦ ?_)
    have harg : Filter.Tendsto (fun m : ℕ ↦ -(u / ((m : ℝ) + 1) * rnDensity P Q w c))
        Filter.atTop (nhds 0) := by
      have hdiv : Filter.Tendsto (fun m : ℕ ↦ u / ((m : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
      simpa using (hdiv.mul_const (rnDensity P Q w c)).neg
    simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp harg
  simpa [probReal_univ] using hlim

private lemma tendsto_expSurvive_pow (P : Kernel W W) (Q : Measure W) [IsProbabilityMeasure Q]
    (w : W) [IsProbabilityMeasure (P w)] (hac : P w ≪ Q) {u : ℝ} (hu : 0 < u) :
    Filter.Tendsto (fun m : ℕ ↦ (expSurvive P Q w (u / ((m : ℝ) + 1))) ^ m)
      Filter.atTop (nhds (Real.exp (-u))) := by
  have hint1 : Integrable (rnDensity P Q w) Q := by
    simpa using (integrable_mul_rnDensity_iff P Q w hac (g := fun _ ↦ (1 : ℝ))).mpr
      (integrable_const 1)
  have h1 : ∫ x, rnDensity P Q w x ∂Q = 1 := integral_rnDensity P Q w hac
  have hdiff : Filter.Tendsto (fun t : ℝ ↦ (1 - expSurvive P Q w t) / t) (nhdsWithin 0 (Ioi 0))
      (nhds 1) := by
    have heq : ∀ t : ℝ, 0 < t →
        (1 - expSurvive P Q w t) / t =
          ∫ c : W, (1 - Real.exp (-(t * rnDensity P Q w c))) / t ∂Q := fun t ht ↦ by
      have hint_e : Integrable (fun c ↦ Real.exp (-(t * rnDensity P Q w c))) Q :=
        Integrable.of_mem_Icc 0 1 (Real.measurable_exp.comp
          (measurable_const.mul (measurable_rnDensity P Q w)).neg).aemeasurable
          (ae_of_all _ fun c ↦ ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
            (neg_nonpos.mpr (mul_nonneg ht.le (rnDensity_nonneg P Q w c)))⟩)
      conv_lhs =>
        rw [expSurvive_def, max_eq_left ht.le,
          show (1 : ℝ) = ∫ _ : W, (1 : ℝ) ∂Q by simp [probReal_univ],
          ← integral_sub (integrable_const 1) hint_e, ← integral_div]
    have hlim : Filter.Tendsto (fun t : ℝ ↦
        ∫ c : W, (1 - Real.exp (-(t * rnDensity P Q w c))) / t ∂Q) (nhdsWithin 0 (Ioi 0))
        (nhds (∫ c : W, rnDensity P Q w c ∂Q)) := by
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
        (rnDensity P Q w) (Filter.Eventually.of_forall fun t ↦ ?_) ?_ hint1 ?_
      · exact ((measurable_const.sub (Real.measurable_exp.comp
          (measurable_const.mul
            (measurable_rnDensity P Q w)).neg)).div_const t).aestronglyMeasurable
      · filter_upwards [self_mem_nhdsWithin] with t ht
        refine ae_of_all _ fun c ↦ ?_
        have hpos : 0 < t := ht
        have hnn : 0 ≤ t * rnDensity P Q w c := mul_nonneg hpos.le (rnDensity_nonneg P Q w c)
        have hle1 : Real.exp (-(t * rnDensity P Q w c)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr hnn)
        have hle2 : 1 - t * rnDensity P Q w c ≤ Real.exp (-(t * rnDensity P Q w c)) := by
          linarith [Real.add_one_le_exp (-(t * rnDensity P Q w c))]
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by linarith) hpos.le),
          div_le_iff₀ hpos]
        linarith
      · refine ae_of_all _ fun c ↦ ?_
        have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (-(t * rnDensity P Q w c)))
            (-rnDensity P Q w c) 0 := by
          have := ((hasDerivAt_id (0 : ℝ)).mul_const (rnDensity P Q w c)).neg.exp
          simpa using this
        have hslope : Filter.Tendsto (slope (fun t : ℝ ↦ Real.exp (-(t * rnDensity P Q w c))) 0)
            (nhdsWithin 0 (Ioi 0)) (nhds (-rnDensity P Q w c)) :=
          (hd.tendsto_slope).mono_left (nhdsWithin_mono 0 fun _ hx ↦ (mem_Ioi.mp hx).ne')
        have hneg := hslope.neg
        rw [neg_neg] at hneg
        refine hneg.congr fun t ↦ ?_
        rw [slope_def_field, sub_zero, zero_mul, neg_zero, Real.exp_zero]
        ring
    rw [h1] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (heq t ht).symm
  have ht_seq : Filter.Tendsto (fun m : ℕ ↦ u / ((m : ℝ) + 1)) Filter.atTop
      (nhdsWithin 0 (Ioi 0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Filter.Eventually.of_forall fun m ↦
      div_pos hu (Nat.cast_add_one_pos m)⟩
    exact tendsto_const_nhds.div_atTop
      (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hdiff_seq := hdiff.comp ht_seq
  have hS_lim := tendsto_expSurvive_div_nat P Q w hu
  have hlogS : Filter.Tendsto (fun m : ℕ ↦
      (m : ℝ) * Real.log (expSurvive P Q w (u / ((m : ℝ) + 1)))) Filter.atTop (nhds (-u)) := by
    have hm_ratio : Filter.Tendsto (fun m : ℕ ↦ (m : ℝ) / ((m : ℝ) + 1)) Filter.atTop (nhds 1) := by
      have := Filter.tendsto_atTop_add_const_right Filter.atTop (1 : ℝ) tendsto_natCast_atTop_atTop
      have hdiv : Filter.Tendsto (fun m : ℕ ↦ 1 - 1 / ((m : ℝ) + 1)) Filter.atTop (nhds (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop this)
      simp only [sub_zero] at hdiv
      refine hdiv.congr fun m ↦ ?_
      have hne : (m : ℝ) + 1 ≠ 0 := (Nat.cast_add_one_pos m).ne'
      field_simp [hne]; ring
    have hprod_target : Filter.Tendsto (fun m : ℕ ↦
        -((u * ((m : ℝ) / ((m : ℝ) + 1))) *
          ((1 - expSurvive P Q w (u / ((m : ℝ) + 1))) / (u / ((m : ℝ) + 1)))))
        Filter.atTop (nhds (-u)) := by
      have := ((tendsto_const_nhds (x := u)).mul hm_ratio).mul hdiff_seq |>.neg
      simpa using this
    have hev_half : ∀ᶠ m : ℕ in Filter.atTop, 1 / 2 ≤ expSurvive P Q w (u / ((m : ℝ) + 1)) :=
      hS_lim.eventually (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
    have hdiff_zero : Filter.Tendsto (fun m : ℕ ↦
        (m : ℝ) * Real.log (expSurvive P Q w (u / ((m : ℝ) + 1))) -
          (-(u * ((m : ℝ) / ((m : ℝ) + 1)) *
            ((1 - expSurvive P Q w (u / ((m : ℝ) + 1))) / (u / ((m : ℝ) + 1))))))
        Filter.atTop (nhds 0) := by
      have hrew : ∀ m : ℕ,
          (m : ℝ) * Real.log (expSurvive P Q w (u / ((m : ℝ) + 1))) -
            (-(u * ((m : ℝ) / ((m : ℝ) + 1)) *
              ((1 - expSurvive P Q w (u / ((m : ℝ) + 1))) / (u / ((m : ℝ) + 1))))) =
            (m : ℝ) * (Real.log (expSurvive P Q w (u / ((m : ℝ) + 1))) -
              (expSurvive P Q w (u / ((m : ℝ) + 1)) - 1)) := fun m ↦ by
        have hne1 : (m : ℝ) + 1 ≠ 0 := (Nat.cast_add_one_pos m).ne'
        have hne2 : u ≠ 0 := hu.ne'
        field_simp [hne1, hne2]; ring
      simp_rw [hrew]
      refine squeeze_zero_norm' ?_ (by
        have hsq : Filter.Tendsto (fun m : ℕ ↦
            2 * ((m : ℝ) * (1 - expSurvive P Q w (u / ((m : ℝ) + 1)))) *
              (1 - expSurvive P Q w (u / ((m : ℝ) + 1)))) Filter.atTop (nhds (2 * u * 0)) := by
          have hm1S : Filter.Tendsto (fun m : ℕ ↦
              (m : ℝ) * (1 - expSurvive P Q w (u / ((m : ℝ) + 1)))) Filter.atTop (nhds u) := by
            have := ((tendsto_const_nhds (x := u)).mul hm_ratio).mul hdiff_seq
            simp only [mul_one] at this
            refine this.congr fun m ↦ ?_
            dsimp only [Function.comp_apply]
            have hne1 : (m : ℝ) + 1 ≠ 0 := (Nat.cast_add_one_pos m).ne'
            have hne2 : u ≠ 0 := hu.ne'
            field_simp [hne1, hne2]
          have h1S0 : Filter.Tendsto (fun m : ℕ ↦
              1 - expSurvive P Q w (u / ((m : ℝ) + 1))) Filter.atTop (nhds 0) := by
            simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hS_lim
          exact (tendsto_const_nhds.mul hm1S).mul h1S0
        simpa using hsq)
      filter_upwards [hev_half] with m hm_half
      set S := expSurvive P Q w (u / ((m : ℝ) + 1))
      have hS_pos : 0 < S := expSurvive_pos P Q w _
      have h1 : Real.log S ≤ S - 1 := Real.log_le_sub_one_of_pos hS_pos
      have h2 : (S - 1) / S ≤ Real.log S := by
        have := Real.log_le_sub_one_of_pos (inv_pos.mpr hS_pos)
        rw [Real.log_inv] at this
        have hdiv : S⁻¹ - 1 = (1 - S) / S := by field_simp [hS_pos.ne']
        linarith [show -((1 - S) / S) = (S - 1) / S by ring]
      have hdiff_le : -(Real.log S - (S - 1)) ≤ 2 * (1 - S) ^ 2 := by
        have h3 : -(Real.log S - (S - 1)) ≤ (1 - S) ^ 2 / S := by
          have : (S - 1) - (S - 1) / S = (1 - S) ^ 2 / S := by field_simp [hS_pos.ne']; ring
          linarith
        calc -(Real.log S - (S - 1)) ≤ (1 - S) ^ 2 / S := h3
          _ ≤ (1 - S) ^ 2 / (1 / 2) := div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) hm_half
          _ = 2 * (1 - S) ^ 2 := by ring
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg m), abs_of_nonpos (by linarith)]
      calc (m : ℝ) * -(Real.log S - (S - 1))
          ≤ (m : ℝ) * (2 * (1 - S) ^ 2) := mul_le_mul_of_nonneg_left hdiff_le (Nat.cast_nonneg m)
        _ = 2 * ((m : ℝ) * (1 - S)) * (1 - S) := by ring
    have hsum := hdiff_zero.add hprod_target
    simpa using hsum
  have hexp := (Real.continuous_exp.tendsto (-u)).comp hlogS
  refine hexp.congr fun m ↦ ?_
  dsimp only [Function.comp_apply]
  conv_rhs => rw [← Real.exp_log (expSurvive_pos P Q w _), ← Real.exp_nat_mul]

private lemma tendsto_pow_succ_mul_sq_atTop {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Filter.Tendsto (fun m : ℕ ↦ r ^ (m + 1) * ((m : ℝ) + 1) ^ 2) Filter.atTop (nhds 0) := by
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · simp
  · set b : ℝ := -Real.log r
    have hb_pos : 0 < b := neg_pos.mpr (Real.log_neg hr_pos hr1)
    have h_exp : ∀ m : ℕ, r ^ (m + 1) * ((m : ℝ) + 1) ^ 2 =
        b⁻¹ ^ 2 * ((b * ((m : ℝ) + 1)) ^ 2 * Real.exp (-(b * ((m : ℝ) + 1)))) := fun m ↦ by
      have hrb : r = Real.exp (-b) := by simp [b, Real.exp_log hr_pos]
      rw [hrb, ← Real.exp_nat_mul]
      rw [show (((m + 1 : ℕ) : ℝ) * -b) = -(b * ((m : ℝ) + 1)) by push_cast; ring]
      field_simp [hb_pos.ne']
    have h_arg_top : Filter.Tendsto (fun m : ℕ ↦ b * ((m : ℝ) + 1)) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop hb_pos
        (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    have hlim :=
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp h_arg_top).const_mul (b⁻¹ ^ 2)
    simp only [mul_zero, Function.comp_apply] at hlim
    exact hlim.congr fun m ↦ (h_exp m).symm

private lemma tendsto_pow_succ_mul_log_atTop {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Filter.Tendsto (fun m : ℕ ↦ r ^ (m + 1) * Real.log ((m : ℝ) + 1)) Filter.atTop (nhds 0) := by
  refine squeeze_zero (fun m ↦ mul_nonneg (pow_nonneg hr0 _) (Real.log_nonneg (by linarith)))
    (fun m ↦ mul_le_mul_of_nonneg_left ?_ (pow_nonneg hr0 _))
    (tendsto_pow_succ_mul_sq_atTop hr0 hr1)
  have hlog : Real.log ((m : ℝ) + 1) ≤ (m : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos (Nat.cast_add_one_pos m)]
  nlinarith [Nat.cast_nonneg (α := ℝ) m]

private lemma integrableOn_mul_exp_neg_mul {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun u : ℝ ↦ u * Real.exp (-(a * u))) (Ioi 0) := by
  have h1 := (TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi ha
    (fun u : ℝ ↦ u ^ 1)).mp (TauCeti.Probability.integrable_pow_expMeasure ha 1)
  exact (h1.const_mul a⁻¹).congr (ae_of_all _ fun u ↦ by
    simp only [pow_one, smul_eq_mul]
    field_simp [ha.ne'])

private lemma log_one_add_mul_le {r x : ℝ} (hr : 0 ≤ r) (hx : 0 ≤ x) :
    Real.log (1 + x * r) ≤ max (Real.log r) 0 + Real.log (1 + x) := by
  have hmax1 : 1 ≤ max r 1 := le_max_right r 1
  have hmaxr : r ≤ max r 1 := le_max_left r 1
  have hle : 1 + x * r ≤ max r 1 * (1 + x) := by nlinarith
  have hlog_le : Real.log (1 + x * r) ≤ Real.log (max r 1 * (1 + x)) :=
    Real.log_le_log (by positivity) hle
  rw [Real.log_mul (by positivity) (by positivity)] at hlog_le
  have hlog_max : Real.log (max r 1) = max (Real.log r) 0 := by
    by_cases hr1 : 1 ≤ r
    · rw [max_eq_left hr1, max_eq_left (Real.log_nonneg hr1)]
    · have hr_lt : r < 1 := lt_of_not_ge hr1
      rw [max_eq_right hr_lt.le, Real.log_one, max_eq_right (Real.log_nonpos hr hr_lt.le)]
  rwa [hlog_max] at hlog_le

private lemma expectedLogRank_orcIndexLaw_le_expIntegral {N : ℕ} [NeZero N] (P : Kernel W W)
    (Q : Measure W) [IsProbabilityMeasure Q] (w : W) [IsProbabilityMeasure (P w)]
    (hkl : klDiv (P w) Q ≠ ⊤)
    (hkl_int : Integrable (fun x ↦ rnDensity P Q w x * max (Real.log (rnDensity P Q w x)) 0) Q) :
    ∫ k : Fin N, Real.log ((k : ℝ) + 1) ∂(orcIndexLaw P Q w) ≤
      ∫ w₀ : W, rnDensity P Q w w₀ *
        ∫ u in Ioi (0 : ℝ), Real.exp (-u) * Real.log (1 + u * rnDensity P Q w w₀) ∂volume ∂Q := by
  have hac : P w ≪ Q := by
    by_contra hnot
    exact hkl (by simp [hnot])
  have hint1 : Integrable (rnDensity P Q w) Q := by
    simpa using (integrable_mul_rnDensity_iff P Q w hac (g := fun _ ↦ (1 : ℝ))).mpr
      (integrable_const 1)
  have h1 : ∫ x, rnDensity P Q w x ∂Q = 1 := integral_rnDensity P Q w hac
  have hq0_lt1 : Q.real {x | rnDensity P Q w x = 0} < 1 := by
    refine lt_of_le_of_ne measureReal_le_one fun hq1 ↦ ?_
    have hae0 : rnDensity P Q w =ᵐ[Q] 0 := by
      rw [Measure.real_def] at hq1
      have hmeas0 : Q {x | rnDensity P Q w x = 0} = 1 :=
        (ENNReal.toReal_eq_one_iff _).mp hq1
      have hcompl0 : Q {x | rnDensity P Q w x ≠ 0} = 0 := by
        have hpre_eq : rnDensity P Q w ⁻¹' {0} = {x | rnDensity P Q w x = 0} := rfl
        have hcompl_eq : ({x | rnDensity P Q w x = 0} : Set W)ᶜ = {x | rnDensity P Q w x ≠ 0} := by
          ext x; simp
        have hunion : Q {x | rnDensity P Q w x = 0} + Q {x | rnDensity P Q w x ≠ 0} = 1 := by
          have := measure_add_measure_compl (μ := Q)
            (measurable_rnDensity P Q w (measurableSet_singleton 0))
          rwa [hpre_eq, hcompl_eq, measure_univ] at this
        rw [hmeas0, add_comm] at hunion
        exact (ENNReal.add_left_inj ENNReal.one_ne_top).mp (by simpa using hunion)
      exact ae_iff.mpr hcompl0
    have h0 : ∫ x, rnDensity P Q w x ∂Q = 0 := by rw [integral_congr_ae hae0]; simp
    linarith
  obtain ⟨t₀, θ, ht₀_pos, hθ_pos, hθ_lt1, hS_head, hS_tail⟩ := expSurvive_tail_bound P Q w hac
  set ρ := rnDensity P Q w
  set S := expSurvive P Q w
  let θ₀ : ℝ := S t₀
  have hθ₀_pos : 0 < θ₀ := expSurvive_pos P Q w t₀
  have hθ₀_le1 : θ₀ ≤ 1 := expSurvive_le_one P Q w t₀
  let s_pos : Set W := {x | 0 < ρ x}
  have hs_pos_meas : MeasurableSet s_pos :=
    measurableSet_lt measurable_const (measurable_rnDensity P Q w)
  let μQ : Measure W := Q.restrict s_pos
  let μV : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let μ_prod : Measure (W × ℝ) := μQ.prod μV
  let F : ℕ → W × ℝ → ℝ := fun m p ↦
    if p.2 ≤ ((m : ℝ) + 1) * t₀ then
      ρ p.1 * (Real.exp (-(p.2 / ((m : ℝ) + 1) * ρ p.1)) *
        (S (p.2 / ((m : ℝ) + 1))) ^ m *
        Real.log (1 + min (m : ℝ) ((m : ℝ) * (p.2 / ((m : ℝ) + 1) * ρ p.1) /
          S (p.2 / ((m : ℝ) + 1)))))
    else 0
  let G : W × ℝ → ℝ := fun p ↦
    ρ p.1 * Real.exp (-p.2 / 8) * (max (Real.log (ρ p.1)) 0 + Real.log (1 + p.2 / θ₀))
  have hG_int : Integrable G μ_prod := by
    have hG_eq : G = fun p : W × ℝ ↦
        (ρ p.1 * max (Real.log (ρ p.1)) 0) * Real.exp (-p.2 / 8) +
          ρ p.1 * (Real.exp (-p.2 / 8) * Real.log (1 + p.2 / θ₀)) := by
      ext ⟨w₀, u⟩; dsimp [G]; ring
    have hV_exp : Integrable (fun u : ℝ ↦ Real.exp (-u / 8)) μV := by
      have h0 := integrableOn_exp_mul_Ioi (a := -(1 / 8 : ℝ)) (by norm_num) 0
      exact h0.congr (ae_of_all _ fun u ↦ by ring_nf)
    have hV_mul : Integrable (fun u : ℝ ↦ u * Real.exp (-u / 8)) μV := by
      have h0 := integrableOn_mul_exp_neg_mul (a := (1 / 8 : ℝ)) (by norm_num)
      exact h0.congr (ae_of_all _ fun u ↦ by ring_nf)
    have hV_log : Integrable (fun u : ℝ ↦ Real.exp (-u / 8) * Real.log (1 + u / θ₀)) μV := by
      refine (hV_mul.const_mul θ₀⁻¹).mono' ?_ ?_
      · exact ((Real.measurable_exp.comp (measurable_neg.div_const 8)).mul
          (Real.measurable_log.comp (measurable_const.add
            (measurable_id.div_const θ₀)))).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        have hu_pos : 0 < u := hu
        have hlog_nn : 0 ≤ Real.log (1 + u / θ₀) :=
          Real.log_nonneg (by linarith [div_nonneg hu_pos.le hθ₀_pos.le])
        have hlog_le : Real.log (1 + u / θ₀) ≤ u / θ₀ := by
          linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + u / θ₀)]
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hlog_nn)]
        calc Real.exp (-u / 8) * Real.log (1 + u / θ₀)
            ≤ Real.exp (-u / 8) * (u / θ₀) :=
              mul_le_mul_of_nonneg_left hlog_le (Real.exp_pos _).le
          _ = θ₀⁻¹ * (u * Real.exp (-u / 8)) := by ring
    rw [hG_eq]
    exact (hkl_int.integrableOn.mul_prod hV_exp).add (hint1.integrableOn.mul_prod hV_log)
  have hF_meas : ∀ m : ℕ, Measurable (F m) := fun m ↦ by
    have hρ1 : Measurable (fun p : W × ℝ ↦ ρ p.1) :=
      (measurable_rnDensity P Q w).comp measurable_fst
    have ht : Measurable (fun p : W × ℝ ↦ p.2 / ((m : ℝ) + 1)) :=
      measurable_snd.div_const _
    have hS : Measurable (fun p : W × ℝ ↦ S (p.2 / ((m : ℝ) + 1))) :=
      (measurable_expSurvive P Q w).comp ht
    exact Measurable.ite
      (measurableSet_le measurable_snd measurable_const)
      (hρ1.mul (((Real.measurable_exp.comp ((ht.mul hρ1).neg)).mul (hS.pow_const m)).mul
        (Real.measurable_log.comp (measurable_const.add
          (measurable_const.min ((measurable_const.mul (ht.mul hρ1)).div hS))))))
      measurable_const
  have hF_bound : ∀ m : ℕ, 1 ≤ m → ∀ᵐ p ∂μ_prod, ‖F m p‖ ≤ G p := by
    intro m hm
    have haeQ : ∀ᵐ p ∂μ_prod, 0 < ρ p.1 :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hs_pos_meas)
    have haeV : ∀ᵐ p ∂μ_prod, 0 < p.2 :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
    filter_upwards [haeQ, haeV] with ⟨w₀, u⟩ hw₀ hu
    dsimp only [F, G]
    split_ifs with hle
    · set t := u / ((m : ℝ) + 1)
      have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := Nat.cast_add_one_pos m
      have ht_pos : 0 < t := div_pos hu hm1_pos
      have htt₀ : t ≤ t₀ := (div_le_iff₀ hm1_pos).mpr (by linarith)
      have hS_pos : 0 < S t := expSurvive_pos P Q w t
      have hS_le : S t ≤ Real.exp (-t / 4) := hS_head t ht_pos.le htt₀
      have hSm_le : (S t) ^ m ≤ Real.exp (-u / 8) := by
        have h1 : (S t) ^ m ≤ (Real.exp (-t / 4)) ^ m :=
          pow_le_pow_left₀ hS_pos.le hS_le m
        rw [← Real.exp_nat_mul] at h1
        refine h1.trans (Real.exp_le_exp.mpr ?_)
        have hm_half : (1 / 2 : ℝ) ≤ (m : ℝ) / ((m : ℝ) + 1) := by
          rw [le_div_iff₀ hm1_pos]
          have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          linarith
        calc (m : ℝ) * (-t / 4) = -(((m : ℝ) / ((m : ℝ) + 1)) * u / 4) := by dsimp [t]; ring
          _ ≤ -((1 / 2 : ℝ) * u / 4) := by
              linarith [mul_le_mul_of_nonneg_right hm_half hu.le]
          _ = -u / 8 := by ring
      have hexp_le : Real.exp (-(t * ρ w₀)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht_pos.le hw₀.le))
      have hθ₀_le_S : θ₀ ≤ S t := expSurvive_antitone P Q w htt₀
      have hmt_le : (m : ℝ) * t ≤ u := by
        calc (m : ℝ) * t = ((m : ℝ) / ((m : ℝ) + 1)) * u := by dsimp [t]; ring
          _ ≤ 1 * u := by
              refine mul_le_mul_of_nonneg_right ?_ hu.le
              exact (div_le_one hm1_pos).mpr (by linarith)
          _ = u := one_mul u
      have hmin_le : min (m : ℝ) ((m : ℝ) * (t * ρ w₀) / S t) ≤ (u / θ₀) * ρ w₀ := by
        refine (min_le_right _ _).trans ?_
        calc (m : ℝ) * (t * ρ w₀) / S t
            = ((m : ℝ) * t * ρ w₀) / S t := by ring
          _ ≤ (u * ρ w₀) / S t :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hmt_le hw₀.le) hS_pos.le
          _ ≤ (u * ρ w₀) / θ₀ :=
              div_le_div_of_nonneg_left (mul_nonneg hu.le hw₀.le) hθ₀_pos hθ₀_le_S
          _ = (u / θ₀) * ρ w₀ := by ring
      have hmin_nn : 0 ≤ min (m : ℝ) ((m : ℝ) * (t * ρ w₀) / S t) :=
        le_min (Nat.cast_nonneg m)
          (div_nonneg (mul_nonneg (Nat.cast_nonneg m) (mul_nonneg ht_pos.le hw₀.le)) hS_pos.le)
      have hlog_le : Real.log (1 + min (m : ℝ) ((m : ℝ) * (t * ρ w₀) / S t)) ≤
          max (Real.log (ρ w₀)) 0 + Real.log (1 + u / θ₀) :=
        (Real.log_le_log (by linarith) (by linarith)).trans
          (log_one_add_mul_le hw₀.le (div_nonneg hu.le hθ₀_pos.le))
      have hF_nn : 0 ≤ ρ w₀ * (Real.exp (-(t * ρ w₀)) * (S t) ^ m *
          Real.log (1 + min (m : ℝ) ((m : ℝ) * (t * ρ w₀) / S t))) :=
        mul_nonneg hw₀.le (mul_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg hS_pos.le m))
          (Real.log_nonneg (by linarith)))
      rw [Real.norm_eq_abs, abs_of_nonneg hF_nn]
      have hprod_le : Real.exp (-(t * ρ w₀)) * (S t) ^ m *
            Real.log (1 + min (m : ℝ) ((m : ℝ) * (t * ρ w₀) / S t)) ≤
          Real.exp (-u / 8) * (max (Real.log (ρ w₀)) 0 + Real.log (1 + u / θ₀)) := by
        refine mul_le_mul ?_ hlog_le (Real.log_nonneg (by linarith)) (Real.exp_pos _).le
        calc Real.exp (-(t * ρ w₀)) * (S t) ^ m ≤ 1 * Real.exp (-u / 8) :=
              mul_le_mul hexp_le hSm_le (pow_nonneg hS_pos.le m) zero_le_one
          _ = Real.exp (-u / 8) := one_mul _
      simpa [mul_assoc] using mul_le_mul_of_nonneg_left hprod_le hw₀.le
    · have hlog_nn : 0 ≤ Real.log (1 + u / θ₀) :=
        Real.log_nonneg (by linarith [div_nonneg hu.le hθ₀_pos.le])
      rw [norm_zero]
      exact mul_nonneg (mul_nonneg hw₀.le (Real.exp_pos _).le)
        (add_nonneg (le_max_right _ _) hlog_nn)
  let F_lim : W × ℝ → ℝ := fun p ↦ ρ p.1 * Real.exp (-p.2) * Real.log (1 + p.2 * ρ p.1)
  have hF_lim : ∀ᵐ p ∂μ_prod, Filter.Tendsto (fun m ↦ F m p) Filter.atTop (nhds (F_lim p)) := by
    have haeQ : ∀ᵐ p ∂μ_prod, 0 < ρ p.1 :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hs_pos_meas)
    have haeV : ∀ᵐ p ∂μ_prod, 0 < p.2 :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
    filter_upwards [haeQ, haeV] with ⟨w₀, u⟩ hw₀ hu
    have hev_le : ∀ᶠ m : ℕ in Filter.atTop, u ≤ ((m : ℝ) + 1) * t₀ := by
      have htend : Filter.Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) * t₀) Filter.atTop Filter.atTop :=
        (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).atTop_mul_const
          ht₀_pos
      exact htend.eventually_ge_atTop u
    have hexp_lim : Filter.Tendsto (fun m : ℕ ↦
        Real.exp (-(u / ((m : ℝ) + 1) * ρ w₀))) Filter.atTop (nhds 1) := by
      have harg : Filter.Tendsto (fun m : ℕ ↦ -(u / ((m : ℝ) + 1) * ρ w₀))
          Filter.atTop (nhds 0) := by
        have hdiv : Filter.Tendsto (fun m : ℕ ↦ u / ((m : ℝ) + 1)) Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop
            (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
        simpa using (hdiv.mul_const (ρ w₀)).neg
      simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp harg
    have hSm_lim : Filter.Tendsto (fun m : ℕ ↦ (S (u / ((m : ℝ) + 1))) ^ m)
        Filter.atTop (nhds (Real.exp (-u))) := tendsto_expSurvive_pow P Q w hac hu
    have hS1_lim : Filter.Tendsto (fun m : ℕ ↦ S (u / ((m : ℝ) + 1)))
        Filter.atTop (nhds 1) := tendsto_expSurvive_div_nat P Q w hu
    have hA_lim : Filter.Tendsto (fun m : ℕ ↦
        (m : ℝ) * (u / ((m : ℝ) + 1) * ρ w₀) / S (u / ((m : ℝ) + 1)))
        Filter.atTop (nhds (u * ρ w₀)) := by
      have hm_ratio : Filter.Tendsto (fun m : ℕ ↦ (m : ℝ) / ((m : ℝ) + 1))
          Filter.atTop (nhds 1) := by
        have := Filter.tendsto_atTop_add_const_right Filter.atTop (1 : ℝ)
          tendsto_natCast_atTop_atTop
        have hdiv : Filter.Tendsto (fun m : ℕ ↦ 1 - 1 / ((m : ℝ) +
          1)) Filter.atTop (nhds (1 - 0)) :=
          tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop this)
        rw [sub_zero] at hdiv
        refine hdiv.congr fun m ↦ ?_
        have hne : (m : ℝ) + 1 ≠ 0 := (Nat.cast_add_one_pos m).ne'
        field_simp [hne]; ring
      have hnum : Filter.Tendsto (fun m : ℕ ↦ ((m : ℝ) / ((m : ℝ) + 1)) * (u * ρ w₀))
          Filter.atTop (nhds (u * ρ w₀)) := by
        simpa using hm_ratio.mul_const (u * ρ w₀)
      have hdiv := hnum.div hS1_lim one_ne_zero
      simp only [div_one] at hdiv
      refine hdiv.congr fun m ↦ ?_
      dsimp only [Pi.div_apply]
      ring
    have hmin_lim : Filter.Tendsto (fun m : ℕ ↦
        min (m : ℝ) ((m : ℝ) * (u / ((m : ℝ) + 1) * ρ w₀) / S (u / ((m : ℝ) + 1))))
        Filter.atTop (nhds (u * ρ w₀)) := by
      refine hA_lim.congr' ?_
      have hev1 : ∀ᶠ m : ℕ in Filter.atTop,
          (m : ℝ) * (u / ((m : ℝ) + 1) * ρ w₀) / S (u / ((m : ℝ) + 1)) < u * ρ w₀ + 1 :=
        hA_lim.eventually (Iio_mem_nhds (by linarith))
      have hev2 : ∀ᶠ m : ℕ in Filter.atTop, u * ρ w₀ + 1 ≤ (m : ℝ) :=
        tendsto_natCast_atTop_atTop.eventually_ge_atTop _
      filter_upwards [hev1, hev2] with m h1 h2
      exact (min_eq_right (h1.le.trans h2)).symm
    have hlog_lim : Filter.Tendsto (fun m : ℕ ↦
        Real.log (1 + min (m : ℝ) ((m : ℝ) * (u / ((m : ℝ) + 1) * ρ w₀) /
          S (u / ((m : ℝ) + 1))))) Filter.atTop (nhds (Real.log (1 + u * ρ w₀))) :=
      (Real.continuousAt_log (by positivity)).tendsto.comp (tendsto_const_nhds.add hmin_lim)
    have hprod_lim : Filter.Tendsto (fun m : ℕ ↦
        ρ w₀ * (Real.exp (-(u / ((m : ℝ) + 1) * ρ w₀)) * (S (u / ((m : ℝ) + 1))) ^ m *
          Real.log (1 + min (m : ℝ) ((m : ℝ) * (u / ((m : ℝ) + 1) * ρ w₀) /
            S (u / ((m : ℝ) + 1))))))
        Filter.atTop (nhds (F_lim (w₀, u))) := by
      have h1 := ((hexp_lim.mul hSm_lim).mul hlog_lim).const_mul (ρ w₀)
      simpa [F_lim, mul_assoc] using h1
    refine hprod_lim.congr' ?_
    filter_upwards [hev_le] with m hm_le
    simp [F, hm_le]
  have h_dct : Filter.Tendsto (fun m : ℕ ↦ ∫ p, F m p ∂μ_prod) Filter.atTop
      (nhds (∫ p, F_lim p ∂μ_prod)) :=
    MeasureTheory.tendsto_integral_filter_of_dominated_convergence G
      (Filter.Eventually.of_forall fun m ↦ (hF_meas m).aestronglyMeasurable)
      ((Filter.eventually_ge_atTop 1).mono fun m hm ↦ hF_bound m hm)
      hG_int hF_lim
  have hF_lim_int : Integrable F_lim μ_prod := by
    have hmeas : Measurable F_lim := by
      have hρ1 : Measurable (fun p : W × ℝ ↦ ρ p.1) :=
        (measurable_rnDensity P Q w).comp measurable_fst
      exact (hρ1.mul (Real.measurable_exp.comp measurable_snd.neg)).mul
        (Real.measurable_log.comp (measurable_const.add (measurable_snd.mul hρ1)))
    refine hG_int.mono' hmeas.aestronglyMeasurable ?_
    have haeQ : ∀ᵐ p ∂μ_prod, 0 < ρ p.1 :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hs_pos_meas)
    have haeV : ∀ᵐ p ∂μ_prod, 0 < p.2 :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
    filter_upwards [haeQ, haeV] with ⟨w₀, u⟩ hw₀ hu
    have hnn : 0 ≤ F_lim (w₀, u) :=
      mul_nonneg (mul_nonneg hw₀.le (Real.exp_pos _).le) (Real.log_nonneg (by nlinarith))
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have hexp_le : Real.exp (-u) ≤ Real.exp (-u / 8) := Real.exp_le_exp.mpr (by linarith)
    have hlog_le : Real.log (1 + u * ρ w₀) ≤ max (Real.log (ρ w₀)) 0 + Real.log (1 + u / θ₀) := by
      have hu_le : u * ρ w₀ ≤ (u / θ₀) * ρ w₀ := by
        have : u ≤ u / θ₀ := le_div_iff₀ hθ₀_pos |>.mpr (mul_le_of_le_one_right hu.le hθ₀_le1)
        exact mul_le_mul_of_nonneg_right this hw₀.le
      exact (Real.log_le_log (by nlinarith) (by linarith)).trans
        (log_one_add_mul_le hw₀.le (div_nonneg hu.le hθ₀_pos.le))
    have hprod_le : Real.exp (-u) * Real.log (1 + u * ρ w₀) ≤
        Real.exp (-u / 8) * (max (Real.log (ρ w₀)) 0 + Real.log (1 + u / θ₀)) :=
      mul_le_mul hexp_le hlog_le (Real.log_nonneg (by nlinarith)) (Real.exp_pos _).le
    simpa [F_lim, G, mul_assoc] using mul_le_mul_of_nonneg_left hprod_le hw₀.le
  have hF_lim_eq : ∫ p, F_lim p ∂μ_prod = ∫ w₀ : W, ρ w₀ *
      ∫ u in Ioi (0 : ℝ), Real.exp (-u) * Real.log (1 + u * ρ w₀) ∂volume ∂Q := by
    rw [integral_prod _ hF_lim_int]
    have h_in : ∀ w₀ : W, ∫ u : ℝ, F_lim (w₀, u) ∂μV =
        ρ w₀ * ∫ u in Ioi (0 : ℝ), Real.exp (-u) * Real.log (1 + u * ρ w₀) ∂volume := fun w₀ ↦ by
      simp_rw [F_lim, mul_assoc, integral_const_mul]
      rfl
    simp_rw [h_in]
    change ∫ w₀ in s_pos, ρ w₀ * _ ∂Q = _
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun w₀ hw₀ ↦ ?_
    have hρ0 : ρ w₀ = 0 := le_antisymm (not_lt.mp hw₀) (rnDensity_nonneg P Q w w₀)
    simp [hρ0]
  have hstep : ∀ m : ℕ, max N 1 ≤ m →
      ∫ k : Fin N, Real.log ((k : ℝ) + 1) ∂(orcIndexLaw P Q w) ≤
        (∫ p, F m p ∂μ_prod) + θ ^ m * ((m : ℝ) + 1) * Real.log ((m : ℝ) + 1) +
          (Q.real {x | ρ x = 0}) ^ (m + 1) * Real.log ((m : ℝ) + 1) := by
    intro m hm
    have hm1 : 1 ≤ m := le_trans (le_max_right N 1) hm
    have hNm : N ≤ m + 1 := (le_trans (le_max_left N 1) hm).trans (Nat.le_succ m)
    have hmono := expectedLogRank_orcIndexLaw_mono hNm P Q w
    have hrace := integral_log_orcIndexLaw_le_expSurvive hm1 P Q w
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := Nat.cast_add_one_pos m
    let f_m : W → ℝ → ℝ := fun w₀ t ↦ Real.exp (-(t * ρ w₀)) * (S t) ^ m *
      Real.log (1 + min (m : ℝ) ((m : ℝ) * (t * ρ w₀) / S t))
    let head_m : W → ℝ → ℝ := fun w₀ t ↦ if t ≤ t₀ then f_m w₀ t else 0
    let tail_m : W → ℝ → ℝ := fun w₀ t ↦ if t₀ < t then f_m w₀ t else 0
    have hf_m_meas : Measurable (Function.uncurry f_m) := by
      have hρ1 : Measurable (fun p : W × ℝ ↦ ρ p.1) :=
        (measurable_rnDensity P Q w).comp measurable_fst
      have hS2 : Measurable (fun p : W × ℝ ↦ S p.2) :=
        (measurable_expSurvive P Q w).comp measurable_snd
      exact ((Real.measurable_exp.comp ((measurable_snd.mul hρ1).neg)).mul
        (hS2.pow_const m)).mul
        (Real.measurable_log.comp (measurable_const.add
          (measurable_const.min ((measurable_const.mul (measurable_snd.mul hρ1)).div hS2))))
    have hhead_meas : Measurable (Function.uncurry head_m) :=
      Measurable.ite (measurableSet_le measurable_snd measurable_const) hf_m_meas measurable_const
    have htail_meas : Measurable (Function.uncurry tail_m) :=
      Measurable.ite (measurableSet_lt measurable_const measurable_snd) hf_m_meas measurable_const
    have hF_m_int : Integrable (F m) μ_prod :=
      hG_int.mono' (hF_meas m).aestronglyMeasurable (hF_bound m hm1)
    have h_head_cov : ∀ w₀ : W,
        ((m : ℝ) + 1) * (ρ w₀ * ∫ t in Ioi (0 : ℝ), head_m w₀ t ∂volume) =
          ∫ u : ℝ, F m (w₀, u) ∂μV := fun w₀ ↦ by
      let ψ : ℝ → ℝ := fun u ↦ if u ≤ ((m : ℝ) + 1) * t₀ then f_m w₀ (u / ((m : ℝ) + 1)) else 0
      have hcov := MeasureTheory.integral_comp_mul_left_Ioi' ψ 0 hm1_pos
      rw [mul_zero, smul_eq_mul] at hcov
      have hψ_eq : ∀ t : ℝ, ψ (((m : ℝ) + 1) * t) = head_m w₀ t := fun t ↦ by
        dsimp only [ψ, head_m]
        rw [mul_div_cancel_left₀ t hm1_pos.ne']
        by_cases ht : t ≤ t₀
        · have hle : ((m : ℝ) + 1) * t ≤ ((m : ℝ) + 1) * t₀ :=
            mul_le_mul_of_nonneg_left ht hm1_pos.le
          simp [ht, hle]
        · have hgt : ¬ (((m : ℝ) + 1) * t ≤ ((m : ℝ) + 1) * t₀) := fun h ↦
            ht (le_of_mul_le_mul_left h hm1_pos)
          simp [ht, hgt]
      simp_rw [hψ_eq] at hcov
      have hF_eq : ∀ u : ℝ, F m (w₀, u) = ρ w₀ * ψ u := fun u ↦ by
        dsimp only [F, ψ, f_m]
        split_ifs <;> ring
      dsimp only [μV]
      simp_rw [hF_eq, integral_const_mul, ← hcov]
      ring
    have h_head_intQ : Integrable (fun w₀ : W ↦ ρ w₀ * ∫ t in Ioi (0 : ℝ),
      head_m w₀ t ∂volume) μQ := by
      have h := (hF_m_int.integral_prod_left).const_mul (((m : ℝ) + 1)⁻¹)
      refine h.congr (ae_of_all _ fun w₀ ↦ ?_)
      dsimp only
      rw [← h_head_cov w₀]
      field_simp [hm1_pos.ne']
    have h_tail_bd : ∀ w₀ ∈ s_pos,
        0 ≤ ρ w₀ * ∫ t in Ioi (0 : ℝ), tail_m w₀ t ∂volume ∧
          ρ w₀ * ∫ t in Ioi (0 : ℝ), tail_m w₀ t ∂volume ≤ θ ^ m * Real.log ((m : ℝ) + 1) := by
      intro w₀ hw₀
      have hw₀_pos : 0 < ρ w₀ := hw₀
      have hexp_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-(ρ w₀ * t))) (Ioi 0) := by
        have h0 := integrableOn_exp_mul_Ioi (a := -ρ w₀) (by linarith) 0
        exact h0.congr (ae_of_all _ fun t ↦ by ring_nf)
      have htail_w₀_meas : Measurable (tail_m w₀) := htail_meas.comp measurable_prodMk_left
      have htail_w₀_int : IntegrableOn (tail_m w₀) (Ioi 0) := by
        refine (hexp_int.const_mul (Real.log ((m : ℝ) + 1))).mono'
          htail_w₀_meas.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht_pos : 0 < t := ht
        dsimp only [tail_m, f_m]
        split_ifs with hlt
        · have hS0 := (expSurvive_pos P Q w t).le
          have hS1 := expSurvive_le_one P Q w t
          have hmin_nn : 0 ≤ min (m : ℝ) ((m : ℝ) * (t * ρ w₀) / S t) :=
            le_min (Nat.cast_nonneg m)
              (div_nonneg (mul_nonneg (Nat.cast_nonneg m) (mul_nonneg ht_pos.le hw₀_pos.le)) hS0)
          have hmin_le : min (m : ℝ) ((m : ℝ) * (t * ρ w₀) / S t) ≤ m := min_le_left _ _
          have hnn : 0 ≤ Real.exp (-(t * ρ w₀)) * (S t) ^ m *
              Real.log (1 + min (m : ℝ) ((m : ℝ) * (t * ρ w₀) / S t)) :=
            mul_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg hS0 m))
              (Real.log_nonneg (by linarith))
          rw [Real.norm_eq_abs, abs_of_nonneg hnn]
          calc Real.exp (-(t * ρ w₀)) * (S t) ^ m *
                  Real.log (1 + min (m : ℝ) ((m : ℝ) * (t * ρ w₀) / S t))
              ≤ Real.exp (-(ρ w₀ * t)) * 1 * Real.log ((m : ℝ) + 1) := by
                refine mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_one₀ hS0 hS1)
                  (Real.exp_pos _).le |>.trans_eq (by rw [mul_comm t (ρ w₀)]))
                  (Real.log_le_log (by linarith) (by linarith))
                  (Real.log_nonneg (by linarith)) (mul_nonneg (Real.exp_pos _).le zero_le_one)
            _ = Real.log ((m : ℝ) + 1) * Real.exp (-(ρ w₀ * t)) := by ring
        · rw [norm_zero]
          exact mul_nonneg (Real.log_nonneg (by linarith)) (Real.exp_pos _).le
      have htail_le_exp : ∫ t in Ioi (0 : ℝ), tail_m w₀ t ∂volume ≤
          (θ ^ m * Real.log ((m : ℝ) + 1)) * ∫ t in Ioi (0 : ℝ), Real.exp (-(ρ w₀ * t)) := by
        rw [← integral_const_mul]
        refine setIntegral_mono_on htail_w₀_int (hexp_int.const_mul _) measurableSet_Ioi
          fun t ht ↦ ?_
        have ht_pos : 0 < t := mem_Ioi.mp ht
        dsimp only [tail_m, f_m]
        split_ifs with hlt
        · have hS0 := (expSurvive_pos P Q w t).le
          have hS_le : S t ≤ θ := hS_tail t hlt.le
          have hmin_nn : 0 ≤ min (m : ℝ) ((m : ℝ) * (t * ρ w₀) / S t) :=
            le_min (Nat.cast_nonneg m)
              (div_nonneg (mul_nonneg (Nat.cast_nonneg m) (mul_nonneg ht_pos.le hw₀_pos.le)) hS0)
          have hmin_le : min (m : ℝ) ((m : ℝ) * (t * ρ w₀) / S t) ≤ m := min_le_left _ _
          calc Real.exp (-(t * ρ w₀)) * (S t) ^ m *
                  Real.log (1 + min (m : ℝ) ((m : ℝ) * (t * ρ w₀) / S t))
              ≤ Real.exp (-(ρ w₀ * t)) * θ ^ m * Real.log ((m : ℝ) + 1) := by
                refine mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hS0 hS_le m)
                  (Real.exp_pos _).le |>.trans_eq (by rw [mul_comm t (ρ w₀)]))
                  (Real.log_le_log (by linarith) (by linarith))
                  (Real.log_nonneg (by linarith))
                  (mul_nonneg (Real.exp_pos _).le (pow_nonneg hθ_pos.le m))
            _ = (θ ^ m * Real.log ((m : ℝ) + 1)) * Real.exp (-(ρ w₀ * t)) := by ring
        · exact mul_nonneg (mul_nonneg (pow_nonneg hθ_pos.le m)
            (Real.log_nonneg (by linarith))) (Real.exp_pos _).le
      have hint_exp_val : ∫ t in Ioi (0 : ℝ), Real.exp (-(ρ w₀ * t)) ∂volume = (ρ w₀)⁻¹ := by
        have heq : (fun t : ℝ ↦ Real.exp (-(ρ w₀ * t))) = fun t ↦ Real.exp ((-ρ w₀) * t) := by
          ext t; ring_nf
        rw [heq, integral_exp_mul_Ioi (a := -ρ w₀) (by linarith) 0]
        simp [neg_div_neg_eq]
      have hnn_int : 0 ≤ ∫ t in Ioi (0 : ℝ), tail_m w₀ t ∂volume :=
        setIntegral_nonneg measurableSet_Ioi fun t ht ↦ by
          dsimp only [tail_m, f_m]
          split_ifs
          · refine mul_nonneg (mul_nonneg (Real.exp_pos _).le
              (pow_nonneg (expSurvive_pos P Q w t).le m)) (Real.log_nonneg ?_)
            linarith [le_min (Nat.cast_nonneg m) (div_nonneg (mul_nonneg (Nat.cast_nonneg m)
              (mul_nonneg (mem_Ioi.mp ht).le hw₀_pos.le)) (expSurvive_pos P Q w t).le)]
          · exact le_rfl
      refine ⟨mul_nonneg hw₀_pos.le hnn_int, ?_⟩
      rw [hint_exp_val] at htail_le_exp
      calc ρ w₀ * ∫ t in Ioi (0 : ℝ), tail_m w₀ t ∂volume
          ≤ ρ w₀ * ((θ ^ m * Real.log ((m : ℝ) + 1)) * (ρ w₀)⁻¹) :=
            mul_le_mul_of_nonneg_left htail_le_exp hw₀_pos.le
        _ = θ ^ m * Real.log ((m : ℝ) + 1) := by field_simp [hw₀_pos.ne']
    have h_tail_intQ : Integrable (fun w₀ : W ↦ ρ w₀ * ∫ t in Ioi (0 : ℝ),
      tail_m w₀ t ∂volume) μQ := by
      have hsm : StronglyMeasurable (fun w₀ : W ↦ ρ w₀ * ∫ t in Ioi (0 : ℝ), tail_m w₀ t ∂volume) :=
        (measurable_rnDensity P Q w).stronglyMeasurable.mul
          (htail_meas.stronglyMeasurable.integral_prod_right')
      refine (integrable_const (θ ^ m * Real.log ((m : ℝ) + 1))).mono' hsm.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem hs_pos_meas] with w₀ hw₀
      obtain ⟨hnn, hle⟩ := h_tail_bd w₀ hw₀
      rwa [Real.norm_eq_abs, abs_of_nonneg hnn]
    have h_split_w₀ : ∀ w₀ ∈ s_pos,
        ρ w₀ * ∫ t in Ioi (0 : ℝ), f_m w₀ t ∂volume =
          ρ w₀ * ∫ t in Ioi (0 : ℝ), head_m w₀ t ∂volume +
            ρ w₀ * ∫ t in Ioi (0 : ℝ), tail_m w₀ t ∂volume := by
      intro w₀ hw₀
      have hw₀_pos : 0 < ρ w₀ := hw₀
      have hexp_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-(ρ w₀ * t))) (Ioi 0) := by
        have h0 := integrableOn_exp_mul_Ioi (a := -ρ w₀) (by linarith) 0
        exact h0.congr (ae_of_all _ fun t ↦ by ring_nf)
      have h_bd_int : ∀ (g : ℝ → ℝ), Measurable g →
          (∀ t ∈ Ioi (0 : ℝ), 0 ≤ g t ∧ g t ≤ Real.log ((m : ℝ) + 1) * Real.exp (-(ρ w₀ * t))) →
          IntegrableOn g (Ioi 0) := fun g hg hgb ↦ by
        refine (hexp_int.const_mul (Real.log ((m : ℝ) + 1))).mono' hg.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        obtain ⟨h0, h1⟩ := hgb t ht
        rwa [Real.norm_eq_abs, abs_of_nonneg h0]
      have hhead_w₀_int : IntegrableOn (head_m w₀) (Ioi 0) := by
        refine h_bd_int (head_m w₀) (hhead_meas.comp measurable_prodMk_left) fun t ht ↦ ?_
        dsimp only [head_m, f_m]
        split_ifs
        · have hS0 := (expSurvive_pos P Q w t).le
          have hS1 := expSurvive_le_one P Q w t
          have hmin_nn : 0 ≤ min (m : ℝ) ((m : ℝ) * (t * ρ w₀) / S t) :=
            le_min (Nat.cast_nonneg m)
              (div_nonneg (mul_nonneg (Nat.cast_nonneg m)
                (mul_nonneg (mem_Ioi.mp ht).le hw₀_pos.le)) hS0)
          have hmin_le : min (m : ℝ) ((m : ℝ) * (t * ρ w₀) / S t) ≤ m := min_le_left _ _
          refine ⟨mul_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg hS0 m))
            (Real.log_nonneg (by linarith)), ?_⟩
          calc Real.exp (-(t * ρ w₀)) * (S t) ^ m *
                  Real.log (1 + min (m : ℝ) ((m : ℝ) * (t * ρ w₀) / S t))
              ≤ Real.exp (-(ρ w₀ * t)) * 1 * Real.log ((m : ℝ) + 1) := by
                refine mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_one₀ hS0 hS1)
                  (Real.exp_pos _).le |>.trans_eq (by rw [mul_comm t (ρ w₀)]))
                  (Real.log_le_log (by linarith) (by linarith))
                  (Real.log_nonneg (by linarith)) (mul_nonneg (Real.exp_pos _).le zero_le_one)
            _ = Real.log ((m : ℝ) + 1) * Real.exp (-(ρ w₀ * t)) := by ring
        · exact ⟨le_rfl, mul_nonneg (Real.log_nonneg (by linarith)) (Real.exp_pos _).le⟩
      have htail_w₀_int : IntegrableOn (tail_m w₀) (Ioi 0) := by
        refine h_bd_int (tail_m w₀) (htail_meas.comp measurable_prodMk_left) fun t ht ↦ ?_
        dsimp only [tail_m, f_m]
        split_ifs
        · have hS0 := (expSurvive_pos P Q w t).le
          have hS1 := expSurvive_le_one P Q w t
          have hmin_nn : 0 ≤ min (m : ℝ) ((m : ℝ) * (t * ρ w₀) / S t) :=
            le_min (Nat.cast_nonneg m)
              (div_nonneg (mul_nonneg (Nat.cast_nonneg m)
                (mul_nonneg (mem_Ioi.mp ht).le hw₀_pos.le)) hS0)
          have hmin_le : min (m : ℝ) ((m : ℝ) * (t * ρ w₀) / S t) ≤ m := min_le_left _ _
          refine ⟨mul_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg hS0 m))
            (Real.log_nonneg (by linarith)), ?_⟩
          calc Real.exp (-(t * ρ w₀)) * (S t) ^ m *
                  Real.log (1 + min (m : ℝ) ((m : ℝ) * (t * ρ w₀) / S t))
              ≤ Real.exp (-(ρ w₀ * t)) * 1 * Real.log ((m : ℝ) + 1) := by
                refine mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_one₀ hS0 hS1)
                  (Real.exp_pos _).le |>.trans_eq (by rw [mul_comm t (ρ w₀)]))
                  (Real.log_le_log (by linarith) (by linarith))
                  (Real.log_nonneg (by linarith)) (mul_nonneg (Real.exp_pos _).le zero_le_one)
            _ = Real.log ((m : ℝ) + 1) * Real.exp (-(ρ w₀ * t)) := by ring
        · exact ⟨le_rfl, mul_nonneg (Real.log_nonneg (by linarith)) (Real.exp_pos _).le⟩
      have hadd_fn : f_m w₀ = head_m w₀ + tail_m w₀ := by
        ext t; dsimp only [Pi.add_apply, head_m, tail_m]
        by_cases ht : t ≤ t₀
        · simp [ht, not_lt.mpr ht]
        · have hgt : t₀ < t := lt_of_not_ge ht
          simp [ht, hgt]
      rw [hadd_fn, integral_add' hhead_w₀_int htail_w₀_int, mul_add]
    have h_outer_eq :
        ((m : ℝ) + 1) * ∫ w₀ in s_pos, ρ w₀ * ∫ t in Ioi (0 : ℝ), f_m w₀ t ∂volume ∂Q =
        (∫ p, F m p ∂μ_prod) +
          ((m : ℝ) + 1) * ∫ w₀ in s_pos, ρ w₀ * ∫ t in Ioi (0 : ℝ), tail_m w₀ t ∂volume ∂Q := by
      have hcongr : ∫ w₀ in s_pos, ρ w₀ * ∫ t in Ioi (0 : ℝ), f_m w₀ t ∂volume ∂Q =
          ∫ w₀ in s_pos, (ρ w₀ * ∫ t in Ioi (0 : ℝ), head_m w₀ t ∂volume +
            ρ w₀ * ∫ t in Ioi (0 : ℝ), tail_m w₀ t ∂volume) ∂Q :=
        setIntegral_congr_fun hs_pos_meas h_split_w₀
      rw [hcongr, integral_add h_head_intQ h_tail_intQ, mul_add]
      congr 1
      rw [← integral_const_mul, integral_prod _ hF_m_int]
      refine integral_congr_ae (ae_of_all _ fun w₀ ↦ h_head_cov w₀)
    have h_tail_int_le : ∫ w₀ in s_pos, ρ w₀ * ∫ t in Ioi (0 : ℝ), tail_m w₀ t ∂volume ∂Q ≤
        θ ^ m * Real.log ((m : ℝ) + 1) := by
      calc ∫ w₀ in s_pos, ρ w₀ * ∫ t in Ioi (0 : ℝ), tail_m w₀ t ∂volume ∂Q
          ≤ ∫ _w₀ in s_pos, (θ ^ m * Real.log ((m : ℝ) + 1)) ∂Q :=
            setIntegral_mono_on h_tail_intQ (integrable_const _).integrableOn hs_pos_meas
              fun w₀ hw₀ ↦ (h_tail_bd w₀ hw₀).2
        _ = Q.real s_pos * (θ ^ m * Real.log ((m : ℝ) + 1)) := by
            rw [setIntegral_const, smul_eq_mul]
        _ ≤ 1 * (θ ^ m * Real.log ((m : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_right measureReal_le_one
              (mul_nonneg (pow_nonneg hθ_pos.le m) (Real.log_nonneg (by linarith)))
        _ = θ ^ m * Real.log ((m : ℝ) + 1) := one_mul _
    calc ∫ k : Fin N, Real.log ((k : ℝ) + 1) ∂(orcIndexLaw P Q w)
        ≤ ∫ k : Fin (m + 1), Real.log ((k : ℝ) + 1) ∂(orcIndexLaw P Q w) := hmono
      _ ≤ ((m : ℝ) + 1) * ∫ w₀ in s_pos, ρ w₀ *
            ∫ t in Ioi (0 : ℝ), f_m w₀ t ∂volume ∂Q +
          (Q.real {x | ρ x = 0}) ^ (m + 1) * Real.log ((m : ℝ) + 1) := hrace
      _ = (∫ p, F m p ∂μ_prod) +
            ((m : ℝ) + 1) * ∫ w₀ in s_pos, ρ w₀ * ∫ t in Ioi (0 : ℝ), tail_m w₀ t ∂volume ∂Q +
          (Q.real {x | ρ x = 0}) ^ (m + 1) * Real.log ((m : ℝ) + 1) := by rw [h_outer_eq]
      _ ≤ (∫ p, F m p ∂μ_prod) + θ ^ m * ((m : ℝ) + 1) * Real.log ((m : ℝ) + 1) +
          (Q.real {x | ρ x = 0}) ^ (m + 1) * Real.log ((m : ℝ) + 1) := by
          have := mul_le_mul_of_nonneg_left h_tail_int_le hm1_pos.le
          linarith
  have hlim_theta : Filter.Tendsto (fun m : ℕ ↦
      θ ^ m * ((m : ℝ) + 1) * Real.log ((m : ℝ) + 1)) Filter.atTop (nhds 0) := by
    have hpow := (tendsto_pow_succ_mul_sq_atTop hθ_pos.le hθ_lt1).const_mul θ⁻¹
    simp only [mul_zero] at hpow
    refine squeeze_zero (fun m ↦ mul_nonneg (mul_nonneg (pow_nonneg hθ_pos.le m) (by linarith))
      (Real.log_nonneg (by linarith))) (fun m ↦ ?_) hpow
    have hlog_le : Real.log ((m : ℝ) + 1) ≤ (m : ℝ) + 1 := by
      linarith [Real.log_le_sub_one_of_pos (Nat.cast_add_one_pos m)]
    have hsq_le : ((m : ℝ) + 1) * Real.log ((m : ℝ) + 1) ≤ ((m : ℝ) + 1) ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    calc θ ^ m * ((m : ℝ) + 1) * Real.log ((m : ℝ) + 1)
        = θ⁻¹ * (θ ^ (m + 1) * (((m : ℝ) + 1) * Real.log ((m : ℝ) + 1))) := by
          rw [pow_succ]; field_simp [hθ_pos.ne']
      _ ≤ θ⁻¹ * (θ ^ (m + 1) * ((m : ℝ) + 1) ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq_le (pow_nonneg hθ_pos.le _))
            (inv_nonneg.mpr hθ_pos.le)
  have hlim_q0 : Filter.Tendsto (fun m : ℕ ↦
      (Q.real {x | ρ x = 0}) ^ (m + 1) * Real.log ((m : ℝ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_pow_succ_mul_log_atTop measureReal_nonneg hq0_lt1
  have hrhs_tendsto : Filter.Tendsto (fun m : ℕ ↦
      (∫ p, F m p ∂μ_prod) + θ ^ m * ((m : ℝ) + 1) * Real.log ((m : ℝ) + 1) +
        (Q.real {x | ρ x = 0}) ^ (m + 1) * Real.log ((m : ℝ) + 1))
      Filter.atTop (nhds (∫ p, F_lim p ∂μ_prod)) := by
    simpa only [add_zero] using (h_dct.add hlim_theta).add hlim_q0
  rw [← hF_lim_eq]
  exact ge_of_tendsto hrhs_tendsto
    ((Filter.eventually_ge_atTop (max N 1)).mono fun m hm ↦ hstep m hm)

private lemma integral_exp_neg_mul_log_one_add_le {r : ℝ} (hr : 0 ≤ r) :
    ∫ u in Ioi (0 : ℝ), Real.exp (-u) * Real.log (1 + u * r) ∂volume ≤
      max (Real.log r) 0 + 1 := by
  let f : ℝ → ℝ := fun u ↦ Real.exp (-u) * Real.log (1 + u * r)
  let g : ℝ → ℝ := fun u ↦ max (Real.log r) 0 * Real.exp (-u) + u * Real.exp (-u)
  have hg1 : IntegrableOn (fun u : ℝ ↦ Real.exp (-u)) (Ioi 0) := integrableOn_exp_neg_Ioi 0
  have hg2 : IntegrableOn (fun u : ℝ ↦ u * Real.exp (-u)) (Ioi 0) := by
    simpa using integrableOn_mul_exp_neg_mul zero_lt_one
  have hg_int : IntegrableOn g (Ioi 0) := (hg1.const_mul _).add hg2
  have hf_meas : Measurable f := (Real.measurable_exp.comp measurable_neg).mul
    (Real.measurable_log.comp (measurable_const.add (measurable_id.mul_const r)))
  have hpt : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ f u ∧ f u ≤ g u := fun u hu ↦ by
    have hu_pos : 0 < u := mem_Ioi.mp hu
    have hnn : 0 ≤ f u :=
      mul_nonneg (Real.exp_pos _).le (Real.log_nonneg (by nlinarith))
    have hlog1 : Real.log (1 + u) ≤ u := by
      linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + u)]
    have hlog_le : Real.log (1 + u * r) ≤ max (Real.log r) 0 + u :=
      (log_one_add_mul_le hr hu_pos.le).trans (add_le_add le_rfl hlog1)
    refine ⟨hnn, ?_⟩
    calc f u = Real.exp (-u) * Real.log (1 + u * r) := rfl
      _ ≤ Real.exp (-u) * (max (Real.log r) 0 + u) :=
          mul_le_mul_of_nonneg_left hlog_le (Real.exp_pos _).le
      _ = g u := by dsimp [g]; ring
  have hf_int : IntegrableOn f (Ioi 0) := by
    refine hg_int.mono' hf_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    obtain ⟨h0, h1⟩ := hpt u hu
    rwa [Real.norm_eq_abs, abs_of_nonneg h0]
  have hmono : ∫ u in Ioi (0 : ℝ), f u ∂volume ≤ ∫ u in Ioi (0 : ℝ), g u ∂volume :=
    setIntegral_mono_on hf_int hg_int measurableSet_Ioi fun u hu ↦ (hpt u hu).2
  have hg_val : ∫ u in Ioi (0 : ℝ), g u ∂volume = max (Real.log r) 0 + 1 := by
    have he1 : ∫ u in Ioi (0 : ℝ), Real.exp (-u) ∂volume = 1 := integral_exp_neg_Ioi_zero
    have he2 : ∫ u in Ioi (0 : ℝ), u * Real.exp (-u) ∂volume = 1 := by
      have h_eq := TauCeti.Probability.integral_expMeasure_eq_integral_Ioi zero_lt_one
        (fun u : ℝ ↦ u)
      have h_id := TauCeti.Probability.integral_id_expMeasure zero_lt_one
      rw [h_id, inv_one] at h_eq
      rw [h_eq]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
      simp [smul_eq_mul, mul_comm]
    change ∫ u in Ioi (0 : ℝ), (max (Real.log r) 0 * Real.exp (-u) + u * Real.exp (-u)) ∂volume = _
    rw [integral_add (hg1.const_mul _) hg2, integral_const_mul, he1, he2]
    ring
  exact hmono.trans_eq hg_val

private lemma mul_max_log_zero_le_mul_log_add_exp_neg_one {r : ℝ} (hr : 0 ≤ r) :
    r * max (Real.log r) 0 ≤ r * Real.log r + Real.exp (-1) := by
  by_cases hr1 : 1 ≤ r
  · rw [max_eq_left (Real.log_nonneg hr1)]
    linarith [Real.exp_pos (-1)]
  · have hr_lt : r < 1 := lt_of_not_ge hr1
    rw [max_eq_right (Real.log_nonpos hr hr_lt.le), mul_zero]
    rcases eq_or_lt_of_le hr with rfl | hr_pos
    · simp [(Real.exp_pos (-1)).le]
    · have hlog := Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos (-1)) hr_pos)
      rw [Real.log_div (Real.exp_pos (-1)).ne' hr_pos.ne', Real.log_exp] at hlog
      have hmul := mul_le_mul_of_nonneg_left (show -Real.log r ≤ Real.exp (-1) / r by linarith) hr
      rw [mul_div_cancel₀ _ hr_pos.ne'] at hmul
      linarith

/-- **Expected Log-Rank KL Upper Bound (`Theis & Yosri 2022`, Theorem 3.2)**:
for any codebook size $N \ge 1$ and $D_{\mathrm{KL}}(P_{\hat{W}|W=w} \| Q) < \infty$,
$$\mathbb{E}[\log(K_{\mathrm{ORC}} + 1)] \le L_w + 1 + e^{-1}.$$ -/
theorem expectedLogRank_orcIndexLaw_le {N : ℕ} [NeZero N] (P : Kernel W W) [IsMarkovKernel P]
    (Q : Measure W) [IsProbabilityMeasure Q] (w : W) (hkl : klDiv (P w) Q ≠ ⊤) :
    ∫ k : Fin N, Real.log ((k : ℝ) + 1) ∂(orcIndexLaw P Q w) ≤
      pointwiseKL P Q w + (1 + Real.exp (-1)) := by
  obtain ⟨hac, hllr⟩ := InformationTheory.klDiv_ne_top_iff.mp hkl
  have hint1 : Integrable (rnDensity P Q w) Q := by
    simpa using (integrable_mul_rnDensity_iff P Q w hac (g := fun _ ↦ (1 : ℝ))).mpr
      (integrable_const 1)
  have h1 : ∫ x, rnDensity P Q w x ∂Q = 1 := integral_rnDensity P Q w hac
  have hklFun_int : Integrable (fun x ↦ klFun (rnDensity P Q w x)) Q := by
    simp only [rnDensity_def]
    exact (InformationTheory.integrable_klFun_rnDeriv_iff hac).mpr hllr
  have hKL_eq : pointwiseKL P Q w = ∫ x, klFun (rnDensity P Q w x) ∂Q := by
    simp only [pointwiseKL_def, rnDensity_def]
    exact InformationTheory.toReal_klDiv_eq_integral_klFun hac
  have hkl_int : Integrable
      (fun x ↦ rnDensity P Q w x * max (Real.log (rnDensity P Q w x)) 0) Q := by
    have hmeas : Measurable (fun x ↦ rnDensity P Q w x * max (Real.log (rnDensity P Q w x)) 0) :=
      (measurable_rnDensity P Q w).mul
        ((Real.measurable_log.comp (measurable_rnDensity P Q w)).max measurable_const)
    refine (hklFun_int.add hint1).mono' hmeas.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    set r := rnDensity P Q w x
    have hr : 0 ≤ r := rnDensity_nonneg P Q w x
    have hnn : 0 ≤ r * max (Real.log r) 0 := mul_nonneg hr (le_max_right _ _)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    by_cases hr1 : 1 ≤ r
    · rw [max_eq_left (Real.log_nonneg hr1)]
      dsimp only [r, Pi.add_apply]
      rw [klFun_apply]
      linarith
    · have hr_lt : r < 1 := lt_of_not_ge hr1
      rw [max_eq_right (Real.log_nonpos hr hr_lt.le), mul_zero]
      dsimp only [Pi.add_apply]
      exact add_nonneg (klFun_nonneg hr) hr
  have h_expInt := expectedLogRank_orcIndexLaw_le_expIntegral (N := N) P Q w hkl hkl_int
  let I : W → ℝ := fun w₀ ↦
    ∫ u in Ioi (0 : ℝ), Real.exp (-u) * Real.log (1 + u * rnDensity P Q w w₀) ∂volume
  have hI_sm : StronglyMeasurable (fun w₀ ↦ rnDensity P Q w w₀ * I w₀) := by
    have hf_meas : Measurable (fun p : W × ℝ ↦
        Real.exp (-p.2) * Real.log (1 + p.2 * rnDensity P Q w p.1)) :=
      (Real.measurable_exp.comp measurable_snd.neg).mul
        (Real.measurable_log.comp (measurable_const.add
          (measurable_snd.mul ((measurable_rnDensity P Q w).comp measurable_fst))))
    exact (measurable_rnDensity P Q w).stronglyMeasurable.mul
      (hf_meas.stronglyMeasurable.integral_prod_right')
  have h_w_int : Integrable (fun w₀ ↦ rnDensity P Q w w₀ * I w₀) Q := by
    refine (hkl_int.add hint1).mono' hI_sm.aestronglyMeasurable (ae_of_all _ fun w₀ ↦ ?_)
    have hr := rnDensity_nonneg P Q w w₀
    have hI_nn : 0 ≤ I w₀ := setIntegral_nonneg measurableSet_Ioi fun u hu ↦
      mul_nonneg (Real.exp_pos _).le (Real.log_nonneg (by nlinarith [mem_Ioi.mp hu]))
    have hI_le : I w₀ ≤ max (Real.log (rnDensity P Q w w₀)) 0 + 1 :=
      integral_exp_neg_mul_log_one_add_le hr
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hr hI_nn)]
    calc rnDensity P Q w w₀ * I w₀
        ≤ rnDensity P Q w w₀ * (max (Real.log (rnDensity P Q w w₀)) 0 + 1) :=
          mul_le_mul_of_nonneg_left hI_le hr
      _ = rnDensity P Q w w₀ * max (Real.log (rnDensity P Q w w₀)) 0 + rnDensity P Q w w₀ := by ring
  have h_outer_le : ∫ w₀ : W, rnDensity P Q w w₀ * I w₀ ∂Q ≤
      (∫ w₀ : W, rnDensity P Q w w₀ * max (Real.log (rnDensity P Q w w₀)) 0 ∂Q) + 1 := by
    have hmono : ∫ w₀ : W, rnDensity P Q w w₀ * I w₀ ∂Q ≤
        ∫ w₀ : W, (rnDensity P Q w w₀ * max (Real.log (rnDensity P Q w w₀)) 0 +
          rnDensity P Q w w₀) ∂Q :=
      integral_mono h_w_int (hkl_int.add hint1) fun w₀ ↦ by
        have hI_le := integral_exp_neg_mul_log_one_add_le (rnDensity_nonneg P Q w w₀)
        calc rnDensity P Q w w₀ * I w₀
            ≤ rnDensity P Q w w₀ * (max (Real.log (rnDensity P Q w w₀)) 0 + 1) :=
              mul_le_mul_of_nonneg_left hI_le (rnDensity_nonneg P Q w w₀)
          _ = rnDensity P Q w w₀ * max (Real.log (rnDensity P Q w w₀)) 0 +
                rnDensity P Q w w₀ := by ring
    rwa [integral_add hkl_int hint1, h1] at hmono
  have h_rlogr_eq : (fun x : W ↦ rnDensity P Q w x * Real.log (rnDensity P Q w x)) =
      fun x : W ↦ klFun (rnDensity P Q w x) + rnDensity P Q w x - 1 := by
    ext x; rw [klFun_apply]; ring
  have h_rlogr_int : Integrable
      (fun x : W ↦ rnDensity P Q w x * Real.log (rnDensity P Q w x)) Q := by
    rw [h_rlogr_eq]
    exact (hklFun_int.add hint1).sub (integrable_const 1)
  have h_rlogr_val : ∫ x : W, rnDensity P Q w x * Real.log (rnDensity P Q w x) ∂Q =
      pointwiseKL P Q w := by
    have h_kl_add : Integrable (fun x : W ↦ klFun (rnDensity P Q w x) + rnDensity P Q w x) Q :=
      hklFun_int.add hint1
    rw [h_rlogr_eq, integral_sub h_kl_add (integrable_const 1),
      integral_add hklFun_int hint1, ← hKL_eq, h1, integral_const, probReal_univ, smul_eq_mul,
      mul_one]
    ring
  have h_pos_log_le : ∫ w₀ : W, rnDensity P Q w w₀ * max (Real.log (rnDensity P Q w w₀)) 0 ∂Q ≤
      pointwiseKL P Q w + Real.exp (-1) := by
    have h_rhs_int : Integrable
        (fun x : W ↦ rnDensity P Q w x * Real.log (rnDensity P Q w x) + Real.exp (-1)) Q :=
      h_rlogr_int.add (integrable_const (Real.exp (-1)))
    have hmono := integral_mono hkl_int h_rhs_int
      fun w₀ ↦ mul_max_log_zero_le_mul_log_add_exp_neg_one (rnDensity_nonneg P Q w w₀)
    rwa [integral_add h_rlogr_int (integrable_const (Real.exp (-1))), h_rlogr_val,
      integral_const, probReal_univ, smul_eq_mul, one_mul] at hmono
  linarith

end ExpectedLogRankLimit

end Papers.arxiv_2406_08193
