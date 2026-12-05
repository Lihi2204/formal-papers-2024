module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Cirkovic, Tiandong Wang, Daren B. H.
   Cline, "On tail inference in scale-free inhomogeneous random graphs", arXiv:2410.22703,
   https://arxiv.org/abs/2410.22703. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22703.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Papers.arxiv_2410_22703.DegreeConcentration
import Papers.arxiv_2410_22703.RenyiOrderStats
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Weight Quantile Bounds, Degree Concentration, and Consecutive Weight Spacings

Formalizes Lemma 4 (`\label{lem:log}` without `k(n) → ∞`), Lemmas 7 and 9 (`\label{lem:d_conc}`,
`\label{lem:CL_conc}`), and Lemma 5 (`\label{lem:w_repel}`) of Cirkovic, Wang, and Cline
(`arXiv:2410.22703`, Sections 6.2–6.4), plus growth-rate implication helpers.

## Main declarations

`tendsto_k_mul_pow_log_div_n_zero_of_repel_rate`, `tendsto_k_mul_log_div_n_zero_of_repel_rate`,
`eventually_four_mul_k_le_of_log_rate`, `eventually_k_lt_n_of_log_rate`, `lem_log_of_rate`
(Lemma 4), `lem_d_conc` (Lemma 7), `lem_CL_conc` (Lemma 9), `lem_w_repel` (Lemma 5).

## Source correspondence

`InhomogeneousMRV2.tex` (`arXiv:2410.22703`, Sections 6.2–6.4:
`\label{lem:log}`, `\label{sec:space_proof}` `\label{lem:w_repel}`, `\label{sec:conc_proof}`
`\label{lem:d_conc}`, `\label{lem:CL_conc}`).

## Formalization notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2410_22703

/-! ### 1. Growth-Rate Implications and Elementary Inequalities -/

section RateHelpers

private lemma eventually_one_le_log_nat : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log (n : ℝ) :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1

private lemma tendsto_rpow_neg_atTop_of_tendsto_zero {r : ℕ → ℝ}
    (hr_pos : ∀ᶠ n in atTop, 0 < r n) (hr0 : Tendsto r atTop (𝓝 0)) {p : ℝ} (hp : 0 < p) :
    Tendsto (fun n ↦ (r n) ^ (-p)) atTop atTop :=
  ((tendsto_rpow_atTop hp).comp (tendsto_inv_nhdsGT_zero.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hr0 hr_pos))).congr'
    (hr_pos.mono fun n hn ↦ by simp [Real.inv_rpow hn.le, ← Real.rpow_neg hn.le])

/-- Raising `k(n) (log n)^α / n^{1/(4α + 1)} → 0` to the power `4α + 1` implies
`k(n)^{4α + 1} (log n)^α / n → 0`. -/
theorem tendsto_k_mul_pow_log_div_n_zero_of_repel_rate {α : ℝ} (hα : 0 < α) {k : ℕ → ℕ}
    (hk_rate : Tendsto (fun n ↦ (k n : ℝ) * (Real.log n) ^ α / (n : ℝ) ^ ((4 * α + 1)⁻¹))
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ (k n : ℝ) ^ (4 * α + 1) * (Real.log n) ^ α / (n : ℝ)) atTop (𝓝 0) := by
  have hp : 0 < 4 * α + 1 := by linarith
  have hpow : Tendsto (fun n ↦ ((k n : ℝ) * (Real.log n) ^ α / (n : ℝ) ^ ((4 * α + 1)⁻¹)) ^
      (4 * α + 1)) atTop (𝓝 0) := by
    have hcont := (Real.continuousAt_rpow_const 0 (4 * α + 1) (Or.inr hp.le)).tendsto
    rw [Real.zero_rpow hp.ne'] at hcont; exact hcont.comp hk_rate
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ hpow
  filter_upwards [eventually_ge_atTop 1, eventually_one_le_log_nat] with n hn hlog1
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans_le hlog1
  have hlog_le : (Real.log (n : ℝ)) ^ α ≤ (Real.log (n : ℝ)) ^ (α * (4 * α + 1)) :=
    Real.rpow_le_rpow_of_exponent_le hlog1 (le_mul_of_one_le_right hα.le (by linarith))
  rw [Real.div_rpow (by positivity) (by positivity),
    Real.mul_rpow (Nat.cast_nonneg _) (by positivity), ← Real.rpow_mul hlog_pos.le,
    show ((n : ℝ) ^ ((4 * α + 1)⁻¹)) ^ (4 * α + 1) = (n : ℝ) by
      rw [← Real.rpow_mul hn_pos.le, inv_mul_cancel₀ hp.ne', Real.rpow_one]]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hlog_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hn_pos.le

/-- The spacing rate `k(n) (log n)^α / n^{1/(4α + 1)} → 0` implies the concentration rate
`k(n) (log n)^α / n → 0`. -/
theorem tendsto_k_mul_log_div_n_zero_of_repel_rate {α : ℝ} (hα : 0 < α) {k : ℕ → ℕ}
    (hk_rate : Tendsto (fun n ↦ (k n : ℝ) * (Real.log n) ^ α / (n : ℝ) ^ ((4 * α + 1)⁻¹))
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ (k n : ℝ) * (Real.log n) ^ α / (n : ℝ)) atTop (𝓝 0) :=
  squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity)
    ((eventually_ge_atTop 1).mono fun n hn ↦ div_le_div_of_nonneg_left (by positivity)
      (Real.rpow_pos_of_pos (by positivity) _) ((Real.rpow_le_rpow_of_exponent_le
        (by exact_mod_cast hn) (inv_le_one_of_one_le₀ (by linarith))).trans_eq (Real.rpow_one _)))
    hk_rate

/-- If `k(n) (log n)^α / n → 0` with `α > 0`, then `4 * k(n) ≤ n` eventually. -/
theorem eventually_four_mul_k_le_of_log_rate {α : ℝ} (hα : 0 < α) {k : ℕ → ℕ}
    (hk_log : Tendsto (fun n ↦ (k n : ℝ) * (Real.log n) ^ α / (n : ℝ)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, 4 * k n ≤ n := by
  filter_upwards [eventually_ge_atTop 1, eventually_one_le_log_nat,
    hk_log.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with n hn hlog1 hlt
  have hn_pos : (0 : ℝ) < n := by positivity
  exact_mod_cast (by linarith [(div_lt_iff₀ hn_pos).mp ((div_le_div_of_nonneg_right
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (Real.one_le_rpow hlog1 hα.le))
    hn_pos.le).trans_lt hlt)] : 4 * (k n : ℝ) ≤ n)

/-- If `k(n) (log n)^α / n → 0` with `α > 0`, then `k(n) < n` (hence `k(n) + 1 ≤ n`)
eventually. -/
theorem eventually_k_lt_n_of_log_rate {α : ℝ} (hα : 0 < α) {k : ℕ → ℕ}
    (hk_log : Tendsto (fun n ↦ (k n : ℝ) * (Real.log n) ^ α / (n : ℝ)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, k n < n :=
  ((eventually_ge_atTop 1).and (eventually_four_mul_k_le_of_log_rate hα hk_log)).mono
    fun _ ⟨hn, h4k⟩ ↦ by omega

private lemma log_div_le_sum_Icc_inv {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    Real.log ((n : ℝ) / (m : ℝ)) ≤
      ∑ j ∈ Finset.Icc (m - 1) (n - 1), 1 / ((j + 1 : ℕ) : ℝ) := by
  have hm_pos : (0 : ℝ) < m := by positivity
  rw [show Finset.Icc (m - 1) (n - 1) = Finset.Ico (m - 1) n from by ext; simp; omega]
  have htel : ∑ j ∈ Finset.Ico (m - 1) n,
      (Real.log ((j + 2 : ℕ) : ℝ) - Real.log ((j + 1 : ℕ) : ℝ)) =
        Real.log (((n + 1 : ℕ) : ℝ) / (m : ℝ)) := by
    rw [Finset.sum_Ico_eq_sum_range]
    simp_rw [show ∀ t, m - 1 + t + 1 = m + t by intro t; omega,
      show ∀ t, m - 1 + t + 2 = m + (t + 1) by intro t; omega]
    rw [Finset.sum_range_sub (fun t ↦ Real.log ((m + t : ℕ) : ℝ)) (n - (m - 1)),
      show m + (n - (m - 1)) = n + 1 by omega, add_zero, Real.log_div (by positivity) hm_pos.ne']
  refine (Real.log_le_log (div_pos (by exact_mod_cast hm.trans hmn) hm_pos)
    (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ n) hm_pos.le)).trans
    (htel.symm.trans_le (Finset.sum_le_sum fun j _ ↦ ?_))
  have hj_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
  rw [← Real.log_div (by positivity : ((j + 2 : ℕ) : ℝ) ≠ 0) hj_pos.ne',
    show ((j + 2 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ) = 1 + 1 / ((j + 1 : ℕ) : ℝ) by
      push_cast; field_simp [hj_pos.ne']; ring]
  exact (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by ring)

private lemma tailQuantile_pos_of_lowerSpacing {μ : Measure ℝ} {α η t₀ : ℝ}
    (hrv : HasRegularlyVaryingTailQuantile μ α) (hlow : HasLowerQuantileSpacing μ α η t₀) :
    0 < tailQuantile μ t₀ := by
  have ⟨hα, _, hη1, ht₀_pos, hU_low⟩ := hlow
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp hrv.2.eventually_pos
  have hUtx := hT₁ (t₀ * max 1 (T₁ / t₀)) ((div_le_iff₀' ht₀_pos).mp (le_max_right _ _))
  by_contra! hle0
  have hpos_lhs : 0 < (1 - η) * (max 1 (T₁ / t₀)) ^ α⁻¹ + η := by
    linarith [mul_pos (sub_pos.mpr hη1)
      (Real.rpow_pos_of_pos (zero_lt_one.trans_le (le_max_left 1 (T₁ / t₀))) α⁻¹)]
  exact not_lt_of_ge (div_nonpos_of_nonneg_of_nonpos hUtx.le hle0)
    (hpos_lhs.trans_le (hU_low t₀ le_rfl (max 1 (T₁ / t₀)) (le_max_left _ _)))

private lemma coeff_rpow_le_tailQuantile {μ : Measure ℝ} {α η t₀ x : ℝ}
    (hrv : HasRegularlyVaryingTailQuantile μ α) (hlow : HasLowerQuantileSpacing μ α η t₀)
    (hx : t₀ ≤ x) :
    (1 - η) * t₀ ^ (-α⁻¹) * tailQuantile μ t₀ * x ^ α⁻¹ ≤ tailQuantile μ x := by
  have ⟨hα, _⟩ := hrv; have ⟨_, _, hη1, ht₀_pos, hU_low⟩ := hlow
  have hUt₀_pos := tailQuantile_pos_of_lowerSpacing hrv hlow
  have h_low := hU_low t₀ le_rfl (x / t₀) ((one_le_div ht₀_pos).mpr hx)
  rw [mul_div_cancel₀ _ ht₀_pos.ne'] at h_low
  have h_rpow : (x / t₀) ^ α⁻¹ = t₀ ^ (-α⁻¹) * x ^ α⁻¹ := by
    rw [div_eq_mul_inv, Real.mul_rpow (ht₀_pos.le.trans hx) (inv_nonneg.mpr ht₀_pos.le),
      Real.inv_rpow ht₀_pos.le, ← Real.rpow_neg ht₀_pos.le, mul_comm]
  have h1 := (mul_le_mul_of_nonneg_right (by linarith :
    (1 - η) * (x / t₀) ^ α⁻¹ ≤ (1 - η) * (x / t₀) ^ α⁻¹ + η) hUt₀_pos.le).trans
    ((le_div_iff₀ hUt₀_pos).mp h_low)
  rw [h_rpow] at h1; exact (le_of_eq (by ring)).trans h1

private lemma one_sub_one_sub_rpow_le {m p : ℝ} (hm0 : 0 ≤ m) (hm1 : m < 1) (hp0 : 0 ≤ p) :
    1 - (1 - m) ^ p ≤ max p 1 * m := by
  rcases le_or_gt p 1 with hp1 | hp1
  · have := (Real.rpow_one (1 - m)).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_ge (sub_pos.mpr hm1) (by linarith) hp1)
    nlinarith [le_max_right p 1]
  · rcases hm0.eq_or_lt with rfl | hm_pos
    · simp
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t ↦ (1 - t) ^ p) _ hm_pos
        ((continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr hp0).continuousOn
        (fun t _ ↦ ((hasDerivAt_id t).const_sub 1).rpow_const (Or.inr hp1.le))
      have hrpow_le1 : (1 - c) ^ (p - 1) ≤ 1 :=
        Real.rpow_le_one (by linarith [hc.2, hm1]) (by linarith [hc.1]) (by linarith)
      dsimp only [id_eq] at hslope; rw [sub_zero, Real.one_rpow, sub_zero] at hslope
      have hmul := (le_div_iff₀ hm_pos).mp (by rw [← hslope]; nlinarith [hp1] :
        -p ≤ ((1 - m) ^ p - 1) / m)
      nlinarith [le_max_left p 1]

end RateHelpers

/-! ### 2. Unconditional Lemma 4 and Concentration Lemmas 7 and 9 -/

section UnconditionalConcentration

/-- **Lemma 4 (`\label{lem:log}`, rate-only hypothesis)**: under regular variation
(`\eqref{eq:rv}`) and lower quantile spacing (`\eqref{eq:Ulower}`), `1 ≤ k(n)` eventually and
`k(n) (log n)^α / n → 0` imply `ℙ(W_{(k(n))}(n) > L log n) → 1` for every `L > 0`. -/
theorem lem_log_of_rate {μ : Measure ℝ} [IsProbabilityMeasure μ] (hpos : μ (Set.Iic 0) = 0)
    (hcont : Continuous (cdf μ)) {α η t₀ : ℝ} (hrv : HasRegularlyVaryingTailQuantile μ α)
    (hlow : HasLowerQuantileSpacing μ α η t₀) {L : ℝ} (hL : 0 < L) {k : ℕ → ℕ}
    (hk_pos : ∀ᶠ n in atTop, 1 ≤ k n)
    (hk_log : Tendsto (fun n : ℕ ↦ (k n : ℝ) * (Real.log (n : ℝ)) ^ α / (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ μ).real {w | ∀ (hk : k n - 1 < n),
      L * Real.log (n : ℝ) < decreasingOrderStat n w ⟨k n - 1, hk⟩}) atTop (𝓝 1) := by
  have ⟨hα, _⟩ := hrv; have ⟨_, _, hη1, ht₀_pos, _⟩ := hlow
  have hUt₀_pos := tailQuantile_pos_of_lowerSpacing hrv hlow
  have hk_lt_n : ∀ᶠ n in atTop, k n < n := eventually_k_lt_n_of_log_rate hα hk_log
  let r : ℕ → ℝ := fun n ↦ (k n : ℝ) * (Real.log (n : ℝ)) ^ α / (n : ℝ)
  let c : ℕ → ℝ := fun n ↦ (r n) ^ (-(1 / 2 : ℝ))
  let t : ℕ → ℝ := fun n ↦ ((n : ℝ) / (k n : ℝ)) / c n
  have hr_pos : ∀ᶠ n in atTop, 0 < r n :=
    (hk_pos.and (hk_lt_n.and eventually_one_le_log_nat)).mono fun n ⟨hk1, hkn, hlog1⟩ ↦
      div_pos (mul_pos (by exact_mod_cast hk1) (Real.rpow_pos_of_pos (zero_lt_one.trans_le hlog1)
        α)) (by exact_mod_cast Nat.zero_lt_of_lt (hk1.trans_lt hkn))
  have hc_top : Tendsto c atTop atTop :=
    tendsto_rpow_neg_atTop_of_tendsto_zero hr_pos hk_log (by norm_num)
  have ht_eq_ev : ∀ᶠ n in atTop, t n = (r n) ^ (-(1 / 2 : ℝ)) * (Real.log (n : ℝ)) ^ α :=
    (hk_pos.and (hk_lt_n.and (hr_pos.and eventually_one_le_log_nat))).mono fun
      n ⟨hk1, hkn, hrn, hlog1⟩ ↦ by
      have hk_r : (0 : ℝ) < k n := by exact_mod_cast hk1
      have hn_r : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt (hk1.trans_lt hkn)
      dsimp only [t, c]
      rw [show (n : ℝ) / (k n : ℝ) = (Real.log (n : ℝ)) ^ α * (r n) ^ (-1 : ℝ) by
          rw [Real.rpow_neg_one]; dsimp only [r]
          field_simp [hk_r.ne', hn_r.ne',
            (Real.rpow_pos_of_pos (zero_lt_one.trans_le hlog1) α).ne'],
        div_eq_mul_inv, ← Real.rpow_neg_one ((r n) ^ _), ← Real.rpow_mul hrn.le, mul_assoc,
        ← Real.rpow_add hrn]; norm_num [mul_comm]
  have ht_top : Tendsto t atTop atTop := tendsto_atTop_mono' atTop
    ((ht_eq_ev.and (hr_pos.and eventually_one_le_log_nat)).mono fun n ⟨htn, hrn, hlog1⟩ ↦ by
      rw [htn]; exact le_mul_of_one_le_right (Real.rpow_nonneg hrn.le _)
        (Real.one_le_rpow hlog1 hα.le)) hc_top
  let coeff : ℝ := (1 - η) * t₀ ^ (-α⁻¹) * tailQuantile μ t₀
  have hr_pow_top : Tendsto (fun n ↦ (coeff / L) * (r n) ^ (-(2 * α)⁻¹)) atTop atTop :=
    Tendsto.const_mul_atTop (div_pos (mul_pos (mul_pos (sub_pos.mpr hη1) (by positivity))
      hUt₀_pos) hL) (tendsto_rpow_neg_atTop_of_tendsto_zero hr_pos hk_log
      (inv_pos.mpr (by linarith)))
  let S : ℕ → ℝ := fun n ↦ ∑ j ∈ Finset.Icc (k n - 1) (n - 1), 1 / ((j + 1 : ℕ) : ℝ)
  let ε : ℕ → ℝ := fun n ↦ S n - Real.log (t n)
  have hε_top : Tendsto ε atTop atTop := tendsto_atTop_mono' atTop
    ((hk_pos.and (hk_lt_n.and hr_pos)).mono fun n ⟨hk1, hkn, hrn⟩ ↦ by
      have hk_r : (0 : ℝ) < k n := by exact_mod_cast hk1
      have hn_r : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt (hk1.trans_lt hkn)
      have hlog_c : Real.log (c n) = Real.log ((n : ℝ) / (k n : ℝ)) - Real.log (t n) := by
        rw [← Real.log_div (div_pos hn_r hk_r).ne' (div_pos (div_pos hn_r hk_r)
          (Real.rpow_pos_of_pos hrn _)).ne']
        congr 1; dsimp only [c]; field_simp [hk_r.ne', hn_r.ne', (Real.rpow_pos_of_pos hrn _).ne']
      dsimp only [ε, S, Function.comp_apply]; linarith [log_div_le_sum_Icc_inv hk1 hkn.le])
    (Real.tendsto_log_atTop.comp hc_top)
  let bad (n : ℕ) : Set (Fin n → ℝ) :=
    {w | ∀ (hk : k n - 1 < n), L * Real.log (n : ℝ) < decreasingOrderStat n w ⟨k n - 1, hk⟩}ᶜ
  have hbad_zero : Tendsto (fun n ↦ (Measure.pi fun _ : Fin n ↦ μ).real (bad n)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ (by
      simpa using (tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg
        (by norm_num : -(1 / 4 : ℝ) < 0) hε_top)).const_mul 2)
    filter_upwards [hk_pos, hk_lt_n, eventually_one_le_log_nat, hr_pos, ht_eq_ev,
      ht_top.eventually_ge_atTop t₀, hr_pow_top.eventually_gt_atTop 1,
      hε_top.eventually_gt_atTop (Real.pi ^ 2 / 3)] with
      n hk1 hkn hlog1 hrn htn ht_ge hcoeff_gt hε_pi
    have hlog_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans_le hlog1
    have hU_gt : L * Real.log (n : ℝ) < tailQuantile μ (t n) := by
      have h_ge := coeff_rpow_le_tailQuantile hrv hlow ht_ge
      rw [show (t n) ^ α⁻¹ = (r n) ^ (-(2 * α)⁻¹) * Real.log (n : ℝ) by
          rw [htn, Real.mul_rpow (Real.rpow_nonneg hrn.le _) (Real.rpow_nonneg hlog_pos.le _),
            ← Real.rpow_mul hrn.le, ← Real.rpow_mul hlog_pos.le, mul_inv_cancel₀ hα.ne',
            Real.rpow_one, show -(1 / 2 : ℝ) * α⁻¹ = -(2 * α)⁻¹ by field_simp [hα.ne']],
        ← mul_assoc] at h_ge
      exact (mul_lt_mul_of_pos_right ((one_lt_div hL).mp (by
        linarith [mul_div_right_comm coeff ((r n) ^ (-(2 * α)⁻¹)) L])) hlog_pos).trans_le h_ge
    let i : Fin n := ⟨k n - 1, by omega⟩
    have hsub : bad n ⊆ {w | decreasingOrderStat n w i <
        tailQuantile μ (Real.exp (S n - ε n))} := fun w hw ↦ by
      simp only [bad, mem_compl_iff, mem_ofPred_eq, not_forall, not_lt] at hw ⊢
      rw [show Real.exp (S n - ε n) = t n by
        dsimp only [ε]; rw [sub_sub_cancel, Real.exp_log (ht₀_pos.trans_le ht_ge)]]
      exact hw.2.trans_lt hU_gt
    refine ((measureReal_mono (h₂ := measure_ne_top _ _) hsub).trans (lem_bounds_lower hpos
      hcont n i ((two_mul_idx_mul_sum_inv_sq_le_pi_sq_div_three n i).trans_lt hε_pi))).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)
    have : (1 : ℝ) ≤ ((i.val + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos i.val
    nlinarith [(by positivity : (0 : ℝ) ≤ Real.pi ^ 2 / 3).trans hε_pi.le]
  refine ((sub_zero (1 : ℝ)) ▸ tendsto_const_nhds.sub hbad_zero).congr'
    (hk_lt_n.mono fun n _ ↦ ?_)
  let _ := Measure.pi.instIsProbabilityMeasure (fun _ : Fin n ↦ μ); dsimp only [bad]
  rw [probReal_compl_eq_one_sub ((Set.ofPred_forall _).symm ▸ MeasurableSet.iInter fun hk ↦
    measurableSet_lt measurable_const (measurable_decreasingOrderStat n ⟨k n - 1, hk⟩))]; ring

/-- **Lemma 7 (`\label{lem:d_conc}`)**: under regular variation (`\eqref{eq:rv}`), lower
quantile spacing (`\eqref{eq:Ulower}`), `1 ≤ k(n)` eventually, and `k(n) (log n)^α / n → 0`,
`|D_i(n) - W_{(i)}(n)| < √(5 log(n) W_{(i)}(n))` for all `i < k(n)` w.h.p. (Norros-Reittu). -/
theorem lem_d_conc {μ : Measure ℝ} [IsProbabilityMeasure μ] (hpos : μ (Set.Iic 0) = 0)
    (hcont : Continuous (cdf μ)) {α η t₀ : ℝ} (hrv : HasRegularlyVaryingTailQuantile μ α)
    (hlow : HasLowerQuantileSpacing μ α η t₀) {k : ℕ → ℕ} (hk_pos : ∀ᶠ n in atTop, 1 ≤ k n)
    (hk_rate : Tendsto (fun n ↦ (k n : ℝ) * (Real.log n) ^ α / (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (orderedNorrosReittuMeasure μ n).real
      {p | ∀ i : Fin n, i.val < k n → |(adjDegree n p.2 i : ℝ) - decreasingOrderStat n p.1 i| <
        Real.sqrt (5 * Real.log n * decreasingOrderStat n p.1 i)}) atTop (𝓝 1) :=
  lem_d_conc_of_log μ hpos hrv.1 hk_pos ((eventually_k_lt_n_of_log_rate hrv.1 hk_rate).mono fun
    _ h ↦ h.le) hk_rate (lem_log_of_rate hpos hcont hrv hlow (by norm_num) hk_pos hk_rate)

/-- **Lemma 9 (`\label{lem:CL_conc}`)**: under regular variation (`\eqref{eq:rv}`) with `α > 2`,
lower quantile spacing (`\eqref{eq:Ulower}`), `1 ≤ k(n)` eventually, and `k(n) (log n)^α / n → 0`,
`|D_i(n) - W_{(i)}(n)| < √(3 log(n) W_{(i)}(n))` for all `i < k(n)` w.h.p. (Chung-Lu). -/
theorem lem_CL_conc {μ : Measure ℝ} [IsProbabilityMeasure μ] (hpos : μ (Set.Iic 0) = 0)
    (hcont : Continuous (cdf μ)) {α η t₀ : ℝ} (hα : 2 < α)
    (hrv : HasRegularlyVaryingTailQuantile μ α) (hlow : HasLowerQuantileSpacing μ α η t₀)
    {k : ℕ → ℕ} (hk_pos : ∀ᶠ n in atTop, 1 ≤ k n)
    (hk_rate : Tendsto (fun n ↦ (k n : ℝ) * (Real.log n) ^ α / (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (orderedChungLuMeasure μ n).real
      {p | ∀ i : Fin n, i.val < k n → |(adjDegree n p.2 i : ℝ) - decreasingOrderStat n p.1 i| <
        Real.sqrt (3 * Real.log n * decreasingOrderStat n p.1 i)}) atTop (𝓝 1) :=
  lem_CL_conc_of_log μ hpos hα hrv hk_pos ((eventually_k_lt_n_of_log_rate hrv.1 hk_rate).mono fun
    _ h ↦ h.le) hk_rate (lem_log_of_rate hpos hcont hrv hlow (by norm_num) hk_pos hk_rate)

end UnconditionalConcentration

/-! ### 3. Consecutive Weight Repulsion (Lemma 5) -/

section WeightRepulsion

private lemma two_mul_sqrt_div_mul {c L U : ℝ} (hc : 0 < c) (hL : 0 ≤ L) (hU : 0 < U) :
    2 * Real.sqrt (L * U) / (c * U) = (2 / c) * Real.sqrt (L / U) := by
  rw [Real.sqrt_mul hL, Real.sqrt_div hL,
    show c * U = c * (Real.sqrt U * Real.sqrt U) by rw [Real.mul_self_sqrt hU.le]]
  field_simp [hc.ne', (Real.sqrt_pos.mpr hU).ne']

private lemma measurable_tailQuantile_exp_renyi (μ : Measure ℝ) (n : ℕ) :
    Measurable (fun e : Fin n → ℝ ↦ fun j : Fin n ↦
      tailQuantile μ (Real.exp (renyiExpOrderStat n e j))) :=
  measurable_pi_iff.mpr fun j ↦ ((Measure.measurable_quantile μ).comp
    (measurable_const.sub (measurable_const.div Real.measurable_exp))).comp
    ((measurable_pi_apply j).comp (measurable_renyiExpOrderStat n))

private lemma lowerQuantileSpacing_sub_ge {μ : Measure ℝ} {α η t₀ : ℝ}
    (hlow : HasLowerQuantileSpacing μ α η t₀) {t x : ℝ} (ht : t₀ ≤ t) (hx : 1 ≤ x)
    (hUt_pos : 0 < tailQuantile μ t) :
    (1 - η) * tailQuantile μ (t * x) * (1 - x ^ (-α⁻¹)) ≤
      tailQuantile μ (t * x) - tailQuantile μ t := by
  have ⟨hα, hη0, hη1, _, hU_low⟩ := hlow; let y : ℝ := x ^ α⁻¹
  have hy_pos : 0 < y := zero_lt_one.trans_le (Real.one_le_rpow hx (inv_pos.mpr hα).le)
  have hprod_ge1 : 1 ≤ ((1 - η) * y + η) * (η + (1 - η) * y⁻¹) := by
    have : ((1 - η) * y + η) * (η + (1 - η) * y⁻¹) - 1 = η * (1 - η) * (y - 1) ^ 2 / y := by
      field_simp [hy_pos.ne']; ring
    linarith [div_nonneg (mul_nonneg (mul_nonneg hη0 (sub_nonneg.mpr hη1.le))
      (sq_nonneg (y - 1))) hy_pos.le]
  have h2 := mul_le_mul_of_nonneg_left
    (hprod_ge1.trans (mul_le_mul_of_nonneg_right (hU_low t ht x hx) (by positivity))) hUt_pos.le
  rw [mul_one, ← mul_assoc, mul_div_cancel₀ _ hUt_pos.ne'] at h2
  rw [Real.rpow_neg (zero_lt_one.trans_le hx).le]; linarith

private lemma renyiExpOrderStat_tail_prob_le (n : ℕ) (i : Fin n) {t : ℝ}
    (hε : Real.pi ^ 2 / 3 <
      (∑ j ∈ Finset.Icc i.val (n - 1), 1 / ((j + 1 : ℕ) : ℝ)) - t) :
    (Measure.pi fun _ : Fin n ↦ ProbabilityTheory.expMeasure 1).real
        {e | renyiExpOrderStat n e i < t} ≤
      2 * Real.exp (-(((i.val + 1 : ℕ) : ℝ) / 4) *
        ((∑ j ∈ Finset.Icc i.val (n - 1), 1 / ((j + 1 : ℕ) : ℝ)) - t)) := by
  let _ := isProbabilityMeasure_expMeasure one_pos
  let S : ℝ := ∑ j ∈ Finset.Icc i.val (n - 1), 1 / ((j + 1 : ℕ) : ℝ)
  refine (measureReal_mono (h₂ := measure_ne_top _ _) (fun e he ↦ ?_)).trans
    (lem_conc_exp_of_pi_sq_div_three_lt n i hε)
  simp only [mem_ofPred_eq] at he ⊢
  rw [show ∑ j ∈ Finset.Icc i.val (n - 1), ((if hj : j < n then e ⟨j, hj⟩ else 0) - 1) /
      ((j + 1 : ℕ) : ℝ) = renyiExpOrderStat n e i - S by
    simp only [renyiExpOrderStat_apply, S, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  exact (by linarith : S - t ≤ -(renyiExpOrderStat n e i - S)).trans (neg_le_abs _)

private lemma probReal_pi_exp_eval_sub_le (n : ℕ) (i : Fin n) {α m : ℝ} (hα : 0 < α)
    (hm0 : 0 ≤ m) (hm1 : m < 1) :
    (Measure.pi fun _ : Fin n ↦ ProbabilityTheory.expMeasure 1).real
        {e | 1 - Real.exp (-e i / (α * ((i.val + 1 : ℕ) : ℝ))) ≤ m} ≤
      max (α * ((i.val + 1 : ℕ) : ℝ)) 1 * m := by
  let _ := isProbabilityMeasure_expMeasure one_pos
  let p : ℝ := α * ((i.val + 1 : ℕ) : ℝ); have hp_pos : 0 < p := by positivity
  let c : ℝ := -p * Real.log (1 - m); have hm_pos : 0 < 1 - m := sub_pos.mpr hm1
  have hset : {e : Fin n → ℝ | 1 - Real.exp (-e i / p) ≤ m} = {e | e i ≤ c} := by
    ext e; simp only [mem_ofPred_eq]; constructor <;> intro h
    · have h2 := (le_div_iff₀ hp_pos).mp ((Real.log_le_log_iff hm_pos
        (Real.exp_pos _)).mpr (sub_le_comm.mp h) |>.trans_eq (Real.log_exp _))
      dsimp only [c]; linarith only [h2, mul_comm (Real.log (1 - m)) p]
    · have h1 : Real.log (1 - m) ≤ -e i / p := (le_div_iff₀ hp_pos).mpr
        (by dsimp only [c] at h; linarith only [h, mul_comm (Real.log (1 - m)) p])
      exact sub_le_comm.mp ((Real.exp_log hm_pos).symm.trans_le (Real.exp_le_exp.mpr h1))
  rw [hset, (measurePreserving_eval (fun _ : Fin n ↦ ProbabilityTheory.expMeasure 1) i
    ).hasLaw.measureReal_eq measurableSet_Iic, show {x : ℝ | x ≤ c} = (Set.Ioi c)ᶜ from by
      ext; simp, probReal_compl_eq_one_sub measurableSet_Ioi,
    TauCeti.Probability.measureReal_Ioi_expMeasure one_pos c,
    show (if 0 ≤ c then Real.exp (-(1 * c)) else 1) = Real.exp (-c) by
      simp [show 0 ≤ c from mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hp_pos.le)
        (Real.log_nonpos hm_pos.le (by linarith only [hm0]))],
    show Real.exp (-c) = (1 - m) ^ p by
      rw [show -c = Real.log (1 - m) * p by dsimp only [c]; ring, Real.rpow_def_of_pos hm_pos]]
  exact one_sub_one_sub_rpow_le hm0 hm1 hp_pos.le

private lemma sum_range_rpow_geom_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (N : ℕ) :
    ∑ m ∈ Finset.range N, q ^ (m + 1) ≤ q / (1 - q) := by
  have hmul : (1 - q) * ∑ m ∈ Finset.range N, q ^ m = 1 - q ^ N := by
    induction N with | zero => simp | succ N ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
  simpa [pow_succ', ← Finset.mul_sum] using (mul_le_mul_of_nonneg_left ((le_div_iff₀
    (sub_pos.mpr hq1)).mpr (by rw [mul_comm, hmul]; linarith [pow_nonneg hq0 N])) hq0).trans_eq
    (by ring : q * (1 / (1 - q)) = q / (1 - q))

private lemma renyiExpOrderStat_succ_diff {n : ℕ} (e : Fin n → ℝ) (i : Fin n)
    (hi : i.val + 1 < n) : renyiExpOrderStat n e i =
      e i / ((i.val + 1 : ℕ) : ℝ) + renyiExpOrderStat n e ⟨i.val + 1, hi⟩ := by
  simp only [renyiExpOrderStat_apply]
  rw [show Finset.Icc i.val (n - 1) = insert i.val (Finset.Icc (i.val + 1) (n - 1)) from by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.sum_insert (by simp)]
  simp [i.isLt]

private lemma renyiExpOrderStat_antitone_of_pos {n : ℕ} {e : Fin n → ℝ}
    (he : ∀ j : Fin n, 0 < e j) : Antitone (renyiExpOrderStat n e) := fun a b hab ↦ by
  simp only [renyiExpOrderStat_apply]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ Finset.mem_Icc.mpr
    ⟨(Fin.le_def.mp hab).trans (Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2⟩)
    (fun j _ _ ↦ ?_)
  by_cases hj : j < n
  · simpa [hj] using div_nonneg (he ⟨j, hj⟩).le (by positivity)
  · simp only [hj, ↓reduceDIte, zero_div, le_refl]

private lemma prob_tail_renyi_zero {α : ℝ} (hα : 0 < α) {k : ℕ → ℕ}
    (hk_pos : ∀ᶠ n in atTop, 1 ≤ k n)
    (hk_log_rate : Tendsto (fun n ↦ (k n : ℝ) * (Real.log n) ^ α / (n : ℝ)) atTop (𝓝 0))
    (t₁ : ℝ) :
    Tendsto (fun n ↦ (Measure.pi fun _ : Fin n ↦ ProbabilityTheory.expMeasure 1).real
      {e | ¬((∀ j : Fin n, 0 < e j) ∧
        ∀ hk : k n < n, Real.log t₁ ≤ renyiExpOrderStat n e ⟨k n, hk⟩)}) atTop (𝓝 0) := by
  let _ := isProbabilityMeasure_expMeasure one_pos
  have hk_lt_n : ∀ᶠ n in atTop, k n < n := eventually_k_lt_n_of_log_rate hα hk_log_rate
  have h_kn_n : Tendsto (fun n : ℕ ↦ ((k n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 0) := by
    simpa [add_div] using (squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity)
      (eventually_one_le_log_nat.mono fun n hlog1 ↦ div_le_div_of_nonneg_right
        (le_mul_of_one_le_right (Nat.cast_nonneg _) (Real.one_le_rpow hlog1 hα.le))
        (Nat.cast_nonneg _)) hk_log_rate).add
      (tendsto_const_nhds (x := (1 : ℝ)).div_atTop tendsto_natCast_atTop_atTop)
  have h_nk_top : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((k n : ℝ) + 1)) atTop atTop :=
    (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      h_kn_n ((eventually_ge_atTop 1).mono fun n hn ↦
        div_pos (by positivity) (by exact_mod_cast hn)))).congr fun _ ↦ inv_div _ _
  let ε_k : ℕ → ℝ := fun n ↦
    (∑ j ∈ Finset.Icc (k n) (n - 1), 1 / ((j + 1 : ℕ) : ℝ)) - Real.log t₁
  have hε_k_top : Tendsto ε_k atTop atTop := tendsto_atTop_mono' atTop
    (hk_lt_n.mono fun n hkn ↦ by
      have hlog_le := log_div_le_sum_Icc_inv (m := k n + 1) (n := n) (by omega) hkn
      rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at hlog_le
      dsimp only [ε_k, Function.comp_apply]; linarith)
    (tendsto_atTop_add_const_right _ (-Real.log t₁) (Real.tendsto_log_atTop.comp h_nk_top))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ (by
    simpa using (tendsto_exp_atBot.comp
      (Tendsto.const_mul_atTop_of_neg (by norm_num : -(1 / 4 : ℝ) < 0) hε_k_top)).const_mul 2)
  filter_upwards [hk_pos, hk_lt_n, hε_k_top.eventually_gt_atTop (Real.pi ^ 2 / 3)] with
    n hk1 hkn hε_pi
  let P_exp := Measure.pi fun _ : Fin n ↦ ProbabilityTheory.expMeasure 1
  have hpos_ae : P_exp.real {e : Fin n → ℝ | ¬∀ j : Fin n, 0 < e j} = 0 := by
    rw [measureReal_eq_zero_iff]; exact ae_iff.mp (ae_all_iff.mpr fun j ↦ (measurePreserving_eval
      (fun _ : Fin n ↦ ProbabilityTheory.expMeasure 1) j).quasiMeasurePreserving.ae
      (TauCeti.Probability.ae_pos_expMeasure 1))
  have hsub : {e : Fin n → ℝ | ¬((∀ j : Fin n, 0 < e j) ∧
        ∀ hk : k n < n, Real.log t₁ ≤ renyiExpOrderStat n e ⟨k n, hk⟩)} ⊆
      {e : Fin n → ℝ | ¬∀ j : Fin n, 0 < e j} ∪
        {e : Fin n → ℝ | renyiExpOrderStat n e ⟨k n, hkn⟩ < Real.log t₁} := fun e he ↦ by
    simp only [mem_ofPred_eq, mem_union, not_and] at he ⊢
    by_cases h0 : ∀ j : Fin n, 0 < e j
    · right; exact not_le.mp (not_forall.mp (he h0)).2
    · exact Or.inl h0
  refine (((measureReal_mono (h₂ := measure_ne_top _ _) hsub).trans
    ((measureReal_union_le _ _).trans_eq (by rw [hpos_ae, zero_add]))).trans
    (renyiExpOrderStat_tail_prob_le n ⟨k n, hkn⟩ hε_pi)).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)
  have : (1 : ℝ) ≤ ((k n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (k n)
  dsimp only [ε_k]; nlinarith [(by positivity : (0 : ℝ) ≤ Real.pi ^ 2 / 3).trans hε_pi.le]

private lemma prob_repel_geom_and_rpow_zero {μ : Measure ℝ} {α η t₀ : ℝ}
    (hrv : HasRegularlyVaryingTailQuantile μ α) (hlow : HasLowerQuantileSpacing μ α η t₀)
    {k : ℕ → ℕ} (hk_top : Tendsto k atTop atTop)
    (hk_rate : Tendsto (fun n ↦ (k n : ℝ) * (Real.log n) ^ α / (n : ℝ) ^ ((4 * α + 1)⁻¹))
      atTop (𝓝 0)) :
    let b : ℕ → ℝ := fun n ↦ (n : ℝ) / ((k n : ℝ) ^ (4 * α + 1) * (Real.log n) ^ α)
    let a : ℕ → ℝ := fun n ↦ Real.sqrt (b n)
    let m_top : ℕ → ℝ := fun n ↦
      (2 / (1 - η)) * Real.sqrt (5 * Real.log n / tailQuantile μ ((n : ℝ) / (a n * (k n : ℝ))))
    Tendsto a atTop atTop ∧ Tendsto (fun n : ℕ ↦ (n : ℝ) / (a n * (k n : ℝ))) atTop atTop ∧
    Tendsto m_top atTop (𝓝 0) ∧
    Tendsto (fun n ↦ (k n : ℝ) * (1 + α * (k n : ℝ)) * m_top n) atTop (𝓝 0) := by
  intro b a m_top
  have ⟨hα, _⟩ := hrv; have ⟨_, _, hη1, ht₀_pos, _⟩ := hlow
  have hUt₀_pos := tailQuantile_pos_of_lowerSpacing hrv hlow
  have hk_pow := tendsto_k_mul_pow_log_div_n_zero_of_repel_rate hα hk_rate
  have hk_pos : ∀ᶠ n in atTop, 1 ≤ k n := hk_top.eventually_ge_atTop 1
  have hk_lt_n : ∀ᶠ n in atTop, k n < n :=
    eventually_k_lt_n_of_log_rate hα (tendsto_k_mul_log_div_n_zero_of_repel_rate hα hk_rate)
  have hb_top : Tendsto b atTop atTop := (tendsto_inv_nhdsGT_zero.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hk_pow
      ((hk_pos.and (hk_lt_n.and eventually_one_le_log_nat)).mono fun n ⟨hk1, hkn, hlog1⟩ ↦
        div_pos (mul_pos (Real.rpow_pos_of_pos (by exact_mod_cast hk1) _)
          (Real.rpow_pos_of_pos (zero_lt_one.trans_le hlog1) α))
          (by exact_mod_cast Nat.zero_lt_of_lt (hk1.trans_lt hkn))))).congr fun n ↦ by
    dsimp only [b, Function.comp_apply]; rw [inv_div]
  have ha_top : Tendsto a atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hb_top).congr fun n ↦ by
      dsimp only [a, Function.comp_apply]; rw [Real.sqrt_eq_rpow]
  have hw_top : Tendsto (fun n : ℕ ↦ (n : ℝ) / (a n * (k n : ℝ))) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ ha_top
    filter_upwards [hk_pos, hk_lt_n, eventually_one_le_log_nat,
      hb_top.eventually_gt_atTop 0] with n hk1 hkn hlog1 hb0
    have hk0 : (0 : ℝ) < k n := by exact_mod_cast hk1
    have ha_pos : 0 < a n := Real.sqrt_pos.mpr hb0
    have ha_sq : a n * a n = b n := Real.mul_self_sqrt hb0.le
    rw [show (n : ℝ) / (a n * (k n : ℝ)) =
        a n * ((k n : ℝ) ^ (4 * α) * (Real.log (n : ℝ)) ^ α) by
      rw [show (n : ℝ) / (a n * (k n : ℝ)) = (n : ℝ) * a n / (b n * (k n : ℝ)) by
        rw [← ha_sq]; field_simp [ha_pos.ne']]
      dsimp only [b]; rw [Real.rpow_add hk0, Real.rpow_one]
      field_simp [(by exact_mod_cast Nat.zero_lt_of_lt (hk1.trans_lt hkn) : (0 : ℝ) < n).ne',
        hk0.ne', (Real.rpow_pos_of_pos (zero_lt_one.trans_le hlog1) α).ne']]
    exact le_mul_of_one_le_right ha_pos.le (one_le_mul_of_one_le_of_one_le
      (Real.one_le_rpow (by exact_mod_cast hk1) (by linarith)) (Real.one_le_rpow hlog1 hα.le))
  let c_low : ℝ := (1 - η) * t₀ ^ (-α⁻¹) * tailQuantile μ t₀
  have hc_low_pos : 0 < c_low := mul_pos (mul_pos (sub_pos.mpr hη1) (by positivity)) hUt₀_pos
  let C₀ : ℝ := (2 / (1 - η)) * Real.sqrt (5 / c_low)
  have h_rpow_zero : Tendsto (fun n ↦ (a n / b n) ^ α⁻¹) atTop (𝓝 0) :=
    ((tendsto_rpow_neg_atTop (inv_pos.mpr hα)).comp ha_top).congr'
      ((hb_top.eventually_gt_atTop 0).mono fun n hb0 ↦ by
        have ha0 : 0 < a n := Real.sqrt_pos.mpr hb0
        dsimp only [Function.comp_apply]
        rw [(Real.mul_self_sqrt hb0.le).symm, show Real.sqrt (b n) = a n from rfl,
          div_mul_cancel_left₀ ha0.ne', Real.inv_rpow ha0.le, ← Real.rpow_neg ha0.le])
  have hm_nn : ∀ n, 0 ≤ m_top n := fun _ ↦ by
    have : 0 ≤ 1 - η := (sub_pos.mpr hη1).le; dsimp only [m_top]; positivity
  have hk2m_zero : Tendsto (fun n ↦ (k n : ℝ) * (1 + α * (k n : ℝ)) * m_top n) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n ↦ mul_nonneg (by positivity) (hm_nn n)) ?_
      (by simpa using
        ((Real.continuous_sqrt.tendsto 0).comp h_rpow_zero).const_mul ((1 + α) * C₀))
    filter_upwards [hk_pos, hk_lt_n, eventually_one_le_log_nat, hb_top.eventually_gt_atTop 0,
      hw_top.eventually_ge_atTop t₀] with n hk1 hkn hlog1 hb0 hwt₀
    have hk_r : (1 : ℝ) ≤ k n := Nat.one_le_cast.mpr hk1
    have hk0 : (0 : ℝ) < k n := by positivity
    have hn_r : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt (hk1.trans_lt hkn)
    have hlog_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans_le hlog1
    have hU_ge := coeff_rpow_le_tailQuantile hrv hlow hwt₀
    have hdiv_le : 5 * Real.log (n : ℝ) / tailQuantile μ ((n : ℝ) / (a n * (k n : ℝ))) ≤
        (5 / c_low) * (Real.log (n : ℝ) * (a n * (k n : ℝ) / (n : ℝ)) ^ α⁻¹) := by
      rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) hU_ge)]
      calc 5 * Real.log (n : ℝ)
          = (5 / c_low) * (Real.log (n : ℝ) * (a n * (k n : ℝ) / (n : ℝ)) ^ α⁻¹) *
              (c_low * ((n : ℝ) / (a n * (k n : ℝ))) ^ α⁻¹) := by
                rw [show (n : ℝ) / (a n * (k n : ℝ)) = (a n * (k n : ℝ) / (n : ℝ))⁻¹ from
                  (inv_div _ _).symm, Real.inv_rpow (by positivity)]
                field_simp [hc_low_pos.ne', (Real.rpow_pos_of_pos
                  (by positivity : 0 < a n * (k n : ℝ) / (n : ℝ)) α⁻¹).ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left hU_ge (by positivity)
    have hm_le : m_top n ≤ C₀ * Real.sqrt (Real.log (n : ℝ) *
        (a n * (k n : ℝ) / (n : ℝ)) ^ α⁻¹) := by
      have hsq := Real.sqrt_le_sqrt hdiv_le; rw [Real.sqrt_mul (by positivity)] at hsq
      dsimp only [m_top, C₀]; exact (mul_le_mul_of_nonneg_left hsq
        (div_nonneg zero_le_two (sub_pos.mpr hη1).le)).trans_eq (mul_assoc _ _ _).symm
    have h_alg : (k n : ℝ) ^ 2 * Real.sqrt (Real.log (n : ℝ) *
          (a n * (k n : ℝ) / (n : ℝ)) ^ α⁻¹) = Real.sqrt ((a n / b n) ^ α⁻¹) := by
      rw [← Real.sqrt_sq (sq_nonneg (k n : ℝ)), ← Real.sqrt_mul (by positivity)]; congr 1
      rw [show ((k n : ℝ) ^ 2) ^ 2 = ((k n : ℝ) ^ (4 * α)) ^ α⁻¹ by
          rw [← Real.rpow_mul hk0.le, mul_assoc, mul_inv_cancel₀ hα.ne', mul_one,
            show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]; ring,
        show Real.log (n : ℝ) = ((Real.log (n : ℝ)) ^ α) ^ α⁻¹ by
          rw [← Real.rpow_mul hlog_pos.le, mul_inv_cancel₀ hα.ne', Real.rpow_one],
        ← Real.mul_rpow (Real.rpow_nonneg hlog_pos.le _) (by positivity),
        ← Real.mul_rpow (Real.rpow_nonneg hk0.le _) (by positivity)]
      congr 1; dsimp only [b]; rw [Real.rpow_add hk0, Real.rpow_one]
      field_simp [hn_r.ne', hk0.ne', (Real.rpow_pos_of_pos hlog_pos α).ne']
    refine (mul_le_mul (show (k n : ℝ) * (1 + α * (k n : ℝ)) ≤ (1 + α) * (k n : ℝ) ^ 2 by
      nlinarith [hk_r, hα]) hm_le (hm_nn n) (by positivity)).trans_eq ?_
    rw [mul_assoc, mul_left_comm ((k n : ℝ) ^ 2), h_alg, ← mul_assoc]
  exact ⟨ha_top, hw_top, squeeze_zero' (Eventually.of_forall hm_nn) (hk_pos.mono fun n hk1 ↦
    le_mul_of_one_le_left (hm_nn n) (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hk1)
      (by linarith [mul_nonneg hα.le (Nat.cast_nonneg (k n))]))) hk2m_zero, hk2m_zero⟩

private lemma repel_bad_subset {μ : Measure ℝ} {α η t₀ t₁ a m_top : ℝ}
    {n kn : ℕ} (hlow : HasLowerQuantileSpacing μ α η t₀) (ht₀_t₁ : t₀ ≤ t₁) (h2_t₁ : 2 ≤ t₁)
    (hU_pos : ∀ x, t₁ ≤ x → 0 < tailQuantile μ x) (ha : 0 < a) (hkn : kn < n)
    (hlog_pos : 0 < Real.log (n : ℝ)) (hw_t₁ : t₁ ≤ (n : ℝ) / (a * (kn : ℝ)))
    (hm_top : m_top = (2 / (1 - η)) * Real.sqrt (5 * Real.log n /
      tailQuantile μ ((n : ℝ) / (a * (kn : ℝ))))) :
    {e : Fin n → ℝ | ¬∀ i : Fin n, i.val < kn → ∀ hi : i.val + 1 < n,
      2 * Real.sqrt (5 * Real.log n * tailQuantile μ (Real.exp (renyiExpOrderStat n e i))) <
        tailQuantile μ (Real.exp (renyiExpOrderStat n e i)) -
          tailQuantile μ (Real.exp (renyiExpOrderStat n e ⟨i.val + 1, hi⟩))} ⊆
      {e | (∀ j : Fin n, 0 < e j) ∧ ∀ hk : kn < n, Real.log t₁ ≤ renyiExpOrderStat n e ⟨kn, hk⟩}ᶜ
        ∪ ⋃ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < kn),
          ({e | tailQuantile μ ((n : ℝ) / (a * ((i.val + 1 : ℕ) : ℝ))) ≤
              tailQuantile μ (Real.exp (renyiExpOrderStat n e i))}ᶜ ∪
            {e | 1 - Real.exp (-e i / (α * ((i.val + 1 : ℕ) : ℝ))) ≤ m_top}) := by
  have ⟨hα, _, hη1, _, _⟩ := hlow; intro e he
  by_cases heT : (∀ j : Fin n, 0 < e j) ∧
      ∀ hk : kn < n, Real.log t₁ ≤ renyiExpOrderStat n e ⟨kn, hk⟩
  · right; simp only [mem_ofPred_eq, not_forall, not_lt] at he; obtain ⟨i, hi_k, hi_n, hle⟩ := he
    refine mem_iUnion₂.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_k⟩, ?_⟩
    by_cases heA : tailQuantile μ ((n : ℝ) / (a * ((i.val + 1 : ℕ) : ℝ))) ≤
        tailQuantile μ (Real.exp (renyiExpOrderStat n e i))
    · right; let t := Real.exp (renyiExpOrderStat n e ⟨i.val + 1, hi_n⟩)
      let x := Real.exp (e i / ((i.val + 1 : ℕ) : ℝ))
      have ht_ge_t₁ : t₁ ≤ t := (Real.exp_log (by linarith)).symm.trans_le (Real.exp_le_exp.mpr
        ((heT.2 hkn).trans (renyiExpOrderStat_antitone_of_pos heT.1 (Fin.mk_le_mk.mpr hi_k))))
      have htx_eq : t * x = Real.exp (renyiExpOrderStat n e i) := by
        dsimp only [t, x]; rw [← Real.exp_add, add_comm, renyiExpOrderStat_succ_diff e i hi_n]
      have hx_ge1 : 1 ≤ x := Real.one_le_exp (div_nonneg (heT.1 i).le (by positivity))
      have hUtx_pos : 0 < tailQuantile μ (Real.exp (renyiExpOrderStat n e i)) := htx_eq ▸
        hU_pos (t * x) (ht_ge_t₁.trans (le_mul_of_one_le_right (Real.exp_pos _).le hx_ge1))
      have h_space := lowerQuantileSpacing_sub_ge hlow (ht₀_t₁.trans ht_ge_t₁) hx_ge1
        (hU_pos t ht_ge_t₁)
      rw [htx_eq, show x ^ (-α⁻¹) = Real.exp (-e i / (α * ((i.val + 1 : ℕ) : ℝ))) by
        dsimp only [x]; rw [← Real.exp_mul]; congr 1
        field_simp [hα.ne', (by positivity : ((i.val + 1 : ℕ) : ℝ) ≠ 0)]] at h_space
      have h_div := (div_le_div_iff_of_pos_right (mul_pos (sub_pos.mpr hη1) hUtx_pos)).mpr
        (h_space.trans hle)
      rw [mul_div_cancel_left₀ _ (mul_pos (sub_pos.mpr hη1) hUtx_pos).ne',
        two_mul_sqrt_div_mul (sub_pos.mpr hη1) (by positivity) hUtx_pos] at h_div
      have hw_i_ge : (n : ℝ) / (a * (kn : ℝ)) ≤ (n : ℝ) / (a * ((i.val + 1 : ℕ) : ℝ)) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
          (mul_le_mul_of_nonneg_left (by exact_mod_cast hi_k) ha.le)
      have h2_w : 1 < (n : ℝ) / (a * (kn : ℝ)) := (one_lt_two.trans_le h2_t₁).trans_le hw_t₁
      rw [hm_top]; exact h_div.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
        (div_le_div_of_nonneg_left (by positivity) (hU_pos _ hw_t₁) ((tailQuantile_monotoneOn μ
          h2_w (h2_w.trans_le hw_i_ge) hw_i_ge).trans heA)))
        (div_nonneg zero_le_two (sub_pos.mpr hη1).le))
    · left; exact heA
  · left; exact heT

private lemma prob_repel_A_sum_le (μ : Measure ℝ) (n kn : ℕ) {a : ℝ}
    (ha1 : 1 < a) (hlog_a_pi : Real.pi ^ 2 / 3 < Real.log a)
    (hw_ge2 : ∀ i : Fin n, i.val < kn → 2 ≤ (n : ℝ) / (a * ((i.val + 1 : ℕ) : ℝ))) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < kn),
        (Measure.pi fun _ : Fin n ↦ ProbabilityTheory.expMeasure 1).real
          ({e | tailQuantile μ ((n : ℝ) / (a * ((i.val + 1 : ℕ) : ℝ))) ≤
            tailQuantile μ (Real.exp (renyiExpOrderStat n e i))}ᶜ) ≤
      2 * (a ^ (-(1 / 4 : ℝ))) / (1 - a ^ (-(1 / 4 : ℝ))) := by
  let _ := isProbabilityMeasure_expMeasure one_pos
  let P_exp := Measure.pi fun _ : Fin n ↦ ProbabilityTheory.expMeasure 1
  let s_k : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.val < kn
  have ha_pos : 0 < a := zero_lt_one.trans ha1
  have h_each : ∀ i ∈ s_k, P_exp.real
      ({e | tailQuantile μ ((n : ℝ) / (a * ((i.val + 1 : ℕ) : ℝ))) ≤
          tailQuantile μ (Real.exp (renyiExpOrderStat n e i))}ᶜ) ≤
      2 * (a ^ (-(1 / 4 : ℝ))) ^ (i.val + 1) := by
    intro i hi; let w_i : ℝ := (n : ℝ) / (a * ((i.val + 1 : ℕ) : ℝ))
    have hwi_ge2 : 2 ≤ w_i := hw_ge2 i (Finset.mem_filter.mp hi).2
    have hwi_pos : 0 < w_i := by linarith
    have hsubA : ({e : Fin n → ℝ | tailQuantile μ w_i ≤
        tailQuantile μ (Real.exp (renyiExpOrderStat n e i))}ᶜ) ⊆
        {e | renyiExpOrderStat n e i < Real.log w_i} := fun e he ↦ by
      simp only [mem_compl_iff, mem_ofPred_eq, not_le] at he ⊢; by_contra! hle
      exact not_lt_of_ge (tailQuantile_monotoneOn μ (one_lt_two.trans_le hwi_ge2)
        (Real.one_lt_exp_iff.mpr ((Real.log_pos (one_lt_two.trans_le hwi_ge2)).trans_le hle))
        ((Real.exp_log hwi_pos).symm.trans_le (Real.exp_le_exp.mpr hle))) he
    have hS_ge : Real.log a ≤
        (∑ j ∈ Finset.Icc i.val (n - 1), 1 / ((j + 1 : ℕ) : ℝ)) - Real.log w_i := by
      have h1 := log_div_le_sum_Icc_inv (m := i.val + 1) (by omega) i.isLt
      rw [Nat.add_sub_cancel] at h1
      have h2 : Real.log a = Real.log ((n : ℝ) / ((i.val + 1 : ℕ) : ℝ)) - Real.log w_i := by
        rw [← Real.log_div (div_pos (by exact_mod_cast i.pos) (by positivity)).ne' hwi_pos.ne']
        congr 1; dsimp only [w_i]; field_simp [(by exact_mod_cast i.pos : (0 : ℝ) < n).ne',
          (by positivity : ((i.val + 1 : ℕ) : ℝ) ≠ 0), ha_pos.ne']
      linarith
    have hexp : 2 * Real.exp (-(((i.val + 1 : ℕ) : ℝ) / 4) *
          ((∑ j ∈ Finset.Icc i.val (n - 1), 1 / ((j + 1 : ℕ) : ℝ)) - Real.log w_i)) ≤
        2 * (a ^ (-(1 / 4 : ℝ))) ^ (i.val + 1) := by
      refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hS_ge
        (neg_nonpos.mpr (by positivity)))) zero_le_two).trans_eq ?_
      congr 1; rw [show -(((i.val + 1 : ℕ) : ℝ) / 4) * Real.log a =
        ((i.val + 1 : ℕ) : ℕ) * (Real.log a * -(1 / 4 : ℝ)) by push_cast; ring,
        Real.exp_nat_mul, ← Real.rpow_def_of_pos ha_pos]
    exact ((measureReal_mono (h₂ := measure_ne_top _ _) hsubA).trans
      (renyiExpOrderStat_tail_prob_le n i (hlog_a_pi.trans_le hS_ge))).trans hexp
  refine (Finset.sum_le_sum h_each).trans ?_
  rw [← Finset.sum_image (f := fun m ↦ 2 * (a ^ (-(1 / 4 : ℝ))) ^ (m + 1))
    (fun _ _ _ _ h ↦ Fin.ext h)]
  refine (Finset.sum_le_sum_of_subset_of_nonneg (fun _ hm ↦ by
    rcases Finset.mem_image.mp hm with ⟨i, hi, rfl⟩
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2) (fun _ _ _ ↦ by positivity)).trans ?_
  rw [← Finset.mul_sum]; exact (mul_le_mul_of_nonneg_left (sum_range_rpow_geom_le
    (q := a ^ (-(1 / 4 : ℝ))) (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg ha1 (by norm_num)) kn) zero_le_two).trans_eq (by ring)

private lemma prob_repel_B_sum_le (n kn : ℕ) {α m : ℝ} (hα : 0 < α) (hm0 : 0 ≤ m) (hm1 : m < 1) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < kn),
        (Measure.pi fun _ : Fin n ↦ ProbabilityTheory.expMeasure 1).real
          {e | 1 - Real.exp (-e i / (α * ((i.val + 1 : ℕ) : ℝ))) ≤ m} ≤
      (kn : ℝ) * (1 + α * (kn : ℝ)) * m := by
  let s_k : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.val < kn
  have hcard : (s_k.card : ℝ) ≤ kn := by exact_mod_cast (Finset.card_le_card_of_injOn Fin.val
    (fun _ hi ↦ Finset.mem_coe.mpr (Finset.mem_range.mpr (Finset.mem_filter.mp hi).2))
    (fun _ _ _ _ he ↦ Fin.ext he)).trans_eq (Finset.card_range kn)
  refine (Finset.sum_le_sum (g := fun _ ↦ (1 + α * (kn : ℝ)) * m) fun i hi ↦
    (probReal_pi_exp_eval_sub_le n i hα hm0 hm1).trans (mul_le_mul_of_nonneg_right (max_le (by
      have hik : ((i.val + 1 : ℕ) : ℝ) ≤ kn := by exact_mod_cast (Finset.mem_filter.mp hi).2
      nlinarith) (by linarith [mul_nonneg hα.le (Nat.cast_nonneg kn)])) hm0)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_right hcard (by positivity)

/-- **Lemma 5 (`\label{lem:w_repel}`)**: under regular variation (`\eqref{eq:rv}`), lower quantile
spacing (`\eqref{eq:Ulower}`), `k(n) → ∞`, and `k(n) (log n)^α / n^{1/(4α + 1)} → 0`,
`W_{(i)}(n) - W_{(i+1)}(n) > 2 √(5 log(n) W_{(i)}(n))` simultaneously for `i < k(n)` w.h.p. -/
theorem lem_w_repel {μ : Measure ℝ} [IsProbabilityMeasure μ] (hpos : μ (Set.Iic 0) = 0)
    (hcont : Continuous (cdf μ)) {α η t₀ : ℝ} (hrv : HasRegularlyVaryingTailQuantile μ α)
    (hlow : HasLowerQuantileSpacing μ α η t₀) {k : ℕ → ℕ} (hk_top : Tendsto k atTop atTop)
    (hk_rate : Tendsto (fun n ↦ (k n : ℝ) * (Real.log n) ^ α / (n : ℝ) ^ ((4 * α + 1)⁻¹))
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ (Measure.pi fun _ : Fin n ↦ μ).real
      {w | ∀ i : Fin n, i.val < k n → ∀ hi : i.val + 1 < n,
        2 * Real.sqrt (5 * Real.log n * decreasingOrderStat n w i) <
          decreasingOrderStat n w i - decreasingOrderStat n w ⟨i.val + 1, hi⟩})
      atTop (𝓝 1) := by
  let _ := isProbabilityMeasure_expMeasure one_pos
  have ⟨hα, hrvU⟩ := hrv; have ⟨_, _, hη1, _, _⟩ := hlow
  obtain ⟨T_pos, hT_pos⟩ := eventually_atTop.mp hrvU.eventually_pos
  let t₁ : ℝ := max t₀ (max 2 T_pos); have hU_t₁ : ∀ x, t₁ ≤ x → 0 < tailQuantile μ x :=
    fun x hx ↦ hT_pos x (((le_max_right 2 T_pos).trans (le_max_right _ _)).trans hx)
  have hk_log := tendsto_k_mul_log_div_n_zero_of_repel_rate hα hk_rate
  have hk_pos : ∀ᶠ n in atTop, 1 ≤ k n := hk_top.eventually_ge_atTop 1
  have hk_lt_n : ∀ᶠ n in atTop, k n < n := eventually_k_lt_n_of_log_rate hα hk_log
  let b : ℕ → ℝ := fun n ↦ (n : ℝ) / ((k n : ℝ) ^ (4 * α + 1) * (Real.log n) ^ α)
  let a : ℕ → ℝ := fun n ↦ Real.sqrt (b n)
  let m_top : ℕ → ℝ := fun n ↦
    (2 / (1 - η)) * Real.sqrt (5 * Real.log n / tailQuantile μ ((n : ℝ) / (a n * (k n : ℝ))))
  obtain ⟨ha_top, hw_top, hm_zero, hk2m_zero⟩ :=
    prob_repel_geom_and_rpow_zero hrv hlow hk_top hk_rate
  have hgeom_zero : Tendsto (fun n ↦ 2 * (a n ^ (-(1 / 4 : ℝ))) /
      (1 - a n ^ (-(1 / 4 : ℝ)))) atTop (𝓝 0) := by
    have hq : Tendsto (fun n ↦ a n ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp ha_top
    simpa [Pi.div_def] using
      (hq.const_mul 2).div ((tendsto_const_nhds (x := (1 : ℝ))).sub hq) (by norm_num)
  let bad (n : ℕ) : Set (Fin n → ℝ) :=
    {e | ¬∀ i : Fin n, i.val < k n → ∀ hi : i.val + 1 < n,
      2 * Real.sqrt (5 * Real.log n * tailQuantile μ (Real.exp (renyiExpOrderStat n e i))) <
        tailQuantile μ (Real.exp (renyiExpOrderStat n e i)) -
          tailQuantile μ (Real.exp (renyiExpOrderStat n e ⟨i.val + 1, hi⟩))}
  have hbad_zero : Tendsto (fun n ↦
      (Measure.pi fun _ : Fin n ↦ ProbabilityTheory.expMeasure 1).real (bad n)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ (by
      simpa only [add_zero] using
        ((prob_tail_renyi_zero hα hk_pos hk_log t₁).add hgeom_zero).add hk2m_zero)
    filter_upwards [hk_pos, hk_lt_n, eventually_one_le_log_nat, ha_top.eventually_gt_atTop 1,
      hw_top.eventually_ge_atTop t₁, hm_zero.eventually (gt_mem_nhds one_pos),
      (Real.tendsto_log_atTop.comp ha_top).eventually_gt_atTop (Real.pi ^ 2 / 3)] with
      n hk1 hkn hlog1 ha1 hw_t₁ hm_lt1 hlog_a_pi
    let P_exp := Measure.pi fun _ : Fin n ↦ ProbabilityTheory.expMeasure 1
    let s_k : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.val < k n
    let A_evt : Fin n → Set (Fin n → ℝ) := fun i ↦
      {e | tailQuantile μ ((n : ℝ) / (a n * ((i.val + 1 : ℕ) : ℝ))) ≤
        tailQuantile μ (Real.exp (renyiExpOrderStat n e i))}ᶜ
    let B_evt : Fin n → Set (Fin n → ℝ) := fun i ↦
      {e | 1 - Real.exp (-e i / (α * ((i.val + 1 : ℕ) : ℝ))) ≤ m_top n}
    have ha_pos : 0 < a n := zero_lt_one.trans ha1
    have h_biunion : P_exp.real (⋃ i ∈ s_k, A_evt i ∪ B_evt i) ≤ 2 * (a n ^ (-(1 / 4 : ℝ))) /
        (1 - a n ^ (-(1 / 4 : ℝ))) + (k n : ℝ) * (1 + α * (k n : ℝ)) * m_top n :=
      (measureReal_biUnion_finset_le s_k _).trans ((Finset.sum_le_sum fun i _ ↦
        measureReal_union_le (A_evt i) (B_evt i)).trans (by
          rw [Finset.sum_add_distrib]; exact add_le_add
            (prob_repel_A_sum_le μ n (k n) ha1 hlog_a_pi fun i hik ↦
              ((le_max_left 2 T_pos |>.trans (le_max_right _ _)).trans hw_t₁).trans
                (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
                  (mul_le_mul_of_nonneg_left (by exact_mod_cast hik) ha_pos.le)))
            (prob_repel_B_sum_le n (k n) hα (mul_nonneg (div_nonneg zero_le_two
              (sub_pos.mpr hη1).le) (Real.sqrt_nonneg _)) hm_lt1)))
    exact ((measureReal_mono (h₂ := measure_ne_top _ _) (repel_bad_subset hlow (le_max_left _ _)
      ((le_max_left 2 T_pos).trans (le_max_right _ _)) hU_t₁ ha_pos hkn
      (zero_lt_one.trans_le hlog1) hw_t₁ rfl)).trans (measureReal_union_le _ _)).trans
      ((add_le_add le_rfl h_biunion).trans_eq (add_assoc _ _ _).symm)
  have hprob_eq (n : ℕ) : (Measure.pi fun _ : Fin n ↦ μ).real
      {w | ∀ i : Fin n, i.val < k n → ∀ hi : i.val + 1 < n,
        2 * Real.sqrt (5 * Real.log n * decreasingOrderStat n w i) <
          decreasingOrderStat n w i - decreasingOrderStat n w ⟨i.val + 1, hi⟩} =
      1 - (Measure.pi fun _ : Fin n ↦ ProbabilityTheory.expMeasure 1).real (bad n) := by
    let P_exp := Measure.pi fun _ : Fin n ↦ ProbabilityTheory.expMeasure 1
    let E_ord : Set (Fin n → ℝ) := {y | ∀ i : Fin n, i.val < k n → ∀ hi : i.val + 1 < n,
      2 * Real.sqrt (5 * Real.log n * y i) < y i - y ⟨i.val + 1, hi⟩}
    have hE_meas : MeasurableSet E_ord := (show E_ord = ⋂ i : Fin n, ⋂ (_ : i.val < k n),
        ⋂ (hi : i.val + 1 < n), {y : Fin n → ℝ | 2 * Real.sqrt (5 * Real.log n * y i) <
          y i - y ⟨i.val + 1, hi⟩} from by ext; simp [E_ord]) ▸ MeasurableSet.iInter fun i ↦
      MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun hi ↦ measurableSet_lt
        ((measurable_const.mul (measurable_pi_apply i)).sqrt.const_mul 2)
        ((measurable_pi_apply i).sub (measurable_pi_apply (⟨i.val + 1, hi⟩ : Fin n)))
    have hqm := measurable_tailQuantile_exp_renyi μ n
    have h1 := probReal_compl_eq_one_sub (μ := P_exp) (hqm hE_meas)
    rw [show ((fun e j ↦ tailQuantile μ (Real.exp (renyiExpOrderStat n e j))) ⁻¹' E_ord)ᶜ =
      bad n from by ext e; simp [bad, E_ord]] at h1
    change (Measure.pi fun _ : Fin n ↦ μ).real (decreasingOrderStat n ⁻¹' E_ord) = _
    rw [← map_measureReal_apply (measurable_pi_iff.mpr fun i ↦ measurable_decreasingOrderStat n i)
        hE_meas, eq_orddist_law hpos hcont n, map_measureReal_apply hqm hE_meas]; linarith
  simp_rw [hprob_eq]; simpa using tendsto_const_nhds.sub hbad_zero

end WeightRepulsion

end Papers.arxiv_2410_22703
