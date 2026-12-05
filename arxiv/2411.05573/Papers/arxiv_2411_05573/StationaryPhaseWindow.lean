module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Hughes, Solomon Lugmayer,
   Andrew Pearce‐Crump, "The second moment of the Riemann zeta function at its local extrema",
   arXiv:2411.05573, https://arxiv.org/abs/2411.05573, DOI: https://doi.org/10.1112/jlms.70250.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_05573.OscillatoryIntegrals

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Stationary Phase Weight Estimates and Local Morse Window Evaluation

This module provides the amplitude total-variation bounds, Van der Corput integral estimates,
and exact Morse-coordinate local stationary phase evaluation used in
`Papers.arxiv_2411_05573.StationaryPhase` in `namespace Papers.arxiv_2411_05573`.

## Main declarations

- `Papers.arxiv_2411_05573.spWeight`, `Papers.arxiv_2411_05573.spPhase`,
  `Papers.arxiv_2411_05573.spWeightIntConst`:
  the stationary phase amplitude `(t / (2 * π)) ^ (c - 1 / 2) * (log (t / (2 * π))) ^ k`,
  oscillatory phase `t * log (t / (2 * π * e * m)) - π / 4`, and explicit weight-integral
  constant.
- `Papers.arxiv_2411_05573.spWeight_pos`, `Papers.arxiv_2411_05573.log_two_gt_half`,
  `Papers.arxiv_2411_05573.log_two_gt_two_thirds`,
  `Papers.arxiv_2411_05573.continuousOn_spWeight`,
  `Papers.arxiv_2411_05573.continuousOn_spWeight_div`,
  `Papers.arxiv_2411_05573.integral_spWeight_div_le`:
  elementary logarithmic bounds, positivity, continuity, and `L¹`-variation bounds for
  `spWeight c k t / t`.
- `Papers.arxiv_2411_05573.norm_spIntegral_vdc_first`,
  `Papers.arxiv_2411_05573.norm_spIntegral_vdc_second`:
  first- and second-derivative Van der Corput bounds specialized to `spWeight` and `spPhase`.
- `Papers.arxiv_2411_05573.norm_stationaryPhase_window_sub_le`: exact Morse-rectification
  reduction of
  the local stationary phase integral on `[a, b] ⊆ [(3/4) t₀, (4/3) t₀]` to a Fresnel integral
  with `O_{B, k}(spWeight c k t₀)` error.

## Source correspondence

- `main.tex`, Lemma: local Morse
  stationary phase reduction and amplitude-variation bounds supporting
  `Papers.arxiv_2411_05573.StationaryPhase`.

## Formalization Notes

None.
-/

@[expose] public section

open Complex Real MeasureTheory Filter Topology Set

namespace Papers.arxiv_2411_05573

/-! ### Section 1: Amplitude weight bounds and phase derivatives -/

/-- Stationary phase amplitude `(t / (2 * π)) ^ (c - 1 / 2) * (log (t / (2 * π))) ^ k`. -/
noncomputable def spWeight (c : ℝ) (k : ℤ) (t : ℝ) : ℝ :=
  (t / (2 * Real.pi)) ^ (c - 1 / 2) * (Real.log (t / (2 * Real.pi))) ^ k

/-- Definitional unfolding of `spWeight`. -/
lemma spWeight_def (c : ℝ) (k : ℤ) (t : ℝ) :
    spWeight c k t =
      (t / (2 * Real.pi)) ^ (c - 1 / 2) * (Real.log (t / (2 * Real.pi))) ^ k :=
  rfl

private noncomputable def spWeight' (c : ℝ) (k : ℤ) (t : ℝ) : ℝ :=
  spWeight c k t / t * (c - 1 / 2 + (k : ℝ) / Real.log (t / (2 * Real.pi)))

/-- Stationary phase function `t * log (t / (2 * π * e * m)) - π / 4`. -/
noncomputable def spPhase (m : ℕ) (t : ℝ) : ℝ :=
  t * Real.log (t / (2 * Real.pi * Real.exp 1 * (m : ℝ))) - Real.pi / 4

/-- Definitional unfolding of `spPhase`. -/
lemma spPhase_def (m : ℕ) (t : ℝ) :
    spPhase m t = t * Real.log (t / (2 * Real.pi * Real.exp 1 * (m : ℝ))) - Real.pi / 4 :=
  rfl

/-- Explicit constant bounding `∫_a^b spWeight c k t / t dt` in terms of `spWeight c k b`. -/
noncomputable def spWeightIntConst (k : ℤ) : ℝ :=
  if 0 ≤ k then 2 else 4 * (8 : ℝ) ^ (-k).toNat * (((-k).toNat.factorial : ℕ) : ℝ)

/-- Definitional unfolding of `spWeightIntConst`. -/
lemma spWeightIntConst_def (k : ℤ) :
    spWeightIntConst k =
      if 0 ≤ k then 2 else 4 * (8 : ℝ) ^ (-k).toNat * (((-k).toNat.factorial : ℕ) : ℝ) :=
  rfl

/-- Positivity of `spWeightIntConst k`. -/
lemma spWeightIntConst_pos (k : ℤ) : 0 < spWeightIntConst k := by
  dsimp only [spWeightIntConst]
  split_ifs
  · norm_num
  · positivity

/-- Elementary lower bound `1 / 2 < log 2`. -/
lemma log_two_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
  linarith [Real.log_two_gt_d9]

/-- Elementary lower bound `2 / 3 < log 2`. -/
lemma log_two_gt_two_thirds : (2 / 3 : ℝ) < Real.log 2 := by
  linarith [Real.log_two_gt_d9]

/-- Lower bound `log 2 ≤ log (t / (2 * π))` for `4 * π ≤ t`. -/
lemma log_div_two_pi_ge_log_two {t : ℝ} (ht : 4 * Real.pi ≤ t) :
    Real.log 2 ≤ Real.log (t / (2 * Real.pi)) := by
  have hge : (2 : ℝ) ≤ t / (2 * Real.pi) :=
    (le_div_iff₀ (by positivity)).mpr (by linarith)
  exact Real.log_le_log zero_lt_two hge

/-- Positivity of `spWeight c k t` for `4 * π ≤ t`. -/
lemma spWeight_pos {c t : ℝ} {k : ℤ} (ht : 4 * Real.pi ≤ t) :
    0 < spWeight c k t := by
  have ht_pos : 0 < t := by linarith [Real.pi_pos]
  have hlog : 0 < Real.log (t / (2 * Real.pi)) :=
    lt_of_lt_of_le (by linarith [log_two_gt_half]) (log_div_two_pi_ge_log_two ht)
  exact mul_pos (Real.rpow_pos_of_pos (div_pos ht_pos (by positivity)) _) (zpow_pos hlog k)

private lemma hasDerivAt_spWeight {c t : ℝ} {k : ℤ} (ht : 2 * Real.pi < t) :
    HasDerivAt (spWeight c k) (spWeight' c k t) t := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have ht_pos : 0 < t := h2pi.trans ht
  have hu_pos : 0 < t / (2 * Real.pi) := div_pos ht_pos h2pi
  have hlog_pos : 0 < Real.log (t / (2 * Real.pi)) := Real.log_pos ((one_lt_div h2pi).mpr ht)
  have hdiv : HasDerivAt (fun x : ℝ ↦ x / (2 * Real.pi)) (1 / (2 * Real.pi)) t := by
    simpa using (hasDerivAt_id t).div_const (2 * Real.pi)
  have h1 : HasDerivAt (fun x : ℝ ↦ (x / (2 * Real.pi)) ^ (c - 1 / 2))
      ((c - 1 / 2) * (t / (2 * Real.pi)) ^ (c - 1 / 2) / t) t := by
    refine (hdiv.rpow_const (Or.inl hu_pos.ne')).congr_deriv ?_
    rw [Real.rpow_sub_one hu_pos.ne' (c - 1 / 2)]
    field_simp [ht_pos.ne', h2pi.ne']
  have hlog_d : HasDerivAt (fun x : ℝ ↦ Real.log (x / (2 * Real.pi))) (1 / t) t := by
    refine (hdiv.log hu_pos.ne').congr_deriv ?_
    field_simp [ht_pos.ne', h2pi.ne']
  have h2 : HasDerivAt (fun x : ℝ ↦ (Real.log (x / (2 * Real.pi))) ^ k)
      ((k : ℝ) * (Real.log (t / (2 * Real.pi))) ^ k / (t * Real.log (t / (2 * Real.pi)))) t := by
    refine ((hasDerivAt_zpow k (Real.log (t / (2 * Real.pi))) (Or.inl hlog_pos.ne')).comp t
      hlog_d).congr_deriv ?_
    rw [zpow_sub_one₀ hlog_pos.ne']; field_simp [ht_pos.ne', hlog_pos.ne']
  refine (h1.mul h2).congr_deriv ?_
  dsimp only [spWeight', spWeight]
  field_simp [ht_pos.ne', hlog_pos.ne']

/-- Continuity of `spWeight c k` on `[a, b]` for `4 * π ≤ a`. -/
lemma continuousOn_spWeight {c a b : ℝ} {k : ℤ} (ha : 4 * Real.pi ≤ a) :
    ContinuousOn (spWeight c k) (Set.Icc a b) := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hpos : ∀ t ∈ Set.Icc a b, 0 < t := fun t ht ↦ by linarith [ht.1, Real.pi_pos]
  have hdiv_ne : ∀ t ∈ Set.Icc a b, t / (2 * Real.pi) ≠ 0 := fun t ht ↦
    (div_pos (hpos t ht) h2pi).ne'
  have hlog_ne : ∀ t ∈ Set.Icc a b, Real.log (t / (2 * Real.pi)) ≠ 0 := fun t ht ↦
    (lt_of_lt_of_le (by linarith [log_two_gt_half])
      (log_div_two_pi_ge_log_two (ha.trans ht.1))).ne'
  exact ((continuousOn_id.div_const (2 * Real.pi)).rpow_const fun t ht ↦ Or.inl (hdiv_ne t ht)).mul
    (((continuousOn_id.div_const (2 * Real.pi)).log hdiv_ne).zpow₀ k fun t ht ↦
      Or.inl (hlog_ne t ht))

private lemma continuousOn_spWeight' {c a b : ℝ} {k : ℤ} (ha : 4 * Real.pi ≤ a) :
    ContinuousOn (spWeight' c k) (Set.Icc a b) := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hpos : ∀ t ∈ Set.Icc a b, 0 < t := fun t ht ↦ by linarith [ht.1, Real.pi_pos]
  have hdiv_ne : ∀ t ∈ Set.Icc a b, t / (2 * Real.pi) ≠ 0 := fun t ht ↦
    (div_pos (hpos t ht) h2pi).ne'
  have hlog_ne : ∀ t ∈ Set.Icc a b, Real.log (t / (2 * Real.pi)) ≠ 0 := fun t ht ↦
    (lt_of_lt_of_le (by linarith [log_two_gt_half])
      (log_div_two_pi_ge_log_two (ha.trans ht.1))).ne'
  refine ((continuousOn_spWeight ha).div continuousOn_id fun t ht ↦ (hpos t ht).ne').mul ?_
  exact continuousOn_const.add (continuousOn_const.div
    ((continuousOn_id.div_const (2 * Real.pi)).log hdiv_ne) hlog_ne)

/-- Continuity of `t ↦ spWeight c k t / t` on `[a, b]` for `4 * π ≤ a`. -/
lemma continuousOn_spWeight_div {c a b : ℝ} {k : ℤ} (ha : 4 * Real.pi ≤ a) :
    ContinuousOn (fun t : ℝ ↦ spWeight c k t / t) (Set.Icc a b) :=
  (continuousOn_spWeight ha).div continuousOn_id fun t ht ↦
    (by linarith [ht.1, Real.pi_pos] : 0 < t).ne'

private lemma abs_spWeight'_le {B c t : ℝ} {k : ℤ} (hc1 : 1 ≤ c) (hcB : c ≤ B)
    (ht : 4 * Real.pi ≤ t) :
    |spWeight' c k t| ≤ (B + 2 * |(k : ℝ)|) * (spWeight c k t / t) := by
  have ht_pos : 0 < t := by linarith [Real.pi_pos]
  have hW_pos : 0 < spWeight c k t := spWeight_pos ht
  have hlog_ge : (1 / 2 : ℝ) < Real.log (t / (2 * Real.pi)) :=
    lt_of_lt_of_le log_two_gt_half (log_div_two_pi_ge_log_two ht)
  rw [spWeight', abs_mul, abs_of_pos (div_pos hW_pos ht_pos), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (div_nonneg hW_pos.le ht_pos.le)
  calc |c - 1 / 2 + (k : ℝ) / Real.log (t / (2 * Real.pi))|
      ≤ |c - 1 / 2| + |(k : ℝ) / Real.log (t / (2 * Real.pi))| := abs_add_le _ _
    _ ≤ B + |(k : ℝ)| / (1 / 2) := by
        rw [abs_of_nonneg (by linarith), abs_div,
          abs_of_pos (by linarith : (0 : ℝ) < Real.log (t / (2 * Real.pi)))]
        exact add_le_add (by linarith)
          (div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hlog_ge.le)
    _ = B + 2 * |(k : ℝ)| := by ring

private lemma hasDerivAt_spPhase {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (spPhase m) (Real.log (t / (2 * Real.pi * (m : ℝ)))) t := by
  have hden : (0 : ℝ) < 2 * Real.pi * Real.exp 1 * (m : ℝ) := by positivity
  have hdiv : HasDerivAt (fun x : ℝ ↦ x / (2 * Real.pi * Real.exp 1 * (m : ℝ)))
      (1 / (2 * Real.pi * Real.exp 1 * (m : ℝ))) t :=
    (hasDerivAt_id t).div_const (2 * Real.pi * Real.exp 1 * (m : ℝ))
  have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (x / (2 * Real.pi * Real.exp 1 * (m : ℝ))))
      (1 / t) t := by
    refine (hdiv.log (div_pos ht hden).ne').congr_deriv ?_
    field_simp [ht.ne', hden.ne']
  refine (((hasDerivAt_id t).mul hlog).sub_const (Real.pi / 4)).congr_deriv ?_
  have hlog_split : Real.log (t / (2 * Real.pi * Real.exp 1 * (m : ℝ))) =
      Real.log (t / (2 * Real.pi * (m : ℝ))) - 1 := by
    have h2pm : (0 : ℝ) < 2 * Real.pi * (m : ℝ) := by positivity
    rw [show 2 * Real.pi * Real.exp 1 * (m : ℝ) = (2 * Real.pi * (m : ℝ)) * Real.exp 1 by ring,
      Real.log_div ht.ne' (mul_pos h2pm (Real.exp_pos 1)).ne',
      Real.log_mul h2pm.ne' (Real.exp_pos 1).ne', Real.log_exp,
      Real.log_div ht.ne' h2pm.ne']
    ring
  rw [hlog_split]; dsimp only [id_eq]; field_simp [ht.ne']; ring

private lemma hasDerivAt_spPhase' {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x : ℝ ↦ Real.log (x / (2 * Real.pi * (m : ℝ)))) (1 / t) t := by
  have h2pm : (0 : ℝ) < 2 * Real.pi * (m : ℝ) := by positivity
  have hdiv : HasDerivAt (fun x : ℝ ↦ x / (2 * Real.pi * (m : ℝ)))
      (1 / (2 * Real.pi * (m : ℝ))) t :=
    (hasDerivAt_id t).div_const (2 * Real.pi * (m : ℝ))
  refine (hdiv.log (div_pos ht h2pm).ne').congr_deriv ?_
  field_simp [ht.ne', h2pm.ne']

private lemma integral_rpow_div_le {c a b : ℝ} (hc : 1 ≤ c) (ha : 0 < a) (hab : a ≤ b) :
    ∫ t in a..b, (t / (2 * Real.pi)) ^ (c - 1 / 2) / t ≤
      2 * (b / (2 * Real.pi)) ^ (c - 1 / 2) := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hc_half : (1 / 2 : ℝ) ≤ c - 1 / 2 := by linarith
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ ↦ (x / (2 * Real.pi)) ^ (c - 1 / 2) / (c - 1 / 2))
        ((t / (2 * Real.pi)) ^ (c - 1 / 2) / t) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have ht_pos : 0 < t := lt_of_lt_of_le ha ht.1
    have hdiv : HasDerivAt (fun x : ℝ ↦ x / (2 * Real.pi)) (1 / (2 * Real.pi)) t :=
      (hasDerivAt_id t).div_const (2 * Real.pi)
    refine ((hdiv.rpow_const (Or.inl (div_pos ht_pos h2pi).ne')).div_const (c - 1 / 2)).congr_deriv
      ?_
    rw [Real.rpow_sub_one (div_pos ht_pos h2pi).ne']
    have hc_ne : (2 : ℝ) * c - 1 ≠ 0 := by linarith
    field_simp [ht_pos.ne', h2pi.ne', hc_ne]
  have hcont : ContinuousOn (fun t : ℝ ↦ (t / (2 * Real.pi)) ^ (c - 1 / 2) / t) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    refine ContinuousOn.div ?_ continuousOn_id fun t ht ↦ (lt_of_lt_of_le ha ht.1).ne'
    exact (continuousOn_id.div_const (2 * Real.pi)).rpow_const fun t ht ↦
      Or.inl (div_pos (lt_of_lt_of_le ha ht.1) h2pi).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  have ha_nn : 0 ≤ (a / (2 * Real.pi)) ^ (c - 1 / 2) / (c - 1 / 2) :=
    div_nonneg (Real.rpow_nonneg (div_nonneg ha.le h2pi.le) _) (by linarith)
  have hb_nn : 0 ≤ (b / (2 * Real.pi)) ^ (c - 1 / 2) :=
    Real.rpow_nonneg (div_nonneg (ha.le.trans hab) h2pi.le) _
  calc (b / (2 * Real.pi)) ^ (c - 1 / 2) / (c - 1 / 2) -
        (a / (2 * Real.pi)) ^ (c - 1 / 2) / (c - 1 / 2)
      ≤ (b / (2 * Real.pi)) ^ (c - 1 / 2) / (c - 1 / 2) := by linarith
    _ ≤ (b / (2 * Real.pi)) ^ (c - 1 / 2) / (1 / 2) :=
        div_le_div_of_nonneg_left hb_nn (by norm_num) hc_half
    _ = 2 * (b / (2 * Real.pi)) ^ (c - 1 / 2) := by ring

/-- Uniform `L¹`-variation bound
`∫ t in a..b, spWeight c k t / t ≤ spWeightIntConst k * spWeight c k b`
for `1 ≤ c`, `4 * π ≤ a ≤ b`, and any `k : ℤ`. -/
theorem integral_spWeight_div_le {c a b : ℝ} {k : ℤ} (hc : 1 ≤ c)
    (ha : 4 * Real.pi ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, spWeight c k t / t ≤ spWeightIntConst k * spWeight c k b := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have ha_pos : 0 < a := by linarith [Real.pi_pos]
  have hb_pos : 0 < b := ha_pos.trans_le hab
  have hlogb_ge : Real.log 2 ≤ Real.log (b / (2 * Real.pi)) :=
    log_div_two_pi_ge_log_two (ha.trans hab)
  have hlogb_pos : 0 < Real.log (b / (2 * Real.pi)) :=
    lt_of_lt_of_le (by linarith [log_two_gt_half]) hlogb_ge
  have hint_ab : IntervalIntegrable (fun t : ℝ ↦ spWeight c k t / t) volume a b :=
    (continuousOn_spWeight_div ha).intervalIntegrable_of_Icc hab
  have hbase_cont : ∀ x y : ℝ, 0 < x → x ≤ y →
      IntervalIntegrable (fun t : ℝ ↦ (t / (2 * Real.pi)) ^ (c - 1 / 2) / t) volume x y :=
    fun x y hx hxy ↦ by
      refine ContinuousOn.intervalIntegrable_of_Icc hxy (ContinuousOn.div ?_ continuousOn_id
        fun t ht ↦ (lt_of_lt_of_le hx ht.1).ne')
      exact (continuousOn_id.div_const (2 * Real.pi)).rpow_const fun t ht ↦
        Or.inl (div_pos (lt_of_lt_of_le hx ht.1) h2pi).ne'
  by_cases hk : 0 ≤ k
  · simp only [spWeightIntConst, hk, ↓reduceIte]
    have hmono : ∫ t in a..b, spWeight c k t / t ≤
        ∫ t in a..b, (Real.log (b / (2 * Real.pi))) ^ k *
          ((t / (2 * Real.pi)) ^ (c - 1 / 2) / t) := by
      refine intervalIntegral.integral_mono_on hab hint_ab
        ((hbase_cont a b ha_pos hab).const_mul _) fun t ht ↦ ?_
      have hlogt_pos : 0 < Real.log (t / (2 * Real.pi)) :=
        lt_of_lt_of_le (by linarith [log_two_gt_half])
          (log_div_two_pi_ge_log_two (ha.trans ht.1))
      have hlog_le : Real.log (t / (2 * Real.pi)) ≤ Real.log (b / (2 * Real.pi)) :=
        Real.log_le_log (div_pos (ha_pos.trans_le ht.1) h2pi)
          (div_le_div_of_nonneg_right ht.2 h2pi.le)
      have hzpow : (Real.log (t / (2 * Real.pi))) ^ k ≤ (Real.log (b / (2 * Real.pi))) ^ k := by
        lift k to ℕ using hk
        simpa only [zpow_natCast] using pow_le_pow_left₀ hlogt_pos.le hlog_le k
      dsimp only [spWeight]
      rw [mul_div_right_comm, mul_comm ((Real.log (b / (2 * Real.pi))) ^ k)]
      exact mul_le_mul_of_nonneg_left hzpow (div_nonneg (Real.rpow_nonneg
        (div_nonneg (ha_pos.le.trans ht.1) h2pi.le) _) (ha_pos.le.trans ht.1))
    calc ∫ t in a..b, spWeight c k t / t
        ≤ (Real.log (b / (2 * Real.pi))) ^ k *
            ∫ t in a..b, (t / (2 * Real.pi)) ^ (c - 1 / 2) / t := by
          simpa only [intervalIntegral.integral_const_mul] using hmono
      _ ≤ (Real.log (b / (2 * Real.pi))) ^ k * (2 * (b / (2 * Real.pi)) ^ (c - 1 / 2)) :=
          mul_le_mul_of_nonneg_left (integral_rpow_div_le hc ha_pos hab)
            (zpow_nonneg hlogb_pos.le k)
      _ = 2 * spWeight c k b := by dsimp only [spWeight]; ring
  · simp only [spWeightIntConst, hk, ↓reduceIte]
    set r : ℕ := (-k).toNat
    have hkr : k = -(r : ℤ) := by omega
    set M : ℝ := max a (Real.sqrt (2 * Real.pi * b))
    have hM_ge_a : a ≤ M := le_max_left _ _
    have hM_le_b : M ≤ b := max_le hab (by
      calc Real.sqrt (2 * Real.pi * b) ≤ Real.sqrt (b * b) :=
            Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos])
        _ = b := Real.sqrt_mul_self hb_pos.le)
    have hM_pos : 0 < M := ha_pos.trans_le hM_ge_a
    have hsplit : ∫ t in a..b, spWeight c k t / t =
        (∫ t in a..M, spWeight c k t / t) + (∫ t in M..b, spWeight c k t / t) :=
      (intervalIntegral.integral_add_adjacent_intervals
        ((continuousOn_spWeight_div ha).intervalIntegrable_of_Icc hM_ge_a)
        ((continuousOn_spWeight_div (ha.trans hM_ge_a)).intervalIntegrable_of_Icc hM_le_b)).symm
    have hhi : ∫ t in M..b, spWeight c k t / t ≤ 2 * (2 : ℝ) ^ r * spWeight c k b := by
      have hmono : ∫ t in M..b, spWeight c k t / t ≤
          ∫ t in M..b, ((2 : ℝ) ^ r * (Real.log (b / (2 * Real.pi))) ^ k) *
            ((t / (2 * Real.pi)) ^ (c - 1 / 2) / t) := by
        refine intervalIntegral.integral_mono_on hM_le_b
          ((continuousOn_spWeight_div (ha.trans hM_ge_a)).intervalIntegrable_of_Icc hM_le_b)
          ((hbase_cont M b hM_pos hM_le_b).const_mul _) fun t ht ↦ ?_
        have ht_ge_sq : Real.sqrt (2 * Real.pi * b) ≤ t := (le_max_right _ _).trans ht.1
        have hratio : Real.sqrt (b / (2 * Real.pi)) ≤ t / (2 * Real.pi) := by
          rw [Real.sqrt_div hb_pos.le]
          have h1 : Real.sqrt (2 * Real.pi * b) / (2 * Real.pi) =
              Real.sqrt b / Real.sqrt (2 * Real.pi) := by
            rw [Real.sqrt_mul h2pi.le, div_eq_div_iff h2pi.ne' (Real.sqrt_pos.mpr h2pi).ne']
            have hsq : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
              Real.mul_self_sqrt h2pi.le
            linear_combination Real.sqrt b * hsq
          rw [← h1]
          exact div_le_div_of_nonneg_right ht_ge_sq h2pi.le
        have hlog_half : Real.log (b / (2 * Real.pi)) / 2 ≤ Real.log (t / (2 * Real.pi)) := by
          calc Real.log (b / (2 * Real.pi)) / 2
              = Real.log (Real.sqrt (b / (2 * Real.pi))) := (Real.log_sqrt (by positivity)).symm
            _ ≤ Real.log (t / (2 * Real.pi)) :=
                Real.log_le_log (Real.sqrt_pos.mpr (div_pos hb_pos h2pi)) hratio
        have hzpow : (Real.log (t / (2 * Real.pi))) ^ k ≤
            (2 : ℝ) ^ r * (Real.log (b / (2 * Real.pi))) ^ k := by
          rw [hkr, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
          have hpow := pow_le_pow_left₀ (by positivity) hlog_half r
          rw [div_pow] at hpow
          have hinv := inv_anti₀ (div_pos (pow_pos hlogb_pos r) (by positivity)) hpow
          rw [inv_div] at hinv
          exact hinv.trans_eq (by ring)
        dsimp only [spWeight]
        rw [mul_div_right_comm, mul_comm ((2 : ℝ) ^ r * _)]
        exact mul_le_mul_of_nonneg_left hzpow (div_nonneg (Real.rpow_nonneg
          (div_nonneg (hM_pos.le.trans ht.1) h2pi.le) _) (hM_pos.le.trans ht.1))
      calc ∫ t in M..b, spWeight c k t / t
          ≤ ((2 : ℝ) ^ r * (Real.log (b / (2 * Real.pi))) ^ k) *
              ∫ t in M..b, (t / (2 * Real.pi)) ^ (c - 1 / 2) / t := by
            simpa only [intervalIntegral.integral_const_mul] using hmono
        _ ≤ ((2 : ℝ) ^ r * (Real.log (b / (2 * Real.pi))) ^ k) *
              (2 * (b / (2 * Real.pi)) ^ (c - 1 / 2)) :=
            mul_le_mul_of_nonneg_left (integral_rpow_div_le hc hM_pos hM_le_b) (by positivity)
        _ = 2 * (2 : ℝ) ^ r * spWeight c k b := by dsimp only [spWeight]; ring
    have hlo : ∫ t in a..M, spWeight c k t / t ≤
        2 * (8 : ℝ) ^ r * ((r.factorial : ℕ) : ℝ) * spWeight c k b := by
      by_cases hMa : M = a
      · rw [hMa, intervalIntegral.integral_same]
        have := spWeight_pos (c := c) (k := k) (ha.trans hab)
        positivity
      · have hM_eq : M = Real.sqrt (2 * Real.pi * b) := by
          dsimp only [M] at hMa ⊢
          rcases max_choice a (Real.sqrt (2 * Real.pi * b)) with h | h
          · exact (hMa h).elim
          · exact h
        have hmono : ∫ t in a..M, spWeight c k t / t ≤
            ∫ t in a..M, (2 : ℝ) ^ r * ((t / (2 * Real.pi)) ^ (c - 1 / 2) / t) := by
          refine intervalIntegral.integral_mono_on hM_ge_a
            ((continuousOn_spWeight_div ha).intervalIntegrable_of_Icc hM_ge_a)
            ((hbase_cont a M ha_pos hM_ge_a).const_mul _) fun t ht ↦ ?_
          have hlog_half : (1 / 2 : ℝ) ≤ Real.log (t / (2 * Real.pi)) :=
            log_two_gt_half.le.trans (log_div_two_pi_ge_log_two (ha.trans ht.1))
          have hzpow : (Real.log (t / (2 * Real.pi))) ^ k ≤ (2 : ℝ) ^ r := by
            rw [hkr, zpow_neg, zpow_natCast]
            have hpow := pow_le_pow_left₀ (by norm_num) hlog_half r
            have hinv := inv_anti₀ (by positivity) hpow
            simpa only [one_div, inv_pow, inv_inv] using hinv
          dsimp only [spWeight]
          rw [mul_div_right_comm, mul_comm ((2 : ℝ) ^ r)]
          exact mul_le_mul_of_nonneg_left hzpow (div_nonneg (Real.rpow_nonneg
            (div_nonneg (ha_pos.le.trans ht.1) h2pi.le) _) (ha_pos.le.trans ht.1))
        set u : ℝ := b / (2 * Real.pi)
        have hu_ge2 : (2 : ℝ) ≤ u := (le_div_iff₀ h2pi).mpr (by linarith)
        have hu_pos : 0 < u := by linarith
        have hM_ratio : M / (2 * Real.pi) = u ^ (1 / 2 : ℝ) := by
          rw [hM_eq, ← Real.sqrt_eq_rpow, Real.sqrt_div hb_pos.le, Real.sqrt_mul h2pi.le]
          field_simp [h2pi.ne', (Real.sqrt_pos.mpr h2pi).ne']
          rw [Real.sq_sqrt h2pi.le]
        have hfact : (Real.log u) ^ r ≤
            (4 : ℝ) ^ r * ((r.factorial : ℕ) : ℝ) * u ^ (1 / 4 : ℝ) := by
          have hy_nn : 0 ≤ Real.log u / 4 :=
            div_nonneg (Real.log_nonneg (by linarith)) (by norm_num)
          have hpf := Real.pow_div_factorial_le_exp (Real.log u / 4) hy_nn r
          have hexp : Real.exp (Real.log u / 4) = u ^ (1 / 4 : ℝ) := by
            rw [Real.rpow_def_of_pos hu_pos]; ring_nf
          rw [hexp, div_pow, div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos r)),
            div_le_iff₀ (by positivity : (0 : ℝ) < (4 : ℝ) ^ r)] at hpf
          linarith
        have hpow_le : u ^ (1 / 4 : ℝ) ≤ u ^ ((c - 1 / 2) / 2) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        have hpow_split : (M / (2 * Real.pi)) ^ (c - 1 / 2) * u ^ ((c - 1 / 2) / 2) =
            u ^ (c - 1 / 2) := by
          rw [hM_ratio, ← Real.rpow_mul hu_pos.le, ← Real.rpow_add hu_pos]
          congr 1; ring
        have hmain_le : (M / (2 * Real.pi)) ^ (c - 1 / 2) ≤
            (4 : ℝ) ^ r * ((r.factorial : ℕ) : ℝ) * spWeight c k b := by
          have h1 : (M / (2 * Real.pi)) ^ (c - 1 / 2) * (Real.log u) ^ r ≤
              (4 : ℝ) ^ r * ((r.factorial : ℕ) : ℝ) * u ^ (c - 1 / 2) := by
            calc (M / (2 * Real.pi)) ^ (c - 1 / 2) * (Real.log u) ^ r
                ≤ (M / (2 * Real.pi)) ^ (c - 1 / 2) *
                    ((4 : ℝ) ^ r * ((r.factorial : ℕ) : ℝ) * u ^ (1 / 4 : ℝ)) :=
                  mul_le_mul_of_nonneg_left hfact (Real.rpow_nonneg (by positivity) _)
              _ ≤ (M / (2 * Real.pi)) ^ (c - 1 / 2) *
                    ((4 : ℝ) ^ r * ((r.factorial : ℕ) : ℝ) * u ^ ((c - 1 / 2) / 2)) := by gcongr
              _ = (4 : ℝ) ^ r * ((r.factorial : ℕ) : ℝ) *
                    ((M / (2 * Real.pi)) ^ (c - 1 / 2) * u ^ ((c - 1 / 2) / 2)) := by ring
              _ = (4 : ℝ) ^ r * ((r.factorial : ℕ) : ℝ) * u ^ (c - 1 / 2) := by rw [hpow_split]
          have hlogr_pos : 0 < (Real.log u) ^ r := pow_pos hlogb_pos r
          rw [spWeight, hkr, zpow_neg, zpow_natCast]
          have h2 := (le_div_iff₀ hlogr_pos).mpr h1
          exact h2.trans_eq (by dsimp only [u]; ring)
        calc ∫ t in a..M, spWeight c k t / t
            ≤ (2 : ℝ) ^ r * ∫ t in a..M, (t / (2 * Real.pi)) ^ (c - 1 / 2) / t := by
              simpa only [intervalIntegral.integral_const_mul] using hmono
          _ ≤ (2 : ℝ) ^ r * (2 * (M / (2 * Real.pi)) ^ (c - 1 / 2)) :=
              mul_le_mul_of_nonneg_left (integral_rpow_div_le hc ha_pos hM_ge_a) (by positivity)
          _ ≤ (2 : ℝ) ^ r * (2 * ((4 : ℝ) ^ r * ((r.factorial : ℕ) : ℝ) * spWeight c k b)) := by
              gcongr
          _ = 2 * (8 : ℝ) ^ r * ((r.factorial : ℕ) : ℝ) * spWeight c k b := by
              rw [show (8 : ℝ) ^ r = (2 : ℝ) ^ r * (4 : ℝ) ^ r by rw [← mul_pow]; norm_num]; ring
    have h2_le_8 : (2 : ℝ) ^ r ≤ (8 : ℝ) ^ r * ((r.factorial : ℕ) : ℝ) := by
      have h1 : (2 : ℝ) ^ r ≤ (8 : ℝ) ^ r := pow_le_pow_left₀ zero_le_two (by norm_num) r
      have h2 : (1 : ℝ) ≤ ((r.factorial : ℕ) : ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos r)
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 8) r]
    have hWb_pos : 0 < spWeight c k b := spWeight_pos (ha.trans hab)
    rw [hsplit]
    nlinarith

private lemma spWeight_totalVar_le {B c a b : ℝ} {k : ℤ} (hc1 : 1 ≤ c) (hcB : c ≤ B)
    (ha : 4 * Real.pi ≤ a) (hab : a ≤ b) :
    ‖(spWeight c k b : ℂ)‖ + ∫ t in a..b, ‖(spWeight' c k t : ℂ)‖ ≤
      (1 + (B + 2 * |(k : ℝ)|) * spWeightIntConst k) * spWeight c k b := by
  have hWb_pos : 0 < spWeight c k b := spWeight_pos (ha.trans hab)
  have hnorm_b : ‖(spWeight c k b : ℂ)‖ = spWeight c k b := by
    rw [Complex.norm_real, Real.norm_of_nonneg hWb_pos.le]
  have hnorm_int : ∫ t in a..b, ‖(spWeight' c k t : ℂ)‖ ≤
      (B + 2 * |(k : ℝ)|) * ∫ t in a..b, spWeight c k t / t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hab
      (((continuousOn_spWeight' (c := c) (k := k) ha).norm.intervalIntegrable_of_Icc hab).congr
        fun t _ ↦ by simp [Complex.norm_real])
      (((continuousOn_spWeight_div ha).intervalIntegrable_of_Icc hab).const_mul _) fun t ht ↦ ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_spWeight'_le hc1 hcB (ha.trans ht.1)
  have hint := integral_spWeight_div_le (c := c) (k := k) hc1 ha hab
  rw [hnorm_b]
  have hC_nn : 0 ≤ B + 2 * |(k : ℝ)| := by linarith [abs_nonneg (k : ℝ)]
  nlinarith

/-- First-derivative Van der Corput bound specialized to `spWeight` and `spPhase`. -/
theorem norm_spIntegral_vdc_first {B c a b lam : ℝ} {k : ℤ} {m : ℕ}
    (hc1 : 1 ≤ c) (hcB : c ≤ B) (hm : 1 ≤ m) (ha : 4 * Real.pi ≤ a) (hab : a ≤ b) (hlam : 0 < lam)
    (hge : (∀ t ∈ Set.Icc a b, lam ≤ Real.log (t / (2 * Real.pi * (m : ℝ)))) ∨
      (∀ t ∈ Set.Icc a b, Real.log (t / (2 * Real.pi * (m : ℝ))) ≤ -lam)) :
    ‖∫ t in a..b, (spWeight c k t : ℂ) * Complex.exp (I * (spPhase m t : ℂ))‖ ≤
      (2 / lam) * (1 + (B + 2 * |(k : ℝ)|) * spWeightIntConst k) * spWeight c k b := by
  have hpos : ∀ t ∈ Set.Icc a b, 0 < t := fun t ht ↦ by linarith [ht.1, Real.pi_pos]
  have hgt : ∀ t ∈ Set.Icc a b, 2 * Real.pi < t := fun t ht ↦ by linarith [ht.1, Real.pi_pos]
  have hinv_int : IntervalIntegrable (fun t : ℝ ↦ 1 / t) volume a b :=
    (continuousOn_const.div continuousOn_id fun t ht ↦
      (hpos t ht).ne').intervalIntegrable_of_Icc hab
  have hg'_int : IntervalIntegrable (fun t : ℝ ↦ (spWeight' c k t : ℂ)) volume a b :=
    (Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_spWeight' ha)).intervalIntegrable_of_Icc hab
  have hbd := norm_integral_mul_exp_I_le_first_deriv hab hlam
    (fun t ht ↦ hasDerivAt_spPhase hm (hpos t ht))
    (fun t ht ↦ hasDerivAt_spPhase' hm (hpos t ht))
    hinv_int hge (Or.inl fun t ht ↦ by positivity [hpos t ht])
    (fun t ht ↦ (hasDerivAt_spWeight (hgt t ht)).ofReal_comp) hg'_int
  exact hbd.trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (spWeight_totalVar_le hc1 hcB ha hab) (by positivity))

/-- Second-derivative Van der Corput bound specialized to `spWeight` and `spPhase`. -/
theorem norm_spIntegral_vdc_second {B c a b : ℝ} {k : ℤ} {m : ℕ}
    (hc1 : 1 ≤ c) (hcB : c ≤ B) (hm : 1 ≤ m) (ha : 4 * Real.pi ≤ a) (hab : a ≤ b) :
    ‖∫ t in a..b, (spWeight c k t : ℂ) * Complex.exp (I * (spPhase m t : ℂ))‖ ≤
      (4 * Real.sqrt 2 * Real.sqrt b) *
        (1 + (B + 2 * |(k : ℝ)|) * spWeightIntConst k) * spWeight c k b := by
  have hpos : ∀ t ∈ Set.Icc a b, 0 < t := fun t ht ↦ by linarith [ht.1, Real.pi_pos]
  have hgt : ∀ t ∈ Set.Icc a b, 2 * Real.pi < t := fun t ht ↦ by linarith [ht.1, Real.pi_pos]
  have hb_pos : 0 < b := by linarith [Real.pi_pos]
  have hinv_int : IntervalIntegrable (fun t : ℝ ↦ 1 / t) volume a b :=
    (continuousOn_const.div continuousOn_id fun t ht ↦
      (hpos t ht).ne').intervalIntegrable_of_Icc hab
  have hg'_int : IntervalIntegrable (fun t : ℝ ↦ (spWeight' c k t : ℂ)) volume a b :=
    (Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_spWeight' ha)).intervalIntegrable_of_Icc hab
  have hbd := norm_integral_mul_exp_I_le_second_deriv hab (div_pos one_pos hb_pos)
    (fun t ht ↦ hasDerivAt_spPhase hm (hpos t ht))
    (fun t ht ↦ hasDerivAt_spPhase' hm (hpos t ht))
    hinv_int (Or.inl fun t ht ↦ one_div_le_one_div_of_le (hpos t ht) ht.2)
    (fun t ht ↦ (hasDerivAt_spWeight (hgt t ht)).ofReal_comp) hg'_int
  have hsqrt_eq : 4 * Real.sqrt 2 / Real.sqrt (1 / b) = 4 * Real.sqrt 2 * Real.sqrt b := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one, div_div_eq_mul_div, div_one]
  rw [hsqrt_eq] at hbd
  refine hbd.trans ?_
  rw [mul_assoc (4 * Real.sqrt 2 * Real.sqrt b)]
  exact mul_le_mul_of_nonneg_left (spWeight_totalVar_le hc1 hcB ha hab) (by positivity)

/-! ### Section 2: Exact Morse window stationary phase evaluation -/

private noncomputable def spMorseF (c L : ℝ) (k : ℤ) (x : ℝ) : ℝ :=
  Real.exp ((c - 1 / 2) * x) * (1 + x / L) ^ k - (Real.sqrt (morseQ x))⁻¹

private noncomputable def spMorseF' (c L : ℝ) (k : ℤ) (x : ℝ) : ℝ :=
  Real.exp ((c - 1 / 2) * x) * (1 + x / L) ^ k * (c - 1 / 2 + (k : ℝ) / (L + x)) +
    morseQ' x / (2 * morseQ x * Real.sqrt (morseQ x))

private noncomputable def spMorseF'' (c L : ℝ) (k : ℤ) (x : ℝ) : ℝ :=
  Real.exp ((c - 1 / 2) * x) * (1 + x / L) ^ k *
      ((c - 1 / 2 + (k : ℝ) / (L + x)) ^ 2 - (k : ℝ) / (L + x) ^ 2) +
    (2 * morseQ'' x * morseQ x - 3 * morseQ' x ^ 2) /
      (4 * morseQ x ^ 2 * Real.sqrt (morseQ x))

private lemma hasDerivAt_spMorseF {c L x : ℝ} {k : ℤ} (hL : 2 / 3 < L) (hx : |x| ≤ 1 / 2) :
    HasDerivAt (spMorseF c L k) (spMorseF' c L k x) x := by
  have hx_lo : -(1 / 2 : ℝ) ≤ x := (abs_le.mp hx).1
  have hLx_pos : 0 < L + x := by linarith
  have h1xL_pos : 0 < 1 + x / L := by
    have : 1 + x / L = (L + x) / L := by field_simp [show L ≠ 0 by linarith]
    rw [this]; exact div_pos hLx_pos (by linarith)
  have hQ_pos : 0 < morseQ x :=
    (Real.exp_pos (-1)).trans_le (morseQ_bounds (hx.trans (by norm_num))).1
  have hsQ_pos : 0 < Real.sqrt (morseQ x) := Real.sqrt_pos.mpr hQ_pos
  have he : HasDerivAt (fun y : ℝ ↦ Real.exp ((c - 1 / 2) * y))
      ((c - 1 / 2) * Real.exp ((c - 1 / 2) * x)) x := by
    have h1 : HasDerivAt (fun y : ℝ ↦ (c - 1 / 2) * y) (c - 1 / 2) x := by
      simpa using (hasDerivAt_id x).const_mul (c - 1 / 2)
    refine h1.exp.congr_deriv ?_; ring
  have hp : HasDerivAt (fun y : ℝ ↦ (1 + y / L) ^ k)
      ((k : ℝ) * (1 + x / L) ^ k / (L + x)) x := by
    have h1 : HasDerivAt (fun y : ℝ ↦ 1 + y / L) (1 / L) x := by
      simpa using ((hasDerivAt_id x).div_const L).const_add 1
    refine ((hasDerivAt_zpow k (1 + x / L) (Or.inl h1xL_pos.ne')).comp x h1).congr_deriv ?_
    rw [zpow_sub_one₀ h1xL_pos.ne']
    have hLne : L ≠ 0 := by linarith
    have h1xL : 1 + x / L = (L + x) / L := by field_simp [hLne]
    rw [h1xL]; field_simp [hLne, hLx_pos.ne']
  have hsqrt_d : HasDerivAt (fun y : ℝ ↦ Real.sqrt (morseQ y))
      (morseQ' x / (2 * Real.sqrt (morseQ x))) x := by
    refine ((Real.hasDerivAt_sqrt hQ_pos.ne').comp x (hasDerivAt_morseQ x)).congr_deriv ?_; ring
  have hq : HasDerivAt (fun y : ℝ ↦ (Real.sqrt (morseQ y))⁻¹)
      (-(morseQ' x / (2 * morseQ x * Real.sqrt (morseQ x)))) x := by
    refine (hsqrt_d.inv hsQ_pos.ne').congr_deriv ?_
    have hsq : Real.sqrt (morseQ x) ^ 2 = morseQ x := Real.sq_sqrt hQ_pos.le
    field_simp [hsQ_pos.ne', hQ_pos.ne']
    rw [hsq]
  refine ((he.mul hp).sub hq).congr_deriv ?_
  dsimp only [spMorseF']
  ring

private lemma hasDerivAt_spMorseF' {c L x : ℝ} {k : ℤ} (hL : 2 / 3 < L) (hx : |x| ≤ 1 / 2) :
    HasDerivAt (spMorseF' c L k) (spMorseF'' c L k x) x := by
  have hx_lo : -(1 / 2 : ℝ) ≤ x := (abs_le.mp hx).1
  have hLx_pos : 0 < L + x := by linarith
  have h1xL_pos : 0 < 1 + x / L := by
    have : 1 + x / L = (L + x) / L := by field_simp [show L ≠ 0 by linarith]
    rw [this]; exact div_pos hLx_pos (by linarith)
  have hQ_pos : 0 < morseQ x :=
    (Real.exp_pos (-1)).trans_le (morseQ_bounds (hx.trans (by norm_num))).1
  have hsQ_pos : 0 < Real.sqrt (morseQ x) := Real.sqrt_pos.mpr hQ_pos
  have he : HasDerivAt (fun y : ℝ ↦ Real.exp ((c - 1 / 2) * y))
      ((c - 1 / 2) * Real.exp ((c - 1 / 2) * x)) x := by
    have h1 : HasDerivAt (fun y : ℝ ↦ (c - 1 / 2) * y) (c - 1 / 2) x := by
      simpa using (hasDerivAt_id x).const_mul (c - 1 / 2)
    refine h1.exp.congr_deriv ?_; ring
  have hp : HasDerivAt (fun y : ℝ ↦ (1 + y / L) ^ k)
      ((k : ℝ) * (1 + x / L) ^ k / (L + x)) x := by
    have h1 : HasDerivAt (fun y : ℝ ↦ 1 + y / L) (1 / L) x := by
      simpa using ((hasDerivAt_id x).div_const L).const_add 1
    refine ((hasDerivAt_zpow k (1 + x / L) (Or.inl h1xL_pos.ne')).comp x h1).congr_deriv ?_
    rw [zpow_sub_one₀ h1xL_pos.ne']
    have hLne : L ≠ 0 := by linarith
    have h1xL : 1 + x / L = (L + x) / L := by field_simp [hLne]
    rw [h1xL]; field_simp [hLne, hLx_pos.ne']
  have hfac : HasDerivAt (fun y : ℝ ↦ c - 1 / 2 + (k : ℝ) / (L + y))
      (-(k : ℝ) / (L + x) ^ 2) x := by
    have h1 : HasDerivAt (fun y : ℝ ↦ L + y) 1 x := (hasDerivAt_id x).const_add L
    refine ((h1.inv hLx_pos.ne').const_mul (k : ℝ) |>.const_add (c - 1 / 2)).congr_deriv ?_
    simp only [div_eq_mul_inv]; ring
  have hsqrt_d : HasDerivAt (fun y : ℝ ↦ Real.sqrt (morseQ y))
      (morseQ' x / (2 * Real.sqrt (morseQ x))) x := by
    refine ((Real.hasDerivAt_sqrt hQ_pos.ne').comp x (hasDerivAt_morseQ x)).congr_deriv ?_; ring
  have hden_d : HasDerivAt (fun y : ℝ ↦ 2 * morseQ y * Real.sqrt (morseQ y))
      (3 * morseQ' x * Real.sqrt (morseQ x)) x := by
    refine (((hasDerivAt_morseQ x).const_mul 2).mul hsqrt_d).congr_deriv ?_
    have hsq : Real.sqrt (morseQ x) ^ 2 = morseQ x := Real.sq_sqrt hQ_pos.le
    field_simp [hsQ_pos.ne']
    rw [hsq]; ring
  have hq : HasDerivAt (fun y : ℝ ↦ morseQ' y / (2 * morseQ y * Real.sqrt (morseQ y)))
      ((2 * morseQ'' x * morseQ x - 3 * morseQ' x ^ 2) /
        (4 * morseQ x ^ 2 * Real.sqrt (morseQ x))) x := by
    refine ((hasDerivAt_morseQ' x).div hden_d (by positivity)).congr_deriv ?_
    field_simp [hsQ_pos.ne', hQ_pos.ne']; ring
  refine (((he.mul hp).mul hfac).add hq).congr_deriv ?_
  dsimp only [spMorseF'', Pi.mul_apply]
  field_simp [hLx_pos.ne']; ring

private lemma abs_one_add_div_zpow_le {L y : ℝ} {k : ℤ} (hL : 2 / 3 < L) (hy : |y| ≤ 1 / 3) :
    |(1 + y / L) ^ k| ≤ (2 : ℝ) ^ k.natAbs := by
  have hy_lo : -(1 / 3 : ℝ) ≤ y := (abs_le.mp hy).1
  have hy_hi : y ≤ 1 / 3 := (abs_le.mp hy).2
  have h1yL_lo : (1 / 2 : ℝ) ≤ 1 + y / L := by
    rw [show 1 + y / L = (L + y) / L by field_simp [show L ≠ 0 by linarith],
      le_div_iff₀ (by linarith)]
    linarith
  have h1yL_hi : 1 + y / L ≤ 2 := by
    rw [show 1 + y / L = (L + y) / L by field_simp [show L ≠ 0 by linarith],
      div_le_iff₀ (by linarith)]
    linarith
  rw [abs_of_pos (zpow_pos (by linarith) k)]
  cases k with
  | ofNat n => simpa using pow_le_pow_left₀ (by linarith) h1yL_hi n
  | negSucc n =>
    rw [zpow_negSucc, Int.natAbs_negSucc]
    have hpow := pow_le_pow_left₀ (by norm_num) h1yL_lo (n + 1)
    have hinv := inv_anti₀ (by positivity) hpow
    simpa only [one_div, inv_pow, inv_inv] using hinv

private lemma abs_spMorseF'_le {B c L y : ℝ} {k : ℤ} (hc : c ∈ Set.Icc (1 : ℝ) B)
    (hL : 2 / 3 < L) (hy : |y| ≤ 1 / 3) :
    |spMorseF' c L k y| ≤
      Real.exp B * (2 : ℝ) ^ k.natAbs * (B + 3 * |(k : ℝ)|) + Real.exp 1 * Real.exp 2 := by
  have hy_lo : -(1 / 3 : ℝ) ≤ y := (abs_le.mp hy).1
  have hy_hi : y ≤ 1 / 3 := (abs_le.mp hy).2
  have hLy_ge : (1 / 3 : ℝ) ≤ L + y := by linarith
  have hexp : Real.exp ((c - 1 / 2) * y) ≤ Real.exp B :=
    Real.exp_le_exp.mpr (by nlinarith [hc.1, hc.2])
  have hfac : |c - 1 / 2 + (k : ℝ) / (L + y)| ≤ B + 3 * |(k : ℝ)| := by
    calc |c - 1 / 2 + (k : ℝ) / (L + y)|
        ≤ |c - 1 / 2| + |(k : ℝ)| / |L + y| := by rw [← abs_div]; exact abs_add_le _ _
      _ ≤ B + |(k : ℝ)| / (1 / 3) := by
          rw [abs_of_nonneg (by linarith [hc.1]), abs_of_pos (by linarith : (0 : ℝ) < L + y)]
          exact add_le_add (by linarith [hc.2])
            (div_le_div_of_nonneg_left (abs_nonneg (k : ℝ)) (by norm_num) hLy_ge)
      _ = B + 3 * |(k : ℝ)| := by ring
  have hQb := morseQ_bounds (hy.trans (by norm_num))
  have hQ_pos : 0 < morseQ y := (Real.exp_pos (-1)).trans_le hQb.1
  have hQ_part : |morseQ' y / (2 * morseQ y * Real.sqrt (morseQ y))| ≤
      Real.exp 1 * Real.exp 2 := by
    rw [abs_of_nonneg (div_nonneg hQb.2.2.1 (by positivity))]
    have hsQ : Real.exp (-1) ≤ Real.sqrt (morseQ y) := by
      calc Real.exp (-1) ≤ Real.sqrt (Real.exp (-1)) := by
            have h1 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
            rw [Real.le_sqrt (Real.exp_pos _).le (Real.exp_pos _).le]
            nlinarith [Real.exp_pos (-1)]
        _ ≤ Real.sqrt (morseQ y) := Real.sqrt_le_sqrt hQb.1
    have hden_ge : Real.exp (-2) ≤ 2 * morseQ y * Real.sqrt (morseQ y) := by
      calc Real.exp (-2) = Real.exp (-1) * Real.exp (-1) := by rw [← Real.exp_add]; norm_num
        _ ≤ morseQ y * Real.sqrt (morseQ y) := mul_le_mul hQb.1 hsQ (Real.exp_pos _).le hQ_pos.le
        _ ≤ 2 * morseQ y * Real.sqrt (morseQ y) := by nlinarith [Real.sqrt_nonneg (morseQ y)]
    calc morseQ' y / (2 * morseQ y * Real.sqrt (morseQ y))
        ≤ Real.exp 1 / Real.exp (-2) := div_le_div₀ (Real.exp_pos 1).le hQb.2.2.2.1
          (Real.exp_pos (-2)) hden_ge
      _ = Real.exp 1 * Real.exp 2 := by rw [Real.exp_neg, div_inv_eq_mul]
  dsimp only [spMorseF']
  refine (abs_add_le _ _).trans (add_le_add ?_ hQ_part)
  rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul (mul_le_mul hexp (abs_one_add_div_zpow_le hL hy) (abs_nonneg _)
    (Real.exp_pos B).le) hfac (abs_nonneg _) (by positivity)

private lemma abs_spMorseF''_le {B c L y : ℝ} {k : ℤ} (hc : c ∈ Set.Icc (1 : ℝ) B)
    (hL : 2 / 3 < L) (hy : |y| ≤ 1 / 3) :
    |spMorseF'' c L k y| ≤
      Real.exp B * (2 : ℝ) ^ k.natAbs * ((B + 3 * |(k : ℝ)|) ^ 2 + 9 * |(k : ℝ)|) +
        5 * Real.exp 2 * Real.exp 3 := by
  have hy_lo : -(1 / 3 : ℝ) ≤ y := (abs_le.mp hy).1
  have hy_hi : y ≤ 1 / 3 := (abs_le.mp hy).2
  have hLy_ge : (1 / 3 : ℝ) ≤ L + y := by linarith
  have hexp : Real.exp ((c - 1 / 2) * y) ≤ Real.exp B :=
    Real.exp_le_exp.mpr (by nlinarith [hc.1, hc.2])
  have hfac1 : |c - 1 / 2 + (k : ℝ) / (L + y)| ≤ B + 3 * |(k : ℝ)| := by
    calc |c - 1 / 2 + (k : ℝ) / (L + y)|
        ≤ |c - 1 / 2| + |(k : ℝ)| / |L + y| := by rw [← abs_div]; exact abs_add_le _ _
      _ ≤ B + |(k : ℝ)| / (1 / 3) := by
          rw [abs_of_nonneg (by linarith [hc.1]), abs_of_pos (by linarith : (0 : ℝ) < L + y)]
          exact add_le_add (by linarith [hc.2])
            (div_le_div_of_nonneg_left (abs_nonneg (k : ℝ)) (by norm_num) hLy_ge)
      _ = B + 3 * |(k : ℝ)| := by ring
  have hfac2 : |(c - 1 / 2 + (k : ℝ) / (L + y)) ^ 2 - (k : ℝ) / (L + y) ^ 2| ≤
      (B + 3 * |(k : ℝ)|) ^ 2 + 9 * |(k : ℝ)| := by
    have hsq_ge : (1 / 3 : ℝ) ^ 2 ≤ (L + y) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hLy_ge 2
    have hsq_pos : 0 < (L + y) ^ 2 := sq_pos_of_pos (by linarith)
    calc |(c - 1 / 2 + (k : ℝ) / (L + y)) ^ 2 - (k : ℝ) / (L + y) ^ 2|
        ≤ |(c - 1 / 2 + (k : ℝ) / (L + y)) ^ 2| + |(k : ℝ) / (L + y) ^ 2| := abs_sub _ _
      _ = |c - 1 / 2 + (k : ℝ) / (L + y)| ^ 2 + |(k : ℝ)| / (L + y) ^ 2 := by
          rw [abs_pow, abs_div, abs_of_pos hsq_pos]
      _ ≤ (B + 3 * |(k : ℝ)|) ^ 2 + |(k : ℝ)| / (1 / 3) ^ 2 :=
          add_le_add (pow_le_pow_left₀ (abs_nonneg _) hfac1 2)
            (div_le_div_of_nonneg_left (abs_nonneg (k : ℝ)) (by norm_num) hsq_ge)
      _ = (B + 3 * |(k : ℝ)|) ^ 2 + 9 * |(k : ℝ)| := by ring
  have hQb := morseQ_bounds (hy.trans (by norm_num))
  have hQ_pos : 0 < morseQ y := (Real.exp_pos (-1)).trans_le hQb.1
  have hQ_part : |(2 * morseQ'' y * morseQ y - 3 * morseQ' y ^ 2) /
      (4 * morseQ y ^ 2 * Real.sqrt (morseQ y))| ≤ 5 * Real.exp 2 * Real.exp 3 := by
    have hden_pos : 0 < 4 * morseQ y ^ 2 * Real.sqrt (morseQ y) := by positivity
    rw [abs_div, abs_of_pos hden_pos]
    have hnum : |2 * morseQ'' y * morseQ y - 3 * morseQ' y ^ 2| ≤ 5 * Real.exp 2 := by
      have he2 : Real.exp 1 * Real.exp 1 = Real.exp 2 := by rw [← Real.exp_add]; norm_num
      have h1 : |2 * morseQ'' y * morseQ y| ≤ 2 * Real.exp 2 := by
        rw [abs_of_nonneg (mul_nonneg (mul_nonneg zero_le_two hQb.2.2.2.2.1) hQ_pos.le)]
        calc 2 * morseQ'' y * morseQ y ≤ 2 * Real.exp 1 * Real.exp 1 := by
              have := mul_le_mul hQb.2.2.2.2.2 hQb.2.1 hQ_pos.le (Real.exp_pos 1).le
              linarith
          _ = 2 * Real.exp 2 := by rw [mul_assoc, he2]
      have h2 : |3 * morseQ' y ^ 2| ≤ 3 * Real.exp 2 := by
        rw [abs_of_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))]
        have hsq : morseQ' y ^ 2 ≤ Real.exp 1 ^ 2 :=
          pow_le_pow_left₀ hQb.2.2.1 hQb.2.2.2.1 2
        have he2' : Real.exp 1 ^ 2 = Real.exp 2 := by rw [sq, he2]
        rw [he2'] at hsq; linarith
      exact (abs_sub _ _).trans (by linarith)
    have hsQ : Real.exp (-1) ≤ Real.sqrt (morseQ y) := by
      calc Real.exp (-1) ≤ Real.sqrt (Real.exp (-1)) := by
            have h1 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
            rw [Real.le_sqrt (Real.exp_pos _).le (Real.exp_pos _).le]
            nlinarith [Real.exp_pos (-1)]
        _ ≤ Real.sqrt (morseQ y) := Real.sqrt_le_sqrt hQb.1
    have hQ2 : Real.exp (-2) ≤ morseQ y ^ 2 := by
      calc Real.exp (-2) = Real.exp (-1) ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
        _ ≤ morseQ y ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le hQb.1 2
    have hden_ge : Real.exp (-3) ≤ 4 * morseQ y ^ 2 * Real.sqrt (morseQ y) := by
      calc Real.exp (-3) = Real.exp (-2) * Real.exp (-1) := by rw [← Real.exp_add]; norm_num
        _ ≤ morseQ y ^ 2 * Real.sqrt (morseQ y) :=
            mul_le_mul hQ2 hsQ (Real.exp_pos _).le (sq_nonneg _)
        _ ≤ 4 * morseQ y ^ 2 * Real.sqrt (morseQ y) := by
            nlinarith [sq_nonneg (morseQ y), Real.sqrt_nonneg (morseQ y)]
    calc |2 * morseQ'' y * morseQ y - 3 * morseQ' y ^ 2| /
          (4 * morseQ y ^ 2 * Real.sqrt (morseQ y))
        ≤ 5 * Real.exp 2 / Real.exp (-3) :=
          div_le_div₀ (by positivity) hnum (Real.exp_pos (-3)) hden_ge
      _ = 5 * Real.exp 2 * Real.exp 3 := by rw [Real.exp_neg, div_inv_eq_mul]
  dsimp only [spMorseF'']
  refine (abs_add_le _ _).trans (add_le_add ?_ hQ_part)
  rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul (mul_le_mul hexp (abs_one_add_div_zpow_le hL hy) (abs_nonneg _)
    (Real.exp_pos B).le) hfac2 (abs_nonneg _) (by positivity)

private lemma continuousOn_spMorseF' {c L : ℝ} {k : ℤ} (hL : 2 / 3 < L) :
    ContinuousOn (spMorseF' c L k) (Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) := by
  refine ContinuousOn.add ?_ ?_
  · refine ContinuousOn.mul (ContinuousOn.mul ?_ ?_) ?_
    · exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    · refine (continuousOn_const.add (continuousOn_id.div_const L)).zpow₀ k fun y hy ↦ Or.inl ?_
      change 1 + y / L ≠ 0
      have hLne : L ≠ 0 := by linarith
      rw [show 1 + y / L = (L + y) / L by field_simp [hLne]]
      exact (div_pos (by linarith [hy.1]) (by linarith)).ne'
    · exact continuousOn_const.add (continuousOn_const.div
        (continuousOn_const.add continuousOn_id) fun y hy ↦ (by linarith [hy.1] : 0 < L + y).ne')
  · refine continuous_morseQ'.continuousOn.div ?_ fun y hy ↦ ?_
    · exact (continuousOn_const.mul continuous_morseQ.continuousOn).mul
        continuous_morseQ.sqrt.continuousOn
    · have hQ : 0 < morseQ y :=
        (Real.exp_pos (-1)).trans_le (morseQ_bounds ((abs_le.mpr hy).trans (by norm_num))).1
      positivity

private lemma continuousOn_spMorseF'' {c L : ℝ} {k : ℤ} (hL : 2 / 3 < L) :
    ContinuousOn (spMorseF'' c L k) (Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) := by
  refine ContinuousOn.add ?_ ?_
  · refine ContinuousOn.mul (ContinuousOn.mul ?_ ?_) ?_
    · exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    · refine (continuousOn_const.add (continuousOn_id.div_const L)).zpow₀ k fun y hy ↦ Or.inl ?_
      change 1 + y / L ≠ 0
      have hLne : L ≠ 0 := by linarith
      rw [show 1 + y / L = (L + y) / L by field_simp [hLne]]
      exact (div_pos (by linarith [hy.1]) (by linarith)).ne'
    · refine ContinuousOn.sub ?_ ?_
      · exact (continuousOn_const.add (continuousOn_const.div
          (continuousOn_const.add continuousOn_id) fun y hy ↦
            (by linarith [hy.1] : 0 < L + y).ne')).pow 2
      · exact continuousOn_const.div ((continuousOn_const.add continuousOn_id).pow 2)
          fun y hy ↦ pow_ne_zero 2 (by linarith [hy.1] : 0 < L + y).ne'
  · refine ContinuousOn.div ?_ ?_ fun y hy ↦ ?_
    · exact ((continuousOn_const.mul continuous_morseQ''.continuousOn).mul
        continuous_morseQ.continuousOn).sub
        (continuousOn_const.mul (continuous_morseQ'.continuousOn.pow 2))
    · exact (continuousOn_const.mul (continuous_morseQ.continuousOn.pow 2)).mul
        continuous_morseQ.sqrt.continuousOn
    · have hQ : 0 < morseQ y :=
        (Real.exp_pos (-1)).trans_le (morseQ_bounds ((abs_le.mpr hy).trans (by norm_num))).1
      positivity

/-- **Local Morse stationary phase reduction**: on any subinterval `[a, b]` around the
stationary point `t₀ = 2 * π * m` (`m ≥ 2`) with `(3 / 4) * t₀ ≤ a ≤ t₀ ≤ b ≤ (4 / 3) * t₀`,
the oscillatory integral `∫ t in a..b, spWeight c k t * exp (I * spPhase m t)` agrees with the
rectified Fresnel integral
`spWeight c k t₀ * exp (-I * π / 4) * t₀ * ∫_{v a}^{v b} exp (I * (t₀ / 2) * u^2)`
up to `C(B, k) * spWeight c k t₀` uniformly for `c ∈ [1, B]`. -/
theorem norm_stationaryPhase_window_sub_le {B : ℝ} (hB : 1 ≤ B) (k : ℤ) :
    ∃ C > 0, ∀ c ∈ Set.Icc (1 : ℝ) B, ∀ m : ℕ, 2 ≤ m → ∀ a b : ℝ,
      let t₀ : ℝ := 2 * Real.pi * (m : ℝ)
      let v : ℝ → ℝ := fun t ↦ Real.log (t / t₀) * Real.sqrt (morseQ (Real.log (t / t₀)))
      (3 / 4) * t₀ ≤ a → a ≤ t₀ → t₀ ≤ b → b ≤ (4 / 3) * t₀ →
      ‖(∫ t in a..b, (spWeight c k t : ℂ) * Complex.exp (I * (spPhase m t : ℂ))) -
          (spWeight c k t₀ : ℂ) * Complex.exp (-(I * ((Real.pi / 4 : ℝ) : ℂ))) *
            (t₀ : ℂ) * (∫ u in (v a)..(v b),
              Complex.exp (I * ((t₀ / 2 : ℝ) : ℂ) * (u : ℂ) ^ 2))‖ ≤
        C * spWeight c k t₀ := by
  set M₁ : ℝ := Real.exp B * (2 : ℝ) ^ k.natAbs * (B + 3 * |(k : ℝ)|) +
    Real.exp 1 * Real.exp 2
  set M₂ : ℝ := Real.exp B * (2 : ℝ) ^ k.natAbs * ((B + 3 * |(k : ℝ)|) ^ 2 + 9 * |(k : ℝ)|) +
    5 * Real.exp 2 * Real.exp 3
  refine ⟨2 * M₁ + M₂, by positivity, fun c hc m hm a b ha_lo ha_le hb_ge hb_hi ↦ ?_⟩
  set t₀ : ℝ := 2 * Real.pi * (m : ℝ)
  let v : ℝ → ℝ := fun t ↦ Real.log (t / t₀) * Real.sqrt (morseQ (Real.log (t / t₀)))
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have ht₀_pos : 0 < t₀ := by dsimp only [t₀]; positivity
  have ht₀_ge : 4 * Real.pi ≤ t₀ := by
    dsimp only [t₀]; have : (2 : ℝ) ≤ m := Nat.ofNat_le_cast.mpr hm; nlinarith [Real.pi_pos]
  have hab : a ≤ b := ha_le.trans hb_ge
  have ha_pos : 0 < a := by linarith
  set L : ℝ := Real.log (m : ℝ)
  have hL_ge : Real.log 2 ≤ L := Real.log_le_log zero_lt_two (Nat.ofNat_le_cast.mpr hm)
  have hL_gt : (2 / 3 : ℝ) < L := log_two_gt_two_thirds.trans_le hL_ge
  have hlog_bound : ∀ t ∈ Set.Icc a b, |Real.log (t / t₀)| ≤ 1 / 3 := fun t ht ↦ by
    have hlo : (3 / 4 : ℝ) ≤ t / t₀ := (le_div_iff₀ ht₀_pos).mpr (ha_lo.trans ht.1)
    have hhi : t / t₀ ≤ 4 / 3 := (div_le_iff₀ ht₀_pos).mpr (ht.2.trans hb_hi)
    have hup : Real.log (t / t₀) ≤ 1 / 3 :=
      (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have hdn : -(1 / 3 : ℝ) ≤ Real.log (t / t₀) := by
      have h1 : Real.log (t₀ / t) ≤ 1 / 3 := by
        have ht_pos : 0 < t := ha_pos.trans_le ht.1
        have hle : t₀ / t ≤ 4 / 3 := (div_le_iff₀ ht_pos).mpr (by linarith [ha_lo.trans ht.1])
        exact (Real.log_le_sub_one_of_pos (div_pos ht₀_pos ht_pos)).trans (by linarith)
      rw [Real.log_div ht₀_pos.ne' (ha_pos.trans_le ht.1).ne'] at h1
      rw [Real.log_div (ha_pos.trans_le ht.1).ne' ht₀_pos.ne']
      linarith
    exact abs_le.mpr ⟨hdn, hup⟩
  let G : ℝ → ℝ := fun x ↦ ∫ θ in (0 : ℝ)..1, spMorseF' c L k (θ * x)
  let G' : ℝ → ℝ := fun x ↦ ∫ θ in (0 : ℝ)..1, θ * spMorseF'' c L k (θ * x)
  have hbox : ∀ p ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Set.Icc (0 : ℝ) 1,
      p.2 * p.1 ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := fun p hp ↦ by
    refine abs_le.mp ?_
    rw [abs_mul, abs_of_nonneg hp.2.1]
    have h1 : |p.1| ≤ 1 / 2 := abs_le.mpr hp.1
    nlinarith [hp.2.2, abs_nonneg p.1]
  have hF'_cont : ContinuousOn (fun p : ℝ × ℝ ↦ spMorseF' c L k (p.2 * p.1))
      (Set.Icc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Set.Icc (0 : ℝ) 1) :=
    (continuousOn_spMorseF' hL_gt).comp (continuous_snd.mul continuous_fst).continuousOn hbox
  have hF''_cont : ContinuousOn (fun p : ℝ × ℝ ↦ p.2 * spMorseF'' c L k (p.2 * p.1))
      (Set.Icc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Set.Icc (0 : ℝ) 1) :=
    continuous_snd.continuousOn.mul
      ((continuousOn_spMorseF'' hL_gt).comp (continuous_snd.mul continuous_fst).continuousOn hbox)
  have hG'_cont : ContinuousOn G' (Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) :=
    continuousOn_intervalIntegral_zero_one hF''_cont
  have hG_deriv : ∀ x : ℝ, |x| ≤ 1 / 3 → HasDerivAt G (G' x) x := fun x hx ↦ by
    have hx_oo : x ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) :=
      ⟨by linarith [(abs_le.mp hx).1], by linarith [(abs_le.mp hx).2]⟩
    refine hasDerivAt_intervalIntegral_zero_one (f := fun y θ ↦ spMorseF' c L k (θ * y))
      (f' := fun y θ ↦ θ * spMorseF'' c L k (θ * y)) hx_oo hF'_cont hF''_cont fun y hy θ hθ ↦ ?_
    have hθy : |θ * y| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_nonneg hθ.1]
      have hy' : |y| ≤ 1 / 2 := abs_le.mpr ⟨hy.1.le, hy.2.le⟩
      nlinarith [hθ.2, abs_nonneg y]
    have hlin : HasDerivAt (fun z : ℝ ↦ θ * z) θ y := by
      simpa using (hasDerivAt_id y).const_mul θ
    refine ((hasDerivAt_spMorseF' hL_gt hθy).comp y hlin).congr_deriv ?_; ring
  have hF_eq : ∀ x : ℝ, |x| ≤ 1 / 3 → spMorseF c L k x = x * G x := fun x hx ↦ by
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun u : ℝ ↦ spMorseF c L k (u * x)) (x * spMorseF' c L k (θ * x)) θ := by
      intro θ hθ; rw [Set.uIcc_of_le zero_le_one] at hθ
      have hθx : |θ * x| ≤ 1 / 2 := by
        rw [abs_mul, abs_of_nonneg hθ.1]; nlinarith [hθ.2, abs_nonneg x]
      have hlin : HasDerivAt (fun u : ℝ ↦ u * x) x θ := by
        simpa using (hasDerivAt_id θ).mul_const x
      refine ((hasDerivAt_spMorseF hL_gt hθx).comp θ hlin).congr_deriv ?_; ring
    have hint_f : IntervalIntegrable (fun θ : ℝ ↦ x * spMorseF' c L k (θ * x)) volume 0 1 := by
      refine IntervalIntegrable.const_mul ?_ x
      have hc1 : ContinuousOn (fun θ : ℝ ↦ spMorseF' c L k (θ * x)) (Set.Icc (0 : ℝ) 1) :=
        hF'_cont.comp (continuousOn_const.prodMk continuousOn_id) fun θ hθ ↦
          ⟨⟨by linarith [(abs_le.mp hx).1], by linarith [(abs_le.mp hx).2]⟩, hθ⟩
      exact hc1.intervalIntegrable_of_Icc zero_le_one
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_f
    rw [intervalIntegral.integral_const_mul] at hftc
    have hF0 : spMorseF c L k 0 = 0 := by simp [spMorseF]
    rw [one_mul, zero_mul, hF0, sub_zero] at hftc
    exact hftc.symm
  have hG_le : ∀ x : ℝ, |x| ≤ 1 / 3 → |G x| ≤ M₁ := fun x hx ↦ by
    have h1 : |G x| ≤ ∫ θ in (0 : ℝ)..1, |spMorseF' c L k (θ * x)| := by
      simpa only [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_integral_norm
          (f := fun θ : ℝ ↦ spMorseF' c L k (θ * x)) zero_le_one
    have hc1 : ContinuousOn (fun θ : ℝ ↦ |spMorseF' c L k (θ * x)|) (Set.Icc (0 : ℝ) 1) :=
      (hF'_cont.comp (continuousOn_const.prodMk continuousOn_id) fun θ hθ ↦
        ⟨⟨by linarith [(abs_le.mp hx).1], by linarith [(abs_le.mp hx).2]⟩, hθ⟩).abs
    refine h1.trans ((intervalIntegral.integral_mono_on zero_le_one
      (hc1.intervalIntegrable_of_Icc zero_le_one) (intervalIntegrable_const (c := M₁))
      fun θ hθ ↦ abs_spMorseF'_le hc hL_gt (by
        rw [abs_mul, abs_of_nonneg hθ.1]; nlinarith [hθ.2, abs_nonneg x])).trans_eq (by simp))
  have hG'_le : ∀ x : ℝ, |x| ≤ 1 / 3 → |G' x| ≤ M₂ := fun x hx ↦ by
    have h1 : |G' x| ≤ ∫ θ in (0 : ℝ)..1, |θ * spMorseF'' c L k (θ * x)| := by
      simpa only [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_integral_norm
          (f := fun θ : ℝ ↦ θ * spMorseF'' c L k (θ * x)) zero_le_one
    have hc1 : ContinuousOn (fun θ : ℝ ↦ |θ * spMorseF'' c L k (θ * x)|) (Set.Icc (0 : ℝ) 1) :=
      (hF''_cont.comp (continuousOn_const.prodMk continuousOn_id) fun θ hθ ↦
        ⟨⟨by linarith [(abs_le.mp hx).1], by linarith [(abs_le.mp hx).2]⟩, hθ⟩).abs
    refine h1.trans ((intervalIntegral.integral_mono_on zero_le_one
      (hc1.intervalIntegrable_of_Icc zero_le_one) (intervalIntegrable_const (c := M₂))
      fun θ hθ ↦ ?_).trans_eq (by simp))
    rw [abs_mul, abs_of_nonneg hθ.1]
    have hb : |spMorseF'' c L k (θ * x)| ≤ M₂ := abs_spMorseF''_le hc hL_gt
      (by rw [abs_mul, abs_of_nonneg hθ.1]; nlinarith [hθ.2, abs_nonneg x])
    nlinarith [hθ.1, hθ.2, abs_nonneg (spMorseF'' c L k (θ * x))]
  have hwt_split : ∀ t ∈ Set.Icc a b,
      spWeight c k t =
        spWeight c k t₀ * (Real.sqrt (morseQ (Real.log (t / t₀))))⁻¹ +
          spWeight c k t₀ * (Real.log (t / t₀) * G (Real.log (t / t₀))) := fun t ht ↦ by
    have ht_pos : 0 < t := ha_pos.trans_le ht.1
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have hrel : spWeight c k t =
        spWeight c k t₀ * (Real.exp ((c - 1 / 2) * Real.log (t / t₀)) *
          (1 + Real.log (t / t₀) / L) ^ k) := by
      have h1 : (t / (2 * Real.pi)) ^ (c - 1 / 2) =
          (t₀ / (2 * Real.pi)) ^ (c - 1 / 2) * Real.exp ((c - 1 / 2) * Real.log (t / t₀)) := by
        rw [mul_comm (c - 1 / 2), ← Real.rpow_def_of_pos (div_pos ht_pos ht₀_pos),
          ← Real.mul_rpow (div_nonneg ht₀_pos.le h2pi.le) (div_nonneg ht_pos.le ht₀_pos.le)]
        congr 1; field_simp [ht₀_pos.ne', h2pi.ne']
      have h2 : Real.log (t / (2 * Real.pi)) = L * (1 + Real.log (t / t₀) / L) := by
        have hLne : L ≠ 0 := by linarith
        have ht₀_div : t₀ / (2 * Real.pi) = (m : ℝ) := by
          dsimp only [t₀]; field_simp [h2pi.ne']
        have hmul : t / (2 * Real.pi) = (m : ℝ) * (t / t₀) := by
          rw [← ht₀_div]; field_simp [ht₀_pos.ne', h2pi.ne']
        rw [hmul, Real.log_mul hm_pos.ne' (div_pos ht_pos ht₀_pos).ne', mul_add, mul_one,
          mul_div_cancel₀ _ hLne]
      have h3 : (Real.log (t / (2 * Real.pi))) ^ k =
          (Real.log (t₀ / (2 * Real.pi))) ^ k * (1 + Real.log (t / t₀) / L) ^ k := by
        have ht₀_div : t₀ / (2 * Real.pi) = (m : ℝ) := by
          dsimp only [t₀]; field_simp [h2pi.ne']
        rw [h2, mul_zpow, ht₀_div]
      dsimp only [spWeight]
      rw [h1, h3]; ring
    rw [hrel, ← hF_eq (Real.log (t / t₀)) (hlog_bound t ht)]
    dsimp only [spMorseF]; ring
  have hphase_eq : ∀ t ∈ Set.Icc a b,
      Complex.exp (I * (spPhase m t : ℂ)) =
        Complex.exp (-(I * ((Real.pi / 4 : ℝ) : ℂ))) *
          Complex.exp (I * ((t₀ / 2 : ℝ) : ℂ) * ((v t : ℝ) : ℂ) ^ 2) := fun t ht ↦ by
    have ht_pos : 0 < t := ha_pos.trans_le ht.1
    set x : ℝ := Real.log (t / t₀)
    have hexpx : Real.exp x = t / t₀ := Real.exp_log (div_pos ht_pos ht₀_pos)
    have hQ_nn : 0 ≤ morseQ x :=
      ((Real.exp_pos (-1)).trans_le (morseQ_bounds ((hlog_bound t ht).trans (by norm_num))).1).le
    have hvsq : (t₀ / 2) * (v t) ^ 2 = t * Real.log (t / t₀) - t + t₀ := by
      dsimp only [v]
      rw [mul_pow, Real.sq_sqrt hQ_nn]
      have h1 : (t₀ / 2) * (x ^ 2 * morseQ x) = t₀ * (x * Real.exp x - Real.exp x + 1) := by
        rw [sq_mul_morseQ x]; ring
      rw [h1, hexpx]; field_simp [ht₀_pos.ne']; ring
    have hsp : spPhase m t = -t₀ - Real.pi / 4 + (t₀ / 2) * (v t) ^ 2 := by
      dsimp only [spPhase]
      have hlog_sp : Real.log (t / (2 * Real.pi * Real.exp 1 * (m : ℝ))) =
          Real.log (t / t₀) - 1 := by
        have hden : 2 * Real.pi * Real.exp 1 * (m : ℝ) = t₀ * Real.exp 1 := by
          dsimp only [t₀]; ring
        rw [hden, Real.log_div ht_pos.ne' (mul_pos ht₀_pos (Real.exp_pos 1)).ne',
          Real.log_mul ht₀_pos.ne' (Real.exp_pos 1).ne', Real.log_exp,
          Real.log_div ht_pos.ne' ht₀_pos.ne']
        ring
      rw [hlog_sp, hvsq]; ring
    have hexp_m : Complex.exp (I * ((-t₀ : ℝ) : ℂ)) = 1 := by
      have heq : I * ((-t₀ : ℝ) : ℂ) = (((-(m : ℤ) : ℤ) : ℂ)) * (2 * Real.pi * I) := by
        dsimp only [t₀]; push_cast; ring
      rw [heq]; exact Complex.exp_int_mul_two_pi_mul_I (-(m : ℤ))
    rw [hsp]
    have hsplit_e : I * ((-t₀ - Real.pi / 4 + t₀ / 2 * (v t) ^ 2 : ℝ) : ℂ) =
        I * ((-t₀ : ℝ) : ℂ) + (-(I * ((Real.pi / 4 : ℝ) : ℂ)) +
          I * ((t₀ / 2 : ℝ) : ℂ) * ((v t : ℝ) : ℂ) ^ 2) := by push_cast; ring
    rw [hsplit_e, Complex.exp_add, Complex.exp_add, hexp_m, one_mul]
  have hv_deriv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt v (1 / (t₀ * Real.sqrt (morseQ (Real.log (t / t₀))))) t := by
    intro t ht; rw [Set.uIcc_of_le hab] at ht
    have ht_pos : 0 < t := ha_pos.trans_le ht.1
    have hlog_d : HasDerivAt (fun y : ℝ ↦ Real.log (y / t₀)) (1 / t) t := by
      refine (((hasDerivAt_id t).div_const t₀).log (div_pos ht_pos ht₀_pos).ne').congr_deriv ?_
      dsimp only [id_eq]; field_simp [ht_pos.ne', ht₀_pos.ne']
    have hcomp := (hasDerivAt_mul_sqrt_morseQ ((hlog_bound t ht).trans (by norm_num))).comp t hlog_d
    refine hcomp.congr_deriv ?_
    rw [Real.exp_log (div_pos ht_pos ht₀_pos)]
    field_simp [ht_pos.ne', ht₀_pos.ne']
  have hlog_c_ab : ContinuousOn (fun t : ℝ ↦ Real.log (t / t₀)) (Set.Icc a b) :=
    (continuousOn_id.div_const t₀).log fun t ht ↦ (div_pos (ha_pos.trans_le ht.1) ht₀_pos).ne'
  have hv'_cont : ContinuousOn (fun t : ℝ ↦ 1 / (t₀ * Real.sqrt (morseQ (Real.log (t / t₀)))))
      (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    refine continuousOn_const.div (continuousOn_const.mul
      (continuous_morseQ.sqrt.comp_continuousOn hlog_c_ab)) fun t ht ↦ ?_
    have hQ : 0 < morseQ (Real.log (t / t₀)) :=
      (Real.exp_pos (-1)).trans_le (morseQ_bounds ((hlog_bound t ht).trans (by norm_num))).1
    positivity
  have hphase_cont :
      ContinuousOn (fun t : ℝ ↦ Complex.exp (I * (spPhase m t : ℂ))) (Set.Icc a b) := by
    have hsp_c : ContinuousOn (spPhase m) (Set.Icc a b) := by
      refine (continuousOn_id.mul ((continuousOn_id.div_const _).log fun t ht ↦ ?_)).sub
        continuousOn_const
      exact (div_pos (ha_pos.trans_le ht.1) (by positivity)).ne'
    exact Complex.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hsp_c))
  have hmain_int :
      ∫ t in a..b, ((spWeight c k t₀ * (Real.sqrt (morseQ (Real.log (t / t₀))))⁻¹ : ℝ) : ℂ) *
          Complex.exp (I * (spPhase m t : ℂ)) =
        (spWeight c k t₀ : ℂ) * Complex.exp (-(I * ((Real.pi / 4 : ℝ) : ℂ))) * (t₀ : ℂ) *
          ∫ u in (v a)..(v b), Complex.exp (I * ((t₀ / 2 : ℝ) : ℂ) * (u : ℂ) ^ 2) := by
    have hcongr : Set.EqOn
        (fun t : ℝ ↦ ((spWeight c k t₀ * (Real.sqrt (morseQ (Real.log (t / t₀))))⁻¹ : ℝ) : ℂ) *
          Complex.exp (I * (spPhase m t : ℂ)))
        (fun t : ℝ ↦ ((spWeight c k t₀ : ℂ) * Complex.exp (-(I * ((Real.pi / 4 : ℝ) : ℂ))) *
          (t₀ : ℂ)) * ((1 / (t₀ * Real.sqrt (morseQ (Real.log (t / t₀)))) : ℝ) •
            Complex.exp (I * ((t₀ / 2 : ℝ) : ℂ) * ((v t : ℝ) : ℂ) ^ 2))) (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab]; intro t ht
      dsimp only
      rw [hphase_eq t ht, Complex.real_smul]
      push_cast; field_simp [Complex.ofReal_ne_zero.mpr ht₀_pos.ne']
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
    congr 1
    exact intervalIntegral.integral_deriv_smul_comp hv_deriv hv'_cont
      (by fun_prop : Continuous fun u : ℝ ↦
        Complex.exp (I * ((t₀ / 2 : ℝ) : ℂ) * (u : ℂ) ^ 2))
  have hrem_ibp :
      ‖∫ t in a..b, ((spWeight c k t₀ * (Real.log (t / t₀) * G (Real.log (t / t₀))) : ℝ) : ℂ) *
          Complex.exp (I * (spPhase m t : ℂ))‖ ≤
        (2 * M₁ + M₂) * spWeight c k t₀ := by
    have hfactor : ∫ t in a..b,
          ((spWeight c k t₀ * (Real.log (t / t₀) * G (Real.log (t / t₀))) : ℝ) : ℂ) *
            Complex.exp (I * (spPhase m t : ℂ)) =
        (spWeight c k t₀ : ℂ) *
          ∫ t in a..b, ((G (Real.log (t / t₀)) : ℝ) : ℂ) *
            (((Real.log (t / t₀) : ℝ) : ℂ) * Complex.exp (I * (spPhase m t : ℂ))) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_; push_cast; ring
    rw [hfactor, norm_mul, Complex.norm_real, Real.norm_of_nonneg (spWeight_pos ht₀_ge).le,
      mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (spWeight_pos ht₀_ge).le
    let u : ℝ → ℂ := fun t ↦ (G (Real.log (t / t₀)) : ℂ)
    let u' : ℝ → ℂ := fun t ↦ ((G' (Real.log (t / t₀)) / t : ℝ) : ℂ)
    let w : ℝ → ℂ := fun t ↦ -I * Complex.exp (I * (spPhase m t : ℂ))
    let w' : ℝ → ℂ := fun t ↦ ((Real.log (t / t₀) : ℝ) : ℂ) * Complex.exp (I * (spPhase m t : ℂ))
    have hu_d : ∀ t ∈ Set.uIcc a b, HasDerivAt u (u' t) t := by
      intro t ht; rw [Set.uIcc_of_le hab] at ht
      have ht_pos : 0 < t := ha_pos.trans_le ht.1
      have hlog_d : HasDerivAt (fun y : ℝ ↦ Real.log (y / t₀)) (1 / t) t := by
        refine (((hasDerivAt_id t).div_const t₀).log (div_pos ht_pos ht₀_pos).ne').congr_deriv ?_
        dsimp only [id_eq]; field_simp [ht_pos.ne', ht₀_pos.ne']
      have hreal := (hG_deriv (Real.log (t / t₀)) (hlog_bound t ht)).comp t hlog_d
      refine hreal.ofReal_comp.congr_deriv ?_
      dsimp only [u']; congr 1; ring
    have hw_d : ∀ t ∈ Set.uIcc a b, HasDerivAt w (w' t) t := by
      intro t ht; rw [Set.uIcc_of_le hab] at ht
      have ht_pos : 0 < t := ha_pos.trans_le ht.1
      have hp := (hasDerivAt_spPhase (by omega : 1 ≤ m) ht_pos).ofReal_comp
      refine ((hp.const_mul I).cexp.const_mul (-I)).congr_deriv ?_
      dsimp only [w', t₀]
      calc -I * (Complex.exp (I * (spPhase m t : ℂ)) *
              (I * (Real.log (t / (2 * Real.pi * (m : ℝ))) : ℂ)))
          = -(I * I) * (Real.log (t / (2 * Real.pi * (m : ℝ))) : ℂ) *
              Complex.exp (I * (spPhase m t : ℂ)) := by ring
        _ = (Real.log (t / (2 * Real.pi * (m : ℝ))) : ℂ) *
              Complex.exp (I * (spPhase m t : ℂ)) := by rw [Complex.I_mul_I]; ring
    have hu'_int : IntervalIntegrable u' volume a b := by
      have hc : ContinuousOn (fun t : ℝ ↦ G' (Real.log (t / t₀)) / t) (Set.Icc a b) :=
        (hG'_cont.comp hlog_c_ab fun t ht ↦ abs_le.mp ((hlog_bound t ht).trans (by norm_num))).div
          continuousOn_id fun t ht ↦ (ha_pos.trans_le ht.1).ne'
      exact (Complex.continuous_ofReal.comp_continuousOn hc).intervalIntegrable_of_Icc hab
    have hw'_int : IntervalIntegrable w' volume a b :=
      ((Complex.continuous_ofReal.comp_continuousOn hlog_c_ab).mul
        hphase_cont).intervalIntegrable_of_Icc hab
    change ‖∫ t in a..b, u t * w' t‖ ≤ 2 * M₁ + M₂
    rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_d hw_d hu'_int hw'_int]
    have hw_norm : ∀ t : ℝ, ‖w t‖ = 1 := fun t ↦ by
      dsimp only [w]
      rw [norm_mul, norm_neg, Complex.norm_I, one_mul, mul_comm I,
        Complex.norm_exp_ofReal_mul_I]
    have hub : ‖u b * w b‖ ≤ M₁ := by
      rw [norm_mul, hw_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact hG_le _ (hlog_bound b ⟨hab, le_rfl⟩)
    have hua : ‖u a * w a‖ ≤ M₁ := by
      rw [norm_mul, hw_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact hG_le _ (hlog_bound a ⟨le_rfl, hab⟩)
    have hint_inv : ∫ t in a..b, M₂ / t ≤ M₂ := by
      have hd : ∀ t ∈ Set.uIcc a b, HasDerivAt (fun y : ℝ ↦ M₂ * Real.log y) (M₂ / t) t := by
        intro t ht; rw [Set.uIcc_of_le hab] at ht
        refine ((Real.hasDerivAt_log (ha_pos.trans_le ht.1).ne').const_mul M₂).congr_deriv ?_; ring
      have hc : ContinuousOn (fun t : ℝ ↦ M₂ / t) (Set.uIcc a b) := by
        rw [Set.uIcc_of_le hab]
        exact continuousOn_const.div continuousOn_id fun t ht ↦ (ha_pos.trans_le ht.1).ne'
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable, ← mul_sub,
        ← Real.log_div (ha_pos.trans_le hab).ne' ha_pos.ne']
      have hba : b / a ≤ 16 / 9 := by rw [div_le_iff₀ ha_pos]; linarith
      have hlog_ba : Real.log (b / a) ≤ 1 :=
        (Real.log_le_sub_one_of_pos (div_pos (ha_pos.trans_le hab) ha_pos)).trans (by linarith)
      calc M₂ * Real.log (b / a) ≤ M₂ * 1 := mul_le_mul_of_nonneg_left hlog_ba (by positivity)
        _ = M₂ := mul_one M₂
    have hint_rem : ‖∫ t in a..b, u' t * w t‖ ≤ M₂ := by
      have hdom_int : IntervalIntegrable (fun t : ℝ ↦ M₂ / t) volume a b := by
        have hc : ContinuousOn (fun t : ℝ ↦ M₂ / t) (Set.Icc a b) :=
          continuousOn_const.div continuousOn_id fun t ht ↦ (ha_pos.trans_le ht.1).ne'
        exact hc.intervalIntegrable_of_Icc hab
      calc ‖∫ t in a..b, u' t * w t‖
          ≤ ∫ t in a..b, M₂ / t := by
            refine intervalIntegral.norm_integral_le_of_norm_le hab
              (Eventually.of_forall fun t ht ↦ ?_) hdom_int
            have ht_Icc : t ∈ Set.Icc a b := Set.Ioc_subset_Icc_self ht
            have ht_pos : 0 < t := ha_pos.trans_le ht_Icc.1
            rw [norm_mul, hw_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_div,
              abs_of_pos ht_pos]
            exact div_le_div_of_nonneg_right (hG'_le _ (hlog_bound t ht_Icc)) ht_pos.le
        _ ≤ M₂ := hint_inv
    calc ‖u b * w b - u a * w a - ∫ t in a..b, u' t * w t‖
        ≤ ‖u b * w b - u a * w a‖ + ‖∫ t in a..b, u' t * w t‖ := norm_sub_le _ _
      _ ≤ (‖u b * w b‖ + ‖u a * w a‖) + ‖∫ t in a..b, u' t * w t‖ := by
            gcongr; exact norm_sub_le _ _
      _ ≤ (M₁ + M₁) + M₂ := by linarith
      _ = 2 * M₁ + M₂ := by ring
  have h1_int : IntervalIntegrable
      (fun t : ℝ ↦ ((spWeight c k t₀ * (Real.sqrt (morseQ (Real.log (t / t₀))))⁻¹ : ℝ) : ℂ) *
        Complex.exp (I * (spPhase m t : ℂ))) volume a b := by
    have hq_c : ContinuousOn (fun t : ℝ ↦ (Real.sqrt (morseQ (Real.log (t / t₀))))⁻¹)
        (Set.Icc a b) := by
      refine ContinuousOn.inv₀ (continuous_morseQ.sqrt.comp_continuousOn hlog_c_ab) fun t ht ↦ ?_
      exact (Real.sqrt_pos.mpr ((Real.exp_pos (-1)).trans_le
        (morseQ_bounds ((hlog_bound t ht).trans (by norm_num))).1)).ne'
    exact ((Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_const.mul hq_c)).mul hphase_cont).intervalIntegrable_of_Icc hab
  have h2_int : IntervalIntegrable
      (fun t : ℝ ↦ ((spWeight c k t₀ * (Real.log (t / t₀) * G (Real.log (t / t₀))) : ℝ) : ℂ) *
        Complex.exp (I * (spPhase m t : ℂ))) volume a b := by
    have hG_c : ContinuousOn G (Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) :=
      continuousOn_intervalIntegral_zero_one hF'_cont
    have hG_comp : ContinuousOn (fun t : ℝ ↦ G (Real.log (t / t₀))) (Set.Icc a b) :=
      hG_c.comp hlog_c_ab fun t ht ↦ abs_le.mp ((hlog_bound t ht).trans (by norm_num))
    exact ((Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_const.mul (hlog_c_ab.mul hG_comp))).mul
        hphase_cont).intervalIntegrable_of_Icc hab
  have hsplit_int :
      ∫ t in a..b, (spWeight c k t : ℂ) * Complex.exp (I * (spPhase m t : ℂ)) =
        (∫ t in a..b, ((spWeight c k t₀ * (Real.sqrt (morseQ (Real.log (t / t₀))))⁻¹ : ℝ) : ℂ) *
          Complex.exp (I * (spPhase m t : ℂ))) +
        (∫ t in a..b, ((spWeight c k t₀ * (Real.log (t / t₀) * G (Real.log (t / t₀))) : ℝ) : ℂ) *
          Complex.exp (I * (spPhase m t : ℂ))) := by
    rw [← intervalIntegral.integral_add h1_int h2_int]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hab] at ht
    rw [hwt_split t ht]; push_cast; ring
  rw [hsplit_int, hmain_int, add_sub_cancel_left]
  exact hrem_ibp

end Papers.arxiv_2411_05573
