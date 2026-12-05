module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José A. Adell, "Explicit estimates for the
   Stirling numbers of the second kind", arXiv:2407.08246v1, https://arxiv.org/abs/2407.08246v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Theta
public import Papers.arxiv_2407_08246.Discussion

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub

/-!
# Central-Region Asymptotic Regime (Case 3): Parameter Bounds and High-End Orders

This module begins the formalization of Case 3 in Section 5 ("Discussion") of José A. Adell's
preprint *Explicit estimates for the Stirling numbers of the second kind* (`arXiv:2407.08246`),
establishing monotonicity and asymptotic expansions `(5.34)`–`(5.35)` of the Lemma 9 bounding
functions, the saddle-point parameter enclosure `(5.36)`, and the high-end central-region orders,
in Lean with standard Lean axioms.

## Main declarations

- Monotonicity and equivalence `(5.34)`:
  `adellPhi`, `adellPhi_def`, `strictMonoOn_adellPhi`, `strictMonoOn_adellMean_lower`,
  `case3_ratio_iff`.
- Endpoint asymptotics `(5.35)`:
  `quad_le_neg_log_one_sub`, `tendsto_adellPhi_lo_sub_one`, `isEquivalent_adellPhi_lo`,
  `tendsto_adellPhi_hi`, `isEquivalent_adellPhi_hi`.
- Parameter enclosure `(5.36)` and high-end orders:
  `case3_p_bounds`, `isTheta_sqrt_of_nonneg`, `case3_high_end_orders`.

## Source correspondence

Source file: `AdellARXIV2024.tex` (Section 5, lines 634–671):
- Equivalence `(5.34)`: `case3_ratio_iff`.
- Endpoint asymptotics `(5.35)`: `tendsto_adellPhi_lo_sub_one`, `isEquivalent_adellPhi_lo`,
  `tendsto_adellPhi_hi`, `isEquivalent_adellPhi_hi`.
- Parameter enclosure `(5.36)`: `case3_p_bounds`.
- High-end regime $p_m \sim 1 / (m r_m)$ (lines 660–671): `case3_high_end_orders`.
-/

@[expose] public section

namespace Papers.arxiv_2407_08246

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology

/-! ### Case 3: Parameter Bounds and High-End Regime -/

section Case3

/-- Upper-bound mean function $\varphi(q) = \frac{1}{m(1 - q)} - \frac{1}{q} \log(1 - q)$. -/
def adellPhi (q : ℝ) (m : ℕ) : ℝ :=
  1 / ((m : ℝ) * (1 - q)) - (1 / q) * Real.log (1 - q)

/-- Definitional unfolding of `adellPhi`. -/
theorem adellPhi_def (q : ℝ) (m : ℕ) :
    adellPhi q m = 1 / ((m : ℝ) * (1 - q)) - (1 / q) * Real.log (1 - q) :=
  rfl

private lemma strictMonoOn_neg_log_one_sub_div :
    StrictMonoOn (fun u : ℝ ↦ -(1 / u) * Real.log (1 - u)) (Set.Ioo (0 : ℝ) 1) := by
  let f : ℝ → ℝ := fun u ↦ -(1 / u) * Real.log (1 - u)
  let f' : ℝ → ℝ := fun u ↦ (Real.log (1 - u) + u / (1 - u)) / u ^ 2
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1) ?_ ?_
  · refine ContinuousOn.mul (ContinuousOn.neg (continuousOn_const.div continuousOn_id
      fun u hu ↦ hu.1.ne')) ?_
    exact (continuousOn_const.sub continuousOn_id).log fun u hu ↦ (sub_pos.2 hu.2).ne'
  · intro u hu
    rw [interior_Ioo] at hu
    have h1u_pos : 0 < 1 - u := sub_pos.2 hu.2
    have hd1 : HasDerivAt (fun t : ℝ ↦ -(1 / t)) (1 / u ^ 2) u := by
      have h := (hasDerivAt_inv hu.1.ne').neg
      refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by simp)).congr_deriv
        ?_
      ring
    have hd2 : HasDerivAt (fun t : ℝ ↦ Real.log (1 - t)) (-1 / (1 - u)) u := by
      have hlin : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) u := by
        simpa using (hasDerivAt_id u).const_sub 1
      simpa using hlin.log h1u_pos.ne'
    have hd : HasDerivAt f (f' u) u := by
      refine (hd1.mul hd2).congr_deriv ?_
      dsimp only [f']
      field_simp [hu.1.ne', h1u_pos.ne']
    rw [hd.deriv]
    have hinv_gt : 1 < (1 - u)⁻¹ := (one_lt_inv₀ h1u_pos).2 (by linarith [hu.1])
    have hlog := Real.log_lt_sub_one_of_pos (inv_pos.2 h1u_pos) hinv_gt.ne'
    rw [Real.log_inv] at hlog
    have hnum_pos : 0 < Real.log (1 - u) + u / (1 - u) := by
      have heq : (1 - u)⁻¹ - 1 = u / (1 - u) := by field_simp [h1u_pos.ne']; ring
      linarith
    exact div_pos hnum_pos (sq_pos_of_pos hu.1)

/-- Strict monotonicity of $q \mapsto \varphi(q)$ on $(0, 1)$ for $m \ge 1$. -/
theorem strictMonoOn_adellPhi {m : ℕ} (hm : 1 ≤ m) :
    StrictMonoOn (fun q ↦ adellPhi q m) (Set.Ioo (0 : ℝ) 1) := by
  intro q₁ hq₁ q₂ hq₂ hlt
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  have h1 : 1 / ((m : ℝ) * (1 - q₁)) < 1 / ((m : ℝ) * (1 - q₂)) := by
    refine one_div_lt_one_div_of_lt (mul_pos hm_pos (sub_pos.2 hq₂.2)) ?_
    exact mul_lt_mul_of_pos_left (by linarith) hm_pos
  have h2 := strictMonoOn_neg_log_one_sub_div hq₁ hq₂ hlt
  dsimp only [adellPhi]
  linarith

/-- Strict monotonicity of the integral lower-bound mean function
$q \mapsto \frac{1}{m(1-q)} - \frac{1}{q}\log\bigl(1 - q\frac{m-1}{m}\bigr)$ on $(0, 1)$ for
$m \ge 1$. -/
theorem strictMonoOn_adellMean_lower {m : ℕ} (hm : 1 ≤ m) :
    StrictMonoOn (fun q : ℝ ↦ 1 / ((m : ℝ) * (1 - q)) -
      (1 / q) * Real.log (1 - q * ((m : ℝ) - 1) / (m : ℝ))) (Set.Ioo (0 : ℝ) 1) := by
  intro q₁ hq₁ q₂ hq₂ hlt
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  have h1 : 1 / ((m : ℝ) * (1 - q₁)) < 1 / ((m : ℝ) * (1 - q₂)) := by
    refine one_div_lt_one_div_of_lt (mul_pos hm_pos (sub_pos.2 hq₂.2)) ?_
    exact mul_lt_mul_of_pos_left (by linarith) hm_pos
  rcases eq_or_lt_of_le hm with rfl | hm2
  · simp only [Nat.cast_one, sub_self, mul_zero, zero_div, sub_zero, Real.log_one, mul_zero]
    linarith
  · have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      linarith
    have hc_pos : 0 < ((m : ℝ) - 1) / (m : ℝ) := div_pos hm1_pos hm_pos
    have hc_lt : ((m : ℝ) - 1) / (m : ℝ) < 1 := (div_lt_one hm_pos).2 (by linarith)
    let u₁ : ℝ := q₁ * ((m : ℝ) - 1) / (m : ℝ)
    let u₂ : ℝ := q₂ * ((m : ℝ) - 1) / (m : ℝ)
    have hu₁ : u₁ ∈ Set.Ioo (0 : ℝ) 1 := by
      refine ⟨by dsimp only [u₁]; exact div_pos (mul_pos hq₁.1 hm1_pos) hm_pos, ?_⟩
      calc
        u₁ = q₁ * (((m : ℝ) - 1) / (m : ℝ)) := by ring
        _ < 1 * 1 := mul_lt_mul' hq₁.2.le hc_lt hc_pos.le zero_lt_one
        _ = 1 := one_mul 1
    have hu₂ : u₂ ∈ Set.Ioo (0 : ℝ) 1 := by
      refine ⟨by dsimp only [u₂]; exact div_pos (mul_pos hq₂.1 hm1_pos) hm_pos, ?_⟩
      calc
        u₂ = q₂ * (((m : ℝ) - 1) / (m : ℝ)) := by ring
        _ < 1 * 1 := mul_lt_mul' hq₂.2.le hc_lt hc_pos.le zero_lt_one
        _ = 1 := one_mul 1
    have hult : u₁ < u₂ := by
      calc
        u₁ = q₁ * (((m : ℝ) - 1) / (m : ℝ)) := by ring
        _ < q₂ * (((m : ℝ) - 1) / (m : ℝ)) := mul_lt_mul_of_pos_right hlt hc_pos
        _ = u₂ := by ring
    have hmono := strictMonoOn_neg_log_one_sub_div hu₁ hu₂ hult
    have hscale :
        ∀ q : ℝ, 0 < q →
          -(1 / q) * Real.log (1 - q * ((m : ℝ) - 1) / (m : ℝ)) =
            (((m : ℝ) - 1) / (m : ℝ)) *
              (-(1 / (q * ((m : ℝ) - 1) / (m : ℝ))) *
                Real.log (1 - q * ((m : ℝ) - 1) / (m : ℝ))) := by
      intro q hq0
      field_simp [hq0.ne', hm_pos.ne', hm1_pos.ne']
    have h2 :
        -(1 / q₁) * Real.log (1 - q₁ * ((m : ℝ) - 1) / (m : ℝ)) <
          -(1 / q₂) * Real.log (1 - q₂ * ((m : ℝ) - 1) / (m : ℝ)) := by
      rw [hscale q₁ hq₁.1, hscale q₂ hq₂.1]
      exact mul_lt_mul_of_pos_left hmono hc_pos
    linarith

/-- Normalized ratio equivalence: $m^\alpha \le n - m \le m \log(m r) \iff
1 + m^{\alpha - 1} \le n / m \le 1 + \log(m r)$ for $1 \le m$ and $r > 0$. -/
theorem case3_ratio_iff {m n : ℕ} (hm : 1 ≤ m) {α r : ℝ} :
    ((m : ℝ) ^ α ≤ (n - m : ℝ) ∧ (n - m : ℝ) ≤ (m : ℝ) * Real.log ((m : ℝ) * r)) ↔
      (1 + (m : ℝ) ^ (α - 1) ≤ (n : ℝ) / (m : ℝ) ∧
        (n : ℝ) / (m : ℝ) ≤ 1 + Real.log ((m : ℝ) * r)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  have hpow : (m : ℝ) ^ α = (m : ℝ) * (m : ℝ) ^ (α - 1) := by
    conv_lhs => rw [show α = 1 + (α - 1) by ring, Real.rpow_add hm_pos, Real.rpow_one]
  have hsub : ((n : ℝ) - (m : ℝ)) / (m : ℝ) = (n : ℝ) / (m : ℝ) - 1 := by
    field_simp [hm_pos.ne']
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · have h1' := div_le_div_of_nonneg_right h1 hm_pos.le
      rw [hpow, mul_div_cancel_left₀ _ hm_pos.ne', hsub] at h1'
      linarith
    · have h2' := div_le_div_of_nonneg_right h2 hm_pos.le
      rw [mul_div_cancel_left₀ _ hm_pos.ne', hsub] at h2'
      linarith
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · have h1' := mul_le_mul_of_nonneg_left
        (show (m : ℝ) ^ (α - 1) ≤ ((n : ℝ) - (m : ℝ)) / (m : ℝ) by linarith) hm_pos.le
      rw [← hpow, mul_div_cancel₀ _ hm_pos.ne'] at h1'
      exact h1'
    · have h2' := mul_le_mul_of_nonneg_left
        (show ((n : ℝ) - (m : ℝ)) / (m : ℝ) ≤ Real.log ((m : ℝ) * r) by linarith) hm_pos.le
      rw [mul_div_cancel₀ _ hm_pos.ne'] at h2'
      exact h2'

/-- Quadratic lower bound $q + q^2 / 2 \le -\log(1 - q)$ for $0 \le q < 1$. -/
theorem quad_le_neg_log_one_sub {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    q + q ^ 2 / 2 ≤ -Real.log (1 - q) := by
  let G : ℝ → ℝ := fun t ↦ -Real.log (1 - t) - t - t ^ 2 / 2
  have hderiv : ∀ t ∈ Set.Icc 0 q, HasDerivAt G (t ^ 2 / (1 - t)) t := fun t ht ↦ by
    have h1t : 0 < 1 - t := sub_pos.2 (ht.2.trans_lt hq1)
    have hlin : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub 1
    have hlog := (hlin.log h1t.ne').neg
    have hsub := (hlog.sub (hasDerivAt_id t)).sub ((hasDerivAt_pow 2 t).div_const 2)
    refine hsub.congr_deriv ?_
    field_simp [h1t.ne']
    ring
  have hmono : MonotoneOn G (Set.Icc 0 q) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 q) ?_ ?_ ?_
    · exact ContinuousOn.sub (ContinuousOn.sub (ContinuousOn.neg (ContinuousOn.log
        (continuousOn_const.sub continuousOn_id) fun t ht ↦
          (sub_pos.2 (ht.2.trans_lt hq1)).ne')) continuousOn_id) (by fun_prop)
    · intro t ht
      rw [interior_Icc] at ht
      exact (hderiv t (Set.Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hderiv t (Set.Ioo_subset_Icc_self ht)).deriv]
      exact div_nonneg (sq_nonneg t) (sub_pos.2 ((Set.Ioo_subset_Icc_self ht).2.trans_lt hq1)).le
  have h0 := hmono ⟨le_rfl, hq0⟩ ⟨hq0, le_rfl⟩ hq0
  dsimp only [G] at h0
  simp only [sub_zero, Real.log_one, neg_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div] at h0
  linarith

/-- Limit $\frac{\varphi(2 / m^{1 - \alpha}) - 1}{m^{\alpha - 1}} \to 1$ as $m \to \infty$ for
$0 < \alpha < 1$. -/
theorem tendsto_adellPhi_lo_sub_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Filter.Tendsto
      (fun m : ℕ ↦ (adellPhi (2 / (m : ℝ) ^ (1 - α)) m - 1) / (m : ℝ) ^ (α - 1))
      Filter.atTop (𝓝 1) := by
  have h1α_pos : 0 < 1 - α := by linarith
  have hq_lim : Filter.Tendsto (fun m : ℕ ↦ 2 / (m : ℝ) ^ (1 - α)) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_rpow_atTop h1α_pos).comp tendsto_natCast_atTop_atTop)
  have h_inv_lim :
      Filter.Tendsto
        (fun m : ℕ ↦ (1 / ((m : ℝ) * (1 - 2 / (m : ℝ) ^ (1 - α)))) / (m : ℝ) ^ (α - 1))
        Filter.atTop (𝓝 0) := by
    have hpow_lim : Filter.Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (-α)) Filter.atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hα0).comp tendsto_natCast_atTop_atTop
    have hdenom_lim :
        Filter.Tendsto (fun m : ℕ ↦ 1 - 2 / (m : ℝ) ^ (1 - α)) Filter.atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hq_lim
    have hmul := hpow_lim.div hdenom_lim one_ne_zero
    rw [zero_div] at hmul
    refine hmul.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
    have h1_eq : (m : ℝ) ^ (-α) = ((m : ℝ) * (m : ℝ) ^ (α - 1))⁻¹ := by
      rw [Real.rpow_neg hm_pos.le]
      congr 1
      conv_lhs =>
        rw [show α = 1 + (α - 1) by ring, Real.rpow_add hm_pos, Real.rpow_one]
    change (m : ℝ) ^ (-α) / (1 - 2 / (m : ℝ) ^ (1 - α)) = _
    rw [h1_eq, mul_inv, div_eq_mul_inv, div_eq_mul_inv, one_div, mul_inv, div_eq_mul_inv]
    ring
  have h_log_lim :
      Filter.Tendsto
        (fun m : ℕ ↦
          (-(1 / (2 / (m : ℝ) ^ (1 - α))) * Real.log (1 - 2 / (m : ℝ) ^ (1 - α)) - 1) /
            (m : ℝ) ^ (α - 1))
        Filter.atTop (𝓝 1) := by
    have h_ub : ∀ᶠ m : ℕ in Filter.atTop,
        (-(1 / (2 / (m : ℝ) ^ (1 - α))) * Real.log (1 - 2 / (m : ℝ) ^ (1 - α)) - 1) /
            (m : ℝ) ^ (α - 1) ≤
          1 / (1 - 2 / (m : ℝ) ^ (1 - α)) := by
      filter_upwards [Filter.eventually_ge_atTop 1,
        hq_lim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))] with m hm hq_lt
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
      have hq_pos : 0 < 2 / (m : ℝ) ^ (1 - α) := div_pos two_pos (Real.rpow_pos_of_pos hm_pos _)
      have hrem := Real.neg_log_one_sub_sub_le hq_pos.le hq_lt
      have heq_rpow : (m : ℝ) ^ (α - 1) = (2 / (m : ℝ) ^ (1 - α)) / 2 := by
        rw [show α - 1 = -(1 - α) by ring, Real.rpow_neg hm_pos.le]
        ring
      have halg :
          (-(1 / (2 / (m : ℝ) ^ (1 - α))) * Real.log (1 - 2 / (m : ℝ) ^ (1 - α)) - 1) /
              (m : ℝ) ^ (α - 1) =
            2 * (-Real.log (1 - 2 / (m : ℝ) ^ (1 - α)) - 2 / (m : ℝ) ^ (1 - α)) /
              (2 / (m : ℝ) ^ (1 - α)) ^ 2 := by
        rw [heq_rpow]
        field_simp [hq_pos.ne']
      rw [halg]
      have hdiv := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hrem (by norm_num : (0 : ℝ) ≤ 2))
        (sq_nonneg (2 / (m : ℝ) ^ (1 - α)))
      have h_rhs :
          2 * ((2 / (m : ℝ) ^ (1 - α)) ^ 2 / (2 * (1 - 2 / (m : ℝ) ^ (1 - α)))) /
              (2 / (m : ℝ) ^ (1 - α)) ^ 2 =
            1 / (1 - 2 / (m : ℝ) ^ (1 - α)) := by
        have h1q : 1 - 2 / (m : ℝ) ^ (1 - α) ≠ 0 := (sub_pos.2 hq_lt).ne'
        field_simp [hq_pos.ne', h1q]
      linarith
    have h_lb : ∀ᶠ m : ℕ in Filter.atTop,
        (1 : ℝ) ≤
          (-(1 / (2 / (m : ℝ) ^ (1 - α))) * Real.log (1 - 2 / (m : ℝ) ^ (1 - α)) - 1) /
            (m : ℝ) ^ (α - 1) := by
      filter_upwards [Filter.eventually_ge_atTop 1,
        hq_lim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))] with m hm hq_lt
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
      have hq_pos : 0 < 2 / (m : ℝ) ^ (1 - α) := div_pos two_pos (Real.rpow_pos_of_pos hm_pos _)
      set q : ℝ := 2 / (m : ℝ) ^ (1 - α)
      have h_quad := quad_le_neg_log_one_sub hq_pos.le hq_lt
      have heq_rpow : (m : ℝ) ^ (α - 1) = q / 2 := by
        dsimp only [q]
        rw [show α - 1 = -(1 - α) by ring, Real.rpow_neg hm_pos.le]
        ring
      have halg :
          (-(1 / q) * Real.log (1 - q) - 1) / (m : ℝ) ^ (α - 1) =
            2 * (-Real.log (1 - q) - q) / q ^ 2 := by
        rw [heq_rpow]
        field_simp [hq_pos.ne']
      change (1 : ℝ) ≤ (-(1 / q) * Real.log (1 - q) - 1) / (m : ℝ) ^ (α - 1)
      rw [halg, le_div_iff₀ (sq_pos_of_pos hq_pos)]
      linarith
    have h_ub_lim :
        Filter.Tendsto (fun m : ℕ ↦ 1 / (1 - 2 / (m : ℝ) ^ (1 - α))) Filter.atTop (𝓝 1) := by
      have hsub : Filter.Tendsto (fun m : ℕ ↦ 1 - 2 / (m : ℝ) ^ (1 - α)) Filter.atTop (𝓝 1) := by
        simpa only [sub_zero] using tendsto_const_nhds.sub hq_lim
      simpa only [one_div, inv_one] using hsub.inv₀ one_ne_zero
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_ub_lim h_lb h_ub
  have hsum := h_inv_lim.add h_log_lim
  rw [zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards with m
  dsimp only [adellPhi]
  ring

/-- Lower-endpoint asymptotic equivalence: $\varphi(2 / m^{1 - \alpha}) \sim 1 + m^{\alpha - 1}$
for $0 < \alpha < 1$. -/
theorem isEquivalent_adellPhi_lo {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (fun m : ℕ ↦ adellPhi (2 / (m : ℝ) ^ (1 - α)) m) ~[Filter.atTop]
      (fun m : ℕ ↦ 1 + (m : ℝ) ^ (α - 1)) := by
  have hsub := tendsto_adellPhi_lo_sub_one hα0 hα1
  have hrpow0 : Filter.Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (α - 1)) Filter.atTop (𝓝 0) := by
    simpa only [Function.comp_def, show -(1 - α) = α - 1 by ring] using
      (tendsto_rpow_neg_atTop (by linarith : 0 < 1 - α)).comp tendsto_natCast_atTop_atTop
  have hratio : Filter.Tendsto
      (fun m : ℕ ↦ adellPhi (2 / (m : ℝ) ^ (1 - α)) m / (1 + (m : ℝ) ^ (α - 1)))
      Filter.atTop (𝓝 1) := by
    have hlim : Filter.Tendsto
        (fun m : ℕ ↦
          (1 + ((adellPhi (2 / (m : ℝ) ^ (1 - α)) m - 1) / (m : ℝ) ^ (α - 1)) *
              (m : ℝ) ^ (α - 1)) /
            (1 + (m : ℝ) ^ (α - 1)))
        Filter.atTop (𝓝 1) := by
      have hnum : Filter.Tendsto
          (fun m : ℕ ↦ 1 + ((adellPhi (2 / (m : ℝ) ^ (1 - α)) m - 1) / (m : ℝ) ^ (α - 1)) *
            (m : ℝ) ^ (α - 1))
          Filter.atTop (𝓝 (1 + 1 * 0)) := tendsto_const_nhds.add (hsub.mul hrpow0)
      have hden : Filter.Tendsto (fun m : ℕ ↦ 1 + (m : ℝ) ^ (α - 1)) Filter.atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add hrpow0
      have hdiv := hnum.div hden (by norm_num : (1 : ℝ) + 0 ≠ 0)
      norm_num at hdiv
      exact hdiv
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
    have hr_ne : (m : ℝ) ^ (α - 1) ≠ 0 := (Real.rpow_pos_of_pos hm_pos _).ne'
    field_simp [hr_ne]
    ring
  exact isEquivalent_of_tendsto_one hratio

/-- Upper-endpoint limit: if $r_m > 0$, $r_m \to 0$, and $m r_m \to \infty$, then
$\varphi(1 - 1 / (m r_m)) / \log(m r_m) \to 1$. -/
theorem tendsto_adellPhi_hi {r : ℕ → ℝ} (hr_pos : ∀ᶠ m in Filter.atTop, 0 < r m)
    (hr0 : Filter.Tendsto r Filter.atTop (𝓝 0))
    (hmr : Filter.Tendsto (fun m : ℕ ↦ (m : ℝ) * r m) Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun m : ℕ ↦ adellPhi (1 - 1 / ((m : ℝ) * r m)) m / Real.log ((m : ℝ) * r m))
      Filter.atTop (𝓝 1) := by
  have hinv0 : Filter.Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) * r m)) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hmr
  have hlog_top : Filter.Tendsto (fun m : ℕ ↦ Real.log ((m : ℝ) * r m)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp hmr
  have hq1 : Filter.Tendsto (fun m : ℕ ↦ 1 - 1 / ((m : ℝ) * r m)) Filter.atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hinv0
  have hlim := (hr0.div_atTop hlog_top).add (hq1.inv₀ one_ne_zero)
  rw [zero_add, inv_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1, hr_pos, hmr.eventually_gt_atTop 1]
    with m hm hrm hmr1
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  have hlog_pos : 0 < Real.log ((m : ℝ) * r m) := Real.log_pos hmr1
  have h1q : 1 - (1 - 1 / ((m : ℝ) * r m)) = ((m : ℝ) * r m)⁻¹ := by ring
  dsimp only [adellPhi]
  rw [h1q, Real.log_inv]
  have hterm1 : 1 / ((m : ℝ) * ((m : ℝ) * r m)⁻¹) = r m := by
    field_simp [hm_pos.ne', hrm.ne']
  rw [hterm1, show r m - (1 / (1 - 1 / ((m : ℝ) * r m))) * (-Real.log ((m : ℝ) * r m)) =
      (1 - 1 / ((m : ℝ) * r m))⁻¹ * Real.log ((m : ℝ) * r m) + r m by ring,
    add_div, mul_div_cancel_right₀ _ hlog_pos.ne', add_comm]

/-- Upper-endpoint asymptotic equivalence: $\varphi(1 - 1 / (m r_m)) \sim \log(m r_m)$ when
$r_m > 0$, $r_m \to 0$, and $m r_m \to \infty$. -/
theorem isEquivalent_adellPhi_hi {r : ℕ → ℝ} (hr_pos : ∀ᶠ m in Filter.atTop, 0 < r m)
    (hr0 : Filter.Tendsto r Filter.atTop (𝓝 0))
    (hmr : Filter.Tendsto (fun m : ℕ ↦ (m : ℝ) * r m) Filter.atTop Filter.atTop) :
    (fun m : ℕ ↦ adellPhi (1 - 1 / ((m : ℝ) * r m)) m) ~[Filter.atTop]
      (fun m : ℕ ↦ Real.log ((m : ℝ) * r m)) :=
  isEquivalent_of_tendsto_one (tendsto_adellPhi_hi hr_pos hr0 hmr)

/-- Intermediate central-regime parameter enclosure: if $0 < \alpha < 1$, $r_m > 0$ with
$r_m \to 0$ and $m r_m \to \infty$, and $m^\alpha \le n_m - m \le m \log(m r_m)$ eventually, then
$p_m = 1 - q(n_m, m)$ satisfies $e^{-2} / (m r_m) \le p_m \le 1 - \frac{3}{2} m^{\alpha - 1}$
eventually, so $1 / (m r_m) = O(p_m)$ and $m^{\alpha - 1} = O(q_m)$. -/
theorem case3_p_bounds {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {r : ℕ → ℝ}
    (hr_pos : ∀ᶠ m : ℕ in Filter.atTop, 0 < r m) (hr0 : Filter.Tendsto r Filter.atTop (𝓝 0))
    (hmr : Filter.Tendsto (fun m : ℕ ↦ (m : ℝ) * r m) Filter.atTop Filter.atTop)
    {n : ℕ → ℕ}
    (hn : ∀ᶠ m : ℕ in Filter.atTop,
      (m : ℝ) ^ α ≤ (n m : ℝ) - (m : ℝ) ∧
        (n m : ℝ) - (m : ℝ) ≤ (m : ℝ) * Real.log ((m : ℝ) * r m)) :
    let q : ℕ → ℝ := fun m ↦ adellQParam (n m) m
    let p : ℕ → ℝ := fun m ↦ 1 - q m
    (∀ᶠ m : ℕ in Filter.atTop, Real.exp (-2) / ((m : ℝ) * r m) ≤ p m) ∧
      (∀ᶠ m : ℕ in Filter.atTop, p m ≤ 1 - (3 / 2 : ℝ) / (m : ℝ) ^ (1 - α)) ∧
      ((fun m : ℕ ↦ 1 / ((m : ℝ) * r m)) =O[Filter.atTop] p) ∧
      ((fun m : ℕ ↦ (m : ℝ) ^ (α - 1)) =O[Filter.atTop] q) := by
  intro q p
  have h1α_pos : 0 < 1 - α := by linarith
  have hmn : ∀ᶠ m : ℕ in Filter.atTop, m < n m := by
    filter_upwards [Filter.eventually_ge_atTop 1, hn] with m hm hnm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
    have hpow_pos : 0 < (m : ℝ) ^ α := Real.rpow_pos_of_pos hm_pos α
    exact_mod_cast show (m : ℝ) < (n m : ℝ) by linarith [hnm.1]
  have hq_lo : ∀ᶠ m : ℕ in Filter.atTop, (3 / 2 : ℝ) / (m : ℝ) ^ (1 - α) < q m := by
    let qLo : ℕ → ℝ := fun m ↦ (3 / 2 : ℝ) / (m : ℝ) ^ (1 - α)
    have hqLo0 : Filter.Tendsto qLo Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_rpow_atTop h1α_pos).comp tendsto_natCast_atTop_atTop)
    have h_phi_lt : ∀ᶠ m : ℕ in Filter.atTop, adellPhi (qLo m) m < 1 + (m : ℝ) ^ (α - 1) := by
      have hmα0 : Filter.Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (-α)) Filter.atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop hα0).comp tendsto_natCast_atTop_atTop
      filter_upwards [Filter.eventually_ge_atTop 1,
        hqLo0.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10)),
        hmα0.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16))]
        with m hm hq_small hma_small
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
      have hq_pos : 0 < qLo m := div_pos (by norm_num) (Real.rpow_pos_of_pos hm_pos _)
      have h1q_gt : 9 / 10 < 1 - qLo m := by linarith
      have hlog_bd := Real.neg_log_one_sub_sub_le hq_pos.le (by linarith)
      have h_rpow_pos : 0 < (m : ℝ) ^ (α - 1) := Real.rpow_pos_of_pos hm_pos _
      have hinv_le : 1 / ((m : ℝ) * (1 - qLo m)) < (1 / 8 : ℝ) * (m : ℝ) ^ (α - 1) := by
        have hmul : (m : ℝ)⁻¹ < (1 / 16 : ℝ) * (m : ℝ) ^ (α - 1) := by
          rw [← Real.rpow_neg_one]
          have hstep : (m : ℝ) ^ (-1 : ℝ) = (m : ℝ) ^ (-α) * (m : ℝ) ^ (α - 1) := by
            rw [← Real.rpow_add hm_pos]; congr 1; ring
          rw [hstep]
          exact mul_lt_mul_of_pos_right hma_small h_rpow_pos
        calc
          1 / ((m : ℝ) * (1 - qLo m)) = (m : ℝ)⁻¹ / (1 - qLo m) := by
            field_simp [hm_pos.ne', h1q_gt.ne']
          _ < (m : ℝ)⁻¹ / (9 / 10) :=
            div_lt_div_of_pos_left (inv_pos.2 hm_pos) (by norm_num) h1q_gt
          _ < ((1 / 16 : ℝ) * (m : ℝ) ^ (α - 1)) / (9 / 10) :=
            div_lt_div_of_pos_right hmul (by norm_num)
          _ < (1 / 8 : ℝ) * (m : ℝ) ^ (α - 1) := by linarith
      have hlog_div_le : -(1 / qLo m) * Real.log (1 - qLo m) ≤
          1 + (5 / 6 : ℝ) * (m : ℝ) ^ (α - 1) := by
        have h1 : -(1 / qLo m) * Real.log (1 - qLo m) ≤ 1 + qLo m / (2 * (1 - qLo m)) := by
          have h2 := div_le_div_of_nonneg_right
            (show -Real.log (1 - qLo m) ≤ qLo m + qLo m ^ 2 / (2 * (1 - qLo m)) by linarith)
            hq_pos.le
          have heq1 : -Real.log (1 - qLo m) / qLo m = -(1 / qLo m) * Real.log (1 - qLo m) := by
            ring
          have heq2 : (qLo m + qLo m ^ 2 / (2 * (1 - qLo m))) / qLo m =
              1 + qLo m / (2 * (1 - qLo m)) := by
            field_simp [hq_pos.ne']
          linarith
        have heq_qLo : qLo m = (3 / 2 : ℝ) * (m : ℝ) ^ (α - 1) := by
          dsimp only [qLo]
          rw [show α - 1 = -(1 - α) by ring, Real.rpow_neg hm_pos.le, div_eq_mul_inv]
        have h2 : qLo m / (2 * (1 - qLo m)) ≤ (5 / 6 : ℝ) * (m : ℝ) ^ (α - 1) := by
          have hden : (9 / 5 : ℝ) ≤ 2 * (1 - qLo m) := by linarith
          calc
            qLo m / (2 * (1 - qLo m))
                = ((3 / 2 : ℝ) * (m : ℝ) ^ (α - 1)) / (2 * (1 - qLo m)) := by rw [heq_qLo]
            _ ≤ ((3 / 2 : ℝ) * (m : ℝ) ^ (α - 1)) / (9 / 5) :=
              div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
            _ = (5 / 6 : ℝ) * (m : ℝ) ^ (α - 1) := by ring
        linarith
      dsimp only [adellPhi]
      linarith
    filter_upwards [Filter.eventually_ge_atTop 1, hmn, hn,
      hqLo0.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)), h_phi_lt]
      with m hm hm_lt hnm hq_lt1 hphi
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
    have hqLo_mem : qLo m ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨div_pos (by norm_num) (Real.rpow_pos_of_pos hm_pos _), hq_lt1⟩
    have hq_mem : q m ∈ Set.Ioo (0 : ℝ) 1 := adellQParam_mem_Ioo hm hm_lt
    have h9 := (lemma9_mean_bounds_adellQParam hm hm_lt).2
    have hratio := (case3_ratio_iff hm (n := n m) (α := α) (r := r m)).1 hnm
    have hphi_lt_q : adellPhi (qLo m) m < adellPhi (q m) m := by
      dsimp only [adellPhi] at hphi ⊢
      linarith [h9, hratio.1]
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq] at hphi_lt_q; exact lt_irrefl _ hphi_lt_q
    · exact absurd hphi_lt_q (not_lt_of_gt (strictMonoOn_adellPhi hm hq_mem hqLo_mem hlt))
  have hp_lo : ∀ᶠ m : ℕ in Filter.atTop, Real.exp (-2) / ((m : ℝ) * r m) ≤ p m := by
    let pHi : ℕ → ℝ := fun m ↦ Real.exp (-2) / ((m : ℝ) * r m)
    let qHi : ℕ → ℝ := fun m ↦ 1 - pHi m
    have hev_r : ∀ᶠ m : ℕ in Filter.atTop, r m < Real.exp (-3 / 2) - Real.exp (-2) := by
      have hdiff_pos : 0 < Real.exp (-3 / 2) - Real.exp (-2) := by
        linarith [Real.exp_lt_exp.2 (by norm_num : (-2 : ℝ) < -3 / 2)]
      exact hr0.eventually (Iio_mem_nhds hdiff_pos)
    filter_upwards [Filter.eventually_ge_atTop 1, hr_pos, hmr.eventually_gt_atTop (Real.exp 2),
      hev_r, hmn, hn] with m hm hrm hmr_gt hr_small hm_lt hnm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
    have hmr_pos : 0 < (m : ℝ) * r m := mul_pos hm_pos hrm
    have hpHi_pos : 0 < pHi m := div_pos (Real.exp_pos _) hmr_pos
    have hpHi_lt : pHi m < 1 := by
      dsimp only [pHi]
      rw [div_lt_one hmr_pos]
      have hexp : Real.exp (-2) < Real.exp 2 := Real.exp_lt_exp.2 (by norm_num)
      linarith
    have hqHi_mem : qHi m ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.2 hpHi_lt, by linarith⟩
    have hq_mem : q m ∈ Set.Ioo (0 : ℝ) 1 := adellQParam_mem_Ioo hm hm_lt
    have h9 := (lemma9_mean_bounds_adellQParam hm hm_lt).1
    have hratio := (case3_ratio_iff hm (n := n m) (α := α) (r := r m)).1 hnm
    have harg_pos : 0 < 1 - qHi m * ((m : ℝ) - 1) / (m : ℝ) := by
      have h1 : qHi m * ((m : ℝ) - 1) / (m : ℝ) ≤ qHi m := by
        rw [div_le_iff₀ hm_pos]
        exact mul_le_mul_of_nonneg_left (by linarith) hqHi_mem.1.le
      linarith [hqHi_mem.2]
    have harg_lt :
        1 - qHi m * ((m : ℝ) - 1) / (m : ℝ) < Real.exp (-3 / 2) / ((m : ℝ) * r m) := by
      have heq : 1 - qHi m * ((m : ℝ) - 1) / (m : ℝ) = pHi m + qHi m / (m : ℝ) := by
        dsimp only [qHi]; field_simp [hm_pos.ne']; ring
      rw [heq]
      have hqHi_div : qHi m / (m : ℝ) < 1 / (m : ℝ) :=
        div_lt_div_of_pos_right hqHi_mem.2 hm_pos
      have hsum : pHi m + qHi m / (m : ℝ) < (Real.exp (-2) + r m) / ((m : ℝ) * r m) := by
        have h1m : 1 / (m : ℝ) = r m / ((m : ℝ) * r m) := by field_simp [hm_pos.ne', hrm.ne']
        dsimp only [pHi]
        linarith [show (Real.exp (-2) + r m) / ((m : ℝ) * r m) =
          Real.exp (-2) / ((m : ℝ) * r m) + r m / ((m : ℝ) * r m) by ring]
      exact hsum.trans (div_lt_div_of_pos_right (by linarith) hmr_pos)
    have hlog_neg : 3 / 2 + Real.log ((m : ℝ) * r m) <
        -Real.log (1 - qHi m * ((m : ℝ) - 1) / (m : ℝ)) := by
      have hlog := Real.log_lt_log harg_pos harg_lt
      rw [Real.log_div (Real.exp_pos _).ne' hmr_pos.ne', Real.log_exp] at hlog
      linarith
    have hmr_gt1 : 1 < (m : ℝ) * r m := by
      have : 1 < Real.exp 2 := by linarith [Real.one_lt_exp_iff.2 (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hlog_mr_pos : 0 < Real.log ((m : ℝ) * r m) := Real.log_pos hmr_gt1
    have hlow_gt : (n m : ℝ) / (m : ℝ) < 1 / ((m : ℝ) * (1 - qHi m)) -
        (1 / qHi m) * Real.log (1 - qHi m * ((m : ℝ) - 1) / (m : ℝ)) := by
      have h1 : 1 + Real.log ((m : ℝ) * r m) <
          -(1 / qHi m) * Real.log (1 - qHi m * ((m : ℝ) - 1) / (m : ℝ)) := by
        have hq_inv : 1 < 1 / qHi m := one_lt_one_div hqHi_mem.1 hqHi_mem.2
        have hmul := mul_lt_mul_of_pos_left hlog_neg (inv_pos.2 hqHi_mem.1)
        rw [← one_div] at hmul
        have h2 : 3 / 2 + Real.log ((m : ℝ) * r m) <
            (1 / qHi m) * (3 / 2 + Real.log ((m : ℝ) * r m)) := by
          nlinarith
        have heq_mul : (1 / qHi m) * -Real.log (1 - qHi m * ((m : ℝ) - 1) / (m : ℝ)) =
            -(1 / qHi m) * Real.log (1 - qHi m * ((m : ℝ) - 1) / (m : ℝ)) := by
          ring
        linarith
      have hinv_pos : 0 < 1 / ((m : ℝ) * (1 - qHi m)) :=
        div_pos one_pos (mul_pos hm_pos (sub_pos.2 hqHi_mem.2))
      linarith [hratio.2]
    have hlt_lower : 1 / ((m : ℝ) * (1 - q m)) -
        (1 / q m) * Real.log (1 - q m * ((m : ℝ) - 1) / (m : ℝ)) <
        1 / ((m : ℝ) * (1 - qHi m)) -
          (1 / qHi m) * Real.log (1 - qHi m * ((m : ℝ) - 1) / (m : ℝ)) := by
      dsimp only [q] at h9 ⊢
      linarith
    have hq_lt_qHi : q m < qHi m := by
      by_contra hle
      push Not at hle
      rcases eq_or_lt_of_le hle with heq | hlt
      · rw [heq] at hlt_lower; exact lt_irrefl _ hlt_lower
      · exact absurd hlt_lower (not_lt_of_gt (strictMonoOn_adellMean_lower hm hqHi_mem hq_mem hlt))
    dsimp only [p, qHi, pHi] at hq_lt_qHi ⊢
    linarith
  have hp_hi : ∀ᶠ m : ℕ in Filter.atTop, p m ≤ 1 - (3 / 2 : ℝ) / (m : ℝ) ^ (1 - α) := by
    filter_upwards [hq_lo] with m hm
    dsimp only [p]
    linarith
  have ho_p : (fun m : ℕ ↦ 1 / ((m : ℝ) * r m)) =O[Filter.atTop] p := by
    refine IsBigO.of_bound (Real.exp 2) ?_
    filter_upwards [Filter.eventually_ge_atTop 1, hr_pos, hmn, hp_lo] with m hm hrm hm_lt hlo
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
    have hp_pos : 0 < p m := sub_pos.2 (adellQParam_mem_Ioo hm hm_lt).2
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hp_pos.le]
    have hexp : Real.exp 2 * (Real.exp (-2) / ((m : ℝ) * r m)) = 1 / ((m : ℝ) * r m) := by
      rw [Real.exp_neg]; field_simp [hm_pos.ne', hrm.ne']
    linarith [mul_le_mul_of_nonneg_left hlo (Real.exp_pos 2).le]
  have ho_q : (fun m : ℕ ↦ (m : ℝ) ^ (α - 1)) =O[Filter.atTop] q := by
    refine IsBigO.of_bound (2 / 3 : ℝ) ?_
    filter_upwards [Filter.eventually_ge_atTop 1, hmn, hq_lo] with m hm hm_lt hlo
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
    have hq_pos : 0 < q m := (adellQParam_mem_Ioo hm hm_lt).1
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hm_pos.le _), Real.norm_of_nonneg hq_pos.le]
    have heq : (m : ℝ) ^ (α - 1) = (2 / 3 : ℝ) * ((3 / 2 : ℝ) / (m : ℝ) ^ (1 - α)) := by
      rw [show α - 1 = -(1 - α) by ring, Real.rpow_neg hm_pos.le]
      ring
    linarith [mul_le_mul_of_nonneg_left hlo.le (by norm_num : (0 : ℝ) ≤ 2 / 3)]
  exact ⟨hp_lo, hp_hi, ho_p, ho_q⟩

/-- Taking square roots preserves `=Θ` for eventually nonnegative sequences. -/
theorem isTheta_sqrt_of_nonneg {f g : ℕ → ℝ} (hf : ∀ᶠ m in Filter.atTop, 0 ≤ f m)
    (hg : ∀ᶠ m in Filter.atTop, 0 ≤ g m) (h : f =Θ[Filter.atTop] g) :
    (fun m ↦ Real.sqrt (f m)) =Θ[Filter.atTop] (fun m ↦ Real.sqrt (g m)) := by
  obtain ⟨C', hC'⟩ := h.1.bound
  obtain ⟨c', hc'⟩ := h.2.bound
  refine ⟨IsBigO.of_bound (Real.sqrt (max C' 0)) ?_, IsBigO.of_bound (Real.sqrt (max c' 0)) ?_⟩
  · filter_upwards [hf, hg, hC'] with m hfm hgm hCm
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    rw [Real.norm_of_nonneg hfm, Real.norm_of_nonneg hgm] at hCm
    calc
      Real.sqrt (f m) ≤ Real.sqrt (max C' 0 * g m) :=
        Real.sqrt_le_sqrt (hCm.trans (mul_le_mul_of_nonneg_right (le_max_left C' 0) hgm))
      _ = Real.sqrt (max C' 0) * Real.sqrt (g m) := Real.sqrt_mul (le_max_right C' 0) _
  · filter_upwards [hf, hg, hc'] with m hfm hgm hcm
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    rw [Real.norm_of_nonneg hfm, Real.norm_of_nonneg hgm] at hcm
    calc
      Real.sqrt (g m) ≤ Real.sqrt (max c' 0 * f m) :=
        Real.sqrt_le_sqrt (hcm.trans (mul_le_mul_of_nonneg_right (le_max_left c' 0) hfm))
      _ = Real.sqrt (max c' 0) * Real.sqrt (f m) := Real.sqrt_mul (le_max_right c' 0) _

/-- High-end orders in the intermediate central regime: if $r_m > 0$, $r_m \to 0$,
$m r_m \to \infty$, and $1 - q_m \sim 1 / (m r_m)$, then
$\sigma_{m-1}^2 \sim \sigma_m^2 \sim m^2 r_m$, $1 / \sigma_m \sim 1 / (m \sqrt{r_m})$, and both
central-estimate remainder terms $1 / (p_m \sigma_m^2)$ and $1 / (p_m \sigma_{m-1} \sigma_m)$
have order $1 / m$. -/
theorem case3_high_end_orders {r : ℕ → ℝ} (hr_pos : ∀ᶠ m : ℕ in Filter.atTop, 0 < r m)
    (hr0 : Filter.Tendsto r Filter.atTop (𝓝 0))
    (hmr : Filter.Tendsto (fun m : ℕ ↦ (m : ℝ) * r m) Filter.atTop Filter.atTop)
    {q : ℕ → ℝ} (hq : ∀ᶠ m : ℕ in Filter.atTop, q m ∈ Set.Ioo (0 : ℝ) 1)
    (hp_theta : (fun m : ℕ ↦ 1 - q m) =Θ[Filter.atTop] (fun m : ℕ ↦ 1 / ((m : ℝ) * r m))) :
    let p : ℕ → ℝ := fun m ↦ 1 - q m
    ((fun m : ℕ ↦ adellSigmaPrevSq (q m) m) =Θ[Filter.atTop] (fun m : ℕ ↦ (m : ℝ) ^ 2 * r m)) ∧
      ((fun m : ℕ ↦ adellSigmaSq (q m) m) =Θ[Filter.atTop] (fun m : ℕ ↦ (m : ℝ) ^ 2 * r m)) ∧
      ((fun m : ℕ ↦ 1 / adellSigma (q m) m) =Θ[Filter.atTop]
        (fun m : ℕ ↦ 1 / ((m : ℝ) * Real.sqrt (r m)))) ∧
      ((fun m : ℕ ↦ 1 / (p m * adellSigmaSq (q m) m)) =Θ[Filter.atTop]
        (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ))) ∧
      ((fun m : ℕ ↦ 1 / (p m * adellSigmaPrev (q m) m * adellSigma (q m) m)) =Θ[Filter.atTop]
        (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ))) := by
  intro p
  obtain ⟨C, hC⟩ := hp_theta.1.bound
  obtain ⟨c, hc⟩ := hp_theta.2.bound
  have hc_pos : 0 < max c 1 := by positivity
  have hp_bounds : ∀ᶠ m : ℕ in Filter.atTop,
      (max c 1)⁻¹ / ((m : ℝ) * r m) ≤ p m ∧ p m ≤ max C 1 / ((m : ℝ) * r m) := by
    filter_upwards [Filter.eventually_ge_atTop 1, hr_pos, hq, hC, hc] with m hm hrm hqm hCm hcm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
    have hp_pos : 0 < p m := sub_pos.2 hqm.2
    rw [Real.norm_of_nonneg hp_pos.le, Real.norm_of_nonneg (by positivity)] at hCm hcm
    refine ⟨?_, ?_⟩
    · have h1 : 1 / ((m : ℝ) * r m) ≤ max c 1 * p m :=
        hcm.trans (mul_le_mul_of_nonneg_right (le_max_left c 1) hp_pos.le)
      rw [div_le_iff₀ (by positivity)] at h1 ⊢
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hc_pos.le)
      have heq : (max c 1)⁻¹ * (max c 1 * p m * ((m : ℝ) * r m)) =
          p m * ((m : ℝ) * r m) := by
        field_simp [hc_pos.ne']
      linarith
    · have hle := mul_le_mul_of_nonneg_right (le_max_left C 1)
        (by positivity : 0 ≤ 1 / ((m : ℝ) * r m))
      have heq : max C 1 * (1 / ((m : ℝ) * r m)) = max C 1 / ((m : ℝ) * r m) := by ring
      linarith
  have hp0 : Filter.Tendsto p Filter.atTop (𝓝 0) := by
    have h0 : Filter.Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) * r m)) Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hmr
    exact hp_theta.1.trans_tendsto h0
  have hmp_top : Filter.Tendsto (fun m : ℕ ↦ (m : ℝ) * p m) Filter.atTop Filter.atTop := by
    have hinv_r : Filter.Tendsto (fun m : ℕ ↦ (max c 1)⁻¹ / r m) Filter.atTop Filter.atTop := by
      have h0 : Filter.Tendsto r Filter.atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.2 ⟨hr0, hr_pos⟩
      have h_inv := tendsto_inv_nhdsGT_zero.comp h0
      simpa only [Function.comp_def, div_eq_mul_inv] using
        h_inv.const_mul_atTop (inv_pos.2 hc_pos)
    refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hinv_r
    filter_upwards [Filter.eventually_ge_atTop 1, hr_pos, hp_bounds] with m hm hrm hpb
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
    have h1 : (max c 1)⁻¹ / r m = (m : ℝ) * ((max c 1)⁻¹ / ((m : ℝ) * r m)) := by
      field_simp [hm_pos.ne', hrm.ne']
    rw [h1]
    exact mul_le_mul_of_nonneg_left hpb.1 hm_pos.le
  have hp_neglog_0 :
      Filter.Tendsto (fun m : ℕ ↦ p m * (-Real.log (p m))) Filter.atTop (𝓝 0) := by
    have hcomp := (Real.continuous_mul_log.tendsto 0).comp hp0
    simp only [zero_mul] at hcomp
    simpa only [Function.comp_def, mul_neg, neg_zero] using hcomp.neg
  have hsigmaPrevSq_theta :
      (fun m : ℕ ↦ adellSigmaPrevSq (q m) m) =Θ[Filter.atTop]
        (fun m : ℕ ↦ (m : ℝ) ^ 2 * r m) := by
    have h_mp_theta :
        (fun m : ℕ ↦ (m : ℝ) / p m) =Θ[Filter.atTop] (fun m : ℕ ↦ (m : ℝ) ^ 2 * r m) := by
      have hdiv := (isTheta_refl (fun m : ℕ ↦ (m : ℝ)) Filter.atTop).div hp_theta
      have hev : (fun m : ℕ ↦ (m : ℝ) / (1 / ((m : ℝ) * r m))) =ᶠ[Filter.atTop]
          (fun m : ℕ ↦ (m : ℝ) ^ 2 * r m) := by
        filter_upwards [Filter.eventually_ge_atTop 1, hr_pos] with m hm hrm
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
        field_simp [hm_pos.ne', hrm.ne']
      exact ⟨hdiv.1.congr' EventuallyEq.rfl hev, hdiv.2.congr' hev EventuallyEq.rfl⟩
    have h_asymp :
        (fun m : ℕ ↦ adellSigmaPrevSq (q m) m) =Θ[Filter.atTop] (fun m : ℕ ↦ (m : ℝ) / p m) := by
      have h_ub : ∀ᶠ m : ℕ in Filter.atTop, adellSigmaPrevSq (q m) m ≤ (m : ℝ) / p m := by
        filter_upwards [Filter.eventually_ge_atTop 2, hq] with m hm hqm
        have h9 := (lemma9_sigmaPrevSq_bounds (m := m) (by omega) hqm).2
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (by omega)
        have hp_pos : 0 < 1 - q m := sub_pos.2 hqm.2
        have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
        have hmq_pos : 0 < (m : ℝ) - q m := by linarith [hqm.2, hm1]
        have hratio_le : (m : ℝ) * (1 - q m) / ((m : ℝ) - q m) ≤ 1 := by
          rw [div_le_one hmq_pos]
          nlinarith [hqm.1]
        have hlog_nonpos : Real.log ((m : ℝ) * (1 - q m) / ((m : ℝ) - q m)) ≤ 0 :=
          Real.log_nonpos (div_nonneg (mul_nonneg hm_pos.le hp_pos.le) hmq_pos.le) hratio_le
        have hterm_nonpos :
            ((m : ℝ) / q m) * Real.log ((m : ℝ) * (1 - q m) / ((m : ℝ) - q m)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (div_nonneg hm_pos.le hqm.1.le) hlog_nonpos
        exact h9.trans (by dsimp only [p]; linarith)
      have h_lb :
          ∀ᶠ m : ℕ in Filter.atTop, (1 / 4 : ℝ) * ((m : ℝ) / p m) ≤ adellSigmaPrevSq (q m) m := by
        filter_upwards [Filter.eventually_ge_atTop 4, hq, hmp_top.eventually_gt_atTop 2,
          hp0.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
          hp_neglog_0.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))]
          with m hm hqm hmp_gt hp_lt hplog
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (by omega)
        have hp_pos : 0 < p m := sub_pos.2 hqm.2
        have hq_ge : 1 / 2 ≤ q m := by dsimp only [p] at hp_lt; linarith
        have h9 := (lemma9_sigmaPrevSq_bounds (m := m) (by omega) hqm).1
        have hlead : (1 / 2 : ℝ) * ((m : ℝ) / p m) ≤
            (m : ℝ) * ((m : ℝ) - 1) / ((m : ℝ) * p m + q m) := by
          rw [mul_div_assoc', div_le_div_iff₀ hp_pos (by positivity)]
          have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          have h1 : (m : ℝ) * p m + q m ≤ (3 / 2 : ℝ) * ((m : ℝ) * p m) := by
            have : q m ≤ 1 := hqm.2.le
            linarith
          have h2 : (3 / 4 : ℝ) * (m : ℝ) ≤ (m : ℝ) - 1 := by linarith
          calc
            1 / 2 * (m : ℝ) * ((m : ℝ) * p m + q m)
                ≤ 1 / 2 * (m : ℝ) * ((3 / 2 : ℝ) * ((m : ℝ) * p m)) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = (3 / 4 : ℝ) * (m : ℝ) * ((m : ℝ) * p m) := by ring
            _ ≤ ((m : ℝ) - 1) * ((m : ℝ) * p m) :=
              mul_le_mul_of_nonneg_right h2 (by positivity)
            _ = (m : ℝ) * ((m : ℝ) - 1) * p m := by ring
        have harg_ge : p m ≤ (((m : ℝ) - 1) * p m + 1) / (m : ℝ) := by
          rw [le_div_iff₀ hm_pos]
          have : p m < 1 := by dsimp only [p]; linarith [hqm.1]
          linarith
        have hlog_ge : Real.log (p m) ≤ Real.log ((((m : ℝ) - 1) * p m + 1) / (m : ℝ)) :=
          Real.log_le_log hp_pos harg_ge
        have hlog_neg_bd : -((m : ℝ) / q m) * Real.log (p m) ≤ (1 / 4 : ℝ) * ((m : ℝ) / p m) := by
          have h_inv_q : (m : ℝ) / q m ≤ 2 * (m : ℝ) := by
            rw [div_le_iff₀ hqm.1]
            nlinarith
          have hneglog : 0 ≤ -Real.log (p m) :=
            neg_nonneg.2 (Real.log_nonpos hp_pos.le (hp_lt.le.trans (by norm_num)))
          calc
            -((m : ℝ) / q m) * Real.log (p m) = ((m : ℝ) / q m) * (-Real.log (p m)) := by ring
            _ ≤ (2 * (m : ℝ)) * (-Real.log (p m)) := mul_le_mul_of_nonneg_right h_inv_q hneglog
            _ = 2 * (p m * (-Real.log (p m))) * ((m : ℝ) / p m) := by
              field_simp [hp_pos.ne']
            _ ≤ (2 * (1 / 8)) * ((m : ℝ) / p m) := by gcongr
            _ = (1 / 4 : ℝ) * ((m : ℝ) / p m) := by norm_num
        have hlog_term_ge :
            -(1 / 4 : ℝ) * ((m : ℝ) / p m) ≤
              ((m : ℝ) / q m) * Real.log ((((m : ℝ) - 1) * p m + 1) / (m : ℝ)) := by
          have hmul := mul_le_mul_of_nonneg_left hlog_ge (div_nonneg hm_pos.le hqm.1.le)
          linarith
        have h9' : (m : ℝ) * ((m : ℝ) - 1) / ((m : ℝ) * p m + q m) +
            ((m : ℝ) / q m) * Real.log ((((m : ℝ) - 1) * p m + 1) / (m : ℝ)) ≤
            adellSigmaPrevSq (q m) m := by
          dsimp only [p] at h9 ⊢
          exact h9
        linarith
      exact ⟨IsBigO.of_bound 1 (by
          filter_upwards [Filter.eventually_ge_atTop 2, hq, h_ub] with m hm hqm hub
          have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (by omega)
          have hp_pos : 0 < p m := sub_pos.2 hqm.2
          rw [Real.norm_of_nonneg (adellSigmaPrevSq_nonneg hqm.1.le m),
            Real.norm_of_nonneg (div_nonneg hm_pos.le hp_pos.le), one_mul]
          exact hub),
        IsBigO.of_bound 4 (by
          filter_upwards [Filter.eventually_ge_atTop 2, hq, h_lb] with m hm hqm hlb
          have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (by omega)
          have hp_pos : 0 < p m := sub_pos.2 hqm.2
          rw [Real.norm_of_nonneg (div_nonneg hm_pos.le hp_pos.le),
            Real.norm_of_nonneg (adellSigmaPrevSq_nonneg hqm.1.le m)]
          linarith)⟩
    exact h_asymp.trans h_mp_theta
  have hsigmaSq_theta :
      (fun m : ℕ ↦ adellSigmaSq (q m) m) =Θ[Filter.atTop] (fun m : ℕ ↦ (m : ℝ) ^ 2 * r m) := by
    have hq_div_p2 :
        (fun m : ℕ ↦ q m / p m ^ 2) =O[Filter.atTop] (fun m : ℕ ↦ (m : ℝ) ^ 2 * r m) := by
      have h_eq : (fun m : ℕ ↦ 1 / p m ^ 2) =Θ[Filter.atTop]
          (fun m : ℕ ↦ (m : ℝ) ^ 2 * r m ^ 2) := by
        have hinv := hp_theta.symm.inv
        have h1 := hinv.pow 2
        have hev1 : (fun m : ℕ ↦ (1 / ((m : ℝ) * r m))⁻¹ ^ 2) =ᶠ[Filter.atTop]
            (fun m : ℕ ↦ (m : ℝ) ^ 2 * r m ^ 2) := by
          filter_upwards with m; rw [one_div, inv_inv, mul_pow]
        have hev2 : (fun m : ℕ ↦ (p m)⁻¹ ^ 2) =ᶠ[Filter.atTop]
            (fun m : ℕ ↦ 1 / p m ^ 2) := by
          filter_upwards with m; rw [one_div, inv_pow]
        exact ⟨h1.2.congr' hev2 hev1, h1.1.congr' hev1 hev2⟩
      have hr2_o : (fun m : ℕ ↦ (m : ℝ) ^ 2 * r m ^ 2) =O[Filter.atTop]
          (fun m : ℕ ↦ (m : ℝ) ^ 2 * r m) := by
        refine IsBigO.of_bound 1 ?_
        filter_upwards [hr_pos, hr0.eventually (Iio_mem_nhds one_pos)] with m hrm hrm1
        rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
        calc
          (m : ℝ) ^ 2 * r m ^ 2 = ((m : ℝ) ^ 2 * r m) * r m := by ring
          _ ≤ (m : ℝ) ^ 2 * r m :=
            mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) hrm.le) hrm1.le
      have hq_o : (fun m : ℕ ↦ q m / p m ^ 2) =O[Filter.atTop] (fun m : ℕ ↦ 1 / p m ^ 2) := by
        refine IsBigO.of_bound 1 ?_
        filter_upwards [hq] with m hqm
        have hp_pos : 0 < p m := sub_pos.2 hqm.2
        rw [Real.norm_of_nonneg (div_nonneg hqm.1.le (sq_nonneg _)),
          Real.norm_of_nonneg (div_nonneg zero_le_one (sq_nonneg _)), one_mul]
        exact div_le_div_of_nonneg_right hqm.2.le (sq_nonneg _)
      exact (hq_o.trans h_eq.isBigO).trans hr2_o
    have h_add : (fun m : ℕ ↦ adellSigmaSq (q m) m) =O[Filter.atTop]
        (fun m : ℕ ↦ (m : ℝ) ^ 2 * r m) := by
      have hev : (fun m : ℕ ↦ adellSigmaSq (q m) m) =ᶠ[Filter.atTop]
          (fun m : ℕ ↦ adellSigmaPrevSq (q m) m + q m / p m ^ 2) := by
        filter_upwards [Filter.eventually_ge_atTop 1] with m hm
        exact adellSigmaSq_eq_add hm
      exact (hsigmaPrevSq_theta.isBigO.add hq_div_p2).congr' hev.symm EventuallyEq.rfl
    have h_lo : (fun m : ℕ ↦ (m : ℝ) ^ 2 * r m) =O[Filter.atTop]
        (fun m : ℕ ↦ adellSigmaSq (q m) m) := by
      refine hsigmaPrevSq_theta.2.trans (IsBigO.of_bound 1 ?_)
      filter_upwards [Filter.eventually_ge_atTop 1, hq] with m hm hqm
      have hnonneg1 := adellSigmaPrevSq_nonneg hqm.1.le m
      have hnonneg2 := adellSigmaSq_nonneg hqm.1.le m
      rw [Real.norm_of_nonneg hnonneg1, Real.norm_of_nonneg hnonneg2, one_mul,
        adellSigmaSq_eq_add hm]
      linarith [div_nonneg hqm.1.le (sq_nonneg (1 - q m))]
    exact ⟨h_add, h_lo⟩
  have hr_nonneg : ∀ᶠ m : ℕ in Filter.atTop, 0 ≤ (m : ℝ) ^ 2 * r m := by
    filter_upwards [hr_pos] with m hrm
    positivity
  have hsigmaPrev_nonneg : ∀ᶠ m : ℕ in Filter.atTop, 0 ≤ adellSigmaPrevSq (q m) m := by
    filter_upwards [hq] with m hqm
    exact adellSigmaPrevSq_nonneg hqm.1.le m
  have hsigma_nonneg : ∀ᶠ m : ℕ in Filter.atTop, 0 ≤ adellSigmaSq (q m) m := by
    filter_upwards [hq] with m hqm
    exact adellSigmaSq_nonneg hqm.1.le m
  have h_sqrt_target :
      (fun m : ℕ ↦ Real.sqrt ((m : ℝ) ^ 2 * r m)) =ᶠ[Filter.atTop]
        (fun m : ℕ ↦ (m : ℝ) * Real.sqrt (r m)) := by
    filter_upwards with m
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg m)]
  have hsigmaPrev_theta :
      (fun m : ℕ ↦ adellSigmaPrev (q m) m) =Θ[Filter.atTop]
        (fun m : ℕ ↦ (m : ℝ) * Real.sqrt (r m)) := by
    have h0 := isTheta_sqrt_of_nonneg hsigmaPrev_nonneg hr_nonneg hsigmaPrevSq_theta
    exact ⟨h0.1.congr' EventuallyEq.rfl h_sqrt_target,
      h0.2.congr' h_sqrt_target EventuallyEq.rfl⟩
  have hsigma_theta :
      (fun m : ℕ ↦ adellSigma (q m) m) =Θ[Filter.atTop]
        (fun m : ℕ ↦ (m : ℝ) * Real.sqrt (r m)) := by
    have h0 := isTheta_sqrt_of_nonneg hsigma_nonneg hr_nonneg hsigmaSq_theta
    exact ⟨h0.1.congr' EventuallyEq.rfl h_sqrt_target,
      h0.2.congr' h_sqrt_target EventuallyEq.rfl⟩
  have hinv_sigma_theta :
      (fun m : ℕ ↦ 1 / adellSigma (q m) m) =Θ[Filter.atTop]
        (fun m : ℕ ↦ 1 / ((m : ℝ) * Real.sqrt (r m))) := by
    simpa only [one_div] using hsigma_theta.inv
  have hrem1_theta :
      (fun m : ℕ ↦ 1 / (p m * adellSigmaSq (q m) m)) =Θ[Filter.atTop]
        (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ)) := by
    have hprod := hp_theta.mul hsigmaSq_theta
    have hev : (fun m : ℕ ↦ (1 / ((m : ℝ) * r m)) * ((m : ℝ) ^ 2 * r m)) =ᶠ[Filter.atTop]
        (fun m : ℕ ↦ (m : ℝ)) := by
      filter_upwards [Filter.eventually_ge_atTop 1, hr_pos] with m hm hrm
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
      field_simp [hm_pos.ne', hrm.ne']
    have hden : (fun m : ℕ ↦ p m * adellSigmaSq (q m) m) =Θ[Filter.atTop] (fun m : ℕ ↦ (m : ℝ)) :=
      ⟨hprod.1.congr' EventuallyEq.rfl hev, hprod.2.congr' hev EventuallyEq.rfl⟩
    simpa only [one_div] using hden.inv
  have hrem2_theta :
      (fun m : ℕ ↦ 1 / (p m * adellSigmaPrev (q m) m * adellSigma (q m) m)) =Θ[Filter.atTop]
        (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ)) := by
    have hprod := (hp_theta.mul hsigmaPrev_theta).mul hsigma_theta
    have hev :
        (fun m : ℕ ↦
            1 / ((m : ℝ) * r m) * ((m : ℝ) * Real.sqrt (r m)) * ((m : ℝ) * Real.sqrt (r m))) =ᶠ[
            Filter.atTop]
          (fun m : ℕ ↦ (m : ℝ)) := by
      filter_upwards [Filter.eventually_ge_atTop 1, hr_pos] with m hm hrm
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
      have hsq : Real.sqrt (r m) * Real.sqrt (r m) = r m := Real.mul_self_sqrt hrm.le
      calc
        1 / ((m : ℝ) * r m) * ((m : ℝ) * Real.sqrt (r m)) * ((m : ℝ) * Real.sqrt (r m))
            = (m : ℝ) ^ 2 * (Real.sqrt (r m) * Real.sqrt (r m)) / ((m : ℝ) * r m) := by ring
        _ = (m : ℝ) ^ 2 * r m / ((m : ℝ) * r m) := by rw [hsq]
        _ = (m : ℝ) := by field_simp [hm_pos.ne', hrm.ne']
    have hden :
        (fun m : ℕ ↦ p m * adellSigmaPrev (q m) m * adellSigma (q m) m) =Θ[Filter.atTop]
          (fun m : ℕ ↦ (m : ℝ)) :=
      ⟨hprod.1.congr' EventuallyEq.rfl hev, hprod.2.congr' hev EventuallyEq.rfl⟩
    simpa only [one_div] using hden.inv
  exact ⟨hsigmaPrevSq_theta, hsigmaSq_theta, hinv_sigma_theta, hrem1_theta, hrem2_theta⟩

end Case3

end

end Papers.arxiv_2407_08246
