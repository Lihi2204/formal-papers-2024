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
public import Papers.arxiv_2407_08246.DiscussionCase3

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Central-Region Boundary Regime (Case 4) and Intended-Domain Witnesses

This module completes the formalization of Section 5 ("Discussion") of José A. Adell's preprint
*Explicit estimates for the Stirling numbers of the second kind* (`arXiv:2407.08246`), covering
Case 4 (the central-region boundary $r_m \sim r \in (0, \infty)$), a counterexample under literal
`~` scaling together with the sharp boundary-matching theorem, and explicit joint intended-domain
parameter witnesses for Theorems 3, 4, 5, and Lemma 9, in Lean with standard Lean axioms.

## Main declarations

- Case 4 (boundary $r_m \sim r \in (0, \infty)$) and literal-$\Theta$ counterexample:
  `case4_central_orders`, `case4_literal_theta_counterexample`.
- Joint intended-domain non-vacuity witnesses:
  `th3_witness_48_51`, `th4_witness_3_8`, `th4_witness_2_5`, `th5_lemma9_witness_5_10`.

## Source correspondence

Source file: `AdellARXIV2024.tex` (Section 5, lines 682–690):
- Case 4 (lines 682–689): `case4_central_orders`, `case4_literal_theta_counterexample`.

## Formalization notes

In Case 4 (`arXiv:2407.08246`, line 682), under the paper's `~` notation (lines 603–606,
equivalent to `Asymptotics.IsTheta`), the assumption $n_m - m \sim m \log(m r_m)$ with
$r_m \sim r \in (0, \infty)$ permits $n_m - m = \lceil 2 m \log m \rceil$ ($r_m = 1$), for
which $m (1 - q(n_m, m)) \to 0$ rather than $p_m \sim 1 / m$ (`case4_literal_theta_counterexample`).
Under the boundary-matching condition $(n_m - m) / m - \log(m r_m) = O(1)$, all stated orders hold
(`case4_central_orders`).
-/

@[expose] public section

namespace Papers.arxiv_2407_08246

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology

/-! ### Case 4: Boundary Regime $r_m \sim r \in (0, \infty)$ -/

section Case4

/-- Central-boundary orders under the matching condition $r_m > 0$, $r_m \sim 1$, and
$(n_m - m) / m - \log(m r_m) = O(1)$: $p_m = 1 - q(n_m, m) \sim 1 / m$,
$\sigma_{m-1}^2 \sim \sigma_m^2 \sim m^2$, and
$1 / \sigma_m \sim 1 / \sigma_{m-1} \sim 1 / (p_m \sigma_m^2) \sim 1 / (p_m \sigma_{m-1} \sigma_m)
\sim 1 / m$. -/
theorem case4_central_orders {r : ℕ → ℝ} (hr_pos : ∀ᶠ m : ℕ in Filter.atTop, 0 < r m)
    (hr_theta : r =Θ[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ))) {n : ℕ → ℕ}
    (hdiff : (fun m : ℕ ↦ ((n m : ℝ) - (m : ℝ)) / (m : ℝ) - Real.log ((m : ℝ) * r m))
      =O[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ))) :
    let q : ℕ → ℝ := fun m ↦ adellQParam (n m) m
    let p : ℕ → ℝ := fun m ↦ 1 - q m
    (p =Θ[Filter.atTop] (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ))) ∧
      ((fun m : ℕ ↦ adellSigmaPrevSq (q m) m) =Θ[Filter.atTop] (fun m : ℕ ↦ (m : ℝ) ^ 2)) ∧
      ((fun m : ℕ ↦ adellSigmaSq (q m) m) =Θ[Filter.atTop] (fun m : ℕ ↦ (m : ℝ) ^ 2)) ∧
      ((fun m : ℕ ↦ 1 / adellSigma (q m) m) =Θ[Filter.atTop] (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ))) ∧
      ((fun m : ℕ ↦ 1 / adellSigmaPrev (q m) m) =Θ[Filter.atTop]
        (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ))) ∧
      ((fun m : ℕ ↦ 1 / (p m * adellSigmaSq (q m) m)) =Θ[Filter.atTop]
        (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ))) ∧
      ((fun m : ℕ ↦ 1 / (p m * adellSigmaPrev (q m) m * adellSigma (q m) m)) =Θ[Filter.atTop]
        (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ))) := by
  intro q p
  obtain ⟨C₁, hC₁⟩ := hr_theta.1.bound
  obtain ⟨C₂, hC₂⟩ := hr_theta.2.bound
  obtain ⟨C₃, hC₃⟩ := hdiff.bound
  let K : ℝ := 1 + max |Real.log (max C₂ 1)| |Real.log (max C₁ 1)| + max C₃ 0
  have hK_ge : 1 ≤ K := by
    dsimp only [K]
    linarith [le_max_right C₃ 0,
      le_max_left |Real.log (max C₂ 1)| |Real.log (max C₁ 1)|,
      abs_nonneg (Real.log (max C₂ 1))]
  have hratio_band :
      ∀ᶠ m : ℕ in Filter.atTop,
        Real.log (m : ℝ) - K ≤ (n m : ℝ) / (m : ℝ) ∧
          (n m : ℝ) / (m : ℝ) ≤ Real.log (m : ℝ) + K := by
    filter_upwards [Filter.eventually_ge_atTop 1, hr_pos, hC₁, hC₂, hC₃]
      with m hm hrm hr1 hr2 hd
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
    rw [Real.norm_of_nonneg hrm.le, norm_one, mul_one] at hr1
    rw [norm_one, Real.norm_of_nonneg hrm.le] at hr2
    rw [Real.norm_eq_abs, norm_one, mul_one] at hd
    have hrm_le : r m ≤ max C₁ 1 := hr1.trans (le_max_left C₁ 1)
    have hrm_ge : (max C₂ 1)⁻¹ ≤ r m := by
      have h1 : 1 ≤ max C₂ 1 * r m :=
        hr2.trans (mul_le_mul_of_nonneg_right (le_max_left C₂ 1) hrm.le)
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      linarith
    have hlog_rm_ub : Real.log (r m) ≤ Real.log (max C₁ 1) := Real.log_le_log hrm hrm_le
    have hlog_rm_lb : -Real.log (max C₂ 1) ≤ Real.log (r m) := by
      rw [← Real.log_inv]
      exact Real.log_le_log (by positivity) hrm_ge
    have hlog_abs : |Real.log (r m)| ≤ max |Real.log (max C₂ 1)| |Real.log (max C₁ 1)| := by
      rw [abs_le]
      constructor
      · linarith [le_abs_self (Real.log (max C₂ 1)),
          le_max_left |Real.log (max C₂ 1)| |Real.log (max C₁ 1)|]
      · linarith [le_abs_self (Real.log (max C₁ 1)),
          le_max_right |Real.log (max C₂ 1)| |Real.log (max C₁ 1)|]
    have hdiff_abs : |((n m : ℝ) - (m : ℝ)) / (m : ℝ) - Real.log ((m : ℝ) * r m)| ≤ max C₃ 0 :=
      hd.trans (le_max_left C₃ 0)
    have hlog_mul : Real.log ((m : ℝ) * r m) = Real.log (m : ℝ) + Real.log (r m) :=
      Real.log_mul hm_pos.ne' hrm.ne'
    have hsub : ((n m : ℝ) - (m : ℝ)) / (m : ℝ) = (n m : ℝ) / (m : ℝ) - 1 := by
      field_simp [hm_pos.ne']
    rw [hlog_mul, hsub, abs_le] at hdiff_abs
    rw [abs_le] at hlog_abs
    dsimp only [K]
    constructor <;> linarith
  have hlog_top : Filter.Tendsto (fun m : ℕ ↦ Real.log (m : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hmn : ∀ᶠ m : ℕ in Filter.atTop, m < n m := by
    filter_upwards [Filter.eventually_ge_atTop 1, hratio_band, hlog_top.eventually_gt_atTop (K + 1)]
      with m hm hband hlg
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
    have hgt1 : 1 < (n m : ℝ) / (m : ℝ) := by linarith [hband.1]
    exact_mod_cast (one_lt_div hm_pos).1 hgt1
  have hp_lo : ∀ᶠ m : ℕ in Filter.atTop, Real.exp (-(K + 2)) / (m : ℝ) ≤ p m := by
    let cLo : ℝ := Real.exp (-(K + 2))
    let pHi : ℕ → ℝ := fun m ↦ cLo / (m : ℝ)
    let qHi : ℕ → ℝ := fun m ↦ 1 - pHi m
    have hcLo_pos : 0 < cLo := Real.exp_pos _
    filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (2 * cLo) + 2), hmn, hratio_band,
      hlog_top.eventually_gt_atTop 1] with m hm hm_lt hband hlg
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (by omega)
    have hpHi_pos : 0 < pHi m := div_pos hcLo_pos hm_pos
    have hm_ge : 2 * cLo + 2 ≤ (m : ℝ) := by
      have h1 : (Nat.ceil (2 * cLo) : ℝ) + 2 ≤ (m : ℝ) := by exact_mod_cast hm
      linarith [Nat.le_ceil (2 * cLo)]
    have hpHi_lt : pHi m < 1 := by
      dsimp only [pHi]; rw [div_lt_one hm_pos]; linarith
    have hqHi_mem : qHi m ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.2 hpHi_lt, by linarith⟩
    have hq_mem : q m ∈ Set.Ioo (0 : ℝ) 1 := adellQParam_mem_Ioo (by omega) hm_lt
    have harg_pos : 0 < 1 - qHi m * ((m : ℝ) - 1) / (m : ℝ) := by
      have h1 : qHi m * ((m : ℝ) - 1) / (m : ℝ) ≤ qHi m := by
        rw [div_le_iff₀ hm_pos]
        exact mul_le_mul_of_nonneg_left (by linarith) hqHi_mem.1.le
      linarith [hqHi_mem.2]
    have harg_lt : 1 - qHi m * ((m : ℝ) - 1) / (m : ℝ) < (cLo + 1) / (m : ℝ) := by
      have heq : 1 - qHi m * ((m : ℝ) - 1) / (m : ℝ) = pHi m + qHi m / (m : ℝ) := by
        dsimp only [qHi]; field_simp [hm_pos.ne']; ring
      rw [heq]
      have hqHi_div : qHi m / (m : ℝ) < 1 / (m : ℝ) := div_lt_div_of_pos_right hqHi_mem.2 hm_pos
      dsimp only [pHi]
      linarith [show (cLo + 1) / (m : ℝ) = cLo / (m : ℝ) + 1 / (m : ℝ) by ring]
    have hcLo_lt1 : cLo + 1 < Real.exp 1 := by
      have hcLo_le1 : cLo ≤ Real.exp (-3) := Real.exp_le_exp.2 (by linarith)
      have h1 : Real.exp (-3) ≤ 1 := by
        rw [Real.exp_le_one_iff]; norm_num
      have h2 : 2 < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
      linarith
    have hlog_neg : Real.log (m : ℝ) - 1 < -Real.log (1 - qHi m * ((m : ℝ) - 1) / (m : ℝ)) := by
      have h1 := Real.log_lt_log harg_pos (harg_lt.trans (div_lt_div_of_pos_right hcLo_lt1 hm_pos))
      rw [Real.log_div (Real.exp_pos 1).ne' hm_pos.ne', Real.log_exp] at h1
      linarith
    have hmpHi_eq : 1 / ((m : ℝ) * (1 - qHi m)) = Real.exp (K + 2) := by
      have h1q : 1 - qHi m = pHi m := by dsimp only [qHi]; ring
      rw [h1q]
      dsimp only [pHi, cLo]
      rw [mul_div_cancel₀ _ hm_pos.ne', Real.exp_neg, one_div, inv_inv]
    have hexp_ge : K + 2 ≤ Real.exp (K + 2) := by
      linarith [Real.add_one_le_exp (K + 2)]
    have hlow_gt : (n m : ℝ) / (m : ℝ) < 1 / ((m : ℝ) * (1 - qHi m)) -
        (1 / qHi m) * Real.log (1 - qHi m * ((m : ℝ) - 1) / (m : ℝ)) := by
      have hq_inv : 1 < 1 / qHi m := one_lt_one_div hqHi_mem.1 hqHi_mem.2
      have hmul := mul_lt_mul_of_pos_left hlog_neg (inv_pos.2 hqHi_mem.1)
      rw [← one_div] at hmul
      have h2 : Real.log (m : ℝ) - 1 < (1 / qHi m) * (Real.log (m : ℝ) - 1) := by nlinarith
      have heq_mul : (1 / qHi m) * -Real.log (1 - qHi m * ((m : ℝ) - 1) / (m : ℝ)) =
          -(1 / qHi m) * Real.log (1 - qHi m * ((m : ℝ) - 1) / (m : ℝ)) := by ring
      linarith [hband.2]
    have h9 := (lemma9_mean_bounds_adellQParam (m := m) (n := n m) (by omega) hm_lt).1
    have hlt_lower : 1 / ((m : ℝ) * (1 - q m)) -
        (1 / q m) * Real.log (1 - q m * ((m : ℝ) - 1) / (m : ℝ)) <
        1 / ((m : ℝ) * (1 - qHi m)) -
          (1 / qHi m) * Real.log (1 - qHi m * ((m : ℝ) - 1) / (m : ℝ)) := by
      dsimp only [q] at h9 ⊢
      linarith
    have hq_lt : q m < qHi m := by
      by_contra hle
      push Not at hle
      change qHi m ≤ q m at hle
      rcases eq_or_lt_of_le hle with heq | hlt
      · rw [heq] at hlt_lower; exact lt_irrefl _ hlt_lower
      · exact absurd hlt_lower (not_lt_of_gt
          (strictMonoOn_adellMean_lower (by omega) hqHi_mem hq_mem hlt))
    dsimp only [p, qHi, pHi, cLo] at hq_lt ⊢
    linarith
  have hp_ub : ∀ᶠ m : ℕ in Filter.atTop, p m ≤ Real.exp (K + 2) / (m : ℝ) := by
    let cHi : ℝ := Real.exp (K + 2)
    let pLo : ℕ → ℝ := fun m ↦ cHi / (m : ℝ)
    let qLo : ℕ → ℝ := fun m ↦ 1 - pLo m
    have hcHi_pos : 0 < cHi := Real.exp_pos _
    have hlog_div_0 :
        Filter.Tendsto (fun m : ℕ ↦ Real.log (m : ℝ) / (m : ℝ)) Filter.atTop (𝓝 0) := by
      have h2sqrt : Filter.Tendsto (fun m : ℕ ↦ 2 / Real.sqrt (m : ℝ)) Filter.atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      have h_lb : ∀ᶠ m : ℕ in Filter.atTop, (0 : ℝ) ≤ Real.log (m : ℝ) / (m : ℝ) := by
        filter_upwards [Filter.eventually_ge_atTop 1] with m hm
        exact div_nonneg (Real.log_nonneg (by exact_mod_cast hm)) (Nat.cast_nonneg m)
      have h_ub : ∀ᶠ m : ℕ in Filter.atTop, Real.log (m : ℝ) / (m : ℝ) ≤ 2 / Real.sqrt (m : ℝ) := by
        filter_upwards [Filter.eventually_ge_atTop 1] with m hm
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
        have hsqrt := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hm_pos)
        rw [Real.log_sqrt hm_pos.le] at hsqrt
        have hlog_le : Real.log (m : ℝ) ≤ 2 * Real.sqrt (m : ℝ) := by linarith
        have hsq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
        calc
          Real.log (m : ℝ) / (m : ℝ) ≤ (2 * Real.sqrt (m : ℝ)) / (m : ℝ) :=
            div_le_div_of_nonneg_right hlog_le hm_pos.le
          _ = (2 * Real.sqrt (m : ℝ)) / (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ)) := by rw [hsq]
          _ = 2 / Real.sqrt (m : ℝ) := by field_simp [(Real.sqrt_pos.2 hm_pos).ne']
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2sqrt h_lb h_ub
    have hlog_cm :
        Filter.Tendsto (fun m : ℕ ↦ 2 * cHi * (Real.log (m : ℝ) / (m : ℝ)))
          Filter.atTop (𝓝 0) := by
      simpa only [mul_zero] using hlog_div_0.const_mul (2 * cHi)
    filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (2 * cHi) + 2), hmn, hratio_band,
      hlog_top.eventually_ge_atTop (K + 2),
      hlog_cm.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
      with m hm hm_lt hband hlog_ge hlog_small
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (by omega)
    have hm_ge : 2 * cHi + 2 ≤ (m : ℝ) := by
      have h1 : (Nat.ceil (2 * cHi) : ℝ) + 2 ≤ (m : ℝ) := by exact_mod_cast hm
      linarith [Nat.le_ceil (2 * cHi)]
    have hpLo_pos : 0 < pLo m := div_pos hcHi_pos hm_pos
    have hpLo_le_half : pLo m ≤ 1 / 2 := by
      dsimp only [pLo]
      rw [div_le_iff₀ hm_pos]
      linarith
    have hqLo_mem : qLo m ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp only [qLo]; linarith, by linarith⟩
    have hq_mem : q m ∈ Set.Ioo (0 : ℝ) 1 := adellQParam_mem_Ioo (by omega) hm_lt
    have h1qLo : 1 - qLo m = pLo m := by dsimp only [qLo]; ring
    have hphi_eq :
        adellPhi (qLo m) m =
          1 / cHi + (1 / (1 - pLo m)) * (Real.log (m : ℝ) - (K + 2)) := by
      rw [adellPhi_def, h1qLo]
      have hlog_p : Real.log (pLo m) = Real.log cHi - Real.log (m : ℝ) := by
        dsimp only [pLo]; exact Real.log_div hcHi_pos.ne' hm_pos.ne'
      have hlog_cHi : Real.log cHi = K + 2 := by dsimp only [cHi]; exact Real.log_exp _
      have hmp : (m : ℝ) * pLo m = cHi := by
        dsimp only [pLo]; exact mul_div_cancel₀ _ hm_pos.ne'
      rw [hlog_p, hlog_cHi, hmp]
      dsimp only [qLo]
      ring
    have hinv_cHi_le : 1 / cHi ≤ 1 := by
      dsimp only [cHi]
      rw [div_le_one hcHi_pos]
      have h1 : (1 : ℝ) ≤ Real.exp 3 := by
        rw [Real.one_le_exp_iff]; norm_num
      exact h1.trans (Real.exp_le_exp.2 (by linarith))
    have hdiff_nonneg : 0 ≤ Real.log (m : ℝ) - (K + 2) := by linarith
    have hinv_qLo : 1 / (1 - pLo m) ≤ 1 + 2 * pLo m := by
      have h1p_ge : 1 / 2 ≤ 1 - pLo m := by linarith
      rw [div_le_iff₀ (by linarith)]
      have : 0 ≤ pLo m * (1 - 2 * pLo m) := mul_nonneg hpLo_pos.le (by linarith)
      linarith
    have hmul_term :
        (1 / (1 - pLo m)) * (Real.log (m : ℝ) - (K + 2)) ≤
          (Real.log (m : ℝ) - (K + 2)) + 2 * cHi * (Real.log (m : ℝ) / (m : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_right hinv_qLo hdiff_nonneg
      have h2 : (1 + 2 * pLo m) * (Real.log (m : ℝ) - (K + 2)) ≤
          (Real.log (m : ℝ) - (K + 2)) + 2 * cHi * (Real.log (m : ℝ) / (m : ℝ)) := by
        have hmul_le : 2 * pLo m * (Real.log (m : ℝ) - (K + 2)) ≤
            2 * cHi * (Real.log (m : ℝ) / (m : ℝ)) := by
          dsimp only [pLo]
          have hlog_le : Real.log (m : ℝ) - (K + 2) ≤ Real.log (m : ℝ) := by linarith
          calc
            2 * (cHi / (m : ℝ)) * (Real.log (m : ℝ) - (K + 2))
                ≤ 2 * (cHi / (m : ℝ)) * Real.log (m : ℝ) :=
              mul_le_mul_of_nonneg_left hlog_le (by positivity)
            _ = 2 * cHi * (Real.log (m : ℝ) / (m : ℝ)) := by ring
        linarith
      exact h1.trans h2
    have hphi_lt : adellPhi (qLo m) m < (n m : ℝ) / (m : ℝ) := by
      rw [hphi_eq]
      linarith [hband.1]
    have h9 := (lemma9_mean_bounds_adellQParam (m := m) (n := n m) (by omega) hm_lt).2
    have hlt_phi : adellPhi (qLo m) m < adellPhi (q m) m := by
      rw [← adellPhi_def] at h9
      exact lt_of_lt_of_le hphi_lt h9
    have hqLo_lt : qLo m < q m := by
      by_contra hle
      push Not at hle
      change q m ≤ qLo m at hle
      rcases eq_or_lt_of_le hle with heq | hlt
      · rw [heq] at hlt_phi; exact lt_irrefl _ hlt_phi
      · exact absurd hlt_phi (not_lt_of_gt (strictMonoOn_adellPhi (by omega) hq_mem hqLo_mem hlt))
    dsimp only [p, qLo, pLo, cHi] at hqLo_lt ⊢
    linarith
  have hp_theta : p =Θ[Filter.atTop] (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ)) := by
    refine ⟨IsBigO.of_bound (Real.exp (K + 2)) ?_, IsBigO.of_bound (Real.exp (K + 2)) ?_⟩
    · filter_upwards [Filter.eventually_ge_atTop 1, hmn, hp_ub] with m hm hm_lt hub
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
      have hp_pos : 0 < p m := sub_pos.2 (adellQParam_mem_Ioo hm hm_lt).2
      rw [Real.norm_of_nonneg hp_pos.le, Real.norm_of_nonneg (by positivity)]
      linarith [show Real.exp (K + 2) * ((1 : ℝ) / (m : ℝ)) = Real.exp (K + 2) / (m : ℝ) by ring]
    · filter_upwards [Filter.eventually_ge_atTop 1, hmn, hp_lo] with m hm hm_lt hlo
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
      have hp_pos : 0 < p m := sub_pos.2 (adellQParam_mem_Ioo hm hm_lt).2
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hp_pos.le]
      have heq : Real.exp (K + 2) * (Real.exp (-(K + 2)) / (m : ℝ)) = (1 : ℝ) / (m : ℝ) := by
        rw [Real.exp_neg]; field_simp [hm_pos.ne']
      linarith [mul_le_mul_of_nonneg_left hlo (Real.exp_pos (K + 2)).le]
  have hq_mem : ∀ᶠ m : ℕ in Filter.atTop, q m ∈ Set.Ioo (0 : ℝ) 1 := by
    filter_upwards [Filter.eventually_ge_atTop 1, hmn] with m hm hm_lt
    exact adellQParam_mem_Ioo hm hm_lt
  have hp0 : Filter.Tendsto p Filter.atTop (𝓝 0) := by
    have h0 : Filter.Tendsto (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ)) Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    exact hp_theta.1.trans_tendsto h0
  have hsigmaPrevSq_theta :
      (fun m : ℕ ↦ adellSigmaPrevSq (q m) m) =Θ[Filter.atTop] (fun m : ℕ ↦ (m : ℝ) ^ 2) := by
    let c := Real.exp (-(K + 2))
    let C := Real.exp (K + 2)
    have hc_pos : 0 < c := Real.exp_pos _
    have h_ub : ∀ᶠ m : ℕ in Filter.atTop, adellSigmaPrevSq (q m) m ≤ (1 / c) * (m : ℝ) ^ 2 := by
      filter_upwards [Filter.eventually_ge_atTop 2, hq_mem, hp_lo] with m hm hqm hlo
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (by omega)
      have hp_pos : 0 < 1 - q m := sub_pos.2 hqm.2
      have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
      have h9 := (lemma9_sigmaPrevSq_bounds (m := m) (by omega) hqm).2
      have hmq_pos : 0 < (m : ℝ) - q m := by linarith [hqm.2, hm1]
      have hratio_le : (m : ℝ) * (1 - q m) / ((m : ℝ) - q m) ≤ 1 := by
        rw [div_le_one hmq_pos]
        nlinarith [hqm.1]
      have hterm_nonpos :
          ((m : ℝ) / q m) * Real.log ((m : ℝ) * (1 - q m) / ((m : ℝ) - q m)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (div_nonneg hm_pos.le hqm.1.le)
          (Real.log_nonpos (div_nonneg (mul_nonneg hm_pos.le hp_pos.le) hmq_pos.le) hratio_le)
      have hmp : (m : ℝ) / p m ≤ (1 / c) * (m : ℝ) ^ 2 := by
        rw [div_le_iff₀ hp_pos]
        have hlo' : c ≤ (m : ℝ) * p m := by
          have := mul_le_mul_of_nonneg_left hlo hm_pos.le
          rwa [mul_div_cancel₀ _ hm_pos.ne'] at this
        calc
          (m : ℝ) = (1 / c) * (m : ℝ) * c := by field_simp [hc_pos.ne']
          _ ≤ (1 / c) * (m : ℝ) * ((m : ℝ) * p m) :=
            mul_le_mul_of_nonneg_left hlo' (by positivity)
          _ = (1 / c) * (m : ℝ) ^ 2 * p m := by ring
      have h9' : adellSigmaPrevSq (q m) m ≤ (m : ℝ) / p m := by
        dsimp only [p]; linarith
      exact h9'.trans hmp
    have h_lb : ∀ᶠ m : ℕ in Filter.atTop,
        (1 / (4 * (C + 1))) * (m : ℝ) ^ 2 ≤ adellSigmaPrevSq (q m) m := by
      have hlog_div_m :
          Filter.Tendsto (fun m : ℕ ↦ Real.log ((m : ℝ) / c) / (m : ℝ)) Filter.atTop (𝓝 0) := by
        have hlim0 :
            Filter.Tendsto (fun m : ℕ ↦ Real.log (m : ℝ) / (m : ℝ)) Filter.atTop (𝓝 0) := by
          have h2sqrt : Filter.Tendsto (fun m : ℕ ↦ 2 / Real.sqrt (m : ℝ)) Filter.atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2sqrt ?_ ?_
          · filter_upwards [Filter.eventually_ge_atTop 1] with m hm
            exact div_nonneg (Real.log_nonneg (by exact_mod_cast hm)) (Nat.cast_nonneg m)
          · filter_upwards [Filter.eventually_ge_atTop 1] with m hm
            have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
            have hsqrt := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hm_pos)
            rw [Real.log_sqrt hm_pos.le] at hsqrt
            have hsq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) :=
              Real.mul_self_sqrt hm_pos.le
            calc
              Real.log (m : ℝ) / (m : ℝ) ≤ (2 * Real.sqrt (m : ℝ)) / (m : ℝ) :=
                div_le_div_of_nonneg_right (by linarith) hm_pos.le
              _ = (2 * Real.sqrt (m : ℝ)) / (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ)) := by rw [hsq]
              _ = 2 / Real.sqrt (m : ℝ) := by field_simp [(Real.sqrt_pos.2 hm_pos).ne']
        have hconst : Filter.Tendsto (fun m : ℕ ↦ (-Real.log c) / (m : ℝ)) Filter.atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        have hsum := (hlim0.add hconst).congr' (by
          filter_upwards [Filter.eventually_ge_atTop 1] with m hm
          have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
          change Real.log (m : ℝ) / (m : ℝ) + (-Real.log c) / (m : ℝ) =
            Real.log ((m : ℝ) / c) / (m : ℝ)
          rw [Real.log_div hm_pos.ne' hc_pos.ne']
          ring)
        simpa only [add_zero] using hsum
      filter_upwards [Filter.eventually_ge_atTop 2, hq_mem, hp_lo, hp_ub,
        hp0.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
        hlog_div_m.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / (8 * (C + 1)) by positivity))]
        with m hm hqm hlo hhi hp_lt hlog_small
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (by omega)
      have hp_pos : 0 < p m := sub_pos.2 hqm.2
      have h9 := (lemma9_sigmaPrevSq_bounds (m := m) (by omega) hqm).1
      have hm_le_mul : (m : ℝ) / 2 ≤ (m : ℝ) - 1 := by
        have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        linarith
      have hmp_le : (m : ℝ) * p m + q m ≤ C + 1 := by
        have h1 : (m : ℝ) * p m ≤ C := by
          have := mul_le_mul_of_nonneg_left hhi hm_pos.le
          rwa [mul_div_cancel₀ _ hm_pos.ne'] at this
        linarith [hqm.2]
      have hlead : (1 / (2 * (C + 1))) * (m : ℝ) ^ 2 ≤
          (m : ℝ) * ((m : ℝ) - 1) / ((m : ℝ) * p m + q m) := by
        have hden_pos : 0 < (m : ℝ) * p m + q m :=
          add_pos (mul_pos hm_pos hp_pos) hqm.1
        rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) hden_pos]
        calc
          (m : ℝ) ^ 2 * ((m : ℝ) * p m + q m) ≤ (m : ℝ) ^ 2 * (C + 1) :=
            mul_le_mul_of_nonneg_left hmp_le (sq_nonneg _)
          _ = 2 * (C + 1) * ((m : ℝ) * ((m : ℝ) / 2)) := by ring
          _ ≤ 2 * (C + 1) * ((m : ℝ) * ((m : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm_le_mul hm_pos.le)
              (by positivity)
          _ = (m : ℝ) * ((m : ℝ) - 1) * (2 * (C + 1)) := by ring
      have harg_ge : c / (m : ℝ) ≤ (((m : ℝ) - 1) * p m + 1) / (m : ℝ) := by
        rw [div_le_div_iff₀ hm_pos hm_pos]
        have hmp_ge : c ≤ (m : ℝ) * p m := by
          have := mul_le_mul_of_nonneg_left hlo hm_pos.le
          rwa [mul_div_cancel₀ _ hm_pos.ne'] at this
        have : c ≤ ((m : ℝ) - 1) * p m + 1 := by
          have : p m ≤ 1 := by dsimp only [p]; linarith [hqm.1]
          linarith
        exact mul_le_mul_of_nonneg_right this hm_pos.le
      have hlog_ge : -Real.log ((m : ℝ) / c) ≤ Real.log ((((m : ℝ) - 1) * p m + 1) / (m : ℝ)) := by
        have heq : Real.log (c / (m : ℝ)) = -Real.log ((m : ℝ) / c) := by
          rw [← Real.log_inv, inv_div]
        rw [← heq]
        exact Real.log_le_log (div_pos hc_pos hm_pos) harg_ge
      have hlog_term : -(1 / (4 * (C + 1))) * (m : ℝ) ^ 2 ≤
          ((m : ℝ) / q m) * Real.log ((((m : ℝ) - 1) * p m + 1) / (m : ℝ)) := by
        have hq_ge : 1 / 2 ≤ q m := by dsimp only [p] at hp_lt; linarith
        have hq_inv : (m : ℝ) / q m ≤ 2 * (m : ℝ) := by
          rw [div_le_iff₀ hqm.1]; nlinarith
        have hmc_ge1 : 1 ≤ (m : ℝ) / c := by
          rw [one_le_div hc_pos]
          have : p m ≤ 1 / 2 := hp_lt.le
          have h1 : c ≤ (m : ℝ) * p m := by
            have := mul_le_mul_of_nonneg_left hlo hm_pos.le
            rwa [mul_div_cancel₀ _ hm_pos.ne'] at this
          nlinarith
        have hlog_nonneg : 0 ≤ Real.log ((m : ℝ) / c) := Real.log_nonneg hmc_ge1
        have h1 : -((m : ℝ) / q m) * Real.log ((m : ℝ) / c) ≤
            ((m : ℝ) / q m) * Real.log ((((m : ℝ) - 1) * p m + 1) / (m : ℝ)) := by
          have hmul := mul_le_mul_of_nonneg_left hlog_ge (div_nonneg hm_pos.le hqm.1.le)
          linarith
        have h2 : (m : ℝ) / q m * Real.log ((m : ℝ) / c) ≤
            (1 / (4 * (C + 1))) * (m : ℝ) ^ 2 := by
          calc
            (m : ℝ) / q m * Real.log ((m : ℝ) / c)
                ≤ (2 * (m : ℝ)) * Real.log ((m : ℝ) / c) :=
              mul_le_mul_of_nonneg_right hq_inv hlog_nonneg
            _ = 2 * (m : ℝ) ^ 2 * (Real.log ((m : ℝ) / c) / (m : ℝ)) := by
              field_simp [hm_pos.ne']
            _ ≤ 2 * (m : ℝ) ^ 2 * (1 / (8 * (C + 1))) := by gcongr
            _ = (1 / (4 * (C + 1))) * (m : ℝ) ^ 2 := by
              have hC_ne : C + 1 ≠ 0 := by positivity
              field_simp [hC_ne]
              ring
        linarith
      have h9' : (m : ℝ) * ((m : ℝ) - 1) / ((m : ℝ) * p m + q m) +
          ((m : ℝ) / q m) * Real.log ((((m : ℝ) - 1) * p m + 1) / (m : ℝ)) ≤
          adellSigmaPrevSq (q m) m := by
        dsimp only [p] at h9 ⊢; exact h9
      have hhalf : (1 / (4 * (C + 1))) * (m : ℝ) ^ 2 =
          (1 / (2 * (C + 1))) * (m : ℝ) ^ 2 - (1 / (4 * (C + 1))) * (m : ℝ) ^ 2 := by
        have hC_ne : C + 1 ≠ 0 := by positivity
        field_simp [hC_ne]
        ring
      linarith
    refine ⟨IsBigO.of_bound (1 / c) ?_, IsBigO.of_bound (4 * (C + 1)) ?_⟩
    · filter_upwards [hq_mem, h_ub] with m hqm hub
      rw [Real.norm_of_nonneg (adellSigmaPrevSq_nonneg hqm.1.le m),
        Real.norm_of_nonneg (sq_nonneg _)]
      exact hub
    · filter_upwards [hq_mem, h_lb] with m hqm hlb
      rw [Real.norm_of_nonneg (sq_nonneg _),
        Real.norm_of_nonneg (adellSigmaPrevSq_nonneg hqm.1.le m)]
      have hmul := mul_le_mul_of_nonneg_left hlb (show (0 : ℝ) ≤ 4 * (C + 1) by positivity)
      have heq : 4 * (C + 1) * ((1 / (4 * (C + 1))) * (m : ℝ) ^ 2) = (m : ℝ) ^ 2 := by
        have hC_ne : C + 1 ≠ 0 := by positivity
        field_simp [hC_ne]
      linarith
  have hsigmaSq_theta :
      (fun m : ℕ ↦ adellSigmaSq (q m) m) =Θ[Filter.atTop] (fun m : ℕ ↦ (m : ℝ) ^ 2) := by
    have hq_div_p2 : (fun m : ℕ ↦ q m / p m ^ 2) =O[Filter.atTop] (fun m : ℕ ↦ (m : ℝ) ^ 2) := by
      have h_eq : (fun m : ℕ ↦ 1 / p m ^ 2) =Θ[Filter.atTop] (fun m : ℕ ↦ (m : ℝ) ^ 2) := by
        have hinv := hp_theta.symm.inv
        have h1 := hinv.pow 2
        have hev1 : (fun m : ℕ ↦ ((1 : ℝ) / (m : ℝ))⁻¹ ^ 2) =ᶠ[Filter.atTop]
            (fun m : ℕ ↦ (m : ℝ) ^ 2) := by
          filter_upwards with m; rw [one_div, inv_inv]
        have hev2 : (fun m : ℕ ↦ (p m)⁻¹ ^ 2) =ᶠ[Filter.atTop]
            (fun m : ℕ ↦ 1 / p m ^ 2) := by
          filter_upwards with m; rw [one_div, inv_pow]
        exact ⟨h1.2.congr' hev2 hev1, h1.1.congr' hev1 hev2⟩
      have hq_o : (fun m : ℕ ↦ q m / p m ^ 2) =O[Filter.atTop] (fun m : ℕ ↦ 1 / p m ^ 2) := by
        refine IsBigO.of_bound 1 ?_
        filter_upwards [hq_mem] with m hqm
        rw [Real.norm_of_nonneg (div_nonneg hqm.1.le (sq_nonneg _)),
          Real.norm_of_nonneg (div_nonneg zero_le_one (sq_nonneg _)), one_mul]
        exact div_le_div_of_nonneg_right hqm.2.le (sq_nonneg _)
      exact hq_o.trans h_eq.isBigO
    have h_add : (fun m : ℕ ↦ adellSigmaSq (q m) m) =O[Filter.atTop] (fun m : ℕ ↦ (m : ℝ) ^ 2) := by
      have hev : (fun m : ℕ ↦ adellSigmaSq (q m) m) =ᶠ[Filter.atTop]
          (fun m : ℕ ↦ adellSigmaPrevSq (q m) m + q m / p m ^ 2) := by
        filter_upwards [Filter.eventually_ge_atTop 1] with m hm
        exact adellSigmaSq_eq_add hm
      exact (hsigmaPrevSq_theta.isBigO.add hq_div_p2).congr' hev.symm EventuallyEq.rfl
    have h_lo : (fun m : ℕ ↦ (m : ℝ) ^ 2) =O[Filter.atTop] (fun m : ℕ ↦ adellSigmaSq (q m) m) := by
      refine hsigmaPrevSq_theta.2.trans (IsBigO.of_bound 1 ?_)
      filter_upwards [Filter.eventually_ge_atTop 1, hq_mem] with m hm hqm
      rw [Real.norm_of_nonneg (adellSigmaPrevSq_nonneg hqm.1.le m),
        Real.norm_of_nonneg (adellSigmaSq_nonneg hqm.1.le m), one_mul, adellSigmaSq_eq_add hm]
      linarith [div_nonneg hqm.1.le (sq_nonneg (1 - q m))]
    exact ⟨h_add, h_lo⟩
  have hsigmaPrev_nonneg : ∀ᶠ m : ℕ in Filter.atTop, 0 ≤ adellSigmaPrevSq (q m) m := by
    filter_upwards [hq_mem] with m hqm
    exact adellSigmaPrevSq_nonneg hqm.1.le m
  have hsigma_nonneg : ∀ᶠ m : ℕ in Filter.atTop, 0 ≤ adellSigmaSq (q m) m := by
    filter_upwards [hq_mem] with m hqm
    exact adellSigmaSq_nonneg hqm.1.le m
  have h_sq_nonneg : ∀ᶠ m : ℕ in Filter.atTop, 0 ≤ (m : ℝ) ^ 2 :=
    Filter.Eventually.of_forall fun _ ↦ sq_nonneg _
  have h_sqrt_m2 :
      (fun m : ℕ ↦ Real.sqrt ((m : ℝ) ^ 2)) =ᶠ[Filter.atTop] (fun m : ℕ ↦ (m : ℝ)) := by
    filter_upwards with m; exact Real.sqrt_sq (Nat.cast_nonneg m)
  have hsigmaPrev_theta :
      (fun m : ℕ ↦ adellSigmaPrev (q m) m) =Θ[Filter.atTop] (fun m : ℕ ↦ (m : ℝ)) := by
    have h0 := isTheta_sqrt_of_nonneg hsigmaPrev_nonneg h_sq_nonneg hsigmaPrevSq_theta
    exact ⟨h0.1.congr' EventuallyEq.rfl h_sqrt_m2, h0.2.congr' h_sqrt_m2 EventuallyEq.rfl⟩
  have hsigma_theta :
      (fun m : ℕ ↦ adellSigma (q m) m) =Θ[Filter.atTop] (fun m : ℕ ↦ (m : ℝ)) := by
    have h0 := isTheta_sqrt_of_nonneg hsigma_nonneg h_sq_nonneg hsigmaSq_theta
    exact ⟨h0.1.congr' EventuallyEq.rfl h_sqrt_m2, h0.2.congr' h_sqrt_m2 EventuallyEq.rfl⟩
  have hinv_sigma :
      (fun m : ℕ ↦ 1 / adellSigma (q m) m) =Θ[Filter.atTop] (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ)) := by
    simpa only [one_div] using hsigma_theta.inv
  have hinv_sigmaPrev :
      (fun m : ℕ ↦ 1 / adellSigmaPrev (q m) m) =Θ[Filter.atTop]
        (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ)) := by
    simpa only [one_div] using hsigmaPrev_theta.inv
  have hrem1 :
      (fun m : ℕ ↦ 1 / (p m * adellSigmaSq (q m) m)) =Θ[Filter.atTop]
        (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ)) := by
    have hprod := hp_theta.mul hsigmaSq_theta
    have hev : (fun m : ℕ ↦ ((1 : ℝ) / (m : ℝ)) * (m : ℝ) ^ 2) =ᶠ[Filter.atTop]
        (fun m : ℕ ↦ (m : ℝ)) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      field_simp [hm_ne]
    have hden : (fun m : ℕ ↦ p m * adellSigmaSq (q m) m) =Θ[Filter.atTop] (fun m : ℕ ↦ (m : ℝ)) :=
      ⟨hprod.1.congr' EventuallyEq.rfl hev, hprod.2.congr' hev EventuallyEq.rfl⟩
    simpa only [one_div] using hden.inv
  have hrem2 :
      (fun m : ℕ ↦ 1 / (p m * adellSigmaPrev (q m) m * adellSigma (q m) m)) =Θ[Filter.atTop]
        (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ)) := by
    have hprod := (hp_theta.mul hsigmaPrev_theta).mul hsigma_theta
    have hev : (fun m : ℕ ↦ ((1 : ℝ) / (m : ℝ)) * (m : ℝ) * (m : ℝ)) =ᶠ[Filter.atTop]
        (fun m : ℕ ↦ (m : ℝ)) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      field_simp [hm_ne]
    have hden :
        (fun m : ℕ ↦ p m * adellSigmaPrev (q m) m * adellSigma (q m) m) =Θ[Filter.atTop]
          (fun m : ℕ ↦ (m : ℝ)) :=
      ⟨hprod.1.congr' EventuallyEq.rfl hev, hprod.2.congr' hev EventuallyEq.rfl⟩
    simpa only [one_div] using hden.inv
  exact ⟨hp_theta, hsigmaPrevSq_theta, hsigmaSq_theta, hinv_sigma, hinv_sigmaPrev, hrem1, hrem2⟩

/-- Sequence counterexample in the central-boundary regime under literal `=Θ` scaling: taking
$r_m = 1$ and $n_m = m + \lceil 2 m \log m \rceil$ satisfies $r_m \sim 1$ and
$n_m - m \sim m \log(m r_m)$, yet $m p_m = m (1 - q(n_m, m)) \to 0$, disproving
$p_m \sim 1 / m$. -/
theorem case4_literal_theta_counterexample :
    let r : ℕ → ℝ := fun _ ↦ 1
    let n : ℕ → ℕ := fun m ↦ m + Nat.ceil (2 * (m : ℝ) * Real.log (m : ℝ))
    let q : ℕ → ℝ := fun m ↦ adellQParam (n m) m
    let p : ℕ → ℝ := fun m ↦ 1 - q m
    (∀ᶠ m : ℕ in Filter.atTop, 0 < r m) ∧
      (r =Θ[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ))) ∧
      ((fun m : ℕ ↦ (n m : ℝ) - (m : ℝ)) =Θ[Filter.atTop]
        (fun m : ℕ ↦ (m : ℝ) * Real.log ((m : ℝ) * r m))) ∧
      Filter.Tendsto (fun m : ℕ ↦ (m : ℝ) * p m) Filter.atTop (𝓝 0) ∧
      ¬ (p =Θ[Filter.atTop] (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ))) := by
  intro r n q p
  have hr_pos : ∀ᶠ m : ℕ in Filter.atTop, 0 < r m := Filter.Eventually.of_forall fun _ ↦ zero_lt_one
  have hr_theta : r =Θ[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) := isTheta_refl _ _
  have hn_theta :
      (fun m : ℕ ↦ (n m : ℝ) - (m : ℝ)) =Θ[Filter.atTop]
        (fun m : ℕ ↦ (m : ℝ) * Real.log ((m : ℝ) * r m)) := by
    refine ⟨IsBigO.of_bound 3 ?_, IsBigO.of_bound 1 ?_⟩
    · filter_upwards [Filter.eventually_ge_atTop 4] with m hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (by omega)
      have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hlog_ge : 1 ≤ Real.log (m : ℝ) := by
        rw [Real.le_log_iff_exp_le hm_pos]
        linarith [Real.exp_one_lt_d9]
      have hdiff_eq : (n m : ℝ) - (m : ℝ) = (Nat.ceil (2 * (m : ℝ) * Real.log (m : ℝ)) : ℝ) := by
        dsimp only [n]; push_cast; ring
      have hceil_lt : (Nat.ceil (2 * (m : ℝ) * Real.log (m : ℝ)) : ℝ) <
          2 * (m : ℝ) * Real.log (m : ℝ) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hmr_eq : (m : ℝ) * r m = (m : ℝ) := by dsimp only [r]; ring
      rw [hdiff_eq, hmr_eq, Real.norm_of_nonneg (Nat.cast_nonneg _),
        Real.norm_of_nonneg (mul_nonneg hm_pos.le (by linarith))]
      nlinarith
    · filter_upwards [Filter.eventually_ge_atTop 2] with m hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (by omega)
      have hlog_nonneg : 0 ≤ Real.log (m : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
      have hdiff_eq : (n m : ℝ) - (m : ℝ) = (Nat.ceil (2 * (m : ℝ) * Real.log (m : ℝ)) : ℝ) := by
        dsimp only [n]; push_cast; ring
      have hle_ceil : 2 * (m : ℝ) * Real.log (m : ℝ) ≤
          (Nat.ceil (2 * (m : ℝ) * Real.log (m : ℝ)) : ℝ) := Nat.le_ceil _
      have hmr_eq : (m : ℝ) * r m = (m : ℝ) := by dsimp only [r]; ring
      rw [hdiff_eq, hmr_eq, Real.norm_of_nonneg (mul_nonneg hm_pos.le hlog_nonneg),
        Real.norm_of_nonneg (Nat.cast_nonneg _), one_mul]
      nlinarith
  have hmn : ∀ᶠ m : ℕ in Filter.atTop, m < n m := by
    filter_upwards [Filter.eventually_ge_atTop 2] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (by omega)
    have hlog_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast hm)
    have hdiff_eq : (n m : ℝ) - (m : ℝ) = (Nat.ceil (2 * (m : ℝ) * Real.log (m : ℝ)) : ℝ) := by
      dsimp only [n]; push_cast; ring
    have hpos_diff : 0 < (n m : ℝ) - (m : ℝ) := by
      rw [hdiff_eq]; exact lt_of_lt_of_le (by positivity) (Nat.le_ceil _)
    exact_mod_cast sub_pos.1 hpos_diff
  have hmp_lim : Filter.Tendsto (fun m : ℕ ↦ (m : ℝ) * p m) Filter.atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let δ : ℝ := min ε (1 / 2)
    have hδ_pos : 0 < δ := lt_min hε (by norm_num)
    have hδ_le : δ ≤ 1 / 2 := min_le_right _ _
    have hlog_top : Filter.Tendsto (fun m : ℕ ↦ Real.log (m : ℝ)) Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hev : ∀ᶠ m : ℕ in Filter.atTop, (m : ℝ) * p m < δ := by
      filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (4 * δ) + 2), hmn,
        hlog_top.eventually_gt_atTop (3 * (1 / δ - 2 * Real.log δ + 2))] with m hm hm_lt hlog_big
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (by omega)
      have hm_ge : 4 * δ + 2 ≤ (m : ℝ) := by
        have h1 : (Nat.ceil (4 * δ) : ℝ) + 2 ≤ (m : ℝ) := by exact_mod_cast hm
        linarith [Nat.le_ceil (4 * δ)]
      let qLo : ℝ := 1 - δ / (m : ℝ)
      have hqLo_mem : qLo ∈ Set.Ioo (0 : ℝ) 1 := by
        have hdm_lt : δ / (m : ℝ) < 1 / 4 := by
          rw [div_lt_iff₀ hm_pos]; linarith
        exact ⟨by dsimp only [qLo]; linarith, by dsimp only [qLo]; linarith [div_pos hδ_pos hm_pos]⟩
      have hq_mem : q m ∈ Set.Ioo (0 : ℝ) 1 := adellQParam_mem_Ioo (by omega) hm_lt
      have h1qLo_inv : 1 / qLo ≤ 4 / 3 := by
        have hqLo_ge : 3 / 4 ≤ qLo := by
          have hdm : δ / (m : ℝ) ≤ 1 / 4 := by rw [div_le_iff₀ hm_pos]; linarith
          dsimp only [qLo]; linarith
        rw [div_le_iff₀ hqLo_mem.1]
        linarith
      have hphi_le : adellPhi qLo m < (n m : ℝ) / (m : ℝ) := by
        rw [adellPhi_def, show 1 - qLo = δ / (m : ℝ) by dsimp only [qLo]; ring]
        have hterm1 : 1 / ((m : ℝ) * (δ / (m : ℝ))) = 1 / δ := by
          field_simp [hm_pos.ne', hδ_pos.ne']
        have hneg_log : -Real.log (δ / (m : ℝ)) = Real.log (m : ℝ) - Real.log δ := by
          rw [Real.log_div hδ_pos.ne' hm_pos.ne']; ring
        have hneg_log_nonneg : 0 ≤ -Real.log (δ / (m : ℝ)) := by
          rw [hneg_log]
          have hlog_pos : 0 < Real.log (m : ℝ) := by
            have : (2 : ℝ) ≤ (m : ℝ) := by linarith
            linarith [Real.log_pos (by linarith : (1 : ℝ) < (m : ℝ))]
          have hlog_delta_le : Real.log δ ≤ 0 := Real.log_nonpos hδ_pos.le (by linarith)
          linarith
        have hterm2 : -(1 / qLo) * Real.log (δ / (m : ℝ)) ≤
            (4 / 3 : ℝ) * (Real.log (m : ℝ) - Real.log δ) := by
          have hmul := mul_le_mul_of_nonneg_right h1qLo_inv hneg_log_nonneg
          rw [← hneg_log]
          linarith
            [show -(1 / qLo) * Real.log (δ / (m : ℝ)) = (1 / qLo) * -Real.log (δ / (m : ℝ)) by ring]
        have hn_lb : 1 + 2 * Real.log (m : ℝ) ≤ (n m : ℝ) / (m : ℝ) := by
          have h1 : (n m : ℝ) / (m : ℝ) = 1 + ((n m : ℝ) - (m : ℝ)) / (m : ℝ) := by
            field_simp [hm_pos.ne']; ring
          have hdiff_eq :
              (n m : ℝ) - (m : ℝ) = (Nat.ceil (2 * (m : ℝ) * Real.log (m : ℝ)) : ℝ) := by
            dsimp only [n]; push_cast; ring
          have hle_ceil : 2 * (m : ℝ) * Real.log (m : ℝ) ≤
              (Nat.ceil (2 * (m : ℝ) * Real.log (m : ℝ)) : ℝ) := Nat.le_ceil _
          have h2 : 2 * Real.log (m : ℝ) ≤ ((n m : ℝ) - (m : ℝ)) / (m : ℝ) := by
            rw [hdiff_eq, le_div_iff₀ hm_pos]; linarith
          linarith
        have hlog_delta_nonpos : Real.log δ ≤ 0 := Real.log_nonpos hδ_pos.le (by linarith)
        linarith
      have h9 := (lemma9_mean_bounds_adellQParam (m := m) (n := n m) (by omega) hm_lt).2
      have hphi_lt_q : adellPhi qLo m < adellPhi (q m) m := by
        rw [← adellPhi_def] at h9
        exact lt_of_lt_of_le hphi_le h9
      have hqLo_lt : qLo < q m := by
        by_contra hle
        push Not at hle
        change q m ≤ qLo at hle
        rcases eq_or_lt_of_le hle with heq | hlt
        · rw [heq] at hphi_lt_q; exact lt_irrefl _ hphi_lt_q
        · exact absurd hphi_lt_q
            (not_lt_of_gt (strictMonoOn_adellPhi (by omega) hq_mem hqLo_mem hlt))
      have hp_lt_div : p m < δ / (m : ℝ) := by
        dsimp only [p, qLo] at hqLo_lt ⊢; linarith
      have := mul_lt_mul_of_pos_left hp_lt_div hm_pos
      rwa [mul_div_cancel₀ _ hm_pos.ne'] at this
    have hev2 : ∀ᶠ m : ℕ in Filter.atTop, 0 < (m : ℝ) * p m ∧ (m : ℝ) * p m < δ := by
      filter_upwards [Filter.eventually_ge_atTop 1, hmn, hev] with m hm hm_lt hlt
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
      have hp_pos : 0 < p m := sub_pos.2 (adellQParam_mem_Ioo hm hm_lt).2
      exact ⟨mul_pos hm_pos hp_pos, hlt⟩
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hev2
    refine ⟨N, fun m hm ↦ ?_⟩
    obtain ⟨hpos, hlt⟩ := hN m hm
    rw [Real.dist_eq, sub_zero, abs_of_pos hpos]
    exact hlt.trans_le (min_le_left _ _)
  refine ⟨hr_pos, hr_theta, hn_theta, hmp_lim, ?_⟩
  intro hθ
  obtain ⟨c, hc⟩ := hθ.2.bound
  have hc_pos : 0 < max c 1 := by positivity
  have hge : ∀ᶠ m : ℕ in Filter.atTop, (max c 1)⁻¹ ≤ (m : ℝ) * p m := by
    filter_upwards [Filter.eventually_ge_atTop 1, hmn, hc] with m hm hm_lt hcm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
    have hp_pos : 0 < p m := sub_pos.2 (adellQParam_mem_Ioo hm hm_lt).2
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hp_pos.le] at hcm
    have h1 : (1 : ℝ) / (m : ℝ) ≤ max c 1 * p m :=
      hcm.trans (mul_le_mul_of_nonneg_right (le_max_left c 1) hp_pos.le)
    have h2 := mul_le_mul_of_nonneg_left h1 hm_pos.le
    rw [mul_one_div_cancel hm_pos.ne'] at h2
    rw [inv_le_iff_one_le_mul₀ hc_pos]
    linarith
  have hle : (max c 1)⁻¹ ≤ 0 := ge_of_tendsto hmp_lim hge
  linarith [inv_pos.2 hc_pos]

end Case4

/-! ### Joint Intended-Domain Non-Vacuity Witnesses -/

section Witnesses

/-- Joint intended-domain non-vacuity witness for the small-$(n - m)$ non-central estimate
(`stirlingSecond_noncentral_small_estimate`) at $(m, n) = (48, 51)$: $n - m = 3 \ge 3$,
$n - m \le \nu_{48} / (2 \tau_{48})$, and $S(51, 48) > 0$. -/
theorem th3_witness_48_51 :
    3 ≤ 51 - 48 ∧ ((51 - 48 : ℕ) : ℝ) ≤ nu 48 / (2 * tau 48) ∧
      (0 : ℝ) < (Nat.stirlingSecond 51 48 : ℝ) ∧
      |((51 - 48).factorial : ℝ) / nu 48 ^ (51 - 48) * (Nat.stirlingSecond 51 48 : ℝ) - 1 -
          ((Nat.choose (51 - 48) 2 : ℕ) : ℝ) * (tauSq 48 / nu 48 ^ 2)| ≤
        2 * Real.exp (1 / 4) * (2 * ((51 - 48 : ℕ) : ℝ) * tau 48 / nu 48) ^ 3 := by
  have h3 : 3 ≤ 51 - 48 := by decide
  have hcond : ((51 - 48 : ℕ) : ℝ) ≤ nu 48 / (2 * tau 48) := by
    have hnu : nu 48 = 1176 := by rw [nu_def]; norm_num
    have htauSq : tauSq 48 = 38024 := by rw [tauSq_def]; norm_num
    have htau_pos : 0 < tau 48 := tau_pos (by omega)
    have htau_le : tau 48 ≤ 196 := by
      rw [tau_def, htauSq]
      exact Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    rw [show ((51 - 48 : ℕ) : ℝ) = 3 by norm_num, le_div_iff₀ (by positivity), hnu]
    linarith
  have hpos : (0 : ℝ) < (Nat.stirlingSecond 51 48 : ℝ) := by
    have h48 : Nat.stirlingSecond 48 48 = 1 := Nat.stirlingSecond_self 48
    have h49 : 1 ≤ Nat.stirlingSecond 49 48 := by
      rw [Nat.stirlingSecond_succ_left 48 48 (by decide), h48]; omega
    have h50 : 1 ≤ Nat.stirlingSecond 50 48 := by
      rw [Nat.stirlingSecond_succ_left 49 48 (by decide)]; omega
    have h51 : 1 ≤ Nat.stirlingSecond 51 48 := by
      rw [Nat.stirlingSecond_succ_left 50 48 (by decide)]; omega
    exact_mod_cast h51
  have hcond' : ((51 : ℝ) - (48 : ℝ)) ≤ nu 48 / (2 * tau 48) := by
    norm_num at hcond ⊢; exact hcond
  have h3_est := stirlingSecond_noncentral_small_estimate (m := 48) (n := 51) h3 hcond'
  refine ⟨h3, hcond, hpos, ?_⟩
  norm_num [Nat.factorial] at h3_est ⊢
  exact h3_est

/-- Joint intended-domain non-vacuity witness for the small-$m$ non-central estimate
(`stirlingSecond_noncentral_large_estimate`) and
`abs_factorial_mul_stirlingSecond_div_pow_sub_one_le` at $(m, n) = (3, 8)$. -/
theorem th4_witness_3_8 :
    2 ≤ 3 ∧ (3 : ℝ) * (harmonic 3 : ℝ) ≤ (8 : ℝ) ∧
      Nat.stirlingSecond 8 3 = 966 ∧
      ((3 : ℝ) ^ 8 / (Nat.factorial 3 : ℝ)) *
          (1 - ((3 : ℝ) ^ 2 * Harmonic.genHarmonic 3 2 - (3 : ℝ) * (harmonic 3 : ℝ)) /
            ((8 : ℝ) - (3 : ℝ) * (harmonic 3 : ℝ) + 1) ^ 2) ≤
        (Nat.stirlingSecond 8 3 : ℝ) ∧
      (Nat.stirlingSecond 8 3 : ℝ) ≤ (3 : ℝ) ^ 8 / (Nat.factorial 3 : ℝ) ∧
      |(Nat.factorial 3 : ℝ) / (3 : ℝ) ^ 8 * (Nat.stirlingSecond 8 3 : ℝ) - 1| ≤
        ((3 : ℝ) ^ 2 * Harmonic.genHarmonic 3 2 - (3 : ℝ) * (harmonic 3 : ℝ)) /
          ((8 : ℝ) - (3 : ℝ) * (harmonic 3 : ℝ) + 1) ^ 2 := by
  have hhm : (harmonic 3 : ℝ) = 11 / 6 := by
    rw [harmonic_succ, harmonic_succ, harmonic_succ, harmonic_zero]
    norm_num
  have hn : (3 : ℝ) * (harmonic 3 : ℝ) ≤ (8 : ℝ) := by rw [hhm]; norm_num
  have hst : Nat.stirlingSecond 8 3 = 966 := by decide
  have h4 := stirlingSecond_noncentral_large_estimate (m := 3) (n := 8) (by omega) hn
  have hbd := abs_factorial_mul_stirlingSecond_div_pow_sub_one_le (m := 3) (n := 8) (by omega) hn
  exact ⟨by omega, hn, hst, h4.1, h4.2, hbd⟩

/-- Joint intended-domain non-vacuity witness for the small-$m$ non-central estimate
(`stirlingSecond_noncentral_large_estimate`) at $(m, n) = (2, 5)$. -/
theorem th4_witness_2_5 :
    2 ≤ 2 ∧ (2 : ℝ) * (harmonic 2 : ℝ) ≤ (5 : ℝ) ∧
      Nat.stirlingSecond 5 2 = 15 ∧
      ((2 : ℝ) ^ 5 / (Nat.factorial 2 : ℝ)) *
          (1 - ((2 : ℝ) ^ 2 * Harmonic.genHarmonic 2 2 - (2 : ℝ) * (harmonic 2 : ℝ)) /
            ((5 : ℝ) - (2 : ℝ) * (harmonic 2 : ℝ) + 1) ^ 2) ≤
        (Nat.stirlingSecond 5 2 : ℝ) ∧
      (Nat.stirlingSecond 5 2 : ℝ) ≤ (2 : ℝ) ^ 5 / (Nat.factorial 2 : ℝ) := by
  have hhm : (harmonic 2 : ℝ) = 3 / 2 := by
    rw [harmonic_succ, harmonic_succ, harmonic_zero]
    norm_num
  have hn : (2 : ℝ) * (harmonic 2 : ℝ) ≤ (5 : ℝ) := by rw [hhm]; norm_num
  have hst : Nat.stirlingSecond 5 2 = 15 := by decide
  have h4 := stirlingSecond_noncentral_large_estimate (m := 2) (n := 5) (by omega) hn
  exact ⟨le_rfl, hn, hst, h4.1, h4.2⟩

/-- Joint intended-domain non-vacuity witness for the central-region estimate
(`stirlingSecond_central_estimate_of_lt`) and mean/partial-variance integral enclosures
(`lemma9_mean_bounds_adellQParam`, `lemma9_sigmaPrevSq_bounds_adellQParam`) at
$(m, n) = (5, 10)$. -/
theorem th5_lemma9_witness_5_10 :
    let q := adellQParam 10 5
    let p := 1 - q
    q ∈ Set.Ioo (0 : ℝ) 1 ∧
      adellMean q 5 = ((10 : ℝ) - (5 : ℝ)) ∧
      0 < adellSigma q 5 ∧
      0 < adellSigmaPrev q 5 ∧
      |((q ^ (10 - 5) * ∏ j : Fin 5, ((5 : ℝ) - q * ((j : ℕ) + 1 : ℝ))) / (5 : ℝ) ^ 10) *
            (Nat.stirlingSecond 10 5 : ℝ) -
          1 / (adellSigma q 5 * Real.sqrt (2 * Real.pi))| ≤
        (2 + 9 * Real.sqrt (2 * Real.pi)) / (2 * Real.pi * p * adellSigmaSq q 5) +
          6 * Real.sqrt 2 / (Real.pi * p * adellSigmaPrev q 5 * adellSigma q 5) ∧
      (1 / ((5 : ℝ) * p) - (1 / q) * Real.log (1 - q * ((5 : ℝ) - 1) / (5 : ℝ)) ≤
          (10 : ℝ) / (5 : ℝ) ∧
        (10 : ℝ) / (5 : ℝ) ≤ 1 / ((5 : ℝ) * p) - (1 / q) * Real.log (1 - q)) ∧
      ((5 : ℝ) * ((5 : ℝ) - 1) / ((5 : ℝ) * p + q) +
          ((5 : ℝ) / q) * Real.log ((((5 : ℝ) - 1) * p + 1) / (5 : ℝ)) ≤
          adellSigmaPrevSq q 5 ∧
        adellSigmaPrevSq q 5 ≤
          (5 : ℝ) / p + ((5 : ℝ) / q) * Real.log ((5 : ℝ) * p / ((5 : ℝ) - q))) := by
  intro q p
  have hq := adellQParam_mem_Ioo (m := 5) (n := 10) (by omega) (by omega)
  have hmean := adellMean_adellQParam (m := 5) (n := 10) (by omega) (by omega)
  have hσ := adellSigma_pos (m := 5) (by omega) hq
  have hσPrev := adellSigmaPrev_pos (m := 5) (by omega) hq
  have h5 := stirlingSecond_central_estimate_of_lt (m := 5) (n := 10) (by omega) (by omega)
  have h9a := lemma9_mean_bounds_adellQParam (m := 5) (n := 10) (by omega) (by omega)
  have h9b := lemma9_sigmaPrevSq_bounds_adellQParam (m := 5) (n := 10) (by omega) (by omega)
  exact ⟨hq, hmean, hσ, hσPrev, h5, h9a, h9b⟩

end Witnesses

end

end Papers.arxiv_2407_08246
