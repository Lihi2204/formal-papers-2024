module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Pittel, "On Constrained Matchings,
   Stable Under Random Preferences", arXiv:2406.10319, https://arxiv.org/abs/2406.10319, DOI:
   https://doi.org/10.1002/rsa.70036. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_10319.Model
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Order.Basic

import Papers.arxiv_2406_10319.ExpectedCountBounds
import Papers.arxiv_2406_10319.IntegralFormulas
import Papers.arxiv_2406_10319.MatchingBounds
import Papers.arxiv_2406_10319.UniformSpacings
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Subcritical Upper Bound on Partial Stable Matching Size (Theorem 3.5)

Formalizes the stretched-exponential upper size-threshold theorem for the stable partial matching
size `L_n = partialStableSize` below `log^2 n / n` (`\label{thm3.5}`, `arXiv:2406.10319`,
Section 1.3, lines 655–697):

1. `partialStableSize_upperTail_exp`: for `0 ≤ c < 1`, `p(n) ≤ c log^2 n / n`, and
   `Δ_n = n^{1 - √c} log^{-2} n`, there exists `a > 0` such that eventually
   `P(L_n ≥ n - Δ_n) ≤ exp(-a n^{1 - √c})`.
2. `partialStableSize_upperTail_superPoly`, `partialStableSize_upperTail_tendsto_zero`:
   super-polynomial decay `n^K * P(L_n ≥ n - Δ_n) → 0` for every `K : ℝ` and
   `P(L_n ≥ n - Δ_n) → 0`.
3. `HasConstrainedModelLaw` distribution transfers to arbitrary probability spaces.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2406_10319

open Filter MeasureTheory ProbabilityTheory Set Topology TauCeti.Probability
open scoped BigOperators ENNReal

/-! ### 1. Elementary Helpers -/

private lemma tendsto_log_div_rpow {r : ℝ} (hr : 0 < r) :
    Tendsto (fun x : ℝ ↦ Real.log x / x ^ r) atTop (𝓝 0) := by
  have hbound : ∀ᶠ x : ℝ in atTop,
      0 ≤ Real.log x / x ^ r ∧ Real.log x / x ^ r ≤ (2 / r) * x ^ (-(r / 2)) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx_pos : 0 < x := by linarith
    have hr2 : 0 < r / 2 := half_pos hr
    have hpow_pos : 0 < x ^ (r / 2) := Real.rpow_pos_of_pos hx_pos _
    refine ⟨div_nonneg (Real.log_nonneg hx) (Real.rpow_pos_of_pos hx_pos r).le, ?_⟩
    have hlog_eq : Real.log x = (2 / r) * Real.log (x ^ (r / 2)) := by
      rw [Real.log_rpow hx_pos]; field_simp [hr.ne']
    have hlog_le : Real.log x ≤ (2 / r) * x ^ (r / 2) := by
      rw [hlog_eq]
      exact mul_le_mul_of_nonneg_left (by linarith [Real.log_le_sub_one_of_pos hpow_pos])
        (by positivity)
    have hpow_add : x ^ (r / 2) * x ^ (r / 2) = x ^ r := by
      rw [← Real.rpow_add hx_pos]; congr 1; ring
    have hdiv_eq : (2 / r) * x ^ (r / 2) / x ^ r = (2 / r) * x ^ (-(r / 2)) := by
      rw [← hpow_add, Real.rpow_neg hx_pos.le]
      field_simp [hpow_pos.ne']
    exact (div_le_div_of_nonneg_right hlog_le (Real.rpow_pos_of_pos hx_pos r).le).trans_eq hdiv_eq
  have htop : Tendsto (fun x : ℝ ↦ (2 / r) * x ^ (-(r / 2))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (half_pos hr)).const_mul (2 / r)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop
    (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)

private lemma expectedCompleteStableCount_zero_of_p_zero {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {p : unitInterval} (hp0 : (p : ℝ) = 0) :
    expectedCompleteStableCount ℓ p = 0 := by
  rw [expectedCompleteStableCount_eq, diagStabilityProb_def]
  have hzero : ∀ x y : Fin ℓ → ℝ, completeDiagKernel ℓ (p : ℝ) x y = 0 := fun x y ↦ by
    rw [completeDiagKernel_def, hp0, zero_pow (Nat.pos_iff_ne_zero.mp hℓ), zero_mul]
  simp_rw [hzero, integral_zero, mul_zero]

/-! ### 2. Theorem 3.5: Stretched-Exponential Upper Bound on `partialStableSize` -/

/-- **Theorem 3.5** (`\label{thm3.5}`, stretched-exponential rate): for `0 ≤ c < 1`,
`p(n) ≤ c log^2 n / n`, and `Δ_n = n^{1 - √c} log^{-2} n`, there exists `a > 0` such that
eventually `P(L_n ≥ n - Δ_n) ≤ exp(-a n^{1 - √c})`. -/
theorem partialStableSize_upperTail_exp {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in atTop, (p n : ℝ) ≤ c * (Real.log n) ^ 2 / (n : ℝ)) :
    ∃ a > 0, ∀ᶠ n : ℕ in atTop,
      (constrainedModelLaw n (p n)).real {z : ModelSpace n |
        (n : ℝ) - (n : ℝ) ^ (1 - Real.sqrt c) / (Real.log n) ^ 2 ≤
          (partialStableSize (Function.curry z.1) (Function.curry z.2.1)
            (Function.curry z.2.2) : ℝ)} ≤
        Real.exp (-a * (n : ℝ) ^ (1 - Real.sqrt c)) := by
  rcases eq_or_lt_of_le hc0 with rfl | hc_pos
  · refine ⟨1, one_pos, ?_⟩
    filter_upwards [eventually_ge_atTop 8, hp] with n hn8 hpn
    have hp0 : (p n : ℝ) = 0 := le_antisymm (by simpa using hpn) (p n).2.1
    have hn_pos : (0 : ℝ) < n := by positivity
    have hlog2_gt : 2 < Real.log n := by
      have hexp2 : Real.exp 2 < (n : ℝ) := by
        have h1 := Real.exp_one_lt_d9
        have h1_pos : 0 < Real.exp 1 := Real.exp_pos 1
        have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        have hn_r : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn8
        nlinarith
      rw [← Real.log_exp 2]
      exact Real.log_lt_log (Real.exp_pos 2) hexp2
    have hdelta_le : (n : ℝ) ^ (1 - Real.sqrt 0) / (Real.log n) ^ 2 ≤ (n : ℝ) / 4 := by
      rw [Real.sqrt_zero, sub_zero, Real.rpow_one]
      have hsq : (4 : ℝ) ≤ (Real.log n) ^ 2 := by nlinarith
      exact div_le_div_of_nonneg_left hn_pos.le (by norm_num) hsq
    let Δ : ℝ := (n : ℝ) ^ (1 - Real.sqrt 0) / (Real.log n) ^ 2
    let S : Finset ℕ := (Finset.range (n + 1)).filter fun ℓ ↦ (n : ℝ) - Δ ≤ (ℓ : ℝ)
    have hsub : {z : ModelSpace n |
        (n : ℝ) - Δ ≤ (partialStableSize (Function.curry z.1) (Function.curry z.2.1)
          (Function.curry z.2.2) : ℝ)} ⊆
        ⋃ ℓ ∈ S, {z : ModelSpace n |
          partialStableSize (Function.curry z.1) (Function.curry z.2.1)
            (Function.curry z.2.2) = ℓ} := by
      intro z hz
      exact Set.mem_biUnion (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (partialStableSize_le _ _ _)), hz⟩) rfl
    have hsum_zero : ∑ ℓ ∈ S, (constrainedModelLaw n (p n)).real {z : ModelSpace n |
        partialStableSize (Function.curry z.1) (Function.curry z.2.1)
          (Function.curry z.2.2) = ℓ} = 0 := by
      refine Finset.sum_eq_zero fun ℓ hℓS ↦ ?_
      have hℓ_mem := Finset.mem_filter.mp hℓS
      have hℓn : ℓ ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ_mem.1)
      have hℓ1 : 1 ≤ ℓ := by
        have h34 : (n : ℝ) / 2 ≤ (ℓ : ℝ) := by linarith [hℓ_mem.2, hdelta_le]
        have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
        exact_mod_cast (by linarith : (1 : ℝ) ≤ (ℓ : ℝ))
      have hb := prob_partialStableSize_eq_le_expectedComplete hℓn (p n)
      rw [expectedCompleteStableCount_zero_of_p_zero hℓ1 hp0, mul_zero] at hb
      exact le_antisymm hb measureReal_nonneg
    have hprob0 : (constrainedModelLaw n (p n)).real {z : ModelSpace n |
        (n : ℝ) - Δ ≤ (partialStableSize (Function.curry z.1) (Function.curry z.2.1)
          (Function.curry z.2.2) : ℝ)} ≤ 0 := by
      refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
      exact (measureReal_biUnion_finset_le S _).trans_eq hsum_zero
    exact hprob0.trans (Real.exp_pos _).le
  · let c₁ : ℝ := (c + 1) / 2
    have hc_lt_c1 : c < c₁ := by dsimp only [c₁]; linarith
    have hc1_lt1 : c₁ < 1 := by dsimp only [c₁]; linarith
    let τ₀ : ℝ := Real.sqrt c₁
    have hτ₀_pos : 0 < τ₀ := Real.sqrt_pos.mpr (by dsimp only [c₁]; linarith)
    have hτ₀_lt1 : τ₀ < 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by dsimp only [c₁]; linarith) hc1_lt1
    obtain ⟨c₂, hc₂_pos, C₂, hC₂_pos, L₀, hmax_tail⟩ :=
      maxSpacing_sublinear_log_tail hτ₀_pos hτ₀_lt1
    let a₁ : ℝ := min 1 c₂
    have ha₁_pos : 0 < a₁ := lt_min one_pos hc₂_pos
    let a₂ : ℝ := a₁ * Real.exp (-2) / 2
    have ha₂_pos : 0 < a₂ := by positivity
    let a : ℝ := a₂ / 2
    refine ⟨a, half_pos ha₂_pos, ?_⟩
    have hsqrt_c_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc_pos
    have hsqrt_c_lt1 : Real.sqrt c < 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt hc0 hc1
    have h1mc_pos : 0 < 1 - Real.sqrt c := sub_pos.mpr hsqrt_c_lt1
    have h1mc_le1 : 1 - Real.sqrt c ≤ 1 := sub_le_self _ (Real.sqrt_nonneg _)
    have h1mτ_pos : 0 < 1 - τ₀ := sub_pos.mpr hτ₀_lt1
    have hlog_top : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    let C₃ : ℝ := Real.exp 2 * (1 + C₂)
    have hC₃_pos : 0 < C₃ := by positivity
    have hratio_c : Tendsto (fun n : ℕ ↦
        Real.sqrt c * (1 + 4 / (Real.log n) ^ 3)) atTop (𝓝 (Real.sqrt c)) := by
      have hcub : Tendsto (fun n : ℕ ↦ (Real.log n) ^ 3) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp hlog_top
      have hinv : Tendsto (fun n : ℕ ↦ 4 / (Real.log n) ^ 3) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hcub
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hinv |>.const_mul (Real.sqrt c)
    have hrpow_hlf : Tendsto (fun n : ℕ ↦ ((n : ℝ) / 2) ^ (1 - τ₀)) atTop atTop :=
      (tendsto_rpow_atTop h1mτ_pos).comp
        (Tendsto.atTop_mul_const (by norm_num : (0 : ℝ) < 1 / 2)
          tendsto_natCast_atTop_atTop |>.congr fun _ ↦ by ring)
    have hrpow_lin : Tendsto (fun n : ℕ ↦
        Real.sqrt c * ((n : ℝ) / 2) / Real.log n) atTop atTop := by
      have hdiv : Tendsto (fun n : ℕ ↦ Real.log n / (n : ℝ)) atTop (𝓝 0) :=
        ((tendsto_log_div_rpow one_pos).comp tendsto_natCast_atTop_atTop).congr fun n ↦ by
          simp [Real.rpow_one]
      have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log n) atTop atTop := by
        refine (Tendsto.inv_tendsto_nhdsGT_zero ?_).congr fun n ↦ inv_div (Real.log n) (n : ℝ)
        rw [tendsto_nhdsWithin_iff]
        refine ⟨hdiv, ?_⟩
        filter_upwards [eventually_ge_atTop 2] with n hn
        exact div_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < n))) (by positivity)
      exact (Tendsto.const_mul_atTop (by positivity : 0 < Real.sqrt c / 2) hinv).congr
        fun n ↦ by ring
    have hlog_pow_zero : Tendsto (fun n : ℕ ↦
        (Real.log C₃ + 4 * Real.log n) / (n : ℝ) ^ (1 - Real.sqrt c)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ Real.log C₃ / (n : ℝ) ^ (1 - Real.sqrt c)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_rpow_atTop h1mc_pos).comp tendsto_natCast_atTop_atTop)
      have h2 : Tendsto (fun n : ℕ ↦ 4 * (Real.log n / (n : ℝ) ^ (1 - Real.sqrt c)))
          atTop (𝓝 0) := by
        have ht : Tendsto (fun n : ℕ ↦ Real.log n / (n : ℝ) ^ (1 - Real.sqrt c)) atTop (𝓝 0) :=
          (tendsto_log_div_rpow h1mc_pos).comp tendsto_natCast_atTop_atTop
        simpa using ht.const_mul 4
      have h12 : Tendsto (fun n : ℕ ↦
          Real.log C₃ / (n : ℝ) ^ (1 - Real.sqrt c) +
            4 * (Real.log n / (n : ℝ) ^ (1 - Real.sqrt c))) atTop (𝓝 0) := by
        simpa using h1.add h2
      exact h12.congr fun n ↦ by ring
    filter_upwards [eventually_ge_atTop 8, eventually_ge_atTop (2 * L₀), hp,
      hlog_top.eventually_ge_atTop (2 / Real.sqrt c),
      hlog_top.eventually_ge_atTop (4 / c),
      hlog_top.eventually_ge_atTop (8 / a₂),
      hratio_c.eventually_le_const (Real.sqrt_lt_sqrt hc0 hc_lt_c1),
      hrpow_hlf.eventually_ge_atTop 4,
      hrpow_lin.eventually_ge_atTop 2,
      hlog_pow_zero.eventually_le_const (half_pos (half_pos ha₂_pos))] with
      n hn8 hnL₀ hpn hlog_sc hlog_c hlog_a₂ hrat_le hhlf_4 hlin_2 htail_bd
    have hn_pos : (0 : ℝ) < n := by positivity
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hlog_gt2 : 2 < Real.log n := by
      have hexp2 : Real.exp 2 < (n : ℝ) := by
        have h1 := Real.exp_one_lt_d9
        have h1_pos : 0 < Real.exp 1 := Real.exp_pos 1
        have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        have hn_r : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn8
        nlinarith only [h1, h1_pos, he2, hn_r]
      rw [← Real.log_exp 2]
      exact Real.log_lt_log (Real.exp_pos 2) hexp2
    let Δ : ℝ := (n : ℝ) ^ (1 - Real.sqrt c) / (Real.log n) ^ 2
    have hΔ_nn : 0 ≤ Δ := div_nonneg (Real.rpow_nonneg hn_pos.le _) (sq_nonneg _)
    have hΔ_le : Δ ≤ (n : ℝ) / 4 := by
      dsimp only [Δ]
      have hrpow_le : (n : ℝ) ^ (1 - Real.sqrt c) ≤ (n : ℝ) := by
        simpa using Real.rpow_le_rpow_of_exponent_le hn1 h1mc_le1
      have hsq : (4 : ℝ) ≤ (Real.log n) ^ 2 := by nlinarith only [hlog_gt2]
      calc (n : ℝ) ^ (1 - Real.sqrt c) / (Real.log n) ^ 2
          ≤ (n : ℝ) / (Real.log n) ^ 2 := div_le_div_of_nonneg_right hrpow_le (sq_nonneg _)
        _ ≤ (n : ℝ) / 4 := div_le_div_of_nonneg_left hn_pos.le (by norm_num) hsq
    let q_val : ℝ := c * (Real.log n) ^ 2 / (n : ℝ)
    have hq_pos : 0 < q_val := by positivity
    have hq_le1 : q_val ≤ 1 := by
      dsimp only [q_val]
      rw [mul_div_assoc]
      exact (mul_le_of_le_one_left (div_nonneg (sq_nonneg _) hn_pos.le) hc1.le).trans
        (log_sq_div_le_one (by omega))
    let q : unitInterval := ⟨q_val, hq_pos.le, hq_le1⟩
    let S : Finset ℕ := (Finset.range (n + 1)).filter fun ℓ ↦ (n : ℝ) - Δ ≤ (ℓ : ℝ)
    have hsub : {z : ModelSpace n |
        (n : ℝ) - Δ ≤ (partialStableSize (Function.curry z.1) (Function.curry z.2.1)
          (Function.curry z.2.2) : ℝ)} ⊆
        ⋃ ℓ ∈ S, {z : ModelSpace n |
          partialStableSize (Function.curry z.1) (Function.curry z.2.1)
            (Function.curry z.2.2) = ℓ} := by
      intro z hz
      exact Set.mem_biUnion (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (partialStableSize_le _ _ _)), hz⟩) rfl
    have hterm_le : ∀ ℓ ∈ S,
        (constrainedModelLaw n (p n)).real {z : ModelSpace n |
          partialStableSize (Function.curry z.1) (Function.curry z.2.1)
            (Function.curry z.2.2) = ℓ} ≤
          C₃ * (n : ℝ) ^ 2 *
            Real.exp (2 * (n : ℝ) ^ (1 - Real.sqrt c) / Real.log n -
              a₂ * (n : ℝ) ^ (1 - Real.sqrt c)) := by
      intro ℓ hℓS
      have hℓ_mem := Finset.mem_filter.mp hℓS
      have hℓn : ℓ ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ_mem.1)
      have hℓ_r : (ℓ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hℓn
      have hℓ_half : (n : ℝ) / 2 ≤ (ℓ : ℝ) := by linarith [hℓ_mem.2, hΔ_le]
      have hℓ4 : 4 ≤ ℓ := by
        have : (4 : ℝ) ≤ (ℓ : ℝ) := by
          have : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn8
          linarith only [hℓ_half, this]
        exact_mod_cast this
      have hℓL₀ : L₀ ≤ ℓ := by
        have : (L₀ : ℝ) ≤ (ℓ : ℝ) := by
          have : (2 * L₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnL₀
          linarith only [hℓ_half, this]
        exact_mod_cast this
      have hℓ_pos : (0 : ℝ) < ℓ := by positivity
      have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (by omega : 1 ≤ ℓ)
      have hlog_ℓ_ge_half : Real.log n / 2 ≤ Real.log ℓ := by
        have hsq_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) / 2 := by
          nlinarith only [Real.sq_sqrt hn_pos.le, Real.sqrt_nonneg (n : ℝ),
            show (8 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn8]
        have hlog_sqrt : Real.log n / 2 = Real.log (Real.sqrt (n : ℝ)) := by
          nth_rw 1 [← Real.sq_sqrt hn_pos.le, Real.log_pow]; ring
        rw [hlog_sqrt]
        exact Real.log_le_log (Real.sqrt_pos.mpr hn_pos) (hsq_le.trans hℓ_half)
      have hlog_ℓ_ge1 : 1 ≤ Real.log ℓ := by linarith only [hlog_gt2, hlog_ℓ_ge_half]
      have hlog_ℓ_pos : 0 < Real.log ℓ := by positivity
      have hlog_ℓ_le_n : Real.log ℓ ≤ Real.log n := Real.log_le_log hℓ_pos hℓ_r
      have hlog_diff_le : Real.log n - Real.log ℓ ≤ 2 / (Real.log n) ^ 2 := by
        let u : ℝ := ((n : ℝ) - (ℓ : ℝ)) / (n : ℝ)
        have hu_mem : u ∈ Set.Icc (0 : ℝ) (1 / 2) := by
          refine ⟨div_nonneg (by linarith only [hℓ_r]) hn_pos.le, ?_⟩
          rw [div_le_iff₀ hn_pos]
          linarith only [hℓ_half]
        have h1u : 1 - u = (ℓ : ℝ) / (n : ℝ) := by
          dsimp only [u]; field_simp [hn_pos.ne']; ring
        have hexp_le := exp_neg_two_mul_le_one_sub hu_mem
        rw [h1u] at hexp_le
        have hlog_sub := Real.log_le_log (Real.exp_pos _) hexp_le
        rw [Real.log_exp, Real.log_div hℓ_pos.ne' hn_pos.ne'] at hlog_sub
        have hu_le : u ≤ 1 / (Real.log n) ^ 2 := by
          dsimp only [u]
          have hnl : (n : ℝ) - (ℓ : ℝ) ≤ Δ := by linarith only [hℓ_mem.2]
          have hrpow_le : (n : ℝ) ^ (1 - Real.sqrt c) ≤ (n : ℝ) := by
            simpa using Real.rpow_le_rpow_of_exponent_le hn1 h1mc_le1
          calc ((n : ℝ) - (ℓ : ℝ)) / (n : ℝ) ≤ Δ / (n : ℝ) :=
                div_le_div_of_nonneg_right hnl hn_pos.le
            _ = (n : ℝ) ^ (1 - Real.sqrt c) / (n : ℝ) / (Real.log n) ^ 2 := by
                dsimp only [Δ]; ring
            _ ≤ 1 / (Real.log n) ^ 2 := by
                gcongr
                exact (div_le_one hn_pos).mpr hrpow_le
        have h2u : 2 * u ≤ 2 / (Real.log n) ^ 2 := by
          calc 2 * u ≤ 2 * (1 / (Real.log n) ^ 2) := mul_le_mul_of_nonneg_left hu_le zero_le_two
            _ = 2 / (Real.log n) ^ 2 := by ring
        linarith only [hlog_sub, h2u]
      let c_eff : ℝ := q_val * (ℓ : ℝ) / (Real.log ℓ) ^ 2
      have hceff_pos : 0 < c_eff := by positivity
      have hceff_ge : c / 2 ≤ c_eff := by
        dsimp only [c_eff, q_val]
        have h1 : (1 / 2 : ℝ) ≤ (ℓ : ℝ) / (n : ℝ) :=
          (le_div_iff₀ hn_pos).mpr (by linarith only [hℓ_half])
        have h2 : (1 : ℝ) ≤ (Real.log n / Real.log ℓ) ^ 2 :=
          one_le_pow₀ ((one_le_div hlog_ℓ_pos).mpr hlog_ℓ_le_n)
        have heq : c * (Real.log n) ^ 2 / (n : ℝ) * (ℓ : ℝ) / (Real.log ℓ) ^ 2 =
            c * ((ℓ : ℝ) / (n : ℝ)) * (Real.log n / Real.log ℓ) ^ 2 := by ring
        rw [heq]
        calc c / 2 = c * (1 / 2) * 1 := by ring
          _ ≤ c * ((ℓ : ℝ) / (n : ℝ)) * (Real.log n / Real.log ℓ) ^ 2 := by gcongr
      have hceff_ub : c_eff ≤ c * (Real.log n / Real.log ℓ) ^ 2 := by
        dsimp only [c_eff, q_val]
        have h1 : (ℓ : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr hℓ_r
        have heq : c * (Real.log n) ^ 2 / (n : ℝ) * (ℓ : ℝ) / (Real.log ℓ) ^ 2 =
            c * ((ℓ : ℝ) / (n : ℝ)) * (Real.log n / Real.log ℓ) ^ 2 := by ring
        rw [heq]
        exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hc0 h1) (sq_nonneg _)
      let σ : ℝ := Real.sqrt (max c c_eff)
      have hσ_ge_sc : Real.sqrt c ≤ σ := Real.sqrt_le_sqrt (le_max_left _ _)
      have hσ_pos : 0 < σ := hsqrt_c_pos.trans_le hσ_ge_sc
      have hσ_sq : max c c_eff = σ ^ 2 := (Real.sq_sqrt (le_max_of_le_left hc0)).symm
      have hceff_le_σ2 : c_eff ≤ σ ^ 2 := hσ_sq ▸ le_max_right _ _
      have hlog_rat_ge1 : 1 ≤ Real.log n / Real.log ℓ := (one_le_div hlog_ℓ_pos).mpr hlog_ℓ_le_n
      have hσ_ub_rat : σ ≤ Real.sqrt c * (Real.log n / Real.log ℓ) := by
        have hmax_le : max c c_eff ≤ c * (Real.log n / Real.log ℓ) ^ 2 := by
          refine max_le ?_ hceff_ub
          exact le_mul_of_one_le_right hc0 (one_le_pow₀ hlog_rat_ge1)
        calc σ ≤ Real.sqrt (c * (Real.log n / Real.log ℓ) ^ 2) := Real.sqrt_le_sqrt hmax_le
          _ = Real.sqrt c * Real.sqrt ((Real.log n / Real.log ℓ) ^ 2) :=
              Real.sqrt_mul hc0 _
          _ = Real.sqrt c * (Real.log n / Real.log ℓ) := by
              rw [Real.sqrt_sq (zero_le_one.trans hlog_rat_ge1)]
      have hσ_le_τ₀ : σ ≤ τ₀ := by
        have hrat_le' : Real.log n / Real.log ℓ ≤ 1 + 4 / (Real.log n) ^ 3 := by
          have hsub_le : (Real.log n - Real.log ℓ) / Real.log ℓ ≤ 4 / (Real.log n) ^ 3 := by
            calc (Real.log n - Real.log ℓ) / Real.log ℓ
                ≤ (2 / (Real.log n) ^ 2) / (Real.log n / 2) :=
                  div_le_div₀ (by positivity) hlog_diff_le (by positivity) hlog_ℓ_ge_half
              _ = 4 / (Real.log n) ^ 3 := by field_simp [hlog_gt2.ne']; ring
          have heq : Real.log n / Real.log ℓ = 1 + (Real.log n - Real.log ℓ) / Real.log ℓ := by
            field_simp [hlog_ℓ_pos.ne']; ring
          linarith only [heq, hsub_le]
        exact (hσ_ub_rat.trans (mul_le_mul_of_nonneg_left hrat_le' (Real.sqrt_nonneg _))).trans
          hrat_le
      have hσ_diff_log : (σ - Real.sqrt c) * Real.log ℓ ≤ 2 := by
        have heq : Real.sqrt c * (Real.log n / Real.log ℓ) - Real.sqrt c =
            Real.sqrt c * ((Real.log n - Real.log ℓ) / Real.log ℓ) := by
          field_simp [hlog_ℓ_pos.ne']
        have h1 : σ - Real.sqrt c ≤ Real.sqrt c * ((Real.log n - Real.log ℓ) / Real.log ℓ) := by
          linarith only [hσ_ub_rat, heq]
        have h2 : Real.sqrt c * ((Real.log n - Real.log ℓ) / Real.log ℓ) * Real.log ℓ ≤
            Real.sqrt c * (2 / (Real.log n) ^ 2) := by
          have heq2 : ((Real.log n - Real.log ℓ) / Real.log ℓ) * Real.log ℓ =
              Real.log n - Real.log ℓ := div_mul_cancel₀ _ hlog_ℓ_pos.ne'
          calc Real.sqrt c * ((Real.log n - Real.log ℓ) / Real.log ℓ) * Real.log ℓ
              = Real.sqrt c * (((Real.log n - Real.log ℓ) / Real.log ℓ) * Real.log ℓ) := by ring
            _ = Real.sqrt c * (Real.log n - Real.log ℓ) := by rw [heq2]
            _ ≤ Real.sqrt c * (2 / (Real.log n) ^ 2) :=
                mul_le_mul_of_nonneg_left hlog_diff_le (Real.sqrt_nonneg _)
        have h3 : Real.sqrt c * (2 / (Real.log n) ^ 2) ≤ 2 := by
          have hln1 : (1 : ℝ) ≤ (Real.log n) ^ 2 := by nlinarith only [hlog_gt2]
          have hdiv2 : 2 / (Real.log n) ^ 2 ≤ 2 := div_le_self (by norm_num) hln1
          exact (mul_le_mul hsqrt_c_lt1.le hdiv2 (by positivity) zero_le_one).trans_eq (one_mul 2)
        exact (mul_le_mul_of_nonneg_right h1 hlog_ℓ_pos.le).trans (h2.trans h3)
      have hℓ_rpow_lb : Real.exp (-2) / 2 * (n : ℝ) ^ (1 - Real.sqrt c) ≤ (ℓ : ℝ) ^ (1 - σ) := by
        have h1 : Real.exp (-2) * (ℓ : ℝ) ^ (1 - Real.sqrt c) ≤ (ℓ : ℝ) ^ (1 - σ) := by
          rw [Real.rpow_def_of_pos hℓ_pos, Real.rpow_def_of_pos hℓ_pos, ← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have hid : -2 + Real.log ℓ * (1 - Real.sqrt c) =
              Real.log ℓ * (1 - σ) + ((σ - Real.sqrt c) * Real.log ℓ - 2) := by ring
          linarith only [hid, hσ_diff_log]
        have h2 : (1 / 2 : ℝ) * (n : ℝ) ^ (1 - Real.sqrt c) ≤ (ℓ : ℝ) ^ (1 - Real.sqrt c) := by
          have hpow_half : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ (1 - Real.sqrt c) := by
            nth_rw 1 [← Real.rpow_one (1 / 2 : ℝ)]
            exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) h1mc_le1
          calc (1 / 2 : ℝ) * (n : ℝ) ^ (1 - Real.sqrt c)
              ≤ (1 / 2 : ℝ) ^ (1 - Real.sqrt c) * (n : ℝ) ^ (1 - Real.sqrt c) :=
                mul_le_mul_of_nonneg_right hpow_half (Real.rpow_nonneg hn_pos.le _)
            _ = ((n : ℝ) / 2) ^ (1 - Real.sqrt c) := by
                rw [← Real.mul_rpow (by norm_num) hn_pos.le]; ring_nf
            _ ≤ (ℓ : ℝ) ^ (1 - Real.sqrt c) :=
                Real.rpow_le_rpow (by positivity) hℓ_half h1mc_pos.le
        calc Real.exp (-2) / 2 * (n : ℝ) ^ (1 - Real.sqrt c)
            = Real.exp (-2) * ((1 / 2 : ℝ) * (n : ℝ) ^ (1 - Real.sqrt c)) := by ring
          _ ≤ Real.exp (-2) * (ℓ : ℝ) ^ (1 - Real.sqrt c) :=
              mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
          _ ≤ (ℓ : ℝ) ^ (1 - σ) := h1
      let s₀ : ℝ := σ * Real.log ℓ / q_val
      have hqs₀ : (q : ℝ) * s₀ = σ * Real.log ℓ := by
        change q_val * (σ * Real.log ℓ / q_val) = σ * Real.log ℓ
        exact mul_div_cancel₀ _ hq_pos.ne'
      have hqs₀_ge1 : 1 ≤ (q : ℝ) * s₀ := by
        rw [hqs₀]
        have hsc2 : 2 ≤ Real.sqrt c * Real.log n := (div_le_iff₀' hsqrt_c_pos).mp hlog_sc
        calc (1 : ℝ) ≤ Real.sqrt c * (Real.log n / 2) := by linarith only [hsc2]
          _ ≤ Real.sqrt c * Real.log ℓ := by gcongr
          _ ≤ σ * Real.log ℓ := by gcongr
      have hs₀_ge2 : 2 ≤ s₀ := by
        have hs₀_lb : Real.sqrt c * ((n : ℝ) / 2) / Real.log n ≤ s₀ := by
          dsimp only [s₀]
          rw [le_div_iff₀ hq_pos]
          calc Real.sqrt c * ((n : ℝ) / 2) / Real.log n * q_val
              = Real.sqrt c * ((n : ℝ) / 2) / Real.log n * (c * (Real.log n) ^ 2 / (n : ℝ)) :=
                rfl
            _ = c * (Real.sqrt c * (Real.log n / 2)) := by
                field_simp [hn_pos.ne', (by linarith only [hlog_gt2] : Real.log n ≠ 0)]
            _ ≤ 1 * (Real.sqrt c * Real.log ℓ) := by gcongr
            _ ≤ σ * Real.log ℓ := by rw [one_mul]; gcongr
        exact hlin_2.trans hs₀_lb
      have hs₀_le : s₀ ≤ (ℓ : ℝ) := by
        dsimp only [s₀]
        rw [div_le_iff₀ hq_pos]
        have hqℓ : q_val * (ℓ : ℝ) = c_eff * (Real.log ℓ) ^ 2 := by
          dsimp only [c_eff]; field_simp [hlog_ℓ_pos.ne']
        rw [mul_comm (ℓ : ℝ) q_val, hqℓ]
        have hσ_le1 : σ ≤ 1 := hσ_le_τ₀.trans hτ₀_lt1.le
        have h2c : 2 / c ≤ Real.log ℓ := by
          have hdiv2c : 2 / c = (4 / c) / 2 := by ring
          linarith only [hlog_c, hlog_ℓ_ge_half, hdiv2c]
        have hc_div : 1 ≤ (c / 2) * Real.log ℓ := by
          have := mul_le_mul_of_nonneg_left h2c (by positivity : 0 ≤ c / 2)
          have heq : c / 2 * (2 / c) = 1 := by field_simp [hc_pos.ne']
          linarith only [this, heq]
        calc σ * Real.log ℓ ≤ 1 * Real.log ℓ := mul_le_mul_of_nonneg_right hσ_le1 hlog_ℓ_pos.le
          _ ≤ ((c / 2) * Real.log ℓ) * Real.log ℓ := by
              rw [one_mul]; exact le_mul_of_one_le_left hlog_ℓ_pos.le hc_div
          _ = (c / 2) * (Real.log ℓ) ^ 2 := by ring
          _ ≤ c_eff * (Real.log ℓ) ^ 2 := mul_le_mul_of_nonneg_right hceff_ge (sq_nonneg _)
      have hhlf_4' : 4 ≤ (ℓ : ℝ) ^ (1 - τ₀) :=
        hhlf_4.trans (Real.rpow_le_rpow (by positivity) hℓ_half h1mτ_pos.le)
      have hexp_qs₀ : Real.exp ((q : ℝ) * s₀) = (ℓ : ℝ) ^ σ := by
        rw [hqs₀, Real.rpow_def_of_pos hℓ_pos, mul_comm]
      have hexp_le_half : Real.exp ((q : ℝ) * s₀) ≤ (ℓ : ℝ) / 2 := by
        rw [hexp_qs₀]
        have hle_τ : (ℓ : ℝ) ^ σ ≤ (ℓ : ℝ) ^ τ₀ :=
          Real.rpow_le_rpow_of_exponent_le hℓ1 hσ_le_τ₀
        have hmul4 : 4 * (ℓ : ℝ) ^ τ₀ ≤ (ℓ : ℝ) ^ (1 - τ₀) * (ℓ : ℝ) ^ τ₀ :=
          mul_le_mul_of_nonneg_right hhlf_4' (Real.rpow_nonneg hℓ_pos.le _)
        have hsum : (ℓ : ℝ) ^ (1 - τ₀) * (ℓ : ℝ) ^ τ₀ = (ℓ : ℝ) := by
          rw [← Real.rpow_add hℓ_pos]; simp
        linarith only [hle_τ, hmul4, hsum]
      have hsplit := expectedCompleteStableCount_le_split hℓ4 q hq_pos hs₀_ge2 hs₀_le hexp_le_half
      have hterm1 : Real.exp 2 * (ℓ : ℝ) *
            (((1 - Real.exp (-((q : ℝ) * s₀))) ^ ℓ / ((q : ℝ) * s₀)) /
              ((ℓ : ℝ) / (Real.exp ((q : ℝ) * s₀) - 1) - 1 / ((q : ℝ) * s₀))) ≤
          Real.exp 2 * (n : ℝ) * Real.exp (-a₁ * (ℓ : ℝ) ^ (1 - σ)) := by
        have hpow_n : (1 - Real.exp (-((q : ℝ) * s₀))) ^ ℓ ≤
            Real.exp (-((ℓ : ℝ) ^ (1 - σ))) := by
          have h1e_nn : 0 ≤ 1 - Real.exp (-((q : ℝ) * s₀)) :=
            sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith only [hqs₀_ge1]))
          calc (1 - Real.exp (-((q : ℝ) * s₀))) ^ ℓ
              ≤ (Real.exp (-Real.exp (-((q : ℝ) * s₀)))) ^ ℓ :=
                pow_le_pow_left₀ h1e_nn (Real.one_sub_le_exp_neg _) ℓ
            _ = Real.exp (-(ℓ : ℝ) * Real.exp (-((q : ℝ) * s₀))) := by
                rw [← Real.exp_nat_mul]; congr 1; ring
            _ = Real.exp (-((ℓ : ℝ) ^ (1 - σ))) := by
                congr 1
                rw [Real.exp_neg, hexp_qs₀, Real.rpow_sub hℓ_pos, Real.rpow_one, div_eq_mul_inv]
                ring
        have hden_ge1 : 1 ≤ (ℓ : ℝ) / (Real.exp ((q : ℝ) * s₀) - 1) - 1 / ((q : ℝ) * s₀) := by
          have hexp_sub_pos : 0 < Real.exp ((q : ℝ) * s₀) - 1 :=
            sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith only [hqs₀_ge1]))
          have hdiv1 : 2 ≤ (ℓ : ℝ) / (Real.exp ((q : ℝ) * s₀) - 1) := by
            rw [le_div_iff₀ hexp_sub_pos]
            linarith only [hexp_le_half]
          have hdiv2 : 1 / ((q : ℝ) * s₀) ≤ 1 :=
            (div_le_one (by linarith only [hqs₀_ge1])).mpr hqs₀_ge1
          linarith only [hdiv1, hdiv2]
        have hnum_le : (1 - Real.exp (-((q : ℝ) * s₀))) ^ ℓ / ((q : ℝ) * s₀) ≤
            Real.exp (-((ℓ : ℝ) ^ (1 - σ))) :=
          (div_le_self (pow_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
            (by linarith only [hqs₀_ge1]))) _) hqs₀_ge1).trans hpow_n
        have hdiv_le : ((1 - Real.exp (-((q : ℝ) * s₀))) ^ ℓ / ((q : ℝ) * s₀)) /
              ((ℓ : ℝ) / (Real.exp ((q : ℝ) * s₀) - 1) - 1 / ((q : ℝ) * s₀)) ≤
            Real.exp (-((ℓ : ℝ) ^ (1 - σ))) :=
          div_le_of_le_mul₀ (by linarith only [hden_ge1]) (Real.exp_pos _).le
            (hnum_le.trans (le_mul_of_one_le_right (Real.exp_pos _).le hden_ge1))
        have hexp_a1 : Real.exp (-((ℓ : ℝ) ^ (1 - σ))) ≤
            Real.exp (-a₁ * (ℓ : ℝ) ^ (1 - σ)) := by
          refine Real.exp_le_exp.mpr ?_
          have ha₁_le1 : a₁ ≤ 1 := min_le_left _ _
          have hpow_nn : 0 ≤ (ℓ : ℝ) ^ (1 - σ) := Real.rpow_nonneg hℓ_pos.le (1 - σ)
          have hmul := mul_le_mul_of_nonneg_right ha₁_le1 hpow_nn
          linarith only [hmul]
        calc Real.exp 2 * (ℓ : ℝ) *
              (((1 - Real.exp (-((q : ℝ) * s₀))) ^ ℓ / ((q : ℝ) * s₀)) /
                ((ℓ : ℝ) / (Real.exp ((q : ℝ) * s₀) - 1) - 1 / ((q : ℝ) * s₀)))
            ≤ Real.exp 2 * (n : ℝ) * Real.exp (-((ℓ : ℝ) ^ (1 - σ))) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hℓ_r (Real.exp_pos 2).le) hdiv_le
                (div_nonneg (div_nonneg (pow_nonneg (sub_nonneg.mpr
                  (Real.exp_le_one_iff.mpr (by linarith only [hqs₀_ge1]))) _)
                  (by linarith only [hqs₀_ge1])) (by linarith only [hden_ge1]))
                (by positivity)
          _ ≤ Real.exp 2 * (n : ℝ) * Real.exp (-a₁ * (ℓ : ℝ) ^ (1 - σ)) := by gcongr
      let τ : ℝ := c_eff / σ
      have hτ_le_σ : τ ≤ σ := (div_le_iff₀ hσ_pos).mpr (by
        have hsq : σ * σ = σ ^ 2 := (sq σ).symm
        linarith only [hceff_le_σ2, hsq])
      have hτ_mem : τ ∈ Set.Ioc 0 τ₀ :=
        ⟨div_pos hceff_pos hσ_pos, hτ_le_σ.trans hσ_le_τ₀⟩
      have hs₀_inv : s₀⁻¹ = τ * Real.log ℓ / (ℓ : ℝ) := by
        dsimp only [s₀, τ]
        rw [inv_div]
        have hq_eq : q_val = c_eff * (Real.log ℓ) ^ 2 / (ℓ : ℝ) := by
          dsimp only [c_eff]; field_simp [hlog_ℓ_pos.ne']
        rw [hq_eq]
        field_simp [hℓ_pos.ne', hlog_ℓ_pos.ne', hσ_pos.ne']
      have hmax_bd : (uniformSpacingsLaw ℓ).real {v | maxSpacing v ≤ s₀⁻¹} ≤
          C₂ * Real.exp (-a₁ * (ℓ : ℝ) ^ (1 - σ)) := by
        rw [hs₀_inv]
        refine (hmax_tail ℓ hℓL₀ τ hτ_mem).trans ?_
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC₂_pos.le
        have h1_le : (ℓ : ℝ) ^ (1 - σ) ≤ (ℓ : ℝ) ^ (1 - τ) :=
          Real.rpow_le_rpow_of_exponent_le hℓ1 (by linarith only [hτ_le_σ])
        have ha₁_le_c₂ : a₁ ≤ c₂ := min_le_right _ _
        have hmul1 : a₁ * (ℓ : ℝ) ^ (1 - σ) ≤ c₂ * (ℓ : ℝ) ^ (1 - τ) :=
          mul_le_mul ha₁_le_c₂ h1_le (Real.rpow_nonneg hℓ_pos.le _) hc₂_pos.le
        linarith only [hmul1]
      have hterm2 : Real.exp 2 * (ℓ : ℝ) * Real.log ((ℓ : ℝ) / s₀) *
            (uniformSpacingsLaw ℓ).real {v | maxSpacing v ≤ s₀⁻¹} ≤
          Real.exp 2 * C₂ * (n : ℝ) ^ 2 * Real.exp (-a₁ * (ℓ : ℝ) ^ (1 - σ)) := by
        have hlog_bd : Real.log ((ℓ : ℝ) / s₀) ≤ (n : ℝ) := by
          have hdiv : (ℓ : ℝ) / s₀ ≤ (n : ℝ) :=
            (div_le_self hℓ_pos.le (by linarith)).trans hℓ_r
          exact (Real.log_le_log (div_pos hℓ_pos (by linarith)) hdiv).trans
            (by linarith [Real.log_le_sub_one_of_pos hn_pos])
        calc Real.exp 2 * (ℓ : ℝ) * Real.log ((ℓ : ℝ) / s₀) *
              (uniformSpacingsLaw ℓ).real {v | maxSpacing v ≤ s₀⁻¹}
            ≤ Real.exp 2 * (n : ℝ) * (n : ℝ) * (C₂ * Real.exp (-a₁ * (ℓ : ℝ) ^ (1 - σ))) := by
              gcongr
              exact Real.log_nonneg ((one_le_div (by linarith)).mpr hs₀_le)
          _ = Real.exp 2 * C₂ * (n : ℝ) ^ 2 * Real.exp (-a₁ * (ℓ : ℝ) ^ (1 - σ)) := by ring
      have hexp_E : expectedCompleteStableCount ℓ q ≤
          C₃ * (n : ℝ) ^ 2 * Real.exp (-a₂ * (n : ℝ) ^ (1 - Real.sqrt c)) := by
        have ha_cmp : Real.exp (-a₁ * (ℓ : ℝ) ^ (1 - σ)) ≤
            Real.exp (-a₂ * (n : ℝ) ^ (1 - Real.sqrt c)) := by
          refine Real.exp_le_exp.mpr ?_
          have hm := mul_le_mul_of_nonneg_left hℓ_rpow_lb ha₁_pos.le
          have heq : a₁ * (Real.exp (-2) / 2 * (n : ℝ) ^ (1 - Real.sqrt c)) =
              a₂ * (n : ℝ) ^ (1 - Real.sqrt c) := by dsimp only [a₂]; ring
          linarith
        have hsum_bd : Real.exp 2 * (n : ℝ) * Real.exp (-a₁ * (ℓ : ℝ) ^ (1 - σ)) +
            Real.exp 2 * C₂ * (n : ℝ) ^ 2 * Real.exp (-a₁ * (ℓ : ℝ) ^ (1 - σ)) ≤
            C₃ * (n : ℝ) ^ 2 * Real.exp (-a₂ * (n : ℝ) ^ (1 - Real.sqrt c)) := by
          calc Real.exp 2 * (n : ℝ) * Real.exp (-a₁ * (ℓ : ℝ) ^ (1 - σ)) +
                Real.exp 2 * C₂ * (n : ℝ) ^ 2 * Real.exp (-a₁ * (ℓ : ℝ) ^ (1 - σ))
              ≤ Real.exp 2 * (n : ℝ) ^ 2 * Real.exp (-a₁ * (ℓ : ℝ) ^ (1 - σ)) +
                Real.exp 2 * C₂ * (n : ℝ) ^ 2 * Real.exp (-a₁ * (ℓ : ℝ) ^ (1 - σ)) := by
                gcongr
                exact le_self_pow₀ hn1 (by norm_num)
            _ = C₃ * (n : ℝ) ^ 2 * Real.exp (-a₁ * (ℓ : ℝ) ^ (1 - σ)) := by
                dsimp only [C₃]; ring
            _ ≤ C₃ * (n : ℝ) ^ 2 * Real.exp (-a₂ * (n : ℝ) ^ (1 - Real.sqrt c)) := by gcongr
        exact hsplit.trans ((add_le_add hterm1 hterm2).trans hsum_bd)
      have hE_mono : expectedCompleteStableCount ℓ (p n) ≤ expectedCompleteStableCount ℓ q := by
        refine expectedCompleteStableCount_mono ℓ ?_
        change (p n : ℝ) ≤ q_val
        exact hpn
      have h1p_le1 : (1 - (p n : ℝ)) ^ ((n - ℓ) ^ 2) ≤ 1 :=
        pow_le_one₀ (sub_nonneg.mpr (p n).2.2) (by linarith [(p n).2.1])
      have hch_le : (n.choose ℓ : ℝ) ^ 2 ≤
          Real.exp (2 * (n : ℝ) ^ (1 - Real.sqrt c) / Real.log n) := by
        rw [← Nat.choose_symm hℓn]
        have hch1 : (n.choose (n - ℓ) : ℝ) ≤ (n : ℝ) ^ (n - ℓ) := by
          exact_mod_cast Nat.choose_le_pow n (n - ℓ)
        have hnl : ((n - ℓ : ℕ) : ℝ) ≤ Δ := by
          rw [Nat.cast_sub hℓn]
          linarith [hℓ_mem.2]
        have hch2 : ((n : ℝ) ^ (n - ℓ)) ^ 2 ≤ (n : ℝ) ^ (2 * Δ) := by
          rw [← pow_mul, ← Real.rpow_natCast (n : ℝ) ((n - ℓ) * 2)]
          refine Real.rpow_le_rpow_of_exponent_le hn1 ?_
          push_cast; linarith
        have hexp_ch : (n : ℝ) ^ (2 * Δ) =
            Real.exp (2 * (n : ℝ) ^ (1 - Real.sqrt c) / Real.log n) := by
          rw [Real.rpow_def_of_pos hn_pos]
          congr 1; dsimp only [Δ]
          field_simp [hlog_gt2.ne']
        calc (n.choose (n - ℓ) : ℝ) ^ 2 ≤ ((n : ℝ) ^ (n - ℓ)) ^ 2 := by gcongr
          _ ≤ (n : ℝ) ^ (2 * Δ) := hch2
          _ = Real.exp (2 * (n : ℝ) ^ (1 - Real.sqrt c) / Real.log n) := hexp_ch
      calc (constrainedModelLaw n (p n)).real {z : ModelSpace n |
            partialStableSize (Function.curry z.1) (Function.curry z.2.1)
              (Function.curry z.2.2) = ℓ}
          ≤ (1 - (p n : ℝ)) ^ ((n - ℓ) ^ 2) * (n.choose ℓ : ℝ) ^ 2 *
              expectedCompleteStableCount ℓ (p n) :=
            prob_partialStableSize_eq_le_expectedComplete hℓn (p n)
        _ ≤ 1 * Real.exp (2 * (n : ℝ) ^ (1 - Real.sqrt c) / Real.log n) *
              (C₃ * (n : ℝ) ^ 2 * Real.exp (-a₂ * (n : ℝ) ^ (1 - Real.sqrt c))) := by
            gcongr
            · exact expectedCompleteStableCount_nonneg _ _
            · exact hE_mono.trans hexp_E
        _ = C₃ * (n : ℝ) ^ 2 * Real.exp (2 * (n : ℝ) ^ (1 - Real.sqrt c) / Real.log n -
              a₂ * (n : ℝ) ^ (1 - Real.sqrt c)) := by
            rw [one_mul, mul_left_comm, ← Real.exp_add, neg_mul, ← sub_eq_add_neg]
    have hsum_bd : (constrainedModelLaw n (p n)).real {z : ModelSpace n |
          (n : ℝ) - Δ ≤ (partialStableSize (Function.curry z.1) (Function.curry z.2.1)
            (Function.curry z.2.2) : ℝ)} ≤
        2 * C₃ * (n : ℝ) ^ 3 * Real.exp (2 * (n : ℝ) ^ (1 - Real.sqrt c) / Real.log n -
          a₂ * (n : ℝ) ^ (1 - Real.sqrt c)) := by
      have hSc : (S.card : ℝ) ≤ 2 * (n : ℝ) := by
        have h1 : (S.card : ℝ) ≤ (n : ℝ) + 1 := by
          exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range (n + 1))
        linarith
      calc (constrainedModelLaw n (p n)).real {z : ModelSpace n |
            (n : ℝ) - Δ ≤ (partialStableSize (Function.curry z.1) (Function.curry z.2.1)
              (Function.curry z.2.2) : ℝ)}
          ≤ ∑ ℓ ∈ S, (constrainedModelLaw n (p n)).real {z : ModelSpace n |
              partialStableSize (Function.curry z.1) (Function.curry z.2.1)
                (Function.curry z.2.2) = ℓ} :=
            (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le S _)
        _ ≤ ∑ _ℓ ∈ S, C₃ * (n : ℝ) ^ 2 *
              Real.exp (2 * (n : ℝ) ^ (1 - Real.sqrt c) / Real.log n -
                a₂ * (n : ℝ) ^ (1 - Real.sqrt c)) := Finset.sum_le_sum hterm_le
        _ = (S.card : ℝ) * (C₃ * (n : ℝ) ^ 2 *
              Real.exp (2 * (n : ℝ) ^ (1 - Real.sqrt c) / Real.log n -
                a₂ * (n : ℝ) ^ (1 - Real.sqrt c))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * (n : ℝ)) * (C₃ * (n : ℝ) ^ 2 *
              Real.exp (2 * (n : ℝ) ^ (1 - Real.sqrt c) / Real.log n -
                a₂ * (n : ℝ) ^ (1 - Real.sqrt c))) := by gcongr
        _ = 2 * C₃ * (n : ℝ) ^ 3 *
              Real.exp (2 * (n : ℝ) ^ (1 - Real.sqrt c) / Real.log n -
                a₂ * (n : ℝ) ^ (1 - Real.sqrt c)) := by ring
    have hrpow_pos : 0 < (n : ℝ) ^ (1 - Real.sqrt c) := Real.rpow_pos_of_pos hn_pos _
    have hpref_le : 2 * C₃ * (n : ℝ) ^ 3 ≤
        Real.exp ((a₂ / 4) * (n : ℝ) ^ (1 - Real.sqrt c)) := by
      have hlog_eq : 2 * C₃ * (n : ℝ) ^ 3 = Real.exp (Real.log (2 * C₃) + 3 * Real.log n) := by
        rw [Real.exp_add, Real.exp_log (by positivity),
          show (3 : ℝ) * Real.log n = Real.log n * ((3 : ℕ) : ℝ) by norm_num; ring,
          ← Real.rpow_def_of_pos hn_pos, Real.rpow_natCast]
      have h2_le : Real.log (2 * C₃) ≤ Real.log C₃ + Real.log n := by
        rw [Real.log_mul (by norm_num) hC₃_pos.ne']
        linarith [show Real.log 2 ≤ Real.log n from Real.log_le_log (by norm_num)
          (by exact_mod_cast (by omega : 2 ≤ n))]
      have htail' : Real.log C₃ + 4 * Real.log n ≤ (a₂ / 4) * (n : ℝ) ^ (1 - Real.sqrt c) := by
        have hm := (div_le_iff₀ hrpow_pos).mp htail_bd
        linarith
      rw [hlog_eq]
      exact Real.exp_le_exp.mpr (by linarith)
    have hdelta_term : 2 * (n : ℝ) ^ (1 - Real.sqrt c) / Real.log n ≤
        (a₂ / 4) * (n : ℝ) ^ (1 - Real.sqrt c) := by
      have ha₂_inv : 2 / Real.log n ≤ a₂ / 4 := by
        have hm := (div_le_iff₀' ha₂_pos).mp hlog_a₂
        rw [div_le_iff₀ (by positivity)]
        linarith
      calc 2 * (n : ℝ) ^ (1 - Real.sqrt c) / Real.log n
          = (2 / Real.log n) * (n : ℝ) ^ (1 - Real.sqrt c) := by ring
        _ ≤ (a₂ / 4) * (n : ℝ) ^ (1 - Real.sqrt c) :=
            mul_le_mul_of_nonneg_right ha₂_inv hrpow_pos.le
    calc (constrainedModelLaw n (p n)).real {z : ModelSpace n |
          (n : ℝ) - Δ ≤ (partialStableSize (Function.curry z.1) (Function.curry z.2.1)
            (Function.curry z.2.2) : ℝ)}
        ≤ 2 * C₃ * (n : ℝ) ^ 3 * Real.exp (2 * (n : ℝ) ^ (1 - Real.sqrt c) / Real.log n -
            a₂ * (n : ℝ) ^ (1 - Real.sqrt c)) := hsum_bd
      _ ≤ Real.exp ((a₂ / 4) * (n : ℝ) ^ (1 - Real.sqrt c)) *
            Real.exp (2 * (n : ℝ) ^ (1 - Real.sqrt c) / Real.log n -
              a₂ * (n : ℝ) ^ (1 - Real.sqrt c)) := by gcongr
      _ = Real.exp ((a₂ / 4) * (n : ℝ) ^ (1 - Real.sqrt c) +
            (2 * (n : ℝ) ^ (1 - Real.sqrt c) / Real.log n -
              a₂ * (n : ℝ) ^ (1 - Real.sqrt c))) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-a * (n : ℝ) ^ (1 - Real.sqrt c)) := by
          refine Real.exp_le_exp.mpr ?_
          dsimp only [a]; linarith

/-- Transfer of `partialStableSize_upperTail_exp` to any sequence of probability spaces
satisfying `HasConstrainedModelLaw`. -/
theorem HasConstrainedModelLaw.partialStableSize_upperTail_exp {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {X Y : ∀ n, Fin n → Fin n → Ω n → ℝ} {A : ∀ n, Fin n → Fin n → Ω n → Bool}
    {p : ℕ → unitInterval}
    (hmodel : ∀ n, HasConstrainedModelLaw (P n) (X n) (Y n) (A n) (p n))
    (hp : ∀ᶠ n : ℕ in atTop, (p n : ℝ) ≤ c * (Real.log n) ^ 2 / (n : ℝ)) :
    ∃ a > 0, ∀ᶠ n : ℕ in atTop,
      (P n).real {ω |
        (n : ℝ) - (n : ℝ) ^ (1 - Real.sqrt c) / (Real.log n) ^ 2 ≤
          (partialStableSize (fun i j ↦ X n i j ω) (fun i j ↦ Y n i j ω)
            (fun i j ↦ A n i j ω) : ℝ)} ≤
        Real.exp (-a * (n : ℝ) ^ (1 - Real.sqrt c)) := by
  obtain ⟨a, ha, hev⟩ := Papers.arxiv_2406_10319.partialStableSize_upperTail_exp hc0 hc1 hp
  refine ⟨a, ha, hev.mono fun n hn ↦ ?_⟩
  have htr := (hmodel n).measureReal_partialStableSize_eq
    {k : ℕ | (n : ℝ) - (n : ℝ) ^ (1 - Real.sqrt c) / (Real.log n) ^ 2 ≤ (k : ℝ)}
  exact htr.symm ▸ hn

/-- **Theorem 3.5** (`\label{thm3.5}`, super-polynomial decay): for `0 ≤ c < 1`,
`p(n) ≤ c log^2 n / n`, `Δ_n = n^{1 - √c} log^{-2} n`, and every `K : ℝ`,
`n^K * P(L_n ≥ n - Δ_n) → 0`. -/
theorem partialStableSize_upperTail_superPoly {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in atTop, (p n : ℝ) ≤ c * (Real.log n) ^ 2 / (n : ℝ)) (K : ℝ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ K * (constrainedModelLaw n (p n)).real {z : ModelSpace n |
      (n : ℝ) - (n : ℝ) ^ (1 - Real.sqrt c) / (Real.log n) ^ 2 ≤
        (partialStableSize (Function.curry z.1) (Function.curry z.2.1)
          (Function.curry z.2.2) : ℝ)}) atTop (𝓝 0) := by
  obtain ⟨a, ha_pos, hexp⟩ := partialStableSize_upperTail_exp hc0 hc1 hp
  have h1mc_pos : 0 < 1 - Real.sqrt c := by
    rw [sub_pos, ← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt hc0 hc1
  have hbd : ∀ᶠ n : ℕ in atTop,
      0 ≤ (n : ℝ) ^ K * (constrainedModelLaw n (p n)).real {z : ModelSpace n |
        (n : ℝ) - (n : ℝ) ^ (1 - Real.sqrt c) / (Real.log n) ^ 2 ≤
          (partialStableSize (Function.curry z.1) (Function.curry z.2.1)
            (Function.curry z.2.2) : ℝ)} ∧
      (n : ℝ) ^ K * (constrainedModelLaw n (p n)).real {z : ModelSpace n |
        (n : ℝ) - (n : ℝ) ^ (1 - Real.sqrt c) / (Real.log n) ^ 2 ≤
          (partialStableSize (Function.curry z.1) (Function.curry z.2.1)
            (Function.curry z.2.2) : ℝ)} ≤
        (n : ℝ) ^ (-1 : ℝ) := by
    have hrpow_log : Tendsto (fun n : ℕ ↦
        ((K + 1) * Real.log n) / (n : ℝ) ^ (1 - Real.sqrt c)) atTop (𝓝 0) := by
      have ht : Tendsto (fun n : ℕ ↦ Real.log n / (n : ℝ) ^ (1 - Real.sqrt c)) atTop (𝓝 0) :=
        (tendsto_log_div_rpow h1mc_pos).comp tendsto_natCast_atTop_atTop
      have hm : Tendsto (fun n : ℕ ↦ (K + 1) * (Real.log n / (n : ℝ) ^ (1 - Real.sqrt c)))
          atTop (𝓝 0) := by simpa using ht.const_mul (K + 1)
      exact hm.congr fun n ↦ by ring
    filter_upwards [eventually_ge_atTop 2, hexp, hrpow_log.eventually_le_const ha_pos] with
      n hn2 hprob hlog
    have hn_pos : (0 : ℝ) < n := by positivity
    have hrpow_pos : 0 < (n : ℝ) ^ (1 - Real.sqrt c) := Real.rpow_pos_of_pos hn_pos _
    refine ⟨mul_nonneg (Real.rpow_nonneg hn_pos.le K) measureReal_nonneg, ?_⟩
    have hm : (K + 1) * Real.log n ≤ a * (n : ℝ) ^ (1 - Real.sqrt c) :=
      (div_le_iff₀ hrpow_pos).mp hlog
    calc (n : ℝ) ^ K * (constrainedModelLaw n (p n)).real {z : ModelSpace n |
          (n : ℝ) - (n : ℝ) ^ (1 - Real.sqrt c) / (Real.log n) ^ 2 ≤
            (partialStableSize (Function.curry z.1) (Function.curry z.2.1)
              (Function.curry z.2.2) : ℝ)}
        ≤ (n : ℝ) ^ K * Real.exp (-a * (n : ℝ) ^ (1 - Real.sqrt c)) :=
          mul_le_mul_of_nonneg_left hprob (Real.rpow_nonneg hn_pos.le K)
      _ = Real.exp (Real.log n * K - a * (n : ℝ) ^ (1 - Real.sqrt c)) := by
          rw [Real.rpow_def_of_pos hn_pos, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (Real.log n * (-1 : ℝ)) := by
          refine Real.exp_le_exp.mpr ?_
          linarith
      _ = (n : ℝ) ^ (-1 : ℝ) := (Real.rpow_def_of_pos hn_pos (-1)).symm
  have hinv_tend : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-1 : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop zero_lt_one).comp tendsto_natCast_atTop_atTop
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv_tend
    (hbd.mono fun _ h ↦ h.1) (hbd.mono fun _ h ↦ h.2)

/-- Transfer of `partialStableSize_upperTail_superPoly` to any sequence of probability spaces
satisfying `HasConstrainedModelLaw`. -/
theorem HasConstrainedModelLaw.partialStableSize_upperTail_superPoly {c : ℝ} (hc0 : 0 ≤ c)
    (hc1 : c < 1) {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {X Y : ∀ n, Fin n → Fin n → Ω n → ℝ} {A : ∀ n, Fin n → Fin n → Ω n → Bool}
    {p : ℕ → unitInterval}
    (hmodel : ∀ n, HasConstrainedModelLaw (P n) (X n) (Y n) (A n) (p n))
    (hp : ∀ᶠ n : ℕ in atTop, (p n : ℝ) ≤ c * (Real.log n) ^ 2 / (n : ℝ)) (K : ℝ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ K * (P n).real {ω |
      (n : ℝ) - (n : ℝ) ^ (1 - Real.sqrt c) / (Real.log n) ^ 2 ≤
        (partialStableSize (fun i j ↦ X n i j ω) (fun i j ↦ Y n i j ω)
          (fun i j ↦ A n i j ω) : ℝ)}) atTop (𝓝 0) := by
  refine (Papers.arxiv_2406_10319.partialStableSize_upperTail_superPoly hc0 hc1 hp K).congr
    fun n ↦ ?_
  have htr := (hmodel n).measureReal_partialStableSize_eq
    {k : ℕ | (n : ℝ) - (n : ℝ) ^ (1 - Real.sqrt c) / (Real.log n) ^ 2 ≤ (k : ℝ)}
  exact congrArg ((n : ℝ) ^ K * ·) htr.symm

/-- **Theorem 3.5** (`\label{thm3.5}`, vanishing tail): for `0 ≤ c < 1`, `p(n) ≤ c log^2 n / n`,
and `Δ_n = n^{1 - √c} log^{-2} n`, `P(L_n ≥ n - Δ_n) → 0`. -/
theorem partialStableSize_upperTail_tendsto_zero {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in atTop, (p n : ℝ) ≤ c * (Real.log n) ^ 2 / (n : ℝ)) :
    Tendsto (fun n : ℕ ↦ (constrainedModelLaw n (p n)).real {z : ModelSpace n |
      (n : ℝ) - (n : ℝ) ^ (1 - Real.sqrt c) / (Real.log n) ^ 2 ≤
        (partialStableSize (Function.curry z.1) (Function.curry z.2.1)
          (Function.curry z.2.2) : ℝ)}) atTop (𝓝 0) := by
  simpa only [Real.rpow_zero, one_mul] using partialStableSize_upperTail_superPoly hc0 hc1 hp 0

/-- Transfer of `partialStableSize_upperTail_tendsto_zero` to any sequence of probability spaces
satisfying `HasConstrainedModelLaw`. -/
theorem HasConstrainedModelLaw.partialStableSize_upperTail_tendsto_zero {c : ℝ} (hc0 : 0 ≤ c)
    (hc1 : c < 1) {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {X Y : ∀ n, Fin n → Fin n → Ω n → ℝ} {A : ∀ n, Fin n → Fin n → Ω n → Bool}
    {p : ℕ → unitInterval}
    (hmodel : ∀ n, HasConstrainedModelLaw (P n) (X n) (Y n) (A n) (p n))
    (hp : ∀ᶠ n : ℕ in atTop, (p n : ℝ) ≤ c * (Real.log n) ^ 2 / (n : ℝ)) :
    Tendsto (fun n : ℕ ↦ (P n).real {ω |
      (n : ℝ) - (n : ℝ) ^ (1 - Real.sqrt c) / (Real.log n) ^ 2 ≤
        (partialStableSize (fun i j ↦ X n i j ω) (fun i j ↦ Y n i j ω)
          (fun i j ↦ A n i j ω) : ℝ)}) atTop (𝓝 0) := by
  simpa only [Real.rpow_zero, one_mul] using
    HasConstrainedModelLaw.partialStableSize_upperTail_superPoly hc0 hc1 hmodel hp 0

end Papers.arxiv_2406_10319

