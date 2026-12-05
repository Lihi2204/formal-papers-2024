module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anay Aggarwal, Manu Isaacs,
   "An Elementary Method For Fast Modular Exponentiation With Factored Modulus",
   arXiv:2401.10497, https://arxiv.org/abs/2401.10497. Original paper copyright (c) 2024
   Anay Aggarwal, Manu Isaacs, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2401_10497.RadicalSummatoryBasic
public import Papers.arxiv_2401_10497.RadicalSummatoryUpper
public import Papers.arxiv_2401_10497.RadicalSummatoryLower

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Super-Polylogarithmic Growth and Saddle-Point Asymptotics of the Radical Quotient Sum

This module combines the foundational API (`Papers.arxiv_2401_10497.RadicalSummatoryBasic`),
the Rankin upper bound (`Papers.arxiv_2401_10497.RadicalSummatoryUpper`), and the
discrete-simplex cofactor lower bound (`Papers.arxiv_2401_10497.RadicalSummatoryLower`) to
establish the main Section 4 theorems of Anay Aggarwal and Manu Isaacs, *An Elementary Method For
Fast Modular Exponentiation With Factored Modulus* (`arXiv:2401.10497`) in Lean with standard
axioms:
* `Nat.tendsto_log_sumDivRadical_div_sqrt` and `Nat.exists_tendsto_zero_sumDivRadical_eq`: the
  Robert--Tenenbaum saddle-point asymptotic formula
  $$\sum_{m \le x} \frac{m}{\mathrm{rad}(m)}
    = x \exp\!\left((1 + o(1)) \sqrt{\frac{8 \log x}{\log \log x}}\right);$$
* `Nat.not_sumDivRadical_isBigO_mul_rpow_log`: for every $A > 0$,
  $\sum_{m \le x} m / \mathrm{rad}(m) \ne O(x (\log x)^A)$.

## Main declarations

- `Nat.tendsto_log_sumDivRadical_div_sqrt`: normalized limit
  $\log(\mathrm{sumDivRadical}(x) / x) / \sqrt{8 \log x / \log \log x} \to 1$.
- `Nat.exists_tendsto_zero_sumDivRadical_eq`: exact asymptotic representation with an explicit
  $o(1)$ error sequence.
- `Nat.not_sumDivRadical_isBigO_mul_rpow_log`: super-polylogarithmic growth over $x (\log x)^A$
  for every $A > 0$.

## Source correspondence

Corresponds to Section 4 of `main.tex`:
- `\label{goodone}`: `Nat.not_sumDivRadical_isBigO_mul_rpow_log`.
- `\label{advancedthm}`: `Nat.tendsto_log_sumDivRadical_div_sqrt`,
  `Nat.exists_tendsto_zero_sumDivRadical_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter
open scoped Asymptotics Topology

namespace Papers.arxiv_2401_10497



/-- **Theorem 4.4 (normalized limit form)**: The radical quotient sum satisfies
$\frac{\log(\sum_{m \le x} m / \mathrm{rad}(m) / x)}{\sqrt{8 \log x / \log \log x}} \to 1$ as
$x \to \infty$. -/
theorem Nat.tendsto_log_sumDivRadical_div_sqrt :
    Tendsto
      (fun x : ℕ ↦
        Real.log (sumDivRadical x / (x : ℝ)) /
          Real.sqrt (8 * Real.log (x : ℝ) / Real.log (Real.log (x : ℝ))))
      atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (eventually_log_sumDivRadical_div_le (half_pos hε))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (eventually_le_log_sumDivRadical_div (half_pos hε))
  refine ⟨max N₁ N₂, fun x hx ↦ ?_⟩
  have hup := hN₁ x ((le_max_left N₁ N₂).trans hx)
  have hlo := hN₂ x ((le_max_right N₁ N₂).trans hx)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **Theorem 4.4 (asymptotic expansion form)**: There exists a sequence `o : ℕ → ℝ` tending to
`0` such that eventually
$\sum_{m=1}^{x} \frac{m}{\mathrm{rad}(m)}
  = x \exp\!\left((1 + o(x)) \sqrt{\frac{8 \log x}{\log \log x}}\right)$. -/
theorem Nat.exists_tendsto_zero_sumDivRadical_eq :
    ∃ o : ℕ → ℝ, Tendsto o atTop (𝓝 0) ∧
      ∀ᶠ x : ℕ in atTop,
        sumDivRadical x =
          (x : ℝ) *
            Real.exp
              ((1 + o x) * Real.sqrt (8 * Real.log (x : ℝ) / Real.log (Real.log (x : ℝ)))) := by
  let Lfn : ℕ → ℝ := fun x ↦
    Real.sqrt (8 * Real.log (x : ℝ) / Real.log (Real.log (x : ℝ)))
  let o : ℕ → ℝ := fun x ↦
    Real.log (sumDivRadical x / (x : ℝ)) / Lfn x - 1
  refine ⟨o, ?_, ?_⟩
  · simpa [o, Lfn] using tendsto_log_sumDivRadical_div_sqrt.sub_const 1
  · have hl₁_top : Tendsto (fun x : ℕ ↦ Real.log (x : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hl₂_top : Tendsto (fun x : ℕ ↦ Real.log (Real.log (x : ℝ))) atTop atTop :=
      Real.tendsto_log_atTop.comp hl₁_top
    filter_upwards [eventually_ge_atTop 16, hl₁_top.eventually_gt_atTop 0,
      hl₂_top.eventually_gt_atTop 0] with x hx16 hl1 hl2
    have hx1 : 1 ≤ x := by omega
    have hx_pos : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr hx1
    have hL_pos : 0 < Lfn x := Real.sqrt_pos.mpr (_root_.div_pos (by positivity) hl2)
    have hratio_pos : 0 < sumDivRadical x / (x : ℝ) := by
      linarith [one_le_sumDivRadical_div_natCast hx1]
    have h1o : (1 + o x) * Lfn x = Real.log (sumDivRadical x / (x : ℝ)) := by
      dsimp only [o]
      field_simp
      ring
    rw [h1o, Real.exp_log hratio_pos]
    field_simp

/-- **Theorem 4.3**: For every `A > 0`, the summatory function
$\sum_{m=1}^{x} m / \mathrm{rad}(m)$ is not $O(x (\log x)^A)$. -/
theorem Nat.not_sumDivRadical_isBigO_mul_rpow_log {A : ℝ} (_hA : 0 < A) :
    ¬ ((fun x : ℕ ↦ sumDivRadical x) =O[atTop]
        (fun x : ℕ ↦ (x : ℝ) * (Real.log (x : ℝ)) ^ A)) := by
  intro hO
  obtain ⟨C, hC_pos, hbd⟩ := hO.exists_pos
  have hl₁_top : Tendsto (fun x : ℕ ↦ Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hl₂_top : Tendsto (fun x : ℕ ↦ Real.log (Real.log (x : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hl₁_top
  have hL_top :
      Tendsto (fun x : ℕ ↦ Real.sqrt (8 * Real.log (x : ℝ) / Real.log (Real.log (x : ℝ))))
        atTop atTop :=
    tendsto_sqrt_mul_log_div_log_log (by norm_num)
  have hlog_sub_o :
      Tendsto (fun x : ℕ ↦
        (Real.log C + A * Real.log (Real.log (x : ℝ))) /
          Real.sqrt (8 * Real.log (x : ℝ) / Real.log (Real.log (x : ℝ)))) atTop (𝓝 0) := by
    have ht1 : Tendsto (fun x : ℕ ↦
        Real.log C / Real.sqrt (8 * Real.log (x : ℝ) / Real.log (Real.log (x : ℝ)))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hL_top
    have ht2 : Tendsto (fun x : ℕ ↦
        A * Real.log (Real.log (x : ℝ)) /
          Real.sqrt (8 * Real.log (x : ℝ) / Real.log (Real.log (x : ℝ)))) atTop (𝓝 0) := by
      have hdiv_rpow :
          Tendsto (fun u : ℝ ↦ (Real.log u) ^ (3 / 2 : ℝ) / (u ^ (1 / 2 : ℝ))) atTop (𝓝 0) := by
        have hlo := isLittleO_log_rpow_rpow_atTop (3 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
        exact hlo.tendsto_div_nhds_zero
      have h0 := hdiv_rpow.comp hl₁_top
      have hconst := (tendsto_const_nhds (x := A / Real.sqrt 8)).mul h0
      refine (hconst.congr' ?_).trans (by simp)
      filter_upwards [hl₁_top.eventually_gt_atTop 1, hl₂_top.eventually_gt_atTop 0] with x hl1 hl2
      have hsq : Real.sqrt (8 * Real.log (x : ℝ) / Real.log (Real.log (x : ℝ))) =
          Real.sqrt 8 * Real.sqrt (Real.log (x : ℝ)) / Real.sqrt (Real.log (Real.log (x : ℝ))) := by
        rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num)]
      have hl2_rpow :
          Real.log (Real.log (x : ℝ)) * Real.sqrt (Real.log (Real.log (x : ℝ))) =
            (Real.log (Real.log (x : ℝ))) ^ (3 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow]
        conv_lhs => lhs; rw [← Real.rpow_one (Real.log (Real.log (x : ℝ)))]
        rw [← Real.rpow_add hl2]
        norm_num
      rw [hsq]
      simp only [Function.comp_apply, Real.sqrt_eq_rpow]
      rw [← hl2_rpow]
      simp only [Real.sqrt_eq_rpow]
      field_simp
    refine ((ht1.add ht2).congr' ?_).trans (by simp)
    filter_upwards with x
    ring
  have hratio_tend := tendsto_log_sumDivRadical_div_sqrt
  have hcontra :
      ∀ᶠ x : ℕ in atTop,
        (3 / 4 : ℝ) ≤
          (Real.log C + A * Real.log (Real.log (x : ℝ))) /
            Real.sqrt (8 * Real.log (x : ℝ) / Real.log (Real.log (x : ℝ))) := by
    filter_upwards [eventually_ge_atTop 16, hl₁_top.eventually_gt_atTop 1,
      hl₂_top.eventually_gt_atTop 0, hbd.bound,
      hratio_tend.eventually (Ioo_mem_nhds (by norm_num : (3 / 4 : ℝ) < 1)
        (by norm_num : (1 : ℝ) < 5 / 4))] with
      x hx16 hl1 hl2 hOx hrat
    have hx1 : 1 ≤ x := by omega
    have hx_pos : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr hx1
    have hL_pos : 0 < Real.sqrt (8 * Real.log (x : ℝ) / Real.log (Real.log (x : ℝ))) :=
      Real.sqrt_pos.mpr (_root_.div_pos (by positivity) hl2)
    have hsum_pos : 0 < sumDivRadical x := sumDivRadical_pos hx1
    have hnorm : sumDivRadical x ≤ C * ((x : ℝ) * (Real.log (x : ℝ)) ^ A) := by
      have h1 : ‖sumDivRadical x‖ = sumDivRadical x := Real.norm_of_nonneg hsum_pos.le
      have h2 : ‖(x : ℝ) * (Real.log (x : ℝ)) ^ A‖ = (x : ℝ) * (Real.log (x : ℝ)) ^ A :=
        Real.norm_of_nonneg (by positivity)
      simpa [h1, h2] using hOx
    have hdiv_x : sumDivRadical x / (x : ℝ) ≤ C * (Real.log (x : ℝ)) ^ A := by
      rw [div_le_iff₀ hx_pos]
      linarith
    have hl1_pos : 0 < Real.log (x : ℝ) := zero_lt_one.trans hl1
    have hlog_le := Real.log_le_log (by linarith [one_le_sumDivRadical_div_natCast hx1]) hdiv_x
    rw [Real.log_mul hC_pos.ne' (Real.rpow_pos_of_pos hl1_pos A).ne',
      Real.log_rpow hl1_pos] at hlog_le
    have hdiv_L := div_le_div_of_nonneg_right hlog_le hL_pos.le
    linarith [hrat.1]
  have hlt := hlog_sub_o.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 4)
  obtain ⟨x, hx1, hx2⟩ := (hcontra.and hlt).exists
  linarith




end Papers.arxiv_2401_10497

end
