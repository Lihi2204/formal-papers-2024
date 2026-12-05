module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noah Ripke, "A Family of New Formulas for
   the Euler-Mascheroni Constant", arXiv:2405.12246 (v1), https://arxiv.org/abs/2405.12246v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_12246.Basic

import PaperLib.Analysis.SpecialFunctions.StirlingBinet
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Two-Parameter Families of Formulas for the Euler-Mascheroni Constant

This module formalizes Section 4 of `arXiv:2405.12246v1`, establishing the limiting behavior
of the two-parameter families `L(n, k)` (`diffFormula`) and `P(n, k)` (`prodFormula`) in both
variables `n → ∞` and `k → ∞`, together with their `n = 0` and `n = 1` specializations.

## Main declarations

* `Papers.arxiv_2405_12246.diffFormula_one_eq`: specialization `L(n, 1)` recovering the
  first novel formula.
* `Papers.arxiv_2405_12246.tendsto_diffFormula_atTop_left`: fixed-`k` (`1 ≤ k`) limit
  `lim_{n → ∞} L(n, k) = γ`.
* `Papers.arxiv_2405_12246.tendsto_diffFormula_atTop_right`: fixed-`n` limit
  `lim_{k → ∞} L(n, k) = γ`.
* `Papers.arxiv_2405_12246.tendsto_formula_four`: `n = 0` specialization
  `lim_{k → ∞} (log (E(k) - 1) - log k) = γ`.
* `Papers.arxiv_2405_12246.prodFormula_at_one_eq`: specialization `P(n, 1)` recovering the
  second novel formula.
* `Papers.arxiv_2405_12246.tendsto_prodFormula_atTop_left`: fixed-`k` limit
  `lim_{n → ∞} P(n, k) = γ`.
* `Papers.arxiv_2405_12246.tendsto_prodFormula_atTop_right`: fixed-`n` (`1 ≤ n`) limit
  `lim_{k → ∞} P(n, k) = γ` proved via Stirling's asymptotic approximation.
* `Papers.arxiv_2405_12246.tendsto_prodFormula_one_atTop`: `n = 1` specialization
  `lim_{k → ∞} (H_{k+1} + H_{k+1} / (k + 1) - 1 - (1 / (k + 1)) log ((k + 1)!)) = γ`.
* `Papers.arxiv_2405_12246.tendsto_formula_six`: index-shifted `n = 1` formula
  `lim_{k → ∞} (H_k + H_k / k - 1 - (1 / k) log (k!)) = γ`.

## Source correspondence

* `main.tex` (`arXiv:2405.12246v1`):
  * Section 4.1, Equation (3) (lines 178–195): `diffFormula_one_eq`,
    `tendsto_diffFormula_atTop_left`.
  * Section 4.1, limit `lim_{k → ∞} L(n, k) = γ` (lines 199–220):
    `tendsto_diffFormula_atTop_right`.
  * Section 4.1, Equation (4) (lines 224–227): `tendsto_formula_four`.
  * Section 4.2, Equation (5) (lines 234–249): `prodFormula_at_one_eq`,
    `tendsto_prodFormula_atTop_left`.
  * Section 4.2, limit `lim_{k → ∞} P(n, k) = γ` (lines 253–279):
    `tendsto_prodFormula_atTop_right`.
  * Section 4.2, `n = 1` specialization and Equation (6) (lines 281–290):
    `tendsto_prodFormula_one_atTop`, `tendsto_formula_six`.

## Formalization Notes

None. (In Section 4.1, `k ≥ 1` is required so the sum `∑_{i=1}^k 1 / (n + i)` is nonempty and
`log k` is defined; in Section 4.2, `n ≥ 1` is required so `(n - 1)!` is defined.)
-/

public section

open Filter Real
open scoped Nat Topology

namespace Papers.arxiv_2405_12246

/-! ### Subsection 4.1: `E(n + k) - E(n)` -/

/-- At `k = 1`, `L(n, 1)` reduces to `H_n + log (exp (1 / (n + 1)) - 1)`. -/
theorem diffFormula_one_eq (n : ℕ) :
    diffFormula n 1 = (harmonic n : ℝ) + Real.log (Real.exp (1 / ((n : ℝ) + 1)) - 1) := by
  rw [diffFormula_def]
  simp [one_div]

/-- **Equation (3)**: for every integer `k ≥ 1`, `lim_{n → ∞} L(n, k) = γ`. -/
theorem tendsto_diffFormula_atTop_left {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ ↦ diffFormula n k) atTop (𝓝 Real.eulerMascheroniConstant) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdiv :
      Tendsto (fun n : ℕ ↦ (eHarmonic (n + k) - eHarmonic n) / (k : ℝ)) atTop
        (𝓝 (((k : ℝ) * Real.exp Real.eulerMascheroniConstant) / (k : ℝ))) :=
    (tendsto_eHarmonic_add_sub k).div_const (k : ℝ)
  rw [mul_div_cancel_left₀ _ hk_ne] at hdiv
  have hlog :
      Tendsto (fun n : ℕ ↦ Real.log ((eHarmonic (n + k) - eHarmonic n) / (k : ℝ))) atTop
        (𝓝 (Real.log (Real.exp Real.eulerMascheroniConstant))) :=
    (Real.continuousAt_log (Real.exp_ne_zero _)).tendsto.comp hdiv
  rw [Real.log_exp] at hlog
  refine hlog.congr' ?_
  filter_upwards with n
  rw [diffFormula_eq_log_div hk]

/-- For every fixed `n : ℕ`, `lim_{k → ∞} L(n, k) = γ`. -/
theorem tendsto_diffFormula_atTop_right (n : ℕ) :
    Tendsto (fun k : ℕ ↦ diffFormula n k) atTop (𝓝 Real.eulerMascheroniConstant) := by
  have hadd_n : Tendsto (fun k : ℕ ↦ n + k) atTop atTop :=
    (tendsto_add_atTop_nat n).congr fun k ↦ Nat.add_comm k n
  have hshift :
      Tendsto (fun k : ℕ ↦ eHarmonic (n + k) / ((n + k : ℕ) : ℝ)) atTop
        (𝓝 (Real.exp Real.eulerMascheroniConstant)) :=
    tendsto_eHarmonic_div_nat.comp hadd_n
  have hratio : Tendsto (fun k : ℕ ↦ ((n + k : ℕ) : ℝ) / (k : ℝ)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun k : ℕ ↦ (n : ℝ) / (k : ℝ) + 1) atTop (𝓝 (0 + 1)) :=
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add tendsto_const_nhds
    rw [zero_add] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp [hk_ne]
  have hconst : Tendsto (fun k : ℕ ↦ eHarmonic n / (k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hquot :
      Tendsto (fun k : ℕ ↦ (eHarmonic (n + k) - eHarmonic n) / (k : ℝ)) atTop
        (𝓝 (Real.exp Real.eulerMascheroniConstant * 1 - 0)) := by
    refine ((hshift.mul hratio).sub hconst).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hnk_ne : ((n + k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hk_ne, hnk_ne]
  rw [mul_one, sub_zero] at hquot
  have hlog :
      Tendsto (fun k : ℕ ↦ Real.log ((eHarmonic (n + k) - eHarmonic n) / (k : ℝ))) atTop
        (𝓝 (Real.log (Real.exp Real.eulerMascheroniConstant))) :=
    (Real.continuousAt_log (Real.exp_ne_zero _)).tendsto.comp hquot
  rw [Real.log_exp] at hlog
  refine hlog.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  rw [diffFormula_eq_log_div hk]

/-- **Equation (4)**: specializing `L(0, k)` as `k → ∞` yields
`lim_{k → ∞} (log (E(k) - 1) - log k) = γ`. -/
theorem tendsto_formula_four :
    Tendsto (fun k : ℕ ↦ Real.log (eHarmonic k - 1) - Real.log k) atTop
      (𝓝 Real.eulerMascheroniConstant) := by
  refine (tendsto_diffFormula_atTop_right 0).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  rw [diffFormula_zero_left hk]

/-! ### Subsection 4.2: `E(n) * E(n + 1) * ... * E(n + k)` -/

/-- At `k = 1` and `1 ≤ n`, `P(n, 1)` reduces to
`H_n + 1 / (2 (n + 1)) - (1 / 2) log (n^2 + n)`. -/
theorem prodFormula_at_one_eq {n : ℕ} (hn : 1 ≤ n) :
    prodFormula n 1 =
      (harmonic n : ℝ) + 1 / (2 * ((n : ℝ) + 1)) - (1 / 2) * Real.log ((n : ℝ) ^ 2 + n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [prodFormula_eq_avg_harmonic_sub_log hn 1, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.cast_one, add_zero, harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast,
    Nat.cast_add, one_div]
  have hlog : Real.log ((n : ℝ) ^ 2 + n) = Real.log n + Real.log ((n : ℝ) + 1) := by
    have hfac : (n : ℝ) ^ 2 + n = (n : ℝ) * ((n : ℝ) + 1) := by ring
    rw [hfac, Real.log_mul hn_pos.ne' (by positivity)]
  rw [hlog]
  norm_num
  field_simp [hn1_ne]
  ring

private lemma tendsto_sum_range_harmonic_sub_log (m : ℕ) :
    Tendsto
      (fun n : ℕ ↦
        ∑ j ∈ Finset.range m, ((harmonic (n + j) : ℝ) - Real.log ((n + j : ℕ) : ℝ)))
      atTop (𝓝 ((m : ℝ) * Real.eulerMascheroniConstant)) := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have hterm :
        Tendsto (fun n : ℕ ↦ (harmonic (n + m) : ℝ) - Real.log ((n + m : ℕ) : ℝ)) atTop
          (𝓝 Real.eulerMascheroniConstant) :=
      Real.tendsto_harmonic_sub_log.comp (tendsto_add_atTop_nat m)
    have hsum := ih.add hterm
    have hlim :
        (m : ℝ) * Real.eulerMascheroniConstant + Real.eulerMascheroniConstant =
          ((m + 1 : ℕ) : ℝ) * Real.eulerMascheroniConstant := by
      push_cast
      ring
    rw [hlim] at hsum
    refine hsum.congr' ?_
    filter_upwards with n
    rw [Finset.sum_range_succ]

/-- **Equation (5)**: for every `k : ℕ`, `lim_{n → ∞} P(n, k) = γ`. -/
theorem tendsto_prodFormula_atTop_left (k : ℕ) :
    Tendsto (fun n : ℕ ↦ prodFormula n k) atTop (𝓝 Real.eulerMascheroniConstant) := by
  have hscaled := tendsto_const_nhds (x := 1 / ((k : ℝ) + 1)).mul
    (tendsto_sum_range_harmonic_sub_log (k + 1))
  have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
  have hlim : (1 / ((k : ℝ) + 1)) * (((k + 1 : ℕ) : ℝ) * Real.eulerMascheroniConstant) =
      Real.eulerMascheroniConstant := by
    push_cast
    field_simp [hk1_ne]
  rw [hlim] at hscaled
  refine hscaled.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [prodFormula_eq_avg_harmonic_sub_log hn k]
  push_cast
  rfl

private lemma tendsto_log_add_div_add_one (n : ℕ) :
    Tendsto (fun k : ℕ ↦ Real.log ((n : ℝ) + k) / ((k : ℝ) + 1)) atTop (𝓝 0) := by
  have hlog : Tendsto (fun x : ℝ ↦ Real.log x ^ 1 / (1 * x + 0)) atTop (𝓝 0) :=
    Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 zero_ne_one.symm
  have hcomp :
      Tendsto (fun k : ℕ ↦ Real.log ((n : ℝ) + k) / ((n : ℝ) + k)) atTop (𝓝 0) := by
    have hnk : Tendsto (fun k : ℕ ↦ (n : ℝ) + k) atTop atTop :=
      tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop
    refine (hlog.comp hnk).congr' ?_
    filter_upwards with k
    simp
  have hratio : Tendsto (fun k : ℕ ↦ ((n : ℝ) + k) / ((k : ℝ) + 1)) atTop (𝓝 1) := by
    have h1 :
        Tendsto (fun k : ℕ ↦ 1 + ((n : ℝ) - 1) / ((k : ℝ) + 1)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards with k
    have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hk1_ne]
    ring
  have hmul := hcomp.mul hratio
  rw [zero_mul] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hnk_ne : (n : ℝ) + k ≠ 0 := by positivity
  have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hnk_ne, hk1_ne]

private lemma tendsto_robbinsRem_add_div_add_one {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun k : ℕ ↦ Real.robbinsRem (n + k) / ((k : ℝ) + 1)) atTop (𝓝 0) := by
  have hub : Tendsto (fun k : ℕ ↦ (1 / 12 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub ?_ ?_
  · filter_upwards with k
    have hlo := Real.one_div_twelve_mul_add_one_lt_robbinsRem (n := n + k) (by omega)
    have hpos : 0 < Real.robbinsRem (n + k) := lt_trans (by positivity) hlo
    positivity
  · filter_upwards with k
    have hhi := Real.robbinsRem_lt_one_div_twelve_mul (n := n + k) (by omega)
    have hnk_ge : (1 : ℝ) ≤ ((n + k : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega)
    have h12 : Real.robbinsRem (n + k) ≤ 1 / 12 := by
      have : 1 / (12 * ((n + k : ℕ) : ℝ)) ≤ 1 / 12 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    exact div_le_div_of_nonneg_right h12 (by positivity)

private lemma sum_Icc_div_add_eq (n k : ℕ) :
    ∑ i ∈ Finset.Icc 1 k, (i : ℝ) / (n + i) =
      (k : ℝ) - (n : ℝ) * ((harmonic (n + k) : ℝ) - (harmonic n : ℝ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hIcc, Finset.sum_insert hnot, ih, ← Nat.add_assoc, harmonic_succ, Rat.cast_add,
      Rat.cast_inv, Rat.cast_natCast]
    push_cast
    have hne : (n : ℝ) + (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hne]
    ring

/-- For every integer `n ≥ 1`, `lim_{k → ∞} P(n, k) = γ`, proved via Stirling's asymptotic
approximation for `log ((n + k)!)`. -/
theorem tendsto_prodFormula_atTop_right {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun k : ℕ ↦ prodFormula n k) atTop (𝓝 Real.eulerMascheroniConstant) := by
  have hk1_tendsto : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hadd_n : Tendsto (fun k : ℕ ↦ n + k) atTop atTop :=
    (tendsto_add_atTop_nat n).congr fun k ↦ Nat.add_comm k n
  have hharm_sub :
      Tendsto (fun k : ℕ ↦ (harmonic (n + k) : ℝ) - Real.log ((n + k : ℕ) : ℝ)) atTop
        (𝓝 Real.eulerMascheroniConstant) :=
    Real.tendsto_harmonic_sub_log.comp hadd_n
  have hlog_nk : Tendsto (fun k : ℕ ↦ Real.log ((n + k : ℕ) : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) := by
    refine (tendsto_log_add_div_add_one n).congr' ?_
    filter_upwards with k
    push_cast
    rfl
  have hharm_div : Tendsto (fun k : ℕ ↦ (harmonic (n + k) : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) := by
    have hsum := (hharm_sub.div_atTop hk1_tendsto).add hlog_nk
    rw [zero_add] at hsum
    refine hsum.congr' ?_
    filter_upwards with k
    have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hk1_ne]
    ring
  have hterm_harm :
      Tendsto
        (fun k : ℕ ↦
          (n : ℝ) * (((harmonic (n + k) : ℝ) - (harmonic n : ℝ)) / ((k : ℝ) + 1)))
        atTop (𝓝 ((n : ℝ) * (0 - 0))) := by
    refine tendsto_const_nhds.mul ?_
    refine (hharm_div.sub
      (tendsto_const_nhds (x := (harmonic n : ℝ)).div_atTop hk1_tendsto)).congr' ?_
    filter_upwards with k
    rw [sub_div]
  rw [sub_zero, mul_zero] at hterm_harm
  have hterm_log :
      Tendsto (fun k : ℕ ↦ ((n : ℝ) - 1) * (Real.log ((n + k : ℕ) : ℝ) / ((k : ℝ) + 1)))
        atTop (𝓝 (((n : ℝ) - 1) * 0)) :=
    tendsto_const_nhds.mul hlog_nk
  rw [mul_zero] at hterm_log
  have hterm_const1 : Tendsto (fun k : ℕ ↦ (n : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hk1_tendsto
  have hlog_2pi :
      Tendsto (fun k : ℕ ↦ Real.log (2 * Real.pi * ((n + k : ℕ) : ℝ)) / ((k : ℝ) + 1))
        atTop (𝓝 0) := by
    have h2pi :=
      (tendsto_const_nhds (x := Real.log (2 * Real.pi)).div_atTop hk1_tendsto).add hlog_nk
    rw [zero_add] at h2pi
    refine h2pi.congr' ?_
    filter_upwards with k
    have h2pi_ne : 2 * Real.pi ≠ 0 := by positivity
    have hnk_ne : ((n + k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Real.log_mul h2pi_ne hnk_ne, add_div]
  have hterm_rem :
      Tendsto
        (fun k : ℕ ↦
          (Real.log (2 * Real.pi * ((n + k : ℕ) : ℝ)) / 2 + Real.robbinsRem (n + k) -
              Real.log ((n - 1).factorial : ℝ)) /
            ((k : ℝ) + 1))
        atTop (𝓝 ((0 / 2 + 0) - 0)) := by
    refine (((hlog_2pi.div_const 2).add (tendsto_robbinsRem_add_div_add_one hn)).sub
      (tendsto_const_nhds (x := Real.log ((n - 1).factorial : ℝ)).div_atTop hk1_tendsto)).congr'
        ?_
    filter_upwards with k
    ring
  rw [zero_div, zero_add, sub_zero] at hterm_rem
  have hall :=
    (((hharm_sub.add hterm_harm).sub hterm_log).add hterm_const1).sub hterm_rem
  rw [add_zero, sub_zero, add_zero, sub_zero] at hall
  refine hall.congr' ?_
  filter_upwards with k
  have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
  have hfac1 : (((n + k).factorial : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac2 : (((n - 1).factorial : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [prodFormula_def, sum_Icc_div_add_eq, Real.log_div hfac1 hfac2, Real.robbinsRem_def]
  push_cast
  field_simp [hk1_ne]
  ring

/-- Specializing `P(1, k)` as `k → ∞` yields
`lim_{k → ∞} (H_{k+1} + H_{k+1} / (k + 1) - 1 - (1 / (k + 1)) log ((k + 1)!)) = γ`. -/
theorem tendsto_prodFormula_one_atTop :
    Tendsto
      (fun k : ℕ ↦
        (harmonic (k + 1) : ℝ) + (harmonic (k + 1) : ℝ) / ((k : ℝ) + 1) - 1 -
          (1 / ((k : ℝ) + 1)) * Real.log ((k + 1).factorial : ℝ))
      atTop (𝓝 Real.eulerMascheroniConstant) := by
  refine (tendsto_prodFormula_atTop_right le_rfl).congr' ?_
  filter_upwards with k
  rw [prodFormula_one_eq]

/-- **Equation (6)**: shifting the index in the `n = 1` specialization yields
`lim_{k → ∞} (H_k + H_k / k - 1 - (1 / k) log (k!)) = γ`. -/
theorem tendsto_formula_six :
    Tendsto
      (fun k : ℕ ↦
        (harmonic k : ℝ) + (harmonic k : ℝ) / (k : ℝ) - 1 -
          (1 / (k : ℝ)) * Real.log (k.factorial : ℝ))
      atTop (𝓝 Real.eulerMascheroniConstant) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  refine tendsto_prodFormula_one_atTop.congr' ?_
  filter_upwards with k
  push_cast
  rfl

end Papers.arxiv_2405_12246
