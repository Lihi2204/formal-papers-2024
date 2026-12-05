module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Orozco López, "Irrationality of the
   Deformed Euler Numbers ${\rm e}_{s,t,u}$", arXiv:2406.15930,
   https://arxiv.org/abs/2406.15930. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_15930.EulerNumbers

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analytical Bounds, Decimal Brackets, and Errata Counterexamples for $\mathrm{e}_{s,t}$

This module formalizes Section 3.2 (Theorem 3 and decimal estimates for $\mathrm{e}_F$,
$\mathrm{e}_P$, $\mathrm{e}_J$, and $\mathrm{e}_M$) of Ronald Orozco López,
*Irrationality of the Deformed Euler Numbers $\mathrm{e}_{s,t,u}$* (`arXiv:2406.15930`), under
standard Lean axioms, together with counterexamples documenting the discrepancies in Section 3.2
and the Section 2.1 parabolic monotonicity remark.

## Main declarations

* `eulerMidSumCorr`, `eulerMidSumLiteral`, `eulerST_bounds_of_gt_add_two`,
  `eulerST_bounds_of_gt_eight`, `eulerST_bounds_int`: general and integer analytical remainder
  bracketing for $\mathrm{e}_{s,t}$.
* `eulerFib_bounds`, `eulerPell_bounds`, `eulerJacobsthal_bounds`, `eulerMersenne_bounds`:
  verified decimal brackets for $\mathrm{e}_F, \mathrm{e}_P, \mathrm{e}_J, \mathrm{e}_M$.
* `counterexample_theorem3_fib`, `counterexample_decimal_upper_bounds`,
  `counterexample_theorem3_neg_s`, `counterexample_parabolic_strictMono_one_sixteenth`: compiling
  counterexamples under the paper's standing assumptions.

## Source correspondence

* Section 3.2 (Theorem 3 and numerical estimates for $\mathrm{e}_F, \mathrm{e}_P, \mathrm{e}_J,
  \mathrm{e}_M$): `eulerMidSumCorr`, `eulerMidSumLiteral`, `eulerST_bounds_of_gt_eight`,
  `eulerST_bounds_int`, `eulerFib_bounds`, `eulerPell_bounds`, `eulerJacobsthal_bounds`,
  `eulerMersenne_bounds`.

## Formalization Notes

* In Section 3.2 (Theorem 3), $h(s, t)$ omits factorials on $\{4\}_{s,t}!$ and $\{5\}_{s,t}!$,
  the remainder step replaces $1 / \{7\}_{s,t}!$ by $1 / \{8\}_{s,t}!$ (losing a factor of
  $\{8\}_{s,t}$ in the upper bound), and $\varphi_{s,t} > 1$ without $s > 0$ permits
  $(s, t) = (-1, 3)$ where $\{8\}_{-1,3} = -217 < 0$ and the lower bound fails
  (`counterexample_theorem3_fib`, `counterexample_theorem3_neg_s`,
  `counterexample_decimal_upper_bounds`). Repaired bounds are proved in
  `eulerST_bounds_of_gt_eight`, `eulerST_bounds_int`, and `euler*_bounds`.
* In Section 2.1, the parabolic monotonicity claim fails for $0 < a < 1$, witnessed at
  $a = 1 / 16$ (`counterexample_parabolic_strictMono_one_sixteenth`).
-/

@[expose] public section

namespace Papers.arxiv_2406_15930

open Filter Set
open scoped Topology

/-! ### Analytical bounds on $\mathrm{e}_{s,t}$, decimal brackets, and counterexamples -/

section EulerSTEstimates

/-- Repaired middle partial sum
`1 / {3}_{s,t}! + 1 / {4}_{s,t}! + 1 / {5}_{s,t}! + 1 / {6}_{s,t}!` for estimating
$\mathrm{e}_{s,t}$. -/
noncomputable def eulerMidSumCorr (s t : ℝ) : ℝ :=
  1 / genFibFactorial s t 3 + 1 / genFibFactorial s t 4 +
    1 / genFibFactorial s t 5 + 1 / genFibFactorial s t 6

/-- Definitional formula for `eulerMidSumCorr`. -/
theorem eulerMidSumCorr_def (s t : ℝ) :
    eulerMidSumCorr s t =
      1 / genFibFactorial s t 3 + 1 / genFibFactorial s t 4 +
        1 / genFibFactorial s t 5 + 1 / genFibFactorial s t 6 := rfl

/-- Unfactored middle sum `1 / {3}_{s,t}! + 1 / {4}_{s,t} + 1 / {5}_{s,t} + 1 / {6}_{s,t}!`
omitting factorials on `{4}_{s,t}` and `{5}_{s,t}`. -/
noncomputable def eulerMidSumLiteral (s t : ℝ) : ℝ :=
  1 / genFibFactorial s t 3 + 1 / genFib s t 4 +
    1 / genFib s t 5 + 1 / genFibFactorial s t 6

/-- Definitional formula for `eulerMidSumLiteral`. -/
theorem eulerMidSumLiteral_def (s t : ℝ) :
    eulerMidSumLiteral s t =
      1 / genFibFactorial s t 3 + 1 / genFib s t 4 +
        1 / genFib s t 5 + 1 / genFibFactorial s t 6 := rfl

private lemma sum_range_seven_deformedEulerTerm_one (s t : ℝ) :
    ∑ k ∈ Finset.range 7, deformedEulerTerm s t 1 k = 2 + 1 / s + eulerMidSumCorr s t := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, deformedEulerTerm_def,
    one_pow, genFibFactorial_zero, genFibFactorial_one, genFibFactorial_two, eulerMidSumCorr_def]
  ring

/-- **General `N`-term remainder bracketing for $\mathrm{e}_{s,t}$:** whenever `0 < s`,
`0 ≤ s ^ 2 + 4 * t`, `1 < genFib s t (N + 2)`, and `genFib s t (N + 2) < genFib s t n` for all
`n > N + 2`, the series for $\mathrm{e}_{s,t}$ converges and satisfies
`S_N + 1 / {N + 1}_{s,t}! < eulerST s t` and
`eulerST s t < S_N + {N + 2}_{s,t} / ({N + 1}_{s,t}! * ({N + 2}_{s,t} - 1))`. -/
theorem eulerST_bounds_of_gt_add_two {s t : ℝ} (hs : 0 < s) (hΔ : 0 ≤ s ^ 2 + 4 * t) (N : ℕ)
    (h1 : 1 < genFib s t (N + 2)) (hgt : ∀ n : ℕ, N + 2 < n → genFib s t (N + 2) < genFib s t n) :
    (∑ k ∈ Finset.range (N + 1), deformedEulerTerm s t 1 k) + 1 / genFibFactorial s t (N + 1) <
        eulerST s t ∧
      eulerST s t <
        (∑ k ∈ Finset.range (N + 1), deformedEulerTerm s t 1 k) +
          genFib s t (N + 2) / (genFibFactorial s t (N + 1) * (genFib s t (N + 2) - 1)) := by
  set c : ℝ := 1 / genFibFactorial s t (N + 1)
  set r : ℝ := (genFib s t (N + 2))⁻¹
  have hc_pos : 0 < c := div_pos one_pos (genFibFactorial_pos_of_disc_nonneg hs hΔ (N + 1))
  have hg_pos : 0 < genFib s t (N + 2) := lt_trans zero_lt_one h1
  have hr_pos : 0 < r := inv_pos.mpr hg_pos
  have hr_lt : r < 1 := inv_lt_one_of_one_lt₀ h1
  have hf_pos : ∀ m : ℕ, 0 < deformedEulerTerm s t 1 m := fun m ↦ by
    rw [deformedEulerTerm_def, one_pow]
    exact div_pos one_pos (genFibFactorial_pos_of_disc_nonneg hs hΔ m)
  have hterm_le : ∀ k : ℕ, deformedEulerTerm s t 1 (k + (N + 1)) ≤ c * r ^ k := by
    intro k
    induction k with
    | zero => simp [c, deformedEulerTerm_def]
    | succ k ih =>
      have hk_eq : deformedEulerTerm s t 1 (k + 1 + (N + 1)) =
          deformedEulerTerm s t 1 (k + (N + 1)) * (genFib s t (k + (N + 2)))⁻¹ := by
        rw [deformedEulerTerm_def, deformedEulerTerm_def, one_pow, one_pow,
          show k + 1 + (N + 1) = (k + (N + 1)) + 1 by omega, genFibFactorial_succ,
          show (k + (N + 1)) + 1 = k + (N + 2) by omega]
        ring
      have hinv_le : (genFib s t (k + (N + 2)))⁻¹ ≤ r := by
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · simp [r]
        · exact inv_anti₀ hg_pos (hgt (k + (N + 2)) (by omega)).le
      rw [hk_eq, pow_succ, ← mul_assoc]
      exact mul_le_mul ih hinv_le (inv_nonneg.mpr (genFib_pos_of_disc_nonneg hs hΔ (by omega)).le)
        (mul_pos hc_pos (pow_pos hr_pos k)).le
  have hterm_lt_two : deformedEulerTerm s t 1 (2 + (N + 1)) < c * r ^ 2 := by
    have h1_eq : deformedEulerTerm s t 1 (1 + (N + 1)) = c * r := by
      rw [deformedEulerTerm_def, one_pow, show 1 + (N + 1) = (N + 1) + 1 by omega,
        genFibFactorial_succ]; dsimp only [c, r]; ring
    have h2_eq : deformedEulerTerm s t 1 (2 + (N + 1)) =
        deformedEulerTerm s t 1 (1 + (N + 1)) * (genFib s t (N + 3))⁻¹ := by
      rw [deformedEulerTerm_def, deformedEulerTerm_def, one_pow, one_pow,
        show 2 + (N + 1) = (1 + (N + 1)) + 1 by omega, genFibFactorial_succ,
        show (1 + (N + 1)) + 1 = N + 3 by omega]
      ring
    rw [h2_eq, h1_eq, sq, ← mul_assoc]
    exact mul_lt_mul_of_pos_left (inv_strictAnti₀ hg_pos (hgt (N + 3) (by omega)))
      (mul_pos hc_pos hr_pos)
  have hgeom : Summable (fun k : ℕ ↦ c * r ^ k) :=
    (summable_geometric_of_lt_one hr_pos.le hr_lt).mul_left c
  have htail_sum : Summable (fun k : ℕ ↦ deformedEulerTerm s t 1 (k + (N + 1))) :=
    .of_nonneg_of_le (fun k ↦ (hf_pos _).le) hterm_le hgeom
  have hfull_sum : Summable (deformedEulerTerm s t 1) :=
    (summable_nat_add_iff (N + 1)).mp htail_sum
  have hsplit : eulerST s t =
      (∑ k ∈ Finset.range (N + 1), deformedEulerTerm s t 1 k) +
        ∑' k : ℕ, deformedEulerTerm s t 1 (k + (N + 1)) := by
    rw [eulerST_def, deformedEuler_def, ← hfull_sum.sum_add_tsum_nat_add (N + 1)]
  rw [hsplit]
  refine ⟨?_, ?_⟩
  · rw [htail_sum.tsum_eq_zero_add, zero_add]
    have hsub : Summable (fun k : ℕ ↦ deformedEulerTerm s t 1 (k + 1 + (N + 1))) :=
      (summable_nat_add_iff 1).mpr htail_sum
    have hpos_tsum : 0 < ∑' k : ℕ, deformedEulerTerm s t 1 (k + 1 + (N + 1)) := by
      rw [hsub.tsum_eq_zero_add]
      exact add_pos_of_pos_of_nonneg (hf_pos _)
        (tsum_nonneg fun k ↦ (hf_pos _).le)
    have h0_eq : deformedEulerTerm s t 1 (N + 1) = 1 / genFibFactorial s t (N + 1) := by
      rw [deformedEulerTerm_def, one_pow]
    linarith
  · have hlt_tsum :
        (∑' k : ℕ, deformedEulerTerm s t 1 (k + (N + 1))) < ∑' k : ℕ, c * r ^ k := by
      rw [← htail_sum.sum_add_tsum_nat_add 3, ← hgeom.sum_add_tsum_nat_add 3]
      have hsum3 : (∑ k ∈ Finset.range 3, deformedEulerTerm s t 1 (k + (N + 1))) <
          ∑ k ∈ Finset.range 3, c * r ^ k := by
        have hle0 := hterm_le 0
        rw [zero_add, pow_zero] at hle0
        have hle1 := hterm_le 1
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero]
        linarith
      have hrest : (∑' k : ℕ, deformedEulerTerm s t 1 (k + 3 + (N + 1))) ≤
          ∑' k : ℕ, c * r ^ (k + 3) :=
        ((summable_nat_add_iff 3).mpr htail_sum).tsum_le_tsum (fun k ↦ hterm_le (k + 3))
          ((summable_nat_add_iff 3).mpr hgeom)
      linarith
    have hgeom_val : (∑' k : ℕ, c * r ^ k) =
        genFib s t (N + 2) / (genFibFactorial s t (N + 1) * (genFib s t (N + 2) - 1)) := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hr_pos.le hr_lt]
      dsimp only [c, r]
      have hf7_ne : genFibFactorial s t (N + 1) ≠ 0 :=
        (genFibFactorial_pos_of_disc_nonneg hs hΔ (N + 1)).ne'
      have hg8_sub : genFib s t (N + 2) - 1 ≠ 0 := by linarith
      field_simp [hf7_ne, hg_pos.ne', hg8_sub]
    linarith

/-- **Analytical bounds for $\mathrm{e}_{s,t}$ (general real parameters):** for `s, t : ℝ` with
`0 < s`, `0 ≤ s ^ 2 + 4 * t`, `1 < {8}_{s,t}`, and `{8}_{s,t} < {n}_{s,t}` for all `n > 8`,
`2 + 1 / s + eulerMidSumCorr s t < 2 + 1 / s + eulerMidSumCorr s t + 1 / {7}_{s,t}! < eulerST s t`
and `eulerST s t < 2 + 1 / s + eulerMidSumCorr s t + {8}_{s,t} / ({7}_{s,t}! * ({8}_{s,t} - 1))`. -/
theorem eulerST_bounds_of_gt_eight {s t : ℝ} (hs : 0 < s) (hΔ : 0 ≤ s ^ 2 + 4 * t)
    (h8 : 1 < genFib s t 8) (hgt : ∀ n : ℕ, 8 < n → genFib s t 8 < genFib s t n) :
    2 + 1 / s + eulerMidSumCorr s t < eulerST s t ∧
      2 + 1 / s + eulerMidSumCorr s t + 1 / genFibFactorial s t 7 < eulerST s t ∧
      eulerST s t <
        2 + 1 / s + eulerMidSumCorr s t +
          genFib s t 8 / (genFibFactorial s t 7 * (genFib s t 8 - 1)) := by
  have h := eulerST_bounds_of_gt_add_two hs hΔ 6 h8 hgt
  rw [sum_range_seven_deformedEulerTerm_one] at h
  have hf7 : 0 < 1 / genFibFactorial s t 7 :=
    div_pos one_pos (genFibFactorial_pos_of_disc_nonneg hs hΔ 7)
  exact ⟨by linarith [h.1], h.1, h.2⟩

private lemma int_gt_add_two_hypotheses {s t : ℤ} (hs : 0 < s) (ht : t ≠ 0)
    (hΔ : 0 ≤ s ^ 2 + 4 * t) {N : ℕ} (hN : 4 ≤ N) :
    1 < genFib (s : ℝ) (t : ℝ) (N + 2) ∧
      ∀ n : ℕ, N + 2 < n → genFib (s : ℝ) (t : ℝ) (N + 2) < genFib (s : ℝ) (t : ℝ) n := by
  rcases eq_or_lt_of_le hΔ with hΔ0 | hΔpos
  · have ht_neg : t ≤ -1 := by
      rcases lt_or_gt_of_ne ht with htn | htp
      · omega
      · nlinarith [sq_nonneg s]
    have hs2 : 2 ≤ s := by nlinarith
    have hΔ_real : (s : ℝ) ^ 2 + 4 * (t : ℝ) = 0 := by exact_mod_cast hΔ0.symm
    have hs_div : (1 : ℝ) ≤ (s : ℝ) / 2 := by
      have : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs2
      linarith
    refine ⟨?_, fun n hn ↦ ?_⟩
    · rw [show N + 2 = (N + 1) + 1 by omega, genFib_parabolic_succ hΔ_real (N + 1)]
      have hp : (1 : ℝ) ≤ ((s : ℝ) / 2) ^ (N + 1) := one_le_pow₀ hs_div
      have hN6 : (6 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : 6 ≤ N + 1 + 1)
      nlinarith
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : n ≠ 0)
      rw [show N + 2 = (N + 1) + 1 by omega, genFib_parabolic_succ hΔ_real (N + 1),
        genFib_parabolic_succ hΔ_real m]
      have hp_pos : (0 : ℝ) < ((s : ℝ) / 2) ^ (N + 1) := pow_pos (by linarith) (N + 1)
      have hp_le : ((s : ℝ) / 2) ^ (N + 1) ≤ ((s : ℝ) / 2) ^ m :=
        pow_le_pow_right₀ hs_div (by omega)
      have hm_gt : ((N + 1 + 1 : ℕ) : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hn
      have h1 : ((N + 1 + 1 : ℕ) : ℝ) * ((s : ℝ) / 2) ^ (N + 1) <
          ((m + 1 : ℕ) : ℝ) * ((s : ℝ) / 2) ^ (N + 1) := mul_lt_mul_of_pos_right hm_gt hp_pos
      have h2 : ((m + 1 : ℕ) : ℝ) * ((s : ℝ) / 2) ^ (N + 1) ≤
          ((m + 1 : ℕ) : ℝ) * ((s : ℝ) / 2) ^ m :=
        mul_le_mul_of_nonneg_left hp_le (by positivity)
      push_cast at h1 h2 ⊢; linarith
  · have hN_int : ((N + 2 : ℕ) : ℤ) < genFib |s| t (N + 2) :=
      lt_genFib_abs_of_six_le hs.ne' ht hΔpos (n := N + 2) (by omega)
    rw [abs_of_pos hs] at hN_int
    refine ⟨?_, fun n hn ↦ ?_⟩
    · have hN_real : ((N + 2 : ℕ) : ℝ) < genFib (s : ℝ) (t : ℝ) (N + 2) := by
        rw [← intCast_genFib]; exact_mod_cast hN_int
      have h6 : (6 : ℝ) ≤ ((N + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 6 ≤ N + 2)
      linarith
    · have hlt_int : genFib |s| t (N + 2) < genFib |s| t n :=
        (strictMonoOn_genFib_abs hs.ne' ht hΔpos).2 (by simp : N + 2 ∈ Set.Ici 2)
          (by simp; omega : n ∈ Set.Ici 2) hn
      rw [abs_of_pos hs] at hlt_int
      rw [← intCast_genFib, ← intCast_genFib]
      exact_mod_cast hlt_int

/-- **Analytical bounds for $\mathrm{e}_{s,t}$ (integer parameters `0 < s`, `t ≠ 0`,
`0 ≤ s ^ 2 + 4 * t`):** covers all hyperbolic integer pairs with `0 < s` as well as parabolic pairs
such as `(2, -1)`. -/
theorem eulerST_bounds_int {s t : ℤ} (hs : 0 < s) (ht : t ≠ 0) (hΔ : 0 ≤ s ^ 2 + 4 * t) :
    2 + 1 / (s : ℝ) + eulerMidSumCorr s t < eulerST s t ∧
      eulerST s t <
        2 + 1 / (s : ℝ) + eulerMidSumCorr s t +
          genFib (s : ℝ) t 8 / (genFibFactorial (s : ℝ) t 7 * (genFib (s : ℝ) t 8 - 1)) := by
  rcases int_gt_add_two_hypotheses hs ht hΔ (N := 6) (by omega) with ⟨h8, hgt⟩
  have hb := eulerST_bounds_of_gt_eight (by exact_mod_cast hs : (0 : ℝ) < s)
    (by exact_mod_cast hΔ : (0 : ℝ) ≤ (s : ℝ) ^ 2 + 4 * (t : ℝ)) h8 hgt
  exact ⟨hb.1, hb.2.2⟩

/-- **Decimal brackets for the Fibonacci-Euler constant $\mathrm{e}_F$:**
`3.70416 < 3.7044871 < eulerFib < 3.7045033`. -/
theorem eulerFib_bounds :
    (3.70416 : ℝ) < eulerFib ∧ (3.7044871 : ℝ) < eulerFib ∧ eulerFib < (3.7045033 : ℝ) := by
  rcases int_gt_add_two_hypotheses (s := 1) (t := 1) (N := 6) (by omega) (by omega) (by omega)
    (by omega) with ⟨h8, hgt⟩
  simp only [Int.cast_one] at h8 hgt
  have hb := eulerST_bounds_of_gt_eight (s := 1) (t := 1) (by norm_num) (by norm_num) h8 hgt
  rw [← eulerFib_def] at hb
  have hval_l : 2 + 1 / (1 : ℝ) + eulerMidSumCorr 1 1 + 1 / genFibFactorial 1 1 7 =
      5779 / 1560 := by
    simp only [eulerMidSumCorr_def, genFibFactorial_succ, genFibFactorial_zero, genFib_add_two,
      genFib_zero, genFib_one]
    norm_num
  have hval_u : 2 + 1 / (1 : ℝ) + eulerMidSumCorr 1 1 +
      genFib 1 1 8 / (genFibFactorial 1 1 7 * (genFib 1 1 8 - 1)) = 231161 / 62400 := by
    simp only [eulerMidSumCorr_def, genFibFactorial_succ, genFibFactorial_zero, genFib_add_two,
      genFib_zero, genFib_one]
    norm_num
  rw [hval_l] at hb
  rw [hval_u] at hb
  exact ⟨by linarith [hb.2.1], by linarith [hb.2.1], by linarith [hb.2.2]⟩

/-- **Decimal brackets for the Pell-Euler constant $\mathrm{e}_P$:**
`2.6086247947 < 2.6086248190 < eulerPell < 2.6086248191`. -/
theorem eulerPell_bounds :
    (2.6086247947 : ℝ) < eulerPell ∧ (2.6086248190 : ℝ) < eulerPell ∧
      eulerPell < (2.6086248191 : ℝ) := by
  rcases int_gt_add_two_hypotheses (s := 2) (t := 1) (N := 6) (by omega) (by omega) (by omega)
    (by omega) with ⟨h8, hgt⟩
  simp only [Int.cast_ofNat, Int.cast_one] at h8 hgt
  have hb := eulerST_bounds_of_gt_eight (s := 2) (t := 1) (by norm_num) (by norm_num) h8 hgt
  rw [← eulerPell_def] at hb
  have hval_l : (2.6086248190 : ℝ) <
      2 + 1 / (2 : ℝ) + eulerMidSumCorr 2 1 + 1 / genFibFactorial 2 1 7 := by
    simp only [eulerMidSumCorr_def, genFibFactorial_succ, genFibFactorial_zero, genFib_add_two,
      genFib_zero, genFib_one]
    norm_num
  have hval_u : 2 + 1 / (2 : ℝ) + eulerMidSumCorr 2 1 +
      genFib 2 1 8 / (genFibFactorial 2 1 7 * (genFib 2 1 8 - 1)) < (2.6086248191 : ℝ) := by
    simp only [eulerMidSumCorr_def, genFibFactorial_succ, genFibFactorial_zero, genFib_add_two,
      genFib_zero, genFib_one]
    norm_num
  exact ⟨by linarith [hb.2.1], by linarith [hb.2.1], by linarith [hb.2.2]⟩

/-- **Decimal brackets for the Jacobsthal-Euler constant $\mathrm{e}_J$:**
`3.406355917 < 3.406355989 < eulerJacobsthal < 3.406355998`. -/
theorem eulerJacobsthal_bounds :
    (3.406355917 : ℝ) < eulerJacobsthal ∧ (3.406355989 : ℝ) < eulerJacobsthal ∧
      eulerJacobsthal < (3.406355998 : ℝ) := by
  rcases int_gt_add_two_hypotheses (s := 1) (t := 2) (N := 7) (by omega) (by omega) (by omega)
    (by omega) with ⟨h9, hgt9⟩
  simp only [Int.cast_one, Int.cast_ofNat] at h9 hgt9
  have hb := eulerST_bounds_of_gt_add_two (s := 1) (t := 2) (by norm_num) (by norm_num) 7 h9 hgt9
  rw [← eulerJacobsthal_def] at hb
  have hval_l : (3.406355989 : ℝ) <
      (∑ k ∈ Finset.range 8, deformedEulerTerm 1 2 1 k) + 1 / genFibFactorial 1 2 8 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, deformedEulerTerm_def, one_pow,
      genFibFactorial_succ, genFibFactorial_zero, genFib_add_two, genFib_zero, genFib_one]
    norm_num
  have hval_u : (∑ k ∈ Finset.range 8, deformedEulerTerm 1 2 1 k) +
      genFib 1 2 9 / (genFibFactorial 1 2 8 * (genFib 1 2 9 - 1)) < (3.406355998 : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, deformedEulerTerm_def, one_pow,
      genFibFactorial_succ, genFibFactorial_zero, genFib_add_two, genFib_zero, genFib_one]
    norm_num
  exact ⟨by linarith [hb.1], by linarith [hb.1], by linarith [hb.2]⟩

/-- **Decimal brackets for the Mersenne-Euler constant $\mathrm{e}_M$:**
`2.3842310161 < 2.3842310290 < eulerMersenne < 2.3842310291`. -/
theorem eulerMersenne_bounds :
    (2.3842310161 : ℝ) < eulerMersenne ∧ (2.3842310290 : ℝ) < eulerMersenne ∧
      eulerMersenne < (2.3842310291 : ℝ) := by
  rcases int_gt_add_two_hypotheses (s := 3) (t := -2) (N := 7) (by omega) (by omega) (by omega)
    (by omega) with ⟨h9, hgt9⟩
  simp only [Int.cast_ofNat, Int.cast_neg] at h9 hgt9
  have hb := eulerST_bounds_of_gt_add_two (s := 3) (t := -2) (by norm_num) (by norm_num) 7 h9 hgt9
  rw [← eulerMersenne_def] at hb
  have hval_l : (2.3842310290 : ℝ) <
      (∑ k ∈ Finset.range 8, deformedEulerTerm 3 (-2) 1 k) + 1 / genFibFactorial 3 (-2) 8 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, deformedEulerTerm_def, one_pow,
      genFibFactorial_succ, genFibFactorial_zero, genFib_add_two, genFib_zero, genFib_one]
    norm_num
  have hval_u : (∑ k ∈ Finset.range 8, deformedEulerTerm 3 (-2) 1 k) +
      genFib 3 (-2) 9 / (genFibFactorial 3 (-2) 8 * (genFib 3 (-2) 9 - 1)) <
        (2.3842310291 : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, deformedEulerTerm_def, one_pow,
      genFibFactorial_succ, genFibFactorial_zero, genFib_add_two, genFib_zero, genFib_one]
    norm_num
  exact ⟨by linarith [hb.1], by linarith [hb.1], by linarith [hb.2]⟩

/-- **Counterexample to the unfactored middle sum and missing `{8}_{s,t}` remainder factor on
Fibonacci `(s, t) = (1, 1)`:** both `2 + 1 + eulerMidSumLiteral 1 1 < eulerFib` (`4.0375 < e_F`)
and the upper bound without the `{8}_{1,1}` numerator factor (`e_F < 3.70418269...`) are false. -/
theorem counterexample_theorem3_fib :
    (1 : ℤ) ≠ 0 ∧ 0 < (1 : ℤ) ∧ 1 < phiST 1 1 ∧
      (qRatio 1 1, (1 : ℝ)) ∈ paramSetE11Star 1 1 ∧
      ¬ (2 + 1 / (1 : ℝ) + eulerMidSumLiteral 1 1 < eulerFib) ∧
      ¬ (eulerFib <
          2 + 1 / (1 : ℝ) + eulerMidSumCorr 1 1 +
            (1 / genFibFactorial 1 1 7) * (1 / (genFib 1 1 8 - 1))) := by
  rcases mem_paramSetE11Star_one_one with ⟨hmem, _⟩
  have hφ : 1 < phiST 1 1 := (one_lt_abs_phiST_of_mem_paramSetE11Star hmem).1
  rcases eulerFib_bounds with ⟨_, hfib_lo, hfib_hi⟩
  have hlit : 2 + 1 / (1 : ℝ) + eulerMidSumLiteral 1 1 = 323 / 80 := by
    simp only [eulerMidSumLiteral_def, genFibFactorial_succ, genFibFactorial_zero, genFib_add_two,
      genFib_zero, genFib_one]
    norm_num
  have hbad_hi : 2 + 1 / (1 : ℝ) + eulerMidSumCorr 1 1 +
      (1 / genFibFactorial 1 1 7) * (1 / (genFib 1 1 8 - 1)) = 231141 / 62400 := by
    simp only [eulerMidSumCorr_def, genFibFactorial_succ, genFibFactorial_zero, genFib_add_two,
      genFib_zero, genFib_one]
    norm_num
  refine ⟨by decide, by decide, hφ, hmem, ?_, ?_⟩
  · rw [hlit]; linarith
  · rw [hbad_hi]; linarith

/-- **Counterexample to the four stated decimal upper bounds:** none of `eulerFib < 3.70418`,
`eulerPell < 2.6086247948`, `eulerJacobsthal < 3.406355918`, or
`eulerMersenne < 2.3842310162` holds. -/
theorem counterexample_decimal_upper_bounds :
    ¬ (eulerFib < (3.70418 : ℝ)) ∧
      ¬ (eulerPell < (2.6086247948 : ℝ)) ∧
      ¬ (eulerJacobsthal < (3.406355918 : ℝ)) ∧
      ¬ (eulerMersenne < (2.3842310162 : ℝ)) :=
  ⟨by linarith [eulerFib_bounds.2.1],
   by linarith [eulerPell_bounds.2.1],
   by linarith [eulerJacobsthal_bounds.2.1],
   by linarith [eulerMersenne_bounds.2.1]⟩

/-- **Counterexample to omitting `0 < s` alongside `1 < phiST s t`:** at `(s, t) = (-1, 3)`, one
has `s, t ∈ ℤ \ {0}`, `0 < (-1) ^ 2 + 4 * 3`, and `1 < phiST (-1) 3`, yet `genFib (-1) 3 8 < 0`
and even the repaired lower bound `2 + 1 / s + eulerMidSumCorr s t < eulerST s t` fails. -/
theorem counterexample_theorem3_neg_s :
    (-1 : ℤ) ≠ 0 ∧ (3 : ℤ) ≠ 0 ∧ 0 < (-1 : ℝ) ^ 2 + 4 * 3 ∧ 1 < phiST (-1) 3 ∧
      genFib (-1 : ℝ) 3 8 < 0 ∧
      ¬ (2 + 1 / (-1 : ℝ) + eulerMidSumCorr (-1) 3 < eulerST (-1) 3) := by
  have hφ : 1 < phiST (-1) 3 := by
    rw [phiST_def]
    have h13 : (3 : ℝ) < Real.sqrt (13 : ℝ) := by
      conv_lhs => rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    norm_num; linarith
  have hg8 : genFib (-1 : ℝ) 3 8 = -217 := by
    simp only [genFib_add_two, genFib_zero, genFib_one]; norm_num
  have hΔ : (0 : ℝ) < (-1 : ℝ) ^ 2 + 4 * 3 := by norm_num
  have hmax : (1 : ℝ) < max |phiST (-1) 3| |phiPrimeST (-1) 3| :=
    lt_of_lt_of_le hφ (le_trans (le_abs_self _) (le_max_left _ _))
  have hsum_abs := (summable_abs_deformedEulerTerm_of_lt_max (by norm_num) (by norm_num) hΔ
    (by rwa [abs_one])).1
  have hsum : Summable (deformedEulerTerm (-1) 3 1) := hsum_abs.of_abs
  have hsplit : eulerST (-1) 3 =
      2 + 1 / (-1 : ℝ) + eulerMidSumCorr (-1) 3 +
        ∑' k : ℕ, deformedEulerTerm (-1) 3 1 (k + 7) := by
    rw [eulerST_def, deformedEuler_def, ← hsum.sum_add_tsum_nat_add 7,
      sum_range_seven_deformedEulerTerm_one]
  rcases int_gt_add_two_hypotheses (s := 1) (t := 3) (N := 6) (by omega) (by omega) (by omega)
    (by omega) with ⟨h8_p, hgt_p⟩
  simp only [Int.cast_one, Int.cast_ofNat] at h8_p hgt_p
  have hsum_pos_abs := (summable_abs_deformedEulerTerm_of_lt_max (s := 1) (t := 3) (u := 1)
    (by norm_num) (by norm_num) (by norm_num) (by
      rw [abs_one, ← phiST_abs_eq_max 1 3, abs_of_pos (by norm_num), phiST_def]
      have h13 : (1 : ℝ) < Real.sqrt (13 : ℝ) := by
        conv_lhs => rw [← Real.sqrt_one]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      norm_num; linarith)).1
  have hsum_pos : Summable (deformedEulerTerm 1 3 1) := hsum_pos_abs.of_abs
  have htail_pos := eulerST_bounds_of_gt_eight (s := 1) (t := 3) (by norm_num) (by norm_num)
    h8_p hgt_p
  have hsplit_pos : eulerST 1 3 =
      2 + 1 / (1 : ℝ) + eulerMidSumCorr 1 3 +
        ∑' k : ℕ, deformedEulerTerm 1 3 1 (k + 7) := by
    rw [eulerST_def, deformedEuler_def, ← hsum_pos.sum_add_tsum_nat_add 7,
      sum_range_seven_deformedEulerTerm_one]
  have habs_eq : ∀ n : ℕ, |deformedEulerTerm (-1) 3 1 n| = deformedEulerTerm 1 3 1 n := fun n ↦ by
    rw [abs_deformedEulerTerm_of_disc_nonneg hΔ.le, abs_neg, abs_one, deformedEulerTerm_def,
      one_pow]
  have htail8_le : (∑' k : ℕ, deformedEulerTerm (-1) 3 1 (k + 8)) ≤
      ∑' k : ℕ, deformedEulerTerm 1 3 1 (k + 8) := by
    refine ((summable_nat_add_iff 8).mpr hsum).tsum_le_tsum (fun k ↦ ?_)
      ((summable_nat_add_iff 8).mpr hsum_pos)
    rw [← habs_eq]; exact le_abs_self _
  have h7_pos : (∑' k : ℕ, deformedEulerTerm 1 3 1 (k + 7)) =
      1 / genFibFactorial 1 3 7 + ∑' k : ℕ, deformedEulerTerm 1 3 1 (k + 8) := by
    rw [((summable_nat_add_iff 7).mpr hsum_pos).tsum_eq_zero_add, zero_add,
      deformedEulerTerm_def, one_pow]
  have h7_neg : (∑' k : ℕ, deformedEulerTerm (-1) 3 1 (k + 7)) =
      1 / genFibFactorial (-1) 3 7 + ∑' k : ℕ, deformedEulerTerm (-1) 3 1 (k + 8) := by
    rw [((summable_nat_add_iff 7).mpr hsum).tsum_eq_zero_add, zero_add,
      deformedEulerTerm_def, one_pow]
  have htail8_bound : (∑' k : ℕ, deformedEulerTerm 1 3 1 (k + 8)) < 1 / genFibFactorial 1 3 7 := by
    have hupper := htail_pos.2.2
    rw [hsplit_pos, h7_pos] at hupper
    have hg8_p : genFib (1 : ℝ) 3 8 = 217 := by
      simp only [genFib_add_two, genFib_zero, genFib_one]; norm_num
    have hf7_p : 0 < genFibFactorial (1 : ℝ) 3 7 :=
      genFibFactorial_pos_of_disc_nonneg (by norm_num) (by norm_num) 7
    rw [hg8_p] at hupper
    have hfrac : (217 : ℝ) / (genFibFactorial 1 3 7 * (217 - 1)) <
        1 / genFibFactorial 1 3 7 + 1 / genFibFactorial 1 3 7 := by
      rw [show (217 : ℝ) / (genFibFactorial 1 3 7 * (217 - 1)) =
        (217 / 216) * (1 / genFibFactorial 1 3 7) by ring]
      nlinarith [div_pos one_pos hf7_p]
    linarith
  have hf7_sign : 1 / genFibFactorial (-1 : ℝ) 3 7 = -(1 / genFibFactorial 1 3 7) := by
    have hneg := genFibFactorial_neg_left (1 : ℝ) 3 7
    rw [show (7 : ℕ).choose 2 = 21 by decide, Odd.neg_one_pow (by decide), neg_one_mul] at hneg
    rw [hneg, div_neg]
  refine ⟨by decide, by decide, hΔ, hφ, by linarith, ?_⟩
  rw [hsplit, h7_neg, hf7_sign]
  linarith

/-- **Explicit parabolic non-monotonicity witness at `a = 1 / 16`:** `0 < 1 / 16`, yet
`n ↦ |{n}_{2 * √(1 / 16), -(1 / 16)}|` is not strictly increasing on `ℕ`. -/
theorem counterexample_parabolic_strictMono_one_sixteenth :
    (0 : ℝ) < 1 / 16 ∧
      ¬ StrictMono (fun n : ℕ ↦ |genFib (2 * Real.sqrt (1 / 16)) (-(1 / 16)) n|) := by
  refine ⟨by norm_num, fun hsm ↦ ?_⟩
  have ha := (strictMono_abs_genFib_parabolic_iff (by norm_num : (0 : ℝ) < 1 / 16)).mp hsm
  linarith

end EulerSTEstimates

end Papers.arxiv_2406_15930
