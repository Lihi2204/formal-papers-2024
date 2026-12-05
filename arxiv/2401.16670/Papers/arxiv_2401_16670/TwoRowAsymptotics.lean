module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pat Devlin, Paulina Trifonova,
   "Combinatorial games played randomly: Chomp and nim", arXiv:2401.16670,
   https://arxiv.org/abs/2401.16670. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Young.YoungDiagram
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Order.Filter.Defs
public import Papers.arxiv_2401_16670.TwoRowFormula

import PaperLib.Analysis.SpecialFunctions.CentralBinom
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Random Chomp on Two-Rowed Boards: Sequence Growth, Asymptotic Bounds, and Conjectures

This module formalizes the growth inequalities for the recurrence sequences `α_k` and `β_k`,
central-binomial square-root bounds, explicit upper and lower bounds on the first-player win
probability `P(n, k)` for boards with at most two rows, and the general multi-row win-probability
conjectures together with their proofs for boards with at most two rows. Every result is proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2401_16670.alphaSeq_pos_and_neg_betaSeq`,
  `Papers.arxiv_2401_16670.alphaSeq_bounds`: mutual sign/comparison inequalities
  `0 < α_k ≤ -β_k ≤ (k - 1) α_k` (`k ≥ 2`) and factorial-exponential growth bounds
  `4^(k-1) ((k-1)!)^2 ≤ α_k ≤ k 4^(k-1) ((k-1)!)^2` (`k ≥ 1`).
- `Papers.arxiv_2401_16670.centralBinom_ratio_bounds`: Wallis/central-binomial bounds
  `√k ≤ 4^(k-1) ((k-1)!)^2 / (2(k-1))! ≤ 2 √k` for `k ≥ 2`.
- `Papers.arxiv_2401_16670.twoRowWinProb_le_half`,
  `Papers.arxiv_2401_16670.twoRowWinProb_lt_half`,
  `Papers.arxiv_2401_16670.twoRowWinProb_le_asymptotic`,
  `Papers.arxiv_2401_16670.twoRowWinProb_ge_asymptotic`,
  `Papers.arxiv_2401_16670.twoRowWinProb_two_one_counterexample`: non-empty two-row upper bound
  `P(n, k) ≤ 1 / 2`, strict inequality `P(n, k) < 1 / 2` for `n ≥ k ≥ 1` with `(n, k) ≠ (1, 1)`,
  asymptotic upper and lower bounds on `P(n, k)`, and the `k = 1, n = 2` counterexample witness.
- `Papers.arxiv_2401_16670.hasTwoRowsAndTwoCols`,
  `Papers.arxiv_2401_16670.randomChompLtHalfConjecture`,
  `Papers.arxiv_2401_16670.randomChompAsymptoticLtHalfConjecture`,
  `Papers.arxiv_2401_16670.randomChompAsymptoticLtHalfConjecture_imp_ltHalf`,
  `Papers.arxiv_2401_16670.twoRow_randomChompLtHalf`,
  `Papers.arxiv_2401_16670.twoRow_randomChompAsymptoticLtHalf`: the multi-row random Chomp
  conjectures, their logical implication, and complete proofs restricted to boards with at most
  two rows.

## Source correspondence

- `RandomChomp.tex` (`arXiv:2401.16670v1`, 2024-01-29):
  - Theorem `\ref{chomp:corollary}` (`RandomChomp.tex:154-173`, proof `L379-425`):
    `alphaSeq_pos_and_neg_betaSeq`, `alphaSeq_bounds`, `centralBinom_ratio_bounds`,
    `twoRowWinProb_le_half`, `twoRowWinProb_lt_half`, `twoRowWinProb_le_asymptotic`,
    `twoRowWinProb_ge_asymptotic`.
  - Unnumbered Conjectures 1 & 2 and two-row verification (`RandomChomp.tex:177-186`):
    `hasTwoRowsAndTwoCols`, `randomChompLtHalfConjecture`,
    `randomChompAsymptoticLtHalfConjecture`,
    `randomChompAsymptoticLtHalfConjecture_imp_ltHalf`,
    `twoRow_randomChompLtHalf`, `twoRow_randomChompAsymptoticLtHalf`.

## Formalization Notes

- In Theorem `\ref{chomp:corollary}` (`RandomChomp.tex:165-168`), the asymptotic upper bound
  `P(n, k) ≤ 1/2 - ((n + 1 - k) √k) / ((n + k)(n + k - 1)(n + k - 2))` is stated for all
  `n ≥ k ≥ 1` with `(n, k) ≠ (1, 1)`, whereas its proof (`RandomChomp.tex:409-424`) uses
  `-β_k ≤ (k - 1) α_k` (which holds only for `k ≥ 2`; at `k = 1`, `-β_1 = 1 > 0 = (1 - 1) α_1`).
  At `(n, k) = (2, 1)`, `P(2, 1) = 1 / 3` while the stated upper bound evaluates to `1 / 6`
  (`twoRowWinProb_two_one_counterexample`). The strict inequality `P(n, k) < 1 / 2` and the
  asymptotic lower bound hold for all `n ≥ k ≥ 1` with `(n, k) ≠ (1, 1)` (`twoRowWinProb_lt_half`,
  `twoRowWinProb_ge_asymptotic`), while the asymptotic upper bound holds for all `n ≥ k ≥ 2`
  (`twoRowWinProb_le_asymptotic`), and for `k = 1, n ≥ 2` one has the exact closed form
  `P(n, 1) = 1 / 2 - 1 / (n (n + 1))` (`twoRowWinProb_one_right`).
- In the proof of Theorem `\ref{chomp:corollary}` (`RandomChomp.tex:389`),
  `-β_{k+1} + (k^2 + k) β_k` is a typo for `-β_{k+1} + (k^2 - k) β_k`, and in
  `RandomChomp.tex:401`, `4(k + 1)k α_k - (k - 1) α_k ≤ α_{k+1}` misprints
  `(4k^2 + k) α_k - (k - 1) α_k` (at `k = 2`, `92 > 68 = α_3`). Both steps are repaired in
  `alphaSeq_pos_and_neg_betaSeq` and `alphaSeq_bounds`.
-/

public section

namespace Papers.arxiv_2401_16670

open Filter

section SequenceBounds

/-- For all `k ≥ 2`, the recurrence sequences satisfy `0 < α_k ≤ -β_k ≤ (k - 1) α_k`. -/
theorem alphaSeq_pos_and_neg_betaSeq {k : ℕ} (hk : 2 ≤ k) :
    0 < alphaSeq k ∧ alphaSeq k ≤ -betaSeq k ∧ -betaSeq k ≤ ((k : ℤ) - 1) * alphaSeq k := by
  induction k, hk using Nat.le_induction with
  | base =>
    have ha2 : alphaSeq 2 = 4 := congrArg Prod.fst alphaSeq_betaSeq_table1.2.1
    have hb2 : betaSeq 2 = -4 := congrArg Prod.snd alphaSeq_betaSeq_table1.2.1
    rw [ha2, hb2]
    norm_num
  | succ m hm ih =>
    obtain ⟨ha, hab, hba⟩ := ih
    have hm1 : 1 ≤ m := by omega
    have hm_int : (2 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
    rw [alphaSeq_succ hm1, betaSeq_succ hm1]
    have hpos : 0 < (4 * (m : ℤ) ^ 2 + m) * alphaSeq m + betaSeq m := by
      have hstep : (4 * (m : ℤ) ^ 2 + 1) * alphaSeq m ≤
          (4 * (m : ℤ) ^ 2 + m) * alphaSeq m + betaSeq m := by
        linarith
      have hsq : 0 < 4 * (m : ℤ) ^ 2 + 1 := by nlinarith
      exact lt_of_lt_of_le (mul_pos hsq ha) hstep
    have hmid : (4 * (m : ℤ) ^ 2 + m) * alphaSeq m + betaSeq m ≤
        -(-((m : ℤ) * (m + 1)) * alphaSeq m + (4 * (m : ℤ) ^ 2 - m - 1) * betaSeq m) := by
      have hdiff :
          -(-((m : ℤ) * (m + 1)) * alphaSeq m + (4 * (m : ℤ) ^ 2 - m - 1) * betaSeq m) -
            ((4 * (m : ℤ) ^ 2 + m) * alphaSeq m + betaSeq m) =
          3 * (m : ℤ) ^ 2 * (-betaSeq m - alphaSeq m) +
            ((m : ℤ) ^ 2 - m) * (-betaSeq m) := by
        ring
      have hnb_pos : 0 < -betaSeq m := lt_of_lt_of_le ha hab
      have hterm1 : 0 ≤ 3 * (m : ℤ) ^ 2 * (-betaSeq m - alphaSeq m) :=
        mul_nonneg (by positivity) (by linarith)
      have hterm2 : 0 ≤ ((m : ℤ) ^ 2 - m) * (-betaSeq m) :=
        mul_nonneg (by nlinarith) hnb_pos.le
      linarith
    have hhi :
        -(-((m : ℤ) * (m + 1)) * alphaSeq m + (4 * (m : ℤ) ^ 2 - m - 1) * betaSeq m) ≤
          (((m + 1 : ℕ) : ℤ) - 1) * ((4 * (m : ℤ) ^ 2 + m) * alphaSeq m + betaSeq m) := by
      push_cast
      have hnb_pos : 0 < -betaSeq m := lt_of_lt_of_le ha hab
      have h4m : 0 ≤ 4 * (m : ℤ) ^ 2 * (((m : ℤ) - 1) * alphaSeq m - (-betaSeq m)) :=
        mul_nonneg (by positivity) (by linarith)
      have hrem : 0 < (m : ℤ) * (4 * (m : ℤ) - 1) * alphaSeq m + (-betaSeq m) := by
        have h1 : 0 < (m : ℤ) * (4 * (m : ℤ) - 1) := by nlinarith
        linarith [mul_pos h1 ha]
      linarith
    exact ⟨hpos, hmid, hhi⟩

private theorem alphaSeq_pos {k : ℕ} (hk : 1 ≤ k) : 0 < alphaSeq k := by
  rcases eq_or_lt_of_le hk with rfl | hlt
  · simp
  · exact (alphaSeq_pos_and_neg_betaSeq hlt).1

private theorem betaSeq_neg {k : ℕ} (hk : 1 ≤ k) : betaSeq k < 0 := by
  rcases eq_or_lt_of_le hk with rfl | hlt
  · simp
  · have h := alphaSeq_pos_and_neg_betaSeq hlt
    linarith

/-- Factorial-exponential bounds `4^(k-1) ((k-1)!)^2 ≤ α_k ≤ k 4^(k-1) ((k-1)!)^2` for `k ≥ 1`. -/
theorem alphaSeq_bounds {k : ℕ} (hk : 1 ≤ k) :
    (4 : ℤ) ^ (k - 1) * ((k - 1).factorial : ℤ) ^ 2 ≤ alphaSeq k ∧
      alphaSeq k ≤ (k : ℤ) * 4 ^ (k - 1) * ((k - 1).factorial : ℤ) ^ 2 := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    obtain ⟨ih_lo, ih_hi⟩ := ih
    simp only [Nat.add_sub_cancel]
    have hstep_lo : 4 * (m : ℤ) ^ 2 * alphaSeq m ≤ alphaSeq (m + 1) := by
      rcases eq_or_lt_of_le hm with rfl | hm2
      · have ha2 : alphaSeq 2 = 4 := congrArg Prod.fst alphaSeq_betaSeq_table1.2.1
        change 4 * (1 : ℤ) ^ 2 * alphaSeq 1 ≤ alphaSeq 2
        rw [ha2, alphaSeq_one]
        norm_num
      · have h := alphaSeq_pos_and_neg_betaSeq hm2
        rw [alphaSeq_succ hm]
        have h1 : (4 * (m : ℤ) ^ 2 + 1) * alphaSeq m ≤
            (4 * (m : ℤ) ^ 2 + m) * alphaSeq m + betaSeq m := by
          linarith [h.2.2]
        linarith [h.1]
    have hstep_hi : alphaSeq (m + 1) ≤ 4 * ((m : ℤ) + 1) * (m : ℤ) * alphaSeq m := by
      rw [alphaSeq_succ hm]
      have ha : 0 < alphaSeq m := alphaSeq_pos hm
      have hb : betaSeq m < 0 := betaSeq_neg hm
      have hm_nonneg : (0 : ℤ) ≤ m := Nat.cast_nonneg m
      nlinarith
    have hfac : (m.factorial : ℤ) = (m : ℤ) * ((m - 1).factorial : ℤ) := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hm
      simp [Nat.factorial_succ, mul_comm]
    have hpow : (4 : ℤ) ^ m = 4 * (4 : ℤ) ^ (m - 1) := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hm
      simp [pow_succ']
    constructor
    · calc
        (4 : ℤ) ^ m * (m.factorial : ℤ) ^ 2
            = 4 * (m : ℤ) ^ 2 * ((4 : ℤ) ^ (m - 1) * ((m - 1).factorial : ℤ) ^ 2) := by
              rw [hfac, hpow]; ring
        _ ≤ 4 * (m : ℤ) ^ 2 * alphaSeq m :=
              mul_le_mul_of_nonneg_left ih_lo (by positivity)
        _ ≤ alphaSeq (m + 1) := hstep_lo
    · calc
        alphaSeq (m + 1)
            ≤ 4 * ((m : ℤ) + 1) * (m : ℤ) * alphaSeq m := hstep_hi
        _ ≤ 4 * ((m : ℤ) + 1) * (m : ℤ) *
              ((m : ℤ) * 4 ^ (m - 1) * ((m - 1).factorial : ℤ) ^ 2) :=
              mul_le_mul_of_nonneg_left ih_hi (by positivity)
        _ = ((m + 1 : ℕ) : ℤ) * 4 ^ m * (m.factorial : ℤ) ^ 2 := by
              push_cast; rw [hfac, hpow]; ring

end SequenceBounds

section CentralBinomBounds

private theorem inv_centralBinomHalf_eq_ratio (m : ℕ) :
    ((4 : ℝ) ^ m * ((m.factorial : ℝ) ^ 2)) / (((2 * m).factorial : ℝ)) =
      1 / Real.centralBinomHalf m := by
  have hcb_nat : Nat.centralBinom m * (m.factorial * m.factorial) = (2 * m).factorial := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul, ← mul_assoc,
      Nat.add_choose_mul_factorial_mul_factorial]
  have hcb : (Nat.centralBinom m : ℝ) * ((m.factorial : ℝ) ^ 2) = ((2 * m).factorial : ℝ) := by
    have h := congr_arg (Nat.cast : ℕ → ℝ) hcb_nat
    push_cast at h
    simpa [sq] using h
  have hfac_ne : ((m.factorial : ℝ) ^ 2) ≠ 0 :=
    pow_ne_zero 2 (Nat.cast_ne_zero.mpr m.factorial_ne_zero)
  have hcb_ne : (Nat.centralBinom m : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.centralBinom_ne_zero m)
  rw [← hcb, Real.centralBinomHalf_def]
  field_simp [hfac_ne, hcb_ne]

/-- Square-root bounds on the reciprocal central binomial ratio for `k ≥ 2`. -/
theorem centralBinom_ratio_bounds {k : ℕ} (hk : 2 ≤ k) :
    Real.sqrt (k : ℝ) ≤
      ((4 : ℝ) ^ (k - 1) * (((k - 1).factorial : ℝ) ^ 2)) / (((2 * (k - 1)).factorial : ℝ)) ∧
    ((4 : ℝ) ^ (k - 1) * (((k - 1).factorial : ℝ) ^ 2)) / (((2 * (k - 1)).factorial : ℝ)) ≤
      2 * Real.sqrt (k : ℝ) := by
  rw [inv_centralBinomHalf_eq_ratio (k - 1)]
  have hm : 1 ≤ k - 1 := by omega
  have hpos : 0 < Real.centralBinomHalf (k - 1) := Real.centralBinomHalf_pos (k - 1)
  constructor
  · have hwallis := Real.centralBinomHalf_le_inv_sqrt (k - 1)
    have hsqrt_pos : 0 < Real.sqrt (2 * ((k - 1 : ℕ) : ℝ) + 1) :=
      Real.sqrt_pos.mpr (by positivity)
    have hinv : Real.sqrt (2 * ((k - 1 : ℕ) : ℝ) + 1) ≤ 1 / Real.centralBinomHalf (k - 1) := by
      rw [le_div_iff₀ hpos, mul_comm]
      exact (le_div_iff₀ hsqrt_pos).mp hwallis
    refine le_trans (Real.sqrt_le_sqrt ?_) hinv
    have hk_nat : k ≤ 2 * (k - 1) + 1 := by omega
    exact_mod_cast hk_nat
  · have hwallis := Real.inv_two_mul_sqrt_le_centralBinomHalf hm
    have hsqrt_pos : 0 < 2 * Real.sqrt ((k - 1 : ℕ) : ℝ) := by
      have : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hm
      positivity
    have hinv : 1 / Real.centralBinomHalf (k - 1) ≤ 2 * Real.sqrt ((k - 1 : ℕ) : ℝ) := by
      rw [div_le_iff₀ hpos, mul_comm]
      exact (div_le_iff₀ hsqrt_pos).mp hwallis
    refine hinv.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) zero_le_two)
    exact_mod_cast Nat.sub_le k 1

private theorem sqrt_le_alphaSeq_div_factorial {k : ℕ} (hk : 2 ≤ k) :
    Real.sqrt (k : ℝ) ≤ (alphaSeq k : ℝ) / ((2 * (k - 1)).factorial : ℝ) := by
  have hlo : (4 : ℝ) ^ (k - 1) * (((k - 1).factorial : ℝ) ^ 2) ≤ (alphaSeq k : ℝ) := by
    exact_mod_cast (alphaSeq_bounds (by omega : 1 ≤ k)).1
  have hfac_pos : (0 : ℝ) < ((2 * (k - 1)).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  exact (centralBinom_ratio_bounds hk).1.trans (div_le_div_of_nonneg_right hlo hfac_pos.le)

private theorem mul_sqrt_eq_rpow_three_halves {x : ℝ} (hx : 0 < x) :
    x * Real.sqrt x = x ^ ((3 : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num,
    Real.rpow_add hx 1 (1 / 2), Real.rpow_one]

private theorem alphaSeq_div_factorial_le_rpow {k : ℕ} (hk : 2 ≤ k) :
    (alphaSeq k : ℝ) / ((2 * (k - 1)).factorial : ℝ) ≤ 2 * (k : ℝ) ^ ((3 : ℝ) / 2) := by
  have hhi : (alphaSeq k : ℝ) ≤
      (k : ℝ) * ((4 : ℝ) ^ (k - 1) * (((k - 1).factorial : ℝ) ^ 2)) := by
    have h := (alphaSeq_bounds (by omega : 1 ≤ k)).2
    have h_cast : (alphaSeq k : ℝ) ≤
        (k : ℝ) * (4 : ℝ) ^ (k - 1) * (((k - 1).factorial : ℝ) ^ 2) := by exact_mod_cast h
    linarith
  have hfac_pos : (0 : ℝ) < ((2 * (k - 1)).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  calc
    (alphaSeq k : ℝ) / ((2 * (k - 1)).factorial : ℝ)
        ≤ ((k : ℝ) * ((4 : ℝ) ^ (k - 1) * (((k - 1).factorial : ℝ) ^ 2))) /
            ((2 * (k - 1)).factorial : ℝ) :=
          div_le_div_of_nonneg_right hhi hfac_pos.le
    _ = (k : ℝ) *
          (((4 : ℝ) ^ (k - 1) * (((k - 1).factorial : ℝ) ^ 2)) /
            ((2 * (k - 1)).factorial : ℝ)) := mul_div_assoc _ _ _
    _ ≤ (k : ℝ) * (2 * Real.sqrt (k : ℝ)) :=
          mul_le_mul_of_nonneg_left (centralBinom_ratio_bounds hk).2 hk_pos.le
    _ = 2 * ((k : ℝ) * Real.sqrt (k : ℝ)) := by ring
    _ = 2 * (k : ℝ) ^ ((3 : ℝ) / 2) := by rw [mul_sqrt_eq_rpow_three_halves hk_pos]

end CentralBinomBounds

section WinProbBounds

private theorem three_le_add_of_ne_one_one {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (hne : (n, k) ≠ (1, 1)) : 3 ≤ n + k := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · rcases eq_or_lt_of_le hkn with h1 | hn2
    · subst h1
      exact absurd rfl hne
    · omega
  · omega

private theorem cubic_denom_pos {n k : ℕ} (h3 : 3 ≤ n + k) :
    0 < ((n : ℝ) + k) * ((n : ℝ) + k - 1) * ((n : ℝ) + k - 2) := by
  have hnk : (3 : ℝ) ≤ (n : ℝ) + k := by exact_mod_cast h3
  have h1 : 0 < (n : ℝ) + k := by linarith
  have h2 : 0 < (n : ℝ) + k - 1 := by linarith
  have h3' : 0 < (n : ℝ) + k - 2 := by linarith
  positivity

/-- Closed-form win probability for two-row boards with a single cell in the second row
(`n ≥ 2`). -/
theorem twoRowWinProb_one_right {n : ℕ} (hn : 2 ≤ n) :
    twoRowWinProb n 1 = 1 / 2 - 1 / (((n : ℝ) + 1) * (n : ℝ)) := by
  have hne : (n, 1) ≠ (1, 1) := fun h ↦ by
    have : n = 1 := congrArg Prod.fst h
    omega
  rw [twoRowWinProb_eq_formula le_rfl (by omega) hne, alphaSeq_one, betaSeq_one]
  simp only [tsub_self, mul_zero, Nat.factorial_zero, Nat.cast_one, Int.cast_one, Int.cast_neg,
    mul_one, one_mul]
  rw [show (n : ℝ) + 1 - 1 = (n : ℝ) by ring, show (n : ℝ) + 1 - 2 = (n : ℝ) - 1 by ring]
  have hn1 : ((n : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hnp1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hn1, hn0, hnp1]
  ring

/-- Strict inequality `P(n, k) < 1 / 2` for all `n ≥ k ≥ 1` with `(n, k) ≠ (1, 1)`. -/
theorem twoRowWinProb_lt_half {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (hne : (n, k) ≠ (1, 1)) :
    twoRowWinProb n k < 1 / 2 := by
  rw [twoRowWinProb_eq_formula hk hkn hne]
  have h3 : 3 ≤ n + k := three_le_add_of_ne_one_one hk hkn hne
  have hden : 0 < (((2 * (k - 1)).factorial : ℝ) * ((n : ℝ) + k) * ((n : ℝ) + k - 1) *
      ((n : ℝ) + k - 2)) := by
    have hfac : (0 : ℝ) < ((2 * (k - 1)).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hcub := cubic_denom_pos h3
    have heq : ((2 * (k - 1)).factorial : ℝ) * ((n : ℝ) + k) * ((n : ℝ) + k - 1) *
        ((n : ℝ) + k - 2) =
        ((2 * (k - 1)).factorial : ℝ) * (((n : ℝ) + k) * ((n : ℝ) + k - 1) * ((n : ℝ) + k - 2)) :=
      by ring
    rw [heq]
    exact mul_pos hfac hcub
  have hnum_int : 0 < (n : ℤ) * alphaSeq k + betaSeq k := by
    rcases eq_or_lt_of_le hk with rfl | hk2
    · rw [alphaSeq_one, betaSeq_one]
      omega
    · have h := alphaSeq_pos_and_neg_betaSeq hk2
      have hnk_int : (k : ℤ) ≤ (n : ℤ) := by exact_mod_cast hkn
      have hdiff : 1 ≤ (n : ℤ) - (k : ℤ) + 1 := by omega
      have hmul : alphaSeq k ≤ ((n : ℤ) - (k : ℤ) + 1) * alphaSeq k := by
        nlinarith [h.1]
      linarith [h.1, h.2.2]
  have hnum : 0 < (n : ℝ) * (alphaSeq k : ℝ) + (betaSeq k : ℝ) := by
    exact_mod_cast hnum_int
  linarith [div_pos hnum hden]

/-- Non-empty boards with at most two rows have first-player win probability at most `1 / 2`. -/
theorem twoRowWinProb_le_half {n k : ℕ} (hkn : k ≤ n) (hne : (n, k) ≠ (0, 0)) :
    twoRowWinProb n k ≤ 1 / 2 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [twoRowWinProb_eq_zero_row]
    have hn0 : n ≠ 0 := fun h ↦ hne (Prod.ext h rfl)
    split_ifs <;> first | contradiction | norm_num
  · by_cases h11 : (n, k) = (1, 1)
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h11
      rw [twoRowWinProb_one_one]
    · exact (twoRowWinProb_lt_half hk hkn h11).le

/-- Asymptotic upper bound on `P(n, k)` for all `2 ≤ k ≤ n`. -/
theorem twoRowWinProb_le_asymptotic {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    twoRowWinProb n k ≤
      1 / 2 - (((n : ℝ) + 1 - k) * Real.sqrt k) /
        (((n : ℝ) + k) * ((n : ℝ) + k - 1) * ((n : ℝ) + k - 2)) := by
  have hne : (n, k) ≠ (1, 1) := fun h ↦ by
    have : k = 1 := congrArg Prod.snd h
    omega
  rw [twoRowWinProb_eq_formula (by omega : 1 ≤ k) hkn hne]
  have h3 : 3 ≤ n + k := by omega
  have hcub : 0 < ((n : ℝ) + k) * ((n : ℝ) + k - 1) * ((n : ℝ) + k - 2) := cubic_denom_pos h3
  have hfac : (0 : ℝ) < ((2 * (k - 1)).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h_seq := alphaSeq_pos_and_neg_betaSeq hk
  have h_lin_int : ((n : ℤ) + 1 - (k : ℤ)) * alphaSeq k ≤ (n : ℤ) * alphaSeq k + betaSeq k := by
    linarith [h_seq.2.2]
  have h_lin : ((n : ℝ) + 1 - k) * (alphaSeq k : ℝ) ≤
      (n : ℝ) * (alphaSeq k : ℝ) + (betaSeq k : ℝ) := by
    exact_mod_cast h_lin_int
  have hnk_nonneg : 0 ≤ (n : ℝ) + 1 - k := by
    have : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
    linarith
  have h_q : ((n : ℝ) + 1 - k) * Real.sqrt k ≤
      ((n : ℝ) * (alphaSeq k : ℝ) + (betaSeq k : ℝ)) / ((2 * (k - 1)).factorial : ℝ) := by
    calc
      ((n : ℝ) + 1 - k) * Real.sqrt k
          ≤ ((n : ℝ) + 1 - k) * ((alphaSeq k : ℝ) / ((2 * (k - 1)).factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left (sqrt_le_alphaSeq_div_factorial hk) hnk_nonneg
      _ = (((n : ℝ) + 1 - k) * (alphaSeq k : ℝ)) / ((2 * (k - 1)).factorial : ℝ) :=
            (mul_div_assoc _ _ _).symm
      _ ≤ ((n : ℝ) * (alphaSeq k : ℝ) + (betaSeq k : ℝ)) / ((2 * (k - 1)).factorial : ℝ) :=
            div_le_div_of_nonneg_right h_lin hfac.le
  have hdiv_eq :
      ((n : ℝ) * (alphaSeq k : ℝ) + (betaSeq k : ℝ)) /
        (((2 * (k - 1)).factorial : ℝ) * ((n : ℝ) + k) * ((n : ℝ) + k - 1) *
          ((n : ℝ) + k - 2)) =
      (((n : ℝ) * (alphaSeq k : ℝ) + (betaSeq k : ℝ)) / ((2 * (k - 1)).factorial : ℝ)) /
        (((n : ℝ) + k) * ((n : ℝ) + k - 1) * ((n : ℝ) + k - 2)) := by
    rw [div_div]
    ring
  rw [hdiv_eq]
  linarith [div_le_div_of_nonneg_right h_q hcub.le]

/-- Asymptotic lower bound on `P(n, k)` for all `1 ≤ k ≤ n` with `(n, k) ≠ (1, 1)`. -/
theorem twoRowWinProb_ge_asymptotic {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (hne : (n, k) ≠ (1, 1)) :
    1 / 2 - (2 * (n : ℝ) * (k : ℝ) ^ ((3 : ℝ) / 2)) /
      (((n : ℝ) + k) * ((n : ℝ) + k - 1) * ((n : ℝ) + k - 2)) ≤ twoRowWinProb n k := by
  have h3 : 3 ≤ n + k := three_le_add_of_ne_one_one hk hkn hne
  have hcub : 0 < ((n : ℝ) + k) * ((n : ℝ) + k - 1) * ((n : ℝ) + k - 2) := cubic_denom_pos h3
  rw [twoRowWinProb_eq_formula hk hkn hne]
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simp only [tsub_self, mul_zero, Nat.factorial_zero, Nat.cast_one, one_mul, Real.one_rpow,
      mul_one, alphaSeq_one, betaSeq_one, Int.cast_one, Int.cast_neg]
    have hnum : (n : ℝ) + -1 ≤ 2 * (n : ℝ) := by
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    linarith [div_le_div_of_nonneg_right hnum hcub.le]
  · have hfac : (0 : ℝ) < ((2 * (k - 1)).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hb_neg : (betaSeq k : ℝ) < 0 := by exact_mod_cast betaSeq_neg hk
    have h_q : ((n : ℝ) * (alphaSeq k : ℝ) + (betaSeq k : ℝ)) / ((2 * (k - 1)).factorial : ℝ) ≤
        2 * (n : ℝ) * (k : ℝ) ^ ((3 : ℝ) / 2) := by
      calc
        ((n : ℝ) * (alphaSeq k : ℝ) + (betaSeq k : ℝ)) / ((2 * (k - 1)).factorial : ℝ)
            ≤ ((n : ℝ) * (alphaSeq k : ℝ)) / ((2 * (k - 1)).factorial : ℝ) :=
              div_le_div_of_nonneg_right (by linarith) hfac.le
        _ = (n : ℝ) * ((alphaSeq k : ℝ) / ((2 * (k - 1)).factorial : ℝ)) :=
              mul_div_assoc _ _ _
        _ ≤ (n : ℝ) * (2 * (k : ℝ) ^ ((3 : ℝ) / 2)) :=
              mul_le_mul_of_nonneg_left (alphaSeq_div_factorial_le_rpow hk2) (Nat.cast_nonneg n)
        _ = 2 * (n : ℝ) * (k : ℝ) ^ ((3 : ℝ) / 2) := by ring
    have hdiv_eq :
        ((n : ℝ) * (alphaSeq k : ℝ) + (betaSeq k : ℝ)) /
          (((2 * (k - 1)).factorial : ℝ) * ((n : ℝ) + k) * ((n : ℝ) + k - 1) *
            ((n : ℝ) + k - 2)) =
        (((n : ℝ) * (alphaSeq k : ℝ) + (betaSeq k : ℝ)) / ((2 * (k - 1)).factorial : ℝ)) /
          (((n : ℝ) + k) * ((n : ℝ) + k - 1) * ((n : ℝ) + k - 2)) := by
      rw [div_div]
      ring
    rw [hdiv_eq]
    linarith [div_le_div_of_nonneg_right h_q hcub.le]

/-- At `(n, k) = (2, 1)`, the exact win probability is `1 / 3`, refuting the `k = 1` instance of
the `(n + 1 - k) √k` asymptotic upper bound (`1 / 6`). -/
theorem twoRowWinProb_two_one_counterexample :
    twoRowWinProb 2 1 = 1 / 3 ∧
      ¬ (twoRowWinProb 2 1 ≤
        1 / 2 - (((2 : ℝ) + 1 - 1) * Real.sqrt 1) /
          (((2 : ℝ) + 1) * ((2 : ℝ) + 1 - 1) * ((2 : ℝ) + 1 - 2))) := by
  have h21 : twoRowWinProb 2 1 = 1 / 3 := by
    rw [twoRowWinProb_one_right (by omega : 2 ≤ 2)]
    norm_num
  refine ⟨h21, ?_⟩
  rw [h21, Real.sqrt_one]
  norm_num

end WinProbBounds

section Conjectures

/-- Predicate stating that a Chomp board (Young diagram) has more than one row and more than one
column, i.e., contains both `(1, 0)` and `(0, 1)`. -/
def hasTwoRowsAndTwoCols (B : YoungDiagram) : Prop :=
  (1, 0) ∈ B ∧ (0, 1) ∈ B

/-- Membership characterization of `hasTwoRowsAndTwoCols`. -/
@[simp]
theorem hasTwoRowsAndTwoCols_iff (B : YoungDiagram) :
    hasTwoRowsAndTwoCols B ↔ (1, 0) ∈ B ∧ (0, 1) ∈ B :=
  Iff.rfl

/-- Row-length characterization of `hasTwoRowsAndTwoCols`: the first row has at least `2` cells
and the second row has at least `1` cell. -/
theorem hasTwoRowsAndTwoCols_iff_rowLen (B : YoungDiagram) :
    hasTwoRowsAndTwoCols B ↔ 2 ≤ B.rowLen 0 ∧ 1 ≤ B.rowLen 1 := by
  rw [hasTwoRowsAndTwoCols_iff, YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen]
  omega

/-- Conjectured strict upper bound `winProb B < 1 / 2` for every random Chomp board with more
than one row and more than one column. -/
def randomChompLtHalfConjecture : Prop :=
  ∀ B : YoungDiagram, hasTwoRowsAndTwoCols B → winProb B < 1 / 2

/-- Characterization of `randomChompLtHalfConjecture`. -/
@[simp]
theorem randomChompLtHalfConjecture_iff :
    randomChompLtHalfConjecture ↔
      ∀ B : YoungDiagram, hasTwoRowsAndTwoCols B → winProb B < 1 / 2 :=
  Iff.rfl

/-- Conjectured uniform quantitative bounds `1 / 2 - h(|B|) ≤ winProb B ≤ 1 / 2 - g(|B|)` with
`0 < g(n) < h(n)` and `h(n) → 0` across all boards with more than one row and column. -/
def randomChompAsymptoticLtHalfConjecture : Prop :=
  ∃ g h : ℕ → ℝ, (∀ n, 0 < g n ∧ g n < h n) ∧
    Filter.Tendsto h Filter.atTop (nhds 0) ∧
    ∀ B : YoungDiagram, hasTwoRowsAndTwoCols B →
      1 / 2 - h B.card ≤ winProb B ∧ winProb B ≤ 1 / 2 - g B.card

/-- Characterization of `randomChompAsymptoticLtHalfConjecture`. -/
@[simp]
theorem randomChompAsymptoticLtHalfConjecture_iff :
    randomChompAsymptoticLtHalfConjecture ↔
      ∃ g h : ℕ → ℝ, (∀ n, 0 < g n ∧ g n < h n) ∧
        Filter.Tendsto h Filter.atTop (nhds 0) ∧
        ∀ B : YoungDiagram, hasTwoRowsAndTwoCols B →
          1 / 2 - h B.card ≤ winProb B ∧ winProb B ≤ 1 / 2 - g B.card :=
  Iff.rfl

/-- The quantitative asymptotic random Chomp conjecture implies the strict `< 1 / 2`
conjecture. -/
theorem randomChompAsymptoticLtHalfConjecture_imp_ltHalf :
    randomChompAsymptoticLtHalfConjecture → randomChompLtHalfConjecture := by
  rintro ⟨g, h, hgh, -, hbounds⟩ B hB
  have hpos : 0 < g B.card := (hgh B.card).1
  have hhi : winProb B ≤ 1 / 2 - g B.card := (hbounds B hB).2
  linarith

/-- Any Young diagram whose cells all have row index `< 2` is equal to
`twoRowBoard (B.rowLen 0) (B.rowLen 1)`. -/
theorem eq_twoRowBoard_of_rows_lt_two {B : YoungDiagram} (hrows : ∀ c ∈ B, c.1 < 2) :
    B = twoRowBoard (B.rowLen 0) (B.rowLen 1) := by
  have hkn : B.rowLen 1 ≤ B.rowLen 0 := B.rowLen_anti 0 1 (by omega)
  ext ⟨i, j⟩
  simp only [YoungDiagram.mem_cells, mem_twoRowBoard_iff hkn]
  constructor
  · intro hmem
    have hi : i < 2 := hrows (i, j) hmem
    have hj : j < B.rowLen i := YoungDiagram.mem_iff_lt_rowLen.mp hmem
    match i with
    | 0 => exact Or.inl ⟨rfl, hj⟩
    | 1 => exact Or.inr ⟨rfl, hj⟩
    | i + 2 => omega
  · rintro (⟨rfl, hj⟩ | ⟨rfl, hj⟩) <;> exact YoungDiagram.mem_iff_lt_rowLen.mpr hj

/-- Proof of the strict `< 1 / 2` win-probability conjecture for all Chomp boards having at most
two rows. -/
theorem twoRow_randomChompLtHalf (B : YoungDiagram) (hrows : ∀ c ∈ B, c.1 < 2)
    (hrc : hasTwoRowsAndTwoCols B) :
    winProb B < 1 / 2 := by
  obtain ⟨hn2, hk1⟩ := (hasTwoRowsAndTwoCols_iff_rowLen B).mp hrc
  have hkn : B.rowLen 1 ≤ B.rowLen 0 := B.rowLen_anti 0 1 (by omega)
  have hne : (B.rowLen 0, B.rowLen 1) ≠ (1, 1) := fun h ↦ by
    have : B.rowLen 0 = 1 := congrArg Prod.fst h
    omega
  rw [eq_twoRowBoard_of_rows_lt_two hrows, ← twoRowWinProb_def]
  exact twoRowWinProb_lt_half hk1 hkn hne

private noncomputable def twoRowGapLower (N : ℕ) : ℝ :=
  if 3 ≤ N then 1 / ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2)) else 1 / 24

private noncomputable def twoRowGapUpper (N : ℕ) : ℝ :=
  if 3 ≤ N then 9 / Real.sqrt (N : ℝ) else 1

private theorem twoRowGap_pos_and_lt (N : ℕ) :
    0 < twoRowGapLower N ∧ twoRowGapLower N < twoRowGapUpper N := by
  dsimp only [twoRowGapLower, twoRowGapUpper]
  split_ifs with h3
  · have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h3
    have hcub : 0 < (N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) := by
      have : 0 < (N : ℝ) := by linarith
      have : 0 < (N : ℝ) - 1 := by linarith
      have : 0 < (N : ℝ) - 2 := by linarith
      positivity
    have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (by linarith)
    refine ⟨div_pos one_pos hcub, ?_⟩
    rw [div_lt_div_iff₀ hcub hsqrt_pos, one_mul]
    have hsqrt_le : Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
      have hsq : Real.sqrt (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := by
        rw [Real.sq_sqrt (by linarith)]
        nlinarith
      nlinarith [hsqrt_pos]
    have hquad : 2 ≤ ((N : ℝ) - 1) * ((N : ℝ) - 2) := by nlinarith
    have hcub_ge : 18 * (N : ℝ) ≤ 9 * ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2)) := by
      have hmul : 2 * (N : ℝ) ≤ (N : ℝ) * (((N : ℝ) - 1) * ((N : ℝ) - 2)) := by
        nlinarith
      linarith [show (N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) =
        (N : ℝ) * (((N : ℝ) - 1) * ((N : ℝ) - 2)) by ring]
    linarith
  · norm_num

private theorem tendsto_twoRowGapUpper :
    Filter.Tendsto twoRowGapUpper Filter.atTop (nhds 0) := by
  have h_inv : Filter.Tendsto (fun N : ℕ ↦ 9 / Real.sqrt (N : ℝ)) Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun N : ℕ ↦ (Real.sqrt (N : ℝ))⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    simpa only [div_eq_mul_inv, mul_zero] using tendsto_const_nhds.mul h0
  refine h_inv.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 3] with N hN
  simp [twoRowGapUpper, hN]

/-- Proof of the quantitative asymptotic win-probability conjecture restricted to all Chomp boards
having at most two rows. -/
theorem twoRow_randomChompAsymptoticLtHalf :
    ∃ g h : ℕ → ℝ, (∀ n, 0 < g n ∧ g n < h n) ∧
      Filter.Tendsto h Filter.atTop (nhds 0) ∧
      ∀ B : YoungDiagram, (∀ c ∈ B, c.1 < 2) → hasTwoRowsAndTwoCols B →
        1 / 2 - h B.card ≤ winProb B ∧ winProb B ≤ 1 / 2 - g B.card := by
  refine ⟨twoRowGapLower, twoRowGapUpper, twoRowGap_pos_and_lt, tendsto_twoRowGapUpper, ?_⟩
  intro B hrows hrc
  obtain ⟨hn2, hk1⟩ := (hasTwoRowsAndTwoCols_iff_rowLen B).mp hrc
  set n := B.rowLen 0
  set k := B.rowLen 1
  have hkn : k ≤ n := B.rowLen_anti 0 1 (by omega)
  have hB_eq : B = twoRowBoard n k := eq_twoRowBoard_of_rows_lt_two hrows
  have h3 : 3 ≤ n + k := by omega
  have hne : (n, k) ≠ (1, 1) := fun h ↦ by
    have : n = 1 := congrArg Prod.fst h
    omega
  rw [hB_eq, ← twoRowWinProb_def, card_twoRowBoard hkn]
  have hg : twoRowGapLower (n + k) =
      1 / (((n : ℝ) + k) * (((n : ℝ) + k) - 1) * (((n : ℝ) + k) - 2)) := by
    simp [twoRowGapLower, h3, Nat.cast_add]
  have hh : twoRowGapUpper (n + k) = 9 / Real.sqrt ((n : ℝ) + k) := by
    simp [twoRowGapUpper, h3, Nat.cast_add]
  rw [hg, hh]
  have hN3_raw : (3 : ℝ) ≤ (n : ℝ) + k := by exact_mod_cast h3
  set N : ℝ := (n : ℝ) + k
  have hN3 : 3 ≤ N := hN3_raw
  have hcub : 0 < N * (N - 1) * (N - 2) := cubic_denom_pos h3
  constructor
  · have hge := twoRowWinProb_ge_asymptotic hk1 hkn hne
    have hsqrtN_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr (by linarith)
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    have hk_le_N : (k : ℝ) ≤ N := by
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    have hn_le_N : (n : ℝ) ≤ N := by
      have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    have hrpow : (k : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt N ≤ (k : ℝ) * N := by
      rw [← mul_sqrt_eq_rpow_three_halves hk_pos, mul_assoc]
      calc
        (k : ℝ) * (Real.sqrt (k : ℝ) * Real.sqrt N)
            ≤ (k : ℝ) * (Real.sqrt N * Real.sqrt N) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hk_le_N) hsqrtN_pos.le) hk_pos.le
        _ = (k : ℝ) * N := by rw [Real.mul_self_sqrt (by linarith)]
    have hnk_prod : (n : ℝ) * (k : ℝ) ≤ N * N := by nlinarith
    have hcross : 2 * (n : ℝ) * (k : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt N ≤
        9 * (N * (N - 1) * (N - 2)) := by
      calc
        2 * (n : ℝ) * (k : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt N
            = 2 * (n : ℝ) * ((k : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt N) := by ring
        _ ≤ 2 * (n : ℝ) * ((k : ℝ) * N) :=
              mul_le_mul_of_nonneg_left hrpow (by positivity)
        _ = 2 * N * ((n : ℝ) * (k : ℝ)) := by ring
        _ ≤ 2 * N * (N * N) := mul_le_mul_of_nonneg_left hnk_prod (by linarith)
        _ ≤ 9 * (N * (N - 1) * (N - 2)) := by
              have hquad : 0 ≤ (N - 3) * (7 * N - 6) :=
                mul_nonneg (by linarith) (by linarith)
              have hnonneg : 0 ≤ N * ((N - 3) * (7 * N - 6)) :=
                mul_nonneg (by linarith) hquad
              linarith [show 9 * (N * (N - 1) * (N - 2)) - 2 * N * (N * N) =
                N * ((N - 3) * (7 * N - 6)) by ring]
    have hdiv : (2 * (n : ℝ) * (k : ℝ) ^ ((3 : ℝ) / 2)) / (N * (N - 1) * (N - 2)) ≤
        9 / Real.sqrt N := by
      rw [div_le_div_iff₀ hcub hsqrtN_pos]
      exact hcross
    linarith
  · rcases eq_or_lt_of_le hk1 with hk_eq | hk2
    · have hk1' : k = 1 := hk_eq.symm
      have hfac1 : ((2 * (k - 1)).factorial : ℝ) = 1 := by rw [hk1']; norm_num
      have hnum1 : (n : ℝ) * (alphaSeq k : ℝ) + (betaSeq k : ℝ) = (n : ℝ) - 1 := by
        rw [hk1', alphaSeq_one, betaSeq_one]
        push_cast
        ring
      rw [twoRowWinProb_eq_formula hk1 hkn hne, hfac1, one_mul, hnum1]
      have hn_ge : (1 : ℝ) ≤ (n : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        linarith
      have hdiv : 1 / (N * (N - 1) * (N - 2)) ≤
          ((n : ℝ) - 1) / (N * (N - 1) * (N - 2)) :=
        div_le_div_of_nonneg_right hn_ge hcub.le
      linarith
    · have hle := twoRowWinProb_le_asymptotic hk2 hkn
      have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt k := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ k))
      have hnk_ge : (1 : ℝ) ≤ (n : ℝ) + 1 - k := by
        have : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
        linarith
      have hprod_ge : (1 : ℝ) ≤ ((n : ℝ) + 1 - k) * Real.sqrt k := by
        nlinarith
      have hdiv : 1 / (N * (N - 1) * (N - 2)) ≤
          (((n : ℝ) + 1 - k) * Real.sqrt k) / (N * (N - 1) * (N - 2)) :=
        div_le_div_of_nonneg_right hprod_ge hcub.le
      linarith

end Conjectures

end Papers.arxiv_2401_16670
