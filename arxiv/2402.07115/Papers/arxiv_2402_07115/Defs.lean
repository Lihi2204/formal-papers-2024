module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergő Nemes, "Simple error bounds for an
   asymptotic expansion of the partition function", arXiv:2402.07115,
   https://arxiv.org/abs/2402.07115, DOI: https://doi.org/10.1007/s11139-024-00958-8. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_07115.LambertWNeg
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Enumerative.Partition.Basic

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Definitions and Coefficient Monotonicity for Partition Asymptotics

This module defines the asymptotic expansion coefficients $c_m$, rescaled coefficients
$\widetilde{c}_m$, truncated and full remainders $R_N(n)$ and $\widehat{R}(n)$, and the
exponential-decay threshold $\nu_N(C)$ (with its domain-extended variant) for the integer
partition function $p(n)$, and proves the sign alternation and strict monotonicity of $|c_m|$.

## Main declarations

* `Papers.arxiv_2402_07115.coeffC`, `Papers.arxiv_2402_07115.coeffC_def`,
  `Papers.arxiv_2402_07115.coeffC_zero`, `Papers.arxiv_2402_07115.coeffC_one`:
  asymptotic expansion coefficients $c_m$ (`\eqref{eq5}`) and initial values.
* `Papers.arxiv_2402_07115.tildeCoeff`, `Papers.arxiv_2402_07115.tildeCoeff_def`,
  `Papers.arxiv_2402_07115.tildeCoeff_eq`, `Papers.arxiv_2402_07115.tildeCoeff_two_mul`,
  `Papers.arxiv_2402_07115.tildeCoeff_two_mul_add_one`,
  `Papers.arxiv_2402_07115.abs_tildeCoeff_two_mul`,
  `Papers.arxiv_2402_07115.abs_tildeCoeff_two_mul_add_one`:
  rescaled coefficients $\widetilde{c}_m = (4\sqrt{6})^m c_m$ and their even/odd formulas.
* `Papers.arxiv_2402_07115.remainderR`, `Papers.arxiv_2402_07115.remainderR_def`,
  `Papers.arxiv_2402_07115.card_partition_eq_leading_mul_add_remainderR`,
  `Papers.arxiv_2402_07115.remainderRHat`, `Papers.arxiv_2402_07115.remainderRHat_def`,
  `Papers.arxiv_2402_07115.card_partition_eq_leading_mul_add_remainderRHat`,
  `Papers.arxiv_2402_07115.remainderR_eq_remainderRHat_add_tsum`:
  truncated remainder $R_N(n)$ (`\eqref{eq8}`), infinite-series remainder $\widehat{R}(n)$
  (`\eqref{eq7}`), and their series-tail relation.
* `Papers.arxiv_2402_07115.nuArg`, `Papers.arxiv_2402_07115.nuArg_def`,
  `Papers.arxiv_2402_07115.nu`, `Papers.arxiv_2402_07115.nu_def`,
  `Papers.arxiv_2402_07115.nuExtended`, `Papers.arxiv_2402_07115.nuExtended_def`,
  `Papers.arxiv_2402_07115.nuArg_neg`, `Papers.arxiv_2402_07115.nuArg_ge_neg_exp_neg_one_iff`,
  `Papers.arxiv_2402_07115.one_le_nu_of_mem_dom`, `Papers.arxiv_2402_07115.one_le_nuExtended`,
  `Papers.arxiv_2402_07115.nu_le_of_le_mul_exp`, `Papers.arxiv_2402_07115.lt_nu_of_mul_exp_lt`,
  `Papers.arxiv_2402_07115.exp_neg_le_of_nu_le`,
  `Papers.arxiv_2402_07115.exp_neg_le_of_nuExtended_le`:
  Lambert $W_{-1}$ threshold $\nu_N(C)$, domain characterization, and exponential-decay bounds.
* `Papers.arxiv_2402_07115.neg_one_pow_mul_coeffC_pos`,
  `Papers.arxiv_2402_07115.coeffC_two_mul_pos`,
  `Papers.arxiv_2402_07115.coeffC_two_mul_add_one_neg`, `Papers.arxiv_2402_07115.abs_coeffC_eq`,
  `Papers.arxiv_2402_07115.abs_coeffC_two_mul_lt_two_mul_sub_one`,
  `Papers.arxiv_2402_07115.abs_coeffC_two_mul_add_one_lt_two_mul`,
  `Papers.arxiv_2402_07115.strictAnti_abs_coeffC`:
  sign alternation and strict monotonicity of $|c_m|$.

## Source correspondence

* `main.tex` (arXiv:2402.07115):
  - `\eqref{eq5}` (line 60): `Papers.arxiv_2402_07115.coeffC`,
    `Papers.arxiv_2402_07115.coeffC_zero`, `Papers.arxiv_2402_07115.coeffC_one`.
  - `\eqref{eq8}` (line 68): `Papers.arxiv_2402_07115.remainderR`,
    `Papers.arxiv_2402_07115.card_partition_eq_leading_mul_add_remainderR`.
  - `\eqref{eq7}` (line 179): `Papers.arxiv_2402_07115.remainderRHat`,
    `Papers.arxiv_2402_07115.card_partition_eq_leading_mul_add_remainderRHat`,
    `Papers.arxiv_2402_07115.remainderR_eq_remainderRHat_add_tsum`.
  - Threshold $\nu_N(C)$ (lines 107--109, 283--295): `Papers.arxiv_2402_07115.nuArg`,
    `Papers.arxiv_2402_07115.nu`, `Papers.arxiv_2402_07115.nuExtended`,
    `Papers.arxiv_2402_07115.exp_neg_le_of_nu_le`,
    `Papers.arxiv_2402_07115.exp_neg_le_of_nuExtended_le`.
  - `\label{lemma1}` (lines 152--174): `Papers.arxiv_2402_07115.strictAnti_abs_coeffC`.
  - Lines 257, 267, 275: `Papers.arxiv_2402_07115.tildeCoeff`,
    `Papers.arxiv_2402_07115.tildeCoeff_two_mul`,
    `Papers.arxiv_2402_07115.tildeCoeff_two_mul_add_one`.

## Formalization Notes

* For the threshold $\nu_N(C)$, the real branch $W_{-1}$ requires its argument `nuArg N C` to lie
  in $[-e^{-1}, 0)$; for large $C$ (already at $N = 1$, $C = 1$), `nuArg N C < -Real.exp (-1)`,
  where the exponential-decay inequality already holds for all $n \ge 1$ (`nuExtended`).
-/

public section

namespace Papers.arxiv_2402_07115

private noncomputable def coeffTerm (m k : ℕ) : ℝ :=
  (((m + 1).choose k : ℝ) * ((m + 1 - k : ℕ) : ℝ) /
    ((Nat.factorial (m + 1 - 2 * k) : ℕ) : ℝ)) *
  (Real.pi / 6) ^ ((m : ℤ) - 2 * (k : ℤ))

private noncomputable def coeffSum (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.range ((m + 1) / 2 + 1), coeffTerm m k

/-- Asymptotic expansion coefficient $c_m$ for the partition function. -/
noncomputable def coeffC (m : ℕ) : ℝ :=
  ((-1 : ℝ) ^ m / (4 * Real.sqrt 6) ^ m) *
    ∑ k ∈ Finset.range ((m + 1) / 2 + 1),
      (((m + 1).choose k : ℝ) * ((m + 1 - k : ℕ) : ℝ) /
        ((Nat.factorial (m + 1 - 2 * k) : ℕ) : ℝ)) *
      (Real.pi / 6) ^ ((m : ℤ) - 2 * (k : ℤ))

/-- Definitional unfolding of `coeffC`. -/
theorem coeffC_def (m : ℕ) :
    coeffC m =
      ((-1 : ℝ) ^ m / (4 * Real.sqrt 6) ^ m) *
        ∑ k ∈ Finset.range ((m + 1) / 2 + 1),
          (((m + 1).choose k : ℝ) * ((m + 1 - k : ℕ) : ℝ) /
            ((Nat.factorial (m + 1 - 2 * k) : ℕ) : ℝ)) *
          (Real.pi / 6) ^ ((m : ℤ) - 2 * (k : ℤ)) := by
  rfl

private theorem coeffC_eq_coeffSum (m : ℕ) :
    coeffC m = ((-1 : ℝ) ^ m / (4 * Real.sqrt 6) ^ m) * coeffSum m := by
  rfl

/-- Rescaled asymptotic coefficient $\widetilde{c}_m = (4\sqrt{6})^m c_m$. -/
noncomputable def tildeCoeff (m : ℕ) : ℝ :=
  (4 * Real.sqrt 6) ^ m * coeffC m

/-- Definitional unfolding of `tildeCoeff`. -/
theorem tildeCoeff_def (m : ℕ) :
    tildeCoeff m = (4 * Real.sqrt 6) ^ m * coeffC m := by
  rfl

/-- Remainder term $R_N(n)$ obtained by truncating the asymptotic series at $N$ terms. -/
noncomputable def remainderR (N n : ℕ) : ℝ :=
  (Fintype.card (Nat.Partition n) : ℝ) * (4 * Real.sqrt 3 * (n : ℝ)) /
    Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) -
    ∑ m ∈ Finset.range N, coeffC m / (n : ℝ) ^ ((m : ℝ) / 2)

/-- Definitional unfolding of `remainderR`. -/
theorem remainderR_def (N n : ℕ) :
    remainderR N n =
      (Fintype.card (Nat.Partition n) : ℝ) * (4 * Real.sqrt 3 * (n : ℝ)) /
        Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) -
        ∑ m ∈ Finset.range N, coeffC m / (n : ℝ) ^ ((m : ℝ) / 2) := by
  rfl

/-- Remainder term $\widehat{R}(n)$ relative to the full infinite asymptotic series. -/
noncomputable def remainderRHat (n : ℕ) : ℝ :=
  (Fintype.card (Nat.Partition n) : ℝ) * (4 * Real.sqrt 3 * (n : ℝ)) /
    Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) -
    ∑' m : ℕ, coeffC m / (n : ℝ) ^ ((m : ℝ) / 2)

/-- Definitional unfolding of `remainderRHat`. -/
theorem remainderRHat_def (n : ℕ) :
    remainderRHat n =
      (Fintype.card (Nat.Partition n) : ℝ) * (4 * Real.sqrt 3 * (n : ℝ)) /
        Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) -
        ∑' m : ℕ, coeffC m / (n : ℝ) ^ ((m : ℝ) / 2) := by
  rfl

/-- Argument of $W_{-1}$ in the threshold function $\nu_N(C)$. -/
noncomputable def nuArg (N : ℕ) (C : ℝ) : ℝ :=
  -(Real.pi / (12 * (N : ℝ))) * (C * Real.sqrt ((N : ℝ) + 1)) ^ ((1 : ℝ) / (N : ℝ))

/-- Definitional unfolding of `nuArg`. -/
theorem nuArg_def (N : ℕ) (C : ℝ) :
    nuArg N C =
      -(Real.pi / (12 * (N : ℝ))) * (C * Real.sqrt ((N : ℝ) + 1)) ^ ((1 : ℝ) / (N : ℝ)) := by
  rfl

/-- Threshold index $\nu_N(C)$ defined via the lower Lambert $W$ branch. -/
noncomputable def nu (N : ℕ) (C : ℝ) : ℕ :=
  Nat.ceil ((3 / 2 : ℝ) * ((2 * (N : ℝ) / Real.pi) * lambertWNeg (nuArg N C)) ^ 2)

/-- Definitional unfolding of `nu`. -/
theorem nu_def (N : ℕ) (C : ℝ) :
    nu N C =
      Nat.ceil ((3 / 2 : ℝ) * ((2 * (N : ℝ) / Real.pi) * lambertWNeg (nuArg N C)) ^ 2) := by
  rfl

/-- Domain-extended threshold returning $\nu_N(C)$ when `nuArg N C ≥ -exp (-1)` and `1`
otherwise. -/
noncomputable def nuExtended (N : ℕ) (C : ℝ) : ℕ :=
  if -Real.exp (-1) ≤ nuArg N C then nu N C else 1

/-- Definitional unfolding of `nuExtended`. -/
theorem nuExtended_def (N : ℕ) (C : ℝ) :
    nuExtended N C = if -Real.exp (-1) ≤ nuArg N C then nu N C else 1 := by
  rfl

/-! ### Initial coefficient values and rescaled formulas -/

/-- Value of the zeroth asymptotic coefficient: $c_0 = 1$. -/
@[simp]
theorem coeffC_zero : coeffC 0 = 1 := by
  rw [coeffC_def]
  norm_num

/-- Value of the first asymptotic coefficient:
$c_1 = -\frac{1}{4\sqrt{6}}\left(\frac{\pi}{6} + \frac{12}{\pi}\right)$. -/
theorem coeffC_one :
    coeffC 1 = -(1 / (4 * Real.sqrt 6)) * (Real.pi / 6 + 12 / Real.pi) := by
  rw [coeffC_def]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  simp [Finset.sum_range_succ]
  field_simp [hpi]
  ring

/-- Value of the zeroth rescaled coefficient: $\widetilde{c}_0 = 1$. -/
@[simp]
theorem tildeCoeff_zero : tildeCoeff 0 = 1 := by
  simp [tildeCoeff_def]

/-- General formula for the rescaled coefficient $\widetilde{c}_m$. -/
theorem tildeCoeff_eq (m : ℕ) :
    tildeCoeff m =
      (-1 : ℝ) ^ m *
        ∑ k ∈ Finset.range ((m + 1) / 2 + 1),
          (((m + 1).choose k : ℝ) * ((m + 1 - k : ℕ) : ℝ) /
            ((Nat.factorial (m + 1 - 2 * k) : ℕ) : ℝ)) *
          (Real.pi / 6) ^ ((m : ℤ) - 2 * (k : ℤ)) := by
  rw [tildeCoeff_def, coeffC_def]
  have hbase : (4 * Real.sqrt 6) ^ m ≠ 0 := by positivity
  rw [← mul_assoc, mul_div_cancel₀ _ hbase]

private theorem tildeCoeff_eq_coeffSum (m : ℕ) :
    tildeCoeff m = (-1 : ℝ) ^ m * coeffSum m :=
  tildeCoeff_eq m

/-- Explicit sum formula for even-index rescaled coefficients $\widetilde{c}_{2m}$. -/
theorem tildeCoeff_two_mul (m : ℕ) :
    tildeCoeff (2 * m) =
      ∑ k ∈ Finset.range (m + 1),
        (((2 * m + 1).choose k : ℝ) * ((2 * m + 1 - k : ℕ) : ℝ) /
          ((Nat.factorial (2 * m + 1 - 2 * k) : ℕ) : ℝ)) *
        (Real.pi / 6) ^ (2 * m - 2 * k) := by
  rw [tildeCoeff_eq]
  have hneg : (-1 : ℝ) ^ (2 * m) = 1 := by simp [pow_mul]
  have hrange : (2 * m + 1) / 2 + 1 = m + 1 := by omega
  rw [hneg, one_mul, hrange]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hz : ((2 * m : ℕ) : ℤ) - 2 * (k : ℤ) = ((2 * m - 2 * k : ℕ) : ℤ) := by omega
  rw [hz, zpow_natCast]

/-- Explicit sum formula for odd-index rescaled coefficients $\widetilde{c}_{2m+1}$. -/
theorem tildeCoeff_two_mul_add_one (m : ℕ) :
    tildeCoeff (2 * m + 1) =
      -∑ k ∈ Finset.range (m + 2),
        (((2 * m + 2).choose k : ℝ) * ((2 * m + 2 - k : ℕ) : ℝ) /
          ((Nat.factorial (2 * m + 2 - 2 * k) : ℕ) : ℝ)) *
        (Real.pi / 6) ^ ((2 * m + 1 : ℤ) - 2 * (k : ℤ)) := by
  rw [tildeCoeff_eq]
  have hneg : (-1 : ℝ) ^ (2 * m + 1) = -1 := by simp [pow_add, pow_mul]
  have hrange : (2 * m + 1 + 1) / 2 + 1 = m + 2 := by omega
  rw [hneg, neg_one_mul, hrange]
  have h2m : 2 * m + 1 + 1 = 2 * m + 2 := by omega
  rw [h2m]
  push_cast
  rfl

/-! ### Remainder decompositions -/

/-- Exact decomposition of $p(n)$ into the $N$-term truncated asymptotic expansion plus $R_N(n)$. -/
theorem card_partition_eq_leading_mul_add_remainderR {N n : ℕ} (hn : 1 ≤ n) :
    (Fintype.card (Nat.Partition n) : ℝ) =
      Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) / (4 * Real.sqrt 3 * (n : ℝ)) *
        (∑ m ∈ Finset.range N, coeffC m / (n : ℝ) ^ ((m : ℝ) / 2) + remainderR N n) := by
  rw [remainderR_def]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hden : (4 * Real.sqrt 3 * (n : ℝ)) ≠ 0 := by positivity
  have hexp : Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) ≠ 0 := Real.exp_ne_zero _
  field_simp [hden, hexp]
  ring

/-- Exact decomposition of $p(n)$ into the infinite asymptotic series plus $\widehat{R}(n)$. -/
theorem card_partition_eq_leading_mul_add_remainderRHat {n : ℕ} (hn : 1 ≤ n) :
    (Fintype.card (Nat.Partition n) : ℝ) =
      Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) / (4 * Real.sqrt 3 * (n : ℝ)) *
        (∑' m : ℕ, coeffC m / (n : ℝ) ^ ((m : ℝ) / 2) + remainderRHat n) := by
  rw [remainderRHat_def]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hden : (4 * Real.sqrt 3 * (n : ℝ)) ≠ 0 := by positivity
  have hexp : Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) ≠ 0 := Real.exp_ne_zero _
  field_simp [hden, hexp]
  ring

/-- Relation between the truncated remainder $R_N(n)$ and full-series remainder $\widehat{R}(n)$
when the asymptotic series converges. -/
theorem remainderR_eq_remainderRHat_add_tsum {N n : ℕ} (hn : 1 ≤ n)
    (hsum : Summable fun m : ℕ ↦ coeffC m / (n : ℝ) ^ ((m : ℝ) / 2)) :
    remainderR N n =
      remainderRHat n + ∑' k : ℕ, coeffC (N + k) / (n : ℝ) ^ (((N + k : ℕ) : ℝ) / 2) := by
  have h1 := card_partition_eq_leading_mul_add_remainderR (N := N) hn
  have h2 := card_partition_eq_leading_mul_add_remainderRHat hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hL_ne :
      Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) / (4 * Real.sqrt 3 * (n : ℝ)) ≠ 0 := by
    positivity
  have hsum_eq := mul_left_cancel₀ hL_ne (h1.symm.trans h2)
  have hsplit := hsum.sum_add_tsum_nat_add N
  have hcomm :
      (∑' k : ℕ, coeffC (k + N) / (n : ℝ) ^ (((k + N : ℕ) : ℝ) / 2)) =
        ∑' k : ℕ, coeffC (N + k) / (n : ℝ) ^ (((N + k : ℕ) : ℝ) / 2) := by
    refine tsum_congr fun k ↦ ?_
    rw [Nat.add_comm k N]
  rw [hcomm] at hsplit
  linarith

/-! ### Threshold `nu` and `nuExtended` properties -/

/-- When `N ≥ 1` and `C > 0`, the argument `nuArg N C` is strictly negative. -/
theorem nuArg_neg {N : ℕ} (hN : 1 ≤ N) {C : ℝ} (hC : 0 < C) : nuArg N C < 0 := by
  rw [nuArg_def]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpow : 0 < (C * Real.sqrt ((N : ℝ) + 1)) ^ ((1 : ℝ) / (N : ℝ)) := by positivity
  have hcoef : 0 < Real.pi / (12 * (N : ℝ)) := by positivity
  linarith [mul_pos hcoef hpow]

/-- Exact characterization of when `nuArg N C` lies in the real domain $[-e^{-1}, 0)$ of
$W_{-1}$. -/
theorem nuArg_ge_neg_exp_neg_one_iff {N : ℕ} (hN : 1 ≤ N) {C : ℝ} (hC : 0 < C) :
    -Real.exp (-1) ≤ nuArg N C ↔
      C * Real.sqrt ((N : ℝ) + 1) ≤ (12 * (N : ℝ) / (Real.pi * Real.exp 1)) ^ N := by
  rw [nuArg_def]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hpi : 0 < Real.pi := Real.pi_pos
  have hX_pos : 0 < C * Real.sqrt ((N : ℝ) + 1) := by positivity
  have hcoef_pos : 0 < Real.pi / (12 * (N : ℝ)) := by positivity
  have hrhs_pos : 0 < 12 * (N : ℝ) / (Real.pi * Real.exp 1) := by positivity
  have hN_ne : N ≠ 0 := by omega
  have h1 :
      -Real.exp (-1) ≤
          -(Real.pi / (12 * (N : ℝ))) * (C * Real.sqrt ((N : ℝ) + 1)) ^ ((1 : ℝ) / (N : ℝ)) ↔
        (C * Real.sqrt ((N : ℝ) + 1)) ^ ((1 : ℝ) / (N : ℝ)) ≤
          12 * (N : ℝ) / (Real.pi * Real.exp 1) := by
    rw [neg_mul, neg_le_neg_iff, Real.exp_neg]
    constructor <;> intro h
    · have hdiv : (C * Real.sqrt ((N : ℝ) + 1)) ^ ((1 : ℝ) / (N : ℝ)) ≤
          (Real.exp 1)⁻¹ / (Real.pi / (12 * (N : ℝ))) := (le_div_iff₀' hcoef_pos).mpr h
      refine hdiv.trans_eq ?_
      field_simp [hpi.ne', hN_pos.ne']
    · have hmul : (Real.pi / (12 * (N : ℝ))) *
          (C * Real.sqrt ((N : ℝ) + 1)) ^ ((1 : ℝ) / (N : ℝ)) ≤
          (Real.pi / (12 * (N : ℝ))) * (12 * (N : ℝ) / (Real.pi * Real.exp 1)) :=
        mul_le_mul_of_nonneg_left h hcoef_pos.le
      refine hmul.trans_eq ?_
      field_simp [hpi.ne', hN_pos.ne']
  have hpow :
      ((C * Real.sqrt ((N : ℝ) + 1)) ^ ((1 : ℝ) / (N : ℝ))) ^ N =
        C * Real.sqrt ((N : ℝ) + 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le, one_div_mul_cancel hN_pos.ne',
      Real.rpow_one]
  rw [h1]
  calc
    (C * Real.sqrt ((N : ℝ) + 1)) ^ ((1 : ℝ) / (N : ℝ)) ≤
        12 * (N : ℝ) / (Real.pi * Real.exp 1)
      ↔ ((C * Real.sqrt ((N : ℝ) + 1)) ^ ((1 : ℝ) / (N : ℝ))) ^ N ≤
          (12 * (N : ℝ) / (Real.pi * Real.exp 1)) ^ N :=
        (pow_le_pow_iff_left₀ (by positivity) hrhs_pos.le hN_ne).symm
    _ ↔ C * Real.sqrt ((N : ℝ) + 1) ≤ (12 * (N : ℝ) / (Real.pi * Real.exp 1)) ^ N := by
        rw [hpow]

/-- When `nuArg N C ≥ -exp (-1)` (for `N ≥ 1`, `C > 0`), the threshold `nu N C` is at least `1`. -/
theorem one_le_nu_of_mem_dom {N : ℕ} (hN : 1 ≤ N) {C : ℝ} (hC : 0 < C)
    (hdom : -Real.exp (-1) ≤ nuArg N C) : 1 ≤ nu N C := by
  rw [nu_def]
  have hW : lambertWNeg (nuArg N C) ≤ -1 :=
    lambertWNeg_le_neg_one hdom (nuArg_neg hN hC)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hpi : 0 < Real.pi := Real.pi_pos
  have hW_ne : lambertWNeg (nuArg N C) ≠ 0 := by linarith
  have hpos :
      0 < (3 / 2 : ℝ) * ((2 * (N : ℝ) / Real.pi) * lambertWNeg (nuArg N C)) ^ 2 := by
    positivity
  exact Nat.succ_le_of_lt (Nat.ceil_pos.mpr hpos)

/-- For `N ≥ 1` and `C > 0`, the domain-extended threshold `nuExtended N C` is at least `1`. -/
theorem one_le_nuExtended {N : ℕ} (hN : 1 ≤ N) {C : ℝ} (hC : 0 < C) : 1 ≤ nuExtended N C := by
  rw [nuExtended_def]
  split_ifs with hdom
  · exact one_le_nu_of_mem_dom hN hC hdom
  · exact le_rfl

/-- Simplification of `nuExtended N C` when `nuArg N C` lies in $[-e^{-1}, 0)$. -/
@[simp]
theorem nuExtended_of_mem_dom {N : ℕ} {C : ℝ} (hdom : -Real.exp (-1) ≤ nuArg N C) :
    nuExtended N C = nu N C := by
  rw [nuExtended_def, ite_eq_left]
  exact hdom

/-- Simplification of `nuExtended N C` when `nuArg N C < -e^{-1}`. -/
@[simp]
theorem nuExtended_of_lt {N : ℕ} {C : ℝ} (hlt : nuArg N C < -Real.exp (-1)) :
    nuExtended N C = 1 := by
  rw [nuExtended_def, ite_eq_right]
  exact hlt.not_ge

private theorem nu_le_iff_le_lambertWNeg {N n : ℕ} (hN : 1 ≤ N) {C : ℝ} (hC : 0 < C)
    (hdom : -Real.exp (-1) ≤ nuArg N C) :
    nu N C ≤ n ↔ -(Real.pi / (2 * (N : ℝ))) * Real.sqrt (2 * (n : ℝ) / 3) ≤
      lambertWNeg (nuArg N C) := by
  rw [nu_def, Nat.ceil_le]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hpi : 0 < Real.pi := Real.pi_pos
  have hW : lambertWNeg (nuArg N C) ≤ -1 :=
    lambertWNeg_le_neg_one hdom (nuArg_neg hN hC)
  have hnegW_pos : 0 < -lambertWNeg (nuArg N C) := by linarith
  have hcoef_pos : 0 < 2 * (N : ℝ) / Real.pi := by positivity
  set A : ℝ := (2 * (N : ℝ) / Real.pi) * (-lambertWNeg (nuArg N C))
  have hA_pos : 0 < A := mul_pos hcoef_pos hnegW_pos
  have hsq_eq : ((2 * (N : ℝ) / Real.pi) * lambertWNeg (nuArg N C)) ^ 2 = A ^ 2 := by
    dsimp [A]; ring
  rw [hsq_eq]
  have h1 : (3 / 2 : ℝ) * A ^ 2 ≤ (n : ℝ) ↔ A ^ 2 ≤ 2 * (n : ℝ) / 3 := by
    constructor <;> intro h <;> linarith
  have hn_nn : 0 ≤ 2 * (n : ℝ) / 3 := by positivity
  have h2 : A ^ 2 ≤ 2 * (n : ℝ) / 3 ↔ A ≤ Real.sqrt (2 * (n : ℝ) / 3) := by
    constructor
    · intro h
      calc A = Real.sqrt (A ^ 2) := (Real.sqrt_sq hA_pos.le).symm
        _ ≤ Real.sqrt (2 * (n : ℝ) / 3) := Real.sqrt_le_sqrt h
    · intro h
      calc A ^ 2 ≤ (Real.sqrt (2 * (n : ℝ) / 3)) ^ 2 :=
            pow_le_pow_left₀ hA_pos.le h 2
        _ = 2 * (n : ℝ) / 3 := Real.sq_sqrt hn_nn
  have h3 :
      A ≤ Real.sqrt (2 * (n : ℝ) / 3) ↔
        -(Real.pi / (2 * (N : ℝ))) * Real.sqrt (2 * (n : ℝ) / 3) ≤
          lambertWNeg (nuArg N C) := by
    dsimp [A]
    constructor <;> intro h
    · have hm : (Real.pi / (2 * (N : ℝ))) *
          ((2 * (N : ℝ) / Real.pi) * (-lambertWNeg (nuArg N C))) ≤
          (Real.pi / (2 * (N : ℝ))) * Real.sqrt (2 * (n : ℝ) / 3) :=
        mul_le_mul_of_nonneg_left h (by positivity)
      have hcancel : (Real.pi / (2 * (N : ℝ))) *
          ((2 * (N : ℝ) / Real.pi) * (-lambertWNeg (nuArg N C))) =
          -lambertWNeg (nuArg N C) := by
        field_simp [hpi.ne', hN_pos.ne']
      rw [hcancel] at hm
      linarith
    · have hle : -lambertWNeg (nuArg N C) ≤
          (Real.pi / (2 * (N : ℝ))) * Real.sqrt (2 * (n : ℝ) / 3) := by linarith
      have hm : (2 * (N : ℝ) / Real.pi) * (-lambertWNeg (nuArg N C)) ≤
          (2 * (N : ℝ) / Real.pi) * ((Real.pi / (2 * (N : ℝ))) * Real.sqrt (2 * (n : ℝ) / 3)) :=
        mul_le_mul_of_nonneg_left hle hcoef_pos.le
      refine hm.trans_eq ?_
      field_simp [hpi.ne', hN_pos.ne']
  exact h1.trans (h2.trans h3)

private theorem lt_nu_iff_lambertWNeg_lt {N n : ℕ} (hN : 1 ≤ N) {C : ℝ} (hC : 0 < C)
    (hdom : -Real.exp (-1) ≤ nuArg N C) :
    n < nu N C ↔
      lambertWNeg (nuArg N C) < -(Real.pi / (2 * (N : ℝ))) * Real.sqrt (2 * (n : ℝ) / 3) := by
  rw [← not_le, ← not_le, nu_le_iff_le_lambertWNeg hN hC hdom]

private theorem nuArg_le_mul_exp_iff_exp_neg_le {N n : ℕ} (hN : 1 ≤ N) {C : ℝ} (hC : 0 < C)
    (hn1 : 1 ≤ n) :
    nuArg N C ≤
        (-(Real.pi / (2 * (N : ℝ))) * Real.sqrt (2 * (n : ℝ) / 3)) *
          Real.exp (-(Real.pi / (2 * (N : ℝ))) * Real.sqrt (2 * (n : ℝ) / 3)) ↔
      Real.exp (-(Real.pi / 2) * Real.sqrt (2 * (n : ℝ) / 3)) ≤
        C * Real.sqrt ((N : ℝ) + 1) / (Real.sqrt (24 * (n : ℝ))) ^ N := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hpi : 0 < Real.pi := Real.pi_pos
  set w : ℝ := -(Real.pi / (2 * (N : ℝ))) * Real.sqrt (2 * (n : ℝ) / 3)
  have hNw : (N : ℝ) * w = -(Real.pi / 2) * Real.sqrt (2 * (n : ℝ) / 3) := by
    dsimp [w]
    field_simp [hN_pos.ne']
  have hexpN : (Real.exp w) ^ N = Real.exp (-(Real.pi / 2) * Real.sqrt (2 * (n : ℝ) / 3)) := by
    rw [← Real.exp_nat_mul, hNw]
  have hN_ne : N ≠ 0 := by omega
  have hsqrt_eq : 6 * Real.sqrt (2 * (n : ℝ) / 3) = Real.sqrt (24 * (n : ℝ)) := by
    have h6 : (6 : ℝ) = Real.sqrt 36 := by
      rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h6, ← Real.sqrt_mul (by norm_num)]
    congr 1
    ring
  have hsq_pos : 0 < (Real.sqrt (24 * (n : ℝ))) ^ N := by positivity
  have hX_pos : 0 < C * Real.sqrt ((N : ℝ) + 1) := by positivity
  have hLHS_nn : 0 ≤ Real.sqrt (24 * (n : ℝ)) * Real.exp w := by positivity
  have hRHS_nn : 0 ≤ (C * Real.sqrt ((N : ℝ) + 1)) ^ ((1 : ℝ) / (N : ℝ)) := by positivity
  have h1 :
      nuArg N C ≤ w * Real.exp w ↔
        Real.sqrt (24 * (n : ℝ)) * Real.exp w ≤
          (C * Real.sqrt ((N : ℝ) + 1)) ^ ((1 : ℝ) / (N : ℝ)) := by
    rw [nuArg_def]
    have hcoef : 0 < Real.pi / (12 * (N : ℝ)) := by positivity
    have hnegw : -w = (Real.pi / (12 * (N : ℝ))) * Real.sqrt (24 * (n : ℝ)) := by
      rw [← hsqrt_eq]
      dsimp [w]
      field_simp [hN_pos.ne']
      ring
    rw [← neg_le_neg_iff]
    have hlhs : -(w * Real.exp w) =
        (Real.pi / (12 * (N : ℝ))) * (Real.sqrt (24 * (n : ℝ)) * Real.exp w) := by
      calc -(w * Real.exp w) = (-w) * Real.exp w := by ring
        _ = (Real.pi / (12 * (N : ℝ))) * (Real.sqrt (24 * (n : ℝ)) * Real.exp w) := by
            rw [hnegw, mul_assoc]
    have hrhs : -(-(Real.pi / (12 * (N : ℝ))) *
          (C * Real.sqrt ((N : ℝ) + 1)) ^ ((1 : ℝ) / (N : ℝ))) =
        (Real.pi / (12 * (N : ℝ))) * (C * Real.sqrt ((N : ℝ) + 1)) ^ ((1 : ℝ) / (N : ℝ)) := by
      ring
    rw [hlhs, hrhs]
    exact mul_le_mul_iff_right₀ hcoef
  have h2 :
      Real.sqrt (24 * (n : ℝ)) * Real.exp w ≤
          (C * Real.sqrt ((N : ℝ) + 1)) ^ ((1 : ℝ) / (N : ℝ)) ↔
        (Real.sqrt (24 * (n : ℝ))) ^ N * Real.exp (-(Real.pi / 2) * Real.sqrt (2 * (n : ℝ) / 3)) ≤
          C * Real.sqrt ((N : ℝ) + 1) := by
    rw [← pow_le_pow_iff_left₀ hLHS_nn hRHS_nn hN_ne, mul_pow, hexpN]
    have hpow :
        ((C * Real.sqrt ((N : ℝ) + 1)) ^ ((1 : ℝ) / (N : ℝ))) ^ N =
          C * Real.sqrt ((N : ℝ) + 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le, one_div_mul_cancel hN_pos.ne',
        Real.rpow_one]
    rw [hpow]
  rw [h1, h2, le_div_iff₀' hsq_pos]

/-- Lower-branch criterion for `nu N C ≤ n` from the Lambert $W_{-1}$ inequality
$x \le w e^w$ (requiring $w \le -1$). -/
theorem nu_le_of_le_mul_exp {N n : ℕ} (hN : 1 ≤ N) {C : ℝ} (hC : 0 < C)
    (hdom : -Real.exp (-1) ≤ nuArg N C)
    (hw1 : -(Real.pi / (2 * (N : ℝ))) * Real.sqrt (2 * (n : ℝ) / 3) ≤ -1)
    (hle : nuArg N C ≤
      (-(Real.pi / (2 * (N : ℝ))) * Real.sqrt (2 * (n : ℝ) / 3)) *
        Real.exp (-(Real.pi / (2 * (N : ℝ))) * Real.sqrt (2 * (n : ℝ) / 3))) :
    nu N C ≤ n := by
  rw [nu_le_iff_le_lambertWNeg hN hC hdom,
    le_lambertWNeg_iff hdom (nuArg_neg hN hC) hw1]
  exact hle

/-- Lower-branch criterion for `n < nu N C` from the strict Lambert $W_{-1}$ inequality
$w e^w < x$. -/
theorem lt_nu_of_mul_exp_lt {N n : ℕ} (hN : 1 ≤ N) {C : ℝ} (hC : 0 < C)
    (hdom : -Real.exp (-1) ≤ nuArg N C)
    (hlt : (-(Real.pi / (2 * (N : ℝ))) * Real.sqrt (2 * (n : ℝ) / 3)) *
        Real.exp (-(Real.pi / (2 * (N : ℝ))) * Real.sqrt (2 * (n : ℝ) / 3)) <
      nuArg N C) :
    n < nu N C := by
  rw [lt_nu_iff_lambertWNeg_lt hN hC hdom]
  by_cases hw1 : -(Real.pi / (2 * (N : ℝ))) * Real.sqrt (2 * (n : ℝ) / 3) ≤ -1
  · exact (lambertWNeg_lt_iff hdom (nuArg_neg hN hC) hw1).mpr hlt
  · push Not at hw1
    exact (lambertWNeg_le_neg_one hdom (nuArg_neg hN hC)).trans_lt hw1

/-- Exponential-decay bound for $n \ge \nu_N(C)$ when `nuArg N C` is in $[-e^{-1}, 0)$. -/
theorem exp_neg_le_of_nu_le {N n : ℕ} (hN : 1 ≤ N) {C : ℝ} (hC : 0 < C)
    (hdom : -Real.exp (-1) ≤ nuArg N C) (hn : nu N C ≤ n) :
    Real.exp (-(Real.pi / 2) * Real.sqrt (2 * (n : ℝ) / 3)) ≤
      C * Real.sqrt ((N : ℝ) + 1) / (Real.sqrt (24 * (n : ℝ))) ^ N := by
  have hn1 : 1 ≤ n := (one_le_nu_of_mem_dom hN hC hdom).trans hn
  have hw : -(Real.pi / (2 * (N : ℝ))) * Real.sqrt (2 * (n : ℝ) / 3) ≤
      lambertWNeg (nuArg N C) :=
    (nu_le_iff_le_lambertWNeg hN hC hdom).mp hn
  have hmul : nuArg N C ≤
      (-(Real.pi / (2 * (N : ℝ))) * Real.sqrt (2 * (n : ℝ) / 3)) *
        Real.exp (-(Real.pi / (2 * (N : ℝ))) * Real.sqrt (2 * (n : ℝ) / 3)) :=
    le_mul_exp_of_le_lambertWNeg hdom (nuArg_neg hN hC) hw
  exact (nuArg_le_mul_exp_iff_exp_neg_le hN hC hn1).mp hmul

/-- Exponential-decay bound for $n \ge 1$ and $n \ge \mathrm{nuExtended}\ N\ C$,
without requiring `nuArg N C ≥ -exp (-1)`. -/
theorem exp_neg_le_of_nuExtended_le {N n : ℕ} (hN : 1 ≤ N) {C : ℝ} (hC : 0 < C)
    (hn1 : 1 ≤ n) (hn : nuExtended N C ≤ n) :
    Real.exp (-(Real.pi / 2) * Real.sqrt (2 * (n : ℝ) / 3)) ≤
      C * Real.sqrt ((N : ℝ) + 1) / (Real.sqrt (24 * (n : ℝ))) ^ N := by
  rw [nuExtended_def] at hn
  split_ifs at hn with hdom
  · exact exp_neg_le_of_nu_le hN hC hdom hn
  · push Not at hdom
    set w : ℝ := -(Real.pi / (2 * (N : ℝ))) * Real.sqrt (2 * (n : ℝ) / 3)
    have hmin : -Real.exp (-1) ≤ w * Real.exp w := by
      have hexp : -w ≤ Real.exp (-1 - w) := by linarith [Real.add_one_le_exp (-1 - w)]
      rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos w)] at hexp
      linarith
    exact (nuArg_le_mul_exp_iff_exp_neg_le hN hC hn1).mp (hdom.le.trans hmin)

/-- Threshold `nu N C ≤ n` deduced directly from the exponential-decay inequality when
$w \le -1$. -/
theorem nu_le_of_exp_neg_le {N n : ℕ} (hN : 1 ≤ N) {C : ℝ} (hC : 0 < C) (hn1 : 1 ≤ n)
    (hdom : -Real.exp (-1) ≤ nuArg N C)
    (hw1 : -(Real.pi / (2 * (N : ℝ))) * Real.sqrt (2 * (n : ℝ) / 3) ≤ -1)
    (hle : Real.exp (-(Real.pi / 2) * Real.sqrt (2 * (n : ℝ) / 3)) ≤
      C * Real.sqrt ((N : ℝ) + 1) / (Real.sqrt (24 * (n : ℝ))) ^ N) :
    nu N C ≤ n :=
  nu_le_of_le_mul_exp hN hC hdom hw1 ((nuArg_le_mul_exp_iff_exp_neg_le hN hC hn1).mpr hle)

/-- Strict threshold `n < nu N C` deduced directly from the reversed strict exponential
inequality. -/
theorem lt_nu_of_lt_exp_neg {N n : ℕ} (hN : 1 ≤ N) {C : ℝ} (hC : 0 < C) (hn1 : 1 ≤ n)
    (hdom : -Real.exp (-1) ≤ nuArg N C)
    (hlt : C * Real.sqrt ((N : ℝ) + 1) / (Real.sqrt (24 * (n : ℝ))) ^ N <
      Real.exp (-(Real.pi / 2) * Real.sqrt (2 * (n : ℝ) / 3))) :
    n < nu N C := by
  refine lt_nu_of_mul_exp_lt hN hC hdom ?_
  by_contra hle
  push Not at hle
  have hbad := (nuArg_le_mul_exp_iff_exp_neg_le hN hC hn1).mp hle
  linarith

/-! ### Coefficient signs and strict monotonicity of `|c_m|` -/

private theorem coeffTerm_pos {m k : ℕ} (hk : k ≤ (m + 1) / 2) : 0 < coeffTerm m k := by
  rw [coeffTerm]
  have hch : 0 < (m + 1).choose k := Nat.choose_pos (by omega)
  have hnum : 0 < m + 1 - k := by omega
  have hfac : 0 < Nat.factorial (m + 1 - 2 * k) := Nat.factorial_pos _
  have hpi : 0 < Real.pi / 6 := by positivity [Real.pi_pos]
  have hz : 0 < (Real.pi / 6) ^ ((m : ℤ) - 2 * (k : ℤ)) := zpow_pos hpi _
  positivity

private theorem coeffSum_pos (m : ℕ) : 0 < coeffSum m := by
  rw [coeffSum]
  refine Finset.sum_pos (fun k hk ↦ ?_) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  exact coeffTerm_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))

/-- Every normalized coefficient $(-1)^m c_m$ is strictly positive. -/
theorem neg_one_pow_mul_coeffC_pos (m : ℕ) : 0 < (-1 : ℝ) ^ m * coeffC m := by
  rw [coeffC_eq_coeffSum]
  have hsq : (-1 : ℝ) ^ m * ((-1 : ℝ) ^ m / (4 * Real.sqrt 6) ^ m) = 1 / (4 * Real.sqrt 6) ^ m := by
    have h1 : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
      rw [← mul_pow]
      norm_num
    rw [mul_div_assoc', h1]
  have hmul :
      (-1 : ℝ) ^ m * (((-1 : ℝ) ^ m / (4 * Real.sqrt 6) ^ m) * coeffSum m) =
        coeffSum m / (4 * Real.sqrt 6) ^ m := by
    rw [← mul_assoc, hsq, one_div, inv_mul_eq_div]
  rw [hmul]
  have hden : 0 < (4 * Real.sqrt 6) ^ m := by positivity
  exact div_pos (coeffSum_pos m) hden

/-- Every even-indexed asymptotic coefficient $c_{2m}$ is strictly positive. -/
theorem coeffC_two_mul_pos (m : ℕ) : 0 < coeffC (2 * m) := by
  have h := neg_one_pow_mul_coeffC_pos (2 * m)
  have hpow : (-1 : ℝ) ^ (2 * m) = 1 := by simp [pow_mul]
  rwa [hpow, one_mul] at h

/-- Every odd-indexed asymptotic coefficient $c_{2m+1}$ is strictly negative. -/
theorem coeffC_two_mul_add_one_neg (m : ℕ) : coeffC (2 * m + 1) < 0 := by
  have h := neg_one_pow_mul_coeffC_pos (2 * m + 1)
  have hpow : (-1 : ℝ) ^ (2 * m + 1) = -1 := by simp [pow_add, pow_mul]
  rw [hpow, neg_one_mul] at h
  linarith

/-- Absolute value of $c_m$ expressed via its sign: $|c_m| = (-1)^m c_m$. -/
theorem abs_coeffC_eq (m : ℕ) : |coeffC m| = (-1 : ℝ) ^ m * coeffC m := by
  have hpos : 0 < (-1 : ℝ) ^ m * coeffC m := neg_one_pow_mul_coeffC_pos m
  have habs : |(-1 : ℝ) ^ m * coeffC m| = |coeffC m| := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rw [← habs, abs_of_pos hpos]

/-- Absolute value of even-indexed asymptotic coefficients: $|c_{2m}| = c_{2m}$. -/
@[simp]
theorem abs_coeffC_two_mul (m : ℕ) : |coeffC (2 * m)| = coeffC (2 * m) :=
  abs_of_pos (coeffC_two_mul_pos m)

/-- Absolute value of odd-indexed asymptotic coefficients: $|c_{2m+1}| = -c_{2m+1}$. -/
@[simp]
theorem abs_coeffC_two_mul_add_one (m : ℕ) :
    |coeffC (2 * m + 1)| = -coeffC (2 * m + 1) :=
  abs_of_neg (coeffC_two_mul_add_one_neg m)

private theorem abs_coeffC_eq_coeffSum (m : ℕ) :
    |coeffC m| = coeffSum m / (4 * Real.sqrt 6) ^ m := by
  rw [abs_coeffC_eq, coeffC_eq_coeffSum]
  have hpow : (-1 : ℝ) ^ m * ((-1 : ℝ) ^ m / (4 * Real.sqrt 6) ^ m) =
      1 / (4 * Real.sqrt 6) ^ m := by
    have h1 : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
      rw [← mul_pow]; norm_num
    rw [mul_div_assoc', h1]
  rw [← mul_assoc, hpow, one_div, inv_mul_eq_div]

/-- Absolute value of even-index rescaled coefficients $|\widetilde{c}_{2m}|$. -/
theorem abs_tildeCoeff_two_mul (m : ℕ) :
    |tildeCoeff (2 * m)| =
      ∑ k ∈ Finset.range (m + 1),
        (((2 * m + 1).choose k : ℝ) * ((2 * m + 1 - k : ℕ) : ℝ) /
          ((Nat.factorial (2 * m + 1 - 2 * k) : ℕ) : ℝ)) *
        (Real.pi / 6) ^ (2 * m - 2 * k) := by
  rw [tildeCoeff_def, abs_mul, abs_of_nonneg (by positivity), abs_coeffC_eq,
    show (-1 : ℝ) ^ (2 * m) = 1 by simp [pow_mul], one_mul, ← tildeCoeff_def,
    tildeCoeff_two_mul]

/-- Absolute value of odd-index rescaled coefficients $|\widetilde{c}_{2m+1}|$. -/
theorem abs_tildeCoeff_two_mul_add_one (m : ℕ) :
    |tildeCoeff (2 * m + 1)| =
      ∑ k ∈ Finset.range (m + 2),
        (((2 * m + 2).choose k : ℝ) * ((2 * m + 2 - k : ℕ) : ℝ) /
          ((Nat.factorial (2 * m + 2 - 2 * k) : ℕ) : ℝ)) *
        (Real.pi / 6) ^ ((2 * m + 1 : ℤ) - 2 * (k : ℤ)) := by
  rw [tildeCoeff_def, abs_mul, abs_of_nonneg (by positivity), abs_coeffC_eq,
    show (-1 : ℝ) ^ (2 * m + 1) = -1 by simp [pow_add, pow_mul], neg_one_mul, mul_neg,
    ← tildeCoeff_def, tildeCoeff_two_mul_add_one, neg_neg]

private theorem coeffTerm_two_mul_le {m k : ℕ} (hm : 1 ≤ m) (hk : k ≤ m) :
    coeffTerm (2 * m) k ≤ (Real.pi / 2) * coeffTerm (2 * m - 1) k := by
  rw [coeffTerm, coeffTerm]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi6_ne : Real.pi / 6 ≠ 0 := by positivity
  have h2m_sub : 2 * m - 1 + 1 = 2 * m := by omega
  have h2mk_pos : 0 < 2 * m - k := by omega
  have h2mk1_pos : 0 < 2 * m + 1 - k := by omega
  have h2m2k1_pos : 0 < 2 * m + 1 - 2 * k := by omega
  have hch_nat :
      (2 * m).choose k * (2 * m + 1) = (2 * m + 1).choose k * (2 * m + 1 - k) :=
    Nat.choose_mul_succ_eq (2 * m) k
  have hch_real :
      ((2 * m + 1).choose k : ℝ) * ((2 * m + 1 - k : ℕ) : ℝ) =
        ((2 * m).choose k : ℝ) * ((2 * m + 1 : ℕ) : ℝ) := by
    exact_mod_cast hch_nat.symm
  have hfac_nat :
      Nat.factorial (2 * m + 1 - 2 * k) =
        (2 * m + 1 - 2 * k) * Nat.factorial (2 * m - 2 * k) := by
    have hsucc : 2 * m + 1 - 2 * k = (2 * m - 2 * k) + 1 := by omega
    rw [hsucc, Nat.factorial_succ]
  have hfac_real :
      ((Nat.factorial (2 * m + 1 - 2 * k) : ℕ) : ℝ) =
        ((2 * m + 1 - 2 * k : ℕ) : ℝ) * ((Nat.factorial (2 * m - 2 * k) : ℕ) : ℝ) := by
    exact_mod_cast hfac_nat
  have hzpow :
      (Real.pi / 6) ^ (2 * (m : ℤ) - 2 * (k : ℤ)) =
        (Real.pi / 6) * (Real.pi / 6) ^ (((2 * m - 1 : ℕ) : ℤ) - 2 * (k : ℤ)) := by
    have hexp :
        2 * (m : ℤ) - 2 * (k : ℤ) = 1 + (((2 * m - 1 : ℕ) : ℤ) - 2 * (k : ℤ)) := by
      omega
    rw [hexp, zpow_add₀ hpi6_ne, zpow_one]
  have hbound_nat : 2 * m + 1 ≤ 3 * ((2 * m - k) * (2 * m + 1 - 2 * k)) := by
    have h1 : m ≤ 2 * m - k := by omega
    have h2 : 1 ≤ 2 * m + 1 - 2 * k := by omega
    nlinarith
  have hbound_real :
      ((2 * m + 1 : ℕ) : ℝ) / (((2 * m - k : ℕ) : ℝ) * ((2 * m + 1 - 2 * k : ℕ) : ℝ)) ≤ 3 := by
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast hbound_nat
  have hterm_pos :
      0 < (((2 * m).choose k : ℝ) * ((2 * m - k : ℕ) : ℝ) /
        ((Nat.factorial (2 * m - 2 * k) : ℕ) : ℝ)) *
        (Real.pi / 6) ^ (((2 * m - 1 : ℕ) : ℤ) - 2 * (k : ℤ)) := by
    have hch0 : 0 < (2 * m).choose k := Nat.choose_pos (by omega)
    have hfac0 : 0 < Nat.factorial (2 * m - 2 * k) := Nat.factorial_pos _
    have hz0 : 0 < (Real.pi / 6) ^ (((2 * m - 1 : ℕ) : ℤ) - 2 * (k : ℤ)) :=
      zpow_pos (by positivity) _
    positivity
  have hid :
      (((2 * m + 1).choose k : ℝ) * ((2 * m + 1 - k : ℕ) : ℝ) /
        ((Nat.factorial (2 * m + 1 - 2 * k) : ℕ) : ℝ)) *
        (Real.pi / 6) ^ (2 * (m : ℤ) - 2 * (k : ℤ)) =
      (Real.pi / 6) *
        (((2 * m + 1 : ℕ) : ℝ) / (((2 * m - k : ℕ) : ℝ) * ((2 * m + 1 - 2 * k : ℕ) : ℝ))) *
        ((((2 * m).choose k : ℝ) * ((2 * m - k : ℕ) : ℝ) /
          ((Nat.factorial (2 * m - 2 * k) : ℕ) : ℝ)) *
          (Real.pi / 6) ^ (((2 * m - 1 : ℕ) : ℤ) - 2 * (k : ℤ))) := by
    rw [hch_real, hfac_real, hzpow]
    have hfac_ne : ((Nat.factorial (2 * m - 2 * k) : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.factorial_pos (2 * m - 2 * k)).ne'
    have h1_ne : ((2 * m - k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast h2mk_pos.ne'
    have h2_ne : ((2 * m + 1 - 2 * k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast h2m2k1_pos.ne'
    field_simp [hfac_ne, h1_ne, h2_ne]
  rw [h2m_sub]
  push_cast
  rw [hid]
  calc
    (Real.pi / 6) *
        (((2 * m + 1 : ℕ) : ℝ) / (((2 * m - k : ℕ) : ℝ) * ((2 * m + 1 - 2 * k : ℕ) : ℝ))) *
        ((((2 * m).choose k : ℝ) * ((2 * m - k : ℕ) : ℝ) /
          ((Nat.factorial (2 * m - 2 * k) : ℕ) : ℝ)) *
          (Real.pi / 6) ^ (((2 * m - 1 : ℕ) : ℤ) - 2 * (k : ℤ)))
      ≤ (Real.pi / 6) * 3 *
          ((((2 * m).choose k : ℝ) * ((2 * m - k : ℕ) : ℝ) /
            ((Nat.factorial (2 * m - 2 * k) : ℕ) : ℝ)) *
            (Real.pi / 6) ^ (((2 * m - 1 : ℕ) : ℤ) - 2 * (k : ℤ))) := by
        gcongr
    _ = (Real.pi / 2) *
          ((((2 * m).choose k : ℝ) * ((2 * m - k : ℕ) : ℝ) /
            ((Nat.factorial (2 * m - 2 * k) : ℕ) : ℝ)) *
            (Real.pi / 6) ^ (((2 * m - 1 : ℕ) : ℤ) - 2 * (k : ℤ))) := by ring

/-- Strict monotonicity step from odd index $2m-1$ to even index $2m$ for $m \ge 1$. -/
theorem abs_coeffC_two_mul_lt_two_mul_sub_one {m : ℕ} (hm : 1 ≤ m) :
    |coeffC (2 * m)| < |coeffC (2 * m - 1)| := by
  rw [abs_coeffC_eq_coeffSum, abs_coeffC_eq_coeffSum]
  have hsum_le : coeffSum (2 * m) ≤ (Real.pi / 2) * coeffSum (2 * m - 1) := by
    rw [coeffSum, coeffSum]
    have hr1 : (2 * m + 1) / 2 + 1 = m + 1 := by omega
    have hr2 : (2 * m - 1 + 1) / 2 + 1 = m + 1 := by omega
    rw [hr1, hr2, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    exact coeffTerm_two_mul_le hm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  have hpow_eq :
      (4 * Real.sqrt 6) ^ (2 * m) = (4 * Real.sqrt 6) * (4 * Real.sqrt 6) ^ (2 * m - 1) := by
    have hsucc : 2 * m = (2 * m - 1) + 1 := by omega
    conv_lhs => rw [hsucc, pow_succ']
  have hsqrt_gt : 1 < Real.sqrt 6 := by
    have h : (1 : ℝ) ^ 2 < 6 := by norm_num
    simpa using Real.sqrt_lt_sqrt (by norm_num) h
  have hratio_lt : (Real.pi / 2) / (4 * Real.sqrt 6) < 1 := by
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    have hden_pos : 0 < 4 * Real.sqrt 6 := by positivity
    rw [div_lt_one hden_pos]
    linarith
  have hprev_pos : 0 < coeffSum (2 * m - 1) / (4 * Real.sqrt 6) ^ (2 * m - 1) :=
    div_pos (coeffSum_pos _) (by positivity)
  calc
    coeffSum (2 * m) / (4 * Real.sqrt 6) ^ (2 * m)
      ≤ ((Real.pi / 2) * coeffSum (2 * m - 1)) /
          ((4 * Real.sqrt 6) * (4 * Real.sqrt 6) ^ (2 * m - 1)) := by
        rw [hpow_eq]
        exact div_le_div_of_nonneg_right hsum_le (by positivity)
    _ = ((Real.pi / 2) / (4 * Real.sqrt 6)) *
          (coeffSum (2 * m - 1) / (4 * Real.sqrt 6) ^ (2 * m - 1)) := by ring
    _ < 1 * (coeffSum (2 * m - 1) / (4 * Real.sqrt 6) ^ (2 * m - 1)) :=
        mul_lt_mul_of_pos_right hratio_lt hprev_pos
    _ = coeffSum (2 * m - 1) / (4 * Real.sqrt 6) ^ (2 * m - 1) := one_mul _

private theorem coeffTerm_two_mul_add_one_last (m : ℕ) :
    coeffTerm (2 * m + 1) (m + 1) = (72 / Real.pi ^ 2) * coeffTerm (2 * m + 1) m := by
  rw [coeffTerm, coeffTerm]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hpi6 : Real.pi / 6 ≠ 0 := by positivity
  have hch :
      (2 * m + 2).choose (m + 1) * (m + 1) = (2 * m + 2).choose m * (m + 2) := by
    have h := Nat.choose_succ_right_eq (2 * m + 2) m
    have hsub : 2 * m + 2 - m = m + 2 := by omega
    rwa [hsub] at h
  have hch_real :
      ((2 * m + 2).choose (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) =
        ((2 * m + 2).choose m : ℝ) * ((m + 2 : ℕ) : ℝ) := by
    exact_mod_cast hch
  rw [show 2 * m + 1 + 1 = 2 * m + 2 by omega,
    show 2 * m + 2 - (m + 1) = m + 1 by omega,
    show 2 * m + 2 - 2 * (m + 1) = 0 by omega,
    show 2 * m + 2 - m = m + 2 by omega,
    show 2 * m + 2 - 2 * m = 2 by omega]
  push_cast at hch_real ⊢
  rw [show (2 * (m : ℤ) + 1 - 2 * ((m : ℤ) + 1)) = -1 by ring,
    show (2 * (m : ℤ) + 1 - 2 * (m : ℤ)) = 1 by ring,
    zpow_neg_one, zpow_one, Nat.factorial_zero, show Nat.factorial 2 = 2 by decide, hch_real]
  field_simp [hpi]
  ring

private theorem coeffTerm_two_mul_add_one_le {m k : ℕ} (hk : k ≤ m) :
    coeffTerm (2 * m + 1) k ≤ (Real.pi / 6) * coeffTerm (2 * m) k := by
  rw [coeffTerm, coeffTerm]
  have hpi6 : Real.pi / 6 ≠ 0 := by positivity
  have h1 : 2 * m + 1 + 1 = 2 * m + 2 := by omega
  have h2mk_pos : 0 < 2 * m + 1 - k := by omega
  have hmk_pos : 0 < m + 1 - k := by omega
  have hch_nat :
      (2 * m + 1).choose k * (2 * m + 2) = (2 * m + 2).choose k * (2 * m + 2 - k) :=
    Nat.choose_mul_succ_eq (2 * m + 1) k
  have hch_real :
      ((2 * m + 2).choose k : ℝ) * ((2 * m + 2 - k : ℕ) : ℝ) =
        ((2 * m + 1).choose k : ℝ) * ((2 * m + 2 : ℕ) : ℝ) := by
    exact_mod_cast hch_nat.symm
  have hfac_nat :
      Nat.factorial (2 * m + 2 - 2 * k) =
        (2 * m + 2 - 2 * k) * Nat.factorial (2 * m + 1 - 2 * k) := by
    have hsucc : 2 * m + 2 - 2 * k = (2 * m + 1 - 2 * k) + 1 := by omega
    rw [hsucc, Nat.factorial_succ]
  have hfac_real :
      ((Nat.factorial (2 * m + 2 - 2 * k) : ℕ) : ℝ) =
        ((2 * m + 2 - 2 * k : ℕ) : ℝ) * ((Nat.factorial (2 * m + 1 - 2 * k) : ℕ) : ℝ) := by
    exact_mod_cast hfac_nat
  have hzpow :
      (Real.pi / 6) ^ ((2 * m + 1 : ℤ) - 2 * (k : ℤ)) =
        (Real.pi / 6) * (Real.pi / 6) ^ ((2 * m : ℤ) - 2 * (k : ℤ)) := by
    have hexp : (2 * m + 1 : ℤ) - 2 * (k : ℤ) = 1 + ((2 * m : ℤ) - 2 * (k : ℤ)) := by omega
    rw [hexp, zpow_add₀ hpi6, zpow_one]
  have hbound_nat : m + 1 ≤ (m + 1 - k) * (2 * m + 1 - k) := by
    have ha : 1 ≤ m + 1 - k := by omega
    have hb : m + 1 ≤ 2 * m + 1 - k := by omega
    nlinarith
  have hbound_real :
      ((m + 1 : ℕ) : ℝ) / (((m + 1 - k : ℕ) : ℝ) * ((2 * m + 1 - k : ℕ) : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast hbound_nat
  have hterm_pos :
      0 < (((2 * m + 1).choose k : ℝ) * ((2 * m + 1 - k : ℕ) : ℝ) /
        ((Nat.factorial (2 * m + 1 - 2 * k) : ℕ) : ℝ)) *
        (Real.pi / 6) ^ ((2 * m : ℤ) - 2 * (k : ℤ)) := by
    have hch0 : 0 < (2 * m + 1).choose k := Nat.choose_pos (by omega)
    have hfac0 : 0 < Nat.factorial (2 * m + 1 - 2 * k) := Nat.factorial_pos _
    have hz0 : 0 < (Real.pi / 6) ^ ((2 * m : ℤ) - 2 * (k : ℤ)) := zpow_pos (by positivity) _
    positivity
  have h2m2 : ((2 * m + 2 : ℕ) : ℝ) = 2 * ((m + 1 : ℕ) : ℝ) := by push_cast; ring
  have h2m2k : ((2 * m + 2 - 2 * k : ℕ) : ℝ) = 2 * ((m + 1 - k : ℕ) : ℝ) := by
    have hnat : 2 * m + 2 - 2 * k = 2 * (m + 1 - k) := by omega
    rw [hnat]
    push_cast
    ring
  have hid :
      (((2 * m + 2).choose k : ℝ) * ((2 * m + 2 - k : ℕ) : ℝ) /
        ((Nat.factorial (2 * m + 2 - 2 * k) : ℕ) : ℝ)) *
        (Real.pi / 6) ^ ((2 * m + 1 : ℤ) - 2 * (k : ℤ)) =
      (Real.pi / 6) *
        (((m + 1 : ℕ) : ℝ) / (((m + 1 - k : ℕ) : ℝ) * ((2 * m + 1 - k : ℕ) : ℝ))) *
        ((((2 * m + 1).choose k : ℝ) * ((2 * m + 1 - k : ℕ) : ℝ) /
          ((Nat.factorial (2 * m + 1 - 2 * k) : ℕ) : ℝ)) *
          (Real.pi / 6) ^ ((2 * m : ℤ) - 2 * (k : ℤ))) := by
    rw [hch_real, hfac_real, hzpow, h2m2, h2m2k]
    have hfac_ne : ((Nat.factorial (2 * m + 1 - 2 * k) : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.factorial_pos (2 * m + 1 - 2 * k)).ne'
    have h1_ne : ((m + 1 - k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hmk_pos.ne'
    have h2_ne : ((2 * m + 1 - k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast h2mk_pos.ne'
    field_simp [hfac_ne, h1_ne, h2_ne]
  rw [h1]
  rw [show (((2 * m + 1 : ℕ) : ℤ) - 2 * (k : ℤ)) = ((2 * m + 1 : ℤ) - 2 * (k : ℤ)) by
    simp [Nat.cast_add, Nat.cast_mul]]
  rw [show (((2 * m : ℕ) : ℤ) - 2 * (k : ℤ)) = ((2 * m : ℤ) - 2 * (k : ℤ)) by
    simp [Nat.cast_mul]]
  rw [hid]
  calc
    (Real.pi / 6) *
        (((m + 1 : ℕ) : ℝ) / (((m + 1 - k : ℕ) : ℝ) * ((2 * m + 1 - k : ℕ) : ℝ))) *
        ((((2 * m + 1).choose k : ℝ) * ((2 * m + 1 - k : ℕ) : ℝ) /
          ((Nat.factorial (2 * m + 1 - 2 * k) : ℕ) : ℝ)) *
          (Real.pi / 6) ^ ((2 * m : ℤ) - 2 * (k : ℤ)))
      ≤ (Real.pi / 6) * 1 *
          ((((2 * m + 1).choose k : ℝ) * ((2 * m + 1 - k : ℕ) : ℝ) /
            ((Nat.factorial (2 * m + 1 - 2 * k) : ℕ) : ℝ)) *
            (Real.pi / 6) ^ ((2 * m : ℤ) - 2 * (k : ℤ))) := by
        gcongr
    _ = (Real.pi / 6) *
          ((((2 * m + 1).choose k : ℝ) * ((2 * m + 1 - k : ℕ) : ℝ) /
            ((Nat.factorial (2 * m + 1 - 2 * k) : ℕ) : ℝ)) *
            (Real.pi / 6) ^ ((2 * m : ℤ) - 2 * (k : ℤ))) := by ring

/-- Strict monotonicity step from even index $2m$ to odd index $2m+1$ for all $m$. -/
theorem abs_coeffC_two_mul_add_one_lt_two_mul (m : ℕ) :
    |coeffC (2 * m + 1)| < |coeffC (2 * m)| := by
  rw [abs_coeffC_eq_coeffSum, abs_coeffC_eq_coeffSum]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsum_le : coeffSum (2 * m + 1) ≤ (Real.pi / 6 + 12 / Real.pi) * coeffSum (2 * m) := by
    rw [coeffSum, coeffSum]
    have hr1 : (2 * m + 1 + 1) / 2 + 1 = m + 2 := by omega
    have hr2 : (2 * m + 1) / 2 + 1 = m + 1 := by omega
    rw [hr1, hr2, Finset.sum_range_succ, coeffTerm_two_mul_add_one_last]
    have hsingle :
        coeffTerm (2 * m + 1) m ≤ ∑ k ∈ Finset.range (m + 1), coeffTerm (2 * m + 1) k := by
      refine Finset.single_le_sum (fun k hk ↦ ?_) (Finset.mem_range.mpr (Nat.lt_succ_self m))
      have hk_le : k ≤ (2 * m + 1 + 1) / 2 := by
        have hk_lt := Finset.mem_range.mp hk
        omega
      exact (coeffTerm_pos hk_le).le
    have hstep1 :
        ∑ k ∈ Finset.range (m + 1), coeffTerm (2 * m + 1) k +
            (72 / Real.pi ^ 2) * coeffTerm (2 * m + 1) m ≤
          (1 + 72 / Real.pi ^ 2) * ∑ k ∈ Finset.range (m + 1), coeffTerm (2 * m + 1) k := by
      have h72 : 0 ≤ 72 / Real.pi ^ 2 := by positivity
      linarith [mul_le_mul_of_nonneg_left hsingle h72]
    have hstep2 :
        ∑ k ∈ Finset.range (m + 1), coeffTerm (2 * m + 1) k ≤
          (Real.pi / 6) * ∑ k ∈ Finset.range (m + 1), coeffTerm (2 * m) k := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      exact coeffTerm_two_mul_add_one_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    have hfac_eq : (1 + 72 / Real.pi ^ 2) * (Real.pi / 6) = Real.pi / 6 + 12 / Real.pi := by
      field_simp [hpi.ne']
      ring
    calc
      ∑ k ∈ Finset.range (m + 1), coeffTerm (2 * m + 1) k +
          (72 / Real.pi ^ 2) * coeffTerm (2 * m + 1) m
        ≤ (1 + 72 / Real.pi ^ 2) * ∑ k ∈ Finset.range (m + 1), coeffTerm (2 * m + 1) k := hstep1
      _ ≤ (1 + 72 / Real.pi ^ 2) *
            ((Real.pi / 6) * ∑ k ∈ Finset.range (m + 1), coeffTerm (2 * m) k) :=
          mul_le_mul_of_nonneg_left hstep2 (by positivity)
      _ = (Real.pi / 6 + 12 / Real.pi) * ∑ k ∈ Finset.range (m + 1), coeffTerm (2 * m) k := by
          rw [← mul_assoc, hfac_eq]
  have hpow_eq :
      (4 * Real.sqrt 6) ^ (2 * m + 1) = (4 * Real.sqrt 6) * (4 * Real.sqrt 6) ^ (2 * m) := by
    rw [pow_succ']
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hsqrt_gt : 2 < Real.sqrt 6 := by
    have h : (2 : ℝ) ^ 2 < 6 := by norm_num
    simpa using Real.sqrt_lt_sqrt (by norm_num) h
  have hratio_lt : (Real.pi / 6 + 12 / Real.pi) / (4 * Real.sqrt 6) < 1 := by
    have hden_pos : 0 < 4 * Real.sqrt 6 := by positivity
    rw [div_lt_one hden_pos]
    have h12 : 12 / Real.pi < 4 := by
      rw [div_lt_iff₀ hpi]
      linarith
    linarith
  have hprev_pos : 0 < coeffSum (2 * m) / (4 * Real.sqrt 6) ^ (2 * m) :=
    div_pos (coeffSum_pos _) (by positivity)
  calc
    coeffSum (2 * m + 1) / (4 * Real.sqrt 6) ^ (2 * m + 1)
      ≤ ((Real.pi / 6 + 12 / Real.pi) * coeffSum (2 * m)) /
          ((4 * Real.sqrt 6) * (4 * Real.sqrt 6) ^ (2 * m)) := by
        rw [hpow_eq]
        exact div_le_div_of_nonneg_right hsum_le (by positivity)
    _ = ((Real.pi / 6 + 12 / Real.pi) / (4 * Real.sqrt 6)) *
          (coeffSum (2 * m) / (4 * Real.sqrt 6) ^ (2 * m)) := by ring
    _ < 1 * (coeffSum (2 * m) / (4 * Real.sqrt 6) ^ (2 * m)) :=
        mul_lt_mul_of_pos_right hratio_lt hprev_pos
    _ = coeffSum (2 * m) / (4 * Real.sqrt 6) ^ (2 * m) := one_mul _

/-- The sequence $|c_m|$ is strictly decreasing. -/
theorem strictAnti_abs_coeffC : StrictAnti (fun m : ℕ ↦ |coeffC m|) := by
  refine strictAnti_nat_of_succ_lt fun k ↦ ?_
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [← two_mul]
    exact abs_coeffC_two_mul_add_one_lt_two_mul m
  · have hsucc : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
    have hprev : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    rw [hsucc, ← hprev]
    exact abs_coeffC_two_mul_lt_two_mul_sub_one (Nat.succ_pos m)

end Papers.arxiv_2402_07115
