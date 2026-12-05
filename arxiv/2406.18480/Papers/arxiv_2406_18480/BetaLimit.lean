module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Catherine H. Cossaboom, "Hook length biases
   for self-conjugate partitions and partitions with distinct odd parts", arXiv:2406.18480,
   https://arxiv.org/abs/2406.18480, DOI: https://doi.org/10.1016/j.jnt.2025.02.002. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_18480.BetaBounds

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Asymptotic Limit of $\beta_t^*$ and $\gamma_t^*$ as $t \to \infty$

This module defines the six auxiliary residue-class series `betaLimitG1` through `betaLimitG6` and
their combination `betaLimitG`, proves their summability and identification with the step-function
series `betaStepF1 + betaStepF2`, evaluates `betaLimitG k = (1 / 3) * Real.log (5 / 2)` for every
`k : ℕ` via an elementary polynomial integral representation and dominated convergence, establishes
the residue-class limits of `2 * betaStar t` modulo 6, and proves that `2 * betaStar t` converges
to `(2 / 3) * Real.log (5 / 2)` and `gammaStar t` converges to `3 / (2 * Real.log (5 / 2))`.

## Main declarations

- **Auxiliary series**: `betaLimitG1`, `betaLimitG1_eq_tsum_sub`, `betaLimitG2`, `betaLimitG3`,
  `betaLimitG3_of_not_dvd`, `betaLimitG3_of_dvd`, `betaLimitG4`, `betaLimitG5`, `betaLimitG6`,
  `betaLimitG6_of_not_dvd`, `betaLimitG6_of_dvd`, `betaLimitG`.
- **Summability & step-function series**: `summable_betaLimitG1` through `summable_betaLimitG6`,
  `summable_betaLimitG_stepF`, `betaLimitG_eq_tsum_stepF`.
- **Evaluation of `betaLimitG`**: `betaLimitG_eq_third_log`, `betaLimitG_zero`, `betaLimitG_one`,
  `betaLimitG_two`.
- **Residue-class & full limits**: `tendsto_two_mul_betaStar_mod_six_even`,
  `tendsto_two_mul_betaStar_mod_six_odd`, `tendsto_two_mul_betaStar`, `tendsto_gammaStar`.

## Source correspondence

Source file: `main.tex`:
- Auxiliary functions $g_1(k), \dots, g_6(k)$ and $G(k)$ (L1022–1044): `betaLimitG1` through
  `betaLimitG6` and `betaLimitG`.
- Residue-class limits `\eqref{evenlimit}` and `\eqref{Flimitexpression}` (L1014–1017,
  L1046–1049): `tendsto_two_mul_betaStar_mod_six_even`, `tendsto_two_mul_betaStar_mod_six_odd`.
- Evaluation $G(k) = \frac{1}{3} \ln(5/2)$ (L1050–1113): `betaLimitG_eq_third_log`,
  `betaLimitG_zero`, `betaLimitG_one`, `betaLimitG_two`.
- Main limit theorem `\label{theorem3}` (L207–209, L1115–1118): `tendsto_two_mul_betaStar`,
  `tendsto_gammaStar`.

## Formalization Notes

In L1112 of `main.tex`, the factor `-1 / 6` is omitted from the
middle expression `(2 i) \cot^{-1}(2 + 2 i) + 2 \coth^{-1}(2 + 2 i) = -(1 / 6) \ln(13 / 5)`
(companion disproof in `ErrataBeta.lean`). The main limit statement `\label{theorem3}` holds
verbatim.
-/

@[expose] public section

open scoped BigOperators Finset

namespace Papers.arxiv_2406_18480

/-! ### Auxiliary Residue-Class Series -/

private lemma tsum_ite_three_dvd_reindex {k : ℕ} (hk : 3 ∣ k) (g : ℕ → ℝ) :
    (∑' n : ℕ, if 0 < n ∧ n % 3 = k % 3 ∧ 3 ∣ n then g n else 0) =
      ∑' m : ℕ, if 0 < m then g (3 * m) else 0 := by
  let f : ℕ → ℝ := fun n ↦ if 0 < n ∧ n % 3 = k % 3 ∧ 3 ∣ n then g n else 0
  change ∑' n : ℕ, f n = _
  have hinj : Function.Injective (fun m : ℕ ↦ 3 * m) := fun a b h ↦ by dsimp at h; omega
  have hsupp : Function.support f ⊆ Set.range (fun m : ℕ ↦ 3 * m) := by
    intro n hn
    rw [Function.mem_support] at hn
    have hd : 3 ∣ n := by
      by_contra hnd
      exact hn (by dsimp only [f]; rw [ite_eq_right fun h ↦ hnd h.2.2])
    rcases hd with ⟨m, rfl⟩
    exact ⟨m, rfl⟩
  rw [← hinj.tsum_eq hsupp]
  refine tsum_congr fun m ↦ ?_
  dsimp only [f]
  have hk0 : k % 3 = 0 := Nat.mod_eq_zero_of_dvd hk
  by_cases hm : 0 < m
  · rw [ite_eq_left ⟨by omega, by omega, ⟨m, rfl⟩⟩, ite_eq_left hm]
  · rw [ite_eq_right (fun h ↦ hm (by omega)), ite_eq_right hm]

/-- First auxiliary series `g_1(k)` in the limit formula for `2 * betaStar t`. -/
noncomputable def betaLimitG1 (k : ℕ) : ℝ :=
  ∑' n : ℕ, if 0 < n ∧ n % 3 = k % 3 then 3 / (2 * (n : ℝ) * (2 * (n : ℝ) + 3)) else 0

theorem betaLimitG1_def (k : ℕ) :
    betaLimitG1 k =
      ∑' n : ℕ, if 0 < n ∧ n % 3 = k % 3 then 3 / (2 * (n : ℝ) * (2 * (n : ℝ) + 3)) else 0 := rfl

/-- Partial-fraction expansion of `betaLimitG1 k` matching
`1 / n - 1 / (2 * n) - 1 / (2 * (n + 3 / 2))`. -/
theorem betaLimitG1_eq_tsum_sub (k : ℕ) :
    betaLimitG1 k =
      ∑' n : ℕ,
        if 0 < n ∧ n % 3 = k % 3 then
          1 / (n : ℝ) - 1 / (2 * (n : ℝ)) - 1 / (2 * ((n : ℝ) + 3 / 2))
        else 0 := by
  rw [betaLimitG1_def]
  refine tsum_congr fun n ↦ ?_
  split_ifs with h
  · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h.1.ne'
    have h1 : 2 * (n : ℝ) + 3 ≠ 0 := by positivity
    have h2 : (n : ℝ) + 3 / 2 ≠ 0 := by positivity
    field_simp [hn0, h1, h2]; ring
  · rfl

/-- Second auxiliary series `g_2(k)` in the limit formula for `2 * betaStar t`. -/
noncomputable def betaLimitG2 (k : ℕ) : ℝ :=
  ∑' n : ℕ,
    if 0 < n ∧ n % 3 = k % 3 ∧ 2 ∣ n then (-1 : ℝ) ^ (n / 2) / ((n : ℝ) * (2 : ℝ) ^ n) else 0

theorem betaLimitG2_def (k : ℕ) :
    betaLimitG2 k =
      ∑' n : ℕ,
        if 0 < n ∧ n % 3 = k % 3 ∧ 2 ∣ n then
          (-1 : ℝ) ^ (n / 2) / ((n : ℝ) * (2 : ℝ) ^ n)
        else 0 := rfl

/-- Third auxiliary series `g_3(k)` in the limit formula for `2 * betaStar t`. -/
noncomputable def betaLimitG3 (k : ℕ) : ℝ :=
  ∑' n : ℕ,
    if 0 < n ∧ n % 3 = k % 3 ∧ 3 ∣ n then (3 / 2 : ℝ) / ((n : ℝ) * (2 : ℝ) ^ (2 * n / 3)) else 0

theorem betaLimitG3_def (k : ℕ) :
    betaLimitG3 k =
      ∑' n : ℕ,
        if 0 < n ∧ n % 3 = k % 3 ∧ 3 ∣ n then
          (3 / 2 : ℝ) / ((n : ℝ) * (2 : ℝ) ^ (2 * n / 3))
        else 0 := rfl

/-- `betaLimitG3 k` vanishes whenever `3 ∤ k`. -/
theorem betaLimitG3_of_not_dvd {k : ℕ} (hk : ¬ 3 ∣ k) : betaLimitG3 k = 0 := by
  rw [betaLimitG3_def]
  refine (tsum_congr fun n ↦ ite_eq_right fun ⟨_, hmod, hdvd⟩ ↦ ?_).trans tsum_zero
  exact hk (Nat.dvd_of_mod_eq_zero (by omega))

/-- Reindexed form of `betaLimitG3 k` when `3 ∣ k`. -/
theorem betaLimitG3_of_dvd {k : ℕ} (hk : 3 ∣ k) :
    betaLimitG3 k = ∑' m : ℕ, if 0 < m then 1 / (2 * (m : ℝ) * (2 : ℝ) ^ (2 * m)) else 0 := by
  rw [betaLimitG3_def, tsum_ite_three_dvd_reindex hk]
  refine tsum_congr fun m ↦ ?_
  by_cases hm : 0 < m
  · rw [ite_eq_left hm, ite_eq_left hm, show 2 * (3 * m) / 3 = 2 * m by omega,
      Nat.cast_mul, Nat.cast_ofNat]
    have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have h2R : (2 : ℝ) ^ (2 * m) ≠ 0 := by positivity
    field_simp [hmR, h2R]
  · rw [ite_eq_right hm, ite_eq_right hm]

/-- Fourth auxiliary series `g_4(k)` in the limit formula for `2 * betaStar t`. -/
noncomputable def betaLimitG4 (k : ℕ) : ℝ :=
  ∑' n : ℕ,
    if 0 < n ∧ n % 3 = k % 3 ∧ 2 ∣ n then
      (-1 : ℝ) ^ (n / 2) / (4 * ((n : ℝ) + 3 / 2) * (2 : ℝ) ^ n)
    else 0

theorem betaLimitG4_def (k : ℕ) :
    betaLimitG4 k =
      ∑' n : ℕ,
        if 0 < n ∧ n % 3 = k % 3 ∧ 2 ∣ n then
          (-1 : ℝ) ^ (n / 2) / (4 * ((n : ℝ) + 3 / 2) * (2 : ℝ) ^ n)
        else 0 := rfl

/-- Fifth auxiliary series `g_5(k)` in the limit formula for `2 * betaStar t`. -/
noncomputable def betaLimitG5 (k : ℕ) : ℝ :=
  ∑' n : ℕ,
    if 0 < n ∧ n % 3 = k % 3 ∧ 2 ∣ (n - 1) then
      (-1 : ℝ) ^ ((n - 1) / 2) / (4 * ((n : ℝ) + 3 / 2) * (2 : ℝ) ^ n)
    else 0

theorem betaLimitG5_def (k : ℕ) :
    betaLimitG5 k =
      ∑' n : ℕ,
        if 0 < n ∧ n % 3 = k % 3 ∧ 2 ∣ (n - 1) then
          (-1 : ℝ) ^ ((n - 1) / 2) / (4 * ((n : ℝ) + 3 / 2) * (2 : ℝ) ^ n)
        else 0 := rfl

/-- Sixth auxiliary series `g_6(k)` in the limit formula for `2 * betaStar t`. -/
noncomputable def betaLimitG6 (k : ℕ) : ℝ :=
  ∑' n : ℕ,
    if 0 < n ∧ n % 3 = k % 3 ∧ 3 ∣ n then
      (3 / 4 : ℝ) / (((n : ℝ) + 3 / 2) * (2 : ℝ) ^ (2 * n / 3))
    else 0

theorem betaLimitG6_def (k : ℕ) :
    betaLimitG6 k =
      ∑' n : ℕ,
        if 0 < n ∧ n % 3 = k % 3 ∧ 3 ∣ n then
          (3 / 4 : ℝ) / (((n : ℝ) + 3 / 2) * (2 : ℝ) ^ (2 * n / 3))
        else 0 := rfl

/-- `betaLimitG6 k` vanishes whenever `3 ∤ k`. -/
theorem betaLimitG6_of_not_dvd {k : ℕ} (hk : ¬ 3 ∣ k) : betaLimitG6 k = 0 := by
  rw [betaLimitG6_def]
  refine (tsum_congr fun n ↦ ite_eq_right fun ⟨_, hmod, hdvd⟩ ↦ ?_).trans tsum_zero
  exact hk (Nat.dvd_of_mod_eq_zero (by omega))

/-- Reindexed form of `betaLimitG6 k` when `3 ∣ k`. -/
theorem betaLimitG6_of_dvd {k : ℕ} (hk : 3 ∣ k) :
    betaLimitG6 k =
      ∑' m : ℕ, if 0 < m then 1 / (2 * (2 * (m : ℝ) + 1) * (2 : ℝ) ^ (2 * m)) else 0 := by
  rw [betaLimitG6_def, tsum_ite_three_dvd_reindex hk]
  refine tsum_congr fun m ↦ ?_
  by_cases hm : 0 < m
  · rw [ite_eq_left hm, ite_eq_left hm, show 2 * (3 * m) / 3 = 2 * m by omega,
      Nat.cast_mul, Nat.cast_ofNat]
    have hmR : 2 * (m : ℝ) + 1 ≠ 0 := by positivity
    have h2R : (2 : ℝ) ^ (2 * m) ≠ 0 := by positivity
    field_simp [hmR, h2R]; ring
  · rw [ite_eq_right hm, ite_eq_right hm]

/-- Combined residue-class limit function
`G(k) = g_1(k) - g_2(k) + g_3(k) - g_4(k) - g_5(k) + g_6(k)`. -/
noncomputable def betaLimitG (k : ℕ) : ℝ :=
  betaLimitG1 k - betaLimitG2 k + betaLimitG3 k - betaLimitG4 k - betaLimitG5 k + betaLimitG6 k

theorem betaLimitG_def (k : ℕ) :
    betaLimitG k =
      betaLimitG1 k - betaLimitG2 k + betaLimitG3 k - betaLimitG4 k - betaLimitG5 k +
        betaLimitG6 k := rfl

private lemma betaLimitG_mod (k : ℕ) : betaLimitG k = betaLimitG (k % 3) := by
  simp only [betaLimitG_def, betaLimitG1_def, betaLimitG2_def, betaLimitG3_def, betaLimitG4_def,
    betaLimitG5_def, betaLimitG6_def, Nat.mod_mod]

/-! ### Summability and Identification with `betaStepF1 + betaStepF2` -/

private lemma nat_le_two_pow_two_mul_div_three (n : ℕ) : n ≤ 2 ^ (2 * n / 3) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases (by omega : n ≤ 2 ∨ 3 ≤ n) with hn | hn
    · interval_cases n <;> norm_num
    · have hih := ih (n - 3) (by omega)
      have hpos : 1 ≤ 2 ^ (2 * (n - 3) / 3) := Nat.one_le_two_pow
      rw [show 2 * n / 3 = 2 * (n - 3) / 3 + 2 by omega, pow_add]
      omega

private lemma summable_const_div_nat_sq (c : ℝ) : Summable fun n : ℕ ↦ c / (n : ℝ) ^ 2 := by
  simpa only [mul_one_div] using (Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left c

private lemma summable_ite_two_pow {P : ℕ → Prop} [DecidablePred P] (e : ℕ → ℕ)
    (d : ℕ → ℝ) (hd : ∀ n : ℕ, P n → 1 ≤ d n) :
    Summable fun n : ℕ ↦ if P n then (-1 : ℝ) ^ e n / (d n * (2 : ℝ) ^ n) else 0 := by
  refine (summable_geometric_of_lt_one (by norm_num)
    (by norm_num : (1 / 2 : ℝ) < 1)).of_norm_bounded fun n ↦ ?_
  split_ifs with h
  · have hd1 : 1 ≤ d n := hd n h
    have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg h2.le, one_div_pow]
    exact div_le_div_of_nonneg_left zero_le_one h2 (by nlinarith)
  · rw [norm_zero]; positivity

/-- Summability of the series defining `betaLimitG1 k`. -/
theorem summable_betaLimitG1 (k : ℕ) :
    Summable fun n : ℕ ↦
      if 0 < n ∧ n % 3 = k % 3 then 3 / (2 * (n : ℝ) * (2 * (n : ℝ) + 3)) else 0 := by
  refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) (summable_const_div_nat_sq 3)
  · split_ifs
    · positivity
    · exact le_rfl
  · split_ifs with h
    · have hn : (0 : ℝ) < n := Nat.cast_pos.mpr h.1
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
    · positivity

/-- Summability of the series defining `betaLimitG2 k`. -/
theorem summable_betaLimitG2 (k : ℕ) :
    Summable fun n : ℕ ↦
      if 0 < n ∧ n % 3 = k % 3 ∧ 2 ∣ n then
        (-1 : ℝ) ^ (n / 2) / ((n : ℝ) * (2 : ℝ) ^ n)
      else 0 :=
  summable_ite_two_pow (· / 2) (fun n ↦ (n : ℝ)) fun _ h ↦ Nat.one_le_cast.mpr h.1

/-- Summability of the series defining `betaLimitG3 k`. -/
theorem summable_betaLimitG3 (k : ℕ) :
    Summable fun n : ℕ ↦
      if 0 < n ∧ n % 3 = k % 3 ∧ 3 ∣ n then
        (3 / 2 : ℝ) / ((n : ℝ) * (2 : ℝ) ^ (2 * n / 3))
      else 0 := by
  refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) (summable_const_div_nat_sq 2)
  · split_ifs
    · positivity
    · exact le_rfl
  · split_ifs with h
    · have hn : (0 : ℝ) < n := Nat.cast_pos.mpr h.1
      have hpow : (n : ℝ) ≤ (2 : ℝ) ^ (2 * n / 3) := by
        exact_mod_cast nat_le_two_pow_two_mul_div_three n
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    · positivity

/-- Summability of the series defining `betaLimitG4 k`. -/
theorem summable_betaLimitG4 (k : ℕ) :
    Summable fun n : ℕ ↦
      if 0 < n ∧ n % 3 = k % 3 ∧ 2 ∣ n then
        (-1 : ℝ) ^ (n / 2) / (4 * ((n : ℝ) + 3 / 2) * (2 : ℝ) ^ n)
      else 0 :=
  summable_ite_two_pow (· / 2) (fun n ↦ 4 * ((n : ℝ) + 3 / 2)) fun n _ ↦ by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith

/-- Summability of the series defining `betaLimitG5 k`. -/
theorem summable_betaLimitG5 (k : ℕ) :
    Summable fun n : ℕ ↦
      if 0 < n ∧ n % 3 = k % 3 ∧ 2 ∣ (n - 1) then
        (-1 : ℝ) ^ ((n - 1) / 2) / (4 * ((n : ℝ) + 3 / 2) * (2 : ℝ) ^ n)
      else 0 :=
  summable_ite_two_pow (fun n ↦ (n - 1) / 2) (fun n ↦ 4 * ((n : ℝ) + 3 / 2)) fun n _ ↦ by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith

/-- Summability of the series defining `betaLimitG6 k`. -/
theorem summable_betaLimitG6 (k : ℕ) :
    Summable fun n : ℕ ↦
      if 0 < n ∧ n % 3 = k % 3 ∧ 3 ∣ n then
        (3 / 4 : ℝ) / (((n : ℝ) + 3 / 2) * (2 : ℝ) ^ (2 * n / 3))
      else 0 := by
  refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) (summable_const_div_nat_sq 1)
  · split_ifs
    · positivity
    · exact le_rfl
  · split_ifs with h
    · have hn : (0 : ℝ) < n := Nat.cast_pos.mpr h.1
      have hpow : (n : ℝ) ≤ (2 : ℝ) ^ (2 * n / 3) := by
        exact_mod_cast nat_le_two_pow_two_mul_div_three n
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    · positivity

private lemma betaLimitG_term_eq_stepF (k n : ℕ) :
    (if 0 < n ∧ n % 3 = k % 3 then 3 / (2 * (n : ℝ) * (2 * (n : ℝ) + 3)) else 0) -
      (if 0 < n ∧ n % 3 = k % 3 ∧ 2 ∣ n then
        (-1 : ℝ) ^ (n / 2) / ((n : ℝ) * (2 : ℝ) ^ n) else 0) +
      (if 0 < n ∧ n % 3 = k % 3 ∧ 3 ∣ n then
        (3 / 2 : ℝ) / ((n : ℝ) * (2 : ℝ) ^ (2 * n / 3)) else 0) -
      (if 0 < n ∧ n % 3 = k % 3 ∧ 2 ∣ n then
        (-1 : ℝ) ^ (n / 2) / (4 * ((n : ℝ) + 3 / 2) * (2 : ℝ) ^ n) else 0) -
      (if 0 < n ∧ n % 3 = k % 3 ∧ 2 ∣ (n - 1) then
        (-1 : ℝ) ^ ((n - 1) / 2) / (4 * ((n : ℝ) + 3 / 2) * (2 : ℝ) ^ n) else 0) +
      (if 0 < n ∧ n % 3 = k % 3 ∧ 3 ∣ n then
        (3 / 4 : ℝ) / (((n : ℝ) + 3 / 2) * (2 : ℝ) ^ (2 * n / 3)) else 0) =
    if 0 < n ∧ n % 3 = k % 3 then betaStepF1 n + betaStepF2 n else 0 := by
  by_cases h : 0 < n ∧ n % 3 = k % 3
  · rw [ite_eq_left h, ite_eq_left h, betaStepF1_def, betaStepF2_of_pos h.1,
      betaWeight1_def, betaWeight2_def]
    have ha : ∀ (P : Prop) [Decidable P] (x : ℝ),
        (if 0 < n ∧ n % 3 = k % 3 ∧ P then x else 0) = (if P then x else 0) := by
      intro P _ x; by_cases hP : P <;> simp [h, hP]
    rw [ha (2 ∣ n), ha (3 ∣ n), ha (2 ∣ n), ha (2 ∣ (n - 1)), ha (3 ∣ n)]
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h.1.ne'
    have hmR : (n : ℝ) + 3 / 2 ≠ 0 := by positivity
    have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
    have h23 : (2 : ℝ) ^ (2 * n / 3) ≠ 0 := by positivity
    split_ifs <;> (field_simp [hnR, hmR, h2n, h23]; ring)
  · have hb : ∀ (P : Prop) [Decidable P] (x : ℝ),
        (if 0 < n ∧ n % 3 = k % 3 ∧ P then x else 0) = 0 :=
      fun P _ x ↦ ite_eq_right fun hp ↦ h ⟨hp.1, hp.2.1⟩
    rw [ite_eq_right h, ite_eq_right h, hb (2 ∣ n), hb (3 ∣ n), hb (2 ∣ n), hb (2 ∣ (n - 1)),
      hb (3 ∣ n)]
    ring

/-- Summability of the combined step-function series on residue class `k (mod 3)`. -/
theorem summable_betaLimitG_stepF (k : ℕ) :
    Summable fun n : ℕ ↦ if 0 < n ∧ n % 3 = k % 3 then betaStepF1 n + betaStepF2 n else 0 :=
  (((((summable_betaLimitG1 k).sub (summable_betaLimitG2 k)).add
    (summable_betaLimitG3 k)).sub (summable_betaLimitG4 k)).sub
    (summable_betaLimitG5 k)).add (summable_betaLimitG6 k) |>.congr
    (betaLimitG_term_eq_stepF k)

/-- Identification of `betaLimitG k` with the infinite series of `betaStepF1 n + betaStepF2 n`
over `0 < n` with `n ≡ k (mod 3)`. -/
theorem betaLimitG_eq_tsum_stepF (k : ℕ) :
    betaLimitG k =
      ∑' n : ℕ, if 0 < n ∧ n % 3 = k % 3 then betaStepF1 n + betaStepF2 n else 0 := by
  have h1 := summable_betaLimitG1 k
  have h2 := summable_betaLimitG2 k
  have h3 := summable_betaLimitG3 k
  have h4 := summable_betaLimitG4 k
  have h5 := summable_betaLimitG5 k
  have h6 := summable_betaLimitG6 k
  rw [betaLimitG_def, betaLimitG1_def, betaLimitG2_def, betaLimitG3_def, betaLimitG4_def,
    betaLimitG5_def, betaLimitG6_def,
    ← h1.tsum_sub h2,
    ← (h1.sub h2).tsum_add h3,
    ← ((h1.sub h2).add h3).tsum_sub h4,
    ← (((h1.sub h2).add h3).sub h4).tsum_sub h5,
    ← ((((h1.sub h2).add h3).sub h4).sub h5).tsum_add h6]
  exact tsum_congr (betaLimitG_term_eq_stepF k)

/-! ### Elementary Evaluation of `betaLimitG k = (1 / 3) * Real.log (5 / 2)` -/

private noncomputable def limitPoly (N : ℕ) (u : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (N / 3 + 1),
    ((N - k).choose (2 * k) : ℝ) * u ^ (2 * k) / (1 + u) ^ (N - k + 1)

private lemma two_mul_hookBetaIntegral_eq (k m : ℕ) :
    2 * hookBetaIntegral (4 * k + 2) m = ∫ u in (0 : ℝ)..1, u ^ (2 * k) / (1 + u) ^ m := by
  let hExt : ℝ → ℝ := fun u ↦ u ^ (2 * k) / (1 + max u 0) ^ m
  have hhExtCont : Continuous hExt :=
    (continuous_pow (2 * k)).div
      ((continuous_const.add (continuous_id.max continuous_const)).pow m)
      fun u ↦ pow_ne_zero m (by have : 0 ≤ max u 0 := le_max_right u 0; linarith)
  have htend_lhs : Filter.Tendsto
      (fun b : ℝ ↦ ∫ x in (0 : ℝ)..b,
        Real.exp (-((4 * k + 2 : ℕ) : ℝ) * x) / (1 + Real.exp (-2 * x)) ^ m)
      Filter.atTop (nhds (hookBetaIntegral (4 * k + 2) m)) :=
    hookBetaIntegral_def (4 * k + 2) m ▸
      MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0
        (integrableOn_hookBetaIntegral (by omega) m) Filter.tendsto_id
  have hexp_tend : Filter.Tendsto (fun b : ℝ ↦ Real.exp (-2 * b)) Filter.atTop (nhds (0 : ℝ)) :=
    Real.tendsto_exp_atBot.comp
      (Filter.Tendsto.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0) Filter.tendsto_id)
  have hprim : Continuous (fun y : ℝ ↦ ∫ u in (1 : ℝ)..y, hExt u) :=
    intervalIntegral.continuous_primitive (fun a b ↦ hhExtCont.intervalIntegrable a b) 1
  have htend_rhs : Filter.Tendsto
      (fun b : ℝ ↦ -(1 / 2 : ℝ) * ∫ u in (1 : ℝ)..(Real.exp (-2 * b)), hExt u)
      Filter.atTop (nhds ((1 / 2 : ℝ) * ∫ u in (0 : ℝ)..1, hExt u)) := by
    have h1 := ((hprim.continuousAt.tendsto.comp hexp_tend).const_mul (-(1 / 2 : ℝ)))
    simpa only [Function.comp_def, intervalIntegral.integral_symm (1 : ℝ) 0,
      mul_neg, neg_mul, neg_neg] using h1
  have heq_b : ∀ b : ℝ,
      (∫ x in (0 : ℝ)..b,
        Real.exp (-((4 * k + 2 : ℕ) : ℝ) * x) / (1 + Real.exp (-2 * x)) ^ m) =
      -(1 / 2 : ℝ) * ∫ u in (1 : ℝ)..(Real.exp (-2 * b)), hExt u := by
    intro b
    let f : ℝ → ℝ := fun x ↦ Real.exp (-2 * x)
    let f' : ℝ → ℝ := fun x ↦ -2 * Real.exp (-2 * x)
    let g : ℝ → ℝ := fun u ↦ -(1 / 2 : ℝ) * hExt u
    have hf : ∀ x ∈ Set.uIcc (0 : ℝ) b, HasDerivAt f (f' x) x := fun x _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ -2 * t) (-2) x := by
        simpa using (hasDerivAt_id x).const_mul (-2 : ℝ)
      simpa [f, f', mul_comm] using h1.exp
    have hf' : ContinuousOn f' (Set.uIcc (0 : ℝ) b) :=
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).continuousOn
    have hg : ContinuousOn g (f '' Set.uIcc (0 : ℝ) b) :=
      (continuous_const.mul hhExtCont).continuousOn
    have hcomp := intervalIntegral.integral_comp_mul_deriv' hf hf' hg
    have hfun : (fun x : ℝ ↦ (g ∘ f) x * f' x) =
        fun x : ℝ ↦ Real.exp (-((4 * k + 2 : ℕ) : ℝ) * x) / (1 + Real.exp (-2 * x)) ^ m := by
      ext x
      simp only [Function.comp_apply, g, hExt, f, f', max_eq_left (Real.exp_pos (-2 * x)).le]
      have hexp : Real.exp (-2 * x) ^ (2 * k) * Real.exp (-2 * x) =
          Real.exp (-((4 * k + 2 : ℕ) : ℝ) * x) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1; push_cast; ring
      calc -(1 / 2 : ℝ) * (Real.exp (-2 * x) ^ (2 * k) / (1 + Real.exp (-2 * x)) ^ m) *
            (-2 * Real.exp (-2 * x))
          = (Real.exp (-2 * x) ^ (2 * k) * Real.exp (-2 * x)) / (1 + Real.exp (-2 * x)) ^ m := by
            ring
        _ = _ := by rw [hexp]
    rw [hfun] at hcomp
    rw [hcomp, show f 0 = 1 by simp [f], intervalIntegral.integral_const_mul]
  have hlim := tendsto_nhds_unique (htend_lhs.congr heq_b) htend_rhs
  have hcongr : ∫ u in (0 : ℝ)..1, hExt u = ∫ u in (0 : ℝ)..1, u ^ (2 * k) / (1 + u) ^ m := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hu
    simp only [hExt, max_eq_left hu.1]
  rw [hlim, hcongr]; ring

private lemma limitPoly_continuousOn (N : ℕ) : ContinuousOn (limitPoly N) (Set.Icc (0 : ℝ) 1) := by
  have hsum : ∀ s : Finset ℕ, ContinuousOn
      (fun u : ℝ ↦ ∑ k ∈ s, ((N - k).choose (2 * k) : ℝ) * u ^ (2 * k) / (1 + u) ^ (N - k + 1))
      (Set.Icc (0 : ℝ) 1) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuousOn_const
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (((continuous_const.mul (continuous_pow (2 * a))).continuousOn).div
        (((continuous_const.add continuous_id).pow (N - a + 1)).continuousOn)
        fun u hu ↦ pow_ne_zero _ (by change 1 + u ≠ 0; linarith [hu.1])).add ih
  exact hsum (Finset.range (N / 3 + 1))

private lemma two_mul_betaStarSum_odd_eq_integral (N : ℕ) :
    2 * betaStarSum 1 1 (2 * N + 1) = ∫ u in (0 : ℝ)..1, limitPoly N u := by
  rw [betaStarSum_def, Finset.mul_sum,
    show (((2 * N + 1 : ℕ) : ℤ) - 2 * (1 : ℕ) + 1) / 6 + 1 = ((N / 3 + 1 : ℕ) : ℤ) by omega,
    Int.toNat_natCast]
  have hterm : ∀ k ∈ Finset.range (N / 3 + 1),
      2 * ((((((2 * N + 1 : ℕ) : ℤ) - 2 * (k : ℤ) - 2 + 1) / 2).toNat.choose
          (2 * k + 1 - 1) : ℕ) : ℝ) *
        hookBetaIntegral (2 * (2 * k + 1))
          ((((2 * N + 1 : ℕ) : ℤ) - 2 * (k : ℤ) + 1) / 2).toNat =
      ∫ u in (0 : ℝ)..1,
        ((N - k).choose (2 * k) : ℝ) * u ^ (2 * k) / (1 + u) ^ (N - k + 1) := by
    intro k hk
    have hkN : k ≤ N := by have := Finset.mem_range.mp hk; omega
    rw [show (((2 * N + 1 : ℕ) : ℤ) - 2 * (k : ℤ) - 2 + 1) / 2 = ((N - k : ℕ) : ℤ) by omega,
      Int.toNat_natCast,
      show 2 * k + 1 - 1 = 2 * k by omega,
      show 2 * (2 * k + 1) = 4 * k + 2 by omega,
      show (((2 * N + 1 : ℕ) : ℤ) - 2 * (k : ℤ) + 1) / 2 = ((N - k + 1 : ℕ) : ℤ) by omega,
      Int.toNat_natCast, mul_assoc, mul_left_comm (2 : ℝ), two_mul_hookBetaIntegral_eq,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    ring
  have hsum : ∑ k ∈ Finset.range (N / 3 + 1),
      2 * (((((((2 * N + 1 : ℕ) : ℤ) - 2 * (k : ℤ) - 2 + 1) / 2).toNat.choose
          (2 * k + 1 - 1) : ℕ) : ℝ) *
        hookBetaIntegral (2 * (2 * k + 1))
          ((((2 * N + 1 : ℕ) : ℤ) - 2 * (k : ℤ) + 1) / 2).toNat) =
      ∑ k ∈ Finset.range (N / 3 + 1),
        ∫ u in (0 : ℝ)..1,
          ((N - k).choose (2 * k) : ℝ) * u ^ (2 * k) / (1 + u) ^ (N - k + 1) :=
    Finset.sum_congr rfl fun k hk ↦ by rw [← mul_assoc]; exact hterm k hk
  rw [hsum, ← intervalIntegral.integral_finsetSum]
  · rfl
  · intro k _
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le zero_le_one]
    exact ((continuous_const.mul (continuous_pow (2 * k))).continuousOn).div
      (((continuous_const.add continuous_id).pow (N - k + 1)).continuousOn)
      fun u hu ↦ pow_ne_zero _ (by linarith [hu.1])

private lemma limitPoly_eq_sum_range_ge (N M : ℕ) (hM : N / 3 + 1 ≤ M) (u : ℝ) :
    limitPoly N u =
      ∑ k ∈ Finset.range M, ((N - k).choose (2 * k) : ℝ) * u ^ (2 * k) / (1 + u) ^ (N - k + 1) := by
  rw [limitPoly]
  refine Finset.sum_subset (Finset.range_mono hM) fun k hk hnot ↦ ?_
  rw [Finset.mem_range] at hk hnot
  have hzero : (N - k).choose (2 * k) = 0 := Nat.choose_eq_zero_of_lt (by omega)
  simp [hzero]

private lemma choose_pascal_step (N j : ℕ) :
    ((N + 2 - j).choose (2 * j + 2) : ℝ) - 2 * ((N + 1 - j).choose (2 * j + 2) : ℝ) +
      ((N - j).choose (2 * j + 2) : ℝ) = ((N - j).choose (2 * j) : ℝ) := by
  rcases lt_trichotomy N j with hlt | hEq | hgt
  · have h1 : (N + 2 - j).choose (2 * j + 2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have h2 : (N + 1 - j).choose (2 * j + 2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have h3 : (N - j).choose (2 * j + 2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have h4 : (N - j).choose (2 * j) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [h1, h2, h3, h4]
  · subst hEq
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · norm_num
    · rw [show N + 2 - N = 2 by omega, show N + 1 - N = 1 by omega, Nat.sub_self,
        Nat.choose_eq_zero_of_lt (by omega : 2 < 2 * N + 2),
        Nat.choose_eq_zero_of_lt (by omega : 1 < 2 * N + 2),
        Nat.choose_eq_zero_of_lt (by omega : 0 < 2 * N + 2),
        Nat.choose_eq_zero_of_lt (by omega : 0 < 2 * N)]
      norm_num
  · set d := N - j
    have hd : 1 ≤ d := by omega
    rw [show N + 2 - j = d + 2 by omega, show N + 1 - j = d + 1 by omega]
    have hc1R : ((d + 2).choose (2 * j + 2) : ℝ) =
        ((d + 1).choose (2 * j + 1) : ℝ) + ((d + 1).choose (2 * j + 2) : ℝ) := by
      exact_mod_cast Nat.choose_succ_succ (d + 1) (2 * j + 1)
    have hc2R : ((d + 1).choose (2 * j + 2) : ℝ) =
        (d.choose (2 * j + 1) : ℝ) + (d.choose (2 * j + 2) : ℝ) := by
      exact_mod_cast Nat.choose_succ_succ d (2 * j + 1)
    have hc3R : ((d + 1).choose (2 * j + 1) : ℝ) =
        (d.choose (2 * j) : ℝ) + (d.choose (2 * j + 1) : ℝ) := by
      exact_mod_cast Nat.choose_succ_succ d (2 * j)
    linarith

private lemma limitPoly_rec (N : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    (1 + u) ^ 2 * limitPoly (N + 3) u - 2 * (1 + u) * limitPoly (N + 2) u +
      limitPoly (N + 1) u - u ^ 2 * limitPoly N u = 0 := by
  have hu1 : 1 + u ≠ 0 := by linarith
  rw [limitPoly_eq_sum_range_ge (N + 3) (N + 2) (by omega) u,
    limitPoly_eq_sum_range_ge (N + 2) (N + 2) (by omega) u,
    limitPoly_eq_sum_range_ge (N + 1) (N + 2) (by omega) u,
    limitPoly_eq_sum_range_ge N (N + 1) (by omega) u,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  have hcomb : ∀ k ∈ Finset.range (N + 2),
      (1 + u) ^ 2 *
          (((N + 3 - k).choose (2 * k) : ℝ) * u ^ (2 * k) / (1 + u) ^ (N + 3 - k + 1)) -
        2 * (1 + u) *
          (((N + 2 - k).choose (2 * k) : ℝ) * u ^ (2 * k) / (1 + u) ^ (N + 2 - k + 1)) +
        (((N + 1 - k).choose (2 * k) : ℝ) * u ^ (2 * k) / (1 + u) ^ (N + 1 - k + 1)) =
      (((N + 3 - k).choose (2 * k) : ℝ) - 2 * ((N + 2 - k).choose (2 * k) : ℝ) +
          ((N + 1 - k).choose (2 * k) : ℝ)) * u ^ (2 * k) / (1 + u) ^ (N + 2 - k) := by
    intro k hk
    have hkN : k ≤ N + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hp1 : (1 + u) ^ (N + 3 - k + 1) = (1 + u) ^ 2 * (1 + u) ^ (N + 2 - k) := by
      rw [← pow_add]; congr 1; omega
    have hp2 : (1 + u) ^ (N + 2 - k + 1) = (1 + u) * (1 + u) ^ (N + 2 - k) := by
      rw [show N + 2 - k + 1 = 1 + (N + 2 - k) by omega, pow_add, pow_one]
    have hp3 : N + 1 - k + 1 = N + 2 - k := by omega
    have hpow0 : (1 + u) ^ (N + 2 - k) ≠ 0 := pow_ne_zero _ hu1
    rw [hp1, hp2, hp3]
    field_simp [hu1, hpow0]
  rw [Finset.sum_congr rfl hcomb, Finset.sum_range_succ']
  simp only [Nat.sub_zero, mul_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one]
  rw [show (1 - 2 + 1 : ℝ) / (1 + u) ^ (N + 2) = 0 by ring, add_zero, Finset.mul_sum]
  have hshift : ∀ j ∈ Finset.range (N + 1),
      (((N + 3 - (j + 1)).choose (2 * (j + 1)) : ℝ) -
          2 * ((N + 2 - (j + 1)).choose (2 * (j + 1)) : ℝ) +
          ((N + 1 - (j + 1)).choose (2 * (j + 1)) : ℝ)) *
        u ^ (2 * (j + 1)) / (1 + u) ^ (N + 2 - (j + 1)) =
      u ^ 2 * (((N - j).choose (2 * j) : ℝ) * u ^ (2 * j) / (1 + u) ^ (N - j + 1)) := by
    intro j hj
    have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [show N + 3 - (j + 1) = N + 2 - j by omega,
      show N + 2 - (j + 1) = N + 1 - j by omega,
      show N + 1 - (j + 1) = N - j by omega,
      show 2 * (j + 1) = 2 * j + 2 by omega,
      choose_pascal_step N j,
      show N + 1 - j = N - j + 1 by omega,
      show 2 * j + 2 = 2 + 2 * j by omega, pow_add]
    ring
  rw [Finset.sum_congr rfl hshift, sub_self]

private noncomputable def limitDiff (N : ℕ) (u : ℝ) : ℝ :=
  limitPoly N u - 1 / (2 + 3 * u)

private lemma limitDiff_rec (N : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    (1 + u) ^ 2 * limitDiff (N + 3) u - 2 * (1 + u) * limitDiff (N + 2) u +
      limitDiff (N + 1) u - u ^ 2 * limitDiff N u = 0 := by
  have h23 : 2 + 3 * u ≠ 0 := by linarith
  have hpoly := limitPoly_rec N hu
  dsimp only [limitDiff]
  have hid :
      (1 + u) ^ 2 * (limitPoly (N + 3) u - 1 / (2 + 3 * u)) -
        2 * (1 + u) * (limitPoly (N + 2) u - 1 / (2 + 3 * u)) +
        (limitPoly (N + 1) u - 1 / (2 + 3 * u)) -
        u ^ 2 * (limitPoly N u - 1 / (2 + 3 * u)) =
      ((1 + u) ^ 2 * limitPoly (N + 3) u - 2 * (1 + u) * limitPoly (N + 2) u +
        limitPoly (N + 1) u - u ^ 2 * limitPoly N u) -
        ((1 + u) ^ 2 - 2 * (1 + u) + 1 - u ^ 2) / (2 + 3 * u) := by
    field_simp [h23]; ring
  rw [hid, hpoly]; ring

private noncomputable def recC : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, r => 1 - 2 * r
  | n + 2, r => (1 - 2 * r) * recC (n + 1) r - r ^ 2 * recC n r

private noncomputable def recCPrev (n : ℕ) (r : ℝ) : ℝ :=
  if n = 0 then 0 else recC (n - 1) r

private lemma recCPrev_succ_succ (n : ℕ) (r : ℝ) :
    recCPrev (n + 2) r = (1 - 2 * r) * recCPrev (n + 1) r - r ^ 2 * recCPrev n r := by
  cases n with
  | zero => simp [recC, recCPrev]
  | succ m => simp [recC, recCPrev]

private noncomputable def limitDiffFormula (N : ℕ) (u : ℝ) : ℝ :=
  ((1 + u) * (1 + 2 * u) * recC N (u / (1 + u)) + u ^ 2 * recCPrev N (u / (1 + u))) /
    ((2 + 3 * u) * (1 + u) ^ 2)

private lemma limitDiffFormula_rec (N : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    (1 + u) ^ 2 * limitDiffFormula (N + 3) u - 2 * (1 + u) * limitDiffFormula (N + 2) u +
      limitDiffFormula (N + 1) u - u ^ 2 * limitDiffFormula N u = 0 := by
  have hu1 : 1 + u ≠ 0 := by linarith
  have h23 : 2 + 3 * u ≠ 0 := by linarith
  set r : ℝ := u / (1 + u)
  let num : ℕ → ℝ := fun n ↦ (1 + u) * (1 + 2 * u) * recC n r + u ^ 2 * recCPrev n r
  have hr1 : (1 + u) ^ 2 * (1 - 2 * r) = 1 - u ^ 2 := by
    dsimp only [r]; field_simp [hu1]; ring
  have hr2 : (1 + u) ^ 2 * r ^ 2 = u ^ 2 := by
    dsimp only [r]; field_simp [hu1]
  have hord2 : ∀ m : ℕ,
      (1 + u) ^ 2 * num (m + 2) - (1 - u ^ 2) * num (m + 1) + u ^ 2 * num m = 0 := by
    intro m
    have hc : (1 + u) ^ 2 * recC (m + 2) r =
        (1 - u ^ 2) * recC (m + 1) r - u ^ 2 * recC m r := by
      rw [recC]; linear_combination recC (m + 1) r * hr1 - recC m r * hr2
    have hp : (1 + u) ^ 2 * recCPrev (m + 2) r =
        (1 - u ^ 2) * recCPrev (m + 1) r - u ^ 2 * recCPrev m r := by
      rw [recCPrev_succ_succ]; linear_combination recCPrev (m + 1) r * hr1 - recCPrev m r * hr2
    dsimp only [num]
    linear_combination (1 + u) * (1 + 2 * u) * hc + u ^ 2 * hp
  have hord3 :
      (1 + u) ^ 2 * num (N + 3) - 2 * (1 + u) * num (N + 2) + num (N + 1) - u ^ 2 * num N = 0 := by
    linear_combination hord2 (N + 1) - hord2 N
  have hform : ∀ n : ℕ, limitDiffFormula n u = num n / ((2 + 3 * u) * (1 + u) ^ 2) := fun _ ↦ rfl
  rw [hform, hform, hform, hform]
  have hdiv :
      (1 + u) ^ 2 * (num (N + 3) / ((2 + 3 * u) * (1 + u) ^ 2)) -
        2 * (1 + u) * (num (N + 2) / ((2 + 3 * u) * (1 + u) ^ 2)) +
        num (N + 1) / ((2 + 3 * u) * (1 + u) ^ 2) -
        u ^ 2 * (num N / ((2 + 3 * u) * (1 + u) ^ 2)) =
      ((1 + u) ^ 2 * num (N + 3) - 2 * (1 + u) * num (N + 2) + num (N + 1) - u ^ 2 * num N) /
        ((2 + 3 * u) * (1 + u) ^ 2) := by
    field_simp [hu1, h23]
  rw [hdiv, hord3, zero_div]

private lemma limitDiff_eq_formula (N : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    limitDiff N u = limitDiffFormula N u := by
  have hu1 : 1 + u ≠ 0 := by linarith
  have h23 : 2 + 3 * u ≠ 0 := by linarith
  induction N using Nat.strongRecOn with
  | ind n ih =>
    rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ 3 ≤ n) with rfl | rfl | rfl | hn3
    · simp only [limitDiff, limitPoly, Nat.zero_div, zero_add, Finset.range_one,
        Finset.sum_singleton, Nat.sub_zero, mul_zero, Nat.choose_zero_right, Nat.cast_one,
        pow_zero, one_mul, pow_one, limitDiffFormula, recC, recCPrev, ite_true]
      field_simp [hu1, h23]; ring
    · have hp1 : limitPoly 1 u = 1 / (1 + u) ^ 2 := by
        simp [limitPoly, show 1 / 3 + 1 = 1 by decide]
      have hcp1 : recCPrev 1 (u / (1 + u)) = 1 := by simp [recCPrev, recC]
      rw [limitDiff, hp1, limitDiffFormula, recC, hcp1]
      field_simp [hu1, h23]; ring
    · have hp2 : limitPoly 2 u = 1 / (1 + u) ^ 3 := by
        simp [limitPoly, show 2 / 3 + 1 = 1 by decide]
      have hcp2 : recCPrev 2 (u / (1 + u)) = 1 - 2 * (u / (1 + u)) := by simp [recCPrev, recC]
      rw [limitDiff, hp2, limitDiffFormula, recC, recC, recC, hcp2]
      field_simp [hu1, h23]; ring
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
      have hr1 := limitDiff_rec m hu
      have hr2 := limitDiffFormula_rec m hu
      rw [ih m (by omega), ih (m + 1) (by omega), ih (m + 2) (by omega)] at hr1
      have hsq : (1 + u) ^ 2 * (limitDiff (m + 3) u - limitDiffFormula (m + 3) u) = 0 := by
        linear_combination hr1 - hr2
      exact sub_eq_zero.mp ((mul_eq_zero.mp hsq).resolve_left (pow_ne_zero 2 hu1))

private def geomConv {R : Type*} [CommRing R] (α β : R) (N : ℕ) : R :=
  ∑ k ∈ Finset.range (N + 1), α ^ k * β ^ (N - k)

private lemma geomConv_zero {R : Type*} [CommRing R] (α β : R) : geomConv α β 0 = 1 := by
  simp [geomConv]

private lemma geomConv_one {R : Type*} [CommRing R] (α β : R) : geomConv α β 1 = α + β := by
  simp [geomConv, Finset.sum_range_succ, add_comm]

private lemma geomConv_succ {R : Type*} [CommRing R] (α β : R) (N : ℕ) :
    geomConv α β (N + 1) = β * geomConv α β N + α ^ (N + 1) := by
  rw [geomConv, geomConv, Finset.sum_range_succ, Finset.mul_sum]
  simp only [Nat.sub_self, pow_zero, mul_one]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [show N + 1 - k = (N - k) + 1 by omega, pow_succ]; ring

private lemma geomConv_rec {R : Type*} [CommRing R] (α β : R) (N : ℕ) :
    geomConv α β (N + 2) = (α + β) * geomConv α β (N + 1) - (α * β) * geomConv α β N := by
  rw [geomConv_succ α β (N + 1), geomConv_succ α β N]; ring

private lemma sub_mul_geomConv {R : Type*} [CommRing R] (α β : R) (N : ℕ) :
    (α - β) * geomConv α β N = α ^ (N + 1) - β ^ (N + 1) := by
  induction N with
  | zero => simp [geomConv_zero]
  | succ n ih => rw [geomConv_succ]; linear_combination β * ih

private lemma recC_eq_geomConv_real {r α β : ℝ} (hsum : α + β = 1 - 2 * r)
    (hprod : α * β = r ^ 2) (N : ℕ) : recC N r = geomConv α β N := by
  induction N using Nat.strongRecOn with
  | ind n ih =>
    rcases (by omega : n = 0 ∨ n = 1 ∨ 2 ≤ n) with rfl | rfl | hn2
    · simp [recC, geomConv_zero]
    · simp [recC, geomConv_one, hsum]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      rw [recC, geomConv_rec, ih (m + 1) (by omega), ih m (by omega), hsum, hprod]

private lemma recC_cast_eq_geomConv_complex {r : ℝ} {α β : ℂ}
    (hsum : α + β = ((1 - 2 * r : ℝ) : ℂ)) (hprod : α * β = ((r ^ 2 : ℝ) : ℂ)) (N : ℕ) :
    (recC N r : ℂ) = geomConv α β N := by
  induction N using Nat.strongRecOn with
  | ind n ih =>
    rcases (by omega : n = 0 ∨ n = 1 ∨ 2 ≤ n) with rfl | rfl | hn2
    · simp [recC, geomConv_zero]
    · simp [recC, geomConv_one, hsum]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      rw [recC]
      push_cast
      rw [geomConv_rec, ← ih (m + 1) (by omega), ← ih m (by omega), hsum, hprod]
      push_cast; ring

private lemma one_add_nat_mul_le_pow {c : ℝ} (hc : 0 ≤ c) (n : ℕ) :
    1 + (n : ℝ) * c ≤ (1 + c) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ]
    have hmul : (1 + (k : ℝ) * c) * (1 + c) ≤ (1 + c) ^ k * (1 + c) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have hsq : 0 ≤ (k : ℝ) * c ^ 2 := mul_nonneg (Nat.cast_nonneg k) (sq_nonneg c)
    linarith [show (1 + (k : ℝ) * c) * (1 + c) = 1 + ((k : ℝ) + 1) * c + (k : ℝ) * c ^ 2 by ring]

private lemma tendsto_nat_succ_mul_pow_zero {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    Filter.Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1) * a ^ N) Filter.atTop (nhds 0) := by
  rcases eq_or_lt_of_le ha0 with rfl | hapos
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    simp [zero_pow (by omega : N ≠ 0)]
  · set c : ℝ := (1 - a) / (2 * a)
    have hc : 0 < c := by positivity
    set b : ℝ := (1 + a) / 2
    have hb0 : 0 ≤ b := by dsimp only [b]; linarith
    have hb1 : b < 1 := by dsimp only [b]; linarith
    have hca : (1 + c) * a = b := by dsimp only [c, b]; field_simp [hapos.ne']; ring
    have hbound : ∀ N : ℕ, ((N : ℝ) + 1) * a ^ N ≤ ((1 + c) / c) * b ^ N := by
      intro N
      have hbern := one_add_nat_mul_le_pow hc.le (N + 1)
      have hN1 : ((N : ℝ) + 1) ≤ (1 + c) ^ (N + 1) / c := by
        rw [le_div_iff₀ hc]; push_cast at hbern; linarith
      calc ((N : ℝ) + 1) * a ^ N
          ≤ ((1 + c) ^ (N + 1) / c) * a ^ N :=
            mul_le_mul_of_nonneg_right hN1 (pow_nonneg hapos.le N)
        _ = ((1 + c) / c) * ((1 + c) * a) ^ N := by
            rw [pow_succ, mul_pow]; ring
        _ = ((1 + c) / c) * b ^ N := by rw [hca]
    have hlim : Filter.Tendsto (fun N : ℕ ↦ ((1 + c) / c) * b ^ N) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hb0 hb1).const_mul ((1 + c) / c)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Filter.Eventually.of_forall fun N ↦ by positivity)
      (Filter.Eventually.of_forall hbound)

private lemma nat_succ_mul_three_fourths_pow_le_two (N : ℕ) :
    ((N : ℝ) + 1) * (3 / 4 : ℝ) ^ N ≤ 2 := by
  induction N using Nat.strongRecOn with
  | ind n ih =>
    rcases (by omega : n ≤ 2 ∨ 3 ≤ n) with hn | hn
    · interval_cases n <;> norm_num
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
      have hprev := ih (m + 2) (by omega)
      have hstep : ((m + 3 : ℕ) : ℝ) + 1 ≤ (4 / 3 : ℝ) * (((m + 2 : ℕ) : ℝ) + 1) := by
        push_cast; linarith
      calc (((m + 3 : ℕ) : ℝ) + 1) * (3 / 4 : ℝ) ^ (m + 3)
          ≤ ((4 / 3 : ℝ) * (((m + 2 : ℕ) : ℝ) + 1)) * ((3 / 4 : ℝ) * (3 / 4 : ℝ) ^ (m + 2)) := by
            rw [pow_succ']
            exact mul_le_mul hstep le_rfl (by positivity) (by positivity)
        _ = (((m + 2 : ℕ) : ℝ) + 1) * (3 / 4 : ℝ) ^ (m + 2) := by ring
        _ ≤ 2 := hprev

private lemma recC_real_roots_bound {r : ℝ} (hr0 : 0 < r) (hr4 : r < 1 / 4) :
    ∃ α β : ℝ, 0 < β ∧ β < α ∧ α < 1 - 2 * r ∧ α - β = Real.sqrt (1 - 4 * r) ∧
      ∀ N : ℕ, recC N r = geomConv α β N ∧ 0 ≤ recC N r ∧ recC N r ≤ ((N : ℝ) + 1) * α ^ N := by
  set s : ℝ := Real.sqrt (1 - 4 * r)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs_sq : s ^ 2 = 1 - 4 * r := Real.sq_sqrt (by linarith)
  refine ⟨(1 - 2 * r + s) / 2, (1 - 2 * r - s) / 2, ?_, ?_, ?_, by ring, fun N ↦ ?_⟩
  · have : s < 1 - 2 * r := by nlinarith
    linarith
  · linarith
  · have : s < 1 - 2 * r := by nlinarith
    linarith
  · have hsum : (1 - 2 * r + s) / 2 + (1 - 2 * r - s) / 2 = 1 - 2 * r := by ring
    have hprod : (1 - 2 * r + s) / 2 * ((1 - 2 * r - s) / 2) = r ^ 2 := by
      have hid : (1 - 2 * r + s) / 2 * ((1 - 2 * r - s) / 2) =
          ((1 - 2 * r) ^ 2 - s ^ 2) / 4 := by ring
      rw [hid, hs_sq]; ring
    have hs_lt : s < 1 - 2 * r := by nlinarith
    have hβ_pos : 0 < (1 - 2 * r - s) / 2 := by linarith
    have hβα : (1 - 2 * r - s) / 2 ≤ (1 - 2 * r + s) / 2 := by linarith
    have hα_pos : 0 ≤ (1 - 2 * r + s) / 2 := by linarith
    have hrec := recC_eq_geomConv_real hsum hprod N
    refine ⟨hrec, ?_, ?_⟩
    · rw [hrec, geomConv]
      exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (pow_nonneg hα_pos k) (pow_nonneg hβ_pos.le _)
    · rw [hrec, geomConv]
      calc ∑ k ∈ Finset.range (N + 1),
            ((1 - 2 * r + s) / 2) ^ k * ((1 - 2 * r - s) / 2) ^ (N - k)
          ≤ ∑ k ∈ Finset.range (N + 1), ((1 - 2 * r + s) / 2) ^ N := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            calc ((1 - 2 * r + s) / 2) ^ k * ((1 - 2 * r - s) / 2) ^ (N - k)
                ≤ ((1 - 2 * r + s) / 2) ^ k * ((1 - 2 * r + s) / 2) ^ (N - k) :=
                  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hβ_pos.le hβα _)
                    (pow_nonneg hα_pos k)
              _ = ((1 - 2 * r + s) / 2) ^ (k + (N - k)) := (pow_add _ k (N - k)).symm
              _ = ((1 - 2 * r + s) / 2) ^ N := by rw [Nat.add_sub_of_le hkN]
        _ = ((N : ℝ) + 1) * ((1 - 2 * r + s) / 2) ^ N := by simp [Nat.cast_add_one]

private lemma abs_recC_le_nat_succ_mul_pow {r : ℝ} (hr0 : 0 < r) (hr4 : 1 / 4 ≤ r) (N : ℕ) :
    |recC N r| ≤ ((N : ℝ) + 1) * r ^ N := by
  set s : ℝ := Real.sqrt (4 * r - 1)
  have hs_sq : s ^ 2 = 4 * r - 1 := Real.sq_sqrt (by linarith)
  set α : ℂ := (((1 - 2 * r) / 2 : ℝ) : ℂ) + ((s / 2 : ℝ) : ℂ) * Complex.I
  set β : ℂ := (((1 - 2 * r) / 2 : ℝ) : ℂ) + ((-(s / 2) : ℝ) : ℂ) * Complex.I
  have hsum : α + β = ((1 - 2 * r : ℝ) : ℂ) := by dsimp only [α, β]; push_cast; ring
  have hprod : α * β = ((r ^ 2 : ℝ) : ℂ) := by
    have hid : α * β = (((1 - 2 * r) / 2 : ℝ) : ℂ) ^ 2 -
        (((s / 2 : ℝ) : ℂ) * Complex.I) ^ 2 := by dsimp only [α, β]; push_cast; ring
    rw [hid, mul_pow, Complex.I_sq]
    have hreal : ((1 - 2 * r) / 2) ^ 2 - (s / 2) ^ 2 * (-1) = r ^ 2 := by
      have : (s / 2) ^ 2 = s ^ 2 / 4 := by ring
      rw [this, hs_sq]; ring
    exact_mod_cast hreal
  have hnorm_sq : ((1 - 2 * r) / 2) ^ 2 + (s / 2) ^ 2 = r ^ 2 := by
    have : (s / 2) ^ 2 = s ^ 2 / 4 := by ring
    rw [this, hs_sq]; ring
  have hα_norm : ‖α‖ = r := by
    dsimp only [α]; rw [Complex.norm_add_mul_I, hnorm_sq, Real.sqrt_sq hr0.le]
  have hβ_norm : ‖β‖ = r := by
    dsimp only [β]
    rw [Complex.norm_add_mul_I, show (-(s / 2)) ^ 2 = (s / 2) ^ 2 by ring,
      hnorm_sq, Real.sqrt_sq hr0.le]
  rw [← Real.norm_eq_abs, ← Complex.norm_real, recC_cast_eq_geomConv_complex hsum hprod N, geomConv]
  calc ‖∑ k ∈ Finset.range (N + 1), α ^ k * β ^ (N - k)‖
      ≤ ∑ k ∈ Finset.range (N + 1), ‖α ^ k * β ^ (N - k)‖ := norm_sum_le _ _
    _ = ∑ k ∈ Finset.range (N + 1), r ^ N := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [norm_mul, norm_pow, norm_pow, hα_norm, hβ_norm, ← pow_add, Nat.add_sub_of_le hkN]
    _ = ((N : ℝ) + 1) * r ^ N := by simp [Nat.cast_add_one]

private lemma abs_recC_le_two {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 2) (N : ℕ) :
    |recC N r| ≤ 2 := by
  by_cases hquarter : r < 1 / 4
  · obtain ⟨α, β, hβ0, _, hα_lt, hdiff, hN⟩ := recC_real_roots_bound hr0 hquarter
    obtain ⟨hrec, hnonneg, hle_sum⟩ := hN N
    rw [abs_of_nonneg hnonneg]
    by_cases heighth : r < 1 / 8
    · have hs_half : 1 / 2 < Real.sqrt (1 - 4 * r) := by
        have hsq : (Real.sqrt (1 - 4 * r)) ^ 2 = 1 - 4 * r := Real.sq_sqrt (by linarith)
        have hpos : 0 < Real.sqrt (1 - 4 * r) := Real.sqrt_pos.mpr (by linarith)
        nlinarith
      have hgeom := sub_mul_geomConv α β N
      rw [hdiff, ← hrec] at hgeom
      have hle1 : Real.sqrt (1 - 4 * r) * recC N r ≤ 1 := by
        rw [hgeom]
        have h1 : α ^ (N + 1) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
        have h2 : 0 ≤ β ^ (N + 1) := pow_nonneg hβ0.le (N + 1)
        linarith
      nlinarith
    · exact hle_sum.trans ((mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith) (by linarith : α ≤ 3 / 4) N) (by positivity)).trans
        (nat_succ_mul_three_fourths_pow_le_two N))
  · push Not at hquarter
    exact (abs_recC_le_nat_succ_mul_pow hr0 hquarter N).trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hr0.le (by linarith : r ≤ 3 / 4) N) (by positivity)).trans
      (nat_succ_mul_three_fourths_pow_le_two N))

private lemma tendsto_recC_zero {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 2) :
    Filter.Tendsto (fun N : ℕ ↦ recC N r) Filter.atTop (nhds 0) := by
  by_cases hquarter : r < 1 / 4
  · obtain ⟨α, β, hβ0, _, hα_lt, _, hN⟩ := recC_real_roots_bound hr0 hquarter
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_nat_succ_mul_pow_zero (by linarith : 0 ≤ α) (by linarith : α < 1))
      (Filter.Eventually.of_forall fun N ↦ (hN N).2.1)
      (Filter.Eventually.of_forall fun N ↦ (hN N).2.2)
  · push Not at hquarter
    rw [tendsto_zero_iff_abs_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_nat_succ_mul_pow_zero hr0.le (by linarith : r < 1))
      (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
      (Filter.Eventually.of_forall fun N ↦ abs_recC_le_nat_succ_mul_pow hr0 hquarter N)

private lemma tendsto_recCPrev_zero {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 2) :
    Filter.Tendsto (fun N : ℕ ↦ recCPrev N r) Filter.atTop (nhds 0) := by
  have hshift : Filter.Tendsto (fun N : ℕ ↦ recC (N - 1) r) Filter.atTop (nhds 0) :=
    (tendsto_recC_zero hr0 hr1).comp
      (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun n hn ↦ by omega⟩)
  refine hshift.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  simp [recCPrev, show N ≠ 0 by omega]

private lemma tendsto_two_mul_betaStarSum_odd :
    Filter.Tendsto (fun N : ℕ ↦ 2 * betaStarSum 1 1 (2 * N + 1)) Filter.atTop
      (nhds ((1 / 3) * Real.log (5 / 2))) := by
  have hint_const : ∫ u in (0 : ℝ)..1, 1 / (2 + 3 * u) = (1 / 3) * Real.log (5 / 2) := by
    have h1 : (3 : ℝ) * ∫ u in (0 : ℝ)..1, (2 + 3 * u)⁻¹ = Real.log (5 / 2) := by
      rw [intervalIntegral.mul_integral_comp_add_mul (f := Inv.inv) 3 2,
        show 2 + 3 * (0 : ℝ) = 2 by norm_num, show 2 + 3 * (1 : ℝ) = 5 by norm_num,
        integral_inv_of_pos (by norm_num) (by norm_num)]
    have h2 : (∫ u in (0 : ℝ)..1, 1 / (2 + 3 * u)) = ∫ u in (0 : ℝ)..1, (2 + 3 * u)⁻¹ := by
      simp only [one_div]
    rw [h2]; linarith
  have hinv_cont : ContinuousOn (fun u : ℝ ↦ 1 / (2 + 3 * u)) (Set.Icc (0 : ℝ) 1) :=
    continuousOn_const.div (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
      fun u hu ↦ by change 2 + 3 * u ≠ 0; linarith [hu.1]
  have hmeas : ∀ N : ℕ, MeasureTheory.AEStronglyMeasurable (limitDiff N)
      (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    intro N
    have hcont : ContinuousOn (limitDiff N) (Set.Icc (0 : ℝ) 1) :=
      (limitPoly_continuousOn N).sub hinv_cont
    exact (hcont.intervalIntegrable_of_Icc zero_le_one).1.mono_set Set.Ioo_subset_Ioc_self |>.1
  have hbound : ∀ N : ℕ, ∀ᵐ u ∂(MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)),
      ‖limitDiff N u‖ ≤ (2 : ℝ) := by
    intro N
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioo]
    refine Filter.Eventually.of_forall fun u hu ↦ ?_
    have hu0 : 0 < u := hu.1
    have hu1 : u < 1 := hu.2
    have hr0 : 0 < u / (1 + u) := by positivity
    have hr1 : u / (1 + u) < 1 / 2 := by rw [div_lt_div_iff₀ (by linarith) two_pos]; linarith
    have hc1 : |recC N (u / (1 + u))| ≤ 2 := abs_recC_le_two hr0 hr1 N
    have hc2 : |recCPrev N (u / (1 + u))| ≤ 2 := by
      dsimp only [recCPrev]
      split_ifs
      · norm_num
      · exact abs_recC_le_two hr0 hr1 (N - 1)
    rw [limitDiff_eq_formula N hu0.le, Real.norm_eq_abs, limitDiffFormula,
      abs_div, abs_of_pos (by positivity : 0 < (2 + 3 * u) * (1 + u) ^ 2)]
    rw [div_le_iff₀ (by positivity : 0 < (2 + 3 * u) * (1 + u) ^ 2)]
    have htri :
        |(1 + u) * (1 + 2 * u) * recC N (u / (1 + u)) + u ^ 2 * recCPrev N (u / (1 + u))| ≤
          (1 + u) * (1 + 2 * u) * 2 + u ^ 2 * 2 := by
      calc |(1 + u) * (1 + 2 * u) * recC N (u / (1 + u)) + u ^ 2 * recCPrev N (u / (1 + u))|
          ≤ |(1 + u) * (1 + 2 * u) * recC N (u / (1 + u))| +
              |u ^ 2 * recCPrev N (u / (1 + u))| :=
            abs_add_le _ _
        _ = (1 + u) * (1 + 2 * u) * |recC N (u / (1 + u))| +
              u ^ 2 * |recCPrev N (u / (1 + u))| := by
            rw [abs_mul, abs_mul, abs_mul,
              abs_of_pos (by positivity : 0 < 1 + u),
              abs_of_pos (by positivity : 0 < 1 + 2 * u),
              abs_of_nonneg (sq_nonneg u)]
        _ ≤ (1 + u) * (1 + 2 * u) * 2 + u ^ 2 * 2 := by nlinarith
    nlinarith
  have hbound_int : MeasureTheory.IntegrableOn (fun _ : ℝ ↦ (2 : ℝ)) (Set.Ioo (0 : ℝ) 1) :=
    (intervalIntegrable_const (c := (2 : ℝ)) (a := (0 : ℝ)) (b := 1)).1.mono_set
      Set.Ioo_subset_Ioc_self
  have hlim_pt : ∀ᵐ u ∂(MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)),
      Filter.Tendsto (fun N : ℕ ↦ limitDiff N u) Filter.atTop (nhds 0) := by
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioo]
    refine Filter.Eventually.of_forall fun u hu ↦ ?_
    have hu0 : 0 < u := hu.1
    have hu1 : u < 1 := hu.2
    have hr0 : 0 < u / (1 + u) := by positivity
    have hr1 : u / (1 + u) < 1 / 2 := by rw [div_lt_div_iff₀ (by linarith) two_pos]; linarith
    have h1 := tendsto_recC_zero hr0 hr1
    have h2 := tendsto_recCPrev_zero hr0 hr1
    have hform : Filter.Tendsto (fun N : ℕ ↦ limitDiffFormula N u) Filter.atTop (nhds 0) := by
      have hnum : Filter.Tendsto
          (fun N : ℕ ↦ (1 + u) * (1 + 2 * u) * recC N (u / (1 + u)) +
            u ^ 2 * recCPrev N (u / (1 + u)))
          Filter.atTop (nhds 0) := by
        simpa using (h1.const_mul ((1 + u) * (1 + 2 * u))).add (h2.const_mul (u ^ 2))
      simpa [limitDiffFormula] using hnum.div_const ((2 + 3 * u) * (1 + u) ^ 2)
    exact hform.congr fun N ↦ (limitDiff_eq_formula N hu0.le).symm
  have hdct := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (μ := MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) (bound := fun _ : ℝ ↦ (2 : ℝ))
    (Filter.Eventually.of_forall hmeas) (Filter.Eventually.of_forall hbound) hbound_int hlim_pt
  simp only [MeasureTheory.integral_zero] at hdct
  have hdct_int : Filter.Tendsto (fun N : ℕ ↦ ∫ u in (0 : ℝ)..1, limitDiff N u)
      Filter.atTop (nhds 0) := by
    refine hdct.congr fun N ↦ ?_
    rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hsub_int : ∀ N : ℕ,
      (∫ u in (0 : ℝ)..1, limitDiff N u) =
        2 * betaStarSum 1 1 (2 * N + 1) - (1 / 3) * Real.log (5 / 2) := by
    intro N
    rw [two_mul_betaStarSum_odd_eq_integral N, ← hint_const, ← intervalIntegral.integral_sub]
    · rfl
    · exact (limitPoly_continuousOn N).intervalIntegrable_of_Icc zero_le_one
    · exact hinv_cont.intervalIntegrable_of_Icc zero_le_one
  simpa only [hsub_int, sub_add_cancel, zero_add] using
    (hdct_int.add_const ((1 / 3) * Real.log (5 / 2)))

private lemma mod3Sum_combine_stepF (x hi : ℤ) :
    mod3Sum x hi (fun n ↦ 1 / (n : ℝ)) -
      mod3Sum x hi (fun n ↦ betaWeight1 n / (n : ℝ)) -
      mod3Sum x hi (fun n ↦ betaWeight2 n / ((n : ℝ) + 3 / 2)) =
    mod3Sum x hi (fun n ↦ betaStepF1 n + betaStepF2 n) := by
  rw [mod3Sum_def, mod3Sum_def, mod3Sum_def, mod3Sum_def,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
  rw [betaStepF1_def, betaStepF2_of_pos hn1]; ring

private lemma mod3Sum_mod_shift (k m : ℕ) (hi : ℤ) (f : ℕ → ℝ) :
    mod3Sum ((k + 3 * m : ℕ) : ℤ) hi f = mod3Sum (k : ℤ) hi f := by
  rw [mod3Sum_def, mod3Sum_def]
  congr 1; ext n
  simp only [Finset.mem_filter, and_congr_right_iff]; intro _
  change (n : ℤ) % 3 = ((k + 3 * m : ℕ) : ℤ) % 3 ↔ (n : ℤ) % 3 = (k : ℤ) % 3
  omega

private lemma mod3Sum_sub_three_eq (k m : ℕ) (hm : 3 ≤ m) (hmod : m % 3 = k % 3) (f : ℕ → ℝ) :
    mod3Sum (k : ℤ) ((m : ℤ) - 3) f = mod3Sum (k : ℤ) (m : ℤ) f - f m := by
  have hm3 : (m : ℤ) - 3 = ((m - 3 : ℕ) : ℤ) := by omega
  rw [mod3Sum_def, mod3Sum_def, hm3, Int.toNat_natCast, Int.toNat_natCast]
  have hset :
      (Finset.Icc 1 m).filter (fun n : ℕ ↦ (n : ℤ) ≡ (k : ℤ) [ZMOD 3]) =
        insert m ((Finset.Icc 1 (m - 3)).filter (fun n : ℕ ↦ (n : ℤ) ≡ (k : ℤ) [ZMOD 3])) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
    have hmod_iff : ((n : ℤ) ≡ (k : ℤ) [ZMOD 3]) ↔ n % 3 = k % 3 := by
      change (n : ℤ) % 3 = (k : ℤ) % 3 ↔ n % 3 = k % 3; omega
    rw [hmod_iff]
    refine ⟨fun ⟨⟨hn1, hnm⟩, hnk⟩ ↦
      if h : n = m then Or.inl h else Or.inr ⟨⟨hn1, by omega⟩, hnk⟩, ?_⟩
    rintro (rfl | ⟨⟨hn1, hnm3⟩, hnk⟩)
    · exact ⟨⟨by omega, le_rfl⟩, hmod⟩
    · exact ⟨⟨hn1, by omega⟩, hnk⟩
  have hnot : m ∉ (Finset.Icc 1 (m - 3)).filter (fun n : ℕ ↦ (n : ℤ) ≡ (k : ℤ) [ZMOD 3]) := by
    simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  rw [hset, Finset.sum_insert hnot]; ring

private lemma mod3Sum_stepF_eq_sum_range (k m : ℕ) :
    mod3Sum (k : ℤ) (m : ℤ) (fun n ↦ betaStepF1 n + betaStepF2 n) =
      ∑ n ∈ Finset.range (m + 1),
        (if 0 < n ∧ n % 3 = k % 3 then betaStepF1 n + betaStepF2 n else 0) := by
  rw [mod3Sum_def, Int.toNat_natCast, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext n
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
  have hmod_iff : ((n : ℤ) ≡ (k : ℤ) [ZMOD 3]) ↔ n % 3 = k % 3 := by
    change (n : ℤ) % 3 = (k : ℤ) % 3 ↔ n % 3 = k % 3; omega
  rw [hmod_iff]; omega

private lemma abs_betaStepF2_le {n : ℕ} (hn : 1 ≤ n) : |betaStepF2 n| ≤ 2 / (n : ℝ) := by
  rw [betaStepF2_of_pos hn, abs_div, abs_neg,
    abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 3 / 2)]
  have hw : |betaWeight2 n| ≤ 2 := by
    rw [betaWeight2_def]
    have h1 : |if 2 ∣ n then (1 / 4 : ℝ) * (-1 : ℝ) ^ (n / 2) / (2 : ℝ) ^ n else 0| ≤
        1 / 4 := by
      split_ifs
      · have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
        rw [abs_div, abs_mul, abs_of_pos (by norm_num), abs_pow, abs_neg, abs_one, one_pow,
          mul_one, abs_of_pos (by positivity)]
        exact div_le_of_le_mul₀ (by positivity) (by norm_num) (by linarith)
      · norm_num
    have h2 : |if 2 ∣ (n - 1) then (1 / 4 : ℝ) * (-1 : ℝ) ^ ((n - 1) / 2) / (2 : ℝ) ^ n else 0| ≤
        1 / 4 := by
      split_ifs
      · have hp : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
        rw [abs_div, abs_mul, abs_of_pos (by norm_num), abs_pow, abs_neg, abs_one, one_pow,
          mul_one, abs_of_pos (by positivity)]
        exact div_le_of_le_mul₀ (by positivity) (by norm_num) (by linarith)
      · norm_num
    have h3 : |if 3 ∣ n then (3 / 4 : ℝ) / (2 : ℝ) ^ (2 * n / 3) else 0| ≤ 3 / 4 := by
      split_ifs
      · have hp : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * n / 3) := one_le_pow₀ (by norm_num)
        rw [abs_div, abs_of_pos (by norm_num), abs_of_pos (by positivity)]
        exact div_le_of_le_mul₀ (by positivity) (by norm_num) (by linarith)
      · norm_num
    calc |1 / 2 + (if 2 ∣ n then (1 / 4 : ℝ) * (-1 : ℝ) ^ (n / 2) / (2 : ℝ) ^ n else 0) +
          (if 2 ∣ (n - 1) then (1 / 4 : ℝ) * (-1 : ℝ) ^ ((n - 1) / 2) / (2 : ℝ) ^ n else 0) -
          (if 3 ∣ n then (3 / 4 : ℝ) / (2 : ℝ) ^ (2 * n / 3) else 0)|
        ≤ |1 / 2 + (if 2 ∣ n then (1 / 4 : ℝ) * (-1 : ℝ) ^ (n / 2) / (2 : ℝ) ^ n else 0) +
            (if 2 ∣ (n - 1) then (1 / 4 : ℝ) * (-1 : ℝ) ^ ((n - 1) / 2) / (2 : ℝ) ^ n else 0)| +
          |if 3 ∣ n then (3 / 4 : ℝ) / (2 : ℝ) ^ (2 * n / 3) else 0| := abs_sub _ _
      _ ≤ |1 / 2 + (if 2 ∣ n then (1 / 4 : ℝ) * (-1 : ℝ) ^ (n / 2) / (2 : ℝ) ^ n else 0)| +
          |if 2 ∣ (n - 1) then (1 / 4 : ℝ) * (-1 : ℝ) ^ ((n - 1) / 2) / (2 : ℝ) ^ n else 0| +
          |if 3 ∣ n then (3 / 4 : ℝ) / (2 : ℝ) ^ (2 * n / 3) else 0| := by
            linarith [abs_add_le
              (1 / 2 + (if 2 ∣ n then (1 / 4 : ℝ) * (-1 : ℝ) ^ (n / 2) / (2 : ℝ) ^ n else 0))
              (if 2 ∣ (n - 1) then (1 / 4 : ℝ) * (-1 : ℝ) ^ ((n - 1) / 2) / (2 : ℝ) ^ n else 0)]
      _ ≤ |(1 / 2 : ℝ)| +
          |if 2 ∣ n then (1 / 4 : ℝ) * (-1 : ℝ) ^ (n / 2) / (2 : ℝ) ^ n else 0| +
          |if 2 ∣ (n - 1) then (1 / 4 : ℝ) * (-1 : ℝ) ^ ((n - 1) / 2) / (2 : ℝ) ^ n else 0| +
          |if 3 ∣ n then (3 / 4 : ℝ) / (2 : ℝ) ^ (2 * n / 3) else 0| := by
            linarith [abs_add_le (1 / 2 : ℝ)
              (if 2 ∣ n then (1 / 4 : ℝ) * (-1 : ℝ) ^ (n / 2) / (2 : ℝ) ^ n else 0)]
      _ ≤ 2 := by rw [abs_of_pos (by norm_num)]; linarith
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  exact div_le_div₀ (by norm_num) hw hnR (by linarith)

private lemma tendsto_betaStepF2_comp_zero {u : ℕ → ℕ}
    (hu : Filter.Tendsto u Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun m : ℕ ↦ betaStepF2 (u m)) Filter.atTop (nhds 0) := by
  have huR : Filter.Tendsto (fun m : ℕ ↦ (u m : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp hu
  have hdiv : Filter.Tendsto (fun m : ℕ ↦ 2 / (u m : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop huR
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiv
    (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
  filter_upwards [hu.eventually (Filter.eventually_ge_atTop 1)] with m hm
  exact abs_betaStepF2_le hm

private lemma tendsto_ite_betaLogIntegral_zero (P : ℕ → Prop) [DecidablePred P]
    {u : ℕ → ℕ} (hu : Filter.Tendsto u Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun m : ℕ ↦ if P m then betaLogIntegral (u m) else 0)
      Filter.atTop (nhds 0) := by
  have hpow : Filter.Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ (u m)) Filter.atTop Filter.atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp hu
  have hdiv : Filter.Tendsto (fun m : ℕ ↦ Real.log 2 / (2 : ℝ) ^ (u m)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hpow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiv
    (Filter.Eventually.of_forall fun m ↦ ?_) (Filter.Eventually.of_forall fun m ↦ ?_)
  · split_ifs
    · exact betaLogIntegral_nonneg (u m)
    · exact le_rfl
  · split_ifs
    · exact betaLogIntegral_le (u m)
    · exact div_nonneg (Real.log_nonneg (by norm_num)) (by positivity)

private lemma tendsto_mod3Sum_stepF (k : ℕ) :
    Filter.Tendsto
      (fun m : ℕ ↦ mod3Sum (k : ℤ) ((k + 3 * m : ℕ) : ℤ) (fun n ↦ betaStepF1 n + betaStepF2 n))
      Filter.atTop (nhds (betaLimitG k)) := by
  rw [betaLimitG_eq_tsum_stepF k]
  have hsum := (summable_betaLimitG_stepF k).hasSum.tendsto_sum_nat
  have hidx : Filter.Tendsto (fun m : ℕ ↦ k + 3 * m + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ by omega⟩
  exact (hsum.comp hidx).congr fun m ↦ (mod3Sum_stepF_eq_sum_range k (k + 3 * m)).symm

private lemma tendsto_mod3Sum_stepF_sub_betaStepF2 (k : ℕ) :
    Filter.Tendsto
      (fun m : ℕ ↦
        mod3Sum (k : ℤ) ((k + 3 * m : ℕ) : ℤ) (fun n ↦ betaStepF1 n + betaStepF2 n) -
          betaStepF2 (k + 3 * m))
      Filter.atTop (nhds (betaLimitG k)) := by
  have h1 := tendsto_mod3Sum_stepF k
  have h2 := tendsto_betaStepF2_comp_zero (u := fun m : ℕ ↦ k + 3 * m)
    (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ by omega⟩)
  simpa only [sub_zero] using h1.sub h2

private lemma two_mul_betaStarQ_one_one (q a : ℕ) (hq : q < 3) (ha : 1 ≤ a) :
    2 * betaStarQ 1 1 (6 * a + 2 * q + 1) =
      mod3Sum (q : ℤ) ((q + 3 * a : ℕ) : ℤ) (fun n ↦ betaStepF1 n + betaStepF2 n) -
        betaStepF2 (q + 3 * a) := by
  rw [betaStarQ_def]
  have hx : (((6 * a + 2 * q + 1 : ℕ) : ℤ) + 1) / 2 - (1 : ℕ) = ((q + 3 * a : ℕ) : ℤ) := by
    omega
  have hr1 : ((1 : ℕ) : ℤ) - 1 = 0 := by norm_num
  have hr2 : ((1 : ℕ) : ℤ) - 2 = -1 := by norm_num
  change (2 : ℝ) * ((1 / 2 : ℝ) *
    (mod3Sum ((((6 * a + 2 * q + 1 : ℕ) : ℤ) + 1) / 2 - (1 : ℕ))
        ((((6 * a + 2 * q + 1 : ℕ) : ℤ) + 1) / 2 - (1 : ℕ)) (fun n ↦ 1 / (n : ℝ)) -
      mod3Sum ((((6 * a + 2 * q + 1 : ℕ) : ℤ) + 1) / 2 - (1 : ℕ))
        (((((6 * a + 2 * q + 1 : ℕ) : ℤ) + 1) / 2 - (1 : ℕ)) + 3 * ((((1 : ℕ) : ℤ) - 1) / 2))
        (fun n ↦ betaWeight1 n / (n : ℝ)) -
      mod3Sum ((((6 * a + 2 * q + 1 : ℕ) : ℤ) + 1) / 2 - (1 : ℕ))
        (((((6 * a + 2 * q + 1 : ℕ) : ℤ) + 1) / 2 - (1 : ℕ)) + 3 * ((((1 : ℕ) : ℤ) - 2) / 2))
        (fun n ↦ betaWeight2 n / ((n : ℝ) + 3 / 2)))) = _
  rw [hx, hr1, hr2, show (0 : ℤ) / 2 = 0 by norm_num, mul_zero, add_zero,
    show (-1 : ℤ) / 2 = -1 by norm_num, show ((q + 3 * a : ℕ) : ℤ) + 3 * (-1) =
      ((q + 3 * a : ℕ) : ℤ) - 3 by ring,
    mod3Sum_mod_shift q a, mod3Sum_mod_shift q a, mod3Sum_mod_shift q a,
    mod3Sum_sub_three_eq q (q + 3 * a) (by omega) (by omega),
    ← sub_add, mod3Sum_combine_stepF, betaStepF2_of_pos (by omega : 1 ≤ q + 3 * a)]
  ring

private lemma betaLimitG_of_lt_three {q : ℕ} (hq : q < 3) :
    betaLimitG q = (1 / 3) * Real.log (5 / 2) := by
  have hsub : Filter.Tendsto (fun a : ℕ ↦ 2 * betaStarSum 1 1 (6 * a + 2 * q + 1))
      Filter.atTop (nhds ((1 / 3) * Real.log (5 / 2))) := by
    have hidx : Filter.Tendsto (fun a : ℕ ↦ 3 * a + q) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩
    exact (tendsto_two_mul_betaStarSum_odd.comp hidx).congr fun a ↦ by
      dsimp only [Function.comp_apply]; congr 2; omega
  have hq_lim := tendsto_mod3Sum_stepF_sub_betaStepF2 q
  have hpar : ∀ a : ℕ, ((6 * a + 2 * q + 1 : ℕ) : ℤ) ≡ (1 : ℤ) [ZMOD 2] := fun a ↦ by
    change ((6 * a + 2 * q + 1 : ℕ) : ℤ) % 2 = 1 % 2; omega
  rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2) with rfl | rfl | rfl
  · have hlog : Filter.Tendsto (fun a : ℕ ↦ betaLogIntegral (2 * a)) Filter.atTop (nhds 0) := by
      simpa using tendsto_ite_betaLogIntegral_zero (fun _ : ℕ ↦ True)
        (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩)
    have hadd := hq_lim.add hlog
    rw [add_zero] at hadd
    have hrhs : Filter.Tendsto (fun a : ℕ ↦ 2 * betaStarSum 1 1 (6 * a + 2 * 0 + 1))
        Filter.atTop (nhds (betaLimitG 0)) := by
      refine hadd.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with a ha
      have hdvd : (6 : ℤ) ∣ ((6 * a + 2 * 0 + 1 : ℕ) : ℤ) - 2 * (1 : ℕ) + 1 := ⟨a, by omega⟩
      have hnn : 0 ≤ ((6 * a + 2 * 0 + 1 : ℕ) : ℤ) - 2 * (1 : ℕ) + 1 := by omega
      rw [betaStarSum_eq_Q_add_integral_of_dvd (Or.inl rfl) (hpar a) hnn hdvd,
        mul_add, two_mul_betaStarQ_one_one 0 a (by omega) ha,
        show ((((6 * a + 2 * 0 + 1 : ℕ) : ℤ) + (1 : ℕ) + 1) / 3 - 1).toNat = 2 * a by omega]
      ring
    exact tendsto_nhds_unique hrhs hsub
  · have hrhs : Filter.Tendsto (fun a : ℕ ↦ 2 * betaStarSum 1 1 (6 * a + 2 * 1 + 1))
        Filter.atTop (nhds (betaLimitG 1)) := by
      refine hq_lim.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with a ha
      have hndvd : ¬ (6 : ℤ) ∣ ((6 * a + 2 * 1 + 1 : ℕ) : ℤ) - 2 * (1 : ℕ) + 1 := by omega
      rw [betaStarSum_eq_Q_of_not_dvd (Or.inl rfl) (hpar a) hndvd,
        two_mul_betaStarQ_one_one 1 a (by omega) ha]
    exact tendsto_nhds_unique hrhs hsub
  · have hrhs : Filter.Tendsto (fun a : ℕ ↦ 2 * betaStarSum 1 1 (6 * a + 2 * 2 + 1))
        Filter.atTop (nhds (betaLimitG 2)) := by
      refine hq_lim.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with a ha
      have hndvd : ¬ (6 : ℤ) ∣ ((6 * a + 2 * 2 + 1 : ℕ) : ℤ) - 2 * (1 : ℕ) + 1 := by omega
      rw [betaStarSum_eq_Q_of_not_dvd (Or.inl rfl) (hpar a) hndvd,
        two_mul_betaStarQ_one_one 2 a (by omega) ha]
    exact tendsto_nhds_unique hrhs hsub

/-- Exact evaluation `betaLimitG k = (1 / 3) * Real.log (5 / 2)` for every `k : ℕ`. -/
theorem betaLimitG_eq_third_log : ∀ k : ℕ, betaLimitG k = (1 / 3) * Real.log (5 / 2) := fun k ↦ by
  rw [betaLimitG_mod k]
  exact betaLimitG_of_lt_three (Nat.mod_lt k (by omega))

@[simp, grind =] theorem betaLimitG_zero : betaLimitG 0 = (1 / 3) * Real.log (5 / 2) :=
  betaLimitG_eq_third_log 0

@[simp, grind =] theorem betaLimitG_one : betaLimitG 1 = (1 / 3) * Real.log (5 / 2) :=
  betaLimitG_eq_third_log 1

@[simp, grind =] theorem betaLimitG_two : betaLimitG 2 = (1 / 3) * Real.log (5 / 2) :=
  betaLimitG_eq_third_log 2

/-! ### Residue-Class Limits and Proof of Theorem 3 -/

private lemma tendsto_two_mul_betaStar_mod_six_even_of_four_le {t' : ℕ} (ht' : 4 ≤ t')
    (heven : Even t') :
    Filter.Tendsto (fun m : ℕ ↦ 2 * betaStar (t' + 6 * m)) Filter.atTop
      (nhds (betaLimitG (t' / 2 - 2) + betaLimitG (t' / 2 - 1))) := by
  rcases heven with ⟨r, rfl⟩
  have hr2 : 2 ≤ r := by omega
  let k₁ : ℕ := (r + r) / 2 - 2
  let k₂ : ℕ := (r + r) / 2 - 1
  have h1 := tendsto_mod3Sum_stepF k₁
  have h2 := tendsto_mod3Sum_stepF_sub_betaStepF2 k₂
  have h3 := tendsto_ite_betaLogIntegral_zero
    (fun m : ℕ ↦ (6 : ℤ) ∣ ((r + r + 6 * m : ℕ) : ℤ) - 4)
    (u := fun m : ℕ ↦ (r + r + 6 * m + 2) / 3 - 1)
    (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ by omega⟩)
  have h4 := tendsto_ite_betaLogIntegral_zero
    (fun m : ℕ ↦ (6 : ℤ) ∣ ((r + r + 6 * m : ℕ) : ℤ) - 2)
    (u := fun m : ℕ ↦ (r + r + 6 * m + 1) / 3 - 1)
    (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ by omega⟩)
  have hsum : Filter.Tendsto
      (fun m : ℕ ↦
        mod3Sum (k₁ : ℤ) ((k₁ + 3 * m : ℕ) : ℤ) (fun n ↦ betaStepF1 n + betaStepF2 n) +
          (mod3Sum (k₂ : ℤ) ((k₂ + 3 * m : ℕ) : ℤ) (fun n ↦ betaStepF1 n + betaStepF2 n) -
            betaStepF2 (k₂ + 3 * m)) +
          (if (6 : ℤ) ∣ ((r + r + 6 * m : ℕ) : ℤ) - 4 then
            betaLogIntegral ((r + r + 6 * m + 2) / 3 - 1) else 0) +
          (if (6 : ℤ) ∣ ((r + r + 6 * m : ℕ) : ℤ) - 2 then
            betaLogIntegral ((r + r + 6 * m + 1) / 3 - 1) else 0))
      Filter.atTop (nhds (betaLimitG k₁ + betaLimitG k₂)) := by
    simpa only [add_zero] using ((h1.add h2).add h3).add h4
  refine hsum.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with m hm
  have hev_m : Even (r + r + 6 * m) := ⟨r + 3 * m, by ring⟩
  have hk₁ : ((r + r + 6 * m : ℕ) : ℤ) / 2 - 2 = ((k₁ + 3 * m : ℕ) : ℤ) := by
    rw [show k₁ = r - 2 by dsimp only [k₁]; omega]; omega
  have hk₂ : ((r + r + 6 * m : ℕ) : ℤ) / 2 - 1 = ((k₂ + 3 * m : ℕ) : ℤ) := by
    rw [show k₂ = r - 1 by dsimp only [k₂]; omega]; omega
  have hk₂4 : ((r + r + 6 * m : ℕ) : ℤ) / 2 - 4 = ((k₂ + 3 * m : ℕ) : ℤ) - 3 := by
    rw [show k₂ = r - 1 by dsimp only [k₂]; omega]; omega
  rw [betaStar_eq_even (by omega) hev_m, hk₁, hk₂, hk₂4,
    mod3Sum_mod_shift k₁ m, mod3Sum_mod_shift k₁ m, mod3Sum_mod_shift k₁ m,
    mod3Sum_mod_shift k₂ m, mod3Sum_mod_shift k₂ m, mod3Sum_mod_shift k₂ m,
    mod3Sum_sub_three_eq k₂ (k₂ + 3 * m) (by omega) (by omega),
    betaStepF2_of_pos (by omega : 1 ≤ k₂ + 3 * m)]
  have hc1 := mod3Sum_combine_stepF (k₁ : ℤ) ((k₁ + 3 * m : ℕ) : ℤ)
  have hc2 := mod3Sum_combine_stepF (k₂ : ℤ) ((k₂ + 3 * m : ℕ) : ℤ)
  linear_combination -hc1 - hc2

/-- Limit of `2 * betaStar (t' + 6 * m)` as `m → ∞` for even `t' ≥ 2`. -/
theorem tendsto_two_mul_betaStar_mod_six_even {t' : ℕ} (ht' : 2 ≤ t') (heven : Even t') :
    Filter.Tendsto (fun m : ℕ ↦ 2 * betaStar (t' + 6 * m)) Filter.atTop
      (nhds (betaLimitG (t' / 2 - 2) + betaLimitG (t' / 2 - 1))) := by
  by_cases ht4 : 4 ≤ t'
  · exact tendsto_two_mul_betaStar_mod_six_even_of_four_le ht4 heven
  · have ht2 : t' = 2 := by rcases heven with ⟨r, rfl⟩; omega
    subst ht2
    have h8 := tendsto_two_mul_betaStar_mod_six_even_of_four_le (t' := 8) (by omega) (by decide)
    have hshift : Filter.Tendsto (fun m : ℕ ↦ 2 * betaStar (8 + 6 * (m - 1))) Filter.atTop
        (nhds (betaLimitG (8 / 2 - 2) + betaLimitG (8 / 2 - 1))) :=
      h8.comp (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun m hm ↦ by omega⟩)
    have hlim : betaLimitG (8 / 2 - 2) + betaLimitG (8 / 2 - 1) =
        betaLimitG (2 / 2 - 2) + betaLimitG (2 / 2 - 1) := by
      simp only [betaLimitG_eq_third_log]
    rw [hlim] at hshift
    refine hshift.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    congr 2; omega

/-- Limit of `2 * betaStar (t' + 6 * m)` as `m → ∞` for odd `t' ≥ 5`. -/
theorem tendsto_two_mul_betaStar_mod_six_odd {t' : ℕ} (ht' : 5 ≤ t') (hodd : Odd t') :
    Filter.Tendsto (fun m : ℕ ↦ 2 * betaStar (t' + 6 * m)) Filter.atTop
      (nhds (betaLimitG ((t' - 1) / 2) + betaLimitG ((t' - 5) / 2))) := by
  rcases hodd with ⟨r, rfl⟩
  let k₁ : ℕ := (2 * r + 1 - 1) / 2
  let k₂ : ℕ := (2 * r + 1 - 5) / 2
  have h1 := tendsto_mod3Sum_stepF_sub_betaStepF2 k₁
  have h2 := tendsto_mod3Sum_stepF k₂
  have h3 := tendsto_ite_betaLogIntegral_zero
    (fun m : ℕ ↦ (6 : ℤ) ∣ ((2 * r + 1 + 6 * m : ℕ) : ℤ) - 1)
    (u := fun m : ℕ ↦ (2 * r + 1 + 6 * m + 2) / 3 - 1)
    (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ by omega⟩)
  have h4 := tendsto_ite_betaLogIntegral_zero
    (fun m : ℕ ↦ (6 : ℤ) ∣ ((2 * r + 1 + 6 * m : ℕ) : ℤ) - 5)
    (u := fun m : ℕ ↦ (2 * r + 1 + 6 * m + 1) / 3 - 1)
    (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ by omega⟩)
  have hsum : Filter.Tendsto
      (fun m : ℕ ↦
        (mod3Sum (k₁ : ℤ) ((k₁ + 3 * m : ℕ) : ℤ) (fun n ↦ betaStepF1 n + betaStepF2 n) -
            betaStepF2 (k₁ + 3 * m)) +
          mod3Sum (k₂ : ℤ) ((k₂ + 3 * m : ℕ) : ℤ) (fun n ↦ betaStepF1 n + betaStepF2 n) +
          (if (6 : ℤ) ∣ ((2 * r + 1 + 6 * m : ℕ) : ℤ) - 1 then
            betaLogIntegral ((2 * r + 1 + 6 * m + 2) / 3 - 1) else 0) +
          (if (6 : ℤ) ∣ ((2 * r + 1 + 6 * m : ℕ) : ℤ) - 5 then
            betaLogIntegral ((2 * r + 1 + 6 * m + 1) / 3 - 1) else 0))
      Filter.atTop (nhds (betaLimitG k₁ + betaLimitG k₂)) := by
    simpa only [add_zero] using ((h1.add h2).add h3).add h4
  refine hsum.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with m hm
  have hodd_m : Odd (2 * r + 1 + 6 * m) := ⟨r + 3 * m, by ring⟩
  have hk₁ : (((2 * r + 1 + 6 * m : ℕ) : ℤ) - 1) / 2 = ((k₁ + 3 * m : ℕ) : ℤ) := by
    rw [show k₁ = r by dsimp only [k₁]; omega]; omega
  have hk₂ : (((2 * r + 1 + 6 * m : ℕ) : ℤ) - 5) / 2 = ((k₂ + 3 * m : ℕ) : ℤ) := by
    rw [show k₂ = r - 2 by dsimp only [k₂]; omega]; omega
  rw [betaStar_eq_odd hodd_m, hk₁, hk₂,
    mod3Sum_mod_shift k₁ m, mod3Sum_mod_shift k₁ m, mod3Sum_mod_shift k₁ m,
    mod3Sum_mod_shift k₂ m, mod3Sum_mod_shift k₂ m, mod3Sum_mod_shift k₂ m,
    mod3Sum_sub_three_eq k₁ (k₁ + 3 * m) (by omega) (by omega),
    betaStepF2_of_pos (by omega : 1 ≤ k₁ + 3 * m)]
  have hc1 := mod3Sum_combine_stepF (k₁ : ℤ) ((k₁ + 3 * m : ℕ) : ℤ)
  have hc2 := mod3Sum_combine_stepF (k₂ : ℤ) ((k₂ + 3 * m : ℕ) : ℤ)
  linear_combination -hc1 - hc2

private lemma tendsto_mod_six_branch (j : ℕ) (hj : j < 6) :
    Filter.Tendsto (fun m : ℕ ↦ 2 * betaStar (j + 5 + 6 * m)) Filter.atTop
      (nhds ((2 / 3) * Real.log (5 / 2))) := by
  have hval : ∀ a b : ℕ, betaLimitG a + betaLimitG b = (2 / 3) * Real.log (5 / 2) := fun a b ↦ by
    rw [betaLimitG_eq_third_log a, betaLimitG_eq_third_log b]; ring
  interval_cases j
  · simpa only [zero_add, hval] using
      tendsto_two_mul_betaStar_mod_six_odd (t' := 5) (by omega) (by decide)
  · simpa only [hval] using
      tendsto_two_mul_betaStar_mod_six_even (t' := 6) (by omega) (by decide)
  · simpa only [hval] using
      tendsto_two_mul_betaStar_mod_six_odd (t' := 7) (by omega) (by decide)
  · simpa only [hval] using
      tendsto_two_mul_betaStar_mod_six_even (t' := 8) (by omega) (by decide)
  · simpa only [hval] using
      tendsto_two_mul_betaStar_mod_six_odd (t' := 9) (by omega) (by decide)
  · simpa only [hval] using
      tendsto_two_mul_betaStar_mod_six_even (t' := 10) (by omega) (by decide)

/-- Limit of `2 * betaStar t` as `t → ∞`: `2 * betaStar t → (2 / 3) * Real.log (5 / 2)`. -/
theorem tendsto_two_mul_betaStar :
    Filter.Tendsto (fun t : ℕ ↦ 2 * betaStar t) Filter.atTop
      (nhds ((2 / 3) * Real.log (5 / 2))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hex : ∀ j : ℕ, ∃ M : ℕ, j < 6 → ∀ m : ℕ, M ≤ m →
      dist (2 * betaStar (j + 5 + 6 * m)) ((2 / 3) * Real.log (5 / 2)) < ε := by
    intro j
    by_cases hj : j < 6
    · obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp (tendsto_mod_six_branch j hj) ε hε
      exact ⟨M, fun _ ↦ hM⟩
    · exact ⟨0, fun h ↦ absurd h hj⟩
  choose M hM using hex
  let Mmax : ℕ := (Finset.range 6).sup M
  refine ⟨5 + 6 * Mmax, fun t ht ↦ ?_⟩
  let j : ℕ := (t - 5) % 6
  let m : ℕ := (t - 5) / 6
  have hj : j < 6 := Nat.mod_lt (t - 5) (by omega)
  have ht_eq : t = j + 5 + 6 * m := by dsimp only [j, m]; omega
  have hle_max : M j ≤ Mmax := Finset.le_sup (f := M) (Finset.mem_range.mpr hj)
  have hmax_le : Mmax ≤ m := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  rw [ht_eq]
  exact hM j hj m (hle_max.trans hmax_le)

/-- Limit of `gammaStar t = 1 / (2 * betaStar t)` as `t → ∞`:
`gammaStar t → 3 / (2 * Real.log (5 / 2))`. -/
theorem tendsto_gammaStar :
    Filter.Tendsto gammaStar Filter.atTop (nhds (3 / (2 * Real.log (5 / 2)))) := by
  have hlog : 0 < Real.log (5 / 2) := Real.log_pos (by norm_num)
  have hne : (2 / 3 : ℝ) * Real.log (5 / 2) ≠ 0 := by positivity
  have hinv := (tendsto_const_nhds (x := (1 : ℝ))).div tendsto_two_mul_betaStar hne
  have heq : (1 : ℝ) / ((2 / 3 : ℝ) * Real.log (5 / 2)) = 3 / (2 * Real.log (5 / 2)) := by
    field_simp [hlog.ne']
  rw [heq] at hinv
  exact hinv.congr fun t ↦ (gammaStar_def t).symm

end Papers.arxiv_2406_18480

end
