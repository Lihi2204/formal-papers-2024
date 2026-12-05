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

public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The E-Harmonic Function and Family Definitions

This module defines the E-harmonic function `E(n) = exp (harmonic n)` together with the two
two-parameter formula families `L(n, k)` (`diffFormula`) and `P(n, k)` (`prodFormula`), and
establishes the E-Harmonic Linearization Theorem (`lim_{n → ∞} E(n) / n = exp γ`) along with
its difference and product corollaries.

## Main declarations

* `Papers.arxiv_2405_12246.eHarmonic`: the E-harmonic function `E(n) = exp (harmonic n)`.
* `Papers.arxiv_2405_12246.diffFormula`: the two-parameter difference family
  `L(n, k) = H_n + log (exp (∑_{i=1}^k 1 / (n + i)) - 1) - log k`.
* `Papers.arxiv_2405_12246.prodFormula`: the two-parameter product family
  `P(n, k) = H_{n+k} - (1 / (k + 1)) ∑_{i=1}^k i / (n + i) - (1 / (k + 1)) log ((n+k)! / (n-1)!)`.
* `Papers.arxiv_2405_12246.tendsto_eHarmonic_div_nat`: the E-Harmonic Linearization Theorem
  `lim_{n → ∞} E(n) / n = exp γ`.
* `Papers.arxiv_2405_12246.tendsto_eHarmonic_succ_sub`: successive difference limit
  `lim_{n → ∞} (E(n + 1) - E(n)) = exp γ`.
* `Papers.arxiv_2405_12246.tendsto_eHarmonic_add_sub`: `k`-step difference limit
  `lim_{n → ∞} (E(n + k) - E(n)) = k * exp γ`.
* `Papers.arxiv_2405_12246.tendsto_eHarmonic_mul_succ_div`: consecutive product limit
  `lim_{n → ∞} E(n + 1) * E(n) / (n^2 + n) = exp (2 * γ)`.

## Source correspondence

* `main.tex` (`arXiv:2405.12246v1`):
  * Section 2, display `E(n) = e^{H_n}` (line 49): `eHarmonic`.
  * Section 2, Theorem 2.1 (E-Harmonic Linearization Theorem, lines 78–100):
    `tendsto_eHarmonic_div_nat`, `tendsto_eHarmonic_succ_sub`, `tendsto_eHarmonic_add_sub`.
  * Section 3.2, product limit `lim_{n → ∞} E(n+1) E(n) / (n^2 + n) = e^{2γ}` (line 138):
    `tendsto_eHarmonic_mul_succ_div`.
  * Section 4.1, definition of `L(n, k)` (line 193): `diffFormula`.
  * Section 4.2, definition of `P(n, k)` (lines 236, 251): `prodFormula`.

## Formalization Notes

None. (In Theorem 2.1, line 86 writes `lim_{n → ∞} E(n) = lim_{n → ∞} e^γ n` as informal
asymptotic shorthand, immediately clarified on line 97 as `lim_{n → ∞} E(n) / n = e^γ`.)
-/

@[expose] public section

open Filter Real
open scoped Nat Topology

namespace Papers.arxiv_2405_12246

/-! ### Definitions and basic algebraic identities -/

/-- The E-harmonic function `E(n) = exp (H_n)` where `H_n = harmonic n`. -/
noncomputable def eHarmonic (n : ℕ) : ℝ :=
  Real.exp (harmonic n)

/-- Definitional unfolding of `eHarmonic`. -/
theorem eHarmonic_def (n : ℕ) : eHarmonic n = Real.exp (harmonic n) :=
  rfl

@[simp, grind =]
theorem eHarmonic_zero : eHarmonic 0 = 1 := by
  simp [eHarmonic_def]

/-- Positivity of `eHarmonic n` for every `n : ℕ`. -/
theorem eHarmonic_pos (n : ℕ) : 0 < eHarmonic n :=
  Real.exp_pos _

@[simp, grind =]
theorem log_eHarmonic (n : ℕ) : Real.log (eHarmonic n) = (harmonic n : ℝ) :=
  Real.log_exp _

/-- Concrete evaluation at `n = 1`: `E(1) = exp 1`. -/
theorem eHarmonic_one : eHarmonic 1 = Real.exp 1 := by
  simp [eHarmonic_def]

/-- Concrete evaluation at `n = 2`: `E(2) = exp (3 / 2)`. -/
theorem eHarmonic_two : eHarmonic 2 = Real.exp (3 / 2) := by
  rw [eHarmonic_def, harmonic_succ, harmonic_succ, harmonic_zero]
  norm_num

/-- Recurrence `E(n + 1) = E(n) * exp (1 / (n + 1))`. -/
theorem eHarmonic_succ (n : ℕ) :
    eHarmonic (n + 1) = eHarmonic n * Real.exp (1 / ((n : ℝ) + 1)) := by
  rw [eHarmonic_def, eHarmonic_def, harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast,
    Nat.cast_add, Nat.cast_one, Real.exp_add, one_div]

/-- Tail decomposition `H_{n + k} = H_n + ∑_{i=1}^k 1 / (n + i)` in `ℝ`. -/
theorem harmonic_add_eq (n k : ℕ) :
    (harmonic (n + k) : ℝ) = (harmonic n : ℝ) + ∑ i ∈ Finset.Icc 1 k, ((n + i : ℝ))⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by
      simp
    rw [← Nat.add_assoc, harmonic_succ, Rat.cast_add, ih, hIcc, Finset.sum_insert hnot]
    push_cast
    ring

/-- Multiplicative shift `E(n + k) = E(n) * exp (∑_{i=1}^k 1 / (n + i))`. -/
theorem eHarmonic_add (n k : ℕ) :
    eHarmonic (n + k) = eHarmonic n * Real.exp (∑ i ∈ Finset.Icc 1 k, ((n + i : ℝ))⁻¹) := by
  rw [eHarmonic_def, eHarmonic_def, harmonic_add_eq, Real.exp_add]

/-- The two-parameter difference formula family
`L(n, k) = H_n + log (exp (∑_{i=1}^k 1 / (n + i)) - 1) - log k`. -/
noncomputable def diffFormula (n k : ℕ) : ℝ :=
  (harmonic n : ℝ) +
    Real.log (Real.exp (∑ i ∈ Finset.Icc 1 k, ((n + i : ℝ))⁻¹) - 1) - Real.log k

/-- Definitional unfolding of `diffFormula`. -/
theorem diffFormula_def (n k : ℕ) :
    diffFormula n k =
      (harmonic n : ℝ) +
        Real.log (Real.exp (∑ i ∈ Finset.Icc 1 k, ((n + i : ℝ))⁻¹) - 1) - Real.log k :=
  rfl

/-- For `1 ≤ k`, `L(n, k) = log ((E(n + k) - E(n)) / k)`. -/
theorem diffFormula_eq_log_div {n k : ℕ} (hk : 1 ≤ k) :
    diffFormula n k = Real.log ((eHarmonic (n + k) - eHarmonic n) / k) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hsum_pos : 0 < ∑ i ∈ Finset.Icc 1 k, ((n + i : ℝ))⁻¹ := by
    refine Finset.sum_pos (fun i hi ↦ ?_) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk⟩⟩
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    positivity
  have hexp_sub_pos : 0 < Real.exp (∑ i ∈ Finset.Icc 1 k, ((n + i : ℝ))⁻¹) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr hsum_pos)
  have hE_pos : 0 < eHarmonic n := eHarmonic_pos n
  have hdiff_eq :
      eHarmonic (n + k) - eHarmonic n =
        eHarmonic n * (Real.exp (∑ i ∈ Finset.Icc 1 k, ((n + i : ℝ))⁻¹) - 1) := by
    rw [eHarmonic_add]
    ring
  rw [diffFormula_def, hdiff_eq, Real.log_div (mul_ne_zero hE_pos.ne' hexp_sub_pos.ne') hk_pos.ne',
    Real.log_mul hE_pos.ne' hexp_sub_pos.ne', log_eHarmonic]

/-- At `n = 0` and `1 ≤ k`, `L(0, k) = log (E(k) - 1) - log k`. -/
theorem diffFormula_zero_left {k : ℕ} (hk : 1 ≤ k) :
    diffFormula 0 k = Real.log (eHarmonic k - 1) - Real.log k := by
  have h1 : (1 : ℝ) < eHarmonic k := by
    have h0 : (harmonic k : ℝ) = (harmonic (0 + k) : ℝ) := by rw [zero_add]
    rw [eHarmonic_def, Real.one_lt_exp_iff, h0, harmonic_add_eq 0 k]
    simp only [harmonic_zero, Rat.cast_zero, zero_add, CharP.cast_eq_zero]
    refine Finset.sum_pos (fun i hi ↦ ?_) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk⟩⟩
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    positivity
  rw [diffFormula_eq_log_div hk, zero_add, eHarmonic_zero,
    Real.log_div (by linarith) (Nat.cast_ne_zero.mpr (by omega))]

/-- The two-parameter product formula family
`P(n, k) = H_{n+k} - (1 / (k + 1)) ∑_{i=1}^k i / (n + i) - (1 / (k + 1)) log ((n + k)! / (n - 1)!)`.
-/
noncomputable def prodFormula (n k : ℕ) : ℝ :=
  (harmonic (n + k) : ℝ) -
    (1 / ((k : ℝ) + 1)) * ∑ i ∈ Finset.Icc 1 k, (i : ℝ) / (n + i) -
    (1 / ((k : ℝ) + 1)) * Real.log (((n + k).factorial : ℝ) / ((n - 1).factorial : ℝ))

/-- Definitional unfolding of `prodFormula`. -/
theorem prodFormula_def (n k : ℕ) :
    prodFormula n k =
      (harmonic (n + k) : ℝ) -
        (1 / ((k : ℝ) + 1)) * ∑ i ∈ Finset.Icc 1 k, (i : ℝ) / (n + i) -
        (1 / ((k : ℝ) + 1)) * Real.log (((n + k).factorial : ℝ) / ((n - 1).factorial : ℝ)) :=
  rfl

private lemma sum_harmonic_add_eq (n k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), (harmonic (n + j) : ℝ) =
      ((k : ℝ) + 1) * (harmonic (n + k) : ℝ) - ∑ i ∈ Finset.Icc 1 k, (i : ℝ) / (n + i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [Finset.sum_range_succ, ih, hIcc, Finset.sum_insert hnot, ← Nat.add_assoc, harmonic_succ,
      Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
    push_cast
    have hne : (n : ℝ) + (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hne]
    ring

private lemma factorial_div_factorial_eq_prod {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (((n + k).factorial : ℝ) / ((n - 1).factorial : ℝ)) =
      ∏ j ∈ Finset.range (k + 1), ((n + j : ℝ)) := by
  induction k with
  | zero =>
    rw [add_zero, Finset.range_one, Finset.prod_singleton]
    simp only [Nat.cast_zero, add_zero]
    have hsub : n = (n - 1) + 1 := by omega
    conv_lhs => rw [hsub, Nat.factorial_succ]
    push_cast
    have hne : ((n - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hne]
    exact_mod_cast (by omega : (n - 1) + 1 = n)
  | succ k ih =>
    rw [Finset.prod_range_succ, ← ih, ← Nat.add_assoc, Nat.factorial_succ]
    push_cast
    have hne : ((n - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hne]
    ring

/-- Average representation for `1 ≤ n`:
`P(n, k) = (1 / (k + 1)) ∑_{j=0}^k (H_{n+j} - log (n + j))`. -/
theorem prodFormula_eq_avg_harmonic_sub_log {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    prodFormula n k =
      (1 / ((k : ℝ) + 1)) *
        ∑ j ∈ Finset.range (k + 1), ((harmonic (n + j) : ℝ) - Real.log (n + j)) := by
  have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
  have hprod_pos : ∀ j ∈ Finset.range (k + 1), ((n + j : ℝ)) ≠ 0 := by
    intro j _
    positivity
  have hlog_prod :
      Real.log (((n + k).factorial : ℝ) / ((n - 1).factorial : ℝ)) =
        ∑ j ∈ Finset.range (k + 1), Real.log (n + j) := by
    rw [factorial_div_factorial_eq_prod hn k, Real.log_prod hprod_pos]
  rw [prodFormula_def, hlog_prod, Finset.sum_sub_distrib, sum_harmonic_add_eq]
  field_simp [hk1_ne]

private lemma sum_Icc_div_one_add (k : ℕ) :
    ∑ i ∈ Finset.Icc 1 k, (i : ℝ) / (1 + i) = ((k : ℝ) + 1) - (harmonic (k + 1) : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    have hh :
        (harmonic (k + 1 + 1) : ℝ) =
          (harmonic (k + 1) : ℝ) + (((k + 1 : ℕ) + 1 : ℝ))⁻¹ := by
      rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
      push_cast
      rfl
    rw [hIcc, Finset.sum_insert hnot, ih, hh]
    push_cast
    have hne : (k : ℝ) + 2 ≠ 0 := by positivity
    field_simp [hne]
    ring

/-- Specialization of `P(n, k)` at `n = 1`:
`P(1, k) = H_{k+1} + H_{k+1} / (k + 1) - 1 - (1 / (k + 1)) log ((k + 1)!)`. -/
theorem prodFormula_one_eq (k : ℕ) :
    prodFormula 1 k =
      (harmonic (k + 1) : ℝ) + (harmonic (k + 1) : ℝ) / ((k : ℝ) + 1) - 1 -
        (1 / ((k : ℝ) + 1)) * Real.log ((k + 1).factorial : ℝ) := by
  have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
  rw [prodFormula_def, add_comm 1 k]
  simp only [Nat.cast_one, Nat.sub_self, Nat.factorial_zero, div_one]
  rw [sum_Icc_div_one_add]
  field_simp [hk1_ne]
  ring

/-! ### E-Harmonic Linearization Theorem and Corollaries -/

/-- **E-Harmonic Linearization Theorem**: `lim_{n → ∞} E(n) / n = exp γ`. -/
theorem tendsto_eHarmonic_div_nat :
    Tendsto (fun n : ℕ ↦ eHarmonic n / (n : ℝ)) atTop
      (𝓝 (Real.exp Real.eulerMascheroniConstant)) := by
  have hexp :
      Tendsto (fun n : ℕ ↦ Real.exp ((harmonic n : ℝ) - Real.log n)) atTop
        (𝓝 (Real.exp Real.eulerMascheroniConstant)) :=
    (Real.continuous_exp.tendsto _).comp Real.tendsto_harmonic_sub_log
  refine hexp.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [eHarmonic_def, Real.exp_sub, Real.exp_log hn_pos]

private lemma tendsto_exp_sub_one_div_self :
    Tendsto (fun x : ℝ ↦ (Real.exp x - 1) / x) (𝓝[≠] 0) (𝓝 1) := by
  have hderiv : HasDerivAt Real.exp 1 0 := by
    simpa using Real.hasDerivAt_exp 0
  rw [hasDerivAt_iff_tendsto_slope] at hderiv
  refine hderiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x _
  simp [slope_def_field]

/-- Successive difference limit: `lim_{n → ∞} (E(n + 1) - E(n)) = exp γ`. -/
theorem tendsto_eHarmonic_succ_sub :
    Tendsto (fun n : ℕ ↦ eHarmonic (n + 1) - eHarmonic n) atTop
      (𝓝 (Real.exp Real.eulerMascheroniConstant)) := by
  have hratio : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    have hne : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hne]
    ring
  have hinv_tendsto : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n _
    exact one_div_ne_zero (by positivity)
  have hslope :
      Tendsto (fun n : ℕ ↦ (Real.exp (1 / ((n : ℝ) + 1)) - 1) / (1 / ((n : ℝ) + 1)))
        atTop (𝓝 1) :=
    tendsto_exp_sub_one_div_self.comp hinv_tendsto
  have hprod :
      Tendsto
        (fun n : ℕ ↦
          (eHarmonic n / (n : ℝ)) * ((n : ℝ) / ((n : ℝ) + 1)) *
            ((Real.exp (1 / ((n : ℝ) + 1)) - 1) / (1 / ((n : ℝ) + 1))))
        atTop (𝓝 (Real.exp Real.eulerMascheroniConstant * 1 * 1)) :=
    (tendsto_eHarmonic_div_nat.mul hratio).mul hslope
  rw [mul_one, mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [eHarmonic_succ]
  field_simp [hn_ne, hn1_ne]

/-- `k`-step difference limit for fixed `k : ℕ`: `lim_{n → ∞} (E(n + k) - E(n)) = k * exp γ`. -/
theorem tendsto_eHarmonic_add_sub (k : ℕ) :
    Tendsto (fun n : ℕ ↦ eHarmonic (n + k) - eHarmonic n) atTop
      (𝓝 ((k : ℝ) * Real.exp Real.eulerMascheroniConstant)) := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have hshift :
        Tendsto (fun n : ℕ ↦ eHarmonic (n + k + 1) - eHarmonic (n + k)) atTop
          (𝓝 (Real.exp Real.eulerMascheroniConstant)) :=
      tendsto_eHarmonic_succ_sub.comp (tendsto_add_atTop_nat k)
    have hsum := hshift.add ih
    have hlim :
        Real.exp Real.eulerMascheroniConstant + (k : ℝ) * Real.exp Real.eulerMascheroniConstant =
          ((k + 1 : ℕ) : ℝ) * Real.exp Real.eulerMascheroniConstant := by
      push_cast
      ring
    rw [hlim] at hsum
    refine hsum.congr' ?_
    filter_upwards with n
    rw [← Nat.add_assoc]
    ring

/-- Consecutive product limit: `lim_{n → ∞} E(n + 1) * E(n) / (n^2 + n) = exp (2 * γ)`. -/
theorem tendsto_eHarmonic_mul_succ_div :
    Tendsto (fun n : ℕ ↦ eHarmonic (n + 1) * eHarmonic n / ((n : ℝ) ^ 2 + n)) atTop
      (𝓝 (Real.exp (2 * Real.eulerMascheroniConstant))) := by
  have hshift :
      Tendsto (fun n : ℕ ↦ eHarmonic (n + 1) / ((n + 1 : ℕ) : ℝ)) atTop
        (𝓝 (Real.exp Real.eulerMascheroniConstant)) :=
    tendsto_eHarmonic_div_nat.comp (tendsto_add_atTop_nat 1)
  have hprod := hshift.mul tendsto_eHarmonic_div_nat
  have hlim :
      Real.exp Real.eulerMascheroniConstant * Real.exp Real.eulerMascheroniConstant =
        Real.exp (2 * Real.eulerMascheroniConstant) := by
    rw [← Real.exp_add, two_mul]
  rw [hlim] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp [hn_ne, hn1_ne]

end Papers.arxiv_2405_12246
