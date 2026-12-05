module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Denis Sidorov, "A note on spectral theory of integral-functional Volterra operators",
arXiv:2404.07041, https://arxiv.org/abs/2404.07041. Original paper copyright (c) 2024
Denis Sidorov, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2404_07041.Defs

import PaperLib.Analysis.IntegralEquation.Volterra.Resolvent
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Homogeneous Example: Power-Series Eigenfunction, Erratum Witness, and Uniqueness

This module constructs and analyzes the explicit entire analytic eigenfunction
`Papers.arxiv_2404_07041.homEigenfn` for the homogeneous integral-functional equation
$\varphi(t) = \int_0^t \varphi(s)\,ds + \varphi(t/2)$, bridges it to
`Papers.arxiv_2404_07041.volterraFunctionalCLM` as a $\lambda = 1$ eigenvector on
$C([-T, T], \mathbb{R})$, proves uniqueness up to scalar multiples on $[-T, T]$, and provides a
counterexample showing that the literal series in eq. (9) fails to solve the homogeneous equation.

## Main declarations

* `Papers.arxiv_2404_07041.homCoeff`, `Papers.arxiv_2404_07041.homCoeff_zero`,
  `Papers.arxiv_2404_07041.homCoeff_succ`, `Papers.arxiv_2404_07041.homCoeff_pos`,
  `Papers.arxiv_2404_07041.homCoeff_eq`,
  `Papers.arxiv_2404_07041.one_sub_half_pow_mul_homCoeff`,
  `Papers.arxiv_2404_07041.tendsto_homCoeff_ratio`,
  `Papers.arxiv_2404_07041.homCoeff_le_two_pow_div_factorial`,
  `Papers.arxiv_2404_07041.summable_homCoeff_mul_pow`.
* `Papers.arxiv_2404_07041.homEigenfn`, `Papers.arxiv_2404_07041.homEigenfn_def`,
  `Papers.arxiv_2404_07041.homEigenfn_apply`, `Papers.arxiv_2404_07041.homEigenfn_zero`,
  `Papers.arxiv_2404_07041.continuous_homEigenfn`,
  `Papers.arxiv_2404_07041.tendsto_homEigenfn_zero`,
  `Papers.arxiv_2404_07041.integral_homEigenfn`,
  `Papers.arxiv_2404_07041.homEigenfn_solves_eq7`.
* `Papers.arxiv_2404_07041.paperEq9Coeff`, `Papers.arxiv_2404_07041.paperEq9Coeff_zero`,
  `Papers.arxiv_2404_07041.paperEq9Coeff_one`, `Papers.arxiv_2404_07041.paperEq9Coeff_add_two`,
  `Papers.arxiv_2404_07041.paperEq9Coeff_of_two_le`,
  `Papers.arxiv_2404_07041.summable_paperEq9Coeff_mul_pow`,
  `Papers.arxiv_2404_07041.paperEq9Series`, `Papers.arxiv_2404_07041.paperEq9Series_def`,
  `Papers.arxiv_2404_07041.paperEq9Series_apply`,
  `Papers.arxiv_2404_07041.paperEq9Series_eq_add_tsum`,
  `Papers.arxiv_2404_07041.continuous_paperEq9Series`,
  `Papers.arxiv_2404_07041.not_isSol_paperEq9Series`.
* `Papers.arxiv_2404_07041.homEigenfnCMap`, `Papers.arxiv_2404_07041.homEigenfnCMap_def`,
  `Papers.arxiv_2404_07041.homEigenfnCMap_apply`,
  `Papers.arxiv_2404_07041.homEigenfnCMap_ne_zero`,
  `Papers.arxiv_2404_07041.volterraFunctionalCLM_homEigenfnCMap`,
  `Papers.arxiv_2404_07041.hasEigenvalue_one_example_CLM`.
* `Papers.arxiv_2404_07041.eqOn_smul_homEigenfn_of_continuousOn`,
  `Papers.arxiv_2404_07041.eq_smul_homEigenfnCMap_of_volterraFunctionalCLM_eq`.

## Source correspondence

* `templateArxiv.tex`, lines 178–204 (eq. (7)–(9)):
  `Papers.arxiv_2404_07041.homCoeff`, `Papers.arxiv_2404_07041.tendsto_homCoeff_ratio`,
  `Papers.arxiv_2404_07041.homEigenfn`, `Papers.arxiv_2404_07041.continuous_homEigenfn`,
  `Papers.arxiv_2404_07041.tendsto_homEigenfn_zero`,
  `Papers.arxiv_2404_07041.homEigenfn_solves_eq7`, `Papers.arxiv_2404_07041.homEigenfnCMap`,
  `Papers.arxiv_2404_07041.volterraFunctionalCLM_homEigenfnCMap`,
  `Papers.arxiv_2404_07041.hasEigenvalue_one_example_CLM`.
* `templateArxiv.tex`, line 244 (general homogeneous part):
  `Papers.arxiv_2404_07041.eqOn_smul_homEigenfn_of_continuousOn`,
  `Papers.arxiv_2404_07041.eq_smul_homEigenfnCMap_of_volterraFunctionalCLM_eq`.
-/

@[expose] public section

open Set Filter intervalIntegral MeasureTheory
open scoped Asymptotics Nat Topology

namespace Papers.arxiv_2404_07041

/-! ### 1. Repaired Homogeneous Series -/

section HomogeneousSeries

/-- Taylor coefficients of the entire homogeneous eigenfunction solving
`φ t = ∫ s in 0..t, φ s + φ (t / 2)` normalized by `homCoeff 0 = 1`. -/
noncomputable def homCoeff : ℕ → ℝ
  | 0 => 1
  | n + 1 => (2 ^ (n + 1) / ((2 ^ (n + 1) - 1) * ((n + 1 : ℕ) : ℝ))) * homCoeff n

/-- Definitional equation for `MeasureTheory.homCoeff` at `0`. -/
@[simp, grind =]
theorem homCoeff_zero : homCoeff 0 = 1 := rfl

/-- Step recurrence for `MeasureTheory.homCoeff`. -/
@[grind =]
theorem homCoeff_succ (n : ℕ) :
    homCoeff (n + 1) = (2 ^ (n + 1) / ((2 ^ (n + 1) - 1) * ((n + 1 : ℕ) : ℝ))) * homCoeff n :=
  rfl

private lemma one_lt_two_pow_succ (n : ℕ) : (1 : ℝ) < (2 : ℝ) ^ (n + 1) :=
  one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero n)

private lemma two_le_two_pow_succ (n : ℕ) : (2 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
  simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.succ_pos n))

/-- Every coefficient `homCoeff n` is strictly positive. -/
theorem homCoeff_pos (n : ℕ) : 0 < homCoeff n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [homCoeff_succ]
    have hsub : 0 < (2 : ℝ) ^ (n + 1) - 1 := sub_pos.mpr (one_lt_two_pow_succ n)
    positivity

private lemma one_sub_half_pow_eq (k : ℕ) :
    1 - (1 / 2 : ℝ) ^ k = ((2 : ℝ) ^ k - 1) / (2 : ℝ) ^ k := by
  have h2 : (2 : ℝ) ^ k ≠ 0 := by positivity
  rw [one_div, inv_pow]
  field_simp

/-- Closed-form product expression for `MeasureTheory.homCoeff`:
`homCoeff n = 1 / (n! * ∏ k ∈ Finset.Icc 1 n, (1 - (1 / 2) ^ k))`. -/
theorem homCoeff_eq (n : ℕ) :
    homCoeff n = 1 / ((n ! : ℝ) * ∏ k ∈ Finset.Icc 1 n, (1 - (1 / 2 : ℝ) ^ k)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [homCoeff_succ, ih, Nat.factorial_succ, Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1)]
    push_cast
    have h2 : (2 : ℝ) ^ (n + 1) ≠ 0 := by positivity
    have hden1 : (2 : ℝ) ^ (n + 1) - 1 ≠ 0 := (sub_pos.mpr (one_lt_two_pow_succ n)).ne'
    have hden2 : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hfac : (n ! : ℝ) ≠ 0 := by positivity
    have hprod : (∏ k ∈ Finset.Icc 1 n, (1 - (1 / 2 : ℝ) ^ k)) ≠ 0 := by
      refine (Finset.prod_pos fun k hk ↦ ?_).ne'
      rw [Finset.mem_Icc] at hk
      exact sub_pos.mpr (pow_lt_one₀ (by norm_num) (by norm_num) (by omega))
    rw [one_sub_half_pow_eq]
    field_simp

/-- Coefficient recurrence `(1 - (1 / 2) ^ (n + 1)) * homCoeff (n + 1) = homCoeff n / (n + 1)`
matching the homogeneous integral-functional equation. -/
theorem one_sub_half_pow_mul_homCoeff (n : ℕ) :
    (1 - (1 / 2 : ℝ) ^ (n + 1)) * homCoeff (n + 1) = homCoeff n / ((n + 1 : ℕ) : ℝ) := by
  rw [homCoeff_succ, one_sub_half_pow_eq]
  have h2 : (2 : ℝ) ^ (n + 1) ≠ 0 := by positivity
  have hden1 : (2 : ℝ) ^ (n + 1) - 1 ≠ 0 := (sub_pos.mpr (one_lt_two_pow_succ n)).ne'
  have hden2 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

/-- The ratio `homCoeff (n + 1) / homCoeff n` tends to `0` as `n → ∞`. -/
theorem tendsto_homCoeff_ratio :
    Tendsto (fun n : ℕ ↦ homCoeff (n + 1) / homCoeff n) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ ↦ (2 : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
  refine squeeze_zero (fun n ↦ div_nonneg (homCoeff_pos _).le (homCoeff_pos _).le) ?_ hlim
  intro n
  rw [homCoeff_succ, mul_div_cancel_right₀ _ (homCoeff_pos n).ne']
  have hden1 : 0 < (2 : ℝ) ^ (n + 1) - 1 := sub_pos.mpr (one_lt_two_pow_succ n)
  have hden2 : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
  rw [div_le_div_iff₀ (mul_pos hden1 hden2) hden2]
  have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := two_le_two_pow_succ n
  nlinarith

/-- Upper bound `homCoeff n ≤ 2 ^ n / n!` for every `n : ℕ`. -/
theorem homCoeff_le_two_pow_div_factorial (n : ℕ) : homCoeff n ≤ 2 ^ n / (n ! : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [homCoeff_succ, Nat.factorial_succ]
    have hden1 : 0 < (2 : ℝ) ^ (n + 1) - 1 := sub_pos.mpr (one_lt_two_pow_succ n)
    have hden2 : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
    have hfac : 0 < (n ! : ℝ) := by positivity
    have hratio : (2 : ℝ) ^ (n + 1) / ((2 ^ (n + 1) - 1) * ((n + 1 : ℕ) : ℝ)) ≤
        2 / ((n + 1 : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ (mul_pos hden1 hden2) hden2]
      have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := two_le_two_pow_succ n
      nlinarith
    calc (2 ^ (n + 1) / ((2 ^ (n + 1) - 1) * ((n + 1 : ℕ) : ℝ))) * homCoeff n
        ≤ (2 / ((n + 1 : ℕ) : ℝ)) * (2 ^ n / (n ! : ℝ)) :=
          mul_le_mul hratio ih (homCoeff_pos n).le (by positivity)
      _ = 2 ^ (n + 1) / (((n + 1) * n ! : ℕ) : ℝ) := by
          push_cast
          field_simp
          ring

/-- The power series `∑' n, homCoeff n * t ^ n` is summable for every `t : ℝ`. -/
theorem summable_homCoeff_mul_pow (t : ℝ) : Summable fun n : ℕ ↦ homCoeff n * t ^ n := by
  refine Summable.of_norm_bounded (Real.summable_pow_div_factorial (2 * |t|)) fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (homCoeff_pos n), abs_pow]
  calc homCoeff n * |t| ^ n
      ≤ (2 ^ n / (n ! : ℝ)) * |t| ^ n :=
        mul_le_mul_of_nonneg_right (homCoeff_le_two_pow_div_factorial n)
          (pow_nonneg (abs_nonneg t) n)
    _ = (2 * |t|) ^ n / (n ! : ℝ) := by rw [mul_pow]; ring

/-- The entire analytic homogeneous eigenfunction
`homEigenfn t = ∑' n, homCoeff n * t ^ n`. -/
noncomputable def homEigenfn (t : ℝ) : ℝ := ∑' n : ℕ, homCoeff n * t ^ n

/-- Function-level definitional equality for `MeasureTheory.homEigenfn`. -/
theorem homEigenfn_def : homEigenfn = fun t : ℝ ↦ ∑' n : ℕ, homCoeff n * t ^ n := rfl

/-- Pointwise series expansion of `MeasureTheory.homEigenfn`. -/
theorem homEigenfn_apply (t : ℝ) : homEigenfn t = ∑' n : ℕ, homCoeff n * t ^ n := rfl

/-- Normalization `homEigenfn 0 = 1`. -/
@[simp, grind =]
theorem homEigenfn_zero : homEigenfn 0 = 1 := by
  rw [homEigenfn_apply, tsum_eq_single 0]
  · simp
  · intro n hn
    simp [zero_pow hn]

private lemma tendstoUniformlyOn_homEigenfn (R : ℝ) :
    TendstoUniformlyOn (fun N t ↦ ∑ n ∈ Finset.range N, homCoeff n * t ^ n)
      homEigenfn atTop (Icc (-R) R) := by
  refine tendstoUniformlyOn_tsum_nat (Real.summable_pow_div_factorial (2 * |R|)) fun n t ht ↦ ?_
  have ht_abs : |t| ≤ |R| :=
    abs_le.mpr ⟨(neg_le_neg (le_abs_self R)).trans ht.1, ht.2.trans (le_abs_self R)⟩
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (homCoeff_pos n), abs_pow]
  calc homCoeff n * |t| ^ n
      ≤ (2 ^ n / (n ! : ℝ)) * |R| ^ n :=
        mul_le_mul (homCoeff_le_two_pow_div_factorial n) (pow_le_pow_left₀ (abs_nonneg t) ht_abs n)
          (pow_nonneg (abs_nonneg t) n) (by positivity)
    _ = (2 * |R|) ^ n / (n ! : ℝ) := by rw [mul_pow]; ring

/-- Continuity of `MeasureTheory.homEigenfn` on `ℝ`. -/
theorem continuous_homEigenfn : Continuous homEigenfn := by
  rw [continuous_iff_continuousAt]
  intro t
  set R : ℝ := |t| + 1
  have hcont_on : ContinuousOn homEigenfn (Icc (-R) R) :=
    (tendstoUniformlyOn_homEigenfn R).continuousOn
      (Frequently.of_forall fun _ ↦ continuousOn_finsetSum _ fun n _ ↦ by fun_prop)
  have hnhds : Icc (-R) R ∈ 𝓝 t := by
    refine mem_of_superset (Ioo_mem_nhds ?_ ?_) Ioo_subset_Icc_self
    · linarith [neg_abs_le t]
    · linarith [le_abs_self t]
  exact hcont_on.continuousAt hnhds

/-- Asymptotic behavior `homEigenfn ~[𝓝 0] (fun _ ↦ 1)` as `t → 0`. -/
theorem tendsto_homEigenfn_zero : homEigenfn ~[𝓝 0] (fun _ ↦ 1) := by
  change homEigenfn ~[𝓝 0] Function.const ℝ 1
  rw [Asymptotics.isEquivalent_const_iff_tendsto one_ne_zero, ← homEigenfn_zero]
  exact continuous_homEigenfn.continuousAt.tendsto

/-- Term-by-term integration of `MeasureTheory.homEigenfn` on `[0, t]`:
`∫ s in 0..t, homEigenfn s = ∑' n, (homCoeff n / (n + 1)) * t ^ (n + 1)`. -/
theorem integral_homEigenfn (t : ℝ) :
    ∫ s in (0 : ℝ)..t, homEigenfn s = ∑' n : ℕ, (homCoeff n / ((n + 1 : ℕ) : ℝ)) * t ^ (n + 1) := by
  have hhasSum : HasSum (fun n : ℕ ↦ ∫ s in (0 : ℝ)..t, homCoeff n * s ^ n)
      (∫ s in (0 : ℝ)..t, homEigenfn s) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n _ ↦ (2 * |t|) ^ n / (n ! : ℝ))
      (fun n ↦ (by fun_prop : Continuous fun s : ℝ ↦ homCoeff n * s ^ n).aestronglyMeasurable)
      (fun n ↦ ae_of_all _ fun s hs ↦ ?_)
      (ae_of_all _ fun _ _ ↦ Real.summable_pow_div_factorial (2 * |t|))
      intervalIntegrable_const
      (ae_of_all _ fun s _ ↦ (summable_homCoeff_mul_pow s).hasSum)
    have hs_uIcc : s ∈ uIcc 0 t := uIoc_subset_uIcc hs
    have hs_Icc : s ∈ Icc (-|t|) |t| :=
      uIcc_subset_Icc ⟨neg_nonpos.mpr (abs_nonneg t), abs_nonneg t⟩ (abs_le.mp le_rfl) hs_uIcc
    have hs_abs : |s| ≤ |t| := abs_le.mpr hs_Icc
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (homCoeff_pos n), abs_pow]
    calc homCoeff n * |s| ^ n
        ≤ (2 ^ n / (n ! : ℝ)) * |t| ^ n :=
          mul_le_mul (homCoeff_le_two_pow_div_factorial n)
            (pow_le_pow_left₀ (abs_nonneg s) hs_abs n) (pow_nonneg (abs_nonneg s) n) (by positivity)
      _ = (2 * |t|) ^ n / (n ! : ℝ) := by rw [mul_pow]; ring
  rw [← hhasSum.tsum_eq]
  refine tsum_congr fun n ↦ ?_
  rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero]
  push_cast
  ring

/-- `MeasureTheory.homEigenfn` solves the homogeneous integral-functional equation
`φ t = ∫ s in 0..t, φ s + φ (t / 2)` for every `t : ℝ`. -/
theorem homEigenfn_solves_eq7 (t : ℝ) :
    homEigenfn t = (∫ s in (0 : ℝ)..t, homEigenfn s) + homEigenfn (t / 2) := by
  have h1 : homEigenfn t = 1 + ∑' n : ℕ, homCoeff (n + 1) * t ^ (n + 1) := by
    rw [homEigenfn_apply, (summable_homCoeff_mul_pow t).tsum_eq_zero_add]
    simp
  have h2 : homEigenfn (t / 2) = 1 + ∑' n : ℕ, homCoeff (n + 1) * (t / 2) ^ (n + 1) := by
    rw [homEigenfn_apply, (summable_homCoeff_mul_pow (t / 2)).tsum_eq_zero_add]
    simp
  have hs2 : Summable fun n : ℕ ↦ homCoeff (n + 1) * (t / 2) ^ (n + 1) :=
    (summable_nat_add_iff 1).mpr (summable_homCoeff_mul_pow (t / 2))
  have hs1 : Summable fun n : ℕ ↦ (homCoeff n / ((n + 1 : ℕ) : ℝ)) * t ^ (n + 1) := by
    refine Summable.of_norm_bounded ((summable_nat_add_iff 1).mpr (summable_homCoeff_mul_pow |t|))
      fun n ↦ ?_
    have hle : homCoeff n / ((n + 1 : ℕ) : ℝ) ≤ homCoeff (n + 1) := by
      rw [← one_sub_half_pow_mul_homCoeff n]
      have hle1 : 1 - (1 / 2 : ℝ) ^ (n + 1) ≤ 1 := by
        linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (n + 1)]
      simpa using mul_le_mul_of_nonneg_right hle1 (homCoeff_pos (n + 1)).le
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg (homCoeff_pos n).le (by positivity)),
      abs_pow]
    exact mul_le_mul_of_nonneg_right hle (pow_nonneg (abs_nonneg t) (n + 1))
  rw [h1, integral_homEigenfn, h2, ← add_assoc, add_comm (∑' n : ℕ, _), add_assoc]
  congr 1
  rw [← hs1.tsum_add hs2]
  refine tsum_congr fun n ↦ ?_
  have hrec := one_sub_half_pow_mul_homCoeff n
  have hpow : (t / 2) ^ (n + 1) = (1 / 2 : ℝ) ^ (n + 1) * t ^ (n + 1) := by
    rw [div_eq_mul_inv, mul_comm t, mul_pow, one_div]
  rw [hpow]
  linarith [congrArg (· * t ^ (n + 1)) hrec]

end HomogeneousSeries

/-! ### 2. Erratum Counterexample for `\label{eq9}` -/

section Eq9Counterexample

/-- Series coefficients `0` at `0`, `1` at `1`, and
`1 / (n! * ∏ k ∈ Finset.Icc 2 n, (1 - (1 / 2) ^ k))` for `n ≥ 2` (omitting the constant term `1`
and the `k = 1` factor `(1 - 1 / 2)` from `MeasureTheory.homCoeff`). -/
noncomputable def paperEq9Coeff : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | n + 2 => 1 / (((n + 2)! : ℝ) * ∏ k ∈ Finset.Icc 2 (n + 2), (1 - (1 / 2 : ℝ) ^ k))

/-- Value of `MeasureTheory.paperEq9Coeff` at `0`. -/
@[simp, grind =]
theorem paperEq9Coeff_zero : paperEq9Coeff 0 = 0 := rfl

/-- Value of `MeasureTheory.paperEq9Coeff` at `1`. -/
@[simp, grind =]
theorem paperEq9Coeff_one : paperEq9Coeff 1 = 1 := rfl

/-- Formula for `MeasureTheory.paperEq9Coeff (n + 2)`. -/
theorem paperEq9Coeff_add_two (n : ℕ) :
    paperEq9Coeff (n + 2) =
      1 / (((n + 2)! : ℝ) * ∏ k ∈ Finset.Icc 2 (n + 2), (1 - (1 / 2 : ℝ) ^ k)) := rfl

/-- Formula for `MeasureTheory.paperEq9Coeff n` when `2 ≤ n`. -/
theorem paperEq9Coeff_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    paperEq9Coeff n = 1 / ((n ! : ℝ) * ∏ k ∈ Finset.Icc 2 n, (1 - (1 / 2 : ℝ) ^ k)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rfl

private lemma paperEq9Coeff_succ_eq_half_homCoeff (n : ℕ) :
    paperEq9Coeff (n + 1) = (1 / 2 : ℝ) * homCoeff (n + 1) := by
  cases n with
  | zero =>
    rw [paperEq9Coeff_one, homCoeff_succ, homCoeff_zero]
    norm_num
  | succ m =>
    rw [paperEq9Coeff_add_two, homCoeff_eq (m + 2)]
    have hIcc : Finset.Icc 1 (m + 2) = insert 1 (Finset.Icc 2 (m + 2)) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : (1 : ℕ) ∉ Finset.Icc 2 (m + 2) := by simp
    have hhalf : (1 - (1 / 2 : ℝ) ^ 1) = 1 / 2 := by norm_num
    have hfac : (((m + 2)! : ℕ) : ℝ) ≠ 0 := by positivity
    have hprod : (∏ k ∈ Finset.Icc 2 (m + 2), (1 - (1 / 2 : ℝ) ^ k)) ≠ 0 := by
      refine (Finset.prod_pos fun k hk ↦ ?_).ne'
      rw [Finset.mem_Icc] at hk
      exact sub_pos.mpr (pow_lt_one₀ (by norm_num) (by norm_num) (by omega))
    rw [hIcc, Finset.prod_insert hnot, hhalf]
    field_simp

/-- The power series `∑' n, paperEq9Coeff n * t ^ n` converges for every `t : ℝ`. -/
theorem summable_paperEq9Coeff_mul_pow (t : ℝ) :
    Summable fun n : ℕ ↦ paperEq9Coeff n * t ^ n := by
  rw [← summable_nat_add_iff 1]
  have heq : (fun n : ℕ ↦ paperEq9Coeff (n + 1) * t ^ (n + 1)) =
      fun n : ℕ ↦ (1 / 2 : ℝ) * (homCoeff (n + 1) * t ^ (n + 1)) := by
    ext n
    rw [paperEq9Coeff_succ_eq_half_homCoeff, mul_assoc]
  rw [heq]
  exact ((summable_nat_add_iff 1).mpr (summable_homCoeff_mul_pow t)).mul_left (1 / 2 : ℝ)

/-- Power series `paperEq9Series t = ∑' n, paperEq9Coeff n * t ^ n` (whose terms omit the
constant term `1` and the `k = 1` factor `(1 - 1 / 2)` from `MeasureTheory.homEigenfn`). -/
noncomputable def paperEq9Series (t : ℝ) : ℝ := ∑' n : ℕ, paperEq9Coeff n * t ^ n

/-- Function-level definitional equality for `MeasureTheory.paperEq9Series`. -/
theorem paperEq9Series_def : paperEq9Series = fun t : ℝ ↦ ∑' n : ℕ, paperEq9Coeff n * t ^ n := rfl

/-- Pointwise series expansion of `MeasureTheory.paperEq9Series`. -/
theorem paperEq9Series_apply (t : ℝ) :
    paperEq9Series t = ∑' n : ℕ, paperEq9Coeff n * t ^ n := rfl

/-- Decomposition `paperEq9Series t = t + ∑' n, paperEq9Coeff (n + 2) * t ^ (n + 2)`. -/
theorem paperEq9Series_eq_add_tsum (t : ℝ) :
    paperEq9Series t = t + ∑' n : ℕ, paperEq9Coeff (n + 2) * t ^ (n + 2) := by
  have hs0 := summable_paperEq9Coeff_mul_pow t
  have hs1 := (summable_nat_add_iff 1).mpr hs0
  rw [paperEq9Series_apply, hs0.tsum_eq_zero_add, hs1.tsum_eq_zero_add]
  simp

private lemma paperEq9Series_eq (t : ℝ) : paperEq9Series t = (homEigenfn t - 1) / 2 := by
  have hs0 := summable_paperEq9Coeff_mul_pow t
  rw [paperEq9Series_apply, hs0.tsum_eq_zero_add]
  simp only [paperEq9Coeff_zero, zero_mul, zero_add]
  have heq : (fun n : ℕ ↦ paperEq9Coeff (n + 1) * t ^ (n + 1)) =
      fun n : ℕ ↦ (1 / 2 : ℝ) * (homCoeff (n + 1) * t ^ (n + 1)) := by
    ext n
    rw [paperEq9Coeff_succ_eq_half_homCoeff, mul_assoc]
  rw [heq, tsum_mul_left]
  have hhom : homEigenfn t = 1 + ∑' n : ℕ, homCoeff (n + 1) * t ^ (n + 1) := by
    rw [homEigenfn_apply, (summable_homCoeff_mul_pow t).tsum_eq_zero_add]
    simp
  linarith

/-- Continuity of `MeasureTheory.paperEq9Series` on `ℝ`. -/
theorem continuous_paperEq9Series : Continuous paperEq9Series := by
  have heq : paperEq9Series = fun t : ℝ ↦ (homEigenfn t - 1) / 2 := funext paperEq9Series_eq
  rw [heq]
  exact (continuous_homEigenfn.sub continuous_const).div_const 2

/-- `MeasureTheory.paperEq9Series` fails to satisfy the homogeneous integral-functional equation
`φ t = ∫ s in 0..t, φ s + φ (t / 2)` on `ℝ`. -/
theorem not_isSol_paperEq9Series :
    ¬ ∀ t : ℝ,
      paperEq9Series t = (∫ s in (0 : ℝ)..t, paperEq9Series s) + paperEq9Series (t / 2) := by
  intro h
  have h2 := h 2
  have hint : (∫ s in (0 : ℝ)..2, paperEq9Series s) =
      ((∫ s in (0 : ℝ)..2, homEigenfn s) - 2) / 2 := by
    have hcongr : (∫ s in (0 : ℝ)..2, paperEq9Series s) =
        ∫ s in (0 : ℝ)..2, ((1 / 2 : ℝ) * homEigenfn s - 1 / 2) := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [paperEq9Series_eq]
      ring
    rw [hcongr, intervalIntegral.integral_sub
        (continuous_homEigenfn.continuousOn.intervalIntegrable.const_mul _)
        intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
    norm_num
    ring
  rw [hint, paperEq9Series_eq 2, paperEq9Series_eq (2 / 2)] at h2
  linarith [homEigenfn_solves_eq7 2]

end Eq9Counterexample

/-! ### 3. Bridge to `volterraFunctionalCLM` -/

section OperatorBridge

/-- Restriction of `MeasureTheory.homEigenfn` to `C(Icc (-T) T, ℝ)`. -/
noncomputable def homEigenfnCMap (T : ℝ) : C(Icc (-T) T, ℝ) :=
  ⟨(Icc (-T) T).domRestrict homEigenfn, continuous_homEigenfn.continuousOn.domRestrict⟩

/-- Definitional equality for `MeasureTheory.homEigenfnCMap`. -/
theorem homEigenfnCMap_def (T : ℝ) :
    homEigenfnCMap T =
      ⟨(Icc (-T) T).domRestrict homEigenfn, continuous_homEigenfn.continuousOn.domRestrict⟩ :=
  rfl

/-- Pointwise evaluation of `MeasureTheory.homEigenfnCMap`. -/
@[simp, grind =]
theorem homEigenfnCMap_apply (T : ℝ) (t : Icc (-T) T) : homEigenfnCMap T t = homEigenfn t := rfl

/-- For `0 ≤ T`, `homEigenfnCMap T` is a nonzero element of `C(Icc (-T) T, ℝ)`. -/
theorem homEigenfnCMap_ne_zero {T : ℝ} (hT : 0 ≤ T) : homEigenfnCMap T ≠ 0 := by
  intro h0
  have h0mem : (0 : ℝ) ∈ Icc (-T) T := ⟨neg_nonpos.mpr hT, hT⟩
  have hval := congrArg (fun f : C(Icc (-T) T, ℝ) ↦ f ⟨0, h0mem⟩) h0
  simp only [homEigenfnCMap_apply, homEigenfn_zero, ContinuousMap.zero_apply] at hval
  exact one_ne_zero hval

/-- `homEigenfnCMap T` is fixed by the example integral-functional operator
`A x t = ∫ s in 0..t, x s + x (t / 2)` on `C(Icc (-T) T, ℝ)`. -/
theorem volterraFunctionalCLM_homEigenfnCMap {T : ℝ} (hT : 0 ≤ T) :
    volterraFunctionalCLM (fun _ _ : ℝ ↦ (1 : ℝ)) (fun _ : ℝ ↦ (1 : ℝ))
        (1 / 2 : ℝ) T hT (half_pos zero_lt_one).le (half_le_self zero_le_one)
        continuousOn_const continuousOn_const (homEigenfnCMap T) =
      homEigenfnCMap T := by
  ext t
  have hmatch := volterraFunctionalCLM_apply_of_continuousOn
    (fun _ _ : ℝ ↦ (1 : ℝ)) (fun _ : ℝ ↦ (1 : ℝ)) (1 / 2 : ℝ) T hT
    (half_pos zero_lt_one).le (half_le_self zero_le_one)
    continuousOn_const continuousOn_const continuous_homEigenfn.continuousOn t
  change volterraFunctionalCLM (fun _ _ : ℝ ↦ (1 : ℝ)) (fun _ : ℝ ↦ (1 : ℝ))
      (1 / 2 : ℝ) T hT (half_pos zero_lt_one).le (half_le_self zero_le_one)
      continuousOn_const continuousOn_const (homEigenfnCMap T) t = homEigenfnCMap T t
  rw [homEigenfnCMap_def, hmatch, volterraFunctionalApply_apply]
  simp only [one_mul, one_div, inv_mul_eq_div]
  exact (homEigenfn_solves_eq7 t).symm

/-- `1` is an eigenvalue of the example integral-functional Volterra operator
`A x t = ∫ s in 0..t, x s + x (t / 2)` on `C(Icc (-T) T, ℝ)` for `0 ≤ T`. -/
theorem hasEigenvalue_one_example_CLM {T : ℝ} (hT : 0 ≤ T) :
    Module.End.HasEigenvalue
      (volterraFunctionalCLM (fun _ _ : ℝ ↦ (1 : ℝ)) (fun _ : ℝ ↦ (1 : ℝ))
        (1 / 2 : ℝ) T hT (half_pos zero_lt_one).le (half_le_self zero_le_one)
        continuousOn_const continuousOn_const).toLinearMap 1 :=
  (volterraFunctionalCLM_hasEigenvalue_iff _ _ _ _ hT _ _ _ _ 1).mpr
    ⟨homEigenfnCMap T, homEigenfnCMap_ne_zero hT, fun t ↦ by
      rw [one_mul, volterraFunctionalCLM_homEigenfnCMap hT]⟩

end OperatorBridge

/-! ### 4. Uniqueness of Continuous Homogeneous Solutions on `[-T, T]` -/

section Uniqueness

private lemma geom_sum_half_le (N : ℕ) : ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k ≤ 2 := by
  have heq : ∀ n : ℕ, ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k = 2 - 2 * (1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  rw [heq]
  linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) N]

private lemma eq_zero_on_small_of_homEq {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 4)
    {d : ℝ → ℝ} (hd_cont : ContinuousOn d (Icc (-r) r)) (hd0 : d 0 = 0)
    (hd_eq : ∀ t ∈ Icc (-r) r, d t = (∫ s in (0 : ℝ)..t, d s) + d (t / 2)) :
    EqOn d 0 (Icc (-r) r) := by
  have hne : (Icc (-r) r).Nonempty := ⟨0, ⟨neg_nonpos.mpr hr0, hr0⟩⟩
  obtain ⟨t₀, ht₀, ht₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn hne hd_cont.abs
  set M : ℝ := |d t₀|
  have hM0 : 0 ≤ M := abs_nonneg _
  have hbound : ∀ s ∈ Icc (-r) r, |d s| ≤ M := fun s hs ↦ ht₀_max hs
  have hdiv_mem : ∀ t ∈ Icc (-r) r, ∀ k : ℕ, t / 2 ^ k ∈ Icc (-r) r := by
    intro t ht k
    have hpow : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    have ht_abs : |t| ≤ r := abs_le.mpr ht
    refine abs_le.mp ?_
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ k)]
    exact (div_le_self (abs_nonneg t) hpow).trans ht_abs
  have hiter : ∀ (N : ℕ) t, t ∈ Icc (-r) r →
      d t = (∑ k ∈ Finset.range N, ∫ s in (0 : ℝ)..(t / 2 ^ k), d s) + d (t / 2 ^ N) := by
    intro N
    induction N with
    | zero => intro t _; simp
    | succ N ih =>
      intro t ht
      rw [ih t ht, Finset.sum_range_succ, add_assoc]
      congr 1
      have hsub : (t / 2 ^ N) / 2 = t / 2 ^ (N + 1) := by ring
      rw [hd_eq (t / 2 ^ N) (hdiv_mem t ht N), hsub]
  have hstep : ∀ N : ℕ, M ≤ 2 * r * M + |d (t₀ / 2 ^ N)| := by
    intro N
    have hsum_eq := hiter N t₀ ht₀
    have hint_le : ∀ k : ℕ, |∫ s in (0 : ℝ)..(t₀ / 2 ^ k), d s| ≤ M * (r / 2 ^ k) := by
      intro k
      have hk_mem : t₀ / 2 ^ k ∈ Icc (-r) r := hdiv_mem t₀ ht₀ k
      have hk_abs : |(t₀ / 2 ^ k) - 0| ≤ r / 2 ^ k := by
        rw [sub_zero, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ k)]
        exact div_le_div_of_nonneg_right (abs_le.mpr ht₀) (by positivity)
      have hnle : ‖∫ s in (0 : ℝ)..(t₀ / 2 ^ k), d s‖ ≤ M * |(t₀ / 2 ^ k) - 0| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
        have hs_mem : s ∈ Icc (-r) r :=
          uIcc_subset_Icc ⟨neg_nonpos.mpr hr0, hr0⟩ hk_mem (uIoc_subset_uIcc hs)
        simpa [Real.norm_eq_abs] using hbound s hs_mem
      calc |∫ s in (0 : ℝ)..(t₀ / 2 ^ k), d s|
          ≤ M * |(t₀ / 2 ^ k) - 0| := hnle
        _ ≤ M * (r / 2 ^ k) := mul_le_mul_of_nonneg_left hk_abs hM0
    have hsum_le : |∑ k ∈ Finset.range N, ∫ s in (0 : ℝ)..(t₀ / 2 ^ k), d s| ≤ 2 * r * M := by
      calc |∑ k ∈ Finset.range N, ∫ s in (0 : ℝ)..(t₀ / 2 ^ k), d s|
          ≤ ∑ k ∈ Finset.range N, |∫ s in (0 : ℝ)..(t₀ / 2 ^ k), d s| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range N, M * (r / 2 ^ k) :=
            Finset.sum_le_sum fun k _ ↦ hint_le k
        _ = M * r * ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [one_div, inv_pow, mul_assoc, ← div_eq_mul_inv]
        _ ≤ M * r * 2 := mul_le_mul_of_nonneg_left (geom_sum_half_le N) (mul_nonneg hM0 hr0)
        _ = 2 * r * M := by ring
    calc M = |d t₀| := rfl
      _ = |(∑ k ∈ Finset.range N, ∫ s in (0 : ℝ)..(t₀ / 2 ^ k), d s) + d (t₀ / 2 ^ N)| := by
          rw [hsum_eq]
      _ ≤ |∑ k ∈ Finset.range N, ∫ s in (0 : ℝ)..(t₀ / 2 ^ k), d s| + |d (t₀ / 2 ^ N)| :=
          abs_add_le _ _
      _ ≤ 2 * r * M + |d (t₀ / 2 ^ N)| := add_le_add_left hsum_le _
  have htend_arg : Tendsto (fun N : ℕ ↦ t₀ / 2 ^ N) atTop (𝓝[Icc (-r) r] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall fun N ↦ hdiv_mem t₀ ht₀ N)
    have hhalf : Tendsto (fun N : ℕ ↦ t₀ * (1 / 2 : ℝ) ^ N) atTop (𝓝 (t₀ * 0)) :=
      tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    simpa [div_eq_mul_inv, one_div, inv_pow] using hhalf
  have htend_val : Tendsto (fun N : ℕ ↦ 2 * r * M + |d (t₀ / 2 ^ N)|) atTop (𝓝 (2 * r * M)) := by
    have hcont0 : ContinuousWithinAt (fun x ↦ |d x|) (Icc (-r) r) 0 :=
      (hd_cont.abs 0 ⟨neg_nonpos.mpr hr0, hr0⟩)
    have hd_lim : Tendsto (fun N : ℕ ↦ |d (t₀ / 2 ^ N)|) atTop (𝓝 |d 0|) :=
      hcont0.tendsto.comp htend_arg
    simpa [hd0] using tendsto_const_nhds.add hd_lim
  have hMle : M ≤ 2 * r * M := ge_of_tendsto htend_val (Eventually.of_forall hstep)
  have hM0_eq : M = 0 := by nlinarith
  intro t ht
  rw [Pi.zero_apply, ← abs_eq_zero]
  exact le_antisymm ((hbound t ht).trans_eq hM0_eq) (abs_nonneg _)

private lemma eq_zero_on_double_of_homEq {r₀ R : ℝ} (hr₀ : 0 < r₀) (hrR : r₀ ≤ R) (hR2 : R ≤ 2 * r₀)
    {d : ℝ → ℝ} (hd_cont : ContinuousOn d (Icc (-R) R)) (hd_prev : EqOn d 0 (Icc (-r₀) r₀))
    (hd_eq : ∀ t ∈ Icc (-R) R, d t = (∫ s in (0 : ℝ)..t, d s) + d (t / 2)) :
    EqOn d 0 (Icc (-R) R) := by
  have hR0 : 0 ≤ R := hr₀.le.trans hrR
  have hsub_pos : Icc r₀ R ⊆ Icc (-R) R := Icc_subset_Icc_left ((neg_nonpos.mpr hR0).trans hr₀.le)
  have hsub_0r : Icc 0 r₀ ⊆ Icc (-R) R := Icc_subset_Icc (neg_nonpos.mpr hR0) hrR
  have hsub_prev : Icc 0 r₀ ⊆ Icc (-r₀) r₀ := Icc_subset_Icc_left (neg_nonpos.mpr hr₀.le)
  let K₁ : ℝ → ℝ → ℝ →L[ℝ] ℝ := fun _ _ ↦ ContinuousLinearMap.id ℝ ℝ
  have hK₁ : ContinuousOn K₁.uncurry (Icc r₀ R ×ˢ Icc r₀ R) := continuousOn_const
  have hd_sol_pos : IsVolterraSecondKindSolutionOn K₁ r₀ R 0 d := by
    refine ⟨hd_cont.mono hsub_pos, fun t ht ↦ ?_⟩
    have ht_full : t ∈ Icc (-R) R := hsub_pos ht
    have hhalf_mem : t / 2 ∈ Icc (-r₀) r₀ :=
      ⟨(neg_nonpos.mpr hr₀.le).trans (by linarith [ht.1]), by linarith [ht.2, hR2]⟩
    have hhalf0 : d (t / 2) = 0 := hd_prev hhalf_mem
    have hint0r : IntervalIntegrable d volume 0 r₀ :=
      (hd_cont.mono hsub_0r).intervalIntegrable_of_Icc hr₀.le
    have hintrt : IntervalIntegrable d volume r₀ t :=
      (hd_cont.mono ((Icc_subset_Icc_right ht.2).trans hsub_pos)).intervalIntegrable_of_Icc ht.1
    have hsplit : (∫ s in (0 : ℝ)..t, d s) = (∫ s in (0 : ℝ)..r₀, d s) + ∫ s in r₀..t, d s :=
      (intervalIntegral.integral_add_adjacent_intervals hint0r hintrt).symm
    have hzero_int : (∫ s in (0 : ℝ)..r₀, d s) = 0 := by
      rw [intervalIntegral.integral_congr fun s hs ↦ ?_, intervalIntegral.integral_zero]
      exact hd_prev (hsub_prev (uIcc_of_le hr₀.le ▸ hs))
    have hvol : volterraOp K₁ r₀ d t = ∫ s in r₀..t, d s := by
      simp [K₁, volterraOp_apply]
    have hdt := hd_eq t ht_full
    rw [hsplit, hzero_int, zero_add, hhalf0, add_zero] at hdt
    rw [hdt, hvol, sub_self, Pi.zero_apply]
  have hzero_sol_pos : IsVolterraSecondKindSolutionOn K₁ r₀ R 0 0 :=
    ⟨continuousOn_const, fun t _ ↦ by simp⟩
  have heq_pos : EqOn d 0 (Icc r₀ R) := hd_sol_pos.eqOn hK₁ hzero_sol_pos
  let K₂ : ℝ → ℝ → ℝ →L[ℝ] ℝ := fun _ _ ↦ -ContinuousLinearMap.id ℝ ℝ
  have hK₂ : ContinuousOn K₂.uncurry (Icc r₀ R ×ˢ Icc r₀ R) := continuousOn_const
  let u : ℝ → ℝ := fun τ ↦ d (-τ)
  have hu_cont : ContinuousOn u (Icc r₀ R) :=
    hd_cont.comp continuous_neg.continuousOn fun τ hτ ↦
      ⟨neg_le_neg hτ.2, (neg_nonpos.mpr (hr₀.le.trans hτ.1)).trans hR0⟩
  have hu_sol : IsVolterraSecondKindSolutionOn K₂ r₀ R 0 u := by
    refine ⟨hu_cont, fun τ hτ ↦ ?_⟩
    have hnt_full : -τ ∈ Icc (-R) R :=
      ⟨neg_le_neg hτ.2, (neg_nonpos.mpr (hr₀.le.trans hτ.1)).trans hR0⟩
    have hhalf_mem : (-τ) / 2 ∈ Icc (-r₀) r₀ :=
      ⟨by linarith [hτ.2, hR2], by linarith [hτ.1, hr₀]⟩
    have hhalf0 : d ((-τ) / 2) = 0 := hd_prev hhalf_mem
    have hreflect : (∫ s in (0 : ℝ)..(-τ), d s) = -∫ σ in (0 : ℝ)..τ, u σ := by
      have h1 : (∫ σ in (0 : ℝ)..τ, u σ) = ∫ s in (-τ)..0, d s := by
        simp [u, intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := τ) d]
      rw [h1, intervalIntegral.integral_symm 0 (-τ), neg_neg]
    have hint0r : IntervalIntegrable u volume 0 r₀ := by
      have hsub_u : ContinuousOn u (Icc 0 r₀) :=
        hd_cont.comp continuous_neg.continuousOn fun σ hσ ↦
          ⟨by linarith [hσ.2, hrR], by linarith [hσ.1, hR0]⟩
      exact hsub_u.intervalIntegrable_of_Icc hr₀.le
    have hintrt : IntervalIntegrable u volume r₀ τ :=
      (hu_cont.mono (Icc_subset_Icc_right hτ.2)).intervalIntegrable_of_Icc hτ.1
    have hsplit : (∫ σ in (0 : ℝ)..τ, u σ) = (∫ σ in (0 : ℝ)..r₀, u σ) + ∫ σ in r₀..τ, u σ :=
      (intervalIntegral.integral_add_adjacent_intervals hint0r hintrt).symm
    have hzero_int : (∫ σ in (0 : ℝ)..r₀, u σ) = 0 := by
      rw [intervalIntegral.integral_congr fun σ hσ ↦ ?_, intervalIntegral.integral_zero]
      have hσ_mem : σ ∈ Icc 0 r₀ := uIcc_of_le hr₀.le ▸ hσ
      exact hd_prev ⟨neg_le_neg hσ_mem.2, (neg_nonpos.mpr hσ_mem.1).trans hr₀.le⟩
    have hvol : volterraOp K₂ r₀ u τ = -∫ σ in r₀..τ, u σ := by
      simp [K₂, volterraOp_apply, intervalIntegral.integral_neg]
    have hut := hd_eq (-τ) hnt_full
    change u τ = (∫ s in (0 : ℝ)..(-τ), d s) + d ((-τ) / 2) at hut
    rw [hreflect, hsplit, hzero_int, zero_add, hhalf0, add_zero] at hut
    rw [hut, hvol, sub_self, Pi.zero_apply]
  have hzero_sol_neg : IsVolterraSecondKindSolutionOn K₂ r₀ R 0 0 :=
    ⟨continuousOn_const, fun τ _ ↦ by simp⟩
  have heq_neg : EqOn u 0 (Icc r₀ R) := hu_sol.eqOn hK₂ hzero_sol_neg
  intro t ht
  rcases le_or_gt t (-r₀) with htl | htg
  · have hnt : -t ∈ Icc r₀ R := ⟨le_neg.mp htl, neg_le.mp ht.1⟩
    simpa [u] using heq_neg hnt
  · rcases le_or_gt t r₀ with htr | htg2
    · exact hd_prev ⟨htg.le, htr⟩
    · exact heq_pos ⟨htg2.le, ht.2⟩

/-- **Uniqueness of continuous homogeneous solutions on `[-T, T]`.** Any function `y` continuous
on `[-T, T]` satisfying `y t = ∫ s in 0..t, y s + y (t / 2)` for all `t ∈ [-T, T]` agrees with
`y 0 • homEigenfn` on `[-T, T]`. -/
theorem eqOn_smul_homEigenfn_of_continuousOn {T : ℝ} (hT : 0 ≤ T) {y : ℝ → ℝ}
    (hy_cont : ContinuousOn y (Icc (-T) T))
    (hy_eq : ∀ t ∈ Icc (-T) T, y t = (∫ s in (0 : ℝ)..t, y s) + y (t / 2)) :
    EqOn y (fun t ↦ y 0 * homEigenfn t) (Icc (-T) T) := by
  let d : ℝ → ℝ := fun t ↦ y t - y 0 * homEigenfn t
  have hd_cont : ContinuousOn d (Icc (-T) T) :=
    hy_cont.sub (continuous_const.mul continuous_homEigenfn).continuousOn
  have hd0 : d 0 = 0 := by simp [d]
  have h0_mem : (0 : ℝ) ∈ Icc (-T) T := ⟨neg_nonpos.mpr hT, hT⟩
  have hd_eq : ∀ t ∈ Icc (-T) T, d t = (∫ s in (0 : ℝ)..t, d s) + d (t / 2) := by
    intro t ht
    have hsub : uIcc 0 t ⊆ Icc (-T) T := uIcc_subset_Icc h0_mem ht
    have hint_y : IntervalIntegrable y volume 0 t := by
      rcases le_total 0 t with h0t | ht0
      · exact (hy_cont.mono (uIcc_of_le h0t ▸ hsub)).intervalIntegrable_of_Icc h0t
      · exact (hy_cont.mono (uIcc_of_ge ht0 ▸ hsub)).intervalIntegrable_of_Icc ht0 |>.symm
    have hint_h : IntervalIntegrable (fun s ↦ y 0 * homEigenfn s) volume 0 t :=
      (continuous_const.mul continuous_homEigenfn).intervalIntegrable 0 t
    have hint_sub : (∫ s in (0 : ℝ)..t, d s) =
        (∫ s in (0 : ℝ)..t, y s) - y 0 * ∫ s in (0 : ℝ)..t, homEigenfn s := by
      change (∫ s in (0 : ℝ)..t, y s - y 0 * homEigenfn s) = _
      rw [intervalIntegral.integral_sub hint_y hint_h, intervalIntegral.integral_const_mul]
    have hy := hy_eq t ht
    have hhom := homEigenfn_solves_eq7 t
    dsimp [d]
    rw [hint_sub, hy, hhom]
    ring
  have hd_zero : EqOn d 0 (Icc (-T) T) := by
    rcases le_or_gt T (1 / 4) with hTle | hTgt
    · exact eq_zero_on_small_of_homEq hT hTle hd_cont hd0 hd_eq
    · have hbase : EqOn d 0 (Icc (-(1 / 4 : ℝ)) (1 / 4)) := by
        have hsub : Icc (-(1 / 4 : ℝ)) (1 / 4) ⊆ Icc (-T) T :=
          Icc_subset_Icc (neg_le_neg hTgt.le) hTgt.le
        exact eq_zero_on_small_of_homEq (by norm_num) le_rfl (hd_cont.mono hsub) hd0
          fun t ht ↦ hd_eq t (hsub ht)
      have hind : ∀ n : ℕ,
          EqOn d 0 (Icc (-min T (2 ^ n * (1 / 4 : ℝ))) (min T (2 ^ n * (1 / 4 : ℝ)))) := by
        intro n
        induction n with
        | zero =>
          have hmin0 : min T ((2 : ℝ) ^ 0 * (1 / 4 : ℝ)) = 1 / 4 := by
            simpa using min_eq_right hTgt.le
          rw [hmin0]
          exact hbase
        | succ n ih =>
          set r₀ : ℝ := min T (2 ^ n * (1 / 4 : ℝ))
          set R : ℝ := min T (2 ^ (n + 1) * (1 / 4 : ℝ))
          have hr₀_pos : 0 < r₀ := lt_min (lt_of_lt_of_le (by norm_num) hTgt.le) (by positivity)
          have hrR : r₀ ≤ R := by
            refine min_le_min le_rfl ?_
            have hpow : (2 : ℝ) ^ n ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ n)
            nlinarith
          have hR2 : R ≤ 2 * r₀ := by
            rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
            refine le_min (le_trans (min_le_left _ _) (by linarith)) ?_
            exact le_trans (min_le_right _ _) (le_of_eq (by rw [pow_succ']; ring))
          have hsub : Icc (-R) R ⊆ Icc (-T) T :=
            Icc_subset_Icc (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
          exact eq_zero_on_double_of_homEq hr₀_pos hrR hR2 (hd_cont.mono hsub) ih
            fun t ht ↦ hd_eq t (hsub ht)
      obtain ⟨N, hN⟩ := exists_nat_gt (4 * T)
      have hpow_ge : 4 * T ≤ (2 : ℝ) ^ N := by
        have hN_le : N ≤ 2 ^ N := Nat.lt_two_pow_self.le
        have hN_real : (N : ℝ) ≤ (2 : ℝ) ^ N := by exact_mod_cast hN_le
        linarith
      have hmin : min T ((2 : ℝ) ^ N * (1 / 4 : ℝ)) = T := min_eq_left (by linarith)
      have hindN := hind N
      rwa [hmin] at hindN
  intro t ht
  have hdt := hd_zero ht
  dsimp [d] at hdt
  linarith

/-- Every fixed point `x : C(Icc (-T) T, ℝ)` of the example integral-functional Volterra operator
`A x t = ∫ s in 0..t, x s + x (t / 2)` (with `0 ≤ T`) is a scalar multiple of
`MeasureTheory.homEigenfnCMap T`. -/
theorem eq_smul_homEigenfnCMap_of_volterraFunctionalCLM_eq {T : ℝ} (hT : 0 ≤ T)
    {x : C(Icc (-T) T, ℝ)}
    (hx : volterraFunctionalCLM (fun _ _ : ℝ ↦ (1 : ℝ)) (fun _ : ℝ ↦ (1 : ℝ))
        (1 / 2 : ℝ) T hT (half_pos zero_lt_one).le (half_le_self zero_le_one)
        continuousOn_const continuousOn_const x = x) :
    x = x ⟨0, ⟨neg_nonpos.mpr hT, hT⟩⟩ • homEigenfnCMap T := by
  have hTT : -T ≤ T := neg_le_self hT
  let extX : ℝ → ℝ := fun s ↦ x (Set.projIcc (-T) T hTT s)
  have hextX_cont : Continuous extX := x.continuous.comp continuous_projIcc
  have hextX_mem : ∀ (t : ℝ) (ht : t ∈ Icc (-T) T), extX t = x ⟨t, ht⟩ := fun t ht ↦ by
    simp [extX, Set.projIcc_of_mem hTT ht]
  have hx_eq : x = ⟨(Icc (-T) T).domRestrict extX, hextX_cont.continuousOn.domRestrict⟩ := by
    ext s
    simp [extX, Set.projIcc_val hTT s]
  have hextX_eq : ∀ t ∈ Icc (-T) T, extX t = (∫ s in (0 : ℝ)..t, extX s) + extX (t / 2) := by
    intro t ht
    have hval := congrArg (fun f : C(Icc (-T) T, ℝ) ↦ f ⟨t, ht⟩) hx
    have hmatch := volterraFunctionalCLM_apply_of_continuousOn
      (fun _ _ : ℝ ↦ (1 : ℝ)) (fun _ : ℝ ↦ (1 : ℝ)) (1 / 2 : ℝ) T hT
      (half_pos zero_lt_one).le (half_le_self zero_le_one)
      continuousOn_const continuousOn_const hextX_cont.continuousOn ⟨t, ht⟩
    rw [← hx_eq] at hmatch
    rw [hmatch, volterraFunctionalApply_apply] at hval
    simp only [one_mul, one_div, inv_mul_eq_div] at hval
    rw [hextX_mem t ht]
    exact hval.symm
  have heq := eqOn_smul_homEigenfn_of_continuousOn hT hextX_cont.continuousOn hextX_eq
  ext t
  have h0 : extX 0 = x ⟨0, ⟨neg_nonpos.mpr hT, hT⟩⟩ := hextX_mem 0 ⟨neg_nonpos.mpr hT, hT⟩
  have ht := heq t.2
  rw [hextX_mem t.1 t.2, h0] at ht
  simpa [ContinuousMap.smul_apply, smul_eq_mul, homEigenfnCMap_apply] using ht

end Uniqueness

end Papers.arxiv_2404_07041
