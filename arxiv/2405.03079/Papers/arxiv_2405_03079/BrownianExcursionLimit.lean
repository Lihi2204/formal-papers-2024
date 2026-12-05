module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: AJ Bu, Shalosh B. Ekhad, and Doron Zeilberger,
"Explicit Expressions for the First 20 Moments of the Area Under Dyck and Motzkin Paths",
arXiv:2405.03079 (v1), https://arxiv.org/abs/2405.03079v1. Original paper copyright (c) 2024
AJ Bu, Shalosh B. Ekhad, and Doron Zeilberger, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2405_03079.DyckAsymptotics
public import Papers.arxiv_2405_03079.MotzkinAsymptotics

import PaperLib.Combinatorics.LatticePath.Asymptotics
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Central and Centralized-Scaled Brownian Excursion Area Moment Limits

Asymptotic convergence of the central moments ("moments about the mean") and centralized-scaled
moments of the area under uniformly random Dyck excursions of semilength `n` and Motzkin excursions
of length `n` to the corresponding moments of the area under a standard Brownian excursion for all
moment orders `r : ℕ` (and in particular for the first twenty moments `r : Fin 21`), together with
closed-form third raw, central, and centralized-scaled (skewness) Brownian excursion area moments,
proved under standard Lean axioms.

## Main declarations

- **Central moment scaling limits**:
  `Papers.arxiv_2405_03079.tendsto_dyckCentralMoment_div_rpow`,
  `Papers.arxiv_2405_03079.tendsto_motzkinCentralMoment_div_rpow`.
- **Centralized-scaled moment limits (all `r : ℕ` and `Fin 21`)**:
  `Papers.arxiv_2405_03079.tendsto_dyckScaledCentralMoment`,
  `Papers.arxiv_2405_03079.tendsto_motzkinScaledCentralMoment`,
  `Papers.arxiv_2405_03079.tendsto_dyckScaledCentralMoment_sub_motzkinScaledCentralMoment`,
  `Papers.arxiv_2405_03079.tendsto_dyckScaledCentralMoment_fin21`,
  `Papers.arxiv_2405_03079.tendsto_motzkinScaledCentralMoment_fin21`.
- **Closed-form third Brownian excursion area moments and skewness positivity**:
  `Papers.arxiv_2405_03079.brownianExcursionMoment_three`,
  `Papers.arxiv_2405_03079.brownianExcursionCentralMoment_three`,
  `Papers.arxiv_2405_03079.brownianExcursionCentralMoment_three_pos`,
  `Papers.arxiv_2405_03079.brownianExcursionScaledCentralMoment_three`,
  `Papers.arxiv_2405_03079.brownianExcursionScaledCentralMoment_pos_three`.

## Source correspondence

Source file: `main.tex` (`arXiv:2405.03079v1`, lines 45–46,
110–130):
- Central moment ("moments about the mean") scaling limits (lines 110–127):
  `Papers.arxiv_2405_03079.tendsto_dyckCentralMoment_div_rpow`,
  `Papers.arxiv_2405_03079.tendsto_motzkinCentralMoment_div_rpow`.
- Centralized-scaled moment limits for all `r : ℕ` and for the first twenty moments `Fin 21`
  (lines 45–46, 115–128):
  `Papers.arxiv_2405_03079.tendsto_dyckScaledCentralMoment`,
  `Papers.arxiv_2405_03079.tendsto_motzkinScaledCentralMoment`,
  `Papers.arxiv_2405_03079.tendsto_dyckScaledCentralMoment_sub_motzkinScaledCentralMoment`,
  `Papers.arxiv_2405_03079.tendsto_dyckScaledCentralMoment_fin21`,
  `Papers.arxiv_2405_03079.tendsto_motzkinScaledCentralMoment_fin21`.
- Closed-form Brownian excursion third moment and skewness from Janson's formula (lines 118–127):
  `Papers.arxiv_2405_03079.brownianExcursionMoment_three`,
  `Papers.arxiv_2405_03079.brownianExcursionCentralMoment_three`,
  `Papers.arxiv_2405_03079.brownianExcursionCentralMoment_three_pos`,
  `Papers.arxiv_2405_03079.brownianExcursionScaledCentralMoment_three`,
  `Papers.arxiv_2405_03079.brownianExcursionScaledCentralMoment_pos_three`.

## Formalization Notes

None.
-/

public section

open scoped Nat

namespace Papers.arxiv_2405_03079

open Filter
open scoped Topology

/-! ### Central moment ("moments about the mean") scaling limits -/

private lemma tendsto_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {a : ι → ℝ}
    (h : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t hx ih =>
    simp_rw [Finset.sum_insert hx]
    exact (h x (Finset.mem_insert_self x t)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma two_mul_natCast_rpow_three_div_two_pow (n r : ℕ) :
    (((2 * (n : ℝ)) ^ ((3 : ℝ) / 2)) ^ r) = (2 * (n : ℝ)) ^ ((3 * (r : ℝ)) / 2) := by
  have hnn : (0 : ℝ) ≤ 2 * (n : ℝ) := by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]
  congr 1
  ring

/-- **Central scaled Dyck area moment limit**: for every `r : ℕ`, the `r`-th central moment
(moment about the mean) of the area under a uniformly random Dyck excursion of semilength `n`,
divided by `(2 * n) ^ (3 * r / 2)`, converges as `n → ∞` to `brownianExcursionCentralMoment r`. -/
theorem tendsto_dyckCentralMoment_div_rpow (r : ℕ) :
    Tendsto
      (fun n : ℕ ↦ (dyckCentralMoment r n : ℝ) / ((2 * (n : ℝ)) ^ ((3 * (r : ℝ)) / 2)))
      atTop (𝓝 (brownianExcursionCentralMoment r)) := by
  rw [brownianExcursionCentralMoment_def]
  have hsum : Tendsto
      (fun n : ℕ ↦ ∑ j ∈ Finset.range (r + 1),
        ((r.choose j : ℝ) * (-1 : ℝ) ^ (r - j)) *
          ((dyckRawMoment j n : ℝ) / ((2 * (n : ℝ)) ^ ((3 * (j : ℝ)) / 2))) *
          ((dyckRawMoment 1 n : ℝ) / ((2 * (n : ℝ)) ^ ((3 * ((1 : ℕ) : ℝ)) / 2))) ^ (r - j))
      atTop
      (𝓝 (∑ j ∈ Finset.range (r + 1),
        (r.choose j : ℝ) * (-1 : ℝ) ^ (r - j) *
          brownianExcursionMoment j * (brownianExcursionMoment 1) ^ (r - j))) := by
    refine tendsto_sum_finset _ fun j _ ↦ ?_
    exact ((tendsto_dyckRawMoment_div_rpow j).const_mul
      ((r.choose j : ℝ) * (-1 : ℝ) ^ (r - j))).mul
      ((tendsto_dyckRawMoment_div_rpow 1).pow (r - j))
  refine hsum.congr fun n ↦ ?_
  rw [dyckCentralMoment_eq_sum_choose, Rat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [← two_mul_natCast_rpow_three_div_two_pow n j,
    ← two_mul_natCast_rpow_three_div_two_pow n 1, pow_one,
    ← two_mul_natCast_rpow_three_div_two_pow n r, div_pow]
  have hpow : ((2 * (n : ℝ)) ^ ((3 : ℝ) / 2)) ^ j *
      ((2 * (n : ℝ)) ^ ((3 : ℝ) / 2)) ^ (r - j) =
      ((2 * (n : ℝ)) ^ ((3 : ℝ) / 2)) ^ r := by
    rw [← pow_add, Nat.add_sub_cancel' hj_le]
  push_cast
  rw [mul_assoc, div_mul_div_comm, hpow, mul_div_assoc', ← mul_assoc]

/-- **Central scaled Motzkin area moment limit**: for every `r : ℕ`, the `r`-th central moment
(moment about the mean) of the area under a uniformly random Motzkin excursion of length `n`,
divided by `((2 / 3) ^ (1 / 2) * n ^ (3 / 2)) ^ r`, converges as `n → ∞` to
`brownianExcursionCentralMoment r`. -/
theorem tendsto_motzkinCentralMoment_div_rpow (r : ℕ) :
    Tendsto
      (fun n : ℕ ↦
        (motzkinCentralMoment r n : ℝ) /
          (((2 / 3 : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((3 : ℝ) / 2)) ^ r))
      atTop (𝓝 (brownianExcursionCentralMoment r)) := by
  set s : ℕ → ℝ := fun n ↦ (2 / 3 : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((3 : ℝ) / 2)
  rw [brownianExcursionCentralMoment_def]
  have hsum : Tendsto
      (fun n : ℕ ↦ ∑ j ∈ Finset.range (r + 1),
        ((r.choose j : ℝ) * (-1 : ℝ) ^ (r - j)) *
          ((motzkinRawMoment j n : ℝ) / (s n) ^ j) *
          ((motzkinRawMoment 1 n : ℝ) / (s n) ^ 1) ^ (r - j))
      atTop
      (𝓝 (∑ j ∈ Finset.range (r + 1),
        (r.choose j : ℝ) * (-1 : ℝ) ^ (r - j) *
          brownianExcursionMoment j * (brownianExcursionMoment 1) ^ (r - j))) := by
    refine tendsto_sum_finset _ fun j _ ↦ ?_
    exact ((tendsto_motzkinRawMoment_div_rpow j).const_mul
      ((r.choose j : ℝ) * (-1 : ℝ) ^ (r - j))).mul
      ((tendsto_motzkinRawMoment_div_rpow 1).pow (r - j))
  refine hsum.congr fun n ↦ ?_
  rw [motzkinCentralMoment_eq_sum_choose, Rat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [pow_one, div_pow, mul_assoc, div_mul_div_comm, ← pow_add, Nat.add_sub_cancel' hj_le]
  push_cast
  rw [mul_div_assoc', ← mul_assoc]

/-! ### Centralized-scaled moment limits -/

private lemma tendsto_scaled_of_tendsto_central (μ : ℕ → ℕ → ℚ) (s : ℕ → ℝ) (r : ℕ)
    (hs : ∀ᶠ n in atTop, 0 < s n)
    (hμ2_nonneg : ∀ n, 0 ≤ (μ 2 n : ℝ))
    (hlim_r : Tendsto (fun n ↦ (μ r n : ℝ) / (s n) ^ r) atTop
      (𝓝 (brownianExcursionCentralMoment r)))
    (hlim_2 : Tendsto (fun n ↦ (μ 2 n : ℝ) / (s n) ^ 2) atTop
      (𝓝 (brownianExcursionCentralMoment 2))) :
    Tendsto (fun n ↦ (μ r n : ℝ) / (Real.sqrt (μ 2 n : ℝ)) ^ r) atTop
      (𝓝 (brownianExcursionScaledCentralMoment r)) := by
  have hden : Tendsto (fun n ↦ (Real.sqrt ((μ 2 n : ℝ) / (s n) ^ 2)) ^ r) atTop
      (𝓝 ((Real.sqrt (brownianExcursionCentralMoment 2)) ^ r)) :=
    ((Real.continuous_sqrt.tendsto _).comp hlim_2).pow r
  have hden_ne : (Real.sqrt (brownianExcursionCentralMoment 2)) ^ r ≠ 0 :=
    (pow_pos (Real.sqrt_pos.mpr brownianExcursionCentralMoment_two_pos) r).ne'
  rw [brownianExcursionScaledCentralMoment_def]
  refine (hlim_r.div hden hden_ne).congr' ?_
  filter_upwards [hs] with n hsn
  rw [Pi.div_apply, Real.sqrt_div (hμ2_nonneg n), Real.sqrt_sq hsn.le, div_pow,
    div_div_div_cancel_right₀ (pow_pos hsn r).ne']

/-- **Centralized-scaled Dyck area moment limit**: for every `r : ℕ`, the `r`-th centralized-scaled
moment of the area under a uniformly random Dyck excursion of semilength `n` converges as `n → ∞`
to `brownianExcursionScaledCentralMoment r`. -/
theorem tendsto_dyckScaledCentralMoment (r : ℕ) :
    Tendsto (dyckScaledCentralMoment r) atTop (𝓝 (brownianExcursionScaledCentralMoment r)) := by
  have hs : ∀ᶠ n : ℕ in atTop, 0 < (2 * (n : ℝ)) ^ ((3 : ℝ) / 2) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    positivity
  have hlim : ∀ k : ℕ,
      Tendsto (fun n : ℕ ↦ (dyckCentralMoment k n : ℝ) / (((2 * (n : ℝ)) ^ ((3 : ℝ) / 2)) ^ k))
        atTop (𝓝 (brownianExcursionCentralMoment k)) := fun k ↦
    (tendsto_dyckCentralMoment_div_rpow k).congr fun n ↦ by
      rw [two_mul_natCast_rpow_three_div_two_pow]
  exact (tendsto_scaled_of_tendsto_central dyckCentralMoment
    (fun n ↦ (2 * (n : ℝ)) ^ ((3 : ℝ) / 2)) r hs
    (fun n ↦ Rat.cast_nonneg.mpr (dyckCentralMoment_two_nonneg n)) (hlim r) (hlim 2)).congr
    fun n ↦ (dyckScaledCentralMoment_def r n).symm

/-- **Centralized-scaled Motzkin area moment limit**: for every `r : ℕ`, the `r`-th
centralized-scaled moment of the area under a uniformly random Motzkin excursion of length `n`
converges as `n → ∞` to `brownianExcursionScaledCentralMoment r`. -/
theorem tendsto_motzkinScaledCentralMoment (r : ℕ) :
    Tendsto (motzkinScaledCentralMoment r) atTop
      (𝓝 (brownianExcursionScaledCentralMoment r)) := by
  have hs : ∀ᶠ n : ℕ in atTop,
      0 < (2 / 3 : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((3 : ℝ) / 2) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    positivity
  exact (tendsto_scaled_of_tendsto_central motzkinCentralMoment
    (fun n ↦ (2 / 3 : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((3 : ℝ) / 2)) r hs
    (fun n ↦ Rat.cast_nonneg.mpr (motzkinCentralMoment_two_nonneg n))
    (tendsto_motzkinCentralMoment_div_rpow r)
    (tendsto_motzkinCentralMoment_div_rpow 2)).congr
    fun n ↦ (motzkinScaledCentralMoment_def r n).symm

/-- For every moment order `r : ℕ`, the difference between the `r`-th centralized-scaled Dyck and
Motzkin area moments converges to `0` as `n → ∞`. -/
theorem tendsto_dyckScaledCentralMoment_sub_motzkinScaledCentralMoment (r : ℕ) :
    Tendsto (fun n : ℕ ↦ dyckScaledCentralMoment r n - motzkinScaledCentralMoment r n)
      atTop (𝓝 0) := by
  simpa only [sub_self] using
    (tendsto_dyckScaledCentralMoment r).sub (tendsto_motzkinScaledCentralMoment r)

/-- Convergence of the first twenty centralized-scaled Dyck area moments (`0 ≤ r ≤ 20`) to the
corresponding centralized-scaled Brownian excursion area moments. -/
theorem tendsto_dyckScaledCentralMoment_fin21 (r : Fin 21) :
    Tendsto (dyckScaledCentralMoment r.1) atTop
      (𝓝 (brownianExcursionScaledCentralMoment r.1)) :=
  tendsto_dyckScaledCentralMoment r.1

/-- Convergence of the first twenty centralized-scaled Motzkin area moments (`0 ≤ r ≤ 20`) to the
corresponding centralized-scaled Brownian excursion area moments. -/
theorem tendsto_motzkinScaledCentralMoment_fin21 (r : Fin 21) :
    Tendsto (motzkinScaledCentralMoment r.1) atTop
      (𝓝 (brownianExcursionScaledCentralMoment r.1)) :=
  tendsto_motzkinScaledCentralMoment r.1

/-! ### Closed-form third Brownian excursion area moments and skewness -/

/-- Closed-form third raw moment of the Brownian excursion area: `15 * √π / (64 * √2)`. -/
theorem brownianExcursionMoment_three :
    brownianExcursionMoment 3 = 15 * Real.sqrt Real.pi / (64 * Real.sqrt 2) := by
  have hG4 : Real.Gamma ((3 * ((3 : ℕ) : ℝ) - 1) / 2) = 6 := by
    rw [show (3 * ((3 : ℕ) : ℝ) - 1) / 2 = (3 : ℝ) + 1 by push_cast; norm_num,
      Real.Gamma_add_one (by norm_num),
      show (3 : ℝ) = (2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (2 : ℝ) = (1 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one]
    norm_num
  have h2pow : (2 : ℝ) ^ (-((3 : ℕ) : ℝ) / 2) = (2 * Real.sqrt 2)⁻¹ := by
    rw [show -((3 : ℕ) : ℝ) / 2 = -((1 : ℝ) + (1 : ℝ) / 2) by push_cast; norm_num,
      Real.rpow_neg zero_le_two, Real.rpow_add zero_lt_two, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  rw [brownianExcursionMoment_def, hG4, h2pow, show (3 ! : ℕ) = 6 by decide, jansonK_three]
  push_cast
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  field_simp [hs2]
  ring

/-- Closed-form third central moment of the Brownian excursion area:
`(8 * π - 25) * √π / (64 * √2)`. -/
theorem brownianExcursionCentralMoment_three :
    brownianExcursionCentralMoment 3 =
      (8 * Real.pi - 25) * Real.sqrt Real.pi / (64 * Real.sqrt 2) := by
  have hc : (3 : ℕ).choose 0 = 1 ∧ (3 : ℕ).choose 1 = 3 ∧
      (3 : ℕ).choose 2 = 3 ∧ (3 : ℕ).choose 3 = 1 := by decide
  have h3 : brownianExcursionCentralMoment 3 =
      brownianExcursionMoment 3 - 3 * brownianExcursionMoment 2 * brownianExcursionMoment 1 +
        2 * (brownianExcursionMoment 1) ^ 3 := by
    rw [brownianExcursionCentralMoment_def, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2,
      brownianExcursionMoment_zero]
    push_cast
    ring
  rw [h3, brownianExcursionMoment_three, brownianExcursionMoment_two,
    brownianExcursionMoment_one]
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hpi3 : (Real.sqrt Real.pi) ^ 3 = Real.pi * Real.sqrt Real.pi := by
    rw [pow_succ, Real.sq_sqrt Real.pi_pos.le, mul_comm]
  have hs2_3 : (Real.sqrt 2) ^ 3 = 2 * Real.sqrt 2 := by
    rw [pow_succ, Real.sq_sqrt zero_le_two, mul_comm]
  rw [div_pow, mul_pow, hpi3, hs2_3]
  field_simp [hs2]
  ring

/-- Strict positivity of the third central moment of the Brownian excursion area. -/
theorem brownianExcursionCentralMoment_three_pos : 0 < brownianExcursionCentralMoment 3 := by
  rw [brownianExcursionCentralMoment_three]
  have hnum : 0 < 8 * Real.pi - 25 := by linarith [Real.pi_gt_d2]
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  positivity

/-- Closed-form skewness (third centralized-scaled moment) of the Brownian excursion area. -/
theorem brownianExcursionScaledCentralMoment_three :
    brownianExcursionScaledCentralMoment 3 =
      3 * Real.sqrt (3 * Real.pi) * (8 * Real.pi - 25) /
        (4 * (10 - 3 * Real.pi) * Real.sqrt (10 - 3 * Real.pi)) := by
  have h10 : 0 < 10 - 3 * Real.pi := by linarith [Real.pi_lt_d2]
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
  have hs24 : Real.sqrt 24 = 2 * Real.sqrt 2 * Real.sqrt 3 := by
    rw [show (24 : ℝ) = 2 ^ 2 * 2 * 3 by norm_num, Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
  have hs24_3 : (Real.sqrt 24) ^ 3 = 48 * Real.sqrt 2 * Real.sqrt 3 := by
    rw [hs24]
    calc
      (2 * Real.sqrt 2 * Real.sqrt 3) ^ 3
          = 8 * ((Real.sqrt 2) ^ 2 * Real.sqrt 2) * ((Real.sqrt 3) ^ 2 * Real.sqrt 3) := by ring
      _ = 48 * Real.sqrt 2 * Real.sqrt 3 := by
        rw [Real.sq_sqrt zero_le_two, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
        ring
  rw [brownianExcursionScaledCentralMoment_def, brownianExcursionCentralMoment_three,
    brownianExcursionCentralMoment_two, Real.sqrt_div h10.le, div_pow,
    show (Real.sqrt (10 - 3 * Real.pi)) ^ 3 =
      (10 - 3 * Real.pi) * Real.sqrt (10 - 3 * Real.pi) by
      rw [pow_succ, Real.sq_sqrt h10.le, mul_comm],
    hs24_3, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
  have hs10 : Real.sqrt (10 - 3 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr h10).ne'
  field_simp [hs2, hs3, h10.ne', hs10]
  ring

/-- Strict positivity of the skewness (third centralized-scaled moment) of the Brownian excursion
area. -/
theorem brownianExcursionScaledCentralMoment_pos_three :
    0 < brownianExcursionScaledCentralMoment 3 := by
  rw [brownianExcursionScaledCentralMoment_def]
  exact div_pos brownianExcursionCentralMoment_three_pos
    (pow_pos (Real.sqrt_pos.mpr brownianExcursionCentralMoment_two_pos) 3)

end Papers.arxiv_2405_03079
