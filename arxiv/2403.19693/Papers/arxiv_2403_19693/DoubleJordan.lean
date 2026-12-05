module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milos Micovic, Branko Malesevic,
   "Jordan-Type Inequalities and Stratification", arXiv:2403.19693 (v1),
   https://arxiv.org/abs/2403.19693v1, DOI: https://doi.org/10.3390/axioms13040262. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_19693.Defs

import PaperLib.Analysis.SpecialFunctions.Sinc
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Papers.arxiv_2403_19693.StatementA
import Papers.arxiv_2403_19693.StatementB

/-!
# Double Jordan-Type Inequalities, Endpoint Equality, and Classical Specializations

This module formalizes the two-sided real-exponent Jordan-type inequalities on `(0, π / 2]`,
their endpoint equality characterization at `x = π / 2`, their integer-exponent specializations,
and the classical Jordan-type inequalities from the introduction of Miloš Mićović and Branko
Malešević, *"Jordan-Type Inequalities and Stratification"* (`arXiv:2403.19693v1`), proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2403_19693.statement3_part_i`,
  `Papers.arxiv_2403_19693.statement3_part_i_sinc`,
  `Papers.arxiv_2403_19693.statement3_part_ii`,
  `Papers.arxiv_2403_19693.statement3_part_ii_sinc`: two-sided Jordan-type inequalities on
  `(0, π / 2]` for real exponent pairs `(q₁, q₂)`.
* `Papers.arxiv_2403_19693.remark7_lower_eq_iff_first`,
  `Papers.arxiv_2403_19693.remark7_upper_eq_iff_first`,
  `Papers.arxiv_2403_19693.remark7_lower_eq_iff_second`,
  `Papers.arxiv_2403_19693.remark7_upper_eq_iff_second`,
  `Papers.arxiv_2403_19693.remark7_eq_iff_first`,
  `Papers.arxiv_2403_19693.remark7_eq_iff_second`: necessary and sufficient condition
  `x = π / 2` for equality on `(0, π / 2]` in all four real-exponent bounds.
* `Papers.arxiv_2403_19693.remark8_specialization_one`,
  `Papers.arxiv_2403_19693.remark8_specialization_nat`: reduction of the real-exponent
  two-sided bounds at `q₁ = q₂ = 1` and `q₁ = q₂ = n` (`n ≥ 2`) to the integer-exponent
  families.
* `Papers.arxiv_2403_19693.theorem_1_0`, `Papers.arxiv_2403_19693.theorem_1_0_sinc`,
  `Papers.arxiv_2403_19693.theorem_1_0_eq_iff`: Jordan's classical inequality on `(0, π / 2]`
  and its equality characterization.
* `Papers.arxiv_2403_19693.theorem_1_1`, `Papers.arxiv_2403_19693.theorem_1_1_sinc`,
  `Papers.arxiv_2403_19693.theorem_1_2`, `Papers.arxiv_2403_19693.theorem_1_2_sinc`,
  `Papers.arxiv_2403_19693.theorem_1_3`, `Papers.arxiv_2403_19693.theorem_1_3_sinc`,
  `Papers.arxiv_2403_19693.theorem_1_4`, `Papers.arxiv_2403_19693.theorem_1_4_sinc`,
  `Papers.arxiv_2403_19693.theorem_1_5_part_1`,
  `Papers.arxiv_2403_19693.theorem_1_5_part_1_sinc`,
  `Papers.arxiv_2403_19693.theorem_1_5_part_2`,
  `Papers.arxiv_2403_19693.theorem_1_5_part_2_sinc`: polynomial Jordan-type refinements of
  Qi–Guo, Qi, Deng, Jiang–Yun, and Li–Li on `(0, π / 2]`.

## Source correspondence

* `arXiv.TeX`:
  - Theorem 1 (`\label{Theorem_1_0}`, lines 110–122):
    `theorem_1_0`, `theorem_1_0_sinc`, `theorem_1_0_eq_iff`, `theorem_1_0_sinc_eq_iff`.
  - Theorem 2 (`\label{Theorem_1_1}`, lines 130–141):
    `theorem_1_1`, `theorem_1_1_sinc`.
  - Theorem 3 (`\label{Theorem_1_2}`, lines 146–157):
    `theorem_1_2`, `theorem_1_2_sinc`.
  - Theorem 4 (`\label{Theorem_1_3}`, lines 162–173):
    `theorem_1_3`, `theorem_1_3_sinc`.
  - Theorem 5 (`\label{Theorem_1_4}`, lines 178–189):
    `theorem_1_4`, `theorem_1_4_sinc`.
  - Theorem 6 (`\label{Theorem_1_5}`,
    lines 194–217): `theorem_1_5_part_1`, `theorem_1_5_part_1_sinc`, `theorem_1_5_part_2`,
    `theorem_1_5_part_2_sinc`.
  - Statement 3 (`\label{equation_main_result_1}`,
    lines 1063–1091): `statement3_part_i`, `statement3_part_i_sinc`, `statement3_part_ii`,
    `statement3_part_ii_sinc`.
  - Remark 7 (lines 1093–1095): `remark7_lower_eq_iff_first`, `remark7_upper_eq_iff_first`,
    `remark7_lower_eq_iff_second`, `remark7_upper_eq_iff_second`, `remark7_eq_iff_first`,
    `remark7_eq_iff_second`.
  - Remark 8 (lines 1097–1099): `remark8_specialization_one`, `remark8_specialization_nat`.

## Formalization Notes

None.
-/

public section

open Set

namespace Papers.arxiv_2403_19693

/-! ### Private Interior Strict-Inequality Bridges -/

private lemma lowerA_lt_sinc_of_mem_Ioo {x q₂ : ℝ} (hx : x ∈ Ioo 0 (Real.pi / 2))
    (hq₂ : q₂ ∈ Ioc 0 (2 / (Real.pi - 2))) :
    2 / Real.pi + (Real.pi - 2) / Real.pi ^ (q₂ + 1) * (Real.pi ^ q₂ - (2 * x) ^ q₂) <
      Real.sinc x := by
  have hq₂' : q₂ ∈ Ioc 0 q1A := by rwa [q1A_def]
  have h := statementA_part_i_sinc hq₂' hx
  simp only [coeffA_apply] at h
  exact h.1.trans_lt h.2

private lemma sinc_lt_upperB_of_mem_Ioo {x q₁ : ℝ} (hx : x ∈ Ioo 0 (Real.pi / 2))
    (hq₁ : q₁ ∈ Ioc 0 (Real.pi ^ 2 / 4 - 1)) :
    Real.sinc x <
      2 / Real.pi + 2 / (q₁ * Real.pi ^ (q₁ + 1)) * (Real.pi ^ q₁ - (2 * x) ^ q₁) := by
  have hq₁' : q₁ ∈ Ioc 0 q1B := by rwa [q1B_def]
  have h := statementB_part_i hq₁' hx
  simp only [coeffB_apply] at h
  exact h.1.trans_le h.2

private lemma lowerB_lt_sinc_of_mem_Ioo {x q₁ : ℝ} (hx : x ∈ Ioo 0 (Real.pi / 2))
    (hq₁ : q₁ ∈ Ici (2 / (Real.pi - 2))) :
    2 / Real.pi + 2 / (q₁ * Real.pi ^ (q₁ + 1)) * (Real.pi ^ q₁ - (2 * x) ^ q₁) <
      Real.sinc x := by
  have hq₁' : q₁ ∈ Ici q2B := by rwa [q2B_def]
  have h := statementB_part_iii hq₁' hx
  simp only [coeffB_apply] at h
  exact h.1.trans_lt h.2

private lemma sinc_lt_upperA_of_mem_Ioo {x q₂ : ℝ} (hx : x ∈ Ioo 0 (Real.pi / 2))
    (hq₂ : q₂ ∈ Ici (2 : ℝ)) :
    Real.sinc x <
      2 / Real.pi + (Real.pi - 2) / Real.pi ^ (q₂ + 1) * (Real.pi ^ q₂ - (2 * x) ^ q₂) := by
  have hq₂' : q₂ ∈ Ici q2A := by rwa [q2A_def]
  have h := statementA_part_iii_sinc hq₂' hx
  simp only [coeffA_apply] at h
  exact h.2.trans_lt' h.1

private lemma endpoint_eval_pi_div_two (c q : ℝ) :
    2 / Real.pi + c * (Real.pi ^ q - (2 * (Real.pi / 2)) ^ q) = 2 / Real.pi := by
  rw [show 2 * (Real.pi / 2) = Real.pi by ring, sub_self, mul_zero, add_zero]

/-! ### Two-Sided Real-Exponent Jordan-Type Inequalities -/

/-- Two-sided Jordan-type inequality for `Real.sinc x` on `x ∈ (0, π / 2]` when
`q₁ ∈ (0, π ^ 2 / 4 - 1]` and `q₂ ∈ (0, 2 / (π - 2)]`. -/
theorem statement3_part_i_sinc {x q₁ q₂ : ℝ} (hx : x ∈ Ioc 0 (Real.pi / 2))
    (hq₁ : q₁ ∈ Ioc 0 (Real.pi ^ 2 / 4 - 1)) (hq₂ : q₂ ∈ Ioc 0 (2 / (Real.pi - 2))) :
    2 / Real.pi + (Real.pi - 2) / Real.pi ^ (q₂ + 1) * (Real.pi ^ q₂ - (2 * x) ^ q₂) ≤
        Real.sinc x ∧
      Real.sinc x ≤
        2 / Real.pi + 2 / (q₁ * Real.pi ^ (q₁ + 1)) * (Real.pi ^ q₁ - (2 * x) ^ q₁) := by
  rcases hx.2.eq_or_lt with rfl | hlt
  · rw [Real.sinc_pi_div_two, endpoint_eval_pi_div_two, endpoint_eval_pi_div_two]
    exact ⟨le_rfl, le_rfl⟩
  · exact ⟨(lowerA_lt_sinc_of_mem_Ioo ⟨hx.1, hlt⟩ hq₂).le,
      (sinc_lt_upperB_of_mem_Ioo ⟨hx.1, hlt⟩ hq₁).le⟩

/-- Two-sided Jordan-type inequality for `sin x / x` on `x ∈ (0, π / 2]` when
`q₁ ∈ (0, π ^ 2 / 4 - 1]` and `q₂ ∈ (0, 2 / (π - 2)]`. -/
theorem statement3_part_i {x q₁ q₂ : ℝ} (hx : x ∈ Ioc 0 (Real.pi / 2))
    (hq₁ : q₁ ∈ Ioc 0 (Real.pi ^ 2 / 4 - 1)) (hq₂ : q₂ ∈ Ioc 0 (2 / (Real.pi - 2))) :
    2 / Real.pi + (Real.pi - 2) / Real.pi ^ (q₂ + 1) * (Real.pi ^ q₂ - (2 * x) ^ q₂) ≤
        Real.sin x / x ∧
      Real.sin x / x ≤
        2 / Real.pi + 2 / (q₁ * Real.pi ^ (q₁ + 1)) * (Real.pi ^ q₁ - (2 * x) ^ q₁) := by
  simpa only [Real.sinc_of_ne_zero hx.1.ne'] using statement3_part_i_sinc hx hq₁ hq₂

/-- Two-sided Jordan-type inequality for `Real.sinc x` on `x ∈ (0, π / 2]` when
`q₁ ∈ [2 / (π - 2), ∞)` and `q₂ ∈ [2, ∞)`. -/
theorem statement3_part_ii_sinc {x q₁ q₂ : ℝ} (hx : x ∈ Ioc 0 (Real.pi / 2))
    (hq₁ : q₁ ∈ Ici (2 / (Real.pi - 2))) (hq₂ : q₂ ∈ Ici (2 : ℝ)) :
    2 / Real.pi + 2 / (q₁ * Real.pi ^ (q₁ + 1)) * (Real.pi ^ q₁ - (2 * x) ^ q₁) ≤
        Real.sinc x ∧
      Real.sinc x ≤
        2 / Real.pi + (Real.pi - 2) / Real.pi ^ (q₂ + 1) * (Real.pi ^ q₂ - (2 * x) ^ q₂) := by
  rcases hx.2.eq_or_lt with rfl | hlt
  · rw [Real.sinc_pi_div_two, endpoint_eval_pi_div_two, endpoint_eval_pi_div_two]
    exact ⟨le_rfl, le_rfl⟩
  · exact ⟨(lowerB_lt_sinc_of_mem_Ioo ⟨hx.1, hlt⟩ hq₁).le,
      (sinc_lt_upperA_of_mem_Ioo ⟨hx.1, hlt⟩ hq₂).le⟩

/-- Two-sided Jordan-type inequality for `sin x / x` on `x ∈ (0, π / 2]` when
`q₁ ∈ [2 / (π - 2), ∞)` and `q₂ ∈ [2, ∞)`. -/
theorem statement3_part_ii {x q₁ q₂ : ℝ} (hx : x ∈ Ioc 0 (Real.pi / 2))
    (hq₁ : q₁ ∈ Ici (2 / (Real.pi - 2))) (hq₂ : q₂ ∈ Ici (2 : ℝ)) :
    2 / Real.pi + 2 / (q₁ * Real.pi ^ (q₁ + 1)) * (Real.pi ^ q₁ - (2 * x) ^ q₁) ≤
        Real.sin x / x ∧
      Real.sin x / x ≤
        2 / Real.pi + (Real.pi - 2) / Real.pi ^ (q₂ + 1) * (Real.pi ^ q₂ - (2 * x) ^ q₂) := by
  simpa only [Real.sinc_of_ne_zero hx.1.ne'] using statement3_part_ii_sinc hx hq₁ hq₂

/-! ### Endpoint Equality Characterization on `(0, π / 2]` -/

/-- On `x ∈ (0, π / 2]` with `q₂ ∈ (0, 2 / (π - 2)]`, equality holds in the lower bound
`2 / π + (π - 2) / π ^ (q₂ + 1) * (π ^ q₂ - (2 * x) ^ q₂) ≤ sin x / x` if and only if
`x = π / 2`. -/
theorem remark7_lower_eq_iff_first {x q₂ : ℝ} (hx : x ∈ Ioc 0 (Real.pi / 2))
    (hq₂ : q₂ ∈ Ioc 0 (2 / (Real.pi - 2))) :
    2 / Real.pi + (Real.pi - 2) / Real.pi ^ (q₂ + 1) * (Real.pi ^ q₂ - (2 * x) ^ q₂) =
        Real.sin x / x ↔
      x = Real.pi / 2 := by
  rw [← Real.sinc_of_ne_zero hx.1.ne']
  refine ⟨fun heq ↦ ?_, ?_⟩
  · rcases hx.2.eq_or_lt with rfl | hlt
    · rfl
    · exact ((lowerA_lt_sinc_of_mem_Ioo ⟨hx.1, hlt⟩ hq₂).ne heq).elim
  · rintro rfl
    rw [Real.sinc_pi_div_two, endpoint_eval_pi_div_two]

/-- On `x ∈ (0, π / 2]` with `q₁ ∈ (0, π ^ 2 / 4 - 1]`, equality holds in the upper bound
`sin x / x ≤ 2 / π + 2 / (q₁ * π ^ (q₁ + 1)) * (π ^ q₁ - (2 * x) ^ q₁)` if and only if
`x = π / 2`. -/
theorem remark7_upper_eq_iff_first {x q₁ : ℝ} (hx : x ∈ Ioc 0 (Real.pi / 2))
    (hq₁ : q₁ ∈ Ioc 0 (Real.pi ^ 2 / 4 - 1)) :
    Real.sin x / x =
        2 / Real.pi + 2 / (q₁ * Real.pi ^ (q₁ + 1)) * (Real.pi ^ q₁ - (2 * x) ^ q₁) ↔
      x = Real.pi / 2 := by
  rw [← Real.sinc_of_ne_zero hx.1.ne']
  refine ⟨fun heq ↦ ?_, ?_⟩
  · rcases hx.2.eq_or_lt with rfl | hlt
    · rfl
    · exact ((sinc_lt_upperB_of_mem_Ioo ⟨hx.1, hlt⟩ hq₁).ne heq).elim
  · rintro rfl
    rw [Real.sinc_pi_div_two, endpoint_eval_pi_div_two]

/-- Combined equality characterization on `x ∈ (0, π / 2]` for both sides of the small-exponent
two-sided Jordan-type inequality (`q₁ ∈ (0, π ^ 2 / 4 - 1]`, `q₂ ∈ (0, 2 / (π - 2)]`). -/
theorem remark7_eq_iff_first {x q₁ q₂ : ℝ} (hx : x ∈ Ioc 0 (Real.pi / 2))
    (hq₁ : q₁ ∈ Ioc 0 (Real.pi ^ 2 / 4 - 1)) (hq₂ : q₂ ∈ Ioc 0 (2 / (Real.pi - 2))) :
    (2 / Real.pi + (Real.pi - 2) / Real.pi ^ (q₂ + 1) * (Real.pi ^ q₂ - (2 * x) ^ q₂) =
        Real.sin x / x ↔ x = Real.pi / 2) ∧
      (Real.sin x / x =
          2 / Real.pi + 2 / (q₁ * Real.pi ^ (q₁ + 1)) * (Real.pi ^ q₁ - (2 * x) ^ q₁) ↔
        x = Real.pi / 2) :=
  ⟨remark7_lower_eq_iff_first hx hq₂, remark7_upper_eq_iff_first hx hq₁⟩

/-- On `x ∈ (0, π / 2]` with `q₁ ∈ [2 / (π - 2), ∞)`, equality holds in the lower bound
`2 / π + 2 / (q₁ * π ^ (q₁ + 1)) * (π ^ q₁ - (2 * x) ^ q₁) ≤ sin x / x` if and only if
`x = π / 2`. -/
theorem remark7_lower_eq_iff_second {x q₁ : ℝ} (hx : x ∈ Ioc 0 (Real.pi / 2))
    (hq₁ : q₁ ∈ Ici (2 / (Real.pi - 2))) :
    2 / Real.pi + 2 / (q₁ * Real.pi ^ (q₁ + 1)) * (Real.pi ^ q₁ - (2 * x) ^ q₁) =
        Real.sin x / x ↔
      x = Real.pi / 2 := by
  rw [← Real.sinc_of_ne_zero hx.1.ne']
  refine ⟨fun heq ↦ ?_, ?_⟩
  · rcases hx.2.eq_or_lt with rfl | hlt
    · rfl
    · exact ((lowerB_lt_sinc_of_mem_Ioo ⟨hx.1, hlt⟩ hq₁).ne heq).elim
  · rintro rfl
    rw [Real.sinc_pi_div_two, endpoint_eval_pi_div_two]

/-- On `x ∈ (0, π / 2]` with `q₂ ∈ [2, ∞)`, equality holds in the upper bound
`sin x / x ≤ 2 / π + (π - 2) / π ^ (q₂ + 1) * (π ^ q₂ - (2 * x) ^ q₂)` if and only if
`x = π / 2`. -/
theorem remark7_upper_eq_iff_second {x q₂ : ℝ} (hx : x ∈ Ioc 0 (Real.pi / 2))
    (hq₂ : q₂ ∈ Ici (2 : ℝ)) :
    Real.sin x / x =
        2 / Real.pi + (Real.pi - 2) / Real.pi ^ (q₂ + 1) * (Real.pi ^ q₂ - (2 * x) ^ q₂) ↔
      x = Real.pi / 2 := by
  rw [← Real.sinc_of_ne_zero hx.1.ne']
  refine ⟨fun heq ↦ ?_, ?_⟩
  · rcases hx.2.eq_or_lt with rfl | hlt
    · rfl
    · exact ((sinc_lt_upperA_of_mem_Ioo ⟨hx.1, hlt⟩ hq₂).ne heq).elim
  · rintro rfl
    rw [Real.sinc_pi_div_two, endpoint_eval_pi_div_two]

/-- Combined equality characterization on `x ∈ (0, π / 2]` for both sides of the large-exponent
two-sided Jordan-type inequality (`q₁ ∈ [2 / (π - 2), ∞)`, `q₂ ∈ [2, ∞)`). -/
theorem remark7_eq_iff_second {x q₁ q₂ : ℝ} (hx : x ∈ Ioc 0 (Real.pi / 2))
    (hq₁ : q₁ ∈ Ici (2 / (Real.pi - 2))) (hq₂ : q₂ ∈ Ici (2 : ℝ)) :
    (2 / Real.pi + 2 / (q₁ * Real.pi ^ (q₁ + 1)) * (Real.pi ^ q₁ - (2 * x) ^ q₁) =
        Real.sin x / x ↔ x = Real.pi / 2) ∧
      (Real.sin x / x =
          2 / Real.pi + (Real.pi - 2) / Real.pi ^ (q₂ + 1) * (Real.pi ^ q₂ - (2 * x) ^ q₂) ↔
        x = Real.pi / 2) :=
  ⟨remark7_lower_eq_iff_second hx hq₁, remark7_upper_eq_iff_second hx hq₂⟩

/-! ### Integer-Exponent Specializations -/

/-- Substituting `q₁ = q₂ = 1` in the small-exponent two-sided real inequality (`1` lies in both
`(0, π ^ 2 / 4 - 1]` and `(0, 2 / (π - 2)]`) recovers the linear two-sided Jordan-type
inequality on `x ∈ (0, π / 2]`. -/
theorem remark8_specialization_one {x : ℝ} (hx : x ∈ Ioc 0 (Real.pi / 2)) :
    (1 : ℝ) ∈ Ioc 0 (Real.pi ^ 2 / 4 - 1) ∧
      (1 : ℝ) ∈ Ioc 0 (2 / (Real.pi - 2)) ∧
      2 / Real.pi + (Real.pi - 2) / Real.pi ^ 2 * (Real.pi - 2 * x) ≤ Real.sin x / x ∧
      Real.sin x / x ≤ 2 / Real.pi + 2 / Real.pi ^ 2 * (Real.pi - 2 * x) := by
  have h1_q1 : (1 : ℝ) ∈ Ioc 0 (Real.pi ^ 2 / 4 - 1) :=
    ⟨zero_lt_one, one_lt_pi_sq_div_four_sub_one.le⟩
  have h1_q2 : (1 : ℝ) ∈ Ioc 0 (2 / (Real.pi - 2)) :=
    ⟨zero_lt_one, (lt_trans (by norm_num) two_div_pi_sub_two_gt).le⟩
  obtain ⟨hlo, hhi⟩ := statement3_part_i hx h1_q1 h1_q2
  have hpi2 : Real.pi ^ ((1 : ℝ) + 1) = Real.pi ^ 2 := by
    rw [show (1 : ℝ) + 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hpi2, Real.rpow_one, Real.rpow_one] at hlo
  rw [hpi2, one_mul, Real.rpow_one, Real.rpow_one] at hhi
  exact ⟨h1_q1, h1_q2, hlo, hhi⟩

/-- Substituting `q₁ = q₂ = (n : ℝ)` for any natural number `n ≥ 2` in the large-exponent
two-sided real inequality (`(n : ℝ)` lies in both `[2 / (π - 2), ∞)` and `[2, ∞)`) recovers the
degree-`n` polynomial Jordan-type inequality on `x ∈ (0, π / 2]`. -/
theorem remark8_specialization_nat {x : ℝ} {n : ℕ} (hx : x ∈ Ioc 0 (Real.pi / 2))
    (hn : 2 ≤ n) :
    (n : ℝ) ∈ Ici (2 / (Real.pi - 2)) ∧
      (n : ℝ) ∈ Ici (2 : ℝ) ∧
      2 / Real.pi + 2 / ((n : ℝ) * Real.pi ^ (n + 1)) * (Real.pi ^ n - (2 * x) ^ n) ≤
        Real.sin x / x ∧
      Real.sin x / x ≤
        2 / Real.pi + (Real.pi - 2) / Real.pi ^ (n + 1) * (Real.pi ^ n - (2 * x) ^ n) := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_q1 : (n : ℝ) ∈ Ici (2 / (Real.pi - 2)) := two_div_pi_sub_two_lt_two.le.trans hn2
  have hn_q2 : (n : ℝ) ∈ Ici (2 : ℝ) := hn2
  obtain ⟨hlo, hhi⟩ := statement3_part_ii hx hn_q1 hn_q2
  have hpi_n1 : Real.pi ^ ((n : ℝ) + 1) = Real.pi ^ (n + 1) := by
    rw [← Nat.cast_add_one, Real.rpow_natCast]
  rw [hpi_n1, Real.rpow_natCast, Real.rpow_natCast] at hlo hhi
  exact ⟨hn_q1, hn_q2, hlo, hhi⟩

/-! ### Classical Jordan Inequality and Polynomial Refinements -/

/-- Jordan's inequality for `Real.sinc x` on `x ∈ (0, π / 2]`:
`2 / π ≤ Real.sinc x` and `Real.sinc x < 1`. -/
theorem theorem_1_0_sinc {x : ℝ} (hx : x ∈ Ioc 0 (Real.pi / 2)) :
    2 / Real.pi ≤ Real.sinc x ∧ Real.sinc x < 1 := by
  have hpi_le : Real.pi / 2 ≤ Real.pi := (half_lt_self Real.pi_pos).le
  have hx_mem : x ∈ Icc 0 Real.pi := ⟨hx.1.le, hx.2.trans hpi_le⟩
  refine ⟨?_, ?_⟩
  · rw [← Real.sinc_pi_div_two]
    exact Real.antitoneOn_sinc_Icc hx_mem ⟨Real.pi_div_two_pos.le, hpi_le⟩ hx.2
  · rw [← Real.sinc_zero]
    exact Real.strictAntiOn_sinc_Icc (left_mem_Icc.mpr Real.pi_pos.le) hx_mem hx.1

/-- Jordan's inequality for `sin x / x` on `x ∈ (0, π / 2]`:
`2 / π ≤ sin x / x` and `sin x / x < 1`. -/
theorem theorem_1_0 {x : ℝ} (hx : x ∈ Ioc 0 (Real.pi / 2)) :
    2 / Real.pi ≤ Real.sin x / x ∧ Real.sin x / x < 1 := by
  simpa only [Real.sinc_of_ne_zero hx.1.ne'] using theorem_1_0_sinc hx

/-- Equality characterization in Jordan's inequality for `Real.sinc x` on `x ∈ (0, π / 2]`:
`Real.sinc x = 2 / π` if and only if `x = π / 2`. -/
theorem theorem_1_0_sinc_eq_iff {x : ℝ} (hx : x ∈ Ioc 0 (Real.pi / 2)) :
    Real.sinc x = 2 / Real.pi ↔ x = Real.pi / 2 := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · rcases hx.2.eq_or_lt with rfl | hlt
    · rfl
    · have hpi_le : Real.pi / 2 ≤ Real.pi := (half_lt_self Real.pi_pos).le
      have hgt := Real.strictAntiOn_sinc_Icc ⟨hx.1.le, hx.2.trans hpi_le⟩
        ⟨Real.pi_div_two_pos.le, hpi_le⟩ hlt
      rw [Real.sinc_pi_div_two] at hgt
      exact (hgt.ne' heq).elim
  · rintro rfl
    exact Real.sinc_pi_div_two

/-- Equality characterization in Jordan's inequality for `sin x / x` on `x ∈ (0, π / 2]`:
`sin x / x = 2 / π` if and only if `x = π / 2`. -/
theorem theorem_1_0_eq_iff {x : ℝ} (hx : x ∈ Ioc 0 (Real.pi / 2)) :
    Real.sin x / x = 2 / Real.pi ↔ x = Real.pi / 2 := by
  simpa only [Real.sinc_of_ne_zero hx.1.ne'] using theorem_1_0_sinc_eq_iff hx

/-- Linear two-sided refinement of Jordan's inequality (Li–Li, first branch) on `x ∈ (0, π / 2]`.
-/
theorem theorem_1_5_part_1 {x : ℝ} (hx : x ∈ Ioc 0 (Real.pi / 2)) :
    2 / Real.pi + (Real.pi - 2) / Real.pi ^ 2 * (Real.pi - 2 * x) ≤ Real.sin x / x ∧
      Real.sin x / x ≤ 2 / Real.pi + 2 / Real.pi ^ 2 * (Real.pi - 2 * x) :=
  (remark8_specialization_one hx).2.2

/-- Linear two-sided refinement of Jordan's inequality for `Real.sinc x` on `x ∈ (0, π / 2]`. -/
theorem theorem_1_5_part_1_sinc {x : ℝ} (hx : x ∈ Ioc 0 (Real.pi / 2)) :
    2 / Real.pi + (Real.pi - 2) / Real.pi ^ 2 * (Real.pi - 2 * x) ≤ Real.sinc x ∧
      Real.sinc x ≤ 2 / Real.pi + 2 / Real.pi ^ 2 * (Real.pi - 2 * x) := by
  simpa only [← Real.sinc_of_ne_zero hx.1.ne'] using theorem_1_5_part_1 hx

/-- Degree-`n` polynomial two-sided refinement of Jordan's inequality (Li–Li, `n ≥ 2`) for
`sin x / x` on `x ∈ (0, π / 2]`. -/
theorem theorem_1_5_part_2 {x : ℝ} {n : ℕ} (hx : x ∈ Ioc 0 (Real.pi / 2)) (hn : 2 ≤ n) :
    2 / Real.pi + 2 / ((n : ℝ) * Real.pi ^ (n + 1)) * (Real.pi ^ n - (2 * x) ^ n) ≤
        Real.sin x / x ∧
      Real.sin x / x ≤
        2 / Real.pi + (Real.pi - 2) / Real.pi ^ (n + 1) * (Real.pi ^ n - (2 * x) ^ n) :=
  (remark8_specialization_nat hx hn).2.2

/-- Degree-`n` polynomial two-sided refinement of Jordan's inequality (`n ≥ 2`) for `Real.sinc x`
on `x ∈ (0, π / 2]`. -/
theorem theorem_1_5_part_2_sinc {x : ℝ} {n : ℕ} (hx : x ∈ Ioc 0 (Real.pi / 2)) (hn : 2 ≤ n) :
    2 / Real.pi + 2 / ((n : ℝ) * Real.pi ^ (n + 1)) * (Real.pi ^ n - (2 * x) ^ n) ≤
        Real.sinc x ∧
      Real.sinc x ≤
        2 / Real.pi + (Real.pi - 2) / Real.pi ^ (n + 1) * (Real.pi ^ n - (2 * x) ^ n) := by
  simpa only [← Real.sinc_of_ne_zero hx.1.ne'] using theorem_1_5_part_2 hx hn

/-- Linear two-sided refinement of Jordan's inequality (Qi–Guo) for `sin x / x` on
`x ∈ (0, π / 2]`. -/
theorem theorem_1_1 {x : ℝ} (hx : x ∈ Ioc 0 (Real.pi / 2)) :
    2 / Real.pi + (Real.pi - 2) / Real.pi ^ 2 * (Real.pi - 2 * x) ≤ Real.sin x / x ∧
      Real.sin x / x ≤ 2 / Real.pi + 2 / Real.pi ^ 2 * (Real.pi - 2 * x) :=
  theorem_1_5_part_1 hx

/-- Linear two-sided refinement of Jordan's inequality (Qi–Guo) for `Real.sinc x` on
`x ∈ (0, π / 2]`. -/
theorem theorem_1_1_sinc {x : ℝ} (hx : x ∈ Ioc 0 (Real.pi / 2)) :
    2 / Real.pi + (Real.pi - 2) / Real.pi ^ 2 * (Real.pi - 2 * x) ≤ Real.sinc x ∧
      Real.sinc x ≤ 2 / Real.pi + 2 / Real.pi ^ 2 * (Real.pi - 2 * x) :=
  theorem_1_5_part_1_sinc hx

/-- Quadratic two-sided refinement of Jordan's inequality (Qi) for `sin x / x` on
`x ∈ (0, π / 2]`. -/
theorem theorem_1_2 {x : ℝ} (hx : x ∈ Ioc 0 (Real.pi / 2)) :
    2 / Real.pi + 1 / Real.pi ^ 3 * (Real.pi ^ 2 - 4 * x ^ 2) ≤ Real.sin x / x ∧
      Real.sin x / x ≤ 2 / Real.pi + (Real.pi - 2) / Real.pi ^ 3 * (Real.pi ^ 2 - 4 * x ^ 2) := by
  obtain ⟨hlo, hhi⟩ := theorem_1_5_part_2 (n := 2) hx le_rfl
  refine ⟨le_trans (by ring_nf; exact le_rfl) hlo, hhi.trans (by ring_nf; exact le_rfl)⟩

/-- Quadratic two-sided refinement of Jordan's inequality (Qi) for `Real.sinc x` on
`x ∈ (0, π / 2]`. -/
theorem theorem_1_2_sinc {x : ℝ} (hx : x ∈ Ioc 0 (Real.pi / 2)) :
    2 / Real.pi + 1 / Real.pi ^ 3 * (Real.pi ^ 2 - 4 * x ^ 2) ≤ Real.sinc x ∧
      Real.sinc x ≤ 2 / Real.pi + (Real.pi - 2) / Real.pi ^ 3 * (Real.pi ^ 2 - 4 * x ^ 2) := by
  simpa only [← Real.sinc_of_ne_zero hx.1.ne'] using theorem_1_2 hx

/-- Cubic two-sided refinement of Jordan's inequality (Deng) for `sin x / x` on
`x ∈ (0, π / 2]`. -/
theorem theorem_1_3 {x : ℝ} (hx : x ∈ Ioc 0 (Real.pi / 2)) :
    2 / Real.pi + 2 / (3 * Real.pi ^ 4) * (Real.pi ^ 3 - 8 * x ^ 3) ≤ Real.sin x / x ∧
      Real.sin x / x ≤ 2 / Real.pi + (Real.pi - 2) / Real.pi ^ 4 * (Real.pi ^ 3 - 8 * x ^ 3) := by
  obtain ⟨hlo, hhi⟩ := theorem_1_5_part_2 (n := 3) hx (by omega)
  refine ⟨le_trans (by push_cast; ring_nf; exact le_rfl) hlo,
    hhi.trans (by ring_nf; exact le_rfl)⟩

/-- Cubic two-sided refinement of Jordan's inequality (Deng) for `Real.sinc x` on
`x ∈ (0, π / 2]`. -/
theorem theorem_1_3_sinc {x : ℝ} (hx : x ∈ Ioc 0 (Real.pi / 2)) :
    2 / Real.pi + 2 / (3 * Real.pi ^ 4) * (Real.pi ^ 3 - 8 * x ^ 3) ≤ Real.sinc x ∧
      Real.sinc x ≤ 2 / Real.pi + (Real.pi - 2) / Real.pi ^ 4 * (Real.pi ^ 3 - 8 * x ^ 3) := by
  simpa only [← Real.sinc_of_ne_zero hx.1.ne'] using theorem_1_3 hx

/-- Quartic two-sided refinement of Jordan's inequality (Jiang–Yun) for `sin x / x` on
`x ∈ (0, π / 2]`. -/
theorem theorem_1_4 {x : ℝ} (hx : x ∈ Ioc 0 (Real.pi / 2)) :
    2 / Real.pi + 1 / (2 * Real.pi ^ 5) * (Real.pi ^ 4 - 16 * x ^ 4) ≤ Real.sin x / x ∧
      Real.sin x / x ≤
        2 / Real.pi + (Real.pi - 2) / Real.pi ^ 5 * (Real.pi ^ 4 - 16 * x ^ 4) := by
  obtain ⟨hlo, hhi⟩ := theorem_1_5_part_2 (n := 4) hx (by omega)
  refine ⟨le_trans (by push_cast; ring_nf; exact le_rfl) hlo,
    hhi.trans (by ring_nf; exact le_rfl)⟩

/-- Quartic two-sided refinement of Jordan's inequality (Jiang–Yun) for `Real.sinc x` on
`x ∈ (0, π / 2]`. -/
theorem theorem_1_4_sinc {x : ℝ} (hx : x ∈ Ioc 0 (Real.pi / 2)) :
    2 / Real.pi + 1 / (2 * Real.pi ^ 5) * (Real.pi ^ 4 - 16 * x ^ 4) ≤ Real.sinc x ∧
      Real.sinc x ≤ 2 / Real.pi + (Real.pi - 2) / Real.pi ^ 5 * (Real.pi ^ 4 - 16 * x ^ 4) := by
  simpa only [← Real.sinc_of_ne_zero hx.1.ne'] using theorem_1_4 hx

end Papers.arxiv_2403_19693
