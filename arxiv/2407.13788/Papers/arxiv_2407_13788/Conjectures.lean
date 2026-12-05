module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Berkovich, Aritram Dhar, "New
   Borwein-type conjectures", arXiv:2407.13788, https://arxiv.org/abs/2407.13788, DOI:
   https://doi.org/10.1080/10586458.2025.2471935. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.QSeries.BorweinPoly
public import PaperLib.NumberTheory.QSeries.BorweinConjectures
public import Papers.arxiv_2407_13788.Maple65Checks

/-!
# Borwein-Type Conjectures Modulo 3 and Modulo 5

Formalization of the Borwein-type sign-pattern conjectures, product-form bridges, Andrews
recurrences, and kernel-verified `n = 65` checks from Alexander Berkovich and Aritram Dhar,
*New Borwein-type conjectures* (`arXiv:2407.13788`, *Experimental Mathematics*, 2025, DOI
`10.1080/10586458.2025.2471935`; `main.tex`), reusing
`QSeries.borweinPoly`, `Polynomial.HasNonnegCoeffs`, `Polynomial.multisect`,
`Polynomial.signedMultisect`, and the open-conjecture and preprint-hypothesis predicates from
`PaperLib.NumberTheory.QSeries` under standard Lean axioms only.

## Main declarations

* **Section 1 theorems, bridges, and Andrews recurrences**:
  * `Papers.«arxiv-2407.13788».FirstBorweinHypothesis`,
    `Papers.«arxiv-2407.13788».firstBorweinHypothesis_iff_prod`,
    `Papers.«arxiv-2407.13788».firstBorwein_prod`,
    `Papers.«arxiv-2407.13788».firstBorwein_prod_unique`,
    `Papers.«arxiv-2407.13788».firstBorwein_prod_of_le_three`: First Borwein statement
    (proved analytically by C. Wang, *Adv. Math.* **394** (2022), 108028), product-form
    equivalence and unique decomposition conditional on `FirstBorweinHypothesis`, and
    unconditional verification for `n ≤ 3` under standard Lean axioms.
  * `Papers.«arxiv-2407.13788».wangKrattenthalerSecondBorweinHypothesis_iff_prod`,
    `Papers.«arxiv-2407.13788».thirdBorweinConjecture_iff_prod`,
    `Papers.«arxiv-2407.13788».cubicBorweinConjecture_iff_prod`,
    `Papers.«arxiv-2407.13788».wangKrattenthalerCubicZeroMultisectHypothesis_iff_prod`: explicit
    product-form equivalences for the Second, Third, and Cubic Borwein statements.
  * `Papers.«arxiv-2407.13788».andrews_recurrence_A`,
    `Papers.«arxiv-2407.13788».andrews_recurrence_B`,
    `Papers.«arxiv-2407.13788».andrews_recurrence_C`: Andrews's three-term recurrences indexed by
    `n ≥ 1`.
  * `Papers.«arxiv-2407.13788».borweinPoly_eq_qPochhammer_div`,
    `Papers.«arxiv-2407.13788».borweinPoly_seven_as_sum`,
    `Papers.«arxiv-2407.13788».modSevenBorweinConjecture_iff_repaired`: rational-function
    quotient identity, degree-`21 * n ^ 2` sum expansion for `borweinPoly ℤ n 7`, and repaired
    `n ≥ 4` modulus-`7` conjecture bridge.
* **Modulo-`3` higher-power sign-pattern conjecture**:
  * `Papers.«arxiv-2407.13788».borweinPoly_three_pow_as_sum`: degree-`3 * i * n ^ 2` sum
    expansion for `(borweinPoly ℤ n 3) ^ i`.
  * `Papers.«arxiv-2407.13788».modThreeLimitLo` (with `modThreeLimitLo_def` and `@[simp]` values at
    `4, 5, 6, 7, 8`), `Papers.«arxiv-2407.13788».HasLimitInIcc` (with `hasLimitInIcc_def`,
    `hasLimitInIcc_iff`).
  * `Papers.«arxiv-2407.13788».Conjecture21At`, `Papers.«arxiv-2407.13788».Conjecture21For`,
    `Papers.«arxiv-2407.13788».Conjecture21`, with `_def`, `_iff`, `Conjecture21.for_mem`,
    `Conjecture21For.at`, `Conjecture21For.coeff_three_mul_nonneg`,
    `Conjecture21For.exists_threshold_limit`.
  * `Papers.«arxiv-2407.13788».Conjecture21Maple65`,
    `Papers.«arxiv-2407.13788».conjecture21Maple65`,
    `Papers.«arxiv-2407.13788».conjecture21At_four_65`: predicate and unconditional kernel-verified
    proofs of the `n = 65, i = 4` Maple check under standard Lean axioms.
* **Modulo-`5` higher-power sign-pattern conjecture and remark**:
  * `Papers.«arxiv-2407.13788».borweinPoly_five_pow_as_sum`: degree-`10 * i * n ^ 2` sum
    expansion for `(borweinPoly ℤ n 5) ^ i`.
  * `Papers.«arxiv-2407.13788».modFiveAlphaLimitLo`,
    `Papers.«arxiv-2407.13788».modFiveBetaLimitLo` (with `_def` and `@[simp]` values at `2, 3`).
  * `Papers.«arxiv-2407.13788».Conjecture22At`, `Papers.«arxiv-2407.13788».Conjecture22For`,
    `Papers.«arxiv-2407.13788».Conjecture22`, with `_def`, `_iff`, `Conjecture22.for_mem`,
    `Conjecture22For.at`, `Conjecture22For.coeff_five_mul_nonneg`,
    `Papers.«arxiv-2407.13788».Conjecture22Maple65`,
    `Papers.«arxiv-2407.13788».conjecture22Maple65`,
    `Papers.«arxiv-2407.13788».conjecture22At_two_65`,
    `Papers.«arxiv-2407.13788».remark3_coeff_five_mul_nonneg`, and
    `Papers.«arxiv-2407.13788».wangKrattenthalerModFiveNonnegHypothesis_of_conjecture22`.
* **Section 3 nonnegativity problem**:
  * `Papers.«arxiv-2407.13788».ProblemSection3Item4` (with `problemSection3Item4_def`,
    `problemSection3Item4_iff`), `Papers.«arxiv-2407.13788».problemSection3Item4_of_conjectures`,
    and `Papers.«arxiv-2407.13788».problemSection3Item4_of_cubicBorweinConjecture`.

## Source correspondence

* `main.tex` (`arXiv:2407.13788`):
  * Section 1 `\label{conj11}`: `FirstBorweinHypothesis`, `firstBorweinHypothesis_iff_prod`,
    `firstBorwein_prod`, `firstBorwein_prod_unique`, `firstBorwein_prod_of_le_three`.
  * Section 1 `\label{conj12}`: `wangKrattenthalerSecondBorweinHypothesis_iff_prod`.
  * Section 1 `\label{conj13}`: `thirdBorweinConjecture_iff_prod`.
  * Section 1 Andrews recurrences: `andrews_recurrence_A`, `andrews_recurrence_B`,
    `andrews_recurrence_C`.
  * Section 1 `\label{conj14}`: `cubicBorweinConjecture_iff_prod`,
    `wangKrattenthalerCubicZeroMultisectHypothesis_iff_prod`.
  * Section 1 Borwein quotient polynomials: `borweinPoly_eq_qPochhammer_div`.
  * Section 1 `\label{conj15}`: `borweinPoly_seven_as_sum`,
    `modSevenBorweinConjecture_iff_repaired`.
  * Section 2 `\label{conj21}` and Maple check at `n = 65`: `borweinPoly_three_pow_as_sum`,
    `modThreeLimitLo`, `HasLimitInIcc`, `Conjecture21At`, `Conjecture21For`, `Conjecture21`,
    `Conjecture21Maple65`, `conjecture21Maple65`, `conjecture21At_four_65`.
  * Section 2 `\label{conj22}`, Maple check at `n = 65`, and `\label{rmk3}`:
    `borweinPoly_five_pow_as_sum`, `modFiveAlphaLimitLo`, `modFiveBetaLimitLo`, `Conjecture22At`,
    `Conjecture22For`, `Conjecture22`, `Conjecture22Maple65`, `conjecture22Maple65`,
    `conjecture22At_two_65`, `remark3_coeff_five_mul_nonneg`,
    `wangKrattenthalerModFiveNonnegHypothesis_of_conjecture22`.
  * Section 3 Item 4: `ProblemSection3Item4`, `problemSection3Item4_of_conjectures`,
    `problemSection3Item4_of_cubicBorweinConjecture`.

## Formalization notes

See `README.md#formalization-notes` for Conjecture 1.5 at `n = 2, 3` and the minor
subscript omission in Conjecture 1.3.
-/

public section

namespace QSeries

open scoped Polynomial

export PaperLib.QSeries (HasSingleNonnegNonposThreshold hasSingleNonnegNonposThreshold_iff
  ThirdBorweinConjecture thirdBorweinConjecture_iff_exists CubicBorweinConjecture
  cubicBorweinConjecture_iff_exists ModSevenBorweinConjecture modSevenBorweinConjecture_iff)

abbrev WangKrattenthalerSecondBorweinHypothesis : Prop :=
  PaperLib.QSeries.SecondBorweinConjecture

theorem wangKrattenthalerSecondBorweinHypothesis_iff :
    WangKrattenthalerSecondBorweinHypothesis ↔
      ∀ n : ℕ, ∀ r < 3, (((borweinPoly ℤ n 3) ^ 2).signedMultisect 3 r).HasNonnegCoeffs :=
  PaperLib.QSeries.secondBorweinConjecture_iff

theorem wangKrattenthalerSecondBorweinHypothesis_iff_exists :
    WangKrattenthalerSecondBorweinHypothesis ↔
      ∀ n : ℕ, ∃ A B C : ℤ[X],
        (borweinPoly ℤ n 3) ^ 2 =
          A.comp (Polynomial.X ^ 3) - Polynomial.X * B.comp (Polynomial.X ^ 3) -
            Polynomial.X ^ 2 * C.comp (Polynomial.X ^ 3) ∧
        A.HasNonnegCoeffs ∧ B.HasNonnegCoeffs ∧ C.HasNonnegCoeffs :=
  PaperLib.QSeries.secondBorweinConjecture_iff_exists

abbrev WangKrattenthalerCubicZeroMultisectHypothesis : Prop :=
  PaperLib.QSeries.BorweinZeroMultisectPositivity 3 3

theorem wangKrattenthalerCubicZeroMultisectHypothesis_iff :
    WangKrattenthalerCubicZeroMultisectHypothesis ↔
      ∀ n : ℕ, (((borweinPoly ℤ n 3) ^ 3).multisect 3 0).HasNonnegCoeffs :=
  PaperLib.QSeries.borweinZeroMultisectPositivity_iff 3 3

theorem wangKrattenthalerCubicZeroMultisectHypothesis_of_cubicBorweinConjecture
    (h : CubicBorweinConjecture) : WangKrattenthalerCubicZeroMultisectHypothesis :=
  PaperLib.QSeries.CubicBorweinConjecture.zeroMultisectPositivity h

abbrev WangKrattenthalerModFiveNonnegHypothesis : Prop :=
  ∀ δ ∈ ({2, 3} : Finset ℕ), ∀ n m : ℕ,
    0 ≤ ((borweinPoly ℤ n 5) ^ δ).coeff (5 * m)

theorem wangKrattenthalerModFiveNonnegHypothesis_iff :
    WangKrattenthalerModFiveNonnegHypothesis ↔
      ∀ δ ∈ ({2, 3} : Finset ℕ), ∀ n m : ℕ,
        0 ≤ ((borweinPoly ℤ n 5) ^ δ).coeff (5 * m) :=
  Iff.rfl

abbrev ModSevenSignPatternAt (n : ℕ) : Prop :=
  ∃ T : ℝ, PaperLib.QSeries.ModSevenSignPatternAt n T

theorem modSevenSignPatternAt_one : ModSevenSignPatternAt 1 :=
  ⟨0, PaperLib.QSeries.modSevenSignPatternAt_one⟩

theorem not_modSevenSignPatternAt_two : ¬ ModSevenSignPatternAt 2 :=
  fun ⟨T, hT⟩ ↦ PaperLib.QSeries.not_modSevenSignPatternAt_two T hT

end QSeries

namespace Papers.arxiv_2407_13788

open scoped Polynomial

section Section1Bridges

private lemma borweinPoly_three_pow_eq_prod (n e : ℕ) :
    (QSeries.borweinPoly ℤ n 3) ^ e =
      ∏ j ∈ Finset.Icc 1 n,
        (1 - Polynomial.X ^ (3 * j - 2)) ^ e * (1 - Polynomial.X ^ (3 * j - 1)) ^ e := by
  rw [QSeries.borweinPoly_three_eq_prod ℤ n, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  exact mul_pow _ _ e

private lemma signed_trisect_recon (P : ℤ[X]) :
    P = (P.signedMultisect 3 0).comp (Polynomial.X ^ 3) -
      Polynomial.X * (P.signedMultisect 3 1).comp (Polynomial.X ^ 3) -
      Polynomial.X ^ 2 * (P.signedMultisect 3 2).comp (Polynomial.X ^ 3) := by
  have hrecon := Polynomial.comp_X_pow_sub_sum_signedMultisect (by decide : 0 < 3) P
  have hico : (Finset.Ico 1 3 : Finset ℕ) = {1, 2} := by decide
  conv_lhs => rw [← hrecon]
  rw [hico, Finset.sum_pair (by decide)]
  simp only [pow_one, sub_add_eq_sub_sub]

private lemma eq_of_signed_trisect_eq {P A₁ B₁ C₁ A₂ B₂ C₂ : ℤ[X]}
    (h₁ : P = A₁.comp (Polynomial.X ^ 3) - Polynomial.X * B₁.comp (Polynomial.X ^ 3) -
      Polynomial.X ^ 2 * C₁.comp (Polynomial.X ^ 3))
    (h₂ : P = A₂.comp (Polynomial.X ^ 3) - Polynomial.X * B₂.comp (Polynomial.X ^ 3) -
      Polynomial.X ^ 2 * C₂.comp (Polynomial.X ^ 3)) :
    A₁ = A₂ ∧ B₁ = B₂ ∧ C₁ = C₂ := by
  have h₁' : P = A₁.comp (Polynomial.X ^ 3) + Polynomial.X * (-B₁).comp (Polynomial.X ^ 3) +
      Polynomial.X ^ 2 * (-C₁).comp (Polynomial.X ^ 3) := by
    rw [h₁, Polynomial.neg_comp, Polynomial.neg_comp]
    ring
  have h₂' : P = A₂.comp (Polynomial.X ^ 3) + Polynomial.X * (-B₂).comp (Polynomial.X ^ 3) +
      Polynomial.X ^ 2 * (-C₂).comp (Polynomial.X ^ 3) := by
    rw [h₂, Polynomial.neg_comp, Polynomial.neg_comp]
    ring
  obtain ⟨hA₁, hB₁, hC₁⟩ := Polynomial.eq_multisect_three_of_eq h₁'
  obtain ⟨hA₂, hB₂, hC₂⟩ := Polynomial.eq_multisect_three_of_eq h₂'
  exact ⟨hA₁.trans hA₂.symm, neg_inj.mp (hB₁.trans hB₂.symm), neg_inj.mp (hC₁.trans hC₂.symm)⟩

private lemma hasNonnegCoeffs_zero : (0 : ℤ[X]).HasNonnegCoeffs :=
  Polynomial.hasNonnegCoeffs_iff.mpr fun _ ↦ by simp

private lemma hasNonnegCoeffs_one : (1 : ℤ[X]).HasNonnegCoeffs :=
  Polynomial.hasNonnegCoeffs_iff.mpr fun m ↦ by
    rw [Polynomial.coeff_one]
    split_ifs <;> decide

private lemma hasNonnegCoeffs_X : (Polynomial.X : ℤ[X]).HasNonnegCoeffs :=
  Polynomial.hasNonnegCoeffs_iff.mpr fun m ↦ by
    rw [Polynomial.coeff_X]
    split_ifs <;> decide

private lemma hasNonnegCoeffs_X_pow (k : ℕ) : (Polynomial.X ^ k : ℤ[X]).HasNonnegCoeffs :=
  Polynomial.hasNonnegCoeffs_iff.mpr fun m ↦ by
    rw [Polynomial.coeff_X_pow]
    split_ifs <;> decide

private lemma hasNonnegCoeffs_add {p q : ℤ[X]}
    (hp : p.HasNonnegCoeffs) (hq : q.HasNonnegCoeffs) :
    (p + q).HasNonnegCoeffs :=
  Polynomial.hasNonnegCoeffs_iff.mpr fun m ↦ by
    rw [Polynomial.coeff_add]
    exact add_nonneg (Polynomial.hasNonnegCoeffs_iff.mp hp m)
      (Polynomial.hasNonnegCoeffs_iff.mp hq m)

private lemma hasNonnegCoeffs_two_mul_X_pow (k : ℕ) :
    (2 * Polynomial.X ^ k : ℤ[X]).HasNonnegCoeffs := by
  rw [two_mul]
  exact hasNonnegCoeffs_add (hasNonnegCoeffs_X_pow k) (hasNonnegCoeffs_X_pow k)

private lemma hasNonnegCoeffs_three_mul_X_pow (k : ℕ) :
    (3 * Polynomial.X ^ k : ℤ[X]).HasNonnegCoeffs := by
  rw [show (3 : ℤ[X]) = 2 + 1 by norm_num, add_mul, one_mul]
  exact hasNonnegCoeffs_add (hasNonnegCoeffs_two_mul_X_pow k) (hasNonnegCoeffs_X_pow k)

/-- First Borwein Conjecture (proved analytically by C. Wang, *Adv. Math.* **394** (2022),
108028): for every `n : ℕ` and `r < 3`, the `r`-th signed `3`-multisection of
`QSeries.borweinPoly ℤ n 3` has nonnegative coefficients. -/
def FirstBorweinHypothesis : Prop :=
  ∀ n : ℕ, ∀ r < 3, ((QSeries.borweinPoly ℤ n 3).signedMultisect 3 r).HasNonnegCoeffs

/-- Definitional unfolding of `Papers.«arxiv-2407.13788».FirstBorweinHypothesis`. -/
theorem firstBorweinHypothesis_def :
    FirstBorweinHypothesis =
      ∀ n : ℕ, ∀ r < 3, ((QSeries.borweinPoly ℤ n 3).signedMultisect 3 r).HasNonnegCoeffs := by
  rfl

/-- Characterization of `Papers.«arxiv-2407.13788».FirstBorweinHypothesis`. -/
@[simp, grind =]
theorem firstBorweinHypothesis_iff :
    FirstBorweinHypothesis ↔
      ∀ n : ℕ, ∀ r < 3, ((QSeries.borweinPoly ℤ n 3).signedMultisect 3 r).HasNonnegCoeffs :=
  Iff.rfl

/-- Product-form First Borwein decomposition assuming `FirstBorweinHypothesis`: for every
`n : ℕ`, there exist nonnegative-coefficient polynomials `A, B, C : ℤ[X]` such that
`∏ j ∈ Finset.Icc 1 n, (1 - X^(3j-2)) * (1 - X^(3j-1)) = A(X^3) - X B(X^3) - X^2 C(X^3)`. -/
theorem firstBorwein_prod (h1 : FirstBorweinHypothesis) (n : ℕ) :
    ∃ A B C : ℤ[X],
      (∏ j ∈ Finset.Icc 1 n,
        (1 - Polynomial.X ^ (3 * j - 2)) * (1 - Polynomial.X ^ (3 * j - 1))) =
        A.comp (Polynomial.X ^ 3) - Polynomial.X * B.comp (Polynomial.X ^ 3) -
          Polynomial.X ^ 2 * C.comp (Polynomial.X ^ 3) ∧
      A.HasNonnegCoeffs ∧ B.HasNonnegCoeffs ∧ C.HasNonnegCoeffs := by
  set P := QSeries.borweinPoly ℤ n 3
  refine ⟨P.signedMultisect 3 0, P.signedMultisect 3 1, P.signedMultisect 3 2, ?_,
    h1 n 0 (by decide), h1 n 1 (by decide), h1 n 2 (by decide)⟩
  rw [← QSeries.borweinPoly_three_eq_prod ℤ n]
  exact signed_trisect_recon P

/-- Explicit product-form characterization of `FirstBorweinHypothesis` in terms of
nonnegative-coefficient polynomials decomposing
`∏ j ∈ Finset.Icc 1 n, (1 - X^(3j-2)) * (1 - X^(3j-1))`. -/
theorem firstBorweinHypothesis_iff_prod :
    FirstBorweinHypothesis ↔
      ∀ n : ℕ, ∃ A B C : ℤ[X],
        (∏ j ∈ Finset.Icc 1 n,
          (1 - Polynomial.X ^ (3 * j - 2)) * (1 - Polynomial.X ^ (3 * j - 1))) =
          A.comp (Polynomial.X ^ 3) - Polynomial.X * B.comp (Polynomial.X ^ 3) -
            Polynomial.X ^ 2 * C.comp (Polynomial.X ^ 3) ∧
        A.HasNonnegCoeffs ∧ B.HasNonnegCoeffs ∧ C.HasNonnegCoeffs := by
  refine ⟨fun h1 n ↦ firstBorwein_prod h1 n, fun h n r hr ↦ ?_⟩
  obtain ⟨A, B, C, hprod, hA, hB, hC⟩ := h n
  rw [← QSeries.borweinPoly_three_eq_prod ℤ n] at hprod
  obtain ⟨h0, h1, h2⟩ :=
    eq_of_signed_trisect_eq (signed_trisect_recon (QSeries.borweinPoly ℤ n 3)) hprod
  rcases r with _ | _ | _ | r
  · rw [h0]; exact hA
  · rw [h1]; exact hB
  · rw [h2]; exact hC
  · omega

/-- Unique existence of the nonnegative-coefficient polynomials `(A, B, C)` in the First Borwein
product decomposition, assuming `FirstBorweinHypothesis`. -/
theorem firstBorwein_prod_unique (h1 : FirstBorweinHypothesis) (n : ℕ) :
    ∃! p : ℤ[X] × ℤ[X] × ℤ[X],
      (∏ j ∈ Finset.Icc 1 n,
        (1 - Polynomial.X ^ (3 * j - 2)) * (1 - Polynomial.X ^ (3 * j - 1))) =
        p.1.comp (Polynomial.X ^ 3) - Polynomial.X * p.2.1.comp (Polynomial.X ^ 3) -
          Polynomial.X ^ 2 * p.2.2.comp (Polynomial.X ^ 3) ∧
      p.1.HasNonnegCoeffs ∧ p.2.1.HasNonnegCoeffs ∧ p.2.2.HasNonnegCoeffs := by
  obtain ⟨A, B, C, hprod, hA, hB, hC⟩ := firstBorwein_prod h1 n
  refine ⟨(A, B, C), ⟨hprod, hA, hB, hC⟩, ?_⟩
  rintro ⟨A', B', C'⟩ ⟨hprod', _, _, _⟩
  obtain ⟨rfl, rfl, rfl⟩ := eq_of_signed_trisect_eq hprod' hprod
  rfl

/-- Unconditional verification of the product-form First Borwein decomposition for all `n ≤ 3`
under standard Lean axioms. -/
theorem firstBorwein_prod_of_le_three {n : ℕ} (hn : n ≤ 3) :
    ∃ A B C : ℤ[X],
      (∏ j ∈ Finset.Icc 1 n,
        (1 - Polynomial.X ^ (3 * j - 2)) * (1 - Polynomial.X ^ (3 * j - 1))) =
        A.comp (Polynomial.X ^ 3) - Polynomial.X * B.comp (Polynomial.X ^ 3) -
          Polynomial.X ^ 2 * C.comp (Polynomial.X ^ 3) ∧
      A.HasNonnegCoeffs ∧ B.HasNonnegCoeffs ∧ C.HasNonnegCoeffs := by
  interval_cases n
  · refine ⟨1, 0, 0, ?_, hasNonnegCoeffs_one, hasNonnegCoeffs_zero, hasNonnegCoeffs_zero⟩
    have h0 : (Finset.Icc 1 0 : Finset ℕ) = ∅ := by decide
    rw [h0, Finset.prod_empty]
    simp only [Polynomial.one_comp, Polynomial.zero_comp]
    ring
  · refine ⟨1 + Polynomial.X, 1, 1, ?_, ?_, hasNonnegCoeffs_one, hasNonnegCoeffs_one⟩
    · have h1 : (Finset.Icc 1 1 : Finset ℕ) = {1} := by decide
      rw [h1, Finset.prod_singleton, show 3 * 1 - 2 = 1 by rfl, show 3 * 1 - 1 = 2 by rfl]
      simp only [Polynomial.add_comp, Polynomial.one_comp, Polynomial.X_comp]
      ring
    · exact hasNonnegCoeffs_add hasNonnegCoeffs_one hasNonnegCoeffs_X
  · refine ⟨1 + Polynomial.X + 2 * Polynomial.X ^ 2 + Polynomial.X ^ 3 + Polynomial.X ^ 4,
      1 + Polynomial.X + Polynomial.X ^ 3,
      1 + Polynomial.X ^ 2 + Polynomial.X ^ 3, ?_, ?_, ?_, ?_⟩
    · have h2 : (Finset.Icc 1 2 : Finset ℕ) = {1, 2} := by decide
      rw [h2, Finset.prod_pair (by decide),
        show 3 * 1 - 2 = 1 by rfl, show 3 * 1 - 1 = 2 by rfl,
        show 3 * 2 - 2 = 4 by rfl, show 3 * 2 - 1 = 5 by rfl]
      simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.ofNat_comp,
        Polynomial.one_comp, Polynomial.X_comp, Polynomial.pow_comp]
      ring
    · repeat apply hasNonnegCoeffs_add
      all_goals first
        | exact hasNonnegCoeffs_one
        | exact hasNonnegCoeffs_X
        | exact hasNonnegCoeffs_X_pow _
        | exact hasNonnegCoeffs_two_mul_X_pow _
    · repeat apply hasNonnegCoeffs_add
      all_goals first
        | exact hasNonnegCoeffs_one
        | exact hasNonnegCoeffs_X
        | exact hasNonnegCoeffs_X_pow _
    · repeat apply hasNonnegCoeffs_add
      all_goals first
        | exact hasNonnegCoeffs_one
        | exact hasNonnegCoeffs_X_pow _
  · refine ⟨1 + Polynomial.X + 2 * Polynomial.X ^ 2 + 3 * Polynomial.X ^ 3 +
        2 * Polynomial.X ^ 4 + 2 * Polynomial.X ^ 5 + 3 * Polynomial.X ^ 6 +
        2 * Polynomial.X ^ 7 + Polynomial.X ^ 8 + Polynomial.X ^ 9,
      1 + Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3 + 2 * Polynomial.X ^ 4 +
        Polynomial.X ^ 5 + Polynomial.X ^ 6 + Polynomial.X ^ 8,
      1 + Polynomial.X ^ 2 + Polynomial.X ^ 3 + 2 * Polynomial.X ^ 4 + Polynomial.X ^ 5 +
        Polynomial.X ^ 6 + Polynomial.X ^ 7 + Polynomial.X ^ 8, ?_, ?_, ?_, ?_⟩
    · have h3 : (Finset.Icc 1 3 : Finset ℕ) = insert 1 {2, 3} := by decide
      rw [h3, Finset.prod_insert (by decide), Finset.prod_pair (by decide),
        show 3 * 1 - 2 = 1 by rfl, show 3 * 1 - 1 = 2 by rfl,
        show 3 * 2 - 2 = 4 by rfl, show 3 * 2 - 1 = 5 by rfl,
        show 3 * 3 - 2 = 7 by rfl, show 3 * 3 - 1 = 8 by rfl]
      simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.ofNat_comp,
        Polynomial.one_comp, Polynomial.X_comp, Polynomial.pow_comp]
      ring
    · repeat apply hasNonnegCoeffs_add
      all_goals first
        | exact hasNonnegCoeffs_one
        | exact hasNonnegCoeffs_X
        | exact hasNonnegCoeffs_X_pow _
        | exact hasNonnegCoeffs_two_mul_X_pow _
        | exact hasNonnegCoeffs_three_mul_X_pow _
    · repeat apply hasNonnegCoeffs_add
      all_goals first
        | exact hasNonnegCoeffs_one
        | exact hasNonnegCoeffs_X
        | exact hasNonnegCoeffs_X_pow _
        | exact hasNonnegCoeffs_two_mul_X_pow _
    · repeat apply hasNonnegCoeffs_add
      all_goals first
        | exact hasNonnegCoeffs_one
        | exact hasNonnegCoeffs_X_pow _
        | exact hasNonnegCoeffs_two_mul_X_pow _

/-- Explicit product-form characterization of `QSeries.WangKrattenthalerSecondBorweinHypothesis` in
terms of nonnegative-coefficient polynomials decomposing
`∏ j ∈ Finset.Icc 1 n, (1 - X^(3j-2))^2 * (1 - X^(3j-1))^2`. -/
theorem wangKrattenthalerSecondBorweinHypothesis_iff_prod :
    QSeries.WangKrattenthalerSecondBorweinHypothesis ↔
      ∀ n : ℕ, ∃ α β γ : ℤ[X],
        (∏ j ∈ Finset.Icc 1 n,
          (1 - Polynomial.X ^ (3 * j - 2)) ^ 2 * (1 - Polynomial.X ^ (3 * j - 1)) ^ 2) =
          α.comp (Polynomial.X ^ 3) - Polynomial.X * β.comp (Polynomial.X ^ 3) -
            Polynomial.X ^ 2 * γ.comp (Polynomial.X ^ 3) ∧
        α.HasNonnegCoeffs ∧ β.HasNonnegCoeffs ∧ γ.HasNonnegCoeffs := by
  refine QSeries.wangKrattenthalerSecondBorweinHypothesis_iff_exists.trans
    (forall_congr' fun n ↦ ?_)
  rw [borweinPoly_three_pow_eq_prod n 2]

/-- Explicit product-form characterization of the Third Borwein Conjecture in terms of five
nonnegative-coefficient polynomials decomposing the modulus-`5` Borwein product. -/
theorem thirdBorweinConjecture_iff_prod :
    QSeries.ThirdBorweinConjecture ↔
      ∀ n : ℕ, ∃ ν φ χ ψ ω : ℤ[X],
        (∏ j ∈ Finset.Icc 1 n,
          (1 - Polynomial.X ^ (5 * j - 4)) * (1 - Polynomial.X ^ (5 * j - 3)) *
            (1 - Polynomial.X ^ (5 * j - 2)) * (1 - Polynomial.X ^ (5 * j - 1))) =
          ν.comp (Polynomial.X ^ 5) - Polynomial.X * φ.comp (Polynomial.X ^ 5) -
            Polynomial.X ^ 2 * χ.comp (Polynomial.X ^ 5) -
            Polynomial.X ^ 3 * ψ.comp (Polynomial.X ^ 5) -
            Polynomial.X ^ 4 * ω.comp (Polynomial.X ^ 5) ∧
        ν.HasNonnegCoeffs ∧ φ.HasNonnegCoeffs ∧ χ.HasNonnegCoeffs ∧
          ψ.HasNonnegCoeffs ∧ ω.HasNonnegCoeffs := by
  refine QSeries.thirdBorweinConjecture_iff_exists.trans (forall_congr' fun n ↦ ?_)
  rw [QSeries.borweinPoly_five_eq_prod ℤ n]

/-- Explicit product-form characterization of the Cubic Borwein Conjecture in terms of
nonnegative-coefficient polynomials decomposing
`∏ j ∈ Finset.Icc 1 n, (1 - X^(3j-2))^3 * (1 - X^(3j-1))^3`. -/
theorem cubicBorweinConjecture_iff_prod :
    QSeries.CubicBorweinConjecture ↔
      ∀ n : ℕ, ∃ κ δ θ : ℤ[X],
        (∏ j ∈ Finset.Icc 1 n,
          (1 - Polynomial.X ^ (3 * j - 2)) ^ 3 * (1 - Polynomial.X ^ (3 * j - 1)) ^ 3) =
          κ.comp (Polynomial.X ^ 3) - Polynomial.X * δ.comp (Polynomial.X ^ 3) -
            Polynomial.X ^ 2 * θ.comp (Polynomial.X ^ 3) ∧
        κ.HasNonnegCoeffs ∧ δ.HasNonnegCoeffs ∧ θ.HasNonnegCoeffs := by
  refine QSeries.cubicBorweinConjecture_iff_exists.trans (forall_congr' fun n ↦ ?_)
  rw [borweinPoly_three_pow_eq_prod n 3]

/-- Product-form characterization of `QSeries.WangKrattenthalerCubicZeroMultisectHypothesis`
as nonnegativity of the `3 * m`-th coefficients of
`∏ j ∈ Finset.Icc 1 n, (1 - X^(3j-2))^3 * (1 - X^(3j-1))^3`. -/
theorem wangKrattenthalerCubicZeroMultisectHypothesis_iff_prod :
    QSeries.WangKrattenthalerCubicZeroMultisectHypothesis ↔
      ∀ n m : ℕ, 0 ≤ (∏ j ∈ Finset.Icc 1 n,
        (1 - Polynomial.X ^ (3 * j - 2)) ^ 3 *
          (1 - Polynomial.X ^ (3 * j - 1)) ^ 3 : ℤ[X]).coeff (3 * m) := by
  rw [QSeries.wangKrattenthalerCubicZeroMultisectHypothesis_iff]
  refine forall_congr' fun n ↦ ?_
  rw [← borweinPoly_three_pow_eq_prod n 3, Polynomial.hasNonnegCoeffs_iff]
  refine forall_congr' fun m ↦ ?_
  rw [Polynomial.coeff_multisect, ite_eq_left (by decide), add_zero]

/-- First Andrews three-term recurrence for the `0`-th signed trisection of `borweinPoly R n 3`
at `n ≥ 1`. -/
theorem andrews_recurrence_A (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    (QSeries.borweinPoly R n 3).signedMultisect 3 0 =
      (1 + Polynomial.X ^ (2 * n - 1)) * (QSeries.borweinPoly R (n - 1) 3).signedMultisect 3 0 +
        Polynomial.X ^ n * (QSeries.borweinPoly R (n - 1) 3).signedMultisect 3 1 +
        Polynomial.X ^ n * (QSeries.borweinPoly R (n - 1) 3).signedMultisect 3 2 := by
  cases n with
  | zero => exact absurd hn (by decide)
  | succ m =>
    simpa only [Nat.succ_sub_one, show 2 * (m + 1) - 1 = 2 * m + 1 by omega] using
      QSeries.signedMultisect_three_borweinPoly_zero_succ R m

/-- Second Andrews three-term recurrence for the `1`-st signed trisection of `borweinPoly R n 3`
at `n ≥ 1`. -/
theorem andrews_recurrence_B (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    (QSeries.borweinPoly R n 3).signedMultisect 3 1 =
      (1 + Polynomial.X ^ (2 * n - 1)) * (QSeries.borweinPoly R (n - 1) 3).signedMultisect 3 1 +
        Polynomial.X ^ (n - 1) * (QSeries.borweinPoly R (n - 1) 3).signedMultisect 3 0 -
        Polynomial.X ^ n * (QSeries.borweinPoly R (n - 1) 3).signedMultisect 3 2 := by
  cases n with
  | zero => exact absurd hn (by decide)
  | succ m =>
    simpa only [Nat.succ_sub_one, show 2 * (m + 1) - 1 = 2 * m + 1 by omega] using
      QSeries.signedMultisect_three_borweinPoly_one_succ R m

/-- Third Andrews three-term recurrence for the `2`-nd signed trisection of `borweinPoly R n 3`
at `n ≥ 1`. -/
theorem andrews_recurrence_C (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    (QSeries.borweinPoly R n 3).signedMultisect 3 2 =
      (1 + Polynomial.X ^ (2 * n - 1)) * (QSeries.borweinPoly R (n - 1) 3).signedMultisect 3 2 +
        Polynomial.X ^ (n - 1) * (QSeries.borweinPoly R (n - 1) 3).signedMultisect 3 0 -
        Polynomial.X ^ (n - 1) * (QSeries.borweinPoly R (n - 1) 3).signedMultisect 3 1 := by
  cases n with
  | zero => exact absurd hn (by decide)
  | succ m =>
    simpa only [Nat.succ_sub_one, show 2 * (m + 1) - 1 = 2 * m + 1 by omega] using
      QSeries.signedMultisect_three_borweinPoly_two_succ R m

/-- Rational-function quotient and finite-product identity for `P_{n,k}(q)` in `RatFunc K` when
`0 < k`. -/
theorem borweinPoly_eq_qPochhammer_div (K : Type*) [Field K] (n : ℕ) {k : ℕ} (hk : 0 < k) :
    algebraMap K[X] (RatFunc K) (QSeries.borweinPoly K n k) =
      algebraMap K[X] (RatFunc K)
          (TauCeti.qPochhammer (Polynomial.X : K[X]) (Polynomial.X : K[X]) (k * n)) /
        algebraMap K[X] (RatFunc K)
          (TauCeti.qPochhammer (Polynomial.X ^ k : K[X]) (Polynomial.X ^ k : K[X]) n) ∧
      QSeries.borweinPoly K n k =
        ∏ j ∈ Finset.Ico 1 k,
          TauCeti.qPochhammer (Polynomial.X ^ j : K[X]) (Polynomial.X ^ k : K[X]) n :=
  ⟨QSeries.algebraMap_borweinPoly_eq_div K n hk, QSeries.borweinPoly_def K n k⟩

/-- Sum representation of `QSeries.borweinPoly ℤ n 7` up to degree `21 * n ^ 2`. -/
theorem borweinPoly_seven_as_sum (n : ℕ) :
    QSeries.borweinPoly ℤ n 7 =
      ∑ m ∈ Finset.range (21 * n ^ 2 + 1),
        Polynomial.C ((QSeries.borweinPoly ℤ n 7).coeff m) * Polynomial.X ^ m := by
  rw [← QSeries.natDegree_borweinPoly_seven ℤ n]
  exact (QSeries.borweinPoly ℤ n 7).as_sum_range_C_mul_X_pow

/-- Repaired modulus-`7` Borwein conjecture restatement showing the `4 ≤ n` onset threshold
alongside verified validity at `n = 1` and verified failure at `n = 2`. -/
theorem modSevenBorweinConjecture_iff_repaired :
    QSeries.ModSevenBorweinConjecture ↔
      (∀ n : ℕ, 4 ≤ n → QSeries.ModSevenSignPatternAt n) ∧
        QSeries.ModSevenSignPatternAt 1 ∧ ¬ QSeries.ModSevenSignPatternAt 2 := by
  rw [QSeries.modSevenBorweinConjecture_iff]
  exact ⟨fun h ↦ ⟨h, QSeries.modSevenSignPatternAt_one, QSeries.not_modSevenSignPatternAt_two⟩,
    fun h ↦ h.1⟩

end Section1Bridges

section Conjecture21Section

/-- Sum representation of `(QSeries.borweinPoly ℤ n 3) ^ i` up to degree `3 * i * n ^ 2`. -/
theorem borweinPoly_three_pow_as_sum (n i : ℕ) :
    (QSeries.borweinPoly ℤ n 3) ^ i =
      ∑ m ∈ Finset.range (3 * i * n ^ 2 + 1),
        Polynomial.C (((QSeries.borweinPoly ℤ n 3) ^ i).coeff m) * Polynomial.X ^ m := by
  have hdeg : ((QSeries.borweinPoly ℤ n 3) ^ i).natDegree = 3 * i * n ^ 2 := by
    simpa [mul_assoc, mul_left_comm] using QSeries.natDegree_borweinPoly_pow ℤ n 3 i
  rw [← hdeg]
  exact ((QSeries.borweinPoly ℤ n 3) ^ i).as_sum_range_C_mul_X_pow

/-- Lower endpoint (within `10 ^ (-3)`) for the conjectured asymptotic threshold limit
`lim_{n → ∞} α^(i)(n)` of the `2 mod 3` coefficients of `(borweinPoly ℤ n 3) ^ i` for
`i ∈ {4, 5, 6, 7, 8}`, and `0` otherwise. -/
noncomputable def modThreeLimitLo (i : ℕ) : ℝ :=
  if i = 4 then 750 / 1000
  else if i = 5 then 1270 / 1000
  else if i = 6 then 1778 / 1000
  else if i = 7 then 2282 / 1000
  else if i = 8 then 2784 / 1000
  else 0

/-- Definitional unfolding of `Papers.«arxiv-2407.13788».modThreeLimitLo`. -/
theorem modThreeLimitLo_def (i : ℕ) :
    modThreeLimitLo i =
      if i = 4 then 750 / 1000
      else if i = 5 then 1270 / 1000
      else if i = 6 then 1778 / 1000
      else if i = 7 then 2282 / 1000
      else if i = 8 then 2784 / 1000
      else 0 := by
  rfl

/-- Evaluation of `modThreeLimitLo` at `i = 4`. -/
@[simp]
theorem modThreeLimitLo_four : modThreeLimitLo 4 = 750 / 1000 := by rfl

/-- Evaluation of `modThreeLimitLo` at `i = 5`. -/
@[simp]
theorem modThreeLimitLo_five : modThreeLimitLo 5 = 1270 / 1000 := by rfl

/-- Evaluation of `modThreeLimitLo` at `i = 6`. -/
@[simp]
theorem modThreeLimitLo_six : modThreeLimitLo 6 = 1778 / 1000 := by rfl

/-- Evaluation of `modThreeLimitLo` at `i = 7`. -/
@[simp]
theorem modThreeLimitLo_seven : modThreeLimitLo 7 = 2282 / 1000 := by rfl

/-- Evaluation of `modThreeLimitLo` at `i = 8`. -/
@[simp]
theorem modThreeLimitLo_eight : modThreeLimitLo 8 = 2784 / 1000 := by rfl

/-- Predicate asserting that a real sequence `α : ℕ → ℝ` converges as `n → ∞` to a limit
`L ∈ Set.Icc a b`. -/
def HasLimitInIcc (α : ℕ → ℝ) (a b : ℝ) : Prop :=
  ∃ L ∈ Set.Icc a b, Filter.Tendsto α Filter.atTop (nhds L)

/-- Definitional unfolding of `Papers.«arxiv-2407.13788».HasLimitInIcc`. -/
theorem hasLimitInIcc_def (α : ℕ → ℝ) (a b : ℝ) :
    HasLimitInIcc α a b = (∃ L ∈ Set.Icc a b, Filter.Tendsto α Filter.atTop (nhds L)) := by
  rfl

/-- Characterization of `Papers.«arxiv-2407.13788».HasLimitInIcc`. -/
@[simp, grind =]
theorem hasLimitInIcc_iff {α : ℕ → ℝ} {a b : ℝ} :
    HasLimitInIcc α a b ↔ ∃ L ∈ Set.Icc a b, Filter.Tendsto α Filter.atTop (nhds L) :=
  Iff.rfl

/-- Fixed-`n` modulo-`3` sign-pattern predicate for `(borweinPoly ℤ n 3) ^ i`: all coefficients
in degrees `3 * m` are nonnegative, and coefficients in degrees `3 * m + 2` admit a single
nonnegative-then-nonpositive threshold `T : ℝ`. -/
def Conjecture21At (i n : ℕ) : Prop :=
  (∀ m : ℕ, 0 ≤ ((QSeries.borweinPoly ℤ n 3) ^ i).coeff (3 * m)) ∧
    ∃ T : ℝ, QSeries.HasSingleNonnegNonposThreshold
      (fun m ↦ ((QSeries.borweinPoly ℤ n 3) ^ i).coeff (3 * m + 2)) T

/-- Definitional unfolding of `Papers.«arxiv-2407.13788».Conjecture21At`. -/
theorem conjecture21At_def (i n : ℕ) :
    Conjecture21At i n =
      ((∀ m : ℕ, 0 ≤ ((QSeries.borweinPoly ℤ n 3) ^ i).coeff (3 * m)) ∧
        ∃ T : ℝ, QSeries.HasSingleNonnegNonposThreshold
          (fun m ↦ ((QSeries.borweinPoly ℤ n 3) ^ i).coeff (3 * m + 2)) T) := by
  rfl

/-- Characterization of `Papers.«arxiv-2407.13788».Conjecture21At`. -/
@[simp, grind =]
theorem conjecture21At_iff {i n : ℕ} :
    Conjecture21At i n ↔
      (∀ m : ℕ, 0 ≤ ((QSeries.borweinPoly ℤ n 3) ^ i).coeff (3 * m)) ∧
        ∃ T : ℝ, QSeries.HasSingleNonnegNonposThreshold
          (fun m ↦ ((QSeries.borweinPoly ℤ n 3) ^ i).coeff (3 * m + 2)) T :=
  Iff.rfl

/-- Modulo-`3` higher-power sign-pattern conjecture at a fixed exponent `i : ℕ`: for all `n ≥ 1`,
`0 mod 3` coefficients are nonnegative and `2 mod 3` coefficients have threshold
`α n * (n : ℝ) ^ 2` where `α` converges in `[modThreeLimitLo i, modThreeLimitLo i + 1 / 1000]`. -/
def Conjecture21For (i : ℕ) : Prop :=
  (∀ n : ℕ, 1 ≤ n → ∀ m : ℕ, 0 ≤ ((QSeries.borweinPoly ℤ n 3) ^ i).coeff (3 * m)) ∧
    ∃ α : ℕ → ℝ,
      (∀ n : ℕ, 1 ≤ n →
        QSeries.HasSingleNonnegNonposThreshold
          (fun m ↦ ((QSeries.borweinPoly ℤ n 3) ^ i).coeff (3 * m + 2))
          (α n * (n : ℝ) ^ 2)) ∧
      HasLimitInIcc α (modThreeLimitLo i) (modThreeLimitLo i + 1 / 1000)

/-- Definitional unfolding of `Papers.«arxiv-2407.13788».Conjecture21For`. -/
theorem conjecture21For_def (i : ℕ) :
    Conjecture21For i =
      ((∀ n : ℕ, 1 ≤ n → ∀ m : ℕ, 0 ≤ ((QSeries.borweinPoly ℤ n 3) ^ i).coeff (3 * m)) ∧
        ∃ α : ℕ → ℝ,
          (∀ n : ℕ, 1 ≤ n →
            QSeries.HasSingleNonnegNonposThreshold
              (fun m ↦ ((QSeries.borweinPoly ℤ n 3) ^ i).coeff (3 * m + 2))
              (α n * (n : ℝ) ^ 2)) ∧
          HasLimitInIcc α (modThreeLimitLo i) (modThreeLimitLo i + 1 / 1000)) := by
  rfl

/-- Characterization of `Papers.«arxiv-2407.13788».Conjecture21For`. -/
@[simp, grind =]
theorem conjecture21For_iff {i : ℕ} :
    Conjecture21For i ↔
      (∀ n : ℕ, 1 ≤ n → ∀ m : ℕ, 0 ≤ ((QSeries.borweinPoly ℤ n 3) ^ i).coeff (3 * m)) ∧
        ∃ α : ℕ → ℝ,
          (∀ n : ℕ, 1 ≤ n →
            QSeries.HasSingleNonnegNonposThreshold
              (fun m ↦ ((QSeries.borweinPoly ℤ n 3) ^ i).coeff (3 * m + 2))
              (α n * (n : ℝ) ^ 2)) ∧
          HasLimitInIcc α (modThreeLimitLo i) (modThreeLimitLo i + 1 / 1000) :=
  Iff.rfl

/-- The full modulo-`3` higher-power sign-pattern conjecture across exponents
`i ∈ {4, 5, 6, 7, 8}`. -/
def Conjecture21 : Prop :=
  ∀ i ∈ ({4, 5, 6, 7, 8} : Finset ℕ), Conjecture21For i

/-- Definitional unfolding of `Papers.«arxiv-2407.13788».Conjecture21`. -/
theorem conjecture21_def :
    Conjecture21 = ∀ i ∈ ({4, 5, 6, 7, 8} : Finset ℕ), Conjecture21For i := by
  rfl

/-- Characterization of `Papers.«arxiv-2407.13788».Conjecture21`. -/
@[simp, grind =]
theorem conjecture21_iff :
    Conjecture21 ↔ ∀ i ∈ ({4, 5, 6, 7, 8} : Finset ℕ), Conjecture21For i :=
  Iff.rfl

/-- Specialization of `Conjecture21` to any exponent `i ∈ {4, 5, 6, 7, 8}`. -/
theorem Conjecture21.for_mem (h : Conjecture21) {i : ℕ}
    (hi : i ∈ ({4, 5, 6, 7, 8} : Finset ℕ)) : Conjecture21For i :=
  h i hi

/-- Specialization of `Conjecture21For i` to the fixed-`n` predicate `Conjecture21At i n` for
`n ≥ 1`. -/
theorem Conjecture21For.at {i : ℕ} (h : Conjecture21For i) {n : ℕ} (hn : 1 ≤ n) :
    Conjecture21At i n :=
  ⟨h.1 n hn, let ⟨α, hα, _⟩ := h.2; ⟨α n * (n : ℝ) ^ 2, hα n hn⟩⟩

/-- Coefficient nonnegativity in degrees `3 * m` extracted from `Conjecture21For i` for
`n ≥ 1`. -/
theorem Conjecture21For.coeff_three_mul_nonneg {i : ℕ} (h : Conjecture21For i)
    {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    0 ≤ ((QSeries.borweinPoly ℤ n 3) ^ i).coeff (3 * m) :=
  h.1 n hn m

/-- Extraction of the threshold sequence `α` and its convergent limit interval from
`Conjecture21For i`. -/
theorem Conjecture21For.exists_threshold_limit {i : ℕ} (h : Conjecture21For i) :
    ∃ α : ℕ → ℝ,
      (∀ n : ℕ, 1 ≤ n →
        QSeries.HasSingleNonnegNonposThreshold
          (fun m ↦ ((QSeries.borweinPoly ℤ n 3) ^ i).coeff (3 * m + 2))
          (α n * (n : ℝ) ^ 2)) ∧
      HasLimitInIcc α (modThreeLimitLo i) (modThreeLimitLo i + 1 / 1000) :=
  h.2

/-- Explicit threshold instance at `i = 4` and `n = 65` (`3170`) reported from Maple verification
of the modulo-`3` sign-pattern conjecture. -/
def Conjecture21Maple65 : Prop :=
  QSeries.HasSingleNonnegNonposThreshold
    (fun m ↦ ((QSeries.borweinPoly ℤ 65 3) ^ 4).coeff (3 * m + 2)) 3170

/-- Definitional unfolding of `Papers.«arxiv-2407.13788».Conjecture21Maple65`. -/
theorem conjecture21Maple65_def :
    Conjecture21Maple65 =
      QSeries.HasSingleNonnegNonposThreshold
        (fun m ↦ ((QSeries.borweinPoly ℤ 65 3) ^ 4).coeff (3 * m + 2)) 3170 := by
  rfl

/-- Characterization of `Papers.«arxiv-2407.13788».Conjecture21Maple65`. -/
@[simp, grind =]
theorem conjecture21Maple65_iff :
    Conjecture21Maple65 ↔
      QSeries.HasSingleNonnegNonposThreshold
        (fun m ↦ ((QSeries.borweinPoly ℤ 65 3) ^ 4).coeff (3 * m + 2)) 3170 :=
  Iff.rfl

/-- Unconditional kernel verification of `Conjecture21Maple65` (`α^(4)(65) · 65^2 = 3170`) under
standard Lean axioms via `Papers.«arxiv-2407.13788».Maple65Checks`. -/
theorem conjecture21Maple65 : Conjecture21Maple65 :=
  (conjecture21At_four_65_verified checkConjecture21At65_eq_true).2.1

/-- Unconditional proof of `Conjecture21At 4 65` (`0 mod 3` nonnegativity and `2 mod 3` threshold
`3170`) under standard Lean axioms via `Papers.«arxiv-2407.13788».Maple65Checks`. -/
theorem conjecture21At_four_65 : Conjecture21At 4 65 :=
  have h := conjecture21At_four_65_verified checkConjecture21At65_eq_true
  ⟨h.1, 3170, h.2.1⟩

end Conjecture21Section

section Conjecture22Section

/-- Sum representation of `(QSeries.borweinPoly ℤ n 5) ^ i` up to degree `10 * i * n ^ 2`. -/
theorem borweinPoly_five_pow_as_sum (n i : ℕ) :
    (QSeries.borweinPoly ℤ n 5) ^ i =
      ∑ m ∈ Finset.range (10 * i * n ^ 2 + 1),
        Polynomial.C (((QSeries.borweinPoly ℤ n 5) ^ i).coeff m) * Polynomial.X ^ m := by
  have hdeg : ((QSeries.borweinPoly ℤ n 5) ^ i).natDegree = 10 * i * n ^ 2 := by
    simpa [mul_assoc, mul_left_comm] using QSeries.natDegree_borweinPoly_pow ℤ n 5 i
  rw [← hdeg]
  exact ((QSeries.borweinPoly ℤ n 5) ^ i).as_sum_range_C_mul_X_pow

/-- Lower endpoint (within `10 ^ (-3)`) for the conjectured asymptotic threshold limit
`lim_{n → ∞} \tilde{α}^(i)(n)` of the `3 mod 5` coefficients of `(borweinPoly ℤ n 5) ^ i` for
`i ∈ {2, 3}`, and `0` otherwise. -/
noncomputable def modFiveAlphaLimitLo (i : ℕ) : ℝ :=
  if i = 2 then 1133 / 1000
  else if i = 3 then 2132 / 1000
  else 0

/-- Definitional unfolding of `Papers.«arxiv-2407.13788».modFiveAlphaLimitLo`. -/
theorem modFiveAlphaLimitLo_def (i : ℕ) :
    modFiveAlphaLimitLo i =
      if i = 2 then 1133 / 1000
      else if i = 3 then 2132 / 1000
      else 0 := by
  rfl

/-- Evaluation of `modFiveAlphaLimitLo` at `i = 2`. -/
@[simp]
theorem modFiveAlphaLimitLo_two : modFiveAlphaLimitLo 2 = 1133 / 1000 := by rfl

/-- Evaluation of `modFiveAlphaLimitLo` at `i = 3`. -/
@[simp]
theorem modFiveAlphaLimitLo_three : modFiveAlphaLimitLo 3 = 2132 / 1000 := by rfl

/-- Lower endpoint (within `10 ^ (-3)`) for the conjectured asymptotic threshold limit
`lim_{n → ∞} \tilde{β}^(i)(n)` of the `4 mod 5` coefficients of `(borweinPoly ℤ n 5) ^ i` for
`i ∈ {2, 3}`, and `0` otherwise. -/
noncomputable def modFiveBetaLimitLo (i : ℕ) : ℝ :=
  if i = 2 then 1011 / 1000
  else if i = 3 then 2001 / 1000
  else 0

/-- Definitional unfolding of `Papers.«arxiv-2407.13788».modFiveBetaLimitLo`. -/
theorem modFiveBetaLimitLo_def (i : ℕ) :
    modFiveBetaLimitLo i =
      if i = 2 then 1011 / 1000
      else if i = 3 then 2001 / 1000
      else 0 := by
  rfl

/-- Evaluation of `modFiveBetaLimitLo` at `i = 2`. -/
@[simp]
theorem modFiveBetaLimitLo_two : modFiveBetaLimitLo 2 = 1011 / 1000 := by rfl

/-- Evaluation of `modFiveBetaLimitLo` at `i = 3`. -/
@[simp]
theorem modFiveBetaLimitLo_three : modFiveBetaLimitLo 3 = 2001 / 1000 := by rfl

/-- Fixed-`n` modulo-`5` sign-pattern predicate for `(borweinPoly ℤ n 5) ^ i`: coefficients in
degrees `5 * m` are nonnegative, and coefficients in degrees `5 * m + 3` and `5 * m + 4` admit
single nonnegative-then-nonpositive thresholds `T₁` and `T₂`. -/
def Conjecture22At (i n : ℕ) : Prop :=
  (∀ m : ℕ, 0 ≤ ((QSeries.borweinPoly ℤ n 5) ^ i).coeff (5 * m)) ∧
    (∃ T₁ : ℝ, QSeries.HasSingleNonnegNonposThreshold
      (fun m ↦ ((QSeries.borweinPoly ℤ n 5) ^ i).coeff (5 * m + 3)) T₁) ∧
    (∃ T₂ : ℝ, QSeries.HasSingleNonnegNonposThreshold
      (fun m ↦ ((QSeries.borweinPoly ℤ n 5) ^ i).coeff (5 * m + 4)) T₂)

/-- Definitional unfolding of `Papers.«arxiv-2407.13788».Conjecture22At`. -/
theorem conjecture22At_def (i n : ℕ) :
    Conjecture22At i n =
      ((∀ m : ℕ, 0 ≤ ((QSeries.borweinPoly ℤ n 5) ^ i).coeff (5 * m)) ∧
        (∃ T₁ : ℝ, QSeries.HasSingleNonnegNonposThreshold
          (fun m ↦ ((QSeries.borweinPoly ℤ n 5) ^ i).coeff (5 * m + 3)) T₁) ∧
        (∃ T₂ : ℝ, QSeries.HasSingleNonnegNonposThreshold
          (fun m ↦ ((QSeries.borweinPoly ℤ n 5) ^ i).coeff (5 * m + 4)) T₂)) := by
  rfl

/-- Characterization of `Papers.«arxiv-2407.13788».Conjecture22At`. -/
@[simp, grind =]
theorem conjecture22At_iff {i n : ℕ} :
    Conjecture22At i n ↔
      (∀ m : ℕ, 0 ≤ ((QSeries.borweinPoly ℤ n 5) ^ i).coeff (5 * m)) ∧
        (∃ T₁ : ℝ, QSeries.HasSingleNonnegNonposThreshold
          (fun m ↦ ((QSeries.borweinPoly ℤ n 5) ^ i).coeff (5 * m + 3)) T₁) ∧
        (∃ T₂ : ℝ, QSeries.HasSingleNonnegNonposThreshold
          (fun m ↦ ((QSeries.borweinPoly ℤ n 5) ^ i).coeff (5 * m + 4)) T₂) :=
  Iff.rfl

/-- Modulo-`5` higher-power sign-pattern conjecture at a fixed exponent `i : ℕ`: for all `n ≥ 1`,
`0 mod 5` coefficients are nonnegative, `3 mod 5` coefficients have threshold `α n * (n : ℝ) ^ 2`
converging in `[modFiveAlphaLimitLo i, modFiveAlphaLimitLo i + 1 / 1000]`, and `4 mod 5`
coefficients have threshold `β n * (n : ℝ) ^ 2` converging in
`[modFiveBetaLimitLo i, modFiveBetaLimitLo i + 1 / 1000]`. -/
def Conjecture22For (i : ℕ) : Prop :=
  (∀ n : ℕ, 1 ≤ n → ∀ m : ℕ, 0 ≤ ((QSeries.borweinPoly ℤ n 5) ^ i).coeff (5 * m)) ∧
    (∃ α : ℕ → ℝ,
      (∀ n : ℕ, 1 ≤ n →
        QSeries.HasSingleNonnegNonposThreshold
          (fun m ↦ ((QSeries.borweinPoly ℤ n 5) ^ i).coeff (5 * m + 3))
          (α n * (n : ℝ) ^ 2)) ∧
      HasLimitInIcc α (modFiveAlphaLimitLo i) (modFiveAlphaLimitLo i + 1 / 1000)) ∧
    (∃ β : ℕ → ℝ,
      (∀ n : ℕ, 1 ≤ n →
        QSeries.HasSingleNonnegNonposThreshold
          (fun m ↦ ((QSeries.borweinPoly ℤ n 5) ^ i).coeff (5 * m + 4))
          (β n * (n : ℝ) ^ 2)) ∧
      HasLimitInIcc β (modFiveBetaLimitLo i) (modFiveBetaLimitLo i + 1 / 1000))

/-- Definitional unfolding of `Papers.«arxiv-2407.13788».Conjecture22For`. -/
theorem conjecture22For_def (i : ℕ) :
    Conjecture22For i =
      ((∀ n : ℕ, 1 ≤ n → ∀ m : ℕ, 0 ≤ ((QSeries.borweinPoly ℤ n 5) ^ i).coeff (5 * m)) ∧
        (∃ α : ℕ → ℝ,
          (∀ n : ℕ, 1 ≤ n →
            QSeries.HasSingleNonnegNonposThreshold
              (fun m ↦ ((QSeries.borweinPoly ℤ n 5) ^ i).coeff (5 * m + 3))
              (α n * (n : ℝ) ^ 2)) ∧
          HasLimitInIcc α (modFiveAlphaLimitLo i) (modFiveAlphaLimitLo i + 1 / 1000)) ∧
        (∃ β : ℕ → ℝ,
          (∀ n : ℕ, 1 ≤ n →
            QSeries.HasSingleNonnegNonposThreshold
              (fun m ↦ ((QSeries.borweinPoly ℤ n 5) ^ i).coeff (5 * m + 4))
              (β n * (n : ℝ) ^ 2)) ∧
          HasLimitInIcc β (modFiveBetaLimitLo i) (modFiveBetaLimitLo i + 1 / 1000))) := by
  rfl

/-- Characterization of `Papers.«arxiv-2407.13788».Conjecture22For`. -/
@[simp, grind =]
theorem conjecture22For_iff {i : ℕ} :
    Conjecture22For i ↔
      (∀ n : ℕ, 1 ≤ n → ∀ m : ℕ, 0 ≤ ((QSeries.borweinPoly ℤ n 5) ^ i).coeff (5 * m)) ∧
        (∃ α : ℕ → ℝ,
          (∀ n : ℕ, 1 ≤ n →
            QSeries.HasSingleNonnegNonposThreshold
              (fun m ↦ ((QSeries.borweinPoly ℤ n 5) ^ i).coeff (5 * m + 3))
              (α n * (n : ℝ) ^ 2)) ∧
          HasLimitInIcc α (modFiveAlphaLimitLo i) (modFiveAlphaLimitLo i + 1 / 1000)) ∧
        (∃ β : ℕ → ℝ,
          (∀ n : ℕ, 1 ≤ n →
            QSeries.HasSingleNonnegNonposThreshold
              (fun m ↦ ((QSeries.borweinPoly ℤ n 5) ^ i).coeff (5 * m + 4))
              (β n * (n : ℝ) ^ 2)) ∧
          HasLimitInIcc β (modFiveBetaLimitLo i) (modFiveBetaLimitLo i + 1 / 1000)) :=
  Iff.rfl

/-- The full modulo-`5` higher-power sign-pattern conjecture across exponents `i ∈ {2, 3}`. -/
def Conjecture22 : Prop :=
  ∀ i ∈ ({2, 3} : Finset ℕ), Conjecture22For i

/-- Definitional unfolding of `Papers.«arxiv-2407.13788».Conjecture22`. -/
theorem conjecture22_def :
    Conjecture22 = ∀ i ∈ ({2, 3} : Finset ℕ), Conjecture22For i := by
  rfl

/-- Characterization of `Papers.«arxiv-2407.13788».Conjecture22`. -/
@[simp, grind =]
theorem conjecture22_iff :
    Conjecture22 ↔ ∀ i ∈ ({2, 3} : Finset ℕ), Conjecture22For i :=
  Iff.rfl

/-- Specialization of `Conjecture22` to any exponent `i ∈ {2, 3}`. -/
theorem Conjecture22.for_mem (h : Conjecture22) {i : ℕ}
    (hi : i ∈ ({2, 3} : Finset ℕ)) : Conjecture22For i :=
  h i hi

/-- Specialization of `Conjecture22For i` to the fixed-`n` predicate `Conjecture22At i n` for
`n ≥ 1`. -/
theorem Conjecture22For.at {i : ℕ} (h : Conjecture22For i) {n : ℕ} (hn : 1 ≤ n) :
    Conjecture22At i n :=
  ⟨h.1 n hn,
    let ⟨α, hα, _⟩ := h.2.1; ⟨α n * (n : ℝ) ^ 2, hα n hn⟩,
    let ⟨β, hβ, _⟩ := h.2.2; ⟨β n * (n : ℝ) ^ 2, hβ n hn⟩⟩

/-- Coefficient nonnegativity in degrees `5 * m` extracted from `Conjecture22For i` for
`n ≥ 1`. -/
theorem Conjecture22For.coeff_five_mul_nonneg {i : ℕ} (h : Conjecture22For i)
    {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    0 ≤ ((QSeries.borweinPoly ℤ n 5) ^ i).coeff (5 * m) :=
  h.1 n hn m

/-- Explicit `4 mod 5` threshold instance at `i = 2` and `n = 65` (`4274`) reported from Maple
verification of the modulo-`5` sign-pattern conjecture. -/
def Conjecture22Maple65 : Prop :=
  QSeries.HasSingleNonnegNonposThreshold
    (fun m ↦ ((QSeries.borweinPoly ℤ 65 5) ^ 2).coeff (5 * m + 4)) 4274

/-- Definitional unfolding of `Papers.«arxiv-2407.13788».Conjecture22Maple65`. -/
theorem conjecture22Maple65_def :
    Conjecture22Maple65 =
      QSeries.HasSingleNonnegNonposThreshold
        (fun m ↦ ((QSeries.borweinPoly ℤ 65 5) ^ 2).coeff (5 * m + 4)) 4274 := by
  rfl

/-- Characterization of `Papers.«arxiv-2407.13788».Conjecture22Maple65`. -/
@[simp, grind =]
theorem conjecture22Maple65_iff :
    Conjecture22Maple65 ↔
      QSeries.HasSingleNonnegNonposThreshold
        (fun m ↦ ((QSeries.borweinPoly ℤ 65 5) ^ 2).coeff (5 * m + 4)) 4274 :=
  Iff.rfl

/-- Unconditional kernel verification of `Conjecture22Maple65` (`\tilde{β}^(2)(65) · 65^2 = 4274`)
under standard Lean axioms via `Papers.«arxiv-2407.13788».Maple65Checks`. -/
theorem conjecture22Maple65 : Conjecture22Maple65 :=
  (conjecture22At_two_65_verified checkConjecture22At65_eq_true).2.2.1

/-- Unconditional proof of `Conjecture22At 2 65` (`0 mod 5` nonnegativity, `3 mod 5` threshold
`4790`, and `4 mod 5` threshold `4274`) under standard Lean axioms via
`Papers.«arxiv-2407.13788».Maple65Checks`. -/
theorem conjecture22At_two_65 : Conjecture22At 2 65 :=
  have h := conjecture22At_two_65_verified checkConjecture22At65_eq_true
  ⟨h.1, ⟨4790, h.2.1⟩, ⟨4274, h.2.2.1⟩⟩

/-- Coefficient nonnegativity in degrees `5 * m` for `(borweinPoly ℤ n 5) ^ i` (`i ∈ {2, 3}`,
`n ≥ 1`) implied by `Conjecture22`. -/
theorem remark3_coeff_five_mul_nonneg (h : Conjecture22) {i n : ℕ}
    (hi : i ∈ ({2, 3} : Finset ℕ)) (hn : 1 ≤ n) (m : ℕ) :
    0 ≤ ((QSeries.borweinPoly ℤ n 5) ^ i).coeff (5 * m) :=
  (h.for_mem hi).coeff_five_mul_nonneg hn m

/-- Remark 3 bridge: `Conjecture22` implies `QSeries.WangKrattenthalerModFiveNonnegHypothesis`
for all `n : ℕ` (with `n = 0` proved unconditionally). -/
theorem wangKrattenthalerModFiveNonnegHypothesis_of_conjecture22 (h : Conjecture22) :
    QSeries.WangKrattenthalerModFiveNonnegHypothesis := by
  rw [QSeries.wangKrattenthalerModFiveNonnegHypothesis_iff]
  intro δ hδ n m
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [QSeries.borweinPoly_zero_left, one_pow, Polynomial.coeff_one]
    split_ifs <;> decide
  · exact remark3_coeff_five_mul_nonneg h hδ hn m

end Conjecture22Section

section ProblemSection3

/-- Open problem asking for a partition-theoretic proof that the `0`-th `3`-multisection of
`(borweinPoly ℤ n 3) ^ i` has nonnegative coefficients for all `1 ≤ i ≤ 8` and `n ≥ 1`. -/
def ProblemSection3Item4 : Prop :=
  ∀ i ∈ Finset.Icc 1 8, ∀ n : ℕ, 1 ≤ n →
    (((QSeries.borweinPoly ℤ n 3) ^ i).multisect 3 0).HasNonnegCoeffs

/-- Definitional unfolding of `Papers.«arxiv-2407.13788».ProblemSection3Item4`. -/
theorem problemSection3Item4_def :
    ProblemSection3Item4 =
      ∀ i ∈ Finset.Icc 1 8, ∀ n : ℕ, 1 ≤ n →
        (((QSeries.borweinPoly ℤ n 3) ^ i).multisect 3 0).HasNonnegCoeffs := by
  rfl

/-- Characterization of `Papers.«arxiv-2407.13788».ProblemSection3Item4`. -/
@[simp, grind =]
theorem problemSection3Item4_iff :
    ProblemSection3Item4 ↔
      ∀ i ∈ Finset.Icc 1 8, ∀ n : ℕ, 1 ≤ n →
        (((QSeries.borweinPoly ℤ n 3) ^ i).multisect 3 0).HasNonnegCoeffs :=
  Iff.rfl

private lemma hasNonnegCoeffs_multisect_three_zero_of_conjecture21For {i n : ℕ}
    (hi : Conjecture21For i) (hn : 1 ≤ n) :
    (((QSeries.borweinPoly ℤ n 3) ^ i).multisect 3 0).HasNonnegCoeffs := by
  rw [Polynomial.hasNonnegCoeffs_iff]
  intro m
  rw [Polynomial.coeff_multisect, ite_eq_left (by decide)]
  exact hi.coeff_three_mul_nonneg hn m

/-- Derivation of `ProblemSection3Item4`: the `i = 1`, `i = 2`, `i = 3`, and `4 ≤ i ≤ 8` cases
follow respectively from `FirstBorweinHypothesis`,
`QSeries.WangKrattenthalerSecondBorweinHypothesis`,
`QSeries.WangKrattenthalerCubicZeroMultisectHypothesis`, and `Conjecture21`. -/
theorem problemSection3Item4_of_conjectures
    (h1 : FirstBorweinHypothesis)
    (h2 : QSeries.WangKrattenthalerSecondBorweinHypothesis)
    (h3 : QSeries.WangKrattenthalerCubicZeroMultisectHypothesis)
    (h21 : Conjecture21) :
    ProblemSection3Item4 := by
  rw [QSeries.wangKrattenthalerSecondBorweinHypothesis_iff] at h2
  rw [QSeries.wangKrattenthalerCubicZeroMultisectHypothesis_iff] at h3
  intro i hi n hn
  obtain ⟨hi1, hi8⟩ := Finset.mem_Icc.mp hi
  interval_cases i
  · simpa only [pow_one, ← Polynomial.signedMultisect_zero] using h1 n 0 (by decide)
  · simpa only [← Polynomial.signedMultisect_zero] using h2 n 0 (by decide)
  · exact h3 n
  · exact hasNonnegCoeffs_multisect_three_zero_of_conjecture21For (h21.for_mem (by decide)) hn
  · exact hasNonnegCoeffs_multisect_three_zero_of_conjecture21For (h21.for_mem (by decide)) hn
  · exact hasNonnegCoeffs_multisect_three_zero_of_conjecture21For (h21.for_mem (by decide)) hn
  · exact hasNonnegCoeffs_multisect_three_zero_of_conjecture21For (h21.for_mem (by decide)) hn
  · exact hasNonnegCoeffs_multisect_three_zero_of_conjecture21For (h21.for_mem (by decide)) hn

/-- Variant of `problemSection3Item4_of_conjectures` taking `QSeries.CubicBorweinConjecture` in
place of `QSeries.WangKrattenthalerCubicZeroMultisectHypothesis`. -/
theorem problemSection3Item4_of_cubicBorweinConjecture
    (h1 : FirstBorweinHypothesis)
    (h2 : QSeries.WangKrattenthalerSecondBorweinHypothesis)
    (h3 : QSeries.CubicBorweinConjecture)
    (h21 : Conjecture21) :
    ProblemSection3Item4 :=
  problemSection3Item4_of_conjectures h1 h2
    (QSeries.wangKrattenthalerCubicZeroMultisectHypothesis_of_cubicBorweinConjecture h3) h21

end ProblemSection3

end Papers.arxiv_2407_13788
