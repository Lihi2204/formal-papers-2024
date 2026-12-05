module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg S. Alferov, "A Rapidly Converging
   Machin-like Formula for $\pi$", arXiv:2403.09654 (v1), https://arxiv.org/abs/2403.09654v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.MachinFormula
public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Data.Rat.Lemmas

/-!
# Preliminaries on Machin-Like Formulas, Arctangent Evolution, Rounding, and Maclaurin Bounds

This module formalizes the foundational definitions, identities, and preliminary inequalities from
Sections 1, 2, and 7 (Supplement) of Oleg S. Alferov, *A Rapidly Converging Machin-like Formula
for $\pi$* (`arXiv:2403.09654v1`), under standard Lean axioms.

It covers Machin's classical identity, the general `N`-term Machin-like formula predicate and
Lehmer's computational complexity measure via decimal logarithms, rational arctangent addition and
evolution identities, the integer polynomial recurrence for repeated subtraction of a single
unit-fraction arctangent from `π / 4` together with the impossibility of single-term Machin-like
formulas for denominators `q₀ > 1`, floor/ceiling and nearest-integer rounding minimization
properties, alternating Maclaurin polynomial remainder bounds for `Real.arctan`, and the real
exponential limit `(1 + a / x) ^ x → exp a`.

## Main declarations

* `Papers.arxiv_2403_09654.pi_div_four_eq_machin`,
  `Papers.arxiv_2403_09654.IsMachinFormula`,
  `Papers.arxiv_2403_09654.isMachinFormula_iff_isMachinRelation`: Machin's two-term formula and
  the `N`-term Machin-like formula predicate bridged to `Real.IsMachinRelation`.
* `Papers.arxiv_2403_09654.lg`, `Papers.arxiv_2403_09654.lehmerMeasure`,
  `Papers.arxiv_2403_09654.lehmerMeasure_pos`: base-10 logarithm and Lehmer's measure.
* `Papers.arxiv_2403_09654.arctan_div_add_arctan_div`,
  `Papers.arxiv_2403_09654.arctan_div_sub_arctan_div`,
  `Papers.arxiv_2403_09654.arctan_div_sub_arctan_one_div`,
  `Papers.arxiv_2403_09654.arctan_div_add_arctan_one_div`: rational arctangent addition,
  subtraction, and unit-fraction remainder evolution identities.
* `Papers.arxiv_2403_09654.firstStepPair`, `Papers.arxiv_2403_09654.firstStepA`,
  `Papers.arxiv_2403_09654.firstStepB`, `Papers.arxiv_2403_09654.constTermA`,
  `Papers.arxiv_2403_09654.constTermB`, `Papers.arxiv_2403_09654.firstStepA_ne_zero`,
  `Papers.arxiv_2403_09654.firstStep_cross_ne_zero`,
  `Papers.arxiv_2403_09654.pi_div_four_ne_mul_arctan_one_div`: integer recurrence for repeated
  first-term subtraction, non-vanishing invariants, and impossibility of single-term Machin-like
  formulas for `q₀ > 1`.
* `Papers.arxiv_2403_09654.nearestInt`, `Papers.arxiv_2403_09654.nearestInt_eq_round`,
  `Papers.arxiv_2403_09654.abs_nearestInt_sub_le_half`,
  `Papers.arxiv_2403_09654.abs_nearestInt_sub_le`,
  `Papers.arxiv_2403_09654.abs_sub_nearestInt_div_mul_le`: nearest-integer rounding (with exact
  halves rounded up) and distance-minimization corollaries.
* `Papers.arxiv_2403_09654.arctanMaclaurinPoly`,
  `Papers.arxiv_2403_09654.arctan_maclaurin_error`,
  `Papers.arxiv_2403_09654.not_arctan_maclaurin_literal_sum`,
  `Papers.arxiv_2403_09654.arctan_bounds_Ioo`,
  `Papers.arxiv_2403_09654.tendsto_one_add_div_rpow_exp`: alternating Maclaurin remainder bound
  for `Real.arctan`, literal-sum counterexample, cubic/linear bounds on `(0, 1)`, and exponential
  limit.

## Source correspondence

* `rapid.tex`, Section 1 (lines 57–89):
  - Line 62 (Machin's 1706 identity): `pi_div_four_eq_machin`.
  - Eq. (1) (`\mlabel{machin}`): `IsMachinFormula`, `isMachinFormula_iff_isMachinRelation`.
  - Line 19 (`\def\lg{\log_{10}}`) and Eq. (2) (`\mlabel{lehmer}`): `lg`, `lehmerMeasure`,
    `lehmerMeasure_pos`.
* `rapid.tex`, Section 2.1 (lines 96–168) and Section 7 Supplement
  (lines 995–1064):
  - Eq. (3) (`\mlabel{arctan-sum}`): `tan_add_eq`, `tan_sub_eq`, `arctan_div_add_arctan_div`,
    `arctan_div_sub_arctan_div`.
  - Eq. (4) (`\mlabel{unity}`): `pi_div_four_eq_arctan_one_div_one`.
  - Eq. (6) (`\mlabel{evolve}`): `arctan_div_sub_arctan_one_div`, `arctan_div_add_arctan_one_div`.
  - Eq. (12) (`\mlabel{evolve-first-int}`) and Supplement lines 1014–1064: `firstStepPair`,
    `firstStepA`, `firstStepB`, `firstStepA_sq_add_firstStepB_sq`, `constTermPair`, `constTermA`,
    `constTermB`, `dvd_firstStepA_sub_constTermA`, `dvd_firstStepB_sub_constTermB`,
    `firstStepA_ne_zero`, `firstStep_cross_ne_zero`.
  - Fact 1 (`\label{nosingle}`, line 122 & Supplement lines 995–1064):
    `pi_div_four_ne_mul_arctan_one_div`, `pi_div_four_ne_int_mul_arctan_one_div`.
* `rapid.tex`, Section 2.2 (lines 169–217) and Section 7 Supplement
  (lines 1066–1088):
  - Line 180 and Eq. (7) (`\mlabel{floorceil}`): `ceil_eq_neg_floor_neg`,
    `floor_and_ceil_of_mem_int`, `floor_lt_and_lt_ceil_of_not_mem_int`.
  - Eq. (8) (`\mlabel{round-sel}`): `nearestInt`, `nearestInt_eq_round`,
    `nearestInt_eq_floor_add_half`, `nearestInt_intCast_add_half`.
  - Fact 2 (`\label{round}`, line 207 & Supplement lines 1066–1088) and Corollaries 1–2
    (lines 209–216): `abs_nearestInt_sub_le_half`, `abs_nearestInt_sub_le`,
    `isLeast_abs_int_sub`, `abs_sub_nearestInt_div_mul_le`, `isLeast_abs_sub_int_mul`.
* `rapid.tex`, Section 2.3 (lines 218–241) and Section 7 Supplement
  (lines 1091–1113):
  - Fact 3 (`\label{atantaylor}`, Eq. (9) `\mlabel{maclaurin2}`): `arctanMaclaurinPoly`,
    `abs_arctan_sub_arctanMaclaurinPoly_le_of_nonneg`, `arctan_maclaurin_error`,
    `abs_arctan_sub_arctanMaclaurinPoly_le`, `not_arctan_maclaurin_literal_sum`.
  - Fact 3 Corollary (line 230 & Supplement lines 1091–1112): `sub_cube_div_three_lt_arctan`,
    `arctan_lt_self_of_mem_Ioo`, `arctan_bounds_Ioo`.
  - Fact 4 (`\label{limits-exp}`, line 236): `tendsto_one_add_div_rpow_exp`.

## Formalization Notes

* In `arXiv:2403.09654v1`, Section 2.3, Fact 3, Eq. (9) (`\mlabel{maclaurin2}`, `rapid.tex`
  line 225), the Maclaurin polynomial summand is printed with numerator `k^{2k+1}` instead of
  `x^{2k+1}`:
  $$\arctan x = \sum_{k=0}^K (-1)^k \frac{k^{2k+1}}{2k+1} + \varepsilon, \qquad
    |\varepsilon| \le \frac{x^{2K+3}}{2K+3}.$$
  Both the unnumbered Maclaurin series in Section 1 (line 67) and the proof of the Fact 3
  Corollary in Section 7 (Supplement, lines 1096–1106) use the intended variable numerator
  `x^{2k+1}`. The literal `k^{2k+1}` sum is independent of `x` and fails at `x = 1 / 2 ∈ [0, 1)`,
  `K = 1` (`not_arctan_maclaurin_literal_sum`), whereas the intended `x^{2k+1}` formulation holds
  for all `x ≥ 0` (`abs_arctan_sub_arctanMaclaurinPoly_le_of_nonneg`) and in particular on `[0, 1)`
  (`arctan_maclaurin_error`).
-/

@[expose] public section

namespace Papers.arxiv_2403_09654

/-! ### Section 1: Machin-like formulas and Lehmer's measure -/

/-- John Machin's classical two-term arctangent identity
`π / 4 = 4 * arctan (1 / 5) - arctan (1 / 239)`. -/
theorem pi_div_four_eq_machin :
    Real.pi / 4 = 4 * Real.arctan (1 / 5) - Real.arctan (1 / 239) := by
  simpa [one_div] using Real.four_mul_arctan_inv_5_sub_arctan_inv_239.symm

/-- Predicate asserting that integer multipliers `m` and positive natural denominators `q` on
indices `0, …, N` form a Machin-like formula `π / 4 = ∑ k ∈ range (N + 1), m k * arctan (1 / q k)`.
-/
def IsMachinFormula (N : ℕ) (m : ℕ → ℤ) (q : ℕ → ℕ) : Prop :=
  (∀ k ≤ N, 0 < q k) ∧
    Real.pi / 4 = ∑ k ∈ Finset.range (N + 1), (m k : ℝ) * Real.arctan (1 / (q k : ℝ))

/-- Definitional unfolding of `IsMachinFormula`. -/
theorem isMachinFormula_def (N : ℕ) (m : ℕ → ℤ) (q : ℕ → ℕ) :
    IsMachinFormula N m q ↔
      (∀ k ≤ N, 0 < q k) ∧
        Real.pi / 4 = ∑ k ∈ Finset.range (N + 1), (m k : ℝ) * Real.arctan (1 / (q k : ℝ)) :=
  Iff.rfl

/-- Characterization of `IsMachinFormula` via positivity of denominators through `N` and the
`π / 4` arctangent sum identity. -/
@[simp, grind =]
theorem isMachinFormula_iff {N : ℕ} {m : ℕ → ℤ} {q : ℕ → ℕ} :
    IsMachinFormula N m q ↔
      (∀ k ≤ N, 0 < q k) ∧
        Real.pi / 4 = ∑ k ∈ Finset.range (N + 1), (m k : ℝ) * Real.arctan (1 / (q k : ℝ)) :=
  Iff.rfl

/-- Every active denominator `q k` (`k ≤ N`) in a Machin-like formula is strictly positive. -/
theorem IsMachinFormula.pos {N : ℕ} {m : ℕ → ℤ} {q : ℕ → ℕ}
    (h : IsMachinFormula N m q) {k : ℕ} (hk : k ≤ N) : 0 < q k :=
  h.1 k hk

/-- In a Machin-like formula, `π / 4` equals the weighted unit-fraction arctangent sum. -/
theorem IsMachinFormula.pi_div_four_eq {N : ℕ} {m : ℕ → ℤ} {q : ℕ → ℕ}
    (h : IsMachinFormula N m q) :
    Real.pi / 4 = ∑ k ∈ Finset.range (N + 1), (m k : ℝ) * Real.arctan (1 / (q k : ℝ)) :=
  h.2

/-- Equivalence between the range-indexed predicate `IsMachinFormula N m q` and
`Real.IsMachinRelation` restricted to `Fin (N + 1)`. -/
theorem isMachinFormula_iff_isMachinRelation (N : ℕ) (m : ℕ → ℤ) (q : ℕ → ℕ) :
    IsMachinFormula N m q ↔
      Real.IsMachinRelation (fun i : Fin (N + 1) ↦ m i) (fun i : Fin (N + 1) ↦ q i) := by
  have hsum := Fin.sum_univ_eq_sum_range
    (fun k : ℕ ↦ (m k : ℝ) * Real.arctan (1 / (q k : ℝ))) (N + 1)
  rw [isMachinFormula_iff, Real.isMachinRelation_iff, hsum]
  refine and_congr ?_ eq_comm
  exact ⟨fun h i ↦ h i.1 (Nat.lt_succ_iff.mp i.2),
    fun h k hk ↦ h ⟨k, Nat.lt_succ_of_le hk⟩⟩

/-- Base-10 logarithm `lg x = log₁₀ x` on real numbers. -/
noncomputable def lg (x : ℝ) : ℝ := Real.logb 10 x

/-- Definitional unfolding of the base-10 logarithm `lg`. -/
theorem lg_def (x : ℝ) : lg x = Real.logb 10 x := rfl

/-- The base-10 logarithm of `10` is `1`. -/
@[simp, grind =]
theorem lg_ten : lg 10 = 1 := Real.logb_self_eq_one (by norm_num)

/-- The base-10 logarithm of `1` is `0`. -/
@[simp, grind =]
theorem lg_one : lg 1 = 0 := Real.logb_one

/-- For `1 < x`, the base-10 logarithm `lg x` is strictly positive. -/
theorem lg_pos {x : ℝ} (hx : 1 < x) : 0 < lg x :=
  div_pos (Real.log_pos hx) (Real.log_pos (by norm_num))

/-- Base-10 logarithm of a product of positive real numbers. -/
theorem lg_mul {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : lg (x * y) = lg x + lg y :=
  Real.logb_mul hx.ne' hy.ne'

/-- Base-10 logarithm of a natural power of a positive real number. -/
theorem lg_pow {x : ℝ} (hx : 0 < x) (n : ℕ) : lg (x ^ n) = (n : ℝ) * lg x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, lg_mul (pow_pos hx n) hx, ih]; push_cast; ring

/-- Strict monotonicity of the base-10 logarithm `lg` on `(0, ∞)`. -/
theorem lg_lt_lg {x y : ℝ} (hx : 0 < x) (hxy : x < y) : lg x < lg y :=
  div_lt_div_of_pos_right (Real.log_lt_log hx hxy) (Real.log_pos (by norm_num))

/-- Monotonicity of the base-10 logarithm `lg` on `(0, ∞)`. -/
theorem lg_le_lg {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : lg x ≤ lg y :=
  div_le_div_of_nonneg_right (Real.log_le_log hx hxy) (Real.log_pos (by norm_num)).le

/-- Lehmer's measure `λ = ∑ k ∈ range (N + 1), 1 / lg (q k)` of a Machin-like denominator sequence
`q` of degree `N`. -/
noncomputable def lehmerMeasure (N : ℕ) (q : ℕ → ℕ) : ℝ :=
  ∑ k ∈ Finset.range (N + 1), 1 / lg (q k)

/-- Definitional unfolding of `lehmerMeasure`. -/
theorem lehmerMeasure_def (N : ℕ) (q : ℕ → ℕ) :
    lehmerMeasure N q = ∑ k ∈ Finset.range (N + 1), 1 / lg (q k) := rfl

/-- Lehmer's measure of a single-term sequence (`N = 0`). -/
@[simp, grind =]
theorem lehmerMeasure_zero (q : ℕ → ℕ) : lehmerMeasure 0 q = 1 / lg (q 0) := by
  simp [lehmerMeasure]

/-- Stepwise expansion of `lehmerMeasure` from `N` to `N + 1`. -/
theorem lehmerMeasure_succ (N : ℕ) (q : ℕ → ℕ) :
    lehmerMeasure (N + 1) q = lehmerMeasure N q + 1 / lg (q (N + 1)) :=
  Finset.sum_range_succ _ (N + 1)

/-- Lehmer's measure is strictly positive whenever all denominators `q k` (`k ≤ N`) exceed `1`. -/
theorem lehmerMeasure_pos {N : ℕ} {q : ℕ → ℕ} (hq : ∀ k ≤ N, 1 < q k) :
    0 < lehmerMeasure N q := by
  refine Finset.sum_pos (fun k hk ↦ ?_) ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
  have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  exact one_div_pos.mpr (lg_pos (by exact_mod_cast hq k hkN))

/-! ### Section 2.1 and Supplement: Arctangent evolution and single-term impossibility -/

/-- Tangent addition formula away from poles of `cos`. -/
theorem tan_add_eq {α β : ℝ} (hα : Real.cos α ≠ 0) (hβ : Real.cos β ≠ 0) :
    Real.tan (α + β) = (Real.tan α + Real.tan β) / (1 - Real.tan α * Real.tan β) :=
  Real.tan_add' ⟨fun k hk ↦ hα (Real.cos_eq_zero_iff.mpr ⟨k, hk⟩),
    fun l hl ↦ hβ (Real.cos_eq_zero_iff.mpr ⟨l, hl⟩)⟩

/-- Tangent subtraction formula away from poles of `cos`. -/
theorem tan_sub_eq {α β : ℝ} (hα : Real.cos α ≠ 0) (hβ : Real.cos β ≠ 0) :
    Real.tan (α - β) = (Real.tan α - Real.tan β) / (1 + Real.tan α * Real.tan β) :=
  Real.tan_sub' ⟨fun k hk ↦ hα (Real.cos_eq_zero_iff.mpr ⟨k, hk⟩),
    fun l hl ↦ hβ (Real.cos_eq_zero_iff.mpr ⟨l, hl⟩)⟩

/-- Addition of two rational-form arctangents on the principal branch `(a / b) * (c / d) < 1`. -/
theorem arctan_div_add_arctan_div {a b c d : ℝ} (hb : b ≠ 0) (hd : d ≠ 0)
    (hbranch : (a / b) * (c / d) < 1) :
    Real.arctan (a / b) + Real.arctan (c / d) =
      Real.arctan ((a * d + b * c) / (b * d - a * c)) := by
  rw [Real.arctan_add hbranch]; congr 1; field_simp

/-- Subtraction of two rational-form arctangents on the principal branch
`-1 < (a / b) * (c / d)`. -/
theorem arctan_div_sub_arctan_div {a b c d : ℝ} (hb : b ≠ 0) (hd : d ≠ 0)
    (hbranch : -1 < (a / b) * (c / d)) :
    Real.arctan (a / b) - Real.arctan (c / d) =
      Real.arctan ((a * d - b * c) / (b * d + a * c)) := by
  have hneg : -(c / d) = (-c) / d := (neg_div d c).symm
  have hb' : (a / b) * ((-c) / d) < 1 := by rw [← hneg]; linarith
  rw [sub_eq_add_neg, ← Real.arctan_neg, hneg, arctan_div_add_arctan_div hb hd hb']
  congr 1; ring

/-- Single-term unity Machin-like identity `π / 4 = arctan (1 / 1)`. -/
theorem pi_div_four_eq_arctan_one_div_one : Real.pi / 4 = Real.arctan (1 / 1) := by
  rw [div_one, Real.arctan_one]

/-- Remainder evolution when subtracting a positive unit-fraction arctangent `arctan (1 / q)` from
`arctan (A / B)`. -/
theorem arctan_div_sub_arctan_one_div {A B q : ℝ} (hB : 0 < B) (hq : 0 < q)
    (hbranch : -(B * q) < A) :
    Real.arctan (A / B) - Real.arctan (1 / q) =
      Real.arctan ((q * A - B) / (q * B + A)) := by
  have hb' : -1 < (A / B) * (1 / q) := by
    rw [div_mul_div_comm, mul_one, lt_div_iff₀ (mul_pos hB hq)]; linarith
  rw [arctan_div_sub_arctan_div hB.ne' hq.ne' hb']; congr 1; ring

/-- Remainder evolution when adding a positive unit-fraction arctangent `arctan (1 / q)` to
`arctan (A / B)`. -/
theorem arctan_div_add_arctan_one_div {A B q : ℝ} (hB : 0 < B) (hq : 0 < q)
    (hbranch : A < B * q) :
    Real.arctan (A / B) + Real.arctan (1 / q) =
      Real.arctan ((q * A + B) / (q * B - A)) := by
  have hb' : (A / B) * (1 / q) < 1 := by
    rw [div_mul_div_comm, mul_one, div_lt_one (mul_pos hB hq)]; exact hbranch
  rw [arctan_div_add_arctan_div hB.ne' hq.ne' hb']; congr 1; ring

/-- Integer numerator-denominator pair `(a_k, b_k)` generated by repeatedly subtracting
`arctan (1 / q₀)` starting from `(1, 1)`. -/
def firstStepPair (q₀ : ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, 1)
  | k + 1 => let p := firstStepPair q₀ k; (q₀ * p.1 - p.2, q₀ * p.2 + p.1)

/-- Integer numerator sequence `a_k` for repeated subtraction of `arctan (1 / q₀)` from
`arctan (1 / 1)`. -/
def firstStepA (q₀ : ℤ) (k : ℕ) : ℤ := (firstStepPair q₀ k).1

/-- Integer denominator sequence `b_k` for repeated subtraction of `arctan (1 / q₀)` from
`arctan (1 / 1)`. -/
def firstStepB (q₀ : ℤ) (k : ℕ) : ℤ := (firstStepPair q₀ k).2

/-- Definitional unfolding of `firstStepA` as the first projection of `firstStepPair`. -/
theorem firstStepA_def (q₀ : ℤ) (k : ℕ) : firstStepA q₀ k = (firstStepPair q₀ k).1 := rfl

/-- Definitional unfolding of `firstStepB` as the second projection of `firstStepPair`. -/
theorem firstStepB_def (q₀ : ℤ) (k : ℕ) : firstStepB q₀ k = (firstStepPair q₀ k).2 := rfl

/-- Initial value `a_0 = 1` of `firstStepA`. -/
@[simp, grind =]
theorem firstStepA_zero (q₀ : ℤ) : firstStepA q₀ 0 = 1 := rfl

/-- Initial value `b_0 = 1` of `firstStepB`. -/
@[simp, grind =]
theorem firstStepB_zero (q₀ : ℤ) : firstStepB q₀ 0 = 1 := rfl

/-- Recurrence `a_{k+1} = q₀ * a_k - b_k` for `firstStepA`. -/
@[simp, grind =]
theorem firstStepA_succ (q₀ : ℤ) (k : ℕ) :
    firstStepA q₀ (k + 1) = q₀ * firstStepA q₀ k - firstStepB q₀ k := rfl

/-- Recurrence `b_{k+1} = q₀ * b_k + a_k` for `firstStepB`. -/
@[simp, grind =]
theorem firstStepB_succ (q₀ : ℤ) (k : ℕ) :
    firstStepB q₀ (k + 1) = q₀ * firstStepB q₀ k + firstStepA q₀ k := rfl

/-- Gaussian-integer norm invariant `a_k^2 + b_k^2 = 2 * (q₀^2 + 1)^k` for the first-step
recurrence. -/
theorem firstStepA_sq_add_firstStepB_sq (q₀ : ℤ) (k : ℕ) :
    firstStepA q₀ k ^ 2 + firstStepB q₀ k ^ 2 = 2 * (q₀ ^ 2 + 1) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      firstStepA q₀ (k + 1) ^ 2 + firstStepB q₀ (k + 1) ^ 2
          = (q₀ ^ 2 + 1) * (firstStepA q₀ k ^ 2 + firstStepB q₀ k ^ 2) := by
            rw [firstStepA_succ, firstStepB_succ]; ring
      _ = 2 * (q₀ ^ 2 + 1) ^ (k + 1) := by rw [ih, pow_succ]; ring

/-- Pair `(a_n^0, b_n^0)` of constant terms (in the indeterminate `q₀`) of `(a_n(q₀), b_n(q₀))`. -/
def constTermPair : ℕ → ℤ × ℤ
  | 0 => (1, 1)
  | n + 1 => (-(constTermPair n).2, (constTermPair n).1)

/-- Constant-term sequence `a_n^0` of `firstStepA q₀ n` modulo `q₀`. -/
def constTermA (n : ℕ) : ℤ := (constTermPair n).1

/-- Constant-term sequence `b_n^0` of `firstStepB q₀ n` modulo `q₀`. -/
def constTermB (n : ℕ) : ℤ := (constTermPair n).2

/-- Definitional unfolding of `constTermA`. -/
theorem constTermA_def (n : ℕ) : constTermA n = (constTermPair n).1 := rfl

/-- Definitional unfolding of `constTermB`. -/
theorem constTermB_def (n : ℕ) : constTermB n = (constTermPair n).2 := rfl

/-- Initial constant term `a_0^0 = 1`. -/
@[simp, grind =]
theorem constTermA_zero : constTermA 0 = 1 := rfl

/-- Initial constant term `b_0^0 = 1`. -/
@[simp, grind =]
theorem constTermB_zero : constTermB 0 = 1 := rfl

/-- Step recurrence `a_{n+1}^0 = -b_n^0` for `constTermA`. -/
@[simp, grind =]
theorem constTermA_succ (n : ℕ) : constTermA (n + 1) = -constTermB n := rfl

/-- Step recurrence `b_{n+1}^0 = a_n^0` for `constTermB`. -/
@[simp, grind =]
theorem constTermB_succ (n : ℕ) : constTermB (n + 1) = constTermA n := rfl

/-- Period-4 invariance `a_{n+4}^0 = a_n^0` of `constTermA`. -/
theorem constTermA_add_four (n : ℕ) : constTermA (n + 4) = constTermA n := by
  change constTermA (n + 1 + 1 + 1 + 1) = constTermA n; simp

/-- Period-4 invariance `b_{n+4}^0 = b_n^0` of `constTermB`. -/
theorem constTermB_add_four (n : ℕ) : constTermB (n + 4) = constTermB n := by
  change constTermB (n + 1 + 1 + 1 + 1) = constTermB n; simp

private lemma abs_constTermA_and_B (n : ℕ) : |constTermA n| = 1 ∧ |constTermB n| = 1 := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih.1, ih.2]

/-- Every constant term `constTermA n` has absolute value `1`. -/
theorem abs_constTermA (n : ℕ) : |constTermA n| = 1 := (abs_constTermA_and_B n).1

/-- Every constant term `constTermA n` has square `1`. -/
theorem constTermA_sq (n : ℕ) : constTermA n ^ 2 = 1 := by
  rw [← sq_abs, abs_constTermA, one_pow]

private lemma dvd_firstStep_sub_constTerm (q₀ : ℤ) (n : ℕ) :
    q₀ ∣ firstStepA q₀ n - constTermA n ∧ q₀ ∣ firstStepB q₀ n - constTermB n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases ih with ⟨hA, hB⟩
    constructor
    · have heq : firstStepA q₀ (n + 1) - constTermA (n + 1) =
          q₀ * firstStepA q₀ n - (firstStepB q₀ n - constTermB n) := by
        rw [firstStepA_succ, constTermA_succ]
        ring
      rw [heq]
      exact dvd_sub (dvd_mul_right q₀ _) hB
    · have heq : firstStepB q₀ (n + 1) - constTermB (n + 1) =
          q₀ * firstStepB q₀ n + (firstStepA q₀ n - constTermA n) := by
        rw [firstStepB_succ, constTermB_succ]
        ring
      rw [heq]
      exact dvd_add (dvd_mul_right q₀ _) hA

/-- Congruence `firstStepA q₀ n ≡ constTermA n (mod q₀)`. -/
theorem dvd_firstStepA_sub_constTermA (q₀ : ℤ) (n : ℕ) :
    q₀ ∣ firstStepA q₀ n - constTermA n :=
  (dvd_firstStep_sub_constTerm q₀ n).1

/-- Congruence `firstStepB q₀ n ≡ constTermB n (mod q₀)`. -/
theorem dvd_firstStepB_sub_constTermB (q₀ : ℤ) (n : ℕ) :
    q₀ ∣ firstStepB q₀ n - constTermB n :=
  (dvd_firstStep_sub_constTerm q₀ n).2

/-- For every integer `q₀ > 1` and step `n`, the numerator `firstStepA q₀ n` is nonzero. -/
theorem firstStepA_ne_zero {q₀ : ℤ} (hq₀ : 1 < q₀) (n : ℕ) : firstStepA q₀ n ≠ 0 := by
  intro hzero
  have hdvd : q₀ ∣ constTermA n := by
    have h := dvd_firstStepA_sub_constTermA q₀ n
    rw [hzero, zero_sub, dvd_neg] at h
    exact h
  obtain ⟨c, hc⟩ := hdvd
  have habs : (1 : ℤ) = q₀ * |c| := by
    have h1 := congrArg abs hc
    rw [abs_constTermA, abs_mul, abs_of_pos (by omega)] at h1
    exact h1
  rcases (abs_nonneg c).eq_or_lt with hc0 | hc_pos
  · rw [← hc0, mul_zero] at habs
    norm_num at habs
  · nlinarith

/-- For every integer `q₀ > 1` and step `k`, the cross-sum
`a_k * b_{k+1} + a_{k+1} * b_k` comparing adjacent remainder magnitudes is nonzero. -/
theorem firstStep_cross_ne_zero {q₀ : ℤ} (hq₀ : 1 < q₀) (k : ℕ) :
    firstStepA q₀ k * firstStepB q₀ (k + 1) + firstStepA q₀ (k + 1) * firstStepB q₀ k ≠ 0 := by
  intro hcross
  set ak := firstStepA q₀ k
  set bk := firstStepB q₀ k
  set ak1 := firstStepA q₀ (k + 1)
  set bk1 := firstStepB q₀ (k + 1)
  have hnorm_k : ak ^ 2 + bk ^ 2 = 2 * (q₀ ^ 2 + 1) ^ k :=
    firstStepA_sq_add_firstStepB_sq q₀ k
  have hnorm_k1 : ak1 ^ 2 + bk1 ^ 2 = 2 * (q₀ ^ 2 + 1) ^ (k + 1) :=
    firstStepA_sq_add_firstStepB_sq q₀ (k + 1)
  have hdiff : ak ^ 2 * (ak1 ^ 2 + bk1 ^ 2) - ak1 ^ 2 * (ak ^ 2 + bk ^ 2) = 0 := by
    calc
      ak ^ 2 * (ak1 ^ 2 + bk1 ^ 2) - ak1 ^ 2 * (ak ^ 2 + bk ^ 2)
          = (ak * bk1 - ak1 * bk) * (ak * bk1 + ak1 * bk) := by ring
      _ = 0 := by rw [hcross, mul_zero]
  have hfac : (2 * (q₀ ^ 2 + 1) ^ k) * (ak ^ 2 * (q₀ ^ 2 + 1) - ak1 ^ 2) = 0 := by
    calc
      (2 * (q₀ ^ 2 + 1) ^ k) * (ak ^ 2 * (q₀ ^ 2 + 1) - ak1 ^ 2)
          = ak ^ 2 * (2 * (q₀ ^ 2 + 1) ^ (k + 1)) - ak1 ^ 2 * (2 * (q₀ ^ 2 + 1) ^ k) := by
            rw [pow_succ (q₀ ^ 2 + 1) k]
            ring
      _ = ak ^ 2 * (ak1 ^ 2 + bk1 ^ 2) - ak1 ^ 2 * (ak ^ 2 + bk ^ 2) := by
            rw [hnorm_k, hnorm_k1]
      _ = 0 := hdiff
  have hpos : 2 * (q₀ ^ 2 + 1) ^ k ≠ 0 := by positivity
  have hsq_int : ak ^ 2 * (q₀ ^ 2 + 1) = ak1 ^ 2 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hpos)
  have hak_ne : (ak : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (firstStepA_ne_zero hq₀ k)
  let u : ℕ := q₀.natAbs
  have hu_eq : (u : ℤ) = q₀ := Int.natAbs_of_nonneg (by omega)
  have hsq_rat : IsSquare ((u ^ 2 + 1 : ℕ) : ℚ) := by
    refine ⟨(ak1 : ℚ) / (ak : ℚ), ?_⟩
    have hq : (ak : ℚ) ^ 2 * ((u ^ 2 + 1 : ℕ) : ℚ) = (ak1 : ℚ) ^ 2 := by
      have hcast : ((u ^ 2 + 1 : ℕ) : ℤ) = q₀ ^ 2 + 1 := by
        push_cast [hu_eq]
        rfl
      exact_mod_cast hcast.symm ▸ hsq_int
    field_simp
    linarith
  obtain ⟨s, hs⟩ := Rat.isSquare_natCast_iff.mp hsq_rat
  have hu_gt : 1 < u := by omega
  rcases le_or_gt s u with hsu | hus
  · have hle : s * s ≤ u * u := Nat.mul_le_mul hsu hsu
    nlinarith
  · have hge : (u + 1) * (u + 1) ≤ s * s := Nat.mul_le_mul hus hus
    nlinarith

/-- No single-term Machin-like formula `π / 4 = m * arctan (1 / q₀)` exists for natural numbers `m`
and `q₀ > 1`. -/
theorem pi_div_four_ne_mul_arctan_one_div (m q₀ : ℕ) (hq₀ : 1 < q₀) :
    Real.pi / 4 ≠ (m : ℝ) * Real.arctan (1 / (q₀ : ℝ)) := by
  intro heq
  rcases m.eq_zero_or_pos with rfl | hm_pos
  · have hpi : 0 < Real.pi / 4 := by positivity
    simp only [Nat.cast_zero, zero_mul] at heq
    linarith
  · have hq_pos : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr (by omega)
    set q : ℝ := (q₀ : ℝ)
    have hatan_pos : 0 < Real.arctan (1 / q) := Real.arctan_pos.mpr (one_div_pos.mpr hq_pos)
    have hstep : ∀ k ≤ m, 0 < firstStepB (q₀ : ℤ) k ∧
        Real.pi / 4 - (k : ℝ) * Real.arctan (1 / q) =
          Real.arctan ((firstStepA (q₀ : ℤ) k : ℝ) / (firstStepB (q₀ : ℤ) k : ℝ)) := by
      intro k
      induction k with
      | zero =>
        intro _
        refine ⟨by simp, ?_⟩
        rw [Nat.cast_zero, zero_mul, sub_zero, firstStepA_zero, firstStepB_zero, Int.cast_one,
          pi_div_four_eq_arctan_one_div_one]
      | succ k ih =>
        intro hk1
        obtain ⟨hBk, hrem⟩ := ih (Nat.le_of_succ_le hk1)
        have hkm : (k : ℝ) < (m : ℝ) := by exact_mod_cast hk1
        have hrem_pos : 0 < Real.pi / 4 - (k : ℝ) * Real.arctan (1 / q) := by
          rw [heq]
          nlinarith
        rw [hrem] at hrem_pos
        have hdiv_pos : 0 < (firstStepA (q₀ : ℤ) k : ℝ) / (firstStepB (q₀ : ℤ) k : ℝ) :=
          Real.arctan_pos.mp hrem_pos
        have hBk_real : 0 < (firstStepB (q₀ : ℤ) k : ℝ) := Int.cast_pos.mpr hBk
        have hAk_real : 0 < (firstStepA (q₀ : ℤ) k : ℝ) := by
          have := mul_pos hdiv_pos hBk_real
          rwa [div_mul_cancel₀ _ hBk_real.ne'] at this
        have hAk : 0 < firstStepA (q₀ : ℤ) k := Int.cast_pos.mp hAk_real
        have hBk1 : 0 < firstStepB (q₀ : ℤ) (k + 1) := by
          rw [firstStepB_succ]
          have hq0_int : (1 : ℤ) < (q₀ : ℤ) := by exact_mod_cast hq₀
          nlinarith
        refine ⟨hBk1, ?_⟩
        have hbranch : -((firstStepB (q₀ : ℤ) k : ℝ) * q) < (firstStepA (q₀ : ℤ) k : ℝ) := by
          have := mul_pos hBk_real hq_pos
          linarith
        calc
          Real.pi / 4 - ((k + 1 : ℕ) : ℝ) * Real.arctan (1 / q)
              = (Real.pi / 4 - (k : ℝ) * Real.arctan (1 / q)) - Real.arctan (1 / q) := by
                push_cast
                ring
          _ = Real.arctan ((firstStepA (q₀ : ℤ) k : ℝ) / (firstStepB (q₀ : ℤ) k : ℝ)) -
                Real.arctan (1 / q) := by rw [hrem]
          _ = Real.arctan (((firstStepA (q₀ : ℤ) (k + 1) : ℝ)) /
                (firstStepB (q₀ : ℤ) (k + 1) : ℝ)) := by
                rw [arctan_div_sub_arctan_one_div hBk_real hq_pos hbranch,
                  firstStepA_succ, firstStepB_succ]
                push_cast
                rfl
    obtain ⟨hBm, hrem_m⟩ := hstep m le_rfl
    rw [heq, sub_self] at hrem_m
    have hdiv_zero : (firstStepA (q₀ : ℤ) m : ℝ) / (firstStepB (q₀ : ℤ) m : ℝ) = 0 :=
      Real.arctan_eq_zero_iff.mp hrem_m.symm
    have hBm_ne : (firstStepB (q₀ : ℤ) m : ℝ) ≠ 0 := (Int.cast_pos.mpr hBm).ne'
    have hAm_zero : firstStepA (q₀ : ℤ) m = 0 :=
      Int.cast_eq_zero.mp ((div_eq_zero_iff.mp hdiv_zero).resolve_right hBm_ne)
    exact firstStepA_ne_zero (by exact_mod_cast hq₀) m hAm_zero

/-- No single-term Machin-like formula `π / 4 = m * arctan (1 / q₀)` exists for any integer `m` and
natural denominator `q₀ > 1`. -/
theorem pi_div_four_ne_int_mul_arctan_one_div (m : ℤ) {q₀ : ℕ} (hq₀ : 1 < q₀) :
    Real.pi / 4 ≠ (m : ℝ) * Real.arctan (1 / (q₀ : ℝ)) := by
  rcases le_or_gt 0 m with hm | hm
  · have hm_eq : (m : ℝ) = (m.toNat : ℝ) := by
      exact_mod_cast (Int.toNat_of_nonneg hm).symm
    rw [hm_eq]
    exact pi_div_four_ne_mul_arctan_one_div m.toNat q₀ hq₀
  · intro heq
    have hm_neg : (m : ℝ) < 0 := Int.cast_lt_zero.mpr hm
    have hatan_pos : 0 < Real.arctan (1 / (q₀ : ℝ)) :=
      Real.arctan_pos.mpr (one_div_pos.mpr (by positivity))
    have hpi_pos : 0 < Real.pi / 4 := by positivity
    nlinarith

/-! ### Section 2.2 and Supplement: Floor, ceiling, and nearest integer -/

/-- Expression of the ceiling function via the floor of the negation: `⌈x⌉ = -⌊-x⌋`. -/
theorem ceil_eq_neg_floor_neg (x : ℝ) : ⌈x⌉ = -⌊-x⌋ := by
  rw [Int.floor_neg, neg_neg]

/-- At integer points `x ∈ ℤ`, floor and ceiling both coincide with `x`. -/
theorem floor_and_ceil_of_mem_int {x : ℝ} (hx : ∃ z : ℤ, x = z) :
    (⌊x⌋ : ℝ) = x ∧ x = (⌈x⌉ : ℝ) := by
  obtain ⟨z, rfl⟩ := hx
  simp

/-- At non-integer real numbers `x ∉ ℤ`, `⌊x⌋ < x < ⌈x⌉` and `⌈x⌉ = ⌊x⌋ + 1`. -/
theorem floor_lt_and_lt_ceil_of_not_mem_int {x : ℝ} (hx : ¬ ∃ z : ℤ, x = z) :
    (⌊x⌋ : ℝ) < x ∧ x < (⌈x⌉ : ℝ) ∧ ⌈x⌉ = ⌊x⌋ + 1 := by
  have hfl : (⌊x⌋ : ℝ) < x :=
    (Int.floor_le x).lt_of_ne fun h ↦ hx ⟨⌊x⌋, h.symm⟩
  have hcl : x < (⌈x⌉ : ℝ) :=
    (Int.le_ceil x).lt_of_ne fun h ↦ hx ⟨⌈x⌉, h⟩
  have hle1 : ⌊x⌋ + 1 ≤ ⌈x⌉ := Int.add_one_le_iff.mpr (Int.lt_ceil.mpr hfl)
  have hle2 : ⌈x⌉ ≤ ⌊x⌋ + 1 :=
    Int.ceil_le.mpr (by exact_mod_cast (Int.lt_floor_add_one x).le)
  exact ⟨hfl, hcl, le_antisymm hle2 hle1⟩

/-- Nearest integer `⌊x⌉` to `x : ℝ`, choosing whichever of `⌊x⌋` and `⌈x⌉` is strictly closer to
`x` and rounding exact halves upward to `⌈x⌉`. -/
noncomputable def nearestInt (x : ℝ) : ℤ :=
  if |(⌊x⌋ : ℝ) - x| < |(⌈x⌉ : ℝ) - x| then ⌊x⌋ else ⌈x⌉

/-- Definitional unfolding of `nearestInt`. -/
theorem nearestInt_def (x : ℝ) :
    nearestInt x = if |(⌊x⌋ : ℝ) - x| < |(⌈x⌉ : ℝ) - x| then ⌊x⌋ else ⌈x⌉ :=
  rfl

/-- An integer casts to a fixed point of `nearestInt`. -/
@[simp, grind =]
theorem nearestInt_intCast (z : ℤ) : nearestInt (z : ℝ) = z := by
  simp [nearestInt]

/-- A natural number casts to a fixed point of `nearestInt`. -/
@[simp, grind =]
theorem nearestInt_natCast (n : ℕ) : nearestInt (n : ℝ) = n := by
  exact_mod_cast nearestInt_intCast n

/-- Equivalence of `nearestInt` with Mathlib's `round` function on `ℝ`. -/
theorem nearestInt_eq_round (x : ℝ) : nearestInt x = round x := by
  by_cases hx : ∃ z : ℤ, x = z
  · obtain ⟨z, rfl⟩ := hx
    simp
  · obtain ⟨hfl, hcl, hceil_eq⟩ := floor_lt_and_lt_ceil_of_not_mem_int hx
    have habs_fl : |(⌊x⌋ : ℝ) - x| = Int.fract x := by
      rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hfl), Int.fract]
    have habs_cl : |(⌈x⌉ : ℝ) - x| = 1 - Int.fract x := by
      rw [abs_of_pos (sub_pos.mpr hcl), hceil_eq, Int.cast_add, Int.cast_one, Int.fract]
      ring
    have hiff : (|(⌊x⌋ : ℝ) - x| < |(⌈x⌉ : ℝ) - x|) ↔ 2 * Int.fract x < 1 := by
      rw [habs_fl, habs_cl]
      constructor <;> intro h <;> linarith
    simp only [nearestInt_def, round, hiff]

/-- Characterization of `nearestInt x` as `⌊x + 1 / 2⌋`. -/
theorem nearestInt_eq_floor_add_half (x : ℝ) : nearestInt x = ⌊x + 1 / 2⌋ := by
  rw [nearestInt_eq_round, round_eq]

/-- Exact half-integers `z + 1 / 2` round upward to `z + 1` under `nearestInt`. -/
theorem nearestInt_intCast_add_half (z : ℤ) : nearestInt ((z : ℝ) + 1 / 2) = z + 1 := by
  rw [nearestInt_eq_floor_add_half]
  have heq : (z : ℝ) + 1 / 2 + 1 / 2 = ((z + 1 : ℤ) : ℝ) := by
    push_cast
    ring
  rw [heq, Int.floor_intCast]

/-- The distance between any real number `x` and its nearest integer `nearestInt x` is at most
`1 / 2`. -/
theorem abs_nearestInt_sub_le_half (x : ℝ) : |(nearestInt x : ℝ) - x| ≤ 1 / 2 := by
  rw [nearestInt_eq_round, abs_sub_comm]
  exact abs_sub_round x

/-- Strict lower bound `x - 1 / 2 < nearestInt x` (since exact halves round upward). -/
theorem sub_half_lt_nearestInt (x : ℝ) : x - 1 / 2 < (nearestInt x : ℝ) := by
  rw [nearestInt_eq_round]
  exact sub_half_lt_round x

/-- Lower bound `x - 1 / 2 ≤ nearestInt x`. -/
theorem sub_half_le_nearestInt (x : ℝ) : x - 1 / 2 ≤ (nearestInt x : ℝ) :=
  (sub_half_lt_nearestInt x).le

/-- Upper bound `nearestInt x ≤ x + 1 / 2`. -/
theorem nearestInt_le_add_half (x : ℝ) : (nearestInt x : ℝ) ≤ x + 1 / 2 := by
  rw [nearestInt_eq_round]
  exact round_le_add_half x

/-- Among all integers `y : ℤ`, `nearestInt x` minimizes the distance `|y - x|`. -/
theorem abs_nearestInt_sub_le (x : ℝ) (y : ℤ) : |(nearestInt x : ℝ) - x| ≤ |(y : ℝ) - x| := by
  rw [nearestInt_eq_round, abs_sub_comm (round x : ℝ) x, abs_sub_comm (y : ℝ) x]
  exact round_le x y

/-- `|(nearestInt x : ℝ) - x|` is the least element of `{|y - x| | y : ℤ}`. -/
theorem isLeast_abs_int_sub (x : ℝ) :
    IsLeast ((fun y : ℤ ↦ |(y : ℝ) - x|) '' Set.univ) |(nearestInt x : ℝ) - x| := by
  refine ⟨⟨nearestInt x, Set.mem_univ _, rfl⟩, ?_⟩
  rintro _ ⟨y, -, rfl⟩
  exact abs_nearestInt_sub_le x y

/-- For `b > 0`, choosing `m = nearestInt (a / b)` minimizes `|a - m * b|` over all `m : ℤ`. -/
theorem abs_sub_nearestInt_div_mul_le (a : ℝ) {b : ℝ} (hb : 0 < b) (m : ℤ) :
    |a - (nearestInt (a / b) : ℝ) * b| ≤ |a - (m : ℝ) * b| := by
  have hscale : ∀ k : ℤ, |a - (k : ℝ) * b| = |(k : ℝ) - a / b| * b := by
    intro k
    have heq : a - (k : ℝ) * b = (a / b - (k : ℝ)) * b := by
      field_simp
    rw [heq, abs_mul, abs_of_pos hb, abs_sub_comm]
  rw [hscale, hscale]
  exact mul_le_mul_of_nonneg_right (abs_nearestInt_sub_le (a / b) m) hb.le

/-- For `b > 0`, `|a - nearestInt (a / b) * b|` is the least element of `{|a - m * b| | m : ℤ}`. -/
theorem isLeast_abs_sub_int_mul (a : ℝ) {b : ℝ} (hb : 0 < b) :
    IsLeast ((fun m : ℤ ↦ |a - (m : ℝ) * b|) '' Set.univ)
      |a - (nearestInt (a / b) : ℝ) * b| := by
  refine ⟨⟨nearestInt (a / b), Set.mem_univ _, rfl⟩, ?_⟩
  rintro _ ⟨m, -, rfl⟩
  exact abs_sub_nearestInt_div_mul_le a hb m

/-! ### Section 2.3 and Supplement: Maclaurin remainder bound and exponential limit -/

/-- Degree-`(2 * K + 1)` Maclaurin polynomial `∑ k ∈ range (K + 1), (-1)^k * x^(2k + 1) / (2k + 1)`
of `Real.arctan`. -/
noncomputable def arctanMaclaurinPoly (K : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (K + 1), (-1 : ℝ) ^ k * (x ^ (2 * k + 1) / (2 * k + 1))

/-- Definitional unfolding of `arctanMaclaurinPoly`. -/
theorem arctanMaclaurinPoly_def (K : ℕ) (x : ℝ) :
    arctanMaclaurinPoly K x =
      ∑ k ∈ Finset.range (K + 1), (-1 : ℝ) ^ k * (x ^ (2 * k + 1) / (2 * k + 1)) :=
  rfl

/-- Initial Maclaurin polynomial `arctanMaclaurinPoly 0 x = x`. -/
@[simp, grind =]
theorem arctanMaclaurinPoly_zero (x : ℝ) : arctanMaclaurinPoly 0 x = x := by
  simp [arctanMaclaurinPoly]

/-- Stepwise expansion of `arctanMaclaurinPoly (K + 1) x`. -/
theorem arctanMaclaurinPoly_succ (K : ℕ) (x : ℝ) :
    arctanMaclaurinPoly (K + 1) x =
      arctanMaclaurinPoly K x + (-1 : ℝ) ^ (K + 1) * (x ^ (2 * K + 3) / (2 * (K : ℝ) + 3)) := by
  rw [arctanMaclaurinPoly_def, Finset.sum_range_succ, ← arctanMaclaurinPoly_def]
  have hexp : 2 * (K + 1) + 1 = 2 * K + 3 := by omega
  have hden : (2 * ((K + 1 : ℕ) : ℝ) + 1) = 2 * (K : ℝ) + 3 := by
    push_cast
    ring
  rw [hexp, hden]

private lemma arctanMaclaurinPoly_eval_zero (K : ℕ) : arctanMaclaurinPoly K 0 = 0 := by
  unfold arctanMaclaurinPoly
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [zero_pow (by omega), zero_div, mul_zero]

private lemma geom_alt_sum_sq (K : ℕ) (t : ℝ) :
    (1 + t ^ 2) * (∑ k ∈ Finset.range (K + 1), (-1 : ℝ) ^ k * t ^ (2 * k)) =
      1 - (-1 : ℝ) ^ (K + 1) * t ^ (2 * K + 2) := by
  induction K with
  | zero =>
    simp
  | succ K ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have h1 : 2 * (K + 1) = 2 * K + 2 := by omega
    rw [h1, pow_add t (2 * K + 2) 2, pow_succ (-1 : ℝ) (K + 1)]
    ring

private lemma hasDerivAt_arctanMaclaurinPoly (K : ℕ) (t : ℝ) :
    HasDerivAt (arctanMaclaurinPoly K)
      (∑ k ∈ Finset.range (K + 1), (-1 : ℝ) ^ k * t ^ (2 * k)) t := by
  unfold arctanMaclaurinPoly
  have hterm : ∀ k ∈ Finset.range (K + 1),
      HasDerivAt (fun x : ℝ ↦ (-1 : ℝ) ^ k * (x ^ (2 * k + 1) / (2 * (k : ℝ) + 1)))
        ((-1 : ℝ) ^ k * t ^ (2 * k)) t := by
    intro k _
    have hden : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    have hd := ((hasDerivAt_pow (2 * k + 1) t).div_const (2 * (k : ℝ) + 1)).const_mul ((-1 : ℝ) ^ k)
    convert hd using 1
    have hsub : 2 * k + 1 - 1 = 2 * k := by omega
    rw [hsub]
    push_cast
    field_simp
  exact HasDerivAt.fun_sum hterm

private lemma hasDerivAt_arctan_sub_arctanMaclaurinPoly (K : ℕ) (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.arctan x - arctanMaclaurinPoly K x)
      ((-1 : ℝ) ^ (K + 1) * t ^ (2 * K + 2) / (1 + t ^ 2)) t := by
  have hd :=
    (Real.hasStrictDerivAt_arctan t).hasDerivAt.sub (hasDerivAt_arctanMaclaurinPoly K t)
  convert hd using 1
  have hden : 1 + t ^ 2 ≠ 0 := by positivity
  have hgeom := geom_alt_sum_sq K t
  field_simp
  linarith

/-- Alternating Maclaurin remainder bound `|arctan x - P_K(x)| ≤ x^(2K + 3) / (2K + 3)` for all
nonnegative real numbers `0 ≤ x`. -/
theorem abs_arctan_sub_arctanMaclaurinPoly_le_of_nonneg {x : ℝ} (hx : 0 ≤ x) (K : ℕ) :
    |Real.arctan x - arctanMaclaurinPoly K x| ≤ x ^ (2 * K + 3) / (2 * K + 3) := by
  have hpow_deriv : ∀ t : ℝ,
      HasDerivAt (fun u : ℝ ↦ u ^ (2 * K + 3) / (2 * (K : ℝ) + 3)) (t ^ (2 * K + 2)) t := by
    intro t
    have hden : (2 * (K : ℝ) + 3) ≠ 0 := by positivity
    convert (hasDerivAt_pow (2 * K + 3) t).div_const (2 * (K : ℝ) + 3) using 1
    have hsub : 2 * K + 3 - 1 = 2 * K + 2 := by omega
    rw [hsub]
    push_cast
    field_simp
  have hsign : -1 ≤ (-1 : ℝ) ^ (K + 1) ∧ (-1 : ℝ) ^ (K + 1) ≤ 1 := by
    have habs : |(-1 : ℝ) ^ (K + 1)| ≤ 1 := by simp
    exact abs_le.mp habs
  let g₁ : ℝ → ℝ := fun u ↦
    u ^ (2 * K + 3) / (2 * (K : ℝ) + 3) - (Real.arctan u - arctanMaclaurinPoly K u)
  let g₂ : ℝ → ℝ := fun u ↦
    u ^ (2 * K + 3) / (2 * (K : ℝ) + 3) + (Real.arctan u - arctanMaclaurinPoly K u)
  have hg₁_deriv : ∀ t : ℝ,
      HasDerivAt g₁
        (t ^ (2 * K + 2) * (1 + t ^ 2 - (-1 : ℝ) ^ (K + 1)) / (1 + t ^ 2)) t := by
    intro t
    convert (hpow_deriv t).sub (hasDerivAt_arctan_sub_arctanMaclaurinPoly K t) using 1
    have hden : 1 + t ^ 2 ≠ 0 := by positivity
    field_simp
  have hg₂_deriv : ∀ t : ℝ,
      HasDerivAt g₂
        (t ^ (2 * K + 2) * (1 + t ^ 2 + (-1 : ℝ) ^ (K + 1)) / (1 + t ^ 2)) t := by
    intro t
    convert (hpow_deriv t).add (hasDerivAt_arctan_sub_arctanMaclaurinPoly K t) using 1
    have hden : 1 + t ^ 2 ≠ 0 := by positivity
    field_simp
  have heven : ∀ t : ℝ, 0 ≤ t ^ (2 * K + 2) := fun t ↦ Even.pow_nonneg ⟨K + 1, by omega⟩ t
  have hg₁_mono : Monotone g₁ :=
    monotone_of_deriv_nonneg (fun t ↦ (hg₁_deriv t).differentiableAt) fun t ↦ by
      rw [(hg₁_deriv t).deriv]
      have hnum : 0 ≤ 1 + t ^ 2 - (-1 : ℝ) ^ (K + 1) := by nlinarith [sq_nonneg t, hsign.2]
      have ht := heven t
      positivity
  have hg₂_mono : Monotone g₂ :=
    monotone_of_deriv_nonneg (fun t ↦ (hg₂_deriv t).differentiableAt) fun t ↦ by
      rw [(hg₂_deriv t).deriv]
      have hnum : 0 ≤ 1 + t ^ 2 + (-1 : ℝ) ^ (K + 1) := by nlinarith [sq_nonneg t, hsign.1]
      have ht := heven t
      positivity
  have h1 := hg₁_mono hx
  have h2 := hg₂_mono hx
  have hg₁0 : g₁ 0 = 0 := by
    simp [g₁, arctanMaclaurinPoly_eval_zero, zero_pow (by omega : 2 * K + 3 ≠ 0)]
  have hg₂0 : g₂ 0 = 0 := by
    simp [g₂, arctanMaclaurinPoly_eval_zero, zero_pow (by omega : 2 * K + 3 ≠ 0)]
  rw [hg₁0] at h1
  rw [hg₂0] at h2
  exact abs_le.mpr ⟨by dsimp [g₂] at h2; linarith, by dsimp [g₁] at h1; linarith⟩

/-- Additive Maclaurin decomposition `arctan x = arctanMaclaurinPoly K x + ε` with
`|ε| ≤ x^(2K + 3) / (2K + 3)` for `x ∈ [0, 1)`. -/
theorem arctan_maclaurin_error {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) (K : ℕ) :
    ∃ ε : ℝ, Real.arctan x = arctanMaclaurinPoly K x + ε ∧
      |ε| ≤ x ^ (2 * K + 3) / (2 * K + 3) :=
  ⟨Real.arctan x - arctanMaclaurinPoly K x, by ring,
    abs_arctan_sub_arctanMaclaurinPoly_le_of_nonneg hx.1 K⟩

/-- Maclaurin polynomial remainder bound
`|arctan x - arctanMaclaurinPoly K x| ≤ x^(2K + 3) / (2K + 3)` for `x ∈ [0, 1)`. -/
theorem abs_arctan_sub_arctanMaclaurinPoly_le {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) (K : ℕ) :
    |Real.arctan x - arctanMaclaurinPoly K x| ≤ x ^ (2 * K + 3) / (2 * K + 3) :=
  abs_arctan_sub_arctanMaclaurinPoly_le_of_nonneg hx.1 K

/-- Counterexample showing that replacing `x^(2k + 1)` by the index power `k^(2k + 1)` in the
Maclaurin sum fails at `x = 1 / 2 ∈ [0, 1)`, `K = 1`. -/
theorem not_arctan_maclaurin_literal_sum :
    ¬ ∀ x ∈ Set.Ico (0 : ℝ) 1, ∀ K : ℕ, ∃ ε : ℝ,
      Real.arctan x =
        (∑ k ∈ Finset.range (K + 1), (-1 : ℝ) ^ k * ((k : ℝ) ^ (2 * k + 1) / (2 * k + 1))) + ε ∧
      |ε| ≤ x ^ (2 * K + 3) / (2 * K + 3) := by
  intro h
  obtain ⟨ε, hε_eq, hε_le⟩ := h (1 / 2) (by norm_num) 1
  have hsum :
      (∑ k ∈ Finset.range (1 + 1), (-1 : ℝ) ^ k * ((k : ℝ) ^ (2 * k + 1) / (2 * k + 1))) =
        -(1 / 3) := by
    norm_num [Finset.sum_range_succ]
  rw [hsum] at hε_eq
  have hbound : ε ≤ 1 / 160 := by
    have h1 := (abs_le.mp hε_le).2
    norm_num at h1
    exact h1
  have hatan_pos : 0 < Real.arctan (1 / 2) := Real.arctan_pos.mpr (by norm_num)
  linarith

/-- Strict cubic lower bound `x - x^3 / 3 < arctan x` for `x ∈ (0, 1)`. -/
theorem sub_cube_div_three_lt_arctan {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    x - x ^ 3 / 3 < Real.arctan x := by
  have hbound := (abs_le.mp (abs_arctan_sub_arctanMaclaurinPoly_le_of_nonneg hx.1.le 2)).1
  have hpoly : arctanMaclaurinPoly 2 x = x - x ^ 3 / 3 + x ^ 5 / 5 := by
    rw [arctanMaclaurinPoly_succ, arctanMaclaurinPoly_succ, arctanMaclaurinPoly_zero]
    norm_num
    ring
  rw [hpoly] at hbound
  norm_num at hbound
  have hx_pos : 0 < x := hx.1
  have hx_sq_lt : x ^ 2 < 1 := by nlinarith [hx.1, hx.2]
  have hdiff_pos : 0 < x ^ 5 * (7 - 5 * x ^ 2) / 35 := by
    have hnum : 0 < 7 - 5 * x ^ 2 := by linarith
    positivity
  linarith

/-- Strict linear upper bound `arctan x < x` for `x ∈ (0, 1)`. -/
theorem arctan_lt_self_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    Real.arctan x < x := by
  have hbound := (abs_le.mp (abs_arctan_sub_arctanMaclaurinPoly_le_of_nonneg hx.1.le 1)).2
  have hpoly : arctanMaclaurinPoly 1 x = x - x ^ 3 / 3 := by
    rw [arctanMaclaurinPoly_succ, arctanMaclaurinPoly_zero]
    norm_num
    ring
  rw [hpoly] at hbound
  norm_num at hbound
  have hx_pos : 0 < x := hx.1
  have hx_sq_lt : x ^ 2 < 1 := by nlinarith [hx.1, hx.2]
  have hdiff_pos : 0 < x ^ 3 * (5 - 3 * x ^ 2) / 15 := by
    have hnum : 0 < 5 - 3 * x ^ 2 := by linarith
    positivity
  linarith

/-- Combined two-sided bound `x - x^3 / 3 < arctan x < x` for all `x ∈ (0, 1)`. -/
theorem arctan_bounds_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    x - x ^ 3 / 3 < Real.arctan x ∧ Real.arctan x < x :=
  ⟨sub_cube_div_three_lt_arctan hx, arctan_lt_self_of_mem_Ioo hx⟩

/-- Real exponential limit `(1 + a / x) ^ x → exp a` as `x → ∞`. -/
theorem tendsto_one_add_div_rpow_exp (a : ℝ) :
    Filter.Tendsto (fun x : ℝ ↦ (1 + a / x) ^ x) Filter.atTop (nhds (Real.exp a)) :=
  Real.tendsto_one_add_div_rpow_exp a

end Papers.arxiv_2403_09654
