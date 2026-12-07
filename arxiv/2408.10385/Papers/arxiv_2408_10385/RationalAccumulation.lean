module

/- Source paper attribution (adapted work):
   Adapted from: Maciej Radziejewski, "Forbidden conductors and sequences of ±1s",
   arXiv:2408.10385 (v2), https://arxiv.org/abs/2408.10385v2 (DOI: 10.7169/facm/2121;
   Funct. Approx. Comment. Math. 71(1): 127-136, 2024). Copyright (c) 2024 Maciej
   Radziejewski, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4 formalization adapted from
   the source paper; no endorsement by the original author is implied.
-/

public import Mathlib.NumberTheory.Real.GoldenRatio
public import Papers.arxiv_2408_10385.AlternatingDensity

import Mathlib.Analysis.SpecificLimits.Fibonacci
import Papers.arxiv_2408_10385.LongChain

/-!
# Positive Accumulation Points of Forbidden Rational Conductors

This module formalizes Theorem 2 and Section 4 (*Proof of Theorem 2*) of Maciej Radziejewski,
*Forbidden conductors and sequences of $\pm 1$s* (`arXiv:2408.10385v2`), establishing that the set
of forbidden rational conductors accumulates at $\frac{3 - \sqrt{5}}{2}$ and
$\frac{3 + \sqrt{5}}{2}$ via quadratic units in $\mathbb{Z}[\frac{1 + \sqrt{5}}{2}]$, and proving
that no general length-$5$ non-zero proper loop can yield an accumulation point above
$\frac{3 + \sqrt{5}}{2}$.

## Main declarations

- **Length-$4$ alternating loops and quadratic unit-norm reduction**:
  - `Papers.arxiv_2408_10385.altShiftedSeq_four_sub_one`,
    `Papers.arxiv_2408_10385.isConductorPath_four_alt_iff`,
    `Papers.arxiv_2408_10385.contFracVal_four_alt`, `Papers.arxiv_2408_10385.pathWeight_four_alt`:
    explicit path criterion, continued-fraction value $c + \frac{2 - q}{1 - 3 q + q^2}$, and
    weight $|1 - 3 q + q^2|$ for $\mathbf{m} = (1, -1, 1, -1, c)$ and $q > 0$.
  - `Papers.arxiv_2408_10385.one_sub_three_mul_add_sq_rat_ne_zero`,
    `Papers.arxiv_2408_10385.isConductorPath_rat_four_alt`,
    `Papers.arxiv_2408_10385.contFracVal_rat_four_alt`,
    `Papers.arxiv_2408_10385.pathWeight_rat_four_alt`: rational $q = a / b$ specialization.
  - `Papers.arxiv_2408_10385.isCoprime_quadNorm_num`,
    `Papers.arxiv_2408_10385.exists_four_alt_mem_conductorLoopSet_iff_dvd`,
    `Papers.arxiv_2408_10385.quadNorm_dvd_num_iff_unit`,
    `Papers.arxiv_2408_10385.exists_four_alt_mem_conductorLoopSet_iff_unit`: coprime reduction of
    $(1, -1, 1, -1, c) \in L(a / b)$ to the quadratic unit-norm equation
    $b^2 - 3 a b + a^2 = \pm 1$.
  - `Papers.arxiv_2408_10385.div_pos_of_unit_norm`,
    `Papers.arxiv_2408_10385.div_ne_one_of_unit_norm`,
    `Papers.arxiv_2408_10385.div_ne_two_of_unit_norm`,
    `Papers.arxiv_2408_10385.four_alt_mem_conductorLoopSet_of_unit_norm`,
    `Papers.arxiv_2408_10385.pathWeight_four_alt_of_unit_norm`,
    `Papers.arxiv_2408_10385.div_mem_forbiddenRatConductorSet_of_unit_norm`: sufficient conditions
    producing forbidden rational conductors $a / b$ of loop weight $1 / b^2 \neq 1$ from any
    integers $a, b$ satisfying $b^2 - 3 a b + a^2 = \pm 1$ and $b^2 > 1$.
- **Golden accumulation points and Fibonacci unit families**:
  - `Papers.arxiv_2408_10385.goldenAccUpper`, `Papers.arxiv_2408_10385.goldenAccLower`: the
    quadratic conjugate roots $\omega_1 = \frac{3 + \sqrt{5}}{2}$ and
    $\omega_2 = \frac{3 - \sqrt{5}}{2}$, their relations with `Real.goldenRatio` and
    `Real.goldenConj`, irrationality (`irrational_goldenAccUpper`, `irrational_goldenAccLower`),
    decimal bounds (`abs_goldenAccLower_sub_approx`, `abs_goldenAccUpper_sub_approx`), and norm
    factorization `mul_sub_goldenAcc_eq_quadNorm`.
  - `Papers.arxiv_2408_10385.fib_add_two_sub_mul_goldenAccLower`,
    `Papers.arxiv_2408_10385.fib_quadNorm_eq_neg_one_pow`,
    `Papers.arxiv_2408_10385.sufficient_conditions_of_close_goldenAccUpper`,
    `Papers.arxiv_2408_10385.exists_forbiddenRat_close_goldenAccUpper`,
    `Papers.arxiv_2408_10385.exists_forbiddenRat_close_goldenAccLower`,
    `Papers.arxiv_2408_10385.fib_ratio_upper_mem_forbiddenRatConductorSet`,
    `Papers.arxiv_2408_10385.tendsto_fib_ratio_upper`,
    `Papers.arxiv_2408_10385.fib_ratio_lower_mem_forbiddenRatConductorSet`,
    `Papers.arxiv_2408_10385.tendsto_fib_ratio_lower`: explicit Fibonacci unit constructions
    converging to $\omega_1$ and $\omega_2$ inside `forbiddenRatConductorSet`.
  - `Papers.arxiv_2408_10385.forbiddenRatConductorSet_eq_image_ratCast`,
    `Papers.arxiv_2408_10385.goldenAccLower_mem_derivedSet_forbiddenRatConductorSet`,
    `Papers.arxiv_2408_10385.goldenAccUpper_mem_derivedSet_forbiddenRatConductorSet`,
    `Papers.arxiv_2408_10385.golden_pair_mem_derivedSet_forbiddenRatConductorSet`,
    `Papers.arxiv_2408_10385.golden_subset_derivedSet_forbiddenRatConductorSet`: proof that both
    $\frac{3 - \sqrt{5}}{2}$ and $\frac{3 + \sqrt{5}}{2}$ are accumulation points of forbidden
    rational conductors.
- **Concluding upper bound for general length-$5$ non-zero loops**:
  - `Papers.arxiv_2408_10385.length_five_rat_denom_ne_zero`,
    `Papers.arxiv_2408_10385.contFracVal_rat_length_five`,
    `Papers.arxiv_2408_10385.eq_roots_of_length_five_quad_eq_zero`: general rational formula and
    quadratic root formula for $\mathbf{m} = (m_0, m_1, m_2, m_3, m_4)$.
  - `Papers.arxiv_2408_10385.length_five_root_le_goldenAccUpper`,
    `Papers.arxiv_2408_10385.exists_alt_triple_of_length_five_loop`,
    `Papers.arxiv_2408_10385.length_five_quad_root_le_goldenAccUpper`,
    `Papers.arxiv_2408_10385.eight_thirds_nonzeroProperLoop_witness`: forced alternating $\pm 1$
    triples for $\frac{3 + \sqrt{5}}{2} \le q < 4$ and proof that no length-$5$ non-zero proper
    loop can yield a quadratic denominator root exceeding $\frac{3 + \sqrt{5}}{2}$.

## Source correspondence

- Introduction, Theorem 2 `\label{thm:forbidden-rational-qs-accumulate}` (lines 126–130):
  `abs_goldenAccLower_sub_approx`, `abs_goldenAccUpper_sub_approx`,
  `forbiddenRatConductorSet_eq_image_ratCast`,
  `goldenAccLower_mem_derivedSet_forbiddenRatConductorSet`,
  `goldenAccUpper_mem_derivedSet_forbiddenRatConductorSet`,
  `golden_pair_mem_derivedSet_forbiddenRatConductorSet`,
  `golden_subset_derivedSet_forbiddenRatConductorSet`.
- Section 4 `\label{sec:Proof2}`, length-$4$ alternating formulas and Eqs. `\label{eq:unit-norm}`,
  `\label{eq:sufficient-conditions}` (lines 489–520): `altShiftedSeq_four_sub_one`,
  `isConductorPath_four_alt_iff`, `contFracVal_four_alt`, `pathWeight_four_alt`,
  `one_sub_three_mul_add_sq_rat_ne_zero`, `isConductorPath_rat_four_alt`,
  `contFracVal_rat_four_alt`, `pathWeight_rat_four_alt`, `isCoprime_quadNorm_num`,
  `exists_four_alt_mem_conductorLoopSet_iff_dvd`, `quadNorm_dvd_num_iff_unit`,
  `exists_four_alt_mem_conductorLoopSet_iff_unit`, `div_pos_of_unit_norm`,
  `div_ne_one_of_unit_norm`, `div_ne_two_of_unit_norm`,
  `four_alt_mem_conductorLoopSet_of_unit_norm`, `pathWeight_four_alt_of_unit_norm`,
  `div_mem_forbiddenRatConductorSet_of_unit_norm`.
- Section 4 `\label{sec:Proof2}`, Eq. `\label{eq:unit-norm-rewritten}` and quadratic unit argument
  (lines 521–541): `goldenAccUpper`, `goldenAccLower`, `mul_sub_goldenAcc_eq_quadNorm`,
  `unit_norm_iff_mul_sub_goldenAcc`, `fib_add_two_sub_mul_goldenAccLower`,
  `fib_quadNorm_eq_neg_one_pow`, `sufficient_conditions_of_close_goldenAccUpper`,
  `exists_forbiddenRat_close_goldenAccUpper`, `exists_forbiddenRat_close_goldenAccLower`,
  `fib_ratio_upper_mem_forbiddenRatConductorSet`, `tendsto_fib_ratio_upper`,
  `fib_ratio_lower_mem_forbiddenRatConductorSet`, `tendsto_fib_ratio_lower`.
- Section 4 `\label{sec:Proof2}`, concluding remark on general length-$5$ loops (lines 544–565):
  `length_five_rat_denom_ne_zero`, `contFracVal_rat_length_five`,
  `eq_roots_of_length_five_quad_eq_zero`, `length_five_root_le_goldenAccUpper`,
  `exists_alt_triple_of_length_five_loop`, `length_five_quad_root_le_goldenAccUpper`.

-/

public section

namespace Papers.arxiv_2408_10385

/-! ### 1. Length-4 alternating loops, rational evaluation, and unit-norm reduction -/

section LengthFourAltLoops

/-- The tuple `[1, -1, 1, -1, c]` coincides with the shifted alternating sequence
`altShiftedSeq 4 (c - 1)`. -/
theorem altShiftedSeq_four_sub_one (c : ℤ) :
    altShiftedSeq 4 (c - 1) = [1, -1, 1, -1, c] := by
  have hp4 : altPrefixList 4 = [1, -1, 1, -1] := by
    rw [altPrefixList_succ 3, altPrefixList_succ 2, altPrefixList_succ 1, altPrefixList_succ 0,
      altPrefixList_zero]
    norm_num
  have hlast : (-1 : ℤ) ^ 4 + (c - 1) = c := by ring
  rw [altShiftedSeq_def, hp4, hlast]
  rfl

private theorem aeval_sqrt_altContPoly_one {q : ℝ} :
    Polynomial.aeval (Real.sqrt q) (altContPoly 1) = Real.sqrt q := by
  rw [altContPoly_one, Polynomial.aeval_X]

private theorem aeval_sqrt_altContPoly_two {q : ℝ} (hq : 0 ≤ q) :
    Polynomial.aeval (Real.sqrt q) (altContPoly 2) = 1 - q := by
  rw [altContPoly_two]
  simp only [map_add, map_neg, map_pow, Polynomial.aeval_X, map_one, Real.sq_sqrt hq]
  ring

private theorem aeval_sqrt_altContPoly_three {q : ℝ} (hq : 0 ≤ q) :
    Polynomial.aeval (Real.sqrt q) (altContPoly 3) = Real.sqrt q * (2 - q) := by
  rw [altContPoly_three]
  simp only [map_add, map_neg, map_pow, map_mul, map_ofNat, Polynomial.aeval_X]
  have hpow3 : Real.sqrt q ^ 3 = q * Real.sqrt q := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, Real.sq_sqrt hq]
  rw [hpow3]
  ring

private theorem aeval_sqrt_altContPoly_four {q : ℝ} (hq : 0 ≤ q) :
    Polynomial.aeval (Real.sqrt q) (altContPoly 4) = 1 - 3 * q + q ^ 2 := by
  rw [altContPoly_four]
  simp only [map_add, map_sub, map_pow, map_mul, map_ofNat, Polynomial.aeval_X, map_one]
  have hpow4 : Real.sqrt q ^ 4 = q ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hq]
  rw [hpow4, Real.sq_sqrt hq]
  ring

private theorem aeval_sqrt_altContPoly_five {q : ℝ} (hq : 0 ≤ q) :
    Polynomial.aeval (Real.sqrt q) (altContPoly 5) =
      Real.sqrt q * ((1 - 3 * q + q ^ 2) + (2 - q)) := by
  rw [show (5 : ℕ) = 3 + 2 from rfl, altContPoly_add_two 3]
  simp only [map_add, map_mul, map_pow, map_neg, map_one, Polynomial.aeval_X]
  rw [aeval_sqrt_altContPoly_four hq, aeval_sqrt_altContPoly_three hq]
  ring

/-- For $q > 0$, `[1, -1, 1, -1, c]` is a conductor path for $q$ if and only if
$q \neq 1$, $q \neq 2$, and $1 - 3 q + q^2 \neq 0$. -/
theorem isConductorPath_four_alt_iff {q : ℝ} (hq : 0 < q) (c : ℤ) :
    IsConductorPath q [1, -1, 1, -1, c] ↔ q ≠ 1 ∧ q ≠ 2 ∧ 1 - 3 * q + q ^ 2 ≠ 0 := by
  have hsqrt_ne : Real.sqrt q ≠ 0 := (Real.sqrt_pos_of_pos hq).ne'
  rw [← altShiftedSeq_four_sub_one c, isConductorPath_altShiftedSeq_iff hq 4 (c - 1)]
  constructor
  · intro hall
    have h2 := hall 2 (by decide)
    have h3 := hall 3 (by decide)
    have h4 := hall 4 (by decide)
    rw [aeval_sqrt_altContPoly_two hq.le] at h2
    rw [aeval_sqrt_altContPoly_three hq.le, mul_ne_zero_iff] at h3
    rw [aeval_sqrt_altContPoly_four hq.le] at h4
    exact ⟨fun hq1 ↦ h2 (by linarith), fun hq2 ↦ h3.2 (by linarith), h4⟩
  · rintro ⟨hq1, hq2, hq4⟩ j hj
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hj4⟩
    interval_cases j
    · rw [aeval_sqrt_altContPoly_one]
      exact hsqrt_ne
    · rw [aeval_sqrt_altContPoly_two hq.le]
      exact fun h0 ↦ hq1 (by linarith)
    · rw [aeval_sqrt_altContPoly_three hq.le]
      exact mul_ne_zero hsqrt_ne (fun h0 ↦ hq2 (by linarith))
    · rw [aeval_sqrt_altContPoly_four hq.le]
      exact hq4

/-- For $q > 0$ on a valid path $\mathbf{m} = [1, -1, 1, -1, c]$, the continued-fraction value is
$c(q, \mathbf{m}) = c + \frac{2 - q}{1 - 3 q + q^2}$. -/
theorem contFracVal_four_alt {q : ℝ} (hq : 0 < q) {c : ℤ}
    (h : IsConductorPath q [1, -1, 1, -1, c]) :
    contFracVal q [1, -1, 1, -1, c] = (c : ℝ) + (2 - q) / (1 - 3 * q + q ^ 2) := by
  have hsqrt_ne : Real.sqrt q ≠ 0 := (Real.sqrt_pos_of_pos hq).ne'
  have hq4 : 1 - 3 * q + q ^ 2 ≠ 0 := ((isConductorPath_four_alt_iff hq c).mp h).2.2
  have h' : IsConductorPath q (altShiftedSeq 4 (c - 1)) := by
    rwa [altShiftedSeq_four_sub_one]
  rw [← altShiftedSeq_four_sub_one c, contFracVal_altShiftedSeq hq h',
    aeval_sqrt_altContPoly_five hq.le, aeval_sqrt_altContPoly_four hq.le]
  push_cast
  field_simp [hsqrt_ne, hq4]
  ring

/-- For $q > 0$ on a valid path $\mathbf{m} = [1, -1, 1, -1, c]$, the path weight is
$w(q, \mathbf{m}) = |1 - 3 q + q^2|$. -/
theorem pathWeight_four_alt {q : ℝ} (hq : 0 < q) {c : ℤ}
    (h : IsConductorPath q [1, -1, 1, -1, c]) :
    pathWeight q [1, -1, 1, -1, c] = |1 - 3 * q + q ^ 2| := by
  have h' : IsConductorPath q (altShiftedSeq 4 (c - 1)) := by
    rwa [altShiftedSeq_four_sub_one]
  rw [← altShiftedSeq_four_sub_one c, pathWeight_altShiftedSeq hq h',
    aeval_sqrt_altContPoly_four hq.le]

/-- The quadratic polynomial $1 - 3 x + x^2$ has no rational roots (since its discriminant $5$ is
not a rational square). -/
theorem one_sub_three_mul_add_sq_rat_ne_zero (r : ℚ) :
    1 - 3 * (r : ℝ) + (r : ℝ) ^ 2 ≠ 0 := by
  intro h0
  have hsq : ((2 * r - 3 : ℚ) : ℝ) ^ 2 = 5 := by
    push_cast
    linarith
  have hsqrt : Real.sqrt 5 = ((|2 * r - 3| : ℚ) : ℝ) := by
    rw [← hsq, Real.sqrt_sq_eq_abs]
    push_cast
    rfl
  exact (Nat.Prime.irrational_sqrt (by decide : Nat.Prime 5)).ne_rat |2 * r - 3| hsqrt

private theorem quadNorm_ne_zero_of_ne_zero {a b : ℤ} (hb : b ≠ 0) :
    b ^ 2 - 3 * a * b + a ^ 2 ≠ 0 := by
  intro h0
  have hb_real : (b : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hb
  have hrat := one_sub_three_mul_add_sq_rat_ne_zero ((a : ℚ) / b)
  apply hrat
  have hcast : (b : ℝ) ^ 2 - 3 * (a : ℝ) * b + (a : ℝ) ^ 2 = 0 := by exact_mod_cast h0
  push_cast
  field_simp [hb_real]
  linarith

/-- For positive integers $a, b$ with $a \neq b$ and $a \neq 2 b$, `[1, -1, 1, -1, c]` is a
conductor path for $q = a / b$. -/
theorem isConductorPath_rat_four_alt {a b : ℤ} (ha : 0 < a) (hb : 0 < b)
    (hab1 : a ≠ b) (hab2 : a ≠ 2 * b) (c : ℤ) :
    IsConductorPath ((a : ℝ) / b) [1, -1, 1, -1, c] := by
  have ha_real : (0 : ℝ) < a := Int.cast_pos.mpr ha
  have hb_real : (0 : ℝ) < b := Int.cast_pos.mpr hb
  have hq_pos : 0 < (a : ℝ) / b := div_pos ha_real hb_real
  rw [isConductorPath_four_alt_iff hq_pos]
  refine ⟨?_, ?_, ?_⟩
  · intro h1
    have hab_real : (a : ℝ) = b := (div_eq_one_iff_eq hb_real.ne').mp h1
    exact hab1 (by exact_mod_cast hab_real)
  · intro h2
    have hab_real : (a : ℝ) = 2 * b := by
      have := (div_eq_iff hb_real.ne').mp h2
      linarith
    exact hab2 (by exact_mod_cast hab_real)
  · simpa using one_sub_three_mul_add_sq_rat_ne_zero ((a : ℚ) / b)

/-- Rational evaluation formula for $\mathbf{m} = [1, -1, 1, -1, c]$ at $q = a / b$ ($a, b > 0$,
$a \neq b$, $a \neq 2 b$):
$c(a / b, \mathbf{m}) = c + \frac{2 b^2 - a b}{b^2 - 3 a b + a^2}$. -/
theorem contFracVal_rat_four_alt {a b : ℤ} (ha : 0 < a) (hb : 0 < b)
    (hab1 : a ≠ b) (hab2 : a ≠ 2 * b) (c : ℤ) :
    contFracVal ((a : ℝ) / b) [1, -1, 1, -1, c] =
      (c : ℝ) + ((2 * b ^ 2 - a * b : ℤ) : ℝ) / ((b ^ 2 - 3 * a * b + a ^ 2 : ℤ) : ℝ) := by
  have hb_real : (0 : ℝ) < b := Int.cast_pos.mpr hb
  have hq_pos : 0 < (a : ℝ) / b := div_pos (Int.cast_pos.mpr ha) hb_real
  have hpath := isConductorPath_rat_four_alt ha hb hab1 hab2 c
  have hN_ne : ((b ^ 2 - 3 * a * b + a ^ 2 : ℤ) : ℝ) ≠ 0 :=
    Int.cast_ne_zero.mpr (quadNorm_ne_zero_of_ne_zero hb.ne')
  have hden_ne : 1 - 3 * ((a : ℝ) / b) + ((a : ℝ) / b) ^ 2 ≠ 0 :=
    ((isConductorPath_four_alt_iff hq_pos c).mp hpath).2.2
  rw [contFracVal_four_alt hq_pos hpath]
  congr 1
  push_cast
  field_simp [hb_real.ne', hN_ne, hden_ne]

/-- Rational weight formula for $\mathbf{m} = [1, -1, 1, -1, c]$ at $q = a / b$ ($a, b > 0$,
$a \neq b$, $a \neq 2 b$): $w(a / b, \mathbf{m}) = |b^2 - 3 a b + a^2| / b^2$. -/
theorem pathWeight_rat_four_alt {a b : ℤ} (ha : 0 < a) (hb : 0 < b)
    (hab1 : a ≠ b) (hab2 : a ≠ 2 * b) (c : ℤ) :
    pathWeight ((a : ℝ) / b) [1, -1, 1, -1, c] =
      |((b ^ 2 - 3 * a * b + a ^ 2 : ℤ) : ℝ)| / (b : ℝ) ^ 2 := by
  have hb_real : (0 : ℝ) < b := Int.cast_pos.mpr hb
  have hq_pos : 0 < (a : ℝ) / b := div_pos (Int.cast_pos.mpr ha) hb_real
  have hpath := isConductorPath_rat_four_alt ha hb hab1 hab2 c
  rw [pathWeight_four_alt hq_pos hpath]
  have hident : 1 - 3 * ((a : ℝ) / b) + ((a : ℝ) / b) ^ 2 =
      ((b ^ 2 - 3 * a * b + a ^ 2 : ℤ) : ℝ) / (b : ℝ) ^ 2 := by
    push_cast
    field_simp [hb_real.ne']
  rw [hident, abs_div, abs_of_pos (sq_pos_of_pos hb_real)]

/-- Whenever $\gcd(a, b) = 1$ in $\mathbb{Z}$, the quadratic denominator $b^2 - 3 a b + a^2$ and
numerator $2 b^2 - a b$ are coprime. -/
theorem isCoprime_quadNorm_num {a b : ℤ} (hcop : IsCoprime a b) :
    IsCoprime (b ^ 2 - 3 * a * b + a ^ 2) (2 * b ^ 2 - a * b) := by
  set N : ℤ := b ^ 2 - 3 * a * b + a ^ 2
  have hNb : IsCoprime N b := by
    obtain ⟨x, y, hxy⟩ := hcop.pow_left (m := 2)
    refine ⟨x, x * (3 * a - b) + y, ?_⟩
    dsimp only [N]
    linear_combination hxy
  have hNu : IsCoprime N (2 * b - a) := by
    obtain ⟨x, y, hxy⟩ := hcop.pow (m := 2) (n := 2)
    refine ⟨-4 * x - y, x * (2 * b - 5 * a) + y * (b - a), ?_⟩
    dsimp only [N]
    linear_combination hxy
  have hfac : 2 * b ^ 2 - a * b = b * (2 * b - a) := by ring
  rw [hfac]
  exact hNb.mul_right hNu

/-- For positive integers $a, b$ with $a \neq b$ and $a \neq 2 b$, there exists $c \in \mathbb{Z}$
such that $[1, -1, 1, -1, c] \in L(a / b)$ if and only if
$(b^2 - 3 a b + a^2) \mid (2 b^2 - a b)$. -/
theorem exists_four_alt_mem_conductorLoopSet_iff_dvd {a b : ℤ} (ha : 0 < a) (hb : 0 < b)
    (hab1 : a ≠ b) (hab2 : a ≠ 2 * b) :
    (∃ c : ℤ, [1, -1, 1, -1, c] ∈ conductorLoopSet ((a : ℝ) / b)) ↔
      (b ^ 2 - 3 * a * b + a ^ 2) ∣ (2 * b ^ 2 - a * b) := by
  set N : ℤ := b ^ 2 - 3 * a * b + a ^ 2
  set M : ℤ := 2 * b ^ 2 - a * b
  have hN_ne : (N : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (quadNorm_ne_zero_of_ne_zero hb.ne')
  constructor
  · rintro ⟨c, hloop⟩
    rw [mem_conductorLoopSet_iff, isConductorLoop_def] at hloop
    have hval := hloop.2
    rw [contFracVal_rat_four_alt ha hb hab1 hab2 c] at hval
    have hdiv : (M : ℝ) / (N : ℝ) = (-c : ℝ) := by linarith
    have hmul_real : (M : ℝ) = (N : ℝ) * (-c : ℝ) := by
      have := (div_eq_iff hN_ne).mp hdiv
      linarith
    have hmul_int : M = N * (-c) := by exact_mod_cast hmul_real
    exact ⟨-c, hmul_int⟩
  · rintro ⟨k, hk⟩
    refine ⟨-k, ?_⟩
    rw [mem_conductorLoopSet_iff, isConductorLoop_def]
    refine ⟨isConductorPath_rat_four_alt ha hb hab1 hab2 (-k), ?_⟩
    rw [contFracVal_rat_four_alt ha hb hab1 hab2 (-k)]
    change ((-k : ℤ) : ℝ) + (M : ℝ) / (N : ℝ) = 0
    have hM_real : (M : ℝ) = (N : ℝ) * (k : ℝ) := by exact_mod_cast hk
    rw [hM_real, Int.cast_neg]
    field_simp [hN_ne]
    ring

/-- For coprime integers $a, b$, $(b^2 - 3 a b + a^2) \mid (2 b^2 - a b)$ holds if and only if
$b^2 - 3 a b + a^2 = \pm 1$. -/
theorem quadNorm_dvd_num_iff_unit {a b : ℤ} (hcop : IsCoprime a b) :
    (b ^ 2 - 3 * a * b + a ^ 2) ∣ (2 * b ^ 2 - a * b) ↔
      b ^ 2 - 3 * a * b + a ^ 2 = 1 ∨ b ^ 2 - 3 * a * b + a ^ 2 = -1 := by
  have hcop_NM := isCoprime_quadNorm_num hcop
  constructor
  · intro hdvd
    have hunit : IsUnit (b ^ 2 - 3 * a * b + a ^ 2) :=
      hcop_NM.isUnit_of_dvd' dvd_rfl hdvd
    exact Int.isUnit_iff.mp hunit
  · rintro (h1 | hm1)
    · rw [h1]
      exact one_dvd _
    · rw [hm1]
      exact ⟨-(2 * b ^ 2 - a * b), by ring⟩

/-- For coprime positive integers $a, b$ with $a \neq b$ and $a \neq 2 b$, there exists
$c \in \mathbb{Z}$ with $[1, -1, 1, -1, c] \in L(a / b)$ if and only if
$b^2 - 3 a b + a^2 = \pm 1$. -/
theorem exists_four_alt_mem_conductorLoopSet_iff_unit {a b : ℤ} (ha : 0 < a) (hb : 0 < b)
    (hab1 : a ≠ b) (hab2 : a ≠ 2 * b) (hcop : IsCoprime a b) :
    (∃ c : ℤ, [1, -1, 1, -1, c] ∈ conductorLoopSet ((a : ℝ) / b)) ↔
      b ^ 2 - 3 * a * b + a ^ 2 = 1 ∨ b ^ 2 - 3 * a * b + a ^ 2 = -1 :=
  (exists_four_alt_mem_conductorLoopSet_iff_dvd ha hb hab1 hab2).trans
    (quadNorm_dvd_num_iff_unit hcop)

/-- Any integers $a, b$ (not necessarily coprime) satisfying $b^2 - 3 a b + a^2 = \pm 1$ and
$b^2 > 1$ automatically satisfy $a / b > 0$. -/
theorem div_pos_of_unit_norm {a b : ℤ}
    (hunit : b ^ 2 - 3 * a * b + a ^ 2 = 1 ∨ b ^ 2 - 3 * a * b + a ^ 2 = -1) (hb : 1 < b ^ 2) :
    0 < (a : ℝ) / b := by
  have ha2 : 0 ≤ a ^ 2 := sq_nonneg a
  have hab_pos : 0 < a * b := by
    rcases hunit with h1 | hm1 <;> nlinarith
  have hb_ne : (b : ℝ) ≠ 0 := by
    intro hb0
    have hb_int : b = 0 := Int.cast_eq_zero.mp hb0
    subst hb_int
    omega
  have hident : (a : ℝ) / b = ((a * b : ℤ) : ℝ) / (b : ℝ) ^ 2 := by
    push_cast
    field_simp [hb_ne]
  rw [hident]
  exact div_pos (Int.cast_pos.mpr hab_pos) (sq_pos_of_ne_zero hb_ne)

/-- Any integers $a, b$ satisfying $b^2 - 3 a b + a^2 = \pm 1$ and $b^2 > 1$ satisfy
$a / b \neq 1$. -/
theorem div_ne_one_of_unit_norm {a b : ℤ}
    (hunit : b ^ 2 - 3 * a * b + a ^ 2 = 1 ∨ b ^ 2 - 3 * a * b + a ^ 2 = -1) (hb : 1 < b ^ 2) :
    (a : ℝ) / b ≠ 1 := by
  have hb_ne : (b : ℝ) ≠ 0 := by
    intro hb0
    have hb_int : b = 0 := Int.cast_eq_zero.mp hb0
    subst hb_int
    omega
  intro h1
  have hab_real : (a : ℝ) = b := (div_eq_one_iff_eq hb_ne).mp h1
  have hab : a = b := by exact_mod_cast hab_real
  subst hab
  rcases hunit with hu | hu <;> nlinarith

/-- Any integers $a, b$ satisfying $b^2 - 3 a b + a^2 = \pm 1$ and $b^2 > 1$ satisfy
$a / b \neq 2$. -/
theorem div_ne_two_of_unit_norm {a b : ℤ}
    (hunit : b ^ 2 - 3 * a * b + a ^ 2 = 1 ∨ b ^ 2 - 3 * a * b + a ^ 2 = -1) (hb : 1 < b ^ 2) :
    (a : ℝ) / b ≠ 2 := by
  have hb_ne : (b : ℝ) ≠ 0 := by
    intro hb0
    have hb_int : b = 0 := Int.cast_eq_zero.mp hb0
    subst hb_int
    omega
  intro h2
  have hab_real : (a : ℝ) = 2 * b := by
    have := (div_eq_iff hb_ne).mp h2
    linarith
  have hab : a = 2 * b := by exact_mod_cast hab_real
  subst hab
  rcases hunit with hu | hu <;> nlinarith

/-- For any integers $a, b$ (not necessarily coprime) satisfying $b^2 - 3 a b + a^2 = \pm 1$ and
$b^2 > 1$, the tuple `[1, -1, 1, -1, -((2 * b ^ 2 - a * b) / (b ^ 2 - 3 * a * b + a ^ 2))]` belongs
to $L(a / b)$. -/
theorem four_alt_mem_conductorLoopSet_of_unit_norm {a b : ℤ}
    (hunit : b ^ 2 - 3 * a * b + a ^ 2 = 1 ∨ b ^ 2 - 3 * a * b + a ^ 2 = -1) (hb : 1 < b ^ 2) :
    [1, -1, 1, -1, -((2 * b ^ 2 - a * b) / (b ^ 2 - 3 * a * b + a ^ 2))] ∈
      conductorLoopSet ((a : ℝ) / b) := by
  set N : ℤ := b ^ 2 - 3 * a * b + a ^ 2
  set M : ℤ := 2 * b ^ 2 - a * b
  set c : ℤ := -(M / N)
  have hb_ne : (b : ℝ) ≠ 0 := by
    intro hb0
    have hb_int : b = 0 := Int.cast_eq_zero.mp hb0
    subst hb_int
    omega
  have hq_pos : 0 < (a : ℝ) / b := div_pos_of_unit_norm hunit hb
  have hq_ne1 : (a : ℝ) / b ≠ 1 := div_ne_one_of_unit_norm hunit hb
  have hq_ne2 : (a : ℝ) / b ≠ 2 := div_ne_two_of_unit_norm hunit hb
  have hq_quad : 1 - 3 * ((a : ℝ) / b) + ((a : ℝ) / b) ^ 2 ≠ 0 := by
    simpa using one_sub_three_mul_add_sq_rat_ne_zero ((a : ℚ) / b)
  have hpath : IsConductorPath ((a : ℝ) / b) [1, -1, 1, -1, c] :=
    (isConductorPath_four_alt_iff hq_pos c).mpr ⟨hq_ne1, hq_ne2, hq_quad⟩
  rw [mem_conductorLoopSet_iff, isConductorLoop_def]
  refine ⟨hpath, ?_⟩
  rw [contFracVal_four_alt hq_pos hpath]
  have hdvd : N ∣ M := by
    rcases hunit with h1 | hm1
    · rw [h1]
      exact one_dvd M
    · rw [hm1]
      exact ⟨-M, by ring⟩
  have hmul_int : (M / N) * N = M := Int.ediv_mul_cancel hdvd
  have hN_ne : (N : ℝ) ≠ 0 := by
    rcases hunit with h1 | hm1 <;> [exact_mod_cast (by omega : N ≠ 0);
      exact_mod_cast (by omega : N ≠ 0)]
  have hc_real : (c : ℝ) = -(M : ℝ) / (N : ℝ) := by
    have hmul_real : ((M / N : ℤ) : ℝ) * (N : ℝ) = (M : ℝ) := by exact_mod_cast hmul_int
    have hc_def : (c : ℝ) = -((M / N : ℤ) : ℝ) := by dsimp [c]; push_cast; rfl
    rw [hc_def]
    field_simp [hN_ne]
    linarith
  have hfrac : (2 - (a : ℝ) / b) / (1 - 3 * ((a : ℝ) / b) + ((a : ℝ) / b) ^ 2) =
      (M : ℝ) / (N : ℝ) := by
    have hM_def : (M : ℝ) = 2 * (b : ℝ) ^ 2 - (a : ℝ) * b := by dsimp [M]; push_cast; rfl
    have hN_def : (N : ℝ) = (b : ℝ) ^ 2 - 3 * (a : ℝ) * b + (a : ℝ) ^ 2 := by
      dsimp [N]; push_cast; rfl
    rw [hM_def, hN_def]
    field_simp [hb_ne, hN_ne, hq_quad]
  rw [hc_real, hfrac]
  ring

/-- For any integers $a, b$ satisfying $b^2 - 3 a b + a^2 = \pm 1$ and $b^2 > 1$, the loop
`[1, -1, 1, -1, -((2 * b ^ 2 - a * b) / (b ^ 2 - 3 * a * b + a ^ 2))]` at $q = a / b$ has weight
$1 / b^2$. -/
theorem pathWeight_four_alt_of_unit_norm {a b : ℤ}
    (hunit : b ^ 2 - 3 * a * b + a ^ 2 = 1 ∨ b ^ 2 - 3 * a * b + a ^ 2 = -1) (hb : 1 < b ^ 2) :
    pathWeight ((a : ℝ) / b)
        [1, -1, 1, -1, -((2 * b ^ 2 - a * b) / (b ^ 2 - 3 * a * b + a ^ 2))] =
      1 / (b : ℝ) ^ 2 := by
  have hb_ne : (b : ℝ) ≠ 0 := by
    intro hb0
    have hb_int : b = 0 := Int.cast_eq_zero.mp hb0
    subst hb_int
    omega
  have hq_pos : 0 < (a : ℝ) / b := div_pos_of_unit_norm hunit hb
  have hloop := four_alt_mem_conductorLoopSet_of_unit_norm hunit hb
  have hpath := ((mem_conductorLoopSet_iff _ _).mp hloop).isConductorPath
  rw [pathWeight_four_alt hq_pos hpath]
  have hident : 1 - 3 * ((a : ℝ) / b) + ((a : ℝ) / b) ^ 2 =
      ((b ^ 2 - 3 * a * b + a ^ 2 : ℤ) : ℝ) / (b : ℝ) ^ 2 := by
    push_cast
    field_simp [hb_ne]
  have habs_unit : |((b ^ 2 - 3 * a * b + a ^ 2 : ℤ) : ℝ)| = 1 := by
    rcases hunit with h1 | hm1
    · simp [h1]
    · simp [hm1]
  rw [hident, abs_div, habs_unit, abs_of_pos (sq_pos_of_ne_zero hb_ne)]

/-- Any integers $a, b$ satisfying $b^2 - 3 a b + a^2 = \pm 1$ and $b^2 > 1$ yield a forbidden
rational conductor $a / b \in \mathrm{forbiddenRatConductorSet}$. -/
theorem div_mem_forbiddenRatConductorSet_of_unit_norm {a b : ℤ}
    (hunit : b ^ 2 - 3 * a * b + a ^ 2 = 1 ∨ b ^ 2 - 3 * a * b + a ^ 2 = -1) (hb : 1 < b ^ 2) :
    ((a : ℝ) / b) ∈ forbiddenRatConductorSet := by
  have hq_pos : 0 < (a : ℝ) / b := div_pos_of_unit_norm hunit hb
  have hb2_gt : (1 : ℝ) < (b : ℝ) ^ 2 := by exact_mod_cast hb
  rw [mem_forbiddenRatConductorSet_iff, isForbiddenConductor_iff]
  refine ⟨⟨(a : ℚ) / b, by push_cast; rfl⟩, hq_pos,
    [1, -1, 1, -1, -((2 * b ^ 2 - a * b) / (b ^ 2 - 3 * a * b + a ^ 2))],
    four_alt_mem_conductorLoopSet_of_unit_norm hunit hb, ?_⟩
  rw [pathWeight_four_alt_of_unit_norm hunit hb]
  intro hw1
  have : (b : ℝ) ^ 2 = 1 := by
    have := (div_eq_one_iff_eq (by positivity)).mp hw1
    linarith
  linarith

end LengthFourAltLoops

/-! ### 2. Quadratic unit factorization, Fibonacci units, and accumulation at
$\frac{3 \pm \sqrt{5}}{2}$ -/

section GoldenAccumulation

/-- Upper quadratic accumulation constant $\omega_1 = \frac{3 + \sqrt{5}}{2}$. -/
noncomputable def goldenAccUpper : ℝ :=
  (3 + Real.sqrt 5) / 2

theorem goldenAccUpper_def : goldenAccUpper = (3 + Real.sqrt 5) / 2 := by rfl

/-- Lower quadratic accumulation constant $\omega_2 = \frac{3 - \sqrt{5}}{2}$. -/
noncomputable def goldenAccLower : ℝ :=
  (3 - Real.sqrt 5) / 2

theorem goldenAccLower_def : goldenAccLower = (3 - Real.sqrt 5) / 2 := by rfl

/-- Relation $\omega_1 = 1 + \varphi$ between `goldenAccUpper` and the golden ratio
$\varphi = \frac{1 + \sqrt{5}}{2}$. -/
theorem goldenAccUpper_eq_one_add_goldenRatio :
    goldenAccUpper = 1 + Real.goldenRatio := by
  rw [goldenAccUpper_def, Real.goldenRatio]
  ring

/-- Relation $\omega_2 = 1 + \psi$ between `goldenAccLower` and the golden ratio conjugate
$\psi = \frac{1 - \sqrt{5}}{2}$. -/
theorem goldenAccLower_eq_one_add_goldenConj :
    goldenAccLower = 1 + Real.goldenConj := by
  rw [goldenAccLower_def, Real.goldenConj]
  ring

/-- Trace identity $\omega_1 + \omega_2 = 3$. -/
@[simp]
theorem goldenAccUpper_add_goldenAccLower :
    goldenAccUpper + goldenAccLower = 3 := by
  rw [goldenAccUpper_def, goldenAccLower_def]
  ring

/-- Norm identity $\omega_1 \cdot \omega_2 = 1$. -/
@[simp]
theorem goldenAccUpper_mul_goldenAccLower :
    goldenAccUpper * goldenAccLower = 1 := by
  rw [goldenAccUpper_def, goldenAccLower_def]
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

/-- The constant $\omega_1 = \frac{3 + \sqrt{5}}{2}$ is irrational. -/
theorem irrational_goldenAccUpper : Irrational goldenAccUpper := by
  rw [goldenAccUpper_eq_one_add_goldenRatio]
  simpa using Real.goldenRatio_irrational.ratCast_add 1

/-- The constant $\omega_2 = \frac{3 - \sqrt{5}}{2}$ is irrational. -/
theorem irrational_goldenAccLower : Irrational goldenAccLower := by
  rw [goldenAccLower_eq_one_add_goldenConj]
  simpa using Real.goldenConj_irrational.ratCast_add 1

private theorem sqrt_five_bounds :
    (2.2360675 : ℝ) < Real.sqrt 5 ∧ Real.sqrt 5 < 2.2360685 := by
  refine ⟨?_, ?_⟩
  · rw [Real.lt_sqrt (by norm_num)]
    norm_num
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num

/-- Six-decimal enclosure $|\frac{3 - \sqrt{5}}{2} - 0.381966| < 5 \times 10^{-7}$. -/
theorem abs_goldenAccLower_sub_approx :
    |goldenAccLower - 0.381966| < 5e-7 := by
  obtain ⟨hlo, hhi⟩ := sqrt_five_bounds
  rw [goldenAccLower_def, abs_lt]
  constructor <;> linarith

/-- Six-decimal enclosure $|\frac{3 + \sqrt{5}}{2} - 2.618034| < 5 \times 10^{-7}$. -/
theorem abs_goldenAccUpper_sub_approx :
    |goldenAccUpper - 2.618034| < 5e-7 := by
  obtain ⟨hlo, hhi⟩ := sqrt_five_bounds
  rw [goldenAccUpper_def, abs_lt]
  constructor <;> linarith

/-- Factorization $(a - \omega_1 b)(a - \omega_2 b) = b^2 - 3 a b + a^2$ over $\mathbb{R}$. -/
theorem mul_sub_goldenAcc_eq_quadNorm (a b : ℤ) :
    ((a : ℝ) - goldenAccUpper * b) * ((a : ℝ) - goldenAccLower * b) =
      ((b ^ 2 - 3 * a * b + a ^ 2 : ℤ) : ℝ) := by
  have hadd := goldenAccUpper_add_goldenAccLower
  have hmul := goldenAccUpper_mul_goldenAccLower
  push_cast
  calc
    ((a : ℝ) - goldenAccUpper * b) * ((a : ℝ) - goldenAccLower * b)
      = (a : ℝ) ^ 2 - (goldenAccUpper + goldenAccLower) * (a : ℝ) * b +
          (goldenAccUpper * goldenAccLower) * (b : ℝ) ^ 2 := by ring
    _ = (b : ℝ) ^ 2 - 3 * (a : ℝ) * b + (a : ℝ) ^ 2 := by rw [hadd, hmul]; ring

/-- Equivalence between the integer unit-norm equation $b^2 - 3 a b + a^2 = \pm 1$ and the
quadratic factorization $(a - \omega_1 b)(a - \omega_2 b) = \pm 1$. -/
theorem unit_norm_iff_mul_sub_goldenAcc (a b : ℤ) :
    (b ^ 2 - 3 * a * b + a ^ 2 = 1 ∨ b ^ 2 - 3 * a * b + a ^ 2 = -1) ↔
      (((a : ℝ) - goldenAccUpper * b) * ((a : ℝ) - goldenAccLower * b) = 1 ∨
        ((a : ℝ) - goldenAccUpper * b) * ((a : ℝ) - goldenAccLower * b) = -1) := by
  rw [mul_sub_goldenAcc_eq_quadNorm]
  constructor
  · rintro (h1 | hm1)
    · exact Or.inl (by exact_mod_cast h1)
    · exact Or.inr (by exact_mod_cast hm1)
  · rintro (h1 | hm1)
    · exact Or.inl (by exact_mod_cast h1)
    · exact Or.inr (by exact_mod_cast hm1)

/-- Explicit representation of powers of the fundamental unit $\varphi = \frac{1 + \sqrt{5}}{2}$ in
the $\mathbb{Z}$-basis $\{1, \omega_2\}$: $F_{k+2} - F_k \omega_2 = \varphi^k$. -/
theorem fib_add_two_sub_mul_goldenAccLower (k : ℕ) :
    (Nat.fib (k + 2) : ℝ) - (Nat.fib k : ℝ) * goldenAccLower = Real.goldenRatio ^ k := by
  rw [Nat.fib_add_two, Nat.cast_add, goldenAccLower_eq_one_add_goldenConj]
  linarith [Real.fib_succ_sub_goldenConj_mul_fib k]

/-- Galois-conjugate identity $F_{k+2} - F_k \omega_1 = \psi^k$. -/
theorem fib_add_two_sub_mul_goldenAccUpper (k : ℕ) :
    (Nat.fib (k + 2) : ℝ) - (Nat.fib k : ℝ) * goldenAccUpper = Real.goldenConj ^ k := by
  rw [Nat.fib_add_two, Nat.cast_add, goldenAccUpper_eq_one_add_goldenRatio]
  linarith [Real.fib_succ_sub_goldenRatio_mul_fib k]

/-- Fibonacci solutions to the quadratic unit-norm equation:
$F_k^2 - 3 F_{k+2} F_k + F_{k+2}^2 = (-1)^k$ for every $k \in \mathbb{N}$. -/
theorem fib_quadNorm_eq_neg_one_pow (k : ℕ) :
    (Nat.fib k : ℤ) ^ 2 - 3 * (Nat.fib (k + 2) : ℤ) * (Nat.fib k : ℤ) +
        (Nat.fib (k + 2) : ℤ) ^ 2 =
      (-1) ^ k := by
  have hreal :
      (((Nat.fib k : ℤ) ^ 2 - 3 * (Nat.fib (k + 2) : ℤ) * (Nat.fib k : ℤ) +
          (Nat.fib (k + 2) : ℤ) ^ 2 : ℤ) : ℝ) =
        ((-1 : ℤ) ^ k : ℝ) := by
    rw [← mul_sub_goldenAcc_eq_quadNorm (Nat.fib (k + 2)) (Nat.fib k)]
    have h1 : ((Nat.fib (k + 2) : ℤ) : ℝ) - goldenAccUpper * ((Nat.fib k : ℤ) : ℝ) =
        Real.goldenConj ^ k := by
      push_cast
      linarith [fib_add_two_sub_mul_goldenAccUpper k]
    have h2 : ((Nat.fib (k + 2) : ℤ) : ℝ) - goldenAccLower * ((Nat.fib k : ℤ) : ℝ) =
        Real.goldenRatio ^ k := by
      push_cast
      linarith [fib_add_two_sub_mul_goldenAccLower k]
    rw [h1, h2, ← mul_pow, Real.goldenConj_mul_goldenRatio]
    push_cast
    rfl
  exact_mod_cast hreal

/-- Whenever $b \neq 0$ and $|a / b - \omega_1| < 1 / 3$, we automatically have $b^2 > 1$
($b \neq \pm 1$) and $a / b \neq 1, 2$ (since $2 < \omega_1 - 1 / 3 < a / b < \omega_1 + 1 / 3
< 3$). -/
theorem sufficient_conditions_of_close_goldenAccUpper {a b : ℤ} (hb : b ≠ 0)
    (hclose : |(a : ℝ) / b - goldenAccUpper| < 1 / 3) :
    1 < b ^ 2 ∧ (a : ℝ) / b ≠ 1 ∧ (a : ℝ) / b ≠ 2 := by
  obtain ⟨hlo5, hhi5⟩ := sqrt_five_bounds
  rw [goldenAccUpper_def, abs_lt] at hclose
  have hgt2 : (2 : ℝ) < (a : ℝ) / b := by linarith
  have hlt3 : (a : ℝ) / b < 3 := by linarith
  refine ⟨?_, by linarith, by linarith⟩
  have hb1 : b ≠ 1 := by
    rintro rfl
    simp only [Int.cast_one, div_one] at hgt2 hlt3
    have ha_gt : 2 < a := by exact_mod_cast hgt2
    have ha_lt : a < 3 := by exact_mod_cast hlt3
    omega
  have hbm1 : b ≠ -1 := by
    rintro rfl
    simp only [Int.cast_neg, Int.cast_one, div_neg, div_one] at hgt2 hlt3
    have ha_lt : a < -2 := by exact_mod_cast (by linarith : (a : ℝ) < -2)
    have ha_gt : -3 < a := by exact_mod_cast (by linarith : (-3 : ℝ) < a)
    omega
  rcases lt_or_gt_of_ne hb with hneg | hpos
  · have : b ≤ -2 := by omega
    nlinarith
  · have : 2 ≤ b := by omega
    nlinarith

/-- Whenever $b \neq 0$ and $|a / b - \omega_2| < 1 / 3$, we automatically have $b^2 > 1$
($b \neq \pm 1$) and $a / b \neq 1, 2$ (since $0 < \omega_2 - 1 / 3 < a / b < \omega_2 + 1 / 3
< 1$). -/
theorem sufficient_conditions_of_close_goldenAccLower {a b : ℤ} (hb : b ≠ 0)
    (hclose : |(a : ℝ) / b - goldenAccLower| < 1 / 3) :
    1 < b ^ 2 ∧ (a : ℝ) / b ≠ 1 ∧ (a : ℝ) / b ≠ 2 := by
  obtain ⟨hlo5, hhi5⟩ := sqrt_five_bounds
  rw [goldenAccLower_def, abs_lt] at hclose
  have hgt0 : (0 : ℝ) < (a : ℝ) / b := by linarith
  have hlt1 : (a : ℝ) / b < 1 := by linarith
  refine ⟨?_, by linarith, by linarith⟩
  have hb1 : b ≠ 1 := by
    rintro rfl
    simp only [Int.cast_one, div_one] at hgt0 hlt1
    have ha_gt : 0 < a := by exact_mod_cast hgt0
    have ha_lt : a < 1 := by exact_mod_cast hlt1
    omega
  have hbm1 : b ≠ -1 := by
    rintro rfl
    simp only [Int.cast_neg, Int.cast_one, div_neg, div_one] at hgt0 hlt1
    have ha_lt : a < 0 := by exact_mod_cast (by linarith : (a : ℝ) < 0)
    have ha_gt : -1 < a := by exact_mod_cast (by linarith : (-1 : ℝ) < a)
    omega
  rcases lt_or_gt_of_ne hb with hneg | hpos
  · have : b ≤ -2 := by omega
    nlinarith
  · have : 2 ≤ b := by omega
    nlinarith

private theorem exists_goldenRatio_pow_gt (B : ℝ) :
    ∃ k : ℕ, B < Real.goldenRatio ^ k := by
  set δ : ℝ := Real.goldenRatio - 1
  have hδ : 0 < δ := sub_pos.mpr Real.one_lt_goldenRatio
  have hbern : ∀ n : ℕ, 1 + (n : ℝ) * δ ≤ Real.goldenRatio ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Nat.cast_add, Nat.cast_one]
      have hn_nonneg : 0 ≤ (n : ℝ) * δ := by positivity
      have hφ_eq : Real.goldenRatio = 1 + δ := by dsimp [δ]; ring
      rw [hφ_eq] at ih ⊢
      nlinarith
  obtain ⟨k, hk⟩ := exists_nat_gt (B / δ)
  refine ⟨k, ?_⟩
  have hmul : B < (k : ℝ) * δ := (div_lt_iff₀ hδ).mp hk
  linarith [hbern k]

/-- Quantitative quadratic-unit approximation of $\omega_1 = \frac{3 + \sqrt{5}}{2}$: for every
$M > 0$, there exist $k \in \mathbb{N}$ and $a, b \in \mathbb{Z}$ such that
$a - b \omega_2 = \varphi^k > M$, $b \neq 0$, $|a / b - \omega_1| < 1 / M$, and
$a / b \in \mathrm{forbiddenRatConductorSet}$. -/
theorem exists_forbiddenRat_close_goldenAccUpper {M : ℝ} (hM : 0 < M) :
    ∃ (k : ℕ) (a b : ℤ),
      (a : ℝ) - (b : ℝ) * goldenAccLower = Real.goldenRatio ^ k ∧
      M < Real.goldenRatio ^ k ∧
      b ≠ 0 ∧
      |(a : ℝ) / b - goldenAccUpper| < 1 / M ∧
      ((a : ℝ) / b) ∈ forbiddenRatConductorSet := by
  set M' : ℝ := max M 3
  have hM_le_M' : M ≤ M' := le_max_left M 3
  obtain ⟨k₀, hk₀⟩ := exists_goldenRatio_pow_gt M'
  set k : ℕ := max k₀ 3
  have hk_ge_3 : 3 ≤ k := le_max_right k₀ 3
  have hpow_gt_M' : M' < Real.goldenRatio ^ k :=
    lt_of_lt_of_le hk₀ (pow_le_pow_right₀ Real.one_lt_goldenRatio.le (le_max_left k₀ 3))
  have hpow_gt_M : M < Real.goldenRatio ^ k := lt_of_le_of_lt hM_le_M' hpow_gt_M'
  set a : ℤ := (Nat.fib (k + 2) : ℤ)
  set b : ℤ := (Nat.fib k : ℤ)
  have hfib_ge_2 : 2 ≤ Nat.fib k := by
    have h3 : Nat.fib 3 = 2 := by decide
    rw [← h3]
    exact Nat.fib_mono hk_ge_3
  have hb_ge_2 : (2 : ℤ) ≤ b := by dsimp [b]; exact_mod_cast hfib_ge_2
  have hb_ne : b ≠ 0 := by omega
  have hb_sq : 1 < b ^ 2 := by nlinarith
  have hunit_eq : b ^ 2 - 3 * a * b + a ^ 2 = (-1) ^ k := fib_quadNorm_eq_neg_one_pow k
  have hunit : b ^ 2 - 3 * a * b + a ^ 2 = 1 ∨ b ^ 2 - 3 * a * b + a ^ 2 = -1 := by
    rw [hunit_eq]
    exact neg_one_pow_eq_or ℤ k
  have hsub_lower : (a : ℝ) - (b : ℝ) * goldenAccLower = Real.goldenRatio ^ k := by
    simpa [a, b] using fib_add_two_sub_mul_goldenAccLower k
  have habs_upper : |(a : ℝ) - (b : ℝ) * goldenAccUpper| = 1 / Real.goldenRatio ^ k := by
    have hprod := mul_sub_goldenAcc_eq_quadNorm a b
    rw [hunit_eq, show (a : ℝ) - goldenAccUpper * b = (a : ℝ) - (b : ℝ) * goldenAccUpper by ring,
      show (a : ℝ) - goldenAccLower * b = (a : ℝ) - (b : ℝ) * goldenAccLower by ring,
      hsub_lower] at hprod
    have habs_prod :
        |(a : ℝ) - (b : ℝ) * goldenAccUpper| * Real.goldenRatio ^ k = 1 := by
      have h1 := congr_arg abs hprod
      have hrhs : |((( -1 : ℤ) ^ k : ℤ) : ℝ)| = 1 := by
        rcases neg_one_pow_eq_or ℤ k with hp | hm
        · simp [hp]
        · simp [hm]
      rwa [abs_mul, abs_of_pos (pow_pos Real.goldenRatio_pos k), hrhs] at h1
    exact (eq_div_iff (pow_pos Real.goldenRatio_pos k).ne').mpr habs_prod
  have hb_real_ge_2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb_ge_2
  have hclose : |(a : ℝ) / b - goldenAccUpper| < 1 / M := by
    have hdiff : (a : ℝ) / b - goldenAccUpper =
        ((a : ℝ) - (b : ℝ) * goldenAccUpper) / (b : ℝ) := by
      field_simp [(by linarith : (b : ℝ) ≠ 0)]
    rw [hdiff, abs_div, habs_upper, abs_of_pos (by linarith : (0 : ℝ) < b)]
    calc
      1 / Real.goldenRatio ^ k / (b : ℝ)
        ≤ 1 / Real.goldenRatio ^ k / 1 := by
            gcongr
            linarith
      _ = 1 / Real.goldenRatio ^ k := by ring
      _ < 1 / M := one_div_lt_one_div_of_lt hM hpow_gt_M
  exact ⟨k, a, b, hsub_lower, hpow_gt_M, hb_ne, hclose,
    div_mem_forbiddenRatConductorSet_of_unit_norm hunit hb_sq⟩

/-- Quantitative quadratic-unit approximation of $\omega_2 = \frac{3 - \sqrt{5}}{2}$: for every
$M > 0$, there exist $k \in \mathbb{N}$ and $a, b \in \mathbb{Z}$ such that
$a - b \omega_1 = \varphi^k > M$, $b \neq 0$, $|a / b - \omega_2| < 1 / M$, and
$a / b \in \mathrm{forbiddenRatConductorSet}$. -/
theorem exists_forbiddenRat_close_goldenAccLower {M : ℝ} (hM : 0 < M) :
    ∃ (k : ℕ) (a b : ℤ),
      (a : ℝ) - (b : ℝ) * goldenAccUpper = Real.goldenRatio ^ k ∧
      M < Real.goldenRatio ^ k ∧
      b ≠ 0 ∧
      |(a : ℝ) / b - goldenAccLower| < 1 / M ∧
      ((a : ℝ) / b) ∈ forbiddenRatConductorSet := by
  obtain ⟨k₀, hk₀⟩ := exists_goldenRatio_pow_gt M
  set m : ℕ := max k₀ 1
  have hm_ge_1 : 1 ≤ m := le_max_right k₀ 1
  set k : ℕ := m + 2
  have hpow_gt_M : M < Real.goldenRatio ^ k :=
    lt_of_lt_of_le hk₀ (pow_le_pow_right₀ Real.one_lt_goldenRatio.le (by omega))
  set a : ℤ := -(Nat.fib m : ℤ)
  set b : ℤ := -(Nat.fib (m + 2) : ℤ)
  have hfib_ge_2 : 2 ≤ Nat.fib (m + 2) := by
    have h3 : Nat.fib 3 = 2 := by decide
    rw [← h3]
    exact Nat.fib_mono (by omega)
  have hb_le_neg2 : b ≤ -2 := by
    have : (2 : ℤ) ≤ (Nat.fib (m + 2) : ℤ) := by exact_mod_cast hfib_ge_2
    omega
  have hb_ne : b ≠ 0 := by omega
  have hb_sq : 1 < b ^ 2 := by nlinarith
  have hunit_eq : b ^ 2 - 3 * a * b + a ^ 2 = (-1) ^ m := by
    have hsymm : b ^ 2 - 3 * a * b + a ^ 2 =
        (Nat.fib m : ℤ) ^ 2 - 3 * (Nat.fib (m + 2) : ℤ) * (Nat.fib m : ℤ) +
          (Nat.fib (m + 2) : ℤ) ^ 2 := by
      dsimp [a, b]
      ring
    rw [hsymm, fib_quadNorm_eq_neg_one_pow m]
  have hunit : b ^ 2 - 3 * a * b + a ^ 2 = 1 ∨ b ^ 2 - 3 * a * b + a ^ 2 = -1 := by
    rw [hunit_eq]
    exact neg_one_pow_eq_or ℤ m
  have hsub_upper : (a : ℝ) - (b : ℝ) * goldenAccUpper = Real.goldenRatio ^ k := by
    dsimp [a, b, k]
    push_cast
    rw [Nat.fib_add_two, Nat.cast_add, goldenAccUpper_eq_one_add_goldenRatio]
    have h1 := Real.goldenRatio_mul_fib_succ_add_fib m
    have h2 : Real.goldenRatio ^ (m + 2) =
        Real.goldenRatio * Real.goldenRatio ^ (m + 1) := by ring
    rw [h2, ← h1]
    have hsq := Real.goldenRatio_sq
    nlinarith
  have habs_lower : |(a : ℝ) - (b : ℝ) * goldenAccLower| = 1 / Real.goldenRatio ^ k := by
    have hprod := mul_sub_goldenAcc_eq_quadNorm a b
    rw [hunit_eq, show (a : ℝ) - goldenAccUpper * b = (a : ℝ) - (b : ℝ) * goldenAccUpper by ring,
      show (a : ℝ) - goldenAccLower * b = (a : ℝ) - (b : ℝ) * goldenAccLower by ring,
      hsub_upper] at hprod
    have habs_prod :
        Real.goldenRatio ^ k * |(a : ℝ) - (b : ℝ) * goldenAccLower| = 1 := by
      have h1 := congr_arg abs hprod
      have hrhs : |((( -1 : ℤ) ^ m : ℤ) : ℝ)| = 1 := by
        rcases neg_one_pow_eq_or ℤ m with hp | hm'
        · simp [hp]
        · simp [hm']
      rwa [abs_mul, abs_of_pos (pow_pos Real.goldenRatio_pos k), hrhs] at h1
    exact (eq_div_iff (pow_pos Real.goldenRatio_pos k).ne').mpr
      (by linarith [habs_prod])
  have habs_b_ge_2 : (2 : ℝ) ≤ |(b : ℝ)| := by
    have hb_real : (b : ℝ) ≤ -2 := by exact_mod_cast hb_le_neg2
    rw [abs_of_neg (by linarith)]
    linarith
  have hclose : |(a : ℝ) / b - goldenAccLower| < 1 / M := by
    have hdiff : (a : ℝ) / b - goldenAccLower =
        ((a : ℝ) - (b : ℝ) * goldenAccLower) / (b : ℝ) := by
      have hb_r_ne : (b : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hb_ne
      field_simp [hb_r_ne]
    rw [hdiff, abs_div, habs_lower]
    calc
      1 / Real.goldenRatio ^ k / |(b : ℝ)|
        ≤ 1 / Real.goldenRatio ^ k / 1 := by
            gcongr
            linarith
      _ = 1 / Real.goldenRatio ^ k := by ring
      _ < 1 / M := one_div_lt_one_div_of_lt hM hpow_gt_M
  exact ⟨k, a, b, hsub_upper, hpow_gt_M, hb_ne, hclose,
    div_mem_forbiddenRatConductorSet_of_unit_norm hunit hb_sq⟩

/-- For every $k \ge 3$, the Fibonacci ratio $F_{k+2} / F_k$ is a forbidden rational conductor. -/
theorem fib_ratio_upper_mem_forbiddenRatConductorSet {k : ℕ} (hk : 3 ≤ k) :
    ((Nat.fib (k + 2) : ℝ) / Nat.fib k) ∈ forbiddenRatConductorSet := by
  have hfib_ge_2 : 2 ≤ Nat.fib k := by
    have h3 : Nat.fib 3 = 2 := by decide
    rw [← h3]
    exact Nat.fib_mono hk
  have hb_ge_2 : (2 : ℤ) ≤ (Nat.fib k : ℤ) := by exact_mod_cast hfib_ge_2
  have hb_sq : 1 < (Nat.fib k : ℤ) ^ 2 := by nlinarith
  have hunit :
      (Nat.fib k : ℤ) ^ 2 - 3 * (Nat.fib (k + 2) : ℤ) * (Nat.fib k : ℤ) +
          (Nat.fib (k + 2) : ℤ) ^ 2 = 1 ∨
        (Nat.fib k : ℤ) ^ 2 - 3 * (Nat.fib (k + 2) : ℤ) * (Nat.fib k : ℤ) +
          (Nat.fib (k + 2) : ℤ) ^ 2 = -1 := by
    rw [fib_quadNorm_eq_neg_one_pow k]
    exact neg_one_pow_eq_or ℤ k
  simpa using div_mem_forbiddenRatConductorSet_of_unit_norm hunit hb_sq

/-- The sequence $F_{k+2} / F_k$ converges to $\omega_1 = \frac{3 + \sqrt{5}}{2}$ as
$k \to \infty$. -/
theorem tendsto_fib_ratio_upper :
    Filter.Tendsto (fun k ↦ (Nat.fib (k + 2) : ℝ) / Nat.fib k)
      Filter.atTop (nhds goldenAccUpper) := by
  rw [goldenAccUpper_eq_one_add_goldenRatio]
  have hadd : Filter.Tendsto (fun k ↦ 1 + (Nat.fib (k + 1) : ℝ) / Nat.fib k)
      Filter.atTop (nhds (1 + Real.goldenRatio)) :=
    tendsto_const_nhds.add tendsto_fib_succ_div_fib_atTop
  refine hadd.congr' (Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
  dsimp only
  have hfk_pos : (0 : ℝ) < Nat.fib k := by exact_mod_cast Nat.fib_pos.mpr (by omega)
  rw [Nat.fib_add_two, Nat.cast_add, add_div, div_self hfk_pos.ne']

/-- For every $k \ge 1$, the Fibonacci ratio $F_k / F_{k+2}$ is a forbidden rational conductor. -/
theorem fib_ratio_lower_mem_forbiddenRatConductorSet {k : ℕ} (hk : 1 ≤ k) :
    ((Nat.fib k : ℝ) / Nat.fib (k + 2)) ∈ forbiddenRatConductorSet := by
  have hfib_ge_2 : 2 ≤ Nat.fib (k + 2) := by
    have h3 : Nat.fib 3 = 2 := by decide
    rw [← h3]
    exact Nat.fib_mono (by omega)
  have hb_ge_2 : (2 : ℤ) ≤ (Nat.fib (k + 2) : ℤ) := by exact_mod_cast hfib_ge_2
  have hb_sq : 1 < (Nat.fib (k + 2) : ℤ) ^ 2 := by nlinarith
  have hsymm :
      (Nat.fib (k + 2) : ℤ) ^ 2 - 3 * (Nat.fib k : ℤ) * (Nat.fib (k + 2) : ℤ) +
          (Nat.fib k : ℤ) ^ 2 =
        (-1) ^ k := by
    linarith [fib_quadNorm_eq_neg_one_pow k]
  have hunit :
      (Nat.fib (k + 2) : ℤ) ^ 2 - 3 * (Nat.fib k : ℤ) * (Nat.fib (k + 2) : ℤ) +
          (Nat.fib k : ℤ) ^ 2 = 1 ∨
        (Nat.fib (k + 2) : ℤ) ^ 2 - 3 * (Nat.fib k : ℤ) * (Nat.fib (k + 2) : ℤ) +
          (Nat.fib k : ℤ) ^ 2 = -1 := by
    rw [hsymm]
    exact neg_one_pow_eq_or ℤ k
  simpa using div_mem_forbiddenRatConductorSet_of_unit_norm hunit hb_sq

/-- The sequence $F_k / F_{k+2}$ converges to $\omega_2 = \frac{3 - \sqrt{5}}{2}$ as
$k \to \infty$. -/
theorem tendsto_fib_ratio_lower :
    Filter.Tendsto (fun k ↦ (Nat.fib k : ℝ) / Nat.fib (k + 2))
      Filter.atTop (nhds goldenAccLower) := by
  have hupper_pos : 0 < goldenAccUpper := by
    rw [goldenAccUpper_eq_one_add_goldenRatio]
    linarith [Real.goldenRatio_pos]
  have hinv_eq : goldenAccUpper⁻¹ = goldenAccLower := by
    apply inv_eq_of_mul_eq_one_right
    exact goldenAccUpper_mul_goldenAccLower
  rw [← hinv_eq]
  have hinv := tendsto_fib_ratio_upper.inv₀ hupper_pos.ne'
  refine hinv.congr' (Filter.eventually_atTop.mpr ⟨1, fun k _ ↦ ?_⟩)
  simp [inv_div]

/-- The set `forbiddenRatConductorSet` coincides with the image under `((↑) : ℚ → ℝ)` of
`{q : ℚ | IsForbiddenConductor (q : ℝ)}`. -/
theorem forbiddenRatConductorSet_eq_image_ratCast :
    forbiddenRatConductorSet = ((↑) : ℚ → ℝ) '' {q : ℚ | IsForbiddenConductor (q : ℝ)} := by
  ext x
  simp only [mem_forbiddenRatConductorSet_iff, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨q, rfl⟩, hforb⟩
    exact ⟨q, hforb, rfl⟩
  · rintro ⟨q, hforb, rfl⟩
    exact ⟨⟨q, rfl⟩, hforb⟩

/-- The real number $\frac{3 - \sqrt{5}}{2}$ is an accumulation point of the set of forbidden
rational conductors. -/
theorem goldenAccLower_mem_derivedSet_forbiddenRatConductorSet :
    (3 - Real.sqrt 5) / 2 ∈ derivedSet forbiddenRatConductorSet := by
  rw [← goldenAccLower_def, mem_derivedSet, accPt_iff_nhds]
  intro U hU
  have hev_U : ∀ᶠ k in Filter.atTop, (Nat.fib k : ℝ) / Nat.fib (k + 2) ∈ U :=
    tendsto_fib_ratio_lower.eventually hU
  have hev_forb : ∀ᶠ k in Filter.atTop,
      (Nat.fib k : ℝ) / Nat.fib (k + 2) ∈ forbiddenRatConductorSet :=
    Filter.eventually_atTop.mpr ⟨1, fun _ hk ↦ fib_ratio_lower_mem_forbiddenRatConductorSet hk⟩
  obtain ⟨k, hkU, hkF⟩ := (hev_U.and hev_forb).exists
  refine ⟨(Nat.fib k : ℝ) / Nat.fib (k + 2), ⟨hkU, hkF⟩, ?_⟩
  intro heq
  rcases (mem_forbiddenRatConductorSet_iff _).mp hkF with ⟨⟨r, hr⟩, _⟩
  exact irrational_goldenAccLower.ne_rat r (heq.symm.trans hr.symm)

/-- The real number $\frac{3 + \sqrt{5}}{2}$ is an accumulation point of the set of forbidden
rational conductors. -/
theorem goldenAccUpper_mem_derivedSet_forbiddenRatConductorSet :
    (3 + Real.sqrt 5) / 2 ∈ derivedSet forbiddenRatConductorSet := by
  rw [← goldenAccUpper_def, mem_derivedSet, accPt_iff_nhds]
  intro U hU
  have hev_U : ∀ᶠ k in Filter.atTop, (Nat.fib (k + 2) : ℝ) / Nat.fib k ∈ U :=
    tendsto_fib_ratio_upper.eventually hU
  have hev_forb : ∀ᶠ k in Filter.atTop,
      (Nat.fib (k + 2) : ℝ) / Nat.fib k ∈ forbiddenRatConductorSet :=
    Filter.eventually_atTop.mpr ⟨3, fun _ hk ↦ fib_ratio_upper_mem_forbiddenRatConductorSet hk⟩
  obtain ⟨k, hkU, hkF⟩ := (hev_U.and hev_forb).exists
  refine ⟨(Nat.fib (k + 2) : ℝ) / Nat.fib k, ⟨hkU, hkF⟩, ?_⟩
  intro heq
  rcases (mem_forbiddenRatConductorSet_iff _).mp hkF with ⟨⟨r, hr⟩, _⟩
  exact irrational_goldenAccUpper.ne_rat r (heq.symm.trans hr.symm)

/-- Both $\frac{3 - \sqrt{5}}{2}$ and $\frac{3 + \sqrt{5}}{2}$ belong to the derived set of
forbidden rational conductors. -/
theorem golden_pair_mem_derivedSet_forbiddenRatConductorSet :
    (3 - Real.sqrt 5) / 2 ∈ derivedSet forbiddenRatConductorSet ∧
      (3 + Real.sqrt 5) / 2 ∈ derivedSet forbiddenRatConductorSet :=
  ⟨goldenAccLower_mem_derivedSet_forbiddenRatConductorSet,
    goldenAccUpper_mem_derivedSet_forbiddenRatConductorSet⟩

/-- Set-inclusion form: $\{\frac{3 - \sqrt{5}}{2}, \frac{3 + \sqrt{5}}{2}\} \subseteq
\mathrm{derivedSet}(\mathrm{forbiddenRatConductorSet})$. -/
theorem golden_subset_derivedSet_forbiddenRatConductorSet :
    {(3 - Real.sqrt 5) / 2, (3 + Real.sqrt 5) / 2} ⊆ derivedSet forbiddenRatConductorSet := by
  intro x hx
  rcases Set.mem_insert_iff.mp hx with rfl | hx'
  · exact goldenAccLower_mem_derivedSet_forbiddenRatConductorSet
  · rw [Set.mem_singleton_iff.mp hx']
    exact goldenAccUpper_mem_derivedSet_forbiddenRatConductorSet

end GoldenAccumulation

/-! ### 3. Concluding remark on general length-5 non-zero loops -/

section GeneralLengthFiveLoops

private theorem contPolyList_four (m₀ m₁ m₂ m₃ : ℤ) :
    contPolyList [m₀, m₁, m₂, m₃] =
      Polynomial.C (m₀ * m₁ * m₂ * m₃) * Polynomial.X ^ 4 +
        Polynomial.C (m₀ * m₁ + m₀ * m₃ + m₂ * m₃) * Polynomial.X ^ 2 + 1 := by
  have hp2 : contPolyList [m₀, m₁] = Polynomial.C (m₀ * m₁) * Polynomial.X ^ 2 + 1 := by
    rw [show ([m₀, m₁] : List ℤ) = [] ++ [m₀, m₁] from rfl,
      contPolyList_concat_concat [] m₀ m₁, List.nil_append, contPolyList_singleton,
      contPolyList_nil]
    simp only [map_mul]
    ring
  have hp3 : contPolyList [m₀, m₁, m₂] =
      Polynomial.C (m₀ * m₁ * m₂) * Polynomial.X ^ 3 +
        Polynomial.C (m₀ + m₂) * Polynomial.X := by
    rw [show ([m₀, m₁, m₂] : List ℤ) = [m₀] ++ [m₁, m₂] from rfl,
      contPolyList_concat_concat [m₀] m₁ m₂, show [m₀] ++ [m₁] = [m₀, m₁] from rfl,
      hp2, contPolyList_singleton]
    simp only [map_mul, map_add]
    ring
  rw [show ([m₀, m₁, m₂, m₃] : List ℤ) = [m₀, m₁] ++ [m₂, m₃] from rfl,
    contPolyList_concat_concat [m₀, m₁] m₂ m₃, show [m₀, m₁] ++ [m₂] = [m₀, m₁, m₂] from rfl,
    hp3, hp2]
  simp only [map_mul, map_add]
  ring

private theorem aeval_sqrt_contPolyList_three {q : ℝ} (hq : 0 ≤ q) (m₀ m₁ m₂ : ℤ) :
    Polynomial.aeval (Real.sqrt q) (contPolyList [m₀, m₁, m₂]) =
      Real.sqrt q * (((m₀ + m₂ : ℤ) : ℝ) + ((m₀ * m₁ * m₂ : ℤ) : ℝ) * q) := by
  have hp2 : contPolyList [m₀, m₁] = Polynomial.C (m₀ * m₁) * Polynomial.X ^ 2 + 1 := by
    rw [show ([m₀, m₁] : List ℤ) = [] ++ [m₀, m₁] from rfl,
      contPolyList_concat_concat [] m₀ m₁, List.nil_append, contPolyList_singleton,
      contPolyList_nil]
    simp only [map_mul]
    ring
  rw [show ([m₀, m₁, m₂] : List ℤ) = [m₀] ++ [m₁, m₂] from rfl,
    contPolyList_concat_concat [m₀] m₁ m₂, show [m₀] ++ [m₁] = [m₀, m₁] from rfl,
    hp2, contPolyList_singleton]
  simp only [map_add, map_mul, map_pow, Polynomial.aeval_X, eq_intCast, map_intCast,
    map_one, Real.sq_sqrt hq]
  push_cast
  ring

private theorem aeval_sqrt_contPolyList_four {q : ℝ} (hq : 0 ≤ q) (m₀ m₁ m₂ m₃ : ℤ) :
    Polynomial.aeval (Real.sqrt q) (contPolyList [m₀, m₁, m₂, m₃]) =
      1 + ((m₀ * m₁ + m₀ * m₃ + m₂ * m₃ : ℤ) : ℝ) * q +
        ((m₀ * m₁ * m₂ * m₃ : ℤ) : ℝ) * q ^ 2 := by
  rw [contPolyList_four]
  simp only [map_add, map_mul, map_pow, Polynomial.aeval_X, eq_intCast, map_intCast,
    map_one]
  have hpow4 : Real.sqrt q ^ 4 = q ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hq]
  rw [hpow4, Real.sq_sqrt hq]
  push_cast
  ring

/-- For any rational $q = a / b > 0$ and any length-$5$ conductor path
$\mathbf{m} = [m_0, m_1, m_2, m_3, m_4]$, the homogeneous quadratic denominator
$b^2 + (m_0 m_1 + m_0 m_3 + m_2 m_3) a b + m_0 m_1 m_2 m_3 a^2$ is nonzero. -/
theorem length_five_rat_denom_ne_zero {m₀ m₁ m₂ m₃ m₄ a b : ℤ} (hq : 0 < (a : ℝ) / b)
    (h : IsConductorPath ((a : ℝ) / b) [m₀, m₁, m₂, m₃, m₄]) :
    b ^ 2 + (m₀ * m₁ + m₀ * m₃ + m₂ * m₃) * a * b + m₀ * m₁ * m₂ * m₃ * a ^ 2 ≠ 0 := by
  have hb_ne : (b : ℝ) ≠ 0 := by
    intro hb0
    rw [hb0, div_zero] at hq
    exact lt_irrefl 0 hq
  have hdrop := h.aeval_sqrt_contPolyList_dropLast_ne_zero hq
  change Polynomial.aeval (Real.sqrt ((a : ℝ) / b)) (contPolyList [m₀, m₁, m₂, m₃]) ≠ 0 at hdrop
  rw [aeval_sqrt_contPolyList_four hq.le] at hdrop
  intro h0
  apply hdrop
  have hcast : ((b ^ 2 + (m₀ * m₁ + m₀ * m₃ + m₂ * m₃) * a * b +
      m₀ * m₁ * m₂ * m₃ * a ^ 2 : ℤ) : ℝ) = 0 := by exact_mod_cast h0
  push_cast at hcast ⊢
  field_simp [hb_ne]
  linarith [hcast]

/-- General length-$5$ rational continued-fraction formula: for $q = a / b > 0$ and a conductor
path $\mathbf{m} = [m_0, m_1, m_2, m_3, m_4]$,
$c(a / b, \mathbf{m}) = m_4 + \frac{(m_0 + m_2) b^2 + m_0 m_1 m_2 a b}{b^2 +
(m_0 m_1 + m_0 m_3 + m_2 m_3) a b + m_0 m_1 m_2 m_3 a^2}$. -/
theorem contFracVal_rat_length_five {m₀ m₁ m₂ m₃ m₄ a b : ℤ} (hq : 0 < (a : ℝ) / b)
    (h : IsConductorPath ((a : ℝ) / b) [m₀, m₁, m₂, m₃, m₄]) :
    contFracVal ((a : ℝ) / b) [m₀, m₁, m₂, m₃, m₄] =
      (m₄ : ℝ) +
        (((m₀ + m₂) * b ^ 2 + m₀ * m₁ * m₂ * a * b : ℤ) : ℝ) /
          ((b ^ 2 + (m₀ * m₁ + m₀ * m₃ + m₂ * m₃) * a * b +
            m₀ * m₁ * m₂ * m₃ * a ^ 2 : ℤ) : ℝ) := by
  have hb_ne : (b : ℝ) ≠ 0 := by
    intro hb0
    rw [hb0, div_zero] at hq
    exact lt_irrefl 0 hq
  have hsqrt_ne : Real.sqrt ((a : ℝ) / b) ≠ 0 := (Real.sqrt_pos_of_pos hq).ne'
  have hdrop_ne : Polynomial.aeval (Real.sqrt ((a : ℝ) / b))
      (contPolyList [m₀, m₁, m₂, m₃]) ≠ 0 :=
    h.aeval_sqrt_contPolyList_dropLast_ne_zero hq
  have hden_int_ne : ((b ^ 2 + (m₀ * m₁ + m₀ * m₃ + m₂ * m₃) * a * b +
      m₀ * m₁ * m₂ * m₃ * a ^ 2 : ℤ) : ℝ) ≠ 0 :=
    Int.cast_ne_zero.mpr (length_five_rat_denom_ne_zero hq h)
  rw [contFracVal_eq_contPolyList_div hq h]
  have hcat : ([m₀, m₁, m₂, m₃, m₄] : List ℤ) = [m₀, m₁, m₂, m₃] ++ [m₄] := rfl
  have hdrop : ([m₀, m₁, m₂, m₃, m₄] : List ℤ).dropLast = [m₀, m₁, m₂, m₃] := rfl
  rw [hdrop, hcat, aeval_contPolyList_concat _ (List.cons_ne_nil _ _) m₄,
    show ([m₀, m₁, m₂, m₃] : List ℤ).dropLast = [m₀, m₁, m₂] from rfl,
    add_div, mul_assoc, mul_div_cancel_right₀ _ (mul_ne_zero hsqrt_ne hdrop_ne)]
  congr 1
  rw [aeval_sqrt_contPolyList_three hq.le]
  have hq_den_ne : 1 + ((m₀ * m₁ + m₀ * m₃ + m₂ * m₃ : ℤ) : ℝ) * ((a : ℝ) / b) +
      ((m₀ * m₁ * m₂ * m₃ : ℤ) : ℝ) * ((a : ℝ) / b) ^ 2 ≠ 0 := by
    rwa [← aeval_sqrt_contPolyList_four hq.le]
  rw [aeval_sqrt_contPolyList_four hq.le]
  push_cast at hq_den_ne ⊢
  field_simp [hsqrt_ne, hb_ne, hq_den_ne, hden_int_ne]

/-- Quadratic-formula representation of the real roots $\omega_{1, 2}$ of the length-$5$
denominator polynomial $1 + (m_0 m_1 + m_0 m_3 + m_2 m_3) \omega + m_0 m_1 m_2 m_3 \omega^2 = 0$
for nonzero $m_0, m_1, m_2, m_3 \in \mathbb{Z}$, written in terms of $v_1 = \frac{1}{m_0 m_1}$,
$v_2 = \frac{1}{m_2 m_3}$, and $u = \frac{1}{m_1 m_2}$. -/
theorem eq_roots_of_length_five_quad_eq_zero {m₀ m₁ m₂ m₃ : ℤ}
    (hm₀ : m₀ ≠ 0) (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0) (hm₃ : m₃ ≠ 0) {ω : ℝ}
    (hω : 1 + (m₀ * m₁ + m₀ * m₃ + m₂ * m₃ : ℝ) * ω + (m₀ * m₁ * m₂ * m₃ : ℝ) * ω ^ 2 = 0) :
    let v₁ : ℝ := 1 / ((m₀ : ℝ) * m₁)
    let v₂ : ℝ := 1 / ((m₂ : ℝ) * m₃)
    let u : ℝ := 1 / ((m₁ : ℝ) * m₂)
    let disc : ℝ := u ^ 2 + v₁ ^ 2 + v₂ ^ 2 - 2 * v₁ * v₂ + 2 * u * v₁ + 2 * u * v₂
    0 ≤ disc ∧
      (ω = (-u - v₁ - v₂ + Real.sqrt disc) / 2 ∨ ω = (-u - v₁ - v₂ - Real.sqrt disc) / 2) := by
  intro v₁ v₂ u disc
  have hm₀_r : (m₀ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm₀
  have hm₁_r : (m₁ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm₁
  have hm₂_r : (m₂ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm₂
  have hm₃_r : (m₃ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm₃
  have hmonic : ω ^ 2 + (u + v₁ + v₂) * ω + v₁ * v₂ = 0 := by
    dsimp [v₁, v₂, u]
    have hprod_ne : (m₀ : ℝ) * m₁ * m₂ * m₃ ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hm₀_r hm₁_r) hm₂_r) hm₃_r
    have hident :
        ω ^ 2 + (1 / ((m₁ : ℝ) * m₂) + 1 / ((m₀ : ℝ) * m₁) + 1 / ((m₂ : ℝ) * m₃)) * ω +
            1 / ((m₀ : ℝ) * m₁) * (1 / ((m₂ : ℝ) * m₃)) =
          (1 + ((m₀ : ℝ) * m₁ + (m₀ : ℝ) * m₃ + (m₂ : ℝ) * m₃) * ω +
            (m₀ : ℝ) * m₁ * m₂ * m₃ * ω ^ 2) / ((m₀ : ℝ) * m₁ * m₂ * m₃) := by
      field_simp [hm₀_r, hm₁_r, hm₂_r, hm₃_r]
      ring
    rw [hident, hω, zero_div]
  have hsq : (2 * ω + u + v₁ + v₂) ^ 2 = disc := by
    dsimp [disc]
    linarith
  have hdisc_nonneg : 0 ≤ disc := by
    rw [← hsq]
    exact sq_nonneg _
  refine ⟨hdisc_nonneg, ?_⟩
  have hsq_sqrt : (2 * ω + u + v₁ + v₂) ^ 2 = (Real.sqrt disc) ^ 2 := by
    rw [Real.sq_sqrt hdisc_nonneg]
    exact hsq
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_sqrt with hpos | hneg
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

/-- Upper bound for the specialized length-$5$ quadratic root: for $\varepsilon \in \{1, -1\}$ and
$m_3 \in \mathbb{Z} \setminus \{0\}$,
$\frac{1}{2}\left(2 - \frac{\varepsilon}{m_3} + \sqrt{4 + \frac{1}{m_3^2}}\right) \le
\frac{3 + \sqrt{5}}{2}$. -/
theorem length_five_root_le_goldenAccUpper {ε m₃ : ℤ} (hε : ε = 1 ∨ ε = -1) (hm₃ : m₃ ≠ 0) :
    (2 - (ε : ℝ) / m₃ + Real.sqrt (4 + 1 / (m₃ : ℝ) ^ 2)) / 2 ≤ (3 + Real.sqrt 5) / 2 := by
  have hm₃_abs : (1 : ℝ) ≤ |(m₃ : ℝ)| := by
    exact_mod_cast Int.one_le_abs hm₃
  have hm₃_sq : (1 : ℝ) ≤ (m₃ : ℝ) ^ 2 := by
    rw [← sq_abs]
    nlinarith
  have hinv_sq : 1 / (m₃ : ℝ) ^ 2 ≤ 1 := div_le_one_of_le₀ hm₃_sq (by positivity)
  have hsqrt_le : Real.sqrt (4 + 1 / (m₃ : ℝ) ^ 2) ≤ Real.sqrt 5 :=
    Real.sqrt_le_sqrt (by linarith)
  have habs_ε : |(ε : ℝ)| = 1 := by
    rcases hε with rfl | rfl <;> simp
  have habs_div : |(ε : ℝ) / m₃| ≤ 1 := by
    rw [abs_div, habs_ε]
    exact div_le_one_of_le₀ hm₃_abs (abs_nonneg _)
  have hlo_div : -1 ≤ (ε : ℝ) / m₃ := (abs_le.mp habs_div).1
  linarith

/-- For $\frac{3 + \sqrt{5}}{2} \le q < 4$, every length-$5$ non-zero proper loop
$[m_0, m_1, m_2, m_3, m_4] \in L(q)$ contains an alternating triple
$(m_0, m_1, m_2) = (\varepsilon, -\varepsilon, \varepsilon)$ or
$(m_1, m_2, m_3) = (\varepsilon, -\varepsilon, \varepsilon)$ for some
$\varepsilon \in \{1, -1\}$. -/
theorem exists_alt_triple_of_length_five_loop {q : ℝ} (hq_gold : (3 + Real.sqrt 5) / 2 ≤ q)
    (hq4 : q < 4) {m₀ m₁ m₂ m₃ m₄ : ℤ}
    (hm : IsNonzeroProperConductorLoop q [m₀, m₁, m₂, m₃, m₄]) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      ((m₀, m₁, m₂) = (ε, -ε, ε) ∨ (m₁, m₂, m₃) = (ε, -ε, ε)) := by
  have hsqrt5_gt_two : (2 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hq2 : 2 < q := by linarith
  have hC3 : 3 ≤ maxChainLen q := three_le_maxChainLen_of_golden hq_gold hq4
  obtain ⟨hbound, ε', hε', hchain⟩ := long_chain_tailEntryIndex_getElem hq2 hq4 hm
  set ℓ := tailEntryIndex q [m₀, m₁, m₂, m₃, m₄]
  have hlen_sub : ([m₀, m₁, m₂, m₃, m₄] : List ℤ).length - 1 = 4 := rfl
  rw [hlen_sub] at hbound
  have hℓ_le : ℓ ≤ 1 := by omega
  interval_cases ℓ
  · refine ⟨ε', hε', Or.inl ?_⟩
    have h0 := hchain 0 (by simp) (by omega) (by omega)
    have h1 := hchain 1 (by simp) (by omega) (by omega)
    have h2 := hchain 2 (by simp) (by omega) (by omega)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ, pow_zero, one_mul, pow_one,
      neg_one_mul, even_two, Even.neg_one_pow] at h0 h1 h2
    rw [h0, h1, h2]
  · refine ⟨-ε', ?_, Or.inr ?_⟩
    · rcases hε' with rfl | rfl <;> [exact Or.inr rfl; exact Or.inl rfl]
    · have h1 := hchain 1 (by simp) (by omega) (by omega)
      have h2 := hchain 2 (by simp) (by omega) (by omega)
      have h3 := hchain 3 (by simp) (by omega) (by omega)
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h1 h2 h3
      have h1' : m₁ = -ε' := by linarith
      have h2' : m₂ = -(-ε') := by linarith
      have h3' : m₃ = -ε' := by
        have hp3 : (-1 : ℤ) ^ 3 = -1 := by decide
        rw [hp3] at h3
        linarith
      rw [h1', h2', h3']

private theorem quad_root_le_of_first_triple {ε m₃ : ℤ} (hε : ε = 1 ∨ ε = -1) (hm₃ : m₃ ≠ 0)
    {ω : ℝ}
    (hω : 1 + ((ε : ℝ) * -(ε : ℝ) + (ε : ℝ) * m₃ + (ε : ℝ) * m₃) * ω +
      (ε : ℝ) * -(ε : ℝ) * (ε : ℝ) * m₃ * ω ^ 2 = 0) :
    ω ≤ (3 + Real.sqrt 5) / 2 := by
  have hε_ne : ε ≠ 0 := by rcases hε with rfl | rfl <;> decide
  have hm1_ne : -ε ≠ 0 := neg_ne_zero.mpr hε_ne
  have hω_cast :
      1 + ((ε : ℝ) * ((-ε : ℤ) : ℝ) + (ε : ℝ) * m₃ + (ε : ℝ) * m₃) * ω +
        (ε : ℝ) * ((-ε : ℤ) : ℝ) * (ε : ℝ) * m₃ * ω ^ 2 = 0 := by
    simpa only [Int.cast_neg] using hω
  obtain ⟨hdisc, hroot⟩ :=
    eq_roots_of_length_five_quad_eq_zero hε_ne hm1_ne hε_ne hm₃ hω_cast
  have hε_sq : (ε : ℝ) * (ε : ℝ) = 1 := by
    rcases hε with rfl | rfl <;> norm_num
  have hv₁ : (1 : ℝ) / ((ε : ℝ) * ((-ε : ℤ) : ℝ)) = -1 := by
    rw [Int.cast_neg, mul_neg, hε_sq]
    norm_num
  have hu : (1 : ℝ) / (((-ε : ℤ) : ℝ) * (ε : ℝ)) = -1 := by
    rw [Int.cast_neg, neg_mul, hε_sq]
    norm_num
  have hv₂ : (1 : ℝ) / ((ε : ℝ) * (m₃ : ℝ)) = (ε : ℝ) / m₃ := by
    have hε_r : (ε : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hε_ne
    have hm₃_r : (m₃ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm₃
    field_simp [hε_r, hm₃_r]
    linarith [hε_sq]
  rw [hv₁, hu, hv₂] at hroot
  have hdisc_eq :
      (-1 : ℝ) ^ 2 + (-1) ^ 2 + ((ε : ℝ) / m₃) ^ 2 - 2 * (-1) * ((ε : ℝ) / m₃) +
          2 * (-1) * (-1) + 2 * (-1) * ((ε : ℝ) / m₃) =
        4 + 1 / (m₃ : ℝ) ^ 2 := by
    have hsq_div : ((ε : ℝ) / m₃) ^ 2 = 1 / (m₃ : ℝ) ^ 2 := by
      rw [div_pow, sq, hε_sq]
    linarith
  rw [hdisc_eq] at hroot
  have hub := length_five_root_le_goldenAccUpper hε hm₃
  have hsqrt_nonneg : 0 ≤ Real.sqrt (4 + 1 / (m₃ : ℝ) ^ 2) := Real.sqrt_nonneg _
  rcases hroot with hplus | hminus <;> linarith

/-- For $\frac{3 + \sqrt{5}}{2} \le q < 4$ and any length-$5$ non-zero proper loop
$[m_0, m_1, m_2, m_3, m_4] \in L(q)$, every real root $\omega$ of the quadratic denominator
equation $1 + (m_0 m_1 + m_0 m_3 + m_2 m_3) \omega + m_0 m_1 m_2 m_3 \omega^2 = 0$ satisfies
$\omega \le \frac{3 + \sqrt{5}}{2}$. -/
theorem length_five_quad_root_le_goldenAccUpper {q : ℝ} (hq_gold : (3 + Real.sqrt 5) / 2 ≤ q)
    (hq4 : q < 4) {m₀ m₁ m₂ m₃ m₄ : ℤ}
    (hm : IsNonzeroProperConductorLoop q [m₀, m₁, m₂, m₃, m₄]) {ω : ℝ}
    (hω : 1 + (m₀ * m₁ + m₀ * m₃ + m₂ * m₃ : ℝ) * ω + (m₀ * m₁ * m₂ * m₃ : ℝ) * ω ^ 2 = 0) :
    ω ≤ (3 + Real.sqrt 5) / 2 := by
  obtain ⟨_, _, hall⟩ := (isNonzeroProperConductorLoop_iff q [m₀, m₁, m₂, m₃, m₄]).mp hm
  have hm₀ : m₀ ≠ 0 := hall m₀ (by simp)
  have hm₃ : m₃ ≠ 0 := hall m₃ (by simp)
  obtain ⟨ε, hε, htriple⟩ := exists_alt_triple_of_length_five_loop hq_gold hq4 hm
  rcases htriple with hfirst | hsecond
  · injection hfirst with h0 hrest
    injection hrest with h1 h2
    rw [h0, h1, h2] at hω
    refine quad_root_le_of_first_triple hε hm₃ ?_
    simpa only [Int.cast_neg] using hω
  · injection hsecond with h1 hrest
    injection hrest with h2 h3
    rw [h1, h2, h3] at hω
    refine quad_root_le_of_first_triple hε hm₀ ?_
    have hsymm :
        1 + ((ε : ℝ) * -(ε : ℝ) + (ε : ℝ) * m₀ + (ε : ℝ) * m₀) * ω +
            (ε : ℝ) * -(ε : ℝ) * (ε : ℝ) * m₀ * ω ^ 2 =
          1 + ((m₀ : ℝ) * ε + (m₀ : ℝ) * ε + -(ε : ℝ) * ε) * ω +
            (m₀ : ℝ) * ε * -(ε : ℝ) * ε * ω ^ 2 := by
      ring
    rw [hsymm]
    simpa only [Int.cast_neg] using hω

/-- Concrete intended-domain non-vacuity witness above $\omega_1$: at the $k = 4$ Fibonacci ratio
$q = F_6 / F_4 = 8 / 3 \in (\frac{3 + \sqrt{5}}{2}, 4)$, the tuple $[1, -1, 1, -1, 6]$ is a
length-$5$ non-zero proper loop in $L(8 / 3)$ and $8 / 3 \in \mathrm{forbiddenRatConductorSet}$. -/
theorem eight_thirds_nonzeroProperLoop_witness :
    (3 + Real.sqrt 5) / 2 < (8 / 3 : ℝ) ∧
      (8 / 3 : ℝ) < 4 ∧
      IsNonzeroProperConductorLoop (8 / 3) [1, -1, 1, -1, 6] ∧
      (8 / 3 : ℝ) ∈ forbiddenRatConductorSet := by
  obtain ⟨_, hhi5⟩ := sqrt_five_bounds
  have hunit : (3 : ℤ) ^ 2 - 3 * 8 * 3 + 8 ^ 2 = 1 ∨ (3 : ℤ) ^ 2 - 3 * 8 * 3 + 8 ^ 2 = -1 :=
    Or.inl (by norm_num)
  have hb : (1 : ℤ) < 3 ^ 2 := by norm_num
  have hloop_raw := four_alt_mem_conductorLoopSet_of_unit_norm hunit hb
  have hc_eval : -((2 * (3 : ℤ) ^ 2 - 8 * 3) / ((3 : ℤ) ^ 2 - 3 * 8 * 3 + 8 ^ 2)) = 6 := by
    norm_num
  rw [hc_eval] at hloop_raw
  have hloop : IsConductorLoop (8 / 3) [1, -1, 1, -1, 6] := by
    simpa using (mem_conductorLoopSet_iff _ _).mp hloop_raw
  have hnz : IsNonzeroProperConductorLoop (8 / 3) [1, -1, 1, -1, 6] := by
    rw [isNonzeroProperConductorLoop_iff]
    refine ⟨hloop, by decide, ?_⟩
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide
  have hforb : (8 / 3 : ℝ) ∈ forbiddenRatConductorSet := by
    simpa using div_mem_forbiddenRatConductorSet_of_unit_norm hunit hb
  exact ⟨by linarith, by norm_num, hnz, hforb⟩

end GeneralLengthFiveLoops

end Papers.arxiv_2408_10385

end
