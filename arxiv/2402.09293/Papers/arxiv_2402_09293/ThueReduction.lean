module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: István Gaál, "On the monogenity of totally
   complex pure octic fields", arXiv:2402.09293 (v1), https://arxiv.org/abs/2402.09293. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Transcendental.ApproximationLattice
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2402_09293.RelativeQuartic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quartic Relative Thue Conjugate Inequalities and LLL Bound Reduction

This module formalizes Section 4.1 (conjugate separation estimates for the quartic relative Thue
inequality `|A^4 - √m B^4| ≤ 1`) and Section 4.2 (the `6 × 4` approximation lattice and LLL bound
reduction lemma) of Gaál's algorithm for totally complex pure octic fields (`m < 0`):

1. Complex embedding `quadToComplex m : QuadraticAlgebra ℤ m 0 →+* ℂ` sending `ω ↦ i √(-m)` and
   the four relative conjugates `pureOcticRelConj m j` (`j : Fin 4`) of `α = m^(1/8)` over
   `M = ℚ(√m)` satisfying `(α^(j))^4 = i √(-m)`, `|α^(j)| = |m|^(1/8)`, and exact pairwise distance
   product `∏_{j ≠ j₀} |α^(j) - α^(j₀)| = 4 |m|^(3/8)`.
2. Full chain of conjugate Thue inequalities for `β^(j) = A - α^(j) B` when `|A^4 - √m B^4| ≤ 1`
   (including `A^4 - √m B^4 = ρ` for any unit `ρ ∈ ℤ[√m]ˣ`):
   `∏_j |β^(j)| ≤ 1`, `min_j |β^(j)| ≤ 1`, lower bounds on non-minimal `|β^(j)|`, upper bound
   `|A| ≤ 1.1 |m|^(1/8) |B|`, and both `(1.1 / 0.9)^3 (1/4) C^(-3)` and `0.4564 C^(-3)` for
   `|B| ≥ 10`.
3. General LLL first-vector bound `‖b 0‖^2 ≤ 2^(k - 1) ‖v‖^2` on
   `InnerProductSpace.IsLLLReducedBasis` for every nonzero `ℤ`-lattice vector `v`, and Gaál's
   `6 × 4` approximation lattice reduction proving `C ≤ (d H / C₀)^(1/3)` whenever
   `‖b 0‖ ≥ √40 C₀` and `|(a₁ + √m b₁) - α^(j₀)(a₂ + √m b₂)| ≤ d C^(-3)`.

## Main declarations

* `Papers.arxiv_2402_09293.absEighthRoot`,
  `Papers.arxiv_2402_09293.quadToComplex`,
  `Papers.arxiv_2402_09293.pureOcticRelConj`: positive eighth root `(-m)^(1/8)`, complex
  embedding of `ℤ[√m]`, and the four relative conjugates `α^(j)` over `ℚ(√m)`.
* `Papers.arxiv_2402_09293.prod_dist_pureOcticRelConj_eq`: exact conjugate separation product
  `∏_{j ≠ j₀} ‖α^(j) - α^(j₀)‖ = 4 * (-m)^(3/8)`.
* `Papers.arxiv_2402_09293.thue_min_conjugate_le_symbolic`,
  `Papers.arxiv_2402_09293.thue_min_conjugate_le_of_norm_B_ge_ten`: conjugate Thue approximation
  inequalities yielding `(1.1 / 0.9)^3 * (1 / 4) * C^(-3)` and `0.4564 * C^(-3)`.
* `Papers.arxiv_2402_09293.lll_first_vector_norm_sq_le`: general shortest-vector inequality
  `‖b ⟨0, hk⟩‖^2 ≤ 2^(k - 1) * ‖v‖^2` for any LLL-reduced basis `b` and nonzero `v` in its `ℤ`-span.
* `Papers.arxiv_2402_09293.gaalApproxMatrix`,
  `Papers.arxiv_2402_09293.gaalApproxCol`,
  `Papers.arxiv_2402_09293.gaal_lll_bound_reduction`: the `6 × 4` approximation lattice and LLL
  bound reduction `C ≤ (d * H / C₀) ^ (1 / 3 : ℝ)`.

## Source correspondence

Corresponds to Section 4.1 and Section 4.2 of `main.tex`
(`arXiv:2402.09293v1`):
* Equations (15)–(24) (`\label{kicsi}`–`\label{jj00}`, `main.tex:364-429`):
  `prod_pureOcticRelConj_linear_eq`, `prod_dist_pureOcticRelConj_eq`,
  `thue_min_conjugate_le_symbolic`, `thue_min_conjugate_le_of_norm_B_ge_ten`.
* Equation (25) (`\label{redineq}`, `main.tex:434-440`), `6 × 4` lattice matrix
  (`main.tex:445-455`), and Lemma 5 (`\label{redlemma}`, `main.tex:460-471`): `gaalApproxMatrix`,
  `gaalApproxCol`, `lll_first_vector_norm_sq_le`, `gaal_lll_bound_reduction`.
-/

public section

open scoped QuadraticAlgebra RealInnerProductSpace
open Complex Matrix

namespace Papers.arxiv_2402_09293

/-! ### Complex embedding of `ℤ[√m]` and the four relative conjugates of `m^(1/8)` -/

section ComplexConjugates

/-- Positive real eighth root `|m|^(1/8) = √(√(√(-m)))` for `m < 0`. -/
noncomputable def absEighthRoot (m : ℤ) : ℝ :=
  Real.sqrt (Real.sqrt (Real.sqrt (-(m : ℝ))))

/-- Nonnegativity of `absEighthRoot m`. -/
theorem absEighthRoot_nonneg (m : ℤ) : 0 ≤ absEighthRoot m :=
  Real.sqrt_nonneg _

/-- For `m < 0`, `1 ≤ absEighthRoot m`. -/
theorem one_le_absEighthRoot {m : ℤ} (hm : m < 0) : 1 ≤ absEighthRoot m := by
  unfold absEighthRoot
  have hm1 : (1 : ℝ) ≤ -(m : ℝ) := by
    have : 1 ≤ -m := by omega
    exact_mod_cast this
  have h1 : (1 : ℝ) ≤ Real.sqrt (-(m : ℝ)) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hm1
  have h2 : (1 : ℝ) ≤ Real.sqrt (Real.sqrt (-(m : ℝ))) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt h1
  rw [← Real.sqrt_one]
  exact Real.sqrt_le_sqrt h2

/-- Fourth power identity `absEighthRoot m ^ 4 = √(-m)`. -/
theorem absEighthRoot_pow_four (m : ℤ) :
    absEighthRoot m ^ 4 = Real.sqrt (-(m : ℝ)) := by
  unfold absEighthRoot
  have h1 : 0 ≤ Real.sqrt (-(m : ℝ)) := Real.sqrt_nonneg _
  have h2 : 0 ≤ Real.sqrt (Real.sqrt (-(m : ℝ))) := Real.sqrt_nonneg _
  calc
    Real.sqrt (Real.sqrt (Real.sqrt (-(m : ℝ)))) ^ 4 =
        (Real.sqrt (Real.sqrt (Real.sqrt (-(m : ℝ)))) ^ 2) ^ 2 := by ring
    _ = Real.sqrt (Real.sqrt (-(m : ℝ))) ^ 2 := by rw [Real.sq_sqrt h2]
    _ = Real.sqrt (-(m : ℝ)) := Real.sq_sqrt h1

/-- Eighth power identity `absEighthRoot m ^ 8 = -m` for `m < 0`. -/
theorem absEighthRoot_pow_eight {m : ℤ} (hm : m < 0) :
    absEighthRoot m ^ 8 = -(m : ℝ) := by
  have hm0 : (0 : ℝ) ≤ -(m : ℝ) := by
    have : 0 ≤ -m := by omega
    exact_mod_cast this
  calc
    absEighthRoot m ^ 8 = (absEighthRoot m ^ 4) ^ 2 := by ring
    _ = Real.sqrt (-(m : ℝ)) ^ 2 := by rw [absEighthRoot_pow_four m]
    _ = -(m : ℝ) := Real.sq_sqrt hm0

/-- Canonical complex ring homomorphism `QuadraticAlgebra ℤ m 0 →+* ℂ` (`m < 0`) sending
`ω ↦ i √(-m)`. -/
noncomputable def quadToComplex {m : ℤ} (hm : m < 0) : QuadraticAlgebra ℤ m 0 →+* ℂ where
  toFun z := (z.re : ℂ) + (z.im : ℂ) * ((Real.sqrt (-(m : ℝ)) : ℂ) * Complex.I)
  map_one' := by simp
  map_zero' := by simp
  map_add' z w := by
    simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, Int.cast_add]
    ring
  map_mul' z w := by
    have hm0 : (0 : ℝ) ≤ -(m : ℝ) := by
      have : 0 ≤ -m := by omega
      exact_mod_cast this
    have hm_eq : (m : ℂ) = -((Real.sqrt (-(m : ℝ)) : ℂ) ^ 2) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hm0]
      push_cast
      ring
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, zero_mul, add_zero,
      Int.cast_add, Int.cast_mul]
    rw [hm_eq]
    linear_combination -(z.im : ℂ) * (w.im : ℂ) * (Real.sqrt (-(m : ℝ)) : ℂ) ^ 2 * Complex.I_sq

/-- Real part of `quadToComplex hm z`. -/
@[simp]
theorem re_quadToComplex {m : ℤ} (hm : m < 0) (z : QuadraticAlgebra ℤ m 0) :
    (quadToComplex hm z).re = (z.re : ℝ) := by
  simp [quadToComplex]

/-- Imaginary part of `quadToComplex hm z`. -/
@[simp]
theorem im_quadToComplex {m : ℤ} (hm : m < 0) (z : QuadraticAlgebra ℤ m 0) :
    (quadToComplex hm z).im = (z.im : ℝ) * Real.sqrt (-(m : ℝ)) := by
  simp [quadToComplex]

private theorem complex_norm_sq_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  conv_lhs => rw [← Complex.re_add_im z]
  rw [Complex.norm_add_mul_I, Real.sq_sqrt (by positivity)]

/-- Squared complex norm formula `‖quadToComplex hm z‖^2 = z.re^2 - m * z.im^2`. -/
@[simp]
theorem norm_sq_quadToComplex {m : ℤ} (hm : m < 0) (z : QuadraticAlgebra ℤ m 0) :
    ‖quadToComplex hm z‖ ^ 2 = (z.re : ℝ) ^ 2 - (m : ℝ) * (z.im : ℝ) ^ 2 := by
  have hm0 : (0 : ℝ) ≤ -(m : ℝ) := by
    have : 0 ≤ -m := by omega
    exact_mod_cast this
  rw [complex_norm_sq_eq, re_quadToComplex, im_quadToComplex, mul_pow, Real.sq_sqrt hm0]
  ring

/-- Explicit principal fourth root `(√(2 + √2) + i √(2 - √2)) / 2` of `i` in `ℂ`. -/
noncomputable def fourthRootOfI : ℂ :=
  ((Real.sqrt (2 + Real.sqrt 2) / 2 : ℝ) : ℂ) +
    ((Real.sqrt (2 - Real.sqrt 2) / 2 : ℝ) : ℂ) * Complex.I

private theorem sqrt2_le_two : Real.sqrt 2 ≤ 2 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  exact Real.sqrt_le_sqrt (by norm_num)

private theorem fourthRootOfI_pow_four : fourthRootOfI ^ 4 = Complex.I := by
  have hpos1 : (0 : ℝ) ≤ 2 + Real.sqrt 2 := by positivity
  have hpos2 : (0 : ℝ) ≤ 2 - Real.sqrt 2 := sub_nonneg.mpr sqrt2_le_two
  have hprod : Real.sqrt (2 + Real.sqrt 2) * Real.sqrt (2 - Real.sqrt 2) = Real.sqrt 2 := by
    rw [← Real.sqrt_mul hpos1]
    congr 1
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hsq : fourthRootOfI ^ 2 =
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext
    · simp [fourthRootOfI, sq]
      nlinarith [Real.sq_sqrt hpos1, Real.sq_sqrt hpos2]
    · simp [fourthRootOfI, sq]
      nlinarith [hprod]
  calc
    fourthRootOfI ^ 4 = (fourthRootOfI ^ 2) ^ 2 := by ring
    _ = Complex.I := by
      rw [hsq]
      apply Complex.ext
      · simp [sq]
      · simp [sq]
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private theorem norm_fourthRootOfI : ‖fourthRootOfI‖ = 1 := by
  have hpos1 : (0 : ℝ) ≤ 2 + Real.sqrt 2 := by positivity
  have hpos2 : (0 : ℝ) ≤ 2 - Real.sqrt 2 := sub_nonneg.mpr sqrt2_le_two
  rw [fourthRootOfI, Complex.norm_add_mul_I]
  have hsum : (Real.sqrt (2 + Real.sqrt 2) / 2) ^ 2 +
      (Real.sqrt (2 - Real.sqrt 2) / 2) ^ 2 = 1 := by
    nlinarith [Real.sq_sqrt hpos1, Real.sq_sqrt hpos2]
  rw [hsum, Real.sqrt_one]

/-- The four relative conjugates `α^(j) = i^j * |m|^(1/8) * fourthRootOfI` (`j : Fin 4`) of
`α = m^(1/8)` over `M = ℚ(√m)` in `ℂ`. -/
noncomputable def pureOcticRelConj (m : ℤ) (j : Fin 4) : ℂ :=
  Complex.I ^ (j : ℕ) * ((absEighthRoot m : ℂ) * fourthRootOfI)

/-- Every relative conjugate `α^(j)` satisfies `(α^(j))^4 = quadToComplex hm ω = i √(-m)`. -/
theorem pureOcticRelConj_pow_four {m : ℤ} (hm : m < 0) (j : Fin 4) :
    pureOcticRelConj m j ^ 4 = quadToComplex hm QuadraticAlgebra.omega := by
  unfold pureOcticRelConj
  have hI4 : (Complex.I ^ (j : ℕ)) ^ 4 = 1 := by
    calc
      (Complex.I ^ (j : ℕ)) ^ 4 = (Complex.I ^ 4) ^ (j : ℕ) := by ring
      _ = 1 := by rw [Complex.I_pow_four, one_pow]
  rw [mul_pow, mul_pow, hI4, one_mul, fourthRootOfI_pow_four, ← Complex.ofReal_pow,
    absEighthRoot_pow_four m]
  simp [quadToComplex]

/-- Every relative conjugate `α^(j)` has complex norm `absEighthRoot m = |m|^(1/8)`. -/
@[simp]
theorem norm_pureOcticRelConj (m : ℤ) (j : Fin 4) :
    ‖pureOcticRelConj m j‖ = absEighthRoot m := by
  unfold pureOcticRelConj
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul, norm_fourthRootOfI, mul_one,
    Complex.norm_of_nonneg (absEighthRoot_nonneg m)]

/-- Exact polynomial factorization `∏_{j : Fin 4} (A - α^(j) B) = A^4 - ω B^4` in `ℂ`. -/
theorem prod_pureOcticRelConj_linear_eq {m : ℤ} (hm : m < 0)
    (A B : QuadraticAlgebra ℤ m 0) :
    ∏ j : Fin 4, (quadToComplex hm A - pureOcticRelConj m j * quadToComplex hm B) =
      quadToComplex hm (A ^ 4 - QuadraticAlgebra.omega * B ^ 4) := by
  rw [Fin.prod_univ_four]
  set α₀ : ℂ := (absEighthRoot m : ℂ) * fourthRootOfI
  have h0 : pureOcticRelConj m 0 = α₀ := by simp [pureOcticRelConj, α₀]
  have h1 : pureOcticRelConj m 1 = Complex.I * α₀ := by simp [pureOcticRelConj, α₀]
  have h2 : pureOcticRelConj m 2 = -α₀ := by
    unfold pureOcticRelConj
    simp [sq, α₀]
  have h3 : pureOcticRelConj m 3 = -Complex.I * α₀ := by
    unfold pureOcticRelConj
    calc
      Complex.I ^ 3 * α₀ = Complex.I ^ 2 * Complex.I * α₀ := by ring
      _ = -Complex.I * α₀ := by rw [Complex.I_sq]; ring
  have hα04 : α₀ ^ 4 = quadToComplex hm QuadraticAlgebra.omega := by
    simpa [h0] using pureOcticRelConj_pow_four hm 0
  rw [h0, h1, h2, h3, map_sub, map_pow, map_mul, map_pow, ← hα04]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination
    -((quadToComplex hm A) ^ 2 * α₀ ^ 2 * (quadToComplex hm B) ^ 2 -
      α₀ ^ 4 * (quadToComplex hm B) ^ 4) * hI2

private theorem norm_I_pow_sub_I_pow_ge_sqrt2 {j j₀ : Fin 4} (hne : j ≠ j₀) :
    Real.sqrt 2 ≤ ‖Complex.I ^ (j : ℕ) - Complex.I ^ (j₀ : ℕ)‖ := by
  have hsq : 2 ≤ ‖Complex.I ^ (j : ℕ) - Complex.I ^ (j₀ : ℕ)‖ ^ 2 := by
    rw [complex_norm_sq_eq]
    fin_cases j <;> fin_cases j₀
    all_goals
      first
      | exact absurd rfl hne
      | (dsimp; norm_num [Complex.I_sq, Complex.I_pow_three])
  rw [← Real.sqrt_sq (norm_nonneg _)]
  exact Real.sqrt_le_sqrt hsq

private theorem prod_norm_I_pow_sub_eq_four (j₀ : Fin 4) :
    (∏ j ∈ Finset.univ.erase j₀, ‖Complex.I ^ (j : ℕ) - Complex.I ^ (j₀ : ℕ)‖) = 4 := by
  have h1i : ‖(1 : ℂ) - Complex.I‖ = Real.sqrt 2 := by
    rw [← Real.sqrt_sq (norm_nonneg _), complex_norm_sq_eq]; norm_num
  have hi1 : ‖Complex.I - 1‖ = Real.sqrt 2 := by
    rw [← norm_neg, neg_sub, h1i]
  have h1_neg_i : ‖(1 : ℂ) + Complex.I‖ = Real.sqrt 2 := by
    rw [← Real.sqrt_sq (norm_nonneg _), complex_norm_sq_eq]; norm_num
  have h_neg1_i : ‖(-1 : ℂ) - Complex.I‖ = Real.sqrt 2 := by
    rw [← Real.sqrt_sq (norm_nonneg _), complex_norm_sq_eq]; norm_num
  have h_neg1_neg_i : ‖(-1 : ℂ) + Complex.I‖ = Real.sqrt 2 := by
    rw [← Real.sqrt_sq (norm_nonneg _), complex_norm_sq_eq]; norm_num
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  have h2i : ‖(2 : ℂ) * Complex.I‖ = 2 := by rw [norm_mul, h2, Complex.norm_I, mul_one]
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  fin_cases j₀
  · change (∏ j ∈ Finset.univ.erase (0 : Fin 4), ‖Complex.I ^ (j : ℕ) - Complex.I ^ 0‖) = 4
    have herase : (Finset.univ.erase (0 : Fin 4)) = {1, 2, 3} := by decide
    rw [herase]
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true,
      Finset.prod_insert, Finset.prod_singleton]
    have e1 : Complex.I ^ (1 : Fin 4).val - Complex.I ^ 0 = Complex.I - 1 := by simp
    have e2 : Complex.I ^ (2 : Fin 4).val - Complex.I ^ 0 = -(2 : ℂ) := by
      simp [sq]; ring
    have e3 : Complex.I ^ (3 : Fin 4).val - Complex.I ^ 0 =
        -((1 : ℂ) + Complex.I) := by
      simp [pow_three]; ring
    rw [e1, e2, e3, norm_neg, norm_neg, hi1, h2, h1_neg_i]
    nlinarith [hsq2]
  · change (∏ j ∈ Finset.univ.erase (1 : Fin 4), ‖Complex.I ^ (j : ℕ) - Complex.I ^ 1‖) = 4
    have herase : (Finset.univ.erase (1 : Fin 4)) = {0, 2, 3} := by decide
    rw [herase]
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true,
      Finset.prod_insert, Finset.prod_singleton]
    have e0 : Complex.I ^ (0 : Fin 4).val - Complex.I ^ 1 = 1 - Complex.I := by simp
    have e2 : Complex.I ^ (2 : Fin 4).val - Complex.I ^ 1 = (-1 : ℂ) - Complex.I := by
      simp [sq]
    have e3 : Complex.I ^ (3 : Fin 4).val - Complex.I ^ 1 =
        -((2 : ℂ) * Complex.I) := by
      simp [pow_three]; ring
    rw [e0, e2, e3, norm_neg, h1i, h_neg1_i, h2i]
    nlinarith [hsq2]
  · change (∏ j ∈ Finset.univ.erase (2 : Fin 4), ‖Complex.I ^ (j : ℕ) - Complex.I ^ 2‖) = 4
    have herase : (Finset.univ.erase (2 : Fin 4)) = {0, 1, 3} := by decide
    rw [herase]
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true,
      Finset.prod_insert, Finset.prod_singleton]
    have e0 : Complex.I ^ (0 : Fin 4).val - Complex.I ^ 2 = (2 : ℂ) := by
      simp [sq]; ring
    have e1 : Complex.I ^ (1 : Fin 4).val - Complex.I ^ 2 = (1 : ℂ) + Complex.I := by
      simp [sq]; ring
    have e3 : Complex.I ^ (3 : Fin 4).val - Complex.I ^ 2 =
        -((-1 : ℂ) + Complex.I) := by
      simp [pow_three, sq]
    rw [e0, e1, e3, norm_neg, h2, h1_neg_i, h_neg1_neg_i]
    nlinarith [hsq2]
  · change (∏ j ∈ Finset.univ.erase (3 : Fin 4), ‖Complex.I ^ (j : ℕ) - Complex.I ^ 3‖) = 4
    have herase : (Finset.univ.erase (3 : Fin 4)) = {0, 1, 2} := by decide
    rw [herase]
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true,
      Finset.prod_insert, Finset.prod_singleton]
    have e0 : Complex.I ^ (0 : Fin 4).val - Complex.I ^ 3 = (1 : ℂ) + Complex.I := by
      simp [pow_three]
    have e1 : Complex.I ^ (1 : Fin 4).val - Complex.I ^ 3 = (2 : ℂ) * Complex.I := by
      simp [pow_three]; ring
    have e2 : Complex.I ^ (2 : Fin 4).val - Complex.I ^ 3 = (-1 : ℂ) + Complex.I := by
      simp [pow_three, sq]
    rw [e0, e1, e2, h1_neg_i, h2i, h_neg1_neg_i]
    nlinarith [hsq2]

/-- Pairwise conjugate separation lower bound `√2 * |m|^(1/8) ≤ ‖α^(j) - α^(j₀)‖` for `j ≠ j₀`. -/
theorem dist_pureOcticRelConj_ge {m : ℤ} {j j₀ : Fin 4} (hne : j ≠ j₀) :
    Real.sqrt 2 * absEighthRoot m ≤ ‖pureOcticRelConj m j - pureOcticRelConj m j₀‖ := by
  have hsub : pureOcticRelConj m j - pureOcticRelConj m j₀ =
      (Complex.I ^ (j : ℕ) - Complex.I ^ (j₀ : ℕ)) * ((absEighthRoot m : ℂ) * fourthRootOfI) := by
    unfold pureOcticRelConj
    ring
  rw [hsub, norm_mul, norm_mul, norm_fourthRootOfI, mul_one,
    Complex.norm_of_nonneg (absEighthRoot_nonneg m)]
  exact mul_le_mul_of_nonneg_right (norm_I_pow_sub_I_pow_ge_sqrt2 hne) (absEighthRoot_nonneg m)

/-- Exact conjugate separation product `∏_{j ≠ j₀} ‖α^(j) - α^(j₀)‖ = 4 * |m|^(3/8)`. -/
theorem prod_dist_pureOcticRelConj_eq (m : ℤ) (j₀ : Fin 4) :
    (∏ j ∈ Finset.univ.erase j₀, ‖pureOcticRelConj m j - pureOcticRelConj m j₀‖) =
      4 * absEighthRoot m ^ 3 := by
  have hterm : ∀ j : Fin 4,
      ‖pureOcticRelConj m j - pureOcticRelConj m j₀‖ =
        ‖Complex.I ^ (j : ℕ) - Complex.I ^ (j₀ : ℕ)‖ * absEighthRoot m := by
    intro j
    have hsub : pureOcticRelConj m j - pureOcticRelConj m j₀ =
        (Complex.I ^ (j : ℕ) - Complex.I ^ (j₀ : ℕ)) * ((absEighthRoot m : ℂ) * fourthRootOfI) := by
      unfold pureOcticRelConj
      ring
    rw [hsub, norm_mul, norm_mul, norm_fourthRootOfI, mul_one,
      Complex.norm_of_nonneg (absEighthRoot_nonneg m)]
  simp_rw [hterm]
  rw [Finset.prod_mul_distrib, prod_norm_I_pow_sub_eq_four, Finset.prod_const]
  have hcard : (Finset.univ.erase j₀).card = 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_fin]
  rw [hcard]

end ComplexConjugates

/-! ### Section 4.1 Thue conjugate inequalities -/

section ThueInequalities

/-- Maximum integer coordinate height `C = max(|a₁|, |b₁|, |a₂|, |b₂|)` of `(A, B)`. -/
def thueCoordHeight {m : ℤ} (A B : QuadraticAlgebra ℤ m 0) : ℝ :=
  max (max |(A.re : ℝ)| |(A.im : ℝ)|) (max |(B.re : ℝ)| |(B.im : ℝ)|)

private theorem thueCoordHeight_le_max_norm {m : ℤ} (hm : m < 0) (A B : QuadraticAlgebra ℤ m 0) :
    thueCoordHeight A B ≤ max ‖quadToComplex hm A‖ ‖quadToComplex hm B‖ := by
  have hle : ∀ w : QuadraticAlgebra ℤ m 0,
      max |(w.re : ℝ)| |(w.im : ℝ)| ≤ ‖quadToComplex hm w‖ := by
    intro w
    have hm1 : (m : ℝ) ≤ -1 := by
      have : m ≤ -1 := by omega
      exact_mod_cast this
    have hre : |(w.re : ℝ)| ≤ ‖quadToComplex hm w‖ := by
      rw [← Real.sqrt_sq (abs_nonneg _), ← Real.sqrt_sq (norm_nonneg _)]
      apply Real.sqrt_le_sqrt
      rw [sq_abs, norm_sq_quadToComplex hm w]
      nlinarith [sq_nonneg (w.im : ℝ)]
    have him : |(w.im : ℝ)| ≤ ‖quadToComplex hm w‖ := by
      rw [← Real.sqrt_sq (abs_nonneg _), ← Real.sqrt_sq (norm_nonneg _)]
      apply Real.sqrt_le_sqrt
      rw [sq_abs, norm_sq_quadToComplex hm w]
      nlinarith [sq_nonneg (w.re : ℝ), sq_nonneg (w.im : ℝ)]
    exact max_le hre him
  exact max_le_max (hle A) (hle B)

/-- **Symbolic Quartic Thue Conjugate Bound (`(1.1 / 0.9)^3 * (1 / 4) * C^(-3)`)**:
If `m < 0`, `‖quadToComplex hm (A^4 - ω B^4)‖ ≤ 1`, `j₀ : Fin 4` minimizes
`‖quadToComplex hm A - α^(j) * quadToComplex hm B‖`, and `B` satisfies the separation thresholds
`10 / ‖α^(j) - α^(j₀)‖ ≤ ‖B‖` (`j ≠ j₀`) and `10 / |m|^(1/8) ≤ ‖B‖`, then
`‖quadToComplex hm A - α^(j₀) * quadToComplex hm B‖ ≤ (11 / 9)^3 * (1 / 4) * C^(-3)`. -/
theorem thue_min_conjugate_le_symbolic {m : ℤ} (hm : m < 0)
    (A B : QuadraticAlgebra ℤ m 0)
    (hthue : ‖quadToComplex hm (A ^ 4 - QuadraticAlgebra.omega * B ^ 4)‖ ≤ 1)
    {j₀ : Fin 4}
    (hmin_j : ∀ j : Fin 4,
      ‖quadToComplex hm A - pureOcticRelConj m j₀ * quadToComplex hm B‖ ≤
        ‖quadToComplex hm A - pureOcticRelConj m j * quadToComplex hm B‖)
    (hB1 : ∀ j ∈ Finset.univ.erase j₀,
      10 / ‖pureOcticRelConj m j - pureOcticRelConj m j₀‖ ≤ ‖quadToComplex hm B‖)
    (hB2 : 10 / absEighthRoot m ≤ ‖quadToComplex hm B‖) :
    let C := thueCoordHeight A B
    ‖quadToComplex hm A - pureOcticRelConj m j₀ * quadToComplex hm B‖ ≤
      (11 / 9 : ℝ) ^ 3 * (1 / 4 : ℝ) * (C ^ 3)⁻¹ := by
  intro C
  let β : Fin 4 → ℂ := fun j ↦ quadToComplex hm A - pureOcticRelConj m j * quadToComplex hm B
  have hprod_le : (∏ j : Fin 4, ‖β j‖) ≤ 1 := by
    rw [← Complex.norm_prod]
    simpa [β, prod_pureOcticRelConj_linear_eq hm A B] using hthue
  have hβ0_le_one : ‖β j₀‖ ≤ 1 := by
    by_contra hgt
    have hgt1 : 1 < ‖β j₀‖ := lt_of_not_ge hgt
    have hpow4 : ‖β j₀‖ ^ 4 ≤ ∏ j : Fin 4, ‖β j‖ := by
      calc
        ‖β j₀‖ ^ 4 = ∏ _j : Fin 4, ‖β j₀‖ := by simp
        _ ≤ ∏ j : Fin 4, ‖β j‖ :=
          Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun j _ ↦ hmin_j j)
    have h1lt4 : 1 < ‖β j₀‖ ^ 4 := one_lt_pow₀ hgt1 (by decide)
    linarith
  have hr_ge : 1 ≤ absEighthRoot m := one_le_absEighthRoot hm
  have hB_pos : 0 < ‖quadToComplex hm B‖ := by
    have h10_pos : 0 < 10 / absEighthRoot m := div_pos (by norm_num) (by linarith)
    linarith
  have hβj_ge : ∀ j ∈ Finset.univ.erase j₀,
      (9 / 10 : ℝ) * ‖pureOcticRelConj m j - pureOcticRelConj m j₀‖ * ‖quadToComplex hm B‖ ≤
        ‖β j‖ := by
    intro j hj
    have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
    have hdist_pos : 0 < ‖pureOcticRelConj m j - pureOcticRelConj m j₀‖ := by
      have hge := dist_pureOcticRelConj_ge (m := m) hne
      have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      nlinarith
    have h10_le : 10 ≤ ‖pureOcticRelConj m j - pureOcticRelConj m j₀‖ * ‖quadToComplex hm B‖ := by
      have := (div_le_iff₀ hdist_pos).mp (hB1 j hj)
      linarith
    have hdiff_eq : β j₀ - β j =
        (pureOcticRelConj m j - pureOcticRelConj m j₀) * quadToComplex hm B := by
      dsimp [β]
      ring
    have htri : ‖β j₀ - β j‖ ≤ ‖β j₀‖ + ‖β j‖ := by
      simpa [sub_eq_add_neg] using norm_add_le (β j₀) (-β j)
    rw [hdiff_eq, norm_mul] at htri
    linarith
  have hprod_other :
      ((9 / 10 : ℝ) ^ 3 * (4 * absEighthRoot m ^ 3)) * ‖quadToComplex hm B‖ ^ 3 ≤
        ∏ j ∈ Finset.univ.erase j₀, ‖β j‖ := by
    have hcard : (Finset.univ.erase j₀).card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_fin]
    calc
      ((9 / 10 : ℝ) ^ 3 * (4 * absEighthRoot m ^ 3)) * ‖quadToComplex hm B‖ ^ 3 =
          ∏ j ∈ Finset.univ.erase j₀,
            ((9 / 10 : ℝ) * ‖pureOcticRelConj m j - pureOcticRelConj m j₀‖ *
              ‖quadToComplex hm B‖) := by
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
            Finset.prod_const, hcard, prod_dist_pureOcticRelConj_eq]
      _ ≤ ∏ j ∈ Finset.univ.erase j₀, ‖β j‖ :=
          Finset.prod_le_prod₀
            (fun j hj ↦ by
              have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
              have hge := dist_pureOcticRelConj_ge (m := m) hne
              positivity)
            hβj_ge
  have hsplit_prod : (∏ j : Fin 4, ‖β j‖) =
      ‖β j₀‖ * ∏ j ∈ Finset.univ.erase j₀, ‖β j‖ :=
    (Finset.mul_prod_erase Finset.univ (fun j ↦ ‖β j‖) (Finset.mem_univ j₀)).symm
  have hA_le : ‖quadToComplex hm A‖ ≤
      (11 / 10 : ℝ) * absEighthRoot m * ‖quadToComplex hm B‖ := by
    have h10_le : 10 ≤ absEighthRoot m * ‖quadToComplex hm B‖ := by
      have := (div_le_iff₀ (by linarith : 0 < absEighthRoot m)).mp hB2
      linarith
    have heqA : quadToComplex hm A = β j₀ + pureOcticRelConj m j₀ * quadToComplex hm B := by
      dsimp [β]; ring
    have htri : ‖quadToComplex hm A‖ ≤
        ‖β j₀‖ + ‖pureOcticRelConj m j₀ * quadToComplex hm B‖ := by
      rw [heqA]
      exact norm_add_le _ _
    rw [norm_mul, norm_pureOcticRelConj] at htri
    linarith
  have hC_le : C ≤ (11 / 10 : ℝ) * absEighthRoot m * ‖quadToComplex hm B‖ := by
    have hmax := thueCoordHeight_le_max_norm hm A B
    have hB_le : ‖quadToComplex hm B‖ ≤
        (11 / 10 : ℝ) * absEighthRoot m * ‖quadToComplex hm B‖ := by
      nlinarith
    exact hmax.trans (max_le hA_le hB_le)
  have hC_pos : 0 < C := by
    have hB_ne : B ≠ 0 := by
      intro h0
      rw [h0, map_zero, norm_zero] at hB_pos
      exact lt_irrefl 0 hB_pos
    have h1 : 1 ≤ max |(B.re : ℝ)| |(B.im : ℝ)| := by
      by_cases hre : B.re = 0
      · have him : B.im ≠ 0 := fun him ↦ hB_ne (QuadraticAlgebra.ext hre him)
        have : (1 : ℝ) ≤ |(B.im : ℝ)| := by
          have : 1 ≤ |B.im| := Int.one_le_abs him
          exact_mod_cast this
        exact le_max_of_le_right this
      · have : (1 : ℝ) ≤ |(B.re : ℝ)| := by
          have : 1 ≤ |B.re| := Int.one_le_abs hre
          exact_mod_cast this
        exact le_max_of_le_left this
    have h2 : max |(B.re : ℝ)| |(B.im : ℝ)| ≤ C := le_max_right _ _
    linarith
  have hC3_le : C ^ 3 ≤ ((11 / 10 : ℝ) * absEighthRoot m * ‖quadToComplex hm B‖) ^ 3 :=
    pow_le_pow_left₀ hC_pos.le hC_le 3
  have hβ0_mul : ‖β j₀‖ * (((9 / 10 : ℝ) ^ 3 * (4 * absEighthRoot m ^ 3)) *
      ‖quadToComplex hm B‖ ^ 3) ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left hprod_other (norm_nonneg (β j₀))
    linarith [hsplit_prod, hprod_le]
  have hβ0_C3 : ‖β j₀‖ * C ^ 3 ≤ (11 / 9 : ℝ) ^ 3 * (1 / 4 : ℝ) := by
    have hpos_r3 : 0 < absEighthRoot m ^ 3 * ‖quadToComplex hm B‖ ^ 3 := by positivity
    have hscale : C ^ 3 * ((9 / 10 : ℝ) ^ 3 * 4) ≤
        (11 / 10 : ℝ) ^ 3 * ((9 / 10 : ℝ) ^ 3 * (4 * absEighthRoot m ^ 3) *
          ‖quadToComplex hm B‖ ^ 3) := by
      have : ((11 / 10 : ℝ) * absEighthRoot m * ‖quadToComplex hm B‖) ^ 3 *
          ((9 / 10 : ℝ) ^ 3 * 4) =
          (11 / 10 : ℝ) ^ 3 * ((9 / 10 : ℝ) ^ 3 * (4 * absEighthRoot m ^ 3) *
            ‖quadToComplex hm B‖ ^ 3) := by ring
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hscale (norm_nonneg (β j₀))
    have hmul2 := mul_le_mul_of_nonneg_left hβ0_mul (by positivity : (0 : ℝ) ≤ (11 / 10 : ℝ) ^ 3)
    nlinarith
  exact (le_mul_inv_iff₀ (pow_pos hC_pos 3)).mpr hβ0_C3

/-- **Numerical Quartic Thue Conjugate Bound (`0.4564 * C^(-3)`) for `|B| ≥ 10`**:
Whenever `m < 0`, `‖quadToComplex hm (A^4 - ω B^4)‖ ≤ 1`, and `10 ≤ ‖quadToComplex hm B‖`, there
exists `j₀ : Fin 4` such that
`‖quadToComplex hm A - α^(j₀) * quadToComplex hm B‖ ≤ 0.4564 * C^(-3)`. -/
theorem thue_min_conjugate_le_of_norm_B_ge_ten {m : ℤ} (hm : m < 0)
    (A B : QuadraticAlgebra ℤ m 0)
    (hthue : ‖quadToComplex hm (A ^ 4 - QuadraticAlgebra.omega * B ^ 4)‖ ≤ 1)
    (hB10 : 10 ≤ ‖quadToComplex hm B‖) :
    let C := thueCoordHeight A B
    ∃ j₀ : Fin 4,
      ‖quadToComplex hm A - pureOcticRelConj m j₀ * quadToComplex hm B‖ ≤
        (4564 / 10000 : ℝ) * (C ^ 3)⁻¹ := by
  intro C
  let β : Fin 4 → ℂ := fun j ↦ quadToComplex hm A - pureOcticRelConj m j * quadToComplex hm B
  obtain ⟨j₀, _, hmin_j⟩ := Finset.exists_min_image Finset.univ (fun j ↦ ‖β j‖)
    ⟨0, Finset.mem_univ 0⟩
  refine ⟨j₀, ?_⟩
  have hprod_le : (∏ j : Fin 4, ‖β j‖) ≤ 1 := by
    rw [← Complex.norm_prod]
    simpa [β, prod_pureOcticRelConj_linear_eq hm A B] using hthue
  have hβ0_le_one : ‖β j₀‖ ≤ 1 := by
    by_contra hgt
    have hgt1 : 1 < ‖β j₀‖ := lt_of_not_ge hgt
    have hpow4 : ‖β j₀‖ ^ 4 ≤ ∏ j : Fin 4, ‖β j‖ := by
      calc
        ‖β j₀‖ ^ 4 = ∏ _j : Fin 4, ‖β j₀‖ := by simp
        _ ≤ ∏ j : Fin 4, ‖β j‖ :=
          Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun j hj ↦ hmin_j j hj)
    have h1lt4 : 1 < ‖β j₀‖ ^ 4 := one_lt_pow₀ hgt1 (by decide)
    linarith
  have hr_ge : 1 ≤ absEighthRoot m := one_le_absEighthRoot hm
  have hs2_ge : (7 / 5 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 5)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hβj_ge : ∀ j ∈ Finset.univ.erase j₀,
      (13 / 14 : ℝ) * ‖pureOcticRelConj m j - pureOcticRelConj m j₀‖ * ‖quadToComplex hm B‖ ≤
        ‖β j‖ := by
    intro j hj
    have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
    have hdist_ge : (7 / 5 : ℝ) ≤ ‖pureOcticRelConj m j - pureOcticRelConj m j₀‖ := by
      have hge := dist_pureOcticRelConj_ge (m := m) hne
      nlinarith
    have h14_le : 14 ≤ ‖pureOcticRelConj m j - pureOcticRelConj m j₀‖ * ‖quadToComplex hm B‖ := by
      nlinarith
    have hdiff_eq : β j₀ - β j =
        (pureOcticRelConj m j - pureOcticRelConj m j₀) * quadToComplex hm B := by
      dsimp [β]; ring
    have htri : ‖β j₀ - β j‖ ≤ ‖β j₀‖ + ‖β j‖ := by
      simpa [sub_eq_add_neg] using norm_add_le (β j₀) (-β j)
    rw [hdiff_eq, norm_mul] at htri
    linarith
  have hprod_other :
      ((13 / 14 : ℝ) ^ 3 * (4 * absEighthRoot m ^ 3)) * ‖quadToComplex hm B‖ ^ 3 ≤
        ∏ j ∈ Finset.univ.erase j₀, ‖β j‖ := by
    have hcard : (Finset.univ.erase j₀).card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_fin]
    calc
      ((13 / 14 : ℝ) ^ 3 * (4 * absEighthRoot m ^ 3)) * ‖quadToComplex hm B‖ ^ 3 =
          ∏ j ∈ Finset.univ.erase j₀,
            ((13 / 14 : ℝ) * ‖pureOcticRelConj m j - pureOcticRelConj m j₀‖ *
              ‖quadToComplex hm B‖) := by
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
            Finset.prod_const, hcard, prod_dist_pureOcticRelConj_eq]
      _ ≤ ∏ j ∈ Finset.univ.erase j₀, ‖β j‖ :=
          Finset.prod_le_prod₀
            (fun j hj ↦ by
              have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
              have hge := dist_pureOcticRelConj_ge (m := m) hne
              positivity)
            hβj_ge
  have hsplit_prod : (∏ j : Fin 4, ‖β j‖) =
      ‖β j₀‖ * ∏ j ∈ Finset.univ.erase j₀, ‖β j‖ :=
    (Finset.mul_prod_erase Finset.univ (fun j ↦ ‖β j‖) (Finset.mem_univ j₀)).symm
  have hA_le : ‖quadToComplex hm A‖ ≤
      (11 / 10 : ℝ) * absEighthRoot m * ‖quadToComplex hm B‖ := by
    have h10_le : 10 ≤ absEighthRoot m * ‖quadToComplex hm B‖ := by nlinarith
    have heqA : quadToComplex hm A = β j₀ + pureOcticRelConj m j₀ * quadToComplex hm B := by
      dsimp [β]; ring
    have htri : ‖quadToComplex hm A‖ ≤
        ‖β j₀‖ + ‖pureOcticRelConj m j₀ * quadToComplex hm B‖ := by
      rw [heqA]
      exact norm_add_le _ _
    rw [norm_mul, norm_pureOcticRelConj] at htri
    linarith
  have hC_le : C ≤ (11 / 10 : ℝ) * absEighthRoot m * ‖quadToComplex hm B‖ := by
    have hmax := thueCoordHeight_le_max_norm hm A B
    have hB_le : ‖quadToComplex hm B‖ ≤
        (11 / 10 : ℝ) * absEighthRoot m * ‖quadToComplex hm B‖ := by nlinarith
    exact hmax.trans (max_le hA_le hB_le)
  have hC_pos : 0 < C := by
    have hB_ne : B ≠ 0 := by
      intro h0
      rw [h0, map_zero, norm_zero] at hB10
      linarith
    have h1 : 1 ≤ max |(B.re : ℝ)| |(B.im : ℝ)| := by
      by_cases hre : B.re = 0
      · have him : B.im ≠ 0 := fun him ↦ hB_ne (QuadraticAlgebra.ext hre him)
        have : (1 : ℝ) ≤ |(B.im : ℝ)| := by
          have : 1 ≤ |B.im| := Int.one_le_abs him
          exact_mod_cast this
        exact le_max_of_le_right this
      · have : (1 : ℝ) ≤ |(B.re : ℝ)| := by
          have : 1 ≤ |B.re| := Int.one_le_abs hre
          exact_mod_cast this
        exact le_max_of_le_left this
    have h2 : max |(B.re : ℝ)| |(B.im : ℝ)| ≤ C := le_max_right _ _
    linarith
  have hC3_le : C ^ 3 ≤ ((11 / 10 : ℝ) * absEighthRoot m * ‖quadToComplex hm B‖) ^ 3 :=
    pow_le_pow_left₀ hC_pos.le hC_le 3
  have hβ0_mul : ‖β j₀‖ * (((13 / 14 : ℝ) ^ 3 * (4 * absEighthRoot m ^ 3)) *
      ‖quadToComplex hm B‖ ^ 3) ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left hprod_other (norm_nonneg (β j₀))
    linarith [hsplit_prod, hprod_le]
  have hβ0_C3 : ‖β j₀‖ * C ^ 3 ≤ 4564 / 10000 := by
    have hscale : C ^ 3 * ((13 / 14 : ℝ) ^ 3 * 4) ≤
        (11 / 10 : ℝ) ^ 3 * ((13 / 14 : ℝ) ^ 3 * (4 * absEighthRoot m ^ 3) *
          ‖quadToComplex hm B‖ ^ 3) := by
      have : ((11 / 10 : ℝ) * absEighthRoot m * ‖quadToComplex hm B‖) ^ 3 *
          ((13 / 14 : ℝ) ^ 3 * 4) =
          (11 / 10 : ℝ) ^ 3 * ((13 / 14 : ℝ) ^ 3 * (4 * absEighthRoot m ^ 3) *
            ‖quadToComplex hm B‖ ^ 3) := by ring
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hscale (norm_nonneg (β j₀))
    have hmul2 := mul_le_mul_of_nonneg_left hβ0_mul (by positivity : (0 : ℝ) ≤ (11 / 10 : ℝ) ^ 3)
    have hnum : (11 / 10 : ℝ) ^ 3 / ((13 / 14 : ℝ) ^ 3 * 4) ≤ 4564 / 10000 := by norm_num
    nlinarith
  exact (le_mul_inv_iff₀ (pow_pos hC_pos 3)).mpr hβ0_C3

end ThueInequalities

/-! ### Section 4.2 LLL first-vector bound and Gaál's `6 × 4` approximation lattice reduction -/

section LLLBoundReduction

/-- **LLL First-Vector Bound**:
For any LLL-reduced tuple `b : Fin k → V` (`0 < k`) in a real inner product space `V` and any
nonzero vector `v ∈ Submodule.span ℤ (Set.range b)`,
`‖b ⟨0, hk⟩‖^2 ≤ 2^(k - 1) * ‖v‖^2`. -/
theorem lll_first_vector_norm_sq_le {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {k : ℕ} (hk : 0 < k) {b : Fin k → V}
    (hlll : InnerProductSpace.IsLLLReducedBasis b)
    {v : V} (hv_mem : v ∈ Submodule.span ℤ (Set.range b)) (hv_ne : v ≠ 0) :
    ‖b ⟨0, hk⟩‖ ^ 2 ≤ (2 : ℝ) ^ (k - 1) * ‖v‖ ^ 2 := by
  let bStar := InnerProductSpace.gramSchmidt ℝ b
  let μ := InnerProductSpace.gramSchmidtCoeff b
  obtain ⟨horth, hdecomp⟩ :=
    InnerProductSpace.isGramSchmidtDecomposition_iff.mp
      (InnerProductSpace.isGramSchmidtDecomposition_gramSchmidt b)
  rw [InnerProductSpace.isLLLReducedBasis_iff, InnerProductSpace.isLLLReducedBasisWith_iff,
    InnerProductSpace.isLLLReducedWith_iff] at hlll
  obtain ⟨hμ, hlov⟩ := hlll
  have hb0_eq : b ⟨0, hk⟩ = bStar ⟨0, hk⟩ := by
    have h0 := hdecomp ⟨0, hk⟩
    have hempty : Finset.Iio (⟨0, hk⟩ : Fin k) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro j hj
      rw [Finset.mem_Iio] at hj
      exact Nat.not_lt_zero j.1 hj
    rw [hempty, Finset.sum_empty, add_zero] at h0
    exact h0
  have hstep : ∀ (i : ℕ) (hi : i + 1 < k),
      ‖bStar ⟨i, by omega⟩‖ ^ 2 ≤ 2 * ‖bStar ⟨i + 1, hi⟩‖ ^ 2 := by
    intro i hi
    let fi : Fin k := ⟨i, by omega⟩
    let fi1 : Fin k := ⟨i + 1, hi⟩
    have hl := hlov fi hi
    have hne : fi1 ≠ fi := by
      intro heq
      have := congrArg Fin.val heq
      dsimp [fi, fi1] at this
      omega
    have horth_i : ⟪bStar fi1, bStar fi⟫ = 0 := horth hne
    have hpyth : ‖bStar fi1 + μ fi1 fi • bStar fi‖ ^ 2 =
        ‖bStar fi1‖ ^ 2 + (μ fi1 fi) ^ 2 * ‖bStar fi‖ ^ 2 := by
      rw [norm_add_sq_real, inner_smul_right, horth_i, mul_zero, mul_zero, add_zero,
        norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hμ_sq : (μ fi1 fi) ^ 2 ≤ 1 / 4 := by
      have habs : |μ fi1 fi| ≤ 1 / 2 := hμ fi1 fi (by change i < i + 1; omega)
      have := pow_le_pow_left₀ (abs_nonneg _) habs 2
      rw [sq_abs] at this
      linarith
    have hprod_le : (μ fi1 fi) ^ 2 * ‖bStar fi‖ ^ 2 ≤ (1 / 4 : ℝ) * ‖bStar fi‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hμ_sq (sq_nonneg _)
    change ‖bStar fi‖ ^ 2 ≤ 2 * ‖bStar fi1‖ ^ 2
    linarith
  have hchain : ∀ (r : ℕ) (hr : r < k),
      ‖bStar ⟨0, hk⟩‖ ^ 2 ≤ (2 : ℝ) ^ r * ‖bStar ⟨r, hr⟩‖ ^ 2 := by
    intro r
    induction r with
    | zero =>
      intro hr
      simp
    | succ r ih =>
      intro hr
      have hprev := ih (by omega)
      have hs := hstep r hr
      calc
        ‖bStar ⟨0, hk⟩‖ ^ 2 ≤ (2 : ℝ) ^ r * ‖bStar ⟨r, by omega⟩‖ ^ 2 := hprev
        _ ≤ (2 : ℝ) ^ r * (2 * ‖bStar ⟨r + 1, hr⟩‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hs (by positivity)
        _ = (2 : ℝ) ^ (r + 1) * ‖bStar ⟨r + 1, hr⟩‖ ^ 2 := by ring
  rw [Submodule.mem_span_range_iff_exists_fun] at hv_mem
  obtain ⟨c, hc⟩ := hv_mem
  have hv_sum : v = ∑ i : Fin k, (c i : ℝ) • b i := by
    rw [← hc]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (Int.cast_smul_eq_zsmul ℝ (c i) (b i)).symm
  let supp : Finset (Fin k) := Finset.univ.filter (fun i ↦ c i ≠ 0)
  have hsupp_ne : supp.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hv_ne
    rw [hv_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi0 : c i = 0 := by
      by_contra hne
      have hmem : i ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
      rw [hempty] at hmem
      exact Finset.notMem_empty i hmem
    simp [hi0]
  let m : Fin k := supp.max' hsupp_ne
  have hm_mem : m ∈ supp := Finset.max'_mem supp hsupp_ne
  have hcm_ne : c m ≠ 0 := (Finset.mem_filter.mp hm_mem).2
  have hc_zero_gt : ∀ i : Fin k, m < i → c i = 0 := by
    intro i hgt
    by_contra hci
    have hi_mem : i ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hci⟩
    exact not_le_of_gt hgt (Finset.le_max' supp i hi_mem)
  have hinner_bi : ∀ i : Fin k, i ≤ m →
      ⟪bStar m, b i⟫ = if i = m then ‖bStar m‖ ^ 2 else 0 := by
    intro i him
    rw [hdecomp i, inner_add_right, inner_sum]
    have hsum0 : (∑ j ∈ Finset.Iio i, ⟪bStar m, μ i j • bStar j⟫) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [inner_smul_right]
      have hjm : m ≠ j := by
        have hji : j < i := Finset.mem_Iio.mp hj
        exact ne_of_gt (lt_of_lt_of_le hji him)
      rw [horth hjm, mul_zero]
    rw [hsum0, add_zero]
    split_ifs with heq
    · rw [heq]
      exact real_inner_self_eq_norm_sq (bStar m)
    · exact horth (Ne.symm heq)
  have hinner_v : ⟪bStar m, v⟫ = (c m : ℝ) * ‖bStar m‖ ^ 2 := by
    rw [hv_sum, inner_sum]
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin k)),
        ⟪bStar m, (c i : ℝ) • b i⟫ = if i = m then (c m : ℝ) * ‖bStar m‖ ^ 2 else 0 := by
      intro i _
      rw [inner_smul_right]
      rcases le_or_gt i m with hle | hgt
      · rw [hinner_bi i hle]
        split_ifs with heq
        · rw [heq]
        · ring
      · have hci0 : c i = 0 := hc_zero_gt i hgt
        have hne : i ≠ m := ne_of_gt hgt
        simp [hci0, hne]
    rw [Finset.sum_congr rfl hterm]
    simp
  have hbm_le_v : ‖bStar m‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    by_cases hbm0 : ‖bStar m‖ = 0
    · rw [hbm0]
      simp
    · have hbm_pos : 0 < ‖bStar m‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hbm0)
      have hcs := abs_real_inner_le_norm (bStar m) v
      rw [hinner_v, abs_mul, abs_of_nonneg (sq_nonneg ‖bStar m‖)] at hcs
      have hc1 : (1 : ℝ) ≤ |(c m : ℝ)| := by
        have : 1 ≤ |c m| := Int.one_le_abs hcm_ne
        exact_mod_cast this
      have h1 : ‖bStar m‖ ^ 2 ≤ |(c m : ℝ)| * ‖bStar m‖ ^ 2 := by
        nlinarith [sq_nonneg ‖bStar m‖]
      have h2 : ‖bStar m‖ ≤ ‖v‖ := by nlinarith
      exact pow_le_pow_left₀ (norm_nonneg _) h2 2
  have hpow_le : (2 : ℝ) ^ m.1 ≤ (2 : ℝ) ^ (k - 1) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  rw [hb0_eq]
  calc
    ‖bStar ⟨0, hk⟩‖ ^ 2 ≤ (2 : ℝ) ^ m.1 * ‖bStar m‖ ^ 2 := hchain m.1 m.2
    _ ≤ (2 : ℝ) ^ (k - 1) * ‖bStar m‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hpow_le (sq_nonneg _)
    _ ≤ (2 : ℝ) ^ (k - 1) * ‖v‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hbm_le_v (by positivity)

/-- Gaál's `6 × 4` approximation matrix associated to `m < 0`, a relative conjugate `αj : ℂ`, and
scaling factor `H : ℝ`. -/
noncomputable def gaalApproxMatrix {m : ℤ} (hm : m < 0) (αj : ℂ) (H : ℝ) :
    Matrix (Fin 6) (Fin 4) ℝ :=
  !![1, 0, 0, 0;
     0, 1, 0, 0;
     0, 0, 1, 0;
     0, 0, 0, 1;
     H, H * (quadToComplex hm QuadraticAlgebra.omega).re,
       H * (-αj).re, H * (-αj * quadToComplex hm QuadraticAlgebra.omega).re;
     0, H * (quadToComplex hm QuadraticAlgebra.omega).im,
       H * (-αj).im, H * (-αj * quadToComplex hm QuadraticAlgebra.omega).im]

/-- Column vectors of `gaalApproxMatrix hm αj H` in `EuclideanSpace ℝ (Fin 6)`. -/
noncomputable def gaalApproxCol {m : ℤ} (hm : m < 0) (αj : ℂ) (H : ℝ) (j : Fin 4) :
    EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 (fun r ↦ gaalApproxMatrix hm αj H r j)

/-- Coordinate evaluation of `gaalApproxCol`. -/
@[simp]
theorem gaalApproxCol_apply {m : ℤ} (hm : m < 0) (αj : ℂ) (H : ℝ) (j : Fin 4) (r : Fin 6) :
    gaalApproxCol hm αj H j r = gaalApproxMatrix hm αj H r j := by
  unfold gaalApproxCol
  rfl

/-- **Gaál's LLL Bound Reduction Lemma**:
Let `b : Fin 4 → EuclideanSpace ℝ (Fin 6)` be an LLL-reduced basis of the lattice spanned by the
columns of `gaalApproxMatrix hm αj H`. Suppose `(A, B) ≠ (0, 0)` in `QuadraticAlgebra ℤ m 0` has
coordinate height `C = thueCoordHeight A B ≤ C₀` (`0 < C₀`, `0 ≤ d`, `0 ≤ H`) satisfying
`‖quadToComplex hm A - αj * quadToComplex hm B‖ ≤ d * (C^3)⁻¹`. If `Real.sqrt 40 * C₀ ≤ ‖b 0‖`,
then `C ≤ (d * H / C₀) ^ (1 / 3 : ℝ)`. -/
theorem gaal_lll_bound_reduction {m : ℤ} (hm : m < 0) (αj : ℂ) {H d C₀ : ℝ}
    (hH : 0 ≤ H) (hd : 0 ≤ d) (hC0 : 0 < C₀)
    {b : Fin 4 → EuclideanSpace ℝ (Fin 6)}
    (hlll : InnerProductSpace.IsLLLReducedBasis b)
    (hspan : Submodule.span ℤ (Set.range b) =
      Submodule.span ℤ (Set.range (gaalApproxCol hm αj H)))
    (hb0 : Real.sqrt 40 * C₀ ≤ ‖b 0‖)
    {A B : QuadraticAlgebra ℤ m 0}
    (hne : A ≠ 0 ∨ B ≠ 0)
    (hC_le : thueCoordHeight A B ≤ C₀)
    (happrox : ‖quadToComplex hm A - αj * quadToComplex hm B‖ ≤
      d * (thueCoordHeight A B ^ 3)⁻¹) :
    thueCoordHeight A B ≤ (d * H / C₀) ^ (1 / 3 : ℝ) := by
  let C := thueCoordHeight A B
  have hC_ge1 : 1 ≤ C := by
    dsimp [C, thueCoordHeight]
    rcases hne with hA | hB
    · by_cases hre : A.re = 0
      · have him : A.im ≠ 0 := fun him ↦ hA (QuadraticAlgebra.ext hre him)
        have : (1 : ℝ) ≤ |(A.im : ℝ)| := by exact_mod_cast Int.one_le_abs him
        exact le_trans this (le_trans (le_max_right _ _) (le_max_left _ _))
      · have : (1 : ℝ) ≤ |(A.re : ℝ)| := by exact_mod_cast Int.one_le_abs hre
        exact le_trans this (le_trans (le_max_left _ _) (le_max_left _ _))
    · by_cases hre : B.re = 0
      · have him : B.im ≠ 0 := fun him ↦ hB (QuadraticAlgebra.ext hre him)
        have : (1 : ℝ) ≤ |(B.im : ℝ)| := by exact_mod_cast Int.one_le_abs him
        exact le_trans this (le_trans (le_max_right _ _) (le_max_right _ _))
      · have : (1 : ℝ) ≤ |(B.re : ℝ)| := by exact_mod_cast Int.one_le_abs hre
        exact le_trans this (le_trans (le_max_left _ _) (le_max_right _ _))
  have hC_pos : 0 < C := by linarith
  let coeffs : Fin 4 → ℤ := ![A.re, A.im, B.re, B.im]
  let v : EuclideanSpace ℝ (Fin 6) := ∑ j : Fin 4, coeffs j • gaalApproxCol hm αj H j
  have hv_mem : v ∈ Submodule.span ℤ (Set.range b) := by
    rw [hspan, Submodule.mem_span_range_iff_exists_fun]
    exact ⟨coeffs, rfl⟩
  have hv_coord :
      v 0 = (A.re : ℝ) ∧ v 1 = (A.im : ℝ) ∧ v 2 = (B.re : ℝ) ∧ v 3 = (B.im : ℝ) ∧
      v 4 = H * (quadToComplex hm A - αj * quadToComplex hm B).re ∧
      v 5 = H * (quadToComplex hm A - αj * quadToComplex hm B).im := by
    have hlin : quadToComplex hm A - αj * quadToComplex hm B =
        (A.re : ℂ) + (A.im : ℂ) * quadToComplex hm QuadraticAlgebra.omega +
          (B.re : ℂ) * (-αj) +
          (B.im : ℂ) * (-αj * quadToComplex hm QuadraticAlgebra.omega) := by
      simp only [quadToComplex, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
        QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega, Int.cast_zero, Int.cast_one]
      ring
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [v, coeffs, Fin.sum_univ_four, gaalApproxMatrix, zsmul_eq_mul]
    · simp [v, coeffs, Fin.sum_univ_four, gaalApproxMatrix, zsmul_eq_mul]
    · simp [v, coeffs, Fin.sum_univ_four, gaalApproxMatrix, zsmul_eq_mul]
    · simp [v, coeffs, Fin.sum_univ_four, gaalApproxMatrix, zsmul_eq_mul]
    · rw [hlin]
      simp [v, coeffs, Fin.sum_univ_four, gaalApproxMatrix, zsmul_eq_mul]
      ring
    · rw [hlin]
      simp [v, coeffs, Fin.sum_univ_four, gaalApproxMatrix, zsmul_eq_mul]
      ring
  obtain ⟨hv0, hv1, hv2, hv3, hv4, hv5⟩ := hv_coord
  have hv_ne : v ≠ 0 := by
    intro hvz
    have h0 : v 0 = 0 := by simp [hvz]
    have h1 : v 1 = 0 := by simp [hvz]
    have h2 : v 2 = 0 := by simp [hvz]
    have h3 : v 3 = 0 := by simp [hvz]
    rw [hv0] at h0; rw [hv1] at h1; rw [hv2] at h2; rw [hv3] at h3
    have hAre : A.re = 0 := by exact_mod_cast h0
    have hAim : A.im = 0 := by exact_mod_cast h1
    have hBre : B.re = 0 := by exact_mod_cast h2
    have hBim : B.im = 0 := by exact_mod_cast h3
    rcases hne with hA | hB
    · exact hA (QuadraticAlgebra.ext hAre hAim)
    · exact hB (QuadraticAlgebra.ext hBre hBim)
  have hv_norm_sq : ‖v‖ ^ 2 =
      (A.re : ℝ) ^ 2 + (A.im : ℝ) ^ 2 + (B.re : ℝ) ^ 2 + (B.im : ℝ) ^ 2 +
        H ^ 2 * ‖quadToComplex hm A - αj * quadToComplex hm B‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_six]
    simp only [hv0, hv1, hv2, hv3, hv4, hv5, complex_norm_sq_eq]
    ring
  have hcoords_le : (A.re : ℝ) ^ 2 + (A.im : ℝ) ^ 2 + (B.re : ℝ) ^ 2 + (B.im : ℝ) ^ 2 ≤
      4 * C₀ ^ 2 := by
    have h1 : |(A.re : ℝ)| ≤ C₀ := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hC_le
    have h2 : |(A.im : ℝ)| ≤ C₀ := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hC_le
    have h3 : |(B.re : ℝ)| ≤ C₀ := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hC_le
    have h4 : |(B.im : ℝ)| ≤ C₀ := (le_trans (le_max_right _ _) (le_max_right _ _)).trans hC_le
    have s1 : (A.re : ℝ) ^ 2 ≤ C₀ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have s2 : (A.im : ℝ) ^ 2 ≤ C₀ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    have s3 : (B.re : ℝ) ^ 2 ≤ C₀ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h3 2
    have s4 : (B.im : ℝ) ^ 2 ≤ C₀ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h4 2
    linarith
  have hrem_le : H ^ 2 * ‖quadToComplex hm A - αj * quadToComplex hm B‖ ^ 2 ≤
      (d * H * (C ^ 3)⁻¹) ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) happrox 2
    have hmul := mul_le_mul_of_nonneg_left hsq (sq_nonneg H)
    linarith [show H ^ 2 * (d * (C ^ 3)⁻¹) ^ 2 = (d * H * (C ^ 3)⁻¹) ^ 2 by ring]
  have hb0_sq : 40 * C₀ ^ 2 ≤ ‖b 0‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hb0 2
    have h40 : (Real.sqrt 40 * C₀) ^ 2 = 40 * C₀ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
    linarith
  have hlll_bound : ‖b 0‖ ^ 2 ≤ 8 * ‖v‖ ^ 2 := by
    have h := lll_first_vector_norm_sq_le (by decide : 0 < 4) hlll hv_mem hv_ne
    norm_num at h
    exact h
  have hC0_sq_le : C₀ ^ 2 ≤ (d * H * (C ^ 3)⁻¹) ^ 2 := by
    linarith [hb0_sq, hlll_bound, hv_norm_sq, hcoords_le, hrem_le]
  have hC0_le : C₀ ≤ d * H * (C ^ 3)⁻¹ := by
    have hrhs_nonneg : 0 ≤ d * H * (C ^ 3)⁻¹ := by positivity
    rw [← Real.sqrt_sq hC0.le, ← Real.sqrt_sq hrhs_nonneg]
    exact Real.sqrt_le_sqrt hC0_sq_le
  have hC3_le : C ^ 3 ≤ d * H / C₀ := by
    have h1 : C₀ * C ^ 3 ≤ d * H := by
      have := mul_le_mul_of_nonneg_right hC0_le (pow_pos hC_pos 3).le
      rwa [mul_assoc, inv_mul_cancel₀ (pow_pos hC_pos 3).ne', mul_one] at this
    exact (le_div_iff₀ hC0).mpr (by linarith)
  have hrpow := Real.rpow_le_rpow (pow_nonneg hC_pos.le 3) hC3_le (by norm_num : (0 : ℝ) ≤ 1 / 3)
  have hcube_inv : (C ^ 3) ^ (1 / 3 : ℝ) = C := by
    rw [← Real.rpow_natCast C 3, ← Real.rpow_mul hC_pos.le]
    norm_num
  rwa [hcube_inv] at hrpow

end LLLBoundReduction

end Papers.arxiv_2402_09293
