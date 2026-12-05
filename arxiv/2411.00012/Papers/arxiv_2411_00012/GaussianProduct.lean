module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thang Pang Ern, "Finding Squares in a
   Product of Squares", arXiv:2411.00012, https://arxiv.org/abs/2411.00012. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Mathlib.NumberTheory.PrimeCounting

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Gaussian Products, Square-Row Angles, and Prime-Square Bounds

Formalization in Lean 4 under standard Lean axioms of Section 1 and the first half of Section 2
(`lines 59–170`) of Thang Pang Ern, *Finding Squares in a Product involving Squares*,
`arXiv:2411.00012v1` (`main.tex`).

This module develops:
1. The core arithmetic and analytic objects of the paper: the shifted-square product
   $P_n = \prod_{k=1}^n (k^2 + 1)$ (`Papers.«arxiv-2411.00012».sqPlusOneProd`), the Gaussian product
   $\prod_{k=1}^n (k + i)$ (`Papers.«arxiv-2411.00012».gaussShiftProd`), the diagonal-angle sum
   $\sum_{k=1}^n \arctan(1/k)$ (`Papers.«arxiv-2411.00012».invArctanSum`), and the Euclidean
   $n$-square row
   vertices (`Papers.«arxiv-2411.00012».squareRowBottom`,
   `Papers.«arxiv-2411.00012».squareRowTopRight`) in
   `EuclideanSpace ℝ (Fin 2)`.
2. The three-square Euclidean angle identity $\alpha + \beta + \gamma = \pi / 2$ and its $n$-square
   generalization, the complex-argument identity for $(1 + i)(2 + i)(3 + i)$, divergence of the
   arctangent series $\sum_{k=1}^\infty \arctan(1/k)$, and the arctangent addition formula together
   with its principal-branch domain guard.
3. The Gaussian-norm reduction of purely imaginary $\prod_{k=1}^n (k + i)$ to the Diophantine
   equation $P_n = b^2$, the 2017 China Western Mathematical Invitational prime-square bound
   ($p^2 \mid P_n \implies p < 2n$), the prime-factorization and logarithmic factorial inequality
   comparing $(n!)^2$ with $P_n$, and the exact $2$-adic valuation $v_2(P_n) = \lceil n / 2 \rceil$.

## Main declarations

- **Core products, angle sums, and Euclidean square-row geometry**:
  - `Papers.«arxiv-2411.00012».sqPlusOneProd`, `Papers.«arxiv-2411.00012».sqPlusOneProd_def`,
    `Papers.«arxiv-2411.00012».sqPlusOneProd_zero`, `Papers.«arxiv-2411.00012».sqPlusOneProd_one`,
    `Papers.«arxiv-2411.00012».sqPlusOneProd_two`, `Papers.«arxiv-2411.00012».sqPlusOneProd_three`,
    `Papers.«arxiv-2411.00012».sqPlusOneProd_succ`, `Papers.«arxiv-2411.00012».sqPlusOneProd_pos`,
    `Papers.«arxiv-2411.00012».sqPlusOneProd_ne_zero`.
  - `Papers.«arxiv-2411.00012».gaussShiftProd`, `Papers.«arxiv-2411.00012».gaussShiftProd_def`,
    `Papers.«arxiv-2411.00012».gaussShiftProd_zero`, `Papers.«arxiv-2411.00012».gaussShiftProd_one`,
    `Papers.«arxiv-2411.00012».gaussShiftProd_two`,
    `Papers.«arxiv-2411.00012».gaussShiftProd_three`,
    `Papers.«arxiv-2411.00012».gaussShiftProd_succ`,
    `Papers.«arxiv-2411.00012».gaussShiftProd_ne_zero`.
  - `Papers.«arxiv-2411.00012».invArctanSum`, `Papers.«arxiv-2411.00012».invArctanSum_def`,
    `Papers.«arxiv-2411.00012».invArctanSum_zero`, `Papers.«arxiv-2411.00012».invArctanSum_one`,
    `Papers.«arxiv-2411.00012».invArctanSum_succ`, `Papers.«arxiv-2411.00012».invArctanSum_nonneg`,
    `Papers.«arxiv-2411.00012».invArctanSum_mono`.
  - `Papers.«arxiv-2411.00012».squareRowBottom`, `Papers.«arxiv-2411.00012».squareRowTopRight`,
    `Papers.«arxiv-2411.00012».angle_squareRow`, `Papers.«arxiv-2411.00012».sum_angle_squareRow`,
    `Papers.«arxiv-2411.00012».three_square_angle_gamma`,
    `Papers.«arxiv-2411.00012».three_square_angle_sum`.
- **Complex arguments, series divergence, and arctangent addition**:
  - `Papers.«arxiv-2411.00012».arctan_one_div_two_add_arctan_one_div_three`,
    `Papers.«arxiv-2411.00012».invArctanSum_two_eq_arctan_three`,
    `Papers.«arxiv-2411.00012».invArctanSum_three`.
  - `Papers.«arxiv-2411.00012».arg_natCast_add_I`,
  `Papers.«arxiv-2411.00012».arg_gaussShiftProd_three`,
    `Papers.«arxiv-2411.00012».arg_gaussShiftProd_apply_three`,
    `Papers.«arxiv-2411.00012».arg_one_add_I_add_arg_two_add_I_add_arg_three_add_I`,
    `Papers.«arxiv-2411.00012».sum_arg_natCast_add_I`,
    `Papers.«arxiv-2411.00012».coe_angle_arg_gaussShiftProd`.
  - `Papers.«arxiv-2411.00012».tendsto_invArctanSum_atTop`,
  `Papers.«arxiv-2411.00012».not_summable_arctan_one_div`,
    `Papers.«arxiv-2411.00012».not_summable_arctan_one_div_succ`.
  - `Papers.«arxiv-2411.00012».arctan_one_div_add_arctan_one_div`,
    `Papers.«arxiv-2411.00012».arctan_two_add_arctan_two_ne`.
- **Gaussian-norm reduction, prime-square bound, log-prime inequality, and $2$-adic valuation**:
  - `Papers.«arxiv-2411.00012».normSq_gaussShiftProd`,
  `Papers.«arxiv-2411.00012».norm_gaussShiftProd`,
    `Papers.«arxiv-2411.00012».prod_sqrt_sq_add_one_eq`,
    `Papers.«arxiv-2411.00012».exists_int_re_im_gaussShiftProd`,
    `Papers.«arxiv-2411.00012».exists_int_re_im_sq_add_sq_gaussShiftProd`,
    `Papers.«arxiv-2411.00012».exists_pos_sq_sqPlusOneProd_of_re_eq_zero`,
    `Papers.«arxiv-2411.00012».isSquare_sqPlusOneProd_of_re_eq_zero`,
    `Papers.«arxiv-2411.00012».isSquare_sqPlusOneProd_three`.
  - `Papers.«arxiv-2411.00012».lt_two_mul_of_prime_sq_dvd_sqPlusOneProd`.
  - `Papers.«arxiv-2411.00012».factorial_sq_lt_sqPlusOneProd`,
    `Papers.«arxiv-2411.00012».factorial_eq_prod_primesLE_padicValNat`,
    `Papers.«arxiv-2411.00012».sqPlusOneProd_eq_prod_primesBelow_two_mul_of_isSquare`,
    `Papers.«arxiv-2411.00012».sqPlusOneProd_two_ne_prod_primesBelow_four`,
    `Papers.«arxiv-2411.00012».sum_padicValNat_factorial_mul_log_lt_primeFactors`,
    `Papers.«arxiv-2411.00012».sum_padicValNat_factorial_mul_log_lt`.
  - `Papers.«arxiv-2411.00012».padicValNat_two_sqPlusOneProd`,
    `Papers.«arxiv-2411.00012».padicValNat_two_sqPlusOneProd_eq_ceil_div_two`,
    `Papers.«arxiv-2411.00012».natCast_padicValNat_two_sqPlusOneProd_eq_ceil_div_two`.

## Source correspondence

Corresponds to `main.tex` (`lines 59–170`):
- Three-square geometry problem (`lines 60–108`, `\label{fig:The three square geometry problem}`):
  `Papers.«arxiv-2411.00012».squareRowBottom`, `Papers.«arxiv-2411.00012».squareRowTopRight`,
  `Papers.«arxiv-2411.00012».three_square_angle_gamma`,
  `Papers.«arxiv-2411.00012».three_square_angle_sum`,
  `Papers.«arxiv-2411.00012».arctan_one_div_two_add_arctan_one_div_three`,
  `Papers.«arxiv-2411.00012».invArctanSum_three`.
- Complex-argument identity Eq. (1) and $n$-square angle sum Eq. (2) (`lines 110–115`):
  `Papers.«arxiv-2411.00012».arg_natCast_add_I`,
  `Papers.«arxiv-2411.00012».arg_gaussShiftProd_three`,
  `Papers.«arxiv-2411.00012».arg_gaussShiftProd_apply_three`,
  `Papers.«arxiv-2411.00012».arg_one_add_I_add_arg_two_add_I_add_arg_three_add_I`,
  `Papers.«arxiv-2411.00012».sum_arg_natCast_add_I`,
  `Papers.«arxiv-2411.00012».coe_angle_arg_gaussShiftProd`,
  `Papers.«arxiv-2411.00012».sum_angle_squareRow`.
- Divergence of $\sum_{k=1}^n \arctan(1/k)$, Eq. (3) (`lines 116–119`):
  `Papers.«arxiv-2411.00012».tendsto_invArctanSum_atTop`,
  `Papers.«arxiv-2411.00012».not_summable_arctan_one_div`,
  `Papers.«arxiv-2411.00012».not_summable_arctan_one_div_succ`.
- Arctangent addition formula Eq. (4) (`lines 119–121`):
  `Real.arctan_add`, `Papers.«arxiv-2411.00012».arctan_one_div_add_arctan_one_div`,
  `Papers.«arxiv-2411.00012».invArctanSum_two_eq_arctan_three`,
  `Papers.«arxiv-2411.00012».arctan_two_add_arctan_two_ne`.
- Modulus/norm reduction Eqs. (5)–(7) (`lines 123–130`):
  `Papers.«arxiv-2411.00012».normSq_gaussShiftProd`,
  `Papers.«arxiv-2411.00012».norm_gaussShiftProd`,
  `Papers.«arxiv-2411.00012».prod_sqrt_sq_add_one_eq`,
  `Papers.«arxiv-2411.00012».exists_int_re_im_gaussShiftProd`,
  `Papers.«arxiv-2411.00012».exists_pos_sq_sqPlusOneProd_of_re_eq_zero`,
  `Papers.«arxiv-2411.00012».isSquare_sqPlusOneProd_of_re_eq_zero`.
- Prime-square divisor bound (`lines 135–141`, Eq. (8)):
  `Papers.«arxiv-2411.00012».lt_two_mul_of_prime_sq_dvd_sqPlusOneProd`.
- Factorial comparison and prime-factorization logarithmic inequality Eqs. (10)–(15)
  (`lines 149–162`): `Papers.«arxiv-2411.00012».factorial_sq_lt_sqPlusOneProd`,
  `Papers.«arxiv-2411.00012».factorial_eq_prod_primesLE_padicValNat`,
  `Papers.«arxiv-2411.00012».sqPlusOneProd_eq_prod_primesBelow_two_mul_of_isSquare`,
  `Papers.«arxiv-2411.00012».sum_padicValNat_factorial_mul_log_lt_primeFactors`,
  `Papers.«arxiv-2411.00012».sum_padicValNat_factorial_mul_log_lt`.
- $2$-adic valuation $\alpha_2 = \lceil n / 2 \rceil$ (`lines 163–170`):
  `Papers.arxiv_2411_00012.padicValNat_two_sqPlusOneProd`,
  `Papers.arxiv_2411_00012.padicValNat_two_sqPlusOneProd_eq_ceil_div_two`,
  `Papers.arxiv_2411_00012.natCast_padicValNat_two_sqPlusOneProd_eq_ceil_div_two`.
-/

public section

namespace Papers.arxiv_2411_00012

open scoped EuclideanGeometry Topology

/-! ### Core definitions and evaluation APIs -/

/-- The finite product $P_n = \prod_{k=1}^n (k^2 + 1)$ of shifted squares. -/
def sqPlusOneProd (n : ℕ) : ℕ :=
  ∏ k ∈ Finset.Icc 1 n, (k ^ 2 + 1)

/-- Explicit Finset-product unfolding of `sqPlusOneProd`. -/
theorem sqPlusOneProd_def (n : ℕ) :
    sqPlusOneProd n = ∏ k ∈ Finset.Icc 1 n, (k ^ 2 + 1) := by
  rfl

@[simp, grind =]
theorem sqPlusOneProd_zero : sqPlusOneProd 0 = 1 := by
  simp [sqPlusOneProd]

/-- Step recurrence $P_{n+1} = P_n ((n + 1)^2 + 1)$ for `sqPlusOneProd`. -/
theorem sqPlusOneProd_succ (n : ℕ) :
    sqPlusOneProd (n + 1) = sqPlusOneProd n * ((n + 1) ^ 2 + 1) := by
  rw [sqPlusOneProd, sqPlusOneProd, Finset.prod_Icc_succ_top (Nat.le_add_left 1 n)]

@[simp, grind =]
theorem sqPlusOneProd_one : sqPlusOneProd 1 = 2 := by
  rw [sqPlusOneProd_succ, sqPlusOneProd_zero]
  norm_num

/-- Evaluation $P_2 = (1^2 + 1)(2^2 + 1) = 10$. -/
theorem sqPlusOneProd_two : sqPlusOneProd 2 = 10 := by
  rw [sqPlusOneProd_succ, sqPlusOneProd_one]
  norm_num

/-- Evaluation $P_3 = (1^2 + 1)(2^2 + 1)(3^2 + 1) = 100$. -/
theorem sqPlusOneProd_three : sqPlusOneProd 3 = 100 := by
  rw [sqPlusOneProd_succ, sqPlusOneProd_two]
  norm_num

/-- Every shifted-square product $P_n$ is strictly positive. -/
theorem sqPlusOneProd_pos (n : ℕ) : 0 < sqPlusOneProd n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sqPlusOneProd_succ]
    positivity

/-- Every shifted-square product $P_n$ is nonzero. -/
theorem sqPlusOneProd_ne_zero (n : ℕ) : sqPlusOneProd n ≠ 0 :=
  (sqPlusOneProd_pos n).ne'

/-- The finite Gaussian product $\prod_{k=1}^n (k + i)$ in $\mathbb{C}$. -/
noncomputable def gaussShiftProd (n : ℕ) : ℂ :=
  ∏ k ∈ Finset.Icc 1 n, ((k : ℂ) + Complex.I)

/-- Explicit Finset-product unfolding of `gaussShiftProd`. -/
theorem gaussShiftProd_def (n : ℕ) :
    gaussShiftProd n = ∏ k ∈ Finset.Icc 1 n, ((k : ℂ) + Complex.I) := by
  rfl

@[simp, grind =]
theorem gaussShiftProd_zero : gaussShiftProd 0 = 1 := by
  simp [gaussShiftProd]

/-- Step recurrence $\prod_{k=1}^{n+1} (k + i) = (\prod_{k=1}^n (k + i))((n + 1) + i)$. -/
theorem gaussShiftProd_succ (n : ℕ) :
    gaussShiftProd (n + 1) = gaussShiftProd n * (((n + 1 : ℕ) : ℂ) + Complex.I) := by
  rw [gaussShiftProd, gaussShiftProd, Finset.prod_Icc_succ_top (Nat.le_add_left 1 n)]

@[simp, grind =]
theorem gaussShiftProd_one : gaussShiftProd 1 = 1 + Complex.I := by
  rw [gaussShiftProd_succ, gaussShiftProd_zero]
  simp

/-- Evaluation $(1 + i)(2 + i) = 1 + 3 i$. -/
theorem gaussShiftProd_two : gaussShiftProd 2 = 1 + 3 * Complex.I := by
  rw [gaussShiftProd_succ, gaussShiftProd_one]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Evaluation $(1 + i)(2 + i)(3 + i) = 10 i$. -/
theorem gaussShiftProd_three : gaussShiftProd 3 = 10 * Complex.I := by
  rw [gaussShiftProd_succ, gaussShiftProd_two]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Every Gaussian product $\prod_{k=1}^n (k + i)$ is nonzero in $\mathbb{C}$. -/
theorem gaussShiftProd_ne_zero (n : ℕ) : gaussShiftProd n ≠ 0 := by
  rw [gaussShiftProd, Finset.prod_ne_zero_iff]
  intro k _ hk
  have him : (((k : ℂ) + Complex.I).im) = (0 : ℂ).im := congrArg Complex.im hk
  simp at him

/-- The partial sum $\sum_{k=1}^n \arctan(1 / k)$ of unit-height square-row diagonal angles. -/
noncomputable def invArctanSum (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, Real.arctan (1 / (k : ℝ))

/-- Explicit Finset-sum unfolding of `invArctanSum`. -/
theorem invArctanSum_def (n : ℕ) :
    invArctanSum n = ∑ k ∈ Finset.Icc 1 n, Real.arctan (1 / (k : ℝ)) := by
  rfl

@[simp, grind =]
theorem invArctanSum_zero : invArctanSum 0 = 0 := by
  simp [invArctanSum]

/-- Step recurrence for `invArctanSum`. -/
theorem invArctanSum_succ (n : ℕ) :
    invArctanSum (n + 1) = invArctanSum n + Real.arctan (1 / ((n + 1 : ℕ) : ℝ)) := by
  rw [invArctanSum, invArctanSum, Finset.sum_Icc_succ_top (Nat.le_add_left 1 n)]

@[simp, grind =]
theorem invArctanSum_one : invArctanSum 1 = Real.pi / 4 := by
  rw [invArctanSum_succ, invArctanSum_zero]
  simp

/-- The partial sum `invArctanSum n` is nonnegative for every $n \in \mathbb{N}$. -/
theorem invArctanSum_nonneg (n : ℕ) : 0 ≤ invArctanSum n := by
  rw [invArctanSum]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  rw [Real.arctan_nonneg]
  positivity

/-- The sequence `invArctanSum` is monotone on $\mathbb{N}$. -/
theorem invArctanSum_mono : Monotone invArctanSum := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rw [invArctanSum_succ]
  have hterm : 0 ≤ Real.arctan (1 / ((n + 1 : ℕ) : ℝ)) := by
    rw [Real.arctan_nonneg]
    positivity
  linarith

/-! ### Three-square geometry, complex arguments, series divergence, and arctangent addition -/

/-- The bottom-row vertex $(j s, 0) \in \mathbb{R}^2$ of a horizontal row of congruent squares of
side length $s$. -/
noncomputable def squareRowBottom (s : ℝ) (j : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  Complex.orthonormalBasisOneI.repr (((j : ℝ) * s : ℝ) : ℂ)

/-- Explicit unfolding of `squareRowBottom`. -/
theorem squareRowBottom_def (s : ℝ) (j : ℕ) :
    squareRowBottom s j = Complex.orthonormalBasisOneI.repr (((j : ℝ) * s : ℝ) : ℂ) := by
  rfl

@[simp, grind =]
theorem squareRowBottom_zero (s : ℝ) : squareRowBottom s 0 = 0 := by
  simp [squareRowBottom]

/-- The top-right vertex $(n s, s) \in \mathbb{R}^2$ of a horizontal row of $n$ congruent squares
of side length $s$. -/
noncomputable def squareRowTopRight (s : ℝ) (n : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  Complex.orthonormalBasisOneI.repr ((((n : ℝ) * s : ℝ) : ℂ) + (s : ℂ) * Complex.I)

/-- Explicit unfolding of `squareRowTopRight`. -/
theorem squareRowTopRight_def (s : ℝ) (n : ℕ) :
    squareRowTopRight s n =
      Complex.orthonormalBasisOneI.repr ((((n : ℝ) * s : ℝ) : ℂ) + (s : ℂ) * Complex.I) := by
  rfl

/-- In a row of $n$ congruent squares of positive side length $s$, the Euclidean angle at the
$j$-th bottom-left vertex ($j < n$) between the top-right corner $(n s, s)$ and the adjacent
bottom vertex $((j + 1) s, 0)$ equals $\arctan(1 / (n - j))$. -/
theorem angle_squareRow {s : ℝ} (hs : 0 < s) {n j : ℕ} (hj : j < n) :
    ∠ (squareRowTopRight s n) (squareRowBottom s j) (squareRowBottom s (j + 1)) =
      Real.arctan (1 / ((n - j : ℕ) : ℝ)) := by
  set k : ℕ := n - j
  have hk_pos : 0 < (k : ℝ) := by
    have hk : 0 < k := Nat.sub_pos_of_lt hj
    exact Nat.cast_pos.mpr hk
  rw [EuclideanGeometry.angle, squareRowTopRight, squareRowBottom, squareRowBottom]
  simp only [vsub_eq_sub, ← map_sub, ← LinearIsometryEquiv.coe_toLinearIsometry,
    LinearIsometry.angle_map]
  have hvec₁ :
      ((((n : ℝ) * s : ℝ) : ℂ) + (s : ℂ) * Complex.I) - (((j : ℝ) * s : ℝ) : ℂ) =
        s • ((k : ℂ) + Complex.I) := by
    have hnk : (n : ℂ) - (j : ℂ) = (k : ℂ) := (Nat.cast_sub hj.le).symm
    rw [Complex.real_smul]
    push_cast
    linear_combination (s : ℂ) * hnk
  have hvec₂ :
      ((((j + 1 : ℕ) : ℝ) * s : ℝ) : ℂ) - (((j : ℝ) * s : ℝ) : ℂ) = s • (1 : ℂ) := by
    rw [Complex.real_smul]
    push_cast
    ring
  rw [hvec₁, hvec₂, InnerProductGeometry.angle_smul_smul hs.ne', InnerProductGeometry.angle]
  have hinner : @inner ℝ ℂ _ ((k : ℂ) + Complex.I) (1 : ℂ) = (k : ℝ) := by
    simp [Complex.inner]
  have hnorm₁ : ‖(k : ℂ) + Complex.I‖ = Real.sqrt ((k : ℝ) ^ 2 + 1) := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    simp
  rw [hinner, hnorm₁, norm_one, mul_one]
  rw [Real.arctan_eq_arccos (by positivity)]
  congr 1
  have hsq : 1 + (1 / (k : ℝ)) ^ 2 = ((k : ℝ) ^ 2 + 1) / (k : ℝ) ^ 2 := by
    field_simp
  rw [hsq, Real.sqrt_div (by positivity), Real.sqrt_sq hk_pos.le, inv_div]

/-- For a horizontal row of $n$ congruent squares of positive side length $s$, the sum of the
Euclidean diagonal angles across the $n$ bottom-left vertices equals `invArctanSum n`. -/
theorem sum_angle_squareRow {s : ℝ} (hs : 0 < s) (n : ℕ) :
    ∑ j ∈ Finset.range n,
      ∠ (squareRowTopRight s n) (squareRowBottom s j) (squareRowBottom s (j + 1)) =
      invArctanSum n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hcongr :
        ∑ j ∈ Finset.range (n + 1),
          ∠ (squareRowTopRight s (n + 1)) (squareRowBottom s j) (squareRowBottom s (j + 1)) =
        ∑ j ∈ Finset.range (n + 1), Real.arctan (1 / ((n + 1 - j : ℕ) : ℝ)) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      exact angle_squareRow hs (Finset.mem_range.mp hj)
    rw [hcongr, Finset.sum_range_succ', Nat.sub_zero, invArctanSum_succ, ← ih]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [angle_squareRow hs (Finset.mem_range.mp hj), Nat.succ_sub_succ]

/-- In the three-square configuration of positive side length $s$, the rightmost diagonal angle
$\gamma = \angle D G H$ is $\pi / 4$. -/
theorem three_square_angle_gamma {s : ℝ} (hs : 0 < s) :
    ∠ (squareRowTopRight s 3) (squareRowBottom s 2) (squareRowBottom s 3) = Real.pi / 4 := by
  rw [angle_squareRow hs (by omega)]
  norm_num

/-- The arctangent identity $\arctan(1 / 2) + \arctan(1 / 3) = \pi / 4$. -/
theorem arctan_one_div_two_add_arctan_one_div_three :
    Real.arctan (1 / 2) + Real.arctan (1 / 3) = Real.pi / 4 := by
  rw [Real.arctan_add (by norm_num)]
  have hval : ((1 : ℝ) / 2 + 1 / 3) / (1 - 1 / 2 * (1 / 3)) = 1 := by norm_num
  rw [hval, Real.arctan_one]

/-- Evaluation `invArctanSum 2 = Real.arctan 3` via the arctangent addition formula. -/
theorem invArctanSum_two_eq_arctan_three : invArctanSum 2 = Real.arctan 3 := by
  rw [invArctanSum_succ, invArctanSum_one, ← Real.arctan_one]
  push_cast
  rw [Real.arctan_add (by norm_num)]
  congr 1
  norm_num

/-- For three squares, $\arctan(1 / 1) + \arctan(1 / 2) + \arctan(1 / 3) = \pi / 2$. -/
theorem invArctanSum_three : invArctanSum 3 = Real.pi / 2 := by
  rw [invArctanSum_succ, invArctanSum_succ, invArctanSum_one]
  push_cast
  rw [add_assoc, arctan_one_div_two_add_arctan_one_div_three]
  ring

/-- In a row of three congruent squares of positive side length $s$ in $\mathbb{R}^2$ with bottom
vertices $E, F, G, H$ and top-right vertex $D$, the three Euclidean angles
$\angle D E F + \angle D F G + \angle D G H$ sum to $\pi / 2$. -/
theorem three_square_angle_sum {s : ℝ} (hs : 0 < s) :
    ∠ (squareRowTopRight s 3) (squareRowBottom s 0) (squareRowBottom s 1) +
      ∠ (squareRowTopRight s 3) (squareRowBottom s 1) (squareRowBottom s 2) +
      ∠ (squareRowTopRight s 3) (squareRowBottom s 2) (squareRowBottom s 3) =
      Real.pi / 2 := by
  have hsum := sum_angle_squareRow hs 3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, invArctanSum_three]
    at hsum
  exact hsum

/-- For every positive natural number $k \ge 1$, the principal argument of $k + i \in \mathbb{C}$
equals $\arctan(1 / k)$. -/
theorem arg_natCast_add_I {k : ℕ} (hk : 1 ≤ k) :
    Complex.arg ((k : ℂ) + Complex.I) = Real.arctan (1 / (k : ℝ)) := by
  have hre : 0 < ((k : ℂ) + Complex.I).re := by
    simp only [Complex.add_re, Complex.natCast_re, Complex.I_re, add_zero]
    exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have habs : |Complex.arg ((k : ℂ) + Complex.I)| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
  symm
  refine Real.arctan_eq_of_tan_eq ?_ (abs_lt.mp habs)
  rw [Complex.tan_arg]
  simp

/-- The principal argument of $(1 + i)(2 + i)(3 + i)$ equals $\pi / 2$. -/
theorem arg_gaussShiftProd_three :
    Complex.arg ((1 + Complex.I) * (2 + Complex.I) * (3 + Complex.I)) = Real.pi / 2 := by
  have hprod : ((1 : ℂ) + Complex.I) * (2 + Complex.I) * (3 + Complex.I) = 10 * Complex.I := by
    linear_combination (6 + Complex.I) * Complex.I_sq
  rw [hprod, Complex.arg_eq_pi_div_two_iff]
  simp

/-- The principal argument of `gaussShiftProd 3` equals $\pi / 2$. -/
theorem arg_gaussShiftProd_apply_three : Complex.arg (gaussShiftProd 3) = Real.pi / 2 := by
  rw [gaussShiftProd_three, Complex.arg_eq_pi_div_two_iff]
  simp

/-- The sum of the principal arguments $\arg(1 + i) + \arg(2 + i) + \arg(3 + i)$ equals
$\pi / 2$. -/
theorem arg_one_add_I_add_arg_two_add_I_add_arg_three_add_I :
    Complex.arg (1 + Complex.I) + Complex.arg (2 + Complex.I) + Complex.arg (3 + Complex.I) =
      Real.pi / 2 := by
  have h1 := arg_natCast_add_I (k := 1) (by omega)
  have h2 := arg_natCast_add_I (k := 2) (by omega)
  have h3 := arg_natCast_add_I (k := 3) (by omega)
  push_cast at h1 h2 h3
  rw [h1, h2, h3, div_one, Real.arctan_one, add_assoc, arctan_one_div_two_add_arctan_one_div_three]
  ring

/-- For every $n \in \mathbb{N}$, the sum of $\arg(k + i)$ over $1 \le k \le n$ equals
`invArctanSum n`. -/
theorem sum_arg_natCast_add_I (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, Complex.arg ((k : ℂ) + Complex.I) = invArctanSum n := by
  rw [invArctanSum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  exact arg_natCast_add_I (Finset.mem_Icc.mp hk).1

/-- Modulo $2\pi$ (in `Real.Angle`), the argument of `gaussShiftProd n` equals `invArctanSum n`. -/
theorem coe_angle_arg_gaussShiftProd (n : ℕ) :
    (Complex.arg (gaussShiftProd n) : Real.Angle) = (invArctanSum n : Real.Angle) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hne : (((n + 1 : ℕ) : ℂ) + Complex.I) ≠ 0 := by
      intro hk
      have him := congrArg Complex.im hk
      simp at him
    rw [gaussShiftProd_succ, invArctanSum_succ,
      Complex.arg_mul_coe_angle (gaussShiftProd_ne_zero n) hne, ih,
      arg_natCast_add_I (Nat.le_add_left 1 n), Real.Angle.coe_add]

private lemma half_le_arctan_of_mem_Icc {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x / 2 ≤ Real.arctan x := by
  set u : ℝ := x / Real.sqrt (1 + x ^ 2)
  have hrad_pos : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hrad_le : Real.sqrt (1 + x ^ 2) ≤ 2 := by
    rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hx_le_rad : x ≤ Real.sqrt (1 + x ^ 2) := by
    rw [← Real.sqrt_sq hx0]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hu0 : 0 ≤ u := div_nonneg hx0 hrad_pos.le
  have hu1 : u ≤ 1 := (div_le_one hrad_pos).mpr hx_le_rad
  have hsin : u ≤ Real.arcsin u := by
    have hmem : u ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, hu1⟩
    calc
      u = Real.sin (Real.arcsin u) := (Real.sin_arcsin' hmem).symm
      _ ≤ Real.arcsin u := Real.sin_le (Real.arcsin_nonneg.mpr hu0)
  rw [Real.arctan_eq_arcsin]
  refine le_trans ?_ hsin
  exact div_le_div_of_nonneg_left hx0 hrad_pos hrad_le

private lemma half_log_add_one_le_invArctanSum (n : ℕ) :
    Real.log ↑(n + 1) / 2 ≤ invArctanSum n := by
  have hharm : (harmonic n : ℝ) / 2 ≤ invArctanSum n := by
    rw [harmonic_eq_sum_Icc, Rat.cast_sum, Finset.sum_div, invArctanSum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast (Finset.mem_Icc.mp hk).1
    rw [Rat.cast_inv, Rat.cast_natCast, ← one_div]
    exact half_le_arctan_of_mem_Icc (by positivity) (div_le_one_of_le₀ hk1 (by positivity))
  exact le_trans (div_le_div_of_nonneg_right (log_add_one_le_harmonic n) (by norm_num)) hharm

/-- The partial sums `invArctanSum n` diverge to $+\infty$ as $n \to \infty$. -/
theorem tendsto_invArctanSum_atTop :
    Filter.Tendsto invArctanSum Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_mono half_log_add_one_le_invArctanSum ?_
  have hnat : Filter.Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1)
  exact (Real.tendsto_log_atTop.comp hnat).atTop_div_const (by norm_num)

/-- The series $\sum_{k=0}^\infty \arctan(1 / k)$ is not summable in $\mathbb{R}$. -/
theorem not_summable_arctan_one_div :
    ¬ Summable (fun k : ℕ ↦ Real.arctan (1 / (k : ℝ))) := by
  intro hsum
  have hpart : ∀ n : ℕ,
      ∑ k ∈ Finset.range (n + 1), Real.arctan (1 / (k : ℝ)) = invArctanSum n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, invArctanSum_succ]
  have hconv : Filter.Tendsto invArctanSum Filter.atTop
      (𝓝 (∑' k : ℕ, Real.arctan (1 / (k : ℝ)))) := by
    have hshift := hsum.hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)
    exact hshift.congr hpart
  exact not_tendsto_nhds_of_tendsto_atTop tendsto_invArctanSum_atTop _ hconv

/-- The positive-denominator series $\sum_{k=0}^\infty \arctan(1 / (k + 1))$ is not summable in
$\mathbb{R}$. -/
theorem not_summable_arctan_one_div_succ :
    ¬ Summable (fun k : ℕ ↦ Real.arctan (1 / ((k + 1 : ℕ) : ℝ))) := by
  intro hsum
  exact not_summable_arctan_one_div ((summable_nat_add_iff 1).mp hsum)

/-- For positive natural numbers $a, b \ge 1$ with $1 < a b$, the principal-branch arctangent
addition formula gives $\arctan(1 / a) + \arctan(1 / b) = \arctan((a + b) / (a b - 1))$. -/
theorem arctan_one_div_add_arctan_one_div {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hab : 1 < a * b) :
    Real.arctan (1 / (a : ℝ)) + Real.arctan (1 / (b : ℝ)) =
      Real.arctan (((a + b : ℕ) : ℝ) / ((a * b - 1 : ℕ) : ℝ)) := by
  have ha0 : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb0 : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  have hab_real : (1 : ℝ) < (a : ℝ) * (b : ℝ) := by exact_mod_cast hab
  have hlt : 1 / (a : ℝ) * (1 / (b : ℝ)) < 1 := by
    rw [one_div_mul_one_div, div_lt_one (mul_pos ha0 hb0)]
    exact hab_real
  rw [Real.arctan_add hlt]
  congr 1
  rw [Nat.cast_add, Nat.cast_sub hab.le, Nat.cast_mul, Nat.cast_one]
  field_simp
  ring

/-- Sharpness witness for the domain condition $u v < 1$ in `Real.arctan_add`: on the principal
branch $(-\pi / 2, \pi / 2)$, $\arctan 2 + \arctan 2 \ne \arctan((2 + 2) / (1 - 2 \cdot 2))$. -/
theorem arctan_two_add_arctan_two_ne :
    Real.arctan 2 + Real.arctan 2 ≠ Real.arctan ((2 + 2) / (1 - 2 * 2)) := by
  have hlhs : 0 < Real.arctan 2 + Real.arctan 2 := by
    have hpos : 0 < Real.arctan 2 := Real.arctan_pos.mpr (by norm_num)
    linarith
  have hrhs : Real.arctan ((2 + 2) / (1 - 2 * 2)) < 0 := by
    rw [Real.arctan_lt_zero]
    norm_num
  linarith

/-! ### Gaussian-norm reduction to $P_n = b^2$ -/

/-- The complex squared norm of `gaussShiftProd n` equals `sqPlusOneProd n`. -/
theorem normSq_gaussShiftProd (n : ℕ) :
    Complex.normSq (gaussShiftProd n) = (sqPlusOneProd n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [gaussShiftProd_succ, sqPlusOneProd_succ, map_mul, ih]
    simp [Complex.normSq_apply, sq]

/-- The complex modulus of `gaussShiftProd n` equals $\sqrt{P_n}$. -/
theorem norm_gaussShiftProd (n : ℕ) :
    ‖gaussShiftProd n‖ = Real.sqrt (sqPlusOneProd n) := by
  rw [Complex.norm_eq_sqrt_sq_add_sq, sq, sq, ← Complex.normSq_apply, normSq_gaussShiftProd]

/-- The product $\prod_{k=1}^n \sqrt{k^2 + 1}$ of factor moduli equals $\sqrt{P_n}$. -/
theorem prod_sqrt_sq_add_one_eq (n : ℕ) :
    ∏ k ∈ Finset.Icc 1 n, Real.sqrt ((k : ℝ) ^ 2 + 1) = Real.sqrt (sqPlusOneProd n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_Icc_succ_top (Nat.le_add_left 1 n), ih, sqPlusOneProd_succ, Nat.cast_mul,
      Real.sqrt_mul (Nat.cast_nonneg _)]
    push_cast
    rfl

/-- Every Gaussian product `gaussShiftProd n` lies in $\mathbb{Z}[i]$ and its Gaussian integer
coordinates $(a, b)$ satisfy $a^2 + b^2 = P_n$. -/
theorem exists_int_re_im_sq_add_sq_gaussShiftProd (n : ℕ) :
    ∃ a b : ℤ,
      gaussShiftProd n = (a : ℂ) + (b : ℂ) * Complex.I ∧
        a ^ 2 + b ^ 2 = (sqPlusOneProd n : ℤ) := by
  induction n with
  | zero =>
    exact ⟨1, 0, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨a, b, hab, hnorm⟩ := ih
    refine ⟨a * (n + 1 : ℤ) - b, a + b * (n + 1 : ℤ), ?_, ?_⟩
    · rw [gaussShiftProd_succ, hab]
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring
    · rw [sqPlusOneProd_succ]
      push_cast
      linear_combination ((n : ℤ) + 1) ^ 2 * hnorm + hnorm

/-- Every Gaussian product `gaussShiftProd n` can be written as $a + b i$ with
$a, b \in \mathbb{Z}$. -/
theorem exists_int_re_im_gaussShiftProd (n : ℕ) :
    ∃ a b : ℤ, gaussShiftProd n = (a : ℂ) + (b : ℂ) * Complex.I := by
  obtain ⟨a, b, hab, _⟩ := exists_int_re_im_sq_add_sq_gaussShiftProd n
  exact ⟨a, b, hab⟩

/-- If `gaussShiftProd n` is purely imaginary (its real part is $0$), then $P_n = b^2$ for some
positive integer $b$. -/
theorem exists_pos_sq_sqPlusOneProd_of_re_eq_zero {n : ℕ}
    (hre : (gaussShiftProd n).re = 0) :
    ∃ b : ℕ, 0 < b ∧ sqPlusOneProd n = b ^ 2 := by
  obtain ⟨a, b, hab, hsq⟩ := exists_int_re_im_sq_add_sq_gaussShiftProd n
  have ha0 : a = 0 := by
    have hre' : ((gaussShiftProd n).re : ℝ) = (a : ℝ) := by
      rw [hab]
      simp
    exact_mod_cast hre'.symm.trans hre
  subst ha0
  have hbsq : (sqPlusOneProd n : ℤ) = (b.natAbs : ℤ) ^ 2 := by
    rw [Int.natCast_natAbs, sq_abs]
    linarith
  have hnat : sqPlusOneProd n = b.natAbs ^ 2 := by exact_mod_cast hbsq
  have hbpos : 0 < b.natAbs := by
    by_contra! hle
    have hb0 : b.natAbs = 0 := Nat.le_zero.mp hle
    have hp0 : sqPlusOneProd n = 0 := by simp [hnat, hb0]
    exact sqPlusOneProd_ne_zero n hp0
  exact ⟨b.natAbs, hbpos, hnat⟩

/-- If `gaussShiftProd n` has real part $0$, then `sqPlusOneProd n` is a perfect square. -/
theorem isSquare_sqPlusOneProd_of_re_eq_zero {n : ℕ}
    (hre : (gaussShiftProd n).re = 0) :
    IsSquare (sqPlusOneProd n) := by
  obtain ⟨b, _, hb⟩ := exists_pos_sq_sqPlusOneProd_of_re_eq_zero hre
  exact ⟨b, by rw [hb, sq]⟩

/-- At $n = 3$, `gaussShiftProd 3` has real part $0$ and `sqPlusOneProd 3 = 10^2` is a square. -/
theorem isSquare_sqPlusOneProd_three : IsSquare (sqPlusOneProd 3) := by
  refine isSquare_sqPlusOneProd_of_re_eq_zero ?_
  rw [gaussShiftProd_three]
  simp

/-! ### Prime-square divisor bound, factorial log inequality, and $2$-adic valuation -/

private lemma prime_dvd_finset_prod {ι : Type*} {p : ℕ} (hp : p.Prime) {s : Finset ι}
    {f : ι → ℕ} (hdvd : p ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, p ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exfalso
    exact hp.not_dvd_one (by simpa using hdvd)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hp.dvd_mul.mp hdvd with hfa | hrest
    · exact ⟨a, Finset.mem_insert_self a s, hfa⟩
    · obtain ⟨b, hb, hfb⟩ := ih hrest
      exact ⟨b, Finset.mem_insert_of_mem hb, hfb⟩

/-- If $p$ is prime, $n \ge 1$, and $p^2 \mid \prod_{k=1}^n (k^2 + 1)$, then $p < 2 n$. -/
theorem lt_two_mul_of_prime_sq_dvd_sqPlusOneProd {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    (hdvd : p ^ 2 ∣ sqPlusOneProd n) : p < 2 * n := by
  by_cases hsingle : ∃ k ∈ Finset.Icc 1 n, p ^ 2 ∣ k ^ 2 + 1
  · obtain ⟨k, hk, hkdvd⟩ := hsingle
    have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
    have hp_le : p ^ 2 ≤ k ^ 2 + 1 := Nat.le_of_dvd (by positivity) hkdvd
    have hlt_sq : p ^ 2 < (2 * n) ^ 2 := by nlinarith
    nlinarith
  · push Not at hsingle
    have hp_dvd_prod : p ∣ ∏ k ∈ Finset.Icc 1 n, (k ^ 2 + 1) :=
      (dvd_pow_self p (by norm_num)).trans hdvd
    obtain ⟨x, hx_mem, hx_dvd⟩ := prime_dvd_finset_prod hp hp_dvd_prod
    obtain ⟨m, hm⟩ := hx_dvd
    have hpm : ¬ p ∣ m := by
      rintro ⟨c, rfl⟩
      exact hsingle x hx_mem ⟨c, by rw [hm]; ring⟩
    have hprod_split :
        sqPlusOneProd n =
          p * (m * ∏ k ∈ (Finset.Icc 1 n).erase x, (k ^ 2 + 1)) := by
      rw [sqPlusOneProd, ← Finset.mul_prod_erase _ _ hx_mem, hm, mul_assoc]
    rw [hprod_split, sq] at hdvd
    have hdvd_cancel : p ∣ m * ∏ k ∈ (Finset.Icc 1 n).erase x, (k ^ 2 + 1) :=
      (Nat.mul_dvd_mul_iff_left hp.pos).mp hdvd
    have hdvd_rest : p ∣ ∏ k ∈ (Finset.Icc 1 n).erase x, (k ^ 2 + 1) :=
      (hp.dvd_mul.mp hdvd_cancel).resolve_left hpm
    obtain ⟨y, hy_erase, hy_dvd⟩ := prime_dvd_finset_prod hp hdvd_rest
    have hy_ne : y ≠ x := (Finset.mem_erase.mp hy_erase).1
    have hy_mem : y ∈ Finset.Icc 1 n := (Finset.mem_erase.mp hy_erase).2
    have hx_dvd' : p ∣ x ^ 2 + 1 := ⟨m, hm⟩
    suffices hpair : ∀ {a b : ℕ}, a ∈ Finset.Icc 1 n → b ∈ Finset.Icc 1 n → a < b →
        p ∣ a ^ 2 + 1 → p ∣ b ^ 2 + 1 → p < 2 * n by
      rcases lt_trichotomy x y with hxy | rfl | hyx
      · exact hpair hx_mem hy_mem hxy hx_dvd' hy_dvd
      · exact absurd rfl hy_ne
      · exact hpair hy_mem hx_mem hyx hy_dvd hx_dvd'
    intro a b ha hb hab hpa hpb
    have hbn : b ≤ n := (Finset.mem_Icc.mp hb).2
    have hdiff_eq : (a ^ 2 + 1) + (b + a) * (b - a) = b ^ 2 + 1 := by
      zify [hab.le]
      ring
    have hdvd_diff : p ∣ (b + a) * (b - a) := by
      refine (Nat.dvd_add_right hpa).mp ?_
      rwa [hdiff_eq]
    rcases hp.dvd_mul.mp hdvd_diff with hsum | hsub
    · have hle : p ≤ b + a := Nat.le_of_dvd (by omega) hsum
      omega
    · have hle : p ≤ b - a := Nat.le_of_dvd (by omega) hsub
      omega

/-- For every $n \ge 1$, $(n!)^2 < P_n$. -/
theorem factorial_sq_lt_sqPlusOneProd {n : ℕ} (hn : 1 ≤ n) :
    n.factorial ^ 2 < sqPlusOneProd n := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp
  | succ k hk ih =>
    rw [Nat.factorial_succ, mul_pow, mul_comm ((k + 1) ^ 2), sqPlusOneProd_succ]
    exact Nat.mul_lt_mul'' ih (Nat.lt_succ_self ((k + 1) ^ 2))

/-- Prime-power factorization of $n!$ over the primes $p \le n$. -/
theorem factorial_eq_prod_primesLE_padicValNat (n : ℕ) :
    n.factorial = ∏ p ∈ Nat.primesLE n, p ^ padicValNat p n.factorial := by
  have hne : n.factorial ≠ 0 := Nat.factorial_ne_zero n
  have hsub : n.factorial.primeFactors ⊆ Nat.primesLE n := by
    intro p hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ n.factorial := Nat.dvd_of_mem_primeFactors hp
    exact Nat.mem_primesLE.mpr ⟨(hprime.dvd_factorial.mp hdvd), hprime⟩
  calc
    n.factorial = ∏ p ∈ n.factorial.primeFactors, p ^ n.factorial.factorization p :=
      Nat.prod_primeFactors_pow_factorization hne
    _ = ∏ p ∈ Nat.primesLE n, p ^ n.factorial.factorization p := by
      refine Finset.prod_subset hsub fun p _ hpnot ↦ ?_
      have hzero : n.factorial.factorization p = 0 :=
        Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
      simp [hzero]
    _ = ∏ p ∈ Nat.primesLE n, p ^ padicValNat p n.factorial := by
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      rw [Nat.factorization_def _ (Nat.prime_of_mem_primesLE hp), ← Nat.padicValNat_def]

/-- If $n \ge 1$ and $P_n$ is a perfect square, then every prime dividing $P_n$ satisfies $p < 2 n$,
so $P_n = \prod_{p < 2 n} p^{v_p(P_n)}$. -/
theorem sqPlusOneProd_eq_prod_primesBelow_two_mul_of_isSquare {n : ℕ} (hn : 1 ≤ n)
    (hsq : IsSquare (sqPlusOneProd n)) :
    sqPlusOneProd n =
      ∏ p ∈ Nat.primesBelow (2 * n), p ^ padicValNat p (sqPlusOneProd n) := by
  obtain ⟨b, hb⟩ := hsq
  have hsub : (sqPlusOneProd n).primeFactors ⊆ Nat.primesBelow (2 * n) := by
    intro p hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ b * b := hb ▸ Nat.dvd_of_mem_primeFactors hp
    have hdvd_b : p ∣ b := (hprime.dvd_mul.mp hdvd).elim id id
    have hdvd_sq : p ^ 2 ∣ sqPlusOneProd n := by
      rw [hb, ← sq]
      exact pow_dvd_pow_of_dvd hdvd_b 2
    exact Nat.mem_primesBelow.mpr
      ⟨lt_two_mul_of_prime_sq_dvd_sqPlusOneProd hprime hn hdvd_sq, hprime⟩
  calc
    sqPlusOneProd n =
        ∏ p ∈ (sqPlusOneProd n).primeFactors, p ^ (sqPlusOneProd n).factorization p :=
      Nat.prod_primeFactors_pow_factorization (sqPlusOneProd_ne_zero n)
    _ = ∏ p ∈ Nat.primesBelow (2 * n), p ^ (sqPlusOneProd n).factorization p := by
      refine Finset.prod_subset hsub fun p _ hpnot ↦ ?_
      have hzero : (sqPlusOneProd n).factorization p = 0 :=
        Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
      simp [hzero]
    _ = ∏ p ∈ Nat.primesBelow (2 * n), p ^ padicValNat p (sqPlusOneProd n) := by
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      rw [Nat.factorization_def _ (Nat.prime_of_mem_primesBelow hp), ← Nat.padicValNat_def]

/-- Sharpness of the `IsSquare` hypothesis in
`sqPlusOneProd_eq_prod_primesBelow_two_mul_of_isSquare`: at $n = 2$, $P_2 = 10$ is divisible by
$5 > 2 \cdot 2$, so the product restricted to primes below $4$ equals $2 \ne 10$. -/
theorem sqPlusOneProd_two_ne_prod_primesBelow_four :
    sqPlusOneProd 2 ≠
      ∏ p ∈ Nat.primesBelow (2 * 2), p ^ padicValNat p (sqPlusOneProd 2) := by
  rw [sqPlusOneProd_two]
  have hprimes : Nat.primesBelow 4 = {2, 3} := by decide
  rw [hprimes, Finset.prod_pair (by decide)]
  have hv2 : padicValNat 2 10 = 1 := by
    have h10 : (10 : ℕ) = 2 * 5 := rfl
    rw [Nat.padicValNat_def, h10, multiplicity_base_mul (by norm_num) (by norm_num),
      Nat.multiplicity_eq_zero_iff.mpr (Or.inr (Or.inr (by decide)))]
  have hv3 : padicValNat 3 10 = 0 := by
    rw [Nat.padicValNat_def]
    exact Nat.multiplicity_eq_zero_iff.mpr (Or.inr (Or.inr (by decide)))
  norm_num [hv2, hv3]

private lemma log_prod_pow_eq_sum {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) (f : ℕ → ℕ) :
    Real.log ((∏ p ∈ s, p ^ f p : ℕ) : ℝ) =
      ∑ p ∈ s, (f p : ℝ) * Real.log p := by
  rw [Nat.cast_prod, Real.log_prod]
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Nat.cast_pow, Real.log_pow]
  · intro p hp
    have hpos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (hs p hp).pos
    rw [Nat.cast_pow]
    exact pow_ne_zero _ hpos.ne'

private lemma two_mul_log_factorial_lt_log_sqPlusOneProd {n : ℕ} (hn : 1 ≤ n) :
    2 * Real.log (n.factorial : ℝ) < Real.log (sqPlusOneProd n : ℝ) := by
  have hlt : ((n.factorial ^ 2 : ℕ) : ℝ) < (sqPlusOneProd n : ℝ) := by
    exact_mod_cast factorial_sq_lt_sqPlusOneProd hn
  have hpos : (0 : ℝ) < ((n.factorial ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast pow_pos (Nat.factorial_pos n) 2
  have hlog := Real.log_lt_log hpos hlt
  rwa [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at hlog

/-- Unconditional logarithmic prime-valuation inequality for $n \ge 1$, summing over the prime
factors of $P_n$:
$\sum_{p \le n} v_p(n!) \log p < \frac{1}{2} \sum_{p \mid P_n} v_p(P_n) \log p$. -/
theorem sum_padicValNat_factorial_mul_log_lt_primeFactors {n : ℕ} (hn : 1 ≤ n) :
    ∑ p ∈ Nat.primesLE n, (padicValNat p n.factorial : ℝ) * Real.log p <
      (1 / 2 : ℝ) *
        ∑ p ∈ (sqPlusOneProd n).primeFactors,
          (padicValNat p (sqPlusOneProd n) : ℝ) * Real.log p := by
  have hlhs :
      Real.log (n.factorial : ℝ) =
        ∑ p ∈ Nat.primesLE n, (padicValNat p n.factorial : ℝ) * Real.log p := by
    conv_lhs => rw [factorial_eq_prod_primesLE_padicValNat n]
    exact log_prod_pow_eq_sum (fun _ hp ↦ Nat.prime_of_mem_primesLE hp) _
  have hrhs :
      Real.log (sqPlusOneProd n : ℝ) =
        ∑ p ∈ (sqPlusOneProd n).primeFactors,
          (padicValNat p (sqPlusOneProd n) : ℝ) * Real.log p := by
    have hprod :
        sqPlusOneProd n =
          ∏ p ∈ (sqPlusOneProd n).primeFactors, p ^ padicValNat p (sqPlusOneProd n) := by
      nth_rw 1 [Nat.prod_primeFactors_pow_factorization (sqPlusOneProd_ne_zero n)]
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      rw [Nat.factorization_def _ (Nat.prime_of_mem_primeFactors hp), ← Nat.padicValNat_def]
    conv_lhs => rw [hprod]
    exact log_prod_pow_eq_sum (fun _ hp ↦ Nat.prime_of_mem_primeFactors hp) _
  have hlog := two_mul_log_factorial_lt_log_sqPlusOneProd hn
  linarith

/-- If $n \ge 1$ and $P_n$ is a perfect square, then
$\sum_{p \le n} v_p(n!) \log p < \frac{1}{2} \sum_{p < 2 n} v_p(P_n) \log p$. -/
theorem sum_padicValNat_factorial_mul_log_lt {n : ℕ} (hn : 1 ≤ n)
    (hsq : IsSquare (sqPlusOneProd n)) :
    ∑ p ∈ Nat.primesLE n, (padicValNat p n.factorial : ℝ) * Real.log p <
      (1 / 2 : ℝ) *
        ∑ p ∈ Nat.primesBelow (2 * n),
          (padicValNat p (sqPlusOneProd n) : ℝ) * Real.log p := by
  have hlhs :
      Real.log (n.factorial : ℝ) =
        ∑ p ∈ Nat.primesLE n, (padicValNat p n.factorial : ℝ) * Real.log p := by
    conv_lhs => rw [factorial_eq_prod_primesLE_padicValNat n]
    exact log_prod_pow_eq_sum (fun _ hp ↦ Nat.prime_of_mem_primesLE hp) _
  have hrhs :
      Real.log (sqPlusOneProd n : ℝ) =
        ∑ p ∈ Nat.primesBelow (2 * n),
          (padicValNat p (sqPlusOneProd n) : ℝ) * Real.log p := by
    conv_lhs => rw [sqPlusOneProd_eq_prod_primesBelow_two_mul_of_isSquare hn hsq]
    exact log_prod_pow_eq_sum (fun _ hp ↦ Nat.prime_of_mem_primesBelow hp) _
  have hlog := two_mul_log_factorial_lt_log_sqPlusOneProd hn
  linarith

private lemma padicValNat_two_sq_add_one (k : ℕ) :
    padicValNat 2 (k ^ 2 + 1) = k % 2 := by
  rw [Nat.padicValNat_def]
  rcases Nat.mod_two_eq_zero_or_one k with hmod | hmod
  · rw [hmod]
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = 2 * m := ⟨k / 2, by omega⟩
    have hval : (2 * m) ^ 2 + 1 = 4 * m ^ 2 + 1 := by ring
    rw [hval]
    refine Nat.multiplicity_eq_zero_iff.mpr (Or.inr (Or.inr ?_))
    omega
  · rw [hmod]
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = 2 * m + 1 := ⟨k / 2, by omega⟩
    have hsplit : (2 * m + 1) ^ 2 + 1 = 2 * (2 * m ^ 2 + 2 * m + 1) := by ring
    have hodd : ¬ 2 ∣ 2 * m ^ 2 + 2 * m + 1 := by omega
    have hne : 2 * m ^ 2 + 2 * m + 1 ≠ 0 := by positivity
    rw [hsplit, multiplicity_base_mul (by norm_num) hne,
      Nat.multiplicity_eq_zero_iff.mpr (Or.inr (Or.inr hodd))]

/-- For every $n \in \mathbb{N}$, the $2$-adic valuation of $P_n$ equals $(n + 1) / 2$. -/
theorem padicValNat_two_sqPlusOneProd (n : ℕ) :
    padicValNat 2 (sqPlusOneProd n) = (n + 1) / 2 := by
  induction n with
  | zero => simp [Nat.padicValNat_def]
  | succ n ih =>
    have hmul :
        padicValNat 2 (sqPlusOneProd (n + 1)) =
          padicValNat 2 (sqPlusOneProd n) + padicValNat 2 ((n + 1) ^ 2 + 1) := by
      simp only [Nat.padicValNat_def, ← Nat.factorization_def _ Nat.prime_two]
      rw [sqPlusOneProd_succ,
        Nat.factorization_mul (sqPlusOneProd_ne_zero n) (by positivity), Finsupp.add_apply]
    rw [hmul, ih, padicValNat_two_sq_add_one]
    omega

/-- For every $n \in \mathbb{N}$, the $2$-adic valuation of $P_n$ equals $\lceil n / 2 \rceil$ in
`ℕ`. -/
theorem padicValNat_two_sqPlusOneProd_eq_ceil_div_two (n : ℕ) :
    padicValNat 2 (sqPlusOneProd n) = ⌈(n : ℝ) / 2⌉₊ := by
  rw [padicValNat_two_sqPlusOneProd]
  rcases n.even_or_odd with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hdiv : ((k + k : ℕ) : ℝ) / 2 = (k : ℝ) := by
      push_cast
      ring
    rw [hdiv, Nat.ceil_natCast]
    omega
  · symm
    refine (Nat.ceil_eq_iff (by omega)).mpr ?_
    have hk : ((2 * k + 1 + 1) / 2 : ℕ) = k + 1 := by omega
    rw [hk]
    push_cast
    constructor <;> linarith

/-- For every $n \in \mathbb{N}$, the integer-cast $2$-adic valuation of $P_n$ equals
$\lceil n / 2 \rceil$ in `ℤ`. -/
theorem natCast_padicValNat_two_sqPlusOneProd_eq_ceil_div_two (n : ℕ) :
    (padicValNat 2 (sqPlusOneProd n) : ℤ) = ⌈(n : ℝ) / 2⌉ := by
  have hnonneg : (0 : ℝ) ≤ (n : ℝ) / 2 := by positivity
  rw [padicValNat_two_sqPlusOneProd_eq_ceil_div_two, ← Int.ceil_toNat,
    Int.toNat_of_nonneg (Int.ceil_nonneg hnonneg)]

end Papers.arxiv_2411_00012

end
