module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ende Pan, Ce Xu, "General Mneimneh-type
   Binomial Sum involving Harmonic Numbers", arXiv:2403.04107, https://arxiv.org/abs/2403.04107.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_04107.Defs

import Papers.arxiv_2403_04107.BellMneimneh
import Papers.arxiv_2403_04107.IntegralsAndSums
import Papers.arxiv_2403_04107.PolylogMneimneh

/-!
# Higher-Order Harmonic and Genčev Mneimneh-Type Sums

Second-order and higher-order harmonic Mneimneh identities and Genčev's generalization from
*General Mneimneh-type Binomial Sum involving Harmonic Numbers* (`arXiv:2403.04107`,
`main.tex`, dated 2024-03-06):

1. Higher-order logarithmic integral identity (`sum_binom_mul_genHarmonic_succ_eq_integral`) valid
   for all $x, y \in \mathbb{R}$, $n \in \mathbb{N}$, and $p \ge 1$.
2. Second-order harmonic Mneimneh identities: integral step
   (`sum_binom_mul_genHarmonic_two_eq_integral`), denominator-free polynomial forms
   (`corollary_mneimneh_genHarmonic_two_poly`, `corollary_mneimneh_harmonic_sq_poly`), and guarded
   rational evaluations (`corollary_mneimneh_genHarmonic_two_eq`,
   `corollary_mneimneh_harmonic_sq_eq`).
3. Genčev's generalization (with the corrected $(1 - p)^{n - k}$ exponent) in both
   denominator-free polynomial form (`genchev_mneimneh_identity_poly`) and guarded rational form
   (`genchev_mneimneh_identity`).

## Main declarations

- `Papers.arxiv_2403_04107.sum_binom_mul_genHarmonic_succ_eq_integral`: Section 5
  `\eqref{equ-noexp}`.
- `Papers.arxiv_2403_04107.sum_binom_mul_genHarmonic_two_eq_integral`,
  `Papers.arxiv_2403_04107.corollary_mneimneh_genHarmonic_two_poly`,
  `Papers.arxiv_2403_04107.corollary_mneimneh_genHarmonic_two_eq`,
  `Papers.arxiv_2403_04107.corollary_mneimneh_harmonic_sq_poly`,
  `Papers.arxiv_2403_04107.corollary_mneimneh_harmonic_sq_eq`: second-order harmonic identities.
- `Papers.arxiv_2403_04107.genchev_mneimneh_identity_poly`,
  `Papers.arxiv_2403_04107.genchev_mneimneh_identity`: corrected Genčev `\eqref{equ-exp-z}`.

## Source correspondence

Corresponds to `main.tex` (Sections 1, 4, and 5):
- Second-order harmonic corollary (`\label{cor:Mneimneh-type-order2}`,
  `\eqref{TMG-Mneimneh-identity-one}`–`\eqref{TMG-Mneimneh-identity-two}`, lines 270–276 and
  492–502): `sum_binom_mul_genHarmonic_two_eq_integral`,
  `corollary_mneimneh_genHarmonic_two_poly`, `corollary_mneimneh_genHarmonic_two_eq`,
  `corollary_mneimneh_harmonic_sq_poly`, `corollary_mneimneh_harmonic_sq_eq`.
- Section 5 `\eqref{equ-noexp}` (lines 510–513): `sum_binom_mul_genHarmonic_succ_eq_integral`.
- Section 5 Genčev `\eqref{equ-exp-z}` (lines 227 and 515–518):
  `genchev_mneimneh_identity_poly`, `genchev_mneimneh_identity`.

## Formalization Notes

None directly contradicted inside these repaired statements; the rational forms of
`\eqref{TMG-Mneimneh-identity-one}`–`\eqref{TMG-Mneimneh-identity-two}` (`main.tex:273–274`)
make the routine nonvanishing denominator guards $y \ne 0$ and $x + y \ne 0$ explicit while the
`_poly` forms hold for all $x, y \in \mathbb{R}$, and the $p^k (1 - p)^k$ exponent typo in
`\eqref{equ-exp-z}` (`main.tex:227, 516`) is formalized with counterexamples in `Errata.lean`.
-/

public section

namespace Papers.arxiv_2403_04107

open Filter MeasureTheory Set

/-! ### Auxiliary Helpers -/

private lemma pow_add_sub_pow_eq_sum_Icc (a b : ℝ) (j : ℕ) :
    (a + b) ^ j - b ^ j =
      ∑ i ∈ Finset.Icc 1 j, (j.choose i : ℝ) * a ^ i * b ^ (j - i) := by
  rw [add_pow, Finset.sum_range_succ']
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
    add_sub_cancel_right]
  refine Finset.sum_bij (fun i _ ↦ i + 1)
    (fun i hi ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos i, Finset.mem_range.mp hi⟩)
    (fun _ _ _ _ h ↦ Nat.succ.inj h)
    (fun i hi ↦ ⟨i - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hi; omega),
      Nat.sub_add_cancel (Finset.mem_Icc.mp hi).1⟩)
    fun _ _ ↦ by ring

private lemma eqOn_log_pow_mul_sub_div (x y : ℝ) (j r : ℕ) :
    Set.EqOn
      (fun z : ℝ ↦ Real.log z ^ r * (((x * z + y) ^ j - y ^ j) / z))
      (fun z : ℝ ↦ ∑ i ∈ Finset.Icc 1 j,
        ((j.choose i : ℝ) * x ^ i * y ^ (j - i)) * (z ^ (i - 1) * Real.log z ^ r))
      (Set.Ioo 0 1) := by
  intro z hz
  dsimp only
  have hbin : (x * z + y) ^ j - y ^ j =
      ∑ i ∈ Finset.Icc 1 j, (j.choose i : ℝ) * x ^ i * y ^ (j - i) * z ^ i := by
    rw [pow_add_sub_pow_eq_sum_Icc (x * z) y j]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_pow]
    ring
  rw [hbin, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  have hpow_z : z ^ i / z = z ^ (i - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hi1, pow_succ]
    rw [mul_div_cancel_right₀ _ hz.1.ne']
  calc Real.log z ^ r * ((j.choose i : ℝ) * x ^ i * y ^ (j - i) * z ^ i / z)
      = ((j.choose i : ℝ) * x ^ i * y ^ (j - i)) * ((z ^ i / z) * Real.log z ^ r) := by ring
    _ = ((j.choose i : ℝ) * x ^ i * y ^ (j - i)) * (z ^ (i - 1) * Real.log z ^ r) := by
        rw [hpow_z]

private lemma intervalIntegrable_log_pow_mul_sub_div (x y : ℝ) (j r : ℕ) :
    IntervalIntegrable (fun z : ℝ ↦ Real.log z ^ r * (((x * z + y) ^ j - y ^ j) / z))
      volume 0 1 := by
  have hint_sum :
      IntervalIntegrable
        (fun z : ℝ ↦ ∑ i ∈ Finset.Icc 1 j,
          ((j.choose i : ℝ) * x ^ i * y ^ (j - i)) * (z ^ (i - 1) * Real.log z ^ r))
        volume 0 1 := by
    have hfun :
        (fun z : ℝ ↦ ∑ i ∈ Finset.Icc 1 j,
          ((j.choose i : ℝ) * x ^ i * y ^ (j - i)) * (z ^ (i - 1) * Real.log z ^ r)) =
          ∑ i ∈ Finset.Icc 1 j, fun z : ℝ ↦
            ((j.choose i : ℝ) * x ^ i * y ^ (j - i)) * (z ^ (i - 1) * Real.log z ^ r) := by
      ext z
      simp
    rw [hfun]
    refine IntervalIntegrable.sum (Finset.Icc 1 j) fun i hi ↦ ?_
    exact (intervalIntegrable_pow_mul_log_zero_one (Finset.mem_Icc.mp hi).1 r).const_mul _
  have hon := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hint_sum
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
    (hon.congr_fun (eqOn_log_pow_mul_sub_div x y j r).symm measurableSet_Ioo)

private lemma integral_pow_mul_log_sub_div (x y : ℝ) {j : ℕ} (r : ℕ) :
    ∫ z in (0 : ℝ)..1, Real.log z ^ r * (((x * z + y) ^ j - y ^ j) / z) =
      (-1 : ℝ) ^ r * (r.factorial : ℝ) *
        ∑ i ∈ Finset.Icc 1 j, (j.choose i : ℝ) * x ^ i * y ^ (j - i) / (i : ℝ) ^ (r + 1) := by
  have hint_eq :
      (∫ z in (0 : ℝ)..1, Real.log z ^ r * (((x * z + y) ^ j - y ^ j) / z)) =
        ∫ z in (0 : ℝ)..1, ∑ i ∈ Finset.Icc 1 j,
          ((j.choose i : ℝ) * x ^ i * y ^ (j - i)) * (z ^ (i - 1) * Real.log z ^ r) := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo (eqOn_log_pow_mul_sub_div x y j r)
  have hint_sum : ∀ i ∈ Finset.Icc 1 j,
      IntervalIntegrable
        (fun z : ℝ ↦ ((j.choose i : ℝ) * x ^ i * y ^ (j - i)) * (z ^ (i - 1) * Real.log z ^ r))
        volume 0 1 := fun i hi ↦
    (intervalIntegrable_pow_mul_log_zero_one (Finset.mem_Icc.mp hi).1 r).const_mul _
  rw [hint_eq, intervalIntegral.integral_finsetSum hint_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [intervalIntegral.integral_const_mul,
    integral_pow_mul_log_zero_one (Finset.mem_Icc.mp hi).1 r]
  ring

/-! ### Higher-Order Integral Identity and Second-Order Harmonic Sums -/

section HigherOrderAndSecondOrder

/-- Higher-order harmonic binomial integral identity: for all $x, y \in \mathbb{R}$,
$n \in \mathbb{N}$, and $p \ge 1$,
$\sum_{k=0}^n x^k y^{n-k} \binom{n}{k} H_k^{(p+1)} =
\frac{(-1)^{p-1}}{(p-1)!} \sum_{j=1}^n \frac{(x+y)^{n-j}}{j}
  \int_0^1 \log^{p-1}(z) \frac{(x z + y)^j - y^j}{z}\,dz$. -/
theorem sum_binom_mul_genHarmonic_succ_eq_integral (x y : ℝ) (n : ℕ) {p : ℕ} (hp : 1 ≤ p) :
    ∑ k ∈ Finset.range (n + 1),
        x ^ k * y ^ (n - k) * (n.choose k : ℝ) * Harmonic.genHarmonic k (p + 1) =
      (-1 : ℝ) ^ (p - 1) / ((p - 1).factorial : ℝ) *
        ∑ j ∈ Finset.Icc 1 n, (x + y) ^ (n - j) / (j : ℝ) *
          ∫ z in (0 : ℝ)..1, Real.log z ^ (p - 1) * (((x * z + y) ^ j - y ^ j) / z) := by
  have hlhs_eq :
      (∫ z in (0 : ℝ)..1,
          Real.log z ^ (p - 1) / z *
            ∑ k ∈ Finset.range (n + 1),
              x ^ k * y ^ (n - k) * (n.choose k : ℝ) *
                ∑ j ∈ Finset.Icc 1 k, z ^ j / (j : ℝ)) =
        (-1 : ℝ) ^ (p - 1) * ((p - 1).factorial : ℝ) *
          ∑ k ∈ Finset.range (n + 1),
            x ^ k * y ^ (n - k) * (n.choose k : ℝ) * Harmonic.genHarmonic k (p + 1) := by
    have heqOn : Set.EqOn
        (fun z : ℝ ↦ Real.log z ^ (p - 1) / z *
          ∑ k ∈ Finset.range (n + 1),
            x ^ k * y ^ (n - k) * (n.choose k : ℝ) * ∑ j ∈ Finset.Icc 1 k, z ^ j / (j : ℝ))
        (fun z : ℝ ↦ ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.Icc 1 k,
          (x ^ k * y ^ (n - k) * (n.choose k : ℝ) / (j : ℝ)) *
            (z ^ (j - 1) * Real.log z ^ (p - 1)))
        (Set.Ioo 0 1) := by
      intro z hz
      dsimp only
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hpow_z : z ^ j / z = z ^ (j - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hj1, pow_succ]
        rw [mul_div_cancel_right₀ _ hz.1.ne']
      calc Real.log z ^ (p - 1) / z *
              (x ^ k * y ^ (n - k) * (n.choose k : ℝ) * (z ^ j / (j : ℝ)))
          = (x ^ k * y ^ (n - k) * (n.choose k : ℝ) / (j : ℝ)) *
              ((z ^ j / z) * Real.log z ^ (p - 1)) := by ring
        _ = (x ^ k * y ^ (n - k) * (n.choose k : ℝ) / (j : ℝ)) *
              (z ^ (j - 1) * Real.log z ^ (p - 1)) := by rw [hpow_z]
    have hint_k : ∀ k ∈ Finset.range (n + 1),
        IntervalIntegrable
          (fun z : ℝ ↦ ∑ j ∈ Finset.Icc 1 k,
            (x ^ k * y ^ (n - k) * (n.choose k : ℝ) / (j : ℝ)) *
              (z ^ (j - 1) * Real.log z ^ (p - 1)))
          volume 0 1 := by
      intro k _
      have hfun :
          (fun z : ℝ ↦ ∑ j ∈ Finset.Icc 1 k,
            (x ^ k * y ^ (n - k) * (n.choose k : ℝ) / (j : ℝ)) *
              (z ^ (j - 1) * Real.log z ^ (p - 1))) =
            ∑ j ∈ Finset.Icc 1 k, fun z : ℝ ↦
              (x ^ k * y ^ (n - k) * (n.choose k : ℝ) / (j : ℝ)) *
                (z ^ (j - 1) * Real.log z ^ (p - 1)) := by
        ext z
        simp
      rw [hfun]
      exact IntervalIntegrable.sum (Finset.Icc 1 k) fun j hj ↦
        (intervalIntegrable_pow_mul_log_zero_one (Finset.mem_Icc.mp hj).1 (p - 1)).const_mul _
    have hint_eq :
        (∫ z in (0 : ℝ)..1,
            Real.log z ^ (p - 1) / z *
              ∑ k ∈ Finset.range (n + 1),
                x ^ k * y ^ (n - k) * (n.choose k : ℝ) *
                  ∑ j ∈ Finset.Icc 1 k, z ^ j / (j : ℝ)) =
          ∫ z in (0 : ℝ)..1, ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.Icc 1 k,
            (x ^ k * y ^ (n - k) * (n.choose k : ℝ) / (j : ℝ)) *
              (z ^ (j - 1) * Real.log z ^ (p - 1)) := by
      rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_fun measurableSet_Ioo heqOn
    rw [hint_eq, intervalIntegral.integral_finsetSum hint_k, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hint_j : ∀ j ∈ Finset.Icc 1 k,
        IntervalIntegrable
          (fun z : ℝ ↦
            (x ^ k * y ^ (n - k) * (n.choose k : ℝ) / (j : ℝ)) *
              (z ^ (j - 1) * Real.log z ^ (p - 1)))
          volume 0 1 := fun j hj ↦
      (intervalIntegrable_pow_mul_log_zero_one (Finset.mem_Icc.mp hj).1 (p - 1)).const_mul _
    rw [intervalIntegral.integral_finsetSum hint_j,
      show (p + 1 : ℝ) = ((p + 1 : ℕ) : ℝ) by push_cast; rfl,
      Harmonic.genHarmonic_natCast, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    rw [intervalIntegral.integral_const_mul, integral_pow_mul_log_zero_one hj1 (p - 1),
      Nat.sub_add_cancel hp, pow_succ]
    ring
  have hrhs_eq :
      (∫ z in (0 : ℝ)..1,
          Real.log z ^ (p - 1) / z *
            ∑ j ∈ Finset.Icc 1 n, ((y + z * x) ^ j - y ^ j) / (j : ℝ) * (x + y) ^ (n - j)) =
        ∑ j ∈ Finset.Icc 1 n, (x + y) ^ (n - j) / (j : ℝ) *
          ∫ z in (0 : ℝ)..1, Real.log z ^ (p - 1) * (((x * z + y) ^ j - y ^ j) / z) := by
    have hfun :
        (fun z : ℝ ↦ Real.log z ^ (p - 1) / z *
          ∑ j ∈ Finset.Icc 1 n, ((y + z * x) ^ j - y ^ j) / (j : ℝ) * (x + y) ^ (n - j)) =
          fun z : ℝ ↦ ∑ j ∈ Finset.Icc 1 n,
            ((x + y) ^ (n - j) / (j : ℝ)) *
              (Real.log z ^ (p - 1) * (((x * z + y) ^ j - y ^ j) / z)) := by
      ext z
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hcomm : y + z * x = x * z + y := by ring
      rw [hcomm]
      ring
    have hint_j : ∀ j ∈ Finset.Icc 1 n,
        IntervalIntegrable
          (fun z : ℝ ↦ ((x + y) ^ (n - j) / (j : ℝ)) *
            (Real.log z ^ (p - 1) * (((x * z + y) ^ j - y ^ j) / z)))
          volume 0 1 := fun j _ ↦
      (intervalIntegrable_log_pow_mul_sub_div x y j (p - 1)).const_mul _
    rw [hfun, intervalIntegral.integral_finsetSum hint_j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [intervalIntegral.integral_const_mul]
  have heq_int :
      (∫ z in (0 : ℝ)..1,
          Real.log z ^ (p - 1) / z *
            ∑ k ∈ Finset.range (n + 1),
              x ^ k * y ^ (n - k) * (n.choose k : ℝ) *
                ∑ j ∈ Finset.Icc 1 k, z ^ j / (j : ℝ)) =
        ∫ z in (0 : ℝ)..1,
          Real.log z ^ (p - 1) / z *
            ∑ j ∈ Finset.Icc 1 n, ((y + z * x) ^ j - y ^ j) / (j : ℝ) * (x + y) ^ (n - j) :=
    intervalIntegral.integral_congr fun z _ ↦ by rw [theorem_mneimneh_pow x y z n]
  rw [hlhs_eq, hrhs_eq] at heq_int
  have hmul := congrArg (((-1 : ℝ) ^ (p - 1) / ((p - 1).factorial : ℝ)) * ·) heq_int
  have hfac_ne : ((p - 1).factorial : ℝ) ≠ 0 := by positivity
  have hsign_sq : (-1 : ℝ) ^ (p - 1) * (-1 : ℝ) ^ (p - 1) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have hcancel :
      (-1 : ℝ) ^ (p - 1) / ((p - 1).factorial : ℝ) *
          ((-1 : ℝ) ^ (p - 1) * ((p - 1).factorial : ℝ)) = 1 := by
    calc (-1 : ℝ) ^ (p - 1) / ((p - 1).factorial : ℝ) *
          ((-1 : ℝ) ^ (p - 1) * ((p - 1).factorial : ℝ))
        = ((-1 : ℝ) ^ (p - 1) * (-1 : ℝ) ^ (p - 1)) *
            (((p - 1).factorial : ℝ) / ((p - 1).factorial : ℝ)) := by ring
      _ = 1 := by rw [hsign_sq, div_self hfac_ne, mul_one]
  rwa [← mul_assoc, hcancel, one_mul] at hmul

/-- Integral representation for binomial sums of second-order generalized harmonic numbers for all
$x, y \in \mathbb{R}$ and $n \in \mathbb{N}$:
$\sum_{k=0}^n x^k y^{n-k} \binom{n}{k} H_k^{(2)} =
\sum_{j=1}^n \frac{(x+y)^{n-j}}{j} \int_0^1 \frac{(x z + y)^j - y^j}{z}\,dz$. -/
theorem sum_binom_mul_genHarmonic_two_eq_integral (x y : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        x ^ k * y ^ (n - k) * (n.choose k : ℝ) * Harmonic.genHarmonic k 2 =
      ∑ j ∈ Finset.Icc 1 n, (x + y) ^ (n - j) / (j : ℝ) *
        ∫ z in (0 : ℝ)..1, ((x * z + y) ^ j - y ^ j) / z := by
  have h := sum_binom_mul_genHarmonic_succ_eq_integral x y n (p := 1) le_rfl
  simpa only [show (1 : ℝ) + 1 = 2 by norm_num, Nat.sub_self, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, one_mul] using h

private lemma poly_choose_sub_one_div_eq (j : ℕ) :
    (∑ i ∈ Finset.Icc 1 j,
        Polynomial.C ((j.choose i : ℝ) / (i : ℝ)) * (Polynomial.X - 1) ^ i) =
      ∑ i ∈ Finset.Icc 1 j, Polynomial.C (1 / (i : ℝ)) * (Polynomial.X ^ i - 1) := by
  let P : Polynomial ℝ :=
    ∑ i ∈ Finset.Icc 1 j, Polynomial.C ((j.choose i : ℝ) / (i : ℝ)) * (Polynomial.X - 1) ^ i
  let Q : Polynomial ℝ :=
    ∑ i ∈ Finset.Icc 1 j, Polynomial.C (1 / (i : ℝ)) * (Polynomial.X ^ i - 1)
  have hderivP :
      (Polynomial.X - 1) * Polynomial.derivative P = Polynomial.X ^ j - 1 := by
    have hdp : Polynomial.derivative P =
        ∑ i ∈ Finset.Icc 1 j, Polynomial.C (j.choose i : ℝ) * (Polynomial.X - 1) ^ (i - 1) := by
      simp only [P, Polynomial.derivative_sum, Polynomial.derivative_C_mul,
        Polynomial.derivative_pow, Polynomial.derivative_sub, Polynomial.derivative_X,
        Polynomial.derivative_one, sub_zero, mul_one]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_ne : (i : ℝ) ≠ 0 := by have := (Finset.mem_Icc.mp hi).1; positivity
      rw [← mul_assoc, ← Polynomial.C_mul, div_mul_cancel₀ _ hi_ne]
    rw [hdp, Finset.mul_sum]
    have hterm :
        (∑ i ∈ Finset.Icc 1 j,
            (Polynomial.X - 1) * (Polynomial.C (j.choose i : ℝ) * (Polynomial.X - 1) ^ (i - 1))) =
          ∑ i ∈ Finset.Icc 1 j, Polynomial.C (j.choose i : ℝ) * (Polynomial.X - 1) ^ i := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      have hpow : (Polynomial.X - (1 : Polynomial ℝ)) ^ i =
          (Polynomial.X - 1) * (Polynomial.X - 1) ^ (i - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hi1, pow_succ']
      rw [hpow]
      ring
    rw [hterm]
    have hbin : ((Polynomial.X - (1 : Polynomial ℝ)) + 1) ^ j = Polynomial.X ^ j := by ring_nf
    rw [← hbin, add_pow, Finset.sum_range_succ']
    simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one,
      add_sub_cancel_right]
    refine Finset.sum_bij (fun i _ ↦ i - 1)
      (fun i hi ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hi; omega))
      (fun a ha b hb hab ↦ by
        have ha1 := (Finset.mem_Icc.mp ha).1
        have hb1 := (Finset.mem_Icc.mp hb).1
        omega)
      (fun i hi ↦ ⟨i + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos i, Finset.mem_range.mp hi⟩,
        Nat.add_sub_cancel i 1⟩)
      fun i hi ↦ by
        have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
        rw [Nat.sub_add_cancel hi1, ← Polynomial.C_eq_natCast]
        ring
  have hderivQ :
      (Polynomial.X - 1) * Polynomial.derivative Q = Polynomial.X ^ j - 1 := by
    have hdq : Polynomial.derivative Q =
        ∑ i ∈ Finset.Icc 1 j, Polynomial.X ^ (i - 1) := by
      simp only [Q, Polynomial.derivative_sum, Polynomial.derivative_C_mul,
        Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_one,
        sub_zero]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_ne : (i : ℝ) ≠ 0 := by have := (Finset.mem_Icc.mp hi).1; positivity
      rw [← mul_assoc, ← Polynomial.C_mul, one_div_mul_cancel hi_ne, Polynomial.C_1, one_mul]
    rw [hdq]
    have hgeom : (∑ i ∈ Finset.Icc 1 j, (Polynomial.X : Polynomial ℝ) ^ (i - 1)) =
        ∑ i ∈ Finset.range j, Polynomial.X ^ i := by
      refine Finset.sum_bij (fun i _ ↦ i - 1)
        (fun i hi ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hi; omega))
        (fun a ha b hb hab ↦ by
          have := (Finset.mem_Icc.mp ha).1; have := (Finset.mem_Icc.mp hb).1; omega)
        (fun i hi ↦ ⟨i + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos i, Finset.mem_range.mp hi⟩,
          Nat.add_sub_cancel i 1⟩)
        fun _ _ ↦ rfl
    rw [hgeom, mul_comm, geom_sum_mul (Polynomial.X : Polynomial ℝ) j]
  have hmul_deriv : (Polynomial.X - 1) * Polynomial.derivative (P - Q) = 0 := by
    rw [Polynomial.derivative_sub, mul_sub, hderivP, hderivQ, sub_self]
  have hx1_ne : (Polynomial.X - (1 : Polynomial ℝ)) ≠ 0 := by
    simpa only [map_one] using Polynomial.X_sub_C_ne_zero (1 : ℝ)
  have hderiv_zero : Polynomial.derivative (P - Q) = 0 :=
    (mul_eq_zero.mp hmul_deriv).resolve_left hx1_ne
  have hconst := Polynomial.eq_C_of_derivative_eq_zero hderiv_zero
  have heval1 : (P - Q).eval 1 = 0 := by
    simp only [P, Q, Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, sub_self,
      one_pow]
    have hsumP : (∑ x ∈ Finset.Icc 1 j, (j.choose x : ℝ) / (x : ℝ) * (0 : ℝ) ^ x) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [zero_pow (by have := (Finset.mem_Icc.mp hi).1; omega), mul_zero]
    simp [hsumP]
  have hcoeff0 : (P - Q).coeff 0 = 0 := by
    have h1 := congrArg (Polynomial.eval 1) hconst
    simpa only [heval1, Polynomial.eval_C] using h1.symm
  rw [hcoeff0, Polynomial.C_0] at hconst
  exact sub_eq_zero.mp hconst

private lemma sum_Icc_choose_pow_div_eq (x y : ℝ) (j : ℕ) :
    ∑ i ∈ Finset.Icc 1 j, (j.choose i : ℝ) * x ^ i * y ^ (j - i) / (i : ℝ) =
      ∑ i ∈ Finset.Icc 1 j, ((x + y) ^ i * y ^ (j - i) - y ^ j) / (i : ℝ) := by
  have hy_pos : ∀ a : ℝ, 0 < a →
      ∑ i ∈ Finset.Icc 1 j, (j.choose i : ℝ) * x ^ i * a ^ (j - i) / (i : ℝ) =
        ∑ i ∈ Finset.Icc 1 j, ((x + a) ^ i * a ^ (j - i) - a ^ j) / (i : ℝ) := by
    intro a ha
    have heval := congrArg (Polynomial.eval ((x + a) / a)) (poly_choose_sub_one_div_eq j)
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one] at heval
    have hmul := congrArg (a ^ j * ·) heval
    rw [Finset.mul_sum, Finset.mul_sum] at hmul
    calc (∑ i ∈ Finset.Icc 1 j, (j.choose i : ℝ) * x ^ i * a ^ (j - i) / (i : ℝ))
        = ∑ i ∈ Finset.Icc 1 j, a ^ j * ((j.choose i : ℝ) / (i : ℝ) * ((x + a) / a - 1) ^ i) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hij : i ≤ j := (Finset.mem_Icc.mp hi).2
          have ha_ne : a ≠ 0 := ha.ne'
          have hpow_a : a ^ j = a ^ (j - i) * a ^ i := by rw [← pow_add, Nat.sub_add_cancel hij]
          have hsub1 : (x + a) / a - 1 = x / a := by field_simp [ha_ne]; ring
          rw [hsub1, div_pow, hpow_a]
          field_simp [pow_ne_zero i ha_ne]
      _ = ∑ i ∈ Finset.Icc 1 j, a ^ j * (1 / (i : ℝ) * (((x + a) / a) ^ i - 1)) := hmul
      _ = ∑ i ∈ Finset.Icc 1 j, ((x + a) ^ i * a ^ (j - i) - a ^ j) / (i : ℝ) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hij : i ≤ j := (Finset.mem_Icc.mp hi).2
          have ha_ne : a ≠ 0 := ha.ne'
          have hpow_a : a ^ j = a ^ (j - i) * a ^ i := by rw [← pow_add, Nat.sub_add_cancel hij]
          rw [div_pow, hpow_a]
          field_simp [pow_ne_zero i ha_ne]
  let P : Polynomial ℝ :=
    ∑ i ∈ Finset.Icc 1 j,
      Polynomial.C ((j.choose i : ℝ) * x ^ i / (i : ℝ)) * Polynomial.X ^ (j - i)
  let Q : Polynomial ℝ :=
    ∑ i ∈ Finset.Icc 1 j,
      Polynomial.C (1 / (i : ℝ)) *
        ((Polynomial.C x + Polynomial.X) ^ i * Polynomial.X ^ (j - i) - Polynomial.X ^ j)
  have hP : ∀ a : ℝ, P.eval a =
      ∑ i ∈ Finset.Icc 1 j, (j.choose i : ℝ) * x ^ i * a ^ (j - i) / (i : ℝ) := by
    intro a
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hQ : ∀ a : ℝ, Q.eval a =
      ∑ i ∈ Finset.Icc 1 j, ((x + a) ^ i * a ^ (j - i) - a ^ j) / (i : ℝ) := by
    intro a
    simp only [Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hPQ : P = Q := by
    refine Polynomial.eq_of_infinite_eval_eq P Q ((Set.Ioi_infinite (0 : ℝ)).mono ?_)
    intro a ha
    rw [Set.mem_ofPred_eq, hP a, hQ a]
    exact hy_pos a ha
  have hy := congrArg (Polynomial.eval y) hPQ
  rwa [hP y, hQ y] at hy

/-- Denominator-free polynomial identity for binomial sums of $H_k^{(2)}$ for all
$x, y \in \mathbb{R}$ and $n \in \mathbb{N}$:
$\sum_{k=0}^n x^k y^{n-k} \binom{n}{k} H_k^{(2)} =
\sum_{j=1}^n \left(\sum_{i=1}^j \frac{y^{j-i}(x+y)^{n-j+i}}{j i}
  - \frac{y^j (x+y)^{n-j} H_j}{j}\right)$. -/
theorem corollary_mneimneh_genHarmonic_two_poly (x y : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        x ^ k * y ^ (n - k) * (n.choose k : ℝ) * Harmonic.genHarmonic k 2 =
      ∑ j ∈ Finset.Icc 1 n,
        (∑ i ∈ Finset.Icc 1 j, y ^ (j - i) * (x + y) ^ (n - j + i) / ((j : ℝ) * (i : ℝ)) -
          y ^ j * (x + y) ^ (n - j) * (harmonic j : ℝ) / (j : ℝ)) := by
  rw [sum_binom_mul_genHarmonic_two_eq_integral]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hint := integral_pow_mul_log_sub_div x y (j := j) 0
  simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one] at hint
  rw [hint, sum_Icc_choose_pow_div_eq, Finset.mul_sum]
  have hsub :
      (∑ i ∈ Finset.Icc 1 j,
          (x + y) ^ (n - j) / (j : ℝ) * (((x + y) ^ i * y ^ (j - i) - y ^ j) / (i : ℝ))) =
        ∑ i ∈ Finset.Icc 1 j,
          (y ^ (j - i) * (x + y) ^ (n - j + i) / ((j : ℝ) * (i : ℝ)) -
            y ^ j * (x + y) ^ (n - j) / (j : ℝ) * ((1 : ℝ) / (i : ℝ))) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hpow_xy : (x + y) ^ (n - j + i) = (x + y) ^ (n - j) * (x + y) ^ i := by
      rw [pow_add]
    rw [hpow_xy]
    ring
  rw [hsub, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hharm : (∑ i ∈ Finset.Icc 1 j, (1 : ℝ) / (i : ℝ)) = (harmonic j : ℝ) := by
    rw [← Harmonic.genHarmonic_one, Harmonic.genHarmonic_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.rpow_neg_one, one_div]
  rw [hharm]
  ring

/-- Rational evaluation of binomial sums of $H_k^{(2)}$ for all $x, y \in \mathbb{R}$ with
$y \ne 0$, $x + y \ne 0$, and $n \in \mathbb{N}$:
$\sum_{k=0}^n x^k y^{n-k} \binom{n}{k} H_k^{(2)} =
(x + y)^n \left(\sum_{j=1}^n \frac{y^j (x+y)^{-j}}{j} \sum_{i=1}^j \frac{y^{-i} (x+y)^i}{i}
  - \sum_{j=1}^n \frac{y^j (x+y)^{-j}}{j} H_j\right)$. -/
theorem corollary_mneimneh_genHarmonic_two_eq (x y : ℝ) (n : ℕ) (hy : y ≠ 0) (hxy : x + y ≠ 0) :
    ∑ k ∈ Finset.range (n + 1),
        x ^ k * y ^ (n - k) * (n.choose k : ℝ) * Harmonic.genHarmonic k 2 =
      (x + y) ^ n *
        (∑ j ∈ Finset.Icc 1 n,
            y ^ j * (x + y) ^ (-(j : ℤ)) / (j : ℝ) *
              ∑ i ∈ Finset.Icc 1 j, y ^ (-(i : ℤ)) * (x + y) ^ i / (i : ℝ) -
          ∑ j ∈ Finset.Icc 1 n,
            y ^ j * (x + y) ^ (-(j : ℤ)) / (j : ℝ) * (harmonic j : ℝ)) := by
  rw [corollary_mneimneh_genHarmonic_two_poly, Finset.sum_sub_distrib, mul_sub, Finset.mul_sum,
    Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hij : i ≤ j := (Finset.mem_Icc.mp hi).2
    rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast]
    have hpow_y : y ^ j = y ^ (j - i) * y ^ i := by rw [← pow_add, Nat.sub_add_cancel hij]
    have hpow_xy : (x + y) ^ n = (x + y) ^ (n - j) * (x + y) ^ j := by
      rw [← pow_add, Nat.sub_add_cancel hjn]
    have hpow_xy' : (x + y) ^ (n - j + i) = (x + y) ^ (n - j) * (x + y) ^ i := by rw [pow_add]
    have hy_pow : y ^ i ≠ 0 := pow_ne_zero i hy
    have hxy_pow : (x + y) ^ j ≠ 0 := pow_ne_zero j hxy
    rw [hpow_y, hpow_xy, hpow_xy']
    field_simp [hy_pow, hxy_pow]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
    rw [zpow_neg, zpow_natCast]
    have hpow_xy : (x + y) ^ n = (x + y) ^ (n - j) * (x + y) ^ j := by
      rw [← pow_add, Nat.sub_add_cancel hjn]
    have hxy_pow : (x + y) ^ j ≠ 0 := pow_ne_zero j hxy
    rw [hpow_xy]
    field_simp [hxy_pow]

/-- Denominator-free polynomial identity for binomial sums of $H_k^2$ for all
$x, y \in \mathbb{R}$ and $n \in \mathbb{N}$:
$\sum_{k=0}^n x^k y^{n-k} \binom{n}{k} H_k^2 =
(x + y)^n (H_n^2 + H_n^{(2)})
- 2 \sum_{j=1}^n \frac{y^j (x+y)^{n-j}}{j^2}
- 2 H_n \sum_{j=1}^n \frac{y^j (x+y)^{n-j}}{j}
+ 3 \sum_{j=1}^n \frac{y^j (x+y)^{n-j} H_j}{j}
- \sum_{j=1}^n \sum_{i=1}^j \frac{y^{j-i} (x+y)^{n-j+i}}{j i}$. -/
theorem corollary_mneimneh_harmonic_sq_poly (x y : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        x ^ k * y ^ (n - k) * (n.choose k : ℝ) * (harmonic k : ℝ) ^ 2 =
      (x + y) ^ n * ((harmonic n : ℝ) ^ 2 + Harmonic.genHarmonic n 2) -
        2 * ∑ j ∈ Finset.Icc 1 n, y ^ j * (x + y) ^ (n - j) / (j : ℝ) ^ 2 -
        2 * (harmonic n : ℝ) * ∑ j ∈ Finset.Icc 1 n, y ^ j * (x + y) ^ (n - j) / (j : ℝ) +
        3 * ∑ j ∈ Finset.Icc 1 n, y ^ j * (x + y) ^ (n - j) * (harmonic j : ℝ) / (j : ℝ) -
        ∑ j ∈ Finset.Icc 1 n,
          ∑ i ∈ Finset.Icc 1 j, y ^ (j - i) * (x + y) ^ (n - j + i) / ((j : ℝ) * (i : ℝ)) := by
  have hbell := mneimneh_bell_two_poly x y n
  have hgen2 := corollary_mneimneh_genHarmonic_two_poly x y n
  have hsplit :
      (∑ k ∈ Finset.range (n + 1),
          x ^ k * y ^ (n - k) * (n.choose k : ℝ) *
            ((harmonic k : ℝ) ^ 2 + Harmonic.genHarmonic k 2)) =
        (∑ k ∈ Finset.range (n + 1),
            x ^ k * y ^ (n - k) * (n.choose k : ℝ) * (harmonic k : ℝ) ^ 2) +
          ∑ k ∈ Finset.range (n + 1),
            x ^ k * y ^ (n - k) * (n.choose k : ℝ) * Harmonic.genHarmonic k 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hbell_expand :
      2 * ∑ j ∈ Finset.Icc 1 n, ((x + y) ^ n - y ^ j * (x + y) ^ (n - j)) *
          (((harmonic n : ℝ) - (harmonic (j - 1) : ℝ)) / (j : ℝ)) =
        (x + y) ^ n * ((harmonic n : ℝ) ^ 2 + Harmonic.genHarmonic n 2) -
          2 * ∑ j ∈ Finset.Icc 1 n, y ^ j * (x + y) ^ (n - j) / (j : ℝ) ^ 2 -
          2 * (harmonic n : ℝ) * ∑ j ∈ Finset.Icc 1 n, y ^ j * (x + y) ^ (n - j) / (j : ℝ) +
          2 * ∑ j ∈ Finset.Icc 1 n, y ^ j * (x + y) ^ (n - j) * (harmonic j : ℝ) / (j : ℝ) := by
    have hterm : ∀ j ∈ Finset.Icc 1 n,
        2 * (((x + y) ^ n - y ^ j * (x + y) ^ (n - j)) *
            (((harmonic n : ℝ) - (harmonic (j - 1) : ℝ)) / (j : ℝ))) =
          (2 * (x + y) ^ n * (harmonic n : ℝ) * ((1 : ℝ) / (j : ℝ)) -
            2 * (x + y) ^ n * ((harmonic j : ℝ) / (j : ℝ)) +
            2 * (x + y) ^ n * ((1 : ℝ) / (j : ℝ) ^ 2)) -
            (2 * (y ^ j * (x + y) ^ (n - j) / (j : ℝ) ^ 2) +
              2 * (harmonic n : ℝ) * (y ^ j * (x + y) ^ (n - j) / (j : ℝ)) -
              2 * (y ^ j * (x + y) ^ (n - j) * (harmonic j : ℝ) / (j : ℝ))) := by
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hj_eq : j = j - 1 + 1 := (Nat.sub_add_cancel hj1).symm
      have hsucc : (harmonic j : ℝ) = (harmonic (j - 1) : ℝ) + 1 / (j : ℝ) := by
        conv_lhs => rw [hj_eq, harmonic_succ]
        rw [Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, ← hj_eq, one_div]
      rw [hsucc]
      ring
    rw [Finset.mul_sum, Finset.sum_congr rfl hterm, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    have hH1 : (∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / (j : ℝ)) = (harmonic n : ℝ) := by
      rw [← Harmonic.genHarmonic_one, Harmonic.genHarmonic_def]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Real.rpow_neg_one, one_div]
    have hH2 : (∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / (j : ℝ) ^ 2) = Harmonic.genHarmonic n 2 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Harmonic.genHarmonic_natCast]
    rw [hH1, hH2, sum_Icc_harmonic_div_eq]
    ring
  rw [hsplit] at hbell
  rw [Finset.sum_sub_distrib] at hgen2
  linarith

/-- Rational evaluation of binomial sums of $H_k^2$ for all $x, y \in \mathbb{R}$ with $y \ne 0$,
$x + y \ne 0$, and $n \in \mathbb{N}$:
$\sum_{k=0}^n x^k y^{n-k} \binom{n}{k} H_k^2 = (x + y)^n (H_n^2 + H_n^{(2)}
- 2 \sum_{j=1}^n \frac{y^j (x+y)^{-j}}{j^2}
- 2 H_n \sum_{j=1}^n \frac{y^j (x+y)^{-j}}{j}
+ 3 \sum_{j=1}^n \frac{y^j (x+y)^{-j}}{j} H_j
- \sum_{j=1}^n \frac{y^j (x+y)^{-j}}{j} \sum_{i=1}^j \frac{y^{-i} (x+y)^i}{i})$. -/
theorem corollary_mneimneh_harmonic_sq_eq (x y : ℝ) (n : ℕ) (hy : y ≠ 0) (hxy : x + y ≠ 0) :
    ∑ k ∈ Finset.range (n + 1),
        x ^ k * y ^ (n - k) * (n.choose k : ℝ) * (harmonic k : ℝ) ^ 2 =
      (x + y) ^ n *
        ((harmonic n : ℝ) ^ 2 + Harmonic.genHarmonic n 2 -
          2 * ∑ j ∈ Finset.Icc 1 n, y ^ j * (x + y) ^ (-(j : ℤ)) / (j : ℝ) ^ 2 -
          2 * (harmonic n : ℝ) *
            ∑ j ∈ Finset.Icc 1 n, y ^ j * (x + y) ^ (-(j : ℤ)) / (j : ℝ) +
          3 * ∑ j ∈ Finset.Icc 1 n, y ^ j * (x + y) ^ (-(j : ℤ)) / (j : ℝ) * (harmonic j : ℝ) -
          ∑ j ∈ Finset.Icc 1 n,
            y ^ j * (x + y) ^ (-(j : ℤ)) / (j : ℝ) *
              ∑ i ∈ Finset.Icc 1 j, y ^ (-(i : ℤ)) * (x + y) ^ i / (i : ℝ)) := by
  rw [corollary_mneimneh_harmonic_sq_poly]
  have hterm_pow : ∀ j ∈ Finset.Icc 1 n,
      (x + y) ^ n * (y ^ j * (x + y) ^ (-(j : ℤ))) = y ^ j * (x + y) ^ (n - j) := by
    intro j hj
    have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
    rw [zpow_neg, zpow_natCast]
    have hpow_xy : (x + y) ^ n = (x + y) ^ (n - j) * (x + y) ^ j := by
      rw [← pow_add, Nat.sub_add_cancel hjn]
    have hxy_pow : (x + y) ^ j ≠ 0 := pow_ne_zero j hxy
    rw [hpow_xy]
    field_simp [hxy_pow]
  have hterm1 :
      (x + y) ^ n * (2 * ∑ j ∈ Finset.Icc 1 n, y ^ j * (x + y) ^ (-(j : ℤ)) / (j : ℝ) ^ 2) =
        2 * ∑ j ∈ Finset.Icc 1 n, y ^ j * (x + y) ^ (n - j) / (j : ℝ) ^ 2 := by
    rw [mul_left_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [mul_div_assoc', hterm_pow j hj]
  have hterm2 :
      (x + y) ^ n *
          (2 * (harmonic n : ℝ) *
            ∑ j ∈ Finset.Icc 1 n, y ^ j * (x + y) ^ (-(j : ℤ)) / (j : ℝ)) =
        2 * (harmonic n : ℝ) * ∑ j ∈ Finset.Icc 1 n, y ^ j * (x + y) ^ (n - j) / (j : ℝ) := by
    rw [mul_left_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [mul_div_assoc', hterm_pow j hj]
  have hterm3 :
      (x + y) ^ n *
          (3 * ∑ j ∈ Finset.Icc 1 n,
            y ^ j * (x + y) ^ (-(j : ℤ)) / (j : ℝ) * (harmonic j : ℝ)) =
        3 * ∑ j ∈ Finset.Icc 1 n, y ^ j * (x + y) ^ (n - j) * (harmonic j : ℝ) / (j : ℝ) := by
    rw [mul_left_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    calc (x + y) ^ n * (y ^ j * (x + y) ^ (-(j : ℤ)) / (j : ℝ) * (harmonic j : ℝ))
        = ((x + y) ^ n * (y ^ j * (x + y) ^ (-(j : ℤ)))) * (harmonic j : ℝ) / (j : ℝ) := by ring
      _ = y ^ j * (x + y) ^ (n - j) * (harmonic j : ℝ) / (j : ℝ) := by rw [hterm_pow j hj]
  have hterm4 :
      (x + y) ^ n *
          (∑ j ∈ Finset.Icc 1 n,
            y ^ j * (x + y) ^ (-(j : ℤ)) / (j : ℝ) *
              ∑ i ∈ Finset.Icc 1 j, y ^ (-(i : ℤ)) * (x + y) ^ i / (i : ℝ)) =
        ∑ j ∈ Finset.Icc 1 n,
          ∑ i ∈ Finset.Icc 1 j, y ^ (j - i) * (x + y) ^ (n - j + i) / ((j : ℝ) * (i : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hij : i ≤ j := (Finset.mem_Icc.mp hi).2
    rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast]
    have hpow_y : y ^ j = y ^ (j - i) * y ^ i := by rw [← pow_add, Nat.sub_add_cancel hij]
    have hpow_xy : (x + y) ^ n = (x + y) ^ (n - j) * (x + y) ^ j := by
      rw [← pow_add, Nat.sub_add_cancel hjn]
    have hpow_xy' : (x + y) ^ (n - j + i) = (x + y) ^ (n - j) * (x + y) ^ i := by rw [pow_add]
    have hy_pow : y ^ i ≠ 0 := pow_ne_zero i hy
    have hxy_pow : (x + y) ^ j ≠ 0 := pow_ne_zero j hxy
    rw [hpow_y, hpow_xy, hpow_xy']
    field_simp [hy_pow, hxy_pow]
  have hrhs :
      (x + y) ^ n *
          ((harmonic n : ℝ) ^ 2 + Harmonic.genHarmonic n 2 -
            2 * ∑ j ∈ Finset.Icc 1 n, y ^ j * (x + y) ^ (-(j : ℤ)) / (j : ℝ) ^ 2 -
            2 * (harmonic n : ℝ) *
              ∑ j ∈ Finset.Icc 1 n, y ^ j * (x + y) ^ (-(j : ℤ)) / (j : ℝ) +
            3 * ∑ j ∈ Finset.Icc 1 n, y ^ j * (x + y) ^ (-(j : ℤ)) / (j : ℝ) * (harmonic j : ℝ) -
            ∑ j ∈ Finset.Icc 1 n,
              y ^ j * (x + y) ^ (-(j : ℤ)) / (j : ℝ) *
                ∑ i ∈ Finset.Icc 1 j, y ^ (-(i : ℤ)) * (x + y) ^ i / (i : ℝ)) =
        (x + y) ^ n * ((harmonic n : ℝ) ^ 2 + Harmonic.genHarmonic n 2) -
          (x + y) ^ n *
            (2 * ∑ j ∈ Finset.Icc 1 n, y ^ j * (x + y) ^ (-(j : ℤ)) / (j : ℝ) ^ 2) -
          (x + y) ^ n *
            (2 * (harmonic n : ℝ) *
              ∑ j ∈ Finset.Icc 1 n, y ^ j * (x + y) ^ (-(j : ℤ)) / (j : ℝ)) +
          (x + y) ^ n *
            (3 * ∑ j ∈ Finset.Icc 1 n,
              y ^ j * (x + y) ^ (-(j : ℤ)) / (j : ℝ) * (harmonic j : ℝ)) -
          (x + y) ^ n *
            (∑ j ∈ Finset.Icc 1 n,
              y ^ j * (x + y) ^ (-(j : ℤ)) / (j : ℝ) *
                ∑ i ∈ Finset.Icc 1 j, y ^ (-(i : ℤ)) * (x + y) ^ i / (i : ℝ)) := by ring
  rw [hrhs, hterm1, hterm2, hterm3, hterm4]

end HigherOrderAndSecondOrder

/-! ### Genčev's Mneimneh Summation Formula (`\eqref{equ-exp-z}`) -/

section Genchev

private lemma antitone_fin_snoc {n r : ℕ} (hr : 1 ≤ r)
    (v : {v : Fin r → Fin n // Antitone v})
    (m : {m : Fin n // m ≤ v.1 ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩}) :
    Antitone (Fin.snoc v.1 m.1 : Fin (r + 1) → Fin n) := by
  intro a b hab
  rcases Fin.eq_castSucc_or_eq_last a with ⟨a', rfl⟩ | rfl
  · rcases Fin.eq_castSucc_or_eq_last b with ⟨b', rfl⟩ | rfl
    · simp only [Fin.snoc_castSucc]
      exact v.2 (Fin.castSucc_le_castSucc_iff.mp hab)
    · simp only [Fin.snoc_last, Fin.snoc_castSucc]
      have ha_le : a' ≤ ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ := by
        change a'.1 ≤ r - 1
        omega
      exact le_trans m.2 (v.2 ha_le)
  · rcases Fin.eq_castSucc_or_eq_last b with ⟨b', rfl⟩ | rfl
    · exact absurd (hab.trans_lt (Fin.castSucc_lt_last b')) (lt_irrefl _)
    · exact le_rfl

private noncomputable def genchevLhsPoly (r n : ℕ) (p : ℝ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    Polynomial.C ((n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)) *
      ∑ j ∈ Finset.Icc 1 k, Polynomial.C (1 / (j : ℝ) ^ r) * Polynomial.X ^ j

private noncomputable def genchevRhsPoly (r n : ℕ) (hr : 1 ≤ r) (p : ℝ) : Polynomial ℝ :=
  ∑ u : {u : Fin r → Fin n // Antitone u},
    Polynomial.C
        ((1 - p) ^ ((u.1 ⟨0, hr⟩ : ℕ) - (u.1 ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ : ℕ)) /
          ∏ i : Fin r, ((u.1 i : ℕ) + 1 : ℝ)) *
      ((Polynomial.C (1 - p) + Polynomial.C p * Polynomial.X) ^
          ((u.1 ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ : ℕ) + 1) -
        Polynomial.C ((1 - p) ^ ((u.1 ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ : ℕ) + 1)))

private lemma genchevLhsPoly_eval_zero (r n : ℕ) (p : ℝ) :
    (genchevLhsPoly r n p).eval 0 = 0 := by
  simp only [genchevLhsPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hzero : (∑ j ∈ Finset.Icc 1 k, (1 / (j : ℝ) ^ r) * (0 : ℝ) ^ j) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj0 : j ≠ 0 := by have := (Finset.mem_Icc.mp hj).1; omega
    rw [zero_pow hj0, mul_zero]
  rw [hzero, mul_zero]

private lemma genchevRhsPoly_eval_zero (r n : ℕ) (hr : 1 ≤ r) (p : ℝ) :
    (genchevRhsPoly r n hr p).eval 0 = 0 := by
  simp only [genchevRhsPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, mul_zero,
    add_zero, sub_self, Finset.sum_const_zero]

private lemma genchevLhsPoly_deriv (r n : ℕ) (p : ℝ) :
    Polynomial.X * Polynomial.derivative (genchevLhsPoly (r + 1) n p) = genchevLhsPoly r n p := by
  simp only [genchevLhsPoly, Polynomial.derivative_sum, Polynomial.derivative_C_mul,
    Polynomial.derivative_X_pow]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hj_ne : (j : ℝ) ≠ 0 := by positivity
  have hxpow : (Polynomial.X : Polynomial ℝ) * Polynomial.X ^ (j - 1) = Polynomial.X ^ j := by
    conv_rhs => rw [← Nat.sub_add_cancel hj1, pow_succ']
  rw [← mul_assoc (Polynomial.C (1 / (j : ℝ) ^ (r + 1))),
    ← Polynomial.C_mul, pow_succ, one_div, mul_inv,
    show ((j : ℝ) ^ r)⁻¹ * (j : ℝ)⁻¹ * (j : ℝ) = ((j : ℝ) ^ r)⁻¹ by
      field_simp [hj_ne],
    ← one_div]
  calc Polynomial.X *
          (Polynomial.C ((n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)) *
            (Polynomial.C (1 / (j : ℝ) ^ r) * Polynomial.X ^ (j - 1)))
      = Polynomial.C ((n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)) *
          (Polynomial.C (1 / (j : ℝ) ^ r) * (Polynomial.X * Polynomial.X ^ (j - 1))) := by ring
    _ = Polynomial.C ((n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)) *
          (Polynomial.C (1 / (j : ℝ) ^ r) * Polynomial.X ^ j) := by rw [hxpow]

private lemma genchevRhsPoly_deriv (r n : ℕ) (hr : 1 ≤ r) (p : ℝ) :
    Polynomial.X * Polynomial.derivative (genchevRhsPoly (r + 1) n (Nat.succ_pos r) p) =
      genchevRhsPoly r n hr p := by
  let e : {u : Fin (r + 1) → Fin n // Antitone u} ≃
      Σ v : {v : Fin r → Fin n // Antitone v},
        {m : Fin n // m ≤ v.1 ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩} :=
    { toFun := fun u ↦
        ⟨⟨Fin.init u.1, fun _ _ hab ↦ u.2 (Fin.castSucc_le_castSucc_iff.mpr hab)⟩,
          ⟨u.1 (Fin.last r),
            u.2 (Fin.le_last (Fin.castSucc ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩))⟩⟩
      invFun := fun ⟨v, m⟩ ↦ ⟨Fin.snoc v.1 m.1, antitone_fin_snoc hr v m⟩
      left_inv := fun u ↦ Subtype.ext (funext fun i ↦
        Fin.lastCases (by simp [Fin.snoc_last]) (fun i' ↦ by simp [Fin.snoc_castSucc, Fin.init]) i)
      right_inv := fun ⟨v, m⟩ ↦ by
        have hinit : Fin.init (Fin.snoc (α := fun _ ↦ Fin n) v.1 m.1) = v.1 := by
          funext i
          simp [Fin.init, Fin.snoc_castSucc]
        have hv : (⟨Fin.init (Fin.snoc (α := fun _ ↦ Fin n) v.1 m.1),
            fun _ _ hab ↦ antitone_fin_snoc hr v m (Fin.castSucc_le_castSucc_iff.mpr hab)⟩ :
            {v : Fin r → Fin n // Antitone v}) = v := Subtype.ext hinit
        refine Sigma.ext hv ?_
        have hlast : Fin.snoc (α := fun _ ↦ Fin n) v.1 m.1 (Fin.last r) = m.1 := by
          simp [Fin.snoc_last]
        exact (Subtype.heq_iff_coe_eq (fun _ ↦ by dsimp only; rw [hinit])).mpr hlast }
  simp only [genchevRhsPoly]
  rw [← e.symm.sum_comp, Fintype.sum_sigma, Polynomial.derivative_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hr_last : (⟨r, Nat.lt_succ_self r⟩ : Fin (r + 1)) = Fin.last r := rfl
  have hr_zero : (⟨0, Nat.succ_pos r⟩ : Fin (r + 1)) = Fin.castSucc ⟨0, hr⟩ := rfl
  have hterm : ∀ m : {m : Fin n // m ≤ v.1 ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩},
      Polynomial.X *
          Polynomial.derivative
            (Polynomial.C
                ((1 - p) ^
                    (((Fin.snoc (α := fun _ ↦ Fin n) v.1 m.1 ⟨0, Nat.succ_pos r⟩ : Fin n) : ℕ) -
                      ((Fin.snoc (α := fun _ ↦ Fin n) v.1 m.1
                        ⟨r, Nat.lt_succ_self r⟩ : Fin n) : ℕ)) /
                  ∏ i : Fin (r + 1),
                    ((Fin.snoc (α := fun _ ↦ Fin n) v.1 m.1 i : ℕ) + 1 : ℝ)) *
              ((Polynomial.C (1 - p) + Polynomial.C p * Polynomial.X) ^
                  (((Fin.snoc (α := fun _ ↦ Fin n) v.1 m.1
                    ⟨r, Nat.lt_succ_self r⟩ : Fin n) : ℕ) + 1) -
                Polynomial.C
                  ((1 - p) ^
                    (((Fin.snoc (α := fun _ ↦ Fin n) v.1 m.1
                      ⟨r, Nat.lt_succ_self r⟩ : Fin n) : ℕ) + 1)))) =
        Polynomial.C (1 / ∏ i : Fin r, ((v.1 i : ℕ) + 1 : ℝ)) *
          (Polynomial.C ((1 - p) ^ ((v.1 ⟨0, hr⟩ : ℕ) - (m.1 : ℕ))) *
            (Polynomial.C p * Polynomial.X) *
            (Polynomial.C (1 - p) + Polynomial.C p * Polynomial.X) ^ (m.1 : ℕ)) := by
    intro m
    rw [hr_last, hr_zero, Fin.snoc_last, Fin.snoc_castSucc, Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Polynomial.derivative_C_mul,
      Polynomial.derivative_sub, Polynomial.derivative_pow, Polynomial.derivative_add,
      Polynomial.derivative_C, Polynomial.derivative_X, zero_add, mul_one, sub_zero,
      Nat.add_sub_cancel]
    have hm_ne : ((m.1 : ℕ) + 1 : ℝ) ≠ 0 := by positivity
    have hprod_ne : (∏ i : Fin r, ((v.1 i : ℕ) + 1 : ℝ)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
      positivity
    have hC_cast : ((↑((m.1 : ℕ) + 1) : Polynomial ℝ)) =
        Polynomial.C (((m.1 : ℕ) + 1 : ℕ) : ℝ) := by
      rw [Polynomial.C_eq_natCast]
    have hcoeff_simp :
        Polynomial.C
            ((1 - p) ^ ((v.1 ⟨0, hr⟩ : ℕ) - (m.1 : ℕ)) /
              ((∏ i : Fin r, ((v.1 i : ℕ) + 1 : ℝ)) * ((m.1 : ℕ) + 1 : ℝ))) *
            ((↑((m.1 : ℕ) + 1) : Polynomial ℝ)) =
          Polynomial.C (1 / ∏ i : Fin r, ((v.1 i : ℕ) + 1 : ℝ)) *
            Polynomial.C ((1 - p) ^ ((v.1 ⟨0, hr⟩ : ℕ) - (m.1 : ℕ))) := by
      rw [hC_cast, ← Polynomial.C_mul, ← Polynomial.C_mul]
      congr 1
      push_cast
      field_simp [hm_ne, hprod_ne]
    calc Polynomial.X *
          (Polynomial.C
              ((1 - p) ^ ((v.1 ⟨0, hr⟩ : ℕ) - (m.1 : ℕ)) /
                ((∏ i : Fin r, ((v.1 i : ℕ) + 1 : ℝ)) * ((m.1 : ℕ) + 1 : ℝ))) *
            (((↑((m.1 : ℕ) + 1) : Polynomial ℝ)) *
              (Polynomial.C (1 - p) + Polynomial.C p * Polynomial.X) ^ (m.1 : ℕ) *
              Polynomial.C p))
        = (Polynomial.C
              ((1 - p) ^ ((v.1 ⟨0, hr⟩ : ℕ) - (m.1 : ℕ)) /
                ((∏ i : Fin r, ((v.1 i : ℕ) + 1 : ℝ)) * ((m.1 : ℕ) + 1 : ℝ))) *
            ((↑((m.1 : ℕ) + 1) : Polynomial ℝ))) *
            (Polynomial.C p * Polynomial.X) *
            (Polynomial.C (1 - p) + Polynomial.C p * Polynomial.X) ^ (m.1 : ℕ) := by ring
      _ = Polynomial.C (1 / ∏ i : Fin r, ((v.1 i : ℕ) + 1 : ℝ)) *
            (Polynomial.C ((1 - p) ^ ((v.1 ⟨0, hr⟩ : ℕ) - (m.1 : ℕ))) *
              (Polynomial.C p * Polynomial.X) *
              (Polynomial.C (1 - p) + Polynomial.C p * Polynomial.X) ^ (m.1 : ℕ)) := by
          rw [hcoeff_simp]
          ring
  dsimp only [e, Equiv.coe_fn_symm_mk]
  rw [Polynomial.derivative_sum, Finset.mul_sum]
  simp only [Nat.add_sub_cancel]
  rw [Finset.sum_congr rfl fun m _ ↦ hterm m, ← Finset.mul_sum]
  let mMax : ℕ := (v.1 ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ : ℕ)
  have hv_le : mMax ≤ (v.1 ⟨0, hr⟩ : ℕ) := v.2 (Fin.mk_le_mk.mpr (Nat.zero_le _))
  have hsum_range :
      (∑ m : {m : Fin n // m ≤ v.1 ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩},
          Polynomial.C ((1 - p) ^ ((v.1 ⟨0, hr⟩ : ℕ) - (m.1 : ℕ))) *
            (Polynomial.C p * Polynomial.X) *
            (Polynomial.C (1 - p) + Polynomial.C p * Polynomial.X) ^ (m.1 : ℕ)) =
        ∑ k ∈ Finset.range (mMax + 1),
          Polynomial.C ((1 - p) ^ ((v.1 ⟨0, hr⟩ : ℕ) - k)) *
            (Polynomial.C p * Polynomial.X) *
            (Polynomial.C (1 - p) + Polynomial.C p * Polynomial.X) ^ k := by
    refine Finset.sum_bij (fun m _ ↦ (m.1 : ℕ))
      (fun m _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le m.2))
      (fun a _ b _ hab ↦ Subtype.ext (Fin.ext hab))
      (fun k hk ↦
        ⟨⟨⟨k, by
          have hlt := (v.1 ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩).2
          have hk' := Finset.mem_range.mp hk
          omega⟩,
          Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)⟩, Finset.mem_univ _, rfl⟩)
      fun _ _ ↦ rfl
  rw [hsum_range]
  have hfactor :
      (∑ k ∈ Finset.range (mMax + 1),
          Polynomial.C ((1 - p) ^ ((v.1 ⟨0, hr⟩ : ℕ) - k)) *
            (Polynomial.C p * Polynomial.X) *
            (Polynomial.C (1 - p) + Polynomial.C p * Polynomial.X) ^ k) =
        Polynomial.C ((1 - p) ^ ((v.1 ⟨0, hr⟩ : ℕ) - mMax)) *
          ((Polynomial.C (1 - p) + Polynomial.C p * Polynomial.X) ^ (mMax + 1) -
            Polynomial.C ((1 - p) ^ (mMax + 1))) := by
    have hsplit_pow : ∀ k ∈ Finset.range (mMax + 1),
        Polynomial.C ((1 - p) ^ ((v.1 ⟨0, hr⟩ : ℕ) - k)) *
            (Polynomial.C p * Polynomial.X) *
            (Polynomial.C (1 - p) + Polynomial.C p * Polynomial.X) ^ k =
          Polynomial.C ((1 - p) ^ ((v.1 ⟨0, hr⟩ : ℕ) - mMax)) *
            (((Polynomial.C (1 - p) + Polynomial.C p * Polynomial.X) ^ k *
                (Polynomial.C (1 - p)) ^ (mMax - k)) *
              ((Polynomial.C (1 - p) + Polynomial.C p * Polynomial.X) - Polynomial.C (1 - p))) := by
      intro k hk
      have hk_le : k ≤ mMax := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hpow_exp : (v.1 ⟨0, hr⟩ : ℕ) - k = ((v.1 ⟨0, hr⟩ : ℕ) - mMax) + (mMax - k) := by
        omega
      have hdiff : (Polynomial.C (1 - p) + Polynomial.C p * Polynomial.X) - Polynomial.C (1 - p) =
          Polynomial.C p * Polynomial.X := by ring
      rw [hdiff, hpow_exp, pow_add, Polynomial.C_mul, Polynomial.C_pow, Polynomial.C_pow]
      ring
    have hgeom :
        (∑ k ∈ Finset.range (mMax + 1),
            (Polynomial.C (1 - p) + Polynomial.C p * Polynomial.X) ^ k *
              (Polynomial.C (1 - p)) ^ (mMax - k)) *
          ((Polynomial.C (1 - p) + Polynomial.C p * Polynomial.X) - Polynomial.C (1 - p)) =
          (Polynomial.C (1 - p) + Polynomial.C p * Polynomial.X) ^ (mMax + 1) -
            (Polynomial.C (1 - p)) ^ (mMax + 1) := by
      simpa only [Nat.add_sub_cancel] using
        geom_sum₂_mul (Polynomial.C (1 - p) + Polynomial.C p * Polynomial.X)
          (Polynomial.C (1 - p)) (mMax + 1)
    rw [Finset.sum_congr rfl hsplit_pow, ← Finset.mul_sum, ← Finset.sum_mul, hgeom]
    simp only [Polynomial.C_pow]
  rw [hfactor, ← mul_assoc, ← Polynomial.C_mul, one_div_mul_eq_div]

private lemma genchevLhsPoly_eq_genchevRhsPoly (r n : ℕ) (hr : 1 ≤ r) (p : ℝ) :
    genchevLhsPoly r n p = genchevRhsPoly r n hr p := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
  induction m with
  | zero =>
    change genchevLhsPoly 1 n p = genchevRhsPoly 1 n le_rfl p
    refine Polynomial.eq_of_infinite_eval_eq _ _ (Set.infinite_univ.mono fun z _ ↦ ?_)
    have hL : (genchevLhsPoly 1 n p).eval z =
        ∑ k ∈ Finset.range (n + 1),
          p ^ k * (1 - p) ^ (n - k) * (n.choose k : ℝ) * ∑ j ∈ Finset.Icc 1 k, z ^ j / (j : ℝ) := by
      simp only [genchevLhsPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, pow_one]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hR : (genchevRhsPoly 1 n le_rfl p).eval z =
        ∑ j ∈ Finset.Icc 1 n,
          (((1 - p) + z * p) ^ j - (1 - p) ^ j) / (j : ℝ) * (p + (1 - p)) ^ (n - j) := by
      simp only [genchevRhsPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X]
      refine Finset.sum_bij (fun u _ ↦ (u.1 ⟨0, Nat.zero_lt_one⟩ : ℕ) + 1)
        (fun u _ ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos _, (u.1 ⟨0, Nat.zero_lt_one⟩).2⟩)
        (fun a _ b _ hab ↦ Subtype.ext (funext fun i ↦ Fin.ext (by
          have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.eq_zero i
          subst hi; exact Nat.succ.inj hab)))
        (fun j hj ↦ ⟨⟨fun _ ↦ ⟨j - 1, by have := Finset.mem_Icc.mp hj; omega⟩,
          fun _ _ _ ↦ le_rfl⟩, Finset.mem_univ _,
          Nat.sub_add_cancel (Finset.mem_Icc.mp hj).1⟩)
        fun u _ ↦ ?_
      have hzero : (⟨1 - 1, Nat.sub_lt Nat.zero_lt_one Nat.one_pos⟩ : Fin 1) =
          ⟨0, Nat.zero_lt_one⟩ := rfl
      have hsum1 : p + (1 - p) = 1 := by ring
      have hidx : (⟨0, Nat.zero_lt_one⟩ : Fin 1) = 0 := rfl
      rw [hzero, Nat.sub_self, pow_zero, Fin.prod_univ_one, hsum1, one_pow, mul_one, hidx]
      push_cast
      ring
    rw [Set.mem_ofPred_eq, hL, hR, theorem_mneimneh_pow p (1 - p) z n]
  | succ m ih =>
    have hderiv_mul :
        Polynomial.X * Polynomial.derivative (genchevLhsPoly (m + 1 + 1) n p) =
          Polynomial.X *
            Polynomial.derivative (genchevRhsPoly (m + 1 + 1) n (Nat.succ_pos _) p) := by
      rw [genchevLhsPoly_deriv (m + 1) n p, genchevRhsPoly_deriv (m + 1) n (Nat.succ_pos m) p]
      exact ih (Nat.succ_pos m)
    have hderiv :
        Polynomial.derivative
            (genchevLhsPoly (m + 1 + 1) n p -
              genchevRhsPoly (m + 1 + 1) n hr p) = 0 := by
      have hmul :
          Polynomial.X *
              Polynomial.derivative
                (genchevLhsPoly (m + 1 + 1) n p -
                  genchevRhsPoly (m + 1 + 1) n hr p) = 0 := by
        rw [Polynomial.derivative_sub, mul_sub, hderiv_mul, sub_self]
      exact (mul_eq_zero.mp hmul).resolve_left Polynomial.X_ne_zero
    have hconst := Polynomial.eq_C_of_derivative_eq_zero hderiv
    have heval0 :
        (genchevLhsPoly (m + 1 + 1) n p -
            genchevRhsPoly (m + 1 + 1) n hr p).eval 0 = 0 := by
      rw [Polynomial.eval_sub, genchevLhsPoly_eval_zero, genchevRhsPoly_eval_zero, sub_zero]
    have hcoeff0 :
        (genchevLhsPoly (m + 1 + 1) n p -
            genchevRhsPoly (m + 1 + 1) n hr p).coeff 0 = 0 := by
      rwa [Polynomial.coeff_zero_eq_eval_zero]
    rw [hcoeff0, Polynomial.C_0] at hconst
    exact sub_eq_zero.mp hconst

/-- Denominator-free polynomial form of Genčev's Mneimneh summation identity for all
$p, z \in \mathbb{R}$, $n \in \mathbb{N}$, and $r \ge 1$:
$\sum_{k=0}^n \binom{n}{k} \left(\sum_{j=1}^k \frac{z^j}{j^r}\right) p^k (1 - p)^{n - k} =
\sum_{n \ge n_1 \ge \cdots \ge n_r \ge 1}
  \frac{(1 - p)^{n_1 - n_r} ((1 - p + z p)^{n_r} - (1 - p)^{n_r})}{n_1 \cdots n_r}$. -/
theorem genchev_mneimneh_identity_poly (p z : ℝ) (n : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (∑ j ∈ Finset.Icc 1 k, z ^ j / (j : ℝ) ^ r) *
          p ^ k * (1 - p) ^ (n - k) =
      ∑ u : {u : Fin r → Fin n // Antitone u},
        (1 - p) ^ ((u.1 ⟨0, hr⟩ : ℕ) - (u.1 ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ : ℕ)) *
          ((1 - p + z * p) ^ ((u.1 ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ : ℕ) + 1) -
            (1 - p) ^ ((u.1 ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ : ℕ) + 1)) /
          ∏ i : Fin r, ((u.1 i : ℕ) + 1 : ℝ) := by
  have heval := congrArg (Polynomial.eval z) (genchevLhsPoly_eq_genchevRhsPoly r n hr p)
  simp only [genchevLhsPoly, genchevRhsPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X] at heval
  calc (∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * (∑ j ∈ Finset.Icc 1 k, z ^ j / (j : ℝ) ^ r) *
            p ^ k * (1 - p) ^ (n - k))
      = ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) *
            ∑ j ∈ Finset.Icc 1 k, 1 / (j : ℝ) ^ r * z ^ j := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
    _ = ∑ u : {u : Fin r → Fin n // Antitone u},
          (1 - p) ^ ((u.1 ⟨0, hr⟩ : ℕ) - (u.1 ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ : ℕ)) /
              (∏ i : Fin r, ((u.1 i : ℕ) + 1 : ℝ)) *
            ((1 - p + p * z) ^ ((u.1 ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ : ℕ) + 1) -
              (1 - p) ^ ((u.1 ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ : ℕ) + 1)) := heval
    _ = ∑ u : {u : Fin r → Fin n // Antitone u},
          (1 - p) ^ ((u.1 ⟨0, hr⟩ : ℕ) - (u.1 ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ : ℕ)) *
            ((1 - p + z * p) ^ ((u.1 ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ : ℕ) + 1) -
              (1 - p) ^ ((u.1 ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ : ℕ) + 1)) /
            ∏ i : Fin r, ((u.1 i : ℕ) + 1 : ℝ) := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        ring

/-- Genčev's generalization of Mneimneh's summation formula for all $p, z \in \mathbb{R}$ with
$p \ne 1$, $n \in \mathbb{N}$, and $r \ge 1$:
$\sum_{k=0}^n \binom{n}{k} \left(\sum_{j=1}^k \frac{z^j}{j^r}\right) p^k (1 - p)^{n - k} =
\sum_{n \ge n_1 \ge \cdots \ge n_r \ge 1}
  \frac{(1 - p)^{n_1} \left(\left(1 + \frac{z p}{1 - p}\right)^{n_r} - 1\right)}
    {n_1 \cdots n_r}$. -/
theorem genchev_mneimneh_identity (p z : ℝ) (hp : p ≠ 1) (n : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (∑ j ∈ Finset.Icc 1 k, z ^ j / (j : ℝ) ^ r) *
          p ^ k * (1 - p) ^ (n - k) =
      ∑ u : {u : Fin r → Fin n // Antitone u},
        (1 - p) ^ ((u.1 ⟨0, hr⟩ : ℕ) + 1) *
          ((1 + z * p / (1 - p)) ^ ((u.1 ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ : ℕ) + 1) - 1) /
          ∏ i : Fin r, ((u.1 i : ℕ) + 1 : ℝ) := by
  rw [genchev_mneimneh_identity_poly p z n hr]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr hp.symm
  let n₁ : ℕ := (u.1 ⟨0, hr⟩ : ℕ)
  let nr : ℕ := (u.1 ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ : ℕ)
  have hle : nr ≤ n₁ := u.2 (Fin.mk_le_mk.mpr (Nat.zero_le _))
  have hpow : (1 - p) ^ (n₁ + 1) = (1 - p) ^ (n₁ - nr) * (1 - p) ^ (nr + 1) := by
    rw [← pow_add, show n₁ - nr + (nr + 1) = n₁ + 1 by omega]
  have hmul :
      (1 - p) ^ (nr + 1) * ((1 + z * p / (1 - p)) ^ (nr + 1) - 1) =
        (1 - p + z * p) ^ (nr + 1) - (1 - p) ^ (nr + 1) := by
    rw [mul_sub, mul_one, ← mul_pow, mul_add, mul_one, mul_div_cancel₀ _ h1p]
  change (1 - p) ^ (n₁ - nr) * ((1 - p + z * p) ^ (nr + 1) - (1 - p) ^ (nr + 1)) /
      (∏ i : Fin r, ((u.1 i : ℕ) + 1 : ℝ)) =
    (1 - p) ^ (n₁ + 1) * ((1 + z * p / (1 - p)) ^ (nr + 1) - 1) /
      (∏ i : Fin r, ((u.1 i : ℕ) + 1 : ℝ))
  rw [hpow, mul_assoc, hmul]

end Genchev

end Papers.arxiv_2403_04107

end
