module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jamshid Saeidian, Bahareh Nouri, "A new
   Representation of $\alpha$-Bernstein Operators", arXiv:2407.16175 (v1),
   https://arxiv.org/abs/2407.16175v1. Original paper copyright (c) 2024 Jamshid Saeidian,
   Bahareh Nouri, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2407_16175.RecursiveBasis

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Moments, Voronovskaja Asymptotics, and Grüss–Voronovskaja Theorem for $\alpha$-Bernstein Operators

Formalization of Section 4 of Saeidian and Nouri (`arXiv:2407.16175v1`), establishing the
higher-order monomial recurrence for $\mathcal{B}_n^\alpha(t^{j+1}; z)$ (with a concrete
counterexample at $n = 2$ showing the recurrence starts at $n = 3$), deriving the exact zeroth,
first, and second moments and central moments of $\mathcal{B}_n^\alpha$ from the recursive
representation, proving Korovkin uniform convergence and Voronovskaja's asymptotic formula on
$C([0, 1], \mathbb{R})$ for $\alpha \in [0, 1]$, and proving the Grüss–Voronovskaja theorem on
$C^2([0, 1])$.

## Main declarations
- `alphaBernsteinOperator_pow_succ_recurrence`,
  `alphaBernsteinOperator_pow_succ_recurrence_two_counterexample`.
- `alphaBernsteinOperator_one`, `alphaBernsteinOperator_id`, `alphaBernsteinOperator_sq`.
- `alphaBernsteinPosLinearMap_id`, `alphaBernsteinPosLinearMap_sq`,
  `alphaBernsteinPosLinearMap_centralMoment_one`, `alphaBernsteinPosLinearMap_centralMoment_two`,
  `tendsto_mul_alphaBernsteinPosLinearMap_centralMoment_two`,
  `alphaBernsteinPosLinearMap_centralMoment_four_le`,
  `tendsto_mul_alphaBernsteinPosLinearMap_centralMoment_four`.
- `tendsto_alphaBernsteinPosLinearMap`, `tendsto_alphaBernsteinPosLinearMap_voronovskaya`,
  `tendsto_alphaBernsteinPosLinearMap_voronovskaya_of_hasDerivWithinAt`.
- `tendsto_alphaBernstein_gruss_voronovskaya`,
  `exists_nontrivial_alphaBernstein_gruss_voronovskaya_witness`.

## Source correspondence
- `EtaBasis19112023.tex` (`arXiv:2407.16175v1`):
  Section 4, Theorem 3 (monomial recurrence), Theorem 4 (Grüss–Voronovskaja theorem on
  $C^2([0, 1])$).

## Formalization Notes
- Theorem 3 in `arXiv:2407.16175v1` states the recurrence for all $n \in \mathbb{N}$, whereas
  the recursive relation $F_{n,i}(z) = (1 - z) F_{n-1,i}(z) + z F_{n-1,i-1}(z)$ begins at
  $n = 3$; at $n = 2$, $j = 1$, $\alpha = 1/2$, $z = 1/2$, the left-hand side is $7/16$ while
  the right-hand side is $3/8$ (`alphaBernsteinOperator_pow_succ_recurrence_two_counterexample`).
-/

public section

namespace Papers.arxiv_2407_16175

open Filter Set Polynomial
open scoped Topology unitInterval

noncomputable section

section MomentRecurrence

/-- **Theorem 3** (Higher-order monomial recurrence for $\alpha$-Bernstein operators): for every
`j : ℕ` and `n ≥ 3` over a characteristic-zero field `F`, $\mathcal{B}_n^\alpha(t^{j+1}; z)$
expresses in terms of $\mathcal{B}_{n-1}^\alpha(t^{j+1-k}; z)$ for `0 ≤ k ≤ j + 1`. -/
theorem alphaBernsteinOperator_pow_succ_recurrence {F : Type*} [Field F] [CharZero F]
    (α : F) (j : ℕ) {n : ℕ} (hn : 3 ≤ n) (z : F) :
    alphaBernsteinOperator α n (fun t ↦ t ^ (j + 1)) z =
      (1 - 1 / (n : F)) ^ (j + 1) *
        ((1 - z) * alphaBernsteinOperator α (n - 1) (fun t ↦ t ^ (j + 1)) z +
          z * ∑ k ∈ Finset.range (j + 2),
            ((j + 1).choose k : F) * (1 / ((n - 1 : ℕ) : F) ^ k) *
              alphaBernsteinOperator α (n - 1) (fun t ↦ t ^ (j + 1 - k)) z) := by
  rcases n with _ | _ | _ | m
  · omega
  · omega
  · omega
  · clear hn
    have hm3_ne : ((m + 3 : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hm2_ne : ((m + 2 : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsub1 : m + 3 - 1 = m + 2 := by omega
    rw [hsub1]
    conv_lhs =>
      rw [alphaBernsteinOperator_of_ne_zero α (by omega : m + 3 ≠ 0)]
      simp only [← alphaRecBasis_eq_alphaBernstein_eval α (by omega : 2 ≤ m + 3)]
    rw [Finset.sum_range_succ']
    have hzero_term :
        alphaRecBasis α (m + 3) 0 z * (((0 : ℕ) : F) / ((m + 3 : ℕ) : F)) ^ (j + 1) = 0 := by
      simp
    rw [hzero_term, add_zero]
    have hsplit_sum :
        (∑ i ∈ Finset.range (m + 3),
          alphaRecBasis α (m + 3) (i + 1) z * (((i + 1 : ℕ) : F) / ((m + 3 : ℕ) : F)) ^ (j + 1)) =
        (∑ i ∈ Finset.range (m + 3),
          (1 - z) * alphaRecBasis α (m + 2) (i + 1) z *
            (((i + 1 : ℕ) : F) / ((m + 3 : ℕ) : F)) ^ (j + 1)) +
        ∑ i ∈ Finset.range (m + 3),
          z * alphaRecBasis α (m + 2) i z *
            (((i + 1 : ℕ) : F) / ((m + 3 : ℕ) : F)) ^ (j + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [alphaRecBasis_add_three_succ]
      ring
    rw [hsplit_sum]
    have hratio : 1 - 1 / ((m + 3 : ℕ) : F) = ((m + 2 : ℕ) : F) / ((m + 3 : ℕ) : F) := by
      rw [one_sub_div hm3_ne]
      congr 1
      push_cast
      ring
    have hscale : ∀ x : F,
        (x / ((m + 3 : ℕ) : F)) ^ (j + 1) =
          (1 - 1 / ((m + 3 : ℕ) : F)) ^ (j + 1) * (x / ((m + 2 : ℕ) : F)) ^ (j + 1) := by
      intro x
      rw [hratio, ← mul_pow]
      congr 1
      field_simp
    have hfirst :
        (∑ i ∈ Finset.range (m + 3),
          (1 - z) * alphaRecBasis α (m + 2) (i + 1) z *
            (((i + 1 : ℕ) : F) / ((m + 3 : ℕ) : F)) ^ (j + 1)) =
        (1 - 1 / ((m + 3 : ℕ) : F)) ^ (j + 1) *
          ((1 - z) * alphaBernsteinOperator α (m + 2) (fun t ↦ t ^ (j + 1)) z) := by
      have hshift :
          (∑ i ∈ Finset.range (m + 3),
            (1 - z) * alphaRecBasis α (m + 2) (i + 1) z *
              (((i + 1 : ℕ) : F) / ((m + 3 : ℕ) : F)) ^ (j + 1)) =
          ∑ i ∈ Finset.range (m + 3),
            (1 - z) * alphaRecBasis α (m + 2) i z *
              ((i : F) / ((m + 3 : ℕ) : F)) ^ (j + 1) := by
        rw [Finset.sum_range_succ,
          alphaRecBasis_eq_zero_of_lt α (by omega : m + 2 < m + 3) z,
          Finset.sum_range_succ' (fun k ↦
            (1 - z) * alphaRecBasis α (m + 2) k z * ((k : F) / ((m + 3 : ℕ) : F)) ^ (j + 1))]
        simp
      rw [hshift, alphaBernsteinOperator_of_ne_zero α (by omega : m + 2 ≠ 0),
        Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← alphaRecBasis_eq_alphaBernstein_eval α (by omega : 2 ≤ m + 2), hscale]
      ring
    have hsecond :
        (∑ i ∈ Finset.range (m + 3),
          z * alphaRecBasis α (m + 2) i z *
            (((i + 1 : ℕ) : F) / ((m + 3 : ℕ) : F)) ^ (j + 1)) =
        (1 - 1 / ((m + 3 : ℕ) : F)) ^ (j + 1) *
          (z * ∑ k ∈ Finset.range (j + 2),
            ((j + 1).choose k : F) * (1 / ((m + 2 : ℕ) : F) ^ k) *
              alphaBernsteinOperator α (m + 2) (fun t ↦ t ^ (j + 1 - k)) z) := by
      have hbinom : ∀ i : ℕ,
          (((i + 1 : ℕ) : F) / ((m + 2 : ℕ) : F)) ^ (j + 1) =
            ∑ k ∈ Finset.range (j + 2),
              ((j + 1).choose k : F) * (1 / ((m + 2 : ℕ) : F) ^ k) *
                ((i : F) / ((m + 2 : ℕ) : F)) ^ (j + 1 - k) := by
        intro i
        have hi1 : (((i + 1 : ℕ) : F)) = 1 + (i : F) := by push_cast; ring
        rw [hi1, div_pow, add_pow, div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_le : k ≤ j + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hpow_split :
            ((m + 2 : ℕ) : F) ^ (j + 1) =
              ((m + 2 : ℕ) : F) ^ (j + 1 - k) * ((m + 2 : ℕ) : F) ^ k := by
          rw [← pow_add, Nat.sub_add_cancel hk_le]
        rw [hpow_split, one_pow, one_mul, div_pow, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
        ring
      calc
        (∑ i ∈ Finset.range (m + 3),
          z * alphaRecBasis α (m + 2) i z *
            (((i + 1 : ℕ) : F) / ((m + 3 : ℕ) : F)) ^ (j + 1)) =
        ∑ i ∈ Finset.range (m + 3),
          (1 - 1 / ((m + 3 : ℕ) : F)) ^ (j + 1) * z * alphaRecBasis α (m + 2) i z *
            ∑ k ∈ Finset.range (j + 2),
              ((j + 1).choose k : F) * (1 / ((m + 2 : ℕ) : F) ^ k) *
                ((i : F) / ((m + 2 : ℕ) : F)) ^ (j + 1 - k) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hscale, hbinom]
          ring
        _ = (1 - 1 / ((m + 3 : ℕ) : F)) ^ (j + 1) *
          (z * ∑ k ∈ Finset.range (j + 2),
            ((j + 1).choose k : F) * (1 / ((m + 2 : ℕ) : F) ^ k) *
              ∑ i ∈ Finset.range (m + 3),
                alphaRecBasis α (m + 2) i z * ((i : F) / ((m + 2 : ℕ) : F)) ^ (j + 1 - k)) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
        _ = (1 - 1 / ((m + 3 : ℕ) : F)) ^ (j + 1) *
          (z * ∑ k ∈ Finset.range (j + 2),
            ((j + 1).choose k : F) * (1 / ((m + 2 : ℕ) : F) ^ k) *
              alphaBernsteinOperator α (m + 2) (fun t ↦ t ^ (j + 1 - k)) z) := by
          simp only [alphaBernsteinOperator_of_ne_zero α (by omega : m + 2 ≠ 0),
            ← alphaRecBasis_eq_alphaBernstein_eval α (by omega : 2 ≤ m + 2)]
    rw [hfirst, hsecond]
    ring

/-- Counterexample showing that Theorem 3 requires `3 ≤ n`: at `n = 2`, `j = 1`, `α = 1 / 2`,
and `z = 1 / 2`, the left-hand side equals `7 / 16` whereas the right-hand side equals `3 / 8`. -/
theorem alphaBernsteinOperator_pow_succ_recurrence_two_counterexample :
    let α : ℝ := 1 / 2
    let z : ℝ := 1 / 2
    alphaBernsteinOperator α 2 (fun t ↦ t ^ 2) z = 7 / 16 ∧
      (1 - 1 / (2 : ℝ)) ^ 2 *
        ((1 - z) * alphaBernsteinOperator α (2 - 1) (fun t ↦ t ^ 2) z +
          z * ∑ k ∈ Finset.range 3,
            ((2 : ℕ).choose k : ℝ) * (1 / ((2 - 1 : ℕ) : ℝ) ^ k) *
              alphaBernsteinOperator α (2 - 1) (fun t ↦ t ^ (2 - k)) z) = 3 / 8 ∧
      alphaBernsteinOperator α 2 (fun t ↦ t ^ 2) z ≠
        (1 - 1 / (2 : ℝ)) ^ 2 *
          ((1 - z) * alphaBernsteinOperator α (2 - 1) (fun t ↦ t ^ 2) z +
            z * ∑ k ∈ Finset.range 3,
              ((2 : ℕ).choose k : ℝ) * (1 / ((2 - 1 : ℕ) : ℝ) ^ k) *
                alphaBernsteinOperator α (2 - 1) (fun t ↦ t ^ (2 - k)) z) := by
  dsimp only
  have hlhs : alphaBernsteinOperator (1 / 2 : ℝ) 2 (fun t ↦ t ^ 2) (1 / 2) = 7 / 16 := by
    simp [alphaBernsteinOperator_def, Finset.sum_range_succ, alphaBernstein_two_add_inner]
    norm_num
  have hrhs :
      (1 - 1 / (2 : ℝ)) ^ 2 *
        ((1 - (1 / 2 : ℝ)) * alphaBernsteinOperator (1 / 2 : ℝ) (2 - 1) (fun t ↦ t ^ 2) (1 / 2) +
          (1 / 2 : ℝ) * ∑ k ∈ Finset.range 3,
            ((2 : ℕ).choose k : ℝ) * (1 / ((2 - 1 : ℕ) : ℝ) ^ k) *
              alphaBernsteinOperator (1 / 2 : ℝ) (2 - 1) (fun t ↦ t ^ (2 - k)) (1 / 2)) =
        3 / 8 := by
    simp [alphaBernsteinOperator_def, Finset.sum_range_succ, Nat.choose]
    norm_num
  refine ⟨hlhs, hrhs, ?_⟩
  rw [hlhs, hrhs]
  norm_num

end MomentRecurrence

section ExactAndCentralMoments

private lemma bernsteinPolynomial_sum_sq_eval (R : Type*) [CommRing R] (m : ℕ) (z : R) :
    ∑ j ∈ Finset.range (m + 1), (j : R) ^ 2 * (bernsteinPolynomial R m j).eval z =
      (m : R) * ((m : R) - 1) * z ^ 2 + (m : R) * z := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
      add_zero]
    have hterm : ∀ i ∈ Finset.range (k + 1),
        (((i + 1 : ℕ) : R)) ^ 2 * (bernsteinPolynomial R (k + 1) (i + 1)).eval z =
          ((k + 1 : ℕ) : R) * z * (((i : R) + 1) * (bernsteinPolynomial R k i).eval z) := by
      intro i hi
      have hch : (((k + 1).choose (i + 1) : ℕ) : R) * ((i + 1 : ℕ) : R) =
          ((k + 1 : ℕ) : R) * (k.choose i : R) := by
        norm_cast
        exact congr_arg Nat.cast (Nat.add_one_mul_choose_eq k i).symm
      have hsub : k + 1 - (i + 1) = k - i := Nat.succ_sub_succ k i
      simp only [bernsteinPolynomial, eval_mul, eval_natCast, eval_pow, eval_X, eval_sub,
        eval_one, hsub]
      rw [show z ^ (i + 1) = z * z ^ i by rw [pow_succ']]
      calc
        (((i + 1 : ℕ) : R)) ^ 2 *
            ((((k + 1).choose (i + 1) : ℕ) : R) * (z * z ^ i) * (1 - z) ^ (k - i)) =
          ((((k + 1).choose (i + 1) : ℕ) : R) * ((i + 1 : ℕ) : R)) *
            (((i + 1 : ℕ) : R) * z * z ^ i * (1 - z) ^ (k - i)) := by ring
        _ = ((k + 1 : ℕ) : R) * z * (((i : R) + 1) *
            ((k.choose i : R) * z ^ i * (1 - z) ^ (k - i))) := by
          rw [hch]
          push_cast
          ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hsum1 :
        ∑ i ∈ Finset.range (k + 1), (i : R) * (bernsteinPolynomial R k i).eval z =
          (k : R) * z := by
      have h1 := congr_arg (Polynomial.eval z) (bernsteinPolynomial.sum_smul R k)
      simpa [Polynomial.eval_finsetSum, nsmul_eq_mul] using h1
    have hsum0 :
        ∑ i ∈ Finset.range (k + 1), (bernsteinPolynomial R k i).eval z = 1 := by
      have h0 := congr_arg (Polynomial.eval z) (bernsteinPolynomial.sum R k)
      simpa [Polynomial.eval_finsetSum] using h0
    have hlin :
        ∑ i ∈ Finset.range (k + 1), ((i : R) + 1) * (bernsteinPolynomial R k i).eval z =
          (k : R) * z + 1 := by
      simp_rw [add_mul, one_mul]
      rw [Finset.sum_add_distrib, hsum1, hsum0]
    rw [hlin]
    push_cast
    ring

private lemma alphaBernsteinOperator_eq_double_sum {F : Type*} [Field F]
    (α : F) {n : ℕ} (hn : 2 ≤ n) (f : F → F) (z : F) :
    alphaBernsteinOperator α n f z =
      ∑ j ∈ Finset.range (n - 2 + 1),
        (bernsteinPolynomial F (n - 2) j).eval z *
          (alphaStartingBasis α 0 z * f ((j : F) / (n : F)) +
           alphaStartingBasis α 1 z * f (((j + 1 : ℕ) : F) / (n : F)) +
           alphaStartingBasis α 2 z * f (((j + 2 : ℕ) : F) / (n : F))) := by
  rw [alphaBernsteinOperator_of_ne_zero α (by omega : n ≠ 0)]
  have hrew :
      (∑ i ∈ Finset.range (n + 1),
        (alphaBernstein α n i).eval z * f ((i : F) / (n : F))) =
      ∑ i ∈ Finset.range (n + 1),
        ∑ j ∈ Finset.range (n - 2 + 1),
          (if j ≤ i then
            (bernsteinPolynomial F (n - 2) j).eval z *
              (alphaStartingBasis α (i - j) z * f ((i : F) / (n : F)))
           else 0) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [← alphaRecBasis_eq_alphaBernstein_eval α hn,
      alphaRecBasis_eq_sum_bernstein α hn hi_le z, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  rw [hrew, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ n - 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hpull :
      (∑ i ∈ Finset.range (n + 1),
        if j ≤ i then
          (bernsteinPolynomial F (n - 2) j).eval z *
            (alphaStartingBasis α (i - j) z * f ((i : F) / (n : F)))
        else 0) =
      (bernsteinPolynomial F (n - 2) j).eval z *
        ∑ i ∈ Finset.range (n + 1),
          if j ≤ i then alphaStartingBasis α (i - j) z * f ((i : F) / (n : F)) else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> ring
  rw [hpull]
  congr 1
  have hsplit :
      (∑ i ∈ Finset.range (n + 1),
        if j ≤ i then alphaStartingBasis α (i - j) z * f ((i : F) / (n : F)) else 0) =
      ∑ i ∈ Finset.range (j + 3),
        if j ≤ i then alphaStartingBasis α (i - j) z * f ((i : F) / (n : F)) else 0 := by
    symm
    apply Finset.sum_subset (Finset.range_mono (by omega : j + 3 ≤ n + 1))
    intro i _ hi_not
    rw [Finset.mem_range] at hi_not
    split_ifs with hji
    · have hgt : i - j = (i - j - 3) + 3 := by omega
      rw [hgt, alphaStartingBasis_add_three, zero_mul]
    · rfl
  rw [hsplit, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
  have hprefix :
      (∑ i ∈ Finset.range j,
        if j ≤ i then alphaStartingBasis α (i - j) z * f ((i : F) / (n : F)) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hij : ¬ j ≤ i := not_le.mpr (Finset.mem_range.mp hi)
    simp [hij]
  rw [hprefix, zero_add]
  have hj0 : j ≤ j := le_rfl
  have hj1 : j ≤ j + 1 := Nat.le_succ j
  have hj2 : j ≤ j + 2 := by omega
  simp only [hj0, hj1, hj2, ↓reduceIte, Nat.sub_self, Nat.add_sub_cancel_left]

/-- Zeroth moment: $\mathcal{B}_n^\alpha(1; z) = 1$ for every `n : ℕ` and `α, z : F`. -/
theorem alphaBernsteinOperator_one {F : Type*} [Field F] (α : F) (n : ℕ) (z : F) :
    alphaBernsteinOperator α n (fun _ ↦ 1) z = 1 := by
  rcases n with _ | _ | m
  · simp
  · simp [alphaBernsteinOperator_def, Finset.sum_range_succ]
  · rw [alphaBernsteinOperator_of_ne_zero α (by omega)]
    simp only [mul_one, ← alphaRecBasis_eq_alphaBernstein_eval α (by omega : 2 ≤ m + 2)]
    exact alphaRecBasis_sum_eq_one α (by omega) z

/-- First moment: $\mathcal{B}_n^\alpha(t; z) = z$ for every `n ≥ 1` over a characteristic-zero
field `F`. -/
theorem alphaBernsteinOperator_id {F : Type*} [Field F] [CharZero F]
    (α : F) {n : ℕ} (hn : 1 ≤ n) (z : F) :
    alphaBernsteinOperator α n id z = z := by
  rcases n with _ | _ | m
  · omega
  · simp [alphaBernsteinOperator_def, Finset.sum_range_succ]
  · have hn2 : 2 ≤ m + 2 := by omega
    have hne : ((m + 2 : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [alphaBernsteinOperator_eq_double_sum α hn2]
    have hsub : m + 2 - 2 = m := by omega
    rw [hsub]
    have hinner : ∀ j : ℕ,
        alphaStartingBasis α 0 z * id ((j : F) / ((m + 2 : ℕ) : F)) +
          alphaStartingBasis α 1 z * id (((j + 1 : ℕ) : F) / ((m + 2 : ℕ) : F)) +
          alphaStartingBasis α 2 z * id (((j + 2 : ℕ) : F) / ((m + 2 : ℕ) : F)) =
          ((j : F) + 2 * z) / ((m + 2 : ℕ) : F) := by
      intro j
      simp only [id_eq, alphaStartingBasis_zero, alphaStartingBasis_one, alphaStartingBasis_two]
      push_cast
      field_simp
      ring
    simp_rw [hinner, div_eq_mul_inv, ← mul_assoc]
    rw [← Finset.sum_mul]
    have hsum1 :
        ∑ j ∈ Finset.range (m + 1), (bernsteinPolynomial F m j).eval z * (j : F) =
          (m : F) * z := by
      have h1 := congr_arg (Polynomial.eval z) (bernsteinPolynomial.sum_smul F m)
      simpa [Polynomial.eval_finsetSum, nsmul_eq_mul, mul_comm] using h1
    have hsum0 :
        ∑ j ∈ Finset.range (m + 1), (bernsteinPolynomial F m j).eval z = 1 := by
      have h0 := congr_arg (Polynomial.eval z) (bernsteinPolynomial.sum F m)
      simpa [Polynomial.eval_finsetSum] using h0
    have hnum :
        ∑ j ∈ Finset.range (m + 1), (bernsteinPolynomial F m j).eval z * ((j : F) + 2 * z) =
          ((m + 2 : ℕ) : F) * z := by
      simp_rw [mul_add, ← mul_assoc]
      rw [Finset.sum_add_distrib, hsum1, ← Finset.sum_mul, ← Finset.sum_mul, hsum0]
      push_cast
      ring
    rw [hnum, mul_right_comm, mul_inv_cancel₀ hne, one_mul]

/-- Second moment: $\mathcal{B}_n^\alpha(t^2; z) = z^2 + \frac{n + 2 - 2\alpha}{n^2} z(1 - z)$
for every `n ≥ 2` over a characteristic-zero field `F`. -/
theorem alphaBernsteinOperator_sq {F : Type*} [Field F] [CharZero F]
    (α : F) {n : ℕ} (hn : 2 ≤ n) (z : F) :
    alphaBernsteinOperator α n (fun t ↦ t ^ 2) z =
      z ^ 2 + ((n : F) + 2 - 2 * α) / (n : F) ^ 2 * z * (1 - z) := by
  rcases n with _ | _ | m
  · omega
  · omega
  · clear hn
    have hne : ((m + 2 : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [alphaBernsteinOperator_eq_double_sum α (by omega : 2 ≤ m + 2)]
    have hsub : m + 2 - 2 = m := by omega
    rw [hsub]
    have hinner : ∀ j : ℕ,
        alphaStartingBasis α 0 z * ((j : F) / ((m + 2 : ℕ) : F)) ^ 2 +
          alphaStartingBasis α 1 z * (((j + 1 : ℕ) : F) / ((m + 2 : ℕ) : F)) ^ 2 +
          alphaStartingBasis α 2 z * (((j + 2 : ℕ) : F) / ((m + 2 : ℕ) : F)) ^ 2 =
          ((j : F) ^ 2 + 4 * z * (j : F) + (4 * z + 2 * α * (z ^ 2 - z))) /
            ((m + 2 : ℕ) : F) ^ 2 := by
      intro j
      simp only [alphaStartingBasis_zero, alphaStartingBasis_one, alphaStartingBasis_two]
      push_cast
      field_simp
      ring
    simp_rw [hinner, div_eq_mul_inv, ← mul_assoc]
    rw [← Finset.sum_mul]
    have hsum2 :
        ∑ j ∈ Finset.range (m + 1), (bernsteinPolynomial F m j).eval z * (j : F) ^ 2 =
          (m : F) * ((m : F) - 1) * z ^ 2 + (m : F) * z := by
      simpa [mul_comm] using bernsteinPolynomial_sum_sq_eval F m z
    have hsum1 :
        ∑ j ∈ Finset.range (m + 1), (bernsteinPolynomial F m j).eval z * (j : F) =
          (m : F) * z := by
      have h1 := congr_arg (Polynomial.eval z) (bernsteinPolynomial.sum_smul F m)
      simpa [Polynomial.eval_finsetSum, nsmul_eq_mul, mul_comm] using h1
    have hsum0 :
        ∑ j ∈ Finset.range (m + 1), (bernsteinPolynomial F m j).eval z = 1 := by
      have h0 := congr_arg (Polynomial.eval z) (bernsteinPolynomial.sum F m)
      simpa [Polynomial.eval_finsetSum] using h0
    have hnum :
        ∑ j ∈ Finset.range (m + 1),
          (bernsteinPolynomial F m j).eval z *
            ((j : F) ^ 2 + 4 * z * (j : F) + (4 * z + 2 * α * (z ^ 2 - z))) =
          ((m + 2 : ℕ) : F) ^ 2 * z ^ 2 +
            (((m + 2 : ℕ) : F) + 2 - 2 * α) * z * (1 - z) := by
      have hsplit :
          (∑ j ∈ Finset.range (m + 1),
            (bernsteinPolynomial F m j).eval z *
              ((j : F) ^ 2 + 4 * z * (j : F) + (4 * z + 2 * α * (z ^ 2 - z)))) =
          (∑ j ∈ Finset.range (m + 1), (bernsteinPolynomial F m j).eval z * (j : F) ^ 2) +
            4 * z * (∑ j ∈ Finset.range (m + 1), (bernsteinPolynomial F m j).eval z * (j : F)) +
            (4 * z + 2 * α * (z ^ 2 - z)) *
              (∑ j ∈ Finset.range (m + 1), (bernsteinPolynomial F m j).eval z) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [hsplit, hsum2, hsum1, hsum0]
      push_cast
      ring
    rw [hnum, ← div_eq_mul_inv]
    field_simp

private lemma alphaBernsteinPosLinearMap_eq_operator {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (n : ℕ) (f : C(unitInterval, ℝ)) (g : ℝ → ℝ) (hfg : ∀ t : unitInterval, f t = g t)
    (x : unitInterval) :
    alphaBernsteinPosLinearMap hα0 hα1 n f x = alphaBernsteinOperator α n g (x : ℝ) := by
  rw [alphaBernsteinPosLinearMap_apply]
  rcases n with _ | m
  · simp [alphaBernsteinOperator_def, hfg]
  · rw [alphaBernsteinOperator_of_ne_zero α (Nat.succ_ne_zero m)]
    let term : ℕ → ℝ := fun k ↦ (alphaBernstein α (m + 1) k).eval (x : ℝ) * g ((k : ℝ) / (m + 1))
    have hsum :
        (∑ k : Fin (m + 2), alphaBernsteinContinuous α (m + 1) k x * f (bernstein.z k)) =
          ∑ k ∈ Finset.range (m + 2), term k := by
      rw [← Fin.sum_univ_eq_sum_range term]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [alphaBernsteinContinuous_apply, hfg (bernstein.z k)]
      simp [term, bernstein.z]
    simpa [term] using hsum

/-- Pointwise reproduction of the linear monomial by `alphaBernsteinPosLinearMap` for `1 ≤ n`. -/
theorem alphaBernsteinPosLinearMap_id {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {n : ℕ} (hn : 1 ≤ n) (x : unitInterval) :
    alphaBernsteinPosLinearMap hα0 hα1 n (ContinuousMap.restrict unitInterval (.id ℝ)) x =
      (x : ℝ) := by
  rw [alphaBernsteinPosLinearMap_eq_operator hα0 hα1 n _ id (fun _ ↦ rfl) x]
  exact alphaBernsteinOperator_id α hn (x : ℝ)

/-- Pointwise evaluation of `alphaBernsteinPosLinearMap` on the quadratic monomial for `2 ≤ n`. -/
theorem alphaBernsteinPosLinearMap_sq {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {n : ℕ} (hn : 2 ≤ n) (x : unitInterval) :
    alphaBernsteinPosLinearMap hα0 hα1 n (ContinuousMap.restrict unitInterval (.id ℝ) ^ 2) x =
      (x : ℝ) ^ 2 + ((n : ℝ) + 2 - 2 * α) / (n : ℝ) ^ 2 * (x : ℝ) * (1 - x) := by
  rw [alphaBernsteinPosLinearMap_eq_operator hα0 hα1 n _ (fun t ↦ t ^ 2) (fun _ ↦ rfl) x]
  exact alphaBernsteinOperator_sq α hn (x : ℝ)

/-- First central moment of `alphaBernsteinPosLinearMap hα0 hα1 n` vanishes for `1 ≤ n`. -/
@[simp, grind =]
theorem alphaBernsteinPosLinearMap_centralMoment_one {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {n : ℕ} (hn : 1 ≤ n) (x : unitInterval) :
    (alphaBernsteinPosLinearMap hα0 hα1 n).centralMoment 1 x = 0 := by
  rw [PositiveLinearMap.centralMoment_one, alphaBernsteinPosLinearMap_id hα0 hα1 hn x,
    alphaBernsteinPosLinearMap_one]
  simp

/-- Exact second central moment of `alphaBernsteinPosLinearMap hα0 hα1 n` for `2 ≤ n`. -/
@[simp, grind =]
theorem alphaBernsteinPosLinearMap_centralMoment_two {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {n : ℕ} (hn : 2 ≤ n) (x : unitInterval) :
    (alphaBernsteinPosLinearMap hα0 hα1 n).centralMoment 2 x =
      ((n : ℝ) + 2 - 2 * α) / (n : ℝ) ^ 2 * (x : ℝ) * (1 - x) := by
  rw [PositiveLinearMap.centralMoment_two, alphaBernsteinPosLinearMap_sq hα0 hα1 hn x,
    alphaBernsteinPosLinearMap_id hα0 hα1 (by omega) x, alphaBernsteinPosLinearMap_one]
  simp only [ContinuousMap.one_apply]
  ring

/-- Second-moment Voronovskaja limit: `n * μ_{2, B_n^α}(x) → x (1 - x)` as `n → ∞`. -/
theorem tendsto_mul_alphaBernsteinPosLinearMap_centralMoment_two
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (x : unitInterval) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (alphaBernsteinPosLinearMap hα0 hα1 n).centralMoment 2 x)
      atTop (𝓝 ((x : ℝ) * (1 - x))) := by
  let c : ℝ := (x : ℝ) * (1 - x)
  have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ ↦ (1 + (2 - 2 * α) * (n : ℝ)⁻¹) * c) atTop (𝓝 c) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add (hinv.const_mul (2 - 2 * α))).mul_const c
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [alphaBernsteinPosLinearMap_centralMoment_two hα0 hα1 hn x]
  dsimp [c]
  field_simp
  ring

private lemma pow_four_add_le (a b : ℝ) : (a + b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := by
  have h1 : 0 ≤ (a - b) ^ 2 * (7 * a ^ 2 + 10 * a * b + 7 * b ^ 2) := by
    have hq : 7 * a ^ 2 + 10 * a * b + 7 * b ^ 2 = 5 * (a + b) ^ 2 + 2 * a ^ 2 + 2 * b ^ 2 := by
      ring
    rw [hq]
    positivity
  linarith [show 8 * (a ^ 4 + b ^ 4) - (a + b) ^ 4 =
    (a - b) ^ 2 * (7 * a ^ 2 + 10 * a * b + 7 * b ^ 2) by ring]

/-- Fourth central moment domination via Lemma 2: for `3 ≤ n`, `μ_{4, B_n^α}(x)` is bounded by
`8 * μ_{4, B_{n-2}}(x) + 128 / n^4`. -/
theorem alphaBernsteinPosLinearMap_centralMoment_four_le {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {n : ℕ} (hn : 3 ≤ n) (x : unitInterval) :
    (alphaBernsteinPosLinearMap hα0 hα1 n).centralMoment 4 x ≤
      8 * (bernsteinPosLinearMap (n - 2)).centralMoment 4 x + 128 / (n : ℝ) ^ 4 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hm_ne : ((n - 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_eq : (n : ℝ) = ((n - 2 : ℕ) : ℝ) + 2 := by
    have : n = (n - 2) + 2 := by omega
    conv_lhs => rw [this]
    push_cast
    ring
  rw [PositiveLinearMap.centralMoment_def,
    alphaBernsteinPosLinearMap_eq_operator hα0 hα1 n _ (fun t ↦ (t - (x : ℝ)) ^ 4)
      (fun t ↦ by simp) x,
    alphaBernsteinOperator_eq_double_sum α (by omega : 2 ≤ n)]
  have hstart_nonneg : ∀ r : ℕ, 0 ≤ alphaStartingBasis α r (x : ℝ) := by
    intro r
    simpa [alphaRecBasis_two] using alphaRecBasis_nonneg hα0 hα1 x.2.1 x.2.2 (by omega : 2 ≤ 2) r
  have hstart_sum :
      alphaStartingBasis α 0 (x : ℝ) + alphaStartingBasis α 1 (x : ℝ) +
        alphaStartingBasis α 2 (x : ℝ) = 1 := by
    simpa [Finset.sum_range_succ, alphaRecBasis_two] using
      alphaRecBasis_sum_eq_one α (by omega : 2 ≤ 2) (x : ℝ)
  have hr_bound : ∀ (j r : ℕ), r ≤ 2 →
      (((j + r : ℕ) : ℝ) / (n : ℝ) - (x : ℝ)) ^ 4 ≤
        8 * ((j : ℝ) / ((n - 2 : ℕ) : ℝ) - (x : ℝ)) ^ 4 + 128 / (n : ℝ) ^ 4 := by
    intro j r hr
    let a : ℝ := (((n - 2 : ℕ) : ℝ) / (n : ℝ)) * ((j : ℝ) / ((n - 2 : ℕ) : ℝ) - (x : ℝ))
    let b : ℝ := ((r : ℝ) - 2 * (x : ℝ)) / (n : ℝ)
    have hsplit : ((j + r : ℕ) : ℝ) / (n : ℝ) - (x : ℝ) = a + b := by
      dsimp [a, b]
      push_cast
      rw [hn_eq]
      field_simp
      ring
    have ha4 : a ^ 4 ≤ ((j : ℝ) / ((n - 2 : ℕ) : ℝ) - (x : ℝ)) ^ 4 := by
      dsimp [a]
      rw [mul_pow]
      have hratio_nonneg : 0 ≤ ((n - 2 : ℕ) : ℝ) / (n : ℝ) := by positivity
      have hratio_le_one : ((n - 2 : ℕ) : ℝ) / (n : ℝ) ≤ 1 := by
        rw [div_le_one hn_pos, hn_eq]
        linarith
      have hratio4 : (((n - 2 : ℕ) : ℝ) / (n : ℝ)) ^ 4 ≤ 1 :=
        pow_le_one₀ hratio_nonneg hratio_le_one
      calc
        (((n - 2 : ℕ) : ℝ) / (n : ℝ)) ^ 4 * ((j : ℝ) / ((n - 2 : ℕ) : ℝ) - (x : ℝ)) ^ 4 ≤
          1 * ((j : ℝ) / ((n - 2 : ℕ) : ℝ) - (x : ℝ)) ^ 4 :=
          mul_le_mul_of_nonneg_right hratio4 (by positivity)
        _ = ((j : ℝ) / ((n - 2 : ℕ) : ℝ) - (x : ℝ)) ^ 4 := one_mul _
    have hb4 : b ^ 4 ≤ 16 / (n : ℝ) ^ 4 := by
      dsimp [b]
      rw [div_pow]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hr_le : (r : ℝ) ≤ 2 := by exact_mod_cast hr
      have hx0 : 0 ≤ (x : ℝ) := x.2.1
      have hx1 : (x : ℝ) ≤ 1 := x.2.2
      have habs : |(r : ℝ) - 2 * (x : ℝ)| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      have h4 : ((r : ℝ) - 2 * (x : ℝ)) ^ 4 = |(r : ℝ) - 2 * (x : ℝ)| ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
      calc
        ((r : ℝ) - 2 * (x : ℝ)) ^ 4 = |(r : ℝ) - 2 * (x : ℝ)| ^ 4 := h4
        _ ≤ (2 : ℝ) ^ 4 := pow_le_pow_left₀ (abs_nonneg _) habs 4
        _ = 16 := by norm_num
    rw [hsplit]
    calc
      (a + b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := pow_four_add_le a b
      _ ≤ 8 * (((j : ℝ) / ((n - 2 : ℕ) : ℝ) - (x : ℝ)) ^ 4 + 16 / (n : ℝ) ^ 4) := by linarith
      _ = 8 * ((j : ℝ) / ((n - 2 : ℕ) : ℝ) - (x : ℝ)) ^ 4 + 128 / (n : ℝ) ^ 4 := by ring
  have hbern_nonneg : ∀ j ∈ Finset.range (n - 2 + 1),
      0 ≤ (bernsteinPolynomial ℝ (n - 2) j).eval (x : ℝ) := by
    intro j _
    simpa [bernstein_apply, bernsteinPolynomial] using
      bernstein_nonneg (n := n - 2) (ν := j) (x := x)
  have hbern_sum :
      ∑ j ∈ Finset.range (n - 2 + 1), (bernsteinPolynomial ℝ (n - 2) j).eval (x : ℝ) = 1 := by
    have h0 := congr_arg (Polynomial.eval (x : ℝ)) (bernsteinPolynomial.sum ℝ (n - 2))
    simpa [Polynomial.eval_finsetSum] using h0
  have hbern_m4 :
      (bernsteinPosLinearMap (n - 2)).centralMoment 4 x =
        ∑ j ∈ Finset.range (n - 2 + 1),
          (bernsteinPolynomial ℝ (n - 2) j).eval (x : ℝ) *
            ((j : ℝ) / ((n - 2 : ℕ) : ℝ) - (x : ℝ)) ^ 4 := by
    rw [PositiveLinearMap.centralMoment_def, bernsteinPosLinearMap_apply]
    let g : ℕ → ℝ := fun j ↦
      (bernsteinPolynomial ℝ (n - 2) j).eval (x : ℝ) *
        ((j : ℝ) / ((n - 2 : ℕ) : ℝ) - (x : ℝ)) ^ 4
    rw [← Fin.sum_univ_eq_sum_range g]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [g, bernstein_apply, bernsteinPolynomial, bernstein.z]
  calc
    (∑ j ∈ Finset.range (n - 2 + 1),
      (bernsteinPolynomial ℝ (n - 2) j).eval (x : ℝ) *
        (alphaStartingBasis α 0 (x : ℝ) * (((j : ℕ) : ℝ) / (n : ℝ) - (x : ℝ)) ^ 4 +
         alphaStartingBasis α 1 (x : ℝ) * (((j + 1 : ℕ) : ℝ) / (n : ℝ) - (x : ℝ)) ^ 4 +
         alphaStartingBasis α 2 (x : ℝ) * (((j + 2 : ℕ) : ℝ) / (n : ℝ) - (x : ℝ)) ^ 4)) ≤
    ∑ j ∈ Finset.range (n - 2 + 1),
      (bernsteinPolynomial ℝ (n - 2) j).eval (x : ℝ) *
        (8 * ((j : ℝ) / ((n - 2 : ℕ) : ℝ) - (x : ℝ)) ^ 4 + 128 / (n : ℝ) ^ 4) := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      refine mul_le_mul_of_nonneg_left ?_ (hbern_nonneg j hj)
      have h0 : (((j : ℕ) : ℝ) / (n : ℝ) - (x : ℝ)) ^ 4 ≤
          8 * ((j : ℝ) / ((n - 2 : ℕ) : ℝ) - (x : ℝ)) ^ 4 + 128 / (n : ℝ) ^ 4 := by
        simpa using hr_bound j 0 (by omega)
      have h1 := hr_bound j 1 (by omega)
      have h2 := hr_bound j 2 (by omega)
      have hs0 := hstart_nonneg 0
      have hs1 := hstart_nonneg 1
      have hs2 := hstart_nonneg 2
      let M : ℝ := 8 * ((j : ℝ) / ((n - 2 : ℕ) : ℝ) - (x : ℝ)) ^ 4 + 128 / (n : ℝ) ^ 4
      calc
        alphaStartingBasis α 0 (x : ℝ) * (((j : ℕ) : ℝ) / (n : ℝ) - (x : ℝ)) ^ 4 +
            alphaStartingBasis α 1 (x : ℝ) * (((j + 1 : ℕ) : ℝ) / (n : ℝ) - (x : ℝ)) ^ 4 +
            alphaStartingBasis α 2 (x : ℝ) * (((j + 2 : ℕ) : ℝ) / (n : ℝ) - (x : ℝ)) ^ 4 ≤
          alphaStartingBasis α 0 (x : ℝ) * M + alphaStartingBasis α 1 (x : ℝ) * M +
            alphaStartingBasis α 2 (x : ℝ) * M := by
          gcongr
        _ = (alphaStartingBasis α 0 (x : ℝ) + alphaStartingBasis α 1 (x : ℝ) +
            alphaStartingBasis α 2 (x : ℝ)) * M := by ring
        _ = M := by rw [hstart_sum, one_mul]
    _ = 8 * (bernsteinPosLinearMap (n - 2)).centralMoment 4 x + 128 / (n : ℝ) ^ 4 := by
      rw [hbern_m4, Finset.mul_sum]
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, hbern_sum, one_mul]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Fourth-moment localization for $\alpha$-Bernstein operators:
`n * μ_{4, B_n^α}(x) → 0` as `n → ∞`. -/
theorem tendsto_mul_alphaBernsteinPosLinearMap_centralMoment_four
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (x : unitInterval) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (alphaBernsteinPosLinearMap hα0 hα1 n).centralMoment 4 x)
      atTop (𝓝 0) := by
  have hshift :
      Tendsto (fun n : ℕ ↦ ((n - 2 : ℕ) : ℝ) * (bernsteinPosLinearMap (n - 2)).centralMoment 4 x)
        atTop (𝓝 0) :=
    (tendsto_mul_bernsteinPosLinearMap_centralMoment_four x).comp
      (tendsto_sub_atTop_nat 2)
  have hm4_zero :
      Tendsto (fun n : ℕ ↦ (bernsteinPosLinearMap (n - 2)).centralMoment 4 x) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n - 2 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp (tendsto_sub_atTop_nat 2)
    have hprod :
        Tendsto (fun n : ℕ ↦
          ((n - 2 : ℕ) : ℝ)⁻¹ *
            (((n - 2 : ℕ) : ℝ) * (bernsteinPosLinearMap (n - 2)).centralMoment 4 x))
          atTop (𝓝 (0 * 0)) := hinv.mul hshift
    rw [zero_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 3] with n hn
    have hm_ne : ((n - 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  have hupper :
      Tendsto (fun n : ℕ ↦
        8 * (((n - 2 : ℕ) : ℝ) * (bernsteinPosLinearMap (n - 2)).centralMoment 4 x +
          2 * (bernsteinPosLinearMap (n - 2)).centralMoment 4 x) +
        128 * ((n : ℝ)⁻¹) ^ 3) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hinv3 : Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹) ^ 3) atTop (𝓝 0) := by
      simpa using hinv.pow 3
    simpa using ((hshift.add (hm4_zero.const_mul 2)).const_mul 8).add (hinv3.const_mul 128)
  refine squeeze_zero'
    (Eventually.of_forall fun n ↦
      mul_nonneg (Nat.cast_nonneg n)
        ((alphaBernsteinPosLinearMap hα0 hα1 n).centralMoment_four_nonneg x))
    ?_ hupper
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_eq : (n : ℝ) = ((n - 2 : ℕ) : ℝ) + 2 := by
    have : n = (n - 2) + 2 := by omega
    conv_lhs => rw [this]
    push_cast
    ring
  calc
    (n : ℝ) * (alphaBernsteinPosLinearMap hα0 hα1 n).centralMoment 4 x ≤
      (n : ℝ) * (8 * (bernsteinPosLinearMap (n - 2)).centralMoment 4 x + 128 / (n : ℝ) ^ 4) :=
      mul_le_mul_of_nonneg_left
        (alphaBernsteinPosLinearMap_centralMoment_four_le hα0 hα1 hn x) (Nat.cast_nonneg n)
    _ = 8 * (((n - 2 : ℕ) : ℝ) * (bernsteinPosLinearMap (n - 2)).centralMoment 4 x +
          2 * (bernsteinPosLinearMap (n - 2)).centralMoment 4 x) +
        128 * ((n : ℝ)⁻¹) ^ 3 := by
      have h1 : (n : ℝ) * (128 / (n : ℝ) ^ 4) = 128 * ((n : ℝ)⁻¹) ^ 3 := by field_simp
      rw [mul_add, h1]
      congr 1
      calc
        (n : ℝ) * (8 * (bernsteinPosLinearMap (n - 2)).centralMoment 4 x) =
          8 * ((n : ℝ) * (bernsteinPosLinearMap (n - 2)).centralMoment 4 x) := by ring
        _ = 8 * (((n - 2 : ℕ) : ℝ) * (bernsteinPosLinearMap (n - 2)).centralMoment 4 x +
              2 * (bernsteinPosLinearMap (n - 2)).centralMoment 4 x) := by
          conv_lhs => rw [hn_eq]
          ring

end ExactAndCentralMoments

section KorovkinAndVoronovskaya

/-- Uniform convergence of `alphaBernsteinPosLinearMap hα0 hα1 n f` to `f` in `C([0, 1], ℝ)` for
every `α ∈ [0, 1]` and `f : C([0, 1], ℝ)` via Korovkin's theorem. -/
theorem tendsto_alphaBernsteinPosLinearMap {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (f : C(unitInterval, ℝ)) :
    Tendsto (fun n ↦ alphaBernsteinPosLinearMap hα0 hα1 n f) atTop (𝓝 f) := by
  let L : ℕ → C(Set.Icc (0 : ℝ) 1, ℝ) →ₚ[ℝ] C(Set.Icc (0 : ℝ) 1, ℝ) :=
    alphaBernsteinPosLinearMap hα0 hα1
  refine (PositiveLinearMap.forall_tendsto_iff_korovkin_Icc L).mpr ⟨?_, ?_, ?_⟩ f
  · exact tendsto_const_nhds.congr fun n ↦ (alphaBernsteinPosLinearMap_one hα0 hα1 n).symm
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    ext x
    exact (alphaBernsteinPosLinearMap_id hα0 hα1 hn x).symm
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have hupper : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2) * ((n : ℝ)⁻¹) ^ 2) atTop (𝓝 0) := by
      have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have hrew :
          (fun n : ℕ ↦ (n : ℝ)⁻¹ + 2 * ((n : ℝ)⁻¹) ^ 2) =ᶠ[atTop]
            fun n : ℕ ↦ ((n : ℝ) + 2) * ((n : ℝ)⁻¹) ^ 2 := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp
      have hlim0 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ + 2 * ((n : ℝ)⁻¹) ^ 2) atTop (𝓝 0) := by
        simpa using hinv.add ((hinv.pow 2).const_mul 2)
      exact hlim0.congr' hrew
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hupper
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [ContinuousMap.norm_le _ (by positivity)]
    intro x
    rw [Real.norm_eq_abs, ContinuousMap.sub_apply,
      alphaBernsteinPosLinearMap_sq hα0 hα1 hn x]
    simp only [ContinuousMap.pow_apply, ContinuousMap.restrict_apply, ContinuousMap.id_apply,
      add_sub_cancel_left]
    have hx0 : 0 ≤ (x : ℝ) := x.2.1
    have hx1 : (x : ℝ) ≤ 1 := x.2.2
    have hx1x : 0 ≤ (x : ℝ) * (1 - x) := mul_nonneg hx0 (sub_nonneg.mpr hx1)
    have hx1x_le : (x : ℝ) * (1 - x) ≤ 1 := by nlinarith
    have hnum_nonneg : 0 ≤ (n : ℝ) + 2 - 2 * α := by
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hnum_le : (n : ℝ) + 2 - 2 * α ≤ (n : ℝ) + 2 := by linarith
    rw [abs_of_nonneg (by positivity)]
    calc
      ((n : ℝ) + 2 - 2 * α) / (n : ℝ) ^ 2 * (x : ℝ) * (1 - x) =
        (((n : ℝ) + 2 - 2 * α) / (n : ℝ) ^ 2) * ((x : ℝ) * (1 - x)) := by ring
      _ ≤ (((n : ℝ) + 2) / (n : ℝ) ^ 2) * 1 :=
        mul_le_mul (div_le_div_of_nonneg_right hnum_le (sq_nonneg _)) hx1x_le hx1x (by positivity)
      _ = ((n : ℝ) + 2) * ((n : ℝ)⁻¹) ^ 2 := by field_simp

/-- Voronovskaja's asymptotic theorem for $\alpha$-Bernstein operators on `C([0, 1], ℝ)`. -/
theorem tendsto_alphaBernsteinPosLinearMap_voronovskaya
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {x : unitInterval} {d₁ d₂ : ℝ}
    (f : C(unitInterval, ℝ))
    (hf : Tendsto (fun t : unitInterval ↦
      if (t : ℝ) = x then 0
      else (f t - f x - d₁ * ((t : ℝ) - x) - d₂ / 2 * ((t : ℝ) - x) ^ 2) / ((t : ℝ) - x) ^ 2)
      (𝓝 x) (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (alphaBernsteinPosLinearMap hα0 hα1 n f x - f x)) atTop
      (𝓝 ((x : ℝ) * (1 - x) / 2 * d₂)) := by
  let L : ℕ → C(Set.Icc (0 : ℝ) 1, ℝ) →ₚ[ℝ] C(Set.Icc (0 : ℝ) 1, ℝ) :=
    alphaBernsteinPosLinearMap hα0 hα1
  let w : ℕ → ℝ := fun n ↦ if n = 0 then 1 else n
  have hw_pos : ∀ n, 0 < w n := fun n ↦ by
    by_cases hn : n = 0 <;> simp [w, hn, Nat.pos_of_ne_zero]
  have hc₀ : Tendsto (fun n ↦ w n * (L n 1 x - 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.congr fun n ↦ by simp [L, alphaBernsteinPosLinearMap_one]
  have hc₁ : Tendsto (fun n ↦ w n * (L n).centralMoment 1 x) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop 1] with n hn
      simp [L, alphaBernsteinPosLinearMap_centralMoment_one hα0 hα1 hn x])
  have hc₂ : Tendsto (fun n ↦ w n * (L n).centralMoment 2 x) atTop (𝓝 ((x : ℝ) * (1 - x))) :=
    (tendsto_mul_alphaBernsteinPosLinearMap_centralMoment_two hα0 hα1 x).congr' (by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : n ≠ 0 := by omega
      simp [w, hn0, L])
  have hc₄ : Tendsto (fun n ↦ w n * (L n).centralMoment 4 x) atTop (𝓝 0) :=
    (tendsto_mul_alphaBernsteinPosLinearMap_centralMoment_four hα0 hα1 x).congr' (by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : n ≠ 0 := by omega
      simp [w, hn0, L])
  have hvor := PositiveLinearMap.tendsto_voronovskaya L hw_pos hc₀ hc₁ hc₂ hc₄ f hf
  rw [show 0 * f x + 0 * d₁ + (x : ℝ) * (1 - x) / 2 * d₂ = (x : ℝ) * (1 - x) / 2 * d₂ by ring]
    at hvor
  refine hvor.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : n ≠ 0 := by omega
  simp [w, hn0, L]

/-- Voronovskaja's asymptotic formula on `[0, 1]` derived from first and second within-derivatives
on `Set.Icc 0 1` via the Mean Value Theorem. -/
theorem tendsto_alphaBernsteinPosLinearMap_voronovskaya_of_hasDerivWithinAt
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {f f' : ℝ → ℝ} {f'' : ℝ} {x : unitInterval}
    (hf_cont : ContinuousOn f (Set.Icc 0 1))
    (hf' : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt f (f' t) (Set.Icc 0 1) t)
    (hf'' : HasDerivWithinAt f' f'' (Set.Icc 0 1) (x : ℝ)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (alphaBernsteinOperator α n f (x : ℝ) - f (x : ℝ)))
      atTop (𝓝 ((x : ℝ) * (1 - x) / 2 * f'')) := by
  let fI : C(unitInterval, ℝ) :=
    ⟨fun t ↦ f t, hf_cont.comp_continuous continuous_subtype_val fun t ↦ t.2⟩
  have hpeano :
      Tendsto (fun t : unitInterval ↦
        if (t : ℝ) = x then 0
        else (fI t - fI x - f' x * ((t : ℝ) - x) - f'' / 2 * ((t : ℝ) - x) ^ 2) /
          ((t : ℝ) - x) ^ 2) (𝓝 x) (𝓝 0) := by
    rw [Metric.tendsto_nhds_nhds]
    intro ε hε
    have hderiv_lim :=
      Metric.tendsto_nhdsWithin_nhds.mp (hasDerivWithinAt_iff_tendsto.mp hf'') (ε / 2) (half_pos hε)
    obtain ⟨δ, hδ_pos, hδ⟩ := hderiv_lim
    refine ⟨δ, hδ_pos, fun {t} ht ↦ ?_⟩
    rw [Real.dist_eq, sub_zero]
    by_cases htx : (t : ℝ) = x
    · simp [htx, hε]
    · simp only [htx, ↓reduceIte, fI, ContinuousMap.coe_mk]
      let g : ℝ → ℝ := fun u ↦ f u - f x - f' x * (u - x) - f'' / 2 * (u - x) ^ 2
      let s : Set ℝ := Set.Icc (min (t : ℝ) (x : ℝ)) (max (t : ℝ) (x : ℝ))
      have hs_sub : s ⊆ Set.Icc (0 : ℝ) 1 := by
        intro u hu
        exact ⟨(le_min t.2.1 x.2.1).trans hu.1, hu.2.trans (max_le t.2.2 x.2.2)⟩
      have hs_conv : Convex ℝ s := convex_Icc _ _
      have hg_deriv : ∀ u ∈ s, HasDerivWithinAt g (f' u - f' x - f'' * (u - x)) s u := by
        intro u hu
        have hfu : HasDerivWithinAt f (f' u) s u := (hf' u (hs_sub hu)).mono hs_sub
        have hux : HasDerivWithinAt (fun v : ℝ ↦ v - (x : ℝ)) 1 s u :=
          (hasDerivWithinAt_id u s).sub_const (x : ℝ)
        have hlin : HasDerivWithinAt (fun v : ℝ ↦ f' x * (v - (x : ℝ))) (f' x * 1) s u :=
          hux.const_mul (f' x)
        have hsq :
            HasDerivWithinAt (fun v : ℝ ↦ (v - (x : ℝ)) ^ 2) (2 * (u - (x : ℝ)) * 1) s u := by
          rw [show (fun v : ℝ ↦ (v - (x : ℝ)) ^ 2) =
              fun v : ℝ ↦ (v - (x : ℝ)) * (v - (x : ℝ)) by
            ext v
            ring]
          convert hux.mul hux using 1
          ring
        have hquad : HasDerivWithinAt (fun v : ℝ ↦ f'' / 2 * (v - (x : ℝ)) ^ 2)
            (f'' / 2 * (2 * (u - (x : ℝ)) * 1)) s u :=
          hsq.const_mul (f'' / 2)
        have htot :
            HasDerivWithinAt g (f' u - 0 - f' x * 1 - f'' / 2 * (2 * (u - (x : ℝ)) * 1)) s u :=
          ((hfu.sub (hasDerivWithinAt_const u s (f (x : ℝ)))).sub hlin).sub hquad
        convert htot using 1
        ring
      have hbound_deriv : ∀ u ∈ s, ‖f' u - f' x - f'' * (u - x)‖ ≤ ε / 2 * |(t : ℝ) - x| := by
        intro u hu
        have hub : |u - (x : ℝ)| ≤ |(t : ℝ) - (x : ℝ)| := by
          rw [abs_le]
          rcases le_total (t : ℝ) (x : ℝ) with hle | hle
          · have hu1 : (t : ℝ) ≤ u := (min_eq_left hle) ▸ hu.1
            have hu2 : u ≤ (x : ℝ) := (max_eq_right hle) ▸ hu.2
            rw [abs_of_nonpos (sub_nonpos.mpr hle)]
            constructor <;> linarith
          · have hu1 : (x : ℝ) ≤ u := (min_eq_right hle) ▸ hu.1
            have hu2 : u ≤ (t : ℝ) := (max_eq_left hle) ▸ hu.2
            rw [abs_of_nonneg (sub_nonneg.mpr hle)]
            constructor <;> linarith
        by_cases hux_eq : u = (x : ℝ)
        · subst hux_eq
          simp [mul_nonneg (half_pos hε).le (abs_nonneg _)]
        · have hu_dist : dist u (x : ℝ) < δ := by
            rw [Real.dist_eq]
            exact hub.trans_lt (by simpa [Subtype.dist_eq, Real.dist_eq] using ht)
          have hstep := hδ (hs_sub hu) hu_dist
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity),
            Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul, mul_comm (u - (x : ℝ)) f''] at hstep
          have hux_pos : 0 < |u - (x : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr hux_eq)
          have hle1 : |f' u - f' x - f'' * (u - x)| ≤ ε / 2 * |u - (x : ℝ)| := by
            have := (inv_mul_lt_iff₀ hux_pos).mp hstep
            linarith
          exact (Real.norm_eq_abs _).le.trans
            (hle1.trans (mul_le_mul_of_nonneg_left hub (half_pos hε).le))
      have hmvt := hs_conv.norm_image_sub_le_of_norm_hasDerivWithin_le hg_deriv hbound_deriv
        ⟨min_le_right _ _, le_max_right _ _⟩ ⟨min_le_left _ _, le_max_left _ _⟩
      have hgx : g (x : ℝ) = 0 := by simp [g]
      rw [hgx, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
      have htx_sq_pos : 0 < ((t : ℝ) - (x : ℝ)) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr htx)
      rw [abs_div, abs_of_pos htx_sq_pos, div_lt_iff₀ htx_sq_pos]
      have hsq_abs : |(t : ℝ) - (x : ℝ)| * |(t : ℝ) - (x : ℝ)| = ((t : ℝ) - (x : ℝ)) ^ 2 := by
        rw [← sq, sq_abs]
      calc
        |g (t : ℝ)| ≤ ε / 2 * |(t : ℝ) - (x : ℝ)| * |(t : ℝ) - (x : ℝ)| := hmvt
        _ = ε / 2 * ((t : ℝ) - (x : ℝ)) ^ 2 := by rw [mul_assoc, hsq_abs]
        _ < ε * ((t : ℝ) - (x : ℝ)) ^ 2 := by nlinarith
  have hvor := tendsto_alphaBernsteinPosLinearMap_voronovskaya hα0 hα1 (d₁ := f' x) (d₂ := f'')
    fI hpeano
  refine hvor.congr fun n ↦ ?_
  rw [alphaBernsteinPosLinearMap_eq_operator hα0 hα1 n fI f (fun _ ↦ rfl) x]
  rfl

end KorovkinAndVoronovskaya

section GrussVoronovskaya

/-- **Theorem 4** (Grüss–Voronovskaja theorem for $\alpha$-Bernstein operators on $C^2([0, 1])$):
for `0 ≤ α ≤ 1`, `f, h : ℝ → ℝ` of class `C^2` on `Set.Icc 0 1`, and `z ∈ Set.Icc 0 1`,
`n * (B_n^α(fh; z) - B_n^α(f; z) * B_n^α(h; z)) → z * (1 - z) * f'(z) * h'(z)` as `n → ∞`. -/
theorem tendsto_alphaBernstein_gruss_voronovskaya
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {f h : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Set.Icc 0 1)) (hh : ContDiffOn ℝ 2 h (Set.Icc 0 1))
    {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto
      (fun n : ℕ ↦
        (n : ℝ) * (alphaBernsteinOperator α n (fun t ↦ f t * h t) z -
          alphaBernsteinOperator α n f z * alphaBernsteinOperator α n h z))
      atTop (𝓝 (z * (1 - z) * derivWithin f (Set.Icc 0 1) z * derivWithin h (Set.Icc 0 1) z)) := by
  let x : unitInterval := ⟨z, hz⟩
  have huniq : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  let f' : ℝ → ℝ := derivWithin f (Set.Icc 0 1)
  let h' : ℝ → ℝ := derivWithin h (Set.Icc 0 1)
  let fh : ℝ → ℝ := fun t ↦ f t * h t
  let fh' : ℝ → ℝ := derivWithin fh (Set.Icc 0 1)
  have hf_diff : DifferentiableOn ℝ f (Set.Icc 0 1) := hf.differentiableOn (by decide)
  have hh_diff : DifferentiableOn ℝ h (Set.Icc 0 1) := hh.differentiableOn (by decide)
  have hfh_c2 : ContDiffOn ℝ 2 fh (Set.Icc 0 1) := ContDiffOn.mul hf hh
  have hfh_diff : DifferentiableOn ℝ fh (Set.Icc 0 1) := hfh_c2.differentiableOn (by decide)
  have hf'_c1 : ContDiffOn ℝ 1 f' (Set.Icc 0 1) :=
    ContDiffOn.derivWithin hf huniq (by decide)
  have hh'_c1 : ContDiffOn ℝ 1 h' (Set.Icc 0 1) :=
    ContDiffOn.derivWithin hh huniq (by decide)
  have hfh'_c1 : ContDiffOn ℝ 1 fh' (Set.Icc 0 1) :=
    ContDiffOn.derivWithin hfh_c2 huniq (by decide)
  have hf'_diff : DifferentiableOn ℝ f' (Set.Icc 0 1) := hf'_c1.differentiableOn (by decide)
  have hh'_diff : DifferentiableOn ℝ h' (Set.Icc 0 1) := hh'_c1.differentiableOn (by decide)
  have hfh'_diff : DifferentiableOn ℝ fh' (Set.Icc 0 1) := hfh'_c1.differentiableOn (by decide)
  have hfh'_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, fh' t = f' t * h t + f t * h' t := by
    intro t ht
    have hprod :
        HasDerivWithinAt fh (f' t * h t + f t * h' t) (Set.Icc 0 1) t :=
      (hf_diff t ht).hasDerivWithinAt.mul (hh_diff t ht).hasDerivWithinAt
    exact hprod.derivWithin (huniq t ht)
  have hfh''_eq :
      derivWithin fh' (Set.Icc 0 1) z =
        derivWithin f' (Set.Icc 0 1) z * h z + 2 * f' z * h' z +
          f z * derivWithin h' (Set.Icc 0 1) z := by
    have hcongr : fh' =ᶠ[𝓝[Set.Icc 0 1] z] fun t ↦ f' t * h t + f t * h' t :=
      Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun t ht ↦ hfh'_eq t ht
    have hderiv_prod :
        HasDerivWithinAt (fun t ↦ f' t * h t + f t * h' t)
          ((derivWithin f' (Set.Icc 0 1) z * h z + f' z * h' z) +
            (f' z * h' z + f z * derivWithin h' (Set.Icc 0 1) z))
          (Set.Icc 0 1) z :=
      ((hf'_diff z hz).hasDerivWithinAt.mul (hh_diff z hz).hasDerivWithinAt).add
        ((hf_diff z hz).hasDerivWithinAt.mul (hh'_diff z hz).hasDerivWithinAt)
    have hfh'_deriv :
        HasDerivWithinAt fh'
          ((derivWithin f' (Set.Icc 0 1) z * h z + f' z * h' z) +
            (f' z * h' z + f z * derivWithin h' (Set.Icc 0 1) z))
          (Set.Icc 0 1) z :=
      hderiv_prod.congr_of_eventuallyEq hcongr (hfh'_eq z hz)
    rw [hfh'_deriv.derivWithin (huniq z hz)]
    ring
  have hvor_fh :=
    tendsto_alphaBernsteinPosLinearMap_voronovskaya_of_hasDerivWithinAt hα0 hα1
      (x := x) (f := fh) (f' := fh') (f'' := derivWithin fh' (Set.Icc 0 1) z)
      hfh_c2.continuousOn (fun t ht ↦ (hfh_diff t ht).hasDerivWithinAt)
      (hfh'_diff z hz).hasDerivWithinAt
  have hvor_f :=
    tendsto_alphaBernsteinPosLinearMap_voronovskaya_of_hasDerivWithinAt hα0 hα1
      (x := x) (f := f) (f' := f') (f'' := derivWithin f' (Set.Icc 0 1) z)
      hf.continuousOn (fun t ht ↦ (hf_diff t ht).hasDerivWithinAt)
      (hf'_diff z hz).hasDerivWithinAt
  have hvor_h :=
    tendsto_alphaBernsteinPosLinearMap_voronovskaya_of_hasDerivWithinAt hα0 hα1
      (x := x) (f := h) (f' := h') (f'' := derivWithin h' (Set.Icc 0 1) z)
      hh.continuousOn (fun t ht ↦ (hh_diff t ht).hasDerivWithinAt)
      (hh'_diff z hz).hasDerivWithinAt
  let fI : C(unitInterval, ℝ) :=
    ⟨fun t ↦ f t, hf.continuousOn.comp_continuous continuous_subtype_val fun t ↦ t.2⟩
  have hkor_f : Tendsto (fun n : ℕ ↦ alphaBernsteinOperator α n f z) atTop (𝓝 (f z)) := by
    have hnorm :=
      tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_alphaBernsteinPosLinearMap hα0 hα1 fI)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun n ↦ ?_) hnorm
    rw [← alphaBernsteinPosLinearMap_eq_operator hα0 hα1 n fI f (fun _ ↦ rfl) x]
    simpa [fI] using (alphaBernsteinPosLinearMap hα0 hα1 n fI - fI).norm_coe_le_norm x
  have hdecomp :
      (fun n : ℕ ↦
        (n : ℝ) * (alphaBernsteinOperator α n fh z -
          alphaBernsteinOperator α n f z * alphaBernsteinOperator α n h z)) =
      fun n : ℕ ↦
        (n : ℝ) * (alphaBernsteinOperator α n fh z - fh z) -
          h z * ((n : ℝ) * (alphaBernsteinOperator α n f z - f z)) -
          alphaBernsteinOperator α n f z * ((n : ℝ) * (alphaBernsteinOperator α n h z - h z)) := by
    ext n
    dsimp [fh]
    ring
  rw [hdecomp]
  have hcomb := (hvor_fh.sub (hvor_f.const_mul (h z))).sub (hkor_f.mul hvor_h)
  have hlim_eq :
      (x : ℝ) * (1 - x) / 2 * derivWithin fh' (Set.Icc 0 1) z -
        h z * ((x : ℝ) * (1 - x) / 2 * derivWithin f' (Set.Icc 0 1) z) -
        f z * ((x : ℝ) * (1 - x) / 2 * derivWithin h' (Set.Icc 0 1) z) =
      z * (1 - z) * derivWithin f (Set.Icc 0 1) z * derivWithin h (Set.Icc 0 1) z := by
    dsimp [x, f', h']
    rw [hfh''_eq]
    ring
  rwa [hlim_eq] at hcomb

/-- Non-vacuity witness for Theorem 4 (`tendsto_alphaBernstein_gruss_voronovskaya`): for `f = id`,
`h = id`, `α = 1 / 2`, and `z = 1 / 2`, the Grüss–Voronovskaja limit is `1 / 4 ≠ 0`. -/
theorem exists_nontrivial_alphaBernstein_gruss_voronovskaya_witness :
    ∃ (α : ℝ) (_ : 0 ≤ α) (_ : α ≤ 1) (f h : ℝ → ℝ)
      (_ : ContDiffOn ℝ 2 f (Set.Icc 0 1)) (_ : ContDiffOn ℝ 2 h (Set.Icc 0 1))
      (z : ℝ) (_ : z ∈ Set.Icc (0 : ℝ) 1) (L : ℝ),
      L ≠ 0 ∧
      Tendsto
        (fun n : ℕ ↦
          (n : ℝ) * (alphaBernsteinOperator α n (fun t ↦ f t * h t) z -
            alphaBernsteinOperator α n f z * alphaBernsteinOperator α n h z))
        atTop (𝓝 L) := by
  have hz : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hlim := tendsto_alphaBernstein_gruss_voronovskaya (α := 1 / 2) (by norm_num) (by norm_num)
    (contDiff_id.contDiffOn (s := Set.Icc (0 : ℝ) 1))
    (contDiff_id.contDiffOn (s := Set.Icc (0 : ℝ) 1)) hz
  have hderiv : derivWithin (id : ℝ → ℝ) (Set.Icc 0 1) (1 / 2) = 1 :=
    (hasDerivWithinAt_id (1 / 2 : ℝ) (Set.Icc 0 1)).derivWithin
      (uniqueDiffOn_Icc zero_lt_one (1 / 2 : ℝ) hz)
  rw [hderiv] at hlim
  rw [show (1 / 2 : ℝ) * (1 - 1 / 2) * 1 * 1 = 1 / 4 by norm_num] at hlim
  exact ⟨1 / 2, by norm_num, by norm_num, id, id, contDiff_id.contDiffOn, contDiff_id.contDiffOn,
    1 / 2, hz, 1 / 4, by norm_num, hlim⟩

end GrussVoronovskaya

end

end Papers.arxiv_2407_16175
