module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nhat A. Nghiem, Hiroki Sukeno, Shuyu Zhang,
   Tzu-Chieh Wei, "Improved Quantum Power Method and Numerical Integration Using Quantum
   Singular Value Transformation", arXiv:2407.11744, https://arxiv.org/abs/2407.11744. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial Approximations of Exponential and Cosine Functions for QSVT

This module proves, completely unconditionally under standard Lean axioms, the exponential and
cosine polynomial approximation lemmas used in `arXiv:2407.11744`:

* `lemma: exponential` (`main.tex:212-216`, Sachdeva–Vishnoi 2014 / Gilyén et al. 2019
  Corollary 64): uniform polynomial approximation of `e^{-β (1 - x)}` on `[-1, 1]` to accuracy `ε`
  with degree `O(√(max(β, log(1/ε)) log(1/ε)))`.
* Cosine approximation (`main.tex:562`, Gilyén et al. 2019 Lemma 57): even polynomial
  approximation of `cos(t x)` on `[-1, 1]` to accuracy `ε` with degree `O(|t| + log(1/ε))`.

## Main results

* `Papers.arxiv_2407_11744.monomial_eq_chebyshevT_sum`: exact Chebyshev expansion of `2^s X^s`.
* `Papers.arxiv_2407_11744.binomial_tail_le_exp`: Hoeffding/Chernoff binomial tail bound.
* `Papers.arxiv_2407_11744.exp_series_tail_le`: Chernoff tail bound for the exponential series.
* `Papers.arxiv_2407_11744.lemma_exponential`: uniform polynomial approximation of
  `e^{-β (1 - x)}` on `[-1, 1]` (`lemma: exponential`, `main.tex:212-216`).
* `Papers.arxiv_2407_11744.polyApprox_cos`: even polynomial approximation of `cos(t x)` on
  `[-1, 1]` (`main.tex:562`).
-/

public section

namespace Papers.arxiv_2407_11744

open Polynomial Polynomial.Chebyshev Finset Real

/-! ### Exact Chebyshev expansion of monomials and Chernoff/Poisson tail bounds -/

/-- Exact Chebyshev expansion: `2^s X^s = ∑_{j=0}^s C(s, j) T_{2j - s}(X)` in `ℝ[X]`. -/
theorem monomial_eq_chebyshevT_sum : ∀ s : ℕ,
    ((2 : ℝ[X]) ^ s) * X ^ s =
      ∑ j ∈ Finset.range (s + 1), ((s.choose j : ℕ) : ℝ[X]) * T ℝ (2 * (j : ℤ) - (s : ℤ))
  | 0 => by simp
  | s + 1 => by
    have ih := monomial_eq_chebyshevT_sum s
    have hstep : ((2 : ℝ[X]) ^ (s + 1)) * X ^ (s + 1) =
        (2 * X) * (((2 : ℝ[X]) ^ s) * X ^ s) := by ring
    rw [hstep, ih, Finset.mul_sum]
    have hmul : ∀ j : ℕ,
        2 * X * (((s.choose j : ℕ) : ℝ[X]) * T ℝ (2 * (j : ℤ) - (s : ℤ))) =
          ((s.choose j : ℕ) : ℝ[X]) * T ℝ (2 * (j : ℤ) - (s : ℤ) + 1) +
          ((s.choose j : ℕ) : ℝ[X]) * T ℝ (2 * (j : ℤ) - (s : ℤ) - 1) := by
      intro j
      have hT := T_add_one ℝ (2 * (j : ℤ) - (s : ℤ))
      linear_combination -((s.choose j : ℕ) : ℝ[X]) * hT
    simp_rw [hmul, Finset.sum_add_distrib]
    rw [Finset.sum_range_succ' (fun j ↦ ((Nat.choose (s + 1) j : ℕ) : ℝ[X]) *
      T ℝ (2 * (j : ℤ) - ((s + 1 : ℕ) : ℤ)))]
    have h0 : ((Nat.choose (s + 1) 0 : ℕ) : ℝ[X]) *
          T ℝ (2 * ((0 : ℕ) : ℤ) - ((s + 1 : ℕ) : ℤ)) =
        ((s.choose 0 : ℕ) : ℝ[X]) * T ℝ (2 * ((0 : ℕ) : ℤ) - (s : ℤ) - 1) := by
      have hidx : 2 * ((0 : ℕ) : ℤ) - ((s + 1 : ℕ) : ℤ) = 2 * ((0 : ℕ) : ℤ) - (s : ℤ) - 1 := by
        omega
      rw [hidx, Nat.choose_zero_right, Nat.choose_zero_right]
    have hpascal : ∀ j : ℕ,
        ((Nat.choose (s + 1) (j + 1) : ℕ) : ℝ[X]) *
          T ℝ (2 * ((j + 1 : ℕ) : ℤ) - ((s + 1 : ℕ) : ℤ)) =
        ((s.choose j : ℕ) : ℝ[X]) * T ℝ (2 * (j : ℤ) - (s : ℤ) + 1) +
        ((s.choose (j + 1) : ℕ) : ℝ[X]) * T ℝ (2 * ((j + 1 : ℕ) : ℤ) - (s : ℤ) - 1) := by
      intro j
      have hidx : 2 * ((j + 1 : ℕ) : ℤ) - ((s + 1 : ℕ) : ℤ) = 2 * (j : ℤ) - (s : ℤ) + 1 := by
        omega
      have hidx2 : 2 * ((j + 1 : ℕ) : ℤ) - (s : ℤ) - 1 = 2 * (j : ℤ) - (s : ℤ) + 1 := by omega
      rw [Nat.choose_succ_succ, Nat.cast_add, add_mul, hidx, hidx2]
    simp_rw [hpascal, Finset.sum_add_distrib]
    rw [h0]
    have hshift :
        ∑ j ∈ Finset.range (s + 1),
            ((s.choose (j + 1) : ℕ) : ℝ[X]) * T ℝ (2 * ((j + 1 : ℕ) : ℤ) - (s : ℤ) - 1) +
          ((s.choose 0 : ℕ) : ℝ[X]) * T ℝ (2 * ((0 : ℕ) : ℤ) - (s : ℤ) - 1) =
        ∑ j ∈ Finset.range (s + 1),
          ((s.choose j : ℕ) : ℝ[X]) * T ℝ (2 * (j : ℤ) - (s : ℤ) - 1) := by
      rw [Finset.sum_range_succ (fun j ↦ ((s.choose (j + 1) : ℕ) : ℝ[X]) *
        T ℝ (2 * ((j + 1 : ℕ) : ℤ) - (s : ℤ) - 1)),
        Nat.choose_eq_zero_of_lt (Nat.lt_succ_self s), Nat.cast_zero, zero_mul, add_zero]
      rw [← Finset.sum_range_succ' (fun j ↦ ((s.choose j : ℕ) : ℝ[X]) *
        T ℝ (2 * (j : ℤ) - (s : ℤ) - 1))]
    rw [add_assoc, hshift]

/-- Elementary factorial inequality `2^k * k! ≤ (2k)!`. -/
private theorem two_pow_mul_factorial_le (k : ℕ) : 2 ^ k * k.factorial ≤ (2 * k).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [h1, Nat.factorial_succ, Nat.factorial_succ, pow_succ, Nat.factorial_succ]
    have hle : 2 * (k + 1) ≤ (2 * k + 2) * (2 * k + 1) := by nlinarith
    calc 2 ^ k * 2 * ((k + 1) * k.factorial)
        = (2 * (k + 1)) * (2 ^ k * k.factorial) := by ring
      _ ≤ ((2 * k + 2) * (2 * k + 1)) * (2 * k).factorial :=
          Nat.mul_le_mul hle ih
      _ = (2 * k + 2) * ((2 * k + 1) * (2 * k).factorial) := by ring

/-- Hyperbolic cosine Gaussian upper bound: `cosh t ≤ exp (t^2 / 2)` for all `t : ℝ`. -/
private theorem cosh_le_exp_sq_div_two (t : ℝ) : Real.cosh t ≤ Real.exp (t ^ 2 / 2) := by
  have hcosh := Real.hasSum_cosh t
  have hexp : HasSum (fun k : ℕ ↦ (t ^ 2 / 2) ^ k / (k.factorial : ℝ)) (Real.exp (t ^ 2 / 2)) := by
    have h := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (t ^ 2 / 2)
    simpa [Real.exp_eq_exp_ℝ] using h
  rw [← hcosh.tsum_eq, ← hexp.tsum_eq]
  refine hcosh.summable.tsum_le_tsum (fun k ↦ ?_) hexp.summable
  have hfac : (2 ^ k * k.factorial : ℝ) ≤ ((2 * k).factorial : ℝ) := by
    exact_mod_cast two_pow_mul_factorial_le k
  have hpow : (t ^ 2 / 2) ^ k / (k.factorial : ℝ) =
      t ^ (2 * k) / (2 ^ k * (k.factorial : ℝ)) := by
    rw [div_pow, pow_mul, div_div, mul_comm (2 ^ k : ℝ)]
  rw [hpow]
  have hnum : 0 ≤ t ^ (2 * k) := by rw [pow_mul]; positivity
  have hden : (0 : ℝ) < 2 ^ k * (k.factorial : ℝ) := by positivity
  exact div_le_div_of_nonneg_left hnum hden hfac

/-- Hoeffding / Chernoff tail bound for symmetric binomial coefficients:
`2^{-s} ∑_{|2j - s| > d} C(s, j) ≤ 2 exp(-d^2 / (2 s))`. -/
theorem binomial_tail_le_exp {s d : ℕ} (hs : 0 < s) :
    (2 ^ s : ℝ)⁻¹ *
      ∑ j ∈ (Finset.range (s + 1)).filter (fun j : ℕ ↦ d < (2 * (j : ℤ) - (s : ℤ)).natAbs),
        (s.choose j : ℝ) ≤ 2 * Real.exp (-((d : ℝ) ^ 2) / (2 * s)) := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  set u : ℝ := (d : ℝ) / s
  have hu : 0 ≤ u := by positivity
  have hmgf : ∀ σ : ℝ, |σ| = u →
      ∑ j ∈ Finset.range (s + 1), (s.choose j : ℝ) * Real.exp (σ * (2 * (j : ℝ) - s)) ≤
        (2 : ℝ) ^ s * Real.exp ((s : ℝ) * u ^ 2 / 2) := by
    intro σ hσ
    have hbin : ∑ j ∈ Finset.range (s + 1),
        (s.choose j : ℝ) * Real.exp (σ * (2 * (j : ℝ) - s)) =
        (Real.exp σ + Real.exp (-σ)) ^ s := by
      rw [add_pow]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjle : j ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [mul_comm _ (s.choose j : ℝ), ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 2
      have hcast : ((s - j : ℕ) : ℝ) = (s : ℝ) - j := Nat.cast_sub hjle
      rw [hcast]
      ring
    rw [hbin]
    have hcosh : Real.exp σ + Real.exp (-σ) = 2 * Real.cosh σ := by
      rw [Real.cosh_eq]; ring
    rw [hcosh, mul_pow]
    have hstep : Real.cosh σ ≤ Real.exp (u ^ 2 / 2) := by
      have hsq : σ ^ 2 = u ^ 2 := by rw [← sq_abs σ, hσ]
      rw [← hsq]
      exact cosh_le_exp_sq_div_two σ
    calc (2 : ℝ) ^ s * Real.cosh σ ^ s
        ≤ (2 : ℝ) ^ s * (Real.exp (u ^ 2 / 2)) ^ s := by
          refine mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (le_of_lt (Real.cosh_pos σ)) hstep s) (by positivity)
      _ = (2 : ℝ) ^ s * Real.exp ((s : ℝ) * u ^ 2 / 2) := by
          rw [← Real.exp_nat_mul]; congr 2; ring
  have hside : ∀ (P : ℕ → Prop) [DecidablePred P] (σ : ℝ), |σ| = u →
      (∀ j ∈ Finset.range (s + 1), P j → (d : ℝ) * u ≤ σ * (2 * (j : ℝ) - s)) →
      (2 ^ s : ℝ)⁻¹ * ∑ j ∈ (Finset.range (s + 1)).filter P, (s.choose j : ℝ) ≤
        Real.exp (-((d : ℝ) ^ 2) / (2 * s)) := by
    intro P _ σ hσ hdom
    have h1 : ∑ j ∈ (Finset.range (s + 1)).filter P, (s.choose j : ℝ) ≤
        Real.exp (-((d : ℝ) * u)) *
          ∑ j ∈ Finset.range (s + 1), (s.choose j : ℝ) * Real.exp (σ * (2 * (j : ℝ) - s)) := by
      rw [Finset.mul_sum]
      refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset P _)
        fun j _ _ ↦ by positivity)
      refine Finset.sum_le_sum fun j hj ↦ ?_
      rw [Finset.mem_filter] at hj
      have hle := hdom j hj.1 hj.2
      have hexp1 : 1 ≤ Real.exp (-((d : ℝ) * u)) * Real.exp (σ * (2 * (j : ℝ) - s)) := by
        rw [← Real.exp_add, Real.one_le_exp_iff]
        linarith
      calc (s.choose j : ℝ) = (s.choose j : ℝ) * 1 := (mul_one _).symm
        _ ≤ (s.choose j : ℝ) * (Real.exp (-((d : ℝ) * u)) * Real.exp (σ * (2 * (j : ℝ) - s))) :=
            mul_le_mul_of_nonneg_left hexp1 (Nat.cast_nonneg _)
        _ = Real.exp (-((d : ℝ) * u)) *
              ((s.choose j : ℝ) * Real.exp (σ * (2 * (j : ℝ) - s))) := by ring
    have h2 := hmgf σ hσ
    have hcalc : -((d : ℝ) * u) + (s : ℝ) * u ^ 2 / 2 = -((d : ℝ) ^ 2) / (2 * s) := by
      simp only [u]; field_simp [ne_of_gt hs_pos]; ring
    calc (2 ^ s : ℝ)⁻¹ * ∑ j ∈ (Finset.range (s + 1)).filter P, (s.choose j : ℝ)
        ≤ (2 ^ s : ℝ)⁻¹ * (Real.exp (-((d : ℝ) * u)) *
            ((2 : ℝ) ^ s * Real.exp ((s : ℝ) * u ^ 2 / 2))) := by
          refine mul_le_mul_of_nonneg_left (h1.trans ?_) (by positivity)
          exact mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = Real.exp (-((d : ℝ) * u) + (s : ℝ) * u ^ 2 / 2) := by
          rw [Real.exp_add]
          field_simp [show (2 : ℝ) ^ s ≠ 0 by positivity]
      _ = Real.exp (-((d : ℝ) ^ 2) / (2 * s)) := by rw [hcalc]
  let A := (Finset.range (s + 1)).filter (fun j : ℕ ↦ (d : ℤ) < 2 * (j : ℤ) - (s : ℤ))
  let B := (Finset.range (s + 1)).filter (fun j : ℕ ↦ 2 * (j : ℤ) - (s : ℤ) < -(d : ℤ))
  have hsplit :
      ∑ j ∈ (Finset.range (s + 1)).filter (fun j : ℕ ↦ d < (2 * (j : ℤ) - (s : ℤ)).natAbs),
        (s.choose j : ℝ) ≤
      ∑ j ∈ A, (s.choose j : ℝ) + ∑ j ∈ B, (s.choose j : ℝ) := by
    have hsub : (Finset.range (s + 1)).filter (fun j : ℕ ↦ d < (2 * (j : ℤ) - (s : ℤ)).natAbs) ⊆
        A ∪ B := by
      intro j hj
      simp only [A, B, Finset.mem_union, Finset.mem_filter] at hj ⊢
      have habs : (d : ℤ) < 2 * (j : ℤ) - (s : ℤ) ∨ 2 * (j : ℤ) - (s : ℤ) < -(d : ℤ) := by omega
      rcases habs with h | h
      · exact Or.inl ⟨hj.1, h⟩
      · exact Or.inr ⟨hj.1, h⟩
    have hunion : ∑ j ∈ A ∪ B, (s.choose j : ℝ) ≤
        ∑ j ∈ A, (s.choose j : ℝ) + ∑ j ∈ B, (s.choose j : ℝ) := by
      have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := fun j ↦ (s.choose j : ℝ))
      have hnn : 0 ≤ ∑ j ∈ A ∩ B, (s.choose j : ℝ) :=
        Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
      linarith
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.cast_nonneg _).trans hunion
  have hpos_side := hside (fun j : ℕ ↦ (d : ℤ) < 2 * (j : ℤ) - (s : ℤ)) u (abs_of_nonneg hu)
    fun j _ hj ↦ by
      have hr : (d : ℝ) < 2 * (j : ℝ) - s := by exact_mod_cast hj
      nlinarith
  have hneg_side := hside (fun j : ℕ ↦ 2 * (j : ℤ) - (s : ℤ) < -(d : ℤ)) (-u)
    (by rw [abs_neg, abs_of_nonneg hu]) fun j _ hj ↦ by
      have hr : 2 * (j : ℝ) - s < -(d : ℝ) := by exact_mod_cast hj
      nlinarith
  calc (2 ^ s : ℝ)⁻¹ *
        ∑ j ∈ (Finset.range (s + 1)).filter (fun j : ℕ ↦ d < (2 * (j : ℤ) - (s : ℤ)).natAbs),
          (s.choose j : ℝ)
      ≤ (2 ^ s : ℝ)⁻¹ * ∑ j ∈ A, (s.choose j : ℝ) + (2 ^ s : ℝ)⁻¹ * ∑ j ∈ B, (s.choose j : ℝ) := by
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left hsplit (by positivity)
    _ ≤ Real.exp (-((d : ℝ) ^ 2) / (2 * s)) + Real.exp (-((d : ℝ) ^ 2) / (2 * s)) :=
        add_le_add hpos_side hneg_side
    _ = 2 * Real.exp (-((d : ℝ) ^ 2) / (2 * s)) := by ring

/-- Chernoff tail bound for the exponential power series: for `a ≥ 0` and `t : ℕ`,
`∑' k, a^(t + k) / (t + k)! ≤ exp(3 * a - t)`. -/
theorem exp_series_tail_le {a : ℝ} (ha : 0 ≤ a) (t : ℕ) :
    ∑' k : ℕ, a ^ (t + k) / ((t + k).factorial : ℝ) ≤ Real.exp (3 * a - (t : ℝ)) := by
  have hsum_e : HasSum (fun n : ℕ ↦ (Real.exp 1 * a) ^ n / (n.factorial : ℝ))
      (Real.exp (Real.exp 1 * a)) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (Real.exp 1 * a)
  have hsum_a : HasSum (fun n : ℕ ↦ a ^ n / (n.factorial : ℝ)) (Real.exp a) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) a
  have hshift_a : Summable (fun k : ℕ ↦ a ^ (t + k) / ((t + k).factorial : ℝ)) := by
    simpa [add_comm] using (summable_nat_add_iff t).mpr hsum_a.summable
  have hshift_e : Summable (fun k : ℕ ↦
      Real.exp (-(t : ℝ)) * ((Real.exp 1 * a) ^ (t + k) / ((t + k).factorial : ℝ))) := by
    refine Summable.mul_left _ ?_
    simpa [add_comm] using (summable_nat_add_iff t).mpr hsum_e.summable
  have hterm : ∀ k : ℕ, a ^ (t + k) / ((t + k).factorial : ℝ) ≤
      Real.exp (-(t : ℝ)) * ((Real.exp 1 * a) ^ (t + k) / ((t + k).factorial : ℝ)) := by
    intro k
    rw [mul_pow, ← Real.exp_nat_mul, mul_one, mul_div_assoc, ← mul_assoc, ← Real.exp_add]
    have hge1 : 1 ≤ Real.exp (-(t : ℝ) + ((t + k : ℕ) : ℝ)) := by
      rw [Real.one_le_exp_iff]
      push_cast
      linarith
    calc a ^ (t + k) / ((t + k).factorial : ℝ)
        = 1 * (a ^ (t + k) / ((t + k).factorial : ℝ)) := (one_mul _).symm
      _ ≤ Real.exp (-(t : ℝ) + ((t + k : ℕ) : ℝ)) * (a ^ (t + k) / ((t + k).factorial : ℝ)) :=
          mul_le_mul_of_nonneg_right hge1 (by positivity)
  have htail_le : ∑' k : ℕ, (Real.exp 1 * a) ^ (t + k) / ((t + k).factorial : ℝ) ≤
      Real.exp (Real.exp 1 * a) := by
    have hsplit := hsum_e.summable.sum_add_tsum_nat_add t
    have hnn : 0 ≤ ∑ i ∈ Finset.range t, (Real.exp 1 * a) ^ i / (i.factorial : ℝ) :=
      Finset.sum_nonneg fun i _ ↦ by positivity
    rw [hsum_e.tsum_eq] at hsplit
    have hcomm : (fun k : ℕ ↦ (Real.exp 1 * a) ^ (t + k) / ((t + k).factorial : ℝ)) =
        (fun k : ℕ ↦ (Real.exp 1 * a) ^ (k + t) / ((k + t).factorial : ℝ)) := by
      funext k; simp [add_comm]
    rw [hcomm]
    linarith
  have he3 : Real.exp 1 ≤ 3 := le_of_lt (Real.exp_one_lt_d9.trans (by norm_num))
  calc ∑' k : ℕ, a ^ (t + k) / ((t + k).factorial : ℝ)
      ≤ ∑' k : ℕ, Real.exp (-(t : ℝ)) *
          ((Real.exp 1 * a) ^ (t + k) / ((t + k).factorial : ℝ)) :=
        hshift_a.tsum_le_tsum hterm hshift_e
    _ = Real.exp (-(t : ℝ)) *
          ∑' k : ℕ, (Real.exp 1 * a) ^ (t + k) / ((t + k).factorial : ℝ) := tsum_mul_left
    _ ≤ Real.exp (-(t : ℝ)) * Real.exp (Real.exp 1 * a) :=
        mul_le_mul_of_nonneg_left htail_le (by positivity)
    _ = Real.exp (Real.exp 1 * a - (t : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (3 * a - (t : ℝ)) :=
        Real.exp_le_exp.mpr (by nlinarith)

/-! ### Truncated Chebyshev approximation of `X^s` -/

/-- Truncated Chebyshev polynomial approximating `X^s` to degree at most `d`. -/
noncomputable def truncMonomialPoly (s d : ℕ) : ℝ[X] :=
  C ((2 ^ s : ℝ)⁻¹) *
    ∑ j ∈ (Finset.range (s + 1)).filter (fun j : ℕ ↦ (2 * (j : ℤ) - (s : ℤ)).natAbs ≤ d),
      C (s.choose j : ℝ) * T ℝ (2 * (j : ℤ) - (s : ℤ))

theorem eval_truncMonomialPoly (s d : ℕ) (x : ℝ) :
    (truncMonomialPoly s d).eval x = (2 ^ s : ℝ)⁻¹ *
      ∑ j ∈ (Finset.range (s + 1)).filter (fun j : ℕ ↦ (2 * (j : ℤ) - (s : ℤ)).natAbs ≤ d),
        (s.choose j : ℝ) * (T ℝ (2 * (j : ℤ) - (s : ℤ))).eval x := by
  simp [truncMonomialPoly, eval_finsetSum]

theorem natDegree_truncMonomialPoly_le (s d : ℕ) : (truncMonomialPoly s d).natDegree ≤ d := by
  unfold truncMonomialPoly
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun j hj ↦ ?_⟩
  rw [Finset.mem_filter] at hj
  exact (Polynomial.natDegree_C_mul_le _ _).trans (by rw [natDegree_T]; exact hj.2)

/-- Uniform error bound for `truncMonomialPoly s d` on `[-1, 1]`. -/
theorem abs_pow_sub_truncMonomialPoly_le {s d : ℕ} (hs : 0 < s) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |x ^ s - (truncMonomialPoly s d).eval x| ≤ 2 * Real.exp (-((d : ℝ) ^ 2) / (2 * s)) := by
  have hxabs : |x| ≤ 1 := abs_le.mpr hx
  have hexact : x ^ s = (2 ^ s : ℝ)⁻¹ *
      ∑ j ∈ Finset.range (s + 1), (s.choose j : ℝ) * (T ℝ (2 * (j : ℤ) - (s : ℤ))).eval x := by
    have hpoly := congrArg (Polynomial.eval x) (monomial_eq_chebyshevT_sum s)
    simp only [eval_mul, eval_pow, eval_ofNat, eval_X, eval_finsetSum, eval_natCast] at hpoly
    have h2 : (2 : ℝ) ^ s ≠ 0 := by positivity
    rw [← hpoly, inv_mul_cancel_left₀ h2]
  rw [hexact, eval_truncMonomialPoly, ← mul_sub]
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.range (s + 1))
    (fun j : ℕ ↦ (2 * (j : ℤ) - (s : ℤ)).natAbs ≤ d)
    (fun j ↦ (s.choose j : ℝ) * (T ℝ (2 * (j : ℤ) - (s : ℤ))).eval x)
  have hdiff :
      ∑ j ∈ Finset.range (s + 1), (s.choose j : ℝ) * (T ℝ (2 * (j : ℤ) - (s : ℤ))).eval x -
      ∑ j ∈ (Finset.range (s + 1)).filter (fun j : ℕ ↦ (2 * (j : ℤ) - (s : ℤ)).natAbs ≤ d),
        (s.choose j : ℝ) * (T ℝ (2 * (j : ℤ) - (s : ℤ))).eval x =
      ∑ j ∈ (Finset.range (s + 1)).filter (fun j : ℕ ↦ d < (2 * (j : ℤ) - (s : ℤ)).natAbs),
        (s.choose j : ℝ) * (T ℝ (2 * (j : ℤ) - (s : ℤ))).eval x := by
    have hnot :
        (Finset.range (s + 1)).filter (fun j : ℕ ↦ ¬((2 * (j : ℤ) - (s : ℤ)).natAbs ≤ d)) =
        (Finset.range (s + 1)).filter (fun j : ℕ ↦ d < (2 * (j : ℤ) - (s : ℤ)).natAbs) := by
      ext j; simp [not_le]
    rw [← hnot]
    linarith
  rw [hdiff, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 ^ s : ℝ)⁻¹)]
  calc (2 ^ s : ℝ)⁻¹ *
        |∑ j ∈ (Finset.range (s + 1)).filter (fun j : ℕ ↦ d < (2 * (j : ℤ) - (s : ℤ)).natAbs),
          (s.choose j : ℝ) * (T ℝ (2 * (j : ℤ) - (s : ℤ))).eval x|
      ≤ (2 ^ s : ℝ)⁻¹ *
        ∑ j ∈ (Finset.range (s + 1)).filter (fun j : ℕ ↦ d < (2 * (j : ℤ) - (s : ℤ)).natAbs),
          |(s.choose j : ℝ) * (T ℝ (2 * (j : ℤ) - (s : ℤ))).eval x| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (2 ^ s : ℝ)⁻¹ *
        ∑ j ∈ (Finset.range (s + 1)).filter (fun j : ℕ ↦ d < (2 * (j : ℤ) - (s : ℤ)).natAbs),
          (s.choose j : ℝ) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        calc (s.choose j : ℝ) * |(T ℝ (2 * (j : ℤ) - (s : ℤ))).eval x|
            ≤ (s.choose j : ℝ) * 1 :=
              mul_le_mul_of_nonneg_left (abs_eval_T_real_le_one _ hxabs) (Nat.cast_nonneg _)
          _ = (s.choose j : ℝ) := mul_one _
    _ ≤ 2 * Real.exp (-((d : ℝ) ^ 2) / (2 * s)) := binomial_tail_le_exp hs

/-! ### Lemma `lemma: exponential` (Sachdeva–Vishnoi / Gilyén et al. Corollary 64) -/

/-- Truncated polynomial approximating `exp(-β(1 - x))` with Taylor cutoff `t` and Chebyshev degree
cutoff `d`. -/
noncomputable def expApproxPoly (β : ℝ) (t d : ℕ) : ℝ[X] :=
  C (Real.exp (-β)) *
    ∑ s ∈ Finset.range (t + 1), C (β ^ s / (s.factorial : ℝ)) * truncMonomialPoly s d

theorem eval_expApproxPoly (β : ℝ) (t d : ℕ) (x : ℝ) :
    (expApproxPoly β t d).eval x = Real.exp (-β) *
      ∑ s ∈ Finset.range (t + 1), (β ^ s / (s.factorial : ℝ)) * (truncMonomialPoly s d).eval x := by
  simp [expApproxPoly, eval_finsetSum]

theorem natDegree_expApproxPoly_le (β : ℝ) (t d : ℕ) : (expApproxPoly β t d).natDegree ≤ d := by
  unfold expApproxPoly
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun s _ ↦ ?_⟩
  exact (Polynomial.natDegree_C_mul_le _ _).trans (natDegree_truncMonomialPoly_le s d)

/-- Quantitative error bound for `expApproxPoly β t d` on `[-1, 1]`. -/
theorem abs_exp_sub_expApproxPoly_le {β : ℝ} (hβ : 0 ≤ β) {t d : ℕ}
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |Real.exp (-β * (1 - x)) - (expApproxPoly β t d).eval x| ≤
      Real.exp (2 * β - ((t + 1 : ℕ) : ℝ)) + 2 * Real.exp (-((d : ℝ) ^ 2) / (2 * t)) := by
  have hxabs : |x| ≤ 1 := abs_le.mpr hx
  have hexp_split : Real.exp (-β * (1 - x)) = Real.exp (-β) * Real.exp (β * x) := by
    rw [← Real.exp_add]; congr 1; ring
  have hsum_bx : HasSum (fun s : ℕ ↦ (β * x) ^ s / (s.factorial : ℝ)) (Real.exp (β * x)) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (β * x)
  have hsplit := hsum_bx.summable.sum_add_tsum_nat_add (t + 1)
  rw [hsum_bx.tsum_eq] at hsplit
  rw [hexp_split, ← hsplit, eval_expApproxPoly, mul_add, add_sub_right_comm, ← mul_sub]
  have htail : |Real.exp (-β) * ∑' k : ℕ, (β * x) ^ (k + (t + 1)) / ((k + (t + 1)).factorial : ℝ)| ≤
      Real.exp (2 * β - ((t + 1 : ℕ) : ℝ)) := by
    have hsum_b : HasSum (fun n : ℕ ↦ β ^ n / (n.factorial : ℝ)) (Real.exp β) := by
      simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) β
    have hsumm1 : Summable (fun k : ℕ ↦ (β * x) ^ (k + (t + 1)) / ((k + (t + 1)).factorial : ℝ)) :=
      (summable_nat_add_iff (t + 1)).mpr hsum_bx.summable
    have hsumm2 : Summable (fun k : ℕ ↦ β ^ (t + 1 + k) / ((t + 1 + k).factorial : ℝ)) := by
      simpa [add_comm] using (summable_nat_add_iff (t + 1)).mpr hsum_b.summable
    have htsum_abs : |∑' k : ℕ, (β * x) ^ (k + (t + 1)) / ((k + (t + 1)).factorial : ℝ)| ≤
        ∑' k : ℕ, β ^ (t + 1 + k) / ((t + 1 + k).factorial : ℝ) := by
      have hterm_norm : ∀ k : ℕ,
          ‖(β * x) ^ (k + (t + 1)) / ((k + (t + 1)).factorial : ℝ)‖ ≤
            β ^ (t + 1 + k) / ((t + 1 + k).factorial : ℝ) := by
        intro k
        rw [Real.norm_eq_abs, abs_div, abs_pow, abs_mul, abs_of_nonneg hβ,
          show |(((k + (t + 1)).factorial : ℕ) : ℝ)| = _ from abs_of_nonneg (Nat.cast_nonneg _),
          add_comm k (t + 1)]
        refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
        exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
      have hsumm_norm : Summable (fun k : ℕ ↦
          ‖(β * x) ^ (k + (t + 1)) / ((k + (t + 1)).factorial : ℝ)‖) :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_norm hsumm2
      have h1 : ‖∑' k : ℕ, (β * x) ^ (k + (t + 1)) / ((k + (t + 1)).factorial : ℝ)‖ ≤
          ∑' k : ℕ, ‖(β * x) ^ (k + (t + 1)) / ((k + (t + 1)).factorial : ℝ)‖ :=
        norm_tsum_le_tsum_norm hsumm_norm
      rw [Real.norm_eq_abs] at h1
      exact h1.trans (hsumm_norm.tsum_le_tsum hterm_norm hsumm2)
    rw [abs_mul, abs_of_nonneg (le_of_lt (Real.exp_pos _))]
    calc Real.exp (-β) * |∑' k : ℕ, (β * x) ^ (k + (t + 1)) / ((k + (t + 1)).factorial : ℝ)|
        ≤ Real.exp (-β) * ∑' k : ℕ, β ^ (t + 1 + k) / ((t + 1 + k).factorial : ℝ) :=
          mul_le_mul_of_nonneg_left htsum_abs (le_of_lt (Real.exp_pos _))
      _ ≤ Real.exp (-β) * Real.exp (3 * β - ((t + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (exp_series_tail_le hβ (t + 1)) (le_of_lt (Real.exp_pos _))
      _ = Real.exp (2 * β - ((t + 1 : ℕ) : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
  have hcheb : |Real.exp (-β) *
        (∑ s ∈ Finset.range (t + 1), (β * x) ^ s / (s.factorial : ℝ) -
         ∑ s ∈ Finset.range (t + 1), (β ^ s / (s.factorial : ℝ)) *
           (truncMonomialPoly s d).eval x)| ≤
      2 * Real.exp (-((d : ℝ) ^ 2) / (2 * t)) := by
    rw [abs_mul, abs_of_nonneg (le_of_lt (Real.exp_pos _)), ← Finset.sum_sub_distrib]
    have hterm : ∀ s ∈ Finset.range (t + 1),
        |(β * x) ^ s / (s.factorial : ℝ) -
          β ^ s / (s.factorial : ℝ) * (truncMonomialPoly s d).eval x| ≤
        (β ^ s / (s.factorial : ℝ)) * (2 * Real.exp (-((d : ℝ) ^ 2) / (2 * t))) := by
      intro s hs_mem
      have hs_le : s ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs_mem)
      have hrew : (β * x) ^ s / (s.factorial : ℝ) -
          β ^ s / (s.factorial : ℝ) * (truncMonomialPoly s d).eval x =
          (β ^ s / (s.factorial : ℝ)) * (x ^ s - (truncMonomialPoly s d).eval x) := by
        rw [mul_pow]; ring
      rw [hrew, abs_mul, abs_of_nonneg (by positivity : 0 ≤ β ^ s / (s.factorial : ℝ))]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rcases Nat.eq_zero_or_pos s with rfl | hs_pos
      · have h0 : (truncMonomialPoly 0 d).eval x = 1 := by
          simp [eval_truncMonomialPoly, Finset.filter_singleton]
        rw [pow_zero, h0, sub_self, abs_zero]
        positivity
      · refine (abs_pow_sub_truncMonomialPoly_le hs_pos hx).trans ?_
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
        have hst : (s : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr hs_le
        have h1 : (d : ℝ) ^ 2 / (2 * (t : ℝ)) ≤ (d : ℝ) ^ 2 / (2 * (s : ℝ)) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
        rw [neg_div, neg_div]
        linarith
    have hsum_le_exp : ∑ s ∈ Finset.range (t + 1), β ^ s / (s.factorial : ℝ) ≤ Real.exp β := by
      have hsum_b : HasSum (fun n : ℕ ↦ β ^ n / (n.factorial : ℝ)) (Real.exp β) := by
        simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) β
      rw [← hsum_b.tsum_eq]
      exact hsum_b.summable.sum_le_tsum (Finset.range (t + 1)) fun n _ ↦ by positivity
    calc Real.exp (-β) * |∑ s ∈ Finset.range (t + 1),
          ((β * x) ^ s / (s.factorial : ℝ) -
            β ^ s / (s.factorial : ℝ) * (truncMonomialPoly s d).eval x)|
        ≤ Real.exp (-β) * ∑ s ∈ Finset.range (t + 1),
          |(β * x) ^ s / (s.factorial : ℝ) -
            β ^ s / (s.factorial : ℝ) * (truncMonomialPoly s d).eval x| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (le_of_lt (Real.exp_pos _))
      _ ≤ Real.exp (-β) * ∑ s ∈ Finset.range (t + 1),
          ((β ^ s / (s.factorial : ℝ)) * (2 * Real.exp (-((d : ℝ) ^ 2) / (2 * t)))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (le_of_lt (Real.exp_pos _))
      _ = (Real.exp (-β) * ∑ s ∈ Finset.range (t + 1), β ^ s / (s.factorial : ℝ)) *
          (2 * Real.exp (-((d : ℝ) ^ 2) / (2 * t))) := by rw [← Finset.sum_mul]; ring
      _ ≤ (Real.exp (-β) * Real.exp β) * (2 * Real.exp (-((d : ℝ) ^ 2) / (2 * t))) := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsum_le_exp (le_of_lt (Real.exp_pos _))) (by positivity)
      _ = 2 * Real.exp (-((d : ℝ) ^ 2) / (2 * t)) := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  calc |Real.exp (-β) * (∑ s ∈ Finset.range (t + 1), (β * x) ^ s / (s.factorial : ℝ) -
          ∑ s ∈ Finset.range (t + 1), (β ^ s / (s.factorial : ℝ)) *
            (truncMonomialPoly s d).eval x) +
        Real.exp (-β) * ∑' k : ℕ, (β * x) ^ (k + (t + 1)) / ((k + (t + 1)).factorial : ℝ)|
      ≤ |Real.exp (-β) * (∑ s ∈ Finset.range (t + 1), (β * x) ^ s / (s.factorial : ℝ) -
          ∑ s ∈ Finset.range (t + 1), (β ^ s / (s.factorial : ℝ)) *
            (truncMonomialPoly s d).eval x)| +
        |Real.exp (-β) * ∑' k : ℕ, (β * x) ^ (k + (t + 1)) / ((k + (t + 1)).factorial : ℝ)| :=
        abs_add_le _ _
    _ ≤ 2 * Real.exp (-((d : ℝ) ^ 2) / (2 * t)) + Real.exp (2 * β - ((t + 1 : ℕ) : ℝ)) :=
        add_le_add hcheb htail
    _ = Real.exp (2 * β - ((t + 1 : ℕ) : ℝ)) + 2 * Real.exp (-((d : ℝ) ^ 2) / (2 * t)) :=
        add_comm _ _

/-- **Lemma `lemma: exponential`** (`main.tex:212-216`, Sachdeva–Vishnoi 2014 / Gilyén et al. 2019
Corollary 64): for every `β > 0` and `ε ∈ (0, 1/2]`, there exists a real polynomial `P` of degree
`O(√(max(β, log(1/ε)) log(1/ε)))` uniformly approximating `exp(-β(1 - x))` on `[-1, 1]` within
`ε`. -/
theorem lemma_exponential {β ε : ℝ} (hβ : 0 < β) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ∃ P : ℝ[X],
      P.natDegree ≤ ⌈10 * Real.sqrt (max β (Real.log (1 / ε)) * Real.log (1 / ε))⌉₊ ∧
      ∀ x ∈ Set.Icc (-1 : ℝ) 1, |Real.exp (-β * (1 - x)) - P.eval x| ≤ ε := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hinv_ge : (2 : ℝ) ≤ 1 / ε := by
    rw [le_div_iff₀ hε0]; linarith
  have hL_ge : Real.log 2 ≤ Real.log (1 / ε) :=
    Real.log_le_log (by norm_num) hinv_ge
  have hL_pos : 0 < Real.log (1 / ε) := lt_of_lt_of_le hlog2_pos hL_ge
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
    have h := Real.exp_one_lt_d9
    have he2 : Real.exp (1 / 2 : ℝ) < 2 := by
      have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; norm_num
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have := Real.log_lt_log (Real.exp_pos _) he2
    rwa [Real.log_exp] at this
  set L : ℝ := Real.log (1 / ε)
  set M : ℝ := max β L
  have hM_ge_β : β ≤ M := le_max_left _ _
  have hM_ge_L : L ≤ M := le_max_right _ _
  have hM_gt : (1 / 2 : ℝ) < M := lt_of_lt_of_le (lt_of_lt_of_le hlog2_gt hL_ge) hM_ge_L
  set t : ℕ := ⌈2 * β + Real.log (2 / ε)⌉₊ + 1
  set d : ℕ := ⌈Real.sqrt (2 * (t : ℝ) * Real.log (4 / ε))⌉₊
  refine ⟨expApproxPoly β t d, ?_, ?_⟩
  · refine (natDegree_expApproxPoly_le β t d).trans ?_
    refine Nat.ceil_mono ?_
    have hlog2e : Real.log (2 / ε) ≤ 2 * L := by
      rw [show (2 / ε : ℝ) = 2 * (1 / ε) by ring, Real.log_mul (by norm_num) (by positivity)]
      linarith
    have hlog4e : Real.log (4 / ε) ≤ 3 * L := by
      rw [show (4 / ε : ℝ) = 2 * (2 * (1 / ε)) by ring,
        Real.log_mul (by norm_num) (by positivity), Real.log_mul (by norm_num) (by positivity)]
      linarith
    have ht_le : (t : ℝ) ≤ 8 * M := by
      have hlog_pos : 0 < Real.log (2 / ε) :=
        Real.log_pos (by rw [lt_div_iff₀ hε0]; linarith)
      have hceil : (⌈2 * β + Real.log (2 / ε)⌉₊ : ℝ) ≤ 2 * β + Real.log (2 / ε) + 1 :=
        le_of_lt (Nat.ceil_lt_add_one (by linarith))
      have ht_cast : (t : ℝ) = (⌈2 * β + Real.log (2 / ε)⌉₊ : ℝ) + 1 := by simp [t]
      linarith
    have hprod_le : 2 * (t : ℝ) * Real.log (4 / ε) ≤ 100 * (M * L) := by
      have h1 : 2 * (t : ℝ) ≤ 16 * M := by linarith
      have hM0 : 0 ≤ M := le_of_lt (lt_trans (by norm_num) hM_gt)
      calc 2 * (t : ℝ) * Real.log (4 / ε) ≤ (16 * M) * (3 * L) :=
            mul_le_mul h1 hlog4e
              (Real.log_nonneg (by rw [le_div_iff₀ hε0]; linarith)) (by positivity)
        _ = 48 * (M * L) := by ring
        _ ≤ 100 * (M * L) := by nlinarith [mul_nonneg hM0 (le_of_lt hL_pos)]
    calc Real.sqrt (2 * (t : ℝ) * Real.log (4 / ε))
        ≤ Real.sqrt (100 * (M * L)) := Real.sqrt_le_sqrt hprod_le
      _ = 10 * Real.sqrt (M * L) := by
          rw [Real.sqrt_mul (by norm_num), show (100 : ℝ) = 10 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
  · intro x hx
    have herr := abs_exp_sub_expApproxPoly_le (t := t) (d := d) (le_of_lt hβ) hx
    have ht_ge : 2 * β + Real.log (2 / ε) ≤ ((t + 1 : ℕ) : ℝ) := by
      have h1 : 2 * β + Real.log (2 / ε) ≤ (⌈2 * β + Real.log (2 / ε)⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈2 * β + Real.log (2 / ε)⌉₊ : ℝ) ≤ ((t + 1 : ℕ) : ℝ) := by
        simp [t]; linarith
      exact h1.trans h2
    have htail_le : Real.exp (2 * β - ((t + 1 : ℕ) : ℝ)) ≤ ε / 2 := by
      have h1 : 2 * β - ((t + 1 : ℕ) : ℝ) ≤ -Real.log (2 / ε) := by linarith
      calc Real.exp (2 * β - ((t + 1 : ℕ) : ℝ))
          ≤ Real.exp (-Real.log (2 / ε)) := Real.exp_le_exp.mpr h1
        _ = (2 / ε)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
        _ = ε / 2 := by field_simp [ne_of_gt hε0]
    have hd_ge : Real.sqrt (2 * (t : ℝ) * Real.log (4 / ε)) ≤ (d : ℝ) := Nat.le_ceil _
    have hd_sq : 2 * (t : ℝ) * Real.log (4 / ε) ≤ (d : ℝ) ^ 2 := by
      have hnn : 0 ≤ 2 * (t : ℝ) * Real.log (4 / ε) :=
        mul_nonneg (by positivity) (Real.log_nonneg (by rw [le_div_iff₀ hε0]; linarith))
      calc 2 * (t : ℝ) * Real.log (4 / ε)
          = (Real.sqrt (2 * (t : ℝ) * Real.log (4 / ε))) ^ 2 := (Real.sq_sqrt hnn).symm
        _ ≤ (d : ℝ) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hd_ge 2
    have hcheb_le : 2 * Real.exp (-((d : ℝ) ^ 2) / (2 * (t : ℝ))) ≤ ε / 2 := by
      have h2t : (0 : ℝ) < 2 * (t : ℝ) := by positivity
      have hexp_le : -((d : ℝ) ^ 2) / (2 * (t : ℝ)) ≤ -Real.log (4 / ε) := by
        rw [div_le_iff₀ h2t]
        linarith
      calc 2 * Real.exp (-((d : ℝ) ^ 2) / (2 * (t : ℝ)))
          ≤ 2 * Real.exp (-Real.log (4 / ε)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by norm_num)
        _ = 2 * (4 / ε)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
        _ = ε / 2 := by field_simp [ne_of_gt hε0]; ring
    linarith

/-! ### Even polynomial approximation of `cos(t x)` (`main.tex:562`, Gilyén et al. Lemma 57) -/

/-- Even truncated Maclaurin polynomial of `cos(t x)` of degree at most `2 * K`. -/
noncomputable def cosApproxPoly (t : ℝ) (K : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range K, C (((-1 : ℝ) ^ k * t ^ (2 * k)) / ((2 * k).factorial : ℝ)) * X ^ (2 * k)

theorem cosApproxPoly_even (t : ℝ) (K : ℕ) (x : ℝ) :
    (cosApproxPoly t K).eval (-x) = (cosApproxPoly t K).eval x := by
  simp only [cosApproxPoly, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show (-x) ^ (2 * k) = x ^ (2 * k) by rw [pow_mul, neg_sq, ← pow_mul]]

theorem natDegree_cosApproxPoly_le (t : ℝ) (K : ℕ) :
    (cosApproxPoly t K).natDegree ≤ 2 * K := by
  unfold cosApproxPoly
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun k hk ↦ ?_⟩
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  rw [Polynomial.natDegree_X_pow]
  have hlt : k < K := Finset.mem_range.mp hk
  omega

/-- **Cosine polynomial approximation** (`main.tex:562`, Gilyén et al. 2019 Lemma 57):
for any `t : ℝ` and `ε ∈ (0, 1/2]`, there exists an even polynomial `P` of degree `O(|t| +
log(1/ε))` uniformly approximating `cos(t x)` on `[-1, 1]` within `ε`. -/
theorem polyApprox_cos (t : ℝ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ∃ P : ℝ[X],
      (∀ x, P.eval (-x) = P.eval x) ∧
      P.natDegree ≤ 2 * (⌈(3 * |t| + Real.log (1 / ε)) / 2⌉₊ + 1) ∧
      ∀ x ∈ Set.Icc (-1 : ℝ) 1, |Real.cos (t * x) - P.eval x| ≤ ε := by
  set K : ℕ := ⌈(3 * |t| + Real.log (1 / ε)) / 2⌉₊ + 1
  refine ⟨cosApproxPoly t K, cosApproxPoly_even t K, natDegree_cosApproxPoly_le t K, ?_⟩
  intro x hx
  have hxabs : |x| ≤ 1 := abs_le.mpr hx
  have hcos := Real.hasSum_cos (t * x)
  have hsplit := hcos.summable.sum_add_tsum_nat_add K
  rw [hcos.tsum_eq] at hsplit
  have heval : (cosApproxPoly t K).eval x =
      ∑ k ∈ Finset.range K, (-1 : ℝ) ^ k * (t * x) ^ (2 * k) / ((2 * k).factorial : ℝ) := by
    simp only [cosApproxPoly, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_pow]; ring
  rw [← hsplit, heval, add_sub_cancel_left]
  have hsumm_cos : Summable (fun k : ℕ ↦
      (-1 : ℝ) ^ (k + K) * (t * x) ^ (2 * (k + K)) / ((2 * (k + K)).factorial : ℝ)) :=
    (summable_nat_add_iff K).mpr hcos.summable
  have hsum_abs : HasSum (fun n : ℕ ↦ |t| ^ n / (n.factorial : ℝ)) (Real.exp |t|) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) |t|
  have hsumm_tail : Summable (fun m : ℕ ↦ |t| ^ (2 * K + m) / ((2 * K + m).factorial : ℝ)) := by
    simpa [add_comm] using (summable_nat_add_iff (2 * K)).mpr hsum_abs.summable
  have htsum_le : |∑' k : ℕ, (-1 : ℝ) ^ (k + K) * (t * x) ^ (2 * (k + K)) /
        ((2 * (k + K)).factorial : ℝ)| ≤
      ∑' m : ℕ, |t| ^ (2 * K + m) / ((2 * K + m).factorial : ℝ) := by
    have hinj : Function.Injective (fun k : ℕ ↦ 2 * k) := fun a b (h : 2 * a = 2 * b) ↦ by omega
    have hsumm_even : Summable (fun k : ℕ ↦
        |t| ^ (2 * K + 2 * k) / ((2 * K + 2 * k).factorial : ℝ)) :=
      hsumm_tail.comp_injective hinj
    have hterm_norm : ∀ k : ℕ,
        ‖(-1 : ℝ) ^ (k + K) * (t * x) ^ (2 * (k + K)) / ((2 * (k + K)).factorial : ℝ)‖ ≤
          |t| ^ (2 * K + 2 * k) / ((2 * K + 2 * k).factorial : ℝ) := by
      intro k
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_pow, abs_mul,
        show |(((2 * (k + K)).factorial : ℕ) : ℝ)| = _ from abs_of_nonneg (Nat.cast_nonneg _),
        show 2 * (k + K) = 2 * K + 2 * k by omega]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      exact pow_le_pow_left₀ (by positivity) (by nlinarith [abs_nonneg t]) _
    have hsumm_norm : Summable (fun k : ℕ ↦
        ‖(-1 : ℝ) ^ (k + K) * (t * x) ^ (2 * (k + K)) / ((2 * (k + K)).factorial : ℝ)‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_norm hsumm_even
    have h1 : ‖∑' k : ℕ, (-1 : ℝ) ^ (k + K) * (t * x) ^ (2 * (k + K)) /
          ((2 * (k + K)).factorial : ℝ)‖ ≤
        ∑' k : ℕ, ‖(-1 : ℝ) ^ (k + K) * (t * x) ^ (2 * (k + K)) /
          ((2 * (k + K)).factorial : ℝ)‖ :=
      norm_tsum_le_tsum_norm hsumm_norm
    rw [Real.norm_eq_abs] at h1
    have h2 : ∑' k : ℕ, ‖(-1 : ℝ) ^ (k + K) * (t * x) ^ (2 * (k + K)) /
          ((2 * (k + K)).factorial : ℝ)‖ ≤
        ∑' k : ℕ, |t| ^ (2 * K + 2 * k) / ((2 * K + 2 * k).factorial : ℝ) :=
      hsumm_norm.tsum_le_tsum hterm_norm hsumm_even
    have h3 : ∑' k : ℕ, |t| ^ (2 * K + 2 * k) / ((2 * K + 2 * k).factorial : ℝ) ≤
        ∑' m : ℕ, |t| ^ (2 * K + m) / ((2 * K + m).factorial : ℝ) :=
      hsumm_even.tsum_le_tsum_of_inj (fun k ↦ 2 * k) hinj
        (fun m _ ↦ by positivity) (fun _ ↦ le_rfl) hsumm_tail
    exact h1.trans (h2.trans h3)
  have h2K_ge : 3 * |t| + Real.log (1 / ε) ≤ ((2 * K : ℕ) : ℝ) := by
    have hceil : (3 * |t| + Real.log (1 / ε)) / 2 ≤
        (⌈(3 * |t| + Real.log (1 / ε)) / 2⌉₊ : ℝ) := Nat.le_ceil _
    have hcast : ((2 * K : ℕ) : ℝ) = 2 * ((⌈(3 * |t| + Real.log (1 / ε)) / 2⌉₊ : ℝ) + 1) := by
      simp [K]
    linarith
  calc |∑' k : ℕ, (-1 : ℝ) ^ (k + K) * (t * x) ^ (2 * (k + K)) / ((2 * (k + K)).factorial : ℝ)|
      ≤ ∑' m : ℕ, |t| ^ (2 * K + m) / ((2 * K + m).factorial : ℝ) := htsum_le
    _ ≤ Real.exp (3 * |t| - ((2 * K : ℕ) : ℝ)) := exp_series_tail_le (abs_nonneg t) (2 * K)
    _ ≤ Real.exp (-Real.log (1 / ε)) := Real.exp_le_exp.mpr (by linarith)
    _ = ε := by rw [Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]

end Papers.arxiv_2407_11744
