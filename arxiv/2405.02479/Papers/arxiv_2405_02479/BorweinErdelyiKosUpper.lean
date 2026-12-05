module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Asadi, Krishnendu Chatterjee, Raimundo
   Saona, Jakub Svoboda, "Deterministic Sub-exponential Algorithm for Discounted-sum Games with
   Unary Weights", arXiv:2405.02479, https://arxiv.org/abs/2405.02479. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Roots
public import Papers.arxiv_2405_02479.PolynomialLowerBound
public import Papers.arxiv_2405_02479.PolynomialUpperBound

import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Borwein–Erdélyi–Kós (1999) Fixed-Order Root Upper Bound

Formalizes the upper-bound half of Theorem 4.1 (`borwein1999littlewood`, Section 4) of Asadi,
Chatterjee, Saona, and Svoboda (`arXiv:2405.02479`), proved unconditionally under standard Lean
axioms.

## Main results

* `Papers.arxiv_2405_02479.borwein_erdelyi_kos_upper_bound` (`Theorem 4.1(2)`): for fixed
  `k : ℕ` and all sufficiently large `N`, there exists `P ∈ ℤ[X]` of exact degree `N` with
  `{-1, 0, +1}` coefficients, root multiplicity `k` at `1`, and a real root `α ≠ 1` satisfying
  `|1 - α| ≤ 2^((k+1)(k+4)/2) / N^(k+2) + c₂ / N^(2k+3)`.
-/

public section

namespace Papers.arxiv_2405_02479

open Polynomial
open scoped BigOperators

/-- Sum of absolute coefficients of a real polynomial, bounding `|p.eval x|` on `[-1, 1]`. -/
private noncomputable def coeffL1Norm (p : ℝ[X]) : ℝ :=
  ∑ j ∈ Finset.range (p.natDegree + 1), |p.coeff j|

private lemma coeffL1Norm_nonneg (p : ℝ[X]) : 0 ≤ coeffL1Norm p :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

private lemma abs_eval_le_coeffL1Norm (p : ℝ[X]) {x : ℝ} (hx : |x| ≤ 1) :
    |p.eval x| ≤ coeffL1Norm p := by
  rw [Polynomial.eval_eq_sum_range]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [abs_mul, abs_pow]
  have hpow : |x| ^ j ≤ 1 := pow_le_one₀ (abs_nonneg x) hx
  calc
    |p.coeff j| * |x| ^ j ≤ |p.coeff j| * 1 := mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
    _ = |p.coeff j| := mul_one _

/-! ### Part 2: Upper Bound Construction -/

/-- Bernoulli lower bound on `1 - (1 - δ)^d` for `0 ≤ δ ≤ 1`:
`d * δ * (1 - d * δ) ≤ 1 - (1 - δ)^d`. -/
private lemma one_sub_pow_ge {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (d : ℕ) :
    (d : ℝ) * δ * (1 - (d : ℝ) * δ) ≤ 1 - (1 - δ) ^ d := by
  have h1d : 1 + (d : ℝ) * δ ≤ (1 + δ) ^ d := one_add_mul_le_pow (by linarith) d
  have h1d_pos : 0 < 1 + (d : ℝ) * δ := by positivity
  have hprod : (1 - δ) ^ d * (1 + (d : ℝ) * δ) ≤ 1 := by
    calc
      (1 - δ) ^ d * (1 + (d : ℝ) * δ)
        ≤ (1 - δ) ^ d * (1 + δ) ^ d :=
          mul_le_mul_of_nonneg_left h1d (pow_nonneg (by linarith) d)
      _ = (1 - δ ^ 2) ^ d := by rw [← mul_pow]; ring_nf
      _ ≤ 1 ^ d := pow_le_pow_left₀ (by nlinarith) (by nlinarith) d
      _ = 1 := one_pow d
  have hle : (1 - δ) ^ d ≤ 1 / (1 + (d : ℝ) * δ) := by
    rw [le_div_iff₀ h1d_pos]; exact hprod
  have hinv : (d : ℝ) * δ * (1 - (d : ℝ) * δ) ≤ 1 - 1 / (1 + (d : ℝ) * δ) := by
    have heq : 1 - 1 / (1 + (d : ℝ) * δ) = (d : ℝ) * δ / (1 + (d : ℝ) * δ) := by
      field_simp [h1d_pos.ne']
      ring
    rw [heq, le_div_iff₀ h1d_pos]
    have hcub : (d : ℝ) * δ * (1 - (d : ℝ) * δ) * (1 + (d : ℝ) * δ) =
        (d : ℝ) * δ - ((d : ℝ) * δ) ^ 3 := by ring
    have h3 : 0 ≤ ((d : ℝ) * δ) ^ 3 := by positivity
    linarith
  linarith

/-- Lower bound on `geomSumPoly d` evaluated at `1 - δ`:
`d * (1 - d * δ) ≤ (geomSumPoly d)(1 - δ)` for `0 < δ ≤ 1`. -/
private lemma geomSumPoly_eval_one_sub_ge {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (d : ℕ) :
    (d : ℝ) * (1 - (d : ℝ) * δ) ≤ ((geomSumPoly d).map (Int.castRingHom ℝ)).eval (1 - δ) := by
  have hmul := congrArg (fun p : ℤ[X] ↦ (p.map (Int.castRingHom ℝ)).eval (1 - δ))
    (geomSumPoly_mul_X_sub_one d)
  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_one, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one] at hmul
  have heq : δ * ((geomSumPoly d).map (Int.castRingHom ℝ)).eval (1 - δ) = 1 - (1 - δ) ^ d := by
    linarith
  have hge := one_sub_pow_ge hδ0.le hδ1 d
  nlinarith

/-- Inductive `{-1, 0, +1}` polynomial `unitOrderPoly k` with exact root multiplicity `k` at `1`
and unit `k`-th Taylor coefficient (`unitOrderQuot k (1) = 1`). -/
private noncomputable def unitOrderPoly : ℕ → ℤ[X]
  | 0 => 1
  | k + 1 =>
    let A := unitOrderPoly k
    let r := A.natDegree + 1
    A * (1 - Polynomial.X ^ (r + 1)) - Polynomial.X ^ (2 * r + 2) * A * (1 - Polynomial.X ^ r)

private noncomputable def unitOrderQuot : ℕ → ℤ[X]
  | 0 => 1
  | k + 1 =>
    let A := unitOrderPoly k
    let B := unitOrderQuot k
    let r := A.natDegree + 1
    B * (geomSumPoly (r + 1) - Polynomial.X ^ (2 * r + 2) * geomSumPoly r)

private lemma unitOrderPoly_spec (k : ℕ) :
    IsCoeffBounded (unitOrderPoly k) 1 ∧
    unitOrderPoly k = (1 - Polynomial.X) ^ k * unitOrderQuot k ∧
    (unitOrderQuot k).eval 1 = 1 := by
  induction k with
  | zero =>
    refine ⟨?_, by simp [unitOrderPoly, unitOrderQuot], by simp [unitOrderQuot]⟩
    rw [isCoeffBounded_iff]
    intro i
    unfold unitOrderPoly
    rw [Polynomial.coeff_one]
    split_ifs <;> norm_num
  | succ k ih =>
    rcases ih with ⟨hbd, hfac, hev⟩
    set A := unitOrderPoly k
    set B := unitOrderQuot k
    set r := A.natDegree + 1
    have hcoeff_zero : ∀ i : ℕ, r ≤ i → A.coeff i = 0 := fun i hi ↦
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    refine ⟨?_, ?_, ?_⟩
    · rw [isCoeffBounded_iff]
      intro i
      unfold unitOrderPoly
      dsimp only
      change |(A * (1 - Polynomial.X ^ (r + 1)) -
        Polynomial.X ^ (2 * r + 2) * A * (1 - Polynomial.X ^ r)).coeff i| ≤ 1
      have hexp : A * (1 - Polynomial.X ^ (r + 1)) -
            Polynomial.X ^ (2 * r + 2) * A * (1 - Polynomial.X ^ r) =
          A - Polynomial.X ^ (r + 1) * A - Polynomial.X ^ (2 * r + 2) * A +
            Polynomial.X ^ (3 * r + 2) * A := by
        have hpow : Polynomial.X ^ (2 * r + 2) * Polynomial.X ^ r =
            (Polynomial.X : ℤ[X]) ^ (3 * r + 2) := by
          rw [← pow_add]; congr 1; omega
        calc
          A * (1 - Polynomial.X ^ (r + 1)) -
              Polynomial.X ^ (2 * r + 2) * A * (1 - Polynomial.X ^ r)
            = A - Polynomial.X ^ (r + 1) * A - Polynomial.X ^ (2 * r + 2) * A +
                (Polynomial.X ^ (2 * r + 2) * Polynomial.X ^ r) * A := by ring
          _ = _ := by rw [hpow]
      rw [hexp, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_sub,
        Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_pow_mul']
      have hA_le : ∀ j : ℕ, |A.coeff j| ≤ 1 := (isCoeffBounded_iff A 1).mp hbd
      by_cases hi1 : i < r
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        simpa using hA_le i
      · rw [hcoeff_zero i (by omega)]
        by_cases hi2 : r + 1 ≤ i ∧ i < 2 * r + 1
        · rw [ite_eq_left hi2.1, ite_eq_right (by omega), ite_eq_right (by omega)]
          simpa using hA_le (i - (r + 1))
        · have ht2 : (if r + 1 ≤ i then A.coeff (i - (r + 1)) else 0) = 0 := by
            split_ifs with h
            · exact hcoeff_zero _ (by omega)
            · rfl
          rw [ht2]
          by_cases hi3 : 2 * r + 2 ≤ i ∧ i < 3 * r + 2
          · rw [ite_eq_left hi3.1, ite_eq_right (by omega)]
            simpa using hA_le (i - (2 * r + 2))
          · have ht3 : (if 2 * r + 2 ≤ i then A.coeff (i - (2 * r + 2)) else 0) = 0 := by
              split_ifs with h
              · exact hcoeff_zero _ (by omega)
              · rfl
            rw [ht3]
            split_ifs
            · simpa using hA_le (i - (3 * r + 2))
            · norm_num
    · unfold unitOrderPoly unitOrderQuot
      dsimp only
      have h1 : (1 : ℤ[X]) - Polynomial.X ^ (r + 1) = (1 - Polynomial.X) * geomSumPoly (r + 1) := by
        have := geomSumPoly_mul_X_sub_one (r + 1)
        linear_combination this
      have h2 : (1 : ℤ[X]) - Polynomial.X ^ r = (1 - Polynomial.X) * geomSumPoly r := by
        have := geomSumPoly_mul_X_sub_one r
        linear_combination this
      change A * (1 - Polynomial.X ^ (r + 1)) -
          Polynomial.X ^ (2 * r + 2) * A * (1 - Polynomial.X ^ r) =
        (1 - Polynomial.X) ^ (k + 1) *
          (B * (geomSumPoly (r + 1) - Polynomial.X ^ (2 * r + 2) * geomSumPoly r))
      rw [h1, h2, hfac, pow_succ]
      ring
    · unfold unitOrderQuot
      change (B * (geomSumPoly (r + 1) - Polynomial.X ^ (2 * r + 2) * geomSumPoly r)).eval 1 = 1
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        one_pow, one_mul, geomSumPoly_eval_one, hev]
      push_cast
      ring

/-- Helper polynomial `Q_k` for `k ≥ 2`:
`Q_2(z) = (1 - z)(1 - z^2)(1 - z^3)` (which has `{-1, 0, +1}` coefficients and degree `6`),
and for `k ≥ 2`, `Q_k(z) = Q_2(z) * ∏_{j=0}^{k-3} (1 - z^(7 * 2^j))`, giving
`(deg Q_k + 1)^(k+2) / (Q_k / (1 - z)^(k+1))(1) = (2401 / 3072) * 2^((k+1)(k+4)/2)`. -/
private noncomputable def bekBlockPoly (t : ℕ) : ℤ[X] :=
  (1 - Polynomial.X) * (1 - Polynomial.X ^ 2) * (1 - Polynomial.X ^ 3) *
    ∏ j ∈ Finset.range t, (1 - Polynomial.X ^ (7 * 2 ^ j))

private noncomputable def bekBlockQuot (t : ℕ) : ℤ[X] :=
  geomSumPoly 1 * geomSumPoly 2 * geomSumPoly 3 *
    ∏ j ∈ Finset.range t, geomSumPoly (7 * 2 ^ j)

private lemma bekBlockPoly_spec (t : ℕ) :
    IsCoeffBounded (bekBlockPoly t) 1 ∧
    (bekBlockPoly t).natDegree = 7 * 2 ^ t - 1 ∧
    bekBlockPoly t = (1 - Polynomial.X) ^ (t + 3) * bekBlockQuot t ∧
    (bekBlockQuot t).eval 1 = 6 * 7 ^ t * 2 ^ (t * (t - 1) / 2) := by
  induction t with
  | zero =>
    have hexp : bekBlockPoly 0 =
        1 - Polynomial.X - Polynomial.X ^ 2 + Polynomial.X ^ 4 +
          Polynomial.X ^ 5 - Polynomial.X ^ 6 := by
      unfold bekBlockPoly
      simp only [Finset.range_zero, Finset.prod_empty, mul_one]
      ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [isCoeffBounded_iff, hexp]
      intro d
      simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_one,
        Polynomial.coeff_X, Polynomial.coeff_X_pow]
      by_cases h0 : d = 0 <;> by_cases h1 : 1 = d <;> by_cases h2 : d = 2 <;>
        by_cases h4 : d = 4 <;> by_cases h5 : d = 5 <;> by_cases h6 : d = 6 <;>
        simp_all
    · rw [hexp]
      have hle : (1 - Polynomial.X - Polynomial.X ^ 2 + Polynomial.X ^ 4 +
          Polynomial.X ^ 5 - Polynomial.X ^ 6 : ℤ[X]).natDegree ≤ 6 := by
        refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun d hd ↦ ?_
        simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_one,
          Polynomial.coeff_X, Polynomial.coeff_X_pow]
        repeat rw [ite_eq_right (by omega)]
        ring
      have hge : 6 ≤ (1 - Polynomial.X - Polynomial.X ^ 2 + Polynomial.X ^ 4 +
          Polynomial.X ^ 5 - Polynomial.X ^ 6 : ℤ[X]).natDegree := by
        refine Polynomial.le_natDegree_of_ne_zero ?_
        simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_one,
          Polynomial.coeff_X, Polynomial.coeff_X_pow]
        norm_num
      omega
    · unfold bekBlockPoly bekBlockQuot
      simp only [Finset.range_zero, Finset.prod_empty, mul_one]
      have h1 : (1 : ℤ[X]) - Polynomial.X = (1 - Polynomial.X) * geomSumPoly 1 := by
        have := geomSumPoly_mul_X_sub_one 1; linear_combination this
      have h2 : (1 : ℤ[X]) - Polynomial.X ^ 2 = (1 - Polynomial.X) * geomSumPoly 2 := by
        have := geomSumPoly_mul_X_sub_one 2; linear_combination this
      have h3 : (1 : ℤ[X]) - Polynomial.X ^ 3 = (1 - Polynomial.X) * geomSumPoly 3 := by
        have := geomSumPoly_mul_X_sub_one 3; linear_combination this
      conv_lhs => rw [h1, h2, h3]
      ring
    · unfold bekBlockQuot
      simp [geomSumPoly_eval_one]
  | succ t ih =>
    rcases ih with ⟨hbd, hdeg, hfac, hev⟩
    have hstep : bekBlockPoly (t + 1) =
        bekBlockPoly t * (1 - Polynomial.X ^ (7 * 2 ^ t)) := by
      unfold bekBlockPoly
      rw [Finset.prod_range_succ]
      ring
    have hqstep : bekBlockQuot (t + 1) = bekBlockQuot t * geomSumPoly (7 * 2 ^ t) := by
      unfold bekBlockQuot
      rw [Finset.prod_range_succ]
      ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [isCoeffBounded_iff, hstep]
      intro d
      rw [mul_sub, mul_one, Polynomial.coeff_sub, mul_comm (bekBlockPoly t),
        Polynomial.coeff_X_pow_mul']
      have hbd_d := (isCoeffBounded_iff _ 1).mp hbd
      by_cases hlt : d < 7 * 2 ^ t
      · rw [ite_eq_right (by omega), sub_zero]
        exact hbd_d d
      · rw [ite_eq_left (by omega)]
        have hzero : (bekBlockPoly t).coeff d = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt
            (by have : 1 ≤ 2 ^ t := Nat.one_le_two_pow; omega)
        rw [hzero, zero_sub, abs_neg]
        exact hbd_d (d - 7 * 2 ^ t)
    · rw [hstep]
      have hne1 : bekBlockPoly t ≠ 0 := by
        intro h0
        have := congrArg Polynomial.natDegree h0
        rw [hdeg, Polynomial.natDegree_zero] at this
        have : 1 ≤ 2 ^ t := Nat.one_le_two_pow
        omega
      have hne2 : (1 : ℤ[X]) - Polynomial.X ^ (7 * 2 ^ t) ≠ 0 := by
        intro h0
        have := congrArg (fun p : ℤ[X] ↦ p.coeff 0) h0
        simp [Polynomial.coeff_X_pow] at this
      have hdeg2 : ((1 : ℤ[X]) - Polynomial.X ^ (7 * 2 ^ t)).natDegree = 7 * 2 ^ t := by
        have hpos : 0 < 7 * 2 ^ t := by positivity
        rw [sub_eq_add_neg, add_comm, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
        · simp
        · simp [hpos]
      rw [Polynomial.natDegree_mul hne1 hne2, hdeg, hdeg2]
      have : 1 ≤ 2 ^ t := Nat.one_le_two_pow
      rw [pow_succ]; omega
    · rw [hstep, hqstep, hfac]
      have h1 : (1 : ℤ[X]) - Polynomial.X ^ (7 * 2 ^ t) =
          (1 - Polynomial.X) * geomSumPoly (7 * 2 ^ t) := by
        have := geomSumPoly_mul_X_sub_one (7 * 2 ^ t)
        linear_combination this
      rw [h1, show t + 1 + 3 = (t + 3) + 1 by omega, pow_succ]
      ring
    · rw [hqstep, Polynomial.eval_mul, hev, geomSumPoly_eval_one]
      have hexp : t * (t - 1) / 2 + t = (t + 1) * t / 2 := by
        cases t with
        | zero => simp
        | succ t' =>
          have h1 : (t' + 1) * t' / 2 + (t' + 1) = ((t' + 1) * t' + 2 * (t' + 1)) / 2 := by omega
          have h2 : (t' + 1) * t' + 2 * (t' + 1) = (t' + 2) * (t' + 1) := by ring
          simpa [h2] using h1
      push_cast
      rw [← hexp, pow_add]
      ring

/-- Lower bound on `bekBlockQuot t` evaluated at `1 - δ` (`0 < δ ≤ 1`):
`(bekBlockQuot t)(1 - δ) ≥ (bekBlockQuot t)(1) * (1 - 7 * 2^t * δ)`. -/
private lemma bekBlockQuot_eval_ge (t : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    (((bekBlockQuot t).eval 1 : ℤ) : ℝ) * (1 - (7 * 2 ^ t : ℝ) * δ) ≤
      ((bekBlockQuot t).map (Int.castRingHom ℝ)).eval (1 - δ) := by
  have hprod_ge : ∀ (s : Finset ℕ) (f : ℕ → ℕ),
      (∏ j ∈ s, (f j : ℝ)) * (1 - (∑ j ∈ s, (f j : ℝ)) * δ) ≤
        ∏ j ∈ s, ((geomSumPoly (f j)).map (Int.castRingHom ℝ)).eval (1 - δ) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
      have hge_a := geomSumPoly_eval_one_sub_ge hδ0 hδ1 (f a)
      by_cases h1 : (f a : ℝ) * δ ≤ 1
      · by_cases h2 : (∑ j ∈ s, (f j : ℝ)) * δ ≤ 1
        · have hnn_a : 0 ≤ (f a : ℝ) * (1 - (f a : ℝ) * δ) := by
            have : 0 ≤ 1 - (f a : ℝ) * δ := by linarith
            positivity
          have hnn_s : 0 ≤ (∏ j ∈ s, (f j : ℝ)) * (1 - (∑ j ∈ s, (f j : ℝ)) * δ) := by
            have h1p : 0 ≤ ∏ j ∈ s, (f j : ℝ) := Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
            have h2p : 0 ≤ 1 - (∑ j ∈ s, (f j : ℝ)) * δ := by linarith
            positivity
          have hmul := mul_le_mul hge_a ih hnn_s (hnn_a.trans hge_a)
          have hlin : (1 - ((f a : ℝ) + ∑ j ∈ s, (f j : ℝ)) * δ) ≤
              (1 - (f a : ℝ) * δ) * (1 - (∑ j ∈ s, (f j : ℝ)) * δ) := by
            have hnn1 : 0 ≤ (f a : ℝ) * δ := by positivity
            have hnn2 : 0 ≤ (∑ j ∈ s, (f j : ℝ)) * δ := by
              have : 0 ≤ ∑ j ∈ s, (f j : ℝ) := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
              positivity
            nlinarith
          have hprod_nn : 0 ≤ (f a : ℝ) * ∏ j ∈ s, (f j : ℝ) := by
            have : 0 ≤ ∏ j ∈ s, (f j : ℝ) := Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
            positivity
          calc
            (f a : ℝ) * (∏ j ∈ s, (f j : ℝ)) * (1 - ((f a : ℝ) + ∑ j ∈ s, (f j : ℝ)) * δ)
              ≤ (f a : ℝ) * (∏ j ∈ s, (f j : ℝ)) *
                  ((1 - (f a : ℝ) * δ) * (1 - (∑ j ∈ s, (f j : ℝ)) * δ)) :=
                mul_le_mul_of_nonneg_left hlin hprod_nn
            _ = ((f a : ℝ) * (1 - (f a : ℝ) * δ)) *
                  ((∏ j ∈ s, (f j : ℝ)) * (1 - (∑ j ∈ s, (f j : ℝ)) * δ)) := by ring
            _ ≤ _ := hmul
        · push Not at h2
          have hneg : 1 - ((f a : ℝ) + ∑ j ∈ s, (f j : ℝ)) * δ ≤ 0 := by
            have : 0 ≤ (f a : ℝ) * δ := by positivity
            linarith
          have hprod_nn : 0 ≤ (f a : ℝ) * ∏ j ∈ s, (f j : ℝ) := by
            have : 0 ≤ ∏ j ∈ s, (f j : ℝ) := Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
            positivity
          have hrhs_nn : 0 ≤ ((geomSumPoly (f a)).map (Int.castRingHom ℝ)).eval (1 - δ) *
              ∏ j ∈ s, ((geomSumPoly (f j)).map (Int.castRingHom ℝ)).eval (1 - δ) := by
            have hev_nn : ∀ d : ℕ, 0 ≤ ((geomSumPoly d).map (Int.castRingHom ℝ)).eval (1 - δ) := by
              intro d
              have hmul := congrArg (fun p : ℤ[X] ↦ (p.map (Int.castRingHom ℝ)).eval (1 - δ))
                (geomSumPoly_mul_X_sub_one d)
              simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow,
                Polynomial.map_X, Polynomial.map_one, Polynomial.eval_mul, Polynomial.eval_sub,
                Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one] at hmul
              have hpow : (1 - δ) ^ d ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
              nlinarith
            exact mul_nonneg (hev_nn _) (Finset.prod_nonneg fun _ _ ↦ hev_nn _)
          exact (mul_nonpos_of_nonneg_of_nonpos hprod_nn hneg).trans hrhs_nn
      · push Not at h1
        have hneg : 1 - ((f a : ℝ) + ∑ j ∈ s, (f j : ℝ)) * δ ≤ 0 := by
          have : 0 ≤ (∑ j ∈ s, (f j : ℝ)) * δ := by
            have : 0 ≤ ∑ j ∈ s, (f j : ℝ) := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
            positivity
          linarith
        have hprod_nn : 0 ≤ (f a : ℝ) * ∏ j ∈ s, (f j : ℝ) := by
          have : 0 ≤ ∏ j ∈ s, (f j : ℝ) := Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
          positivity
        have hrhs_nn : 0 ≤ ((geomSumPoly (f a)).map (Int.castRingHom ℝ)).eval (1 - δ) *
            ∏ j ∈ s, ((geomSumPoly (f j)).map (Int.castRingHom ℝ)).eval (1 - δ) := by
          have hev_nn : ∀ d : ℕ, 0 ≤ ((geomSumPoly d).map (Int.castRingHom ℝ)).eval (1 - δ) := by
            intro d
            have hmul := congrArg (fun p : ℤ[X] ↦ (p.map (Int.castRingHom ℝ)).eval (1 - δ))
              (geomSumPoly_mul_X_sub_one d)
            simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow,
              Polynomial.map_X, Polynomial.map_one, Polynomial.eval_mul, Polynomial.eval_sub,
              Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one] at hmul
            have hpow : (1 - δ) ^ d ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
            nlinarith
          exact mul_nonneg (hev_nn _) (Finset.prod_nonneg fun _ _ ↦ hev_nn _)
        exact (mul_nonpos_of_nonneg_of_nonpos hprod_nn hneg).trans hrhs_nn
  -- Apply hprod_ge to the t + 3 factors: 1, 2, 3, and 7 * 2^j (j < t)
  let f : ℕ → ℕ := fun j ↦
    if j = 0 then 1 else if j = 1 then 2 else if j = 2 then 3 else 7 * 2 ^ (j - 3)
  have h3 : Finset.range (t + 3) = Finset.range 3 ∪ Finset.Ico 3 (t + 3) := by
    ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range 3) (Finset.Ico 3 (t + 3)) :=
    Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
      simp only [Finset.mem_range, Finset.mem_Ico] at hj1 hj2; omega
  have hIco_bij : ∀ {α : Type} [CommMonoid α] (g : ℕ → α),
      ∏ j ∈ Finset.Ico 3 (t + 3), g (f j) = ∏ j ∈ Finset.range t, g (7 * 2 ^ j) := by
    intro α _ g
    refine Finset.prod_bij (fun j _ ↦ j - 3) ?_ ?_ ?_ ?_
    · intro j hj; exact Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hj; omega)
    · intro j₁ hj₁ j₂ hj₂ h; have := Finset.mem_Ico.mp hj₁; have := Finset.mem_Ico.mp hj₂; omega
    · intro j hj
      exact ⟨j + 3, Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩,
        by omega⟩
    · intro j hj
      have hge3 : 3 ≤ j := (Finset.mem_Ico.mp hj).1
      simp [f, show j ≠ 0 by omega, show j ≠ 1 by omega, show j ≠ 2 by omega]
  have hsum_f : ∑ j ∈ Finset.range (t + 3), (f j : ℝ) ≤ 7 * (2 : ℝ) ^ t := by
    have hsplit : ∑ j ∈ Finset.range (t + 3), (f j : ℝ) =
        6 + ∑ j ∈ Finset.range t, (7 * (2 : ℝ) ^ j) := by
      rw [h3, Finset.sum_union hdisj]
      congr 1
      · simp [Finset.sum_range_succ, f]; norm_num
      · refine Finset.sum_bij (fun j _ ↦ j - 3) ?_ ?_ ?_ ?_
        · intro j hj; exact Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hj; omega)
        · intro j₁ hj₁ j₂ hj₂ h; have := Finset.mem_Ico.mp hj₁; have := Finset.mem_Ico.mp hj₂; omega
        · intro j hj
          exact ⟨j + 3, Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩,
            by omega⟩
        · intro j hj
          have hge3 : 3 ≤ j := (Finset.mem_Ico.mp hj).1
          simp [f, show j ≠ 0 by omega, show j ≠ 1 by omega, show j ≠ 2 by omega]
    rw [hsplit, ← Finset.mul_sum, geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
    linarith
  have hprod_val :
      (∏ j ∈ Finset.range (t + 3), (f j : ℝ)) = (((bekBlockQuot t).eval 1 : ℤ) : ℝ) := by
    rw [h3, Finset.prod_union hdisj]
    unfold bekBlockQuot
    simp only [Polynomial.eval_mul, Polynomial.eval_prod, geomSumPoly_eval_one, Int.cast_mul,
      Int.cast_prod, Int.cast_natCast]
    congr 1
    · simp [Finset.prod_range_succ, f]
    · simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
        hIco_bij (fun n : ℕ ↦ (n : ℝ))
  have hprod_eval :
      (∏ j ∈ Finset.range (t + 3), ((geomSumPoly (f j)).map (Int.castRingHom ℝ)).eval (1 - δ)) =
        ((bekBlockQuot t).map (Int.castRingHom ℝ)).eval (1 - δ) := by
    rw [h3, Finset.prod_union hdisj]
    unfold bekBlockQuot
    simp only [Polynomial.map_mul, Polynomial.map_prod, Polynomial.eval_mul, Polynomial.eval_prod]
    congr 1
    · simp [Finset.prod_range_succ, f]
    · exact hIco_bij (fun n : ℕ ↦ ((geomSumPoly n).map (Int.castRingHom ℝ)).eval (1 - δ))
  have hmain := hprod_ge (Finset.range (t + 3)) f
  rw [hprod_val, hprod_eval] at hmain
  have hval_nn : 0 ≤ (((bekBlockQuot t).eval 1 : ℤ) : ℝ) := by
    rw [← hprod_val]; exact Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hsub_le : 1 - (7 * (2 : ℝ) ^ t) * δ ≤ 1 - (∑ j ∈ Finset.range (t + 3), (f j : ℝ)) * δ := by
    nlinarith
  exact (mul_le_mul_of_nonneg_left hsub_le hval_nn).trans hmain

/-- Exact root multiplicity at `1` when `P = (1 - X)^k * G` and `G(1) ≠ 0`. -/
private lemma rootMultiplicity_one_of_one_sub_X_mul {P G : ℤ[X]} {k : ℕ}
    (hfac : P = (1 - Polynomial.X) ^ k * G) (hG1 : G.eval 1 ≠ 0) :
    P.rootMultiplicity 1 = k := by
  have hP0 : P ≠ 0 := by
    intro h0
    have hG0 : G = 0 := by
      have h1 : (1 - Polynomial.X : ℤ[X]) ^ k ≠ 0 := by
        apply pow_ne_zero
        intro h
        have := congrArg (fun p : ℤ[X] ↦ p.coeff 0) h
        simp at this
      exact (mul_eq_zero.mp (hfac.symm.trans h0)).resolve_left h1
    exact hG1 (by simp [hG0])
  have hsign : (1 - Polynomial.X : ℤ[X]) ^ k =
      Polynomial.C ((-1 : ℤ) ^ k) * (Polynomial.X - Polynomial.C 1) ^ k := by
    rw [show (1 - Polynomial.X : ℤ[X]) = Polynomial.C (-1 : ℤ) * (Polynomial.X - Polynomial.C 1) by
      simp, mul_pow, Polynomial.C_pow]
  have hdvd : (Polynomial.X - Polynomial.C (1 : ℤ)) ^ k ∣ P :=
    ⟨Polynomial.C ((-1 : ℤ) ^ k) * G, by rw [hfac, hsign]; ring⟩
  have hndvd : ¬(Polynomial.X - Polynomial.C (1 : ℤ)) ^ (k + 1) ∣ P := by
    rintro ⟨R, hR⟩
    have hmul : (Polynomial.X - Polynomial.C (1 : ℤ)) ^ k *
          (Polynomial.C ((-1 : ℤ) ^ k) * G) =
        (Polynomial.X - Polynomial.C (1 : ℤ)) ^ k *
          ((Polynomial.X - Polynomial.C 1) * R) := by
      rw [pow_succ] at hR
      calc
        _ = P := by rw [hfac, hsign]; ring
        _ = _ := by rw [hR]; ring
    have hne : (Polynomial.X - Polynomial.C (1 : ℤ)) ^ k ≠ 0 :=
      pow_ne_zero k (Polynomial.X_sub_C_ne_zero 1)
    have heq := mul_left_cancel₀ hne hmul
    have hev := congrArg (Polynomial.eval 1) heq
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X,
      sub_self, zero_mul] at hev
    rcases mul_eq_zero.mp hev with h1 | h2
    · exact (pow_ne_zero k (by decide : (-1 : ℤ) ≠ 0)) h1
    · exact hG1 h2
  have hge := (Polynomial.le_rootMultiplicity_iff hP0).mpr hdvd
  have hlt : P.rootMultiplicity 1 < k + 1 := by
    by_contra hle
    push Not at hle
    exact hndvd ((pow_dvd_pow _ hle).trans (Polynomial.pow_rootMultiplicity_dvd P 1))
  omega

/-- `k = 0` case of Theorem 4.1(2): `P(x) = 1 - x (1 - x^{d₁}) geomSumPoly d₀`. -/
private lemma borwein_erdelyi_kos_upper_bound_zero :
    ∃ (N₀ : ℕ) (c₂ : ℝ), 0 ≤ c₂ ∧
      ∀ N ≥ N₀, ∃ (P : ℤ[X]) (α : ℝ),
        P.natDegree = N ∧ IsCoeffBounded P 1 ∧ P.rootMultiplicity 1 = 0 ∧
        (P.map (Int.castRingHom ℝ)).eval α = 0 ∧ α ≠ 1 ∧
        |1 - α| ≤ (2 : ℝ) ^ ((0 + 1) * (0 + 4) / 2) / (N : ℝ) ^ (0 + 2) +
          c₂ / (N : ℝ) ^ (2 * 0 + 3) := by
  refine ⟨40, 64, by norm_num, fun N hN ↦ ?_⟩
  set d₀ : ℕ := N / 2
  set d₁ : ℕ := N - d₀
  have hd₀_pos : 0 < d₀ := by omega
  have hd₁_ge : d₀ ≤ d₁ := by omega
  have hd_sum : d₀ + d₁ = N := by omega
  set P : ℤ[X] := 1 - Polynomial.X * (1 - Polynomial.X ^ d₁) * geomSumPoly d₀
  have hcoeff_geom : ∀ i : ℕ, (geomSumPoly d₀).coeff i = if i < d₀ then 1 else 0 := by
    intro i
    have h1 := coeff_comp_X_pow_mul_geomSumPoly (1 : ℤ[X]) hd₀_pos i
    simp only [Polynomial.one_comp, one_mul, Polynomial.coeff_one] at h1
    rw [h1]
    by_cases hi : i < d₀
    · rw [ite_eq_left hi, ite_eq_left (Nat.div_eq_of_lt hi)]
    · rw [ite_eq_right hi, ite_eq_right (by
        intro h0; exact hi ((Nat.div_eq_zero_iff_lt hd₀_pos).mp h0))]
  have hP_bd : IsCoeffBounded P 1 := by
    rw [isCoeffBounded_iff]
    intro i
    have hexp : P = 1 - Polynomial.X * geomSumPoly d₀ +
        Polynomial.X ^ (d₁ + 1) * geomSumPoly d₀ := by
      dsimp only [P]; rw [pow_succ']; ring
    rw [hexp, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
      Polynomial.coeff_X_pow_mul']
    cases i with
    | zero => simp
    | succ i' =>
      rw [ite_eq_right (Nat.succ_ne_zero i'), Polynomial.coeff_X_mul, hcoeff_geom i']
      by_cases h1 : i' < d₀
      · rw [ite_eq_left h1, ite_eq_right (by omega)]
        norm_num
      · rw [ite_eq_right h1]
        split_ifs with h2
        · rw [hcoeff_geom (i' + 1 - (d₁ + 1))]
          split_ifs <;> norm_num
        · norm_num
  have hP_deg : P.natDegree = N := by
    have hexp : P = 1 - Polynomial.X * geomSumPoly d₀ +
        Polynomial.X ^ (d₁ + 1) * geomSumPoly d₀ := by
      dsimp only [P]; rw [pow_succ']; ring
    apply le_antisymm
    · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ ?_
      rw [hexp, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
        Polynomial.coeff_X_pow_mul']
      cases i with
      | zero => omega
      | succ i' =>
        rw [ite_eq_right (Nat.succ_ne_zero i'), Polynomial.coeff_X_mul, hcoeff_geom i',
          ite_eq_right (by omega), ite_eq_left (by omega), hcoeff_geom, ite_eq_right (by omega)]
        ring
    · refine Polynomial.le_natDegree_of_ne_zero ?_
      rw [hexp, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
        Polynomial.coeff_X_pow_mul']
      have hNsucc : N = (N - 1) + 1 := by omega
      rw [hNsucc, ite_eq_right (Nat.succ_ne_zero _), Polynomial.coeff_X_mul, hcoeff_geom,
        ite_eq_right (by omega), ite_eq_left (by omega), hcoeff_geom, ite_eq_left (by omega)]
      norm_num
  have hP1 : P.eval 1 = 1 := by simp [P]
  have hmult : P.rootMultiplicity 1 = 0 :=
    rootMultiplicity_one_of_one_sub_X_mul (G := P) (by simp) (by rw [hP1]; decide)
  have hN_r : (40 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  set δ : ℝ := 4 / (N : ℝ) ^ 2 + 64 / (N : ℝ) ^ 3
  have hδ_pos : 0 < δ := by positivity
  have hδ_le1 : δ ≤ 1 := by
    have h1 : 4 / (N : ℝ) ^ 2 ≤ 4 / 40 ^ 2 := by gcongr
    have h2 : 64 / (N : ℝ) ^ 3 ≤ 64 / 40 ^ 3 := by gcongr
    dsimp only [δ]; linarith
  have hP_neg : (P.map (Int.castRingHom ℝ)).eval (1 - δ) < 0 := by
    have hev : (P.map (Int.castRingHom ℝ)).eval (1 - δ) =
        1 - (1 - δ) * (1 - (1 - δ) ^ d₁) *
          ((geomSumPoly d₀).map (Int.castRingHom ℝ)).eval (1 - δ) := by
      simp [P]
    rw [hev]
    have h1 := one_sub_pow_ge hδ_pos.le hδ_le1 d₁
    have h2 := geomSumPoly_eval_one_sub_ge hδ_pos hδ_le1 d₀
    have hd₀_r : (d₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show d₀ ≤ N by omega)
    have hd₁_r : (d₁ : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show d₁ ≤ N by omega)
    have hd_prod : ((N : ℝ) ^ 2 - 1) / 4 ≤ (d₀ : ℝ) * (d₁ : ℝ) := by
      have hnat1 : N ^ 2 ≤ 4 * (d₀ * d₁) + 1 := by
        have : d₁ = d₀ ∨ d₁ = d₀ + 1 := by omega
        rcases this with h | h <;> nlinarith
      have hnat : N ^ 2 - 1 ≤ 4 * (d₀ * d₁) := by omega
      have hcast : ((N ^ 2 - 1 : ℕ) : ℝ) ≤ (4 * (d₀ * d₁) : ℕ) := by exact_mod_cast hnat
      rw [Nat.cast_sub (by nlinarith : 1 ≤ N ^ 2)] at hcast
      push_cast at hcast
      linarith
    have hNδ_le : ((N : ℝ) + 1) * δ ≤ 6 / (N : ℝ) := by
      dsimp only [δ]
      have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
      rw [le_div_iff₀ hNpos]
      have heq : ((N : ℝ) + 1) * (4 / (N : ℝ) ^ 2 + 64 / (N : ℝ) ^ 3) * (N : ℝ) =
          4 + 68 / (N : ℝ) + 64 / (N : ℝ) ^ 2 := by
        field_simp [hNpos.ne']; ring
      rw [heq]
      have h1' : 68 / (N : ℝ) ≤ 68 / 40 := by gcongr
      have h2' : 64 / (N : ℝ) ^ 2 ≤ 64 / 40 ^ 2 := by gcongr
      linarith
    have h6N_le1 : 6 / (N : ℝ) ≤ 1 := by
      have : 6 / (N : ℝ) ≤ 6 / 40 := by gcongr
      linarith
    have hfac1_nn : 0 ≤ (d₁ : ℝ) * δ * (1 - (d₁ : ℝ) * δ) := by
      have h1 : (d₁ : ℝ) * δ ≤ ((N : ℝ) + 1) * δ :=
        mul_le_mul_of_nonneg_right (by linarith) hδ_pos.le
      have : 0 ≤ 1 - (d₁ : ℝ) * δ := by linarith
      positivity
    have hfac2_nn : 0 ≤ (d₀ : ℝ) * (1 - (d₀ : ℝ) * δ) := by
      have h1 : (d₀ : ℝ) * δ ≤ ((N : ℝ) + 1) * δ :=
        mul_le_mul_of_nonneg_right (by linarith) hδ_pos.le
      have : 0 ≤ 1 - (d₀ : ℝ) * δ := by linarith
      positivity
    have hprod_ge :
        (1 - δ) * ((d₁ : ℝ) * δ * (1 - (d₁ : ℝ) * δ)) * ((d₀ : ℝ) * (1 - (d₀ : ℝ) * δ)) ≤
          (1 - δ) * (1 - (1 - δ) ^ d₁) *
            ((geomSumPoly d₀).map (Int.castRingHom ℝ)).eval (1 - δ) := by
      have h12 := mul_le_mul h1 h2 hfac2_nn (hfac1_nn.trans h1)
      have hmul := mul_le_mul_of_nonneg_left h12 (by linarith : 0 ≤ 1 - δ)
      linarith
    have hlin3 :
        1 - ((N : ℝ) + 1) * δ ≤ (1 - δ) * (1 - (d₁ : ℝ) * δ) * (1 - (d₀ : ℝ) * δ) := by
      have hsum : (d₀ : ℝ) + (d₁ : ℝ) = (N : ℝ) := by exact_mod_cast hd_sum
      have h1m : 0 ≤ 1 - (d₀ : ℝ) * δ := by
        have : (d₀ : ℝ) * δ ≤ ((N : ℝ) + 1) * δ :=
          mul_le_mul_of_nonneg_right (by linarith) hδ_pos.le
        linarith
      have h12 : 1 - (1 + (d₁ : ℝ)) * δ ≤ (1 - δ) * (1 - (d₁ : ℝ) * δ) := by
        have : 0 ≤ δ * ((d₁ : ℝ) * δ) := by positivity
        linarith [show (1 - δ) * (1 - (d₁ : ℝ) * δ) =
          1 - (1 + (d₁ : ℝ)) * δ + δ * ((d₁ : ℝ) * δ) by ring]
      have h123 : (1 - (1 + (d₁ : ℝ)) * δ) * (1 - (d₀ : ℝ) * δ) ≤
          (1 - δ) * (1 - (d₁ : ℝ) * δ) * (1 - (d₀ : ℝ) * δ) :=
        mul_le_mul_of_nonneg_right h12 h1m
      have hnn : 0 ≤ (1 + (d₁ : ℝ)) * δ * ((d₀ : ℝ) * δ) := by positivity
      have hexp : (1 - (1 + (d₁ : ℝ)) * δ) * (1 - (d₀ : ℝ) * δ) =
          1 - ((N : ℝ) + 1) * δ + (1 + (d₁ : ℝ)) * δ * ((d₀ : ℝ) * δ) := by
        rw [← hsum]; ring
      linarith
    have hgt1 : 1 < (d₀ : ℝ) * (d₁ : ℝ) * δ * (1 - ((N : ℝ) + 1) * δ) := by
      have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
      have hterm1 : (1 - 1 / (N : ℝ) ^ 2) * (1 + 16 / (N : ℝ)) ≤ (d₀ : ℝ) * (d₁ : ℝ) * δ := by
        have heq : (1 - 1 / (N : ℝ) ^ 2) * (1 + 16 / (N : ℝ)) =
            ((N : ℝ) ^ 2 - 1) / 4 * δ := by
          dsimp only [δ]; field_simp [hNpos.ne']; ring
        rw [heq]
        exact mul_le_mul_of_nonneg_right hd_prod hδ_pos.le
      have hterm2 : 1 - 6 / (N : ℝ) ≤ 1 - ((N : ℝ) + 1) * δ := by linarith
      have h1m6 : 0 ≤ 1 - 6 / (N : ℝ) := by linarith
      have hmul : (1 - 1 / (N : ℝ) ^ 2) * (1 + 16 / (N : ℝ)) * (1 - 6 / (N : ℝ)) ≤
          (d₀ : ℝ) * (d₁ : ℝ) * δ * (1 - ((N : ℝ) + 1) * δ) :=
        mul_le_mul hterm1 hterm2 h1m6 (by positivity)
      have hexp_gt : 1 < (1 - 1 / (N : ℝ) ^ 2) * (1 + 16 / (N : ℝ)) * (1 - 6 / (N : ℝ)) := by
        have hN3_pos : (0 : ℝ) < (N : ℝ) ^ 3 := by positivity
        have hdiff : (1 - 1 / (N : ℝ) ^ 2) * (1 + 16 / (N : ℝ)) * (1 - 6 / (N : ℝ)) - 1 =
            (10 * (N : ℝ) ^ 2 - 97 * (N : ℝ) - 10 + 96 / (N : ℝ)) / (N : ℝ) ^ 3 := by
          field_simp [hNpos.ne']; ring
        have h40 : 40 * (N : ℝ) ≤ (N : ℝ) ^ 2 := by
          rw [sq]; exact mul_le_mul_of_nonneg_right hN_r hNpos.le
        have h96 : 0 < 96 / (N : ℝ) := by positivity
        have hnum : 0 < 10 * (N : ℝ) ^ 2 - 97 * (N : ℝ) - 10 + 96 / (N : ℝ) := by
          linarith only [h40, hN_r, h96]
        have hpos := div_pos hnum hN3_pos
        linarith only [hdiff, hpos]
      linarith only [hmul, hexp_gt]
    have hrearr :
        (1 - δ) * ((d₁ : ℝ) * δ * (1 - (d₁ : ℝ) * δ)) * ((d₀ : ℝ) * (1 - (d₀ : ℝ) * δ)) =
          (d₀ : ℝ) * (d₁ : ℝ) * δ * ((1 - δ) * (1 - (d₁ : ℝ) * δ) * (1 - (d₀ : ℝ) * δ)) := by
      ring
    have hmul_lin := mul_le_mul_of_nonneg_left hlin3 (by positivity : 0 ≤ (d₀ : ℝ) * (d₁ : ℝ) * δ)
    linarith
  have hP_pos : 0 < (P.map (Int.castRingHom ℝ)).eval 1 := by
    rw [← map_one (Int.castRingHom ℝ), Polynomial.eval_map_apply, hP1]; simp
  obtain ⟨α, hα_mem, hα_root⟩ := intermediate_value_Icc (by linarith : 1 - δ ≤ 1)
    (P.map (Int.castRingHom ℝ)).continuous.continuousOn ⟨hP_neg.le, hP_pos.le⟩
  have hα_ne1 : α ≠ 1 := by
    intro h1; rw [h1] at hα_root; linarith
  refine ⟨P, α, hP_deg, hP_bd, hmult, hα_root, hα_ne1, ?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr hα_mem.2)]
  have hle : 1 - α ≤ δ := by linarith [hα_mem.1]
  convert hle using 1
  dsimp only [δ]
  norm_num

/-- `k = 1` case of Theorem 4.1(2):
`P(x) = -x^{d₀-1} (1 - x) + (geomSumPoly d₀)(1 - x^{d₁})(1 - x^{d₂})`. -/
private lemma borwein_erdelyi_kos_upper_bound_one :
    ∃ (N₀ : ℕ) (c₂ : ℝ), 0 ≤ c₂ ∧
      ∀ N ≥ N₀, ∃ (P : ℤ[X]) (α : ℝ),
        P.natDegree = N ∧ IsCoeffBounded P 1 ∧ P.rootMultiplicity 1 = 1 ∧
        (P.map (Int.castRingHom ℝ)).eval α = 0 ∧ α ≠ 1 ∧
        |1 - α| ≤ (2 : ℝ) ^ ((1 + 1) * (1 + 4) / 2) / (N : ℝ) ^ (1 + 2) +
          c₂ / (N : ℝ) ^ (2 * 1 + 3) := by
  refine ⟨40, 2048, by norm_num, fun N hN ↦ ?_⟩
  set m : ℕ := N / 4
  set r : ℕ := N % 4
  set d₀ : ℕ := if r = 3 then m + 1 else m
  set d₁ : ℕ := if 2 ≤ r then m + 1 else m
  set d₂ : ℕ := if r = 0 then 2 * m + 1 else 2 * m + 2
  have hm_ge : 10 ≤ m := by omega
  have hd₀_pos : 0 < d₀ := by dsimp only [d₀]; split_ifs <;> omega
  have hd₁_ge : d₀ ≤ d₁ := by dsimp only [d₀, d₁]; split_ifs <;> omega
  have hd₂_ge : d₀ + d₁ ≤ d₂ := by dsimp only [d₀, d₁, d₂]; split_ifs <;> omega
  have hsum_d : d₀ + d₁ + d₂ = N + 1 := by
    have hr : N = 4 * m + r ∧ r < 4 := ⟨by omega, Nat.mod_lt N (by decide)⟩
    dsimp only [d₀, d₁, d₂]
    split_ifs <;> omega
  have hprod_ge : (N : ℝ) ^ 3 / 32 ≤ (d₀ : ℝ) * (d₁ : ℝ) * (d₂ : ℝ) := by
    have hr : N = 4 * m + r ∧ r < 4 := ⟨by omega, Nat.mod_lt N (by decide)⟩
    have hnat : N ^ 3 ≤ 32 * (d₀ * d₁ * d₂) := by
      dsimp only [d₀, d₁, d₂]
      have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
      rcases hr_cases with hr0 | hr1 | hr2 | hr3
      · have hN' : N = 4 * m := by omega
        rw [hN']; simp only [hr0, ↓reduceIte, show ¬(2 ≤ 0) by decide, show (0 : ℕ) ≠ 3 by decide]
        nlinarith
      · have hN' : N = 4 * m + 1 := by omega
        rw [hN']; simp only [hr1, show (1 : ℕ) ≠ 0 by decide, show ¬(2 ≤ 1) by decide,
          show (1 : ℕ) ≠ 3 by decide, ↓reduceIte]
        nlinarith
      · have hN' : N = 4 * m + 2 := by omega
        rw [hN']; simp only [hr2, show (2 : ℕ) ≠ 0 by decide, show 2 ≤ 2 by decide,
          show (2 : ℕ) ≠ 3 by decide, ↓reduceIte]
        nlinarith
      · have hN' : N = 4 * m + 3 := by omega
        rw [hN']; simp only [hr3, show (3 : ℕ) ≠ 0 by decide, show 2 ≤ 3 by decide, ↓reduceIte]
        nlinarith
    have hcast : ((N ^ 3 : ℕ) : ℝ) ≤ (32 * (d₀ * d₁ * d₂) : ℕ) := by exact_mod_cast hnat
    push_cast at hcast
    linarith
  set Q : ℤ[X] := geomSumPoly d₀ * (1 - Polynomial.X ^ d₁) * (1 - Polynomial.X ^ d₂)
  set P : ℤ[X] := -Polynomial.X ^ (d₀ - 1) * (1 - Polynomial.X) + Q
  have hcoeff_geom : ∀ i : ℕ, (geomSumPoly d₀).coeff i = if i < d₀ then 1 else 0 := by
    intro i
    have h1 := coeff_comp_X_pow_mul_geomSumPoly (1 : ℤ[X]) hd₀_pos i
    simp only [Polynomial.one_comp, one_mul, Polynomial.coeff_one] at h1
    rw [h1]
    by_cases hi : i < d₀
    · rw [ite_eq_left hi, ite_eq_left (Nat.div_eq_of_lt hi)]
    · rw [ite_eq_right hi, ite_eq_right (by
        intro h0; exact hi ((Nat.div_eq_zero_iff_lt hd₀_pos).mp h0))]
  have hQ_coeff : ∀ i : ℕ, Q.coeff i =
      (if i < d₀ then (1 : ℤ) else 0) -
      (if d₁ ≤ i ∧ i < d₁ + d₀ then 1 else 0) -
      (if d₂ ≤ i ∧ i < d₂ + d₀ then 1 else 0) +
      (if d₁ + d₂ ≤ i ∧ i < d₁ + d₂ + d₀ then 1 else 0) := by
    intro i
    have hexp : Q = geomSumPoly d₀ - Polynomial.X ^ d₁ * geomSumPoly d₀ -
        Polynomial.X ^ d₂ * geomSumPoly d₀ + Polynomial.X ^ (d₁ + d₂) * geomSumPoly d₀ := by
      dsimp only [Q]; rw [pow_add]; ring
    rw [hexp, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_sub,
      Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_pow_mul',
      hcoeff_geom, hcoeff_geom, hcoeff_geom, hcoeff_geom]
    have hite : ∀ a : ℕ, (if a ≤ i then if i - a < d₀ then (1 : ℤ) else 0 else 0) =
        if a ≤ i ∧ i < a + d₀ then 1 else 0 := by
      intro a; split_ifs <;> omega
    rw [hite d₁, hite d₂, hite (d₁ + d₂)]
  have hP_coeff : ∀ i : ℕ, P.coeff i =
      -(if i = d₀ - 1 then (1 : ℤ) else 0) + (if i = d₀ then 1 else 0) + Q.coeff i := by
    intro i
    have hexp : P = -Polynomial.X ^ (d₀ - 1) + Polynomial.X ^ d₀ + Q := by
      dsimp only [P]
      have hpow : Polynomial.X ^ (d₀ - 1) * (Polynomial.X : ℤ[X]) = Polynomial.X ^ d₀ := by
        rw [← pow_succ, Nat.sub_add_cancel hd₀_pos]
      calc
        -Polynomial.X ^ (d₀ - 1) * (1 - Polynomial.X) + Q
          = -Polynomial.X ^ (d₀ - 1) + Polynomial.X ^ (d₀ - 1) * Polynomial.X + Q := by ring
        _ = _ := by rw [hpow]
    rw [hexp, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_neg,
      Polynomial.coeff_X_pow, Polynomial.coeff_X_pow]
  have hP_bd : IsCoeffBounded P 1 := by
    rw [isCoeffBounded_iff]
    intro i
    rw [hP_coeff, hQ_coeff]
    by_cases h1 : i < d₀ - 1
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      norm_num
    · by_cases h2 : i = d₀ - 1
      · subst h2
        rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_left (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        norm_num
      · by_cases h3 : i = d₀
        · subst h3
          have h5 : ¬(d₂ ≤ d₀ ∧ d₀ < d₂ + d₀) := fun h ↦ by linarith [hd₀_pos, hd₁_ge, hd₂_ge]
          have h6 : ¬(d₁ + d₂ ≤ d₀ ∧ d₀ < d₁ + d₂ + d₀) :=
            fun h ↦ by linarith [hd₀_pos, hd₁_ge, hd₂_ge]
          rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_right (by omega),
            ite_eq_right h5, ite_eq_right h6]
          split_ifs <;> norm_num
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
          by_cases h4 : d₁ ≤ i ∧ i < d₁ + d₀
          · rw [ite_eq_left h4, ite_eq_right (by omega), ite_eq_right (by omega)]
            norm_num
          · rw [ite_eq_right h4]
            by_cases h5 : d₂ ≤ i ∧ i < d₂ + d₀
            · rw [ite_eq_left h5, ite_eq_right (by omega)]
              norm_num
            · rw [ite_eq_right h5]
              split_ifs <;> norm_num
  have hP_deg : P.natDegree = N := by
    apply le_antisymm
    · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ ?_
      rw [hP_coeff, hQ_coeff]
      repeat rw [ite_eq_right (by omega)]
      ring
    · refine Polynomial.le_natDegree_of_ne_zero ?_
      rw [hP_coeff, hQ_coeff]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      norm_num
  set G : ℤ[X] := -Polynomial.X ^ (d₀ - 1) +
    geomSumPoly d₀ * geomSumPoly d₁ * (1 - Polynomial.X ^ d₂)
  have hP_fac : P = (1 - Polynomial.X) ^ 1 * G := by
    have h1 : (1 : ℤ[X]) - Polynomial.X ^ d₁ = (1 - Polynomial.X) * geomSumPoly d₁ := by
      have := geomSumPoly_mul_X_sub_one d₁; linear_combination this
    dsimp only [P, Q, G]
    rw [h1, pow_one]
    ring
  have hG1 : G.eval 1 = -1 := by simp [G]
  have hmult : P.rootMultiplicity 1 = 1 :=
    rootMultiplicity_one_of_one_sub_X_mul hP_fac (by rw [hG1]; decide)
  have hN_r : (40 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  set δ : ℝ := 32 / (N : ℝ) ^ 3 + 2048 / (N : ℝ) ^ 5
  have hδ_pos : 0 < δ := by positivity
  have hδ_le1 : δ ≤ 1 := by
    have h1 : 32 / (N : ℝ) ^ 3 ≤ 32 / 40 ^ 3 := by gcongr
    have h2 : 2048 / (N : ℝ) ^ 5 ≤ 2048 / 40 ^ 5 := by gcongr
    dsimp only [δ]; linarith
  have hG_pos : 0 < (G.map (Int.castRingHom ℝ)).eval (1 - δ) := by
    have hev : (G.map (Int.castRingHom ℝ)).eval (1 - δ) =
        -(1 - δ) ^ (d₀ - 1) +
          ((geomSumPoly d₀).map (Int.castRingHom ℝ)).eval (1 - δ) *
          ((geomSumPoly d₁).map (Int.castRingHom ℝ)).eval (1 - δ) *
          (1 - (1 - δ) ^ d₂) := by
      simp [G]
    rw [hev]
    have hpow_le1 : (1 - δ) ^ (d₀ - 1) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have h0 := geomSumPoly_eval_one_sub_ge hδ_pos hδ_le1 d₀
    have h1 := geomSumPoly_eval_one_sub_ge hδ_pos hδ_le1 d₁
    have h2 := one_sub_pow_ge hδ_pos.le hδ_le1 d₂
    have hN1δ_le : ((N : ℝ) + 1) * δ ≤ 36 / (N : ℝ) ^ 2 := by
      have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
      dsimp only [δ]
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) ^ 2)]
      have heq : ((N : ℝ) + 1) * (32 / (N : ℝ) ^ 3 + 2048 / (N : ℝ) ^ 5) * (N : ℝ) ^ 2 =
          32 + 32 / (N : ℝ) + 2048 / (N : ℝ) ^ 2 + 2048 / (N : ℝ) ^ 3 := by
        field_simp [hNpos.ne']; ring
      rw [heq]
      have ha : 32 / (N : ℝ) ≤ 32 / 40 := by gcongr
      have hb : 2048 / (N : ℝ) ^ 2 ≤ 2048 / 40 ^ 2 := by gcongr
      have hc : 2048 / (N : ℝ) ^ 3 ≤ 2048 / 40 ^ 3 := by gcongr
      linarith
    have hsum_r : (d₀ : ℝ) + (d₁ : ℝ) + (d₂ : ℝ) = (N : ℝ) + 1 := by exact_mod_cast hsum_d
    have h36 : 36 / (N : ℝ) ^ 2 ≤ 1 := by
      have : 36 / (N : ℝ) ^ 2 ≤ 36 / 40 ^ 2 := by gcongr
      linarith
    have hle1 : ∀ d : ℕ, d ≤ N + 1 → (d : ℝ) * δ ≤ 1 := fun d hd ↦
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hd : (d : ℝ) ≤ (N : ℝ) + 1) hδ_pos.le).trans
        (by linarith)
    have hd₀δ : (d₀ : ℝ) * δ ≤ 1 := hle1 d₀ (by omega)
    have hd₁δ : (d₁ : ℝ) * δ ≤ 1 := hle1 d₁ (by omega)
    have hd₂δ : (d₂ : ℝ) * δ ≤ 1 := hle1 d₂ (by omega)
    have hnn0 : 0 ≤ (d₀ : ℝ) * (1 - (d₀ : ℝ) * δ) := mul_nonneg (by positivity) (by linarith)
    have hnn1 : 0 ≤ (d₁ : ℝ) * (1 - (d₁ : ℝ) * δ) := mul_nonneg (by positivity) (by linarith)
    have hnn2 : 0 ≤ (d₂ : ℝ) * δ * (1 - (d₂ : ℝ) * δ) := mul_nonneg (by positivity) (by linarith)
    have hprod3 :
        ((d₀ : ℝ) * (1 - (d₀ : ℝ) * δ)) * ((d₁ : ℝ) * (1 - (d₁ : ℝ) * δ)) *
            ((d₂ : ℝ) * δ * (1 - (d₂ : ℝ) * δ)) ≤
          ((geomSumPoly d₀).map (Int.castRingHom ℝ)).eval (1 - δ) *
          ((geomSumPoly d₁).map (Int.castRingHom ℝ)).eval (1 - δ) *
          (1 - (1 - δ) ^ d₂) :=
      mul_le_mul (mul_le_mul h0 h1 hnn1 (hnn0.trans h0)) h2 hnn2
        (mul_nonneg (hnn0.trans h0) (hnn1.trans h1))
    have hlin3 :
        1 - ((N : ℝ) + 1) * δ ≤ (1 - (d₀ : ℝ) * δ) * (1 - (d₁ : ℝ) * δ) * (1 - (d₂ : ℝ) * δ) := by
      have h01 : 1 - ((d₀ : ℝ) + (d₁ : ℝ)) * δ ≤ (1 - (d₀ : ℝ) * δ) * (1 - (d₁ : ℝ) * δ) := by
        have hnn : 0 ≤ (d₀ : ℝ) * δ * ((d₁ : ℝ) * δ) := by positivity
        linarith [show (1 - (d₀ : ℝ) * δ) * (1 - (d₁ : ℝ) * δ) =
          1 - ((d₀ : ℝ) + (d₁ : ℝ)) * δ + (d₀ : ℝ) * δ * ((d₁ : ℝ) * δ) by ring]
      have h012 : (1 - ((d₀ : ℝ) + (d₁ : ℝ)) * δ) * (1 - (d₂ : ℝ) * δ) ≤
          (1 - (d₀ : ℝ) * δ) * (1 - (d₁ : ℝ) * δ) * (1 - (d₂ : ℝ) * δ) :=
        mul_le_mul_of_nonneg_right h01 (by linarith)
      have hnn : 0 ≤ ((d₀ : ℝ) + (d₁ : ℝ)) * δ * ((d₂ : ℝ) * δ) := by positivity
      have hexp : (1 - ((d₀ : ℝ) + (d₁ : ℝ)) * δ) * (1 - (d₂ : ℝ) * δ) =
          1 - ((N : ℝ) + 1) * δ + ((d₀ : ℝ) + (d₁ : ℝ)) * δ * ((d₂ : ℝ) * δ) := by
        rw [← hsum_r]; ring
      linarith
    have hgt1 : 1 < (d₀ : ℝ) * (d₁ : ℝ) * (d₂ : ℝ) * δ * (1 - ((N : ℝ) + 1) * δ) := by
      have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
      have h1 : 1 + 64 / (N : ℝ) ^ 2 ≤ (d₀ : ℝ) * (d₁ : ℝ) * (d₂ : ℝ) * δ := by
        have heq : 1 + 64 / (N : ℝ) ^ 2 = (N : ℝ) ^ 3 / 32 * δ := by
          dsimp only [δ]; field_simp [hNpos.ne']; ring
        rw [heq]
        exact mul_le_mul_of_nonneg_right hprod_ge hδ_pos.le
      have h2 : 1 - 36 / (N : ℝ) ^ 2 ≤ 1 - ((N : ℝ) + 1) * δ := by linarith
      have hnn : 0 ≤ 1 - 36 / (N : ℝ) ^ 2 := by
        have : 36 / (N : ℝ) ^ 2 ≤ 36 / 40 ^ 2 := by gcongr
        linarith
      have hmul := mul_le_mul h1 h2 hnn (by positivity)
      have hstrict : 1 < (1 + 64 / (N : ℝ) ^ 2) * (1 - 36 / (N : ℝ) ^ 2) := by
        have hdiff : (1 + 64 / (N : ℝ) ^ 2) * (1 - 36 / (N : ℝ) ^ 2) - 1 =
            (28 * (N : ℝ) ^ 2 - 2304) / (N : ℝ) ^ 4 := by
          field_simp [hNpos.ne']; ring
        have hNsq : (1600 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith only [hN_r]
        have hnum : 0 < 28 * (N : ℝ) ^ 2 - 2304 := by linarith only [hNsq]
        have hpos : 0 < (28 * (N : ℝ) ^ 2 - 2304) / (N : ℝ) ^ 4 :=
          div_pos hnum (by positivity)
        linarith only [hdiff, hpos]
      linarith only [hmul, hstrict]
    have hrearr :
        ((d₀ : ℝ) * (1 - (d₀ : ℝ) * δ)) * ((d₁ : ℝ) * (1 - (d₁ : ℝ) * δ)) *
            ((d₂ : ℝ) * δ * (1 - (d₂ : ℝ) * δ)) =
          (d₀ : ℝ) * (d₁ : ℝ) * (d₂ : ℝ) * δ *
            ((1 - (d₀ : ℝ) * δ) * (1 - (d₁ : ℝ) * δ) * (1 - (d₂ : ℝ) * δ)) := by ring
    have hmul_lin := mul_le_mul_of_nonneg_left hlin3
      (by positivity : 0 ≤ (d₀ : ℝ) * (d₁ : ℝ) * (d₂ : ℝ) * δ)
    linarith only [hpow_le1, hprod3, hrearr, hmul_lin, hgt1]
  have hG_neg : (G.map (Int.castRingHom ℝ)).eval 1 < 0 := by
    rw [← map_one (Int.castRingHom ℝ), Polynomial.eval_map_apply, hG1]; simp
  obtain ⟨α, hα_mem, hα_Groot⟩ := intermediate_value_Icc' (by linarith : 1 - δ ≤ 1)
    (G.map (Int.castRingHom ℝ)).continuous.continuousOn ⟨hG_neg.le, hG_pos.le⟩
  dsimp only at hα_Groot
  have hα_ne1 : α ≠ 1 := by
    intro h1; rw [h1] at hα_Groot; linarith
  have hα_Proot : (P.map (Int.castRingHom ℝ)).eval α = 0 := by
    rw [hP_fac, Polynomial.map_mul, Polynomial.eval_mul, hα_Groot, mul_zero]
  refine ⟨P, α, hP_deg, hP_bd, hmult, hα_Proot, hα_ne1, ?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr hα_mem.2)]
  have hle : 1 - α ≤ δ := by linarith [hα_mem.1]
  convert hle using 1
  dsimp only [δ]
  norm_num

/-- Exact leading-constant identity for `k = t + 2`:
`2^((k+1)(k+4)/2) * (6 * 7^t * 2^(t(t-1)/2)) / (7 * 2^t)^(k+2) = 3072 / 2401 > 1.27`. -/
private lemma bek_leading_ratio (t : ℕ) :
    (2 : ℝ) ^ ((t + 2 + 1) * (t + 2 + 4) / 2) *
        (6 * (7 : ℝ) ^ t * (2 : ℝ) ^ (t * (t - 1) / 2)) /
        ((7 * (2 : ℝ) ^ t) ^ (t + 2 + 2)) = 3072 / 2401 := by
  have hexp_eq : (t + 2 + 1) * (t + 2 + 4) / 2 + t * (t - 1) / 2 = t * (t + 2 + 2) + 9 := by
    have hk_even : 2 ∣ (t + 2 + 1) * (t + 2 + 4) := by
      rcases Nat.even_or_odd t with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · exact ⟨(2 * r + 3) * (r + 3), by ring⟩
      · exact ⟨(r + 2) * (2 * r + 7), by ring⟩
    have ht_even : 2 ∣ t * (t - 1) := by
      cases t with
      | zero => simp
      | succ t' =>
        rcases Nat.even_or_odd t' with ⟨r, rfl⟩ | ⟨r, rfl⟩
        · exact ⟨(2 * r + 1) * r, by simp; ring⟩
        · exact ⟨(r + 1) * (2 * r + 1), by simp; ring⟩
    have hmul2 : 2 * ((t + 2 + 1) * (t + 2 + 4) / 2 + t * (t - 1) / 2) =
        2 * (t * (t + 2 + 2) + 9) := by
      rw [mul_add, Nat.mul_div_cancel' hk_even, Nat.mul_div_cancel' ht_even]
      cases t with
      | zero => norm_num
      | succ t' => rw [show (t' + 1) - 1 = t' by omega]; ring
    omega
  rw [mul_pow, ← pow_mul]
  have h2pow : (2 : ℝ) ^ ((t + 2 + 1) * (t + 2 + 4) / 2) * (2 : ℝ) ^ (t * (t - 1) / 2) =
      (2 : ℝ) ^ (t * (t + 2 + 2)) * 512 := by
    rw [← pow_add, hexp_eq, pow_add]; norm_num
  have h7pow : (7 : ℝ) ^ (t + 2 + 2) = (7 : ℝ) ^ t * 2401 := by
    rw [show t + 2 + 2 = t + 4 by omega, pow_add]; norm_num
  rw [h7pow]
  calc
    (2 : ℝ) ^ ((t + 2 + 1) * (t + 2 + 4) / 2) * (6 * 7 ^ t * 2 ^ (t * (t - 1) / 2)) /
        (7 ^ t * 2401 * 2 ^ (t * (t + 2 + 2)))
      = (6 * 7 ^ t * ((2 : ℝ) ^ ((t + 2 + 1) * (t + 2 + 4) / 2) * 2 ^ (t * (t - 1) / 2))) /
          (7 ^ t * 2401 * 2 ^ (t * (t + 2 + 2))) := by ring
    _ = (6 * 7 ^ t * (2 ^ (t * (t + 2 + 2)) * 512)) /
          (7 ^ t * 2401 * 2 ^ (t * (t + 2 + 2))) := by rw [h2pow]
    _ = 3072 / 2401 := by
        have h70 : (7 : ℝ) ^ t ≠ 0 := by positivity
        have h20 : (2 : ℝ) ^ (t * (t + 2 + 2)) ≠ 0 := by positivity
        field_simp [h70, h20]; norm_num

/-- Analytic negativity step for `k = t + 2 ≥ 2`: shows `G(1 - δ) < 0` at `δ = C_lead / N^(k+2)`
once `N` exceeds the explicit threshold `N₀`. -/
private lemma bek_upper_ge_two_eval_neg (t N : ℕ)
    (hN_ge_DL : 2 * ((unitOrderPoly (t + 2)).natDegree + 1 + 7 * 2 ^ t) ≤ N)
    (hN_big :
      64 * ((t + 2 : ℕ) + 2 : ℝ) *
          (((unitOrderPoly (t + 2)).natDegree + 1 : ℕ) + (7 * 2 ^ t : ℕ) : ℝ) +
        64 * (coeffL1Norm ((unitOrderQuot (t + 2)).map (Int.castRingHom ℝ)).derivative +
          ((unitOrderPoly (t + 2)).natDegree + 1 : ℕ) + 1) *
          (2 : ℝ) ^ (((t + 2) + 1) * ((t + 2) + 4) / 2) +
        64 * (2 : ℝ) ^ (((t + 2) + 1) * ((t + 2) + 4) / 2) ≤ (N : ℝ)) :
    let k := t + 2
    let D := (unitOrderPoly k).natDegree + 1
    let L := 7 * 2 ^ t
    let m := (N - D) / L
    let G : ℤ[X] := unitOrderQuot k - (1 - Polynomial.X) * Polynomial.X ^ D *
      (geomSumPoly m) ^ (k + 2) * (bekBlockQuot t).comp (Polynomial.X ^ m)
    let δ : ℝ := (2 : ℝ) ^ ((k + 1) * (k + 4) / 2) / (N : ℝ) ^ (k + 2)
    (G.map (Int.castRingHom ℝ)).eval (1 - δ) < 0 := by
  intro k D L m G δ
  change 2 * (D + L) ≤ N at hN_ge_DL
  obtain ⟨_, _, hB1⟩ := unitOrderPoly_spec k
  obtain ⟨_, _, _, hQ_ev⟩ := bekBlockPoly_spec t
  set B := unitOrderQuot k
  set Qq := bekBlockQuot t
  set C_lead : ℝ := (2 : ℝ) ^ ((k + 1) * (k + 4) / 2)
  set M_B : ℝ := coeffL1Norm (B.map (Int.castRingHom ℝ)).derivative
  have hMB_nn : 0 ≤ M_B := coeffL1Norm_nonneg _
  have hL_pos : 0 < L := by positivity
  have hm_pos : 0 < m := Nat.div_pos (by omega) hL_pos
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : 0 < N := by omega
    exact_mod_cast this
  have hδ_pos : 0 < δ := by positivity
  have hN_ge_64C : 64 * C_lead ≤ (N : ℝ) := by
    have h1 : 0 ≤ 64 * (k + 2 : ℝ) * (D + L : ℝ) := by positivity
    have h2 : 0 ≤ 64 * (M_B + D + 1) * C_lead := by positivity
    linarith
  have hC_ge1 : (1 : ℝ) ≤ C_lead := one_le_pow₀ (by norm_num)
  have hN_ge64 : (64 : ℝ) ≤ (N : ℝ) := by linarith
  have hδ_le_inv : δ ≤ 1 / (64 * (N : ℝ) ^ (k + 1)) := by
    dsimp only [δ]
    rw [pow_succ (N : ℝ) (k + 1), div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 < (N : ℝ) ^ (k + 1) := by positivity
    nlinarith
  have hδ_le1 : δ ≤ 1 := by
    have : (1 : ℝ) ≤ 64 * (N : ℝ) ^ (k + 1) := by
      have : (1 : ℝ) ≤ (N : ℝ) ^ (k + 1) := one_le_pow₀ (by linarith)
      linarith
    exact hδ_le_inv.trans (div_le_one_of_le₀ this (by positivity))
  have hB_le : (B.map (Int.castRingHom ℝ)).eval (1 - δ) ≤ 17 / 16 := by
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope
      (fun x ↦ (B.map (Int.castRingHom ℝ)).eval x)
      (fun x ↦ (B.map (Int.castRingHom ℝ)).derivative.eval x)
      (by linarith : 1 - δ < 1) (B.map (Int.castRingHom ℝ)).continuous.continuousOn
      (fun x _ ↦ (B.map (Int.castRingHom ℝ)).hasDerivAt x)
    have hξ_abs : |ξ| ≤ 1 := abs_le.mpr ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
    have hder_le : |(B.map (Int.castRingHom ℝ)).derivative.eval ξ| ≤ M_B :=
      abs_eval_le_coeffL1Norm _ hξ_abs
    have hB1_r : (B.map (Int.castRingHom ℝ)).eval 1 = 1 := by
      rw [← map_one (Int.castRingHom ℝ), Polynomial.eval_map_apply, hB1, map_one]
    have hdiff : (B.map (Int.castRingHom ℝ)).eval (1 - δ) - 1 =
        -(B.map (Int.castRingHom ℝ)).derivative.eval ξ * δ := by
      rw [hslope, hB1_r, show (1 : ℝ) - (1 - δ) = δ by ring, neg_mul,
        div_mul_cancel₀ _ hδ_pos.ne']
      ring
    have hMB_δ : M_B * δ ≤ 1 / 16 := by
      have h1 : 64 * M_B * C_lead ≤ (N : ℝ) := by
        have ha : 0 ≤ 64 * (k + 2 : ℝ) * (D + L : ℝ) := by positivity
        have hb : 0 ≤ 64 * ((D : ℝ) + 1) * C_lead := by positivity
        have hc : 0 ≤ 64 * C_lead := by positivity
        linarith
      have hpow_ge : (N : ℝ) ≤ (N : ℝ) ^ (k + 2) := by
        calc
          (N : ℝ) = (N : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (N : ℝ) ^ (k + 2) := pow_le_pow_right₀ (by linarith) (by omega)
      dsimp only [δ]
      calc
        M_B * (C_lead / (N : ℝ) ^ (k + 2))
          = (M_B * C_lead) / (N : ℝ) ^ (k + 2) := by ring
        _ ≤ (M_B * C_lead) / (N : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hNpos hpow_ge
        _ ≤ 1 / 64 := by rw [div_le_div_iff₀ hNpos (by norm_num)]; linarith
        _ ≤ 1 / 16 := by norm_num
    have hle_abs : -(B.map (Int.castRingHom ℝ)).derivative.eval ξ * δ ≤ M_B * δ :=
      mul_le_mul_of_nonneg_right ((neg_le_abs _).trans hder_le) hδ_pos.le
    linarith
  have hev : (G.map (Int.castRingHom ℝ)).eval (1 - δ) =
      (B.map (Int.castRingHom ℝ)).eval (1 - δ) -
        δ * (1 - δ) ^ D *
          (((geomSumPoly m).map (Int.castRingHom ℝ)).eval (1 - δ)) ^ (k + 2) *
          (Qq.map (Int.castRingHom ℝ)).eval ((1 - δ) ^ m) := by
    have hcomp : (((bekBlockQuot t).comp (Polynomial.X ^ m)).map (Int.castRingHom ℝ)).eval
        (1 - δ) = ((bekBlockQuot t).map (Int.castRingHom ℝ)).eval ((1 - δ) ^ m) := by
      rw [Polynomial.map_comp, Polynomial.eval_comp, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.eval_pow, Polynomial.eval_X]
    dsimp only [G, B, Qq]
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_one, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one, hcomp]
    ring
  rw [hev]
  have h1mD : (63 / 64 : ℝ) ≤ (1 - δ) ^ D := by
    have hbern : 1 - (D : ℝ) * δ ≤ (1 - δ) ^ D := by
      simpa [sub_eq_add_neg] using one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -δ) D
    have hDδ : (D : ℝ) * δ ≤ 1 / 64 := by
      have h1 : 64 * (D : ℝ) * C_lead ≤ (N : ℝ) := by
        have ha : 0 ≤ 64 * (k + 2 : ℝ) * (D + L : ℝ) := by positivity
        have hb : 0 ≤ 64 * (M_B + 1) * C_lead := by positivity
        have hc : 0 ≤ 64 * C_lead := by positivity
        linarith
      have hpow_ge : (N : ℝ) ≤ (N : ℝ) ^ (k + 2) := by
        calc
          (N : ℝ) = (N : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (N : ℝ) ^ (k + 2) := pow_le_pow_right₀ (by linarith) (by omega)
      dsimp only [δ]
      calc
        (D : ℝ) * (C_lead / (N : ℝ) ^ (k + 2))
          = ((D : ℝ) * C_lead) / (N : ℝ) ^ (k + 2) := by ring
        _ ≤ ((D : ℝ) * C_lead) / (N : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hNpos hpow_ge
        _ ≤ 1 / 64 := by rw [div_le_div_iff₀ hNpos (by norm_num)]; linarith
    linarith
  have hm_le_N : (m : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (Nat.div_le_self (N - D) L).trans (Nat.sub_le N D)
  have hk_ge1 : (1 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ k + 2 by omega)
  have hk0 : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  have hm_ge : (N : ℝ) / (L : ℝ) * (1 - 1 / (64 * ((k + 2 : ℕ) : ℝ))) ≤ (m : ℝ) := by
    have hL_r : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
    have hdiv : N - D - L < L * m := by
      have hmod := Nat.mod_lt (N - D) hL_pos
      have hdm : L * m + (N - D) % L = N - D := Nat.div_add_mod (N - D) L
      omega
    have hdiv_r : (N : ℝ) - ((D : ℝ) + (L : ℝ)) ≤ (L : ℝ) * (m : ℝ) := by
      have h2 : N ≤ L * m + (D + L) := by omega
      have hcast : (N : ℝ) ≤ ((L * m + (D + L) : ℕ) : ℝ) := by exact_mod_cast h2
      push_cast at hcast
      linarith
    have hDL_le : (D : ℝ) + (L : ℝ) ≤ (N : ℝ) / (64 * ((k + 2 : ℕ) : ℝ)) := by
      rw [le_div_iff₀ (by positivity : 0 < 64 * ((k + 2 : ℕ) : ℝ))]
      have h1 : 0 ≤ 64 * (M_B + D + 1) * C_lead := by positivity
      have h2 : 0 ≤ 64 * C_lead := by positivity
      have hcast : ((k + 2 : ℕ) : ℝ) = (k : ℝ) + 2 := by push_cast; ring
      rw [hcast]
      linarith
    rw [← div_le_iff₀' hL_r] at hdiv_r
    have hrearr : (N : ℝ) / (L : ℝ) * (1 - 1 / (64 * ((k + 2 : ℕ) : ℝ))) =
        ((N : ℝ) - (N : ℝ) / (64 * ((k + 2 : ℕ) : ℝ))) / (L : ℝ) := by
      field_simp [hL_r.ne', hk0]
    rw [hrearr]
    exact (div_le_div_of_nonneg_right (by linarith) hL_r.le).trans hdiv_r
  have hmδ_le : (m : ℝ) * δ ≤ 1 / (64 * ((k + 2 : ℕ) : ℝ)) := by
    have hpow_ge : (N : ℝ) ^ (k + 1) ≥ (N : ℝ) ^ 2 * ((k + 2 : ℕ) : ℝ) := by
      have hN_ge_k : ((k + 2 : ℕ) : ℝ) ≤ (N : ℝ) := by
        have hDL_ge1 : (1 : ℝ) ≤ (D : ℝ) + (L : ℝ) := by
          exact_mod_cast (show 1 ≤ D + L by omega)
        have h1 : 0 ≤ 64 * (M_B + D + 1) * C_lead := by positivity
        have h2 : 0 ≤ 64 * C_lead := by positivity
        have hcast : ((k + 2 : ℕ) : ℝ) = (k : ℝ) + 2 := by push_cast; ring
        rw [hcast]
        nlinarith
      calc
        (N : ℝ) ^ 2 * ((k + 2 : ℕ) : ℝ) ≤ (N : ℝ) ^ 2 * (N : ℝ) := by gcongr
        _ = (N : ℝ) ^ 3 := by ring
        _ ≤ (N : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by linarith) (by omega)
    have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by linarith
    calc
      (m : ℝ) * δ ≤ (N : ℝ) * (1 / (64 * (N : ℝ) ^ (k + 1))) :=
        mul_le_mul hm_le_N hδ_le_inv hδ_pos.le (by positivity)
      _ ≤ (N : ℝ) * (1 / (64 * ((N : ℝ) ^ 2 * ((k + 2 : ℕ) : ℝ)))) := by gcongr
      _ = 1 / (64 * (N : ℝ) * ((k + 2 : ℕ) : ℝ)) := by field_simp [hNpos.ne', hk0]
      _ ≤ 1 / (64 * 1 * ((k + 2 : ℕ) : ℝ)) := by gcongr
      _ = 1 / (64 * ((k + 2 : ℕ) : ℝ)) := by ring
  have hgeom_ge :
      ((N : ℝ) / (L : ℝ)) ^ (k + 2) * (31 / 32 : ℝ) ≤
        (((geomSumPoly m).map (Int.castRingHom ℝ)).eval (1 - δ)) ^ (k + 2) := by
    have h1 := geomSumPoly_eval_one_sub_ge hδ_pos hδ_le1 m
    have h32_le : 1 / (32 * ((k + 2 : ℕ) : ℝ)) ≤ 1 :=
      div_le_one_of_le₀ (by linarith) (by positivity)
    have h64_le : 1 / (64 * ((k + 2 : ℕ) : ℝ)) ≤ 1 :=
      div_le_one_of_le₀ (by linarith) (by positivity)
    have h2 : (N : ℝ) / (L : ℝ) * (1 - 1 / (32 * ((k + 2 : ℕ) : ℝ))) ≤
        (m : ℝ) * (1 - (m : ℝ) * δ) := by
      have hmul := mul_le_mul hm_ge (by linarith : 1 - 1 / (64 * ((k + 2 : ℕ) : ℝ)) ≤
        1 - (m : ℝ) * δ) (by linarith) (by positivity)
      have hsq : 1 - 1 / (32 * ((k + 2 : ℕ) : ℝ)) ≤
          (1 - 1 / (64 * ((k + 2 : ℕ) : ℝ))) ^ 2 := by
        have hnn : 0 ≤ (1 / (64 * ((k + 2 : ℕ) : ℝ))) ^ 2 := sq_nonneg _
        have hexp : (1 - 1 / (64 * ((k + 2 : ℕ) : ℝ))) ^ 2 =
            1 - 1 / (32 * ((k + 2 : ℕ) : ℝ)) + (1 / (64 * ((k + 2 : ℕ) : ℝ))) ^ 2 := by ring
        linarith only [hnn, hexp]
      calc
        (N : ℝ) / (L : ℝ) * (1 - 1 / (32 * ((k + 2 : ℕ) : ℝ)))
          ≤ (N : ℝ) / (L : ℝ) * (1 - 1 / (64 * ((k + 2 : ℕ) : ℝ))) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = (N : ℝ) / (L : ℝ) * (1 - 1 / (64 * ((k + 2 : ℕ) : ℝ))) *
              (1 - 1 / (64 * ((k + 2 : ℕ) : ℝ))) := by ring
        _ ≤ (m : ℝ) * (1 - (m : ℝ) * δ) := hmul
    have hpow_ge : (31 / 32 : ℝ) ≤ (1 - 1 / (32 * ((k + 2 : ℕ) : ℝ))) ^ (k + 2) := by
      have hbern := one_add_mul_le_pow
        (a := -(1 / (32 * ((k + 2 : ℕ) : ℝ)))) (by linarith) (k + 2)
      have hsimp : 1 + ((k + 2 : ℕ) : ℝ) * -(1 / (32 * ((k + 2 : ℕ) : ℝ))) = 31 / 32 := by
        field_simp [hk0]; ring
      rw [hsimp, ← sub_eq_add_neg] at hbern
      exact hbern
    have hnn_base : 0 ≤ (N : ℝ) / (L : ℝ) * (1 - 1 / (32 * ((k + 2 : ℕ) : ℝ))) :=
      mul_nonneg (by positivity) (by linarith)
    calc
      ((N : ℝ) / (L : ℝ)) ^ (k + 2) * (31 / 32 : ℝ)
        ≤ ((N : ℝ) / (L : ℝ)) ^ (k + 2) * (1 - 1 / (32 * ((k + 2 : ℕ) : ℝ))) ^ (k + 2) :=
          mul_le_mul_of_nonneg_left hpow_ge (by positivity)
      _ = ((N : ℝ) / (L : ℝ) * (1 - 1 / (32 * ((k + 2 : ℕ) : ℝ)))) ^ (k + 2) :=
          (mul_pow _ _ _).symm
      _ ≤ (((geomSumPoly m).map (Int.castRingHom ℝ)).eval (1 - δ)) ^ (k + 2) :=
          pow_le_pow_left₀ hnn_base (h2.trans h1) (k + 2)
  set δm : ℝ := 1 - (1 - δ) ^ m
  have hδm_pos : 0 < δm := by
    have : (1 - δ) ^ m < 1 := pow_lt_one₀ (by linarith) (by linarith) hm_pos.ne'
    dsimp only [δm]; linarith
  have hδm_le : δm ≤ (m : ℝ) * δ := by
    have hbern : 1 - (m : ℝ) * δ ≤ (1 - δ) ^ m := by
      simpa [sub_eq_add_neg] using one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -δ) m
    dsimp only [δm]; linarith
  have hδm_le1 : δm ≤ 1 := by
    have : 0 ≤ (1 - δ) ^ m := pow_nonneg (by linarith) m
    dsimp only [δm]; linarith
  have hQq_ge : ((Qq.eval 1 : ℤ) : ℝ) * (63 / 64 : ℝ) ≤
      (Qq.map (Int.castRingHom ℝ)).eval ((1 - δ) ^ m) := by
    have heq_sub : (1 - δ) ^ m = 1 - δm := by dsimp only [δm]; ring
    rw [heq_sub]
    have h1 := bekBlockQuot_eval_ge t hδm_pos hδm_le1
    have hLm_le : (L : ℝ) * (m : ℝ) ≤ (N : ℝ) := by
      have h1 : L * m ≤ N - D := by
        rw [mul_comm]; exact Nat.div_mul_le_self (N - D) L
      have : L * m ≤ N := h1.trans (Nat.sub_le N D)
      exact_mod_cast this
    have h7δm : (7 * (2 : ℝ) ^ t) * δm ≤ 1 / 64 := by
      have hL_eq : (L : ℝ) = 7 * (2 : ℝ) ^ t := by dsimp only [L]; push_cast; rfl
      rw [← hL_eq]
      calc
        (L : ℝ) * δm ≤ (L : ℝ) * ((m : ℝ) * δ) :=
          mul_le_mul_of_nonneg_left hδm_le (by positivity)
        _ = ((L : ℝ) * (m : ℝ)) * δ := by ring
        _ ≤ (N : ℝ) * (1 / (64 * (N : ℝ) ^ (k + 1))) :=
            mul_le_mul hLm_le hδ_le_inv hδ_pos.le (by positivity)
        _ = 1 / (64 * (N : ℝ) ^ k) := by
            rw [pow_succ' (N : ℝ) k]; field_simp [hNpos.ne']
        _ ≤ 1 / (64 * 1) := by
            have : (1 : ℝ) ≤ (N : ℝ) ^ k := one_le_pow₀ (by linarith)
            gcongr
        _ = 1 / 64 := by ring
    have hval_nn : (0 : ℝ) ≤ ((Qq.eval 1 : ℤ) : ℝ) := by
      rw [hQ_ev]; positivity
    have h2 : ((Qq.eval 1 : ℤ) : ℝ) * (63 / 64 : ℝ) ≤
        ((Qq.eval 1 : ℤ) : ℝ) * (1 - (7 * (2 : ℝ) ^ t) * δm) :=
      mul_le_mul_of_nonneg_left (by linarith) hval_nn
    exact h2.trans h1
  have hratio : C_lead * ((Qq.eval 1 : ℤ) : ℝ) / (L : ℝ) ^ (k + 2) = 3072 / 2401 := by
    have hL_r : (L : ℝ) = 7 * (2 : ℝ) ^ t := by dsimp only [L]; push_cast; rfl
    have hQev_r : ((Qq.eval 1 : ℤ) : ℝ) = 6 * (7 : ℝ) ^ t * (2 : ℝ) ^ (t * (t - 1) / 2) := by
      rw [hQ_ev]; push_cast; rfl
    rw [hL_r, hQev_r]
    exact bek_leading_ratio t
  have hsub_ge :
      (3072 / 2401 : ℝ) * (63 / 64) * (31 / 32) * (63 / 64) ≤
        δ * (1 - δ) ^ D *
          (((geomSumPoly m).map (Int.castRingHom ℝ)).eval (1 - δ)) ^ (k + 2) *
          (Qq.map (Int.castRingHom ℝ)).eval ((1 - δ) ^ m) := by
    have h12 : δ * (63 / 64 : ℝ) * (((N : ℝ) / (L : ℝ)) ^ (k + 2) * (31 / 32)) ≤
        δ * (1 - δ) ^ D *
          (((geomSumPoly m).map (Int.castRingHom ℝ)).eval (1 - δ)) ^ (k + 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h1mD hδ_pos.le) hgeom_ge (by positivity)
        (mul_nonneg hδ_pos.le (by positivity))
    have h123 := mul_le_mul h12 hQq_ge
      (mul_nonneg (by rw [hQ_ev]; positivity) (by norm_num))
      ((by positivity : 0 ≤ δ * (63 / 64 : ℝ) * (((N : ℝ) / (L : ℝ)) ^ (k + 2) * (31 / 32))).trans
        h12)
    have hlhs_eq :
        δ * (63 / 64 : ℝ) * (((N : ℝ) / (L : ℝ)) ^ (k + 2) * (31 / 32)) *
            (((Qq.eval 1 : ℤ) : ℝ) * (63 / 64)) =
          (C_lead * ((Qq.eval 1 : ℤ) : ℝ) / (L : ℝ) ^ (k + 2)) *
            (63 / 64) * (31 / 32) * (63 / 64) := by
      dsimp only [δ, C_lead]
      rw [div_pow]
      have hN0 : (N : ℝ) ^ (k + 2) ≠ 0 := by positivity
      have hL0 : (L : ℝ) ^ (k + 2) ≠ 0 := by positivity
      field_simp [hN0, hL0]
    rw [hlhs_eq, hratio] at h123
    exact h123
  have hnum : (17 / 16 : ℝ) < (3072 / 2401 : ℝ) * (63 / 64) * (31 / 32) * (63 / 64) := by
    norm_num
  linarith only [hB_le, hsub_ge, hnum]

/-- `k = t + 2 ≥ 2` case of Theorem 4.1(2): beats the leading constant by `2401 / 3072 < 1`. -/
private lemma borwein_erdelyi_kos_upper_bound_ge_two (t : ℕ) :
    ∃ (N₀ : ℕ) (c₂ : ℝ), 0 ≤ c₂ ∧
      ∀ N ≥ N₀, ∃ (P : ℤ[X]) (α : ℝ),
        P.natDegree = N ∧ IsCoeffBounded P 1 ∧ P.rootMultiplicity 1 = t + 2 ∧
        (P.map (Int.castRingHom ℝ)).eval α = 0 ∧ α ≠ 1 ∧
        |1 - α| ≤ (2 : ℝ) ^ ((t + 2 + 1) * (t + 2 + 4) / 2) / (N : ℝ) ^ (t + 2 + 2) +
          c₂ / (N : ℝ) ^ (2 * (t + 2) + 3) := by
  set k := t + 2
  obtain ⟨hA_bd, hA_fac, hB1⟩ := unitOrderPoly_spec k
  obtain ⟨hQ_bd, hQ_deg, hQ_fac, _⟩ := bekBlockPoly_spec t
  set A := unitOrderPoly k
  set B := unitOrderQuot k
  set Q := bekBlockPoly t
  set Qq := bekBlockQuot t
  set D : ℕ := A.natDegree + 1
  set L : ℕ := 7 * 2 ^ t
  set C_lead : ℝ := (2 : ℝ) ^ ((k + 1) * (k + 4) / 2)
  set M_B : ℝ := coeffL1Norm (B.map (Int.castRingHom ℝ)).derivative
  set N₀ : ℕ := max (2 * (D + L))
    (Nat.ceil (64 * (k + 2 : ℝ) * (D + L : ℝ) + 64 * (M_B + D + 1) * C_lead + 64 * C_lead))
  refine ⟨N₀, 0, le_rfl, fun N hN ↦ ?_⟩
  have hN_ge_DL : 2 * (D + L) ≤ N := (le_max_left _ _).trans hN
  set m : ℕ := (N - D) / L
  have hL_pos : 0 < L := by positivity
  have hm_pos : 0 < m := Nat.div_pos (by omega) hL_pos
  set H : ℤ[X] := A - Polynomial.X ^ D * (Q.comp (Polynomial.X ^ m) * geomSumPoly m)
  have hQm_bd : IsCoeffBounded (Q.comp (Polynomial.X ^ m) * geomSumPoly m) 1 := by
    rw [isCoeffBounded_iff]
    intro i
    rw [coeff_comp_X_pow_mul_geomSumPoly Q hm_pos i]
    exact (isCoeffBounded_iff Q 1).mp hQ_bd (i / m)
  have hQm_deg : (Q.comp (Polynomial.X ^ m) * geomSumPoly m).natDegree = L * m - 1 := by
    have hQ_ne : Q ≠ 0 := by
      intro h0
      have := congrArg Polynomial.natDegree h0
      rw [hQ_deg, Polynomial.natDegree_zero] at this
      have : 1 ≤ 2 ^ t := Nat.one_le_two_pow
      omega
    apply le_antisymm
    · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ ?_
      rw [coeff_comp_X_pow_mul_geomSumPoly Q hm_pos i]
      refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
      rw [hQ_deg]
      have : 7 * 2 ^ t ≤ i / m := (Nat.le_div_iff_mul_le hm_pos).mpr (by
        have : 1 ≤ 2 ^ t := Nat.one_le_two_pow
        dsimp only [L] at hi
        omega)
      have : 1 ≤ 2 ^ t := Nat.one_le_two_pow
      omega
    · refine Polynomial.le_natDegree_of_ne_zero ?_
      rw [coeff_comp_X_pow_mul_geomSumPoly Q hm_pos (L * m - 1)]
      have hdiv : (L * m - 1) / m = L - 1 := by
        have : L * m - 1 = (L - 1) * m + (m - 1) := by
          have h1 : 1 ≤ L := by omega
          have h2 : L * m = (L - 1) * m + m := by
            conv_lhs => rw [show L = (L - 1) + 1 by omega, add_mul, one_mul]
          omega
        rw [this, mul_comm (L - 1) m, Nat.mul_add_div hm_pos,
          Nat.div_eq_of_lt (by omega : m - 1 < m), add_zero]
      rw [hdiv, show L - 1 = 7 * 2 ^ t - 1 from rfl, ← hQ_deg]
      exact Polynomial.leadingCoeff_ne_zero.mpr hQ_ne
  have hH_bd : IsCoeffBounded H 1 := by
    rw [isCoeffBounded_iff]
    intro i
    dsimp only [H]
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul']
    by_cases hiD : i < D
    · rw [ite_eq_right (by omega), sub_zero]
      exact (isCoeffBounded_iff A 1).mp hA_bd i
    · rw [ite_eq_left (by omega),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : A.natDegree < i),
        zero_sub, abs_neg]
      exact (isCoeffBounded_iff _ 1).mp hQm_bd (i - D)
  have hH_deg : H.natDegree = D + L * m - 1 := by
    have hne_Qm : Q.comp (Polynomial.X ^ m) * geomSumPoly m ≠ 0 := by
      intro h0
      have := congrArg Polynomial.natDegree h0
      rw [hQm_deg, Polynomial.natDegree_zero] at this
      have : 1 ≤ 2 ^ t := Nat.one_le_two_pow
      have : 7 * 1 ≤ L * m := Nat.mul_le_mul (by dsimp only [L]; omega) hm_pos
      omega
    have hdeg_XQm : (Polynomial.X ^ D * (Q.comp (Polynomial.X ^ m) * geomSumPoly m)).natDegree =
        D + L * m - 1 := by
      rw [Polynomial.natDegree_mul (pow_ne_zero D Polynomial.X_ne_zero) hne_Qm,
        Polynomial.natDegree_X_pow, hQm_deg]
      have : 1 ≤ L * m := Nat.mul_pos hL_pos hm_pos
      omega
    dsimp only [H]
    rw [sub_eq_add_neg, add_comm, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · rwa [Polynomial.natDegree_neg]
    · rw [Polynomial.natDegree_neg, hdeg_XQm]
      have : 7 ≤ L * m := by
        have : 1 ≤ 2 ^ t := Nat.one_le_two_pow
        have : 7 ≤ L := by dsimp only [L]; omega
        nlinarith
      omega
  have hH_le_N : H.natDegree ≤ N := by
    rw [hH_deg]
    have hmul : L * m ≤ N - D := by
      rw [mul_comm]
      exact Nat.div_mul_le_self (N - D) L
    omega
  have hH_ne : H ≠ 0 := by
    intro h0
    have := congrArg Polynomial.natDegree h0
    rw [hH_deg, Polynomial.natDegree_zero] at this
    have : 1 ≤ L * m := Nat.mul_pos hL_pos hm_pos
    omega
  set G : ℤ[X] := B - (1 - Polynomial.X) * Polynomial.X ^ D *
    (geomSumPoly m) ^ (k + 2) * Qq.comp (Polynomial.X ^ m)
  have hH_fac : H = (1 - Polynomial.X) ^ k * G := by
    have hQcomp : Q.comp (Polynomial.X ^ m) =
        (1 - Polynomial.X) ^ (k + 1) * (geomSumPoly m) ^ (k + 1) *
          Qq.comp (Polynomial.X ^ m) := by
      have h1 : (1 - Polynomial.X ^ m : ℤ[X]) = (1 - Polynomial.X) * geomSumPoly m := by
        have := geomSumPoly_mul_X_sub_one m; linear_combination this
      rw [hQ_fac, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp,
        Polynomial.one_comp, Polynomial.X_comp, h1, mul_pow]
    dsimp only [H, G]
    rw [hA_fac, hQcomp, pow_succ (1 - Polynomial.X) k, pow_succ (geomSumPoly m) (k + 1)]
    ring
  have hG1 : G.eval 1 = 1 := by simp [G, hB1]
  set s : ℕ := N - H.natDegree
  set P : ℤ[X] := Polynomial.X ^ s * H
  have hP_deg : P.natDegree = N := by
    rw [Polynomial.natDegree_mul (pow_ne_zero s Polynomial.X_ne_zero) hH_ne,
      Polynomial.natDegree_X_pow]
    omega
  have hP_bd : IsCoeffBounded P 1 := isCoeffBounded_mul_X_pow hH_bd s
  have hP_fac : P = (1 - Polynomial.X) ^ k * (Polynomial.X ^ s * G) := by
    dsimp only [P]; rw [hH_fac]; ring
  have hP_mult : P.rootMultiplicity 1 = k :=
    rootMultiplicity_one_of_one_sub_X_mul hP_fac (by simp [hG1])
  have hN_big : 64 * (k + 2 : ℝ) * (D + L : ℝ) + 64 * (M_B + D + 1) * C_lead + 64 * C_lead ≤
      (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_right _ _).trans hN))
  set δ : ℝ := C_lead / (N : ℝ) ^ (k + 2)
  have hδ_pos : 0 < δ := by
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    positivity
  have hG_neg : (G.map (Int.castRingHom ℝ)).eval (1 - δ) < 0 :=
    bek_upper_ge_two_eval_neg t N hN_ge_DL (by simpa only [k, D, L, M_B, C_lead] using hN_big)
  have hG_pos : 0 < (G.map (Int.castRingHom ℝ)).eval 1 := by
    rw [← map_one (Int.castRingHom ℝ), Polynomial.eval_map_apply, hG1]; simp
  obtain ⟨α, hα_mem, hα_Groot⟩ := intermediate_value_Icc (by linarith : 1 - δ ≤ 1)
    (G.map (Int.castRingHom ℝ)).continuous.continuousOn ⟨hG_neg.le, hG_pos.le⟩
  dsimp only at hα_Groot
  have hα_ne1 : α ≠ 1 := by
    intro h1; rw [h1] at hα_Groot; linarith
  have hα_Proot : (P.map (Int.castRingHom ℝ)).eval α = 0 := by
    rw [hP_fac, Polynomial.map_mul, Polynomial.map_mul, Polynomial.eval_mul, Polynomial.eval_mul,
      hα_Groot, mul_zero, mul_zero]
  refine ⟨P, α, hP_deg, hP_bd, hP_mult, hα_Proot, hα_ne1, ?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr hα_mem.2), zero_div, add_zero]
  have hle : 1 - α ≤ δ := by linarith [hα_mem.1]
  simpa [δ, C_lead, k] using hle

/-- Theorem 4.1(2) (Borwein–Erdélyi–Kós 1999, upper bound): for every fixed `k : ℕ`, there exist
`N₀ : ℕ` and `c₂ ≥ 0` independent of `N` such that for all `N ≥ N₀`, there exists a polynomial
`P ∈ ℤ[X]` of exact degree `N` with `{-1, 0, +1}` coefficients and a root of order `k` at `1`,
together with a real root `α ≠ 1` of `P` satisfying
`|1 - α| ≤ 2^((k+1)(k+4)/2) / N^(k+2) + c₂ / N^(2k+3)`. -/
theorem borwein_erdelyi_kos_upper_bound (k : ℕ) :
    ∃ (N₀ : ℕ) (c₂ : ℝ), 0 ≤ c₂ ∧
      ∀ N ≥ N₀, ∃ (P : ℤ[X]) (α : ℝ),
        P.natDegree = N ∧ IsCoeffBounded P 1 ∧ P.rootMultiplicity 1 = k ∧
        (P.map (Int.castRingHom ℝ)).eval α = 0 ∧ α ≠ 1 ∧
        |1 - α| ≤ (2 : ℝ) ^ ((k + 1) * (k + 4) / 2) / (N : ℝ) ^ (k + 2) +
          c₂ / (N : ℝ) ^ (2 * k + 3) :=
  match k with
  | 0 => borwein_erdelyi_kos_upper_bound_zero
  | 1 => borwein_erdelyi_kos_upper_bound_one
  | t + 2 => borwein_erdelyi_kos_upper_bound_ge_two t

end Papers.arxiv_2405_02479

end
