module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ciprian Demeter, Ruixiang Zhang, "On the
   $N$-set occupancy problem", arXiv:2403.10678v1, https://arxiv.org/abs/2403.10678v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_10678.Defs
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Upper bounds for arbitrary collections of $N$-sets

This module formalizes Section 2 upper bounds from *On the $N$-set occupancy problem*
(Demeter–Zhang, arXiv:2403.10678), using standard Lean axioms:

* `hypergeom_prob_eq_prod`, `hypergeom_prob_le_inv_factorial`, `sum_inv_factorial_tail_le`, and
  `pow_div_exp_le_factorial`: the hypergeometric probability decomposition and factorial bounds.
* `occupancyConstant_le_log_div_log_log` and `exists_sparse_subset_occupancy_le_const`:
  Proposition `\ref{18}` and its sparse variant for polynomially sized families.
* `occupancyConstant_le_sixteen_mul`, `occupancyConstant_le_of_card_le_mul`, and
  `occupancyConstant_le_of_card_le_const_mul`: Proposition `\ref{prO}`, the greedy multi-stage
  construction for families of size $O(KN)$.
-/

public section

namespace Papers.arxiv_2403_10678

/-! ### Hypergeometric and factorial estimates -/

private lemma hypergeom_nat_identity {N m l : ℕ} (hl : l ≤ m) :
    N.choose l * (N ^ 2 - N).choose (m - l) * (m.factorial * l.factorial) =
      N.descFactorial l * m.descFactorial l * (N ^ 2 - N).descFactorial (m - l) := by
  have hm : (m - l).factorial * m.descFactorial l = m.factorial := by
    rw [← Nat.descFactorial_self (m - l), Nat.descFactorial_mul_descFactorial hl,
      Nat.descFactorial_self]
  calc
    N.choose l * (N ^ 2 - N).choose (m - l) * (m.factorial * l.factorial)
        = (l.factorial * N.choose l) * ((m - l).factorial * (N ^ 2 - N).choose (m - l)) *
            m.descFactorial l := by rw [← hm]; ring
    _ = N.descFactorial l * m.descFactorial l * (N ^ 2 - N).descFactorial (m - l) := by
        rw [← Nat.descFactorial_eq_factorial_mul_choose,
          ← Nat.descFactorial_eq_factorial_mul_choose]; ring

private lemma choose_sq_mul_factorial {N m l : ℕ} (hl : l ≤ m) :
    (N ^ 2).choose m * m.factorial =
      (N ^ 2).descFactorial l * (N ^ 2 - l).descFactorial (m - l) := by
  rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose,
    ← Nat.descFactorial_mul_descFactorial hl, mul_comm]

private lemma le_sq_of_one_le {N : ℕ} (hN : 1 ≤ N) : N ≤ N ^ 2 := by nlinarith

private lemma hypergeom_split_real {N m l : ℕ} (hN : 1 ≤ N) (hm : m ≤ N) (hl : l ≤ m) :
    ((N.choose l * (N ^ 2 - N).choose (m - l) : ℕ) : ℝ) / ((N ^ 2).choose m : ℝ) =
      (1 / (l.factorial : ℝ)) *
        (((N.descFactorial l : ℝ) * (m.descFactorial l : ℝ)) /
          ((N ^ 2).descFactorial l : ℝ)) *
        (((N ^ 2 - N).descFactorial (m - l) : ℝ) /
          ((N ^ 2 - l).descFactorial (m - l) : ℝ)) := by
  have hm_sq : m ≤ N ^ 2 := hm.trans (le_sq_of_one_le hN)
  have hchoose_pos : (0 : ℝ) < ((N ^ 2).choose m : ℝ) := by exact_mod_cast Nat.choose_pos hm_sq
  have hdesc1_pos : (0 : ℝ) < ((N ^ 2).descFactorial l : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr (hl.trans hm_sq)
  have hdesc2_pos : (0 : ℝ) < ((N ^ 2 - l).descFactorial (m - l) : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr (Nat.sub_le_sub_right hm_sq l)
  have hnat1 :
      ((N.choose l * (N ^ 2 - N).choose (m - l) : ℕ) : ℝ) *
          ((m.factorial : ℝ) * (l.factorial : ℝ)) =
        (N.descFactorial l : ℝ) * (m.descFactorial l : ℝ) *
          ((N ^ 2 - N).descFactorial (m - l) : ℝ) := by
    exact_mod_cast hypergeom_nat_identity (N := N) (m := m) hl
  have hnat2 :
      ((N ^ 2).choose m : ℝ) * (m.factorial : ℝ) =
        ((N ^ 2).descFactorial l : ℝ) * ((N ^ 2 - l).descFactorial (m - l) : ℝ) := by
    exact_mod_cast choose_sq_mul_factorial (N := N) (m := m) hl
  field_simp
  calc
    ((N.choose l * (N ^ 2 - N).choose (m - l) : ℕ) : ℝ) * (l.factorial : ℝ) *
        ((N ^ 2).descFactorial l : ℝ) * ((N ^ 2 - l).descFactorial (m - l) : ℝ)
        = (l.factorial : ℝ) * ((N.choose l * (N ^ 2 - N).choose (m - l) : ℕ) : ℝ) *
            (((N ^ 2).descFactorial l : ℝ) * ((N ^ 2 - l).descFactorial (m - l) : ℝ)) := by
          ring
    _ = ((N ^ 2).choose m : ℝ) * (((N.choose l * (N ^ 2 - N).choose (m - l) : ℕ) : ℝ) *
          ((m.factorial : ℝ) * (l.factorial : ℝ))) := by rw [← hnat2]; ring
    _ = ((N ^ 2).choose m : ℝ) * (N.descFactorial l : ℝ) * (m.descFactorial l : ℝ) *
          ((N ^ 2 - N).descFactorial (m - l) : ℝ) := by rw [hnat1]; ring

private lemma descFactorial_cast_eq_prod {n l : ℕ} (hl : l ≤ n) :
    (n.descFactorial l : ℝ) = ∏ i ∈ Finset.range l, ((n : ℝ) - (i : ℝ)) := by
  rw [Nat.descFactorial_eq_prod_range]
  push_cast
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [Nat.cast_sub ((Nat.le_of_lt (Finset.mem_range.mp hi)).trans hl)]

/-- Exact product decomposition for the hypergeometric probability of hitting `l` elements of an
`N`-set in `[N^2]`. -/
theorem hypergeom_prob_eq_prod {N l : ℕ} (hN : 1 ≤ N) (hl : l ≤ N) :
    ((N.choose l * (N ^ 2 - N).choose (N - l) : ℕ) : ℝ) / ((N ^ 2).choose N : ℝ) =
      (1 / (l.factorial : ℝ)) *
        (∏ i ∈ Finset.Ico 1 l, (((N : ℝ) - i) ^ 2 / ((N : ℝ) ^ 2 - i))) *
        (∏ j ∈ Finset.range (N - l),
          (((N : ℝ) ^ 2 - N - j) / ((N : ℝ) ^ 2 - l - j))) := by
  by_cases h10 : N = 1 ∧ l = 0
  · obtain ⟨rfl, rfl⟩ := h10; simp
  have hN_sq : N ≤ N ^ 2 := le_sq_of_one_le hN
  have hsub_le : N - l ≤ N ^ 2 - N := by
    by_cases hN1 : N = 1
    · have hl1 : l = 1 := by omega
      subst hN1 hl1; simp
    · have hN2 : 2 ≤ N := by omega
      have hmul : N ≤ N * (N - 1) := Nat.le_mul_of_pos_right N (by omega)
      have hsq : N ^ 2 - N = N * (N - 1) := by rw [sq, Nat.mul_sub_left_distrib, mul_one]
      omega
  rw [hypergeom_split_real hN le_rfl hl]
  have hprod1 :
      ((N.descFactorial l : ℝ) * (N.descFactorial l : ℝ)) / ((N ^ 2).descFactorial l : ℝ) =
        ∏ i ∈ Finset.Ico 1 l, (((N : ℝ) - i) ^ 2 / ((N : ℝ) ^ 2 - i)) := by
    rw [descFactorial_cast_eq_prod hl, descFactorial_cast_eq_prod (hl.trans hN_sq),
      ← sq, ← Finset.prod_pow, ← Finset.prod_div_distrib]
    have hsq_cast :
        ∏ i ∈ Finset.range l, ((N : ℝ) - i) ^ 2 / (((N ^ 2 : ℕ) : ℝ) - i) =
          ∏ i ∈ Finset.range l, ((N : ℝ) - i) ^ 2 / ((N : ℝ) ^ 2 - i) :=
      Finset.prod_congr rfl fun i _ ↦ by rw [Nat.cast_pow]
    rw [hsq_cast]
    rcases Nat.eq_zero_or_pos l with rfl | _
    · simp
    · have h0 : Finset.range l = insert 0 (Finset.Ico 1 l) := by
        ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [h0, Finset.prod_insert (by simp)]
      have hNne : (N : ℝ) ≠ 0 := by positivity
      have hfirst : (((N : ℝ) - ((0 : ℕ) : ℝ)) ^ 2 / ((N : ℝ) ^ 2 - ((0 : ℕ) : ℝ))) = 1 := by
        simp [hNne]
      rw [hfirst, one_mul]
  have hprod2 :
      ((N ^ 2 - N).descFactorial (N - l) : ℝ) / ((N ^ 2 - l).descFactorial (N - l) : ℝ) =
        ∏ j ∈ Finset.range (N - l), (((N : ℝ) ^ 2 - N - j) / ((N : ℝ) ^ 2 - l - j)) := by
    rw [descFactorial_cast_eq_prod hsub_le,
      descFactorial_cast_eq_prod (Nat.sub_le_sub_right hN_sq l), ← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ by
      rw [Nat.cast_sub hN_sq, Nat.cast_sub (hl.trans hN_sq), Nat.cast_pow]
  rw [hprod1, hprod2]

/-- Upper bound `1 / l!` on the hypergeometric intersection probability. -/
theorem hypergeom_prob_le_inv_factorial (N l : ℕ) (hl : l ≤ N) :
    ((N.choose l * (N ^ 2 - N).choose (N - l) : ℕ) : ℝ) / ((N ^ 2).choose N : ℝ) ≤
      1 / (l.factorial : ℝ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · obtain rfl : l = 0 := by omega
    simp
  rw [hypergeom_prob_eq_prod hN hl]
  have h1_mem : ∀ i ∈ Finset.Ico 1 l,
      0 ≤ ((N : ℝ) - i) ^ 2 / ((N : ℝ) ^ 2 - i) ∧
        ((N : ℝ) - i) ^ 2 / ((N : ℝ) ^ 2 - i) ≤ 1 := by
    intro i hi
    have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
    have hi_lt : i < N := (Finset.mem_Ico.mp hi).2.trans_le hl
    have hi_sq : (i : ℝ) < (N : ℝ) ^ 2 := by exact_mod_cast (hi_lt.trans_le (le_sq_of_one_le hN))
    have hiR : (i : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hi_lt
    have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
    refine ⟨div_nonneg (sq_nonneg _) (sub_nonneg.mpr hi_sq.le), ?_⟩
    rw [div_le_one (sub_pos.mpr hi_sq)]
    nlinarith
  have h2_mem : ∀ j ∈ Finset.range (N - l),
      0 ≤ ((N : ℝ) ^ 2 - N - j) / ((N : ℝ) ^ 2 - l - j) ∧
        ((N : ℝ) ^ 2 - N - j) / ((N : ℝ) ^ 2 - l - j) ≤ 1 := by
    intro j hj
    have hj_lt : j < N - l := Finset.mem_range.mp hj
    have hl_le : (l : ℝ) ≤ (N : ℝ) := by exact_mod_cast hl
    have hN_sq : (N : ℝ) ≤ (N : ℝ) ^ 2 := by exact_mod_cast le_sq_of_one_le hN
    have hj_le : (j : ℝ) + 1 ≤ (N : ℝ) - l := by
      have h : (j : ℝ) + 1 ≤ ((N - l : ℕ) : ℝ) := by exact_mod_cast hj_lt
      rwa [Nat.cast_sub hl] at h
    have hden_pos : 0 < (N : ℝ) ^ 2 - l - j := by nlinarith
    refine ⟨?_, (div_le_one hden_pos).mpr (by linarith)⟩
    by_cases hN1 : N = 1
    · have hl0 : l = 0 := by omega
      subst hN1 hl0
      have hj0 : j = 0 := by omega
      simp [hj0]
    · have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 2 ≤ N by omega)
      exact div_nonneg (by nlinarith) hden_pos.le
  have h1 : ∏ i ∈ Finset.Ico 1 l, (((N : ℝ) - i) ^ 2 / ((N : ℝ) ^ 2 - i)) ≤ 1 :=
    Finset.prod_le_one₀ (fun i hi ↦ (h1_mem i hi).1) (fun i hi ↦ (h1_mem i hi).2)
  have h2 :
      ∏ j ∈ Finset.range (N - l), (((N : ℝ) ^ 2 - N - j) / ((N : ℝ) ^ 2 - l - j)) ≤ 1 :=
    Finset.prod_le_one₀ (fun j hj ↦ (h2_mem j hj).1) (fun j hj ↦ (h2_mem j hj).2)
  have h1_nonneg : 0 ≤ ∏ i ∈ Finset.Ico 1 l, (((N : ℝ) - i) ^ 2 / ((N : ℝ) ^ 2 - i)) :=
    Finset.prod_nonneg fun i hi ↦ (h1_mem i hi).1
  have hfac_nonneg : (0 : ℝ) ≤ 1 / (l.factorial : ℝ) := by positivity
  exact (mul_le_mul_of_nonneg_left h2 (mul_nonneg hfac_nonneg h1_nonneg)).trans
    (by rw [mul_one]; exact (mul_le_mul_of_nonneg_left h1 hfac_nonneg).trans_eq (mul_one _))

private lemma hypergeom_prob_sparse_le {N m l : ℕ} (hN : 1 ≤ N) (hm : m ≤ N) (hl : l ≤ m) :
    ((N.choose l * (N ^ 2 - N).choose (m - l) : ℕ) : ℝ) / ((N ^ 2).choose m : ℝ) ≤
      ((m : ℝ) / (N : ℝ)) ^ l := by
  have hN_sq : N ≤ N ^ 2 := le_sq_of_one_le hN
  have hm_sq : m ≤ N ^ 2 := hm.trans hN_sq
  have hdesc2_pos : (0 : ℝ) < ((N ^ 2 - l).descFactorial (m - l) : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr (Nat.sub_le_sub_right hm_sq l)
  rw [hypergeom_split_real hN hm hl]
  have htail_le :
      ((N ^ 2 - N).descFactorial (m - l) : ℝ) / ((N ^ 2 - l).descFactorial (m - l) : ℝ) ≤ 1 := by
    rw [div_le_one hdesc2_pos]
    exact_mod_cast Nat.descFactorial_le (m - l) (Nat.sub_le_sub_left (hl.trans hm) (N ^ 2))
  have hinv_le : (1 / (l.factorial : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast Nat.factorial_pos l
  have h_mem : ∀ i ∈ Finset.range l,
      0 ≤ ((N : ℝ) - i) * ((m : ℝ) - i) / (((N ^ 2 : ℕ) : ℝ) - i) ∧
        ((N : ℝ) - i) * ((m : ℝ) - i) / (((N ^ 2 : ℕ) : ℝ) - i) ≤ (m : ℝ) / (N : ℝ) := by
    intro i hi
    have hi_lt : i < l := Finset.mem_range.mp hi
    have hiN : (i : ℝ) ≤ N := by exact_mod_cast (hi_lt.le.trans (hl.trans hm))
    have him : (i : ℝ) ≤ m := by exact_mod_cast (hi_lt.le.trans hl)
    have h3 : (i : ℝ) < (N : ℝ) ^ 2 := by
      exact_mod_cast ((hi_lt.trans_le (hl.trans hm)).trans_le hN_sq)
    have hden : 0 < ((N ^ 2 : ℕ) : ℝ) - i := by rw [Nat.cast_pow]; linarith
    refine ⟨div_nonneg (mul_nonneg (sub_nonneg.mpr hiN) (sub_nonneg.mpr him)) hden.le, ?_⟩
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    rw [Nat.cast_pow, div_le_div_iff₀ (by simpa [Nat.cast_pow] using hden) hNpos]
    have h1N : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hi_mul : (i : ℝ) ≤ N * i := by nlinarith [Nat.cast_nonneg (α := ℝ) i]
    have hm_sub : 0 ≤ (m : ℝ) - i := sub_nonneg.mpr him
    nlinarith
  have hmain_le :
      ((N.descFactorial l : ℝ) * (m.descFactorial l : ℝ)) / ((N ^ 2).descFactorial l : ℝ) ≤
        ((m : ℝ) / (N : ℝ)) ^ l := by
    rw [descFactorial_cast_eq_prod (hl.trans hm), descFactorial_cast_eq_prod hl,
      descFactorial_cast_eq_prod ((hl.trans hm).trans hN_sq),
      ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib,
      show ((m : ℝ) / (N : ℝ)) ^ l = ∏ _i ∈ Finset.range l, ((m : ℝ) / (N : ℝ)) by
        rw [Finset.prod_const, Finset.card_range]]
    exact Finset.prod_le_prod₀ (fun i hi ↦ (h_mem i hi).1) (fun i hi ↦ (h_mem i hi).2)
  exact (mul_le_mul (mul_le_mul hinv_le hmain_le (by positivity) zero_le_one)
    htail_le (by positivity) (by positivity)).trans_eq (by ring)

private lemma two_pow_mul_factorial_le (k j : ℕ) :
    (k + 1).factorial * 2 ^ j ≤ (k + 1 + j).factorial := by
  induction j with
  | zero => simp
  | succ j ih =>
      rw [← Nat.add_assoc, Nat.factorial_succ, pow_succ]
      have h2 : 2 ≤ k + 1 + j + 1 := by omega
      calc
        (k + 1).factorial * (2 ^ j * 2) = 2 * ((k + 1).factorial * 2 ^ j) := by ring
        _ ≤ (k + 1 + j + 1) * (k + 1 + j).factorial := Nat.mul_le_mul h2 ih
        _ = (k + 1 + j + 1).factorial := (Nat.factorial_succ _).symm

private lemma sum_Ico_eq_sum_range (f : ℕ → ℝ) (a b : ℕ) :
    ∑ l ∈ Finset.Ico a b, f l = ∑ j ∈ Finset.range (b - a), f (a + j) := by
  refine Finset.sum_bij (fun l _ ↦ l - a) ?_ ?_ ?_ ?_
  · intro l hl; rw [Finset.mem_Ico] at hl; rw [Finset.mem_range]; omega
  · intro l₁ hl₁ l₂ hl₂ heq; rw [Finset.mem_Ico] at hl₁ hl₂; omega
  · intro j hj; rw [Finset.mem_range] at hj
    refine ⟨a + j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro l hl
    rw [Finset.mem_Ico] at hl
    have heq : a + (l - a) = l := by omega
    rw [heq]

private lemma geom_half_sum_le_two (d : ℕ) : ∑ j ∈ Finset.range d, (1 / 2 : ℝ) ^ j ≤ 2 := by
  rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
  have hpow : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ d := by positivity
  have heq : ((1 / 2 : ℝ) ^ d - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ d) := by ring
  rw [heq]; linarith

/-- Tail sum of reciprocal factorials bound. -/
theorem sum_inv_factorial_tail_le (k N : ℕ) :
    ∑ l ∈ Finset.Ico (k + 1) (N + 1), (1 : ℝ) / (l.factorial : ℝ) ≤
      2 / ((k + 1).factorial : ℝ) := by
  rw [sum_Ico_eq_sum_range]
  have hterm : ∀ j ∈ Finset.range (N + 1 - (k + 1)),
      (1 : ℝ) / ((k + 1 + j).factorial : ℝ) ≤
        (1 / ((k + 1).factorial : ℝ)) * (1 / 2 : ℝ) ^ j := by
    intro j _
    have hcast : ((k + 1).factorial : ℝ) * (2 : ℝ) ^ j ≤ ((k + 1 + j).factorial : ℝ) := by
      exact_mod_cast two_pow_mul_factorial_le k j
    exact (one_div_le_one_div_of_le (by positivity) hcast).trans_eq
      (by rw [one_div_pow]; ring)
  exact ((Finset.sum_le_sum hterm).trans_eq (Finset.mul_sum ..).symm).trans
    ((mul_le_mul_of_nonneg_left (geom_half_sum_le_two _) (by positivity)).trans_eq (by ring))

/-- Lower bound `(k / e)^k ≤ k!` derived from the exponential Taylor series. -/
theorem pow_div_exp_le_factorial (k : ℕ) :
    ((k : ℝ) / Real.exp 1) ^ k ≤ (k.factorial : ℝ) := by
  have hexp := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg k) (k + 1)
  have hterm :
      (k : ℝ) ^ k / (k.factorial : ℝ) ≤
        ∑ i ∈ Finset.range (k + 1), (k : ℝ) ^ i / (i.factorial : ℝ) :=
    Finset.single_le_sum (f := fun i : ℕ ↦ (k : ℝ) ^ i / (i.factorial : ℝ))
      (fun i _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self k))
  have hle : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ (Real.exp 1) ^ k := by
    rw [Real.exp_one_pow]; exact hterm.trans hexp
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by positivity
  have hexp_pos : (0 : ℝ) < (Real.exp 1) ^ k := by positivity
  rw [div_pow, div_le_iff₀ hexp_pos]
  rw [div_le_iff₀ hfac_pos] at hle
  linarith

private lemma exists_subset_card_inter_le_of_sum_lt {N m k : ℕ} (hN : 1 ≤ N) (hm : m ≤ N)
    {𝒮 : Finset (Finset (Fin (N ^ 2)))} (hcard : ∀ S ∈ 𝒮, S.card = N)
    (hlt : (𝒮.card : ℝ) * ∑ l ∈ Finset.Ico (k + 1) (m + 1),
      ((N.choose l * (N ^ 2 - N).choose (m - l) : ℕ) : ℝ) / ((N ^ 2).choose m : ℝ) < 1) :
    ∃ S' : Finset (Fin (N ^ 2)), S'.card = m ∧ ∀ S ∈ 𝒮, (S ∩ S').card ≤ k := by
  let Ω : Finset (Finset (Fin (N ^ 2))) := Finset.univ.powersetCard m
  let bad : Finset (Finset (Fin (N ^ 2))) := Ω.filter fun S' ↦ ∃ S ∈ 𝒮, k < (S ∩ S').card
  have hΩ_card : Ω.card = (N ^ 2).choose m := by
    simp [Ω, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hΩ_pos : (0 : ℝ) < ((N ^ 2).choose m : ℝ) := by
    exact_mod_cast Nat.choose_pos (hm.trans (le_sq_of_one_le hN))
  have hfiber_card : ∀ S ∈ 𝒮, ∀ l ∈ Finset.Ico (k + 1) (m + 1),
      (Ω.filter fun S' ↦ (S ∩ S').card = l).card =
        N.choose l * (N ^ 2 - N).choose (m - l) := by
    intro S hS l hl
    have hl_le : l ≤ m := by have := (Finset.mem_Ico.mp hl).2; omega
    have hcard_prod :
        ((S.powersetCard l) ×ˢ ((Finset.univ \ S).powersetCard (m - l))).card =
          N.choose l * (N ^ 2 - N).choose (m - l) := by
      rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
        Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
        Fintype.card_fin, hcard S hS]
    have hinter_eq : ∀ {A B : Finset (Fin (N ^ 2))}, A ⊆ S → B ⊆ Finset.univ \ S →
        S ∩ (A ∪ B) = A := by
      intro A B hAS hBsub; ext x; simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun ⟨hxS, h⟩ ↦ h.elim id fun hxB ↦
          False.elim ((Finset.mem_sdiff.mp (hBsub hxB)).2 hxS),
        fun hxA ↦ ⟨hAS hxA, Or.inl hxA⟩⟩
    rw [← hcard_prod]
    refine (Finset.card_nbij'
      (fun p : Finset (Fin (N ^ 2)) × Finset (Fin (N ^ 2)) ↦ p.1 ∪ p.2)
      (fun S' ↦ (S ∩ S', S' \ S)) ?_ ?_ ?_ ?_).symm
    · rintro ⟨A, B⟩ hAB
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_powersetCard,
        Finset.mem_powersetCard] at hAB
      rcases hAB with ⟨⟨hAS, hAcard⟩, ⟨hBsub, hBcard⟩⟩
      have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun x hxA hxB ↦
        (Finset.mem_sdiff.mp (hBsub hxB)).2 (hAS hxA)
      have hcard_union : (A ∪ B).card = m := by
        rw [Finset.card_union_of_disjoint hdisj, hAcard, hBcard]; omega
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard]
      exact ⟨⟨Finset.subset_univ _, hcard_union⟩, by rw [hinter_eq hAS hBsub, hAcard]⟩
    · intro S' hS'
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hS'
      rcases hS' with ⟨⟨_, hS'card⟩, hinter_card⟩
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard]
      refine ⟨⟨Finset.inter_subset_left, hinter_card⟩,
        fun x hx ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, (Finset.mem_sdiff.mp hx).2⟩, ?_⟩
      dsimp only
      have hsplit := Finset.card_sdiff_add_card_inter S' S
      rw [Finset.inter_comm] at hsplit; omega
    · rintro ⟨A, B⟩ hAB
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_powersetCard,
        Finset.mem_powersetCard] at hAB
      rcases hAB with ⟨⟨hAS, _⟩, ⟨hBsub, _⟩⟩
      ext x
      · exact (Finset.ext_iff.mp (hinter_eq hAS hBsub) x)
      · simp only [Finset.mem_sdiff, Finset.mem_union]
        exact ⟨fun ⟨h, hxS⟩ ↦ h.elim (fun hxA ↦ False.elim (hxS (hAS hxA))) id,
          fun hxB ↦ ⟨Or.inr hxB, (Finset.mem_sdiff.mp (hBsub hxB)).2⟩⟩
    · intro S' _; ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hbad_sub :
      bad ⊆ 𝒮.biUnion fun S ↦ (Finset.Ico (k + 1) (m + 1)).biUnion fun l ↦
        Ω.filter fun S' ↦ (S ∩ S').card = l := by
    intro S' hS'
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hS'
    rcases hS' with ⟨⟨hS'sub, hS'card⟩, S, hS, hlt_inter⟩
    refine Finset.mem_biUnion.mpr ⟨S, hS, Finset.mem_biUnion.mpr ⟨(S ∩ S').card, ?_, ?_⟩⟩
    · rw [Finset.mem_Ico]
      have hle_m : (S ∩ S').card ≤ m :=
        (Finset.card_le_card Finset.inter_subset_right).trans hS'card.le
      omega
    · exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hS'sub, hS'card⟩, rfl⟩
  have hbad_card :
      bad.card ≤ ∑ S ∈ 𝒮, ∑ l ∈ Finset.Ico (k + 1) (m + 1),
        N.choose l * (N ^ 2 - N).choose (m - l) :=
    (Finset.card_le_card hbad_sub).trans Finset.card_biUnion_le |>.trans
      (Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le) |>.trans_eq
      (Finset.sum_congr rfl fun S hS ↦ Finset.sum_congr rfl fun l hl ↦ hfiber_card S hS l hl)
  have hbad_lt : (bad.card : ℝ) < (Ω.card : ℝ) := by
    have hbad_div :
        (bad.card : ℝ) / ((N ^ 2).choose m : ℝ) ≤
          (𝒮.card : ℝ) * ∑ l ∈ Finset.Ico (k + 1) (m + 1),
            ((N.choose l * (N ^ 2 - N).choose (m - l) : ℕ) : ℝ) / ((N ^ 2).choose m : ℝ) := by
      have hcast :
          (bad.card : ℝ) ≤ (𝒮.card : ℝ) * ∑ l ∈ Finset.Ico (k + 1) (m + 1),
            ((N.choose l * (N ^ 2 - N).choose (m - l) : ℕ) : ℝ) := by
        have h := (Nat.cast_le (α := ℝ)).mpr hbad_card
        push_cast at h
        simpa [Finset.sum_const, nsmul_eq_mul] using h
      rw [div_le_iff₀ hΩ_pos]
      calc
        (bad.card : ℝ) ≤ (𝒮.card : ℝ) * ∑ l ∈ Finset.Ico (k + 1) (m + 1),
            ((N.choose l * (N ^ 2 - N).choose (m - l) : ℕ) : ℝ) := hcast
        _ = (𝒮.card : ℝ) * (∑ l ∈ Finset.Ico (k + 1) (m + 1),
            ((N.choose l * (N ^ 2 - N).choose (m - l) : ℕ) : ℝ) /
              ((N ^ 2).choose m : ℝ)) * ((N ^ 2).choose m : ℝ) := by
            rw [← Finset.sum_div]; field_simp
    have hdiv_lt : (bad.card : ℝ) / ((N ^ 2).choose m : ℝ) < 1 := hbad_div.trans_lt hlt
    rw [div_lt_one hΩ_pos] at hdiv_lt; rwa [hΩ_card]
  have hbad_lt_nat : bad.card < Ω.card := by exact_mod_cast hbad_lt
  have hdiff_ne : (Ω \ bad).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
    exact hbad_lt_nat.not_ge (Finset.card_le_card hempty)
  obtain ⟨S', hS'⟩ := hdiff_ne
  rw [Finset.mem_sdiff, Finset.mem_powersetCard] at hS'
  refine ⟨S', hS'.1.2, fun S hS ↦ ?_⟩
  by_contra hnot; push Not at hnot
  exact hS'.2 (Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr hS'.1, S, hS, hnot⟩)

/-- Any family of at most `N^(1+s)` `N`-sets in `[N^2]` has occupancy constant at most
`β * log N / log (log N)` for any `β > 1 + s` and all sufficiently large `N`. -/
theorem occupancyConstant_le_log_div_log_log (s β : ℝ) (hs : 0 < s) (hβ : 1 + s < β) :
    ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N ≥ N₀, ∀ 𝒮 : Finset (Finset (Fin (N ^ 2))),
      (∀ S ∈ 𝒮, S.card = N) → (𝒮.card : ℝ) ≤ (N : ℝ) ^ (1 + s) →
      (occupancyConstant N 𝒮 : ℝ) ≤ β * Real.log N / Real.log (Real.log N) := by
  have hβ_pos : 0 < β := by linarith
  have hL : Filter.Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hLL : Filter.Tendsto (fun N : ℕ ↦ Real.log (Real.log (N : ℝ))) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp hL
  have hlog_div : Filter.Tendsto (fun u : ℝ ↦ Real.log u / u) Filter.atTop (nhds 0) := by
    simpa [Real.rpow_one] using
      (isLittleO_log_rpow_atTop (zero_lt_one' ℝ)).tendsto_div_nhds_zero
  have hLL_div_L : Filter.Tendsto (fun N : ℕ ↦ Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ))
      Filter.atTop (nhds 0) := hlog_div.comp hL
  have hLLL_div_LL : Filter.Tendsto
      (fun N : ℕ ↦ Real.log (Real.log (Real.log (N : ℝ))) / Real.log (Real.log (N : ℝ)))
      Filter.atTop (nhds 0) := hlog_div.comp hLL
  have hconst_div_LL : Filter.Tendsto (fun N : ℕ ↦ (Real.log β - 1) / Real.log (Real.log (N : ℝ)))
      Filter.atTop (nhds 0) := tendsto_const_nhds.div_atTop hLL
  have hfactor : Filter.Tendsto (fun N : ℕ ↦ 1 + (Real.log β - 1) / Real.log (Real.log (N : ℝ)) -
      Real.log (Real.log (Real.log (N : ℝ))) / Real.log (Real.log (N : ℝ)))
      Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hconst_div_LL |>.sub hLLL_div_LL
  set ε₀ : ℝ := (β - (1 + s)) / (2 * β)
  have hev_L1 : ∀ᶠ N : ℕ in Filter.atTop, 1 < Real.log (N : ℝ) :=
    hL.eventually (Filter.eventually_gt_atTop 1)
  have hev_LL1 : ∀ᶠ N : ℕ in Filter.atTop, 1 < Real.log (Real.log (N : ℝ)) :=
    hLL.eventually (Filter.eventually_gt_atTop 1)
  have hev_x : ∀ᶠ N : ℕ in Filter.atTop,
      Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ) < β / Real.exp 1 :=
    hLL_div_L.eventually (eventually_lt_nhds (div_pos hβ_pos (Real.exp_pos 1)))
  have hε₀_pos : 0 < ε₀ := div_pos (sub_pos.mpr hβ) (by positivity)
  have hev_fac : ∀ᶠ N : ℕ in Filter.atTop,
      1 - ε₀ < 1 + (Real.log β - 1) / Real.log (Real.log (N : ℝ)) -
        Real.log (Real.log (Real.log (N : ℝ))) / Real.log (Real.log (N : ℝ)) :=
    hfactor.eventually (eventually_gt_nhds (by linarith))
  have hev_log2 : ∀ᶠ N : ℕ in Filter.atTop,
      Real.log 2 < ((β - (1 + s)) / 2) * Real.log (N : ℝ) :=
    (Filter.Tendsto.const_mul_atTop (by linarith) hL).eventually
      (Filter.eventually_gt_atTop (Real.log 2))
  obtain ⟨N₁, hN₁⟩ :=
    Filter.eventually_atTop.mp (hev_L1.and (hev_LL1.and (hev_x.and (hev_fac.and hev_log2))))
  refine ⟨max N₁ 3, le_max_right _ _, fun N hN 𝒮 hcard h𝒮 ↦ ?_⟩
  have hN1 : 1 ≤ N := by have := (le_max_right N₁ 3).trans hN; omega
  obtain ⟨hL1, hLL1, hx_rat, hfac_gt, hlog2_lt⟩ := hN₁ N ((le_max_left N₁ 3).trans hN)
  set L : ℝ := Real.log (N : ℝ)
  set LL : ℝ := Real.log L
  set x : ℝ := β * L / LL
  have hL_pos : 0 < L := by linarith
  have hLL_pos : 0 < LL := by linarith
  have hexp_le_x : Real.exp 1 ≤ x := by
    dsimp only [x]; rw [le_div_iff₀ hLL_pos]
    have h1 := mul_le_mul_of_nonneg_right hx_rat.le (by positivity : 0 ≤ L * Real.exp 1)
    have hLne : L ≠ 0 := hL_pos.ne'
    have hexpne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
    calc
      Real.exp 1 * LL = (LL / L) * (L * Real.exp 1) := by field_simp
      _ ≤ (β / Real.exp 1) * (L * Real.exp 1) := h1
      _ = β * L := by field_simp
  have hx_pos : 0 < x := (Real.exp_pos 1).trans_le hexp_le_x
  set k : ℕ := Nat.floor x
  have hx_lt_k1 : x < (k : ℝ) + 1 := Nat.lt_floor_add_one x
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have hx_log : Real.log x = LL + Real.log β - Real.log LL := by
    dsimp only [x, LL]
    rw [Real.log_div (mul_ne_zero hβ_pos.ne' hL_pos.ne') hLL_pos.ne',
      Real.log_mul hβ_pos.ne' hL_pos.ne']
    ring
  have hx_prod :
      x * (Real.log x - 1) = β * L * (1 + (Real.log β - 1) / LL - Real.log LL / LL) := by
    rw [hx_log]; dsimp only [x]; field_simp [hLL_pos.ne']; ring
  have hlow : ((β + (1 + s)) / 2) * L ≤ x * (Real.log x - 1) := by
    have hmul := mul_le_mul_of_nonneg_left hfac_gt.le (by positivity : 0 ≤ β * L)
    have hident : β * L * (1 - ε₀) = ((β + (1 + s)) / 2) * L := by
      dsimp only [ε₀]; field_simp [hβ_pos.ne']; ring
    linarith [hx_prod, hmul, hident]
  have hlog_x_ge : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]; exact (Real.log_le_log_iff (Real.exp_pos 1) hx_pos).mpr hexp_le_x
  have hmono : x * (Real.log x - 1) ≤ ((k : ℝ) + 1) * (Real.log ((k : ℝ) + 1) - 1) :=
    mul_le_mul hx_lt_k1.le
      (sub_le_sub_right ((Real.log_le_log_iff hx_pos hk1_pos).mpr hx_lt_k1.le) 1)
      (sub_nonneg.mpr hlog_x_ge) hk1_pos.le
  have hfac_pos : (0 : ℝ) < ((k + 1).factorial : ℝ) := by positivity
  have hlog_pow :
      Real.log ((((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1)) =
        ((k : ℝ) + 1) * (Real.log ((k : ℝ) + 1) - 1) := by
    rw [Real.log_pow, Real.log_div (by exact_mod_cast (Nat.succ_pos k).ne') (Real.exp_pos 1).ne',
      Real.log_exp]
    push_cast; ring
  have hlog_fac :
      ((k : ℝ) + 1) * (Real.log ((k : ℝ) + 1) - 1) ≤ Real.log ((k + 1).factorial : ℝ) := by
    rw [← hlog_pow]
    exact (Real.log_le_log_iff (by positivity) hfac_pos).mpr (pow_div_exp_le_factorial (k + 1))
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hlog_lhs : Real.log (2 * (N : ℝ) ^ (1 + s)) = Real.log 2 + (1 + s) * L := by
    rw [Real.log_mul two_ne_zero (Real.rpow_pos_of_pos hNpos _).ne', Real.log_rpow hNpos]
  have hfac_gt : 2 * (N : ℝ) ^ (1 + s) < ((k + 1).factorial : ℝ) := by
    refine (Real.log_lt_log_iff (by positivity) hfac_pos).mp ?_
    linarith [hlog_lhs, hlog2_lt, hlow, hmono, hlog_fac]
  have hsum_lt :
      (𝒮.card : ℝ) * ∑ l ∈ Finset.Ico (k + 1) (N + 1),
        ((N.choose l * (N ^ 2 - N).choose (N - l) : ℕ) : ℝ) / ((N ^ 2).choose N : ℝ) < 1 := by
    have hterm_le :
        ∑ l ∈ Finset.Ico (k + 1) (N + 1),
          ((N.choose l * (N ^ 2 - N).choose (N - l) : ℕ) : ℝ) / ((N ^ 2).choose N : ℝ) ≤
          2 / ((k + 1).factorial : ℝ) :=
      (Finset.sum_le_sum fun l hl ↦ hypergeom_prob_le_inv_factorial N l
        (by have := (Finset.mem_Ico.mp hl).2; omega)).trans (sum_inv_factorial_tail_le k N)
    calc
      (𝒮.card : ℝ) * ∑ l ∈ Finset.Ico (k + 1) (N + 1),
          ((N.choose l * (N ^ 2 - N).choose (N - l) : ℕ) : ℝ) / ((N ^ 2).choose N : ℝ)
          ≤ (N : ℝ) ^ (1 + s) * (2 / ((k + 1).factorial : ℝ)) :=
            mul_le_mul h𝒮 hterm_le (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
      _ = (2 * (N : ℝ) ^ (1 + s)) / ((k + 1).factorial : ℝ) := by ring
      _ < 1 := (div_lt_one hfac_pos).mpr hfac_gt
  obtain ⟨S', hS'card, hS'bound⟩ :=
    exists_subset_card_inter_le_of_sum_lt hN1 le_rfl hcard hsum_lt
  exact (Nat.cast_le.mpr (occupancyConstant_le_of_forall hS'card hS'bound)).trans
    (Nat.floor_le hx_pos.le)

/-- Sparse variant of the polynomial-family occupancy upper bound: for `ε > 0` and any `s : ℝ`,
if `|𝒮| ≤ N^(1+s)` then for large `N` there exists a subset `S'` of size `⌊N^(1-ε)⌋` whose
intersection with every `S ∈ 𝒮` has size at most a constant `K`. -/
theorem exists_sparse_subset_occupancy_le_const (ε s : ℝ) (hε0 : 0 < ε) :
    ∃ K N₀ : ℕ, ∀ N ≥ N₀, ∀ 𝒮 : Finset (Finset (Fin (N ^ 2))),
      (∀ S ∈ 𝒮, S.card = N) → (𝒮.card : ℝ) ≤ (N : ℝ) ^ (1 + s) →
      ∃ S' : Finset (Fin (N ^ 2)),
        S'.card = Nat.floor ((N : ℝ) ^ (1 - ε)) ∧ ∀ S ∈ 𝒮, (S ∩ S').card ≤ K := by
  let K : ℕ := Nat.floor ((1 + s) / ε)
  have hK_lt : (1 + s) / ε < (K : ℝ) + 1 := Nat.lt_floor_add_one ((1 + s) / ε)
  have hK_mul : 1 + s < ε * ((K : ℝ) + 1) := by rwa [div_lt_iff₀ hε0, mul_comm] at hK_lt
  let δ : ℝ := ε * ((K : ℝ) + 1) - (1 + s)
  have hδ : 0 < δ := sub_pos.mpr hK_mul
  have hev_half : ∀ᶠ N : ℕ in Filter.atTop, (N : ℝ) ^ (-ε) < 1 / 2 :=
    ((tendsto_rpow_neg_atTop hε0).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hev_delta : ∀ᶠ N : ℕ in Filter.atTop, (N : ℝ) ^ (-δ) < 1 / 2 :=
    ((tendsto_rpow_neg_atTop hδ).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨N₀, hN₀⟩ :=
    Filter.eventually_atTop.mp ((Filter.eventually_ge_atTop 1).and (hev_half.and hev_delta))
  refine ⟨K, N₀, fun N hN 𝒮 hcard h𝒮 ↦ ?_⟩
  obtain ⟨hN1, hr_half, hr_delta⟩ := hN₀ N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN1_real : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hrpow_le_N : (N : ℝ) ^ (1 - ε) ≤ (N : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hN1_real (by linarith)).trans_eq (Real.rpow_one _)
  let m : ℕ := Nat.floor ((N : ℝ) ^ (1 - ε))
  have hm_le_rpow : (m : ℝ) ≤ (N : ℝ) ^ (1 - ε) := Nat.floor_le (Real.rpow_nonneg hNpos.le _)
  have hm_le_N : m ≤ N := by exact_mod_cast hm_le_rpow.trans hrpow_le_N
  have hm_div_le : (m : ℝ) / (N : ℝ) ≤ (N : ℝ) ^ (-ε) := by
    have hdiv : (N : ℝ) ^ (1 - ε) / (N : ℝ) = (N : ℝ) ^ (-ε) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hNpos]; congr 1; ring
    exact (div_le_div_of_nonneg_right hm_le_rpow hNpos.le).trans_eq hdiv
  have hsum_tail :
      ∑ l ∈ Finset.Ico (K + 1) (m + 1), ((m : ℝ) / (N : ℝ)) ^ l ≤
        2 * (N : ℝ) ^ (-ε * ((K : ℝ) + 1)) := by
    rw [sum_Ico_eq_sum_range]
    have hterm : ∀ j ∈ Finset.range (m + 1 - (K + 1)),
        ((m : ℝ) / (N : ℝ)) ^ (K + 1 + j) ≤ ((N : ℝ) ^ (-ε)) ^ (K + 1) * (1 / 2 : ℝ) ^ j := by
      intro j _
      calc
        ((m : ℝ) / (N : ℝ)) ^ (K + 1 + j)
            ≤ ((N : ℝ) ^ (-ε)) ^ (K + 1 + j) := pow_le_pow_left₀ (by positivity) hm_div_le _
        _ = ((N : ℝ) ^ (-ε)) ^ (K + 1) * ((N : ℝ) ^ (-ε)) ^ j := pow_add _ _ _
        _ ≤ ((N : ℝ) ^ (-ε)) ^ (K + 1) * (1 / 2 : ℝ) ^ j := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Real.rpow_nonneg hNpos.le _) hr_half.le j) (by positivity)
    have hsum_le : ∑ j ∈ Finset.range (m + 1 - (K + 1)), ((m : ℝ) / (N : ℝ)) ^ (K + 1 + j) ≤
        ((N : ℝ) ^ (-ε)) ^ (K + 1) * 2 := by
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (geom_half_sum_le_two _) (by positivity)
    have hpow_rpow : ((N : ℝ) ^ (-ε)) ^ (K + 1) = (N : ℝ) ^ (-ε * ((K : ℝ) + 1)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; push_cast; ring_nf
    rwa [hpow_rpow, mul_comm] at hsum_le
  have hsum_lt :
      (𝒮.card : ℝ) * ∑ l ∈ Finset.Ico (K + 1) (m + 1),
        ((N.choose l * (N ^ 2 - N).choose (m - l) : ℕ) : ℝ) / ((N ^ 2).choose m : ℝ) < 1 := by
    have hprob_sum :
        ∑ l ∈ Finset.Ico (K + 1) (m + 1),
          ((N.choose l * (N ^ 2 - N).choose (m - l) : ℕ) : ℝ) / ((N ^ 2).choose m : ℝ) ≤
          2 * (N : ℝ) ^ (-ε * ((K : ℝ) + 1)) :=
      (Finset.sum_le_sum fun l hl ↦ hypergeom_prob_sparse_le hN1 hm_le_N
        (by have := (Finset.mem_Ico.mp hl).2; omega)).trans hsum_tail
    have hexp_combine :
        (N : ℝ) ^ (1 + s) * (2 * (N : ℝ) ^ (-ε * ((K : ℝ) + 1))) = 2 * (N : ℝ) ^ (-δ) := by
      rw [mul_left_comm, ← Real.rpow_add hNpos]; congr 2; dsimp only [δ]; ring
    have hmul :=
      mul_le_mul h𝒮 hprob_sum (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
    linarith [hmul, hexp_combine]
  obtain ⟨S', hS'card, hS'bound⟩ :=
    exists_subset_card_inter_le_of_sum_lt hN1 hm_le_N hcard hsum_lt
  exact ⟨S', hS'card, hS'bound⟩

/-! ### Greedy multi-stage construction for linear-size families -/

private lemma sum_card_filter_mem {N : ℕ} (𝒮 : Finset (Finset (Fin (N ^ 2))))
    (hcard : ∀ S ∈ 𝒮, S.card = N) :
    ∑ n : Fin (N ^ 2), (𝒮.filter (fun S ↦ n ∈ S)).card = 𝒮.card * N := by
  calc
    ∑ n : Fin (N ^ 2), (𝒮.filter (fun S ↦ n ∈ S)).card
        = ∑ n : Fin (N ^ 2), ∑ S ∈ 𝒮, if n ∈ S then 1 else 0 :=
          Finset.sum_congr rfl fun n _ ↦ Finset.card_filter _ _
    _ = ∑ S ∈ 𝒮, ∑ n : Fin (N ^ 2), if n ∈ S then 1 else 0 := Finset.sum_comm
    _ = ∑ S ∈ 𝒮, S.card := Finset.sum_congr rfl fun S _ ↦ by
        rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    _ = 𝒮.card * N := by rw [Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul]

private def hitClosure {N : ℕ} (𝒮 : Finset (Finset (Fin (N ^ 2))))
    (x : Fin (N ^ 2)) : Finset (Fin (N ^ 2)) :=
  insert x ((𝒮.filter (fun S ↦ x ∈ S)).biUnion id)

private lemma mem_hitClosure_self {N : ℕ} (𝒮 : Finset (Finset (Fin (N ^ 2))))
    (x : Fin (N ^ 2)) : x ∈ hitClosure 𝒮 x :=
  Finset.mem_insert_self _ _

private lemma subset_hitClosure {N : ℕ} {𝒮 : Finset (Finset (Fin (N ^ 2)))}
    {x : Fin (N ^ 2)} {S : Finset (Fin (N ^ 2))} (hS : S ∈ 𝒮) (hx : x ∈ S) :
    S ⊆ hitClosure 𝒮 x :=
  (Finset.subset_biUnion_of_mem id (Finset.mem_filter.mpr ⟨hS, hx⟩)).trans
    (Finset.subset_insert _ _)

private lemma card_sdiff_hitClosure_lt {N : ℕ} (𝒮 : Finset (Finset (Fin (N ^ 2))))
    {R : Finset (Fin (N ^ 2))} (hR : R.Nonempty) :
    (R \ hitClosure 𝒮 (R.min' hR)).card < R.card := by
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_of_subset Finset.sdiff_subset]
  exact ⟨R.min' hR, Finset.min'_mem R hR,
    fun h ↦ (Finset.mem_sdiff.mp h).2 (mem_hitClosure_self 𝒮 _)⟩

private lemma card_hitClosure_le {N : ℕ} {K : ℝ} (hK : 1 ≤ K) (hN : 1 ≤ N)
    {𝒮 : Finset (Finset (Fin (N ^ 2)))} (hcard : ∀ S ∈ 𝒮, S.card = N)
    {x : Fin (N ^ 2)} (hx : ((𝒮.filter (fun S ↦ x ∈ S)).card : ℝ) ≤ 2 * K) :
    ((hitClosure 𝒮 x).card : ℝ) ≤ 2 * K * N := by
  by_cases hne : (𝒮.filter (fun S ↦ x ∈ S)).Nonempty
  · obtain ⟨S₀, hS₀⟩ := hne
    have heq : hitClosure 𝒮 x = (𝒮.filter (fun S ↦ x ∈ S)).biUnion id :=
      Finset.insert_eq_of_mem (Finset.mem_biUnion.mpr ⟨S₀, hS₀, (Finset.mem_filter.mp hS₀).2⟩)
    have hcard_bi : (hitClosure 𝒮 x).card ≤ (𝒮.filter (fun S ↦ x ∈ S)).card * N := by
      rw [heq]
      calc
        ((𝒮.filter (fun S ↦ x ∈ S)).biUnion id).card
            ≤ ∑ S ∈ 𝒮.filter (fun S ↦ x ∈ S), S.card := Finset.card_biUnion_le
        _ = (𝒮.filter (fun S ↦ x ∈ S)).card * N := by
            rw [Finset.sum_congr rfl fun S hS ↦ hcard S (Finset.mem_filter.mp hS).1,
              Finset.sum_const, smul_eq_mul]
    have hcard_real : ((hitClosure 𝒮 x).card : ℝ) ≤
        ((𝒮.filter (fun S ↦ x ∈ S)).card : ℝ) * (N : ℝ) := by exact_mod_cast hcard_bi
    exact hcard_real.trans (mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg N))
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have heq : hitClosure 𝒮 x = {x} := by simp [hitClosure, hne]
    rw [heq, Finset.card_singleton, Nat.cast_one]
    have hN_real : (1 : ℝ) ≤ N := by exact_mod_cast hN
    nlinarith

private def greedyStage {N : ℕ} (𝒮 : Finset (Finset (Fin (N ^ 2))))
    (R : Finset (Fin (N ^ 2))) : Finset (Fin (N ^ 2)) :=
  if hR : R.Nonempty then
    let x := R.min' hR
    insert x (greedyStage 𝒮 (R \ hitClosure 𝒮 x))
  else ∅
termination_by R.card
decreasing_by exact card_sdiff_hitClosure_lt 𝒮 hR

private lemma greedyStage_subset {N : ℕ} (𝒮 : Finset (Finset (Fin (N ^ 2))))
    (R : Finset (Fin (N ^ 2))) : greedyStage 𝒮 R ⊆ R := by
  rw [greedyStage]
  split_ifs with hR
  · exact Finset.insert_subset_iff.mpr ⟨Finset.min'_mem R hR,
      (greedyStage_subset 𝒮 (R \ hitClosure 𝒮 (R.min' hR))).trans Finset.sdiff_subset⟩
  · exact Finset.empty_subset R
termination_by R.card
decreasing_by exact card_sdiff_hitClosure_lt 𝒮 hR

private lemma card_inter_greedyStage_le_one {N : ℕ} (𝒮 : Finset (Finset (Fin (N ^ 2))))
    (R : Finset (Fin (N ^ 2))) :
    ∀ S ∈ 𝒮, (S ∩ greedyStage 𝒮 R).card ≤ 1 := by
  intro S hS
  rw [greedyStage]
  split_ifs with hR
  · set x := R.min' hR
    set T' := greedyStage 𝒮 (R \ hitClosure 𝒮 x)
    by_cases hx : x ∈ S
    · have hSsub : S ⊆ hitClosure 𝒮 x := subset_hitClosure hS hx
      have hdisj : Disjoint S T' := Finset.disjoint_left.mpr fun y hyS hyT ↦
        (Finset.mem_sdiff.mp (greedyStage_subset 𝒮 (R \ hitClosure 𝒮 x) hyT)).2 (hSsub hyS)
      have hinter : S ∩ insert x T' = {x} := by
        ext y; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨hyS, h⟩ ↦ h.elim id fun hyT ↦
            False.elim (Finset.disjoint_left.mp hdisj hyS hyT),
          fun hy ↦ ⟨hy ▸ hx, Or.inl hy⟩⟩
      rw [hinter, Finset.card_singleton]
    · have hinter : S ∩ insert x T' = S ∩ T' := by
        ext y; simp only [Finset.mem_inter, Finset.mem_insert]
        exact ⟨fun ⟨hyS, h⟩ ↦ ⟨hyS, h.elim (fun hyx ↦ False.elim (hx (hyx ▸ hyS))) id⟩,
          fun ⟨hyS, hyT⟩ ↦ ⟨hyS, Or.inr hyT⟩⟩
      rw [hinter]
      exact card_inter_greedyStage_le_one 𝒮 (R \ hitClosure 𝒮 x) S hS
  · simp
termination_by R.card
decreasing_by exact card_sdiff_hitClosure_lt 𝒮 hR

private lemma card_le_card_greedyStage_mul {N : ℕ} {M : ℝ} (hM : 0 ≤ M)
    {𝒮 : Finset (Finset (Fin (N ^ 2)))} {P R : Finset (Fin (N ^ 2))}
    (hRP : R ⊆ P) (hbound : ∀ x ∈ P, ((hitClosure 𝒮 x).card : ℝ) ≤ M) :
    (R.card : ℝ) ≤ ((greedyStage 𝒮 R).card : ℝ) * M := by
  rw [greedyStage]
  split_ifs with hR
  · set x := R.min' hR
    set R' := R \ hitClosure 𝒮 x
    set T' := greedyStage 𝒮 R'
    have hx_not_T' : x ∉ T' := fun h ↦
      (Finset.mem_sdiff.mp (greedyStage_subset 𝒮 R' h)).2 (mem_hitClosure_self 𝒮 x)
    have hRsub : R ⊆ hitClosure 𝒮 x ∪ R' := fun y hy ↦ by
      by_cases hyh : y ∈ hitClosure 𝒮 x
      · exact Finset.mem_union_left _ hyh
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hy, hyh⟩)
    have hRcard_real : (R.card : ℝ) ≤ ((hitClosure 𝒮 x).card : ℝ) + (R'.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hRsub).trans (Finset.card_union_le _ _)
    have hih : (R'.card : ℝ) ≤ (T'.card : ℝ) * M :=
      card_le_card_greedyStage_mul hM (Finset.sdiff_subset.trans hRP) hbound
    have hxM := hbound x (hRP (Finset.min'_mem R hR))
    rw [Finset.card_insert_of_notMem hx_not_T', Nat.cast_add, Nat.cast_one]
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hR]; simp
termination_by R.card
decreasing_by exact card_sdiff_hitClosure_lt 𝒮 hR

private lemma multiStage_exists {N : ℕ} {K : ℝ} (hK : 1 ≤ K) (hN : 4 ≤ N)
    {𝒮 : Finset (Finset (Fin (N ^ 2)))} {P : Finset (Fin (N ^ 2))}
    (hP_card : (N : ℝ) ^ 2 / 2 ≤ (P.card : ℝ))
    (hbound : ∀ x ∈ P, ((hitClosure 𝒮 x).card : ℝ) ≤ 2 * K * N)
    (U : Finset (Fin (N ^ 2))) (m : ℕ)
    (hUP : U ⊆ P) (hU_inter : ∀ S ∈ 𝒮, (S ∩ U).card ≤ m)
    (hU_size : (m : ℝ) * ((N : ℝ) / (8 * K)) ≤ (U.card : ℝ))
    (hm_lt : (m : ℝ) < 8 * K + 1) :
    ∃ U' : Finset (Fin (N ^ 2)), N ≤ U'.card ∧
      ∃ m' : ℕ, (m' : ℝ) < 8 * K + 1 ∧ ∀ S ∈ 𝒮, (S ∩ U').card ≤ m' := by
  by_cases hNU : N ≤ U.card
  · exact ⟨U, hNU, m, hm_lt, hU_inter⟩
  have hU_lt : U.card < N := Nat.lt_of_not_ge hNU
  let R : Finset (Fin (N ^ 2)) := P \ U
  let T : Finset (Fin (N ^ 2)) := greedyStage 𝒮 R
  have hN_real : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hU_real : (U.card : ℝ) < N := by exact_mod_cast hU_lt
  have hPU_card : P.card ≤ R.card + U.card := by
    have h1 := Finset.card_sdiff_add_card_inter P U
    have h2 : (P ∩ U).card ≤ U.card := Finset.card_le_card Finset.inter_subset_right
    dsimp only [R]; omega
  have hR_ge : (N : ℝ) ^ 2 / 4 ≤ (R.card : ℝ) := by
    have hPU_real : (P.card : ℝ) ≤ (R.card : ℝ) + (U.card : ℝ) := by exact_mod_cast hPU_card
    nlinarith
  have hT_mul := card_le_card_greedyStage_mul (by positivity) (P := P) (R := R)
    Finset.sdiff_subset hbound
  have hT_ge : (N : ℝ) / (8 * K) ≤ (T.card : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have h2 : (N : ℝ) ^ 2 ≤ (T.card : ℝ) * (8 * K) * N := by linarith
    nlinarith
  have hT_nat_pos : 1 ≤ T.card := by
    have : (0 : ℕ) < T.card := by
      exact_mod_cast (div_pos (by linarith) (by positivity)).trans_le hT_ge
    omega
  have hdisj : Disjoint U T := Finset.disjoint_left.mpr fun x hxU hxT ↦
    (Finset.mem_sdiff.mp (greedyStage_subset 𝒮 R hxT)).2 hxU
  have hUT_card : (U ∪ T).card = U.card + T.card := Finset.card_union_of_disjoint hdisj
  have hm_lt_8K : (m : ℝ) < 8 * K := by
    have hdiv_pos : 0 < (N : ℝ) / (8 * K) := by positivity
    have heq : (8 * K) * ((N : ℝ) / (8 * K)) = (N : ℝ) := by
      field_simp [show K ≠ 0 by linarith]
    exact lt_of_mul_lt_mul_right (by linarith [hU_size, hU_real, heq]) hdiv_pos.le
  have hm1_lt : ((m + 1 : ℕ) : ℝ) < 8 * K + 1 := by push_cast; linarith
  have hUT_inter : ∀ S ∈ 𝒮, (S ∩ (U ∪ T)).card ≤ m + 1 := fun S hS ↦ by
    rw [Finset.inter_union_distrib_left]
    exact (Finset.card_union_le _ _).trans
      (Nat.add_le_add (hU_inter S hS) (card_inter_greedyStage_le_one 𝒮 R S hS))
  have hUT_size : ((m + 1 : ℕ) : ℝ) * ((N : ℝ) / (8 * K)) ≤ ((U ∪ T).card : ℝ) := by
    rw [hUT_card]; push_cast; linarith
  have hUT_P : U ∪ T ⊆ P :=
    Finset.union_subset hUP ((greedyStage_subset 𝒮 R).trans Finset.sdiff_subset)
  have hdec : N - (U ∪ greedyStage 𝒮 (P \ U)).card < N - U.card := by
    change N - (U ∪ T).card < N - U.card; omega
  exact multiStage_exists hK hN hP_card hbound (U ∪ T) (m + 1) hUT_P hUT_inter hUT_size hm1_lt
termination_by N - U.card
decreasing_by exact hdec

/-- Explicit occupancy upper bound for linear-size families: every family `𝒮` of `N`-sets in
`[N^2]` with `|𝒮| ≤ K * N` has occupancy constant at most `16 * K`. -/
theorem occupancyConstant_le_sixteen_mul (N : ℕ) {K : ℝ} (hK : 0 ≤ K)
    (𝒮 : Finset (Finset (Fin (N ^ 2))))
    (hcard : ∀ S ∈ 𝒮, S.card = N) (h𝒮 : (𝒮.card : ℝ) ≤ K * N) :
    (occupancyConstant N 𝒮 : ℝ) ≤ 16 * K := by
  by_cases hltN : 𝒮.card < N
  · rw [occupancyConstant_eq_zero_of_card_lt hcard hltN, Nat.cast_zero]; positivity
  have hNle : N ≤ 𝒮.card := Nat.le_of_not_lt hltN
  by_cases hbig : (N : ℝ) ≤ 16 * K
  · exact (Nat.cast_le.mpr (occupancyConstant_le_N N 𝒮)).trans hbig
  have hN_gt : 16 * K < (N : ℝ) := lt_of_not_ge hbig
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · simp at hN_gt; linarith
  have hK1 : 1 ≤ K := by
    have hN_le_KN : (N : ℝ) ≤ K * (N : ℝ) := (Nat.cast_le (α := ℝ)).mpr hNle |>.trans h𝒮
    have hNpos_real : (0 : ℝ) < N := by exact_mod_cast hNpos
    nlinarith
  have hN4 : 4 ≤ N := by
    have : 16 < N := by exact_mod_cast (by linarith : (16 : ℝ) < N)
    omega
  let B : Finset (Fin (N ^ 2)) :=
    Finset.univ.filter fun n ↦ 2 * K < ((𝒮.filter (fun S ↦ n ∈ S)).card : ℝ)
  let P : Finset (Fin (N ^ 2)) := Finset.univ \ B
  have hsum_deg :
      ∑ n : Fin (N ^ 2), ((𝒮.filter (fun S ↦ n ∈ S)).card : ℝ) = (𝒮.card : ℝ) * N := by
    exact_mod_cast sum_card_filter_mem 𝒮 hcard
  have hB_mul : (B.card : ℝ) * (2 * K) ≤ (N : ℝ) ^ 2 * K := by
    have h1 : (B.card : ℝ) * (2 * K) ≤ ∑ n ∈ B, ((𝒮.filter (fun S ↦ n ∈ S)).card : ℝ) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun n hn ↦ (Finset.mem_filter.mp hn).2.le
    have h2 := Finset.sum_le_univ_sum_of_nonneg (s := B)
      (f := fun n : Fin (N ^ 2) ↦ ((𝒮.filter (fun S ↦ n ∈ S)).card : ℝ)) fun _ ↦ Nat.cast_nonneg _
    have h3 : (𝒮.card : ℝ) * (N : ℝ) ≤ (N : ℝ) ^ 2 * K := by
      nlinarith [mul_le_mul_of_nonneg_right h𝒮 (Nat.cast_nonneg N)]
    linarith
  have hP_ge : (N : ℝ) ^ 2 / 2 ≤ (P.card : ℝ) := by
    have hK_pos : 0 < K := by linarith
    have hB_le : (B.card : ℝ) ≤ (N : ℝ) ^ 2 / 2 := by rw [le_div_iff₀ two_pos]; nlinarith
    have hPB_card : P.card + B.card = N ^ 2 := by
      simpa [P] using Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin (N ^ 2))) B
    have hPB_real : (P.card : ℝ) + (B.card : ℝ) = (N : ℝ) ^ 2 := by exact_mod_cast hPB_card
    linarith
  have hbound : ∀ x ∈ P, ((hitClosure 𝒮 x).card : ℝ) ≤ 2 * K * N := fun x hx ↦
    card_hitClosure_le hK1 hNpos hcard (le_of_not_gt fun h ↦
      (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩))
  obtain ⟨U', hU'card, m', hm'_lt, hU'_inter⟩ :=
    multiStage_exists hK1 hN4 hP_ge hbound ∅ 0 (Finset.empty_subset _) (by simp) (by simp)
      (by norm_num; linarith)
  obtain ⟨S', hS'U', hS'card⟩ := Finset.exists_subset_card_eq hU'card
  have hocc_le : occupancyConstant N 𝒮 ≤ m' :=
    occupancyConstant_le_of_forall hS'card fun S hS ↦
      (Finset.card_le_card (Finset.inter_subset_inter Finset.Subset.rfl hS'U')).trans
        (hU'_inter S hS)
  exact (Nat.cast_le (α := ℝ)).mpr hocc_le |>.trans (by linarith)

/-- Occupancy constant upper bound `C(𝒮) ≤ C₁ * K` under `|𝒮| ≤ K * N` and `0 ≤ K ≤ C₀ * N`,
with a universal constant `C₁ > 0` independent of `C₀`, `K`, `N`, and `𝒮`. -/
theorem occupancyConstant_le_of_card_le_mul :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (C₀ : ℝ), 0 < C₀ → ∀ (N : ℕ) (K : ℝ)
      (𝒮 : Finset (Finset (Fin (N ^ 2)))),
      0 ≤ K → K ≤ C₀ * N → (∀ S ∈ 𝒮, S.card = N) →
      (𝒮.card : ℝ) ≤ K * N → (occupancyConstant N 𝒮 : ℝ) ≤ C₁ * K :=
  ⟨16, by norm_num, fun _ _ N _ 𝒮 hK _ hcard h𝒮 ↦
    occupancyConstant_le_sixteen_mul N hK 𝒮 hcard h𝒮⟩

/-- Constant occupancy bound `C(𝒮) ≤ C₁` for linear-size families `|𝒮| ≤ C₀ * N`. -/
theorem occupancyConstant_le_of_card_le_const_mul (C₀ : ℝ) (hC₀ : 0 ≤ C₀) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (N : ℕ) (𝒮 : Finset (Finset (Fin (N ^ 2)))),
      (∀ S ∈ 𝒮, S.card = N) → (𝒮.card : ℝ) ≤ C₀ * N →
      (occupancyConstant N 𝒮 : ℝ) ≤ C₁ := by
  refine ⟨16 * C₀ + 1, by positivity, fun N 𝒮 hcard h𝒮 ↦ ?_⟩
  exact (occupancyConstant_le_sixteen_mul N hC₀ 𝒮 hcard h𝒮).trans (by linarith)

end Papers.arxiv_2403_10678
