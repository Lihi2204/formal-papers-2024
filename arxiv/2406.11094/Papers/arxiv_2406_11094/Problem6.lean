module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bela Bajnok, Evan Chen, "Report on the 12th
   Annual USA Junior Mathematical Olympiad", arXiv:2406.11094 (v1),
   https://arxiv.org/abs/2406.11094v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.Defs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 12th USAJMO Problem 6: $2n$-Variable Cyclic System

Formalization of the sixth problem (proposed by Mohsen Jamaali) and both of its official solutions
from Béla Bajnok and Evan Chen, *Report on the 12th Annual USA Junior Mathematical Olympiad*
(`arXiv:2406.11094v1`).

Given $n \ge 4$, we classify all positive real solutions $(a_1, a_2, \dots, a_{2n})$ to the cyclic
system
$$a_{2i-1} = \frac{1}{a_{2i-2}} + \frac{1}{a_{2i}}, \qquad a_{2i} = a_{2i-1} + a_{2i+1}$$
(with indices taken modulo $2n$, so $a_0 = a_{2n}$ and $a_{2n+1} = a_1$). The unique solution is
$a_1 = a_3 = \dots = a_{2n-1} = 1$ and $a_2 = a_4 = \dots = a_{2n} = 2$. Both the First Solution
(via HM–AM and QM–AM) and the Second Solution (via extremal $\min$/$\max$ terms) are formalized,
and the classification in fact holds for all $n \ge 1$ (while for $n = 0$ the system is vacuous).

## Main declarations

- `Papers.arxiv_2406_11094.IsCyclicSystemSolution`: predicate for a positive real solution
  `a : ZMod (2 * n) → ℝ` of the $2n$-equation cyclic system.
- `Papers.arxiv_2406_11094.evenTerm`: the $n$-periodic even subsequence $b_i = a_{2i}$ indexed
  by `ZMod n`.
- `Papers.arxiv_2406_11094.even_elimination_eq`: elimination of the odd-indexed variables, giving
  $b_i = 1 / b_{i-1} + 2 / b_i + 1 / b_{i+1}$.
- `Papers.arxiv_2406_11094.problem6_first_solution`: proof of uniqueness via the First Solution
  (HM–AM and QM–AM inequalities).
- `Papers.arxiv_2406_11094.problem6_second_solution`: proof of uniqueness via the Second Solution
  (extremal minimum and maximum argument).
- `Papers.arxiv_2406_11094.problem6_iff`: classification theorem for $n \ge 4$ on
  `ZMod (2 * n) → ℝ`.
- `Papers.arxiv_2406_11094.problem6_iff_of_one_le`: sharper classification for all $n \ge 1$.
- `Papers.arxiv_2406_11094.problem6_nat_iff`: equivalent 1-indexed formulation on
  `a : ℕ → ℝ` over $1 \le k \le 2n$.
- `Papers.arxiv_2406_11094.exists_cyclicSystemSolution`: explicit non-vacuity witness for
  $n \ge 4$.

## Source correspondence

- `JMO_CMJ_09_10.tex`, lines 268–322 (Problem 6, First Solution,
  and Second Solution).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_11094

/-- Predicate asserting that `a : ZMod (2 * n) → ℝ` is a positive real solution to the cyclic
system of $2n$ equations in USAJMO Problem 6, with `a (k : ZMod (2 * n))` representing $a_k$
(and `a 0` representing $a_{2n}$). -/
def IsCyclicSystemSolution (n : ℕ) (a : ZMod (2 * n) → ℝ) : Prop :=
  (∀ k : ZMod (2 * n), 0 < a k) ∧
  (∀ i : Fin n,
    a (2 * ((i : ℕ) : ZMod (2 * n)) + 1) =
      1 / a (2 * ((i : ℕ) : ZMod (2 * n))) +
      1 / a (2 * ((i : ℕ) : ZMod (2 * n)) + 2)) ∧
  (∀ i : Fin n,
    a (2 * ((i : ℕ) : ZMod (2 * n)) + 2) =
      a (2 * ((i : ℕ) : ZMod (2 * n)) + 1) +
      a (2 * ((i : ℕ) : ZMod (2 * n)) + 3))

/-- Unfolding characterization of `IsCyclicSystemSolution`. -/
theorem isCyclicSystemSolution_iff (n : ℕ) (a : ZMod (2 * n) → ℝ) :
    IsCyclicSystemSolution n a ↔
      (∀ k : ZMod (2 * n), 0 < a k) ∧
      (∀ i : Fin n,
        a (2 * ((i : ℕ) : ZMod (2 * n)) + 1) =
          1 / a (2 * ((i : ℕ) : ZMod (2 * n))) +
          1 / a (2 * ((i : ℕ) : ZMod (2 * n)) + 2)) ∧
      (∀ i : Fin n,
        a (2 * ((i : ℕ) : ZMod (2 * n)) + 2) =
          a (2 * ((i : ℕ) : ZMod (2 * n)) + 1) +
          a (2 * ((i : ℕ) : ZMod (2 * n)) + 3)) :=
  Iff.rfl

/-- The even-indexed subsequence $b_i = a_{2i}$ indexed by `i : ZMod n`. -/
def evenTerm {n : ℕ} (a : ZMod (2 * n) → ℝ) (i : ZMod n) : ℝ :=
  a (2 * (ZMod.val i : ZMod (2 * n)))

/-- Function-level defining equation for `evenTerm`. -/
theorem evenTerm_def {n : ℕ} (a : ZMod (2 * n) → ℝ) :
    evenTerm a = fun i : ZMod n ↦ a (2 * (ZMod.val i : ZMod (2 * n))) := by
  rfl

/-- Evaluation of `evenTerm` at an index `i : ZMod n`. -/
@[simp]
theorem evenTerm_apply {n : ℕ} (a : ZMod (2 * n) → ℝ) (i : ZMod n) :
    evenTerm a i = a (2 * (ZMod.val i : ZMod (2 * n))) := by
  rfl

private lemma two_mul_natCast_self (n : ℕ) : (2 : ZMod (2 * n)) * (n : ZMod (2 * n)) = 0 := by
  have h : ((2 * n : ℕ) : ZMod (2 * n)) = 0 := ZMod.natCast_self (2 * n)
  push_cast at h
  exact h

private lemma evenZMod_add_one {n : ℕ} [NeZero n] (i : ZMod n) :
    2 * (ZMod.val (i + 1) : ZMod (2 * n)) = 2 * (ZMod.val i : ZMod (2 * n)) + 2 := by
  have hval : ZMod.val (i + 1) = (ZMod.val i + 1) % n := by
    have hi : ((ZMod.val i + 1 : ℕ) : ZMod n) = i + 1 := by
      push_cast
      rw [ZMod.natCast_zmod_val]
    rw [← hi, ZMod.val_natCast]
  have hdiv : 2 * n * ((ZMod.val i + 1) / n) + 2 * ((ZMod.val i + 1) % n) =
      2 * (ZMod.val i + 1) := by
    have h := Nat.div_add_mod (ZMod.val i + 1) n
    linarith
  have hcast :
      ((2 * n * ((ZMod.val i + 1) / n) + 2 * ((ZMod.val i + 1) % n) : ℕ) : ZMod (2 * n)) =
        ((2 * (ZMod.val i + 1) : ℕ) : ZMod (2 * n)) :=
    congrArg (Nat.cast : ℕ → ZMod (2 * n)) hdiv
  rw [hval]
  push_cast at hcast ⊢
  rw [two_mul_natCast_self, zero_mul, zero_add] at hcast
  simpa [mul_add] using hcast

private lemma evenZMod_sub_one {n : ℕ} [NeZero n] (i : ZMod n) :
    2 * (ZMod.val (i - 1) : ZMod (2 * n)) = 2 * (ZMod.val i : ZMod (2 * n)) - 2 := by
  have h := evenZMod_add_one (i - 1)
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

private lemma evenTerm_pos {n : ℕ} {a : ZMod (2 * n) → ℝ}
    (ha : IsCyclicSystemSolution n a) (i : ZMod n) : 0 < evenTerm a i :=
  ha.1 _

private lemma odd_eq_at_zmod {n : ℕ} [NeZero n] {a : ZMod (2 * n) → ℝ}
    (ha : IsCyclicSystemSolution n a) (i : ZMod n) :
    a (2 * (ZMod.val i : ZMod (2 * n)) + 1) =
      1 / evenTerm a i + 1 / evenTerm a (i + 1) := by
  let j : Fin n := ⟨ZMod.val i, ZMod.val_lt i⟩
  have hj := ha.2.1 j
  have hjval : ((j : ℕ) : ZMod (2 * n)) = (ZMod.val i : ZMod (2 * n)) := rfl
  rw [hjval] at hj
  rw [hj, evenTerm_apply, evenTerm_apply, evenZMod_add_one]

private lemma even_eq_at_zmod {n : ℕ} [NeZero n] {a : ZMod (2 * n) → ℝ}
    (ha : IsCyclicSystemSolution n a) (i : ZMod n) :
    evenTerm a i =
      a (2 * (ZMod.val (i - 1) : ZMod (2 * n)) + 1) +
      a (2 * (ZMod.val i : ZMod (2 * n)) + 1) := by
  let j : Fin n := ⟨ZMod.val (i - 1), ZMod.val_lt (i - 1)⟩
  have hj := ha.2.2 j
  have hjval : ((j : ℕ) : ZMod (2 * n)) = (ZMod.val (i - 1) : ZMod (2 * n)) := rfl
  rw [hjval] at hj
  have h1 : 2 * (ZMod.val (i - 1) : ZMod (2 * n)) + 2 = 2 * (ZMod.val i : ZMod (2 * n)) := by
    rw [evenZMod_sub_one, sub_add_cancel]
  have h2 : 2 * (ZMod.val (i - 1) : ZMod (2 * n)) + 3 =
      2 * (ZMod.val i : ZMod (2 * n)) + 1 := by
    rw [evenZMod_sub_one]
    ring
  rw [h1, h2] at hj
  exact hj

/-- **Elimination equation (1)** (`JMO_CMJ_09_10.tex:284-287`): eliminating the odd-indexed
variables yields $b_i = \frac{1}{b_{i-1}} + \frac{2}{b_i} + \frac{1}{b_{i+1}}$ for all
`i : ZMod n`. -/
theorem even_elimination_eq {n : ℕ} [NeZero n] {a : ZMod (2 * n) → ℝ}
    (ha : IsCyclicSystemSolution n a) (i : ZMod n) :
    evenTerm a i =
      1 / evenTerm a (i - 1) + 2 / evenTerm a i + 1 / evenTerm a (i + 1) := by
  have he := even_eq_at_zmod ha i
  have ho1 := odd_eq_at_zmod ha (i - 1)
  have ho2 := odd_eq_at_zmod ha i
  rw [sub_add_cancel] at ho1
  calc
    evenTerm a i =
        a (2 * (ZMod.val (i - 1) : ZMod (2 * n)) + 1) +
        a (2 * (ZMod.val i : ZMod (2 * n)) + 1) := he
    _ = (1 / evenTerm a (i - 1) + 1 / evenTerm a i) +
        (1 / evenTerm a i + 1 / evenTerm a (i + 1)) := by rw [ho1, ho2]
    _ = 1 / evenTerm a (i - 1) + 2 / evenTerm a i + 1 / evenTerm a (i + 1) := by ring

private lemma sum_shift_sub_one {n : ℕ} [NeZero n] (f : ZMod n → ℝ) :
    ∑ i : ZMod n, f (i - 1) = ∑ i : ZMod n, f i :=
  Equiv.sum_comp (Equiv.subRight (1 : ZMod n)) f

private lemma sum_shift_add_one {n : ℕ} [NeZero n] (f : ZMod n → ℝ) :
    ∑ i : ZMod n, f (i + 1) = ∑ i : ZMod n, f i :=
  Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) f

/-! ### First Solution (`JMO_CMJ_09_10.tex:282-315`) -/

private lemma sum_evenTerm_eq_sum_four_div {n : ℕ} [NeZero n] {a : ZMod (2 * n) → ℝ}
    (ha : IsCyclicSystemSolution n a) :
    ∑ i : ZMod n, evenTerm a i = ∑ i : ZMod n, 4 / evenTerm a i := by
  have h1 :
      ∑ i : ZMod n, evenTerm a i =
        ∑ i : ZMod n,
          (1 / evenTerm a (i - 1) + 2 / evenTerm a i + 1 / evenTerm a (i + 1)) :=
    Finset.sum_congr rfl fun i _ ↦ even_elimination_eq ha i
  rw [h1]
  simp only [Finset.sum_add_distrib]
  rw [sum_shift_sub_one (fun i ↦ 1 / evenTerm a i),
    sum_shift_add_one (fun i ↦ 1 / evenTerm a i)]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma sum_inv_evenTerm_eq {n : ℕ} [NeZero n] {a : ZMod (2 * n) → ℝ}
    (ha : IsCyclicSystemSolution n a) :
    ∑ i : ZMod n, 1 / evenTerm a i = (∑ i : ZMod n, evenTerm a i) / 4 := by
  have h := sum_evenTerm_eq_sum_four_div ha
  have h4 : ∑ i : ZMod n, 4 / evenTerm a i = 4 * ∑ i : ZMod n, 1 / evenTerm a i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  linarith

private lemma hm_am_evenTerm {n : ℕ} [NeZero n] {a : ZMod (2 * n) → ℝ}
    (ha : IsCyclicSystemSolution n a) :
    (n : ℝ) / (∑ i : ZMod n, 1 / evenTerm a i) ≤ (∑ i : ZMod n, evenTerm a i) / n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hcs := Finset.sq_sum_div_le_sum_sq_div (Finset.univ : Finset (ZMod n))
    (fun _ ↦ (1 : ℝ)) (g := fun i ↦ 1 / evenTerm a i)
    (fun i _ ↦ one_div_pos.mpr (evenTerm_pos ha i))
  have hcard : ∑ _i : ZMod n, (1 : ℝ) = n := by
    simp [ZMod.card]
  have hrhs : ∑ i : ZMod n, (1 : ℝ) ^ 2 / (1 / evenTerm a i) = ∑ i : ZMod n, evenTerm a i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp
  rw [hcard, hrhs] at hcs
  have hdiv := div_le_div_of_nonneg_right hcs hn_pos.le
  simpa [sq, mul_div_assoc, hn_pos.ne'] using hdiv

private lemma two_mul_n_le_sum_evenTerm {n : ℕ} [NeZero n] {a : ZMod (2 * n) → ℝ}
    (ha : IsCyclicSystemSolution n a) :
    2 * (n : ℝ) ≤ ∑ i : ZMod n, evenTerm a i := by
  set S : ℝ := ∑ i : ZMod n, evenTerm a i
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hS_pos : 0 < S :=
    Finset.sum_pos (fun i _ ↦ evenTerm_pos ha i) Finset.univ_nonempty
  have hhm := hm_am_evenTerm ha
  rw [sum_inv_evenTerm_eq ha] at hhm
  have hmul : (n : ℝ) / (S / 4) * (n : ℝ) ≤ S / (n : ℝ) * (n : ℝ) :=
    mul_le_mul_of_nonneg_right hhm hn_pos.le
  have hsq : 4 * (n : ℝ) ^ 2 ≤ S ^ 2 := by
    have hS4 : (0 : ℝ) < S / 4 := by positivity
    rw [div_mul_cancel₀ _ hn_pos.ne'] at hmul
    calc
      4 * (n : ℝ) ^ 2 = (n : ℝ) / (S / 4) * (n : ℝ) * (S / 4) * 4 := by
        field_simp [hS_pos.ne']
      _ ≤ S * (S / 4) * 4 := by nlinarith
      _ = S ^ 2 := by ring
  nlinarith

private lemma n_eq_sum_adj_recip_sq {n : ℕ} [NeZero n] {a : ZMod (2 * n) → ℝ}
    (ha : IsCyclicSystemSolution n a) :
    (n : ℝ) = ∑ i : ZMod n, (1 / evenTerm a i + 1 / evenTerm a (i + 1)) ^ 2 := by
  have h4 (i : ZMod n) :
      (1 : ℝ) =
        1 / (evenTerm a (i - 1) * evenTerm a i) +
        2 / evenTerm a i ^ 2 +
        1 / (evenTerm a i * evenTerm a (i + 1)) := by
    have hi := evenTerm_pos ha i
    have h1 := congrArg (· / evenTerm a i) (even_elimination_eq ha i)
    rw [div_self hi.ne'] at h1
    calc
      (1 : ℝ) = (1 / evenTerm a (i - 1) + 2 / evenTerm a i + 1 / evenTerm a (i + 1)) /
          evenTerm a i := h1
      _ = 1 / (evenTerm a (i - 1) * evenTerm a i) +
          2 / evenTerm a i ^ 2 +
          1 / (evenTerm a i * evenTerm a (i + 1)) := by
        field_simp [hi.ne']
  have hsum :
      (n : ℝ) =
        ∑ i : ZMod n,
          (1 / (evenTerm a (i - 1) * evenTerm a i) +
            2 / evenTerm a i ^ 2 +
            1 / (evenTerm a i * evenTerm a (i + 1))) := by
    calc
      (n : ℝ) = ∑ _i : ZMod n, (1 : ℝ) := by simp [ZMod.card]
      _ = ∑ i : ZMod n,
          (1 / (evenTerm a (i - 1) * evenTerm a i) +
            2 / evenTerm a i ^ 2 +
            1 / (evenTerm a i * evenTerm a (i + 1))) :=
        Finset.sum_congr rfl fun i _ ↦ h4 i
  rw [hsum]
  simp only [Finset.sum_add_distrib]
  have hs1 :
      ∑ i : ZMod n, 1 / (evenTerm a (i - 1) * evenTerm a i) =
        ∑ i : ZMod n, 1 / (evenTerm a i * evenTerm a (i + 1)) := by
    have h := sum_shift_add_one (fun i : ZMod n ↦ 1 / (evenTerm a (i - 1) * evenTerm a i))
    simp only [add_sub_cancel_right] at h
    exact h.symm
  have hs2 :
      ∑ i : ZMod n, 2 / evenTerm a i ^ 2 =
        (∑ i : ZMod n, 1 / evenTerm a i ^ 2) + ∑ i : ZMod n, 1 / evenTerm a (i + 1) ^ 2 := by
    have h2 : ∑ i : ZMod n, 2 / evenTerm a i ^ 2 =
        (∑ i : ZMod n, 1 / evenTerm a i ^ 2) + ∑ i : ZMod n, 1 / evenTerm a i ^ 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [h2, sum_shift_add_one (fun i ↦ 1 / evenTerm a i ^ 2)]
  rw [hs1, hs2]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma sum_evenTerm_le_two_mul_n {n : ℕ} [NeZero n] {a : ZMod (2 * n) → ℝ}
    (ha : IsCyclicSystemSolution n a) :
    ∑ i : ZMod n, evenTerm a i ≤ 2 * (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hqm := sum_div_card_sq_le_sum_sq_div_card
    (s := (Finset.univ : Finset (ZMod n)))
    (f := fun i ↦ 1 / evenTerm a i + 1 / evenTerm a (i + 1))
  have hcard : ((Finset.univ : Finset (ZMod n)).card : ℝ) = n := by
    simp [ZMod.card]
  rw [hcard, ← n_eq_sum_adj_recip_sq ha, div_self hn_pos.ne'] at hqm
  have hlin :
      ∑ i : ZMod n, (1 / evenTerm a i + 1 / evenTerm a (i + 1)) =
        (1 / 2 : ℝ) * ∑ i : ZMod n, evenTerm a i := by
    rw [Finset.sum_add_distrib, sum_shift_add_one (fun i ↦ 1 / evenTerm a i),
      sum_inv_evenTerm_eq ha]
    ring
  rw [hlin] at hqm
  have hS_nonneg : 0 ≤ ∑ i : ZMod n, evenTerm a i :=
    Finset.sum_nonneg fun i _ ↦ (evenTerm_pos ha i).le
  have hnonneg : 0 ≤ ((1 / 2 : ℝ) * ∑ i : ZMod n, evenTerm a i) / (n : ℝ) := by positivity
  have hle1 : ((1 / 2 : ℝ) * ∑ i : ZMod n, evenTerm a i) / (n : ℝ) ≤ 1 := by
    nlinarith
  have hmul := mul_le_mul_of_nonneg_right hle1 hn_pos.le
  rw [div_mul_cancel₀ _ hn_pos.ne', one_mul] at hmul
  linarith

private lemma hm_am_eq_implies_all_eq {n : ℕ} [NeZero n] {b : ZMod n → ℝ}
    (hb : ∀ i, 0 < b i)
    (heq : (∑ i : ZMod n, b i) * (∑ i : ZMod n, 1 / b i) = (n : ℝ) ^ 2) :
    ∀ i j : ZMod n, b i = b j := by
  have hdiff :
      ∑ i : ZMod n, ∑ j : ZMod n, (b i - b j) ^ 2 / (b i * b j) =
        2 * ((∑ i : ZMod n, b i) * (∑ j : ZMod n, 1 / b j) - (n : ℝ) ^ 2) := by
    have hterm (i j : ZMod n) :
        (b i - b j) ^ 2 / (b i * b j) = b i * (1 / b j) + b j * (1 / b i) - 2 := by
      have hi := (hb i).ne'
      have hj := (hb j).ne'
      field_simp
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hconst : ∑ _i : ZMod n, ∑ _j : ZMod n, (2 : ℝ) = 2 * (n : ℝ) ^ 2 := by
      simp [ZMod.card]
      ring
    have h1 :
        ∑ i : ZMod n, ∑ j : ZMod n, b i * (1 / b j) =
          (∑ i : ZMod n, b i) * (∑ j : ZMod n, 1 / b j) := by
      rw [Finset.sum_mul_sum]
    have h2 :
        ∑ i : ZMod n, ∑ j : ZMod n, b j * (1 / b i) =
          (∑ i : ZMod n, b i) * (∑ j : ZMod n, 1 / b j) := by
      rw [Finset.sum_comm]
      simpa only [mul_comm] using
        (Finset.sum_mul_sum Finset.univ Finset.univ b (fun i ↦ 1 / b i)).symm
    rw [h1, h2, hconst]
    ring
  rw [heq, sub_self, mul_zero] at hdiff
  have hnonneg : ∀ i ∈ (Finset.univ : Finset (ZMod n)),
      0 ≤ ∑ j : ZMod n, (b i - b j) ^ 2 / (b i * b j) := by
    intro i _
    exact Finset.sum_nonneg fun j _ ↦ div_nonneg (sq_nonneg _) (mul_pos (hb i) (hb j)).le
  have houter := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hdiff
  intro i j
  have hinner :=
    (Finset.sum_eq_zero_iff_of_nonneg
      (fun k _ ↦ div_nonneg (sq_nonneg _) (mul_pos (hb i) (hb k)).le)).mp
      (houter i (Finset.mem_univ i)) j (Finset.mem_univ j)
  rcases div_eq_zero_iff.mp hinner with hsq | hden
  · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · exact absurd hden (mul_pos (hb i) (hb j)).ne'

private lemma eq_solution_of_evenTerm_eq_two {n : ℕ} [NeZero n] {a : ZMod (2 * n) → ℝ}
    (ha : IsCyclicSystemSolution n a) (hb2 : ∀ i : ZMod n, evenTerm a i = 2) :
    ∀ i : Fin n,
      a (2 * ((i : ℕ) : ZMod (2 * n)) + 1) = 1 ∧
      a (2 * ((i : ℕ) : ZMod (2 * n)) + 2) = 2 := by
  intro i
  let z : ZMod n := ((i : ℕ) : ZMod n)
  have hval : (ZMod.val z : ZMod (2 * n)) = ((i : ℕ) : ZMod (2 * n)) := by
    have hlt : (i : ℕ) < n := i.isLt
    have hz : ZMod.val z = (i : ℕ) := ZMod.val_natCast_of_lt hlt
    rw [hz]
  have heven : a (2 * ((i : ℕ) : ZMod (2 * n)) + 2) = 2 := by
    have h := hb2 (z + 1)
    rw [evenTerm_apply, evenZMod_add_one, hval] at h
    exact h
  have hodd : a (2 * ((i : ℕ) : ZMod (2 * n)) + 1) = 1 := by
    have ho := odd_eq_at_zmod ha z
    rw [hval, hb2 z, hb2 (z + 1)] at ho
    norm_num at ho
    exact ho
  exact ⟨hodd, heven⟩

private lemma first_solution_of_neZero {n : ℕ} [NeZero n] {a : ZMod (2 * n) → ℝ}
    (ha : IsCyclicSystemSolution n a) :
    ∀ i : Fin n,
      a (2 * ((i : ℕ) : ZMod (2 * n)) + 1) = 1 ∧
      a (2 * ((i : ℕ) : ZMod (2 * n)) + 2) = 2 := by
  have hsum : ∑ i : ZMod n, evenTerm a i = 2 * (n : ℝ) :=
    le_antisymm (sum_evenTerm_le_two_mul_n ha) (two_mul_n_le_sum_evenTerm ha)
  have heq : (∑ i : ZMod n, evenTerm a i) * (∑ i : ZMod n, 1 / evenTerm a i) = (n : ℝ) ^ 2 := by
    rw [sum_inv_evenTerm_eq ha, hsum]
    ring
  have hall := hm_am_eq_implies_all_eq (evenTerm_pos ha) heq
  have hb2 : ∀ i : ZMod n, evenTerm a i = 2 := by
    intro i
    have hconst : ∑ j : ZMod n, evenTerm a j = (n : ℝ) * evenTerm a i := by
      calc
        ∑ j : ZMod n, evenTerm a j = ∑ _j : ZMod n, evenTerm a i :=
          Finset.sum_congr rfl fun j _ ↦ hall j i
        _ = (n : ℝ) * evenTerm a i := by simp [ZMod.card]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
    nlinarith
  exact eq_solution_of_evenTerm_eq_two ha hb2

/-- **First Solution** (`JMO_CMJ_09_10.tex:282-315`): using the HM–AM and QM–AM inequalities, any
positive real solution for $n \ge 4$ satisfies $a_{2i-1} = 1$ and $a_{2i} = 2$ for all
$i \in \{1, \dots, n\}$. -/
theorem problem6_first_solution {n : ℕ} (hn : 4 ≤ n) {a : ZMod (2 * n) → ℝ}
    (ha : IsCyclicSystemSolution n a) :
    ∀ i : Fin n,
      a (2 * ((i : ℕ) : ZMod (2 * n)) + 1) = 1 ∧
      a (2 * ((i : ℕ) : ZMod (2 * n)) + 2) = 2 := by
  have : NeZero n := ⟨by omega⟩
  exact first_solution_of_neZero ha

/-! ### Second Solution (`JMO_CMJ_09_10.tex:318-321`) -/

private lemma second_solution_of_neZero {n : ℕ} [NeZero n] {a : ZMod (2 * n) → ℝ}
    (ha : IsCyclicSystemSolution n a) :
    ∀ i : Fin n,
      a (2 * ((i : ℕ) : ZMod (2 * n)) + 1) = 1 ∧
      a (2 * ((i : ℕ) : ZMod (2 * n)) + 2) = 2 := by
  let b := evenTerm a
  have hne : (Finset.univ : Finset (ZMod n)).Nonempty := Finset.univ_nonempty
  set m : ℝ := Finset.univ.inf' hne b
  set M : ℝ := Finset.univ.sup' hne b
  obtain ⟨j, -, hmj⟩ := Finset.exists_mem_eq_inf' hne b
  obtain ⟨k, -, hMk⟩ := Finset.exists_mem_eq_sup' hne b
  have hmj' : m = b j := hmj
  have hMk' : M = b k := hMk
  have hm_le : ∀ i : ZMod n, m ≤ b i := fun i ↦ Finset.inf'_le b (Finset.mem_univ i)
  have hle_M : ∀ i : ZMod n, b i ≤ M := fun i ↦ Finset.le_sup' b (Finset.mem_univ i)
  have hm_pos : 0 < m := by
    rw [hmj']
    exact evenTerm_pos ha j
  have hM_pos : 0 < M := by
    rw [hMk']
    exact evenTerm_pos ha k
  have hm_ge : 2 / m + 2 / M ≤ m := by
    have hj : m = 1 / b (j - 1) + 2 / m + 1 / b (j + 1) := by
      rw [hmj']
      exact even_elimination_eq ha j
    have h1 : 1 / M ≤ 1 / b (j - 1) := one_div_le_one_div_of_le (evenTerm_pos ha _) (hle_M _)
    have h2 : 1 / M ≤ 1 / b (j + 1) := one_div_le_one_div_of_le (evenTerm_pos ha _) (hle_M _)
    have hring : 1 / M + 2 / m + 1 / M = 2 / m + 2 / M := by ring
    linarith
  have hM_le : M ≤ 2 / m + 2 / M := by
    have hk : M = 1 / b (k - 1) + 2 / M + 1 / b (k + 1) := by
      rw [hMk']
      exact even_elimination_eq ha k
    have h1 : 1 / b (k - 1) ≤ 1 / m := one_div_le_one_div_of_le hm_pos (hm_le _)
    have h2 : 1 / b (k + 1) ≤ 1 / m := one_div_le_one_div_of_le hm_pos (hm_le _)
    have hring : 1 / m + 2 / M + 1 / m = 2 / m + 2 / M := by ring
    linarith
  have hmM : m = M := le_antisymm ((hm_le k).trans hMk'.symm.le) (hM_le.trans hm_ge)
  have hb_const : ∀ i : ZMod n, b i = m :=
    fun i ↦ le_antisymm ((hle_M i).trans hmM.symm.le) (hm_le i)
  have hb2 : ∀ i : ZMod n, evenTerm a i = 2 := by
    intro i
    have hi : b i = 1 / b (i - 1) + 2 / b i + 1 / b (i + 1) := even_elimination_eq ha i
    rw [hb_const i, hb_const (i - 1), hb_const (i + 1)] at hi
    have hsq : m ^ 2 = 4 := by
      have hmul := congrArg (· * m) hi
      field_simp [hm_pos.ne'] at hmul
      linarith
    have hm2 : m = 2 := by nlinarith
    rw [← hm2]
    exact hb_const i
  exact eq_solution_of_evenTerm_eq_two ha hb2

/-- **Second Solution** (`JMO_CMJ_09_10.tex:318-321`): using the extremal minimum $m$ and maximum
$M$ of the even terms, any positive real solution for $n \ge 4$ satisfies $a_{2i-1} = 1$ and
$a_{2i} = 2$ for all $i \in \{1, \dots, n\}$. -/
theorem problem6_second_solution {n : ℕ} (hn : 4 ≤ n) {a : ZMod (2 * n) → ℝ}
    (ha : IsCyclicSystemSolution n a) :
    ∀ i : Fin n,
      a (2 * ((i : ℕ) : ZMod (2 * n)) + 1) = 1 ∧
      a (2 * ((i : ℕ) : ZMod (2 * n)) + 2) = 2 := by
  have : NeZero n := ⟨by omega⟩
  exact second_solution_of_neZero ha

/-! ### Converse and Classification Theorems -/

private lemma const_isCyclicSystemSolution {n : ℕ} [NeZero n] {a : ZMod (2 * n) → ℝ}
    (h : ∀ i : Fin n,
      a (2 * ((i : ℕ) : ZMod (2 * n)) + 1) = 1 ∧
      a (2 * ((i : ℕ) : ZMod (2 * n)) + 2) = 2) :
    IsCyclicSystemSolution n a := by
  have heven : ∀ z : ZMod n, evenTerm a z = 2 := by
    intro z
    let i : Fin n := ⟨ZMod.val (z - 1), ZMod.val_lt (z - 1)⟩
    have hi := (h i).2
    have hcast : 2 * ((i : ℕ) : ZMod (2 * n)) + 2 = 2 * (ZMod.val z : ZMod (2 * n)) := by
      change 2 * (ZMod.val (z - 1) : ZMod (2 * n)) + 2 = 2 * (ZMod.val z : ZMod (2 * n))
      rw [evenZMod_sub_one, sub_add_cancel]
    rw [evenTerm_apply, ← hcast]
    exact hi
  have hodd : ∀ z : ZMod n, a (2 * (ZMod.val z : ZMod (2 * n)) + 1) = 1 := by
    intro z
    let i : Fin n := ⟨ZMod.val z, ZMod.val_lt z⟩
    exact (h i).1
  refine ⟨?_, ?_, ?_⟩
  · intro k
    have hlt : ZMod.val k < 2 * n := ZMod.val_lt k
    have hk : k = (ZMod.val k : ZMod (2 * n)) := (ZMod.natCast_zmod_val k).symm
    rw [hk]
    rcases Nat.even_or_odd (ZMod.val k) with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hm_lt : m < n := by omega
      let z : ZMod n := (m : ZMod n)
      have hz_val : ZMod.val z = m := ZMod.val_natCast_of_lt hm_lt
      have hev := heven z
      rw [evenTerm_apply, hz_val] at hev
      have hcast : ((ZMod.val k : ℕ) : ZMod (2 * n)) = 2 * (m : ZMod (2 * n)) := by
        rw [hm]
        push_cast
        ring
      rw [hcast, hev]
      norm_num
    · have hm_lt : m < n := by omega
      let z : ZMod n := (m : ZMod n)
      have hz_val : ZMod.val z = m := ZMod.val_natCast_of_lt hm_lt
      have hod := hodd z
      rw [hz_val] at hod
      have hcast : ((ZMod.val k : ℕ) : ZMod (2 * n)) = 2 * (m : ZMod (2 * n)) + 1 := by
        rw [hm]
        push_cast
        ring
      rw [hcast, hod]
      norm_num
  · intro i
    let z : ZMod n := ((i : ℕ) : ZMod n)
    have hval : (ZMod.val z : ZMod (2 * n)) = ((i : ℕ) : ZMod (2 * n)) :=
      congrArg (Nat.cast : ℕ → ZMod (2 * n)) (ZMod.val_natCast_of_lt i.isLt)
    have h0 := heven z
    have h2 := heven (z + 1)
    rw [evenTerm_apply, hval] at h0
    rw [evenTerm_apply, evenZMod_add_one, hval] at h2
    rw [(h i).1, h0, h2]
    norm_num
  · intro i
    let z : ZMod n := ((i : ℕ) : ZMod n)
    have hval : (ZMod.val z : ZMod (2 * n)) = ((i : ℕ) : ZMod (2 * n)) :=
      congrArg (Nat.cast : ℕ → ZMod (2 * n)) (ZMod.val_natCast_of_lt i.isLt)
    have h1 := hodd z
    have h3 := hodd (z + 1)
    rw [hval] at h1
    rw [evenZMod_add_one, hval] at h3
    have hadd : 2 * ((i : ℕ) : ZMod (2 * n)) + 3 = (2 * ((i : ℕ) : ZMod (2 * n)) + 2) + 1 := by
      ring
    rw [(h i).2, h1, hadd, h3]
    norm_num

/-- Sharper classification for all $n \ge 1$: `a : ZMod (2 * n) → ℝ` solves the $2n$-variable
cyclic system if and only if $a_{2i-1} = 1$ and $a_{2i} = 2$ for every $i \in \{1, \dots, n\}$. -/
theorem problem6_iff_of_one_le {n : ℕ} (hn : 1 ≤ n) (a : ZMod (2 * n) → ℝ) :
    IsCyclicSystemSolution n a ↔
      ∀ i : Fin n,
        a (2 * ((i : ℕ) : ZMod (2 * n)) + 1) = 1 ∧
        a (2 * ((i : ℕ) : ZMod (2 * n)) + 2) = 2 := by
  have : NeZero n := ⟨by omega⟩
  exact ⟨first_solution_of_neZero, const_isCyclicSystemSolution⟩

/-- **12th USAJMO Problem 6** (`JMO_CMJ_09_10.tex:268-322`): for any integer $n \ge 4$, a function
`a : ZMod (2 * n) → ℝ` is a positive real solution to the $2n$-equation cyclic system if and only
if $a_{2i-1} = 1$ and $a_{2i} = 2$ for all $i \in \{1, \dots, n\}$. -/
theorem problem6_iff {n : ℕ} (hn : 4 ≤ n) (a : ZMod (2 * n) → ℝ) :
    IsCyclicSystemSolution n a ↔
      ∀ i : Fin n,
        a (2 * ((i : ℕ) : ZMod (2 * n)) + 1) = 1 ∧
        a (2 * ((i : ℕ) : ZMod (2 * n)) + 2) = 2 :=
  problem6_iff_of_one_le (by omega) a

/-- Equivalent 1-indexed formulation of USAJMO Problem 6 on a sequence `a : ℕ → ℝ` indexed by
$k \in \{1, \dots, 2n\}$. -/
theorem problem6_nat_iff {n : ℕ} (hn : 4 ≤ n) (a : ℕ → ℝ) :
    ((∀ k, 1 ≤ k → k ≤ 2 * n → 0 < a k) ∧
      (∀ i, 1 ≤ i → i ≤ n →
        a (2 * i - 1) =
          1 / a (if i = 1 then 2 * n else 2 * i - 2) + 1 / a (2 * i)) ∧
      (∀ i, 1 ≤ i → i ≤ n →
        a (2 * i) =
          a (2 * i - 1) + a (if i = n then 1 else 2 * i + 1))) ↔
      (∀ i, 1 ≤ i → i ≤ n → a (2 * i - 1) = 1 ∧ a (2 * i) = 2) := by
  have : NeZero (2 * n) := ⟨by omega⟩
  let b : ZMod (2 * n) → ℝ := fun z ↦ a (if ZMod.val z = 0 then 2 * n else ZMod.val z)
  have hb_cast : ∀ k, 1 ≤ k → k ≤ 2 * n → b (k : ZMod (2 * n)) = a k := by
    intro k hk1 hk2
    dsimp [b]
    rw [ZMod.val_natCast]
    rcases eq_or_lt_of_le hk2 with rfl | hlt
    · simp
    · have hmod : k % (2 * n) = k := Nat.mod_eq_of_lt hlt
      have hk0 : k ≠ 0 := by omega
      simp [hmod, hk0]
  have hb_zero : b 0 = a (2 * n) := by
    have h := hb_cast (2 * n) (by omega) le_rfl
    rwa [ZMod.natCast_self] at h
  have hb_one : b 1 = a 1 := by
    have h := hb_cast 1 (by omega) (by omega)
    simpa only [Nat.cast_one] using h
  have hc_odd : ∀ i, 1 ≤ i → i ≤ n →
      b (2 * ((i - 1 : ℕ) : ZMod (2 * n)) + 1) = a (2 * i - 1) := by
    intro i hi1 hin
    have heq : 2 * ((i - 1 : ℕ) : ZMod (2 * n)) + 1 = ((2 * i - 1 : ℕ) : ZMod (2 * n)) := by
      have hnat : 2 * (i - 1) + 1 = 2 * i - 1 := by omega
      rw [← hnat]
      push_cast
      ring
    rw [heq]
    exact hb_cast _ (by omega) (by omega)
  have hc_even : ∀ i, 1 ≤ i → i ≤ n →
      b (2 * ((i - 1 : ℕ) : ZMod (2 * n)) + 2) = a (2 * i) := by
    intro i hi1 hin
    have heq : 2 * ((i - 1 : ℕ) : ZMod (2 * n)) + 2 = ((2 * i : ℕ) : ZMod (2 * n)) := by
      have hnat : 2 * (i - 1) + 2 = 2 * i := by omega
      rw [← hnat]
      push_cast
      ring
    rw [heq]
    exact hb_cast _ (by omega) (by omega)
  have hc_prev : ∀ i, 1 ≤ i → i ≤ n →
      b (2 * ((i - 1 : ℕ) : ZMod (2 * n))) = a (if i = 1 then 2 * n else 2 * i - 2) := by
    intro i hi1 hin
    by_cases hi1' : i = 1
    · simp [hi1', hb_zero]
    · have hif : (if i = 1 then 2 * n else 2 * i - 2) = 2 * (i - 1) := by
        split_ifs
        omega
      rw [hif]
      have heq : 2 * ((i - 1 : ℕ) : ZMod (2 * n)) = ((2 * (i - 1) : ℕ) : ZMod (2 * n)) := by
        push_cast
        rfl
      rw [heq]
      exact hb_cast _ (by omega) (by omega)
  have hc_next : ∀ i, 1 ≤ i → i ≤ n →
      b (2 * ((i - 1 : ℕ) : ZMod (2 * n)) + 3) = a (if i = n then 1 else 2 * i + 1) := by
    intro i hi1 hin
    by_cases hin' : i = n
    · have hif : (if i = n then 1 else 2 * i + 1) = 1 := by simp [hin']
      rw [hif]
      have hwrap : 2 * ((i - 1 : ℕ) : ZMod (2 * n)) + 3 = 1 := by
        have hnat : 2 * (i - 1) + 3 = 2 * n + 1 := by omega
        have hcast : ((2 * (i - 1) + 3 : ℕ) : ZMod (2 * n)) =
            ((2 * n + 1 : ℕ) : ZMod (2 * n)) := congrArg Nat.cast hnat
        have h2n : ((2 * n + 1 : ℕ) : ZMod (2 * n)) = 1 := by
          rw [Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
        rw [h2n] at hcast
        simpa [Nat.cast_add, Nat.cast_mul] using hcast
      rw [hwrap]
      exact hb_one
    · have hif : (if i = n then 1 else 2 * i + 1) = 2 * i + 1 := by
        split_ifs
        omega
      rw [hif]
      have heq : 2 * ((i - 1 : ℕ) : ZMod (2 * n)) + 3 = ((2 * i + 1 : ℕ) : ZMod (2 * n)) := by
        have hnat : 2 * (i - 1) + 3 = 2 * i + 1 := by omega
        rw [← hnat]
        push_cast
        ring
      rw [heq]
      exact hb_cast _ (by omega) (by omega)
  have hiff :
      ((∀ k, 1 ≤ k → k ≤ 2 * n → 0 < a k) ∧
        (∀ i, 1 ≤ i → i ≤ n →
          a (2 * i - 1) =
            1 / a (if i = 1 then 2 * n else 2 * i - 2) + 1 / a (2 * i)) ∧
        (∀ i, 1 ≤ i → i ≤ n →
          a (2 * i) =
            a (2 * i - 1) + a (if i = n then 1 else 2 * i + 1))) ↔
        IsCyclicSystemSolution n b := by
    constructor
    · rintro ⟨hpos, hodd, heven⟩
      refine ⟨?_, ?_, ?_⟩
      · intro k
        dsimp [b]
        split_ifs with hk0
        · exact hpos (2 * n) (by omega) le_rfl
        · exact hpos (ZMod.val k) (Nat.pos_of_ne_zero hk0) (ZMod.val_lt k).le
      · intro j
        have ho := hodd (j.val + 1) (by omega) j.isLt
        have hsub : j.val + 1 - 1 = (j : ℕ) := by omega
        have h1 := hc_odd (j.val + 1) (by omega) j.isLt
        have h0 := hc_prev (j.val + 1) (by omega) j.isLt
        have h2 := hc_even (j.val + 1) (by omega) j.isLt
        rw [hsub] at h1 h0 h2
        rw [h1, h0, h2]
        exact ho
      · intro j
        have he := heven (j.val + 1) (by omega) j.isLt
        have hsub : j.val + 1 - 1 = (j : ℕ) := by omega
        have h2 := hc_even (j.val + 1) (by omega) j.isLt
        have h1 := hc_odd (j.val + 1) (by omega) j.isLt
        have h3 := hc_next (j.val + 1) (by omega) j.isLt
        rw [hsub] at h2 h1 h3
        rw [h2, h1, h3]
        exact he
    · rintro ⟨hpos, hodd, heven⟩
      refine ⟨?_, ?_, ?_⟩
      · intro k hk1 hk2
        rw [← hb_cast k hk1 hk2]
        exact hpos (k : ZMod (2 * n))
      · intro i hi1 hin
        let j : Fin n := ⟨i - 1, by omega⟩
        have ho := hodd j
        change b (2 * ((i - 1 : ℕ) : ZMod (2 * n)) + 1) =
          1 / b (2 * ((i - 1 : ℕ) : ZMod (2 * n))) +
          1 / b (2 * ((i - 1 : ℕ) : ZMod (2 * n)) + 2) at ho
        rw [hc_odd i hi1 hin, hc_prev i hi1 hin, hc_even i hi1 hin] at ho
        exact ho
      · intro i hi1 hin
        let j : Fin n := ⟨i - 1, by omega⟩
        have he := heven j
        change b (2 * ((i - 1 : ℕ) : ZMod (2 * n)) + 2) =
          b (2 * ((i - 1 : ℕ) : ZMod (2 * n)) + 1) +
          b (2 * ((i - 1 : ℕ) : ZMod (2 * n)) + 3) at he
        rw [hc_even i hi1 hin, hc_odd i hi1 hin, hc_next i hi1 hin] at he
        exact he
  rw [hiff, problem6_iff hn b]
  constructor
  · intro hb i hi1 hin
    let j : Fin n := ⟨i - 1, by omega⟩
    have hj := hb j
    change b (2 * ((i - 1 : ℕ) : ZMod (2 * n)) + 1) = 1 ∧
      b (2 * ((i - 1 : ℕ) : ZMod (2 * n)) + 2) = 2 at hj
    rw [hc_odd i hi1 hin, hc_even i hi1 hin] at hj
    exact hj
  · intro ha j
    have hj := ha (j.val + 1) (by omega) j.isLt
    have hsub : j.val + 1 - 1 = (j : ℕ) := by omega
    have h1 := hc_odd (j.val + 1) (by omega) j.isLt
    have h2 := hc_even (j.val + 1) (by omega) j.isLt
    rw [hsub] at h1 h2
    rw [h1, h2]
    exact hj

/-- Explicit non-vacuity witness confirming that the alternating assignment
`1, 2, 1, 2, ...` satisfies `IsCyclicSystemSolution n` for every `n ≥ 4`. -/
theorem exists_cyclicSystemSolution {n : ℕ} (hn : 4 ≤ n) :
    ∃ a : ZMod (2 * n) → ℝ, IsCyclicSystemSolution n a := by
  have : NeZero (2 * n) := ⟨by omega⟩
  refine ⟨fun k ↦ if ZMod.val k % 2 = 1 then 1 else 2, (problem6_iff hn _).mpr fun i ↦ ?_⟩
  have hodd_cast :
      2 * ((i : ℕ) : ZMod (2 * n)) + 1 = ((2 * i.val + 1 : ℕ) : ZMod (2 * n)) := by
    push_cast
    rfl
  have hodd_val : ZMod.val (2 * ((i : ℕ) : ZMod (2 * n)) + 1) = 2 * i.val + 1 := by
    rw [hodd_cast]
    exact ZMod.val_natCast_of_lt (by omega)
  have heven_cast :
      2 * ((i : ℕ) : ZMod (2 * n)) + 2 = ((2 * (i.val + 1) : ℕ) : ZMod (2 * n)) := by
    push_cast
    ring
  have heven_mod : ZMod.val (2 * ((i : ℕ) : ZMod (2 * n)) + 2) % 2 = 0 := by
    rw [heven_cast, ZMod.val_natCast]
    have hmul : 2 * (i.val + 1) % (2 * n) = 2 * ((i.val + 1) % n) :=
      Nat.mul_mod_mul_left 2 (i.val + 1) n
    omega
  constructor
  · rw [ite_eq_left_iff.mpr]
    intro hne
    exact absurd (by omega : ZMod.val (2 * ((i : ℕ) : ZMod (2 * n)) + 1) % 2 = 1) hne
  · exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)

end Papers.arxiv_2406_11094
