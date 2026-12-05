module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bela Bajnok, "Report on the 50th Annual USA
   Mathematical Olympiad", arXiv:2406.09518 (v1), https://arxiv.org/abs/2406.09518. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Problem 5: Uniqueness of Positive Solutions to a Cyclic `2n`-Equation System

This module formalizes Problem 5 (proposed by Mohsen Jamaali) from Bela Bajnok's *Report on the
50th Annual USA Mathematical Olympiad* (`arXiv:2406.09518v1`), including both published
solutions under standard Lean axioms.

## Main Results

- `IsCyclicSystemSolution`: the cyclic system of `2 * n` equations on positive real sequences
  indexed by `ZMod (2 * n)` (via `a_{k+1} ↔ a k`).
- `canonicalAltSeq` and `isCyclicSystemSolution_canonicalAltSeq`: the canonical alternating
  solution `1, 2, 1, 2, ..., 1, 2`.
- `even_index_recurrence`: elimination of odd-indexed variables yielding
  `b i = 1 / b (i - 1) + 2 / b i + 1 / b (i + 1)` for `b i = a (2 * i.val + 1)`.
- `problem5_solution_one`: first proof of uniqueness via the HM–AM and QM–AM inequalities.
- `problem5_solution_two`: second proof of uniqueness via the minimum and maximum of `b`.
- `usamo2021_problem5`: complete equivalence `IsCyclicSystemSolution a ↔ a = canonicalAltSeq n`.
-/

@[expose] public section

namespace Papers.arxiv_2406_09518

open Finset

/-! ### Section 1: Cyclic System Definition and Canonical Solution -/

/-- A sequence `a : ZMod (2 * n) → ℝ` (representing `a_1, a_2, ..., a_{2n}` via `a_{k+1} ↔ a k`)
is a positive real solution to the cyclic `2n`-equation system if every entry is strictly positive
and the odd- and even-indexed cyclic relations hold for all `i : Fin n`. -/
def IsCyclicSystemSolution {n : ℕ} (a : ZMod (2 * n) → ℝ) : Prop :=
  (∀ k : ZMod (2 * n), 0 < a k) ∧
    (∀ i : Fin n,
      a (2 * (i.val : ZMod (2 * n))) =
        1 / a (2 * (i.val : ZMod (2 * n)) - 1) + 1 / a (2 * (i.val : ZMod (2 * n)) + 1)) ∧
    (∀ i : Fin n,
      a (2 * (i.val : ZMod (2 * n)) + 1) =
        a (2 * (i.val : ZMod (2 * n))) + a (2 * (i.val : ZMod (2 * n)) + 2))

/-- Unapplied definitional equation for `IsCyclicSystemSolution`. -/
theorem isCyclicSystemSolution_def {n : ℕ} :
    IsCyclicSystemSolution (n := n) = fun a ↦
      (∀ k : ZMod (2 * n), 0 < a k) ∧
        (∀ i : Fin n,
          a (2 * (i.val : ZMod (2 * n))) =
            1 / a (2 * (i.val : ZMod (2 * n)) - 1) +
              1 / a (2 * (i.val : ZMod (2 * n)) + 1)) ∧
        (∀ i : Fin n,
          a (2 * (i.val : ZMod (2 * n)) + 1) =
            a (2 * (i.val : ZMod (2 * n))) + a (2 * (i.val : ZMod (2 * n)) + 2)) :=
  rfl

/-- Applied characterization of `IsCyclicSystemSolution`. -/
@[simp]
theorem isCyclicSystemSolution_iff {n : ℕ} (a : ZMod (2 * n) → ℝ) :
    IsCyclicSystemSolution a ↔
      (∀ k : ZMod (2 * n), 0 < a k) ∧
        (∀ i : Fin n,
          a (2 * (i.val : ZMod (2 * n))) =
            1 / a (2 * (i.val : ZMod (2 * n)) - 1) +
              1 / a (2 * (i.val : ZMod (2 * n)) + 1)) ∧
        (∀ i : Fin n,
          a (2 * (i.val : ZMod (2 * n)) + 1) =
            a (2 * (i.val : ZMod (2 * n))) + a (2 * (i.val : ZMod (2 * n)) + 2)) :=
  Iff.rfl

/-- The canonical alternating sequence `(1, 2, 1, 2, ..., 1, 2)` indexed by `ZMod (2 * n)`. -/
def canonicalAltSeq (n : ℕ) (k : ZMod (2 * n)) : ℝ :=
  if Even k.val then 1 else 2

/-- Unapplied definitional equation for `canonicalAltSeq`. -/
theorem canonicalAltSeq_def (n : ℕ) :
    canonicalAltSeq n = fun k : ZMod (2 * n) ↦ if Even k.val then 1 else 2 :=
  rfl

/-- Pointwise evaluation of `canonicalAltSeq`. -/
@[simp]
theorem canonicalAltSeq_apply (n : ℕ) (k : ZMod (2 * n)) :
    canonicalAltSeq n k = if Even k.val then 1 else 2 :=
  rfl

/-- Every term of `canonicalAltSeq n` is strictly positive. -/
theorem canonicalAltSeq_pos {n : ℕ} (k : ZMod (2 * n)) :
    0 < canonicalAltSeq n k := by
  simp only [canonicalAltSeq_apply]
  split_ifs <;> norm_num

private lemma val_two_mul_fin {n : ℕ} (i : Fin n) :
    (2 * (i.val : ZMod (2 * n))).val = 2 * i.val := by
  rcases i with ⟨iv, hiv⟩
  have hcast : (2 * (iv : ZMod (2 * n))) = ((2 * iv : ℕ) : ZMod (2 * n)) := by
    push_cast
    ring
  rw [hcast, ZMod.val_natCast_of_lt (by omega)]

private lemma val_two_mul_fin_add_one {n : ℕ} (i : Fin n) :
    (2 * (i.val : ZMod (2 * n)) + 1).val = 2 * i.val + 1 := by
  rcases i with ⟨iv, hiv⟩
  have hcast : (2 * (iv : ZMod (2 * n)) + 1) = ((2 * iv + 1 : ℕ) : ZMod (2 * n)) := by
    push_cast
    ring
  rw [hcast, ZMod.val_natCast_of_lt (by omega)]

private lemma odd_val_two_mul_fin_sub_one {n : ℕ} (i : Fin n) :
    ¬ Even (2 * (i.val : ZMod (2 * n)) - 1).val := by
  rcases i with ⟨iv, hiv⟩
  by_cases hi : iv = 0
  · subst hi
    have h2n : ((2 * n : ℕ) : ZMod (2 * n)) = 0 := CharP.cast_eq_zero (ZMod (2 * n)) (2 * n)
    have hcast : (2 * ((0 : ℕ) : ZMod (2 * n)) - 1) =
        ((2 * n - 1 : ℕ) : ZMod (2 * n)) := by
      have h1 : 1 ≤ 2 * n := by omega
      rw [Nat.cast_sub h1, h2n]
      simp
    rw [hcast, ZMod.val_natCast_of_lt (by omega), Nat.even_iff]
    omega
  · have hcast : (2 * (iv : ZMod (2 * n)) - 1) = ((2 * iv - 1 : ℕ) : ZMod (2 * n)) := by
      have h1 : 1 ≤ 2 * iv := by omega
      rw [Nat.cast_sub h1]
      push_cast
      ring
    rw [hcast, ZMod.val_natCast_of_lt (by omega), Nat.even_iff]
    omega

private lemma even_val_two_mul_fin_add_two {n : ℕ} (i : Fin n) :
    Even (2 * (i.val : ZMod (2 * n)) + 2).val := by
  rcases i with ⟨iv, hiv⟩
  have hcast : (2 * (iv : ZMod (2 * n)) + 2) = ((2 * iv + 2 : ℕ) : ZMod (2 * n)) := by
    push_cast
    ring
  rw [hcast, ZMod.val_natCast]
  refine ⟨(iv + 1) % n, ?_⟩
  have hmul : 2 * ((iv + 1) % n) = (2 * (iv + 1)) % (2 * n) :=
    (Nat.mul_mod_mul_left 2 (iv + 1) n).symm
  have h2 : 2 * iv + 2 = 2 * (iv + 1) := by ring
  rw [h2, ← hmul]
  ring

/-- The canonical alternating sequence satisfies the cyclic `2n`-equation system. -/
theorem isCyclicSystemSolution_canonicalAltSeq {n : ℕ} (_hn : 4 ≤ n) :
    IsCyclicSystemSolution (canonicalAltSeq n) := by
  refine ⟨canonicalAltSeq_pos, fun i ↦ ?_, fun i ↦ ?_⟩
  · have he : Even (2 * (i.val : ZMod (2 * n))).val := by
      rw [val_two_mul_fin]
      exact ⟨i.val, by ring⟩
    have ho1 : ¬ Even (2 * (i.val : ZMod (2 * n)) - 1).val := odd_val_two_mul_fin_sub_one i
    have ho2 : ¬ Even (2 * (i.val : ZMod (2 * n)) + 1).val := by
      rw [val_two_mul_fin_add_one, Nat.even_iff]
      omega
    simp only [canonicalAltSeq_apply, ite_eq_left_iff.mpr (fun h ↦ absurd he h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h ho1), ite_eq_right_iff.mpr (fun h ↦ absurd h ho2)]
    norm_num
  · have ho : ¬ Even (2 * (i.val : ZMod (2 * n)) + 1).val := by
      rw [val_two_mul_fin_add_one, Nat.even_iff]
      omega
    have he1 : Even (2 * (i.val : ZMod (2 * n))).val := by
      rw [val_two_mul_fin]
      exact ⟨i.val, by ring⟩
    have he2 : Even (2 * (i.val : ZMod (2 * n)) + 2).val := even_val_two_mul_fin_add_two i
    simp only [canonicalAltSeq_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h ho),
      ite_eq_left_iff.mpr (fun h ↦ absurd he1 h), ite_eq_left_iff.mpr (fun h ↦ absurd he2 h)]
    norm_num

/-! ### Section 2: Even-Index Elimination and Recurrence (Eq. (1)) -/

/-- The subsequence `b : ZMod n → ℝ` of even-indexed terms `b_i = a_{2i}` (represented in
0-based indexing by `b i = a (2 * i.val + 1)`). -/
def evenSeq {n : ℕ} (a : ZMod (2 * n) → ℝ) (i : ZMod n) : ℝ :=
  a (2 * (i.val : ZMod (2 * n)) + 1)

/-- Unapplied definitional equation for `evenSeq`. -/
theorem evenSeq_def {n : ℕ} (a : ZMod (2 * n) → ℝ) :
    evenSeq a = fun i : ZMod n ↦ a (2 * (i.val : ZMod (2 * n)) + 1) :=
  rfl

/-- Pointwise evaluation of `evenSeq`. -/
@[simp]
theorem evenSeq_apply {n : ℕ} (a : ZMod (2 * n) → ℝ) (i : ZMod n) :
    evenSeq a i = a (2 * (i.val : ZMod (2 * n)) + 1) :=
  rfl

/-- Every term of `evenSeq a` is strictly positive for a cyclic system solution `a`. -/
theorem evenSeq_pos {n : ℕ} {a : ZMod (2 * n) → ℝ}
    (ha : IsCyclicSystemSolution a) (i : ZMod n) :
    0 < evenSeq a i :=
  ha.1 _

private lemma two_mul_val_add_one_succ {n : ℕ} [NeZero n] (i : ZMod n) :
    2 * ((i + 1).val : ZMod (2 * n)) + 1 = 2 * (i.val : ZMod (2 * n)) + 3 := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hiv := ZMod.val_lt i
  rw [ZMod.val_add, ZMod.val_one_eq_one_mod]
  by_cases h1 : n = 1
  · subst h1
    have hi : i.val = 0 := by omega
    simp only [hi, Nat.mod_self, Nat.cast_zero, mul_zero, zero_add]
    decide
  · have hmod : 1 % n = 1 := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    by_cases hlt : i.val + 1 < n
    · rw [Nat.mod_eq_of_lt hlt]
      push_cast
      ring
    · have heq : i.val + 1 = n := by omega
      rw [heq, Nat.mod_self, Nat.cast_zero, mul_zero, zero_add]
      have h2n : ((2 * n : ℕ) : ZMod (2 * n)) = 0 := CharP.cast_eq_zero (ZMod (2 * n)) (2 * n)
      have hstep : ((i.val + 1 : ℕ) : ZMod (2 * n)) = (n : ZMod (2 * n)) := congrArg Nat.cast heq
      have hcast : 2 * (i.val : ZMod (2 * n)) + 3 = ((2 * n : ℕ) : ZMod (2 * n)) + 1 := by
        calc
          2 * (i.val : ZMod (2 * n)) + 3 = 2 * ((i.val + 1 : ℕ) : ZMod (2 * n)) + 1 := by
            push_cast
            ring
          _ = 2 * (n : ZMod (2 * n)) + 1 := by rw [hstep]
          _ = ((2 * n : ℕ) : ZMod (2 * n)) + 1 := by
            push_cast
            ring
      rw [hcast, h2n, zero_add]

private lemma two_mul_val_add_one_pred {n : ℕ} [NeZero n] (i : ZMod n) :
    2 * ((i - 1).val : ZMod (2 * n)) + 1 = 2 * (i.val : ZMod (2 * n)) - 1 := by
  have h := two_mul_val_add_one_succ (i - 1)
  rw [sub_add_cancel] at h
  calc
    2 * ((i - 1).val : ZMod (2 * n)) + 1
        = (2 * ((i - 1).val : ZMod (2 * n)) + 3) - 2 := by ring
    _ = (2 * (i.val : ZMod (2 * n)) + 1) - 2 := by rw [← h]
    _ = 2 * (i.val : ZMod (2 * n)) - 1 := by ring

/-- Eliminating the odd-indexed variables yields the second-order cyclic recurrence
`b i = 1 / b (i - 1) + 2 / b i + 1 / b (i + 1)` (Eq. (1)). -/
theorem even_index_recurrence {n : ℕ} [NeZero n] {a : ZMod (2 * n) → ℝ}
    (ha : IsCyclicSystemSolution a) (i : ZMod n) :
    evenSeq a i = 1 / evenSeq a (i - 1) + 2 / evenSeq a i + 1 / evenSeq a (i + 1) := by
  obtain ⟨_, hodd, heven⟩ := ha
  let idx : Fin n := ⟨i.val, ZMod.val_lt i⟩
  let idx' : Fin n := ⟨(i + 1).val, ZMod.val_lt (i + 1)⟩
  have h1 : a (2 * (i.val : ZMod (2 * n)) + 1) =
      a (2 * (i.val : ZMod (2 * n))) + a (2 * (i.val : ZMod (2 * n)) + 2) :=
    heven idx
  have h2 : a (2 * (i.val : ZMod (2 * n))) =
      1 / a (2 * (i.val : ZMod (2 * n)) - 1) + 1 / a (2 * (i.val : ZMod (2 * n)) + 1) :=
    hodd idx
  have h3 : a (2 * ((i + 1).val : ZMod (2 * n))) =
      1 / a (2 * ((i + 1).val : ZMod (2 * n)) - 1) +
        1 / a (2 * ((i + 1).val : ZMod (2 * n)) + 1) :=
    hodd idx'
  have hs := two_mul_val_add_one_succ i
  have hp := two_mul_val_add_one_pred i
  have hidx_even : 2 * ((i + 1).val : ZMod (2 * n)) = 2 * (i.val : ZMod (2 * n)) + 2 := by
    calc
      2 * ((i + 1).val : ZMod (2 * n))
          = (2 * ((i + 1).val : ZMod (2 * n)) + 1) - 1 := by ring
      _ = (2 * (i.val : ZMod (2 * n)) + 3) - 1 := by rw [hs]
      _ = 2 * (i.val : ZMod (2 * n)) + 2 := by ring
  have hidx_odd : 2 * ((i + 1).val : ZMod (2 * n)) - 1 = 2 * (i.val : ZMod (2 * n)) + 1 := by
    calc
      2 * ((i + 1).val : ZMod (2 * n)) - 1
          = (2 * ((i + 1).val : ZMod (2 * n)) + 1) - 2 := by ring
      _ = (2 * (i.val : ZMod (2 * n)) + 3) - 2 := by rw [hs]
      _ = 2 * (i.val : ZMod (2 * n)) + 1 := by ring
  have h23 : 2 * (i.val : ZMod (2 * n)) + 2 + 1 = 2 * (i.val : ZMod (2 * n)) + 3 := by ring
  rw [hidx_odd] at h3
  rw [hidx_even, h23] at h3
  calc
    evenSeq a i = a (2 * (i.val : ZMod (2 * n)) + 1) := rfl
    _ = a (2 * (i.val : ZMod (2 * n))) + a (2 * (i.val : ZMod (2 * n)) + 2) := h1
    _ = (1 / a (2 * (i.val : ZMod (2 * n)) - 1) + 1 / a (2 * (i.val : ZMod (2 * n)) + 1)) +
          (1 / a (2 * (i.val : ZMod (2 * n)) + 1) + 1 / a (2 * (i.val : ZMod (2 * n)) + 3)) := by
          rw [h2, h3]
    _ = 1 / evenSeq a (i - 1) + 2 / evenSeq a i + 1 / evenSeq a (i + 1) := by
          simp only [evenSeq_apply, hp, hs]
          ring

/-- If every even-indexed entry equals `2`, then `a` is the canonical alternating sequence. -/
theorem eq_canonicalAltSeq_of_evenSeq_eq_two {n : ℕ} [NeZero n] {a : ZMod (2 * n) → ℝ}
    (ha : IsCyclicSystemSolution a) (hb : ∀ i : ZMod n, evenSeq a i = 2) :
    a = canonicalAltSeq n := by
  ext k
  have hklt : k.val < 2 * n := ZMod.val_lt k
  by_cases he : Even k.val
  · obtain ⟨m, hm⟩ := he
    have hmlt : m < n := by omega
    let idx : Fin n := ⟨m, hmlt⟩
    let j : ZMod n := (m : ZMod n)
    have hjval : j.val = m := ZMod.val_natCast_of_lt hmlt
    have hk_eq : k = 2 * (idx.val : ZMod (2 * n)) := by
      rw [← ZMod.natCast_zmod_val k, hm]
      simp only [idx]
      push_cast
      ring
    have hodd_k := ha.2.1 idx
    have hp : 2 * ((j - 1).val : ZMod (2 * n)) + 1 = 2 * (idx.val : ZMod (2 * n)) - 1 := by
      have h := two_mul_val_add_one_pred j
      rw [hjval] at h
      exact h
    have hcur : 2 * (j.val : ZMod (2 * n)) + 1 = 2 * (idx.val : ZMod (2 * n)) + 1 := by
      simp [idx, hjval]
    have hb1 : a (2 * (idx.val : ZMod (2 * n)) - 1) = 2 := by
      have h := hb (j - 1)
      simp only [evenSeq_apply, hp] at h
      exact h
    have hb2 : a (2 * (idx.val : ZMod (2 * n)) + 1) = 2 := by
      have h := hb j
      simp only [evenSeq_apply, hcur] at h
      exact h
    rw [hk_eq, hodd_k, hb1, hb2]
    have he' : Even (2 * (idx.val : ZMod (2 * n))).val := by
      rw [val_two_mul_fin]
      exact ⟨idx.val, by ring⟩
    simp only [canonicalAltSeq_apply, ite_eq_left_iff.mpr (fun h ↦ absurd he' h)]
    norm_num
  · have hodd_nat : k.val % 2 = 1 := Nat.not_even_iff.mp he
    let m : ℕ := k.val / 2
    have hm_eq : k.val = 2 * m + 1 := by omega
    have hmlt : m < n := by omega
    let j : ZMod n := (m : ZMod n)
    have hjval : j.val = m := ZMod.val_natCast_of_lt hmlt
    have hk_eq : k = 2 * (j.val : ZMod (2 * n)) + 1 := by
      rw [← ZMod.natCast_zmod_val k, hm_eq, hjval]
      push_cast
      ring
    have hbk : a k = 2 := by
      have h := hb j
      simp only [evenSeq_apply, ← hk_eq] at h
      exact h
    rw [hbk]
    simp only [canonicalAltSeq_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h he)]

/-! ### Section 3: First Solution via HM–AM and QM–AM Inequalities (Eqs. (2)–(5)) -/

/-- Summing Eq. (1) over `i : ZMod n` gives `∑ i, b i = ∑ i, 4 / b i` (Eq. (2)). -/
theorem sum_even_eq_four_sum_inv {n : ℕ} [NeZero n] {a : ZMod (2 * n) → ℝ}
    (ha : IsCyclicSystemSolution a) :
    ∑ i : ZMod n, evenSeq a i = ∑ i : ZMod n, 4 / evenSeq a i := by
  calc
    ∑ i : ZMod n, evenSeq a i
        = ∑ i : ZMod n, (1 / evenSeq a (i - 1) + 2 / evenSeq a i + 1 / evenSeq a (i + 1)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          exact even_index_recurrence ha i
    _ = (∑ i : ZMod n, 1 / evenSeq a (i - 1)) + (∑ i : ZMod n, 2 / evenSeq a i) +
          (∑ i : ZMod n, 1 / evenSeq a (i + 1)) := by
          simp [Finset.sum_add_distrib]
    _ = (∑ i : ZMod n, 1 / evenSeq a i) + (∑ i : ZMod n, 2 / evenSeq a i) +
          (∑ i : ZMod n, 1 / evenSeq a i) := by
          have hsub : ∑ i : ZMod n, 1 / evenSeq a (i - 1) = ∑ i : ZMod n, 1 / evenSeq a i :=
            Equiv.sum_comp (Equiv.subRight (1 : ZMod n)) fun i ↦ 1 / evenSeq a i
          have hadd : ∑ i : ZMod n, 1 / evenSeq a (i + 1) = ∑ i : ZMod n, 1 / evenSeq a i :=
            Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) fun i ↦ 1 / evenSeq a i
          rw [hsub, hadd]
    _ = ∑ i : ZMod n, 4 / evenSeq a i := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring

/-- The harmonic mean–arithmetic mean inequality `(n : ℝ) ^ 2 ≤ (∑ i, b i) * (∑ i, 1 / b i)`
(Eq. (3)). -/
theorem hm_am_evenSeq {n : ℕ} [NeZero n] {a : ZMod (2 * n) → ℝ}
    (ha : IsCyclicSystemSolution a) :
    (n : ℝ) ^ 2 ≤ (∑ i : ZMod n, evenSeq a i) * ∑ i : ZMod n, 1 / evenSeq a i := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod n))
    (fun i ↦ Real.sqrt (evenSeq a i)) (fun i ↦ 1 / Real.sqrt (evenSeq a i))
  have hprod : ∑ i : ZMod n, Real.sqrt (evenSeq a i) * (1 / Real.sqrt (evenSeq a i)) = (n : ℝ) := by
    have h1 : ∀ i ∈ (Finset.univ : Finset (ZMod n)),
        Real.sqrt (evenSeq a i) * (1 / Real.sqrt (evenSeq a i)) = 1 := by
      intro i _
      have hpos : 0 < Real.sqrt (evenSeq a i) := Real.sqrt_pos.mpr (evenSeq_pos ha i)
      exact mul_one_div_cancel hpos.ne'
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
      mul_one]
  have hsq1 : ∑ i : ZMod n, Real.sqrt (evenSeq a i) ^ 2 = ∑ i : ZMod n, evenSeq a i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact Real.sq_sqrt (evenSeq_pos ha i).le
  have hsq2 : ∑ i : ZMod n, (1 / Real.sqrt (evenSeq a i)) ^ 2 = ∑ i : ZMod n, 1 / evenSeq a i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [one_div_pow, Real.sq_sqrt (evenSeq_pos ha i).le]
  rw [hprod, hsq1, hsq2] at hcs
  exact hcs

/-- Combining Eq. (2) and the HM–AM inequality yields `2 * (n : ℝ) ≤ ∑ i, b i`. -/
theorem two_mul_le_sum_even {n : ℕ} [NeZero n] {a : ZMod (2 * n) → ℝ}
    (ha : IsCyclicSystemSolution a) :
    2 * (n : ℝ) ≤ ∑ i : ZMod n, evenSeq a i := by
  have heq := sum_even_eq_four_sum_inv ha
  have hfour : ∑ i : ZMod n, 4 / evenSeq a i = 4 * ∑ i : ZMod n, 1 / evenSeq a i := by
    simp_rw [div_eq_mul_inv, ← Finset.mul_sum]
    ring
  have hhm := hm_am_evenSeq ha
  have hsum_nonneg : 0 ≤ ∑ i : ZMod n, evenSeq a i :=
    Finset.sum_nonneg fun i _ ↦ (evenSeq_pos ha i).le
  have hn_nonneg : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hsq : (2 * (n : ℝ)) ^ 2 ≤ (∑ i : ZMod n, evenSeq a i) ^ 2 := by
    nlinarith
  nlinarith

/-- Dividing Eq. (1) by `b i` and summing over `i : ZMod n` yields
`n = ∑ i, (1 / b i + 1 / b (i + 1)) ^ 2` (Eq. (5)). -/
theorem sum_sq_recip_adj_eq_card {n : ℕ} [NeZero n] {a : ZMod (2 * n) → ℝ}
    (ha : IsCyclicSystemSolution a) :
    (n : ℝ) = ∑ i : ZMod n, (1 / evenSeq a i + 1 / evenSeq a (i + 1)) ^ 2 := by
  have hdiv : ∀ i : ZMod n,
      (1 : ℝ) = 1 / (evenSeq a (i - 1) * evenSeq a i) + 2 / evenSeq a i ^ 2 +
        1 / (evenSeq a i * evenSeq a (i + 1)) := by
    intro i
    have hbi : evenSeq a i ≠ 0 := (evenSeq_pos ha i).ne'
    have hrec := even_index_recurrence ha i
    calc
      (1 : ℝ) = evenSeq a i / evenSeq a i := (div_self hbi).symm
      _ = (1 / evenSeq a (i - 1) + 2 / evenSeq a i + 1 / evenSeq a (i + 1)) / evenSeq a i := by
            rw [← hrec]
      _ = 1 / (evenSeq a (i - 1) * evenSeq a i) + 2 / evenSeq a i ^ 2 +
            1 / (evenSeq a i * evenSeq a (i + 1)) := by
            field_simp [hbi]
  have hsum1 : (n : ℝ) = ∑ i : ZMod n,
      (1 / (evenSeq a (i - 1) * evenSeq a i) + 2 / evenSeq a i ^ 2 +
        1 / (evenSeq a i * evenSeq a (i + 1))) := by
    have hcard : (n : ℝ) = ∑ _i : ZMod n, (1 : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
    rw [hcard]
    exact Finset.sum_congr rfl fun i _ ↦ hdiv i
  have hshift : ∑ i : ZMod n, 1 / (evenSeq a (i - 1) * evenSeq a i) =
      ∑ i : ZMod n, 1 / (evenSeq a i * evenSeq a (i + 1)) := by
    have hcomp : ∑ i : ZMod n, 1 / (evenSeq a (i - 1) * evenSeq a ((i - 1) + 1)) =
        ∑ i : ZMod n, 1 / (evenSeq a i * evenSeq a (i + 1)) :=
      Equiv.sum_comp (Equiv.subRight (1 : ZMod n))
        fun i ↦ 1 / (evenSeq a i * evenSeq a (i + 1))
    simpa only [sub_add_cancel] using hcomp
  have hshift_sq : ∑ i : ZMod n, 1 / evenSeq a i ^ 2 =
      ∑ i : ZMod n, 1 / evenSeq a (i + 1) ^ 2 :=
    (Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) fun i ↦ 1 / evenSeq a i ^ 2).symm
  rw [hsum1, Finset.sum_add_distrib, Finset.sum_add_distrib, hshift]
  have hsplit : ∑ i : ZMod n, 2 / evenSeq a i ^ 2 =
      (∑ i : ZMod n, 1 / evenSeq a i ^ 2) + ∑ i : ZMod n, 1 / evenSeq a (i + 1) ^ 2 := by
    rw [← hshift_sq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsplit]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Combining Eq. (5), the QM–AM inequality, and Eq. (2) yields `∑ i, b i ≤ 2 * (n : ℝ)`. -/
theorem sum_even_le_two_mul {n : ℕ} [NeZero n] {a : ZMod (2 * n) → ℝ}
    (ha : IsCyclicSystemSolution a) :
    ∑ i : ZMod n, evenSeq a i ≤ 2 * (n : ℝ) := by
  have hqm := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (ZMod n)))
    (f := fun i ↦ 1 / evenSeq a i + 1 / evenSeq a (i + 1))
  rw [Finset.card_univ, ZMod.card, ← sum_sq_recip_adj_eq_card ha] at hqm
  have hsum_adj : ∑ i : ZMod n, (1 / evenSeq a i + 1 / evenSeq a (i + 1)) =
      (∑ i : ZMod n, evenSeq a i) / 2 := by
    rw [Finset.sum_add_distrib]
    have hadd : ∑ i : ZMod n, 1 / evenSeq a (i + 1) = ∑ i : ZMod n, 1 / evenSeq a i :=
      Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) fun i ↦ 1 / evenSeq a i
    rw [hadd, sum_even_eq_four_sum_inv ha]
    simp_rw [div_eq_mul_inv, ← Finset.mul_sum]
    ring
  rw [hsum_adj] at hqm
  have hsum_nonneg : 0 ≤ ∑ i : ZMod n, evenSeq a i :=
    Finset.sum_nonneg fun i _ ↦ (evenSeq_pos ha i).le
  have hn_nonneg : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  nlinarith

private theorem evenSeq_eq_two_of_hm_am_eq {n : ℕ} [NeZero n]
    {a : ZMod (2 * n) → ℝ} (ha : IsCyclicSystemSolution a)
    (hsum : ∑ i : ZMod n, evenSeq a i = 2 * (n : ℝ)) :
    ∀ i : ZMod n, evenSeq a i = 2 := by
  have hnonneg : ∀ i ∈ (Finset.univ : Finset (ZMod n)),
      0 ≤ (evenSeq a i - 2) ^ 2 / evenSeq a i := by
    intro i _
    exact div_nonneg (sq_nonneg _) (evenSeq_pos ha i).le
  have hzero_sum : ∑ i : ZMod n, (evenSeq a i - 2) ^ 2 / evenSeq a i = 0 := by
    have hterm : ∀ i ∈ (Finset.univ : Finset (ZMod n)),
        (evenSeq a i - 2) ^ 2 / evenSeq a i = evenSeq a i - 4 + 4 / evenSeq a i := by
      intro i _
      have hbi : evenSeq a i ≠ 0 := (evenSeq_pos ha i).ne'
      field_simp [hbi]
      ring
    rw [Finset.sum_congr rfl hterm]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, ZMod.card, nsmul_eq_mul]
    rw [← sum_even_eq_four_sum_inv ha, hsum]
    ring
  rw [Finset.sum_eq_zero_iff_of_nonneg hnonneg] at hzero_sum
  intro i
  have hi := hzero_sum i (Finset.mem_univ i)
  have hbi : evenSeq a i ≠ 0 := (evenSeq_pos ha i).ne'
  rw [div_eq_zero_iff, sq_eq_zero_iff] at hi
  rcases hi with h1 | h2
  · linarith
  · exact absurd h2 hbi

/-- **First solution** (via HM–AM and QM–AM): every positive cyclic system solution equals
`canonicalAltSeq n`. -/
theorem problem5_solution_one {n : ℕ} (hn : 4 ≤ n)
    {a : ZMod (2 * n) → ℝ} (ha : IsCyclicSystemSolution a) :
    a = canonicalAltSeq n := by
  have : NeZero n := ⟨by omega⟩
  have hge := two_mul_le_sum_even ha
  have hle := sum_even_le_two_mul ha
  have hsum : ∑ i : ZMod n, evenSeq a i = 2 * (n : ℝ) := le_antisymm hle hge
  exact eq_canonicalAltSeq_of_evenSeq_eq_two ha (evenSeq_eq_two_of_hm_am_eq ha hsum)

/-! ### Section 4: Second Solution via Extremal Minimum and Maximum -/

/-- **Second solution** (via minimum and maximum of `b_i = a_{2i}`): every positive cyclic
system solution equals `canonicalAltSeq n`. -/
theorem problem5_solution_two {n : ℕ} (hn : 4 ≤ n)
    {a : ZMod (2 * n) → ℝ} (ha : IsCyclicSystemSolution a) :
    a = canonicalAltSeq n := by
  have : NeZero n := ⟨by omega⟩
  have huniv : (Finset.univ : Finset (ZMod n)).Nonempty := Finset.univ_nonempty
  obtain ⟨j, _, hj_min⟩ := Finset.exists_min_image Finset.univ (evenSeq a) huniv
  obtain ⟨k, _, hk_max⟩ := Finset.exists_max_image Finset.univ (evenSeq a) huniv
  set m : ℝ := evenSeq a j
  set M : ℝ := evenSeq a k
  have hm_pos : 0 < m := evenSeq_pos ha j
  have hM_pos : 0 < M := evenSeq_pos ha k
  have hm_le_M : m ≤ M := hj_min k (Finset.mem_univ k)
  have hm_rec := even_index_recurrence ha j
  have hM_rec := even_index_recurrence ha k
  have hjm1 : 1 / M ≤ 1 / evenSeq a (j - 1) :=
    one_div_le_one_div_of_le (evenSeq_pos ha (j - 1)) (hk_max (j - 1) (Finset.mem_univ _))
  have hjp1 : 1 / M ≤ 1 / evenSeq a (j + 1) :=
    one_div_le_one_div_of_le (evenSeq_pos ha (j + 1)) (hk_max (j + 1) (Finset.mem_univ _))
  have hkm1 : 1 / evenSeq a (k - 1) ≤ 1 / m :=
    one_div_le_one_div_of_le hm_pos (hj_min (k - 1) (Finset.mem_univ _))
  have hkp1 : 1 / evenSeq a (k + 1) ≤ 1 / m :=
    one_div_le_one_div_of_le hm_pos (hj_min (k + 1) (Finset.mem_univ _))
  have hlower : 2 / m + 2 / M ≤ m := by
    have hsum_eq : 1 / M + 2 / m + 1 / M = 2 / m + 2 / M := by ring
    linarith [hm_rec]
  have hupper : M ≤ 2 / m + 2 / M := by
    have hsum_eq : 1 / m + 2 / M + 1 / m = 2 / m + 2 / M := by ring
    linarith [hM_rec]
  have hm_eq_M : m = M := le_antisymm hm_le_M (le_trans hupper hlower)
  have hm_eq_four_div : m = 4 / m := by
    have h4 : m = 2 / m + 2 / M := le_antisymm (hm_eq_M ▸ hupper) hlower
    rw [← hm_eq_M] at h4
    have hsum_eq : 2 / m + 2 / m = 4 / m := by ring
    linarith
  have hm_sq : m ^ 2 = 4 := by
    have hmul : m * m = 4 := by
      calc
        m * m = m * (4 / m) := by nth_rw 2 [hm_eq_four_div]
        _ = 4 := mul_div_cancel₀ 4 hm_pos.ne'
    linarith [sq m]
  have hm_eq_two : m = 2 := by
    nlinarith
  have hM_eq_two : M = 2 := by
    linarith
  have hb_two : ∀ i : ZMod n, evenSeq a i = 2 := by
    intro i
    have hlo : m ≤ evenSeq a i := hj_min i (Finset.mem_univ i)
    have hhi : evenSeq a i ≤ M := hk_max i (Finset.mem_univ i)
    linarith
  exact eq_canonicalAltSeq_of_evenSeq_eq_two ha hb_two

/-! ### Section 5: Main Characterization -/

/-- **Main Theorem (Problem 5, 50th USA Mathematical Olympiad)**: for `n ≥ 4`, the unique
positive real solution to the cyclic `2n`-equation system is the alternating sequence
`1, 2, 1, 2, ..., 1, 2`. -/
theorem usamo2021_problem5 {n : ℕ} (hn : 4 ≤ n)
    (a : ZMod (2 * n) → ℝ) :
    IsCyclicSystemSolution a ↔ a = canonicalAltSeq n :=
  ⟨problem5_solution_one hn, fun h ↦ h ▸ isCyclicSystemSolution_canonicalAltSeq hn⟩

end Papers.arxiv_2406_09518
