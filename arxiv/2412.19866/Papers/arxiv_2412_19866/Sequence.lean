module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Glenn Bruda, "Asymptotic expansions for the
   reciprocal Hardy-Littlewood logarithmic integrals", arXiv:2412.19866,
   https://arxiv.org/abs/2412.19866. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
public import PaperLib.Combinatorics.Enumerative.IndecomposablePerm

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Indecomposable Permutations, the Recurrence `a_n^(k)`, and Comtet's Formula

This module formalizes the combinatorial and formal-power-series results of Glenn Bruda,
*Asymptotic expansions for the reciprocal Hardy-Littlewood logarithmic integrals*
(`arXiv:2412.19866`):

- Section 1 (`main.tex:123-137`): indecomposable permutations `IsIndecomposable` (reusing
  `Combinatorics.indecomposablePerms` from `PaperLib.Combinatorics.Enumerative.IndecomposablePerm`),
  their enumeration `indecomposablePermCount` ($\mathcal{I}_n$), small concrete examples, the
  prefix-decomposition identity $\sum_{i=1}^n \mathcal{I}_i (n - i)! = n!$, and Comtet's generating
  function identity $1 - (\sum_{n \ge 0} n! x^n)^{-1} = \sum_{n \ge 1} \mathcal{I}_n x^n$.
- Section 2, Definition 2.1 (`main.tex:198-205`) & Table 1 (`main.tex:207-225`): the integer
  recurrence sequence `seqA k n` ($a_n^{(k)}$, formulated using Mathlib's `Nat.ascFactorial`),
  its defining identity, uniqueness, identification $a_n^{(1)} = \mathcal{I}_{n+1}$, and
  verification of Table 1 values for $k \in \{2, 3, 4\}$.
- Section 2, Proposition 2.2 (`main.tex:227-267`): generalization of Comtet's formula to
  $1 - (k - 1)! (\sum_{n \ge 0} (n + k - 1)! x^n)^{-1} = k x + \sum_{n \ge 1} a_n^{(k)} x^{n+1}$
  in `PowerSeries ℚ`, together with the equivalent integral product identity in `PowerSeries ℤ`
  and the observation that $\sum_{n \ge 0} (n + k - 1)! x^n$ is not a unit in `PowerSeries ℤ`
  for $k \ge 3$.
-/

public section

open Finset PowerSeries

namespace Papers.arxiv_2412_19866

/-! ### Section 1: Indecomposable Permutations and Comtet's Formula -/

/-- A permutation `σ : Equiv.Perm (Fin n)` is *indecomposable* (also called *connected* or
*irreducible*) if `n > 0` and no proper prefix `{0, ..., k - 1}` (`0 < k < n`) is mapped into
itself by `σ` (Section 1, `main.tex:123-125`). Reuses `Combinatorics.indecomposablePerms` from
`PaperLib.Combinatorics.Enumerative.IndecomposablePerm`. -/
abbrev IsIndecomposable {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  σ ∈ Combinatorics.indecomposablePerms n

/-- Explicit prefix-closure characterization of `IsIndecomposable` matching `main.tex:123-125`. -/
theorem isIndecomposable_iff {n : ℕ} {σ : Equiv.Perm (Fin n)} :
    IsIndecomposable σ ↔
      0 < n ∧ ∀ k : ℕ, 0 < k → k < n → ¬ (∀ i : Fin n, i.val < k → (σ i).val < k) := by
  rw [IsIndecomposable, Combinatorics.mem_indecomposablePerms,
    Equiv.Perm.isIrreduciblePerm_iff_forall_le]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h k hk0 hkn hclosed
    have hle := h ⟨k - 1, by omega⟩ fun x hx ↦ by
      have hxlt : x.val < k := by
        have : x.val ≤ k - 1 := Fin.le_iff_val_le_val.mp hx
        omega
      exact Fin.le_iff_val_le_val.mpr (by dsimp only; have := hclosed x hxlt; omega)
    dsimp only at hle
    omega
  · intro h k hclosed
    by_contra hne
    have hk1_lt : k.val + 1 < n := lt_of_le_of_ne k.isLt hne
    apply h (k.val + 1) (Nat.succ_pos _) hk1_lt
    intro i hi
    have hle : i ≤ k := Fin.le_iff_val_le_val.mpr (by omega)
    have hσle : (σ i).val ≤ k.val := Fin.le_iff_val_le_val.mp (hclosed i hle)
    omega

/-- Mapping `{0, ..., k - 1}` into itself is equivalent to mapping it onto itself for a
permutation of `Fin n`, matching the restriction-is-a-permutation phrasing of `main.tex:123-125`. -/
theorem prefix_closed_iff_image_eq {n k : ℕ} (σ : Equiv.Perm (Fin n)) :
    (∀ i : Fin n, i.val < k → (σ i).val < k) ↔
      (Finset.univ.filter fun i : Fin n ↦ i.val < k).image σ =
        Finset.univ.filter fun i : Fin n ↦ i.val < k := by
  constructor
  · intro h
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact h x hx
    · rw [Finset.card_image_of_injective _ σ.injective]
  · intro h i hi
    have hmem : σ i ∈ (Finset.univ.filter fun j : Fin n ↦ j.val < k).image σ :=
      Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩, rfl⟩
    rw [h] at hmem
    exact (Finset.mem_filter.mp hmem).2

/-- The number $\mathcal{I}_n$ of indecomposable permutations of length `n`
(Section 1, `main.tex:125, 135`). Equals `(Combinatorics.indecomposablePerms n).card`, with
`indecomposablePermCount 0 = 0`. -/
abbrev indecomposablePermCount (n : ℕ) : ℕ :=
  (Combinatorics.indecomposablePerms n).card

/-- There are no indecomposable permutations of length `0`. -/
@[simp]
theorem indecomposablePermCount_zero : indecomposablePermCount 0 = 0 := by
  simp [indecomposablePermCount, Combinatorics.indecomposablePerms_zero]

/-- Concrete example from `main.tex:125`: the permutation `321` (`0 ↦ 2, 1 ↦ 1, 2 ↦ 0`) is
indecomposable. -/
theorem isIndecomposable_rev_three :
    IsIndecomposable (Equiv.swap (0 : Fin 3) (2 : Fin 3)) := by
  rw [isIndecomposable_iff]
  refine ⟨by omega, fun k hk0 hkn hclosed ↦ ?_⟩
  have h0 := hclosed 0 hk0
  simp only [Equiv.swap_apply_left] at h0
  omega

/-- Concrete example from `main.tex:125`: the identity permutation `123` is not indecomposable. -/
theorem not_isIndecomposable_id_three :
    ¬ IsIndecomposable (1 : Equiv.Perm (Fin 3)) := by
  rw [isIndecomposable_iff]
  intro ⟨_, h⟩
  exact h 1 (by omega) (by omega) fun i hi ↦ hi

/-- Prefix decomposition identity for indecomposable permutations (Comtet 1972; Section 1,
`main.tex:133-137`): for every `n ≥ 1`,
`∑ k ∈ Icc 1 n, indecomposablePermCount k * (n - k)! = n!`. -/
theorem sum_indecomposablePermCount_mul_factorial {n : ℕ} (hn : 0 < n) :
    ∑ k ∈ Finset.Icc 1 n, indecomposablePermCount k * (n - k).factorial = n.factorial :=
  Combinatorics.sum_card_indecomposablePerms_mul_factorial hn

/-- Concrete small value $\mathcal{I}_1 = 1$ (Section 1, `main.tex:125`). -/
theorem indecomposablePermCount_one : indecomposablePermCount 1 = 1 := by
  simp [indecomposablePermCount, Combinatorics.indecomposablePerms_one]

/-- Concrete small value $\mathcal{I}_2 = 1$ (Section 1, `main.tex:125`). -/
theorem indecomposablePermCount_two : indecomposablePermCount 2 = 1 := by
  have h := sum_indecomposablePermCount_mul_factorial (n := 2) (by omega)
  have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  rw [hIcc] at h
  simp only [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), indecomposablePermCount_one] at h
  norm_num [Nat.factorial] at h
  omega

/-- Concrete small value $\mathcal{I}_3 = 3$ (the three indecomposable permutations of length 3
are `231`, `312`, `321`; `main.tex:125`). -/
theorem indecomposablePermCount_three : indecomposablePermCount 3 = 3 := by
  have h := sum_indecomposablePermCount_mul_factorial (n := 3) (by omega)
  have hIcc : Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide
  rw [hIcc] at h
  simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
    Finset.sum_pair (by decide : (2 : ℕ) ≠ 3), indecomposablePermCount_one,
    indecomposablePermCount_two] at h
  norm_num [Nat.factorial] at h
  omega

/-- Concrete small value $\mathcal{I}_4 = 13$ (Section 1, `main.tex:125`). -/
theorem indecomposablePermCount_four : indecomposablePermCount 4 = 13 := by
  have h := sum_indecomposablePermCount_mul_factorial (n := 4) (by omega)
  have hIcc : Finset.Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) := by decide
  rw [hIcc] at h
  simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4} : Finset ℕ)),
    Finset.sum_pair (by decide : (3 : ℕ) ≠ 4), indecomposablePermCount_one,
    indecomposablePermCount_two, indecomposablePermCount_three] at h
  norm_num [Nat.factorial] at h
  omega

/-! ### Section 2: Definition 2.1 (`seqA`) and Proposition 2.2 (Comtet Generalization) -/

/-- The sequence $a_n^{(k)}$ from Definition 2.1 (`main.tex:198-204`), defined for `k ≥ 1` by
$a_0^{(k)} = 1$ and the divided recurrence
$a_n^{(k)} = k^{\overline{n+1}} - k \cdot k^{\overline{n}} -
\sum_{m=0}^{n-2} k^{\overline{n - 1 - m}} a_{m+1}^{(k)}$,
using Mathlib's `Nat.ascFactorial`. -/
def seqA (k : ℕ) : ℕ → ℤ
  | 0 => 1
  | n + 1 =>
    (k.ascFactorial (n + 2) : ℤ) - (k : ℤ) * (k.ascFactorial (n + 1) : ℤ) -
      ∑ m : Fin n, (k.ascFactorial (n - m.val) : ℤ) * seqA k (m.val + 1)

/-- Base value $a_0^{(k)} = 1$ (Definition 2.1, `main.tex:203`). -/
@[simp]
theorem seqA_zero (k : ℕ) : seqA k 0 = 1 := by
  rw [seqA]

/-- Exact divided recurrence for `seqA k n` (`n ≥ 1`). -/
theorem seqA_succ (k n : ℕ) :
    seqA k (n + 1) =
      (k.ascFactorial (n + 2) : ℤ) - (k : ℤ) * (k.ascFactorial (n + 1) : ℤ) -
        ∑ m ∈ Finset.range n, (k.ascFactorial (n - m) : ℤ) * seqA k (m + 1) := by
  rw [seqA]
  congr 1
  exact Fin.sum_univ_eq_sum_range (fun m ↦ (k.ascFactorial (n - m) : ℤ) * seqA k (m + 1)) n

/-- Literal recurrence of Definition 2.1 (`main.tex:198-204`): for all `k ≥ 1` and `n ≥ 1`,
`(k - 1)! * a_n^(k) = (n + k)! - k * (n + k - 1)! - ∑_{m=0}^{n-2} (n - m + k - 2)! * a_{m+1}^(k)`.
-/
theorem factorial_mul_seqA_eq {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    ((k - 1).factorial : ℤ) * seqA k n =
      ((n + k).factorial : ℤ) - (k : ℤ) * ((n + k - 1).factorial : ℤ) -
        ∑ m ∈ Finset.range (n - 1), ((n - m + k - 2).factorial : ℤ) * seqA k (m + 1) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  rw [seqA_succ, mul_sub, mul_sub, Finset.mul_sum]
  have h1 :
      ((k - 1).factorial : ℤ) * (k.ascFactorial (r + 2) : ℤ) = ((r + 1 + k).factorial : ℤ) := by
    exact_mod_cast (by
      have := Nat.factorial_mul_ascFactorial' k (r + 2) hk
      have heq : k + (r + 2) - 1 = r + 1 + k := by omega
      rwa [heq] at this)
  have h2 : ((k - 1).factorial : ℤ) * ((k : ℤ) * (k.ascFactorial (r + 1) : ℤ)) =
      (k : ℤ) * ((r + 1 + k - 1).factorial : ℤ) := by
    rw [mul_left_comm]
    congr 1
    exact_mod_cast (by
      have := Nat.factorial_mul_ascFactorial' k (r + 1) hk
      have heq : k + (r + 1) - 1 = r + 1 + k - 1 := by omega
      rwa [heq] at this)
  rw [h1, h2]
  congr 1
  have hsub : r + 1 - 1 = r := Nat.add_sub_cancel r 1
  rw [hsub]
  apply Finset.sum_congr rfl
  intro m hm
  have hmr : m < r := Finset.mem_range.mp hm
  rw [← mul_assoc]
  congr 1
  exact_mod_cast (by
    have := Nat.factorial_mul_ascFactorial' k (r - m) hk
    have heq : k + (r - m) - 1 = r + 1 - m + k - 2 := by omega
    rwa [heq] at this)

/-- Uniqueness of the sequence defined by Definition 2.1 (`main.tex:198-204`). -/
theorem seqA_unique {k : ℕ} (hk : 1 ≤ k) {b : ℕ → ℤ} (hb0 : b 0 = 1)
    (hbrec : ∀ n : ℕ, 1 ≤ n →
      ((k - 1).factorial : ℤ) * b n =
        ((n + k).factorial : ℤ) - (k : ℤ) * ((n + k - 1).factorial : ℤ) -
          ∑ m ∈ Finset.range (n - 1), ((n - m + k - 2).factorial : ℤ) * b (m + 1)) :
    ∀ n : ℕ, b n = seqA k n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [hb0, seqA_zero]
    | succ r =>
      have hfac_ne : (((k - 1).factorial : ℤ)) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      apply mul_left_cancel₀ hfac_ne
      rw [hbrec (r + 1) (Nat.succ_pos r), factorial_mul_seqA_eq hk (Nat.succ_pos r)]
      congr 1
      apply Finset.sum_congr rfl
      intro m hm
      have hmr : m < r := by simpa using Finset.mem_range.mp hm
      rw [ih (m + 1) (by omega)]

/-- First value $a_1^{(k)} = k$. -/
theorem seqA_one (k : ℕ) : seqA k 1 = k := by
  rw [seqA_succ]
  simp only [Finset.range_zero, Finset.sum_empty, sub_zero, Nat.ascFactorial_succ,
    Nat.ascFactorial_zero, mul_one, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  ring

/-! #### Table 1 verification (`main.tex:207-225`) -/

private lemma range_ten_map {α : Type*} (f : ℕ → α) :
    (List.range 10).map f = [f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8, f 9] := rfl

/-- Verification of Table 1 (`main.tex:216`): first ten terms of $a_n^{(2)}$ (OEIS A111537). -/
theorem table1_k2 :
    (List.range 10).map (seqA 2) =
      [1, 2, 8, 44, 296, 2312, 20384, 199376, 2138336, 24936416] := by
  have h0 : seqA 2 0 = 1 := seqA_zero 2
  have h1 : seqA 2 1 = 2 := by rw [seqA_one]; norm_num
  have h2 : seqA 2 2 = 8 := by
    rw [seqA_succ]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.ascFactorial, h1]
    norm_num
  have h3 : seqA 2 3 = 44 := by
    rw [seqA_succ]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.ascFactorial, h1, h2]
    norm_num
  have h4 : seqA 2 4 = 296 := by
    rw [seqA_succ]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.ascFactorial, h1, h2, h3]
    norm_num
  have h5 : seqA 2 5 = 2312 := by
    rw [seqA_succ]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.ascFactorial, h1, h2, h3, h4]
    norm_num
  have h6 : seqA 2 6 = 20384 := by
    rw [seqA_succ]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.ascFactorial, h1, h2, h3, h4, h5]
    norm_num
  have h7 : seqA 2 7 = 199376 := by
    rw [seqA_succ]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.ascFactorial, h1, h2, h3, h4, h5,
      h6]
    norm_num
  have h8 : seqA 2 8 = 2138336 := by
    rw [seqA_succ]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.ascFactorial, h1, h2, h3, h4, h5,
      h6, h7]
    norm_num
  have h9 : seqA 2 9 = 24936416 := by
    rw [seqA_succ]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.ascFactorial, h1, h2, h3, h4, h5,
      h6, h7, h8]
    norm_num
  rw [range_ten_map, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]

/-- Verification of Table 1 (`main.tex:218`): first ten terms of $a_n^{(3)}$ (OEIS A111546). -/
theorem table1_k3 :
    (List.range 10).map (seqA 3) =
      [1, 3, 15, 99, 783, 7083, 71415, 789939, 9485343, 122721723] := by
  have h0 : seqA 3 0 = 1 := seqA_zero 3
  have h1 : seqA 3 1 = 3 := by rw [seqA_one]; norm_num
  have h2 : seqA 3 2 = 15 := by
    rw [seqA_succ]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.ascFactorial, h1]
    norm_num
  have h3 : seqA 3 3 = 99 := by
    rw [seqA_succ]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.ascFactorial, h1, h2]
    norm_num
  have h4 : seqA 3 4 = 783 := by
    rw [seqA_succ]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.ascFactorial, h1, h2, h3]
    norm_num
  have h5 : seqA 3 5 = 7083 := by
    rw [seqA_succ]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.ascFactorial, h1, h2, h3, h4]
    norm_num
  have h6 : seqA 3 6 = 71415 := by
    rw [seqA_succ]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.ascFactorial, h1, h2, h3, h4, h5]
    norm_num
  have h7 : seqA 3 7 = 789939 := by
    rw [seqA_succ]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.ascFactorial, h1, h2, h3, h4, h5,
      h6]
    norm_num
  have h8 : seqA 3 8 = 9485343 := by
    rw [seqA_succ]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.ascFactorial, h1, h2, h3, h4, h5,
      h6, h7]
    norm_num
  have h9 : seqA 3 9 = 122721723 := by
    rw [seqA_succ]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.ascFactorial, h1, h2, h3, h4, h5,
      h6, h7, h8]
    norm_num
  rw [range_ten_map, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]

/-- Verification of Table 1 (`main.tex:220`): first ten terms of $a_n^{(4)}$ (OEIS A111556). -/
theorem table1_k4 :
    (List.range 10).map (seqA 4) =
      [1, 4, 24, 184, 1664, 17024, 192384, 2366144, 31362304, 444907264] := by
  have h0 : seqA 4 0 = 1 := seqA_zero 4
  have h1 : seqA 4 1 = 4 := by rw [seqA_one]; norm_num
  have h2 : seqA 4 2 = 24 := by
    rw [seqA_succ]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.ascFactorial, h1]
    norm_num
  have h3 : seqA 4 3 = 184 := by
    rw [seqA_succ]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.ascFactorial, h1, h2]
    norm_num
  have h4 : seqA 4 4 = 1664 := by
    rw [seqA_succ]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.ascFactorial, h1, h2, h3]
    norm_num
  have h5 : seqA 4 5 = 17024 := by
    rw [seqA_succ]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.ascFactorial, h1, h2, h3, h4]
    norm_num
  have h6 : seqA 4 6 = 192384 := by
    rw [seqA_succ]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.ascFactorial, h1, h2, h3, h4, h5]
    norm_num
  have h7 : seqA 4 7 = 2366144 := by
    rw [seqA_succ]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.ascFactorial, h1, h2, h3, h4, h5,
      h6]
    norm_num
  have h8 : seqA 4 8 = 31362304 := by
    rw [seqA_succ]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.ascFactorial, h1, h2, h3, h4, h5,
      h6, h7]
    norm_num
  have h9 : seqA 4 9 = 444907264 := by
    rw [seqA_succ]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.ascFactorial, h1, h2, h3, h4, h5,
      h6, h7, h8]
    norm_num
  rw [range_ten_map, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]

/-! #### Formal power series and Proposition 2.2 (`comtet_generalization`) -/

/-- The formal power series $A_m(x) = \sum_{n \ge 0} (n + m)! x^n$ over a semiring `R`
(Proposition 2.2, `main.tex:230, 236`). -/
noncomputable def factSeries (R : Type*) [Semiring R] (m : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ ((n + m).factorial : R)

/-- Coefficient formula for `factSeries`. -/
@[simp]
theorem coeff_factSeries (R : Type*) [Semiring R] (m n : ℕ) :
    PowerSeries.coeff n (factSeries R m) = ((n + m).factorial : R) :=
  PowerSeries.coeff_mk n _

/-- Constant coefficient of `factSeries R m` is `m!`. -/
@[simp]
theorem constantCoeff_factSeries (R : Type*) [Semiring R] (m : ℕ) :
    PowerSeries.constantCoeff (factSeries R m) = (m.factorial : R) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_factSeries, zero_add]

/-- The formal power series $I_k(x) = k x + \sum_{n \ge 1} a_n^{(k)} x^{n+1}$ over a ring `R`
(Proposition 2.2, `main.tex:230, 236`). -/
noncomputable def genSeriesA (R : Type*) [Ring R] (k : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦
    match n with
    | 0 => 0
    | 1 => (k : R)
    | m + 2 => (seqA k (m + 1) : R)

/-- Coefficient formula for `genSeriesA`. -/
@[simp]
theorem coeff_genSeriesA_zero (R : Type*) [Ring R] (k : ℕ) :
    PowerSeries.coeff 0 (genSeriesA R k) = 0 := by
  simp [genSeriesA]

/-- Linear coefficient of `genSeriesA R k` is `k`. -/
@[simp]
theorem coeff_genSeriesA_one (R : Type*) [Ring R] (k : ℕ) :
    PowerSeries.coeff 1 (genSeriesA R k) = (k : R) := by
  simp [genSeriesA]

/-- Higher coefficients of `genSeriesA R k` are `a_{m+1}^(k)`. -/
@[simp]
theorem coeff_genSeriesA_add_two (R : Type*) [Ring R] (k m : ℕ) :
    PowerSeries.coeff (m + 2) (genSeriesA R k) = (seqA k (m + 1) : R) := by
  simp [genSeriesA]

/-- The normalized rising-factorial series $\sum_{n \ge 0} k^{\overline{n}} x^n$ over `R`. -/
noncomputable def ascFactSeries (R : Type*) [Semiring R] (k : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (k.ascFactorial n : R)

@[simp]
theorem coeff_ascFactSeries (R : Type*) [Semiring R] (k n : ℕ) :
    PowerSeries.coeff n (ascFactSeries R k) = (k.ascFactorial n : R) :=
  PowerSeries.coeff_mk n _

/-- Key coefficient identity: `(1 - I_k(x)) * ascFactSeries R k = 1` over any commutative ring `R`.
-/
theorem one_sub_genSeriesA_mul_ascFactSeries (R : Type*) [CommRing R] (k : ℕ) :
    (1 - genSeriesA R k) * ascFactSeries R k = 1 := by
  ext n
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ PowerSeries.coeff i (1 - genSeriesA R k) * PowerSeries.coeff j (ascFactSeries R k))]
  cases n with
  | zero =>
    simp [PowerSeries.coeff_one]
  | succ r =>
    cases r with
    | zero =>
      simp [Finset.sum_range_succ, PowerSeries.coeff_one, Nat.ascFactorial]
    | succ m =>
      rw [PowerSeries.coeff_one, ite_eq_right (by omega)]
      have hsplit :
          ∑ i ∈ Finset.range (m + 3),
              PowerSeries.coeff i (1 - genSeriesA R k) *
                PowerSeries.coeff (m + 2 - i) (ascFactSeries R k) =
            PowerSeries.coeff 0 (1 - genSeriesA R k) * (k.ascFactorial (m + 2) : R) +
            PowerSeries.coeff 1 (1 - genSeriesA R k) * (k.ascFactorial (m + 1) : R) +
            ∑ j ∈ Finset.range (m + 1),
              PowerSeries.coeff (j + 2) (1 - genSeriesA R k) * (k.ascFactorial (m - j) : R) := by
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        simp only [Nat.sub_zero, coeff_ascFactSeries]
        have hsub : ∀ j : ℕ, m + 2 - (j + 2) = m - j := fun j ↦ by omega
        have h21 : m + 2 - 1 = m + 1 := by omega
        simp_rw [hsub, h21]
        ring
      rw [hsplit]
      have hc0 : PowerSeries.coeff 0 (1 - genSeriesA R k) = 1 := by
        simp [map_sub, PowerSeries.coeff_one]
      have hc1 : PowerSeries.coeff 1 (1 - genSeriesA R k) = -(k : R) := by
        simp [map_sub, PowerSeries.coeff_one]
      have hcj : ∀ j : ℕ, PowerSeries.coeff (j + 2) (1 - genSeriesA R k) =
          -(seqA k (j + 1) : R) := by
        intro j
        simp [map_sub, PowerSeries.coeff_one]
      rw [hc0, hc1]
      simp_rw [hcj]
      rw [Finset.sum_range_succ]
      simp only [Nat.sub_self, Nat.ascFactorial_zero, Nat.cast_one, mul_one, one_mul, neg_mul]
      have hrec : (seqA k (m + 1) : R) =
          (k.ascFactorial (m + 2) : R) - (k : R) * (k.ascFactorial (m + 1) : R) -
            ∑ j ∈ Finset.range m, (k.ascFactorial (m - j) : R) * (seqA k (j + 1) : R) := by
        have h := congrArg (Int.cast (R := R)) (seqA_succ k m)
        simpa [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_sum] using h
      rw [hrec]
      have hsum_neg :
          (∑ x ∈ Finset.range m, -((seqA k (x + 1) : R) * (k.ascFactorial (m - x) : R))) =
            -(∑ x ∈ Finset.range m, (k.ascFactorial (m - x) : R) * (seqA k (x + 1) : R)) := by
        rw [Finset.sum_neg_distrib]
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        ring
      rw [hsum_neg]
      ring

/-- Integral product form of Proposition 2.2 (`main.tex:227-233`) over `ℤ⟦X⟧` (and any commutative
ring `R`): `(1 - I_k(x)) * A_{k-1}(x) = (k - 1)!` for all `k ≥ 1`. -/
theorem comtet_generalization_mul (R : Type*) [CommRing R] {k : ℕ} (hk : 1 ≤ k) :
    (1 - genSeriesA R k) * factSeries R (k - 1) = PowerSeries.C ((k - 1).factorial : R) := by
  have hfact : factSeries R (k - 1) =
      PowerSeries.C ((k - 1).factorial : R) * ascFactSeries R k := by
    ext n
    simp only [coeff_factSeries, PowerSeries.coeff_C_mul, coeff_ascFactSeries]
    have hkn : n + (k - 1) = k + n - 1 := by omega
    rw [hkn, ← Nat.factorial_mul_ascFactorial' k n hk, Nat.cast_mul]
  rw [hfact, ← mul_assoc, mul_comm (1 - genSeriesA R k), mul_assoc,
    one_sub_genSeriesA_mul_ascFactSeries, mul_one]

/-- **Proposition 2.2** (`main.tex:227-233`): for every `k ≥ 1`, as formal power series over `ℚ`,
`1 - (k - 1)! * (∑_{n ≥ 0} (n + k - 1)! x^n)⁻¹ = k x + ∑_{n ≥ 1} a_n^(k) x^{n+1}`. -/
theorem comtet_generalization {k : ℕ} (hk : 1 ≤ k) :
    (1 : ℚ⟦X⟧) - PowerSeries.C ((k - 1).factorial : ℚ) * (factSeries ℚ (k - 1))⁻¹ =
      genSeriesA ℚ k := by
  have hconst : PowerSeries.constantCoeff (factSeries ℚ (k - 1)) ≠ 0 := by
    rw [constantCoeff_factSeries]
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hmul : (1 - genSeriesA ℚ k) * factSeries ℚ (k - 1) =
      PowerSeries.C ((k - 1).factorial : ℚ) :=
    comtet_generalization_mul ℚ hk
  have hdiv : (1 - genSeriesA ℚ k) =
      PowerSeries.C ((k - 1).factorial : ℚ) * (factSeries ℚ (k - 1))⁻¹ :=
    (PowerSeries.eq_mul_inv_iff_mul_eq hconst).mpr hmul
  rw [← hdiv]
  ring

/-- Over `ℤ⟦X⟧`, the series `∑_{n ≥ 0} (n + k - 1)! x^n` is not a unit for `k ≥ 3` because its
constant term `(k - 1)! ≥ 2` is not a unit in `ℤ` (clarifying `main.tex:127` vs `main.tex:230`). -/
theorem not_isUnit_factSeries_int {k : ℕ} (hk : 3 ≤ k) :
    ¬ IsUnit (factSeries ℤ (k - 1)) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_factSeries, Int.isUnit_iff]
  have h2 : 2 ≤ (k - 1).factorial := by
    have : 2 ≤ k - 1 := by omega
    calc 2 = (2 : ℕ).factorial := rfl
      _ ≤ (k - 1).factorial := Nat.factorial_le this
  omega

/-- The generating function $\sum_{n \ge 1} \mathcal{I}_n x^n$ of indecomposable permutations
(Section 1, `main.tex:135`). -/
noncomputable def indecompSeries (R : Type*) [Semiring R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (indecomposablePermCount n : R)

@[simp]
theorem coeff_indecompSeries (R : Type*) [Semiring R] (n : ℕ) :
    PowerSeries.coeff n (indecompSeries R) = (indecomposablePermCount n : R) :=
  PowerSeries.coeff_mk n _

/-- Product form of Comtet's identity (Section 1, `main.tex:133-137`) over any commutative ring `R`:
`(1 - ∑_{n ≥ 1} I_n x^n) * (∑_{n ≥ 0} n! x^n) = 1`. -/
theorem one_sub_indecompSeries_mul_factSeries (R : Type*) [CommRing R] :
    (1 - indecompSeries R) * factSeries R 0 = 1 := by
  ext n
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ PowerSeries.coeff i (1 - indecompSeries R) * PowerSeries.coeff j (factSeries R 0))]
  cases n with
  | zero =>
    simp [PowerSeries.coeff_one]
  | succ m =>
    rw [PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero m), Finset.sum_range_succ']
    have hc0 : PowerSeries.coeff 0 (1 - indecompSeries R) = 1 := by
      simp [map_sub, PowerSeries.coeff_one]
    rw [hc0, one_mul, coeff_factSeries, Nat.sub_zero, add_zero]
    have hci : ∀ i : ℕ, PowerSeries.coeff (i + 1) (1 - indecompSeries R) =
        -(indecomposablePermCount (i + 1) : R) := by
      intro i
      simp [map_sub, PowerSeries.coeff_one]
    simp_rw [hci, coeff_factSeries, add_zero, neg_mul]
    rw [Finset.sum_neg_distrib]
    have hsum :
        (∑ i ∈ Finset.range (m + 1),
          (indecomposablePermCount (i + 1) : R) * ((m + 1 - (i + 1)).factorial : R)) =
          ((m + 1).factorial : R) := by
      have hnat := sum_indecomposablePermCount_mul_factorial (Nat.succ_pos m)
      have hshift :
          ∑ k ∈ Finset.Icc 1 (m + 1), indecomposablePermCount k * (m + 1 - k).factorial =
            ∑ i ∈ Finset.range (m + 1),
              indecomposablePermCount (i + 1) * (m + 1 - (i + 1)).factorial := by
        have hIcc : Finset.Icc 1 (m + 1) = Finset.Ico 1 (m + 2) := by
          ext x
          simp only [Finset.mem_Icc, Finset.mem_Ico]
          omega
        rw [hIcc, Finset.sum_Ico_eq_sum_range]
        have hlen : m + 2 - 1 = m + 1 := by omega
        rw [hlen]
        apply Finset.sum_congr rfl
        intro i _
        have heq : 1 + i = i + 1 := by omega
        rw [heq]
      rw [hshift] at hnat
      have hcast := congrArg (Nat.cast (R := R)) hnat
      simpa only [Nat.cast_sum, Nat.cast_mul] using hcast
    rw [hsum]
    ring

/-- Comtet's generating function formula (Section 1, `main.tex:133-137`) in `ℚ⟦X⟧`:
`1 - (∑_{n ≥ 0} n! x^n)⁻¹ = ∑_{n ≥ 1} I_n x^n`. -/
theorem comtet_formula :
    (1 : ℚ⟦X⟧) - (factSeries ℚ 0)⁻¹ = indecompSeries ℚ := by
  have hconst : PowerSeries.constantCoeff (factSeries ℚ 0) ≠ 0 := by
    simp
  have hinv : (1 - indecompSeries ℚ) = (factSeries ℚ 0)⁻¹ :=
    (PowerSeries.eq_inv_iff_mul_eq_one hconst).mpr (one_sub_indecompSeries_mul_factSeries ℚ)
  rw [← hinv]
  ring

/-- Equality of generating series at `k = 1`: `genSeriesA ℚ 1 = indecompSeries ℚ`. -/
theorem genSeriesA_one_eq_indecompSeries :
    genSeriesA ℚ 1 = indecompSeries ℚ := by
  have h1 := comtet_generalization (k := 1) le_rfl
  simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, map_one, one_mul] at h1
  rw [← h1, comtet_formula]

/-- Identification $a_n^{(1)} = \mathcal{I}_{n+1}$ for all `n : ℕ` (Section 2, `main.tex:205`). -/
theorem seqA_one_eq_indecomposablePermCount (n : ℕ) :
    seqA 1 n = (indecomposablePermCount (n + 1) : ℤ) := by
  cases n with
  | zero =>
    simp [indecomposablePermCount_one]
  | succ m =>
    have hcoeff := congrArg (PowerSeries.coeff (m + 2)) genSeriesA_one_eq_indecompSeries
    simp only [coeff_genSeriesA_add_two, coeff_indecompSeries] at hcoeff
    exact_mod_cast hcoeff

end Papers.arxiv_2412_19866
