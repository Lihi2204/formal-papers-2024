module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Capitelli, Francisco Somma, "On
   sequences arising from randomizing subtraction games", arXiv:2405.19593,
   https://arxiv.org/abs/2405.19593. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.LinearRecurrence.Basic
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Analysis.Complex.Polynomial.Basic

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Randomized One-Pile Subtraction Games: Definitions and Basic Theory

This module formalizes the foundational objects and structural reductions from Section 1 of
Capitelli and Somma, *"On sequences arising from randomizing subtraction games"*
(`arXiv:2405.19593`).

We define finite subtraction sets, the exact stochastic winning probability `subtractionWinProb`
by well-founded recursion on the pile size, the inductively defined recurrence sequence
`subtractionSeq`, the characteristic polynomial `charPolyS` (over `ℂ` and `ℝ`), the associated
complex linear recurrence `subtractionRecurrence`, a general convergence criterion for complex
linear recurrences whose characteristic roots all lie strictly inside the unit disc, and the GCD
scaling reduction to coprime subtraction sets.

## Main declarations

* `IsSubtractionSet`: predicate for finite nonempty subsets of positive integers, with `_def`,
  `_iff`, and erasure of the maximum element when `1 < S.card`.
* `subtractionWinProb`: winning probability for the next player from a pile of `n` chips, defined
  directly from the game rules by well-founded recursion on `n`, with bounds `0 ≤ ... ≤ 1`.
* `subtractionSeq`: inductively defined recurrence sequence matching the singleton closed form and
  the recursive step above `S.max'`, proved equal to `subtractionWinProb` via
  `subtractionWinProb_eq_subtractionSeq`, plus the explicit two-element step
  `subtractionSeq_step_pair`.
* `charPolyS`, `charPolySReal`, `subtractionRecurrence`: characteristic polynomial and monic linear
  recurrence annihilating `fun n ↦ (subtractionSeq S n - 1 / 2 : ℂ)`.
* `tendsto_zero_of_isSolution_of_forall_norm_lt_one`,
  `tendsto_subtractionSeq_half_of_forall_root_norm_lt_one`: general unit-disc root convergence for
  complex linear recurrences and its specialization to `subtractionSeq S → 1 / 2`.
* `gcdS`, `divGcdS`, `subtractionSeq_eq_divGcdS`, `tendsto_subtractionSeq_iff_divGcdS`: GCD
  scaling reduction to coprime subtraction sets.

## Source correspondence

* Section 1, rules (1)--(4): `IsSubtractionSet`, `subtractionWinProb`, `subtractionWinProb_eq`.
* `\eqref{Eq:Main}`, `\eqref{Eq:Case_t=1}`: `subtractionSeq`, `subtractionSeq_singleton`,
  `subtractionSeq_lt_max'`, `subtractionSeq_ge_max'`, `subtractionWinProb_eq_subtractionSeq`.
* `\eqref{Eq:Main_kl}`: `subtractionSeq_step_pair`.
* `\eqref{Eq:Characteristic}`, `\eqref{Eq:ClosedForm}`: `charPolyS`, `charPolySReal`,
  `subtractionRecurrence`, `isSolution_subtractionSeq_sub_half`,
  `tendsto_zero_of_isSolution_of_forall_norm_lt_one`,
  `tendsto_subtractionSeq_half_of_forall_root_norm_lt_one`.
* Remark `\ref{Lema:Converges_1/2}`: `gcdS`, `divGcdS`, `subtractionSeq_eq_divGcdS`,
  `tendsto_subtractionSeq_iff_divGcdS`, `tendsto_subtractionSeq_mul_gcdS`.
-/

public section

open Filter Finset Polynomial Topology

namespace Papers.arxiv_2405_19593

/-! ### 1. Finite subtraction sets -/

/-- A finite set `S : Finset ℕ` is a valid *subtraction set* if it is nonempty and every move
`k ∈ S` removes a strictly positive number of chips. -/
@[expose]
def IsSubtractionSet (S : Finset ℕ) : Prop :=
  S.Nonempty ∧ ∀ k ∈ S, 0 < k

/-- Definitional formula for `IsSubtractionSet`. -/
theorem isSubtractionSet_def (S : Finset ℕ) :
    IsSubtractionSet S = (S.Nonempty ∧ ∀ k ∈ S, 0 < k) :=
  rfl

/-- Characterization of `IsSubtractionSet`. -/
@[simp, grind =]
theorem isSubtractionSet_iff (S : Finset ℕ) :
    IsSubtractionSet S ↔ S.Nonempty ∧ ∀ k ∈ S, 0 < k :=
  Iff.rfl

/-- A subtraction set is nonempty. -/
theorem IsSubtractionSet.nonempty {S : Finset ℕ} (hS : IsSubtractionSet S) : S.Nonempty :=
  hS.1

/-- Every element of a subtraction set is strictly positive. -/
theorem IsSubtractionSet.pos_of_mem {S : Finset ℕ} (hS : IsSubtractionSet S) {k : ℕ}
    (hk : k ∈ S) : 0 < k :=
  hS.2 k hk

/-- Every subtraction set has positive cardinality. -/
theorem IsSubtractionSet.card_pos {S : Finset ℕ} (hS : IsSubtractionSet S) : 0 < S.card :=
  hS.nonempty.card_pos

/-- A subtraction set is not empty. -/
theorem IsSubtractionSet.ne_empty {S : Finset ℕ} (hS : IsSubtractionSet S) : S ≠ ∅ :=
  hS.nonempty.ne_empty

/-- The maximum element of a subtraction set is strictly positive. -/
theorem IsSubtractionSet.max'_pos {S : Finset ℕ} (hS : IsSubtractionSet S) :
    0 < S.max' hS.nonempty :=
  hS.pos_of_mem (S.max'_mem hS.nonempty)

/-- Erasing the maximum element of a subtraction set of cardinality greater than `1` yields a
subtraction set. -/
theorem IsSubtractionSet.erase_max' {S : Finset ℕ} (hS : IsSubtractionSet S) (hcard : 1 < S.card) :
    IsSubtractionSet (S.erase (S.max' hS.nonempty)) := by
  refine ⟨Finset.card_pos.mp ?_, fun k hk ↦ hS.pos_of_mem (Finset.mem_of_mem_erase hk)⟩
  rw [Finset.card_erase_of_mem (S.max'_mem hS.nonempty)]
  omega

/-- The maximum element strictly decreases after erasing `S.max'` when `1 < S.card`. -/
theorem IsSubtractionSet.max'_erase_lt {S : Finset ℕ} (hS : IsSubtractionSet S)
    (hcard : 1 < S.card) :
    (S.erase (S.max' hS.nonempty)).max' (hS.erase_max' hcard).nonempty < S.max' hS.nonempty := by
  refine (Finset.max'_lt_iff _ (hS.erase_max' hcard).nonempty).mpr fun k hk ↦ ?_
  rcases Finset.mem_erase.mp hk with ⟨hne, hkS⟩
  exact lt_of_le_of_ne (Finset.le_max' S k hkS) hne

/-- Any singleton `{k}` with `0 < k` is a subtraction set. -/
theorem isSubtractionSet_singleton {k : ℕ} (hk : 0 < k) : IsSubtractionSet ({k} : Finset ℕ) := by
  refine ⟨Finset.singleton_nonempty k, fun j hj ↦ ?_⟩
  rw [Finset.mem_singleton.mp hj]
  exact hk

/-- Any pair `{k, l}` with `0 < k` and `0 < l` is a subtraction set. -/
theorem isSubtractionSet_pair {k l : ℕ} (hk : 0 < k) (hl : 0 < l) :
    IsSubtractionSet ({k, l} : Finset ℕ) := by
  refine ⟨⟨k, Finset.mem_insert_self k {l}⟩, fun j hj ↦ ?_⟩
  rcases Finset.mem_insert.mp hj with rfl | hj'
  · exact hk
  · rw [Finset.mem_singleton.mp hj']
    exact hl

/-! ### 2. Exact stochastic game winning probability -/

/-- Exact winning probability for the next player to move in the randomized one-pile subtraction
game with subtraction set `S` and `n` chips, defined directly from the game rules by well-founded
recursion on `n`. At pile size `n`, a move is chosen uniformly at random among valid positive moves
`k ∈ S` with `0 < k ∧ k ≤ n`; if no valid move exists, the next player loses (`0`). -/
noncomputable def subtractionWinProb (S : Finset ℕ) (n : ℕ) : ℝ :=
  let valid := S.filter (fun k ↦ 0 < k ∧ k ≤ n)
  if valid = ∅ then 0
  else 1 - (1 / (valid.card : ℝ)) * ∑ k ∈ valid.attach, subtractionWinProb S (n - k.1)
termination_by n
decreasing_by
  have hk := (Finset.mem_filter.mp k.2).2
  omega

/-- Unfolding equation for `subtractionWinProb` in terms of the valid moves at pile size `n`. -/
theorem subtractionWinProb_eq (S : Finset ℕ) (n : ℕ) :
    subtractionWinProb S n =
      let valid := S.filter (fun k ↦ 0 < k ∧ k ≤ n)
      if valid = ∅ then 0
      else 1 - (1 / (valid.card : ℝ)) * ∑ k ∈ valid, subtractionWinProb S (n - k) := by
  rw [subtractionWinProb]
  dsimp only
  split_ifs with h
  · rfl
  · congr 2
    exact Finset.sum_attach _ (fun k ↦ subtractionWinProb S (n - k))

/-- Equivalent average-complement form of `subtractionWinProb`: `(1 / m) * ∑ k ∈ valid, (1 - p)`.
-/
theorem subtractionWinProb_eq_avg_compl (S : Finset ℕ) (n : ℕ) :
    subtractionWinProb S n =
      let valid := S.filter (fun k ↦ 0 < k ∧ k ≤ n)
      if valid = ∅ then 0
      else (1 / (valid.card : ℝ)) * ∑ k ∈ valid, (1 - subtractionWinProb S (n - k)) := by
  rw [subtractionWinProb_eq]
  dsimp only
  split_ifs with h
  · rfl
  · have hpos : (0 : ℝ) < (S.filter (fun k ↦ 0 < k ∧ k ≤ n)).card :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h))
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, mul_sub,
      one_div_mul_cancel hpos.ne']

private lemma subtractionWinProb_bounds (S : Finset ℕ) :
    ∀ n : ℕ, 0 ≤ subtractionWinProb S n ∧ subtractionWinProb S n ≤ 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [subtractionWinProb_eq]
    dsimp only
    split_ifs with h
    · exact ⟨le_rfl, zero_le_one⟩
    · set valid := S.filter (fun k ↦ 0 < k ∧ k ≤ n)
      have hcard_pos : (0 : ℝ) < valid.card :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h))
      have hmem_bounds : ∀ k ∈ valid,
          0 ≤ subtractionWinProb S (n - k) ∧ subtractionWinProb S (n - k) ≤ 1 := by
        intro k hk
        have hlt : n - k < n := by
          have hk' := (Finset.mem_filter.mp hk).2
          omega
        exact ih (n - k) hlt
      have hsum_nonneg : 0 ≤ ∑ k ∈ valid, subtractionWinProb S (n - k) :=
        Finset.sum_nonneg fun k hk ↦ (hmem_bounds k hk).1
      have hsum_le : ∑ k ∈ valid, subtractionWinProb S (n - k) ≤ valid.card := by
        calc
          ∑ k ∈ valid, subtractionWinProb S (n - k) ≤ ∑ _ ∈ valid, (1 : ℝ) :=
            Finset.sum_le_sum fun k hk ↦ (hmem_bounds k hk).2
          _ = valid.card := by simp
      have havg_nonneg : 0 ≤ (1 / (valid.card : ℝ)) * ∑ k ∈ valid, subtractionWinProb S (n - k) :=
        mul_nonneg (one_div_nonneg.mpr hcard_pos.le) hsum_nonneg
      have havg_le : (1 / (valid.card : ℝ)) * ∑ k ∈ valid, subtractionWinProb S (n - k) ≤ 1 := by
        rw [one_div_mul_eq_div, div_le_one hcard_pos]
        exact hsum_le
      exact ⟨sub_nonneg.mpr havg_le, sub_le_self 1 havg_nonneg⟩

/-- The stochastic winning probability `subtractionWinProb S n` is always nonnegative. -/
theorem subtractionWinProb_nonneg (S : Finset ℕ) (n : ℕ) : 0 ≤ subtractionWinProb S n :=
  (subtractionWinProb_bounds S n).1

/-- The stochastic winning probability `subtractionWinProb S n` never exceeds `1`. -/
theorem subtractionWinProb_le_one (S : Finset ℕ) (n : ℕ) : subtractionWinProb S n ≤ 1 :=
  (subtractionWinProb_bounds S n).2

/-- At pile size `0`, there are no valid positive moves, so the next player loses (`0`). -/
theorem subtractionWinProb_zero (S : Finset ℕ) : subtractionWinProb S 0 = 0 := by
  rw [subtractionWinProb_eq]
  dsimp only
  have hempty : S.filter (fun k ↦ 0 < k ∧ k ≤ 0) = ∅ := by
    ext k
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro _ hk0 hk_le
    omega
  rw [ite_eq_left hempty]

/-- When `n` is strictly smaller than the minimum element of a nonempty `S`, no moves are valid
and `subtractionWinProb S n = 0`. -/
theorem subtractionWinProb_eq_zero_of_lt_min {S : Finset ℕ} (hS : S.Nonempty) {n : ℕ}
    (hn : n < S.min' hS) : subtractionWinProb S n = 0 := by
  rw [subtractionWinProb_eq]
  dsimp only
  have hempty : S.filter (fun k ↦ 0 < k ∧ k ≤ n) = ∅ := by
    ext k
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro hkS _ hkn
    have hmin : S.min' hS ≤ k := Finset.min'_le S k hkS
    omega
  rw [ite_eq_left hempty]

/-- When `n ≥ S.max' hS.nonempty` for a subtraction set `S`, every element of `S` is a valid move,
so `subtractionWinProb S n` satisfies the full-set recurrence. -/
theorem subtractionWinProb_ge_max' {S : Finset ℕ} (hS : IsSubtractionSet S) {n : ℕ}
    (hn : S.max' hS.nonempty ≤ n) :
    subtractionWinProb S n =
      1 - (1 / (S.card : ℝ)) * ∑ k ∈ S, subtractionWinProb S (n - k) := by
  rw [subtractionWinProb_eq]
  dsimp only
  have hfilter : S.filter (fun k ↦ 0 < k ∧ k ≤ n) = S := by
    rw [Finset.filter_eq_self]
    intro k hk
    exact ⟨hS.pos_of_mem hk, (Finset.le_max' S k hk).trans hn⟩
  rw [hfilter, ite_eq_right hS.ne_empty]

/-! ### 3. Inductive recurrence sequence and bridge theorem -/

/-- Inductively defined winning-probability sequence `a_n^S`, matching the singleton formula
`(1 + (-1) ^ (n / k + 1)) / 2` when `S = {k}` and the recursive step from `S.erase (S.max' _)`
for `n < S.max'` and `1 - (1 / |S|) * ∑ k ∈ S, a_{n - k}^S` for `n ≥ S.max'`. Returns `0` when
`S` is not a subtraction set. -/
noncomputable def subtractionSeq (S : Finset ℕ) (n : ℕ) : ℝ :=
  if hcard0 : S.card = 0 then 0
  else if hpos : ∀ k ∈ S, 0 < k then
    have hne : S.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hcard0)
    let kt := S.max' hne
    if S.card = 1 then
      (1 + (-1 : ℝ) ^ (n / kt + 1)) / 2
    else if hn : n < kt then
      subtractionSeq (S.erase kt) n
    else
      1 - (1 / (S.card : ℝ)) * ∑ k ∈ S.attach, subtractionSeq S (n - k.1)
  else 0
termination_by (S.card, n)
decreasing_by
  · exact Prod.Lex.left _ _
      (Finset.card_erase_lt_of_mem (S.max'_mem (Finset.card_pos.mp (Nat.pos_of_ne_zero hcard0))))
  · refine Prod.Lex.right _ ?_
    have hk_pos : 0 < k.1 := hpos k.1 k.2
    have hle : k.1 ≤ S.max' hne := Finset.le_max' S k.1 k.2
    have : S.max' hne ≤ n := not_lt.mp hn
    omega

/-- Explicit singleton formula for `subtractionSeq` when `S = {k}` with `0 < k`. -/
theorem subtractionSeq_singleton {k : ℕ} (hk : 0 < k) (n : ℕ) :
    subtractionSeq ({k} : Finset ℕ) n = (1 + (-1 : ℝ) ^ (n / k + 1)) / 2 := by
  rw [subtractionSeq]
  have hcard0 : ({k} : Finset ℕ).card ≠ 0 := by simp
  have hpos : ∀ j ∈ ({k} : Finset ℕ), 0 < j := fun j hj ↦ (Finset.mem_singleton.mp hj) ▸ hk
  rw [dite_eq_right hcard0, dite_eq_left hpos]
  dsimp only
  have hcard1 : ({k} : Finset ℕ).card = 1 := Finset.card_singleton k
  rw [ite_eq_left hcard1]
  simp

/-- Below `S.max'`, `subtractionSeq S n` agrees with `subtractionSeq (S.erase (S.max' _)) n`
when `1 < S.card`. -/
theorem subtractionSeq_lt_max' {S : Finset ℕ} (hS : IsSubtractionSet S) (hcard : 1 < S.card)
    {n : ℕ} (hn : n < S.max' hS.nonempty) :
    subtractionSeq S n = subtractionSeq (S.erase (S.max' hS.nonempty)) n := by
  rw [subtractionSeq]
  rw [dite_eq_right hS.card_pos.ne', dite_eq_left hS.2]
  dsimp only
  rw [ite_eq_right hcard.ne', dite_eq_left hn]

/-- At or above `S.max'`, `subtractionSeq S n` satisfies the non-homogeneous linear recurrence
step `1 - (1 / |S|) * ∑ k ∈ S, subtractionSeq S (n - k)` when `1 < S.card`. -/
theorem subtractionSeq_ge_max' {S : Finset ℕ} (hS : IsSubtractionSet S) (hcard : 1 < S.card)
    {n : ℕ} (hn : S.max' hS.nonempty ≤ n) :
    subtractionSeq S n = 1 - (1 / (S.card : ℝ)) * ∑ k ∈ S, subtractionSeq S (n - k) := by
  rw [subtractionSeq]
  rw [dite_eq_right hS.card_pos.ne', dite_eq_left hS.2]
  dsimp only
  rw [ite_eq_right hcard.ne', dite_eq_right (not_lt.mpr hn)]
  congr 2
  exact Finset.sum_attach S (fun k ↦ subtractionSeq S (n - k))

private lemma subtractionWinProb_singleton {k : ℕ} (hk : 0 < k) :
    ∀ n : ℕ, subtractionWinProb ({k} : Finset ℕ) n = (1 + (-1 : ℝ) ^ (n / k + 1)) / 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [subtractionWinProb_eq]
    dsimp only
    by_cases hn : n < k
    · have hempty : ({k} : Finset ℕ).filter (fun j ↦ 0 < j ∧ j ≤ n) = ∅ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
        rintro rfl _ hkn
        omega
      rw [ite_eq_left hempty, Nat.div_eq_of_lt hn]
      norm_num
    · have hkn : k ≤ n := not_lt.mp hn
      have hfilter : ({k} : Finset ℕ).filter (fun j ↦ 0 < j ∧ j ≤ n) = {k} := by
        rw [Finset.filter_eq_self]
        intro j hj
        rw [Finset.mem_singleton.mp hj]
        exact ⟨hk, hkn⟩
      rw [hfilter, ite_eq_right (Finset.singleton_ne_empty k), Finset.card_singleton,
        Finset.sum_singleton]
      have hlt : n - k < n := by omega
      rw [ih (n - k) hlt]
      have hdiv : n / k = (n - k) / k + 1 := by
        rw [Nat.div_eq_sub_div hk hkn]
      rw [hdiv]
      norm_num [pow_succ]
      ring

private lemma subtractionWinProb_eq_erase_max'_of_lt {S : Finset ℕ} (hS : IsSubtractionSet S) :
    ∀ n : ℕ, n < S.max' hS.nonempty →
      subtractionWinProb S n = subtractionWinProb (S.erase (S.max' hS.nonempty)) n := by
  set kt := S.max' hS.nonempty
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    have hfilter :
        S.filter (fun k ↦ 0 < k ∧ k ≤ n) = (S.erase kt).filter (fun k ↦ 0 < k ∧ k ≤ n) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_erase, ne_eq]
      constructor
      · rintro ⟨hkS, hk_pos, hkn⟩
        have hne : k ≠ kt := by
          rintro rfl
          omega
        exact ⟨⟨hne, hkS⟩, hk_pos, hkn⟩
      · rintro ⟨⟨_, hkS⟩, hk_pos, hkn⟩
        exact ⟨hkS, hk_pos, hkn⟩
    rw [subtractionWinProb_eq, subtractionWinProb_eq]
    dsimp only
    rw [hfilter]
    split_ifs with h
    · rfl
    · congr 2
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_info := (Finset.mem_filter.mp hk).2
      exact ih (n - k) (by omega) (by omega)

/-- **Bridge theorem.** For every subtraction set `S` and every pile size `n`, the exact
stochastic game winning probability `subtractionWinProb S n` coincides with the inductively
defined recurrence sequence `subtractionSeq S n`. -/
theorem subtractionWinProb_eq_subtractionSeq {S : Finset ℕ} (hS : IsSubtractionSet S) (n : ℕ) :
    subtractionWinProb S n = subtractionSeq S n := by
  suffices h : ∀ c : ℕ, ∀ T : Finset ℕ, IsSubtractionSet T → T.card = c →
      ∀ m : ℕ, subtractionWinProb T m = subtractionSeq T m from
    h S.card S hS rfl n
  intro c
  induction c using Nat.strong_induction_on with
  | ind c ih_card =>
    intro T hT hcT m
    by_cases hc1 : T.card = 1
    · obtain ⟨k, rfl⟩ := Finset.card_eq_one.mp hc1
      have hk : 0 < k := hT.pos_of_mem (Finset.mem_singleton_self k)
      rw [subtractionWinProb_singleton hk m, subtractionSeq_singleton hk m]
    · have hcard_gt : 1 < T.card := by
        have := hT.card_pos
        omega
      induction m using Nat.strong_induction_on with
      | ind m ih_m =>
        set kt := T.max' hT.nonempty
        by_cases hm : m < kt
        · have hT' : IsSubtractionSet (T.erase kt) := hT.erase_max' hcard_gt
          have hc' : (T.erase kt).card < c := by
            rw [← hcT]
            exact Finset.card_erase_lt_of_mem (T.max'_mem hT.nonempty)
          rw [subtractionWinProb_eq_erase_max'_of_lt hT m hm,
            subtractionSeq_lt_max' hT hcard_gt hm]
          exact ih_card (T.erase kt).card hc' (T.erase kt) hT' rfl m
        · have hkm : kt ≤ m := not_lt.mp hm
          rw [subtractionWinProb_ge_max' hT hkm, subtractionSeq_ge_max' hT hcard_gt hkm]
          congr 2
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hk_pos : 0 < k := hT.pos_of_mem hk
          have hk_le : k ≤ m := (Finset.le_max' T k hk).trans hkm
          exact ih_m (m - k) (by omega)

/-- The sequence `subtractionSeq S n` is nonnegative for every subtraction set `S`. -/
theorem subtractionSeq_nonneg {S : Finset ℕ} (hS : IsSubtractionSet S) (n : ℕ) :
    0 ≤ subtractionSeq S n :=
  (subtractionWinProb_eq_subtractionSeq hS n) ▸ subtractionWinProb_nonneg S n

/-- The sequence `subtractionSeq S n` is at most `1` for every subtraction set `S`. -/
theorem subtractionSeq_le_one {S : Finset ℕ} (hS : IsSubtractionSet S) (n : ℕ) :
    subtractionSeq S n ≤ 1 :=
  (subtractionWinProb_eq_subtractionSeq hS n) ▸ subtractionWinProb_le_one S n

/-- For every subtraction set `S`, `subtractionSeq S 0 = 0`. -/
theorem subtractionSeq_zero {S : Finset ℕ} (hS : IsSubtractionSet S) :
    subtractionSeq S 0 = 0 := by
  rw [← subtractionWinProb_eq_subtractionSeq hS 0, subtractionWinProb_zero]

/-- For every subtraction set `S` and `n < S.min' hS.nonempty`, `subtractionSeq S n = 0`. -/
theorem subtractionSeq_eq_zero_of_lt_min {S : Finset ℕ} (hS : IsSubtractionSet S) {n : ℕ}
    (hn : n < S.min' hS.nonempty) : subtractionSeq S n = 0 := by
  rw [← subtractionWinProb_eq_subtractionSeq hS n,
    subtractionWinProb_eq_zero_of_lt_min hS.nonempty hn]

/-- Unified recurrence step at or above `S.max'`, valid for every subtraction set `S` including
singletons (`S.card = 1`). -/
theorem subtractionSeq_eq_sub_sum_of_ge_max' {S : Finset ℕ} (hS : IsSubtractionSet S) {n : ℕ}
    (hn : S.max' hS.nonempty ≤ n) :
    subtractionSeq S n = 1 - (1 / (S.card : ℝ)) * ∑ k ∈ S, subtractionSeq S (n - k) := by
  rw [← subtractionWinProb_eq_subtractionSeq hS n, subtractionWinProb_ge_max' hS hn]
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ subtractionWinProb_eq_subtractionSeq hS (n - k)

/-- Explicit two-element recurrence for `S = {k, l}` with `0 < k < l`. -/
theorem subtractionSeq_step_pair {k l : ℕ} (hk : 0 < k) (hkl : k < l) (n : ℕ) :
    subtractionSeq ({k, l} : Finset ℕ) n =
      if n < l then (1 + (-1 : ℝ) ^ (n / k + 1)) / 2
      else 1 - (1 / 2 : ℝ) * (subtractionSeq ({k, l} : Finset ℕ) (n - k) +
        subtractionSeq ({k, l} : Finset ℕ) (n - l)) := by
  have hl : 0 < l := hk.trans hkl
  have hS : IsSubtractionSet ({k, l} : Finset ℕ) := isSubtractionSet_pair hk hl
  have hne : k ≠ l := hkl.ne
  have hcard : ({k, l} : Finset ℕ).card = 2 := Finset.card_pair hne
  have hmax : ({k, l} : Finset ℕ).max' hS.nonempty = l := by
    apply le_antisymm
    · refine Finset.max'_le _ _ _ fun j hj ↦ ?_
      rcases Finset.mem_insert.mp hj with rfl | hj'
      · exact hkl.le
      · exact (Finset.mem_singleton.mp hj').le
    · exact Finset.le_max' _ l (Finset.mem_insert_of_mem (Finset.mem_singleton_self l))
  have herase : ({k, l} : Finset ℕ).erase l = {k} := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hjl, rfl | rfl⟩
      · rfl
      · exact absurd rfl hjl
    · rintro rfl
      exact ⟨hne, Or.inl rfl⟩
  split_ifs with hn
  · have hn' : n < ({k, l} : Finset ℕ).max' hS.nonempty := by rw [hmax]; exact hn
    rw [subtractionSeq_lt_max' hS (by omega) hn', hmax, herase, subtractionSeq_singleton hk n]
  · have hge : ({k, l} : Finset ℕ).max' hS.nonempty ≤ n := by rw [hmax]; exact not_lt.mp hn
    rw [subtractionSeq_ge_max' hS (by omega) hge, hcard, Finset.sum_pair hne]
    norm_num

/-! ### 4. Characteristic polynomial and linear recurrence -/

/-- The complex characteristic polynomial `χ_S(x) = |S| * x^{k_t} + ∑ k ∈ S, x^{k_t - k}`
associated to a nonempty finite set `S` with maximum `k_t = S.max'` (taking value `1` for `∅`). -/
@[expose]
noncomputable def charPolyS (S : Finset ℕ) : ℂ[X] :=
  if hcard : 0 < S.card then
    let kt := S.max' (Finset.card_pos.mp hcard)
    C (S.card : ℂ) * X ^ kt + ∑ k ∈ S, X ^ (kt - k)
  else 1

/-- Real-coefficient version of the characteristic polynomial `χ_S`. -/
@[expose]
noncomputable def charPolySReal (S : Finset ℕ) : ℝ[X] :=
  if hcard : 0 < S.card then
    let kt := S.max' (Finset.card_pos.mp hcard)
    C (S.card : ℝ) * X ^ kt + ∑ k ∈ S, X ^ (kt - k)
  else 1

/-- Explicit formula for `charPolyS S` when `S.Nonempty`. -/
theorem charPolyS_def {S : Finset ℕ} (hS : S.Nonempty) :
    charPolyS S = C (S.card : ℂ) * X ^ (S.max' hS) + ∑ k ∈ S, X ^ (S.max' hS - k) := by
  rw [charPolyS, dite_eq_left hS.card_pos]

/-- Explicit formula for `charPolySReal S` when `S.Nonempty`. -/
theorem charPolySReal_def {S : Finset ℕ} (hS : S.Nonempty) :
    charPolySReal S = C (S.card : ℝ) * X ^ (S.max' hS) + ∑ k ∈ S, X ^ (S.max' hS - k) := by
  rw [charPolySReal, dite_eq_left hS.card_pos]

/-- `charPolyS S` is the complex base change of `charPolySReal S`. -/
theorem charPolyS_eq_map (S : Finset ℕ) :
    charPolyS S = (charPolySReal S).map (algebraMap ℝ ℂ) := by
  by_cases hS : S.Nonempty
  · rw [charPolyS_def hS, charPolySReal_def hS]
    simp [Polynomial.map_sum]
  · have hcard : ¬ 0 < S.card := fun hc ↦ hS (Finset.card_pos.mp hc)
    rw [charPolyS, charPolySReal, dite_eq_right hcard, dite_eq_right hcard, Polynomial.map_one]

/-- Evaluating `charPolyS S` at a real scalar agrees with evaluating `charPolySReal S`. -/
theorem charPolyS_eval_ofReal (S : Finset ℕ) (r : ℝ) :
    (charPolyS S).eval (r : ℂ) = (((charPolySReal S).eval r : ℝ) : ℂ) := by
  rw [charPolyS_eq_map, ← Complex.coe_algebraMap, Polynomial.eval_map, Polynomial.eval₂_hom]

private lemma degree_sum_X_pow_sub_lt {S : Finset ℕ} (hS : IsSubtractionSet S) :
    (∑ k ∈ S, (X ^ (S.max' hS.nonempty - k) : ℂ[X])).degree <
      (S.max' hS.nonempty : WithBot ℕ) := by
  have hlt : ∀ k ∈ S, (X ^ (S.max' hS.nonempty - k) : ℂ[X]).degree <
      (S.max' hS.nonempty : WithBot ℕ) := by
    intro k hk
    rw [Polynomial.degree_X_pow]
    exact WithBot.coe_lt_coe.mpr (Nat.sub_lt hS.max'_pos (hS.pos_of_mem hk))
  exact (Polynomial.degree_sum_le S _).trans_lt
    ((Finset.sup_lt_iff (WithBot.bot_lt_coe (S.max' hS.nonempty))).mpr hlt)

/-- The degree of `charPolyS S` is `S.max' hS.nonempty` for any subtraction set `S`. -/
theorem charPolyS_degree {S : Finset ℕ} (hS : IsSubtractionSet S) :
    (charPolyS S).degree = (S.max' hS.nonempty : WithBot ℕ) := by
  rw [charPolyS_def hS.nonempty]
  have hcard : (S.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
  have hlead_deg : (C (S.card : ℂ) * X ^ (S.max' hS.nonempty)).degree =
      (S.max' hS.nonempty : WithBot ℕ) :=
    Polynomial.degree_C_mul_X_pow (S.max' hS.nonempty) hcard
  have hlt := degree_sum_X_pow_sub_lt hS
  rw [← hlead_deg] at hlt
  rw [Polynomial.degree_add_eq_left_of_degree_lt hlt, hlead_deg]

/-- The natural degree of `charPolyS S` is `S.max' hS.nonempty` for any subtraction set `S`. -/
theorem charPolyS_natDegree {S : Finset ℕ} (hS : IsSubtractionSet S) :
    (charPolyS S).natDegree = S.max' hS.nonempty :=
  Polynomial.natDegree_eq_of_degree_eq_some (charPolyS_degree hS)

/-- The leading coefficient of `charPolyS S` is `(S.card : ℂ)` for any subtraction set `S`. -/
theorem charPolyS_leadingCoeff {S : Finset ℕ} (hS : IsSubtractionSet S) :
    (charPolyS S).leadingCoeff = (S.card : ℂ) := by
  rw [charPolyS_def hS.nonempty]
  have hcard : (S.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
  have hlead_deg : (C (S.card : ℂ) * X ^ (S.max' hS.nonempty)).degree =
      (S.max' hS.nonempty : WithBot ℕ) :=
    Polynomial.degree_C_mul_X_pow (S.max' hS.nonempty) hcard
  have hlt := degree_sum_X_pow_sub_lt hS
  rw [← hlead_deg] at hlt
  rw [add_comm, Polynomial.leadingCoeff_add_of_degree_lt hlt,
    Polynomial.leadingCoeff_C_mul_X_pow]

/-- For every subtraction set `S`, `charPolyS S` is nonzero. -/
theorem charPolyS_ne_zero {S : Finset ℕ} (hS : IsSubtractionSet S) : charPolyS S ≠ 0 := by
  intro h0
  have hlead := charPolyS_leadingCoeff hS
  rw [h0, Polynomial.leadingCoeff_zero] at hlead
  exact (Nat.cast_ne_zero.mpr hS.card_pos.ne') hlead.symm

/-- Scaling `charPolyS S` by `(S.card : ℂ)⁻¹` yields a monic polynomial. -/
theorem charPolyS_monic_scaled {S : Finset ℕ} (hS : IsSubtractionSet S) :
    (C ((S.card : ℂ)⁻¹) * charPolyS S).Monic := by
  have hcard : (S.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
  rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
    charPolyS_leadingCoeff hS, inv_mul_cancel₀ hcard]

/-- For every subtraction set `S`, `(charPolyS S).eval 0 = 1`. -/
theorem charPolyS_eval_zero_eq_one {S : Finset ℕ} (hS : IsSubtractionSet S) :
    (charPolyS S).eval 0 = 1 := by
  rw [charPolyS_def hS.nonempty]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X]
  rw [zero_pow hS.max'_pos.ne', mul_zero, zero_add, ← Polynomial.coe_evalRingHom, map_sum]
  set kt := S.max' hS.nonempty
  have heval_sum : ∑ k ∈ S, (Polynomial.evalRingHom (0 : ℂ)) (X ^ (kt - k)) =
      ∑ k ∈ S, (0 : ℂ) ^ (kt - k) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Polynomial.coe_evalRingHom]
  rw [heval_sum, ← Finset.add_sum_erase S (fun k ↦ (0 : ℂ) ^ (kt - k)) (S.max'_mem hS.nonempty),
    Nat.sub_self, pow_zero]
  have hrest : ∑ k ∈ S.erase kt, (0 : ℂ) ^ (kt - k) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rcases Finset.mem_erase.mp hk with ⟨hne, hkS⟩
    have hlt : k < kt := lt_of_le_of_ne (Finset.le_max' S k hkS) hne
    exact zero_pow (Nat.sub_pos_of_lt hlt).ne'
  rw [hrest, add_zero]

/-- For every subtraction set `S`, the constant coefficient of `charPolyS S` is `1`. -/
theorem charPolyS_coeff_zero_eq_one {S : Finset ℕ} (hS : IsSubtractionSet S) :
    (charPolyS S).coeff 0 = 1 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, charPolyS_eval_zero_eq_one hS]

/-- For every nonempty `S`, `(charPolyS S).eval 1 = 2 * S.card`. -/
theorem charPolyS_eval_one {S : Finset ℕ} (hS : S.Nonempty) :
    (charPolyS S).eval 1 = 2 * (S.card : ℂ) := by
  rw [charPolyS_def hS]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, one_pow, mul_one]
  rw [← Polynomial.coe_evalRingHom, map_sum]
  have heval_sum : ∑ k ∈ S, (Polynomial.evalRingHom (1 : ℂ)) (X ^ (S.max' hS - k)) =
      ∑ _k ∈ S, (1 : ℂ) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Polynomial.coe_evalRingHom]
  rw [heval_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
  ring

/-- Evaluating `charPolyS S` at any complex number `z` when `S.Nonempty`. -/
theorem charPolyS_eval {S : Finset ℕ} (hS : S.Nonempty) (z : ℂ) :
    (charPolyS S).eval z =
      (S.card : ℂ) * z ^ (S.max' hS) + ∑ k ∈ S, z ^ (S.max' hS - k) := by
  rw [charPolyS_def hS]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, ← Polynomial.coe_evalRingHom, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [Polynomial.coe_evalRingHom]

/-- `1` is never a root of `charPolyS S` for a nonempty set `S`. -/
theorem charPolyS_eval_one_ne_zero {S : Finset ℕ} (hS : S.Nonempty) :
    (charPolyS S).eval 1 ≠ 0 := by
  rw [charPolyS_eval_one hS]
  exact mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr hS.card_pos.ne')

/-- The complex linear recurrence associated to the monic rescaling of `charPolyS S`. -/
@[expose]
noncomputable def subtractionRecurrence (S : Finset ℕ) : LinearRecurrence ℂ :=
  LinearRecurrence.ofMonic (C ((S.card : ℂ)⁻¹) * charPolyS S)

/-- Definitional formula for `subtractionRecurrence`. -/
theorem subtractionRecurrence_def (S : Finset ℕ) :
    subtractionRecurrence S = LinearRecurrence.ofMonic (C ((S.card : ℂ)⁻¹) * charPolyS S) :=
  rfl

/-- The characteristic polynomial of `subtractionRecurrence S` is
`C ((S.card : ℂ)⁻¹) * charPolyS S`. -/
theorem charPoly_subtractionRecurrence {S : Finset ℕ} (hS : IsSubtractionSet S) :
    (subtractionRecurrence S).charPoly = C ((S.card : ℂ)⁻¹) * charPolyS S :=
  LinearRecurrence.charPoly_ofMonic (charPolyS_monic_scaled hS)

/-- A complex number is a root of `(subtractionRecurrence S).charPoly` if and only if it is a root
of `charPolyS S`. -/
theorem isRoot_subtractionRecurrence_iff {S : Finset ℕ} (hS : IsSubtractionSet S) (z : ℂ) :
    (subtractionRecurrence S).charPoly.IsRoot z ↔ (charPolyS S).IsRoot z := by
  have hinv : (S.card : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hS.card_pos.ne')
  rw [Polynomial.IsRoot, charPoly_subtractionRecurrence hS, Polynomial.eval_mul,
    Polynomial.eval_C, mul_eq_zero, or_iff_right hinv, Polynomial.IsRoot]

/-- The shifted sequence `n ↦ (subtractionSeq S n - 1 / 2 : ℂ)` solves `subtractionRecurrence S`
for every subtraction set `S`. -/
theorem isSolution_subtractionSeq_sub_half {S : Finset ℕ} (hS : IsSubtractionSet S) :
    (subtractionRecurrence S).IsSolution (fun n ↦ ((subtractionSeq S n - 1 / 2 : ℝ) : ℂ)) := by
  let u : ℕ → ℂ := fun n ↦ ((subtractionSeq S n - 1 / 2 : ℝ) : ℂ)
  change (subtractionRecurrence S).IsSolution u
  rw [subtractionRecurrence_def,
    LinearRecurrence.isSolution_ofMonic_iff (charPolyS_monic_scaled hS), map_mul,
    mul_apply_eq_comp]
  suffices hzero : Polynomial.aeval (LinearMap.funLeft ℂ ℂ Nat.succ) (charPolyS S) u = 0 by
    rw [hzero, map_zero]
  ext n
  set kt := S.max' hS.nonempty
  rw [charPolyS_def hS.nonempty]
  simp only [map_add, map_mul, map_pow, map_sum, Polynomial.aeval_C, Polynomial.aeval_X,
    LinearMap.add_apply, mul_apply_eq_comp, LinearMap.sum_apply, Module.algebraMap_end_apply,
    LinearRecurrence.funLeft_succ_pow_apply, Pi.zero_apply]
  have hrec := subtractionSeq_eq_sub_sum_of_ge_max' hS (Nat.le_add_left kt n)
  have hcard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
  have hreal : (S.card : ℝ) * (subtractionSeq S (n + kt) - 1 / 2) +
      ∑ k ∈ S, (subtractionSeq S (n + (kt - k)) - 1 / 2) = 0 := by
    have hsum_idx : ∑ k ∈ S, subtractionSeq S (n + (kt - k)) =
        ∑ k ∈ S, subtractionSeq S (n + kt - k) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hle : k ≤ kt := Finset.le_max' S k hk
      rw [Nat.add_sub_assoc hle n]
    have hcard_rec : (S.card : ℝ) * subtractionSeq S (n + kt) =
        (S.card : ℝ) - ∑ k ∈ S, subtractionSeq S (n + kt - k) := by
      rw [hrec, mul_sub, mul_one, ← mul_assoc, mul_one_div_cancel hcard, one_mul]
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hsum_idx]
    linarith
  have hcast : ((S.card : ℝ) * (subtractionSeq S (n + kt) - 1 / 2) +
      ∑ k ∈ S, (subtractionSeq S (n + (kt - k)) - 1 / 2) : ℝ) = (0 : ℝ) := hreal
  have hC := congrArg (Complex.ofReal) hcast
  simpa [u, Complex.ofReal_zero] using hC

/-! ### 5. General unit-disc root convergence -/

private lemma tendsto_finset_sum_zero {ι E : Type*} [NormedAddCommGroup E]
    (s : Finset ι) {f : ι → ℕ → E} (hf : ∀ i ∈ s, Tendsto (f i) atTop (nhds 0)) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hsum : (fun n ↦ ∑ i ∈ insert a s, f i n) =
        (fun n ↦ f a n + ∑ i ∈ s, f i n) := by
      ext n
      exact Finset.sum_insert ha
    rw [hsum]
    simpa only [add_zero] using (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_eval_mul_pow_zero_of_norm_lt_one (Q : ℂ[X]) {θ : ℂ} (hθ : ‖θ‖ < 1) :
    Tendsto (fun n : ℕ ↦ Q.eval (n : ℂ) * θ ^ n) atTop (nhds 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  have hterm : ∀ j : ℕ,
      Tendsto (fun n : ℕ ↦ ‖Q.coeff j‖ * ((n : ℝ) ^ j * ‖θ‖ ^ n)) atTop (nhds 0) := by
    intro j
    simpa only [mul_zero] using
      (tendsto_pow_const_mul_const_pow_of_lt_one j (norm_nonneg θ) hθ).const_mul ‖Q.coeff j‖
  have hsum : Tendsto (fun n : ℕ ↦
      ∑ j ∈ Finset.range (Q.natDegree + 1), ‖Q.coeff j‖ * ((n : ℝ) ^ j * ‖θ‖ ^ n))
      atTop (nhds 0) :=
    tendsto_finset_sum_zero (Finset.range (Q.natDegree + 1)) fun j _ ↦ hterm j
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hsum
  have hQ : ‖Q.eval (n : ℂ)‖ ≤
      ∑ j ∈ Finset.range (Q.natDegree + 1), ‖Q.coeff j‖ * (n : ℝ) ^ j := by
    rw [Polynomial.eval_eq_sum_range]
    calc
      ‖∑ j ∈ Finset.range (Q.natDegree + 1), Q.coeff j * (n : ℂ) ^ j‖
          ≤ ∑ j ∈ Finset.range (Q.natDegree + 1), ‖Q.coeff j * (n : ℂ) ^ j‖ := norm_sum_le _ _
      _ = ∑ j ∈ Finset.range (Q.natDegree + 1), ‖Q.coeff j‖ * (n : ℝ) ^ j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [norm_mul, norm_pow, Complex.norm_natCast]
  calc
    ‖Q.eval (n : ℂ) * θ ^ n‖ = ‖Q.eval (n : ℂ)‖ * ‖θ‖ ^ n := by rw [norm_mul, norm_pow]
    _ ≤ (∑ j ∈ Finset.range (Q.natDegree + 1), ‖Q.coeff j‖ * (n : ℝ) ^ j) * ‖θ‖ ^ n :=
      mul_le_mul_of_nonneg_right hQ (pow_nonneg (norm_nonneg θ) n)
    _ = ∑ j ∈ Finset.range (Q.natDegree + 1), ‖Q.coeff j‖ * ((n : ℝ) ^ j * ‖θ‖ ^ n) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Unit-disc root convergence for complex linear recurrences.** If every complex root `z` of
`E.charPoly` satisfies `‖z‖ < 1`, then every complex solution `u : ℕ → ℂ` of `E` converges to `0`.
-/
theorem tendsto_zero_of_isSolution_of_forall_norm_lt_one (E : LinearRecurrence ℂ)
    (hroots : ∀ z : ℂ, E.charPoly.IsRoot z → ‖z‖ < 1) {u : ℕ → ℂ} (hu : E.IsSolution u) :
    Tendsto u atTop (nhds 0) := by
  classical
  have hsplit : E.charPoly.Splits := IsAlgClosed.splits E.charPoly
  obtain ⟨P, _, hP⟩ :=
    (LinearRecurrence.isSolution_iff_exists_eq_sum_eval_mul_pow_of_ge_rootMultiplicity_zero
      E hsplit).mp hu
  set k₀ := E.charPoly.rootMultiplicity 0
  have hterm : ∀ θ ∈ E.charPoly.roots.toFinset.erase 0,
      Tendsto (fun n : ℕ ↦ (P θ).eval (n : ℂ) * θ ^ n) atTop (nhds 0) := by
    intro θ hθ
    have hθr : θ ∈ E.charPoly.roots := (Finset.mem_erase.mp hθ).2 |> Multiset.mem_toFinset.mp
    have hθ_root : E.charPoly.IsRoot θ :=
      (Polynomial.mem_roots E.charPoly_monic.ne_zero).mp hθr
    exact tendsto_eval_mul_pow_zero_of_norm_lt_one (P θ) (hroots θ hθ_root)
  have hsum : Tendsto (fun n : ℕ ↦
      ∑ θ ∈ E.charPoly.roots.toFinset.erase 0, (P θ).eval (n : ℂ) * θ ^ n) atTop (nhds 0) :=
    tendsto_finset_sum_zero (E.charPoly.roots.toFinset.erase 0) hterm
  refine hsum.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop k₀] with n hn
  exact (hP n hn).symm

/-- If every complex root `z` of `charPolyS S` satisfies `‖z‖ < 1`, then `subtractionSeq S`
converges to `1 / 2`. -/
theorem tendsto_subtractionSeq_half_of_forall_root_norm_lt_one {S : Finset ℕ}
    (hS : IsSubtractionSet S) (hroots : ∀ z : ℂ, (charPolyS S).IsRoot z → ‖z‖ < 1) :
    Tendsto (subtractionSeq S) atTop (nhds (1 / 2)) := by
  have hsol := isSolution_subtractionSeq_sub_half hS
  have hroots_rec : ∀ z : ℂ, (subtractionRecurrence S).charPoly.IsRoot z → ‖z‖ < 1 := by
    intro z hz
    exact hroots z ((isRoot_subtractionRecurrence_iff hS z).mp hz)
  have hC : Tendsto (fun n : ℕ ↦ ((subtractionSeq S n - 1 / 2 : ℝ) : ℂ)) atTop (nhds 0) :=
    tendsto_zero_of_isSolution_of_forall_norm_lt_one (subtractionRecurrence S) hroots_rec hsol
  have hre : Tendsto (fun n : ℕ ↦ subtractionSeq S n - 1 / 2) atTop (nhds 0) := by
    have hcomp := (Complex.continuous_re.continuousAt.tendsto).comp hC
    simpa only [Function.comp_def, Complex.ofReal_re, Complex.zero_re] using hcomp
  have hadd := hre.add (tendsto_const_nhds (x := (1 / 2 : ℝ)))
  simpa only [sub_add_cancel, zero_add] using hadd

/-! ### 6. GCD scaling reduction -/

/-- The greatest common divisor of all elements of `S : Finset ℕ`. -/
@[expose]
def gcdS (S : Finset ℕ) : ℕ :=
  S.gcd id

/-- Explicit formula for `gcdS`. -/
theorem gcdS_def (S : Finset ℕ) : gcdS S = S.gcd id :=
  rfl

/-- The reduced subtraction set obtained by dividing every element of `S` by `gcdS S`. -/
@[expose]
def divGcdS (S : Finset ℕ) : Finset ℕ :=
  S.image (· / gcdS S)

/-- Explicit formula for `divGcdS`. -/
theorem divGcdS_def (S : Finset ℕ) : divGcdS S = S.image (· / gcdS S) :=
  rfl

/-- `gcdS S` divides every element of `S`. -/
theorem gcdS_dvd_of_mem {S : Finset ℕ} {k : ℕ} (hk : k ∈ S) : gcdS S ∣ k :=
  Finset.gcd_dvd hk

/-- For every subtraction set `S`, `gcdS S` is strictly positive. -/
theorem gcdS_pos {S : Finset ℕ} (hS : IsSubtractionSet S) : 0 < gcdS S := by
  obtain ⟨k, hk⟩ := hS.nonempty
  have hdvd : gcdS S ∣ k := gcdS_dvd_of_mem hk
  have hk_pos : 0 < k := hS.pos_of_mem hk
  exact Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, zero_dvd_iff] at hdvd
    omega

/-- Dividing every element of a subtraction set `S` by `gcdS S` produces a subtraction set. -/
theorem IsSubtractionSet.divGcdS {S : Finset ℕ} (hS : IsSubtractionSet S) :
    IsSubtractionSet (divGcdS S) := by
  refine ⟨hS.nonempty.image _, fun k' hk' ↦ ?_⟩
  obtain ⟨k, hkS, rfl⟩ := Finset.mem_image.mp hk'
  have hdvd : gcdS S ∣ k := gcdS_dvd_of_mem hkS
  have hk_pos : 0 < k := hS.pos_of_mem hkS
  have hmul : gcdS S * (k / gcdS S) = k := Nat.mul_div_cancel' hdvd
  exact Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, mul_zero] at hmul
    omega

/-- After dividing by `gcdS S`, the reduced subtraction set `divGcdS S` has GCD equal to `1`. -/
theorem gcdS_divGcdS {S : Finset ℕ} (hS : IsSubtractionSet S) : gcdS (divGcdS S) = 1 := by
  set d := gcdS S
  set g := gcdS (divGcdS S)
  have hd_pos : 0 < d := gcdS_pos hS
  have hdg_dvd : d * g ∣ d := by
    refine Finset.dvd_gcd fun k hk ↦ ?_
    have hk_mem : k / d ∈ divGcdS S := Finset.mem_image_of_mem _ hk
    have hg_dvd : g ∣ k / d := gcdS_dvd_of_mem hk_mem
    have hd_dvd : d ∣ k := gcdS_dvd_of_mem hk
    calc
      d * g ∣ d * (k / d) := Nat.mul_dvd_mul_left d hg_dvd
      _ = k := Nat.mul_div_cancel' hd_dvd
  have hg_dvd_one : g ∣ 1 := (Nat.mul_dvd_mul_iff_left hd_pos).mp (by simpa [mul_one] using hdg_dvd)
  exact Nat.dvd_one.mp hg_dvd_one

private lemma injOn_div_gcdS (S : Finset ℕ) :
    Set.InjOn (· / gcdS S) (S : Set ℕ) := by
  intro a ha b hb hab
  dsimp only at hab
  have ha_dvd : gcdS S ∣ a := gcdS_dvd_of_mem ha
  have hb_dvd : gcdS S ∣ b := gcdS_dvd_of_mem hb
  calc
    a = gcdS S * (a / gcdS S) := (Nat.mul_div_cancel' ha_dvd).symm
    _ = gcdS S * (b / gcdS S) := by rw [hab]
    _ = b := Nat.mul_div_cancel' hb_dvd

/-- Dividing by `gcdS S` preserves the cardinality of a subtraction set `S`. -/
theorem divGcdS_card (S : Finset ℕ) :
    (divGcdS S).card = S.card :=
  Finset.card_image_of_injOn (injOn_div_gcdS S)

/-- The maximum element of `divGcdS S` equals `S.max' hS.nonempty / gcdS S`. -/
theorem divGcdS_max' {S : Finset ℕ} (hS : IsSubtractionSet S) :
    (divGcdS S).max' (hS.divGcdS).nonempty = S.max' hS.nonempty / gcdS S := by
  apply le_antisymm
  · rw [Finset.max'_le_iff]
    intro k' hk'
    obtain ⟨k, hkS, rfl⟩ := Finset.mem_image.mp hk'
    exact Nat.div_le_div_right (Finset.le_max' S k hkS)
  · exact Finset.le_max' (divGcdS S) _ (Finset.mem_image_of_mem _ (S.max'_mem hS.nonempty))

private lemma sub_div_gcdS {d k n : ℕ} (hd : 0 < d) (hdk : d ∣ k) (hkn : k ≤ n) :
    (n - k) / d = n / d - k / d := by
  obtain ⟨q, rfl⟩ := hdk
  rw [Nat.mul_div_right q hd]
  have hqd : q ≤ n / d := (Nat.le_div_iff_mul_le hd).mpr (by simpa [mul_comm] using hkn)
  have hmod : n % d < d := Nat.mod_lt n hd
  have hdecomp : n - d * q = d * (n / d - q) + n % d := by
    have hdivmod : n = d * (n / d) + n % d := (Nat.div_add_mod n d).symm
    have hmul : d * q ≤ d * (n / d) := Nat.mul_le_mul_left d hqd
    rw [Nat.mul_sub_left_distrib]
    omega
  rw [hdecomp, Nat.mul_add_div hd, Nat.div_eq_of_lt hmod, add_zero]

/-- Exact scaling invariance of `subtractionWinProb`: for all `n : ℕ`,
`subtractionWinProb S n = subtractionWinProb (divGcdS S) (n / gcdS S)`. -/
theorem subtractionWinProb_eq_divGcdS {S : Finset ℕ} (hS : IsSubtractionSet S) (n : ℕ) :
    subtractionWinProb S n = subtractionWinProb (divGcdS S) (n / gcdS S) := by
  set d := gcdS S
  have hd_pos : 0 < d := gcdS_pos hS
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    set valid := S.filter (fun k ↦ 0 < k ∧ k ≤ n)
    set valid' := (divGcdS S).filter (fun k' ↦ 0 < k' ∧ k' ≤ n / d)
    have hvalid_eq : valid.image (· / d) = valid' := by
      ext k'
      simp only [valid, valid', divGcdS, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨k, ⟨hkS, _, hkn⟩, rfl⟩
        have hdvd : d ∣ k := gcdS_dvd_of_mem hkS
        have hk'_pos : 0 < k / d := by
          have hmul : d * (k / d) = k := Nat.mul_div_cancel' hdvd
          have hk_pos : 0 < k := hS.pos_of_mem hkS
          exact Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hmul; omega
        exact ⟨⟨k, hkS, rfl⟩, hk'_pos, Nat.div_le_div_right hkn⟩
      · rintro ⟨⟨k, hkS, rfl⟩, _, hk'_le⟩
        have hdvd : d ∣ k := gcdS_dvd_of_mem hkS
        have hkn : k ≤ n := by
          have hmul := (Nat.le_div_iff_mul_le hd_pos).mp hk'_le
          rw [mul_comm, Nat.mul_div_cancel' hdvd] at hmul
          exact hmul
        exact ⟨k, ⟨hkS, hS.pos_of_mem hkS, hkn⟩, rfl⟩
    have hinj : Set.InjOn (· / d) (valid : Set ℕ) :=
      (injOn_div_gcdS S).mono (Finset.coe_subset.mpr (Finset.filter_subset _ S))
    have hcard_eq : valid.card = valid'.card := by
      rw [← hvalid_eq]
      exact (Finset.card_image_of_injOn hinj).symm
    have hempty_iff : valid = ∅ ↔ valid' = ∅ := by
      rw [← Finset.card_eq_zero, ← Finset.card_eq_zero, hcard_eq]
    rw [subtractionWinProb_eq, subtractionWinProb_eq]
    dsimp only
    change (if valid = ∅ then 0 else 1 - (1 / (valid.card : ℝ)) *
        ∑ k ∈ valid, subtractionWinProb S (n - k)) =
      (if valid' = ∅ then 0 else 1 - (1 / (valid'.card : ℝ)) *
        ∑ k' ∈ valid', subtractionWinProb (divGcdS S) (n / d - k'))
    by_cases h : valid = ∅
    · rw [ite_eq_left h, ite_eq_left (hempty_iff.mp h)]
    · rw [ite_eq_right h, ite_eq_right (fun h' ↦ h (hempty_iff.mpr h')), hcard_eq]
      congr 2
      rw [← hvalid_eq, Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_info := Finset.mem_filter.mp hk
      have hlt : n - k < n := by omega
      rw [ih (n - k) hlt, sub_div_gcdS hd_pos (gcdS_dvd_of_mem hk_info.1) hk_info.2.2]

/-- Exact scaling invariance of `subtractionSeq`: for all `n : ℕ`,
`subtractionSeq S n = subtractionSeq (divGcdS S) (n / gcdS S)`. -/
theorem subtractionSeq_eq_divGcdS {S : Finset ℕ} (hS : IsSubtractionSet S) (n : ℕ) :
    subtractionSeq S n = subtractionSeq (divGcdS S) (n / gcdS S) := by
  rw [← subtractionWinProb_eq_subtractionSeq hS n,
    ← subtractionWinProb_eq_subtractionSeq hS.divGcdS (n / gcdS S),
    subtractionWinProb_eq_divGcdS hS n]

/-- Convergence of `subtractionSeq S` is equivalent to convergence of the GCD-reduced sequence
`subtractionSeq (divGcdS S)`. -/
theorem tendsto_subtractionSeq_iff_divGcdS {S : Finset ℕ} (hS : IsSubtractionSet S) (L : ℝ) :
    Tendsto (subtractionSeq S) atTop (nhds L) ↔
      Tendsto (subtractionSeq (divGcdS S)) atTop (nhds L) := by
  have hd_pos : 0 < gcdS S := gcdS_pos hS
  constructor
  · intro h
    have hmul : Tendsto (fun n : ℕ ↦ gcdS S * n) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun n hn ↦ by nlinarith⟩
    have hcomp := h.comp hmul
    refine hcomp.congr fun n ↦ ?_
    simp only [Function.comp_apply, subtractionSeq_eq_divGcdS hS, Nat.mul_div_right n hd_pos]
  · intro h
    have hdiv : Tendsto (fun n : ℕ ↦ n / gcdS S) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨gcdS S * N, fun n hn ↦
        (Nat.le_div_iff_mul_le hd_pos).mpr (by simpa [mul_comm] using hn)⟩
    have hcomp := h.comp hdiv
    refine hcomp.congr fun n ↦ ?_
    simp only [Function.comp_apply, ← subtractionSeq_eq_divGcdS hS]

/-- Convergence of the `gcdS S`-strided subsequence `n ↦ subtractionSeq S (gcdS S * n)` is
equivalent to convergence of the full sequence `subtractionSeq S`. -/
theorem tendsto_subtractionSeq_mul_gcdS {S : Finset ℕ} (hS : IsSubtractionSet S) (L : ℝ) :
    Tendsto (fun n ↦ subtractionSeq S (gcdS S * n)) atTop (nhds L) ↔
      Tendsto (subtractionSeq S) atTop (nhds L) := by
  have hd_pos : 0 < gcdS S := gcdS_pos hS
  have heq : (fun n : ℕ ↦ subtractionSeq S (gcdS S * n)) = subtractionSeq (divGcdS S) := by
    ext n
    rw [subtractionSeq_eq_divGcdS hS, Nat.mul_div_right n hd_pos]
  rw [heq]
  exact (tendsto_subtractionSeq_iff_divGcdS hS L).symm

end Papers.arxiv_2405_19593
