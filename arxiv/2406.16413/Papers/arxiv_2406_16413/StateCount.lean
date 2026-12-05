module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Louis Marin, "Counting Polyominoes in a Rectangle b x h", arXiv:2406.16413 (v1),
https://arxiv.org/abs/2406.16413v1, EPTCS 403 (2024), pp. 145-149, DOI: 10.4204/EPTCS.403.30.
Original paper copyright (c) 2024 Louis Marin, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See README.md. -/

public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Data.Fintype.Pi
public import Papers.arxiv_2406_16413.StateSpace
public import TauCeti.Combinatorics.NoncrossingPartition.Catalan

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Bits
import TauCeti.Combinatorics.NoncrossingPartition.Basic

/-!
# Exact Enumeration of Automaton States $|Q_b|$ (Equation (1) and Figure 2)

This module proves Marin's exact closed-form state-count formula (Section 3, Equation (1)):
$$
  |Q_b| = 1 + \sum_{k=1}^{2^b - 1} C_{f(k)} \cdot 2^{\llbracket k \equiv 0 \bmod 2 \rrbracket}
    \cdot 2^{\llbracket k < 2^{b-1} \rrbracket},
$$
where $C_m = \mathrm{catalan}\,m$ is the $m$-th Catalan number and $f(k)$ is the number of
maximal runs of $1$'s in the binary expansion of $k$ (OEIS A069010).

We establish the formula in full generality for all $b \in \mathbb{N}$ by constructing an exact
bijection between the non-initial states of $Q_b$ with a given nonzero binary support $u$ and the
product of the noncrossing partitions of the maximal $1$-runs of $u$ (whose cardinality is
$C_{f(k)}$ by `TauCeti.NoncrossingPartition.card_eq_catalan`) with the allowed left/right
boundary-touching flag pairs $(l, r)$. We also derive the exact closed-form binomial sum for
$|Q_b|$ by grouping bit strings by their number of $1$-runs and verify all twelve values in
Marin's Figure 2 table for $b = 0, 1, \dots, 11$.

## Main declarations

- `binaryRunsOfOnes`: the function $f(k)$ counting maximal contiguous runs of
  $1$'s in the binary expansion of $k \in \mathbb{N}$ (OEIS A069010).
- `canonicalWordsWithSupportEquivNCP`, `card_canonicalWordsWithSupport`: bijection between
  canonical separated noncrossing row words of support $u$ and
  `TauCeti.NoncrossingPartition (rowRunStarts u)`, giving cardinality $C_{f(k)}$.
- `stateCountFormula`: the right-hand side of Equation (1).
- `card_automatonState_eq`: Marin's Equation (1),
  `Fintype.card (AutomatonState b) = stateCountFormula b`, proved for all $b \in \mathbb{N}$.
- `stateCountFormula_eq_dp`: exact dynamic-programming Catalan identity
  for $|Q_b|$ grouping binary strings by run count $m$, enabling instant verification of large $b$.
- `card_automatonState_figure2_table`: exact verification of Marin's
  Figure 2 table for $b = 0, \dots, 11$:
  `1, 2, 6, 16, 40, 99, 247, 625, 1605, 4178, 11006, 29292`.
- `IsLiteralBoundedValidStateTuple`, `card_literalBoundedAutomatonState_seven`: proves that under
  the literal $\lceil b/2 \rceil$-bounded *Non-crossing* condition (line 176), the canonical state
  count at $b = 7$ is $626 \neq 625$.

## Source correspondence

- `main.tex` (arXiv:2406.16413v1), Section 3 (lines 350–369):
  Equation (1) (`# of states of A_b`), OEIS A069010 run counter $f(k)$, and Figure 2 table for
  $b = 0, \dots, 11$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_16413

open Combinatorics.Grid

/-! ### Binary Runs of $1$'s (OEIS A069010) and Row Run Starts -/

section BinaryRuns

/-- The number $f(k)$ of maximal contiguous runs of $1$'s in the binary expansion of $k \in
\mathbb{N}$ (OEIS A069010): counts bit positions $j$ where bit $j$ is $1$ and bit $j + 1$ is $0$.
-/
def binaryRunsOfOnes (k : ℕ) : ℕ :=
  if h : k = 0 then 0
  else
    binaryRunsOfOnes (k / 2) + if k % 2 = 1 ∧ (k / 2) % 2 = 0 then 1 else 0
termination_by k
decreasing_by omega

/-- `binaryRunsOfOnes 0 = 0`. -/
@[simp, grind =] lemma binaryRunsOfOnes_zero : binaryRunsOfOnes 0 = 0 := by
  rw [binaryRunsOfOnes]
  simp

/-- Recursive step of `binaryRunsOfOnes` for $k > 0$. -/
lemma binaryRunsOfOnes_eq_div_add {k : ℕ} (hk : 0 < k) :
    binaryRunsOfOnes k =
      binaryRunsOfOnes (k / 2) + if k % 2 = 1 ∧ (k / 2) % 2 = 0 then 1 else 0 := by
  conv_lhs => rw [binaryRunsOfOnes]
  rw [dite_eq_right (Nat.ne_of_gt hk)]

/-- Big-endian binary decoding of a natural number $k < 2^b$ into a binary row word
$u : \mathrm{Fin}\,b \to \mathrm{Bool}$: column $i = 0$ is the most significant bit ($2^{b-1}$)
and column $i = b - 1$ is the least significant bit ($2^0$, parity $k \bmod 2$). -/
def rowOfNat (b k : ℕ) : Fin b → Bool :=
  fun i ↦ Nat.testBit k (b - 1 - i.1)

/-- Definitional unfolding of `rowOfNat`. -/
lemma rowOfNat_def (b k : ℕ) (i : Fin b) :
    rowOfNat b k i = Nat.testBit k (b - 1 - i.1) := rfl

/-- Big-endian binary encoding of a binary row word $u : \mathrm{Fin}\,b \to \mathrm{Bool}$ as a
natural number in $\{0, \dots, 2^b - 1\}$. -/
def natOfRow {b : ℕ} (u : Fin b → Bool) : ℕ :=
  ∑ i : Fin b, if u i = true then 2 ^ (b - 1 - i.1) else 0

/-- Definitional unfolding of `natOfRow`. -/
lemma natOfRow_def {b : ℕ} (u : Fin b → Bool) :
    natOfRow u = ∑ i : Fin b, if u i = true then 2 ^ (b - 1 - i.1) else 0 := rfl

/-- `natOfRow u < 2 ^ b`. -/
lemma natOfRow_lt {b : ℕ} (u : Fin b → Bool) : natOfRow u < 2 ^ b := by
  rw [natOfRow_def]
  have hle : ∑ i : Fin b, (if u i = true then 2 ^ (b - 1 - i.1) else 0) ≤
      ∑ i : Fin b, 2 ^ (b - 1 - i.1) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    split_ifs <;> simp
  have hsum : ∑ i : Fin b, 2 ^ (b - 1 - i.1) = ∑ j ∈ Finset.range b, 2 ^ j := by
    refine Finset.sum_bij (fun i _ ↦ b - 1 - i.1) ?_ ?_ ?_ ?_
    · intro i _; rw [Finset.mem_range]; omega
    · intro i _ j _ h; exact Fin.ext (by omega)
    · intro j hj
      rw [Finset.mem_range] at hj
      exact ⟨⟨b - 1 - j, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
    · intro i _; rfl
  have hgeom : ∀ n : ℕ, ∑ j ∈ Finset.range n, 2 ^ j + 1 = 2 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, pow_succ]
      omega
  have := hgeom b
  omega

/-- Bit extraction on `natOfRow u`: bit $j$ of `natOfRow u` is `u ⟨b - 1 - j, _⟩` for $j < b$,
and `false` for $j \ge b$. -/
lemma testBit_natOfRow {b : ℕ} (u : Fin b → Bool) (j : ℕ) :
    Nat.testBit (natOfRow u) j =
      if h : j < b then u ⟨b - 1 - j, by omega⟩ else false := by
  induction b generalizing j with
  | zero =>
    simp [natOfRow_def]
  | succ n ih =>
    let u' : Fin n → Bool := fun i ↦ u i.castSucc
    have hsplit : natOfRow u = 2 * natOfRow u' + if u (Fin.last n) = true then 1 else 0 := by
      rw [natOfRow_def, Fin.sum_univ_castSucc, natOfRow_def, Finset.mul_sum]
      have hlast : n + 1 - 1 - (Fin.last n).1 = 0 := by simp
      rw [hlast, pow_zero]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hexp : n + 1 - 1 - i.castSucc.1 = (n - 1 - i.1) + 1 := by
        simp only [Fin.val_castSucc]; omega
      rw [hexp, pow_succ']
      split_ifs <;> simp
    rw [hsplit]
    cases j with
    | zero =>
      simp only [Nat.zero_lt_succ, ↓reduceDIte, Nat.sub_zero, Nat.add_sub_cancel]
      have hfin : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = Fin.last n := rfl
      rw [hfin]
      cases hu : u (Fin.last n) <;> simp [Nat.testBit_zero]
    | succ j' =>
      have hbit : Nat.testBit (2 * natOfRow u' + if u (Fin.last n) = true then 1 else 0)
          (j' + 1) = Nat.testBit (natOfRow u') j' := by
        cases u (Fin.last n)
        · simp [Nat.testBit_succ, Nat.mul_div_cancel_left _ (by omega : 0 < 2)]
        · simp only [↓reduceIte]
          have hdiv : (2 * natOfRow u' + 1) / 2 = natOfRow u' := by omega
          rw [Nat.testBit_succ, hdiv]
      rw [hbit, ih u' j']
      by_cases hj' : j' < n
      · have hj : j' + 1 < n + 1 := by omega
        rw [dite_eq_left hj', dite_eq_left hj]
        simp only [u', Fin.castSucc_mk]
        congr 1
        exact Fin.ext (by dsimp only; omega)
      · have hj : ¬ j' + 1 < n + 1 := by omega
        rw [dite_eq_right hj', dite_eq_right hj]

/-- `rowOfNat b (natOfRow u) = u`. -/
@[simp, grind =] lemma rowOfNat_natOfRow {b : ℕ} (u : Fin b → Bool) :
    rowOfNat b (natOfRow u) = u := by
  funext i
  rw [rowOfNat_def, testBit_natOfRow, dite_eq_left (by omega)]
  congr 1
  exact Fin.ext (by dsimp only; omega)

/-- `natOfRow (rowOfNat b k) = k` whenever $k < 2^b$. -/
@[simp, grind =] lemma natOfRow_rowOfNat {b k : ℕ} (hk : k < 2 ^ b) :
    natOfRow (rowOfNat b k) = k := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [testBit_natOfRow]
  by_cases hj : j < b
  · rw [dite_eq_left hj, rowOfNat_def]
    congr 1; dsimp only; omega
  · rw [dite_eq_right hj]
    symm
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hk (Nat.pow_le_pow_right (by omega) (by omega)))

/-- For $0 < b$ and $k < 2^b$, the leftmost bit of `rowOfNat b k` is `false` iff $k < 2^{b-1}$. -/
lemma rowOfNat_zero_eq_false_iff {b k : ℕ} (hb : 0 < b) (hk : k < 2 ^ b) :
    rowOfNat b k ⟨0, hb⟩ = false ↔ k < 2 ^ (b - 1) := by
  rw [rowOfNat_def]
  simp only [Nat.sub_zero]
  have hpow : 2 ^ b = 2 * 2 ^ (b - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hb, pow_succ']
  have hdiv_lt : k / 2 ^ (b - 1) < 2 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]; omega
  have htb : k.testBit (b - 1) = decide ((k / 2 ^ (b - 1)) % 2 = 1) := by
    rw [Bool.eq_iff_iff, Nat.testBit, Nat.shiftRight_eq_div_pow]
    simp
  rw [htb, decide_eq_false_iff_not]
  constructor
  · intro hne
    have hzero : k / 2 ^ (b - 1) = 0 := by
      generalize k / 2 ^ (b - 1) = q at hdiv_lt hne ⊢
      omega
    exact (Nat.div_eq_zero_iff.mp hzero).resolve_left (Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos _))
  · intro hlt
    rw [Nat.div_eq_of_lt hlt]
    omega

/-- For $0 < b$, the rightmost bit of `rowOfNat b k` is `false` iff $k \equiv 0 \pmod 2$. -/
lemma rowOfNat_last_eq_false_iff {b k : ℕ} (hb : 0 < b) :
    rowOfNat b k ⟨b - 1, Nat.sub_lt hb Nat.one_pos⟩ = false ↔ k % 2 = 0 := by
  rw [rowOfNat_def]
  have h0 : b - 1 - (b - 1) = 0 := Nat.sub_self _
  rw [h0, Nat.testBit_zero]
  simp

/-- For $k < 2^b$, the number of maximal runs of $1$'s in `rowOfNat b k` equals
`binaryRunsOfOnes k`. -/
lemma card_rowRunStarts_rowOfNat {b k : ℕ} (hk : k < 2 ^ b) :
    (rowRunStarts (rowOfNat b k)).card = binaryRunsOfOnes k := by
  induction b generalizing k with
  | zero =>
    have hk0 : k = 0 := by simpa using hk
    subst hk0
    simp [rowRunStarts_def]
  | succ n ih =>
    by_cases hk0 : k = 0
    · subst hk0
      simp [rowRunStarts_def, rowOfNat_def]
    · have hkdiv : k / 2 < 2 ^ n := by
        rw [Nat.div_lt_iff_lt_mul (by omega : 0 < 2)]
        simpa [pow_succ] using hk
      have hbit_cast : ∀ i : Fin n,
          rowOfNat (n + 1) k i.castSucc = rowOfNat n (k / 2) i := by
        intro i
        rw [rowOfNat_def, rowOfNat_def]
        have hexp : n + 1 - 1 - i.castSucc.1 = (n - 1 - i.1) + 1 := by
          simp only [Fin.val_castSucc]; omega
        rw [hexp, Nat.testBit_succ]
      let S := rowRunStarts (rowOfNat (n + 1) k)
      have hsplit : S.card =
          (S.filter fun i : Fin (n + 1) ↦ i.1 < n).card +
          (S.filter fun i : Fin (n + 1) ↦ ¬ i.1 < n).card :=
        (Finset.card_filter_add_card_filter_not (s := S) (fun i : Fin (n + 1) ↦ i.1 < n)).symm
      have hleft : (S.filter fun i : Fin (n + 1) ↦ i.1 < n).card =
          (rowRunStarts (rowOfNat n (k / 2))).card := by
        refine Finset.card_bij (fun i hi ↦ (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin n)) ?_ ?_ ?_
        · intro i hi
          have ⟨hS, hlt⟩ := Finset.mem_filter.mp hi
          rw [mem_rowRunStarts] at hS ⊢
          have hieq : i = (⟨i.1, hlt⟩ : Fin n).castSucc := Fin.ext rfl
          refine ⟨by rw [← hbit_cast ⟨i.1, hlt⟩, ← hieq]; exact hS.1, fun hpos ↦ ?_⟩
          have hprev := hS.2 hpos
          have hpeq : (⟨i.1 - 1, by omega⟩ : Fin (n + 1)) =
              (⟨i.1 - 1, by omega⟩ : Fin n).castSucc := Fin.ext rfl
          rw [← hbit_cast ⟨i.1 - 1, by omega⟩, ← hpeq]
          exact hprev
        · intro i _ j _ h
          exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro j hj
          rw [mem_rowRunStarts] at hj
          refine ⟨j.castSucc, Finset.mem_filter.mpr ⟨?_, j.2⟩, Fin.ext rfl⟩
          rw [mem_rowRunStarts]
          refine ⟨by rw [hbit_cast j]; exact hj.1, fun hpos ↦ ?_⟩
          have hprev := hj.2 hpos
          have hpeq : (⟨j.castSucc.1 - 1, by omega⟩ : Fin (n + 1)) =
              (⟨j.1 - 1, by omega⟩ : Fin n).castSucc := Fin.ext rfl
          rw [hpeq, hbit_cast]
          exact hprev
      have hright : (S.filter fun i : Fin (n + 1) ↦ ¬ i.1 < n).card =
          if k % 2 = 1 ∧ (k / 2) % 2 = 0 then 1 else 0 := by
        have hlast_mem : Fin.last n ∈ S ↔ k % 2 = 1 ∧ (k / 2) % 2 = 0 := by
          rw [mem_rowRunStarts, rowOfNat_def]
          have h0 : n + 1 - 1 - (Fin.last n).1 = 0 := by simp
          rw [h0, Nat.testBit_zero]
          cases n with
          | zero =>
            have hk1 : k = 1 := by simp at hk; omega
            subst hk1; simp
          | succ m =>
            have hpos : 0 < (Fin.last (m + 1)).1 := by simp
            have hprev_bit :
                rowOfNat (m + 2) k ⟨(Fin.last (m + 1)).1 - 1, by simp⟩ =
                  decide ((k / 2) % 2 = 1) := by
              rw [rowOfNat_def]
              have h1' : m + 2 - 1 - ((Fin.last (m + 1)).1 - 1) = 1 := by simp
              rw [h1', Nat.testBit_succ, Nat.testBit_zero]
            constructor
            · rintro ⟨h1, h2⟩
              have hprev := h2 hpos
              rw [hprev_bit, decide_eq_false_iff_not] at hprev
              have h1' : k % 2 = 1 := by simpa using h1
              omega
            · rintro ⟨h1, h2⟩
              refine ⟨by simpa using h1, fun _ ↦ ?_⟩
              rw [hprev_bit, decide_eq_false_iff_not]
              omega
        by_cases hcond : k % 2 = 1 ∧ (k / 2) % 2 = 0
        · rw [ite_eq_left hcond]
          have hfilt : S.filter (fun i : Fin (n + 1) ↦ ¬ i.1 < n) = {Fin.last n} := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_singleton]
            constructor
            · rintro ⟨_, hge⟩; exact Fin.ext (by simp; omega)
            · rintro rfl; exact ⟨hlast_mem.mpr hcond, by simp⟩
          rw [hfilt, Finset.card_singleton]
        · rw [ite_eq_right hcond]
          have hfilt : S.filter (fun i : Fin (n + 1) ↦ ¬ i.1 < n) = ∅ := by
            ext i
            simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_not]
            intro hiS
            by_contra hge
            have hieq : i = Fin.last n := Fin.ext (by simp; omega)
            subst hieq
            exact hcond (hlast_mem.mp hiS)
          rw [hfilt, Finset.card_empty]
      rw [hsplit, hleft, hright, ih hkdiv, binaryRunsOfOnes_eq_div_add (Nat.pos_of_ne_zero hk0)]

end BinaryRuns

/-! ### Bijection Between Canonical Noncrossing Row Words and `TauCeti.NoncrossingPartition` -/

section NoncrossingWordsBijection

/-- The binary support `u : Fin b → Bool` of a row-state word $w$: `true` iff $w_i \neq 0$. -/
def RowWord.support {b : ℕ} (w : RowWord b) : Fin b → Bool :=
  fun i ↦ decide ((w i).1 ≠ 0)

/-- Definitional unfolding of `RowWord.support`. -/
lemma RowWord.support_def {b : ℕ} (w : RowWord b) (i : Fin b) :
    w.support i = decide ((w i).1 ≠ 0) := rfl

@[simp, grind =] lemma RowWord.support_eq_true_iff {b : ℕ} {w : RowWord b} {i : Fin b} :
    w.support i = true ↔ (w i).1 ≠ 0 := by
  simp [RowWord.support_def]

@[simp, grind =] lemma RowWord.support_eq_false_iff {b : ℕ} {w : RowWord b} {i : Fin b} :
    w.support i = false ↔ (w i).1 = 0 := by
  simp [RowWord.support_def]

/-- In a separated row-state word $w$, every selected position $i$ carries the same label as
`runStartOf w.support i _`. -/
lemma RowWord.IsSeparated.apply_eq_runStart {b : ℕ} {w : RowWord b} (hsep : w.IsSeparated)
    (i : Fin b) (hi : w.support i = true) :
    w i = w (runStartOf w.support i hi) := by
  let r := runStartOf w.support i hi
  have hrle : r ≤ i := (runStartOf_mem_and_le w.support i hi).2
  have hall : ∀ k : Fin b, r ≤ k → k ≤ i → w.support k = true :=
    fun k h1 h2 ↦ runStartOf_all_true w.support i hi h1 h2
  suffices ∀ d (k : Fin b), k.1 = r.1 + d → k ≤ i → w k = w r by
    exact this (i.1 - r.1) i (by have : r.1 ≤ i.1 := hrle; omega) le_rfl
  intro d
  induction d with
  | zero =>
    intro k hk _
    exact congrArg w (Fin.ext (by omega))
  | succ d ih =>
    intro k hk hki
    let prev : Fin b := ⟨r.1 + d, by omega⟩
    have hprev_le_k : prev ≤ k := by change r.1 + d ≤ k.1; omega
    have hr_le_prev : r ≤ prev := by change r.1 ≤ r.1 + d; omega
    have hprev_eq : w prev = w r := ih prev rfl (le_trans hprev_le_k hki)
    have hprev_nz : (w prev).1 ≠ 0 :=
      RowWord.support_eq_true_iff.mp (hall prev hr_le_prev (le_trans hprev_le_k hki))
    have hk_nz : (w k).1 ≠ 0 :=
      RowWord.support_eq_true_iff.mp (hall k (le_trans hr_le_prev hprev_le_k) hki)
    exact (hsep prev k (by change r.1 + d + 1 = k.1; omega) hprev_nz hk_nz).symm.trans hprev_eq

/-! #### Modular Helpers for the Noncrossing-Partition Bijection -/

/-- The minimum element of the part of a noncrossing partition $\pi$ containing run start $r$. -/
noncomputable def ncpPartMin {b : ℕ} {u : Fin b → Bool}
    (π : TauCeti.NoncrossingPartition (rowRunStarts u)) (r : Fin b) (hr : r ∈ rowRunStarts u) :
    Fin b :=
  (π.1.part r).min' (π.1.part_nonempty.mpr hr)

/-- The set of minimum elements of all parts of $\pi$. -/
noncomputable def ncpPartMinSet {b : ℕ} {u : Fin b → Bool}
    (π : TauCeti.NoncrossingPartition (rowRunStarts u)) : Finset (Fin b) :=
  (rowRunStarts u).attach.image fun r ↦ ncpPartMin π r.1 r.2

lemma ncpPartMinSet_subset {b : ℕ} {u : Fin b → Bool}
    (π : TauCeti.NoncrossingPartition (rowRunStarts u)) :
    ncpPartMinSet π ⊆ rowRunStarts u := by
  intro x hx
  simp only [ncpPartMinSet, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hx
  obtain ⟨r, hr, rfl⟩ := hx
  exact π.1.part_subset r (Finset.min'_mem _ _)

/-- The canonical $1$-based component label assigned to run start $r$ by $\pi$, determined by the
rank of the minimum element of its part among all part minima. -/
noncomputable def ncpLabelOfRun {b : ℕ} {u : Fin b → Bool}
    (π : TauCeti.NoncrossingPartition (rowRunStarts u)) (r : Fin b) (hr : r ∈ rowRunStarts u) :
    Fin (maxCompLabel b + 1) :=
  let m := ncpPartMin π r hr
  let cnt := ((ncpPartMinSet π).filter fun x ↦ x < m).card
  have hm_mem : m ∈ ncpPartMinSet π :=
    Finset.mem_image.mpr ⟨⟨r, hr⟩, Finset.mem_attach _ _, rfl⟩
  have hlt : cnt < (ncpPartMinSet π).card := by
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.filter_subset _ _, fun heq ↦ ?_⟩
    have : m ∈ (ncpPartMinSet π).filter fun x ↦ x < m := by rw [heq]; exact hm_mem
    exact lt_irrefl m (Finset.mem_filter.mp this).2
  have hle : (ncpPartMinSet π).card ≤ maxCompLabel b :=
    le_trans (Finset.card_le_card (ncpPartMinSet_subset π)) (card_rowRunStarts_le_maxCompLabel u)
  ⟨cnt + 1, Nat.succ_lt_succ (lt_of_lt_of_le hlt hle)⟩

lemma ncpPartMin_eq_iff {b : ℕ} {u : Fin b → Bool}
    (π : TauCeti.NoncrossingPartition (rowRunStarts u))
    {r₁ r₂ : Fin b} (hr₁ : r₁ ∈ rowRunStarts u) (hr₂ : r₂ ∈ rowRunStarts u) :
    ncpPartMin π r₁ hr₁ = ncpPartMin π r₂ hr₂ ↔ π.1.part r₁ = π.1.part r₂ := by
  constructor
  · intro hmin
    have hm1 : ncpPartMin π r₁ hr₁ ∈ π.1.part r₁ := Finset.min'_mem _ _
    have hm2 : ncpPartMin π r₁ hr₁ ∈ π.1.part r₂ := hmin ▸ Finset.min'_mem _ _
    have h1 := π.1.part_eq_of_mem (π.1.part_mem.mpr hr₁) hm1
    have h2 := π.1.part_eq_of_mem (π.1.part_mem.mpr hr₂) hm2
    exact h1.symm.trans h2
  · intro hpart
    simp only [ncpPartMin, hpart]

lemma ncpLabelOfRun_eq_iff {b : ℕ} {u : Fin b → Bool}
    (π : TauCeti.NoncrossingPartition (rowRunStarts u))
    {r₁ r₂ : Fin b} (hr₁ : r₁ ∈ rowRunStarts u) (hr₂ : r₂ ∈ rowRunStarts u) :
    ncpLabelOfRun π r₁ hr₁ = ncpLabelOfRun π r₂ hr₂ ↔ π.1.part r₁ = π.1.part r₂ := by
  rw [← ncpPartMin_eq_iff π hr₁ hr₂]
  set m₁ := ncpPartMin π r₁ hr₁
  set m₂ := ncpPartMin π r₂ hr₂
  have hm₁ : m₁ ∈ ncpPartMinSet π := Finset.mem_image.mpr ⟨⟨r₁, hr₁⟩, Finset.mem_attach _ _, rfl⟩
  have hm₂ : m₂ ∈ ncpPartMinSet π := Finset.mem_image.mpr ⟨⟨r₂, hr₂⟩, Finset.mem_attach _ _, rfl⟩
  constructor
  · intro hlab
    have hcard : ((ncpPartMinSet π).filter fun x ↦ x < m₁).card =
        ((ncpPartMinSet π).filter fun x ↦ x < m₂).card := by
      have hval := congrArg Fin.val hlab
      dsimp only [ncpLabelOfRun] at hval
      exact Nat.add_right_cancel hval
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hssub : (ncpPartMinSet π).filter (· < m₁) ⊂ (ncpPartMinSet π).filter (· < m₂) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun x hx ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,
          lt_trans (Finset.mem_filter.mp hx).2 hlt⟩, fun heq ↦ ?_⟩
        have : m₁ ∈ (ncpPartMinSet π).filter (· < m₂) := Finset.mem_filter.mpr ⟨hm₁, hlt⟩
        rw [← heq] at this
        exact lt_irrefl m₁ (Finset.mem_filter.mp this).2
      exact (ne_of_lt (Finset.card_lt_card hssub)) hcard
    · have hssub : (ncpPartMinSet π).filter (· < m₂) ⊂ (ncpPartMinSet π).filter (· < m₁) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun x hx ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,
          lt_trans (Finset.mem_filter.mp hx).2 hgt⟩, fun heq ↦ ?_⟩
        have : m₂ ∈ (ncpPartMinSet π).filter (· < m₁) := Finset.mem_filter.mpr ⟨hm₂, hgt⟩
        rw [← heq] at this
        exact lt_irrefl m₂ (Finset.mem_filter.mp this).2
      exact (ne_of_gt (Finset.card_lt_card hssub)) hcard
  · intro heq
    apply Fin.ext
    change ((ncpPartMinSet π).filter fun x ↦ x < m₁).card + 1 =
      ((ncpPartMinSet π).filter fun x ↦ x < m₂).card + 1
    rw [heq]

/-- The canonical separated noncrossing row-state word with support $u$ associated to a noncrossing
partition $\pi$ of `rowRunStarts u`. -/
noncomputable def wordOfNCP {b : ℕ} {u : Fin b → Bool}
    (π : TauCeti.NoncrossingPartition (rowRunStarts u)) : RowWord b :=
  fun i ↦
    if hi : u i = true then
      ncpLabelOfRun π (runStartOf u i hi) (runStartOf_mem_and_le u i hi).1
    else ⟨0, Nat.zero_lt_succ _⟩

lemma wordOfNCP_support {b : ℕ} {u : Fin b → Bool}
    (π : TauCeti.NoncrossingPartition (rowRunStarts u)) : (wordOfNCP π).support = u := by
  funext i
  rw [RowWord.support_def, wordOfNCP]
  by_cases hi : u i = true
  · rw [dite_eq_left hi, hi]
    simp [ncpLabelOfRun]
  · rw [dite_eq_right hi]
    cases hu : u i <;> simp_all

lemma wordOfNCP_isSeparated {b : ℕ} {u : Fin b → Bool}
    (π : TauCeti.NoncrossingPartition (rowRunStarts u)) : (wordOfNCP π).IsSeparated := by
  intro i j hij hwi hwj
  have hui : u i = true := by
    have := RowWord.support_eq_true_iff.mpr hwi; rwa [wordOfNCP_support π] at this
  have huj : u j = true := by
    have := RowWord.support_eq_true_iff.mpr hwj; rwa [wordOfNCP_support π] at this
  have hrun_eq : runStartOf u i hui = runStartOf u j huj := runStartOf_eq_of_succ hij hui huj
  change (if hi : u i = true then _ else _) = (if hj : u j = true then _ else _)
  rw [dite_eq_left hui, dite_eq_left huj]
  congr 1

lemma wordOfNCP_isNoncrossing {b : ℕ} {u : Fin b → Bool}
    (π : TauCeti.NoncrossingPartition (rowRunStarts u)) : (wordOfNCP π).IsNoncrossing := by
  intro i k j l hik hkj hjl hwi hwk hwij hwkl
  have hui : u i = true := by
    have := RowWord.support_eq_true_iff.mpr hwi; rwa [wordOfNCP_support π] at this
  have huk : u k = true := by
    have := RowWord.support_eq_true_iff.mpr hwk; rwa [wordOfNCP_support π] at this
  have huj : u j = true := by
    have := RowWord.support_eq_true_iff.mpr (hwij ▸ hwi); rwa [wordOfNCP_support π] at this
  have hul : u l = true := by
    have := RowWord.support_eq_true_iff.mpr (hwkl ▸ hwk); rwa [wordOfNCP_support π] at this
  set ri := runStartOf u i hui
  set rk := runStartOf u k huk
  set rj := runStartOf u j huj
  set rl := runStartOf u l hul
  have hri_le : ri ≤ rk :=
    le_runStartOf huk (runStartOf_mem_and_le u i hui).1
      (le_of_lt (lt_of_le_of_lt (runStartOf_mem_and_le u i hui).2 hik))
  have hrk_le : rk ≤ rj :=
    le_runStartOf huj (runStartOf_mem_and_le u k huk).1
      (le_of_lt (lt_of_le_of_lt (runStartOf_mem_and_le u k huk).2 hkj))
  have hrj_le : rj ≤ rl :=
    le_runStartOf hul (runStartOf_mem_and_le u j huj).1
      (le_of_lt (lt_of_le_of_lt (runStartOf_mem_and_le u j huj).2 hjl))
  have hwij' : ncpLabelOfRun π ri (runStartOf_mem_and_le u i hui).1 =
      ncpLabelOfRun π rj (runStartOf_mem_and_le u j huj).1 := by
    simpa [wordOfNCP, dite_eq_left hui, dite_eq_left huj] using hwij
  have hwkl' : ncpLabelOfRun π rk (runStartOf_mem_and_le u k huk).1 =
      ncpLabelOfRun π rl (runStartOf_mem_and_le u l hul).1 := by
    simpa [wordOfNCP, dite_eq_left huk, dite_eq_left hul] using hwkl
  rw [ncpLabelOfRun_eq_iff] at hwij' hwkl'
  have hgoal : π.1.part ri = π.1.part rk := by
    by_cases h1 : ri = rk
    · rw [h1]
    · by_cases h2 : rk = rj
      · rw [hwij', h2]
      · by_cases h3 : rj = rl
        · rw [hwij', h3, ← hwkl']
        · exact π.2.part_eq_part (runStartOf_mem_and_le u i hui).1 (runStartOf_mem_and_le u k huk).1
            hwij' hwkl' (lt_of_le_of_ne hri_le h1) (lt_of_le_of_ne hrk_le h2)
            (lt_of_le_of_ne hrj_le h3)
  simp only [wordOfNCP, dite_eq_left hui, dite_eq_left huk]
  exact (ncpLabelOfRun_eq_iff π _ _).mpr hgoal

lemma wordOfNCP_isCanonical {b : ℕ} {u : Fin b → Bool}
    (π : TauCeti.NoncrossingPartition (rowRunStarts u)) : (wordOfNCP π).IsCanonical := by
  intro i m hm1 hm2
  have hnz : (wordOfNCP π i).1 ≠ 0 := by omega
  have hui : u i = true := by
    have := RowWord.support_eq_true_iff.mpr hnz; rwa [wordOfNCP_support π] at this
  set ri := runStartOf u i hui
  set mi := ncpPartMin π ri (runStartOf_mem_and_le u i hui).1
  set S := (ncpPartMinSet π).filter fun x ↦ x < mi
  have hm2' : m < S.card + 1 := by
    simpa [wordOfNCP, dite_eq_left hui, ncpLabelOfRun] using hm2
  have hmlt : m - 1 < S.card := by omega
  let L := S.sort (· ≤ ·)
  have hlen : L.length = S.card := Finset.length_sort _
  let x : Fin b := L[m - 1]'(hlen.symm ▸ hmlt)
  have hxS : x ∈ S := (Finset.mem_sort _).mp (List.getElem_mem _)
  have hxM : x ∈ ncpPartMinSet π := (Finset.mem_filter.mp hxS).1
  have hxlt : x < mi := (Finset.mem_filter.mp hxS).2
  have hxstart : x ∈ rowRunStarts u := ncpPartMinSet_subset π hxM
  have hux : u x = true := (mem_rowRunStarts.mp hxstart).1
  have hmi_le_ri : mi ≤ ri :=
    Finset.min'_le _ _ (π.1.mem_part_self.mpr (runStartOf_mem_and_le u i hui).1)
  have hx_lt_i : x < i := lt_of_lt_of_le (lt_of_lt_of_le hxlt hmi_le_ri)
    (runStartOf_mem_and_le u i hui).2
  have hx_is_min : ncpPartMin π x hxstart = x := by
    simp only [ncpPartMinSet, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hxM
    obtain ⟨r, hr, hrx⟩ := hxM
    have hmem_part : x ∈ π.1.part r := hrx ▸ Finset.min'_mem _ _
    have hpeq : π.1.part x = π.1.part r :=
      π.1.part_eq_of_mem (π.1.part_mem.mpr hr) hmem_part
    simp only [ncpPartMin, hpeq]
    exact hrx
  refine ⟨x, hx_lt_i, ?_⟩
  have hwx : (wordOfNCP π x).1 = ((ncpPartMinSet π).filter fun y ↦ y < x).card + 1 := by
    simp only [wordOfNCP, dite_eq_left hux, runStartOf_self hxstart, ncpLabelOfRun, hx_is_min]
  rw [hwx]
  have hfilt_eq : (ncpPartMinSet π).filter (· < x) = S.filter (· < x) := by
    ext y
    simp only [S, Finset.mem_filter]
    exact ⟨fun ⟨hy, hyx⟩ ↦ ⟨⟨hy, lt_trans hyx hxlt⟩, hyx⟩, fun ⟨⟨hy, _⟩, hyx⟩ ↦ ⟨hy, hyx⟩⟩
  rw [hfilt_eq]
  have hsorted : L.Pairwise (· < ·) :=
    List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦
      lt_of_le_of_ne
        (List.pairwise_iff_getElem.mp (Finset.pairwise_sort S (· ≤ ·)) i j hi hj hij)
        (List.pairwise_iff_getElem.mp (Finset.sort_nodup S (· ≤ ·)) i j hi hj hij)
  have hcard_eq : (S.filter (· < x)).card = m - 1 := by
    have hbij : (S.filter (· < x)).card = (Finset.range (m - 1)).card := by
      refine Finset.card_bij (fun y _ ↦ L.idxOf y) ?_ ?_ ?_
      · intro y hy
        simp only [Finset.mem_filter] at hy
        have hyL : y ∈ L := (Finset.mem_sort _).mpr hy.1
        have hidx_lt : L.idxOf y < L.length := List.idxOf_lt_length_of_mem hyL
        rw [Finset.mem_range]
        by_contra hge
        have hle : m - 1 ≤ L.idxOf y := Nat.le_of_not_lt hge
        rcases eq_or_lt_of_le hle with heq | hlt
        · have hy_eq : y = x := by
            simp [x, heq]
          exact lt_irrefl x (hy_eq ▸ hy.2)
        · have hx_lt_y : x < y := by
            have := List.pairwise_iff_getElem.mp hsorted (m - 1) (L.idxOf y)
              (hlen.symm ▸ hmlt) hidx_lt hlt
            rwa [List.getElem_idxOf hidx_lt] at this
          exact lt_asymm hy.2 hx_lt_y
      · intro y hy z hz hyz
        have hyL : y ∈ L := (Finset.mem_sort _).mpr (Finset.mem_filter.mp hy).1
        have hzL : z ∈ L := (Finset.mem_sort _).mpr (Finset.mem_filter.mp hz).1
        have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hyL)
        have h2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hzL)
        have h3 : L[L.idxOf y]'(List.idxOf_lt_length_of_mem hyL) =
            L[L.idxOf z]'(List.idxOf_lt_length_of_mem hzL) := by simp [hyz]
        rw [h1, h2] at h3
        exact h3
      · intro k hk
        rw [Finset.mem_range] at hk
        have hkL : k < L.length := lt_trans hk (hlen.symm ▸ hmlt)
        let y := L[k]'hkL
        have hyS : y ∈ S := (Finset.mem_sort _).mp (List.getElem_mem hkL)
        have hyx : y < x := List.pairwise_iff_getElem.mp hsorted k (m - 1) hkL (hlen.symm ▸ hmlt) hk
        exact ⟨y, Finset.mem_filter.mpr ⟨hyS, hyx⟩, (Finset.sort_nodup _ _).idxOf_getElem k hkL⟩
    rw [hbij, Finset.card_range]
  rw [hcard_eq]; omega

lemma sub_one_lt_maxCompLabel {b : ℕ} (w : RowWord b) (i : Fin b) :
    (w i).1 - 1 < maxCompLabel b := by
  have hi : i.1 < b := i.2
  have hw : (w i).1 < (b + 1) / 2 + 1 := (w i).2
  change (w i).1 - 1 < (b + 1) / 2
  omega

/-- Two canonical row-state words with the same zero positions and the same kernel on nonzero
positions are equal. -/
lemma rowWord_eq_of_same_kernel {b : ℕ} {w w' : RowWord b}
    (hw : w.IsCanonical) (hw' : w'.IsCanonical)
    (hzero : ∀ i : Fin b, (w' i).1 = 0 ↔ (w i).1 = 0)
    (hker : ∀ i j : Fin b, (w i).1 ≠ 0 → (w j).1 ≠ 0 → (w' i = w' j ↔ w i = w j)) :
    w' = w := by
  classical
  apply RowWord.eq_of_equiv_of_isCanonical _ hw' hw
  let dom := (Finset.univ.filter fun i : Fin b ↦ (w' i).1 ≠ 0).image
    (fun i ↦ (⟨(w' i).1 - 1, sub_one_lt_maxCompLabel w' i⟩ : Fin (maxCompLabel b)))
  let img := (Finset.univ.filter fun i : Fin b ↦ (w i).1 ≠ 0).image
    (fun i ↦ (⟨(w i).1 - 1, sub_one_lt_maxCompLabel w i⟩ : Fin (maxCompLabel b)))
  have hex_dom : ∀ a ∈ dom, ∃ i : Fin b, (w' i).1 = a.1 + 1 := by
    intro a ha
    simp only [dom, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    obtain ⟨i, hne, rfl⟩ := ha
    exact ⟨i, by dsimp only; omega⟩
  let fdom (a : dom) : Fin (maxCompLabel b) :=
    let i := Classical.choose (hex_dom a.1 a.2)
    ⟨(w i).1 - 1, sub_one_lt_maxCompLabel w i⟩
  have hfdom_mem : ∀ a : dom, fdom a ∈ img := by
    intro a
    let i := Classical.choose (hex_dom a.1 a.2)
    have hi : (w' i).1 = a.1.1 + 1 := Classical.choose_spec (hex_dom a.1 a.2)
    have hwi : (w i).1 ≠ 0 := fun h0 ↦ by have := (hzero i).mpr h0; omega
    exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwi⟩, rfl⟩
  have hfdom_inj : Function.Injective fdom := by
    intro a₁ a₂ heq
    let i₁ := Classical.choose (hex_dom a₁.1 a₁.2)
    let i₂ := Classical.choose (hex_dom a₂.1 a₂.2)
    have hi₁ : (w' i₁).1 = a₁.1.1 + 1 := Classical.choose_spec (hex_dom a₁.1 a₁.2)
    have hi₂ : (w' i₂).1 = a₂.1.1 + 1 := Classical.choose_spec (hex_dom a₂.1 a₂.2)
    have hwi₁ : (w i₁).1 ≠ 0 := fun h0 ↦ by have := (hzero i₁).mpr h0; omega
    have hwi₂ : (w i₂).1 ≠ 0 := fun h0 ↦ by have := (hzero i₂).mpr h0; omega
    have hweq : w i₁ = w i₂ := Fin.ext (by
      have hval : (w i₁).1 - 1 = (w i₂).1 - 1 := congrArg Fin.val heq
      omega)
    have hw'eq : w' i₁ = w' i₂ := (hker i₁ i₂ hwi₁ hwi₂).mpr hweq
    exact Subtype.ext (Fin.ext (by have := congrArg Fin.val hw'eq; omega))
  have hfdom_surj : ∀ b' ∈ img, ∃ a : dom, fdom a = b' := by
    intro b' hb'
    simp only [img, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hb'
    obtain ⟨j, hwj, rfl⟩ := hb'
    have hw'j : (w' j).1 ≠ 0 := fun h0 ↦ hwj ((hzero j).mp h0)
    let a : dom := ⟨⟨(w' j).1 - 1, sub_one_lt_maxCompLabel w' j⟩,
      Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw'j⟩, rfl⟩⟩
    refine ⟨a, ?_⟩
    let i := Classical.choose (hex_dom a.1 a.2)
    have hi : (w' i).1 = a.1.1 + 1 := Classical.choose_spec (hex_dom a.1 a.2)
    have hwi : (w i).1 ≠ 0 := fun h0 ↦ by have := (hzero i).mpr h0; omega
    have hw'eq : w' i = w' j := Fin.ext (by dsimp [a] at hi; omega)
    have hweq : w i = w j := (hker i j hwi hwj).mp hw'eq
    exact Fin.ext (by dsimp only [fdom]; rw [hweq])
  let e_used : dom ≃ img :=
    Equiv.ofBijective (fun a ↦ ⟨fdom a, hfdom_mem a⟩)
      ⟨fun _ _ h ↦ hfdom_inj (congrArg Subtype.val h),
       fun ⟨y, hy⟩ ↦ let ⟨a, ha⟩ := hfdom_surj y hy; ⟨a, Subtype.ext ha⟩⟩
  have hcard_eq : dom.card = img.card := by simpa using Fintype.card_congr e_used
  have hcard_compl : (domᶜ : Finset (Fin (maxCompLabel b))).card =
      (imgᶜ : Finset (Fin (maxCompLabel b))).card := by
    rw [Finset.card_compl, Finset.card_compl, hcard_eq]
  let e_unused : (domᶜ : Finset (Fin (maxCompLabel b))) ≃
      (imgᶜ : Finset (Fin (maxCompLabel b))) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hcard_compl])
  let σ : Equiv.Perm (Fin (maxCompLabel b)) :=
    { toFun := fun a ↦ if ha : a ∈ dom then (e_used ⟨a, ha⟩).1
        else (e_unused ⟨a, Finset.mem_compl.mpr ha⟩).1
      invFun := fun y ↦ if hy : y ∈ img then (e_used.symm ⟨y, hy⟩).1
        else (e_unused.symm ⟨y, Finset.mem_compl.mpr hy⟩).1
      left_inv := fun a ↦ by
        dsimp only
        by_cases ha : a ∈ dom
        · rw [dite_eq_left ha, dite_eq_left (e_used ⟨a, ha⟩).2]; simp
        · have hnot : (e_unused ⟨a, Finset.mem_compl.mpr ha⟩).1 ∉ img :=
            Finset.mem_compl.mp (e_unused ⟨a, Finset.mem_compl.mpr ha⟩).2
          rw [dite_eq_right ha, dite_eq_right hnot]; simp
      right_inv := fun y ↦ by
        dsimp only
        by_cases hy : y ∈ img
        · rw [dite_eq_left hy, dite_eq_left (e_used.symm ⟨y, hy⟩).2]; simp
        · have hnot : (e_unused.symm ⟨y, Finset.mem_compl.mpr hy⟩).1 ∉ dom :=
            Finset.mem_compl.mp (e_unused.symm ⟨y, Finset.mem_compl.mpr hy⟩).2
          rw [dite_eq_right hy, dite_eq_right hnot]; simp }
  refine RowWord.equiv_iff_exists_perm.mpr ⟨σ, fun i ↦ ?_⟩
  by_cases h0 : (w' i).1 = 0
  · rw [applyLabelPerm_def, dite_eq_left h0]
    exact Fin.ext ((hzero i).mp h0)
  · have hwi : (w i).1 ≠ 0 := fun h ↦ h0 ((hzero i).mpr h)
    let a : Fin (maxCompLabel b) := ⟨(w' i).1 - 1, sub_one_lt_maxCompLabel w' i⟩
    have ha : a ∈ dom :=
      Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩, rfl⟩
    rw [applyLabelPerm_def, dite_eq_right h0]
    change w i = ⟨(σ a).1 + 1, _⟩
    have hσa : σ a = fdom ⟨a, ha⟩ := by
      change (if h : a ∈ dom then (e_used ⟨a, h⟩).1 else _) = _
      rw [dite_eq_left ha]; rfl
    let j := Classical.choose (hex_dom a ha)
    have hj : (w' j).1 = a.1 + 1 := Classical.choose_spec (hex_dom a ha)
    have hwj : (w j).1 ≠ 0 := fun h ↦ by have := (hzero j).mpr h; omega
    have hw'eq : w' j = w' i := Fin.ext (by dsimp [a] at hj; omega)
    have hweq : w j = w i := (hker j i hwj hwi).mp hw'eq
    apply Fin.ext
    rw [hσa]
    change (w i).1 = (w j).1 - 1 + 1
    rw [hweq]; omega

/-- For a fixed binary support $u : \mathrm{Fin}\,b \to \mathrm{Bool}$, the set of canonical
separated noncrossing row-state words with support $u$ is in bijection with
`TauCeti.NoncrossingPartition (rowRunStarts u)`. -/
noncomputable def canonicalWordsWithSupportEquivNCP {b : ℕ} (u : Fin b → Bool) :
    { w : RowWord b // w.support = u ∧ w.IsSeparated ∧ w.IsNoncrossing ∧ w.IsCanonical } ≃
      TauCeti.NoncrossingPartition (rowRunStarts u) := by
  classical
  let toNCP :
      { w : RowWord b // w.support = u ∧ w.IsSeparated ∧ w.IsNoncrossing ∧ w.IsCanonical } →
        TauCeti.NoncrossingPartition (rowRunStarts u) := fun ⟨w, hsupp, _, hnc, _⟩ ↦
    let P : Finpartition (rowRunStarts u) :=
      Finpartition.ofSetSetoid (Setoid.ker w) (rowRunStarts u)
    ⟨P, by
      rw [Finpartition.isNoncrossing_iff_part]
      intro x hx y hy z hz t ht hxy hyz hzt
      rw [Finpartition.mem_part_ofSetSetoid_iff_rel, Setoid.ker_def] at hz ht
      have hwx : (w x).1 ≠ 0 := by
        rw [← RowWord.support_eq_true_iff, hsupp]; exact (mem_rowRunStarts.mp hx).1
      have hwy : (w y).1 ≠ 0 := by
        rw [← RowWord.support_eq_true_iff, hsupp]; exact (mem_rowRunStarts.mp hy).1
      have hsame : w x = w y := hnc x y z t hxy hyz hzt hwx hwy hz.2.2 ht.2.2
      have hmem : y ∈ P.part x := by
        rw [Finpartition.mem_part_ofSetSetoid_iff_rel]
        exact ⟨hx, hy, hsame⟩
      exact ((Finpartition.mem_part_iff_part_eq_part P hy hx).mp hmem).symm⟩
  refine
    { toFun := toNCP
      invFun := fun π ↦
        ⟨wordOfNCP π, wordOfNCP_support π, wordOfNCP_isSeparated π,
          wordOfNCP_isNoncrossing π, wordOfNCP_isCanonical π⟩
      left_inv := ?_
      right_inv := ?_ }
  · rintro ⟨w, hsupp, hsep, hnc, hcan⟩
    apply Subtype.ext
    set π := toNCP ⟨w, hsupp, hsep, hnc, hcan⟩
    apply rowWord_eq_of_same_kernel hcan (wordOfNCP_isCanonical π)
    · intro i
      rw [← RowWord.support_eq_false_iff, ← RowWord.support_eq_false_iff, wordOfNCP_support, hsupp]
    · intro i j hwi hwj
      have hui : u i = true := by rw [← hsupp, RowWord.support_eq_true_iff]; exact hwi
      have huj : u j = true := by rw [← hsupp, RowWord.support_eq_true_iff]; exact hwj
      have hwi_run : w i = w (runStartOf u i hui) := by
        have := hsep.apply_eq_runStart i (by rwa [hsupp])
        simpa [hsupp] using this
      have hwj_run : w j = w (runStartOf u j huj) := by
        have := hsep.apply_eq_runStart j (by rwa [hsupp])
        simpa [hsupp] using this
      have h1 : wordOfNCP π i =
          ncpLabelOfRun π (runStartOf u i hui) (runStartOf_mem_and_le u i hui).1 := by
        simp [wordOfNCP, dite_eq_left hui]
      have h2 : wordOfNCP π j =
          ncpLabelOfRun π (runStartOf u j huj) (runStartOf_mem_and_le u j huj).1 := by
        simp [wordOfNCP, dite_eq_left huj]
      rw [h1, h2, ncpLabelOfRun_eq_iff, hwi_run, hwj_run]
      have hr1 := (runStartOf_mem_and_le u i hui).1
      have hr2 := (runStartOf_mem_and_le u j huj).1
      constructor
      · intro hpart
        have hm : runStartOf u j huj ∈ π.1.part (runStartOf u i hui) := by
          rw [hpart]; exact π.1.mem_part_self.mpr hr2
        rw [Finpartition.mem_part_ofSetSetoid_iff_rel] at hm
        exact hm.2.2
      · intro hweq
        have hm : runStartOf u j huj ∈ π.1.part (runStartOf u i hui) := by
          rw [Finpartition.mem_part_ofSetSetoid_iff_rel]
          exact ⟨hr1, hr2, hweq⟩
        exact ((Finpartition.mem_part_iff_part_eq_part π.1 hr2 hr1).mp hm).symm
  · intro π
    apply Subtype.ext
    apply Finpartition.ext_of_part
    intro r hr
    ext s
    rw [Finpartition.mem_part_ofSetSetoid_iff_rel, Setoid.ker_def]
    constructor
    · rintro ⟨_, hs, hweq⟩
      have hur := (mem_rowRunStarts.mp hr).1
      have hus := (mem_rowRunStarts.mp hs).1
      have h1 : wordOfNCP π r = ncpLabelOfRun π r hr := by
        simp [wordOfNCP, dite_eq_left hur, runStartOf_self hr]
      have h2 : wordOfNCP π s = ncpLabelOfRun π s hs := by
        simp [wordOfNCP, dite_eq_left hus, runStartOf_self hs]
      rw [h1, h2, ncpLabelOfRun_eq_iff] at hweq
      exact (Finpartition.mem_part_iff_part_eq_part π.1 hs hr).mpr hweq.symm
    · intro hs
      have hsr : s ∈ rowRunStarts u := π.1.part_subset r hs
      have hpart : π.1.part r = π.1.part s :=
        ((Finpartition.mem_part_iff_part_eq_part π.1 hsr hr).mp hs).symm
      have hur := (mem_rowRunStarts.mp hr).1
      have hus := (mem_rowRunStarts.mp hsr).1
      refine ⟨hr, hsr, ?_⟩
      simp only [wordOfNCP, dite_eq_left hur, dite_eq_left hus, runStartOf_self hr,
        runStartOf_self hsr]
      exact (ncpLabelOfRun_eq_iff π hr hsr).mpr hpart

/-- The number of canonical separated noncrossing row-state words with support $u$ equals the
Catalan number $C_{|\mathrm{rowRunStarts}\,u|}$. -/
theorem card_canonicalWordsWithSupport {b : ℕ} (u : Fin b → Bool) :
    Fintype.card
      { w : RowWord b // w.support = u ∧ w.IsSeparated ∧ w.IsNoncrossing ∧ w.IsCanonical } =
    catalan (rowRunStarts u).card := by
  rw [Fintype.card_congr (canonicalWordsWithSupportEquivNCP u)]
  exact TauCeti.NoncrossingPartition.card_eq_catalan (rowRunStarts u)

end NoncrossingWordsBijection

/-! ### Marin's State-Count Formula (Equation (1)) and Figure 2 Table -/

section StateCountFormula

/-- The closed-form state-count formula from Marin Section 3, Equation (1):
$$
  1 + \sum_{k=1}^{2^b - 1} C_{f(k)} \cdot 2^{\llbracket k \equiv 0 \bmod 2 \rrbracket}
    \cdot 2^{\llbracket k < 2^{b-1} \rrbracket}.
$$ -/
def stateCountFormula (b : ℕ) : ℕ :=
  1 + ∑ k ∈ Finset.Ico 1 (2 ^ b),
    catalan (binaryRunsOfOnes k) *
      (if k % 2 = 0 then 2 else 1) *
      (if k < 2 ^ (b - 1) then 2 else 1)

/-- Definitional unfolding of `stateCountFormula`. -/
lemma stateCountFormula_def (b : ℕ) :
    stateCountFormula b =
      1 + ∑ k ∈ Finset.Ico 1 (2 ^ b),
        catalan (binaryRunsOfOnes k) *
          (if k % 2 = 0 then 2 else 1) *
          (if k < 2 ^ (b - 1) then 2 else 1) := rfl

/-- **Marin's State-Count Theorem (Section 3, Equation (1))**: for every width $b \in \mathbb{N}$,
the number of states of $\mathcal{A}_b$ satisfies
$$
  |Q_b| = 1 + \sum_{k=1}^{2^b - 1} C_{f(k)} \cdot 2^{\llbracket k \equiv 0 \bmod 2 \rrbracket}
    \cdot 2^{\llbracket k < 2^{b-1} \rrbracket}.
$$ -/
theorem card_automatonState_eq (b : ℕ) :
    Fintype.card (AutomatonState b) = stateCountFormula b := by
  classical
  cases b with
  | zero =>
    rw [stateCountFormula_def]
    have hIco : Finset.Ico 1 (2 ^ 0) = ∅ := by simp
    rw [hIco, Finset.sum_empty, Nat.add_zero]
    have huniq : Unique (AutomatonState 0) :=
      { default := AutomatonState.initial 0
        uniq := fun q ↦ by
          apply AutomatonState.ext
          · funext i; exact Fin.elim0 i
          · exact (q.valid.1 (funext fun i ↦ Fin.elim0 i)).1
          · exact (q.valid.1 (funext fun i ↦ Fin.elim0 i)).2 }
    exact Fintype.card_unique
  | succ m =>
    let b := m + 1
    have hb : 0 < b := Nat.succ_pos m
    let key (q : AutomatonState b) : Fin (2 ^ b) :=
      ⟨natOfRow q.word.support, natOfRow_lt _⟩
    have hcard_sigma : Fintype.card (AutomatonState b) =
        ∑ k : Fin (2 ^ b), Fintype.card { q : AutomatonState b // key q = k } := by
      rw [← Fintype.card_sigma]
      exact Fintype.card_congr (Equiv.sigmaFiberEquiv key).symm
    have hsum_range :
        ∑ k : Fin (2 ^ b), Fintype.card { q : AutomatonState b // key q = k } =
        ∑ k ∈ Finset.range (2 ^ b),
          if hk : k < 2 ^ b then Fintype.card { q : AutomatonState b // key q = ⟨k, hk⟩ }
          else 0 := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [dite_eq_left k.2]
    rw [hcard_sigma, hsum_range]
    have hpos : 0 < 2 ^ b := Nat.two_pow_pos b
    have hrange : Finset.range (2 ^ b) = insert 0 (Finset.Ico 1 (2 ^ b)) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hrange, Finset.sum_insert (by simp), dite_eq_left hpos, stateCountFormula_def]
    congr 1
    · have huniq0 : Unique { q : AutomatonState b // key q = ⟨0, hpos⟩ } :=
        { default := ⟨AutomatonState.initial b, Fin.ext (by
            simp only [key, natOfRow_def, AutomatonState.initial_word]
            refine Finset.sum_eq_zero fun i _ ↦ ?_
            simp)⟩
          uniq := fun ⟨q, hq⟩ ↦ by
            apply Subtype.ext
            have hzero : q.word = zeroRowWord b := by
              have hnat : natOfRow q.word.support = 0 := congrArg Fin.val hq
              have hsupp : q.word.support = rowOfNat b 0 := by
                rw [← rowOfNat_natOfRow q.word.support, hnat]
              funext i
              have hi : q.word.support i = false := by
                rw [hsupp, rowOfNat_def]; simp
              exact Fin.ext (RowWord.support_eq_false_iff.mp hi)
            have hlr := q.valid.1 hzero
            exact AutomatonState.ext hzero hlr.1 hlr.2 }
      exact Fintype.card_unique
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
      have hkb : k < 2 ^ b := (Finset.mem_Ico.mp hk).2
      rw [dite_eq_left hkb]
      let u := rowOfNat b k
      have hu_ne_zero : ∃ i : Fin b, u i = true := by
        by_contra hall
        push Not at hall
        have hu_false : ∀ i : Fin b, u i = false := fun i ↦ by
          cases h : u i <;> simp_all
        have h0 : natOfRow u = 0 := by
          rw [natOfRow_def]; refine Finset.sum_eq_zero fun i _ ↦ by simp [hu_false i]
        rw [natOfRow_rowOfNat hkb] at h0
        omega
      let e : { q : AutomatonState b // key q = ⟨k, hkb⟩ } ≃
          ({ w : RowWord b //
              w.support = u ∧ w.IsSeparated ∧ w.IsNoncrossing ∧ w.IsCanonical } ×
            { r : Bool // u ⟨b - 1, Nat.sub_lt hb Nat.one_pos⟩ = true → r = true }) ×
            { l : Bool // u ⟨0, hb⟩ = true → l = true } :=
        { toFun := fun ⟨q, hq⟩ ↦
            have hsupp : q.word.support = u := by
              have hnat : natOfRow q.word.support = k := congrArg Fin.val hq
              rw [← rowOfNat_natOfRow q.word.support, hnat]
            ((⟨q.word, hsupp, q.valid.2.2.2.1, q.valid.2.2.2.2, q.canonical⟩,
              ⟨q.touchedRight, fun h ↦ q.valid.2.2.1 hb
                (RowWord.support_eq_true_iff.mp (hsupp.symm ▸ h))⟩),
             ⟨q.touchedLeft, fun h ↦ q.valid.2.1 hb
                (RowWord.support_eq_true_iff.mp (hsupp.symm ▸ h))⟩)
          invFun := fun ⟨⟨⟨w, hsupp, hsep, hnc, hcan⟩, ⟨r, hr⟩⟩, ⟨l, hl⟩⟩ ↦
            ⟨{ word := w
               touchedLeft := l
               touchedRight := r
               valid := by
                 refine ⟨fun hw0 ↦ ?_, fun _ h1 ↦ hl ?_, fun _ h1 ↦ hr ?_, hsep, hnc⟩
                 · exfalso
                   obtain ⟨i, hi⟩ := hu_ne_zero
                   have hne : (w i).1 ≠ 0 :=
                     RowWord.support_eq_true_iff.mp (hsupp.symm ▸ hi)
                   have hz : (w i).1 = 0 := by rw [hw0]; rfl
                   exact hne hz
                 · rw [← hsupp, RowWord.support_eq_true_iff]; exact h1
                 · rw [← hsupp, RowWord.support_eq_true_iff]; exact h1
               canonical := hcan },
             Fin.ext (by simp only [key, hsupp, u, natOfRow_rowOfNat hkb])⟩
          left_inv := fun ⟨q, _⟩ ↦ Subtype.ext (by cases q; rfl)
          right_inv := fun ⟨⟨⟨w, _, _, _, _⟩, ⟨r, _⟩⟩, ⟨l, _⟩⟩ ↦ rfl }
      rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_prod,
        card_canonicalWordsWithSupport u, card_rowRunStarts_rowOfNat hkb]
      have hcard_flag : ∀ (c : Bool),
          Fintype.card { x : Bool // c = true → x = true } = if c = false then 2 else 1 := by
        intro c; cases c <;> decide
      rw [hcard_flag, hcard_flag]
      have hr_iff : u ⟨b - 1, Nat.sub_lt hb Nat.one_pos⟩ = false ↔ k % 2 = 0 :=
        rowOfNat_last_eq_false_iff hb
      have hl_iff : u ⟨0, hb⟩ = false ↔ k < 2 ^ (b - 1) :=
        rowOfNat_zero_eq_false_iff hb hkb
      simp only [hr_iff, hl_iff, b]

/-- Fast dynamic-programming recurrence for computing `stateCountFormula b`:
let $A(n, m)$ (resp. $B(n, m)$) be the sum of $2^{\llbracket \text{MSB} = 0 \rrbracket}$ over all
$n$-bit numbers $k \in \{0, \dots, 2^n - 1\}$ with $f(k) = m$ and LSB $= 0$ (resp. LSB $= 1$).
For $n = 1$: $k = 0$ has $(m=0, \mathrm{LSB}=0, \text{weight } 2)$ and $k = 1$ has
$(m=1, \mathrm{LSB}=1, \text{weight } 1)$.
Appending a new LSB doubles $k$:
- appending $0$ preserves $f(k)$ and produces LSB $= 0$: $A(n+1, m) = A(n, m) + B(n, m)$;
- appending $1$ increments $f(k)$ iff previous LSB was $0$:
  $B(n+1, 0) = 0$ and $B(n+1, m+1) = A(n, m) + B(n, m+1)$.
Then for $b \ge 1$, `stateCountFormula b = 1 + ∑ m ∈ Icc 1 ⌈b/2⌉, C_m * (2 * A(b, m) + B(b, m))`!
-/
def runCountZero : ℕ → ℕ → ℕ
  | 0, _ => 0
  | 1, 0 => 2
  | 1, _ + 1 => 0
  | n + 2, m => runCountZero (n + 1) m + runCountOne (n + 1) m
where
  /-- Weighted count of $n$-bit numbers with $m$ runs of $1$'s and LSB $= 1$. -/
  runCountOne : ℕ → ℕ → ℕ
    | 0, _ => 0
    | 1, 1 => 1
    | 1, _ => 0
    | _ + 2, 0 => 0
    | n + 2, m + 1 => runCountZero (n + 1) m + runCountOne (n + 1) (m + 1)

/-- Exact sum characterization of `runCountZero` and `runCountOne` for all $n \ge 1$ and
$m \in \mathbb{N}$:
- `runCountZero n m` equals the sum of $2^{\llbracket k < 2^{n-1} \rrbracket}$ over
  $k < 2^n$ with $k \equiv 0 \pmod 2$ and `binaryRunsOfOnes k = m`;
- `runCountOne n m` equals the sum of $2^{\llbracket k < 2^{n-1} \rrbracket}$ over
  $k < 2^n$ with $k \equiv 1 \pmod 2$ and `binaryRunsOfOnes k = m`. -/
lemma runCountZero_and_one_eq_sum (n : ℕ) (hn : 1 ≤ n) :
    (∀ m, runCountZero n m =
      ∑ k ∈ (Finset.range (2 ^ n)).filter (fun k ↦ k % 2 = 0 ∧ binaryRunsOfOnes k = m),
        if k < 2 ^ (n - 1) then 2 else 1) ∧
    (∀ m, runCountZero.runCountOne n m =
      ∑ k ∈ (Finset.range (2 ^ n)).filter (fun k ↦ k % 2 = 1 ∧ binaryRunsOfOnes k = m),
        if k < 2 ^ (n - 1) then 2 else 1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      -- Base case n = 1: range 2 = {0, 1}.
      have h1 : binaryRunsOfOnes 1 = 1 := by
        rw [binaryRunsOfOnes_eq_div_add Nat.one_pos]; simp
      constructor
      · intro m
        rw [Finset.sum_filter, show 2 ^ 1 = 2 by rfl, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_zero, h1]
        cases m with
        | zero => simp [runCountZero]
        | succ m' => simp [runCountZero]
      · intro m
        rw [Finset.sum_filter, show 2 ^ 1 = 2 by rfl, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_zero, h1]
        cases m with
        | zero => simp [runCountZero.runCountOne]
        | succ m' =>
          cases m' with
          | zero => simp [runCountZero.runCountOne]
          | succ m'' => simp [runCountZero.runCountOne]
    | succ d =>
      -- Inductive step from `d + 1` to `d + 2`:
      obtain ⟨ih0, ih1⟩ := ih (by omega)
      have hpow : 2 ^ (d + 2) = 2 * 2 ^ (d + 1) := by rw [pow_succ']
      have hruns_even : ∀ j, binaryRunsOfOnes (2 * j) = binaryRunsOfOnes j := by
        intro j
        cases j with
        | zero => simp
        | succ j' =>
          rw [binaryRunsOfOnes_eq_div_add (by omega)]
          have hmod : 2 * (j' + 1) % 2 = 0 := by omega
          have hdiv : 2 * (j' + 1) / 2 = j' + 1 := by omega
          simp [hmod, hdiv]
      have hruns_odd : ∀ j, binaryRunsOfOnes (2 * j + 1) =
          binaryRunsOfOnes j + if j % 2 = 0 then 1 else 0 := by
        intro j
        rw [binaryRunsOfOnes_eq_div_add (by omega)]
        have hmod : (2 * j + 1) % 2 = 1 := by omega
        have hdiv : (2 * j + 1) / 2 = j := by omega
        simp [hmod, hdiv]
      constructor
      · -- Even numbers `2 * j` with `j < 2 ^ (d + 1)`:
        intro m
        rw [runCountZero, ih0 m, ih1 m]
        let f : ℕ → ℕ := fun k ↦ if k < 2 ^ (d + 1) then 2 else 1
        let f0 : ℕ → ℕ := fun j ↦ if j < 2 ^ d then 2 else 1
        have hbij :
            ∑ k ∈ (Finset.range (2 ^ (d + 2))).filter
              (fun k ↦ k % 2 = 0 ∧ binaryRunsOfOnes k = m), f k =
            ∑ j ∈ (Finset.range (2 ^ (d + 1))).filter (fun j ↦ binaryRunsOfOnes j = m), f0 j := by
          refine Finset.sum_bij (fun k _ ↦ k / 2) ?_ ?_ ?_ ?_
          · intro k hk
            simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
            refine ⟨by rw [hpow] at hk; omega, ?_⟩
            have h2k : 2 * (k / 2) = k := by omega
            have := hruns_even (k / 2)
            rw [h2k] at this
            omega
          · intro k₁ hk₁ k₂ hk₂ hdiv
            simp only [Finset.mem_filter] at hk₁ hk₂
            omega
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_range] at hj
            refine ⟨2 * j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by rw [hpow]; omega),
              by omega, by rw [hruns_even]; exact hj.2⟩, by omega⟩
          · intro k hk
            simp only [Finset.mem_filter] at hk
            have hlt_iff : k < 2 ^ (d + 1) ↔ k / 2 < 2 ^ d := by
              have hp : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ']
              omega
            simp only [f, f0, hlt_iff]
        have hsplit_j :
            ∑ j ∈ (Finset.range (2 ^ (d + 1))).filter (fun j ↦ binaryRunsOfOnes j = m), f0 j =
            (∑ j ∈ (Finset.range (2 ^ (d + 1))).filter (fun j ↦ j % 2 = 0 ∧ binaryRunsOfOnes j = m),
              f0 j) +
            (∑ j ∈ (Finset.range (2 ^ (d + 1))).filter (fun j ↦ j % 2 = 1 ∧ binaryRunsOfOnes j = m),
              f0 j) := by
          rw [← Finset.sum_union]
          · congr 1
            ext j
            rcases Nat.mod_two_eq_zero_or_one j with h | h <;> simp [h]
          · rw [Finset.disjoint_left]; intro j h1 h2; simp at h1 h2; omega
        change _ = ∑ k ∈ (Finset.range (2 ^ (d + 2))).filter
          (fun k ↦ k % 2 = 0 ∧ binaryRunsOfOnes k = m), f k
        rw [hbij, hsplit_j]
        rfl
      · -- Odd numbers `2 * j + 1` with `j < 2 ^ (d + 1)`:
        intro m
        let f : ℕ → ℕ := fun k ↦ if k < 2 ^ (d + 1) then 2 else 1
        let f0 : ℕ → ℕ := fun j ↦ if j < 2 ^ d then 2 else 1
        cases m with
        | zero =>
          change 0 = ∑ k ∈ (Finset.range (2 ^ (d + 2))).filter
            (fun k ↦ k % 2 = 1 ∧ binaryRunsOfOnes k = 0), f k
          symm
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          simp only [Finset.mem_filter] at hk
          exfalso
          have hkpos : 0 < k := by omega
          have hruns := hruns_odd (k / 2)
          have h2k : 2 * (k / 2) + 1 = k := by omega
          rw [h2k] at hruns
          by_cases hpar : (k / 2) % 2 = 0
          · simp [hpar] at hruns; omega
          · have hpos : 0 < k / 2 := by omega
            have hrb : 0 < binaryRunsOfOnes (k / 2) := by
              -- Every positive integer has at least one run of 1s!
              have hlt_k : k / 2 < 2 ^ (d + 1) := by
                have := (Finset.mem_range.mp hk.1); rw [hpow] at this; omega
              rw [← card_rowRunStarts_rowOfNat hlt_k, Finset.card_pos]
              have hne : ∃ i : Fin (d + 1), rowOfNat (d + 1) (k / 2) i = true := by
                by_contra hall; push Not at hall
                have h0 : natOfRow (rowOfNat (d + 1) (k / 2)) = 0 := by
                  rw [natOfRow_def]; refine Finset.sum_eq_zero fun i _ ↦ ?_
                  have : rowOfNat (d + 1) (k / 2) i = false := by
                    cases h : rowOfNat (d + 1) (k / 2) i <;> simp_all
                  simp [this]
                rw [natOfRow_rowOfNat hlt_k] at h0; omega
              obtain ⟨i, hi⟩ := hne
              exact ⟨runStartOf _ i hi, (runStartOf_mem_and_le _ i hi).1⟩
            omega
        | succ m' =>
          rw [runCountZero.runCountOne, ih0 m', ih1 (m' + 1)]
          change (∑ j ∈ (Finset.range (2 ^ (d + 1))).filter
              (fun j ↦ j % 2 = 0 ∧ binaryRunsOfOnes j = m'), f0 j) +
            (∑ j ∈ (Finset.range (2 ^ (d + 1))).filter
              (fun j ↦ j % 2 = 1 ∧ binaryRunsOfOnes j = m' + 1), f0 j) =
            ∑ k ∈ (Finset.range (2 ^ (d + 2))).filter
              (fun k ↦ k % 2 = 1 ∧ binaryRunsOfOnes k = m' + 1), f k
          rw [← Finset.sum_union (by
            rw [Finset.disjoint_left]; intro j h1 h2; simp at h1 h2; omega)]
          symm
          refine Finset.sum_bij (fun k _ ↦ k / 2) ?_ ?_ ?_ ?_
          · intro k hk
            simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union] at hk ⊢
            have h2k : 2 * (k / 2) + 1 = k := by omega
            have hruns := hruns_odd (k / 2)
            rw [h2k] at hruns
            by_cases hpar : (k / 2) % 2 = 0
            · left; refine ⟨by rw [hpow] at hk; omega, hpar, ?_⟩
              simp [hpar] at hruns; omega
            · right; refine ⟨by rw [hpow] at hk; omega, by omega, ?_⟩
              simp [hpar] at hruns; omega
          · intro k₁ hk₁ k₂ hk₂ hdiv
            simp only [Finset.mem_filter] at hk₁ hk₂
            omega
          · intro j hj
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range] at hj
            rcases hj with ⟨hjlt, hpar, hruns⟩ | ⟨hjlt, hpar, hruns⟩
            · refine ⟨2 * j + 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by rw [hpow]; omega),
                by omega, by rw [hruns_odd, ite_eq_left hpar, hruns]⟩, by omega⟩
            · refine ⟨2 * j + 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by rw [hpow]; omega),
                by omega, by rw [hruns_odd, ite_eq_right (by omega), Nat.add_zero, hruns]⟩,
                by omega⟩
          · intro k hk
            simp only [Finset.mem_filter] at hk
            have hlt_iff : k < 2 ^ (d + 1) ↔ k / 2 < 2 ^ d := by
              have hp : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ']
              omega
            simp only [f, f0, hlt_iff]

/-- Fast evaluation identity for `stateCountFormula b` ($b \ge 1$) by grouping summands by
$m = f(k) \in \{1, \dots, \lceil b / 2 \rceil\}$:
$$
  \mathrm{stateCountFormula}(b) = 1 + \sum_{m=1}^{\lceil b / 2 \rceil}
    C_m \cdot (2 \cdot \mathrm{runCountZero}(b, m) + \mathrm{runCountOne}(b, m)).
$$ -/
theorem stateCountFormula_eq_dp {b : ℕ} (hb : 1 ≤ b) :
    stateCountFormula b =
      1 + ∑ m ∈ Finset.Icc 1 (maxCompLabel b),
        catalan m * (2 * runCountZero b m + runCountZero.runCountOne b m) := by
  rw [stateCountFormula_def]
  congr 1
  obtain ⟨h0, h1⟩ := runCountZero_and_one_eq_sum b hb
  -- Every `k ∈ Ico 1 (2 ^ b)` has `1 ≤ binaryRunsOfOnes k ≤ maxCompLabel b`.
  have hmaps : ∀ k ∈ Finset.Ico 1 (2 ^ b),
      binaryRunsOfOnes k ∈ Finset.Icc 1 (maxCompLabel b) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    have hkb : k < 2 ^ b := (Finset.mem_Ico.mp hk).2
    rw [Finset.mem_Icc, ← card_rowRunStarts_rowOfNat hkb]
    refine ⟨Finset.card_pos.mpr ?_, card_rowRunStarts_le_maxCompLabel _⟩
    have hne : ∃ i : Fin b, rowOfNat b k i = true := by
      by_contra hall; push Not at hall
      have hz : natOfRow (rowOfNat b k) = 0 := by
        rw [natOfRow_def]; refine Finset.sum_eq_zero fun i _ ↦ ?_
        have : rowOfNat b k i = false := by cases h : rowOfNat b k i <;> simp_all
        simp [this]
      rw [natOfRow_rowOfNat hkb] at hz; omega
    obtain ⟨i, hi⟩ := hne
    exact ⟨runStartOf _ i hi, (runStartOf_mem_and_le _ i hi).1⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  rw [h0 m, h1 m]
  -- For `m ≥ 1`, `k = 0` has `binaryRunsOfOnes 0 = 0 ≠ m`, so filtering `range (2 ^ b)` equals
  -- filtering `Ico 1 (2 ^ b)`!
  have hfilt_eq : ∀ p : ℕ → Prop, [DecidablePred p] →
      (Finset.range (2 ^ b)).filter (fun k ↦ p k ∧ binaryRunsOfOnes k = m) =
      ((Finset.Ico 1 (2 ^ b)).filter (fun k ↦ binaryRunsOfOnes k = m)).filter p := by
    intro p _
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨hk, hp, hbm⟩
      have hkpos : 1 ≤ k := by
        by_contra hlt
        have hk0 : k = 0 := by omega
        subst hk0; simp at hbm; omega
      exact ⟨⟨⟨hkpos, hk⟩, hbm⟩, hp⟩
    · rintro ⟨⟨⟨_, hk⟩, hbm⟩, hp⟩
      exact ⟨hk, hp, hbm⟩
  rw [hfilt_eq (fun k ↦ k % 2 = 0), hfilt_eq (fun k ↦ k % 2 = 1)]
  set S := (Finset.Ico 1 (2 ^ b)).filter (fun k ↦ binaryRunsOfOnes k = m)
  have hS_split :
      ∑ k ∈ S, catalan (binaryRunsOfOnes k) *
          (if k % 2 = 0 then 2 else 1) * (if k < 2 ^ (b - 1) then 2 else 1) =
      (∑ k ∈ S.filter (fun k ↦ k % 2 = 0),
        catalan m * 2 * (if k < 2 ^ (b - 1) then 2 else 1)) +
      (∑ k ∈ S.filter (fun k ↦ k % 2 = 1),
        catalan m * 1 * (if k < 2 ^ (b - 1) then 2 else 1)) := by
    have hunion : S = S.filter (fun k ↦ k % 2 = 0) ∪ S.filter (fun k ↦ k % 2 = 1) := by
      ext k
      rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [h]
    have hdisj : Disjoint (S.filter (fun k ↦ k % 2 = 0)) (S.filter (fun k ↦ k % 2 = 1)) := by
      rw [Finset.disjoint_left]; intro k h1 h2; simp at h1 h2; omega
    conv_lhs => rw [hunion]
    rw [Finset.sum_union hdisj]
    congr 1
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkS := (Finset.mem_filter.mp hk).1
      have hkeven := (Finset.mem_filter.mp hk).2
      have hkm : binaryRunsOfOnes k = m := (Finset.mem_filter.mp hkS).2
      rw [hkm, ite_eq_left hkeven]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkS := (Finset.mem_filter.mp hk).1
      have hkodd := (Finset.mem_filter.mp hk).2
      have hkm : binaryRunsOfOnes k = m := (Finset.mem_filter.mp hkS).2
      rw [hkm, ite_eq_right (by omega)]
  rw [hS_split]
  have hleft :
      ∑ k ∈ S.filter (fun k ↦ k % 2 = 0), catalan m * 2 * (if k < 2 ^ (b - 1) then 2 else 1) =
      catalan m * (2 * ∑ k ∈ S.filter (fun k ↦ k % 2 = 0), if k < 2 ^ (b - 1) then 2 else 1) := by
    rw [← mul_assoc, Finset.mul_sum]
  have hright :
      ∑ k ∈ S.filter (fun k ↦ k % 2 = 1), catalan m * 1 * (if k < 2 ^ (b - 1) then 2 else 1) =
      catalan m * ∑ k ∈ S.filter (fun k ↦ k % 2 = 1), if k < 2 ^ (b - 1) then 2 else 1 := by
    rw [mul_one, Finset.mul_sum]
  rw [hleft, hright, ← mul_add]

/-- Computable fast Catalan function matching `catalan` on all $n \in \mathbb{N}$ via the standard
central-binomial closed form $C_n = \binom{2n}{n} / (n + 1)$. -/
lemma catalan_eq_choose_div (n : ℕ) : catalan n = Nat.choose (2 * n) n / (n + 1) := by
  have h := catalan_eq_centralBinom_div n
  rw [Nat.centralBinom_eq_two_mul_choose] at h
  exact h

/-- Verification of all twelve values in Marin's Figure 2 table (Section 3, lines 358–369):
$|Q_b|$ for $b = 0, 1, \dots, 11$ equals `1, 2, 6, 16, 40, 99, 247, 625, 1605, 4178, 11006, 29292`.
-/
theorem stateCountFormula_zero : stateCountFormula 0 = 1 := by
  rw [stateCountFormula_def]; simp

/-- $|Q_1| = 2$. -/
theorem stateCountFormula_one : stateCountFormula 1 = 2 := by
  rw [stateCountFormula_eq_dp le_rfl]; simp only [maxCompLabel_def, catalan_eq_choose_div]; decide

/-- $|Q_2| = 6$. -/
theorem stateCountFormula_two : stateCountFormula 2 = 6 := by
  rw [stateCountFormula_eq_dp (by omega)]
  simp only [maxCompLabel_def, catalan_eq_choose_div]
  decide

/-- $|Q_3| = 16$. -/
theorem stateCountFormula_three : stateCountFormula 3 = 16 := by
  rw [stateCountFormula_eq_dp (by omega)]
  simp only [maxCompLabel_def, catalan_eq_choose_div]
  decide

/-- $|Q_4| = 40$. -/
theorem stateCountFormula_four : stateCountFormula 4 = 40 := by
  rw [stateCountFormula_eq_dp (by omega)]
  simp only [maxCompLabel_def, catalan_eq_choose_div]
  decide

/-- $|Q_5| = 99$. -/
theorem stateCountFormula_five : stateCountFormula 5 = 99 := by
  rw [stateCountFormula_eq_dp (by omega)]
  simp only [maxCompLabel_def, catalan_eq_choose_div]
  decide

/-- $|Q_6| = 247$. -/
theorem stateCountFormula_six : stateCountFormula 6 = 247 := by
  rw [stateCountFormula_eq_dp (by omega)]
  simp only [maxCompLabel_def, catalan_eq_choose_div]
  decide

/-- $|Q_7| = 625$. -/
theorem stateCountFormula_seven : stateCountFormula 7 = 625 := by
  rw [stateCountFormula_eq_dp (by omega)]
  simp only [maxCompLabel_def, catalan_eq_choose_div]
  decide

/-- $|Q_8| = 1605$. -/
theorem stateCountFormula_eight : stateCountFormula 8 = 1605 := by
  rw [stateCountFormula_eq_dp (by omega)]
  simp only [maxCompLabel_def, catalan_eq_choose_div]
  decide

/-- $|Q_9| = 4178$. -/
theorem stateCountFormula_nine : stateCountFormula 9 = 4178 := by
  rw [stateCountFormula_eq_dp (by omega)]
  simp only [maxCompLabel_def, catalan_eq_choose_div]
  decide

/-- $|Q_{10}| = 11006$. -/
theorem stateCountFormula_ten : stateCountFormula 10 = 11006 := by
  rw [stateCountFormula_eq_dp (by omega)]
  simp only [maxCompLabel_def, catalan_eq_choose_div]
  decide

/-- $|Q_{11}| = 29292$. -/
theorem stateCountFormula_eleven : stateCountFormula 11 = 29292 := by
  rw [stateCountFormula_eq_dp (by omega)]
  simp only [maxCompLabel_def, catalan_eq_choose_div]
  decide

/-- Combined verification of Marin's Figure 2 table for $b = 0, \dots, 11$ directly in terms of
`Fintype.card (AutomatonState b)`. -/
theorem card_automatonState_figure2_table :
    List.map (fun b ↦ Fintype.card (AutomatonState b)) (List.range 12) =
      [1, 2, 6, 16, 40, 99, 247, 625, 1605, 4178, 11006, 29292] := by
  simp only [List.range_succ, List.range_zero, List.map_cons, List.map_nil,
    List.nil_append, List.cons_append, card_automatonState_eq,
    stateCountFormula_zero, stateCountFormula_one, stateCountFormula_two,
    stateCountFormula_three, stateCountFormula_four, stateCountFormula_five,
    stateCountFormula_six, stateCountFormula_seven, stateCountFormula_eight,
    stateCountFormula_nine, stateCountFormula_ten, stateCountFormula_eleven]

/-- Row-state triplet validity under the literal $\lceil b/2 \rceil$-bounded *Non-crossing*
predicate (`main.tex`, line 176) in place of `RowWord.IsNoncrossing`. -/
def IsLiteralBoundedValidStateTuple {b : ℕ} (w : RowWord b) (l r : Bool) : Prop :=
  (w = zeroRowWord b → l = false ∧ r = false) ∧
  (∀ h0 : 0 < b, (w ⟨0, h0⟩).1 ≠ 0 → l = true) ∧
  (∀ hb : 0 < b, (w ⟨b - 1, Nat.sub_lt hb Nat.one_pos⟩).1 ≠ 0 → r = true) ∧
  w.IsSeparated ∧ w.IsLiteralNoncrossingBounded

/-- Decidability of `IsLiteralBoundedValidStateTuple`. -/
instance instDecidableIsLiteralBoundedValidStateTuple {b : ℕ} (w : RowWord b) (l r : Bool) :
    Decidable (IsLiteralBoundedValidStateTuple w l r) :=
  let d0 : Decidable (w = zeroRowWord b) :=
    decidable_of_iff (∀ i : Fin b, w i = zeroRowWord b i) funext_iff.symm
  let d1 : Decidable (w = zeroRowWord b → l = false ∧ r = false) := @instDecidableForall _ _ d0 _
  let d2 : Decidable (∀ h0 : 0 < b, (w ⟨0, h0⟩).1 ≠ 0 → l = true) :=
    if h0 : 0 < b then decidable_of_iff ((w ⟨0, h0⟩).1 ≠ 0 → l = true) ⟨fun h _ ↦ h, (· h0)⟩
    else isTrue fun h ↦ absurd h h0
  let d3 : Decidable (∀ hb : 0 < b, (w ⟨b - 1, Nat.sub_lt hb Nat.one_pos⟩).1 ≠ 0 → r = true) :=
    if hb : 0 < b then decidable_of_iff
      ((w ⟨b - 1, Nat.sub_lt hb Nat.one_pos⟩).1 ≠ 0 → r = true) ⟨fun h _ ↦ h, (· hb)⟩
    else isTrue fun h ↦ absurd h hb
  @instDecidableAnd _ _ d1 (@instDecidableAnd _ _ d2 (@instDecidableAnd _ _ d3 inferInstance))

/-- Under the literal $\lceil b/2 \rceil$-bounded *Non-crossing* condition (`main.tex`, line 176),
there is a unique extra canonical valid triplet at width $b = 7$, namely
$(1020102, \mathbf{T}, \mathbf{T})$, so the canonical state count is $626 = 625 + 1 \neq 625$. -/
theorem card_literalBoundedAutomatonState_seven :
    Fintype.card { t : RowWord 7 × Bool × Bool //
      IsLiteralBoundedValidStateTuple t.1 t.2.1 t.2.2 ∧ t.1.IsCanonical } = 626 := by
  let extraW : RowWord 7 := ![1, 0, 2, 0, 1, 0, 2]
  have hextra_nc : ¬ extraW.IsNoncrossing := fun hnc ↦ absurd (congrArg Fin.val
    (hnc 0 2 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl)) (by decide)
  have hextra_val : IsLiteralBoundedValidStateTuple extraW true true ∧ extraW.IsCanonical := by
    refine ⟨⟨fun h0 ↦ absurd (congrArg (fun f : RowWord 7 ↦ (f 0).1) h0) (by decide),
      fun _ _ ↦ rfl, fun _ _ ↦ rfl, by decide, fun i k j l hik hkj hjl hl4 _ hwk _ _ ↦ ?_⟩,
      by decide⟩
    have : k = 1 := Fin.ext (by
      have : l.1 < 4 := hl4; have := hik; have := hkj; have := hjl; change k.1 = 1; omega)
    rw [this] at hwk; exact absurd rfl hwk
  have huniq : ∀ w : RowWord 7, ∀ l r : Bool,
      IsLiteralBoundedValidStateTuple w l r → w.IsCanonical → ¬ w.IsNoncrossing →
      w = extraW ∧ l = true ∧ r = true := by
    intro w l r ⟨_, hl, hr, hsep, _⟩ hcan hnot
    simp only [RowWord.isNoncrossing_iff, not_forall] at hnot
    obtain ⟨i, k, j, l', hik, hkj, hjl, hwi, hwk, hwij, hwkl, hne⟩ := hnot
    have hgap : ∀ {a c : Fin 7}, a < c → (w a).1 ≠ 0 → (w c).1 ≠ 0 → w a ≠ w c →
        a.1 + 2 ≤ c.1 := fun hac hwa hwc hwac ↦ by
      by_contra hlt; exact hwac (hsep _ _ (by have : _ < _ := hac; omega) hwa hwc)
    have h1 := hgap hik hwi hwk hne
    have h2 := hgap hkj hwk (hwij ▸ hwi) (fun h ↦ hne (hwij.trans h.symm))
    have h3 := hgap hjl (hwij ▸ hwi) (hwkl ▸ hwk) (fun h ↦ hne (hwij.trans (h.trans hwkl.symm)))
    obtain ⟨rfl, rfl, rfl, rfl⟩ : i = 0 ∧ k = 2 ∧ j = 4 ∧ l' = 6 :=
      ⟨Fin.ext (by have := l'.2; omega), Fin.ext (by have := l'.2; omega),
       Fin.ext (by have := l'.2; omega), Fin.ext (by have := l'.2; omega)⟩
    have hw0 : (w 0).1 = 1 := by
      by_contra h; obtain ⟨m, hm, _⟩ := hcan 0 1 (le_refl 1) (by omega); exact absurd hm (by omega)
    have hw1 : (w 1).1 = 0 := by
      by_contra h; exact hne ((hsep 0 1 (by decide) hwi h).trans (hsep 1 2 (by decide) h hwk))
    have hw2 : (w 2).1 = 2 := by
      have hne1 : (w 2).1 ≠ 1 := fun h ↦ hne (Fin.ext (hw0.trans h.symm))
      by_contra h; obtain ⟨m, hm, hm2⟩ := hcan 2 2 (by omega) (by omega)
      have : m = 0 ∨ m = 1 := by have : m.1 < 2 := hm; omega
      rcases this with rfl | rfl <;> omega
    have hw3 : (w 3).1 = 0 := by
      by_contra h; exact hne ((hwij.trans (hsep 3 4 (by decide) h (hwij ▸ hwi)).symm).trans
        (hsep 2 3 (by decide) hwk h).symm)
    have hw5 : (w 5).1 = 0 := by
      by_contra h; exact hne (((hwij.trans (hsep 4 5 (by decide) (hwij ▸ hwi) h)).trans
        (hsep 5 6 (by decide) h (hwkl ▸ hwk))).trans hwkl.symm)
    refine ⟨by funext x; apply Fin.ext; fin_cases x <;>
        [exact hw0; exact hw1; exact hw2; exact hw3;
         exact (congrArg Fin.val hwij).symm.trans hw0; exact hw5;
         exact (congrArg Fin.val hwkl).symm.trans hw2],
      hl (by omega) hwi, hr (by omega) (hwkl ▸ hwk)⟩
  let e : Option (AutomatonState 7) ≃ { t : RowWord 7 × Bool × Bool //
      IsLiteralBoundedValidStateTuple t.1 t.2.1 t.2.2 ∧ t.1.IsCanonical } :=
    { toFun := fun
        | none => ⟨(extraW, true, true), hextra_val⟩
        | some q => ⟨(q.word, q.touchedLeft, q.touchedRight),
            ⟨⟨q.valid.1, q.valid.2.1, q.valid.2.2.1, q.valid.2.2.2.1,
              fun i k j l hik hkj hjl _ ↦ q.valid.2.2.2.2 i k j l hik hkj hjl⟩, q.canonical⟩⟩
      invFun := fun ⟨⟨w, l, r⟩, ⟨hv, hcan⟩⟩ ↦ if hnc : w.IsNoncrossing then
        some ⟨w, l, r, ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hnc⟩, hcan⟩ else none
      left_inv := fun
        | none => by dsimp only; rw [dite_eq_right (fun h ↦ absurd h hextra_nc)]
        | some q => by dsimp only; rw [dite_eq_left q.valid.2.2.2.2]
      right_inv := fun ⟨⟨w, l, r⟩, ⟨hv, hcan⟩⟩ ↦ by
        dsimp only; by_cases hnc : w.IsNoncrossing
        · rw [dite_eq_left hnc]
        · rw [dite_eq_right (fun h ↦ absurd h hnc)]
          obtain ⟨rfl, rfl, rfl⟩ := huniq w l r hv hcan hnc; rfl }
  rw [← Fintype.card_congr e, Fintype.card_option, card_automatonState_eq, stateCountFormula_seven]

end StateCountFormula

end Papers.arxiv_2406_16413
