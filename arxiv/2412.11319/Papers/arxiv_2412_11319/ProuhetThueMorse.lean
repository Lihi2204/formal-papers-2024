module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Miska, Bartosz Sobolewski, Maciej
   Ulas, "Binary sequences meet the Fibonacci sequence", arXiv:2412.11319v2,
   https://arxiv.org/abs/2412.11319v2, DOI: https://doi.org/10.1016/j.aam.2025.102914. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.AutomaticSequence.ThueMorse
public import Papers.arxiv_2412_11319.Defs

import PaperLib.Combinatorics.Words.Antipower.ThueMorseOverlap
import PaperLib.Computability.AutomaticSequence.Basic
import PaperLib.Computability.AutomaticSequence.Decimation
import Mathlib.Tactic.IntervalCases

/-!
# The Prouhet–Thue–Morse Meta-Fibonacci Sequence and Its Consecutive Ratios

This module formalizes the single-sequence meta-Fibonacci recurrence
`f(n) = a * f(n - T_n - 1) + b * f(n - T_n - 2)` governed by the canonical `Fin 2`-valued
Prouhet–Thue–Morse sequence `T_n` (`ptmSeq`), establishing:

1. **Binary recurrences, automaticity, and `(0, 1, 0)` reset-gap structure of `ptmSeq`**:
   `ptmSeq` satisfies `T_0 = 0`, `T_1 = 1`, `T_{2n} = T_n`, `T_{2n+1} = 1 - T_n`, and
   `(T_n : ℕ) = s_2(n) mod 2`, is `2`-automatic, has `1 ∉ resetSet ptmSeq`, satisfies
   `HasBoundedGaps (resetSet ptmSeq) 9`, and has exact consecutive reset-gap set `{3, 5, 7, 9}`.
2. **Auxiliary polynomials `d_{-1}, ..., d_6` and rational-function ratios `h_0, ..., h_6`**:
   `ptmAuxPoly` realizes the explicit bivariate polynomials `d_{-1}, ..., d_6 ∈ ℚ[a, b]`, agrees
   with the unshifted Horadam base sequence `metaFibBaseSeq (X 0) (X 1)`, embeds to nonzero
   elements of `ℚ(a, b)`, and defines the `7` pairwise distinct ratios `ptmRatRatioVal`.
3. **Automaticity, exact `7`-element ratio set, and infinite fiber multiplicity**:
   `metaFibRatRatio ptmSeq` is `2`-automatic, `ratFuncRatioSet ptmSeq` equals
   `Set.range ptmRatRatioVal` of cardinality `7` (bounding every integer specialization
   `seqRatioSet (metaFib a b ptmSeq)` by `7`), and each of the `7` ratios `h_i` satisfies
   `f(n + 1) = h_i * f(n)` in `ℚ(a, b)` for infinitely many `n ∈ ℕ`.
4. **Integral zero loci of `d_1, ..., d_5` and degenerate integer specializations**:
   exact classifications of integer solutions `(a, b) ∈ ℤ²` to `d_i(a, b) = 0` for `i = 2, 3, 4, 5`,
   eventual vanishing of `metaFib (-2) 4 ptmSeq` (`n ≥ 3`) and `metaFib 2 (-2) ptmSeq` (`n ≥ 10`),
   `2`-automaticity and infinite `0`, `1`, `-1` fibers of `metaFib 1 (-1) ptmSeq`, and infinite
   range of `metaFib a (-a) ptmSeq` for all `a ∈ ℤ \ {0, 1, 2}` alongside infinite zero sets for
   all `a ∈ ℤ`.

## Main declarations

* `ptmSeq`, `isAutomatic_ptmSeq`, `one_notMem_resetSet_ptmSeq`, `hasBoundedGaps_resetSet_ptmSeq`,
  `resetSet_ptmSeq_gaps`: canonical `Fin 2` Prouhet–Thue–Morse sequence, `2`-automaticity, bounded
  reset gaps `≤ 9`, and exact consecutive reset-gap set `{3, 5, 7, 9}`.
* `ptmAuxPoly`, `ptmAuxPoly_eq_metaFibBaseSeq`, `algebraMap_ptmAuxPoly_ne_zero`, `ptmRatRatioVal`,
  `injective_ptmRatRatioVal`: auxiliary polynomials `d_{-1}, ..., d_6` and injectivity of the `7`
  universal ratios `h_0, ..., h_6` in `ℚ(a, b)`.
* `isAutomatic_metaFibRatRatio_ptmSeq`, `ratFuncRatioSet_ptmSeq`, `ratFuncRatioSet_ptmSeq_eq`,
  `ncard_ratFuncRatioSet_ptmSeq`, `finite_seqRatioSet_metaFib_ptmSeq`,
  `infinite_metaFibRatRatio_ptmSeq_eq`, `infinite_ptmSeq_metaFibRat_eq_mul`: `2`-automaticity,
  exact `7`-element universal ratio set, integer specialization bound, and infinitude of every
  ratio fiber.
* `eval_ptmAuxPoly_three_eq_zero_iff`, `eval_ptmAuxPoly_four_eq_zero_iff`,
  `eval_ptmAuxPoly_five_eq_zero_iff`, `eval_ptmAuxPoly_six_eq_zero_iff`,
  `metaFib_neg_two_four_ptmSeq_eq_zero`, `metaFib_two_neg_two_ptmSeq_eq_zero`,
  `infinite_zero_metaFib_one_neg_one_ptmSeq`, `infinite_ne_zero_metaFib_one_neg_one_ptmSeq`,
  `infinite_one_metaFib_one_neg_one_ptmSeq`, `infinite_neg_one_metaFib_one_neg_one_ptmSeq`,
  `isAutomatic_metaFib_one_neg_one_ptmSeq`, `infinite_zero_metaFib_neg_ptmSeq`,
  `infinite_range_metaFib_neg_ptmSeq`: Diophantine zero loci of `d_2, d_3, d_4, d_5` and behavior
  of specialized integer sequences.

## Source correspondence

* `Binary_meet_Fibonacci.tex` (`arXiv:2412.11319v2`):
  * Section 3 `\label{sec:PTM}`, lines 141–260: `ptmSeq`, `coe_ptmSeq`, `isAutomatic_ptmSeq`,
    `ptmAuxPoly`, `ptmAuxPoly_eq_metaFibBaseSeq`, `ptmRatRatioVal`.
  * Section 3 `\label{PTMcase}` (Theorem 3.1, lines 176–216): `isAutomatic_metaFibRatRatio_ptmSeq`,
    `ratFuncRatioSet_ptmSeq`, `ratFuncRatioSet_ptmSeq_eq`, `ncard_ratFuncRatioSet_ptmSeq`,
    `finite_seqRatioSet_metaFib_ptmSeq`, `infinite_metaFibRatRatio_ptmSeq_eq`,
    `infinite_ptmSeq_metaFibRat_eq_mul`.
  * Section 3, Remark 3.3 (lines 232–260): `eval_ptmAuxPoly_three_eq_zero_iff`,
    `eval_ptmAuxPoly_four_eq_zero_iff`, `eval_ptmAuxPoly_five_eq_zero_iff`,
    `eval_ptmAuxPoly_six_eq_zero_iff`, `metaFib_neg_two_four_ptmSeq_eq_zero`,
    `metaFib_two_neg_two_ptmSeq_eq_zero`, `infinite_zero_metaFib_one_neg_one_ptmSeq`,
    `infinite_ne_zero_metaFib_one_neg_one_ptmSeq`, `infinite_one_metaFib_one_neg_one_ptmSeq`,
    `infinite_neg_one_metaFib_one_neg_one_ptmSeq`, `isAutomatic_metaFib_one_neg_one_ptmSeq`,
    `range_metaFib_one_neg_one_ptmSeq`, `finite_range_metaFib_two_neg_two_ptmSeq`,
    `infinite_zero_metaFib_neg_ptmSeq`, `infinite_range_metaFib_neg_ptmSeq`.
  * Section 5 `\label{sec:construction}`, lines 387–395: `one_notMem_resetSet_ptmSeq`,
    `hasBoundedGaps_resetSet_ptmSeq`, `resetSet_ptmSeq_gaps`.

## Formalization notes

* In Section 3, Remark 3.3 (line 233 of `arXiv:2412.11319v2`), for nonzero integer points `(a, b)`
  on `C_1 : a + b = 0` (`b = -a`), `{n | f(n) = 0}` is infinite for all `a ∈ ℤ`
  (`infinite_zero_metaFib_neg_ptmSeq`), while the range of `f` is finite at the two intersection
  points `(1, -1) ∈ C_1 ∩ C_4` (`{-1, 0, 1}`, `range_metaFib_one_neg_one_ptmSeq`) and
  `(2, -2) ∈ C_1 ∩ C_5` (where `f(n) = 0` for `n ≥ 10`, `finite_range_metaFib_two_neg_two_ptmSeq`,
  both noted later in the same remark) and is infinite for all `a ∈ ℤ \ {0, 1, 2}`
  (`infinite_range_metaFib_neg_ptmSeq`).
-/

@[expose] public section

namespace Papers.arxiv_2412_11319

open TauCeti PaperLib.ThueMorse

/-! ### 1. The `Fin 2`-valued Prouhet–Thue–Morse sequence and its reset-point gaps -/

/-- The canonical `Fin 2`-valued Prouhet–Thue–Morse sequence `T : ℕ → Fin 2`, equal to `1` when
`thueMorse n = true` and `0` when `thueMorse n = false`. -/
def ptmSeq (n : ℕ) : Fin 2 :=
  if thueMorse n then 1 else 0

/-- Definitional unfolding of `ptmSeq`. -/
theorem ptmSeq_def (n : ℕ) : ptmSeq n = if thueMorse n then 1 else 0 :=
  rfl

@[simp, grind =]
theorem ptmSeq_zero : ptmSeq 0 = 0 := by simp [ptmSeq_def]

@[simp, grind =]
theorem ptmSeq_one : ptmSeq 1 = 1 := by simp [ptmSeq_def]

@[simp, grind =]
theorem ptmSeq_two_mul (n : ℕ) : ptmSeq (2 * n) = ptmSeq n := by simp [ptmSeq_def]

@[simp, grind =]
theorem ptmSeq_two_mul_add_one (n : ℕ) : ptmSeq (2 * n + 1) = 1 - ptmSeq n := by
  rw [ptmSeq_def, ptmSeq_def, thueMorse_two_mul_add_one]
  cases thueMorse n <;> rfl

/-- Coercing `ptmSeq n` to `ℕ` recovers `(Nat.digits 2 n).sum % 2`. -/
theorem coe_ptmSeq (n : ℕ) : (ptmSeq n : ℕ) = (Nat.digits 2 n).sum % 2 := by
  rw [ptmSeq_def, ← toNat_thueMorse]
  cases thueMorse n <;> rfl

/-- The `Fin 2`-valued Prouhet–Thue–Morse sequence `ptmSeq` is `2`-automatic. -/
theorem isAutomatic_ptmSeq : IsAutomatic 2 ptmSeq :=
  isAutomatic_thueMorse.map fun b ↦ if b then (1 : Fin 2) else 0

/-- Non-recursive 4-bit parity formula agreeing with `thueMorse m` for all `m < 16`. -/
private def tmBit16 (m : ℕ) : Bool :=
  xor (m % 2 == 1) (xor ((m / 2) % 2 == 1) (xor ((m / 4) % 2 == 1) ((m / 8) % 2 == 1)))

private lemma thueMorse_eq_tmBit16 {m : ℕ} (hm : m < 16) : thueMorse m = tmBit16 m := by
  have hlen : m < (thueMorsePrefixWord 4).length := by rw [length_thueMorsePrefixWord]; omega
  rw [← getElem_thueMorsePrefixWord 4 m hlen]
  interval_cases m <;> simp [tmBit16]

private def ptmWin (b₀ b₁ : Bool) (s : Fin 16) (j : ℕ) : Fin 2 :=
  if (if s.1 + j < 16 then xor b₀ (tmBit16 (s.1 + j)) else xor b₁ (tmBit16 (s.1 + j - 16))) then
    1 else 0

private lemma ptmSeq_sixteen_mul_add (k : ℕ) (s : Fin 16) {j : ℕ} (hj : j ≤ 16) :
    ptmSeq (16 * k + s.1 + j) = ptmWin (thueMorse k) (thueMorse (k + 1)) s j := by
  rw [ptmSeq_def, ptmWin]
  by_cases hlt : s.1 + j < 16
  · have hlt' : s.1 + j < 2 ^ 4 := by omega
    rw [ite_eq_left hlt, show 16 * k + s.1 + j = 2 ^ 4 * k + (s.1 + j) by omega,
      thueMorse_two_pow_mul_add hlt', thueMorse_eq_tmBit16 hlt]
  · have hsub16 : s.1 + j - 16 < 16 := by omega
    have hsub : s.1 + j - 16 < 2 ^ 4 := by omega
    rw [ite_eq_right hlt, show 16 * k + s.1 + j = 2 ^ 4 * (k + 1) + (s.1 + j - 16) by omega,
      thueMorse_two_pow_mul_add hsub, thueMorse_eq_tmBit16 hsub16]

private def isWin010 (b₀ b₁ : Bool) (s : Fin 16) (j : ℕ) : Bool :=
  (ptmWin b₀ b₁ s j == 0) && (ptmWin b₀ b₁ s (j + 1) == 1) && (ptmWin b₀ b₁ s (j + 2) == 0)

private lemma isWin010_eq_true_iff (k : ℕ) (s : Fin 16) {j : ℕ} (hj : j ≤ 14) :
    isWin010 (thueMorse k) (thueMorse (k + 1)) s j = true ↔
      (ptmSeq (16 * k + s.1 + j) = 0 ∧
        ptmSeq (16 * k + s.1 + j + 1) = 1 ∧
        ptmSeq (16 * k + s.1 + j + 2) = 0) := by
  have h0 := ptmSeq_sixteen_mul_add k s (j := j) (by omega)
  have h1 := ptmSeq_sixteen_mul_add k s (j := j + 1) (by omega)
  have h2 := ptmSeq_sixteen_mul_add k s (j := j + 2) (by omega)
  simp only [isWin010, Bool.and_eq_true, beq_iff_eq, ← h0, ← h1, ← h2, Nat.add_assoc, and_assoc]

private lemma win_exists_010_le_eight :
    ∀ (b₀ b₁ : Bool) (s : Fin 16), ((List.range 9).any (isWin010 b₀ b₁ s)) = true := by
  decide

private lemma exists_ptmSeq_010_le_eight (m : ℕ) :
    ∃ j ≤ 8, ptmSeq (m + j) = 0 ∧ ptmSeq (m + j + 1) = 1 ∧ ptmSeq (m + j + 2) = 0 := by
  let k := m / 16
  let s : Fin 16 := ⟨m % 16, Nat.mod_lt m (by omega)⟩
  have hm : 16 * k + s.1 = m := Nat.div_add_mod m 16
  obtain ⟨j, hjmem, hj010⟩ :=
    List.any_eq_true.mp (win_exists_010_le_eight (thueMorse k) (thueMorse (k + 1)) s)
  have hjle : j ≤ 8 := by rw [List.mem_range] at hjmem; omega
  rw [isWin010_eq_true_iff k s (by omega), hm] at hj010
  exact ⟨j, hjle, hj010⟩

/-- The four canonical reset-to-reset words of `ptmSeq`, corresponding to gaps `3, 5, 7, 9`. -/
private def ptmResetPattern : Fin 4 → List (Fin 2)
  | 0 => [0, 1, 0, 0, 1, 0]
  | 1 => [0, 1, 0, 1, 1, 0, 1, 0]
  | 2 => [0, 1, 0, 0, 1, 1, 0, 0, 1, 0]
  | 3 => [0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 1, 0]

private def ptmResetGap : Fin 4 → ℕ
  | 0 => 3
  | 1 => 5
  | 2 => 7
  | 3 => 9

private def matchesPattern (b₀ b₁ : Bool) (s : Fin 16) (t : Fin 4) : Bool :=
  let pat := ptmResetPattern t
  (List.range pat.length).all fun j ↦ ptmWin b₀ b₁ s j == pat.getD j 0

private lemma win_010_matches_some_pattern :
    ∀ (b₀ b₁ : Bool) (s : Fin 16),
      isWin010 b₀ b₁ s 0 = true →
        ((List.finRange 4).any (matchesPattern b₀ b₁ s)) = true := by
  decide

private lemma matchesPattern_specific :
    matchesPattern false true 3 2 = true ∧
      matchesPattern false true 10 1 = true ∧
      matchesPattern false true 15 0 = true ∧
      matchesPattern true true 2 3 = true ∧
      matchesPattern true false 2 3 = true := by
  decide

private lemma exists_ptmResetPattern_of_010 {r : ℕ}
    (hr : ptmSeq r = 0 ∧ ptmSeq (r + 1) = 1 ∧ ptmSeq (r + 2) = 0) :
    ∃ t : Fin 4, ∀ j < (ptmResetPattern t).length,
      ptmSeq (r + j) = (ptmResetPattern t).getD j 0 := by
  let k := r / 16
  let s : Fin 16 := ⟨r % 16, Nat.mod_lt r (by omega)⟩
  have hks : 16 * k + s.1 = r := Nat.div_add_mod r 16
  have h010 : isWin010 (thueMorse k) (thueMorse (k + 1)) s 0 = true := by
    rw [isWin010_eq_true_iff k s (by omega)]
    simpa [hks] using hr
  obtain ⟨t, _, ht⟩ :=
    List.any_eq_true.mp (win_010_matches_some_pattern (thueMorse k) (thueMorse (k + 1)) s h010)
  refine ⟨t, fun j hj ↦ ?_⟩
  have hlen : (ptmResetPattern t).length ≤ 12 := by fin_cases t <;> decide
  rw [matchesPattern, List.all_eq_true] at ht
  rw [← hks, ptmSeq_sixteen_mul_add k s (by omega), beq_iff_eq.mp (ht j (List.mem_range.mpr hj))]

private lemma ptmSeq_pattern_of_matches {k : ℕ} {b₀ b₁ : Bool} (hb₀ : thueMorse k = b₀)
    (hb₁ : thueMorse (k + 1) = b₁) {s : Fin 16} {t : Fin 4}
    (hm : matchesPattern b₀ b₁ s t = true) :
    ∀ j < (ptmResetPattern t).length,
      ptmSeq (16 * k + s.1 + j) = (ptmResetPattern t).getD j 0 := by
  intro j hj
  have hlen : (ptmResetPattern t).length ≤ 12 := by fin_cases t <;> decide
  rw [ptmSeq_sixteen_mul_add k s (by omega), hb₀, hb₁]
  rw [matchesPattern, List.all_eq_true] at hm
  exact beq_iff_eq.mp (hm j (List.mem_range.mpr hj))

private lemma ptmSeq_dyadic_two_eq_pattern_three (m : ℕ) :
    ∀ j < (ptmResetPattern 3).length,
      ptmSeq (16 * 2 ^ (m + 1) + 2 + j) = (ptmResetPattern 3).getD j 0 := by
  have hk1 : thueMorse (2 ^ (m + 1) + 1) = false := by
    have hlt : 1 < 2 ^ (m + 1) := by
      rw [pow_succ]; have : 1 ≤ 2 ^ m := Nat.one_le_two_pow; omega
    rw [thueMorse_two_pow_add hlt, thueMorse_one]; rfl
  simpa using ptmSeq_pattern_of_matches (thueMorse_two_pow (m + 1)) hk1
    matchesPattern_specific.2.2.2.2

private lemma mem_resetSet_of_pattern {r : ℕ} {t : Fin 4}
    (hpat : ∀ j < (ptmResetPattern t).length, ptmSeq (r + j) = (ptmResetPattern t).getD j 0) :
    r ∈ resetSet ptmSeq := by
  fin_cases t <;>
    exact Or.inl ⟨by simpa [ptmResetPattern] using hpat 0 (by decide),
      by simpa [ptmResetPattern] using hpat 1 (by decide),
      by simpa [ptmResetPattern] using hpat 2 (by decide)⟩

private lemma reset_gap_of_pattern {r : ℕ} {t : Fin 4}
    (hpat : ∀ j < (ptmResetPattern t).length, ptmSeq (r + j) = (ptmResetPattern t).getD j 0) :
    r + ptmResetGap t ∈ resetSet ptmSeq ∧
      ∀ j, 1 ≤ j → j < ptmResetGap t → r + j ∉ resetSet ptmSeq := by
  have hdec : ∀ (t' : Fin 4),
      let pat := ptmResetPattern t'
      let g := ptmResetGap t'
      (pat.getD g 0 = 0 ∧ pat.getD (g + 1) 0 = 1 ∧ pat.getD (g + 2) 0 = 0) ∧
        ∀ j, 1 ≤ j → j < g →
          ¬ (pat.getD j 0 = 0 ∧ pat.getD (j + 1) 0 = 1 ∧ pat.getD (j + 2) 0 = 0) := by
    intro t'; fin_cases t' <;> decide
  obtain ⟨hend, hmid⟩ := hdec t
  have hg_len : ptmResetGap t + 2 < (ptmResetPattern t).length := by fin_cases t <;> decide
  constructor
  · rw [mem_resetSet_iff]
    refine Or.inl ?_
    simp only [Nat.add_assoc]
    rw [hpat (ptmResetGap t) (by omega), hpat (ptmResetGap t + 1) (by omega),
      hpat (ptmResetGap t + 2) (by omega)]
    exact hend
  · intro j hj1 hjlt hmem
    rcases (mem_resetSet_iff ptmSeq (r + j)).mp hmem with h010 | hzero
    · simp only [Nat.add_assoc] at h010
      rw [hpat j (by omega), hpat (j + 1) (by omega), hpat (j + 2) (by omega)] at h010
      exact hmid j hj1 hjlt h010
    · omega

private lemma ptmSeq_val_small :
    ptmSeq 2 = 1 ∧ ptmSeq 3 = 0 ∧ ptmSeq 4 = 1 ∧ ptmSeq 5 = 0 := by
  have h2 : ptmSeq 2 = 1 := by simpa using ptmSeq_two_mul 1
  exact ⟨h2, by simpa using ptmSeq_two_mul_add_one 1,
    by simpa [h2] using ptmSeq_two_mul 2, by simpa [h2] using ptmSeq_two_mul_add_one 2⟩

/-- The index `1` does not belong to `resetSet ptmSeq` since `ptmSeq 1 = 1 ≠ 0`. -/
theorem one_notMem_resetSet_ptmSeq : (1 : ℕ) ∉ resetSet ptmSeq := by
  rw [mem_resetSet_iff]; simp

private lemma two_notMem_resetSet_ptmSeq : (2 : ℕ) ∉ resetSet ptmSeq := by
  rw [mem_resetSet_iff, ptmSeq_val_small.1]; decide

private lemma three_mem_resetSet_ptmSeq : (3 : ℕ) ∈ resetSet ptmSeq :=
  Or.inl ⟨ptmSeq_val_small.2.1, ptmSeq_val_small.2.2.1, ptmSeq_val_small.2.2.2⟩

/-- The reset set `resetSet ptmSeq` is infinite. -/
theorem infinite_resetSet_ptmSeq : (resetSet ptmSeq).Infinite := by
  refine Set.infinite_of_forall_exists_gt fun n ↦ ?_
  obtain ⟨j, _, hj⟩ := exists_ptmSeq_010_le_eight (n + 1)
  exact ⟨n + 1 + j, Or.inl hj, by omega⟩

private lemma nth_lt_nth_resetSet {k n : ℕ} :
    Nat.nth (· ∈ resetSet ptmSeq) k < Nat.nth (· ∈ resetSet ptmSeq) n ↔ k < n :=
  Nat.nth_lt_nth (p := (· ∈ resetSet ptmSeq)) infinite_resetSet_ptmSeq

private lemma nth_le_nth_resetSet {k n : ℕ} :
    Nat.nth (· ∈ resetSet ptmSeq) k ≤ Nat.nth (· ∈ resetSet ptmSeq) n ↔ k ≤ n :=
  Nat.nth_le_nth (p := (· ∈ resetSet ptmSeq)) infinite_resetSet_ptmSeq

private lemma nth_mem_resetSet (n : ℕ) :
    Nat.nth (· ∈ resetSet ptmSeq) n ∈ resetSet ptmSeq :=
  Nat.nth_mem_of_infinite (p := (· ∈ resetSet ptmSeq)) infinite_resetSet_ptmSeq n

private lemma nth_succ_eq_of_mem_of_forall_notMem {k m : ℕ}
    (hk : Nat.nth (· ∈ resetSet ptmSeq) k < m) (hm : m ∈ resetSet ptmSeq)
    (hnone : ∀ x, Nat.nth (· ∈ resetSet ptmSeq) k < x → x < m → x ∉ resetSet ptmSeq) :
    Nat.nth (· ∈ resetSet ptmSeq) (k + 1) = m := by
  have hle : Nat.nth (· ∈ resetSet ptmSeq) (k + 1) ≤ m := by
    by_contra! hlt
    exact (Nat.le_nth_of_lt_nth_succ hlt hm).not_gt hk
  have hge : m ≤ Nat.nth (· ∈ resetSet ptmSeq) (k + 1) := by
    by_contra! hlt
    exact hnone _ (nth_lt_nth_resetSet.mpr (Nat.lt_succ_self k)) hlt (nth_mem_resetSet (k + 1))
  omega

private lemma nth_resetSet_ptmSeq_one : Nat.nth (· ∈ resetSet ptmSeq) 1 = 3 := by
  refine nth_succ_eq_of_mem_of_forall_notMem (by rw [nth_resetSet_zero]; omega)
    three_mem_resetSet_ptmSeq fun x hx1 hx2 ↦ ?_
  rw [nth_resetSet_zero] at hx1
  obtain rfl | rfl : x = 1 ∨ x = 2 := by omega
  exacts [one_notMem_resetSet_ptmSeq, two_notMem_resetSet_ptmSeq]

private lemma nth_succ_of_pattern_at {k r : ℕ} {t : Fin 4}
    (hk : Nat.nth (· ∈ resetSet ptmSeq) k = r)
    (hpat : ∀ j < (ptmResetPattern t).length, ptmSeq (r + j) = (ptmResetPattern t).getD j 0) :
    Nat.nth (· ∈ resetSet ptmSeq) (k + 1) = r + ptmResetGap t := by
  obtain ⟨hmem, hnone⟩ := reset_gap_of_pattern hpat
  have hg_pos : 0 < ptmResetGap t := by fin_cases t <;> decide
  refine nth_succ_eq_of_mem_of_forall_notMem (by omega) hmem fun x hx1 hx2 ↦ ?_
  rw [show x = r + (x - r) by omega]
  exact hnone (x - r) (by omega) (by omega)

private lemma nth_succ_sub_nth_resetSet_ptmSeq_mem (k : ℕ) :
    Nat.nth (· ∈ resetSet ptmSeq) (k + 1) - Nat.nth (· ∈ resetSet ptmSeq) k ∈
      ({3, 5, 7, 9} : Set ℕ) := by
  cases k with
  | zero =>
    rw [Nat.zero_add, nth_resetSet_ptmSeq_one, nth_resetSet_zero]; simp
  | succ m =>
    have hr_pos : 0 < Nat.nth (· ∈ resetSet ptmSeq) (m + 1) := by
      have h0 := nth_lt_nth_resetSet.mpr (Nat.succ_pos m)
      rwa [nth_resetSet_zero] at h0
    have hr_mem := (mem_resetSet_iff ptmSeq _).mp (nth_mem_resetSet (m + 1))
    obtain ⟨t, hpat⟩ := exists_ptmResetPattern_of_010 (hr_mem.resolve_right hr_pos.ne')
    rw [nth_succ_of_pattern_at rfl hpat, Nat.add_sub_cancel_left]
    fin_cases t <;> simp [ptmResetGap]

/-- The reset set `resetSet ptmSeq` has bounded consecutive gaps `≤ 9`. -/
theorem hasBoundedGaps_resetSet_ptmSeq : HasBoundedGaps (resetSet ptmSeq) 9 := by
  rw [hasBoundedGaps_iff]
  refine ⟨infinite_resetSet_ptmSeq, fun k ↦ ?_⟩
  have hmem := nth_succ_sub_nth_resetSet_ptmSeq_mem k
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with h | h | h | h <;> omega

private lemma initial_resets_ptmSeq :
    Nat.nth (· ∈ resetSet ptmSeq) 2 = 10 ∧
      Nat.nth (· ∈ resetSet ptmSeq) 3 = 15 ∧
      Nat.nth (· ∈ resetSet ptmSeq) 4 = 18 ∧
      Nat.nth (· ∈ resetSet ptmSeq) 5 = 27 := by
  have hp3 := ptmSeq_pattern_of_matches (s := 3) (t := 2) thueMorse_zero thueMorse_one
    matchesPattern_specific.1
  have h2 : Nat.nth (· ∈ resetSet ptmSeq) 2 = 10 :=
    (nth_succ_of_pattern_at (t := 2) nth_resetSet_ptmSeq_one (by simpa using hp3)).trans rfl
  have hp10 := ptmSeq_pattern_of_matches (s := 10) (t := 1) thueMorse_zero thueMorse_one
    matchesPattern_specific.2.1
  have h3 : Nat.nth (· ∈ resetSet ptmSeq) 3 = 15 :=
    (nth_succ_of_pattern_at (t := 1) h2 (by simpa using hp10)).trans rfl
  have hp15 := ptmSeq_pattern_of_matches (s := 15) (t := 0) thueMorse_zero thueMorse_one
    matchesPattern_specific.2.2.1
  have h4 : Nat.nth (· ∈ resetSet ptmSeq) 4 = 18 :=
    (nth_succ_of_pattern_at (t := 0) h3 (by simpa using hp15)).trans rfl
  have htm2 : thueMorse 2 = true := by simpa using thueMorse_two_pow 1
  have hp18 := ptmSeq_pattern_of_matches (s := 2) (t := 3) thueMorse_one htm2
    matchesPattern_specific.2.2.2.1
  have h5 : Nat.nth (· ∈ resetSet ptmSeq) 5 = 27 :=
    (nth_succ_of_pattern_at (t := 3) h4 (by simpa using hp18)).trans rfl
  exact ⟨h2, h3, h4, h5⟩

/-- The set of consecutive gaps `n_{k+1} - n_k` between elements of `resetSet ptmSeq` is
precisely `{3, 5, 7, 9}`. -/
theorem resetSet_ptmSeq_gaps :
    {d : ℕ | ∃ k : ℕ, Nat.nth (· ∈ resetSet ptmSeq) (k + 1) -
      Nat.nth (· ∈ resetSet ptmSeq) k = d} = {3, 5, 7, 9} := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro d ⟨k, rfl⟩
    exact nth_succ_sub_nth_resetSet_ptmSeq_mem k
  · obtain ⟨h2, h3, h4, h5⟩ := initial_resets_ptmSeq
    rintro d (rfl | rfl | rfl | rfl)
    · exact ⟨0, by rw [Nat.zero_add, nth_resetSet_ptmSeq_one, nth_resetSet_zero]⟩
    · exact ⟨2, by rw [h3, h2]⟩
    · exact ⟨1, by rw [h2, nth_resetSet_ptmSeq_one]⟩
    · exact ⟨4, by rw [h5, h4]⟩

/-! ### 2. Auxiliary polynomials `d_{-1}, ..., d_6` and rational-function ratios `h_0, ..., h_6` -/

/-- The eight auxiliary bivariate polynomials `d_{-1}, d_0, d_1, d_2, d_3, d_4, d_5, d_6 ∈ ℚ[a, b]`
governing the numerator and denominator polynomials of consecutive ratios for `ptmSeq`. -/
noncomputable def ptmAuxPoly : Fin 8 → MetaFibPolyRing
  | 0 => 1
  | 1 => 1
  | 2 => MvPolynomial.X 0 + MvPolynomial.X 1
  | 3 => MvPolynomial.X 0 ^ 2 + (MvPolynomial.X 0 + 1) * MvPolynomial.X 1
  | 4 =>
    MvPolynomial.X 0 ^ 3 +
      MvPolynomial.X 1 * (MvPolynomial.X 0 ^ 2 + 2 * MvPolynomial.X 0 + MvPolynomial.X 1)
  | 5 =>
    MvPolynomial.X 0 ^ 4 +
      MvPolynomial.X 1 *
        (MvPolynomial.X 0 ^ 3 + 3 * MvPolynomial.X 0 ^ 2 +
          2 * MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 1)
  | 6 =>
    MvPolynomial.X 0 ^ 5 +
      MvPolynomial.X 1 *
        (MvPolynomial.X 0 ^ 4 + 4 * MvPolynomial.X 0 ^ 3 +
          3 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 +
          3 * MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 1 ^ 2)
  | 7 =>
    MvPolynomial.X 0 ^ 6 +
      MvPolynomial.X 1 *
        (MvPolynomial.X 0 ^ 5 + 5 * MvPolynomial.X 0 ^ 4 +
          4 * MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 +
          6 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 +
          3 * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 + MvPolynomial.X 1 ^ 2)

/-- Explicit polynomial characterization of `ptmAuxPoly` across all `8` indices. -/
theorem ptmAuxPoly_def (i : Fin 8) :
    ptmAuxPoly i =
      let a : MetaFibPolyRing := MvPolynomial.X 0
      let b : MetaFibPolyRing := MvPolynomial.X 1
      match i with
      | 0 => 1
      | 1 => 1
      | 2 => a + b
      | 3 => a ^ 2 + (a + 1) * b
      | 4 => a ^ 3 + b * (a ^ 2 + 2 * a + b)
      | 5 => a ^ 4 + b * (a ^ 3 + 3 * a ^ 2 + 2 * a * b + b)
      | 6 => a ^ 5 + b * (a ^ 4 + 4 * a ^ 3 + 3 * a ^ 2 * b + 3 * a * b + b ^ 2)
      | 7 => a ^ 6 + b * (a ^ 5 + 5 * a ^ 4 + 4 * a ^ 3 * b + 6 * a ^ 2 * b +
          3 * a * b ^ 2 + b ^ 2) := by
  fin_cases i <;> rfl

/-- Every auxiliary polynomial `ptmAuxPoly i` (`i : Fin 8`) coincides with the `i`-th term of the
unshifted base recurrence `metaFibBaseSeq (MvPolynomial.X 0) (MvPolynomial.X 1)`. -/
theorem ptmAuxPoly_eq_metaFibBaseSeq (i : Fin 8) :
    ptmAuxPoly i = metaFibBaseSeq (MvPolynomial.X 0) (MvPolynomial.X 1) i.1 := by
  fin_cases i
  · rfl
  · rfl
  all_goals
    dsimp only [ptmAuxPoly]
    simp only [metaFibBaseSeq_add_two, Nat.zero_add, metaFibBaseSeq_zero, metaFibBaseSeq_one]
    ring

private def fib8 : Fin 8 → ℕ
  | 0 => 1 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 5 | 5 => 8 | 6 => 13 | 7 => 21

private lemma eval_one_one_ptmAuxPoly (i : Fin 8) :
    MvPolynomial.eval ![(1 : ℚ), 1] (ptmAuxPoly i) = (fib8 i : ℚ) := by
  fin_cases i <;> norm_num [ptmAuxPoly, fib8]

/-- Every auxiliary polynomial `ptmAuxPoly i` (`i : Fin 8`) embeds to a nonzero element of
`ℚ(a, b)`. -/
theorem algebraMap_ptmAuxPoly_ne_zero (i : Fin 8) :
    algebraMap MetaFibPolyRing MetaFibRatField (ptmAuxPoly i) ≠ 0 := by
  rw [map_ne_zero_iff _ (IsFractionRing.injective MetaFibPolyRing MetaFibRatField)]
  intro h0
  have heval := eval_one_one_ptmAuxPoly i
  rw [h0, map_zero, eq_comm, Nat.cast_eq_zero] at heval
  clear h0
  revert i heval
  decide

/-- Embedding `ptmAuxPoly i` into `ℚ(a, b)` yields `metaFibBaseSeq paramA paramB i`. -/
theorem algebraMap_ptmAuxPoly_eq_metaFibBaseSeq (i : Fin 8) :
    algebraMap MetaFibPolyRing MetaFibRatField (ptmAuxPoly i) =
      metaFibBaseSeq paramA paramB i.1 := by
  rw [ptmAuxPoly_eq_metaFibBaseSeq, map_metaFibBaseSeq, ← paramA_def, ← paramB_def]

/-- The seven consecutive rational-function quotients `h_i = d_i / d_{i - 1} ∈ ℚ(a, b)`
(`i : Fin 7`) attained by `metaFibRatRatio ptmSeq`. -/
noncomputable def ptmRatRatioVal (i : Fin 7) : MetaFibRatField :=
  algebraMap MetaFibPolyRing MetaFibRatField (ptmAuxPoly i.succ) /
    algebraMap MetaFibPolyRing MetaFibRatField (ptmAuxPoly i.castSucc)

/-- Definitional unfolding of `ptmRatRatioVal`. -/
theorem ptmRatRatioVal_def (i : Fin 7) :
    ptmRatRatioVal i =
      algebraMap MetaFibPolyRing MetaFibRatField (ptmAuxPoly i.succ) /
        algebraMap MetaFibPolyRing MetaFibRatField (ptmAuxPoly i.castSucc) :=
  rfl

@[simp, grind =]
theorem ptmRatRatioVal_zero : ptmRatRatioVal 0 = 1 := by
  rw [ptmRatRatioVal_def]; simp [ptmAuxPoly]

@[simp, grind =]
theorem ptmRatRatioVal_one : ptmRatRatioVal 1 = paramA + paramB := by
  rw [ptmRatRatioVal_def, paramA_def, paramB_def]; simp [ptmAuxPoly]

/-- The seven universal rational functions `ptmRatRatioVal 0, ..., ptmRatRatioVal 6` in `ℚ(a, b)`
are pairwise distinct. -/
theorem injective_ptmRatRatioVal : Function.Injective ptmRatRatioVal := by
  intro i j hij
  rw [ptmRatRatioVal_def, ptmRatRatioVal_def,
    div_eq_div_iff (algebraMap_ptmAuxPoly_ne_zero i.castSucc)
      (algebraMap_ptmAuxPoly_ne_zero j.castSucc),
    ← map_mul, ← map_mul] at hij
  have hpoly := IsFractionRing.injective MetaFibPolyRing MetaFibRatField hij
  have heval := congr_arg (MvPolynomial.eval ![(1 : ℚ), 1]) hpoly
  simp only [map_mul, eval_one_one_ptmAuxPoly, ← Nat.cast_mul, Nat.cast_inj] at heval
  have hdec : ∀ x y : Fin 7, fib8 x.succ * fib8 y.castSucc = fib8 y.succ * fib8 x.castSucc →
      x = y := by decide
  exact hdec i j heval

/-! ### 3. Automaticity, exact `7`-element ratio set, and infinite fiber multiplicity -/

private lemma metaFibBaseSeq_param_ne_zero {k : ℕ} (hk : k < 8) :
    metaFibBaseSeq paramA paramB k ≠ 0 := by
  rw [← algebraMap_ptmAuxPoly_eq_metaFibBaseSeq ⟨k, hk⟩]
  exact algebraMap_ptmAuxPoly_ne_zero ⟨k, hk⟩

private lemma ptmRatRatioVal_eq_base_div (i : Fin 7) :
    ptmRatRatioVal i =
      metaFibBaseSeq paramA paramB (i.1 + 1) / metaFibBaseSeq paramA paramB i.1 := by
  rw [ptmRatRatioVal_def, algebraMap_ptmAuxPoly_eq_metaFibBaseSeq,
    algebraMap_ptmAuxPoly_eq_metaFibBaseSeq, Fin.val_succ, Fin.val_castSucc]

private lemma step_zero_ptmRatRatioVal {x : ℕ} (hx : x < 6) :
    paramA + paramB / ptmRatRatioVal ⟨x, by omega⟩ = ptmRatRatioVal ⟨x + 1, by omega⟩ := by
  rw [ptmRatRatioVal_eq_base_div, ptmRatRatioVal_eq_base_div]
  dsimp only
  have h0 := metaFibBaseSeq_param_ne_zero (k := x) (by omega)
  have h1 := metaFibBaseSeq_param_ne_zero (k := x + 1) (by omega)
  rw [metaFibBaseSeq_add_two paramA paramB x]
  field_simp

private lemma step_one_succ_ptmRatRatioVal {x : ℕ} (hx : x < 6) :
    paramA / ptmRatRatioVal ⟨x + 1, by omega⟩ +
        paramB / (ptmRatRatioVal ⟨x + 1, by omega⟩ * ptmRatRatioVal ⟨x, by omega⟩) =
      ptmRatRatioVal 0 := by
  rw [ptmRatRatioVal_zero, ptmRatRatioVal_eq_base_div, ptmRatRatioVal_eq_base_div]
  dsimp only
  have h0 := metaFibBaseSeq_param_ne_zero (k := x) (by omega)
  have h1 := metaFibBaseSeq_param_ne_zero (k := x + 1) (by omega)
  have h2 := metaFibBaseSeq_param_ne_zero (k := x + 2) (by omega)
  have hrec := metaFibBaseSeq_add_two paramA paramB x
  field_simp
  linear_combination -hrec

private lemma step_one_zero_ptmRatRatioVal {x : ℕ} (hx : x < 6) :
    paramA / ptmRatRatioVal 0 + paramB / (ptmRatRatioVal 0 * ptmRatRatioVal ⟨x, by omega⟩) =
      ptmRatRatioVal ⟨x + 1, by omega⟩ := by
  rw [ptmRatRatioVal_zero, div_one, one_mul]
  exact step_zero_ptmRatRatioVal hx

private def ptmPatternRatioIdx : (t : Fin 4) → Fin (ptmResetGap t) → Fin 7
  | 0 => ![0, 1, 2]
  | 1 => ![0, 1, 0, 2, 3]
  | 2 => ![0, 1, 2, 0, 3, 4, 5]
  | 3 => ![0, 1, 0, 2, 3, 4, 0, 5, 6]

private lemma metaFibRatRatio_step_zero {r j x : ℕ} (hr : 2 ≤ r) (hj : 2 ≤ j) (hx : x < 6)
    (hu : ptmSeq (r + (j + 1)) = 0)
    (hprev : metaFibRatRatio ptmSeq (r + (j - 1)) = ptmRatRatioVal ⟨x, by omega⟩) :
    metaFibRatRatio ptmSeq (r + j) = ptmRatRatioVal ⟨x + 1, by omega⟩ := by
  rw [metaFibRatRatio_of_eq_zero ptmSeq (by omega) (by simpa [Nat.add_assoc] using hu),
    show r + j - 1 = r + (j - 1) by omega, hprev, step_zero_ptmRatRatioVal hx]

private lemma metaFibRatRatio_step_one_succ {r j x : ℕ} (hr : 2 ≤ r) (hj : 2 ≤ j) (hx : x < 6)
    (hu : ptmSeq (r + (j + 1)) = 1)
    (hprev2 : metaFibRatRatio ptmSeq (r + (j - 2)) = ptmRatRatioVal ⟨x, by omega⟩)
    (hprev1 : metaFibRatRatio ptmSeq (r + (j - 1)) = ptmRatRatioVal ⟨x + 1, by omega⟩) :
    metaFibRatRatio ptmSeq (r + j) = ptmRatRatioVal 0 := by
  rw [metaFibRatRatio_of_eq_one ptmSeq (by omega) (by simpa [Nat.add_assoc] using hu),
    show r + j - 1 = r + (j - 1) by omega, show r + j - 2 = r + (j - 2) by omega,
    hprev1, hprev2, step_one_succ_ptmRatRatioVal hx]

private lemma metaFibRatRatio_step_one_zero {r j x : ℕ} (hr : 2 ≤ r) (hj : 2 ≤ j) (hx : x < 6)
    (hu : ptmSeq (r + (j + 1)) = 1)
    (hprev2 : metaFibRatRatio ptmSeq (r + (j - 2)) = ptmRatRatioVal ⟨x, by omega⟩)
    (hprev1 : metaFibRatRatio ptmSeq (r + (j - 1)) = ptmRatRatioVal 0) :
    metaFibRatRatio ptmSeq (r + j) = ptmRatRatioVal ⟨x + 1, by omega⟩ := by
  rw [metaFibRatRatio_of_eq_one ptmSeq (by omega) (by simpa [Nat.add_assoc] using hu),
    show r + j - 1 = r + (j - 1) by omega, show r + j - 2 = r + (j - 2) by omega,
    hprev1, hprev2, step_one_zero_ptmRatRatioVal hx]

private lemma metaFibRatRatio_eq_of_pattern {r : ℕ} (hr : 2 ≤ r) {t : Fin 4}
    (hpat : ∀ j < (ptmResetPattern t).length, ptmSeq (r + j) = (ptmResetPattern t).getD j 0)
    (j : Fin (ptmResetGap t)) :
    metaFibRatRatio ptmSeq (r + j.1) = ptmRatRatioVal (ptmPatternRatioIdx t j) := by
  have hr_mem : r ∈ resetSet ptmSeq := mem_resetSet_of_pattern hpat
  have hj0 : metaFibRatRatio ptmSeq (r + 0) = ptmRatRatioVal 0 := by
    rw [Nat.add_zero, metaFibRatRatio_reset_zero ptmSeq hr hr_mem, ptmRatRatioVal_zero]
  have hj1 : metaFibRatRatio ptmSeq (r + 1) = ptmRatRatioVal 1 := by
    rw [metaFibRatRatio_reset_one ptmSeq hr hr_mem, ptmRatRatioVal_one]
  fin_cases t
  · have hj2 := metaFibRatRatio_step_zero hr (by omega) (x := 1) (by omega) (hpat 3 (by decide)) hj1
    fin_cases j <;> assumption
  · have hj2 := metaFibRatRatio_step_one_succ hr (by omega) (x := 0) (by omega)
      (hpat 3 (by decide)) hj0 hj1
    have hj3 := metaFibRatRatio_step_one_zero hr (by omega) (x := 1) (by omega)
      (hpat 4 (by decide)) hj1 hj2
    have hj4 := metaFibRatRatio_step_zero hr (by omega) (x := 2) (by omega) (hpat 5 (by decide)) hj3
    fin_cases j <;> assumption
  · have hj2 := metaFibRatRatio_step_zero hr (by omega) (x := 1) (by omega) (hpat 3 (by decide)) hj1
    have hj3 := metaFibRatRatio_step_one_succ hr (by omega) (x := 1) (by omega)
      (hpat 4 (by decide)) hj1 hj2
    have hj4 := metaFibRatRatio_step_one_zero hr (by omega) (x := 2) (by omega)
      (hpat 5 (by decide)) hj2 hj3
    have hj5 := metaFibRatRatio_step_zero hr (by omega) (x := 3) (by omega) (hpat 6 (by decide)) hj4
    have hj6 := metaFibRatRatio_step_zero hr (by omega) (x := 4) (by omega) (hpat 7 (by decide)) hj5
    fin_cases j <;> assumption
  · have hj2 := metaFibRatRatio_step_one_succ hr (by omega) (x := 0) (by omega)
      (hpat 3 (by decide)) hj0 hj1
    have hj3 := metaFibRatRatio_step_one_zero hr (by omega) (x := 1) (by omega)
      (hpat 4 (by decide)) hj1 hj2
    have hj4 := metaFibRatRatio_step_zero hr (by omega) (x := 2) (by omega) (hpat 5 (by decide)) hj3
    have hj5 := metaFibRatRatio_step_zero hr (by omega) (x := 3) (by omega) (hpat 6 (by decide)) hj4
    have hj6 := metaFibRatRatio_step_one_succ hr (by omega) (x := 3) (by omega)
      (hpat 7 (by decide)) hj4 hj5
    have hj7 := metaFibRatRatio_step_one_zero hr (by omega) (x := 4) (by omega)
      (hpat 8 (by decide)) hj5 hj6
    have hj8 := metaFibRatRatio_step_zero hr (by omega) (x := 5) (by omega) (hpat 9 (by decide)) hj7
    fin_cases j <;> assumption

private noncomputable def stepRatioPair (p : MetaFibRatField × MetaFibRatField)
    (ε : Fin 2) : MetaFibRatField × MetaFibRatField :=
  if ε = 0 then (p.2, paramA + paramB / p.2)
  else (p.2, paramA / p.2 + paramB / (p.2 * p.1))

private noncomputable def evalFromOffset (w : Fin 13 → Fin 2) (j : ℕ) :
    ℕ → MetaFibRatField × MetaFibRatField
  | 0 => (1, paramA + paramB)
  | d + 1 =>
    stepRatioPair (evalFromOffset w j d) (if h : j + 5 + d < 13 then w ⟨j + 5 + d, h⟩ else 0)

private lemma evalFromOffset_eq_ratio_pair {n j : ℕ} (hj : j ≤ 8)
    (h010 : ptmSeq (n + 2 + j) = 0 ∧ ptmSeq (n + 3 + j) = 1 ∧ ptmSeq (n + 4 + j) = 0) :
    ∀ {d : ℕ}, d ≤ 8 - j →
      evalFromOffset (fun i : Fin 13 ↦ ptmSeq (n + i.1)) j d =
        (metaFibRatRatio ptmSeq (n + 2 + j + d),
          metaFibRatRatio ptmSeq (n + 2 + j + d + 1)) := by
  intro d
  induction d with
  | zero =>
    intro _
    have hmem : n + 2 + j ∈ resetSet ptmSeq :=
      Or.inl (by simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h010)
    simp only [evalFromOffset, Nat.add_zero]
    rw [metaFibRatRatio_reset_zero ptmSeq (by omega) hmem,
      metaFibRatRatio_reset_one ptmSeq (by omega) hmem]
  | succ d ih =>
    intro hd
    have hlt : j + 5 + d < 13 := by omega
    rw [evalFromOffset, dite_eq_left hlt, ih (by omega), stepRatioPair]
    dsimp only
    have hidx : n + (j + 5 + d) = (n + 2 + j + d + 2) + 1 := by omega
    have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> simp
    rcases hfin2 (ptmSeq (n + (j + 5 + d))) with hbit | hbit
    · rw [ite_eq_left hbit]
      refine Prod.ext (congrArg (metaFibRatRatio ptmSeq) (by omega)) ?_
      rw [hidx] at hbit
      rw [show n + 2 + j + (d + 1) + 1 = n + 2 + j + d + 2 by omega,
        metaFibRatRatio_of_eq_zero ptmSeq (by omega) hbit]
      exact congrArg (fun t ↦ paramA + paramB / metaFibRatRatio ptmSeq t) (by omega)
    · rw [ite_eq_right (by rw [hbit]; decide)]
      refine Prod.ext (congrArg (metaFibRatRatio ptmSeq) (by omega)) ?_
      rw [hidx] at hbit
      rw [show n + 2 + j + (d + 1) + 1 = n + 2 + j + d + 2 by omega,
        metaFibRatRatio_of_eq_one ptmSeq (by omega) hbit,
        show n + 2 + j + d + 2 - 1 = n + 2 + j + d + 1 by omega,
        show n + 2 + j + d + 2 - 2 = n + 2 + j + d by omega]

private noncomputable def evalWindowAux (w : Fin 13 → Fin 2) : ℕ → MetaFibRatField
  | 0 => 1
  | k + 1 =>
    let j := 9 - (k + 1)
    if hj : j + 4 < 13 then
      if w ⟨j + 2, by omega⟩ = 0 ∧ w ⟨j + 3, by omega⟩ = 1 ∧ w ⟨j + 4, hj⟩ = 0 then
        (evalFromOffset w j (8 - j)).1
      else evalWindowAux w k
    else 1

private lemma evalWindowAux_eq_metaFibRatRatio (n : ℕ) :
    ∀ {k : ℕ}, k ≤ 9 →
      (∃ j, 9 - k ≤ j ∧ j ≤ 8 ∧
        ptmSeq (n + 2 + j) = 0 ∧ ptmSeq (n + 3 + j) = 1 ∧ ptmSeq (n + 4 + j) = 0) →
      evalWindowAux (fun i : Fin 13 ↦ ptmSeq (n + i.1)) k = metaFibRatRatio ptmSeq (n + 10) := by
  intro k
  induction k with
  | zero => rintro _ ⟨j, hj1, hj2, -⟩; omega
  | succ k ih =>
    intro hk ⟨j, hjlo, hjhi, hj010⟩
    set j₀ := 9 - (k + 1)
    rw [evalWindowAux, dite_eq_left (by omega : j₀ + 4 < 13)]
    dsimp only
    by_cases hcond :
        ptmSeq (n + (j₀ + 2)) = 0 ∧ ptmSeq (n + (j₀ + 3)) = 1 ∧ ptmSeq (n + (j₀ + 4)) = 0
    · rw [ite_eq_left hcond]
      have h010' : ptmSeq (n + 2 + j₀) = 0 ∧ ptmSeq (n + 3 + j₀) = 1 ∧ ptmSeq (n + 4 + j₀) = 0 := by
        simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hcond
      rw [evalFromOffset_eq_ratio_pair (n := n) (j := j₀) (by omega) h010' le_rfl]
      exact congrArg (metaFibRatRatio ptmSeq) (by omega)
    · rw [ite_eq_right hcond]
      have hj_ne : j ≠ j₀ := by
        rintro rfl
        exact hcond (by simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hj010)
      exact ih (by omega) ⟨j, by omega, hjhi, hj010⟩

private lemma isAutomatic_pi_fin :
    ∀ (m : ℕ) (g : Fin m → ℕ → Fin 2), (∀ i, IsAutomatic 2 (g i)) →
      IsAutomatic 2 (fun n (i : Fin m) ↦ g i n)
  | 0, _, _ => by
    convert isAutomatic_const (k := 2) (fun i : Fin 0 ↦ i.elim0) with n i
  | m + 1, g, hg => by
    convert (hg 0).map₂ (isAutomatic_pi_fin m (fun i ↦ g i.succ) (fun i ↦ hg i.succ))
      (fun (x : Fin 2) (xs : Fin m → Fin 2) ↦ Fin.cons (α := fun _ ↦ Fin 2) x xs) with n i
    cases i using Fin.cases <;> rfl

/-- For the Prouhet–Thue–Morse sequence `ptmSeq`, the consecutive rational-function ratio sequence
`metaFibRatRatio ptmSeq` in `ℚ(a, b)` is `2`-automatic. -/
theorem isAutomatic_metaFibRatRatio_ptmSeq : IsAutomatic 2 (metaFibRatRatio ptmSeq) := by
  have hW : IsAutomatic 2 (fun n (i : Fin 13) ↦ ptmSeq (n + i.1)) :=
    isAutomatic_pi_fin 13 (fun i n ↦ ptmSeq (n + i.1)) fun i ↦
      isAutomatic_ptmSeq.comp_add_right i.1
  have hshift : IsAutomatic 2 (fun n ↦ metaFibRatRatio ptmSeq (n + 10)) := by
    convert hW.map (fun w ↦ evalWindowAux w 9) with n
    symm
    obtain ⟨j, hj, h010⟩ := exists_ptmSeq_010_le_eight (n + 2)
    refine evalWindowAux_eq_metaFibRatRatio n le_rfl ⟨j, by omega, hj, ?_⟩
    simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h010
  exact (isAutomatic_comp_add_right_iff 10).mp hshift

/-- Each of the `7` universal ratios `ptmRatRatioVal i` (`i : Fin 7`) is attained by
`metaFibRatRatio ptmSeq n` for infinitely many `n ∈ ℕ`. -/
theorem infinite_metaFibRatRatio_ptmSeq_eq (i : Fin 7) :
    {n : ℕ | metaFibRatRatio ptmSeq n = ptmRatRatioVal i}.Infinite := by
  let off : Fin 7 → Fin 9 := ![0, 1, 3, 4, 5, 7, 8]
  have hoff_idx : ptmPatternRatioIdx 3 (off i) = i := by fin_cases i <;> decide
  let f : ℕ → ℕ := fun m ↦ 16 * 2 ^ (m + 1) + 2 + (off i).1
  have hf_strict : StrictMono f := by
    refine strictMono_nat_of_lt_succ fun m ↦ ?_
    have := Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self (m + 1))
    dsimp only [f]; omega
  refine (Set.infinite_range_of_injective hf_strict.injective).mono ?_
  rintro _ ⟨m, rfl⟩
  change metaFibRatRatio ptmSeq (16 * 2 ^ (m + 1) + 2 + (off i).1) = ptmRatRatioVal i
  rw [metaFibRatRatio_eq_of_pattern (by omega) (ptmSeq_dyadic_two_eq_pattern_three m) (off i),
    hoff_idx]

/-- For every `i : Fin 7`, there exist infinitely many `n ∈ ℕ` satisfying
`metaFibRat ptmSeq (n + 1) = ptmRatRatioVal i * metaFibRat ptmSeq n` in `ℚ(a, b)`. -/
theorem infinite_ptmSeq_metaFibRat_eq_mul (i : Fin 7) :
    {n : ℕ | metaFibRat ptmSeq (n + 1) = ptmRatRatioVal i * metaFibRat ptmSeq n}.Infinite := by
  refine (infinite_metaFibRatRatio_ptmSeq_eq i).mono fun n hn ↦ ?_
  change metaFibRatRatio ptmSeq n = ptmRatRatioVal i at hn
  rwa [metaFibRatRatio_def, div_eq_iff (metaFibRat_ne_zero ptmSeq n)] at hn

private lemma metaFibRatRatio_ptmSeq_mem_range (n : ℕ) :
    metaFibRatRatio ptmSeq n ∈ Set.range ptmRatRatioVal := by
  match n with
  | 0 => exact ⟨0, by rw [metaFibRatRatio_zero, ptmRatRatioVal_zero]⟩
  | 1 => exact ⟨1, by rw [metaFibRatRatio_one, ptmRatRatioVal_one]⟩
  | 2 =>
    refine ⟨2, ?_⟩
    rw [metaFibRatRatio_of_eq_zero ptmSeq le_rfl ptmSeq_val_small.2.1,
      show (2 : ℕ) - 1 = 1 from rfl, metaFibRatRatio_one, ← ptmRatRatioVal_one]
    exact (step_zero_ptmRatRatioVal (x := 1) (by omega)).symm
  | m + 3 =>
    classical
    let S : Finset ℕ := (Finset.Icc 3 (m + 3)).filter (· ∈ resetSet ptmSeq)
    have h3_mem : 3 ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, three_mem_resetSet_ptmSeq⟩
    set r := S.max' ⟨3, h3_mem⟩
    obtain ⟨hr_Icc, hr_reset⟩ := Finset.mem_filter.mp (Finset.max'_mem S ⟨3, h3_mem⟩)
    obtain ⟨hr_ge3, hr_le⟩ := Finset.mem_Icc.mp hr_Icc
    obtain ⟨t, hpat⟩ :=
      exists_ptmResetPattern_of_010 (((mem_resetSet_iff ptmSeq r).mp hr_reset).resolve_right
        (by omega))
    obtain ⟨hmem_next, _⟩ := reset_gap_of_pattern hpat
    have hlt_gap : m + 3 - r < ptmResetGap t := by
      by_contra! hge
      have hle_max : r + ptmResetGap t ≤ r := Finset.le_max' S _
        (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hmem_next⟩)
      have hg_pos : 0 < ptmResetGap t := by fin_cases t <;> decide
      omega
    let j : Fin (ptmResetGap t) := ⟨m + 3 - r, hlt_gap⟩
    refine ⟨ptmPatternRatioIdx t j, ?_⟩
    rw [← metaFibRatRatio_eq_of_pattern (by omega) hpat j]
    exact congrArg (metaFibRatRatio ptmSeq) (Nat.add_sub_of_le hr_le)

/-- The universal consecutive ratio set `ratFuncRatioSet ptmSeq` in `ℚ(a, b)` equals
`Set.range ptmRatRatioVal`. -/
theorem ratFuncRatioSet_ptmSeq :
    ratFuncRatioSet ptmSeq = Set.range ptmRatRatioVal := by
  rw [ratFuncRatioSet_def]
  refine Set.Subset.antisymm (fun _ ⟨n, hn⟩ ↦ hn ▸ metaFibRatRatio_ptmSeq_mem_range n) ?_
  rintro _ ⟨i, rfl⟩
  obtain ⟨n, hn⟩ := (infinite_metaFibRatRatio_ptmSeq_eq i).nonempty
  exact ⟨n, hn⟩

/-- Explicit `7`-element presentation `{h_0, h_1, h_2, h_3, h_4, h_5, h_6}` of
`ratFuncRatioSet ptmSeq`. -/
theorem ratFuncRatioSet_ptmSeq_eq :
    ratFuncRatioSet ptmSeq =
      {ptmRatRatioVal 0, ptmRatRatioVal 1, ptmRatRatioVal 2, ptmRatRatioVal 3,
        ptmRatRatioVal 4, ptmRatRatioVal 5, ptmRatRatioVal 6} := by
  rw [ratFuncRatioSet_ptmSeq]
  ext x
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> simp, ?_⟩
  rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩, ⟨6, rfl⟩]

/-- The universal consecutive ratio set `ratFuncRatioSet ptmSeq` has cardinality `7`. -/
theorem ncard_ratFuncRatioSet_ptmSeq : (ratFuncRatioSet ptmSeq).ncard = 7 := by
  rw [ratFuncRatioSet_ptmSeq, Set.ncard_range_of_injective injective_ptmRatRatioVal, Nat.card_fin]

/-- For every integer parameter pair `(a, b) ∈ ℤ²`, the guarded consecutive ratio set
`seqRatioSet (metaFib a b ptmSeq)` in `ℚ` is finite and has cardinality at most `7`. -/
theorem finite_seqRatioSet_metaFib_ptmSeq (a b : ℤ) :
    (seqRatioSet (metaFib a b ptmSeq)).Finite ∧ (seqRatioSet (metaFib a b ptmSeq)).ncard ≤ 7 := by
  have hfin : (ratFuncRatioSet ptmSeq).Finite :=
    ratFuncRatioSet_ptmSeq ▸ Set.finite_range ptmRatRatioVal
  obtain ⟨hf, hle⟩ := ncard_seqRatioSet_metaFib_le a b ptmSeq hfin
  exact ⟨hf, ncard_ratFuncRatioSet_ptmSeq ▸ hle⟩

/-! ### 4. Integral zero loci of `d_2, d_3, d_4, d_5` and degenerate specializations -/

private lemma int_dvd_one_of_gcd_one_of_dvd_pow {a b : ℤ} (hgcd : a.gcd b = 1) :
    ∀ {k : ℕ}, a ∣ b ^ k → a ∣ 1
  | 0, h => by simpa using h
  | k + 1, h => by
    rw [pow_succ] at h
    exact int_dvd_one_of_gcd_one_of_dvd_pow hgcd (Int.dvd_of_dvd_mul_left_of_gcd_one h hgcd)

private lemma int_eq_one_or_neg_one_of_dvd_one {a : ℤ} (h : a ∣ 1) : a = 1 ∨ a = -1 :=
  Int.isUnit_iff.mp (isUnit_of_dvd_one h)

private lemma exists_mul_of_gcd_one_dvd_pow {a b : ℤ} {k : ℕ} (ha : a ≠ 0)
    (hdvd : ∀ (g : ℕ) (a₁ b₁ : ℤ), 0 < g → a₁.gcd b₁ = 1 → a = a₁ * g → b = b₁ * g →
      a₁ ∣ b₁ ^ k) :
    ∃ u : ℤ, b = u * a := by
  obtain ⟨g, a₁, b₁, hg_pos, hgcd, ha_eq, hb_eq⟩ :=
    Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_left b ha)
  have h1 := int_eq_one_or_neg_one_of_dvd_one
    (int_dvd_one_of_gcd_one_of_dvd_pow hgcd (hdvd g a₁ b₁ hg_pos hgcd ha_eq hb_eq))
  refine ⟨a₁ * b₁, ?_⟩
  rcases h1 with rfl | rfl <;> (rw [ha_eq, hb_eq]; ring)

private lemma exists_mul_and_sq_of_sq_eq_sq_mul {X u Y : ℤ} (hu : u ≠ 0)
    (h : X ^ 2 = u ^ 2 * Y) :
    ∃ w : ℤ, X = u * w ∧ w ^ 2 = Y := by
  obtain ⟨g, u₁, x₁, hg_pos, hgcd, hu_eq, hx_eq⟩ :=
    Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_left X hu)
  have hg2_ne : ((g : ℤ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hg_pos.ne')
  have hred : x₁ ^ 2 = u₁ ^ 2 * Y := mul_right_cancel₀ hg2_ne <| by
    calc
      x₁ ^ 2 * (g : ℤ) ^ 2 = X ^ 2 := by rw [hx_eq]; ring
      _ = u ^ 2 * Y := h
      _ = u₁ ^ 2 * Y * (g : ℤ) ^ 2 := by rw [hu_eq]; ring
  have hu₁_unit := int_eq_one_or_neg_one_of_dvd_one
    (int_dvd_one_of_gcd_one_of_dvd_pow hgcd ⟨u₁ * Y, by rw [hred]; ring⟩)
  have hXw : X = u * (u₁ * x₁) := by
    rcases hu₁_unit with rfl | rfl <;> (rw [hu_eq, hx_eq]; ring)
  refine ⟨u₁ * x₁, hXw, mul_left_cancel₀ (pow_ne_zero 2 hu) ?_⟩
  calc
    u ^ 2 * (u₁ * x₁) ^ 2 = X ^ 2 := by rw [hXw]; ring
    _ = u ^ 2 * Y := h

private lemma eval_int_ptmAuxPoly_eq_zero_iff (i : Fin 8) (a b : ℤ) :
    MvPolynomial.eval ![(a : ℚ), (b : ℚ)] (ptmAuxPoly i) = 0 ↔
      metaFibBaseSeq a b i.1 = 0 := by
  rw [ptmAuxPoly_eq_metaFibBaseSeq, map_metaFibBaseSeq]
  simp only [MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hcast := map_metaFibBaseSeq (Int.castRingHom ℚ) a b i.1
  simp only [eq_intCast] at hcast
  rw [← hcast, Int.cast_eq_zero]

/-- Exact integer zero locus of `d_2(a, b) = a^2 + (a + 1) b`: the only solutions in `ℤ²` are
`(0, 0)` and `(-2, 4)`. -/
theorem eval_ptmAuxPoly_three_eq_zero_iff (a b : ℤ) :
    MvPolynomial.eval ![(a : ℚ), (b : ℚ)] (ptmAuxPoly 3) = 0 ↔
      (a = 0 ∧ b = 0) ∨ (a = -2 ∧ b = 4) := by
  rw [eval_int_ptmAuxPoly_eq_zero_iff]
  change metaFibBaseSeq a b 3 = 0 ↔ _
  simp only [metaFibBaseSeq_add_two, Nat.zero_add, metaFibBaseSeq_zero, metaFibBaseSeq_one]
  constructor
  · intro h
    have hfac : (a + 1) * (a + b - 1) = -1 := by linear_combination h
    obtain h1 | h1 := int_eq_one_or_neg_one_of_dvd_one (a := a + 1)
      ⟨-(a + b - 1), by linear_combination hfac⟩
    · have ha0 : a = 0 := by omega
      subst ha0; exact Or.inl ⟨rfl, by linear_combination hfac⟩
    · have ha2 : a = -2 := by omega
      subst ha2; exact Or.inr ⟨rfl, by linear_combination -hfac⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> ring

/-- Exact integer zero locus of `d_3(a, b) = a^3 + b (a^2 + 2a + b)`: the only solution in `ℤ²`
is `(0, 0)`. -/
theorem eval_ptmAuxPoly_four_eq_zero_iff (a b : ℤ) :
    MvPolynomial.eval ![(a : ℚ), (b : ℚ)] (ptmAuxPoly 4) = 0 ↔ a = 0 ∧ b = 0 := by
  rw [eval_int_ptmAuxPoly_eq_zero_iff]
  change metaFibBaseSeq a b 4 = 0 ↔ _
  simp only [metaFibBaseSeq_add_two, Nat.zero_add, metaFibBaseSeq_zero, metaFibBaseSeq_one]
  constructor
  · intro h
    by_cases ha : a = 0
    · subst ha
      exact ⟨rfl, eq_zero_of_pow_eq_zero (n := 2) (by linear_combination h)⟩
    · obtain ⟨u, rfl⟩ : ∃ u : ℤ, b = u * a := by
        refine exists_mul_of_gcd_one_dvd_pow (k := 2) ha fun g a₁ b₁ hg _ ha_eq hb_eq ↦ ?_
        have hg2 : ((g : ℤ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hg.ne')
        have h' := h; rw [ha_eq, hb_eq] at h'
        have hdiv : a₁ * (a₁ ^ 2 * g + a₁ * b₁ * g + 2 * b₁) + b₁ ^ 2 = 0 :=
          mul_right_cancel₀ hg2 (by linear_combination h')
        exact ⟨-(a₁ ^ 2 * g + a₁ * b₁ * g + 2 * b₁), by linear_combination hdiv⟩
      have h0 : a ^ 2 * ((u + 1) * (a + u + 1) - 1) = 0 := by linear_combination h
      have hquad : (u + 1) * (a + u + 1) = 1 := by
        have := (mul_eq_zero.mp h0).resolve_left (pow_ne_zero 2 ha); omega
      obtain h1 | h1 := int_eq_one_or_neg_one_of_dvd_one ⟨a + u + 1, hquad.symm⟩
      · have hu0 : u = 0 := by omega
        subst hu0; exact False.elim (ha (by linear_combination hquad))
      · have hu2 : u = -2 := by omega
        subst hu2; exact False.elim (ha (by linear_combination -hquad))
  · rintro ⟨rfl, rfl⟩; ring

private lemma eq_zero_of_sq_eq_sq_add_four {w d : ℤ} (h : w ^ 2 = d ^ 2 + 4) : d = 0 := by
  set x := |w|
  set y := |d|
  have hx0 : 0 ≤ x := abs_nonneg w
  have hy0 : 0 ≤ y := abs_nonneg d
  have hxy : x ^ 2 = y ^ 2 + 4 := by dsimp only [x, y]; rw [sq_abs, sq_abs]; exact h
  have hge1 : y + 1 ≤ x := by by_contra!; nlinarith
  have hle1 : y ≤ 1 := by
    by_contra! hy2
    have : 4 < (x - y) * (x + y) := by nlinarith
    nlinarith
  have hy_cases : y = 0 ∨ y = 1 := by omega
  rcases hy_cases with hy_zero | hy_one
  · exact abs_eq_zero.mp hy_zero
  · rw [hy_one] at hxy
    have hx2 : x ≤ 2 := by by_contra!; nlinarith
    have hx_cases : x = 0 ∨ x = 1 ∨ x = 2 := by omega
    rcases hx_cases with hx | hx | hx <;> (rw [hx] at hxy; norm_num at hxy)

/-- Exact integer zero locus of `d_4(a, b) = a^4 + b (a^3 + 3a^2 + 2ab + b)`: the only solutions in
`ℤ²` are `(0, 0)` and `(1, -1)`. -/
theorem eval_ptmAuxPoly_five_eq_zero_iff (a b : ℤ) :
    MvPolynomial.eval ![(a : ℚ), (b : ℚ)] (ptmAuxPoly 5) = 0 ↔
      (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = -1) := by
  rw [eval_int_ptmAuxPoly_eq_zero_iff]
  change metaFibBaseSeq a b 5 = 0 ↔ _
  simp only [metaFibBaseSeq_add_two, Nat.zero_add, metaFibBaseSeq_zero, metaFibBaseSeq_one]
  constructor
  · intro h
    by_cases ha : a = 0
    · subst ha
      exact Or.inl ⟨rfl, eq_zero_of_pow_eq_zero (n := 2) (by linear_combination h)⟩
    · obtain ⟨u, rfl⟩ : ∃ u : ℤ, b = u * a := by
        refine exists_mul_of_gcd_one_dvd_pow (k := 2) ha fun g a₁ b₁ hg _ ha_eq hb_eq ↦ ?_
        have hg2 : ((g : ℤ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hg.ne')
        have h' := h; rw [ha_eq, hb_eq] at h'
        have hdiv :
            a₁ * (a₁ ^ 3 * g ^ 2 + a₁ ^ 2 * b₁ * g ^ 2 + 3 * a₁ * b₁ * g + 2 * b₁ ^ 2 * g) +
              b₁ ^ 2 = 0 :=
          mul_right_cancel₀ hg2 (by linear_combination h')
        exact ⟨-(a₁ ^ 3 * g ^ 2 + a₁ ^ 2 * b₁ * g ^ 2 + 3 * a₁ * b₁ * g + 2 * b₁ ^ 2 * g),
          by linear_combination hdiv⟩
      have h0 : a ^ 2 * ((2 * a + 1) * u ^ 2 + a * (a + 3) * u + a ^ 2) = 0 := by
        linear_combination h
      have hquad := (mul_eq_zero.mp h0).resolve_left (pow_ne_zero 2 ha)
      have hdisc : (2 * (2 * a + 1) * u + a * (a + 3)) ^ 2 = a ^ 2 * ((a - 1) ^ 2 + 4) := by
        linear_combination 4 * (2 * a + 1) * hquad
      obtain ⟨w, -, hw_sq⟩ := exists_mul_and_sq_of_sq_eq_sq_mul ha hdisc
      have ha1 : a = 1 := by
        have := eq_zero_of_sq_eq_sq_add_four hw_sq; omega
      subst ha1
      have hu_fac : (u + 1) * (3 * u + 1) = 0 := by linear_combination hquad
      rcases mul_eq_zero.mp hu_fac with hu1 | hu3
      · have hu_eq : u = -1 := by omega
        subst hu_eq; exact Or.inr ⟨rfl, by ring⟩
      · omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> ring

private lemma d5_u_cases_of_vt {u v : ℤ} (hu0 : u ≠ 0) (hu1 : u ≠ -1)
    (hvt : (5 - v ^ 2) * (u + 1) = 2 * (v + 1)) : u = -3 ∨ u = 5 := by
  have ht2 : 1 ≤ (u + 1) ^ 2 := by
    have : u + 1 ≤ -1 ∨ 1 ≤ u + 1 := by omega
    rcases this with h1 | h1 <;> nlinarith
  have hsq_le : (5 - v ^ 2) ^ 2 ≤ 4 * (v + 1) ^ 2 := by
    have hsq_eq : (5 - v ^ 2) ^ 2 * (u + 1) ^ 2 = 4 * (v + 1) ^ 2 := by
      calc
        (5 - v ^ 2) ^ 2 * (u + 1) ^ 2 = ((5 - v ^ 2) * (u + 1)) ^ 2 := by ring
        _ = 4 * (v + 1) ^ 2 := by rw [hvt]; ring
    have : 0 ≤ (5 - v ^ 2) ^ 2 := sq_nonneg _
    nlinarith
  have hstrict : ∀ x : ℤ, x < -3 ∨ 3 < x → 4 * (x + 1) ^ 2 < (5 - x ^ 2) ^ 2 := by
    intro x hx
    have hp : 0 < ((x - 1) * (x + 3)) * ((x - 1) ^ 2 - 8) := by
      rcases hx with hlt | hgt <;> exact mul_pos (by nlinarith) (by nlinarith)
    linarith [show ((x - 1) * (x + 3)) * ((x - 1) ^ 2 - 8) = (5 - x ^ 2) ^ 2 - 4 * (x + 1) ^ 2
      by ring]
  have hv_lo : -3 ≤ v := by by_contra! hlt; linarith [hstrict v (Or.inl hlt)]
  have hv_hi : v ≤ 3 := by by_contra! hgt; linarith [hstrict v (Or.inr hgt)]
  have hv_cases : v = -3 ∨ v = -2 ∨ v = -1 ∨ v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
  rcases hv_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- Exact integer zero locus of `d_5(a, b) = a^5 + b (a^4 + 4a^3 + 3a^2 b + 3ab + b^2)`: the only
solutions in `ℤ²` are `(0, 0)` and `(2, -2)`. -/
theorem eval_ptmAuxPoly_six_eq_zero_iff (a b : ℤ) :
    MvPolynomial.eval ![(a : ℚ), (b : ℚ)] (ptmAuxPoly 6) = 0 ↔
      (a = 0 ∧ b = 0) ∨ (a = 2 ∧ b = -2) := by
  rw [eval_int_ptmAuxPoly_eq_zero_iff]
  change metaFibBaseSeq a b 6 = 0 ↔ _
  simp only [metaFibBaseSeq_add_two, Nat.zero_add, metaFibBaseSeq_zero, metaFibBaseSeq_one]
  constructor
  · intro h
    by_cases ha : a = 0
    · subst ha
      exact Or.inl ⟨rfl, eq_zero_of_pow_eq_zero (n := 3) (by linear_combination h)⟩
    · obtain ⟨u, rfl⟩ : ∃ u : ℤ, b = u * a := by
        refine exists_mul_of_gcd_one_dvd_pow (k := 3) ha fun g a₁ b₁ hg _ ha_eq hb_eq ↦ ?_
        have hg3 : ((g : ℤ) ^ 3) ≠ 0 := pow_ne_zero 3 (Nat.cast_ne_zero.mpr hg.ne')
        have h' := h; rw [ha_eq, hb_eq] at h'
        have hdiv :
            a₁ * (a₁ ^ 4 * g ^ 2 + a₁ ^ 3 * b₁ * g ^ 2 + 4 * a₁ ^ 2 * b₁ * g +
              3 * a₁ * b₁ ^ 2 * g + 3 * b₁ ^ 2) + b₁ ^ 3 = 0 :=
          mul_right_cancel₀ hg3 (by linear_combination h')
        exact ⟨-(a₁ ^ 4 * g ^ 2 + a₁ ^ 3 * b₁ * g ^ 2 + 4 * a₁ ^ 2 * b₁ * g +
          3 * a₁ * b₁ ^ 2 * g + 3 * b₁ ^ 2), by linear_combination hdiv⟩
      have h0 : a ^ 3 * ((u + 1) * a ^ 2 + u * (3 * u + 4) * a + u ^ 2 * (u + 3)) = 0 := by
        linear_combination h
      have hquad := (mul_eq_zero.mp h0).resolve_left (pow_ne_zero 3 ha)
      by_cases hu0 : u = 0
      · subst hu0
        exact False.elim (ha (eq_zero_of_pow_eq_zero (n := 2) (by linear_combination hquad)))
      · by_cases hu_neg1 : u = -1
        · subst hu_neg1
          have ha2 : a = 2 := by linear_combination -hquad
          subst ha2; exact Or.inr ⟨rfl, by ring⟩
        · have hdisc :
              (2 * (u + 1) * a + u * (3 * u + 4)) ^ 2 = u ^ 2 * (5 * u ^ 2 + 8 * u + 4) := by
            linear_combination 4 * (u + 1) * hquad
          obtain ⟨w₀, hw₀_lin, hw₀_sq⟩ := exists_mul_and_sq_of_sq_eq_sq_mul hu0 hdisc
          set v : ℤ := w₀ - 2 * a - 3 * u - 1
          have hw₀_v : w₀ = v * (u + 1) + 1 := by
            dsimp only [v]; linear_combination hw₀_lin
          have hprod : (u + 1) * ((5 - v ^ 2) * (u + 1) - 2 * (v + 1)) = 0 := by
            rw [hw₀_v] at hw₀_sq; linear_combination -hw₀_sq
          have hvt : (5 - v ^ 2) * (u + 1) = 2 * (v + 1) := by
            have := (mul_eq_zero.mp hprod).resolve_left (by omega : u + 1 ≠ 0); omega
          rcases d5_u_cases_of_vt hu0 hu_neg1 hvt with rfl | rfl
          · have hfac : a * (-2 * a + 15) = 0 := by linear_combination hquad
            rcases mul_eq_zero.mp hfac with rfl | h2
            · exact False.elim (ha rfl)
            · omega
          · have hfac : (2 * a + 5) * (3 * a + 40) = 0 := by linear_combination hquad
            rcases mul_eq_zero.mp hfac with h1 | h2 <;> omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> ring

private lemma ptmSeq_six_to_twelve :
    ptmSeq 6 = 0 ∧ ptmSeq 7 = 1 ∧ ptmSeq 8 = 1 ∧ ptmSeq 9 = 0 ∧
      ptmSeq 10 = 0 ∧ ptmSeq 11 = 1 ∧ ptmSeq 12 = 0 := by
  obtain ⟨-, h3, h4, h5⟩ := ptmSeq_val_small
  have h6 : ptmSeq 6 = 0 := by simpa [h3] using ptmSeq_two_mul 3
  exact ⟨h6, by simpa [h3] using ptmSeq_two_mul_add_one 3,
    by simpa [h4] using ptmSeq_two_mul 4, by simpa [h4] using ptmSeq_two_mul_add_one 4,
    by simpa [h5] using ptmSeq_two_mul 5, by simpa [h5] using ptmSeq_two_mul_add_one 5,
    by simpa [h6] using ptmSeq_two_mul 6⟩

/-- At `(a, b) = (-2, 4)` (the nonzero integer zero of `d_2`), `metaFib (-2) 4 ptmSeq n = 0` for
all `n ≥ 3`. -/
theorem metaFib_neg_two_four_ptmSeq_eq_zero {n : ℕ} (hn : 3 ≤ n) :
    metaFib (-2 : ℤ) 4 ptmSeq n = 0 := by
  obtain ⟨-, h3, h4, h5⟩ := ptmSeq_val_small
  induction n using Nat.strongRecOn with
  | ind m ih =>
    by_cases hm6 : 6 ≤ m
    · rw [metaFib_of_ge_three (-2) 4 ptmSeq (by omega),
        ih _ (by omega) (by omega), ih _ (by omega) (by omega)]; ring
    · interval_cases m
      · rw [metaFib_of_eq_zero (-2) 4 ptmSeq (by omega) h3]; simp
      · rw [metaFib_of_eq_one (-2) 4 ptmSeq (by omega) h4]; simp
      · rw [metaFib_of_eq_zero (-2) 4 ptmSeq (by omega) h5,
          ih 4 (by omega) (by omega), ih 3 (by omega) (by omega)]; ring

/-- At `(a, b) = (2, -2)` (the nonzero integer zero of `d_5`), `metaFib 2 (-2) ptmSeq n = 0` for
all `n ≥ 10`. -/
theorem metaFib_two_neg_two_ptmSeq_eq_zero {n : ℕ} (hn : 10 ≤ n) :
    metaFib (2 : ℤ) (-2) ptmSeq n = 0 := by
  obtain ⟨-, h3, h4, h5⟩ := ptmSeq_val_small
  obtain ⟨h6, h7, h8, h9, h10, h11, h12⟩ := ptmSeq_six_to_twelve
  have f3 : metaFib (2 : ℤ) (-2) ptmSeq 3 = -2 := by
    rw [metaFib_of_eq_zero 2 (-2) ptmSeq (by omega) h3]; simp
  have f4 : metaFib (2 : ℤ) (-2) ptmSeq 4 = -2 := by
    rw [metaFib_of_eq_one 2 (-2) ptmSeq (by omega) h4]; simp
  have f5 : metaFib (2 : ℤ) (-2) ptmSeq 5 = 0 := by
    rw [metaFib_of_eq_zero 2 (-2) ptmSeq (by omega) h5]; simp [f4, f3]
  have f6 : metaFib (2 : ℤ) (-2) ptmSeq 6 = 4 := by
    rw [metaFib_of_eq_zero 2 (-2) ptmSeq (by omega) h6]; simp [f5, f4]
  have f7 : metaFib (2 : ℤ) (-2) ptmSeq 7 = 4 := by
    rw [metaFib_of_eq_one 2 (-2) ptmSeq (by omega) h7]; simp [f5, f4]
  have f8 : metaFib (2 : ℤ) (-2) ptmSeq 8 = 8 := by
    rw [metaFib_of_eq_one 2 (-2) ptmSeq (by omega) h8]; simp [f6, f5]
  have f9 : metaFib (2 : ℤ) (-2) ptmSeq 9 = 8 := by
    rw [metaFib_of_eq_zero 2 (-2) ptmSeq (by omega) h9]; simp [f8, f7]
  induction n using Nat.strongRecOn with
  | ind m ih =>
    by_cases hm13 : 13 ≤ m
    · rw [metaFib_of_ge_three 2 (-2) ptmSeq (by omega),
        ih _ (by omega) (by omega), ih _ (by omega) (by omega)]; ring
    · interval_cases m
      · rw [metaFib_of_eq_zero 2 (-2) ptmSeq (by omega) h10]; simp [f9, f8]
      · rw [metaFib_of_eq_one 2 (-2) ptmSeq (by omega) h11]; simp [f9, f8]
      · rw [metaFib_of_eq_zero 2 (-2) ptmSeq (by omega) h12,
          ih 11 (by omega) (by omega), ih 10 (by omega) (by omega)]; ring

/-- At `(a, b) = (2, -2)`, `Set.range (metaFib 2 (-2) ptmSeq)` is finite. -/
theorem finite_range_metaFib_two_neg_two_ptmSeq :
    (Set.range (metaFib (2 : ℤ) (-2) ptmSeq)).Finite := by
  refine ((Set.finite_lt_nat 10).image (metaFib (2 : ℤ) (-2) ptmSeq) |>.insert 0).subset ?_
  rintro _ ⟨n, rfl⟩
  by_cases hn : n < 10
  · exact Set.mem_insert_of_mem _ ⟨n, hn, rfl⟩
  · exact Set.mem_insert_iff.mpr (Or.inl (metaFib_two_neg_two_ptmSeq_eq_zero (by omega)))

private def ptmOneNegOneBlock (b : Bool) : Fin 8 → ℤ
  | 0 => if b then 1 else 0 | 1 => 0 | 2 => -1 | 3 => -1
  | 4 => if b then 0 else -1 | 5 => 0 | 6 => 1 | 7 => 1

private def simOneNegOne (b : Bool) : ℕ → ℤ
  | 0 => 0 | 1 => 1 | 2 => 1
  | j + 3 =>
    if xor b (tmBit16 j) then simOneNegOne b (j + 1) - simOneNegOne b j
    else simOneNegOne b (j + 2) - simOneNegOne b (j + 1)

private lemma simOneNegOne_eq_block :
    ∀ (b : Bool) (r : Fin 8), simOneNegOne b (r.1 + 3) = ptmOneNegOneBlock b r := by
  decide

private lemma ptmSeq_eight_mul_add (k : ℕ) (r : Fin 8) :
    ptmSeq (8 * k + r.1) = if xor (thueMorse k) (tmBit16 r.1) then 1 else 0 := by
  have hr : r.1 < 2 ^ 3 := r.2
  rw [ptmSeq_def, show 8 * k + r.1 = 2 ^ 3 * k + r.1 by omega,
    thueMorse_two_pow_mul_add hr, thueMorse_eq_tmBit16 (m := r.1) (by omega)]

private lemma metaFib_one_neg_one_init :
    metaFib (1 : ℤ) (-1) ptmSeq 3 = -1 ∧ metaFib (1 : ℤ) (-1) ptmSeq 4 = -1 ∧
      metaFib (1 : ℤ) (-1) ptmSeq 5 = 0 ∧ metaFib (1 : ℤ) (-1) ptmSeq 6 = 1 ∧
      metaFib (1 : ℤ) (-1) ptmSeq 7 = 1 := by
  obtain ⟨-, h3, h4, h5⟩ := ptmSeq_val_small
  obtain ⟨h6, h7, -⟩ := ptmSeq_six_to_twelve
  have f3 : metaFib (1 : ℤ) (-1) ptmSeq 3 = -1 := by
    rw [metaFib_of_eq_zero 1 (-1) ptmSeq (by omega) h3]; simp
  have f4 : metaFib (1 : ℤ) (-1) ptmSeq 4 = -1 := by
    rw [metaFib_of_eq_one 1 (-1) ptmSeq (by omega) h4]; simp
  have f5 : metaFib (1 : ℤ) (-1) ptmSeq 5 = 0 := by
    rw [metaFib_of_eq_zero 1 (-1) ptmSeq (by omega) h5]; simp [f4, f3]
  exact ⟨f3, f4, f5,
    by rw [metaFib_of_eq_zero 1 (-1) ptmSeq (by omega) h6]; simp [f5, f4],
    by rw [metaFib_of_eq_one 1 (-1) ptmSeq (by omega) h7]; simp [f5, f4]⟩

private lemma metaFib_one_neg_one_step_eight (m : ℕ)
    (h5 : metaFib (1 : ℤ) (-1) ptmSeq (8 * m + 5) = 0)
    (h6 : metaFib (1 : ℤ) (-1) ptmSeq (8 * m + 6) = 1)
    (h7 : metaFib (1 : ℤ) (-1) ptmSeq (8 * m + 7) = 1) :
    ∀ r : Fin 8,
      metaFib (1 : ℤ) (-1) ptmSeq (8 * (m + 1) + r.1) =
        ptmOneNegOneBlock (thueMorse (m + 1)) r := by
  have hsim : ∀ t < 11,
      metaFib (1 : ℤ) (-1) ptmSeq (8 * m + 5 + t) = simOneNegOne (thueMorse (m + 1)) t := by
    intro t
    induction t using Nat.strongRecOn with
    | ind t ih =>
      intro ht
      match t with
      | 0 => exact h5
      | 1 => exact h6
      | 2 => exact h7
      | j + 3 =>
        have hidx : 8 * m + 5 + (j + 3) = 8 * (m + 1) + j := by omega
        have hu := ptmSeq_eight_mul_add (m + 1) ⟨j, by omega⟩
        dsimp only at hu
        rw [simOneNegOne]
        cases hbit : xor (thueMorse (m + 1)) (tmBit16 j)
        · rw [hbit] at hu
          rw [hidx, metaFib_of_eq_zero 1 (-1) ptmSeq (by omega) hu,
            show 8 * (m + 1) + j - 1 = 8 * m + 5 + (j + 2) by omega,
            show 8 * (m + 1) + j - 2 = 8 * m + 5 + (j + 1) by omega,
            ih (j + 2) (by omega) (by omega), ih (j + 1) (by omega) (by omega)]
          simp only [Bool.false_eq_true, ↓reduceIte]; ring
        · rw [hbit] at hu
          rw [hidx, metaFib_of_eq_one 1 (-1) ptmSeq (by omega) hu,
            show 8 * (m + 1) + j - 2 = 8 * m + 5 + (j + 1) by omega,
            show 8 * (m + 1) + j - 3 = 8 * m + 5 + j by omega,
            ih (j + 1) (by omega) (by omega), ih j (by omega) (by omega)]
          simp only [↓reduceIte]; ring
  intro r
  rw [show 8 * (m + 1) + r.1 = 8 * m + 5 + (r.1 + 3) by omega, hsim (r.1 + 3) (by omega),
    simOneNegOne_eq_block]

private lemma metaFib_one_neg_one_tail_triple (m : ℕ) :
    metaFib (1 : ℤ) (-1) ptmSeq (8 * m + 5) = 0 ∧
      metaFib (1 : ℤ) (-1) ptmSeq (8 * m + 6) = 1 ∧
      metaFib (1 : ℤ) (-1) ptmSeq (8 * m + 7) = 1 := by
  induction m with
  | zero => exact metaFib_one_neg_one_init.2.2
  | succ m ih =>
    have hblk := metaFib_one_neg_one_step_eight m ih.1 ih.2.1 ih.2.2
    exact ⟨hblk 5, hblk 6, hblk 7⟩

private lemma metaFib_one_neg_one_eight_mul_add {k : ℕ} (hk : 1 ≤ k) (r : Fin 8) :
    metaFib (1 : ℤ) (-1) ptmSeq (8 * k + r.1) = ptmOneNegOneBlock (thueMorse k) r := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  obtain ⟨h5, h6, h7⟩ := metaFib_one_neg_one_tail_triple m
  exact metaFib_one_neg_one_step_eight m h5 h6 h7 r

/-- At `(a, b) = (1, -1)` (the nonzero integer zero of `d_4`), `metaFib 1 (-1) ptmSeq n = 0` holds
for infinitely many `n ∈ ℕ`. -/
theorem infinite_zero_metaFib_one_neg_one_ptmSeq :
    {n : ℕ | metaFib (1 : ℤ) (-1) ptmSeq n = 0}.Infinite := by
  have hinj : Function.Injective (fun m : ℕ ↦ 8 * (m + 1) + 1) :=
    fun x y (h : 8 * (x + 1) + 1 = 8 * (y + 1) + 1) ↦ by omega
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro _ ⟨m, rfl⟩
  exact metaFib_one_neg_one_eight_mul_add (Nat.succ_pos m) 1

/-- At `(a, b) = (1, -1)` (the nonzero integer zero of `d_4`), `metaFib 1 (-1) ptmSeq n ≠ 0` holds
for infinitely many `n ∈ ℕ`. -/
theorem infinite_ne_zero_metaFib_one_neg_one_ptmSeq :
    {n : ℕ | metaFib (1 : ℤ) (-1) ptmSeq n ≠ 0}.Infinite := by
  have hinj : Function.Injective (fun m : ℕ ↦ 8 * (m + 1) + 6) :=
    fun x y (h : 8 * (x + 1) + 6 = 8 * (y + 1) + 6) ↦ by omega
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro _ ⟨m, rfl⟩
  change metaFib (1 : ℤ) (-1) ptmSeq (8 * (m + 1) + (6 : Fin 8).1) ≠ 0
  rw [metaFib_one_neg_one_eight_mul_add (Nat.succ_pos m) 6]; simp [ptmOneNegOneBlock]

/-- At `(a, b) = (1, -1)` (the nonzero integer zero of `d_4`), `metaFib 1 (-1) ptmSeq n = 1` holds
for infinitely many `n ∈ ℕ`. -/
theorem infinite_one_metaFib_one_neg_one_ptmSeq :
    {n : ℕ | metaFib (1 : ℤ) (-1) ptmSeq n = 1}.Infinite := by
  have hinj : Function.Injective (fun m : ℕ ↦ 8 * (m + 1) + 6) :=
    fun x y (h : 8 * (x + 1) + 6 = 8 * (y + 1) + 6) ↦ by omega
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro _ ⟨m, rfl⟩
  exact metaFib_one_neg_one_eight_mul_add (Nat.succ_pos m) 6

/-- At `(a, b) = (1, -1)` (the nonzero integer zero of `d_4`), `metaFib 1 (-1) ptmSeq n = -1` holds
for infinitely many `n ∈ ℕ`. -/
theorem infinite_neg_one_metaFib_one_neg_one_ptmSeq :
    {n : ℕ | metaFib (1 : ℤ) (-1) ptmSeq n = -1}.Infinite := by
  have hinj : Function.Injective (fun m : ℕ ↦ 8 * (m + 1) + 2) :=
    fun x y (h : 8 * (x + 1) + 2 = 8 * (y + 1) + 2) ↦ by omega
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro _ ⟨m, rfl⟩
  exact metaFib_one_neg_one_eight_mul_add (Nat.succ_pos m) 2

/-- At `(a, b) = (1, -1)` (the nonzero integer zero of `d_4`), the integer sequence
`metaFib 1 (-1) ptmSeq` is `2`-automatic. -/
theorem isAutomatic_metaFib_one_neg_one_ptmSeq :
    IsAutomatic 2 (metaFib (1 : ℤ) (-1) ptmSeq) := by
  rw [isAutomatic_iff_forall_comp_pow_mul_add (k := 2) 3]
  intro r hr
  refine (isAutomatic_congr_of_eventually_eq (N := 1) fun k hk ↦
    (metaFib_one_neg_one_eight_mul_add hk ⟨r, hr⟩).symm).mp
      (isAutomatic_thueMorse.map fun b ↦ ptmOneNegOneBlock b ⟨r, hr⟩)

/-- At `(a, b) = (1, -1)`, the exact range of `metaFib 1 (-1) ptmSeq` is `{-1, 0, 1}`. -/
theorem range_metaFib_one_neg_one_ptmSeq :
    Set.range (metaFib (1 : ℤ) (-1) ptmSeq) = {-1, 0, 1} := by
  obtain ⟨f3, f4, f5, f6, f7⟩ := metaFib_one_neg_one_init
  have hblk : ∀ (b : Bool) (s : Fin 8), ptmOneNegOneBlock b s ∈ ({-1, 0, 1} : Set ℤ) := by
    intro b s; cases b <;> fin_cases s <;> simp [ptmOneNegOneBlock]
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨n, rfl⟩
    by_cases hn8 : n < 8
    · interval_cases n <;> simp_all
    · rw [← Nat.div_add_mod n 8,
        metaFib_one_neg_one_eight_mul_add (by omega) ⟨n % 8, Nat.mod_lt n (by omega)⟩]
      exact hblk _ _
  · rintro x (rfl | rfl | rfl)
    exacts [⟨3, f3⟩, ⟨2, by simp⟩, ⟨0, by simp⟩]

/-- Along the line `C_1 : b = -a`, `metaFib a (-a) ptmSeq n = 0` holds for infinitely many `n ∈ ℕ`
for every `a ∈ ℤ`. -/
theorem infinite_zero_metaFib_neg_ptmSeq (a : ℤ) :
    {n : ℕ | metaFib a (-a) ptmSeq n = 0}.Infinite := by
  let g : ℕ → ℕ := fun m ↦ 16 * 2 ^ (m + 1) + 4
  have hg_strict : StrictMono g := by
    refine strictMono_nat_of_lt_succ fun m ↦ ?_
    have := Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self (m + 1))
    dsimp only [g]; omega
  refine (Set.infinite_range_of_injective hg_strict.injective).mono ?_
  rintro _ ⟨m, rfl⟩
  have hmem := mem_resetSet_of_pattern (ptmSeq_dyadic_two_eq_pattern_three m)
  obtain ⟨h0, h1, h2⟩ := ((mem_resetSet_iff ptmSeq _).mp hmem).resolve_right (by omega)
  change metaFib a (-a) ptmSeq ((16 * 2 ^ (m + 1) + 2) + 2) = 0
  rw [metaFib_add_two_eq_of_reset a (-a) ptmSeq (by omega) h0 h1 h2]; ring

private def negLineMultiplier (a : ℤ) : Fin 4 → ℤ
  | 0 => -a
  | 1 => -a ^ 2
  | 2 => a ^ 3 * (2 - a)
  | 3 => -a ^ 3 * (a ^ 2 - 3 * a + 1)

private def negPatVal (a : ℤ) (t : Fin 4) : ℕ → ℤ
  | 0 => 1
  | 1 => 1
  | 2 => 0
  | j + 3 =>
    if (ptmResetPattern t).getD (j + 3) 0 = 0 then
      a * negPatVal a t (j + 2) - a * negPatVal a t (j + 1)
    else
      a * negPatVal a t (j + 1) - a * negPatVal a t j

private lemma metaFib_neg_pattern_end (a : ℤ) {r : ℕ} (hr : 2 ≤ r) {t : Fin 4}
    (hpat : ∀ j < (ptmResetPattern t).length, ptmSeq (r + j) = (ptmResetPattern t).getD j 0) :
    metaFib a (-a) ptmSeq (r + ptmResetGap t) =
      negLineMultiplier a t * metaFib a (-a) ptmSeq r := by
  obtain ⟨u0, u1, u2⟩ :=
    ((mem_resetSet_iff ptmSeq r).mp (mem_resetSet_of_pattern hpat)).resolve_right (by omega)
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> simp
  have hval : ∀ m < (ptmResetPattern t).length,
      metaFib a (-a) ptmSeq (r + m) = negPatVal a t m * metaFib a (-a) ptmSeq r := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm
      match m with
      | 0 => simp [negPatVal]
      | 1 => rw [metaFib_succ_eq_of_zero_one a (-a) ptmSeq hr u0 u1, negPatVal, one_mul]
      | 2 => rw [metaFib_add_two_eq_of_reset a (-a) ptmSeq hr u0 u1 u2, negPatVal]; ring
      | j + 3 =>
        have hu := hpat (j + 3) hm
        rw [negPatVal]
        rcases hfin2 ((ptmResetPattern t).getD (j + 3) 0) with hbit | hbit
        · rw [ite_eq_left hbit, metaFib_of_eq_zero a (-a) ptmSeq (by omega) (hu.trans hbit),
            show r + (j + 3) - 1 = r + (j + 2) by omega,
            show r + (j + 3) - 2 = r + (j + 1) by omega,
            ih (j + 2) (by omega) (by omega), ih (j + 1) (by omega) (by omega)]; ring
        · rw [ite_eq_right (by rw [hbit]; decide),
            metaFib_of_eq_one a (-a) ptmSeq (by omega) (hu.trans hbit),
            show r + (j + 3) - 2 = r + (j + 1) by omega,
            show r + (j + 3) - 3 = r + j by omega,
            ih (j + 1) (by omega) (by omega), ih j (by omega) (by omega)]; ring
  have hg_lt : ptmResetGap t < (ptmResetPattern t).length := by fin_cases t <;> decide
  rw [hval (ptmResetGap t) hg_lt]
  congr 1
  fin_cases t <;> dsimp [ptmResetGap, ptmResetPattern, negPatVal, negLineMultiplier] <;> ring

private lemma a_sq_sub_three_a_add_one_ne_zero (a : ℤ) : a ^ 2 - 3 * a + 1 ≠ 0 := by
  intro hq
  have hd : (2 * a - 3) ^ 2 = 5 := by linear_combination 4 * hq
  have hcases : 2 * a - 3 ≤ -3 ∨ 2 * a - 3 = -1 ∨ 2 * a - 3 = 1 ∨ 3 ≤ 2 * a - 3 := by omega
  rcases hcases with h1 | h1 | h1 | h1 <;> nlinarith

private lemma one_le_abs_negLineMultiplier {a : ℤ} (ha0 : a ≠ 0) (ha2 : a ≠ 2) (t : Fin 4) :
    1 ≤ |negLineMultiplier a t| := by
  refine Int.one_le_abs ?_
  fin_cases t <;> simp only [negLineMultiplier]
  · omega
  · exact neg_ne_zero.mpr (pow_ne_zero 2 ha0)
  · exact mul_ne_zero (pow_ne_zero 3 ha0) (by omega)
  · exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 3 ha0)) (a_sq_sub_three_a_add_one_ne_zero a)

private lemma two_le_abs_negLineMultiplier_three {a : ℤ} (ha0 : a ≠ 0) (ha1 : a ≠ 1)
    (ha2 : a ≠ 2) :
    2 ≤ |negLineMultiplier a 3| := by
  change 2 ≤ |-a ^ 3 * (a ^ 2 - 3 * a + 1)|
  rw [abs_mul, abs_neg, abs_pow]
  by_cases hm1 : a = -1
  · subst hm1; norm_num
  · have ha_abs : 2 ≤ |a| := by
      rcases (by omega : a ≤ -2 ∨ 3 ≤ a) with h | h
      · rw [abs_of_neg (by omega)]; omega
      · rw [abs_of_pos (by omega)]; omega
    have hq_abs : 1 ≤ |a ^ 2 - 3 * a + 1| :=
      Int.one_le_abs (a_sq_sub_three_a_add_one_ne_zero a)
    have hp2 : 4 ≤ |a| ^ 2 := by nlinarith
    have hp3 : 8 ≤ |a| ^ 3 := by nlinarith
    nlinarith

/-- For every integer `a ∈ ℤ \ {0, 1, 2}`, the specialized sequence `metaFib a (-a) ptmSeq` along
the curve `C_1 : a + b = 0` attains infinitely many distinct integer values. -/
theorem infinite_range_metaFib_neg_ptmSeq {a : ℤ} (ha0 : a ≠ 0) (ha1 : a ≠ 1) (ha2 : a ≠ 2) :
    (Set.range (metaFib a (-a) ptmSeq)).Infinite := by
  have hmono : ∀ {k₁ k₂ : ℕ}, 1 ≤ k₁ → k₁ ≤ k₂ →
      |metaFib a (-a) ptmSeq (Nat.nth (· ∈ resetSet ptmSeq) k₁)| ≤
        |metaFib a (-a) ptmSeq (Nat.nth (· ∈ resetSet ptmSeq) k₂)| := by
    intro k₁ k₂ hk₁ hle
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    induction d with
    | zero => simp
    | succ d ih =>
      refine (ih (Nat.le_add_right k₁ d)).trans ?_
      have hr_ge3 : 3 ≤ Nat.nth (· ∈ resetSet ptmSeq) (k₁ + d) := by
        have hle1 := nth_le_nth_resetSet.mpr (by omega : 1 ≤ k₁ + d)
        rwa [nth_resetSet_ptmSeq_one] at hle1
      have hr_mem := (mem_resetSet_iff ptmSeq _).mp (nth_mem_resetSet (k₁ + d))
      obtain ⟨t, hpat⟩ := exists_ptmResetPattern_of_010 (hr_mem.resolve_right (by omega))
      rw [← Nat.add_assoc, nth_succ_of_pattern_at rfl hpat,
        metaFib_neg_pattern_end a (by omega) hpat, abs_mul]
      have hmul := one_le_abs_negLineMultiplier ha0 ha2 t
      have hnonneg := abs_nonneg (metaFib a (-a) ptmSeq (Nat.nth (· ∈ resetSet ptmSeq) (k₁ + d)))
      nlinarith
  have hpos_nth : ∀ {k : ℕ}, 1 ≤ k →
      1 ≤ |metaFib a (-a) ptmSeq (Nat.nth (· ∈ resetSet ptmSeq) k)| := by
    intro k hk
    have h1 : |metaFib a (-a) ptmSeq (Nat.nth (· ∈ resetSet ptmSeq) 1)| = |a| := by
      rw [nth_resetSet_ptmSeq_one,
        metaFib_of_eq_zero a (-a) ptmSeq (by omega) ptmSeq_val_small.2.1]; simp
    exact ((Int.one_le_abs ha0).trans_eq h1.symm).trans (hmono le_rfl hk)
  let rSeq : ℕ → ℕ := fun m ↦ 16 * 2 ^ (m + 1) + 2
  have hstrict : StrictMono (fun m ↦ |metaFib a (-a) ptmSeq (rSeq m)|) := by
    refine strictMono_nat_of_lt_succ fun m ↦ ?_
    have hpat := ptmSeq_dyadic_two_eq_pattern_three m
    have hr_mem : rSeq m ∈ resetSet ptmSeq := mem_resetSet_of_pattern hpat
    obtain ⟨k, -, hk_eq⟩ := Nat.exists_lt_card_nth_eq hr_mem
    have hk_eq' : Nat.nth (· ∈ resetSet ptmSeq) k = rSeq m := hk_eq
    have hk_ge1 : 1 ≤ k := by
      by_contra! hk0
      obtain rfl : k = 0 := by omega
      rw [nth_resetSet_zero] at hk_eq'
      dsimp only [rSeq] at hk_eq'; omega
    have hnext_k : Nat.nth (· ∈ resetSet ptmSeq) (k + 1) = rSeq m + 9 :=
      nth_succ_of_pattern_at hk_eq' hpat
    have hr_succ_mem : rSeq (m + 1) ∈ resetSet ptmSeq :=
      mem_resetSet_of_pattern (ptmSeq_dyadic_two_eq_pattern_three (m + 1))
    obtain ⟨k', -, hk'_eq⟩ := Nat.exists_lt_card_nth_eq hr_succ_mem
    have hk'_eq' : Nat.nth (· ∈ resetSet ptmSeq) k' = rSeq (m + 1) := hk'_eq
    have hk_lt_k' : k + 1 ≤ k' := by
      rw [← nth_le_nth_resetSet, hnext_k, hk'_eq']
      dsimp only [rSeq]
      have := Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self (m + 1))
      have : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
      omega
    have hpos_m : 1 ≤ |metaFib a (-a) ptmSeq (rSeq m)| := hk_eq' ▸ hpos_nth hk_ge1
    have hr_ge2 : 2 ≤ rSeq m := by dsimp only [rSeq]; omega
    have hstep :
        2 * |metaFib a (-a) ptmSeq (rSeq m)| ≤
          |metaFib a (-a) ptmSeq (Nat.nth (· ∈ resetSet ptmSeq) (k + 1))| := by
      rw [hnext_k, show rSeq m + 9 = rSeq m + ptmResetGap 3 from rfl,
        metaFib_neg_pattern_end a hr_ge2 hpat, abs_mul]
      have hm3 := two_le_abs_negLineMultiplier_three ha0 ha1 ha2
      nlinarith
    have hmono_step :
        |metaFib a (-a) ptmSeq (Nat.nth (· ∈ resetSet ptmSeq) (k + 1))| ≤
          |metaFib a (-a) ptmSeq (rSeq (m + 1))| := hk'_eq' ▸ hmono (by omega) hk_lt_k'
    linarith
  have hinj : Function.Injective (fun m ↦ metaFib a (-a) ptmSeq (rSeq m)) := fun x y hxy ↦
    hstrict.injective (congrArg abs hxy)
  exact (Set.infinite_range_of_injective hinj).mono (Set.range_comp_subset_range rSeq _)

end Papers.arxiv_2412_11319
