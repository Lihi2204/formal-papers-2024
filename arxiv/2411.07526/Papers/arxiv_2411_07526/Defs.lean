module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Randolph T. Bushman, Tanya M. Tebcherani,
   Alhassan S. Yasin, "QR Sort: A Novel Non-Comparative Sorting Algorithm", arXiv:2411.07526,
   https://arxiv.org/abs/2411.07526. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Sorting.Counting
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Int.Order.Basic

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for QR Sort (`arXiv:2411.07526`)

Core definitions and foundational API for Sections 2.1–2.2 of Bushman, Tebcherani, and Yasin,
"QR Sort: A Novel Non-Comparative Sorting Algorithm" (`arXiv:2411.07526`).

## Main definitions

* `Papers.arxiv_2411_07526.minVal`, `maxVal`, `rangePlusOne`: minimum value, maximum value, and
  normalized range `m = max(S) - min(S) + 1` of a nonempty integer sequence `S : Fin n → ℤ`.
* `Papers.arxiv_2411_07526.remainderKey`, `quotientKey`: normalized remainder and quotient keys
  `r_i = (s_i - min(S)) mod d` and `q_i = ⌊(s_i - min(S)) / d⌋` (Equations (1)–(2)).
* `Papers.arxiv_2411_07526.IsStableKeySort`: specification of a stable key-sorting permutation
  matching Definition 1.
* `Papers.arxiv_2411_07526.countingSortDest`: the canonical stable destination permutation
  constructed from `Cslib.Algorithms.CountingSort.position`.
* `Papers.arxiv_2411_07526.qrSortDest`, `qrSortSeq`: the two-pass QR Sort destination
  permutation and resulting sequence `S' = f(f(S, R), Q)`.

## Main results

* `Papers.arxiv_2411_07526.quotient_remainder_eq`: Quotient-Remainder decomposition
  `d * q_i + r_i = s_i - min(S)`.
* `Papers.arxiv_2411_07526.isStableKeySort_iff_eq_sort_symm`: equivalence with Mathlib's
  `Tuple.sort` and `Tuple.IsStable`.
* `Papers.arxiv_2411_07526.isStableKeySort_countingSortDest`: `countingSortDest` satisfies
  Definition 1 (`IsStableKeySort`).
-/

public section

namespace Papers.arxiv_2411_07526

open Cslib.Algorithms.CountingSort

section SequenceStats

/-- Minimum element `min(S)` of a nonempty sequence `S : Fin n → ℤ`. -/
def minVal {n : ℕ} (S : Fin n → ℤ) (hn : 0 < n) : ℤ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)) S

/-- Maximum element `max(S)` of a nonempty sequence `S : Fin n → ℤ`. -/
def maxVal {n : ℕ} (S : Fin n → ℤ) (hn : 0 < n) : ℤ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)) S

/-- Range of values plus one, `m = max(S) - min(S) + 1`, as a positive natural number. -/
def rangePlusOne {n : ℕ} (S : Fin n → ℤ) (hn : 0 < n) : ℕ :=
  (maxVal S hn - minVal S hn + 1).toNat

/-- Every element of `S` is at least `minVal S hn`. -/
theorem minVal_le {n : ℕ} (S : Fin n → ℤ) (hn : 0 < n) (i : Fin n) :
    minVal S hn ≤ S i :=
  Finset.inf'_le S (Finset.mem_univ i)

/-- Every element of `S` is at most `maxVal S hn`. -/
theorem le_maxVal {n : ℕ} (S : Fin n → ℤ) (hn : 0 < n) (i : Fin n) :
    S i ≤ maxVal S hn :=
  Finset.le_sup' S (Finset.mem_univ i)

/-- Some index attains `minVal S hn`. -/
theorem exists_eq_minVal {n : ℕ} (S : Fin n → ℤ) (hn : 0 < n) :
    ∃ i : Fin n, S i = minVal S hn := by
  obtain ⟨i, -, hi⟩ :=
    Finset.exists_mem_eq_inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)) S
  exact ⟨i, hi.symm⟩

/-- Some index attains `maxVal S hn`. -/
theorem exists_eq_maxVal {n : ℕ} (S : Fin n → ℤ) (hn : 0 < n) :
    ∃ i : Fin n, S i = maxVal S hn := by
  obtain ⟨i, -, hi⟩ :=
    Finset.exists_mem_eq_sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)) S
  exact ⟨i, hi.symm⟩

/-- For any nonempty sequence, `minVal S hn ≤ maxVal S hn`. -/
theorem minVal_le_maxVal {n : ℕ} (S : Fin n → ℤ) (hn : 0 < n) :
    minVal S hn ≤ maxVal S hn := by
  have i₀ : Fin n := ⟨0, hn⟩
  exact (minVal_le S hn i₀).trans (le_maxVal S hn i₀)

/-- Every shifted element `S i - minVal S hn` is nonnegative. -/
theorem sub_minVal_nonneg {n : ℕ} (S : Fin n → ℤ) (hn : 0 < n) (i : Fin n) :
    0 ≤ S i - minVal S hn :=
  sub_nonneg.mpr (minVal_le S hn i)

/-- Casting `rangePlusOne S hn` back to `ℤ` recovers `max(S) - min(S) + 1`. -/
@[norm_cast]
theorem coe_rangePlusOne {n : ℕ} (S : Fin n → ℤ) (hn : 0 < n) :
    (rangePlusOne S hn : ℤ) = maxVal S hn - minVal S hn + 1 := by
  unfold rangePlusOne
  have hle := minVal_le_maxVal S hn
  omega

/-- The normalized range `m = max(S) - min(S) + 1` is strictly positive. -/
theorem rangePlusOne_pos {n : ℕ} (S : Fin n → ℤ) (hn : 0 < n) :
    0 < rangePlusOne S hn := by
  have h := coe_rangePlusOne S hn
  have hle := minVal_le_maxVal S hn
  omega

/-- Every shifted element satisfies `(S i - minVal S hn).toNat ≤ rangePlusOne S hn - 1`. -/
theorem toNat_sub_minVal_le {n : ℕ} (S : Fin n → ℤ) (hn : 0 < n) (i : Fin n) :
    (S i - minVal S hn).toNat ≤ rangePlusOne S hn - 1 := by
  have h1 := minVal_le S hn i
  have h2 := le_maxVal S hn i
  have h3 := coe_rangePlusOne S hn
  omega

/-- Some index achieves the maximum shifted value `rangePlusOne S hn - 1`. -/
theorem exists_toNat_sub_minVal_eq {n : ℕ} (S : Fin n → ℤ) (hn : 0 < n) :
    ∃ i : Fin n, (S i - minVal S hn).toNat = rangePlusOne S hn - 1 := by
  obtain ⟨i, hi⟩ := exists_eq_maxVal S hn
  refine ⟨i, ?_⟩
  have h3 := coe_rangePlusOne S hn
  have hle := minVal_le_maxVal S hn
  omega

/-- Permuting a sequence does not change its minimum value. -/
theorem minVal_comp_perm {n : ℕ} (S : Fin n → ℤ) (hn : 0 < n) (σ : Equiv.Perm (Fin n)) :
    minVal (S ∘ σ) hn = minVal S hn := by
  apply le_antisymm
  · obtain ⟨i, hi⟩ := exists_eq_minVal S hn
    calc
      minVal (S ∘ σ) hn ≤ (S ∘ σ) (σ.symm i) := minVal_le (S ∘ σ) hn (σ.symm i)
      _ = S i := by simp
      _ = minVal S hn := hi
  · obtain ⟨i, hi⟩ := exists_eq_minVal (S ∘ σ) hn
    calc
      minVal S hn ≤ S (σ i) := minVal_le S hn (σ i)
      _ = minVal (S ∘ σ) hn := hi

/-- Permuting a sequence does not change its maximum value. -/
theorem maxVal_comp_perm {n : ℕ} (S : Fin n → ℤ) (hn : 0 < n) (σ : Equiv.Perm (Fin n)) :
    maxVal (S ∘ σ) hn = maxVal S hn := by
  apply le_antisymm
  · obtain ⟨i, hi⟩ := exists_eq_maxVal (S ∘ σ) hn
    calc
      maxVal (S ∘ σ) hn = S (σ i) := hi.symm
      _ ≤ maxVal S hn := le_maxVal S hn (σ i)
  · obtain ⟨i, hi⟩ := exists_eq_maxVal S hn
    calc
      maxVal S hn = S i := hi.symm
      _ = (S ∘ σ) (σ.symm i) := by simp
      _ ≤ maxVal (S ∘ σ) hn := le_maxVal (S ∘ σ) hn (σ.symm i)

/-- Permuting a sequence preserves `rangePlusOne`. -/
theorem rangePlusOne_comp_perm {n : ℕ} (S : Fin n → ℤ) (hn : 0 < n) (σ : Equiv.Perm (Fin n)) :
    rangePlusOne (S ∘ σ) hn = rangePlusOne S hn := by
  unfold rangePlusOne
  rw [minVal_comp_perm, maxVal_comp_perm]

end SequenceStats

section NormalizedKeys

/-- Normalized remainder key `r_i = (s_i - min(S)) mod d` (Equation (1), `main.tex:119`). -/
def remainderKey {n : ℕ} (S : Fin n → ℤ) (hn : 0 < n) (d : ℕ) (i : Fin n) : ℕ :=
  (S i - minVal S hn).toNat % d

/-- Normalized quotient key `q_i = ⌊(s_i - min(S)) / d⌋` (Equation (2), `main.tex:123`). -/
def quotientKey {n : ℕ} (S : Fin n → ℤ) (hn : 0 < n) (d : ℕ) (i : Fin n) : ℕ :=
  (S i - minVal S hn).toNat / d

/-- Semantic formula for `remainderKey` in `ℕ`. -/
theorem remainderKey_eq_toNat_mod {n : ℕ} (S : Fin n → ℤ) (hn : 0 < n) (d : ℕ) (i : Fin n) :
    remainderKey S hn d i = (S i - minVal S hn).toNat % d := by
  rfl

/-- Semantic formula for `quotientKey` in `ℕ`. -/
theorem quotientKey_eq_toNat_div {n : ℕ} (S : Fin n → ℤ) (hn : 0 < n) (d : ℕ) (i : Fin n) :
    quotientKey S hn d i = (S i - minVal S hn).toNat / d := by
  rfl

/-- Equal sequence entries have equal normalized remainder keys. -/
theorem remainderKey_eq_of_eq {n : ℕ} (S : Fin n → ℤ) (hn : 0 < n) (d : ℕ) {i j : Fin n}
    (hs : S i = S j) : remainderKey S hn d i = remainderKey S hn d j := by
  rw [remainderKey_eq_toNat_mod, remainderKey_eq_toNat_mod, hs]

/-- Equal sequence entries have equal normalized quotient keys. -/
theorem quotientKey_eq_of_eq {n : ℕ} (S : Fin n → ℤ) (hn : 0 < n) (d : ℕ) {i j : Fin n}
    (hs : S i = S j) : quotientKey S hn d i = quotientKey S hn d j := by
  rw [quotientKey_eq_toNat_div, quotientKey_eq_toNat_div, hs]

/-- Equation (1) in `ℤ`: `remainderKey S hn d i = (S i - min(S)) % d`. -/
@[norm_cast]
theorem coe_remainderKey {n : ℕ} (S : Fin n → ℤ) (hn : 0 < n) (d : ℕ) (i : Fin n) :
    (remainderKey S hn d i : ℤ) = (S i - minVal S hn) % (d : ℤ) := by
  unfold remainderKey
  have hnonneg : 0 ≤ S i - minVal S hn := sub_minVal_nonneg S hn i
  rw [Int.natCast_emod, Int.toNat_of_nonneg hnonneg]

/-- Equation (2) in `ℤ`: `quotientKey S hn d i = (S i - min(S)) / d`. -/
@[norm_cast]
theorem coe_quotientKey {n : ℕ} (S : Fin n → ℤ) (hn : 0 < n) (d : ℕ) (i : Fin n) :
    (quotientKey S hn d i : ℤ) = (S i - minVal S hn) / (d : ℤ) := by
  unfold quotientKey
  have hnonneg : 0 ≤ S i - minVal S hn := sub_minVal_nonneg S hn i
  rw [Int.natCast_ediv, Int.toNat_of_nonneg hnonneg]

/-- Equation (2) via the real floor function: `q_i = ⌊(s_i - min(S)) / d⌋`. -/
theorem coe_quotientKey_eq_floor {n : ℕ} (S : Fin n → ℤ) (hn : 0 < n) {d : ℕ}
    (i : Fin n) :
    (quotientKey S hn d i : ℤ) = ⌊((S i - minVal S hn : ℤ) : ℝ) / (d : ℝ)⌋ := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [quotientKey]
  · symm
    rw [Int.floor_eq_iff]
    have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    have hqr : (d : ℤ) * (quotientKey S hn d i : ℤ) + (remainderKey S hn d i : ℤ) =
        S i - minVal S hn := by
      rw [coe_quotientKey, coe_remainderKey]
      exact Int.mul_ediv_add_emod (S i - minVal S hn) (d : ℤ)
    have hr_lt : remainderKey S hn d i < d := Nat.mod_lt _ hd
    have hlo : (d : ℝ) * (quotientKey S hn d i : ℝ) ≤ ((S i - minVal S hn : ℤ) : ℝ) := by
      have hZ : (d : ℤ) * (quotientKey S hn d i : ℤ) ≤ S i - minVal S hn := by omega
      have hR : (((d : ℤ) * (quotientKey S hn d i : ℤ) : ℤ) : ℝ) ≤
          ((S i - minVal S hn : ℤ) : ℝ) := Int.cast_le.mpr hZ
      simpa using hR
    have hhi : ((S i - minVal S hn : ℤ) : ℝ) < (d : ℝ) * ((quotientKey S hn d i : ℝ) + 1) := by
      have hZ : S i - minVal S hn < (d : ℤ) * ((quotientKey S hn d i : ℤ) + 1) := by
        have : (remainderKey S hn d i : ℤ) < (d : ℤ) := by exact_mod_cast hr_lt
        linarith
      have hR : ((S i - minVal S hn : ℤ) : ℝ) <
          (((d : ℤ) * ((quotientKey S hn d i : ℤ) + 1) : ℤ) : ℝ) := Int.cast_lt.mpr hZ
      simpa using hR
    refine ⟨?_, ?_⟩
    · rw [le_div_iff₀ hdR]
      simpa [mul_comm] using hlo
    · rw [div_lt_iff₀ hdR]
      simpa [mul_comm] using hhi

/-- Quotient-Remainder Theorem identity for normalized keys:
`d * q_i + r_i = s_i - min(S)` (matching Equation (4) in `main.tex:147`). -/
theorem quotient_remainder_eq {n : ℕ} (S : Fin n → ℤ) (hn : 0 < n) (d : ℕ) (i : Fin n) :
    (d : ℤ) * (quotientKey S hn d i : ℤ) + (remainderKey S hn d i : ℤ) =
      S i - minVal S hn := by
  rw [coe_quotientKey, coe_remainderKey]
  exact Int.mul_ediv_add_emod (S i - minVal S hn) (d : ℤ)

/-- Every normalized remainder key lies strictly below the positive divisor `d`. -/
theorem remainderKey_lt {n : ℕ} (S : Fin n → ℤ) (hn : 0 < n) {d : ℕ} (hd : 0 < d) (i : Fin n) :
    remainderKey S hn d i < d :=
  Nat.mod_lt _ hd

/-- Every normalized quotient key is bounded by `⌊(m - 1) / d⌋`. -/
theorem quotientKey_le_maxQuot {n : ℕ} (S : Fin n → ℤ) (hn : 0 < n) (d : ℕ) (i : Fin n) :
    quotientKey S hn d i ≤ (rangePlusOne S hn - 1) / d :=
  Nat.div_le_div_right (toNat_sub_minVal_le S hn i)

/-- Normalized remainder keys commute with permuting the input sequence. -/
theorem remainderKey_comp_perm {n : ℕ} (S : Fin n → ℤ) (hn : 0 < n) (d : ℕ)
    (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    remainderKey (S ∘ σ) hn d i = remainderKey S hn d (σ i) := by
  unfold remainderKey
  rw [minVal_comp_perm]
  rfl

/-- Normalized quotient keys commute with permuting the input sequence. -/
theorem quotientKey_comp_perm {n : ℕ} (S : Fin n → ℤ) (hn : 0 < n) (d : ℕ)
    (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    quotientKey (S ∘ σ) hn d i = quotientKey S hn d (σ i) := by
  unfold quotientKey
  rw [minVal_comp_perm]
  rfl

end NormalizedKeys

section StableKeySort

/-- Definition 1 (`\label{stable_def}`, `main.tex:167-169`): a destination permutation `dest`
(sending each input index `i` to its output position `dest i`, so the output sequence is
`S ∘ dest.symm`) stably sorts according to the key sequence `K` when:
1. `K i < K j` implies `dest i < dest j` (`s_i ⟶ s_j` in `S'`); and
2. `i < j` and `K i = K j` imply `dest i < dest j` (relative order of equal keys is preserved). -/
structure IsStableKeySort {n : ℕ} {κ : Type*} [LinearOrder κ]
    (K : Fin n → κ) (dest : Equiv.Perm (Fin n)) : Prop where
  /-- Strictly smaller keys precede larger keys in the output sequence. -/
  lt_key : ∀ i j : Fin n, K i < K j → dest i < dest j
  /-- Equal keys retain their original relative order from the input sequence. -/
  stable : ∀ i j : Fin n, i < j → K i = K j → dest i < dest j

/-- Equivalence between `IsStableKeySort` and Mathlib's `Monotone (K ∘ dest.symm)` together with
`IsStable K dest.symm`. -/
theorem isStableKeySort_iff_monotone_and_isStable {n : ℕ} {κ : Type*} [LinearOrder κ]
    (K : Fin n → κ) (dest : Equiv.Perm (Fin n)) :
    IsStableKeySort K dest ↔ Monotone (K ∘ dest.symm) ∧ IsStable K dest.symm := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro p q hpq
      by_contra hlt
      push Not at hlt
      have hpos : dest (dest.symm q) < dest (dest.symm p) :=
        h.lt_key (dest.symm q) (dest.symm p) hlt
      simp only [Equiv.apply_symm_apply] at hpos
      exact not_lt_of_ge hpq hpos
    · rw [Tuple.isStable_iff]
      intro i j hK
      simp only [Equiv.Perm.inv_def, Equiv.symm_symm]
      constructor
      · intro hij
        rcases eq_or_lt_of_le hij with rfl | hlt
        · exact le_rfl
        · exact le_of_lt (h.stable i j hlt hK)
      · intro hdest
        by_contra hji
        push Not at hji
        exact not_lt_of_ge hdest (h.stable j i hji hK.symm)
  · rintro ⟨hmono, hstab⟩
    refine ⟨?_, ?_⟩
    · intro i j hK
      by_contra hle
      push Not at hle
      have h1 : K (dest.symm (dest j)) ≤ K (dest.symm (dest i)) := hmono hle
      simp only [Equiv.symm_apply_apply] at h1
      exact not_lt_of_ge h1 hK
    · intro i j hij hK
      rw [Tuple.isStable_iff] at hstab
      have hle : dest i ≤ dest j := by
        simpa [Equiv.Perm.inv_def] using (hstab hK).mp hij.le
      exact lt_of_le_of_ne hle (dest.injective.ne hij.ne)

/-- A permutation satisfies `IsStableKeySort K dest` if and only if `dest = (Tuple.sort K).symm`. -/
theorem isStableKeySort_iff_eq_sort_symm {n : ℕ} {κ : Type*} [LinearOrder κ]
    (K : Fin n → κ) (dest : Equiv.Perm (Fin n)) :
    IsStableKeySort K dest ↔ dest = (Tuple.sort K).symm := by
  rw [isStableKeySort_iff_monotone_and_isStable, ← Tuple.eq_sort_iff]
  exact ⟨fun h => by rw [← h, Equiv.symm_symm], fun h => by rw [h, Equiv.symm_symm]⟩

/-- Any two stable key-sorting permutations for the same key sequence coincide. -/
theorem isStableKeySort_unique {n : ℕ} {κ : Type*} [LinearOrder κ]
    {K : Fin n → κ} {dest₁ dest₂ : Equiv.Perm (Fin n)}
    (h₁ : IsStableKeySort K dest₁) (h₂ : IsStableKeySort K dest₂) :
    dest₁ = dest₂ := by
  rw [(isStableKeySort_iff_eq_sort_symm K dest₁).mp h₁,
    (isStableKeySort_iff_eq_sort_symm K dest₂).mp h₂]

/-- If all keys are equal, any stable key sort leaves every index unchanged. -/
theorem isStableKeySort_eq_refl_of_const {n : ℕ} {κ : Type*} [LinearOrder κ]
    {K : Fin n → κ} {dest : Equiv.Perm (Fin n)}
    (h : IsStableKeySort K dest) (hconst : ∀ i j : Fin n, K i = K j) :
    dest = Equiv.refl (Fin n) := by
  have hmono : Monotone dest := by
    intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact le_of_lt (h.stable i j hlt (hconst i j))
  exact Equiv.Perm.monotone_iff dest |>.mp hmono

/-- Extension of `K : Fin n → ℕ` by `0` outside `Fin n`, matching the calling convention of
`Cslib.Algorithms.CountingSort.position`. -/
def keyFun {n : ℕ} (K : Fin n → ℕ) (i : ℕ) : ℕ :=
  if h : i < n then K ⟨i, h⟩ else 0

/-- On valid indices `i : Fin n`, `keyFun K i.val = K i`. -/
@[simp]
theorem keyFun_val {n : ℕ} (K : Fin n → ℕ) (i : Fin n) :
    keyFun K i.val = K i := by
  simp [keyFun, i.isLt]

/-- The canonical stable destination permutation induced by `Cslib.Algorithms.CountingSort.position`
(`CslibFrontier.Algorithms.Sorting.Counting`). -/
noncomputable def countingSortDest {n : ℕ} (K : Fin n → ℕ) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective
    (fun i : Fin n =>
      (⟨position (keyFun K) n i.val, position_lt (keyFun K) i.isLt⟩ : Fin n))
    (position_bijective (keyFun K) n)

/-- Value of `countingSortDest K i` as a natural number equals `CountingSort.position`. -/
theorem countingSortDest_val {n : ℕ} (K : Fin n → ℕ) (i : Fin n) :
    (countingSortDest K i).val = position (keyFun K) n i.val := by
  rfl

/-- `countingSortDest K` satisfies Definition 1 (`IsStableKeySort K`). -/
theorem isStableKeySort_countingSortDest {n : ℕ} (K : Fin n → ℕ) :
    IsStableKeySort K (countingSortDest K) where
  lt_key i j hK := by
    change position (keyFun K) n i.val < position (keyFun K) n j.val
    apply position_lt_key (keyFun K) i.isLt
    simpa [keyFun_val] using hK
  stable i j hij hK := by
    change position (keyFun K) n i.val < position (keyFun K) n j.val
    apply position_lt_same (keyFun K) n hij
    simpa [keyFun_val] using hK

/-- `countingSortDest K` coincides with Mathlib's `(Tuple.sort K).symm`. -/
theorem countingSortDest_eq_tupleSort_symm {n : ℕ} (K : Fin n → ℕ) :
    countingSortDest K = (Tuple.sort K).symm :=
  (isStableKeySort_iff_eq_sort_symm K (countingSortDest K)).mp
    (isStableKeySort_countingSortDest K)

end StableKeySort

section QRSortAbstract

/-- Two-pass QR Sort destination permutation (`main.tex:126, 131`):
given a key-sorting subroutine `f`, first stably sort `S` by its normalized remainder keys `R`
(`destR := f S R`, producing `S_R := S ∘ destR.symm`), then stably sort `S_R` by its normalized
quotient keys `Q_R` (`destQ := f S_R Q_R`), composing the two permutations as
`destR.trans destQ`. -/
def qrSortDest {n : ℕ} (f : (Fin n → ℤ) → (Fin n → ℕ) → Equiv.Perm (Fin n))
    (S : Fin n → ℤ) (hn : 0 < n) (d : ℕ) : Equiv.Perm (Fin n) :=
  let destR := f S (remainderKey S hn d)
  let S_R := S ∘ destR.symm
  let destQ := f S_R (quotientKey S_R hn d)
  destR.trans destQ

/-- Output sequence `S' = f(f(S, R), Q)` produced by two-pass QR Sort (`main.tex:126`). -/
def qrSortSeq {n : ℕ} (f : (Fin n → ℤ) → (Fin n → ℕ) → Equiv.Perm (Fin n))
    (S : Fin n → ℤ) (hn : 0 < n) (d : ℕ) : Fin n → ℤ :=
  S ∘ (qrSortDest f S hn d).symm

/-- Explicit characterization of `qrSortDest` in terms of the two pass permutations. -/
theorem qrSortDest_apply {n : ℕ} (f : (Fin n → ℤ) → (Fin n → ℕ) → Equiv.Perm (Fin n))
    (S : Fin n → ℤ) (hn : 0 < n) (d : ℕ) (i : Fin n) :
    qrSortDest f S hn d i =
      f (S ∘ (f S (remainderKey S hn d)).symm)
        (quotientKey (S ∘ (f S (remainderKey S hn d)).symm) hn d)
        (f S (remainderKey S hn d) i) := by
  rfl

/-- `qrSortSeq` equals `S ∘ (qrSortDest f S hn d).symm`. -/
theorem qrSortSeq_eq_comp {n : ℕ} (f : (Fin n → ℤ) → (Fin n → ℕ) → Equiv.Perm (Fin n))
    (S : Fin n → ℤ) (hn : 0 < n) (d : ℕ) :
    qrSortSeq f S hn d = S ∘ (qrSortDest f S hn d).symm := by
  rfl

/-- Applying `qrSortSeq` at output position `qrSortDest f S hn d i` recovers `S i`. -/
theorem qrSortSeq_apply_dest {n : ℕ} (f : (Fin n → ℤ) → (Fin n → ℕ) → Equiv.Perm (Fin n))
    (S : Fin n → ℤ) (hn : 0 < n) (d : ℕ) (i : Fin n) :
    qrSortSeq f S hn d (qrSortDest f S hn d i) = S i := by
  simp [qrSortSeq]

end QRSortAbstract

end Papers.arxiv_2411_07526
