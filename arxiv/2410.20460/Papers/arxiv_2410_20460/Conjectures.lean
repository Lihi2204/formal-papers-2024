module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruce E. Sagan, Alexander N. Wilson,
   "Centralizers in the plactic monoid", arXiv:2410.20460 (v1), https://arxiv.org/abs/2410.20460.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import PaperLib.Combinatorics.Plactic.Greene
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Max
public import Mathlib.Data.Nat.Choose.Basic
public import Papers.arxiv_2410_20460.Necessary

/-!
# Open Problems, Conjectures, and Evacuation Shape Preservation

This module formalizes Section 6 of B. E. Sagan and A. N. Wilson,
*"Centralizers in the plactic monoid"*, `arXiv:2410.20460` (`arXiv:2410.20460v1`), including the
proven row-count bound, the implication from the conjectured row-maximum bound to Lemma 2.3, the
implication from positive log-concavity to unimodality, Lemma 6.4 on shape preservation under
$m$-evacuation, the well-definedness (shape and semistandardness preservation) of split
$m$-evacuation, and the formal `Prop` statements of the open conjectures.

## Main declarations

- **Row-maximum conjecture**: `ConjectureMaxRowBound`,
  `conjectureMaxRowBound_def`, `conjectureMaxRowBound_iff`,
  `length_insertionTableau_ge_of_sublist_descSeq`,
  `le_of_mem_row_of_sublist_descSeq_of_conjectureMaxRowBound`.
- **Power-stability conjecture**:
  `ConjecturePowerInclusionStability`, `ConjecturePowerEqualityStability`,
  `conjecturePowerEqualityStability_imp_inclusionStability`.
- **Unimodality, log-concavity, and binomial expansion of $c_{n,m}(1)$**: `IsUnimodal`,
  `IsLogConcave`, `logConcave_isUnimodal`, `ConjectureCentralizerOneBinomial`,
  `isUnimodal_of_conjectureCentralizerOneBinomial`, `centralizerCount_one_eq_one_forces_a_zero`.
- **$m$-Reverse complement and $m$-evacuation**: `reverseComplementLetter`,
  `reverseComplementWord`, `reverseComplementWord_involutive`, `evacuationTableau`,
  `isTableauRows_evacuationTableau`, `map_length_evacuationTableau_eq`,
  `evacuationTableau_involutive`.
- **Split $m$-evacuation and Conjecture**: `splitReverseComplementWord`,
  `splitReverseComplementWord_involutive`, `splitEvacuationTableau`,
  `map_length_splitEvacuationTableau_eq`, `isTableauRows_splitEvacuationTableau`,
  `ConjectureReverseComplementCentralizer`.
- **Concrete witnesses**: `reverseComplementWord_three_one_one_two_two`,
  `evacuationTableau_shape_witness`, `splitEvacuationTableau_witness`.

## References

* B. E. Sagan and A. N. Wilson, *Centralizers in the plactic monoid*, arXiv:2410.20460 (2024).
* C. Greene, *An extension of Schensted's theorem*, Adv. Math. 14 (1974), 254--265.
* C. Schensted, *Longest increasing and decreasing subsequences*, Canad. J. Math. 13 (1961),
  179--191.
* M.-P. Schützenberger, *Quelques remarques sur une construction de Schensted*, Math. Scand. 12
  (1963), 117--128.
* R. P. Stanley, *Log-concave and unimodal sequences in algebra, combinatorics, and geometry*,
  Ann. New York Acad. Sci. 576 (1989), 500--535.
* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, 2nd ed., Cambridge Univ. Press (2024),
  Appendix A1.2.10.

## Source correspondence

Source file: `main.tex` (`arXiv:2410.20460v1`, lines 1225--1347)

- Conjecture 6.1 (lines 1236--1246): `ConjectureMaxRowBound`,
  `length_insertionTableau_ge_of_sublist_descSeq`,
  `le_of_mem_row_of_sublist_descSeq_of_conjectureMaxRowBound`.
- Conjecture 6.2 (lines 1250--1262): `ConjecturePowerInclusionStability`,
  `ConjecturePowerEqualityStability`, `conjecturePowerEqualityStability_imp_inclusionStability`.
- Conjecture 6.3 (lines 1266--1289): `IsUnimodal`, `IsLogConcave`,
  `logConcave_isUnimodal`, `ConjectureCentralizerOneBinomial`,
  `isUnimodal_of_conjectureCentralizerOneBinomial`, `centralizerCount_one_eq_one_forces_a_zero`.
- Lemma 6.4 (lines 1293--1321): `reverseComplementLetter`, `reverseComplementWord`,
  `evacuationTableau`, `map_length_evacuationTableau_eq`, `evacuationTableau_involutive`.
- Conjecture 6.5 (lines 1323--1336): `splitReverseComplementWord`,
  `splitEvacuationTableau`, `map_length_splitEvacuationTableau_eq`,
  `isTableauRows_splitEvacuationTableau`, `ConjectureReverseComplementCentralizer`.

## Formalization Notes

`ConjectureCentralizerOneBinomial` makes explicit the implicit `2 ≤ n` hypothesis (since `n = 1`
forces `a 0 = 1 ≠ 0`, proved in `centralizerCount_one_eq_one_forces_a_zero`) and types the
binomial-expansion coefficients over `ℚ` (equivalent to `ℝ` since the values and conjectured
coefficients are rational/integer). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2410_20460

open TauCeti Plactic

/-! ### 1. Row-Maximum Conjecture -/

section MaxRowConjecture

/-- **Conjecture 6.1**: if every entry of `u` is at most `m` and `w ∈ centralizer u`,
then every entry in the first `(insertionTableau u).length` rows of `insertionTableau w` is at
most `m`. -/
@[expose] def ConjectureMaxRowBound : Prop :=
  ∀ (u w : List ℕ+) (m : ℕ+), (∀ x ∈ u, x ≤ m) → w ∈ centralizer u →
    ∀ i < (insertionTableau u).length, ∀ x ∈ (insertionTableau w).getD i [], x ≤ m

/-- Unfolds `ConjectureMaxRowBound`. -/
theorem conjectureMaxRowBound_def :
    ConjectureMaxRowBound ↔
      ∀ (u w : List ℕ+) (m : ℕ+), (∀ x ∈ u, x ≤ m) → w ∈ centralizer u →
        ∀ i < (insertionTableau u).length, ∀ x ∈ (insertionTableau w).getD i [], x ≤ m :=
  Iff.rfl

/-- Equivalence unfolding `ConjectureMaxRowBound`. -/
theorem conjectureMaxRowBound_iff :
    ConjectureMaxRowBound ↔
      ∀ (u w : List ℕ+) (m : ℕ+), (∀ x ∈ u, x ≤ m) → w ∈ centralizer u →
        ∀ i < (insertionTableau u).length, ∀ x ∈ (insertionTableau w).getD i [], x ≤ m :=
  Iff.rfl

private theorem sum_length_getD_range_length {α : Type*} (L : List (List α)) :
    ∑ i ∈ Finset.range L.length, (L.getD i []).length = L.flatten.length := by
  induction L with
  | nil => simp
  | cons row rows ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.flatten_cons, List.length_append,
      Nat.add_comm]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [ih]

private theorem exists_strictMono_of_sublist {α : Type*} :
    ∀ {l u : List α}, List.Sublist l u →
      ∃ e : Fin l.length → Fin u.length, StrictMono e ∧ ∀ t : Fin l.length, u[(e t).1] = l[t.1]
  | [], _, .slnil => ⟨fun t ↦ t.elim0, fun t ↦ t.elim0, fun t ↦ t.elim0⟩
  | [], _ :: u, .cons _ h => by
    obtain ⟨e, _, he⟩ := exists_strictMono_of_sublist h
    exact ⟨fun t ↦ t.elim0, fun t ↦ t.elim0, fun t ↦ t.elim0⟩
  | a :: l, x :: u, .cons _ h => by
    obtain ⟨e, hmono, he⟩ := exists_strictMono_of_sublist h
    refine ⟨fun t ↦ Fin.succ (e t), fun i j hij ↦ Fin.succ_lt_succ_iff.mpr (hmono hij), fun t ↦ ?_⟩
    simpa using he t
  | a :: l, _ :: u, .cons_cons _ h => by
    obtain ⟨e, hmono, he⟩ := exists_strictMono_of_sublist h
    let f : Fin (a :: l).length → Fin (a :: u).length := fun t ↦
      if ht : t.1 = 0 then ⟨0, Nat.zero_lt_succ _⟩
      else Fin.succ (e ⟨t.1 - 1, by have ht2 := t.2; simp only [List.length_cons] at ht2; omega⟩)
    refine ⟨f, ?_, ?_⟩
    · intro i j hij
      rcases i with ⟨_ | i', hi'⟩ <;> rcases j with ⟨_ | j', hj'⟩
      · exact absurd hij (lt_irrefl _)
      · simp [f, Fin.lt_def]
      · exact absurd hij (Fin.not_lt_zero _)
      · simp only [f, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
          Nat.add_sub_cancel]
        exact Fin.succ_lt_succ_iff.mpr (hmono (Fin.lt_def.mpr (Nat.lt_of_succ_lt_succ hij)))
    · intro t
      rcases t with ⟨_ | t', ht'⟩
      · simp [f]
      · simp only [f, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
          Nat.add_sub_cancel, Fin.val_succ, List.getElem_cons_succ]
        exact he ⟨t', Nat.lt_of_succ_lt_succ ht'⟩

/-- If `u` contains the decreasing consecutive subsequence `descSeq m k` (`m, m - 1, …, m - k + 1`)
with `k ≤ (m : ℕ)`, then `insertionTableau u` has at least `k` rows. -/
theorem length_insertionTableau_ge_of_sublist_descSeq {u : List ℕ+} {m : ℕ+} {k : ℕ}
    (hk : k ≤ (m : ℕ)) (hsub : List.Sublist (descSeq m k) u) :
    k ≤ (insertionTableau u).length := by
  let r := (insertionTableau u).length
  have hgreene : u.length ≤ greeneInc u r := by
    rw [greeneInc_eq_sum_rowLen, ← insertionTableau_def, sum_length_getD_range_length,
      (flatten_insertionTableau_perm u).length_eq]
  obtain ⟨S, hS, hcard⟩ := (le_greeneInc_iff).mp hgreene
  have hSuniv : S = Finset.univ :=
    Finset.eq_univ_of_card S
      (le_antisymm (by simpa using Finset.card_le_univ S) (by simpa using hcard))
  obtain ⟨c, hc⟩ := (isKIncreasingSubword_iff u r S).mp hS
  obtain ⟨e, he_mono, he_val⟩ := exists_strictMono_of_sublist hsub
  let e' : Fin k → Fin u.length := fun t ↦ e (t.cast (length_descSeq m k).symm)
  have hstrict : ∀ t₁ t₂ : Fin k, t₁ < t₂ →
      c ⟨e' t₁, hSuniv ▸ Finset.mem_univ _⟩ = c ⟨e' t₂, hSuniv ▸ Finset.mem_univ _⟩ → False := by
    intro t₁ t₂ hlt hceq
    have helt : e' t₁ < e' t₂ := he_mono (Fin.lt_def.mpr hlt)
    have hle_u : u[(e' t₁).1] ≤ u[(e' t₂).1] :=
      hc ⟨e' t₁, hSuniv ▸ Finset.mem_univ _⟩ ⟨e' t₂, hSuniv ▸ Finset.mem_univ _⟩ helt hceq
    have h1 : u[(e' t₁).1] = (descSeq m k)[t₁.1]'(by rw [length_descSeq]; exact t₁.2) := by
      simpa [e'] using he_val (t₁.cast (length_descSeq m k).symm)
    have h2 : u[(e' t₂).1] = (descSeq m k)[t₂.1]'(by rw [length_descSeq]; exact t₂.2) := by
      simpa [e'] using he_val (t₂.cast (length_descSeq m k).symm)
    have hle_nat :
        ((descSeq m k)[t₁.1]'(by rw [length_descSeq]; exact t₁.2) : ℕ) ≤
          ((descSeq m k)[t₂.1]'(by rw [length_descSeq]; exact t₂.2) : ℕ) := by
      rw [← h1, ← h2]
      exact hle_u
    rw [getElem_descSeq m hk, getElem_descSeq m hk] at hle_nat
    change (m : ℕ) - t₁.1 ≤ (m : ℕ) - t₂.1 at hle_nat
    omega
  have hinj : Function.Injective fun t : Fin k ↦ c ⟨e' t, hSuniv ▸ Finset.mem_univ _⟩ := by
    intro t₁ t₂ hceq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hstrict t₁ t₂ hlt hceq
    · exact hstrict t₂ t₁ hlt hceq.symm
  simpa using Fintype.card_le_of_injective _ hinj

/-- **Conjecture implies Lemma**: under
`ConjectureMaxRowBound`, if `w ∈ centralizer u`, every letter of `u` is at most `m`, and `u`
contains `descSeq m k` (`k ≤ (m : ℕ)`), then every entry in rows `0, …, k - 1` of
`insertionTableau w` is at most `m`. -/
theorem le_of_mem_row_of_sublist_descSeq_of_conjectureMaxRowBound
    (hconj : ConjectureMaxRowBound) {u w : List ℕ+} {m : ℕ+} {k : ℕ}
    (hk : k ≤ (m : ℕ)) (hw : w ∈ centralizer u) (hmax : ∀ x ∈ u, x ≤ m)
    (hsub : List.Sublist (descSeq m k) u) :
    ∀ i < k, ∀ x ∈ (insertionTableau w).getD i [], x ≤ m :=
  fun i hi x hx ↦
    hconj u w m hmax hw i (hi.trans_le (length_insertionTableau_ge_of_sublist_descSeq hk hsub)) x hx

end MaxRowConjecture

/-! ### 2. Power-Stability Conjecture -/

section PowerStabilityConjecture

/-- The `k`-fold concatenation power `u ^ k` of a word `u : List ℕ+`. -/
@[expose] def repWord (u : List ℕ+) (k : ℕ) : List ℕ+ := (List.replicate k u).flatten

/-- **Conjecture 6.2(a)**: for every word `u : List ℕ+`, there exists
`K ≥ 1` such that `centralizer (u ^ k) ⊆ centralizer (u ^ (k + 1))` for all `k ≥ K`. -/
@[expose] def ConjecturePowerInclusionStability : Prop :=
  ∀ u : List ℕ+, ∃ K ≥ 1, ∀ k ≥ K, centralizer (repWord u k) ⊆ centralizer (repWord u (k + 1))

/-- Unfolds `ConjecturePowerInclusionStability`. -/
theorem conjecturePowerInclusionStability_def :
    ConjecturePowerInclusionStability ↔
      ∀ u : List ℕ+, ∃ K ≥ 1,
        ∀ k ≥ K, centralizer (repWord u k) ⊆ centralizer (repWord u (k + 1)) :=
  Iff.rfl

/-- Equivalence unfolding `ConjecturePowerInclusionStability`. -/
theorem conjecturePowerInclusionStability_iff :
    ConjecturePowerInclusionStability ↔
      ∀ u : List ℕ+, ∃ K ≥ 1,
        ∀ k ≥ K, centralizer (repWord u k) ⊆ centralizer (repWord u (k + 1)) :=
  Iff.rfl

/-- **Conjecture 6.2(b)**: for every word `u : List ℕ+`, there exists
`L ≥ 1` such that `centralizer (u ^ k) = centralizer (u ^ (k + 1))` for all `k ≥ L`. -/
@[expose] def ConjecturePowerEqualityStability : Prop :=
  ∀ u : List ℕ+, ∃ L ≥ 1, ∀ k ≥ L, centralizer (repWord u k) = centralizer (repWord u (k + 1))

/-- Unfolds `ConjecturePowerEqualityStability`. -/
theorem conjecturePowerEqualityStability_def :
    ConjecturePowerEqualityStability ↔
      ∀ u : List ℕ+, ∃ L ≥ 1,
        ∀ k ≥ L, centralizer (repWord u k) = centralizer (repWord u (k + 1)) :=
  Iff.rfl

/-- Equivalence unfolding `ConjecturePowerEqualityStability`. -/
theorem conjecturePowerEqualityStability_iff :
    ConjecturePowerEqualityStability ↔
      ∀ u : List ℕ+, ∃ L ≥ 1,
        ∀ k ≥ L, centralizer (repWord u k) = centralizer (repWord u (k + 1)) :=
  Iff.rfl

/-- Eventual equality of power centralizers (Conjecture 6.2(b)) immediately implies
eventual inclusion (Conjecture 6.2(a)). -/
theorem conjecturePowerEqualityStability_imp_inclusionStability
    (h : ConjecturePowerEqualityStability) : ConjecturePowerInclusionStability := fun u ↦ by
  obtain ⟨L, hL, hLeq⟩ := h u
  exact ⟨L, hL, fun k hk ↦ (hLeq k hk).subset⟩

end PowerStabilityConjecture

/-! ### 3. Unimodality, Log-Concavity, and Binomial Expansion of $c_{n,m}(1)$ -/

section UnimodalLogConcaveConjecture

/-- A finite sequence `a 0, a 1, …, a n` of rational numbers is **unimodal** if there exists a peak
index `k ≤ n` such that `a` is weakly increasing up to `k` and weakly decreasing from `k` to `n`. -/
@[expose] def IsUnimodal (a : ℕ → ℚ) (n : ℕ) : Prop :=
  ∃ k ≤ n, (∀ i < k, a i ≤ a (i + 1)) ∧ (∀ i, k ≤ i → i < n → a (i + 1) ≤ a i)

/-- Unfolds `IsUnimodal`. -/
theorem isUnimodal_def (a : ℕ → ℚ) (n : ℕ) :
    IsUnimodal a n ↔
      ∃ k ≤ n, (∀ i < k, a i ≤ a (i + 1)) ∧ (∀ i, k ≤ i → i < n → a (i + 1) ≤ a i) :=
  Iff.rfl

/-- Equivalence unfolding `IsUnimodal`. -/
theorem isUnimodal_iff (a : ℕ → ℚ) (n : ℕ) :
    IsUnimodal a n ↔
      ∃ k ≤ n, (∀ i < k, a i ≤ a (i + 1)) ∧ (∀ i, k ≤ i → i < n → a (i + 1) ≤ a i) :=
  Iff.rfl

/-- A finite sequence `a 0, a 1, …, a n` of rational numbers is **log-concave** if
`a (i - 1) * a (i + 1) ≤ a i ^ 2` for all `0 < i < n`. -/
@[expose] def IsLogConcave (a : ℕ → ℚ) (n : ℕ) : Prop :=
  ∀ i, 0 < i → i < n → a (i - 1) * a (i + 1) ≤ a i ^ 2

/-- Unfolds `IsLogConcave`. -/
theorem isLogConcave_def (a : ℕ → ℚ) (n : ℕ) :
    IsLogConcave a n ↔ ∀ i, 0 < i → i < n → a (i - 1) * a (i + 1) ≤ a i ^ 2 :=
  Iff.rfl

/-- Equivalence unfolding `IsLogConcave`. -/
theorem isLogConcave_iff (a : ℕ → ℚ) (n : ℕ) :
    IsLogConcave a n ↔ ∀ i, 0 < i → i < n → a (i - 1) * a (i + 1) ≤ a i ^ 2 :=
  Iff.rfl

/-- **Positive log-concave sequences are unimodal** (Section 6, line 1276): if `0 < a i` for all
`i ≤ n` and `IsLogConcave a n`, then `IsUnimodal a n`. -/
theorem logConcave_isUnimodal {a : ℕ → ℚ} {n : ℕ} (hpos : ∀ i ≤ n, 0 < a i)
    (hlc : IsLogConcave a n) : IsUnimodal a n := by
  classical
  let S := (Finset.range (n + 1)).filter fun k ↦ ∀ i < k, a i ≤ a (i + 1)
  have h0 : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ n),
    fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩
  let k := S.max' ⟨0, h0⟩
  have hk_mem : k ∈ S := Finset.max'_mem S ⟨0, h0⟩
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk_mem).1)
  have hinc : ∀ i < k, a i ≤ a (i + 1) := (Finset.mem_filter.mp hk_mem).2
  refine ⟨k, hkn, hinc, fun i hki hin ↦ ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hki
  induction d with
  | zero =>
    rw [Nat.add_zero]
    by_contra hlt
    have hk1_mem : k + 1 ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), fun j hj ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
      · exact hinc j hj'
      · exact le_of_lt (not_le.mp hlt)
    have hle_max : k + 1 ≤ k := Finset.le_max' S (k + 1) hk1_mem
    omega
  | succ d ih =>
    have hkd : k + d < n := by omega
    have hprev : a (k + d + 1) ≤ a (k + d) := ih (Nat.le_add_right k d) hkd
    have hlc_step : a (k + d) * a (k + (d + 1) + 1) ≤ a (k + d + 1) ^ 2 := by
      simpa [Nat.add_assoc] using hlc (k + d + 1) (by omega) (by omega)
    have hpos1 : 0 < a (k + d + 1) := hpos (k + d + 1) (by omega)
    have hpos2 : 0 ≤ a (k + (d + 1) + 1) := (hpos (k + (d + 1) + 1) (by omega)).le
    have hmul : a (k + d + 1) * a (k + (d + 1) + 1) ≤ a (k + d + 1) * a (k + d + 1) :=
      (mul_le_mul_of_nonneg_right hprev hpos2).trans (by simpa [sq] using hlc_step)
    exact le_of_mul_le_mul_left hmul hpos1

/-- **Binomial expansion conjecture for $c_{n,m}(1)$** (Conjecture 6.3, lines 1277--1289): for
fixed `n ≥ 2` and coefficients `a : ℕ → ℚ` representing
`c_{n,m}(1) = ∑_{k < n} a k * Nat.choose m k` for all `m ≥ n`, (a) `a 0 = 0` and `a 1 = 1`,
(b) `a k ∈ ℕ+` for `1 ≤ k < n`, (c) the sequence `a 1, …, a (n - 1)` is log-concave and
unimodal, and (d) `a k ≤ a ((n + 1) / 2)` for `1 ≤ k < n` (where `(n + 1) / 2 = ⌈n / 2⌉`). -/
@[expose] def ConjectureCentralizerOneBinomial (n : ℕ) (_hn : 2 ≤ n) (a : ℕ → ℚ) : Prop :=
  (∀ m ≥ n, (centralizerCount n m [(1 : ℕ+)] : ℚ) =
    ∑ k ∈ Finset.range n, a k * (Nat.choose m k : ℚ)) ∧
  (a 0 = 0 ∧ a 1 = 1) ∧
  (∀ k, 1 ≤ k → k < n → ∃ p : ℕ+, a k = (p : ℚ)) ∧
  (IsLogConcave (fun i ↦ a (i + 1)) (n - 2) ∧ IsUnimodal (fun i ↦ a (i + 1)) (n - 2)) ∧
  (∀ k, 1 ≤ k → k < n → a k ≤ a ((n + 1) / 2))

/-- Unfolds `ConjectureCentralizerOneBinomial`. -/
theorem conjectureCentralizerOneBinomial_def (n : ℕ) (hn : 2 ≤ n) (a : ℕ → ℚ) :
    ConjectureCentralizerOneBinomial n hn a ↔
      (∀ m ≥ n, (centralizerCount n m [(1 : ℕ+)] : ℚ) =
        ∑ k ∈ Finset.range n, a k * (Nat.choose m k : ℚ)) ∧
      (a 0 = 0 ∧ a 1 = 1) ∧
      (∀ k, 1 ≤ k → k < n → ∃ p : ℕ+, a k = (p : ℚ)) ∧
      (IsLogConcave (fun i ↦ a (i + 1)) (n - 2) ∧ IsUnimodal (fun i ↦ a (i + 1)) (n - 2)) ∧
      (∀ k, 1 ≤ k → k < n → a k ≤ a ((n + 1) / 2)) :=
  Iff.rfl

/-- Equivalence unfolding `ConjectureCentralizerOneBinomial`. -/
theorem conjectureCentralizerOneBinomial_iff (n : ℕ) (hn : 2 ≤ n) (a : ℕ → ℚ) :
    ConjectureCentralizerOneBinomial n hn a ↔
      (∀ m ≥ n, (centralizerCount n m [(1 : ℕ+)] : ℚ) =
        ∑ k ∈ Finset.range n, a k * (Nat.choose m k : ℚ)) ∧
      (a 0 = 0 ∧ a 1 = 1) ∧
      (∀ k, 1 ≤ k → k < n → ∃ p : ℕ+, a k = (p : ℚ)) ∧
      (IsLogConcave (fun i ↦ a (i + 1)) (n - 2) ∧ IsUnimodal (fun i ↦ a (i + 1)) (n - 2)) ∧
      (∀ k, 1 ≤ k → k < n → a k ≤ a ((n + 1) / 2)) :=
  Iff.rfl

/-- Unimodality of `a 1, …, a (n - 1)` in `ConjectureCentralizerOneBinomial` follows directly
from positivity (b) and log-concavity (c) via `logConcave_isUnimodal`. -/
theorem isUnimodal_of_conjectureCentralizerOneBinomial {n : ℕ} {hn : 2 ≤ n} {a : ℕ → ℚ}
    (h : ConjectureCentralizerOneBinomial n hn a) :
    IsUnimodal (fun i ↦ a (i + 1)) (n - 2) :=
  logConcave_isUnimodal
    (fun i hi ↦ by
      obtain ⟨p, hp⟩ := h.2.2.1 (i + 1) (by omega) (by omega)
      rw [hp]; exact_mod_cast p.pos)
    h.2.2.2.1.1

/-- **Boundary justification for `2 ≤ n` in Conjecture 6.3**: at `n = 1`, any binomial expansion
`c_{1, m}(1) = ∑_{k < 1} a_k \binom{m}{k}` for `m ≥ 1` forces `a 0 = 1 ≠ 0` (since
`centralizerCount 1 2 [1] = 1`), contradicting part `(a)`. -/
theorem centralizerCount_one_eq_one_forces_a_zero (a : ℕ → ℚ)
    (h : ∀ m ≥ 1, (centralizerCount 1 m [(1 : ℕ+)] : ℚ) =
      ∑ k ∈ Finset.range 1, a k * (Nat.choose m k : ℚ)) :
    a 0 = 1 := by
  have h2 := h 2 (by decide)
  rw [centralizerCount_one_two_singleton_one] at h2
  simpa using h2.symm

end UnimodalLogConcaveConjecture

/-! ### 4. $m$-Reverse Complement, $m$-Evacuation, and Lemma -/

section EvacuationShape

/-- The **$m$-complement** `m - x + 1` of a positive integer `x` (clamped at `1` if `x > m`). -/
@[expose] def reverseComplementLetter (m x : ℕ+) : ℕ+ :=
  Nat.toPNat' ((m : ℕ) + 1 - (x : ℕ))

/-- Unfolds `reverseComplementLetter`. -/
theorem reverseComplementLetter_def (m x : ℕ+) :
    reverseComplementLetter m x = Nat.toPNat' ((m : ℕ) + 1 - (x : ℕ)) :=
  rfl

/-- When `x ≤ m`, `(reverseComplementLetter m x : ℕ) = (m : ℕ) + 1 - (x : ℕ)`. -/
theorem coe_reverseComplementLetter_of_le {m x : ℕ+} (hx : x ≤ m) :
    (reverseComplementLetter m x : ℕ) = (m : ℕ) + 1 - (x : ℕ) :=
  PNat.toPNat'_coe (by have := x.pos; have : (x : ℕ) ≤ (m : ℕ) := hx; omega)

/-- When `x ≤ m`, `reverseComplementLetter m x ≤ m`. -/
theorem reverseComplementLetter_le_of_le {m x : ℕ+} (hx : x ≤ m) :
    reverseComplementLetter m x ≤ m := by
  change (reverseComplementLetter m x : ℕ) ≤ (m : ℕ)
  rw [coe_reverseComplementLetter_of_le hx]
  have := x.pos; omega

/-- Applying `reverseComplementLetter m` twice fixes every `x ≤ m`. -/
theorem reverseComplementLetter_involutive {m x : ℕ+} (hx : x ≤ m) :
    reverseComplementLetter m (reverseComplementLetter m x) = x := by
  refine PNat.eq ?_
  rw [coe_reverseComplementLetter_of_le (reverseComplementLetter_le_of_le hx),
    coe_reverseComplementLetter_of_le hx]
  have := x.pos; have : (x : ℕ) ≤ (m : ℕ) := hx; omega

/-- `reverseComplementLetter m` is strictly antitone on `{x : ℕ+ | x ≤ m}`. -/
theorem strictAntiOn_reverseComplementLetter (m : ℕ+) :
    StrictAntiOn (reverseComplementLetter m) {x : ℕ+ | x ≤ m} := by
  intro x hx y hy hxy
  change (reverseComplementLetter m y : ℕ) < (reverseComplementLetter m x : ℕ)
  rw [coe_reverseComplementLetter_of_le hy, coe_reverseComplementLetter_of_le hx]
  have : (x : ℕ) ≤ (m : ℕ) := hx; have : (y : ℕ) ≤ (m : ℕ) := hy
  have : (x : ℕ) < (y : ℕ) := hxy; omega

/-- The **$m$-reverse complement** $\mathrm{RC}_m(w)$ of a word `w : List ℕ+`, reversing `w` and
applying `x ↦ m - x + 1` to each letter. -/
@[expose] def reverseComplementWord (m : ℕ+) (w : List ℕ+) : List ℕ+ :=
  w.reverse.map (reverseComplementLetter m)

/-- Unfolds `reverseComplementWord`. -/
theorem reverseComplementWord_def (m : ℕ+) (w : List ℕ+) :
    reverseComplementWord m w = w.reverse.map (reverseComplementLetter m) :=
  rfl

@[simp, grind =]
theorem length_reverseComplementWord (m : ℕ+) (w : List ℕ+) :
    (reverseComplementWord m w).length = w.length := by
  simp [reverseComplementWord]

/-- If all letters of `w` are at most `m`, then all letters of `reverseComplementWord m w` are
also at most `m`. -/
theorem mem_reverseComplementWord_le {m : ℕ+} {w : List ℕ+} (hw : ∀ x ∈ w, x ≤ m) :
    ∀ y ∈ reverseComplementWord m w, y ≤ m := by
  intro y hy
  simp only [reverseComplementWord, List.mem_map, List.mem_reverse] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  exact reverseComplementLetter_le_of_le (hw x hx)

/-- `reverseComplementWord m` is an involution on words with entries at most `m`. -/
theorem reverseComplementWord_involutive {m : ℕ+} {w : List ℕ+} (hw : ∀ x ∈ w, x ≤ m) :
    reverseComplementWord m (reverseComplementWord m w) = w := by
  simp only [reverseComplementWord, ← List.map_reverse, List.reverse_reverse, List.map_map]
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  simp only [List.getElem_map, Function.comp_apply]
  exact reverseComplementLetter_involutive (hw w[i] (List.getElem_mem hi₂))

/-- The **$m$-evacuation** $\epsilon_m(T) = P(\mathrm{RC}_m(\mathrm{rw}(T)))$ of a semistandard
Young tableau `T`. -/
@[expose] def evacuationTableau (m : ℕ+) (T : List (List ℕ+)) : List (List ℕ+) :=
  insertionTableau (reverseComplementWord m (rowReadingWord T))

/-- Unfolds `evacuationTableau`. -/
theorem evacuationTableau_def (m : ℕ+) (T : List (List ℕ+)) :
    evacuationTableau m T = insertionTableau (reverseComplementWord m (rowReadingWord T)) :=
  rfl

/-- The $m$-evacuation of any tableau satisfies `List.IsTableauRows`. -/
theorem isTableauRows_evacuationTableau (m : ℕ+) (T : List (List ℕ+)) :
    (evacuationTableau m T).IsTableauRows :=
  isTableauRows_insertionTableau _

/-- **Lemma**: if `T` is a semistandard Young tableau with every entry at most
`m`, then `T` and `evacuationTableau m T` have the same shape (list of row lengths). -/
theorem map_length_evacuationTableau_eq {m : ℕ+} {T : List (List ℕ+)} (hT : T.IsTableauRows)
    (hm : ∀ row ∈ T, ∀ x ∈ row, x ≤ m) :
    (evacuationTableau m T).map List.length = T.map List.length := by
  have hanti : ∀ a ∈ rowReadingWord T, ∀ b ∈ rowReadingWord T, a < b →
      reverseComplementLetter m b < reverseComplementLetter m a := fun a ha b hb hab ↦ by
    obtain ⟨ra, hra, hxa⟩ := mem_rowReadingWord_iff.mp ha
    obtain ⟨rb, hrb, hxb⟩ := mem_rowReadingWord_iff.mp hb
    exact strictAntiOn_reverseComplementLetter m (hm ra hra a hxa) (hm rb hrb b hxb) hab
  rw [evacuationTableau_def, reverseComplementWord_def, List.map_reverse, insertionTableau_def,
    map_length_robinsonSchensted_reverse_map hanti, ← insertionTableau_def,
    insertionTableau_rowReadingWord hT]

private theorem knuthStep_reverseComplementWord {m : ℕ+} {u v : List ℕ+}
    (hu : ∀ x ∈ u, x ≤ m) (h : KnuthStep u v) :
    KnuthEquiv (reverseComplementWord m u) (reverseComplementWord m v) := by
  cases h with
  | acb_cab x y hab hbc =>
    rename_i a b c
    have ha : a ≤ m := hu a (by simp)
    have hb : b ≤ m := hu b (by simp)
    have hc : c ≤ m := hu c (by simp)
    have hcb : reverseComplementLetter m c < reverseComplementLetter m b :=
      strictAntiOn_reverseComplementLetter m hb hc hbc
    have hba : reverseComplementLetter m b ≤ reverseComplementLetter m a :=
      (eq_or_lt_of_le hab).elim (· ▸ le_rfl) fun hlt ↦
        (strictAntiOn_reverseComplementLetter m ha hb hlt).le
    simpa [reverseComplementWord, List.append_assoc] using
      knuthEquiv_bac_bca (y.reverse.map (reverseComplementLetter m))
        (x.reverse.map (reverseComplementLetter m)) hcb hba
  | bac_bca x y hab hbc =>
    rename_i a b c
    have ha : a ≤ m := hu a (by simp)
    have hb : b ≤ m := hu b (by simp)
    have hc : c ≤ m := hu c (by simp)
    have hcb : reverseComplementLetter m c ≤ reverseComplementLetter m b :=
      (eq_or_lt_of_le hbc).elim (· ▸ le_rfl) fun hlt ↦
        (strictAntiOn_reverseComplementLetter m hb hc hlt).le
    have hba : reverseComplementLetter m b < reverseComplementLetter m a :=
      strictAntiOn_reverseComplementLetter m ha hb hab
    simpa [reverseComplementWord, List.append_assoc] using
      knuthEquiv_acb_cab (y.reverse.map (reverseComplementLetter m))
        (x.reverse.map (reverseComplementLetter m)) hcb hba

/-- $m$-Reverse complement preserves Knuth equivalence on words with entries at most `m`. -/
theorem knuthEquiv_reverseComplementWord {m : ℕ+} {u v : List ℕ+}
    (hu : ∀ x ∈ u, x ≤ m) (h : KnuthEquiv u v) :
    KnuthEquiv (reverseComplementWord m u) (reverseComplementWord m v) := by
  induction h with
  | rel _ _ hstep => exact knuthStep_reverseComplementWord hu hstep
  | refl _ => exact knuthEquiv_refl _
  | @symm a b hab ih =>
    exact knuthEquiv_symm (ih fun x hx ↦ hu x ((KnuthEquiv.mem_iff hab).mp hx))
  | @trans a b c hab _ ih₁ ih₂ =>
    exact knuthEquiv_trans (ih₁ hu) (ih₂ fun x hx ↦ hu x ((KnuthEquiv.mem_iff hab).mpr hx))

/-- $m$-Evacuation is an involution on semistandard tableaux with entries at most `m`. -/
theorem evacuationTableau_involutive {m : ℕ+} {T : List (List ℕ+)} (hT : T.IsTableauRows)
    (hm : ∀ row ∈ T, ∀ x ∈ row, x ≤ m) :
    evacuationTableau m (evacuationTableau m T) = T := by
  have hrw_le : ∀ x ∈ rowReadingWord T, x ≤ m := fun x hx ↦ by
    obtain ⟨row, hrow, hxr⟩ := mem_rowReadingWord_iff.mp hx; exact hm row hrow x hxr
  have hrc_le : ∀ x ∈ reverseComplementWord m (rowReadingWord T), x ≤ m :=
    mem_reverseComplementWord_le hrw_le
  have hknuth := knuthEquiv_reverseComplementWord hrc_le
    (knuthEquiv_rowReadingWord_insertionTableau (reverseComplementWord m (rowReadingWord T)))
  rw [evacuationTableau_def, evacuationTableau_def,
    ← knuthEquiv_imp_insertionTableau_eq hknuth, reverseComplementWord_involutive hrw_le,
    insertionTableau_rowReadingWord hT]

end EvacuationShape

/-! ### 5. Split $m$-Reverse Complement, Split $m$-Evacuation, and Conjecture -/

section SplitEvacuationAndConjecture

/-- Replaces the entries of `w` that are `≤ m` in order by the elements of `ys`, leaving entries
`> m` fixed in place. -/
@[expose] def spliceByLe (m : ℕ+) : List ℕ+ → List ℕ+ → List ℕ+
  | [], _ => []
  | x :: xs, ys =>
    if x ≤ m then
      match ys with
      | [] => x :: spliceByLe m xs []
      | y :: ys' => y :: spliceByLe m xs ys'
    else
      x :: spliceByLe m xs ys

private theorem filter_le_spliceByLe (m : ℕ+) :
    ∀ (w ys : List ℕ+), ys.length = (w.filter (· ≤ m)).length → (∀ y ∈ ys, y ≤ m) →
      (spliceByLe m w ys).filter (· ≤ m) = ys
  | [], [], _, _ => rfl
  | [], _ :: _, hlen, _ => by simp at hlen
  | x :: xs, ys, hlen, hys => by
    by_cases hxm : x ≤ m
    · cases ys with
      | nil => simp [hxm] at hlen
      | cons y ys' =>
        have hym : y ≤ m := hys y List.mem_cons_self
        have hlen' : ys'.length = (xs.filter (· ≤ m)).length := by simpa [hxm] using hlen
        simp [spliceByLe, hxm, hym,
          filter_le_spliceByLe m xs ys' hlen' fun z hz ↦ hys z (List.mem_cons_of_mem _ hz)]
    · simp [spliceByLe, hxm, filter_le_spliceByLe m xs ys (by simpa [hxm] using hlen) hys]

private theorem spliceByLe_eq_self (m : ℕ+) :
    ∀ w : List ℕ+, spliceByLe m w (w.filter (· ≤ m)) = w
  | [] => rfl
  | x :: xs => by
    by_cases hxm : x ≤ m <;> simp [spliceByLe, hxm, spliceByLe_eq_self m xs]

private theorem spliceByLe_spliceByLe (m : ℕ+) :
    ∀ (w ys zs : List ℕ+), ys.length = (w.filter (· ≤ m)).length →
      zs.length = (w.filter (· ≤ m)).length → (∀ y ∈ ys, y ≤ m) →
      spliceByLe m (spliceByLe m w ys) zs = spliceByLe m w zs
  | [], [], [], _, _, _ => rfl
  | [], _ :: _, _, hlen, _, _ => by simp at hlen
  | [], [], _ :: _, _, hlenz, _ => by simp at hlenz
  | x :: xs, ys, zs, hlen, hlenz, hys => by
    by_cases hxm : x ≤ m
    · cases ys with
      | nil => simp [hxm] at hlen
      | cons y ys' =>
        cases zs with
        | nil => simp [hxm] at hlenz
        | cons z zs' =>
          have hym : y ≤ m := hys y List.mem_cons_self
          have hlen' : ys'.length = (xs.filter (· ≤ m)).length := by simpa [hxm] using hlen
          have hlenz' : zs'.length = (xs.filter (· ≤ m)).length := by simpa [hxm] using hlenz
          simp [spliceByLe, hxm, hym,
            spliceByLe_spliceByLe m xs ys' zs' hlen' hlenz'
              fun u hu ↦ hys u (List.mem_cons_of_mem _ hu)]
    · have hlen' : ys.length = (xs.filter (· ≤ m)).length := by simpa [hxm] using hlen
      have hlenz' : zs.length = (xs.filter (· ≤ m)).length := by simpa [hxm] using hlenz
      simp [spliceByLe, hxm, spliceByLe_spliceByLe m xs ys zs hlen' hlenz' hys]

/-- The **extended $m$-reverse complement** $\mathrm{RC}_m(w)$ on arbitrary words `w : List ℕ+`,
replacing the subword of letters `≤ m` by its $m$-reverse complement while leaving letters `> m`
fixed in their positions. -/
@[expose] def splitReverseComplementWord (m : ℕ+) (w : List ℕ+) : List ℕ+ :=
  spliceByLe m w (reverseComplementWord m (w.filter (· ≤ m)))

/-- Unfolds `splitReverseComplementWord`. -/
theorem splitReverseComplementWord_def (m : ℕ+) (w : List ℕ+) :
    splitReverseComplementWord m w = spliceByLe m w (reverseComplementWord m (w.filter (· ≤ m))) :=
  rfl

private theorem spliceByLe_eq_right_of_forall_le (m : ℕ+) :
    ∀ (w ys : List ℕ+), (∀ x ∈ w, x ≤ m) → ys.length = w.length → spliceByLe m w ys = ys
  | [], [], _, _ => rfl
  | [], _ :: _, _, hlen => by simp at hlen
  | x :: _, [], _, hlen => by simp at hlen
  | x :: xs, y :: ys', hw, hlen => by
    have hxm : x ≤ m := hw x List.mem_cons_self
    simp [spliceByLe, hxm,
      spliceByLe_eq_right_of_forall_le m xs ys'
        (fun z hz ↦ hw z (List.mem_cons_of_mem _ hz)) (by simpa using hlen)]

/-- On words whose entries are all at most `m`, `splitReverseComplementWord m w` coincides with
`reverseComplementWord m w`. -/
theorem splitReverseComplementWord_eq_of_forall_le {m : ℕ+} {w : List ℕ+}
    (hw : ∀ x ∈ w, x ≤ m) :
    splitReverseComplementWord m w = reverseComplementWord m w := by
  have hfilt : w.filter (· ≤ m) = w := List.filter_eq_self.mpr fun x hx ↦ decide_eq_true (hw x hx)
  rw [splitReverseComplementWord_def, hfilt]
  exact spliceByLe_eq_right_of_forall_le m w _ hw (length_reverseComplementWord m w)

/-- `splitReverseComplementWord m` is an involution on all words `w : List ℕ+`. -/
theorem splitReverseComplementWord_involutive (m : ℕ+) (w : List ℕ+) :
    splitReverseComplementWord m (splitReverseComplementWord m w) = w := by
  have hsub_le : ∀ x ∈ w.filter (· ≤ m), x ≤ m := fun x hx ↦
    of_decide_eq_true (List.mem_filter.mp hx).2
  have hrc_le : ∀ y ∈ reverseComplementWord m (w.filter (· ≤ m)), y ≤ m :=
    mem_reverseComplementWord_le hsub_le
  have hlen : (reverseComplementWord m (w.filter (· ≤ m))).length = (w.filter (· ≤ m)).length :=
    length_reverseComplementWord m _
  rw [splitReverseComplementWord_def, splitReverseComplementWord_def,
    filter_le_spliceByLe m w _ hlen hrc_le, reverseComplementWord_involutive hsub_le,
    spliceByLe_spliceByLe m w _ _ hlen rfl hrc_le, spliceByLe_eq_self]

/-- Replaces the prefix of entries `≤ m` in each row of `T` by the corresponding row of `E`,
retaining the suffix of entries `> m`. -/
@[expose] def zipRowsAppend (m : ℕ+) : List (List ℕ+) → List (List ℕ+) → List (List ℕ+)
  | [], _ => []
  | row :: rows, [] =>
    row.filter (fun x ↦ ¬ x ≤ m) :: zipRowsAppend m rows []
  | row :: rows, erow :: erows =>
    (erow ++ row.filter (fun x ↦ ¬ x ≤ m)) :: zipRowsAppend m rows erows

private theorem length_zipRowsAppend (m : ℕ+) :
    ∀ (T E : List (List ℕ+)), (zipRowsAppend m T E).length = T.length
  | [], _ => rfl
  | _ :: rows, [] => by simp [zipRowsAppend, length_zipRowsAppend m rows []]
  | _ :: rows, _ :: erows => by simp [zipRowsAppend, length_zipRowsAppend m rows erows]

/-- The **split $m$-evacuation** $\tau_m(T)$ of a semistandard tableau `T`: replaces the subarray
`T_{\le m}` of entries at most `m` with `evacuationTableau m T_{\le m}` and keeps all entries
`> m` unchanged. -/
@[expose] def splitEvacuationTableau (m : ℕ+) (T : List (List ℕ+)) : List (List ℕ+) :=
  let Tle := (T.map (List.filter (· ≤ m))).filter (· ≠ [])
  zipRowsAppend m T (evacuationTableau m Tle)

/-- Unfolds `splitEvacuationTableau`. -/
theorem splitEvacuationTableau_def (m : ℕ+) (T : List (List ℕ+)) :
    splitEvacuationTableau m T =
      zipRowsAppend m T (evacuationTableau m ((T.map (List.filter (· ≤ m))).filter (· ≠ []))) :=
  rfl

private theorem sortedLE_eq_filter_append_filter_not (m : ℕ+) :
    ∀ {row : List ℕ+}, row.SortedLE →
      row = row.filter (· ≤ m) ++ row.filter (fun x ↦ ¬ x ≤ m)
  | [], _ => rfl
  | a :: row, hsort => by
    obtain ⟨ha, hrow⟩ := List.sortedLE_cons.mp hsort
    by_cases ham : a ≤ m
    · have h1 : decide (a ≤ m) = true := decide_eq_true ham
      have h2 : decide (¬ a ≤ m) = false := decide_eq_false (not_not.mpr ham)
      simp only [List.filter_cons, h1, h2, Bool.false_eq_true, ↓reduceIte, List.cons_append]
      exact congrArg (a :: ·) (sortedLE_eq_filter_append_filter_not m hrow)
    · have hall : ∀ b ∈ row, ¬ b ≤ m := fun b hb hbm ↦ ham ((ha b hb).trans hbm)
      have hnil : row.filter (· ≤ m) = [] :=
        List.filter_eq_nil_iff.mpr fun b hb hbm ↦ hall b hb (of_decide_eq_true hbm)
      have hself : row.filter (fun x ↦ ¬ x ≤ m) = row :=
        List.filter_eq_self.mpr fun b hb ↦ decide_eq_true (hall b hb)
      have h1 : decide (a ≤ m) = false := decide_eq_false ham
      have h2 : decide (¬ a ≤ m) = true := decide_eq_true ham
      simp only [List.filter_cons, h1, h2, Bool.false_eq_true, ↓reduceIte, hnil, hself,
        List.nil_append]

private theorem isRowAbove_filter_le (m : ℕ+) {r₁ r₂ : List ℕ+}
    (hs₁ : r₁.SortedLE) (hs₂ : r₂.SortedLE) (hab : r₁.IsRowAbove r₂) :
    (r₁.filter (· ≤ m)).IsRowAbove (r₂.filter (· ≤ m)) := by
  have heq₁ := sortedLE_eq_filter_append_filter_not m hs₁
  have heq₂ := sortedLE_eq_filter_append_filter_not m hs₂
  have hlen₁ : r₁.length = (r₁.filter (· ≤ m)).length + (r₁.filter (fun x ↦ ¬ x ≤ m)).length := by
    simpa using congrArg List.length heq₁
  have hlen₂ : r₂.length = (r₂.filter (· ≤ m)).length + (r₂.filter (fun x ↦ ¬ x ≤ m)).length := by
    simpa using congrArg List.length heq₂
  have hlen : (r₂.filter (· ≤ m)).length ≤ (r₁.filter (· ≤ m)).length := by
    by_contra hlt
    have hk : (r₁.filter (· ≤ m)).length < (r₂.filter (· ≤ m)).length := Nat.not_le.mp hlt
    have hk₂ : (r₁.filter (· ≤ m)).length < r₂.length := by omega
    have hk₁ : (r₁.filter (· ≤ m)).length < r₁.length := hk₂.trans_le hab.length_le
    have hr2_le : r₂[(r₁.filter (· ≤ m)).length] ≤ m := by
      have hm2 : (r₂.filter (· ≤ m))[(r₁.filter (· ≤ m)).length] ≤ m :=
        of_decide_eq_true (List.mem_filter.mp (List.getElem_mem hk)).2
      have happ := congrArg (fun l ↦ l[(r₁.filter (· ≤ m)).length]?) heq₂
      rw [List.getElem?_eq_getElem hk₂, List.getElem?_append_left hk,
        List.getElem?_eq_getElem hk, Option.some.injEq] at happ
      rwa [happ]
    have hr1_gt : ¬ r₁[(r₁.filter (· ≤ m)).length] ≤ m := by
      have happ := congrArg (fun l ↦ l[(r₁.filter (· ≤ m)).length]?) heq₁
      have hk_gt : (r₁.filter (· ≤ m)).length - (r₁.filter (· ≤ m)).length <
          (r₁.filter (fun x ↦ ¬ x ≤ m)).length := by omega
      rw [List.getElem?_eq_getElem hk₁, List.getElem?_append_right le_rfl,
        List.getElem?_eq_getElem hk_gt, Option.some.injEq] at happ
      have hm1 := of_decide_eq_true (List.mem_filter.mp (List.getElem_mem hk_gt)).2
      rwa [happ]
    exact hr1_gt ((hab.getElem_lt _ hk₁ hk₂).le.trans hr2_le)
  refine ⟨hlen, fun j hu hl ↦ ?_⟩
  have hj₂ : j < r₂.length := by omega
  have hj₁ : j < r₁.length := hj₂.trans_le hab.length_le
  have he1 : (r₁.filter (· ≤ m))[j] = r₁[j] := by
    have happ := congrArg (fun l ↦ l[j]?) heq₁
    rw [List.getElem?_eq_getElem hj₁, List.getElem?_append_left hu,
      List.getElem?_eq_getElem hu, Option.some.injEq] at happ
    exact happ.symm
  have he2 : (r₂.filter (· ≤ m))[j] = r₂[j] := by
    have happ := congrArg (fun l ↦ l[j]?) heq₂
    rw [List.getElem?_eq_getElem hj₂, List.getElem?_append_left hl,
      List.getElem?_eq_getElem hl, Option.some.injEq] at happ
    exact happ.symm
  rw [he1, he2]
  exact hab.getElem_lt j hj₁ hj₂

private theorem isTableauRows_filter_le (m : ℕ+) {T : List (List ℕ+)} (hT : T.IsTableauRows) :
    ((T.map (List.filter (· ≤ m))).filter (· ≠ [])).IsTableauRows := by
  have hchain_map : (T.map (List.filter (· ≤ m))).IsChain List.IsRowAbove := by
    induction T with
    | nil => exact .nil
    | cons r₁ T' ih =>
      obtain ⟨_, hs₁, hab, hT'⟩ := List.isTableauRows_cons.mp hT
      rw [List.map_cons, List.isChain_cons]
      refine ⟨fun y hy ↦ ?_, ih hT'⟩
      cases T' with
      | nil => simp at hy
      | cons r₂ T'' =>
        obtain ⟨_, hs₂, _, _⟩ := List.isTableauRows_cons.mp hT'
        simp only [List.map_cons, List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        subst hy
        exact isRowAbove_filter_le m hs₁ hs₂ hab
  refine ⟨fun h ↦ by simp at h, fun row hrow ↦ ?_, hchain_map.sublist List.filter_sublist⟩
  obtain ⟨hmem, _⟩ := List.mem_filter.mp hrow
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hmem
  exact List.sortedLE_iff_pairwise.mpr ((List.sortedLE_iff_pairwise.mp (hT.sortedLE r hr)).filter _)

private theorem getD_filter_le_eq (m : ℕ+) {T : List (List ℕ+)} (hT : T.IsTableauRows) (i : ℕ) :
    ((T.map (List.filter (· ≤ m))).filter (· ≠ [])).getD i [] = (T.getD i []).filter (· ≤ m) := by
  let M := T.map (List.filter (· ≤ m))
  have hanti : Antitone fun k ↦ (M.getD k []).length := by
    refine antitone_nat_of_succ_le fun k ↦ ?_
    by_cases hk1 : k + 1 < T.length
    · have hk0 : k < T.length := Nat.lt_of_succ_lt hk1
      have hab :=
        (List.pairwise_iff_getElem.mp hT.isChain.pairwise) k (k + 1) hk0 hk1 (Nat.lt_succ_self k)
      have hab' := isRowAbove_filter_le m (hT.sortedLE _ (List.getElem_mem hk0))
        (hT.sortedLE _ (List.getElem_mem hk1)) hab
      rw [List.getD_eq_getElem M [] (by simp only [M, List.length_map]; exact hk1),
        List.getD_eq_getElem M [] (by simp only [M, List.length_map]; exact hk0)]
      simpa only [M, List.getElem_map] using hab'.length_le
    · have hle : M.length ≤ k + 1 := by simp only [M, List.length_map]; omega
      rw [List.getD_eq_default M [] hle]
      simp
  have hpref : ∀ L : List (List ℕ+),
      (∀ a b, a < b → (L.getD b []).length ≤ (L.getD a []).length) →
      ∀ j, (L.filter (· ≠ [])).getD j [] = L.getD j [] := by
    intro L hL j
    induction L generalizing j with
    | nil => simp
    | cons r L' ih =>
      by_cases hr : r = []
      · subst hr
        have hnil : ∀ u ∈ L', u = [] := by
          intro u hu
          obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hu
          have h0 := hL 0 (idx + 1) (Nat.zero_lt_succ idx)
          rw [List.getD_cons_zero, List.getD_cons_succ, List.getD_eq_getElem _ _ hidx] at h0
          exact List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h0)
        have hfilt_nil : ([] :: L').filter (· ≠ []) = [] :=
          List.filter_eq_nil_iff.mpr fun u hu hne ↦ by
            rcases List.mem_cons.mp hu with rfl | hu'
            · simp at hne
            · simp [hnil u hu'] at hne
        rw [hfilt_nil]
        cases j with
        | zero => simp
        | succ j' =>
          have h0 := hL 0 (j' + 1) (Nat.zero_lt_succ j')
          simp only [List.getD_cons_zero, List.getD_cons_succ, List.length_nil] at h0 ⊢
          exact (List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h0)).symm
      · simp only [List.filter_cons, ne_eq, hr, not_false_eq_true, decide_true]
        cases j with
        | zero => simp
        | succ j' =>
          simpa using ih (fun a b hab ↦ by simpa using hL (a + 1) (b + 1) (Nat.succ_lt_succ hab)) j'
  have hM : ∀ (S : List (List ℕ+)) (j : ℕ),
      (S.map (List.filter (· ≤ m))).getD j [] = (S.getD j []).filter (· ≤ m) := by
    intro S j
    induction S generalizing j with
    | nil => simp
    | cons s S' ihS =>
      cases j with
      | zero => simp
      | succ j' => simpa using ihS j'
  rw [← hM T i]
  exact hpref M (fun a b hab ↦ hanti hab.le) i

private theorem length_getD_evacuation_Tle_eq (m : ℕ+) {T : List (List ℕ+)} (hT : T.IsTableauRows)
    (i : ℕ) :
    ((evacuationTableau m ((T.map (List.filter (· ≤ m))).filter (· ≠ []))).getD i []).length =
      ((T.getD i []).filter (· ≤ m)).length := by
  let Tle := (T.map (List.filter (· ≤ m))).filter (· ≠ [])
  have hTle : Tle.IsTableauRows := isTableauRows_filter_le m hT
  have hTle_m : ∀ row ∈ Tle, ∀ x ∈ row, x ≤ m := fun row hrow x hx ↦ by
    obtain ⟨hmem, _⟩ := List.mem_filter.mp hrow
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hmem
    exact of_decide_eq_true (List.mem_filter.mp hx).2
  have hshape := map_length_evacuationTableau_eq hTle hTle_m
  have hev : ((evacuationTableau m Tle).getD i []).length = (Tle.getD i []).length := by
    by_cases hi : i < Tle.length
    · have hi' : i < (evacuationTableau m Tle).length := by
        have := congrArg List.length hshape; simp only [List.length_map] at this; omega
      rw [List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ hi]
      have hget := congrArg (fun l ↦ l[i]?) hshape
      rw [List.getElem?_eq_getElem (by simp only [List.length_map]; exact hi'),
        List.getElem?_eq_getElem (by simp only [List.length_map]; exact hi),
        List.getElem_map, List.getElem_map, Option.some.injEq] at hget
      exact hget
    · have hi' : (evacuationTableau m Tle).length ≤ i := by
        have := congrArg List.length hshape; simp only [List.length_map] at this; omega
      rw [List.getD_eq_default _ _ hi', List.getD_eq_default _ _ (Nat.not_lt.mp hi)]
  rw [hev, getD_filter_le_eq m hT i]

private theorem mem_evacuation_Tle_le (m : ℕ+) (T : List (List ℕ+)) {i : ℕ} {x : ℕ+}
    (hx : x ∈ (evacuationTableau m ((T.map (List.filter (· ≤ m))).filter (· ≠ []))).getD i []) :
    x ≤ m := by
  let Tle := (T.map (List.filter (· ≤ m))).filter (· ≠ [])
  have hx_rc : x ∈ reverseComplementWord m (rowReadingWord Tle) :=
    (flatten_insertionTableau_perm _).mem_iff.mp (List.mem_flatten_of_mem_getD hx)
  exact mem_reverseComplementWord_le (fun y hy ↦ by
    obtain ⟨row, hrow, hyr⟩ := mem_rowReadingWord_iff.mp hy
    obtain ⟨hmem, _⟩ := List.mem_filter.mp hrow
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hmem
    exact of_decide_eq_true (List.mem_filter.mp hyr).2) x hx_rc

private theorem getElem_zipRowsAppend (m : ℕ+) :
    ∀ (T E : List (List ℕ+)) (i : ℕ) (hi : i < (zipRowsAppend m T E).length),
      (zipRowsAppend m T E)[i] = E.getD i [] ++ (T.getD i []).filter (fun x ↦ ¬ x ≤ m)
  | [], _, _, hi => by simp [zipRowsAppend] at hi
  | row :: rows, [], 0, _ => by simp [zipRowsAppend]
  | row :: rows, [], i + 1, hi => by
    simp only [zipRowsAppend, List.length_cons] at hi
    simpa [zipRowsAppend] using getElem_zipRowsAppend m rows [] i (Nat.lt_of_succ_lt_succ hi)
  | row :: rows, erow :: erows, 0, _ => by simp [zipRowsAppend]
  | row :: rows, erow :: erows, i + 1, hi => by
    simp only [zipRowsAppend, List.length_cons] at hi
    simpa [zipRowsAppend] using getElem_zipRowsAppend m rows erows i (Nat.lt_of_succ_lt_succ hi)

/-- **Shape preservation of split $m$-evacuation**: if `T` is a semistandard tableau, then
`splitEvacuationTableau m T` has the exact same row-length shape as `T`. -/
theorem map_length_splitEvacuationTableau_eq {m : ℕ+} {T : List (List ℕ+)} (hT : T.IsTableauRows) :
    (splitEvacuationTableau m T).map List.length = T.map List.length := by
  let Tle := (T.map (List.filter (· ≤ m))).filter (· ≠ [])
  let E := evacuationTableau m Tle
  have hlen_eq : (splitEvacuationTableau m T).length = T.length := length_zipRowsAppend m T E
  refine List.ext_getElem (by simp [hlen_eq]) fun i hi₁ hi₂ ↦ ?_
  have hi_sp : i < (splitEvacuationTableau m T).length := by simpa using hi₁
  have hiT : i < T.length := by simpa using hi₂
  rw [List.getElem_map, List.getElem_map]
  have hrow := getElem_zipRowsAppend m T E i hi_sp
  change (splitEvacuationTableau m T)[i] = _ at hrow
  rw [hrow, List.length_append, length_getD_evacuation_Tle_eq m hT i]
  have hsplit := sortedLE_eq_filter_append_filter_not m (hT.sortedLE _ (List.getElem_mem hiT))
  have hlen := congrArg List.length hsplit
  simp only [List.length_append] at hlen
  rw [List.getD_eq_getElem _ _ hiT]
  exact hlen.symm

/-- **Semistandardness preservation of split $m$-evacuation**: if `T` is a semistandard tableau,
then `splitEvacuationTableau m T` also satisfies `List.IsTableauRows`. -/
theorem isTableauRows_splitEvacuationTableau {m : ℕ+} {T : List (List ℕ+)} (hT : T.IsTableauRows) :
    (splitEvacuationTableau m T).IsTableauRows := by
  let Tle := (T.map (List.filter (· ≤ m))).filter (· ≠ [])
  let E := evacuationTableau m Tle
  have hE : E.IsTableauRows := isTableauRows_evacuationTableau m Tle
  have hshape := map_length_splitEvacuationTableau_eq (m := m) hT
  have hlen_sp : (splitEvacuationTableau m T).length = T.length := length_zipRowsAppend m T E
  refine ⟨?_, ?_, ?_⟩
  · intro hnil
    have h0 : 0 ∈ (splitEvacuationTableau m T).map List.length :=
      List.mem_map.mpr ⟨[], hnil, rfl⟩
    rw [hshape, List.mem_map] at h0
    obtain ⟨r, hr, hr0⟩ := h0
    exact hT.nil_notMem (List.length_eq_zero_iff.mp hr0 ▸ hr)
  · intro row hrow
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hrow
    have hiT : i < T.length := hlen_sp ▸ hi
    have hget := getElem_zipRowsAppend m T E i hi
    change (splitEvacuationTableau m T)[i] = _ at hget
    rw [hget, List.getD_eq_getElem _ _ hiT]
    refine List.sortedLE_append.mpr ⟨?_, ?_, ?_⟩
    · by_cases hiE : i < E.length
      · rw [List.getD_eq_getElem _ _ hiE]; exact hE.sortedLE _ (List.getElem_mem hiE)
      · rw [List.getD_eq_default _ _ (Nat.not_lt.mp hiE)]; exact List.sortedLE_nil
    · exact List.sortedLE_iff_pairwise.mpr
        ((List.sortedLE_iff_pairwise.mp (hT.sortedLE _ (List.getElem_mem hiT))).filter _)
    · intro x hx y hy
      have hxm : x ≤ m := mem_evacuation_Tle_le m T hx
      have hym : ¬ y ≤ m := of_decide_eq_true (List.mem_filter.mp hy).2
      exact hxm.trans (le_of_not_ge hym)
  · refine List.isChain_iff_getElem.mpr fun i hi ↦ ?_
    have hi1T : i + 1 < T.length := hlen_sp ▸ hi
    have hi0T : i < T.length := Nat.lt_of_succ_lt hi1T
    have hget0 := getElem_zipRowsAppend m T E i (Nat.lt_of_succ_lt hi)
    have hget1 := getElem_zipRowsAppend m T E (i + 1) hi
    change (splitEvacuationTableau m T)[i] = _ at hget0
    change (splitEvacuationTableau m T)[i + 1] = _ at hget1
    rw [hget0, hget1, List.getD_eq_getElem _ _ hi0T, List.getD_eq_getElem _ _ hi1T]
    have hEl0 : (E.getD i []).length = (T[i].filter (· ≤ m)).length := by
      have h := length_getD_evacuation_Tle_eq m hT i
      rw [List.getD_eq_getElem _ _ hi0T] at h
      exact h
    have hEl1 : (E.getD (i + 1) []).length = (T[i + 1].filter (· ≤ m)).length := by
      have h := length_getD_evacuation_Tle_eq m hT (i + 1)
      rw [List.getD_eq_getElem _ _ hi1T] at h
      exact h
    have hsplit0 := sortedLE_eq_filter_append_filter_not m
      (hT.sortedLE _ (List.getElem_mem hi0T))
    have hsplit1 := sortedLE_eq_filter_append_filter_not m
      (hT.sortedLE _ (List.getElem_mem hi1T))
    have hlenT0 : T[i].length =
        (E.getD i []).length + (T[i].filter (fun x ↦ ¬ x ≤ m)).length := by
      have := congrArg List.length hsplit0
      simp only [List.length_append] at this
      rw [hEl0]; exact this
    have hlenT1 : T[i + 1].length =
        (E.getD (i + 1) []).length + (T[i + 1].filter (fun x ↦ ¬ x ≤ m)).length := by
      have := congrArg List.length hsplit1
      simp only [List.length_append] at this
      rw [hEl1]; exact this
    have hlen_le : (E.getD (i + 1) [] ++ T[i + 1].filter (fun x ↦ ¬ x ≤ m)).length ≤
        (E.getD i [] ++ T[i].filter (fun x ↦ ¬ x ≤ m)).length := by
      simp only [List.length_append]
      have hab_len := hT.length_getD_succ_le i
      rw [List.getD_eq_getElem _ _ hi0T, List.getD_eq_getElem _ _ hi1T] at hab_len
      omega
    refine ⟨hlen_le, fun j hu hl ↦ ?_⟩
    by_cases hj1 : j < (E.getD (i + 1) []).length
    · have hj0 : j < (E.getD i []).length := hj1.trans_le (hE.length_getD_succ_le i)
      rw [List.getElem_append_left hj0, List.getElem_append_left hj1]
      exact (hE.isRowAbove_getD i).getElem_lt j hj0 hj1
    · by_cases hj0 : j < (E.getD i []).length
      · have hup_le : (E.getD i [] ++ T[i].filter (fun x ↦ ¬ x ≤ m))[j] ≤ m := by
          rw [List.getElem_append_left hj0]
          exact mem_evacuation_Tle_le m T (List.getElem_mem hj0)
        have hlo_gt : ¬ (E.getD (i + 1) [] ++ T[i + 1].filter (fun x ↦ ¬ x ≤ m))[j] ≤ m := by
          rw [List.getElem_append_right (Nat.not_lt.mp hj1)]
          have hj1' : j - (E.getD (i + 1) []).length <
              (T[i + 1].filter (fun x ↦ ¬ x ≤ m)).length := by
            simp only [List.length_append] at hl; omega
          exact of_decide_eq_true (List.mem_filter.mp (List.getElem_mem hj1')).2
        exact lt_of_le_of_lt hup_le (lt_of_not_ge hlo_gt)
      · have hj0' : j - (E.getD i []).length < (T[i].filter (fun x ↦ ¬ x ≤ m)).length := by
          simp only [List.length_append] at hu; omega
        have hj1' : j - (E.getD (i + 1) []).length <
            (T[i + 1].filter (fun x ↦ ¬ x ≤ m)).length := by
          simp only [List.length_append] at hl; omega
        have hjT0 : j < T[i].length := by omega
        have hjT1 : j < T[i + 1].length := by omega
        have heq_up : (E.getD i [] ++ T[i].filter (fun x ↦ ¬ x ≤ m))[j] = T[i][j] := by
          rw [List.getElem_append_right (Nat.not_lt.mp hj0)]
          have happ := congrArg (fun l ↦ l[j]?) hsplit0
          rw [List.getElem?_eq_getElem hjT0,
            List.getElem?_append_right (by rw [← hEl0]; exact Nat.not_lt.mp hj0),
            List.getElem?_eq_getElem (by rw [← hEl0]; exact hj0'), Option.some.injEq] at happ
          simp only [hEl0, happ]
        have heq_lo : (E.getD (i + 1) [] ++ T[i + 1].filter (fun x ↦ ¬ x ≤ m))[j] =
            T[i + 1][j] := by
          rw [List.getElem_append_right (Nat.not_lt.mp hj1)]
          have happ := congrArg (fun l ↦ l[j]?) hsplit1
          rw [List.getElem?_eq_getElem hjT1,
            List.getElem?_append_right (by rw [← hEl1]; exact Nat.not_lt.mp hj1),
            List.getElem?_eq_getElem (by rw [← hEl1]; exact hj1'), Option.some.injEq] at happ
          simp only [hEl1, happ]
        rw [heq_up, heq_lo]
        have hab := (hT.isRowAbove_getD i).getElem_lt j
          (by rw [List.getD_eq_getElem _ _ hi0T]; exact hjT0)
          (by rw [List.getD_eq_getElem _ _ hi1T]; exact hjT1)
        simpa only [List.getD_eq_getElem _ _ hi0T, List.getD_eq_getElem _ _ hi1T] using hab

/-- **Conjecture 6.5**: if every entry of `u` is at most `m`, then the set of
insertion tableaux of words centralizing `splitReverseComplementWord m u` equals the image under
`splitEvacuationTableau m` of the set of insertion tableaux of words centralizing `u`. -/
@[expose] def ConjectureReverseComplementCentralizer : Prop :=
  ∀ (u : List ℕ+) (m : ℕ+), (∀ x ∈ u, x ≤ m) →
    insertionTableau '' centralizer (splitReverseComplementWord m u) =
      splitEvacuationTableau m '' (insertionTableau '' centralizer u)

/-- Unfolds `ConjectureReverseComplementCentralizer`. -/
theorem conjectureReverseComplementCentralizer_def :
    ConjectureReverseComplementCentralizer ↔
      ∀ (u : List ℕ+) (m : ℕ+), (∀ x ∈ u, x ≤ m) →
        insertionTableau '' centralizer (splitReverseComplementWord m u) =
          splitEvacuationTableau m '' (insertionTableau '' centralizer u) :=
  Iff.rfl

/-- Equivalence unfolding `ConjectureReverseComplementCentralizer`. -/
theorem conjectureReverseComplementCentralizer_iff :
    ConjectureReverseComplementCentralizer ↔
      ∀ (u : List ℕ+) (m : ℕ+), (∀ x ∈ u, x ≤ m) →
        insertionTableau '' centralizer (splitReverseComplementWord m u) =
          splitEvacuationTableau m '' (insertionTableau '' centralizer u) :=
  Iff.rfl

end SplitEvacuationAndConjecture

/-! ### 6. Concrete Witnesses -/

section Witnesses

/-- Paper example (Section 6, line 1300): $\mathrm{RC}_4(31122) = 33442$. -/
theorem reverseComplementWord_three_one_one_two_two :
    reverseComplementWord (4 : ℕ+) [3, 1, 1, 2, 2] = [3, 3, 4, 4, 2] := by
  decide

/-- Concrete witness for **Lemma**: on $T = [[1, 2], [3]]$ with $m = 3$,
$3$-evacuation produces $\epsilon_3(T) = [[1, 3], [2]]$ of the same shape $[2, 1]$. -/
theorem evacuationTableau_shape_witness :
    (evacuationTableau (3 : ℕ+) [[(1 : ℕ+), 2], [3]]).map List.length = [2, 1] ∧
      evacuationTableau (3 : ℕ+) [[(1 : ℕ+), 2], [3]] = [[(1 : ℕ+), 3], [2]] := by
  have hT : ([[(1 : ℕ+), 2], [3]] : List (List ℕ+)).IsTableauRows := by
    refine List.isTableauRows_cons.mpr ⟨by simp, by decide, ?_,
      List.isTableauRows_cons.mpr ⟨by simp, by decide, by simp, List.isTableauRows_nil⟩⟩
    rw [List.headD_cons]
    refine ⟨by decide, fun j _ hl ↦ ?_⟩
    rcases j with _ | j
    · simp only [List.getElem_cons_zero]; decide
    · simp at hl
  have hshape : (evacuationTableau (3 : ℕ+) [[(1 : ℕ+), 2], [3]]).map List.length = [2, 1] := by
    rw [map_length_evacuationTableau_eq hT (by decide)]
    rfl
  have hrc : reverseComplementWord (3 : ℕ+) (rowReadingWord [[(1 : ℕ+), 2], [3]]) = [2, 3, 1] := by
    decide
  have h12 : (1 : ℕ+) < 2 := by decide
  have h23 : (2 : ℕ+) < 3 := by decide
  have hevac : evacuationTableau (3 : ℕ+) [[(1 : ℕ+), 2], [3]] = [[(1 : ℕ+), 3], [2]] := by
    rw [evacuationTableau_def, hrc,
      show ([2, 3, 1] : List ℕ+) = ([2] ++ [3]) ++ [1] from rfl,
      insertionTableau_append_singleton, insertionTableau_append_singleton,
      insertionTableau_singleton,
      rowInsert_cons_of_eq_none [] (by simp [h23.le]),
      rowBump_cons_of_le [] h23.le, rowBump_nil,
      rowInsert_cons_of_eq_some [] (by rw [rowBump_cons_of_lt [3] h12]),
      rowBump_cons_of_lt [3] h12, rowInsert_nil]
  exact ⟨hshape, hevac⟩

/-- Concrete witness for split $2$-evacuation on $T = [[1, 2, 3], [2, 4]]$, verifying shape
preservation $[3, 2]$ and `List.IsTableauRows`. -/
theorem splitEvacuationTableau_witness :
    (splitEvacuationTableau (2 : ℕ+) [[(1 : ℕ+), 2, 3], [2, 4]]).map List.length = [3, 2] ∧
      (splitEvacuationTableau (2 : ℕ+) [[(1 : ℕ+), 2, 3], [2, 4]]).IsTableauRows := by
  have hT : ([[(1 : ℕ+), 2, 3], [2, 4]] : List (List ℕ+)).IsTableauRows := by
    refine List.isTableauRows_cons.mpr ⟨by simp, by decide, ?_,
      List.isTableauRows_cons.mpr ⟨by simp, by decide, by simp, List.isTableauRows_nil⟩⟩
    rw [List.headD_cons]
    refine ⟨by decide, fun j _ hl ↦ ?_⟩
    rcases j with _ | _ | j
    · simp only [List.getElem_cons_zero]; decide
    · simp only [List.getElem_cons_succ, List.getElem_cons_zero]; decide
    · simp at hl
  exact ⟨by rw [map_length_splitEvacuationTableau_eq hT]; rfl,
    isTableauRows_splitEvacuationTableau hT⟩

end Witnesses

end Papers.arxiv_2410_20460
