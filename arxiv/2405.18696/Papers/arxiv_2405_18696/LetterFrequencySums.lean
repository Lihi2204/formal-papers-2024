module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuo Li, "Letter frequency vs factor
   frequency in pure morphic words", arXiv:2405.18696, https://arxiv.org/abs/2405.18696, DOI:
   https://doi.org/10.1016/j.aam.2024.102834. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.FactorFrequency

import Mathlib.Data.Fintype.Card

/-!
# Bounded/Unbounded Letter Frequency Sums and Approximating Factor Frequencies

This module extracts the letter-frequency partition sums and approximating factor frequencies from
Section 3 of Shuo Li, *Letter frequency vs factor frequency in pure morphic words*
(`factorfrequency.tex`, `arXiv:2405.18696`), built directly on
`InfiniteWord.asymptoticFreq` from `PaperLib.Combinatorics.Words.FactorFrequency`.

## Main declarations

* `Papers.arxiv_2405_18696.boundedLetterFreqSum`,
  `Papers.arxiv_2405_18696.unboundedLetterFreqSum`: sums
  $\alpha = \sum_{a \in A_B(\varphi)} \alpha_a$ and $\sum_{a \in A_U(\varphi)} \alpha_a$ over
  bounded and unbounded letters, with `_def`, `_eq_sum`, `_nonneg`, `_le_one`,
  `sum_asymptoticFreq_letters_eq_one`, `boundedLetterFreqSum_add_unbounded_eq_one`,
  `boundedLetterFreqSum_lt_one_of_unboundedFreq_pos`, `unboundedLetterFreqSum_eq_zero_iff`,
  `boundedLetterFreqSum_eq_one_iff`, and `unboundedLetterFreqSum_id`.
* `Papers.arxiv_2405_18696.sum_filter_bounded_add_unbounded`: finite-sum partition over
  `FreeMonoid.IsUnboundedLetter` and `FreeMonoid.IsBoundedLetter`.
* `Papers.arxiv_2405_18696.approxFactorFreqDenom`: the denominator
  $\sum_{a \in A_U(\varphi)} |\varphi^M(a)| \alpha_a$, with positivity when
  `0 < unboundedLetterFreqSum φ w` and vanishing when all unbounded letters have frequency `0`.
* `Papers.arxiv_2405_18696.approxFactorFreq`: the $M$-th approximating factor frequency
  $C_{v, M} = (\sum_{a \in A_U(\varphi)} |\varphi^M(a)|_v \alpha_a) /
  (\sum_{a \in A_U(\varphi)} |\varphi^M(a)| \alpha_a)$, with `_def`, `_eq_div`, `_id`, `_nil`,
  `_nonneg`, `_le_one`, `_lt_one`, and `_eq_zero_of_unboundedFreq_zero`.

## Source correspondence

Formalizes the letter-frequency sums and $C_{v, M}$ definitions from Section 3 of
`factorfrequency.tex`:
* Bounded/unbounded frequency sum $\alpha = \sum_{a \in A_B} \alpha_a$ and
  $\sum_{a \in A} \alpha_a = 1$: `boundedLetterFreqSum`, `unboundedLetterFreqSum`,
  `sum_asymptoticFreq_letters_eq_one`, `boundedLetterFreqSum_add_unbounded_eq_one`.
* Approximant $C_{v, M}$ and its denominator: `approxFactorFreqDenom`,
  `approxFactorFreq`, `approxFactorFreqDenom_pos`, `approxFactorFreq_nonneg`,
  `approxFactorFreq_le_one`, and `approxFactorFreq_lt_one`.

## Formalization Notes

* When every unbounded letter has frequency `0` ($\alpha = 1$), `approxFactorFreqDenom φ w M`
  and `approxFactorFreq φ w v M` vanish identically
  (`approxFactorFreqDenom_eq_zero_of_unboundedFreq_zero`,
  `approxFactorFreq_eq_zero_of_unboundedFreq_zero`), reflecting the missing hypothesis $\alpha < 1$
  in the Section 3 Corollary of `factorfrequency.tex`.
* Strict inequality `approxFactorFreq φ w v M < 1` holds for `2 ≤ v.length`
  (`approxFactorFreq_lt_one`), whereas equality `approxFactorFreq φ w v M = 1` can occur for
  `v = []` (`approxFactorFreq_nil`) or length-1 factors.
-/

public section

namespace Papers.arxiv_2405_18696

open Filter InfiniteWord

/-! ### 1. List and Finset Partition Helpers -/

section Helpers

/-- Sum of `f` over a list equals the weighted sum of letter counts over a finite alphabet. -/
theorem sum_map_eq_sum_count {A : Type*} [Fintype A] [DecidableEq A]
    (f : A → ℕ) (u : List A) :
    (u.map f).sum = ∑ a : A, f a * u.count a := by
  induction u with
  | nil => simp
  | cons b u ih =>
    rw [List.map_cons, List.sum_cons, ih]
    simp only [List.count_cons, mul_add, Finset.sum_add_distrib]
    have hsingle : (∑ a : A, f a * (if b == a then 1 else 0)) = f b := by
      have hrw : (∑ a : A, f a * (if b == a then 1 else 0)) =
          ∑ a : A, if a = b then f a else 0 :=
        Finset.sum_congr rfl fun a _ ↦ by
          by_cases hab : a = b <;> simp [hab, Ne.symm]
      rw [hrw, Finset.sum_ite_eq']
      simp
    omega

private lemma sum_count_eq_length {A : Type*} [Fintype A] [DecidableEq A] (u : List A) :
    ∑ a : A, u.count a = u.length := by
  have h1 : (u.map fun _ : A ↦ 1).sum = u.length := by
    induction u with
    | nil => rfl
    | cons _ u ih => rw [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.add_comm]
  simpa [h1] using (sum_map_eq_sum_count (fun _ ↦ 1) u).symm

private lemma filter_unbounded_id_eq_empty {A : Type*} [Fintype A]
    [DecidablePred (fun a : A ↦ FreeMonoid.IsUnboundedLetter (MonoidHom.id (FreeMonoid A)) a)] :
    Finset.univ.filter
      (fun a : A ↦ FreeMonoid.IsUnboundedLetter (MonoidHom.id (FreeMonoid A)) a) = ∅ := by
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
  rw [FreeMonoid.isUnboundedLetter_iff]
  push Not
  exact ⟨1, fun k ↦ by simp⟩

private lemma wordOccurrenceCount_lt_length {A : Type*} [DecidableEq A] {v u : List A}
    (hv : 2 ≤ v.length) (hu : 1 ≤ u.length) : wordOccurrenceCount v u < u.length := by
  rw [wordOccurrenceCount_def]
  have hsub : (Finset.range u.length).filter
      (fun i ↦ i + v.length ≤ u.length ∧ (u.drop i).take v.length = v) ⊆
      Finset.range (u.length - 1) := fun i hi ↦ by
    obtain ⟨_, him, _⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_range.mpr (by omega)
  exact (Finset.card_le_card hsub).trans_lt (by rw [Finset.card_range]; omega)

end Helpers

/-! ### 2. Bounded and Unbounded Letter Frequency Sums -/

section BoundedUnboundedSums

/-- Sum of asymptotic frequencies of bounded letters for an endomorphism `φ` on `FreeMonoid A`
over a finite alphabet `A`. -/
noncomputable def boundedLetterFreqSum {A : Type*} [Finite A]
    (φ : FreeMonoid A →* FreeMonoid A) (w : ℕ → A) : ℝ := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  exact ∑ a ∈ Finset.univ.filter (fun a ↦ FreeMonoid.IsBoundedLetter φ a),
    asymptoticFreq w [a]

/-- Definitional expansion of `boundedLetterFreqSum`. -/
theorem boundedLetterFreqSum_def {A : Type*} [Finite A]
    (φ : FreeMonoid A →* FreeMonoid A) (w : ℕ → A) :
    boundedLetterFreqSum φ w = (by
      classical
      let _ : Fintype A := Fintype.ofFinite A
      exact ∑ a ∈ Finset.univ.filter (fun a ↦ FreeMonoid.IsBoundedLetter φ a),
        asymptoticFreq w [a]) := (rfl)

/-- Characterization of `boundedLetterFreqSum` using supplied `Fintype` and `DecidablePred`
instances. -/
theorem boundedLetterFreqSum_eq_sum {A : Type*} [Fintype A]
    (φ : FreeMonoid A →* FreeMonoid A)
    [DecidablePred (fun a : A ↦ FreeMonoid.IsBoundedLetter φ a)] (w : ℕ → A) :
    boundedLetterFreqSum φ w =
      ∑ a ∈ Finset.univ.filter (fun a ↦ FreeMonoid.IsBoundedLetter φ a),
        asymptoticFreq w [a] := by
  rw [boundedLetterFreqSum_def]
  dsimp only
  exact Finset.sum_congr (by ext a; simp) fun _ _ ↦ rfl

/-- Sum of asymptotic frequencies of unbounded letters for an endomorphism `φ` on `FreeMonoid A`
over a finite alphabet `A`. -/
noncomputable def unboundedLetterFreqSum {A : Type*} [Finite A]
    (φ : FreeMonoid A →* FreeMonoid A) (w : ℕ → A) : ℝ := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  exact ∑ a ∈ Finset.univ.filter (fun a ↦ FreeMonoid.IsUnboundedLetter φ a),
    asymptoticFreq w [a]

/-- Definitional expansion of `unboundedLetterFreqSum`. -/
theorem unboundedLetterFreqSum_def {A : Type*} [Finite A]
    (φ : FreeMonoid A →* FreeMonoid A) (w : ℕ → A) :
    unboundedLetterFreqSum φ w = (by
      classical
      let _ : Fintype A := Fintype.ofFinite A
      exact ∑ a ∈ Finset.univ.filter (fun a ↦ FreeMonoid.IsUnboundedLetter φ a),
        asymptoticFreq w [a]) := (rfl)

/-- Characterization of `unboundedLetterFreqSum` using supplied `Fintype` and `DecidablePred`
instances. -/
theorem unboundedLetterFreqSum_eq_sum {A : Type*} [Fintype A]
    (φ : FreeMonoid A →* FreeMonoid A)
    [DecidablePred (fun a : A ↦ FreeMonoid.IsUnboundedLetter φ a)] (w : ℕ → A) :
    unboundedLetterFreqSum φ w =
      ∑ a ∈ Finset.univ.filter (fun a ↦ FreeMonoid.IsUnboundedLetter φ a),
        asymptoticFreq w [a] := by
  rw [unboundedLetterFreqSum_def]
  dsimp only
  exact Finset.sum_congr (by ext a; simp) fun _ _ ↦ rfl

/-- For the identity morphism on `FreeMonoid A`, no letter is unbounded, so
`unboundedLetterFreqSum` vanishes. -/
@[simp, grind =]
theorem unboundedLetterFreqSum_id {A : Type*} [Finite A] (w : ℕ → A) :
    unboundedLetterFreqSum (MonoidHom.id (FreeMonoid A)) w = 0 := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  rw [unboundedLetterFreqSum_eq_sum, filter_unbounded_id_eq_empty, Finset.sum_empty]

/-- Partition of a sum over a finite alphabet `A` into sums over the unbounded and bounded letters
of an endomorphism `φ`. -/
theorem sum_filter_bounded_add_unbounded {A : Type*} [Fintype A]
    (φ : FreeMonoid A →* FreeMonoid A)
    [DecidablePred (fun a : A ↦ FreeMonoid.IsBoundedLetter φ a)]
    [DecidablePred (fun a : A ↦ FreeMonoid.IsUnboundedLetter φ a)]
    {M : Type*} [AddCommMonoid M] (f : A → M) :
    (∑ a ∈ Finset.univ.filter (fun a ↦ FreeMonoid.IsUnboundedLetter φ a), f a) +
      (∑ a ∈ Finset.univ.filter (fun a ↦ FreeMonoid.IsBoundedLetter φ a), f a) =
      ∑ a : A, f a := by
  have hU :
      (∑ a ∈ Finset.univ.filter (fun a ↦ FreeMonoid.IsUnboundedLetter φ a), f a) =
        ∑ a ∈ Finset.univ.filter (fun a ↦ ¬ FreeMonoid.IsBoundedLetter φ a), f a :=
    Finset.sum_congr
      (by ext a; rw [Finset.mem_filter, Finset.mem_filter, FreeMonoid.isUnboundedLetter_def])
      fun _ _ ↦ rfl
  rw [hU, add_comm]
  exact Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun a : A ↦ FreeMonoid.IsBoundedLetter φ a) f

/-- If every letter has a factor frequency in `w`, then the sum of `asymptoticFreq w [a]` over
all letters `a : A` equals `1`. -/
theorem sum_asymptoticFreq_letters_eq_one {A : Type*} [Fintype A] {w : ℕ → A}
    (hlet : ∀ a : A, ∃ r : ℝ, HasFactorFrequency w [a] r) :
    ∑ a : A, asymptoticFreq w [a] = 1 := by
  classical
  have hterm : ∀ a : A, Tendsto (fun n : ℕ ↦ windowFrequency [a] w n)
      atTop (nhds (asymptoticFreq w [a])) :=
    fun a ↦ hasFactorFrequency_iff.mp (hasFactorFrequency_asymptoticFreq (hlet a))
  have hsum : Tendsto (fun n : ℕ ↦ ∑ a : A, windowFrequency [a] w n)
      atTop (nhds (∑ a : A, asymptoticFreq w [a])) :=
    tendsto_finsetSum Finset.univ fun a _ ↦ hterm a
  have hconst : Tendsto (fun n : ℕ ↦ ∑ a : A, windowFrequency [a] w n) atTop (nhds 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hcount : ∑ a : A, windowOccCount [a] w n = n := by
      simp_rw [windowOccCount_singleton, wordOccurrenceCount_singleton, sum_count_eq_length,
        length_infSlice]
    simp_rw [windowFrequency_def]
    rw [← Finset.sum_div, ← Nat.cast_sum, hcount, div_self (Nat.cast_ne_zero.mpr (by omega))]
  exact tendsto_nhds_unique hsum hconst

/-- If every letter has a factor frequency in `w`, then `0 ≤ boundedLetterFreqSum φ w`. -/
theorem boundedLetterFreqSum_nonneg {A : Type*} [Finite A] {φ : FreeMonoid A →* FreeMonoid A}
    {w : ℕ → A} (hlet : ∀ a : A, ∃ r : ℝ, HasFactorFrequency w [a] r) :
    0 ≤ boundedLetterFreqSum φ w := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  rw [boundedLetterFreqSum_eq_sum]
  exact Finset.sum_nonneg fun a _ ↦
    asymptoticFreq_nonneg_of_hasFactorFrequency (hasFactorFrequency_asymptoticFreq (hlet a))

/-- If every letter has a factor frequency in `w`, then `0 ≤ unboundedLetterFreqSum φ w`. -/
theorem unboundedLetterFreqSum_nonneg {A : Type*} [Finite A] {φ : FreeMonoid A →* FreeMonoid A}
    {w : ℕ → A} (hlet : ∀ a : A, ∃ r : ℝ, HasFactorFrequency w [a] r) :
    0 ≤ unboundedLetterFreqSum φ w := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  rw [unboundedLetterFreqSum_eq_sum]
  exact Finset.sum_nonneg fun a _ ↦
    asymptoticFreq_nonneg_of_hasFactorFrequency (hasFactorFrequency_asymptoticFreq (hlet a))

/-- If every letter has a factor frequency in `w`, then the bounded and unbounded letter frequency
sums add to `1`. -/
theorem boundedLetterFreqSum_add_unbounded_eq_one {A : Type*} [Finite A]
    {φ : FreeMonoid A →* FreeMonoid A} {w : ℕ → A}
    (hlet : ∀ a : A, ∃ r : ℝ, HasFactorFrequency w [a] r) :
    boundedLetterFreqSum φ w + unboundedLetterFreqSum φ w = 1 := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  rw [boundedLetterFreqSum_eq_sum, unboundedLetterFreqSum_eq_sum, add_comm,
    sum_filter_bounded_add_unbounded]
  exact sum_asymptoticFreq_letters_eq_one hlet

/-- If every letter has a factor frequency in `w`, then `boundedLetterFreqSum φ w ≤ 1`. -/
theorem boundedLetterFreqSum_le_one {A : Type*} [Finite A] {φ : FreeMonoid A →* FreeMonoid A}
    {w : ℕ → A} (hlet : ∀ a : A, ∃ r : ℝ, HasFactorFrequency w [a] r) :
    boundedLetterFreqSum φ w ≤ 1 := by
  linarith [boundedLetterFreqSum_add_unbounded_eq_one (φ := φ) hlet,
    unboundedLetterFreqSum_nonneg (φ := φ) hlet]

/-- If every letter has a factor frequency in `w`, then `unboundedLetterFreqSum φ w ≤ 1`. -/
theorem unboundedLetterFreqSum_le_one {A : Type*} [Finite A] {φ : FreeMonoid A →* FreeMonoid A}
    {w : ℕ → A} (hlet : ∀ a : A, ∃ r : ℝ, HasFactorFrequency w [a] r) :
    unboundedLetterFreqSum φ w ≤ 1 := by
  linarith [boundedLetterFreqSum_add_unbounded_eq_one (φ := φ) hlet,
    boundedLetterFreqSum_nonneg (φ := φ) hlet]

/-- When `0 < unboundedLetterFreqSum φ w`, the bounded letter frequency sum is strictly less than
`1`. -/
theorem boundedLetterFreqSum_lt_one_of_unboundedFreq_pos {A : Type*} [Finite A]
    {φ : FreeMonoid A →* FreeMonoid A} {w : ℕ → A}
    (hlet : ∀ a : A, ∃ r : ℝ, HasFactorFrequency w [a] r)
    (hunb : 0 < unboundedLetterFreqSum φ w) : boundedLetterFreqSum φ w < 1 := by
  linarith [boundedLetterFreqSum_add_unbounded_eq_one (φ := φ) hlet]

/-- Over a finite alphabet `A` where every letter has a factor frequency in `w`, the unbounded
letter frequency sum vanishes iff every unbounded letter under `φ` has factor frequency `0`. -/
theorem unboundedLetterFreqSum_eq_zero_iff {A : Type*} [Finite A]
    {φ : FreeMonoid A →* FreeMonoid A} {w : ℕ → A}
    (hlet : ∀ a : A, ∃ r : ℝ, HasFactorFrequency w [a] r) :
    unboundedLetterFreqSum φ w = 0 ↔
      ∀ a : A, FreeMonoid.IsUnboundedLetter φ a → HasFactorFrequency w [a] 0 := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  rw [unboundedLetterFreqSum_eq_sum]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
    asymptoticFreq_nonneg_of_hasFactorFrequency (hasFactorFrequency_asymptoticFreq (hlet a))]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun h a ha ↦ ?_, fun h a ha ↦ ?_⟩
  · simpa only [h a ha] using hasFactorFrequency_asymptoticFreq (hlet a)
  · exact asymptoticFreq_eq_of_hasFactorFrequency (h a ha)

/-- Over a finite alphabet `A` where every letter has a factor frequency in `w`, the bounded
letter frequency sum equals `1` iff every unbounded letter under `φ` has factor frequency `0`. -/
theorem boundedLetterFreqSum_eq_one_iff {A : Type*} [Finite A]
    {φ : FreeMonoid A →* FreeMonoid A} {w : ℕ → A}
    (hlet : ∀ a : A, ∃ r : ℝ, HasFactorFrequency w [a] r) :
    boundedLetterFreqSum φ w = 1 ↔
      ∀ a : A, FreeMonoid.IsUnboundedLetter φ a → HasFactorFrequency w [a] 0 := by
  rw [← unboundedLetterFreqSum_eq_zero_iff hlet]
  have hsum := boundedLetterFreqSum_add_unbounded_eq_one (φ := φ) hlet
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

end BoundedUnboundedSums

/-! ### 3. Approximating Factor Frequencies and Denominator Bounds -/

section ApproximatingFrequency

/-- Every iterate of a non-erasing morphism on a single letter has real length at least `1`. -/
theorem one_le_iterate_length_real {A : Type*} {φ : FreeMonoid A →* FreeMonoid A}
    (hφ : FreeMonoid.IsNonErasing φ) (M : ℕ) (a : A) :
    (1 : ℝ) ≤ ((φ^[M] (FreeMonoid.of a)).toList.length : ℝ) := by
  have hpos : 0 < (FreeMonoid.iterHom φ M (FreeMonoid.of a)).toList.length :=
    FreeMonoid.isNonErasing_iff_length_pos.mp (hφ.iterate M) a
  rw [FreeMonoid.iterHom_apply] at hpos
  exact (Nat.one_le_cast (α := ℝ)).mpr hpos

/-- Denominator `∑ a ∈ A_U(φ), |(φ^[M] (FreeMonoid.of a)).toList| * asymptoticFreq w [a]` of
the `M`-th approximating factor frequency. -/
noncomputable def approxFactorFreqDenom {A : Type*} [Finite A]
    (φ : FreeMonoid A →* FreeMonoid A) (w : ℕ → A) (M : ℕ) : ℝ := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  exact ∑ a ∈ Finset.univ.filter (fun a ↦ FreeMonoid.IsUnboundedLetter φ a),
    ((φ^[M] (FreeMonoid.of a)).toList.length : ℝ) * asymptoticFreq w [a]

/-- Definitional expansion of `approxFactorFreqDenom`. -/
theorem approxFactorFreqDenom_def {A : Type*} [Finite A]
    (φ : FreeMonoid A →* FreeMonoid A) (w : ℕ → A) (M : ℕ) :
    approxFactorFreqDenom φ w M = (by
      classical
      let _ : Fintype A := Fintype.ofFinite A
      exact ∑ a ∈ Finset.univ.filter (fun a ↦ FreeMonoid.IsUnboundedLetter φ a),
        ((φ^[M] (FreeMonoid.of a)).toList.length : ℝ) * asymptoticFreq w [a]) := (rfl)

/-- Characterization of `approxFactorFreqDenom` using supplied `Fintype` and `DecidablePred`
instances. -/
theorem approxFactorFreqDenom_eq_sum {A : Type*} [Fintype A]
    (φ : FreeMonoid A →* FreeMonoid A)
    [DecidablePred (fun a : A ↦ FreeMonoid.IsUnboundedLetter φ a)] (w : ℕ → A) (M : ℕ) :
    approxFactorFreqDenom φ w M =
      ∑ a ∈ Finset.univ.filter (fun a ↦ FreeMonoid.IsUnboundedLetter φ a),
        ((φ^[M] (FreeMonoid.of a)).toList.length : ℝ) * asymptoticFreq w [a] := by
  rw [approxFactorFreqDenom_def]
  dsimp only
  exact Finset.sum_congr (by ext a; simp) fun _ _ ↦ rfl

/-- When `φ` is non-erasing, every letter has a factor frequency in `w`, and
`0 < unboundedLetterFreqSum φ w`, the denominator `approxFactorFreqDenom φ w M` is positive. -/
theorem approxFactorFreqDenom_pos {A : Type*} [Finite A] {φ : FreeMonoid A →* FreeMonoid A}
    {w : ℕ → A} (hφ : FreeMonoid.IsNonErasing φ)
    (hlet : ∀ a : A, ∃ r : ℝ, HasFactorFrequency w [a] r)
    (hunb : 0 < unboundedLetterFreqSum φ w) (M : ℕ) :
    0 < approxFactorFreqDenom φ w M := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  rw [approxFactorFreqDenom_eq_sum]
  refine hunb.trans_le ?_
  rw [unboundedLetterFreqSum_eq_sum]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  have hα : 0 ≤ asymptoticFreq w [a] :=
    asymptoticFreq_nonneg_of_hasFactorFrequency (hasFactorFrequency_asymptoticFreq (hlet a))
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (one_le_iterate_length_real hφ M a) hα

/-- If every unbounded letter under `φ` has factor frequency `0` in `w`, then
`approxFactorFreqDenom φ w M = 0` for every `M : ℕ`. -/
theorem approxFactorFreqDenom_eq_zero_of_unboundedFreq_zero {A : Type*} [Finite A]
    {φ : FreeMonoid A →* FreeMonoid A} {w : ℕ → A}
    (hunb : ∀ a : A, FreeMonoid.IsUnboundedLetter φ a → HasFactorFrequency w [a] 0)
    (M : ℕ) : approxFactorFreqDenom φ w M = 0 := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  rw [approxFactorFreqDenom_eq_sum]
  refine Finset.sum_eq_zero fun a ha ↦ ?_
  rw [asymptoticFreq_eq_of_hasFactorFrequency (hunb a (Finset.mem_filter.mp ha).2), mul_zero]

/-- The `M`-th approximating factor frequency of `v` in `w` with respect to `φ`, defined as the
weighted occurrence sum over unbounded letters divided by `approxFactorFreqDenom φ w M`. -/
noncomputable def approxFactorFreq {A : Type*} [Finite A]
    (φ : FreeMonoid A →* FreeMonoid A) (w : ℕ → A) (v : List A) (M : ℕ) : ℝ := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  exact (∑ a ∈ Finset.univ.filter (fun a ↦ FreeMonoid.IsUnboundedLetter φ a),
      (wordOccurrenceCount v (φ^[M] (FreeMonoid.of a)).toList : ℝ) * asymptoticFreq w [a]) /
    approxFactorFreqDenom φ w M

/-- Definitional expansion of `approxFactorFreq`. -/
theorem approxFactorFreq_def {A : Type*} [Finite A]
    (φ : FreeMonoid A →* FreeMonoid A) (w : ℕ → A) (v : List A) (M : ℕ) :
    approxFactorFreq φ w v M = (by
      classical
      let _ : Fintype A := Fintype.ofFinite A
      exact (∑ a ∈ Finset.univ.filter (fun a ↦ FreeMonoid.IsUnboundedLetter φ a),
          (wordOccurrenceCount v (φ^[M] (FreeMonoid.of a)).toList : ℝ) *
            asymptoticFreq w [a]) /
        approxFactorFreqDenom φ w M) := (rfl)

/-- Characterization of `approxFactorFreq` as a ratio of explicit finite sums using supplied
`Fintype`, `DecidableEq`, and `DecidablePred` instances. -/
theorem approxFactorFreq_eq_div {A : Type*} [Fintype A] [DecidableEq A]
    (φ : FreeMonoid A →* FreeMonoid A)
    [DecidablePred (fun a : A ↦ FreeMonoid.IsUnboundedLetter φ a)] (w : ℕ → A)
    (v : List A) (M : ℕ) :
    approxFactorFreq φ w v M =
      (∑ a ∈ Finset.univ.filter (fun a ↦ FreeMonoid.IsUnboundedLetter φ a),
          (wordOccurrenceCount v (φ^[M] (FreeMonoid.of a)).toList : ℝ) *
            asymptoticFreq w [a]) /
        (∑ a ∈ Finset.univ.filter (fun a ↦ FreeMonoid.IsUnboundedLetter φ a),
          ((φ^[M] (FreeMonoid.of a)).toList.length : ℝ) * asymptoticFreq w [a]) := by
  rw [approxFactorFreq_def, approxFactorFreqDenom_eq_sum]
  dsimp only
  congr 1
  exact Finset.sum_congr (by ext a; simp) fun a _ ↦ by congr 2; convert rfl

/-- For the identity morphism on `FreeMonoid A`, `approxFactorFreq` is `0`. -/
@[simp, grind =]
theorem approxFactorFreq_id {A : Type*} [Finite A] (w : ℕ → A) (v : List A) (M : ℕ) :
    approxFactorFreq (MonoidHom.id (FreeMonoid A)) w v M = 0 := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  rw [approxFactorFreq_eq_div, filter_unbounded_id_eq_empty, Finset.sum_empty, zero_div]

/-- For the empty word `[]`, `approxFactorFreq φ w [] M = 1` whenever `φ` is non-erasing, all
letter frequencies exist, and `0 < unboundedLetterFreqSum φ w`. -/
theorem approxFactorFreq_nil {A : Type*} [Finite A] {φ : FreeMonoid A →* FreeMonoid A}
    {w : ℕ → A} (hφ : FreeMonoid.IsNonErasing φ)
    (hlet : ∀ a : A, ∃ r : ℝ, HasFactorFrequency w [a] r)
    (hunb : 0 < unboundedLetterFreqSum φ w) (M : ℕ) : approxFactorFreq φ w [] M = 1 := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  rw [approxFactorFreq_eq_div]
  simp only [wordOccurrenceCount_nil]
  rw [← approxFactorFreqDenom_eq_sum]
  exact div_self (approxFactorFreqDenom_pos hφ hlet hunb M).ne'

/-- When every letter has a factor frequency in `w`, `0 ≤ approxFactorFreq φ w v M`. -/
theorem approxFactorFreq_nonneg {A : Type*} [Finite A] {φ : FreeMonoid A →* FreeMonoid A}
    {w : ℕ → A} (hlet : ∀ a : A, ∃ r : ℝ, HasFactorFrequency w [a] r) (v : List A) (M : ℕ) :
    0 ≤ approxFactorFreq φ w v M := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  rw [approxFactorFreq_eq_div]
  exact div_nonneg
    (Finset.sum_nonneg fun a _ ↦ mul_nonneg (Nat.cast_nonneg _)
      (asymptoticFreq_nonneg_of_hasFactorFrequency (hasFactorFrequency_asymptoticFreq (hlet a))))
    (Finset.sum_nonneg fun a _ ↦ mul_nonneg (Nat.cast_nonneg _)
      (asymptoticFreq_nonneg_of_hasFactorFrequency (hasFactorFrequency_asymptoticFreq (hlet a))))

/-- When every letter has a factor frequency in `w`, `approxFactorFreq φ w v M ≤ 1`. -/
theorem approxFactorFreq_le_one {A : Type*} [Finite A] {φ : FreeMonoid A →* FreeMonoid A}
    {w : ℕ → A} (hlet : ∀ a : A, ∃ r : ℝ, HasFactorFrequency w [a] r) (v : List A) (M : ℕ) :
    approxFactorFreq φ w v M ≤ 1 := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  rw [approxFactorFreq_eq_div]
  have hden : 0 ≤ ∑ a ∈ Finset.univ.filter (fun a ↦ FreeMonoid.IsUnboundedLetter φ a),
      ((φ^[M] (FreeMonoid.of a)).toList.length : ℝ) * asymptoticFreq w [a] :=
    Finset.sum_nonneg fun a _ ↦ mul_nonneg (Nat.cast_nonneg _)
      (asymptoticFreq_nonneg_of_hasFactorFrequency (hasFactorFrequency_asymptoticFreq (hlet a)))
  refine div_le_one_of_le₀ (Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (wordOccurrenceCount_le_length _ _))
    (asymptoticFreq_nonneg_of_hasFactorFrequency
      (hasFactorFrequency_asymptoticFreq (hlet a)))) hden

/-- When `2 ≤ v.length`, `φ` is non-erasing, every letter has a factor frequency, and
`0 < unboundedLetterFreqSum φ w`, the approximating factor frequency satisfies
`approxFactorFreq φ w v M < 1`. -/
theorem approxFactorFreq_lt_one {A : Type*} [Finite A] {φ : FreeMonoid A →* FreeMonoid A}
    {w : ℕ → A} (hφ : FreeMonoid.IsNonErasing φ)
    (hlet : ∀ a : A, ∃ r : ℝ, HasFactorFrequency w [a] r)
    (hunb : 0 < unboundedLetterFreqSum φ w) {v : List A} (hv : 2 ≤ v.length) (M : ℕ) :
    approxFactorFreq φ w v M < 1 := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  rw [approxFactorFreq_eq_div]
  have hden_pos := approxFactorFreqDenom_pos hφ hlet hunb M
  rw [approxFactorFreqDenom_eq_sum] at hden_pos
  refine (div_lt_one hden_pos).mpr ?_
  have hterm :
      ∑ a ∈ Finset.univ.filter (fun a ↦ FreeMonoid.IsUnboundedLetter φ a),
          (wordOccurrenceCount v (φ^[M] (FreeMonoid.of a)).toList : ℝ) * asymptoticFreq w [a] ≤
        ∑ a ∈ Finset.univ.filter (fun a ↦ FreeMonoid.IsUnboundedLetter φ a),
          (((φ^[M] (FreeMonoid.of a)).toList.length : ℝ) - 1) * asymptoticFreq w [a] := by
    refine Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_right ?_
      (asymptoticFreq_nonneg_of_hasFactorFrequency (hasFactorFrequency_asymptoticFreq (hlet a)))
    have hpos : 1 ≤ (φ^[M] (FreeMonoid.of a)).toList.length := by
      have h0 : 0 < (FreeMonoid.iterHom φ M (FreeMonoid.of a)).toList.length :=
        FreeMonoid.isNonErasing_iff_length_pos.mp (hφ.iterate M) a
      rw [FreeMonoid.iterHom_apply] at h0
      exact Nat.succ_le_of_lt h0
    have hcast : (wordOccurrenceCount v (φ^[M] (FreeMonoid.of a)).toList : ℝ) + 1 ≤
        ((φ^[M] (FreeMonoid.of a)).toList.length : ℝ) := by
      exact_mod_cast wordOccurrenceCount_lt_length hv hpos
    linarith
  have hsub :
      ∑ a ∈ Finset.univ.filter (fun a ↦ FreeMonoid.IsUnboundedLetter φ a),
          (((φ^[M] (FreeMonoid.of a)).toList.length : ℝ) - 1) * asymptoticFreq w [a] =
        (∑ a ∈ Finset.univ.filter (fun a ↦ FreeMonoid.IsUnboundedLetter φ a),
            ((φ^[M] (FreeMonoid.of a)).toList.length : ℝ) * asymptoticFreq w [a]) -
          unboundedLetterFreqSum φ w := by
    simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib, unboundedLetterFreqSum_eq_sum]
  linarith

/-- If every unbounded letter under `φ` has factor frequency `0` in `w`, then
`approxFactorFreq φ w v M = 0` for every factor `v` and iterate `M`. -/
theorem approxFactorFreq_eq_zero_of_unboundedFreq_zero {A : Type*} [Finite A]
    {φ : FreeMonoid A →* FreeMonoid A} {w : ℕ → A}
    (hunb : ∀ a : A, FreeMonoid.IsUnboundedLetter φ a → HasFactorFrequency w [a] 0)
    (v : List A) (M : ℕ) : approxFactorFreq φ w v M = 0 := by
  rw [approxFactorFreq_def]
  dsimp only
  rw [approxFactorFreqDenom_eq_zero_of_unboundedFreq_zero hunb M, div_zero]

end ApproximatingFrequency

end Papers.arxiv_2405_18696
