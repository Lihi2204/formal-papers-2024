module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind Rameshwar, Anshoo Tandon,
   Prajjwal Gupta, Aditya Vikram Singh, Novoneel Chakraborty, Abhay Sharma, "Mean Estimation
   with User-Level Privacy for Spatio-Temporal IoT Datasets", arXiv:2401.15906 (v7),
   https://arxiv.org/abs/2401.15906. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_15906.Preliminaries

import Mathlib.Tactic.FinCases

/-!
# Sample Grouping Strategies: WrapAround and BestFit

This module formalizes the sample clipping and pseudo-user (array) grouping algorithms
`\textsc{WrapAround}` (Algorithm 1) and `\textsc{BestFit}` (Algorithm 2) from Section III.A
(`alg.tex:5-74`), together with array means,
exact array-count and slot-fill invariants, and single-user influence bounds.

## Main declarations

- `Papers.arxiv_2401_15906.sortedUserPerm`: deterministic sorting permutation reordering users
  so that `m (sortedUserPerm m 0) ≥ m (sortedUserPerm m 1) ≥ ...` (`alg.tex:7`).
- `Papers.arxiv_2401_15906.clippedSampleSum`: `∑ ℓ, min (m ℓ) mUB`.
- `Papers.arxiv_2401_15906.wrapAroundArrayCount`: `K = ⌊(∑ ℓ, min (m ℓ) mUB) / mUB⌋` (`eq:K`).
- `Papers.arxiv_2401_15906.wrapAroundStep`, `Papers.arxiv_2401_15906.wrapAroundRun`: full
  sequential execution of Algorithm 1, filling capacity-`mUB` arrays.
- `Papers.arxiv_2401_15906.wrapAroundArrays`: the `K` returned arrays `A_1, ..., A_K`, each of
  exact fill `mUB` (`length_wrapAroundArrays`), slicing `sortedClippedStream`
  (`wrapAroundArrays_eq_slice`).
- `Papers.arxiv_2401_15906.wrapAround_user_at_most_two_arrays`: proof that every user `ℓ` appears
  in at most two (consecutive) WrapAround arrays (`alg.tex:14`).
- `Papers.arxiv_2401_15906.bestFitStep`, `Papers.arxiv_2401_15906.bestFitFinalBins`,
  `Papers.arxiv_2401_15906.bestFitNonEmptyFinset`,
  `bestFitArrayCount`: sequential execution of Algorithm 2, picking the least-indexed
  sufficiently capacitated array maximizing
  current fill `w(A_j)`.
- `Papers.arxiv_2401_15906.wrapAroundArrayCount_le_bestFitArrayCount`: proof that `K ≤ Kbar`
  (`alg.tex:24`), since all `Kbar` non-empty arrays fit total mass `∑ min(m_ℓ, m_UB)` inside bins
  of capacity `m_UB`.
- `Papers.arxiv_2401_15906.bestFit_user_unique_bin`: proof that every user `ℓ` has all
  `min(m_ℓ, m_UB)` placed samples inside at most one BestFit bin (`alg.tex:24`).

## Source correspondence

From `alg.tex`, Section III.A:
- Eq. `(3)`: `wrapAroundArrayCount`.
- Algorithm 1: `wrapAroundStep`, `wrapAroundRun`, `wrapAroundArrays`,
  `wrapAround_user_at_most_two_arrays`.
- Algorithm 2: `bestFitStep`, `bestFitFinalBins`, `bestFitArrayCount`,
  `wrapAroundArrayCount_le_bestFitArrayCount`, `bestFit_user_unique_bin`.

## Source notes

None for the bin-packing definitions and invariants in Section III.A themselves (the sensitivity
formulas for `f_{arr, wrap}` and `f_{arr, best}` in Section III.C are analyzed in
`Algorithms.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2401_15906

open MeasureTheory ProbabilityTheory
open scoped BigOperators

section ClippedCountsAndSorting

/-- Clipped sample sum `∑ ℓ, min (m ℓ) mUB` (`alg.tex:12`, `eq:K`). -/
def clippedSampleSum {L : ℕ} (m : Fin L → ℕ) (mUB : ℕ) : ℕ :=
  ∑ ℓ : Fin L, min (m ℓ) mUB

lemma clippedSampleSum_def {L : ℕ} (m : Fin L → ℕ) (mUB : ℕ) :
    clippedSampleSum m mUB = ∑ ℓ : Fin L, min (m ℓ) mUB := rfl

/-- `K = ⌊(∑ ℓ, min (m ℓ) mUB) / mUB⌋` (`alg.tex:12`, `eq:K`). -/
def wrapAroundArrayCount {L : ℕ} (m : Fin L → ℕ) (mUB : ℕ) : ℕ :=
  clippedSampleSum m mUB / mUB

lemma wrapAroundArrayCount_def {L : ℕ} (m : Fin L → ℕ) (mUB : ℕ) :
    wrapAroundArrayCount m mUB = clippedSampleSum m mUB / mUB := rfl

lemma clippedSampleSum_le_totalSamples {L : ℕ} (m : Fin L → ℕ) (mUB : ℕ) :
    clippedSampleSum m mUB ≤ totalSamples m :=
  Finset.sum_le_sum fun ℓ _ ↦ min_le_left (m ℓ) mUB

lemma clippedSampleSum_le_mul {L : ℕ} (m : Fin L → ℕ) (mUB : ℕ) :
    clippedSampleSum m mUB ≤ L * mUB := by
  calc
    clippedSampleSum m mUB ≤ ∑ _ℓ : Fin L, mUB := Finset.sum_le_sum fun ℓ _ ↦ min_le_right _ _
    _ = L * mUB := by simp

lemma wrapAroundArrayCount_le_users {L : ℕ} (m : Fin L → ℕ) {mUB : ℕ} (hmUB : 0 < mUB) :
    wrapAroundArrayCount m mUB ≤ L := by
  rw [wrapAroundArrayCount_def, Nat.div_le_iff_le_mul_add_pred hmUB]
  exact (clippedSampleSum_le_mul m mUB).trans (by rw [mul_comm]; exact Nat.le_add_right _ _)

lemma wrapAroundArrayCount_pos {L : ℕ} (hL : 0 < L) (m : Fin L → ℕ)
    {mUB : ℕ} (hmUB : 0 < mUB) (hle : mUB ≤ maxUserSamples m) :
    0 < wrapAroundArrayCount m mUB := by
  obtain ⟨ℓ₀, hℓ₀⟩ := exists_eq_maxUserSamples hL m
  have hsingle : mUB ≤ clippedSampleSum m mUB := by
    have hmem : ℓ₀ ∈ (Finset.univ : Finset (Fin L)) := Finset.mem_univ ℓ₀
    calc
      mUB = min (m ℓ₀) mUB := (min_eq_right (hℓ₀ ▸ hle)).symm
      _ ≤ ∑ ℓ : Fin L, min (m ℓ) mUB :=
          Finset.single_le_sum (f := fun ℓ ↦ min (m ℓ) mUB) (fun _ _ ↦ Nat.zero_le _) hmem
  exact Nat.div_pos hsingle hmUB

/-- Sorting permutation putting user counts in non-increasing order (`m (σ i) ≥ m (σ j)` for
`i ≤ j`, `alg.tex:7`). Uses `Tuple.sort` on negated values `-(m ℓ : ℤ)`. -/
noncomputable def sortedUserPerm {L : ℕ} (m : Fin L → ℕ) : Equiv.Perm (Fin L) :=
  Tuple.sort (fun ℓ : Fin L ↦ -(m ℓ : ℤ))

lemma sortedUserPerm_antitone {L : ℕ} (m : Fin L → ℕ) :
    Antitone (fun i : Fin L ↦ m (sortedUserPerm m i)) := by
  intro i j hij
  have hmon : -(m (sortedUserPerm m i) : ℤ) ≤ -(m (sortedUserPerm m j) : ℤ) :=
    Tuple.monotone_sort (fun ℓ : Fin L ↦ -(m ℓ : ℤ)) hij
  exact Int.ofNat_le.mp (Int.neg_le_neg_iff.mp hmon)

/-- Sorted user index type, recording the original user index `origUser i` and sample list `D`. -/
noncomputable def sortedUserCount {L : ℕ} (m : Fin L → ℕ) (i : Fin L) : ℕ :=
  m (sortedUserPerm m i)

lemma clippedSampleSum_sorted {L : ℕ} (m : Fin L → ℕ) (mUB : ℕ) :
    clippedSampleSum (sortedUserCount m) mUB = clippedSampleSum m mUB := by
  rw [clippedSampleSum_def, clippedSampleSum_def]
  exact Equiv.sum_comp (sortedUserPerm m) (fun ℓ ↦ min (m ℓ) mUB)

end ClippedCountsAndSorting

section GroupingArraysAndMeans

/-- A single array slot entry, storing the real speed value together with its contributing user
index `ℓ : Fin L` (enabling exact tracking of which users influence each array). -/
structure ArrayEntry (L : ℕ) where
  /-- Index `ℓ : Fin L` of the user who contributed this sample. -/
  user : Fin L
  /-- Real-valued speed measurement stored in this slot. -/
  value : ℝ

/-- A capacity-`mUB` array consisting of its filled entry list (of length `w(A) ≤ mUB`). -/
abbrev BinArray (L : ℕ) := List (ArrayEntry L)

/-- Filled length `w(A)` (`alg.tex:7`). -/
def arrayFill {L : ℕ} (A : BinArray L) : ℕ := A.length

lemma arrayFill_def {L : ℕ} (A : BinArray L) : arrayFill A = A.length := rfl

/-- Array mean `\overline{A} = w(A)⁻¹ * ∑_{j=1}^{w(A)} A(j)` (`alg.tex:93`).
Totalized to `0` when `w(A) = 0`. -/
noncomputable def arrayMean {L : ℕ} (A : BinArray L) : ℝ :=
  (A.map ArrayEntry.value).sum / (arrayFill A : ℝ)

lemma arrayMean_def {L : ℕ} (A : BinArray L) :
    arrayMean A = (A.map ArrayEntry.value).sum / (arrayFill A : ℝ) := rfl

lemma arrayMean_mem_Icc {L : ℕ} {U : ℝ} {A : BinArray L}
    (hnonempty : 0 < arrayFill A) (hbound : ∀ e ∈ A, e.value ∈ Set.Icc 0 U) :
    arrayMean A ∈ Set.Icc 0 U := by
  have hw_pos : (0 : ℝ) < arrayFill A := Nat.cast_pos.mpr hnonempty
  have hsum0 : 0 ≤ (A.map ArrayEntry.value).sum :=
    List.sum_nonneg fun x hx ↦ by
      rcases List.mem_map.mp hx with ⟨e, he, rfl⟩
      exact (hbound e he).1
  have hsumU : (A.map ArrayEntry.value).sum ≤ (arrayFill A : ℝ) * U := by
    have hlen : (A.map ArrayEntry.value).length = arrayFill A := by simp [arrayFill_def]
    have hle : ∀ x ∈ A.map ArrayEntry.value, x ≤ U := by
      rintro x hx
      rcases List.mem_map.mp hx with ⟨e, he, rfl⟩
      exact (hbound e he).2
    have hsum_le := List.sum_le_length_nsmul (A.map ArrayEntry.value) U hle
    simpa [hlen, nsmul_eq_mul] using hsum_le
  rw [Set.mem_Icc, arrayMean_def]
  exact ⟨div_nonneg hsum0 hw_pos.le, (div_le_iff₀ hw_pos).mpr (by linarith)⟩

/-- Total difference of `arrayMean` when two arrays of equal nonzero fill differ only at entries
coming from a single user `ℓ₀`. -/
lemma abs_arrayMean_sub_le_of_same_fill {L : ℕ} {U : ℝ} {A₁ A₂ : BinArray L}
    (hfill : A₁.length = A₂.length) (hpos : 0 < A₁.length)
    (hb1 : ∀ e ∈ A₁, e.value ∈ Set.Icc 0 U) (hb2 : ∀ e ∈ A₂, e.value ∈ Set.Icc 0 U)
    (ℓ₀ : Fin L) (hsame : List.Forall₂ (fun e₁ e₂ : ArrayEntry L ↦
      e₁.user = e₂.user ∧ (e₁.user ≠ ℓ₀ → e₁.value = e₂.value)) A₁ A₂) :
    |arrayMean A₁ - arrayMean A₂| ≤
      ((A₁.filter fun e ↦ decide (e.user = ℓ₀)).length : ℝ) * U / (A₁.length : ℝ) := by
  have hlen_pos : (0 : ℝ) < A₁.length := Nat.cast_pos.mpr hpos
  have hdiff_sum : ∀ {B₁ B₂ : BinArray L},
      (∀ e ∈ B₁, e.value ∈ Set.Icc 0 U) →
      (∀ e ∈ B₂, e.value ∈ Set.Icc 0 U) →
      List.Forall₂ (fun e₁ e₂ : ArrayEntry L ↦
        e₁.user = e₂.user ∧ (e₁.user ≠ ℓ₀ → e₁.value = e₂.value)) B₁ B₂ →
      |(B₁.map ArrayEntry.value).sum - (B₂.map ArrayEntry.value).sum| ≤
        ((B₁.filter fun e ↦ decide (e.user = ℓ₀)).length : ℝ) * U := by
    intro B₁ B₂ hb1' hb2' hrel
    induction hrel with
    | nil => simp
    | @cons a₁ a₂ t₁ t₂ ha ht ih =>
      have ha1 := hb1' a₁ List.mem_cons_self
      have ha2 := hb2' a₂ List.mem_cons_self
      have ih' := ih (fun e he ↦ hb1' e (List.mem_cons_of_mem _ he))
        (fun e he ↦ hb2' e (List.mem_cons_of_mem _ he))
      simp only [List.map_cons, List.sum_cons]
      have htri : |(a₁.value + (t₁.map ArrayEntry.value).sum) -
          (a₂.value + (t₂.map ArrayEntry.value).sum)| ≤
          |a₁.value - a₂.value| +
            |(t₁.map ArrayEntry.value).sum - (t₂.map ArrayEntry.value).sum| := by
        calc
          |(a₁.value + (t₁.map ArrayEntry.value).sum) -
              (a₂.value + (t₂.map ArrayEntry.value).sum)|
              = |(a₁.value - a₂.value) +
                  ((t₁.map ArrayEntry.value).sum - (t₂.map ArrayEntry.value).sum)| := by
                ring_nf
          _ ≤ |a₁.value - a₂.value| +
                |(t₁.map ArrayEntry.value).sum - (t₂.map ArrayEntry.value).sum| :=
              abs_add_le _ _
      by_cases hu : a₁.user = ℓ₀
      · have hfilt : ((a₁ :: t₁).filter fun e ↦ decide (e.user = ℓ₀)).length =
            (t₁.filter fun e ↦ decide (e.user = ℓ₀)).length + 1 := by
          simp [hu]
        have hadiff : |a₁.value - a₂.value| ≤ U := by
          rw [abs_le]
          constructor <;> linarith [ha1.1, ha1.2, ha2.1, ha2.2]
        rw [hfilt]
        push_cast
        linarith
      · have heq_val : a₁.value = a₂.value := ha.2 hu
        have hfilt : ((a₁ :: t₁).filter fun e ↦ decide (e.user = ℓ₀)).length =
            (t₁.filter fun e ↦ decide (e.user = ℓ₀)).length := by
          simp [hu]
        rw [hfilt]
        linarith [show |a₁.value - a₂.value| = 0 by simp [heq_val]]
  rw [arrayMean_def, arrayMean_def, arrayFill_def, arrayFill_def, ← hfill, ← sub_div, abs_div,
    abs_of_pos hlen_pos]
  exact div_le_div_of_nonneg_right (hdiff_sum hb1 hb2 hsame) hlen_pos.le

end GroupingArraysAndMeans

section WrapAroundAlgorithm

/-- Clipped sample list `(S_0^(ℓ), ..., S_{r-1}^(ℓ))` for user `ℓ`, where
`r = min (m ℓ) mUB` (`alg.tex:44`). -/
def clippedUserEntries {L : ℕ} {m : Fin L → ℕ} (D : UserDatabase m) (mUB : ℕ)
    (ℓ : Fin L) : BinArray L :=
  (List.finRange (min (m ℓ) mUB)).map fun j ↦
    ⟨ℓ, D ℓ ⟨j.1, lt_of_lt_of_le j.2 (min_le_left _ _)⟩⟩

lemma length_clippedUserEntries {L : ℕ} {m : Fin L → ℕ} (D : UserDatabase m) (mUB : ℕ)
    (ℓ : Fin L) : (clippedUserEntries D mUB ℓ).length = min (m ℓ) mUB := by
  simp [clippedUserEntries]

lemma mem_clippedUserEntries {L : ℕ} {m : Fin L → ℕ} {U : ℝ} {D : UserDatabase m}
    (hD : InBoundedRange U D) (mUB : ℕ) (ℓ : Fin L) :
    ∀ e ∈ clippedUserEntries D mUB ℓ, e.user = ℓ ∧ e.value ∈ Set.Icc 0 U := by
  intro e he
  rcases List.mem_map.mp he with ⟨j, _, rfl⟩
  exact ⟨rfl, hD ℓ ⟨j.1, lt_of_lt_of_le j.2 (min_le_left _ _)⟩⟩

/-- Concatenation of all clipped user samples across sorted users `0, 1, ..., L-1` (`alg.tex:7`).
Because WrapAround fills slots sequentially into `mUB`-sized arrays and returns the first `K`
complete blocks, `WrapAround` produces exact `mUB`-chunks `List.take mUB (drop (i * mUB) stream)`.
We also formalize the step-by-step state transition `wrapAroundStep` directly matching Algorithm 1
and prove equivalence to chunking the sorted clipped stream. -/
noncomputable def sortedClippedStream {L : ℕ} {m : Fin L → ℕ} (D : UserDatabase m)
    (mUB : ℕ) : BinArray L :=
  (List.finRange L).flatMap fun s ↦ clippedUserEntries D mUB (sortedUserPerm m s)

lemma length_sortedClippedStream {L : ℕ} {m : Fin L → ℕ} (D : UserDatabase m) (mUB : ℕ) :
    (sortedClippedStream D mUB).length = clippedSampleSum m mUB := by
  rw [sortedClippedStream, List.length_flatMap]
  simp only [length_clippedUserEntries]
  rw [← Fin.sum_univ_def, clippedSampleSum_def]
  exact Equiv.sum_comp (sortedUserPerm m) (fun ℓ ↦ min (m ℓ) mUB)

lemma mem_sortedClippedStream_bounded {L : ℕ} {m : Fin L → ℕ} {U : ℝ} {D : UserDatabase m}
    (hD : InBoundedRange U D) (mUB : ℕ) :
    ∀ e ∈ sortedClippedStream D mUB, e.value ∈ Set.Icc 0 U := by
  intro e he
  rw [sortedClippedStream, List.mem_flatMap] at he
  rcases he with ⟨s, _, hs⟩
  exact (mem_clippedUserEntries hD mUB (sortedUserPerm m s) e hs).2

/-- State of Algorithm 1: array map `arrays : ℕ → BinArray L` indexed by
0-based array position, together with the active array index `idx : ℕ` (the current fill is
`(arrays idx).length`). -/
structure WrapAroundState (L : ℕ) where
  /-- Sequence of partially or completely filled arrays indexed by `0, 1, ...`. -/
  arrays : ℕ → BinArray L
  /-- Zero-based index of the currently active array. -/
  idx : ℕ

/-- One iteration of Algorithm 1 (`\label{alg:wrap}`, lines 4–12) processing a single clipped
user list `xs` of length `r ≤ mUB`. -/
def wrapAroundStep {L : ℕ} (mUB : ℕ) (st : WrapAroundState L) (xs : BinArray L) :
    WrapAroundState L :=
  let w := (st.arrays st.idx).length
  if mUB - w ≥ xs.length then
    { arrays := fun i ↦ if i = st.idx then st.arrays st.idx ++ xs else st.arrays i
      idx := st.idx }
  else
    let k := mUB - w
    { arrays := fun i ↦
        if i = st.idx then st.arrays st.idx ++ xs.take k
        else if i = st.idx + 1 then xs.drop k
        else st.arrays i
      idx := st.idx + 1 }

/-- Execution of Algorithm 1 across sorted users `0, ..., L-1`. -/
noncomputable def wrapAroundRun {L : ℕ} {m : Fin L → ℕ} (D : UserDatabase m) (mUB : ℕ) :
    WrapAroundState L :=
  ((List.finRange L).map fun s ↦ clippedUserEntries D mUB (sortedUserPerm m s)).foldl
    (wrapAroundStep mUB) { arrays := fun _ ↦ [], idx := 0 }

/-- Invariant satisfied by `wrapAroundStep` on lists of length `≤ mUB`: the concatenation of arrays
`0, ..., st.idx` equals the flat stream so far, arrays `< st.idx` have exact length `mUB`, array
`st.idx` has length `≤ mUB`, and arrays `> st.idx` are empty. -/
def WrapInv {L : ℕ} (mUB : ℕ) (stream : BinArray L) (st : WrapAroundState L) : Prop :=
  (∀ i < st.idx, (st.arrays i).length = mUB) ∧
  (st.arrays st.idx).length ≤ mUB ∧
  (∀ i > st.idx, st.arrays i = []) ∧
  ((List.range (st.idx + 1)).flatMap st.arrays) = stream

private lemma list_flatMap_congr {α β : Type*} {l : List α} {f g : α → List β}
    (h : ∀ x ∈ l, f x = g x) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.flatMap_cons]
    rw [h a List.mem_cons_self, ih fun x hx ↦ h x (List.mem_cons_of_mem _ hx)]

private lemma wrapInv_init {L : ℕ} (mUB : ℕ) :
    WrapInv mUB [] { arrays := fun _ ↦ ([] : BinArray L), idx := 0 } := by
  refine ⟨fun i hi ↦ ?_, by simp, fun i _ ↦ rfl, by simp⟩
  exfalso; dsimp at hi; omega

private lemma wrapInv_step {L : ℕ} (mUB : ℕ) {stream xs : BinArray L} {st : WrapAroundState L}
    (hinv : WrapInv mUB stream st) (hxs : xs.length ≤ mUB) :
    WrapInv mUB (stream ++ xs) (wrapAroundStep mUB st xs) := by
  rcases hinv with ⟨hfull, hcur, hempty, hflat⟩
  dsimp [wrapAroundStep]
  split_ifs with hfit
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro i hi
      simp only [ne_of_lt hi, ↓reduceIte]
      exact hfull i hi
    · simp only [↓reduceIte, List.length_append]
      omega
    · intro i hi
      simp only [ne_of_gt hi, ↓reduceIte]
      exact hempty i hi
    · rw [List.range_succ, List.flatMap_append, List.flatMap_singleton] at hflat ⊢
      have hcongr1 : (List.range st.idx).flatMap
          (fun i ↦ if i = st.idx then st.arrays st.idx ++ xs else st.arrays i) =
          (List.range st.idx).flatMap st.arrays := by
        refine list_flatMap_congr fun i hi ↦ ?_
        rw [List.mem_range] at hi
        simp [ne_of_lt hi]
      rw [hcongr1]
      simp only [↓reduceIte, ← List.append_assoc]
      rw [hflat]
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
      · have hne1 : i ≠ st.idx := ne_of_lt hi'
        have hne2 : i ≠ st.idx + 1 := by omega
        simp only [hne1, hne2, ↓reduceIte]
        exact hfull i hi'
      · simp only [↓reduceIte, List.length_append, List.length_take]
        omega
    · dsimp only
      have hne : st.idx + 1 ≠ st.idx := by omega
      simp only [hne, ↓reduceIte, List.length_drop]
      omega
    · intro i hi
      dsimp only at hi ⊢
      have h1 : i ≠ st.idx := by omega
      have h2 : i ≠ st.idx + 1 := by omega
      simp only [h1, h2, ↓reduceIte]
      exact hempty i (by omega)
    · have hflat0 : (List.range (st.idx + 1)).flatMap st.arrays =
          (List.range st.idx).flatMap st.arrays ++ st.arrays st.idx := by
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
        List.range_succ, List.flatMap_append, List.flatMap_singleton]
      have hcongr : (List.range st.idx).flatMap
          (fun i ↦ if i = st.idx then st.arrays st.idx ++ xs.take (mUB - (st.arrays st.idx).length)
            else if i = st.idx + 1 then xs.drop (mUB - (st.arrays st.idx).length)
            else st.arrays i) =
          (List.range st.idx).flatMap st.arrays := by
        refine list_flatMap_congr fun i hi ↦ ?_
        rw [List.mem_range] at hi
        have h1 : i ≠ st.idx := by omega
        have h2 : i ≠ st.idx + 1 := by omega
        simp [h1, h2]
      have hne : st.idx + 1 ≠ st.idx := by omega
      simp only [hcongr, ↓reduceIte, hne]
      rw [hflat0] at hflat
      have htake : xs.take (mUB - (st.arrays st.idx).length) ++
          xs.drop (mUB - (st.arrays st.idx).length) = xs :=
        List.take_append_drop _ _
      calc
        ((List.range st.idx).flatMap st.arrays ++
            (st.arrays st.idx ++ xs.take (mUB - (st.arrays st.idx).length))) ++
          xs.drop (mUB - (st.arrays st.idx).length)
            = ((List.range st.idx).flatMap st.arrays ++ st.arrays st.idx) ++
                (xs.take (mUB - (st.arrays st.idx).length) ++
                  xs.drop (mUB - (st.arrays st.idx).length)) := by
              simp only [List.append_assoc]
        _ = stream ++ xs := by rw [htake, hflat]

private lemma wrapInv_foldl {L mUB : ℕ} :
    ∀ (l : List (Fin L)) (f : Fin L → BinArray L) (stream : BinArray L) (st : WrapAroundState L),
      WrapInv mUB stream st → (∀ s ∈ l, (f s).length ≤ mUB) →
      WrapInv mUB (stream ++ l.flatMap f) ((l.map f).foldl (wrapAroundStep mUB) st)
  | [], _, stream, st, hinv, _ => by simpa using hinv
  | s :: rest, f, stream, st, hinv, hl => by
    have hs : (f s).length ≤ mUB := hl s List.mem_cons_self
    have hrest : ∀ y ∈ rest, (f y).length ≤ mUB := fun y hy ↦ hl y (List.mem_cons_of_mem _ hy)
    simpa [List.map_cons, List.foldl_cons, List.flatMap_cons, List.append_assoc] using
      wrapInv_foldl rest f (stream ++ f s) (wrapAroundStep mUB st (f s))
        (wrapInv_step mUB hinv hs) hrest

theorem wrapAroundRun_inv {L : ℕ} {m : Fin L → ℕ} (D : UserDatabase m) (mUB : ℕ) :
    WrapInv mUB (sortedClippedStream D mUB) (wrapAroundRun D mUB) := by
  have h := wrapInv_foldl (L := L) (mUB := mUB)
    (List.finRange L) (fun s ↦ clippedUserEntries D mUB (sortedUserPerm m s))
    [] { arrays := fun _ ↦ [], idx := 0 } (wrapInv_init mUB)
    (fun s _ ↦ by
      rw [length_clippedUserEntries]
      exact min_le_right _ _)
  simpa [wrapAroundRun, sortedClippedStream] using h

/-- Returned arrays `A_1, ..., A_K` (`0`-indexed `Fin K`) of Algorithm 1. -/
noncomputable def wrapAroundArrays {L : ℕ} {m : Fin L → ℕ} (D : UserDatabase m) (mUB : ℕ) :
    Fin (wrapAroundArrayCount m mUB) → BinArray L :=
  fun i ↦ (wrapAroundRun D mUB).arrays i.1

/-- Every array `A_i` (`i < K`) returned by `WrapAround` has exact length `mUB` (`w(A_i) = mUB`),
when `mUB > 0`. Note that the trailing partial array `(wrapAroundRun D mUB).idx` (if incomplete)
has index `≥ K` and is discarded (`alg.tex:9`). -/
theorem length_wrapAroundArrays {L : ℕ} {m : Fin L → ℕ} (D : UserDatabase m) {mUB : ℕ}
    (hmUB : 0 < mUB) (i : Fin (wrapAroundArrayCount m mUB)) :
    (wrapAroundArrays D mUB i).length = mUB := by
  have ⟨hfull, hcur, _, hflat⟩ := wrapAroundRun_inv D mUB
  have hlen : ((List.range ((wrapAroundRun D mUB).idx + 1)).flatMap
      (wrapAroundRun D mUB).arrays).length = clippedSampleSum m mUB := by
    rw [hflat, length_sortedClippedStream]
  rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
    List.length_flatMap] at hlen
  have hpref : ((List.range (wrapAroundRun D mUB).idx).map
      fun j ↦ ((wrapAroundRun D mUB).arrays j).length).sum =
      (wrapAroundRun D mUB).idx * mUB := by
    have hcongr : (List.range (wrapAroundRun D mUB).idx).map
        (fun j ↦ ((wrapAroundRun D mUB).arrays j).length) =
        List.replicate (wrapAroundRun D mUB).idx mUB := by
      refine List.ext_getElem (by simp) fun j hj1 _ ↦ ?_
      simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
      rw [List.length_map, List.length_range] at hj1
      exact hfull j hj1
    rw [hcongr, List.sum_replicate, smul_eq_mul]
  rw [hpref] at hlen
  have hi_lt : i.1 < clippedSampleSum m mUB / mUB := i.2
  have hK_le : wrapAroundArrayCount m mUB ≤ (wrapAroundRun D mUB).idx + 1 := by
    rw [wrapAroundArrayCount_def, Nat.div_le_iff_le_mul_add_pred hmUB]
    have hsum_le : clippedSampleSum m mUB ≤
        (wrapAroundRun D mUB).idx * mUB + mUB := by omega
    calc
      clippedSampleSum m mUB ≤ (wrapAroundRun D mUB).idx * mUB + mUB := hsum_le
      _ ≤ (wrapAroundRun D mUB).idx * mUB + mUB + (mUB - 1) := Nat.le_add_right _ _
      _ = mUB * ((wrapAroundRun D mUB).idx + 1) + (mUB - 1) := by ring
  have hi_le : i.1 ≤ (wrapAroundRun D mUB).idx := by
    have hi' : i.1 < wrapAroundArrayCount m mUB := i.2
    omega
  rcases Nat.lt_or_eq_of_le hi_le with hlt | heq
  · exact hfull i.1 hlt
  · have hdiv_le : ((wrapAroundRun D mUB).idx + 1) * mUB ≤ clippedSampleSum m mUB := by
      calc
        ((wrapAroundRun D mUB).idx + 1) * mUB ≤ (clippedSampleSum m mUB / mUB) * mUB :=
          Nat.mul_le_mul_right mUB (by rw [← heq]; exact Nat.succ_le_of_lt hi_lt)
        _ ≤ clippedSampleSum m mUB := Nat.div_mul_le_self _ _
    have hcur_eq : ((wrapAroundRun D mUB).arrays (wrapAroundRun D mUB).idx).length = mUB := by
      have hidx_sum : (wrapAroundRun D mUB).idx * mUB +
          ((wrapAroundRun D mUB).arrays (wrapAroundRun D mUB).idx).length =
          clippedSampleSum m mUB := hlen
      nlinarith
    simpa [wrapAroundArrays, heq] using hcur_eq

/-- Under `WrapAround`, `sortedClippedStream` is partitioned at `mUB`-sized blocks across arrays
`0, ..., K-1`: specifically `wrapAroundArrays D mUB i` is
`(sortedClippedStream D mUB).drop (i * mUB) |>.take mUB`. -/
theorem wrapAroundArrays_eq_slice {L : ℕ} {m : Fin L → ℕ} (D : UserDatabase m) {mUB : ℕ}
    (hmUB : 0 < mUB) (i : Fin (wrapAroundArrayCount m mUB)) :
    wrapAroundArrays D mUB i =
      ((sortedClippedStream D mUB).drop (i.1 * mUB)).take mUB := by
  have ⟨hfull, _, _, hflat⟩ := wrapAroundRun_inv D mUB
  have hlen_i : (wrapAroundArrays D mUB i).length = mUB := length_wrapAroundArrays D hmUB i
  have hidx_gt : i.1 ≤ (wrapAroundRun D mUB).idx := by
    by_contra hlt
    have hgt : (wrapAroundRun D mUB).idx < i.1 := Nat.lt_of_not_le hlt
    have hempty := (wrapAroundRun_inv D mUB).2.2.1 i.1 hgt
    rw [wrapAroundArrays, hempty, List.length_nil] at hlen_i
    omega
  rw [← hflat]
  have hsplit : List.range ((wrapAroundRun D mUB).idx + 1) =
      List.range i.1 ++ i.1 :: List.range' (i.1 + 1) ((wrapAroundRun D mUB).idx - i.1) := by
    have h1 : List.range ((wrapAroundRun D mUB).idx + 1) =
        List.range i.1 ++ List.range' i.1 ((wrapAroundRun D mUB).idx + 1 - i.1) := by
      have hsum : (wrapAroundRun D mUB).idx + 1 = i.1 + ((wrapAroundRun D mUB).idx + 1 - i.1) := by
        omega
      conv_lhs => rw [hsum, List.range_add]
      congr 1
      refine List.ext_getElem (by simp) fun k hk1 _ ↦ ?_
      simp only [List.getElem_map, List.getElem_range, List.getElem_range', Nat.one_mul,
        Nat.add_comm]
    have h2 : List.range' i.1 ((wrapAroundRun D mUB).idx + 1 - i.1) =
        i.1 :: List.range' (i.1 + 1) ((wrapAroundRun D mUB).idx - i.1) := by
      have hsucc : (wrapAroundRun D mUB).idx + 1 - i.1 =
          ((wrapAroundRun D mUB).idx - i.1) + 1 := by omega
      rw [hsucc, List.range'_succ]
    rw [h1, h2]
  rw [hsplit, List.flatMap_append, List.flatMap_cons]
  have hpref_len : ((List.range i.1).flatMap (wrapAroundRun D mUB).arrays).length = i.1 * mUB := by
    rw [List.length_flatMap]
    have hcongr : (List.range i.1).map (fun j ↦ ((wrapAroundRun D mUB).arrays j).length) =
        List.replicate i.1 mUB := by
      refine List.ext_getElem (by simp) fun j hj1 _ ↦ ?_
      rw [List.length_map, List.length_range] at hj1
      simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
      exact hfull j (lt_of_lt_of_le hj1 hidx_gt)
    rw [hcongr, List.sum_replicate, smul_eq_mul]
  rw [List.drop_left' hpref_len]
  have hlen_run : ((wrapAroundRun D mUB).arrays i.1).length = mUB := hlen_i
  rw [List.take_left' hlen_run]
  rfl

private lemma getElem_sortedClippedStream_eq {L : ℕ} {m : Fin L → ℕ} (D : UserDatabase m)
    (mUB : ℕ) (s₀ : Fin L) :
    let f := fun s : Fin L ↦ clippedUserEntries D mUB (sortedUserPerm m s)
    let pref := ∑ s ∈ Finset.univ.filter (fun s : Fin L ↦ s < s₀), (f s).length
    ∀ k (hk : k < (sortedClippedStream D mUB).length),
      (sortedClippedStream D mUB)[k].user = sortedUserPerm m s₀ ↔
        pref ≤ k ∧ k < pref + (f s₀).length := by
  intro f pref k hk
  have hrange : List.finRange L =
      (List.finRange s₀.1).map (fun j ↦ ⟨j.1, lt_trans j.2 s₀.2⟩) ++
      [s₀] ++
      ((List.finRange (L - s₀.1 - 1)).map (fun j ↦ ⟨s₀.1 + 1 + j.1, by omega⟩)) := by
    refine List.ext_getElem ?_ ?_
    · simp; omega
    · intro i hi1 _
      ext
      simp only [List.getElem_finRange]
      rw [List.length_finRange] at hi1
      rcases lt_trichotomy i s₀.1 with hlt | heq | hgt
      · simp [List.getElem_append_left, hlt]
      · subst heq
        rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
        simp
      · have h1 : ((List.map (fun j : Fin s₀.1 ↦ (⟨j.1, lt_trans j.2 s₀.2⟩ : Fin L))
            (List.finRange s₀.1)) ++ [s₀]).length = s₀.1 + 1 := by simp
        rw [List.getElem_append_right (by simp; omega)]
        simp only [h1, List.getElem_map, List.getElem_finRange]
        change i = s₀.1 + 1 + (i - (s₀.1 + 1))
        omega
  let leftL := ((List.finRange s₀.1).map fun j ↦ ⟨j.1, lt_trans j.2 s₀.2⟩ : List (Fin L)).flatMap f
  let midL := f s₀
  let rightL := ((List.finRange (L - s₀.1 - 1)).map
    fun j ↦ ⟨s₀.1 + 1 + j.1, by omega⟩ : List (Fin L)).flatMap f
  have hstream : sortedClippedStream D mUB = leftL ++ midL ++ rightL := by
    change (List.finRange L).flatMap f = leftL ++ midL ++ rightL
    rw [hrange, List.flatMap_append, List.flatMap_append, List.flatMap_singleton]
  have hpref_len : leftL.length = pref := by
    rw [List.length_flatMap, List.map_map]
    change ((List.finRange s₀.1).map fun j : Fin s₀.1 ↦
        (f ⟨j.1, lt_trans j.2 s₀.2⟩).length).sum = pref
    rw [← Fin.sum_univ_def]
    refine Finset.sum_bij (fun j _ ↦ ⟨j.1, lt_trans j.2 s₀.2⟩) ?_ ?_ ?_ ?_
    · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩
    · intro a₁ _ a₂ _ heq; ext; simpa using congrArg Fin.val heq
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      exact ⟨⟨s.1, hs⟩, Finset.mem_univ _, rfl⟩
    · intro j _; rfl
  have hleft_ne : ∀ e ∈ leftL, e.user ≠ sortedUserPerm m s₀ := by
    intro e he heq
    rw [List.mem_flatMap] at he
    rcases he with ⟨s, hs, hse⟩
    rw [List.mem_map] at hs
    rcases hs with ⟨j, _, rfl⟩
    have huser : e.user = sortedUserPerm m ⟨j.1, lt_trans j.2 s₀.2⟩ := by
      rcases List.mem_map.mp hse with ⟨k', _, rfl⟩
      rfl
    rw [huser] at heq
    have hinj := (sortedUserPerm m).injective heq
    have hval := congrArg Fin.val hinj
    dsimp at hval
    have := j.2
    omega
  have hright_ne : ∀ e ∈ rightL, e.user ≠ sortedUserPerm m s₀ := by
    intro e he heq
    rw [List.mem_flatMap] at he
    rcases he with ⟨s, hs, hse⟩
    rw [List.mem_map] at hs
    rcases hs with ⟨j, _, rfl⟩
    have huser : e.user = sortedUserPerm m ⟨s₀.1 + 1 + j.1, by omega⟩ := by
      rcases List.mem_map.mp hse with ⟨k', _, rfl⟩
      rfl
    rw [huser] at heq
    have hinj := (sortedUserPerm m).injective heq
    have hval := congrArg Fin.val hinj
    dsimp at hval
    omega
  have hmid_eq : ∀ e ∈ midL, e.user = sortedUserPerm m s₀ := by
    intro e he
    rcases List.mem_map.mp he with ⟨k', _, rfl⟩
    rfl
  constructor
  · intro hget
    have hmem_ne_left : ¬ k < leftL.length := by
      intro hlt
      have helem : (sortedClippedStream D mUB)[k] = leftL[k] := by
        simp only [hstream, List.append_assoc, List.getElem_append_left hlt]
      have hmem : leftL[k] ∈ leftL := List.getElem_mem hlt
      exact hleft_ne _ hmem (helem ▸ hget)
    have hmem_lt_mid : k < leftL.length + midL.length := by
      by_contra hge
      rw [not_lt] at hge
      have hlt_r : k - (leftL ++ midL).length < rightL.length := by
        rw [hstream] at hk
        simp only [List.length_append] at hk ⊢
        omega
      have helem : (sortedClippedStream D mUB)[k] = rightL[k - (leftL ++ midL).length] := by
        simp only [hstream]
        rw [List.getElem_append_right (by simp only [List.length_append]; omega)]
      have hmem : rightL[k - (leftL ++ midL).length] ∈ rightL := List.getElem_mem hlt_r
      exact hright_ne _ hmem (helem ▸ hget)
    have hk1 : pref ≤ k := by rw [← hpref_len]; exact Nat.le_of_not_lt hmem_ne_left
    have hk2 : k < pref + (f s₀).length := by
      change k < pref + midL.length
      rw [← hpref_len]
      exact hmem_lt_mid
    exact ⟨hk1, hk2⟩
  · rintro ⟨hk1, hk2⟩
    have hmid_eq_len : midL.length = (f s₀).length := rfl
    have hk_mid : k - leftL.length < midL.length := by rw [hpref_len, hmid_eq_len]; omega
    have hk_ge_left : leftL.length ≤ k := by rw [hpref_len]; exact hk1
    have helem : (sortedClippedStream D mUB)[k] = midL[k - leftL.length] := by
      simp only [hstream, List.append_assoc]
      rw [List.getElem_append_right hk_ge_left]
      rw [List.getElem_append_left hk_mid]
    rw [helem]
    exact hmid_eq _ (List.getElem_mem hk_mid)

/-- Number of entries contributed by user `ℓ₀` inside `wrapAroundArrays D mUB i`, proving that
each user appears in at most two (in fact consecutive) WrapAround arrays (`alg.tex:14`). -/
theorem wrapAround_user_at_most_two_arrays {L : ℕ} {m : Fin L → ℕ} (D : UserDatabase m)
    {mUB : ℕ} (hmUB : 0 < mUB) (ℓ₀ : Fin L) :
    ∃ i₀ : ℕ, ∀ i : Fin (wrapAroundArrayCount m mUB),
      (∃ e ∈ wrapAroundArrays D mUB i, e.user = ℓ₀) → i.1 = i₀ ∨ i.1 = i₀ + 1 := by
  let f := fun s : Fin L ↦ clippedUserEntries D mUB (sortedUserPerm m s)
  let s₀ : Fin L := (sortedUserPerm m).symm ℓ₀
  let pref : ℕ :=
    ∑ s ∈ Finset.univ.filter (fun s : Fin L ↦ s < s₀), (f s).length
  have hstream_elem : ∀ (k : ℕ) (hk : k < (sortedClippedStream D mUB).length),
      (sortedClippedStream D mUB)[k].user = ℓ₀ ↔
        pref ≤ k ∧ k < pref + min (m ℓ₀) mUB := by
    intro k hk
    have h := getElem_sortedClippedStream_eq D mUB s₀ k hk
    have hsu : sortedUserPerm m s₀ = ℓ₀ := Equiv.apply_symm_apply _ _
    dsimp only at h
    rw [hsu, length_clippedUserEntries] at h
    exact h
  refine ⟨pref / mUB, fun i ⟨e, he, heu⟩ ↦ ?_⟩
  rw [wrapAroundArrays_eq_slice D hmUB i] at he
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
  have hj_lt_drop : j < ((sortedClippedStream D mUB).drop (i.1 * mUB)).length := by
    simp only [List.length_take] at hj
    exact lt_of_lt_of_le hj (min_le_right _ _)
  have hk_lt : i.1 * mUB + j < (sortedClippedStream D mUB).length := by
    rw [List.length_drop] at hj_lt_drop
    omega
  have hj_lt : j < mUB := by
    simp only [List.length_take] at hj
    exact lt_of_lt_of_le hj (min_le_left _ _)
  have hget : (((sortedClippedStream D mUB).drop (i.1 * mUB)).take mUB)[j] =
      (sortedClippedStream D mUB)[i.1 * mUB + j] := by
    rw [List.getElem_take, List.getElem_drop]
  rw [hget] at heu
  have hrange := (hstream_elem (i.1 * mUB + j) hk_lt).mp heu
  have hmin : min (m ℓ₀) mUB ≤ mUB := min_le_right _ _
  have h1 : pref / mUB ≤ i.1 := by
    have hlt : pref < (i.1 + 1) * mUB := by nlinarith
    by_contra hc
    have hlt_div : i.1 + 1 ≤ pref / mUB := Nat.lt_of_not_le hc
    have hmul_le : (i.1 + 1) * mUB ≤ (pref / mUB) * mUB := Nat.mul_le_mul_right mUB hlt_div
    have hdiv_le : (pref / mUB) * mUB ≤ pref := Nat.div_mul_le_self _ _
    omega
  have h2 : i.1 ≤ pref / mUB + 1 := by
    have : i.1 * mUB < pref + mUB := by omega
    have hdiv : i.1 * mUB / mUB ≤ (pref + mUB - 1) / mUB := Nat.div_le_div_right (by omega)
    rw [Nat.mul_div_left _ hmUB] at hdiv
    have hsub : pref + mUB - 1 = pref + (mUB - 1) := by omega
    rw [hsub] at hdiv
    have hq : (pref + (mUB - 1)) / mUB ≤ pref / mUB + 1 := by
      rw [Nat.div_le_iff_le_mul_add_pred hmUB]
      have hdiv_mod := Nat.div_add_mod pref mUB
      have hmod : pref % mUB < mUB := Nat.mod_lt _ hmUB
      nlinarith
    exact hdiv.trans hq
  omega

end WrapAroundAlgorithm

section BestFitAlgorithm

/-- Candidate bin indices in Algorithm 2 (`\label{alg:bestfit}`, line 4):
`A = {i < L | mUB - w(A_i) ≥ r}`. -/
def bestFitCandidates {L : ℕ} (mUB r : ℕ) (bins : Fin L → BinArray L) : Finset (Fin L) :=
  Finset.univ.filter fun i ↦ r ≤ mUB - (bins i).length

/-- Index selected by `bestFitStep` when `cands` is nonempty. -/
noncomputable def bestFitChooseIdx {L : ℕ} (mUB r : ℕ) (bins : Fin L → BinArray L)
    (hc : (bestFitCandidates mUB r bins).Nonempty) : Fin L :=
  let cands := bestFitCandidates mUB r bins
  let maxFill := cands.sup' hc fun i ↦ (bins i).length
  let bestCands := cands.filter fun i ↦ (bins i).length = maxFill
  have hbc : bestCands.Nonempty := by
    obtain ⟨i, hi, himax⟩ := Finset.exists_mem_eq_sup' hc fun i ↦ (bins i).length
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, himax.symm⟩⟩
  bestCands.min' hbc

/-- Single step of Algorithm 2 (`\label{alg:bestfit}`, lines 4–6): pick the least index `j`
among candidates `i` with `mUB - w(bins i) ≥ xs.length` maximizing `w(bins i)`, and append `xs`
to `bins j`. -/
noncomputable def bestFitStep {L : ℕ} (mUB : ℕ) (bins : Fin L → BinArray L) (xs : BinArray L) :
    Fin L → BinArray L :=
  if hc : (bestFitCandidates mUB xs.length bins).Nonempty then
    let j := bestFitChooseIdx mUB xs.length bins hc
    fun i ↦ if i = j then bins j ++ xs else bins i
  else bins

lemma bestFitStep_eq_of_nonempty {L : ℕ} (mUB : ℕ) (bins : Fin L → BinArray L) (xs : BinArray L)
    (hc : (bestFitCandidates mUB xs.length bins).Nonempty) (i : Fin L) :
    bestFitStep mUB bins xs i =
      if i = bestFitChooseIdx mUB xs.length bins hc then
        bins (bestFitChooseIdx mUB xs.length bins hc) ++ xs
      else bins i := by
  simp [bestFitStep, hc]

lemma bestFitStep_eq_of_empty {L : ℕ} (mUB : ℕ) (bins : Fin L → BinArray L) (xs : BinArray L)
    (hc : ¬ (bestFitCandidates mUB xs.length bins).Nonempty) :
    bestFitStep mUB bins xs = bins := by
  dsimp [bestFitStep]
  exact dite_eq_right_iff.mpr fun h ↦ absurd h hc

/-- Intermediate bin state after processing `t` users (`0 ≤ t ≤ L`) in Algorithm 2. -/
noncomputable def bestFitBinsPrefix {L : ℕ} {m : Fin L → ℕ} (D : UserDatabase m) (mUB : ℕ)
    (t : ℕ) : Fin L → BinArray L :=
  (((List.finRange L).take t).map
      fun s ↦ clippedUserEntries D mUB (sortedUserPerm m s)).foldl
    (bestFitStep mUB) (fun _ ↦ [])

@[simp]
lemma bestFitBinsPrefix_zero {L : ℕ} {m : Fin L → ℕ} (D : UserDatabase m) (mUB : ℕ) :
    bestFitBinsPrefix D mUB 0 = fun _ ↦ [] := rfl

/-- Full `BestFit` execution across sorted users `0, ..., L-1` starting from `L` empty arrays
(`alg.tex:60-74`). -/
noncomputable def bestFitFinalBins {L : ℕ} {m : Fin L → ℕ} (D : UserDatabase m) (mUB : ℕ) :
    Fin L → BinArray L :=
  ((List.finRange L).map fun s ↦ clippedUserEntries D mUB (sortedUserPerm m s)).foldl
    (bestFitStep mUB) (fun _ ↦ [])

lemma bestFitFinalBins_eq_prefix {L : ℕ} {m : Fin L → ℕ} (D : UserDatabase m) (mUB : ℕ) :
    bestFitFinalBins D mUB = bestFitBinsPrefix D mUB L := by
  have htake : (List.finRange L).take L = List.finRange L :=
    List.take_of_length_le (by simp)
  dsimp [bestFitFinalBins, bestFitBinsPrefix]
  rw [htake]

private lemma bestFitBinsPrefix_succ_eq {L : ℕ} {m : Fin L → ℕ} (D : UserDatabase m) (mUB : ℕ)
    {t : ℕ} (ht_lt : t < L) :
    bestFitBinsPrefix D mUB (t + 1) =
      bestFitStep mUB (bestFitBinsPrefix D mUB t)
        (clippedUserEntries D mUB (sortedUserPerm m ⟨t, ht_lt⟩)) := by
  have hget : (List.finRange L)[t]? = some ⟨t, ht_lt⟩ := by
    rw [List.getElem?_eq_getElem (by simp only [List.length_finRange]; exact ht_lt)]
    simp
  have htake : (List.finRange L).take (t + 1) =
      (List.finRange L).take t ++ [⟨t, ht_lt⟩] := by
    rw [List.take_add_one, hget]
    rfl
  simp [bestFitBinsPrefix, htake, List.map_append, List.foldl_append]

/-- Invariant at step `t ≤ L`: at least `L - t` bins are empty, and all bins have length `≤ mUB`. -/
def BestFitInv {L : ℕ} (mUB t : ℕ) (bins : Fin L → BinArray L) : Prop :=
  (∀ i : Fin L, (bins i).length ≤ mUB) ∧
  (Finset.univ.filter fun i : Fin L ↦ bins i = []).card ≥ L - t

private lemma bestFitStep_inv {L : ℕ} {mUB t : ℕ} {bins : Fin L → BinArray L}
    (ht : t < L) (hinv : BestFitInv mUB t bins) {xs : BinArray L} (hxs : xs.length ≤ mUB) :
    BestFitInv mUB (t + 1) (bestFitStep mUB bins xs) := by
  rcases hinv with ⟨hlen, hempty⟩
  have hne : (Finset.univ.filter fun i : Fin L ↦ bins i = []).Nonempty :=
    Finset.card_pos.mp (by omega)
  obtain ⟨i₀, hi₀⟩ := hne
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₀
  have hc : (bestFitCandidates mUB xs.length bins).Nonempty := by
    refine ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    simp [hi₀, hxs]
  set j := bestFitChooseIdx mUB xs.length bins hc
  have hj_mem := Finset.min'_mem _ (by
    obtain ⟨i, hi, himax⟩ := Finset.exists_mem_eq_sup' hc fun i ↦ (bins i).length
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, himax.symm⟩⟩)
  have hj_cand : j ∈ bestFitCandidates mUB xs.length bins := (Finset.mem_filter.mp hj_mem).1
  have hj_fit : xs.length ≤ mUB - (bins j).length := (Finset.mem_filter.mp hj_cand).2
  have hstep_eq : ∀ i, bestFitStep mUB bins xs i = if i = j then bins j ++ xs else bins i :=
    fun i ↦ bestFitStep_eq_of_nonempty mUB bins xs hc i
  refine ⟨?_, ?_⟩
  · intro i
    rw [hstep_eq i]
    split_ifs
    · rw [List.length_append]
      have hj_le := hlen j
      omega
    · exact hlen i
  · have hsub : (Finset.univ.filter fun i : Fin L ↦ bins i = []).erase j ⊆
        Finset.univ.filter fun i : Fin L ↦ bestFitStep mUB bins xs i = [] := by
      intro i hi
      rw [Finset.mem_erase] at hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rw [hstep_eq i, ite_eq_right_iff.mpr fun heq ↦ absurd heq hi.1]
      exact hi.2
    have hcard_le : (Finset.univ.filter fun i : Fin L ↦ bins i = []).card - 1 ≤
        (Finset.univ.filter fun i : Fin L ↦ bestFitStep mUB bins xs i = []).card := by
      calc
        (Finset.univ.filter fun i : Fin L ↦ bins i = []).card - 1
            ≤ ((Finset.univ.filter fun i : Fin L ↦ bins i = []).erase j).card :=
          Finset.pred_card_le_card_erase
        _ ≤ _ := Finset.card_le_card hsub
    omega

lemma bestFitBinsPrefix_inv {L : ℕ} {m : Fin L → ℕ} (D : UserDatabase m) (mUB : ℕ)
    {t : ℕ} (ht : t ≤ L) :
    BestFitInv mUB t (bestFitBinsPrefix D mUB t) := by
  induction t with
  | zero =>
    refine ⟨fun _ ↦ by simp [bestFitBinsPrefix], ?_⟩
    simp [bestFitBinsPrefix]
  | succ t ih =>
    have ht_lt : t < L := by omega
    have ih' := ih (Nat.le_of_lt ht_lt)
    rw [bestFitBinsPrefix_succ_eq D mUB ht_lt]
    exact bestFitStep_inv ht_lt ih' (by rw [length_clippedUserEntries]; exact min_le_right _ _)

lemma length_bestFitFinalBins_le {L : ℕ} {m : Fin L → ℕ} (D : UserDatabase m) (mUB : ℕ)
    (i : Fin L) : (bestFitFinalBins D mUB i).length ≤ mUB := by
  rw [bestFitFinalBins_eq_prefix]
  exact (bestFitBinsPrefix_inv D mUB le_rfl).1 i

lemma sum_length_bestFitFinalBins {L : ℕ} {m : Fin L → ℕ} (D : UserDatabase m) (mUB : ℕ) :
    ∑ i : Fin L, (bestFitFinalBins D mUB i).length = clippedSampleSum m mUB := by
  have hstep_sum : ∀ (bins : Fin L → BinArray L) (xs : BinArray L),
      (Finset.univ.filter fun i : Fin L ↦ bins i = []).Nonempty →
      xs.length ≤ mUB →
      (∀ i, (bins i).length ≤ mUB) →
      ∑ i : Fin L, (bestFitStep mUB bins xs i).length =
        (∑ i : Fin L, (bins i).length) + xs.length := by
    intro bins xs ⟨i₀, hi₀⟩ hxs _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₀
    have hc : (bestFitCandidates mUB xs.length bins).Nonempty :=
      ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hi₀, hxs]⟩⟩
    set j := bestFitChooseIdx mUB xs.length bins hc
    have hstep_eq : ∀ i, bestFitStep mUB bins xs i = if i = j then bins j ++ xs else bins i :=
      fun i ↦ bestFitStep_eq_of_nonempty mUB bins xs hc i
    simp_rw [hstep_eq]
    rw [← Finset.add_sum_erase Finset.univ (fun i ↦ (if i = j then bins j ++ xs else bins i).length)
      (Finset.mem_univ j), ← Finset.add_sum_erase Finset.univ (fun i ↦ (bins i).length)
      (Finset.mem_univ j)]
    have hrest : ∑ i ∈ Finset.univ.erase j, (if i = j then bins j ++ xs else bins i).length =
        ∑ i ∈ Finset.univ.erase j, (bins i).length := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp [(Finset.mem_erase.mp hi).1]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, List.length_append, hrest]
    ring
  have hprefix : ∀ t ≤ L,
      ∑ i : Fin L, (bestFitBinsPrefix D mUB t i).length =
        ∑ s ∈ Finset.univ.filter (fun s : Fin L ↦ s.1 < t),
          min (m (sortedUserPerm m s)) mUB := by
    intro t ht
    induction t with
    | zero => simp [bestFitBinsPrefix]
    | succ t ih =>
      have ht_lt : t < L := by omega
      have hinv := bestFitBinsPrefix_inv D mUB (Nat.le_of_lt ht_lt)
      have hne : (Finset.univ.filter fun i : Fin L ↦ bestFitBinsPrefix D mUB t i = []).Nonempty :=
        Finset.card_pos.mp (by have := hinv.2; omega)
      have hlen_c : (clippedUserEntries D mUB (sortedUserPerm m ⟨t, ht_lt⟩)).length ≤ mUB := by
        rw [length_clippedUserEntries]
        exact min_le_right _ _
      rw [bestFitBinsPrefix_succ_eq D mUB ht_lt, hstep_sum _ _ hne hlen_c hinv.1,
        ih (Nat.le_of_lt ht_lt), length_clippedUserEntries]
      have hpart : (Finset.univ.filter fun s : Fin L ↦ s.1 < t + 1) =
          insert ⟨t, ht_lt⟩ (Finset.univ.filter fun s : Fin L ↦ s.1 < t) := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      rw [hpart, Finset.sum_insert (by simp)]
      ring
  rw [bestFitFinalBins_eq_prefix, hprefix L le_rfl]
  have huniv : (Finset.univ.filter fun s : Fin L ↦ s.1 < L) = Finset.univ := by
    ext s; simp
  rw [huniv, clippedSampleSum_def]
  exact Equiv.sum_comp (sortedUserPerm m) (fun ℓ ↦ min (m ℓ) mUB)

/-- Indices of non-empty bins returned by `BestFit` (`alg.tex:70`). -/
noncomputable def bestFitNonEmptyFinset {L : ℕ} {m : Fin L → ℕ} (D : UserDatabase m) (mUB : ℕ) :
    Finset (Fin L) :=
  Finset.univ.filter fun i ↦ 0 < (bestFitFinalBins D mUB i).length

/-- Number of non-empty arrays `Kbar` returned by `BestFit` (`alg.tex:24, 70`). -/
noncomputable def bestFitArrayCount {L : ℕ} {m : Fin L → ℕ} (D : UserDatabase m) (mUB : ℕ) : ℕ :=
  (bestFitNonEmptyFinset D mUB).card

lemma bestFitArrayCount_def {L : ℕ} {m : Fin L → ℕ} (D : UserDatabase m) (mUB : ℕ) :
    bestFitArrayCount D mUB = (bestFitNonEmptyFinset D mUB).card := rfl

lemma bestFitArrayCount_le_users {L : ℕ} {m : Fin L → ℕ} (D : UserDatabase m) (mUB : ℕ) :
    bestFitArrayCount D mUB ≤ L := by
  rw [bestFitArrayCount_def]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin L)

/-- Proof that `K ≤ Kbar` (`alg.tex:24`), i.e., `wrapAroundArrayCount m mUB ≤ bestFitArrayCount`
whenever `mUB > 0`. Indeed `∑ min(m_ℓ, mUB) = ∑_{i ∈ Kbar} w(A_i) ≤ Kbar * mUB`. -/
theorem wrapAroundArrayCount_le_bestFitArrayCount {L : ℕ} {m : Fin L → ℕ} (D : UserDatabase m)
    {mUB : ℕ} (hmUB : 0 < mUB) :
    wrapAroundArrayCount m mUB ≤ bestFitArrayCount D mUB := by
  have hsum : clippedSampleSum m mUB ≤ bestFitArrayCount D mUB * mUB := by
    rw [← sum_length_bestFitFinalBins D mUB]
    calc
      ∑ i : Fin L, (bestFitFinalBins D mUB i).length
          = ∑ i ∈ bestFitNonEmptyFinset D mUB, (bestFitFinalBins D mUB i).length := by
            refine (Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_).symm
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hi
            exact hi
      _ ≤ ∑ _i ∈ bestFitNonEmptyFinset D mUB, mUB :=
          Finset.sum_le_sum fun i _ ↦ length_bestFitFinalBins_le D mUB i
      _ = bestFitArrayCount D mUB * mUB := by
          simp [bestFitArrayCount_def]
  rw [wrapAroundArrayCount_def, Nat.div_le_iff_le_mul_add_pred hmUB]
  calc
    clippedSampleSum m mUB ≤ bestFitArrayCount D mUB * mUB := hsum
    _ = mUB * bestFitArrayCount D mUB := mul_comm _ _
    _ ≤ mUB * bestFitArrayCount D mUB + (mUB - 1) := Nat.le_add_right _ _

lemma bestFitArrayCount_pos {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ)
    (D : UserDatabase m) {mUB : ℕ} (hmUB : 0 < mUB) :
    0 < bestFitArrayCount D mUB := by
  have hsum_pos : 0 < clippedSampleSum m mUB := by
    let idx0 : Fin L := ⟨0, hL⟩
    have h0 : 0 < min (m idx0) mUB := lt_min (hm idx0) hmUB
    have hle : min (m idx0) mUB ≤ ∑ ℓ : Fin L, min (m ℓ) mUB :=
      Finset.single_le_sum (f := fun ℓ ↦ min (m ℓ) mUB)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ idx0)
    exact lt_of_lt_of_le h0 hle
  by_contra h0
  rw [not_lt, Nat.le_zero] at h0
  have he : ∀ i : Fin L, (bestFitFinalBins D mUB i).length = 0 := by
    intro i
    by_contra hi
    have hmem : i ∈ bestFitNonEmptyFinset D mUB :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hi⟩
    have hpos := Finset.card_pos.mpr ⟨i, hmem⟩
    rw [← bestFitArrayCount_def, h0] at hpos
    omega
  have hsum0 := sum_length_bestFitFinalBins D mUB
  simp [he] at hsum0
  omega

/-- User-level bin uniqueness in `BestFit` (`alg.tex:24`): every user `ℓ` has all its entries
stored in at most one bin `j : Fin L`. Moreover, the sequence of bin fills `(bins i).length` and
the chosen bin index `j` for each step depend ONLY on user counts `m`, NOT on data values `D`! -/
theorem bestFit_user_unique_bin {L : ℕ} {m : Fin L → ℕ} (D : UserDatabase m) (mUB : ℕ)
    (ℓ₀ : Fin L) :
    ∃ j₀ : Fin L, ∀ i : Fin L,
      (∃ e ∈ bestFitFinalBins D mUB i, e.user = ℓ₀) → i = j₀ := by
  have huser_step : ∀ (bins : Fin L → BinArray L) (xs : BinArray L)
      (ℓ : Fin L),
      (∀ e ∈ xs, e.user = ℓ) →
      (∀ i, ∀ e ∈ bins i, e.user ≠ ℓ) →
      ∃ j₀ : Fin L, ∀ i, (∃ e ∈ bestFitStep mUB bins xs i, e.user = ℓ) → i = j₀ := by
    intro bins xs ℓ hxs hnone
    by_cases hc : (bestFitCandidates mUB xs.length bins).Nonempty
    · set j := bestFitChooseIdx mUB xs.length bins hc
      refine ⟨j, fun i ⟨e, he, heu⟩ ↦ ?_⟩
      rw [bestFitStep_eq_of_nonempty mUB bins xs hc i] at he
      by_cases hij : i = j
      · exact hij
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij] at he
        exact absurd heu (hnone i e he)
    · refine ⟨ℓ, fun i ⟨e, he, heu⟩ ↦ ?_⟩
      rw [bestFitStep_eq_of_empty mUB bins xs hc] at he
      exact absurd heu (hnone i e he)
  let s₀ : Fin L := (sortedUserPerm m).symm ℓ₀
  have hprefix : ∀ t ≤ L,
      (∀ i : Fin L, ∀ e ∈ bestFitBinsPrefix D mUB t i,
        ∃ s : Fin L, s.1 < t ∧ e.user = sortedUserPerm m s) ∧
      (t > s₀.1 → ∃ j₀ : Fin L, ∀ i : Fin L,
        (∃ e ∈ bestFitBinsPrefix D mUB t i, e.user = ℓ₀) → i = j₀) := by
    intro t ht
    induction t with
    | zero =>
      refine ⟨fun i e he ↦ by simp [bestFitBinsPrefix] at he, fun h ↦ by omega⟩
    | succ t ih =>
      have ht_lt : t < L := by omega
      obtain ⟨ih_mem, ih_uniq⟩ := ih (Nat.le_of_lt ht_lt)
      have hxs_user : ∀ e ∈ clippedUserEntries D mUB (sortedUserPerm m ⟨t, ht_lt⟩),
          e.user = sortedUserPerm m ⟨t, ht_lt⟩ := by
        intro e he
        rcases List.mem_map.mp he with ⟨j, _, rfl⟩
        rfl
      refine ⟨?_, ?_⟩
      · intro i e he
        rw [bestFitBinsPrefix_succ_eq D mUB ht_lt] at he
        by_cases hc : (bestFitCandidates mUB
            (clippedUserEntries D mUB (sortedUserPerm m ⟨t, ht_lt⟩)).length
            (bestFitBinsPrefix D mUB t)).Nonempty
        · rw [bestFitStep_eq_of_nonempty _ _ _ hc i] at he
          split_ifs at he
          · rw [List.mem_append] at he
            rcases he with he_old | he_new
            · obtain ⟨s, hs, hsu⟩ := ih_mem _ e he_old
              exact ⟨s, Nat.lt_succ_of_lt hs, hsu⟩
            · exact ⟨⟨t, ht_lt⟩, Nat.lt_succ_self t, hxs_user e he_new⟩
          · obtain ⟨s, hs, hsu⟩ := ih_mem i e he
            exact ⟨s, Nat.lt_succ_of_lt hs, hsu⟩
        · rw [bestFitStep_eq_of_empty _ _ _ hc] at he
          obtain ⟨s, hs, hsu⟩ := ih_mem i e he
          exact ⟨s, Nat.lt_succ_of_lt hs, hsu⟩
      · intro hgt
        rw [bestFitBinsPrefix_succ_eq D mUB ht_lt]
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hgt) with hlt | heq_t
        · obtain ⟨j₀, hj₀⟩ := ih_uniq hlt
          have hne_user : sortedUserPerm m ⟨t, ht_lt⟩ ≠ ℓ₀ := by
            intro heq
            have hinv := congrArg (sortedUserPerm m).symm heq
            simp only [Equiv.symm_apply_apply] at hinv
            have hval := congrArg Fin.val hinv
            change t = s₀.1 at hval
            omega
          refine ⟨j₀, fun i ⟨e, he, heu⟩ ↦ hj₀ i ⟨e, ?_, heu⟩⟩
          by_cases hc : (bestFitCandidates mUB
              (clippedUserEntries D mUB (sortedUserPerm m ⟨t, ht_lt⟩)).length
              (bestFitBinsPrefix D mUB t)).Nonempty
          · rw [bestFitStep_eq_of_nonempty _ _ _ hc i] at he
            split_ifs at he with hij
            · rw [List.mem_append] at he
              rcases he with he_old | he_new
              · exact hij ▸ he_old
              · exact absurd ((hxs_user e he_new).symm.trans heu) hne_user
            · exact he
          · rw [bestFitStep_eq_of_empty _ _ _ hc] at he
            exact he
        · have hnone : ∀ i : Fin L, ∀ e ∈ bestFitBinsPrefix D mUB t i, e.user ≠ ℓ₀ := by
            intro i e he heu
            obtain ⟨s, hs, hsu⟩ := ih_mem i e he
            rw [hsu] at heu
            have hinv := congrArg (sortedUserPerm m).symm heu
            simp only [Equiv.symm_apply_apply] at hinv
            have hval := congrArg Fin.val hinv
            change s.1 = s₀.1 at hval
            omega
          have hxs_eq : sortedUserPerm m ⟨t, ht_lt⟩ = ℓ₀ := by
            have : (⟨t, ht_lt⟩ : Fin L) = s₀ := by ext; exact heq_t.symm
            rw [this]
            simp [s₀]
          exact huser_step (bestFitBinsPrefix D mUB t)
            (clippedUserEntries D mUB (sortedUserPerm m ⟨t, ht_lt⟩)) ℓ₀
            (fun e he ↦ (hxs_user e he).trans hxs_eq) hnone
  rw [bestFitFinalBins_eq_prefix]
  exact (hprefix L le_rfl).2 s₀.2

private lemma bestFitChooseIdx_congr {L : ℕ} {mUB r₁ r₂ : ℕ} {b₁ b₂ : Fin L → BinArray L}
    (hr : r₁ = r₂) (hb : ∀ i, (b₁ i).length = (b₂ i).length)
    (hc₁ : (bestFitCandidates mUB r₁ b₁).Nonempty)
    (hc₂ : (bestFitCandidates mUB r₂ b₂).Nonempty) :
    bestFitChooseIdx mUB r₁ b₁ hc₁ = bestFitChooseIdx mUB r₂ b₂ hc₂ := by
  have hcands : bestFitCandidates mUB r₁ b₁ = bestFitCandidates mUB r₂ b₂ := by
    ext i; simp [bestFitCandidates, hr, hb i]
  subst hr
  simp only [bestFitChooseIdx]
  have hsup : (bestFitCandidates mUB r₁ b₁).sup' hc₁ (fun i ↦ (b₁ i).length) =
      (bestFitCandidates mUB r₁ b₂).sup' hc₂ (fun i ↦ (b₂ i).length) := by
    simp only [hcands]
    refine Finset.sup'_congr hc₂ rfl fun i _ ↦ hb i
  have hfilter :
      (bestFitCandidates mUB r₁ b₁).filter
        (fun i ↦ (b₁ i).length =
          (bestFitCandidates mUB r₁ b₁).sup' hc₁ (fun i ↦ (b₁ i).length)) =
      (bestFitCandidates mUB r₁ b₂).filter
        (fun i ↦ (b₂ i).length =
          (bestFitCandidates mUB r₁ b₂).sup' hc₂ (fun i ↦ (b₂ i).length)) := by
    ext i
    simp only [Finset.mem_filter]
    constructor
    · intro ⟨hi, heq⟩
      have heq' : (b₂ i).length =
          (bestFitCandidates mUB r₁ b₁).sup' hc₁ (fun i ↦ (b₁ i).length) := by
        rw [← hb i, heq]
      exact ⟨hcands ▸ hi, heq'.trans hsup⟩
    · intro ⟨hi, heq⟩
      have heq' : (b₁ i).length =
          (bestFitCandidates mUB r₁ b₂).sup' hc₂ (fun i ↦ (b₂ i).length) := by
        rw [hb i, heq]
      exact ⟨hcands.symm ▸ hi, heq'.trans hsup.symm⟩
  congr 1

private lemma list_forall₂_append {α : Type*} {R : α → α → Prop} {l₁ l₂ m₁ m₂ : List α}
    (hl : List.Forall₂ R l₁ l₂) (hm : List.Forall₂ R m₁ m₂) :
    List.Forall₂ R (l₁ ++ m₁) (l₂ ++ m₂) := by
  induction hl with
  | nil => exact hm
  | cons ha _ ih => exact List.Forall₂.cons ha ih

/-- Key structural invariance of `BestFit`: because bin selection depends solely on user counts `m`
(and sorted order), two databases `D₁, D₂` with the same `m` produce identical bin lengths,
identical non-empty bin finset, identical `Kbar`, and identical user assignments in every bin! -/
lemma bestFit_structure_independent_of_data {L : ℕ} {m : Fin L → ℕ}
    (D₁ D₂ : UserDatabase m) (mUB : ℕ) (ℓ₀ : Fin L) (huser : ∀ ℓ, ℓ ≠ ℓ₀ → D₁ ℓ = D₂ ℓ) :
    (∀ i : Fin L,
      List.Forall₂ (fun e₁ e₂ : ArrayEntry L ↦
        e₁.user = e₂.user ∧ (e₁.user ≠ ℓ₀ → e₁.value = e₂.value))
        (bestFitFinalBins D₁ mUB i) (bestFitFinalBins D₂ mUB i)) ∧
    bestFitArrayCount D₁ mUB = bestFitArrayCount D₂ mUB := by
  have hrel_step : ∀ (b₁ b₂ : Fin L → BinArray L) (x₁ x₂ : BinArray L),
      (∀ i, List.Forall₂ (fun e₁ e₂ : ArrayEntry L ↦
        e₁.user = e₂.user ∧ (e₁.user ≠ ℓ₀ → e₁.value = e₂.value)) (b₁ i) (b₂ i)) →
      List.Forall₂ (fun e₁ e₂ : ArrayEntry L ↦
        e₁.user = e₂.user ∧ (e₁.user ≠ ℓ₀ → e₁.value = e₂.value)) x₁ x₂ →
      ∀ i, List.Forall₂ (fun e₁ e₂ : ArrayEntry L ↦
        e₁.user = e₂.user ∧ (e₁.user ≠ ℓ₀ → e₁.value = e₂.value))
        (bestFitStep mUB b₁ x₁ i) (bestFitStep mUB b₂ x₂ i) := by
    intro b₁ b₂ x₁ x₂ hb hx i
    have hlen_b : ∀ k, (b₁ k).length = (b₂ k).length := fun k ↦ (hb k).length_eq
    have hlen_x : x₁.length = x₂.length := hx.length_eq
    have hcands : bestFitCandidates mUB x₁.length b₁ = bestFitCandidates mUB x₂.length b₂ := by
      ext k; simp [bestFitCandidates, hlen_b k, hlen_x]
    by_cases hc₁ : (bestFitCandidates mUB x₁.length b₁).Nonempty
    · have hc₂ : (bestFitCandidates mUB x₂.length b₂).Nonempty := hcands ▸ hc₁
      rw [bestFitStep_eq_of_nonempty mUB b₁ x₁ hc₁ i, bestFitStep_eq_of_nonempty mUB b₂ x₂ hc₂ i]
      have hj : bestFitChooseIdx mUB x₁.length b₁ hc₁ = bestFitChooseIdx mUB x₂.length b₂ hc₂ :=
        bestFitChooseIdx_congr hlen_x hlen_b hc₁ hc₂
      rw [hj]
      split_ifs
      · exact list_forall₂_append (hb _) hx
      · exact hb i
    · have hc₂ : ¬ (bestFitCandidates mUB x₂.length b₂).Nonempty := hcands ▸ hc₁
      rw [bestFitStep_eq_of_empty mUB b₁ x₁ hc₁, bestFitStep_eq_of_empty mUB b₂ x₂ hc₂]
      exact hb i
  have hprefix : ∀ t ≤ L, ∀ i : Fin L,
      List.Forall₂ (fun e₁ e₂ : ArrayEntry L ↦
        e₁.user = e₂.user ∧ (e₁.user ≠ ℓ₀ → e₁.value = e₂.value))
        (bestFitBinsPrefix D₁ mUB t i) (bestFitBinsPrefix D₂ mUB t i) := by
    intro t ht
    induction t with
    | zero => intro i; simp [bestFitBinsPrefix]
    | succ t ih =>
      have ht_lt : t < L := by omega
      rw [bestFitBinsPrefix_succ_eq D₁ mUB ht_lt, bestFitBinsPrefix_succ_eq D₂ mUB ht_lt]
      refine hrel_step _ _ _ _ (ih (Nat.le_of_lt ht_lt)) ?_
      simp only [clippedUserEntries, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      refine List.forall₂_iff_get.mpr ⟨rfl, fun k hk1 _ ↦ ?_⟩
      simp only [true_and]
      intro hne
      exact congrFun (huser _ hne) _
  have hfinal : ∀ i : Fin L,
      List.Forall₂ (fun e₁ e₂ : ArrayEntry L ↦
        e₁.user = e₂.user ∧ (e₁.user ≠ ℓ₀ → e₁.value = e₂.value))
        (bestFitFinalBins D₁ mUB i) (bestFitFinalBins D₂ mUB i) := by
    intro i
    rw [bestFitFinalBins_eq_prefix, bestFitFinalBins_eq_prefix]
    exact hprefix L le_rfl i
  refine ⟨hfinal, ?_⟩
  simp only [bestFitArrayCount_def, bestFitNonEmptyFinset]
  congr 1
  ext i
  simp [(hfinal i).length_eq]

/-- Canonical `Fin (bestFitArrayCount D mUB)` enumeration of the nonempty BestFit arrays
`A_1, ..., A_{\overline{K}}` in increasing bin index order (`alg.tex:70`). -/
noncomputable def bestFitArrays {L : ℕ} {m : Fin L → ℕ} (D : UserDatabase m) (mUB : ℕ) :
    Fin (bestFitArrayCount D mUB) → BinArray L :=
  fun i ↦
    bestFitFinalBins D mUB
      ((bestFitNonEmptyFinset D mUB).orderEmbOfFin (bestFitArrayCount_def D mUB).symm i)

lemma bestFitArrays_apply {L : ℕ} {m : Fin L → ℕ} (D : UserDatabase m) (mUB : ℕ)
    (i : Fin (bestFitArrayCount D mUB)) :
    bestFitArrays D mUB i = bestFitFinalBins D mUB
      ((bestFitNonEmptyFinset D mUB).orderEmbOfFin (bestFitArrayCount_def D mUB).symm i) :=
  rfl

lemma bestFitArrays_fill_pos {L : ℕ} {m : Fin L → ℕ} (D : UserDatabase m) (mUB : ℕ)
    (i : Fin (bestFitArrayCount D mUB)) :
    0 < (bestFitArrays D mUB i).length := by
  have hmem :
      ((bestFitNonEmptyFinset D mUB).orderEmbOfFin (bestFitArrayCount_def D mUB).symm i) ∈
        bestFitNonEmptyFinset D mUB :=
    Finset.orderEmbOfFin_mem _ _ _
  exact (Finset.mem_filter.mp hmem).2

lemma bestFitArrays_fill_le {L : ℕ} {m : Fin L → ℕ} (D : UserDatabase m) (mUB : ℕ)
    (i : Fin (bestFitArrayCount D mUB)) :
    (bestFitArrays D mUB i).length ≤ mUB :=
  length_bestFitFinalBins_le D mUB _

lemma bestFitFinalBins_mem_bounded {L : ℕ} {m : Fin L → ℕ} {U : ℝ} {D : UserDatabase m}
    (hD : InBoundedRange U D) (mUB : ℕ) (i : Fin L) :
    ∀ e ∈ bestFitFinalBins D mUB i, e.value ∈ Set.Icc 0 U := by
  have hprefix : ∀ t ≤ L, ∀ k : Fin L,
      ∀ e ∈ bestFitBinsPrefix D mUB t k, e.value ∈ Set.Icc 0 U := by
    intro t ht
    induction t with
    | zero => intro k e he; simp [bestFitBinsPrefix] at he
    | succ t ih =>
      have ht_lt : t < L := by omega
      intro k e he
      rw [bestFitBinsPrefix_succ_eq D mUB ht_lt] at he
      by_cases hc : (bestFitCandidates mUB
          (clippedUserEntries D mUB (sortedUserPerm m ⟨t, ht_lt⟩)).length
          (bestFitBinsPrefix D mUB t)).Nonempty
      · rw [bestFitStep_eq_of_nonempty _ _ _ hc k] at he
        split_ifs at he
        · rw [List.mem_append] at he
          rcases he with he_old | he_new
          · exact ih (Nat.le_of_lt ht_lt) _ e he_old
          · exact (mem_clippedUserEntries hD mUB (sortedUserPerm m ⟨t, ht_lt⟩) e he_new).2
        · exact ih (Nat.le_of_lt ht_lt) k e he
      · rw [bestFitStep_eq_of_empty _ _ _ hc] at he
        exact ih (Nat.le_of_lt ht_lt) k e he
  rw [bestFitFinalBins_eq_prefix]
  exact hprefix L le_rfl i

lemma bestFitArrays_mem_bounded {L : ℕ} {m : Fin L → ℕ} {U : ℝ} {D : UserDatabase m}
    (hD : InBoundedRange U D) (mUB : ℕ) (i : Fin (bestFitArrayCount D mUB)) :
    ∀ e ∈ bestFitArrays D mUB i, e.value ∈ Set.Icc 0 U :=
  bestFitFinalBins_mem_bounded hD mUB _

lemma wrapAroundArrays_mem_bounded {L : ℕ} {m : Fin L → ℕ} {U : ℝ} {D : UserDatabase m}
    (hD : InBoundedRange U D) {mUB : ℕ} (hmUB : 0 < mUB) (i : Fin (wrapAroundArrayCount m mUB)) :
    ∀ e ∈ wrapAroundArrays D mUB i, e.value ∈ Set.Icc 0 U := by
  intro e he
  rw [wrapAroundArrays_eq_slice D hmUB i] at he
  exact mem_sortedClippedStream_bounded hD mUB e
    (List.mem_of_mem_drop (List.mem_of_mem_take he))

lemma bestFitArrays_user_unique {L : ℕ} {m : Fin L → ℕ} (D : UserDatabase m) (mUB : ℕ)
    (ℓ₀ : Fin L) :
    ∃ j₀ : Fin L, ∀ i : Fin (bestFitArrayCount D mUB),
      (∃ e ∈ bestFitArrays D mUB i, e.user = ℓ₀) →
        ((bestFitNonEmptyFinset D mUB).orderEmbOfFin (bestFitArrayCount_def D mUB).symm i) = j₀ :=
  let ⟨j₀, hj₀⟩ := bestFit_user_unique_bin D mUB ℓ₀
  ⟨j₀, fun _ h ↦ hj₀ _ h⟩

end BestFitAlgorithm

end Papers.arxiv_2401_15906
