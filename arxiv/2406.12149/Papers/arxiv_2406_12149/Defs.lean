module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yichuan Wang, "Tight Streaming Lower Bounds
   for Deterministic Approximate Counting", arXiv:2406.12149, https://arxiv.org/abs/2406.12149,
   DOI: https://doi.org/10.1145/3821634. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import PaperLib.Computability.Circuit.BranchingProgram

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Foundations for Approximate Counting, Heavy Hitters, and Quantile Sketch

Foundational definitions, streaming-to-ROBP reductions, canonical witnesses, and extremal
error/width quantities for deterministic read-once branching programs
(`PaperLib.Computability.ROBP`) and single-pass deterministic streaming algorithms
(`Cslib.Streaming.Algorithm`) in `arXiv:2406.12149`:

1. **Counting primitives**: `binaryWeight`, `letterFreq`, and `parallelCoordCount`.
2. **Approximate counting problems**: `approxCountRel`, `ComputesApproxCount`,
   `StreamComputesApproxCount`, `approxCountKRel`, `ComputesApproxCountK`,
   `StreamComputesApproxCountK`, `approxCountParallelRel`, `ComputesApproxCountParallel`,
   `StreamComputesApproxCountParallel`, canonical reductions to ROBPs (both `[Fintype S]` and
   `SpaceLE`), error monotonicity, alphabet restriction, and equivalences with `k = 2` and `k = 1`.
3. **Minimal error and minimal width**: `minApproxCountError`, `minApproxCountKWidth`,
   concrete ROBP witnesses (`constMidpointROBP`, `exactKCounterROBP`), and minimum attainment.
4. **Heavy hitters and quantile sketch**: `HeavyHittersRel`, `ComputesHeavyHitters`,
   `StreamComputesHeavyHitters`, `streamRank`, `ROBPComputesQuantile`, `StreamComputesQuantile`,
   and concrete exact streaming witnesses.
5. **Open problems**: `KParallelLinearBaseWidthConj`, `HeavyHittersListOnlyRel`, and
   `HeavyHittersListOnlyConj`.
-/

public section

namespace Papers.arxiv_2406_12149

open PaperLib.Computability

universe w w'

/-! ### 1. Counting Primitives -/

section CountingPrimitives

/-- Binary Hamming weight of `x : Fin n → Fin 2`, defined as `∑ i : Fin n, (x i : ℕ)`. -/
def binaryWeight {n : ℕ} (x : Fin n → Fin 2) : ℕ :=
  ∑ i : Fin n, (x i : ℕ)

/-- Sum formula for `binaryWeight`. -/
lemma binaryWeight_eq_sum {n : ℕ} (x : Fin n → Fin 2) :
    binaryWeight x = ∑ i : Fin n, (x i : ℕ) := by
  rfl

/-- The binary Hamming weight of `x : Fin n → Fin 2` equals the number of coordinates equal
to `1`. -/
theorem binaryWeight_eq_card_filter {n : ℕ} (x : Fin n → Fin 2) :
    binaryWeight x = (Finset.univ.filter fun i : Fin n ↦ x i = 1).card := by
  rw [binaryWeight, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : x i = 1
  · simp [h]
  · have h0 : x i = 0 :=
      Fin.ext (by have hi := (x i).2; have h1 : (x i).1 ≠ 1 := fun hv ↦ h (Fin.ext hv); omega)
    simp [h0]

/-- The binary Hamming weight of `x : Fin n → Fin 2` is at most `n`. -/
theorem binaryWeight_le {n : ℕ} (x : Fin n → Fin 2) : binaryWeight x ≤ n := by
  rw [binaryWeight_eq_card_filter]
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_fin n)

/-- Binary weight of the all-zero word is `0`. -/
@[simp]
lemma binaryWeight_zero (n : ℕ) : binaryWeight (fun _ : Fin n ↦ (0 : Fin 2)) = 0 := by
  simp [binaryWeight]

/-- Binary weight of the all-one word is `n`. -/
@[simp]
lemma binaryWeight_one (n : ℕ) : binaryWeight (fun _ : Fin n ↦ (1 : Fin 2)) = n := by
  simp [binaryWeight]

/-- Frequency of letter `j : Fin k` in `x : Fin n → Fin k`. -/
def letterFreq {k n : ℕ} (j : Fin k) (x : Fin n → Fin k) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ x i = j).card

/-- Characterization of `letterFreq` as the cardinality of the matching-coordinate filter. -/
lemma letterFreq_eq_card_filter {k n : ℕ} (j : Fin k) (x : Fin n → Fin k) :
    letterFreq j x = (Finset.univ.filter fun i : Fin n ↦ x i = j).card := by
  rfl

/-- The frequency of any letter `j : Fin k` in `x : Fin n → Fin k` is at most `n`. -/
theorem letterFreq_le {k n : ℕ} (j : Fin k) (x : Fin n → Fin k) : letterFreq j x ≤ n := by
  rw [letterFreq]
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_fin n)

/-- The letter frequencies of `x : Fin n → Fin k` across all `j : Fin k` sum to `n`. -/
theorem sum_letterFreq_eq {k n : ℕ} (x : Fin n → Fin k) :
    ∑ j : Fin k, letterFreq j x = n := by
  simp only [letterFreq, Finset.card_filter]
  rw [Finset.sum_comm]
  simp

/-- For a binary string `x : Fin n → Fin 2`, the frequency of `1` equals `binaryWeight x`. -/
@[simp, grind =]
lemma letterFreq_one_fin_two {n : ℕ} (x : Fin n → Fin 2) :
    letterFreq 1 x = binaryWeight x := by
  rw [letterFreq, binaryWeight_eq_card_filter]

/-- For a binary string `x : Fin n → Fin 2`, the frequency of `0` equals `n - binaryWeight x`. -/
@[simp, grind =]
lemma letterFreq_zero_fin_two {n : ℕ} (x : Fin n → Fin 2) :
    letterFreq 0 x = n - binaryWeight x := by
  have hsum := sum_letterFreq_eq x
  rw [Fin.sum_univ_two, letterFreq_one_fin_two] at hsum
  omega

/-- Embedding the alphabet `Fin k'` into `Fin k` along `Fin.castLE hk` preserves letter
frequencies. -/
@[simp, grind =]
lemma letterFreq_comp_castLE {k k' n : ℕ} (hk : k' ≤ k) (j : Fin k') (x : Fin n → Fin k') :
    letterFreq (Fin.castLE hk j) (Fin.castLE hk ∘ x) = letterFreq j x := by
  simp [letterFreq]

/-- Number of `1` entries in coordinate `j : Fin k` of `x : Fin n → Fin k → Fin 2`. -/
def parallelCoordCount {k n : ℕ} (j : Fin k) (x : Fin n → Fin k → Fin 2) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ x i j = 1).card

/-- Characterization of `parallelCoordCount` as the matching-coordinate filter cardinality. -/
lemma parallelCoordCount_eq_card_filter {k n : ℕ} (j : Fin k) (x : Fin n → Fin k → Fin 2) :
    parallelCoordCount j x = (Finset.univ.filter fun i : Fin n ↦ x i j = 1).card := by
  rfl

/-- The count of `1` entries in coordinate `j` of `x : Fin n → Fin k → Fin 2` is at most `n`. -/
theorem parallelCoordCount_le {k n : ℕ} (j : Fin k) (x : Fin n → Fin k → Fin 2) :
    parallelCoordCount j x ≤ n := by
  rw [parallelCoordCount]
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_fin n)

/-- Coordinatewise `parallelCoordCount j x` agrees with `binaryWeight` of the `j`-th projection. -/
lemma parallelCoordCount_eq_binaryWeight {k n : ℕ} (j : Fin k) (x : Fin n → Fin k → Fin 2) :
    parallelCoordCount j x = binaryWeight (fun i ↦ x i j) := by
  rw [parallelCoordCount, binaryWeight_eq_card_filter]

end CountingPrimitives

/-! ### 2. Approximate Counting Problems, Streaming Reductions, and Equivalences -/

section ApproximateCountingProblems

/-- Input-output relation for `{0, 1}`-approximate counting on length-`n` binary strings with
additive error at most `Δ`. -/
def approxCountRel (n : ℕ) (Δ : ℝ) (x : Fin n → Fin 2) (est : ℝ) : Prop :=
  |est - (binaryWeight x : ℝ)| ≤ Δ

/-- Pointwise characterization of `approxCountRel`. -/
@[simp, grind =]
lemma approxCountRel_iff {n : ℕ} {Δ : ℝ} {x : Fin n → Fin 2} {est : ℝ} :
    approxCountRel n Δ x est ↔ |est - (binaryWeight x : ℝ)| ≤ Δ := Iff.rfl

/-- An ROBP `P` computes `{0, 1}`-approximate counting on length `n` with additive error `Δ` if it
computes `approxCountRel n Δ`. -/
def ComputesApproxCount (n : ℕ) (Δ : ℝ) (P : ROBP.{0, 0, w} n (Fin 2) ℝ) : Prop :=
  P.ComputesRel (approxCountRel n Δ)

/-- Pointwise characterization of `ComputesApproxCount`. -/
@[grind =]
lemma computesApproxCount_iff {n : ℕ} {Δ : ℝ} {P : ROBP.{0, 0, w} n (Fin 2) ℝ} :
    ComputesApproxCount n Δ P ↔ ∀ x, |P.run x - (binaryWeight x : ℝ)| ≤ Δ :=
  P.computesRel_iff

/-- A deterministic streaming algorithm `A` solves `{0, 1}`-approximate counting on length `n`
with error `Δ` if running `A` on `List.ofFn x` satisfies `approxCountRel n Δ x` for all `x`. -/
def StreamComputesApproxCount (n : ℕ) (Δ : ℝ) {S : Type w}
    (A : Cslib.Streaming.Algorithm S (Fin 2) ℝ) : Prop :=
  ∀ x : Fin n → Fin 2, approxCountRel n Δ x (A.run (List.ofFn x))

/-- Pointwise characterization of `StreamComputesApproxCount`. -/
@[grind =]
lemma streamComputesApproxCount_iff {n : ℕ} {Δ : ℝ} {S : Type w}
    {A : Cslib.Streaming.Algorithm S (Fin 2) ℝ} :
    StreamComputesApproxCount n Δ A ↔
      ∀ x : Fin n → Fin 2, |A.run (List.ofFn x) - (binaryWeight x : ℝ)| ≤ Δ := Iff.rfl

/-- Any finite-state streaming algorithm solving `{0, 1}`-approximate counting induces an ROBP
`streamingToROBP A n` solving the same problem with width at most `Fintype.card S`. -/
theorem StreamComputesApproxCount.toROBP {n : ℕ} {Δ : ℝ} {S : Type w} [Fintype S]
    {A : Cslib.Streaming.Algorithm S (Fin 2) ℝ} (hA : StreamComputesApproxCount n Δ A) :
    ComputesApproxCount n Δ (streamingToROBP A n) ∧
      (streamingToROBP A n).width ≤ Fintype.card S :=
  ⟨computesApproxCount_iff.mpr fun x ↦ by simpa [streamingToROBP_run] using hA x,
    streamingToROBP_width_le A n⟩

/-- Any streaming algorithm solving `{0, 1}`-approximate counting with `A.SpaceLE n b` induces a
universe-`0` ROBP solving the same problem with width at most `2 ^ b`. -/
theorem StreamComputesApproxCount.toROBPOfSpaceLE {n b : ℕ} {Δ : ℝ} {S : Type w}
    {A : Cslib.Streaming.Algorithm S (Fin 2) ℝ} (hA : StreamComputesApproxCount n Δ A)
    (hS : A.SpaceLE n b) :
    ComputesApproxCount n Δ (streamingToROBPOfSpaceLE A hS) ∧
      (streamingToROBPOfSpaceLE A hS).width ≤ 2 ^ b :=
  ⟨computesApproxCount_iff.mpr fun x ↦ by simpa [streamingToROBPOfSpaceLE_run] using hA x,
    streamingToROBPOfSpaceLE_width_le A hS⟩

/-- Input-output relation for `k`-counter approximate counting on length-`n` strings over `Fin k`
with additive error at most `Δ` in every coordinate. -/
def approxCountKRel (k n : ℕ) (Δ : ℝ) (x : Fin n → Fin k) (est : Fin k → ℝ) : Prop :=
  ∀ j : Fin k, |est j - (letterFreq j x : ℝ)| ≤ Δ

/-- Pointwise characterization of `approxCountKRel`. -/
@[grind =]
lemma approxCountKRel_iff {k n : ℕ} {Δ : ℝ} {x : Fin n → Fin k} {est : Fin k → ℝ} :
    approxCountKRel k n Δ x est ↔ ∀ j : Fin k, |est j - (letterFreq j x : ℝ)| ≤ Δ := Iff.rfl

/-- An ROBP `P` computes `k`-counter approximate counting on length `n` with additive error `Δ` if
it computes `approxCountKRel k n Δ`. -/
def ComputesApproxCountK (k n : ℕ) (Δ : ℝ) (P : ROBP.{0, 0, w} n (Fin k) (Fin k → ℝ)) : Prop :=
  P.ComputesRel (approxCountKRel k n Δ)

/-- Pointwise characterization of `ComputesApproxCountK`. -/
@[grind =]
lemma computesApproxCountK_iff {k n : ℕ} {Δ : ℝ}
    {P : ROBP.{0, 0, w} n (Fin k) (Fin k → ℝ)} :
    ComputesApproxCountK k n Δ P ↔
      ∀ x j, |P.run x j - (letterFreq j x : ℝ)| ≤ Δ :=
  P.computesRel_iff

/-- A streaming algorithm `A` solves `k`-counter approximate counting on length `n` with error `Δ`
if running `A` on `List.ofFn x` satisfies `approxCountKRel k n Δ x` for all `x`. -/
def StreamComputesApproxCountK (k n : ℕ) (Δ : ℝ) {S : Type w}
    (A : Cslib.Streaming.Algorithm S (Fin k) (Fin k → ℝ)) : Prop :=
  ∀ x : Fin n → Fin k, approxCountKRel k n Δ x (A.run (List.ofFn x))

/-- Pointwise characterization of `StreamComputesApproxCountK`. -/
@[grind =]
lemma streamComputesApproxCountK_iff {k n : ℕ} {Δ : ℝ} {S : Type w}
    {A : Cslib.Streaming.Algorithm S (Fin k) (Fin k → ℝ)} :
    StreamComputesApproxCountK k n Δ A ↔
      ∀ (x : Fin n → Fin k) (j : Fin k),
        |A.run (List.ofFn x) j - (letterFreq j x : ℝ)| ≤ Δ := Iff.rfl

/-- Any finite-state streaming algorithm solving `k`-counter approximate counting induces an ROBP
`streamingToROBP A n` solving the same problem with width at most `Fintype.card S`. -/
theorem StreamComputesApproxCountK.toROBP {k n : ℕ} {Δ : ℝ} {S : Type w} [Fintype S]
    {A : Cslib.Streaming.Algorithm S (Fin k) (Fin k → ℝ)}
    (hA : StreamComputesApproxCountK k n Δ A) :
    ComputesApproxCountK k n Δ (streamingToROBP A n) ∧
      (streamingToROBP A n).width ≤ Fintype.card S :=
  ⟨computesApproxCountK_iff.mpr fun x j ↦ by simpa [streamingToROBP_run] using hA x j,
    streamingToROBP_width_le A n⟩

/-- Any streaming algorithm solving `k`-counter approximate counting with `A.SpaceLE n b` induces
a universe-`0` ROBP solving the same problem with width at most `2 ^ b`. -/
theorem StreamComputesApproxCountK.toROBPOfSpaceLE {k n b : ℕ} {Δ : ℝ} {S : Type w}
    {A : Cslib.Streaming.Algorithm S (Fin k) (Fin k → ℝ)}
    (hA : StreamComputesApproxCountK k n Δ A) (hS : A.SpaceLE n b) :
    ComputesApproxCountK k n Δ (streamingToROBPOfSpaceLE A hS) ∧
      (streamingToROBPOfSpaceLE A hS).width ≤ 2 ^ b :=
  ⟨computesApproxCountK_iff.mpr fun x j ↦ by simpa [streamingToROBPOfSpaceLE_run] using hA x j,
    streamingToROBPOfSpaceLE_width_le A hS⟩

/-- Input-output relation for `k`-parallel approximate counting on length-`n` inputs in
`Fin k → Fin 2` with additive error at most `Δ` in every coordinate. -/
def approxCountParallelRel (k n : ℕ) (Δ : ℝ) (x : Fin n → Fin k → Fin 2)
    (est : Fin k → ℝ) : Prop :=
  ∀ j : Fin k, |est j - (parallelCoordCount j x : ℝ)| ≤ Δ

/-- Pointwise characterization of `approxCountParallelRel`. -/
@[grind =]
lemma approxCountParallelRel_iff {k n : ℕ} {Δ : ℝ} {x : Fin n → Fin k → Fin 2}
    {est : Fin k → ℝ} :
    approxCountParallelRel k n Δ x est ↔
      ∀ j : Fin k, |est j - (parallelCoordCount j x : ℝ)| ≤ Δ := Iff.rfl

/-- An ROBP `P` computes `k`-parallel approximate counting on length `n` with additive error `Δ` if
it computes `approxCountParallelRel k n Δ`. -/
def ComputesApproxCountParallel (k n : ℕ) (Δ : ℝ)
    (P : ROBP.{0, 0, w} n (Fin k → Fin 2) (Fin k → ℝ)) : Prop :=
  P.ComputesRel (approxCountParallelRel k n Δ)

/-- Pointwise characterization of `ComputesApproxCountParallel`. -/
@[grind =]
lemma computesApproxCountParallel_iff {k n : ℕ} {Δ : ℝ}
    {P : ROBP.{0, 0, w} n (Fin k → Fin 2) (Fin k → ℝ)} :
    ComputesApproxCountParallel k n Δ P ↔
      ∀ x j, |P.run x j - (parallelCoordCount j x : ℝ)| ≤ Δ :=
  P.computesRel_iff

/-- A streaming algorithm `A` solves `k`-parallel approximate counting on length `n` with error `Δ`
if running `A` on `List.ofFn x` satisfies `approxCountParallelRel k n Δ x` for all `x`. -/
def StreamComputesApproxCountParallel (k n : ℕ) (Δ : ℝ) {S : Type w}
    (A : Cslib.Streaming.Algorithm S (Fin k → Fin 2) (Fin k → ℝ)) : Prop :=
  ∀ x : Fin n → Fin k → Fin 2, approxCountParallelRel k n Δ x (A.run (List.ofFn x))

/-- Pointwise characterization of `StreamComputesApproxCountParallel`. -/
@[grind =]
lemma streamComputesApproxCountParallel_iff {k n : ℕ} {Δ : ℝ} {S : Type w}
    {A : Cslib.Streaming.Algorithm S (Fin k → Fin 2) (Fin k → ℝ)} :
    StreamComputesApproxCountParallel k n Δ A ↔
      ∀ (x : Fin n → Fin k → Fin 2) (j : Fin k),
        |A.run (List.ofFn x) j - (parallelCoordCount j x : ℝ)| ≤ Δ := Iff.rfl

/-- Any finite-state streaming algorithm solving `k`-parallel approximate counting induces an ROBP
`streamingToROBP A n` solving the same problem with width at most `Fintype.card S`. -/
theorem StreamComputesApproxCountParallel.toROBP {k n : ℕ} {Δ : ℝ} {S : Type w} [Fintype S]
    {A : Cslib.Streaming.Algorithm S (Fin k → Fin 2) (Fin k → ℝ)}
    (hA : StreamComputesApproxCountParallel k n Δ A) :
    ComputesApproxCountParallel k n Δ (streamingToROBP A n) ∧
      (streamingToROBP A n).width ≤ Fintype.card S :=
  ⟨computesApproxCountParallel_iff.mpr fun x j ↦ by simpa [streamingToROBP_run] using hA x j,
    streamingToROBP_width_le A n⟩

/-- Any streaming algorithm solving `k`-parallel approximate counting with `A.SpaceLE n b` induces
a universe-`0` ROBP solving the same problem with width at most `2 ^ b`. -/
theorem StreamComputesApproxCountParallel.toROBPOfSpaceLE {k n b : ℕ} {Δ : ℝ} {S : Type w}
    {A : Cslib.Streaming.Algorithm S (Fin k → Fin 2) (Fin k → ℝ)}
    (hA : StreamComputesApproxCountParallel k n Δ A) (hS : A.SpaceLE n b) :
    ComputesApproxCountParallel k n Δ (streamingToROBPOfSpaceLE A hS) ∧
      (streamingToROBPOfSpaceLE A hS).width ≤ 2 ^ b :=
  ⟨computesApproxCountParallel_iff.mpr fun x j ↦ by
      simpa [streamingToROBPOfSpaceLE_run] using hA x j,
    streamingToROBPOfSpaceLE_width_le A hS⟩

/-- Monotonicity in the error tolerance for `ComputesApproxCount`. -/
theorem ComputesApproxCount.mono {n : ℕ} {Δ₁ Δ₂ : ℝ} {P : ROBP.{0, 0, w} n (Fin 2) ℝ}
    (hP : ComputesApproxCount n Δ₁ P) (hΔ : Δ₁ ≤ Δ₂) : ComputesApproxCount n Δ₂ P :=
  computesApproxCount_iff.mpr fun x ↦ (computesApproxCount_iff.mp hP x).trans hΔ

/-- Monotonicity in the error tolerance for `ComputesApproxCountK`. -/
theorem ComputesApproxCountK.mono {k n : ℕ} {Δ₁ Δ₂ : ℝ}
    {P : ROBP.{0, 0, w} n (Fin k) (Fin k → ℝ)}
    (hP : ComputesApproxCountK k n Δ₁ P) (hΔ : Δ₁ ≤ Δ₂) : ComputesApproxCountK k n Δ₂ P :=
  computesApproxCountK_iff.mpr fun x j ↦ (computesApproxCountK_iff.mp hP x j).trans hΔ

/-- Monotonicity in the error tolerance for `ComputesApproxCountParallel`. -/
theorem ComputesApproxCountParallel.mono {k n : ℕ} {Δ₁ Δ₂ : ℝ}
    {P : ROBP.{0, 0, w} n (Fin k → Fin 2) (Fin k → ℝ)}
    (hP : ComputesApproxCountParallel k n Δ₁ P) (hΔ : Δ₁ ≤ Δ₂) :
    ComputesApproxCountParallel k n Δ₂ P :=
  computesApproxCountParallel_iff.mpr fun x j ↦
    (computesApproxCountParallel_iff.mp hP x j).trans hΔ

/-- Alphabet restriction for `k`-counter approximate counting: for `k' ≤ k`, pulling back a
`k`-counter ROBP along `Fin.castLE hk` and restricting its output coordinates solves `k'`-counter
approximate counting with width at most `P.width`. -/
theorem ComputesApproxCountK.restrictAlphabet {k k' n : ℕ} {Δ : ℝ} (hk : k' ≤ k)
    {P : ROBP.{0, 0, w} n (Fin k) (Fin k → ℝ)} (hP : ComputesApproxCountK k n Δ P) :
    ComputesApproxCountK k' n Δ
        ((P.comap (Fin.castLE hk)).mapOutput (fun est j ↦ est (Fin.castLE hk j))) ∧
      ((P.comap (Fin.castLE hk)).mapOutput (fun est j ↦ est (Fin.castLE hk j))).width ≤
        P.width := by
  refine ⟨computesApproxCountK_iff.mpr fun x j ↦ ?_, ?_⟩
  · simpa [ROBP.mapOutput_run, ROBP.comap_run] using
      computesApproxCountK_iff.mp hP (Fin.castLE hk ∘ x) (Fin.castLE hk j)
  · rw [ROBP.mapOutput_width]
    exact P.comap_width_le _

/-- Equivalence direction from `{0, 1}`-approximate counting to `2`-counter approximate counting
via estimating the count of `0` as `n - est` and the count of `1` as `est`. -/
theorem ComputesApproxCount.toKTwo {n : ℕ} {Δ : ℝ} {P : ROBP.{0, 0, w} n (Fin 2) ℝ}
    (hP : ComputesApproxCount n Δ P) :
    ComputesApproxCountK 2 n Δ (P.mapOutput fun s j ↦ if j = 0 then (n : ℝ) - s else s) ∧
      (P.mapOutput fun s j ↦ if j = 0 then (n : ℝ) - s else s).width ≤ P.width := by
  refine ⟨computesApproxCountK_iff.mpr fun x j ↦ ?_, by simp⟩
  rw [ROBP.mapOutput_run]
  rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
  · have hle := binaryWeight_le x
    simp only [↓reduceIte, letterFreq_zero_fin_two, Nat.cast_sub hle]
    have hsub : (n : ℝ) - P.run x - ((n : ℝ) - (binaryWeight x : ℝ)) =
        -(P.run x - (binaryWeight x : ℝ)) := by ring
    rw [hsub, abs_neg]
    exact computesApproxCount_iff.mp hP x
  · simpa using computesApproxCount_iff.mp hP x

/-- Equivalence direction from `2`-counter approximate counting to `{0, 1}`-approximate counting
by projecting the estimate at symbol `1`. -/
theorem ComputesApproxCountK.toBinary {n : ℕ} {Δ : ℝ}
    {P : ROBP.{0, 0, w} n (Fin 2) (Fin 2 → ℝ)} (hP : ComputesApproxCountK 2 n Δ P) :
    ComputesApproxCount n Δ (P.mapOutput fun est ↦ est 1) ∧
      (P.mapOutput fun est ↦ est 1).width ≤ P.width := by
  refine ⟨computesApproxCount_iff.mpr fun x ↦ ?_, by simp⟩
  simpa [ROBP.mapOutput_run] using computesApproxCountK_iff.mp hP x 1

/-- Equivalence direction from `{0, 1}`-approximate counting to `1`-parallel approximate counting
by pulling back along coordinate `0` projection and duplicating the scalar estimate. -/
theorem ComputesApproxCount.toParallelOne {n : ℕ} {Δ : ℝ} {P : ROBP.{0, 0, w} n (Fin 2) ℝ}
    (hP : ComputesApproxCount n Δ P) :
    ComputesApproxCountParallel 1 n Δ
        ((P.comap fun v : Fin 1 → Fin 2 ↦ v 0).mapOutput fun s (_ : Fin 1) ↦ s) ∧
      ((P.comap fun v : Fin 1 → Fin 2 ↦ v 0).mapOutput fun s (_ : Fin 1) ↦ s).width ≤
        P.width := by
  refine ⟨computesApproxCountParallel_iff.mpr fun x j ↦ ?_, ?_⟩
  · rw [Fin.eq_zero j, parallelCoordCount_eq_binaryWeight]
    simpa [ROBP.mapOutput_run, ROBP.comap_run, Function.comp_def] using
      computesApproxCount_iff.mp hP (fun i ↦ x i 0)
  · rw [ROBP.mapOutput_width]
    exact P.comap_width_le _

/-- Equivalence direction from `1`-parallel approximate counting to `{0, 1}`-approximate counting
by embedding `Fin 2` as constant length-`1` tuples and projecting coordinate `0`. -/
theorem ComputesApproxCountParallel.toBinary {n : ℕ} {Δ : ℝ}
    {P : ROBP.{0, 0, w} n (Fin 1 → Fin 2) (Fin 1 → ℝ)}
    (hP : ComputesApproxCountParallel 1 n Δ P) :
    ComputesApproxCount n Δ
        ((P.comap fun a : Fin 2 ↦ fun _ : Fin 1 ↦ a).mapOutput fun est ↦ est 0) ∧
      ((P.comap fun a : Fin 2 ↦ fun _ : Fin 1 ↦ a).mapOutput fun est ↦ est 0).width ≤
        P.width := by
  refine ⟨computesApproxCount_iff.mpr fun x ↦ ?_, ?_⟩
  · have h0 := computesApproxCountParallel_iff.mp hP (fun i _ ↦ x i) 0
    rw [parallelCoordCount_eq_binaryWeight] at h0
    simpa [ROBP.mapOutput_run, ROBP.comap_run, Function.comp_def] using h0
  · rw [ROBP.mapOutput_width]
    exact P.comap_width_le _

end ApproximateCountingProblems

/-! ### 3. Minimal Error, Minimal Width, and Explicit ROBP Witnesses -/

section MinimalErrorAndWidth

/-- Width-`1` ROBP over `Fin 2` outputting the constant midpoint `(n : ℝ) / 2`, achieving additive
error `(n : ℝ) / 2` for `{0, 1}`-approximate counting. -/
noncomputable def constMidpointROBP (n : ℕ) : ROBP.{0, 0, 0} n (Fin 2) ℝ where
  V _ := Unit
  instFintypeV _ := inferInstance
  start := ()
  eq_start v := Subsingleton.elim v ()
  step _ _ _ := ()
  output _ := (n : ℝ) / 2
  reachable _ v := ⟨fun _ ↦ 0, Subsingleton.elim _ v⟩

/-- The width of `constMidpointROBP n` equals `1`. -/
@[simp, grind =]
theorem constMidpointROBP_width (n : ℕ) : (constMidpointROBP n).width = 1 := by
  refine le_antisymm ?_ (constMidpointROBP n).one_le_width
  rw [ROBP.width_le_iff]
  intro t
  change Fintype.card Unit ≤ 1
  simp

/-- The output of `constMidpointROBP n` on any binary input is `(n : ℝ) / 2`. -/
@[simp, grind =]
theorem constMidpointROBP_run (n : ℕ) (x : Fin n → Fin 2) :
    (constMidpointROBP n).run x = (n : ℝ) / 2 := by
  rw [ROBP.run_eq]
  rfl

/-- `constMidpointROBP n` solves `{0, 1}`-approximate counting with additive error `(n : ℝ) / 2`. -/
theorem computesApproxCount_constMidpointROBP (n : ℕ) :
    ComputesApproxCount n ((n : ℝ) / 2) (constMidpointROBP n) := by
  rw [computesApproxCount_iff]
  intro x
  rw [constMidpointROBP_run]
  have hle : (binaryWeight x : ℝ) ≤ (n : ℝ) := by exact_mod_cast binaryWeight_le x
  have hnn : (0 : ℝ) ≤ (binaryWeight x : ℝ) := Nat.cast_nonneg _
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma exactKCounter_evalAux (k n : ℕ) :
    ∀ (m : ℕ) (hm : m ≤ n) (x : Fin m → Fin k) (j : Fin k),
      (robpEvalPrefixAux (V := fun _ : Fin (n + 1) ↦ (Fin k → Fin (n + 1)))
        (fun _ ↦ 0) (fun _ s a j ↦
          if j = a then ⟨min ((s j).1 + 1) n, Nat.lt_succ_of_le (min_le_right _ _)⟩ else s j)
        m hm x j).1 =
        (Finset.univ.filter fun i : Fin m ↦ x i = j).card := by
  intro m
  induction m with
  | zero =>
    intro hm x j
    simp
  | succ m ih =>
    intro hm x j
    rw [robpEvalPrefixAux_succ]
    have ihm := ih (Nat.le_of_succ_le hm) (fun i ↦ x i.castSucc) j
    have hle : (robpEvalPrefixAux (V := fun _ : Fin (n + 1) ↦ (Fin k → Fin (n + 1)))
        (fun _ ↦ 0) (fun _ s a j ↦
          if j = a then ⟨min ((s j).1 + 1) n, Nat.lt_succ_of_le (min_le_right _ _)⟩ else s j)
        m (Nat.le_of_succ_le hm) (fun i ↦ x i.castSucc) j).1 ≤ m := by
      rw [ihm]
      exact (Finset.card_filter_le _ _).trans_eq (Finset.card_fin m)
    have hsplit : (Finset.univ.filter fun i : Fin (m + 1) ↦ x i = j).card =
        (Finset.univ.filter fun i : Fin m ↦ x i.castSucc = j).card +
          (if x (Fin.last m) = j then 1 else 0) := by
      simp only [Finset.card_filter, Fin.sum_univ_castSucc]
    rw [hsplit, ← ihm]
    by_cases hj : j = x (Fin.last m)
    · simp only [hj, ↓reduceIte]
      rw [← hj]
      exact min_eq_left (by omega)
    · have hne : x (Fin.last m) ≠ j := Ne.symm hj
      simp [hj, hne]

/-- Exact `k`-counter ROBP of length `n` over `Fin k` constructed via `ROBP.ofLayeredSystem`
tracking frequency vectors in `Fin k → Fin (n + 1)`. -/
noncomputable def exactKCounterROBP (k n : ℕ) : ROBP.{0, 0, 0} n (Fin k) (Fin k → ℝ) :=
  ROBP.ofLayeredSystem (fun _ : Fin (n + 1) ↦ (Fin k → Fin (n + 1))) (fun _ ↦ 0)
    (fun _ s a j ↦
      if j = a then ⟨min ((s j).1 + 1) n, Nat.lt_succ_of_le (min_le_right _ _)⟩ else s j)
    (fun s j ↦ ((s j).1 : ℝ))

/-- Evaluating `exactKCounterROBP k n` on `x : Fin n → Fin k` outputs exact letter
frequencies. -/
@[simp, grind =]
theorem exactKCounterROBP_run (k n : ℕ) (x : Fin n → Fin k) (j : Fin k) :
    (exactKCounterROBP k n).run x j = (letterFreq j x : ℝ) := by
  unfold exactKCounterROBP
  rw [ROBP.ofLayeredSystem_run]
  rw [exactKCounter_evalAux k n n le_rfl x j, letterFreq]

/-- The width of `exactKCounterROBP k n` is at most `(n + 1) ^ k`. -/
theorem exactKCounterROBP_width_le (k n : ℕ) :
    (exactKCounterROBP k n).width ≤ (n + 1) ^ k := by
  unfold exactKCounterROBP
  refine (ROBP.ofLayeredSystem_width_le _ _ _ _).trans ?_
  refine Finset.sup_le fun _ _ ↦ ?_
  simp

/-- `exactKCounterROBP k n` solves `k`-counter approximate counting with zero error. -/
theorem computesApproxCountK_exactKCounterROBP (k n : ℕ) :
    ComputesApproxCountK k n 0 (exactKCounterROBP k n) := by
  rw [computesApproxCountK_iff]
  intro x j
  simp

/-- Minimal achievable additive error `Δ ≥ 0` for `{0, 1}`-approximate counting on length `n` by
an ROBP of width at most `w`. -/
noncomputable def minApproxCountError (n w : ℕ) : ℝ :=
  sInf {Δ : ℝ | 0 ≤ Δ ∧ ∃ P : ROBP.{0, 0, 0} n (Fin 2) ℝ,
    P.width ≤ w ∧ ComputesApproxCount n Δ P}

/-- `minApproxCountError n w` is always nonnegative. -/
theorem minApproxCountError_nonneg (n w : ℕ) : 0 ≤ minApproxCountError n w := by
  unfold minApproxCountError
  by_cases hne : ({Δ : ℝ | 0 ≤ Δ ∧ ∃ P : ROBP.{0, 0, 0} n (Fin 2) ℝ,
      P.width ≤ w ∧ ComputesApproxCount n Δ P}).Nonempty
  · exact le_csInf hne fun Δ hΔ ↦ hΔ.1
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

/-- Any ROBP (in any state universe `w'`) of width at most `w` computing `approxCountRel n Δ`
witnesses `minApproxCountError n w ≤ Δ`. -/
theorem minApproxCountError_le {n w : ℕ} {Δ : ℝ} {P : ROBP.{0, 0, w'} n (Fin 2) ℝ}
    (hw : P.width ≤ w) (hP : ComputesApproxCount n Δ P) :
    minApproxCountError n w ≤ Δ := by
  unfold minApproxCountError
  have hΔ : 0 ≤ Δ := (abs_nonneg _).trans (computesApproxCount_iff.mp hP (fun _ ↦ 0))
  refine csInf_le ⟨0, fun _ hx ↦ hx.1⟩ ⟨hΔ, P.reindex, ?_, ?_⟩
  · simpa [ROBP.reindex_width] using hw
  · rw [computesApproxCount_iff]
    intro x
    simpa [ROBP.reindex_run] using computesApproxCount_iff.mp hP x

/-- If every universe-`0` ROBP of width at most `w` computing `approxCountRel n Δ` has `c ≤ Δ`
(when `1 ≤ w`), then `c ≤ minApproxCountError n w`. -/
theorem le_minApproxCountError_of_forall {n w : ℕ} (hw : 1 ≤ w) {c : ℝ}
    (hc : ∀ (Δ : ℝ) (P : ROBP.{0, 0, 0} n (Fin 2) ℝ),
      0 ≤ Δ → P.width ≤ w → ComputesApproxCount n Δ P → c ≤ Δ) :
    c ≤ minApproxCountError n w := by
  unfold minApproxCountError
  have hne : ({Δ : ℝ | 0 ≤ Δ ∧ ∃ P : ROBP.{0, 0, 0} n (Fin 2) ℝ,
      P.width ≤ w ∧ ComputesApproxCount n Δ P}).Nonempty := by
    refine ⟨(n : ℝ) / 2, by positivity, constMidpointROBP n, ?_,
      computesApproxCount_constMidpointROBP n⟩
    simpa [constMidpointROBP_width] using hw
  exact le_csInf hne fun Δ ⟨hΔ, P, hPw, hP⟩ ↦ hc Δ P hΔ hPw hP

private lemma exists_half_nat_le_of_computesApproxCount {n w : ℕ} {Δ : ℝ}
    (P : ROBP.{0, 0, 0} n (Fin 2) ℝ) (hw : P.width ≤ w) (hP : ComputesApproxCount n Δ P) :
    ∃ m ≤ n, ∃ P' : ROBP.{0, 0, 0} n (Fin 2) ℝ,
      P'.width ≤ w ∧ ComputesApproxCount n ((m : ℝ) / 2) P' ∧ (m : ℝ) / 2 ≤ Δ := by
  classical
  let fiber (v : P.V (Fin.last n)) : Finset (Fin n → Fin 2) :=
    Finset.univ.filter fun x : Fin n → Fin 2 ↦ P.eval x = v
  have hfiber : ∀ v, (fiber v).Nonempty := fun v ↦ by
    obtain ⟨x, hx⟩ := P.exists_input_evalPrefixOn_eq_vertex (Fin.last n) v
    rw [ROBP.evalPrefixOn_last] at hx
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
  let a (v : P.V (Fin.last n)) : ℕ := (fiber v).inf' (hfiber v) binaryWeight
  let b (v : P.V (Fin.last n)) : ℕ := (fiber v).sup' (hfiber v) binaryWeight
  have ha_le : ∀ x : Fin n → Fin 2, a (P.eval x) ≤ binaryWeight x := fun x ↦
    Finset.inf'_le (s := fiber (P.eval x)) binaryWeight
      (Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩)
  have hle_b : ∀ x : Fin n → Fin 2, binaryWeight x ≤ b (P.eval x) := fun x ↦
    Finset.le_sup' (s := fiber (P.eval x)) binaryWeight
      (Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩)
  have ha_le_b : ∀ v, a v ≤ b v := fun v ↦ by
    obtain ⟨x, hx, hbx⟩ := Finset.exists_mem_eq_sup' (hfiber v) binaryWeight
    dsimp only [b]
    rw [hbx]
    exact Finset.inf'_le (s := fiber v) binaryWeight hx
  have hb_le_n : ∀ v, b v ≤ n := fun v ↦ by
    obtain ⟨x, _, hbx⟩ := Finset.exists_mem_eq_sup' (hfiber v) binaryWeight
    dsimp only [b]
    rw [hbx]
    exact binaryWeight_le x
  have hgap : ∀ v, (b v : ℝ) - (a v : ℝ) ≤ 2 * Δ := fun v ↦ by
    obtain ⟨xa, hxa, haa⟩ := Finset.exists_mem_eq_inf' (hfiber v) binaryWeight
    obtain ⟨xb, hxb, hbb⟩ := Finset.exists_mem_eq_sup' (hfiber v) binaryWeight
    rw [Finset.mem_filter] at hxa hxb
    have ha_err : |P.output v - (a v : ℝ)| ≤ Δ := by
      have h2 := computesApproxCount_iff.mp hP xa
      rw [P.run_eq, hxa.2, ← haa] at h2
      exact h2
    have hb_err : |P.output v - (b v : ℝ)| ≤ Δ := by
      have h2 := computesApproxCount_iff.mp hP xb
      rw [P.run_eq, hxb.2, ← hbb] at h2
      exact h2
    rw [abs_le] at ha_err hb_err
    linarith
  let P' : ROBP.{0, 0, 0} n (Fin 2) ℝ :=
    { V := P.V
      instFintypeV := P.instFintypeV
      start := P.start
      eq_start := P.eq_start
      step := P.step
      output := fun v ↦ ((a v : ℝ) + (b v : ℝ)) / 2
      reachable := P.reachable }
  let m : ℕ := Finset.univ.sup fun v : P.V (Fin.last n) ↦ b v - a v
  have hm_le_n : m ≤ n := Finset.sup_le fun v _ ↦ (Nat.sub_le _ _).trans (hb_le_n v)
  have hneV : (Finset.univ : Finset (P.V (Fin.last n))).Nonempty := by
    have : Nonempty (P.V (Fin.last n)) := P.layerNonempty (Fin.last n)
    exact Finset.univ_nonempty
  obtain ⟨v₀, _, hv₀⟩ := Finset.exists_mem_eq_sup _ hneV (fun v : P.V (Fin.last n) ↦ b v - a v)
  have hm_le_Δ : (m : ℝ) / 2 ≤ Δ := by
    have hsub : (m : ℝ) = (b v₀ : ℝ) - (a v₀ : ℝ) := by
      dsimp only [m]
      rw [hv₀, Nat.cast_sub (ha_le_b v₀)]
    linarith [hgap v₀]
  have hP'_run : ComputesApproxCount n ((m : ℝ) / 2) P' := by
    rw [computesApproxCount_iff]
    intro x
    have heval : P'.eval x = P.eval x := by
      have hpre : ∀ (k : ℕ) (hk : k ≤ n), P'.evalPrefixOn hk x = P.evalPrefixOn hk x := by
        intro k
        induction k with
        | zero => intro hk; rw [ROBP.evalPrefixOn_zero, ROBP.evalPrefixOn_zero]
        | succ k ih =>
          intro hk
          rw [ROBP.evalPrefixOn_succ, ROBP.evalPrefixOn_succ, ih (Nat.le_of_succ_le hk)]
      simpa using hpre n le_rfl
    have hrun : P'.run x = ((a (P.eval x) : ℝ) + (b (P.eval x) : ℝ)) / 2 := by
      rw [P'.run_eq, heval]
    rw [hrun]
    have hax : (a (P.eval x) : ℝ) ≤ (binaryWeight x : ℝ) := by exact_mod_cast ha_le x
    have hxb : (binaryWeight x : ℝ) ≤ (b (P.eval x) : ℝ) := by exact_mod_cast hle_b x
    have hvm : (b (P.eval x) : ℝ) - (a (P.eval x) : ℝ) ≤ (m : ℝ) := by
      have hnat : b (P.eval x) - a (P.eval x) ≤ m :=
        Finset.le_sup (f := fun v : P.V (Fin.last n) ↦ b v - a v) (Finset.mem_univ _)
      have hcast : ((b (P.eval x) - a (P.eval x) : ℕ) : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast hnat
      rwa [Nat.cast_sub (ha_le_b (P.eval x))] at hcast
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hP'_width : P'.width ≤ w := by
    have hw_eq : P'.width = P.width := by rw [P'.width_eq_sup, P.width_eq_sup]
    exact hw_eq.le.trans hw
  exact ⟨m, hm_le_n, P', hP'_width, hP'_run, hm_le_Δ⟩

/-- When `1 ≤ w`, the infimum defining `minApproxCountError n w` is attained as a minimum. -/
theorem minApproxCountError_isLeast {n w : ℕ} (hw : 1 ≤ w) :
    IsLeast
      {Δ : ℝ | 0 ≤ Δ ∧ ∃ P : ROBP.{0, 0, 0} n (Fin 2) ℝ,
        P.width ≤ w ∧ ComputesApproxCount n Δ P}
      (minApproxCountError n w) := by
  classical
  let S : Set ℝ :=
    {Δ : ℝ | 0 ≤ Δ ∧ ∃ P : ROBP.{0, 0, 0} n (Fin 2) ℝ,
      P.width ≤ w ∧ ComputesApproxCount n Δ P}
  have hreduce : ∀ Δ ∈ S, ∃ m ≤ n, ((m : ℝ) / 2) ∈ S ∧ ((m : ℝ) / 2) ≤ Δ := by
    rintro Δ ⟨_, P, hPw, hP⟩
    obtain ⟨m, hm, P', hP'w, hP', hmΔ⟩ := exists_half_nat_le_of_computesApproxCount P hPw hP
    exact ⟨m, hm, ⟨by positivity, P', hP'w, hP'⟩, hmΔ⟩
  let F : Finset ℝ :=
    ((Finset.range (n + 1)).image (fun m : ℕ ↦ (m : ℝ) / 2)).filter (· ∈ S)
  have hn_mem : ((n : ℝ) / 2) ∈ S :=
    ⟨by positivity, constMidpointROBP n, by simpa [constMidpointROBP_width] using hw,
      computesApproxCount_constMidpointROBP n⟩
  have hF : F.Nonempty := by
    obtain ⟨m, hm, hmS, _⟩ := hreduce _ hn_mem
    refine ⟨(m : ℝ) / 2, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ?_, hmS⟩⟩
    exact ⟨m, Finset.mem_range.mpr (Nat.lt_succ_of_le hm), rfl⟩
  let Δ₀ : ℝ := F.min' hF
  have hleast : IsLeast S Δ₀ := by
    refine ⟨(Finset.mem_filter.mp (F.min'_mem hF)).2, fun Δ hΔ ↦ ?_⟩
    obtain ⟨m, hm, hmS, hmle⟩ := hreduce Δ hΔ
    have hmF : ((m : ℝ) / 2) ∈ F :=
      Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr (Nat.lt_succ_of_le hm), rfl⟩, hmS⟩
    exact (Finset.min'_le F _ hmF).trans hmle
  have hcsInf : minApproxCountError n w = Δ₀ := by
    unfold minApproxCountError
    exact hleast.csInf_eq
  rwa [hcsInf]

/-- For every length `n : ℕ`, the minimum `{0, 1}`-approximate counting error at width `1` is
`(n : ℝ) / 2`. -/
theorem minApproxCountError_width_one (n : ℕ) : minApproxCountError n 1 = (n : ℝ) / 2 := by
  refine le_antisymm ?_ ?_
  · exact minApproxCountError_le (constMidpointROBP_width n).le
      (computesApproxCount_constMidpointROBP n)
  · refine le_minApproxCountError_of_forall le_rfl fun Δ P _ hw hP ↦ ?_
    have hcard : Fintype.card (P.V (Fin.last n)) ≤ 1 := P.card_last_le_width.trans hw
    have hsub : Subsingleton (P.V (Fin.last n)) := Fintype.card_le_one_iff_subsingleton.mp hcard
    have hrun : P.run (fun _ ↦ 0) = P.run (fun _ ↦ 1) := by
      rw [P.run_eq, P.run_eq, Subsingleton.elim (P.eval (fun _ ↦ 0)) (P.eval (fun _ ↦ 1))]
    have h0 : |P.run (fun _ ↦ 0) - 0| ≤ Δ := by
      simpa using computesApproxCount_iff.mp hP (fun _ ↦ 0)
    have h1 : |P.run (fun _ ↦ 0) - (n : ℝ)| ≤ Δ := by
      simpa [hrun] using computesApproxCount_iff.mp hP (fun _ ↦ 1)
    rw [abs_le] at h0 h1
    linarith

/-- Minimal width of a length-`n` ROBP over `Fin k` computing `approxCountKRel k n Δ`. -/
noncomputable def minApproxCountKWidth (k n : ℕ) (Δ : ℝ) : ℕ :=
  sInf {w : ℕ | ∃ P : ROBP.{0, 0, 0} n (Fin k) (Fin k → ℝ),
    P.width = w ∧ ComputesApproxCountK k n Δ P}

/-- When `0 ≤ Δ`, the minimal width `minApproxCountKWidth k n Δ` is attained by a
universe-`0` ROBP. -/
theorem minApproxCountKWidth_spec {k n : ℕ} {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    ∃ P : ROBP.{0, 0, 0} n (Fin k) (Fin k → ℝ),
      P.width = minApproxCountKWidth k n Δ ∧ ComputesApproxCountK k n Δ P := by
  have hmem : (exactKCounterROBP k n).width ∈
      {w : ℕ | ∃ P : ROBP.{0, 0, 0} n (Fin k) (Fin k → ℝ),
        P.width = w ∧ ComputesApproxCountK k n Δ P} :=
    ⟨exactKCounterROBP k n, rfl, (computesApproxCountK_exactKCounterROBP k n).mono hΔ⟩
  have hs := Nat.sInf_mem (⟨_, hmem⟩ : Set.Nonempty _)
  simpa [minApproxCountKWidth] using hs

/-- Any ROBP (in any state universe `w'`) computing `approxCountKRel k n Δ` witnesses
`minApproxCountKWidth k n Δ ≤ P.width`. -/
theorem minApproxCountKWidth_le {k n : ℕ} {Δ : ℝ}
    {P : ROBP.{0, 0, w'} n (Fin k) (Fin k → ℝ)} (hP : ComputesApproxCountK k n Δ P) :
    minApproxCountKWidth k n Δ ≤ P.width := by
  unfold minApproxCountKWidth
  refine Nat.sInf_le ⟨P.reindex, ROBP.reindex_width P, computesApproxCountK_iff.mpr fun x j ↦ ?_⟩
  simpa [ROBP.reindex_run] using computesApproxCountK_iff.mp hP x j

/-- If every universe-`0` ROBP computing `approxCountKRel k n Δ` has width at least `c` (when
`0 ≤ Δ`), then `c ≤ minApproxCountKWidth k n Δ`. -/
theorem le_minApproxCountKWidth_of_forall {k n c : ℕ} {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hc : ∀ P : ROBP.{0, 0, 0} n (Fin k) (Fin k → ℝ),
      ComputesApproxCountK k n Δ P → c ≤ P.width) :
    c ≤ minApproxCountKWidth k n Δ := by
  obtain ⟨P, hPw, hP⟩ := minApproxCountKWidth_spec (k := k) (n := n) hΔ
  exact hPw ▸ hc P hP

end MinimalErrorAndWidth

/-! ### 4. Heavy Hitters and Quantile Sketch -/

section HeavyHittersAndQuantile

/-- Input-output relation for `HeavyHitters[n, U, k]`: the output list contains every element of
frequency at least `n / k`, and each listed element `u_r` receives a frequency estimate in
`[f_r - n / k, f_r]`. -/
def HeavyHittersRel (n U k : ℕ) (x : Fin n → Fin U)
    (out : (Fin k → Fin U) × (Fin k → ℝ)) : Prop :=
  (∀ u : Fin U, (n : ℝ) / k ≤ (letterFreq u x : ℝ) → ∃ r : Fin k, out.1 r = u) ∧
    (∀ r : Fin k,
      (letterFreq (out.1 r) x : ℝ) - (n : ℝ) / k ≤ out.2 r ∧
        out.2 r ≤ (letterFreq (out.1 r) x : ℝ))

/-- Pointwise characterization of `HeavyHittersRel`. -/
@[grind =]
lemma heavyHittersRel_iff {n U k : ℕ} {x : Fin n → Fin U}
    {out : (Fin k → Fin U) × (Fin k → ℝ)} :
    HeavyHittersRel n U k x out ↔
      (∀ u : Fin U, (n : ℝ) / k ≤ (letterFreq u x : ℝ) → ∃ r : Fin k, out.1 r = u) ∧
        (∀ r : Fin k,
          (letterFreq (out.1 r) x : ℝ) - (n : ℝ) / k ≤ out.2 r ∧
            out.2 r ≤ (letterFreq (out.1 r) x : ℝ)) := Iff.rfl

/-- An ROBP `P` solves `HeavyHitters[n, U, k]` if it computes `HeavyHittersRel n U k`. -/
def ComputesHeavyHitters (n U k : ℕ)
    (P : ROBP.{0, 0, w} n (Fin U) ((Fin k → Fin U) × (Fin k → ℝ))) : Prop :=
  P.ComputesRel (HeavyHittersRel n U k)

/-- Pointwise characterization of `ComputesHeavyHitters`. -/
@[grind =]
lemma computesHeavyHitters_iff {n U k : ℕ}
    {P : ROBP.{0, 0, w} n (Fin U) ((Fin k → Fin U) × (Fin k → ℝ))} :
    ComputesHeavyHitters n U k P ↔
      ∀ x,
        (∀ u : Fin U, (n : ℝ) / k ≤ (letterFreq u x : ℝ) → ∃ r : Fin k, (P.run x).1 r = u) ∧
          (∀ r : Fin k,
            (letterFreq ((P.run x).1 r) x : ℝ) - (n : ℝ) / k ≤ (P.run x).2 r ∧
              (P.run x).2 r ≤ (letterFreq ((P.run x).1 r) x : ℝ)) :=
  P.computesRel_iff

/-- A streaming algorithm `A` solves `HeavyHitters[n, U, k]` if running `A` on `List.ofFn x`
satisfies `HeavyHittersRel n U k x` for all `x`. -/
def StreamComputesHeavyHitters (n U k : ℕ) {S : Type w}
    (A : Cslib.Streaming.Algorithm S (Fin U) ((Fin k → Fin U) × (Fin k → ℝ))) : Prop :=
  ∀ x : Fin n → Fin U, HeavyHittersRel n U k x (A.run (List.ofFn x))

/-- Pointwise characterization of `StreamComputesHeavyHitters`. -/
@[grind =]
lemma streamComputesHeavyHitters_iff {n U k : ℕ} {S : Type w}
    {A : Cslib.Streaming.Algorithm S (Fin U) ((Fin k → Fin U) × (Fin k → ℝ))} :
    StreamComputesHeavyHitters n U k A ↔
      ∀ x : Fin n → Fin U,
        (∀ u : Fin U, (n : ℝ) / k ≤ (letterFreq u x : ℝ) →
            ∃ r : Fin k, (A.run (List.ofFn x)).1 r = u) ∧
          (∀ r : Fin k,
            (letterFreq ((A.run (List.ofFn x)).1 r) x : ℝ) - (n : ℝ) / k ≤
                (A.run (List.ofFn x)).2 r ∧
              (A.run (List.ofFn x)).2 r ≤
                (letterFreq ((A.run (List.ofFn x)).1 r) x : ℝ)) := Iff.rfl

/-- Any finite-state streaming algorithm solving `HeavyHitters[n, U, k]` induces an ROBP
`streamingToROBP A n` solving the same problem with width at most `Fintype.card S`. -/
theorem StreamComputesHeavyHitters.toROBP {n U k : ℕ} {S : Type w} [Fintype S]
    {A : Cslib.Streaming.Algorithm S (Fin U) ((Fin k → Fin U) × (Fin k → ℝ))}
    (hA : StreamComputesHeavyHitters n U k A) :
    ComputesHeavyHitters n U k (streamingToROBP A n) ∧
      (streamingToROBP A n).width ≤ Fintype.card S :=
  ⟨computesHeavyHitters_iff.mpr fun x ↦ by rw [streamingToROBP_run]; exact hA x,
    streamingToROBP_width_le A n⟩

/-- Any streaming algorithm solving `HeavyHitters[n, U, k]` with `A.SpaceLE n b` induces a
universe-`0` ROBP solving the same problem with width at most `2 ^ b`. -/
theorem StreamComputesHeavyHitters.toROBPOfSpaceLE {n U k b : ℕ} {S : Type w}
    {A : Cslib.Streaming.Algorithm S (Fin U) ((Fin k → Fin U) × (Fin k → ℝ))}
    (hA : StreamComputesHeavyHitters n U k A) (hS : A.SpaceLE n b) :
    ComputesHeavyHitters n U k (streamingToROBPOfSpaceLE A hS) ∧
      (streamingToROBPOfSpaceLE A hS).width ≤ 2 ^ b :=
  ⟨computesHeavyHitters_iff.mpr fun x ↦ by rw [streamingToROBPOfSpaceLE_run]; exact hA x,
    streamingToROBPOfSpaceLE_width_le A hS⟩

/-- Rank of `u : Fin U` in the length-`t` prefix `x : Fin t → Fin U`, i.e., the number of
entries at most `u`. -/
def streamRank {t U : ℕ} (u : Fin U) (x : Fin t → Fin U) : ℕ :=
  (Finset.univ.filter fun i : Fin t ↦ x i ≤ u).card

/-- Characterization of `streamRank` as the cardinality of the `≤ u` filter. -/
lemma streamRank_eq_card_filter {t U : ℕ} (u : Fin U) (x : Fin t → Fin U) :
    streamRank u x = (Finset.univ.filter fun i : Fin t ↦ x i ≤ u).card := by
  rfl

/-- The rank of `u` in a length-`t` stream is at most `t`. -/
theorem streamRank_le {t U : ℕ} (u : Fin U) (x : Fin t → Fin U) : streamRank u x ≤ t := by
  rw [streamRank]
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_fin t)

/-- An ROBP `P` equipped with per-layer query maps `query` computes `Quantile[n, U, ε]` if at every
step `1 ≤ t ≤ n`, querying `u` at `P.evalPrefix t x` estimates `streamRank u x` within additive
error `ε * t`. -/
def ROBPComputesQuantile (n U : ℕ) (ε : ℝ)
    (P : ROBP.{0, 0, w} n (Fin U) (Fin U → ℝ))
    (query : ∀ t : Fin (n + 1), P.V t → Fin U → ℝ) : Prop :=
  ∀ t : Fin (n + 1), 1 ≤ t.1 → ∀ (x : Fin t.1 → Fin U) (u : Fin U),
    |query t (P.evalPrefix t x) u - (streamRank u x : ℝ)| ≤ ε * (t.1 : ℝ)

/-- Pointwise characterization of `ROBPComputesQuantile`. -/
@[grind =]
lemma robpComputesQuantile_iff {n U : ℕ} {ε : ℝ}
    {P : ROBP.{0, 0, w} n (Fin U) (Fin U → ℝ)}
    {query : ∀ t : Fin (n + 1), P.V t → Fin U → ℝ} :
    ROBPComputesQuantile n U ε P query ↔
      ∀ t : Fin (n + 1), 1 ≤ t.1 → ∀ (x : Fin t.1 → Fin U) (u : Fin U),
        |query t (P.evalPrefix t x) u - (streamRank u x : ℝ)| ≤ ε * (t.1 : ℝ) := Iff.rfl

/-- A deterministic streaming algorithm `(init, step, query)` over state space `S` solves
`Quantile[n, U, ε]` if after reading any prefix `x : Fin t.1 → Fin U` with `1 ≤ t ≤ n`, querying
`u` estimates `streamRank u x` within additive error `ε * t`. -/
def StreamComputesQuantile (n U : ℕ) (ε : ℝ) {S : Type w}
    (init : S) (step : S → Fin U → S)
    (query : Fin (n + 1) → S → Fin U → ℝ) : Prop :=
  ∀ t : Fin (n + 1), 1 ≤ t.1 → ∀ (x : Fin t.1 → Fin U) (u : Fin U),
    |query t ((List.ofFn x).foldl step init) u - (streamRank u x : ℝ)| ≤ ε * (t.1 : ℝ)

/-- Pointwise characterization of `StreamComputesQuantile`. -/
@[grind =]
lemma streamComputesQuantile_iff {n U : ℕ} {ε : ℝ} {S : Type w}
    {init : S} {step : S → Fin U → S}
    {query : Fin (n + 1) → S → Fin U → ℝ} :
    StreamComputesQuantile n U ε init step query ↔
      ∀ t : Fin (n + 1), 1 ≤ t.1 → ∀ (x : Fin t.1 → Fin U) (u : Fin U),
        |query t ((List.ofFn x).foldl step init) u - (streamRank u x : ℝ)| ≤
          ε * (t.1 : ℝ) := Iff.rfl

private lemma robpEvalPrefixAux_step_eq_foldl {n : ℕ} {Alph S : Type*}
    (init : S) (step : S → Alph → S) :
    ∀ (k : ℕ) (hk : k ≤ n) (x : Fin k → Alph),
      robpEvalPrefixAux (V := fun _ : Fin (n + 1) ↦ S) init (fun _ s a ↦ step s a) k hk x =
        (List.ofFn x).foldl step init := by
  intro k
  induction k with
  | zero =>
    intro hk x
    simp
  | succ k ih =>
    intro hk x
    rw [robpEvalPrefixAux_succ, ih (Nat.le_of_succ_le hk),
      List.ofFn_succ', List.concat_eq_append, List.foldl_append]
    rfl

/-- Any finite-state streaming quantile sketch `(init, step, query)` induces an ROBP `P` of width
at most `Fintype.card S` and query map `query'` satisfying `ROBPComputesQuantile`. -/
theorem StreamComputesQuantile.toROBP {n U : ℕ} {ε : ℝ} {S : Type w} [Fintype S]
    {init : S} {step : S → Fin U → S} {query : Fin (n + 1) → S → Fin U → ℝ}
    (hA : StreamComputesQuantile n U ε init step query) :
    ∃ (P : ROBP.{0, 0, w} n (Fin U) (Fin U → ℝ))
      (query' : ∀ t : Fin (n + 1), P.V t → Fin U → ℝ),
      ROBPComputesQuantile n U ε P query' ∧ P.width ≤ Fintype.card S := by
  let P : ROBP.{0, 0, w} n (Fin U) (Fin U → ℝ) :=
    ROBP.ofLayeredSystem (fun _ : Fin (n + 1) ↦ S) init (fun _ s a ↦ step s a)
      (query (Fin.last n))
  let query' : ∀ t : Fin (n + 1), P.V t → Fin U → ℝ := fun t v u ↦ query t v.1 u
  refine ⟨P, query', fun t ht x u ↦ ?_, ?_⟩
  · have heval : (P.evalPrefix t x).1 = (List.ofFn x).foldl step init := by
      rw [ROBP.ofLayeredSystem_evalPrefix_val]
      exact robpEvalPrefixAux_step_eq_foldl init step t.1 (Nat.lt_succ_iff.mp t.2) x
    change |query t (P.evalPrefix t x).1 u - (streamRank u x : ℝ)| ≤ ε * (t.1 : ℝ)
    rw [heval]
    exact hA t ht x u
  · refine (ROBP.ofLayeredSystem_width_le _ _ _ _).trans ?_
    exact Finset.sup_le fun _ _ ↦ le_rfl

/-- Concrete non-vacuity witness for `StreamComputesApproxCountK`: exact frequency counting
solves `k`-counter approximate counting for every `Δ ≥ 0`. -/
theorem exists_streamComputesApproxCountK {k n : ℕ} {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    ∃ (S : Type) (_ : Fintype S) (A : Cslib.Streaming.Algorithm S (Fin k) (Fin k → ℝ)),
      StreamComputesApproxCountK k n Δ A := by
  let A : Cslib.Streaming.Algorithm (Fin k → Fin (n + 1)) (Fin k) (Fin k → ℝ) :=
    { init := fun _ ↦ 0
      update := fun s a j ↦
        if j = a then ⟨min ((s j).1 + 1) n, Nat.lt_succ_of_le (min_le_right _ _)⟩ else s j
      output := fun s j ↦ ((s j).1 : ℝ) }
  refine ⟨Fin k → Fin (n + 1), inferInstance, A, fun x j ↦ ?_⟩
  have hrun : A.run (List.ofFn x) j = (letterFreq j x : ℝ) := by
    have hfold : ((List.ofFn x).foldl A.update A.init j).1 = letterFreq j x := by
      rw [← robpEvalPrefixAux_step_eq_foldl A.init A.update n le_rfl x,
        exactKCounter_evalAux k n n le_rfl x j, letterFreq]
    change (((List.ofFn x).foldl A.update A.init j).1 : ℝ) = _
    rw [hfold]
  rw [hrun, sub_self, abs_zero]
  exact hΔ

/-- Concrete non-vacuity witness for `StreamComputesQuantile`: exact prefix frequency counting
solves `Quantile[n, U, ε]` for every `ε ≥ 0`. -/
theorem exists_streamComputesQuantile {n U : ℕ} {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ (S : Type) (_ : Fintype S) (init : S) (step : S → Fin U → S)
      (query : Fin (n + 1) → S → Fin U → ℝ),
      StreamComputesQuantile n U ε init step query := by
  let init : Fin U → Fin (n + 1) := fun _ ↦ 0
  let step : (Fin U → Fin (n + 1)) → Fin U → (Fin U → Fin (n + 1)) := fun s a j ↦
    if j = a then ⟨min ((s j).1 + 1) n, Nat.lt_succ_of_le (min_le_right _ _)⟩ else s j
  let query : Fin (n + 1) → (Fin U → Fin (n + 1)) → Fin U → ℝ := fun _ s u ↦
    ∑ j ∈ Finset.univ.filter (fun j : Fin U ↦ j ≤ u), ((s j).1 : ℝ)
  refine ⟨Fin U → Fin (n + 1), inferInstance, init, step, query, fun t _ x u ↦ ?_⟩
  have hfold : ∀ j : Fin U, ((List.ofFn x).foldl step init j).1 = letterFreq j x := by
    intro j
    rw [← robpEvalPrefixAux_step_eq_foldl init step t.1 (Nat.lt_succ_iff.mp t.2) x,
      exactKCounter_evalAux U n t.1 (Nat.lt_succ_iff.mp t.2) x j, letterFreq]
  have hq : query t ((List.ofFn x).foldl step init) u = (streamRank u x : ℝ) := by
    simp only [query, hfold, ← Nat.cast_sum]
    congr 1
    simp only [letterFreq, streamRank, Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hiu : x i ≤ u
    · simp only [hiu, ↓reduceIte]
      have hmem : x i ∈ Finset.univ.filter (fun j : Fin U ↦ j ≤ u) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiu⟩
      simp [Finset.sum_ite_eq, hmem]
    · simp only [hiu, ↓reduceIte]
      have hnot : x i ∉ Finset.univ.filter (fun j : Fin U ↦ j ≤ u) := by
        simp [hiu]
      simp [Finset.sum_ite_eq, hnot]
  rw [hq, sub_self, abs_zero]
  positivity

end HeavyHittersAndQuantile

/-! ### 5. Open Problems -/

section OpenProblems

/-- Open problem on the optimal width base for `k`-parallel approximate counting: for `n ≫ k ≥ 1`,
any length-`n` ROBP solving `ApproxCount_{k-parallel}[n, n / 3]` has width at least `(c * n) ^ k`
for some universal constant `c > 0`. -/
def KParallelLinearBaseWidthConj : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ P : ROBP.{0, 0, 0} n (Fin k → Fin 2) (Fin k → ℝ),
      ComputesApproxCountParallel k n ((n : ℝ) / 3) P →
        (c * (n : ℝ)) ^ k ≤ (P.width : ℝ)

/-- List-only heavy hitters relation: the output tuple `out : Fin k → Fin U` contains every
element of `Fin U` appearing at least `n / k` times in `x`, without frequency estimates. -/
def HeavyHittersListOnlyRel (n U k : ℕ) (x : Fin n → Fin U) (out : Fin k → Fin U) : Prop :=
  ∀ u : Fin U, (n : ℝ) / k ≤ (letterFreq u x : ℝ) → ∃ r : Fin k, out r = u

/-- Pointwise characterization of `HeavyHittersListOnlyRel`. -/
@[grind =]
lemma heavyHittersListOnlyRel_iff {n U k : ℕ} {x : Fin n → Fin U} {out : Fin k → Fin U} :
    HeavyHittersListOnlyRel n U k x out ↔
      ∀ u : Fin U, (n : ℝ) / k ≤ (letterFreq u x : ℝ) → ∃ r : Fin k, out r = u := Iff.rfl

/-- Open problem on the space complexity of list-only heavy hitters: for `min {n, U} ≫ k ≥ 2`,
any deterministic streaming algorithm computing `HeavyHittersListOnlyRel n U k` uses
`Ω(k * log (n / k))` bits of space. -/
def HeavyHittersListOnlyConj : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 2 ≤ k → ∃ N : ℕ, ∀ n U : ℕ, N ≤ n → N ≤ U →
    ∀ (S : Type) [Fintype S] (A : Cslib.Streaming.Algorithm S (Fin U) (Fin k → Fin U)),
      (∀ x : Fin n → Fin U, HeavyHittersListOnlyRel n U k x (A.run (List.ofFn x))) →
        c * (k : ℝ) * Real.logb 2 ((n : ℝ) / (k : ℝ)) ≤ Real.logb 2 (Fintype.card S : ℝ)

end OpenProblems

end Papers.arxiv_2406_12149
