module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jiang Zhou, "A combinatorial problem related to the classical probability", arXiv:2405.02577v1,
https://arxiv.org/abs/2405.02577v1 (Discrete Mathematics, 2024; DOI: 10.1016/j.disc.2024.114067).
Original paper copyright (c) 2024 Jiang Zhou, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Combinatorics.SetFamily.Intersecting
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.UniformOn

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Positivity

/-!
# Classical Probability Events, Pairwise Independence, and Intersecting Families

This module formalizes the classical finite probability setup on `Fin n`, the pairwise
independence condition, intersecting families of pairwise independent events, and the basic
extremal invariants `f(n)` (`ProbabilityTheory.maxPairwiseIndepCount`) and `g(n)`
(`ProbabilityTheory.maxIntersectingIndepCount`), together with `f(n) = g(n) + 1` and the exact
value `g(p) = 2` for primes `p`.

## Main declarations

- `ProbabilityTheory.classicalMeasure`: the uniform probability measure `uniformOn Set.univ` on
  `Fin n` with the discrete measurable space `⊤`.
- `ProbabilityTheory.classicalMeasure_apply_finset`,
  `ProbabilityTheory.indepSet_classicalMeasure_iff`,
  `ProbabilityTheory.indepSet_classicalMeasure_iff_real`: equivalence between
  `ProbabilityTheory.IndepSet` under `classicalMeasure n` and `#(A ∩ B) = n⁻¹ * #A * #B`.
- `ProbabilityTheory.IsPairwiseIndepEvents`, `ProbabilityTheory.IsIntersectingIndepFamily`:
  pairwise independent event families and intersecting pairwise independent families.
- `ProbabilityTheory.maxPairwiseIndepCount`, `ProbabilityTheory.maxIntersectingIndepCount`:
  maximum cardinalities `f(n)` and `g(n)` with attainment and bound APIs.
- `ProbabilityTheory.maxPairwiseIndepCount_eq_maxIntersectingIndepCount_add_one`:
  the identity `f(n) = g(n) + 1`.
- `ProbabilityTheory.maxIntersectingIndepCount_of_prime`,
  `ProbabilityTheory.maxPairwiseIndepCount_of_prime`: exact evaluations `g(p) = 2` and `f(p) = 3`
  for every prime `p`.
-/

@[expose] public section

open Finset MeasureTheory
open ProbabilityTheory

namespace Papers.arxiv_2405_02577

namespace ProbabilityTheory

section ClassicalModel

/-- The classical uniform probability measure on the finite sample space `Fin n`, defined as
`ProbabilityTheory.uniformOn Set.univ` with respect to the discrete `σ`-algebra `⊤`. -/
noncomputable def classicalMeasure (n : ℕ) : @Measure (Fin n) ⊤ :=
  @uniformOn (Fin n) ⊤ Set.univ

/-- Definitional unfolding of `ProbabilityTheory.classicalMeasure`. -/
theorem classicalMeasure_def (n : ℕ) :
    classicalMeasure n = @uniformOn (Fin n) ⊤ Set.univ := rfl

/-- When `0 < n`, `classicalMeasure n` is a probability measure on `(Fin n, ⊤)`. -/
theorem isProbabilityMeasure_classicalMeasure {n : ℕ} (hn : 0 < n) :
    @IsProbabilityMeasure (Fin n) ⊤ (classicalMeasure n) := by
  let _ : MeasurableSpace (Fin n) := ⊤
  have hne : (Set.univ : Set (Fin n)).Nonempty := ⟨⟨0, hn⟩, Set.mem_univ _⟩
  exact isProbabilityMeasure_uniformOn' Set.finite_univ hne MeasurableSet.univ

/-- Formula for the classical probability of a finite event `A : Finset (Fin n)`:
`P(A) = |A| / n`. -/
theorem classicalMeasure_apply_finset (n : ℕ) (A : Finset (Fin n)) :
    classicalMeasure n (A : Set (Fin n)) = (#A : ENNReal) / n := by
  let _ : MeasurableSpace (Fin n) := ⊤
  have h := uniformOn_apply_finset' (s := (Finset.univ : Finset (Fin n))) (t := A)
    trivial trivial
  simpa [classicalMeasure_def, Finset.coe_univ] using h

/-- Equivalence between `ProbabilityTheory.IndepSet` under `classicalMeasure n` (`0 < n`) and
the integer cross-multiplication equation `n * #(A ∩ B) = #A * #B`. -/
theorem indepSet_classicalMeasure_iff {n : ℕ} (hn : 0 < n) (A B : Finset (Fin n)) :
    @IndepSet (Fin n) ⊤ (A : Set (Fin n)) (B : Set (Fin n)) (classicalMeasure n) ↔
      n * #(A ∩ B) = #A * #B := by
  let _ : MeasurableSpace (Fin n) := ⊤
  have _ : IsProbabilityMeasure (classicalMeasure n) := isProbabilityMeasure_classicalMeasure hn
  have hind := @indepSet_iff_measure_inter_eq_mul (Fin n) ⊤ (A : Set (Fin n)) (B : Set (Fin n))
    trivial trivial (classicalMeasure n) inferInstance
  rw [hind, ← Finset.coe_inter, classicalMeasure_apply_finset, classicalMeasure_apply_finset,
    classicalMeasure_apply_finset]
  have hn0 : (n : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hlhs_top : ((#(A ∩ B) : ENNReal) / n) ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.natCast_ne_top _) hn0
  have hrhs_top : ((#A : ENNReal) / n) * ((#B : ENNReal) / n) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) hn0)
      (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) hn0)
  rw [← ENNReal.toReal_eq_toReal_iff' hlhs_top hrhs_top]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_natCast]
  have hn_real : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  constructor
  · intro h
    have hR : (n : ℝ) * #(A ∩ B) = #A * #B := by
      have h' := congrArg (· * (n : ℝ) * n) h
      field_simp [hn_real] at h'
      linarith
    exact_mod_cast hR
  · intro h
    have hR : (n : ℝ) * #(A ∩ B) = #A * #B := by exact_mod_cast h
    field_simp [hn_real]
    linarith

/-- Real-valued equivalence for `(1.2)`: two events `A, B ⊆ Fin n` (`0 < n`) are independent iff
`(#(A ∩ B) : ℝ) = (n : ℝ)⁻¹ * #A * #B`. -/
theorem indepSet_classicalMeasure_iff_real {n : ℕ} (hn : 0 < n) (A B : Finset (Fin n)) :
    @IndepSet (Fin n) ⊤ (A : Set (Fin n)) (B : Set (Fin n)) (classicalMeasure n) ↔
      (#(A ∩ B) : ℝ) = (n : ℝ)⁻¹ * #A * #B := by
  rw [indepSet_classicalMeasure_iff hn]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  constructor
  · intro h
    have hR : (n : ℝ) * #(A ∩ B) = #A * #B := by exact_mod_cast h
    calc
      (#(A ∩ B) : ℝ) = (n : ℝ)⁻¹ * ((n : ℝ) * #(A ∩ B)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hn_ne, one_mul]
      _ = (n : ℝ)⁻¹ * #A * #B := by rw [hR]; ring
  · intro h
    have hR : (n : ℝ) * #(A ∩ B) = #A * #B := by
      calc
        (n : ℝ) * #(A ∩ B) = (n : ℝ) * ((n : ℝ)⁻¹ * #A * #B) := by rw [h]
        _ = #A * #B := by rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hn_ne, one_mul]
    exact_mod_cast hR

end ClassicalModel

section PairwiseAndIntersecting

/-- A finite family `ℱ : Finset (Finset (Fin n))` consists of *pairwise independent events* on
`Fin n` if any two distinct members `A, B ∈ ℱ` satisfy `n * #(A ∩ B) = #A * #B`. -/
def IsPairwiseIndepEvents (n : ℕ) (ℱ : Finset (Finset (Fin n))) : Prop :=
  ∀ A ∈ ℱ, ∀ B ∈ ℱ, A ≠ B → n * #(A ∩ B) = #A * #B

/-- Definitional unfolding of `ProbabilityTheory.IsPairwiseIndepEvents`. -/
theorem isPairwiseIndepEvents_def (n : ℕ) (ℱ : Finset (Finset (Fin n))) :
    IsPairwiseIndepEvents n ℱ =
      (∀ A ∈ ℱ, ∀ B ∈ ℱ, A ≠ B → n * #(A ∩ B) = #A * #B) := rfl

/-- Characterization of `ProbabilityTheory.IsPairwiseIndepEvents`. -/
@[simp, grind =]
theorem isPairwiseIndepEvents_iff {n : ℕ} {ℱ : Finset (Finset (Fin n))} :
    IsPairwiseIndepEvents n ℱ ↔ ∀ A ∈ ℱ, ∀ B ∈ ℱ, A ≠ B → n * #(A ∩ B) = #A * #B :=
  Iff.rfl

/-- For `0 < n`, `IsPairwiseIndepEvents n ℱ` is equivalent to pairwise `IndepSet` under
`classicalMeasure n`. -/
theorem isPairwiseIndepEvents_iff_indepSet {n : ℕ} (hn : 0 < n)
    {ℱ : Finset (Finset (Fin n))} :
    IsPairwiseIndepEvents n ℱ ↔
      (ℱ : Set (Finset (Fin n))).Pairwise fun A B ↦
        @IndepSet (Fin n) ⊤ (A : Set (Fin n)) (B : Set (Fin n)) (classicalMeasure n) := by
  simp only [isPairwiseIndepEvents_iff, Set.Pairwise, Finset.mem_coe,
    indepSet_classicalMeasure_iff hn]

/-- For `0 < n`, `IsPairwiseIndepEvents n ℱ` is equivalent to `#(A ∩ B) = n⁻¹ * #A * #B` over
`ℝ` for all distinct `A, B ∈ ℱ`. -/
theorem isPairwiseIndepEvents_iff_real {n : ℕ} (hn : 0 < n) {ℱ : Finset (Finset (Fin n))} :
    IsPairwiseIndepEvents n ℱ ↔
      ∀ A ∈ ℱ, ∀ B ∈ ℱ, A ≠ B → (#(A ∩ B) : ℝ) = (n : ℝ)⁻¹ * #A * #B := by
  simp only [isPairwiseIndepEvents_iff]
  refine forall₅_congr fun A _ B _ _ ↦ ?_
  rw [← indepSet_classicalMeasure_iff hn, indepSet_classicalMeasure_iff_real hn]

/-- A finite family `ℱ : Finset (Finset (Fin n))` is an *intersecting pairwise independent
family* if it is intersecting (`Set.Intersecting`) and satisfies `IsPairwiseIndepEvents n ℱ`. -/
def IsIntersectingIndepFamily (n : ℕ) (ℱ : Finset (Finset (Fin n))) : Prop :=
  (ℱ : Set (Finset (Fin n))).Intersecting ∧ IsPairwiseIndepEvents n ℱ

/-- Definitional unfolding of `ProbabilityTheory.IsIntersectingIndepFamily`. -/
theorem isIntersectingIndepFamily_def (n : ℕ) (ℱ : Finset (Finset (Fin n))) :
    IsIntersectingIndepFamily n ℱ =
      ((ℱ : Set (Finset (Fin n))).Intersecting ∧ IsPairwiseIndepEvents n ℱ) := rfl

/-- Characterization of `ProbabilityTheory.IsIntersectingIndepFamily`. -/
@[simp, grind =]
theorem isIntersectingIndepFamily_iff {n : ℕ} {ℱ : Finset (Finset (Fin n))} :
    IsIntersectingIndepFamily n ℱ ↔
      (ℱ : Set (Finset (Fin n))).Intersecting ∧ IsPairwiseIndepEvents n ℱ :=
  Iff.rfl

/-- An intersecting family `ℱ` of events satisfies `(A ∩ B).Nonempty` for all `A, B ∈ ℱ`. -/
theorem intersecting_iff_nonempty_inter {n : ℕ} {ℱ : Finset (Finset (Fin n))} :
    (ℱ : Set (Finset (Fin n))).Intersecting ↔ ∀ A ∈ ℱ, ∀ B ∈ ℱ, (A ∩ B).Nonempty := by
  simp only [Set.Intersecting, Finset.mem_coe, Finset.disjoint_iff_inter_eq_empty,
    Finset.nonempty_iff_ne_empty]

/-- Every member of an intersecting pairwise independent family is nonempty. -/
theorem IsIntersectingIndepFamily.nonempty_of_mem {n : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hℱ : IsIntersectingIndepFamily n ℱ) {A : Finset (Fin n)} (hA : A ∈ ℱ) : A.Nonempty := by
  have hne := intersecting_iff_nonempty_inter.mp hℱ.1 A hA A hA
  rwa [Finset.inter_self] at hne

/-- Adding `∅` to any pairwise independent family preserves pairwise independence. -/
theorem IsPairwiseIndepEvents.insert_empty {n : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hℱ : IsPairwiseIndepEvents n ℱ) : IsPairwiseIndepEvents n (insert ∅ ℱ) := by
  rw [isPairwiseIndepEvents_iff] at hℱ ⊢
  intro A hA B hB hne
  rcases Finset.mem_insert.mp hA with rfl | hA <;> rcases Finset.mem_insert.mp hB with rfl | hB
  · exact absurd rfl hne
  · simp
  · simp
  · exact hℱ A hA B hB hne

/-- Adding `Finset.univ` to any pairwise independent family preserves pairwise independence. -/
theorem IsPairwiseIndepEvents.insert_univ {n : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hℱ : IsPairwiseIndepEvents n ℱ) : IsPairwiseIndepEvents n (insert Finset.univ ℱ) := by
  rw [isPairwiseIndepEvents_iff] at hℱ ⊢
  intro A hA B hB hne
  rcases Finset.mem_insert.mp hA with rfl | hA <;> rcases Finset.mem_insert.mp hB with rfl | hB
  · exact absurd rfl hne
  · simp [Fintype.card_fin]
  · simp [Fintype.card_fin, mul_comm]
  · exact hℱ A hA B hB hne

/-- Adding `Finset.univ` to an intersecting pairwise independent family on `Fin n` (`0 < n`)
preserves `IsIntersectingIndepFamily`. -/
theorem IsIntersectingIndepFamily.insert_univ {n : ℕ} (hn : 0 < n)
    {ℱ : Finset (Finset (Fin n))} (hℱ : IsIntersectingIndepFamily n ℱ) :
    IsIntersectingIndepFamily n (insert Finset.univ ℱ) := by
  refine ⟨?_, hℱ.2.insert_univ⟩
  rw [intersecting_iff_nonempty_inter]
  intro A hA B hB
  rcases Finset.mem_insert.mp hA with rfl | hA <;> rcases Finset.mem_insert.mp hB with rfl | hB
  · exact ⟨⟨0, hn⟩, by simp⟩
  · simpa [Finset.univ_inter] using hℱ.nonempty_of_mem hB
  · simpa [Finset.inter_univ] using hℱ.nonempty_of_mem hA
  · exact intersecting_iff_nonempty_inter.mp hℱ.1 A hA B hB

/-- Erasing `∅` from a pairwise independent family yields an intersecting pairwise independent
family. -/
theorem IsPairwiseIndepEvents.erase_empty_isIntersecting {n : ℕ}
    {ℱ : Finset (Finset (Fin n))} (hℱ : IsPairwiseIndepEvents n ℱ) :
    IsIntersectingIndepFamily n (ℱ.erase ∅) := by
  refine ⟨intersecting_iff_nonempty_inter.mpr fun A hA B hB ↦ ?_, ?_⟩
  · rw [Finset.mem_erase] at hA hB
    rcases eq_or_ne A B with rfl | hne
    · simpa [Finset.inter_self, Finset.nonempty_iff_ne_empty] using hA.1
    · have hid := isPairwiseIndepEvents_iff.mp hℱ A hA.2 B hB.2 hne
      have hposA : 0 < #A := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hA.1)
      have hposB : 0 < #B := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hB.1)
      have hpos : 0 < #(A ∩ B) := by nlinarith
      exact Finset.card_pos.mp hpos
  · rw [isPairwiseIndepEvents_iff] at hℱ ⊢
    intro A hA B hB hne
    exact hℱ A (Finset.mem_of_mem_erase hA) B (Finset.mem_of_mem_erase hB) hne

/-- The empty family satisfies `IsPairwiseIndepEvents`. -/
theorem isPairwiseIndepEvents_empty (n : ℕ) : IsPairwiseIndepEvents n ∅ :=
  fun _ hA ↦ absurd hA (Finset.notMem_empty _)

/-- The empty family satisfies `IsIntersectingIndepFamily`. -/
theorem isIntersectingIndepFamily_empty (n : ℕ) : IsIntersectingIndepFamily n ∅ :=
  ⟨by simpa using Set.intersecting_empty, isPairwiseIndepEvents_empty n⟩

end PairwiseAndIntersecting

section ExtremalCounts

/-- Maximum number `f(n)` of pairwise independent events on a sample space of size `n`. -/
noncomputable def maxPairwiseIndepCount (n : ℕ) : ℕ :=
  sSup {t : ℕ | ∃ ℱ : Finset (Finset (Fin n)), IsPairwiseIndepEvents n ℱ ∧ #ℱ = t}

/-- Definitional unfolding of `ProbabilityTheory.maxPairwiseIndepCount`. -/
theorem maxPairwiseIndepCount_def (n : ℕ) :
    maxPairwiseIndepCount n =
      sSup {t : ℕ | ∃ ℱ : Finset (Finset (Fin n)), IsPairwiseIndepEvents n ℱ ∧ #ℱ = t} := rfl

/-- Maximum cardinality `g(n)` of an intersecting family on `Fin n` satisfying `(1.2)`. -/
noncomputable def maxIntersectingIndepCount (n : ℕ) : ℕ :=
  sSup {t : ℕ | ∃ ℱ : Finset (Finset (Fin n)), IsIntersectingIndepFamily n ℱ ∧ #ℱ = t}

/-- Definitional unfolding of `ProbabilityTheory.maxIntersectingIndepCount`. -/
theorem maxIntersectingIndepCount_def (n : ℕ) :
    maxIntersectingIndepCount n =
      sSup {t : ℕ | ∃ ℱ : Finset (Finset (Fin n)), IsIntersectingIndepFamily n ℱ ∧ #ℱ = t} :=
  rfl

private lemma bddAbove_pairwiseIndepCount (n : ℕ) :
    BddAbove {t : ℕ | ∃ ℱ : Finset (Finset (Fin n)), IsPairwiseIndepEvents n ℱ ∧ #ℱ = t} :=
  ⟨Fintype.card (Finset (Fin n)), fun _ ⟨ℱ, _, hcard⟩ ↦ hcard ▸ Finset.card_le_univ ℱ⟩

private lemma bddAbove_intersectingIndepCount (n : ℕ) :
    BddAbove {t : ℕ | ∃ ℱ : Finset (Finset (Fin n)), IsIntersectingIndepFamily n ℱ ∧ #ℱ = t} :=
  ⟨Fintype.card (Finset (Fin n)), fun _ ⟨ℱ, _, hcard⟩ ↦ hcard ▸ Finset.card_le_univ ℱ⟩

/-- There exists a pairwise independent family attaining `maxPairwiseIndepCount n`. -/
theorem exists_isPairwiseIndepEvents_card_eq (n : ℕ) :
    ∃ ℱ : Finset (Finset (Fin n)), IsPairwiseIndepEvents n ℱ ∧ #ℱ = maxPairwiseIndepCount n := by
  have hmem : maxPairwiseIndepCount n ∈
      {t : ℕ | ∃ ℱ : Finset (Finset (Fin n)), IsPairwiseIndepEvents n ℱ ∧ #ℱ = t} :=
    Nat.sSup_mem ⟨0, ∅, isPairwiseIndepEvents_empty n, Finset.card_empty⟩
      (bddAbove_pairwiseIndepCount n)
  exact hmem

/-- Every pairwise independent family on `Fin n` has cardinality at most
`maxPairwiseIndepCount n`. -/
theorem card_le_maxPairwiseIndepCount {n : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hℱ : IsPairwiseIndepEvents n ℱ) : #ℱ ≤ maxPairwiseIndepCount n :=
  le_csSup (bddAbove_pairwiseIndepCount n) ⟨ℱ, hℱ, rfl⟩

/-- Upper-bound characterization for `maxPairwiseIndepCount n`. -/
theorem maxPairwiseIndepCount_le_iff {n m : ℕ} :
    maxPairwiseIndepCount n ≤ m ↔
      ∀ ℱ : Finset (Finset (Fin n)), IsPairwiseIndepEvents n ℱ → #ℱ ≤ m :=
  ⟨fun h _ hℱ ↦ (card_le_maxPairwiseIndepCount hℱ).trans h,
    fun h ↦ csSup_le ⟨0, ∅, isPairwiseIndepEvents_empty n, Finset.card_empty⟩
      fun _ ⟨ℱ, hℱ, hcard⟩ ↦ hcard ▸ h ℱ hℱ⟩

/-- There exists an intersecting pairwise independent family attaining
`maxIntersectingIndepCount n`. -/
theorem exists_isIntersectingIndepFamily_card_eq (n : ℕ) :
    ∃ ℱ : Finset (Finset (Fin n)),
      IsIntersectingIndepFamily n ℱ ∧ #ℱ = maxIntersectingIndepCount n := by
  have hmem : maxIntersectingIndepCount n ∈
      {t : ℕ | ∃ ℱ : Finset (Finset (Fin n)), IsIntersectingIndepFamily n ℱ ∧ #ℱ = t} :=
    Nat.sSup_mem ⟨0, ∅, isIntersectingIndepFamily_empty n, Finset.card_empty⟩
      (bddAbove_intersectingIndepCount n)
  exact hmem

/-- Every intersecting pairwise independent family on `Fin n` has cardinality at most
`maxIntersectingIndepCount n`. -/
theorem card_le_maxIntersectingIndepCount {n : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hℱ : IsIntersectingIndepFamily n ℱ) : #ℱ ≤ maxIntersectingIndepCount n :=
  le_csSup (bddAbove_intersectingIndepCount n) ⟨ℱ, hℱ, rfl⟩

/-- Upper-bound characterization for `maxIntersectingIndepCount n`. -/
theorem maxIntersectingIndepCount_le_iff {n m : ℕ} :
    maxIntersectingIndepCount n ≤ m ↔
      ∀ ℱ : Finset (Finset (Fin n)), IsIntersectingIndepFamily n ℱ → #ℱ ≤ m :=
  ⟨fun h _ hℱ ↦ (card_le_maxIntersectingIndepCount hℱ).trans h,
    fun h ↦ csSup_le ⟨0, ∅, isIntersectingIndepFamily_empty n, Finset.card_empty⟩
      fun _ ⟨ℱ, hℱ, hcard⟩ ↦ hcard ▸ h ℱ hℱ⟩

/-- Every maximum intersecting pairwise independent family on `Fin n` (`0 < n`) contains
`Finset.univ`. -/
theorem univ_mem_of_isIntersectingIndepFamily_card_eq {n : ℕ} (hn : 0 < n)
    {ℱ : Finset (Finset (Fin n))} (hℱ : IsIntersectingIndepFamily n ℱ)
    (hmax : #ℱ = maxIntersectingIndepCount n) : Finset.univ ∈ ℱ := by
  by_contra huniv
  have hle := card_le_maxIntersectingIndepCount (hℱ.insert_univ hn)
  rw [Finset.card_insert_of_notMem huniv, hmax] at hle
  omega

/-- Fundamental identity `f(n) = g(n) + 1` for every `n`. -/
theorem maxPairwiseIndepCount_eq_maxIntersectingIndepCount_add_one (n : ℕ) :
    maxPairwiseIndepCount n = maxIntersectingIndepCount n + 1 := by
  apply le_antisymm
  · rw [maxPairwiseIndepCount_le_iff]
    intro ℱ hℱ
    have hinter := hℱ.erase_empty_isIntersecting
    have hle := card_le_maxIntersectingIndepCount hinter
    by_cases hempty : (∅ : Finset (Fin n)) ∈ ℱ
    · have hcard := Finset.card_erase_add_one hempty
      omega
    · have hcard : #(ℱ.erase ∅) = #ℱ := by rw [Finset.erase_eq_of_notMem hempty]
      omega
  · obtain ⟨ℱ, hℱ, hcard⟩ := exists_isIntersectingIndepFamily_card_eq n
    have hempty : (∅ : Finset (Fin n)) ∉ ℱ := fun hmem ↦ by
      have hne := hℱ.nonempty_of_mem hmem
      exact Finset.not_nonempty_empty hne
    have hle := card_le_maxPairwiseIndepCount hℱ.2.insert_empty
    rwa [Finset.card_insert_of_notMem hempty, hcard] at hle

end ExtremalCounts

section PrimeAndSmallOrders

/-- For any prime `p`, the maximum cardinality `g(p)` of an intersecting pairwise independent
family on `Fin p` is `2`. -/
theorem maxIntersectingIndepCount_of_prime {p : ℕ} (hp : p.Prime) :
    maxIntersectingIndepCount p = 2 := by
  have hp_pos : 0 < p := hp.pos
  apply le_antisymm
  · rw [maxIntersectingIndepCount_le_iff]
    intro ℱ hℱ
    have hsub : ∀ A ∈ ℱ.erase Finset.univ, ∀ B ∈ ℱ.erase Finset.univ, A = B := by
      intro A hA B hB
      by_contra hne
      rw [Finset.mem_erase] at hA hB
      have hid := isPairwiseIndepEvents_iff.mp hℱ.2 A hA.2 B hB.2 hne
      have hdvd : p ∣ #A * #B := ⟨#(A ∩ B), hid.symm⟩
      have hA_pos : 0 < #A := Finset.card_pos.mpr (hℱ.nonempty_of_mem hA.2)
      have hB_pos : 0 < #B := Finset.card_pos.mpr (hℱ.nonempty_of_mem hB.2)
      have hA_lt : #A < p := by
        simpa [Fintype.card_fin] using Finset.card_lt_card
          (Finset.ssubset_univ_iff.mpr hA.1)
      have hB_lt : #B < p := by
        simpa [Fintype.card_fin] using Finset.card_lt_card
          (Finset.ssubset_univ_iff.mpr hB.1)
      rcases hp.dvd_mul.mp hdvd with hdivA | hdivB
      · exact absurd (Nat.le_of_dvd hA_pos hdivA) (not_le_of_gt hA_lt)
      · exact absurd (Nat.le_of_dvd hB_pos hdivB) (not_le_of_gt hB_lt)
    have hcard_erase : #(ℱ.erase Finset.univ) ≤ 1 := Finset.card_le_one.mpr hsub
    by_cases huniv : Finset.univ ∈ ℱ
    · have := Finset.card_erase_add_one huniv
      omega
    · have : #(ℱ.erase Finset.univ) = #ℱ := by rw [Finset.erase_eq_of_notMem huniv]
      omega
  · let pt : Fin p := ⟨0, hp_pos⟩
    let ℱ₀ : Finset (Finset (Fin p)) := {{pt}, Finset.univ}
    have hne : ({pt} : Finset (Fin p)) ≠ Finset.univ := fun h ↦ by
      have hc := congrArg Finset.card h
      simp only [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at hc
      have h2 := hp.two_le
      omega
    have hinter : (ℱ₀ : Set (Finset (Fin p))).Intersecting := by
      rw [intersecting_iff_nonempty_inter]
      intro A hA B hB
      simp only [ℱ₀, Finset.mem_insert, Finset.mem_singleton] at hA hB
      rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
      · simp
      · simp
      · simp
      · exact ⟨pt, by simp⟩
    have hindep : IsPairwiseIndepEvents p ℱ₀ := by
      rw [isPairwiseIndepEvents_iff]
      intro A hA B hB hAB
      simp only [ℱ₀, Finset.mem_insert, Finset.mem_singleton] at hA hB
      rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
      · exact absurd rfl hAB
      · simp [Fintype.card_fin]
      · simp [Fintype.card_fin]
      · exact absurd rfl hAB
    have hle := card_le_maxIntersectingIndepCount ⟨hinter, hindep⟩
    simpa [ℱ₀, Finset.card_pair hne] using hle

/-- For any prime `p`, the maximum number `f(p)` of pairwise independent events on `Fin p` is `3`.
-/
theorem maxPairwiseIndepCount_of_prime {p : ℕ} (hp : p.Prime) :
    maxPairwiseIndepCount p = 3 := by
  rw [maxPairwiseIndepCount_eq_maxIntersectingIndepCount_add_one p,
    maxIntersectingIndepCount_of_prime hp]

end PrimeAndSmallOrders

end ProbabilityTheory

end Papers.arxiv_2405_02577
