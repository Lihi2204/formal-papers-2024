module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darsana N, S. S. Rout, "Zeros and $S$-units
   in sums of terms of recurrence sequences in function fields", arXiv:2408.09448,
   https://arxiv.org/abs/2408.09448. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2408_09448.TwoRecurrence

/-!
# Three-Recurrence Pair Partitions and Propositions 5.2–5.3

This module defines the root-pair partition structure for three simple linear recurrence sequences
`U_n + V_m + W_ℓ = 0` (`\eqref{eq22}`) under three-term non-cancellation (`\eqref{eq11}`), proves
the two-term partition dichotomy, and establishes the repaired Propositions 5.2 and 5.3
(`\label{thm2prop1}`, `\label{thm2prop2}`) of Darsana N and S. S. Rout, *"Zeros and $S$-units in
sums of terms of recurrence sequences in function fields"* (`arXiv:2408.09448v2`), all proved
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2408.09448».ThreeRecurrenceMatching`: root-index decomposition into three matched
  pair blocks `(I₁₂ ↔ J₁₂)`, `(Fin d₁ \ I₁₂ ↔ K₁₃)`, and `(Fin d₂ \ J₁₂ ↔ Fin d₃ \ K₁₃)`.
* `Papers.«arxiv-2408.09448».subBinetSeq`: partial Binet sum over a root-index subset.
* `Papers.«arxiv-2408.09448».MatchesThreeProg`, `TwoRecurrenceNegMatched`,
  `ThreeRecurrenceInfiniteFamily`, `HasTwoTermZeroSumPartition`: predicates describing two-term
  matching partitions and infinite solution families.
* `Papers.«arxiv-2408.09448».twoTerm_partition_dichotomy`: general dichotomy for triples admitting
  a two-term vanishing partition.
* `Papers.«arxiv-2408.09448».proposition2_twoTerm_ge_add`,
  `Papers.«arxiv-2408.09448».proposition2_twoTerm_eq_add_eval`: repaired Proposition 5.2
  (`\label{thm2prop1}`).
* `Papers.«arxiv-2408.09448».proposition3_twoTerm_lt_add`,
  `Papers.«arxiv-2408.09448».proposition3_twoTerm_lt_add_eval`: repaired Proposition 5.3
  (`\label{thm2prop2}`).
* `Papers.«arxiv-2408.09448».extract_hasTwoTermZeroSumPartition`: converts a pairwise-disjoint
  2-term minimal vanishing partition of `Fin d₁ ⊕ (Fin d₂ ⊕ Fin d₃)` into
  `HasTwoTermZeroSumPartition`.

## Source correspondence

* `main.tex` (`arXiv:2408.09448v2`):
  * Section 5, Proposition 5.2 (`\label{thm2prop1}`): `proposition2_twoTerm_ge_add`,
    `proposition2_twoTerm_eq_add_eval`.
  * Section 5, Proposition 5.3 (`\label{thm2prop2}`): `proposition3_twoTerm_lt_add_of_lt`,
    `proposition3_twoTerm_lt_add`, `proposition3_twoTerm_lt_add_eval`.
-/

@[expose] public section

noncomputable section

open Finset TauCeti
open scoped BigOperators

namespace Papers.arxiv_2408_09448

/-! ### 1. Sub-recurrence partitions and synchronized arithmetic-progression families -/

section SubRecurrencePartitions

/-- A decomposition of three recurrence index sets `Fin d₁`, `Fin d₂`, `Fin d₃` into three
matched pair blocks `(I₁₂ ↔ J₁₂)`, `(Fin d₁ \ I₁₂ ↔ K₁₃)`, and `(Fin d₂ \ J₁₂ ↔ Fin d₃ \ K₁₃)`
corresponding to two-term minimal vanishing subsums in `U_n + V_m + W_ℓ = 0`. -/
@[ext]
structure ThreeRecurrenceMatching (d₁ d₂ d₃ : ℕ) where
  /-- Indices of `U` paired with `V`. -/
  I₁₂ : Finset (Fin d₁)
  /-- Indices of `V` paired with `U`. -/
  J₁₂ : Finset (Fin d₂)
  /-- Indices of `W` paired with `U`. -/
  K₁₃ : Finset (Fin d₃)
  /-- Bijection matching `I₁₂` with `J₁₂`. -/
  σ₁₂ : I₁₂ ≃ J₁₂
  /-- Bijection matching `Finset.univ \ I₁₂` with `K₁₃`. -/
  σ₁₃ : (Finset.univ \ I₁₂ : Finset (Fin d₁)) ≃ K₁₃
  /-- Bijection matching `Finset.univ \ J₁₂` with `Finset.univ \ K₁₃`. -/
  σ₂₃ : (Finset.univ \ J₁₂ : Finset (Fin d₂)) ≃ (Finset.univ \ K₁₃ : Finset (Fin d₃))

/-- There are only finitely many `ThreeRecurrenceMatching d₁ d₂ d₃`. -/
theorem finite_threeRecurrenceMatching (d₁ d₂ d₃ : ℕ) :
    Finite (ThreeRecurrenceMatching d₁ d₂ d₃) := by
  let enc : ThreeRecurrenceMatching d₁ d₂ d₃ →
      Finset (Fin d₁) × Finset (Fin d₂) × Finset (Fin d₃) ×
        (Fin d₁ → Option (Fin d₂)) × (Fin d₁ → Option (Fin d₃)) ×
        (Fin d₂ → Option (Fin d₃)) :=
    fun M ↦
      (M.I₁₂, M.J₁₂, M.K₁₃,
        fun i ↦ if h : i ∈ M.I₁₂ then some (M.σ₁₂ ⟨i, h⟩).1 else none,
        fun i ↦ if h : i ∈ (Finset.univ \ M.I₁₂ : Finset (Fin d₁)) then
          some (M.σ₁₃ ⟨i, h⟩).1 else none,
        fun j ↦ if h : j ∈ (Finset.univ \ M.J₁₂ : Finset (Fin d₂)) then
          some (M.σ₂₃ ⟨j, h⟩).1 else none)
  refine Finite.of_injective enc fun M₁ M₂ h ↦ ?_
  rcases M₁ with ⟨I₁, J₁, K₁, σ₁₂, σ₁₃, σ₂₃⟩
  rcases M₂ with ⟨I₂, J₂, K₂, τ₁₂, τ₁₃, τ₂₃⟩
  simp only [enc, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, h12, h13, h23⟩ := h
  congr 1
  · apply Equiv.ext
    rintro ⟨i, hi⟩
    apply Subtype.ext
    have hval := congrFun h12 i
    simp only [dite_eq_left hi, Option.some.injEq] at hval
    exact hval
  · apply Equiv.ext
    rintro ⟨i, hi⟩
    apply Subtype.ext
    have hval := congrFun h13 i
    simp only [dite_eq_left hi, Option.some.injEq] at hval
    exact hval
  · apply Equiv.ext
    rintro ⟨j, hj⟩
    apply Subtype.ext
    have hval := congrFun h23 j
    simp only [dite_eq_left hj, Option.some.injEq] at hval
    exact hval

/-- Cardinality identities relating the three block sizes of a `ThreeRecurrenceMatching` to
`d₁, d₂, d₃`. -/
theorem card_matching_relations {d₁ d₂ d₃ : ℕ} (M : ThreeRecurrenceMatching d₁ d₂ d₃) :
    M.I₁₂.card = M.J₁₂.card ∧
    (Finset.univ \ M.I₁₂ : Finset (Fin d₁)).card = M.K₁₃.card ∧
    (Finset.univ \ M.J₁₂ : Finset (Fin d₂)).card = (Finset.univ \ M.K₁₃ : Finset (Fin d₃)).card ∧
    d₁ = M.I₁₂.card + (Finset.univ \ M.I₁₂ : Finset (Fin d₁)).card ∧
    d₂ = M.J₁₂.card + (Finset.univ \ M.J₁₂ : Finset (Fin d₂)).card ∧
    d₃ = M.K₁₃.card + (Finset.univ \ M.K₁₃ : Finset (Fin d₃)).card := by
  have hc12 : M.I₁₂.card = M.J₁₂.card := by
    simpa only [Fintype.card_coe] using Fintype.card_congr M.σ₁₂
  have hc13 : (Finset.univ \ M.I₁₂ : Finset (Fin d₁)).card = M.K₁₃.card := by
    simpa only [Fintype.card_coe] using Fintype.card_congr M.σ₁₃
  have hc23 : (Finset.univ \ M.J₁₂ : Finset (Fin d₂)).card =
      (Finset.univ \ M.K₁₃ : Finset (Fin d₃)).card := by
    simpa only [Fintype.card_coe] using Fintype.card_congr M.σ₂₃
  have hd1 : d₁ = M.I₁₂.card + (Finset.univ \ M.I₁₂ : Finset (Fin d₁)).card := by
    have hs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ M.I₁₂)
    rw [Finset.card_univ, Fintype.card_fin, add_comm] at hs
    exact hs.symm
  have hd2 : d₂ = M.J₁₂.card + (Finset.univ \ M.J₁₂ : Finset (Fin d₂)).card := by
    have hs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ M.J₁₂)
    rw [Finset.card_univ, Fintype.card_fin, add_comm] at hs
    exact hs.symm
  have hd3 : d₃ = M.K₁₃.card + (Finset.univ \ M.K₁₃ : Finset (Fin d₃)).card := by
    have hs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ M.K₁₃)
    rw [Finset.card_univ, Fintype.card_fin, add_comm] at hs
    exact hs.symm
  exact ⟨hc12, hc13, hc23, hd1, hd2, hd3⟩

/-- When `d₂ + d₃ ≤ d₁`, any `ThreeRecurrenceMatching d₁ d₂ d₃` forces `d₁ = d₂ + d₃`,
`M.J₁₂ = Finset.univ`, and `M.K₁₃ = Finset.univ`. -/
theorem matching_of_ge_add {d₁ d₂ d₃ : ℕ} (M : ThreeRecurrenceMatching d₁ d₂ d₃)
    (hge : d₂ + d₃ ≤ d₁) :
    d₁ = d₂ + d₃ ∧ M.J₁₂ = Finset.univ ∧ M.K₁₃ = Finset.univ := by
  obtain ⟨hc12, hc13, hc23, hd1, hd2, hd3⟩ := card_matching_relations M
  have h23 : (Finset.univ \ M.J₁₂ : Finset (Fin d₂)).card = 0 := by omega
  have hJ : M.J₁₂ = Finset.univ := by
    have hle : M.J₁₂.card = (Finset.univ : Finset (Fin d₂)).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      omega
    exact Finset.eq_of_subset_of_card_le (Finset.subset_univ M.J₁₂) hle.ge
  have hK : M.K₁₃ = Finset.univ := by
    have hle : M.K₁₃.card = (Finset.univ : Finset (Fin d₃)).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      omega
    exact Finset.eq_of_subset_of_card_le (Finset.subset_univ M.K₁₃) hle.ge
  exact ⟨by omega, hJ, hK⟩

/-- Under the strict triangle inequalities `d₁ < d₂ + d₃`, `d₂ < d₁ + d₃`, `d₃ < d₁ + d₂`, every
block of a `ThreeRecurrenceMatching d₁ d₂ d₃` is nonempty. -/
theorem matching_of_triangle {d₁ d₂ d₃ : ℕ} (M : ThreeRecurrenceMatching d₁ d₂ d₃)
    (h₁ : d₁ < d₂ + d₃) (h₂ : d₂ < d₁ + d₃) (h₃ : d₃ < d₁ + d₂) :
    M.I₁₂.Nonempty ∧ (Finset.univ \ M.I₁₂ : Finset (Fin d₁)).Nonempty ∧
      (Finset.univ \ M.J₁₂ : Finset (Fin d₂)).Nonempty := by
  obtain ⟨hc12, hc13, hc23, hd1, hd2, hd3⟩ := card_matching_relations M
  exact ⟨Finset.card_pos.mp (by omega), Finset.card_pos.mp (by omega),
    Finset.card_pos.mp (by omega)⟩

/-- Partial Binet sum over a subset `I ⊆ Fin d` of characteristic roots. -/
def subBinetSeq {L : Type*} [CommRing L] {d : ℕ} (a α : Fin d → Lˣ)
    (I : Finset (Fin d)) (n : ℕ) : L :=
  ∑ i ∈ I, (a i : L) * (α i : L) ^ n

/-- Defining formula for `subBinetSeq`. -/
theorem subBinetSeq_def {L : Type*} [CommRing L] {d : ℕ} (a α : Fin d → Lˣ)
    (I : Finset (Fin d)) (n : ℕ) :
    subBinetSeq a α I n = ∑ i ∈ I, (a i : L) * (α i : L) ^ n :=
  rfl

/-- `subBinetSeq` over the empty set is `0`. -/
@[simp]
theorem subBinetSeq_empty {L : Type*} [CommRing L] {d : ℕ} (a α : Fin d → Lˣ) (n : ℕ) :
    subBinetSeq a α ∅ n = 0 := by
  simp [subBinetSeq]

/-- `subBinetSeq` over a singleton `{i}` is `a i * (α i)^n`. -/
@[simp]
theorem subBinetSeq_singleton {L : Type*} [CommRing L] {d : ℕ} (a α : Fin d → Lˣ)
    (i : Fin d) (n : ℕ) :
    subBinetSeq a α {i} n = (a i : L) * (α i : L) ^ n := by
  simp [subBinetSeq]

/-- `subBinetSeq` over `Finset.univ` equals `LinearRecurrence.binetSeq`. -/
@[simp]
theorem subBinetSeq_univ {L : Type*} [CommRing L] {d : ℕ} (a α : Fin d → Lˣ) (n : ℕ) :
    subBinetSeq a α Finset.univ n =
      LinearRecurrence.binetSeq (fun i ↦ (a i : L)) (fun i ↦ (α i : L)) n := by
  simp [subBinetSeq, LinearRecurrence.binetSeq_apply]

/-- Splitting a full Binet sequence into complementary subsets `I` and `univ \ I`. -/
theorem subBinetSeq_add_compl {L : Type*} [CommRing L] {d : ℕ} (a α : Fin d → Lˣ)
    (I : Finset (Fin d)) (n : ℕ) :
    subBinetSeq a α I n + subBinetSeq a α (Finset.univ \ I) n =
      LinearRecurrence.binetSeq (fun i ↦ (a i : L)) (fun i ↦ (α i : L)) n := by
  rw [← subBinetSeq_univ, subBinetSeq, subBinetSeq, subBinetSeq, add_comm,
    Finset.sum_sdiff (Finset.subset_univ I)]

/-- Predicate expressing that `M : ThreeRecurrenceMatching d₁ d₂ d₃` realizes a synchronized
positive arithmetic progression `(n₀ + p t, m₀ + q t, ℓ₀ + r t)` for `U_n + V_m + W_ℓ = 0`. -/
def MatchesThreeProg {L : Type*} [CommRing L] {d₁ d₂ d₃ : ℕ}
    (M : ThreeRecurrenceMatching d₁ d₂ d₃)
    (a α : Fin d₁ → Lˣ) (b β : Fin d₂ → Lˣ) (c γ : Fin d₃ → Lˣ)
    (n₀ m₀ ℓ₀ p q r : ℕ) : Prop :=
  (∀ i : M.I₁₂,
    (a i : L) * (α i : L) ^ n₀ + (b (M.σ₁₂ i) : L) * (β (M.σ₁₂ i) : L) ^ m₀ = 0 ∧
      (α i : L) ^ p = (β (M.σ₁₂ i) : L) ^ q) ∧
  (∀ i : (Finset.univ \ M.I₁₂ : Finset (Fin d₁)),
    (a i : L) * (α i : L) ^ n₀ + (c (M.σ₁₃ i) : L) * (γ (M.σ₁₃ i) : L) ^ ℓ₀ = 0 ∧
      (α i : L) ^ p = (γ (M.σ₁₃ i) : L) ^ r) ∧
  (∀ j : (Finset.univ \ M.J₁₂ : Finset (Fin d₂)),
    (b j : L) * (β j : L) ^ m₀ + (c (M.σ₂₃ j) : L) * (γ (M.σ₂₃ j) : L) ^ ℓ₀ = 0 ∧
      (β j : L) ^ q = (γ (M.σ₂₃ j) : L) ^ r)

/-- Unfolding characterization of `MatchesThreeProg`. -/
theorem matchesThreeProg_iff {L : Type*} [CommRing L] {d₁ d₂ d₃ : ℕ}
    (M : ThreeRecurrenceMatching d₁ d₂ d₃)
    (a α : Fin d₁ → Lˣ) (b β : Fin d₂ → Lˣ) (c γ : Fin d₃ → Lˣ)
    (n₀ m₀ ℓ₀ p q r : ℕ) :
    MatchesThreeProg M a α b β c γ n₀ m₀ ℓ₀ p q r ↔
      (∀ i : M.I₁₂,
        (a i : L) * (α i : L) ^ n₀ + (b (M.σ₁₂ i) : L) * (β (M.σ₁₂ i) : L) ^ m₀ = 0 ∧
          (α i : L) ^ p = (β (M.σ₁₂ i) : L) ^ q) ∧
      (∀ i : (Finset.univ \ M.I₁₂ : Finset (Fin d₁)),
        (a i : L) * (α i : L) ^ n₀ + (c (M.σ₁₃ i) : L) * (γ (M.σ₁₃ i) : L) ^ ℓ₀ = 0 ∧
          (α i : L) ^ p = (γ (M.σ₁₃ i) : L) ^ r) ∧
      (∀ j : (Finset.univ \ M.J₁₂ : Finset (Fin d₂)),
        (b j : L) * (β j : L) ^ m₀ + (c (M.σ₂₃ j) : L) * (γ (M.σ₂₃ j) : L) ^ ℓ₀ = 0 ∧
          (β j : L) ^ q = (γ (M.σ₂₃ j) : L) ^ r) :=
  Iff.rfl

/-- Predicate expressing that two recurrences `U` and `V` match term-by-term with opposite signs
along a positive arithmetic progression `(n₀ + p t, m₀ + q t)` (`0 < p`, `0 < q`). -/
def TwoRecurrenceNegMatched {L : Type*} [CommRing L] {d₁ d₂ : ℕ}
    (a α : Fin d₁ → Lˣ) (b β : Fin d₂ → Lˣ) (n₀ m₀ p q : ℕ) : Prop :=
  d₁ = d₂ ∧ ∃ σ : Fin d₁ ≃ Fin d₂, 0 < p ∧ 0 < q ∧
    ∀ i : Fin d₁,
      (a i : L) * (α i : L) ^ n₀ + (b (σ i) : L) * (β (σ i) : L) ^ m₀ = 0 ∧
        (α i : L) ^ p = (β (σ i) : L) ^ q

/-- Unfolding characterization of `TwoRecurrenceNegMatched`. -/
theorem twoRecurrenceNegMatched_iff {L : Type*} [CommRing L] {d₁ d₂ : ℕ}
    (a α : Fin d₁ → Lˣ) (b β : Fin d₂ → Lˣ) (n₀ m₀ p q : ℕ) :
    TwoRecurrenceNegMatched a α b β n₀ m₀ p q ↔
      d₁ = d₂ ∧ ∃ σ : Fin d₁ ≃ Fin d₂, 0 < p ∧ 0 < q ∧
        ∀ i : Fin d₁,
          (a i : L) * (α i : L) ^ n₀ + (b (σ i) : L) * (β (σ i) : L) ^ m₀ = 0 ∧
            (α i : L) ^ p = (β (σ i) : L) ^ q :=
  Iff.rfl

/-- Complete characterization of infinite solution families to `U_n + V_m + W_ℓ = 0` with no
vanishing three-term cross-sum: either one recurrence vanishes at a constant index while the
remaining two match term-by-term along a positive progression, or all three recurrences decompose
into matched pair blocks along a synchronized positive progression
`(n₀ + p t, m₀ + q t, ℓ₀ + r t)`. -/
def ThreeRecurrenceInfiniteFamily {L : Type*} [CommRing L] {d₁ d₂ d₃ : ℕ}
    (a α : Fin d₁ → Lˣ) (b β : Fin d₂ → Lˣ) (c γ : Fin d₃ → Lˣ) : Prop :=
  (∃ n₀ m₀ ℓ₀ q r : ℕ,
    LinearRecurrence.binetSeq (fun i ↦ (a i : L)) (fun i ↦ (α i : L)) n₀ = 0 ∧
      TwoRecurrenceNegMatched b β c γ m₀ ℓ₀ q r) ∨
  (∃ n₀ m₀ ℓ₀ p r : ℕ,
    LinearRecurrence.binetSeq (fun j ↦ (b j : L)) (fun j ↦ (β j : L)) m₀ = 0 ∧
      TwoRecurrenceNegMatched a α c γ n₀ ℓ₀ p r) ∨
  (∃ n₀ m₀ ℓ₀ p q : ℕ,
    LinearRecurrence.binetSeq (fun l ↦ (c l : L)) (fun l ↦ (γ l : L)) ℓ₀ = 0 ∧
      TwoRecurrenceNegMatched a α b β n₀ m₀ p q) ∨
  (∃ (M : ThreeRecurrenceMatching d₁ d₂ d₃) (n₀ m₀ ℓ₀ p q r : ℕ),
    0 < p ∧ 0 < q ∧ 0 < r ∧ MatchesThreeProg M a α b β c γ n₀ m₀ ℓ₀ p q r)

/-- Unfolding characterization of `ThreeRecurrenceInfiniteFamily`. -/
theorem threeRecurrenceInfiniteFamily_iff {L : Type*} [CommRing L] {d₁ d₂ d₃ : ℕ}
    (a α : Fin d₁ → Lˣ) (b β : Fin d₂ → Lˣ) (c γ : Fin d₃ → Lˣ) :
    ThreeRecurrenceInfiniteFamily a α b β c γ ↔
      (∃ n₀ m₀ ℓ₀ q r : ℕ,
        LinearRecurrence.binetSeq (fun i ↦ (a i : L)) (fun i ↦ (α i : L)) n₀ = 0 ∧
          TwoRecurrenceNegMatched b β c γ m₀ ℓ₀ q r) ∨
      (∃ n₀ m₀ ℓ₀ p r : ℕ,
        LinearRecurrence.binetSeq (fun j ↦ (b j : L)) (fun j ↦ (β j : L)) m₀ = 0 ∧
          TwoRecurrenceNegMatched a α c γ n₀ ℓ₀ p r) ∨
      (∃ n₀ m₀ ℓ₀ p q : ℕ,
        LinearRecurrence.binetSeq (fun l ↦ (c l : L)) (fun l ↦ (γ l : L)) ℓ₀ = 0 ∧
          TwoRecurrenceNegMatched a α b β n₀ m₀ p q) ∨
      (∃ (M : ThreeRecurrenceMatching d₁ d₂ d₃) (n₀ m₀ ℓ₀ p q r : ℕ),
        0 < p ∧ 0 < q ∧ 0 < r ∧ MatchesThreeProg M a α b β c γ n₀ m₀ ℓ₀ p q r) :=
  Iff.rfl

/-- Predicate expressing that `(n, m, ℓ) : ℕ × ℕ × ℕ` admits a two-term vanishing pair partition
for `U_n + V_m + W_ℓ = 0` via some `ThreeRecurrenceMatching d₁ d₂ d₃`. -/
def HasTwoTermZeroSumPartition {L : Type*} [CommRing L] {d₁ d₂ d₃ : ℕ}
    (a α : Fin d₁ → Lˣ) (b β : Fin d₂ → Lˣ) (c γ : Fin d₃ → Lˣ)
    (n m ℓ : ℕ) : Prop :=
  ∃ M : ThreeRecurrenceMatching d₁ d₂ d₃,
    (∀ i : M.I₁₂, (a i : L) * (α i : L) ^ n + (b (M.σ₁₂ i) : L) * (β (M.σ₁₂ i) : L) ^ m = 0) ∧
    (∀ i : (Finset.univ \ M.I₁₂ : Finset (Fin d₁)),
      (a i : L) * (α i : L) ^ n + (c (M.σ₁₃ i) : L) * (γ (M.σ₁₃ i) : L) ^ ℓ = 0) ∧
    (∀ j : (Finset.univ \ M.J₁₂ : Finset (Fin d₂)),
      (b j : L) * (β j : L) ^ m + (c (M.σ₂₃ j) : L) * (γ (M.σ₂₃ j) : L) ^ ℓ = 0)

/-- Unfolding characterization of `HasTwoTermZeroSumPartition`. -/
theorem hasTwoTermZeroSumPartition_iff {L : Type*} [CommRing L] {d₁ d₂ d₃ : ℕ}
    (a α : Fin d₁ → Lˣ) (b β : Fin d₂ → Lˣ) (c γ : Fin d₃ → Lˣ)
    (n m ℓ : ℕ) :
    HasTwoTermZeroSumPartition a α b β c γ n m ℓ ↔
      ∃ M : ThreeRecurrenceMatching d₁ d₂ d₃,
        (∀ i : M.I₁₂, (a i : L) * (α i : L) ^ n + (b (M.σ₁₂ i) : L) * (β (M.σ₁₂ i) : L) ^ m = 0) ∧
        (∀ i : (Finset.univ \ M.I₁₂ : Finset (Fin d₁)),
          (a i : L) * (α i : L) ^ n + (c (M.σ₁₃ i) : L) * (γ (M.σ₁₃ i) : L) ^ ℓ = 0) ∧
        (∀ j : (Finset.univ \ M.J₁₂ : Finset (Fin d₂)),
          (b j : L) * (β j : L) ^ m + (c (M.σ₂₃ j) : L) * (γ (M.σ₂₃ j) : L) ^ ℓ = 0) :=
  Iff.rfl

/-- Matched sub-recurrence blocks cancel identically along `(n₀ + p t, m₀ + q t)`. -/
theorem subBinetSeq_add_eq_zero_of_matched {L : Type*} [CommRing L] {d₁ d₂ : ℕ}
    (a α : Fin d₁ → Lˣ) (b β : Fin d₂ → Lˣ)
    (I : Finset (Fin d₁)) (J : Finset (Fin d₂)) (σ : I ≃ J)
    (n₀ m₀ p q : ℕ)
    (hmatch : ∀ i : I,
      (a i : L) * (α i : L) ^ n₀ + (b (σ i) : L) * (β (σ i) : L) ^ m₀ = 0 ∧
        (α i : L) ^ p = (β (σ i) : L) ^ q)
    (t : ℕ) :
    subBinetSeq a α I (n₀ + p * t) + subBinetSeq b β J (m₀ + q * t) = 0 := by
  simp only [subBinetSeq]
  rw [← Finset.sum_coe_sort I, ← Finset.sum_coe_sort J]
  rw [← Equiv.sum_comp σ (fun j : J ↦ (b j : L) * (β j : L) ^ (m₀ + q * t))]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  obtain ⟨hinit, hstep⟩ := hmatch i
  have h1 : (a i : L) * (α i : L) ^ (n₀ + p * t) =
      ((a i : L) * (α i : L) ^ n₀) * ((α i : L) ^ p) ^ t := by
    rw [pow_add, pow_mul]
    ring
  have h2 : (b (σ i) : L) * (β (σ i) : L) ^ (m₀ + q * t) =
      ((b (σ i) : L) * (β (σ i) : L) ^ m₀) * ((β (σ i) : L) ^ q) ^ t := by
    rw [pow_add, pow_mul]
    ring
  rw [h1, h2, hstep, ← add_mul, hinit, zero_mul]

/-- When `J₁₂ = univ` and `K₁₃ = univ`, we have `d₁ = d₂ + d₃` and `U = U⁽¹⁾ + U⁽²⁾` cancels
against `V` and `W` along `(n₀ + p t, m₀ + q t, ℓ₀ + r t)`. -/
theorem proposition2_twoTerm_eq_add_eval {L : Type*} [CommRing L] {d₁ d₂ d₃ : ℕ}
    (M : ThreeRecurrenceMatching d₁ d₂ d₃)
    (hJ : M.J₁₂ = Finset.univ) (hK : M.K₁₃ = Finset.univ)
    (a α : Fin d₁ → Lˣ) (b β : Fin d₂ → Lˣ) (c γ : Fin d₃ → Lˣ)
    (n₀ m₀ ℓ₀ p q r : ℕ)
    (hprog : MatchesThreeProg M a α b β c γ n₀ m₀ ℓ₀ p q r) :
    d₁ = d₂ + d₃ ∧
      (∀ t : ℕ,
        subBinetSeq a α M.I₁₂ (n₀ + p * t) +
          LinearRecurrence.binetSeq (fun j ↦ (b j : L)) (fun j ↦ (β j : L)) (m₀ + q * t) = 0 ∧
        subBinetSeq a α (Finset.univ \ M.I₁₂) (n₀ + p * t) +
          LinearRecurrence.binetSeq (fun l ↦ (c l : L)) (fun l ↦ (γ l : L)) (ℓ₀ + r * t) = 0 ∧
        LinearRecurrence.binetSeq (fun i ↦ (a i : L)) (fun i ↦ (α i : L)) (n₀ + p * t) +
          LinearRecurrence.binetSeq (fun j ↦ (b j : L)) (fun j ↦ (β j : L)) (m₀ + q * t) +
          LinearRecurrence.binetSeq (fun l ↦ (c l : L)) (fun l ↦ (γ l : L)) (ℓ₀ + r * t) = 0) := by
  obtain ⟨hc12, hc13, _, hd1, _, _⟩ := card_matching_relations M
  have hd_eq : d₁ = d₂ + d₃ := by
    rw [hJ, Finset.card_univ, Fintype.card_fin] at hc12
    rw [hK, Finset.card_univ, Fintype.card_fin] at hc13
    omega
  refine ⟨hd_eq, fun t ↦ ?_⟩
  have h1 := subBinetSeq_add_eq_zero_of_matched a α b β M.I₁₂ M.J₁₂ M.σ₁₂ n₀ m₀ p q hprog.1 t
  have h2 := subBinetSeq_add_eq_zero_of_matched a α c γ
    (Finset.univ \ M.I₁₂) M.K₁₃ M.σ₁₃ n₀ ℓ₀ p r hprog.2.1 t
  rw [hJ, subBinetSeq_univ] at h1
  rw [hK, subBinetSeq_univ] at h2
  refine ⟨h1, h2, ?_⟩
  rw [← subBinetSeq_add_compl a α M.I₁₂ (n₀ + p * t)]
  linear_combination h1 + h2

/-- When all three pair blocks are nonempty, the strict triangle inequalities hold and all six
sub-recurrences cancel pairwise along `(n₀ + p t, m₀ + q t, ℓ₀ + r t)`. -/
theorem proposition3_twoTerm_lt_add_eval {L : Type*} [CommRing L] {d₁ d₂ d₃ : ℕ}
    (M : ThreeRecurrenceMatching d₁ d₂ d₃)
    (h12 : M.I₁₂.Nonempty) (h13 : (Finset.univ \ M.I₁₂ : Finset (Fin d₁)).Nonempty)
    (h23 : (Finset.univ \ M.J₁₂ : Finset (Fin d₂)).Nonempty)
    (a α : Fin d₁ → Lˣ) (b β : Fin d₂ → Lˣ) (c γ : Fin d₃ → Lˣ)
    (n₀ m₀ ℓ₀ p q r : ℕ)
    (hprog : MatchesThreeProg M a α b β c γ n₀ m₀ ℓ₀ p q r) :
    (d₁ < d₂ + d₃ ∧ d₂ < d₁ + d₃ ∧ d₃ < d₁ + d₂) ∧
      (∀ t : ℕ,
        subBinetSeq a α M.I₁₂ (n₀ + p * t) + subBinetSeq b β M.J₁₂ (m₀ + q * t) = 0 ∧
        subBinetSeq a α (Finset.univ \ M.I₁₂) (n₀ + p * t) +
          subBinetSeq c γ M.K₁₃ (ℓ₀ + r * t) = 0 ∧
        subBinetSeq b β (Finset.univ \ M.J₁₂) (m₀ + q * t) +
          subBinetSeq c γ (Finset.univ \ M.K₁₃) (ℓ₀ + r * t) = 0 ∧
        LinearRecurrence.binetSeq (fun i ↦ (a i : L)) (fun i ↦ (α i : L)) (n₀ + p * t) +
          LinearRecurrence.binetSeq (fun j ↦ (b j : L)) (fun j ↦ (β j : L)) (m₀ + q * t) +
          LinearRecurrence.binetSeq (fun l ↦ (c l : L)) (fun l ↦ (γ l : L)) (ℓ₀ + r * t) = 0) := by
  obtain ⟨hc12, hc13, hc23, hd1, hd2, hd3⟩ := card_matching_relations M
  have hp12 : 0 < M.I₁₂.card := Finset.Nonempty.card_pos h12
  have hp13 : 0 < (Finset.univ \ M.I₁₂ : Finset (Fin d₁)).card := Finset.Nonempty.card_pos h13
  have hp23 : 0 < (Finset.univ \ M.J₁₂ : Finset (Fin d₂)).card := Finset.Nonempty.card_pos h23
  refine ⟨⟨by omega, by omega, by omega⟩, fun t ↦ ?_⟩
  have h1 := subBinetSeq_add_eq_zero_of_matched a α b β M.I₁₂ M.J₁₂ M.σ₁₂ n₀ m₀ p q hprog.1 t
  have h2 := subBinetSeq_add_eq_zero_of_matched a α c γ
    (Finset.univ \ M.I₁₂) M.K₁₃ M.σ₁₃ n₀ ℓ₀ p r hprog.2.1 t
  have h3 := subBinetSeq_add_eq_zero_of_matched b β c γ
    (Finset.univ \ M.J₁₂) (Finset.univ \ M.K₁₃) M.σ₂₃ m₀ ℓ₀ q r hprog.2.2 t
  refine ⟨h1, h2, h3, ?_⟩
  rw [← subBinetSeq_add_compl a α M.I₁₂ (n₀ + p * t),
    ← subBinetSeq_add_compl b β M.J₁₂ (m₀ + q * t),
    ← subBinetSeq_add_compl c γ M.K₁₃ (ℓ₀ + r * t)]
  linear_combination h1 + h2 + h3

end SubRecurrencePartitions

/-! ### 2. Two-term partition dichotomy and repaired Propositions 5.2–5.3 -/

section TwoTermDichotomy

private theorem exists_fst_gt_of_unbounded_triple (P : ℕ × ℕ × ℕ → Prop)
    (huniq : ∀ x y : ℕ × ℕ × ℕ, P x → P y → x.1 = y.1 → x.2.1 = y.2.1 ∧ x.2.2 = y.2.2)
    (hunb : ¬ ∃ C : ℕ, ∀ x : ℕ × ℕ × ℕ, P x → max x.1 (max x.2.1 x.2.2) ≤ C) (M : ℕ) :
    ∃ x : ℕ × ℕ × ℕ, M < x.1 ∧ P x := by
  classical
  by_contra hno
  push Not at hno
  let f : ℕ → ℕ := fun n ↦
    @dite _ (∃ y : ℕ × ℕ, P (n, y)) (Classical.propDecidable _)
      (fun h ↦ max (Classical.choose h).1 (Classical.choose h).2) (fun _ ↦ 0)
  let C : ℕ := max M ((Finset.range (M + 1)).sup f)
  refine hunb ⟨C, fun ⟨n, m, ℓ⟩ hP ↦ ?_⟩
  have hn_le : n ≤ M := by
    by_contra hlt
    exact hno (n, m, ℓ) (Nat.lt_of_not_ge hlt) hP
  have hex : ∃ y : ℕ × ℕ, P (n, y) := ⟨(m, ℓ), hP⟩
  have hmℓ_eq : max m ℓ = f n := by
    have heq := huniq (n, m, ℓ) (n, Classical.choose hex) hP (Classical.choose_spec hex) rfl
    dsimp only at heq
    rw [heq.1, heq.2]
    dsimp only [f]
    rw [@dite_eq_left_of_eq_true _ _ (Classical.propDecidable _) _ _ (eq_true hex)]
  have hmℓ_le : max m ℓ ≤ (Finset.range (M + 1)).sup f := by
    rw [hmℓ_eq]
    exact Finset.le_sup (Finset.mem_range.mpr (by omega))
  exact max_le (hn_le.trans (le_max_left _ _)) (hmℓ_le.trans (le_max_right _ _))

private theorem eq_neg_unit_mul_of_add_eq_zero {L : Type*} [CommRing L] {a b : Lˣ} {x y : L}
    (h : (a : L) * x + (b : L) * y = 0) :
    (a : L) * x = ((-b : Lˣ) : L) * y := by
  simp only [Units.val_neg, neg_mul]
  exact eq_neg_of_add_eq_zero_left h

/-- **Two-term partition dichotomy**: if `d₁, d₂, d₃ ≥ 1` and no characteristic root lies in `kˣ`,
then either all triples `(n, m, ℓ) ∈ ℕ³` admitting a two-term vanishing partition satisfy
`max n (max m ℓ) ≤ C`, or there exist `M : ThreeRecurrenceMatching d₁ d₂ d₃` and a synchronized
positive progression `(n₀ + p t, m₀ + q t, ℓ₀ + r t)` (`0 < p, q, r`) realizing
`MatchesThreeProg`. -/
theorem twoTerm_partition_dichotomy {k L : Type*} [Field k] [IsAlgClosed k]
    [Field L] [Algebra k L] (hL : IsFunctionField k L)
    {d₁ d₂ d₃ : ℕ} (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) (hd₃ : 1 ≤ d₃)
    (a α : Fin d₁ → Lˣ) (b β : Fin d₂ → Lˣ) (c γ : Fin d₃ → Lˣ)
    (hα_nc : ∀ i : Fin d₁, (α i : L) ∉ Set.range (algebraMap k L))
    (hβ_nc : ∀ j : Fin d₂, (β j : L) ∉ Set.range (algebraMap k L))
    (hγ_nc : ∀ l : Fin d₃, (γ l : L) ∉ Set.range (algebraMap k L)) :
    (∃ C : ℕ, ∀ n m ℓ : ℕ,
      HasTwoTermZeroSumPartition a α b β c γ n m ℓ → max n (max m ℓ) ≤ C) ∨
    (∃ (M : ThreeRecurrenceMatching d₁ d₂ d₃) (n₀ m₀ ℓ₀ p q r : ℕ),
      0 < p ∧ 0 < q ∧ 0 < r ∧ MatchesThreeProg M a α b β c γ n₀ m₀ ℓ₀ p q r) := by
  classical
  by_contra hnot
  push Not at hnot
  obtain ⟨hunb, hno_prog⟩ := hnot
  have : Finite (ThreeRecurrenceMatching d₁ d₂ d₃) := finite_threeRecurrenceMatching d₁ d₂ d₃
  have : Fintype (ThreeRecurrenceMatching d₁ d₂ d₃) :=
    Fintype.ofFinite (ThreeRecurrenceMatching d₁ d₂ d₃)
  let Holds : ThreeRecurrenceMatching d₁ d₂ d₃ → (ℕ × ℕ × ℕ) → Prop := fun M x ↦
    (∀ i : M.I₁₂, (a i : L) * (α i : L) ^ x.1 + (b (M.σ₁₂ i) : L) * (β (M.σ₁₂ i) : L) ^ x.2.1 = 0) ∧
    (∀ i : (Finset.univ \ M.I₁₂ : Finset (Fin d₁)),
      (a i : L) * (α i : L) ^ x.1 + (c (M.σ₁₃ i) : L) * (γ (M.σ₁₃ i) : L) ^ x.2.2 = 0) ∧
    (∀ j : (Finset.univ \ M.J₁₂ : Finset (Fin d₂)),
      (b j : L) * (β j : L) ^ x.2.1 + (c (M.σ₂₃ j) : L) * (γ (M.σ₂₃ j) : L) ^ x.2.2 = 0)
  obtain ⟨M, hM_unb⟩ : ∃ M : ThreeRecurrenceMatching d₁ d₂ d₃,
      ¬ ∃ C : ℕ, ∀ x : ℕ × ℕ × ℕ, Holds M x → max x.1 (max x.2.1 x.2.2) ≤ C := by
    by_contra hall_bdd
    push Not at hall_bdd
    let C_all : ℕ := Finset.univ.sup fun M : ThreeRecurrenceMatching d₁ d₂ d₃ ↦
      Classical.choose (hall_bdd M)
    obtain ⟨n, m, ℓ, ⟨M, h12, h13, h23⟩, hmax⟩ := hunb C_all
    have hle := (Classical.choose_spec (hall_bdd M) (n, m, ℓ) ⟨h12, h13, h23⟩).trans
      (Finset.le_sup (f := fun M' : ThreeRecurrenceMatching d₁ d₂ d₃ ↦
        Classical.choose (hall_bdd M')) (Finset.mem_univ M))
    dsimp only at hle
    omega
  obtain ⟨hc12, hc13, hc23, hd1, hd2, hd3⟩ := card_matching_relations M
  have htwo_nonempty :
      (M.I₁₂.Nonempty ∧ (Finset.univ \ M.I₁₂ : Finset (Fin d₁)).Nonempty) ∨
      (M.I₁₂.Nonempty ∧ (Finset.univ \ M.J₁₂ : Finset (Fin d₂)).Nonempty) ∨
      ((Finset.univ \ M.I₁₂ : Finset (Fin d₁)).Nonempty ∧
        (Finset.univ \ M.J₁₂ : Finset (Fin d₂)).Nonempty) := by
    by_cases h12 : M.I₁₂.Nonempty
    · by_cases h13 : (Finset.univ \ M.I₁₂ : Finset (Fin d₁)).Nonempty
      · exact Or.inl ⟨h12, h13⟩
      · have h13_0 : (Finset.univ \ M.I₁₂ : Finset (Fin d₁)).card = 0 :=
          Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp h13)
        exact Or.inr (Or.inl ⟨h12, Finset.card_pos.mp (by omega)⟩)
    · have h12_0 : M.I₁₂.card = 0 :=
        Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp h12)
      exact Or.inr (Or.inr ⟨Finset.card_pos.mp (by omega), Finset.card_pos.mp (by omega)⟩)
  have hiff12 : ∀ (i : M.I₁₂) (x y : ℕ × ℕ × ℕ), Holds M x → Holds M y →
      (x.1 = y.1 ↔ x.2.1 = y.2.1) := fun i x y hx hy ↦
    (twoTerm_eq_iff_and_zpow hL (hα_nc i) (hβ_nc (M.σ₁₂ i))
      (eq_neg_unit_mul_of_add_eq_zero (hx.1 i))
      (eq_neg_unit_mul_of_add_eq_zero (hy.1 i))).1
  have hiff13 : ∀ (i : (Finset.univ \ M.I₁₂ : Finset (Fin d₁))) (x y : ℕ × ℕ × ℕ),
      Holds M x → Holds M y → (x.1 = y.1 ↔ x.2.2 = y.2.2) := fun i x y hx hy ↦
    (twoTerm_eq_iff_and_zpow hL (hα_nc i) (hγ_nc (M.σ₁₃ i))
      (eq_neg_unit_mul_of_add_eq_zero (hx.2.1 i))
      (eq_neg_unit_mul_of_add_eq_zero (hy.2.1 i))).1
  have hiff23 : ∀ (j : (Finset.univ \ M.J₁₂ : Finset (Fin d₂))) (x y : ℕ × ℕ × ℕ),
      Holds M x → Holds M y → (x.2.1 = y.2.1 ↔ x.2.2 = y.2.2) := fun j x y hx hy ↦
    (twoTerm_eq_iff_and_zpow hL (hβ_nc j) (hγ_nc (M.σ₂₃ j))
      (eq_neg_unit_mul_of_add_eq_zero (hx.2.2 j))
      (eq_neg_unit_mul_of_add_eq_zero (hy.2.2 j))).1
  have huniq_all : ∀ x y : ℕ × ℕ × ℕ, Holds M x → Holds M y →
      (x.1 = y.1 ↔ x.2.1 = y.2.1) ∧ (x.1 = y.1 ↔ x.2.2 = y.2.2) ∧
      (x.2.1 = y.2.1 ↔ x.2.2 = y.2.2) := fun x y hx hy ↦ by
    rcases htwo_nonempty with ⟨⟨i₁, hi₁⟩, ⟨i₂, hi₂⟩⟩ | ⟨⟨i₁, hi₁⟩, ⟨j₁, hj₁⟩⟩ |
        ⟨⟨i₂, hi₂⟩, ⟨j₁, hj₁⟩⟩
    · have e1 := hiff12 ⟨i₁, hi₁⟩ x y hx hy
      have e2 := hiff13 ⟨i₂, hi₂⟩ x y hx hy
      exact ⟨e1, e2, e1.symm.trans e2⟩
    · have e1 := hiff12 ⟨i₁, hi₁⟩ x y hx hy
      have e3 := hiff23 ⟨j₁, hj₁⟩ x y hx hy
      exact ⟨e1, e1.trans e3, e3⟩
    · have e2 := hiff13 ⟨i₂, hi₂⟩ x y hx hy
      have e3 := hiff23 ⟨j₁, hj₁⟩ x y hx hy
      exact ⟨e2.trans e3.symm, e2, e3⟩
  have hlarge1 : ∀ N : ℕ, ∃ x : ℕ × ℕ × ℕ, N < x.1 ∧ Holds M x :=
    exists_fst_gt_of_unbounded_triple (Holds M)
      (fun x y hx hy h1 ↦ ⟨(huniq_all x y hx hy).1.mp h1, (huniq_all x y hx hy).2.1.mp h1⟩)
      hM_unb
  have hlarge2 : ∀ N : ℕ, ∃ x : ℕ × ℕ × ℕ, N < x.2.1 ∧ Holds M x := fun N ↦ by
    obtain ⟨⟨m, n, ℓ⟩, hm, hP⟩ := exists_fst_gt_of_unbounded_triple
      (fun y : ℕ × ℕ × ℕ ↦ Holds M (y.2.1, y.1, y.2.2))
      (fun x y hx hy h1 ↦ ⟨(huniq_all _ _ hx hy).1.mpr h1, (huniq_all _ _ hx hy).2.2.mp h1⟩)
      (fun ⟨C, hC⟩ ↦ hM_unb ⟨C, fun ⟨n, m, ℓ⟩ hP ↦ by
        have hle := hC (m, n, ℓ) hP
        dsimp only at hle ⊢
        omega⟩) N
    exact ⟨(n, m, ℓ), hm, hP⟩
  have hlarge3 : ∀ N : ℕ, ∃ x : ℕ × ℕ × ℕ, N < x.2.2 ∧ Holds M x := fun N ↦ by
    obtain ⟨⟨ℓ, n, m⟩, hl, hP⟩ := exists_fst_gt_of_unbounded_triple
      (fun y : ℕ × ℕ × ℕ ↦ Holds M (y.2.1, y.2.2, y.1))
      (fun x y hx hy h1 ↦ ⟨(huniq_all _ _ hx hy).2.1.mpr h1, (huniq_all _ _ hx hy).2.2.mpr h1⟩)
      (fun ⟨C, hC⟩ ↦ hM_unb ⟨C, fun ⟨n, m, ℓ⟩ hP ↦ by
        have hle := hC (ℓ, n, m) hP
        dsimp only at hle ⊢
        omega⟩) N
    exact ⟨(n, m, ℓ), hl, hP⟩
  obtain ⟨⟨n₀, m₀, ℓ₀⟩, _, hP₀⟩ := hlarge1 0
  obtain ⟨⟨n₁, m₁, ℓ₁⟩, hn₀₁, hP₁⟩ := hlarge1 n₀
  dsimp only at hn₀₁
  have hstep12 : ∀ i : M.I₁₂, m₀ < m₁ ∧ (α i : L) ^ (n₁ - n₀) = (β (M.σ₁₂ i) : L) ^ (m₁ - m₀) :=
    fun i ↦ twoTerm_snd_lt_of_fst_lt hL (hα_nc i) (hβ_nc (M.σ₁₂ i))
      (fun N ↦ let ⟨⟨n, m, _⟩, hn, hP⟩ := hlarge1 N;
        ⟨n, m, hn, eq_neg_unit_mul_of_add_eq_zero (hP.1 i)⟩)
      (eq_neg_unit_mul_of_add_eq_zero (hP₀.1 i))
      (eq_neg_unit_mul_of_add_eq_zero (hP₁.1 i)) hn₀₁
  have hstep13 : ∀ i : (Finset.univ \ M.I₁₂ : Finset (Fin d₁)),
      ℓ₀ < ℓ₁ ∧ (α i : L) ^ (n₁ - n₀) = (γ (M.σ₁₃ i) : L) ^ (ℓ₁ - ℓ₀) :=
    fun i ↦ twoTerm_snd_lt_of_fst_lt hL (hα_nc i) (hγ_nc (M.σ₁₃ i))
      (fun N ↦ let ⟨⟨n, _, ℓ⟩, hn, hP⟩ := hlarge1 N;
        ⟨n, ℓ, hn, eq_neg_unit_mul_of_add_eq_zero (hP.2.1 i)⟩)
      (eq_neg_unit_mul_of_add_eq_zero (hP₀.2.1 i))
      (eq_neg_unit_mul_of_add_eq_zero (hP₁.2.1 i)) hn₀₁
  have hmlt_and_llt : m₀ < m₁ ∧ ℓ₀ < ℓ₁ := by
    rcases htwo_nonempty with ⟨⟨i₁, hi₁⟩, ⟨i₂, hi₂⟩⟩ | ⟨⟨i₁, hi₁⟩, ⟨j₁, hj₁⟩⟩ |
        ⟨⟨i₂, hi₂⟩, ⟨j₁, hj₁⟩⟩
    · exact ⟨(hstep12 ⟨i₁, hi₁⟩).1, (hstep13 ⟨i₂, hi₂⟩).1⟩
    · have hm : m₀ < m₁ := (hstep12 ⟨i₁, hi₁⟩).1
      have hl : ℓ₀ < ℓ₁ := (twoTerm_snd_lt_of_fst_lt hL (hβ_nc j₁) (hγ_nc (M.σ₂₃ ⟨j₁, hj₁⟩))
        (fun N ↦ let ⟨⟨_, m, ℓ⟩, hmg, hP⟩ := hlarge2 N;
          ⟨m, ℓ, hmg, eq_neg_unit_mul_of_add_eq_zero (hP.2.2 ⟨j₁, hj₁⟩)⟩)
        (eq_neg_unit_mul_of_add_eq_zero (hP₀.2.2 ⟨j₁, hj₁⟩))
        (eq_neg_unit_mul_of_add_eq_zero (hP₁.2.2 ⟨j₁, hj₁⟩)) hm).1
      exact ⟨hm, hl⟩
    · have hl : ℓ₀ < ℓ₁ := (hstep13 ⟨i₂, hi₂⟩).1
      have hm : m₀ < m₁ := (twoTerm_snd_lt_of_fst_lt hL (hγ_nc (M.σ₂₃ ⟨j₁, hj₁⟩)) (hβ_nc j₁)
        (fun N ↦ let ⟨⟨_, m, ℓ⟩, hlg, hP⟩ := hlarge3 N;
          ⟨ℓ, m, hlg, eq_neg_unit_mul_of_add_eq_zero ((add_comm _ _).trans (hP.2.2 ⟨j₁, hj₁⟩))⟩)
        (eq_neg_unit_mul_of_add_eq_zero ((add_comm _ _).trans (hP₀.2.2 ⟨j₁, hj₁⟩)))
        (eq_neg_unit_mul_of_add_eq_zero ((add_comm _ _).trans (hP₁.2.2 ⟨j₁, hj₁⟩))) hl).1
      exact ⟨hm, hl⟩
  have hstep23 : ∀ j : (Finset.univ \ M.J₁₂ : Finset (Fin d₂)),
      (β j : L) ^ (m₁ - m₀) = (γ (M.σ₂₃ j) : L) ^ (ℓ₁ - ℓ₀) := fun j ↦
    (twoTerm_snd_lt_of_fst_lt hL (hβ_nc j) (hγ_nc (M.σ₂₃ j))
      (fun N ↦ let ⟨⟨_, m, ℓ⟩, hmg, hP⟩ := hlarge2 N;
        ⟨m, ℓ, hmg, eq_neg_unit_mul_of_add_eq_zero (hP.2.2 j)⟩)
      (eq_neg_unit_mul_of_add_eq_zero (hP₀.2.2 j))
      (eq_neg_unit_mul_of_add_eq_zero (hP₁.2.2 j)) hmlt_and_llt.1).2
  exact hno_prog M n₀ m₀ ℓ₀ (n₁ - n₀) (m₁ - m₀) (ℓ₁ - ℓ₀)
    (Nat.sub_pos_of_lt hn₀₁) (Nat.sub_pos_of_lt hmlt_and_llt.1) (Nat.sub_pos_of_lt hmlt_and_llt.2)
    ⟨fun i ↦ ⟨hP₀.1 i, (hstep12 i).2⟩, fun i ↦ ⟨hP₀.2.1 i, (hstep13 i).2⟩,
      fun j ↦ ⟨hP₀.2.2 j, hstep23 j⟩⟩

/-- **Two-term partition dichotomy for `d₂ + d₃ ≤ d₁`**: when `d₂ + d₃ ≤ d₁` and no characteristic
root lies in `kˣ`, either all triples `(n, m, ℓ) ∈ ℕ³` admitting a two-term vanishing partition
satisfy `max n (max m ℓ) ≤ C`, or `d₁ = d₂ + d₃` and there exist
`M : ThreeRecurrenceMatching d₁ d₂ d₃` with `M.J₁₂ = Finset.univ` and `M.K₁₃ = Finset.univ`,
together with a synchronized positive progression `(n₀ + p t, m₀ + q t, ℓ₀ + r t)` realizing
`MatchesThreeProg`. -/
theorem proposition2_twoTerm_ge_add {k L : Type*} [Field k] [IsAlgClosed k]
    [Field L] [Algebra k L] (hL : IsFunctionField k L)
    {d₁ d₂ d₃ : ℕ} (hd₁ : 2 ≤ d₁) (hd₂ : 2 ≤ d₂) (hd₃ : 2 ≤ d₃) (hge : d₂ + d₃ ≤ d₁)
    (a α : Fin d₁ → Lˣ) (b β : Fin d₂ → Lˣ) (c γ : Fin d₃ → Lˣ)
    (hα_nc : ∀ i : Fin d₁, (α i : L) ∉ Set.range (algebraMap k L))
    (hβ_nc : ∀ j : Fin d₂, (β j : L) ∉ Set.range (algebraMap k L))
    (hγ_nc : ∀ l : Fin d₃, (γ l : L) ∉ Set.range (algebraMap k L)) :
    (∃ C : ℕ, ∀ n m ℓ : ℕ,
      HasTwoTermZeroSumPartition a α b β c γ n m ℓ → max n (max m ℓ) ≤ C) ∨
    (d₁ = d₂ + d₃ ∧ ∃ (M : ThreeRecurrenceMatching d₁ d₂ d₃) (n₀ m₀ ℓ₀ p q r : ℕ),
      M.J₁₂ = Finset.univ ∧ M.K₁₃ = Finset.univ ∧
      0 < p ∧ 0 < q ∧ 0 < r ∧ MatchesThreeProg M a α b β c γ n₀ m₀ ℓ₀ p q r) := by
  rcases twoTerm_partition_dichotomy hL (by omega) (by omega) (by omega) a α b β c γ
      hα_nc hβ_nc hγ_nc with hbdd | ⟨M, n₀, m₀, ℓ₀, p, q, r, hp, hq, hr, hprog⟩
  · exact Or.inl hbdd
  · obtain ⟨hd_eq, hJ, hK⟩ := matching_of_ge_add M hge
    exact Or.inr ⟨hd_eq, M, n₀, m₀, ℓ₀, p, q, r, hJ, hK, hp, hq, hr, hprog⟩

/-- **Two-term partition dichotomy for `d₁ < d₂ + d₃`**: when `d₁ < d₂ + d₃` and no characteristic
root lies in `kˣ`, either all triples `(n, m, ℓ) ∈ ℕ³` admitting a two-term vanishing partition
satisfy `max n (max m ℓ) ≤ C`, or there exist `M : ThreeRecurrenceMatching d₁ d₂ d₃` with
`(Finset.univ \ M.J₁₂).Nonempty` and a synchronized positive progression
`(n₀ + p t, m₀ + q t, ℓ₀ + r t)` realizing `MatchesThreeProg`. -/
theorem proposition3_twoTerm_lt_add_of_lt {k L : Type*} [Field k] [IsAlgClosed k]
    [Field L] [Algebra k L] (hL : IsFunctionField k L)
    {d₁ d₂ d₃ : ℕ} (hd₁ : 2 ≤ d₁) (hd₂ : 2 ≤ d₂) (hd₃ : 2 ≤ d₃) (hlt : d₁ < d₂ + d₃)
    (a α : Fin d₁ → Lˣ) (b β : Fin d₂ → Lˣ) (c γ : Fin d₃ → Lˣ)
    (hα_nc : ∀ i : Fin d₁, (α i : L) ∉ Set.range (algebraMap k L))
    (hβ_nc : ∀ j : Fin d₂, (β j : L) ∉ Set.range (algebraMap k L))
    (hγ_nc : ∀ l : Fin d₃, (γ l : L) ∉ Set.range (algebraMap k L)) :
    (∃ C : ℕ, ∀ n m ℓ : ℕ,
      HasTwoTermZeroSumPartition a α b β c γ n m ℓ → max n (max m ℓ) ≤ C) ∨
    (∃ (M : ThreeRecurrenceMatching d₁ d₂ d₃) (n₀ m₀ ℓ₀ p q r : ℕ),
      (Finset.univ \ M.J₁₂ : Finset (Fin d₂)).Nonempty ∧
      0 < p ∧ 0 < q ∧ 0 < r ∧ MatchesThreeProg M a α b β c γ n₀ m₀ ℓ₀ p q r) := by
  rcases twoTerm_partition_dichotomy hL (by omega) (by omega) (by omega) a α b β c γ
      hα_nc hβ_nc hγ_nc with hbdd | ⟨M, n₀, m₀, ℓ₀, p, q, r, hp, hq, hr, hprog⟩
  · exact Or.inl hbdd
  · obtain ⟨hc12, hc13, hc23, hd1, hd2, hd3⟩ := card_matching_relations M
    have h23 : (Finset.univ \ M.J₁₂ : Finset (Fin d₂)).Nonempty := Finset.card_pos.mp (by omega)
    exact Or.inr ⟨M, n₀, m₀, ℓ₀, p, q, r, h23, hp, hq, hr, hprog⟩

/-- **Two-term partition dichotomy under strict triangle inequalities**: under `d₁ < d₂ + d₃`,
`d₂ < d₁ + d₃`, and `d₃ < d₁ + d₂` with no characteristic root in `kˣ`, either all triples
`(n, m, ℓ) ∈ ℕ³` admitting a two-term vanishing partition satisfy `max n (max m ℓ) ≤ C`, or there
exist `M : ThreeRecurrenceMatching d₁ d₂ d₃` with all three pair blocks nonempty and a synchronized
positive progression `(n₀ + p t, m₀ + q t, ℓ₀ + r t)` realizing `MatchesThreeProg`. -/
theorem proposition3_twoTerm_lt_add {k L : Type*} [Field k] [IsAlgClosed k]
    [Field L] [Algebra k L] (hL : IsFunctionField k L)
    {d₁ d₂ d₃ : ℕ} (hd₁ : 2 ≤ d₁) (hd₂ : 2 ≤ d₂) (hd₃ : 2 ≤ d₃)
    (h₁ : d₁ < d₂ + d₃) (h₂ : d₂ < d₁ + d₃) (h₃ : d₃ < d₁ + d₂)
    (a α : Fin d₁ → Lˣ) (b β : Fin d₂ → Lˣ) (c γ : Fin d₃ → Lˣ)
    (hα_nc : ∀ i : Fin d₁, (α i : L) ∉ Set.range (algebraMap k L))
    (hβ_nc : ∀ j : Fin d₂, (β j : L) ∉ Set.range (algebraMap k L))
    (hγ_nc : ∀ l : Fin d₃, (γ l : L) ∉ Set.range (algebraMap k L)) :
    (∃ C : ℕ, ∀ n m ℓ : ℕ,
      HasTwoTermZeroSumPartition a α b β c γ n m ℓ → max n (max m ℓ) ≤ C) ∨
    (∃ (M : ThreeRecurrenceMatching d₁ d₂ d₃) (n₀ m₀ ℓ₀ p q r : ℕ),
      M.I₁₂.Nonempty ∧ (Finset.univ \ M.I₁₂ : Finset (Fin d₁)).Nonempty ∧
      (Finset.univ \ M.J₁₂ : Finset (Fin d₂)).Nonempty ∧
      0 < p ∧ 0 < q ∧ 0 < r ∧ MatchesThreeProg M a α b β c γ n₀ m₀ ℓ₀ p q r) := by
  rcases twoTerm_partition_dichotomy hL (by omega) (by omega) (by omega) a α b β c γ
      hα_nc hβ_nc hγ_nc with hbdd | ⟨M, n₀, m₀, ℓ₀, p, q, r, hp, hq, hr, hprog⟩
  · exact Or.inl hbdd
  · obtain ⟨h12, h13, h23⟩ := matching_of_triangle M h₁ h₂ h₃
    exact Or.inr ⟨M, n₀, m₀, ℓ₀, p, q, r, h12, h13, h23, hp, hq, hr, hprog⟩

end TwoTermDichotomy

/-! ### 3. Extraction of `HasTwoTermZeroSumPartition` from a 2-term partition -/

section PartitionExtraction

/-- Combined index type for three recurrence sequences of orders `d₁, d₂, d₃`. -/
abbrev ThreeIdx (d₁ d₂ d₃ : ℕ) := Fin d₁ ⊕ (Fin d₂ ⊕ Fin d₃)

/-- Cardinality of `ThreeIdx d₁ d₂ d₃`. -/
theorem card_threeIdx (d₁ d₂ d₃ : ℕ) :
    Fintype.card (ThreeIdx d₁ d₂ d₃) = d₁ + d₂ + d₃ := by
  simp [ThreeIdx, add_assoc]

private theorem pair_snd_eq_of_disj {ι : Type*} [DecidableEq ι] {P : Finset (Finset ι)}
    (hPdisj : (P : Set (Finset ι)).PairwiseDisjoint id) {x y₁ y₂ : ι}
    (h1 : ({x, y₁} : Finset ι) ∈ P) (h2 : ({x, y₂} : Finset ι) ∈ P) (hxy₂ : x ≠ y₂) :
    y₁ = y₂ := by
  have heq : ({x, y₁} : Finset ι) = {x, y₂} := by
    by_contra hne
    exact Finset.not_disjoint_iff.mpr
      ⟨x, Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩ (hPdisj h1 h2 hne)
  have hy₂ : y₂ ∈ ({x, y₁} : Finset ι) :=
    heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  rcases Finset.mem_insert.mp hy₂ with h | h
  · exact absurd h.symm hxy₂
  · exact (Finset.mem_singleton.mp h).symm

private theorem pair_fst_eq_of_disj {ι : Type*} [DecidableEq ι] {P : Finset (Finset ι)}
    (hPdisj : (P : Set (Finset ι)).PairwiseDisjoint id) {x₁ x₂ y : ι}
    (h1 : ({x₁, y} : Finset ι) ∈ P) (h2 : ({x₂, y} : Finset ι) ∈ P) (hxy₂ : x₂ ≠ y) :
    x₁ = x₂ := by
  have h1' : ({y, x₁} : Finset ι) ∈ P := by simpa [Finset.pair_comm] using h1
  have h2' : ({y, x₂} : Finset ι) ∈ P := by simpa [Finset.pair_comm] using h2
  exact pair_snd_eq_of_disj hPdisj h1' h2' hxy₂.symm

/-- Any pairwise-disjoint 2-term zero-sum partition of `ThreeIdx d₁ d₂ d₃` whose blocks pair
distinct recurrences yields `HasTwoTermZeroSumPartition`. -/
theorem extract_hasTwoTermZeroSumPartition {L : Type*} [CommRing L] {d₁ d₂ d₃ : ℕ}
    (a α : Fin d₁ → Lˣ) (b β : Fin d₂ → Lˣ) (c γ : Fin d₃ → Lˣ) (n m ℓ : ℕ)
    (P : Finset (Finset (ThreeIdx d₁ d₂ d₃)))
    (hPdisj : (P : Set (Finset (ThreeIdx d₁ d₂ d₃))).PairwiseDisjoint id)
    (hPunion : P.biUnion id = Finset.univ)
    (hPpair : ∀ I ∈ P,
      (∃ (i : Fin d₁) (j : Fin d₂), I = {Sum.inl i, Sum.inr (Sum.inl j)} ∧
        (a i : L) * (α i : L) ^ n + (b j : L) * (β j : L) ^ m = 0) ∨
      (∃ (i : Fin d₁) (l : Fin d₃), I = {Sum.inl i, Sum.inr (Sum.inr l)} ∧
        (a i : L) * (α i : L) ^ n + (c l : L) * (γ l : L) ^ ℓ = 0) ∨
      (∃ (j : Fin d₂) (l : Fin d₃), I = {Sum.inr (Sum.inl j), Sum.inr (Sum.inr l)} ∧
        (b j : L) * (β j : L) ^ m + (c l : L) * (γ l : L) ^ ℓ = 0)) :
    HasTwoTermZeroSumPartition a α b β c γ n m ℓ := by
  classical
  let I₁₂ : Finset (Fin d₁) := Finset.univ.filter fun i : Fin d₁ ↦
    ∃ j : Fin d₂, ({Sum.inl i, Sum.inr (Sum.inl j)} : Finset (ThreeIdx d₁ d₂ d₃)) ∈ P
  let J₁₂ : Finset (Fin d₂) := Finset.univ.filter fun j : Fin d₂ ↦
    ∃ i : Fin d₁, ({Sum.inl i, Sum.inr (Sum.inl j)} : Finset (ThreeIdx d₁ d₂ d₃)) ∈ P
  let K₁₃ : Finset (Fin d₃) := Finset.univ.filter fun l : Fin d₃ ↦
    ∃ i : Fin d₁, ({Sum.inl i, Sum.inr (Sum.inr l)} : Finset (ThreeIdx d₁ d₂ d₃)) ∈ P
  have h12_uniq_i : ∀ i : I₁₂, ∃! j : J₁₂,
      ({Sum.inl (i : Fin d₁), Sum.inr (Sum.inl (j : Fin d₂))} :
        Finset (ThreeIdx d₁ d₂ d₃)) ∈ P := fun ⟨i, hi⟩ ↦ by
    obtain ⟨j, hjP⟩ := (Finset.mem_filter.mp hi).2
    refine ⟨⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ⟨i, hjP⟩⟩⟩, hjP, fun ⟨j', _⟩ hj'P ↦ ?_⟩
    have heq := pair_snd_eq_of_disj hPdisj hjP hj'P (by simp)
    exact Subtype.ext (Sum.inl.inj (Sum.inr.inj heq)).symm
  have h12_uniq_j : ∀ j : J₁₂, ∃! i : I₁₂,
      ({Sum.inl (i : Fin d₁), Sum.inr (Sum.inl (j : Fin d₂))} :
        Finset (ThreeIdx d₁ d₂ d₃)) ∈ P := fun ⟨j, hj⟩ ↦ by
    obtain ⟨i, hiP⟩ := (Finset.mem_filter.mp hj).2
    refine ⟨⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨j, hiP⟩⟩⟩, hiP, fun ⟨i', _⟩ hi'P ↦ ?_⟩
    have heq := pair_fst_eq_of_disj hPdisj hiP hi'P (by simp)
    exact Subtype.ext (Sum.inl.inj heq).symm
  have h13_uniq_i : ∀ i : (Finset.univ \ I₁₂ : Finset (Fin d₁)), ∃! l : K₁₃,
      ({Sum.inl (i : Fin d₁), Sum.inr (Sum.inr (l : Fin d₃))} :
        Finset (ThreeIdx d₁ d₂ d₃)) ∈ P := fun ⟨i, hi⟩ ↦ by
    have hi_not : i ∉ I₁₂ := (Finset.mem_sdiff.mp hi).2
    obtain ⟨I, hIP, hiI⟩ := Finset.mem_biUnion.mp (hPunion ▸ Finset.mem_univ (Sum.inl i))
    rcases hPpair I hIP with ⟨i', j', rfl, _⟩ | ⟨i', l', rfl, _⟩ | ⟨j', l', rfl, _⟩
    · rcases Finset.mem_insert.mp hiI with h1 | h2
      · have hii' : i = i' := Sum.inl.inj h1; subst hii'
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨j', hIP⟩⟩) hi_not
      · exact absurd (Finset.mem_singleton.mp h2) (by simp)
    · rcases Finset.mem_insert.mp hiI with h1 | h2
      · have hii' : i = i' := Sum.inl.inj h1; subst hii'
        refine ⟨⟨l', Finset.mem_filter.mpr ⟨Finset.mem_univ l', ⟨i, hIP⟩⟩⟩, hIP,
          fun ⟨l'', _⟩ hl''P ↦ ?_⟩
        have heq := pair_snd_eq_of_disj hPdisj hIP hl''P (by simp)
        exact Subtype.ext (Sum.inr.inj (Sum.inr.inj heq)).symm
      · exact absurd (Finset.mem_singleton.mp h2) (by simp)
    · rcases Finset.mem_insert.mp hiI with h1 | h2
      · exact absurd h1 (by simp)
      · exact absurd (Finset.mem_singleton.mp h2) (by simp)
  have h13_uniq_l : ∀ l : K₁₃, ∃! i : (Finset.univ \ I₁₂ : Finset (Fin d₁)),
      ({Sum.inl (i : Fin d₁), Sum.inr (Sum.inr (l : Fin d₃))} :
        Finset (ThreeIdx d₁ d₂ d₃)) ∈ P := fun ⟨l, hl⟩ ↦ by
    obtain ⟨i, hiP⟩ := (Finset.mem_filter.mp hl).2
    have hi_not : i ∉ I₁₂ := fun hi12 ↦ by
      obtain ⟨j, hjP⟩ := (Finset.mem_filter.mp hi12).2
      exact absurd (pair_snd_eq_of_disj hPdisj hiP hjP (by simp)) (by simp)
    refine ⟨⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi_not⟩⟩, hiP, fun ⟨i', _⟩ hi'P ↦ ?_⟩
    have heq := pair_fst_eq_of_disj hPdisj hiP hi'P (by simp)
    exact Subtype.ext (Sum.inl.inj heq).symm
  have h23_uniq_j : ∀ j : (Finset.univ \ J₁₂ : Finset (Fin d₂)),
      ∃! l : (Finset.univ \ K₁₃ : Finset (Fin d₃)),
        ({Sum.inr (Sum.inl (j : Fin d₂)), Sum.inr (Sum.inr (l : Fin d₃))} :
          Finset (ThreeIdx d₁ d₂ d₃)) ∈ P := fun ⟨j, hj⟩ ↦ by
    have hj_not : j ∉ J₁₂ := (Finset.mem_sdiff.mp hj).2
    obtain ⟨I, hIP, hjI⟩ := Finset.mem_biUnion.mp (hPunion ▸ Finset.mem_univ (Sum.inr (Sum.inl j)))
    rcases hPpair I hIP with ⟨i', j', rfl, _⟩ | ⟨i', l', rfl, _⟩ | ⟨j', l', rfl, _⟩
    · rcases Finset.mem_insert.mp hjI with h1 | h2
      · exact absurd h1 (by simp)
      · have hjj' : j = j' := Sum.inl.inj (Sum.inr.inj (Finset.mem_singleton.mp h2)); subst hjj'
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ j, ⟨i', hIP⟩⟩) hj_not
    · rcases Finset.mem_insert.mp hjI with h1 | h2
      · exact absurd h1 (by simp)
      · exact absurd (Finset.mem_singleton.mp h2) (by simp)
    · rcases Finset.mem_insert.mp hjI with h1 | h2
      · have hjj' : j = j' := Sum.inl.inj (Sum.inr.inj h1); subst hjj'
        have hl_not : l' ∉ K₁₃ := fun hl13 ↦ by
          obtain ⟨i', hi'P⟩ := (Finset.mem_filter.mp hl13).2
          exact absurd (pair_fst_eq_of_disj hPdisj hIP hi'P (by simp)) (by simp)
        refine ⟨⟨l', Finset.mem_sdiff.mpr ⟨Finset.mem_univ l', hl_not⟩⟩, hIP,
          fun ⟨l'', _⟩ hl''P ↦ ?_⟩
        have heq := pair_snd_eq_of_disj hPdisj hIP hl''P (by simp)
        exact Subtype.ext (Sum.inr.inj (Sum.inr.inj heq)).symm
      · exact absurd (Finset.mem_singleton.mp h2) (by simp)
  have h23_uniq_l : ∀ l : (Finset.univ \ K₁₃ : Finset (Fin d₃)),
      ∃! j : (Finset.univ \ J₁₂ : Finset (Fin d₂)),
        ({Sum.inr (Sum.inl (j : Fin d₂)), Sum.inr (Sum.inr (l : Fin d₃))} :
          Finset (ThreeIdx d₁ d₂ d₃)) ∈ P := fun ⟨l, hl⟩ ↦ by
    have hl_not : l ∉ K₁₃ := (Finset.mem_sdiff.mp hl).2
    obtain ⟨I, hIP, hlI⟩ := Finset.mem_biUnion.mp (hPunion ▸ Finset.mem_univ (Sum.inr (Sum.inr l)))
    rcases hPpair I hIP with ⟨i', j', rfl, _⟩ | ⟨i', l', rfl, _⟩ | ⟨j', l', rfl, _⟩
    · rcases Finset.mem_insert.mp hlI with h1 | h2
      · exact absurd h1 (by simp)
      · exact absurd (Finset.mem_singleton.mp h2) (by simp)
    · rcases Finset.mem_insert.mp hlI with h1 | h2
      · exact absurd h1 (by simp)
      · have hll' : l = l' := Sum.inr.inj (Sum.inr.inj (Finset.mem_singleton.mp h2)); subst hll'
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ l, ⟨i', hIP⟩⟩) hl_not
    · rcases Finset.mem_insert.mp hlI with h1 | h2
      · exact absurd h1 (by simp)
      · have hll' : l = l' := Sum.inr.inj (Sum.inr.inj (Finset.mem_singleton.mp h2)); subst hll'
        have hj_not : j' ∉ J₁₂ := fun hj12 ↦ by
          obtain ⟨i', hi'P⟩ := (Finset.mem_filter.mp hj12).2
          have h1' : ({Sum.inr (Sum.inl j'), Sum.inl i'} : Finset (ThreeIdx d₁ d₂ d₃)) ∈ P := by
            simpa [Finset.pair_comm] using hi'P
          exact absurd (pair_snd_eq_of_disj hPdisj hIP h1' (by simp)) (by simp)
        refine ⟨⟨j', Finset.mem_sdiff.mpr ⟨Finset.mem_univ j', hj_not⟩⟩, hIP,
          fun ⟨j'', _⟩ hj''P ↦ ?_⟩
        have heq := pair_fst_eq_of_disj hPdisj hIP hj''P (by simp)
        exact Subtype.ext (Sum.inl.inj (Sum.inr.inj heq)).symm
  let σ₁₂ : I₁₂ ≃ J₁₂ :=
    { toFun := fun i ↦ Classical.choose (h12_uniq_i i)
      invFun := fun j ↦ Classical.choose (h12_uniq_j j)
      left_inv := fun i ↦ ((Classical.choose_spec
        (h12_uniq_j (Classical.choose (h12_uniq_i i)))).2 i
        (Classical.choose_spec (h12_uniq_i i)).1).symm
      right_inv := fun j ↦ ((Classical.choose_spec
        (h12_uniq_i (Classical.choose (h12_uniq_j j)))).2 j
        (Classical.choose_spec (h12_uniq_j j)).1).symm }
  let σ₁₃ : (Finset.univ \ I₁₂ : Finset (Fin d₁)) ≃ K₁₃ :=
    { toFun := fun i ↦ Classical.choose (h13_uniq_i i)
      invFun := fun l ↦ Classical.choose (h13_uniq_l l)
      left_inv := fun i ↦ ((Classical.choose_spec
        (h13_uniq_l (Classical.choose (h13_uniq_i i)))).2 i
        (Classical.choose_spec (h13_uniq_i i)).1).symm
      right_inv := fun l ↦ ((Classical.choose_spec
        (h13_uniq_i (Classical.choose (h13_uniq_l l)))).2 l
        (Classical.choose_spec (h13_uniq_l l)).1).symm }
  let σ₂₃ : (Finset.univ \ J₁₂ : Finset (Fin d₂)) ≃ (Finset.univ \ K₁₃ : Finset (Fin d₃)) :=
    { toFun := fun j ↦ Classical.choose (h23_uniq_j j)
      invFun := fun l ↦ Classical.choose (h23_uniq_l l)
      left_inv := fun j ↦ ((Classical.choose_spec
        (h23_uniq_l (Classical.choose (h23_uniq_j j)))).2 j
        (Classical.choose_spec (h23_uniq_j j)).1).symm
      right_inv := fun l ↦ ((Classical.choose_spec
        (h23_uniq_j (Classical.choose (h23_uniq_l l)))).2 l
        (Classical.choose_spec (h23_uniq_l l)).1).symm }
  refine ⟨⟨I₁₂, J₁₂, K₁₃, σ₁₂, σ₁₃, σ₂₃⟩, fun i ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · have hmem := (Classical.choose_spec (h12_uniq_i i)).1
    rcases hPpair _ hmem with ⟨i', j', heq, hsum⟩ | ⟨i', l', heq, _⟩ | ⟨j', l', heq, _⟩
    · have hi' : (i : Fin d₁) = i' := by
        rcases Finset.mem_insert.mp (heq ▸ Finset.mem_insert_self _ _) with h | h
        · exact Sum.inl.inj h
        · exact absurd (Finset.mem_singleton.mp h) (by simp)
      have hj' : (σ₁₂ i : Fin d₂) = j' := by
        rcases Finset.mem_insert.mp
            (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) with h | h
        · exact absurd h (by simp)
        · exact Sum.inl.inj (Sum.inr.inj (Finset.mem_singleton.mp h))
      simpa only [hi', hj'] using hsum
    · have hbad : Sum.inr (Sum.inl (σ₁₂ i : Fin d₂)) ∈
          ({Sum.inl i', Sum.inr (Sum.inr l')} : Finset (ThreeIdx d₁ d₂ d₃)) :=
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp at hbad
    · have hbad : Sum.inl (i : Fin d₁) ∈
          ({Sum.inr (Sum.inl j'), Sum.inr (Sum.inr l')} : Finset (ThreeIdx d₁ d₂ d₃)) :=
        heq ▸ Finset.mem_insert_self _ _
      simp at hbad
  · have hmem := (Classical.choose_spec (h13_uniq_i i)).1
    rcases hPpair _ hmem with ⟨i', j', heq, _⟩ | ⟨i', l', heq, hsum⟩ | ⟨j', l', heq, _⟩
    · have hbad : Sum.inr (Sum.inr (σ₁₃ i : Fin d₃)) ∈
          ({Sum.inl i', Sum.inr (Sum.inl j')} : Finset (ThreeIdx d₁ d₂ d₃)) :=
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp at hbad
    · have hi' : (i : Fin d₁) = i' := by
        rcases Finset.mem_insert.mp (heq ▸ Finset.mem_insert_self _ _) with h | h
        · exact Sum.inl.inj h
        · exact absurd (Finset.mem_singleton.mp h) (by simp)
      have hl' : (σ₁₃ i : Fin d₃) = l' := by
        rcases Finset.mem_insert.mp
            (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) with h | h
        · exact absurd h (by simp)
        · exact Sum.inr.inj (Sum.inr.inj (Finset.mem_singleton.mp h))
      simpa only [hi', hl'] using hsum
    · have hbad : Sum.inl (i : Fin d₁) ∈
          ({Sum.inr (Sum.inl j'), Sum.inr (Sum.inr l')} : Finset (ThreeIdx d₁ d₂ d₃)) :=
        heq ▸ Finset.mem_insert_self _ _
      simp at hbad
  · have hmem := (Classical.choose_spec (h23_uniq_j j)).1
    rcases hPpair _ hmem with ⟨i', j', heq, _⟩ | ⟨i', l', heq, _⟩ | ⟨j', l', heq, hsum⟩
    · have hbad : Sum.inr (Sum.inr (σ₂₃ j : Fin d₃)) ∈
          ({Sum.inl i', Sum.inr (Sum.inl j')} : Finset (ThreeIdx d₁ d₂ d₃)) :=
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp at hbad
    · have hbad : Sum.inr (Sum.inl (j : Fin d₂)) ∈
          ({Sum.inl i', Sum.inr (Sum.inr l')} : Finset (ThreeIdx d₁ d₂ d₃)) :=
        heq ▸ Finset.mem_insert_self _ _
      simp at hbad
    · have hj' : (j : Fin d₂) = j' := by
        rcases Finset.mem_insert.mp (heq ▸ Finset.mem_insert_self _ _) with h | h
        · exact Sum.inl.inj (Sum.inr.inj h)
        · exact absurd (Finset.mem_singleton.mp h) (by simp)
      have hl' : (σ₂₃ j : Fin d₃) = l' := by
        rcases Finset.mem_insert.mp
            (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) with h | h
        · exact absurd h (by simp)
        · exact Sum.inr.inj (Sum.inr.inj (Finset.mem_singleton.mp h))
      simpa only [hj', hl'] using hsum

end PartitionExtraction

end Papers.arxiv_2408_09448
