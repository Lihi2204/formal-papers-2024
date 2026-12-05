module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George E. Andrews, Mohamed El Bachraoui,
   "Legendre theorems for certain overpartitions and overpartition pairs", arXiv:2412.11508,
   https://arxiv.org/abs/2412.11508. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import PaperLib.Combinatorics.Overpartition.Basic
public import Mathlib.RingTheory.PowerSeries.PiTopology

import PaperLib.NumberTheory.QSeries.JacobiTripleProduct
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Combinatorial Interpretations and Generating Series for Overpartition Pairs

Combinatorial definitions, small-parameter evaluations, and formal as well as analytic generating
series identities for the overpartition and overpartition-pair counting functions introduced in
Section 2 of George E. Andrews and Mohamed El Bachraoui, *"Legendre theorems for certain
overpartitions and overpartition pairs"* (`arXiv:2412.11508v1`).

## Main declarations

- `Papers.arxiv_2412_11508.distinctOverpartitions`,
  `Papers.arxiv_2412_11508.distinctOverpartitionsEquiv`: overpartitions of `n` into distinct
  parts and their explicit bijection with pairs `(O, N)` of positive finite sets summing to `n`.
- `Papers.arxiv_2412_11508.distinctOverpartitionPairs`,
  `Papers.arxiv_2412_11508.DistinctOverpartitionPair`, `Papers.arxiv_2412_11508.smallestPart`,
  `Papers.arxiv_2412_11508.totalParts`, `Papers.arxiv_2412_11508.nonOverlinedPartsCount`,
  `Papers.arxiv_2412_11508.distinctOverpartitionPairsEquiv`: overpartition pairs of `n` into
  distinct parts, their smallest part `s(π)`, part-count statistics, and 4-tuple bijection.
- `Papers.arxiv_2412_11508.FSet`, `F`, `F₀`, `F₁`, `F'`, `G₀`, `G₁`, `G'`: overpartitions into
  distinct parts whose smallest part is overlined and whose non-overlined parts lie in
  `[s(π), 2 s(π))`.
- `Papers.arxiv_2412_11508.ASet`, `A`, `A₀`, `A₁`, `A'`, `A₂`, `A₃`, `A''` (and literal-prose
  `AProseSet`, `AProse`, `AProse₀`, `AProse₁`, `AProse'`, `AProse₂`, `AProse₃`, `AProse''`),
  `BSet`, `B`, `B₀`, `B₁`, `B'`, `CSet`, `C`, `C₀`, `C₁`, `C'`, `DSet`, `D`, `D₀`, `D₁`, `D'`:
  the five restricted overpartition-pair families and their parity-difference sequences.
- Concrete evaluations at small `n` (`F 4 = 4`, `A 3 = 4`, `B 3 = 5`, `C 3 = 5`, `D 4 = 4`,
  `D 5 = 6`, and `AProse' 2 = -1 ∧ AProse'' 2 = 1`).
- Formal `PowerSeries ℤ` identities (`powerSeries_F'`, `powerSeries_G'`, `powerSeries_A'`,
  `powerSeries_A''`, `powerSeries_B'`, `powerSeries_C'`, `powerSeries_D'`) and analytic `tsum`
  identities (`tsum_F'`, `tsum_G'`, `tsum_A'`, `tsum_A''`, `tsum_B'`, `tsum_C'`, `tsum_D'`) over
  any complete normed field `𝕜` with `‖q‖ < 1`.

## Source correspondence

Corresponds to Section 2 (`\label{sec combinatorial}`, Definitions 1–5 and Equations
`(2.1)`–`(2.7)`) of `main.tex` (`arXiv:2412.11508v1`).

## Formalization Notes

1. **Omitted strict bound on overlined parts of `\lambda_2` in Definition 2 (`def A`)**:
   In `arXiv:2412.11508v1` (Section 2, Definition 2), the prose defining `A(n)` states
   `s(\pi) = s(\lambda_1)` (which only implies that all parts of `\lambda_2` are `\ge s(\pi)`),
   omitting the requirement that the overlined parts of `\lambda_2` are strictly greater than
   `s(\pi)`. By contrast, the generating-function derivation immediately following Definition 2 uses
   `(q^{n+1}; q)_\infty` for the overlined parts of `\lambda_2`, and the main identities `(2.3)`
   and `(2.4)` require strict inequality. Under the literal prose (`AProse`), the pair
   `((\bar{1}), (\bar{1}))` is counted at `n = 2`, giving `AProse' 2 = -1` and `AProse'' 2 = 1`,
   whereas the repaired condition `overlined(\lambda_2) > s(\pi)` yields `A' 2 = 0` and
   `A'' 2 = 0`, matching Equations `(2.3)` and `(2.4)`.
2. **Parity-label swap in the `n = 3` example for `A(3)`**: Definition 2 defines `A_0(n)` (resp.
   `A_1(n)`) as the count of pairs in `A(n)` with an even (resp. odd) number of parts, and
   `A'(n) = A_1(n) - A_0(n)`. At `n = 3`, `((\bar{3}), \emptyset)` has `1` part (odd, `A_1(3) = 1`)
   and the remaining three pairs each have `2` parts (even, `A_0(3) = 3`), giving
   `A'(3) = 1 - 3 = -2`; the example prose swaps the labels `A_0(3)` and `A_1(3)`.
3. **Minor typographical slips in Section 2 examples**: In the `B(3)` example, `B_0(3) = 2` is
   written a second time in place of `B_1(3) = 2`; in the `C(3)` example, `((\bar{2}), (\bar{1}))`
   (which has `s(\lambda_1) = 2 \ne 1 = s(\pi)`) is written in place of `((\bar{1}), (\bar{2}))`;
   and in the `D(4)` example, `D(4) = 5` is stated while enumerating the `4` valid pairs and
   computing `D_0(4) = 1`, `D_1(4) = 3`, `D'(4) = -2`.
-/

@[expose] public section

namespace Papers.arxiv_2412_11508

open Nat.Partition
open TauCeti (qPochhammer qPochhammerInf)
open PowerSeries (X)
open scoped PowerSeries.WithPiTopology

/-! ### Distinct Overpartitions and Overpartition Pairs -/

/-- The multiset of non-overlined parts `p.parts - S.val` of an overpartition `(p, S)`. -/
def nonOverlinedParts {n : ℕ} (x : Nat.Partition n × Finset ℕ) : Multiset ℕ :=
  x.1.parts - x.2.val

/-- Definitional unfolding of `nonOverlinedParts`. -/
theorem nonOverlinedParts_def {n : ℕ} (x : Nat.Partition n × Finset ℕ) :
    nonOverlinedParts x = x.1.parts - x.2.val := rfl

@[simp, grind =]
theorem mem_nonOverlinedParts {n : ℕ} {x : Nat.Partition n × Finset ℕ} {a : ℕ} :
    a ∈ nonOverlinedParts x ↔ a ∈ x.1.parts - x.2.val := Iff.rfl

/-- The smallest part `s(\pi)` of an overpartition `x = (p, S)`, returning `0` when `n = 0`. -/
def overpartitionSmallestPart {n : ℕ} (x : Nat.Partition n × Finset ℕ) : ℕ :=
  if h : x.1.parts.toFinset.Nonempty then x.1.parts.toFinset.min' h else 0

/-- Definitional unfolding of `overpartitionSmallestPart`. -/
theorem overpartitionSmallestPart_def {n : ℕ} (x : Nat.Partition n × Finset ℕ) :
    overpartitionSmallestPart x =
      if h : x.1.parts.toFinset.Nonempty then x.1.parts.toFinset.min' h else 0 := rfl

@[simp]
theorem overpartitionSmallestPart_zero (x : Nat.Partition 0 × Finset ℕ) :
    overpartitionSmallestPart x = 0 := by
  rw [overpartitionSmallestPart_def]
  exact dite_eq_right fun h ↦ by
    obtain ⟨a, ha⟩ := h
    simp [Nat.Partition.partition_zero_parts] at ha

/-- The finite set of overpartitions of `n` into distinct parts, i.e., overpartitions `(p, S)`
for which the multiset of non-overlined parts `p.parts - S.val` has no duplicates. -/
def distinctOverpartitions (n : ℕ) : Finset (Nat.Partition n × Finset ℕ) :=
  (overpartitions n).filter fun x ↦ (x.1.parts - x.2.val).Nodup

/-- Definitional unfolding of `distinctOverpartitions`. -/
theorem distinctOverpartitions_def (n : ℕ) :
    distinctOverpartitions n =
      (overpartitions n).filter fun x ↦ (x.1.parts - x.2.val).Nodup := rfl

/-- Membership characterization for `distinctOverpartitions n`. -/
@[simp, grind =]
theorem mem_distinctOverpartitions {n : ℕ} {x : Nat.Partition n × Finset ℕ} :
    x ∈ distinctOverpartitions n ↔ IsOverpartition x.1 x.2 ∧ (x.1.parts - x.2.val).Nodup := by
  rw [distinctOverpartitions_def, Finset.mem_filter, mem_overpartitions]

/-- Explicit equivalence between overpartitions of `n` into distinct parts and pairs `(O, N)` of
finite sets of positive integers satisfying `O.sum id + N.sum id = n`. -/
def distinctOverpartitionsEquiv (n : ℕ) :
    {x // x ∈ distinctOverpartitions n} ≃
      {y : Finset ℕ × Finset ℕ //
        (∀ a ∈ y.1, 0 < a) ∧ (∀ a ∈ y.2, 0 < a) ∧ y.1.sum id + y.2.sum id = n} where
  toFun x :=
    have hx := mem_distinctOverpartitions.mp x.2
    have hle : x.1.2.val ≤ x.1.1.parts :=
      (Multiset.le_iff_subset x.1.2.nodup).mpr fun _ ha ↦
        Multiset.mem_toFinset.mp ((isOverpartition_iff.mp hx.1) ha)
    ⟨(x.1.2, (x.1.1.parts - x.1.2.val).toFinset),
      fun _ ha ↦ x.1.1.parts_pos (Multiset.mem_toFinset.mp ((isOverpartition_iff.mp hx.1) ha)),
      fun _ ha ↦ x.1.1.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _)
        (Multiset.mem_toFinset.mp ha)),
      by
        have hdedup : (x.1.1.parts - x.1.2.val).toFinset.val = x.1.1.parts - x.1.2.val :=
          Multiset.dedup_eq_self.mpr hx.2
        simp only [Finset.sum_eq_multiset_sum, Multiset.map_id, hdedup]
        rw [add_comm, ← Multiset.sum_add, Multiset.sub_add_cancel hle, x.1.1.parts_sum]⟩
  invFun y :=
    let p : Nat.Partition n :=
      ⟨y.1.1.val + y.1.2.val,
        fun ha ↦ (Multiset.mem_add.mp ha).elim (fun h ↦ y.2.1 _ h) (fun h ↦ y.2.2.1 _ h),
        by
          have hsum := y.2.2.2
          simp only [Finset.sum_eq_multiset_sum, Multiset.map_id] at hsum
          rw [Multiset.sum_add, hsum]⟩
    ⟨(p, y.1.1), by
      rw [mem_distinctOverpartitions, isOverpartition_iff]
      refine ⟨fun a ha ↦ Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (Or.inl ha)), ?_⟩
      dsimp only [p]
      rw [add_tsub_cancel_left]
      exact y.1.2.nodup⟩
  left_inv x := by
    obtain ⟨⟨p, S⟩, hx⟩ := x
    have hx' := mem_distinctOverpartitions.mp hx
    have hle : S.val ≤ p.parts :=
      (Multiset.le_iff_subset S.nodup).mpr fun _ ha ↦
        Multiset.mem_toFinset.mp ((isOverpartition_iff.mp hx'.1) ha)
    refine Subtype.ext (Prod.ext (Nat.Partition.ext ?_) rfl)
    have hdedup : (p.parts - S.val).toFinset.val = p.parts - S.val :=
      Multiset.dedup_eq_self.mpr hx'.2
    change S.val + (p.parts - S.val).toFinset.val = p.parts
    rw [hdedup, add_comm, Multiset.sub_add_cancel hle]
  right_inv y := by
    obtain ⟨⟨O, N⟩, hO, hN, hsum⟩ := y
    refine Subtype.ext (Prod.ext rfl ?_)
    dsimp only
    rw [add_tsub_cancel_left]
    ext a
    simp

@[simp]
theorem distinctOverpartitionsEquiv_apply_fst (n : ℕ) (x : {x // x ∈ distinctOverpartitions n}) :
    (distinctOverpartitionsEquiv n x).1.1 = x.1.2 := rfl

@[simp]
theorem distinctOverpartitionsEquiv_apply_snd (n : ℕ) (x : {x // x ∈ distinctOverpartitions n}) :
    (distinctOverpartitionsEquiv n x).1.2 = (x.1.1.parts - x.1.2.val).toFinset := rfl

@[simp]
theorem distinctOverpartitionsEquiv_symm_apply_fst_parts (n : ℕ)
    (y : {y : Finset ℕ × Finset ℕ //
      (∀ a ∈ y.1, 0 < a) ∧ (∀ a ∈ y.2, 0 < a) ∧ y.1.sum id + y.2.sum id = n}) :
    ((distinctOverpartitionsEquiv n).symm y).1.1.parts = y.1.1.val + y.1.2.val := rfl

@[simp]
theorem distinctOverpartitionsEquiv_symm_apply_snd (n : ℕ)
    (y : {y : Finset ℕ × Finset ℕ //
      (∀ a ∈ y.1, 0 < a) ∧ (∀ a ∈ y.2, 0 < a) ∧ y.1.sum id + y.2.sum id = n}) :
    ((distinctOverpartitionsEquiv n).symm y).1.2 = y.1.1 := rfl

/-- The finite set of overpartition pairs `\pi = (\lambda_1, \lambda_2)` of `n` into distinct
parts, indexed by the weight `k \in \{0, \dots, n\}` of `\lambda_1`. -/
def distinctOverpartitionPairs (n : ℕ) :
    Finset ((k : Fin (n + 1)) × (Nat.Partition k.1 × Finset ℕ) ×
      (Nat.Partition (n - k.1) × Finset ℕ)) :=
  (Finset.univ : Finset (Fin (n + 1))).sigma fun k ↦
    distinctOverpartitions k.1 ×ˢ distinctOverpartitions (n - k.1)

/-- Definitional unfolding of `distinctOverpartitionPairs`. -/
theorem distinctOverpartitionPairs_def (n : ℕ) :
    distinctOverpartitionPairs n =
      (Finset.univ : Finset (Fin (n + 1))).sigma fun k ↦
        distinctOverpartitions k.1 ×ˢ distinctOverpartitions (n - k.1) := rfl

/-- Membership characterization for `distinctOverpartitionPairs n`. -/
@[simp, grind =]
theorem mem_distinctOverpartitionPairs {n : ℕ}
    {π : (k : Fin (n + 1)) × (Nat.Partition k.1 × Finset ℕ) ×
      (Nat.Partition (n - k.1) × Finset ℕ)} :
    π ∈ distinctOverpartitionPairs n ↔
      π.2.1 ∈ distinctOverpartitions π.1.1 ∧ π.2.2 ∈ distinctOverpartitions (n - π.1.1) := by
  simp [distinctOverpartitionPairs_def]

/-- The type of overpartition pairs `\pi = (\lambda_1, \lambda_2)` of `n` into distinct parts. -/
abbrev DistinctOverpartitionPair (n : ℕ) :=
  {π : (k : Fin (n + 1)) × (Nat.Partition k.1 × Finset ℕ) ×
    (Nat.Partition (n - k.1) × Finset ℕ) // π ∈ distinctOverpartitionPairs n}

/-- The smallest part `s(\pi)` of an overpartition pair `\pi = (\lambda_1, \lambda_2)`, returning
`0` when `n = 0`. -/
def smallestPart {n : ℕ} (π : DistinctOverpartitionPair n) : ℕ :=
  let s := π.1.2.1.1.parts.toFinset ∪ π.1.2.2.1.parts.toFinset
  if h : s.Nonempty then s.min' h else 0

/-- Definitional unfolding of `smallestPart`. -/
theorem smallestPart_def {n : ℕ} (π : DistinctOverpartitionPair n) :
    smallestPart π =
      let s := π.1.2.1.1.parts.toFinset ∪ π.1.2.2.1.parts.toFinset
      if h : s.Nonempty then s.min' h else 0 := rfl

@[simp]
theorem smallestPart_zero (π : DistinctOverpartitionPair 0) : smallestPart π = 0 := by
  obtain ⟨⟨⟨k, hk⟩, p₁, p₂⟩, _⟩ := π
  have hk0 : k = 0 := by omega
  subst hk0
  rw [smallestPart_def]
  exact dite_eq_right fun h ↦ by
    obtain ⟨a, ha⟩ := h
    simp [Nat.Partition.partition_zero_parts] at ha

/-- The total number of parts (overlined and non-overlined, across both components) of an
overpartition pair `\pi = (\lambda_1, \lambda_2)`. -/
def totalParts {n : ℕ} (π : DistinctOverpartitionPair n) : ℕ :=
  π.1.2.1.1.parts.card + π.1.2.2.1.parts.card

/-- Definitional unfolding of `totalParts`. -/
theorem totalParts_def {n : ℕ} (π : DistinctOverpartitionPair n) :
    totalParts π = π.1.2.1.1.parts.card + π.1.2.2.1.parts.card := rfl

/-- The number of non-overlined parts across both components of an overpartition pair
`\pi = (\lambda_1, \lambda_2)`. -/
def nonOverlinedPartsCount {n : ℕ} (π : DistinctOverpartitionPair n) : ℕ :=
  (nonOverlinedParts π.1.2.1).card + (nonOverlinedParts π.1.2.2).card

/-- Definitional unfolding of `nonOverlinedPartsCount`. -/
theorem nonOverlinedPartsCount_def {n : ℕ} (π : DistinctOverpartitionPair n) :
    nonOverlinedPartsCount π =
      (nonOverlinedParts π.1.2.1).card + (nonOverlinedParts π.1.2.2).card := rfl

private theorem pair_sigma_ext {n k₁ k₂ : ℕ} (hk : k₁ = k₂)
    (hk1 : k₁ < n + 1) (hk2 : k₂ < n + 1)
    (x₁ : Nat.Partition k₁ × Finset ℕ) (x₂ : Nat.Partition k₂ × Finset ℕ)
    (y₁ : Nat.Partition (n - k₁) × Finset ℕ) (y₂ : Nat.Partition (n - k₂) × Finset ℕ)
    (hx : x₁.1.parts = x₂.1.parts ∧ x₁.2 = x₂.2)
    (hy : y₁.1.parts = y₂.1.parts ∧ y₁.2 = y₂.2) :
    (⟨⟨k₁, hk1⟩, x₁, y₁⟩ : (k : Fin (n + 1)) × (Nat.Partition k.1 × Finset ℕ) ×
      (Nat.Partition (n - k.1) × Finset ℕ)) = ⟨⟨k₂, hk2⟩, x₂, y₂⟩ := by
  subst hk
  congr 2
  · exact Prod.ext (Nat.Partition.ext hx.1) hx.2
  · exact Prod.ext (Nat.Partition.ext hy.1) hy.2

/-- Explicit equivalence between overpartition pairs `DistinctOverpartitionPair n` and 4-tuples
`(O₁, N₁, O₂, N₂)` of finite sets of positive integers summing to `n`. -/
def distinctOverpartitionPairsEquiv (n : ℕ) :
    DistinctOverpartitionPair n ≃
      {q : (Finset ℕ × Finset ℕ) × (Finset ℕ × Finset ℕ) //
        ((∀ a ∈ q.1.1, 0 < a) ∧ (∀ a ∈ q.1.2, 0 < a)) ∧
        ((∀ a ∈ q.2.1, 0 < a) ∧ (∀ a ∈ q.2.2, 0 < a)) ∧
        (q.1.1.sum id + q.1.2.sum id) + (q.2.1.sum id + q.2.2.sum id) = n} where
  toFun π :=
    have hπ := mem_distinctOverpartitionPairs.mp π.2
    let y₁ := distinctOverpartitionsEquiv π.1.1.1 ⟨π.1.2.1, hπ.1⟩
    let y₂ := distinctOverpartitionsEquiv (n - π.1.1.1) ⟨π.1.2.2, hπ.2⟩
    ⟨(y₁.1, y₂.1), ⟨y₁.2.1, y₁.2.2.1⟩, ⟨y₂.2.1, y₂.2.2.1⟩, by
      rw [y₁.2.2.2, y₂.2.2.2, Nat.add_sub_of_le (Nat.lt_succ_iff.mp π.1.1.2)]⟩
  invFun q := by
    rcases q with ⟨⟨⟨O₁, N₁⟩, ⟨O₂, N₂⟩⟩, ⟨hO₁, hN₁⟩, ⟨hO₂, hN₂⟩, hsum⟩
    set s₁ := O₁.sum id
    set s₂ := N₁.sum id
    set s₃ := O₂.sum id
    set s₄ := N₂.sum id
    let k : Fin (n + 1) := ⟨s₁ + s₂, Nat.lt_succ_of_le (by omega)⟩
    let x₁ := (distinctOverpartitionsEquiv k.1).symm ⟨(O₁, N₁), hO₁, hN₁, rfl⟩
    let x₂ := (distinctOverpartitionsEquiv (n - k.1)).symm
      ⟨(O₂, N₂), hO₂, hN₂, by dsimp [k]; omega⟩
    exact ⟨⟨k, x₁.1, x₂.1⟩, mem_distinctOverpartitionPairs.mpr ⟨x₁.2, x₂.2⟩⟩
  left_inv π := by
    obtain ⟨⟨⟨kv, hkv⟩, p₁, p₂⟩, hπ⟩ := π
    have hπ' := mem_distinctOverpartitionPairs.mp hπ
    have hdx1 := mem_distinctOverpartitions.mp hπ'.1
    have hdx2 := mem_distinctOverpartitions.mp hπ'.2
    have hle1 : p₁.2.val ≤ p₁.1.parts :=
      (Multiset.le_iff_subset p₁.2.nodup).mpr fun _ ha ↦
        Multiset.mem_toFinset.mp ((isOverpartition_iff.mp hdx1.1) ha)
    have hle2 : p₂.2.val ≤ p₂.1.parts :=
      (Multiset.le_iff_subset p₂.2.nodup).mpr fun _ ha ↦
        Multiset.mem_toFinset.mp ((isOverpartition_iff.mp hdx2.1) ha)
    have hk : (distinctOverpartitionsEquiv kv ⟨p₁, hπ'.1⟩).1.1.sum id +
        (distinctOverpartitionsEquiv kv ⟨p₁, hπ'.1⟩).1.2.sum id = kv :=
      (distinctOverpartitionsEquiv kv ⟨p₁, hπ'.1⟩).2.2.2
    refine Subtype.ext (pair_sigma_ext hk _ hkv _ p₁ _ p₂ ⟨?_, rfl⟩ ⟨?_, rfl⟩)
    · have hd1 : (p₁.1.parts - p₁.2.val).toFinset.val = p₁.1.parts - p₁.2.val :=
        Multiset.dedup_eq_self.mpr hdx1.2
      change p₁.2.val + (p₁.1.parts - p₁.2.val).toFinset.val = p₁.1.parts
      rw [hd1, add_comm, Multiset.sub_add_cancel hle1]
    · have hd2 : (p₂.1.parts - p₂.2.val).toFinset.val = p₂.1.parts - p₂.2.val :=
        Multiset.dedup_eq_self.mpr hdx2.2
      change p₂.2.val + (p₂.1.parts - p₂.2.val).toFinset.val = p₂.1.parts
      rw [hd2, add_comm, Multiset.sub_add_cancel hle2]
  right_inv q := by
    obtain ⟨⟨⟨O₁, N₁⟩, ⟨O₂, N₂⟩⟩, ⟨hO₁, hN₁⟩, ⟨hO₂, hN₂⟩, hsum⟩ := q
    refine Subtype.ext (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_))
    · rfl
    · dsimp only
      rw [distinctOverpartitionsEquiv_apply_snd, distinctOverpartitionsEquiv_symm_apply_fst_parts,
        distinctOverpartitionsEquiv_symm_apply_snd, add_tsub_cancel_left]
      ext a; simp
    · rfl
    · dsimp only
      rw [distinctOverpartitionsEquiv_apply_snd, distinctOverpartitionsEquiv_symm_apply_fst_parts,
        distinctOverpartitionsEquiv_symm_apply_snd, add_tsub_cancel_left]
      ext a; simp

@[simp]
theorem distinctOverpartitionPairsEquiv_apply_fst_fst {n : ℕ} (π : DistinctOverpartitionPair n) :
    (distinctOverpartitionPairsEquiv n π).1.1.1 = π.1.2.1.2 := rfl

@[simp]
theorem distinctOverpartitionPairsEquiv_apply_fst_snd {n : ℕ} (π : DistinctOverpartitionPair n) :
    (distinctOverpartitionPairsEquiv n π).1.1.2 =
      (π.1.2.1.1.parts - π.1.2.1.2.val).toFinset := rfl

@[simp]
theorem distinctOverpartitionPairsEquiv_apply_snd_fst {n : ℕ} (π : DistinctOverpartitionPair n) :
    (distinctOverpartitionPairsEquiv n π).1.2.1 = π.1.2.2.2 := rfl

@[simp]
theorem distinctOverpartitionPairsEquiv_apply_snd_snd {n : ℕ} (π : DistinctOverpartitionPair n) :
    (distinctOverpartitionPairsEquiv n π).1.2.2 =
      (π.1.2.2.1.parts - π.1.2.2.2.val).toFinset := rfl

/-! ### Section 2 Overpartition and Overpartition-Pair Families (Definitions 1–5) -/

private theorem smallestPart_notMem_zero (π : DistinctOverpartitionPair 0) :
    smallestPart π ∉ π.1.2.1.2 := by
  rw [smallestPart_zero]
  intro h0
  have hπ := (mem_distinctOverpartitionPairs.mp π.2).1
  have hp := (isOverpartition_iff.mp (mem_distinctOverpartitions.mp hπ).1) h0
  exact absurd (π.1.2.1.1.parts_pos (Multiset.mem_toFinset.mp hp)) (by omega)

/-- The finite set of overpartitions `\pi` of `n` into distinct parts where `s(\pi)` occurs
overlined and all non-overlined parts lie in `[s(\pi), 2 s(\pi))`. -/
def FSet (n : ℕ) : Finset (Nat.Partition n × Finset ℕ) :=
  (distinctOverpartitions n).filter fun x ↦
    overpartitionSmallestPart x ∈ x.2 ∧
      ∀ a ∈ nonOverlinedParts x,
        overpartitionSmallestPart x ≤ a ∧ a < 2 * overpartitionSmallestPart x

/-- Definitional unfolding of `FSet`. -/
theorem FSet_def (n : ℕ) : FSet n = (distinctOverpartitions n).filter fun x ↦
    overpartitionSmallestPart x ∈ x.2 ∧ ∀ a ∈ nonOverlinedParts x,
      overpartitionSmallestPart x ≤ a ∧ a < 2 * overpartitionSmallestPart x := rfl

/-- Membership characterization for `FSet n`. -/
@[simp, grind =]
theorem mem_FSet {n : ℕ} {x : Nat.Partition n × Finset ℕ} :
    x ∈ FSet n ↔ x ∈ distinctOverpartitions n ∧ overpartitionSmallestPart x ∈ x.2 ∧
      ∀ a ∈ nonOverlinedParts x,
        overpartitionSmallestPart x ≤ a ∧ a < 2 * overpartitionSmallestPart x := by
  rw [FSet_def, Finset.mem_filter]

/-- `F n` is the cardinality of `FSet n`. -/
def F (n : ℕ) : ℕ := (FSet n).card
/-- `F₀ n` is the count of overpartitions in `FSet n` with an even number of parts. -/
def F₀ (n : ℕ) : ℕ := ((FSet n).filter fun x ↦ Even x.1.parts.card).card
/-- `F₁ n` is the count of overpartitions in `FSet n` with an odd number of parts. -/
def F₁ (n : ℕ) : ℕ := ((FSet n).filter fun x ↦ Odd x.1.parts.card).card
/-- `F' n = F₁ n - F₀ n`. -/
def F' (n : ℕ) : ℤ := (F₁ n : ℤ) - (F₀ n : ℤ)
/-- `G₀ n` is the count of overpartitions in `FSet n` with an even number of overlined parts. -/
def G₀ (n : ℕ) : ℕ := ((FSet n).filter fun x ↦ Even x.2.card).card
/-- `G₁ n` is the count of overpartitions in `FSet n` with an odd number of overlined parts. -/
def G₁ (n : ℕ) : ℕ := ((FSet n).filter fun x ↦ Odd x.2.card).card
/-- `G' n = G₁ n - G₀ n`. -/
def G' (n : ℕ) : ℤ := (G₁ n : ℤ) - (G₀ n : ℤ)

theorem F_def (n : ℕ) : F n = (FSet n).card := rfl
theorem F₀_def (n : ℕ) : F₀ n = ((FSet n).filter fun x ↦ Even x.1.parts.card).card := rfl
theorem F₁_def (n : ℕ) : F₁ n = ((FSet n).filter fun x ↦ Odd x.1.parts.card).card := rfl
theorem F'_def (n : ℕ) : F' n = (F₁ n : ℤ) - (F₀ n : ℤ) := rfl
theorem G₀_def (n : ℕ) : G₀ n = ((FSet n).filter fun x ↦ Even x.2.card).card := rfl
theorem G₁_def (n : ℕ) : G₁ n = ((FSet n).filter fun x ↦ Odd x.2.card).card := rfl
theorem G'_def (n : ℕ) : G' n = (G₁ n : ℤ) - (G₀ n : ℤ) := rfl

@[simp]
theorem FSet_zero : FSet 0 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx
  rw [mem_FSet] at hx
  have hsub := (isOverpartition_iff.mp (mem_distinctOverpartitions.mp hx.1).1) hx.2.1
  simp [Nat.Partition.partition_zero_parts] at hsub

@[simp] theorem F_zero : F 0 = 0 := by simp [F_def]
@[simp] theorem F₀_zero : F₀ 0 = 0 := by simp [F₀_def]
@[simp] theorem F₁_zero : F₁ 0 = 0 := by simp [F₁_def]
@[simp] theorem F'_zero : F' 0 = 0 := by simp [F'_def]
@[simp] theorem G₀_zero : G₀ 0 = 0 := by simp [G₀_def]
@[simp] theorem G₁_zero : G₁ 0 = 0 := by simp [G₁_def]
@[simp] theorem G'_zero : G' 0 = 0 := by simp [G'_def]

/-- The finite set of overpartition pairs `\pi = (\lambda_1, \lambda_2)` of `n` into distinct
parts where `s(\pi) = s(\lambda_1)` occurs overlined in `\lambda_1`, the non-overlined parts of
`\lambda_1` and the overlined parts of `\lambda_2` are `> s(\pi)`, and the non-overlined parts
of `\lambda_2` lie in `[s(\pi), 2 s(\pi))`. -/
def ASet (n : ℕ) : Finset (DistinctOverpartitionPair n) :=
  (Finset.univ : Finset (DistinctOverpartitionPair n)).filter fun π ↦
    let p₁ := π.1.2.1; let p₂ := π.1.2.2; let s := smallestPart π
    s = overpartitionSmallestPart p₁ ∧ s ∈ p₁.2 ∧
      (∀ a ∈ nonOverlinedParts p₁, s < a) ∧ (∀ a ∈ p₂.2, s < a) ∧
      (∀ a ∈ nonOverlinedParts p₂, s ≤ a ∧ a < 2 * s)

/-- Definitional unfolding of `ASet`. -/
theorem ASet_def (n : ℕ) : ASet n = (Finset.univ : Finset (DistinctOverpartitionPair n)).filter
    fun π ↦ let p₁ := π.1.2.1; let p₂ := π.1.2.2; let s := smallestPart π
      s = overpartitionSmallestPart p₁ ∧ s ∈ p₁.2 ∧ (∀ a ∈ nonOverlinedParts p₁, s < a) ∧
        (∀ a ∈ p₂.2, s < a) ∧ (∀ a ∈ nonOverlinedParts p₂, s ≤ a ∧ a < 2 * s) := rfl

/-- Membership characterization for `ASet n`. -/
@[simp, grind =]
theorem mem_ASet {n : ℕ} {π : DistinctOverpartitionPair n} :
    π ∈ ASet n ↔ smallestPart π = overpartitionSmallestPart π.1.2.1 ∧
      smallestPart π ∈ π.1.2.1.2 ∧ (∀ a ∈ nonOverlinedParts π.1.2.1, smallestPart π < a) ∧
      (∀ a ∈ π.1.2.2.2, smallestPart π < a) ∧
      (∀ a ∈ nonOverlinedParts π.1.2.2, smallestPart π ≤ a ∧ a < 2 * smallestPart π) := by
  rw [ASet_def, Finset.mem_filter]; simp only [Finset.mem_univ, true_and]

/-- `A n` is the cardinality of `ASet n`. -/
def A (n : ℕ) : ℕ := (ASet n).card
/-- `A₀ n` is the count of pairs in `ASet n` with an even number of parts. -/
def A₀ (n : ℕ) : ℕ := ((ASet n).filter fun π ↦ Even (totalParts π)).card
/-- `A₁ n` is the count of pairs in `ASet n` with an odd number of parts. -/
def A₁ (n : ℕ) : ℕ := ((ASet n).filter fun π ↦ Odd (totalParts π)).card
/-- `A' n = A₁ n - A₀ n`. -/
def A' (n : ℕ) : ℤ := (A₁ n : ℤ) - (A₀ n : ℤ)
/-- `A₂ n` is the count of pairs in `ASet n` with an even number of non-overlined parts. -/
def A₂ (n : ℕ) : ℕ := ((ASet n).filter fun π ↦ Even (nonOverlinedPartsCount π)).card
/-- `A₃ n` is the count of pairs in `ASet n` with an odd number of non-overlined parts. -/
def A₃ (n : ℕ) : ℕ := ((ASet n).filter fun π ↦ Odd (nonOverlinedPartsCount π)).card
/-- `A'' n = A₂ n - A₃ n`. -/
def A'' (n : ℕ) : ℤ := (A₂ n : ℤ) - (A₃ n : ℤ)

theorem A_def (n : ℕ) : A n = (ASet n).card := rfl
theorem A₀_def (n : ℕ) : A₀ n = ((ASet n).filter fun π ↦ Even (totalParts π)).card := rfl
theorem A₁_def (n : ℕ) : A₁ n = ((ASet n).filter fun π ↦ Odd (totalParts π)).card := rfl
theorem A'_def (n : ℕ) : A' n = (A₁ n : ℤ) - (A₀ n : ℤ) := rfl
theorem A₂_def (n : ℕ) :
    A₂ n = ((ASet n).filter fun π ↦ Even (nonOverlinedPartsCount π)).card := rfl
theorem A₃_def (n : ℕ) :
    A₃ n = ((ASet n).filter fun π ↦ Odd (nonOverlinedPartsCount π)).card := rfl
theorem A''_def (n : ℕ) : A'' n = (A₂ n : ℤ) - (A₃ n : ℤ) := rfl

@[simp]
theorem ASet_zero : ASet 0 = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun π hπ ↦
    absurd (mem_ASet.mp hπ).2.1 (smallestPart_notMem_zero π)

@[simp] theorem A_zero : A 0 = 0 := by simp [A_def]
@[simp] theorem A₀_zero : A₀ 0 = 0 := by simp [A₀_def]
@[simp] theorem A₁_zero : A₁ 0 = 0 := by simp [A₁_def]
@[simp] theorem A'_zero : A' 0 = 0 := by simp [A'_def]
@[simp] theorem A₂_zero : A₂ 0 = 0 := by simp [A₂_def]
@[simp] theorem A₃_zero : A₃ 0 = 0 := by simp [A₃_def]
@[simp] theorem A''_zero : A'' 0 = 0 := by simp [A''_def]

/-- Literal-prose variant of `ASet n` omitting the strict lower bound `s(\pi) < a` on the
overlined parts of `\lambda_2`. -/
def AProseSet (n : ℕ) : Finset (DistinctOverpartitionPair n) :=
  (Finset.univ : Finset (DistinctOverpartitionPair n)).filter fun π ↦
    let p₁ := π.1.2.1; let p₂ := π.1.2.2; let s := smallestPart π
    s = overpartitionSmallestPart p₁ ∧ s ∈ p₁.2 ∧
      (∀ a ∈ nonOverlinedParts p₁, s < a) ∧
      (∀ a ∈ nonOverlinedParts p₂, s ≤ a ∧ a < 2 * s)

/-- Definitional unfolding of `AProseSet`. -/
theorem AProseSet_def (n : ℕ) :
    AProseSet n = (Finset.univ : Finset (DistinctOverpartitionPair n)).filter fun π ↦
      let p₁ := π.1.2.1; let p₂ := π.1.2.2; let s := smallestPart π
      s = overpartitionSmallestPart p₁ ∧ s ∈ p₁.2 ∧ (∀ a ∈ nonOverlinedParts p₁, s < a) ∧
        (∀ a ∈ nonOverlinedParts p₂, s ≤ a ∧ a < 2 * s) := rfl

/-- Membership characterization for `AProseSet n`. -/
@[simp, grind =]
theorem mem_AProseSet {n : ℕ} {π : DistinctOverpartitionPair n} :
    π ∈ AProseSet n ↔ smallestPart π = overpartitionSmallestPart π.1.2.1 ∧
      smallestPart π ∈ π.1.2.1.2 ∧ (∀ a ∈ nonOverlinedParts π.1.2.1, smallestPart π < a) ∧
      (∀ a ∈ nonOverlinedParts π.1.2.2, smallestPart π ≤ a ∧ a < 2 * smallestPart π) := by
  rw [AProseSet_def, Finset.mem_filter]; simp only [Finset.mem_univ, true_and]

/-- Cardinality of the literal-prose set `AProseSet n`. -/
def AProse (n : ℕ) : ℕ := (AProseSet n).card
/-- Count of pairs in `AProseSet n` with an even number of parts. -/
def AProse₀ (n : ℕ) : ℕ := ((AProseSet n).filter fun π ↦ Even (totalParts π)).card
/-- Count of pairs in `AProseSet n` with an odd number of parts. -/
def AProse₁ (n : ℕ) : ℕ := ((AProseSet n).filter fun π ↦ Odd (totalParts π)).card
/-- Signed difference `AProse₁ n - AProse₀ n` under the literal-prose definition. -/
def AProse' (n : ℕ) : ℤ := (AProse₁ n : ℤ) - (AProse₀ n : ℤ)
/-- Count of pairs in `AProseSet n` with an even number of non-overlined parts. -/
def AProse₂ (n : ℕ) : ℕ := ((AProseSet n).filter fun π ↦ Even (nonOverlinedPartsCount π)).card
/-- Count of pairs in `AProseSet n` with an odd number of non-overlined parts. -/
def AProse₃ (n : ℕ) : ℕ := ((AProseSet n).filter fun π ↦ Odd (nonOverlinedPartsCount π)).card
/-- Signed difference `AProse₂ n - AProse₃ n` under the literal-prose definition. -/
def AProse'' (n : ℕ) : ℤ := (AProse₂ n : ℤ) - (AProse₃ n : ℤ)

theorem AProse_def (n : ℕ) : AProse n = (AProseSet n).card := rfl
theorem AProse₀_def (n : ℕ) :
    AProse₀ n = ((AProseSet n).filter fun π ↦ Even (totalParts π)).card := rfl
theorem AProse₁_def (n : ℕ) :
    AProse₁ n = ((AProseSet n).filter fun π ↦ Odd (totalParts π)).card := rfl
theorem AProse'_def (n : ℕ) : AProse' n = (AProse₁ n : ℤ) - (AProse₀ n : ℤ) := rfl
theorem AProse₂_def (n : ℕ) :
    AProse₂ n = ((AProseSet n).filter fun π ↦ Even (nonOverlinedPartsCount π)).card := rfl
theorem AProse₃_def (n : ℕ) :
    AProse₃ n = ((AProseSet n).filter fun π ↦ Odd (nonOverlinedPartsCount π)).card := rfl
theorem AProse''_def (n : ℕ) : AProse'' n = (AProse₂ n : ℤ) - (AProse₃ n : ℤ) := rfl

@[simp]
theorem AProseSet_zero : AProseSet 0 = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun π hπ ↦
    absurd (mem_AProseSet.mp hπ).2.1 (smallestPart_notMem_zero π)

@[simp] theorem AProse_zero : AProse 0 = 0 := by simp [AProse_def]
@[simp] theorem AProse₀_zero : AProse₀ 0 = 0 := by simp [AProse₀_def]
@[simp] theorem AProse₁_zero : AProse₁ 0 = 0 := by simp [AProse₁_def]
@[simp] theorem AProse'_zero : AProse' 0 = 0 := by simp [AProse'_def]
@[simp] theorem AProse₂_zero : AProse₂ 0 = 0 := by simp [AProse₂_def]
@[simp] theorem AProse₃_zero : AProse₃ 0 = 0 := by simp [AProse₃_def]
@[simp] theorem AProse''_zero : AProse'' 0 = 0 := by simp [AProse''_def]

/-- The finite set of overpartition pairs `\pi = (\lambda_1, \lambda_2)` of `n` into distinct
parts where `s(\pi) = s(\lambda_1)` is overlined, occurs once in `\pi`, and all non-overlined
parts in `\lambda_2` are `\le 2 s(\pi)`. -/
def BSet (n : ℕ) : Finset (DistinctOverpartitionPair n) :=
  (Finset.univ : Finset (DistinctOverpartitionPair n)).filter fun π ↦
    let p₁ := π.1.2.1; let p₂ := π.1.2.2; let s := smallestPart π
    s = overpartitionSmallestPart p₁ ∧ s ∈ p₁.2 ∧
      (p₁.1.parts + p₂.1.parts).count s = 1 ∧ (∀ a ∈ nonOverlinedParts p₂, a ≤ 2 * s)

/-- Definitional unfolding of `BSet`. -/
theorem BSet_def (n : ℕ) : BSet n = (Finset.univ : Finset (DistinctOverpartitionPair n)).filter
    fun π ↦ let p₁ := π.1.2.1; let p₂ := π.1.2.2; let s := smallestPart π
      s = overpartitionSmallestPart p₁ ∧ s ∈ p₁.2 ∧
        (p₁.1.parts + p₂.1.parts).count s = 1 ∧ (∀ a ∈ nonOverlinedParts p₂, a ≤ 2 * s) := rfl

/-- Membership characterization for `BSet n`. -/
@[simp, grind =]
theorem mem_BSet {n : ℕ} {π : DistinctOverpartitionPair n} :
    π ∈ BSet n ↔ smallestPart π = overpartitionSmallestPart π.1.2.1 ∧
      smallestPart π ∈ π.1.2.1.2 ∧
      (π.1.2.1.1.parts + π.1.2.2.1.parts).count (smallestPart π) = 1 ∧
      (∀ a ∈ nonOverlinedParts π.1.2.2, a ≤ 2 * smallestPart π) := by
  rw [BSet_def, Finset.mem_filter]; simp only [Finset.mem_univ, true_and]

/-- `B n` is the cardinality of `BSet n`. -/
def B (n : ℕ) : ℕ := (BSet n).card
/-- `B₀ n` is the count of pairs in `BSet n` with an even number of non-overlined parts. -/
def B₀ (n : ℕ) : ℕ := ((BSet n).filter fun π ↦ Even (nonOverlinedPartsCount π)).card
/-- `B₁ n` is the count of pairs in `BSet n` with an odd number of non-overlined parts. -/
def B₁ (n : ℕ) : ℕ := ((BSet n).filter fun π ↦ Odd (nonOverlinedPartsCount π)).card
/-- `B' n = B₀ n - B₁ n`. -/
def B' (n : ℕ) : ℤ := (B₀ n : ℤ) - (B₁ n : ℤ)

theorem B_def (n : ℕ) : B n = (BSet n).card := rfl
theorem B₀_def (n : ℕ) :
    B₀ n = ((BSet n).filter fun π ↦ Even (nonOverlinedPartsCount π)).card := rfl
theorem B₁_def (n : ℕ) :
    B₁ n = ((BSet n).filter fun π ↦ Odd (nonOverlinedPartsCount π)).card := rfl
theorem B'_def (n : ℕ) : B' n = (B₀ n : ℤ) - (B₁ n : ℤ) := rfl

@[simp]
theorem BSet_zero : BSet 0 = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun π hπ ↦
    absurd (mem_BSet.mp hπ).2.1 (smallestPart_notMem_zero π)

@[simp] theorem B_zero : B 0 = 0 := by simp [B_def]
@[simp] theorem B₀_zero : B₀ 0 = 0 := by simp [B₀_def]
@[simp] theorem B₁_zero : B₁ 0 = 0 := by simp [B₁_def]
@[simp] theorem B'_zero : B' 0 = 0 := by simp [B'_def]

/-- The finite set of overpartition pairs `\pi = (\lambda_1, \lambda_2)` of `n` into distinct
parts where `s(\pi) = s(\lambda_1)` occurs overlined, the overlined parts of `\lambda_2` are
`> s(\pi)`, and the non-overlined parts of `\lambda_2` are `< 2 s(\pi)`. -/
def CSet (n : ℕ) : Finset (DistinctOverpartitionPair n) :=
  (Finset.univ : Finset (DistinctOverpartitionPair n)).filter fun π ↦
    let p₁ := π.1.2.1; let p₂ := π.1.2.2; let s := smallestPart π
    s = overpartitionSmallestPart p₁ ∧ s ∈ p₁.2 ∧
      (∀ a ∈ p₂.2, s < a) ∧ (∀ a ∈ nonOverlinedParts p₂, a < 2 * s)

/-- Definitional unfolding of `CSet`. -/
theorem CSet_def (n : ℕ) : CSet n = (Finset.univ : Finset (DistinctOverpartitionPair n)).filter
    fun π ↦ let p₁ := π.1.2.1; let p₂ := π.1.2.2; let s := smallestPart π
      s = overpartitionSmallestPart p₁ ∧ s ∈ p₁.2 ∧
        (∀ a ∈ p₂.2, s < a) ∧ (∀ a ∈ nonOverlinedParts p₂, a < 2 * s) := rfl

/-- Membership characterization for `CSet n`. -/
@[simp, grind =]
theorem mem_CSet {n : ℕ} {π : DistinctOverpartitionPair n} :
    π ∈ CSet n ↔ smallestPart π = overpartitionSmallestPart π.1.2.1 ∧
      smallestPart π ∈ π.1.2.1.2 ∧ (∀ a ∈ π.1.2.2.2, smallestPart π < a) ∧
      (∀ a ∈ nonOverlinedParts π.1.2.2, a < 2 * smallestPart π) := by
  rw [CSet_def, Finset.mem_filter]; simp only [Finset.mem_univ, true_and]

/-- `C n` is the cardinality of `CSet n`. -/
def C (n : ℕ) : ℕ := (CSet n).card
/-- `C₀ n` is the count of pairs in `CSet n` with an even number of parts. -/
def C₀ (n : ℕ) : ℕ := ((CSet n).filter fun π ↦ Even (totalParts π)).card
/-- `C₁ n` is the count of pairs in `CSet n` with an odd number of parts. -/
def C₁ (n : ℕ) : ℕ := ((CSet n).filter fun π ↦ Odd (totalParts π)).card
/-- `C' n = C₁ n - C₀ n`. -/
def C' (n : ℕ) : ℤ := (C₁ n : ℤ) - (C₀ n : ℤ)

theorem C_def (n : ℕ) : C n = (CSet n).card := rfl
theorem C₀_def (n : ℕ) : C₀ n = ((CSet n).filter fun π ↦ Even (totalParts π)).card := rfl
theorem C₁_def (n : ℕ) : C₁ n = ((CSet n).filter fun π ↦ Odd (totalParts π)).card := rfl
theorem C'_def (n : ℕ) : C' n = (C₁ n : ℤ) - (C₀ n : ℤ) := rfl

@[simp]
theorem CSet_zero : CSet 0 = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun π hπ ↦
    absurd (mem_CSet.mp hπ).2.1 (smallestPart_notMem_zero π)

@[simp] theorem C_zero : C 0 = 0 := by simp [C_def]
@[simp] theorem C₀_zero : C₀ 0 = 0 := by simp [C₀_def]
@[simp] theorem C₁_zero : C₁ 0 = 0 := by simp [C₁_def]
@[simp] theorem C'_zero : C' 0 = 0 := by simp [C'_def]

/-- The finite set of overpartition pairs `\pi = (\lambda_1, \lambda_2)` of `n` into distinct
parts where `s(\pi) = s(\lambda_1) = s(\lambda_2)` occurs overlined in both components, the
non-overlined parts of `\lambda_1` are `> s(\pi)`, and the non-overlined parts of `\lambda_2` lie
in `[s(\pi), 2 s(\pi))`. -/
def DSet (n : ℕ) : Finset (DistinctOverpartitionPair n) :=
  (Finset.univ : Finset (DistinctOverpartitionPair n)).filter fun π ↦
    let p₁ := π.1.2.1; let p₂ := π.1.2.2; let s := smallestPart π
    s = overpartitionSmallestPart p₁ ∧ s = overpartitionSmallestPart p₂ ∧
      s ∈ p₁.2 ∧ s ∈ p₂.2 ∧ (∀ a ∈ nonOverlinedParts p₁, s < a) ∧
      (∀ a ∈ nonOverlinedParts p₂, s ≤ a ∧ a < 2 * s)

/-- Definitional unfolding of `DSet`. -/
theorem DSet_def (n : ℕ) : DSet n = (Finset.univ : Finset (DistinctOverpartitionPair n)).filter
    fun π ↦ let p₁ := π.1.2.1; let p₂ := π.1.2.2; let s := smallestPart π
      s = overpartitionSmallestPart p₁ ∧ s = overpartitionSmallestPart p₂ ∧
        s ∈ p₁.2 ∧ s ∈ p₂.2 ∧ (∀ a ∈ nonOverlinedParts p₁, s < a) ∧
        (∀ a ∈ nonOverlinedParts p₂, s ≤ a ∧ a < 2 * s) := rfl

/-- Membership characterization for `DSet n`. -/
@[simp, grind =]
theorem mem_DSet {n : ℕ} {π : DistinctOverpartitionPair n} :
    π ∈ DSet n ↔ smallestPart π = overpartitionSmallestPart π.1.2.1 ∧
      smallestPart π = overpartitionSmallestPart π.1.2.2 ∧
      smallestPart π ∈ π.1.2.1.2 ∧ smallestPart π ∈ π.1.2.2.2 ∧
      (∀ a ∈ nonOverlinedParts π.1.2.1, smallestPart π < a) ∧
      (∀ a ∈ nonOverlinedParts π.1.2.2, smallestPart π ≤ a ∧ a < 2 * smallestPart π) := by
  rw [DSet_def, Finset.mem_filter]; simp only [Finset.mem_univ, true_and]

/-- `D n` is the cardinality of `DSet n`. -/
def D (n : ℕ) : ℕ := (DSet n).card
/-- `D₀ n` is the count of pairs in `DSet n` with an even number of parts. -/
def D₀ (n : ℕ) : ℕ := ((DSet n).filter fun π ↦ Even (totalParts π)).card
/-- `D₁ n` is the count of pairs in `DSet n` with an odd number of parts. -/
def D₁ (n : ℕ) : ℕ := ((DSet n).filter fun π ↦ Odd (totalParts π)).card
/-- `D' n = D₀ n - D₁ n`. -/
def D' (n : ℕ) : ℤ := (D₀ n : ℤ) - (D₁ n : ℤ)

theorem D_def (n : ℕ) : D n = (DSet n).card := rfl
theorem D₀_def (n : ℕ) : D₀ n = ((DSet n).filter fun π ↦ Even (totalParts π)).card := rfl
theorem D₁_def (n : ℕ) : D₁ n = ((DSet n).filter fun π ↦ Odd (totalParts π)).card := rfl
theorem D'_def (n : ℕ) : D' n = (D₀ n : ℤ) - (D₁ n : ℤ) := rfl

@[simp]
theorem DSet_zero : DSet 0 = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun π hπ ↦
    absurd (mem_DSet.mp hπ).2.2.1 (smallestPart_notMem_zero π)

@[simp] theorem D_zero : D 0 = 0 := by simp [D_def]
@[simp] theorem D₀_zero : D₀ 0 = 0 := by simp [D₀_def]
@[simp] theorem D₁_zero : D₁ 0 = 0 := by simp [D₁_def]
@[simp] theorem D'_zero : D' 0 = 0 := by simp [D'_def]

/-! ### Private Subset-Tuple Specification and Generating-Series Engine -/

theorem sum_negOnePow_filter_even_odd {α : Type*} (s : Finset α) (w : α → ℕ)
    [DecidablePred fun x ↦ Even (w x)] [DecidablePred fun x ↦ Odd (w x)] :
    (∑ x ∈ s, (-1 : ℤ) ^ w x) =
      ((s.filter fun x ↦ Even (w x)).card : ℤ) - ((s.filter fun x ↦ Odd (w x)).card : ℤ) := by
  classical
  have hdisj : Disjoint (s.filter fun x ↦ Even (w x)) (s.filter fun x ↦ Odd (w x)) := by
    rw [Finset.disjoint_filter]
    exact fun x _ he ho ↦ (Nat.not_odd_iff_even.mpr he) ho
  have hunion : s = (s.filter fun x ↦ Even (w x)) ∪ (s.filter fun x ↦ Odd (w x)) := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter]
    rcases Nat.even_or_odd (w x) with h | h <;> tauto
  have h1 : (∑ x ∈ s.filter (fun x ↦ Even (w x)), (-1 : ℤ) ^ w x) =
      ((s.filter fun x ↦ Even (w x)).card : ℤ) := by
    rw [Finset.sum_congr rfl fun x hx ↦ (Finset.mem_filter.mp hx).2.neg_one_pow,
      Finset.sum_const, nsmul_one]
  have h2 : (∑ x ∈ s.filter (fun x ↦ Odd (w x)), (-1 : ℤ) ^ w x) =
      -((s.filter fun x ↦ Odd (w x)).card : ℤ) := by
    rw [Finset.sum_congr rfl fun x hx ↦ (Finset.mem_filter.mp hx).2.neg_one_pow,
      Finset.sum_const, nsmul_eq_mul, mul_neg_one]
  conv_lhs => rw [hunion, Finset.sum_union hdisj]
  rw [h1, h2, sub_eq_add_neg]

theorem sum_negOnePow_succ_filter_even_odd {α : Type*} (s : Finset α) (w : α → ℕ)
    [DecidablePred fun x ↦ Odd (w x + 1)] [DecidablePred fun x ↦ Even (w x + 1)] :
    (∑ x ∈ s, (-1 : ℤ) ^ w x) =
      ((s.filter fun x ↦ Odd (w x + 1)).card : ℤ) -
        ((s.filter fun x ↦ Even (w x + 1)).card : ℤ) := by
  have h1 : (s.filter fun x ↦ Odd (w x + 1)) =
      @Finset.filter α (fun x ↦ Even (w x)) (Classical.decPred _) s := by
    ext x; simp [Nat.odd_add_one]
  have h2 : (s.filter fun x ↦ Even (w x + 1)) =
      @Finset.filter α (fun x ↦ Odd (w x)) (Classical.decPred _) s := by
    ext x; simp [Nat.even_add_one]
  rw [h1, h2]
  exact @sum_negOnePow_filter_even_odd α s w (Classical.decPred _) (Classical.decPred _)

private theorem norm_intCast_le {𝕜 : Type*} [NormedField 𝕜] (z : ℤ) :
    ‖(z : 𝕜)‖ ≤ (z.natAbs : ℝ) := by
  have hnat : ∀ m : ℕ, ‖(m : 𝕜)‖ ≤ (m : ℝ) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ, Nat.cast_succ]
      exact (norm_add_le (m : 𝕜) 1).trans (by simpa using add_le_add_right ih 1)
  rcases Int.natAbs_eq z with h | h
  · conv_lhs => rw [h, Int.cast_natCast]
    exact hnat z.natAbs
  · conv_lhs => rw [h, Int.cast_neg, Int.cast_natCast, norm_neg]
    exact hnat z.natAbs

/-- Specification of a finite or infinite distinct-part `q`-Pochhammer factor starting at `start`
with sign flag `neg` (`true` for `1 - q^k`, `false` for `1 + q^k`). -/
inductive FactorSpec where
  | inf (start : ℕ) (hstart : 1 ≤ start) (neg : Bool)
  | fin (start len : ℕ) (hstart : 1 ≤ start) (neg : Bool)

/-- Sign flag of a `FactorSpec` (`true` for negative sign `-1`, `false` for `+1`). -/
def FactorSpec.neg : FactorSpec → Bool
  | .inf _ _ b => b
  | .fin _ _ _ b => b

@[simp] theorem FactorSpec.neg_inf (a : ℕ) (h : 1 ≤ a) (b : Bool) :
    (FactorSpec.inf a h b).neg = b := rfl
@[simp] theorem FactorSpec.neg_fin (a L : ℕ) (h : 1 ≤ a) (b : Bool) :
    (FactorSpec.fin a L h b).neg = b := rfl

/-- Integer sign `-1` when `b = true` and `1` when `b = false`. -/
def FactorSpec.sign (b : Bool) : ℤ := if b then -1 else 1

@[simp] theorem FactorSpec.sign_true : FactorSpec.sign true = -1 := rfl
@[simp] theorem FactorSpec.sign_false : FactorSpec.sign false = 1 := rfl

/-- Parity weight `(-1)^{|S|}` (when `s.neg = true`) or `1` (when `s.neg = false`) of a finite
part set `S`. -/
def FactorSpec.weight (s : FactorSpec) (S : Finset ℕ) : ℤ :=
  (FactorSpec.sign s.neg) ^ S.card

theorem FactorSpec.weight_def (s : FactorSpec) (S : Finset ℕ) :
    s.weight S = (FactorSpec.sign s.neg) ^ S.card := rfl

/-- Finite family of admissible subsets of `{1, ..., n}` generated by a `FactorSpec`. -/
def FactorSpec.finset (n : ℕ) : FactorSpec → Finset (Finset ℕ)
  | .inf a _ _ => (Finset.Icc a n).powerset
  | .fin a L _ _ => (Finset.Icc a (min (a + L - 1) n)).powerset

@[simp] theorem FactorSpec.finset_inf (n a : ℕ) (h : 1 ≤ a) (b : Bool) :
    (FactorSpec.inf a h b).finset n = (Finset.Icc a n).powerset := rfl
@[simp] theorem FactorSpec.finset_fin (n a L : ℕ) (h : 1 ≤ a) (b : Bool) :
    (FactorSpec.fin a L h b).finset n = (Finset.Icc a (min (a + L - 1) n)).powerset := rfl

/-- Range predicate characterizing finite subsets admissible for a `FactorSpec`. -/
def FactorSpec.memPred : FactorSpec → Finset ℕ → Prop
  | .inf a _ _, S => ∀ x ∈ S, a ≤ x
  | .fin a L _ _, S => ∀ x ∈ S, a ≤ x ∧ x < a + L

@[simp] theorem FactorSpec.memPred_inf (a : ℕ) (h : 1 ≤ a) (b : Bool) (S : Finset ℕ) :
    (FactorSpec.inf a h b).memPred S ↔ ∀ x ∈ S, a ≤ x := Iff.rfl
@[simp] theorem FactorSpec.memPred_fin (a L : ℕ) (h : 1 ≤ a) (b : Bool) (S : Finset ℕ) :
    (FactorSpec.fin a L h b).memPred S ↔ ∀ x ∈ S, a ≤ x ∧ x < a + L := Iff.rfl

theorem mem_factorSpec_finset_iff {n : ℕ} {s : FactorSpec} {S : Finset ℕ} :
    S ∈ s.finset n ↔ s.memPred S ∧ ∀ x ∈ S, x ≤ n := by
  cases s with
  | inf a ha _ =>
    simp only [FactorSpec.finset_inf, FactorSpec.memPred_inf, Finset.mem_powerset,
      Finset.subset_iff, Finset.mem_Icc]
    exact ⟨fun h ↦ ⟨fun x hx ↦ (h hx).1, fun x hx ↦ (h hx).2⟩,
      fun ⟨h1, h2⟩ x hx ↦ ⟨h1 x hx, h2 x hx⟩⟩
  | fin a L ha _ =>
    simp only [FactorSpec.finset_fin, FactorSpec.memPred_fin, Finset.mem_powerset,
      Finset.subset_iff, Finset.mem_Icc, le_min_iff]
    refine ⟨fun h ↦ ⟨fun x hx ↦ ⟨(h hx).1, by have := (h hx).2.1; omega⟩,
      fun x hx ↦ (h hx).2.2⟩, fun ⟨h1, h2⟩ x hx ↦ ⟨(h1 x hx).1, ⟨by
        have := (h1 x hx).2; omega, h2 x hx⟩⟩⟩

theorem mem_factorSpec_finset_of_sum_le {n : ℕ} {s : FactorSpec} {S : Finset ℕ}
    (hsum : S.sum id ≤ n) : S ∈ s.finset n ↔ s.memPred S := by
  rw [mem_factorSpec_finset_iff]
  refine ⟨And.left, fun h ↦ ⟨h, fun x hx ↦ ?_⟩⟩
  exact (Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _) hx).trans hsum

/-- Formal `PowerSeries ℤ` product corresponding to a `FactorSpec`. -/
noncomputable def FactorSpec.toPowerSeries : FactorSpec → PowerSeries ℤ
  | .inf a _ neg => ∏' k : ℕ, (1 + PowerSeries.C (FactorSpec.sign neg) * X ^ (a + k))
  | .fin a L _ neg =>
    ∏ k ∈ Finset.range L, (1 + PowerSeries.C (FactorSpec.sign neg) * X ^ (a + k))

@[simp] theorem FactorSpec.toPowerSeries_inf (a : ℕ) (h : 1 ≤ a) (neg : Bool) :
    (FactorSpec.inf a h neg).toPowerSeries =
      ∏' k : ℕ, (1 + PowerSeries.C (FactorSpec.sign neg) * X ^ (a + k)) := rfl
@[simp] theorem FactorSpec.toPowerSeries_fin (a L : ℕ) (h : 1 ≤ a) (neg : Bool) :
    (FactorSpec.fin a L h neg).toPowerSeries =
      ∏ k ∈ Finset.range L, (1 + PowerSeries.C (FactorSpec.sign neg) * X ^ (a + k)) := rfl

/-- Analytic `q`-Pochhammer evaluation of a `FactorSpec` at `q : 𝕜`. -/
noncomputable def FactorSpec.toAnalytic (𝕜 : Type*) [NormedField 𝕜] (q : 𝕜) :
    FactorSpec → 𝕜
  | .inf a _ neg => qPochhammerInf ((if neg then (1 : 𝕜) else -1) * q ^ a) q
  | .fin a L _ neg => qPochhammer ((if neg then (1 : 𝕜) else -1) * q ^ a) q L

@[simp] theorem FactorSpec.toAnalytic_inf (𝕜 : Type*) [NormedField 𝕜] (q : 𝕜)
    (a : ℕ) (h : 1 ≤ a) (neg : Bool) :
    (FactorSpec.inf a h neg).toAnalytic 𝕜 q =
      qPochhammerInf ((if neg then (1 : 𝕜) else -1) * q ^ a) q := rfl
@[simp] theorem FactorSpec.toAnalytic_fin (𝕜 : Type*) [NormedField 𝕜] (q : 𝕜)
    (a L : ℕ) (h : 1 ≤ a) (neg : Bool) :
    (FactorSpec.fin a L h neg).toAnalytic 𝕜 q =
      qPochhammer ((if neg then (1 : 𝕜) else -1) * q ^ a) q L := rfl

private theorem prod_pow_const_eq_pow_sum {ι M : Type*} [CommMonoid M]
    (s : Finset ι) (c : M) (e : ι → ℕ) :
    (∏ i ∈ s, c ^ e i) = c ^ ∑ i ∈ s, e i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, pow_add, ih]

private theorem coeff_prod_range_one_add_X_pow (a M : ℕ) (ha : 1 ≤ a) (ε : ℤ) (d : ℕ) :
    (∏ k ∈ Finset.range M,
        (1 + PowerSeries.C ε * (X : PowerSeries ℤ) ^ (a + k))).coeff d =
      ∑ S ∈ ((Finset.Icc a (min (a + M - 1) d)).powerset).filter (fun S ↦ S.sum id = d),
        ε ^ S.card := by
  rw [Finset.prod_one_add, map_sum]
  have hterm : ∀ I : Finset ℕ,
      (∏ k ∈ I, (PowerSeries.C ε * (X : PowerSeries ℤ) ^ (a + k))).coeff d =
        if (I.sum fun k ↦ a + k) = d then ε ^ I.card else 0 := fun I ↦ by
    rw [Finset.prod_mul_distrib, Finset.prod_const, ← map_pow,
      prod_pow_const_eq_pow_sum I (X : PowerSeries ℤ) (fun k ↦ a + k),
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    by_cases h : (I.sum fun k ↦ a + k) = d
    · rw [ite_eq_left_of_eq_true (h := eq_true h),
        ite_eq_left_of_eq_true (h := eq_true h.symm), mul_one]
    · rw [ite_eq_right_of_eq_false (h := eq_false h),
        ite_eq_right_of_eq_false (h := eq_false (Ne.symm h)), mul_zero]
  simp_rw [hterm, ← Finset.sum_filter]
  refine Finset.sum_bij' (fun I _ ↦ I.image (a + ·)) (fun S _ ↦ S.image (· - a))
    ?_ ?_ ?_ ?_ ?_
  · intro I hI
    rw [Finset.mem_filter, Finset.mem_powerset] at hI ⊢
    refine ⟨fun x hx ↦ ?_, ?_⟩
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
      have hkM : k < M := Finset.mem_range.mp (hI.1 hk)
      have hkd : a + k ≤ d :=
        (Finset.single_le_sum (f := fun j ↦ a + j) (fun _ _ ↦ Nat.zero_le _) hk).trans hI.2.le
      rw [Finset.mem_Icc]; omega
    · rw [Finset.sum_image (fun _ _ _ _ h ↦ Nat.add_left_cancel h)]
      exact hI.2
  · intro S hS
    rw [Finset.mem_filter, Finset.mem_powerset] at hS ⊢
    refine ⟨fun k hk ↦ ?_, ?_⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk
      have hxI := Finset.mem_Icc.mp (hS.1 hx)
      rw [Finset.mem_range]; omega
    · rw [Finset.sum_image (fun x hx y hy h ↦ by
        have hxI := (Finset.mem_Icc.mp (hS.1 hx)).1
        have hyI := (Finset.mem_Icc.mp (hS.1 hy)).1
        omega)]
      rw [← hS.2]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      exact Nat.add_sub_cancel' (Finset.mem_Icc.mp (hS.1 hx)).1
  · intro I _
    ext k; simp only [Finset.mem_image]
    constructor
    · rintro ⟨x, ⟨y, hy, rfl⟩, h⟩
      rw [Nat.add_sub_cancel_left] at h
      exact h ▸ hy
    · intro hk
      exact ⟨a + k, ⟨k, hk, rfl⟩, Nat.add_sub_cancel_left a k⟩
  · intro S hS
    rw [Finset.mem_filter, Finset.mem_powerset] at hS
    ext x; simp only [Finset.mem_image]
    constructor
    · rintro ⟨k, ⟨y, hy, rfl⟩, rfl⟩
      have hyI := (Finset.mem_Icc.mp (hS.1 hy)).1
      rw [Nat.add_sub_of_le hyI]; exact hy
    · intro hx
      have hxI := (Finset.mem_Icc.mp (hS.1 hx)).1
      exact ⟨x - a, ⟨x, hx, rfl⟩, Nat.add_sub_of_le hxI⟩
  · intro I _
    rw [Finset.card_image_of_injective I (fun _ _ h ↦ Nat.add_left_cancel h)]

theorem coeff_toPowerSeries (s : FactorSpec) (d : ℕ) :
    (s.toPowerSeries).coeff d =
      ∑ S ∈ (s.finset d).filter (fun S ↦ S.sum id = d), s.weight S := by
  cases s with
  | fin a L ha neg =>
    exact coeff_prod_range_one_add_X_pow a L ha (FactorSpec.sign neg) d
  | inf a ha neg =>
    let ε : ℤ := FactorSpec.sign neg
    let g : ℕ → PowerSeries ℤ := fun k ↦ PowerSeries.C ε * (X : PowerSeries ℤ) ^ (a + k)
    have hord_lim : Filter.Tendsto (fun m : ℕ ↦ (g m).order) Filter.atTop (nhds ⊤) := by
      refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun n ↦
        Filter.eventually_atTop.mpr ⟨n, fun m hm ↦ ?_⟩
      have hord : (g m).order = (a + m : ℕ) := by
        dsimp only [g, ε]
        cases neg <;> simp [PowerSeries.order_neg, PowerSeries.order_X_pow]
      rw [hord]
      exact_mod_cast (by omega : n < a + m)
    have hm : Multipliable fun k : ℕ ↦ 1 + g k :=
      PowerSeries.WithPiTopology.multipliable_one_add_of_tendsto_order_atTop_nhds_top ℤ hord_lim
    have htend : Filter.Tendsto (fun N : ℕ ↦ ∏ k ∈ Finset.range N, (1 + g k))
        Filter.atTop (nhds (∏' k : ℕ, (1 + g k))) :=
      hm.hasProd.tendsto_prod_nat
    have hctend : Filter.Tendsto
        (fun N : ℕ ↦ (∏ k ∈ Finset.range N, (1 + g k)).coeff d)
        Filter.atTop (nhds ((∏' k : ℕ, (1 + g k)).coeff d)) :=
      (PowerSeries.WithPiTopology.continuous_coeff ℤ d).continuousAt.tendsto.comp htend
    have hev : Filter.Eventually
        (fun N : ℕ ↦ (∏ k ∈ Finset.range N, (1 + g k)).coeff d =
          (∏ k ∈ Finset.range (d + 1), (1 + g k)).coeff d) Filter.atTop := by
      refine Filter.eventually_atTop.mpr ⟨d + 1, fun N hN ↦ ?_⟩
      rw [coeff_prod_range_one_add_X_pow a N ha ε d,
        coeff_prod_range_one_add_X_pow a (d + 1) ha ε d]
      have hmin1 : min (a + N - 1) d = d := by omega
      have hmin2 : min (a + (d + 1) - 1) d = d := by omega
      rw [hmin1, hmin2]
    have hcoeff_eq : (∏' k : ℕ, (1 + g k)).coeff d =
        (∏ k ∈ Finset.range (d + 1), (1 + g k)).coeff d :=
      tendsto_nhds_unique hctend (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
    change (∏' k : ℕ, (1 + g k)).coeff d =
      ∑ S ∈ ((FactorSpec.inf a ha neg).finset d).filter (fun S ↦ S.sum id = d),
        (FactorSpec.inf a ha neg).weight S
    rw [hcoeff_eq, coeff_prod_range_one_add_X_pow a (d + 1) ha ε d]
    have hmin : min (a + (d + 1) - 1) d = d := by omega
    rw [hmin]
    rfl

/-- Finite set of indexed 2-tuples `(m, (S₀, S₁))` of admissible part sets with weighted sum
`base m + S₀.sum id + S₁.sum id = n`. -/
def TupleFinset2 (base : ℕ → ℕ) (s₀ s₁ : ℕ → FactorSpec) (n : ℕ) :
    Finset (ℕ × (Finset ℕ × Finset ℕ)) :=
  (Finset.range n).biUnion fun m ↦
    let rem := n - base m
    (((s₀ m).finset rem ×ˢ (s₁ m).finset rem).filter
      (fun q ↦ base m + q.1.sum id + q.2.sum id = n)).map
      ⟨fun q ↦ (m, q), fun _ _ h ↦ (Prod.mk.inj h).2⟩

theorem TupleFinset2_def (base : ℕ → ℕ) (s₀ s₁ : ℕ → FactorSpec) (n : ℕ) :
    TupleFinset2 base s₀ s₁ n = (Finset.range n).biUnion fun m ↦
      let rem := n - base m
      (((s₀ m).finset rem ×ˢ (s₁ m).finset rem).filter
        (fun q ↦ base m + q.1.sum id + q.2.sum id = n)).map
        ⟨fun q ↦ (m, q), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := rfl

/-- Finite set of indexed 4-tuples `(m, (S₀, S₁, S₂, S₃))` of admissible part sets with total sum
`n`. -/
def TupleFinset4 (base : ℕ → ℕ) (s : ℕ → Fin 4 → FactorSpec) (n : ℕ) :
    Finset (ℕ × (Finset ℕ × Finset ℕ × Finset ℕ × Finset ℕ)) :=
  (Finset.range n).biUnion fun m ↦
    let rem := n - base m
    (((s m 0).finset rem ×ˢ (s m 1).finset rem ×ˢ
        (s m 2).finset rem ×ˢ (s m 3).finset rem).filter
      (fun q ↦ base m + q.1.sum id + q.2.1.sum id + q.2.2.1.sum id + q.2.2.2.sum id = n)).map
      ⟨fun q ↦ (m, q), fun _ _ h ↦ (Prod.mk.inj h).2⟩

theorem TupleFinset4_def (base : ℕ → ℕ) (s : ℕ → Fin 4 → FactorSpec) (n : ℕ) :
    TupleFinset4 base s n = (Finset.range n).biUnion fun m ↦
      let rem := n - base m
      (((s m 0).finset rem ×ˢ (s m 1).finset rem ×ˢ
          (s m 2).finset rem ×ˢ (s m 3).finset rem).filter
        (fun q ↦ base m + q.1.sum id + q.2.1.sum id + q.2.2.1.sum id + q.2.2.2.sum id = n)).map
        ⟨fun q ↦ (m, q), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := rfl

/-- Trivial length-zero `FactorSpec` admitting only the empty subset `∅` with weight `1`. -/
def emptyFactorSpec : FactorSpec := FactorSpec.fin 1 0 (by omega) false

theorem emptyFactorSpec_toPowerSeries :
    emptyFactorSpec.toPowerSeries = (1 : PowerSeries ℤ) := by
  simp [emptyFactorSpec]

theorem emptyFactorSpec_toAnalytic (𝕜 : Type*) [NormedField 𝕜] (q : 𝕜) :
    emptyFactorSpec.toAnalytic 𝕜 q = 1 := by
  simp [emptyFactorSpec]

theorem emptyFactorSpec_finset (n : ℕ) : emptyFactorSpec.finset n = {∅} := by
  ext S; simp [emptyFactorSpec]

theorem sum_tupleFinset2_eq_sum_tupleFinset4 (base : ℕ → ℕ) (s₀ s₁ : ℕ → FactorSpec)
    (n : ℕ) :
    (∑ t ∈ TupleFinset2 base s₀ s₁ n, (s₀ t.1).weight t.2.1 * (s₁ t.1).weight t.2.2) =
      ∑ t ∈ TupleFinset4 base (fun m i ↦ match i with
          | ⟨0, _⟩ => s₀ m
          | ⟨1, _⟩ => s₁ m
          | ⟨2, _⟩ => emptyFactorSpec
          | ⟨3, _⟩ => emptyFactorSpec) n,
        (s₀ t.1).weight t.2.1 * (s₁ t.1).weight t.2.2.1 *
          emptyFactorSpec.weight t.2.2.2.1 * emptyFactorSpec.weight t.2.2.2.2 := by
  refine Finset.sum_bij (fun t _ ↦ (t.1, (t.2.1, t.2.2, ∅, ∅))) ?_ ?_ ?_ ?_
  · rintro ⟨m, S₀, S₁⟩ ht
    simp only [TupleFinset2_def, TupleFinset4_def, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_map, Finset.mem_filter, Finset.mem_product, emptyFactorSpec_finset,
      Finset.mem_singleton] at ht ⊢
    obtain ⟨m', hm', ⟨q₀, q₁⟩, ⟨hq, hsum⟩, hmk⟩ := ht
    have hmk1 := Prod.mk.inj hmk; obtain rfl := hmk1.1
    have hmk2 := Prod.mk.inj hmk1.2; obtain rfl := hmk2.1; obtain rfl := hmk2.2
    exact ⟨m', hm', (q₀, q₁, ∅, ∅), ⟨⟨hq.1, hq.2, rfl, rfl⟩, by simpa using hsum⟩, rfl⟩
  · rintro ⟨m₁, S₁, T₁⟩ _ ⟨m₂, S₂, T₂⟩ _ h
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, _, _⟩
    rfl
  · rintro ⟨m, S₀, S₁, S₂, S₃⟩ ht
    simp only [TupleFinset2_def, TupleFinset4_def, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_map, Finset.mem_filter, Finset.mem_product, emptyFactorSpec_finset,
      Finset.mem_singleton] at ht ⊢
    obtain ⟨m', hm', ⟨q₀, q₁, q₂, q₃⟩, ⟨⟨hq₀, hq₁, rfl, rfl⟩, hsum⟩, hmk⟩ := ht
    have hmk1 := Prod.mk.inj hmk; obtain rfl := hmk1.1
    have hmk2 := Prod.mk.inj hmk1.2; obtain rfl := hmk2.1
    have hmk3 := Prod.mk.inj hmk2.2; obtain rfl := hmk3.1
    have hmk4 := Prod.mk.inj hmk3.2; obtain rfl := hmk4.1; obtain rfl := hmk4.2
    exact ⟨(m', (q₀, q₁)), ⟨m', hm', (q₀, q₁), ⟨⟨hq₀, hq₁⟩, by simpa using hsum⟩, rfl⟩, rfl⟩
  · rintro ⟨m, S₀, S₁⟩ _
    simp [emptyFactorSpec, FactorSpec.weight_def]


end Papers.arxiv_2412_11508
