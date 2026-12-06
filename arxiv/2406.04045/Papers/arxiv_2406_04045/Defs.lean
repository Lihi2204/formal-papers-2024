module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bela Bajnok, W. Kyle Beatty, "On the
   Diameter of Undirected Cayley Graphs of Finite Abelian Groups", arXiv:2406.04045v1,
   https://arxiv.org/abs/2406.04045, DOI: https://doi.org/10.2140/cnt.2025.14.1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Delannoy
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Undirected Cayley Graph Diameters of Finite Abelian Groups

This module defines the fundamental notions studied by Béla Bajnok and W. Kyle Beatty in
*On the Diameter of Undirected Cayley Graphs of Finite Abelian Groups* (`arXiv:2406.04045v1`),
stated on canonical `Mathlib` (`SimpleGraph.addCayley`, `SimpleGraph.ediam`, `SimpleGraph.diam`,
`ZMod`, `IsAddCyclic`) and `PaperLib` (`Nat.delannoyNumber`) carriers:

1. **$s$-spans and $s$-spanning sets**: For an additive abelian group `G`, a finite subset
   `A : Finset G`, and `s : ℕ`, `signedSpan s A` consists of all signed integer combinations
   `∑ a : A, c a • (a : G)` with `∑ a : A, |c a| ≤ s`. A subset `A` is an *$s$-spanning set*
   (`IsSpanningSet s A`) if `signedSpan s A = Set.univ`, which we prove is equivalent to the
   undirected Cayley graph `SimpleGraph.addCayley (A : Set G)` having extended diameter at most `s`.
2. **Signed coefficient tuples and perfect $s$-spanning sets**: `SignedCoeff s A` packages
   coefficient vectors `c : A → ℤ` with `∑ a, |c a| ≤ s` together with their evaluation map
   `evalSigned`. `IsPerfectSpanningSet s A` asserts that `evalSigned` is bijective (every element
   of `G` has a unique representation as a signed sum of at most `s` elements of `A`).
3. **Two-variable index set and $s$-regular groups**: `indexSet2 s : Finset (ℤ × ℤ)` is the
   diamond `{(λ₁, λ₂) | |λ₁| + |λ₂| ≤ s}`, and `IsSRegular c k s` asserts that
   `ZMod c × ZMod (c * k)` admits an $s$-spanning set of the form `{(1, u), (1, v)}`.
4. **Open conjectures**: `NoncyclicMaxSpanningOrderConjecture`, `PerfectSpanningSetConjecture`,
   and `ZModTwoSpanningConjecture` record the three open conjectures posed in the paper as explicit
   `Prop` predicates.

## Main declarations

* `Papers.arxiv_2406_04045.signedSpan`, `Papers.arxiv_2406_04045.pairSignedSpan`,
  `Papers.arxiv_2406_04045.IsSpanningSet`: $s$-spans and $s$-spanning sets.
* `Papers.arxiv_2406_04045.isSpanningSet_iff_ediam_addCayley_le`,
  `Papers.arxiv_2406_04045.diam_addCayley_le_of_isSpanningSet`: equivalence between
  $s$-spanning sets and Cayley graph diameter bounds.
* `Papers.arxiv_2406_04045.SignedCoeff`, `Papers.arxiv_2406_04045.evalSigned`,
  `Papers.arxiv_2406_04045.IsPerfectSpanningSet`: perfect $s$-spanning sets.
* `Papers.arxiv_2406_04045.indexSet2`, `Papers.arxiv_2406_04045.IsSRegular`: two-variable
  index diamond and $s$-regularity.
* `Papers.arxiv_2406_04045.NoncyclicMaxSpanningOrderConjecture`,
  `Papers.arxiv_2406_04045.PerfectSpanningSetConjecture`,
  `Papers.arxiv_2406_04045.ZModTwoSpanningConjecture`: open conjectures from the source paper.

## Source correspondence

* Section 1 (`main.tex:82-140, 179, 205`): `signedSpan`, `IsSpanningSet`,
  `isSpanningSet_iff_ediam_addCayley_le`, `IsPerfectSpanningSet`, `IsSRegular`.
* Conjecture 1.6 (`main.tex:152-162`): `NoncyclicMaxSpanningOrderConjecture`.
* Conjecture 1.10 (`main.tex:207-215`): `PerfectSpanningSetConjecture`.
* Section 2 (`main.tex:230-233`): `pairSignedSpan`, `indexSet2`.
* Section 3 (`main.tex:336`): `IsSRegular`.
* Conjecture 4.1 (`main.tex:444-454`): `ZModTwoSpanningConjecture`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_04045

open Finset SimpleGraph

/-! ### Signed Spans and $s$-Spanning Sets -/

section SignedSpan

variable {G : Type*} [AddCommGroup G]

/-- The $s$-span of a finite subset `A : Finset G`, consisting of all signed integer combinations
`∑ a : A, c a • (a : G)` whose `ℓ¹` coefficient norm `∑ a : A, |c a|` is at most `s`. -/
@[expose, nolint defsWithUnderscore]
def signedSpan (s : ℕ) (A : Finset G) : Set G :=
  { g : G | ∃ c : A → ℤ, (∑ a : A, |c a|) ≤ (s : ℤ) ∧ (∑ a : A, c a • (a : G)) = g }

/-- Unfolding lemma for membership in `signedSpan`. -/
@[simp, grind =]
theorem mem_signedSpan_iff {s : ℕ} {A : Finset G} {g : G} :
    g ∈ signedSpan s A ↔
      ∃ c : A → ℤ, (∑ a : A, |c a|) ≤ (s : ℤ) ∧ (∑ a : A, c a • (a : G)) = g :=
  Iff.rfl

/-- The explicit two-generator $s$-span `⟨{a₁, a₂}⟩_s` for `a₁, a₂ : G`. -/
@[expose, nolint defsWithUnderscore]
def pairSignedSpan (s : ℕ) (a₁ a₂ : G) : Set G :=
  { g : G | ∃ l₁ l₂ : ℤ, |l₁| + |l₂| ≤ (s : ℤ) ∧ l₁ • a₁ + l₂ • a₂ = g }

/-- Unfolding lemma for membership in `pairSignedSpan`. -/
@[simp, grind =]
theorem mem_pairSignedSpan_iff {s : ℕ} {a₁ a₂ g : G} :
    g ∈ pairSignedSpan s a₁ a₂ ↔ ∃ l₁ l₂ : ℤ, |l₁| + |l₂| ≤ (s : ℤ) ∧ l₁ • a₁ + l₂ • a₂ = g :=
  Iff.rfl

/-- `signedSpan s` is monotone in `s`. -/
theorem signedSpan_mono_nat {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) (A : Finset G) :
    signedSpan s₁ A ⊆ signedSpan s₂ A := by
  rintro g ⟨c, hc, rfl⟩
  exact ⟨c, hc.trans (Int.ofNat_le.mpr hs), rfl⟩

/-- `0` belongs to `signedSpan s A` for every `s` and `A`. -/
theorem zero_mem_signedSpan (s : ℕ) (A : Finset G) : (0 : G) ∈ signedSpan s A := by
  refine ⟨fun _ ↦ 0, ?_, ?_⟩ <;> simp

/-- `signedSpan s A` is closed under negation. -/
theorem neg_mem_signedSpan {s : ℕ} {A : Finset G} {g : G} (hg : g ∈ signedSpan s A) :
    -g ∈ signedSpan s A := by
  rcases hg with ⟨c, hc, rfl⟩
  refine ⟨fun a ↦ -c a, ?_, ?_⟩
  · simpa [abs_neg] using hc
  · simp [Finset.sum_neg_distrib]

/-- Translating `signedSpan s A` by an element of `A` lands inside `signedSpan (s + 1) A`. -/
theorem add_mem_signedSpan_succ {s : ℕ} {A : Finset G} {a g : G} (ha : a ∈ A)
    (hg : g ∈ signedSpan s A) : g + a ∈ signedSpan (s + 1) A := by
  classical
  rcases hg with ⟨c, hc, rfl⟩
  let a₀ : A := ⟨a, ha⟩
  refine ⟨Function.update c a₀ (c a₀ + 1), ?_, ?_⟩
  · have hsum :
        (∑ x : A, |Function.update c a₀ (c a₀ + 1) x|) + |c a₀| =
          (∑ x : A, |c x|) + |c a₀ + 1| := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ a₀)]
      have hrest :
          ∑ x ∈ Finset.univ.erase a₀, |Function.update c a₀ (c a₀ + 1) x| =
            ∑ x ∈ Finset.univ.erase a₀, |c x| := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
      simp only [Function.update_self, hrest]
      ring
    have habs : |c a₀ + 1| ≤ |c a₀| + 1 := abs_add_le (c a₀) 1
    push_cast
    linarith
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ a₀)]
    have hrest :
        ∑ x ∈ Finset.univ.erase a₀, Function.update c a₀ (c a₀ + 1) x • (x : G) =
          ∑ x ∈ Finset.univ.erase a₀, c x • (x : G) := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
    simp only [Function.update_self, hrest, add_zsmul, one_zsmul, a₀]
    abel

/-- Translating `signedSpan s A` by `-a` for `a ∈ A` lands inside `signedSpan (s + 1) A`. -/
theorem sub_mem_signedSpan_succ {s : ℕ} {A : Finset G} {a g : G} (ha : a ∈ A)
    (hg : g ∈ signedSpan s A) : g - a ∈ signedSpan (s + 1) A := by
  have hneg := add_mem_signedSpan_succ ha (neg_mem_signedSpan hg)
  simpa [sub_eq_add_neg, add_comm] using neg_mem_signedSpan hneg

/-- For any two elements `a₁, a₂ : G`, `pairSignedSpan s a₁ a₂` coincides with
`signedSpan s {a₁, a₂}` (even when `a₁ = a₂`). -/
theorem pairSignedSpan_eq_signedSpan [DecidableEq G] (s : ℕ) (a₁ a₂ : G) :
    pairSignedSpan s a₁ a₂ = signedSpan s ({a₁, a₂} : Finset G) := by
  ext g
  simp only [mem_pairSignedSpan_iff, mem_signedSpan_iff]
  by_cases h12 : a₁ = a₂
  · subst h12
    have hpair : ({a₁, a₁} : Finset G) = {a₁} := Finset.pair_eq_singleton a₁
    rw [hpair]
    constructor
    · rintro ⟨l₁, l₂, hl, rfl⟩
      refine ⟨fun _ ↦ l₁ + l₂, ?_, ?_⟩
      · simp only [Finset.univ_unique, Finset.sum_singleton]
        exact (abs_add_le l₁ l₂).trans hl
      · simp [add_zsmul]
    · rintro ⟨c, hc, rfl⟩
      let x₀ : ({a₁} : Finset G) := default
      refine ⟨c x₀, 0, ?_, ?_⟩
      · simpa [x₀] using hc
      · simp [x₀]
  · constructor
    · rintro ⟨l₁, l₂, hl, rfl⟩
      let x₁ : ({a₁, a₂} : Finset G) := ⟨a₁, by simp⟩
      let x₂ : ({a₁, a₂} : Finset G) := ⟨a₂, by simp⟩
      have hx12 : x₁ ≠ x₂ := fun h ↦ h12 (congrArg Subtype.val h)
      have huniv : (Finset.univ : Finset ({a₁, a₂} : Finset G)) = {x₁, x₂} := by
        ext ⟨y, hy⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl <;> simp [x₁, x₂]
      let c : ({a₁, a₂} : Finset G) → ℤ := fun x ↦ if x = x₁ then l₁ else l₂
      refine ⟨c, ?_, ?_⟩
      · rw [huniv, Finset.sum_pair hx12]
        simpa [c, hx12.symm] using hl
      · rw [huniv, Finset.sum_pair hx12]
        simp [c, hx12.symm, x₁, x₂]
    · rintro ⟨c, hc, rfl⟩
      let x₁ : ({a₁, a₂} : Finset G) := ⟨a₁, by simp⟩
      let x₂ : ({a₁, a₂} : Finset G) := ⟨a₂, by simp⟩
      have hx12 : x₁ ≠ x₂ := fun h ↦ h12 (congrArg Subtype.val h)
      have huniv : (Finset.univ : Finset ({a₁, a₂} : Finset G)) = {x₁, x₂} := by
        ext ⟨y, hy⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl <;> simp [x₁, x₂]
      refine ⟨c x₁, c x₂, ?_, ?_⟩
      · rw [huniv, Finset.sum_pair hx12] at hc
        exact hc
      · rw [huniv, Finset.sum_pair hx12]

/-- A finite subset `A : Finset G` is an *$s$-spanning set* of `G` if every element of `G`
lies in `signedSpan s A`. -/
@[expose, nolint defsWithUnderscore]
def IsSpanningSet (s : ℕ) (A : Finset G) : Prop :=
  ∀ g : G, g ∈ signedSpan s A

/-- Unfolding lemma for `IsSpanningSet`. -/
theorem isSpanningSet_def (s : ℕ) (A : Finset G) :
    IsSpanningSet s A ↔ ∀ g : G, g ∈ signedSpan s A :=
  Iff.rfl

/-- Characterization of `IsSpanningSet` for a two-element set `{a₁, a₂}`. -/
theorem isSpanningSet_pair_iff [DecidableEq G] {s : ℕ} {a₁ a₂ : G} :
    IsSpanningSet s ({a₁, a₂} : Finset G) ↔
      ∀ g : G, ∃ l₁ l₂ : ℤ, |l₁| + |l₂| ≤ (s : ℤ) ∧ l₁ • a₁ + l₂ • a₂ = g := by
  simp only [IsSpanningSet, ← pairSignedSpan_eq_signedSpan, mem_pairSignedSpan_iff]

/-- Negating the second generator preserves the $s$-spanning property of a pair. -/
theorem isSpanningSet_pair_neg_right_iff [DecidableEq G] {s : ℕ} {a₁ a₂ : G} :
    IsSpanningSet s ({a₁, -a₂} : Finset G) ↔ IsSpanningSet s ({a₁, a₂} : Finset G) := by
  simp only [isSpanningSet_pair_iff]
  constructor <;> intro h g
  · rcases h g with ⟨l₁, l₂, hl, rfl⟩
    exact ⟨l₁, -l₂, by simpa [abs_neg] using hl, by simp⟩
  · rcases h g with ⟨l₁, l₂, hl, rfl⟩
    exact ⟨l₁, -l₂, by simpa [abs_neg] using hl, by simp⟩

/-- Transporting an $s$-spanning set along an additive group equivalence. -/
theorem isSpanningSet_map_addEquiv {H : Type*} [AddCommGroup H] (e : G ≃+ H) {s : ℕ}
    {A : Finset G} (hA : IsSpanningSet s A) : IsSpanningSet s (A.map e.toEmbedding) := by
  intro y
  rcases hA (e.symm y) with ⟨c, hc, hsum⟩
  let f : A → A.map e.toEmbedding := fun a ↦ ⟨e a, Finset.mem_map_of_mem _ a.2⟩
  have hf : Function.Bijective f := by
    refine ⟨fun a b h ↦ Subtype.ext (e.injective (congrArg Subtype.val h)), ?_⟩
    rintro ⟨z, hz⟩
    rcases Finset.mem_map.mp hz with ⟨a, ha, rfl⟩
    exact ⟨⟨a, ha⟩, rfl⟩
  let equivA : A ≃ A.map e.toEmbedding := Equiv.ofBijective f hf
  refine ⟨fun b ↦ c (equivA.symm b), ?_, ?_⟩
  · have hcomp : ∑ b : A.map e.toEmbedding, |c (equivA.symm b)| = ∑ a : A, |c a| :=
      Equiv.sum_comp equivA.symm (fun a : A ↦ |c a|)
    rw [hcomp]
    exact hc
  · have hcomp :
        ∑ b : A.map e.toEmbedding, c (equivA.symm b) • (b : H) =
          ∑ a : A, c a • e (a : G) := by
      rw [← Equiv.sum_comp equivA.symm (fun a : A ↦ c a • e (a : G))]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hb : (b : H) = e (equivA.symm b : G) := by
        have := equivA.apply_symm_apply b
        exact congrArg Subtype.val this.symm
      rw [hb]
    rw [hcomp]
    have hmap : ∑ a : A, c a • e (a : G) = e (∑ a : A, c a • (a : G)) := by
      simp [map_sum, map_zsmul]
    rw [hmap, hsum, AddEquiv.apply_symm_apply]

/-! ### Bridge to `SimpleGraph.addCayley` and Diameter -/

private lemma exists_walk_of_mem_signedSpan {s : ℕ} {A : Finset G} {g : G}
    (hg : g ∈ signedSpan s A) :
    ∃ p : (addCayley (A : Set G)).Walk 0 g, p.length ≤ s := by
  rcases hg with ⟨c, hc, rfl⟩
  have hbound : (∑ a : A, (c a).natAbs) ≤ s := by
    have hcast : ((∑ a : A, (c a).natAbs : ℕ) : ℤ) ≤ (s : ℤ) := by
      simpa [Nat.cast_sum] using hc
    exact Int.ofNat_le.mp hcast
  suffices hmain :
      ∀ (k : ℕ) (c : A → ℤ), (∑ a : A, (c a).natAbs) ≤ k →
        ∃ p : (addCayley (A : Set G)).Walk 0 (∑ a : A, c a • (a : G)), p.length ≤ k from
    hmain s c hbound
  intro k
  induction k with
  | zero =>
    intro c hk
    have hc0 : ∀ a : A, c a = 0 := by
      intro a
      have ha : (c a).natAbs ≤ 0 :=
        (Finset.single_le_sum (fun x _ ↦ Nat.zero_le (c x).natAbs) (Finset.mem_univ a)).trans hk
      exact Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero ha)
    have hsum0 : (∑ a : A, c a • (a : G)) = 0 := by simp [hc0]
    rw [hsum0]
    exact ⟨Walk.nil, le_rfl⟩
  | succ k ih =>
    intro c hk
    by_cases hall : ∀ a : A, c a = 0
    · have hsum0 : (∑ a : A, c a • (a : G)) = 0 := by simp [hall]
      rw [hsum0]
      exact ⟨Walk.nil, Nat.zero_le _⟩
    · push Not at hall
      rcases hall with ⟨a₀, ha₀⟩
      classical
      by_cases hpos : 0 < c a₀
      · let c' : A → ℤ := Function.update c a₀ (c a₀ - 1)
        have hsum_nat : (∑ a : A, (c' a).natAbs) + 1 = ∑ a : A, (c a).natAbs := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ a₀)]
          have hrest :
              ∑ x ∈ Finset.univ.erase a₀, (c' x).natAbs =
                ∑ x ∈ Finset.univ.erase a₀, (c x).natAbs := by
            refine Finset.sum_congr rfl fun x hx ↦ ?_
            simp [c', Finset.ne_of_mem_erase hx]
          simp only [c', Function.update_self, hrest]
          omega
        rcases ih c' (by omega) with ⟨p, hp⟩
        let y : G := ∑ a : A, c' a • (a : G)
        let z : G := ∑ a : A, c a • (a : G)
        have hzy : z = y + (a₀ : G) := by
          change (∑ a : A, c a • (a : G)) = (∑ a : A, c' a • (a : G)) + (a₀ : G)
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ a₀)]
          have hrest :
              ∑ x ∈ Finset.univ.erase a₀, c' x • (x : G) =
                ∑ x ∈ Finset.univ.erase a₀, c x • (x : G) := by
            refine Finset.sum_congr rfl fun x hx ↦ ?_
            simp [c', Finset.ne_of_mem_erase hx]
          simp only [c', Function.update_self, hrest, sub_zsmul, one_zsmul]
          abel
        by_cases ha0_zero : (a₀ : G) = 0
        · have hyz : y = z := by rw [hzy, ha0_zero, add_zero]
          refine ⟨p.copy rfl hyz, ?_⟩
          rw [Walk.length_copy]
          exact hp.trans (Nat.le_succ k)
        · have hadj : (addCayley (A : Set G)).Adj y z := by
            rw [addCayley_adj]
            refine ⟨fun h ↦ ha0_zero (by
              have h' : y = y + (a₀ : G) := by rw [← hzy]; exact h
              simpa using h'.symm), Or.inl ?_⟩
            rw [hzy]
            simp
          refine ⟨p.concat hadj, ?_⟩
          rw [Walk.length_concat]
          omega
      · have hneg : c a₀ < 0 := lt_of_le_of_ne (le_of_not_gt hpos) ha₀
        let c' : A → ℤ := Function.update c a₀ (c a₀ + 1)
        have hsum_nat : (∑ a : A, (c' a).natAbs) + 1 = ∑ a : A, (c a).natAbs := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ a₀)]
          have hrest :
              ∑ x ∈ Finset.univ.erase a₀, (c' x).natAbs =
                ∑ x ∈ Finset.univ.erase a₀, (c x).natAbs := by
            refine Finset.sum_congr rfl fun x hx ↦ ?_
            simp [c', Finset.ne_of_mem_erase hx]
          simp only [c', Function.update_self, hrest]
          omega
        rcases ih c' (by omega) with ⟨p, hp⟩
        let y : G := ∑ a : A, c' a • (a : G)
        let z : G := ∑ a : A, c a • (a : G)
        have hyz : y = z + (a₀ : G) := by
          change (∑ a : A, c' a • (a : G)) = (∑ a : A, c a • (a : G)) + (a₀ : G)
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ a₀)]
          have hrest :
              ∑ x ∈ Finset.univ.erase a₀, c' x • (x : G) =
                ∑ x ∈ Finset.univ.erase a₀, c x • (x : G) := by
            refine Finset.sum_congr rfl fun x hx ↦ ?_
            simp [c', Finset.ne_of_mem_erase hx]
          simp only [c', Function.update_self, hrest, add_zsmul, one_zsmul]
          abel
        by_cases ha0_zero : (a₀ : G) = 0
        · have hzy : y = z := by rw [hyz, ha0_zero, add_zero]
          refine ⟨p.copy rfl hzy, ?_⟩
          rw [Walk.length_copy]
          exact hp.trans (Nat.le_succ k)
        · have hadj : (addCayley (A : Set G)).Adj y z := by
            rw [addCayley_adj]
            refine ⟨fun h ↦ ha0_zero (by
              have h' : z = z + (a₀ : G) := by rw [← hyz]; exact h.symm
              simpa using h'.symm), Or.inr ?_⟩
            rw [hyz]
            simp
          refine ⟨p.concat hadj, ?_⟩
          rw [Walk.length_concat]
          omega

private lemma mem_signedSpan_of_walk {A : Finset G} {u v : G}
    (p : (addCayley (A : Set G)).Walk u v) : v - u ∈ signedSpan p.length A := by
  induction p with
  | nil =>
    simpa using zero_mem_signedSpan 0 A
  | @cons x y z hadj q ih =>
    rw [addCayley_adj] at hadj
    rcases hadj with ⟨_, hxy | hyx⟩
    · have hsub : z - x = (z - y) + (-x + y) := by abel
      rw [Walk.length_cons, hsub]
      exact add_mem_signedSpan_succ hxy ih
    · have hsub : z - x = (z - y) - (-y + x) := by abel
      rw [Walk.length_cons, hsub]
      exact sub_mem_signedSpan_succ hyx ih

/-- `A : Finset G` is an $s$-spanning set of `G` if and only if the undirected Cayley graph
`SimpleGraph.addCayley (A : Set G)` has extended diameter at most `s`. -/
theorem isSpanningSet_iff_ediam_addCayley_le {s : ℕ} {A : Finset G} :
    IsSpanningSet s A ↔ (addCayley (A : Set G)).ediam ≤ s := by
  constructor
  · intro hA
    refine ediam_le_of_edist_le fun u v ↦ ?_
    rcases exists_walk_of_mem_signedSpan (hA (v - u)) with ⟨p, hp⟩
    let addLeftHom : (addCayley (A : Set G)) →g (addCayley (A : Set G)) :=
      ⟨(u + ·), fun hadj ↦ by simpa [addCayley_adj] using hadj⟩
    let p' : (addCayley (A : Set G)).Walk u v :=
      (p.map addLeftHom).copy (add_zero u) (add_sub_cancel u v)
    have hlen : p'.length ≤ s := by simpa [p'] using hp
    exact p'.edist_le.trans (Nat.cast_le.mpr hlen)
  · intro hdiam g
    rw [ediam_le_iff] at hdiam
    have hed : (addCayley (A : Set G)).edist 0 g ≤ s := hdiam 0 g
    have hne : (addCayley (A : Set G)).edist 0 g ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top s) hed
    have hreach : (addCayley (A : Set G)).Reachable 0 g := edist_ne_top_iff_reachable.mp hne
    obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
    have hdist_le : (addCayley (A : Set G)).dist 0 g ≤ s :=
      ENat.toNat_le_of_le_natCast hed
    have hmem := mem_signedSpan_of_walk p
    rw [sub_zero, hp] at hmem
    exact signedSpan_mono_nat hdist_le A hmem

/-- If `A` is an $s$-spanning set of `G`, then `(SimpleGraph.addCayley (A : Set G)).diam ≤ s`. -/
theorem diam_addCayley_le_of_isSpanningSet {s : ℕ} {A : Finset G} (hA : IsSpanningSet s A) :
    (addCayley (A : Set G)).diam ≤ s := by
  have hed : (addCayley (A : Set G)).ediam ≤ s := isSpanningSet_iff_ediam_addCayley_le.mp hA
  rw [diam]
  exact ENat.toNat_le_of_le_natCast hed

end SignedSpan

/-! ### Perfect $s$-Spanning Sets, Index Set $I(s)$, and $s$-Regular Groups -/

section PerfectAndRegular

variable {G : Type*} [AddCommGroup G]

/-- Coefficient vectors `c : A → ℤ` with `ℓ¹` norm `∑ a : A, |c a| ≤ s`. -/
@[expose, nolint defsWithUnderscore]
def SignedCoeff (s : ℕ) (A : Finset G) : Type _ :=
  { c : A → ℤ // (∑ a : A, |c a|) ≤ (s : ℤ) }

/-- Evaluation map sending a signed coefficient vector `c : SignedCoeff s A` to
`∑ a : A, c a • (a : G)`. -/
@[expose, nolint defsWithUnderscore]
def evalSigned {s : ℕ} {A : Finset G} (c : SignedCoeff s A) : G :=
  ∑ a : A, c.1 a • (a : G)

/-- A finite subset `A : Finset G` is a *perfect $s$-spanning set* of `G` if every element of `G`
arises in a unique way as a signed sum of at most `s` elements of `A`. -/
@[expose, nolint defsWithUnderscore]
def IsPerfectSpanningSet (s : ℕ) (A : Finset G) : Prop :=
  Function.Bijective (evalSigned (s := s) (A := A))

/-- Unfolding lemma for `IsPerfectSpanningSet`. -/
theorem isPerfectSpanningSet_def (s : ℕ) (A : Finset G) :
    IsPerfectSpanningSet s A ↔ Function.Bijective (evalSigned (s := s) (A := A)) :=
  Iff.rfl

/-- Every perfect $s$-spanning set is an $s$-spanning set. -/
theorem IsPerfectSpanningSet.isSpanningSet {s : ℕ} {A : Finset G}
    (hA : IsPerfectSpanningSet s A) : IsSpanningSet s A := by
  intro g
  rcases hA.2 g with ⟨c, rfl⟩
  exact ⟨c.1, c.2, rfl⟩

/-- The two-variable integer diamond `I(s) = {(λ₁, λ₂) ∈ ℤ² | |λ₁| + |λ₂| ≤ s}`. -/
@[expose, nolint defsWithUnderscore]
def indexSet2 (s : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(s : ℤ)) s ×ˢ Finset.Icc (-(s : ℤ)) s).filter
    (fun p ↦ |p.1| + |p.2| ≤ (s : ℤ))

/-- Membership characterization for `indexSet2 s`. -/
@[simp, grind =]
theorem mem_indexSet2_iff {s : ℕ} {p : ℤ × ℤ} :
    p ∈ indexSet2 s ↔ |p.1| + |p.2| ≤ (s : ℤ) := by
  simp only [indexSet2, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨⟨?_, ?_⟩, h⟩⟩
  · have h1 : |p.1| ≤ (s : ℤ) := by linarith [abs_nonneg p.2]
    exact abs_le.mp h1
  · have h2 : |p.2| ≤ (s : ℤ) := by linarith [abs_nonneg p.1]
    exact abs_le.mp h2

/-- The group `ZMod c × ZMod (c * k)` is *$s$-regular* if it has an $s$-spanning set of the form
`{(1, u), (1, v)}` for some `u, v : ZMod (c * k)`. -/
@[expose, nolint defsWithUnderscore]
def IsSRegular (c k s : ℕ) : Prop :=
  ∃ u v : ZMod (c * k), IsSpanningSet s ({((1 : ZMod c), u), ((1 : ZMod c), v)} : Finset _)

/-- Unfolding lemma for `IsSRegular`. -/
theorem isSRegular_def (c k s : ℕ) :
    IsSRegular c k s ↔
      ∃ u v : ZMod (c * k), IsSpanningSet s ({((1 : ZMod c), u), ((1 : ZMod c), v)} : Finset _) :=
  Iff.rfl

/-- For `c ≥ 2` and `k ≥ 1`, any `s`-regular witness `{(1, u), (1, v)}` must satisfy `u ≠ v`. -/
theorem IsSRegular.exists_ne {c k s : ℕ} (hc : 2 ≤ c) (hk : 1 ≤ k) (h : IsSRegular c k s) :
    ∃ u v : ZMod (c * k), u ≠ v ∧
      IsSpanningSet s ({((1 : ZMod c), u), ((1 : ZMod c), v)} : Finset _) := by
  rcases h with ⟨u, v, huv⟩
  refine ⟨u, v, ?_, huv⟩
  rintro rfl
  have hc_pos : 0 < c := by omega
  have hck : 0 < c * k := Nat.mul_pos hc_pos hk
  have : NeZero c := ⟨Nat.ne_of_gt hc_pos⟩
  have : NeZero (c * k) := ⟨Nat.ne_of_gt hck⟩
  have hcard : Fintype.card (ZMod c × ZMod (c * k)) = c * (c * k) := by
    simp
  have hle : Fintype.card (ZMod c × ZMod (c * k)) ≤ c * k := by
    let f : ZMod (c * k) → ZMod c × ZMod (c * k) :=
      fun t ↦ ((t.val : ZMod c), t * u)
    have hsurj : Function.Surjective f := by
      intro g
      rw [isSpanningSet_pair_iff] at huv
      rcases huv g with ⟨l₁, l₂, _, rfl⟩
      have hl : (l₁ + l₂) • ((1 : ZMod c), u) = l₁ • ((1 : ZMod c), u) + l₂ • ((1 : ZMod c), u) :=
        add_zsmul _ _ _
      rw [← hl]
      let m : ZMod (c * k) := ((l₁ + l₂ : ℤ) : ZMod (c * k))
      refine ⟨m, ?_⟩
      ext
      · dsimp [f]
        simp only [zsmul_eq_mul, mul_one]
        have hdiv : (c : ℤ) ∣ ((c * k : ℕ) : ℤ) := Int.ofNat_dvd.mpr (dvd_mul_right c k)
        have hm : ((m.val : ℤ) : ZMod (c * k)) = (l₁ + l₂ : ℤ) := by simp [m]
        have hcast : ((m.val : ℤ) : ZMod c) = ((l₁ + l₂ : ℤ) : ZMod c) :=
          (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr
            (dvd_trans hdiv ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hm))
        exact_mod_cast hcast
      · dsimp [f]
        simp only [zsmul_eq_mul]
        rfl
    simpa using Fintype.card_le_of_surjective f hsurj
  nlinarith

end PerfectAndRegular

/-! ### Open Conjectures Posed in the Paper -/

section OpenConjectures

/-- **Conjecture 1.6** (`main.tex:152-162`, `arXiv:2406.04045v1`):
For every integer `s ≥ 3`, the maximum order of a noncyclic finite abelian group admitting an
`s`-spanning 2-subset is `2 * s ^ 2` when `2 * s + 1` is prime, and
`2 * s ^ 2 + 2 * s - (p ^ 2 - 1) / 2` when `2 * s + 1` is composite with smallest prime
divisor `p`. -/
@[expose, nolint defsWithUnderscore]
def NoncyclicMaxSpanningOrderConjecture : Prop :=
  ∀ s : ℕ, 3 ≤ s →
    let M : ℕ :=
      if Nat.Prime (2 * s + 1) then 2 * s ^ 2
      else 2 * s ^ 2 + 2 * s - ((2 * s + 1).minFac ^ 2 - 1) / 2
    (∀ (G : Type) [AddCommGroup G] [Fintype G],
      ¬ IsAddCyclic G → (∃ A : Finset G, A.card = 2 ∧ IsSpanningSet s A) → Fintype.card G ≤ M) ∧
    (∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G),
      ¬ IsAddCyclic G ∧ Fintype.card G = M ∧ ∃ A : Finset G, A.card = 2 ∧ IsSpanningSet s A)

/-- **Conjecture 1.10** (`main.tex:207-215`, `arXiv:2406.04045v1`):
Every perfect `s`-spanning `m`-subset `A` of a finite abelian group `G` (`m, s ≥ 1`) falls into
one of three families:
1. `m = 1`, `G` is cyclic of order `2 * s + 1`, and `A = {a}` generates `G`;
2. `s = 1` and `G` is the disjoint union of `{0}`, `A`, and `-A`; or
3. `m = 2`, `G` is cyclic of order `2 * s ^ 2 + 2 * s + 1`, and `A = d • {s, s + 1}` for some
   `d` coprime to `2 * s ^ 2 + 2 * s + 1`. -/
@[expose, nolint defsWithUnderscore]
def PerfectSpanningSetConjecture : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] (s : ℕ) (A : Finset G),
    1 ≤ s → 1 ≤ A.card → IsPerfectSpanningSet s A →
      (A.card = 1 ∧ IsAddCyclic G ∧ Fintype.card G = 2 * s + 1) ∨
      (s = 1 ∧ (0 : G) ∉ A ∧ ∀ a ∈ A, ∀ b ∈ A, a + b ≠ 0) ∨
      (A.card = 2 ∧ IsAddCyclic G ∧ Fintype.card G = 2 * s ^ 2 + 2 * s + 1 ∧
        ∃ (e : G ≃+ ZMod (2 * s ^ 2 + 2 * s + 1)) (d : ℤ),
          Int.gcd d (2 * s ^ 2 + 2 * s + 1) = 1 ∧
          A.map e.toEmbedding =
            insert ((d : ZMod (2 * s ^ 2 + 2 * s + 1)) * (s : ZMod (2 * s ^ 2 + 2 * s + 1)))
              {((d : ZMod (2 * s ^ 2 + 2 * s + 1)) *
                ((s + 1 : ℕ) : ZMod (2 * s ^ 2 + 2 * s + 1)))})

/-- **Conjecture 4.1** (`main.tex:444-454`, `arXiv:2406.04045v1`):
For positive integers `k` and `s`, the group `ZMod 2 × ZMod (2 * k)` possesses an `s`-spanning
2-subset if and only if:
- `s` is odd and `k ≤ (s ^ 2 - 1) / 2`;
- `s` is even and `k ≤ (s ^ 2 - s) / 2`;
- `s % 4 = 0`, `Even k`, and `(s ^ 2 - s) / 2 < k ∧ k ≤ s ^ 2 / 2`; or
- `s % 4 = 2`, `k % 4 = 2`, and `(s ^ 2 - s) / 2 < k ∧ k ≤ s ^ 2 / 2`. -/
@[expose, nolint defsWithUnderscore]
def ZModTwoSpanningConjecture : Prop :=
  ∀ k s : ℕ, 1 ≤ k → 1 ≤ s →
    ((∃ A : Finset (ZMod 2 × ZMod (2 * k)), A.card = 2 ∧ IsSpanningSet s A) ↔
      (Odd s ∧ k ≤ (s ^ 2 - 1) / 2) ∨
      (Even s ∧ k ≤ (s ^ 2 - s) / 2) ∨
      (s % 4 = 0 ∧ Even k ∧ (s ^ 2 - s) / 2 < k ∧ k ≤ s ^ 2 / 2) ∨
      (s % 4 = 2 ∧ k % 4 = 2 ∧ (s ^ 2 - s) / 2 < k ∧ k ≤ s ^ 2 / 2))

end OpenConjectures

end Papers.arxiv_2406_04045
