module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sylwia Antoniuk and Christian Reiher,
"Sets and partitions minimising small differences", arXiv:2410.23868 (v1),
https://arxiv.org/abs/2410.23868. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original authors is implied. See Papers/arxiv_2410_23868/README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Lattice.Nat

/-!
# Discrete Small-Difference Partitions and Path Powers

For a finite set of integers $A \subseteq \mathbb{Z}$ and a distance threshold $m \in \mathbb{N}$,
let $\Psi_m(A)$ denote the number of pairs $(x, y) \in A^2$ satisfying $x < y \le x + m$. Given
$k, m, n \in \mathbb{N}$, let $f(k, m, n)$ denote the minimum of
$\Psi_m(A_1) + \dots + \Psi_m(A_{k+1})$ over all $(k + 1)$-part partitions
$\{1, \dots, n\} = A_1 \sqcup \dots \sqcup A_{k+1}$.

This module formalizes the discrete small-difference functional $\Psi_m(A)$, the minimum
partition count $f(k, m, n)$, and its graph-theoretic reformulation via monochromatic edges of
the $m$-th path power $P_n^m$.

## Main declarations

* `closePairCount`: small-difference pair count $\Psi_m(A)$ of a finite set
  $A \subseteq \mathbb{Z}$, together with monotonicity, translation invariance
  (`closePairCount_map_addLeft`, `closePairCount_image_add`), and interval upper bound
  `closePairCount_Icc_le`.
* `IsIntIntervalPartition`, `colorPartition`, `minClosePairs`:
  $(k + 1)$-partitions of $\{1, \dots, n\}$, the partition induced by a $(k + 1)$-colouring, and
  the minimum small-difference count $f(k, m, n)$, together with partition attainment
  `exists_isIntIntervalPartition_eq_minClosePairs` and `sInf` characterization
  `minClosePairs_eq_sInf`.
* `pathPowerGraph`, `monochromaticEdges`, `card_monochromaticEdges_pathPowerGraph`,
  `minClosePairs_eq_inf_monochromaticEdges`, `minClosePairs_eq_sInf_monochromaticEdges`: the
  $m$-th path power $P_n^m$ on $\{1, \dots, n\}$ and the equality between
  $\sum_i \Psi_m(\phi^{-1}(i))$ and the monochromatic edge count of $P_n^m$.

## Source correspondence

Reference: Sylwia Antoniuk and Christian Reiher, *Sets and partitions minimising small differences*,
`arXiv:2410.23868` (`main.tex`, `\label{sec:conc}`).

* `main.tex:1308–1313` ($\Psi_m(A)$ and $f(k, m, n)$) — `closePairCount`,
  `IsIntIntervalPartition`, `minClosePairs`, `minClosePairs_eq_sInf`.
* `main.tex:1314–1322` ($P_n^m$ and monochromatic edges) — `pathPowerGraph`,
  `monochromaticEdges`, `card_monochromaticEdges_pathPowerGraph`,
  `minClosePairs_eq_inf_monochromaticEdges`, `minClosePairs_eq_sInf_monochromaticEdges`.
-/

@[expose] public section

namespace Papers.arxiv_2410_23868

open Finset SimpleGraph Function

/-! ### 1. Small-difference pair count $\Psi_m(A)$ -/

/-- For $m \in \mathbb{N}$ and a finite set of integers $A \subseteq \mathbb{Z}$,
`closePairCount m A` ($\Psi_m(A)$) is the number of ordered pairs $(x, y) \in A \times A$
satisfying $x < y \le x + m$. -/
def closePairCount (m : ℕ) (A : Finset ℤ) : ℕ :=
  ((A ×ˢ A).filter fun p ↦ p.1 < p.2 ∧ p.2 ≤ p.1 + (m : ℤ)).card

/-- Definitional expansion of `closePairCount`. -/
theorem closePairCount_def (m : ℕ) (A : Finset ℤ) :
    closePairCount m A = ((A ×ˢ A).filter fun p ↦ p.1 < p.2 ∧ p.2 ≤ p.1 + (m : ℤ)).card :=
  rfl

@[simp, grind =]
theorem closePairCount_empty (m : ℕ) : closePairCount m (∅ : Finset ℤ) = 0 := by
  simp [closePairCount]

@[simp, grind =]
theorem closePairCount_zero (A : Finset ℤ) : closePairCount 0 A = 0 := by
  rw [closePairCount, card_eq_zero, filter_eq_empty_iff]
  intro p _ ⟨h1, h2⟩
  omega

@[simp, grind =]
theorem closePairCount_singleton (m : ℕ) (a : ℤ) : closePairCount m ({a} : Finset ℤ) = 0 := by
  rw [closePairCount, card_eq_zero, filter_eq_empty_iff]
  intro p hp ⟨h1, _⟩
  simp only [singleton_product_singleton, mem_singleton] at hp
  subst hp
  exact lt_irrefl a h1

/-- Monotonicity of `closePairCount` in the distance parameter $m$. -/
theorem closePairCount_mono_left {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (A : Finset ℤ) :
    closePairCount m₁ A ≤ closePairCount m₂ A := by
  apply card_le_card
  intro p hp
  rcases mem_filter.mp hp with ⟨hpA, h1, h2⟩
  have hm' : (m₁ : ℤ) ≤ (m₂ : ℤ) := Nat.cast_le.mpr hm
  exact mem_filter.mpr ⟨hpA, h1, by omega⟩

/-- Monotonicity of `closePairCount` with respect to set inclusion $A \subseteq B$. -/
theorem closePairCount_mono_right (m : ℕ) {A B : Finset ℤ} (hAB : A ⊆ B) :
    closePairCount m A ≤ closePairCount m B :=
  card_le_card (filter_subset_filter _ (product_subset_product hAB hAB))

/-- Translation invariance of `closePairCount` under left addition by $c \in \mathbb{Z}$ via
`addLeftEmbedding`. -/
@[simp, grind =]
theorem closePairCount_map_addLeft (m : ℕ) (c : ℤ) (A : Finset ℤ) :
    closePairCount m (A.map (addLeftEmbedding c)) = closePairCount m A := by
  rw [closePairCount, closePairCount]
  refine card_bij (fun p _ ↦ (p.1 - c, p.2 - c)) ?_ ?_ ?_
  · intro ⟨x, y⟩ hp
    simp only [mem_filter, mem_product, mem_map, addLeftEmbedding_apply] at hp ⊢
    rcases hp with ⟨⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩, hlt, hle⟩
    refine ⟨⟨?_, ?_⟩, by omega, by omega⟩
    · convert ha using 1; omega
    · convert hb using 1; omega
  · intro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ h
    simp only [Prod.mk.injEq] at h
    ext <;> omega
  · intro ⟨a, b⟩ hab
    simp only [mem_filter, mem_product] at hab
    refine ⟨(c + a, c + b), ?_, by ext <;> dsimp <;> omega⟩
    simp only [mem_filter, mem_product, mem_map, addLeftEmbedding_apply]
    exact ⟨⟨⟨a, hab.1.1, rfl⟩, ⟨b, hab.1.2, rfl⟩⟩, by omega, by omega⟩

/-- Translation invariance of `closePairCount` under `Finset.image (· + c)`. -/
@[grind =]
theorem closePairCount_image_add (m : ℕ) (A : Finset ℤ) (c : ℤ) :
    closePairCount m (A.image (· + c)) = closePairCount m A := by
  have heq : A.image (· + c) = A.map (addLeftEmbedding c) := by
    ext z
    simp only [mem_image, mem_map, addLeftEmbedding_apply]
    exact ⟨fun ⟨a, ha, hz⟩ ↦ ⟨a, ha, by omega⟩, fun ⟨a, ha, hz⟩ ↦ ⟨a, ha, by omega⟩⟩
  rw [heq, closePairCount_map_addLeft]

/-- Every finite set $A \subseteq \mathbb{Z}$ satisfies $\Psi_m(A) \le m |A|$, since each $x \in A$
forms at most $m$ close pairs $(x, y)$ with $x < y \le x + m$. -/
theorem closePairCount_le_mul_card (m : ℕ) (A : Finset ℤ) :
    closePairCount m A ≤ m * A.card := by
  rw [closePairCount]
  calc ((A ×ˢ A).filter fun p ↦ p.1 < p.2 ∧ p.2 ≤ p.1 + (m : ℤ)).card
      ≤ (Finset.range m ×ˢ A).card := by
        refine card_le_card_of_injOn (fun p ↦ ((p.2 - p.1 - 1).toNat, p.1)) ?_ ?_
        · intro ⟨x, y⟩ hp
          simp only [mem_coe, mem_filter, mem_product, mem_range] at hp ⊢
          exact ⟨by omega, hp.1.1⟩
        · intro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ heq
          simp only [mem_coe, mem_filter, mem_product] at hp₁ hp₂
          simp only [Prod.mk.injEq] at heq
          rcases heq with ⟨hd, rfl⟩
          ext1
          · rfl
          · dsimp at hd ⊢; omega
    _ = m * A.card := by rw [card_product, card_range]

/-- The discrete interval $\{1, \dots, n\}$ contains at most $m n$ close pairs of difference at most
$m$. -/
theorem closePairCount_Icc_le (m n : ℕ) :
    closePairCount m (Finset.Icc (1 : ℤ) (n : ℤ)) ≤ m * n := by
  have hcard : (Finset.Icc (1 : ℤ) (n : ℤ)).card = n := by
    rw [Int.card_Icc]
    omega
  simpa only [hcard] using closePairCount_le_mul_card m (Finset.Icc (1 : ℤ) (n : ℤ))

/-- Decomposition of `closePairCount` across two finite sets $A, B \subseteq \mathbb{Z}$ with every
element of $A$ strictly below every element of $B$. -/
theorem closePairCount_union_of_lt {m : ℕ} {A B : Finset ℤ}
    (hlt : ∀ x ∈ A, ∀ y ∈ B, x < y) :
    closePairCount m (A ∪ B) =
      closePairCount m A + closePairCount m B +
        ((A ×ˢ B).filter fun p ↦ p.2 ≤ p.1 + (m : ℤ)).card := by
  have hdisj : Disjoint A B := disjoint_left.mpr fun x hxA hxB ↦ lt_irrefl x (hlt x hxA x hxB)
  let P : ℤ × ℤ → Prop := fun p ↦ p.1 < p.2 ∧ p.2 ≤ p.1 + (m : ℤ)
  have hsplit : ((A ∪ B) ×ˢ (A ∪ B)).filter P =
      ((A ×ˢ A).filter P ∪ (B ×ˢ B).filter P) ∪ (A ×ˢ B).filter P := by
    ext ⟨x, y⟩
    simp only [mem_filter, mem_product, mem_union, P]
    constructor
    · rintro ⟨⟨hxA | hxB, hyA | hyB⟩, hxy, hle⟩
      · exact Or.inl (Or.inl ⟨⟨hxA, hyA⟩, hxy, hle⟩)
      · exact Or.inr ⟨⟨hxA, hyB⟩, hxy, hle⟩
      · exact absurd hxy (not_lt_of_gt (hlt y hyA x hxB))
      · exact Or.inl (Or.inr ⟨⟨hxB, hyB⟩, hxy, hle⟩)
    · rintro ((⟨⟨hx, hy⟩, h⟩ | ⟨⟨hx, hy⟩, h⟩) | ⟨⟨hx, hy⟩, h⟩)
      · exact ⟨⟨Or.inl hx, Or.inl hy⟩, h⟩
      · exact ⟨⟨Or.inr hx, Or.inr hy⟩, h⟩
      · exact ⟨⟨Or.inl hx, Or.inr hy⟩, h⟩
  have hd1 : Disjoint ((A ×ˢ A).filter P) ((B ×ˢ B).filter P) :=
    disjoint_left.mpr fun ⟨x, _⟩ h1 h2 ↦
      disjoint_left.mp hdisj (mem_product.mp (mem_filter.mp h1).1).1
        (mem_product.mp (mem_filter.mp h2).1).1
  have hd2 : Disjoint (((A ×ˢ A).filter P) ∪ ((B ×ˢ B).filter P)) ((A ×ˢ B).filter P) := by
    refine disjoint_left.mpr fun ⟨x, y⟩ h1 h2 ↦ ?_
    have hyB : y ∈ B := (mem_product.mp (mem_filter.mp h2).1).2
    have hxA : x ∈ A := (mem_product.mp (mem_filter.mp h2).1).1
    rcases mem_union.mp h1 with hAA | hBB
    · exact disjoint_left.mp hdisj (mem_product.mp (mem_filter.mp hAA).1).2 hyB
    · exact disjoint_left.mp hdisj hxA (mem_product.mp (mem_filter.mp hBB).1).1
  have hAB_eq : (A ×ˢ B).filter P = (A ×ˢ B).filter fun p ↦ p.2 ≤ p.1 + (m : ℤ) := by
    ext ⟨x, y⟩
    simp only [mem_filter, mem_product, P]
    exact ⟨fun ⟨hAB, _, hle⟩ ↦ ⟨hAB, hle⟩, fun ⟨hAB, hle⟩ ↦ ⟨hAB, hlt x hAB.1 y hAB.2, hle⟩⟩
  rw [closePairCount, hsplit, card_union_of_disjoint hd2, card_union_of_disjoint hd1, hAB_eq]
  rfl

/-! ### 2. Interval partitions, minimum close-pair count $f(k, m, n)$, and path power $P_n^m$ -/

/-- A $(k + 1)$-tuple $A : \mathrm{Fin}(k + 1) \to \mathrm{Finset}\,\mathbb{Z}$ is a partition of
the discrete interval $\{1, \dots, n\}$ if its parts are pairwise disjoint and their union equals
`Finset.Icc (1 : ℤ) (n : ℤ)`. Empty parts are permitted, matching $(k + 1)$-colourings of
$\{1, \dots, n\}$. -/
def IsIntIntervalPartition (n k : ℕ) (A : Fin (k + 1) → Finset ℤ) : Prop :=
  Pairwise (Disjoint on A) ∧ Finset.univ.biUnion A = Finset.Icc (1 : ℤ) (n : ℤ)

/-- Definitional expansion of `IsIntIntervalPartition`. -/
theorem isIntIntervalPartition_def (n k : ℕ) (A : Fin (k + 1) → Finset ℤ) :
    IsIntIntervalPartition n k A =
      (Pairwise (Disjoint on A) ∧ Finset.univ.biUnion A = Finset.Icc (1 : ℤ) (n : ℤ)) :=
  rfl

@[simp, grind =]
theorem isIntIntervalPartition_iff {n k : ℕ} {A : Fin (k + 1) → Finset ℤ} :
    IsIntIntervalPartition n k A ↔
      Pairwise (Disjoint on A) ∧ Finset.univ.biUnion A = Finset.Icc (1 : ℤ) (n : ℤ) := Iff.rfl

/-- Every part of an `IsIntIntervalPartition n k A` is contained in $\{1, \dots, n\}$. -/
theorem IsIntIntervalPartition.subset_Icc {n k : ℕ} {A : Fin (k + 1) → Finset ℤ}
    (hA : IsIntIntervalPartition n k A) (i : Fin (k + 1)) :
    A i ⊆ Finset.Icc (1 : ℤ) (n : ℤ) := by
  rw [← hA.2]
  exact subset_biUnion_of_mem A (mem_univ i)

/-- The $(k + 1)$-part partition of $\{1, \dots, n\}$ induced by a colouring
$\varphi : \{1, \dots, n\} \to \mathrm{Fin}(k + 1)$, with $i$-th colour class
$\varphi^{-1}(i) \subseteq \{1, \dots, n\}$. -/
def colorPartition (n : ℕ) {k : ℕ} (φ : Finset.Icc (1 : ℤ) (n : ℤ) → Fin (k + 1))
    (i : Fin (k + 1)) : Finset ℤ :=
  (Finset.univ.filter fun x : Finset.Icc (1 : ℤ) (n : ℤ) ↦ φ x = i).map
    ⟨Subtype.val, Subtype.val_injective⟩

/-- Definitional expansion of `colorPartition`. -/
theorem colorPartition_def (n : ℕ) {k : ℕ} (φ : Finset.Icc (1 : ℤ) (n : ℤ) → Fin (k + 1))
    (i : Fin (k + 1)) :
    colorPartition n φ i =
      (Finset.univ.filter fun x : Finset.Icc (1 : ℤ) (n : ℤ) ↦ φ x = i).map
        ⟨Subtype.val, Subtype.val_injective⟩ :=
  rfl

@[simp, grind =]
theorem mem_colorPartition {n k : ℕ} {φ : Finset.Icc (1 : ℤ) (n : ℤ) → Fin (k + 1)}
    {i : Fin (k + 1)} {z : ℤ} :
    z ∈ colorPartition n φ i ↔ ∃ hz : z ∈ Finset.Icc (1 : ℤ) (n : ℤ), φ ⟨z, hz⟩ = i := by
  simp only [colorPartition, mem_map, mem_filter, mem_univ, true_and, Embedding.coeFn_mk]
  exact ⟨fun ⟨⟨x, hx⟩, hφ, hval⟩ ↦ hval ▸ ⟨hx, hφ⟩, fun ⟨hz, hφ⟩ ↦ ⟨⟨z, hz⟩, hφ, rfl⟩⟩

/-- Membership of a coerced interval element in `colorPartition`. -/
@[grind =]
theorem coe_mem_colorPartition {n k : ℕ} (φ : Finset.Icc (1 : ℤ) (n : ℤ) → Fin (k + 1))
    (x : Finset.Icc (1 : ℤ) (n : ℤ)) (i : Fin (k + 1)) :
    (x : ℤ) ∈ colorPartition n φ i ↔ φ x = i := by
  simp [x.2]

/-- Every vertex colouring $\varphi : \{1, \dots, n\} \to \mathrm{Fin}(k + 1)$ induces a partition
`colorPartition n φ` of $\{1, \dots, n\}$. -/
theorem isIntIntervalPartition_colorPartition (n : ℕ) {k : ℕ}
    (φ : Finset.Icc (1 : ℤ) (n : ℤ) → Fin (k + 1)) :
    IsIntIntervalPartition n k (colorPartition n φ) := by
  refine ⟨fun i j hij ↦ disjoint_left.mpr fun z hzi hzj ↦ ?_, ?_⟩
  · obtain ⟨hz, hi⟩ := mem_colorPartition.mp hzi
    obtain ⟨_, hj⟩ := mem_colorPartition.mp hzj
    exact hij (hi.symm.trans hj)
  · ext z
    simp only [mem_biUnion, mem_univ, true_and, mem_colorPartition]
    exact ⟨fun ⟨_, hz, _⟩ ↦ hz, fun hz ↦ ⟨φ ⟨z, hz⟩, hz, rfl⟩⟩

/-- Every partition `IsIntIntervalPartition n k A` of $\{1, \dots, n\}$ into $k + 1$ parts arises as
`colorPartition n φ` for some colouring $\varphi : \{1, \dots, n\} \to \mathrm{Fin}(k + 1)$. -/
theorem exists_colorPartition_eq {n k : ℕ} {A : Fin (k + 1) → Finset ℤ}
    (hA : IsIntIntervalPartition n k A) :
    ∃ φ : Finset.Icc (1 : ℤ) (n : ℤ) → Fin (k + 1), colorPartition n φ = A := by
  classical
  have hex : ∀ x : Finset.Icc (1 : ℤ) (n : ℤ), ∃ i : Fin (k + 1), (x : ℤ) ∈ A i := by
    intro x
    have hx : (x : ℤ) ∈ Finset.univ.biUnion A := hA.2.symm ▸ x.2
    simpa only [mem_biUnion, mem_univ, true_and] using hx
  refine ⟨fun x ↦ (hex x).choose, ?_⟩
  ext i z
  rw [mem_colorPartition]
  constructor
  · rintro ⟨hz, rfl⟩
    exact (hex ⟨z, hz⟩).choose_spec
  · intro hzA
    have hz : z ∈ Finset.Icc (1 : ℤ) (n : ℤ) := hA.subset_Icc i hzA
    refine ⟨hz, ?_⟩
    by_contra hne
    exact disjoint_left.mp (hA.1 hne) (hex ⟨z, hz⟩).choose_spec hzA

/-- For $k, m, n \in \mathbb{N}$, `minClosePairs k m n` ($f(k, m, n)$) is the minimum of
$\sum_{i=1}^{k+1} \Psi_m(A_i)$ over all $(k + 1)$-colourings (equivalently, $(k + 1)$-partitions)
of $\{1, \dots, n\}$. -/
def minClosePairs (k m n : ℕ) : ℕ :=
  Finset.univ.inf' Finset.univ_nonempty
    fun φ : Finset.Icc (1 : ℤ) (n : ℤ) → Fin (k + 1) ↦
      ∑ i : Fin (k + 1), closePairCount m (colorPartition n φ i)

/-- Definitional expansion of `minClosePairs`. -/
theorem minClosePairs_def (k m n : ℕ) :
    minClosePairs k m n =
      Finset.univ.inf' Finset.univ_nonempty
        fun φ : Finset.Icc (1 : ℤ) (n : ℤ) → Fin (k + 1) ↦
          ∑ i : Fin (k + 1), closePairCount m (colorPartition n φ i) :=
  rfl

@[simp, grind =]
theorem minClosePairs_zero_dist (k n : ℕ) : minClosePairs k 0 n = 0 := by
  simp [minClosePairs]

@[simp, grind =]
theorem minClosePairs_zero_len (k m : ℕ) : minClosePairs k m 0 = 0 := by
  have hempty : ∀ (φ : Finset.Icc (1 : ℤ) (0 : ℤ) → Fin (k + 1)) (i : Fin (k + 1)),
      colorPartition 0 φ i = ∅ := by
    intro φ i
    ext z
    simp only [mem_colorPartition, mem_Icc, notMem_empty, iff_false, not_exists]
    intro hz
    omega
  simp [minClosePairs, hempty]

/-- Every $(k + 1)$-colouring of $\{1, \dots, n\}$ has total close-pair count at least
`minClosePairs k m n`. -/
theorem minClosePairs_le_colorPartition (k m n : ℕ)
    (φ : Finset.Icc (1 : ℤ) (n : ℤ) → Fin (k + 1)) :
    minClosePairs k m n ≤ ∑ i : Fin (k + 1), closePairCount m (colorPartition n φ i) :=
  inf'_le _ (mem_univ φ)

/-- Existence of an optimal $(k + 1)$-colouring of $\{1, \dots, n\}$ achieving
`minClosePairs k m n`. -/
theorem exists_colorPartition_eq_minClosePairs (k m n : ℕ) :
    ∃ φ : Finset.Icc (1 : ℤ) (n : ℤ) → Fin (k + 1),
      (∑ i : Fin (k + 1), closePairCount m (colorPartition n φ i)) = minClosePairs k m n := by
  obtain ⟨φ, -, hφ⟩ := exists_mem_eq_inf' univ_nonempty
    fun φ : Finset.Icc (1 : ℤ) (n : ℤ) → Fin (k + 1) ↦
      ∑ i : Fin (k + 1), closePairCount m (colorPartition n φ i)
  exact ⟨φ, hφ.symm⟩

/-- Every $(k + 1)$-partition `A` of $\{1, \dots, n\}$ satisfies
$f(k, m, n) \le \sum_{i=1}^{k+1} \Psi_m(A_i)$. -/
theorem minClosePairs_le_of_isIntIntervalPartition {k m n : ℕ} {A : Fin (k + 1) → Finset ℤ}
    (hA : IsIntIntervalPartition n k A) :
    minClosePairs k m n ≤ ∑ i : Fin (k + 1), closePairCount m (A i) := by
  obtain ⟨φ, rfl⟩ := exists_colorPartition_eq hA
  exact minClosePairs_le_colorPartition k m n φ

/-- Existence of an optimal $(k + 1)$-partition of $\{1, \dots, n\}$ attaining $f(k, m, n)$. -/
theorem exists_isIntIntervalPartition_eq_minClosePairs (k m n : ℕ) :
    ∃ A : Fin (k + 1) → Finset ℤ,
      IsIntIntervalPartition n k A ∧
        (∑ i : Fin (k + 1), closePairCount m (A i)) = minClosePairs k m n := by
  obtain ⟨φ, hφ⟩ := exists_colorPartition_eq_minClosePairs k m n
  exact ⟨colorPartition n φ, isIntIntervalPartition_colorPartition n φ, hφ⟩

/-- Characterization of `minClosePairs k m n` as the `sInf` of $\sum_{i=1}^{k+1} \Psi_m(A_i)$ over
all $(k + 1)$-partitions of $\{1, \dots, n\}$. -/
theorem minClosePairs_eq_sInf (k m n : ℕ) :
    minClosePairs k m n =
      sInf {s : ℕ | ∃ A : Fin (k + 1) → Finset ℤ,
        IsIntIntervalPartition n k A ∧ (∑ i : Fin (k + 1), closePairCount m (A i)) = s} := by
  obtain ⟨A₀, hA₀, hsum₀⟩ := exists_isIntIntervalPartition_eq_minClosePairs k m n
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨minClosePairs k m n, A₀, hA₀, hsum₀⟩ ?_
    rintro s ⟨A, hA, rfl⟩
    exact minClosePairs_le_of_isIntIntervalPartition hA
  · exact Nat.sInf_le ⟨A₀, hA₀, hsum₀⟩

/-- Trivial monochromatic upper bound $f(k, m, n) \le m n$. -/
theorem minClosePairs_le_mul (k m n : ℕ) : minClosePairs k m n ≤ m * n := by
  let φ : Finset.Icc (1 : ℤ) (n : ℤ) → Fin (k + 1) := fun _ ↦ 0
  have h0 : colorPartition n φ 0 = Finset.Icc (1 : ℤ) (n : ℤ) := by
    ext z
    simp [φ]
  have hne : ∀ i : Fin (k + 1), i ≠ 0 → colorPartition n φ i = ∅ := by
    intro i hi
    ext z
    simp [φ, hi.symm]
  calc minClosePairs k m n
      ≤ ∑ i : Fin (k + 1), closePairCount m (colorPartition n φ i) :=
        minClosePairs_le_colorPartition k m n φ
    _ = closePairCount m (colorPartition n φ 0) := by
        rw [Fintype.sum_eq_single 0]
        intro i hi
        simp [hne i hi]
    _ = closePairCount m (Finset.Icc (1 : ℤ) (n : ℤ)) := by rw [h0]
    _ ≤ m * n := closePairCount_Icc_le m n

/-- The $m$-th power $P_n^m$ of the path on vertex set $\{1, \dots, n\}$, in which two distinct
vertices $u, v \in \{1, \dots, n\}$ are adjacent if and only if $|u - v| \le m$. -/
def pathPowerGraph (m n : ℕ) : SimpleGraph (Finset.Icc (1 : ℤ) (n : ℤ)) where
  Adj u v := (u : ℤ) ≠ (v : ℤ) ∧ |(u : ℤ) - (v : ℤ)| ≤ (m : ℤ)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, (abs_sub_comm _ _).trans_le h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of adjacency in `pathPowerGraph`. -/
@[simp, grind =]
theorem pathPowerGraph_adj (m n : ℕ) (u v : Finset.Icc (1 : ℤ) (n : ℤ)) :
    (pathPowerGraph m n).Adj u v ↔ (u : ℤ) ≠ (v : ℤ) ∧ |(u : ℤ) - (v : ℤ)| ≤ (m : ℤ) := Iff.rfl

/-- Decidable adjacency on the finite path power graph $P_n^m$. -/
instance instDecidableRelPathPowerGraphAdj (m n : ℕ) :
    DecidableRel (pathPowerGraph m n).Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u : ℤ) ≠ (v : ℤ) ∧ |(u : ℤ) - (v : ℤ)| ≤ (m : ℤ)))

/-- The finite set of monochromatic edges of a graph `G` under a vertex colouring `φ : V → C`,
consisting of all edges in `G.edgeFinset` whose endpoints receive the same colour under `φ`. -/
def monochromaticEdges {V C : Type*} (G : SimpleGraph V) [Fintype G.edgeSet] [DecidableEq C]
    (φ : V → C) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e ↦ (e.map φ).IsDiag

/-- Definitional expansion of `monochromaticEdges`. -/
theorem monochromaticEdges_def {V C : Type*} (G : SimpleGraph V) [Fintype G.edgeSet]
    [DecidableEq C] (φ : V → C) :
    monochromaticEdges G φ = G.edgeFinset.filter fun e ↦ (e.map φ).IsDiag :=
  rfl

@[simp, grind =]
theorem mem_monochromaticEdges {V C : Type*} (G : SimpleGraph V) [Fintype G.edgeSet]
    [DecidableEq C] {φ : V → C} {e : Sym2 V} :
    e ∈ monochromaticEdges G φ ↔ e ∈ G.edgeSet ∧ (e.map φ).IsDiag := by
  simp [monochromaticEdges]

/-- Unordered pair membership in `monochromaticEdges`. -/
@[grind =]
theorem mk_mem_monochromaticEdges {V C : Type*} (G : SimpleGraph V) [Fintype G.edgeSet]
    [DecidableEq C] {φ : V → C} {u v : V} :
    s(u, v) ∈ monochromaticEdges G φ ↔ G.Adj u v ∧ φ u = φ v := by
  simp [monochromaticEdges]

/-- Under any $(k + 1)$-colouring $\varphi$ of $V(P_n^m) = \{1, \dots, n\}$, the number of
monochromatic edges of $P_n^m$ equals $\sum_{i=1}^{k+1} \Psi_m(\varphi^{-1}(i))$. -/
theorem card_monochromaticEdges_pathPowerGraph (m n : ℕ) {k : ℕ}
    (φ : Finset.Icc (1 : ℤ) (n : ℤ) → Fin (k + 1)) :
    (monochromaticEdges (pathPowerGraph m n) φ).card =
      ∑ i : Fin (k + 1), closePairCount m (colorPartition n φ i) := by
  let E : Fin (k + 1) → Finset (Sym2 (Finset.Icc (1 : ℤ) (n : ℤ))) := fun i ↦
    (pathPowerGraph m n).edgeFinset.filter fun e ↦ e.map φ = Sym2.diag i
  have hpart : monochromaticEdges (pathPowerGraph m n) φ = Finset.univ.biUnion E := by
    ext e
    simp only [monochromaticEdges, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and,
      E]
    refine ⟨fun ⟨he, hd⟩ ↦ ⟨(e.map φ).diagElem hd, he, ((e.map φ).diag_diagElem hd).symm⟩, ?_⟩
    rintro ⟨i, he, hmap⟩
    exact ⟨he, hmap ▸ Sym2.diag_isDiag i⟩
  have hdisj : Pairwise (Disjoint on E) := by
    intro i j hij
    refine Finset.disjoint_left.mpr fun e hei hej ↦ hij ?_
    have h1 := (Finset.mem_filter.mp hei).2
    have h2 := (Finset.mem_filter.mp hej).2
    exact Sym2.diag_injective (h1.symm.trans h2)
  rw [hpart, Finset.card_biUnion fun i _ j _ hij ↦ hdisj hij]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [closePairCount]
  symm
  refine Finset.card_bij
    (fun p hp ↦
      have hx := mem_colorPartition.mp (mem_product.mp (mem_filter.mp hp).1).1
      have hy := mem_colorPartition.mp (mem_product.mp (mem_filter.mp hp).1).2
      s(⟨p.1, hx.choose⟩, ⟨p.2, hy.choose⟩))
    ?_ ?_ ?_
  · intro ⟨x, y⟩ hp
    have hp' := mem_filter.mp hp
    have hx := mem_colorPartition.mp (mem_product.mp hp'.1).1
    have hy := mem_colorPartition.mp (mem_product.mp hp'.1).2
    refine mem_filter.mpr ⟨mem_edgeFinset.mpr ?_, ?_⟩
    · rw [mem_edgeSet, pathPowerGraph_adj]
      refine ⟨by dsimp; omega, ?_⟩
      dsimp
      rw [abs_of_neg (by omega)]
      omega
    · simp only [Sym2.map_mk, Sym2.diag, hx.choose_spec, hy.choose_spec]
  · intro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ heq
    have h1 := (mem_filter.mp hp₁).2.1
    have h2 := (mem_filter.mp hp₂).2.1
    simp only [Sym2.eq_iff, Subtype.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd (lt_trans h1 h2) (lt_irrefl _)
  · intro e he
    rcases mem_filter.mp he with ⟨he_edge, he_map⟩
    rw [mem_edgeFinset] at he_edge
    revert he_edge he_map
    refine Sym2.ind (fun u v he_edge he_map ↦ ?_) e
    rw [mem_edgeSet, pathPowerGraph_adj] at he_edge
    simp only [Sym2.map_mk, Sym2.diag, Sym2.eq_iff, or_self] at he_map
    rcases he_edge with ⟨hne, habs⟩
    rcases he_map with ⟨hφu, hφv⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨((u : ℤ), (v : ℤ)), ?_, rfl⟩
      simp only [mem_filter, mem_product, coe_mem_colorPartition]
      refine ⟨⟨hφu, hφv⟩, hlt, ?_⟩
      rw [abs_of_neg (by omega)] at habs
      omega
    · refine ⟨((v : ℤ), (u : ℤ)), ?_, Sym2.eq_swap⟩
      simp only [mem_filter, mem_product, coe_mem_colorPartition]
      refine ⟨⟨hφv, hφu⟩, hgt, ?_⟩
      rw [abs_of_pos (by omega)] at habs
      omega

/-- The minimum close-pair count `minClosePairs k m n` ($f(k, m, n)$) equals the minimum
number of monochromatic edges of $P_n^m$ over all $(k + 1)$-colourings of its vertex set. -/
theorem minClosePairs_eq_inf_monochromaticEdges (k m n : ℕ) :
    minClosePairs k m n =
      Finset.univ.inf' Finset.univ_nonempty
        fun φ : Finset.Icc (1 : ℤ) (n : ℤ) → Fin (k + 1) ↦
          (monochromaticEdges (pathPowerGraph m n) φ).card := by
  rw [minClosePairs]
  congr 1
  ext φ
  exact (card_monochromaticEdges_pathPowerGraph m n φ).symm

/-- `sInf` formulation of the equality between $f(k, m, n)$ and the minimum monochromatic edge count
of $P_n^m$ over all $(k + 1)$-colourings. -/
theorem minClosePairs_eq_sInf_monochromaticEdges (k m n : ℕ) :
    minClosePairs k m n =
      sInf {s : ℕ | ∃ φ : Finset.Icc (1 : ℤ) (n : ℤ) → Fin (k + 1),
        (monochromaticEdges (pathPowerGraph m n) φ).card = s} := by
  rw [minClosePairs_eq_inf_monochromaticEdges]
  obtain ⟨φ₀, -, hφ₀⟩ := exists_mem_eq_inf' Finset.univ_nonempty
    fun φ : Finset.Icc (1 : ℤ) (n : ℤ) → Fin (k + 1) ↦
      (monochromaticEdges (pathPowerGraph m n) φ).card
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨_, φ₀, hφ₀.symm⟩ ?_
    rintro s ⟨φ, rfl⟩
    exact inf'_le _ (mem_univ φ)
  · rw [hφ₀]
    exact Nat.sInf_le ⟨φ₀, rfl⟩

end Papers.arxiv_2410_23868
