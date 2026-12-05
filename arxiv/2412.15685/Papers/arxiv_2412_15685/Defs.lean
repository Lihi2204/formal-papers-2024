module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Buratti, Anita Pasotti, "Shiftable
   Heffter spaces", arXiv:2412.15685, https://arxiv.org/abs/2412.15685v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BlockDesign.HeffterSpace
public import Mathlib.Algebra.IsPrimePow

import Mathlib.RingTheory.IntegralDomain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shiftable Heffter Spaces: Core Definitions and Structural Properties

Core definitions and structural properties from Section 1 of Marco Buratti and Anita Pasotti,
*Shiftable Heffter Spaces* (`arXiv:2412.15685v1`), built on the canonical shared carriers
`BlockDesign.IsGroupHalfSet`, `BlockDesign.IsIntHalfSet`, `BlockDesign.IsResolvableSpace`, and
`BlockDesign.IsHeffterSpace` from `PaperLib.Combinatorics.BlockDesign.HeffterSpace`.

## Main declarations

- `Papers.arxiv_2412_15685.posPart`, `Papers.arxiv_2412_15685.negPart`: positive and negative
  element subsets $A^+$ and $A^-$ of $A \subseteq \mathbb{Z}$, with partition and sum identities.
- `Papers.arxiv_2412_15685.IsHeffterSystem`: $(v, k)$ Heffter system on a group half-set $V$
  (degree-$1$ specialization of `BlockDesign.IsHeffterSpace`).
- `Papers.arxiv_2412_15685.IsIntHeffterSpace`: integer $(v, k; r)$ Heffter space on a half-set
  of $[-v, v]$, reduction `IsIntHeffterSpace.isHeffterSpace_zmod` to `ZMod (2 * v + 1)`, zero
  ground sum, $3 \le k$, and $v \equiv 0, 3 \pmod 4$.
- `Papers.arxiv_2412_15685.IsShiftableHeffterSpace`,
  `Papers.arxiv_2412_15685.IsShiftableHeffterSystem`: shiftable $(v, k; r)$ Heffter spaces and
  $(v, k)$ Heffter systems ($k$ even and $|B^+| = k / 2$ for every block $B$), $4 \le k$,
  $4 \mid v$, and $|V^+| = |V^-| = v / 2$.
- `Papers.arxiv_2412_15685.not_isPrimePow_two_mul_sixteen_sq_add_one`: for every $\ell \ge 1$
  not divisible by $3$, $2(16\ell^2) + 1$ is not a prime power, verified under standard Lean
  axioms.

## Source correspondence

- `main.tex` (`arXiv:2412.15685v1`):
  - Lines 78–79: positive and negative integer subsets $A^+, A^-$ (`posPart`, `negPart`).
  - Lines 112–118 (Definition 1.1): $(v, k; r)$ Heffter space over $G$
    (`BlockDesign.IsHeffterSpace`) and $(v, k)$ Heffter system (`IsHeffterSystem`).
  - Lines 142–150 (Definition 1.2): integer and shiftable $(v, k; r)$ Heffter spaces
    (`IsIntHeffterSpace`, `IsShiftableHeffterSpace`) and reduction modulo $2v + 1$
    (`IsIntHeffterSpace.isHeffterSpace_zmod`).
  - Lines 252–253: $2(16\ell^2) + 1$ is not a prime power when $3 \nmid \ell$
    (`not_isPrimePow_two_mul_sixteen_sq_add_one`).

## Formalization Notes

None in this module (see `Papers/arxiv_2412_15685/DegreeTwo.lean` and
`README.md#formalization-notes` for the omitted
$3 \le k \le n$ parameter bounds in Proposition 1.5).
-/

public section

namespace Papers.arxiv_2412_15685

open Finset BlockDesign

/-! ### Positive and Negative Parts of Integer Sets -/

/-- Set $A^+ = \{x \in A \mid 0 < x\}$ of positive elements of a finite integer set $A$. -/
def posPart (A : Finset ℤ) : Finset ℤ :=
  A.filter (0 < ·)

/-- Definitional equation for `posPart`. -/
lemma posPart_def (A : Finset ℤ) : posPart A = A.filter (0 < ·) := by rfl

@[simp, grind =]
lemma mem_posPart {A : Finset ℤ} {x : ℤ} : x ∈ posPart A ↔ x ∈ A ∧ 0 < x := by
  rw [posPart_def, mem_filter]

/-- `posPart A` is a subset of `A`. -/
lemma posPart_subset (A : Finset ℤ) : posPart A ⊆ A := by
  rw [posPart_def]
  exact filter_subset _ _

/-- Set $A^- = \{x \in A \mid x < 0\}$ of negative elements of a finite integer set $A$. -/
def negPart (A : Finset ℤ) : Finset ℤ :=
  A.filter (· < 0)

/-- Definitional equation for `negPart`. -/
lemma negPart_def (A : Finset ℤ) : negPart A = A.filter (· < 0) := by rfl

@[simp, grind =]
lemma mem_negPart {A : Finset ℤ} {x : ℤ} : x ∈ negPart A ↔ x ∈ A ∧ x < 0 := by
  rw [negPart_def, mem_filter]

/-- `negPart A` is a subset of `A`. -/
lemma negPart_subset (A : Finset ℤ) : negPart A ⊆ A := by
  rw [negPart_def]
  exact filter_subset _ _

/-- `posPart A` and `negPart A` are always disjoint. -/
lemma disjoint_posPart_negPart (A : Finset ℤ) : Disjoint (posPart A) (negPart A) := by
  rw [disjoint_left]
  intro x hxpos hxneg
  rw [mem_posPart] at hxpos
  rw [mem_negPart] at hxneg
  omega

/-- When `0 ∉ A`, `A` is the union of `posPart A` and `negPart A`. -/
lemma posPart_union_negPart {A : Finset ℤ} (h0 : (0 : ℤ) ∉ A) :
    posPart A ∪ negPart A = A := by
  ext x
  simp only [mem_union, mem_posPart, mem_negPart]
  refine ⟨fun h ↦ h.elim And.left And.left, fun hx ↦ ?_⟩
  have hx0 : x ≠ 0 := fun heq ↦ h0 (heq ▸ hx)
  rcases lt_or_gt_of_ne hx0 with hneg | hpos
  · exact Or.inr ⟨hx, hneg⟩
  · exact Or.inl ⟨hx, hpos⟩

/-- When `0 ∉ A`, `#(posPart A) + #(negPart A) = #A`. -/
lemma card_posPart_add_card_negPart {A : Finset ℤ} (h0 : (0 : ℤ) ∉ A) :
    #(posPart A) + #(negPart A) = #A := by
  rw [← card_union_of_disjoint (disjoint_posPart_negPart A), posPart_union_negPart h0]

/-- The element sum over `A` splits as the sum over `posPart A` plus the sum over `negPart A`. -/
lemma sum_posPart_add_sum_negPart (A : Finset ℤ) :
    (∑ x ∈ posPart A, x) + (∑ x ∈ negPart A, x) = ∑ x ∈ A, x := by
  rw [← sum_union (disjoint_posPart_negPart A)]
  refine sum_subset (union_subset (posPart_subset A) (negPart_subset A)) fun x hx hnot ↦ ?_
  rw [mem_union, mem_posPart, mem_negPart] at hnot
  have h1 : ¬ 0 < x := fun h ↦ hnot (Or.inl ⟨hx, h⟩)
  have h2 : ¬ x < 0 := fun h ↦ hnot (Or.inr ⟨hx, h⟩)
  omega

/-! ### Heffter Systems, Integer Heffter Spaces, and Shiftable Heffter Spaces -/

/-- A $(v, k)$ *Heffter system* over an additive commutative group `G` is a $(v, k; 1)$ Heffter
space over `G`. -/
def IsHeffterSystem {G : Type*} [AddCommGroup G] (V : Finset G) (v k : ℕ)
    (P : Finset (Finset G)) : Prop :=
  IsHeffterSpace V v k 1 (fun _ ↦ P)

/-- Definitional unfolding of `IsHeffterSystem`. -/
lemma isHeffterSystem_def {G : Type*} [AddCommGroup G] (V : Finset G) (v k : ℕ)
    (P : Finset (Finset G)) :
    IsHeffterSystem V v k P ↔ IsHeffterSpace V v k 1 (fun _ ↦ P) := by
  rfl

@[simp, grind =]
lemma isHeffterSystem_iff {G : Type*} [AddCommGroup G] {V : Finset G} {v k : ℕ}
    {P : Finset (Finset G)} :
    IsHeffterSystem V v k P ↔ IsHeffterSpace V v k 1 (fun _ ↦ P) := by
  rfl

/-- An *integer $(v, k; r)$ Heffter space* is a $\mathbb{Z}$-additive resolvable $(v, k; r)$ space
whose point set $V$ is an integer half-set of $[-v, v]$. -/
def IsIntHeffterSpace (V : Finset ℤ) (v k r : ℕ) (classes : Fin r → Finset (Finset ℤ)) : Prop :=
  IsIntHalfSet v V ∧ IsResolvableSpace V v k r classes ∧
    ∀ i : Fin r, Finset.IsZeroSumBlocks (classes i)

/-- Definitional unfolding of `IsIntHeffterSpace`. -/
lemma isIntHeffterSpace_def (V : Finset ℤ) (v k r : ℕ) (classes : Fin r → Finset (Finset ℤ)) :
    IsIntHeffterSpace V v k r classes ↔
      IsIntHalfSet v V ∧ IsResolvableSpace V v k r classes ∧
        ∀ i : Fin r, Finset.IsZeroSumBlocks (classes i) := by
  rfl

@[simp, grind =]
lemma isIntHeffterSpace_iff {V : Finset ℤ} {v k r : ℕ} {classes : Fin r → Finset (Finset ℤ)} :
    IsIntHeffterSpace V v k r classes ↔
      IsIntHalfSet v V ∧ IsResolvableSpace V v k r classes ∧
        ∀ i : Fin r, Finset.IsZeroSumBlocks (classes i) := by
  rfl

/-- The point set of an integer $(v, k; r)$ Heffter space is a half-set of $[-v, v]$. -/
lemma IsIntHeffterSpace.isIntHalfSet {V : Finset ℤ} {v k r : ℕ}
    {classes : Fin r → Finset (Finset ℤ)} (h : IsIntHeffterSpace V v k r classes) :
    IsIntHalfSet v V := by
  exact h.1

/-- Underlying resolvable $(v, k; r)$ space of an integer Heffter space. -/
lemma IsIntHeffterSpace.isResolvableSpace {V : Finset ℤ} {v k r : ℕ}
    {classes : Fin r → Finset (Finset ℤ)} (h : IsIntHeffterSpace V v k r classes) :
    IsResolvableSpace V v k r classes := by
  exact h.2.1

/-- Every parallel class of an integer Heffter space consists of zero-sum blocks in `ℤ`. -/
lemma IsIntHeffterSpace.isZeroSumBlocks {V : Finset ℤ} {v k r : ℕ}
    {classes : Fin r → Finset (Finset ℤ)} (h : IsIntHeffterSpace V v k r classes) (i : Fin r) :
    Finset.IsZeroSumBlocks (classes i) := by
  exact h.2.2 i

/-- Every block `B ∈ classes i` of an integer Heffter space sums to zero in `ℤ`. -/
lemma IsIntHeffterSpace.sum_eq_zero {V : Finset ℤ} {v k r : ℕ}
    {classes : Fin r → Finset (Finset ℤ)} (h : IsIntHeffterSpace V v k r classes) (i : Fin r)
    {B : Finset ℤ} (hB : B ∈ classes i) : ∑ x ∈ B, x = 0 := by
  exact h.isZeroSumBlocks i B hB

/-- Reducing an integer $(v, k; r)$ Heffter space modulo $2v + 1$ yields a $(v, k; r)$ Heffter
space over `ZMod (2 * v + 1)`. -/
theorem IsIntHeffterSpace.isHeffterSpace_zmod {V : Finset ℤ} {v k r : ℕ}
    {classes : Fin r → Finset (Finset ℤ)} (h : IsIntHeffterSpace V v k r classes) :
    IsHeffterSpace (V.image (Int.cast : ℤ → ZMod (2 * v + 1))) v k r
      (fun i ↦ (classes i).image (Finset.image (Int.cast : ℤ → ZMod (2 * v + 1)))) := by
  rw [isHeffterSpace_iff]
  refine ⟨h.isIntHalfSet.isGroupHalfSet_zmod,
    h.isResolvableSpace.image_of_injOn h.isIntHalfSet.injOn_zmodCast, fun i ↦ ?_⟩
  rw [Finset.isZeroSumBlocks_iff]
  intro B' hB'
  rcases mem_image.mp hB' with ⟨B, hB, rfl⟩
  have hinj : Set.InjOn (Int.cast : ℤ → ZMod (2 * v + 1)) B :=
    h.isIntHalfSet.injOn_zmodCast.mono (h.isResolvableSpace.subset_ground i hB)
  rw [sum_image hinj, ← Int.cast_sum, h.sum_eq_zero i hB, Int.cast_zero]

/-- Every integer $(v, k; r)$ Heffter space satisfies $3 \le k$. -/
theorem IsIntHeffterSpace.three_le_k {V : Finset ℤ} {v k r : ℕ}
    {classes : Fin r → Finset (Finset ℤ)} (h : IsIntHeffterSpace V v k r classes) : 3 ≤ k := by
  exact h.isHeffterSpace_zmod.three_le_blockSize

/-- The ground point set `V` of any integer Heffter space has total sum zero. -/
theorem IsIntHeffterSpace.sum_ground_eq_zero {V : Finset ℤ} {v k r : ℕ}
    {classes : Fin r → Finset (Finset ℤ)} (h : IsIntHeffterSpace V v k r classes) :
    ∑ x ∈ V, x = 0 := by
  let i₀ : Fin r := ⟨0, h.isResolvableSpace.r_pos⟩
  let fp := h.isResolvableSpace.toFinpartition i₀
  have hdisj : (fp.parts : Set (Finset ℤ)).PairwiseDisjoint id := fp.supIndep.pairwiseDisjoint
  have hsup : fp.parts.biUnion id = V := by
    rw [← sup_eq_biUnion]
    exact fp.sup_parts
  rw [← hsup, sum_biUnion hdisj]
  exact Finset.sum_eq_zero fun B hB ↦ h.sum_eq_zero i₀ hB

/-- Every integer $(v, k; r)$ Heffter space satisfies $v \equiv 0$ or $3 \pmod 4$. -/
theorem IsIntHeffterSpace.mod_four {V : Finset ℤ} {v k r : ℕ}
    {classes : Fin r → Finset (Finset ℤ)} (h : IsIntHeffterSpace V v k r classes) :
    4 ∣ v ∨ v % 4 = 3 := by
  rw [← h.isIntHalfSet.even_sum_iff, h.sum_ground_eq_zero]
  exact Even.zero

/-- A *shiftable $(v, k; r)$ Heffter space* is an integer $(v, k; r)$ Heffter space with even
block size $k$ in which every block contains exactly $k / 2$ positive elements. -/
def IsShiftableHeffterSpace (V : Finset ℤ) (v k r : ℕ)
    (classes : Fin r → Finset (Finset ℤ)) : Prop :=
  IsIntHeffterSpace V v k r classes ∧ Even k ∧
    ∀ i : Fin r, ∀ B ∈ classes i, #(posPart B) = k / 2

/-- Definitional unfolding of `IsShiftableHeffterSpace`. -/
lemma isShiftableHeffterSpace_def (V : Finset ℤ) (v k r : ℕ)
    (classes : Fin r → Finset (Finset ℤ)) :
    IsShiftableHeffterSpace V v k r classes ↔
      IsIntHeffterSpace V v k r classes ∧ Even k ∧
        ∀ i : Fin r, ∀ B ∈ classes i, #(posPart B) = k / 2 := by
  rfl

@[simp, grind =]
lemma isShiftableHeffterSpace_iff {V : Finset ℤ} {v k r : ℕ}
    {classes : Fin r → Finset (Finset ℤ)} :
    IsShiftableHeffterSpace V v k r classes ↔
      IsIntHeffterSpace V v k r classes ∧ Even k ∧
        ∀ i : Fin r, ∀ B ∈ classes i, #(posPart B) = k / 2 := by
  rfl

/-- A *shiftable $(v, k)$ Heffter system* is a shiftable $(v, k; 1)$ Heffter space. -/
def IsShiftableHeffterSystem (V : Finset ℤ) (v k : ℕ) (P : Finset (Finset ℤ)) : Prop :=
  IsShiftableHeffterSpace V v k 1 (fun _ ↦ P)

/-- Definitional unfolding of `IsShiftableHeffterSystem`. -/
lemma isShiftableHeffterSystem_def (V : Finset ℤ) (v k : ℕ) (P : Finset (Finset ℤ)) :
    IsShiftableHeffterSystem V v k P ↔ IsShiftableHeffterSpace V v k 1 (fun _ ↦ P) := by
  rfl

@[simp, grind =]
lemma isShiftableHeffterSystem_iff {V : Finset ℤ} {v k : ℕ} {P : Finset (Finset ℤ)} :
    IsShiftableHeffterSystem V v k P ↔ IsShiftableHeffterSpace V v k 1 (fun _ ↦ P) := by
  rfl

/-- Underlying integer Heffter space of a shiftable Heffter space. -/
lemma IsShiftableHeffterSpace.isIntHeffterSpace {V : Finset ℤ} {v k r : ℕ}
    {classes : Fin r → Finset (Finset ℤ)} (h : IsShiftableHeffterSpace V v k r classes) :
    IsIntHeffterSpace V v k r classes := by
  exact h.1

/-- Block size `k` of a shiftable Heffter space is even. -/
lemma IsShiftableHeffterSpace.even_k {V : Finset ℤ} {v k r : ℕ}
    {classes : Fin r → Finset (Finset ℤ)} (h : IsShiftableHeffterSpace V v k r classes) :
    Even k := by
  exact h.2.1

/-- Every block of a shiftable Heffter space has `k / 2` positive elements. -/
lemma IsShiftableHeffterSpace.card_posPart {V : Finset ℤ} {v k r : ℕ}
    {classes : Fin r → Finset (Finset ℤ)} (h : IsShiftableHeffterSpace V v k r classes)
    (i : Fin r) {B : Finset ℤ} (hB : B ∈ classes i) : #(posPart B) = k / 2 := by
  exact h.2.2 i B hB

/-- Every block of a shiftable Heffter space has `k / 2` negative elements. -/
lemma IsShiftableHeffterSpace.card_negPart {V : Finset ℤ} {v k r : ℕ}
    {classes : Fin r → Finset (Finset ℤ)} (h : IsShiftableHeffterSpace V v k r classes)
    (i : Fin r) {B : Finset ℤ} (hB : B ∈ classes i) : #(negPart B) = k / 2 := by
  have h0 : (0 : ℤ) ∉ B := fun hx ↦
    h.isIntHeffterSpace.isIntHalfSet.zero_notMem
      (h.isIntHeffterSpace.isResolvableSpace.subset_ground i hB hx)
  have hadd := card_posPart_add_card_negPart h0
  rw [h.card_posPart i hB, h.isIntHeffterSpace.isResolvableSpace.card_block i hB] at hadd
  rcases h.even_k with ⟨m, rfl⟩
  omega

/-- Every shiftable $(v, k; r)$ Heffter space has block size at least $4$. -/
theorem IsShiftableHeffterSpace.four_le_k {V : Finset ℤ} {v k r : ℕ}
    {classes : Fin r → Finset (Finset ℤ)} (h : IsShiftableHeffterSpace V v k r classes) :
    4 ≤ k := by
  have h3 := h.isIntHeffterSpace.three_le_k
  rcases h.even_k with ⟨m, rfl⟩
  omega

/-- Every shiftable $(v, k; r)$ Heffter space satisfies $4 \mid v$. -/
theorem IsShiftableHeffterSpace.four_dvd_v {V : Finset ℤ} {v k r : ℕ}
    {classes : Fin r → Finset (Finset ℤ)} (h : IsShiftableHeffterSpace V v k r classes) :
    4 ∣ v := by
  have hk_dvd : k ∣ v := h.isIntHeffterSpace.isResolvableSpace.k_dvd_v
  rcases h.isIntHeffterSpace.mod_four with h4 | hrem
  · exact h4
  · exfalso
    rcases hk_dvd with ⟨b, rfl⟩
    rcases h.even_k with ⟨m, rfl⟩
    have hev : ((m + m) * b) % 2 = 0 := by
      have : (m + m) * b = 2 * (m * b) := by ring
      omega
    omega

/-- The ground half-set `V` of a shiftable $(v, k; r)$ Heffter space contains exactly $v / 2$
positive elements and $v / 2$ negative elements. -/
theorem IsShiftableHeffterSpace.card_posPart_ground {V : Finset ℤ} {v k r : ℕ}
    {classes : Fin r → Finset (Finset ℤ)} (h : IsShiftableHeffterSpace V v k r classes) :
    #(posPart V) = v / 2 ∧ #(negPart V) = v / 2 := by
  let i₀ : Fin r := ⟨0, h.isIntHeffterSpace.isResolvableSpace.r_pos⟩
  let fp := h.isIntHeffterSpace.isResolvableSpace.toFinpartition i₀
  have hdisj : (fp.parts : Set (Finset ℤ)).PairwiseDisjoint (fun B ↦ posPart B) :=
    fun B₁ h₁ B₂ h₂ hne ↦ (fp.supIndep.pairwiseDisjoint h₁ h₂ hne).mono
      (posPart_subset B₁) (posPart_subset B₂)
  have hunion : fp.parts.biUnion posPart = posPart V := by
    ext x
    simp only [mem_biUnion, mem_posPart]
    refine ⟨fun ⟨B, hB, hxB, hxpos⟩ ↦
      ⟨h.isIntHeffterSpace.isResolvableSpace.subset_ground i₀ hB hxB, hxpos⟩,
      fun ⟨hxV, hxpos⟩ ↦ ?_⟩
    obtain ⟨B, hB, hxB⟩ := h.isIntHeffterSpace.isResolvableSpace.exists_mem i₀ hxV
    exact ⟨B, hB, hxB, hxpos⟩
  have hpos : #(posPart V) = v / 2 := by
    rw [← hunion, card_biUnion hdisj]
    have hconst : ∑ B ∈ fp.parts, #(posPart B) = #(classes i₀) * (k / 2) :=
      sum_const_nat fun B hB ↦ h.card_posPart i₀ hB
    rw [hconst]
    have hmul := h.isIntHeffterSpace.isResolvableSpace.card_class_mul i₀
    rcases h.even_k with ⟨m, rfl⟩
    have hm2 : (m + m) / 2 = m := by omega
    rw [hm2]
    have hv_eq : v = #(classes i₀) * (2 * m) := by linarith
    rw [hv_eq]
    have : #(classes i₀) * (2 * m) = 2 * (#(classes i₀) * m) := by ring
    omega
  have htot := card_posPart_add_card_negPart h.isIntHeffterSpace.isIntHalfSet.zero_notMem
  rw [hpos, h.isIntHeffterSpace.isResolvableSpace.card_ground] at htot
  rcases h.four_dvd_v with ⟨q, rfl⟩
  exact ⟨hpos, by omega⟩

/-! ### Non-Prime-Power Group Orders $2(16\ell^2) + 1$ -/

private lemma three_pow_mod_sixteen_eq_one_iff (k : ℕ) : 3 ^ k % 16 = 1 ↔ 4 ∣ k := by
  let q := k / 4
  have hcases : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hcases with h0 | h1 | h2 | h3
  · have hk : k = 4 * q := by omega
    refine iff_of_true ?_ ⟨q, hk⟩
    rw [hk, pow_mul]
    have h81 : (3 ^ 4 : ℕ) % 16 = 1 := by decide
    induction q with
    | zero => rfl
    | succ m ih => rw [pow_succ, Nat.mul_mod, ih, h81]
  · have hk : k = 4 * q + 1 := by omega
    refine iff_of_false ?_ (by omega)
    rw [hk, pow_add, pow_mul, Nat.mul_mod]
    have hq : (3 ^ 4) ^ q % 16 = 1 := by
      induction q with
      | zero => rfl
      | succ m ih => rw [pow_succ, Nat.mul_mod, ih]; decide
    rw [hq]
    decide
  · have hk : k = 4 * q + 2 := by omega
    refine iff_of_false ?_ (by omega)
    rw [hk, pow_add, pow_mul, Nat.mul_mod]
    have hq : (3 ^ 4) ^ q % 16 = 1 := by
      induction q with
      | zero => rfl
      | succ m ih => rw [pow_succ, Nat.mul_mod, ih]; decide
    rw [hq]
    decide
  · have hk : k = 4 * q + 3 := by omega
    refine iff_of_false ?_ (by omega)
    rw [hk, pow_add, pow_mul, Nat.mul_mod]
    have hq : (3 ^ 4) ^ q % 16 = 1 := by
      induction q with
      | zero => rfl
      | succ m ih => rw [pow_succ, Nat.mul_mod, ih]; decide
    rw [hq]
    decide

private lemma nine_pow_mod_sixteen (c : ℕ) :
    (Even c → 9 ^ c % 16 = 1) ∧ (Odd c → 9 ^ c % 16 = 9) := by
  induction c with
  | zero => exact ⟨fun _ ↦ rfl, fun ⟨m, hm⟩ ↦ by omega⟩
  | succ m ih =>
    refine ⟨fun hev ↦ ?_, fun hodd ↦ ?_⟩
    · have hm : Odd m := by rcases hev with ⟨t, ht⟩; exact ⟨t - 1, by omega⟩
      rw [pow_succ, Nat.mul_mod, ih.2 hm]
    · have hm : Even m := by rcases hodd with ⟨t, ht⟩; exact ⟨t, by omega⟩
      rw [pow_succ, Nat.mul_mod, ih.1 hm]

/-- For every integer $\ell \in \mathbb{N}$ not divisible by $3$, the order
$2(16\ell^2) + 1 = 32\ell^2 + 1$ of $\mathbb{Z}_{2v+1}$ for $v = 16\ell^2$ is not a prime power. -/
theorem not_isPrimePow_two_mul_sixteen_sq_add_one {ℓ : ℕ} (h3 : ¬ 3 ∣ ℓ) :
    ¬ IsPrimePow (2 * (16 * ℓ ^ 2) + 1) := by
  rw [isPrimePow_nat_iff]
  rintro ⟨p, k, hp, hk, hpk⟩
  have h3dvd : 3 ∣ 2 * (16 * ℓ ^ 2) + 1 := by
    let q := ℓ / 3
    have hrem : ℓ = 3 * q + 1 ∨ ℓ = 3 * q + 2 := by omega
    rcases hrem with hℓeq | hℓeq
    · exact ⟨96 * q ^ 2 + 64 * q + 11, by rw [hℓeq]; ring⟩
    · exact ⟨96 * q ^ 2 + 128 * q + 43, by rw [hℓeq]; ring⟩
  have hp3 : p = 3 := by
    have h3p : 3 ∣ p := Nat.Prime.dvd_of_dvd_pow (by decide) (hpk ▸ h3dvd)
    exact (((Nat.dvd_prime hp).mp h3p).resolve_left (by decide)).symm
  subst hp3
  have hmod16 : 3 ^ k % 16 = 1 := by
    rw [hpk]
    have : 2 * (16 * ℓ ^ 2) + 1 = 16 * (2 * ℓ ^ 2) + 1 := by ring
    omega
  obtain ⟨c, rfl⟩ := (three_pow_mod_sixteen_eq_one_iff k).mp hmod16
  have hc_pos : 0 < c := by omega
  let X : ℕ := 9 ^ c
  have hXsq : X ^ 2 = 3 ^ (4 * c) := by
    dsimp [X]
    rw [show (9 : ℕ) = 3 ^ 2 from rfl, ← pow_mul, ← pow_mul]
    ring_nf
  have hprod : (X - 1) * (X + 1) = 32 * ℓ ^ 2 := by
    have h1 : 1 ≤ X := Nat.one_le_pow c 9 (by decide)
    zify [h1]
    have hXz : (X : ℤ) ^ 2 = 2 * (16 * (ℓ : ℤ) ^ 2) + 1 := by
      have : X ^ 2 = 2 * (16 * ℓ ^ 2) + 1 := hXsq.trans hpk
      exact_mod_cast this
    linarith [show ((X : ℤ) - 1) * ((X : ℤ) + 1) = (X : ℤ) ^ 2 - 1 by ring]
  have hc_even : Even c := by
    by_contra hc_not_even
    have hc_odd : Odd c := Nat.not_even_iff_odd.mp hc_not_even
    have hX16 : X % 16 = 9 := (nine_pow_mod_sixteen c).2 hc_odd
    let qX := X / 16
    have hXeq : X = 16 * qX + 9 := by omega
    have hmod32 : ((X - 1) * (X + 1)) % 32 = 16 := by
      have hsub : X - 1 = 16 * qX + 8 := by omega
      have hadd : X + 1 = 16 * qX + 10 := by omega
      have hexp : (X - 1) * (X + 1) = 32 * (8 * qX ^ 2 + 9 * qX + 2) + 16 := by
        rw [hsub, hadd]
        ring
      omega
    rw [hprod] at hmod32
    omega
  have hX16 : X % 16 = 1 := (nine_pow_mod_sixteen c).1 hc_even
  let a : ℕ := X / 16
  let b : ℕ := 8 * a + 1
  have ha : X - 1 = 16 * a := by dsimp [a]; omega
  have hb : X + 1 = 2 * b := by dsimp [b, a]; omega
  have hab : a * b = ℓ ^ 2 := by
    have h32 : 32 * (a * b) = 32 * ℓ ^ 2 := by
      calc
        32 * (a * b) = (16 * a) * (2 * b) := by ring
        _ = (X - 1) * (X + 1) := by rw [← ha, ← hb]
        _ = 32 * ℓ ^ 2 := hprod
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 32) h32
  have hcop : Nat.Coprime a b := by
    rw [Nat.coprime_iff_gcd_eq_one]
    let g := Nat.gcd a b
    rcases Nat.gcd_dvd_left a b with ⟨u, hu⟩
    rcases Nat.gcd_dvd_right a b with ⟨w, hw⟩
    have hba : b = 8 * a + 1 := rfl
    have hgw : g * w = 8 * (g * u) + 1 := by linarith
    have hle : 8 * u ≤ w := by
      by_contra hlt
      have hgpos : 0 < g := by
        by_contra hg0
        have : g = 0 := by omega
        rw [this, zero_mul] at hgw
        omega
      nlinarith
    have hmul1 : g * (w - 8 * u) = 1 := by
      zify [hle]
      have hgwz : (g : ℤ) * (w : ℤ) = 8 * ((g : ℤ) * (u : ℤ)) + 1 := by exact_mod_cast hgw
      linarith
    exact Nat.eq_one_of_mul_eq_one_right hmul1
  obtain ⟨v, hav⟩ : ∃ v : ℕ, a = v ^ 2 :=
    exists_eq_pow_of_mul_eq_pow (isUnit_iff_eq_one.mpr hcop) hab
  have hX3 : X % 3 = 0 := by
    dsimp [X]
    rcases Nat.exists_eq_succ_of_ne_zero hc_pos.ne' with ⟨m, rfl⟩
    rw [pow_succ]
    omega
  have hv3 : X % 3 ≠ 0 := by
    have hXeq : X = 16 * v ^ 2 + 1 := by omega
    let qv := v / 3
    have hrem : v = 3 * qv ∨ v = 3 * qv + 1 ∨ v = 3 * qv + 2 := by omega
    rcases hrem with hveq | hveq | hveq
    · have : X = 3 * (48 * qv ^ 2) + 1 := by rw [hXeq, hveq]; ring
      omega
    · have : X = 3 * (48 * qv ^ 2 + 32 * qv + 5) + 2 := by rw [hXeq, hveq]; ring
      omega
    · have : X = 3 * (48 * qv ^ 2 + 64 * qv + 21) + 2 := by rw [hXeq, hveq]; ring
      omega
  exact hv3 hX3

end Papers.arxiv_2412_15685
