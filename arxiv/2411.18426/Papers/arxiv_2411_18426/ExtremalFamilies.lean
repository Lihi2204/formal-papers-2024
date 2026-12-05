module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhen Jia, Qing Xiang, Jimeng Xiao, Huajun
   Zhang, "Non-uniform Cross-intersecting Families", arXiv:2411.18426,
   https://arxiv.org/abs/2411.18426. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_18426.CoreDefinitions
public import PaperLib.Combinatorics.SetFamily.UpwardShift
public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Extremal Families and Ground-Set Permutations

This module defines the principal star and initial-segment cross-intersecting families together
with the permutation action `permFamily` used in Zhen Jia, Qing Xiang, Jimeng Xiao, and Huajun
Zhang, *"Non-uniform Cross-intersecting Families"* (`arXiv:2411.18426`):

1. `starFamilyAt`, `starFamily`, `M1Family`, `M2Family`, `M1Init`, `M2Init`: principal star and
   `ℳ₁`/`ℳ₂` families, their exact binomial cardinalities, and cross-intersection properties.
2. `permFamily`: symmetric-group action on set families, preserving cardinality, slice structure,
   cross-intersection, and transporting `starFamilyAt`, `M1Family`, and `M2Family`.

## Source correspondence

From `main.tex` (Section 1, Introduction):
- `starFamilyAt`, `starFamily`: `\mathcal{S}(n, R)` and coordinate-centered stars.
- `M1Family`, `M2Family`, `M1Init`, `M2Init`:
  `\mathcal{M}_1(n, R, [k])` and `\mathcal{M}_2(n, R, [k])`.
- `permFamily`: ground-set permutations in Theorem `\ref{maintheorem}`.

## Formalization Notes

None.
-/

public section

open Finset

namespace Papers.arxiv_2411_18426

/-! ### 1. Star and initial-segment extremal configurations -/

section ExtremalFamilies

/-- Principal star `{C ∈ uniformFamily n R | x ∈ C}` centered at `x : Fin n`. -/
def starFamilyAt (n : ℕ) (R : Finset ℕ) (x : Fin n) : Finset (Finset (Fin n)) :=
  (uniformFamily n R).filter fun C ↦ x ∈ C

/-- Definitional unfolding of `starFamilyAt`. -/
theorem starFamilyAt_def (n : ℕ) (R : Finset ℕ) (x : Fin n) :
    starFamilyAt n R x = (uniformFamily n R).filter fun C ↦ x ∈ C := by rfl

/-- Membership characterization for `starFamilyAt`. -/
@[simp, grind =] theorem mem_starFamilyAt {n : ℕ} {R : Finset ℕ} {x : Fin n}
    {C : Finset (Fin n)} : C ∈ starFamilyAt n R x ↔ #C ∈ R ∧ x ∈ C := by simp [starFamilyAt_def]

/-- Inclusion of `starFamilyAt n R x` into `uniformFamily n R`. -/
theorem starFamilyAt_subset_uniformFamily (n : ℕ) (R : Finset ℕ) (x : Fin n) :
    starFamilyAt n R x ⊆ uniformFamily n R := filter_subset _ _

/-- Canonical principal star `𝒮(n, R)` centered at `⟨0, hn⟩` for `0 < n`. -/
def starFamily (n : ℕ) (hn : 0 < n) (R : Finset ℕ) : Finset (Finset (Fin n)) :=
  starFamilyAt n R ⟨0, hn⟩

/-- Definitional unfolding of `starFamily`. -/
theorem starFamily_def (n : ℕ) (hn : 0 < n) (R : Finset ℕ) :
    starFamily n hn R = starFamilyAt n R ⟨0, hn⟩ := by rfl

/-- Membership characterization for `starFamily`. -/
@[simp, grind =] theorem mem_starFamily {n : ℕ} {hn : 0 < n} {R : Finset ℕ}
    {C : Finset (Fin n)} : C ∈ starFamily n hn R ↔ #C ∈ R ∧ ⟨0, hn⟩ ∈ C := by
  simp [starFamily_def]

/-- Inclusion of `starFamily n hn R` into `uniformFamily n R`. -/
theorem starFamily_subset_uniformFamily (n : ℕ) (hn : 0 < n) (R : Finset ℕ) :
    starFamily n hn R ⊆ uniformFamily n R := starFamilyAt_subset_uniformFamily n R ⟨0, hn⟩

/-- Family `ℳ₁(n, R, K)` of sets in `uniformFamily n R` meeting `K`. -/
def M1Family (n : ℕ) (R : Finset ℕ) (K : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  (uniformFamily n R).filter fun A ↦ (A ∩ K).Nonempty

/-- Definitional unfolding of `M1Family`. -/
theorem M1Family_def (n : ℕ) (R : Finset ℕ) (K : Finset (Fin n)) :
    M1Family n R K = (uniformFamily n R).filter fun A ↦ (A ∩ K).Nonempty := by rfl

/-- Membership characterization for `M1Family`. -/
@[simp, grind =] theorem mem_M1Family {n : ℕ} {R : Finset ℕ} {K A : Finset (Fin n)} :
    A ∈ M1Family n R K ↔ #A ∈ R ∧ (A ∩ K).Nonempty := by simp [M1Family_def]

/-- Inclusion of `M1Family n R K` into `uniformFamily n R`. -/
theorem M1Family_subset_uniformFamily (n : ℕ) (R : Finset ℕ) (K : Finset (Fin n)) :
    M1Family n R K ⊆ uniformFamily n R := filter_subset _ _

/-- Family `ℳ₂(n, R, K)` of sets in `uniformFamily n R` containing `K`. -/
def M2Family (n : ℕ) (R : Finset ℕ) (K : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  (uniformFamily n R).filter fun B ↦ K ⊆ B

/-- Definitional unfolding of `M2Family`. -/
theorem M2Family_def (n : ℕ) (R : Finset ℕ) (K : Finset (Fin n)) :
    M2Family n R K = (uniformFamily n R).filter fun B ↦ K ⊆ B := by rfl

/-- Membership characterization for `M2Family`. -/
@[simp, grind =] theorem mem_M2Family {n : ℕ} {R : Finset ℕ} {K B : Finset (Fin n)} :
    B ∈ M2Family n R K ↔ #B ∈ R ∧ K ⊆ B := by simp [M2Family_def]

/-- Inclusion of `M2Family n R K` into `uniformFamily n R`. -/
theorem M2Family_subset_uniformFamily (n : ℕ) (R : Finset ℕ) (K : Finset (Fin n)) :
    M2Family n R K ⊆ uniformFamily n R := filter_subset _ _

/-- Initial-segment family `ℳ₁(n, R, [k]) = M1Family n R (finInitialSegment n k)`. -/
def M1Init (n k : ℕ) (R : Finset ℕ) : Finset (Finset (Fin n)) :=
  M1Family n R (finInitialSegment n k)

/-- Definitional unfolding of `M1Init`. -/
theorem M1Init_def (n k : ℕ) (R : Finset ℕ) :
    M1Init n k R = M1Family n R (finInitialSegment n k) := by rfl

/-- Membership characterization for `M1Init`. -/
@[simp, grind =] theorem mem_M1Init {n k : ℕ} {R : Finset ℕ} {A : Finset (Fin n)} :
    A ∈ M1Init n k R ↔ #A ∈ R ∧ (A ∩ finInitialSegment n k).Nonempty := by simp [M1Init_def]

/-- Inclusion of `M1Init n k R` into `uniformFamily n R`. -/
theorem M1Init_subset_uniformFamily (n k : ℕ) (R : Finset ℕ) :
    M1Init n k R ⊆ uniformFamily n R := M1Family_subset_uniformFamily n R (finInitialSegment n k)

/-- Initial-segment family `ℳ₂(n, R, [k]) = M2Family n R (finInitialSegment n k)`. -/
def M2Init (n k : ℕ) (R : Finset ℕ) : Finset (Finset (Fin n)) :=
  M2Family n R (finInitialSegment n k)

/-- Definitional unfolding of `M2Init`. -/
theorem M2Init_def (n k : ℕ) (R : Finset ℕ) :
    M2Init n k R = M2Family n R (finInitialSegment n k) := by rfl

/-- Membership characterization for `M2Init`. -/
@[simp, grind =] theorem mem_M2Init {n k : ℕ} {R : Finset ℕ} {B : Finset (Fin n)} :
    B ∈ M2Init n k R ↔ #B ∈ R ∧ finInitialSegment n k ⊆ B := by simp [M2Init_def]

/-- Inclusion of `M2Init n k R` into `uniformFamily n R`. -/
theorem M2Init_subset_uniformFamily (n k : ℕ) (R : Finset ℕ) :
    M2Init n k R ⊆ uniformFamily n R := M2Family_subset_uniformFamily n R (finInitialSegment n k)

/-- Exact cardinality of `starFamilyAt n R x` when `R ⊆ Icc 1 n`. -/
theorem card_starFamilyAt {n : ℕ} {R : Finset ℕ} (hR : R ⊆ Icc 1 n) (x : Fin n) :
    #(starFamilyAt n R x) = ∑ a ∈ R, (n - 1).choose (a - 1) := by
  rw [card_eq_sum_sliceFamily (starFamilyAt_subset_uniformFamily n R x)]
  refine sum_congr rfl fun a ha ↦ ?_
  have ha1 : 1 ≤ a := (mem_Icc.mp (hR ha)).1
  have heq : sliceFamily (starFamilyAt n R x) a =
      ((univ.erase x).powersetCard (a - 1)).image (insert x) := by
    ext C; simp only [sliceFamily_def, starFamilyAt_def, mem_filter, mem_uniformFamily, mem_image,
      mem_powersetCard]
    constructor
    · rintro ⟨⟨_, hxC⟩, rfl⟩
      exact ⟨C.erase x, ⟨erase_subset_erase x (subset_univ C), card_erase_of_mem hxC⟩,
        insert_erase hxC⟩
    · rintro ⟨D, ⟨hDx, hDcard⟩, rfl⟩
      have hxD : x ∉ D := fun hx ↦ (mem_erase.mp (hDx hx)).1 rfl
      have hcard : #(insert x D) = a := by
        rw [card_insert_of_notMem hxD, hDcard, Nat.sub_add_cancel ha1]
      exact ⟨⟨hcard ▸ ha, mem_insert_self x D⟩, hcard⟩
  rw [heq, card_image_of_injOn, card_powersetCard, card_erase_of_mem (mem_univ x),
    card_univ, Fintype.card_fin]
  intro D₁ hD₁ D₂ hD₂ hins
  have hx₁ : x ∉ D₁ := fun hx ↦ (mem_erase.mp ((mem_powersetCard.mp hD₁).1 hx)).1 rfl
  have hx₂ : x ∉ D₂ := fun hx ↦ (mem_erase.mp ((mem_powersetCard.mp hD₂).1 hx)).1 rfl
  rw [← erase_insert hx₁, ← erase_insert hx₂, hins]

/-- Exact cardinality of `starFamily n hn R` when `R ⊆ Icc 1 n`. -/
theorem card_starFamily {n : ℕ} (hn : 0 < n) {R : Finset ℕ} (hR : R ⊆ Icc 1 n) :
    #(starFamily n hn R) = ∑ a ∈ R, (n - 1).choose (a - 1) := card_starFamilyAt hR ⟨0, hn⟩

/-- Exact cardinality of `M1Family n R K`. -/
theorem card_M1Family (n : ℕ) (R : Finset ℕ) (K : Finset (Fin n)) :
    #(M1Family n R K) = ∑ a ∈ R, (n.choose a - (n - #K).choose a) := by
  rw [card_eq_sum_sliceFamily (M1Family_subset_uniformFamily n R K)]
  refine sum_congr rfl fun a ha ↦ ?_
  have hdisj : Disjoint (sliceFamily (M1Family n R K) a) ((univ \ K).powersetCard a) := by
    rw [disjoint_left]; intro A hA1 hA2
    rw [mem_sliceFamily, mem_M1Family] at hA1; rw [mem_powersetCard] at hA2
    obtain ⟨x, hx⟩ := hA1.1.2
    exact (mem_sdiff.mp (hA2.1 (mem_inter.mp hx).1)).2 (mem_inter.mp hx).2
  have hunion : sliceFamily (M1Family n R K) a ∪ (univ \ K).powersetCard a =
      (univ : Finset (Fin n)).powersetCard a := by
    ext A; simp only [mem_union, mem_sliceFamily, mem_M1Family, mem_powersetCard, subset_univ,
      true_and]
    refine ⟨fun h ↦ h.elim And.right And.right, fun hcard ↦ ?_⟩
    by_cases hne : (A ∩ K).Nonempty
    · exact Or.inl ⟨⟨hcard ▸ ha, hne⟩, hcard⟩
    · exact Or.inr ⟨fun x hxA ↦ mem_sdiff.mpr ⟨mem_univ x, fun hxK ↦
        hne ⟨x, mem_inter.mpr ⟨hxA, hxK⟩⟩⟩, hcard⟩
  have hsum := card_union_of_disjoint hdisj
  rw [hunion, card_powersetCard, card_powersetCard, card_sdiff_of_subset (subset_univ K),
    card_univ, Fintype.card_fin] at hsum
  omega

/-- Exact cardinality of `M1Init n k R` when `k ≤ n`. -/
theorem card_M1Init {n k : ℕ} (hk : k ≤ n) (R : Finset ℕ) :
    #(M1Init n k R) = ∑ a ∈ R, (n.choose a - (n - k).choose a) := by
  rw [M1Init_def, card_M1Family, card_finInitialSegment_of_le hk]

/-- Exact cardinality of `{A ∈ uniformFamily n R | A ∩ I = E}` when `E ⊆ I`. -/
theorem card_filter_inter_eq {n : ℕ} (R : Finset ℕ) {I E : Finset (Fin n)} (hEI : E ⊆ I) :
    #((uniformFamily n R).filter fun A ↦ A ∩ I = E) =
      ∑ a ∈ R, if #E ≤ a then (n - #I).choose (a - #E) else 0 := by
  set ℱ := (uniformFamily n R).filter fun A ↦ A ∩ I = E
  rw [card_eq_sum_sliceFamily (filter_subset _ _)]
  refine sum_congr rfl fun a ha ↦ ?_
  by_cases haE : #E ≤ a
  · rw [ite_eq_left haE]
    have heq : sliceFamily ℱ a = ((univ \ I).powersetCard (a - #E)).image (E ∪ ·) := by
      ext A; simp only [ℱ, sliceFamily_def, mem_filter, mem_uniformFamily, mem_image,
        mem_powersetCard]
      constructor
      · rintro ⟨⟨_, hAinter⟩, rfl⟩
        have hunion : E ∪ (A \ I) = A := by
          ext x; simp only [mem_union, mem_sdiff, ← hAinter, mem_inter]; tauto
        refine ⟨A \ I, ⟨sdiff_subset_sdiff (subset_univ A) Subset.rfl, ?_⟩, hunion⟩
        have hdisj : Disjoint E (A \ I) := disjoint_sdiff_self_right.mono_left hEI
        have hcard := card_union_of_disjoint hdisj
        rw [hunion] at hcard; omega
      · rintro ⟨C, ⟨hCI, hCcard⟩, rfl⟩
        have hdisj : Disjoint E C := disjoint_sdiff_self_right.mono hEI hCI
        have hdisjCI : Disjoint C I := disjoint_sdiff_self_left.mono_left hCI
        have hcard : #(E ∪ C) = a := by rw [card_union_of_disjoint hdisj, hCcard]; omega
        refine ⟨⟨hcard ▸ ha, ?_⟩, hcard⟩
        ext x; simp only [mem_inter, mem_union]
        exact ⟨fun ⟨hx, hxI⟩ ↦ hx.elim id fun hxC ↦ (Finset.disjoint_left.mp hdisjCI hxC hxI).elim,
          fun hxE ↦ ⟨Or.inl hxE, hEI hxE⟩⟩
    rw [heq, card_image_of_injOn, card_powersetCard, card_sdiff_of_subset (subset_univ I),
      card_univ, Fintype.card_fin]
    intro C₁ hC₁ C₂ hC₂ hU
    have hd₁ : Disjoint E C₁ := disjoint_sdiff_self_right.mono hEI (mem_powersetCard.mp hC₁).1
    have hd₂ : Disjoint E C₂ := disjoint_sdiff_self_right.mono hEI (mem_powersetCard.mp hC₂).1
    dsimp only at hU; rw [← union_sdiff_cancel_left hd₁, ← union_sdiff_cancel_left hd₂, hU]
  · rw [ite_eq_right haE]
    have hemp : sliceFamily ℱ a = ∅ := by
      rw [eq_empty_iff_forall_notMem]; intro A hA
      rw [mem_sliceFamily, mem_filter] at hA
      exact haE ((card_le_card (hA.1.2 ▸ inter_subset_left)).trans_eq hA.2)
    rw [hemp, card_empty]

/-- Exact cardinality of `M2Family n R K`. -/
theorem card_M2Family (n : ℕ) (R : Finset ℕ) (K : Finset (Fin n)) :
    #(M2Family n R K) = ∑ b ∈ R, if #K ≤ b then (n - #K).choose (b - #K) else 0 := by
  have heq : M2Family n R K = (uniformFamily n R).filter fun B ↦ B ∩ K = K := by
    ext B; simp only [mem_M2Family, mem_filter, mem_uniformFamily, inter_eq_right]
  rw [heq, card_filter_inter_eq R Subset.rfl]

/-- Guarded binomial form of `card_M2Family`. -/
theorem card_M2Family_eq_guardedChoose (n : ℕ) (R : Finset ℕ) (K : Finset (Fin n)) :
    #(M2Family n R K) = ∑ b ∈ R, guardedChoose (n - #K) ((b : ℤ) - #K) := by
  rw [card_M2Family]; exact sum_congr rfl fun b _ ↦ (guardedChoose_eq_ite (n - #K) #K b).symm

/-- Exact cardinality of `M2Init n k R` when `k ≤ n`. -/
theorem card_M2Init {n k : ℕ} (hk : k ≤ n) (R : Finset ℕ) :
    #(M2Init n k R) = ∑ b ∈ R, if k ≤ b then (n - k).choose (b - k) else 0 := by
  rw [M2Init_def, card_M2Family, card_finInitialSegment_of_le hk]

/-- Guarded binomial form of `card_M2Init` when `k ≤ n`. -/
theorem card_M2Init_eq_guardedChoose {n k : ℕ} (hk : k ≤ n) (R : Finset ℕ) :
    #(M2Init n k R) = ∑ b ∈ R, guardedChoose (n - k) ((b : ℤ) - k) := by
  rw [M2Init_def, card_M2Family_eq_guardedChoose, card_finInitialSegment_of_le hk]

/-- `M1Family n R₁ K` and `M2Family n R₂ K` are cross-intersecting for any `R₁, R₂, K`. -/
theorem crossIntersecting_M1Family_M2Family (n : ℕ) (R₁ R₂ : Finset ℕ) (K : Finset (Fin n)) :
    Set.CrossIntersecting (M1Family n R₁ K : Set (Finset (Fin n)))
      (M2Family n R₂ K : Set (Finset (Fin n))) := by
  intro A hA B hB
  rw [mem_coe, mem_M1Family] at hA; rw [mem_coe, mem_M2Family] at hB
  obtain ⟨x, hx⟩ := hA.2
  exact not_disjoint_iff.mpr ⟨x, (mem_inter.mp hx).1, hB.2 (mem_inter.mp hx).2⟩

/-- `M1Init n k R₁` and `M2Init n k R₂` are cross-intersecting for any `n, k, R₁, R₂`. -/
theorem crossIntersecting_M1Init_M2Init (n k : ℕ) (R₁ R₂ : Finset ℕ) :
    Set.CrossIntersecting (M1Init n k R₁ : Set (Finset (Fin n)))
      (M2Init n k R₂ : Set (Finset (Fin n))) :=
  crossIntersecting_M1Family_M2Family n R₁ R₂ (finInitialSegment n k)

end ExtremalFamilies

/-! ### 2. Permutation action on set families -/

section PermFamily

/-- Permutation action `permFamily π ℱ = ℱ.image (Finset.image π)` on set families. -/
def permFamily {n : ℕ} (π : Equiv.Perm (Fin n)) (ℱ : Finset (Finset (Fin n))) :
    Finset (Finset (Fin n)) := ℱ.image (Finset.image π)

/-- Definitional unfolding of `permFamily`. -/
theorem permFamily_def {n : ℕ} (π : Equiv.Perm (Fin n)) (ℱ : Finset (Finset (Fin n))) :
    permFamily π ℱ = ℱ.image (Finset.image π) := by rfl

private lemma image_perm_inj {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Function.Injective (Finset.image π : Finset (Fin n) → Finset (Fin n)) :=
  Finset.image_injective π.injective
private lemma image_perm_symm_cancel {n : ℕ} (π : Equiv.Perm (Fin n)) (A : Finset (Fin n)) :
    (A.image π).image π.symm = A := by ext x; simp
private lemma image_symm_perm_cancel {n : ℕ} (π : Equiv.Perm (Fin n)) (B : Finset (Fin n)) :
    (B.image π.symm).image π = B := by ext x; simp

/-- Membership characterization for `permFamily`. -/
@[simp, grind =] theorem mem_permFamily {n : ℕ} {π : Equiv.Perm (Fin n)}
    {ℱ : Finset (Finset (Fin n))} {B : Finset (Fin n)} :
    B ∈ permFamily π ℱ ↔ B.image π.symm ∈ ℱ := by
  rw [permFamily_def, mem_image]
  exact ⟨fun ⟨A, hA, hAB⟩ ↦ by rwa [← hAB, image_perm_symm_cancel],
    fun hB ↦ ⟨B.image π.symm, hB, image_symm_perm_cancel π B⟩⟩

/-- Direct image membership in `permFamily`. -/
theorem image_mem_permFamily {n : ℕ} (π : Equiv.Perm (Fin n))
    {ℱ : Finset (Finset (Fin n))} {A : Finset (Fin n)} :
    A.image π ∈ permFamily π ℱ ↔ A ∈ ℱ := by rw [mem_permFamily, image_perm_symm_cancel]

/-- `permFamily π ∅ = ∅`. -/
@[simp] theorem permFamily_empty {n : ℕ} (π : Equiv.Perm (Fin n)) :
    permFamily π (∅ : Finset (Finset (Fin n))) = ∅ := by ext B; simp

/-- `permFamily π {A} = {A.image π}`. -/
@[simp] theorem permFamily_singleton {n : ℕ} (π : Equiv.Perm (Fin n)) (A : Finset (Fin n)) :
    permFamily π ({A} : Finset (Finset (Fin n))) = {A.image π} := by
  rw [permFamily_def, image_singleton]

/-- `permFamily π (insert A ℱ) = insert (A.image π) (permFamily π ℱ)`. -/
@[simp] theorem permFamily_insert {n : ℕ} (π : Equiv.Perm (Fin n)) (A : Finset (Fin n))
    (ℱ : Finset (Finset (Fin n))) : permFamily π (insert A ℱ) =
      insert (A.image π) (permFamily π ℱ) := by rw [permFamily_def, image_insert, permFamily_def]

/-- `permFamily π (ℱ₁ ∪ ℱ₂) = permFamily π ℱ₁ ∪ permFamily π ℱ₂`. -/
@[simp] theorem permFamily_union {n : ℕ} (π : Equiv.Perm (Fin n))
    (ℱ₁ ℱ₂ : Finset (Finset (Fin n))) : permFamily π (ℱ₁ ∪ ℱ₂) =
      permFamily π ℱ₁ ∪ permFamily π ℱ₂ := by
  rw [permFamily_def, image_union, permFamily_def, permFamily_def]

/-- `permFamily 1 ℱ = ℱ`. -/
@[simp] theorem permFamily_one {n : ℕ} (ℱ : Finset (Finset (Fin n))) :
    permFamily (1 : Equiv.Perm (Fin n)) ℱ = ℱ := by
  ext B; rw [mem_permFamily]; have h1 : (1 : Equiv.Perm (Fin n)).symm = 1 := rfl; rw [h1]; simp

/-- Multiplicativity of `permFamily`. -/
@[simp] theorem permFamily_mul {n : ℕ} (π₁ π₂ : Equiv.Perm (Fin n))
    (ℱ : Finset (Finset (Fin n))) :
    permFamily (π₁ * π₂) ℱ = permFamily π₁ (permFamily π₂ ℱ) := by
  ext B; rw [mem_permFamily, mem_permFamily, mem_permFamily]
  have heq : B.image (π₁ * π₂).symm = (B.image π₁.symm).image π₂.symm := by
    ext x; simp only [mem_image]
    refine ⟨fun ⟨y, hy, hyx⟩ ↦ ⟨π₁.symm y, ⟨y, hy, rfl⟩, hyx⟩, fun ⟨z, ⟨y, hy, hyz⟩, hzx⟩ ↦ ?_⟩
    subst hyz; exact ⟨y, hy, hzx⟩
  rw [heq]

/-- Left inverse cancellation for `permFamily`. -/
@[simp] theorem permFamily_symm_permFamily {n : ℕ} (π : Equiv.Perm (Fin n))
    (ℱ : Finset (Finset (Fin n))) : permFamily π.symm (permFamily π ℱ) = ℱ := by
  ext B; rw [mem_permFamily]; simp only [Equiv.symm_symm]; exact image_mem_permFamily π

/-- Right inverse cancellation for `permFamily`. -/
@[simp] theorem permFamily_permFamily_symm {n : ℕ} (π : Equiv.Perm (Fin n))
    (ℱ : Finset (Finset (Fin n))) : permFamily π (permFamily π.symm ℱ) = ℱ := by
  ext B; rw [mem_permFamily, mem_permFamily, Equiv.symm_symm, image_symm_perm_cancel]

/-- Permutation action preserves family cardinality. -/
@[simp] theorem card_permFamily {n : ℕ} (π : Equiv.Perm (Fin n)) (ℱ : Finset (Finset (Fin n))) :
    #(permFamily π ℱ) = #ℱ := card_image_of_injective ℱ (image_perm_inj π)

/-- Permutation action preserves and reflects inclusion. -/
@[simp] theorem permFamily_subset_permFamily {n : ℕ} (π : Equiv.Perm (Fin n))
    {ℱ₁ ℱ₂ : Finset (Finset (Fin n))} : permFamily π ℱ₁ ⊆ permFamily π ℱ₂ ↔ ℱ₁ ⊆ ℱ₂ :=
  image_subset_image_iff (image_perm_inj π)

/-- Permutation action preserves `uniformFamily n R`. -/
@[simp] theorem permFamily_uniformFamily {n : ℕ} (π : Equiv.Perm (Fin n)) (R : Finset ℕ) :
    permFamily π (uniformFamily n R) = uniformFamily n R := by
  ext B; rw [mem_permFamily, mem_uniformFamily, mem_uniformFamily,
    card_image_of_injective B π.symm.injective]

/-- Permutation action commutes with `sliceFamily`. -/
@[simp] theorem permFamily_sliceFamily {n : ℕ} (π : Equiv.Perm (Fin n))
    (ℱ : Finset (Finset (Fin n))) (r : ℕ) :
    permFamily π (sliceFamily ℱ r) = sliceFamily (permFamily π ℱ) r := by
  ext B; simp only [mem_permFamily, mem_sliceFamily, card_image_of_injective B π.symm.injective]

/-- Permutation action preserves and reflects `Set.CrossIntersecting`. -/
@[simp] theorem crossIntersecting_permFamily {n : ℕ} (π : Equiv.Perm (Fin n))
    {ℱ₁ ℱ₂ : Finset (Finset (Fin n))} :
    Set.CrossIntersecting (permFamily π ℱ₁ : Set (Finset (Fin n)))
        (permFamily π ℱ₂ : Set (Finset (Fin n))) ↔
      Set.CrossIntersecting (ℱ₁ : Set (Finset (Fin n))) (ℱ₂ : Set (Finset (Fin n))) := by
  refine ⟨fun h A hA B hB hdisj ↦ ?_, fun h A hA B hB hdisj ↦ ?_⟩
  · refine h (mem_coe.mpr ((image_mem_permFamily π).mpr hA))
      (mem_coe.mpr ((image_mem_permFamily π).mpr hB)) (disjoint_left.mpr fun y hyA hyB ↦ ?_)
    rcases mem_image.mp hyA with ⟨x₁, hx₁, rfl⟩
    rcases mem_image.mp hyB with ⟨x₂, hx₂, heq⟩
    exact disjoint_left.mp hdisj hx₁ (π.injective heq ▸ hx₂)
  · rw [mem_coe, mem_permFamily] at hA hB
    refine h hA hB (disjoint_left.mpr fun x hxA hxB ↦ ?_)
    rcases mem_image.mp hxA with ⟨y₁, hy₁, rfl⟩
    rcases mem_image.mp hxB with ⟨y₂, hy₂, heq⟩
    exact disjoint_left.mp hdisj hy₁ (π.symm.injective heq ▸ hy₂)

/-- Permutation action preserves and reflects `IsCrossIntersectingSeq`. -/
@[simp] theorem isCrossIntersectingSeq_permFamily {m n : ℕ} (π : Equiv.Perm (Fin n))
    (ℱ : Fin m → Finset (Finset (Fin n))) :
    IsCrossIntersectingSeq (fun i ↦ permFamily π (ℱ i)) ↔ IsCrossIntersectingSeq ℱ := by
  simp [isCrossIntersectingSeq_iff]

/-- Permutation action preserves and reflects `IsNonemptyCrossIntersecting`. -/
@[simp] theorem isNonemptyCrossIntersecting_permFamily {m n : ℕ} (π : Equiv.Perm (Fin n))
    (R : Fin m → Finset ℕ) (ℱ : Fin m → Finset (Finset (Fin n))) :
    IsNonemptyCrossIntersecting R (fun i ↦ permFamily π (ℱ i)) ↔
      IsNonemptyCrossIntersecting R ℱ := by
  rw [isNonemptyCrossIntersecting_iff, isNonemptyCrossIntersecting_iff]
  refine and_congr ?_ (and_congr ?_ (isCrossIntersectingSeq_permFamily π ℱ))
  · refine forall_congr' fun i ↦ ?_
    conv_lhs => rw [← permFamily_uniformFamily π (R i)]
    exact permFamily_subset_permFamily π
  · refine forall_congr' fun i ↦ ?_; rw [← card_pos, ← card_pos, card_permFamily]

/-- Action of `permFamily π` on `starFamilyAt n R x`. -/
theorem permFamily_starFamilyAt {n : ℕ} (π : Equiv.Perm (Fin n)) (R : Finset ℕ) (x : Fin n) :
    permFamily π (starFamilyAt n R x) = starFamilyAt n R (π x) := by
  ext B; rw [mem_permFamily, mem_starFamilyAt, mem_starFamilyAt,
    card_image_of_injective B π.symm.injective]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ mem_image.mpr ⟨π x, h, π.symm_apply_apply x⟩⟩
  rcases mem_image.mp h with ⟨y, hy, hyx⟩
  have hpi : y = π x := by rw [← hyx, π.apply_symm_apply]
  rwa [← hpi]

/-- Action of `permFamily π` on `M1Family n R K`. -/
theorem permFamily_M1Family {n : ℕ} (π : Equiv.Perm (Fin n)) (R : Finset ℕ)
    (K : Finset (Fin n)) : permFamily π (M1Family n R K) = M1Family n R (K.image π) := by
  ext B; rw [mem_permFamily, mem_M1Family, mem_M1Family, card_image_of_injective B π.symm.injective]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨x, hx⟩; rcases mem_image.mp (mem_inter.mp hx).1 with ⟨y, hyB, rfl⟩
    exact ⟨y, mem_inter.mpr ⟨hyB, mem_image.mpr ⟨π.symm y, (mem_inter.mp hx).2,
      π.apply_symm_apply y⟩⟩⟩
  · rintro ⟨y, hy⟩; rcases mem_image.mp (mem_inter.mp hy).2 with ⟨x, hxK, rfl⟩
    exact ⟨x, mem_inter.mpr ⟨mem_image.mpr ⟨π x, (mem_inter.mp hy).1, π.symm_apply_apply x⟩, hxK⟩⟩

/-- Action of `permFamily π` on `M2Family n R K`. -/
theorem permFamily_M2Family {n : ℕ} (π : Equiv.Perm (Fin n)) (R : Finset ℕ)
    (K : Finset (Fin n)) : permFamily π (M2Family n R K) = M2Family n R (K.image π) := by
  ext B; rw [mem_permFamily, mem_M2Family, mem_M2Family, card_image_of_injective B π.symm.injective]
  refine and_congr_right fun _ ↦ ⟨fun h y hy ↦ ?_, fun h x hx ↦ ?_⟩
  · rcases mem_image.mp hy with ⟨x, hx, rfl⟩
    rcases mem_image.mp (h hx) with ⟨z, hzB, hzx⟩
    have hpi : z = π x := by rw [← hzx, π.apply_symm_apply]
    rwa [← hpi]
  · exact mem_image.mpr ⟨π x, h (mem_image_of_mem π hx), π.symm_apply_apply x⟩

end PermFamily

end Papers.arxiv_2411_18426
end
