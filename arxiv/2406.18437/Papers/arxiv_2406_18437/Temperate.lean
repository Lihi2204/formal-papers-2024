module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Petr, Pavel Turek, "Towards
   odd-sunflowers: Temperate families and lightnings", arXiv:2406.18437,
   https://arxiv.org/abs/2406.18437, DOI: https://doi.org/10.1016/j.jcta.2025.106133. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SetFamily.LayerShadow
public import PaperLib.Combinatorics.SetFamily.Sperner
public import Mathlib.Combinatorics.SetFamily.Intersecting

import Mathlib.Data.Nat.Choose.Sum

/-!
# Temperate Set Families, Extremal Quantities, Lightnings, and the Even Conjecture

This module formalizes the core definitions and Section 1 structural properties introduced in
Jan Petr and Pavel Turek, *Towards odd-sunflowers: temperate families and lightnings*
(`arXiv:2406.18437`, `main.tex`, lines 89–104 and 145–154):

1. **`t`-temperate predicate and basic closure properties**: `IsTemperate ℱ t` bounds the downward
   inclusion degree `Finset.layerSubDeg ℱ A` of every member `A ∈ ℱ` by
   `∑ j ∈ range (t + 1), (#A).choose j`. We establish small-set automaticity (`#A ≤ t`), parameter
   monotonicity, hereditary closure (`subset`, `erase`, `sdiff`), invariance under embeddings and
   equivalences, the `t = 0` antichain equivalence (`isTemperate_zero_iff_isAntichain`), the `t = 1`
   linear bound (`isTemperate_one_iff`), `t`-temperateness of antichains (`t ≥ 0`), chains
   (`t ≥ 1`), and unions of `t + 1` consecutive hypercube layers (including `middleLayers (t + 1)`).
2. **Extremal quantities (`qu:nintersecting`, `qu:intersecting`)**: `temperateMax n t` and
   `intersectingTemperateMax n`, with general `[Fintype α]` upper-bound, equivalence, and attainment
   APIs.
3. **Lightning families and Conjecture `conj:intersecting-even`**: `lightningFamily x₀ k` and the
   open even-`n` conjecture `IntersectingTemperateEvenConjecture` (and pointwise
   `IntersectingTemperateEvenConjectureAt`), defined strictly as `Prop` predicates.
4. **Separation witnesses**: concrete `[Nontrivial]` positive and negative witnesses on `Fin 3` for
   `IsTemperate _ 0`, `IsTemperate _ 1`, and `IsTemperate _ 2`.

## Main declarations

- `IsTemperate`, `isTemperate_def`, `isTemperate_iff`, `isTemperate_iff_card_filter`,
  `layerSubDeg_le_sum_choose_of_card_le`, `isTemperate_empty`, `isTemperate_singleton`,
  `IsTemperate.mono`, `IsTemperate.subset`, `IsTemperate.erase`, `IsTemperate.sdiff`,
  `isTemperate_map_iff`, `IsTemperate.image_map`, `isTemperate_image_equiv`,
  `isTemperate_zero_iff_isAntichain`, `isTemperate_of_isAntichain`, `isTemperate_one_iff`,
  `isTemperate_of_isChain`, `isTemperate_of_card_mem_Icc`, `isTemperate_filter_card_mem_Icc`,
  `isTemperate_middleLayers`.
- `temperateMax`, `temperateMax_def`, `le_temperateMax_of_isTemperate`, `temperateMax_le_iff`,
  `exists_card_eq_temperateMax`, `intersectingTemperateMax`, `intersectingTemperateMax_def`,
  `le_intersectingTemperateMax_of_intersecting_isTemperate`, `intersectingTemperateMax_le_iff`,
  `exists_card_eq_intersectingTemperateMax`, `intersectingTemperateMax_zero`.
- `lightningFamily`, `lightningFamily_def`, `mem_lightningFamily`,
  `IntersectingTemperateEvenConjectureAt`, `IntersectingTemperateEvenConjecture`,
  `intersectingTemperateEvenConjectureAt_def`, `intersectingTemperateEvenConjecture_def`,
  `intersectingTemperateEvenConjecture_iff`.
- `exists_nontrivial_isTemperate_witnesses_fin_three`.

## Source correspondence

From `main.tex` (`arXiv:2406.18437`):

- Section 1 (`lines 89–95`): `IsTemperate`, `isTemperate_one_iff`,
  `layerSubDeg_le_sum_choose_of_card_le`, `isTemperate_zero_iff_isAntichain`,
  `isTemperate_of_isAntichain`, `isTemperate_of_isChain`, `isTemperate_of_card_mem_Icc`,
  `isTemperate_filter_card_mem_Icc`, `isTemperate_middleLayers`.
- Section 1 (`lines 98–104`, , ):
  `temperateMax`, `intersectingTemperateMax`.
- Subsection 1.1 (`lines 145–154`,  and lightnings):
  `lightningFamily`, `IntersectingTemperateEvenConjectureAt`,
  `IntersectingTemperateEvenConjecture`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_18437

open Finset Nat

/-! ### 1. `t`-temperate set families and closure properties -/

section IsTemperate

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- A finite set family `ℱ` is *`t`-temperate* if every member `A ∈ ℱ` contains at most
`∑ j ∈ range (t + 1), (#A).choose j` subsets belonging to `ℱ` (including `A` itself). -/
def IsTemperate (ℱ : Finset (Finset α)) (t : ℕ) : Prop :=
  ∀ A ∈ ℱ, layerSubDeg ℱ A ≤ ∑ j ∈ range (t + 1), (#A).choose j

/-- Definitional unfolding of `IsTemperate`. -/
theorem isTemperate_def (ℱ : Finset (Finset α)) (t : ℕ) :
    IsTemperate ℱ t = ∀ A ∈ ℱ, layerSubDeg ℱ A ≤ ∑ j ∈ range (t + 1), (#A).choose j :=
  rfl

/-- Equivalence unfolding of `IsTemperate`. -/
@[grind =]
theorem isTemperate_iff {ℱ : Finset (Finset α)} {t : ℕ} :
    IsTemperate ℱ t ↔ ∀ A ∈ ℱ, layerSubDeg ℱ A ≤ ∑ j ∈ range (t + 1), (#A).choose j :=
  Iff.rfl

/-- Unfolding `IsTemperate` directly in terms of `(ℱ.filter (· ⊆ A)).card`. -/
theorem isTemperate_iff_card_filter {ℱ : Finset (Finset α)} {t : ℕ} :
    IsTemperate ℱ t ↔
      ∀ A ∈ ℱ, (ℱ.filter (· ⊆ A)).card ≤ ∑ j ∈ range (t + 1), (#A).choose j := by
  simp only [isTemperate_iff, layerSubDeg_def]

/-- Small-set automaticity: whenever `#A ≤ t`, the downward inclusion degree `layerSubDeg ℱ A` is
bounded by `∑ j ∈ range (t + 1), (#A).choose j` for every finite family `ℱ`. -/
theorem layerSubDeg_le_sum_choose_of_card_le (ℱ : Finset (Finset α)) {A : Finset α} {t : ℕ}
    (hA : #A ≤ t) :
    layerSubDeg ℱ A ≤ ∑ j ∈ range (t + 1), (#A).choose j := by
  have hpow : (ℱ.filter (· ⊆ A)).card ≤ #(A.powerset) :=
    card_le_card fun B hB ↦ mem_powerset.mpr (mem_filter.mp hB).2
  calc layerSubDeg ℱ A
      ≤ #(A.powerset) := by rwa [layerSubDeg_def]
    _ = 2 ^ #A := card_powerset A
    _ = ∑ j ∈ range (#A + 1), (#A).choose j := (Nat.sum_range_choose #A).symm
    _ ≤ ∑ j ∈ range (t + 1), (#A).choose j :=
        sum_le_sum_of_subset (range_mono (Nat.add_le_add_right hA 1))

/-- The empty family is `t`-temperate for every `t : ℕ`. -/
@[simp, grind ←]
theorem isTemperate_empty (t : ℕ) : IsTemperate (∅ : Finset (Finset α)) t := by
  rw [isTemperate_iff]
  simp

/-- Any singleton family `{A}` is `t`-temperate for every `t : ℕ`. -/
@[simp, grind ←]
theorem isTemperate_singleton (A : Finset α) (t : ℕ) :
    IsTemperate ({A} : Finset (Finset α)) t := by
  rw [isTemperate_iff]
  intro B hB
  rw [mem_singleton.mp hB, layerSubDeg_singleton, ite_eq_left Subset.rfl]
  have h0 : 0 ∈ range (t + 1) := mem_range.mpr (Nat.succ_pos t)
  have hle : (#A).choose 0 ≤ ∑ j ∈ range (t + 1), (#A).choose j :=
    single_le_sum (fun _ _ ↦ Nat.zero_le _) h0
  rwa [Nat.choose_zero_right] at hle

/-- Monotonicity of `IsTemperate` in the parameter `t`. -/
theorem IsTemperate.mono {ℱ : Finset (Finset α)} {t s : ℕ} (hℱ : IsTemperate ℱ t) (hts : t ≤ s) :
    IsTemperate ℱ s := fun A hA ↦
  (hℱ A hA).trans (sum_le_sum_of_subset (range_mono (Nat.add_le_add_right hts 1)))

/-- Hereditary closure: any subfamily `𝒢 ⊆ ℱ` of a `t`-temperate family is `t`-temperate. -/
theorem IsTemperate.subset {ℱ 𝒢 : Finset (Finset α)} {t : ℕ} (hℱ : IsTemperate ℱ t)
    (h𝒢 : 𝒢 ⊆ ℱ) : IsTemperate 𝒢 t := fun A hA ↦
  (layerSubDeg_mono h𝒢 A).trans (hℱ A (h𝒢 hA))

/-- Removing an element from a `t`-temperate family preserves `t`-temperateness. -/
theorem IsTemperate.erase {ℱ : Finset (Finset α)} {t : ℕ} (hℱ : IsTemperate ℱ t) (C : Finset α) :
    IsTemperate (ℱ.erase C) t :=
  hℱ.subset (erase_subset C ℱ)

/-- Set difference preserves `t`-temperateness. -/
theorem IsTemperate.sdiff {ℱ ℋ : Finset (Finset α)} {t : ℕ} (hℱ : IsTemperate ℱ t) :
    IsTemperate (ℱ \ ℋ) t :=
  hℱ.subset sdiff_subset

/-- Transport of `IsTemperate` along an injection `ι : α ↪ β`. -/
@[simp]
theorem isTemperate_map_iff {ℱ : Finset (Finset α)} {t : ℕ} (ι : α ↪ β) :
    IsTemperate (ℱ.image (·.map ι)) t ↔ IsTemperate ℱ t := by
  have hdeg : ∀ A : Finset α, layerSubDeg (ℱ.image (·.map ι)) (A.map ι) = layerSubDeg ℱ A := by
    intro A
    symm
    rw [layerSubDeg_def, layerSubDeg_def]
    refine card_bij (fun B _ ↦ B.map ι) ?_ (fun _ _ _ _ h ↦ Finset.map_inj.mp h) ?_
    · intro B hB
      rw [mem_filter] at hB ⊢
      exact ⟨mem_image_of_mem _ hB.1, map_subset_map.mpr hB.2⟩
    · intro C hC
      rw [mem_filter, mem_image] at hC
      obtain ⟨⟨B, hB, rfl⟩, hsub⟩ := hC
      exact ⟨B, mem_filter.mpr ⟨hB, map_subset_map.mp hsub⟩, rfl⟩
  simp only [isTemperate_iff, mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    hdeg, card_map]

/-- Forward transport of `IsTemperate` along an injection `ι : α ↪ β`. -/
theorem IsTemperate.image_map {ℱ : Finset (Finset α)} {t : ℕ} (hℱ : IsTemperate ℱ t)
    (ι : α ↪ β) : IsTemperate (ℱ.image (·.map ι)) t :=
  (isTemperate_map_iff ι).mpr hℱ

/-- Equivalence invariance of `IsTemperate` along `e : α ≃ β`. -/
theorem isTemperate_image_equiv {ℱ : Finset (Finset α)} {t : ℕ} (e : α ≃ β) :
    IsTemperate (ℱ.image (·.map e.toEmbedding)) t ↔ IsTemperate ℱ t :=
  isTemperate_map_iff e.toEmbedding

/-- A family `ℱ` is `0`-temperate if and only if `ℱ` is an antichain under `⊆`. -/
theorem isTemperate_zero_iff_isAntichain {ℱ : Finset (Finset α)} :
    IsTemperate ℱ 0 ↔ IsAntichain (· ⊆ ·) (ℱ : Set (Finset α)) := by
  rw [isTemperate_iff_card_filter]
  refine ⟨fun h B hB A hA hne hBA ↦ ?_, fun h A hA ↦ ?_⟩
  · have hcard : (ℱ.filter (· ⊆ A)).card ≤ 1 := by
      simpa using h A hA
    have hpair : {B, A} ⊆ ℱ.filter (· ⊆ A) := by
      intro X hX
      rw [mem_insert, mem_singleton] at hX
      rcases hX with rfl | rfl
      · exact mem_filter.mpr ⟨hB, hBA⟩
      · exact mem_filter.mpr ⟨hA, Subset.rfl⟩
    have h2 : 2 ≤ (ℱ.filter (· ⊆ A)).card := by
      simpa [card_pair hne] using card_le_card hpair
    omega
  · have hsub : ℱ.filter (· ⊆ A) ⊆ {A} := by
      intro B hB
      rw [mem_filter] at hB
      rw [mem_singleton]
      by_contra hne
      exact h hB.1 hA hne hB.2
    exact (card_le_card hsub).trans (by simp)

/-- Every antichain under `⊆` is `t`-temperate for all `t : ℕ`. -/
theorem isTemperate_of_isAntichain {ℱ : Finset (Finset α)}
    (hℱ : IsAntichain (· ⊆ ·) (ℱ : Set (Finset α))) (t : ℕ) : IsTemperate ℱ t :=
  (isTemperate_zero_iff_isAntichain.mpr hℱ).mono (Nat.zero_le t)

/-- Linear characterization of `1`-temperate (simply *temperate*) families: every `A ∈ ℱ` satisfies
`layerSubDeg ℱ A ≤ #A + 1`. -/
theorem isTemperate_one_iff {ℱ : Finset (Finset α)} :
    IsTemperate ℱ 1 ↔ ∀ A ∈ ℱ, layerSubDeg ℱ A ≤ #A + 1 := by
  simp only [isTemperate_iff, sum_range_succ, range_one, sum_singleton, Nat.choose_zero_right,
    Nat.choose_one_right, add_comm 1]

/-- Every chain under `⊆` is `t`-temperate whenever `1 ≤ t`. -/
theorem isTemperate_of_isChain {ℱ : Finset (Finset α)}
    (hℱ : IsChain (· ⊆ ·) (ℱ : Set (Finset α))) {t : ℕ} (ht : 1 ≤ t) : IsTemperate ℱ t := by
  refine (isTemperate_one_iff.mpr fun A hA ↦ ?_).mono ht
  rw [layerSubDeg_def]
  have hinj : Set.InjOn Finset.card (ℱ.filter (· ⊆ A) : Set (Finset α)) := by
    intro B₁ hB₁ B₂ hB₂ hcard
    rw [mem_coe, mem_filter] at hB₁ hB₂
    rcases hℱ.total hB₁.1 hB₂.1 with h12 | h21
    · exact eq_of_subset_of_card_le h12 hcard.ge
    · exact (eq_of_subset_of_card_le h21 hcard.le).symm
  have himg : (ℱ.filter (· ⊆ A)).image Finset.card ⊆ range (#A + 1) := by
    intro k hk
    obtain ⟨B, hB, rfl⟩ := mem_image.mp hk
    exact mem_range_succ_iff.mpr (card_le_card (mem_filter.mp hB).2)
  calc (ℱ.filter (· ⊆ A)).card
      = #((ℱ.filter (· ⊆ A)).image Finset.card) := (card_image_of_injOn hinj).symm
    _ ≤ #(range (#A + 1)) := card_le_card himg
    _ = #A + 1 := card_range (#A + 1)

/-- Any family supported on `t + 1` consecutive cardinality layers `[l, l + t]` is `t`-temperate. -/
theorem isTemperate_of_card_mem_Icc {ℱ : Finset (Finset α)} {l t : ℕ}
    (hℱ : ∀ A ∈ ℱ, l ≤ #A ∧ #A ≤ l + t) : IsTemperate ℱ t := by
  rw [isTemperate_iff_card_filter]
  intro A hA
  have hA_bounds := hℱ A hA
  let target : Finset (Finset α) := (range (t + 1)).biUnion fun j ↦ A.powersetCard j
  have htarget_card : #target = ∑ j ∈ range (t + 1), (#A).choose j := by
    rw [card_biUnion (A.pairwise_disjoint_powersetCard.set_pairwise _)]
    exact sum_congr rfl fun j _ ↦ card_powersetCard j A
  rw [← htarget_card]
  have hinj : Set.InjOn (fun B ↦ A \ B) (ℱ.filter (· ⊆ A) : Set (Finset α)) := by
    intro B₁ hB₁ B₂ hB₂ heq
    dsimp only at heq
    rw [mem_coe, mem_filter] at hB₁ hB₂
    rw [← Finset.sdiff_sdiff_eq_self hB₁.2, heq, Finset.sdiff_sdiff_eq_self hB₂.2]
  have himg : (ℱ.filter (· ⊆ A)).image (fun B ↦ A \ B) ⊆ target := by
    intro C hC
    obtain ⟨B, hB, rfl⟩ := mem_image.mp hC
    rw [mem_filter] at hB
    have hB_bounds := hℱ B hB.1
    refine mem_biUnion.mpr ⟨#(A \ B), mem_range.mpr ?_, mem_powersetCard.mpr ⟨sdiff_subset, rfl⟩⟩
    rw [card_sdiff_of_subset hB.2]
    omega
  calc (ℱ.filter (· ⊆ A)).card
      = #((ℱ.filter (· ⊆ A)).image fun B ↦ A \ B) := (card_image_of_injOn hinj).symm
    _ ≤ #target := card_le_card himg

/-- The union of `t + 1` consecutive layers `{A ∈ X.powerset | l ≤ #A ∧ #A ≤ l + t}` of a finite set
`X` is `t`-temperate. -/
theorem isTemperate_filter_card_mem_Icc (X : Finset α) (l t : ℕ) :
    IsTemperate (X.powerset.filter fun A ↦ l ≤ #A ∧ #A ≤ l + t) t :=
  isTemperate_of_card_mem_Icc fun _ hA ↦ (mem_filter.mp hA).2

/-- The middle `(t + 1)`-layer family `middleLayers (t + 1) X` is `t`-temperate for every finite set
`X` and every `t : ℕ`. -/
theorem isTemperate_middleLayers (t : ℕ) (X : Finset α) :
    IsTemperate (middleLayers (t + 1) X) t := by
  refine isTemperate_of_card_mem_Icc (l := (#X + 1 - (t + 1)) / 2) fun A hA ↦ ?_
  rw [mem_middleLayers, mem_middleLayerIndices] at hA
  have hmin : min (t + 1) (#X + 1) ≤ t + 1 := Nat.min_le_left _ _
  omega

end IsTemperate

/-! ### 2. Extremal quantities, lightning families, and the even-`n` conjecture -/

section ExtremalAndConjecture

private lemma mem_filter_classical {γ : Type*} {s : Finset γ} {p : γ → Prop} {x : γ} :
    x ∈ @Finset.filter _ p (Classical.decPred _) s ↔ x ∈ s ∧ p x :=
  @mem_filter _ p (Classical.decPred _) s x

private lemma sup_le_classical {γ : Type*} {s : Finset γ} {p : γ → Prop} {f : γ → ℕ} {m : ℕ} :
    (@Finset.filter _ p (Classical.decPred _) s).sup f ≤ m ↔ ∀ x ∈ s, p x → f x ≤ m := by
  rw [Finset.sup_le_iff]
  refine ⟨fun h x hx hp ↦ h x (mem_filter_classical.mpr ⟨hx, hp⟩), fun h x hx ↦ ?_⟩
  obtain ⟨hxs, hxp⟩ := mem_filter_classical.mp hx
  exact h x hxs hxp

private lemma intersecting_image_equiv {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) {ℱ : Finset (Finset α)} :
    ((ℱ.image (·.map e.toEmbedding) : Finset (Finset β)) : Set (Finset β)).Intersecting ↔
      (ℱ : Set (Finset α)).Intersecting := by
  refine ⟨fun h A hA B hB ↦ ?_, fun h A' hA' B' hB' ↦ ?_⟩
  · simpa [Finset.disjoint_map] using
      h (mem_coe.mpr (mem_image_of_mem _ hA)) (mem_coe.mpr (mem_image_of_mem _ hB))
  · obtain ⟨A, hA, rfl⟩ := mem_image.mp (mem_coe.mp hA')
    obtain ⟨B, hB, rfl⟩ := mem_image.mp (mem_coe.mp hB')
    rw [Finset.disjoint_map]; exact h hA hB

/-- Maximum cardinality of a `t`-temperate family of subsets of `Fin n`. -/
noncomputable def temperateMax (n t : ℕ) : ℕ :=
  (@Finset.filter _ (fun ℱ : Finset (Finset (Fin n)) ↦ IsTemperate ℱ t)
    (Classical.decPred _) (univ : Finset (Finset (Fin n))).powerset).sup Finset.card

/-- Definitional unfolding of `temperateMax`. -/
theorem temperateMax_def (n t : ℕ) :
    temperateMax n t =
      (@Finset.filter _ (fun ℱ : Finset (Finset (Fin n)) ↦ IsTemperate ℱ t)
        (Classical.decPred _) (univ : Finset (Finset (Fin n))).powerset).sup Finset.card :=
  rfl

/-- Every `t`-temperate family `ℱ` on a finite type `α` of cardinality `n` satisfies
`#ℱ ≤ temperateMax n t`. -/
theorem le_temperateMax_of_isTemperate {α : Type*} [Fintype α] [DecidableEq α] {n t : ℕ}
    (hn : Fintype.card α = n) {ℱ : Finset (Finset α)} (hℱ : IsTemperate ℱ t) :
    #ℱ ≤ temperateMax n t := by
  let e : α ≃ Fin n := Fintype.equivFinOfCardEq hn
  let ℱ' : Finset (Finset (Fin n)) := ℱ.image (·.map e.toEmbedding)
  have hℱ' : IsTemperate ℱ' t := (isTemperate_image_equiv e).mpr hℱ
  have hcard : #ℱ' = #ℱ := card_image_of_injective ℱ (map_injective e.toEmbedding)
  rw [← hcard, temperateMax_def]
  exact le_sup (mem_filter_classical.mpr ⟨mem_powerset.mpr (subset_univ ℱ'), hℱ'⟩)

/-- Upper-bound characterization of `temperateMax`: `temperateMax n t ≤ m` iff every
`t`-temperate family on `Fin n` has cardinality at most `m`. -/
theorem temperateMax_le_iff {n t m : ℕ} :
    temperateMax n t ≤ m ↔
      ∀ ℱ : Finset (Finset (Fin n)), IsTemperate ℱ t → #ℱ ≤ m := by
  rw [temperateMax_def, sup_le_classical]
  exact ⟨fun h ℱ hℱ ↦ h ℱ (mem_powerset.mpr (subset_univ ℱ)) hℱ,
    fun h ℱ _ hℱ ↦ h ℱ hℱ⟩

/-- There exists a `t`-temperate family on `Fin n` attaining cardinality `temperateMax n t`. -/
theorem exists_card_eq_temperateMax (n t : ℕ) :
    ∃ ℱ : Finset (Finset (Fin n)), IsTemperate ℱ t ∧ #ℱ = temperateMax n t := by
  let S := @Finset.filter _ (fun ℱ : Finset (Finset (Fin n)) ↦ IsTemperate ℱ t)
    (Classical.decPred _) (univ : Finset (Finset (Fin n))).powerset
  have hS_ne : S.Nonempty :=
    ⟨∅, mem_filter_classical.mpr ⟨empty_mem_powerset _, isTemperate_empty t⟩⟩
  obtain ⟨ℱ, hℱ, hsup⟩ := exists_mem_eq_sup S hS_ne Finset.card
  exact ⟨ℱ, (mem_filter_classical.mp hℱ).2, hsup.symm.trans (temperateMax_def n t).symm⟩

/-- Maximum cardinality of an intersecting `1`-temperate family of subsets of `Fin n`. -/
noncomputable def intersectingTemperateMax (n : ℕ) : ℕ :=
  (@Finset.filter _ (fun ℱ : Finset (Finset (Fin n)) ↦
      (ℱ : Set (Finset (Fin n))).Intersecting ∧ IsTemperate ℱ 1)
    (Classical.decPred _) (univ : Finset (Finset (Fin n))).powerset).sup Finset.card

/-- Definitional unfolding of `intersectingTemperateMax`. -/
theorem intersectingTemperateMax_def (n : ℕ) :
    intersectingTemperateMax n = (@Finset.filter _ (fun ℱ : Finset (Finset (Fin n)) ↦
      (ℱ : Set (Finset (Fin n))).Intersecting ∧ IsTemperate ℱ 1)
    (Classical.decPred _) (univ : Finset (Finset (Fin n))).powerset).sup Finset.card :=
  rfl

/-- Every intersecting `1`-temperate family on a finite type of cardinality `n` has size
`≤ intersectingTemperateMax n`. -/
theorem le_intersectingTemperateMax_of_intersecting_isTemperate {α : Type*} [Fintype α]
    [DecidableEq α] {n : ℕ} (hn : Fintype.card α = n) {ℱ : Finset (Finset α)}
    (hℱ_int : (ℱ : Set (Finset α)).Intersecting) (hℱ_temp : IsTemperate ℱ 1) :
    #ℱ ≤ intersectingTemperateMax n := by
  let e : α ≃ Fin n := Fintype.equivFinOfCardEq hn
  rw [← card_image_of_injective ℱ (map_injective e.toEmbedding), intersectingTemperateMax_def]
  exact le_sup (mem_filter_classical.mpr ⟨mem_powerset.mpr (subset_univ _),
    (intersecting_image_equiv e).mpr hℱ_int, (isTemperate_image_equiv e).mpr hℱ_temp⟩)

/-- Upper-bound characterization of `intersectingTemperateMax`. -/
theorem intersectingTemperateMax_le_iff {n m : ℕ} :
    intersectingTemperateMax n ≤ m ↔
      ∀ ℱ : Finset (Finset (Fin n)),
        (ℱ : Set (Finset (Fin n))).Intersecting → IsTemperate ℱ 1 → #ℱ ≤ m := by
  rw [intersectingTemperateMax_def, Finset.sup_le_iff]
  exact ⟨fun h ℱ h_int h_temp ↦ h ℱ (mem_filter_classical.mpr
    ⟨mem_powerset.mpr (subset_univ ℱ), h_int, h_temp⟩),
    fun h ℱ hℱ ↦ let ⟨_, h_int, h_temp⟩ := mem_filter_classical.mp hℱ; h ℱ h_int h_temp⟩

/-- Attainment of `intersectingTemperateMax n` on `Fin n`. -/
theorem exists_card_eq_intersectingTemperateMax (n : ℕ) :
    ∃ ℱ : Finset (Finset (Fin n)), (ℱ : Set (Finset (Fin n))).Intersecting ∧
      IsTemperate ℱ 1 ∧ #ℱ = intersectingTemperateMax n := by
  let S := @Finset.filter _ (fun ℱ : Finset (Finset (Fin n)) ↦
      (ℱ : Set (Finset (Fin n))).Intersecting ∧ IsTemperate ℱ 1)
    (Classical.decPred _) (univ : Finset (Finset (Fin n))).powerset
  obtain ⟨ℱ, hℱ, hsup⟩ := exists_mem_eq_sup S ⟨∅, mem_filter_classical.mpr
    ⟨empty_mem_powerset _, by simp [Set.intersecting_empty, isTemperate_empty]⟩⟩ Finset.card
  obtain ⟨_, h_int, h_temp⟩ := mem_filter_classical.mp hℱ
  exact ⟨ℱ, h_int, h_temp, hsup.symm.trans (intersectingTemperateMax_def n).symm⟩

/-- On `Fin 0`, `intersectingTemperateMax 0 = 0`. -/
@[simp]
theorem intersectingTemperateMax_zero : intersectingTemperateMax 0 = 0 := by
  obtain ⟨ℱ, h_int, _, hcard⟩ := exists_card_eq_intersectingTemperateMax 0
  rw [coe_eq_empty.mp ((Set.intersecting_iff_eq_empty_of_subsingleton _).mp h_int),
    card_empty] at hcard; exact hcard.symm

/-- The *lightning* family on `α` anchored at `x₀ : α` with parameter `k`: all `k`-element sets
containing `x₀`, all `(k + 1)`-element sets, and all `(k + 2)`-element sets avoiding `x₀`. -/
def lightningFamily {α : Type*} [Fintype α] [DecidableEq α] (x₀ : α) (k : ℕ) :
    Finset (Finset α) :=
  ((univ : Finset α).powersetCard k).filter (x₀ ∈ ·) ∪
    (univ : Finset α).powersetCard (k + 1) ∪
    ((univ : Finset α).powersetCard (k + 2)).filter (x₀ ∉ ·)

/-- Definitional unfolding of `lightningFamily`. -/
theorem lightningFamily_def {α : Type*} [Fintype α] [DecidableEq α] (x₀ : α) (k : ℕ) :
    lightningFamily x₀ k =
      ((univ : Finset α).powersetCard k).filter (x₀ ∈ ·) ∪
        (univ : Finset α).powersetCard (k + 1) ∪
        ((univ : Finset α).powersetCard (k + 2)).filter (x₀ ∉ ·) :=
  rfl

/-- Membership characterization for `lightningFamily`. -/
@[simp, grind =]
theorem mem_lightningFamily {α : Type*} [Fintype α] [DecidableEq α] {x₀ : α} {k : ℕ}
    {A : Finset α} :
    A ∈ lightningFamily x₀ k ↔
      (#A = k ∧ x₀ ∈ A) ∨ #A = k + 1 ∨ (#A = k + 2 ∧ x₀ ∉ A) := by
  simp only [lightningFamily_def, mem_union, mem_filter, mem_powersetCard_univ, or_assoc]

/-- Pointwise **Intersecting Temperate Even Conjecture** at `k`:
for `1 ≤ k`, the maximum cardinality of an intersecting `1`-temperate family on `2 * k` elements
equals the lightning size
`(2 * k).choose k / 2 + (2 * k).choose (k + 1) + (2 * k - 1).choose (k + 2)`. -/
def IntersectingTemperateEvenConjectureAt (k : ℕ) : Prop :=
  1 ≤ k → intersectingTemperateMax (2 * k) =
    (2 * k).choose k / 2 + (2 * k).choose (k + 1) + (2 * k - 1).choose (k + 2)

/-- **Intersecting Temperate Even Conjecture**: for every
`1 ≤ k`,
`intersectingTemperateMax (2 * k) = (2 * k).choose k / 2 + (2 * k).choose (k + 1) +
(2 * k - 1).choose (k + 2)`. -/
def IntersectingTemperateEvenConjecture : Prop :=
  ∀ k : ℕ, 1 ≤ k → intersectingTemperateMax (2 * k) =
    (2 * k).choose k / 2 + (2 * k).choose (k + 1) + (2 * k - 1).choose (k + 2)

/-- Definitional unfolding of `IntersectingTemperateEvenConjectureAt`. -/
theorem intersectingTemperateEvenConjectureAt_def (k : ℕ) :
    IntersectingTemperateEvenConjectureAt k ↔ (1 ≤ k → intersectingTemperateMax (2 * k) =
      (2 * k).choose k / 2 + (2 * k).choose (k + 1) + (2 * k - 1).choose (k + 2)) :=
  Iff.rfl

/-- Definitional unfolding of `IntersectingTemperateEvenConjecture`. -/
theorem intersectingTemperateEvenConjecture_def :
    IntersectingTemperateEvenConjecture ↔ ∀ k : ℕ, 1 ≤ k → intersectingTemperateMax (2 * k) =
      (2 * k).choose k / 2 + (2 * k).choose (k + 1) + (2 * k - 1).choose (k + 2) :=
  Iff.rfl

/-- Equivalence between `IntersectingTemperateEvenConjecture` and pointwise validity. -/
theorem intersectingTemperateEvenConjecture_iff :
    IntersectingTemperateEvenConjecture ↔
      ∀ k : ℕ, IntersectingTemperateEvenConjectureAt k :=
  Iff.rfl

end ExtremalAndConjecture

/-! ### 3. Concrete `[Nontrivial]` separation witnesses -/

section Witnesses

/-- Concrete `[Nontrivial]` positive and negative witnesses on `Fin 3` for `IsTemperate _ 0`,
`IsTemperate _ 1`, and `IsTemperate _ 2`. -/
theorem exists_nontrivial_isTemperate_witnesses_fin_three :
    Nontrivial (Fin 3) ∧
      (∃ ℱ₀ 𝒢₀ : Finset (Finset (Fin 3)),
        ℱ₀.Nonempty ∧ IsTemperate ℱ₀ 0 ∧ ¬ IsTemperate 𝒢₀ 0) ∧
      (∃ ℱ₁ 𝒢₁ : Finset (Finset (Fin 3)),
        ℱ₁.Nonempty ∧ IsTemperate ℱ₁ 1 ∧ ¬ IsTemperate 𝒢₁ 1) ∧
      (∃ ℱ₂ 𝒢₂ : Finset (Finset (Fin 3)),
        ℱ₂.Nonempty ∧ IsTemperate ℱ₂ 2 ∧ ¬ IsTemperate 𝒢₂ 2) := by
  refine ⟨inferInstance, ?_, ?_, ?_⟩
  · refine ⟨{{0}, {1}}, {∅, {0}}, ⟨{0}, by simp⟩, ?_, ?_⟩ <;>
      · rw [isTemperate_iff_card_filter]; decide
  · refine ⟨{∅, {0}, {0, 1}}, ({0, 1} : Finset (Fin 3)).powerset, ⟨∅, by simp⟩, ?_, ?_⟩ <;>
      · rw [isTemperate_iff_card_filter]; decide
  · refine ⟨({0, 1} : Finset (Fin 3)).powerset, (univ : Finset (Fin 3)).powerset,
      ⟨∅, by simp⟩, ?_, ?_⟩ <;>
      · rw [isTemperate_iff_card_filter]; decide

end Witnesses

end Papers.arxiv_2406_18437
