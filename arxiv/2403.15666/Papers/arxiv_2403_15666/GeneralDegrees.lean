module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sally Andria, Jacqueline Rojas, and
Wállace Mangueira, "Maximal number of Skew lines on Fermat Surfaces", arXiv:2403.15666 (v1),
https://arxiv.org/abs/2403.15666v1. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See Papers/arxiv-2403.15666/README.md.
-/
public import Papers.arxiv_2403_15666.SkewCharacterizations

import Mathlib.Data.Fintype.Card
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Skew-Line Constructions for General Degrees on Fermat Surfaces

Explicit constructions of maximal families of `3d` pairwise disjoint (skew) projective lines on the
complex Fermat surface `F_d ⊆ ℙ³(ℂ)` for all even degrees `d ≥ 4` and all odd degrees `d ≥ 7`
(establishing `s(F_d) = 3d` for every `d ≥ 4` with `d ≠ 5`), following Section 4 of Sally Andria,
Jacqueline Rojas, and Wállace Mangueira, *Maximal number of Skew lines on Fermat Surfaces*
(`arXiv:2403.15666v1`).

## Main declarations

- **Even degrees `d ≥ 4`**: `evenDegC0`, `evenDegC1`, `evenDegC2`, `evenDegFamily`,
  `isSkewFamilyIn_evenDegFamily`, `ncard_evenDegFamily`, `fermatMaxSkew_eq_three_mul_of_even`.
- **Degree `d = 7` benchmark (`s(F_7) = 21`)**: `exampled7PrintedC0`, `exampled7RepairedC0`,
  `exampled7C1`, `exampled7C2`, `exampled7Printed`, `exampled7Repaired`,
  `not_isSkewFamily_exampled7Printed`, `exists_not_isSkewFamily_exampled7Printed`,
  `isSkewFamilyIn_exampled7Repaired`, `ncard_exampled7Repaired`, `fermatMaxSkew_seven`.
- **Degrees `d = 9` and `d = 11` benchmarks (`s(F_9) = 27`, `s(F_{11}) = 33`)**: `exampled9C0`,
  `exampled9C1`, `exampled9C2`, `exampled9`, `isSkewFamilyIn_exampled9`, `ncard_exampled9`,
  `fermatMaxSkew_nine`, `exampled11PrintedC0`, `exampled11RepairedC0`, `exampled11C1`,
  `exampled11C2`, `exampled11Printed`, `exampled11Repaired`,
  `not_isSkewFamily_exampled11Printed`, `exists_not_isSkewFamily_exampled11Printed`,
  `isSkewFamilyIn_exampled11Repaired`, `ncard_exampled11Repaired`, `fermatMaxSkew_eleven`.
- **Odd degrees `d = 4 * k + 1` (`3 ≤ k`)**: `oddEvenNC0`, `oddEvenNC1`, `oddEvenNC2`,
  `oddEvenNFamily`, `isSkewFamilyIn_oddEvenNFamily`, `ncard_oddEvenNFamily`,
  `fermatMaxSkew_four_mul_add_one`.
- **Odd degrees `d = 4 * k + 3` (`3 ≤ k`)**: `oddOddNPrintedC0`, `oddOddNPrintedC1`, `oddOddNC2`,
  `oddOddNPrintedFamily`, `not_isSkewFamily_oddOddNPrintedFamily`,
  `exists_not_isSkewFamily_oddOddNPrintedFamily`, `ncard_oddOddNPrintedC1_eq`,
  `ncard_oddOddNPrintedC1_lt`, `oddOddNRepairedC0`, `oddOddNRepairedC1`, `oddOddNRepairedFamily`,
  `isSkewFamilyIn_oddOddNRepairedFamily`, `ncard_oddOddNRepairedFamily`,
  `fermatMaxSkew_four_mul_add_three`.
- **General odd `d ≥ 7` and `d ≥ 4`, `d ≠ 5` corollaries**: `fermatMaxSkew_eq_three_mul_of_odd`,
  `fermatMaxSkew_eq_three_mul_of_four_le`.

## Source correspondence

- Section 4 (`\label{Secdgeq4}`), `\label{Prop:dpar}`: `evenDegC0`, `evenDegC1`, `evenDegC2`,
  `evenDegFamily`, `isSkewFamilyIn_evenDegFamily`, `ncard_evenDegFamily`,
  `fermatMaxSkew_eq_three_mul_of_even`.
- Section 4, `\label{ex:d=7}`: `exampled7PrintedC0`, `exampled7RepairedC0`, `exampled7C1`,
  `exampled7C2`, `exampled7Printed`, `exampled7Repaired`, `not_isSkewFamily_exampled7Printed`,
  `exists_not_isSkewFamily_exampled7Printed`, `isSkewFamilyIn_exampled7Repaired`,
  `ncard_exampled7Repaired`, `fermatMaxSkew_seven`.
- Section 4, `\label{ex:d9ed11}`: `exampled9C0`, `exampled9C1`, `exampled9C2`, `exampled9`,
  `isSkewFamilyIn_exampled9`, `ncard_exampled9`, `fermatMaxSkew_nine`, `exampled11PrintedC0`,
  `exampled11RepairedC0`, `exampled11C1`, `exampled11C2`, `exampled11Printed`,
  `exampled11Repaired`, `not_isSkewFamily_exampled11Printed`,
  `exists_not_isSkewFamily_exampled11Printed`, `isSkewFamilyIn_exampled11Repaired`,
  `ncard_exampled11Repaired`, `fermatMaxSkew_eleven`.
- Section 4, `\label{Prop:dimparnpar}`: `oddEvenNC0`, `oddEvenNC1`, `oddEvenNC2`, `oddEvenNFamily`,
  `isSkewFamilyIn_oddEvenNFamily`, `ncard_oddEvenNFamily`, `fermatMaxSkew_four_mul_add_one`.
- Section 4, `\label{Prop:dimparnimpar}`: `oddOddNPrintedC0`, `oddOddNPrintedC1`, `oddOddNC2`,
  `oddOddNPrintedFamily`, `not_isSkewFamily_oddOddNPrintedFamily`,
  `exists_not_isSkewFamily_oddOddNPrintedFamily`, `ncard_oddOddNPrintedC1_eq`,
  `ncard_oddOddNPrintedC1_lt`, `oddOddNRepairedC0`, `oddOddNRepairedC1`, `oddOddNRepairedFamily`,
  `isSkewFamilyIn_oddOddNRepairedFamily`, `ncard_oddOddNRepairedFamily`,
  `fermatMaxSkew_four_mul_add_three`.
- Section 4, unlabelled corollary after `\label{Prop:dimparnimpar}`:
  `fermatMaxSkew_eq_three_mul_of_odd`, `fermatMaxSkew_eq_three_mul_of_four_le`.
-/

public section

open scoped LinearAlgebra.Projectivization

namespace Papers.arxiv_2403_15666

/-! ### Part 0: Internal helpers for three-family skew constructions -/

section Helpers

private lemma ne_zero_of_pow_eq_neg_one {d : ℕ} {v : ℂ} (hv : v ^ d = -1) : v ≠ 0 := by
  rintro rfl
  rcases eq_or_ne d 0 with rfl | hd <;> [norm_num at hv; (rw [zero_pow hd] at hv; norm_num at hv)]

private lemma modRem_toNat_lt (d : ℕ) [NeZero d] (x : ℤ) : (x % (d : ℤ)).toNat < d :=
  modRem_def d x ▸ (modRem d x).isLt

private lemma psiMap_eq (d : ℕ) [NeZero d] :
    psiMap d = fun p ↦ ⟨(((p.1 : ℤ) + 2 * (p.2 : ℤ)) % (d : ℤ)).toNat, modRem_toNat_lt d _⟩ := by
  ext p; rw [psiMap_def, modRem_def]

private lemma phiPlusMap_eq (d : ℕ) [NeZero d] :
    phiPlusMap d = fun p ↦ ⟨(((p.2 : ℤ) + (p.1 : ℤ)) % (d : ℤ)).toNat, modRem_toNat_lt d _⟩ := by
  ext p; rw [phiPlusMap_def, modRem_def]

private lemma phiRevMinusMap_eq (d : ℕ) [NeZero d] : phiRevMinusMap d =
    fun p ↦ ⟨(((p.1 : ℤ) - (p.2 : ℤ)) % (d : ℤ)).toNat, modRem_toNat_lt d _⟩ := by
  ext p; rw [phiRevMinusMap_def, modRem_def]

private lemma isSkewFamily_union_iff_of_disjoint {C₁ C₂ : Set (Set (ℙ ℂ (Fin 4 → ℂ)))}
    (hdisj : Disjoint C₁ C₂) (h₁ : IsSkewFamily C₁) (h₂ : IsSkewFamily C₂) :
    IsSkewFamily (C₁ ∪ C₂) ↔ ∀ ℓ₁ ∈ C₁, ∀ ℓ₂ ∈ C₂, Disjoint ℓ₁ ℓ₂ := by
  rw [isSkewFamily_iff]
  refine ⟨fun h ℓ₁ hℓ₁ ℓ₂ hℓ₂ ↦ h (Or.inl hℓ₁) (Or.inr hℓ₂)
    (fun heq ↦ Set.disjoint_left.mp hdisj hℓ₁ (heq ▸ hℓ₂)), fun hall x hx y hy hne ↦ ?_⟩
  rcases hx with hx₁ | hx₂ <;> rcases hy with hy₁ | hy₂
  · exact (isSkewFamily_iff.mp h₁) hx₁ hy₁ hne
  · exact hall x hx₁ y hy₂
  · exact (hall y hy₁ x hx₂).symm
  · exact (isSkewFamily_iff.mp h₂) hx₂ hy₂ hne

private lemma isSkewFamilyIn_and_ncard_three_families {d : ℕ} (hd : 3 ≤ d) {η v : ℂ}
    (hη : IsPrimitiveRoot η d) (hv : v ^ d = -1)
    {C₀ C₁ C₂ : Set (Set (ℙ ℂ (Fin 4 → ℂ)))}
    (hsub0 : C₀ ⊆ fermatFamily0 d η) (hsub1 : C₁ ⊆ fermatFamily1 d η)
    (hsub2 : C₂ ⊆ fermatFamily2 d η v)
    (hskew0 : IsSkewFamily C₀) (hskew1 : IsSkewFamily C₁) (hskew2 : IsSkewFamily C₂)
    (hskew01 : IsSkewFamily (C₀ ∪ C₁)) (hskew02 : IsSkewFamily (C₀ ∪ C₂))
    (hskew12 : IsSkewFamily (C₁ ∪ C₂))
    (hc0 : C₀.ncard = d) (hc1 : C₁.ncard = d) (hc2 : C₂.ncard = d) :
    IsSkewFamilyIn (fermatLines d) (C₀ ∪ C₁ ∪ C₂) ∧ (C₀ ∪ C₁ ∪ C₂).ncard = 3 * d := by
  have hsub : C₀ ∪ C₁ ∪ C₂ ⊆ fermatLines d := by
    rw [fermatLines_eq_union hd hη hv]
    exact Set.union_subset_union (Set.union_subset_union hsub0 hsub1) hsub2
  have hd01 := (disjoint_fermatFamily0_fermatFamily1 d η).mono hsub0 hsub1
  have hd02 := (disjoint_fermatFamily0_fermatFamily2 d η v).mono hsub0 hsub2
  have hd12 := (disjoint_fermatFamily1_fermatFamily2 hη.pow_eq_one hv).mono hsub1 hsub2
  have hd012 := Disjoint.union_left hd02 hd12
  have hskew : IsSkewFamilyIn (fermatLines d) (C₀ ∪ C₁ ∪ C₂) := by
    rw [isSkewFamilyIn_iff]; refine ⟨hsub, ?_⟩
    rw [← isSkewFamily_iff, isSkewFamily_union_iff_of_disjoint hd012 hskew01 hskew2]
    rintro ℓ₁ (h0 | h1) ℓ₂ hℓ₂
    · exact ((isSkewFamily_union_iff_of_disjoint hd02 hskew0 hskew2).mp hskew02) ℓ₁ h0 ℓ₂ hℓ₂
    · exact ((isSkewFamily_union_iff_of_disjoint hd12 hskew1 hskew2).mp hskew12) ℓ₁ h1 ℓ₂ hℓ₂
  have hfin0 := (finite_fermatFamily0 d η).subset hsub0
  have hfin1 := (finite_fermatFamily1 d η).subset hsub1
  have hfin2 := (finite_fermatFamily2 d η v).subset hsub2
  have hcard : (C₀ ∪ C₁ ∪ C₂).ncard = 3 * d := by
    rw [Set.ncard_union_eq hd012 (hfin0.union hfin1) hfin2,
      Set.ncard_union_eq hd01 hfin0 hfin1, hc0, hc1, hc2]
    omega
  exact ⟨hskew, hcard⟩

private lemma fermatMaxSkew_eq_three_mul_of_witness {d : ℕ} (hd : 3 ≤ d)
    (hw : ∃ C, IsSkewFamilyIn (fermatLines d) C ∧ C.ncard = 3 * d) :
    fermatMaxSkew d = 3 * d := by
  obtain ⟨C, hskew, hcard⟩ := hw
  apply le_antisymm (fermatMaxSkew_le_three_mul hd)
  rw [fermatMaxSkew_def, ← hcard]
  exact le_maxSkewCard_of_isSkewFamilyIn (finite_fermatLines hd) hskew

private lemma image_finset_subset_and_linePairs (s : Fin 3) {d : ℕ} {η v : ℂ}
    (hη : IsPrimitiveRoot η d) (hv : v ≠ 0) (S : Finset (Fin d × Fin d))
    {C : Set (Set (ℙ ℂ (Fin 4 → ℂ)))}
    (hC : C = (fun p : Fin d × Fin d ↦ fermatLine s η v p.1 p.2) '' (S : Set _)) :
    C ⊆ fermatFamily s d η v ∧ linePairs s d η v C = S := by
  subst hC; refine ⟨fun _ ⟨p, _, hp⟩ ↦ hp ▸ mem_fermatFamily_iff.mpr ⟨p, rfl⟩, ?_⟩
  ext p; simp only [mem_linePairs_iff, Set.mem_image, Finset.mem_coe,
    (fermatLine_injective s hη hv).eq_iff, exists_eq_right]

private def finiteTripleCond (d : ℕ) [NeZero d] (P₀ P₁ P₂ : Finset (Fin d × Fin d)) : Prop :=
  ((P₀ : Set (Fin d × Fin d)).InjOn Prod.fst ∧ (P₀ : Set (Fin d × Fin d)).InjOn Prod.snd) ∧
  ((P₁ : Set (Fin d × Fin d)).InjOn Prod.snd ∧
    (P₁ : Set (Fin d × Fin d)).InjOn (phiPlusMap d)) ∧
  ((P₂ : Set (Fin d × Fin d)).InjOn Prod.snd ∧
    (P₂ : Set (Fin d × Fin d)).InjOn (phiPlusMap d)) ∧
  Disjoint (P₀.image (phiRevMinusMap d)) (P₁.image Prod.fst) ∧
  Disjoint (P₀.image (phiPlusMap d)) (P₂.image Prod.fst) ∧
  Disjoint (P₁.image (psiMap d)) (P₂.image (psiMap d)) ∧
  P₀.card = d ∧ P₁.card = d ∧ P₂.card = d

private lemma isSkewFamilyIn_and_ncard_of_finset_pairs {d : ℕ} [NeZero d] (hd : 3 ≤ d)
    (hd_odd : Odd d) {η : ℂ} (hη : IsPrimitiveRoot η d)
    {C₀ C₁ C₂ : Set (Set (ℙ ℂ (Fin 4 → ℂ)))} (P₀ P₁ P₂ : Finset (Fin d × Fin d))
    (hC₀ : C₀ = (fun p : Fin d × Fin d ↦ fermatLine 0 η (-1) p.1 p.2) '' (P₀ : Set _))
    (hC₁ : C₁ = (fun p : Fin d × Fin d ↦ fermatLine 1 η (-1) p.1 p.2) '' (P₁ : Set _))
    (hC₂ : C₂ = (fun p : Fin d × Fin d ↦ fermatLine 2 η (-1) p.1 p.2) '' (P₂ : Set _))
    (hcond : finiteTripleCond d P₀ P₁ P₂) :
    IsSkewFamilyIn (fermatLines d) (C₀ ∪ C₁ ∪ C₂) ∧ (C₀ ∪ C₁ ∪ C₂).ncard = 3 * d := by
  have hv : (-1 : ℂ) ^ d = -1 := neg_one_pow_of_odd hd_odd
  have hv0 : (-1 : ℂ) ≠ 0 := by norm_num
  obtain ⟨hsub0, hP0⟩ := image_finset_subset_and_linePairs 0 hη hv0 P₀ hC₀
  obtain ⟨hsub1, hP1⟩ := image_finset_subset_and_linePairs 1 hη hv0 P₁ hC₁
  obtain ⟨hsub2, hP2⟩ := image_finset_subset_and_linePairs 2 hη hv0 P₂ hC₂
  have hsub0' : C₀ ⊆ fermatFamily0 d η := by rwa [fermatFamily_zero] at hsub0
  have hsub1' : C₁ ⊆ fermatFamily1 d η := by rwa [fermatFamily_one] at hsub1
  have hsub2' : C₂ ⊆ fermatFamily2 d η (-1) := by rwa [fermatFamily_two] at hsub2
  obtain ⟨hc0_inj, hc1_inj, hc2_inj, hd01, hd02, hd12, hcard0, hcard1, hcard2⟩ := hcond
  have hskew0 : IsSkewFamily C₀ := by
    rw [isSkewFamily_of_subset_fermatFamily0_iff_linePairs hη (-1) hsub0', hP0]; exact hc0_inj
  have hskew1 : IsSkewFamily C₁ := by
    rw [isSkewFamily_of_subset_fermatFamily_iff_linePairs (Or.inl rfl) hη hv hsub1, hP1]
    exact hc1_inj
  have hskew2 : IsSkewFamily C₂ := by
    rw [isSkewFamily_of_subset_fermatFamily_iff_linePairs (Or.inr rfl) hη hv hsub2, hP2]
    exact hc2_inj
  have hskew01 : IsSkewFamily (C₀ ∪ C₁) := by
    rw [isSkewFamily_union_fermatFamily0_fermatFamily1_iff_disjoint_image hη (-1)
      hsub0' hsub1' hskew0 hskew1, hP0, hP1]
    exact hd01
  have hskew02 : IsSkewFamily (C₀ ∪ C₂) := by
    rw [isSkewFamily_union_fermatFamily0_fermatFamily2_iff_disjoint_image hη hv
      hsub0' hsub2' hskew0 hskew2, hP0, hP2]
    exact hd02
  have hskew12 : IsSkewFamily (C₁ ∪ C₂) := by
    rw [isSkewFamily_union_fermatFamily1_fermatFamily2_neg_one_iff hη hsub1' hsub2' hskew1 hskew2,
      hP1, hP2]
    exact hd12
  have hc0 : C₀.ncard = d := by
    rw [← card_linePairs_eq_ncard_of_subset 0 hη hv hsub0, hP0, hcard0]
  have hc1 : C₁.ncard = d := by
    rw [← card_linePairs_eq_ncard_of_subset 1 hη hv hsub1, hP1, hcard1]
  have hc2 : C₂.ncard = d := by
    rw [← card_linePairs_eq_ncard_of_subset 2 hη hv hsub2, hP2, hcard2]
  exact isSkewFamilyIn_and_ncard_three_families hd hη hv hsub0' hsub1' hsub2' hskew0 hskew1 hskew2
    hskew01 hskew02 hskew12 hc0 hc1 hc2

private lemma not_isSkewFamily_of_mem_line0_line1 {d : ℕ} [NeZero d] {η : ℂ}
    (hη : IsPrimitiveRoot η d) {C : Set (Set (ℙ ℂ (Fin 4 → ℂ)))} (a b k i : Fin d)
    (h0 : fermatLine0 η a b ∈ C) (h1 : fermatLine1 η k i ∈ C)
    (hrev : phiRevMinusMap d (a, b) = k) : ¬ IsSkewFamily C := by
  intro hskew
  have hne : fermatLine0 η a b ≠ fermatLine1 η k i :=
    fun h ↦ Set.disjoint_left.mp (disjoint_fermatFamily0_fermatFamily1 d η)
      (mem_fermatFamily0_iff.mpr ⟨(a, b), rfl⟩) (h ▸ mem_fermatFamily1_iff.mpr ⟨(k, i), rfl⟩)
  exact ((disjoint_fermatLine0_fermatLine1_iff hη a b k i).mp
    ((isSkewFamily_iff.mp hskew) h0 h1 hne)) hrev

private lemma val_phiRevMinusMap (d : ℕ) [NeZero d] (a b : Fin d) :
    (phiRevMinusMap d (a, b) : ℕ) =
      if (b : ℕ) ≤ (a : ℕ) then (a : ℕ) - (b : ℕ) else (a : ℕ) + d - (b : ℕ) := by
  have ha := a.isLt; have hb := b.isLt
  rw [phiRevMinusMap_def]
  split_ifs with hba
  · have hm : modRem d ((a : ℤ) - (b : ℤ)) = modRem d (((a : ℕ) - (b : ℕ) : ℕ) : ℤ) :=
      modRem_eq_iff_modEq.mpr (Int.modEq_iff_dvd.mpr ⟨0, by omega⟩)
    rw [hm, modRem_natCast_of_lt (by omega)]
  · have hm : modRem d ((a : ℤ) - (b : ℤ)) = modRem d (((a : ℕ) + d - (b : ℕ) : ℕ) : ℤ) :=
      modRem_eq_iff_modEq.mpr (Int.modEq_iff_dvd.mpr ⟨1, by omega⟩)
    rw [hm, modRem_natCast_of_lt (by omega)]

private lemma val_phiPlusMap (d : ℕ) [NeZero d] (a b : Fin d) :
    (phiPlusMap d (a, b) : ℕ) =
      if (b : ℕ) + (a : ℕ) < d then (b : ℕ) + (a : ℕ) else (b : ℕ) + (a : ℕ) - d := by
  have ha := a.isLt; have hb := b.isLt
  rw [phiPlusMap_def]
  split_ifs with hlt
  · have hm : modRem d ((b : ℤ) + (a : ℤ)) = modRem d (((b : ℕ) + (a : ℕ) : ℕ) : ℤ) :=
      modRem_eq_iff_modEq.mpr (Int.modEq_iff_dvd.mpr ⟨0, by omega⟩)
    rw [hm, modRem_natCast_of_lt hlt]
  · have hm : modRem d ((b : ℤ) + (a : ℤ)) = modRem d (((b : ℕ) + (a : ℕ) - d : ℕ) : ℤ) :=
      modRem_eq_iff_modEq.mpr (Int.modEq_iff_dvd.mpr ⟨-1, by omega⟩)
    rw [hm, modRem_natCast_of_lt (by omega)]

private lemma val_psiMap (d : ℕ) [NeZero d] (t j : Fin d) :
    (psiMap d (t, j) : ℕ) =
      if (t : ℕ) + 2 * (j : ℕ) < d then (t : ℕ) + 2 * (j : ℕ)
      else if (t : ℕ) + 2 * (j : ℕ) < 2 * d then (t : ℕ) + 2 * (j : ℕ) - d
      else (t : ℕ) + 2 * (j : ℕ) - 2 * d := by
  have ht := t.isLt; have hj := j.isLt
  rw [psiMap_def]
  split_ifs with h1 h2
  · have hm : modRem d ((t : ℤ) + 2 * (j : ℤ)) = modRem d (((t : ℕ) + 2 * (j : ℕ) : ℕ) : ℤ) :=
      modRem_eq_iff_modEq.mpr (Int.modEq_iff_dvd.mpr ⟨0, by omega⟩)
    rw [hm, modRem_natCast_of_lt h1]
  · have hm : modRem d ((t : ℤ) + 2 * (j : ℤ)) =
        modRem d (((t : ℕ) + 2 * (j : ℕ) - d : ℕ) : ℤ) :=
      modRem_eq_iff_modEq.mpr (Int.modEq_iff_dvd.mpr ⟨-1, by omega⟩)
    rw [hm, modRem_natCast_of_lt (by omega)]
  · have hm : modRem d ((t : ℤ) + 2 * (j : ℤ)) =
        modRem d (((t : ℕ) + 2 * (j : ℕ) - 2 * d : ℕ) : ℤ) :=
      modRem_eq_iff_modEq.mpr (Int.modEq_iff_dvd.mpr ⟨-2, by omega⟩)
    rw [hm, modRem_natCast_of_lt (by omega)]

private lemma isSkewFamilyIn_and_ncard_of_param {d : ℕ} [NeZero d] (hd : 3 ≤ d) (hd_odd : Odd d)
    {η : ℂ} (hη : IsPrimitiveRoot η d) {C₀ C₁ C₂ : Set (Set (ℙ ℂ (Fin 4 → ℂ)))}
    (σ₀ t₁ t₂ : Fin d → Fin d)
    (hC₀ : C₀ = Set.range fun a : Fin d ↦ fermatLine0 η a (σ₀ a))
    (hC₁ : C₁ = Set.range fun j : Fin d ↦ fermatLine1 η (t₁ j) j)
    (hC₂ : C₂ = Set.range fun j : Fin d ↦ fermatLine2 η (-1) (t₂ j) j)
    (hσ₀ : Function.Injective σ₀)
    (hφ₁ : Function.Injective fun j : Fin d ↦ phiPlusMap d (t₁ j, j))
    (hφ₂ : Function.Injective fun j : Fin d ↦ phiPlusMap d (t₂ j, j))
    (hcross01 : ∀ a j : Fin d, phiRevMinusMap d (a, σ₀ a) ≠ t₁ j)
    (hcross02 : ∀ a j : Fin d, phiPlusMap d (a, σ₀ a) ≠ t₂ j)
    (hcross12 : ∀ j₁ j₂ : Fin d, psiMap d (t₁ j₁, j₁) ≠ psiMap d (t₂ j₂, j₂)) :
    IsSkewFamilyIn (fermatLines d) (C₀ ∪ C₁ ∪ C₂) ∧ (C₀ ∪ C₁ ∪ C₂).ncard = 3 * d := by
  have hv : (-1 : ℂ) ^ d = -1 := neg_one_pow_of_odd hd_odd
  have hv0 : (-1 : ℂ) ≠ 0 := by norm_num
  have hsub0 : C₀ ⊆ fermatFamily0 d η := by
    rw [hC₀]; rintro _ ⟨a, rfl⟩; exact mem_fermatFamily0_iff.mpr ⟨(a, σ₀ a), rfl⟩
  have hsub1 : C₁ ⊆ fermatFamily1 d η := by
    rw [hC₁]; rintro _ ⟨j, rfl⟩; exact mem_fermatFamily1_iff.mpr ⟨(t₁ j, j), rfl⟩
  have hsub2 : C₂ ⊆ fermatFamily2 d η (-1) := by
    rw [hC₂]; rintro _ ⟨j, rfl⟩; exact mem_fermatFamily2_iff.mpr ⟨(t₂ j, j), rfl⟩
  have hskew0 : IsSkewFamily C₀ := by
    rw [isSkewFamily_iff, hC₀]; rintro _ ⟨a₁, rfl⟩ _ ⟨a₂, rfl⟩ hne
    have ha : a₁ ≠ a₂ := fun h ↦ hne (by rw [h])
    exact (disjoint_fermatLine0_fermatLine0_iff hη a₁ (σ₀ a₁) a₂ (σ₀ a₂)).mpr
      ⟨ha, fun h ↦ ha (hσ₀ h)⟩
  have hskew1 : IsSkewFamily C₁ := by
    rw [isSkewFamily_iff, hC₁]; rintro _ ⟨j₁, rfl⟩ _ ⟨j₂, rfl⟩ hne
    have hj : j₁ ≠ j₂ := fun h ↦ hne (by rw [h])
    exact (disjoint_fermatLine1_fermatLine1_iff hη (t₁ j₁) j₁ (t₁ j₂) j₂).mpr
      ⟨fun h ↦ hj (hφ₁ h), hj⟩
  have hskew2 : IsSkewFamily C₂ := by
    rw [isSkewFamily_iff, hC₂]; rintro _ ⟨j₁, rfl⟩ _ ⟨j₂, rfl⟩ hne
    have hj : j₁ ≠ j₂ := fun h ↦ hne (by rw [h])
    exact (disjoint_fermatLine2_fermatLine2_iff hη hv0 (t₂ j₁) j₁ (t₂ j₂) j₂).mpr
      ⟨fun h ↦ hj (hφ₂ h), hj⟩
  have hskew01 : IsSkewFamily (C₀ ∪ C₁) := by
    rw [isSkewFamily_union_iff_of_disjoint
      ((disjoint_fermatFamily0_fermatFamily1 d η).mono hsub0 hsub1) hskew0 hskew1, hC₀, hC₁]
    rintro _ ⟨a, rfl⟩ _ ⟨j, rfl⟩
    exact (disjoint_fermatLine0_fermatLine1_iff hη a (σ₀ a) (t₁ j) j).mpr (hcross01 a j)
  have hskew02 : IsSkewFamily (C₀ ∪ C₂) := by
    rw [isSkewFamily_union_iff_of_disjoint
      ((disjoint_fermatFamily0_fermatFamily2 d η (-1)).mono hsub0 hsub2) hskew0 hskew2, hC₀, hC₂]
    rintro _ ⟨a, rfl⟩ _ ⟨j, rfl⟩
    exact (disjoint_fermatLine0_fermatLine2_iff hη hv0 a (σ₀ a) (t₂ j) j).mpr (hcross02 a j)
  have hskew12 : IsSkewFamily (C₁ ∪ C₂) := by
    rw [isSkewFamily_union_iff_of_disjoint
      ((disjoint_fermatFamily1_fermatFamily2 hη.pow_eq_one hv).mono hsub1 hsub2) hskew1 hskew2,
      hC₁, hC₂]
    rintro _ ⟨j₁, rfl⟩ _ ⟨j₂, rfl⟩
    exact (disjoint_fermatLine1_fermatLine2_neg_one_iff hη (t₁ j₁) j₁ (t₂ j₂) j₂).mpr
      (hcross12 j₁ j₂)
  have hc0 : C₀.ncard = d := by
    rw [hC₀, Set.ncard_range_of_injective fun a₁ a₂ h ↦
      (Prod.mk.inj (@fermatLine0_injective d η hη (a₁, σ₀ a₁) (a₂, σ₀ a₂) h)).1,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  have hc1 : C₁.ncard = d := by
    rw [hC₁, Set.ncard_range_of_injective fun j₁ j₂ h ↦
      (Prod.mk.inj (@fermatLine1_injective d η hη (t₁ j₁, j₁) (t₁ j₂, j₂) h)).2,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  have hc2 : C₂.ncard = d := by
    rw [hC₂, Set.ncard_range_of_injective fun j₁ j₂ h ↦
      (Prod.mk.inj (@fermatLine2_injective d η (-1) hη hv0 (t₂ j₁, j₁) (t₂ j₂, j₂) h)).2,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  exact isSkewFamilyIn_and_ncard_three_families hd hη hv hsub0 hsub1 hsub2 hskew0 hskew1 hskew2
    hskew01 hskew02 hskew12 hc0 hc1 hc2

end Helpers

/-! ### Part 1: Even degrees `d ≥ 4` -/

section EvenDegrees

/-- Diagonal first-family line set `{L^0_{a,a} | a : Fin d}` on `F_d`. -/
noncomputable def evenDegC0 (d : ℕ) (η : ℂ) : Set (Set (ℙ ℂ (Fin 4 → ℂ))) :=
  {ℓ | ∃ a : Fin d, ℓ = fermatLine0 η a a}
/-- Definitional unfolding of `evenDegC0`. -/
theorem evenDegC0_def (d : ℕ) (η : ℂ) :
    evenDegC0 d η = {ℓ | ∃ a : Fin d, ℓ = fermatLine0 η a a} := by rfl
@[simp, grind =] theorem mem_evenDegC0_iff {d : ℕ} {η : ℂ} {ℓ : Set (ℙ ℂ (Fin 4 → ℂ))} :
    ℓ ∈ evenDegC0 d η ↔ ∃ a : Fin d, ℓ = fermatLine0 η a a := by rfl

/-- Column slice `{L^1_{1,i} | i : Fin d}` of the second line family on `F_d`. -/
noncomputable def evenDegC1 (d : ℕ) (η : ℂ) : Set (Set (ℙ ℂ (Fin 4 → ℂ))) :=
  {ℓ | ∃ i : Fin d, ℓ = fermatLine1 η 1 i}
/-- Definitional unfolding of `evenDegC1`. -/
theorem evenDegC1_def (d : ℕ) (η : ℂ) :
    evenDegC1 d η = {ℓ | ∃ i : Fin d, ℓ = fermatLine1 η 1 i} := by rfl
@[simp, grind =] theorem mem_evenDegC1_iff {d : ℕ} {η : ℂ} {ℓ : Set (ℙ ℂ (Fin 4 → ℂ))} :
    ℓ ∈ evenDegC1 d η ↔ ∃ i : Fin d, ℓ = fermatLine1 η 1 i := by rfl

/-- Column slice `{L^2_{1,i} | i : Fin d}` of the third line family on `F_d`. -/
noncomputable def evenDegC2 (d : ℕ) (η v : ℂ) : Set (Set (ℙ ℂ (Fin 4 → ℂ))) :=
  {ℓ | ∃ i : Fin d, ℓ = fermatLine2 η v 1 i}
/-- Definitional unfolding of `evenDegC2`. -/
theorem evenDegC2_def (d : ℕ) (η v : ℂ) :
    evenDegC2 d η v = {ℓ | ∃ i : Fin d, ℓ = fermatLine2 η v 1 i} := by rfl
@[simp, grind =] theorem mem_evenDegC2_iff {d : ℕ} {η v : ℂ} {ℓ : Set (ℙ ℂ (Fin 4 → ℂ))} :
    ℓ ∈ evenDegC2 d η v ↔ ∃ i : Fin d, ℓ = fermatLine2 η v 1 i := by rfl

/-- Combined `3d`-line family `evenDegC0 d η ∪ evenDegC1 d η ∪ evenDegC2 d η v` for even `d`. -/
noncomputable def evenDegFamily (d : ℕ) (η v : ℂ) : Set (Set (ℙ ℂ (Fin 4 → ℂ))) :=
  evenDegC0 d η ∪ evenDegC1 d η ∪ evenDegC2 d η v
/-- Definitional unfolding of `evenDegFamily`. -/
theorem evenDegFamily_def (d : ℕ) (η v : ℂ) :
    evenDegFamily d η v = evenDegC0 d η ∪ evenDegC1 d η ∪ evenDegC2 d η v := by rfl
@[simp, grind =] theorem mem_evenDegFamily_iff {d : ℕ} {η v : ℂ} {ℓ : Set (ℙ ℂ (Fin 4 → ℂ))} :
    ℓ ∈ evenDegFamily d η v ↔
      (ℓ ∈ evenDegC0 d η ∨ ℓ ∈ evenDegC1 d η) ∨ ℓ ∈ evenDegC2 d η v := by rfl

private lemma evenDegFamily_skew_and_ncard {d : ℕ} (hd_even : Even d) (hd : 4 ≤ d) {η v : ℂ}
    (hη : IsPrimitiveRoot η d) (hv : v ^ d = -1) :
    IsSkewFamilyIn (fermatLines d) (evenDegFamily d η v) ∧ (evenDegFamily d η v).ncard = 3 * d := by
  have hv0 : v ≠ 0 := ne_zero_of_pow_eq_neg_one hv
  let k₁ : Fin d := ⟨1, by omega⟩
  have hcol1 : evenDegC1 d η = fermatColumn 1 d η v k₁ := by ext ℓ; simp [k₁]
  have hcol2 : evenDegC2 d η v = fermatColumn 2 d η v k₁ := by ext ℓ; simp [k₁]
  obtain ⟨hsub0, hp0⟩ := isSkewFamilyIn_iff.mp (isSkewFamilyIn_fermatLine0_diag hη)
  obtain ⟨hsub1, hp1⟩ := isSkewFamilyIn_iff.mp
    (isSkewFamilyIn_fermatColumn (s := 1) (Or.inl rfl) hη hv k₁)
  obtain ⟨hsub2, hp2⟩ := isSkewFamilyIn_iff.mp
    (isSkewFamilyIn_fermatColumn (s := 2) (Or.inr rfl) hη hv k₁)
  rw [← evenDegC0_def] at hsub0 hp0
  rw [fermatFamily_one, ← hcol1] at hsub1; rw [← hcol1] at hp1
  rw [fermatFamily_two, ← hcol2] at hsub2; rw [← hcol2] at hp2
  have hskew0 : IsSkewFamily (evenDegC0 d η) := isSkewFamily_iff.mpr hp0
  have hskew1 : IsSkewFamily (evenDegC1 d η) := isSkewFamily_iff.mpr hp1
  have hskew2 : IsSkewFamily (evenDegC2 d η v) := isSkewFamily_iff.mpr hp2
  have : NeZero d := ⟨by omega⟩
  have hskew01 : IsSkewFamily (evenDegC0 d η ∪ evenDegC1 d η) := by
    rw [isSkewFamily_union_iff_of_disjoint
      ((disjoint_fermatFamily0_fermatFamily1 d η).mono hsub0 hsub1) hskew0 hskew1]
    intro ℓ₀ hℓ₀ ℓ₁ hℓ₁
    obtain ⟨a, rfl⟩ := mem_evenDegC0_iff.mp hℓ₀
    obtain ⟨i, rfl⟩ := mem_evenDegC1_iff.mp hℓ₁
    change Disjoint (fermatLine0 η a a) (fermatLine1 η k₁ i)
    rw [disjoint_fermatLine0_fermatLine1_iff hη]
    intro h; have hv_eq := congrArg Fin.val h
    rw [val_phiRevMinusMap] at hv_eq
    change (if (a : ℕ) ≤ (a : ℕ) then (a : ℕ) - (a : ℕ) else (a : ℕ) + d - (a : ℕ)) = 1 at hv_eq
    split_ifs at hv_eq <;> omega
  have hskew02 : IsSkewFamily (evenDegC0 d η ∪ evenDegC2 d η v) := by
    rw [isSkewFamily_union_iff_of_disjoint
      ((disjoint_fermatFamily0_fermatFamily2 d η v).mono hsub0 hsub2) hskew0 hskew2]
    intro ℓ₀ hℓ₀ ℓ₂ hℓ₂
    obtain ⟨a, rfl⟩ := mem_evenDegC0_iff.mp hℓ₀
    obtain ⟨i, rfl⟩ := mem_evenDegC2_iff.mp hℓ₂
    change Disjoint (fermatLine0 η a a) (fermatLine2 η v k₁ i)
    rw [disjoint_fermatLine0_fermatLine2_iff hη hv0]
    intro h; have hv_eq := congrArg Fin.val h
    rw [val_phiPlusMap] at hv_eq
    obtain ⟨r, hr⟩ := hd_even
    have ha := a.isLt
    change (if (a : ℕ) + (a : ℕ) < d then (a : ℕ) + (a : ℕ) else (a : ℕ) + (a : ℕ) - d) = 1
      at hv_eq
    split_ifs at hv_eq <;> omega
  have hskew12 : IsSkewFamily (evenDegC1 d η ∪ evenDegC2 d η v) := by
    rw [isSkewFamily_union_iff_of_disjoint
      ((disjoint_fermatFamily1_fermatFamily2 hη.pow_eq_one hv).mono hsub1 hsub2) hskew1 hskew2]
    intro ℓ₁ hℓ₁ ℓ₂ hℓ₂
    obtain ⟨i, rfl⟩ := mem_evenDegC1_iff.mp hℓ₁
    obtain ⟨j, rfl⟩ := mem_evenDegC2_iff.mp hℓ₂
    exact disjoint_fermatLine1_fermatLine2_of_even hd_even hη.pow_eq_one hv 1 i j
  have hc0 : (evenDegC0 d η).ncard = d := by rw [evenDegC0_def]; exact ncard_fermatLine0_diag hη
  have hc1 : (evenDegC1 d η).ncard = d := by
    rw [hcol1]; exact ncard_fermatColumn 1 hη hv0 k₁
  have hc2 : (evenDegC2 d η v).ncard = d := by
    rw [hcol2]; exact ncard_fermatColumn 2 hη hv0 k₁
  rw [evenDegFamily_def]
  exact isSkewFamilyIn_and_ncard_three_families (by omega) hη hv hsub0 hsub1 hsub2 hskew0 hskew1
    hskew2 hskew01 hskew02 hskew12 hc0 hc1 hc2

/-- For even `d ≥ 4`, `IsPrimitiveRoot η d`, and `v ^ d = -1`, `evenDegFamily d η v` is a skew
subfamily of `fermatLines d`. -/
theorem isSkewFamilyIn_evenDegFamily {d : ℕ} (hd_even : Even d) (hd : 4 ≤ d) {η v : ℂ}
    (hη : IsPrimitiveRoot η d) (hv : v ^ d = -1) :
    IsSkewFamilyIn (fermatLines d) (evenDegFamily d η v) :=
  (evenDegFamily_skew_and_ncard hd_even hd hη hv).1

/-- For even `d ≥ 4`, `IsPrimitiveRoot η d`, and `v ^ d = -1`, `evenDegFamily d η v` has
cardinality `3 * d`. -/
theorem ncard_evenDegFamily {d : ℕ} (hd_even : Even d) (hd : 4 ≤ d) {η v : ℂ}
    (hη : IsPrimitiveRoot η d) (hv : v ^ d = -1) :
    (evenDegFamily d η v).ncard = 3 * d :=
  (evenDegFamily_skew_and_ncard hd_even hd hη hv).2

/-- For every even degree `d ≥ 4`, the maximal number of pairwise disjoint projective lines on the
Fermat surface `fermatSurface d` is `3 * d`. -/
theorem fermatMaxSkew_eq_three_mul_of_even {d : ℕ} (hd_even : Even d) (hd : 4 ≤ d) :
    fermatMaxSkew d = 3 * d := by
  obtain ⟨η, hη⟩ := exists_isPrimitiveRoot_complex (d := d) (by omega)
  obtain ⟨v, hv⟩ := exists_pow_eq_neg_one_complex (d := d) (by omega)
  exact fermatMaxSkew_eq_three_mul_of_witness (by omega)
    ⟨evenDegFamily d η v, evenDegFamily_skew_and_ncard hd_even hd hη hv⟩

end EvenDegrees

/-! ### Part 2: Degree `d = 7` benchmark (`s(F_7) = 21`) -/

section DegreeSeven

/-- Printed first-family line set
`{L^0_{0,0}, L^0_{1,3}, L^0_{2,2}, L^0_{3,5}, L^0_{4,4}, L^0_{5,6}, L^0_{6,1}}` on `F_7`. -/
noncomputable def exampled7PrintedC0 (η : ℂ) : Set (Set (ℙ ℂ (Fin 4 → ℂ))) :=
  {fermatLine0 η 0 0, fermatLine0 η 1 3, fermatLine0 η 2 2, fermatLine0 η 3 5,
    fermatLine0 η 4 4, fermatLine0 η 5 6, fermatLine0 η 6 1}
/-- Definitional unfolding of `exampled7PrintedC0`. -/
theorem exampled7PrintedC0_def (η : ℂ) : exampled7PrintedC0 η =
    {fermatLine0 η 0 0, fermatLine0 η 1 3, fermatLine0 η 2 2, fermatLine0 η 3 5,
      fermatLine0 η 4 4, fermatLine0 η 5 6, fermatLine0 η 6 1} := by rfl

/-- Transposed first-family line set
`{L^0_{0,0}, L^0_{3,1}, L^0_{2,2}, L^0_{5,3}, L^0_{4,4}, L^0_{6,5}, L^0_{1,6}}` on `F_7`. -/
noncomputable def exampled7RepairedC0 (η : ℂ) : Set (Set (ℙ ℂ (Fin 4 → ℂ))) :=
  {fermatLine0 η 0 0, fermatLine0 η 3 1, fermatLine0 η 2 2, fermatLine0 η 5 3,
    fermatLine0 η 4 4, fermatLine0 η 6 5, fermatLine0 η 1 6}
/-- Definitional unfolding of `exampled7RepairedC0`. -/
theorem exampled7RepairedC0_def (η : ℂ) : exampled7RepairedC0 η =
    {fermatLine0 η 0 0, fermatLine0 η 3 1, fermatLine0 η 2 2, fermatLine0 η 5 3,
      fermatLine0 η 4 4, fermatLine0 η 6 5, fermatLine0 η 1 6} := by rfl

/-- Second-family line set
`{L^1_{4,0}, L^1_{4,2}, L^1_{5,3}, L^1_{5,4}, L^1_{5,5}, L^1_{6,1}, L^1_{6,6}}` on `F_7`. -/
noncomputable def exampled7C1 (η : ℂ) : Set (Set (ℙ ℂ (Fin 4 → ℂ))) :=
  {fermatLine1 η 4 0, fermatLine1 η 4 2, fermatLine1 η 5 3, fermatLine1 η 5 4,
    fermatLine1 η 5 5, fermatLine1 η 6 1, fermatLine1 η 6 6}
/-- Definitional unfolding of `exampled7C1`. -/
theorem exampled7C1_def (η : ℂ) : exampled7C1 η =
    {fermatLine1 η 4 0, fermatLine1 η 4 2, fermatLine1 η 5 3, fermatLine1 η 5 4,
      fermatLine1 η 5 5, fermatLine1 η 6 1, fermatLine1 η 6 6} := by rfl

/-- Third-family line set (`v = -1`)
`{L^2_{2,0}, L^2_{2,5}, L^2_{2,6}, L^2_{3,1}, L^2_{3,2}, L^2_{3,3}, L^2_{6,4}}` on `F_7`. -/
noncomputable def exampled7C2 (η : ℂ) : Set (Set (ℙ ℂ (Fin 4 → ℂ))) :=
  {fermatLine2 η (-1) 2 0, fermatLine2 η (-1) 2 5, fermatLine2 η (-1) 2 6,
    fermatLine2 η (-1) 3 1, fermatLine2 η (-1) 3 2, fermatLine2 η (-1) 3 3,
    fermatLine2 η (-1) 6 4}
/-- Definitional unfolding of `exampled7C2`. -/
theorem exampled7C2_def (η : ℂ) : exampled7C2 η =
    {fermatLine2 η (-1) 2 0, fermatLine2 η (-1) 2 5, fermatLine2 η (-1) 2 6,
      fermatLine2 η (-1) 3 1, fermatLine2 η (-1) 3 2, fermatLine2 η (-1) 3 3,
      fermatLine2 η (-1) 6 4} := by rfl

/-- Printed `21`-line union `exampled7PrintedC0 η ∪ exampled7C1 η ∪ exampled7C2 η` on `F_7`. -/
noncomputable def exampled7Printed (η : ℂ) : Set (Set (ℙ ℂ (Fin 4 → ℂ))) :=
  exampled7PrintedC0 η ∪ exampled7C1 η ∪ exampled7C2 η
/-- Definitional unfolding of `exampled7Printed`. -/
theorem exampled7Printed_def (η : ℂ) :
    exampled7Printed η = exampled7PrintedC0 η ∪ exampled7C1 η ∪ exampled7C2 η := by rfl

/-- Repaired `21`-line skew family `exampled7RepairedC0 η ∪ exampled7C1 η ∪ exampled7C2 η`
on `F_7`. -/
noncomputable def exampled7Repaired (η : ℂ) : Set (Set (ℙ ℂ (Fin 4 → ℂ))) :=
  exampled7RepairedC0 η ∪ exampled7C1 η ∪ exampled7C2 η
/-- Definitional unfolding of `exampled7Repaired`. -/
theorem exampled7Repaired_def (η : ℂ) :
    exampled7Repaired η = exampled7RepairedC0 η ∪ exampled7C1 η ∪ exampled7C2 η := by rfl

/-- For `IsPrimitiveRoot η 7`, `exampled7Printed η` is not skew (`L^0_{6,1}` meets `L^1_{5,5}`). -/
theorem not_isSkewFamily_exampled7Printed {η : ℂ} (hη : IsPrimitiveRoot η 7) :
    ¬ IsSkewFamily (exampled7Printed η) := by
  refine not_isSkewFamily_of_mem_line0_line1 hη (6 : Fin 7) (1 : Fin 7) (5 : Fin 7) (5 : Fin 7)
    ?_ ?_ ?_
  · simp [exampled7Printed_def, exampled7PrintedC0_def]
  · simp [exampled7Printed_def, exampled7C1_def]
  · rw [phiRevMinusMap_eq]; decide

/-- Existential witness that `exampled7Printed η` is not skew for a primitive seventh root `η`. -/
theorem exists_not_isSkewFamily_exampled7Printed :
    ∃ η : ℂ, IsPrimitiveRoot η 7 ∧ ¬ IsSkewFamily (exampled7Printed η) := by
  obtain ⟨η, hη⟩ := exists_isPrimitiveRoot_complex (by decide : 1 ≤ 7)
  exact ⟨η, hη, not_isSkewFamily_exampled7Printed hη⟩

private def exampled7Pairs0 : Finset (Fin 7 × Fin 7) :=
  {(0, 0), (3, 1), (2, 2), (5, 3), (4, 4), (6, 5), (1, 6)}
private def exampled7Pairs1 : Finset (Fin 7 × Fin 7) :=
  {(4, 0), (4, 2), (5, 3), (5, 4), (5, 5), (6, 1), (6, 6)}
private def exampled7Pairs2 : Finset (Fin 7 × Fin 7) :=
  {(2, 0), (2, 5), (2, 6), (3, 1), (3, 2), (3, 3), (6, 4)}

private lemma exampled7Repaired_skew_and_ncard {η : ℂ} (hη : IsPrimitiveRoot η 7) :
    IsSkewFamilyIn (fermatLines 7) (exampled7Repaired η) ∧ (exampled7Repaired η).ncard = 21 := by
  rw [exampled7Repaired_def]
  refine isSkewFamilyIn_and_ncard_of_finset_pairs (by decide : 3 ≤ 7) (by decide : Odd 7) hη
    exampled7Pairs0 exampled7Pairs1 exampled7Pairs2 ?_ ?_ ?_ ?_
  · simp [exampled7RepairedC0_def, exampled7Pairs0]
  · simp [exampled7C1_def, exampled7Pairs1]
  · simp [exampled7C2_def, exampled7Pairs2]
  · unfold finiteTripleCond
    rw [phiPlusMap_eq, phiRevMinusMap_eq, psiMap_eq]
    decide

/-- For `IsPrimitiveRoot η 7`, `exampled7Repaired η` is a skew subfamily of `fermatLines 7`. -/
theorem isSkewFamilyIn_exampled7Repaired {η : ℂ} (hη : IsPrimitiveRoot η 7) :
    IsSkewFamilyIn (fermatLines 7) (exampled7Repaired η) :=
  (exampled7Repaired_skew_and_ncard hη).1

/-- For `IsPrimitiveRoot η 7`, `(exampled7Repaired η).ncard = 21`. -/
theorem ncard_exampled7Repaired {η : ℂ} (hη : IsPrimitiveRoot η 7) :
    (exampled7Repaired η).ncard = 21 :=
  (exampled7Repaired_skew_and_ncard hη).2

/-- The degree-`7` Fermat surface `fermatSurface 7` has maximal skew-line cardinality `21`. -/
theorem fermatMaxSkew_seven : fermatMaxSkew 7 = 21 := by
  obtain ⟨η, hη⟩ := exists_isPrimitiveRoot_complex (by decide : 1 ≤ 7)
  exact fermatMaxSkew_eq_three_mul_of_witness (by decide : 3 ≤ 7)
    ⟨exampled7Repaired η, exampled7Repaired_skew_and_ncard hη⟩

end DegreeSeven

/-! ### Part 3: Degrees `d = 9` and `d = 11` benchmarks (`s(F_9) = 27`, `s(F_{11}) = 33`) -/

section DegreesNineAndEleven

/-- First-family line set `{L^0_{4,1}, L^0_{5,2}, L^0_{6,3}, L^0_{7,7}, L^0_{8,8}, L^0_{0,0},
L^0_{1,4}, L^0_{2,5}, L^0_{3,6}}` on `F_9`. -/
noncomputable def exampled9C0 (η : ℂ) : Set (Set (ℙ ℂ (Fin 4 → ℂ))) :=
  {fermatLine0 η 4 1, fermatLine0 η 5 2, fermatLine0 η 6 3, fermatLine0 η 7 7, fermatLine0 η 8 8,
    fermatLine0 η 0 0, fermatLine0 η 1 4, fermatLine0 η 2 5, fermatLine0 η 3 6}
/-- Definitional unfolding of `exampled9C0`. -/
theorem exampled9C0_def (η : ℂ) : exampled9C0 η =
    {fermatLine0 η 4 1, fermatLine0 η 5 2, fermatLine0 η 6 3, fermatLine0 η 7 7, fermatLine0 η 8 8,
      fermatLine0 η 0 0, fermatLine0 η 1 4, fermatLine0 η 2 5, fermatLine0 η 3 6} := by rfl

/-- Second-family line set `{L^1_{5,0}, L^1_{5,1}, L^1_{1,2}, L^1_{1,3}, L^1_{7,4}, L^1_{5,5},
L^1_{2,6}, L^1_{2,7}, L^1_{8,8}}` on `F_9`. -/
noncomputable def exampled9C1 (η : ℂ) : Set (Set (ℙ ℂ (Fin 4 → ℂ))) :=
  {fermatLine1 η 5 0, fermatLine1 η 5 1, fermatLine1 η 1 2, fermatLine1 η 1 3, fermatLine1 η 7 4,
    fermatLine1 η 5 5, fermatLine1 η 2 6, fermatLine1 η 2 7, fermatLine1 η 8 8}
/-- Definitional unfolding of `exampled9C1`. -/
theorem exampled9C1_def (η : ℂ) : exampled9C1 η =
    {fermatLine1 η 5 0, fermatLine1 η 5 1, fermatLine1 η 1 2, fermatLine1 η 1 3, fermatLine1 η 7 4,
      fermatLine1 η 5 5, fermatLine1 η 2 6, fermatLine1 η 2 7, fermatLine1 η 8 8} := by rfl

/-- Third-family line set (`v = -1`) `{L^2_{1,0}, L^2_{1,1}, L^2_{6,2}, L^2_{6,3}, L^2_{2,4},
L^2_{2,5}, L^2_{6,6}, L^2_{6,7}, L^2_{6,8}}` on `F_9`. -/
noncomputable def exampled9C2 (η : ℂ) : Set (Set (ℙ ℂ (Fin 4 → ℂ))) :=
  {fermatLine2 η (-1) 1 0, fermatLine2 η (-1) 1 1, fermatLine2 η (-1) 6 2, fermatLine2 η (-1) 6 3,
    fermatLine2 η (-1) 2 4, fermatLine2 η (-1) 2 5, fermatLine2 η (-1) 6 6,
    fermatLine2 η (-1) 6 7, fermatLine2 η (-1) 6 8}
/-- Definitional unfolding of `exampled9C2`. -/
theorem exampled9C2_def (η : ℂ) : exampled9C2 η =
    {fermatLine2 η (-1) 1 0, fermatLine2 η (-1) 1 1, fermatLine2 η (-1) 6 2,
      fermatLine2 η (-1) 6 3, fermatLine2 η (-1) 2 4, fermatLine2 η (-1) 2 5,
      fermatLine2 η (-1) 6 6, fermatLine2 η (-1) 6 7, fermatLine2 η (-1) 6 8} := by rfl

/-- The `27`-line skew family `exampled9C0 η ∪ exampled9C1 η ∪ exampled9C2 η` on `F_9`. -/
noncomputable def exampled9 (η : ℂ) : Set (Set (ℙ ℂ (Fin 4 → ℂ))) :=
  exampled9C0 η ∪ exampled9C1 η ∪ exampled9C2 η
/-- Definitional unfolding of `exampled9`. -/
theorem exampled9_def (η : ℂ) :
    exampled9 η = exampled9C0 η ∪ exampled9C1 η ∪ exampled9C2 η := by rfl

private def exampled9Pairs0 : Finset (Fin 9 × Fin 9) :=
  {(4, 1), (5, 2), (6, 3), (7, 7), (8, 8), (0, 0), (1, 4), (2, 5), (3, 6)}
private def exampled9Pairs1 : Finset (Fin 9 × Fin 9) :=
  {(5, 0), (5, 1), (1, 2), (1, 3), (7, 4), (5, 5), (2, 6), (2, 7), (8, 8)}
private def exampled9Pairs2 : Finset (Fin 9 × Fin 9) :=
  {(1, 0), (1, 1), (6, 2), (6, 3), (2, 4), (2, 5), (6, 6), (6, 7), (6, 8)}

private lemma exampled9_skew_and_ncard {η : ℂ} (hη : IsPrimitiveRoot η 9) :
    IsSkewFamilyIn (fermatLines 9) (exampled9 η) ∧ (exampled9 η).ncard = 27 := by
  rw [exampled9_def]
  refine isSkewFamilyIn_and_ncard_of_finset_pairs (by decide : 3 ≤ 9) (by decide : Odd 9) hη
    exampled9Pairs0 exampled9Pairs1 exampled9Pairs2 ?_ ?_ ?_ ?_
  · simp [exampled9C0_def, exampled9Pairs0]
  · simp [exampled9C1_def, exampled9Pairs1]
  · simp [exampled9C2_def, exampled9Pairs2]
  · unfold finiteTripleCond
    rw [phiPlusMap_eq, phiRevMinusMap_eq, psiMap_eq]
    decide

/-- For `IsPrimitiveRoot η 9`, `exampled9 η` is a skew subfamily of `fermatLines 9`. -/
theorem isSkewFamilyIn_exampled9 {η : ℂ} (hη : IsPrimitiveRoot η 9) :
    IsSkewFamilyIn (fermatLines 9) (exampled9 η) :=
  (exampled9_skew_and_ncard hη).1

/-- For `IsPrimitiveRoot η 9`, `(exampled9 η).ncard = 27`. -/
theorem ncard_exampled9 {η : ℂ} (hη : IsPrimitiveRoot η 9) :
    (exampled9 η).ncard = 27 :=
  (exampled9_skew_and_ncard hη).2

/-- The degree-`9` Fermat surface `fermatSurface 9` has maximal skew-line cardinality `27`. -/
theorem fermatMaxSkew_nine : fermatMaxSkew 9 = 27 := by
  obtain ⟨η, hη⟩ := exists_isPrimitiveRoot_complex (by decide : 1 ≤ 9)
  exact fermatMaxSkew_eq_three_mul_of_witness (by decide : 3 ≤ 9)
    ⟨exampled9 η, exampled9_skew_and_ncard hη⟩

/-- Printed first-family line set `{L^0_{5,0}, L^0_{6,1}, L^0_{7,2}, L^0_{8,3}, L^0_{9,7},
L^0_{10,8}, L^0_{0,9}, L^0_{1,4}, L^0_{2,5}, L^0_{3,6}, L^0_{4,10}}` on `F_{11}`. -/
noncomputable def exampled11PrintedC0 (η : ℂ) : Set (Set (ℙ ℂ (Fin 4 → ℂ))) :=
  {fermatLine0 η 5 0, fermatLine0 η 6 1, fermatLine0 η 7 2, fermatLine0 η 8 3,
    fermatLine0 η 9 7, fermatLine0 η 10 8, fermatLine0 η 0 9, fermatLine0 η 1 4,
    fermatLine0 η 2 5, fermatLine0 η 3 6, fermatLine0 η 4 10}
/-- Definitional unfolding of `exampled11PrintedC0`. -/
theorem exampled11PrintedC0_def (η : ℂ) : exampled11PrintedC0 η =
    {fermatLine0 η 5 0, fermatLine0 η 6 1, fermatLine0 η 7 2, fermatLine0 η 8 3,
      fermatLine0 η 9 7, fermatLine0 η 10 8, fermatLine0 η 0 9, fermatLine0 η 1 4,
      fermatLine0 η 2 5, fermatLine0 η 3 6, fermatLine0 η 4 10} := by rfl

/-- Transposed first-family line set `{L^0_{0,5}, L^0_{1,6}, L^0_{2,7}, L^0_{3,8}, L^0_{7,9},
L^0_{8,10}, L^0_{9,0}, L^0_{4,1}, L^0_{5,2}, L^0_{6,3}, L^0_{10,4}}` on `F_{11}`. -/
noncomputable def exampled11RepairedC0 (η : ℂ) : Set (Set (ℙ ℂ (Fin 4 → ℂ))) :=
  {fermatLine0 η 0 5, fermatLine0 η 1 6, fermatLine0 η 2 7, fermatLine0 η 3 8,
    fermatLine0 η 7 9, fermatLine0 η 8 10, fermatLine0 η 9 0, fermatLine0 η 4 1,
    fermatLine0 η 5 2, fermatLine0 η 6 3, fermatLine0 η 10 4}
/-- Definitional unfolding of `exampled11RepairedC0`. -/
theorem exampled11RepairedC0_def (η : ℂ) : exampled11RepairedC0 η =
    {fermatLine0 η 0 5, fermatLine0 η 1 6, fermatLine0 η 2 7, fermatLine0 η 3 8,
      fermatLine0 η 7 9, fermatLine0 η 8 10, fermatLine0 η 9 0, fermatLine0 η 4 1,
      fermatLine0 η 5 2, fermatLine0 η 6 3, fermatLine0 η 10 4} := by rfl

/-- Second-family line set `{L^1_{8,0}, L^1_{8,1}, L^1_{4,2}, L^1_{4,3}, L^1_{0,4}, L^1_{0,5},
L^1_{7,6}, L^1_{7,7}, L^1_{4,8}, L^1_{1,9}, L^1_{1,10}}` on `F_{11}`. -/
noncomputable def exampled11C1 (η : ℂ) : Set (Set (ℙ ℂ (Fin 4 → ℂ))) :=
  {fermatLine1 η 8 0, fermatLine1 η 8 1, fermatLine1 η 4 2, fermatLine1 η 4 3,
    fermatLine1 η 0 4, fermatLine1 η 0 5, fermatLine1 η 7 6, fermatLine1 η 7 7,
    fermatLine1 η 4 8, fermatLine1 η 1 9, fermatLine1 η 1 10}
/-- Definitional unfolding of `exampled11C1`. -/
theorem exampled11C1_def (η : ℂ) : exampled11C1 η =
    {fermatLine1 η 8 0, fermatLine1 η 8 1, fermatLine1 η 4 2, fermatLine1 η 4 3,
      fermatLine1 η 0 4, fermatLine1 η 0 5, fermatLine1 η 7 6, fermatLine1 η 7 7,
      fermatLine1 η 4 8, fermatLine1 η 1 9, fermatLine1 η 1 10} := by rfl

/-- Third-family line set (`v = -1`) `{L^2_{1,0}, L^2_{1,1}, L^2_{1,2}, L^2_{6,3}, L^2_{6,4},
L^2_{6,5}, L^2_{2,6}, L^2_{8,7}, L^2_{8,8}, L^2_{8,9}, L^2_{8,10}}` on `F_{11}`. -/
noncomputable def exampled11C2 (η : ℂ) : Set (Set (ℙ ℂ (Fin 4 → ℂ))) :=
  {fermatLine2 η (-1) 1 0, fermatLine2 η (-1) 1 1, fermatLine2 η (-1) 1 2,
    fermatLine2 η (-1) 6 3, fermatLine2 η (-1) 6 4, fermatLine2 η (-1) 6 5,
    fermatLine2 η (-1) 2 6, fermatLine2 η (-1) 8 7, fermatLine2 η (-1) 8 8,
    fermatLine2 η (-1) 8 9, fermatLine2 η (-1) 8 10}
/-- Definitional unfolding of `exampled11C2`. -/
theorem exampled11C2_def (η : ℂ) : exampled11C2 η =
    {fermatLine2 η (-1) 1 0, fermatLine2 η (-1) 1 1, fermatLine2 η (-1) 1 2,
      fermatLine2 η (-1) 6 3, fermatLine2 η (-1) 6 4, fermatLine2 η (-1) 6 5,
      fermatLine2 η (-1) 2 6, fermatLine2 η (-1) 8 7, fermatLine2 η (-1) 8 8,
      fermatLine2 η (-1) 8 9, fermatLine2 η (-1) 8 10} := by rfl

/-- Printed `33`-line union `exampled11PrintedC0 η ∪ exampled11C1 η ∪ exampled11C2 η`
on `F_{11}`. -/
noncomputable def exampled11Printed (η : ℂ) : Set (Set (ℙ ℂ (Fin 4 → ℂ))) :=
  exampled11PrintedC0 η ∪ exampled11C1 η ∪ exampled11C2 η
/-- Definitional unfolding of `exampled11Printed`. -/
theorem exampled11Printed_def (η : ℂ) :
    exampled11Printed η = exampled11PrintedC0 η ∪ exampled11C1 η ∪ exampled11C2 η := by rfl

/-- Repaired `33`-line skew family `exampled11RepairedC0 η ∪ exampled11C1 η ∪ exampled11C2 η`
on `F_{11}`. -/
noncomputable def exampled11Repaired (η : ℂ) : Set (Set (ℙ ℂ (Fin 4 → ℂ))) :=
  exampled11RepairedC0 η ∪ exampled11C1 η ∪ exampled11C2 η
/-- Definitional unfolding of `exampled11Repaired`. -/
theorem exampled11Repaired_def (η : ℂ) :
    exampled11Repaired η = exampled11RepairedC0 η ∪ exampled11C1 η ∪ exampled11C2 η := by rfl

/-- For `IsPrimitiveRoot η 11`, `exampled11Printed η` is not skew (`L^0_{1,4}` meets
`L^1_{8,0}`). -/
theorem not_isSkewFamily_exampled11Printed {η : ℂ} (hη : IsPrimitiveRoot η 11) :
    ¬ IsSkewFamily (exampled11Printed η) := by
  refine not_isSkewFamily_of_mem_line0_line1 hη (1 : Fin 11) (4 : Fin 11)
    (8 : Fin 11) (0 : Fin 11) ?_ ?_ ?_
  · simp [exampled11Printed_def, exampled11PrintedC0_def]
  · simp [exampled11Printed_def, exampled11C1_def]
  · rw [phiRevMinusMap_eq]; decide

/-- Existential witness that `exampled11Printed η` is not skew for a primitive eleventh root `η`. -/
theorem exists_not_isSkewFamily_exampled11Printed :
    ∃ η : ℂ, IsPrimitiveRoot η 11 ∧ ¬ IsSkewFamily (exampled11Printed η) := by
  obtain ⟨η, hη⟩ := exists_isPrimitiveRoot_complex (by decide : 1 ≤ 11)
  exact ⟨η, hη, not_isSkewFamily_exampled11Printed hη⟩

private def exampled11Pairs0 : Finset (Fin 11 × Fin 11) :=
  {(0, 5), (1, 6), (2, 7), (3, 8), (7, 9), (8, 10), (9, 0), (4, 1), (5, 2), (6, 3), (10, 4)}
private def exampled11Pairs1 : Finset (Fin 11 × Fin 11) :=
  {(8, 0), (8, 1), (4, 2), (4, 3), (0, 4), (0, 5), (7, 6), (7, 7), (4, 8), (1, 9), (1, 10)}
private def exampled11Pairs2 : Finset (Fin 11 × Fin 11) :=
  {(1, 0), (1, 1), (1, 2), (6, 3), (6, 4), (6, 5), (2, 6), (8, 7), (8, 8), (8, 9), (8, 10)}

private lemma exampled11Repaired_skew_and_ncard {η : ℂ} (hη : IsPrimitiveRoot η 11) :
    IsSkewFamilyIn (fermatLines 11) (exampled11Repaired η) ∧
      (exampled11Repaired η).ncard = 33 := by
  rw [exampled11Repaired_def]
  refine isSkewFamilyIn_and_ncard_of_finset_pairs (by decide : 3 ≤ 11) (by decide : Odd 11) hη
    exampled11Pairs0 exampled11Pairs1 exampled11Pairs2 ?_ ?_ ?_ ?_
  · simp [exampled11RepairedC0_def, exampled11Pairs0]
  · simp [exampled11C1_def, exampled11Pairs1]
  · simp [exampled11C2_def, exampled11Pairs2]
  · unfold finiteTripleCond
    rw [phiPlusMap_eq, phiRevMinusMap_eq, psiMap_eq]
    decide

/-- For `IsPrimitiveRoot η 11`, `exampled11Repaired η` is a skew subfamily of `fermatLines 11`. -/
theorem isSkewFamilyIn_exampled11Repaired {η : ℂ} (hη : IsPrimitiveRoot η 11) :
    IsSkewFamilyIn (fermatLines 11) (exampled11Repaired η) :=
  (exampled11Repaired_skew_and_ncard hη).1

/-- For `IsPrimitiveRoot η 11`, `(exampled11Repaired η).ncard = 33`. -/
theorem ncard_exampled11Repaired {η : ℂ} (hη : IsPrimitiveRoot η 11) :
    (exampled11Repaired η).ncard = 33 :=
  (exampled11Repaired_skew_and_ncard hη).2

/-- The degree-`11` Fermat surface `fermatSurface 11` has maximal skew-line cardinality `33`. -/
theorem fermatMaxSkew_eleven : fermatMaxSkew 11 = 33 := by
  obtain ⟨η, hη⟩ := exists_isPrimitiveRoot_complex (by decide : 1 ≤ 11)
  exact fermatMaxSkew_eq_three_mul_of_witness (by decide : 3 ≤ 11)
    ⟨exampled11Repaired η, exampled11Repaired_skew_and_ncard hη⟩

end DegreesNineAndEleven

/-! ### Part 4: Odd degrees `d = 4 * k + 1` (`3 ≤ k`) -/

section OddDegreesModFourOne

/-- Four-stratum first-family line set `C^0` on `F_{4k+1}` (`k ≥ 3`). -/
noncomputable def oddEvenNC0 (k : ℕ) (η : ℂ) : Set (Set (ℙ ℂ (Fin 4 → ℂ))) :=
  {ℓ | ∃ i ≤ k, ℓ = fermatLine0 η (1 + i) (2 * k + i)} ∪
  {ℓ | ∃ i, 2 ≤ i ∧ i < k ∧ ℓ = fermatLine0 η (k + i) (k + i)} ∪
  {ℓ | ∃ i ≤ k, ℓ = fermatLine0 η (2 * k + i) (1 + i)} ∪
  {ℓ | ∃ i, 1 ≤ i ∧ i ≤ k + 1 ∧ ℓ = fermatLine0 η (3 * k + i) (3 * k + i)}
/-- Definitional unfolding of `oddEvenNC0`. -/
theorem oddEvenNC0_def (k : ℕ) (η : ℂ) : oddEvenNC0 k η =
    {ℓ | ∃ i ≤ k, ℓ = fermatLine0 η (1 + i) (2 * k + i)} ∪
    {ℓ | ∃ i, 2 ≤ i ∧ i < k ∧ ℓ = fermatLine0 η (k + i) (k + i)} ∪
    {ℓ | ∃ i ≤ k, ℓ = fermatLine0 η (2 * k + i) (1 + i)} ∪
    {ℓ | ∃ i, 1 ≤ i ∧ i ≤ k + 1 ∧ ℓ = fermatLine0 η (3 * k + i) (3 * k + i)} := by rfl

/-- Six-stratum second-family line set `C^1` on `F_{4k+1}` (`k ≥ 3`). -/
noncomputable def oddEvenNC1 (k : ℕ) (η : ℂ) : Set (Set (ℙ ℂ (Fin 4 → ℂ))) :=
  {ℓ | ∃ i, 1 ≤ i ∧ i < k ∧ ℓ = fermatLine1 η (2 * k + 1) (2 * k + i)} ∪
  {fermatLine1 η (3 * k + 1) (2 * k)} ∪
  {ℓ | ∃ i < k, ℓ = fermatLine1 η 1 (k + i)} ∪
  {ℓ | ∃ i < k, ℓ = fermatLine1 η (2 * k + 1) i} ∪
  {fermatLine1 η (3 * k + 2) (4 * k)} ∪
  {ℓ | ∃ i < k, ℓ = fermatLine1 η 2 (3 * k + i)}
/-- Definitional unfolding of `oddEvenNC1`. -/
theorem oddEvenNC1_def (k : ℕ) (η : ℂ) : oddEvenNC1 k η =
    {ℓ | ∃ i, 1 ≤ i ∧ i < k ∧ ℓ = fermatLine1 η (2 * k + 1) (2 * k + i)} ∪
    {fermatLine1 η (3 * k + 1) (2 * k)} ∪
    {ℓ | ∃ i < k, ℓ = fermatLine1 η 1 (k + i)} ∪
    {ℓ | ∃ i < k, ℓ = fermatLine1 η (2 * k + 1) i} ∪
    {fermatLine1 η (3 * k + 2) (4 * k)} ∪
    {ℓ | ∃ i < k, ℓ = fermatLine1 η 2 (3 * k + i)} := by rfl

/-- Four-stratum third-family line set `C^2` (`v = -1`) on `F_{4k+1}` (`k ≥ 3`). -/
noncomputable def oddEvenNC2 (k : ℕ) (η : ℂ) : Set (Set (ℙ ℂ (Fin 4 → ℂ))) :=
  {ℓ | ∃ i < k, ℓ = fermatLine2 η (-1) 1 i} ∪
  {ℓ | ∃ i ≤ k, ℓ = fermatLine2 η (-1) (2 * k + 2) (3 * k + i)} ∪
  {ℓ | ∃ i < k, ℓ = fermatLine2 η (-1) 2 (2 * k + i)} ∪
  {ℓ | ∃ i < k, ℓ = fermatLine2 η (-1) (2 * k + 2) (k + i)}
/-- Definitional unfolding of `oddEvenNC2`. -/
theorem oddEvenNC2_def (k : ℕ) (η : ℂ) : oddEvenNC2 k η =
    {ℓ | ∃ i < k, ℓ = fermatLine2 η (-1) 1 i} ∪
    {ℓ | ∃ i ≤ k, ℓ = fermatLine2 η (-1) (2 * k + 2) (3 * k + i)} ∪
    {ℓ | ∃ i < k, ℓ = fermatLine2 η (-1) 2 (2 * k + i)} ∪
    {ℓ | ∃ i < k, ℓ = fermatLine2 η (-1) (2 * k + 2) (k + i)} := by rfl

/-- Combined `3(4k + 1)`-line skew family `oddEvenNC0 k η ∪ oddEvenNC1 k η ∪ oddEvenNC2 k η`
on `F_{4k+1}`. -/
noncomputable def oddEvenNFamily (k : ℕ) (η : ℂ) : Set (Set (ℙ ℂ (Fin 4 → ℂ))) :=
  oddEvenNC0 k η ∪ oddEvenNC1 k η ∪ oddEvenNC2 k η
/-- Definitional unfolding of `oddEvenNFamily`. -/
theorem oddEvenNFamily_def (k : ℕ) (η : ℂ) :
    oddEvenNFamily k η = oddEvenNC0 k η ∪ oddEvenNC1 k η ∪ oddEvenNC2 k η := by rfl

private def oddEvenNPair0 {k : ℕ} (hk : 3 ≤ k) (a : Fin (4 * k + 1)) : Fin (4 * k + 1) :=
  if h0 : (a : ℕ) = 0 then ⟨0, by omega⟩
  else if h1 : (a : ℕ) ≤ k + 1 then ⟨2 * k + ((a : ℕ) - 1), by omega⟩
  else if h2 : (a : ℕ) < 2 * k then a
  else if h3 : (a : ℕ) ≤ 3 * k then ⟨1 + ((a : ℕ) - 2 * k), by omega⟩
  else a

private def oddEvenNCol1 {k : ℕ} (hk : 3 ≤ k) (j : Fin (4 * k + 1)) : Fin (4 * k + 1) :=
  if (j : ℕ) < k then ⟨2 * k + 1, by omega⟩
  else if (j : ℕ) < 2 * k then ⟨1, by omega⟩
  else if (j : ℕ) = 2 * k then ⟨3 * k + 1, by omega⟩
  else if (j : ℕ) < 3 * k then ⟨2 * k + 1, by omega⟩
  else if (j : ℕ) < 4 * k then ⟨2, by omega⟩
  else ⟨3 * k + 2, by omega⟩

private def oddEvenNCol2 {k : ℕ} (hk : 3 ≤ k) (j : Fin (4 * k + 1)) : Fin (4 * k + 1) :=
  if (j : ℕ) < k then ⟨1, by omega⟩
  else if (j : ℕ) < 2 * k then ⟨2 * k + 2, by omega⟩
  else if (j : ℕ) < 3 * k then ⟨2, by omega⟩
  else ⟨2 * k + 2, by omega⟩

private lemma val_oddEvenNPair0 {k : ℕ} (hk : 3 ≤ k) (a : Fin (4 * k + 1)) :
    (oddEvenNPair0 hk a : ℕ) =
      if (a : ℕ) = 0 then 0
      else if (a : ℕ) ≤ k + 1 then 2 * k + ((a : ℕ) - 1)
      else if (a : ℕ) < 2 * k then (a : ℕ)
      else if (a : ℕ) ≤ 3 * k then 1 + ((a : ℕ) - 2 * k)
      else (a : ℕ) := by
  dsimp only [oddEvenNPair0]; split_ifs <;> rfl

private lemma val_oddEvenNCol1 {k : ℕ} (hk : 3 ≤ k) (j : Fin (4 * k + 1)) :
    (oddEvenNCol1 hk j : ℕ) =
      if (j : ℕ) < k then 2 * k + 1
      else if (j : ℕ) < 2 * k then 1
      else if (j : ℕ) = 2 * k then 3 * k + 1
      else if (j : ℕ) < 3 * k then 2 * k + 1
      else if (j : ℕ) < 4 * k then 2
      else 3 * k + 2 := by
  dsimp only [oddEvenNCol1]; split_ifs <;> rfl

private lemma val_oddEvenNCol2 {k : ℕ} (hk : 3 ≤ k) (j : Fin (4 * k + 1)) :
    (oddEvenNCol2 hk j : ℕ) =
      if (j : ℕ) < k then 1
      else if (j : ℕ) < 2 * k then 2 * k + 2
      else if (j : ℕ) < 3 * k then 2
      else 2 * k + 2 := by
  dsimp only [oddEvenNCol2]; split_ifs <;> rfl

private lemma oddEvenNC0_eq_range {k : ℕ} (hk : 3 ≤ k) {η : ℂ} (hη : η ^ (4 * k + 1) = 1) :
    oddEvenNC0 k η = Set.range fun a : Fin (4 * k + 1) ↦
      fermatLine0 η a (oddEvenNPair0 hk a) := by
  ext ℓ; rw [oddEvenNC0_def]; constructor
  · rintro (((⟨i, hi, rfl⟩ | ⟨i, h2, hi, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, h1, hi, rfl⟩)
    · refine ⟨⟨1 + i, by omega⟩, ?_⟩
      simp only [val_oddEvenNPair0]; congr 1; split_ifs <;> omega
    · refine ⟨⟨k + i, by omega⟩, ?_⟩
      simp only [val_oddEvenNPair0]; congr 1; split_ifs <;> omega
    · refine ⟨⟨2 * k + i, by omega⟩, ?_⟩
      simp only [val_oddEvenNPair0]; congr 1; split_ifs <;> omega
    · rcases eq_or_lt_of_le hi with rfl | hlt
      · refine ⟨⟨0, by omega⟩, ?_⟩
        simp only [val_oddEvenNPair0, ↓reduceIte]
        rw [show 3 * k + (k + 1) = 4 * k + 1 by omega,
          ← fermatLine0_mod hη (4 * k + 1) (4 * k + 1), Nat.mod_self]
      · refine ⟨⟨3 * k + i, by omega⟩, ?_⟩
        simp only [val_oddEvenNPair0]; congr 1; split_ifs <;> omega
  · rintro ⟨a, rfl⟩; have ha := a.isLt
    dsimp only; rw [val_oddEvenNPair0]; split_ifs with h0 h1 h2 h3
    · right; refine ⟨k + 1, by omega, le_rfl, ?_⟩
      rw [h0, show 3 * k + (k + 1) = 4 * k + 1 by omega,
        ← fermatLine0_mod hη (4 * k + 1) (4 * k + 1), Nat.mod_self]
    · left; left; left; exact ⟨(a : ℕ) - 1, by omega, by congr 1; omega⟩
    · left; left; right; exact ⟨(a : ℕ) - k, by omega, by omega, by congr 1 <;> omega⟩
    · left; right; exact ⟨(a : ℕ) - 2 * k, by omega, by congr 1; omega⟩
    · right; exact ⟨(a : ℕ) - 3 * k, by omega, by omega, by congr 1 <;> omega⟩

private lemma oddEvenNC1_eq_range {k : ℕ} (hk : 3 ≤ k) (η : ℂ) :
    oddEvenNC1 k η = Set.range fun j : Fin (4 * k + 1) ↦
      fermatLine1 η (oddEvenNCol1 hk j) j := by
  ext ℓ; rw [oddEvenNC1_def]; constructor
  · rintro (((((⟨i, h1, hi, rfl⟩ | rfl) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | rfl) | ⟨i, hi, rfl⟩)
    · refine ⟨⟨2 * k + i, by omega⟩, ?_⟩
      simp only [val_oddEvenNCol1]; congr 1; split_ifs <;> omega
    · refine ⟨⟨2 * k, by omega⟩, ?_⟩
      simp only [val_oddEvenNCol1]; congr 1; split_ifs <;> omega
    · refine ⟨⟨k + i, by omega⟩, ?_⟩
      simp only [val_oddEvenNCol1]; congr 1; split_ifs <;> omega
    · refine ⟨⟨i, by omega⟩, ?_⟩
      simp only [val_oddEvenNCol1]; congr 1; split_ifs; omega
    · refine ⟨⟨4 * k, by omega⟩, ?_⟩
      simp only [val_oddEvenNCol1]; congr 1; split_ifs <;> omega
    · refine ⟨⟨3 * k + i, by omega⟩, ?_⟩
      simp only [val_oddEvenNCol1]; congr 1; split_ifs <;> omega
  · rintro ⟨j, rfl⟩; have hj := j.isLt
    dsimp only; rw [val_oddEvenNCol1]; split_ifs with h1 h2 h3 h4 h5
    · left; left; right; exact ⟨j, h1, rfl⟩
    · left; left; left; right; exact ⟨(j : ℕ) - k, by omega, by congr 1; omega⟩
    · left; left; left; left; right; rw [h3]; rfl
    · left; left; left; left; left
      exact ⟨(j : ℕ) - 2 * k, by omega, by omega, by congr 1; omega⟩
    · right; exact ⟨(j : ℕ) - 3 * k, by omega, by congr 1; omega⟩
    · left; right; have hj4 : (j : ℕ) = 4 * k := by omega
      rw [hj4]; rfl

private lemma oddEvenNC2_eq_range {k : ℕ} (hk : 3 ≤ k) (η : ℂ) :
    oddEvenNC2 k η = Set.range fun j : Fin (4 * k + 1) ↦
      fermatLine2 η (-1) (oddEvenNCol2 hk j) j := by
  ext ℓ; rw [oddEvenNC2_def]; constructor
  · rintro (((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩)
    · refine ⟨⟨i, by omega⟩, ?_⟩
      simp only [val_oddEvenNCol2]; congr 1; split_ifs; omega
    · refine ⟨⟨3 * k + i, by omega⟩, ?_⟩
      simp only [val_oddEvenNCol2]; congr 1; split_ifs <;> omega
    · refine ⟨⟨2 * k + i, by omega⟩, ?_⟩
      simp only [val_oddEvenNCol2]; congr 1; split_ifs <;> omega
    · refine ⟨⟨k + i, by omega⟩, ?_⟩
      simp only [val_oddEvenNCol2]; congr 1; split_ifs <;> omega
  · rintro ⟨j, rfl⟩; have hj := j.isLt
    dsimp only; rw [val_oddEvenNCol2]; split_ifs with h1 h2 h3
    · left; left; left; exact ⟨j, h1, rfl⟩
    · right; exact ⟨(j : ℕ) - k, by omega, by congr 1; omega⟩
    · left; right; exact ⟨(j : ℕ) - 2 * k, by omega, by congr 1; omega⟩
    · left; left; right; exact ⟨(j : ℕ) - 3 * k, by omega, by congr 1; omega⟩

private lemma val_phiPlus_oddEvenNCol1 {k : ℕ} [NeZero (4 * k + 1)] (hk : 3 ≤ k)
    (j : Fin (4 * k + 1)) :
    (phiPlusMap (4 * k + 1) (oddEvenNCol1 hk j, j) : ℕ) =
      if (j : ℕ) < k then (j : ℕ) + (2 * k + 1)
      else if (j : ℕ) < 2 * k then (j : ℕ) + 1
      else if (j : ℕ) = 2 * k then k
      else if (j : ℕ) < 3 * k then (j : ℕ) - 2 * k
      else if (j : ℕ) + 1 < 4 * k then (j : ℕ) + 2
      else if (j : ℕ) + 1 = 4 * k then 0
      else 3 * k + 1 := by
  have hj := j.isLt
  rw [val_phiPlusMap, val_oddEvenNCol1]
  split_ifs <;> omega

private lemma val_phiPlus_oddEvenNCol2 {k : ℕ} [NeZero (4 * k + 1)] (hk : 3 ≤ k)
    (j : Fin (4 * k + 1)) :
    (phiPlusMap (4 * k + 1) (oddEvenNCol2 hk j, j) : ℕ) =
      if (j : ℕ) < k then (j : ℕ) + 1
      else if (j : ℕ) + 1 < 2 * k then (j : ℕ) + (2 * k + 2)
      else if (j : ℕ) + 1 = 2 * k then 0
      else if (j : ℕ) < 3 * k then (j : ℕ) + 2
      else (j : ℕ) + 1 - 2 * k := by
  have hj := j.isLt
  rw [val_phiPlusMap, val_oddEvenNCol2]
  split_ifs <;> omega

private lemma oddEvenNFamily_skew_and_ncard {k : ℕ} (hk : 3 ≤ k) {η : ℂ}
    (hη : IsPrimitiveRoot η (4 * k + 1)) :
    IsSkewFamilyIn (fermatLines (4 * k + 1)) (oddEvenNFamily k η) ∧
      (oddEvenNFamily k η).ncard = 3 * (4 * k + 1) := by
  let d := 4 * k + 1
  have : NeZero d := ⟨by omega⟩
  have hd_odd : Odd d := ⟨2 * k, by omega⟩
  rw [oddEvenNFamily_def]
  refine isSkewFamilyIn_and_ncard_of_param (d := d) (by omega) hd_odd hη
    (oddEvenNPair0 hk) (oddEvenNCol1 hk) (oddEvenNCol2 hk)
    (oddEvenNC0_eq_range hk hη.pow_eq_one) (oddEvenNC1_eq_range hk η) (oddEvenNC2_eq_range hk η)
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro a₁ a₂ h
    have hv := congrArg Fin.val h; have ha1 := a₁.isLt; have ha2 := a₂.isLt
    rw [val_oddEvenNPair0, val_oddEvenNPair0] at hv
    split_ifs at hv <;> ext <;> omega
  · intro j₁ j₂ h
    have hv := congrArg Fin.val h; have hj1 := j₁.isLt; have hj2 := j₂.isLt
    rw [val_phiPlus_oddEvenNCol1, val_phiPlus_oddEvenNCol1] at hv
    split_ifs at hv <;> ext <;> omega
  · intro j₁ j₂ h
    have hv := congrArg Fin.val h; have hj1 := j₁.isLt; have hj2 := j₂.isLt
    rw [val_phiPlus_oddEvenNCol2, val_phiPlus_oddEvenNCol2] at hv
    split_ifs at hv <;> ext <;> omega
  · intro a j h
    have hv := congrArg Fin.val h; have ha := a.isLt
    have ht1 : (oddEvenNCol1 hk j : ℕ) = 1 ∨ (oddEvenNCol1 hk j : ℕ) = 2 ∨
        (oddEvenNCol1 hk j : ℕ) = 2 * k + 1 ∨ (oddEvenNCol1 hk j : ℕ) = 3 * k + 1 ∨
        (oddEvenNCol1 hk j : ℕ) = 3 * k + 2 := by
      rw [val_oddEvenNCol1]; split_ifs <;> simp
    rw [val_phiRevMinusMap, val_oddEvenNPair0] at hv
    split_ifs at hv <;> omega
  · intro a j h
    have hv := congrArg Fin.val h; have ha := a.isLt
    have ht2 : (oddEvenNCol2 hk j : ℕ) = 1 ∨ (oddEvenNCol2 hk j : ℕ) = 2 ∨
        (oddEvenNCol2 hk j : ℕ) = 2 * k + 2 := by
      rw [val_oddEvenNCol2]; split_ifs <;> simp
    rw [val_phiPlusMap, val_oddEvenNPair0] at hv
    split_ifs at hv <;> omega
  · intro j₁ j₂ h
    have hv := congrArg Fin.val h
    have hge : 2 * k + 1 ≤ (psiMap d (oddEvenNCol1 hk j₁, j₁) : ℕ) := by
      have hj1 := j₁.isLt; rw [val_psiMap, val_oddEvenNCol1]; split_ifs <;> omega
    have hle : (psiMap d (oddEvenNCol2 hk j₂, j₂) : ℕ) ≤ 2 * k := by
      have hj2 := j₂.isLt; rw [val_psiMap, val_oddEvenNCol2]; split_ifs <;> omega
    omega

/-- For `3 ≤ k` and `IsPrimitiveRoot η (4 * k + 1)`, `oddEvenNFamily k η` is a skew subfamily of
`fermatLines (4 * k + 1)`. -/
theorem isSkewFamilyIn_oddEvenNFamily {k : ℕ} (hk : 3 ≤ k) {η : ℂ}
    (hη : IsPrimitiveRoot η (4 * k + 1)) :
    IsSkewFamilyIn (fermatLines (4 * k + 1)) (oddEvenNFamily k η) :=
  (oddEvenNFamily_skew_and_ncard hk hη).1

/-- For `3 ≤ k` and `IsPrimitiveRoot η (4 * k + 1)`, `oddEvenNFamily k η` has cardinality
`3 * (4 * k + 1)`. -/
theorem ncard_oddEvenNFamily {k : ℕ} (hk : 3 ≤ k) {η : ℂ}
    (hη : IsPrimitiveRoot η (4 * k + 1)) :
    (oddEvenNFamily k η).ncard = 3 * (4 * k + 1) :=
  (oddEvenNFamily_skew_and_ncard hk hη).2

/-- For `3 ≤ k`, the Fermat surface `fermatSurface (4 * k + 1)` has maximal skew-line cardinality
`3 * (4 * k + 1)`. -/
theorem fermatMaxSkew_four_mul_add_one {k : ℕ} (hk : 3 ≤ k) :
    fermatMaxSkew (4 * k + 1) = 3 * (4 * k + 1) := by
  obtain ⟨η, hη⟩ := exists_isPrimitiveRoot_complex (d := 4 * k + 1) (by omega)
  exact fermatMaxSkew_eq_three_mul_of_witness (by omega)
    ⟨oddEvenNFamily k η, oddEvenNFamily_skew_and_ncard hk hη⟩

end OddDegreesModFourOne

/-! ### Part 5: Odd degrees `d = 4 * k + 3` (`3 ≤ k`) -/

section OddDegreesModFourThree

/-- Printed first-family line set on `F_{4k+3}` (`k ≥ 3`). -/
noncomputable def oddOddNPrintedC0 (k : ℕ) (η : ℂ) : Set (Set (ℙ ℂ (Fin 4 → ℂ))) :=
  {ℓ | ∃ i ≤ k + 1, ℓ = fermatLine0 η (2 * k + 1 + i) 0} ∪
  {ℓ | ∃ i, 1 ≤ i ∧ i ≤ k + 2 ∧ ℓ = fermatLine0 η (k + 1 + i) (3 * k + i)} ∪
  {ℓ | ∃ i ≤ k + 1, ℓ = fermatLine0 η (2 + i) (2 * k - 1 + i)} ∪
  {ℓ | ∃ i, i + 4 ≤ k ∧ ℓ = fermatLine0 η (k + 4 + i) (k + 2 + i)}
/-- Definitional unfolding of `oddOddNPrintedC0`. -/
theorem oddOddNPrintedC0_def (k : ℕ) (η : ℂ) : oddOddNPrintedC0 k η =
    {ℓ | ∃ i ≤ k + 1, ℓ = fermatLine0 η (2 * k + 1 + i) 0} ∪
    {ℓ | ∃ i, 1 ≤ i ∧ i ≤ k + 2 ∧ ℓ = fermatLine0 η (k + 1 + i) (3 * k + i)} ∪
    {ℓ | ∃ i ≤ k + 1, ℓ = fermatLine0 η (2 + i) (2 * k - 1 + i)} ∪
    {ℓ | ∃ i, i + 4 ≤ k ∧ ℓ = fermatLine0 η (k + 4 + i) (k + 2 + i)} := by rfl

/-- Printed second-family line set on `F_{4k+3}` (`k ≥ 3`). -/
noncomputable def oddOddNPrintedC1 (k : ℕ) (η : ℂ) : Set (Set (ℙ ℂ (Fin 4 → ℂ))) :=
  oddEvenNC1 k η
/-- Definitional unfolding of `oddOddNPrintedC1`. -/
theorem oddOddNPrintedC1_def (k : ℕ) (η : ℂ) :
    oddOddNPrintedC1 k η = oddEvenNC1 k η := by rfl

/-- Four-stratum third-family line set `C^2` (`v = -1`) on `F_{4k+3}` (`k ≥ 3`). -/
noncomputable def oddOddNC2 (k : ℕ) (η : ℂ) : Set (Set (ℙ ℂ (Fin 4 → ℂ))) :=
  {ℓ | ∃ i ≤ k, ℓ = fermatLine2 η (-1) 3 i} ∪
  {ℓ | ∃ i ≤ k, ℓ = fermatLine2 η (-1) (2 * k + 4) (k + 1 + i)} ∪
  {ℓ | ∃ i ≤ k, ℓ = fermatLine2 η (-1) 2 (2 * k + 2 + i)} ∪
  {ℓ | ∃ i < k, ℓ = fermatLine2 η (-1) (2 * k + 4) (3 * k + 3 + i)}
/-- Definitional unfolding of `oddOddNC2`. -/
theorem oddOddNC2_def (k : ℕ) (η : ℂ) : oddOddNC2 k η =
    {ℓ | ∃ i ≤ k, ℓ = fermatLine2 η (-1) 3 i} ∪
    {ℓ | ∃ i ≤ k, ℓ = fermatLine2 η (-1) (2 * k + 4) (k + 1 + i)} ∪
    {ℓ | ∃ i ≤ k, ℓ = fermatLine2 η (-1) 2 (2 * k + 2 + i)} ∪
    {ℓ | ∃ i < k, ℓ = fermatLine2 η (-1) (2 * k + 4) (3 * k + 3 + i)} := by rfl

/-- Printed combined family `oddOddNPrintedC0 k η ∪ oddOddNPrintedC1 k η ∪ oddOddNC2 k η`
on `F_{4k+3}`. -/
noncomputable def oddOddNPrintedFamily (k : ℕ) (η : ℂ) : Set (Set (ℙ ℂ (Fin 4 → ℂ))) :=
  oddOddNPrintedC0 k η ∪ oddOddNPrintedC1 k η ∪ oddOddNC2 k η
/-- Definitional unfolding of `oddOddNPrintedFamily`. -/
theorem oddOddNPrintedFamily_def (k : ℕ) (η : ℂ) :
    oddOddNPrintedFamily k η =
      oddOddNPrintedC0 k η ∪ oddOddNPrintedC1 k η ∪ oddOddNC2 k η := by rfl

/-- For `3 ≤ k` and `IsPrimitiveRoot η (4 * k + 3)`, `oddOddNPrintedFamily k η` is not skew
(`L^0_{2k+1, 0}` and `L^0_{2k+2, 0}` are distinct lines sharing second index `0`). -/
theorem not_isSkewFamily_oddOddNPrintedFamily {k : ℕ} (hk : 3 ≤ k) {η : ℂ}
    (hη : IsPrimitiveRoot η (4 * k + 3)) :
    ¬ IsSkewFamily (oddOddNPrintedFamily k η) := by
  intro hskew
  let a₁ : Fin (4 * k + 3) := ⟨2 * k + 1, by omega⟩
  let a₂ : Fin (4 * k + 3) := ⟨2 * k + 2, by omega⟩
  let b₀ : Fin (4 * k + 3) := ⟨0, by omega⟩
  have hmem1 : fermatLine0 η a₁ b₀ ∈ oddOddNPrintedFamily k η :=
    Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨0, by omega, rfl⟩))))
  have hmem2 : fermatLine0 η a₂ b₀ ∈ oddOddNPrintedFamily k η :=
    Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨1, by omega, rfl⟩))))
  have hne : fermatLine0 η a₁ b₀ ≠ fermatLine0 η a₂ b₀ := fun h ↦ by
    have heq := (Prod.mk.inj (@fermatLine0_injective (4 * k + 3) η hη (a₁, b₀) (a₂, b₀) h)).1
    exact absurd (congrArg Fin.val heq) (by simp [a₁, a₂])
  have hdisj := (isSkewFamily_iff.mp hskew) hmem1 hmem2 hne
  exact ((disjoint_fermatLine0_fermatLine0_iff hη a₁ b₀ a₂ b₀).mp hdisj).2 rfl

/-- For `3 ≤ k`, there exists a primitive `(4 * k + 3)`-th root of unity `η` for which
`oddOddNPrintedFamily k η` is not skew. -/
theorem exists_not_isSkewFamily_oddOddNPrintedFamily {k : ℕ} (hk : 3 ≤ k) :
    ∃ η : ℂ, IsPrimitiveRoot η (4 * k + 3) ∧ ¬ IsSkewFamily (oddOddNPrintedFamily k η) := by
  obtain ⟨η, hη⟩ := exists_isPrimitiveRoot_complex (d := 4 * k + 3) (by omega)
  exact ⟨η, hη, not_isSkewFamily_oddOddNPrintedFamily hk hη⟩

/-- For `3 ≤ k` and `IsPrimitiveRoot η (4 * k + 3)`, `(oddOddNPrintedC1 k η).ncard = 4 * k + 1`. -/
theorem ncard_oddOddNPrintedC1_eq {k : ℕ} (hk : 3 ≤ k) {η : ℂ}
    (hη : IsPrimitiveRoot η (4 * k + 3)) :
    (oddOddNPrintedC1 k η).ncard = 4 * k + 1 := by
  rw [oddOddNPrintedC1_def, oddEvenNC1_eq_range hk η, Set.ncard_range_of_injective,
    Nat.card_eq_fintype_card, Fintype.card_fin]
  intro j₁ j₂ h
  have ht1 : (oddEvenNCol1 hk j₁ : ℕ) < 4 * k + 3 := by have := (oddEvenNCol1 hk j₁).isLt; omega
  have ht2 : (oddEvenNCol1 hk j₂ : ℕ) < 4 * k + 3 := by have := (oddEvenNCol1 hk j₂).isLt; omega
  have hj1 : (j₁ : ℕ) < 4 * k + 3 := by have := j₁.isLt; omega
  have hj2 : (j₂ : ℕ) < 4 * k + 3 := by have := j₂.isLt; omega
  have hinj := @fermatLine1_injective (4 * k + 3) η hη
    (⟨oddEvenNCol1 hk j₁, ht1⟩, ⟨j₁, hj1⟩) (⟨oddEvenNCol1 hk j₂, ht2⟩, ⟨j₂, hj2⟩) h
  exact Fin.ext (Fin.mk.inj (Prod.mk.inj hinj).2)

/-- For `3 ≤ k` and `IsPrimitiveRoot η (4 * k + 3)`,
`(oddOddNPrintedC1 k η).ncard < 4 * k + 3`. -/
theorem ncard_oddOddNPrintedC1_lt {k : ℕ} (hk : 3 ≤ k) {η : ℂ}
    (hη : IsPrimitiveRoot η (4 * k + 3)) :
    (oddOddNPrintedC1 k η).ncard < 4 * k + 3 := by
  rw [ncard_oddOddNPrintedC1_eq hk hη]; omega

/-- Repaired four-stratum first-family line set `C^0` on `F_{4k+3}` (`k ≥ 3`). -/
noncomputable def oddOddNRepairedC0 (k : ℕ) (η : ℂ) : Set (Set (ℙ ℂ (Fin 4 → ℂ))) :=
  {ℓ | ∃ i ≤ k + 1, ℓ = fermatLine0 η i (2 * k + 1 + i)} ∪
  {ℓ | ∃ i ≤ k + 1, ℓ = fermatLine0 η (3 * k + 1 + i) (3 * k + 3 + i)} ∪
  {ℓ | ∃ i ≤ k + 1, ℓ = fermatLine0 η (2 * k - 1 + i) (2 + i)} ∪
  {ℓ | ∃ i, i + 4 ≤ k ∧ ℓ = fermatLine0 η (k + 2 + i) (k + 4 + i)}
/-- Definitional unfolding of `oddOddNRepairedC0`. -/
theorem oddOddNRepairedC0_def (k : ℕ) (η : ℂ) : oddOddNRepairedC0 k η =
    {ℓ | ∃ i ≤ k + 1, ℓ = fermatLine0 η i (2 * k + 1 + i)} ∪
    {ℓ | ∃ i ≤ k + 1, ℓ = fermatLine0 η (3 * k + 1 + i) (3 * k + 3 + i)} ∪
    {ℓ | ∃ i ≤ k + 1, ℓ = fermatLine0 η (2 * k - 1 + i) (2 + i)} ∪
    {ℓ | ∃ i, i + 4 ≤ k ∧ ℓ = fermatLine0 η (k + 2 + i) (k + 4 + i)} := by rfl

/-- Repaired four-stratum second-family line set `C^1` on `F_{4k+3}` (`k ≥ 3`). -/
noncomputable def oddOddNRepairedC1 (k : ℕ) (η : ℂ) : Set (Set (ℙ ℂ (Fin 4 → ℂ))) :=
  {ℓ | ∃ i ≤ k, ℓ = fermatLine1 η (2 * k + 4) i} ∪
  {ℓ | ∃ i ≤ k, ℓ = fermatLine1 η 2 (k + 1 + i)} ∪
  {ℓ | ∃ i ≤ k, ℓ = fermatLine1 η (2 * k + 3) (2 * k + 2 + i)} ∪
  {ℓ | ∃ i < k, ℓ = fermatLine1 η 2 (3 * k + 3 + i)}
/-- Definitional unfolding of `oddOddNRepairedC1`. -/
theorem oddOddNRepairedC1_def (k : ℕ) (η : ℂ) : oddOddNRepairedC1 k η =
    {ℓ | ∃ i ≤ k, ℓ = fermatLine1 η (2 * k + 4) i} ∪
    {ℓ | ∃ i ≤ k, ℓ = fermatLine1 η 2 (k + 1 + i)} ∪
    {ℓ | ∃ i ≤ k, ℓ = fermatLine1 η (2 * k + 3) (2 * k + 2 + i)} ∪
    {ℓ | ∃ i < k, ℓ = fermatLine1 η 2 (3 * k + 3 + i)} := by rfl

/-- Repaired `3(4k + 3)`-line skew family
`oddOddNRepairedC0 k η ∪ oddOddNRepairedC1 k η ∪ oddOddNC2 k η` on `F_{4k+3}`. -/
noncomputable def oddOddNRepairedFamily (k : ℕ) (η : ℂ) : Set (Set (ℙ ℂ (Fin 4 → ℂ))) :=
  oddOddNRepairedC0 k η ∪ oddOddNRepairedC1 k η ∪ oddOddNC2 k η
/-- Definitional unfolding of `oddOddNRepairedFamily`. -/
theorem oddOddNRepairedFamily_def (k : ℕ) (η : ℂ) :
    oddOddNRepairedFamily k η =
      oddOddNRepairedC0 k η ∪ oddOddNRepairedC1 k η ∪ oddOddNC2 k η := by rfl

private def oddOddNPair0 {k : ℕ} (a : Fin (4 * k + 3)) : Fin (4 * k + 3) :=
  have ha := a.isLt
  if h1 : (a : ℕ) ≤ k + 1 then ⟨2 * k + 1 + (a : ℕ), by omega⟩
  else if h2 : (a : ℕ) + 2 ≤ 2 * k then ⟨(a : ℕ) + 2, by omega⟩
  else if h3 : (a : ℕ) ≤ 3 * k then ⟨(a : ℕ) + 3 - 2 * k, by omega⟩
  else if h4 : (a : ℕ) ≤ 4 * k then ⟨(a : ℕ) + 2, by omega⟩
  else ⟨(a : ℕ) - (4 * k + 1), by omega⟩

private def oddOddNCol1 {k : ℕ} (hk : 3 ≤ k) (j : Fin (4 * k + 3)) : Fin (4 * k + 3) :=
  if (j : ℕ) ≤ k then ⟨2 * k + 4, by omega⟩
  else if (j : ℕ) ≤ 2 * k + 1 then ⟨2, by omega⟩
  else if (j : ℕ) ≤ 3 * k + 2 then ⟨2 * k + 3, by omega⟩
  else ⟨2, by omega⟩

private def oddOddNCol2 {k : ℕ} (hk : 3 ≤ k) (j : Fin (4 * k + 3)) : Fin (4 * k + 3) :=
  if (j : ℕ) ≤ k then ⟨3, by omega⟩
  else if (j : ℕ) ≤ 2 * k + 1 then ⟨2 * k + 4, by omega⟩
  else if (j : ℕ) ≤ 3 * k + 2 then ⟨2, by omega⟩
  else ⟨2 * k + 4, by omega⟩

private lemma val_oddOddNPair0 {k : ℕ} (a : Fin (4 * k + 3)) :
    (oddOddNPair0 a : ℕ) =
      if (a : ℕ) ≤ k + 1 then 2 * k + 1 + (a : ℕ)
      else if (a : ℕ) + 2 ≤ 2 * k then (a : ℕ) + 2
      else if (a : ℕ) ≤ 3 * k then (a : ℕ) + 3 - 2 * k
      else if (a : ℕ) ≤ 4 * k then (a : ℕ) + 2
      else (a : ℕ) - (4 * k + 1) := by
  dsimp only [oddOddNPair0]; split_ifs <;> rfl

private lemma val_oddOddNCol1 {k : ℕ} (hk : 3 ≤ k) (j : Fin (4 * k + 3)) :
    (oddOddNCol1 hk j : ℕ) =
      if (j : ℕ) ≤ k then 2 * k + 4
      else if (j : ℕ) ≤ 2 * k + 1 then 2
      else if (j : ℕ) ≤ 3 * k + 2 then 2 * k + 3
      else 2 := by
  dsimp only [oddOddNCol1]; split_ifs <;> rfl

private lemma val_oddOddNCol2 {k : ℕ} (hk : 3 ≤ k) (j : Fin (4 * k + 3)) :
    (oddOddNCol2 hk j : ℕ) =
      if (j : ℕ) ≤ k then 3
      else if (j : ℕ) ≤ 2 * k + 1 then 2 * k + 4
      else if (j : ℕ) ≤ 3 * k + 2 then 2
      else 2 * k + 4 := by
  dsimp only [oddOddNCol2]; split_ifs <;> rfl

private lemma oddOddNRepairedC0_eq_range {k : ℕ} (hk : 3 ≤ k) {η : ℂ}
    (hη : η ^ (4 * k + 3) = 1) :
    oddOddNRepairedC0 k η = Set.range fun a : Fin (4 * k + 3) ↦
      fermatLine0 η a (oddOddNPair0 a) := by
  ext ℓ; rw [oddOddNRepairedC0_def]; constructor
  · rintro (((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩)
    · refine ⟨⟨i, by omega⟩, ?_⟩
      simp only [val_oddOddNPair0]; congr 1; split_ifs; omega
    · by_cases hik : i + 1 ≤ k
      · refine ⟨⟨3 * k + 1 + i, by omega⟩, ?_⟩
        simp only [val_oddOddNPair0]; congr 1; split_ifs <;> omega
      · refine ⟨⟨3 * k + 1 + i, by omega⟩, ?_⟩
        simp only [val_oddOddNPair0]
        rw [← fermatLine0_mod hη (3 * k + 1 + i) (3 * k + 3 + i),
          Nat.mod_eq_of_lt (by omega : 3 * k + 1 + i < 4 * k + 3),
          Nat.mod_eq_sub_mod (by omega : 4 * k + 3 ≤ 3 * k + 3 + i),
          Nat.mod_eq_of_lt (by omega : 3 * k + 3 + i - (4 * k + 3) < 4 * k + 3)]
        congr 1; split_ifs <;> omega
    · refine ⟨⟨2 * k - 1 + i, by omega⟩, ?_⟩
      simp only [val_oddOddNPair0]; congr 1; split_ifs <;> omega
    · refine ⟨⟨k + 2 + i, by omega⟩, ?_⟩
      simp only [val_oddOddNPair0]; congr 1; split_ifs <;> omega
  · rintro ⟨a, rfl⟩; have ha := a.isLt
    dsimp only; rw [val_oddOddNPair0]; split_ifs with h1 h2 h3 h4
    · left; left; left; exact ⟨a, h1, rfl⟩
    · right; exact ⟨(a : ℕ) - (k + 2), by omega, by congr 1 <;> omega⟩
    · left; right; exact ⟨(a : ℕ) - (2 * k - 1), by omega, by congr 1 <;> omega⟩
    · left; left; right; exact ⟨(a : ℕ) - (3 * k + 1), by omega, by congr 1 <;> omega⟩
    · left; left; right; refine ⟨(a : ℕ) - (3 * k + 1), by omega, ?_⟩
      rw [← fermatLine0_mod hη (3 * k + 1 + ((a : ℕ) - (3 * k + 1)))
        (3 * k + 3 + ((a : ℕ) - (3 * k + 1))),
        show 3 * k + 1 + ((a : ℕ) - (3 * k + 1)) = (a : ℕ) by omega, Nat.mod_eq_of_lt ha,
        Nat.mod_eq_sub_mod (by omega : 4 * k + 3 ≤ 3 * k + 3 + ((a : ℕ) - (3 * k + 1))),
        Nat.mod_eq_of_lt
          (by omega : 3 * k + 3 + ((a : ℕ) - (3 * k + 1)) - (4 * k + 3) < 4 * k + 3)]
      congr 1; omega

private lemma oddOddNRepairedC1_eq_range {k : ℕ} (hk : 3 ≤ k) (η : ℂ) :
    oddOddNRepairedC1 k η = Set.range fun j : Fin (4 * k + 3) ↦
      fermatLine1 η (oddOddNCol1 hk j) j := by
  ext ℓ; rw [oddOddNRepairedC1_def]; constructor
  · rintro (((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩)
    · refine ⟨⟨i, by omega⟩, ?_⟩
      simp only [val_oddOddNCol1]; congr 1; split_ifs; omega
    · refine ⟨⟨k + 1 + i, by omega⟩, ?_⟩
      simp only [val_oddOddNCol1]; congr 1; split_ifs <;> omega
    · refine ⟨⟨2 * k + 2 + i, by omega⟩, ?_⟩
      simp only [val_oddOddNCol1]; congr 1; split_ifs <;> omega
    · refine ⟨⟨3 * k + 3 + i, by omega⟩, ?_⟩
      simp only [val_oddOddNCol1]; congr 1; split_ifs <;> omega
  · rintro ⟨j, rfl⟩; have hj := j.isLt
    dsimp only; rw [val_oddOddNCol1]; split_ifs with h1 h2 h3
    · left; left; left; exact ⟨j, h1, rfl⟩
    · left; left; right; exact ⟨(j : ℕ) - (k + 1), by omega, by congr 1; omega⟩
    · left; right; exact ⟨(j : ℕ) - (2 * k + 2), by omega, by congr 1; omega⟩
    · right; exact ⟨(j : ℕ) - (3 * k + 3), by omega, by congr 1; omega⟩

private lemma oddOddNC2_eq_range {k : ℕ} (hk : 3 ≤ k) (η : ℂ) :
    oddOddNC2 k η = Set.range fun j : Fin (4 * k + 3) ↦
      fermatLine2 η (-1) (oddOddNCol2 hk j) j := by
  ext ℓ; rw [oddOddNC2_def]; constructor
  · rintro (((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩)
    · refine ⟨⟨i, by omega⟩, ?_⟩
      simp only [val_oddOddNCol2]; congr 1; split_ifs; omega
    · refine ⟨⟨k + 1 + i, by omega⟩, ?_⟩
      simp only [val_oddOddNCol2]; congr 1; split_ifs <;> omega
    · refine ⟨⟨2 * k + 2 + i, by omega⟩, ?_⟩
      simp only [val_oddOddNCol2]; congr 1; split_ifs <;> omega
    · refine ⟨⟨3 * k + 3 + i, by omega⟩, ?_⟩
      simp only [val_oddOddNCol2]; congr 1; split_ifs <;> omega
  · rintro ⟨j, rfl⟩; have hj := j.isLt
    dsimp only; rw [val_oddOddNCol2]; split_ifs with h1 h2 h3
    · left; left; left; exact ⟨j, h1, rfl⟩
    · left; left; right; exact ⟨(j : ℕ) - (k + 1), by omega, by congr 1; omega⟩
    · left; right; exact ⟨(j : ℕ) - (2 * k + 2), by omega, by congr 1; omega⟩
    · right; exact ⟨(j : ℕ) - (3 * k + 3), by omega, by congr 1; omega⟩

private lemma val_phiPlus_oddOddNCol1 {k : ℕ} [NeZero (4 * k + 3)] (hk : 3 ≤ k)
    (j : Fin (4 * k + 3)) :
    (phiPlusMap (4 * k + 3) (oddOddNCol1 hk j, j) : ℕ) =
      if (j : ℕ) ≤ k then (j : ℕ) + (2 * k + 4)
      else if (j : ℕ) ≤ 2 * k + 1 then (j : ℕ) + 2
      else if (j : ℕ) ≤ 3 * k + 2 then (j : ℕ) - 2 * k
      else if (j : ℕ) ≤ 4 * k then (j : ℕ) + 2
      else (j : ℕ) - (4 * k + 1) := by
  have hj := j.isLt
  rw [val_phiPlusMap, val_oddOddNCol1]
  split_ifs <;> omega

private lemma val_phiPlus_oddOddNCol2 {k : ℕ} [NeZero (4 * k + 3)] (hk : 3 ≤ k)
    (j : Fin (4 * k + 3)) :
    (phiPlusMap (4 * k + 3) (oddOddNCol2 hk j, j) : ℕ) =
      if (j : ℕ) ≤ k then (j : ℕ) + 3
      else if (j : ℕ) + 2 ≤ 2 * k then (j : ℕ) + (2 * k + 4)
      else if (j : ℕ) ≤ 2 * k + 1 then (j : ℕ) + 1 - 2 * k
      else if (j : ℕ) ≤ 3 * k + 2 then (j : ℕ) + 2
      else (j : ℕ) + 1 - 2 * k := by
  have hj := j.isLt
  rw [val_phiPlusMap, val_oddOddNCol2]
  split_ifs <;> omega

private lemma oddOddNRepairedFamily_skew_and_ncard {k : ℕ} (hk : 3 ≤ k) {η : ℂ}
    (hη : IsPrimitiveRoot η (4 * k + 3)) :
    IsSkewFamilyIn (fermatLines (4 * k + 3)) (oddOddNRepairedFamily k η) ∧
      (oddOddNRepairedFamily k η).ncard = 3 * (4 * k + 3) := by
  let d := 4 * k + 3
  have : NeZero d := ⟨by omega⟩
  have hd_odd : Odd d := ⟨2 * k + 1, by omega⟩
  rw [oddOddNRepairedFamily_def]
  refine isSkewFamilyIn_and_ncard_of_param (d := d) (by omega) hd_odd hη
    oddOddNPair0 (oddOddNCol1 hk) (oddOddNCol2 hk)
    (oddOddNRepairedC0_eq_range hk hη.pow_eq_one)
    (oddOddNRepairedC1_eq_range hk η) (oddOddNC2_eq_range hk η)
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro a₁ a₂ h
    have hv := congrArg Fin.val h; have ha1 := a₁.isLt; have ha2 := a₂.isLt
    rw [val_oddOddNPair0, val_oddOddNPair0] at hv
    split_ifs at hv <;> ext <;> omega
  · intro j₁ j₂ h
    have hv := congrArg Fin.val h; have hj1 := j₁.isLt; have hj2 := j₂.isLt
    rw [val_phiPlus_oddOddNCol1, val_phiPlus_oddOddNCol1] at hv
    split_ifs at hv <;> ext <;> omega
  · intro j₁ j₂ h
    have hv := congrArg Fin.val h; have hj1 := j₁.isLt; have hj2 := j₂.isLt
    rw [val_phiPlus_oddOddNCol2, val_phiPlus_oddOddNCol2] at hv
    split_ifs at hv <;> ext <;> omega
  · intro a j h
    have hv := congrArg Fin.val h; have ha := a.isLt
    have ht1 : (oddOddNCol1 hk j : ℕ) = 2 ∨ (oddOddNCol1 hk j : ℕ) = 2 * k + 3 ∨
        (oddOddNCol1 hk j : ℕ) = 2 * k + 4 := by
      rw [val_oddOddNCol1]; split_ifs <;> simp
    rw [val_phiRevMinusMap, val_oddOddNPair0] at hv
    split_ifs at hv <;> omega
  · intro a j h
    have hv := congrArg Fin.val h; have ha := a.isLt
    have ht2 : (oddOddNCol2 hk j : ℕ) = 2 ∨ (oddOddNCol2 hk j : ℕ) = 3 ∨
        (oddOddNCol2 hk j : ℕ) = 2 * k + 4 := by
      rw [val_oddOddNCol2]; split_ifs <;> simp
    rw [val_phiPlusMap, val_oddOddNPair0] at hv
    split_ifs at hv <;> omega
  · intro j₁ j₂ h
    have hv := congrArg Fin.val h
    have h1 : (psiMap d (oddOddNCol1 hk j₁, j₁) : ℕ) ≤ 1 ∨
        2 * k + 4 ≤ (psiMap d (oddOddNCol1 hk j₁, j₁) : ℕ) := by
      have hj1 := j₁.isLt; rw [val_psiMap, val_oddOddNCol1]; split_ifs <;> omega
    have h2 : 3 ≤ (psiMap d (oddOddNCol2 hk j₂, j₂) : ℕ) ∧
        (psiMap d (oddOddNCol2 hk j₂, j₂) : ℕ) ≤ 2 * k + 3 := by
      have hj2 := j₂.isLt; rw [val_psiMap, val_oddOddNCol2]; split_ifs <;> omega
    omega

/-- For `3 ≤ k` and `IsPrimitiveRoot η (4 * k + 3)`, `oddOddNRepairedFamily k η` is a skew subfamily
of `fermatLines (4 * k + 3)`. -/
theorem isSkewFamilyIn_oddOddNRepairedFamily {k : ℕ} (hk : 3 ≤ k) {η : ℂ}
    (hη : IsPrimitiveRoot η (4 * k + 3)) :
    IsSkewFamilyIn (fermatLines (4 * k + 3)) (oddOddNRepairedFamily k η) :=
  (oddOddNRepairedFamily_skew_and_ncard hk hη).1

/-- For `3 ≤ k` and `IsPrimitiveRoot η (4 * k + 3)`, `oddOddNRepairedFamily k η` has cardinality
`3 * (4 * k + 3)`. -/
theorem ncard_oddOddNRepairedFamily {k : ℕ} (hk : 3 ≤ k) {η : ℂ}
    (hη : IsPrimitiveRoot η (4 * k + 3)) :
    (oddOddNRepairedFamily k η).ncard = 3 * (4 * k + 3) :=
  (oddOddNRepairedFamily_skew_and_ncard hk hη).2

/-- For `3 ≤ k`, the Fermat surface `fermatSurface (4 * k + 3)` has maximal skew-line cardinality
`3 * (4 * k + 3)`. -/
theorem fermatMaxSkew_four_mul_add_three {k : ℕ} (hk : 3 ≤ k) :
    fermatMaxSkew (4 * k + 3) = 3 * (4 * k + 3) := by
  obtain ⟨η, hη⟩ := exists_isPrimitiveRoot_complex (d := 4 * k + 3) (by omega)
  exact fermatMaxSkew_eq_three_mul_of_witness (by omega)
    ⟨oddOddNRepairedFamily k η, oddOddNRepairedFamily_skew_and_ncard hk hη⟩

end OddDegreesModFourThree

/-! ### Part 6: Maximal skew-line cardinality for odd `d ≥ 7` and general `d ≥ 4`, `d ≠ 5` -/

section GeneralDegreeCorollaries

/-- For every odd degree `d ≥ 7`, the maximal number of pairwise disjoint projective lines on the
Fermat surface `fermatSurface d` is `3 * d`. -/
theorem fermatMaxSkew_eq_three_mul_of_odd {d : ℕ} (hd_odd : Odd d) (hd : 7 ≤ d) :
    fermatMaxSkew d = 3 * d := by
  obtain ⟨n, rfl⟩ := hd_odd
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hk : 2 ≤ k := by omega
    rcases eq_or_lt_of_le hk with rfl | hk3
    · exact fermatMaxSkew_nine
    · rw [show 2 * (k + k) + 1 = 4 * k + 1 by omega]
      exact fermatMaxSkew_four_mul_add_one hk3
  · have hk : 1 ≤ k := by omega
    rcases eq_or_lt_of_le hk with rfl | hk2
    · exact fermatMaxSkew_seven
    · rcases eq_or_lt_of_le (show 2 ≤ k by omega) with rfl | hk3
      · exact fermatMaxSkew_eleven
      · rw [show 2 * (2 * k + 1) + 1 = 4 * k + 3 by omega]
        exact fermatMaxSkew_four_mul_add_three hk3

/-- For every degree `d ≥ 4` with `d ≠ 5`, the maximal number of pairwise disjoint projective lines
on the Fermat surface `fermatSurface d` is `3 * d`. -/
theorem fermatMaxSkew_eq_three_mul_of_four_le {d : ℕ} (hd : 4 ≤ d) (hd5 : d ≠ 5) :
    fermatMaxSkew d = 3 * d := by
  rcases Nat.even_or_odd d with hd_even | hd_odd
  · exact fermatMaxSkew_eq_three_mul_of_even hd_even hd
  · exact fermatMaxSkew_eq_three_mul_of_odd hd_odd (by obtain ⟨n, rfl⟩ := hd_odd; omega)

end GeneralDegreeCorollaries

end Papers.arxiv_2403_15666
