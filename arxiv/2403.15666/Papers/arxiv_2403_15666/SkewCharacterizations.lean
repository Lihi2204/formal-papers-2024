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
public import Papers.arxiv_2403_15666.LineClassification
public import Papers.arxiv_2403_15666.LineIntersections

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Characterizations and Cardinality Bounds for Skew Lines on Fermat Surfaces

Combinatorial characterizations, maximal skew-line cardinalities on single and paired line families,
index-image obstructions, matrix row/column/diagonal incidence properties, and explicit benchmark
configurations on `F_3` and `F_5` for projective lines on the complex Fermat surface
`F_d ⊆ ℙ³(ℂ)`, following Section 2 of Sally Andria, Jacqueline Rojas, and Wállace Mangueira,
*Maximal number of Skew lines on Fermat Surfaces* (`arXiv:2403.15666v1`).

## Main declarations

- **Gauge invariance of `L^2` for odd `d`**: `fermatLine2_neg_pow_eq`,
  `fermatColumn_two_eq_neg_one_of_odd`, `fermatFamily2_eq_neg_one_of_odd`.
- **Within-family skew characterizations**: `isSkewFamily_of_subset_fermatFamily0_iff_linePairs`,
  `isSkewFamily_of_subset_fermatFamily0_iff_exists_perm`,
  `isSkewFamily_of_subset_fermatFamily1_iff_linePairs`,
  `isSkewFamily_of_subset_fermatFamily2_iff_linePairs`,
  `isSkewFamily_of_subset_fermatFamily_iff_linePairs`,
  `isSkewFamily_of_subset_fermatFamily_iff_exists_strictMono`.
- **Single-family maximal skew cardinalities and `3d` upper bound**: `diagFamily0Minus_zero_eq`,
  `isSkewFamilyIn_fermatLine0_diag`, `ncard_fermatLine0_diag`, `isSkewFamilyIn_fermatColumn`,
  `pairwiseDisjoint_fermatColumn`, `maxSkewCard_fermatFamily0`, `maxSkewCard_fermatFamily1`,
  `maxSkewCard_fermatFamily2`, `maxSkewCard_fermatFamily`, `fermatMaxSkew_le_three_mul`.
- **Paired-family maximal skew cardinalities and `2d` lower bound**:
  `maxSkewCard_fermatFamily0_union_fermatFamily1`, `maxSkewCard_fermatFamily0_union_fermatFamily2`,
  `maxSkewCard_fermatFamily0_union_fermatFamily`,
  `isSkewFamilyIn_diagFamily12_zero_union_one_neg_one`, `ncard_diagFamily12_zero_union_one_neg_one`,
  `maxSkewCard_fermatFamily1_union_fermatFamily2`, `two_mul_le_fermatMaxSkew`,
  `two_mul_le_fermatMaxSkew_and_le_three_mul`.
- **Cross-family skew characterizations and `F_3` sharpness**:
  `isSkewFamily_union_fermatFamily0_fermatFamily1_iff`,
  `isSkewFamily_union_fermatFamily0_fermatFamily1_iff_disjoint_image`,
  `not_isSkewFamily_union_of_inter_phiMinusMap_eq_empty_three`,
  `exists_not_isSkewFamily_union_of_inter_phiMinusMap_eq_empty_three`,
  `isSkewFamily_union_fermatFamily0_fermatFamily2_iff`,
  `isSkewFamily_union_fermatFamily0_fermatFamily2_iff_disjoint_image`,
  `isSkewFamily_union_fermatFamily1_fermatFamily2_neg_one_iff`.
- **Full-index-image obstructions**:
  `eq_empty_of_isSkewFamily_fermatColumn1_union_fermatFamily2_neg_one`,
  `eq_empty_of_isSkewFamily_fermatFamily1_union_fermatColumn2_neg_one`,
  `eq_empty_of_isSkewFamily_fermatColumn1_union_fermatFamily2`,
  `eq_empty_of_isSkewFamily_fermatFamily1_union_fermatColumn2`,
  `eq_empty_of_isSkewFamily_union_of_image_phiPlusMap_eq_univ`,
  `eq_empty_of_isSkewFamily_union_of_image_phiRevMinusMap_eq_univ`,
  `image_phiRevMinusMap_eq_univ_iff_image_phiMinusMap_eq_univ`,
  `eq_empty_of_isSkewFamily_union_of_image_phiMinusMap_eq_univ`,
  `eq_empty_of_isSkewFamily_union_of_image_fst_one_eq_univ`,
  `eq_empty_of_isSkewFamily_union_of_image_fst_two_eq_univ`, `card_image_psiMap_add_le`,
  `eq_empty_of_isSkewFamily_union_of_image_psiMap_one_eq_univ`,
  `eq_empty_of_isSkewFamily_union_of_image_psiMap_two_eq_univ`.
- **Quintic benchmark (`d = 5`) and `13`-line skew family**: `exampled5PrintedC0`,
  `exampled5RepairedC0`, `exampled5C1`, `exampled5C2`, `exampled5Printed`, `exampled5Repaired`,
  `not_isSkewFamily_exampled5Printed`, `exists_not_isSkewFamily_exampled5Printed`,
  `isSkewFamilyIn_exampled5Repaired`, `ncard_exampled5Repaired`, `thirteen_le_fermatMaxSkew_five`.
- **Matrix row/column/diagonal incidence properties**: `nonempty_inter_fermatLine_same_snd`,
  `ncard_diagFamily0Minus_inter_fermatColumn`, `ncard_diagFamily0Plus_inter_fermatColumn`,
  `phiMinusMap_ne_of_disjoint_of_phiPlusMap_eq`, `phiRevMinusMap_ne_of_disjoint_of_phiPlusMap_eq`,
  `phiPlusMap_ne_of_disjoint_of_phiMinusMap_eq`, `phiPlusMap_ne_of_disjoint_of_phiRevMinusMap_eq`.

## Source correspondence

- Section 2, `\label{Co:r(L)}` and Section 2.0.1 remark on `\mathcal{L}^s_k`:
  `diagFamily0Minus_zero_eq`, `isSkewFamilyIn_fermatLine0_diag`, `ncard_fermatLine0_diag`,
  `isSkewFamilyIn_fermatColumn`, `pairwiseDisjoint_fermatColumn`, `maxSkewCard_fermatFamily0`,
  `maxSkewCard_fermatFamily1`, `maxSkewCard_fermatFamily2`, `maxSkewCard_fermatFamily`,
  `fermatMaxSkew_le_three_mul`.
- Section 2, `\label{Co:lbound2d}`: `maxSkewCard_fermatFamily0_union_fermatFamily1`,
  `maxSkewCard_fermatFamily0_union_fermatFamily2`, `maxSkewCard_fermatFamily0_union_fermatFamily`,
  `isSkewFamilyIn_diagFamily12_zero_union_one_neg_one`, `ncard_diagFamily12_zero_union_one_neg_one`,
  `maxSkewCard_fermatFamily1_union_fermatFamily2`, `two_mul_le_fermatMaxSkew`,
  `two_mul_le_fermatMaxSkew_and_le_three_mul`.
- Section 2.0.1, `\label{cor:Ciskew}`: `isSkewFamily_of_subset_fermatFamily0_iff_linePairs`,
  `isSkewFamily_of_subset_fermatFamily0_iff_exists_perm`,
  `isSkewFamily_of_subset_fermatFamily1_iff_linePairs`,
  `isSkewFamily_of_subset_fermatFamily2_iff_linePairs`,
  `isSkewFamily_of_subset_fermatFamily_iff_linePairs`,
  `isSkewFamily_of_subset_fermatFamily_iff_exists_strictMono`.
- Section 2.0.1, `\label{Cor:CiCjskew}`: `isSkewFamily_union_fermatFamily0_fermatFamily1_iff`,
  `isSkewFamily_union_fermatFamily0_fermatFamily1_iff_disjoint_image`,
  `not_isSkewFamily_union_of_inter_phiMinusMap_eq_empty_three`,
  `exists_not_isSkewFamily_union_of_inter_phiMinusMap_eq_empty_three`,
  `isSkewFamily_union_fermatFamily0_fermatFamily2_iff`,
  `isSkewFamily_union_fermatFamily0_fermatFamily2_iff_disjoint_image`,
  `isSkewFamily_union_fermatFamily1_fermatFamily2_neg_one_iff`.
- Section 2.0.1, `\label{Obs:phi=rd}`:
  `eq_empty_of_isSkewFamily_fermatColumn1_union_fermatFamily2_neg_one`,
  `eq_empty_of_isSkewFamily_fermatFamily1_union_fermatColumn2_neg_one`,
  `eq_empty_of_isSkewFamily_fermatColumn1_union_fermatFamily2`,
  `eq_empty_of_isSkewFamily_fermatFamily1_union_fermatColumn2`,
  `eq_empty_of_isSkewFamily_union_of_image_phiPlusMap_eq_univ`,
  `eq_empty_of_isSkewFamily_union_of_image_phiRevMinusMap_eq_univ`,
  `image_phiRevMinusMap_eq_univ_iff_image_phiMinusMap_eq_univ`,
  `eq_empty_of_isSkewFamily_union_of_image_phiMinusMap_eq_univ`,
  `eq_empty_of_isSkewFamily_union_of_image_fst_one_eq_univ`,
  `eq_empty_of_isSkewFamily_union_of_image_fst_two_eq_univ`, `card_image_psiMap_add_le`,
  `eq_empty_of_isSkewFamily_union_of_image_psiMap_one_eq_univ`,
  `eq_empty_of_isSkewFamily_union_of_image_psiMap_two_eq_univ`.
- Section 2.0.1, `\label{exampled=5}`: `exampled5PrintedC0`, `exampled5RepairedC0`, `exampled5C1`,
  `exampled5C2`, `exampled5Printed`, `exampled5Repaired`, `not_isSkewFamily_exampled5Printed`,
  `exists_not_isSkewFamily_exampled5Printed`, `isSkewFamilyIn_exampled5Repaired`,
  `ncard_exampled5Repaired`, `thirteen_le_fermatMaxSkew_five`.
- Section 2.0.1, `\label{ObsMatrix}`: `nonempty_inter_fermatLine_same_snd`,
  `ncard_diagFamily0Minus_inter_fermatColumn`, `ncard_diagFamily0Plus_inter_fermatColumn`,
  `phiMinusMap_ne_of_disjoint_of_phiPlusMap_eq`, `phiRevMinusMap_ne_of_disjoint_of_phiPlusMap_eq`,
  `phiPlusMap_ne_of_disjoint_of_phiMinusMap_eq`, `phiPlusMap_ne_of_disjoint_of_phiRevMinusMap_eq`.
-/

public section

open scoped LinearAlgebra.Projectivization

namespace Papers.arxiv_2403_15666

/-! ### Part 0: Internal helpers and gauge invariance of `fermatFamily2` for odd `d` -/

section GaugeInvariance

private lemma ne_zero_of_pow_eq_neg_one {d : ℕ} {v : ℂ} (hv : v ^ d = -1) : v ≠ 0 := by
  rintro rfl
  rcases eq_or_ne d 0 with rfl | hd <;> [norm_num at hv; (rw [zero_pow hd] at hv; norm_num at hv)]

private lemma ne_zero_of_isPrimitiveRoot_pos {d : ℕ} (hd : 0 < d) {η : ℂ}
    (hη : IsPrimitiveRoot η d) : η ≠ 0 := by
  rintro rfl; have h1 := hη.pow_eq_one; rw [zero_pow hd.ne'] at h1; exact zero_ne_one h1

private lemma disjoint_fermatFamily1_fermatFamily2_of_ne_zero (d : ℕ) {η : ℂ} (hη : η ≠ 0)
    (v : ℂ) : Disjoint (fermatFamily1 d η) (fermatFamily2 d η v) := by
  rw [Set.disjoint_left]; intro ℓ h1 h2
  obtain ⟨p, rfl⟩ := mem_fermatFamily1_iff.mp h1; obtain ⟨q, hq⟩ := mem_fermatFamily2_iff.mp h2
  rw [fermatLine1_def, fermatLine2_def, projectivization_coe_eq_iff, Submodule.ext_iff] at hq
  have hmem := (hq ![η ^ ((p.1 : ℕ) + (p.2 : ℕ)), 0, 1, 0]).mp
    (mem_fermatLine1Submodule_iff.mpr ⟨by simp, by simp⟩)
  exact pow_ne_zero ((p.1 : ℕ) + (p.2 : ℕ)) hη
    (by simpa using (mem_fermatLine2Submodule_iff.mp hmem).1)

private lemma card_linePairs_eq_ncard_of_subset_of_ne_zero (s : Fin 3) {d : ℕ} {η v : ℂ}
    (hη : IsPrimitiveRoot η d) (hv : v ≠ 0)
    {C : Set (Set (ℙ ℂ (Fin 4 → ℂ)))} (hC : C ⊆ fermatFamily s d η v) :
    (linePairs s d η v C).card = C.ncard := by
  have himg : (fun p : Fin d × Fin d ↦ fermatLine s η v p.1 p.2) ''
      (linePairs s d η v C : Set _) = C := by
    ext ℓ; simp only [Set.mem_image, Finset.mem_coe, mem_linePairs_iff]
    refine ⟨fun ⟨p, hpC, hpℓ⟩ ↦ hpℓ ▸ hpC, fun hℓ ↦ ?_⟩
    obtain ⟨p, rfl⟩ := mem_fermatFamily_iff.mp (hC hℓ); exact ⟨p, hℓ, rfl⟩
  conv_rhs => rw [← himg]
  rw [Set.ncard_image_of_injective _ (fermatLine_injective s hη hv), Set.ncard_coe_finset]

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

private lemma zmod_natCast_eq_of_pow_eq {d : ℕ} (hd : 0 < d) {η : ℂ}
    (hη : IsPrimitiveRoot η d) {m n : ℕ} (h : η ^ m = η ^ n) : (m : ZMod d) = (n : ZMod d) := by
  have hmod_pow (x : ℕ) : η ^ (x % d) = η ^ x := by
    conv_rhs => rw [← Nat.div_add_mod x d]; rw [pow_add, pow_mul, hη.pow_eq_one, one_pow, one_mul]
  have hmod : m % d = n % d := hη.pow_inj (Nat.mod_lt m hd) (Nat.mod_lt n hd)
    ((hmod_pow m).trans (h.trans (hmod_pow n).symm))
  rw [← ZMod.natCast_mod m d, ← ZMod.natCast_mod n d, hmod]

private lemma modRem_toNat_lt (d : ℕ) [NeZero d] (x : ℤ) : (x % (d : ℤ)).toNat < d :=
  modRem_def d x ▸ (modRem d x).isLt
private lemma psiMap_eq (d : ℕ) [NeZero d] :
    psiMap d = fun p ↦ ⟨(((p.1 : ℤ) + 2 * (p.2 : ℤ)) % (d : ℤ)).toNat, modRem_toNat_lt d _⟩ := by
  ext p; rw [psiMap_def, modRem_def]
private lemma phiPlusMap_eq (d : ℕ) [NeZero d] :
    phiPlusMap d = fun p ↦ ⟨(((p.2 : ℤ) + (p.1 : ℤ)) % (d : ℤ)).toNat, modRem_toNat_lt d _⟩ := by
  ext p; rw [phiPlusMap_def, modRem_def]
private lemma phiMinusMap_eq (d : ℕ) [NeZero d] :
    phiMinusMap d = fun p ↦ ⟨(((p.2 : ℤ) - (p.1 : ℤ)) % (d : ℤ)).toNat, modRem_toNat_lt d _⟩ := by
  ext p; rw [phiMinusMap_def, modRem_def]
private lemma phiRevMinusMap_eq (d : ℕ) [NeZero d] : phiRevMinusMap d =
    fun p ↦ ⟨(((p.1 : ℤ) - (p.2 : ℤ)) % (d : ℤ)).toNat, modRem_toNat_lt d _⟩ := by
  ext p; rw [phiRevMinusMap_def, modRem_def]

/-- Shifting `v = -η ^ m` into the second index identifies `fermatLine2 η (-η ^ m) k i` with
`fermatLine2 η (-1) k (i + m)`. -/
theorem fermatLine2_neg_pow_eq (η : ℂ) (m k i : ℕ) :
    fermatLine2 η (-η ^ m) k i = fermatLine2 η (-1) k (i + m) := by
  rw [fermatLine2_def, fermatLine2_def, projectivization_coe_eq_iff, Submodule.ext_iff]; intro x
  simp only [mem_fermatLine2Submodule_iff, show k + (i + m) = (k + i) + m by omega, pow_add]
  exact ⟨fun ⟨h0, h1⟩ ↦ ⟨by linear_combination h0, by linear_combination h1⟩,
    fun ⟨h0, h1⟩ ↦ ⟨by linear_combination h0, by linear_combination h1⟩⟩

/-- For odd `d`, `IsPrimitiveRoot η d`, and `v ^ d = -1`, each column `fermatColumn 2 d η v k`
equals `fermatColumn 2 d η (-1) k`. -/
theorem fermatColumn_two_eq_neg_one_of_odd {d : ℕ} (hd : Odd d) {η v : ℂ}
    (hη : IsPrimitiveRoot η d) (hv : v ^ d = -1) (k : ℕ) :
    fermatColumn 2 d η v k = fermatColumn 2 d η (-1) k := by
  obtain ⟨m, rfl⟩ := exists_fin_pow_eq_neg_of_odd hd hη hv
  have hd0 : 0 < d := hd.pos
  ext ℓ; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨i, rfl⟩ := mem_fermatColumn_iff.mp h
    refine mem_fermatColumn_iff.mpr ⟨⟨((i : ℕ) + (m : ℕ)) % d, Nat.mod_lt _ hd0⟩, ?_⟩
    simp only [fermatLine_two, fermatLine2_neg_pow_eq]
    rw [← fermatLine2_mod hη.pow_eq_one (-1) k ((i : ℕ) + (m : ℕ)),
      ← fermatLine2_mod hη.pow_eq_one (-1) k (((i : ℕ) + (m : ℕ)) % d), Nat.mod_mod]
  · obtain ⟨j, rfl⟩ := mem_fermatColumn_iff.mp h
    let i : Fin d := ⟨((j : ℕ) + d - (m : ℕ)) % d, Nat.mod_lt _ hd0⟩
    have him : ((i : ℕ) + (m : ℕ)) % d = (j : ℕ) := by
      have hsub : ((j : ℕ) + d - (m : ℕ)) + (m : ℕ) = (j : ℕ) + d := by have := m.isLt; omega
      calc
        ((i : ℕ) + (m : ℕ)) % d = (((j : ℕ) + d - (m : ℕ)) % d + (m : ℕ) % d) % d := by
          rw [Nat.mod_eq_of_lt m.isLt]
        _ = (((j : ℕ) + d - (m : ℕ)) + (m : ℕ)) % d := (Nat.add_mod _ _ d).symm
        _ = (j : ℕ) := by rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
    refine mem_fermatColumn_iff.mpr ⟨i, ?_⟩; simp only [fermatLine_two, fermatLine2_neg_pow_eq]
    rw [← fermatLine2_mod hη.pow_eq_one (-1) k ((i : ℕ) + (m : ℕ)), him,
      ← fermatLine2_mod hη.pow_eq_one (-1) k j, Nat.mod_eq_of_lt j.isLt]

/-- For odd `d`, `IsPrimitiveRoot η d`, and `v ^ d = -1`, `fermatFamily2 d η v` equals
`fermatFamily2 d η (-1)`. -/
theorem fermatFamily2_eq_neg_one_of_odd {d : ℕ} (hd : Odd d) {η v : ℂ}
    (hη : IsPrimitiveRoot η d) (hv : v ^ d = -1) :
    fermatFamily2 d η v = fermatFamily2 d η (-1) := by
  rw [← fermatFamily_two d η v, ← fermatFamily_two d η (-1),
    fermatFamily_eq_iUnion_fermatColumn, fermatFamily_eq_iUnion_fermatColumn]
  simp_rw [fermatColumn_two_eq_neg_one_of_odd hd hη hv]

end GaugeInvariance

/-! ### Part 1: Within-family skew characterizations -/

section WithinFamilyCharacterizations

/-- A subset `C ⊆ fermatFamily0 d η` (`IsPrimitiveRoot η d`) is skew iff both `Prod.fst` and
`Prod.snd` are injective on `linePairs 0 d η v C`. -/
theorem isSkewFamily_of_subset_fermatFamily0_iff_linePairs {d : ℕ} {η : ℂ}
    (hη : IsPrimitiveRoot η d) (v : ℂ) {C : Set (Set (ℙ ℂ (Fin 4 → ℂ)))}
    (hC : C ⊆ fermatFamily0 d η) :
    IsSkewFamily C ↔ (linePairs 0 d η v C : Set (Fin d × Fin d)).InjOn Prod.fst ∧
      (linePairs 0 d η v C : Set (Fin d × Fin d)).InjOn Prod.snd := by
  rw [isSkewFamily_iff]
  refine ⟨fun hskew ↦ ⟨?_, ?_⟩, fun ⟨hfst, hsnd⟩ ℓ₁ hℓ₁ ℓ₂ hℓ₂ hne ↦ ?_⟩
  · intro p hp q hq hf; rw [Finset.mem_coe, mem_linePairs_iff, fermatLine_zero] at hp hq
    by_contra hpq; exact ((disjoint_fermatLine0_fermatLine0_iff hη p.1 p.2 q.1 q.2).mp
      (hskew hp hq (fun h ↦ hpq (fermatLine0_injective hη h)))).1 hf
  · intro p hp q hq hs; rw [Finset.mem_coe, mem_linePairs_iff, fermatLine_zero] at hp hq
    by_contra hpq; exact ((disjoint_fermatLine0_fermatLine0_iff hη p.1 p.2 q.1 q.2).mp
      (hskew hp hq (fun h ↦ hpq (fermatLine0_injective hη h)))).2 hs
  · obtain ⟨p, rfl⟩ := mem_fermatFamily0_iff.mp (hC hℓ₁)
    obtain ⟨q, rfl⟩ := mem_fermatFamily0_iff.mp (hC hℓ₂)
    have hp : p ∈ (linePairs 0 d η v C : Set _) := by simp [hℓ₁]
    have hq : q ∈ (linePairs 0 d η v C : Set _) := by simp [hℓ₂]
    have hpq : p ≠ q := fun h ↦ hne (congrArg (fun r : Fin d × Fin d ↦ fermatLine0 η r.1 r.2) h)
    rw [disjoint_fermatLine0_fermatLine0_iff hη]
    exact ⟨fun hf ↦ hpq (hfst hp hq hf), fun hs ↦ hpq (hsnd hp hq hs)⟩

private noncomputable def extendFinsetEquivToPerm {d : ℕ} {A B : Finset (Fin d)} (eAB : A ≃ B) :
    Equiv.Perm (Fin d) := by
  classical
  have hcompl : Fintype.card {x : Fin d // x ∉ A} = Fintype.card {x : Fin d // x ∉ B} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_congr eAB]
  exact (Equiv.sumCompl (· ∈ A)).symm.trans
    ((Equiv.sumCongr eAB (Fintype.equivOfCardEq hcompl)).trans (Equiv.sumCompl (· ∈ B)))

private lemma extendFinsetEquivToPerm_apply_mem {d : ℕ} {A B : Finset (Fin d)} (eAB : A ≃ B)
    {x : Fin d} (hx : x ∈ A) : extendFinsetEquivToPerm eAB x = (eAB ⟨x, hx⟩ : Fin d) := by
  classical simp [extendFinsetEquivToPerm, hx]

/-- A subset `C ⊆ fermatFamily0 d η` (`IsPrimitiveRoot η d`) is skew iff there exist `m = C.ncard`,
`StrictMono a`, and `σ : Equiv.Perm (Fin d)` with `C = {L^0_{a_j, σ(a_j)} | j : Fin m}`. -/
theorem isSkewFamily_of_subset_fermatFamily0_iff_exists_perm {d : ℕ} {η : ℂ}
    (hη : IsPrimitiveRoot η d) {C : Set (Set (ℙ ℂ (Fin 4 → ℂ)))} (hC : C ⊆ fermatFamily0 d η) :
    IsSkewFamily C ↔ ∃ (m : ℕ) (a : Fin m → Fin d) (σ : Equiv.Perm (Fin d)),
      StrictMono a ∧ C.ncard = m ∧ C = {ℓ | ∃ j : Fin m, ℓ = fermatLine0 η (a j) (σ (a j))} := by
  refine ⟨fun hskew ↦ ?_, fun ⟨m, a, σ, ha, _, hCeq⟩ ↦ ?_⟩
  · obtain ⟨hfst, hsnd⟩ := (isSkewFamily_of_subset_fermatFamily0_iff_linePairs hη 1 hC).mp hskew
    let P := linePairs 0 d η 1 C
    let m := P.card
    have hC0 : C ⊆ fermatFamily 0 d η 1 := by rwa [fermatFamily_zero]
    have hm : C.ncard = m :=
      (card_linePairs_eq_ncard_of_subset_of_ne_zero 0 hη one_ne_zero hC0).symm
    let A : Finset (Fin d) := P.image Prod.fst; let B : Finset (Fin d) := P.image Prod.snd
    have hAcard : A.card = m := Finset.card_image_of_injOn hfst
    let fA : P → A := fun p ↦ ⟨p.1.1, Finset.mem_image_of_mem Prod.fst p.2⟩
    let fB : P → B := fun p ↦ ⟨p.1.2, Finset.mem_image_of_mem Prod.snd p.2⟩
    have hfA : Function.Bijective fA :=
      ⟨fun p q h ↦ Subtype.ext (hfst p.2 q.2 (congrArg Subtype.val h)),
        fun x ↦ by obtain ⟨p, hp, hpx⟩ := Finset.mem_image.mp x.2; exact ⟨⟨p, hp⟩, Subtype.ext hpx⟩⟩
    have hfB : Function.Bijective fB :=
      ⟨fun p q h ↦ Subtype.ext (hsnd p.2 q.2 (congrArg Subtype.val h)),
        fun y ↦ by obtain ⟨p, hp, hpy⟩ := Finset.mem_image.mp y.2; exact ⟨⟨p, hp⟩, Subtype.ext hpy⟩⟩
    let ePA : P ≃ A := Equiv.ofBijective fA hfA; let ePB : P ≃ B := Equiv.ofBijective fB hfB
    let eAB : A ≃ B := ePA.symm.trans ePB
    let σ : Equiv.Perm (Fin d) := extendFinsetEquivToPerm eAB
    let emb := A.orderEmbOfFin hAcard
    refine ⟨m, emb, σ, emb.strictMono, hm, ?_⟩
    have hσ_pair (p : P) : σ p.1.1 = p.1.2 := by
      rw [extendFinsetEquivToPerm_apply_mem eAB (Finset.mem_image_of_mem Prod.fst p.2)]
      change (eAB (ePA p) : Fin d) = p.1.2; simp [eAB, ePB, fB]
    ext ℓ; simp only [Set.mem_ofPred_eq]; constructor
    · intro hℓ; obtain ⟨p, rfl⟩ := mem_fermatFamily0_iff.mp (hC hℓ)
      have hpP : p ∈ P := by simp [P, hℓ]
      have hpA : p.1 ∈ (A : Set (Fin d)) := Finset.mem_image_of_mem Prod.fst hpP
      rw [← Finset.range_orderEmbOfFin A hAcard] at hpA; obtain ⟨j, hj⟩ := hpA
      exact ⟨j, by rw [hj, hσ_pair ⟨p, hpP⟩]⟩
    · rintro ⟨j, rfl⟩
      have hjA : emb j ∈ A := Finset.orderEmbOfFin_mem A hAcard j
      let p : P := ePA.symm ⟨emb j, hjA⟩
      have hp1 : p.1.1 = emb j := congrArg Subtype.val (ePA.apply_symm_apply ⟨emb j, hjA⟩)
      have hpC : fermatLine0 η p.1.1 p.1.2 ∈ C := by simpa using mem_linePairs_iff.mp p.2
      rwa [← hp1, hσ_pair p]
  · rw [isSkewFamily_iff]; intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ hne
    rw [hCeq, Set.mem_ofPred_eq] at hℓ₁ hℓ₂; obtain ⟨j₁, rfl⟩ := hℓ₁; obtain ⟨j₂, rfl⟩ := hℓ₂
    have hj : j₁ ≠ j₂ := fun h ↦ hne (by rw [h])
    rw [disjoint_fermatLine0_fermatLine0_iff hη]
    exact ⟨fun h ↦ hj (ha.injective h), fun h ↦ hj (ha.injective (σ.injective h))⟩

private lemma disjoint_fermatLine12_iff {s : Fin 3} (hs : s = 1 ∨ s = 2) {d : ℕ} [NeZero d]
    {η v : ℂ} (hη : IsPrimitiveRoot η d) (hv : v ≠ 0) (k i t j : Fin d) :
    Disjoint (fermatLine s η v k i) (fermatLine s η v t j) ↔
      phiPlusMap d (k, i) ≠ phiPlusMap d (t, j) ∧ i ≠ j := by
  rcases hs with rfl | rfl
  · rw [fermatLine_one, fermatLine_one, disjoint_fermatLine1_fermatLine1_iff hη]
  · rw [fermatLine_two, fermatLine_two, disjoint_fermatLine2_fermatLine2_iff hη hv]

private lemma isSkewFamily_of_subset_fermatFamily_iff_linePairs_of_ne_zero {s : Fin 3}
    (hs : s = 1 ∨ s = 2) {d : ℕ} [NeZero d] {η v : ℂ} (hη : IsPrimitiveRoot η d) (hv : v ≠ 0)
    {C : Set (Set (ℙ ℂ (Fin 4 → ℂ)))} (hC : C ⊆ fermatFamily s d η v) :
    IsSkewFamily C ↔ (linePairs s d η v C : Set (Fin d × Fin d)).InjOn Prod.snd ∧
      (linePairs s d η v C : Set (Fin d × Fin d)).InjOn (phiPlusMap d) := by
  rw [isSkewFamily_iff]
  refine ⟨fun hskew ↦ ⟨?_, ?_⟩, fun ⟨hsnd, hphi⟩ ℓ₁ hℓ₁ ℓ₂ hℓ₂ hne ↦ ?_⟩
  · intro p hp q hq h2; rw [Finset.mem_coe, mem_linePairs_iff] at hp hq; by_contra hpq
    exact ((disjoint_fermatLine12_iff hs hη hv p.1 p.2 q.1 q.2).mp
      (hskew hp hq (fun h ↦ hpq (fermatLine_injective s hη hv h)))).2 h2
  · intro p hp q hq hph; rw [Finset.mem_coe, mem_linePairs_iff] at hp hq; by_contra hpq
    exact ((disjoint_fermatLine12_iff hs hη hv p.1 p.2 q.1 q.2).mp
      (hskew hp hq (fun h ↦ hpq (fermatLine_injective s hη hv h)))).1 hph
  · obtain ⟨p, rfl⟩ := mem_fermatFamily_iff.mp (hC hℓ₁)
    obtain ⟨q, rfl⟩ := mem_fermatFamily_iff.mp (hC hℓ₂)
    have hp : p ∈ (linePairs s d η v C : Set _) := by simp [hℓ₁]
    have hq : q ∈ (linePairs s d η v C : Set _) := by simp [hℓ₂]
    have hpq : p ≠ q := fun h ↦ hne (congrArg (fun r : Fin d × Fin d ↦ fermatLine s η v r.1 r.2) h)
    rw [disjoint_fermatLine12_iff hs hη hv]
    exact ⟨fun hph ↦ hpq (hphi hp hq hph), fun h2 ↦ hpq (hsnd hp hq h2)⟩

/-- For `[NeZero d]` and `IsPrimitiveRoot η d`, `C ⊆ fermatFamily1 d η` is skew iff both `Prod.snd`
and `phiPlusMap d` are injective on `linePairs 1 d η v C`. -/
theorem isSkewFamily_of_subset_fermatFamily1_iff_linePairs {d : ℕ} [NeZero d] {η : ℂ}
    (hη : IsPrimitiveRoot η d) (v : ℂ) {C : Set (Set (ℙ ℂ (Fin 4 → ℂ)))}
    (hC : C ⊆ fermatFamily1 d η) :
    IsSkewFamily C ↔ (linePairs 1 d η v C : Set (Fin d × Fin d)).InjOn Prod.snd ∧
      (linePairs 1 d η v C : Set (Fin d × Fin d)).InjOn (phiPlusMap d) := by
  have hlp : linePairs 1 d η v C = linePairs 1 d η 1 C := by ext p; simp
  rw [hlp]; rw [← fermatFamily_one d η 1] at hC
  exact isSkewFamily_of_subset_fermatFamily_iff_linePairs_of_ne_zero (Or.inl rfl) hη one_ne_zero hC

/-- For `[NeZero d]`, `IsPrimitiveRoot η d`, and `v ≠ 0`, `C ⊆ fermatFamily2 d η v` is skew iff
both `Prod.snd` and `phiPlusMap d` are injective on `linePairs 2 d η v C`. -/
theorem isSkewFamily_of_subset_fermatFamily2_iff_linePairs {d : ℕ} [NeZero d] {η v : ℂ}
    (hη : IsPrimitiveRoot η d) (hv : v ≠ 0) {C : Set (Set (ℙ ℂ (Fin 4 → ℂ)))}
    (hC : C ⊆ fermatFamily2 d η v) :
    IsSkewFamily C ↔ (linePairs 2 d η v C : Set (Fin d × Fin d)).InjOn Prod.snd ∧
      (linePairs 2 d η v C : Set (Fin d × Fin d)).InjOn (phiPlusMap d) := by
  rw [← fermatFamily_two d η v] at hC
  exact isSkewFamily_of_subset_fermatFamily_iff_linePairs_of_ne_zero (Or.inr rfl) hη hv hC

/-- For `s = 1` or `s = 2`, `[NeZero d]`, `IsPrimitiveRoot η d`, and `v ^ d = -1`,
`C ⊆ fermatFamily s d η v` is skew iff both `Prod.snd` and `phiPlusMap d` are injective on
`linePairs s d η v C`. -/
theorem isSkewFamily_of_subset_fermatFamily_iff_linePairs {s : Fin 3} (hs : s = 1 ∨ s = 2)
    {d : ℕ} [NeZero d] {η v : ℂ} (hη : IsPrimitiveRoot η d) (hv : v ^ d = -1)
    {C : Set (Set (ℙ ℂ (Fin 4 → ℂ)))} (hC : C ⊆ fermatFamily s d η v) :
    IsSkewFamily C ↔ (linePairs s d η v C : Set (Fin d × Fin d)).InjOn Prod.snd ∧
      (linePairs s d η v C : Set (Fin d × Fin d)).InjOn (phiPlusMap d) :=
  isSkewFamily_of_subset_fermatFamily_iff_linePairs_of_ne_zero hs hη
    (ne_zero_of_pow_eq_neg_one hv) hC

/-- For `s = 1` or `s = 2`, `[NeZero d]`, `IsPrimitiveRoot η d`, and `v ^ d = -1`,
`C ⊆ fermatFamily s d η v` is skew iff there exist `m = C.ncard` and `a, b : Fin m → Fin d` with
`StrictMono b`, injective `j ↦ phiPlusMap d (a j, b j)`, and `C = {L^s_{a_j, b_j} | j : Fin m}`. -/
theorem isSkewFamily_of_subset_fermatFamily_iff_exists_strictMono {s : Fin 3} (hs : s = 1 ∨ s = 2)
    {d : ℕ} [NeZero d] {η v : ℂ} (hη : IsPrimitiveRoot η d) (hv : v ^ d = -1)
    {C : Set (Set (ℙ ℂ (Fin 4 → ℂ)))} (hC : C ⊆ fermatFamily s d η v) :
    IsSkewFamily C ↔ ∃ (m : ℕ) (a b : Fin m → Fin d), StrictMono b ∧
      (Set.univ : Set (Fin m)).InjOn (fun j ↦ phiPlusMap d (a j, b j)) ∧ C.ncard = m ∧
      C = {ℓ | ∃ j : Fin m, ℓ = fermatLine s η v (a j) (b j)} := by
  have hv0 : v ≠ 0 := ne_zero_of_pow_eq_neg_one hv
  refine ⟨fun hskew ↦ ?_, fun ⟨m, a, b, hb, hphi, _, hCeq⟩ ↦ ?_⟩
  · obtain ⟨hsnd, hphiP⟩ :=
      (isSkewFamily_of_subset_fermatFamily_iff_linePairs hs hη hv hC).mp hskew
    let P := linePairs s d η v C; let m := P.card
    have hm : C.ncard = m := (card_linePairs_eq_ncard_of_subset s hη hv hC).symm
    let B : Finset (Fin d) := P.image Prod.snd
    have hBcard : B.card = m := Finset.card_image_of_injOn hsnd
    let fB : P → B := fun p ↦ ⟨p.1.2, Finset.mem_image_of_mem Prod.snd p.2⟩
    have hfB : Function.Bijective fB :=
      ⟨fun p q h ↦ Subtype.ext (hsnd p.2 q.2 (congrArg Subtype.val h)),
        fun y ↦ by obtain ⟨p, hp, hpy⟩ := Finset.mem_image.mp y.2; exact ⟨⟨p, hp⟩, Subtype.ext hpy⟩⟩
    let ePB : P ≃ B := Equiv.ofBijective fB hfB; let emb := B.orderEmbOfFin hBcard
    let pairOf : Fin m → P := fun j ↦ ePB.symm ⟨emb j, Finset.orderEmbOfFin_mem B hBcard j⟩
    have hpair_snd (j : Fin m) : (pairOf j).1.2 = emb j :=
      congrArg Subtype.val (ePB.apply_symm_apply ⟨emb j, Finset.orderEmbOfFin_mem B hBcard j⟩)
    have hpair_eq (j : Fin m) : ((pairOf j).1.1, emb j) = (pairOf j).1 :=
      Prod.ext rfl (hpair_snd j).symm
    refine ⟨m, fun j ↦ (pairOf j).1.1, emb, emb.strictMono, ?_, hm, ?_⟩
    · intro j₁ _ j₂ _ heq; dsimp only at heq; rw [hpair_eq j₁, hpair_eq j₂] at heq
      exact emb.injective (congrArg Subtype.val (ePB.symm.injective
        (Subtype.ext (hphiP (pairOf j₁).2 (pairOf j₂).2 heq))))
    · ext ℓ; simp only [Set.mem_ofPred_eq]; constructor
      · intro hℓ; obtain ⟨p, rfl⟩ := mem_fermatFamily_iff.mp (hC hℓ)
        have hpP : p ∈ P := by simp [P, hℓ]
        have hpB : p.2 ∈ (B : Set (Fin d)) := Finset.mem_image_of_mem Prod.snd hpP
        rw [← Finset.range_orderEmbOfFin B hBcard] at hpB; obtain ⟨j, hj⟩ := hpB
        have hp_pair : pairOf j = ⟨p, hpP⟩ :=
          ePB.injective ((ePB.apply_symm_apply _).trans (Subtype.ext hj))
        exact ⟨j, by rw [hp_pair, hj]⟩
      · rintro ⟨j, rfl⟩
        have hpC := mem_linePairs_iff.mp (pairOf j).2
        rwa [hpair_snd j] at hpC
  · rw [isSkewFamily_iff]; intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ hne
    rw [hCeq, Set.mem_ofPred_eq] at hℓ₁ hℓ₂; obtain ⟨j₁, rfl⟩ := hℓ₁; obtain ⟨j₂, rfl⟩ := hℓ₂
    have hj : j₁ ≠ j₂ := fun h ↦ hne (by rw [h])
    rw [disjoint_fermatLine12_iff hs hη hv0]
    exact ⟨fun h ↦ hj (hphi trivial trivial h), fun h ↦ hj (hb.injective h)⟩

end WithinFamilyCharacterizations

/-! ### Part 2: Single-family maximal skew cardinalities and the `3d` upper bound -/

section SingleFamilyMaxSkew

/-- For `[NeZero d]`, `diagFamily0Minus d η 0` equals `{L^0_{a,a} | a : Fin d}`. -/
theorem diagFamily0Minus_zero_eq {d : ℕ} [NeZero d] (η : ℂ) :
    diagFamily0Minus d η 0 = {ℓ | ∃ a : Fin d, ℓ = fermatLine0 η a a} := by
  ext ℓ; simp only [mem_diagFamily0Minus_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨⟨a, b⟩, hp, hℓ⟩ ↦ ?_, fun ⟨a, hℓ⟩ ↦ ⟨(a, a), ?_, hℓ⟩⟩
  · have hz := congrArg (finEquivZMod d) hp
    rw [finEquivZMod_phiMinusMap, finEquivZMod_apply, Fin.val_zero, Nat.cast_zero, sub_eq_zero,
      ← finEquivZMod_apply, ← finEquivZMod_apply] at hz
    have hab : b = a := (finEquivZMod d).injective hz; exact ⟨a, hab ▸ hℓ⟩
  · apply (finEquivZMod d).injective
    rw [finEquivZMod_phiMinusMap, finEquivZMod_apply, sub_self, Fin.val_zero, Nat.cast_zero]

/-- When `IsPrimitiveRoot η d`, `{L^0_{a,a} | a : Fin d}` is skew in `fermatFamily0 d η`. -/
theorem isSkewFamilyIn_fermatLine0_diag {d : ℕ} {η : ℂ} (hη : IsPrimitiveRoot η d) :
    IsSkewFamilyIn (fermatFamily0 d η) {ℓ | ∃ a : Fin d, ℓ = fermatLine0 η a a} := by
  rcases eq_or_ne d 0 with rfl | hd
  · have hemp : ({ℓ | ∃ a : Fin 0, ℓ = fermatLine0 η a a} : Set (Set (ℙ ℂ (Fin 4 → ℂ)))) = ∅ := by
      ext ℓ; simp
    rw [hemp]; exact isSkewFamilyIn_empty _
  · have : NeZero d := ⟨hd⟩
    rw [← diagFamily0Minus_zero_eq]; exact isSkewFamilyIn_diagFamily0Minus hη 0

/-- When `IsPrimitiveRoot η d`, `{L^0_{a,a} | a : Fin d}` has cardinality `d`. -/
theorem ncard_fermatLine0_diag {d : ℕ} {η : ℂ} (hη : IsPrimitiveRoot η d) :
    ({ℓ | ∃ a : Fin d, ℓ = fermatLine0 η a a} : Set (Set (ℙ ℂ (Fin 4 → ℂ)))).ncard = d := by
  rcases eq_or_ne d 0 with rfl | hd
  · have hemp : ({ℓ | ∃ a : Fin 0, ℓ = fermatLine0 η a a} : Set (Set (ℙ ℂ (Fin 4 → ℂ)))) = ∅ := by
      ext ℓ; simp
    rw [hemp, Set.ncard_empty]
  · have : NeZero d := ⟨hd⟩; rw [← diagFamily0Minus_zero_eq]; exact ncard_diagFamily0Minus hη 0

private lemma isSkewFamilyIn_fermatColumn_of_ne_zero {s : Fin 3} (hs : s = 1 ∨ s = 2) {d : ℕ}
    {η v : ℂ} (hη : IsPrimitiveRoot η d) (hv : v ≠ 0) (k : Fin d) :
    IsSkewFamilyIn (fermatFamily s d η v) (fermatColumn s d η v k) := by
  have : NeZero d := ⟨k.pos.ne'⟩
  rw [isSkewFamilyIn_iff]; refine ⟨fermatColumn_subset_fermatFamily s d η v k, ?_⟩
  intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ hne
  obtain ⟨i₁, rfl⟩ := mem_fermatColumn_iff.mp hℓ₁; obtain ⟨i₂, rfl⟩ := mem_fermatColumn_iff.mp hℓ₂
  have hi_ne : i₁ ≠ i₂ := fun h ↦ hne (congrArg _ (congrArg Fin.val h))
  rw [disjoint_fermatLine12_iff hs hη hv]
  exact ⟨fun h ↦ hi_ne ((bijective_phiPlusMap_snd d k).1 h), hi_ne⟩

/-- For `s = 1` or `s = 2`, `IsPrimitiveRoot η d`, `v ^ d = -1`, and `k : Fin d`, the column slice
`fermatColumn s d η v k` is skew in `fermatFamily s d η v`. -/
theorem isSkewFamilyIn_fermatColumn {s : Fin 3} (hs : s = 1 ∨ s = 2) {d : ℕ} {η v : ℂ}
    (hη : IsPrimitiveRoot η d) (hv : v ^ d = -1) (k : Fin d) :
    IsSkewFamilyIn (fermatFamily s d η v) (fermatColumn s d η v k) :=
  isSkewFamilyIn_fermatColumn_of_ne_zero hs hη (ne_zero_of_pow_eq_neg_one hv) k

/-- When `IsPrimitiveRoot η d` and `v ^ d = -1`, the `d` columns `fermatColumn s d η v k`
(`k : Fin d`) are pairwise disjoint for every `s : Fin 3`. -/
theorem pairwiseDisjoint_fermatColumn (s : Fin 3) {d : ℕ} {η v : ℂ}
    (hη : IsPrimitiveRoot η d) (hv : v ^ d = -1) :
    (Set.univ : Set (Fin d)).PairwiseDisjoint (fun k : Fin d ↦ fermatColumn s d η v k) := by
  have hv0 : v ≠ 0 := ne_zero_of_pow_eq_neg_one hv
  intro k₁ _ k₂ _ hne; change Disjoint (fermatColumn s d η v k₁) (fermatColumn s d η v k₂)
  rw [Set.disjoint_left]; intro ℓ h₁ h₂
  obtain ⟨i₁, rfl⟩ := mem_fermatColumn_iff.mp h₁; obtain ⟨i₂, heq⟩ := mem_fermatColumn_iff.mp h₂
  exact hne (Prod.mk.inj (@fermatLine_injective s d η v hη hv0 (k₁, i₁) (k₂, i₂) heq)).1

private lemma ncard_le_of_injOn_linePairs (s : Fin 3) {d : ℕ} {η v : ℂ}
    (hη : IsPrimitiveRoot η d) (hv : v ≠ 0) {C : Set (Set (ℙ ℂ (Fin 4 → ℂ)))}
    (hC : C ⊆ fermatFamily s d η v) {f : Fin d × Fin d → Fin d}
    (hf : (linePairs s d η v C : Set (Fin d × Fin d)).InjOn f) : C.ncard ≤ d := by
  rw [← card_linePairs_eq_ncard_of_subset_of_ne_zero s hη hv hC, ← Finset.card_image_of_injOn hf]
  exact (Finset.card_le_univ _).trans_eq (Finset.card_fin d)

/-- When `IsPrimitiveRoot η d`, `maxSkewCard (fermatFamily0 d η) = d`. -/
theorem maxSkewCard_fermatFamily0 {d : ℕ} {η : ℂ} (hη : IsPrimitiveRoot η d) :
    maxSkewCard (fermatFamily0 d η) = d := by
  rw [maxSkewCard_eq_iff_of_finite (finite_fermatFamily0 d η)]
  refine ⟨⟨{ℓ | ∃ a : Fin d, ℓ = fermatLine0 η a a}, isSkewFamilyIn_fermatLine0_diag hη,
    ncard_fermatLine0_diag hη⟩, fun C hC ↦ ?_⟩
  obtain ⟨hsub, hpair⟩ := isSkewFamilyIn_iff.mp hC
  exact ncard_le_of_injOn_linePairs 0 hη one_ne_zero (by rwa [fermatFamily_zero])
    (((isSkewFamily_of_subset_fermatFamily0_iff_linePairs hη 1 hsub).mp
      (isSkewFamily_iff.mpr hpair)).1)

/-- When `IsPrimitiveRoot η d`, `maxSkewCard (fermatFamily1 d η) = d`. -/
theorem maxSkewCard_fermatFamily1 {d : ℕ} {η : ℂ} (hη : IsPrimitiveRoot η d) :
    maxSkewCard (fermatFamily1 d η) = d := by
  rw [maxSkewCard_eq_iff_of_finite (finite_fermatFamily1 d η)]
  rcases eq_or_ne d 0 with rfl | hd
  · refine ⟨⟨∅, isSkewFamilyIn_empty _, Set.ncard_empty _⟩, fun C hC ↦ ?_⟩
    rw [Set.eq_empty_of_subset (isSkewFamilyIn_iff.mp hC).1 (by ext; simp), Set.ncard_empty]
  · have : NeZero d := ⟨hd⟩
    have hcol : IsSkewFamilyIn (fermatFamily1 d η) (fermatColumn 1 d η 1 (0 : Fin d)) := by
      rw [← fermatFamily_one d η 1]
      exact isSkewFamilyIn_fermatColumn_of_ne_zero (Or.inl rfl) hη one_ne_zero 0
    refine ⟨⟨fermatColumn 1 d η 1 (0 : Fin d), hcol,
      ncard_fermatColumn 1 hη one_ne_zero (0 : Fin d)⟩, fun C hC ↦ ?_⟩
    obtain ⟨hsub, hpair⟩ := isSkewFamilyIn_iff.mp hC
    exact ncard_le_of_injOn_linePairs 1 hη one_ne_zero (by rwa [fermatFamily_one])
      (((isSkewFamily_of_subset_fermatFamily1_iff_linePairs hη 1 hsub).mp
        (isSkewFamily_iff.mpr hpair)).1)

/-- When `IsPrimitiveRoot η d` and `v ≠ 0`, `maxSkewCard (fermatFamily2 d η v) = d`. -/
theorem maxSkewCard_fermatFamily2 {d : ℕ} {η v : ℂ} (hη : IsPrimitiveRoot η d) (hv : v ≠ 0) :
    maxSkewCard (fermatFamily2 d η v) = d := by
  rw [maxSkewCard_eq_iff_of_finite (finite_fermatFamily2 d η v)]
  rcases eq_or_ne d 0 with rfl | hd
  · refine ⟨⟨∅, isSkewFamilyIn_empty _, Set.ncard_empty _⟩, fun C hC ↦ ?_⟩
    rw [Set.eq_empty_of_subset (isSkewFamilyIn_iff.mp hC).1 (by ext; simp), Set.ncard_empty]
  · have : NeZero d := ⟨hd⟩
    have hcol : IsSkewFamilyIn (fermatFamily2 d η v) (fermatColumn 2 d η v (0 : Fin d)) := by
      rw [← fermatFamily_two d η v]
      exact isSkewFamilyIn_fermatColumn_of_ne_zero (Or.inr rfl) hη hv 0
    refine ⟨⟨fermatColumn 2 d η v (0 : Fin d), hcol,
      ncard_fermatColumn 2 hη hv (0 : Fin d)⟩, fun C hC ↦ ?_⟩
    obtain ⟨hsub, hpair⟩ := isSkewFamilyIn_iff.mp hC
    exact ncard_le_of_injOn_linePairs 2 hη hv (by rwa [fermatFamily_two])
      (((isSkewFamily_of_subset_fermatFamily2_iff_linePairs hη hv hsub).mp
        (isSkewFamily_iff.mpr hpair)).1)

/-- When `IsPrimitiveRoot η d` and `v ^ d = -1`, `maxSkewCard (fermatFamily s d η v) = d` for every
`s : Fin 3`. -/
theorem maxSkewCard_fermatFamily (s : Fin 3) {d : ℕ} {η v : ℂ}
    (hη : IsPrimitiveRoot η d) (hv : v ^ d = -1) : maxSkewCard (fermatFamily s d η v) = d := by
  fin_cases s <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, fermatFamily_zero,
    fermatFamily_one, fermatFamily_two]
  · exact maxSkewCard_fermatFamily0 hη
  · exact maxSkewCard_fermatFamily1 hη
  · exact maxSkewCard_fermatFamily2 hη (ne_zero_of_pow_eq_neg_one hv)

/-- For `3 ≤ d`, `fermatMaxSkew d ≤ 3 * d`. -/
theorem fermatMaxSkew_le_three_mul {d : ℕ} (hd : 3 ≤ d) : fermatMaxSkew d ≤ 3 * d := by
  obtain ⟨η, hη⟩ := exists_isPrimitiveRoot_complex (d := d) (by omega)
  obtain ⟨v, hv⟩ := exists_pow_eq_neg_one_complex (d := d) (by omega)
  rw [fermatMaxSkew_def, fermatLines_eq_union hd hη hv]
  have h12 := maxSkewCard_union_le_of_finite
    ((finite_fermatFamily0 d η).union (finite_fermatFamily1 d η)) (finite_fermatFamily2 d η v)
  have h01 := maxSkewCard_union_le_of_finite (finite_fermatFamily0 d η) (finite_fermatFamily1 d η)
  rw [maxSkewCard_fermatFamily0 hη, maxSkewCard_fermatFamily1 hη] at h01
  rw [maxSkewCard_fermatFamily2 hη (ne_zero_of_pow_eq_neg_one hv)] at h12
  omega

end SingleFamilyMaxSkew

/-! ### Part 3: Paired-family maximal skew cardinalities and the `2d` lower bound -/

section PairedFamilyMaxSkew

private lemma maxSkewCard_union_eq_two_mul {d : ℕ}
    {ℱ₁ ℱ₂ C₁ C₂ : Set (Set (ℙ ℂ (Fin 4 → ℂ)))}
    (hfin₁ : ℱ₁.Finite) (hfin₂ : ℱ₂.Finite) (hmax₁ : maxSkewCard ℱ₁ = d)
    (hmax₂ : maxSkewCard ℱ₂ = d) (hdisjℱ : Disjoint ℱ₁ ℱ₂)
    (hC₁ : IsSkewFamilyIn ℱ₁ C₁) (hC₂ : IsSkewFamilyIn ℱ₂ C₂)
    (hc₁ : C₁.ncard = d) (hc₂ : C₂.ncard = d)
    (hcross : ∀ ℓ₁ ∈ C₁, ∀ ℓ₂ ∈ C₂, Disjoint ℓ₁ ℓ₂) : maxSkewCard (ℱ₁ ∪ ℱ₂) = 2 * d := by
  obtain ⟨hsub₁, hpair₁⟩ := isSkewFamilyIn_iff.mp hC₁
  obtain ⟨hsub₂, hpair₂⟩ := isSkewFamilyIn_iff.mp hC₂
  have hdisj : Disjoint C₁ C₂ := hdisjℱ.mono hsub₁ hsub₂
  have hskew : IsSkewFamilyIn (ℱ₁ ∪ ℱ₂) (C₁ ∪ C₂) := isSkewFamilyIn_iff.mpr
    ⟨Set.union_subset_union hsub₁ hsub₂, isSkewFamily_iff.mp
      ((isSkewFamily_union_iff_of_disjoint hdisj (isSkewFamily_iff.mpr hpair₁)
        (isSkewFamily_iff.mpr hpair₂)).mpr hcross)⟩
  have hcard : (C₁ ∪ C₂).ncard = 2 * d := by
    rw [Set.ncard_union_eq hdisj (hfin₁.subset hsub₁) (hfin₂.subset hsub₂), hc₁, hc₂]; omega
  have hle : maxSkewCard (ℱ₁ ∪ ℱ₂) ≤ 2 * d := by
    have h := maxSkewCard_union_le_of_finite hfin₁ hfin₂; rw [hmax₁, hmax₂] at h; omega
  exact le_antisymm hle (hcard ▸ le_maxSkewCard_of_isSkewFamilyIn (hfin₁.union hfin₂) hskew)

/-- For `2 ≤ d` and `IsPrimitiveRoot η d`,
`maxSkewCard (fermatFamily0 d η ∪ fermatFamily1 d η) = 2 * d`. -/
theorem maxSkewCard_fermatFamily0_union_fermatFamily1 {d : ℕ} (hd : 2 ≤ d) {η : ℂ}
    (hη : IsPrimitiveRoot η d) :
    maxSkewCard (fermatFamily0 d η ∪ fermatFamily1 d η) = 2 * d := by
  have : NeZero d := ⟨by omega⟩
  let k₁ : Fin d := ⟨1, by omega⟩
  have hC₁ : IsSkewFamilyIn (fermatFamily1 d η) (fermatColumn 1 d η 1 k₁) := by
    rw [← fermatFamily_one d η 1]
    exact isSkewFamilyIn_fermatColumn_of_ne_zero (Or.inl rfl) hη one_ne_zero k₁
  refine maxSkewCard_union_eq_two_mul (finite_fermatFamily0 d η) (finite_fermatFamily1 d η)
    (maxSkewCard_fermatFamily0 hη) (maxSkewCard_fermatFamily1 hη)
    (disjoint_fermatFamily0_fermatFamily1 d η) (isSkewFamilyIn_diagFamily0Minus hη 0) hC₁
    (ncard_diagFamily0Minus hη 0) (ncard_fermatColumn 1 hη one_ne_zero k₁) ?_
  intro ℓ₀ hℓ₀ ℓ₁ hℓ₁
  obtain ⟨p, hp0, rfl⟩ := mem_diagFamily0Minus_iff.mp hℓ₀
  obtain ⟨i, rfl⟩ := mem_fermatColumn_iff.mp hℓ₁
  rw [fermatLine_one, disjoint_fermatLine0_fermatLine1_iff hη]
  have hrev0 : phiRevMinusMap d p = 0 := by
    apply (finEquivZMod d).injective
    have hm := congrArg (finEquivZMod d) hp0
    rw [finEquivZMod_phiMinusMap, finEquivZMod_apply, Fin.val_zero, Nat.cast_zero] at hm
    rw [finEquivZMod_phiRevMinusMap, finEquivZMod_apply, Fin.val_zero, Nat.cast_zero]
    linear_combination -hm
  rw [hrev0]; exact fun h ↦ by simpa [k₁] using congrArg Fin.val h

/-- For `2 ≤ d`, `IsPrimitiveRoot η d`, and `v ^ d = -1`,
`maxSkewCard (fermatFamily0 d η ∪ fermatFamily2 d η v) = 2 * d`. -/
theorem maxSkewCard_fermatFamily0_union_fermatFamily2 {d : ℕ} (hd : 2 ≤ d) {η v : ℂ}
    (hη : IsPrimitiveRoot η d) (hv : v ^ d = -1) :
    maxSkewCard (fermatFamily0 d η ∪ fermatFamily2 d η v) = 2 * d := by
  have : NeZero d := ⟨by omega⟩
  have hv0 : v ≠ 0 := ne_zero_of_pow_eq_neg_one hv
  let k₁ : Fin d := ⟨1, by omega⟩
  have hC₂ : IsSkewFamilyIn (fermatFamily2 d η v) (fermatColumn 2 d η v k₁) := by
    rw [← fermatFamily_two d η v]; exact isSkewFamilyIn_fermatColumn (Or.inr rfl) hη hv k₁
  refine maxSkewCard_union_eq_two_mul (finite_fermatFamily0 d η) (finite_fermatFamily2 d η v)
    (maxSkewCard_fermatFamily0 hη) (maxSkewCard_fermatFamily2 hη hv0)
    (disjoint_fermatFamily0_fermatFamily2 d η v) (isSkewFamilyIn_diagFamily0Plus hη 0) hC₂
    (ncard_diagFamily0Plus hη 0) (ncard_fermatColumn 2 hη hv0 k₁) ?_
  intro ℓ₀ hℓ₀ ℓ₂ hℓ₂
  obtain ⟨p, hp0, rfl⟩ := mem_diagFamily0Plus_iff.mp hℓ₀
  obtain ⟨i, rfl⟩ := mem_fermatColumn_iff.mp hℓ₂
  rw [fermatLine_two, disjoint_fermatLine0_fermatLine2_iff hη hv0, hp0]
  exact fun h ↦ by simpa [k₁] using congrArg Fin.val h

/-- For `s = 1` or `s = 2`, `2 ≤ d`, `IsPrimitiveRoot η d`, and `v ^ d = -1`,
`maxSkewCard (fermatFamily0 d η ∪ fermatFamily s d η v) = 2 * d`. -/
theorem maxSkewCard_fermatFamily0_union_fermatFamily {s : Fin 3} (hs : s = 1 ∨ s = 2) {d : ℕ}
    (hd : 2 ≤ d) {η v : ℂ} (hη : IsPrimitiveRoot η d) (hv : v ^ d = -1) :
    maxSkewCard (fermatFamily0 d η ∪ fermatFamily s d η v) = 2 * d := by
  rcases hs with rfl | rfl
  · rw [fermatFamily_one]; exact maxSkewCard_fermatFamily0_union_fermatFamily1 hd hη
  · rw [fermatFamily_two]; exact maxSkewCard_fermatFamily0_union_fermatFamily2 hd hη hv

/-- For `2 ≤ d` (`[NeZero d]`) and `IsPrimitiveRoot η d`,
`diagFamily12 1 d η (-1) 0 ∪ diagFamily12 2 d η (-1) ⟨1, _⟩` is skew in
`fermatFamily1 d η ∪ fermatFamily2 d η (-1)`. -/
theorem isSkewFamilyIn_diagFamily12_zero_union_one_neg_one {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {η : ℂ} (hη : IsPrimitiveRoot η d) :
    IsSkewFamilyIn (fermatFamily1 d η ∪ fermatFamily2 d η (-1))
      (diagFamily12 1 d η (-1) 0 ∪ diagFamily12 2 d η (-1) ⟨1, by omega⟩) := by
  have hv0 : (-1 : ℂ) ≠ 0 := by norm_num
  have hη0 : η ≠ 0 := ne_zero_of_isPrimitiveRoot_pos (by omega) hη
  obtain ⟨hsub₁, hpair₁⟩ := isSkewFamilyIn_iff.mp
    (isSkewFamilyIn_diagFamily12 (s := 1) (Or.inl rfl) hη hv0 0)
  obtain ⟨hsub₂, hpair₂⟩ := isSkewFamilyIn_iff.mp
    (isSkewFamilyIn_diagFamily12 (s := 2) (Or.inr rfl) hη hv0 ⟨1, by omega⟩)
  rw [fermatFamily_one] at hsub₁; rw [fermatFamily_two] at hsub₂
  have hdisj := (disjoint_fermatFamily1_fermatFamily2_of_ne_zero d hη0 (-1)).mono hsub₁ hsub₂
  rw [isSkewFamilyIn_iff]; refine ⟨Set.union_subset_union hsub₁ hsub₂, ?_⟩
  rw [← isSkewFamily_iff, isSkewFamily_union_iff_of_disjoint hdisj
    (isSkewFamily_iff.mpr hpair₁) (isSkewFamily_iff.mpr hpair₂)]
  intro ℓ₁ hℓ₁ ℓ₂ hℓ₂
  obtain ⟨p, hp, rfl⟩ := mem_diagFamily12_iff.mp hℓ₁
  obtain ⟨q, hq, rfl⟩ := mem_diagFamily12_iff.mp hℓ₂
  rw [fermatLine_one, fermatLine_two, disjoint_fermatLine1_fermatLine2_neg_one_iff hη, hp, hq]
  exact fun h ↦ by simpa using congrArg Fin.val h

/-- For `2 ≤ d` (`[NeZero d]`) and `IsPrimitiveRoot η d`,
`diagFamily12 1 d η (-1) 0 ∪ diagFamily12 2 d η (-1) ⟨1, _⟩` has cardinality `2 * d`. -/
theorem ncard_diagFamily12_zero_union_one_neg_one {d : ℕ} [NeZero d] (hd : 2 ≤ d) {η : ℂ}
    (hη : IsPrimitiveRoot η d) :
    (diagFamily12 1 d η (-1) 0 ∪ diagFamily12 2 d η (-1) ⟨1, by omega⟩).ncard = 2 * d := by
  have hv0 : (-1 : ℂ) ≠ 0 := by norm_num
  have hη0 : η ≠ 0 := ne_zero_of_isPrimitiveRoot_pos (by omega) hη
  have hsub₁ : diagFamily12 1 d η (-1) 0 ⊆ fermatFamily1 d η := by
    rw [← fermatFamily_one d η (-1)]; exact diagFamily12_subset_fermatFamily 1 d η (-1) 0
  have hsub₂ : diagFamily12 2 d η (-1) ⟨1, by omega⟩ ⊆ fermatFamily2 d η (-1) := by
    rw [← fermatFamily_two d η (-1)]
    exact diagFamily12_subset_fermatFamily 2 d η (-1) ⟨1, by omega⟩
  have hdisj := (disjoint_fermatFamily1_fermatFamily2_of_ne_zero d hη0 (-1)).mono hsub₁ hsub₂
  rw [Set.ncard_union_eq hdisj ((finite_fermatFamily1 d η).subset hsub₁)
    ((finite_fermatFamily2 d η (-1)).subset hsub₂), ncard_diagFamily12 1 hη hv0 0,
    ncard_diagFamily12 2 hη hv0 ⟨1, by omega⟩]; omega

/-- For `2 ≤ d`, `IsPrimitiveRoot η d`, and `v ^ d = -1`,
`maxSkewCard (fermatFamily1 d η ∪ fermatFamily2 d η v) = 2 * d`. -/
theorem maxSkewCard_fermatFamily1_union_fermatFamily2 {d : ℕ} (hd : 2 ≤ d) {η v : ℂ}
    (hη : IsPrimitiveRoot η d) (hv : v ^ d = -1) :
    maxSkewCard (fermatFamily1 d η ∪ fermatFamily2 d η v) = 2 * d := by
  have : NeZero d := ⟨by omega⟩
  have : Fact (1 < d) := ⟨by omega⟩
  have hv0 : v ≠ 0 := ne_zero_of_pow_eq_neg_one hv
  have hv2d : (v ^ 2) ^ d = 1 := by rw [pow_right_comm, hv]; norm_num
  obtain ⟨r_nat, hr_lt, hr_eq⟩ := hη.eq_pow_of_pow_eq_one hv2d
  let r : Fin d := ⟨r_nat, hr_lt⟩
  let u : Fin d := (finEquivZMod d).symm (1 - (r : ZMod d))
  have hC₁ : IsSkewFamilyIn (fermatFamily1 d η) (diagFamily12 1 d η v 0) := by
    rw [← fermatFamily_one d η v]; exact isSkewFamilyIn_diagFamily12 (Or.inl rfl) hη hv0 0
  have hC₂ : IsSkewFamilyIn (fermatFamily2 d η v) (diagFamily12 2 d η v u) := by
    rw [← fermatFamily_two d η v]; exact isSkewFamilyIn_diagFamily12 (Or.inr rfl) hη hv0 u
  refine maxSkewCard_union_eq_two_mul (finite_fermatFamily1 d η) (finite_fermatFamily2 d η v)
    (maxSkewCard_fermatFamily1 hη) (maxSkewCard_fermatFamily2 hη hv0)
    (disjoint_fermatFamily1_fermatFamily2 hη.pow_eq_one hv) hC₁ hC₂
    (ncard_diagFamily12 1 hη hv0 0) (ncard_diagFamily12 2 hη hv0 u) ?_
  intro ℓ₁ hℓ₁ ℓ₂ hℓ₂
  obtain ⟨p, hp0, rfl⟩ := mem_diagFamily12_iff.mp hℓ₁
  obtain ⟨q, hqu, rfl⟩ := mem_diagFamily12_iff.mp hℓ₂
  rw [fermatLine_one, fermatLine_two, disjoint_fermatLine1_fermatLine2_iff hη hv0]; intro hpow
  have hpow' : η ^ ((r : ℕ) + ((q.1 : ℕ) + 2 * (q.2 : ℕ))) = η ^ ((p.1 : ℕ) + 2 * (p.2 : ℕ)) := by
    rw [pow_add, show η ^ (r : ℕ) = v ^ 2 from hr_eq, hpow]
  have hz := zmod_natCast_eq_of_pow_eq (by omega) hη hpow'; push_cast at hz
  have hqp : (r : ZMod d) + finEquivZMod d (psiMap d q) = finEquivZMod d (psiMap d p) := by
    rw [finEquivZMod_psiMap, finEquivZMod_psiMap]; exact hz
  rw [hp0, hqu, finEquivZMod_apply d 0, Fin.val_zero, Nat.cast_zero,
    (finEquivZMod d).apply_symm_apply] at hqp
  exact one_ne_zero (by linear_combination hqp : (1 : ZMod d) = 0)

/-- For `3 ≤ d`, `2 * d ≤ fermatMaxSkew d`. -/
theorem two_mul_le_fermatMaxSkew {d : ℕ} (hd : 3 ≤ d) : 2 * d ≤ fermatMaxSkew d := by
  obtain ⟨η, hη⟩ := exists_isPrimitiveRoot_complex (d := d) (by omega)
  rw [fermatMaxSkew_def, ← maxSkewCard_fermatFamily0_union_fermatFamily1 (by omega) hη]
  exact maxSkewCard_mono_of_finite
    (Set.union_subset (fermatFamily0_subset_fermatLines hη.pow_eq_one)
      (fermatFamily1_subset_fermatLines hη.pow_eq_one))
    (finite_fermatLines hd)

/-- For `3 ≤ d`, `2 * d ≤ fermatMaxSkew d ∧ fermatMaxSkew d ≤ 3 * d`. -/
theorem two_mul_le_fermatMaxSkew_and_le_three_mul {d : ℕ} (hd : 3 ≤ d) :
    2 * d ≤ fermatMaxSkew d ∧ fermatMaxSkew d ≤ 3 * d :=
  ⟨two_mul_le_fermatMaxSkew hd, fermatMaxSkew_le_three_mul hd⟩

end PairedFamilyMaxSkew

/-! ### Part 4: Cross-family skew characterizations and `F_3` sharpness -/

section CrossFamilyCharacterizations

/-- For `[NeZero d]`, `IsPrimitiveRoot η d`, and skew `C₀ ⊆ fermatFamily0 d η`,
`C₁ ⊆ fermatFamily1 d η`, `C₀ ∪ C₁` is skew iff
`Disjoint C₁ (fermatColumn 1 d η v (phiRevMinusMap d p))` for every `p ∈ linePairs 0 d η v C₀`. -/
theorem isSkewFamily_union_fermatFamily0_fermatFamily1_iff {d : ℕ} [NeZero d] {η : ℂ}
    (hη : IsPrimitiveRoot η d) (v : ℂ) {C₀ C₁ : Set (Set (ℙ ℂ (Fin 4 → ℂ)))}
    (hC₀ : C₀ ⊆ fermatFamily0 d η) (hC₁ : C₁ ⊆ fermatFamily1 d η)
    (hskew0 : IsSkewFamily C₀) (hskew1 : IsSkewFamily C₁) :
    IsSkewFamily (C₀ ∪ C₁) ↔
      ∀ p ∈ linePairs 0 d η v C₀, Disjoint C₁ (fermatColumn 1 d η v (phiRevMinusMap d p)) := by
  rw [isSkewFamily_union_iff_of_disjoint
    ((disjoint_fermatFamily0_fermatFamily1 d η).mono hC₀ hC₁) hskew0 hskew1]
  refine ⟨fun hall p hp ↦ ?_, fun hall ℓ₀ hℓ₀ ℓ₁ hℓ₁ ↦ ?_⟩
  · rw [mem_linePairs_iff, fermatLine_zero] at hp; rw [Set.disjoint_left]
    intro ℓ hℓ1 hcol; obtain ⟨i, rfl⟩ := mem_fermatColumn_iff.mp hcol; rw [fermatLine_one] at hℓ1
    exact ((disjoint_fermatLine0_fermatLine1_iff hη p.1 p.2 (phiRevMinusMap d p) i).mp
      (hall _ hp _ hℓ1)) rfl
  · obtain ⟨p, rfl⟩ := mem_fermatFamily0_iff.mp (hC₀ hℓ₀)
    obtain ⟨q, rfl⟩ := mem_fermatFamily1_iff.mp (hC₁ hℓ₁)
    rw [disjoint_fermatLine0_fermatLine1_iff hη]; intro heq
    have hp : p ∈ linePairs 0 d η v C₀ := by simp [hℓ₀]
    have hcol : fermatLine1 η q.1 q.2 ∈ fermatColumn 1 d η v (phiRevMinusMap d p) := by
      rw [heq]; exact mem_fermatColumn_iff.mpr ⟨q.2, by rw [fermatLine_one]⟩
    exact Set.disjoint_left.mp (hall p hp) hℓ₁ hcol

/-- Finset-image formulation of `isSkewFamily_union_fermatFamily0_fermatFamily1_iff`. -/
theorem isSkewFamily_union_fermatFamily0_fermatFamily1_iff_disjoint_image {d : ℕ} [NeZero d]
    {η : ℂ} (hη : IsPrimitiveRoot η d) (v : ℂ) {C₀ C₁ : Set (Set (ℙ ℂ (Fin 4 → ℂ)))}
    (hC₀ : C₀ ⊆ fermatFamily0 d η) (hC₁ : C₁ ⊆ fermatFamily1 d η)
    (hskew0 : IsSkewFamily C₀) (hskew1 : IsSkewFamily C₁) :
    IsSkewFamily (C₀ ∪ C₁) ↔ Disjoint ((linePairs 0 d η v C₀).image (phiRevMinusMap d))
      ((linePairs 1 d η v C₁).image Prod.fst) := by
  rw [isSkewFamily_union_fermatFamily0_fermatFamily1_iff hη v hC₀ hC₁ hskew0 hskew1,
    Finset.disjoint_left]
  simp only [Finset.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine ⟨fun hall p hp ⟨q, hq, hqp⟩ ↦ ?_, fun hall p hp ↦ ?_⟩
  · rw [mem_linePairs_iff, fermatLine_one] at hq
    have hcol : fermatLine1 η q.1 q.2 ∈ fermatColumn 1 d η v (phiRevMinusMap d p) := by
      rw [← hqp]; exact mem_fermatColumn_iff.mpr ⟨q.2, by rw [fermatLine_one]⟩
    exact Set.disjoint_left.mp (hall p hp) hq hcol
  · rw [Set.disjoint_left]; intro ℓ hℓ1 hcol; obtain ⟨i, rfl⟩ := mem_fermatColumn_iff.mp hcol
    exact hall p hp ⟨(phiRevMinusMap d p, i), by simpa using hℓ1, rfl⟩

/-- On `F_3`, `C₀ = {L^0_{0,1}}` and `C₁ = {L^1_{2,0}}` satisfy `C₁ ∩ L^1_k = ∅` for every `k` in
the `phiMinusMap 3` image of `C₀`, yet `C₀ ∪ C₁` is not skew. -/
theorem not_isSkewFamily_union_of_inter_phiMinusMap_eq_empty_three
    {η : ℂ} (hη : IsPrimitiveRoot η 3) :
    let C₀ : Set (Set (ℙ ℂ (Fin 4 → ℂ))) := {fermatLine0 η (0 : Fin 3) (1 : Fin 3)}
    let C₁ : Set (Set (ℙ ℂ (Fin 4 → ℂ))) := {fermatLine1 η (2 : Fin 3) (0 : Fin 3)}
    IsSkewFamilyIn (fermatFamily0 3 η) C₀ ∧ IsSkewFamilyIn (fermatFamily1 3 η) C₁ ∧
      (∀ p ∈ linePairs 0 3 η (-1) C₀, C₁ ∩ fermatColumn 1 3 η (-1) (phiMinusMap 3 p) = ∅) ∧
      ¬ IsSkewFamily (C₀ ∪ C₁) := by
  dsimp only
  refine ⟨isSkewFamilyIn_iff.mpr ⟨Set.singleton_subset_iff.mpr (mem_fermatFamily0_iff.mpr
      ⟨(0, 1), rfl⟩), isSkewFamily_iff.mp (isSkewFamily_singleton _)⟩,
    isSkewFamilyIn_iff.mpr ⟨Set.singleton_subset_iff.mpr (mem_fermatFamily1_iff.mpr
      ⟨(2, 0), rfl⟩), isSkewFamily_iff.mp (isSkewFamily_singleton _)⟩, ?_, ?_⟩
  · intro p hp
    rw [mem_linePairs_iff, fermatLine_zero, Set.mem_singleton_iff] at hp
    have hp_eq : p = (0, 1) := fermatLine0_injective hη hp; subst hp_eq
    have hpm : (phiMinusMap 3 ((0 : Fin 3), (1 : Fin 3)) : ℕ) = ((1 : Fin 3) : ℕ) := by
      rw [phiMinusMap_eq]; decide
    rw [hpm, Set.eq_empty_iff_forall_notMem]; rintro ℓ ⟨hℓ1, hcol⟩
    rw [Set.mem_singleton_iff] at hℓ1; obtain ⟨i, hi⟩ := mem_fermatColumn_iff.mp hcol
    rw [fermatLine_one, hℓ1] at hi
    exact absurd (Prod.mk.inj (@fermatLine1_injective 3 η hη (2, 0) (1, i) hi)).1 (by decide)
  · intro hskew
    have hne : fermatLine0 η (0 : Fin 3) (1 : Fin 3) ≠ fermatLine1 η (2 : Fin 3) (0 : Fin 3) :=
      fun h ↦ Set.disjoint_left.mp (disjoint_fermatFamily0_fermatFamily1 3 η)
        (mem_fermatFamily0_iff.mpr ⟨(0, 1), rfl⟩) (h ▸ mem_fermatFamily1_iff.mpr ⟨(2, 0), rfl⟩)
    have hdisj := (isSkewFamily_iff.mp hskew) (Or.inl rfl) (Or.inr rfl) hne
    rw [disjoint_fermatLine0_fermatLine1_iff hη, phiRevMinusMap_eq] at hdisj
    exact hdisj (by decide)

/-- Existential witness on `F_3` of skew subfamilies `C₀ ⊆ L^0` and `C₁ ⊆ L^1` satisfying
`C₁ ∩ L^1_k = ∅` for every `k` in the `phiMinusMap 3` image of `C₀` whose union `C₀ ∪ C₁` is not
skew. -/
theorem exists_not_isSkewFamily_union_of_inter_phiMinusMap_eq_empty_three :
    ∃ (η : ℂ) (C₀ C₁ : Set (Set (ℙ ℂ (Fin 4 → ℂ)))), IsPrimitiveRoot η 3 ∧
      IsSkewFamilyIn (fermatFamily0 3 η) C₀ ∧ IsSkewFamilyIn (fermatFamily1 3 η) C₁ ∧
      (∀ p ∈ linePairs 0 3 η (-1) C₀, C₁ ∩ fermatColumn 1 3 η (-1) (phiMinusMap 3 p) = ∅) ∧
      ¬ IsSkewFamily (C₀ ∪ C₁) := by
  obtain ⟨η, hη⟩ := exists_isPrimitiveRoot_complex (by decide : 1 ≤ 3)
  exact ⟨η, _, _, hη, not_isSkewFamily_union_of_inter_phiMinusMap_eq_empty_three hη⟩

/-- For `[NeZero d]`, `IsPrimitiveRoot η d`, `v ^ d = -1`, and skew `C₀ ⊆ fermatFamily0 d η`,
`C₂ ⊆ fermatFamily2 d η v`, `C₀ ∪ C₂` is skew iff
`Disjoint C₂ (fermatColumn 2 d η v (phiPlusMap d p))` for every `p ∈ linePairs 0 d η v C₀`. -/
theorem isSkewFamily_union_fermatFamily0_fermatFamily2_iff {d : ℕ} [NeZero d] {η v : ℂ}
    (hη : IsPrimitiveRoot η d) (hv : v ^ d = -1) {C₀ C₂ : Set (Set (ℙ ℂ (Fin 4 → ℂ)))}
    (hC₀ : C₀ ⊆ fermatFamily0 d η) (hC₂ : C₂ ⊆ fermatFamily2 d η v)
    (hskew0 : IsSkewFamily C₀) (hskew2 : IsSkewFamily C₂) :
    IsSkewFamily (C₀ ∪ C₂) ↔
      ∀ p ∈ linePairs 0 d η v C₀, Disjoint C₂ (fermatColumn 2 d η v (phiPlusMap d p)) := by
  have hv0 : v ≠ 0 := ne_zero_of_pow_eq_neg_one hv
  rw [isSkewFamily_union_iff_of_disjoint
    ((disjoint_fermatFamily0_fermatFamily2 d η v).mono hC₀ hC₂) hskew0 hskew2]
  refine ⟨fun hall p hp ↦ ?_, fun hall ℓ₀ hℓ₀ ℓ₂ hℓ₂ ↦ ?_⟩
  · rw [mem_linePairs_iff, fermatLine_zero] at hp; rw [Set.disjoint_left]
    intro ℓ hℓ2 hcol; obtain ⟨i, rfl⟩ := mem_fermatColumn_iff.mp hcol; rw [fermatLine_two] at hℓ2
    exact ((disjoint_fermatLine0_fermatLine2_iff hη hv0 p.1 p.2 (phiPlusMap d p) i).mp
      (hall _ hp _ hℓ2)) rfl
  · obtain ⟨p, rfl⟩ := mem_fermatFamily0_iff.mp (hC₀ hℓ₀)
    obtain ⟨q, rfl⟩ := mem_fermatFamily2_iff.mp (hC₂ hℓ₂)
    rw [disjoint_fermatLine0_fermatLine2_iff hη hv0]; intro heq
    have hp : p ∈ linePairs 0 d η v C₀ := by simp [hℓ₀]
    have hcol : fermatLine2 η v q.1 q.2 ∈ fermatColumn 2 d η v (phiPlusMap d p) := by
      rw [heq]; exact mem_fermatColumn_iff.mpr ⟨q.2, by rw [fermatLine_two]⟩
    exact Set.disjoint_left.mp (hall p hp) hℓ₂ hcol

/-- Finset-image formulation of `isSkewFamily_union_fermatFamily0_fermatFamily2_iff`. -/
theorem isSkewFamily_union_fermatFamily0_fermatFamily2_iff_disjoint_image {d : ℕ} [NeZero d]
    {η v : ℂ} (hη : IsPrimitiveRoot η d) (hv : v ^ d = -1) {C₀ C₂ : Set (Set (ℙ ℂ (Fin 4 → ℂ)))}
    (hC₀ : C₀ ⊆ fermatFamily0 d η) (hC₂ : C₂ ⊆ fermatFamily2 d η v)
    (hskew0 : IsSkewFamily C₀) (hskew2 : IsSkewFamily C₂) :
    IsSkewFamily (C₀ ∪ C₂) ↔ Disjoint ((linePairs 0 d η v C₀).image (phiPlusMap d))
      ((linePairs 2 d η v C₂).image Prod.fst) := by
  rw [isSkewFamily_union_fermatFamily0_fermatFamily2_iff hη hv hC₀ hC₂ hskew0 hskew2,
    Finset.disjoint_left]
  simp only [Finset.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine ⟨fun hall p hp ⟨q, hq, hqp⟩ ↦ ?_, fun hall p hp ↦ ?_⟩
  · rw [mem_linePairs_iff, fermatLine_two] at hq
    have hcol : fermatLine2 η v q.1 q.2 ∈ fermatColumn 2 d η v (phiPlusMap d p) := by
      rw [← hqp]; exact mem_fermatColumn_iff.mpr ⟨q.2, by rw [fermatLine_two]⟩
    exact Set.disjoint_left.mp (hall p hp) hq hcol
  · rw [Set.disjoint_left]; intro ℓ hℓ2 hcol; obtain ⟨i, rfl⟩ := mem_fermatColumn_iff.mp hcol
    exact hall p hp ⟨(phiPlusMap d p, i), by simpa using hℓ2, rfl⟩

/-- For `[NeZero d]`, `IsPrimitiveRoot η d`, and skew `C₁ ⊆ fermatFamily1 d η`,
`C₂ ⊆ fermatFamily2 d η (-1)`, `C₁ ∪ C₂` is skew iff their `psiMap d` images are disjoint. -/
theorem isSkewFamily_union_fermatFamily1_fermatFamily2_neg_one_iff {d : ℕ} [NeZero d] {η : ℂ}
    (hη : IsPrimitiveRoot η d) {C₁ C₂ : Set (Set (ℙ ℂ (Fin 4 → ℂ)))}
    (hC₁ : C₁ ⊆ fermatFamily1 d η) (hC₂ : C₂ ⊆ fermatFamily2 d η (-1))
    (hskew1 : IsSkewFamily C₁) (hskew2 : IsSkewFamily C₂) :
    IsSkewFamily (C₁ ∪ C₂) ↔ Disjoint ((linePairs 1 d η (-1) C₁).image (psiMap d))
      ((linePairs 2 d η (-1) C₂).image (psiMap d)) := by
  have hη0 : η ≠ 0 := ne_zero_of_isPrimitiveRoot_pos (Nat.pos_of_ne_zero (NeZero.ne d)) hη
  rw [isSkewFamily_union_iff_of_disjoint
    ((disjoint_fermatFamily1_fermatFamily2_of_ne_zero d hη0 (-1)).mono hC₁ hC₂) hskew1 hskew2,
    Finset.disjoint_left]
  simp only [Finset.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine ⟨fun hall p hp ⟨q, hq, heq⟩ ↦ ?_, fun hall ℓ₁ hℓ₁ ℓ₂ hℓ₂ ↦ ?_⟩
  · rw [mem_linePairs_iff, fermatLine_one] at hp; rw [mem_linePairs_iff, fermatLine_two] at hq
    exact ((disjoint_fermatLine1_fermatLine2_neg_one_iff hη p.1 p.2 q.1 q.2).mp
      (hall _ hp _ hq)) heq.symm
  · obtain ⟨p, rfl⟩ := mem_fermatFamily1_iff.mp (hC₁ hℓ₁)
    obtain ⟨q, rfl⟩ := mem_fermatFamily2_iff.mp (hC₂ hℓ₂)
    rw [disjoint_fermatLine1_fermatLine2_neg_one_iff hη]; intro heq
    exact hall p (by simp [hℓ₁]) ⟨q, by simp [hℓ₂], heq.symm⟩

end CrossFamilyCharacterizations

/-! ### Part 5: Obstructions when index images cover `Fin d` -/

section FullImageObstructions

/-- For odd `d`, `IsPrimitiveRoot η d`, `k : Fin d`, and `C₂ ⊆ fermatFamily2 d η (-1)`, if
`fermatColumn 1 d η (-1) k ∪ C₂` is skew then `C₂ = ∅`. -/
theorem eq_empty_of_isSkewFamily_fermatColumn1_union_fermatFamily2_neg_one {d : ℕ} (hd : Odd d)
    {η : ℂ} (hη : IsPrimitiveRoot η d) (k : Fin d) {C₂ : Set (Set (ℙ ℂ (Fin 4 → ℂ)))}
    (hC₂ : C₂ ⊆ fermatFamily2 d η (-1))
    (hskew : IsSkewFamily (fermatColumn 1 d η (-1) k ∪ C₂)) : C₂ = ∅ := by
  have : NeZero d := ⟨hd.pos.ne'⟩; have hη0 : η ≠ 0 := ne_zero_of_isPrimitiveRoot_pos hd.pos hη
  rw [Set.eq_empty_iff_forall_notMem]; intro ℓ hℓ
  obtain ⟨⟨t, j⟩, rfl⟩ := mem_fermatFamily2_iff.mp (hC₂ hℓ)
  obtain ⟨i, hi⟩ := (bijective_psiMap_snd_of_odd hd k).2 (psiMap d (t, j))
  have hcol : fermatLine1 η k i ∈ fermatColumn 1 d η (-1) k :=
    mem_fermatColumn_iff.mpr ⟨i, by rw [fermatLine_one]⟩
  have hne : fermatLine1 η k i ≠ fermatLine2 η (-1) t j :=
    fun h ↦ Set.disjoint_left.mp (disjoint_fermatFamily1_fermatFamily2_of_ne_zero d hη0 (-1))
      (mem_fermatFamily1_iff.mpr ⟨(k, i), rfl⟩) (h ▸ mem_fermatFamily2_iff.mpr ⟨(t, j), rfl⟩)
  exact ((disjoint_fermatLine1_fermatLine2_neg_one_iff hη k i t j).mp
    ((isSkewFamily_iff.mp hskew) (Or.inl hcol) (Or.inr hℓ) hne)) hi

/-- For odd `d`, `IsPrimitiveRoot η d`, `k : Fin d`, and `C₁ ⊆ fermatFamily1 d η`, if
`C₁ ∪ fermatColumn 2 d η (-1) k` is skew then `C₁ = ∅`. -/
theorem eq_empty_of_isSkewFamily_fermatFamily1_union_fermatColumn2_neg_one {d : ℕ} (hd : Odd d)
    {η : ℂ} (hη : IsPrimitiveRoot η d) (k : Fin d) {C₁ : Set (Set (ℙ ℂ (Fin 4 → ℂ)))}
    (hC₁ : C₁ ⊆ fermatFamily1 d η)
    (hskew : IsSkewFamily (C₁ ∪ fermatColumn 2 d η (-1) k)) : C₁ = ∅ := by
  have : NeZero d := ⟨hd.pos.ne'⟩; have hη0 : η ≠ 0 := ne_zero_of_isPrimitiveRoot_pos hd.pos hη
  rw [Set.eq_empty_iff_forall_notMem]; intro ℓ hℓ
  obtain ⟨⟨t, j⟩, rfl⟩ := mem_fermatFamily1_iff.mp (hC₁ hℓ)
  obtain ⟨i, hi⟩ := (bijective_psiMap_snd_of_odd hd k).2 (psiMap d (t, j))
  have hcol : fermatLine2 η (-1) k i ∈ fermatColumn 2 d η (-1) k :=
    mem_fermatColumn_iff.mpr ⟨i, by rw [fermatLine_two]⟩
  have hne : fermatLine1 η t j ≠ fermatLine2 η (-1) k i :=
    fun h ↦ Set.disjoint_left.mp (disjoint_fermatFamily1_fermatFamily2_of_ne_zero d hη0 (-1))
      (mem_fermatFamily1_iff.mpr ⟨(t, j), rfl⟩) (h ▸ mem_fermatFamily2_iff.mpr ⟨(k, i), rfl⟩)
  exact ((disjoint_fermatLine1_fermatLine2_neg_one_iff hη t j k i).mp
    ((isSkewFamily_iff.mp hskew) (Or.inl hℓ) (Or.inr hcol) hne)) hi.symm

/-- For odd `d`, `IsPrimitiveRoot η d`, `v ^ d = -1`, `k : Fin d`, and `C₂ ⊆ fermatFamily2 d η v`,
if `fermatColumn 1 d η v k ∪ C₂` is skew then `C₂ = ∅`. -/
theorem eq_empty_of_isSkewFamily_fermatColumn1_union_fermatFamily2 {d : ℕ} (hd : Odd d)
    {η v : ℂ} (hη : IsPrimitiveRoot η d) (hv : v ^ d = -1) (k : Fin d)
    {C₂ : Set (Set (ℙ ℂ (Fin 4 → ℂ)))} (hC₂ : C₂ ⊆ fermatFamily2 d η v)
    (hskew : IsSkewFamily (fermatColumn 1 d η v k ∪ C₂)) : C₂ = ∅ := by
  rw [fermatFamily2_eq_neg_one_of_odd hd hη hv] at hC₂
  have hcol : fermatColumn 1 d η v k = fermatColumn 1 d η (-1) k := by
    ext ℓ; simp [fermatColumn_def]
  rw [hcol] at hskew
  exact eq_empty_of_isSkewFamily_fermatColumn1_union_fermatFamily2_neg_one hd hη k hC₂ hskew

/-- For odd `d`, `IsPrimitiveRoot η d`, `v ^ d = -1`, `k : Fin d`, and `C₁ ⊆ fermatFamily1 d η`,
if `C₁ ∪ fermatColumn 2 d η v k` is skew then `C₁ = ∅`. -/
theorem eq_empty_of_isSkewFamily_fermatFamily1_union_fermatColumn2 {d : ℕ} (hd : Odd d)
    {η v : ℂ} (hη : IsPrimitiveRoot η d) (hv : v ^ d = -1) (k : Fin d)
    {C₁ : Set (Set (ℙ ℂ (Fin 4 → ℂ)))} (hC₁ : C₁ ⊆ fermatFamily1 d η)
    (hskew : IsSkewFamily (C₁ ∪ fermatColumn 2 d η v k)) : C₁ = ∅ := by
  rw [fermatColumn_two_eq_neg_one_of_odd hd hη hv k] at hskew
  exact eq_empty_of_isSkewFamily_fermatFamily1_union_fermatColumn2_neg_one hd hη k hC₁ hskew

private lemma eq_empty_of_disjoint_univ_image (s : Fin 3) {d : ℕ} {η v : ℂ}
    {C : Set (Set (ℙ ℂ (Fin 4 → ℂ)))} (hC : C ⊆ fermatFamily s d η v)
    {f : Fin d × Fin d → Fin d}
    (hdisj : Disjoint Finset.univ ((linePairs s d η v C).image f)) : C = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]; intro ℓ hℓ
  obtain ⟨q, rfl⟩ := mem_fermatFamily_iff.mp (hC hℓ)
  exact Finset.disjoint_left.mp hdisj (Finset.mem_univ (f q))
    (Finset.mem_image_of_mem f (mem_linePairs_iff.mpr hℓ))

/-- If `C₀ ⊆ fermatFamily0 d η`, `C₂ ⊆ fermatFamily2 d η v` (`v ^ d = -1`), `C₀ ∪ C₂` is skew, and
`phiPlusMap d` maps `linePairs 0 d η v C₀` onto `Fin d`, then `C₂ = ∅`. -/
theorem eq_empty_of_isSkewFamily_union_of_image_phiPlusMap_eq_univ {d : ℕ} [NeZero d] {η v : ℂ}
    (hη : IsPrimitiveRoot η d) (hv : v ^ d = -1) {C₀ C₂ : Set (Set (ℙ ℂ (Fin 4 → ℂ)))}
    (hC₀ : C₀ ⊆ fermatFamily0 d η) (hC₂ : C₂ ⊆ fermatFamily2 d η v)
    (hskew : IsSkewFamily (C₀ ∪ C₂))
    (hfull : (linePairs 0 d η v C₀).image (phiPlusMap d) = Finset.univ) : C₂ = ∅ := by
  have hdisj := (isSkewFamily_union_fermatFamily0_fermatFamily2_iff_disjoint_image hη hv hC₀ hC₂
    (hskew.mono Set.subset_union_left) (hskew.mono Set.subset_union_right)).mp hskew
  rw [hfull] at hdisj; exact eq_empty_of_disjoint_univ_image 2 (by rwa [fermatFamily_two]) hdisj

/-- If `C₀ ⊆ fermatFamily0 d η`, `C₁ ⊆ fermatFamily1 d η`, `C₀ ∪ C₁` is skew, and `phiRevMinusMap d`
maps `linePairs 0 d η v C₀` onto `Fin d`, then `C₁ = ∅`. -/
theorem eq_empty_of_isSkewFamily_union_of_image_phiRevMinusMap_eq_univ {d : ℕ} [NeZero d] {η : ℂ}
    (hη : IsPrimitiveRoot η d) (v : ℂ) {C₀ C₁ : Set (Set (ℙ ℂ (Fin 4 → ℂ)))}
    (hC₀ : C₀ ⊆ fermatFamily0 d η) (hC₁ : C₁ ⊆ fermatFamily1 d η) (hskew : IsSkewFamily (C₀ ∪ C₁))
    (hfull : (linePairs 0 d η v C₀).image (phiRevMinusMap d) = Finset.univ) : C₁ = ∅ := by
  have hdisj := (isSkewFamily_union_fermatFamily0_fermatFamily1_iff_disjoint_image hη v hC₀ hC₁
    (hskew.mono Set.subset_union_left) (hskew.mono Set.subset_union_right)).mp hskew
  rw [hfull] at hdisj; exact eq_empty_of_disjoint_univ_image 1 (by rwa [fermatFamily_one]) hdisj

/-- For `[NeZero d]`, `phiRevMinusMap d` maps `P` onto `Fin d` iff `phiMinusMap d` does. -/
theorem image_phiRevMinusMap_eq_univ_iff_image_phiMinusMap_eq_univ {d : ℕ} [NeZero d]
    (P : Finset (Fin d × Fin d)) :
    P.image (phiRevMinusMap d) = Finset.univ ↔ P.image (phiMinusMap d) = Finset.univ := by
  simp only [Finset.eq_univ_iff_forall, Finset.mem_image]
  have hneg (p : Fin d × Fin d) :
      finEquivZMod d (phiRevMinusMap d p) = -finEquivZMod d (phiMinusMap d p) := by
    rw [finEquivZMod_phiRevMinusMap, finEquivZMod_phiMinusMap]; ring
  refine ⟨fun h u ↦ ?_, fun h u ↦ ?_⟩
  · obtain ⟨p, hp, hpu⟩ := h ((finEquivZMod d).symm (-finEquivZMod d u))
    refine ⟨p, hp, (finEquivZMod d).injective ?_⟩
    have hz := (hneg p).symm.trans (congrArg (finEquivZMod d) hpu)
    rw [(finEquivZMod d).apply_symm_apply] at hz; linear_combination -hz
  · obtain ⟨p, hp, hpu⟩ := h ((finEquivZMod d).symm (-finEquivZMod d u))
    refine ⟨p, hp, (finEquivZMod d).injective ?_⟩
    rw [hneg p, hpu, (finEquivZMod d).apply_symm_apply, neg_neg]

/-- If `C₀ ⊆ fermatFamily0 d η`, `C₁ ⊆ fermatFamily1 d η`, `C₀ ∪ C₁` is skew, and `phiMinusMap d`
maps `linePairs 0 d η v C₀` onto `Fin d`, then `C₁ = ∅`. -/
theorem eq_empty_of_isSkewFamily_union_of_image_phiMinusMap_eq_univ {d : ℕ} [NeZero d] {η : ℂ}
    (hη : IsPrimitiveRoot η d) (v : ℂ) {C₀ C₁ : Set (Set (ℙ ℂ (Fin 4 → ℂ)))}
    (hC₀ : C₀ ⊆ fermatFamily0 d η) (hC₁ : C₁ ⊆ fermatFamily1 d η) (hskew : IsSkewFamily (C₀ ∪ C₁))
    (hfull : (linePairs 0 d η v C₀).image (phiMinusMap d) = Finset.univ) : C₁ = ∅ :=
  eq_empty_of_isSkewFamily_union_of_image_phiRevMinusMap_eq_univ hη v hC₀ hC₁ hskew
    ((image_phiRevMinusMap_eq_univ_iff_image_phiMinusMap_eq_univ _).mpr hfull)

/-- If `C₀ ⊆ fermatFamily0 d η`, `C₁ ⊆ fermatFamily1 d η`, `C₀ ∪ C₁` is skew, and `Prod.fst` maps
`linePairs 1 d η v C₁` onto `Fin d`, then `C₀ = ∅`. -/
theorem eq_empty_of_isSkewFamily_union_of_image_fst_one_eq_univ {d : ℕ} [NeZero d] {η : ℂ}
    (hη : IsPrimitiveRoot η d) (v : ℂ) {C₀ C₁ : Set (Set (ℙ ℂ (Fin 4 → ℂ)))}
    (hC₀ : C₀ ⊆ fermatFamily0 d η) (hC₁ : C₁ ⊆ fermatFamily1 d η) (hskew : IsSkewFamily (C₀ ∪ C₁))
    (hfull : (linePairs 1 d η v C₁).image Prod.fst = Finset.univ) : C₀ = ∅ := by
  have hdisj := (isSkewFamily_union_fermatFamily0_fermatFamily1_iff_disjoint_image hη v hC₀ hC₁
    (hskew.mono Set.subset_union_left) (hskew.mono Set.subset_union_right)).mp hskew
  rw [hfull] at hdisj
  exact eq_empty_of_disjoint_univ_image 0 (by rwa [fermatFamily_zero]) hdisj.symm

/-- If `C₀ ⊆ fermatFamily0 d η`, `C₂ ⊆ fermatFamily2 d η v` (`v ^ d = -1`), `C₀ ∪ C₂` is skew, and
`Prod.fst` maps `linePairs 2 d η v C₂` onto `Fin d`, then `C₀ = ∅`. -/
theorem eq_empty_of_isSkewFamily_union_of_image_fst_two_eq_univ {d : ℕ} [NeZero d] {η v : ℂ}
    (hη : IsPrimitiveRoot η d) (hv : v ^ d = -1) {C₀ C₂ : Set (Set (ℙ ℂ (Fin 4 → ℂ)))}
    (hC₀ : C₀ ⊆ fermatFamily0 d η) (hC₂ : C₂ ⊆ fermatFamily2 d η v)
    (hskew : IsSkewFamily (C₀ ∪ C₂))
    (hfull : (linePairs 2 d η v C₂).image Prod.fst = Finset.univ) : C₀ = ∅ := by
  have hdisj := (isSkewFamily_union_fermatFamily0_fermatFamily2_iff_disjoint_image hη hv hC₀ hC₂
    (hskew.mono Set.subset_union_left) (hskew.mono Set.subset_union_right)).mp hskew
  rw [hfull] at hdisj
  exact eq_empty_of_disjoint_univ_image 0 (by rwa [fermatFamily_zero]) hdisj.symm

/-- If `C₁ ⊆ fermatFamily1 d η`, `C₂ ⊆ fermatFamily2 d η (-1)`, and `C₁ ∪ C₂` is skew, then the
cardinalities of their `psiMap d` images sum to at most `d`. -/
theorem card_image_psiMap_add_le {d : ℕ} [NeZero d] {η : ℂ} (hη : IsPrimitiveRoot η d)
    {C₁ C₂ : Set (Set (ℙ ℂ (Fin 4 → ℂ)))} (hC₁ : C₁ ⊆ fermatFamily1 d η)
    (hC₂ : C₂ ⊆ fermatFamily2 d η (-1)) (hskew : IsSkewFamily (C₁ ∪ C₂)) :
    ((linePairs 1 d η (-1) C₁).image (psiMap d)).card +
      ((linePairs 2 d η (-1) C₂).image (psiMap d)).card ≤ d := by
  have hdisj := (isSkewFamily_union_fermatFamily1_fermatFamily2_neg_one_iff hη hC₁ hC₂
    (hskew.mono Set.subset_union_left) (hskew.mono Set.subset_union_right)).mp hskew
  rw [← Finset.card_union_of_disjoint hdisj]
  exact (Finset.card_le_univ _).trans_eq (Finset.card_fin d)

/-- If `C₁ ⊆ fermatFamily1 d η`, `C₂ ⊆ fermatFamily2 d η (-1)`, `C₁ ∪ C₂` is skew, and `psiMap d`
maps `linePairs 1 d η (-1) C₁` onto `Fin d`, then `C₂ = ∅`. -/
theorem eq_empty_of_isSkewFamily_union_of_image_psiMap_one_eq_univ {d : ℕ} [NeZero d] {η : ℂ}
    (hη : IsPrimitiveRoot η d) {C₁ C₂ : Set (Set (ℙ ℂ (Fin 4 → ℂ)))}
    (hC₁ : C₁ ⊆ fermatFamily1 d η) (hC₂ : C₂ ⊆ fermatFamily2 d η (-1))
    (hskew : IsSkewFamily (C₁ ∪ C₂))
    (hfull : (linePairs 1 d η (-1) C₁).image (psiMap d) = Finset.univ) : C₂ = ∅ := by
  have hdisj := (isSkewFamily_union_fermatFamily1_fermatFamily2_neg_one_iff hη hC₁ hC₂
    (hskew.mono Set.subset_union_left) (hskew.mono Set.subset_union_right)).mp hskew
  rw [hfull] at hdisj; exact eq_empty_of_disjoint_univ_image 2 (by rwa [fermatFamily_two]) hdisj

/-- If `C₁ ⊆ fermatFamily1 d η`, `C₂ ⊆ fermatFamily2 d η (-1)`, `C₁ ∪ C₂` is skew, and `psiMap d`
maps `linePairs 2 d η (-1) C₂` onto `Fin d`, then `C₁ = ∅`. -/
theorem eq_empty_of_isSkewFamily_union_of_image_psiMap_two_eq_univ {d : ℕ} [NeZero d] {η : ℂ}
    (hη : IsPrimitiveRoot η d) {C₁ C₂ : Set (Set (ℙ ℂ (Fin 4 → ℂ)))}
    (hC₁ : C₁ ⊆ fermatFamily1 d η) (hC₂ : C₂ ⊆ fermatFamily2 d η (-1))
    (hskew : IsSkewFamily (C₁ ∪ C₂))
    (hfull : (linePairs 2 d η (-1) C₂).image (psiMap d) = Finset.univ) : C₁ = ∅ := by
  have hdisj := (isSkewFamily_union_fermatFamily1_fermatFamily2_neg_one_iff hη hC₁ hC₂
    (hskew.mono Set.subset_union_left) (hskew.mono Set.subset_union_right)).mp hskew
  rw [hfull] at hdisj
  exact eq_empty_of_disjoint_univ_image 1 (by rwa [fermatFamily_one]) hdisj.symm

end FullImageObstructions

/-! ### Part 6: Quintic benchmark (`d = 5`) and the repaired `13`-line skew family -/

section QuinticExample

/-- Printed first-family line set `{L^0_{0,4}, L^0_{2,0}, L^0_{3,1}, L^0_{4,3}}` on `F_5`. -/
noncomputable def exampled5PrintedC0 (η : ℂ) : Set (Set (ℙ ℂ (Fin 4 → ℂ))) :=
  {fermatLine0 η 0 4, fermatLine0 η 2 0, fermatLine0 η 3 1, fermatLine0 η 4 3}
/-- Definitional unfolding of `exampled5PrintedC0`. -/
theorem exampled5PrintedC0_def (η : ℂ) : exampled5PrintedC0 η =
    {fermatLine0 η 0 4, fermatLine0 η 2 0, fermatLine0 η 3 1, fermatLine0 η 4 3} := by rfl
@[simp, grind =] theorem mem_exampled5PrintedC0_iff {η : ℂ} {ℓ : Set (ℙ ℂ (Fin 4 → ℂ))} :
    ℓ ∈ exampled5PrintedC0 η ↔ ℓ = fermatLine0 η 0 4 ∨ ℓ = fermatLine0 η 2 0 ∨
      ℓ = fermatLine0 η 3 1 ∨ ℓ = fermatLine0 η 4 3 := by rfl

/-- Transposed first-family line set `{L^0_{4,0}, L^0_{0,2}, L^0_{1,3}, L^0_{3,4}}` on `F_5`. -/
noncomputable def exampled5RepairedC0 (η : ℂ) : Set (Set (ℙ ℂ (Fin 4 → ℂ))) :=
  {fermatLine0 η 4 0, fermatLine0 η 0 2, fermatLine0 η 1 3, fermatLine0 η 3 4}
/-- Definitional unfolding of `exampled5RepairedC0`. -/
theorem exampled5RepairedC0_def (η : ℂ) : exampled5RepairedC0 η =
    {fermatLine0 η 4 0, fermatLine0 η 0 2, fermatLine0 η 1 3, fermatLine0 η 3 4} := by rfl
@[simp, grind =] theorem mem_exampled5RepairedC0_iff {η : ℂ} {ℓ : Set (ℙ ℂ (Fin 4 → ℂ))} :
    ℓ ∈ exampled5RepairedC0 η ↔ ℓ = fermatLine0 η 4 0 ∨ ℓ = fermatLine0 η 0 2 ∨
      ℓ = fermatLine0 η 1 3 ∨ ℓ = fermatLine0 η 3 4 := by rfl

/-- Second-family line set `{L^1_{0,1}, L^1_{0,4}, L^1_{2,0}, L^1_{2,3}}` on `F_5`. -/
noncomputable def exampled5C1 (η : ℂ) : Set (Set (ℙ ℂ (Fin 4 → ℂ))) :=
  {fermatLine1 η 0 1, fermatLine1 η 0 4, fermatLine1 η 2 0, fermatLine1 η 2 3}
/-- Definitional unfolding of `exampled5C1`. -/
theorem exampled5C1_def (η : ℂ) : exampled5C1 η =
    {fermatLine1 η 0 1, fermatLine1 η 0 4, fermatLine1 η 2 0, fermatLine1 η 2 3} := by rfl
@[simp, grind =] theorem mem_exampled5C1_iff {η : ℂ} {ℓ : Set (ℙ ℂ (Fin 4 → ℂ))} :
    ℓ ∈ exampled5C1 η ↔ ℓ = fermatLine1 η 0 1 ∨ ℓ = fermatLine1 η 0 4 ∨
      ℓ = fermatLine1 η 2 0 ∨ ℓ = fermatLine1 η 2 3 := by rfl

/-- Third-family line set `{L^2_{0,0}, L^2_{1,2}, L^2_{3,1}, L^2_{3,3}, L^2_{3,4}}` (`v = -1`)
on `F_5`. -/
noncomputable def exampled5C2 (η : ℂ) : Set (Set (ℙ ℂ (Fin 4 → ℂ))) :=
  {fermatLine2 η (-1) 0 0, fermatLine2 η (-1) 1 2, fermatLine2 η (-1) 3 1,
    fermatLine2 η (-1) 3 3, fermatLine2 η (-1) 3 4}
/-- Definitional unfolding of `exampled5C2`. -/
theorem exampled5C2_def (η : ℂ) : exampled5C2 η =
    {fermatLine2 η (-1) 0 0, fermatLine2 η (-1) 1 2, fermatLine2 η (-1) 3 1,
      fermatLine2 η (-1) 3 3, fermatLine2 η (-1) 3 4} := by rfl
@[simp, grind =] theorem mem_exampled5C2_iff {η : ℂ} {ℓ : Set (ℙ ℂ (Fin 4 → ℂ))} :
    ℓ ∈ exampled5C2 η ↔ ℓ = fermatLine2 η (-1) 0 0 ∨ ℓ = fermatLine2 η (-1) 1 2 ∨
      ℓ = fermatLine2 η (-1) 3 1 ∨ ℓ = fermatLine2 η (-1) 3 3 ∨
      ℓ = fermatLine2 η (-1) 3 4 := by rfl

/-- Union `exampled5PrintedC0 η ∪ exampled5C1 η ∪ exampled5C2 η` on `F_5`. -/
noncomputable def exampled5Printed (η : ℂ) : Set (Set (ℙ ℂ (Fin 4 → ℂ))) :=
  exampled5PrintedC0 η ∪ exampled5C1 η ∪ exampled5C2 η
/-- Definitional unfolding of `exampled5Printed`. -/
theorem exampled5Printed_def (η : ℂ) :
    exampled5Printed η = exampled5PrintedC0 η ∪ exampled5C1 η ∪ exampled5C2 η := by rfl
@[simp, grind =] theorem mem_exampled5Printed_iff {η : ℂ} {ℓ : Set (ℙ ℂ (Fin 4 → ℂ))} :
    ℓ ∈ exampled5Printed η ↔
      (ℓ ∈ exampled5PrintedC0 η ∨ ℓ ∈ exampled5C1 η) ∨ ℓ ∈ exampled5C2 η := by rfl

/-- Repaired `13`-line skew family `exampled5RepairedC0 η ∪ exampled5C1 η ∪ exampled5C2 η`
on `F_5`. -/
noncomputable def exampled5Repaired (η : ℂ) : Set (Set (ℙ ℂ (Fin 4 → ℂ))) :=
  exampled5RepairedC0 η ∪ exampled5C1 η ∪ exampled5C2 η
/-- Definitional unfolding of `exampled5Repaired`. -/
theorem exampled5Repaired_def (η : ℂ) :
    exampled5Repaired η = exampled5RepairedC0 η ∪ exampled5C1 η ∪ exampled5C2 η := by rfl
@[simp, grind =] theorem mem_exampled5Repaired_iff {η : ℂ} {ℓ : Set (ℙ ℂ (Fin 4 → ℂ))} :
    ℓ ∈ exampled5Repaired η ↔
      (ℓ ∈ exampled5RepairedC0 η ∨ ℓ ∈ exampled5C1 η) ∨ ℓ ∈ exampled5C2 η := by rfl

/-- For `IsPrimitiveRoot η 5`, `exampled5Printed η` is not skew (`L^0_{2,0}` meets `L^1_{2,0}`). -/
theorem not_isSkewFamily_exampled5Printed {η : ℂ} (hη : IsPrimitiveRoot η 5) :
    ¬ IsSkewFamily (exampled5Printed η) := by
  intro hskew
  have h0 : fermatLine0 η (2 : Fin 5) (0 : Fin 5) ∈ exampled5Printed η := by simp
  have h1 : fermatLine1 η (2 : Fin 5) (0 : Fin 5) ∈ exampled5Printed η := by simp
  have hne : fermatLine0 η (2 : Fin 5) (0 : Fin 5) ≠ fermatLine1 η (2 : Fin 5) (0 : Fin 5) :=
    fun h ↦ Set.disjoint_left.mp (disjoint_fermatFamily0_fermatFamily1 5 η)
      (mem_fermatFamily0_iff.mpr ⟨(2, 0), rfl⟩) (h ▸ mem_fermatFamily1_iff.mpr ⟨(2, 0), rfl⟩)
  have hdisj := (isSkewFamily_iff.mp hskew) h0 h1 hne
  rw [disjoint_fermatLine0_fermatLine1_iff hη, phiRevMinusMap_eq] at hdisj
  exact hdisj (by decide)

/-- Existential witness that `exampled5Printed η` is not skew for a primitive fifth root `η`. -/
theorem exists_not_isSkewFamily_exampled5Printed :
    ∃ η : ℂ, IsPrimitiveRoot η 5 ∧ ¬ IsSkewFamily (exampled5Printed η) := by
  obtain ⟨η, hη⟩ := exists_isPrimitiveRoot_complex (by decide : 1 ≤ 5)
  exact ⟨η, hη, not_isSkewFamily_exampled5Printed hη⟩

private lemma image_finset_subset_and_linePairs (s : Fin 3) {d : ℕ} {η v : ℂ}
    (hη : IsPrimitiveRoot η d) (hv : v ≠ 0) (S : Finset (Fin d × Fin d))
    {C : Set (Set (ℙ ℂ (Fin 4 → ℂ)))}
    (hC : C = (fun p : Fin d × Fin d ↦ fermatLine s η v p.1 p.2) '' (S : Set _)) :
    C ⊆ fermatFamily s d η v ∧ linePairs s d η v C = S := by
  subst hC; refine ⟨fun _ ⟨p, _, hp⟩ ↦ hp ▸ mem_fermatFamily_iff.mpr ⟨p, rfl⟩, ?_⟩
  ext p; simp only [mem_linePairs_iff, Set.mem_image, Finset.mem_coe,
    (fermatLine_injective s hη hv).eq_iff, exists_eq_right]

private def exampled5Pairs0 : Finset (Fin 5 × Fin 5) := {(4, 0), (0, 2), (1, 3), (3, 4)}
private def exampled5Pairs1 : Finset (Fin 5 × Fin 5) := {(0, 1), (0, 4), (2, 0), (2, 3)}
private def exampled5Pairs2 : Finset (Fin 5 × Fin 5) := {(0, 0), (1, 2), (3, 1), (3, 3), (3, 4)}

private lemma exampled5Repaired_parts {η : ℂ} (hη : IsPrimitiveRoot η 5) :
    (exampled5RepairedC0 η ⊆ fermatFamily 0 5 η (-1) ∧
      linePairs 0 5 η (-1) (exampled5RepairedC0 η) = exampled5Pairs0) ∧
    (exampled5C1 η ⊆ fermatFamily 1 5 η (-1) ∧
      linePairs 1 5 η (-1) (exampled5C1 η) = exampled5Pairs1) ∧
    (exampled5C2 η ⊆ fermatFamily 2 5 η (-1) ∧
      linePairs 2 5 η (-1) (exampled5C2 η) = exampled5Pairs2) := by
  have hv0 : (-1 : ℂ) ≠ 0 := by norm_num
  refine ⟨image_finset_subset_and_linePairs 0 hη hv0 exampled5Pairs0 ?_,
    image_finset_subset_and_linePairs 1 hη hv0 exampled5Pairs1 ?_,
    image_finset_subset_and_linePairs 2 hη hv0 exampled5Pairs2 ?_⟩
  · simp [exampled5RepairedC0_def, exampled5Pairs0]
  · simp [exampled5C1_def, exampled5Pairs1]
  · simp [exampled5C2_def, exampled5Pairs2]

/-- For `IsPrimitiveRoot η 5`, `exampled5Repaired η` is a skew subfamily of `fermatLines 5`. -/
theorem isSkewFamilyIn_exampled5Repaired {η : ℂ} (hη : IsPrimitiveRoot η 5) :
    IsSkewFamilyIn (fermatLines 5) (exampled5Repaired η) := by
  have hv : (-1 : ℂ) ^ 5 = -1 := by norm_num
  obtain ⟨⟨hsub0, hP0⟩, ⟨hsub1, hP1⟩, ⟨hsub2, hP2⟩⟩ := exampled5Repaired_parts hη
  have hsub0' : exampled5RepairedC0 η ⊆ fermatFamily0 5 η := by rwa [fermatFamily_zero] at hsub0
  have hsub1' : exampled5C1 η ⊆ fermatFamily1 5 η := by rwa [fermatFamily_one] at hsub1
  have hsub2' : exampled5C2 η ⊆ fermatFamily2 5 η (-1) := by rwa [fermatFamily_two] at hsub2
  have hsub : exampled5Repaired η ⊆ fermatLines 5 := by
    rw [exampled5Repaired_def, fermatLines_eq_union (by decide : 3 ≤ 5) hη hv]
    exact Set.union_subset_union (Set.union_subset_union hsub0' hsub1') hsub2'
  have hskew0 : IsSkewFamily (exampled5RepairedC0 η) := by
    rw [isSkewFamily_of_subset_fermatFamily0_iff_linePairs hη (-1) hsub0', hP0]; decide
  have hskew1 : IsSkewFamily (exampled5C1 η) := by
    rw [isSkewFamily_of_subset_fermatFamily_iff_linePairs (Or.inl rfl) hη hv hsub1, hP1,
      phiPlusMap_eq]; decide
  have hskew2 : IsSkewFamily (exampled5C2 η) := by
    rw [isSkewFamily_of_subset_fermatFamily_iff_linePairs (Or.inr rfl) hη hv hsub2, hP2,
      phiPlusMap_eq]; decide
  have hskew01 : IsSkewFamily (exampled5RepairedC0 η ∪ exampled5C1 η) := by
    rw [isSkewFamily_union_fermatFamily0_fermatFamily1_iff_disjoint_image hη (-1)
      hsub0' hsub1' hskew0 hskew1, hP0, hP1, phiRevMinusMap_eq]; decide
  have hskew02 : IsSkewFamily (exampled5RepairedC0 η ∪ exampled5C2 η) := by
    rw [isSkewFamily_union_fermatFamily0_fermatFamily2_iff_disjoint_image hη hv
      hsub0' hsub2' hskew0 hskew2, hP0, hP2, phiPlusMap_eq]; decide
  have hskew12 : IsSkewFamily (exampled5C1 η ∪ exampled5C2 η) := by
    rw [isSkewFamily_union_fermatFamily1_fermatFamily2_neg_one_iff hη hsub1' hsub2' hskew1 hskew2,
      hP1, hP2, psiMap_eq]; decide
  have hd02 := (disjoint_fermatFamily0_fermatFamily2 5 η (-1)).mono hsub0' hsub2'
  have hd12 := (disjoint_fermatFamily1_fermatFamily2 hη.pow_eq_one hv).mono hsub1' hsub2'
  rw [isSkewFamilyIn_iff]; refine ⟨hsub, ?_⟩
  rw [exampled5Repaired_def, ← isSkewFamily_iff,
    isSkewFamily_union_iff_of_disjoint (Disjoint.union_left hd02 hd12) hskew01 hskew2]
  rintro ℓ₁ (h0 | h1) ℓ₂ hℓ₂
  · exact ((isSkewFamily_union_iff_of_disjoint hd02 hskew0 hskew2).mp hskew02) ℓ₁ h0 ℓ₂ hℓ₂
  · exact ((isSkewFamily_union_iff_of_disjoint hd12 hskew1 hskew2).mp hskew12) ℓ₁ h1 ℓ₂ hℓ₂

/-- For `IsPrimitiveRoot η 5`, `(exampled5Repaired η).ncard = 13`. -/
theorem ncard_exampled5Repaired {η : ℂ} (hη : IsPrimitiveRoot η 5) :
    (exampled5Repaired η).ncard = 13 := by
  have hv : (-1 : ℂ) ^ 5 = -1 := by norm_num
  obtain ⟨⟨hsub0, hP0⟩, ⟨hsub1, hP1⟩, ⟨hsub2, hP2⟩⟩ := exampled5Repaired_parts hη
  have hsub0' : exampled5RepairedC0 η ⊆ fermatFamily0 5 η := by rwa [fermatFamily_zero] at hsub0
  have hsub1' : exampled5C1 η ⊆ fermatFamily1 5 η := by rwa [fermatFamily_one] at hsub1
  have hsub2' : exampled5C2 η ⊆ fermatFamily2 5 η (-1) := by rwa [fermatFamily_two] at hsub2
  have hc0 : (exampled5RepairedC0 η).ncard = 4 := by
    rw [← card_linePairs_eq_ncard_of_subset 0 hη hv hsub0, hP0]; decide
  have hc1 : (exampled5C1 η).ncard = 4 := by
    rw [← card_linePairs_eq_ncard_of_subset 1 hη hv hsub1, hP1]; decide
  have hc2 : (exampled5C2 η).ncard = 5 := by
    rw [← card_linePairs_eq_ncard_of_subset 2 hη hv hsub2, hP2]; decide
  have hd01 := (disjoint_fermatFamily0_fermatFamily1 5 η).mono hsub0' hsub1'
  have hd012 := Disjoint.union_left
    ((disjoint_fermatFamily0_fermatFamily2 5 η (-1)).mono hsub0' hsub2')
    ((disjoint_fermatFamily1_fermatFamily2 hη.pow_eq_one hv).mono hsub1' hsub2')
  have hfin0 := (finite_fermatFamily0 5 η).subset hsub0'
  have hfin1 := (finite_fermatFamily1 5 η).subset hsub1'
  have hfin2 := (finite_fermatFamily2 5 η (-1)).subset hsub2'
  rw [exampled5Repaired_def, Set.ncard_union_eq hd012 (hfin0.union hfin1) hfin2,
    Set.ncard_union_eq hd01 hfin0 hfin1, hc0, hc1, hc2]

/-- The quintic Fermat surface `fermatSurface 5` contains at least `13` pairwise disjoint lines. -/
theorem thirteen_le_fermatMaxSkew_five : 13 ≤ fermatMaxSkew 5 := by
  obtain ⟨η, hη⟩ := exists_isPrimitiveRoot_complex (by decide : 1 ≤ 5)
  rw [fermatMaxSkew_def, ← ncard_exampled5Repaired hη]
  exact le_maxSkewCard_of_isSkewFamilyIn (finite_fermatLines (by decide : 3 ≤ 5))
    (isSkewFamilyIn_exampled5Repaired hη)

end QuinticExample

/-! ### Part 7: Matrix row/column/diagonal incidence properties -/

section MatrixRemarks

/-- For `IsPrimitiveRoot η d` and `v ≠ 0`, any two lines `fermatLine s η v k₁ i` and
`fermatLine s η v k₂ i` sharing the same row index `i : Fin d` in family `s : Fin 3` intersect. -/
theorem nonempty_inter_fermatLine_same_snd {d : ℕ} {η v : ℂ} (hη : IsPrimitiveRoot η d)
    (hv : v ≠ 0) (s : Fin 3) (k₁ k₂ i : Fin d) :
    (fermatLine s η v k₁ i ∩ fermatLine s η v k₂ i).Nonempty := by
  fin_cases s <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, fermatLine_zero,
    fermatLine_one, fermatLine_two]
  · exact (nonempty_inter_fermatLine0_fermatLine0_iff hη k₁ i k₂ i).mpr (Or.inr rfl)
  · exact (nonempty_inter_fermatLine1_fermatLine1_iff hη k₁ i k₂ i).mpr (Or.inr rfl)
  · exact (nonempty_inter_fermatLine2_fermatLine2_iff hη hv k₁ i k₂ i).mpr (Or.inr rfl)

/-- For `[NeZero d]` and `IsPrimitiveRoot η d`, each diagonal `diagFamily0Minus d η r` meets each
column `fermatColumn 0 d η v k` (`k, r : Fin d`) in a single line. -/
theorem ncard_diagFamily0Minus_inter_fermatColumn {d : ℕ} [NeZero d] {η : ℂ}
    (hη : IsPrimitiveRoot η d) (v : ℂ) (r k : Fin d) :
    (diagFamily0Minus d η r ∩ fermatColumn 0 d η v k).ncard = 1 := by
  let i : Fin d := Function.surjInv (bijective_phiMinusMap_snd d k).2 r
  have hi : phiMinusMap d (k, i) = r := Function.surjInv_eq (bijective_phiMinusMap_snd d k).2 r
  suffices h : diagFamily0Minus d η r ∩ fermatColumn 0 d η v k = {fermatLine0 η k i} by
    rw [h, Set.ncard_singleton]
  ext ℓ; simp only [Set.mem_inter_iff, mem_diagFamily0Minus_iff, mem_fermatColumn_iff,
    fermatLine_zero, Set.mem_singleton_iff]
  refine ⟨?_, fun hℓ ↦ ⟨⟨(k, i), hi, hℓ⟩, ⟨i, hℓ⟩⟩⟩
  rintro ⟨⟨p, hp, rfl⟩, ⟨j, hj⟩⟩
  have hpkj : p = (k, j) := fermatLine0_injective hη hj
  subst hpkj; rw [(bijective_phiMinusMap_snd d k).1 (hp.trans hi.symm)]

/-- For `[NeZero d]` and `IsPrimitiveRoot η d`, each anti-diagonal `diagFamily0Plus d η r` meets
each column `fermatColumn 0 d η v k` (`k, r : Fin d`) in a single line. -/
theorem ncard_diagFamily0Plus_inter_fermatColumn {d : ℕ} [NeZero d] {η : ℂ}
    (hη : IsPrimitiveRoot η d) (v : ℂ) (r k : Fin d) :
    (diagFamily0Plus d η r ∩ fermatColumn 0 d η v k).ncard = 1 := by
  let i : Fin d := Function.surjInv (bijective_phiPlusMap_snd d k).2 r
  have hi : phiPlusMap d (k, i) = r := Function.surjInv_eq (bijective_phiPlusMap_snd d k).2 r
  suffices h : diagFamily0Plus d η r ∩ fermatColumn 0 d η v k = {fermatLine0 η k i} by
    rw [h, Set.ncard_singleton]
  ext ℓ; simp only [Set.mem_inter_iff, mem_diagFamily0Plus_iff, mem_fermatColumn_iff,
    fermatLine_zero, Set.mem_singleton_iff]
  refine ⟨?_, fun hℓ ↦ ⟨⟨(k, i), hi, hℓ⟩, ⟨i, hℓ⟩⟩⟩
  rintro ⟨⟨p, hp, rfl⟩, ⟨j, hj⟩⟩
  have hpkj : p = (k, j) := fermatLine0_injective hη hj
  subst hpkj; rw [(bijective_phiPlusMap_snd d k).1 (hp.trans hi.symm)]

private lemma eq_of_phiPlusMap_eq_and_phiMinusMap_eq_of_odd {d : ℕ} [NeZero d] (hd : Odd d)
    {p q : Fin d × Fin d} (hplus : phiPlusMap d p = phiPlusMap d q)
    (hminus : phiMinusMap d p = phiMinusMap d q) : p = q := by
  obtain ⟨r, hr⟩ := hd
  have hzero : ((2 * r + 1 : ℕ) : ZMod d) = 0 := by rw [← hr, ZMod.natCast_self]
  push_cast at hzero
  have hinv : (2 : ZMod d) * (-(r : ZMod d)) = 1 := by linear_combination -hzero
  have hpz : (p.2 : ZMod d) + (p.1 : ZMod d) = (q.2 : ZMod d) + (q.1 : ZMod d) := by
    simpa using congrArg (finEquivZMod d) hplus
  have hmz : (p.2 : ZMod d) - (p.1 : ZMod d) = (q.2 : ZMod d) - (q.1 : ZMod d) := by
    simpa using congrArg (finEquivZMod d) hminus
  have hp2 : finEquivZMod d p.2 = finEquivZMod d q.2 := by
    rw [finEquivZMod_apply, finEquivZMod_apply]
    linear_combination ((q.2 : ZMod d) - (p.2 : ZMod d)) * hinv - (r : ZMod d) * (hpz + hmz)
  have hp1 : finEquivZMod d p.1 = finEquivZMod d q.1 := by
    rw [finEquivZMod_apply, finEquivZMod_apply]
    linear_combination ((q.1 : ZMod d) - (p.1 : ZMod d)) * hinv - (r : ZMod d) * (hpz - hmz)
  exact Prod.ext ((finEquivZMod d).injective hp1) ((finEquivZMod d).injective hp2)

private lemma phiMinusMap_eq_iff_phiRevMinusMap_eq {d : ℕ} [NeZero d] {p q : Fin d × Fin d} :
    phiMinusMap d p = phiMinusMap d q ↔ phiRevMinusMap d p = phiRevMinusMap d q := by
  refine ⟨fun h ↦ (finEquivZMod d).injective ?_, fun h ↦ (finEquivZMod d).injective ?_⟩
  · have hz : (p.2 : ZMod d) - (p.1 : ZMod d) = (q.2 : ZMod d) - (q.1 : ZMod d) := by
      simpa using congrArg (finEquivZMod d) h
    rw [finEquivZMod_phiRevMinusMap, finEquivZMod_phiRevMinusMap]; linear_combination -hz
  · have hz : (p.1 : ZMod d) - (p.2 : ZMod d) = (q.1 : ZMod d) - (q.2 : ZMod d) := by
      simpa using congrArg (finEquivZMod d) h
    rw [finEquivZMod_phiMinusMap, finEquivZMod_phiMinusMap]; linear_combination -hz

private lemma pair_ne_of_disjoint_fermatLine {d : ℕ} {s : Fin 3} {η v : ℂ}
    {p q : Fin d × Fin d} (hdisj : Disjoint (fermatLine s η v p.1 p.2) (fermatLine s η v q.1 q.2)) :
    p ≠ q := by
  rintro rfl
  exact (isProjectiveLine_fermatLine s η v p.1 p.2).nonempty.ne_empty (disjoint_self.mp hdisj)

/-- For odd `d` (`[NeZero d]`), disjoint lines in family `s` on the same anti-diagonal lie on
distinct diagonals (`phiMinusMap d`). -/
theorem phiMinusMap_ne_of_disjoint_of_phiPlusMap_eq {d : ℕ} [NeZero d] (hd : Odd d) {s : Fin 3}
    {η v : ℂ} {p q : Fin d × Fin d}
    (hdisj : Disjoint (fermatLine s η v p.1 p.2) (fermatLine s η v q.1 q.2))
    (hplus : phiPlusMap d p = phiPlusMap d q) : phiMinusMap d p ≠ phiMinusMap d q :=
  fun hminus ↦ pair_ne_of_disjoint_fermatLine hdisj
    (eq_of_phiPlusMap_eq_and_phiMinusMap_eq_of_odd hd hplus hminus)

/-- Reversed-difference counterpart of `phiMinusMap_ne_of_disjoint_of_phiPlusMap_eq`. -/
theorem phiRevMinusMap_ne_of_disjoint_of_phiPlusMap_eq {d : ℕ} [NeZero d] (hd : Odd d) {s : Fin 3}
    {η v : ℂ} {p q : Fin d × Fin d}
    (hdisj : Disjoint (fermatLine s η v p.1 p.2) (fermatLine s η v q.1 q.2))
    (hplus : phiPlusMap d p = phiPlusMap d q) : phiRevMinusMap d p ≠ phiRevMinusMap d q :=
  fun hrev ↦ phiMinusMap_ne_of_disjoint_of_phiPlusMap_eq hd hdisj hplus
    (phiMinusMap_eq_iff_phiRevMinusMap_eq.mpr hrev)

/-- For odd `d` (`[NeZero d]`), disjoint lines in family `s` on the same diagonal lie on distinct
anti-diagonals (`phiPlusMap d`). -/
theorem phiPlusMap_ne_of_disjoint_of_phiMinusMap_eq {d : ℕ} [NeZero d] (hd : Odd d) {s : Fin 3}
    {η v : ℂ} {p q : Fin d × Fin d}
    (hdisj : Disjoint (fermatLine s η v p.1 p.2) (fermatLine s η v q.1 q.2))
    (hminus : phiMinusMap d p = phiMinusMap d q) : phiPlusMap d p ≠ phiPlusMap d q :=
  fun hplus ↦ phiMinusMap_ne_of_disjoint_of_phiPlusMap_eq hd hdisj hplus hminus

/-- Reversed-difference counterpart of `phiPlusMap_ne_of_disjoint_of_phiMinusMap_eq`. -/
theorem phiPlusMap_ne_of_disjoint_of_phiRevMinusMap_eq {d : ℕ} [NeZero d] (hd : Odd d) {s : Fin 3}
    {η v : ℂ} {p q : Fin d × Fin d}
    (hdisj : Disjoint (fermatLine s η v p.1 p.2) (fermatLine s η v q.1 q.2))
    (hrev : phiRevMinusMap d p = phiRevMinusMap d q) : phiPlusMap d p ≠ phiPlusMap d q :=
  fun hplus ↦ phiRevMinusMap_ne_of_disjoint_of_phiPlusMap_eq hd hdisj hplus hrev

end MatrixRemarks

end Papers.arxiv_2403_15666
