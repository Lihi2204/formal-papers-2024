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

import Mathlib.Combinatorics.Pigeonhole

/-!
# Maximal Skew-Line Cardinalities in Degrees Three and Five

Exact determination of the maximal number of pairwise disjoint (skew) projective lines
`fermatMaxSkew d` on the complex projective cubic (`d = 3`) and quintic (`d = 5`) Fermat surfaces
`F_3, F_5 ⊆ ℙ³(ℂ)`, establishing the two exceptional values `s(F_3) = 6` and `s(F_5) = 13` where
`s(F_d) < 3d`, following Section 3 of Sally Andria, Jacqueline Rojas, and Wállace Mangueira,
*Maximal number of Skew lines on Fermat Surfaces* (`arXiv:2403.15666v1`).

## Main declarations

- **Cubic Fermat surface (`d = 3`, `s(F_3) = 6`)**:
  `exists_inter_fermatFamily_eq_empty_of_ncard_eq_three`,
  `ncard_le_six_of_isSkewFamilyIn_fermatLines_three`, `fermatMaxSkew_three`.
- **Quintic Fermat surface (`d = 5`) index-image lower bounds**:
  `three_le_card_image_phiPlusMap_or_phiMinusMap_five`,
  `three_le_card_image_phiPlusMap_or_phiRevMinusMap_five`,
  `three_le_card_image_psiMap_of_card_image_fst_le_three_five`,
  `three_le_card_image_psiMap_of_indexed_five`,
  `three_le_card_image_fst_of_isSkewFamilyIn_five`,
  `three_le_card_image_fst_of_indexed_five`,
  `card_image_fst_exampled5Repaired_eq_three`.
- **Quintic Fermat surface (`d = 5`, `s(F_5) = 13`)**:
  `ncard_le_thirteen_of_isSkewFamilyIn_fermatLines_five`, `fermatMaxSkew_five`.

## Source correspondence

- Section 3.1 (`Showing that s(F_3) = 6`, `\label{Prop:d=3}` and unlabelled corollary):
  `exists_inter_fermatFamily_eq_empty_of_ncard_eq_three`,
  `ncard_le_six_of_isSkewFamilyIn_fermatLines_three`, `fermatMaxSkew_three`.
- Section 3.2 (`Showing that s(F_5) = 13`):
  - `\label{Lemma01d5}`: `three_le_card_image_phiPlusMap_or_phiMinusMap_five`,
    `three_le_card_image_phiPlusMap_or_phiRevMinusMap_five`.
  - `\label{lemma02d5}`: `three_le_card_image_psiMap_of_card_image_fst_le_three_five`,
    `three_le_card_image_psiMap_of_indexed_five`.
  - `\label{lemma03d5}`: `three_le_card_image_fst_of_isSkewFamilyIn_five`,
    `three_le_card_image_fst_of_indexed_five`, `card_image_fst_exampled5Repaired_eq_three`.
  - `\label{Teod=5}`: `ncard_le_thirteen_of_isSkewFamilyIn_fermatLines_five`,
    `fermatMaxSkew_five`.
-/

public section

open scoped LinearAlgebra.Projectivization

namespace Papers.arxiv_2403_15666

/-! ### Part 0: Internal gauge-invariance, partition, and modular-sum helpers -/

section Helpers

private lemma ne_zero_of_pow_eq_neg_one {d : ℕ} {v : ℂ} (hv : v ^ d = -1) : v ≠ 0 := by
  rintro rfl
  rcases eq_or_ne d 0 with rfl | hd <;> [norm_num at hv; (rw [zero_pow hd] at hv; norm_num at hv)]

private lemma fermatColumn_eq_neg_one_of_odd (s : Fin 3) {d : ℕ} (hd : Odd d) {η v : ℂ}
    (hη : IsPrimitiveRoot η d) (hv : v ^ d = -1) (k : ℕ) :
    fermatColumn s d η v k = fermatColumn s d η (-1) k := by
  fin_cases s <;>
    [(ext ℓ; simp); (ext ℓ; simp); exact fermatColumn_two_eq_neg_one_of_odd hd hη hv k]

private lemma fermatFamily_eq_neg_one_of_odd (s : Fin 3) {d : ℕ} (hd : Odd d) {η v : ℂ}
    (hη : IsPrimitiveRoot η d) (hv : v ^ d = -1) :
    fermatFamily s d η v = fermatFamily s d η (-1) := by
  fin_cases s <;> [simp; simp; simpa using fermatFamily2_eq_neg_one_of_odd hd hη hv]

private lemma image_fst_linePairs_eq_neg_one_of_odd (s : Fin 3) {d : ℕ} (hd : Odd d) {η v : ℂ}
    (hη : IsPrimitiveRoot η d) (hv : v ^ d = -1) (C : Set (Set (ℙ ℂ (Fin 4 → ℂ)))) :
    (linePairs s d η v C).image Prod.fst = (linePairs s d η (-1) C).image Prod.fst := by
  ext k
  have hmem (w : ℂ) : k ∈ (linePairs s d η w C).image Prod.fst ↔
      (C ∩ fermatColumn s d η w k).Nonempty := by
    simp only [Finset.mem_image, mem_linePairs_iff, Set.Nonempty, Set.mem_inter_iff,
      mem_fermatColumn_iff]
    exact ⟨fun ⟨p, hp, hk⟩ ↦ ⟨fermatLine s η w p.1 p.2, hp, p.2, by rw [hk]⟩,
      fun ⟨_, hℓC, i, hℓ⟩ ↦ ⟨(k, i), hℓ ▸ hℓC, rfl⟩⟩
  rw [hmem v, hmem (-1), fermatColumn_eq_neg_one_of_odd s hd hη hv k]

private lemma linePairs_eq_image_of_indexed (s : Fin 3) {d m : ℕ} {η v : ℂ}
    (hη : IsPrimitiveRoot η d) (hv : v ≠ 0) (a b : Fin m → Fin d) :
    linePairs s d η v {ℓ | ∃ j : Fin m, ℓ = fermatLine s η v (a j) (b j)} =
      Finset.univ.image (fun j : Fin m ↦ (a j, b j)) := by
  ext p
  simp only [mem_linePairs_iff, Set.mem_ofPred_eq, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨j, (fermatLine_injective s hη hv hj).symm⟩,
    fun ⟨j, hj⟩ ↦ ⟨j, by rw [← hj]⟩⟩

private lemma linePairs_zero_eq_image_of_indexed {d m : ℕ} {η : ℂ}
    (hη : IsPrimitiveRoot η d) (v : ℂ) (a b : Fin m → Fin d) :
    linePairs 0 d η v {ℓ | ∃ j : Fin m, ℓ = fermatLine0 η (a j) (b j)} =
      Finset.univ.image (fun j : Fin m ↦ (a j, b j)) := by
  ext p
  simp only [mem_linePairs_iff, fermatLine_zero, Set.mem_ofPred_eq, Finset.mem_image,
    Finset.mem_univ, true_and]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨j, (fermatLine0_injective hη hj).symm⟩,
    fun ⟨j, hj⟩ ↦ ⟨j, by rw [← hj]⟩⟩

private lemma card_image_phiRevMinusMap_eq_card_image_phiMinusMap {d : ℕ} [NeZero d]
    (P : Finset (Fin d × Fin d)) :
    (P.image (phiRevMinusMap d)).card = (P.image (phiMinusMap d)).card := by
  let negFin : Fin d ≃ Fin d :=
    (finEquivZMod d).trans ((Equiv.neg (ZMod d)).trans (finEquivZMod d).symm)
  have hcomp : phiRevMinusMap d = negFin ∘ phiMinusMap d := by
    ext p : 1
    apply (finEquivZMod d).injective
    change finEquivZMod d (phiRevMinusMap d p) =
      finEquivZMod d ((finEquivZMod d).symm (-finEquivZMod d (phiMinusMap d p)))
    rw [(finEquivZMod d).apply_symm_apply, finEquivZMod_phiRevMinusMap, finEquivZMod_phiMinusMap]
    ring
  rw [hcomp, ← Finset.image_image, Finset.card_image_of_injective _ negFin.injective]

private lemma ncard_eq_sum_inter_fermatFamily {d : ℕ} (hd : 3 ≤ d) {η v : ℂ}
    (hη : IsPrimitiveRoot η d) (hv : v ^ d = -1) {C : Set (Set (ℙ ℂ (Fin 4 → ℂ)))}
    (hC : C ⊆ fermatLines d) :
    C.ncard = (C ∩ fermatFamily0 d η).ncard + (C ∩ fermatFamily1 d η).ncard +
      (C ∩ fermatFamily2 d η v).ncard := by
  have hdecomp : C = (C ∩ fermatFamily0 d η ∪ C ∩ fermatFamily1 d η) ∪ C ∩ fermatFamily2 d η v := by
    conv_lhs => rw [← Set.inter_eq_self_of_subset_left hC, fermatLines_eq_union hd hη hv]
    simp only [Set.inter_union_distrib_left]
  have hd01 : Disjoint (C ∩ fermatFamily0 d η) (C ∩ fermatFamily1 d η) :=
    (disjoint_fermatFamily0_fermatFamily1 d η).mono Set.inter_subset_right Set.inter_subset_right
  have hd02 : Disjoint (C ∩ fermatFamily0 d η) (C ∩ fermatFamily2 d η v) :=
    (disjoint_fermatFamily0_fermatFamily2 d η v).mono Set.inter_subset_right Set.inter_subset_right
  have hd12 : Disjoint (C ∩ fermatFamily1 d η) (C ∩ fermatFamily2 d η v) :=
    (disjoint_fermatFamily1_fermatFamily2 hη.pow_eq_one hv).mono
      Set.inter_subset_right Set.inter_subset_right
  have hf0 : (C ∩ fermatFamily0 d η).Finite :=
    (finite_fermatFamily0 d η).subset Set.inter_subset_right
  have hf1 : (C ∩ fermatFamily1 d η).Finite :=
    (finite_fermatFamily1 d η).subset Set.inter_subset_right
  have hf2 : (C ∩ fermatFamily2 d η v).Finite :=
    (finite_fermatFamily2 d η v).subset Set.inter_subset_right
  conv_lhs => rw [hdecomp]
  rw [Set.ncard_union_eq (Disjoint.union_left hd02 hd12) (hf0.union hf1) hf2,
    Set.ncard_union_eq hd01 hf0 hf1]

private lemma ncard_inter_fermatFamily_le (s : Fin 3) {d : ℕ} {η v : ℂ}
    (hη : IsPrimitiveRoot η d) (hv : v ^ d = -1) {C : Set (Set (ℙ ℂ (Fin 4 → ℂ)))}
    (hC : IsSkewFamily C) : (C ∩ fermatFamily s d η v).ncard ≤ d := by
  have hskew : IsSkewFamilyIn (fermatFamily s d η v) (C ∩ fermatFamily s d η v) :=
    isSkewFamilyIn_iff.mpr ⟨Set.inter_subset_right,
      isSkewFamily_iff.mp (hC.mono Set.inter_subset_left)⟩
  exact (le_maxSkewCard_of_isSkewFamilyIn (finite_fermatFamily s d η v) hskew).trans_eq
    (maxSkewCard_fermatFamily s hη hv)

private lemma sum_finEquivZMod_eq_zero_of_bijective {d : ℕ} [NeZero d]
    (h0 : ∑ z : ZMod d, z = 0) {g : Fin d → Fin d} (hg : Function.Bijective g) :
    ∑ j : Fin d, finEquivZMod d (g j) = 0 := by
  let e : Fin d ≃ ZMod d := (Equiv.ofBijective g hg).trans (finEquivZMod d)
  exact (Equiv.sum_comp e id).trans h0

private lemma all_eq_or_bijective_of_sum_eq_zero_three {f : Fin 3 → ZMod 3}
    (hsum : ∑ j : Fin 3, f j = 0) :
    (∃ c : ZMod 3, ∀ j : Fin 3, f j = c) ∨ Function.Bijective f := by
  have hdec : ∀ g : Fin 3 → ZMod 3, ∑ j : Fin 3, g j = 0 →
      (∃ c : ZMod 3, ∀ j : Fin 3, g j = c) ∨ Function.Injective g := by decide
  exact (hdec f hsum).imp_right Finite.injective_iff_bijective.mp

private lemma exists_four_le_card_fiber_of_sum_eq_zero_of_card_image_le_two
    {f : Fin 5 → ZMod 5} (hsum : ∑ j : Fin 5, f j = 0)
    (hcard : (Finset.univ.image f).card ≤ 2) :
    ∃ u : ZMod 5, 4 ≤ (Finset.univ.filter fun j : Fin 5 ↦ f j = u).card := by
  let S := Finset.univ.image f
  have hS_le : S.card ≤ 2 := hcard
  have hpos : 1 ≤ S.card := Finset.Nonempty.card_pos (Finset.univ_nonempty.image f)
  rcases (show S.card = 1 ∨ S.card = 2 by omega) with h1 | h2
  · obtain ⟨u, hu⟩ := Finset.card_eq_one.mp h1
    refine ⟨u, ?_⟩
    have hall : Finset.univ.filter (fun j : Fin 5 ↦ f j = u) = Finset.univ :=
      Finset.filter_eq_self.mpr fun j _ ↦
        Finset.mem_singleton.mp (hu ▸ Finset.mem_image_of_mem f (Finset.mem_univ j))
    rw [hall, Finset.card_fin]; decide
  · obtain ⟨u, w, huw, hS⟩ := Finset.card_eq_two.mp h2
    let Fu := Finset.univ.filter fun j : Fin 5 ↦ f j = u
    let Fw := Finset.univ.filter fun j : Fin 5 ↦ f j = w
    have hdisj : Disjoint Fu Fw :=
      Finset.disjoint_filter.mpr fun _ _ hju hjw ↦ huw (hju.symm.trans hjw)
    have hunion : Fu ∪ Fw = Finset.univ := by
      ext j; simp only [Fu, Fw, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      have hj : f j ∈ S := Finset.mem_image_of_mem f (Finset.mem_univ j)
      simpa [hS] using hj
    have hc_sum : Fu.card + Fw.card = 5 := by
      have hc := congrArg Finset.card hunion
      rwa [Finset.card_union_of_disjoint hdisj, Finset.card_fin] at hc
    by_contra hnot; push Not at hnot
    have hlt_u : Fu.card < 4 := hnot u
    have hlt_w : Fw.card < 4 := hnot w
    have hsum_split : (Fu.card : ZMod 5) * u + (Fw.card : ZMod 5) * w = 0 := by
      rw [← hsum, ← hunion, Finset.sum_union hdisj]
      have hFu : ∑ j ∈ Fu, f j = (Fu.card : ZMod 5) * u :=
        (Finset.sum_congr rfl fun _ hj ↦ (Finset.mem_filter.mp hj).2).trans (by simp [Fu])
      have hFw : ∑ j ∈ Fw, f j = (Fw.card : ZMod 5) * w :=
        (Finset.sum_congr rfl fun _ hj ↦ (Finset.mem_filter.mp hj).2).trans (by simp [Fw])
      rw [hFu, hFw]
    have h6 : (6 : ZMod 5) = 1 := by decide
    have h4 : (4 : ZMod 5) = -1 := by decide
    rcases (show (Fu.card = 3 ∧ Fw.card = 2) ∨ (Fu.card = 2 ∧ Fw.card = 3) by omega) with hc | hc
    · rw [hc.1, hc.2] at hsum_split; push_cast at hsum_split
      exact huw (sub_eq_zero.mp (by linear_combination 2 * hsum_split - u * h6 - w * h4))
    · rw [hc.1, hc.2] at hsum_split; push_cast at hsum_split
      exact huw (sub_eq_zero.mp (by linear_combination 2 * hsum_split - w * h6 - u * h4)).symm

private lemma exists_four_le_card_fiber_fin_five {g : Fin 5 → Fin 5}
    (hsum : ∑ j : Fin 5, finEquivZMod 5 (g j) = 0)
    (hcard : (Finset.univ.image g).card ≤ 2) :
    ∃ k : Fin 5, 4 ≤ (Finset.univ.filter fun j : Fin 5 ↦ g j = k).card := by
  let f : Fin 5 → ZMod 5 := fun j ↦ finEquivZMod 5 (g j)
  have hfcard : (Finset.univ.image f).card ≤ 2 := by
    rw [show Finset.univ.image f = (Finset.univ.image g).image (finEquivZMod 5) by
      rw [Finset.image_image]; rfl, Finset.card_image_of_injective _ (finEquivZMod 5).injective]
    exact hcard
  obtain ⟨u, hu⟩ := exists_four_le_card_fiber_of_sum_eq_zero_of_card_image_le_two hsum hfcard
  refine ⟨(finEquivZMod 5).symm u, ?_⟩
  rwa [show (Finset.univ.filter fun j : Fin 5 ↦ g j = (finEquivZMod 5).symm u) =
      Finset.univ.filter fun j : Fin 5 ↦ f j = u by
    ext j; simp [f, (finEquivZMod 5).eq_symm_apply]]

end Helpers

/-! ### Part 1: Showing that `s(F_3) = 6` -/

section DegreeThree

private lemma image_univ_of_surjective {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    {f : α → β} (hf : Function.Surjective f) : Finset.univ.image f = Finset.univ := by
  ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]; exact hf y

/-- For any primitive cube root of unity `η`, any `v : ℂ` with `v ^ 3 = -1`, any skew family `C`
of lines on the cubic Fermat surface `fermatSurface 3`, and any family index `s : Fin 3`, if
`C ∩ fermatFamily s 3 η v` has cardinality `3`, then there exists `k : Fin 3` with `k ≠ s` such
that `C ∩ fermatFamily k 3 η v = ∅`. -/
theorem exists_inter_fermatFamily_eq_empty_of_ncard_eq_three {η v : ℂ}
    (hη : IsPrimitiveRoot η 3) (hv : v ^ 3 = -1) {C : Set (Set (ℙ ℂ (Fin 4 → ℂ)))}
    (hC : IsSkewFamilyIn (fermatLines 3) C) {s : Fin 3}
    (hs : (C ∩ fermatFamily s 3 η v).ncard = 3) :
    ∃ k : Fin 3, k ≠ s ∧ C ∩ fermatFamily k 3 η v = ∅ := by
  have hd_odd : Odd 3 := by decide
  have hv1 : (-1 : ℂ) ^ 3 = -1 := by norm_num
  have hsum3 : ∑ z : ZMod 3, z = 0 := by decide
  rw [fermatFamily_eq_neg_one_of_odd s hd_odd hη hv] at hs
  suffices hneg : ∃ k : Fin 3, k ≠ s ∧ C ∩ fermatFamily k 3 η (-1) = ∅ by
    obtain ⟨k, hks, hk⟩ := hneg
    exact ⟨k, hks, by rwa [fermatFamily_eq_neg_one_of_odd k hd_odd hη hv]⟩
  have hCskew : IsSkewFamily C := isSkewFamily_iff.mpr (isSkewFamilyIn_iff.mp hC).2
  let C₀ := C ∩ fermatFamily0 3 η
  let C₁ := C ∩ fermatFamily1 3 η
  let C₂ := C ∩ fermatFamily2 3 η (-1)
  have hsub0 : C₀ ⊆ fermatFamily0 3 η := Set.inter_subset_right
  have hsub1 : C₁ ⊆ fermatFamily1 3 η := Set.inter_subset_right
  have hsub2 : C₂ ⊆ fermatFamily2 3 η (-1) := Set.inter_subset_right
  have hskew01 : IsSkewFamily (C₀ ∪ C₁) :=
    hCskew.mono (Set.union_subset Set.inter_subset_left Set.inter_subset_left)
  have hskew02 : IsSkewFamily (C₀ ∪ C₂) :=
    hCskew.mono (Set.union_subset Set.inter_subset_left Set.inter_subset_left)
  have hskew12 : IsSkewFamily (C₁ ∪ C₂) :=
    hCskew.mono (Set.union_subset Set.inter_subset_left Set.inter_subset_left)
  rcases (show s = 0 ∨ (s = 1 ∨ s = 2) by fin_cases s <;> simp) with rfl | hs12
  · rw [fermatFamily_zero] at hs
    obtain ⟨m, a, σ, ha, hm, hC0_eq⟩ :=
      (isSkewFamily_of_subset_fermatFamily0_iff_exists_perm hη hsub0).mp
        (hCskew.mono Set.inter_subset_left)
    have hm3 : m = 3 := hm.symm.trans hs; subst hm3
    have ha_bij : Function.Bijective a := Finite.injective_iff_bijective.mp ha.injective
    have hσa_bij : Function.Bijective (fun j : Fin 3 ↦ σ (a j)) := σ.bijective.comp ha_bij
    have hP0 : linePairs 0 3 η (-1) C₀ = Finset.univ.image (fun j : Fin 3 ↦ (a j, σ (a j))) := by
      rw [hC0_eq]; exact linePairs_zero_eq_image_of_indexed hη (-1) a (fun j ↦ σ (a j))
    let gPlus : Fin 3 → Fin 3 := fun j ↦ phiPlusMap 3 (a j, σ (a j))
    have hsum_plus : ∑ j : Fin 3, finEquivZMod 3 (gPlus j) = 0 := by
      have hrewrite : (fun j : Fin 3 ↦ finEquivZMod 3 (gPlus j)) =
          fun j : Fin 3 ↦ finEquivZMod 3 (σ (a j)) + finEquivZMod 3 (a j) := by
        ext j; dsimp only [gPlus]; rw [finEquivZMod_phiPlusMap, finEquivZMod_apply,
          finEquivZMod_apply]
      rw [hrewrite, Finset.sum_add_distrib,
        sum_finEquivZMod_eq_zero_of_bijective hsum3 hσa_bij,
        sum_finEquivZMod_eq_zero_of_bijective hsum3 ha_bij, add_zero]
    rcases all_eq_or_bijective_of_sum_eq_zero_three hsum_plus with ⟨c, hc⟩ | hbij
    · refine ⟨1, by decide, ?_⟩
      rw [fermatFamily_one]
      apply eq_empty_of_isSkewFamily_union_of_image_phiRevMinusMap_eq_univ hη (-1) hsub0 hsub1
        hskew01
      rw [hP0, Finset.image_image]
      have hinj_rev : Function.Injective (fun j : Fin 3 ↦ phiRevMinusMap 3 (a j, σ (a j))) := by
        intro j₁ j₂ hrev; by_contra hne
        have hℓ₁ : fermatLine0 η (a j₁) (σ (a j₁)) ∈ C₀ := by rw [hC0_eq]; exact ⟨j₁, rfl⟩
        have hℓ₂ : fermatLine0 η (a j₂) (σ (a j₂)) ∈ C₀ := by rw [hC0_eq]; exact ⟨j₂, rfl⟩
        have hℓ_ne : fermatLine0 η (a j₁) (σ (a j₁)) ≠ fermatLine0 η (a j₂) (σ (a j₂)) :=
          fun h ↦ hne (ha.injective (Prod.mk.inj (fermatLine0_injective hη h)).1)
        have hdisj : Disjoint (fermatLine 0 η (-1) (a j₁) (σ (a j₁)))
            (fermatLine 0 η (-1) (a j₂) (σ (a j₂))) := by
          rw [fermatLine_zero, fermatLine_zero]
          exact (isSkewFamily_iff.mp (hCskew.mono Set.inter_subset_left)) hℓ₁ hℓ₂ hℓ_ne
        have hplus_eq : gPlus j₁ = gPlus j₂ :=
          (finEquivZMod 3).injective ((hc j₁).trans (hc j₂).symm)
        exact phiRevMinusMap_ne_of_disjoint_of_phiPlusMap_eq hd_odd hdisj hplus_eq hrev
      exact image_univ_of_surjective (Finite.injective_iff_bijective.mp hinj_rev).2
    · refine ⟨2, by decide, ?_⟩
      rw [fermatFamily_two]
      apply eq_empty_of_isSkewFamily_union_of_image_phiPlusMap_eq_univ hη hv1 hsub0 hsub2 hskew02
      rw [hP0, Finset.image_image]
      have hg_bij : Function.Bijective gPlus :=
        Finite.injective_iff_bijective.mp fun i j h ↦ hbij.1 (congrArg (finEquivZMod 3) h)
      exact image_univ_of_surjective hg_bij.2
  · let Cs := C ∩ fermatFamily s 3 η (-1)
    have hsubs : Cs ⊆ fermatFamily s 3 η (-1) := Set.inter_subset_right
    obtain ⟨m, a, b, hb, hphi_inj, hm, hCs_eq⟩ :=
      (isSkewFamily_of_subset_fermatFamily_iff_exists_strictMono hs12 hη hv1 hsubs).mp
        (hCskew.mono Set.inter_subset_left)
    have hm3 : m = 3 := hm.symm.trans hs; subst hm3
    have hb_bij : Function.Bijective b := Finite.injective_iff_bijective.mp hb.injective
    have hphi_bij : Function.Bijective (fun j : Fin 3 ↦ phiPlusMap 3 (a j, b j)) :=
      Finite.injective_iff_bijective.mp fun j₁ j₂ h ↦ hphi_inj trivial trivial h
    have hPs : linePairs s 3 η (-1) Cs = Finset.univ.image (fun j : Fin 3 ↦ (a j, b j)) := by
      rw [hCs_eq]; exact linePairs_eq_image_of_indexed s hη (by norm_num) a b
    have hsum_a : ∑ j : Fin 3, finEquivZMod 3 (a j) = 0 := by
      have hrewrite : (fun j : Fin 3 ↦ finEquivZMod 3 (a j)) =
          fun j : Fin 3 ↦ finEquivZMod 3 (phiPlusMap 3 (a j, b j)) - finEquivZMod 3 (b j) := by
        ext j; rw [finEquivZMod_phiPlusMap, finEquivZMod_apply, finEquivZMod_apply]; ring
      rw [hrewrite, Finset.sum_sub_distrib,
        sum_finEquivZMod_eq_zero_of_bijective hsum3 hphi_bij,
        sum_finEquivZMod_eq_zero_of_bijective hsum3 hb_bij, sub_zero]
    rcases all_eq_or_bijective_of_sum_eq_zero_three hsum_a with ⟨c, hc⟩ | hbij
    · let k₀ : Fin 3 := (finEquivZMod 3).symm c
      have ha_const (j : Fin 3) : a j = k₀ := ((finEquivZMod 3).eq_symm_apply).mpr (hc j)
      have hinj_psi : Function.Injective (fun j : Fin 3 ↦ psiMap 3 (a j, b j)) := by
        intro j₁ j₂ hpsi; dsimp only at hpsi; rw [ha_const j₁, ha_const j₂] at hpsi
        exact hb.injective ((bijective_psiMap_snd_of_odd hd_odd k₀).1 hpsi)
      have hfull_psi : (linePairs s 3 η (-1) Cs).image (psiMap 3) = Finset.univ := by
        rw [hPs, Finset.image_image]
        exact image_univ_of_surjective (Finite.injective_iff_bijective.mp hinj_psi).2
      rcases hs12 with rfl | rfl
      · refine ⟨2, by decide, ?_⟩
        rw [fermatFamily_two]; rw [show Cs = C₁ by simp [Cs, C₁]] at hfull_psi
        exact eq_empty_of_isSkewFamily_union_of_image_psiMap_one_eq_univ hη hsub1 hsub2 hskew12
          hfull_psi
      · refine ⟨1, by decide, ?_⟩
        rw [fermatFamily_one]; rw [show Cs = C₂ by simp [Cs, C₂]] at hfull_psi
        exact eq_empty_of_isSkewFamily_union_of_image_psiMap_two_eq_univ hη hsub1 hsub2 hskew12
          hfull_psi
    · have ha_bij : Function.Bijective a :=
        Finite.injective_iff_bijective.mp fun i j h ↦ hbij.1 (congrArg (finEquivZMod 3) h)
      have hfull_fst : (linePairs s 3 η (-1) Cs).image Prod.fst = Finset.univ := by
        rw [hPs, Finset.image_image]; exact image_univ_of_surjective ha_bij.2
      rcases hs12 with rfl | rfl
      · refine ⟨0, by decide, ?_⟩
        rw [fermatFamily_zero]; rw [show Cs = C₁ by simp [Cs, C₁]] at hfull_fst
        exact eq_empty_of_isSkewFamily_union_of_image_fst_one_eq_univ hη (-1) hsub0 hsub1 hskew01
          hfull_fst
      · refine ⟨0, by decide, ?_⟩
        rw [fermatFamily_zero]; rw [show Cs = C₂ by simp [Cs, C₂]] at hfull_fst
        exact eq_empty_of_isSkewFamily_union_of_image_fst_two_eq_univ hη hv1 hsub0 hsub2 hskew02
          hfull_fst

/-- Every skew family of projective lines on the cubic Fermat surface `fermatSurface 3` contains at
most `6` lines. -/
theorem ncard_le_six_of_isSkewFamilyIn_fermatLines_three
    {C : Set (Set (ℙ ℂ (Fin 4 → ℂ)))} (hC : IsSkewFamilyIn (fermatLines 3) C) :
    C.ncard ≤ 6 := by
  obtain ⟨η, hη⟩ := exists_isPrimitiveRoot_complex (d := 3) (by decide)
  have hv : (-1 : ℂ) ^ 3 = -1 := by norm_num
  obtain ⟨hsub, hpair⟩ := isSkewFamilyIn_iff.mp hC
  have hskew : IsSkewFamily C := isSkewFamily_iff.mpr hpair
  have hsum := ncard_eq_sum_inter_fermatFamily (by decide : 3 ≤ 3) hη hv hsub
  have hc0 : (C ∩ fermatFamily 0 3 η (-1)).ncard ≤ 3 := ncard_inter_fermatFamily_le 0 hη hv hskew
  have hc1 : (C ∩ fermatFamily 1 3 η (-1)).ncard ≤ 3 := ncard_inter_fermatFamily_le 1 hη hv hskew
  have hc2 : (C ∩ fermatFamily 2 3 η (-1)).ncard ≤ 3 := ncard_inter_fermatFamily_le 2 hη hv hskew
  rw [← fermatFamily_zero 3 η (-1), ← fermatFamily_one 3 η (-1),
    ← fermatFamily_two 3 η (-1)] at hsum
  by_contra hgt
  have hs_ex : ∃ s : Fin 3, (C ∩ fermatFamily s 3 η (-1)).ncard = 3 := by
    by_contra hall; push Not at hall
    have := hall 0; have := hall 1; have := hall 2; omega
  obtain ⟨s, hs⟩ := hs_ex
  obtain ⟨k, _, hk⟩ := exists_inter_fermatFamily_eq_empty_of_ncard_eq_three hη hv hC hs
  have hck0 : (C ∩ fermatFamily k 3 η (-1)).ncard = 0 := by rw [hk, Set.ncard_empty]
  fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hck0 <;> omega

/-- The maximal number of pairwise disjoint projective lines on the cubic Fermat surface
`fermatSurface 3` is `6`. -/
theorem fermatMaxSkew_three : fermatMaxSkew 3 = 6 := by
  have hle : fermatMaxSkew 3 ≤ 6 := by
    rw [fermatMaxSkew_def, maxSkewCard_le_iff_of_finite (finite_fermatLines (by decide : 3 ≤ 3))]
    exact fun _ hC ↦ ncard_le_six_of_isSkewFamilyIn_fermatLines_three hC
  have hge : 6 ≤ fermatMaxSkew 3 := two_mul_le_fermatMaxSkew (by decide : 3 ≤ 3)
  omega

end DegreeThree

/-! ### Part 2: Showing that `s(F_5) = 13` -/

section DegreeFive

/-- For any primitive fifth root of unity `η`, any `v : ℂ`, and any skew subfamily
`C ⊆ fermatFamily0 5 η` of cardinality `5`, at least one of the index images
`(linePairs 0 5 η v C).image (phiPlusMap 5)` or `(linePairs 0 5 η v C).image (phiMinusMap 5)` has
cardinality at least `3`. -/
theorem three_le_card_image_phiPlusMap_or_phiMinusMap_five {η : ℂ} (hη : IsPrimitiveRoot η 5)
    (v : ℂ) {C : Set (Set (ℙ ℂ (Fin 4 → ℂ)))} (hC : C ⊆ fermatFamily0 5 η)
    (hskew : IsSkewFamily C) (hcard : C.ncard = 5) :
    3 ≤ ((linePairs 0 5 η v C).image (phiPlusMap 5)).card ∨
      3 ≤ ((linePairs 0 5 η v C).image (phiMinusMap 5)).card := by
  by_cases hplus : 3 ≤ ((linePairs 0 5 η v C).image (phiPlusMap 5)).card
  · exact Or.inl hplus
  · right
    let P := linePairs 0 5 η v C
    have hP_eq : P = linePairs 0 5 η (-1) C := by ext p; simp [P]
    have hPcard : P.card = 5 := by
      rw [hP_eq, card_linePairs_eq_ncard_of_subset 0 hη (by norm_num : (-1 : ℂ) ^ 5 = -1)
        (by rwa [fermatFamily_zero])]; exact hcard
    let Img := P.image (phiPlusMap 5)
    have hmul : Img.card * 2 < P.card := by dsimp only [Img, P] at hPcard ⊢; omega
    obtain ⟨u, _, hfiber⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (fun p hp ↦ Finset.mem_image_of_mem (phiPlusMap 5) hp) hmul
    let F := P.filter fun p ↦ phiPlusMap 5 p = u
    have hF3 : 3 ≤ F.card := by change 2 < F.card at hfiber; omega
    have hinj : (F : Set (Fin 5 × Fin 5)).InjOn (phiMinusMap 5) := by
      intro p hp q hq hmin; rw [Finset.mem_coe] at hp hq
      obtain ⟨hpP, hpu⟩ := Finset.mem_filter.mp hp; obtain ⟨hqP, hqu⟩ := Finset.mem_filter.mp hq
      by_contra hpq
      have hℓp : fermatLine 0 η v p.1 p.2 ∈ C := mem_linePairs_iff.mp hpP
      have hℓq : fermatLine 0 η v q.1 q.2 ∈ C := mem_linePairs_iff.mp hqP
      have hne : fermatLine 0 η v p.1 p.2 ≠ fermatLine 0 η v q.1 q.2 := by
        rw [fermatLine_zero, fermatLine_zero]; exact fun h ↦ hpq (fermatLine0_injective hη h)
      exact phiMinusMap_ne_of_disjoint_of_phiPlusMap_eq (by decide : Odd 5)
        ((isSkewFamily_iff.mp hskew) hℓp hℓq hne) (hpu.trans hqu.symm) hmin
    exact hF3.trans <| (Finset.card_image_of_injOn hinj).symm.trans_le <|
      Finset.card_le_card (Finset.image_subset_image (Finset.filter_subset _ P))

/-- For any primitive fifth root of unity `η`, any `v : ℂ`, and any skew subfamily
`C ⊆ fermatFamily0 5 η` of cardinality `5`, at least one of the index images
`(linePairs 0 5 η v C).image (phiPlusMap 5)` or `(linePairs 0 5 η v C).image (phiRevMinusMap 5)` has
cardinality at least `3`. -/
theorem three_le_card_image_phiPlusMap_or_phiRevMinusMap_five {η : ℂ} (hη : IsPrimitiveRoot η 5)
    (v : ℂ) {C : Set (Set (ℙ ℂ (Fin 4 → ℂ)))} (hC : C ⊆ fermatFamily0 5 η)
    (hskew : IsSkewFamily C) (hcard : C.ncard = 5) :
    3 ≤ ((linePairs 0 5 η v C).image (phiPlusMap 5)).card ∨
      3 ≤ ((linePairs 0 5 η v C).image (phiRevMinusMap 5)).card := by
  rw [card_image_phiRevMinusMap_eq_card_image_phiMinusMap]
  exact three_le_card_image_phiPlusMap_or_phiMinusMap_five hη v hC hskew hcard

private lemma three_le_card_image_psiMap_of_bijective_five (a b : Fin 5 → Fin 5)
    (hb : Function.Bijective b)
    (hphi : Function.Bijective (fun j : Fin 5 ↦ phiPlusMap 5 (a j, b j)))
    (ha : (Finset.univ.image a).card ≤ 3) :
    3 ≤ (Finset.univ.image (fun j : Fin 5 ↦ psiMap 5 (a j, b j))).card := by
  have hsum5 : ∑ z : ZMod 5, z = 0 := by decide
  let g : Fin 5 → Fin 5 := fun j ↦ psiMap 5 (a j, b j)
  have hsum_g : ∑ j : Fin 5, finEquivZMod 5 (g j) = 0 := by
    have hrewrite : (fun j : Fin 5 ↦ finEquivZMod 5 (g j)) =
        fun j : Fin 5 ↦ finEquivZMod 5 (phiPlusMap 5 (a j, b j)) + finEquivZMod 5 (b j) := by
      ext j; dsimp only [g]; rw [finEquivZMod_psiMap, finEquivZMod_phiPlusMap, finEquivZMod_apply]
      ring
    rw [hrewrite, Finset.sum_add_distrib,
      sum_finEquivZMod_eq_zero_of_bijective hsum5 hphi,
      sum_finEquivZMod_eq_zero_of_bijective hsum5 hb, add_zero]
  by_contra hlt
  have hle2 : (Finset.univ.image g).card ≤ 2 := by dsimp only [g]; omega
  obtain ⟨u, hu⟩ := exists_four_le_card_fiber_fin_five hsum_g hle2
  let F := Finset.univ.filter fun j : Fin 5 ↦ g j = u
  have hinj_a : (F : Set (Fin 5)).InjOn a := by
    intro j₁ hj₁ j₂ hj₂ ha_eq
    rw [Finset.mem_coe, Finset.mem_filter] at hj₁ hj₂
    have hpsi_eq : psiMap 5 (a j₁, b j₁) = psiMap 5 (a j₁, b j₂) := by
      simpa [g, ha_eq] using hj₁.2.trans hj₂.2.symm
    exact hb.1 ((bijective_psiMap_snd_of_odd (by decide : Odd 5) (a j₁)).1 hpsi_eq)
  have h4 : 4 ≤ (Finset.univ.image a).card :=
    hu.trans <| (Finset.card_image_of_injOn hinj_a).symm.trans_le <|
      Finset.card_le_card (Finset.image_subset_image (Finset.subset_univ F))
  omega

/-- For `s = 1` or `s = 2`, a primitive fifth root of unity `η`, `v : ℂ` with `v ^ 5 = -1`, and a
skew subfamily `C ⊆ fermatFamily s 5 η v` of cardinality `5`, if at most `3` first indices occur in
`linePairs s 5 η v C`, then `(linePairs s 5 η v C).image (psiMap 5)` has cardinality at least
`3`. -/
theorem three_le_card_image_psiMap_of_card_image_fst_le_three_five {s : Fin 3}
    (hs : s = 1 ∨ s = 2) {η v : ℂ} (hη : IsPrimitiveRoot η 5) (hv : v ^ 5 = -1)
    {C : Set (Set (ℙ ℂ (Fin 4 → ℂ)))} (hC : C ⊆ fermatFamily s 5 η v)
    (hskew : IsSkewFamily C) (hcard : C.ncard = 5)
    (hfst : ((linePairs s 5 η v C).image Prod.fst).card ≤ 3) :
    3 ≤ ((linePairs s 5 η v C).image (psiMap 5)).card := by
  obtain ⟨m, a, b, hb, hphi, hm, hC_eq⟩ :=
    (isSkewFamily_of_subset_fermatFamily_iff_exists_strictMono hs hη hv hC).mp hskew
  have hm5 : m = 5 := hm.symm.trans hcard; subst hm5
  have hP : linePairs s 5 η v C = Finset.univ.image (fun j : Fin 5 ↦ (a j, b j)) := by
    rw [hC_eq]; exact linePairs_eq_image_of_indexed s hη (ne_zero_of_pow_eq_neg_one hv) a b
  have ha_card : (Finset.univ.image a).card ≤ 3 := by rwa [hP, Finset.image_image] at hfst
  rw [hP, Finset.image_image]
  exact three_le_card_image_psiMap_of_bijective_five a b
    (Finite.injective_iff_bijective.mp hb.injective)
    (Finite.injective_iff_bijective.mp fun j₁ j₂ h ↦ hphi trivial trivial h) ha_card

/-- For `s = 1` or `s = 2`, a primitive fifth root of unity `η`, `v : ℂ` with `v ^ 5 = -1`,
index maps `a, b : Fin 5 → Fin 5`, and a skew family `C = {fermatLine s η v (a j) (b j) | j}` of
cardinality `5`, if `(Finset.univ.image a).card ≤ 3`, then at least `3` distinct `psiMap 5` values
occur among `(a j, b j)`. -/
theorem three_le_card_image_psiMap_of_indexed_five {s : Fin 3} (hs : s = 1 ∨ s = 2)
    {η v : ℂ} (hη : IsPrimitiveRoot η 5) (hv : v ^ 5 = -1) (a b : Fin 5 → Fin 5)
    {C : Set (Set (ℙ ℂ (Fin 4 → ℂ)))}
    (hC : C = {ℓ | ∃ j : Fin 5, ℓ = fermatLine s η v (a j) (b j)})
    (hskew : IsSkewFamily C) (hcard : C.ncard = 5)
    (ha : (Finset.univ.image a).card ≤ 3) :
    3 ≤ (Finset.univ.image (fun j : Fin 5 ↦ psiMap 5 (a j, b j))).card := by
  have hsub : C ⊆ fermatFamily s 5 η v := by
    rw [hC]; rintro _ ⟨j, rfl⟩; exact mem_fermatFamily_iff.mpr ⟨(a j, b j), rfl⟩
  have hP : linePairs s 5 η v C = Finset.univ.image (fun j : Fin 5 ↦ (a j, b j)) := by
    rw [hC]; exact linePairs_eq_image_of_indexed s hη (ne_zero_of_pow_eq_neg_one hv) a b
  have hfst : ((linePairs s 5 η v C).image Prod.fst).card ≤ 3 := by rwa [hP, Finset.image_image]
  have h3 := three_le_card_image_psiMap_of_card_image_fst_le_three_five hs hη hv hsub hskew hcard
    hfst
  rwa [hP, Finset.image_image] at h3

private def phiFor5 (s : Fin 3) : Fin 5 × Fin 5 → Fin 5 :=
  if s = 1 then phiRevMinusMap 5 else phiPlusMap 5

private lemma card_image_phiFor5_add_card_image_fst_le {s : Fin 3} (hs : s = 1 ∨ s = 2) {η : ℂ}
    (hη : IsPrimitiveRoot η 5) {C : Set (Set (ℙ ℂ (Fin 4 → ℂ)))}
    (hC : IsSkewFamily C) :
    ((linePairs 0 5 η (-1) (C ∩ fermatFamily0 5 η)).image (phiFor5 s)).card +
      ((linePairs s 5 η (-1) (C ∩ fermatFamily s 5 η (-1))).image Prod.fst).card ≤ 5 := by
  have hv1 : (-1 : ℂ) ^ 5 = -1 := by norm_num
  let C₀ := C ∩ fermatFamily0 5 η
  have hsub0 : C₀ ⊆ fermatFamily0 5 η := Set.inter_subset_right
  have hskew0 : IsSkewFamily C₀ := hC.mono Set.inter_subset_left
  rcases hs with rfl | rfl
  · have hdisj := (isSkewFamily_union_fermatFamily0_fermatFamily1_iff_disjoint_image hη (-1)
      hsub0 Set.inter_subset_right hskew0 (hC.mono Set.inter_subset_left)).mp
      (hC.mono (Set.union_subset Set.inter_subset_left Set.inter_subset_left))
    simp only [phiFor5, ↓reduceIte, fermatFamily_one]
    rw [← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_univ _).trans_eq (Finset.card_fin 5)
  · have hdisj := (isSkewFamily_union_fermatFamily0_fermatFamily2_iff_disjoint_image hη hv1
      hsub0 Set.inter_subset_right hskew0 (hC.mono Set.inter_subset_left)).mp
      (hC.mono (Set.union_subset Set.inter_subset_left Set.inter_subset_left))
    simp only [phiFor5, show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte, fermatFamily_two]
    rw [← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_univ _).trans_eq (Finset.card_fin 5)

private lemma injOn_phiFor5_other_of_phiFor5_eq {s r : Fin 3}
    (hsr : (s = 1 ∧ r = 2) ∨ (s = 2 ∧ r = 1)) {η : ℂ} (hη : IsPrimitiveRoot η 5)
    {C : Set (Set (ℙ ℂ (Fin 4 → ℂ)))} (hC : IsSkewFamily C) (u : Fin 5) :
    (((linePairs 0 5 η (-1) (C ∩ fermatFamily0 5 η)).filter fun p ↦ phiFor5 s p = u) :
      Set (Fin 5 × Fin 5)).InjOn (phiFor5 r) := by
  intro p hp q hq hreq
  rw [Finset.mem_coe, Finset.mem_filter] at hp hq
  by_contra hpq
  have hℓp : fermatLine 0 η (-1) p.1 p.2 ∈ C ∩ fermatFamily0 5 η := mem_linePairs_iff.mp hp.1
  have hℓq : fermatLine 0 η (-1) q.1 q.2 ∈ C ∩ fermatFamily0 5 η := mem_linePairs_iff.mp hq.1
  have hne : fermatLine 0 η (-1) p.1 p.2 ≠ fermatLine 0 η (-1) q.1 q.2 := by
    rw [fermatLine_zero, fermatLine_zero]
    exact fun h ↦ hpq (fermatLine0_injective hη h)
  have hdisj := (isSkewFamily_iff.mp hC) hℓp.1 hℓq.1 hne
  have hseq : phiFor5 s p = phiFor5 s q := hp.2.trans hq.2.symm
  rcases hsr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact phiPlusMap_ne_of_disjoint_of_phiRevMinusMap_eq (by decide : Odd 5) hdisj hseq hreq
  · exact phiRevMinusMap_ne_of_disjoint_of_phiPlusMap_eq (by decide : Odd 5) hdisj hseq hreq

private lemma card_image_phiFor5_other_of_card_le_one {s r : Fin 3}
    (hsr : (s = 1 ∧ r = 2) ∨ (s = 2 ∧ r = 1)) {η : ℂ} (hη : IsPrimitiveRoot η 5)
    {C : Set (Set (ℙ ℂ (Fin 4 → ℂ)))} (hC : IsSkewFamily C)
    (h1 : ((linePairs 0 5 η (-1) (C ∩ fermatFamily0 5 η)).image (phiFor5 s)).card ≤ 1) :
    ((linePairs 0 5 η (-1) (C ∩ fermatFamily0 5 η)).image (phiFor5 r)).card =
      (C ∩ fermatFamily0 5 η).ncard := by
  have hv1 : (-1 : ℂ) ^ 5 = -1 := by norm_num
  let P₀ := linePairs 0 5 η (-1) (C ∩ fermatFamily0 5 η)
  have hP0_card : P₀.card = (C ∩ fermatFamily0 5 η).ncard :=
    card_linePairs_eq_ncard_of_subset 0 hη hv1
      (by rw [fermatFamily_zero]; exact Set.inter_subset_right)
  rcases P₀.eq_empty_or_nonempty with hemp | ⟨p₀, hp₀⟩
  · change (P₀.image (phiFor5 r)).card = _; rw [hemp, ← hP0_card, hemp]; simp
  · have hfilt : P₀.filter (fun p ↦ phiFor5 s p = phiFor5 s p₀) = P₀ := by
      rw [Finset.filter_eq_self]
      intro p hp
      exact Finset.card_le_one.mp h1 _ (Finset.mem_image_of_mem (phiFor5 s) hp)
        _ (Finset.mem_image_of_mem (phiFor5 s) hp₀)
    have hinj := injOn_phiFor5_other_of_phiFor5_eq hsr hη hC (phiFor5 s p₀)
    rw [hfilt] at hinj
    change (P₀.image (phiFor5 r)).card = _
    rw [Finset.card_image_of_injOn hinj, hP0_card]

private lemma card_image_psiMap_of_card_image_fst_le_one {s : Fin 3} (hs : s = 1 ∨ s = 2)
    {η : ℂ} (hη : IsPrimitiveRoot η 5) {C : Set (Set (ℙ ℂ (Fin 4 → ℂ)))} (hC : IsSkewFamily C)
    (h1 : ((linePairs s 5 η (-1) (C ∩ fermatFamily s 5 η (-1))).image Prod.fst).card ≤ 1) :
    ((linePairs s 5 η (-1) (C ∩ fermatFamily s 5 η (-1))).image (psiMap 5)).card =
      (C ∩ fermatFamily s 5 η (-1)).ncard := by
  have hv1 : (-1 : ℂ) ^ 5 = -1 := by norm_num
  let Ps := linePairs s 5 η (-1) (C ∩ fermatFamily s 5 η (-1))
  have hPs_card : Ps.card = (C ∩ fermatFamily s 5 η (-1)).ncard :=
    card_linePairs_eq_ncard_of_subset s hη hv1 Set.inter_subset_right
  have hsnd : (Ps : Set (Fin 5 × Fin 5)).InjOn Prod.snd :=
    ((isSkewFamily_of_subset_fermatFamily_iff_linePairs hs hη hv1 Set.inter_subset_right).mp
      (hC.mono Set.inter_subset_left)).1
  have hinj : (Ps : Set (Fin 5 × Fin 5)).InjOn (psiMap 5) := by
    intro p hp q hq hpsi
    have hk : p.1 = q.1 := Finset.card_le_one.mp h1
      _ (Finset.mem_image_of_mem Prod.fst hp) _ (Finset.mem_image_of_mem Prod.fst hq)
    have hpsi' : psiMap 5 (p.1, p.2) = psiMap 5 (p.1, q.2) := hpsi.trans (by rw [hk])
    have hi : p.2 = q.2 := (bijective_psiMap_snd_of_odd (by decide : Odd 5) p.1).1 hpsi'
    exact hsnd hp hq hi
  change (Ps.image (psiMap 5)).card = _
  rw [Finset.card_image_of_injOn hinj, hPs_card]

private lemma card_image_fst_of_card_image_psiMap_le_one {s : Fin 3}
    {η : ℂ} (hη : IsPrimitiveRoot η 5) (C : Set (Set (ℙ ℂ (Fin 4 → ℂ))))
    (h1 : ((linePairs s 5 η (-1) (C ∩ fermatFamily s 5 η (-1))).image (psiMap 5)).card ≤ 1) :
    ((linePairs s 5 η (-1) (C ∩ fermatFamily s 5 η (-1))).image Prod.fst).card =
      (C ∩ fermatFamily s 5 η (-1)).ncard := by
  have hv1 : (-1 : ℂ) ^ 5 = -1 := by norm_num
  let Ps := linePairs s 5 η (-1) (C ∩ fermatFamily s 5 η (-1))
  have hPs_card : Ps.card = (C ∩ fermatFamily s 5 η (-1)).ncard :=
    card_linePairs_eq_ncard_of_subset s hη hv1 Set.inter_subset_right
  have hinj : (Ps : Set (Fin 5 × Fin 5)).InjOn Prod.fst := by
    intro p hp q hq hk
    have hpsi : psiMap 5 p = psiMap 5 q := Finset.card_le_one.mp h1
      _ (Finset.mem_image_of_mem (psiMap 5) hp) _ (Finset.mem_image_of_mem (psiMap 5) hq)
    have hpsi' : psiMap 5 (p.1, p.2) = psiMap 5 (p.1, q.2) := hpsi.trans (by rw [hk])
    exact Prod.ext hk ((bijective_psiMap_snd_of_odd (by decide : Odd 5) p.1).1 hpsi')
  change (Ps.image Prod.fst).card = _
  rw [Finset.card_image_of_injOn hinj, hPs_card]

private lemma card_image_psiMap_add_le_five {s r : Fin 3}
    (hsr : (s = 1 ∧ r = 2) ∨ (s = 2 ∧ r = 1)) {η : ℂ} (hη : IsPrimitiveRoot η 5)
    {C : Set (Set (ℙ ℂ (Fin 4 → ℂ)))} (hC : IsSkewFamily C) :
    ((linePairs s 5 η (-1) (C ∩ fermatFamily s 5 η (-1))).image (psiMap 5)).card +
      ((linePairs r 5 η (-1) (C ∩ fermatFamily r 5 η (-1))).image (psiMap 5)).card ≤ 5 := by
  have h12 := card_image_psiMap_add_le hη
    (C₁ := C ∩ fermatFamily1 5 η) (C₂ := C ∩ fermatFamily2 5 η (-1))
    Set.inter_subset_right Set.inter_subset_right
    (hC.mono (Set.union_subset Set.inter_subset_left Set.inter_subset_left))
  rcases hsr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simpa using h12
  · rw [add_comm]; simpa using h12

private lemma card_image_fst_le_three_of_nine_le {s r : Fin 3}
    (hsr : (s = 1 ∧ r = 2) ∨ (s = 2 ∧ r = 1)) {η : ℂ} (hη : IsPrimitiveRoot η 5)
    {C : Set (Set (ℙ ℂ (Fin 4 → ℂ)))} (hC : IsSkewFamily C)
    (hs_pos : 1 ≤ (C ∩ fermatFamily s 5 η (-1)).ncard)
    (h9 : 9 ≤ (C ∩ fermatFamily0 5 η).ncard + (C ∩ fermatFamily r 5 η (-1)).ncard) :
    ((linePairs s 5 η (-1) (C ∩ fermatFamily s 5 η (-1))).image Prod.fst).card ≤ 3 := by
  have hv1 : (-1 : ℂ) ^ 5 = -1 := by norm_num
  have hs12 : s = 1 ∨ s = 2 := by rcases hsr with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
  have hr12 : r = 1 ∨ r = 2 := by rcases hsr with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]
  have hc0_le : (C ∩ fermatFamily0 5 η).ncard ≤ 5 := by
    rw [← fermatFamily_zero 5 η (-1)]; exact ncard_inter_fermatFamily_le 0 hη hv1 hC
  have hcr_le : (C ∩ fermatFamily r 5 η (-1)).ncard ≤ 5 := ncard_inter_fermatFamily_le r hη hv1 hC
  by_contra hgt
  have hfst_s : 4 ≤ ((linePairs s 5 η (-1) (C ∩ fermatFamily s 5 η (-1))).image Prod.fst).card :=
    by omega
  have hphi_s_le : ((linePairs 0 5 η (-1) (C ∩ fermatFamily0 5 η)).image (phiFor5 s)).card ≤ 1 := by
    have h := card_image_phiFor5_add_card_image_fst_le hs12 hη hC; omega
  have hphi_r : ((linePairs 0 5 η (-1) (C ∩ fermatFamily0 5 η)).image (phiFor5 r)).card =
      (C ∩ fermatFamily0 5 η).ncard :=
    card_image_phiFor5_other_of_card_le_one hsr hη hC hphi_s_le
  have hsum_r := card_image_phiFor5_add_card_image_fst_le hr12 hη hC
  have hfst_r_le :
      ((linePairs r 5 η (-1) (C ∩ fermatFamily r 5 η (-1))).image Prod.fst).card ≤ 1 := by omega
  have hpsi_r :
      ((linePairs r 5 η (-1) (C ∩ fermatFamily r 5 η (-1))).image (psiMap 5)).card =
        (C ∩ fermatFamily r 5 η (-1)).ncard :=
    card_image_psiMap_of_card_image_fst_le_one hr12 hη hC hfst_r_le
  have hPr_card : (linePairs r 5 η (-1) (C ∩ fermatFamily r 5 η (-1))).card =
      (C ∩ fermatFamily r 5 η (-1)).ncard :=
    card_linePairs_eq_ncard_of_subset r hη hv1 Set.inter_subset_right
  have hPs_card : (linePairs s 5 η (-1) (C ∩ fermatFamily s 5 η (-1))).card =
      (C ∩ fermatFamily s 5 η (-1)).ncard :=
    card_linePairs_eq_ncard_of_subset s hη hv1 Set.inter_subset_right
  rcases (show (C ∩ fermatFamily0 5 η).ncard = 5 ∨
      ((C ∩ fermatFamily0 5 η).ncard = 4 ∧ (C ∩ fermatFamily r 5 η (-1)).ncard = 5) by omega)
    with hc0_5 | ⟨_, hcr_5⟩
  · have hfst_r0 :
        ((linePairs r 5 η (-1) (C ∩ fermatFamily r 5 η (-1))).image Prod.fst).card = 0 := by omega
    rw [Finset.card_eq_zero, Finset.image_eq_empty, ← Finset.card_eq_zero, hPr_card] at hfst_r0
    omega
  · have hpsi_sum := card_image_psiMap_add_le_five hsr hη hC
    have hpsi_s0 :
        ((linePairs s 5 η (-1) (C ∩ fermatFamily s 5 η (-1))).image (psiMap 5)).card = 0 := by omega
    rw [Finset.card_eq_zero, Finset.image_eq_empty, ← Finset.card_eq_zero, hPs_card] at hpsi_s0
    omega

/-- For any primitive fifth root of unity `η`, any `v : ℂ` with `v ^ 5 = -1`, any skew family `C`
of lines on `fermatSurface 5` with `4 ≤ (C ∩ fermatFamily0 5 η).ncard`, and `{s, r} = {1, 2}`, if
`C ∩ fermatFamily s 5 η v` has cardinality `5` and `C ∩ fermatFamily r 5 η v` has cardinality `4`,
then at least `3` distinct first indices appear in
`linePairs s 5 η v (C ∩ fermatFamily s 5 η v)`. -/
theorem three_le_card_image_fst_of_isSkewFamilyIn_five {η v : ℂ} (hη : IsPrimitiveRoot η 5)
    (hv : v ^ 5 = -1) {C : Set (Set (ℙ ℂ (Fin 4 → ℂ)))} (hC : IsSkewFamilyIn (fermatLines 5) C)
    (h0 : 4 ≤ (C ∩ fermatFamily0 5 η).ncard) {s r : Fin 3}
    (hsr : (s = 1 ∧ r = 2) ∨ (s = 2 ∧ r = 1))
    (hs : (C ∩ fermatFamily s 5 η v).ncard = 5)
    (hr : (C ∩ fermatFamily r 5 η v).ncard = 4) :
    3 ≤ ((linePairs s 5 η v (C ∩ fermatFamily s 5 η v)).image Prod.fst).card := by
  have hd_odd : Odd 5 := by decide
  have hv1 : (-1 : ℂ) ^ 5 = -1 := by norm_num
  have hsum5 : ∑ z : ZMod 5, z = 0 := by decide
  rw [fermatFamily_eq_neg_one_of_odd s hd_odd hη hv] at hs ⊢
  rw [fermatFamily_eq_neg_one_of_odd r hd_odd hη hv] at hr
  rw [image_fst_linePairs_eq_neg_one_of_odd s hd_odd hη hv]
  have hskew : IsSkewFamily C := isSkewFamily_iff.mpr (isSkewFamilyIn_iff.mp hC).2
  have hs12 : s = 1 ∨ s = 2 := by rcases hsr with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
  have hr12 : r = 1 ∨ r = 2 := by rcases hsr with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]
  have hrs : (r = 1 ∧ s = 2) ∨ (r = 2 ∧ s = 1) := by
    rcases hsr with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [exact Or.inr ⟨h2, h1⟩; exact Or.inl ⟨h2, h1⟩]
  let Cs := C ∩ fermatFamily s 5 η (-1)
  obtain ⟨m, a, b, hb, hphi, hm, hCs_eq⟩ :=
    (isSkewFamily_of_subset_fermatFamily_iff_exists_strictMono hs12 hη hv1
      Set.inter_subset_right).mp (hskew.mono Set.inter_subset_left)
  have hm5 : m = 5 := hm.symm.trans hs; subst hm5
  have hb_bij : Function.Bijective b := Finite.injective_iff_bijective.mp hb.injective
  have hphi_bij : Function.Bijective (fun j : Fin 5 ↦ phiPlusMap 5 (a j, b j)) :=
    Finite.injective_iff_bijective.mp fun j₁ j₂ h ↦ hphi trivial trivial h
  have hPs : linePairs s 5 η (-1) Cs = Finset.univ.image (fun j : Fin 5 ↦ (a j, b j)) := by
    dsimp only [Cs]; rw [hCs_eq]; exact linePairs_eq_image_of_indexed s hη (by norm_num) a b
  have hsum_a : ∑ j : Fin 5, finEquivZMod 5 (a j) = 0 := by
    have hrewrite : (fun j : Fin 5 ↦ finEquivZMod 5 (a j)) =
        fun j : Fin 5 ↦ finEquivZMod 5 (phiPlusMap 5 (a j, b j)) - finEquivZMod 5 (b j) := by
      ext j; rw [finEquivZMod_phiPlusMap, finEquivZMod_apply, finEquivZMod_apply]; ring
    rw [hrewrite, Finset.sum_sub_distrib,
      sum_finEquivZMod_eq_zero_of_bijective hsum5 hphi_bij,
      sum_finEquivZMod_eq_zero_of_bijective hsum5 hb_bij, sub_zero]
  by_contra hlt
  have ha_le2 : (Finset.univ.image a).card ≤ 2 := by
    dsimp only [Cs] at hPs; rw [hPs, Finset.image_image] at hlt
    change ¬ 3 ≤ (Finset.univ.image a).card at hlt; omega
  obtain ⟨k, hk⟩ := exists_four_le_card_fiber_fin_five hsum_a ha_le2
  let F := Finset.univ.filter fun j : Fin 5 ↦ a j = k
  have hinj_psi_F : (F : Set (Fin 5)).InjOn (fun j : Fin 5 ↦ psiMap 5 (a j, b j)) := by
    intro j₁ hj₁ j₂ hj₂ hpsi
    rw [Finset.mem_coe, Finset.mem_filter] at hj₁ hj₂
    dsimp only at hpsi; rw [hj₁.2, hj₂.2] at hpsi
    exact hb.injective ((bijective_psiMap_snd_of_odd hd_odd k).1 hpsi)
  have hpsi_s_ge4 : 4 ≤ ((linePairs s 5 η (-1) Cs).image (psiMap 5)).card := by
    rw [hPs, Finset.image_image]
    exact hk.trans <| (Finset.card_image_of_injOn hinj_psi_F).symm.trans_le <|
      Finset.card_le_card (Finset.image_subset_image (Finset.subset_univ F))
  have hpsi_sum := card_image_psiMap_add_le_five hsr hη hskew
  have hpsi_r_le1 :
      ((linePairs r 5 η (-1) (C ∩ fermatFamily r 5 η (-1))).image (psiMap 5)).card ≤ 1 := by
    dsimp only [Cs] at hpsi_s_ge4; omega
  have hfst_r_eq4 :
      ((linePairs r 5 η (-1) (C ∩ fermatFamily r 5 η (-1))).image Prod.fst).card = 4 :=
    (card_image_fst_of_card_image_psiMap_le_one hη C hpsi_r_le1).trans hr
  have hphi_r_le1 :
      ((linePairs 0 5 η (-1) (C ∩ fermatFamily0 5 η)).image (phiFor5 r)).card ≤ 1 := by
    have h := card_image_phiFor5_add_card_image_fst_le hr12 hη hskew; omega
  have hphi_s_ge4 :
      4 ≤ ((linePairs 0 5 η (-1) (C ∩ fermatFamily0 5 η)).image (phiFor5 s)).card := by
    rw [card_image_phiFor5_other_of_card_le_one hrs hη hskew hphi_r_le1]; exact h0
  have hfst_s_le1 :
      ((linePairs s 5 η (-1) (C ∩ fermatFamily s 5 η (-1))).image Prod.fst).card ≤ 1 := by
    have h := card_image_phiFor5_add_card_image_fst_le hs12 hη hskew; omega
  have hpsi_s_eq5 :
      ((linePairs s 5 η (-1) (C ∩ fermatFamily s 5 η (-1))).image (psiMap 5)).card = 5 :=
    (card_image_psiMap_of_card_image_fst_le_one hs12 hη hskew hfst_s_le1).trans hs
  have hpsi_r_eq0 :
      ((linePairs r 5 η (-1) (C ∩ fermatFamily r 5 η (-1))).image (psiMap 5)).card = 0 := by omega
  have hPr_card : (linePairs r 5 η (-1) (C ∩ fermatFamily r 5 η (-1))).card = 4 :=
    (card_linePairs_eq_ncard_of_subset r hη hv1 Set.inter_subset_right).trans hr
  rw [Finset.card_eq_zero, Finset.image_eq_empty, ← Finset.card_eq_zero, hPr_card] at hpsi_r_eq0
  omega

/-- For any primitive fifth root of unity `η`, any `v : ℂ` with `v ^ 5 = -1`, any skew family `C`
of lines on `fermatSurface 5` with `4 ≤ (C ∩ fermatFamily0 5 η).ncard`, `{s, r} = {1, 2}`, and
index maps `a, b : Fin 5 → Fin 5` parametrizing `C ∩ fermatFamily s 5 η v`, if
`(C ∩ fermatFamily s 5 η v).ncard = 5` and `(C ∩ fermatFamily r 5 η v).ncard = 4`, then
`3 ≤ (Finset.univ.image a).card`. -/
theorem three_le_card_image_fst_of_indexed_five {η v : ℂ} (hη : IsPrimitiveRoot η 5)
    (hv : v ^ 5 = -1) {C : Set (Set (ℙ ℂ (Fin 4 → ℂ)))} (hC : IsSkewFamilyIn (fermatLines 5) C)
    (h0 : 4 ≤ (C ∩ fermatFamily0 5 η).ncard) {s r : Fin 3}
    (hsr : (s = 1 ∧ r = 2) ∨ (s = 2 ∧ r = 1)) (a b : Fin 5 → Fin 5)
    (hCs : C ∩ fermatFamily s 5 η v = {ℓ | ∃ j : Fin 5, ℓ = fermatLine s η v (a j) (b j)})
    (hs : (C ∩ fermatFamily s 5 η v).ncard = 5)
    (hr : (C ∩ fermatFamily r 5 η v).ncard = 4) :
    3 ≤ (Finset.univ.image a).card := by
  have h3 := three_le_card_image_fst_of_isSkewFamilyIn_five hη hv hC h0 hsr hs hr
  have hP : linePairs s 5 η v (C ∩ fermatFamily s 5 η v) =
      Finset.univ.image (fun j : Fin 5 ↦ (a j, b j)) := by
    rw [hCs]; exact linePairs_eq_image_of_indexed s hη (ne_zero_of_pow_eq_neg_one hv) a b
  rwa [hP, Finset.image_image] at h3

private lemma image_finset_subset_and_linePairs (s : Fin 3) {d : ℕ} {η v : ℂ}
    (hη : IsPrimitiveRoot η d) (hv : v ≠ 0) (S : Finset (Fin d × Fin d))
    {C : Set (Set (ℙ ℂ (Fin 4 → ℂ)))}
    (hC : C = (fun p : Fin d × Fin d ↦ fermatLine s η v p.1 p.2) '' (S : Set _)) :
    C ⊆ fermatFamily s d η v ∧ linePairs s d η v C = S := by
  subst hC; refine ⟨fun _ ⟨p, _, hp⟩ ↦ hp ▸ mem_fermatFamily_iff.mpr ⟨p, rfl⟩, ?_⟩
  ext p; simp only [mem_linePairs_iff, Set.mem_image, Finset.mem_coe,
    (fermatLine_injective s hη hv).eq_iff, exists_eq_right]

private lemma modRem_toNat_lt (d : ℕ) [NeZero d] (x : ℤ) : (x % (d : ℤ)).toNat < d :=
  modRem_def d x ▸ (modRem d x).isLt

private lemma psiMap_eq (d : ℕ) [NeZero d] :
    psiMap d = fun p ↦ ⟨(((p.1 : ℤ) + 2 * (p.2 : ℤ)) % (d : ℤ)).toNat, modRem_toNat_lt d _⟩ := by
  ext p; rw [psiMap_def, modRem_def]

/-- For any primitive fifth root of unity `η`, the `13`-line skew family `exampled5Repaired η` on
`fermatSurface 5` has `4`, `5`, and `4` lines in `fermatFamily0 5 η`, `fermatFamily 2 5 η (-1)`,
and `fermatFamily 1 5 η (-1)`, and attains cardinality `3` for both the `Prod.fst` image and the
`psiMap 5` image of `linePairs 2 5 η (-1) (exampled5Repaired η ∩ fermatFamily 2 5 η (-1))`. -/
theorem card_image_fst_exampled5Repaired_eq_three {η : ℂ} (hη : IsPrimitiveRoot η 5) :
    (exampled5Repaired η ∩ fermatFamily0 5 η).ncard = 4 ∧
      (exampled5Repaired η ∩ fermatFamily 2 5 η (-1)).ncard = 5 ∧
      (exampled5Repaired η ∩ fermatFamily 1 5 η (-1)).ncard = 4 ∧
      ((linePairs 2 5 η (-1) (exampled5Repaired η ∩ fermatFamily 2 5 η (-1))).image
        Prod.fst).card = 3 ∧
      ((linePairs 2 5 η (-1) (exampled5Repaired η ∩ fermatFamily 2 5 η (-1))).image
        (psiMap 5)).card = 3 := by
  have hv1 : (-1 : ℂ) ^ 5 = -1 := by norm_num
  have hv0 : (-1 : ℂ) ≠ 0 := by norm_num
  let P0 : Finset (Fin 5 × Fin 5) := {(4, 0), (0, 2), (1, 3), (3, 4)}
  let P1 : Finset (Fin 5 × Fin 5) := {(0, 1), (0, 4), (2, 0), (2, 3)}
  let P2 : Finset (Fin 5 × Fin 5) := {(0, 0), (1, 2), (3, 1), (3, 3), (3, 4)}
  obtain ⟨hsub0, hlp0⟩ := image_finset_subset_and_linePairs 0 hη hv0 P0
    (C := exampled5RepairedC0 η) (by simp [exampled5RepairedC0_def, P0])
  obtain ⟨hsub1, hlp1⟩ := image_finset_subset_and_linePairs 1 hη hv0 P1
    (C := exampled5C1 η) (by simp [exampled5C1_def, P1])
  obtain ⟨hsub2, hlp2⟩ := image_finset_subset_and_linePairs 2 hη hv0 P2
    (C := exampled5C2 η) (by simp [exampled5C2_def, P2])
  have hsub0' : exampled5RepairedC0 η ⊆ fermatFamily0 5 η := by rwa [fermatFamily_zero] at hsub0
  have hsub1' : exampled5C1 η ⊆ fermatFamily1 5 η := by rwa [fermatFamily_one] at hsub1
  have hsub2' : exampled5C2 η ⊆ fermatFamily2 5 η (-1) := by rwa [fermatFamily_two] at hsub2
  have hd01 := disjoint_fermatFamily0_fermatFamily1 5 η
  have hd02 := disjoint_fermatFamily0_fermatFamily2 5 η (-1)
  have hd12 := disjoint_fermatFamily1_fermatFamily2 hη.pow_eq_one hv1
  have hinter0 : exampled5Repaired η ∩ fermatFamily0 5 η = exampled5RepairedC0 η := by
    ext ℓ; simp only [Set.mem_inter_iff, mem_exampled5Repaired_iff]
    exact ⟨fun ⟨h, hF0⟩ ↦ h.elim (fun h01 ↦ h01.elim id
      fun h1 ↦ (Set.disjoint_left.mp hd01 hF0 (hsub1' h1)).elim)
      fun h2 ↦ (Set.disjoint_left.mp hd02 hF0 (hsub2' h2)).elim,
      fun h0 ↦ ⟨Or.inl (Or.inl h0), hsub0' h0⟩⟩
  have hinter1 : exampled5Repaired η ∩ fermatFamily 1 5 η (-1) = exampled5C1 η := by
    ext ℓ; simp only [Set.mem_inter_iff, mem_exampled5Repaired_iff, fermatFamily_one]
    exact ⟨fun ⟨h, hF1⟩ ↦ h.elim (fun h01 ↦ h01.elim
      (fun h0 ↦ (Set.disjoint_left.mp hd01 (hsub0' h0) hF1).elim) id)
      fun h2 ↦ (Set.disjoint_left.mp hd12 hF1 (hsub2' h2)).elim,
      fun h1 ↦ ⟨Or.inl (Or.inr h1), hsub1' h1⟩⟩
  have hinter2 : exampled5Repaired η ∩ fermatFamily 2 5 η (-1) = exampled5C2 η := by
    ext ℓ; simp only [Set.mem_inter_iff, mem_exampled5Repaired_iff, fermatFamily_two]
    exact ⟨fun ⟨h, hF2⟩ ↦ h.elim (fun h01 ↦ h01.elim
      (fun h0 ↦ (Set.disjoint_left.mp hd02 (hsub0' h0) hF2).elim)
      fun h1 ↦ (Set.disjoint_left.mp hd12 (hsub1' h1) hF2).elim) id,
      fun h2 ↦ ⟨Or.inr h2, hsub2' h2⟩⟩
  rw [hinter0, hinter1, hinter2,
    ← card_linePairs_eq_ncard_of_subset 0 hη hv1 hsub0,
    ← card_linePairs_eq_ncard_of_subset 2 hη hv1 hsub2,
    ← card_linePairs_eq_ncard_of_subset 1 hη hv1 hsub1, hlp0, hlp1, hlp2]
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  dsimp only [P2]; rw [psiMap_eq]; decide

private lemma false_of_case_b_five {s r : Fin 3} (hsr : (s = 1 ∧ r = 2) ∨ (s = 2 ∧ r = 1))
    {η : ℂ} (hη : IsPrimitiveRoot η 5) {C : Set (Set (ℙ ℂ (Fin 4 → ℂ)))}
    (hC : IsSkewFamilyIn (fermatLines 5) C)
    (hc0 : (C ∩ fermatFamily0 5 η).ncard = 5)
    (hcs : (C ∩ fermatFamily s 5 η (-1)).ncard = 5)
    (hcr : (C ∩ fermatFamily r 5 η (-1)).ncard = 4) : False := by
  have hv1 : (-1 : ℂ) ^ 5 = -1 := by norm_num
  have hsum5 : ∑ z : ZMod 5, z = 0 := by decide
  have hskew : IsSkewFamily C := isSkewFamily_iff.mpr (isSkewFamilyIn_iff.mp hC).2
  have hs12 : s = 1 ∨ s = 2 := by rcases hsr with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
  have hr12 : r = 1 ∨ r = 2 := by rcases hsr with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]
  have hfst_s_le3 :
      ((linePairs s 5 η (-1) (C ∩ fermatFamily s 5 η (-1))).image Prod.fst).card ≤ 3 :=
    card_image_fst_le_three_of_nine_le hsr hη hskew (by omega) (by omega)
  have hfst_s_ge3 :
      3 ≤ ((linePairs s 5 η (-1) (C ∩ fermatFamily s 5 η (-1))).image Prod.fst).card :=
    three_le_card_image_fst_of_isSkewFamilyIn_five hη hv1 hC (by omega) hsr hcs hcr
  have hphi_s_le2 :
      ((linePairs 0 5 η (-1) (C ∩ fermatFamily0 5 η)).image (phiFor5 s)).card ≤ 2 := by
    have h := card_image_phiFor5_add_card_image_fst_le hs12 hη hskew; omega
  let C₀ := C ∩ fermatFamily0 5 η
  obtain ⟨m, a, σ, ha, hm, hC0_eq⟩ :=
    (isSkewFamily_of_subset_fermatFamily0_iff_exists_perm hη
      (C := C₀) Set.inter_subset_right).mp (hskew.mono Set.inter_subset_left)
  have hm5 : m = 5 := hm.symm.trans hc0; subst hm5
  have ha_bij : Function.Bijective a := Finite.injective_iff_bijective.mp ha.injective
  have hσa_bij : Function.Bijective (fun j : Fin 5 ↦ σ (a j)) := σ.bijective.comp ha_bij
  have hP0 : linePairs 0 5 η (-1) C₀ = Finset.univ.image (fun j : Fin 5 ↦ (a j, σ (a j))) := by
    rw [hC0_eq]; exact linePairs_zero_eq_image_of_indexed hη (-1) a (fun j ↦ σ (a j))
  let g : Fin 5 → Fin 5 := fun j ↦ phiFor5 s (a j, σ (a j))
  have hsum_g : ∑ j : Fin 5, finEquivZMod 5 (g j) = 0 := by
    rcases hs12 with rfl | rfl
    · have hrewrite : (fun j : Fin 5 ↦ finEquivZMod 5 (g j)) =
          fun j : Fin 5 ↦ finEquivZMod 5 (a j) - finEquivZMod 5 (σ (a j)) := by
        ext j; change finEquivZMod 5 (phiRevMinusMap 5 (a j, σ (a j))) = _
        rw [finEquivZMod_phiRevMinusMap, finEquivZMod_apply, finEquivZMod_apply]
      rw [hrewrite, Finset.sum_sub_distrib,
        sum_finEquivZMod_eq_zero_of_bijective hsum5 ha_bij,
        sum_finEquivZMod_eq_zero_of_bijective hsum5 hσa_bij, sub_zero]
    · have hrewrite : (fun j : Fin 5 ↦ finEquivZMod 5 (g j)) =
          fun j : Fin 5 ↦ finEquivZMod 5 (σ (a j)) + finEquivZMod 5 (a j) := by
        ext j; change finEquivZMod 5 (phiPlusMap 5 (a j, σ (a j))) = _
        rw [finEquivZMod_phiPlusMap, finEquivZMod_apply, finEquivZMod_apply]
      rw [hrewrite, Finset.sum_add_distrib,
        sum_finEquivZMod_eq_zero_of_bijective hsum5 hσa_bij,
        sum_finEquivZMod_eq_zero_of_bijective hsum5 ha_bij, add_zero]
  have hg_le2 : (Finset.univ.image g).card ≤ 2 := by
    change ((linePairs 0 5 η (-1) C₀).image (phiFor5 s)).card ≤ 2 at hphi_s_le2
    rwa [hP0, Finset.image_image] at hphi_s_le2
  obtain ⟨u, hu⟩ := exists_four_le_card_fiber_fin_five hsum_g hg_le2
  let Fpairs := (linePairs 0 5 η (-1) C₀).filter fun p ↦ phiFor5 s p = u
  have hFpairs_ge4 : 4 ≤ Fpairs.card := by
    let Fj := Finset.univ.filter fun j : Fin 5 ↦ g j = u
    have hinj_pair : Function.Injective (fun j : Fin 5 ↦ (a j, σ (a j))) :=
      fun j₁ j₂ h ↦ ha.injective (Prod.mk.inj h).1
    have hsub_F : Fj.image (fun j : Fin 5 ↦ (a j, σ (a j))) ⊆ Fpairs := by
      intro p hp; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp
      rw [Finset.mem_filter] at hj ⊢
      exact ⟨hP0 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j), hj.2⟩
    calc
      4 ≤ Fj.card := hu
      _ = (Fj.image (fun j : Fin 5 ↦ (a j, σ (a j)))).card :=
        (Finset.card_image_of_injective _ hinj_pair).symm
      _ ≤ Fpairs.card := Finset.card_le_card hsub_F
  have hinj_r := injOn_phiFor5_other_of_phiFor5_eq hsr hη hskew u
  have hphi_r_ge4 :
      4 ≤ ((linePairs 0 5 η (-1) (C ∩ fermatFamily0 5 η)).image (phiFor5 r)).card :=
    hFpairs_ge4.trans <| (Finset.card_image_of_injOn hinj_r).symm.trans_le <|
      Finset.card_le_card (Finset.image_subset_image (Finset.filter_subset _ _))
  have hfst_r_le1 :
      ((linePairs r 5 η (-1) (C ∩ fermatFamily r 5 η (-1))).image Prod.fst).card ≤ 1 := by
    have h := card_image_phiFor5_add_card_image_fst_le hr12 hη hskew; omega
  have hpsi_r_eq4 :
      ((linePairs r 5 η (-1) (C ∩ fermatFamily r 5 η (-1))).image (psiMap 5)).card = 4 :=
    (card_image_psiMap_of_card_image_fst_le_one hr12 hη hskew hfst_r_le1).trans hcr
  have hpsi_sum := card_image_psiMap_add_le_five hsr hη hskew
  have hpsi_s_ge3 :
      3 ≤ ((linePairs s 5 η (-1) (C ∩ fermatFamily s 5 η (-1))).image (psiMap 5)).card :=
    three_le_card_image_psiMap_of_card_image_fst_le_three_five hs12 hη hv1
      Set.inter_subset_right (hskew.mono Set.inter_subset_left) hcs hfst_s_le3
  omega

/-- Every skew family of projective lines on the quintic Fermat surface `fermatSurface 5` contains
at most `13` lines. -/
theorem ncard_le_thirteen_of_isSkewFamilyIn_fermatLines_five
    {C : Set (Set (ℙ ℂ (Fin 4 → ℂ)))} (hC : IsSkewFamilyIn (fermatLines 5) C) :
    C.ncard ≤ 13 := by
  obtain ⟨η, hη⟩ := exists_isPrimitiveRoot_complex (d := 5) (by decide)
  have hv1 : (-1 : ℂ) ^ 5 = -1 := by norm_num
  obtain ⟨hsub, hpair⟩ := isSkewFamilyIn_iff.mp hC
  have hskew : IsSkewFamily C := isSkewFamily_iff.mpr hpair
  have hsum := ncard_eq_sum_inter_fermatFamily (by decide : 3 ≤ 5) hη hv1 hsub
  have hc0 : (C ∩ fermatFamily 0 5 η (-1)).ncard ≤ 5 := ncard_inter_fermatFamily_le 0 hη hv1 hskew
  have hc1 : (C ∩ fermatFamily 1 5 η (-1)).ncard ≤ 5 := ncard_inter_fermatFamily_le 1 hη hv1 hskew
  have hc2 : (C ∩ fermatFamily 2 5 η (-1)).ncard ≤ 5 := ncard_inter_fermatFamily_le 2 hη hv1 hskew
  rw [fermatFamily_zero] at hc0
  rw [← fermatFamily_one 5 η (-1), ← fermatFamily_two 5 η (-1)] at hsum
  by_contra hgt
  rcases (show (4 ≤ (C ∩ fermatFamily0 5 η).ncard ∧
      (C ∩ fermatFamily 1 5 η (-1)).ncard = 5 ∧ (C ∩ fermatFamily 2 5 η (-1)).ncard = 5) ∨
      ((C ∩ fermatFamily0 5 η).ncard = 5 ∧ (C ∩ fermatFamily 1 5 η (-1)).ncard = 5 ∧
        (C ∩ fermatFamily 2 5 η (-1)).ncard = 4) ∨
      ((C ∩ fermatFamily0 5 η).ncard = 5 ∧ (C ∩ fermatFamily 2 5 η (-1)).ncard = 5 ∧
        (C ∩ fermatFamily 1 5 η (-1)).ncard = 4) by omega)
    with ⟨hc0_ge4, hc1_5, hc2_5⟩ | ⟨hc0_5, hc1_5, hc2_4⟩ | ⟨hc0_5, hc2_5, hc1_4⟩
  · have hfst1 :
        ((linePairs 1 5 η (-1) (C ∩ fermatFamily 1 5 η (-1))).image Prod.fst).card ≤ 3 :=
      card_image_fst_le_three_of_nine_le (Or.inl ⟨rfl, rfl⟩) hη hskew (by omega) (by omega)
    have hfst2 :
        ((linePairs 2 5 η (-1) (C ∩ fermatFamily 2 5 η (-1))).image Prod.fst).card ≤ 3 :=
      card_image_fst_le_three_of_nine_le (Or.inr ⟨rfl, rfl⟩) hη hskew (by omega) (by omega)
    have hpsi1 := three_le_card_image_psiMap_of_card_image_fst_le_three_five (Or.inl rfl) hη hv1
      Set.inter_subset_right (hskew.mono Set.inter_subset_left) hc1_5 hfst1
    have hpsi2 := three_le_card_image_psiMap_of_card_image_fst_le_three_five (Or.inr rfl) hη hv1
      Set.inter_subset_right (hskew.mono Set.inter_subset_left) hc2_5 hfst2
    have hpsi_sum := card_image_psiMap_add_le_five (Or.inl ⟨rfl, rfl⟩) hη hskew
    omega
  · exact false_of_case_b_five (Or.inl ⟨rfl, rfl⟩) hη hC hc0_5 hc1_5 hc2_4
  · exact false_of_case_b_five (Or.inr ⟨rfl, rfl⟩) hη hC hc0_5 hc2_5 hc1_4

/-- The maximal number of pairwise disjoint projective lines on the quintic Fermat surface
`fermatSurface 5` is `13`. -/
theorem fermatMaxSkew_five : fermatMaxSkew 5 = 13 := by
  have hle : fermatMaxSkew 5 ≤ 13 := by
    rw [fermatMaxSkew_def, maxSkewCard_le_iff_of_finite (finite_fermatLines (by decide : 3 ≤ 5))]
    exact fun _ hC ↦ ncard_le_thirteen_of_isSkewFamilyIn_fermatLines_five hC
  have hge : 13 ≤ fermatMaxSkew 5 := thirteen_le_fermatMaxSkew_five
  omega

end DegreeFive

end Papers.arxiv_2403_15666
