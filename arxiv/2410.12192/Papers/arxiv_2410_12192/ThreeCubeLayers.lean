module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Zheng, "Rainbow Combinatorial Lines
   in Hypercubes", arXiv:2410.12192, https://arxiv.org/abs/2410.12192. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_12192.ThreeCubeValues

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases

/-!
# Layer Structure and Minimality of Rainbow-Free 10-Colorings of `[3]^3`

This module formalizes Lemmas 4.1 and 4.2 of Section 4 of Michael Zheng's preprint
*"Rainbow Combinatorial Lines in Hypercubes"* (`arXiv:2410.12192`): every rainbow-free
10-coloring of `[3]^3` has 3 exclusive colors per layer and a unique globally shared color
along any coordinate, and is minimal with that shared color dominant (occurring 18 times).

## Main declarations

- `Papers.arxiv_2410_12192.lemma_4_1_layer_structure`: Lemma 4.1 (4 colors and 3 exclusive
  colors per layer, unique common color across all 3 layers).
- `Papers.arxiv_2410_12192.lemma_4_2_minimal_coloring`: Lemma 4.2 (minimality, dominant color
  occurring 18 times, and minimal 4-coloring restrictions on all coordinate layers).

## Source correspondence

Corresponds to `Anti_Hales_Jewett_Hypercubes.tex`
(`arXiv:2410.12192`):
- Lemma 4.1 (`Anti_Hales_Jewett_Hypercubes.tex:146-154`): `lemma_4_1_layer_structure`.
- Lemma 4.2 (`Anti_Hales_Jewett_Hypercubes.tex:156-162`): `lemma_4_2_minimal_coloring`.

## Formalization Notes

None in this module (`Anti_Hales_Jewett_Hypercubes.tex:146-162`).
-/

public section

namespace Papers.arxiv_2410_12192

open Combinatorics

private lemma fin3_third {a b : Fin 3} (hab : a ≠ b) : ∃ c : Fin 3, c ≠ a ∧ c ≠ b := by
  fin_cases a <;> fin_cases b <;> decide

private lemma layerExclColors_empty_of_other_disjoint {κ : Type*} [DecidableEq κ]
    {C : (Fin 3 → Fin 3) → κ} (hCrf : IsRainbowFree C) (t : Fin 3) {i j₁ j₂ : Fin 3}
    (hj₁ : j₁ ≠ i) (hj₂ : j₂ ≠ i) (hj₁₂ : j₁ ≠ j₂)
    (hdisj : Disjoint (layerColors C t j₁) (layerColors C t j₂)) :
    layerExclColors C t i = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro c hc
  obtain ⟨v, hv⟩ := mem_layerColors_iff.mp (layerExclColors_subset_layerColors C t i hc)
  have heq := eq_otherLayers_of_mem_layerExclColors hCrf hj₁ hj₂ hj₁₂ (hv.symm ▸ hc)
  exact (Finset.disjoint_left.mp hdisj) (layerSlice_mem_layerColors C t j₁ v)
    (heq ▸ layerSlice_mem_layerColors C t j₂ v)

private lemma empty_layer_disjoint_contradiction {κ : Type*} [DecidableEq κ]
    {C : (Fin 3 → Fin 3) → κ} (hCimg : (Finset.univ.image C).card = 10)
    (hCrf : IsRainbowFree C) (t : Fin 3) {i j₁ j₂ : Fin 3}
    (hj₁ : j₁ ≠ i) (hj₂ : j₂ ≠ i) (hj₁₂ : j₁ ≠ j₂)
    (hAi_le : ∀ x : Fin 3, (layerColors C t x).card ≤ 4)
    (hdisj : Disjoint (layerColors C t j₁) (layerColors C t j₂)) : False := by
  have hexEmpty := layerExclColors_empty_of_other_disjoint hCrf t hj₁ hj₂ hj₁₂ hdisj
  have hsub : layerColors C t i ⊆ layerColors C t j₁ ∪ layerColors C t j₂ := by
    intro c hc
    by_contra hnot
    rw [Finset.mem_union, not_or] at hnot
    have hcExcl : c ∈ layerExclColors C t i := by
      rw [mem_layerExclColors_iff]
      refine ⟨hc, fun k hk ↦ ?_⟩
      have hcase : k = j₁ ∨ k = j₂ := by omega
      rcases hcase with rfl | rfl
      · exact hnot.1
      · exact hnot.2
    rw [hexEmpty] at hcExcl
    exact Finset.notMem_empty c hcExcl
  have hunion : Finset.univ.image C = layerColors C t j₁ ∪ layerColors C t j₂ := by
    rw [← layerColors_biUnion_eq_image C t]
    ext c
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨x, hx⟩
      have hcase : x = i ∨ x = j₁ ∨ x = j₂ := by omega
      rcases hcase with rfl | rfl | rfl
      · exact Finset.mem_union.mp (hsub hx)
      · exact Or.inl hx
      · exact Or.inr hx
    · rintro (hc | hc)
      · exact ⟨j₁, hc⟩
      · exact ⟨j₂, hc⟩
  have hle8 : (Finset.univ.image C).card ≤ 8 := by
    rw [hunion]
    calc (layerColors C t j₁ ∪ layerColors C t j₂).card
        ≤ (layerColors C t j₁).card + (layerColors C t j₂).card := Finset.card_union_le _ _
      _ ≤ 4 + 4 := Nat.add_le_add (hAi_le j₁) (hAi_le j₂)
      _ = 8 := rfl
  omega

private lemma pair_inter_eq_singleton {κ : Type*} [DecidableEq κ] {X Y Z : Finset κ} {c : κ}
    (hs : (X ∩ Y) \ Z = ∅) (hcX : c ∈ X) (hcY : c ∈ Y)
    (huniq : ∀ c' : κ, c' ∈ X → c' ∈ Y → c' ∈ Z → c' = c) : X ∩ Y = {c} := by
  ext x
  simp only [Finset.mem_singleton]
  constructor
  · intro hx
    have hxZ : x ∈ Z := by
      by_contra hnot
      exact (Finset.eq_empty_iff_forall_notMem.mp hs x) (Finset.mem_sdiff.mpr ⟨hx, hnot⟩)
    exact huniq x (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hx).2 hxZ
  · rintro rfl; exact Finset.mem_inter.mpr ⟨hcX, hcY⟩

/-- Lemma 4.1: For any rainbow-free 10-coloring `C` of `[3]^3` and any coordinate partition
`t : Fin 3`, each layer uses 4 colors total with 3 exclusive colors, and all three layers share a
unique common color. -/
theorem lemma_4_1_layer_structure {κ : Type*} [DecidableEq κ] {C : (Fin 3 → Fin 3) → κ}
    (hCimg : (Finset.univ.image C).card = 10) (hCrf : IsRainbowFree C) (t : Fin 3) :
    (∀ i : Fin 3, (layerExclColors C t i).card = 3) ∧
      (∀ i : Fin 3, (layerColors C t i).card = 4) ∧
      ∃ c : κ, (∀ i : Fin 3, c ∈ layerColors C t i) ∧
        (∀ c' : κ, (∀ i : Fin 3, c' ∈ layerColors C t i) → c' = c) ∧
        (∀ i j : Fin 3, i ≠ j → layerColors C t i ∩ layerColors C t j = {c}) := by
  let A : Fin 3 → Finset κ := fun i ↦ layerColors C t i
  have hAi_le : ∀ i : Fin 3, (A i).card ≤ 4 := by
    intro i
    have hlt : (A i).card < antiHalesJewett 3 2 := layerColors_card_lt_antiHalesJewett hCrf t i
    rw [three_two_exact] at hlt
    omega
  have hunion : A 0 ∪ A 1 ∪ A 2 = Finset.univ.image C := by
    rw [← layerColors_biUnion_eq_image C t]
    ext c
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ((hc | hc) | hc)
      · exact ⟨0, hc⟩
      · exact ⟨1, hc⟩
      · exact ⟨2, hc⟩
    · rintro ⟨i, hi⟩
      fin_cases i
      · exact Or.inl (Or.inl hi)
      · exact Or.inl (Or.inr hi)
      · exact Or.inr hi
  have hdecomp := card_union_three_pairwise_decomp (A 0) (A 1) (A 2)
  rw [hunion, hCimg] at hdecomp
  have hsum_le12 : (A 0).card + (A 1).card + (A 2).card ≤ 12 := by
    have := hAi_le 0; have := hAi_le 1; have := hAi_le 2; omega
  have ht3_pos : 1 ≤ (A 0 ∩ A 1 ∩ A 2).card := by
    by_contra ht0
    have ht_zero : (A 0 ∩ A 1 ∩ A 2).card = 0 := by omega
    have hp01 : ((A 0 ∩ A 1) \ A 2).card = (A 0 ∩ A 1).card := by
      have h := Finset.card_sdiff_add_card_inter (A 0 ∩ A 1) (A 2)
      rw [ht_zero] at h; omega
    have hp02 : ((A 0 ∩ A 2) \ A 1).card = (A 0 ∩ A 2).card := by
      have h := Finset.card_sdiff_add_card_inter (A 0 ∩ A 2) (A 1)
      rw [Finset.inter_right_comm, ht_zero] at h; omega
    have hp12 : ((A 1 ∩ A 2) \ A 0).card = (A 1 ∩ A 2).card := by
      have h := Finset.card_sdiff_add_card_inter (A 1 ∩ A 2) (A 0)
      rw [Finset.inter_comm (A 1 ∩ A 2) (A 0), ← Finset.inter_assoc, ht_zero] at h; omega
    have hple2 : (A 0 ∩ A 1).card + (A 0 ∩ A 2).card + (A 1 ∩ A 2).card ≤ 2 := by omega
    by_cases h01 : (A 0 ∩ A 1).card = 0
    · exact empty_layer_disjoint_contradiction hCimg hCrf t (i := 2) (j₁ := 0) (j₂ := 1)
        (by decide) (by decide) (by decide) hAi_le
        (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp h01))
    · by_cases h02 : (A 0 ∩ A 2).card = 0
      · exact empty_layer_disjoint_contradiction hCimg hCrf t (i := 1) (j₁ := 0) (j₂ := 2)
          (by decide) (by decide) (by decide) hAi_le
          (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp h02))
      · have h12 : (A 1 ∩ A 2).card = 0 := by omega
        exact empty_layer_disjoint_contradiction hCimg hCrf t (i := 0) (j₁ := 1) (j₂ := 2)
          (by decide) (by decide) (by decide) hAi_le
          (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp h12))
  have ht3_eq : (A 0 ∩ A 1 ∩ A 2).card = 1 := by omega
  have hp01 : ((A 0 ∩ A 1) \ A 2).card = 0 := by omega
  have hp02 : ((A 0 ∩ A 2) \ A 1).card = 0 := by omega
  have hp12 : ((A 1 ∩ A 2) \ A 0).card = 0 := by omega
  have hAcard4 : ∀ i : Fin 3, (A i).card = 4 := by
    have h0 := hAi_le 0; have h1 := hAi_le 1; have h2 := hAi_le 2
    have ha0 : (A 0).card = 4 := by omega
    have ha1 : (A 1).card = 4 := by omega
    have ha2 : (A 2).card = 4 := by omega
    intro i
    rcases i with ⟨_ | _ | _ | _, _⟩
    · exact ha0
    · exact ha1
    · exact ha2
    · omega
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp ht3_eq
  have hcmem : ∀ i : Fin 3, c ∈ A i := by
    have hc_in : c ∈ A 0 ∩ A 1 ∩ A 2 := hc ▸ Finset.mem_singleton_self c
    simp only [Finset.mem_inter] at hc_in
    intro i
    fin_cases i
    · exact hc_in.1.1
    · exact hc_in.1.2
    · exact hc_in.2
  have hc_uniq : ∀ c' : κ, (∀ i : Fin 3, c' ∈ A i) → c' = c := by
    intro c' hc'
    have hc'_in : c' ∈ A 0 ∩ A 1 ∩ A 2 :=
      Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hc' 0, hc' 1⟩, hc' 2⟩
    rwa [hc, Finset.mem_singleton] at hc'_in
  have hinter_eq : ∀ i j : Fin 3, i ≠ j → A i ∩ A j = {c} := by
    have h01 : A 0 ∩ A 1 = {c} := pair_inter_eq_singleton (Finset.card_eq_zero.mp hp01)
      (hcmem 0) (hcmem 1) fun c' h0 h1 h2 ↦ hc_uniq c' fun k ↦ by fin_cases k <;> assumption
    have h02 : A 0 ∩ A 2 = {c} := pair_inter_eq_singleton (Finset.card_eq_zero.mp hp02)
      (hcmem 0) (hcmem 2) fun c' h0 h2 h1 ↦ hc_uniq c' fun k ↦ by fin_cases k <;> assumption
    have h12 : A 1 ∩ A 2 = {c} := pair_inter_eq_singleton (Finset.card_eq_zero.mp hp12)
      (hcmem 1) (hcmem 2) fun c' h1 h2 h0 ↦ hc_uniq c' fun k ↦ by fin_cases k <;> assumption
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij | exact h01 | exact h02 | exact h12 |
        (rw [Finset.inter_comm]; first | exact h01 | exact h02 | exact h12)
  have hExcl3 : ∀ i : Fin 3, (layerExclColors C t i).card = 3 := by
    intro i
    have heq : layerExclColors C t i = A i \ {c} := by
      ext x
      rw [mem_layerExclColors_iff, Finset.mem_sdiff, Finset.mem_singleton]
      constructor
      · rintro ⟨hx, hnot⟩
        refine ⟨hx, fun hxc ↦ ?_⟩
        subst hxc
        have jne : (if i = 0 then (1 : Fin 3) else 0) ≠ i := by fin_cases i <;> decide
        exact hnot _ jne (hcmem _)
      · rintro ⟨hx, hxc⟩
        refine ⟨hx, fun j hj hxj ↦ hxc ?_⟩
        have hmem : x ∈ A i ∩ A j := Finset.mem_inter.mpr ⟨hx, hxj⟩
        rwa [hinter_eq i j hj.symm, Finset.mem_singleton] at hmem
    rw [heq, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr (hcmem i)),
      Finset.card_singleton, hAcard4 i]
  exact ⟨hExcl3, hAcard4, c, hcmem, hc_uniq, hinter_eq⟩

/-- Lemma 4.2: Every rainbow-free 10-coloring `C` of `[3]^3` is minimal; its unique dominant
color `dom` equals the globally shared layer color along every coordinate `t : Fin 3`, occurs
18 times on `[3]^3`, and restricts to a minimal 4-coloring on every layer. -/
theorem lemma_4_2_minimal_coloring {κ : Type*} [DecidableEq κ] {C : (Fin 3 → Fin 3) → κ}
    (hCimg : (Finset.univ.image C).card = 10) (hCrf : IsRainbowFree C) :
    IsMinimalColoring C ∧
      ∃ dom : κ,
        (∀ c : κ, c ≠ dom → ∀ v₁ v₂ : Fin 3 → Fin 3, C v₁ = c → C v₂ = c → v₁ = v₂) ∧
        (Finset.univ.filter (fun w ↦ C w = dom)).card = 18 ∧
        (Finset.univ.filter (fun w ↦ C w ≠ dom)).card = 9 ∧
        ∀ t i : Fin 3,
          dom ∈ layerColors C t i ∧
          IsMinimalColoring (layerSlice C t i) ∧
          (Finset.univ.filter (fun v : Fin 2 → Fin 3 ↦ C (Fin.insertNth t i v) ≠ dom)).card = 3 ∧
          ∀ j : Fin 3, j ≠ i →
            Disjoint
              (Finset.univ.filter (fun v : Fin 2 → Fin 3 ↦ C (Fin.insertNth t i v) ≠ dom))
              (Finset.univ.filter (fun v : Fin 2 → Fin 3 ↦ C (Fin.insertNth t j v) ≠ dom)) := by
  obtain ⟨_, _, dom, hmem0, _, hinter0⟩ := lemma_4_1_layer_structure hCimg hCrf 0
  have hpillar : ∀ v : Fin 2 → Fin 3,
      (Finset.univ.filter (fun i : Fin 3 ↦ C (Fin.insertNth 0 i v) ≠ dom)).card ≤ 1 := by
    intro v
    by_contra hgt
    obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ := Finset.one_lt_card.mp (by omega :
      1 < (Finset.univ.filter (fun i : Fin 3 ↦ C (Fin.insertNth 0 i v) ≠ dom)).card)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
    have hnot1 : C (Fin.insertNth 0 i₁ v) ∈ layerExclColors C 0 i₁ := by
      rw [mem_layerExclColors_iff]
      refine ⟨layerSlice_mem_layerColors C 0 i₁ v, fun j hj hmem ↦ hi₁ ?_⟩
      have hin : C (Fin.insertNth 0 i₁ v) ∈ layerColors C 0 i₁ ∩ layerColors C 0 j :=
        Finset.mem_inter.mpr ⟨layerSlice_mem_layerColors C 0 i₁ v, hmem⟩
      rwa [hinter0 i₁ j hj.symm, Finset.mem_singleton] at hin
    obtain ⟨i₃, hi₃1, hi₃2⟩ := fin3_third hne
    have heq23 := eq_otherLayers_of_mem_layerExclColors hCrf hne.symm hi₃1 hi₃2.symm hnot1
    have hshared : C (Fin.insertNth 0 i₂ v) ∈ layerColors C 0 i₂ ∩ layerColors C 0 i₃ :=
      Finset.mem_inter.mpr ⟨layerSlice_mem_layerColors C 0 i₂ v,
        heq23 ▸ layerSlice_mem_layerColors C 0 i₃ v⟩
    rw [hinter0 i₂ i₃ hi₃2.symm, Finset.mem_singleton] at hshared
    exact hi₂ hshared
  let S : Finset (Fin 3 → Fin 3) := Finset.univ.filter (fun w ↦ C w ≠ dom)
  have hS_split : S.card = ∑ v : Fin 2 → Fin 3,
      (Finset.univ.filter (fun i : Fin 3 ↦ C (Fin.insertNth 0 i v) ≠ dom)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun w : Fin 3 → Fin 3 ↦ Fin.removeNth 0 w)
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun v _ ↦ Finset.card_bij (fun w _ ↦ w 0) ?_ ?_ ?_
    · intro w hw
      rw [Finset.mem_filter] at hw
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [← hw.2, Fin.insertNth_self_removeNth]
      exact (Finset.mem_filter.mp hw.1).2
    · intro w₁ hw₁ w₂ hw₂ h0
      rw [Finset.mem_filter] at hw₁ hw₂
      rw [← Fin.insertNth_self_removeNth 0 w₁, ← Fin.insertNth_self_removeNth 0 w₂,
        hw₁.2, hw₂.2, h0]
    · intro i hi
      rw [Finset.mem_filter] at hi
      refine ⟨Fin.insertNth (α := fun _ ↦ Fin 3) 0 i v, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.2⟩,
          Fin.removeNth_insertNth (α := fun _ ↦ Fin 3) 0 i v⟩, ?_⟩
      exact Fin.insertNth_apply_same (α := fun _ ↦ Fin 3) 0 i v
  have hS_le9 : S.card ≤ 9 := by
    rw [hS_split]
    calc ∑ v : Fin 2 → Fin 3,
          (Finset.univ.filter (fun i : Fin 3 ↦ C (Fin.insertNth 0 i v) ≠ dom)).card
        ≤ ∑ _ : Fin 2 → Fin 3, 1 := Finset.sum_le_sum fun v _ ↦ hpillar v
      _ = 9 := by simp
  have himg_erase : (Finset.univ.image C).erase dom = S.image C := by
    ext c
    simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, S]
    constructor
    · rintro ⟨hc, v, rfl⟩; exact ⟨v, hc, rfl⟩
    · rintro ⟨v, hv, rfl⟩; exact ⟨hv, v, rfl⟩
  have hdom_in : dom ∈ Finset.univ.image C := by
    rw [← layerColors_biUnion_eq_image C 0]
    exact Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ 0, hmem0 0⟩
  have hcard_erase : ((Finset.univ.image C).erase dom).card = 9 := by
    rw [Finset.card_erase_of_mem hdom_in, hCimg]
  have hS_eq9 : S.card = 9 := le_antisymm hS_le9
    (by calc 9 = (S.image C).card := by rw [← himg_erase, hcard_erase]
      _ ≤ S.card := Finset.card_image_le)
  have hCinjonS : Set.InjOn C S := by
    rw [← Finset.card_image_iff, ← himg_erase, hcard_erase, hS_eq9]
  have huniq : ∀ c : κ, c ≠ dom → ∀ v₁ v₂ : Fin 3 → Fin 3, C v₁ = c → C v₂ = c → v₁ = v₂ := by
    intro c hc v₁ v₂ hv₁ hv₂
    exact hCinjonS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₁ ▸ hc⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₂ ▸ hc⟩) (hv₁.trans hv₂.symm)
  have hdom_card : (Finset.univ.filter (fun w ↦ C w = dom)).card = 18 := by
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin 3 → Fin 3))) (p := fun w ↦ C w = dom)
    have hS' : (Finset.univ.filter (fun w ↦ ¬ C w = dom)).card = 9 := hS_eq9
    have huniv27 : (Finset.univ : Finset (Fin 3 → Fin 3)).card = 27 := by simp
    omega
  obtain ⟨w₁, hw₁, w₂, hw₂, hwne⟩ := Finset.one_lt_card.mp (by omega : 1 <
    (Finset.univ.filter (fun w ↦ C w = dom)).card)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
  refine ⟨⟨dom, huniq, w₁, w₂, hwne, hw₁, hw₂⟩, dom, huniq, hdom_card, hS_eq9, fun t i ↦ ?_⟩
  obtain ⟨_, hCardt, dom_t, hmemt, _, _⟩ := lemma_4_1_layer_structure hCimg hCrf t
  have hdom_eq : dom_t = dom := by
    by_contra hne
    obtain ⟨v0, hv0⟩ := mem_layerColors_iff.mp (hmemt 0)
    obtain ⟨v1, hv1⟩ := mem_layerColors_iff.mp (hmemt 1)
    have hc := congrFun (huniq dom_t hne _ _ hv0 hv1) t
    simp only [Fin.insertNth_apply_same] at hc
    exact absurd hc (by decide)
  rw [hdom_eq] at hmemt
  let Si : Finset (Fin 2 → Fin 3) :=
    Finset.univ.filter (fun v : Fin 2 → Fin 3 ↦ C (Fin.insertNth t i v) ≠ dom)
  have hSi_inj : Set.InjOn (layerSlice C t i) Si := by
    intro v₁ hv₁ v₂ hv₂ heq
    have hins := hCinjonS
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv₁).2⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv₂).2⟩)
      (by simpa [layerSlice_apply] using heq)
    simpa using congrArg (Fin.removeNth t) hins
  have hSi_img : Si.image (layerSlice C t i) = (layerColors C t i).erase dom := by
    ext c
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
      mem_layerColors_iff, Si]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨by simpa [layerSlice_apply] using hv, v, by simp [layerSlice_apply]⟩
    · rintro ⟨hc, v, rfl⟩; exact ⟨v, hc, by simp [layerSlice_apply]⟩
  have hSi_card : Si.card = 3 := by
    have h1 := (Finset.card_image_iff.mpr hSi_inj).symm
    rw [hSi_img, Finset.card_erase_of_mem (hmemt i), hCardt i] at h1
    omega
  have hSi_dom_card : (Finset.univ.filter (fun v : Fin 2 → Fin 3 ↦ layerSlice C t i v = dom)).card =
      6 := by
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin 2 → Fin 3))) (p := fun v ↦ layerSlice C t i v = dom)
    have hSi' : (Finset.univ.filter (fun v : Fin 2 → Fin 3 ↦ ¬ layerSlice C t i v = dom)).card =
        3 := by simpa [Si, layerSlice_apply] using hSi_card
    have huniv9 : (Finset.univ : Finset (Fin 2 → Fin 3)).card = 9 := by simp
    omega
  obtain ⟨u₁, hu₁, u₂, hu₂, hune⟩ := Finset.one_lt_card.mp (by omega : 1 <
    (Finset.univ.filter (fun v : Fin 2 → Fin 3 ↦ layerSlice C t i v = dom)).card)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
  have hslice_min : IsMinimalColoring (layerSlice C t i) := by
    refine ⟨dom, fun c hc v₁ v₂ hv₁ hv₂ ↦ ?_, u₁, u₂, hune, hu₁, hu₂⟩
    have hins := huniq c hc (Fin.insertNth t i v₁) (Fin.insertNth t i v₂)
      (by simpa [layerSlice_apply] using hv₁) (by simpa [layerSlice_apply] using hv₂)
    simpa using congrArg (Fin.removeNth t) hins
  refine ⟨hmemt i, hslice_min, hSi_card, fun j hj ↦ ?_⟩
  rw [Finset.disjoint_left]
  intro v hvi hvj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hvi hvj
  exact hCrf (Line.pillar t v) ((Line.isRainbow_pillar t v C).mpr fun a b hab ↦ by
    by_contra habne
    have hneab : Fin.insertNth (α := fun _ ↦ Fin 3) t a v ≠
        Fin.insertNth (α := fun _ ↦ Fin 3) t b v := fun h ↦ by
      have hc := congrFun h t
      simp only [Fin.insertNth_apply_same] at hc
      exact habne hc
    by_cases ha : C (Fin.insertNth t a v) = dom
    · have hb : C (Fin.insertNth t b v) = dom := hab.symm.trans ha
      have ha_k : a ≠ i ∧ a ≠ j := ⟨fun h ↦ hvi (h ▸ ha), fun h ↦ hvj (h ▸ ha)⟩
      have hb_k : b ≠ i ∧ b ≠ j := ⟨fun h ↦ hvi (h ▸ hb), fun h ↦ hvj (h ▸ hb)⟩
      exact habne (by omega)
    · exact hneab (huniq _ ha _ _ rfl hab.symm))

end Papers.arxiv_2410_12192
