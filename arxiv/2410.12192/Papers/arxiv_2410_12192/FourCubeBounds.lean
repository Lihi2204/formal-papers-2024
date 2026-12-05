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

public import Papers.arxiv_2410_12192.FourCubeAppendix

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `[3]^4` Upper Bound `ah(3, 4) ≤ 27` and Asymptotic Refinement for `[3]^n` (`n > 4`)

This module formalizes Lemmas 4.6--4.8 and Theorem 4.9 of Section 4 of Michael Zheng's preprint
*"Rainbow Combinatorial Lines in Hypercubes"* (`arXiv:2410.12192`), establishing `ah(3, 4) ≤ 27`
and `ah(3, n) ≤ 3^(n - 1) - 2 * 3^(n - 4) + 2` for `n > 4`.

## Main declarations

- `Papers.arxiv_2410_12192.lemma_4_6_excl_colors_le_nine`: every layer of a rainbow-free
  27-coloring of `[3]^4` has at most 9 exclusive colors.
- `Papers.arxiv_2410_12192.lemma_4_7_layers_share_at_most_one`: two distinct layers of a
  rainbow-free 27-coloring of `[3]^4` share at most 1 color.
- `Papers.arxiv_2410_12192.lemma_4_8_common_color`: all three layers of a rainbow-free
  27-coloring of `[3]^4` share a unique common color.
- `Papers.arxiv_2410_12192.theorem_4_9_bounds`: Theorem 4.9 (`ah(3, 4) ≤ 27` and
  `ah(3, n) ≤ 3^(n - 1) - 2 * 3^(n - 4) + 2` for `n > 4`).

## Source correspondence

Corresponds to `Anti_Hales_Jewett_Hypercubes.tex`
(`arXiv:2410.12192`):
- Lemma 4.6 (`Anti_Hales_Jewett_Hypercubes.tex:221-226`): `lemma_4_6_excl_colors_le_nine`.
- Lemma 4.7 (`Anti_Hales_Jewett_Hypercubes.tex:227-238`): `lemma_4_7_layers_share_at_most_one`.
- Lemma 4.8 (`Anti_Hales_Jewett_Hypercubes.tex:239-247`): `lemma_4_8_common_color`.
- Theorem 4.9 (`Anti_Hales_Jewett_Hypercubes.tex:248-253`): `theorem_4_9_bounds`.

## Formalization Notes

None in this module (`Anti_Hales_Jewett_Hypercubes.tex:220-253`).
-/

public section

namespace Papers.arxiv_2410_12192

open Combinatorics

/-! ### 1. Lemmas 4.6, 4.7, and 4.8: Properties of Rainbow-Free 27-Colorings of `[3]^4` -/

private lemma fourCube_layerColors_card_le_ten {κ : Type*} [DecidableEq κ]
    {C : (Fin 4 → Fin 3) → κ} (hCrf : IsRainbowFree C) (t : Fin 4) (i : Fin 3) :
    (layerColors C t i).card ≤ 10 := by
  have hlt := layerColors_card_lt_antiHalesJewett hCrf t i
  rw [three_three_exact] at hlt
  omega

/-- Lemma 4.6: For any rainbow-free 27-coloring of `[3]^4`, each `t`-layer contains at most 9
exclusive colors. -/
theorem lemma_4_6_excl_colors_le_nine {κ : Type*} [DecidableEq κ] {C : (Fin 4 → Fin 3) → κ}
    (hCimg : (Finset.univ.image C).card = 27) (hCrf : IsRainbowFree C) (t : Fin 4)
    (i : Fin 3) : (layerExclColors C t i).card ≤ 9 := by
  by_contra hgt
  have hle10 : (layerExclColors C t i).card ≤ 10 :=
    (Finset.card_le_card (layerExclColors_subset_layerColors C t i)).trans
      (fourCube_layerColors_card_le_ten hCrf t i)
  have hex10 : (layerExclColors C t i).card = 10 := by omega
  have hAi10 : (layerColors C t i).card = 10 := by
    have := fourCube_layerColors_card_le_ten hCrf t i
    have := Finset.card_le_card (layerExclColors_subset_layerColors C t i)
    omega
  have hExclEq : layerExclColors C t i = layerColors C t i :=
    Finset.eq_of_subset_of_card_le (layerExclColors_subset_layerColors C t i) (by omega)
  have hother := card_image_eq_excl_add_otherLayers C t i
  rw [hCimg, hex10] at hother
  let j₁ : Fin 3 := if i = 0 then 1 else 0
  let j₂ : Fin 3 := if i = 0 then 2 else if i = 1 then 2 else 1
  have hj₁ : j₁ ≠ i := by fin_cases i <;> decide
  have hj₂ : j₂ ≠ i := by fin_cases i <;> decide
  have hj₁₂ : j₁ ≠ j₂ := by fin_cases i <;> decide
  have hotherEq : (Finset.univ.filter (· ≠ i)).biUnion (fun j ↦ layerColors C t j) =
      layerColors C t j₁ ∪ layerColors C t j₂ := by
    ext c
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨j, hj, hc⟩
      have hcase : j = j₁ ∨ j = j₂ := by
        have htri : j = i ∨ j = j₁ ∨ j = j₂ := by
          dsimp only [j₁, j₂]
          fin_cases i <;> fin_cases j <;> decide
        rcases htri with rfl | rfl | rfl
        · exact absurd rfl hj
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases hcase with rfl | rfl
      · exact Or.inl hc
      · exact Or.inr hc
    · rintro (hc | hc)
      · exact ⟨j₁, hj₁, hc⟩
      · exact ⟨j₂, hj₂, hc⟩
  have hunion17 : (layerColors C t j₁ ∪ layerColors C t j₂).card = 17 := by
    rw [← hotherEq]; omega
  have hcard_j2 := fourCube_layerColors_card_le_ten hCrf t j₂
  have hsdiff_pos : 0 < (layerColors C t j₁ \ layerColors C t j₂).card := by
    have hs := Finset.card_sdiff_add_card_eq_card
      (Finset.subset_union_right (s₁ := layerColors C t j₁) (s₂ := layerColors C t j₂))
    have hdiff : (layerColors C t j₁ ∪ layerColors C t j₂) \ layerColors C t j₂ =
        layerColors C t j₁ \ layerColors C t j₂ := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨h1 | h2, h3⟩
        · exact ⟨h1, h3⟩
        · exact absurd h2 h3
      · rintro ⟨h1, h2⟩
        exact ⟨Or.inl h1, h2⟩
    rw [hdiff, hunion17] at hs
    omega
  obtain ⟨c, hc⟩ := Finset.card_pos.mp hsdiff_pos
  rw [Finset.mem_sdiff] at hc
  have hc_excl : c ∈ layerExclColors C t j₁ := by
    rw [mem_layerExclColors_iff]
    refine ⟨hc.1, fun k hk ↦ ?_⟩
    have hcase : k = i ∨ k = j₂ := by
      have htri : k = i ∨ k = j₁ ∨ k = j₂ := by
        dsimp only [j₁, j₂]
        fin_cases i <;> fin_cases k <;> decide
      rcases htri with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact absurd rfl hk
      · exact Or.inr rfl
    rcases hcase with rfl | rfl
    · intro hci
      rw [← hExclEq] at hci
      exact (mem_layerExclColors_iff.mp hci).2 j₁ hj₁ hc.1
    · exact hc.2
  obtain ⟨v, hv⟩ := mem_layerColors_iff.mp hc.1
  have heq := eq_otherLayers_of_mem_layerExclColors hCrf hj₁.symm hj₁₂.symm hj₂.symm
    (hv.symm ▸ hc_excl)
  have hmem_i : C (Fin.insertNth t i v) ∈ layerColors C t i := layerSlice_mem_layerColors C t i v
  rw [← hExclEq, mem_layerExclColors_iff] at hmem_i
  exact hmem_i.2 j₂ hj₂ (heq ▸ layerSlice_mem_layerColors C t j₂ v)

private lemma card_threeCube_sum_mod3_eq (r : ℕ) (hr : r < 3) :
    (Finset.univ.filter (fun v : Fin 3 → Fin 3 ↦
      ((v 0).1 + (v 1).1 + (v 2).1) % 3 = r)).card = 9 := by
  have hbij :
      (Finset.univ.filter (fun v : Fin 3 → Fin 3 ↦
        ((v 0).1 + (v 1).1 + (v 2).1) % 3 = r)).card =
      (Finset.univ : Finset (Fin 3 × Fin 3)).card := by
    refine Finset.card_bij (fun v _ ↦ (v 0, v 1)) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro v₁ hv₁ v₂ hv₂ heq
      have h0 : v₁ 0 = v₂ 0 := congrArg Prod.fst heq
      have h1 : v₁ 1 = v₂ 1 := congrArg Prod.snd heq
      have hm1 := (Finset.mem_filter.mp hv₁).2
      have hm2 := (Finset.mem_filter.mp hv₂).2
      have h2v : (v₁ 2).1 = (v₂ 2).1 := by
        have := (v₁ 2).2; have := (v₂ 2).2
        rw [h0, h1] at hm1
        omega
      funext i
      fin_cases i
      · exact h0
      · exact h1
      · exact Fin.ext h2v
    · rintro ⟨a, b⟩ _
      let c : Fin 3 := ⟨(r + 6 - a.1 - b.1) % 3, Nat.mod_lt _ (by omega)⟩
      refine ⟨vec3 a b c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        Prod.ext (by simp) (by simp)⟩
      have ha := a.2; have hb := b.2
      simp only [vec3_zero, vec3_one, vec3_two]
      dsimp [c]
      omega
  simpa using hbij

private lemma rf10Pattern1Set_card : rf10Pattern1Set.card = 9 := by
  rw [rf10Pattern1Set_def]
  exact card_threeCube_sum_mod3_eq 2 (by omega)

private lemma rf10Pattern2Set_card : rf10Pattern2Set.card = 9 := by
  rw [rf10Pattern2Set_def]
  exact card_threeCube_sum_mod3_eq 1 (by omega)

private lemma disjoint_rf10Pattern1Set_rf10Pattern2Set :
    Disjoint rf10Pattern1Set rf10Pattern2Set := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  rw [mem_rf10Pattern1Set] at hv1
  rw [mem_rf10Pattern2Set] at hv2
  omega

private lemma fin3_eq_of_ne {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (x : Fin 3) : x = a ∨ x = b ∨ x = c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases x <;> simp_all

private lemma shared_patterns_two_layer_bound {κ : Type*} [DecidableEq κ]
    {C : (Fin 4 → Fin 3) → κ} (hCrf : IsRainbowFree C) (t : Fin 4) {a b c : Fin 3}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {dom_a dom_b dom_c : κ} {P : Finset (Fin 3 → Fin 3)} (hP_card : P.card = 9)
    (huniq_a : ∀ k ≠ dom_a, ∀ v₁ v₂,
      C (Fin.insertNth t a v₁) = k → C (Fin.insertNth t a v₂) = k → v₁ = v₂)
    (huniq_b : ∀ k ≠ dom_b, ∀ v₁ v₂,
      C (Fin.insertNth t b v₁) = k → C (Fin.insertNth t b v₂) = k → v₁ = v₂)
    (huniq_c : ∀ k ≠ dom_c, ∀ v₁ v₂,
      C (Fin.insertNth t c v₁) = k → C (Fin.insertNth t c v₂) = k → v₁ = v₂)
    (hPa : Finset.univ.filter (fun v ↦ C (Fin.insertNth t a v) ≠ dom_a) = P)
    (hPb : Finset.univ.filter (fun v ↦ C (Fin.insertNth t b v) ≠ dom_b) = P)
    (hlim_ab : (layerColors C t a ∩ layerColors C t b).card ≤ 3)
    (hlim_c : (layerColors C t c ∩ (layerColors C t a ∪ layerColors C t b)).card ≤ 5) :
    Finset.univ.filter (fun v ↦ C (Fin.insertNth t c v) ≠ dom_c) ≠ P ∧
      ¬ Disjoint P (Finset.univ.filter (fun v ↦ C (Fin.insertNth t c v) ≠ dom_c)) := by
  have ha_mem : ∀ v ∈ P, C (Fin.insertNth t a v) ≠ dom_a := fun v hv ↦ by
    rw [← hPa, Finset.mem_filter] at hv; exact hv.2
  have hb_mem : ∀ v ∈ P, C (Fin.insertNth t b v) ≠ dom_b := fun v hv ↦ by
    rw [← hPb, Finset.mem_filter] at hv; exact hv.2
  let Sab : Finset (Fin 3 → Fin 3) :=
    P.filter (fun v ↦ C (Fin.insertNth t a v) = C (Fin.insertNth t b v))
  have hSab_le : Sab.card ≤ (layerColors C t a ∩ layerColors C t b).card := by
    calc Sab.card = (Sab.image (layerSlice C t a)).card := by
          symm
          refine Finset.card_image_iff.mpr fun v₁ hv₁ v₂ hv₂ heq ↦ ?_
          have hv1P : v₁ ∈ P := (Finset.mem_filter.mp hv₁).1
          exact huniq_a _ (ha_mem v₁ hv1P) v₁ v₂ rfl (by simpa [layerSlice_apply] using heq.symm)
      _ ≤ (layerColors C t a ∩ layerColors C t b).card := by
          refine Finset.card_le_card fun k hk ↦ ?_
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hk
          rw [Finset.mem_filter] at hv
          rw [layerSlice_apply, Finset.mem_inter]
          exact ⟨layerSlice_mem_layerColors C t a v,
            hv.2 ▸ layerSlice_mem_layerColors C t b v⟩
  refine ⟨fun hPc ↦ ?_, fun hdisj ↦ ?_⟩
  · have hc_mem : ∀ v ∈ P, C (Fin.insertNth t c v) ≠ dom_c := fun v hv ↦ by
      rw [← hPc, Finset.mem_filter] at hv; exact hv.2
    let Sc : Finset (Fin 3 → Fin 3) :=
      P.filter (fun v ↦ C (Fin.insertNth t c v) ∈ layerColors C t a ∪ layerColors C t b)
    have hSc_le : Sc.card ≤ (layerColors C t c ∩ (layerColors C t a ∪ layerColors C t b)).card := by
      calc Sc.card = (Sc.image (layerSlice C t c)).card := by
            symm
            refine Finset.card_image_iff.mpr fun v₁ hv₁ v₂ hv₂ heq ↦ ?_
            have hv1P : v₁ ∈ P := (Finset.mem_filter.mp hv₁).1
            exact huniq_c _ (hc_mem v₁ hv1P) v₁ v₂ rfl (by simpa [layerSlice_apply] using heq.symm)
        _ ≤ (layerColors C t c ∩ (layerColors C t a ∪ layerColors C t b)).card := by
            refine Finset.card_le_card fun k hk ↦ ?_
            obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hk
            rw [Finset.mem_filter] at hv
            rw [layerSlice_apply, Finset.mem_inter]
            exact ⟨layerSlice_mem_layerColors C t c v, hv.2⟩
    have hcov : P ⊆ Sab ∪ Sc := by
      intro v hv
      rw [Finset.mem_union]
      by_cases heq : C (Fin.insertNth t a v) = C (Fin.insertNth t b v)
      · exact Or.inl (Finset.mem_filter.mpr ⟨hv, heq⟩)
      · right
        refine Finset.mem_filter.mpr ⟨hv, Finset.mem_union.mpr ?_⟩
        have hnot := hCrf (Line.pillar t v)
        rw [Line.isRainbow_pillar] at hnot
        unfold Function.Injective at hnot
        push Not at hnot
        obtain ⟨x₁, x₂, hceq, hxne⟩ := hnot
        rcases fin3_eq_of_ne hab hac hbc x₁ with h1 | h1 | h1 <;>
          rcases fin3_eq_of_ne hab hac hbc x₂ with h2 | h2 | h2
        · rw [h1, h2] at hxne; exact absurd rfl hxne
        · rw [h1, h2] at hceq; exact absurd hceq heq
        · rw [h1, h2] at hceq; exact Or.inl (hceq.symm ▸ layerSlice_mem_layerColors C t a v)
        · rw [h1, h2] at hceq; exact absurd hceq.symm heq
        · rw [h1, h2] at hxne; exact absurd rfl hxne
        · rw [h1, h2] at hceq; exact Or.inr (hceq.symm ▸ layerSlice_mem_layerColors C t b v)
        · rw [h1, h2] at hceq; exact Or.inl (hceq ▸ layerSlice_mem_layerColors C t a v)
        · rw [h1, h2] at hceq; exact Or.inr (hceq ▸ layerSlice_mem_layerColors C t b v)
        · rw [h1, h2] at hxne; exact absurd rfl hxne
    have hP_le : P.card ≤ Sab.card + Sc.card :=
      (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
    omega
  · let Sa_dom : Finset (Fin 3 → Fin 3) := P.filter (fun v ↦ C (Fin.insertNth t a v) = dom_c)
    let Sb_dom : Finset (Fin 3 → Fin 3) := P.filter (fun v ↦ C (Fin.insertNth t b v) = dom_c)
    have hSa_le : Sa_dom.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun v₁ hv₁ v₂ hv₂ ↦ ?_
      rw [Finset.mem_filter] at hv₁ hv₂
      exact huniq_a dom_c (hv₁.2 ▸ ha_mem v₁ hv₁.1) v₁ v₂ hv₁.2 hv₂.2
    have hSb_le : Sb_dom.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun v₁ hv₁ v₂ hv₂ ↦ ?_
      rw [Finset.mem_filter] at hv₁ hv₂
      exact huniq_b dom_c (hv₁.2 ▸ hb_mem v₁ hv₁.1) v₁ v₂ hv₁.2 hv₂.2
    have hcov : P ⊆ Sab ∪ (Sa_dom ∪ Sb_dom) := by
      intro v hv
      simp only [Finset.mem_union, Finset.mem_filter, Sab, Sa_dom, Sb_dom]
      by_cases heq : C (Fin.insertNth t a v) = C (Fin.insertNth t b v)
      · exact Or.inl ⟨hv, heq⟩
      · right
        have hcv : C (Fin.insertNth t c v) = dom_c := by
          by_contra hne
          exact (Finset.disjoint_left.mp hdisj) hv
            (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hne⟩)
        have hnot := hCrf (Line.pillar t v)
        rw [Line.isRainbow_pillar] at hnot
        unfold Function.Injective at hnot
        push Not at hnot
        obtain ⟨x₁, x₂, hceq, hxne⟩ := hnot
        rcases fin3_eq_of_ne hab hac hbc x₁ with h1 | h1 | h1 <;>
          rcases fin3_eq_of_ne hab hac hbc x₂ with h2 | h2 | h2
        · rw [h1, h2] at hxne; exact absurd rfl hxne
        · rw [h1, h2] at hceq; exact absurd hceq heq
        · rw [h1, h2] at hceq; exact Or.inl ⟨hv, hceq.trans hcv⟩
        · rw [h1, h2] at hceq; exact absurd hceq.symm heq
        · rw [h1, h2] at hxne; exact absurd rfl hxne
        · rw [h1, h2] at hceq; exact Or.inr ⟨hv, hceq.trans hcv⟩
        · rw [h1, h2] at hceq; exact Or.inl ⟨hv, hceq.symm.trans hcv⟩
        · rw [h1, h2] at hceq; exact Or.inr ⟨hv, hceq.symm.trans hcv⟩
        · rw [h1, h2] at hxne; exact absurd rfl hxne
    have hP_le : P.card ≤ Sab.card + Sa_dom.card + Sb_dom.card := by
      have h1 := Finset.card_union_le Sab (Sa_dom ∪ Sb_dom)
      have h2 := Finset.card_union_le Sa_dom Sb_dom
      have h3 := Finset.card_le_card hcov
      omega
    omega

private lemma shared_patterns_pillar_contradiction {κ : Type*} [DecidableEq κ]
    {C : (Fin 4 → Fin 3) → κ} (hCrf : IsRainbowFree C) (t : Fin 4) {p q r : Fin 3}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hp10 : (layerColors C t p).card = 10) (hq10 : (layerColors C t q).card = 10)
    (hr10 : (layerColors C t r).card = 10)
    (hlim_pq : (layerColors C t p ∩ layerColors C t q).card ≤ 2)
    (hlim_r : (layerColors C t r ∩ (layerColors C t p ∪ layerColors C t q)).card ≤ 3) : False := by
  rw [layerColors_def] at hp10 hq10 hr10
  obtain ⟨dom_p, huniq_p, hPat_p⟩ :=
    lemma_4_5_three_cube_classification hp10 (isRainbowFree_layerSlice hCrf t p)
  obtain ⟨dom_q, huniq_q, hPat_q⟩ :=
    lemma_4_5_three_cube_classification hq10 (isRainbowFree_layerSlice hCrf t q)
  obtain ⟨dom_r, huniq_r, hPat_r⟩ :=
    lemma_4_5_three_cube_classification hr10 (isRainbowFree_layerSlice hCrf t r)
  simp only [layerSlice_apply] at huniq_p huniq_q huniq_r hPat_p hPat_q hPat_r
  have hlim_pr : (layerColors C t p ∩ layerColors C t r).card ≤ 3 := by
    calc (layerColors C t p ∩ layerColors C t r).card
        ≤ (layerColors C t r ∩ (layerColors C t p ∪ layerColors C t q)).card :=
          Finset.card_le_card fun c hc ↦ by
            rw [Finset.mem_inter] at hc ⊢
            exact ⟨hc.2, Finset.mem_union_left _ hc.1⟩
      _ ≤ 3 := hlim_r
  have hlim_qr : (layerColors C t q ∩ layerColors C t r).card ≤ 3 := by
    calc (layerColors C t q ∩ layerColors C t r).card
        ≤ (layerColors C t r ∩ (layerColors C t p ∪ layerColors C t q)).card :=
          Finset.card_le_card fun c hc ↦ by
            rw [Finset.mem_inter] at hc ⊢
            exact ⟨hc.2, Finset.mem_union_right _ hc.1⟩
      _ ≤ 3 := hlim_r
  have hlim_q : (layerColors C t q ∩ (layerColors C t p ∪ layerColors C t r)).card ≤ 5 := by
    calc (layerColors C t q ∩ (layerColors C t p ∪ layerColors C t r)).card
        = ((layerColors C t q ∩ layerColors C t p) ∪
            (layerColors C t q ∩ layerColors C t r)).card := by
          rw [Finset.inter_union_distrib_left]
      _ ≤ (layerColors C t q ∩ layerColors C t p).card +
            (layerColors C t q ∩ layerColors C t r).card := Finset.card_union_le _ _
      _ ≤ 2 + 3 := by rw [Finset.inter_comm]; exact Nat.add_le_add hlim_pq hlim_qr
      _ = 5 := rfl
  have hlim_p : (layerColors C t p ∩ (layerColors C t q ∪ layerColors C t r)).card ≤ 5 := by
    calc (layerColors C t p ∩ (layerColors C t q ∪ layerColors C t r)).card
        = ((layerColors C t p ∩ layerColors C t q) ∪
            (layerColors C t p ∩ layerColors C t r)).card := by
          rw [Finset.inter_union_distrib_left]
      _ ≤ (layerColors C t p ∩ layerColors C t q).card +
            (layerColors C t p ∩ layerColors C t r).card := Finset.card_union_le _ _
      _ ≤ 2 + 3 := Nat.add_le_add hlim_pq hlim_pr
      _ = 5 := rfl
  rcases hPat_p with hp | hp <;> rcases hPat_q with hq | hq <;> rcases hPat_r with hr | hr
  · obtain ⟨h1, _⟩ := shared_patterns_two_layer_bound hCrf t hpq hpr hqr rf10Pattern1Set_card
      huniq_p huniq_q huniq_r hp hq (by omega) (by omega)
    exact h1 hr
  · obtain ⟨_, h2⟩ := shared_patterns_two_layer_bound hCrf t hpq hpr hqr rf10Pattern1Set_card
      huniq_p huniq_q huniq_r hp hq (by omega) (by omega)
    exact h2 (hr ▸ disjoint_rf10Pattern1Set_rf10Pattern2Set)
  · obtain ⟨_, h2⟩ := shared_patterns_two_layer_bound hCrf t hpr hpq hqr.symm rf10Pattern1Set_card
      huniq_p huniq_r huniq_q hp hr hlim_pr hlim_q
    exact h2 (hq ▸ disjoint_rf10Pattern1Set_rf10Pattern2Set)
  · obtain ⟨_, h2⟩ := shared_patterns_two_layer_bound hCrf t hqr hpq.symm hpr.symm
      rf10Pattern2Set_card huniq_q huniq_r huniq_p hq hr hlim_qr hlim_p
    exact h2 (hp ▸ disjoint_rf10Pattern1Set_rf10Pattern2Set.symm)
  · obtain ⟨_, h2⟩ := shared_patterns_two_layer_bound hCrf t hqr hpq.symm hpr.symm
      rf10Pattern1Set_card huniq_q huniq_r huniq_p hq hr hlim_qr hlim_p
    exact h2 (hp ▸ disjoint_rf10Pattern1Set_rf10Pattern2Set)
  · obtain ⟨_, h2⟩ := shared_patterns_two_layer_bound hCrf t hpr hpq hqr.symm rf10Pattern2Set_card
      huniq_p huniq_r huniq_q hp hr hlim_pr hlim_q
    exact h2 (hq ▸ disjoint_rf10Pattern1Set_rf10Pattern2Set.symm)
  · obtain ⟨_, h2⟩ := shared_patterns_two_layer_bound hCrf t hpq hpr hqr rf10Pattern2Set_card
      huniq_p huniq_q huniq_r hp hq (by omega) (by omega)
    exact h2 (hr ▸ disjoint_rf10Pattern1Set_rf10Pattern2Set.symm)
  · obtain ⟨h1, _⟩ := shared_patterns_two_layer_bound hCrf t hpq hpr hqr rf10Pattern2Set_card
      huniq_p huniq_q huniq_r hp hq (by omega) (by omega)
    exact h1 hr

private lemma fin3_third_elem {a b : Fin 3} (hab : a ≠ b) : ∃ c : Fin 3, c ≠ a ∧ c ≠ b := by
  fin_cases a <;> fin_cases b <;> decide

private lemma fin3_union_three {κ : Type*} [DecidableEq κ] (A : Fin 3 → Finset κ)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    A i ∪ A j ∪ A k = Finset.univ.biUnion A := by
  ext x
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ((hx | hx) | hx)
    · exact ⟨i, hx⟩
    · exact ⟨j, hx⟩
    · exact ⟨k, hx⟩
  · rintro ⟨m, hm⟩
    rcases fin3_eq_of_ne hij hik hjk m with rfl | rfl | rfl
    · exact Or.inl (Or.inl hm)
    · exact Or.inl (Or.inr hm)
    · exact Or.inr hm

/-- Lemma 4.7: In any rainbow-free 27-coloring of `[3]^4`, two distinct `t`-layers share at most
1 color. -/
theorem lemma_4_7_layers_share_at_most_one {κ : Type*} [DecidableEq κ] {C : (Fin 4 → Fin 3) → κ}
    (hCimg : (Finset.univ.image C).card = 27) (hCrf : IsRainbowFree C) (t : Fin 4)
    {i j : Fin 3} (hij : i ≠ j) :
    (layerColors C t i ∩ layerColors C t j).card ≤ 1 := by
  by_contra hgt
  obtain ⟨k, hki, hkj⟩ := fin3_third_elem hij
  let A : Fin 3 → Finset κ := fun m ↦ layerColors C t m
  have hAle : ∀ m : Fin 3, (A m).card ≤ 10 := fun m ↦ fourCube_layerColors_card_le_ten hCrf t m
  have hunion : A i ∪ A j ∪ A k = Finset.univ.image C := by
    rw [fin3_union_three A hij hki.symm hkj.symm, layerColors_biUnion_eq_image]
  have h1 := Finset.card_union_add_card_inter (A i ∪ A j) (A k)
  have h2 := Finset.card_union_add_card_inter (A i) (A j)
  rw [hunion, hCimg] at h1
  set s : ℕ := (A i ∩ A j).card
  set u : ℕ := ((A i ∪ A j) ∩ A k).card
  change 27 + u = (A i ∪ A j).card + (A k).card at h1
  change (A i ∪ A j).card + s = (A i).card + (A j).card at h2
  have hs_ge2 : 2 ≤ s := by omega
  have hsum_eq : 27 + s + u = (A i).card + (A j).card + (A k).card := by omega
  have hi10 := hAle i; have hj10 := hAle j; have hk10 := hAle k
  have hsu_le3 : s + u ≤ 3 := by omega
  have hu_le1 : u ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hu_le1 with hu0 | hu1
  · have hge17 : 17 ≤ (A i ∪ A j).card := by omega
    have hAi_ge9 : 9 ≤ (A i).card := by omega
    have hdisj_ik : Disjoint (A i) (A k) := by
      rw [Finset.disjoint_left]
      intro c hci hck
      have hmem : c ∈ (A i ∪ A j) ∩ A k :=
        Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hci, hck⟩
      have hpos : 0 < u := Finset.card_pos.mpr ⟨c, hmem⟩
      omega
    have hdisj_jk : Disjoint (A j) (A k) := by
      rw [Finset.disjoint_left]
      intro c hcj hck
      have hmem : c ∈ (A i ∪ A j) ∩ A k :=
        Finset.mem_inter.mpr ⟨Finset.mem_union_right _ hcj, hck⟩
      have hpos : 0 < u := Finset.card_pos.mpr ⟨c, hmem⟩
      omega
    have hExcl_i : layerExclColors C t i = A i \ A j := by
      ext c
      rw [mem_layerExclColors_iff, Finset.mem_sdiff]
      constructor
      · rintro ⟨hci, hnot⟩; exact ⟨hci, hnot j hij.symm⟩
      · rintro ⟨hci, hnotj⟩
        refine ⟨hci, fun m hm hcm ↦ ?_⟩
        rcases fin3_eq_of_ne hij hki.symm hkj.symm m with rfl | rfl | rfl
        · exact absurd rfl hm
        · exact hnotj hcm
        · exact (Finset.disjoint_left.mp hdisj_ik) hci hcm
    have hExcl_pos : 0 < (layerExclColors C t i).card := by
      have hs := Finset.card_sdiff_add_card_inter (A i) (A j)
      rw [← hExcl_i] at hs
      change (layerExclColors C t i).card + s = (A i).card at hs
      omega
    obtain ⟨c, hc⟩ := Finset.card_pos.mp hExcl_pos
    obtain ⟨v, hv⟩ := mem_layerColors_iff.mp (layerExclColors_subset_layerColors C t i hc)
    have heq := eq_otherLayers_of_mem_layerExclColors hCrf hij.symm hki hkj.symm (hv.symm ▸ hc)
    exact (Finset.disjoint_left.mp hdisj_jk) (layerSlice_mem_layerColors C t j v)
      (heq ▸ layerSlice_mem_layerColors C t k v)
  · have hs2 : s = 2 := by omega
    have hi_eq10 : (A i).card = 10 := by omega
    have hj_eq10 : (A j).card = 10 := by omega
    have hk_eq10 : (A k).card = 10 := by omega
    have hlim_ij : (layerColors C t i ∩ layerColors C t j).card ≤ 2 := by
      change s ≤ 2; omega
    have hlim_k : (layerColors C t k ∩ (layerColors C t i ∪ layerColors C t j)).card ≤ 3 := by
      rw [Finset.inter_comm]
      change u ≤ 3
      omega
    exact shared_patterns_pillar_contradiction hCrf t hij hki.symm hkj.symm
      hi_eq10 hj_eq10 hk_eq10 hlim_ij hlim_k

/-- Lemma 4.8: In any rainbow-free 27-coloring of `[3]^4`, all three `t`-layers share a unique
common color, and every pair of distinct layers intersects in that singleton color. -/
theorem lemma_4_8_common_color {κ : Type*} [DecidableEq κ] {C : (Fin 4 → Fin 3) → κ}
    (hCimg : (Finset.univ.image C).card = 27) (hCrf : IsRainbowFree C) (t : Fin 4) :
    ∃ c : κ, (∀ i : Fin 3, c ∈ layerColors C t i) ∧
      (∀ c' : κ, (∀ i : Fin 3, c' ∈ layerColors C t i) → c' = c) ∧
      (∀ i j : Fin 3, i ≠ j → layerColors C t i ∩ layerColors C t j = {c}) := by
  let A : Fin 3 → Finset κ := fun i ↦ layerColors C t i
  have hAle : ∀ i : Fin 3, (A i).card ≤ 10 := fun i ↦ fourCube_layerColors_card_le_ten hCrf t i
  have hunion : A 0 ∪ A 1 ∪ A 2 = Finset.univ.image C := by
    rw [fin3_union_three A (by decide) (by decide) (by decide), layerColors_biUnion_eq_image]
  have hpair_le1 : ∀ i j : Fin 3, i ≠ j → (A i ∩ A j).card ≤ 1 :=
    fun i j hij ↦ lemma_4_7_layers_share_at_most_one hCimg hCrf t hij
  have hpair_ge1 : ∀ j₁ j₂ : Fin 3, j₁ ≠ j₂ → 1 ≤ (A j₁ ∩ A j₂).card := by
    intro j₁ j₂ hj₁₂
    obtain ⟨i, hij₁, hij₂⟩ := fin3_third_elem hj₁₂
    have hunion_i : A i ∪ A j₁ ∪ A j₂ = Finset.univ.image C := by
      rw [fin3_union_three A hij₁ hij₂ hj₁₂, layerColors_biUnion_eq_image]
    have hsum_ge27 : 27 ≤ (A i).card + (A j₁).card + (A j₂).card := by
      have hu := card_union_three_le (A i) (A j₁) (A j₂)
      rw [hunion_i, hCimg] at hu
      exact hu
    have hj₁10 := hAle j₁; have hj₂10 := hAle j₂
    have hAi_ge7 : 7 ≤ (A i).card := by omega
    have hsub : A i \ layerExclColors C t i ⊆ (A i ∩ A j₁) ∪ (A i ∩ A j₂) := by
      intro c hc
      rw [Finset.mem_sdiff, mem_layerExclColors_iff] at hc
      have hnot : ¬ ∀ k ≠ i, c ∉ A k := fun hall ↦ hc.2 ⟨hc.1, hall⟩
      push Not at hnot
      obtain ⟨k, hki, hck⟩ := hnot
      rcases fin3_eq_of_ne hij₁ hij₂ hj₁₂ k with rfl | rfl | rfl
      · exact absurd rfl hki
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hc.1, hck⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hc.1, hck⟩)
    have hdiff_le2 : (A i \ layerExclColors C t i).card ≤ 2 := by
      calc (A i \ layerExclColors C t i).card
          ≤ ((A i ∩ A j₁) ∪ (A i ∩ A j₂)).card := Finset.card_le_card hsub
        _ ≤ (A i ∩ A j₁).card + (A i ∩ A j₂).card := Finset.card_union_le _ _
        _ ≤ 1 + 1 := Nat.add_le_add (hpair_le1 i j₁ hij₁) (hpair_le1 i j₂ hij₂)
        _ = 2 := rfl
    have hExcl_pos : 0 < (layerExclColors C t i).card := by
      have hs := Finset.card_sdiff_add_card_eq_card (layerExclColors_subset_layerColors C t i)
      change (A i \ layerExclColors C t i).card + (layerExclColors C t i).card = (A i).card at hs
      omega
    obtain ⟨c, hc⟩ := Finset.card_pos.mp hExcl_pos
    obtain ⟨v, hv⟩ := mem_layerColors_iff.mp (layerExclColors_subset_layerColors C t i hc)
    have heq := eq_otherLayers_of_mem_layerExclColors hCrf hij₁.symm hij₂.symm hj₁₂ (hv.symm ▸ hc)
    exact Finset.card_pos.mpr ⟨C (Fin.insertNth t j₁ v),
      Finset.mem_inter.mpr ⟨layerSlice_mem_layerColors C t j₁ v,
        heq ▸ layerSlice_mem_layerColors C t j₂ v⟩⟩
  have hpair_eq1 : ∀ i j : Fin 3, i ≠ j → (A i ∩ A j).card = 1 :=
    fun i j hij ↦ le_antisymm (hpair_le1 i j hij) (hpair_ge1 i j hij)
  have htriple_pos : 1 ≤ (A 0 ∩ A 1 ∩ A 2).card := by
    by_contra ht0
    have htz : (A 0 ∩ A 1 ∩ A 2).card = 0 := by omega
    have hinc := card_union_three_add_inters (A 0) (A 1) (A 2)
    rw [hunion, hCimg, hpair_eq1 0 1 (by decide), hpair_eq1 0 2 (by decide),
      hpair_eq1 1 2 (by decide), htz] at hinc
    have h0 := hAle 0; have h1 := hAle 1; have h2 := hAle 2
    have h0_10 : (A 0).card = 10 := by omega
    have h1_10 : (A 1).card = 10 := by omega
    have h2_10 : (A 2).card = 10 := by omega
    have hlim2 : (A 2 ∩ (A 0 ∪ A 1)).card ≤ 3 := by
      calc (A 2 ∩ (A 0 ∪ A 1)).card
          = ((A 2 ∩ A 0) ∪ (A 2 ∩ A 1)).card := by rw [Finset.inter_union_distrib_left]
        _ ≤ (A 2 ∩ A 0).card + (A 2 ∩ A 1).card := Finset.card_union_le _ _
        _ = 1 + 1 := by rw [hpair_eq1 2 0 (by decide), hpair_eq1 2 1 (by decide)]
        _ ≤ 3 := by omega
    exact shared_patterns_pillar_contradiction hCrf t (by decide) (by decide) (by decide)
      h0_10 h1_10 h2_10 (by rw [hpair_eq1 0 1 (by decide)]; omega) hlim2
  have htriple_eq1 : (A 0 ∩ A 1 ∩ A 2).card = 1 := by
    have hle : (A 0 ∩ A 1 ∩ A 2).card ≤ (A 0 ∩ A 1).card :=
      Finset.card_le_card Finset.inter_subset_left
    rw [hpair_eq1 0 1 (by decide)] at hle
    omega
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp htriple_eq1
  have hcmem : ∀ i : Fin 3, c ∈ A i := by
    have hcin : c ∈ A 0 ∩ A 1 ∩ A 2 := hc ▸ Finset.mem_singleton_self c
    simp only [Finset.mem_inter] at hcin
    intro i
    fin_cases i
    · exact hcin.1.1
    · exact hcin.1.2
    · exact hcin.2
  have hc_uniq : ∀ c' : κ, (∀ i : Fin 3, c' ∈ A i) → c' = c := by
    intro c' hc'
    have hcin : c' ∈ A 0 ∩ A 1 ∩ A 2 :=
      Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hc' 0, hc' 1⟩, hc' 2⟩
    rwa [hc, Finset.mem_singleton] at hcin
  have hinter_eq : ∀ i j : Fin 3, i ≠ j → A i ∩ A j = {c} := fun i j hij ↦
    (Finset.eq_of_subset_of_card_le
      (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hcmem i, hcmem j⟩))
      (by rw [hpair_eq1 i j hij, Finset.card_singleton])).symm
  exact ⟨c, hcmem, hc_uniq, hinter_eq⟩

/-! ### 2. Theorem 4.9: Upper Bounds `ah(3, 4) ≤ 27` and `ah(3, n) ≤ 3^(n - 1) - 2*3^(n - 4) + 2` -/

private lemma fourCube_not_isAntiHalesJewett_27 : IsAntiHalesJewett 3 4 27 := by
  by_contra hnot
  rw [not_isAntiHalesJewett_iff] at hnot
  obtain ⟨C, hCsurj, hCrf⟩ := hnot
  have hCimg : (Finset.univ.image C).card = 27 := by
    have himg : Finset.univ.image C = Finset.univ :=
      Finset.eq_univ_of_forall fun y ↦
        let ⟨v, hv⟩ := hCsurj y
        Finset.mem_image.mpr ⟨v, Finset.mem_univ v, hv⟩
    rw [himg]; simp
  obtain ⟨c₀, hcmem, _, hinter⟩ := lemma_4_8_common_color hCimg hCrf 0
  let A : Fin 3 → Finset (Fin 27) := fun i ↦ layerColors C 0 i
  have hAle : ∀ i : Fin 3, (A i).card ≤ 10 := fun i ↦ fourCube_layerColors_card_le_ten hCrf 0 i
  have hunion : A 0 ∪ A 1 ∪ A 2 = Finset.univ.image C := by
    rw [fin3_union_three A (by decide) (by decide) (by decide), layerColors_biUnion_eq_image]
  have hinc := card_union_three_add_inters (A 0) (A 1) (A 2)
  have htriple : A 0 ∩ A 1 ∩ A 2 = {c₀} := by
    rw [hinter 0 1 (by decide)]
    exact Finset.singleton_inter_of_mem (hcmem 2)
  rw [hunion, hCimg, htriple, hinter 0 1 (by decide), hinter 0 2 (by decide),
    hinter 1 2 (by decide)] at hinc
  simp only [Finset.card_singleton] at hinc
  have hsum29 : (A 0).card + (A 1).card + (A 2).card = 29 := by omega
  have h0 := hAle 0; have h1 := hAle 1; have h2 := hAle 2
  have hexists_pair : ∃ a b c : Fin 3, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      (A a).card = 10 ∧ (A b).card = 10 ∧ (A c).card = 9 := by
    by_cases hc0 : (A 0).card = 9
    · exact ⟨1, 2, 0, by decide, by decide, by decide, by omega, by omega, hc0⟩
    · by_cases hc1 : (A 1).card = 9
      · exact ⟨0, 2, 1, by decide, by decide, by decide, by omega, by omega, hc1⟩
      · exact ⟨0, 1, 2, by decide, by decide, by decide, by omega, by omega, by omega⟩
  obtain ⟨a, b, c, hab, hac, hbc, ha10, hb10, hc9⟩ := hexists_pair
  have hEc_card : (layerExclColors C 0 c).card = 8 := by
    have heq : layerExclColors C 0 c = A c \ {c₀} := by
      ext x
      rw [mem_layerExclColors_iff, Finset.mem_sdiff, Finset.mem_singleton]
      constructor
      · rintro ⟨hx, hnot⟩
        refine ⟨hx, fun hxc ↦ ?_⟩
        subst hxc
        exact hnot a hac (hcmem a)
      · rintro ⟨hx, hxc⟩
        refine ⟨hx, fun j hj hxj ↦ hxc ?_⟩
        have hmem : x ∈ A c ∩ A j := Finset.mem_inter.mpr ⟨hx, hxj⟩
        rwa [hinter c j hj.symm, Finset.mem_singleton] at hmem
    rw [heq, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr (hcmem c)),
      Finset.card_singleton, hc9]
  obtain ⟨k₁, hk₁, k₂, hk₂, hkne⟩ := Finset.one_lt_card.mp (by omega :
    1 < (layerExclColors C 0 c).card)
  obtain ⟨v₁, hv₁⟩ := mem_layerColors_iff.mp (layerExclColors_subset_layerColors C 0 c hk₁)
  obtain ⟨v₂, hv₂⟩ := mem_layerColors_iff.mp (layerExclColors_subset_layerColors C 0 c hk₂)
  have hvne : v₁ ≠ v₂ := fun h ↦ hkne (hv₁.symm.trans (by rw [h, hv₂]))
  have hab1 : C (Fin.insertNth 0 a v₁) = c₀ ∧ C (Fin.insertNth 0 b v₁) = c₀ := by
    have heq := eq_otherLayers_of_mem_layerExclColors hCrf hac hbc hab (hv₁.symm ▸ hk₁)
    have hmem : C (Fin.insertNth 0 a v₁) ∈ A a ∩ A b :=
      Finset.mem_inter.mpr ⟨layerSlice_mem_layerColors C 0 a v₁,
        heq ▸ layerSlice_mem_layerColors C 0 b v₁⟩
    rw [hinter a b hab, Finset.mem_singleton] at hmem
    exact ⟨hmem, heq.symm.trans hmem⟩
  have hab2 : C (Fin.insertNth 0 a v₂) = c₀ ∧ C (Fin.insertNth 0 b v₂) = c₀ := by
    have heq := eq_otherLayers_of_mem_layerExclColors hCrf hac hbc hab (hv₂.symm ▸ hk₂)
    have hmem : C (Fin.insertNth 0 a v₂) ∈ A a ∩ A b :=
      Finset.mem_inter.mpr ⟨layerSlice_mem_layerColors C 0 a v₂,
        heq ▸ layerSlice_mem_layerColors C 0 b v₂⟩
    rw [hinter a b hab, Finset.mem_singleton] at hmem
    exact ⟨hmem, heq.symm.trans hmem⟩
  have ha10' : (Finset.univ.image (layerSlice C 0 a)).card = 10 := by
    simpa only [A, layerColors_def] using ha10
  have hb10' : (Finset.univ.image (layerSlice C 0 b)).card = 10 := by
    simpa only [A, layerColors_def] using hb10
  obtain ⟨dom_a, huniq_a, hPat_a⟩ :=
    lemma_4_5_three_cube_classification ha10' (isRainbowFree_layerSlice hCrf 0 a)
  obtain ⟨dom_b, huniq_b, hPat_b⟩ :=
    lemma_4_5_three_cube_classification hb10' (isRainbowFree_layerSlice hCrf 0 b)
  simp only [layerSlice_apply] at huniq_a huniq_b hPat_a hPat_b
  have hdom_a : dom_a = c₀ :=
    IsMinimalColoring.dominant_unique huniq_a ⟨v₁, v₂, hvne, hab1.1, hab2.1⟩
  have hdom_b : dom_b = c₀ :=
    IsMinimalColoring.dominant_unique huniq_b ⟨v₁, v₂, hvne, hab1.2, hab2.2⟩
  rw [hdom_a] at huniq_a hPat_a
  rw [hdom_b] at huniq_b hPat_b
  have hnot_same_pat : ∀ P : Finset (Fin 3 → Fin 3), P.card = 9 →
      Finset.univ.filter (fun v ↦ C (Fin.insertNth 0 a v) ≠ c₀) = P →
      Finset.univ.filter (fun v ↦ C (Fin.insertNth 0 b v) ≠ c₀) = P → False := by
    intro P hP9 hPa hPb
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < P.card)
    have hva : C (Fin.insertNth 0 a v) ≠ c₀ := by
      rw [← hPa, Finset.mem_filter] at hv; exact hv.2
    have hvb : C (Fin.insertNth 0 b v) ≠ c₀ := by
      rw [← hPb, Finset.mem_filter] at hv; exact hv.2
    have hne_ab : C (Fin.insertNth 0 a v) ≠ C (Fin.insertNth 0 b v) := fun heq ↦ by
      have hmem : C (Fin.insertNth 0 a v) ∈ A a ∩ A b :=
        Finset.mem_inter.mpr ⟨layerSlice_mem_layerColors C 0 a v,
          heq ▸ layerSlice_mem_layerColors C 0 b v⟩
      rw [hinter a b hab, Finset.mem_singleton] at hmem
      exact hva hmem
    have hne_ac : C (Fin.insertNth 0 a v) ≠ C (Fin.insertNth 0 c v) := fun heq ↦ by
      have hmem : C (Fin.insertNth 0 a v) ∈ A a ∩ A c :=
        Finset.mem_inter.mpr ⟨layerSlice_mem_layerColors C 0 a v,
          heq ▸ layerSlice_mem_layerColors C 0 c v⟩
      rw [hinter a c hac, Finset.mem_singleton] at hmem
      exact hva hmem
    have hne_bc : C (Fin.insertNth 0 b v) ≠ C (Fin.insertNth 0 c v) := fun heq ↦ by
      have hmem : C (Fin.insertNth 0 b v) ∈ A b ∩ A c :=
        Finset.mem_inter.mpr ⟨layerSlice_mem_layerColors C 0 b v,
          heq ▸ layerSlice_mem_layerColors C 0 c v⟩
      rw [hinter b c hbc, Finset.mem_singleton] at hmem
      exact hvb hmem
    refine hCrf (Line.pillar 0 v) ((Line.isRainbow_pillar 0 v C).mpr fun x₁ x₂ hx ↦ ?_)
    rcases fin3_eq_of_ne hab hac hbc x₁ with h1 | h1 | h1 <;>
      rcases fin3_eq_of_ne hab hac hbc x₂ with h2 | h2 | h2
    · exact h1.trans h2.symm
    · rw [h1, h2] at hx; exact absurd hx hne_ab
    · rw [h1, h2] at hx; exact absurd hx hne_ac
    · rw [h1, h2] at hx; exact absurd hx.symm hne_ab
    · exact h1.trans h2.symm
    · rw [h1, h2] at hx; exact absurd hx hne_bc
    · rw [h1, h2] at hx; exact absurd hx.symm hne_ac
    · rw [h1, h2] at hx; exact absurd hx.symm hne_bc
    · exact h1.trans h2.symm
  rcases hPat_a with ha | ha <;> rcases hPat_b with hb | hb
  · exact hnot_same_pat rf10Pattern1Set rf10Pattern1Set_card ha hb
  · exact appendix_a_no_p1_p2_dominant_shared hCrf hab ha hb huniq_a huniq_b
      (by rw [hinter a b hab])
  · exact appendix_a_no_p1_p2_dominant_shared hCrf hab.symm hb ha huniq_b huniq_a
      (by rw [hinter b a hab.symm])
  · exact hnot_same_pat rf10Pattern2Set rf10Pattern2Set_card ha hb

/-- Theorem 4.9: `ah(3, 4) ≤ 27`, and `ah(3, n) ≤ 3^(n - 1) - 2 * 3^(n - 4) + 2` for all `n > 4`.
-/
theorem theorem_4_9_bounds :
    antiHalesJewett 3 4 ≤ 27 ∧
      ∀ n : ℕ, 4 < n → antiHalesJewett 3 n ≤ 3 ^ (n - 1) - 2 * 3 ^ (n - 4) + 2 := by
  have h4 : antiHalesJewett 3 4 ≤ 27 :=
    antiHalesJewett_le (by omega) fourCube_not_isAntiHalesJewett_27
  refine ⟨h4, fun n hn ↦ ?_⟩
  have hq := improved_nonrecursive_upper_bound (k := 3) (m := 4) (n := n) (aₘ := 27)
    (by omega) (by omega) hn h4
  have hpow : 3 ^ (n - 1) = 27 * 3 ^ (n - 4) := by
    have hexp : n - 1 = (n - 4) + 3 := by omega
    rw [hexp, pow_add]
    ring
  have hq' : (antiHalesJewett 3 n : ℚ) ≤ ((25 * 3 ^ (n - 4) + 2 : ℕ) : ℚ) := by
    push_cast
    linarith [hq]
  have hnat : antiHalesJewett 3 n ≤ 25 * 3 ^ (n - 4) + 2 := Nat.cast_le.mp hq'
  omega

end Papers.arxiv_2410_12192
