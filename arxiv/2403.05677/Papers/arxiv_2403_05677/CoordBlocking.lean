module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deepak Bal, Louis DeBiasio, Ella
   Oren-Dahan, "On the multicolor Ramsey numbers of balanced double stars", arXiv:2403.05677 (v1),
   https://arxiv.org/abs/2403.05677v1, DOI: https://doi.org/10.1016/j.disc.2025.114748. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Configuration.AffinePlane

import Papers.arxiv_2403_05677.CoordBlockingChar23
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Coordinate Affine-Plane `3`-Blocking Sets of Size at Most `4q`

Constructs a `3`-blocking set `B : Finset (K × K)` of cardinality at most `4 * Fintype.card K`
over any finite field `K` with `5 ≤ Fintype.card K` (all characteristics: `char K ∉ {2, 3}`,
`char K = 2` with `8 ≤ |K|`, and `char K = 3` with `9 ≤ |K|`).

## Main declarations

- `Papers.arxiv_2403_05677.coord_four_blocking_bound`: existence of a `3`-blocking set of size at
  most `4 * Fintype.card K` in `K × K` for any finite field `K` with `5 ≤ Fintype.card K`.
-/

public section

namespace Papers.arxiv_2403_05677

private lemma coord_card_ge_five {K : Type*} [Field K] [Fintype K]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) : 5 ≤ Fintype.card K := by
  classical
  let s : Finset K := {0, 1, -1, 2, -2}
  have hsub : s ⊆ Finset.univ := Finset.subset_univ _
  have h01 : (0 : K) ≠ 1 := zero_ne_one
  have h10 : (1 : K) ≠ 0 := one_ne_zero
  have h0m1 : (0 : K) ≠ -1 := fun h ↦ h10 (by linear_combination h)
  have h02 : (0 : K) ≠ 2 := h2.symm
  have h0m2 : (0 : K) ≠ -2 := fun h ↦ h2 (by linear_combination h)
  have h1m1 : (1 : K) ≠ -1 := fun h ↦ h2 (by linear_combination h)
  have h12 : (1 : K) ≠ 2 := fun h ↦ h01 (by linear_combination h)
  have h1m2 : (1 : K) ≠ -2 := fun h ↦ h3 (by linear_combination h)
  have hm12 : (-1 : K) ≠ 2 := fun h ↦ h3 (by linear_combination -h)
  have hm1m2 : (-1 : K) ≠ -2 := fun h ↦ h10 (by linear_combination h)
  have h2m2 : (2 : K) ≠ -2 := fun h ↦
    (mul_eq_zero.mp (by linear_combination h : (2 : K) * 2 = 0)).elim h2 h2
  have hcard : s.card = 5 := by
    dsimp only [s]
    rw [Finset.card_insert_of_notMem (by simp [h01, h0m1, h02, h0m2]),
      Finset.card_insert_of_notMem (by simp [h1m1, h12, h1m2]),
      Finset.card_insert_of_notMem (by simp [hm12, hm1m2]),
      Finset.card_insert_of_notMem (by simp [h2m2]),
      Finset.card_singleton]
  simpa [hcard] using Finset.card_le_card hsub

private lemma coord_four_blocking_bound_char_ne23 {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    ∃ B : Finset (K × K), B.card ≤ 4 * Fintype.card K ∧
      ∀ S : Finset (K × K),
        (∃ l : Configuration.AffinePlaneLine K, ∀ p : K × K, p ∈ S ↔ p ∈ l) →
        3 ≤ (S ∩ B).card := by
  set q := Fintype.card K
  have hq5 : 5 ≤ q := coord_card_ge_five h2 h3
  have h10 : (1 : K) ≠ 0 := one_ne_zero
  have h01 : (0 : K) ≠ 1 := zero_ne_one
  have h23ne : (2 * 3 : K) ≠ 0 := mul_ne_zero h2 h3
  let L1 : Finset (K × K) := Finset.univ.image fun y : K ↦ (0, y)
  let L2 : Finset (K × K) := Finset.univ.image fun x : K ↦ (x, 0)
  let L3 : Finset (K × K) := Finset.univ.image fun x : K ↦ (x, 1 - x)
  let L4 : Finset (K × K) := Finset.univ.image fun x : K ↦ (x, (3 : K)⁻¹ * (1 - 2 * x))
  let P6 : Finset (K × K) :=
    {(1, -1), (2, -(3 : K)⁻¹), ((2 : K)⁻¹, -((2 * 3 : K)⁻¹)),
     (1, -(2 : K)⁻¹), (-3 * (2 : K)⁻¹, 1), ((2 : K)⁻¹, (3 : K)⁻¹)}
  let B : Finset (K × K) := L1 ∪ L2 ∪ L3 ∪ L4 ∪ P6
  refine ⟨B, ?_, ?_⟩
  · have hL1c : L1.card = q := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.snd h), Finset.card_univ]
    have hL2c : L2.card = q := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.fst h), Finset.card_univ]
    have hL3c : L3.card = q := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.fst h), Finset.card_univ]
    have hL4c : L4.card = q := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.fst h), Finset.card_univ]
    have h12i : ((0 : K), (0 : K)) ∈ L1 ∩ L2 := Finset.mem_inter.mpr
      ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
       Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    have h12 : (L1 ∪ L2).card ≤ 2 * q - 1 := by
      have hu := Finset.card_union_add_card_inter L1 L2
      have hp := Finset.card_pos.mpr ⟨_, h12i⟩
      omega
    have hi3 : 2 ≤ ((L1 ∪ L2) ∩ L3).card := by
      refine Finset.one_lt_card.mpr
        ⟨(0, 1), ?_, (1, 0), ?_, fun h ↦ h01 (congrArg Prod.fst h)⟩
      · exact Finset.mem_inter.mpr
          ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
           Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp⟩⟩
      · exact Finset.mem_inter.mpr
          ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
           Finset.mem_image.mpr ⟨1, Finset.mem_univ _, by simp⟩⟩
    have h123 : (L1 ∪ L2 ∪ L3).card ≤ 3 * q - 3 := by
      have hu := Finset.card_union_add_card_inter (L1 ∪ L2) L3
      omega
    have hi4 : 3 ≤ ((L1 ∪ L2 ∪ L3) ∩ L4).card := by
      let p1 : K × K := (0, (3 : K)⁻¹)
      let p2 : K × K := ((2 : K)⁻¹, 0)
      let p3 : K × K := (2, -1)
      have hp1 : p1 ∈ (L1 ∪ L2 ∪ L3) ∩ L4 := Finset.mem_inter.mpr
        ⟨Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_univ _))),
         Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp [p1]⟩⟩
      have hp2 : p2 ∈ (L1 ∪ L2 ∪ L3) ∩ L4 := Finset.mem_inter.mpr
        ⟨Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_univ _))),
         Finset.mem_image.mpr ⟨(2 : K)⁻¹, Finset.mem_univ _,
          Prod.ext rfl (by dsimp only [p2]; field_simp; ring)⟩⟩
      have hp3 : p3 ∈ (L1 ∪ L2 ∪ L3) ∩ L4 := Finset.mem_inter.mpr
        ⟨Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨2, Finset.mem_univ _, Prod.ext rfl (by dsimp only [p3]; ring)⟩),
         Finset.mem_image.mpr ⟨2, Finset.mem_univ _,
          Prod.ext rfl (by dsimp only [p3]; field_simp; ring)⟩⟩
      have hne12 : p1 ≠ p2 := fun h ↦ h01 (by
        have hx := congrArg Prod.fst h; dsimp only [p1, p2] at hx; field_simp at hx
        linear_combination hx)
      have hne13 : p1 ≠ p3 := fun h ↦ h2 (congrArg Prod.fst h).symm
      have hne23 : p2 ≠ p3 := fun h ↦ h10 (by linear_combination (congrArg Prod.snd h))
      have hsub : {p1, p2, p3} ⊆ (L1 ∪ L2 ∪ L3) ∩ L4 := fun z hz ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
      have hc3 : ({p1, p2, p3} : Finset (K × K)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hne12, hne13]),
          Finset.card_insert_of_notMem (by simp [hne23]), Finset.card_singleton]
      exact hc3 ▸ Finset.card_le_card hsub
    have h1234 : (L1 ∪ L2 ∪ L3 ∪ L4).card ≤ 4 * q - 6 := by
      have hu := Finset.card_union_add_card_inter (L1 ∪ L2 ∪ L3) L4
      omega
    have hP6c : P6.card ≤ 6 := by
      refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
      refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
      refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
      refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
      refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
      exact (Finset.card_singleton _).le
    have hu : B.card ≤ (L1 ∪ L2 ∪ L3 ∪ L4).card + P6.card := Finset.card_union_le _ _
    omega
  · rintro S ⟨l, hl⟩
    obtain ⟨a, b, d, hab, hlin⟩ := coord_affineLine_linear_iff l
    have hB1 : ∀ y : K, (0, y) ∈ B := fun y ↦
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ y)))))
    have hB2 : ∀ x : K, (x, 0) ∈ B := fun x ↦
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ x)))))
    have hB3 : ∀ x : K, (x, 1 - x) ∈ B := fun x ↦
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_univ x))))
    have hB4 : ∀ x : K, (x, (3 : K)⁻¹ * (1 - 2 * x)) ∈ B := fun x ↦
      Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_univ x)))
    have hP1 : ((1 : K), (-1 : K)) ∈ B := Finset.mem_union_right _ (by simp [P6])
    have hP2 : ((2 : K), -(3 : K)⁻¹) ∈ B := Finset.mem_union_right _ (by simp [P6])
    have hP3 : ((2 : K)⁻¹, -((2 * 3 : K)⁻¹)) ∈ B := Finset.mem_union_right _ (by simp [P6])
    have hP4 : ((1 : K), -(2 : K)⁻¹) ∈ B := Finset.mem_union_right _ (by simp [P6])
    have hP5 : (-3 * (2 : K)⁻¹, (1 : K)) ∈ B := Finset.mem_union_right _ (by simp [P6])
    have hP6 : ((2 : K)⁻¹, (3 : K)⁻¹) ∈ B := Finset.mem_union_right _ (by simp [P6])
    have h3m : ∀ {p₁ p₂ p₃ : K × K},
        a * p₁.1 + b * p₁.2 = d → a * p₂.1 + b * p₂.2 = d → a * p₃.1 + b * p₃.2 = d →
        p₁ ∈ B → p₂ ∈ B → p₃ ∈ B → p₁ ≠ p₂ → p₁ ≠ p₃ → p₂ ≠ p₃ → 3 ≤ (S ∩ B).card := by
      intro p₁ p₂ p₃ h1 h2m h3m' hp1B hp2B hp3B h12 h13 h23
      have hsub : {p₁, p₂, p₃} ⊆ S ∩ B := fun z hz ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact Finset.mem_inter.mpr ⟨(hl _).mpr ((hlin _).mpr h1), hp1B⟩
        · exact Finset.mem_inter.mpr ⟨(hl _).mpr ((hlin _).mpr h2m), hp2B⟩
        · exact Finset.mem_inter.mpr ⟨(hl _).mpr ((hlin _).mpr h3m'), hp3B⟩
      have hc : ({p₁, p₂, p₃} : Finset (K × K)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
          Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
      exact hc ▸ Finset.card_le_card hsub
    by_cases hb0 : b = 0
    · have ha0 : a ≠ 0 := hab.elim id fun h ↦ absurd hb0 h
      set c := d * a⁻¹
      have hca : a * c = d := by dsimp only [c]; field_simp
      by_cases hc1 : c = 1
      · have hda : d = a := by rw [← hca, hc1, mul_one]
        refine h3m (p₁ := (1, 0)) (p₂ := (1, -(3 : K)⁻¹)) (p₃ := (1, -1))
          (by rw [hb0]; ring_nf; exact hda.symm) (by rw [hb0]; ring_nf; exact hda.symm)
          (by rw [hb0]; ring_nf; exact hda.symm)
          (hB2 1) (by convert hB4 1 using 2; field_simp; ring) hP1
          (fun h ↦ h10 (by
            have hs := congrArg Prod.snd h; dsimp only at hs; field_simp at hs
            linear_combination hs))
          (fun h ↦ h10 (by linear_combination (congrArg Prod.snd h)))
          (fun h ↦ h2 (by
            have hs := congrArg Prod.snd h; dsimp only at hs; field_simp at hs
            linear_combination hs))
      · by_cases hc2i : c = (2 : K)⁻¹
        · have hda : a * (2 : K)⁻¹ = d := hc2i ▸ hca
          refine h3m (p₁ := ((2 : K)⁻¹, 0)) (p₂ := ((2 : K)⁻¹, 1 - (2 : K)⁻¹))
            (p₃ := ((2 : K)⁻¹, (3 : K)⁻¹))
            (by rw [hb0, zero_mul, add_zero]; exact hda)
            (by rw [hb0, zero_mul, add_zero]; exact hda)
            (by rw [hb0, zero_mul, add_zero]; exact hda) (hB2 _) (hB3 _) hP6
            (fun h ↦ h01 (by
              have hs := congrArg Prod.snd h; dsimp only at hs; field_simp at hs
              linear_combination hs))
            (fun h ↦ h01 (by
              have hs := congrArg Prod.snd h; dsimp only at hs; field_simp at hs
              linear_combination hs))
            (fun h ↦ h10 (by
              have hs := congrArg Prod.snd h; dsimp only at hs; field_simp at hs
              linear_combination hs))
        · by_cases hc2 : c = 2
          · have hda : a * 2 = d := hc2 ▸ hca
            refine h3m (p₁ := (2, 0)) (p₂ := (2, -1)) (p₃ := (2, -(3 : K)⁻¹))
              (by rw [hb0, zero_mul, add_zero]; exact hda)
              (by rw [hb0, zero_mul, add_zero]; exact hda)
              (by rw [hb0, zero_mul, add_zero]; exact hda)
              (hB2 2) (by convert hB3 2 using 2; ring) hP2
              (fun h ↦ h10 (by linear_combination (congrArg Prod.snd h)))
              (fun h ↦ h10 (by
                have hs := congrArg Prod.snd h; dsimp only at hs; field_simp at hs
                linear_combination hs))
              (fun h ↦ h2 (by
                have hs := congrArg Prod.snd h; dsimp only at hs; field_simp at hs
                linear_combination -hs))
          · refine h3m (p₁ := (c, 0)) (p₂ := (c, 1 - c)) (p₃ := (c, (3 : K)⁻¹ * (1 - 2 * c)))
              (by rw [hb0, zero_mul, add_zero]; exact hca)
              (by rw [hb0, zero_mul, add_zero]; exact hca)
              (by rw [hb0, zero_mul, add_zero]; exact hca)
              (hB2 c) (hB3 c) (hB4 c)
              (fun h ↦ hc1 (by linear_combination (congrArg Prod.snd h)))
              (fun h ↦ hc2i (by
                have hs := congrArg Prod.snd h; dsimp only at hs; field_simp at hs
                exact eq_inv_of_mul_eq_one_right (by linear_combination hs)))
              (fun h ↦ hc2 (by
                have hs := congrArg Prod.snd h; dsimp only at hs; field_simp at hs
                linear_combination -hs))
    · by_cases ha0 : a = 0
      · set c := d * b⁻¹
        have hcb : b * c = d := by dsimp only [c]; field_simp
        by_cases hc1 : c = 1
        · have hdb : b = d := by rw [← hcb, hc1, mul_one]
          refine h3m (p₁ := (0, 1)) (p₂ := (-1, 1)) (p₃ := (-3 * (2 : K)⁻¹, 1))
            (by rw [ha0, zero_mul, zero_add, mul_one]; exact hdb)
            (by rw [ha0, zero_mul, zero_add, mul_one]; exact hdb)
            (by rw [ha0, zero_mul, zero_add, mul_one]; exact hdb)
            (hB1 1) (by convert hB4 (-1) using 2; field_simp; ring) hP5
            (fun h ↦ h10 (by linear_combination (congrArg Prod.fst h)))
            (fun h ↦ h3 (by
              have hs := congrArg Prod.fst h; dsimp only at hs; field_simp at hs
              linear_combination hs))
            (fun h ↦ h10 (by
              have hs := congrArg Prod.fst h; dsimp only at hs; field_simp at hs
              linear_combination hs))
        · by_cases hc3i : c = (3 : K)⁻¹
          · have hdb : b * (3 : K)⁻¹ = d := hc3i ▸ hcb
            refine h3m (p₁ := (0, (3 : K)⁻¹)) (p₂ := (1 - (3 : K)⁻¹, (3 : K)⁻¹))
              (p₃ := ((2 : K)⁻¹, (3 : K)⁻¹))
              (by rw [ha0, zero_mul, zero_add]; exact hdb)
              (by rw [ha0, zero_mul, zero_add]; exact hdb)
              (by rw [ha0, zero_mul, zero_add]; exact hdb) (hB1 _)
              (by convert hB3 (1 - (3 : K)⁻¹) using 2; ring) hP6
              (fun h ↦ h2 (by
                have hs := congrArg Prod.fst h; dsimp only at hs; field_simp at hs
                linear_combination -hs))
              (fun h ↦ h01 (by
                have hs := congrArg Prod.fst h; dsimp only at hs; field_simp at hs
                linear_combination hs))
              (fun h ↦ h10 (by
                have hs := congrArg Prod.fst h; dsimp only at hs; field_simp at hs
                linear_combination hs))
          · by_cases hcm1 : c = -1
            · have hdb : -b = d := by rw [← hcb, hcm1]; ring
              refine h3m (p₁ := (0, -1)) (p₂ := (2, -1)) (p₃ := (1, -1))
                (by rw [ha0]; ring_nf; exact hdb) (by rw [ha0]; ring_nf; exact hdb)
                (by rw [ha0]; ring_nf; exact hdb)
                (hB1 (-1)) (by convert hB3 2 using 2; ring) hP1
                (fun h ↦ h2 (congrArg Prod.fst h).symm)
                (fun h ↦ h01 (congrArg Prod.fst h))
                (fun h ↦ h10 (by linear_combination (congrArg Prod.fst h)))
            · refine h3m (p₁ := (0, c)) (p₂ := (1 - c, c)) (p₃ := ((2 : K)⁻¹ * (1 - 3 * c), c))
                (by rw [ha0, zero_mul, zero_add]; exact hcb)
                (by rw [ha0, zero_mul, zero_add]; exact hcb)
                (by rw [ha0, zero_mul, zero_add]; exact hcb)
                (hB1 c) (by convert hB3 (1 - c) using 2; ring)
                (by convert hB4 ((2 : K)⁻¹ * (1 - 3 * c)) using 2; field_simp; ring)
                (fun h ↦ hc1 (by linear_combination (congrArg Prod.fst h)))
                (fun h ↦ hc3i (by
                  have hs := congrArg Prod.fst h; dsimp only at hs; field_simp at hs
                  exact eq_inv_of_mul_eq_one_right (by linear_combination hs)))
                (fun h ↦ hcm1 (by
                  have hs := congrArg Prod.fst h; dsimp only at hs; field_simp at hs
                  linear_combination hs))
      · by_cases hab_eq : a = b
        · set c := d * a⁻¹
          have hca : a * c = d := by dsimp only [c]; field_simp
          by_cases hc0 : c = 0
          · have hd0 : d = 0 := by rw [← hca, hc0, mul_zero]
            refine h3m (p₁ := (0, 0)) (p₂ := (-1, 1)) (p₃ := (1, -1))
              (by rw [hab_eq, hd0]; ring) (by rw [hab_eq, hd0]; ring) (by rw [hab_eq, hd0]; ring)
              (hB1 0) (by convert hB4 (-1) using 2; field_simp; ring) hP1
              (fun h ↦ h10 (by linear_combination (congrArg Prod.fst h)))
              (fun h ↦ h01 (congrArg Prod.fst h))
              (fun h ↦ h2 (by linear_combination -(congrArg Prod.fst h)))
          · by_cases hc3i : c = (3 : K)⁻¹
            · have hda : a * (3 : K)⁻¹ = d := hc3i ▸ hca
              have hrP3 : a * (2 : K)⁻¹ + b * (-((2 * 3 : K)⁻¹)) = d := by
                rw [← hab_eq, ← hda]; field_simp; ring
              refine h3m (p₁ := (0, (3 : K)⁻¹)) (p₂ := ((3 : K)⁻¹, 0))
                (p₃ := ((2 : K)⁻¹, -((2 * 3 : K)⁻¹)))
                (by rw [← hab_eq, mul_zero, zero_add]; exact hda)
                (by rw [mul_zero, add_zero]; exact hda) hrP3 (hB1 _) (hB2 _) hP3
                (fun h ↦ h01 (by
                  have hs := congrArg Prod.fst h; dsimp only at hs; field_simp at hs
                  linear_combination hs))
                (fun h ↦ h01 (by
                  have hs := congrArg Prod.fst h; dsimp only at hs; field_simp at hs
                  linear_combination hs))
                (fun h ↦ h10 (by
                  have hs := congrArg Prod.fst h; dsimp only at hs; field_simp at hs
                  linear_combination -hs))
            · by_cases hc2i : c = (2 : K)⁻¹
              · have hda : a * (2 : K)⁻¹ = d := hc2i ▸ hca
                refine h3m (p₁ := (0, (2 : K)⁻¹)) (p₂ := ((2 : K)⁻¹, 0)) (p₃ := (1, -(2 : K)⁻¹))
                  (by rw [← hab_eq, mul_zero, zero_add]; exact hda)
                  (by rw [mul_zero, add_zero]; exact hda)
                  (by rw [← hab_eq, ← hda]; field_simp; ring) (hB1 _) (hB2 _) hP4
                  (fun h ↦ h01 (by
                    have hs := congrArg Prod.fst h; dsimp only at hs; field_simp at hs
                    linear_combination hs))
                  (fun h ↦ h01 (congrArg Prod.fst h))
                  (fun h ↦ h10 (by
                    have hs := congrArg Prod.fst h; dsimp only at hs; field_simp at hs
                    linear_combination -hs))
              · refine h3m (p₁ := (0, c)) (p₂ := (c, 0)) (p₃ := (3 * c - 1, 1 - 2 * c))
                  (by rw [← hab_eq, mul_zero, zero_add]; exact hca)
                  (by rw [mul_zero, add_zero]; exact hca)
                  (by rw [← hab_eq, ← hca]; ring)
                  (hB1 c) (hB2 c) (by convert hB4 (3 * c - 1) using 2; field_simp; ring)
                  (fun h ↦ hc0 (congrArg Prod.fst h).symm)
                  (fun h ↦ hc3i (by
                    have hs := congrArg Prod.fst h; dsimp only at hs; field_simp
                    linear_combination -hs))
                  (fun h ↦ hc2i (by
                    have hs := congrArg Prod.snd h; dsimp only at hs; field_simp
                    linear_combination hs))
        · by_cases h32 : 3 * a = 2 * b
          · set c := 2 * d * a⁻¹
            have hca : a * c = 2 * d := by dsimp only [c]; field_simp
            have hmem : ∀ x y : K, 2 * x + 3 * y = c → a * x + b * y = d := fun x y hxy ↦
              mul_left_cancel₀ h2 (by linear_combination a * hxy - y * h32 + hca)
            by_cases hc0 : c = 0
            · refine h3m (p₁ := (0, 0)) (p₂ := (3, -2)) (p₃ := (-3 * (2 : K)⁻¹, 1))
                (hmem _ _ (by rw [hc0]; ring)) (hmem _ _ (by rw [hc0]; ring))
                (hmem _ _ (by rw [hc0]; field_simp; ring))
                (hB1 0) (by convert hB3 3 using 2; ring) hP5
                (fun h ↦ h2 (by linear_combination (congrArg Prod.snd h)))
                (fun h ↦ h01 (congrArg Prod.snd h))
                (fun h ↦ h3 (by linear_combination -(congrArg Prod.snd h)))
            · by_cases hc3 : c = 3
              · refine h3m (p₁ := (0, 1)) (p₂ := (3 * (2 : K)⁻¹, 0)) (p₃ := (2, -(3 : K)⁻¹))
                  (hmem _ _ (by rw [hc3]; ring)) (hmem _ _ (by rw [hc3]; field_simp; ring))
                  (hmem _ _ (by rw [hc3]; field_simp; ring))
                  (hB1 1) (hB2 _) hP2
                  (fun h ↦ h3 (by
                    have hs := congrArg Prod.fst h; dsimp only at hs; field_simp at hs
                    linear_combination -hs))
                  (fun h ↦ h2 (congrArg Prod.fst h).symm)
                  (fun h ↦ h10 (by
                    have hs := congrArg Prod.fst h; dsimp only at hs; field_simp at hs
                    linear_combination -hs))
              · by_cases hc2 : c = 2
                · refine h3m (p₁ := (0, 2 * (3 : K)⁻¹)) (p₂ := (1, 0))
                    (p₃ := ((2 : K)⁻¹, (3 : K)⁻¹))
                    (hmem _ _ (by rw [hc2]; field_simp; ring))
                    (hmem _ _ (by rw [hc2]; ring))
                    (hmem _ _ (by rw [hc2]; field_simp; ring))
                    (hB1 _) (hB2 1) hP6
                    (fun h ↦ h01 (congrArg Prod.fst h))
                    (fun h ↦ h01 (by
                      have hs := congrArg Prod.fst h; dsimp only at hs; field_simp at hs
                      linear_combination hs))
                    (fun h ↦ h10 (by
                      have hs := congrArg Prod.fst h; dsimp only at hs; field_simp at hs
                      linear_combination hs))
                · refine h3m (p₁ := (0, (3 : K)⁻¹ * c)) (p₂ := ((2 : K)⁻¹ * c, 0))
                    (p₃ := (3 - c, c - 2))
                    (hmem _ _ (by field_simp; ring))
                    (hmem _ _ (by field_simp; ring))
                    (hmem _ _ (by ring))
                    (hB1 _) (hB2 _) (by convert hB3 (3 - c) using 2; ring)
                    (fun h ↦ hc0 (by
                      have hs := congrArg Prod.fst h; dsimp only at hs; field_simp at hs
                      linear_combination -hs))
                    (fun h ↦ hc3 (by linear_combination (congrArg Prod.fst h)))
                    (fun h ↦ hc2 (by linear_combination -(congrArg Prod.snd h)))
          · have hab' : a - b ≠ 0 := sub_ne_zero.mpr hab_eq
            have h32' : 3 * a - 2 * b ≠ 0 := sub_ne_zero.mpr h32
            let q1 : K × K := (0, d * b⁻¹)
            let q2 : K × K := (d * a⁻¹, 0)
            let q3 : K × K := ((d - b) * (a - b)⁻¹, (a - d) * (a - b)⁻¹)
            let q4 : K × K := ((3 * d - b) * (3 * a - 2 * b)⁻¹, (a - 2 * d) * (3 * a - 2 * b)⁻¹)
            have hq1S : a * q1.1 + b * q1.2 = d := by dsimp only [q1]; field_simp; ring
            have hq2S : a * q2.1 + b * q2.2 = d := by dsimp only [q2]; field_simp; ring
            have hq3S : a * q3.1 + b * q3.2 = d := by dsimp only [q3]; field_simp; ring
            have hq4S : a * q4.1 + b * q4.2 = d := by
              refine mul_left_cancel₀ h32' ?_
              calc (3 * a - 2 * b) * (a * q4.1 + b * q4.2)
                  = a * (3 * d - b) * ((3 * a - 2 * b) * (3 * a - 2 * b)⁻¹) +
                      b * (a - 2 * d) * ((3 * a - 2 * b) * (3 * a - 2 * b)⁻¹) := by
                    dsimp only [q4]; ring
                _ = (3 * a - 2 * b) * d := by rw [mul_inv_cancel₀ h32']; ring
            have hq3L : q3.2 = 1 - q3.1 := by dsimp only [q3]; field_simp; ring
            have hq4L : q4.2 = (3 : K)⁻¹ * (1 - 2 * q4.1) := by
              refine mul_left_cancel₀ h3 (mul_left_cancel₀ h32' ?_)
              calc (3 * a - 2 * b) * (3 * q4.2)
                  = 3 * (a - 2 * d) * ((3 * a - 2 * b) * (3 * a - 2 * b)⁻¹) := by
                    dsimp only [q4]; ring
                _ = (3 * a - 2 * b) * 1 -
                      2 * (3 * d - b) * ((3 * a - 2 * b) * (3 * a - 2 * b)⁻¹) := by
                    rw [mul_inv_cancel₀ h32']; ring
                _ = (3 * a - 2 * b) * (3 * ((3 : K)⁻¹ * (1 - 2 * q4.1))) := by
                    dsimp only [q4]
                    rw [← mul_assoc (3 : K), mul_inv_cancel₀ h3, one_mul]
                    ring
            have hq1B : q1 ∈ B := hB1 _
            have hq2B : q2 ∈ B := hB2 _
            have hq3B : q3 ∈ B := by
              rw [show q3 = (q3.1, 1 - q3.1) from Prod.ext rfl hq3L]; exact hB3 q3.1
            have hq4B : q4 ∈ B := by
              rw [show q4 = (q4.1, (3 : K)⁻¹ * (1 - 2 * q4.1)) from Prod.ext rfl hq4L]
              exact hB4 q4.1
            by_cases h12 : q1 = q2
            · have hd0 : d = 0 := by
                have hb_zero := congrArg Prod.snd h12; dsimp only [q1, q2] at hb_zero
                field_simp at hb_zero; linear_combination hb_zero
              have hq1_zero : q1 = (0, 0) := by simp [q1, hd0]
              have h31 : q1 ≠ q3 := fun h ↦ by
                have h3' := h ▸ hq3L; rw [hq1_zero] at h3'; dsimp only at h3'
                exact h01 (by linear_combination h3')
              have h41 : q1 ≠ q4 := fun h ↦ by
                have h4' := h ▸ hq4L; rw [hq1_zero] at h4'; dsimp only at h4'
                field_simp at h4'; exact h01 (by linear_combination h4')
              by_cases h34 : q3 = q4
              · have hq3x : q3.1 = 2 := by
                  have hlin4 := hq3L.symm.trans (h34 ▸ hq4L)
                  field_simp at hlin4; linear_combination -hlin4
                have hq3_eq : q3 = (2, -1) := Prod.ext hq3x (by rw [hq3L, hq3x]; ring)
                have h2ab : 2 * a - b = 0 := by
                  rw [hq3_eq] at hq3S; dsimp only at hq3S; linear_combination hq3S + hd0
                exact h3m hq1S hq3S (by rw [hd0]; field_simp; linear_combination h2ab)
                  hq1B hq3B hP4 h31
                  (by rw [hq1_zero]; exact fun h ↦ h01 (congrArg Prod.fst h))
                  (by rw [hq3_eq]; exact fun h ↦ h10 (by linear_combination (congrArg Prod.fst h)))
              · exact h3m hq1S hq3S hq4S hq1B hq3B hq4B h31 h41 h34
            · by_cases h13 : q1 = q3
              · have hq1_01 : q1 = (0, 1) := Prod.ext rfl (by
                  have h3' := h13 ▸ hq3L; dsimp only [q1] at h3' ⊢; rw [sub_zero] at h3'; exact h3')
                have hdb : d = b := by
                  rw [hq1_01] at hq1S; dsimp only at hq1S; linear_combination -hq1S
                have h41 : q1 ≠ q4 := fun h ↦ by
                  have h4' := h ▸ hq4L; rw [hq1_01] at h4'; dsimp only at h4'
                  field_simp at h4'; exact h2 (by linear_combination h4')
                by_cases h24 : q2 = q4
                · have h0 : q2.2 = (3 : K)⁻¹ * (1 - 2 * q2.1) := h24 ▸ hq4L
                  dsimp only [q2] at h0
                  have h0' : 1 - 2 * (d * a⁻¹) = 0 :=
                    mul_left_cancel₀ (inv_ne_zero h3) (by rw [mul_zero]; exact h0.symm)
                  have hq2x : q2.1 = (2 : K)⁻¹ :=
                    eq_inv_of_mul_eq_one_right (by dsimp only [q2]; linear_combination -h0')
                  have hq2_eq : q2 = ((2 : K)⁻¹, 0) := Prod.ext hq2x rfl
                  have ha2b : a * (2 : K)⁻¹ = b := by
                    rw [hq2_eq] at hq2S; dsimp only at hq2S; linear_combination hq2S + hdb
                  have hrS : a * 1 + b * (-1) = d := by
                    rw [hdb]; field_simp at ha2b ⊢; linear_combination ha2b
                  exact h3m hq1S hq2S hrS hq1B hq2B hP1 h12
                    (by rw [hq1_01]; exact fun h ↦ h01 (congrArg Prod.fst h))
                    (by
                      rw [hq2_eq]
                      exact fun h ↦ h10 (by linear_combination (congrArg Prod.snd h)))
                · exact h3m hq1S hq2S hq4S hq1B hq2B hq4B h12 h41 h24
              · by_cases h23 : q2 = q3
                · have hq2_10 : q2 = (1, 0) := Prod.ext (by
                    have hlin3 := h23 ▸ hq3L; dsimp only [q2] at hlin3 ⊢
                    linear_combination hlin3) rfl
                  have hda : d = a := by
                    rw [hq2_10] at hq2S; dsimp only at hq2S; linear_combination -hq2S
                  have h42 : q2 ≠ q4 := fun h ↦ by
                    have h4' := h ▸ hq4L; rw [hq2_10] at h4'; dsimp only at h4'
                    field_simp at h4'; exact h10 (by linear_combination h4')
                  by_cases h14 : q1 = q4
                  · have hq1y : q1.2 = (3 : K)⁻¹ := by
                      have h4' := h14 ▸ hq4L; dsimp only [q1] at h4' ⊢
                      rw [mul_zero, sub_zero, mul_one] at h4'; exact h4'
                    have hq1_eq : q1 = (0, (3 : K)⁻¹) := Prod.ext rfl hq1y
                    have hb3a : b * (3 : K)⁻¹ = a := by
                      rw [hq1_eq] at hq1S; dsimp only at hq1S; linear_combination hq1S + hda
                    have hrS : a * 2 + b * -(3 : K)⁻¹ = d := by
                      rw [hda]; field_simp at hb3a ⊢; linear_combination -hb3a
                    exact h3m hq1S hq2S hrS hq1B hq2B hP2 h12
                      (by rw [hq1_eq]; exact fun h ↦ h2 (congrArg Prod.fst h).symm)
                      (by
                        rw [hq2_10]
                        exact fun h ↦ h10 (by linear_combination -(congrArg Prod.fst h)))
                  · exact h3m hq1S hq2S hq4S hq1B hq2B hq4B h12 h14 h42
                · exact h3m hq1S hq2S hq3S hq1B hq2B hq3B h12 h13 h23

/-- Over any finite field `K` of cardinality at least `5` (in any characteristic), there exists a
`3`-blocking set `B ⊆ K × K` of cardinality at most `4 * Fintype.card K`. -/
theorem coord_four_blocking_bound {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq5 : 5 ≤ Fintype.card K) :
    ∃ B : Finset (K × K), B.card ≤ 4 * Fintype.card K ∧
      ∀ S : Finset (K × K),
        (∃ l : Configuration.AffinePlaneLine K, ∀ p : K × K, p ∈ S ↔ p ∈ l) →
        3 ≤ (S ∩ B).card := by
  by_cases h2 : (2 : K) = 0
  · exact coord_four_blocking_bound_char2 h2 hq5
  · by_cases h3 : (3 : K) = 0
    · exact coord_four_blocking_bound_char3 h3 hq5
    · exact coord_four_blocking_bound_char_ne23 h2 h3

end Papers.arxiv_2403_05677
