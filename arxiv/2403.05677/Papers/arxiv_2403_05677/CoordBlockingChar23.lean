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

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Characteristic 2 and 3 Coordinate `3`-Blocking Sets

Helper module proving the existence of `3`-blocking sets of size at most `4 * Fintype.card K` in
`K × K` when `(2 : K) = 0` or `(3 : K) = 0` and `5 ≤ Fintype.card K`.
-/

public section

namespace Papers.arxiv_2403_05677

private lemma coord_affineLine_collinear' {K : Type*} [Field K]
    {l : Configuration.AffinePlaneLine K} {p₁ p₂ p : K × K}
    (h12 : p₁ ≠ p₂) (hp1 : p₁ ∈ l) (hp2 : p₂ ∈ l) (hp : p ∈ l) :
    ∃ c : K, c • (p₂ - p₁) = p - p₁ := by
  let m : AffineSubspace K (K × K) := AffineSubspace.mk' p₁ (Submodule.span K {p₂ - p₁})
  have hm_dir : Module.finrank K m.direction = 1 := by
    rw [AffineSubspace.direction_mk']
    exact finrank_span_singleton (sub_ne_zero.mpr h12.symm)
  let m' : Configuration.AffinePlaneLine K := ⟨m, hm_dir⟩
  have hm1 : p₁ ∈ m' := by change p₁ ∈ m; exact AffineSubspace.self_mem_mk' p₁ _
  have hm2 : p₂ ∈ m' := by
    change p₂ ∈ m; rw [AffineSubspace.mem_mk', vsub_eq_sub]; exact Submodule.subset_span rfl
  have hl_eq : l = m' :=
    (Configuration.AffinePlane.existsUnique_line (L := Configuration.AffinePlaneLine K)
      h12).unique ⟨hp1, hp2⟩ ⟨hm1, hm2⟩
  have hpm : p ∈ m := by change p ∈ (m' : Configuration.AffinePlaneLine K); exact hl_eq ▸ hp
  rw [AffineSubspace.mem_mk', vsub_eq_sub] at hpm
  exact Submodule.mem_span_singleton.mp hpm

lemma coord_affineLine_linear_iff {K : Type*} [Field K]
    (l : Configuration.AffinePlaneLine K) :
    ∃ a b d : K, (a ≠ 0 ∨ b ≠ 0) ∧
      ∀ p : K × K, p ∈ l ↔ a * p.1 + b * p.2 = d := by
  obtain ⟨p₁, p₂, h12, hp1, hp2⟩ := Configuration.AffinePlane.exists_pair_mem_line l
  let a : K := -(p₂.2 - p₁.2)
  let b : K := p₂.1 - p₁.1
  let d : K := a * p₁.1 + b * p₁.2
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h0
    push Not at h0
    exact h12 (Prod.ext (sub_eq_zero.mp h0.2).symm (sub_eq_zero.mp (neg_eq_zero.mp h0.1)).symm)
  refine ⟨a, b, d, hab, fun p ↦ ⟨fun hp ↦ ?_, fun hlin ↦ ?_⟩⟩
  · obtain ⟨c, hc⟩ := coord_affineLine_collinear' h12 hp1 hp2 hp
    have hx : p.1 = p₁.1 + c * (p₂.1 - p₁.1) := eq_add_of_sub_eq' (congrArg Prod.fst hc).symm
    have hy : p.2 = p₁.2 + c * (p₂.2 - p₁.2) := eq_add_of_sub_eq' (congrArg Prod.snd hc).symm
    dsimp only [a, b, d]; rw [hx, hy]; ring
  · let m : AffineSubspace K (K × K) := AffineSubspace.mk' p₁ (Submodule.span K {p₂ - p₁})
    have hm_dir : Module.finrank K m.direction = 1 := by
      rw [AffineSubspace.direction_mk']; exact finrank_span_singleton (sub_ne_zero.mpr h12.symm)
    let m' : Configuration.AffinePlaneLine K := ⟨m, hm_dir⟩
    have hm1 : p₁ ∈ m' := by change p₁ ∈ m; exact AffineSubspace.self_mem_mk' p₁ _
    have hm2 : p₂ ∈ m' := by
      change p₂ ∈ m; rw [AffineSubspace.mem_mk', vsub_eq_sub]; exact Submodule.subset_span rfl
    have hl_eq : l = m' :=
      (Configuration.AffinePlane.existsUnique_line (L := Configuration.AffinePlaneLine K)
        h12).unique ⟨hp1, hp2⟩ ⟨hm1, hm2⟩
    rw [hl_eq]
    change p ∈ m
    rw [AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_span_singleton]
    have hzero : a * (p.1 - p₁.1) + b * (p.2 - p₁.2) = 0 := by
      dsimp only [d] at hlin; linear_combination hlin
    have ha' : p₂.2 - p₁.2 = -a := by dsimp only [a]; ring
    rcases hab with ha | hb
    · refine ⟨(p.2 - p₁.2) * (-a)⁻¹, Prod.ext ?_ ?_⟩
      · change (p.2 - p₁.2) * (-a)⁻¹ * b = p.1 - p₁.1
        have hmul : a * ((p.2 - p₁.2) * (-a)⁻¹ * b) = a * (p.1 - p₁.1) := by
          have ha_ne : -a ≠ 0 := neg_ne_zero.mpr ha
          calc a * ((p.2 - p₁.2) * (-a)⁻¹ * b)
              = ((-a) * (-a)⁻¹) * (-(b * (p.2 - p₁.2))) := by ring
            _ = a * (p.1 - p₁.1) := by rw [mul_inv_cancel₀ ha_ne]; linear_combination -hzero
        exact mul_left_cancel₀ ha hmul
      · change (p.2 - p₁.2) * (-a)⁻¹ * (p₂.2 - p₁.2) = p.2 - p₁.2
        rw [ha', mul_assoc, inv_mul_cancel₀ (neg_ne_zero.mpr ha), mul_one]
    · refine ⟨(p.1 - p₁.1) * b⁻¹, Prod.ext ?_ ?_⟩
      · change (p.1 - p₁.1) * b⁻¹ * b = p.1 - p₁.1
        rw [mul_assoc, inv_mul_cancel₀ hb, mul_one]
      · change (p.1 - p₁.1) * b⁻¹ * (p₂.2 - p₁.2) = p.2 - p₁.2
        have hmul : b * ((p.1 - p₁.1) * b⁻¹ * (p₂.2 - p₁.2)) = b * (p.2 - p₁.2) := by
          calc b * ((p.1 - p₁.1) * b⁻¹ * (p₂.2 - p₁.2))
              = (b * b⁻¹) * (-(a * (p.1 - p₁.1))) := by rw [ha']; ring
            _ = b * (p.2 - p₁.2) := by rw [mul_inv_cancel₀ hb]; linear_combination -hzero
        exact mul_left_cancel₀ hb hmul

private lemma quad_filter_card_le_two {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (c1 c0 : K) :
    (Finset.univ.filter fun x : K ↦ x ^ 2 + c1 * x + c0 = 0).card ≤ 2 := by
  set R := Finset.univ.filter fun x : K ↦ x ^ 2 + c1 * x + c0 = 0
  by_cases hne : R.Nonempty
  · obtain ⟨x, hx⟩ := hne
    have hx0 : x ^ 2 + c1 * x + c0 = 0 := (Finset.mem_filter.mp hx).2
    have hsub : R ⊆ ({x, -x - c1} : Finset K) := by
      intro y hy
      have hy0 : y ^ 2 + c1 * y + c0 = 0 := (Finset.mem_filter.mp hy).2
      have hfac : (y - x) * (y + x + c1) = 0 := by linear_combination hy0 - hx0
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact Finset.mem_insert.mpr (Or.inl (sub_eq_zero.mp h1))
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (by linear_combination h2)))
    exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; omega

lemma coord_four_blocking_bound_char2 {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (h2 : (2 : K) = 0) (hq5 : 5 ≤ Fintype.card K) :
    ∃ B : Finset (K × K), B.card ≤ 4 * Fintype.card K ∧
      ∀ S : Finset (K × K),
        (∃ l : Configuration.AffinePlaneLine K, ∀ p : K × K, p ∈ S ↔ p ∈ l) →
        3 ≤ (S ∩ B).card := by
  set q := Fintype.card K
  have h01 : (0 : K) ≠ 1 := zero_ne_one
  have h10 : (1 : K) ≠ 0 := one_ne_zero
  let bad : Finset K := ({0, 1} : Finset K) ∪ (Finset.univ.filter fun x : K ↦ x ^ 2 + x + 1 = 0)
  have hbad_card : bad.card ≤ 4 := by
    have h12 : ({0, 1} : Finset K).card ≤ 2 := Finset.card_le_two
    have hq2 := quad_filter_card_le_two (K := K) 1 1
    have hle : bad.card ≤ ({0, 1} : Finset K).card +
        (Finset.univ.filter fun x : K ↦ x ^ 2 + x + 1 = 0).card := Finset.card_union_le _ _
    have hq2' : (Finset.univ.filter fun x : K ↦ x ^ 2 + x + 1 = 0).card ≤ 2 := by
      simpa [one_mul] using hq2
    omega
  have hex : (Finset.univ \ bad).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    omega
  obtain ⟨r0, hr0⟩ := hex
  have hr0_not : r0 ∉ bad := (Finset.mem_sdiff.mp hr0).2
  have hr0_0 : r0 ≠ 0 := fun h ↦ hr0_not (Finset.mem_union_left _ (by simp [h]))
  have hr0_1 : r0 ≠ 1 := fun h ↦ hr0_not (Finset.mem_union_left _ (by simp [h]))
  have hD : r0 ^ 2 + r0 + 1 ≠ 0 := fun h ↦ hr0_not (Finset.mem_union_right _ (by simp [h]))
  set s0 : K := r0 + 1
  set D : K := r0 ^ 2 + r0 + 1
  have hs0_0 : s0 ≠ 0 := fun h ↦ hr0_1 (by dsimp only [s0] at h; linear_combination h - h2)
  have hs0_1 : s0 ≠ 1 := fun h ↦ hr0_0 (by dsimp only [s0] at h; linear_combination h)
  have hrs_ne : r0 ≠ s0 := fun h ↦ h10 (by dsimp only [s0] at h; linear_combination -h)
  have hchar2_add : ∀ x : K, x + x = 0 := fun x ↦ by linear_combination x * h2
  have hchar2_neg : ∀ x : K, -x = x := fun x ↦ by linear_combination -x * h2
  let L1 : Finset (K × K) := Finset.univ.image fun y : K ↦ (0, y)
  let L2 : Finset (K × K) := Finset.univ.image fun x : K ↦ (x, 0)
  let L3 : Finset (K × K) := Finset.univ.image fun x : K ↦ (x, 1 - x)
  let L4 : Finset (K × K) := Finset.univ.image fun x : K ↦ (x, s0⁻¹ * (1 - r0 * x))
  let P6 : Finset (K × K) :=
    {(r0 * D⁻¹, s0 * D⁻¹), (1, s0⁻¹), (r0⁻¹, 1), (s0, s0), (r0, r0 + s0⁻¹), (r0⁻¹ * s0, 1)}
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
      let p1 : K × K := (0, s0⁻¹)
      let p2 : K × K := (r0⁻¹, 0)
      let p3 : K × K := (r0, s0)
      have hp1 : p1 ∈ (L1 ∪ L2 ∪ L3) ∩ L4 := Finset.mem_inter.mpr
        ⟨Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_univ _))),
         Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp [p1]⟩⟩
      have hp2 : p2 ∈ (L1 ∪ L2 ∪ L3) ∩ L4 := Finset.mem_inter.mpr
        ⟨Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_univ _))),
         Finset.mem_image.mpr ⟨r0⁻¹, Finset.mem_univ _,
          Prod.ext rfl (by dsimp only [p2]; field_simp; ring)⟩⟩
      have hp3 : p3 ∈ (L1 ∪ L2 ∪ L3) ∩ L4 := Finset.mem_inter.mpr
        ⟨Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨r0, Finset.mem_univ _, Prod.ext rfl (by
            dsimp only [p3, s0]; linear_combination -r0 * h2)⟩),
         Finset.mem_image.mpr ⟨r0, Finset.mem_univ _,
          Prod.ext rfl (by
            dsimp only [p3]
            rw [inv_mul_eq_iff_eq_mul₀ hs0_0]
            dsimp only [s0]; linear_combination -(r0 ^ 2 + r0) * h2)⟩⟩
      have hne12 : p1 ≠ p2 := fun h ↦ h10 (by
        have hx := congrArg Prod.fst h; dsimp only [p1, p2] at hx; field_simp at hx
        rw [zero_mul] at hx; exact hx.symm)
      have hne13 : p1 ≠ p3 := fun h ↦ hr0_0 (congrArg Prod.fst h).symm
      have hne23 : p2 ≠ p3 := fun h ↦ hs0_0 (congrArg Prod.snd h).symm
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
    have hB4 : ∀ x : K, (x, s0⁻¹ * (1 - r0 * x)) ∈ B := fun x ↦
      Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_univ x)))
    have hP1 : (r0 * D⁻¹, s0 * D⁻¹) ∈ B := Finset.mem_union_right _ (by simp [P6])
    have hP2 : ((1 : K), s0⁻¹) ∈ B := Finset.mem_union_right _ (by simp [P6])
    have hP3 : (r0⁻¹, (1 : K)) ∈ B := Finset.mem_union_right _ (by simp [P6])
    have hP4 : (s0, s0) ∈ B := Finset.mem_union_right _ (by simp [P6])
    have hP5 : (r0, r0 + s0⁻¹) ∈ B := Finset.mem_union_right _ (by simp [P6])
    have hP6 : (r0⁻¹ * s0, (1 : K)) ∈ B := Finset.mem_union_right _ (by simp [P6])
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
      by_cases hc0 : c = 0
      · have hd0 : d = 0 := by rw [← hca, hc0, mul_zero]
        refine h3m (p₁ := (0, 0)) (p₂ := (0, 1)) (p₃ := (0, r0))
          (by rw [hb0, hd0]; ring) (by rw [hb0, hd0]; ring) (by rw [hb0, hd0]; ring)
          (hB1 0) (hB1 1) (hB1 r0)
          (fun h ↦ h01 (congrArg Prod.snd h))
          (fun h ↦ hr0_0 (congrArg Prod.snd h).symm)
          (fun h ↦ hr0_1 (congrArg Prod.snd h).symm)
      · by_cases hc1 : c = 1
        · have hda : d = a := by rw [← hca, hc1, mul_one]
          refine h3m (p₁ := (1, 0)) (p₂ := (1, 1)) (p₃ := (1, s0⁻¹))
            (by rw [hb0, hda]; ring) (by rw [hb0, hda]; ring) (by rw [hb0, hda]; ring)
            (hB2 1) (by
              convert hB4 1 using 2
              rw [eq_comm, inv_mul_eq_iff_eq_mul₀ hs0_0]
              dsimp only [s0]; linear_combination -r0 * h2) hP2
            (fun h ↦ h01 (congrArg Prod.snd h))
            (fun h ↦ h10 (by
              have hs := congrArg Prod.snd h; dsimp only at hs; field_simp at hs
              rw [zero_mul] at hs; exact hs.symm))
            (fun h ↦ hs0_1 (by
              have hs := congrArg Prod.snd h; dsimp only at hs; field_simp at hs; exact hs))
        · by_cases hcr : c = r0⁻¹
          · have hda : a * r0⁻¹ = d := hcr ▸ hca
            refine h3m (p₁ := (r0⁻¹, 0)) (p₂ := (r0⁻¹, 1 - r0⁻¹)) (p₃ := (r0⁻¹, 1))
              (by rw [hb0, zero_mul, add_zero]; exact hda)
              (by rw [hb0, zero_mul, add_zero]; exact hda)
              (by rw [hb0, zero_mul, add_zero]; exact hda)
              (hB2 _) (hB3 _) hP3
              (fun h ↦ hr0_1 (by
                have hs := congrArg Prod.snd h; dsimp only at hs; field_simp at hs
                linear_combination -hs))
              (fun h ↦ h01 (congrArg Prod.snd h))
              (fun h ↦ h10 (by
                have hs := congrArg Prod.snd h; dsimp only at hs; field_simp at hs
                linear_combination -hs))
          · by_cases hcr0 : c = r0
            · have hda : a * r0 = d := hcr0 ▸ hca
              refine h3m (p₁ := (r0, 0)) (p₂ := (r0, s0)) (p₃ := (r0, r0 + s0⁻¹))
                (by rw [hb0, zero_mul, add_zero]; exact hda)
                (by rw [hb0, zero_mul, add_zero]; exact hda)
                (by rw [hb0, zero_mul, add_zero]; exact hda)
                (hB2 r0) (by
                  convert hB3 r0 using 2; dsimp only [s0]; linear_combination r0 * h2) hP5
                (fun h ↦ hs0_0 (congrArg Prod.snd h).symm)
                (fun h ↦ hD (by
                  have hs := congrArg Prod.snd h; dsimp only at hs; field_simp at hs
                  dsimp only [D, s0] at hs ⊢; linear_combination -hs))
                (fun h ↦ hs0_1 (by
                  have hs := congrArg Prod.snd h; dsimp only at hs; field_simp at hs
                  dsimp only [s0] at hs ⊢; linear_combination hs))
            · refine h3m (p₁ := (c, 0)) (p₂ := (c, 1 - c))
                (p₃ := (c, s0⁻¹ * (1 - r0 * c)))
                (by rw [hb0, zero_mul, add_zero]; exact hca)
                (by rw [hb0, zero_mul, add_zero]; exact hca)
                (by rw [hb0, zero_mul, add_zero]; exact hca)
                (hB2 c) (hB3 c) (hB4 c)
                (fun h ↦ hc1 (by linear_combination (congrArg Prod.snd h)))
                (fun h ↦ hcr (by
                  have hs := congrArg Prod.snd h; dsimp only at hs; field_simp at hs
                  rw [zero_mul] at hs
                  exact eq_inv_of_mul_eq_one_right (by linear_combination hs)))
                (fun h ↦ hcr0 (by
                  have hs := congrArg Prod.snd h; dsimp only at hs; field_simp at hs
                  dsimp only [s0] at hs
                  linear_combination -hs))
    · by_cases ha0 : a = 0
      · set c := d * b⁻¹
        have hcb : b * c = d := by dsimp only [c]; field_simp
        by_cases hc0 : c = 0
        · have hd0 : d = 0 := by rw [← hcb, hc0, mul_zero]
          refine h3m (p₁ := (0, 0)) (p₂ := (1, 0)) (p₃ := (r0, 0))
            (by rw [ha0, hd0]; ring) (by rw [ha0, hd0]; ring) (by rw [ha0, hd0]; ring)
            (hB2 0) (hB2 1) (hB2 r0)
            (fun h ↦ h01 (congrArg Prod.fst h))
            (fun h ↦ hr0_0 (congrArg Prod.fst h).symm)
            (fun h ↦ hr0_1 (congrArg Prod.fst h).symm)
        · by_cases hc1 : c = 1
          · have hdb : d = b := by rw [← hcb, hc1, mul_one]
            refine h3m (p₁ := (0, 1)) (p₂ := (1, 1)) (p₃ := (r0⁻¹, 1))
              (by rw [ha0, hdb]; ring) (by rw [ha0, hdb]; ring) (by rw [ha0, hdb]; ring)
              (hB1 1) (by
                convert hB4 1 using 2
                rw [eq_comm, inv_mul_eq_iff_eq_mul₀ hs0_0]
                dsimp only [s0]; linear_combination -r0 * h2) hP3
              (fun h ↦ h01 (congrArg Prod.fst h))
              (fun h ↦ h10 (by
                have hs := congrArg Prod.fst h; dsimp only at hs; field_simp at hs
                exact absurd hs (by simp)))
              (fun h ↦ hr0_1 (by
                have hs := congrArg Prod.fst h; dsimp only at hs; field_simp at hs; exact hs))
          · by_cases hcs : c = s0⁻¹
            · have hdb : b * s0⁻¹ = d := hcs ▸ hcb
              refine h3m (p₁ := (0, s0⁻¹)) (p₂ := (1 - s0⁻¹, s0⁻¹)) (p₃ := (1, s0⁻¹))
                (by rw [ha0, zero_mul, zero_add]; exact hdb)
                (by rw [ha0, zero_mul, zero_add]; exact hdb)
                (by rw [ha0, zero_mul, zero_add]; exact hdb)
                (hB1 _) (by convert hB3 (1 - s0⁻¹) using 2; ring) hP2
                (fun h ↦ hs0_1 (by
                  have hs := congrArg Prod.fst h; dsimp only at hs; field_simp at hs
                  linear_combination -hs))
                (fun h ↦ h01 (congrArg Prod.fst h))
                (fun h ↦ h10 (by
                  have hs := congrArg Prod.fst h; dsimp only at hs; field_simp at hs
                  linear_combination -hs))
            · by_cases hcs0 : c = s0
              · have hdb : b * s0 = d := hcs0 ▸ hcb
                refine h3m (p₁ := (0, s0)) (p₂ := (r0, s0)) (p₃ := (s0, s0))
                  (by rw [ha0, zero_mul, zero_add]; exact hdb)
                  (by rw [ha0, zero_mul, zero_add]; exact hdb)
                  (by rw [ha0, zero_mul, zero_add]; exact hdb)
                  (hB1 s0) (by
                    convert hB3 r0 using 2; dsimp only [s0]; linear_combination r0 * h2) hP4
                  (fun h ↦ hr0_0 (congrArg Prod.fst h).symm)
                  (fun h ↦ hs0_0 (congrArg Prod.fst h).symm)
                  (fun h ↦ hrs_ne (congrArg Prod.fst h))
              · refine h3m (p₁ := (0, c)) (p₂ := (1 - c, c))
                  (p₃ := (r0⁻¹ * (1 - s0 * c), c))
                  (by rw [ha0, zero_mul, zero_add]; exact hcb)
                  (by rw [ha0, zero_mul, zero_add]; exact hcb)
                  (by rw [ha0, zero_mul, zero_add]; exact hcb)
                  (hB1 c) (by convert hB3 (1 - c) using 2; ring)
                  (by convert hB4 (r0⁻¹ * (1 - s0 * c)) using 2; field_simp; ring)
                  (fun h ↦ hc1 (by linear_combination (congrArg Prod.fst h)))
                  (fun h ↦ hcs (by
                    have hs := congrArg Prod.fst h; dsimp only at hs; field_simp at hs
                    exact eq_inv_of_mul_eq_one_right (by linear_combination hs)))
                  (fun h ↦ hcs0 (by
                    have hs := congrArg Prod.fst h; dsimp only at hs; field_simp at hs
                    dsimp only [s0] at hs
                    linear_combination hs - r0 * h2))
      · by_cases hab_eq : a = b
        · set c := d * a⁻¹
          have hca : a * c = d := by dsimp only [c]; field_simp
          by_cases hc1 : c = 1
          · have hda : d = a := by rw [← hca, hc1, mul_one]
            refine h3m (p₁ := (0, 1)) (p₂ := (1, 0)) (p₃ := (r0, s0))
              (by rw [← hab_eq, hda]; ring) (by rw [← hab_eq, hda]; ring)
              (by rw [← hab_eq, hda]; dsimp only [s0]; linear_combination a * r0 * h2)
              (hB1 1) (hB2 1) (by
                convert hB3 r0 using 2; dsimp only [s0]; linear_combination r0 * h2)
              (fun h ↦ h01 (congrArg Prod.fst h))
              (fun h ↦ hr0_0 (congrArg Prod.fst h).symm)
              (fun h ↦ hr0_1 (congrArg Prod.fst h).symm)
          · by_cases hc0 : c = 0
            · have hd0 : d = 0 := by rw [← hca, hc0, mul_zero]
              refine h3m (p₁ := (0, 0)) (p₂ := (1, 1)) (p₃ := (s0, s0))
                (by rw [← hab_eq, hd0]; ring)
                (by rw [← hab_eq, hd0]; linear_combination a * h2)
                (by rw [← hab_eq, hd0]; linear_combination a * s0 * h2)
                (hB1 0) (by
                  convert hB4 1 using 2
                  rw [eq_comm, inv_mul_eq_iff_eq_mul₀ hs0_0]
                  dsimp only [s0]; linear_combination -r0 * h2) hP4
                (fun h ↦ h01 (congrArg Prod.fst h))
                (fun h ↦ hs0_0 (congrArg Prod.fst h).symm)
                (fun h ↦ hs0_1 (congrArg Prod.fst h).symm)
            · by_cases hcr : c = r0⁻¹
              · have hda : a * r0⁻¹ = d := hcr ▸ hca
                refine h3m (p₁ := (0, r0⁻¹)) (p₂ := (r0⁻¹, 0)) (p₃ := (r0⁻¹ * s0, 1))
                  (by rw [← hab_eq, mul_zero, zero_add]; exact hda)
                  (by rw [← hab_eq, mul_zero, add_zero]; exact hda)
                  (by
                    rw [← hab_eq]
                    calc a * (r0⁻¹ * s0) + a * 1 = a * r0⁻¹ * (r0 + 1 + r0) := by
                          dsimp only [s0]; field_simp
                      _ = a * r0⁻¹ := by linear_combination (a * r0⁻¹ * r0) * h2
                      _ = d := hda)
                  (hB1 _) (hB2 _) hP6
                  (fun h ↦ h10 (by
                    have hs := congrArg Prod.fst h; dsimp only at hs; field_simp at hs
                    exact absurd hs (by simp)))
                  (fun h ↦ hr0_1 (by
                    have hs := congrArg Prod.snd h; dsimp only at hs; field_simp at hs
                    exact hs.symm))
                  (fun h ↦ h10 (congrArg Prod.snd h).symm)
              · by_cases hcs : c = s0⁻¹
                · have hda : a * s0⁻¹ = d := hcs ▸ hca
                  refine h3m (p₁ := (0, s0⁻¹)) (p₂ := (s0⁻¹, 0)) (p₃ := (r0, r0 + s0⁻¹))
                    (by rw [← hab_eq, mul_zero, zero_add]; exact hda)
                    (by rw [← hab_eq, mul_zero, add_zero]; exact hda)
                    (by
                      rw [← hab_eq]
                      calc a * r0 + a * (r0 + s0⁻¹) = a * (r0 + r0) + a * s0⁻¹ := by ring
                        _ = a * s0⁻¹ := by linear_combination (a * r0) * h2
                        _ = d := hda)
                    (hB1 _) (hB2 _) hP5
                    (fun h ↦ h10 (by
                      have hs := congrArg Prod.fst h; dsimp only at hs; field_simp at hs
                      rw [zero_mul] at hs; exact hs.symm))
                    (fun h ↦ hr0_0 (congrArg Prod.fst h).symm)
                    (fun h ↦ hD (by
                      have hs := congrArg Prod.snd h; dsimp only at hs; field_simp at hs
                      dsimp only [D, s0] at hs ⊢; linear_combination -hs))
                · refine h3m (p₁ := (0, c)) (p₂ := (c, 0)) (p₃ := (1 + s0 * c, 1 + r0 * c))
                    (by rw [← hab_eq, mul_zero, zero_add]; exact hca)
                    (by rw [← hab_eq, mul_zero, add_zero]; exact hca)
                    (by
                      rw [← hab_eq]
                      calc a * (1 + s0 * c) + a * (1 + r0 * c)
                          = a * 2 + a * c * (r0 + s0) := by ring
                        _ = a * c := by
                          dsimp only [s0]; linear_combination a * h2 + a * c * r0 * h2
                        _ = d := hca)
                    (hB1 c) (hB2 c)
                    (by
                      convert hB4 (1 + s0 * c) using 2
                      rw [eq_comm, inv_mul_eq_iff_eq_mul₀ hs0_0]
                      dsimp only [s0]; linear_combination -r0 * (1 + (r0 + 1) * c) * h2)
                    (fun h ↦ hc0 (congrArg Prod.fst h).symm)
                    (fun h ↦ hcs (by
                      have hs := congrArg Prod.fst h; dsimp only at hs
                      exact eq_inv_of_mul_eq_one_right (by linear_combination -hs - h2)))
                    (fun h ↦ hcr (by
                      have hs := congrArg Prod.snd h; dsimp only at hs
                      exact eq_inv_of_mul_eq_one_right (by linear_combination -hs - h2)))
        · by_cases h4par : s0 * a = r0 * b
          · set c := d * a⁻¹ * r0
            have hlin4 : ∀ x y : K, r0 * x + s0 * y = c → a * x + b * y = d := by
              intro x y hxy
              have ha' : a * r0 = s0 * a - a := by dsimp only [s0]; ring
              have hax : a * (r0 * x + s0 * y) = r0 * (a * x + b * y) := by
                calc a * (r0 * x + s0 * y) = r0 * a * x + (s0 * a) * y := by ring
                  _ = r0 * a * x + (r0 * b) * y := by rw [h4par]
                  _ = r0 * (a * x + b * y) := by ring
              have hrc : a * c = r0 * d := by dsimp only [c]; field_simp
              exact mul_left_cancel₀ hr0_0 (hax.symm.trans (hxy.symm ▸ hrc))
            by_cases hc1 : c = 1
            · refine h3m (p₁ := (0, s0⁻¹)) (p₂ := (r0⁻¹, 0)) (p₃ := (r0, s0))
                (hlin4 _ _ (by rw [hc1]; field_simp; ring))
                (hlin4 _ _ (by rw [hc1]; field_simp; ring))
                (hlin4 _ _ (by
                  rw [hc1]; dsimp only [s0]
                  calc r0 * r0 + (r0 + 1) * (r0 + 1) = r0 * (2 * r0) + 2 * r0 + 1 := by ring
                    _ = 1 := by linear_combination (r0 ^ 2 + r0) * h2))
                (hB1 _) (hB2 _) (by
                  convert hB3 r0 using 2; dsimp only [s0]; linear_combination r0 * h2)
                (fun h ↦ h10 (by
                  have hs := congrArg Prod.fst h; dsimp only at hs; field_simp at hs
                  rw [zero_mul] at hs; exact hs.symm))
                (fun h ↦ hr0_0 (congrArg Prod.fst h).symm)
                (fun h ↦ hs0_0 (congrArg Prod.snd h).symm)
            · by_cases hc0 : c = 0
              · refine h3m (p₁ := (0, 0)) (p₂ := (s0, r0)) (p₃ := (r0⁻¹ * s0, 1))
                  (hlin4 _ _ (by rw [hc0]; ring))
                  (hlin4 _ _ (by rw [hc0]; linear_combination r0 * s0 * h2))
                  (hlin4 _ _ (by rw [hc0]; field_simp; linear_combination s0 * h2))
                  (hB1 0) (by
                    convert hB3 s0 using 2; dsimp only [s0]; linear_combination r0 * h2) hP6
                  (fun h ↦ hs0_0 (congrArg Prod.fst h).symm)
                  (fun h ↦ h10 (congrArg Prod.snd h).symm)
                  (fun h ↦ hr0_1 (congrArg Prod.snd h))
              · by_cases hcr : c = r0
                · refine h3m (p₁ := (0, s0⁻¹ * r0)) (p₂ := (1, 0)) (p₃ := (r0⁻¹, 1))
                    (hlin4 _ _ (by rw [hcr]; field_simp; ring))
                    (hlin4 _ _ (by rw [hcr]; ring))
                    (hlin4 _ _ (by
                      rw [hcr]; dsimp only [s0]; field_simp; linear_combination h2))
                    (hB1 _) (hB2 1) hP3
                    (fun h ↦ h10 (congrArg Prod.fst h).symm)
                    (fun h ↦ h10 (by
                      have hs := congrArg Prod.fst h; dsimp only at hs; field_simp at hs
                      rw [zero_mul] at hs; exact hs.symm))
                    (fun h ↦ h10 (congrArg Prod.snd h).symm)
                · by_cases hcs : c = s0
                  · refine h3m (p₁ := (0, 1)) (p₂ := (r0⁻¹ * s0, 0)) (p₃ := (1, s0⁻¹))
                      (hlin4 _ _ (by rw [hcs]; ring))
                      (hlin4 _ _ (by rw [hcs]; field_simp; ring))
                      (hlin4 _ _ (by
                        rw [hcs, mul_one, mul_inv_cancel₀ hs0_0]))
                      (hB1 1) (hB2 _) hP2
                      (fun h ↦ h10 (congrArg Prod.snd h))
                      (fun h ↦ h10 (congrArg Prod.fst h).symm)
                      (fun h ↦ h10 (by
                        have hs := congrArg Prod.snd h; dsimp only at hs; field_simp at hs
                        rw [zero_mul] at hs; exact hs.symm))
                  · refine h3m (p₁ := (0, s0⁻¹ * c)) (p₂ := (r0⁻¹ * c, 0)) (p₃ := (c + s0, c + r0))
                      (hlin4 _ _ (by field_simp; ring))
                      (hlin4 _ _ (by field_simp; ring))
                      (hlin4 _ _ (by
                        dsimp only [s0]; linear_combination (r0 * c + r0 ^ 2 + r0) * h2))
                      (hB1 _) (hB2 _)
                      (by
                        convert hB3 (c + s0) using 2
                        dsimp only [s0]; linear_combination (c + r0) * h2)
                      (fun h ↦ hc0 (by
                        have hs := congrArg Prod.fst h; dsimp only at hs; field_simp at hs
                        rw [zero_mul] at hs; exact hs.symm))
                      (fun h ↦ hcs (by
                        have hs := congrArg Prod.fst h; dsimp only at hs
                        linear_combination -hs - s0 * h2))
                      (fun h ↦ hcr (by
                        have hs := congrArg Prod.snd h; dsimp only at hs
                        linear_combination -hs - r0 * h2))
          · have hab_sub : a + b ≠ 0 := by
              intro h; exact hab_eq (by linear_combination h - b * h2)
            have h4den : s0 * a + r0 * b ≠ 0 := by
              intro h; exact h4par (by linear_combination h - r0 * b * h2)
            let q1 : K × K := (0, d * b⁻¹)
            let q2 : K × K := (d * a⁻¹, 0)
            let q3 : K × K := ((b + d) * (a + b)⁻¹, (a + d) * (a + b)⁻¹)
            let q4 : K × K := ((s0 * d + b) * (s0 * a + r0 * b)⁻¹,
              (r0 * d + a) * (s0 * a + r0 * b)⁻¹)
            have hq1S : a * q1.1 + b * q1.2 = d := by dsimp only [q1]; field_simp; ring
            have hq2S : a * q2.1 + b * q2.2 = d := by dsimp only [q2]; field_simp; ring
            have hq3S : a * q3.1 + b * q3.2 = d := by
              refine mul_left_cancel₀ hab_sub ?_
              calc (a + b) * (a * q3.1 + b * q3.2)
                  = (a * (b + d) + b * (a + d)) * ((a + b) * (a + b)⁻¹) := by
                    dsimp only [q3]; ring
                _ = a * (b + d) + b * (a + d) := by rw [mul_inv_cancel₀ hab_sub, mul_one]
                _ = (a + b) * d := by linear_combination a * b * h2
            have hq4S : a * q4.1 + b * q4.2 = d := by
              refine mul_left_cancel₀ h4den ?_
              calc (s0 * a + r0 * b) * (a * q4.1 + b * q4.2)
                  = (a * (s0 * d + b) + b * (r0 * d + a)) *
                      ((s0 * a + r0 * b) * (s0 * a + r0 * b)⁻¹) := by
                    dsimp only [q4]; ring
                _ = a * (s0 * d + b) + b * (r0 * d + a) := by rw [mul_inv_cancel₀ h4den, mul_one]
                _ = (s0 * a + r0 * b) * d := by linear_combination a * b * h2
            have hq3L : q3.2 = 1 - q3.1 := by
              refine mul_left_cancel₀ hab_sub ?_
              calc (a + b) * q3.2 = (a + d) * ((a + b) * (a + b)⁻¹) := by dsimp only [q3]; ring
                _ = a + d := by rw [mul_inv_cancel₀ hab_sub, mul_one]
                _ = (a + b) - (b + d) * ((a + b) * (a + b)⁻¹) := by
                  rw [mul_inv_cancel₀ hab_sub, mul_one]; linear_combination d * h2
                _ = (a + b) * (1 - q3.1) := by dsimp only [q3]; ring
            have hq4L : q4.2 = s0⁻¹ * (1 - r0 * q4.1) := by
              refine mul_left_cancel₀ hs0_0 (mul_left_cancel₀ h4den ?_)
              calc (s0 * a + r0 * b) * (s0 * q4.2)
                  = s0 * (r0 * d + a) * ((s0 * a + r0 * b) * (s0 * a + r0 * b)⁻¹) := by
                    dsimp only [q4]; ring
                _ = s0 * (r0 * d + a) := by rw [mul_inv_cancel₀ h4den, mul_one]
                _ = (s0 * a + r0 * b) * 1 -
                      r0 * (s0 * d + b) * ((s0 * a + r0 * b) * (s0 * a + r0 * b)⁻¹) := by
                  rw [mul_inv_cancel₀ h4den, mul_one]; linear_combination r0 * s0 * d * h2
                _ = (s0 * a + r0 * b) * (s0 * (s0⁻¹ * (1 - r0 * q4.1))) := by
                  dsimp only [q4]
                  rw [← mul_assoc s0, mul_inv_cancel₀ hs0_0, one_mul]
                  ring
            have hq1B : q1 ∈ B := hB1 _
            have hq2B : q2 ∈ B := hB2 _
            have hq3B : q3 ∈ B := by
              rw [show q3 = (q3.1, 1 - q3.1) from Prod.ext rfl hq3L]; exact hB3 q3.1
            have hq4B : q4 ∈ B := by
              rw [show q4 = (q4.1, s0⁻¹ * (1 - r0 * q4.1)) from Prod.ext rfl hq4L]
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
                rw [mul_zero, sub_zero, mul_one] at h4'
                exact absurd h4'.symm (inv_ne_zero hs0_0)
              by_cases h34 : q3 = q4
              · have hq3x : q3.1 = r0 := by
                  have hlin4 := hq3L.symm.trans (h34 ▸ hq4L)
                  field_simp at hlin4; dsimp only [s0] at hlin4
                  linear_combination -hlin4
                have hq3_eq : q3 = (r0, s0) := Prod.ext hq3x (by
                  rw [hq3L, hq3x]; dsimp only [s0]; linear_combination -r0 * h2)
                have hrab : a * r0 + b * s0 = 0 := by
                  rw [hq3_eq] at hq3S; dsimp only at hq3S; linear_combination hq3S + hd0
                have hp1S : a * (r0 * D⁻¹) + b * (s0 * D⁻¹) = d := by
                  rw [hd0]; field_simp; linear_combination hrab
                exact h3m hq1S hq3S hp1S hq1B hq3B hP1 h31
                  (by
                    rw [hq1_zero]; intro h
                    have hx := congrArg Prod.fst h; dsimp only at hx; field_simp at hx
                    exact hr0_0 (by simpa using hx.symm))
                  (by
                    rw [hq3_eq]; intro h
                    have hx := congrArg Prod.fst h; dsimp only at hx; field_simp at hx
                    have hD1 : D = 1 := hx
                    have hr_sq : r0 * (r0 + 1) = 0 := by
                      dsimp only [D] at hD1; linear_combination hD1
                    rcases mul_eq_zero.mp hr_sq with h0' | h1'
                    · exact hr0_0 h0'
                    · exact hr0_1 (by linear_combination h1' - h2))
              · exact h3m hq1S hq3S hq4S hq1B hq3B hq4B h31 h41 h34
            · by_cases h13 : q1 = q3
              · have hq1_01 : q1 = (0, 1) := Prod.ext rfl (by
                  have h3' := h13 ▸ hq3L; dsimp only [q1] at h3' ⊢; rw [sub_zero] at h3'; exact h3')
                have hdb : d = b := by
                  rw [hq1_01] at hq1S; dsimp only at hq1S; linear_combination -hq1S
                have h41 : q1 ≠ q4 := fun h ↦ by
                  have h4' := h ▸ hq4L; rw [hq1_01] at h4'; dsimp only at h4'
                  rw [mul_zero, sub_zero, mul_one] at h4'
                  exact hs0_1 (inv_eq_one.mp h4'.symm)
                by_cases h24 : q2 = q4
                · have h0 : q2.2 = s0⁻¹ * (1 - r0 * q2.1) := h24 ▸ hq4L
                  dsimp only [q2] at h0
                  have h0' : 1 - r0 * (d * a⁻¹) = 0 :=
                    mul_left_cancel₀ (inv_ne_zero hs0_0) (by rw [mul_zero]; exact h0.symm)
                  have hq2x : q2.1 = r0⁻¹ :=
                    eq_inv_of_mul_eq_one_right (by dsimp only [q2]; linear_combination -h0')
                  have hq2_eq : q2 = (r0⁻¹, 0) := Prod.ext hq2x rfl
                  have harb : a * r0⁻¹ = b := by
                    rw [hq2_eq] at hq2S; dsimp only at hq2S; linear_combination hq2S + hdb
                  have hp1S : a * (r0 * D⁻¹) + b * (s0 * D⁻¹) = d := by
                    rw [hdb]; field_simp
                    have har : a = b * r0 := by
                      calc a = (a * r0⁻¹) * r0 := by field_simp
                        _ = b * r0 := by rw [harb]
                    rw [har]; dsimp only [D, s0]; ring
                  exact h3m hq1S hq2S hp1S hq1B hq2B hP1 h12
                    (by
                      rw [hq1_01]; intro h
                      have hx := congrArg Prod.fst h; dsimp only at hx; field_simp at hx
                      exact hr0_0 (by simpa using hx.symm))
                    (by
                      rw [hq2_eq]; intro h
                      have hs := congrArg Prod.snd h; dsimp only at hs; field_simp at hs
                      exact hs0_0 (by simpa using hs.symm))
                · exact h3m hq1S hq2S hq4S hq1B hq2B hq4B h12 h41 h24
              · by_cases h23 : q2 = q3
                · have hq2_10 : q2 = (1, 0) := Prod.ext (by
                    have hlin3 := h23 ▸ hq3L; dsimp only [q2] at hlin3 ⊢
                    linear_combination hlin3) rfl
                  have hda : d = a := by
                    rw [hq2_10] at hq2S; dsimp only at hq2S; linear_combination -hq2S
                  have h42 : q2 ≠ q4 := fun h ↦ by
                    have h4' := h ▸ hq4L; rw [hq2_10] at h4'; dsimp only at h4'
                    field_simp at h4'; exact hr0_1 (by linear_combination h4')
                  by_cases h14 : q1 = q4
                  · have hq1y : q1.2 = s0⁻¹ := by
                      have h4' := h14 ▸ hq4L; dsimp only [q1] at h4' ⊢
                      rw [mul_zero, sub_zero, mul_one] at h4'; exact h4'
                    have hq1_eq : q1 = (0, s0⁻¹) := Prod.ext rfl hq1y
                    have hbsa : b * s0⁻¹ = a := by
                      rw [hq1_eq] at hq1S; dsimp only at hq1S; linear_combination hq1S + hda
                    have hp1S : a * (r0 * D⁻¹) + b * (s0 * D⁻¹) = d := by
                      rw [hda]; field_simp
                      have hbs : b = a * s0 := by
                        calc b = (b * s0⁻¹) * s0 := by field_simp
                          _ = a * s0 := by rw [hbsa]
                      rw [hbs]; dsimp only [D, s0]
                      linear_combination a * r0 * h2
                    exact h3m hq1S hq2S hp1S hq1B hq2B hP1 h12
                      (by
                        rw [hq1_eq]; intro h
                        have hx := congrArg Prod.fst h; dsimp only at hx; field_simp at hx
                        exact hr0_0 (by simpa using hx.symm))
                      (by
                        rw [hq2_10]; intro h
                        have hs := congrArg Prod.snd h; dsimp only at hs; field_simp at hs
                        exact hs0_0 (by simpa using hs.symm))
                  · exact h3m hq1S hq2S hq4S hq1B hq2B hq4B h12 h14 h42
                · exact h3m hq1S hq2S hq3S hq1B hq2B hq3B h12 h13 h23

private lemma card_ge_nine_of_char3_ge_five {K : Type*} [Field K] [Fintype K]
    (h3 : (3 : K) = 0) (hq5 : 5 ≤ Fintype.card K) : 9 ≤ Fintype.card K := by
  have h10 : (1 : K) ≠ 0 := one_ne_zero
  have h20 : (2 : K) ≠ 0 := fun h ↦ h10 (by linear_combination h3 - h)
  have hchar : CharP K 3 := CharP.mk fun x ↦ by
    constructor
    · intro hx
      have hx' : (x : K) = (((x % 3 : ℕ) : K)) := by
        have hd : x = 3 * (x / 3) + x % 3 := (Nat.div_add_mod x 3).symm
        conv_lhs => rw [hd]
        simp [Nat.cast_add, Nat.cast_mul, h3]
      rw [hx'] at hx
      have hm : x % 3 < 3 := Nat.mod_lt x (by decide)
      interval_cases hmod : x % 3
      · exact Nat.dvd_of_mod_eq_zero hmod
      · exact absurd (by simp at hx) h10
      · exact absurd (by simpa using hx) h20
    · rintro ⟨k, rfl⟩
      simp [Nat.cast_mul, h3]
  obtain ⟨n, -, hcard⟩ := FiniteField.card K 3
  rw [hcard] at hq5 ⊢
  have hn : 2 ≤ (n : ℕ) := by
    by_contra hlt
    have hn1 : (n : ℕ) ≤ 1 := by omega
    interval_cases hnv : (n : ℕ) <;> simp at hq5
  calc 9 = 3 ^ 2 := by norm_num
    _ ≤ 3 ^ (n : ℕ) := Nat.pow_le_pow_right (by norm_num) hn

lemma coord_four_blocking_bound_char3 {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (h3 : (3 : K) = 0) (hq5 : 5 ≤ Fintype.card K) :
    ∃ B : Finset (K × K), B.card ≤ 4 * Fintype.card K ∧
      ∀ S : Finset (K × K),
        (∃ l : Configuration.AffinePlaneLine K, ∀ p : K × K, p ∈ S ↔ p ∈ l) →
        3 ≤ (S ∩ B).card := by
  set q := Fintype.card K
  have hq9 : 9 ≤ q := card_ge_nine_of_char3_ge_five h3 hq5
  have h01 : (0 : K) ≠ 1 := zero_ne_one
  have h10 : (1 : K) ≠ 0 := one_ne_zero
  have h2 : (2 : K) ≠ 0 := fun h ↦ h10 (by linear_combination h3 - h)
  have h2m1 : (2 : K) = -1 := by linear_combination h3
  let bad : Finset K := ({0, 1, -1} : Finset K) ∪
    (Finset.univ.filter fun x : K ↦ x ^ 2 - x - 1 = 0)
  have hbad_card : bad.card ≤ 5 := by
    have h123 : ({0, 1, -1} : Finset K).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
    have hq2 := quad_filter_card_le_two (K := K) (-1) (-1)
    have hq2' : (Finset.univ.filter fun x : K ↦ x ^ 2 - x - 1 = 0).card ≤ 2 := by
      convert hq2 using 2; ext x; ring_nf
    have hle : bad.card ≤ ({0, 1, -1} : Finset K).card +
        (Finset.univ.filter fun x : K ↦ x ^ 2 - x - 1 = 0).card := Finset.card_union_le _ _
    omega
  have hex : (Finset.univ \ bad).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    omega
  obtain ⟨r0, hr0⟩ := hex
  have hr0_not : r0 ∉ bad := (Finset.mem_sdiff.mp hr0).2
  have hr0_0 : r0 ≠ 0 := fun h ↦ hr0_not (Finset.mem_union_left _ (by simp [h]))
  have hr0_1 : r0 ≠ 1 := fun h ↦ hr0_not (Finset.mem_union_left _ (by simp [h]))
  have hr0_m1 : r0 ≠ -1 := fun h ↦ hr0_not (Finset.mem_union_left _ (by simp [h]))
  have hE : r0 ^ 2 - r0 - 1 ≠ 0 := fun h ↦ hr0_not (Finset.mem_union_right _ (by simp [h]))
  set E : K := r0 ^ 2 - r0 - 1
  set x34 : K := -1 - r0⁻¹
  set y34 : K := r0⁻¹ - 1
  have hr0_p1 : r0 + 1 ≠ 0 := fun h ↦ hr0_m1 (by linear_combination h)
  have hr0_m1' : r0 - 1 ≠ 0 := sub_ne_zero.mpr hr0_1
  have hr0_p2 : r0 + 2 ≠ 0 := fun h ↦ hr0_1 (by linear_combination h - h3)
  have hx34_0 : x34 ≠ 0 := fun h ↦ hr0_m1 (by
    dsimp only [x34] at h; field_simp at h; linear_combination -h)
  let L1 : Finset (K × K) := Finset.univ.image fun y : K ↦ (0, y)
  let L2 : Finset (K × K) := Finset.univ.image fun x : K ↦ (x, 0)
  let L3 : Finset (K × K) := Finset.univ.image fun x : K ↦ (x, 1 - x)
  let L4 : Finset (K × K) := Finset.univ.image fun x : K ↦ (x, (-r0)⁻¹ * (1 - r0 * x))
  let P6 : Finset (K × K) :=
    {(1, r0⁻¹ - 1), (r0⁻¹, r0⁻¹), (-1 - r0⁻¹, -r0⁻¹), (-1, 1), (1 + r0, 1),
     ((r0 + 1) * E⁻¹, (r0 - 1) * E⁻¹)}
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
      let p1 : K × K := (0, -r0⁻¹)
      let p2 : K × K := (r0⁻¹, 0)
      let p3 : K × K := (x34, y34)
      have hp1 : p1 ∈ (L1 ∪ L2 ∪ L3) ∩ L4 := Finset.mem_inter.mpr
        ⟨Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_univ _))),
         Finset.mem_image.mpr ⟨0, Finset.mem_univ _, Prod.ext rfl (by
          dsimp only [p1]; field_simp; ring)⟩⟩
      have hp2 : p2 ∈ (L1 ∪ L2 ∪ L3) ∩ L4 := Finset.mem_inter.mpr
        ⟨Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_univ _))),
         Finset.mem_image.mpr ⟨r0⁻¹, Finset.mem_univ _,
          Prod.ext rfl (by dsimp only [p2]; field_simp; ring)⟩⟩
      have hp3 : p3 ∈ (L1 ∪ L2 ∪ L3) ∩ L4 := Finset.mem_inter.mpr
        ⟨Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨x34, Finset.mem_univ _, Prod.ext rfl (by
            dsimp only [p3, x34, y34]; linear_combination h3)⟩),
         Finset.mem_image.mpr ⟨x34, Finset.mem_univ _,
          Prod.ext rfl (by
            dsimp only [p3, x34, y34]; field_simp; linear_combination -h3)⟩⟩
      have hne12 : p1 ≠ p2 := fun h ↦ h10 (by
        have hx := congrArg Prod.fst h; dsimp only [p1, p2] at hx; field_simp at hx
        rw [zero_mul] at hx; exact hx.symm)
      have hne13 : p1 ≠ p3 := fun h ↦ hx34_0 (congrArg Prod.fst h).symm
      have hne23 : p2 ≠ p3 := fun h ↦ hr0_1 (by
        have hs := congrArg Prod.snd h; dsimp only [p2, p3, y34] at hs; field_simp at hs
        rw [zero_mul] at hs; linear_combination hs)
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
    have hB4 : ∀ x : K, (x, (-r0)⁻¹ * (1 - r0 * x)) ∈ B := fun x ↦
      Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_univ x)))
    have hP1 : ((1 : K), r0⁻¹ - 1) ∈ B := Finset.mem_union_right _ (by simp [P6])
    have hP2 : (r0⁻¹, r0⁻¹) ∈ B := Finset.mem_union_right _ (by simp [P6])
    have hP3 : (-1 - r0⁻¹, -r0⁻¹) ∈ B := Finset.mem_union_right _ (by simp [P6])
    have hP4 : ((-1 : K), (1 : K)) ∈ B := Finset.mem_union_right _ (by simp [P6])
    have hP5 : (1 + r0, (1 : K)) ∈ B := Finset.mem_union_right _ (by simp [P6])
    have hP6 : ((r0 + 1) * E⁻¹, (r0 - 1) * E⁻¹) ∈ B := Finset.mem_union_right _ (by simp [P6])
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
      by_cases hc0 : c = 0
      · have hd0 : d = 0 := by rw [← hca, hc0, mul_zero]
        refine h3m (p₁ := (0, 0)) (p₂ := (0, 1)) (p₃ := (0, -1))
          (by rw [hb0, hd0]; ring) (by rw [hb0, hd0]; ring) (by rw [hb0, hd0]; ring)
          (hB1 0) (hB1 1) (hB1 (-1))
          (fun h ↦ h01 (congrArg Prod.snd h))
          (fun h ↦ h10 (by linear_combination (congrArg Prod.snd h)))
          (fun h ↦ h2 (by linear_combination (congrArg Prod.snd h)))
      · by_cases hc1 : c = 1
        · have hda : d = a := by rw [← hca, hc1, mul_one]
          refine h3m (p₁ := (1, 0)) (p₂ := (1, 1 - r0⁻¹)) (p₃ := (1, r0⁻¹ - 1))
            (by rw [hb0, hda]; ring) (by rw [hb0, hda]; ring) (by rw [hb0, hda]; ring)
            (hB2 1) (by convert hB4 1 using 2; field_simp; ring) hP1
            (fun h ↦ hr0_1 (by
              have hs := congrArg Prod.snd h; dsimp only at hs; field_simp at hs
              linear_combination -hs))
            (fun h ↦ hr0_1 (by
              have hs := congrArg Prod.snd h; dsimp only at hs; field_simp at hs
              linear_combination hs))
            (fun h ↦ hr0_1 (mul_left_cancel₀ h2 (by
              have hs := congrArg Prod.snd h; dsimp only at hs; field_simp at hs
              linear_combination hs)))
        · by_cases hcr : c = r0⁻¹
          · have hda : a * r0⁻¹ = d := hcr ▸ hca
            refine h3m (p₁ := (r0⁻¹, 0)) (p₂ := (r0⁻¹, 1 - r0⁻¹)) (p₃ := (r0⁻¹, r0⁻¹))
              (by rw [hb0, zero_mul, add_zero]; exact hda)
              (by rw [hb0, zero_mul, add_zero]; exact hda)
              (by rw [hb0, zero_mul, add_zero]; exact hda)
              (hB2 _) (hB3 _) hP2
              (fun h ↦ hr0_1 (by
                have hs := congrArg Prod.snd h; dsimp only at hs; field_simp at hs
                linear_combination -hs))
              (fun h ↦ h10 (by
                have hs := congrArg Prod.snd h; dsimp only at hs; field_simp at hs
                rw [zero_mul] at hs; exact hs.symm))
              (fun h ↦ hr0_m1 (by
                have hs := congrArg Prod.snd h; dsimp only at hs; field_simp at hs
                linear_combination hs + h3))
          · by_cases hcx : c = x34
            · have hda : a * x34 = d := hcx ▸ hca
              refine h3m (p₁ := (x34, 0)) (p₂ := (x34, y34)) (p₃ := (x34, -r0⁻¹))
                (by rw [hb0, zero_mul, add_zero]; exact hda)
                (by rw [hb0, zero_mul, add_zero]; exact hda)
                (by rw [hb0, zero_mul, add_zero]; exact hda)
                (hB2 x34)
                (by convert hB3 x34 using 2; dsimp only [x34, y34]; linear_combination -h3)
                (by convert hP3 using 2)
                (fun h ↦ hr0_1 (by
                  have hs := congrArg Prod.snd h; dsimp only [y34] at hs; field_simp at hs
                  linear_combination hs))
                (fun h ↦ h10 (by
                  have hs := congrArg Prod.snd h; dsimp only at hs; field_simp at hs
                  linear_combination hs))
                (fun h ↦ hr0_m1 (by
                  have hs := congrArg Prod.snd h; dsimp only [y34] at hs; field_simp at hs
                  linear_combination -hs + h3))
            · refine h3m (p₁ := (c, 0)) (p₂ := (c, 1 - c))
                (p₃ := (c, (-r0)⁻¹ * (1 - r0 * c)))
                (by rw [hb0, zero_mul, add_zero]; exact hca)
                (by rw [hb0, zero_mul, add_zero]; exact hca)
                (by rw [hb0, zero_mul, add_zero]; exact hca)
                (hB2 c) (hB3 c) (hB4 c)
                (fun h ↦ hc1 (by linear_combination (congrArg Prod.snd h)))
                (fun h ↦ hcr (by
                  have hs := congrArg Prod.snd h; dsimp only at hs; field_simp at hs
                  rw [zero_mul] at hs
                  exact eq_inv_of_mul_eq_one_right (by linear_combination -hs)))
                (fun h ↦ hcx (by
                  have hs := congrArg Prod.snd h; dsimp only at hs; field_simp at hs
                  dsimp only [x34]; field_simp
                  linear_combination hs + r0 * c * h3))
    · by_cases ha0 : a = 0
      · set c := d * b⁻¹
        have hcb : b * c = d := by dsimp only [c]; field_simp
        by_cases hc0 : c = 0
        · have hd0 : d = 0 := by rw [← hcb, hc0, mul_zero]
          refine h3m (p₁ := (0, 0)) (p₂ := (1, 0)) (p₃ := (-1, 0))
            (by rw [ha0, hd0]; ring) (by rw [ha0, hd0]; ring) (by rw [ha0, hd0]; ring)
            (hB2 0) (hB2 1) (hB2 (-1))
            (fun h ↦ h01 (congrArg Prod.fst h))
            (fun h ↦ h10 (by linear_combination (congrArg Prod.fst h)))
            (fun h ↦ h2 (by linear_combination (congrArg Prod.fst h)))
        · by_cases hc1 : c = 1
          · have hdb : d = b := by rw [← hcb, hc1, mul_one]
            refine h3m (p₁ := (0, 1)) (p₂ := (-1, 1)) (p₃ := (1 + r0, 1))
              (by rw [ha0, hdb]; ring) (by rw [ha0, hdb]; ring) (by rw [ha0, hdb]; ring)
              (hB1 1) hP4 hP5
              (fun h ↦ h10 (by linear_combination (congrArg Prod.fst h)))
              (fun h ↦ hr0_m1 (by linear_combination -(congrArg Prod.fst h)))
              (fun h ↦ hr0_1 (by linear_combination -(congrArg Prod.fst h) - h3))
          · by_cases hcr : c = -r0⁻¹
            · have hdb : b * (-r0⁻¹) = d := hcr ▸ hcb
              refine h3m (p₁ := (0, -r0⁻¹)) (p₂ := (1 + r0⁻¹, -r0⁻¹)) (p₃ := (-1 - r0⁻¹, -r0⁻¹))
                (by rw [ha0, zero_mul, zero_add]; exact hdb)
                (by rw [ha0, zero_mul, zero_add]; exact hdb)
                (by rw [ha0, zero_mul, zero_add]; exact hdb)
                (hB1 _) (by convert hB3 (1 + r0⁻¹) using 2; ring) hP3
                (fun h ↦ hr0_m1 (by
                  have hs := congrArg Prod.fst h; dsimp only at hs; field_simp at hs
                  linear_combination -hs))
                (fun h ↦ hr0_m1 (by
                  have hs := congrArg Prod.fst h; dsimp only at hs; field_simp at hs
                  linear_combination hs))
                (fun h ↦ hr0_m1 (mul_left_cancel₀ h2 (by
                  have hs := congrArg Prod.fst h; dsimp only at hs; field_simp at hs
                  linear_combination hs)))
            · by_cases hcy : c = y34
              · have hdb : b * y34 = d := hcy ▸ hcb
                refine h3m (p₁ := (0, y34)) (p₂ := (x34, y34)) (p₃ := (1, y34))
                  (by rw [ha0, zero_mul, zero_add]; exact hdb)
                  (by rw [ha0, zero_mul, zero_add]; exact hdb)
                  (by rw [ha0, zero_mul, zero_add]; exact hdb)
                  (hB1 y34)
                  (by convert hB3 x34 using 2; dsimp only [x34, y34]; linear_combination -h3)
                  (by convert hP1 using 2)
                  (fun h ↦ hx34_0 (congrArg Prod.fst h).symm)
                  (fun h ↦ h01 (congrArg Prod.fst h))
                  (fun h ↦ hr0_1 (mul_left_cancel₀ h2 (by
                    have hs := congrArg Prod.fst h; dsimp only [x34] at hs; field_simp at hs
                    linear_combination -hs - h3)))
              · refine h3m (p₁ := (0, c)) (p₂ := (1 - c, c))
                  (p₃ := (r0⁻¹ * (1 + r0 * c), c))
                  (by rw [ha0, zero_mul, zero_add]; exact hcb)
                  (by rw [ha0, zero_mul, zero_add]; exact hcb)
                  (by rw [ha0, zero_mul, zero_add]; exact hcb)
                  (hB1 c) (by convert hB3 (1 - c) using 2; ring)
                  (by convert hB4 (r0⁻¹ * (1 + r0 * c)) using 2; field_simp; ring)
                  (fun h ↦ hc1 (by linear_combination (congrArg Prod.fst h)))
                  (fun h ↦ hcr (by
                    have hs := congrArg Prod.fst h; dsimp only at hs; field_simp at hs
                    rw [zero_mul] at hs
                    have hmul : (c + r0⁻¹) * r0 = 0 := by
                      rw [add_mul, inv_mul_cancel₀ hr0_0]; linear_combination -hs
                    exact add_eq_zero_iff_eq_neg.mp ((mul_eq_zero.mp hmul).resolve_right hr0_0)))
                  (fun h ↦ hcy (by
                    have hs := congrArg Prod.fst h; dsimp only at hs; field_simp at hs
                    dsimp only [y34]; field_simp
                    linear_combination hs + c * r0 * h3))
      · by_cases hab_eq : a = b
        · set c := d * a⁻¹
          have hca : a * c = d := by dsimp only [c]; field_simp
          by_cases hc1 : c = 1
          · have hda : d = a := by rw [← hca, hc1, mul_one]
            refine h3m (p₁ := (0, 1)) (p₂ := (1, 0)) (p₃ := (x34, y34))
              (by rw [← hab_eq, hda]; ring) (by rw [← hab_eq, hda]; ring)
              (by rw [← hab_eq, hda]; dsimp only [x34, y34]; linear_combination -a * h3)
              (hB1 1) (hB2 1)
              (by convert hB3 x34 using 2; dsimp only [x34, y34]; linear_combination -h3)
              (fun h ↦ h01 (congrArg Prod.fst h))
              (fun h ↦ hx34_0 (congrArg Prod.fst h).symm)
              (fun h ↦ hr0_1 (by
                have hs := congrArg Prod.snd h; dsimp only [y34] at hs; field_simp at hs
                rw [zero_mul] at hs; exact (sub_eq_zero.mp hs.symm).symm))
          · by_cases hc0 : c = 0
            · have hd0 : d = 0 := by rw [← hca, hc0, mul_zero]
              refine h3m (p₁ := (0, 0)) (p₂ := (-1, 1)) (p₃ := (-r0⁻¹, r0⁻¹))
                (by rw [← hab_eq, hd0]; ring) (by rw [← hab_eq, hd0]; ring)
                (by rw [← hab_eq, hd0]; ring)
                (hB1 0) hP4
                (by convert hB4 (-r0⁻¹) using 2; field_simp; linear_combination h3)
                (fun h ↦ h10 (congrArg Prod.snd h).symm)
                (fun h ↦ h10 (by
                  have hs := congrArg Prod.snd h; dsimp only at hs; field_simp at hs
                  rw [zero_mul] at hs; exact hs.symm))
                (fun h ↦ hr0_1 (by
                  have hs := congrArg Prod.snd h; dsimp only at hs; field_simp at hs; exact hs))
            · by_cases hcr : c = r0⁻¹
              · have hda : a * r0⁻¹ = d := hcr ▸ hca
                refine h3m (p₁ := (0, r0⁻¹)) (p₂ := (r0⁻¹, 0)) (p₃ := (1, r0⁻¹ - 1))
                  (by rw [← hab_eq, mul_zero, zero_add]; exact hda)
                  (by rw [← hab_eq, mul_zero, add_zero]; exact hda)
                  (by rw [← hab_eq]; ring_nf; exact hda)
                  (hB1 _) (hB2 _) hP1
                  (fun h ↦ h10 (by
                    have hs := congrArg Prod.fst h; dsimp only at hs; field_simp at hs
                    exact absurd hs (by simp)))
                  (fun h ↦ h01 (congrArg Prod.fst h))
                  (fun h ↦ hr0_1 (by
                    have hs := congrArg Prod.fst h; dsimp only at hs; field_simp at hs
                    exact hs.symm))
              · by_cases hcrm : c = -r0⁻¹
                · have hda : a * (-r0⁻¹) = d := hcrm ▸ hca
                  refine h3m (p₁ := (0, -r0⁻¹)) (p₂ := (-r0⁻¹, 0)) (p₃ := (r0⁻¹, r0⁻¹))
                    (by rw [← hab_eq, mul_zero, zero_add]; exact hda)
                    (by rw [← hab_eq, mul_zero, add_zero]; exact hda)
                    (by
                      rw [← hab_eq, ← hda]; linear_combination a * r0⁻¹ * h3)
                    (hB1 _) (hB2 _) hP2
                    (fun h ↦ h10 (by
                      have hs := congrArg Prod.fst h; dsimp only at hs; field_simp at hs
                      exact absurd hs (by simp)))
                    (fun h ↦ h10 (by
                      have hs := congrArg Prod.fst h; dsimp only at hs; field_simp at hs
                      exact absurd hs (by simp)))
                    (fun h ↦ h10 (by
                      have hs := congrArg Prod.snd h; dsimp only at hs; field_simp at hs
                      rw [zero_mul] at hs; exact hs.symm))
                · refine h3m (p₁ := (0, c)) (p₂ := (c, 0))
                    (p₃ := (-r0⁻¹ - c, 2 * c + r0⁻¹))
                    (by rw [← hab_eq, mul_zero, zero_add]; exact hca)
                    (by rw [← hab_eq, mul_zero, add_zero]; exact hca)
                    (by rw [← hab_eq]; linear_combination hca)
                    (hB1 c) (hB2 c)
                    (by
                      convert hB4 (-r0⁻¹ - c) using 2; field_simp
                      linear_combination (r0 * c + 1) * h3)
                    (fun h ↦ hc0 (congrArg Prod.fst h).symm)
                    (fun h ↦ hcrm (by
                      have hs := congrArg Prod.fst h; dsimp only at hs; linear_combination hs))
                    (fun h ↦ hcr (by
                      have hs := congrArg Prod.snd h; dsimp only at hs
                      linear_combination hs + c * h3))
        · by_cases h4par : -b = a
          · have hb_eq : b = -a := by linear_combination -h4par
            set c := d * a⁻¹
            have hca : a * c = d := by dsimp only [c]; field_simp
            by_cases hc1 : c = 1
            · have hda : d = a := by rw [← hca, hc1, mul_one]
              refine h3m (p₁ := (0, -1)) (p₂ := (1, 0)) (p₃ := (-1, 1))
                (by rw [hb_eq, hda]; ring) (by rw [hb_eq, hda]; ring)
                (by rw [hb_eq, hda]; linear_combination -a * h3)
                (hB1 (-1)) (hB2 1) hP4
                (fun h ↦ h01 (congrArg Prod.fst h))
                (fun h ↦ h10 (by linear_combination (congrArg Prod.fst h)))
                (fun h ↦ h01 (congrArg Prod.snd h))
            · by_cases hc0 : c = 0
              · have hd0 : d = 0 := by rw [← hca, hc0, mul_zero]
                refine h3m (p₁ := (0, 0)) (p₂ := (-1, -1)) (p₃ := (r0⁻¹, r0⁻¹))
                  (by rw [hb_eq, hd0]; ring) (by rw [hb_eq, hd0]; ring)
                  (by rw [hb_eq, hd0]; ring)
                  (hB1 0) (by convert hB3 (-1) using 2; linear_combination -h3) hP2
                  (fun h ↦ h10 (by linear_combination (congrArg Prod.fst h)))
                  (fun h ↦ h10 (by
                    have hs := congrArg Prod.fst h; dsimp only at hs; field_simp at hs
                    exact absurd hs (by simp)))
                  (fun h ↦ hr0_m1 (by
                    have hs := congrArg Prod.fst h; dsimp only at hs; field_simp at hs
                    linear_combination -hs))
              · by_cases hcm1 : c = -1
                · have hda : d = -a := by rw [← hca, hcm1, mul_neg, mul_one]
                  refine h3m (p₁ := (0, 1)) (p₂ := (-1, 0)) (p₃ := (-1 - r0⁻¹, -r0⁻¹))
                    (by rw [hb_eq, hda]; ring) (by rw [hb_eq, hda]; ring)
                    (by rw [hb_eq, hda]; ring)
                    (hB1 1) (hB2 (-1)) hP3
                    (fun h ↦ h10 (congrArg Prod.snd h))
                    (fun h ↦ hr0_m1 (by
                      have hs := congrArg Prod.fst h; dsimp only at hs; field_simp at hs
                      rw [zero_mul] at hs; linear_combination hs))
                    (fun h ↦ h10 (by
                      have hs := congrArg Prod.snd h; dsimp only at hs; field_simp at hs
                      rw [zero_mul] at hs; linear_combination hs))
                · refine h3m (p₁ := (0, -c)) (p₂ := (c, 0)) (p₃ := (-1 - c, c - 1))
                    (by rw [hb_eq]; ring_nf; exact hca)
                    (by rw [hb_eq]; ring_nf; exact hca)
                    (by rw [hb_eq]; linear_combination hca - a * c * h3)
                    (hB1 (-c)) (hB2 c)
                    (by convert hB3 (-1 - c) using 2; linear_combination -h3)
                    (fun h ↦ hc0 (congrArg Prod.fst h).symm)
                    (fun h ↦ hcm1 (by linear_combination (congrArg Prod.fst h)))
                    (fun h ↦ hc1 (by linear_combination -(congrArg Prod.snd h)))
          · have hab_sub : a - b ≠ 0 := sub_ne_zero.mpr hab_eq
            have h4den : a + b ≠ 0 := fun h ↦ h4par (by linear_combination -h)
            let q1 : K × K := (0, d * b⁻¹)
            let q2 : K × K := (d * a⁻¹, 0)
            let q3 : K × K := ((d - b) * (a - b)⁻¹, (a - d) * (a - b)⁻¹)
            let q4 : K × K := ((r0 * d + b) * (r0 * (a + b))⁻¹,
              (r0 * d - a) * (r0 * (a + b))⁻¹)
            have h4den' : r0 * (a + b) ≠ 0 := mul_ne_zero hr0_0 h4den
            have hq1S : a * q1.1 + b * q1.2 = d := by dsimp only [q1]; field_simp; ring
            have hq2S : a * q2.1 + b * q2.2 = d := by dsimp only [q2]; field_simp; ring
            have hq3S : a * q3.1 + b * q3.2 = d := by dsimp only [q3]; field_simp; ring
            have hq4S : a * q4.1 + b * q4.2 = d := by
              refine mul_left_cancel₀ h4den' ?_
              calc (r0 * (a + b)) * (a * q4.1 + b * q4.2)
                  = (a * (r0 * d + b) + b * (r0 * d - a)) *
                      ((r0 * (a + b)) * (r0 * (a + b))⁻¹) := by
                    dsimp only [q4]; ring
                _ = a * (r0 * d + b) + b * (r0 * d - a) := by rw [mul_inv_cancel₀ h4den', mul_one]
                _ = (r0 * (a + b)) * d := by ring
            have hq3L : q3.2 = 1 - q3.1 := by dsimp only [q3]; field_simp; ring
            have hq4L : q4.2 = (-r0)⁻¹ * (1 - r0 * q4.1) := by
              refine mul_left_cancel₀ (neg_ne_zero.mpr hr0_0) (mul_left_cancel₀ h4den' ?_)
              calc (r0 * (a + b)) * ((-r0) * q4.2)
                  = (-r0) * (r0 * d - a) * ((r0 * (a + b)) * (r0 * (a + b))⁻¹) := by
                    dsimp only [q4]; ring
                _ = (-r0) * (r0 * d - a) := by rw [mul_inv_cancel₀ h4den', mul_one]
                _ = (r0 * (a + b)) * 1 -
                      r0 * (r0 * d + b) * ((r0 * (a + b)) * (r0 * (a + b))⁻¹) := by
                  rw [mul_inv_cancel₀ h4den', mul_one]; ring
                _ = (r0 * (a + b)) * ((-r0) * ((-r0)⁻¹ * (1 - r0 * q4.1))) := by
                  dsimp only [q4]
                  rw [← mul_assoc (-r0), mul_inv_cancel₀ (neg_ne_zero.mpr hr0_0), one_mul]
                  ring
            have hq1B : q1 ∈ B := hB1 _
            have hq2B : q2 ∈ B := hB2 _
            have hq3B : q3 ∈ B := by
              rw [show q3 = (q3.1, 1 - q3.1) from Prod.ext rfl hq3L]; exact hB3 q3.1
            have hq4B : q4 ∈ B := by
              rw [show q4 = (q4.1, (-r0)⁻¹ * (1 - r0 * q4.1)) from Prod.ext rfl hq4L]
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
                rw [mul_zero, sub_zero, mul_one] at h4'
                exact absurd h4'.symm (inv_ne_zero (neg_ne_zero.mpr hr0_0))
              by_cases h34 : q3 = q4
              · have hq3x : q3.1 = x34 := by
                  have hlin4 := hq3L.symm.trans (h34 ▸ hq4L)
                  field_simp at hlin4; dsimp only [x34]; field_simp
                  linear_combination hlin4 + r0 * q3.1 * h3
                have hq3_eq : q3 = (x34, y34) := Prod.ext hq3x (by
                  rw [hq3L, hq3x]; dsimp only [x34, y34]; linear_combination h3)
                have hxab : a * x34 + b * y34 = 0 := by
                  rw [hq3_eq] at hq3S; dsimp only at hq3S; linear_combination hq3S + hd0
                have hp6S : a * ((r0 + 1) * E⁻¹) + b * ((r0 - 1) * E⁻¹) = d := by
                  rw [hd0]; field_simp; rw [mul_zero]
                  have hxab' : a * (r0 + 1) + b * (r0 - 1) = 0 := by
                    have hmul : r0 * (a * x34 + b * y34) = -(a * (r0 + 1) + b * (r0 - 1)) := by
                      dsimp only [x34, y34]; field_simp; ring
                    rw [hxab, mul_zero] at hmul; linear_combination hmul
                  exact hxab'
                exact h3m hq1S hq3S hp6S hq1B hq3B hP6 h31
                  (by
                    rw [hq1_zero]; intro h
                    have hx := congrArg Prod.fst h; dsimp only at hx; field_simp at hx
                    rw [zero_mul] at hx; exact hr0_p1 hx.symm)
                  (by
                    rw [hq3_eq]; intro h
                    have hx := congrArg Prod.fst h; dsimp only [x34] at hx; field_simp at hx
                    have hfac : (r0 + 1) * (E + r0) = 0 := by linear_combination -hx
                    have hEr : E + r0 = 0 := (mul_eq_zero.mp hfac).resolve_left hr0_p1
                    have hsq : (r0 - 1) * (r0 + 1) = 0 := by
                      dsimp only [E] at hEr; linear_combination hEr
                    exact (mul_eq_zero.mp hsq).elim hr0_m1' hr0_p1)
              · exact h3m hq1S hq3S hq4S hq1B hq3B hq4B h31 h41 h34
            · by_cases h13 : q1 = q3
              · have hq1_01 : q1 = (0, 1) := Prod.ext rfl (by
                  have h3' := h13 ▸ hq3L; dsimp only [q1] at h3' ⊢; rw [sub_zero] at h3'; exact h3')
                have hdb : d = b := by
                  rw [hq1_01] at hq1S; dsimp only at hq1S; linear_combination -hq1S
                have h41 : q1 ≠ q4 := fun h ↦ by
                  have h4' := h ▸ hq4L; rw [hq1_01] at h4'; dsimp only at h4'
                  rw [mul_zero, sub_zero, mul_one] at h4'
                  have h4'' : r0 = -1 := by
                    have hneg1 : (-r0) = 1 := inv_eq_one.mp h4'.symm
                    linear_combination -hneg1
                  exact hr0_m1 h4''
                by_cases h24 : q2 = q4
                · have h0 : q2.2 = (-r0)⁻¹ * (1 - r0 * q2.1) := h24 ▸ hq4L
                  dsimp only [q2] at h0
                  have h0' : 1 - r0 * (d * a⁻¹) = 0 :=
                    mul_left_cancel₀ (inv_ne_zero (neg_ne_zero.mpr hr0_0))
                      (by rw [mul_zero]; exact h0.symm)
                  have hq2x : q2.1 = r0⁻¹ :=
                    eq_inv_of_mul_eq_one_right (by dsimp only [q2]; linear_combination -h0')
                  have hq2_eq : q2 = (r0⁻¹, 0) := Prod.ext hq2x rfl
                  have harb : a * r0⁻¹ = b := by
                    rw [hq2_eq] at hq2S; dsimp only at hq2S; linear_combination hq2S + hdb
                  have hp6S : a * ((r0 + 1) * E⁻¹) + b * ((r0 - 1) * E⁻¹) = d := by
                    rw [hdb]; field_simp
                    have har : a = b * r0 := by
                      calc a = (a * r0⁻¹) * r0 := by field_simp
                        _ = b * r0 := by rw [harb]
                    rw [har]; dsimp only [E]
                    linear_combination b * r0 * h3
                  exact h3m hq1S hq2S hp6S hq1B hq2B hP6 h12
                    (by
                      rw [hq1_01]; intro h
                      have hx := congrArg Prod.fst h; dsimp only at hx; field_simp at hx
                      rw [zero_mul] at hx; exact hr0_p1 hx.symm)
                    (by
                      rw [hq2_eq]; intro h
                      have hs := congrArg Prod.snd h; dsimp only at hs; field_simp at hs
                      rw [zero_mul] at hs; exact hr0_m1' hs.symm)
                · exact h3m hq1S hq2S hq4S hq1B hq2B hq4B h12 h41 h24
              · by_cases h23 : q2 = q3
                · have hq2_10 : q2 = (1, 0) := Prod.ext (by
                    have hlin3 := h23 ▸ hq3L; dsimp only [q2] at hlin3 ⊢
                    linear_combination hlin3) rfl
                  have hda : d = a := by
                    rw [hq2_10] at hq2S; dsimp only at hq2S; linear_combination -hq2S
                  have h42 : q2 ≠ q4 := fun h ↦ by
                    have h4' := h ▸ hq4L; rw [hq2_10] at h4'; dsimp only at h4'
                    field_simp at h4'; exact hr0_1 (by linear_combination -h4')
                  by_cases h14 : q1 = q4
                  · have hq1y : q1.2 = (-r0)⁻¹ := by
                      have h4' := h14 ▸ hq4L; dsimp only [q1] at h4' ⊢
                      rw [mul_zero, sub_zero, mul_one] at h4'; exact h4'
                    have hq1_eq : q1 = (0, (-r0)⁻¹) := Prod.ext rfl hq1y
                    have hbra : b * (-r0)⁻¹ = a := by
                      rw [hq1_eq] at hq1S; dsimp only at hq1S; linear_combination hq1S + hda
                    have hp5S : a * (1 + r0) + b * (1 : K) = d := by
                      rw [hda]
                      have hbr : b = -r0 * a := by
                        calc b = (b * (-r0)⁻¹) * (-r0) := by field_simp
                          _ = a * (-r0) := by rw [hbra]
                          _ = -r0 * a := by ring
                      rw [hbr]; ring
                    exact h3m hq1S hq2S hp5S hq1B hq2B hP5 h12
                      (by
                        rw [hq1_eq]; intro h
                        exact hr0_m1 (by linear_combination -(congrArg Prod.fst h)))
                      (by
                        rw [hq2_10]; intro h
                        exact hr0_0 (by linear_combination -(congrArg Prod.fst h)))
                  · exact h3m hq1S hq2S hq4S hq1B hq2B hq4B h12 h14 h42
                · exact h3m hq1S hq2S hq3S hq1B hq2B hq3B h12 h13 h23


end Papers.arxiv_2403_05677
