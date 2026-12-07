module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malcolm Hoong Wai Chen, "Elementary
   characterization of the Galois groups of $x^{12}+ax^6+b$", arXiv:2410.00870,
   https://arxiv.org/abs/2410.00870. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_00870.TransitiveGroups12
public import Papers.arxiv_2410_00870.SexticCavallo
public import Papers.arxiv_2410_00870.DodecicGalois

import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Candidate Degree-12 Galois Groups and Biquadratic Order Distinctions for `x^{12} + a x^6 + b`

This module formalizes the candidate degree-`12` permutation Galois groups for an irreducible
rational trinomial `f(x) = x^{12} + a x^6 + b` in `\mathbb{Q}[x]` across all realizable pairs
`(G_4, G_6)` of Galois groups of `g_4(x) = x^4 + a x^2 + b` and `g_6(x) = x^6 + a x^3 + b`,
together with the exact biquadratic radical degree equivalences distinguishing all candidate
groups of distinct orders.

## Main declarations

- `hasPermGaloisGroup_dodecicTrinomial_of_4T1_6T3`,
  `hasPermGaloisGroup_dodecicTrinomial_of_4T1_6T9`,
  `hasPermGaloisGroup_dodecicTrinomial_of_4T2_6T1`,
  `hasPermGaloisGroup_dodecicTrinomial_of_4T2_6T2`,
  `hasPermGaloisGroup_dodecicTrinomial_of_4T2_6T5`,
  `hasPermGaloisGroup_dodecicTrinomial_of_4T2_6T3`,
  `hasPermGaloisGroup_dodecicTrinomial_of_4T2_6T9`,
  `hasPermGaloisGroup_dodecicTrinomial_of_4T3_6T1`,
  `hasPermGaloisGroup_dodecicTrinomial_of_4T3_6T2`,
  `hasPermGaloisGroup_dodecicTrinomial_of_4T3_6T5`,
  `hasPermGaloisGroup_dodecicTrinomial_of_4T3_6T3`,
  `hasPermGaloisGroup_dodecicTrinomial_of_4T3_6T9`: candidate degree-`12` Galois groups for each
  pair `(G_4, G_6)`.
- `not_conj_of_mem_canonicalDegree12Groups`,
  `eq_of_hasPermGaloisGroup_of_mem_canonicalDegree12Groups`: pairwise non-conjugacy and canonical
  uniqueness for `canonicalDegree12Groups`.
- `hasPermGaloisGroup_dodecicTrinomial_12T3_iff_of_4T2_6T3`,
  `hasPermGaloisGroup_dodecicTrinomial_12T10_iff_of_4T2_6T3`,
  `hasPermGaloisGroup_dodecicTrinomial_12T16_iff_of_4T2_6T9`,
  `hasPermGaloisGroup_dodecicTrinomial_12T37_iff_of_4T2_6T9`,
  `hasPermGaloisGroup_dodecicTrinomial_12T12_or_12T13_iff_of_4T3_6T3`,
  `hasPermGaloisGroup_dodecicTrinomial_12T28_iff_of_4T3_6T3`,
  `hasPermGaloisGroup_dodecicTrinomial_12T38_iff_of_4T3_6T9`,
  `hasPermGaloisGroup_dodecicTrinomial_12T81_iff_of_4T3_6T9`: exact order-based biquadratic
  equivalences for `(G_4, G_6) \in \{(4T2, 6T3), (4T2, 6T9), (4T3, 6T3), (4T3, 6T9)\}`.

## Source correspondence

Corresponds to `dodecics-v2.tex` (`arXiv:2410.00870v3`),
Subsections `\label{G12a}` and `\label{G12b}`, lines 231–394.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_00870

open Polynomial Equiv Equiv.Perm

/-! ### 1. Wreath-coordinate, subgroup-order, and radical-degree helpers -/

private lemma zmod6_eq_zero_of_mod2_mod3 {u : ZMod 6} (h2 : u.val % 2 = 0)
    (h3 : u.val % 3 = 0) : u = 0 := by
  revert u h2 h3; decide

private lemma zmod6_eq_of_sum_mod2_diff_mod3 {u₀ u₁ : ZMod 6}
    (h2 : (u₀ + u₁).val % 2 = 0) (h3 : (u₀ - u₁).val % 3 = 0) : u₀ = u₁ := by
  revert u₀ u₁ h2 h3; decide

private lemma hasPermGaloisGroup_iff_of_exists_map_conj {f : ℚ[X]} {n : ℕ}
    {G₁ G₂ : Subgroup (Perm (Fin n))}
    (hconj : ∃ τ : Perm (Fin n), G₁.map (MulAut.conj τ).toMonoidHom = G₂) :
    f.HasPermGaloisGroup G₁ ↔ f.HasPermGaloisGroup G₂ := by
  obtain ⟨τ, rfl⟩ := hconj
  exact (Polynomial.hasPermGaloisGroup_map_conj_iff τ).symm

private lemma hasPermGaloisGroup_map_conj_toMonoidHom {f : ℚ[X]} {n : ℕ}
    {H : Subgroup (Perm (Fin n))} (τ : Perm (Fin n)) (h : f.HasPermGaloisGroup H) :
    f.HasPermGaloisGroup (H.map (MulAut.conj τ).toMonoidHom) :=
  (Polynomial.hasPermGaloisGroup_map_conj_iff τ).mpr h

private lemma hasPermGaloisGroup_of_le_wreathGroup12 {f : ℚ[X]}
    {K B : Subgroup (Perm (Fin 12))} (hperm : f.HasPermGaloisGroup K)
    (hK_le : K ≤ wreathGroup12) (hcard : Nat.card K = Nat.card B)
    (hmem : ∀ k s u₀ u₁, wreathPerm12 k s u₀ u₁ ∈ K → wreathPerm12 k s u₀ u₁ ∈ B) :
    f.HasPermGaloisGroup B := by
  have hsub : K ≤ B := by
    intro σ hσ
    obtain ⟨k, s, u₀, u₁, rfl⟩ := hK_le hσ
    exact hmem k s u₀ u₁ hσ
  exact Subgroup.eq_of_le_of_card_ge hsub hcard.ge ▸ hperm

private lemma nine_dvd_natCard_of_proj6 {a b : ℚ} {H : Subgroup (Perm (Fin 12))}
    {G₆ : Subgroup (Perm (Fin 6))} (hH_le : H ≤ wreathGroup12)
    (hproj : (sexticTrinomial a b).HasPermGaloisGroup
      ((H.subgroupOf wreathGroup12).map proj6OfWreath12))
    (h6 : (sexticTrinomial a b).HasPermGaloisGroup G₆) (h9 : 9 ∣ Nat.card G₆) :
    9 ∣ Nat.card H := by
  have hcard_eq : Nat.card ((H.subgroupOf wreathGroup12).map proj6OfWreath12) = Nat.card G₆ :=
    hproj.natCard_gal.symm.trans h6.natCard_gal
  have hdvd : Nat.card ((H.subgroupOf wreathGroup12).map proj6OfWreath12) ∣ Nat.card H := by
    rw [← Nat.card_congr (Subgroup.subgroupOfEquivOfLe hH_le).toEquiv]
    exact (H.subgroupOf wreathGroup12).card_map_dvd proj6OfWreath12
  exact h9.trans (hcard_eq ▸ hdvd)

private lemma not_isSquare_b_of_isSquare_b_mul {a b : ℚ}
    (hirr : Irreducible (dodecicTrinomial a b)) (hbd : IsSquare (b * (a ^ 2 - 4 * b))) :
    ¬ IsSquare b := by
  obtain ⟨hb_ne, _, _⟩ := ne_zero_of_irreducible_dodecic hirr
  rintro ⟨u, rfl⟩
  obtain ⟨v, hv⟩ := hbd
  have hu_ne : u ≠ 0 := fun h0 ↦ hb_ne (by simp [h0])
  apply not_isSquare_disc_quad_of_irreducible_dodecic hirr
  refine ⟨v / u, ?_⟩
  field_simp [hu_ne]
  linear_combination hv

private lemma not_exists_sb_of_not_isSquare_b {a b : ℚ} (hnb : ¬ IsSquare b) :
    ¬ ∃ sb : ℚ, sb ^ 2 = b ∧ (IsSquare (3 * (a + 2 * sb)) ∨ IsSquare (3 * (a - 2 * sb))) := by
  rintro ⟨sb, hsb, _⟩
  exact hnb ⟨sb, by linear_combination -hsb⟩

private lemma m2_eq_two_of_not_left {m2 : ℕ} {P₁ P₂ P₃ : Prop}
    (hm2_2 : m2 = 2 ↔ ¬ (P₁ ∧ P₂) ∧ (P₁ ∨ P₂ ∨ P₃)) (h1 : ¬ P₁) (h2 : P₂) :
    m2 = 2 :=
  hm2_2.mpr ⟨fun h ↦ h1 h.1, Or.inr (Or.inl h2)⟩

private lemma m2_eq_two_of_not_right {m2 : ℕ} {P₁ P₂ P₃ : Prop}
    (hm2_2 : m2 = 2 ↔ ¬ (P₁ ∧ P₂) ∧ (P₁ ∨ P₂ ∨ P₃)) (h1 : P₁) (h2 : ¬ P₂) :
    m2 = 2 :=
  hm2_2.mpr ⟨fun h ↦ h2 h.2, Or.inl h1⟩

private lemma m2_eq_two_of_third {m2 : ℕ} {P₁ P₂ P₃ : Prop}
    (hm2_2 : m2 = 2 ↔ ¬ (P₁ ∧ P₂) ∧ (P₁ ∨ P₂ ∨ P₃)) (h1 : ¬ P₁) (h3 : P₃) :
    m2 = 2 :=
  hm2_2.mpr ⟨fun h ↦ h1 h.1, Or.inr (Or.inr h3)⟩

private lemma m2_eq_four_of_none {m2 : ℕ} {P₁ P₂ P₃ : Prop}
    (hm2_4 : m2 = 4 ↔ ¬ (P₁ ∨ P₂ ∨ P₃)) (h1 : ¬ P₁) (h2 : ¬ P₂) (h3 : ¬ P₃) :
    m2 = 4 :=
  hm2_4.mpr fun h ↦ h.elim h1 fun h23 ↦ h23.elim h2 h3

/-! ### 2. Candidate degree-12 Galois groups for each `(G_4, G_6)` pair -/

/-- If `f(x) = x^{12} + a x^6 + b` is irreducible over `\mathbb{Q}`, `g_4(x) = x^4 + a x^2 + b`
realizes `group4T1`, and `g_6(x) = x^6 + a x^3 + b` realizes `group6T3`, then `f` realizes
`group12T11`. -/
theorem hasPermGaloisGroup_dodecicTrinomial_of_4T1_6T3 {a b : ℚ}
    (hirr : Irreducible (dodecicTrinomial a b))
    (h4 : (quarticBiquad a b).HasPermGaloisGroup group4T1)
    (h6 : (sexticTrinomial a b).HasPermGaloisGroup group6T3) :
    (dodecicTrinomial a b).HasPermGaloisGroup group12T11 := by
  have hbd : IsSquare (b * (a ^ 2 - 4 * b)) :=
    (hasPermGaloisGroup_quarticBiquad_4T1_iff (irreducible_quarticBiquad_of_dodecic hirr)).mp h4
  obtain ⟨hncav, hcub_or_red⟩ :=
    (hasPermGaloisGroup_sexticTrinomial_6T3_iff (irreducible_sexticTrinomial_of_dodecic hirr)).mp h6
  obtain ⟨H, hperm, hH_le, -, -, -, hsq_bd, -, -, -, -, hcube_b, hred_cub,
    m2, m3, -, -, hm2_2, -, -, hm3_one, -, hcard_H⟩ :=
    dodecicTrinomial_hasPermGaloisGroup_subgroup_wreathGroup12 hirr
  have hm2 : m2 = 2 := m2_eq_two_of_not_left hm2_2
    (not_or.mpr ⟨hncav, not_exists_sb_of_not_isSquare_b
      (not_isSquare_b_of_isSquare_b_mul hirr hbd)⟩)
    (Or.inr hbd)
  have hm3 : m3 = 1 := hm3_one hcub_or_red
  have hcard : Nat.card H = 24 := by rw [hcard_H, hm2, hm3]
  have hmod2 : ∀ k s u₀ u₁, wreathPerm12 k s u₀ u₁ ∈ H → (u₀ + u₁).val % 2 = s.toNat :=
    hsq_bd.mp hbd
  rcases hcub_or_red with hcube | hred
  · obtain ⟨r, hr, hmod3⟩ := hcube_b hcube
    obtain ⟨hH'_le, hcard', hsum2, -, -, -⟩ := conj_wreathPerm12_even_left r hr hH_le
    exact hasPermGaloisGroup_of_le_wreathGroup12
      (hasPermGaloisGroup_map_conj_toMonoidHom (wreathPerm12 false false r 0) hperm) hH'_le
      (by rw [hcard', hcard, natCard_group12T11]) fun k s u₀ u₁ hmem ↦
      mem_group12T11_iff.mpr ⟨k, s, u₀, u₁,
        ⟨(hsum2 (fun _ s' ↦ s'.toNat)).mpr hmod2 k s u₀ u₁ hmem, hmod3 k s u₀ u₁ hmem⟩, rfl⟩
  · obtain ⟨r, hr, hmod3⟩ := hred_cub hred
    obtain ⟨hH'_le, hcard', hsum2, -, -, -⟩ := conj_wreathPerm12_even_left r hr hH_le
    refine (hasPermGaloisGroup_iff_of_exists_map_conj exists_map_conj_group12T11_group12T11Alt).mpr
      (hasPermGaloisGroup_of_le_wreathGroup12
        (hasPermGaloisGroup_map_conj_toMonoidHom (wreathPerm12 false false r 0) hperm) hH'_le
        (by rw [hcard', hcard, natCard_group12T11Alt]) fun k s u₀ u₁ hmem ↦
        mem_group12T11Alt_iff.mpr ⟨k, s, u₀, u₁,
          ⟨(hsum2 (fun _ s' ↦ s'.toNat)).mpr hmod2 k s u₀ u₁ hmem, hmod3 k s u₀ u₁ hmem⟩, rfl⟩)

/-- If `f(x) = x^{12} + a x^6 + b` is irreducible over `\mathbb{Q}`, `g_4(x) = x^4 + a x^2 + b`
realizes `group4T1`, and `g_6(x) = x^6 + a x^3 + b` realizes `group6T9`, then `f` realizes
`group12T39`. -/
theorem hasPermGaloisGroup_dodecicTrinomial_of_4T1_6T9 {a b : ℚ}
    (hirr : Irreducible (dodecicTrinomial a b))
    (h4 : (quarticBiquad a b).HasPermGaloisGroup group4T1)
    (h6 : (sexticTrinomial a b).HasPermGaloisGroup group6T9) :
    (dodecicTrinomial a b).HasPermGaloisGroup group12T39 := by
  have hbd : IsSquare (b * (a ^ 2 - 4 * b)) :=
    (hasPermGaloisGroup_quarticBiquad_4T1_iff (irreducible_quarticBiquad_of_dodecic hirr)).mp h4
  obtain ⟨hncav, -, -⟩ :=
    (hasPermGaloisGroup_sexticTrinomial_6T9_iff (irreducible_sexticTrinomial_of_dodecic hirr)).mp h6
  obtain ⟨H, hperm, hH_le, -, hperm_g₆, -, hsq_bd, -, -, -, -, -, -,
    m2, m3, -, -, hm2_2, -, -, -, hm3_three, hcard_H⟩ :=
    dodecicTrinomial_hasPermGaloisGroup_subgroup_wreathGroup12 hirr
  have hm2 : m2 = 2 := m2_eq_two_of_not_left hm2_2
    (not_or.mpr ⟨hncav, not_exists_sb_of_not_isSquare_b
      (not_isSquare_b_of_isSquare_b_mul hirr hbd)⟩)
    (Or.inr hbd)
  have hm3 : m3 = 3 := hm3_three
    (nine_dvd_natCard_of_proj6 hH_le hperm_g₆ h6 (by rw [natCard_group6T9]; decide))
  exact hasPermGaloisGroup_of_le_wreathGroup12 hperm hH_le
    (by rw [hcard_H, hm2, hm3, natCard_group12T39]) fun k s u₀ u₁ hmem ↦
    mem_group12T39_iff.mpr ⟨k, s, u₀, u₁, hsq_bd.mp hbd k s u₀ u₁ hmem, rfl⟩

/-- If `f(x) = x^{12} + a x^6 + b` is irreducible over `\mathbb{Q}`, `g_4(x) = x^4 + a x^2 + b`
realizes `group4T2`, and `g_6(x) = x^6 + a x^3 + b` realizes `group6T1`, then `f` realizes
`group12T2`. -/
theorem hasPermGaloisGroup_dodecicTrinomial_of_4T2_6T1 {a b : ℚ}
    (hirr : Irreducible (dodecicTrinomial a b))
    (h4 : (quarticBiquad a b).HasPermGaloisGroup group4T2)
    (h6 : (sexticTrinomial a b).HasPermGaloisGroup group6T1) :
    (dodecicTrinomial a b).HasPermGaloisGroup group12T2 := by
  have hb_sq : IsSquare b :=
    (hasPermGaloisGroup_quarticBiquad_4T2_iff (irreducible_quarticBiquad_of_dodecic hirr)).mp h4
  obtain ⟨hcav, hcube, -⟩ :=
    (hasPermGaloisGroup_sexticTrinomial_6T1_iff (irreducible_sexticTrinomial_of_dodecic hirr)).mp h6
  obtain ⟨H, hperm, hH_le, -, -, hsq_b, -, -, -, hsq_cav, -, hcube_b, -,
    m2, m3, -, hm2_1, -, -, -, hm3_one, -, hcard_H⟩ :=
    dodecicTrinomial_hasPermGaloisGroup_subgroup_wreathGroup12 hirr
  have hm2 : m2 = 1 := hm2_1.mpr ⟨Or.inl hcav, Or.inl hb_sq⟩
  have hm3 : m3 = 1 := hm3_one (Or.inl hcube)
  obtain ⟨r, hr, hmod3⟩ := hcube_b hcube
  obtain ⟨hH'_le, hcard', hsum2, -, hks, -⟩ := conj_wreathPerm12_even_left r hr hH_le
  refine (hasPermGaloisGroup_iff_of_exists_map_conj exists_map_conj_group12T2Diag_group12T2).mp
    (hasPermGaloisGroup_of_le_wreathGroup12
      (hasPermGaloisGroup_map_conj_toMonoidHom (wreathPerm12 false false r 0) hperm) hH'_le
      (by rw [hcard', hcard_H, hm2, hm3, natCard_group12T2Diag]) fun k s u₀ u₁ hmem ↦ ?_)
  have h2 := (hsum2 (fun _ _ ↦ 0)).mpr (hsq_b.mp hb_sq) k s u₀ u₁ hmem
  exact mem_group12T2Diag_iff.mpr ⟨k, s, u₀, u₁,
    ⟨hks.mpr (hsq_cav.mp hcav) k s u₀ u₁ hmem,
      zmod6_eq_zero_of_mod2_mod3 h2 (hmod3 k s u₀ u₁ hmem)⟩,
    rfl⟩

/-- If `f(x) = x^{12} + a x^6 + b` is irreducible over `\mathbb{Q}`, `g_4(x) = x^4 + a x^2 + b`
realizes `group4T2`, and `g_6(x) = x^6 + a x^3 + b` realizes `group6T2`, then `f` realizes
`group12T3`. -/
theorem hasPermGaloisGroup_dodecicTrinomial_of_4T2_6T2 {a b : ℚ}
    (hirr : Irreducible (dodecicTrinomial a b))
    (h4 : (quarticBiquad a b).HasPermGaloisGroup group4T2)
    (h6 : (sexticTrinomial a b).HasPermGaloisGroup group6T2) :
    (dodecicTrinomial a b).HasPermGaloisGroup group12T3 := by
  have hb_sq : IsSquare b :=
    (hasPermGaloisGroup_quarticBiquad_4T2_iff (irreducible_quarticBiquad_of_dodecic hirr)).mp h4
  obtain ⟨hcav, hred⟩ :=
    (hasPermGaloisGroup_sexticTrinomial_6T2_iff (irreducible_sexticTrinomial_of_dodecic hirr)).mp h6
  obtain ⟨H, hperm, hH_le, -, -, hsq_b, -, -, -, hsq_cav, -, -, hred_cub,
    m2, m3, -, hm2_1, -, -, -, hm3_one, -, hcard_H⟩ :=
    dodecicTrinomial_hasPermGaloisGroup_subgroup_wreathGroup12 hirr
  have hm2 : m2 = 1 := hm2_1.mpr ⟨Or.inl hcav, Or.inl hb_sq⟩
  have hm3 : m3 = 1 := hm3_one (Or.inr hred)
  obtain ⟨r, hr, hmod3⟩ := hred_cub hred
  obtain ⟨hH'_le, hcard', hsum2, -, hks, -⟩ := conj_wreathPerm12_even_left r hr hH_le
  refine (hasPermGaloisGroup_iff_of_exists_map_conj exists_map_conj_group12T3Diag_group12T3).mp
    (hasPermGaloisGroup_of_le_wreathGroup12
      (hasPermGaloisGroup_map_conj_toMonoidHom (wreathPerm12 false false r 0) hperm) hH'_le
      (by rw [hcard', hcard_H, hm2, hm3, natCard_group12T3Diag]) fun k s u₀ u₁ hmem ↦ ?_)
  have h2 := (hsum2 (fun _ _ ↦ 0)).mpr (hsq_b.mp hb_sq) k s u₀ u₁ hmem
  exact mem_group12T3Diag_iff.mpr ⟨k, s, u₀, u₁,
    ⟨hks.mpr (hsq_cav.mp hcav) k s u₀ u₁ hmem,
      zmod6_eq_of_sum_mod2_diff_mod3 h2 (hmod3 k s u₀ u₁ hmem)⟩,
    rfl⟩

/-- If `f(x) = x^{12} + a x^6 + b` is irreducible over `\mathbb{Q}`, `g_4(x) = x^4 + a x^2 + b`
realizes `group4T2`, and `g_6(x) = x^6 + a x^3 + b` realizes `group6T5`, then `f` realizes
`group12T18`. -/
theorem hasPermGaloisGroup_dodecicTrinomial_of_4T2_6T5 {a b : ℚ}
    (hirr : Irreducible (dodecicTrinomial a b))
    (h4 : (quarticBiquad a b).HasPermGaloisGroup group4T2)
    (h6 : (sexticTrinomial a b).HasPermGaloisGroup group6T5) :
    (dodecicTrinomial a b).HasPermGaloisGroup group12T18 := by
  have hb_sq : IsSquare b :=
    (hasPermGaloisGroup_quarticBiquad_4T2_iff (irreducible_quarticBiquad_of_dodecic hirr)).mp h4
  obtain ⟨hcav, -, -⟩ :=
    (hasPermGaloisGroup_sexticTrinomial_6T5_iff (irreducible_sexticTrinomial_of_dodecic hirr)).mp h6
  obtain ⟨H, hperm, hH_le, -, hperm_g₆, hsq_b, -, -, -, hsq_cav, -, -, -,
    m2, m3, -, hm2_1, -, -, -, -, hm3_three, hcard_H⟩ :=
    dodecicTrinomial_hasPermGaloisGroup_subgroup_wreathGroup12 hirr
  have hm2 : m2 = 1 := hm2_1.mpr ⟨Or.inl hcav, Or.inl hb_sq⟩
  have hm3 : m3 = 3 := hm3_three
    (nine_dvd_natCard_of_proj6 hH_le hperm_g₆ h6 (by rw [natCard_group6T5]; decide))
  refine (hasPermGaloisGroup_iff_of_exists_map_conj exists_map_conj_group12T18Diag_group12T18).mp
    (hasPermGaloisGroup_of_le_wreathGroup12 hperm hH_le
      (by rw [hcard_H, hm2, hm3, natCard_group12T18Diag]) fun k s u₀ u₁ hmem ↦
      mem_group12T18Diag_iff.mpr ⟨k, s, u₀, u₁,
        ⟨hsq_cav.mp hcav k s u₀ u₁ hmem, hsq_b.mp hb_sq k s u₀ u₁ hmem⟩, rfl⟩)

private lemma hasPermGaloisGroup_12T3_of_4T2_6T3_sq {a b : ℚ}
    (hirr : Irreducible (dodecicTrinomial a b))
    (h4 : (quarticBiquad a b).HasPermGaloisGroup group4T2)
    (h6 : (sexticTrinomial a b).HasPermGaloisGroup group6T3)
    (hsb : ∃ sb : ℚ, sb ^ 2 = b ∧ (IsSquare (3 * (a + 2 * sb)) ∨ IsSquare (3 * (a - 2 * sb)))) :
    (dodecicTrinomial a b).HasPermGaloisGroup group12T3 := by
  have hb_sq : IsSquare b :=
    (hasPermGaloisGroup_quarticBiquad_4T2_iff (irreducible_quarticBiquad_of_dodecic hirr)).mp h4
  obtain ⟨-, hcub_or_red⟩ :=
    (hasPermGaloisGroup_sexticTrinomial_6T3_iff (irreducible_sexticTrinomial_of_dodecic hirr)).mp h6
  obtain ⟨H, hperm, hH_le, -, -, hsq_b, -, -, -, -, hsq_sb, hcube_b, hred_cub,
    m2, m3, -, hm2_1, -, -, -, hm3_one, -, hcard_H⟩ :=
    dodecicTrinomial_hasPermGaloisGroup_subgroup_wreathGroup12 hirr
  have hm2 : m2 = 1 := hm2_1.mpr ⟨Or.inr hsb, Or.inl hb_sq⟩
  have hm3 : m3 = 1 := hm3_one hcub_or_red
  have hcard : Nat.card H = 12 := by rw [hcard_H, hm2, hm3]
  have hmod2 : ∀ k s u₀ u₁, wreathPerm12 k s u₀ u₁ ∈ H → (u₀ + u₁).val % 2 = 0 := hsq_b.mp hb_sq
  obtain ⟨sb, hsb_eq, hsb_or⟩ := hsb
  have hu0_or := (hsq_sb sb hsb_eq).mp hsb_or
  rcases hcub_or_red with hcube | hred
  · obtain ⟨r, hr, hmod3⟩ := hcube_b hcube
    obtain ⟨hH'_le, hcard', hsum2, hu0_2, -, -⟩ := conj_wreathPerm12_even_left r hr hH_le
    have hperm' := hasPermGaloisGroup_map_conj_toMonoidHom (wreathPerm12 false false r 0) hperm
    have hanti : ∀ k s u₀ u₁,
        wreathPerm12 k s u₀ u₁ ∈ H.map (MulAut.conj (wreathPerm12 false false r 0)).toMonoidHom →
        u₀ + u₁ = 0 := fun k s u₀ u₁ hmem ↦
      zmod6_eq_zero_of_mod2_mod3 ((hsum2 (fun _ _ ↦ 0)).mpr hmod2 k s u₀ u₁ hmem)
        (hmod3 k s u₀ u₁ hmem)
    rcases hu0_or with hu_sk | hu_k
    · exact (hasPermGaloisGroup_iff_of_exists_map_conj
        exists_map_conj_group12T3BranchB_group12T3).mp
        (hasPermGaloisGroup_of_le_wreathGroup12 hperm' hH'_le
          (by rw [hcard', hcard, natCard_group12T3BranchB]) fun k s u₀ u₁ hmem ↦
          mem_group12T3BranchB_iff.mpr ⟨k, s, u₀, u₁,
            ⟨hanti k s u₀ u₁ hmem,
              (hu0_2 (fun k' s' ↦ (xor s' k').toNat)).mpr hu_sk k s u₀ u₁ hmem⟩,
            rfl⟩)
    · exact (hasPermGaloisGroup_iff_of_exists_map_conj
        exists_map_conj_group12T3BranchA_group12T3).mp
        (hasPermGaloisGroup_of_le_wreathGroup12 hperm' hH'_le
          (by rw [hcard', hcard, natCard_group12T3BranchA]) fun k s u₀ u₁ hmem ↦
          mem_group12T3BranchA_iff.mpr ⟨k, s, u₀, u₁,
            ⟨hanti k s u₀ u₁ hmem, (hu0_2 (fun k' _ ↦ k'.toNat)).mpr hu_k k s u₀ u₁ hmem⟩, rfl⟩)
  · obtain ⟨r, hr, hmod3⟩ := hred_cub hred
    obtain ⟨hH'_le, hcard', hsum2, hu0_2, -, -⟩ := conj_wreathPerm12_even_left r hr hH_le
    have hperm' := hasPermGaloisGroup_map_conj_toMonoidHom (wreathPerm12 false false r 0) hperm
    have hdiag : ∀ k s u₀ u₁,
        wreathPerm12 k s u₀ u₁ ∈ H.map (MulAut.conj (wreathPerm12 false false r 0)).toMonoidHom →
        u₀ = u₁ := fun k s u₀ u₁ hmem ↦
      zmod6_eq_of_sum_mod2_diff_mod3 ((hsum2 (fun _ _ ↦ 0)).mpr hmod2 k s u₀ u₁ hmem)
        (hmod3 k s u₀ u₁ hmem)
    rcases hu0_or with hu_sk | hu_k
    · exact (hasPermGaloisGroup_iff_of_exists_map_conj
        exists_map_conj_group12T3BranchD_group12T3).mp
        (hasPermGaloisGroup_of_le_wreathGroup12 hperm' hH'_le
          (by rw [hcard', hcard, natCard_group12T3BranchD]) fun k s u₀ u₁ hmem ↦
          mem_group12T3BranchD_iff.mpr ⟨k, s, u₀, u₁,
            ⟨hdiag k s u₀ u₁ hmem,
              (hu0_2 (fun k' s' ↦ (xor s' k').toNat)).mpr hu_sk k s u₀ u₁ hmem⟩,
            rfl⟩)
    · exact (hasPermGaloisGroup_iff_of_exists_map_conj
        exists_map_conj_group12T3BranchC_group12T3).mp
        (hasPermGaloisGroup_of_le_wreathGroup12 hperm' hH'_le
          (by rw [hcard', hcard, natCard_group12T3BranchC]) fun k s u₀ u₁ hmem ↦
          mem_group12T3BranchC_iff.mpr ⟨k, s, u₀, u₁,
            ⟨hdiag k s u₀ u₁ hmem, (hu0_2 (fun k' _ ↦ k'.toNat)).mpr hu_k k s u₀ u₁ hmem⟩, rfl⟩)

private lemma hasPermGaloisGroup_12T10_of_4T2_6T3_not_sq {a b : ℚ}
    (hirr : Irreducible (dodecicTrinomial a b))
    (h4 : (quarticBiquad a b).HasPermGaloisGroup group4T2)
    (h6 : (sexticTrinomial a b).HasPermGaloisGroup group6T3)
    (hnsb : ¬ ∃ sb : ℚ, sb ^ 2 = b ∧ (IsSquare (3 * (a + 2 * sb)) ∨ IsSquare (3 * (a - 2 * sb)))) :
    (dodecicTrinomial a b).HasPermGaloisGroup group12T10 := by
  have hb_sq : IsSquare b :=
    (hasPermGaloisGroup_quarticBiquad_4T2_iff (irreducible_quarticBiquad_of_dodecic hirr)).mp h4
  obtain ⟨hncav, hcub_or_red⟩ :=
    (hasPermGaloisGroup_sexticTrinomial_6T3_iff (irreducible_sexticTrinomial_of_dodecic hirr)).mp h6
  obtain ⟨H, hperm, hH_le, -, -, hsq_b, -, -, -, -, -, hcube_b, hred_cub,
    m2, m3, -, -, hm2_2, -, -, hm3_one, -, hcard_H⟩ :=
    dodecicTrinomial_hasPermGaloisGroup_subgroup_wreathGroup12 hirr
  have hm2 : m2 = 2 := m2_eq_two_of_not_left hm2_2 (not_or.mpr ⟨hncav, hnsb⟩) (Or.inl hb_sq)
  have hm3 : m3 = 1 := hm3_one hcub_or_red
  have hcard : Nat.card H = 24 := by rw [hcard_H, hm2, hm3]
  have hmod2 : ∀ k s u₀ u₁, wreathPerm12 k s u₀ u₁ ∈ H → (u₀ + u₁).val % 2 = 0 := hsq_b.mp hb_sq
  rcases hcub_or_red with hcube | hred
  · obtain ⟨r, hr, hmod3⟩ := hcube_b hcube
    obtain ⟨hH'_le, hcard', hsum2, -, -, -⟩ := conj_wreathPerm12_even_left r hr hH_le
    exact hasPermGaloisGroup_of_le_wreathGroup12
      (hasPermGaloisGroup_map_conj_toMonoidHom (wreathPerm12 false false r 0) hperm) hH'_le
      (by rw [hcard', hcard, natCard_group12T10]) fun k s u₀ u₁ hmem ↦
      mem_group12T10_iff.mpr ⟨k, s, u₀, u₁, zmod6_eq_zero_of_mod2_mod3
        ((hsum2 (fun _ _ ↦ 0)).mpr hmod2 k s u₀ u₁ hmem) (hmod3 k s u₀ u₁ hmem), rfl⟩
  · obtain ⟨r, hr, hmod3⟩ := hred_cub hred
    obtain ⟨hH'_le, hcard', hsum2, -, -, -⟩ := conj_wreathPerm12_even_left r hr hH_le
    exact (hasPermGaloisGroup_iff_of_exists_map_conj exists_map_conj_group12T10_group12T10Alt).mpr
      (hasPermGaloisGroup_of_le_wreathGroup12
        (hasPermGaloisGroup_map_conj_toMonoidHom (wreathPerm12 false false r 0) hperm) hH'_le
        (by rw [hcard', hcard, natCard_group12T10Alt]) fun k s u₀ u₁ hmem ↦
        mem_group12T10Alt_iff.mpr ⟨k, s, u₀, u₁, zmod6_eq_of_sum_mod2_diff_mod3
          ((hsum2 (fun _ _ ↦ 0)).mpr hmod2 k s u₀ u₁ hmem) (hmod3 k s u₀ u₁ hmem), rfl⟩)

/-- If `f(x) = x^{12} + a x^6 + b` is irreducible over `\mathbb{Q}`, `g_4(x) = x^4 + a x^2 + b`
realizes `group4T2`, and `g_6(x) = x^6 + a x^3 + b` realizes `group6T3`, then `f` realizes either
`group12T3` or `group12T10`. -/
theorem hasPermGaloisGroup_dodecicTrinomial_of_4T2_6T3 {a b : ℚ}
    (hirr : Irreducible (dodecicTrinomial a b))
    (h4 : (quarticBiquad a b).HasPermGaloisGroup group4T2)
    (h6 : (sexticTrinomial a b).HasPermGaloisGroup group6T3) :
    (dodecicTrinomial a b).HasPermGaloisGroup group12T3 ∨
      (dodecicTrinomial a b).HasPermGaloisGroup group12T10 := by
  by_cases hsb :
      ∃ sb : ℚ, sb ^ 2 = b ∧ (IsSquare (3 * (a + 2 * sb)) ∨ IsSquare (3 * (a - 2 * sb)))
  · exact Or.inl (hasPermGaloisGroup_12T3_of_4T2_6T3_sq hirr h4 h6 hsb)
  · exact Or.inr (hasPermGaloisGroup_12T10_of_4T2_6T3_not_sq hirr h4 h6 hsb)

private lemma hasPermGaloisGroup_12T16_of_4T2_6T9_sq {a b : ℚ}
    (hirr : Irreducible (dodecicTrinomial a b))
    (h4 : (quarticBiquad a b).HasPermGaloisGroup group4T2)
    (h6 : (sexticTrinomial a b).HasPermGaloisGroup group6T9)
    (hsb : ∃ sb : ℚ, sb ^ 2 = b ∧ (IsSquare (3 * (a + 2 * sb)) ∨ IsSquare (3 * (a - 2 * sb)))) :
    (dodecicTrinomial a b).HasPermGaloisGroup group12T16 := by
  have hb_sq : IsSquare b :=
    (hasPermGaloisGroup_quarticBiquad_4T2_iff (irreducible_quarticBiquad_of_dodecic hirr)).mp h4
  obtain ⟨H, hperm, hH_le, -, hperm_g₆, hsq_b, -, -, -, -, hsq_sb, -, -,
    m2, m3, -, hm2_1, -, -, -, -, hm3_three, hcard_H⟩ :=
    dodecicTrinomial_hasPermGaloisGroup_subgroup_wreathGroup12 hirr
  have hm2 : m2 = 1 := hm2_1.mpr ⟨Or.inr hsb, Or.inl hb_sq⟩
  have hm3 : m3 = 3 := hm3_three
    (nine_dvd_natCard_of_proj6 hH_le hperm_g₆ h6 (by rw [natCard_group6T9]; decide))
  have hcard : Nat.card H = 36 := by rw [hcard_H, hm2, hm3]
  have hmod2 : ∀ k s u₀ u₁, wreathPerm12 k s u₀ u₁ ∈ H → (u₀ + u₁).val % 2 = 0 := hsq_b.mp hb_sq
  obtain ⟨sb, hsb_eq, hsb_or⟩ := hsb
  rcases (hsq_sb sb hsb_eq).mp hsb_or with hu_sk | hu_k
  · exact hasPermGaloisGroup_of_le_wreathGroup12 hperm hH_le
      (by rw [hcard, natCard_group12T16]) fun k s u₀ u₁ hmem ↦
      mem_group12T16_iff.mpr ⟨k, s, u₀, u₁, ⟨hmod2 k s u₀ u₁ hmem, hu_sk k s u₀ u₁ hmem⟩, rfl⟩
  · exact (hasPermGaloisGroup_iff_of_exists_map_conj exists_map_conj_group12T16Alt_group12T16).mp
      (hasPermGaloisGroup_of_le_wreathGroup12 hperm hH_le
        (by rw [hcard, natCard_group12T16Alt]) fun k s u₀ u₁ hmem ↦
        mem_group12T16Alt_iff.mpr ⟨k, s, u₀, u₁, ⟨hmod2 k s u₀ u₁ hmem, hu_k k s u₀ u₁ hmem⟩, rfl⟩)

private lemma hasPermGaloisGroup_12T37_of_4T2_6T9_not_sq {a b : ℚ}
    (hirr : Irreducible (dodecicTrinomial a b))
    (h4 : (quarticBiquad a b).HasPermGaloisGroup group4T2)
    (h6 : (sexticTrinomial a b).HasPermGaloisGroup group6T9)
    (hnsb : ¬ ∃ sb : ℚ, sb ^ 2 = b ∧ (IsSquare (3 * (a + 2 * sb)) ∨ IsSquare (3 * (a - 2 * sb)))) :
    (dodecicTrinomial a b).HasPermGaloisGroup group12T37 := by
  have hb_sq : IsSquare b :=
    (hasPermGaloisGroup_quarticBiquad_4T2_iff (irreducible_quarticBiquad_of_dodecic hirr)).mp h4
  obtain ⟨hncav, -, -⟩ :=
    (hasPermGaloisGroup_sexticTrinomial_6T9_iff (irreducible_sexticTrinomial_of_dodecic hirr)).mp h6
  obtain ⟨H, hperm, hH_le, -, hperm_g₆, hsq_b, -, -, -, -, -, -, -,
    m2, m3, -, -, hm2_2, -, -, -, hm3_three, hcard_H⟩ :=
    dodecicTrinomial_hasPermGaloisGroup_subgroup_wreathGroup12 hirr
  have hm2 : m2 = 2 := m2_eq_two_of_not_left hm2_2 (not_or.mpr ⟨hncav, hnsb⟩) (Or.inl hb_sq)
  have hm3 : m3 = 3 := hm3_three
    (nine_dvd_natCard_of_proj6 hH_le hperm_g₆ h6 (by rw [natCard_group6T9]; decide))
  exact hasPermGaloisGroup_of_le_wreathGroup12 hperm hH_le
    (by rw [hcard_H, hm2, hm3, natCard_group12T37]) fun k s u₀ u₁ hmem ↦
    mem_group12T37_iff.mpr ⟨k, s, u₀, u₁, hsq_b.mp hb_sq k s u₀ u₁ hmem, rfl⟩

/-- If `f(x) = x^{12} + a x^6 + b` is irreducible over `\mathbb{Q}`, `g_4(x) = x^4 + a x^2 + b`
realizes `group4T2`, and `g_6(x) = x^6 + a x^3 + b` realizes `group6T9`, then `f` realizes either
`group12T16` or `group12T37`. -/
theorem hasPermGaloisGroup_dodecicTrinomial_of_4T2_6T9 {a b : ℚ}
    (hirr : Irreducible (dodecicTrinomial a b))
    (h4 : (quarticBiquad a b).HasPermGaloisGroup group4T2)
    (h6 : (sexticTrinomial a b).HasPermGaloisGroup group6T9) :
    (dodecicTrinomial a b).HasPermGaloisGroup group12T16 ∨
      (dodecicTrinomial a b).HasPermGaloisGroup group12T37 := by
  by_cases hsb :
      ∃ sb : ℚ, sb ^ 2 = b ∧ (IsSquare (3 * (a + 2 * sb)) ∨ IsSquare (3 * (a - 2 * sb)))
  · exact Or.inl (hasPermGaloisGroup_12T16_of_4T2_6T9_sq hirr h4 h6 hsb)
  · exact Or.inr (hasPermGaloisGroup_12T37_of_4T2_6T9_not_sq hirr h4 h6 hsb)

/-- If `f(x) = x^{12} + a x^6 + b` is irreducible over `\mathbb{Q}`, `g_4(x) = x^4 + a x^2 + b`
realizes `group4T3`, and `g_6(x) = x^6 + a x^3 + b` realizes `group6T1`, then `f` realizes
`group12T14`. -/
theorem hasPermGaloisGroup_dodecicTrinomial_of_4T3_6T1 {a b : ℚ}
    (hirr : Irreducible (dodecicTrinomial a b))
    (h4 : (quarticBiquad a b).HasPermGaloisGroup group4T3)
    (h6 : (sexticTrinomial a b).HasPermGaloisGroup group6T1) :
    (dodecicTrinomial a b).HasPermGaloisGroup group12T14 := by
  obtain ⟨hnb, hnbd⟩ :=
    (hasPermGaloisGroup_quarticBiquad_4T3_iff (irreducible_quarticBiquad_of_dodecic hirr)).mp h4
  obtain ⟨hcav, hcube, -⟩ :=
    (hasPermGaloisGroup_sexticTrinomial_6T1_iff (irreducible_sexticTrinomial_of_dodecic hirr)).mp h6
  obtain ⟨H, hperm, hH_le, -, -, -, -, -, -, hsq_cav, -, hcube_b, -,
    m2, m3, -, -, hm2_2, -, -, hm3_one, -, hcard_H⟩ :=
    dodecicTrinomial_hasPermGaloisGroup_subgroup_wreathGroup12 hirr
  have hm2 : m2 = 2 := m2_eq_two_of_not_right hm2_2 (Or.inl hcav) (not_or.mpr ⟨hnb, hnbd⟩)
  have hm3 : m3 = 1 := hm3_one (Or.inl hcube)
  obtain ⟨r, hr, hmod3⟩ := hcube_b hcube
  obtain ⟨hH'_le, hcard', -, -, hks, -⟩ := conj_wreathPerm12_even_left r hr hH_le
  exact (hasPermGaloisGroup_iff_of_exists_map_conj exists_map_conj_group12T14Diag_group12T14).mp
    (hasPermGaloisGroup_of_le_wreathGroup12
      (hasPermGaloisGroup_map_conj_toMonoidHom (wreathPerm12 false false r 0) hperm) hH'_le
      (by rw [hcard', hcard_H, hm2, hm3, natCard_group12T14Diag]) fun k s u₀ u₁ hmem ↦
      mem_group12T14Diag_iff.mpr ⟨k, s, u₀, u₁,
        ⟨hks.mpr (hsq_cav.mp hcav) k s u₀ u₁ hmem, hmod3 k s u₀ u₁ hmem⟩, rfl⟩)

/-- If `f(x) = x^{12} + a x^6 + b` is irreducible over `\mathbb{Q}`, `g_4(x) = x^4 + a x^2 + b`
realizes `group4T3`, and `g_6(x) = x^6 + a x^3 + b` realizes `group6T2`, then `f` realizes
`group12T15`. -/
theorem hasPermGaloisGroup_dodecicTrinomial_of_4T3_6T2 {a b : ℚ}
    (hirr : Irreducible (dodecicTrinomial a b))
    (h4 : (quarticBiquad a b).HasPermGaloisGroup group4T3)
    (h6 : (sexticTrinomial a b).HasPermGaloisGroup group6T2) :
    (dodecicTrinomial a b).HasPermGaloisGroup group12T15 := by
  obtain ⟨hnb, hnbd⟩ :=
    (hasPermGaloisGroup_quarticBiquad_4T3_iff (irreducible_quarticBiquad_of_dodecic hirr)).mp h4
  obtain ⟨hcav, hred⟩ :=
    (hasPermGaloisGroup_sexticTrinomial_6T2_iff (irreducible_sexticTrinomial_of_dodecic hirr)).mp h6
  obtain ⟨H, hperm, hH_le, -, -, -, -, -, -, hsq_cav, -, -, hred_cub,
    m2, m3, -, -, hm2_2, -, -, hm3_one, -, hcard_H⟩ :=
    dodecicTrinomial_hasPermGaloisGroup_subgroup_wreathGroup12 hirr
  have hm2 : m2 = 2 := m2_eq_two_of_not_right hm2_2 (Or.inl hcav) (not_or.mpr ⟨hnb, hnbd⟩)
  have hm3 : m3 = 1 := hm3_one (Or.inr hred)
  obtain ⟨r, hr, hmod3⟩ := hred_cub hred
  obtain ⟨hH'_le, hcard', -, -, hks, -⟩ := conj_wreathPerm12_even_left r hr hH_le
  exact (hasPermGaloisGroup_iff_of_exists_map_conj exists_map_conj_group12T15Diag_group12T15).mp
    (hasPermGaloisGroup_of_le_wreathGroup12
      (hasPermGaloisGroup_map_conj_toMonoidHom (wreathPerm12 false false r 0) hperm) hH'_le
      (by rw [hcard', hcard_H, hm2, hm3, natCard_group12T15Diag]) fun k s u₀ u₁ hmem ↦
      mem_group12T15Diag_iff.mpr ⟨k, s, u₀, u₁,
        ⟨hks.mpr (hsq_cav.mp hcav) k s u₀ u₁ hmem, hmod3 k s u₀ u₁ hmem⟩, rfl⟩)

/-- If `f(x) = x^{12} + a x^6 + b` is irreducible over `\mathbb{Q}`, `g_4(x) = x^4 + a x^2 + b`
realizes `group4T3`, and `g_6(x) = x^6 + a x^3 + b` realizes `group6T5`, then `f` realizes
`group12T42`. -/
theorem hasPermGaloisGroup_dodecicTrinomial_of_4T3_6T5 {a b : ℚ}
    (hirr : Irreducible (dodecicTrinomial a b))
    (h4 : (quarticBiquad a b).HasPermGaloisGroup group4T3)
    (h6 : (sexticTrinomial a b).HasPermGaloisGroup group6T5) :
    (dodecicTrinomial a b).HasPermGaloisGroup group12T42 := by
  obtain ⟨hnb, hnbd⟩ :=
    (hasPermGaloisGroup_quarticBiquad_4T3_iff (irreducible_quarticBiquad_of_dodecic hirr)).mp h4
  obtain ⟨hcav, -, -⟩ :=
    (hasPermGaloisGroup_sexticTrinomial_6T5_iff (irreducible_sexticTrinomial_of_dodecic hirr)).mp h6
  obtain ⟨H, hperm, hH_le, -, hperm_g₆, -, -, -, -, hsq_cav, -, -, -,
    m2, m3, -, -, hm2_2, -, -, -, hm3_three, hcard_H⟩ :=
    dodecicTrinomial_hasPermGaloisGroup_subgroup_wreathGroup12 hirr
  have hm2 : m2 = 2 := m2_eq_two_of_not_right hm2_2 (Or.inl hcav) (not_or.mpr ⟨hnb, hnbd⟩)
  have hm3 : m3 = 3 := hm3_three
    (nine_dvd_natCard_of_proj6 hH_le hperm_g₆ h6 (by rw [natCard_group6T5]; decide))
  exact (hasPermGaloisGroup_iff_of_exists_map_conj exists_map_conj_group12T42Diag_group12T42).mp
    (hasPermGaloisGroup_of_le_wreathGroup12 hperm hH_le
      (by rw [hcard_H, hm2, hm3, natCard_group12T42Diag]) fun k s u₀ u₁ hmem ↦
      mem_group12T42Diag_iff.mpr ⟨k, s, u₀, u₁, hsq_cav.mp hcav k s u₀ u₁ hmem, rfl⟩)

private lemma hasPermGaloisGroup_12T12_or_12T13_of_4T3_6T3_sq {a b : ℚ}
    (hirr : Irreducible (dodecicTrinomial a b))
    (h4 : (quarticBiquad a b).HasPermGaloisGroup group4T3)
    (h6 : (sexticTrinomial a b).HasPermGaloisGroup group6T3)
    (hP₃ : IsSquare (-3 * b) ∨ IsSquare (3 * b * (4 * b - a ^ 2))) :
    (dodecicTrinomial a b).HasPermGaloisGroup group12T12 ∨
      (dodecicTrinomial a b).HasPermGaloisGroup group12T13 := by
  obtain ⟨hnb, _⟩ :=
    (hasPermGaloisGroup_quarticBiquad_4T3_iff (irreducible_quarticBiquad_of_dodecic hirr)).mp h4
  obtain ⟨hncav, hcub_or_red⟩ :=
    (hasPermGaloisGroup_sexticTrinomial_6T3_iff (irreducible_sexticTrinomial_of_dodecic hirr)).mp h6
  obtain ⟨H, hperm, hH_le, -, -, -, -, hsq_m3b, hsq_3bd, -, -, hcube_b, hred_cub,
    m2, m3, -, -, hm2_2, -, -, hm3_one, -, hcard_H⟩ :=
    dodecicTrinomial_hasPermGaloisGroup_subgroup_wreathGroup12 hirr
  have hm2 : m2 = 2 := m2_eq_two_of_third hm2_2
    (not_or.mpr ⟨hncav, not_exists_sb_of_not_isSquare_b hnb⟩) hP₃
  have hm3 : m3 = 1 := hm3_one hcub_or_red
  have hcard : Nat.card H = 24 := by rw [hcard_H, hm2, hm3]
  rcases hcub_or_red with hcube | hred
  · obtain ⟨r, hr, hmod3⟩ := hcube_b hcube
    obtain ⟨hH'_le, hcard', hsum2, -, -, -⟩ := conj_wreathPerm12_even_left r hr hH_le
    have hperm' := hasPermGaloisGroup_map_conj_toMonoidHom (wreathPerm12 false false r 0) hperm
    rcases hP₃ with hm3b | h3bd
    · exact Or.inl (hasPermGaloisGroup_of_le_wreathGroup12 hperm' hH'_le
        (by rw [hcard', hcard, natCard_group12T12]) fun k s u₀ u₁ hmem ↦
        mem_group12T12_iff.mpr ⟨k, s, u₀, u₁, ⟨hmod3 k s u₀ u₁ hmem,
          (hsum2 (fun k' _ ↦ k'.toNat)).mpr (hsq_m3b.mp hm3b) k s u₀ u₁ hmem⟩, rfl⟩)
    · exact Or.inr (hasPermGaloisGroup_of_le_wreathGroup12 hperm' hH'_le
        (by rw [hcard', hcard, natCard_group12T13]) fun k s u₀ u₁ hmem ↦
        mem_group12T13_iff.mpr ⟨k, s, u₀, u₁, ⟨hmod3 k s u₀ u₁ hmem,
          (hsum2 (fun k' s' ↦ (xor s' k').toNat)).mpr (hsq_3bd.mp h3bd) k s u₀ u₁ hmem⟩, rfl⟩)
  · obtain ⟨r, hr, hmod3⟩ := hred_cub hred
    obtain ⟨hH'_le, hcard', hsum2, -, -, -⟩ := conj_wreathPerm12_even_left r hr hH_le
    have hperm' := hasPermGaloisGroup_map_conj_toMonoidHom (wreathPerm12 false false r 0) hperm
    rcases hP₃ with hm3b | h3bd
    · exact Or.inr ((hasPermGaloisGroup_iff_of_exists_map_conj
        exists_map_conj_group12T13_group12T13Alt).mpr
        (hasPermGaloisGroup_of_le_wreathGroup12 hperm' hH'_le
          (by rw [hcard', hcard, natCard_group12T13Alt]) fun k s u₀ u₁ hmem ↦
          mem_group12T13Alt_iff.mpr ⟨k, s, u₀, u₁, ⟨hmod3 k s u₀ u₁ hmem,
            (hsum2 (fun k' _ ↦ k'.toNat)).mpr (hsq_m3b.mp hm3b) k s u₀ u₁ hmem⟩, rfl⟩))
    · exact Or.inl ((hasPermGaloisGroup_iff_of_exists_map_conj
        exists_map_conj_group12T12_group12T12Alt).mpr
        (hasPermGaloisGroup_of_le_wreathGroup12 hperm' hH'_le
          (by rw [hcard', hcard, natCard_group12T12Alt]) fun k s u₀ u₁ hmem ↦
          mem_group12T12Alt_iff.mpr ⟨k, s, u₀, u₁, ⟨hmod3 k s u₀ u₁ hmem,
            (hsum2 (fun k' s' ↦ (xor s' k').toNat)).mpr (hsq_3bd.mp h3bd) k s u₀ u₁ hmem⟩, rfl⟩))

private lemma hasPermGaloisGroup_12T28_of_4T3_6T3_not_sq {a b : ℚ}
    (hirr : Irreducible (dodecicTrinomial a b))
    (h4 : (quarticBiquad a b).HasPermGaloisGroup group4T3)
    (h6 : (sexticTrinomial a b).HasPermGaloisGroup group6T3)
    (hnP₃ : ¬ (IsSquare (-3 * b) ∨ IsSquare (3 * b * (4 * b - a ^ 2)))) :
    (dodecicTrinomial a b).HasPermGaloisGroup group12T28 := by
  obtain ⟨hnb, hnbd⟩ :=
    (hasPermGaloisGroup_quarticBiquad_4T3_iff (irreducible_quarticBiquad_of_dodecic hirr)).mp h4
  obtain ⟨hncav, hcub_or_red⟩ :=
    (hasPermGaloisGroup_sexticTrinomial_6T3_iff (irreducible_sexticTrinomial_of_dodecic hirr)).mp h6
  obtain ⟨H, hperm, hH_le, -, -, -, -, -, -, -, -, hcube_b, hred_cub,
    m2, m3, -, -, -, hm2_4, -, hm3_one, -, hcard_H⟩ :=
    dodecicTrinomial_hasPermGaloisGroup_subgroup_wreathGroup12 hirr
  have hm2 : m2 = 4 := m2_eq_four_of_none hm2_4
    (not_or.mpr ⟨hncav, not_exists_sb_of_not_isSquare_b hnb⟩) (not_or.mpr ⟨hnb, hnbd⟩) hnP₃
  have hm3 : m3 = 1 := hm3_one hcub_or_red
  have hcard : Nat.card H = 48 := by rw [hcard_H, hm2, hm3]
  rcases hcub_or_red with hcube | hred
  · obtain ⟨r, hr, hmod3⟩ := hcube_b hcube
    obtain ⟨hH'_le, hcard', -, -, -, -⟩ := conj_wreathPerm12_even_left r hr hH_le
    exact hasPermGaloisGroup_of_le_wreathGroup12
      (hasPermGaloisGroup_map_conj_toMonoidHom (wreathPerm12 false false r 0) hperm) hH'_le
      (by rw [hcard', hcard, natCard_group12T28]) fun k s u₀ u₁ hmem ↦
      mem_group12T28_iff.mpr ⟨k, s, u₀, u₁, hmod3 k s u₀ u₁ hmem, rfl⟩
  · obtain ⟨r, hr, hmod3⟩ := hred_cub hred
    obtain ⟨hH'_le, hcard', -, -, -, -⟩ := conj_wreathPerm12_even_left r hr hH_le
    exact (hasPermGaloisGroup_iff_of_exists_map_conj exists_map_conj_group12T28_group12T28Alt).mpr
      (hasPermGaloisGroup_of_le_wreathGroup12
        (hasPermGaloisGroup_map_conj_toMonoidHom (wreathPerm12 false false r 0) hperm) hH'_le
        (by rw [hcard', hcard, natCard_group12T28Alt]) fun k s u₀ u₁ hmem ↦
        mem_group12T28Alt_iff.mpr ⟨k, s, u₀, u₁, hmod3 k s u₀ u₁ hmem, rfl⟩)

/-- If `f(x) = x^{12} + a x^6 + b` is irreducible over `\mathbb{Q}`, `g_4(x) = x^4 + a x^2 + b`
realizes `group4T3`, and `g_6(x) = x^6 + a x^3 + b` realizes `group6T3`, then `f` realizes
`group12T12`, `group12T13`, or `group12T28`. -/
theorem hasPermGaloisGroup_dodecicTrinomial_of_4T3_6T3 {a b : ℚ}
    (hirr : Irreducible (dodecicTrinomial a b))
    (h4 : (quarticBiquad a b).HasPermGaloisGroup group4T3)
    (h6 : (sexticTrinomial a b).HasPermGaloisGroup group6T3) :
    (dodecicTrinomial a b).HasPermGaloisGroup group12T12 ∨
      (dodecicTrinomial a b).HasPermGaloisGroup group12T13 ∨
      (dodecicTrinomial a b).HasPermGaloisGroup group12T28 := by
  by_cases hP₃ : IsSquare (-3 * b) ∨ IsSquare (3 * b * (4 * b - a ^ 2))
  · rcases hasPermGaloisGroup_12T12_or_12T13_of_4T3_6T3_sq hirr h4 h6 hP₃ with h12 | h13
    · exact Or.inl h12
    · exact Or.inr (Or.inl h13)
  · exact Or.inr (Or.inr (hasPermGaloisGroup_12T28_of_4T3_6T3_not_sq hirr h4 h6 hP₃))

private lemma hasPermGaloisGroup_12T38_of_4T3_6T9_sq {a b : ℚ}
    (hirr : Irreducible (dodecicTrinomial a b))
    (h4 : (quarticBiquad a b).HasPermGaloisGroup group4T3)
    (h6 : (sexticTrinomial a b).HasPermGaloisGroup group6T9)
    (hP₃ : IsSquare (-3 * b) ∨ IsSquare (3 * b * (4 * b - a ^ 2))) :
    (dodecicTrinomial a b).HasPermGaloisGroup group12T38 := by
  obtain ⟨hnb, _⟩ :=
    (hasPermGaloisGroup_quarticBiquad_4T3_iff (irreducible_quarticBiquad_of_dodecic hirr)).mp h4
  obtain ⟨hncav, -, -⟩ :=
    (hasPermGaloisGroup_sexticTrinomial_6T9_iff (irreducible_sexticTrinomial_of_dodecic hirr)).mp h6
  obtain ⟨H, hperm, hH_le, -, hperm_g₆, -, -, hsq_m3b, hsq_3bd, -, -, -, -,
    m2, m3, -, -, hm2_2, -, -, -, hm3_three, hcard_H⟩ :=
    dodecicTrinomial_hasPermGaloisGroup_subgroup_wreathGroup12 hirr
  have hm2 : m2 = 2 := m2_eq_two_of_third hm2_2
    (not_or.mpr ⟨hncav, not_exists_sb_of_not_isSquare_b hnb⟩) hP₃
  have hm3 : m3 = 3 := hm3_three
    (nine_dvd_natCard_of_proj6 hH_le hperm_g₆ h6 (by rw [natCard_group6T9]; decide))
  have hcard : Nat.card H = 72 := by rw [hcard_H, hm2, hm3]
  rcases hP₃ with hm3b | h3bd
  · exact hasPermGaloisGroup_of_le_wreathGroup12 hperm hH_le
      (by rw [hcard, natCard_group12T38]) fun k s u₀ u₁ hmem ↦
      mem_group12T38_iff.mpr ⟨k, s, u₀, u₁, hsq_m3b.mp hm3b k s u₀ u₁ hmem, rfl⟩
  · exact (hasPermGaloisGroup_iff_of_exists_map_conj exists_map_conj_group12T38_group12T38Alt).mpr
      (hasPermGaloisGroup_of_le_wreathGroup12 hperm hH_le
        (by rw [hcard, natCard_group12T38Alt]) fun k s u₀ u₁ hmem ↦
        mem_group12T38Alt_iff.mpr ⟨k, s, u₀, u₁, hsq_3bd.mp h3bd k s u₀ u₁ hmem, rfl⟩)

private lemma hasPermGaloisGroup_12T81_of_4T3_6T9_not_sq {a b : ℚ}
    (hirr : Irreducible (dodecicTrinomial a b))
    (h4 : (quarticBiquad a b).HasPermGaloisGroup group4T3)
    (h6 : (sexticTrinomial a b).HasPermGaloisGroup group6T9)
    (hnP₃ : ¬ (IsSquare (-3 * b) ∨ IsSquare (3 * b * (4 * b - a ^ 2)))) :
    (dodecicTrinomial a b).HasPermGaloisGroup group12T81 := by
  obtain ⟨hnb, hnbd⟩ :=
    (hasPermGaloisGroup_quarticBiquad_4T3_iff (irreducible_quarticBiquad_of_dodecic hirr)).mp h4
  obtain ⟨hncav, -, -⟩ :=
    (hasPermGaloisGroup_sexticTrinomial_6T9_iff (irreducible_sexticTrinomial_of_dodecic hirr)).mp h6
  obtain ⟨H, hperm, hH_le, -, hperm_g₆, -, -, -, -, -, -, -, -,
    m2, m3, -, -, -, hm2_4, -, -, hm3_three, hcard_H⟩ :=
    dodecicTrinomial_hasPermGaloisGroup_subgroup_wreathGroup12 hirr
  have hm2 : m2 = 4 := m2_eq_four_of_none hm2_4
    (not_or.mpr ⟨hncav, not_exists_sb_of_not_isSquare_b hnb⟩) (not_or.mpr ⟨hnb, hnbd⟩) hnP₃
  have hm3 : m3 = 3 := hm3_three
    (nine_dvd_natCard_of_proj6 hH_le hperm_g₆ h6 (by rw [natCard_group6T9]; decide))
  exact group12T81_eq_wreathGroup12.symm ▸
    Subgroup.eq_of_le_of_card_ge hH_le (by rw [hcard_H, hm2, hm3, natCard_wreathGroup12]) ▸ hperm

/-- If `f(x) = x^{12} + a x^6 + b` is irreducible over `\mathbb{Q}`, `g_4(x) = x^4 + a x^2 + b`
realizes `group4T3`, and `g_6(x) = x^6 + a x^3 + b` realizes `group6T9`, then `f` realizes either
`group12T38` or `group12T81`. -/
theorem hasPermGaloisGroup_dodecicTrinomial_of_4T3_6T9 {a b : ℚ}
    (hirr : Irreducible (dodecicTrinomial a b))
    (h4 : (quarticBiquad a b).HasPermGaloisGroup group4T3)
    (h6 : (sexticTrinomial a b).HasPermGaloisGroup group6T9) :
    (dodecicTrinomial a b).HasPermGaloisGroup group12T38 ∨
      (dodecicTrinomial a b).HasPermGaloisGroup group12T81 := by
  by_cases hP₃ : IsSquare (-3 * b) ∨ IsSquare (3 * b * (4 * b - a ^ 2))
  · exact Or.inl (hasPermGaloisGroup_12T38_of_4T3_6T9_sq hirr h4 h6 hP₃)
  · exact Or.inr (hasPermGaloisGroup_12T81_of_4T3_6T9_not_sq hirr h4 h6 hP₃)

/-! ### 3. Canonical non-conjugacy and biquadratic order distinction equivalences -/

/-- Any two distinct subgroups belonging to `canonicalDegree12Groups` are not conjugate in
`Equiv.Perm (Fin 12)`. -/
theorem not_conj_of_mem_canonicalDegree12Groups {G H : Subgroup (Perm (Fin 12))}
    (hG : G ∈ canonicalDegree12Groups) (hH : H ∈ canonicalDegree12Groups) (hne : G ≠ H) :
    ¬ ∃ τ : Perm (Fin 12), G.map (MulAut.conj τ).toMonoidHom = H := by
  have : Std.Symm
      (fun A B : Subgroup (Perm (Fin 12)) ↦
        ¬ ∃ τ : Perm (Fin 12), A.map (MulAut.conj τ).toMonoidHom = B) := ⟨by
    intro A B hAB ⟨τ, hBA⟩
    refine hAB ⟨τ⁻¹, ?_⟩
    rw [← hBA, Subgroup.map_map]
    have hcomp : (MulAut.conj τ⁻¹).toMonoidHom.comp (MulAut.conj τ).toMonoidHom =
        MonoidHom.id (Perm (Fin 12)) := by
      ext g
      simp only [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply,
        MulAut.conj_apply, inv_inv, MonoidHom.id_apply]
      simp only [← mul_assoc, inv_mul_cancel, one_mul, inv_mul_cancel_right]
    rw [hcomp, Subgroup.map_id]⟩
  exact pairwise_not_conj_canonicalDegree12Groups.forall hG hH hne

/-- At most one subgroup in `canonicalDegree12Groups` can be realized as a degree-`12` permutation
Galois group of a polynomial `f \in \mathbb{Q}[x]`. -/
theorem eq_of_hasPermGaloisGroup_of_mem_canonicalDegree12Groups {f : ℚ[X]}
    {G H : Subgroup (Perm (Fin 12))} (hG : G ∈ canonicalDegree12Groups)
    (hH : H ∈ canonicalDegree12Groups) (hfG : f.HasPermGaloisGroup G)
    (hfH : f.HasPermGaloisGroup H) : G = H := by
  by_contra hne
  exact not_conj_of_mem_canonicalDegree12Groups hG hH hne (hfG.exists_map_conj_eq hfH)

private lemma iff_of_dichotomy {A B P : Prop} (hPA : P → A) (hnPB : ¬ P → B)
    (hdisj : ¬ (A ∧ B)) : (A ↔ P) ∧ (B ↔ ¬ P) :=
  ⟨⟨fun hA ↦ by_contra fun hnP ↦ hdisj ⟨hA, hnPB hnP⟩, hPA⟩,
   ⟨fun hB hP ↦ hdisj ⟨hPA hP, hB⟩, hnPB⟩⟩

private lemma not_both_hasPermGaloisGroup_of_card_ne {f : ℚ[X]}
    {G H : Subgroup (Perm (Fin 12))} (hcard : Nat.card G ≠ Nat.card H) :
    ¬ (f.HasPermGaloisGroup G ∧ f.HasPermGaloisGroup H) :=
  fun ⟨hfG, hfH⟩ ↦ hcard (hfG.natCard_gal.symm.trans hfH.natCard_gal)

/-- Under `(G_4, G_6) = (\mathrm{group4T2}, \mathrm{group6T3})` for an irreducible
`f(x) = x^{12} + a x^6 + b`, `f` realizes `group12T3` if and only if there exists
`s_b \in \mathbb{Q}` with `s_b^2 = b` such that `3(a + 2 s_b)` or `3(a - 2 s_b)` is a square in
`\mathbb{Q}`. -/
theorem hasPermGaloisGroup_dodecicTrinomial_12T3_iff_of_4T2_6T3 {a b : ℚ}
    (hirr : Irreducible (dodecicTrinomial a b))
    (h4 : (quarticBiquad a b).HasPermGaloisGroup group4T2)
    (h6 : (sexticTrinomial a b).HasPermGaloisGroup group6T3) :
    (dodecicTrinomial a b).HasPermGaloisGroup group12T3 ↔
      ∃ sb : ℚ, sb ^ 2 = b ∧ (IsSquare (3 * (a + 2 * sb)) ∨ IsSquare (3 * (a - 2 * sb))) :=
  (iff_of_dichotomy
    (hasPermGaloisGroup_12T3_of_4T2_6T3_sq hirr h4 h6)
    (hasPermGaloisGroup_12T10_of_4T2_6T3_not_sq hirr h4 h6)
    (not_both_hasPermGaloisGroup_of_card_ne
      (by rw [natCard_group12T3, natCard_group12T10]; decide))).1

/-- Under `(G_4, G_6) = (\mathrm{group4T2}, \mathrm{group6T3})` for an irreducible
`f(x) = x^{12} + a x^6 + b`, `f` realizes `group12T10` if and only if there is no
`s_b \in \mathbb{Q}` with `s_b^2 = b` such that `3(a + 2 s_b)` or `3(a - 2 s_b)` is a square in
`\mathbb{Q}`. -/
theorem hasPermGaloisGroup_dodecicTrinomial_12T10_iff_of_4T2_6T3 {a b : ℚ}
    (hirr : Irreducible (dodecicTrinomial a b))
    (h4 : (quarticBiquad a b).HasPermGaloisGroup group4T2)
    (h6 : (sexticTrinomial a b).HasPermGaloisGroup group6T3) :
    (dodecicTrinomial a b).HasPermGaloisGroup group12T10 ↔
      ¬ ∃ sb : ℚ, sb ^ 2 = b ∧ (IsSquare (3 * (a + 2 * sb)) ∨ IsSquare (3 * (a - 2 * sb))) :=
  (iff_of_dichotomy
    (hasPermGaloisGroup_12T3_of_4T2_6T3_sq hirr h4 h6)
    (hasPermGaloisGroup_12T10_of_4T2_6T3_not_sq hirr h4 h6)
    (not_both_hasPermGaloisGroup_of_card_ne
      (by rw [natCard_group12T3, natCard_group12T10]; decide))).2

/-- Under `(G_4, G_6) = (\mathrm{group4T2}, \mathrm{group6T9})` for an irreducible
`f(x) = x^{12} + a x^6 + b`, `f` realizes `group12T16` if and only if there exists
`s_b \in \mathbb{Q}` with `s_b^2 = b` such that `3(a + 2 s_b)` or `3(a - 2 s_b)` is a square in
`\mathbb{Q}`. -/
theorem hasPermGaloisGroup_dodecicTrinomial_12T16_iff_of_4T2_6T9 {a b : ℚ}
    (hirr : Irreducible (dodecicTrinomial a b))
    (h4 : (quarticBiquad a b).HasPermGaloisGroup group4T2)
    (h6 : (sexticTrinomial a b).HasPermGaloisGroup group6T9) :
    (dodecicTrinomial a b).HasPermGaloisGroup group12T16 ↔
      ∃ sb : ℚ, sb ^ 2 = b ∧ (IsSquare (3 * (a + 2 * sb)) ∨ IsSquare (3 * (a - 2 * sb))) :=
  (iff_of_dichotomy
    (hasPermGaloisGroup_12T16_of_4T2_6T9_sq hirr h4 h6)
    (hasPermGaloisGroup_12T37_of_4T2_6T9_not_sq hirr h4 h6)
    (not_both_hasPermGaloisGroup_of_card_ne
      (by rw [natCard_group12T16, natCard_group12T37]; decide))).1

/-- Under `(G_4, G_6) = (\mathrm{group4T2}, \mathrm{group6T9})` for an irreducible
`f(x) = x^{12} + a x^6 + b`, `f` realizes `group12T37` if and only if there is no
`s_b \in \mathbb{Q}` with `s_b^2 = b` such that `3(a + 2 s_b)` or `3(a - 2 s_b)` is a square in
`\mathbb{Q}`. -/
theorem hasPermGaloisGroup_dodecicTrinomial_12T37_iff_of_4T2_6T9 {a b : ℚ}
    (hirr : Irreducible (dodecicTrinomial a b))
    (h4 : (quarticBiquad a b).HasPermGaloisGroup group4T2)
    (h6 : (sexticTrinomial a b).HasPermGaloisGroup group6T9) :
    (dodecicTrinomial a b).HasPermGaloisGroup group12T37 ↔
      ¬ ∃ sb : ℚ, sb ^ 2 = b ∧ (IsSquare (3 * (a + 2 * sb)) ∨ IsSquare (3 * (a - 2 * sb))) :=
  (iff_of_dichotomy
    (hasPermGaloisGroup_12T16_of_4T2_6T9_sq hirr h4 h6)
    (hasPermGaloisGroup_12T37_of_4T2_6T9_not_sq hirr h4 h6)
    (not_both_hasPermGaloisGroup_of_card_ne
      (by rw [natCard_group12T16, natCard_group12T37]; decide))).2

/-- Under `(G_4, G_6) = (\mathrm{group4T3}, \mathrm{group6T3})` for an irreducible
`f(x) = x^{12} + a x^6 + b`, `f` realizes `group12T12` or `group12T13` if and only if `-3 b` or
`3 b (4 b - a^2)` is a square in `\mathbb{Q}`. -/
theorem hasPermGaloisGroup_dodecicTrinomial_12T12_or_12T13_iff_of_4T3_6T3 {a b : ℚ}
    (hirr : Irreducible (dodecicTrinomial a b))
    (h4 : (quarticBiquad a b).HasPermGaloisGroup group4T3)
    (h6 : (sexticTrinomial a b).HasPermGaloisGroup group6T3) :
    ((dodecicTrinomial a b).HasPermGaloisGroup group12T12 ∨
      (dodecicTrinomial a b).HasPermGaloisGroup group12T13) ↔
      IsSquare (-3 * b) ∨ IsSquare (3 * b * (4 * b - a ^ 2)) := by
  refine (iff_of_dichotomy
    (hasPermGaloisGroup_12T12_or_12T13_of_4T3_6T3_sq hirr h4 h6)
    (hasPermGaloisGroup_12T28_of_4T3_6T3_not_sq hirr h4 h6) ?_).1
  rintro ⟨h12 | h13, h28⟩
  · exact not_both_hasPermGaloisGroup_of_card_ne
      (by rw [natCard_group12T12, natCard_group12T28]; decide) ⟨h12, h28⟩
  · exact not_both_hasPermGaloisGroup_of_card_ne
      (by rw [natCard_group12T13, natCard_group12T28]; decide) ⟨h13, h28⟩

/-- Under `(G_4, G_6) = (\mathrm{group4T3}, \mathrm{group6T3})` for an irreducible
`f(x) = x^{12} + a x^6 + b`, `f` realizes `group12T28` if and only if neither `-3 b` nor
`3 b (4 b - a^2)` is a square in `\mathbb{Q}`. -/
theorem hasPermGaloisGroup_dodecicTrinomial_12T28_iff_of_4T3_6T3 {a b : ℚ}
    (hirr : Irreducible (dodecicTrinomial a b))
    (h4 : (quarticBiquad a b).HasPermGaloisGroup group4T3)
    (h6 : (sexticTrinomial a b).HasPermGaloisGroup group6T3) :
    (dodecicTrinomial a b).HasPermGaloisGroup group12T28 ↔
      ¬ IsSquare (-3 * b) ∧ ¬ IsSquare (3 * b * (4 * b - a ^ 2)) := by
  rw [← not_or]
  refine (iff_of_dichotomy
    (hasPermGaloisGroup_12T12_or_12T13_of_4T3_6T3_sq hirr h4 h6)
    (hasPermGaloisGroup_12T28_of_4T3_6T3_not_sq hirr h4 h6) ?_).2
  rintro ⟨h12 | h13, h28⟩
  · exact not_both_hasPermGaloisGroup_of_card_ne
      (by rw [natCard_group12T12, natCard_group12T28]; decide) ⟨h12, h28⟩
  · exact not_both_hasPermGaloisGroup_of_card_ne
      (by rw [natCard_group12T13, natCard_group12T28]; decide) ⟨h13, h28⟩

/-- Under `(G_4, G_6) = (\mathrm{group4T3}, \mathrm{group6T9})` for an irreducible
`f(x) = x^{12} + a x^6 + b`, `f` realizes `group12T38` if and only if `-3 b` or
`3 b (4 b - a^2)` is a square in `\mathbb{Q}`. -/
theorem hasPermGaloisGroup_dodecicTrinomial_12T38_iff_of_4T3_6T9 {a b : ℚ}
    (hirr : Irreducible (dodecicTrinomial a b))
    (h4 : (quarticBiquad a b).HasPermGaloisGroup group4T3)
    (h6 : (sexticTrinomial a b).HasPermGaloisGroup group6T9) :
    (dodecicTrinomial a b).HasPermGaloisGroup group12T38 ↔
      IsSquare (-3 * b) ∨ IsSquare (3 * b * (4 * b - a ^ 2)) :=
  (iff_of_dichotomy
    (hasPermGaloisGroup_12T38_of_4T3_6T9_sq hirr h4 h6)
    (hasPermGaloisGroup_12T81_of_4T3_6T9_not_sq hirr h4 h6)
    (not_both_hasPermGaloisGroup_of_card_ne
      (by rw [natCard_group12T38, natCard_group12T81]; decide))).1

/-- Under `(G_4, G_6) = (\mathrm{group4T3}, \mathrm{group6T9})` for an irreducible
`f(x) = x^{12} + a x^6 + b`, `f` realizes `group12T81` if and only if neither `-3 b` nor
`3 b (4 b - a^2)` is a square in `\mathbb{Q}`. -/
theorem hasPermGaloisGroup_dodecicTrinomial_12T81_iff_of_4T3_6T9 {a b : ℚ}
    (hirr : Irreducible (dodecicTrinomial a b))
    (h4 : (quarticBiquad a b).HasPermGaloisGroup group4T3)
    (h6 : (sexticTrinomial a b).HasPermGaloisGroup group6T9) :
    (dodecicTrinomial a b).HasPermGaloisGroup group12T81 ↔
      ¬ IsSquare (-3 * b) ∧ ¬ IsSquare (3 * b * (4 * b - a ^ 2)) := by
  rw [← not_or]
  exact (iff_of_dichotomy
    (hasPermGaloisGroup_12T38_of_4T3_6T9_sq hirr h4 h6)
    (hasPermGaloisGroup_12T81_of_4T3_6T9_not_sq hirr h4 h6)
    (not_both_hasPermGaloisGroup_of_card_ne
      (by rw [natCard_group12T38, natCard_group12T81]; decide))).2

end Papers.arxiv_2410_00870

end
