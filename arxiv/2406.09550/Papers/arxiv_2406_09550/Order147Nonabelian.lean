module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew C. Brady, "New Strongly Regular
   Graphs Found via Local Search for Partial Difference Sets", arXiv:2406.09550 (v2),
   https://arxiv.org/abs/2406.09550 (DOI: https://doi.org/10.37236/13296). Dedicated to the
   public domain (2024) under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import PaperLib.Combinatorics.DifferenceSet.Defs

import PaperLib.Combinatorics.DifferenceSet.Multiplier
import PaperLib.Combinatorics.DifferenceSet.StronglyRegular
import Mathlib.GroupTheory.Sylow

/-!
# Nonexistence of Abelian `(147, 66, 25, 33)` Regular Partial Difference Sets

This module proves the genuinely nonabelian property for `(147, 66, 25, 33)` regular partial
difference sets from Section `\label{newPDSsec}` of Andrew C. Brady, *New Strongly Regular Graphs
Found via Local Search for Partial Difference Sets* (`arXiv:2406.09550v2`), under standard Lean
axioms:

1. **Sylow torsion decomposition and fiber second-moment coset slice**:
   Decomposes any finite abelian group `G` of order `147` into `P₃ × P₄₉` (`|P₃| = 3`,
   `|P₄₉| = 49`) and evaluates the homomorphism fiber second-moment identity along `g ↦ g ^ 49`
   to locate an element `u₀` of order `3` whose `P₄₉`-coset slice `F = {v ∈ P₄₉ : u₀ * v ∈ D}`
   has cardinality `21`.
2. **Ma's Type II multipliers `t = 97` and `t = 67`**:
   Since `Δ = (25 - 33)^2 + 4(66 - 33) = 196 = 14^2`, `D` is Type II, so `D ^ 97 = D` and
   `D ^ 67 = D`. The multiplier `t = 97` acts on `P₄₉` as inversion `v ↦ v⁻¹` while fixing `u₀`,
   forcing parity `2 ∣ #(F.erase 1)` and hence `1 ∈ F` and `#(F.erase 1) = 20`. The multiplier
   `t = 67` acts on `F.erase 1` as a fixed-point-free permutation of order `3`, yielding
   `3 ∣ 20`, a contradiction (`not_isRegularMulPDS_147_66_25_33_of_commGroup`,
   `not_isRegularPDS_147_66_25_33_of_addCommGroup`).

## Main declarations

- `not_isRegularMulPDS_147_66_25_33_of_commGroup`,
  `not_isRegularPDS_147_66_25_33_of_addCommGroup`.

## Source correspondence

- `SRG_paper_tex.tex` (`arXiv:2406.09550v2`):
  - Section `\label{newPDSsec}` (line 131, genuinely nonabelian property of `(147, 66, 25, 33)`
    partial difference sets): `not_isRegularMulPDS_147_66_25_33_of_commGroup`,
    `not_isRegularPDS_147_66_25_33_of_addCommGroup`.
-/

public section

namespace Papers.arxiv_2406_09550

open Finset

private lemma sylow_card_le_filter_pow {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (p n : ℕ) [Fact (Nat.Prime p)] (hdvd : p ^ n ∣ Fintype.card G) :
    p ^ n ≤ #((univ : Finset G).filter fun g ↦ g ^ (p ^ n) = 1) := by
  classical
  obtain ⟨K, hK⟩ := Sylow.exists_subgroup_card_pow_prime (G := G) p
    (Nat.card_eq_fintype_card (α := G) ▸ hdvd)
  have hKcard : Fintype.card K = p ^ n := by rw [← Nat.card_eq_fintype_card, hK]
  calc
    p ^ n = Fintype.card K := hKcard.symm
    _ = #((univ : Finset K).map ⟨Subtype.val, Subtype.val_injective⟩) := by simp
    _ ≤ #((univ : Finset G).filter fun g ↦ g ^ (p ^ n) = 1) := by
      apply card_le_card
      intro g hg
      rcases mem_map.mp hg with ⟨x, _, rfl⟩
      rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      have hx : x ^ Fintype.card K = 1 := pow_card_eq_one
      rw [hKcard] at hx
      exact congrArg Subtype.val hx

private lemma card_torsion_three_and_forty_nine {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] (hcard : Fintype.card G = 147) :
    #((univ : Finset G).filter fun u ↦ u ^ 3 = 1) = 3 ∧
      #((univ : Finset G).filter fun v ↦ v ^ 49 = 1) = 49 := by
  set P₃ : Finset G := (univ : Finset G).filter fun u ↦ u ^ 3 = 1
  set P₄₉ : Finset G := (univ : Finset G).filter fun v ↦ v ^ 49 = 1
  have hg147 : ∀ g : G, g ^ 147 = 1 := fun g ↦ hcard ▸ pow_card_eq_one
  have hprod : #P₃ * #P₄₉ = 147 := by
    rw [← card_product]
    have hbij : #(P₃ ×ˢ P₄₉) = #(univ : Finset G) := by
      refine Finset.card_bij (fun p _ ↦ p.1 * p.2) (fun _ _ ↦ mem_univ _) ?_ ?_
      · rintro ⟨u₁, v₁⟩ hp₁ ⟨u₂, v₂⟩ hp₂ hmul
        rw [mem_product, mem_filter, mem_filter] at hp₁ hp₂
        have hu : ∀ u v : G, u ^ 3 = 1 → v ^ 49 = 1 → (u * v) ^ 49 = u := by
          intro u v hu3 hv49
          have h49 : (49 : ℕ) = 3 * 16 + 1 := rfl
          rw [mul_pow]
          nth_rw 1 [h49]
          rw [pow_add, pow_mul, pow_one, hu3, hv49, one_pow, one_mul, mul_one]
        have hv : ∀ u v : G, u ^ 3 = 1 → v ^ 49 = 1 → (u * v) ^ 99 = v := by
          intro u v hu3 hv49
          have h99a : (99 : ℕ) = 3 * 33 := rfl
          have h99b : (99 : ℕ) = 49 * 2 + 1 := rfl
          rw [mul_pow]
          nth_rw 1 [h99a]
          rw [h99b, pow_mul, pow_add, pow_mul, pow_one, hu3, hv49, one_pow, one_pow, one_mul,
            one_mul]
        have hu12 : u₁ = u₂ := by
          rw [← hu u₁ v₁ hp₁.1.2 hp₁.2.2, hmul, hu u₂ v₂ hp₂.1.2 hp₂.2.2]
        have hv12 : v₁ = v₂ := by
          rw [← hv u₁ v₁ hp₁.1.2 hp₁.2.2, hmul, hv u₂ v₂ hp₂.1.2 hp₂.2.2]
        exact Prod.ext hu12 hv12
      · intro g _
        refine ⟨(g ^ 49, g ^ 99), mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩,
          mem_filter.mpr ⟨mem_univ _, ?_⟩⟩, ?_⟩
        · rw [← pow_mul]
          exact hg147 g
        · rw [← pow_mul, show 99 * 49 = 147 * 33 from rfl, pow_mul, hg147 g, one_pow]
        · rw [← pow_add, show 49 + 99 = 147 + 1 from rfl, pow_succ, hg147 g, one_mul]
    rw [hbij, card_univ, hcard]
  have hge3 : 3 ≤ #P₃ := @sylow_card_le_filter_pow G _ _ _ 3 1 ⟨by decide⟩
    (by rw [hcard]; decide)
  have hge49 : 49 ≤ #P₄₉ := @sylow_card_le_filter_pow G _ _ _ 7 2 ⟨by decide⟩
    (by rw [hcard]; decide)
  exact ⟨by nlinarith, by nlinarith⟩

private lemma dvd_two_card_of_involution_no_fixed {α : Type*} :
    ∀ n : ℕ, ∀ S : Finset α, #S = n → ∀ f : α → α,
      (∀ x ∈ S, f x ∈ S) → (∀ x ∈ S, f (f x) = x) → (∀ x ∈ S, f x ≠ x) → 2 ∣ #S := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hSn f hmem hinv hne
    rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · have hfx : f x ∈ S := hmem x hx
      have hfx_ne : f x ≠ x := hne x hx
      let S' : Finset α := (S.erase (f x)).erase x
      have hx_in_erase : x ∈ S.erase (f x) := mem_erase.mpr ⟨hfx_ne.symm, hx⟩
      have hcardS' : #S' + 2 = #S := by
        have h1 : #S' + 1 = #(S.erase (f x)) := card_erase_add_one hx_in_erase
        have h2 : #(S.erase (f x)) + 1 = #S := card_erase_add_one hfx
        omega
      have hmem' : ∀ y ∈ S', f y ∈ S' := by
        intro y hy
        rw [mem_erase, mem_erase] at hy
        have hyS : y ∈ S := hy.2.2
        refine mem_erase.mpr ⟨fun hfy_x ↦ hy.2.1 ?_, mem_erase.mpr ⟨fun hfy_fx ↦ hy.1 ?_,
          hmem y hyS⟩⟩
        · rw [← hinv y hyS, hfy_x]
        · rw [← hinv y hyS, hfy_fx, hinv x hx]
      have hsub : S' ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
      have hdvd' : 2 ∣ #S' := ih #S' (by omega) S' rfl f hmem'
        (fun y hy ↦ hinv y (hsub hy)) (fun y hy ↦ hne y (hsub hy))
      rw [← hcardS']
      exact dvd_add hdvd' (dvd_refl 2)

private lemma dvd_three_card_of_order_three_no_fixed {α : Type*} :
    ∀ n : ℕ, ∀ S : Finset α, #S = n → ∀ f : α → α,
      (∀ x ∈ S, f x ∈ S) → (∀ x ∈ S, f (f (f x)) = x) → (∀ x ∈ S, f x ≠ x) → 3 ∣ #S := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hSn f hmem h3 hne
    rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · have hfx : f x ∈ S := hmem x hx
      have hffx : f (f x) ∈ S := hmem (f x) hfx
      have hfx_ne_x : f x ≠ x := hne x hx
      have hffx_ne_fx : f (f x) ≠ f x := hne (f x) hfx
      have hffx_ne_x : f (f x) ≠ x := by
        intro heq
        have hcongr := congrArg f heq
        rw [h3 x hx] at hcongr
        exact hfx_ne_x hcongr.symm
      let S' : Finset α := ((S.erase (f (f x))).erase (f x)).erase x
      have hfx_mem1 : f x ∈ S.erase (f (f x)) := mem_erase.mpr ⟨hffx_ne_fx.symm, hfx⟩
      have hx_mem2 : x ∈ (S.erase (f (f x))).erase (f x) :=
        mem_erase.mpr ⟨hfx_ne_x.symm, mem_erase.mpr ⟨hffx_ne_x.symm, hx⟩⟩
      have hcardS' : #S' + 3 = #S := by
        have c1 : #S' + 1 = #((S.erase (f (f x))).erase (f x)) := card_erase_add_one hx_mem2
        have c2 : #((S.erase (f (f x))).erase (f x)) + 1 = #(S.erase (f (f x))) :=
          card_erase_add_one hfx_mem1
        have c3 : #(S.erase (f (f x))) + 1 = #S := card_erase_add_one hffx
        omega
      have hinj : ∀ a ∈ S, ∀ b ∈ S, f a = f b → a = b := by
        intro a ha b hb hab
        rw [← h3 a ha, ← h3 b hb, hab]
      have hmem' : ∀ y ∈ S', f y ∈ S' := by
        intro y hy
        rw [mem_erase, mem_erase, mem_erase] at hy
        have hyS : y ∈ S := hy.2.2.2
        refine mem_erase.mpr ⟨fun hfy_x ↦ hy.2.2.1 ?_, mem_erase.mpr ⟨fun hfy_fx ↦ hy.1
          (hinj y hyS x hx hfy_fx), mem_erase.mpr ⟨fun hfy_ffx ↦ hy.2.1
          (hinj y hyS (f x) hfx hfy_ffx), hmem y hyS⟩⟩⟩
        rw [← h3 y hyS, hfy_x]
      have hsub : S' ⊆ S :=
        ((erase_subset _ _).trans (erase_subset _ _)).trans (erase_subset _ _)
      have hdvd' : 3 ∣ #S' := ih #S' (by omega) S' rfl f hmem'
        (fun y hy ↦ h3 y (hsub hy)) (fun y hy ↦ hne y (hsub hy))
      rw [← hcardS']
      exact dvd_add hdvd' (dvd_refl 3)

private lemma card_coset_slice_eq_twenty_one {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] {D : Finset G} (hD : D.IsRegularMulPDS 147 66 25 33) :
    ∃ u₀ : G, u₀ ^ 3 = 1 ∧ u₀ ≠ 1 ∧
      #(((univ : Finset G).filter fun v ↦ v ^ 49 = 1).filter fun v ↦ u₀ * v ∈ D) = 21 := by
  have hcard : Fintype.card G = 147 := hD.isMulPartialDifferenceSet.card_group
  have hk : #D = 66 := hD.isMulPartialDifferenceSet.card
  have hg147 : ∀ g : G, g ^ 147 = 1 := fun g ↦ hcard ▸ pow_card_eq_one
  obtain ⟨hP₃_card, hP₄₉_card⟩ := card_torsion_three_and_forty_nine hcard
  set P₃ : Finset G := (univ : Finset G).filter fun u ↦ u ^ 3 = 1
  set P₄₉ : Finset G := (univ : Finset G).filter fun v ↦ v ^ 49 = 1
  have h1_P₃ : (1 : G) ∈ P₃ := mem_filter.mpr ⟨mem_univ 1, one_pow 3⟩
  have hP₃_erase_pos : 0 < #(P₃.erase 1) := by
    have hc := card_erase_add_one h1_P₃
    omega
  obtain ⟨u₀, hu₀_erase⟩ := Finset.card_pos.mp hP₃_erase_pos
  obtain ⟨hu₀_ne1, hu₀_P₃⟩ := mem_erase.mp hu₀_erase
  have hu₀_cub : u₀ ^ 3 = 1 := (mem_filter.mp hu₀_P₃).2
  have hu₀_inv_P₃ : u₀⁻¹ ∈ P₃ :=
    mem_filter.mpr ⟨mem_univ _, by rw [inv_pow, hu₀_cub, inv_one]⟩
  have hu₀_inv_ne1 : u₀⁻¹ ≠ 1 := inv_ne_one.mpr hu₀_ne1
  have hu₀_ne_inv : u₀ ≠ u₀⁻¹ := by
    intro heq
    have hsq : u₀ ^ 2 = 1 := by rw [sq, mul_eq_one_iff_eq_inv]; exact heq
    have h1 : u₀ = 1 := by
      calc
        u₀ = u₀ ^ 2 * u₀ := by rw [hsq, one_mul]
        _ = u₀ ^ 3 := (pow_succ u₀ 2).symm
        _ = 1 := hu₀_cub
    exact hu₀_ne1 h1
  have hP₃_eq : P₃ = {1, u₀, u₀⁻¹} := by
    symm
    apply eq_of_subset_of_card_le
    · intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact h1_P₃
      · exact hu₀_P₃
      · exact hu₀_inv_P₃
    · rw [card_insert_of_notMem (by simp [hu₀_ne1.symm, hu₀_inv_ne1.symm]),
        card_insert_of_notMem (by simp [hu₀_ne_inv]), card_singleton, hP₃_card]
  let π : G →* G := powMonoidHom 49
  have hπ_mem : ∀ x : G, π x ∈ P₃ := fun x ↦
    mem_filter.mpr ⟨mem_univ _, by change (x ^ 49) ^ 3 = 1; rw [← pow_mul]; exact hg147 x⟩
  let c : G → ℕ := fun q ↦ #(D.filter fun x ↦ π x = q)
  have hc_inv : c u₀⁻¹ = c u₀ := by
    refine Finset.card_bij (fun x _ ↦ x⁻¹) ?_ (fun _ _ _ _ h ↦ inv_injective h) ?_
    · intro x hx
      rw [mem_filter] at hx ⊢
      exact ⟨hD.isInvClosed hx.1, by rw [map_inv, hx.2, inv_inv]⟩
    · intro x hx
      rw [mem_filter] at hx
      exact ⟨x⁻¹, mem_filter.mpr ⟨hD.isInvClosed hx.1, by rw [map_inv, hx.2]⟩, inv_inv x⟩
  have hsum_c : c 1 + 2 * c u₀ = 66 := by
    have hpart := card_eq_sum_card_fiberwise (f := π) (s := D) (t := P₃)
      (fun x _ ↦ hπ_mem x)
    rw [hk, hP₃_eq, sum_insert (by simp [hu₀_ne1.symm, hu₀_inv_ne1.symm]),
      sum_insert (by simp [hu₀_ne_inv]), sum_singleton] at hpart
    change 66 = c 1 + (c u₀ + c u₀⁻¹) at hpart
    rw [hc_inv] at hpart
    omega
  have hc1_le : c 1 ≤ 48 := by
    have hsub : D.filter (fun x ↦ π x = 1) ⊆ P₄₉.erase 1 := by
      intro x hx
      rw [mem_filter] at hx
      exact mem_erase.mpr ⟨fun hx1 ↦ hD.one_notMem (hx1 ▸ hx.1),
        mem_filter.mpr ⟨mem_univ x, hx.2⟩⟩
    have hle : c 1 ≤ #(P₄₉.erase 1) := card_le_card hsub
    have h1_P₄₉ : (1 : G) ∈ P₄₉ := mem_filter.mpr ⟨mem_univ 1, one_pow 49⟩
    have herase : #(P₄₉.erase 1) + 1 = #P₄₉ := card_erase_add_one h1_P₄₉
    omega
  have hsq_id := hD.sum_sq_card_fiber_eq π
  have hker_eq : (univ.filter fun x ↦ π x = 1) = P₄₉ := rfl
  have hsum_sq : ∑ q : G, (c q) ^ 2 = (c 1) ^ 2 + 2 * (c u₀) ^ 2 := by
    have hsub_univ : P₃ ⊆ (univ : Finset G) := subset_univ P₃
    rw [← sum_subset hsub_univ]
    · rw [hP₃_eq, sum_insert (by simp [hu₀_ne1.symm, hu₀_inv_ne1.symm]),
        sum_insert (by simp [hu₀_ne_inv]), sum_singleton, hc_inv]
      ring
    · intro q _ hq_not
      have hempty : D.filter (fun x ↦ π x = q) = ∅ := by
        rw [filter_eq_empty_iff]
        intro x _ hxeq
        exact hq_not (hxeq ▸ hπ_mem x)
      simp [c, hempty]
  change ∑ q : G, (c q) ^ 2 = 66 + 25 * c 1 +
    33 * (#(univ.filter fun x ↦ π x = 1) - 1 - c 1) at hsq_id
  rw [hsum_sq, hker_eq, hP₄₉_card] at hsq_id
  have hcu₀_eq : c u₀ = 21 := by
    have hZ := congrArg (Nat.cast (R := ℤ)) hsq_id
    have hsub1 : (49 - 1 - c 1 : ℕ) = 48 - c 1 := rfl
    rw [hsub1] at hZ
    push_cast [Nat.cast_sub hc1_le] at hZ
    have hsumZ : (c 1 : ℤ) = 66 - 2 * (c u₀ : ℤ) := by
      have hcZ := congrArg (Nat.cast (R := ℤ)) hsum_c
      push_cast at hcZ
      linarith
    rw [hsumZ] at hZ
    have hfact : ((c u₀ : ℤ) - 21) * (3 * (c u₀ : ℤ) - 77) = 0 := by linarith
    rcases mul_eq_zero.mp hfact with h21 | h77 <;> omega
  refine ⟨u₀, hu₀_cub, hu₀_ne1, ?_⟩
  rw [← hcu₀_eq]
  refine Finset.card_bij (fun v _ ↦ u₀ * v) ?_
    (fun _ _ _ _ h ↦ mul_left_cancel h) ?_
  · intro v hv
    rw [mem_filter, mem_filter] at hv
    refine mem_filter.mpr ⟨hv.2, ?_⟩
    change (u₀ * v) ^ 49 = u₀
    have h49 : (49 : ℕ) = 3 * 16 + 1 := rfl
    rw [mul_pow]
    nth_rw 1 [h49]
    rw [pow_add, pow_mul, pow_one, hu₀_cub, hv.1.2, one_pow, one_mul, mul_one]
  · intro x hx
    rw [mem_filter] at hx
    have hx_π : x ^ 49 = u₀ := hx.2
    have hmul_x : u₀ * x ^ 99 = x := by
      rw [← hx_π, ← pow_add, show 49 + 99 = 147 + 1 from rfl, pow_succ, hg147 x, one_mul]
    refine ⟨x ^ 99, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩, hmul_x⟩
    · rw [← pow_mul, show 99 * 49 = 147 * 33 from rfl, pow_mul, hg147 x, one_pow]
    · rw [hmul_x]
      exact hx.1

/-- No finite abelian group admits a regular `(147, 66, 25, 33)`-partial difference set. -/
theorem not_isRegularMulPDS_147_66_25_33_of_commGroup {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] (D : Finset G) : ¬ D.IsRegularMulPDS 147 66 25 33 := by
  intro hD
  have hcard : Fintype.card G = 147 := hD.isMulPartialDifferenceSet.card_group
  have hII : D.IsTypeIIMulPDS 147 66 25 33 :=
    ⟨hD, ⟨14, by rw [Finset.pdsDiscriminant_def]; norm_num⟩⟩
  have h97 : D.image (· ^ 97) = D :=
    PaperLib.Finset.IsTypeIIMulPDS.image_pow_eq_self hII (by rw [hcard]; decide)
  have h67 : D.image (· ^ 67) = D :=
    PaperLib.Finset.IsTypeIIMulPDS.image_pow_eq_self hII (by rw [hcard]; decide)
  obtain ⟨u₀, hu₀_cub, _, hF_card⟩ := card_coset_slice_eq_twenty_one hD
  set P₄₉ : Finset G := (univ : Finset G).filter fun v ↦ v ^ 49 = 1
  set F : Finset G := P₄₉.filter fun v ↦ u₀ * v ∈ D
  set S : Finset G := F.erase 1
  have hu₀_97 : u₀ ^ 97 = u₀ := by
    rw [show (97 : ℕ) = 3 * 32 + 1 from rfl, pow_add, pow_mul, pow_one, hu₀_cub, one_pow,
      one_mul]
  have hu₀_67 : u₀ ^ 67 = u₀ := by
    rw [show (67 : ℕ) = 3 * 22 + 1 from rfl, pow_add, pow_mul, pow_one, hu₀_cub, one_pow,
      one_mul]
  have hinv_S : ∀ v ∈ S, v⁻¹ ∈ S := by
    intro v hv
    rw [mem_erase, mem_filter, mem_filter] at hv
    have hv49 : v ^ 49 = 1 := hv.2.1.2
    have hv97_eq_inv : v ^ 97 = v⁻¹ := by
      apply eq_inv_of_mul_eq_one_right
      rw [← pow_succ', show 97 + 1 = 49 * 2 from rfl, pow_mul, hv49, one_pow]
    have hmemD : u₀ * v⁻¹ ∈ D := by
      rw [← h97, ← hv97_eq_inv, ← hu₀_97, ← mul_pow]
      exact mem_image_of_mem (· ^ 97) hv.2.2
    exact mem_erase.mpr ⟨inv_ne_one.mpr hv.1, mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_univ _, by rw [inv_pow, hv49, inv_one]⟩, hmemD⟩⟩
  have hinv_ne : ∀ v ∈ S, v⁻¹ ≠ v := by
    intro v hv heq
    rw [mem_erase, mem_filter, mem_filter] at hv
    have hv2 : v ^ 2 = 1 := by rw [sq, mul_eq_one_iff_inv_eq]; exact heq
    have hv1 : v = 1 := by
      calc
        v = (v ^ 2) ^ 24 * v := by rw [hv2, one_pow, one_mul]
        _ = v ^ 49 := by rw [← pow_mul, ← pow_succ]
        _ = 1 := hv.2.1.2
    exact hv.1 hv1
  have hdvd2 : 2 ∣ #S := dvd_two_card_of_involution_no_fixed #S S rfl (·⁻¹) hinv_S
    (fun v _ ↦ inv_inv v) hinv_ne
  have h1_mem_F : (1 : G) ∈ F := by
    by_contra h1_not
    have hS_eq : S = F := erase_eq_of_notMem h1_not
    rw [hS_eq, hF_card] at hdvd2
    omega
  have hS_card : #S = 20 := by
    have hc : #S + 1 = #F := card_erase_add_one h1_mem_F
    linarith [hc, hF_card]
  have hpow67_cub : ∀ v : G, v ^ 49 = 1 → ((v ^ 67) ^ 67) ^ 67 = v := by
    intro v hv49
    rw [← pow_mul, ← pow_mul, show 67 * 67 * 67 = 49 * 6138 + 1 from rfl, pow_add, pow_mul,
      pow_one, hv49, one_pow, one_mul]
  have hpow67_S : ∀ v ∈ S, v ^ 67 ∈ S := by
    intro v hv
    rw [mem_erase, mem_filter, mem_filter] at hv
    have hv49 : v ^ 49 = 1 := hv.2.1.2
    have hne1 : v ^ 67 ≠ 1 := by
      intro h1
      have hv_eq : v = 1 := by
        rw [← hpow67_cub v hv49, h1, one_pow, one_pow]
      exact hv.1 hv_eq
    have hmemD : u₀ * v ^ 67 ∈ D := by
      rw [← h67, ← hu₀_67, ← mul_pow]
      exact mem_image_of_mem (· ^ 67) hv.2.2
    exact mem_erase.mpr ⟨hne1, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
      by rw [← pow_mul, mul_comm 67 49, pow_mul, hv49, one_pow]⟩, hmemD⟩⟩
  have hpow67_ne : ∀ v ∈ S, v ^ 67 ≠ v := by
    intro v hv heq
    rw [mem_erase, mem_filter, mem_filter] at hv
    have hv49 : v ^ 49 = 1 := hv.2.1.2
    have hv66 : v ^ 66 = 1 := by
      apply mul_left_cancel (a := v)
      rw [← pow_succ', heq, mul_one]
    have hv1 : v = 1 := by
      calc
        v = (v ^ 49) ^ 35 * v := by rw [hv49, one_pow, one_mul]
        _ = (v ^ 66) ^ 26 := by
          rw [← pow_mul, ← pow_succ, show 49 * 35 + 1 = 66 * 26 from rfl, pow_mul]
        _ = 1 := by rw [hv66, one_pow]
    exact hv.1 hv1
  have hdvd3 : 3 ∣ #S := dvd_three_card_of_order_three_no_fixed #S S rfl (· ^ 67) hpow67_S
    (fun v hv ↦ hpow67_cub v (mem_filter.mp (mem_filter.mp (mem_erase.mp hv).2).1).2) hpow67_ne
  rw [hS_card] at hdvd3
  omega

/-- Additive counterpart: no finite additive abelian group admits a regular
`(147, 66, 25, 33)`-partial difference set. -/
theorem not_isRegularPDS_147_66_25_33_of_addCommGroup {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (D : Finset G) : ¬ D.IsRegularPDS 147 66 25 33 :=
  fun hD ↦ not_isRegularMulPDS_147_66_25_33_of_commGroup
    (D.map Multiplicative.ofAdd.toEmbedding) (Finset.isRegularMulPDS_map_ofAdd_iff.mpr hD)

end Papers.arxiv_2406_09550

end
