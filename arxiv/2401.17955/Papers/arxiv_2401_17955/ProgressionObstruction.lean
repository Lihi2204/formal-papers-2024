module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexander Borisov, "Locally Integer Polynomial Functions", arXiv:2401.17955,
https://arxiv.org/abs/2401.17955v1. Original paper copyright (c) 2024 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2401_17955/README.md. -/

public import Papers.arxiv_2401_17955.Continuation

import Mathlib.RingTheory.Int.Basic

/-!
# Locally Integer Polynomial Functions: Arithmetic Progression Obstructions and Example 3

This module formalizes Remark 6 and Example 3 from Section 4 of Alexander Borisov,
*Locally Integer Polynomial Functions* (`arXiv:2401.17955`, lines 365–369): impossibility of
extending the domain `X` of a two-point continuation obstruction by any element of the arithmetic
progression `a + (b - a)ℤ`, and the resulting non-LIP function on `2ℤ ∪ {-1, 1}` whose
single-point punctures away from `-1` and `1` are both LIP.

## Main declarations

* `Papers.arxiv_2401_17955.not_isCoprime_sub_of_mem_progression`,
  `Papers.arxiv_2401_17955.not_exists_interpPoly_add_mem_progression`,
  `Papers.arxiv_2401_17955.not_exists_lip_continuation_pair_of_mem_progression`: impossibility of
  adding elements of `a + (b - a)ℤ` to `X` while preserving simultaneous LIP continuations.
* `Papers.arxiv_2401_17955.exampleThreeSet`,
  `Papers.arxiv_2401_17955.exists_nonLIP_on_exampleThreeSet`: non-LIP function on `2ℤ ∪ {-1, 1}`
  whose restrictions away from `-1` and `1` are both LIP.

## Source correspondence

All references are to Section 4 of `main.tex` (lines 365–369):

* Remark 6 (lines 365–366) -> `not_isCoprime_sub_of_mem_progression`,
  `not_exists_interpPoly_add_mem_progression`,
  `not_exists_lip_continuation_pair_of_mem_progression`.
* Example 3 (lines 368–369) -> `exampleThreeSet`, `exists_nonLIP_on_exampleThreeSet`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_17955

open Polynomial

private lemma coeff_card_prod_X_sub_C {R : Type*} [CommRing R] [Nontrivial R] {ι : Type*}
    (X : Finset ι) (v : ι → R) :
    (∏ z ∈ X, (Polynomial.X - Polynomial.C (v z))).coeff X.card = 1 := by
  have hmonic : (∏ z ∈ X, (Polynomial.X - Polynomial.C (v z))).Monic :=
    Polynomial.monic_prod_of_monic X (fun z ↦ Polynomial.X - Polynomial.C (v z))
      fun z _ ↦ Polynomial.monic_X_sub_C (v z)
  have hnat : (∏ z ∈ X, (Polynomial.X - Polynomial.C (v z))).natDegree = X.card := by
    simp [Polynomial.natDegree_prod_of_monic (h := fun z _ ↦ Polynomial.monic_X_sub_C (v z))]
  rw [← hnat, ← Polynomial.leadingCoeff, hmonic.leadingCoeff]

private lemma prod_X_sub_C_mem_range_intCast (X : Finset ℤ) :
    (∏ z ∈ X, (Polynomial.X - Polynomial.C (z : ℚ))) ∈
      Set.range (Polynomial.map (Int.castRingHom ℚ)) := by
  refine ⟨∏ z ∈ X, (Polynomial.X - Polynomial.C z), ?_⟩
  simp [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X]

private lemma C_mem_range_intCast_of_mem_range {c : ℚ} (hc : c ∈ Set.range (Int.cast : ℤ → ℚ)) :
    Polynomial.C c ∈ Set.range (Polynomial.map (Int.castRingHom ℚ)) := by
  obtain ⟨n, rfl⟩ := hc
  exact ⟨Polynomial.C n, by simp⟩

private lemma add_mem_range_intCast {p q : Polynomial ℚ}
    (hp : p ∈ Set.range (Polynomial.map (Int.castRingHom ℚ)))
    (hq : q ∈ Set.range (Polynomial.map (Int.castRingHom ℚ))) :
    p + q ∈ Set.range (Polynomial.map (Int.castRingHom ℚ)) := by
  obtain ⟨p₀, rfl⟩ := hp
  obtain ⟨q₀, rfl⟩ := hq
  exact ⟨p₀ + q₀, Polynomial.map_add _⟩

private lemma mul_mem_range_intCast {p q : Polynomial ℚ}
    (hp : p ∈ Set.range (Polynomial.map (Int.castRingHom ℚ)))
    (hq : q ∈ Set.range (Polynomial.map (Int.castRingHom ℚ))) :
    p * q ∈ Set.range (Polynomial.map (Int.castRingHom ℚ)) := by
  obtain ⟨p₀, rfl⟩ := hp
  obtain ⟨q₀, rfl⟩ := hq
  exact ⟨p₀ * q₀, Polynomial.map_mul _⟩

/-- Any integer `x = a + k * (b - a)` in the arithmetic progression `a + (b - a)ℤ` (when
`2 ≤ (a - b).natAbs`) fails the coprimality condition `IsCoprime (x - a) (x - b)`. -/
theorem not_isCoprime_sub_of_mem_progression {a b : ℤ} (hab : 2 ≤ (a - b).natAbs) (k : ℤ) :
    ¬ IsCoprime (a + k * (b - a) - a) (a + k * (b - a) - b) := by
  intro hcop
  have h1 : a + k * (b - a) - a = k * (b - a) := by ring
  have h2 : a + k * (b - a) - b = (k - 1) * (b - a) := by ring
  rw [h1, h2] at hcop
  have hu : IsUnit (b - a) :=
    isCoprime_self.mp (IsCoprime.mul_right_iff.mp (IsCoprime.mul_left_iff.mp hcop).2).2
  rcases Int.isUnit_iff.mp hu with h | h <;> omega

private lemma coeff_insert_insert_not_mem_range_intCast
    {X : Finset ℤ} {a b : ℤ} (ha : a ∉ X) (hb : b ∉ X) (hab : a ≠ b) {f : ℤ → ℤ}
    (hXb : interpPoly f (insert b X) ∈ Set.range (Polynomial.map (Int.castRingHom ℚ)))
    (hXab : interpPoly f (insert a (insert b X)) ∉ Set.range (Polynomial.map (Int.castRingHom ℚ))) :
    (interpPoly f (insert a (insert b X))).coeff (X.card + 1) ∉
      Set.range (Int.cast : ℤ → ℚ) := by
  have ha' : a ∉ insert b X := by simp [ha, hab]
  intro hc
  have hins := interpPoly_insert_eq f ha'
  rw [Finset.card_insert_of_notMem hb] at hins
  apply hXab
  rw [hins]
  exact add_mem_range_intCast hXb
    (mul_mem_range_intCast (C_mem_range_intCast_of_mem_range hc)
      (prod_X_sub_C_mem_range_intCast (insert b X)))

/-- **Remark 6 (interpolant form)**: under the hypotheses of Theorem 8, no integer
`x = a + k * (b - a) ∉ X` can be added to `X` while preserving integer interpolants with both `a`
and `b`: there is no extension `g : ℤ → ℤ` agreeing with `f` on `insert a (insert b X)` such that
both `interpPoly g (insert x (insert a X))` and `interpPoly g (insert x (insert b X))` have integer
coefficients. -/
theorem not_exists_interpPoly_add_mem_progression
    {X : Finset ℤ} {a b : ℤ} (ha : a ∉ X) (hb : b ∉ X) (hab : a ≠ b) {f : ℤ → ℤ}
    (hXa : interpPoly f (insert a X) ∈ Set.range (Polynomial.map (Int.castRingHom ℚ)))
    (hXb : interpPoly f (insert b X) ∈ Set.range (Polynomial.map (Int.castRingHom ℚ)))
    (hXab : interpPoly f (insert a (insert b X)) ∉ Set.range (Polynomial.map (Int.castRingHom ℚ)))
    {k : ℤ} (hx : a + k * (b - a) ∉ X) :
    ¬ ∃ g : ℤ → ℤ,
      (∀ z ∈ insert a (insert b X), g z = f z) ∧
      interpPoly g (insert (a + k * (b - a)) (insert a X)) ∈
        Set.range (Polynomial.map (Int.castRingHom ℚ)) ∧
      interpPoly g (insert (a + k * (b - a)) (insert b X)) ∈
        Set.range (Polynomial.map (Int.castRingHom ℚ)) := by
  let x : ℤ := a + k * (b - a)
  have hx' : x ∉ X := hx
  change ¬ ∃ g : ℤ → ℤ,
    (∀ z ∈ insert a (insert b X), g z = f z) ∧
    interpPoly g (insert x (insert a X)) ∈ Set.range (Polynomial.map (Int.castRingHom ℚ)) ∧
    interpPoly g (insert x (insert b X)) ∈ Set.range (Polynomial.map (Int.castRingHom ℚ))
  rintro ⟨g, hg_eq, hga, hgb⟩
  by_cases hxa : x = a
  · rw [hxa] at hgb
    have hcongr : interpPoly g (insert a (insert b X)) = interpPoly f (insert a (insert b X)) :=
      interpPoly_congr hg_eq
    rw [hcongr] at hgb
    exact hXab hgb
  · by_cases hxb : x = b
    · rw [hxb, Finset.insert_comm] at hga
      have hcongr : interpPoly g (insert a (insert b X)) = interpPoly f (insert a (insert b X)) :=
        interpPoly_congr hg_eq
      rw [hcongr] at hga
      exact hXab hga
    · have hxa_mem : x ∉ insert a X := by simp [Finset.mem_insert, hxa, hx']
      have hxb_mem : x ∉ insert b X := by simp [Finset.mem_insert, hxb, hx']
      set c : ℚ := (interpPoly f (insert a (insert b X))).coeff (X.card + 1)
      have hc_not_int : c ∉ Set.range (Int.cast : ℤ → ℚ) :=
        coeff_insert_insert_not_mem_range_intCast ha hb hab hXb hXab
      obtain ⟨pa₀, hpa₀⟩ := hXa
      obtain ⟨pb₀, hpb₀⟩ := hXb
      obtain ⟨pa₁, hpa₁⟩ := hga
      obtain ⟨pb₁, hpb₁⟩ := hgb
      have hga_eq : interpPoly g (insert a X) = interpPoly f (insert a X) :=
        interpPoly_congr fun z hz ↦ hg_eq z (by
          rcases Finset.mem_insert.mp hz with hza | hzX
          · rw [hza]
            exact Finset.mem_insert_self a _
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hzX))
      have hgb_eq : interpPoly g (insert b X) = interpPoly f (insert b X) :=
        interpPoly_congr fun z hz ↦ hg_eq z (Finset.mem_insert_of_mem hz)
      let α : ℤ := pa₀.coeff X.card
      let β : ℤ := pb₀.coeff X.card
      have hexch : (pa₀ - pb₀).map (Int.castRingHom ℚ) =
          Polynomial.C (c * ((a : ℚ) - (b : ℚ))) *
            ∏ z ∈ X, (Polynomial.X - Polynomial.C (z : ℚ)) := by
        rw [Polynomial.map_sub, hpa₀, hpb₀, interpPoly_insert_sub_interpPoly_insert f ha hb hab]
      have hc_diff : ((α - β : ℤ) : ℚ) = c * ((a : ℚ) - (b : ℚ)) := by
        have hcoeff := congrArg (fun p : Polynomial ℚ ↦ p.coeff X.card) hexch
        simp only [Polynomial.coeff_map, Polynomial.coeff_sub, Int.coe_castRingHom,
          Polynomial.coeff_C_mul, coeff_card_prod_X_sub_C, mul_one] at hcoeff
        simpa [α, β] using hcoeff
      have hdiff₀ : pa₀ - pb₀ =
          Polynomial.C (α - β) * ∏ z ∈ X, (Polynomial.X - Polynomial.C z) := by
        apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
        rw [hexch, ← hc_diff]
        simp [Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X]
      let s : ℤ := pa₁.coeff (insert a X).card
      let t : ℤ := pb₁.coeff (insert b X).card
      have hpa₁_eq : pa₁ = pa₀ + Polynomial.C s *
          ((Polynomial.X - Polynomial.C a) * ∏ z ∈ X, (Polynomial.X - Polynomial.C z)) := by
        apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
        rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_mul,
          Polynomial.map_sub, Polynomial.map_X, Polynomial.map_prod, hpa₁, hpa₀,
          interpPoly_insert_eq g hxa_mem, hga_eq, Finset.prod_insert ha]
        have hs : (s : ℚ) =
            (interpPoly g (insert x (insert a X))).coeff (insert a X).card := by
          rw [← hpa₁, Polynomial.coeff_map, Int.coe_castRingHom]
        simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Int.coe_castRingHom,
          ← hs]
      have hpb₁_eq : pb₁ = pb₀ + Polynomial.C t *
          ((Polynomial.X - Polynomial.C b) * ∏ z ∈ X, (Polynomial.X - Polynomial.C z)) := by
        apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
        rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_mul,
          Polynomial.map_sub, Polynomial.map_X, Polynomial.map_prod, hpb₁, hpb₀,
          interpPoly_insert_eq g hxb_mem, hgb_eq, Finset.prod_insert hb]
        have ht : (t : ℚ) =
            (interpPoly g (insert x (insert b X))).coeff (insert b X).card := by
          rw [← hpb₁, Polynomial.coeff_map, Int.coe_castRingHom]
        simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Int.coe_castRingHom,
          ← ht]
      have hpa₁_eval : pa₁.eval x = g x := by
        apply Int.cast_injective (α := ℚ)
        have hv := congrArg (fun p : Polynomial ℚ ↦ p.eval (x : ℚ)) hpa₁
        simpa [eval_interpPoly_of_mem g (Finset.mem_insert_self x (insert a X))] using hv
      have hpb₁_eval : pb₁.eval x = g x := by
        apply Int.cast_injective (α := ℚ)
        have hv := congrArg (fun p : Polynomial ℚ ↦ p.eval (x : ℚ)) hpb₁
        simpa [eval_interpPoly_of_mem g (Finset.mem_insert_self x (insert b X))] using hv
      have hsub_eval : (pa₁ - pb₁).eval x = 0 := by
        rw [Polynomial.eval_sub, hpa₁_eval, hpb₁_eval, sub_self]
      have hfac : ((α - β) + s * (x - a) - t * (x - b)) *
          ∏ z ∈ X, (x - z) = 0 := by
        have hlin : (pa₁ - pb₁).eval x =
            ((α - β) + s * (x - a) - t * (x - b)) * ∏ z ∈ X, (x - z) := by
          have hpol : pa₁ - pb₁ =
              (Polynomial.C (α - β) + Polynomial.C s * (Polynomial.X - Polynomial.C a) -
                Polynomial.C t * (Polynomial.X - Polynomial.C b)) *
                ∏ z ∈ X, (Polynomial.X - Polynomial.C z) := by
            calc
              pa₁ - pb₁ = (pa₀ - pb₀) +
                  (Polynomial.C s * (Polynomial.X - Polynomial.C a) -
                    Polynomial.C t * (Polynomial.X - Polynomial.C b)) *
                    ∏ z ∈ X, (Polynomial.X - Polynomial.C z) := by
                rw [hpa₁_eq, hpb₁_eq]; ring
              _ = _ := by rw [hdiff₀]; ring
          rw [hpol]
          simp [Polynomial.eval_prod]
        rw [← hlin]
        exact hsub_eval
      have hprod_ne : ∏ z ∈ X, (x - z) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro z hz
        exact sub_ne_zero.mpr fun hxz ↦ hx' (hxz ▸ hz)
      have hzero : (α - β) + s * (x - a) - t * (x - b) = 0 :=
        (mul_eq_zero.mp hfac).resolve_right hprod_ne
      have hdvd : α - β = (s * k - t * (k - 1)) * (a - b) := by
        have hxa' : x - a = k * (b - a) := by dsimp [x]; ring
        have hxb' : x - b = (k - 1) * (b - a) := by dsimp [x]; ring
        rw [hxa', hxb'] at hzero
        linarith
      have hq : ((s * k - t * (k - 1) : ℤ) : ℚ) * ((a : ℚ) - (b : ℚ)) =
          c * ((a : ℚ) - (b : ℚ)) := by
        have hcast : ((s * k - t * (k - 1) : ℤ) : ℚ) * ((a : ℚ) - (b : ℚ)) =
            ((α - β : ℤ) : ℚ) := by
          norm_cast
          exact hdvd.symm
        rw [hc_diff] at hcast
        exact hcast
      have hab_ne_Q : ((a : ℚ) - (b : ℚ)) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hab
      exact hc_not_int ⟨s * k - t * (k - 1), mul_right_cancel₀ hab_ne_Q hq⟩

/-- **Remark 6 (LIP continuation form)**: under the hypotheses of Theorem 8, no subset `U : Set ℤ`
containing `(X : Set ℤ)` and an integer `x = a + k * (b - a) ∉ X` carries a LIP function
`g : LIP U` continuing simultaneously to `ga : LIP (insert a U)` and `gb : LIP (insert b U)`
agreeing with `f` on `insert a X` and `insert b X` respectively. -/
theorem not_exists_lip_continuation_pair_of_mem_progression
    {X : Finset ℤ} {a b : ℤ} (ha : a ∉ X) (hb : b ∉ X) (hab : a ≠ b) {f : ℤ → ℤ}
    (hXa : interpPoly f (insert a X) ∈ Set.range (Polynomial.map (Int.castRingHom ℚ)))
    (hXb : interpPoly f (insert b X) ∈ Set.range (Polynomial.map (Int.castRingHom ℚ)))
    (hXab : interpPoly f (insert a (insert b X)) ∉ Set.range (Polynomial.map (Int.castRingHom ℚ)))
    {k : ℤ} (hx : a + k * (b - a) ∉ X) {U : Set ℤ} (hXU : (X : Set ℤ) ⊆ U)
    (hxU : a + k * (b - a) ∈ U) :
    ¬ ∃ (g : LIP U) (ga : LIP (insert a U)) (gb : LIP (insert b U)),
      IsLIPContinuation (Set.subset_insert a U) g ga ∧
      IsLIPContinuation (Set.subset_insert b U) g gb ∧
      (∀ z (hz : z ∈ insert a X),
        (ga : ↥(insert a U) → ℤ)
          ⟨z, Set.insert_subset_insert hXU (Finset.coe_insert a X ▸ Finset.mem_coe.mpr hz)⟩ =
          f z) ∧
      (∀ z (hz : z ∈ insert b X),
        (gb : ↥(insert b U) → ℤ)
          ⟨z, Set.insert_subset_insert hXU (Finset.coe_insert b X ▸ Finset.mem_coe.mpr hz)⟩ =
          f z) := by
  classical
  let x : ℤ := a + k * (b - a)
  rintro ⟨g, ga, gb, hca, hcb, hgaX, hgbX⟩
  let gExt : ℤ → ℤ := fun z ↦
    if hz : z ∈ insert a U then (ga : ↥(insert a U) → ℤ) ⟨z, hz⟩
    else if hzb : z ∈ insert b U then (gb : ↥(insert b U) → ℤ) ⟨z, hzb⟩
    else f z
  have hgExt_a : ∀ z (hz : z ∈ insert a U), gExt z = (ga : ↥(insert a U) → ℤ) ⟨z, hz⟩ := by
    intro z hz
    simp only [gExt, dite_eq_left hz]
  have hgExt_b : ∀ z (hz : z ∈ insert b U), gExt z = (gb : ↥(insert b U) → ℤ) ⟨z, hz⟩ := by
    intro z hzb
    by_cases hza : z ∈ insert a U
    · rw [hgExt_a z hza]
      have hzU : z ∈ U := by
        rcases hza with rfl | hzU
        · rcases hzb with hba | hzU
          · exact absurd hba hab
          · exact hzU
        · exact hzU
      have ha_eq := hca.coe_apply ⟨z, hzU⟩
      have hb_eq := hcb.coe_apply ⟨z, hzU⟩
      change (ga : ↥(insert a U) → ℤ) ⟨z, Set.mem_insert_of_mem a hzU⟩ =
        (gb : ↥(insert b U) → ℤ) ⟨z, Set.mem_insert_of_mem b hzU⟩
      rw [ha_eq, hb_eq]
    · simp only [gExt, dite_eq_right hza, dite_eq_left hzb]
  have hgExt_eq : ∀ z ∈ insert a (insert b X), gExt z = f z := by
    intro z hz
    simp only [Finset.mem_insert] at hz
    rcases hz with hza | hzb | hzX
    · have haU : a ∈ insert a U := Set.mem_insert a U
      rw [hza, hgExt_a a haU]
      exact hgaX a (Finset.mem_insert_self a X)
    · have hbU : b ∈ insert b U := Set.mem_insert b U
      rw [hzb, hgExt_b b hbU]
      exact hgbX b (Finset.mem_insert_self b X)
    · have hzU : z ∈ insert a U := Set.mem_insert_of_mem a (hXU hzX)
      rw [hgExt_a z hzU]
      exact hgaX z (Finset.mem_insert_of_mem hzX)
  have hga_int : interpPoly gExt (insert x (insert a X)) ∈
      Set.range (Polynomial.map (Int.castRingHom ℚ)) := by
    let Ya : Finset ↥(insert a U) := (insert x (insert a X)).subtype (· ∈ insert a U)
    have hYa_img : Ya.image Subtype.val = insert x (insert a X) := by
      ext z
      simp only [Ya, Finset.mem_image, Finset.mem_subtype, Finset.mem_insert]
      refine ⟨fun ⟨w, hw, hweq⟩ ↦ hweq ▸ hw, ?_⟩
      rintro (hzx | hza | hzX)
      · exact ⟨⟨x, Set.mem_insert_of_mem a hxU⟩, Or.inl rfl, hzx.symm⟩
      · exact ⟨⟨a, Set.mem_insert a U⟩, Or.inr (Or.inl rfl), hza.symm⟩
      · exact ⟨⟨z, Set.mem_insert_of_mem a (hXU hzX)⟩, Or.inr (Or.inr hzX), rfl⟩
    obtain ⟨p, hp⟩ := (isLIP_iff_forall_interpPolyOn_mem_range_intCast.mp ga.2) Ya
    refine ⟨p, ?_⟩
    rw [hp]
    refine eq_interpPoly_of_degree_lt_of_eval_eq ?_ fun z hz ↦ ?_
    · rw [← hYa_img, Finset.card_image_of_injective Ya Subtype.coe_injective]
      exact degree_interpPolyOn_lt (ga : ↥(insert a U) → ℤ) Ya
    · rw [← hYa_img, Finset.mem_image] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      rw [eval_interpPolyOn_of_mem (ga : ↥(insert a U) → ℤ) hy, hgExt_a (y : ℤ) y.2]
  have hgb_int : interpPoly gExt (insert x (insert b X)) ∈
      Set.range (Polynomial.map (Int.castRingHom ℚ)) := by
    let Yb : Finset ↥(insert b U) := (insert x (insert b X)).subtype (· ∈ insert b U)
    have hYb_img : Yb.image Subtype.val = insert x (insert b X) := by
      ext z
      simp only [Yb, Finset.mem_image, Finset.mem_subtype, Finset.mem_insert]
      refine ⟨fun ⟨w, hw, hweq⟩ ↦ hweq ▸ hw, ?_⟩
      rintro (hzx | hzb | hzX)
      · exact ⟨⟨x, Set.mem_insert_of_mem b hxU⟩, Or.inl rfl, hzx.symm⟩
      · exact ⟨⟨b, Set.mem_insert b U⟩, Or.inr (Or.inl rfl), hzb.symm⟩
      · exact ⟨⟨z, Set.mem_insert_of_mem b (hXU hzX)⟩, Or.inr (Or.inr hzX), rfl⟩
    obtain ⟨p, hp⟩ := (isLIP_iff_forall_interpPolyOn_mem_range_intCast.mp gb.2) Yb
    refine ⟨p, ?_⟩
    rw [hp]
    refine eq_interpPoly_of_degree_lt_of_eval_eq ?_ fun z hz ↦ ?_
    · rw [← hYb_img, Finset.card_image_of_injective Yb Subtype.coe_injective]
      exact degree_interpPolyOn_lt (gb : ↥(insert b U) → ℤ) Yb
    · rw [← hYb_img, Finset.mem_image] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      rw [eval_interpPolyOn_of_mem (gb : ↥(insert b U) → ℤ) hy, hgExt_b (y : ℤ) y.2]
  exact not_exists_interpPoly_add_mem_progression ha hb hab hXa hXb hXab hx
    ⟨gExt, hgExt_eq, hga_int, hgb_int⟩

/-- The domain `2ℤ ∪ {-1, 1}` of Example 3. -/
def exampleThreeSet : Set ℤ :=
  {x : ℤ | Even x} ∪ {-1, 1}

private lemma even_iff_isCoprime_add_one_neg_two (x : ℤ) :
    Even x ↔ IsCoprime (x - (-1)) ((-1) - 1) := by
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨1, k, by ring⟩
  · rintro ⟨u, v, huv⟩
    have hodd : u * (x + 1) = 1 + 2 * v := by
      have hid : u * (x + 1) - (1 + 2 * v) = u * (x - (-1)) + v * ((-1) - 1) - 1 := by ring
      rw [huv, sub_self] at hid
      exact sub_eq_zero.mp hid
    have hx_not_odd : ¬ Odd x := by
      rintro ⟨k, rfl⟩
      have hid : 2 * (u * (k + 1) - v) - 1 = u * (2 * k + 1 + 1) - (1 + 2 * v) := by ring
      rw [hodd, sub_self] at hid
      omega
    exact Int.not_odd_iff_even.mp hx_not_odd

private lemma evenSet_union_pair_eq_exampleThreeSet :
    insert (-1 : ℤ) (insert (1 : ℤ)
      ((({0} : Finset ℤ) : Set ℤ) ∪ {x : ℤ | IsCoprime (x - (-1)) ((-1) - 1)})) =
      exampleThreeSet := by
  ext x
  simp only [Set.mem_insert_iff, Set.mem_union, Finset.mem_coe, Finset.mem_singleton,
    Set.mem_singleton_iff, ← even_iff_isCoprime_add_one_neg_two, exampleThreeSet]
  constructor
  · rintro (rfl | rfl | rfl | hx)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl Even.zero
    · exact Or.inl hx
  · rintro (hx | rfl | rfl)
    · exact Or.inr (Or.inr (Or.inr hx))
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)

private lemma exampleThreeSet_diff_neg_one_eq :
    exampleThreeSet \ {-1} =
      insert (1 : ℤ) ((({0} : Finset ℤ) : Set ℤ) ∪ {x : ℤ | IsCoprime (x - (-1)) ((-1) - 1)}) := by
  ext x
  simp only [Set.mem_sdiff, exampleThreeSet, Set.mem_union, Finset.mem_coe, Finset.mem_singleton,
    Set.mem_singleton_iff, Set.mem_insert_iff, ← even_iff_isCoprime_add_one_neg_two]
  constructor
  · rintro ⟨hx | rfl | rfl, hne⟩
    · exact Or.inr (Or.inr hx)
    · exact absurd rfl hne
    · exact Or.inl rfl
  · rintro (rfl | rfl | hx)
    · exact ⟨Or.inr (Or.inr rfl), by decide⟩
    · exact ⟨Or.inl Even.zero, by decide⟩
    · refine ⟨Or.inl hx, ?_⟩
      rintro rfl
      rcases hx with ⟨k, hk⟩
      omega

private lemma exampleThreeSet_diff_one_eq :
    exampleThreeSet \ {1} =
      insert (-1 : ℤ)
        ((({0} : Finset ℤ) : Set ℤ) ∪ {x : ℤ | IsCoprime (x - (-1)) ((-1) - 1)}) := by
  ext x
  simp only [Set.mem_sdiff, exampleThreeSet, Set.mem_union, Finset.mem_coe, Finset.mem_singleton,
    Set.mem_singleton_iff, Set.mem_insert_iff, ← even_iff_isCoprime_add_one_neg_two]
  constructor
  · rintro ⟨hx | rfl | rfl, hne⟩
    · exact Or.inr (Or.inr hx)
    · exact Or.inl rfl
    · exact absurd rfl hne
  · rintro (rfl | rfl | hx)
    · exact ⟨Or.inr (Or.inl rfl), by decide⟩
    · exact ⟨Or.inl Even.zero, by decide⟩
    · refine ⟨Or.inl hx, ?_⟩
      rintro rfl
      rcases hx with ⟨k, hk⟩
      omega

private lemma isLIP_of_set_eq {S T : Set ℤ} (hST : S = T) {f : T → ℤ}
    (hf : IsLIP f) : IsLIP (fun x : S ↦ f ⟨(x : ℤ), hST ▸ x.2⟩) := by
  subst hST; exact hf

private lemma not_isLIP_of_set_eq {S T : Set ℤ} (hST : S = T) {f : T → ℤ}
    (hf : ¬ IsLIP f) : ¬ IsLIP (fun x : S ↦ f ⟨(x : ℤ), hST ▸ x.2⟩) := by
  subst hST; exact hf

/-- **Example 3**: there exists a function `f : exampleThreeSet → ℤ` on `2ℤ ∪ {-1, 1}` which is
not LIP, whereas its restrictions to `exampleThreeSet \ {-1}` and `exampleThreeSet \ {1}` are
both LIP. -/
theorem exists_nonLIP_on_exampleThreeSet :
    ∃ f : exampleThreeSet → ℤ,
      ¬ IsLIP f ∧
      IsLIP (fun x : (exampleThreeSet \ {-1} : Set ℤ) ↦ f (Set.inclusion Set.sdiff_subset x)) ∧
      IsLIP (fun x : (exampleThreeSet \ {1} : Set ℤ) ↦ f (Set.inclusion Set.sdiff_subset x)) := by
  have hXa : interpPoly triangularFun (insert (-1 : ℤ) ({0} : Finset ℤ)) ∈
      Set.range (Polynomial.map (Int.castRingHom ℚ)) := by
    rw [interpPoly_triangularFun_neg_one_zero]
    exact ⟨0, Polynomial.map_zero _⟩
  have hXb : interpPoly triangularFun (insert (1 : ℤ) ({0} : Finset ℤ)) ∈
      Set.range (Polynomial.map (Int.castRingHom ℚ)) := by
    have hcomm : (insert (1 : ℤ) ({0} : Finset ℤ)) = {0, 1} := by decide
    rw [hcomm, interpPoly_triangularFun_zero_one]
    exact ⟨Polynomial.X, Polynomial.map_X _⟩
  have hXab : interpPoly triangularFun (insert (-1 : ℤ) (insert (1 : ℤ) ({0} : Finset ℤ))) ∉
      Set.range (Polynomial.map (Int.castRingHom ℚ)) := by
    have hperm : (insert (-1 : ℤ) (insert (1 : ℤ) ({0} : Finset ℤ))) = {-1, 0, 1} := by decide
    rw [hperm]
    exact interpPoly_triangularFun_not_mem_range_intCast
  obtain ⟨_, _, _, _, ga, gb, _, _, _, _, gab, hgab_a, hgab_b, hgab_notLIP⟩ :=
    exists_lip_continuation_pair_of_interpPoly_not_mem_range
      (X := ({0} : Finset ℤ)) (a := -1) (b := 1) (by decide) (by decide) (by decide) hXa hXb hXab
  let f : exampleThreeSet → ℤ :=
    fun x ↦ gab ⟨(x : ℤ), evenSet_union_pair_eq_exampleThreeSet.symm ▸ x.2⟩
  refine ⟨f, not_isLIP_of_set_eq evenSet_union_pair_eq_exampleThreeSet.symm hgab_notLIP, ?_, ?_⟩
  · have hfun : (fun x : (exampleThreeSet \ {-1} : Set ℤ) ↦ f (Set.inclusion Set.sdiff_subset x)) =
        (fun x : (exampleThreeSet \ {-1} : Set ℤ) ↦
          (gb : ↥(insert (1 : ℤ) ((({0} : Finset ℤ) : Set ℤ) ∪
            {z : ℤ | IsCoprime (z - (-1)) ((-1) - 1)})) → ℤ)
            ⟨(x : ℤ), exampleThreeSet_diff_neg_one_eq ▸ x.2⟩) :=
      funext fun x ↦ hgab_b ⟨(x : ℤ), exampleThreeSet_diff_neg_one_eq ▸ x.2⟩
    rw [hfun]
    exact isLIP_of_set_eq exampleThreeSet_diff_neg_one_eq gb.2
  · have hfun : (fun x : (exampleThreeSet \ {1} : Set ℤ) ↦ f (Set.inclusion Set.sdiff_subset x)) =
        (fun x : (exampleThreeSet \ {1} : Set ℤ) ↦
          (ga : ↥(insert (-1 : ℤ) ((({0} : Finset ℤ) : Set ℤ) ∪
            {z : ℤ | IsCoprime (z - (-1)) ((-1) - 1)})) → ℤ)
            ⟨(x : ℤ), exampleThreeSet_diff_one_eq ▸ x.2⟩) :=
      funext fun x ↦ hgab_a ⟨(x : ℤ), exampleThreeSet_diff_one_eq ▸ x.2⟩
    rw [hfun]
    exact isLIP_of_set_eq exampleThreeSet_diff_one_eq ga.2

end Papers.arxiv_2401_17955
