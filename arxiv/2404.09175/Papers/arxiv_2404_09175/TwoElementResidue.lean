module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunlin Wang, "Expansions in completions of
   global function fields", arXiv:2404.09175v1, https://arxiv.org/abs/2404.09175. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_09175.PowerSeriesExpansion

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Algebraic.Basic
import TauCeti.Computability.AutomaticSequence
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.RingTheory.LaurentSeries.Basic

/-!
# Property B for Two-Element Complete Residue Systems over `𝔽₂`

Formalization of Property B for two-element complete residue systems modulo `X` in
`PowerSeries (ZMod 2)` and a concrete non-additively closed witness `{1 + X, X^2}`, following
Section 3 of `arXiv:2404.09175v1` ("Expansions in completions of global function fields").

## Main declarations

* `PowerSeries.hasPropertyB_two_element_F2`: a two-element complete residue system `{f₁, f₂}`
  modulo `X` in `PowerSeries (ZMod 2)` has Property B in base `2` if and only if `f₁` and `f₂`
  are algebraic over `RatFunc (ZMod 2)`.
* `PowerSeries.hasPropertyB_two_element_F2_nonAddClosed_example`: `{1 + X, X^2}` is a complete
  residue system modulo `X` over `ZMod 2` that is not additively closed yet satisfies Property B.

## Source correspondence

* `PowerSeries.hasPropertyB_two_element_F2`: `arXiv:2404.09175v1`, Section 3, Theorem 3.8
  (`\label{case q=2}`).
* `PowerSeries.hasPropertyB_two_element_F2_nonAddClosed_example`: intended-domain non-additively
  closed check for `arXiv:2404.09175v1`, Section 3, Theorem 3.8.

## Formalization notes

None.
-/

public section

open scoped LaurentSeries PowerSeries Polynomial WithZero RatFunc IntermediateField
open TauCeti

namespace Papers.arxiv_2404_09175

private lemma eq_zero_of_forall_mem_filtration_alg {k F : Type*} [Field k] [Field F] [Algebra k F]
    {P : Place k F} {π : P.Completion} (hπ : 0 < P.completionPlace.ord π) {z : P.Completion}
    (hz : ∀ N : ℕ, z ∈ P.completionPlace.filtration ((N : ℤ) * P.completionPlace.ord π)) :
    z = 0 := by
  by_contra hz0
  obtain ⟨N, hN⟩ := exists_nat_gt (P.completionPlace.ord z / P.completionPlace.ord π)
  have hle := (P.completionPlace.mem_filtration_iff_le_ord hz0).mp (hz N)
  have hlt := (Int.ediv_lt_iff_lt_mul hπ).mp hN; linarith

namespace PowerSeries

private lemma coeff_zero_two_element_F2 {f₁ f₂ : PowerSeries (ZMod 2)}
    (hΓ : IsCompleteResidueSystem (ZMod 2) {f₁, f₂} PowerSeries.X) :
    (PowerSeries.coeff 0 f₁ = 1 ∧ PowerSeries.coeff 0 f₂ = 0) ∨
      (PowerSeries.coeff 0 f₁ = 0 ∧ PowerSeries.coeff 0 f₂ = 1) := by
  have hrep : ∀ c : ZMod 2, ∃ γ ∈ ({f₁, f₂} : Set (PowerSeries (ZMod 2))),
      PowerSeries.coeff 0 γ = c := fun c ↦ by
    obtain ⟨γ, ⟨hγ, _, hdiff⟩, _⟩ := (isCompleteResidueSystem_iff.mp hΓ) (PowerSeries.C c)
    have hc := congrArg PowerSeries.constantCoeff hdiff
    simp only [map_sub, PowerSeries.constantCoeff_C, map_mul, PowerSeries.constantCoeff_X,
      zero_mul, sub_eq_zero, ← PowerSeries.coeff_zero_eq_constantCoeff] at hc
    exact ⟨γ, hγ, hc.symm⟩
  obtain ⟨γ₁, hγ₁, hc₁⟩ := hrep 1; obtain ⟨γ₀, hγ₀, hc₀⟩ := hrep 0
  rcases hγ₁ with rfl | h1 <;> rcases hγ₀ with h0 | h0
  · rw [h0, hc₁] at hc₀; exact absurd hc₀ one_ne_zero
  · rw [Set.mem_singleton_iff] at h0; subst h0; exact Or.inl ⟨hc₁, hc₀⟩
  · rw [Set.mem_singleton_iff] at h1; subst h1 h0; exact Or.inr ⟨hc₀, hc₁⟩
  · rw [Set.mem_singleton_iff] at h1 h0; rw [h1] at hc₁; rw [h0] at hc₀
    exact absurd (hc₁.symm.trans hc₀) one_ne_zero

private lemma hasPropertyB_two_element_F2_ordered {f₁ f₂ : PowerSeries (ZMod 2)}
    (hΓ : IsCompleteResidueSystem (ZMod 2) {f₁, f₂} PowerSeries.X)
    (hc1 : PowerSeries.coeff 0 f₁ = 1) (hc2 : PowerSeries.coeff 0 f₂ = 0) :
    HasPropertyB (ZMod 2) 2 {f₁, f₂} PowerSeries.X ↔
      IsAlgebraic (RatFunc (ZMod 2)) (f₁ : LaurentSeries (ZMod 2)) ∧
      IsAlgebraic (RatFunc (ZMod 2)) (f₂ : LaurentSeries (ZMod 2)) := by
  have hX0 : (PowerSeries.X : PowerSeries (ZMod 2)) ≠ 0 := PowerSeries.X_ne_zero
  have hXc : PowerSeries.coeff 0 (PowerSeries.X : PowerSeries (ZMod 2)) = 0 := by simp
  let zLS : LaurentSeries (ZMod 2) :=
    algebraMap (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2)) RatFunc.X
  have hzLS_coe : ((PowerSeries.X : PowerSeries (ZMod 2)) : LaurentSeries (ZMod 2)) = zLS :=
    powerSeriesX_coe_eq_ratFuncX (ZMod 2)
  constructor
  · intro hB
    have hB_place := (powerSeries_hasPropertyB_iff_placeX 2 hX0 hXc hΓ).mp hB
    have hnec := (Place.isAlgebraicOver_pi_and_mem_of_hasPropertyB
      (IsFunctionField.ratFunc (ZMod 2)) (ord_equivLaurentX_symm_pos hX0 hXc)
      (isCompleteResidueSystem_equivPowerSeriesX_iff.mp hΓ) hB_place).2
    refine ⟨?_, ?_⟩
    · have h1 := hnec ((equivPowerSeriesX (ZMod 2)).symm f₁ : (placeX (ZMod 2)).Completion)
        (Set.mem_image_of_mem _ (Set.mem_insert f₁ {f₂}))
      rwa [isAlgebraicOver_placeX_iff, equivLaurentX_coe_symm_equivPowerSeriesX] at h1
    · have h2 := hnec ((equivPowerSeriesX (ZMod 2)).symm f₂ : (placeX (ZMod 2)).Completion)
        (Set.mem_image_of_mem _ (Set.mem_insert_of_mem f₁ (Set.mem_singleton f₂)))
      rwa [isAlgebraicOver_placeX_iff, equivLaurentX_coe_symm_equivPowerSeriesX] at h2
  · rintro ⟨hf₁, hf₂⟩
    rw [hasPropertyB_iff]
    intro x m a ha
    have ha_mem := (isExpansionFrom_iff.mp ha).1
    constructor
    · intro hx
      let c : ℕ → ZMod 2 := fun n ↦ PowerSeries.coeff 0 (a n)
      have ha_decomp : ∀ n : ℕ,
          (a n : LaurentSeries (ZMod 2)) =
            algebraMap (ZMod 2) (LaurentSeries (ZMod 2)) (c n) *
              ((f₁ : LaurentSeries (ZMod 2)) - (f₂ : LaurentSeries (ZMod 2))) +
            (f₂ : LaurentSeries (ZMod 2)) := fun n ↦ by
        rcases ha_mem n with h1 | h2
        · have hcn : c n = 1 := by dsimp [c]; rw [h1, hc1]
          rw [h1, hcn, map_one, one_mul, sub_add_cancel]
        · rw [Set.mem_singleton_iff] at h2
          have hcn : c n = 0 := by dsimp [c]; rw [h2, hc2]
          rw [h2, hcn, map_zero, zero_mul, zero_add]
      let g : PowerSeries (ZMod 2) := PowerSeries.mk c
      let s : LaurentSeries (ZMod 2) := HahnSeries.single m 1 * (g : LaurentSeries (ZMod 2))
      have hzLS_ne : zLS ≠ 0 := by simp [zLS, RatFunc.coe_X]
      have h1z_ne : (1 : LaurentSeries (ZMod 2)) - zLS ≠ 0 := fun h0 ↦ by
        have hc := congrArg (fun u : LaurentSeries (ZMod 2) ↦ u.coeff 0) h0
        simp [zLS, RatFunc.coe_X] at hc
      have hdiff_ne : (f₁ : LaurentSeries (ZMod 2)) - (f₂ : LaurentSeries (ZMod 2)) ≠ 0 := by
        intro h0
        have hc := congrArg (PowerSeries.coeff 0)
          (HahnSeries.ofPowerSeries_injective (sub_eq_zero.mp h0))
        rw [hc1, hc2] at hc; exact one_ne_zero hc
      have hrel : (1 - zLS) * x =
          ((f₁ : LaurentSeries (ZMod 2)) - (f₂ : LaurentSeries (ZMod 2))) * ((1 - zLS) * s) +
            (f₂ : LaurentSeries (ZMod 2)) * zLS ^ m := by
        have h_eq_c : (equivLaurentX (ZMod 2)).symm
            ((1 - zLS) * x -
              (((f₁ : LaurentSeries (ZMod 2)) - (f₂ : LaurentSeries (ZMod 2))) * ((1 - zLS) * s) +
                (f₂ : LaurentSeries (ZMod 2)) * zLS ^ m)) = 0 := by
          apply eq_zero_of_forall_mem_filtration_alg (ord_equivLaurentX_symm_pos hX0 hXc)
          intro N
          let M : ℕ := N + (-m).toNat
          let Xc : (placeX (ZMod 2)).Completion := (equivLaurentX (ZMod 2)).symm
            ((PowerSeries.X : PowerSeries (ZMod 2)) : LaurentSeries (ZMod 2))
          have hfilt_M := ((Place.isExpansionFrom_iff_forall_sub_mem_filtration
            (ord_equivLaurentX_symm_pos hX0 hXc) (by
              rintro _ ⟨f, _, rfl⟩; exact ((equivPowerSeriesX (ZMod 2)).symm f).2)).mp
            ((isExpansionFrom_equivLaurentX_iff hX0 hXc).mp ha)).2 M
          let remM := x - ∑ n ∈ Finset.range M,
            (a n : LaurentSeries (ZMod 2)) * zLS ^ (m + (n : ℤ))
          let tailS := s - ∑ n ∈ Finset.range M,
            algebraMap (ZMod 2) (LaurentSeries (ZMod 2)) (c n) * zLS ^ (m + (n : ℤ))
          have hgeom : (1 - zLS) * ∑ n ∈ Finset.range M, zLS ^ (m + (n : ℤ)) =
              zLS ^ m - zLS ^ (m + (M : ℤ)) := by
            induction M with
            | zero => simp
            | succ k ih =>
              rw [Finset.sum_range_succ, mul_add, ih, Nat.cast_succ, ← add_assoc,
                zpow_add₀ hzLS_ne (m + ↑k) 1, zpow_one]; ring
          have hdecomp_sum : ∑ n ∈ Finset.range M,
              (a n : LaurentSeries (ZMod 2)) * zLS ^ (m + (n : ℤ)) =
              ((f₁ : LaurentSeries (ZMod 2)) - (f₂ : LaurentSeries (ZMod 2))) *
                ∑ n ∈ Finset.range M,
                  algebraMap (ZMod 2) (LaurentSeries (ZMod 2)) (c n) * zLS ^ (m + (n : ℤ)) +
              (f₂ : LaurentSeries (ZMod 2)) * ∑ n ∈ Finset.range M, zLS ^ (m + (n : ℤ)) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun n _ ↦ ?_; rw [ha_decomp n]; ring
          have hid : (1 - zLS) * x -
              (((f₁ : LaurentSeries (ZMod 2)) - (f₂ : LaurentSeries (ZMod 2))) * ((1 - zLS) * s) +
                (f₂ : LaurentSeries (ZMod 2)) * zLS ^ m) =
              (1 - zLS) * remM -
              ((f₁ : LaurentSeries (ZMod 2)) - (f₂ : LaurentSeries (ZMod 2))) *
                ((1 - zLS) * tailS) -
              (f₂ : LaurentSeries (ZMod 2)) * zLS ^ (m + (M : ℤ)) := by
            dsimp [remM, tailS]; rw [hdecomp_sum]
            linear_combination (f₂ : LaurentSeries (ZMod 2)) * hgeom
          have hordX : (placeX (ZMod 2)).completionPlace.ord Xc = 1 := by
            have hX_eq : Xc = (placeX (ZMod 2)).completionEmbedding RatFunc.X := by
              apply (equivLaurentX (ZMod 2)).injective; dsimp [Xc]
              rw [AlgEquiv.apply_symm_apply, equivLaurentX_completionEmbedding, hzLS_coe]
            rw [hX_eq, (placeX (ZMod 2)).ord_completionEmbedding,
              Place.ord_adicOfIrreducible_X_self]
          rw [hid, map_sub, map_sub]
          refine ((placeX (ZMod 2)).completionPlace.filtration _).sub_mem
            (((placeX (ZMod 2)).completionPlace.filtration _).sub_mem ?_ ?_) ?_
          · have hrem_eq : (equivLaurentX (ZMod 2)).symm remM =
                (equivLaurentX (ZMod 2)).symm x -
                  ∑ n ∈ Finset.range M,
                    ((equivPowerSeriesX (ZMod 2)).symm (a n) : (placeX (ZMod 2)).Completion) *
                      Xc ^ (m + (n : ℤ)) := by
              dsimp [remM, Xc]; rw [map_sub, map_sum]; congr 1
              refine Finset.sum_congr rfl fun n _ ↦ ?_
              rw [map_mul, map_zpow₀, hzLS_coe]; congr 1
              exact equivLaurentX_symm_coe_powerSeries (a n)
            have h1z_int : (equivLaurentX (ZMod 2)).symm (1 - zLS) ∈
                (placeX (ZMod 2)).completionPlace.filtration 0 := by
              rw [(placeX (ZMod 2)).completionPlace.mem_filtration_zero_iff, ← hzLS_coe,
                ← (HahnSeries.ofPowerSeries ℤ (ZMod 2)).map_one,
                ← (HahnSeries.ofPowerSeries ℤ (ZMod 2)).map_sub]
              exact symm_equivLaurentX_coe_mem_integers (1 - PowerSeries.X)
            rw [map_mul, hrem_eq]
            have hmul := (placeX (ZMod 2)).completionPlace.mul_mem_filtration h1z_int hfilt_M
            rw [zero_add] at hmul
            exact (placeX (ZMod 2)).completionPlace.filtration_antitone
              (mul_le_mul_of_nonneg_right (by omega)
                (ord_equivLaurentX_symm_pos hX0 hXc).le) hmul
          · have hsingle_zpow : ∀ d : ℤ,
                (HahnSeries.single (1 : ℤ) (1 : ZMod 2)) ^ d = HahnSeries.single d 1 := by
              intro d; induction d using Int.induction_on with
              | zero => simp
              | succ i ih =>
                rw [zpow_add_one₀ (by simp), ih, HahnSeries.single_mul_single, mul_one]
              | pred i ih =>
                rw [zpow_sub_one₀ (by simp), ih, HahnSeries.inv_single, inv_one,
                  HahnSeries.single_mul_single, mul_one, sub_eq_add_neg]
            have htail_coeff : ∀ k < m + (M : ℤ), tailS.coeff k = 0 := by
              intro k hk
              have hci_coeff : ∀ i : ℕ,
                  ((HahnSeries.ofPowerSeries ℤ (ZMod 2))
                    (algebraMap (ZMod 2) (PowerSeries (ZMod 2)) (c i)) *
                      HahnSeries.single (m + (i : ℤ)) 1).coeff k =
                    if k = m + (i : ℤ) then c i else 0 := by
                intro i
                rw [HahnSeries.coeff_mul_single, mul_one, PowerSeries.coeff_coe]
                by_cases hki : k = m + (i : ℤ)
                · subst hki; simp
                · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hki)]
                  split_ifs with hneg
                  · rfl
                  · simp only [PowerSeries.algebraMap_eq, PowerSeries.coeff_C, ite_eq_right_iff]
                    intro h0; omega
              dsimp [tailS, s, g, zLS]
              simp only [HahnSeries.coeff_single_mul, one_mul, HahnSeries.coeff_sum,
                RatFunc.coe_X, hsingle_zpow, HahnSeries.algebraMap_apply', hci_coeff,
                PowerSeries.coeff_coe, PowerSeries.coeff_mk]
              by_cases hkm : k < m
              · rw [ite_eq_left_iff.mpr (by omega), zero_sub, neg_eq_zero]
                exact Finset.sum_eq_zero fun n _ ↦ ite_eq_right_iff.mpr (by omega)
              · have hk_nonneg : 0 ≤ k - m := by omega
                have hk_nat : ((k - m).toNat : ℤ) = k - m := Int.toNat_of_nonneg hk_nonneg
                rw [ite_eq_right_iff.mpr (by omega), Finset.sum_eq_single (k - m).toNat]
                · rw [ite_eq_left_iff.mpr (by omega), sub_eq_zero]; congr 1; omega
                · intro n _ hne; exact ite_eq_right_iff.mpr (by omega)
                · intro hmem
                  exact (hmem (Finset.mem_range.mpr (by omega : (k - m).toNat < M))).elim
            have htail_filt : (equivLaurentX (ZMod 2)).symm tailS ∈
                (placeX (ZMod 2)).completionPlace.filtration
                  ((m + (M : ℤ)) * (placeX (ZMod 2)).completionPlace.ord Xc) := by
              rw [(placeX (ZMod 2)).completionPlace.mem_filtration_iff,
                ← valuation_equivLaurentX, AlgEquiv.apply_symm_apply, hordX, mul_one]
              let u_tail := HahnSeries.single (-(m + (M : ℤ))) (1 : ZMod 2) * tailS
              have hu_le : (Valued.v u_tail : ℤᵐ⁰) ≤ 1 := by
                rw [LaurentSeries.valuation_le_one_iff]; intro j hj
                dsimp [u_tail]; rw [HahnSeries.coeff_single_mul, one_mul]
                exact htail_coeff _ (by omega)
              have htail_eq : tailS = HahnSeries.single (m + (M : ℤ)) (1 : ZMod 2) * u_tail := by
                dsimp [u_tail]; rw [← mul_assoc, HahnSeries.single_mul_single, add_neg_cancel,
                  mul_one, HahnSeries.single_zero_one, one_mul]
              rw [htail_eq, map_mul]
              have hv_single :
                  (Valued.v (HahnSeries.single (m + (M : ℤ)) (1 : ZMod 2)) : ℤᵐ⁰) ≤
                    WithZero.exp (-(m + (M : ℤ))) := by
                have hne : (HahnSeries.single (m + (M : ℤ)) (1 : ZMod 2) :
                    LaurentSeries (ZMod 2)) ≠ 0 := by simp
                rw [TauCeti.LaurentSeries.valuation_eq_exp_neg_order hne, WithZero.exp_le_exp,
                  neg_le_neg_iff]
                exact le_of_eq (HahnSeries.order_single one_ne_zero).symm
              calc _ ≤ WithZero.exp (-(m + (M : ℤ))) * 1 := by gcongr
                _ = WithZero.exp (-(m + (M : ℤ))) := mul_one _
            have hcoef_int : (equivLaurentX (ZMod 2)).symm
                (((f₁ : LaurentSeries (ZMod 2)) - (f₂ : LaurentSeries (ZMod 2))) * (1 - zLS)) ∈
                (placeX (ZMod 2)).completionPlace.filtration 0 := by
              rw [(placeX (ZMod 2)).completionPlace.mem_filtration_zero_iff, ← hzLS_coe,
                ← (HahnSeries.ofPowerSeries ℤ (ZMod 2)).map_one,
                ← (HahnSeries.ofPowerSeries ℤ (ZMod 2)).map_sub,
                ← (HahnSeries.ofPowerSeries ℤ (ZMod 2)).map_sub,
                ← (HahnSeries.ofPowerSeries ℤ (ZMod 2)).map_mul]
              exact symm_equivLaurentX_coe_mem_integers ((f₁ - f₂) * (1 - PowerSeries.X))
            rw [show ((f₁ : LaurentSeries (ZMod 2)) - (f₂ : LaurentSeries (ZMod 2))) *
                ((1 - zLS) * tailS) =
                (((f₁ : LaurentSeries (ZMod 2)) - (f₂ : LaurentSeries (ZMod 2))) * (1 - zLS)) *
                  tailS by ring, map_mul]
            have hmul := (placeX (ZMod 2)).completionPlace.mul_mem_filtration hcoef_int htail_filt
            rw [zero_add] at hmul
            exact (placeX (ZMod 2)).completionPlace.filtration_antitone
              (mul_le_mul_of_nonneg_right (by omega)
                (ord_equivLaurentX_symm_pos hX0 hXc).le) hmul
          · have hf₂_int : (equivLaurentX (ZMod 2)).symm (f₂ : LaurentSeries (ZMod 2)) ∈
                (placeX (ZMod 2)).completionPlace.filtration 0 :=
              (placeX (ZMod 2)).completionPlace.mem_filtration_zero_iff.mpr
                (symm_equivLaurentX_coe_mem_integers f₂)
            rw [map_mul, map_zpow₀, ← hzLS_coe]
            have hpow :=
              (placeX (ZMod 2)).completionPlace.mem_filtration_ord (Xc ^ (m + (M : ℤ)))
            rw [(placeX (ZMod 2)).completionPlace.ord_zpow] at hpow
            have hmul := (placeX (ZMod 2)).completionPlace.mul_mem_filtration hf₂_int hpow
            rw [zero_add] at hmul
            exact (placeX (ZMod 2)).completionPlace.filtration_antitone
              (mul_le_mul_of_nonneg_right (by omega)
                (ord_equivLaurentX_symm_pos hX0 hXc).le) hmul
        have hzero := congrArg (equivLaurentX (ZMod 2)) h_eq_c
        rw [AlgEquiv.apply_symm_apply, map_zero] at hzero
        exact sub_eq_zero.mp hzero
      have hs_eq : s = ((1 - zLS) * x - (f₂ : LaurentSeries (ZMod 2)) * zLS ^ m) /
          (((f₁ : LaurentSeries (ZMod 2)) - (f₂ : LaurentSeries (ZMod 2))) * (1 - zLS)) := by
        rw [eq_div_iff (mul_ne_zero hdiff_ne h1z_ne), hrel]; ring
      let algSub := (algebraicClosure (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2))).toSubfield
      have hmem : ∀ u : LaurentSeries (ZMod 2), IsAlgebraic (RatFunc (ZMod 2)) u ↔ u ∈ algSub :=
        fun _ ↦ mem_algebraicClosure_iff.symm
      have hzLS_alg : zLS ∈ algSub :=
        (hmem zLS).mp (isAlgebraic_algebraMap (RatFunc.X : RatFunc (ZMod 2)))
      have hs_alg : s ∈ algSub := by
        rw [hs_eq]
        exact algSub.div_mem (algSub.sub_mem
            (algSub.mul_mem (algSub.sub_mem algSub.one_mem hzLS_alg) ((hmem x).mp hx))
            (algSub.mul_mem ((hmem _).mp hf₂) (algSub.zpow_mem hzLS_alg m)))
          (algSub.mul_mem (algSub.sub_mem ((hmem _).mp hf₁) ((hmem _).mp hf₂))
            (algSub.sub_mem algSub.one_mem hzLS_alg))
      have hg_alg : IsAlgebraic (RatFunc (ZMod 2)) (g : LaurentSeries (ZMod 2)) := by
        have hg_eq : (g : LaurentSeries (ZMod 2)) = zLS ^ (-m) * s := by
          dsimp [s, zLS]; rw [RatFunc.coe_X, ← RatFunc.single_zpow, ← mul_assoc,
            HahnSeries.single_mul_single, neg_add_cancel, mul_one, HahnSeries.single_zero_one,
            one_mul]
        rw [hg_eq, hmem]; exact algSub.mul_mem (algSub.zpow_mem hzLS_alg (-m)) hs_alg
      have hc_aut : TauCeti.IsAutomatic 2 c := by
        have hc_eq : c = fun n : ℕ ↦ (g : LaurentSeries (ZMod 2)).coeff (0 + (n : ℤ)) := by
          ext n; simp [g, PowerSeries.coeff_coe]
        rw [hc_eq, ← LaurentSeries.isAlgebraic_iff_isAutomatic_coeff_from 2 (m := 0)
          (fun k hk ↦ by simp [PowerSeries.coeff_coe, hk])]
        exact hg_alg
      have ha_eq_c : a = fun n ↦ if c n = 1 then f₁ else f₂ := by
        ext n; rcases ha_mem n with h1 | h2
        · have hcn : c n = 1 := by dsimp [c]; rw [h1, hc1]
          rw [hcn]; simp [h1]
        · rw [Set.mem_singleton_iff] at h2
          have hcn : c n = 0 := by dsimp [c]; rw [h2, hc2]
          rw [hcn]; simp [h2]
      rw [ha_eq_c]
      exact TauCeti.IsAutomatic.map hc_aut fun d : ZMod 2 ↦ if d = 1 then f₁ else f₂
    · intro ha_aut
      have ha_c := (isExpansionFrom_equivLaurentX_iff hX0 hXc).mp ha
      rw [← AlgEquiv.apply_symm_apply (equivLaurentX (ZMod 2)) x, ← isAlgebraicOver_placeX_iff]
      refine Place.isAlgebraicOver_of_isAutomatic_expansionSeqFrom (placeX (ZMod 2))
        (IsFunctionField.ratFunc (ZMod 2)) (ord_equivLaurentX_symm_pos hX0 hXc)
        (isCompleteResidueSystem_equivPowerSeriesX_iff.mp hΓ) ?_ ?_ ha_c
        (TauCeti.IsAutomatic.map ha_aut (embedPowerSeriesX (ZMod 2)))
      · rw [isAlgebraicOver_placeX_iff, AlgEquiv.apply_symm_apply, hzLS_coe]
        exact isAlgebraic_algebraMap (RatFunc.X : RatFunc (ZMod 2))
      · rintro _ ⟨f, hf, rfl⟩
        rw [isAlgebraicOver_placeX_iff, equivLaurentX_coe_symm_equivPowerSeriesX]
        rcases hf with rfl | h2
        · exact hf₁
        · rw [Set.mem_singleton_iff] at h2; subst h2; exact hf₂

/-- Over `ZMod 2`, a two-element complete residue system `Γ = {f₁, f₂} ⊆ PowerSeries (ZMod 2)`
modulo `PowerSeries.X` has Property B in base `2` if and only if `f₁` and `f₂` are algebraic over
`RatFunc (ZMod 2)`. -/
theorem hasPropertyB_two_element_F2 {f₁ f₂ : PowerSeries (ZMod 2)}
    (hΓ : IsCompleteResidueSystem (ZMod 2) {f₁, f₂} PowerSeries.X) :
    HasPropertyB (ZMod 2) 2 {f₁, f₂} PowerSeries.X ↔
      IsAlgebraic (RatFunc (ZMod 2)) (f₁ : LaurentSeries (ZMod 2)) ∧
      IsAlgebraic (RatFunc (ZMod 2)) (f₂ : LaurentSeries (ZMod 2)) := by
  rcases coeff_zero_two_element_F2 hΓ with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
  · exact hasPropertyB_two_element_F2_ordered hΓ hc1 hc2
  · have hpair : ({f₁, f₂} : Set (PowerSeries (ZMod 2))) = {f₂, f₁} := Set.pair_comm f₁ f₂
    rw [hpair, and_comm]
    exact hasPropertyB_two_element_F2_ordered (hpair ▸ hΓ) hc2 hc1

/-- In `PowerSeries (ZMod 2)`, `Γ = {1 + X, X^2}` is a complete residue system modulo `X` that is
not additively closed, yet `(Γ, X)` has Property B in base `2`. -/
theorem hasPropertyB_two_element_F2_nonAddClosed_example :
    IsCompleteResidueSystem (ZMod 2)
      {1 + (PowerSeries.X : PowerSeries (ZMod 2)), PowerSeries.X ^ 2} PowerSeries.X ∧
    ¬ Set.IsAddClosed
      ({1 + (PowerSeries.X : PowerSeries (ZMod 2)), PowerSeries.X ^ 2} :
        Set (PowerSeries (ZMod 2))) ∧
    HasPropertyB (ZMod 2) 2
      {1 + (PowerSeries.X : PowerSeries (ZMod 2)), PowerSeries.X ^ 2} PowerSeries.X := by
  let f₁ : PowerSeries (ZMod 2) := 1 + PowerSeries.X
  let f₂ : PowerSeries (ZMod 2) := PowerSeries.X ^ 2
  have hc1 : PowerSeries.constantCoeff f₁ = 1 := by simp [f₁]
  have hc2 : PowerSeries.constantCoeff f₂ = 0 := by simp [f₂]
  have hΓ : IsCompleteResidueSystem (ZMod 2) {f₁, f₂} PowerSeries.X := by
    rw [isCompleteResidueSystem_iff]
    intro g
    have hcc : ∀ {γ u : PowerSeries (ZMod 2)}, g - γ = PowerSeries.X * u →
        PowerSeries.constantCoeff g = PowerSeries.constantCoeff γ := fun hu ↦ by
      have hc := congrArg PowerSeries.constantCoeff hu
      rw [map_sub, map_mul, PowerSeries.constantCoeff_X, zero_mul, sub_eq_zero] at hc
      exact hc
    rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) (PowerSeries.constantCoeff g) with hc0 | hc0
    · obtain ⟨u, hu⟩ := PowerSeries.X_dvd_iff.mpr (by simp [hc0, hc2] :
        PowerSeries.constantCoeff (g - f₂) = 0)
      refine ⟨f₂, ⟨by simp, u, hu⟩, ?_⟩
      rintro γ ⟨rfl | hγ2, _, hu'⟩
      · exact absurd ((hcc hu').symm.trans hc0) (hc1 ▸ one_ne_zero)
      · exact Set.mem_singleton_iff.mp hγ2
    · obtain ⟨u, hu⟩ := PowerSeries.X_dvd_iff.mpr (by simp [hc0, hc1] :
        PowerSeries.constantCoeff (g - f₁) = 0)
      refine ⟨f₁, ⟨by simp, u, hu⟩, ?_⟩
      rintro γ ⟨rfl | hγ2, _, hu'⟩
      · rfl
      · rw [Set.mem_singleton_iff.mp hγ2] at hu'
        exact absurd ((hcc hu').symm.trans hc0) (hc2 ▸ zero_ne_one)
  refine ⟨hΓ, fun hadd ↦ ?_, ?_⟩
  · have hsum := (Set.isAddClosed_def _).mp hadd (by simp : f₂ ∈ ({f₁, f₂} : Set _))
      (by simp : f₂ ∈ ({f₁, f₂} : Set _))
    rw [show f₂ + f₂ = 0 by ext n; simp [CharTwo.add_self_eq_zero]] at hsum
    rcases hsum with h01 | h02
    · have hc := congrArg PowerSeries.constantCoeff h01; simp at hc
    · rw [Set.mem_singleton_iff] at h02
      have hc := congrArg (PowerSeries.coeff 2) h02; simp at hc
  · rw [hasPropertyB_two_element_F2 hΓ]
    exact ⟨(by simp [f₁, RatFunc.coe_X] : (f₁ : LaurentSeries (ZMod 2)) =
        algebraMap (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2)) (1 + RatFunc.X)) ▸
          isAlgebraic_algebraMap _,
      (by simp [f₂, RatFunc.coe_X] : (f₂ : LaurentSeries (ZMod 2)) =
        algebraMap (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2)) (RatFunc.X ^ 2)) ▸
          isAlgebraic_algebraMap _⟩

end PowerSeries

end Papers.arxiv_2404_09175
