module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farzan Byramji, Vatsal Jha, Chandrima
   Kayal, Rajat Mittal, "Relations between monotone complexity measures based on decision tree
   complexity", arXiv:2406.07859, https://arxiv.org/abs/2406.07859. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_07859.SymmetricMonotone
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.QueryComplexity.NisanSzegedy
import CslibFrontier.Computability.QueryComplexity.Relations
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.LSeries.WeakPNT

/-!
# Sparsity Upper Bounds for Monotone and Symmetric Boolean Functions

This module formalizes the two sparsity upper-bound corollaries of Appendix D of
Byramji, Jha, Kayal, and Mittal (`arXiv:2406.07859`, L1598):

## Main results

* `monotoneBlockSensitivity_le_eight_mul_clog_sparsity_sq` ([KLMY21]):
  unconditional bound `mbs(f) ≤ 8 · (Nat.clog 2 (2 · spar(f)))^2` for every Boolean function `f`.
* `monotoneCertificate_le_eight_mul_clog_sparsity_sq_of_isMonotoneBool`,
  `monotoneCertificate_le_const_mul_logb_sparsity_sq_of_isMonotoneBool`
  (**Corollary, Appendix D, Part 1**): `MCC(f) = O((log₂ spar(f))^2)` for monotone `f`.
* `choose_prime_pred_le_sparsity_of_isSymmetric`:
  for symmetric `f` and any prime `p ≤ MCC(f) + 1`, `C(MCC(f), p - 1) ≤ spar(f)`.
* `exists_monotoneCertificate_le_one_add_mul_logb_sparsity_of_isSymmetric`,
  `exists_monotoneCertificate_le_one_add_mul_logb_sparsity_of_large_sparsity`
  (**Corollary, Appendix D, Part 2**): `MCC(f) ≤ (1 + o(1)) log₂(spar(f))` for symmetric `f`.
-/

public section

namespace Papers.arxiv_2406_07859

open Finset Filter Cslib Cslib.BitString Cslib.QueryComplexity

/-! ### Unconditional KLMY Bound `mbs(f) ≤ 8 · clog₂(2 · spar(f))^2` & Monotone Corollary -/

/-- Collapsing `k` disjoint monotone-sensitive blocks at `x` yields `h : BooleanFunction k` with
`s(h, 0^k) = k` and `spar(h) ≤ spar(f)`. -/
private theorem exists_full_sensitivity_collapse {n : ℕ} (f : BooleanFunction n)
    (x : BitString n) :
    ∃ h : BooleanFunction (monotoneBlockSensitivityAt f x),
      (∀ t : Fin (monotoneBlockSensitivityAt f x), IsSensitiveCoord h (fun _ ↦ false) t) ∧
      sparsity h ≤ sparsity f := by
  classical
  set k := monotoneBlockSensitivityAt f x
  obtain ⟨F, hF, hFcard⟩ := exists_isMonotoneSensitiveFamily_card_eq f x
  let eF : Fin k ≃ F := (finCongr hFcard.symm).trans F.equivFin.symm
  let B : Fin k → Block n := fun t ↦ (eF t).1
  have hBmem : ∀ t : Fin k, B t ∈ F := fun t ↦ (eF t).2
  have hBdisj : ∀ t₁ t₂ : Fin k, t₁ ≠ t₂ → Disjoint (B t₁) (B t₂) := fun t₁ t₂ hne ↦
    hF.2 (hBmem t₁) (hBmem t₂) fun h ↦ hne (eF.injective (Subtype.ext h))
  let collapse : BitString k → BitString n := fun u i ↦
    if x i = true then true
    else if h : ∃ t : Fin k, i ∈ B t then u h.choose else false
  let h : BooleanFunction k := fun u ↦ f (collapse u)
  refine ⟨h, fun t ↦ ?_, ?_⟩
  · have h0 : collapse (fun _ ↦ false) = x := by
      funext i
      dsimp only [collapse]
      cases hxi : x i <;> simp
    have ht : collapse (Function.update (fun _ ↦ false) t true) = flipBlock (B t) x := by
      funext i
      dsimp only [collapse]
      by_cases hiB : i ∈ B t
      · have hxi : x i = false := (hF.1 (B t) (hBmem t)).1 i hiB
        have hex : ∃ t' : Fin k, i ∈ B t' := ⟨t, hiB⟩
        have hch : hex.choose = t := by
          by_contra hne
          exact Finset.disjoint_left.mp (hBdisj hex.choose t hne) hex.choose_spec hiB
        rw [flipBlock_apply_of_mem hiB, hxi]
        simp only [Bool.false_eq_true, ↓reduceIte, hex, ↓reduceDIte, hch, Function.update_self,
          Bool.not_false]
      · rw [flipBlock_apply_of_notMem hiB]
        cases hxi : x i
        · simp only [Bool.false_eq_true, ↓reduceIte]
          split_ifs with hex
          · have hne : hex.choose ≠ t := fun heq ↦ hiB (heq ▸ hex.choose_spec)
            simp [hne]
          · rfl
        · simp
    rw [isSensitiveCoord_iff, Bool.not_false]
    change f (collapse (Function.update (fun _ ↦ false) t true)) ≠ f (collapse (fun _ ↦ false))
    rw [ht, h0]
    exact (hF.1 (B t) (hBmem t)).2
  · let alive (T : Finset (Fin n)) : Prop :=
      ∀ i ∈ T, x i = true ∨ ∃ t : Fin k, i ∈ B t
    let proj (T : Finset (Fin n)) : Finset (Fin k) :=
      Finset.univ.filter fun t : Fin k ↦ (T ∩ B t).Nonempty
    have hmon : ∀ (T : Finset (Fin n)) (u : BitString k),
        monomial ℝ T (collapse u) = if alive T then monomial ℝ (proj T) u else 0 := by
      intro T u
      by_cases hA : alive T
      · simp only [hA, ↓reduceIte, monomial_apply]
        have hiff : (∀ i ∈ T, collapse u i = true) ↔ ∀ t ∈ proj T, u t = true := by
          constructor
          · intro hall t ht
            obtain ⟨i, hi⟩ := (Finset.mem_filter.mp ht).2
            rw [Finset.mem_inter] at hi
            have hxi : x i = false := (hF.1 (B t) (hBmem t)).1 i hi.2
            have hex : ∃ t' : Fin k, i ∈ B t' := ⟨t, hi.2⟩
            have hch : hex.choose = t := by
              by_contra hne
              exact Finset.disjoint_left.mp (hBdisj hex.choose t hne) hex.choose_spec hi.2
            have hcol := hall i hi.1
            simp only [collapse, hxi, Bool.false_eq_true, ↓reduceIte, hex, ↓reduceDIte, hch] at hcol
            exact hcol
          · intro hall i hi
            rcases hA i hi with hxi | ⟨t, hit⟩
            · simp [collapse, hxi]
            · have hxi : x i = false := (hF.1 (B t) (hBmem t)).1 i hit
              have hex : ∃ t' : Fin k, i ∈ B t' := ⟨t, hit⟩
              have hch : hex.choose = t := by
                by_contra hne
                exact Finset.disjoint_left.mp (hBdisj hex.choose t hne) hex.choose_spec hit
              simp only [collapse, hxi, Bool.false_eq_true, ↓reduceIte, hex, ↓reduceDIte, hch]
              exact hall t (Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, ⟨i, Finset.mem_inter.mpr ⟨hi, hit⟩⟩⟩)
        by_cases h2 : ∀ t ∈ proj T, u t = true
        · have h1 := hiff.mpr h2; split_ifs; rfl
        · have h1 : ¬∀ i ∈ T, collapse u i = true := fun h' ↦ h2 (hiff.mp h')
          split_ifs; rfl
      · simp only [hA, ↓reduceIte, monomial_apply]
        have hnot : ¬∀ i ∈ T, collapse u i = true := by
          intro hall
          apply hA
          intro i hi
          cases hxi : x i
          · right
            by_contra hno
            have hcol := hall i hi
            exact absurd hcol (by simp [collapse, hxi, hno])
          · left; rfl
        simp only [hnot, ↓reduceIte]
    let c : Finset (Fin k) → ℝ := fun U ↦
      ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) ↦ alive T ∧ proj T = U), monomialCoeff f T
    have hc : ∀ u : BitString k, bitVal ℝ (h u) = ∑ U : Finset (Fin k), c U * monomial ℝ U u := by
      intro u
      change bitVal ℝ (f (collapse u)) = _
      rw [bitVal_eq_sum_monomialCoeff]
      have hfilt : ∑ T : Finset (Fin n), monomialCoeff f T * monomial ℝ T (collapse u) =
          ∑ T ∈ Finset.univ.filter alive, monomialCoeff f T * monomial ℝ (proj T) u := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ alive]
        have h1 : ∑ T ∈ Finset.univ.filter alive, monomialCoeff f T * monomial ℝ T (collapse u) =
            ∑ T ∈ Finset.univ.filter alive, monomialCoeff f T * monomial ℝ (proj T) u :=
          Finset.sum_congr rfl fun T hT ↦ by
            have hTa := (Finset.mem_filter.mp hT).2
            rw [hmon T u]; simp only [hTa, ↓reduceIte]
        have h2 : ∑ T ∈ Finset.univ.filter (fun T ↦ ¬alive T),
            monomialCoeff f T * monomial ℝ T (collapse u) = 0 :=
          Finset.sum_eq_zero fun T hT ↦ by
            have hTa := (Finset.mem_filter.mp hT).2
            rw [hmon T u]; simp only [hTa, ↓reduceIte, mul_zero]
        rw [h1, h2, add_zero]
      rw [hfilt, ← Finset.sum_fiberwise_of_maps_to (g := proj) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun U _ ↦ ?_
      simp only [c, Finset.sum_mul]
      have hset : (Finset.univ.filter alive).filter (fun T ↦ proj T = U) =
          Finset.univ.filter fun T ↦ alive T ∧ proj T = U := by
        ext T; simp
      rw [hset]
      refine Finset.sum_congr rfl fun T hT ↦ by rw [(Finset.mem_filter.mp hT).2.2]
    have hcoeff : ∀ U, monomialCoeff h U = c U := monomialCoeff_eq_of_eq_sum h c hc
    have hsub : monomialSupport h ⊆ (monomialSupport f).image proj := by
      intro U hU
      obtain ⟨hUne, hUnz⟩ := mem_monomialSupport.mp hU
      rw [hcoeff U] at hUnz
      obtain ⟨T, hTmem, hTnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hUnz
      have hTproj : proj T = U := (Finset.mem_filter.mp hTmem).2.2
      have hTne : T.Nonempty := by
        obtain ⟨t, ht⟩ := hUne
        rw [← hTproj] at ht
        obtain ⟨i, hi⟩ := (Finset.mem_filter.mp ht).2
        exact ⟨i, (Finset.mem_inter.mp hi).1⟩
      exact Finset.mem_image.mpr ⟨T, mem_monomialSupport.mpr ⟨hTne, hTnz⟩, hTproj⟩
    rw [sparsity_eq_card_monomialSupport, sparsity_eq_card_monomialSupport]
    exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- KLMY degree-reduction lemma ([KLMY21]): for every Boolean function `f`, there exists `r : ℕ`
and `hA : BooleanFunction r` with `mbs(f) ≤ 4 · s(hA)` and
`deg(hA) ≤ Nat.clog 2 (2 · spar(f))`. -/
theorem exists_lowDegree_highSensitivity_of_mbs {n : ℕ} (f : BooleanFunction n) :
    ∃ (r : ℕ) (hA : BooleanFunction r),
      monotoneBlockSensitivity f ≤ 4 * sensitivity hA ∧
      QueryComplexity.degree hA ≤ Nat.clog 2 (2 * sparsity f) := by
  classical
  obtain ⟨x, hx⟩ := exists_monotoneBlockSensitivityAt_eq f
  rw [← hx]
  set k := monotoneBlockSensitivityAt f x
  by_cases hk0 : k = 0
  · refine ⟨0, fun _ ↦ false, by omega, ?_⟩
    rw [degree_le_iff_monomialCoeff_eq_zero]
    intro S hS
    have hle : S.card ≤ 0 := (Finset.card_le_univ S).trans_eq (Fintype.card_fin 0)
    omega
  obtain ⟨h, hsens, hspar_le⟩ := exists_full_sensitivity_collapse f x
  have hspar_pos : 0 < sparsity h := by
    apply sparsity_pos_of_nonconstant
    let t0 : Fin k := ⟨0, Nat.pos_of_ne_zero hk0⟩
    exact ⟨Function.update (fun _ ↦ false) t0 true, fun _ ↦ false, by
      simpa [isSensitiveCoord_iff] using hsens t0⟩
  set d := Nat.clog 2 (2 * sparsity h)
  have hd_pow : 2 * sparsity h ≤ 2 ^ d := Nat.le_pow_clog (by norm_num) _
  have hd_le : d ≤ Nat.clog 2 (2 * sparsity f) := Nat.clog_mono_right 2 (by omega)
  let Good : Finset (Finset (Fin k)) := Finset.univ.filter fun A ↦
    ∀ S ∈ monomialSupport h, d < S.card → ¬(S ⊆ A)
  let Bad : Finset (Finset (Fin k)) := Finset.univ.filter fun A ↦
    ∃ S ∈ monomialSupport h, d < S.card ∧ S ⊆ A
  have hGB : Good.card + Bad.card = 2 ^ k := by
    have hdisj : Disjoint Good Bad := by
      rw [Finset.disjoint_left]
      intro A hG hB
      obtain ⟨S, hS, hSd, hSA⟩ := (Finset.mem_filter.mp hB).2
      exact (Finset.mem_filter.mp hG).2 S hS hSd hSA
    have hunion : Good ∪ Bad = Finset.univ := by
      ext A
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Good,
        Bad]
      by_cases hex : ∃ S ∈ monomialSupport h, d < S.card ∧ S ⊆ A
      · exact Or.inr hex
      · push Not at hex; exact Or.inl hex
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_finset,
      Fintype.card_fin]
  have hBad_bound : 4 * Bad.card ≤ 2 ^ k := by
    have hsup_card : ∀ S : Finset (Fin k),
        (Finset.univ.filter fun A : Finset (Fin k) ↦ S ⊆ A).card = 2 ^ (k - S.card) := fun S ↦ by
      have hbij : (Finset.univ.filter fun A : Finset (Fin k) ↦ S ⊆ A).card =
          (Finset.univ \ S).powerset.card := by
        refine Finset.card_bij (fun A _ ↦ A \ S) ?_ ?_ ?_
        · intro A _
          rw [Finset.mem_powerset]
          exact Finset.sdiff_subset_sdiff (Finset.subset_univ A) Subset.rfl
        · intro A₁ h₁ A₂ h₂ heq
          have h1 := (Finset.mem_filter.mp h₁).2
          have h2 := (Finset.mem_filter.mp h₂).2
          rw [← Finset.sdiff_union_of_subset h1, ← Finset.sdiff_union_of_subset h2, heq]
        · intro B hB
          have hBsub : B ⊆ Finset.univ \ S := Finset.mem_powerset.mp hB
          refine ⟨B ∪ S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_right⟩, ?_⟩
          exact Finset.union_sdiff_cancel_right (Finset.disjoint_of_subset_left hBsub
            Finset.sdiff_disjoint)
      rw [hbij, Finset.card_powerset, Finset.card_sdiff_of_subset (Finset.subset_univ S),
        Finset.card_univ, Fintype.card_fin]
    have hBad_sub : Bad ⊆ ((monomialSupport h).filter fun S ↦ d < S.card).biUnion
        (fun S ↦ Finset.univ.filter fun A : Finset (Fin k) ↦ S ⊆ A) := by
      intro A hA
      obtain ⟨S, hS, hSd, hSA⟩ := (Finset.mem_filter.mp hA).2
      exact Finset.mem_biUnion.mpr ⟨S, Finset.mem_filter.mpr ⟨hS, hSd⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSA⟩⟩
    have hmul_le : 2 ^ (d + 1) * Bad.card ≤ sparsity h * 2 ^ k := by
      calc 2 ^ (d + 1) * Bad.card
          ≤ 2 ^ (d + 1) * ∑ S ∈ (monomialSupport h).filter (fun S ↦ d < S.card),
              (Finset.univ.filter fun A : Finset (Fin k) ↦ S ⊆ A).card :=
            Nat.mul_le_mul_left _ ((Finset.card_le_card hBad_sub).trans Finset.card_biUnion_le)
        _ = ∑ S ∈ (monomialSupport h).filter (fun S ↦ d < S.card),
              2 ^ (d + 1) * 2 ^ (k - S.card) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun S _ ↦ by rw [hsup_card S]
        _ ≤ ∑ _S ∈ (monomialSupport h).filter (fun S ↦ d < S.card), 2 ^ k := by
            refine Finset.sum_le_sum fun S hS ↦ ?_
            have hSd : d + 1 ≤ S.card := (Finset.mem_filter.mp hS).2
            have hSk : S.card ≤ k := (Finset.card_le_univ S).trans_eq (Fintype.card_fin k)
            calc 2 ^ (d + 1) * 2 ^ (k - S.card)
                ≤ 2 ^ S.card * 2 ^ (k - S.card) :=
                  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hSd)
              _ = 2 ^ (S.card + (k - S.card)) := (pow_add 2 _ _).symm
              _ = 2 ^ k := by rw [Nat.add_sub_of_le hSk]
        _ = ((monomialSupport h).filter fun S ↦ d < S.card).card * 2 ^ k := by simp
        _ ≤ sparsity h * 2 ^ k := by
            rw [sparsity_eq_card_monomialSupport]
            exact Nat.mul_le_mul_right _ (Finset.card_le_card (Finset.filter_subset _ _))
    have h4sp : 4 * sparsity h ≤ 2 ^ (d + 1) := by rw [pow_succ]; omega
    have h1 : 4 * sparsity h * Bad.card ≤ sparsity h * 2 ^ k :=
      (Nat.mul_le_mul_right Bad.card h4sp).trans hmul_le
    nlinarith only [h1, hspar_pos]
  have hsum_all : 2 * ∑ A : Finset (Fin k), A.card = k * 2 ^ k := by
    have h1 : ∑ A : Finset (Fin k), A.card =
        ∑ t : Fin k, (Finset.univ.filter fun A : Finset (Fin k) ↦ t ∈ A).card := by
      calc ∑ A : Finset (Fin k), A.card
          = ∑ A : Finset (Fin k), ∑ t : Fin k, if t ∈ A then 1 else 0 := by
              refine Finset.sum_congr rfl fun A _ ↦ by simp
        _ = ∑ t : Fin k, ∑ A : Finset (Fin k), if t ∈ A then 1 else 0 := Finset.sum_comm
        _ = ∑ t : Fin k, (Finset.univ.filter fun A : Finset (Fin k) ↦ t ∈ A).card := by
              refine Finset.sum_congr rfl fun t _ ↦ by simp
    have h2 : ∀ t : Fin k,
        (Finset.univ.filter fun A : Finset (Fin k) ↦ t ∈ A).card = 2 ^ (k - 1) := fun t ↦ by
      have hbij : (Finset.univ.filter fun A : Finset (Fin k) ↦ t ∈ A).card =
          (Finset.univ.erase t).powerset.card := by
        refine Finset.card_bij (fun A _ ↦ A.erase t) ?_ ?_ ?_
        · intro A _; rw [Finset.mem_powerset]
          exact Finset.erase_subset_erase t (Finset.subset_univ A)
        · intro A₁ h₁ A₂ h₂ heq
          rw [← Finset.insert_erase (Finset.mem_filter.mp h₁).2,
            ← Finset.insert_erase (Finset.mem_filter.mp h₂).2, heq]
        · intro B hB
          have htB : t ∉ B := fun h ↦
            Finset.notMem_erase t Finset.univ (Finset.mem_powerset.mp hB h)
          exact ⟨insert t B, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _⟩,
            Finset.erase_insert htB⟩
      rw [hbij, Finset.card_powerset, Finset.card_erase_of_mem (Finset.mem_univ t),
        Finset.card_univ, Fintype.card_fin]
    rw [h1, Finset.sum_congr rfl fun t _ ↦ h2 t, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    have hpow : 2 * 2 ^ (k - 1) = 2 ^ k := by
      conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
    calc 2 * (k * 2 ^ (k - 1)) = k * (2 * 2 ^ (k - 1)) := by ring
      _ = k * 2 ^ k := by rw [hpow]
  have hsum_Good : k * 2 ^ k ≤ 4 * ∑ A ∈ Good, A.card := by
    have hdisj : Disjoint Good Bad := by
      rw [Finset.disjoint_left]
      intro A hG hB
      obtain ⟨S, hS, hSd, hSA⟩ := (Finset.mem_filter.mp hB).2
      exact (Finset.mem_filter.mp hG).2 S hS hSd hSA
    have hunion : Good ∪ Bad = Finset.univ := by
      ext A
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Good,
        Bad]
      by_cases hex : ∃ S ∈ monomialSupport h, d < S.card ∧ S ⊆ A
      · exact Or.inr hex
      · push Not at hex; exact Or.inl hex
    have hsplit : ∑ A ∈ Good, A.card + ∑ A ∈ Bad, A.card = ∑ A : Finset (Fin k), A.card := by
      rw [← Finset.sum_union hdisj, hunion]
    have hBad_sum : ∑ A ∈ Bad, A.card ≤ Bad.card * k := by
      calc ∑ A ∈ Bad, A.card ≤ ∑ _A ∈ Bad, k :=
            Finset.sum_le_sum fun A _ ↦ (Finset.card_le_univ A).trans_eq (Fintype.card_fin k)
        _ = Bad.card * k := by simp
    nlinarith only [hsum_all, hsplit, hBad_sum, hBad_bound]
  have hGood_ne : Good.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    rw [h0, Finset.card_empty, zero_add] at hGB
    have h2pos : 0 < 2 ^ k := Nat.two_pow_pos k
    omega
  have hex_A : ∃ A ∈ Good, k ≤ 4 * A.card := by
    by_contra hall
    push Not at hall
    have hlt : 4 * ∑ A ∈ Good, A.card < Good.card * k := by
      calc 4 * ∑ A ∈ Good, A.card = ∑ A ∈ Good, 4 * A.card := Finset.mul_sum Good _ 4
        _ < ∑ _A ∈ Good, k := Finset.sum_lt_sum_of_nonempty hGood_ne fun A hA ↦ hall A hA
        _ = Good.card * k := by simp
    have hG_le : Good.card ≤ 2 ^ k := by omega
    nlinarith only [hsum_Good, hlt, hG_le]
  obtain ⟨A, hAGood, hAcard⟩ := hex_A
  set r := A.card
  let eA : Fin r ≃o A := A.orderIsoOfFin rfl
  let embA : Fin r ↪ Fin k := ⟨fun j ↦ (eA j).1, fun _ _ heq ↦ eA.injective (Subtype.ext heq)⟩
  have hembA : ∀ j : Fin r, embA j = (eA j).1 := fun _ ↦ rfl
  let hA : BooleanFunction r := fun v ↦
    h fun t ↦ if ht : t ∈ A then v (eA.symm ⟨t, ht⟩) else false
  have hr_le_s : r ≤ sensitivity hA := by
    have hsens_A : ∀ j : Fin r, IsSensitiveCoord hA (fun _ ↦ false) j := by
      intro j
      have hupd : (fun t : Fin k ↦
          if ht : t ∈ A then Function.update (fun _ : Fin r ↦ false) j true (eA.symm ⟨t, ht⟩)
          else false) = Function.update (fun _ : Fin k ↦ false) (embA j) true := by
        funext t
        by_cases ht : t = embA j
        · subst ht
          rw [hembA j]
          have hmem : (eA j).1 ∈ A := (eA j).2
          have heq_sub : (⟨(eA j).1, hmem⟩ : A) = eA j := rfl
          simp only [hmem, ↓reduceDIte, heq_sub, OrderIso.symm_apply_apply, Function.update_self]
        · by_cases hmem : t ∈ A
          · have hne : eA.symm ⟨t, hmem⟩ ≠ j := fun heq ↦ by
              apply ht
              rw [hembA j]
              have := congrArg (fun z ↦ (eA z).1) heq
              simpa using this
            simp only [hmem, ↓reduceDIte, Function.update_of_ne hne, Function.update_of_ne ht]
          · simp only [hmem, ↓reduceDIte, Function.update_of_ne ht]
      have h0 : (fun t : Fin k ↦
          if ht : t ∈ A then (fun _ : Fin r ↦ false) (eA.symm ⟨t, ht⟩) else false) =
          fun _ ↦ false := by funext t; split_ifs <;> rfl
      rw [isSensitiveCoord_iff, Bool.not_false]
      change h (fun t ↦ if ht : t ∈ A then
          Function.update (fun _ : Fin r ↦ false) j true (eA.symm ⟨t, ht⟩) else false) ≠
        h (fun t ↦ if ht : t ∈ A then (fun _ : Fin r ↦ false) (eA.symm ⟨t, ht⟩) else false)
      rw [hupd, h0]
      simpa [isSensitiveCoord_iff] using hsens (embA j)
    have hs : r ≤ sensitivityAt hA (fun _ ↦ false) := by
      simpa using card_le_sensitivityAt (S := Finset.univ) fun j _ ↦ hsens_A j
    exact hs.trans (sensitivityAt_le_sensitivity hA _)
  have hdeg_le : QueryComplexity.degree hA ≤ d := by
    rw [degree_le_iff_monomialCoeff_eq_zero]
    have hcoeff_A : ∀ U : Finset (Fin r),
        monomialCoeff hA U = monomialCoeff h (U.map embA) := by
      apply monomialCoeff_eq_of_eq_sum hA (fun U ↦ monomialCoeff h (U.map embA))
      intro v
      change bitVal ℝ (h fun t ↦ if ht : t ∈ A then v (eA.symm ⟨t, ht⟩) else false) = _
      rw [bitVal_eq_sum_monomialCoeff]
      let mapEmb : Finset (Fin r) ↪ Finset (Fin k) :=
        ⟨fun U ↦ U.map embA, fun _ _ heq ↦ Finset.map_injective embA heq⟩
      have hmapEmb : ∀ U : Finset (Fin r), mapEmb U = U.map embA := fun _ ↦ rfl
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map mapEmb))]
      · rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun U _ ↦ ?_
        rw [hmapEmb U]
        congr 1
        rw [monomial_apply, monomial_apply]
        have hiff : (∀ t ∈ U.map embA,
            (if ht : t ∈ A then v (eA.symm ⟨t, ht⟩) else false) = true) ↔
            ∀ j ∈ U, v j = true := by
          constructor
          · intro hall j hj
            have h1 := hall (embA j) (Finset.mem_map.mpr ⟨j, hj, rfl⟩)
            rw [hembA j] at h1
            have hA' : (eA j).1 ∈ A := (eA j).2
            simpa [hA'] using h1
          · intro hall t ht
            obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp ht
            rw [hembA j]
            have hA' : (eA j).1 ∈ A := (eA j).2
            simpa [hA'] using hall j hj
        convert if_congr hiff rfl rfl
      · intro S _ hSnot
        have hex_out : ∃ t ∈ S, t ∉ A := by
          by_contra hall
          push Not at hall
          apply hSnot
          let U : Finset (Fin r) := Finset.univ.filter fun j ↦ embA j ∈ S
          refine Finset.mem_map.mpr ⟨U, Finset.mem_univ _, ?_⟩
          rw [hmapEmb U]
          ext t
          simp only [Finset.mem_map, U, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨j, hj, rfl⟩; exact hj
          · intro htS
            refine ⟨eA.symm ⟨t, hall t htS⟩, ?_, ?_⟩
            · rw [hembA]; simpa using htS
            · rw [hembA]; simp
        obtain ⟨t, htS, htA⟩ := hex_out
        have hm0 : monomial ℝ S
            (fun t ↦ if ht : t ∈ A then v (eA.symm ⟨t, ht⟩) else false) = 0 := by
          rw [monomial_apply]
          split_ifs with hall
          · have h1 := hall t htS
            simp [htA] at h1
          · rfl
        rw [hm0, mul_zero]
    intro U hUgt
    rw [hcoeff_A U]
    by_contra hnz
    have hcard_map : (U.map embA).card = U.card := Finset.card_map embA
    have hne_map : (U.map embA).Nonempty := Finset.card_pos.mp (by omega)
    have hsub_A : U.map embA ⊆ A := fun t ht ↦ by
      obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp ht
      exact (eA j).2
    exact (Finset.mem_filter.mp hAGood).2 (U.map embA)
      (mem_monomialSupport.mpr ⟨hne_map, hnz⟩) (hcard_map ▸ hUgt) hsub_A
  exact ⟨r, hA, by omega, hdeg_le.trans hd_le⟩

/-- **Unconditional KLMY Sparsity Bound** ([KLMY21], cited in `arXiv:2406.07859`):
`mbs(f) ≤ 8 · (Nat.clog 2 (2 · spar(f)))^2` for every Boolean function `f`. -/
theorem monotoneBlockSensitivity_le_eight_mul_clog_sparsity_sq {n : ℕ} (f : BooleanFunction n) :
    monotoneBlockSensitivity f ≤ 8 * (Nat.clog 2 (2 * sparsity f)) ^ 2 := by
  obtain ⟨r, hA, hmbs_le, hdeg_le⟩ := exists_lowDegree_highSensitivity_of_mbs f
  have hs_le_bs : sensitivity hA ≤ blockSensitivity hA :=
    Finset.sup_le fun y _ ↦
      (sensitivityAt_le_blockSensitivityAt hA y).trans (blockSensitivityAt_le_blockSensitivity hA y)
  have hns : blockSensitivity hA ≤ 2 * (QueryComplexity.degree hA) ^ 2 :=
    blockSensitivity_le_two_mul_degree_sq hA
  have hdeg_sq : (QueryComplexity.degree hA) ^ 2 ≤ (Nat.clog 2 (2 * sparsity f)) ^ 2 :=
    Nat.pow_le_pow_left hdeg_le 2
  omega

/-- **Corollary (Appendix D, Part 1)** (`arXiv:2406.07859`, L1598):
for every monotone Boolean function `f`, `MCC(f) ≤ 8 · (Nat.clog 2 (2 · spar(f)))^2`. -/
theorem monotoneCertificate_le_eight_mul_clog_sparsity_sq_of_isMonotoneBool {n : ℕ}
    {f : BooleanFunction n} (hf : IsMonotoneBool f) :
    monotoneCertificate f ≤ 8 * (Nat.clog 2 (2 * sparsity f)) ^ 2 := by
  have heq := monotone_measures_eq_of_isMonotoneBool_or_isSymmetric (Or.inl hf)
  have hmbs_eq : monotoneCertificate f = monotoneBlockSensitivity f := by
    have h1 := heq.2.1.trans heq.2.2
    exact_mod_cast h1.symm
  rw [hmbs_eq]
  exact monotoneBlockSensitivity_le_eight_mul_clog_sparsity_sq f

/-- Real `O((log₂ spar(f))^2)` form of the monotone sparsity corollary (`2 ≤ spar(f)`):
`MCC(f) ≤ 72 · (log₂(spar(f)))^2`. -/
theorem monotoneCertificate_le_const_mul_logb_sparsity_sq_of_isMonotoneBool {n : ℕ}
    {f : BooleanFunction n} (hf : IsMonotoneBool f) (hspar : 2 ≤ sparsity f) :
    (monotoneCertificate f : ℝ) ≤ 72 * (Real.logb 2 (sparsity f : ℝ)) ^ 2 := by
  have h1 : (monotoneCertificate f : ℝ) ≤ 8 * ((Nat.clog 2 (2 * sparsity f) : ℝ)) ^ 2 := by
    exact_mod_cast monotoneCertificate_le_eight_mul_clog_sparsity_sq_of_isMonotoneBool hf
  have hclog_le : (Nat.clog 2 (2 * sparsity f) : ℝ) ≤ 3 * Real.logb 2 (sparsity f : ℝ) := by
    have hlog_ge1 : (1 : ℝ) ≤ Real.logb 2 (sparsity f : ℝ) := by
      have : Real.logb 2 (2 : ℝ) ≤ Real.logb 2 (sparsity f : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hspar)
      simpa [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using this
    set c := Nat.clog 2 (2 * sparsity f) with hc_def
    have hc_pos : 1 ≤ c := by
      have hne : c ≠ 0 := by
        intro hc0
        have hle := Nat.le_pow_clog (by norm_num : 1 < 2) (2 * sparsity f)
        rw [← hc_def, hc0] at hle
        omega
      omega
    have hlt : 2 ^ (c - 1) < 2 * sparsity f :=
      Nat.pow_pred_clog_lt_self 2 (by omega : 1 < 2 * sparsity f)
    have hlt_r : (2 : ℝ) ^ (c - 1) < 2 * (sparsity f : ℝ) := by exact_mod_cast hlt
    have hlog_lt : ((c - 1 : ℕ) : ℝ) < Real.logb 2 (2 * (sparsity f : ℝ)) := by
      have h1 := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hlt_r
      rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at h1
    have hlog_mul : Real.logb 2 (2 * (sparsity f : ℝ)) = 1 + Real.logb 2 (sparsity f : ℝ) := by
      rw [Real.logb_mul (by norm_num) (by positivity),
        Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    have hc_cast : ((c - 1 : ℕ) : ℝ) = (c : ℝ) - 1 := by
      rw [Nat.cast_sub hc_pos, Nat.cast_one]
    linarith
  have hclog_nn : (0 : ℝ) ≤ (Nat.clog 2 (2 * sparsity f) : ℝ) := Nat.cast_nonneg _
  calc (monotoneCertificate f : ℝ)
      ≤ 8 * (Nat.clog 2 (2 * sparsity f) : ℝ) ^ 2 := h1
    _ ≤ 8 * (3 * Real.logb 2 (sparsity f : ℝ)) ^ 2 := by gcongr
    _ = 72 * (Real.logb 2 (sparsity f : ℝ)) ^ 2 := by ring

/-! ### Symmetric Prime-Degree Sparsity Bound & Corollary (Appendix D, Part 2) -/

/-- For prime `p` and `i < p`, `C(p - 1, i) ≡ (-1)^i (mod p)`. -/
private theorem choose_prime_pred_zmod {p : ℕ} (hp : p.Prime) :
    ∀ i < p, (((p - 1).choose i : ℕ) : ZMod p) = (-1 : ZMod p) ^ i := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    have hpascal : p.choose (i + 1) = (p - 1).choose i + (p - 1).choose (i + 1) := by
      conv_lhs => rw [show p = (p - 1) + 1 by have := hp.two_le; omega]
      exact Nat.choose_succ_succ (p - 1) i
    have hdvd : p ∣ p.choose (i + 1) := Nat.Prime.dvd_choose_self hp (Nat.succ_ne_zero i) hi
    have h0 : ((p.choose (i + 1) : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    rw [hpascal, Nat.cast_add, ih (by omega)] at h0
    rw [pow_succ']
    linear_combination h0

/-- For any symmetric Boolean function `g : {0, 1}^m → {0, 1}` with `g(0^m) ≠ g(e₁)` and any
prime `p`, every monomial of degree `p - 1` has nonzero coefficient, so `C(m, p - 1) ≤ spar(g)`. -/
theorem choose_prime_pred_le_sparsity_of_isSymmetric_flip0 {m : ℕ} {g : BooleanFunction m}
    {b : ℕ → Bool} (hb : ∀ u, b (weight u) = g u) (hflip : b 0 ≠ b 1)
    {p : ℕ} (hp : p.Prime) :
    m.choose (p - 1) ≤ sparsity g := by
  classical
  have hp2 : 2 ≤ p := hp.two_le
  have hmob : ∀ S : Finset (Fin m), monomialCoeff g S =
      subsetMobius (fun T : Finset (Fin m) ↦ bitVal ℝ (g fun i ↦ decide (i ∈ T))) S := by
    apply monomialCoeff_eq_of_eq_sum g
    intro u
    have h := congr_fun (eq_sum_subsetMobius_smul_monomial (R := ℝ)
      (fun y : BitString m ↦ bitVal ℝ (g y))) u
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h
  have hcoeff_ne : ∀ S : Finset (Fin m), S.card = p - 1 → monomialCoeff g S ≠ 0 := by
    intro S hScard
    rw [hmob S, subsetMobius]
    have hwt : ∀ T : Finset (Fin m), weight (fun i : Fin m ↦ decide (i ∈ T)) = T.card := fun T ↦ by
      rw [weight_eq_sum_toNat]
      calc ∑ i : Fin m, (decide (i ∈ T)).toNat
          = ∑ i : Fin m, if i ∈ T then 1 else 0 :=
            Finset.sum_congr rfl fun i _ ↦ by by_cases hi : i ∈ T <;> simp [hi]
        _ = T.card := by rw [← Finset.sum_filter]; simp
    let z : ℤ := ∑ T ∈ S.powerset, (-1 : ℤ) ^ (S.card - T.card) * (if b T.card then 1 else 0)
    have hcast : (∑ T ∈ S.powerset, (-1 : ℤ) ^ (S.card - T.card) •
        bitVal ℝ (g fun i ↦ decide (i ∈ T))) = (z : ℝ) := by
      simp only [z, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      rw [← hb, hwt T, zsmul_eq_mul]
      cases b T.card <;> simp
    rw [hcast]
    intro hz0
    have hz : z = 0 := Int.cast_eq_zero.mp hz0
    have hz_group : z = ∑ i ∈ Finset.range p,
        (-1 : ℤ) ^ (p - 1 - i) * (((p - 1).choose i : ℕ) : ℤ) * (if b i then 1 else 0) := by
      have hmaps : ∀ T ∈ S.powerset, T.card ∈ Finset.range p := fun T hT ↦ by
        rw [Finset.mem_range]
        have := Finset.card_le_card (Finset.mem_powerset.mp hT)
        omega
      dsimp only [z]
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hfilt_card : (S.powerset.filter fun T ↦ T.card = i).card = (p - 1).choose i := by
        rw [← Finset.powersetCard_eq_filter, Finset.card_powersetCard, hScard]
      calc ∑ T ∈ S.powerset.filter (fun T ↦ T.card = i),
              (-1 : ℤ) ^ (S.card - T.card) * (if b T.card then 1 else 0)
          = ∑ _T ∈ S.powerset.filter (fun T ↦ T.card = i),
              (-1 : ℤ) ^ (p - 1 - i) * (if b i then 1 else 0) :=
            Finset.sum_congr rfl fun T hT ↦ by rw [hScard, (Finset.mem_filter.mp hT).2]
        _ = (((p - 1).choose i : ℕ) : ℤ) * ((-1 : ℤ) ^ (p - 1 - i) * (if b i then 1 else 0)) := by
            rw [Finset.sum_const, hfilt_card, nsmul_eq_mul]
        _ = (-1 : ℤ) ^ (p - 1 - i) * (((p - 1).choose i : ℕ) : ℤ) * (if b i then 1 else 0) := by
            ring
    have hz_mod : (z : ZMod p) = 0 := by rw [hz]; simp
    rw [hz_group, Int.cast_sum] at hz_mod
    have hsum_mod : (∑ i ∈ Finset.range p,
        (((-1 : ℤ) ^ (p - 1 - i) * (((p - 1).choose i : ℕ) : ℤ) *
          (if b i then (1 : ℤ) else 0) : ℤ) : ZMod p)) =
        (-1 : ZMod p) ^ (p - 1) *
          (((Finset.range p).filter fun i ↦ b i = true).card : ZMod p) := by
      have hterm : ∀ i ∈ Finset.range p,
          (((-1 : ℤ) ^ (p - 1 - i) * (((p - 1).choose i : ℕ) : ℤ) *
            (if b i then (1 : ℤ) else 0) : ℤ) : ZMod p) =
          (-1 : ZMod p) ^ (p - 1) * (if b i = true then 1 else 0) := fun i hi ↦ by
        have hip : i < p := Finset.mem_range.mp hi
        push_cast
        rw [choose_prime_pred_zmod hp i hip, ← pow_add, show p - 1 - i + i = p - 1 by omega]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      congr 1
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum_mod] at hz_mod
    have hc_mod0 : (((Finset.range p).filter fun i ↦ b i = true).card : ZMod p) = 0 := by
      have hmul := congrArg (fun x : ZMod p ↦ (-1 : ZMod p) ^ (p - 1) * x) hz_mod
      rw [mul_zero, ← mul_assoc, ← pow_add] at hmul
      have heven : (-1 : ZMod p) ^ (p - 1 + (p - 1)) = 1 := by
        rw [show p - 1 + (p - 1) = 2 * (p - 1) by omega, pow_mul, neg_one_sq, one_pow]
      rw [heven, one_mul] at hmul
      exact hmul
    have hdvd : p ∣ ((Finset.range p).filter fun i ↦ b i = true).card :=
      (ZMod.natCast_eq_zero_iff _ _).mp hc_mod0
    have h0mem : 0 ∈ Finset.range p := Finset.mem_range.mpr (by omega)
    have h1mem : 1 ∈ Finset.range p := Finset.mem_range.mpr (by omega)
    have hpos : 0 < ((Finset.range p).filter fun i ↦ b i = true).card := by
      cases h0 : b 0
      · have h1 : b 1 = true := by cases hv : b 1 <;> simp_all
        exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨h1mem, h1⟩⟩
      · exact Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨h0mem, h0⟩⟩
    have hlt : ((Finset.range p).filter fun i ↦ b i = true).card < p := by
      have hsub : ((Finset.range p).filter fun i ↦ b i = true) ⊂ Finset.range p := by
        rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
        cases h0 : b 0
        · exact ⟨0, h0mem, by simp [h0]⟩
        · have h1 : b 1 = false := by cases hv : b 1 <;> simp_all
          exact ⟨1, h1mem, by simp [h1]⟩
      simpa [Finset.card_range] using Finset.card_lt_card hsub
    exact Nat.not_dvd_of_pos_of_lt hpos hlt hdvd
  have hsub : (Finset.univ : Finset (Fin m)).powersetCard (p - 1) ⊆ monomialSupport g := by
    intro S hS
    have hScard : S.card = p - 1 := (Finset.mem_powersetCard.mp hS).2
    exact mem_monomialSupport.mpr ⟨Finset.card_pos.mp (by omega), hcoeff_ne S hScard⟩
  rw [sparsity_eq_card_monomialSupport]
  calc m.choose (p - 1) = ((Finset.univ : Finset (Fin m)).powersetCard (p - 1)).card := by
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    _ ≤ (monomialSupport g).card := Finset.card_le_card hsub

/-- For any symmetric Boolean function `f` and any prime `p ≤ MCC(f) + 1`,
`C(MCC(f), p - 1) ≤ spar(f)`. -/
theorem choose_prime_pred_le_sparsity_of_isSymmetric {n : ℕ} {f : BooleanFunction n}
    (hf : f.IsSymmetric) {p : ℕ} (hp : p.Prime) (hp_le : p ≤ monotoneCertificate f + 1) :
    (monotoneCertificate f).choose (p - 1) ≤ sparsity f := by
  classical
  have hm_eq := monotoneSensitivity_eq_monotoneCertificate_of_isSymmetric hf
  set m := monotoneCertificate f
  by_cases hm0 : m = 0
  · exfalso; have := hp.two_le; omega
  obtain ⟨a, ha⟩ := hf.exists_eq_comp_weight
  let flips : Finset ℕ := (Finset.range n).filter fun k ↦ a k ≠ a (k + 1)
  have hflips_ne : flips.Nonempty := by
    by_contra hemp
    have hconst : ∀ k ≤ n, a k = a 0 := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        have hnot : k ∉ flips := fun hm ↦ hemp ⟨k, hm⟩
        have hstep : a k = a (k + 1) := by
          by_contra hne
          exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hne⟩)
        exact hstep.symm.trans (ih (by omega))
    have hfun_const : f = fun _ ↦ a 0 := funext fun x ↦ by
      rw [← ha x, hconst (weight x) (weight_le_length x)]
    have hmcc0 : m = 0 := by dsimp [m]; rw [hfun_const]; exact monotoneCertificate_const _
    exact hm0 hmcc0
  obtain ⟨k₀, hk₀_mem, hk₀_min⟩ := Finset.exists_min_image flips id hflips_ne
  dsimp only [id] at hk₀_min
  have hk₀_lt : k₀ < n := Finset.mem_range.mp (Finset.mem_filter.mp hk₀_mem).1
  have hk₀_ne : a k₀ ≠ a (k₀ + 1) := (Finset.mem_filter.mp hk₀_mem).2
  have hm_val : m = n - k₀ := by
    rw [← hm_eq]
    refine le_antisymm ?_ ?_
    · refine monotoneSensitivity_le_iff.mpr fun x ↦ ?_
      by_cases hwx : weight x < k₀
      · have h0 : monotoneSensitivityAt f x = 0 := by
          rw [monotoneSensitivityAt_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro i _ ⟨hxi, hne⟩
          rw [← ha, ← ha, weight_update_true hxi] at hne
          have hmem : weight x ∈ flips :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Ne.symm hne⟩
          have := hk₀_min (weight x) hmem
          omega
        rw [h0]; exact Nat.zero_le _
      · have hle : monotoneSensitivityAt f x ≤ (zeroCoords x).card := by
          rw [monotoneSensitivityAt_eq_card]
          exact Finset.card_le_card fun i hi ↦ mem_zeroCoords.mpr (Finset.mem_filter.mp hi).2.1
        rw [card_zeroCoords] at hle
        omega
    · obtain ⟨x₀, hx₀⟩ := weightLayer_nonempty (n := n) (k := k₀) (by omega)
      have hwx₀ : weight x₀ = k₀ := mem_weightLayer.mp hx₀
      have hsens : ∀ i ∈ zeroCoords x₀, IsMonotoneSensitiveCoord f x₀ i := fun i hi ↦ by
        have hi0 : x₀ i = false := mem_zeroCoords.mp hi
        refine ⟨hi0, ?_⟩
        rw [isSensitiveCoord_iff, hi0, Bool.not_false, ← ha, ← ha, weight_update_true hi0, hwx₀]
        exact hk₀_ne.symm
      have hcard : (zeroCoords x₀).card = n - k₀ := by rw [card_zeroCoords, hwx₀]
      rw [← hcard]
      exact (card_le_monotoneSensitivityAt hsens).trans
        (monotoneSensitivityAt_le_monotoneSensitivity f x₀)
  obtain ⟨x₀, hx₀⟩ := weightLayer_nonempty (n := n) (k := k₀) (by omega)
  have hwx₀ : weight x₀ = k₀ := mem_weightLayer.mp hx₀
  let g := restrictOnSupport f x₀
  have hwt_emb : ∀ u : BitString (n - weight x₀), weight (embedZero x₀ u) = k₀ + weight u := by
    intro u
    have hdisj : Disjoint (suppCoords x₀) ((suppCoords u).map (zeroEmb x₀)) := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp h2
      exact Bool.false_ne_true ((zeroEmb_apply_false x₀ k).symm.trans (mem_suppCoords.mp h1))
    have hunion : suppCoords (embedZero x₀ u) =
        suppCoords x₀ ∪ (suppCoords u).map (zeroEmb x₀) := by
      ext i
      simp only [mem_suppCoords, Finset.mem_union, Finset.mem_map]
      cases hxi : x₀ i
      · obtain ⟨k, rfl⟩ := exists_zeroEmb_eq hxi
        rw [embedZero_apply_zeroEmb]
        constructor
        · intro hu; exact Or.inr ⟨k, hu, rfl⟩
        · rintro (hfalse | ⟨k', hk', heq⟩)
          · exact absurd hfalse (by decide)
          · exact ((zeroEmb x₀).injective heq) ▸ hk'
      · rw [embedZero_apply_of_true x₀ u hxi]; simp
    have hcard := congrArg Finset.card hunion
    rw [card_suppCoords, Finset.card_union_of_disjoint hdisj, card_suppCoords, Finset.card_map,
      card_suppCoords] at hcard
    omega
  have hgb : ∀ u : BitString (n - weight x₀), a (k₀ + weight u) = g u := fun u ↦ by
    dsimp only [g]
    rw [restrictOnSupport_apply, ← ha, hwt_emb]
  have hlen : n - weight x₀ = m := by rw [hwx₀, hm_val]
  have hch := choose_prime_pred_le_sparsity_of_isSymmetric_flip0 (b := fun j ↦ a (k₀ + j))
    hgb (by simpa using hk₀_ne) hp
  rw [← hlen]
  exact hch.trans (sparsity_restrictOnSupport_le f x₀)

/-- Elementary binomial ratio bound: for `1 ≤ q ≤ m / 2`,
`(m.choose (m / 2) : ℝ) ≤ ((m - q : ℝ) / q) ^ (m / 2 - q) * (m.choose q : ℝ)`. -/
private theorem choose_half_le_ratio_pow_mul_choose {m q : ℕ} (hq1 : 1 ≤ q) (hqm : q ≤ m / 2) :
    (m.choose (m / 2) : ℝ) ≤ ((m - q : ℝ) / (q : ℝ)) ^ (m / 2 - q) * (m.choose q : ℝ) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  suffices h : ∀ r : ℕ, q + r ≤ m / 2 →
      (m.choose (q + r) : ℝ) ≤ ((m - q : ℝ) / (q : ℝ)) ^ r * (m.choose q : ℝ) by
    have := h (m / 2 - q) (by omega)
    rwa [Nat.add_sub_of_le hqm] at this
  intro r
  induction r with
  | zero => intro _; simp
  | succ r ih =>
    intro hr
    have hstep_nat : (q + r + 1) * m.choose (q + r + 1) = (m - (q + r)) * m.choose (q + r) := by
      have h := Nat.add_one_mul_choose_eq m (q + r)
      have h2 := Nat.choose_succ_right_eq m (q + r)
      linarith
    have hstep : (m.choose (q + r + 1) : ℝ) ≤
        ((m - q : ℝ) / (q : ℝ)) * (m.choose (q + r) : ℝ) := by
      have hcast : ((q + r + 1 : ℕ) : ℝ) * (m.choose (q + r + 1) : ℝ) =
          ((m - (q + r) : ℕ) : ℝ) * (m.choose (q + r) : ℝ) := by exact_mod_cast hstep_nat
      have hqr_pos : (0 : ℝ) < ((q + r + 1 : ℕ) : ℝ) := by positivity
      have hnum : ((m - (q + r) : ℕ) : ℝ) ≤ (m - q : ℝ) := by
        have hle : m - (q + r) ≤ m - q := by omega
        have hqm' : q ≤ m := by omega
        rw [← Nat.cast_sub hqm']
        exact_mod_cast hle
      have hden : (q : ℝ) ≤ ((q + r + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : q ≤ q + r + 1)
      have hmq_nn : (0 : ℝ) ≤ (m - q : ℝ) := by
        have : q ≤ m := by omega
        linarith [show (q : ℝ) ≤ (m : ℝ) by exact_mod_cast this]
      have hrat : ((m - (q + r) : ℕ) : ℝ) / ((q + r + 1 : ℕ) : ℝ) ≤ (m - q : ℝ) / (q : ℝ) :=
        div_le_div₀ hmq_nn hnum hqpos hden
      have hch_eq : (m.choose (q + r + 1) : ℝ) =
          (((m - (q + r) : ℕ) : ℝ) / ((q + r + 1 : ℕ) : ℝ)) * (m.choose (q + r) : ℝ) := by
        field_simp [hqr_pos.ne']
        linarith
      rw [hch_eq]
      exact mul_le_mul_of_nonneg_right hrat (Nat.cast_nonneg _)
    have hratio_nn : (0 : ℝ) ≤ (m - q : ℝ) / (q : ℝ) := by
      have : (q : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : q ≤ m)
      exact div_nonneg (by linarith) hqpos.le
    calc (m.choose (q + (r + 1)) : ℝ)
        = (m.choose (q + r + 1) : ℝ) := by ring_nf
      _ ≤ ((m - q : ℝ) / (q : ℝ)) * (m.choose (q + r) : ℝ) := hstep
      _ ≤ ((m - q : ℝ) / (q : ℝ)) *
            (((m - q : ℝ) / (q : ℝ)) ^ r * (m.choose q : ℝ)) :=
          mul_le_mul_of_nonneg_left (ih (by omega)) hratio_nn
      _ = ((m - q : ℝ) / (q : ℝ)) ^ (r + 1) * (m.choose q : ℝ) := by rw [pow_succ']; ring

/-- **Corollary (Appendix D, Part 2)** (`arXiv:2406.07859`, L1598):
for symmetric Boolean functions, `MCC(f) ≤ (1 + o(1)) log₂(spar(f))` as `MCC(f) → ∞`. -/
theorem exists_monotoneCertificate_le_one_add_mul_logb_sparsity_of_isSymmetric
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ {n : ℕ} (f : BooleanFunction n), f.IsSymmetric → M ≤ monotoneCertificate f →
      (monotoneCertificate f : ℝ) ≤ (1 + ε) * Real.logb 2 (sparsity f : ℝ) := by
  set c : ℝ := ε / (1 + ε)
  have hc_pos : 0 < c := div_pos hε (by linarith)
  have hc_lt1 : c < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  set δ : ℝ := min (1 / 8) (c * Real.log 2 / 24)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le8 : δ ≤ 1 / 8 := min_le_left _ _
  have hδ_sq : 8 * δ ^ 2 / Real.log 2 ≤ c / 3 := by
    have hδ_le1 : δ ≤ 1 := hδ_le8.trans (by norm_num)
    have hδ_c : δ ≤ c * Real.log 2 / 24 := min_le_right _ _
    have h1 : 8 * δ ^ 2 ≤ 8 * δ := by nlinarith only [hδ_pos, hδ_le1]
    have h2 : 8 * δ ≤ c * Real.log 2 / 3 := by linarith
    rw [div_le_iff₀ hlog2_pos]
    linarith
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp (Nat.eventually_exists_prime_mem_Ioc_sub hδ_pos)
  set K : ℝ := 6 / (c * Real.log 2)
  have hK_pos : 0 < K := by positivity
  obtain ⟨M, hM⟩ := exists_nat_gt (max (max (2 * X₀ + 8) (8 / δ + 8))
    (6 * (Real.log K + 1) / (c * Real.log 2) + 8))
  refine ⟨M, fun {n} f hf hm_ge ↦ ?_⟩
  set m := monotoneCertificate f
  have hm_real : max (max (2 * X₀ + 8) (8 / δ + 8))
      (6 * (Real.log K + 1) / (c * Real.log 2) + 8) < (m : ℝ) :=
    lt_of_lt_of_le hM (by exact_mod_cast hm_ge)
  have hm_gt1 : 2 * X₀ + 8 < (m : ℝ) :=
    lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hm_real
  have hm_gt2 : 8 / δ + 8 < (m : ℝ) :=
    lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hm_real
  have hm_gt3 : 6 * (Real.log K + 1) / (c * Real.log 2) + 8 < (m : ℝ) :=
    lt_of_le_of_lt (le_max_right _ _) hm_real
  have hhalf_ge : X₀ ≤ ((m / 2 : ℕ) : ℝ) := by
    have h2 : (m : ℝ) - 1 ≤ 2 * ((m / 2 : ℕ) : ℝ) := by
      have : m ≤ 2 * (m / 2) + 1 := by omega
      have : (m : ℝ) ≤ 2 * ((m / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
      linarith
    linarith
  obtain ⟨p, hp_prime, hp_low, hp_high⟩ := hX₀ ((m / 2 : ℕ) : ℝ) hhalf_ge
  have hp_le_half : p ≤ m / 2 := by exact_mod_cast hp_high
  have hp_le_succ : p ≤ m + 1 := by omega
  have hspar_ge : m.choose (p - 1) ≤ sparsity f :=
    choose_prime_pred_le_sparsity_of_isSymmetric hf hp_prime hp_le_succ
  set q := p - 1
  have hq1 : 1 ≤ q := by have := hp_prime.two_le; omega
  have hq_le : q ≤ m / 2 := by omega
  have hpow_le : (2 : ℝ) ^ m ≤ ((m + 1 : ℕ) : ℝ) * (m.choose (m / 2) : ℝ) := by
    have hsum : 2 ^ m ≤ (m + 1) * m.choose (m / 2) := by
      rw [← Nat.sum_range_choose m]
      calc ∑ k ∈ Finset.range (m + 1), m.choose k
          ≤ ∑ _k ∈ Finset.range (m + 1), m.choose (m / 2) :=
            Finset.sum_le_sum fun k _ ↦ Nat.choose_le_middle k m
        _ = (m + 1) * m.choose (m / 2) := by simp
    exact_mod_cast hsum
  have hratio := choose_half_le_ratio_pow_mul_choose hq1 hq_le
  have hq_cast : (q : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub (by have := hp_prime.two_le; omega), Nat.cast_one]
  have hhalf_lo : (m : ℝ) / 2 - 1 ≤ ((m / 2 : ℕ) : ℝ) := by
    have : m ≤ 2 * (m / 2) + 1 := by omega
    have : (m : ℝ) ≤ 2 * ((m / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
    linarith
  have hhalf_hi : ((m / 2 : ℕ) : ℝ) ≤ (m : ℝ) / 2 := by
    have : 2 * (m / 2) ≤ m := by omega
    have : 2 * ((m / 2 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast this
    linarith
  have h1_le_δm : 4 ≤ δ * (m : ℝ) := by
    have h1 : 8 / δ < (m : ℝ) := by linarith
    have h2 := (div_lt_iff₀ hδ_pos).mp h1
    linarith
  have hq_lo : (1 - 2 * δ) * ((m : ℝ) / 2) ≤ (q : ℝ) := by
    nlinarith only [hp_low, hq_cast, hhalf_lo, hδ_pos, hδ_le8, h1_le_δm]
  have hdiff_hi : ((m / 2 - q : ℕ) : ℝ) ≤ δ * (m : ℝ) := by
    rw [Nat.cast_sub hq_le]
    nlinarith only [hhalf_hi, hq_lo]
  have hbase_le : (m - q : ℝ) / (q : ℝ) ≤ 1 + 8 * δ := by
    have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    rw [div_le_iff₀ hqpos]
    have h1 : (2 + 8 * δ) * ((1 - 2 * δ) * ((m : ℝ) / 2)) ≤ (2 + 8 * δ) * (q : ℝ) :=
      mul_le_mul_of_nonneg_left hq_lo (by linarith)
    have h2 : (m : ℝ) ≤ (2 + 8 * δ) * ((1 - 2 * δ) * ((m : ℝ) / 2)) := by
      have hpoly : (2 + 8 * δ) * ((1 - 2 * δ) * ((m : ℝ) / 2)) - (m : ℝ) =
          (2 * δ * (1 - 4 * δ)) * (m : ℝ) := by ring
      have hpos : 0 ≤ 2 * δ * (1 - 4 * δ) := by nlinarith only [hδ_pos, hδ_le8]
      nlinarith only [hpoly, hpos, hm_nn]
    linarith
  have hpow_exp : ((m - q : ℝ) / (q : ℝ)) ^ (m / 2 - q) ≤ Real.exp (8 * δ ^ 2 * (m : ℝ)) := by
    have hbase_nn : (0 : ℝ) ≤ (m - q : ℝ) / (q : ℝ) := by
      have hqm' : (q : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : q ≤ m)
      exact div_nonneg (by linarith) (Nat.cast_nonneg _)
    calc ((m - q : ℝ) / (q : ℝ)) ^ (m / 2 - q)
        ≤ (1 + 8 * δ) ^ (m / 2 - q) := pow_le_pow_left₀ hbase_nn hbase_le _
      _ ≤ (Real.exp (8 * δ)) ^ (m / 2 - q) :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (8 * δ)]) _
      _ = Real.exp (((m / 2 - q : ℕ) : ℝ) * (8 * δ)) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (8 * δ ^ 2 * (m : ℝ)) := by
          apply Real.exp_le_exp.mpr
          nlinarith only [hdiff_hi, hδ_pos]
  have hch_pos : (0 : ℝ) < (m.choose q : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hspar_pos : (0 : ℝ) < (sparsity f : ℝ) :=
    hch_pos.trans_le (by exact_mod_cast hspar_ge)
  have hmain_exp : (2 : ℝ) ^ m ≤
      ((m + 1 : ℕ) : ℝ) * Real.exp (8 * δ ^ 2 * (m : ℝ)) * (sparsity f : ℝ) := by
    have hspar_r : (m.choose q : ℝ) ≤ (sparsity f : ℝ) := by exact_mod_cast hspar_ge
    calc (2 : ℝ) ^ m ≤ ((m + 1 : ℕ) : ℝ) * (m.choose (m / 2) : ℝ) := hpow_le
      _ ≤ ((m + 1 : ℕ) : ℝ) *
            (((m - q : ℝ) / (q : ℝ)) ^ (m / 2 - q) * (m.choose q : ℝ)) :=
          mul_le_mul_of_nonneg_left hratio (Nat.cast_nonneg _)
      _ ≤ ((m + 1 : ℕ) : ℝ) *
            (Real.exp (8 * δ ^ 2 * (m : ℝ)) * (sparsity f : ℝ)) := by gcongr
      _ = ((m + 1 : ℕ) : ℝ) * Real.exp (8 * δ ^ 2 * (m : ℝ)) * (sparsity f : ℝ) := by ring
  have hlog_ineq : (m : ℝ) * Real.log 2 ≤
      Real.log ((m + 1 : ℕ) : ℝ) + 8 * δ ^ 2 * (m : ℝ) + Real.log (sparsity f : ℝ) := by
    have h1 := Real.log_le_log (by positivity) hmain_exp
    rw [Real.log_pow, Real.log_mul (by positivity) hspar_pos.ne',
      Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h1
    exact h1
  have hlog_m1 : Real.log ((m + 1 : ℕ) : ℝ) ≤ (c / 3) * ((m : ℝ) * Real.log 2) := by
    have hpos_m1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hstep := Real.log_le_sub_one_of_pos (div_pos hpos_m1 hK_pos)
    rw [Real.log_div hpos_m1.ne' hK_pos.ne'] at hstep
    have hcast_m1 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; rfl
    have hlog_bd : Real.log ((m + 1 : ℕ) : ℝ) ≤ ((m : ℝ) + 1) / K + Real.log K := by
      rw [hcast_m1] at hstep ⊢; linarith
    have hdiv_eq : ((m : ℝ) + 1) / K = (c / 6) * ((m : ℝ) * Real.log 2) +
        (c / 6) * Real.log 2 := by
      dsimp only [K]; field_simp [hc_pos.ne', hlog2_pos.ne']
    have hterm2 : Real.log K + (c / 6) * Real.log 2 ≤ (c / 6) * ((m : ℝ) * Real.log 2) := by
      have h1 : 6 * (Real.log K + 1) / (c * Real.log 2) < (m : ℝ) := by linarith
      have h2 := (div_lt_iff₀ (mul_pos hc_pos hlog2_pos)).mp h1
      have hlog2_le : Real.log 2 ≤ 1 := by
        linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
      have h3 : (c / 6) * Real.log 2 ≤ 1 := by nlinarith only [hc_pos, hc_lt1, hlog2_pos, hlog2_le]
      linarith
    linarith
  have hlogb_ge : (1 - c) * (m : ℝ) ≤ Real.logb 2 (sparsity f : ℝ) := by
    rw [Real.logb, le_div_iff₀ hlog2_pos]
    have hδ_term : 8 * δ ^ 2 * (m : ℝ) ≤ (c / 3) * ((m : ℝ) * Real.log 2) := by
      have h := (div_le_iff₀ hlog2_pos).mp hδ_sq
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      nlinarith only [h, hm_nn]
    have hcm_nn : 0 ≤ c * (m : ℝ) * Real.log 2 := by positivity
    linarith [hlog_ineq, hlog_m1, hδ_term, hcm_nn]
  have h1c : (1 + ε) * (1 - c) = 1 := by
    dsimp only [c]; field_simp [show (1 + ε : ℝ) ≠ 0 by linarith]; ring
  calc (m : ℝ) = (1 + ε) * ((1 - c) * (m : ℝ)) := by rw [← mul_assoc, h1c, one_mul]
    _ ≤ (1 + ε) * Real.logb 2 (sparsity f : ℝ) :=
        mul_le_mul_of_nonneg_left hlogb_ge (by linarith)

/-- Sparsity-parameterized form of Corollary (Appendix D, Part 2):
for every `ε > 0`, there is `S₀` such that every symmetric `f` with `S₀ ≤ spar(f)` satisfies
`MCC(f) ≤ (1 + ε) · log₂(spar(f))`. -/
theorem exists_monotoneCertificate_le_one_add_mul_logb_sparsity_of_large_sparsity
    {ε : ℝ} (hε : 0 < ε) :
    ∃ S₀ : ℕ, ∀ {n : ℕ} (f : BooleanFunction n), f.IsSymmetric → S₀ ≤ sparsity f →
      (monotoneCertificate f : ℝ) ≤ (1 + ε) * Real.logb 2 (sparsity f : ℝ) := by
  obtain ⟨M, hM⟩ := exists_monotoneCertificate_le_one_add_mul_logb_sparsity_of_isSymmetric hε
  refine ⟨2 ^ M, fun {n} f hf hspar ↦ ?_⟩
  by_cases hm : M ≤ monotoneCertificate f
  · exact hM f hf hm
  · have hlog_ge : (M : ℝ) ≤ Real.logb 2 (sparsity f : ℝ) := by
      have h1 : Real.logb 2 ((2 : ℝ) ^ M) ≤ Real.logb 2 (sparsity f : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast hspar)
      rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at h1
    have hm_le : (monotoneCertificate f : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast (by omega : monotoneCertificate f ≤ M)
    have hlog_nn : 0 ≤ Real.logb 2 (sparsity f : ℝ) := (Nat.cast_nonneg M).trans hlog_ge
    nlinarith only [hm_le, hlog_ge, hlog_nn, hε]

end Papers.arxiv_2406_07859
