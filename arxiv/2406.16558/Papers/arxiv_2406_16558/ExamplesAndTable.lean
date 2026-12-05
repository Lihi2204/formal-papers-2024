module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Cullinan, "Unisingular Specht
   Modules", arXiv:2406.16558, https://arxiv.org/abs/2406.16558. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Papers.arxiv_2406_16558.Defs
public import Papers.arxiv_2406_16558.GammaShaped
public import Papers.arxiv_2406_16558.LinearAlgebra
public import Papers.arxiv_2406_16558.SmallClassifications
public import Papers.arxiv_2406_16558.TwoTwoTabloids
public import Papers.arxiv_2406_16558.TwoTwoUnisingular

import PaperLib.RepresentationTheory.Symmetric.TwoRowPermutation
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.RingTheory.Polynomial.ScaleRoots
import TauCeti.Combinatorics.Young.HookLength.Formula
import TauCeti.GroupTheory.Perm.OrbitCount.FinRotate
import TauCeti.GroupTheory.Perm.Partition
import TauCeti.RepresentationTheory.Symmetric.Specht.HookLength
import TauCeti.RepresentationTheory.Symmetric.Specht.SmallDegrees

/-!
# Sections 1 and 5: Exceptional Rectangular Specht Counterexamples and `S_{10}` Hook Dimension

This module completes the formalization of Section 1 (`Example 1(3)–(4)`) and Section 5
(`Observations and Future Work`, exceptional table rows `n = 6, 8, 10` and the `(4, 3, 2, 1)`
dimension remark) of `arXiv:2406.16558`, together with the machine-checked disproof and sharp
repair of Erratum 3 (`S^{(2,2,2)}` in `S_6`) under standard Lean axioms:

1. **`n = 6`, `S^{(2, 2, 2)}` (`dim = 5`, `Example 1(3)` and Erratum 3)**:
   * Disproof of the literal `C_{(6)}` offending-class claim: on `6`-cycles, the characteristic
     polynomial on `S^{(2, 2, 2)}` is `Φ_1(X)^2 Φ_2(X) Φ_3(X)`, which vanishes at `1` to order `2`
     (`charpoly_spechtModuleℂ_two_two_two_six_cycle`,
     `not_isOffendingClass_two_two_two_indiscrete_six`).
   * Sharp repair on the order-`6` conjugacy class `C_{(3, 2, 1)}`: the characteristic polynomial
     factors as `Φ_2(X) Φ_3(X) Φ_6(X)`, proving `(3, 2, 1)` is an offending class and `S^{(2,2,2)}`
     is not unisingular (`charpoly_spechtModuleℂ_two_two_two_three_two_one`,
     `isOffendingClass_two_two_two_partition321`, `not_isUnisingular_spechtModuleℂ_two_two_two`).
2. **`n = 8`, `S^{(4, 4)}` and `S^{(2, 2, 2, 2)}` (`dim = 14`, `Example 1(4)` and `n = 8` table)**:
   `A_8`-restriction isomorphism, characteristic polynomial `Φ_3(X) Φ_5(X) Φ_15(X)` on `C_{(5,3)}`,
   offending-class witnesses, and non-unisingularity on both `S_8` and `A_8`.
3. **`n = 10`, `S^{(2^5)}` on `C_{(5, 3, 2)}` and `dim_ℂ S^{(4, 3, 2, 1)} = 768` (`Section 5`)**:
   offending-class proof `isOffendingClass_two_five_partition532` and non-unisingularity of
   `S^{(2^5)}` on `S_{10}`, plus Frobenius/hook-length verification
   `finrank_spechtModuleℂ_four_three_two_one`.
-/

public section

namespace Papers.arxiv_2406_16558

open CategoryTheory Limits MonoidalCategory Polynomial
open scoped Pointwise

/-! ### 1. Rectangular Specht Module `S^{(2,2,2)}` in `S_6` (`Example 1(3)` and Erratum 3) -/

section SixExampleAndErratum

/-- Dimension of `S^{(2, 2, 2)} = S^{(3, 3)'}` in `S_6` (`main.tex:187`):
`dim_ℂ S^{(2, 2, 2)} = 5`. -/
theorem finrank_spechtModuleℂ_two_two_two :
    Module.finrank ℂ
      (TauCeti.spechtModuleℂ (Nat.Partition.twoRow 6 3 (by decide)).conjugate) = 5 := by
  rw [finrank_spechtModuleℂ_conjugate,
    finrank_spechtModuleℂ_twoRow_succ (n := 6) (r := 2) (by decide)]
  decide

private theorem scaleRoots_neg_one_X_pow_sub_one_of_even {m : ℕ} (hm : Even m) (hm0 : 0 < m) :
    (X ^ m - 1 : ℂ[X]).scaleRoots (-1) = X ^ m - 1 := by
  ext k
  simp only [Polynomial.coeff_scaleRoots, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
    Polynomial.coeff_one]
  have hdeg : (X ^ m - 1 : ℂ[X]).natDegree = m := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow m
    · rw [Polynomial.natDegree_one, Polynomial.natDegree_X_pow]; exact hm0
  rw [hdeg]
  by_cases hk0 : k = 0
  · subst hk0
    rw [Nat.sub_zero, hm.neg_one_pow, ite_eq_right hm0.ne, ite_eq_left rfl]; ring
  · by_cases hkm : k = m
    · subst hkm
      rw [Nat.sub_self, pow_zero, ite_eq_left rfl, ite_eq_right hk0]; ring
    · rw [ite_eq_right hkm, ite_eq_right hk0]; ring

private theorem scaleRoots_neg_one_X_sub_one :
    (X - 1 : ℂ[X]).scaleRoots (-1) = X + 1 := by
  ext k
  simp only [Polynomial.coeff_scaleRoots, Polynomial.coeff_sub, Polynomial.coeff_add,
    Polynomial.coeff_X, Polynomial.coeff_one]
  have hdeg : (X - 1 : ℂ[X]).natDegree = 1 := Polynomial.natDegree_X_sub_C 1
  rw [hdeg]
  rcases k with _ | _ | k
  · norm_num
  · norm_num
  · simp

private theorem scaleRoots_neg_one_X_cube_sub_one :
    (X ^ 3 - 1 : ℂ[X]).scaleRoots (-1) = X ^ 3 + 1 := by
  ext k
  simp only [Polynomial.coeff_scaleRoots, Polynomial.coeff_sub, Polynomial.coeff_add,
    Polynomial.coeff_X_pow, Polynomial.coeff_one]
  have hdeg : (X ^ 3 - 1 : ℂ[X]).natDegree = 3 := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow 3
    · rw [Polynomial.natDegree_one, Polynomial.natDegree_X_pow]; decide
  rw [hdeg]
  rcases k with _ | _ | _ | _ | k <;> norm_num

private theorem fullCycleType_powersetCard_three_finSix :
    (MulAction.toPerm (finRotate 6) :
      Equiv.Perm (Set.powersetCard (Fin 6) 3)).fullCycleType = {2, 6, 6, 6} := by
  let τ : Equiv.Perm (Set.powersetCard (Fin 6) 3) := MulAction.toPerm (finRotate 6)
  let t₀ : Set.powersetCard (Fin 6) 3 := ⟨{0, 2, 4}, Set.powersetCard.mem_iff.mpr (by decide)⟩
  let t₁ : Set.powersetCard (Fin 6) 3 := ⟨{1, 3, 5}, Set.powersetCard.mem_iff.mpr (by decide)⟩
  have ht01 : τ t₀ = t₁ := by
    apply Subtype.ext; ext x
    rw [MulAction.toPerm_apply, mem_smul_powersetCard_iff_inv]
    fin_cases x <;> decide
  have ht10 : τ t₁ = t₀ := by
    apply Subtype.ext; ext x
    rw [MulAction.toPerm_apply, mem_smul_powersetCard_iff_inv]
    fin_cases x <;> decide
  let isAlt : Set.powersetCard (Fin 6) 3 → Prop := fun s ↦ s = t₀ ∨ s = t₁
  have hinv_alt : ∀ s : Set.powersetCard (Fin 6) 3, isAlt (τ s) ↔ isAlt s := by
    intro s
    dsimp [isAlt]
    constructor
    · rintro (h | h)
      · right; exact τ.injective (h.trans ht10.symm)
      · left; exact τ.injective (h.trans ht01.symm)
    · rintro (rfl | rfl)
      · exact Or.inr ht01
      · exact Or.inl ht10
  rw [Equiv.Perm.fullCycleType_eq_add_subtypePerm τ isAlt hinv_alt]
  have hcard_alt : Fintype.card {s : Set.powersetCard (Fin 6) 3 // isAlt s} = 2 := by
    have hneq : t₁ ≠ t₀ := by decide
    let eAlt : Fin 2 ≃ {s : Set.powersetCard (Fin 6) 3 // isAlt s} :=
      { toFun := fun i ↦ if i = 0 then ⟨t₀, Or.inl rfl⟩ else ⟨t₁, Or.inr rfl⟩
        invFun := fun ⟨s, _⟩ ↦ if s = t₀ then 0 else 1
        left_inv := fun i ↦ by fin_cases i <;> simp [hneq]
        right_inv := fun ⟨s, hs⟩ ↦ by rcases hs with rfl | rfl <;> simp [hneq] }
    exact Fintype.card_congr eAlt.symm
  have halt_cyc : (τ.subtypePerm hinv_alt).fullCycleType = {2} := by
    let p₀ : {s : Set.powersetCard (Fin 6) 3 // isAlt s} := ⟨t₀, Or.inl rfl⟩
    have hall : ∀ q : {s // isAlt s}, (τ.subtypePerm hinv_alt).SameCycle p₀ q := by
      rintro ⟨s, rfl | rfl⟩
      · exact ⟨0, by simp [p₀]⟩
      · refine ⟨1, Subtype.ext ?_⟩
        rw [zpow_one, Equiv.Perm.subtypePerm_apply]
        exact ht01
    rw [Equiv.Perm.fullCycleType_of_forall_sameCycle (x := p₀) _ hall, hcard_alt]
  let τ' := τ.subtypePerm (p := fun s ↦ ¬ isAlt s) (fun s ↦ not_congr (hinv_alt s))
  have hcard_rest : Fintype.card {s : Set.powersetCard (Fin 6) 3 // ¬ isAlt s} = 18 := by
    have htot := Fintype.card_subtype_compl isAlt
    have hc20 : Fintype.card (Set.powersetCard (Fin 6) 3) = 20 := by
      rw [Fintype.card_eq_nat_card, Set.powersetCard.card, Nat.card_fin]; decide
    change Fintype.card {x // ¬ isAlt x} = Fintype.card (Set.powersetCard (Fin 6) 3) -
      Fintype.card {x // isAlt x} at htot
    rw [hc20, hcard_alt] at htot
    exact htot
  have hrest_cyc : τ'.fullCycleType = Multiset.replicate 3 6 := by
    trans Multiset.replicate (Fintype.card {s : Set.powersetCard (Fin 6) 3 // ¬ isAlt s} / 6) 6
    · refine fullCycleType_eq_replicate_of_forall_mem τ' (by decide) fun d hd ↦ ?_
      obtain ⟨⟨s, hs⟩, rfl⟩ := exists_minimalPeriod_eq_of_mem_fullCycleType τ' hd
      have hpow6 : (τ' ^ 6) ⟨s, hs⟩ = ⟨s, hs⟩ := by
        apply Subtype.ext
        rw [Equiv.Perm.subtypePerm_pow, Subtype.coe_mk]
        change (((MulAction.toPermHom (Equiv.Perm (Fin 6))
          (Set.powersetCard (Fin 6) 3)) (finRotate 6)) ^ 6) s = s
        rw [← map_pow, finRotate_pow_self 6, map_one, Equiv.Perm.one_apply]
      have hdvd6 : Function.minimalPeriod τ' ⟨s, hs⟩ ∣ 6 :=
        (pow_apply_eq_self_iff_minimalPeriod_dvd τ' ⟨s, hs⟩ 6).mp hpow6
      have hndvd3 : ¬ (Function.minimalPeriod τ' ⟨s, hs⟩ ∣ 3) := by
        intro hd3
        have hp3 := (pow_apply_eq_self_iff_minimalPeriod_dvd τ' ⟨s, hs⟩ 3).mpr hd3
        have hs3 : (τ ^ 3) s = s := by
          have hv := congrArg Subtype.val hp3
          rwa [Equiv.Perm.subtypePerm_pow] at hv
        have hmem3 : ∀ x : Fin 6, x ∈ s.1 ↔ (x + 3) ∈ s.1 := by
          intro x
          have hsmul : (((finRotate 6 ^ 3) • s : Set.powersetCard (Fin 6) 3) : Finset (Fin 6)) =
              s.1 := by
            have : (τ ^ 3) s = (finRotate 6 ^ 3) • s := by
              change (((MulAction.toPermHom (Equiv.Perm (Fin 6)) _) (finRotate 6)) ^ 3) s = _
              rw [← map_pow]; rfl
            exact congrArg Subtype.val (this.symm.trans hs3)
          nth_rw 1 [← hsmul]
          rw [mem_smul_powersetCard_iff_inv]
          have hinvx : ((finRotate 6 ^ 3)⁻¹ : Equiv.Perm (Fin 6)) x = x + 3 := by
            fin_cases x <;> decide
          rw [hinvx]
        have hcard3 : s.1.card = 3 := Set.powersetCard.mem_iff.mp s.2
        have huniv6 : (Finset.univ : Finset (Fin 6)) = {0, 1, 2, 3, 4, 5} := by decide
        have hsum3 : (∑ x ∈ ({0, 1, 2, 3, 4, 5} : Finset (Fin 6)),
            if x ∈ s.1 then (1 : ℕ) else 0) = 3 := by
          rw [← huniv6, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter,
            Nat.cast_id, hcard3]
        simp only [
          Finset.sum_insert (by decide : (0 : Fin 6) ∉ ({1, 2, 3, 4, 5} : Finset (Fin 6))),
          Finset.sum_insert (by decide : (1 : Fin 6) ∉ ({2, 3, 4, 5} : Finset (Fin 6))),
          Finset.sum_insert (by decide : (2 : Fin 6) ∉ ({3, 4, 5} : Finset (Fin 6))),
          Finset.sum_insert (by decide : (3 : Fin 6) ∉ ({4, 5} : Finset (Fin 6))),
          Finset.sum_insert (by decide : (4 : Fin 6) ∉ ({5} : Finset (Fin 6))),
          Finset.sum_singleton] at hsum3
        have h03 : ((3 : Fin 6) ∈ s.1) ↔ ((0 : Fin 6) ∈ s.1) := (hmem3 0).symm
        have h14 : ((4 : Fin 6) ∈ s.1) ↔ ((1 : Fin 6) ∈ s.1) := (hmem3 1).symm
        have h25 : ((5 : Fin 6) ∈ s.1) ↔ ((2 : Fin 6) ∈ s.1) := (hmem3 2).symm
        simp only [h03, h14, h25] at hsum3
        omega
      have hndvd2 : ¬ (Function.minimalPeriod τ' ⟨s, hs⟩ ∣ 2) := by
        intro hd2
        have hp2 := (pow_apply_eq_self_iff_minimalPeriod_dvd τ' ⟨s, hs⟩ 2).mpr hd2
        have hs2 : (τ ^ 2) s = s := by
          have hv := congrArg Subtype.val hp2
          rwa [Equiv.Perm.subtypePerm_pow] at hv
        have hmem2 : ∀ x : Fin 6, x ∈ s.1 ↔ (x + 4) ∈ s.1 := by
          intro x
          have hsmul : (((finRotate 6 ^ 2) • s : Set.powersetCard (Fin 6) 3) : Finset (Fin 6)) =
              s.1 := by
            have : (τ ^ 2) s = (finRotate 6 ^ 2) • s := by
              change (((MulAction.toPermHom (Equiv.Perm (Fin 6)) _) (finRotate 6)) ^ 2) s = _
              rw [← map_pow]; rfl
            exact congrArg Subtype.val (this.symm.trans hs2)
          nth_rw 1 [← hsmul]
          rw [mem_smul_powersetCard_iff_inv]
          have hinvx : ((finRotate 6 ^ 2)⁻¹ : Equiv.Perm (Fin 6)) x = x + 4 := by
            fin_cases x <;> decide
          rw [hinvx]
        have hcard3 : s.1.card = 3 := Set.powersetCard.mem_iff.mp s.2
        by_cases h0 : (0 : Fin 6) ∈ s.1
        · have h4 : (4 : Fin 6) ∈ s.1 := (hmem2 0).mp h0
          have h2 : (2 : Fin 6) ∈ s.1 := (hmem2 4).mp h4
          have hsub : ({0, 2, 4} : Finset (Fin 6)) ⊆ s.1 := by
            intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl | rfl <;> assumption
          have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard3]; decide)
          exact hs (Or.inl (Subtype.ext heq.symm))
        · have h4 : (4 : Fin 6) ∉ s.1 := fun h4 ↦ h0 ((hmem2 0).mpr h4)
          have h2 : (2 : Fin 6) ∉ s.1 := fun h2 ↦ h4 ((hmem2 4).mpr h2)
          have hsub : s.1 ⊆ ({1, 3, 5} : Finset (Fin 6)) := by
            intro y hy
            fin_cases y
            · exact absurd hy h0
            · decide
            · exact absurd hy h2
            · decide
            · exact absurd hy h4
            · decide
          have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard3]; decide)
          exact hs (Or.inr (Subtype.ext heq))
      have hpos : 0 < Function.minimalPeriod τ' ⟨s, hs⟩ :=
        Nat.pos_of_dvd_of_pos hdvd6 (by decide)
      have hle6 : Function.minimalPeriod τ' ⟨s, hs⟩ ≤ 6 := Nat.le_of_dvd (by decide) hdvd6
      set m := Function.minimalPeriod τ' ⟨s, hs⟩
      interval_cases m <;> simp_all
    · rw [hcard_rest]
  change (τ.subtypePerm hinv_alt).fullCycleType + τ'.fullCycleType = {2, 6, 6, 6}
  rw [halt_cyc, hrest_cyc]
  rfl

/-- Erratum 3 (`main.tex:187, 830-831`, `README.md#formalization-notes` #3): on `S_6`, the
characteristic polynomial of
any `6`-cycle `σ ∈ C_{(6)}` on `S^{(2, 2, 2)}` is `Φ_1(X)^2 Φ_2(X) Φ_3(X)`, NOT `Φ_2 Φ_3 Φ_6`. -/
theorem charpoly_spechtModuleℂ_two_two_two_six_cycle {σ : Equiv.Perm (Fin 6)}
    (hσ : σ.partition.parts = {6}) :
    ((TauCeti.spechtModuleℂ (Nat.Partition.twoRow 6 3 (by decide)).conjugate).ρ σ).charpoly =
      Polynomial.cyclotomic 1 ℂ ^ 2 * Polynomial.cyclotomic 2 ℂ * Polynomial.cyclotomic 3 ℂ := by
  have hparts : σ.partition.parts = (finRotate 6).partition.parts :=
    hσ.trans (TauCeti.parts_partition_finRotate (by decide)).symm
  rw [charpoly_eq_of_parts_partition_eq _ hparts]
  have hsign : Equiv.Perm.sign (finRotate 6) = -1 := by decide
  rw [← charpoly_eq_of_nonempty_iso
      (nonempty_iso_sign_tensor_spechtModuleℂ (Nat.Partition.twoRow 6 3 (by decide))) (finRotate 6),
    charpoly_signTwist_of_neg _ hsign]
  have hstep := charpoly_permutationModuleFDRep_twoRow_step_ℂ (n := 6) (r := 2) (by decide)
    (finRotate 6)
  have hM2 : ((TauCeti.permutationModuleFDRep (R := ℂ)
      (Nat.Partition.twoRow 6 2 (by decide))).ρ (finRotate 6)).charpoly =
      (X ^ 3 - 1) * (X ^ 6 - 1) ^ 2 := by
    rw [charpoly_permutationModuleFDRep_twoRow_eq_ofMulAction (by decide) (finRotate 6),
      fullCycleType_powersetCard_two_finRotate_of_even (by decide) (by decide)]
    simp only [Nat.reduceDiv, Nat.reduceSub, Multiset.map_cons, Multiset.prod_cons,
      Multiset.map_replicate, Multiset.prod_replicate]
  have hM3 : ((TauCeti.permutationModuleFDRep (R := ℂ)
      (Nat.Partition.twoRow 6 3 (by decide))).ρ (finRotate 6)).charpoly =
      (X ^ 2 - 1) * (X ^ 6 - 1) ^ 3 := by
    rw [charpoly_permutationModuleFDRep_twoRow_eq_ofMulAction (by decide) (finRotate 6),
      fullCycleType_powersetCard_three_finSix]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.prod_cons,
      Multiset.map_singleton, Multiset.prod_singleton]
    ring
  rw [hM2, hM3] at hstep
  have hS3_mul : ((TauCeti.spechtModuleℂ (Nat.Partition.twoRow 6 3 (by decide))).ρ
      (finRotate 6)).charpoly * (X ^ 3 - 1) = (X ^ 2 - 1) * (X ^ 6 - 1) := by
    have hne6 : (X ^ 6 - 1 : ℂ[X]) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (monic_X_pow_sub_C (1 : ℂ) (by decide)).ne_zero
    apply mul_right_cancel₀ hne6
    linear_combination -hstep
  have hscale := congrArg (fun p : ℂ[X] ↦ p.scaleRoots (-1)) hS3_mul
  rw [Polynomial.mul_scaleRoots_of_noZeroDivisors, Polynomial.mul_scaleRoots_of_noZeroDivisors,
    scaleRoots_neg_one_X_cube_sub_one,
    scaleRoots_neg_one_X_pow_sub_one_of_even (by decide) (by decide),
    scaleRoots_neg_one_X_pow_sub_one_of_even (by decide) (by decide)] at hscale
  have hne_c3 : (X ^ 3 + 1 : ℂ[X]) ≠ 0 := by
    intro h0
    have he := congrArg (Polynomial.eval (1 : ℂ)) h0
    norm_num at he
  apply mul_right_cancel₀ hne_c3
  rw [hscale, Polynomial.cyclotomic_one, Polynomial.cyclotomic_two, Polynomial.cyclotomic_three]
  ring

/-- Disproof of the literal `C_{(6)}` offending-class claim (`main.tex:187, 830-831`,
`README.md#formalization-notes` #3): `6`-cycles have `1` as an eigenvalue (of multiplicity `2`) on
`S^{(2, 2, 2)}`, so
`(6)` is NOT an offending class. -/
theorem not_isOffendingClass_two_two_two_indiscrete_six :
    ¬ IsOffendingClass (Nat.Partition.twoRow 6 3 (by decide)).conjugate
      (Nat.Partition.indiscrete 6) := by
  rw [isOffendingClass_iff_forall]
  intro hall
  have hperm : permPartition (finRotate 6) = Nat.Partition.indiscrete 6 := by
    apply Nat.Partition.ext
    rw [parts_permPartition, TauCeti.parts_partition_finRotate (by decide),
      Nat.Partition.indiscrete_parts (by decide)]
  apply hall (finRotate 6) hperm
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly,
    charpoly_spechtModuleℂ_two_two_two_six_cycle (TauCeti.parts_partition_finRotate (by decide)),
    Polynomial.cyclotomic_one, Polynomial.IsRoot.def]
  norm_num

/-- The partition `(3, 2, 1) ⊢ 6`, indexing the order-`6` offending conjugacy class of
`S^{(2, 2, 2)}` in `S_6`. -/
def partition321 : (6 : ℕ).Partition where
  parts := {3, 2, 1}
  parts_pos := by intro x hx; simp at hx; omega
  parts_sum := by decide

private noncomputable def perm321 : Equiv.Perm (Fin 6) :=
  (finSumFinEquiv.trans (finCongr (by decide : 3 + 3 = 6))).permCongr
    ((finRotate 3).sumCongr
      ((finSumFinEquiv.trans (finCongr (by decide : 2 + 1 = 3))).permCongr
        ((finRotate 2).sumCongr (finRotate 1))))

private theorem parts_partition_perm321 : perm321.partition.parts = {3, 2, 1} := by
  rw [perm321, Equiv.Perm.parts_partition_permCongr, ← Equiv.Perm.fullCycleType_def,
    fullCycleType_sumCongr_perm, Equiv.Perm.fullCycleType_permCongr,
    fullCycleType_sumCongr_perm, Equiv.Perm.fullCycleType_def, Equiv.Perm.fullCycleType_def,
    Equiv.Perm.fullCycleType_def, TauCeti.parts_partition_finRotate (by decide),
    TauCeti.parts_partition_finRotate (by decide), TauCeti.parts_partition_finRotate (by decide)]
  rfl

/-- Sharp repair for `S^{(2, 2, 2)}` (`README.md#formalization-notes` #3): on the order-`6`
conjugacy class
`C_{(3, 2, 1)}`, the characteristic polynomial on `S^{(2, 2, 2)}` factors as
`Φ_2(X) Φ_3(X) Φ_6(X)`. -/
theorem charpoly_spechtModuleℂ_two_two_two_three_two_one {σ : Equiv.Perm (Fin 6)}
    (hσ : σ.partition.parts = {3, 2, 1}) :
    ((TauCeti.spechtModuleℂ (Nat.Partition.twoRow 6 3 (by decide)).conjugate).ρ σ).charpoly =
      Polynomial.cyclotomic 2 ℂ * Polynomial.cyclotomic 3 ℂ * Polynomial.cyclotomic 6 ℂ := by
  have hparts : σ.partition.parts = perm321.partition.parts :=
    hσ.trans parts_partition_perm321.symm
  rw [charpoly_eq_of_parts_partition_eq _ hparts]
  have hsign : Equiv.Perm.sign perm321 = -1 := by
    rw [sign_perm_eq_neg_one_iff_odd_evenPartCount, evenPartCount_def, parts_partition_perm321]
    decide
  rw [← charpoly_eq_of_nonempty_iso
      (nonempty_iso_sign_tensor_spechtModuleℂ (Nat.Partition.twoRow 6 3 (by decide))) perm321,
    charpoly_signTwist_of_neg _ hsign]
  let π₂₁ : Equiv.Perm (Fin 3) :=
    (finSumFinEquiv.trans (finCongr (by decide : 2 + 1 = 3))).permCongr
      ((finRotate 2).sumCongr (finRotate 1))
  have _ : Unique (Set.powersetCard (Fin 1) 0) := uniquePowersetCardZero _
  have _ : Unique (Set.powersetCard (Fin 1) 1) := uniquePowersetCardSelf 1
  have _ : Unique (Set.powersetCard (Fin 2) 0) := uniquePowersetCardZero _
  have _ : Unique (Set.powersetCard (Fin 2) 2) := uniquePowersetCardSelf 2
  have _ : Unique (Set.powersetCard (Fin 3) 0) := uniquePowersetCardZero _
  have _ : Unique (Set.powersetCard (Fin 3) 3) := uniquePowersetCardSelf 3
  have _ : IsEmpty (Set.powersetCard (Fin 1) 2) := isEmpty_powersetCard_of_gt (by decide)
  have _ : IsEmpty (Set.powersetCard (Fin 1) 3) := isEmpty_powersetCard_of_gt (by decide)
  have _ : IsEmpty (Set.powersetCard (Fin 2) 3) := isEmpty_powersetCard_of_gt (by decide)
  have hπ21_1 : (MulAction.toPerm π₂₁ : Equiv.Perm (Set.powersetCard (Fin 3) 1)).fullCycleType =
      {2, 1} := by
    rw [← powersetCardCongrEquiv_permCongr_toPerm _ 1 _, Equiv.Perm.fullCycleType_permCongr,
      fullCycleType_powersetCard_sumCongr, Fin.sum_univ_two]
    dsimp only [Fin.val_zero, Fin.val_one, Nat.sub_zero]
    rw [fullCycleType_prodCongr_of_replicate _ _ (by decide : 0 < 2) (by decide : 0 < 1)
        (minimalPeriod_toPerm_powersetCard_finRotate_prime Nat.prime_two (r := 1)
          (by decide) (by decide))
        (minimalPeriod_of_subsingleton _),
      fullCycleType_prodCongr_of_replicate _ _ (by decide : 0 < 1) (by decide : 0 < 1)
        (minimalPeriod_of_subsingleton _) (minimalPeriod_of_subsingleton _)]
    have hc1 : Fintype.card (Set.powersetCard (Fin 2) 1) *
        Fintype.card (Set.powersetCard (Fin 1) 0) = 2 := by
      rw [Fintype.card_eq_nat_card, Set.powersetCard.card, Nat.card_fin, Fintype.card_unique]
      decide
    have hc2 : Fintype.card (Set.powersetCard (Fin 2) 0) *
        Fintype.card (Set.powersetCard (Fin 1) 1) = 1 := by
      rw [Fintype.card_unique, Fintype.card_unique]
    rw [hc1, hc2]; rfl
  have hπ21_2 : (MulAction.toPerm π₂₁ : Equiv.Perm (Set.powersetCard (Fin 3) 2)).fullCycleType =
      {1, 2} := by
    rw [← powersetCardCongrEquiv_permCongr_toPerm _ 2 _, Equiv.Perm.fullCycleType_permCongr,
      fullCycleType_powersetCard_sumCongr, Fin.sum_univ_three]
    dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.sub_zero]
    have _ : IsEmpty (Set.powersetCard (Fin 2) 0 × Set.powersetCard (Fin 1) 2) := inferInstance
    rw [fullCycleType_prodCongr_of_replicate _ _ (by decide : 0 < 1) (by decide : 0 < 1)
        (minimalPeriod_of_subsingleton _) (minimalPeriod_of_subsingleton _),
      fullCycleType_prodCongr_of_replicate _ _ (by decide : 0 < 2) (by decide : 0 < 1)
        (minimalPeriod_toPerm_powersetCard_finRotate_prime Nat.prime_two (r := 1)
          (by decide) (by decide))
        (minimalPeriod_of_subsingleton _),
      Equiv.Perm.fullCycleType_of_isEmpty]
    have hc1 : Fintype.card (Set.powersetCard (Fin 2) 2) *
        Fintype.card (Set.powersetCard (Fin 1) 0) = 1 := by
      rw [Fintype.card_unique, Fintype.card_unique]
    have hc2 : Fintype.card (Set.powersetCard (Fin 2) 1) *
        Fintype.card (Set.powersetCard (Fin 1) 1) = 2 := by
      rw [Fintype.card_eq_nat_card, Set.powersetCard.card, Nat.card_fin, Fintype.card_unique]
      decide
    rw [hc1, hc2]; rfl
  have hprod_3_21 : ∀ {Y : Type} [Fintype Y] [DecidableEq Y] {τY : Equiv.Perm Y},
      τY.fullCycleType = {2, 1} →
      ∀ {X₃ : Type} [Fintype X₃] [DecidableEq X₃] {τX : Equiv.Perm X₃},
      Fintype.card X₃ = 3 → (∀ x : X₃, Function.minimalPeriod τX x = 3) →
      Equiv.Perm.fullCycleType (τX.prodCongr τY) = {6, 3} := by
    intro Y _ _ τY hY X₃ _ _ τX hcardX hminX
    let πXY : Equiv.Perm (X₃ × Y) := τX.prodCongr τY
    let pFix : X₃ × Y → Prop := fun p ↦ τY p.2 = p.2
    have hpFix : ∀ p : X₃ × Y, pFix (πXY p) ↔ pFix p := by
      rintro ⟨x, y⟩; dsimp [pFix, πXY]
      exact ⟨fun h ↦ τY.injective h, fun h ↦ congrArg τY h⟩
    change πXY.fullCycleType = {6, 3}
    rw [Equiv.Perm.fullCycleType_eq_add_subtypePerm πXY pFix hpFix]
    have hcardY : Fintype.card Y = 3 := by
      have hs := Equiv.Perm.sum_fullCycleType τY
      rw [hY] at hs; simpa using hs.symm
    have hc1 : Fintype.card {y : Y // τY y = y} = 1 := by
      rw [Equiv.Perm.card_subtype_apply_eq, ← Equiv.Perm.count_one_fullCycleType, hY]; decide
    have hc2 : Fintype.card {y : Y // ¬ τY y = y} = 2 := by
      have htot := Fintype.card_subtype_compl (fun y : Y ↦ τY y = y)
      change Fintype.card {y : Y // ¬ τY y = y} = Fintype.card Y - Fintype.card {y // τY y = y}
        at htot
      rw [hcardY, hc1] at htot; exact htot
    let hyFix : ∀ y : Y, τY (τY y) = τY y ↔ τY y = y :=
      fun y ↦ ⟨fun h ↦ τY.injective h, fun h ↦ congrArg τY h⟩
    let hyNotFix : ∀ y : Y, (fun w ↦ ¬ τY w = w) (τY y) ↔ (fun w ↦ ¬ τY w = w) y :=
      fun y ↦ not_congr (hyFix y)
    let eFix : {p : X₃ × Y // pFix p} ≃ X₃ × {y : Y // τY y = y} :=
      { toFun := fun ⟨⟨x, y⟩, hy⟩ ↦ (x, ⟨y, hy⟩)
        invFun := fun ⟨x, ⟨y, hy⟩⟩ ↦ ⟨(x, y), hy⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
    have hFix : eFix.permCongr (πXY.subtypePerm hpFix) =
        (τX.prodCongr (τY.subtypePerm hyFix) : Equiv.Perm _) :=
      Equiv.Perm.ext fun ⟨_, ⟨_, _⟩⟩ ↦ rfl
    let eMove : {p : X₃ × Y // ¬ pFix p} ≃ X₃ × {y : Y // ¬ τY y = y} :=
      { toFun := fun ⟨⟨x, y⟩, hy⟩ ↦ (x, ⟨y, hy⟩)
        invFun := fun ⟨x, ⟨y, hy⟩⟩ ↦ ⟨(x, y), hy⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
    let τYm : Equiv.Perm {y : Y // ¬ τY y = y} := τY.subtypePerm hyNotFix
    have hMove : eMove.permCongr (πXY.subtypePerm (fun p ↦ not_congr (hpFix p))) =
        (τX.prodCongr τYm : Equiv.Perm _) :=
      Equiv.Perm.ext fun ⟨_, ⟨_, _⟩⟩ ↦ rfl
    have _ : Subsingleton {y : Y // τY y = y} :=
      Fintype.card_le_one_iff_subsingleton.mp (by rw [hc1])
    have hminMove : ∀ y : {y : Y // ¬ τY y = y}, Function.minimalPeriod τYm y = 2 := by
      intro y
      have hpos : 0 < Function.minimalPeriod τYm y :=
        Function.minimalPeriod_pos_of_mem_periodicPts ⟨orderOf τYm, orderOf_pos τYm, by
          rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow,
            pow_orderOf_eq_one]
          rfl⟩
      have hle : Function.minimalPeriod τYm y ≤ 2 := by
        rw [← Equiv.Perm.ncard_setOf_sameCycle]
        exact (Set.ncard_le_ncard (Set.subset_univ _)).trans (by rw [Set.ncard_univ,
          Nat.card_eq_fintype_card, hc2])
      have hne1 : Function.minimalPeriod τYm y ≠ 1 := by
        intro h1
        have hf := (pow_apply_eq_self_iff_minimalPeriod_dvd τYm y 1).mpr (h1 ▸ dvd_rfl)
        exact y.2 (congrArg Subtype.val (by simpa using hf))
      omega
    rw [← Equiv.Perm.fullCycleType_permCongr eFix, hFix,
      ← Equiv.Perm.fullCycleType_permCongr eMove, hMove,
      fullCycleType_prodCongr_of_replicate _ _ (by decide : 0 < 3) (by decide : 0 < 1)
        hminX (minimalPeriod_of_subsingleton _),
      fullCycleType_prodCongr_of_replicate _ _ (by decide : 0 < 3) (by decide : 0 < 2)
        hminX hminMove, hcardX, hc1, hc2, add_comm]
    rfl
  have hM2 : ((TauCeti.permutationModuleFDRep (R := ℂ)
      (Nat.Partition.twoRow 6 2 (by decide))).ρ perm321).charpoly =
      (X ^ 6 - 1) * (X ^ 3 - 1) ^ 2 * (X ^ 2 - 1) * (X - 1) := by
    rw [charpoly_permutationModuleFDRep_twoRow_eq_ofMulAction (by decide) perm321,
      perm321, ← powersetCardCongrEquiv_permCongr_toPerm _ 2 _,
      Equiv.Perm.fullCycleType_permCongr, fullCycleType_powersetCard_sumCongr,
      Fin.sum_univ_three]
    dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.sub_zero]
    have h0 : Equiv.Perm.fullCycleType
        ((MulAction.toPerm (finRotate 3) : Equiv.Perm (Set.powersetCard (Fin 3) 2)).prodCongr
          (MulAction.toPerm π₂₁ : Equiv.Perm (Set.powersetCard (Fin 3) 0))) = {3} := by
      rw [fullCycleType_prodCongr_of_replicate _ _ (by decide : 0 < 3) (by decide : 0 < 1)
        (minimalPeriod_toPerm_powersetCard_finRotate_prime Nat.prime_three (r := 2)
          (by decide) (by decide))
        (minimalPeriod_of_subsingleton _)]
      have hc : Fintype.card (Set.powersetCard (Fin 3) 2) *
          Fintype.card (Set.powersetCard (Fin 3) 0) = 3 := by
        rw [Fintype.card_eq_nat_card, Set.powersetCard.card, Nat.card_fin, Fintype.card_unique]
        decide
      rw [hc]; rfl
    have hc3_1 : Fintype.card (Set.powersetCard (Fin 3) 1) = 3 := by
      rw [Fintype.card_eq_nat_card, Set.powersetCard.card, Nat.card_fin]; decide
    have h1 := hprod_3_21 hπ21_1 hc3_1
      (minimalPeriod_toPerm_powersetCard_finRotate_prime Nat.prime_three (r := 1)
        (by decide) (by decide))
    have h2 : Equiv.Perm.fullCycleType
        ((MulAction.toPerm (finRotate 3) : Equiv.Perm (Set.powersetCard (Fin 3) 0)).prodCongr
          (MulAction.toPerm π₂₁ : Equiv.Perm (Set.powersetCard (Fin 3) 2))) = {1, 2} := by
      let e0L : Set.powersetCard (Fin 3) 0 × Set.powersetCard (Fin 3) 2 ≃
          Set.powersetCard (Fin 3) 2 := Equiv.uniqueProd _ _
      have he0L : e0L.permCongr
          ((MulAction.toPerm (finRotate 3) : Equiv.Perm (Set.powersetCard (Fin 3) 0)).prodCongr
            (MulAction.toPerm π₂₁ : Equiv.Perm (Set.powersetCard (Fin 3) 2))) =
          MulAction.toPerm π₂₁ := by
        refine Equiv.Perm.ext fun t ↦ ?_
        rw [Equiv.permCongr_apply]; rfl
      rw [← Equiv.Perm.fullCycleType_permCongr e0L, he0L, hπ21_2]
    rw [h0, h1, h2]
    simp [pow_one]; ring
  have hM3 : ((TauCeti.permutationModuleFDRep (R := ℂ)
      (Nat.Partition.twoRow 6 3 (by decide))).ρ perm321).charpoly =
      (X ^ 6 - 1) ^ 2 * (X ^ 3 - 1) ^ 2 * (X - 1) ^ 2 := by
    rw [charpoly_permutationModuleFDRep_twoRow_eq_ofMulAction (by decide) perm321,
      perm321, ← powersetCardCongrEquiv_permCongr_toPerm _ 3 _,
      Equiv.Perm.fullCycleType_permCongr, fullCycleType_powersetCard_sumCongr,
      Fin.sum_univ_four]
    rw [show (3 : Fin 4).1 = 3 from rfl]
    dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.sub_zero]
    have _ : Unique (Set.powersetCard (Fin 3) 3 × Set.powersetCard (Fin 3) 0) :=
      { default := (default, default)
        uniq := fun ⟨_, _⟩ ↦ Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _) }
    have _ : Unique (Set.powersetCard (Fin 3) 0 × Set.powersetCard (Fin 3) 3) :=
      { default := (default, default)
        uniq := fun ⟨_, _⟩ ↦ Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _) }
    have h0 : Equiv.Perm.fullCycleType
        ((MulAction.toPerm (finRotate 3) : Equiv.Perm (Set.powersetCard (Fin 3) 3)).prodCongr
          (MulAction.toPerm π₂₁ : Equiv.Perm (Set.powersetCard (Fin 3) 0))) = {1} :=
      fullCycleType_of_unique _
    have hc3_2 : Fintype.card (Set.powersetCard (Fin 3) 2) = 3 := by
      rw [Fintype.card_eq_nat_card, Set.powersetCard.card, Nat.card_fin]; decide
    have hc3_1 : Fintype.card (Set.powersetCard (Fin 3) 1) = 3 := by
      rw [Fintype.card_eq_nat_card, Set.powersetCard.card, Nat.card_fin]; decide
    have h1 := hprod_3_21 hπ21_1 hc3_2
      (minimalPeriod_toPerm_powersetCard_finRotate_prime Nat.prime_three (r := 2)
        (by decide) (by decide))
    have hπ21_2' : (MulAction.toPerm π₂₁ :
        Equiv.Perm (Set.powersetCard (Fin 3) 2)).fullCycleType = {2, 1} := by
      rw [hπ21_2]; exact Multiset.cons_swap 1 2 0
    have h2 := hprod_3_21 hπ21_2' hc3_1
      (minimalPeriod_toPerm_powersetCard_finRotate_prime Nat.prime_three (r := 1)
        (by decide) (by decide))
    have h3 : Equiv.Perm.fullCycleType
        ((MulAction.toPerm (finRotate 3) : Equiv.Perm (Set.powersetCard (Fin 3) 0)).prodCongr
          (MulAction.toPerm π₂₁ : Equiv.Perm (Set.powersetCard (Fin 3) 3))) = {1} :=
      fullCycleType_of_unique _
    rw [h0, h1, h2, h3]
    simp [pow_one]; ring
  have hstep := charpoly_permutationModuleFDRep_twoRow_step_ℂ (n := 6) (r := 2) (by decide) perm321
  rw [hM2, hM3] at hstep
  have hS3_mul : ((TauCeti.spechtModuleℂ (Nat.Partition.twoRow 6 3 (by decide))).ρ
      perm321).charpoly * (X ^ 2 - 1) = (X ^ 6 - 1) * (X - 1) := by
    have hne : ((X ^ 6 - 1 : ℂ[X]) * (X ^ 3 - 1) ^ 2 * (X - 1)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (monic_X_pow_sub_C (1 : ℂ) (by decide)).ne_zero
        (pow_ne_zero 2 (monic_X_pow_sub_C (1 : ℂ) (by decide)).ne_zero))
        (Polynomial.X_sub_C_ne_zero 1)
    apply mul_right_cancel₀ hne
    linear_combination -hstep
  have hscale := congrArg (fun p : ℂ[X] ↦ p.scaleRoots (-1)) hS3_mul
  rw [Polynomial.mul_scaleRoots_of_noZeroDivisors, Polynomial.mul_scaleRoots_of_noZeroDivisors,
    scaleRoots_neg_one_X_pow_sub_one_of_even (by decide) (by decide),
    scaleRoots_neg_one_X_pow_sub_one_of_even (by decide) (by decide),
    scaleRoots_neg_one_X_sub_one] at hscale
  have hprod6 := Polynomial.prod_cyclotomic_eq_X_pow_sub_one (by decide : 0 < 6) ℂ
  have hdiv6 : Nat.divisors 6 = {1, 2, 3, 6} := by decide
  rw [hdiv6] at hprod6
  simp only [Finset.prod_insert (by decide : (1 : ℕ) ∉ ({2, 3, 6} : Finset ℕ)),
    Finset.prod_insert (by decide : (2 : ℕ) ∉ ({3, 6} : Finset ℕ)),
    Finset.prod_insert (by decide : (3 : ℕ) ∉ ({6} : Finset ℕ)),
    Finset.prod_singleton] at hprod6
  have hx2 : (X ^ 2 - 1 : ℂ[X]) = Polynomial.cyclotomic 1 ℂ * Polynomial.cyclotomic 2 ℂ := by
    rw [Polynomial.cyclotomic_one, Polynomial.cyclotomic_two]; ring
  have hxp1 : (X + 1 : ℂ[X]) = Polynomial.cyclotomic 2 ℂ := (Polynomial.cyclotomic_two ℂ).symm
  have hne_x2 : (X ^ 2 - 1 : ℂ[X]) ≠ 0 := (monic_X_pow_sub_C (1 : ℂ) (by decide)).ne_zero
  apply mul_right_cancel₀ hne_x2
  rw [hscale, ← hprod6, hx2, hxp1]
  ring

/-- Sharp repair for `S^{(2, 2, 2)}` (`README.md#formalization-notes` #3): `C_{(3, 2, 1)}` is an
offending conjugacy
class for `S^{(2, 2, 2)}` in `S_6`. -/
theorem isOffendingClass_two_two_two_partition321 :
    IsOffendingClass (Nat.Partition.twoRow 6 3 (by decide)).conjugate partition321 := by
  rw [isOffendingClass_iff_forall_parts]
  intro σ hσ
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly,
    charpoly_spechtModuleℂ_two_two_two_three_two_one hσ, Polynomial.IsRoot.def]
  have hprod6 := Polynomial.prod_cyclotomic_eq_X_pow_sub_one (by decide : 0 < 6) ℂ
  have hdiv6 : Nat.divisors 6 = {1, 2, 3, 6} := by decide
  rw [hdiv6] at hprod6
  simp only [Finset.prod_insert (by decide : (1 : ℕ) ∉ ({2, 3, 6} : Finset ℕ)),
    Finset.prod_insert (by decide : (2 : ℕ) ∉ ({3, 6} : Finset ℕ)),
    Finset.prod_insert (by decide : (3 : ℕ) ∉ ({6} : Finset ℕ)),
    Finset.prod_singleton] at hprod6
  have hgeom : (X - 1 : ℂ[X]) * ∑ j ∈ Finset.range 6, X ^ j = X ^ 6 - 1 := mul_geom_sum X 6
  have heq_geom : Polynomial.cyclotomic 2 ℂ * Polynomial.cyclotomic 3 ℂ *
      Polynomial.cyclotomic 6 ℂ = ∑ j ∈ Finset.range 6, X ^ j := by
    apply mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero (1 : ℂ))
    rw [C_1, hgeom, ← hprod6, Polynomial.cyclotomic_one]
    ring
  rw [heq_geom, ← Polynomial.coe_evalRingHom, map_sum]
  simp [Polynomial.coe_evalRingHom]

/-- Example 1(3) (`main.tex:187`, `README.md#formalization-notes` #3): `S^{(2, 2, 2)}` is not
unisingular for `S_6`. -/
theorem not_isUnisingular_spechtModuleℂ_two_two_two :
    ¬ IsUnisingular (TauCeti.spechtModuleℂ (Nat.Partition.twoRow 6 3 (by decide)).conjugate) := by
  rw [not_isUnisingular_spechtModuleℂ_iff_exists_isOffendingClass]
  exact ⟨partition321, isOffendingClass_two_two_two_partition321⟩

end SixExampleAndErratum

/-! ### 2. Rectangular Specht Modules `S^{(4,4)}` and `S^{(2,2,2,2)}` in `S_8` and `A_8` -/

section EightExample

/-- Dimension of `S^{(4, 4)}` in `S_8` (`Example 1(4)`, `main.tex:188`):
`dim_ℂ S^{(4, 4)} = 14`. -/
theorem finrank_spechtModuleℂ_four_four :
    Module.finrank ℂ (TauCeti.spechtModuleℂ (Nat.Partition.twoRow 8 4 (by decide))) = 14 := by
  rw [finrank_spechtModuleℂ_twoRow_succ (n := 8) (r := 3) (by decide)]
  decide

/-- Dimension of `S^{(2, 2, 2, 2)} = S^{(4, 4)'}` in `S_8` (`Example 1(4)`, `main.tex:188`):
`dim_ℂ S^{(2, 2, 2, 2)} = 14`. -/
theorem finrank_spechtModuleℂ_two_two_two_two :
    Module.finrank ℂ
      (TauCeti.spechtModuleℂ (Nat.Partition.twoRow 8 4 (by decide)).conjugate) = 14 := by
  rw [finrank_spechtModuleℂ_conjugate, finrank_spechtModuleℂ_four_four]

/-- Example 1(4) (`main.tex:188`): `S^{(4, 4)}|_{A_8} ≅ S^{(2, 2, 2, 2)}|_{A_8}`. -/
theorem nonempty_iso_res_alternatingGroup_four_four_two_two_two_two :
    Nonempty ((alternatingGroup (Fin 8)).resFDRep
        (TauCeti.spechtModuleℂ (Nat.Partition.twoRow 8 4 (by decide))) ≅
      (alternatingGroup (Fin 8)).resFDRep
        (TauCeti.spechtModuleℂ (Nat.Partition.twoRow 8 4 (by decide)).conjugate)) :=
  nonempty_iso_resAlternating_spechtModuleℂ_conjugate (Nat.Partition.twoRow 8 4 (by decide))

/-- The partition `(5, 3) ⊢ 8`, indexing the offending conjugacy class in `A_8 ⊆ S_8` for both
`S^{(4, 4)}` and `S^{(2, 2, 2, 2)}`. -/
def partition53 : (8 : ℕ).Partition where
  parts := {5, 3}
  parts_pos := by intro x hx; simp at hx; omega
  parts_sum := by decide

private noncomputable def perm53 : Equiv.Perm (Fin 8) :=
  (finSumFinEquiv.trans (finCongr (by decide : 5 + 3 = 8))).permCongr
    ((finRotate 5).sumCongr (finRotate 3))

private theorem parts_partition_perm53 : perm53.partition.parts = {5, 3} := by
  rw [perm53, Equiv.Perm.parts_partition_permCongr, ← Equiv.Perm.fullCycleType_def,
    fullCycleType_sumCongr_perm, Equiv.Perm.fullCycleType_def, Equiv.Perm.fullCycleType_def,
    TauCeti.parts_partition_finRotate (by decide), TauCeti.parts_partition_finRotate (by decide)]
  rfl

private theorem sign_perm_of_parts_53 {σ : Equiv.Perm (Fin 8)} (hσ : σ.partition.parts = {5, 3}) :
    Equiv.Perm.sign σ = 1 := by
  rw [sign_perm_eq_neg_one_pow_evenPartCount, evenPartCount_def, hσ]
  decide

private theorem fullCycleType_powersetCard_three_perm53 :
    (MulAction.toPerm perm53 : Equiv.Perm (Set.powersetCard (Fin 8) 3)).fullCycleType =
      Multiset.replicate 2 5 + Multiset.replicate 2 15 + {15} + {1} := by
  have hp5 : Nat.Prime 5 := by decide
  have _ : Unique (Set.powersetCard (Fin 3) 0) := uniquePowersetCardZero _
  have _ : Unique (Set.powersetCard (Fin 3) 3) := uniquePowersetCardSelf 3
  have _ : Unique (Set.powersetCard (Fin 5) 0) := uniquePowersetCardZero _
  rw [perm53, ← powersetCardCongrEquiv_permCongr_toPerm _ 3 _,
    Equiv.Perm.fullCycleType_permCongr, fullCycleType_powersetCard_sumCongr, Fin.sum_univ_four]
  rw [show (3 : Fin 4).1 = 3 from rfl]
  dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.sub_zero, Nat.sub_self]
  rw [fullCycleType_prodCongr_of_replicate _ _ (by decide : 0 < 5) (by decide : 0 < 1)
      (minimalPeriod_toPerm_powersetCard_finRotate_prime hp5 (r := 3) (by decide) (by decide))
      (minimalPeriod_of_subsingleton _),
    fullCycleType_prodCongr_of_replicate _ _ (by decide : 0 < 5) (by decide : 0 < 3)
      (minimalPeriod_toPerm_powersetCard_finRotate_prime hp5 (r := 2) (by decide) (by decide))
      (minimalPeriod_toPerm_powersetCard_finRotate_prime Nat.prime_three (r := 1)
        (by decide) (by decide)),
    fullCycleType_prodCongr_of_replicate _ _ (by decide : 0 < 5) (by decide : 0 < 3)
      (minimalPeriod_toPerm_powersetCard_finRotate_prime hp5 (r := 1) (by decide) (by decide))
      (minimalPeriod_toPerm_powersetCard_finRotate_prime Nat.prime_three (r := 2)
        (by decide) (by decide)),
    fullCycleType_prodCongr_of_replicate _ _ (by decide : 0 < 1) (by decide : 0 < 1)
      (minimalPeriod_of_subsingleton _) (minimalPeriod_of_subsingleton _)]
  have hc0 : Fintype.card (Set.powersetCard (Fin 5) 3) *
      Fintype.card (Set.powersetCard (Fin 3) 0) = 10 := by
    rw [Fintype.card_eq_nat_card, Set.powersetCard.card, Nat.card_fin, Fintype.card_unique]
    decide
  have hc1 : Fintype.card (Set.powersetCard (Fin 5) 2) *
      Fintype.card (Set.powersetCard (Fin 3) 1) = 30 := by
    rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card, Set.powersetCard.card,
      Set.powersetCard.card, Nat.card_fin, Nat.card_fin]
    decide
  have hc2 : Fintype.card (Set.powersetCard (Fin 5) 1) *
      Fintype.card (Set.powersetCard (Fin 3) 2) = 15 := by
    rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card, Set.powersetCard.card,
      Set.powersetCard.card, Nat.card_fin, Nat.card_fin]
    decide
  have hc3 : Fintype.card (Set.powersetCard (Fin 5) 0) *
      Fintype.card (Set.powersetCard (Fin 3) 3) = 1 := by
    rw [Fintype.card_unique, Fintype.card_unique]
  rw [hc0, hc1, hc2, hc3]; rfl

private theorem sum_fin_val_eq_sum_range {M : Type*} [AddCommMonoid M] (g : ℕ → M) :
    ∀ m : ℕ, (∑ j : Fin m, g j.1) = ∑ k ∈ Finset.range m, g k
  | 0 => by simp
  | m + 1 => by
    rw [Fin.sum_univ_castSucc, Finset.sum_range_succ]
    exact congrArg (· + g m) (sum_fin_val_eq_sum_range g m)

private theorem fullCycleType_powersetCard_sumCongr_range {a b r : ℕ}
    (π₁ : Equiv.Perm (Fin a)) (π₂ : Equiv.Perm (Fin b)) :
    (MulAction.toPerm (π₁.sumCongr π₂) :
      Equiv.Perm (Set.powersetCard (Fin a ⊕ Fin b) r)).fullCycleType =
      ∑ k ∈ Finset.range (r + 1),
        Equiv.Perm.fullCycleType
          ((MulAction.toPerm π₁ : Equiv.Perm (Set.powersetCard (Fin a) (r - k))).prodCongr
            (MulAction.toPerm π₂ : Equiv.Perm (Set.powersetCard (Fin b) k))) := by
  rw [fullCycleType_powersetCard_sumCongr]
  exact sum_fin_val_eq_sum_range
    (fun k ↦ Equiv.Perm.fullCycleType
      ((MulAction.toPerm π₁ : Equiv.Perm (Set.powersetCard (Fin a) (r - k))).prodCongr
        (MulAction.toPerm π₂ : Equiv.Perm (Set.powersetCard (Fin b) k))))
    (r + 1)

private theorem fullCycleType_powersetCard_four_perm53 :
    (MulAction.toPerm perm53 : Equiv.Perm (Set.powersetCard (Fin 8) 4)).fullCycleType =
      {5} + Multiset.replicate 2 15 + Multiset.replicate 2 15 + {5} := by
  have hp5 : Nat.Prime 5 := by decide
  have _ : Unique (Set.powersetCard (Fin 3) 0) := uniquePowersetCardZero _
  have _ : Unique (Set.powersetCard (Fin 3) 3) := uniquePowersetCardSelf 3
  have _ : IsEmpty (Set.powersetCard (Fin 3) 4) := isEmpty_powersetCard_of_gt (by decide)
  have _ : IsEmpty (Set.powersetCard (Fin 5) 0 × Set.powersetCard (Fin 3) 4) := inferInstance
  rw [perm53, ← powersetCardCongrEquiv_permCongr_toPerm _ 4 _,
    Equiv.Perm.fullCycleType_permCongr, fullCycleType_powersetCard_sumCongr_range]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub]
  rw [Equiv.Perm.fullCycleType_of_isEmpty
      (α := Set.powersetCard (Fin 5) 0 × Set.powersetCard (Fin 3) 4), add_zero,
    fullCycleType_prodCongr_of_replicate _ _ (by decide : 0 < 5) (by decide : 0 < 1)
      (minimalPeriod_toPerm_powersetCard_finRotate_prime hp5 (r := 4) (by decide) (by decide))
      (minimalPeriod_of_subsingleton _),
    fullCycleType_prodCongr_of_replicate _ _ (by decide : 0 < 5) (by decide : 0 < 3)
      (minimalPeriod_toPerm_powersetCard_finRotate_prime hp5 (r := 3) (by decide) (by decide))
      (minimalPeriod_toPerm_powersetCard_finRotate_prime Nat.prime_three (r := 1)
        (by decide) (by decide)),
    fullCycleType_prodCongr_of_replicate _ _ (by decide : 0 < 5) (by decide : 0 < 3)
      (minimalPeriod_toPerm_powersetCard_finRotate_prime hp5 (r := 2) (by decide) (by decide))
      (minimalPeriod_toPerm_powersetCard_finRotate_prime Nat.prime_three (r := 2)
        (by decide) (by decide)),
    fullCycleType_prodCongr_of_replicate _ _ (by decide : 0 < 5) (by decide : 0 < 1)
      (minimalPeriod_toPerm_powersetCard_finRotate_prime hp5 (r := 1) (by decide) (by decide))
      (minimalPeriod_of_subsingleton _)]
  have hc0 : Fintype.card (Set.powersetCard (Fin 5) 4) *
      Fintype.card (Set.powersetCard (Fin 3) 0) = 5 := by
    rw [Fintype.card_eq_nat_card, Set.powersetCard.card, Nat.card_fin, Fintype.card_unique]
    decide
  have hc1 : Fintype.card (Set.powersetCard (Fin 5) 3) *
      Fintype.card (Set.powersetCard (Fin 3) 1) = 30 := by
    rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card, Set.powersetCard.card,
      Set.powersetCard.card, Nat.card_fin, Nat.card_fin]
    decide
  have hc2 : Fintype.card (Set.powersetCard (Fin 5) 2) *
      Fintype.card (Set.powersetCard (Fin 3) 2) = 30 := by
    rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card, Set.powersetCard.card,
      Set.powersetCard.card, Nat.card_fin, Nat.card_fin]
    decide
  have hc3 : Fintype.card (Set.powersetCard (Fin 5) 1) *
      Fintype.card (Set.powersetCard (Fin 3) 3) = 5 := by
    rw [Fintype.card_eq_nat_card, Set.powersetCard.card, Nat.card_fin, Fintype.card_unique]
    decide
  rw [hc0, hc1, hc2, hc3]; rfl

/-- Example 1(4) (`main.tex:188`): for any `σ ∈ C_{(5, 3)} ⊆ S_8`, the characteristic polynomial
of `σ` on `S^{(4, 4)}` factors as `Φ_3(X) Φ_5(X) Φ_15(X)`. -/
theorem charpoly_spechtModuleℂ_four_four_five_three {σ : Equiv.Perm (Fin 8)}
    (hσ : σ.partition.parts = {5, 3}) :
    ((TauCeti.spechtModuleℂ (Nat.Partition.twoRow 8 4 (by decide))).ρ σ).charpoly =
      Polynomial.cyclotomic 3 ℂ * Polynomial.cyclotomic 5 ℂ * Polynomial.cyclotomic 15 ℂ := by
  have hparts : σ.partition.parts = perm53.partition.parts :=
    hσ.trans parts_partition_perm53.symm
  rw [charpoly_eq_of_parts_partition_eq _ hparts]
  have hstep := charpoly_permutationModuleFDRep_twoRow_step_ℂ (n := 8) (r := 3) (by decide) perm53
  have hM3 : ((TauCeti.permutationModuleFDRep (R := ℂ)
      (Nat.Partition.twoRow 8 3 (by decide))).ρ perm53).charpoly =
      (X ^ 15 - 1) ^ 3 * (X ^ 5 - 1) ^ 2 * (X - 1) := by
    rw [charpoly_permutationModuleFDRep_twoRow_eq_ofMulAction (by decide) perm53,
      fullCycleType_powersetCard_three_perm53]
    simp [pow_one]; ring
  have hM4 : ((TauCeti.permutationModuleFDRep (R := ℂ)
      (Nat.Partition.twoRow 8 4 (by decide))).ρ perm53).charpoly =
      (X ^ 15 - 1) ^ 4 * (X ^ 5 - 1) ^ 2 := by
    rw [charpoly_permutationModuleFDRep_twoRow_eq_ofMulAction (by decide) perm53,
      fullCycleType_powersetCard_four_perm53]
    simp; ring
  rw [hM3, hM4] at hstep
  have hS4_mul : ((TauCeti.spechtModuleℂ (Nat.Partition.twoRow 8 4 (by decide))).ρ
      perm53).charpoly * (X - 1) = X ^ 15 - 1 := by
    have hne : ((X ^ 15 - 1 : ℂ[X]) ^ 3 * (X ^ 5 - 1) ^ 2) ≠ 0 :=
      mul_ne_zero (pow_ne_zero 3 (monic_X_pow_sub_C (1 : ℂ) (by decide)).ne_zero)
        (pow_ne_zero 2 (monic_X_pow_sub_C (1 : ℂ) (by decide)).ne_zero)
    apply mul_right_cancel₀ hne
    linear_combination -hstep
  have hprod15 := Polynomial.prod_cyclotomic_eq_X_pow_sub_one (by decide : 0 < 15) ℂ
  have hdiv15 : Nat.divisors 15 = {1, 3, 5, 15} := by decide
  rw [hdiv15] at hprod15
  simp only [Finset.prod_insert (by decide : (1 : ℕ) ∉ ({3, 5, 15} : Finset ℕ)),
    Finset.prod_insert (by decide : (3 : ℕ) ∉ ({5, 15} : Finset ℕ)),
    Finset.prod_insert (by decide : (5 : ℕ) ∉ ({15} : Finset ℕ)),
    Finset.prod_singleton] at hprod15
  apply mul_right_cancel₀ (Polynomial.X_sub_C_ne_zero (1 : ℂ))
  rw [C_1, hS4_mul, ← hprod15, Polynomial.cyclotomic_one]
  ring

/-- Example 1(4) (`main.tex:188`): for any `σ ∈ C_{(5, 3)} ⊆ S_8`, the characteristic polynomial
of `σ` on `S^{(2, 2, 2, 2)}` also factors as `Φ_3(X) Φ_5(X) Φ_15(X)`. -/
theorem charpoly_spechtModuleℂ_two_two_two_two_five_three {σ : Equiv.Perm (Fin 8)}
    (hσ : σ.partition.parts = {5, 3}) :
    ((TauCeti.spechtModuleℂ (Nat.Partition.twoRow 8 4 (by decide)).conjugate).ρ σ).charpoly =
      Polynomial.cyclotomic 3 ℂ * Polynomial.cyclotomic 5 ℂ * Polynomial.cyclotomic 15 ℂ := by
  rw [charpoly_spechtModuleℂ_conjugate_of_even _ (sign_perm_of_parts_53 hσ)]
  exact charpoly_spechtModuleℂ_four_four_five_three hσ

private theorem eval_one_cyclotomic_3_5_15_ne_zero :
    (Polynomial.cyclotomic 3 ℂ * Polynomial.cyclotomic 5 ℂ *
      Polynomial.cyclotomic 15 ℂ).eval 1 ≠ 0 := by
  have hprod15 := Polynomial.prod_cyclotomic_eq_X_pow_sub_one (by decide : 0 < 15) ℂ
  have hdiv15 : Nat.divisors 15 = {1, 3, 5, 15} := by decide
  rw [hdiv15] at hprod15
  simp only [Finset.prod_insert (by decide : (1 : ℕ) ∉ ({3, 5, 15} : Finset ℕ)),
    Finset.prod_insert (by decide : (3 : ℕ) ∉ ({5, 15} : Finset ℕ)),
    Finset.prod_insert (by decide : (5 : ℕ) ∉ ({15} : Finset ℕ)),
    Finset.prod_singleton] at hprod15
  have hgeom : (X - 1 : ℂ[X]) * ∑ j ∈ Finset.range 15, X ^ j = X ^ 15 - 1 := mul_geom_sum X 15
  have heq_geom : Polynomial.cyclotomic 3 ℂ * Polynomial.cyclotomic 5 ℂ *
      Polynomial.cyclotomic 15 ℂ = ∑ j ∈ Finset.range 15, X ^ j := by
    apply mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero (1 : ℂ))
    rw [C_1, hgeom, ← hprod15, Polynomial.cyclotomic_one]
    ring
  rw [heq_geom, ← Polynomial.coe_evalRingHom, map_sum]
  simp [Polynomial.coe_evalRingHom]

/-- Section 5 table `n = 8` (`main.tex:835-836`): `C_{(5, 3)}` is an offending class for
`S^{(4, 4)}`. -/
theorem isOffendingClass_four_four_five_three :
    IsOffendingClass (Nat.Partition.twoRow 8 4 (by decide)) partition53 := by
  rw [isOffendingClass_iff_forall_parts]
  intro σ hσ
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly,
    charpoly_spechtModuleℂ_four_four_five_three hσ, Polynomial.IsRoot.def]
  exact eval_one_cyclotomic_3_5_15_ne_zero

/-- Section 5 table `n = 8` (`main.tex:837`): `C_{(5, 3)}` is an offending class for
`S^{(2, 2, 2, 2)}`. -/
theorem isOffendingClass_two_two_two_two_five_three :
    IsOffendingClass (Nat.Partition.twoRow 8 4 (by decide)).conjugate partition53 := by
  rw [isOffendingClass_iff_forall_parts]
  intro σ hσ
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly,
    charpoly_spechtModuleℂ_two_two_two_two_five_three hσ, Polynomial.IsRoot.def]
  exact eval_one_cyclotomic_3_5_15_ne_zero

/-- Example 1(4) (`main.tex:188`): `S^{(4, 4)}` is not unisingular for `S_8`. -/
theorem not_isUnisingular_spechtModuleℂ_four_four :
    ¬ IsUnisingular (TauCeti.spechtModuleℂ (Nat.Partition.twoRow 8 4 (by decide))) := by
  rw [not_isUnisingular_spechtModuleℂ_iff_exists_isOffendingClass]
  exact ⟨partition53, isOffendingClass_four_four_five_three⟩

/-- Example 1(4) (`main.tex:188`): `S^{(2, 2, 2, 2)}` is not unisingular for `S_8`. -/
theorem not_isUnisingular_spechtModuleℂ_two_two_two_two :
    ¬ IsUnisingular (TauCeti.spechtModuleℂ (Nat.Partition.twoRow 8 4 (by decide)).conjugate) := by
  rw [not_isUnisingular_spechtModuleℂ_iff_exists_isOffendingClass]
  exact ⟨partition53, isOffendingClass_two_two_two_two_five_three⟩

/-- Example 1(4) (`main.tex:188`): `S^{(4, 4)}|_{A_8}` is not unisingular. -/
theorem not_isUnisingular_res_alternatingGroup_four_four :
    ¬ IsUnisingular ((alternatingGroup (Fin 8)).resFDRep
      (TauCeti.spechtModuleℂ (Nat.Partition.twoRow 8 4 (by decide)))) := by
  rw [isUnisingular_res_alternatingGroup_iff]
  push Not
  refine ⟨perm53, sign_perm_of_parts_53 parts_partition_perm53, ?_⟩
  exact (isOffendingClass_iff_forall_parts _ _).mp
    isOffendingClass_four_four_five_three perm53 parts_partition_perm53

/-- Example 1(4) (`main.tex:188`): `S^{(2, 2, 2, 2)}|_{A_8}` is not unisingular. -/
theorem not_isUnisingular_res_alternatingGroup_two_two_two_two :
    ¬ IsUnisingular ((alternatingGroup (Fin 8)).resFDRep
      (TauCeti.spechtModuleℂ (Nat.Partition.twoRow 8 4 (by decide)).conjugate)) := by
  rw [← isUnisingular_iff_of_nonempty_iso
    nonempty_iso_res_alternatingGroup_four_four_two_two_two_two]
  exact not_isUnisingular_res_alternatingGroup_four_four

end EightExample

/-! ### 3. Section 5 `n = 10`: `S^{(2^5)}` on `C_{(5,3,2)}` and `dim S^{(4,3,2,1)} = 768` -/

section TenExampleAndHookDimension

/-- The partition `(5, 3, 2) ⊢ 10`, indexing the offending conjugacy class of `S^{(2^5)}` in
`S_{10}` (`main.tex:841`). -/
def partition532 : (10 : ℕ).Partition where
  parts := {5, 3, 2}
  parts_pos := by intro x hx; simp at hx; omega
  parts_sum := by decide

private noncomputable def perm532 : Equiv.Perm (Fin 10) :=
  (finSumFinEquiv.trans (finCongr (by decide : 8 + 2 = 10))).permCongr
    (perm53.sumCongr (finRotate 2))

private theorem parts_partition_perm532 : perm532.partition.parts = {5, 3, 2} := by
  rw [perm532, Equiv.Perm.parts_partition_permCongr, ← Equiv.Perm.fullCycleType_def,
    fullCycleType_sumCongr_perm, Equiv.Perm.fullCycleType_def, Equiv.Perm.fullCycleType_def,
    parts_partition_perm53, TauCeti.parts_partition_finRotate (by decide)]
  rfl

private theorem sumCongr_pow_apply {α β : Type*} (σ : Equiv.Perm α) (τ : Equiv.Perm β) :
    ∀ (k : ℕ) (x : α ⊕ β), ((σ.sumCongr τ) ^ k) x = ((σ ^ k).sumCongr (τ ^ k)) x
  | 0, x => by cases x <;> rfl
  | k + 1, x => by
    rw [pow_succ', Equiv.Perm.mul_apply, sumCongr_pow_apply σ τ k x]
    cases x <;> simp [pow_succ']

private theorem perm53_pow_15 : perm53 ^ 15 = 1 := by
  have h5 : (finRotate 5) ^ 15 = 1 := by
    rw [show 15 = 5 * 3 by decide, pow_mul, finRotate_pow_self 5, one_pow]
  have h3 : (finRotate 3) ^ 15 = 1 := by
    rw [show 15 = 3 * 5 by decide, pow_mul, finRotate_pow_self 3, one_pow]
  let e8 := finSumFinEquiv.trans (finCongr (by decide : 5 + 3 = 8))
  change (e8.permCongrHom ((finRotate 5).sumCongr (finRotate 3))) ^ 15 = 1
  rw [← map_pow]
  have hsum15 : ((finRotate 5).sumCongr (finRotate 3)) ^ 15 = 1 := by
    refine Equiv.Perm.ext fun x ↦ ?_
    rw [sumCongr_pow_apply, h5, h3]
    cases x <;> rfl
  rw [hsum15, map_one]

private theorem sameCycle_exists_nat {α : Type*} [Finite α] {σ : Equiv.Perm α} {x y : α}
    (h : σ.SameCycle x y) : ∃ j : ℕ, (σ ^ j) x = y := by
  rcases nonempty_fintype α with ⟨_⟩
  obtain ⟨k, rfl⟩ := h
  have hm : 0 < orderOf σ := orderOf_pos σ
  let j : ℕ := (k % (orderOf σ : ℤ)).toNat
  have hj_eq : (j : ℤ) = k % (orderOf σ : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg k (Int.natCast_ne_zero.mpr hm.ne'))
  refine ⟨j, ?_⟩
  rw [← zpow_natCast, hj_eq, zpow_mod_orderOf]

private theorem filter_even_fullCycleType_eq_zero_of_odd_pow {α : Type*}
    [Fintype α] [DecidableEq α] {m : ℕ} (hm : Odd m) (τ : Equiv.Perm α) (hpow : τ ^ m = 1) :
    (τ.fullCycleType.filter Even).card = 0 := by
  rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
  intro d hd hev
  obtain ⟨x, rfl⟩ := exists_minimalPeriod_eq_of_mem_fullCycleType τ hd
  have hdvd : Function.minimalPeriod τ x ∣ m :=
    (pow_apply_eq_self_iff_minimalPeriod_dvd τ x m).mp (by rw [hpow]; rfl)
  exact (Nat.not_even_iff_odd.mpr (hm.of_dvd_nat hdvd)) hev

private theorem filter_even_prodCongr_finTwo_of_odd_pow {α : Type*}
    [Fintype α] [DecidableEq α] {m : ℕ} (hm : Odd m) (τ : Equiv.Perm α) (hpow : τ ^ m = 1)
    (Y : Type*) [Fintype Y] [DecidableEq Y] (τY : Equiv.Perm Y) (hcardY : Fintype.card Y = 2)
    (hY_min : ∀ y : Y, Function.minimalPeriod τY y = 2) :
    ((Equiv.Perm.fullCycleType (τ.prodCongr τY)).filter Even).card = τ.fullCycleType.card := by
  let π : Equiv.Perm (α × Y) := τ.prodCongr τY
  have hpowY2 : τY ^ 2 = 1 := by
    refine Equiv.Perm.ext fun y ↦ ?_
    exact (pow_apply_eq_self_iff_minimalPeriod_dvd τY y 2).mpr (by rw [hY_min y])
  have hpowYm : ∀ y : Y, (τY ^ m) y = τY y := by
    intro y
    rcases hm with ⟨k, rfl⟩
    rw [pow_add, pow_mul, hpowY2, one_pow, pow_one, one_mul]
  have hpair : ∀ (t : ℕ) (x : α) (y : Y), (π ^ t) (x, y) = ((τ ^ t) x, (τY ^ t) y) := by
    intro t x y
    induction t with
    | zero => rfl
    | succ t ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', pow_succ']; rfl
  have hsame : ∀ p q : α × Y,
      π.SameCycle p q ↔
        (Quotient.mk (Equiv.Perm.SameCycle.setoid τ) p.1 =
          Quotient.mk (Equiv.Perm.SameCycle.setoid τ) q.1) := by
    rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
    rw [@Quotient.eq _ (Equiv.Perm.SameCycle.setoid τ)]
    constructor
    · intro hsc
      obtain ⟨j, hj⟩ := sameCycle_exists_nat hsc
      rw [hpair j x₁ y₁] at hj
      have hj1 : (τ ^ j) x₁ = x₂ := congrArg Prod.fst hj
      exact ⟨j, by dsimp; rwa [zpow_natCast]⟩
    · intro hsc
      obtain ⟨j, hj⟩ := sameCycle_exists_nat hsc
      by_cases hy : (τY ^ j) y₁ = y₂
      · exact ⟨j, by rw [zpow_natCast, hpair j x₁ y₁, hj, hy]⟩
      · refine ⟨(m + j : ℕ), ?_⟩
        rw [zpow_natCast, hpair (m + j) x₁ y₁, pow_add, Equiv.Perm.mul_apply, hj, hpow,
          Equiv.Perm.one_apply, pow_add, Equiv.Perm.mul_apply, hpowYm]
        refine Prod.ext rfl ?_
        dsimp
        have hne_self : τY ((τY ^ j) y₁) ≠ (τY ^ j) y₁ := by
          intro hfix
          have h1 := (pow_apply_eq_self_iff_minimalPeriod_dvd τY _ 1).mp (by simpa using hfix)
          rw [hY_min] at h1; omega
        have huniv2 : ({(τY ^ j) y₁, τY ((τY ^ j) y₁)} : Finset Y) = Finset.univ :=
          Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
            (by rw [Finset.card_univ, hcardY, Finset.card_pair hne_self.symm])
        have hy₂_mem : y₂ ∈ ({(τY ^ j) y₁, τY ((τY ^ j) y₁)} : Finset Y) := by
          rw [huniv2]; exact Finset.mem_univ y₂
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy₂_mem
        rcases hy₂_mem with rfl | h_eq
        · exact absurd rfl hy
        · exact h_eq.symm
  have heven_all : ∀ d ∈ π.fullCycleType, Even d := by
    intro d hd
    obtain ⟨p, rfl⟩ := exists_minimalPeriod_eq_of_mem_fullCycleType π hd
    rw [minimalPeriod_prodCongr, hY_min p.2]
    exact even_iff_two_dvd.mpr (Nat.dvd_lcm_right _ 2)
  rw [Multiset.filter_eq_self.mpr heven_all]
  classical
  have h1 := Equiv.Perm.fullCycleType_eq_map_card_filter π
    (fun p : α × Y ↦ Quotient.mk (Equiv.Perm.SameCycle.setoid τ) p.1) hsame
  have h2 := Equiv.Perm.fullCycleType_eq_map_card_filter τ
    (Quotient.mk (Equiv.Perm.SameCycle.setoid τ))
    (fun x y ↦ (@Quotient.eq _ (Equiv.Perm.SameCycle.setoid τ) x y).symm)
  rw [h1, h2, Multiset.card_map, Multiset.card_map]
  have hneY : Nonempty Y := Fintype.card_pos_iff.mp (by rw [hcardY]; decide)
  obtain ⟨y₀⟩ := hneY
  congr 2
  ext q
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨p, hp⟩ ↦ ⟨p.1, hp⟩, fun ⟨x, hx⟩ ↦ ⟨(x, y₀), hx⟩⟩

/-- Section 5 table `n = 10` (`main.tex:841`): `C_{(5, 3, 2)}` is an offending conjugacy class for
`S^{(2^5)}` in `S_{10}`. -/
theorem isOffendingClass_two_five_partition532 :
    IsOffendingClass (Nat.Partition.twoRow 10 5 (by decide)).conjugate partition532 := by
  rw [isOffendingClass_iff_forall_parts]
  intro σ hσ
  have hparts : σ.partition.parts = perm532.partition.parts :=
    hσ.trans parts_partition_perm532.symm
  rw [hasEigenvalue_iff_of_parts_partition_eq _ hparts]
  have hsign : Equiv.Perm.sign perm532 = -1 := by
    rw [sign_perm_eq_neg_one_iff_odd_evenPartCount, evenPartCount_def, parts_partition_perm532]
    decide
  rw [hasEigenvalue_one_iff_neg_one_conjugate_of_odd _ hsign, Nat.Partition.conjugate_conjugate,
    Module.End.hasEigenvalue_iff_isRoot_charpoly,
    ← Polynomial.rootMultiplicity_pos (LinearMap.charpoly_monic _).ne_zero]
  have hstep := charpoly_permutationModuleFDRep_twoRow_step_ℂ (n := 10) (r := 4) (by decide) perm532
  change ((TauCeti.permutationModuleFDRep (R := ℂ)
      (Nat.Partition.twoRow 10 5 (by decide))).ρ perm532).charpoly =
    ((TauCeti.spechtModuleℂ (Nat.Partition.twoRow 10 5 (by decide))).ρ perm532).charpoly *
      ((TauCeti.permutationModuleFDRep (R := ℂ)
        (Nat.Partition.twoRow 10 4 (by decide))).ρ perm532).charpoly at hstep
  have hmult := congrArg (Polynomial.rootMultiplicity (-1 : ℂ)) hstep
  rw [Polynomial.rootMultiplicity_mul (mul_ne_zero
    (LinearMap.charpoly_monic _).ne_zero (LinearMap.charpoly_monic _).ne_zero)] at hmult
  have _ : Unique (Set.powersetCard (Fin 2) 0) := uniquePowersetCardZero _
  have _ : Unique (Set.powersetCard (Fin 2) 2) := uniquePowersetCardSelf 2
  have _ : IsEmpty (Set.powersetCard (Fin 2) 3) := isEmpty_powersetCard_of_gt (by decide)
  have _ : IsEmpty (Set.powersetCard (Fin 2) 4) := isEmpty_powersetCard_of_gt (by decide)
  have _ : IsEmpty (Set.powersetCard (Fin 2) 5) := isEmpty_powersetCard_of_gt (by decide)
  have hc2_1 : Fintype.card (Set.powersetCard (Fin 2) 1) = 2 := by
    rw [Fintype.card_eq_nat_card, Set.powersetCard.card, Nat.card_fin]; decide
  have hpow15_r : ∀ r : ℕ,
      (MulAction.toPerm perm53 : Equiv.Perm (Set.powersetCard (Fin 8) r)) ^ 15 = 1 := fun r ↦ by
    change (((MulAction.toPermHom (Equiv.Perm (Fin 8))
      (Set.powersetCard (Fin 8) r)) perm53) ^ 15) = 1
    rw [← map_pow, perm53_pow_15, map_one]
  have hprod_0 : ∀ r : ℕ,
      (((Equiv.Perm.fullCycleType
        ((MulAction.toPerm perm53 : Equiv.Perm (Set.powersetCard (Fin 8) r)).prodCongr
          (MulAction.toPerm (finRotate 2) :
            Equiv.Perm (Set.powersetCard (Fin 2) 0)))).filter Even).card) = 0 := by
    intro r
    let eR : Set.powersetCard (Fin 8) r × Set.powersetCard (Fin 2) 0 ≃
        Set.powersetCard (Fin 8) r := Equiv.prodUnique _ _
    have heR : eR.permCongr
        ((MulAction.toPerm perm53 : Equiv.Perm (Set.powersetCard (Fin 8) r)).prodCongr
          (MulAction.toPerm (finRotate 2) : Equiv.Perm (Set.powersetCard (Fin 2) 0))) =
        MulAction.toPerm perm53 := Equiv.Perm.ext fun _ ↦ rfl
    rw [← Equiv.Perm.fullCycleType_permCongr eR, heR]
    exact filter_even_fullCycleType_eq_zero_of_odd_pow (by decide : Odd 15) _ (hpow15_r r)
  have hprod_2 : ∀ r : ℕ,
      (((Equiv.Perm.fullCycleType
        ((MulAction.toPerm perm53 : Equiv.Perm (Set.powersetCard (Fin 8) r)).prodCongr
          (MulAction.toPerm (finRotate 2) :
            Equiv.Perm (Set.powersetCard (Fin 2) 2)))).filter Even).card) = 0 := by
    intro r
    let eR : Set.powersetCard (Fin 8) r × Set.powersetCard (Fin 2) 2 ≃
        Set.powersetCard (Fin 8) r := Equiv.prodUnique _ _
    have heR : eR.permCongr
        ((MulAction.toPerm perm53 : Equiv.Perm (Set.powersetCard (Fin 8) r)).prodCongr
          (MulAction.toPerm (finRotate 2) : Equiv.Perm (Set.powersetCard (Fin 2) 2))) =
        MulAction.toPerm perm53 := Equiv.Perm.ext fun _ ↦ rfl
    rw [← Equiv.Perm.fullCycleType_permCongr eR, heR]
    exact filter_even_fullCycleType_eq_zero_of_odd_pow (by decide : Odd 15) _ (hpow15_r r)
  have hM4 : ((TauCeti.permutationModuleFDRep (R := ℂ)
      (Nat.Partition.twoRow 10 4 (by decide))).ρ perm532).charpoly.rootMultiplicity (-1) = 6 := by
    rw [charpoly_permutationModuleFDRep_twoRow_eq_ofMulAction (by decide) perm532,
      rootMultiplicity_neg_one_prod_X_pow_sub_one _
        (fun _ hd ↦ Equiv.Perm.pos_of_mem_fullCycleType hd),
      perm532, ← powersetCardCongrEquiv_permCongr_toPerm _ 4 _,
      Equiv.Perm.fullCycleType_permCongr, fullCycleType_powersetCard_sumCongr_range]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub]
    have _ : IsEmpty (Set.powersetCard (Fin 8) 1 × Set.powersetCard (Fin 2) 3) := inferInstance
    have _ : IsEmpty (Set.powersetCard (Fin 8) 0 × Set.powersetCard (Fin 2) 4) := inferInstance
    rw [Equiv.Perm.fullCycleType_of_isEmpty
        (α := Set.powersetCard (Fin 8) 1 × Set.powersetCard (Fin 2) 3),
      Equiv.Perm.fullCycleType_of_isEmpty
        (α := Set.powersetCard (Fin 8) 0 × Set.powersetCard (Fin 2) 4),
      add_zero, add_zero]
    simp only [Multiset.filter_add, Multiset.card_add]
    rw [hprod_0 4, hprod_2 2, filter_even_prodCongr_finTwo_of_odd_pow (by decide : Odd 15) _
      (hpow15_r 3) _ _ hc2_1
      (minimalPeriod_toPerm_powersetCard_finRotate_prime Nat.prime_two (r := 1)
        (by decide) (by decide)),
      fullCycleType_powersetCard_three_perm53]
    decide
  have hM5 : ((TauCeti.permutationModuleFDRep (R := ℂ)
      (Nat.Partition.twoRow 10 5 (by decide))).ρ perm532).charpoly.rootMultiplicity (-1) = 6 := by
    rw [charpoly_permutationModuleFDRep_twoRow_eq_ofMulAction (by decide) perm532,
      rootMultiplicity_neg_one_prod_X_pow_sub_one _
        (fun _ hd ↦ Equiv.Perm.pos_of_mem_fullCycleType hd),
      perm532, ← powersetCardCongrEquiv_permCongr_toPerm _ 5 _,
      Equiv.Perm.fullCycleType_permCongr, fullCycleType_powersetCard_sumCongr_range]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub]
    have _ : IsEmpty (Set.powersetCard (Fin 8) 2 × Set.powersetCard (Fin 2) 3) := inferInstance
    have _ : IsEmpty (Set.powersetCard (Fin 8) 1 × Set.powersetCard (Fin 2) 4) := inferInstance
    have _ : IsEmpty (Set.powersetCard (Fin 8) 0 × Set.powersetCard (Fin 2) 5) := inferInstance
    rw [Equiv.Perm.fullCycleType_of_isEmpty
        (α := Set.powersetCard (Fin 8) 2 × Set.powersetCard (Fin 2) 3),
      Equiv.Perm.fullCycleType_of_isEmpty
        (α := Set.powersetCard (Fin 8) 1 × Set.powersetCard (Fin 2) 4),
      Equiv.Perm.fullCycleType_of_isEmpty
        (α := Set.powersetCard (Fin 8) 0 × Set.powersetCard (Fin 2) 5),
      add_zero, add_zero, add_zero]
    simp only [Multiset.filter_add, Multiset.card_add]
    rw [hprod_0 5, hprod_2 3, filter_even_prodCongr_finTwo_of_odd_pow (by decide : Odd 15) _
      (hpow15_r 4) _ _ hc2_1
      (minimalPeriod_toPerm_powersetCard_finRotate_prime Nat.prime_two (r := 1)
        (by decide) (by decide)),
      fullCycleType_powersetCard_four_perm53]
    decide
  rw [hM4, hM5] at hmult
  omega

/-- Section 5 table `n = 10` (`main.tex:841`): `S^{(2^5)}` is not unisingular for `S_{10}`. -/
theorem not_isUnisingular_spechtModuleℂ_two_five :
    ¬ IsUnisingular (TauCeti.spechtModuleℂ (Nat.Partition.twoRow 10 5 (by decide)).conjugate) := by
  rw [not_isUnisingular_spechtModuleℂ_iff_exists_isOffendingClass]
  exact ⟨partition532, isOffendingClass_two_five_partition532⟩

/-- The staircase partition `(4, 3, 2, 1) ⊢ 10` (`Section 5 Remark`, `main.tex:809-815`). -/
def partition4321 : (10 : ℕ).Partition where
  parts := {4, 3, 2, 1}
  parts_pos := by intro x hx; simp at hx; omega
  parts_sum := by decide

/-- Section 5 Remark (`main.tex:811`): the highest-dimensional Specht module of `S_{10}` associated
to `(4, 3, 2, 1)` has dimension `f^{(4, 3, 2, 1)} = 768`. -/
theorem finrank_spechtModuleℂ_four_three_two_one :
    Module.finrank ℂ (TauCeti.spechtModuleℂ partition4321) = 768 := by
  rw [TauCeti.finrank_spechtModuleℂ, TauCeti.finrank_spechtModule]
  let D : YoungDiagram := YoungDiagram.ofPartition partition4321
  have hsort : partition4321.parts.sort (· ≥ ·) = [4, 3, 2, 1] := by
    have hcoe : (↑(partition4321.parts.sort (· ≥ ·)) : Multiset ℕ) = ↑[4, 3, 2, 1] :=
      Multiset.sort_eq partition4321.parts (· ≥ ·)
    exact (Multiset.coe_eq_coe.mp hcoe).eq_of_pairwise
      (fun _ _ _ _ h1 h2 ↦ Nat.le_antisymm h2 h1)
      (Multiset.pairwise_sort _ _) (by decide)
  have hrows : D.rowLens = [4, 3, 2, 1] := by
    rw [YoungDiagram.rowLens_ofPartition_eq_sort_parts, hsort]
  have hcol : D.colLen 0 ≤ 4 := by
    rw [← YoungDiagram.length_rowLens, hrows]; decide
  have hcard : D.card = 10 := by
    rw [← YoungDiagram.sum_rowLens_eq_card, hrows]; rfl
  have hget : ∀ (i : ℕ) (hi : i < D.rowLens.length),
      D.rowLen i = ([4, 3, 2, 1] : List ℕ)[i]?.getD 0 := by
    intro i hi
    rw [← YoungDiagram.get_rowLens (h := hi), ← hrows, List.getElem?_eq_getElem hi]
    rfl
  have hfrob := TauCeti.standardCount_mul_prod_factorial_betaNumber D hcol
  have hb0 : D.betaNumber 4 0 = 7 := by
    rw [YoungDiagram.betaNumber_def, hget 0 (by rw [hrows]; decide)]; rfl
  have hb1 : D.betaNumber 4 1 = 5 := by
    rw [YoungDiagram.betaNumber_def, hget 1 (by rw [hrows]; decide)]; rfl
  have hb2 : D.betaNumber 4 2 = 3 := by
    rw [YoungDiagram.betaNumber_def, hget 2 (by rw [hrows]; decide)]; rfl
  have hb3 : D.betaNumber 4 3 = 1 := by
    rw [YoungDiagram.betaNumber_def, hget 3 (by rw [hrows]; decide)]; rfl
  have hprodL : (∏ i ∈ Finset.range 4, (D.betaNumber 4 i).factorial) =
      Nat.factorial 7 * Nat.factorial 5 * Nat.factorial 3 * Nat.factorial 1 := by
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, hb0, hb1, hb2, hb3]
  have hprodR : (∏ k ∈ Finset.range 4, ∏ l ∈ Finset.Ico (k + 1) 4,
      (D.betaNumber 4 k - D.betaNumber 4 l)) = 768 := by
    have hr4 : Finset.range 4 = {0, 1, 2, 3} := by decide
    have hi0 : Finset.Ico 1 4 = {1, 2, 3} := by decide
    have hi1 : Finset.Ico 2 4 = {2, 3} := by decide
    have hi2 : Finset.Ico 3 4 = {3} := by decide
    have hi3 : Finset.Ico 4 4 = ∅ := by decide
    rw [hr4]
    simp only [Finset.prod_insert (by decide : (0 : ℕ) ∉ ({1, 2, 3} : Finset ℕ)),
      Finset.prod_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
      Finset.prod_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)),
      Finset.prod_singleton, hi0, hi1, hi2, hi3, Finset.prod_empty, hb0, hb1, hb2, hb3]
    norm_num
  have hfacL : Nat.factorial 7 * Nat.factorial 5 * Nat.factorial 3 * Nat.factorial 1 =
      3628800 := by decide
  have hfac10 : Nat.factorial 10 = 3628800 := by decide
  rw [hcard, hprodL, hprodR, hfacL, hfac10] at hfrob
  change TauCeti.standardCount D = 768
  omega

end TenExampleAndHookDimension

end Papers.arxiv_2406_16558
