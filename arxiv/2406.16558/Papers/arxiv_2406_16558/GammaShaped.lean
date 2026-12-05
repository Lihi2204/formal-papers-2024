module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Cullinan, "Unisingular Specht
   Modules", arXiv:2406.16558, https://arxiv.org/abs/2406.16558. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Papers.arxiv_2406_16558.Defs
public import Papers.arxiv_2406_16558.LinearAlgebra

import Mathlib.GroupTheory.Perm.Fin
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.GroupTheory.Perm.OrbitCount.FinRotate
import TauCeti.GroupTheory.Perm.Partition
import TauCeti.RepresentationTheory.CharacterTable.Determined

/-!
# Section 3: Unisingularity of Gamma-Shaped Specht Modules

This module formalizes Section 3 and the main theorem (Theorem 1.2) of `arXiv:2406.16558` for the
Gamma-shaped hook Specht modules `S^{(n - k, 1^k)} ≅ ⋀^k S^{(n - 1, 1)}`:

1. **Standard representation `S^{(n - 1, 1)}` (`n ≥ 2`)**: non-unisingularity on `S_n` via
   `n`-cycles (characteristic polynomial `∑ j ∈ Finset.range n, X ^ j`), eigenvalue `1` on every
   non-`n`-cycle, and unisingularity of `S^{(n - 1, 1)}|_{A_n}` when `Even n` (Example 1(2) and
   Proposition `(n - 1, 1)`).
2. **Hook `S^{(2, 1^{n - 2})}` (`n ≥ 2`)**: unisingularity if and only if `Even n`, following the
   odd-`n` `n`-cycle argument and the even-`n` case split (`n`-cycles vs. non-`n`-cycles via
   sign twisting and `evenPartCount`).
3. **Wide and narrow hooks (`n ≥ 5`, `2 ≤ k ≤ n - 3`)**: unisingularity for `2 ≤ k ≤ (n - 1) / 2`
   and `(n + 1) / 2 ≤ k ≤ n - 3` via exterior powers `⋀^k S^{(n - 1, 1)} ≅ S^{(n - k, 1^k)}`
   and explicit eigenvalue-product subsets of `stdEigenvalues σ.partition`.
4. **Main theorem (`mainthm_gammaShaped`, `n ≥ 5`)**: complete classification of unisingularity
   for all Gamma-shaped hook Specht modules `S^{(n - k, 1^k)}` (`1 ≤ k ≤ n - 2`).

## Main declarations

* `Papers.arxiv_2406_16558.not_isUnisingular_spechtModuleℂ_hookPartition_one`
* `Papers.arxiv_2406_16558.hasEigenvalue_one_spechtModuleℂ_hookPartition_one_of_not_cycle`
* `Papers.arxiv_2406_16558.mainthm_gammaShaped` (`n ≥ 5`): complete classification of
  Gamma-shaped Specht modules
* `Papers.arxiv_2406_16558.isUnisingular_spechtModuleℂ_two_ones_iff`
* `Papers.arxiv_2406_16558.isUnisingular_spechtModuleℂ_hookPartition_of_le_half`
* `Papers.arxiv_2406_16558.isUnisingular_spechtModuleℂ_hookPartition_of_half_le`
* `Papers.arxiv_2406_16558.mainthm_gammaShaped`

## Source correspondence

Formalizes `main.tex` (`arXiv:2406.16558`):
* Example 1(2) (lines 186), Theorem `mainthm` (lines 200–207), and Section 3 (lines 326–452):
  Proposition `(n-1,1)`, Theorem `(2,1^{n-2})`, Theorem `mainthm1`, and Theorem `mainthm2`
  (proved uniformly for all `n ≥ 5`, extending the paper's `n ≥ 7` hypothesis to cover `n = 5, 6`).

## Formalization Notes

See `README.md#formalization-notes` for compiled source slips in Section 3 (lines 353/361
degree-`2n` typo in `x^n - 1` and line 448 assuming `1` is always chosen in the `r = 1` case of
Theorem `mainthm2`). All theorems proved here hold under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2406_16558

open CategoryTheory MonoidalCategory Polynomial PaperLib

/-! ### 1. Proposition `(n-1, 1)` and Alternating Restriction of `S^{(n-1, 1)}` -/

section StandardRepresentation

private theorem parts_card_eq_one_iff_eq_singleton {n : ℕ} (_hn : 1 ≤ n)
    (σ : Equiv.Perm (Fin n)) :
    σ.partition.parts.card = 1 ↔ σ.partition.parts = {n} := by
  constructor
  · intro hcard
    obtain ⟨d, hd⟩ := Multiset.card_eq_one.mp hcard
    have hsum := σ.partition.parts_sum
    rw [hd, Multiset.sum_singleton, Fintype.card_fin] at hsum
    rw [hd, hsum]
  · intro hsing
    rw [hsing, Multiset.card_singleton]

private theorem parts_card_pos {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) :
    1 ≤ σ.partition.parts.card := by
  by_contra h0
  have hnil : σ.partition.parts = 0 := Multiset.card_eq_zero.mp (by omega)
  have hsum : n = 0 := by
    have hs := σ.partition.parts_sum
    rw [hnil, Multiset.sum_zero, Fintype.card_fin] at hs
    exact hs.symm
  omega

/-- Characteristic polynomial of an `n`-cycle `σ` on the permutation module `M^{(n-1, 1)}` is
`X ^ n - 1`. -/
theorem charpoly_permutationModuleFDRep_twoRow_one_of_parts_eq_singleton {n : ℕ} (hn : 2 ≤ n)
    {σ : Equiv.Perm (Fin n)} (hσ : σ.partition.parts = {n}) :
    ((TauCeti.permutationModuleFDRep (R := ℂ) (Nat.Partition.twoRow n 1 hn)).ρ σ).charpoly =
      X ^ n - 1 := by
  rw [charpoly_permutationModuleFDRep_twoRow_one_ℂ hn σ, hσ, Multiset.map_singleton,
    Multiset.prod_singleton]

/-- Characteristic polynomial of an `n`-cycle `σ` on the standard representation `S^{(n-1, 1)}`
is `∑ j ∈ Finset.range n, X ^ j`. -/
theorem charpoly_spechtModuleℂ_hookPartition_one_of_parts_eq_singleton {n : ℕ} (hn : 2 ≤ n)
    {σ : Equiv.Perm (Fin n)} (hσ : σ.partition.parts = {n}) :
    ((TauCeti.spechtModuleℂ (Nat.Partition.hookPartition n 1)).ρ σ).charpoly =
      ∑ j ∈ Finset.range n, X ^ j := by
  obtain ⟨e⟩ := nonempty_iso_permutationModuleFDRep_twoRow_one_tensorUnit_ℂ hn
  have hconj := FDRep.Iso.conj_ρ e σ
  have hcp := congrArg LinearMap.charpoly hconj
  rw [LinearEquiv.charpoly_conj] at hcp
  have hsplit : ((TauCeti.permutationModuleFDRep (R := ℂ)
      (Nat.Partition.twoRow n 1 hn)).ρ σ).charpoly =
      (X - 1) * ((TauCeti.spechtModuleℂ (Nat.Partition.hookPartition n 1)).ρ σ).charpoly := by
    rw [← hcp, FDRep.charpoly_biprod, charpoly_tensorUnit]
  have hgeom : (X - 1 : ℂ[X]) * ∑ j ∈ Finset.range n, X ^ j = X ^ n - 1 :=
    mul_geom_sum (X : ℂ[X]) n
  have hmul : (X - 1 : ℂ[X]) *
      ((TauCeti.spechtModuleℂ (Nat.Partition.hookPartition n 1)).ρ σ).charpoly =
      (X - 1 : ℂ[X]) * ∑ j ∈ Finset.range n, X ^ j := by
    rw [← hsplit, charpoly_permutationModuleFDRep_twoRow_one_of_parts_eq_singleton hn hσ, hgeom]
  exact mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero 1) hmul

/-- An `n`-cycle (`2 ≤ n`) does not have `1` as an eigenvalue on `S^{(n-1, 1)}`. -/
theorem not_hasEigenvalue_one_spechtModuleℂ_hookPartition_one_of_parts_eq_singleton {n : ℕ}
    (hn : 2 ≤ n) {σ : Equiv.Perm (Fin n)} (hσ : σ.partition.parts = {n}) :
    ¬ Module.End.HasEigenvalue
      ((TauCeti.spechtModuleℂ (Nat.Partition.hookPartition n 1)).ρ σ) 1 := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly,
    charpoly_spechtModuleℂ_hookPartition_one_of_parts_eq_singleton hn hσ, Polynomial.IsRoot.def,
    ← Polynomial.coe_evalRingHom, map_sum]
  have heval : (∑ x ∈ Finset.range n, (Polynomial.evalRingHom 1) ((X : ℂ[X]) ^ x)) = (n : ℂ) := by
    simp [Polynomial.coe_evalRingHom]
  rw [heval]
  exact Nat.cast_ne_zero.mpr (by omega)

/-- Proposition `(n-1, 1)` (`arXiv:2406.16558`, Section 3): for every `n ≥ 2`, the standard
Specht module `S^{(n-1, 1)}` is not unisingular. -/
theorem not_isUnisingular_spechtModuleℂ_hookPartition_one {n : ℕ} (hn : 2 ≤ n) :
    ¬ IsUnisingular (TauCeti.spechtModuleℂ (Nat.Partition.hookPartition n 1)) := by
  rw [not_isUnisingular_iff_exists_not_hasEigenvalue]
  refine ⟨finRotate n, not_hasEigenvalue_one_spechtModuleℂ_hookPartition_one_of_parts_eq_singleton
    hn (TauCeti.parts_partition_finRotate (by omega))⟩

/-- Every non-`n`-cycle permutation `σ` (`2 ≤ σ.partition.parts.card`) has `1` as an eigenvalue
on `S^{(n-1, 1)}` (`arXiv:2406.16558`, Example 1(2)). -/
theorem hasEigenvalue_one_spechtModuleℂ_hookPartition_one_of_not_cycle {n : ℕ} (hn : 2 ≤ n)
    {σ : Equiv.Perm (Fin n)} (hσ : 2 ≤ σ.partition.parts.card) :
    Module.End.HasEigenvalue ((TauCeti.spechtModuleℂ (Nat.Partition.hookPartition n 1)).ρ σ) 1 :=
  (hasEigenvalue_one_spechtModuleℂ_hookPartition_one_iff hn σ).mpr hσ

/-- When `n ≥ 2` is even, `A_n` contains no `n`-cycles, so `S^{(n-1, 1)}|_{A_n}` is unisingular
(`arXiv:2406.16558`, Example 1(2)). -/
theorem isUnisingular_res_alternatingGroup_spechtModuleℂ_hookPartition_one_of_even {n : ℕ}
    (hn : 2 ≤ n) (heven : Even n) :
    IsUnisingular ((alternatingGroup (Fin n)).resFDRep
      (TauCeti.spechtModuleℂ (Nat.Partition.hookPartition n 1))) := by
  rw [isUnisingular_res_alternatingGroup_iff]
  intro σ hσ
  refine hasEigenvalue_one_spechtModuleℂ_hookPartition_one_of_not_cycle hn ?_
  have hpos := parts_card_pos (by omega) σ
  by_contra hlt
  have hcard1 : σ.partition.parts.card = 1 := by omega
  have hsing : σ.partition.parts = {n} :=
    (parts_card_eq_one_iff_eq_singleton (by omega) σ).mp hcard1
  have hevc : evenPartCount σ.partition = 1 := by
    rw [evenPartCount_def, hsing, Multiset.filter_singleton,
      ite_eq_left heven, Multiset.card_singleton]
  have hodd : Equiv.Perm.sign σ = -1 :=
    (sign_perm_eq_neg_one_iff_odd_evenPartCount σ).mpr (by rw [hevc]; exact odd_one)
  rw [hσ] at hodd
  exact absurd hodd (by decide)

/-- Restriction of `S^{(n-1, 1)}` (`n ≥ 2`) to `A_n` is unisingular if and only if `n` is even. -/
theorem isUnisingular_res_alternatingGroup_spechtModuleℂ_hookPartition_one_iff {n : ℕ}
    (hn : 2 ≤ n) :
    IsUnisingular ((alternatingGroup (Fin n)).resFDRep
        (TauCeti.spechtModuleℂ (Nat.Partition.hookPartition n 1))) ↔ Even n := by
  constructor
  · intro h
    by_contra hodd
    have hn_odd : Odd n := Nat.not_even_iff_odd.mp hodd
    have hsign : Equiv.Perm.sign (finRotate n) = 1 := by
      rw [sign_finRotate]
      have hev : Even (n - 1) := Nat.Odd.sub_odd hn_odd odd_one
      exact hev.neg_one_pow
    rw [isUnisingular_res_alternatingGroup_iff] at h
    exact not_hasEigenvalue_one_spechtModuleℂ_hookPartition_one_of_parts_eq_singleton hn
      (TauCeti.parts_partition_finRotate (by omega)) (h (finRotate n) hsign)
  · exact isUnisingular_res_alternatingGroup_spechtModuleℂ_hookPartition_one_of_even hn

end StandardRepresentation

/-! ### 2. Theorem `(2, 1^{n-2})` -/

section TwoOnes

private theorem conjugate_hookPartition_one {n : ℕ} (hn : 2 ≤ n) :
    (Nat.Partition.hookPartition n 1).conjugate = Nat.Partition.hookPartition n (n - 2) := by
  rw [Nat.Partition.conjugate_hookPartition (by omega : 1 < n)]
  congr 1

/-- When `n` is even, `X ^ n - 1 = (X + 1) * (- ∑ j ∈ Finset.range n, (-X) ^ j)` over `ℂ[X]`. -/
theorem X_pow_sub_one_eq_X_add_one_mul_neg_sum_even {n : ℕ} (hn : Even n) :
    (X ^ n - 1 : ℂ[X]) = (X + 1) * (- ∑ j ∈ Finset.range n, (-X) ^ j) := by
  have hgeom := mul_geom_sum (-X : ℂ[X]) n
  have hpow : (-X : ℂ[X]) ^ n = X ^ n := by
    rw [neg_pow, hn.neg_one_pow, one_mul]
  rw [hpow] at hgeom
  have hlhs : (-X - 1 : ℂ[X]) = -(X + 1) := by ring
  rw [hlhs] at hgeom
  linear_combination -hgeom

/-- Characteristic polynomial of an `n`-cycle `σ` on `M^{(n-1, 1)} ⊗ sgn` equals `X ^ n - 1`
when `n ≥ 2` is even. -/
theorem charpoly_permutationModuleFDRep_twoRow_one_tensor_sign_of_even_cycle {n : ℕ} (hn : 2 ≤ n)
    (heven : Even n) {σ : Equiv.Perm (Fin n)} (hσ : σ.partition.parts = {n}) :
    ((TauCeti.permutationModuleFDRep (R := ℂ) (Nat.Partition.twoRow n 1 hn) ⊗
        FDRep.ofLinearCharacter (TauCeti.signLinearCharacter ℂ (Fin n))).ρ σ).charpoly =
      X ^ n - 1 := by
  have hsign : Equiv.Perm.sign σ = -1 := by
    rw [sign_perm_eq_neg_one_iff_odd_evenPartCount, evenPartCount_def, hσ,
      Multiset.filter_singleton, ite_eq_left heven, Multiset.card_singleton]
    exact odd_one
  rw [charpoly_tensor_ofLinearCharacter_of_splits _ _ (IsAlgClosed.splits _),
    charpoly_permutationModuleFDRep_twoRow_one_of_parts_eq_singleton hn hσ,
    TauCeti.coe_signLinearCharacter_apply, hsign]
  have hscale : (X ^ n - 1 : ℂ[X]).scaleRoots ((((-1 : ℤˣ) : ℤ) : ℂ)) = X ^ n - 1 := by
    have hm1 : ((((-1 : ℤˣ) : ℤ) : ℂ)) = -1 := by norm_num
    rw [hm1]
    ext k
    simp only [Polynomial.coeff_scaleRoots, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_one]
    have hdeg : (X ^ n - 1 : ℂ[X]).natDegree = n := by
      have hn0 : 0 < n := by omega
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
      · exact Polynomial.natDegree_X_pow n
      · rw [Polynomial.natDegree_one, Polynomial.natDegree_X_pow]; exact hn0
    rw [hdeg]
    by_cases hk0 : k = 0
    · subst hk0
      rw [Nat.sub_zero, heven.neg_one_pow, ite_eq_right (by omega : 0 ≠ n), ite_eq_left rfl]
      ring
    · by_cases hkn : k = n
      · subst hkn
        rw [Nat.sub_self, pow_zero, ite_eq_left rfl, ite_eq_right hk0]
        ring
      · rw [ite_eq_right hkn, ite_eq_right hk0]
        ring
  exact hscale

/-- Characteristic polynomial of an `n`-cycle `σ` on `S^{(2, 1^{n-2})}` when `n ≥ 2` is even
equals `- ∑ j ∈ Finset.range n, (-X) ^ j` (and vanishes at `1`). -/
theorem charpoly_spechtModuleℂ_two_ones_of_parts_eq_singleton_even {n : ℕ} (hn : 2 ≤ n)
    (heven : Even n) {σ : Equiv.Perm (Fin n)} (hσ : σ.partition.parts = {n}) :
    ((TauCeti.spechtModuleℂ (Nat.Partition.hookPartition n (n - 2))).ρ σ).charpoly =
      - ∑ j ∈ Finset.range n, (-X) ^ j := by
  have hsign : Equiv.Perm.sign σ = -1 := by
    rw [sign_perm_eq_neg_one_iff_odd_evenPartCount, evenPartCount_def, hσ,
      Multiset.filter_singleton, ite_eq_left heven, Multiset.card_singleton]
    exact odd_one
  obtain ⟨eperm⟩ := nonempty_iso_permutationModuleFDRep_twoRow_one_tensorUnit_ℂ hn
  obtain ⟨es⟩ := nonempty_iso_spechtModuleℂ_tensor_sign (Nat.Partition.hookPartition n 1)
  have hconj_part := conjugate_hookPartition_one hn
  rw [hconj_part] at es
  let sgnRep := FDRep.ofLinearCharacter (TauCeti.signLinearCharacter ℂ (Fin n))
  have hiso : Nonempty (TauCeti.permutationModuleFDRep (R := ℂ) (Nat.Partition.twoRow n 1 hn) ⊗
      sgnRep ≅ sgnRep ⊞ TauCeti.spechtModuleℂ (Nat.Partition.hookPartition n (n - 2))) := by
    refine FDRep.nonempty_iso_of_character_eq _ _ (funext fun τ ↦ ?_)
    rw [FDRep.char_tensor, FDRep.char_biprod, Pi.mul_apply, Pi.add_apply]
    have hperm_c : (TauCeti.permutationModuleFDRep (R := ℂ)
        (Nat.Partition.twoRow n 1 hn)).character τ =
        (𝟙_ (FDRep ℂ (Equiv.Perm (Fin n)))).character τ +
          (TauCeti.spechtModuleℂ (Nat.Partition.hookPartition n 1)).character τ := by
      rw [← Pi.add_apply, ← FDRep.char_biprod]
      exact congrFun (FDRep.char_iso eperm) τ
    have hes_c : (TauCeti.spechtModuleℂ (Nat.Partition.hookPartition n 1)).character τ *
        sgnRep.character τ =
        (TauCeti.spechtModuleℂ (Nat.Partition.hookPartition n (n - 2))).character τ := by
      rw [← Pi.mul_apply, ← FDRep.char_tensor]
      exact congrFun (FDRep.char_iso es) τ
    rw [hperm_c, FDRep.char_tensorUnit, Pi.one_apply, add_mul, one_mul, hes_c]
  have hcp_iso := charpoly_eq_of_nonempty_iso hiso σ
  rw [charpoly_permutationModuleFDRep_twoRow_one_tensor_sign_of_even_cycle hn heven hσ,
    FDRep.charpoly_biprod, charpoly_ofLinearCharacter,
    TauCeti.coe_signLinearCharacter_apply, hsign] at hcp_iso
  have hxp : (X - C ((((-1 : ℤˣ) : ℤ) : ℂ)) : ℂ[X]) = X + 1 := by
    have hm1 : ((((-1 : ℤˣ) : ℤ) : ℂ)) = -1 := by norm_num
    rw [hm1, map_neg, C_1, sub_neg_eq_add]
  rw [hxp, X_pow_sub_one_eq_X_add_one_mul_neg_sum_even heven] at hcp_iso
  have hne : (X + 1 : ℂ[X]) ≠ 0 := by
    intro h0
    have := congrArg (fun p : ℂ[X] ↦ p.eval 0) h0
    simp at this
  exact mul_left_cancel₀ hne hcp_iso.symm

/-- For even `n ≥ 2`, `S^{(2, 1^{n-2})}` is unisingular. -/
theorem hasEigenvalue_one_spechtModuleℂ_two_ones_of_even {n : ℕ} (hn : 2 ≤ n) (heven : Even n)
    (σ : Equiv.Perm (Fin n)) :
    Module.End.HasEigenvalue
      ((TauCeti.spechtModuleℂ (Nat.Partition.hookPartition n (n - 2))).ρ σ) 1 := by
  by_cases hcyc : σ.partition.parts = {n}
  · rw [Module.End.hasEigenvalue_iff_isRoot_charpoly,
      charpoly_spechtModuleℂ_two_ones_of_parts_eq_singleton_even hn heven hcyc,
      Polynomial.IsRoot.def, Polynomial.eval_neg, ← Polynomial.coe_evalRingHom, map_sum]
    have hev : (∑ x ∈ Finset.range n, (Polynomial.evalRingHom 1) ((-X : ℂ[X]) ^ x)) = 0 := by
      have h1 : ∀ x ∈ Finset.range n,
          (Polynomial.evalRingHom 1) ((-X : ℂ[X]) ^ x) = (-1 : ℂ) ^ x := by
        intro x _
        simp [Polynomial.coe_evalRingHom]
      rw [Finset.sum_congr rfl h1]
      rcases heven with ⟨m, rfl⟩
      clear hn hcyc σ h1
      induction m with
      | zero => simp
      | succ m ih =>
        rw [show m + 1 + (m + 1) = (m + m) + 1 + 1 by omega, Finset.sum_range_succ,
          Finset.sum_range_succ, ih, Even.neg_one_pow ⟨m, rfl⟩, Odd.neg_one_pow ⟨m, by omega⟩]
        ring
    rw [hev, neg_zero]
  · have hpos := parts_card_pos (by omega) σ
    have hnot1 : σ.partition.parts.card ≠ 1 := by
      intro h1
      exact hcyc ((parts_card_eq_one_iff_eq_singleton (by omega) σ).mp h1)
    have hcard2 : 2 ≤ σ.partition.parts.card := by omega
    rw [← conjugate_hookPartition_one hn]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hpos_sign | hneg_sign
    · rw [← hasEigenvalue_conjugate_of_even _ hpos_sign]
      exact hasEigenvalue_one_spechtModuleℂ_hookPartition_one_of_not_cycle hn hcard2
    · rw [hasEigenvalue_one_iff_neg_one_conjugate_of_odd _ hneg_sign,
        Nat.Partition.conjugate_conjugate]
      have heven_odd : Odd (evenPartCount σ.partition) :=
        (sign_perm_eq_neg_one_iff_odd_evenPartCount σ).mp hneg_sign
      have hev_pos : 0 < evenPartCount σ.partition := Nat.pos_of_ne_zero heven_odd.pos.ne'
      rw [Module.End.hasEigenvalue_iff_isRoot_charpoly,
        ← Polynomial.rootMultiplicity_pos (LinearMap.charpoly_monic _).ne_zero,
        rootMultiplicity_neg_one_charpoly_spechtModuleℂ_hookPartition_one hn σ]
      exact hev_pos

/-- Theorem `(2, 1^{n-2})` (`arXiv:2406.16558`, Section 3): for every `n ≥ 2`, the Specht module
`S^{(2, 1^{n-2})}` is unisingular if and only if `n` is even. -/
theorem isUnisingular_spechtModuleℂ_two_ones_iff {n : ℕ} (hn : 2 ≤ n) :
    IsUnisingular (TauCeti.spechtModuleℂ (Nat.Partition.hookPartition n (n - 2))) ↔ Even n := by
  constructor
  · intro h
    by_contra hodd
    have hn_odd : Odd n := Nat.not_even_iff_odd.mp hodd
    have hsign : Equiv.Perm.sign (finRotate n) = 1 := by
      rw [sign_finRotate]
      have hev : Even (n - 1) := Nat.Odd.sub_odd hn_odd odd_one
      exact hev.neg_one_pow
    rw [isUnisingular_iff_hasEigenvalue] at h
    have heig := h (finRotate n)
    rw [← conjugate_hookPartition_one hn, ← hasEigenvalue_conjugate_of_even _ hsign] at heig
    exact not_hasEigenvalue_one_spechtModuleℂ_hookPartition_one_of_parts_eq_singleton hn
      (TauCeti.parts_partition_finRotate (by omega)) heig
  · intro heven
    rw [isUnisingular_iff_hasEigenvalue]
    exact hasEigenvalue_one_spechtModuleℂ_two_ones_of_even hn heven

end TwoOnes

/-! ### 3. Exterior-Power Eigenvalue Criterion and Spectrum Pairing -/

section ExteriorAndPairing

/-- Eigenvalue characterization for hook Specht modules `S^{(n - k, 1^k)}` (`2 ≤ n`, `k < n`):
`μ` is an eigenvalue of `σ` if and only if some `k`-element submultiset of
`stdEigenvalues σ.partition` has product `μ`. -/
theorem hasEigenvalue_spechtModuleℂ_hookPartition_iff {n k : ℕ} (hn : 2 ≤ n) (hk : k < n)
    (σ : Equiv.Perm (Fin n)) (μ : ℂ) :
    Module.End.HasEigenvalue ((TauCeti.spechtModuleℂ (Nat.Partition.hookPartition n k)).ρ σ) μ ↔
      ∃ s ≤ stdEigenvalues σ.partition, s.card = k ∧ s.prod = μ := by
  obtain ⟨e⟩ := nonempty_iso_exteriorPower_spechtModuleℂ_hookPartition_one hn hk
  rw [← hasEigenvalue_iff_of_nonempty_iso ⟨e⟩ σ μ, hasEigenvalue_exteriorPower_fdrep_iff,
    roots_charpoly_spechtModuleℂ_hookPartition_one hn σ]
  simp only [Multiset.mem_powersetCard, and_assoc]

private noncomputable def rootPair (d j : ℕ) : ℂ × ℂ :=
  ((Complex.exp (2 * Real.pi * Complex.I / d)) ^ j,
    (Complex.exp (2 * Real.pi * Complex.I / d)) ^ (d - j))

private noncomputable def icoRoots (d : ℕ) : Multiset ℂ :=
  (Finset.Ico 1 d).val.map fun j ↦ (Complex.exp (2 * Real.pi * Complex.I / d)) ^ j

private noncomputable def partPairs (d : ℕ) : Multiset (ℂ × ℂ) :=
  (Finset.Ico 1 ((d + 1) / 2)).val.map fun j ↦ rootPair d j

private noncomputable def allPartPairs {n : ℕ} (μ : n.Partition) : Multiset (ℂ × ℂ) :=
  μ.parts.bind partPairs

private theorem exp_half_eq_neg_one {d : ℕ} (hd : 0 < d) (heven : Even d) :
    (Complex.exp (2 * Real.pi * Complex.I / d)) ^ (d / 2) = -1 := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / d)
  have hζ : IsPrimitiveRoot ζ d := Complex.isPrimitiveRoot_exp d hd.ne'
  rcases heven with ⟨m, rfl⟩
  have hm : 0 < m := by omega
  have hhalf : (m + m) / 2 = m := by omega
  rw [hhalf]
  have hsq : (ζ ^ m) ^ 2 = 1 := by
    rw [← pow_mul, show m * 2 = m + m by omega]
    exact hζ.pow_eq_one
  have hne : ζ ^ m ≠ 1 := hζ.pow_ne_one_of_pos_of_lt hm.ne' (by omega)
  exact (sq_eq_one_iff.mp hsq).resolve_left hne

private theorem rootPair_prod_eq_one {d j : ℕ} (hd : 0 < d) (hj : j ≤ d) :
    (rootPair d j).1 * (rootPair d j).2 = 1 := by
  dsimp [rootPair]
  have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / d)) d :=
    Complex.isPrimitiveRoot_exp d hd.ne'
  rw [← pow_add, Nat.add_sub_of_le hj]
  exact hζ.pow_eq_one

private theorem allPartPairs_prod_eq_one {n : ℕ} (μ : n.Partition) :
    ∀ p ∈ allPartPairs μ, p.1 * p.2 = 1 := by
  intro p hp
  rw [allPartPairs, Multiset.mem_bind] at hp
  obtain ⟨d, hd, hp⟩ := hp
  rw [partPairs, Multiset.mem_map] at hp
  obtain ⟨j, hj, rfl⟩ := hp
  rw [Finset.mem_val, Finset.mem_Ico] at hj
  exact rootPair_prod_eq_one (μ.parts_pos hd) (by omega)

private theorem icoRoots_eq_neg_one_add_partPairs {d : ℕ} (hd : 0 < d) :
    icoRoots d = (if Even d then ({-1} : Multiset ℂ) else 0) +
      (partPairs d).bind fun p ↦ {p.1, p.2} := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / d)
  let B : Finset ℕ := Finset.Ico 1 ((d + 1) / 2)
  have hinj : Set.InjOn (fun j ↦ d - j) B := by
    intro x hx y hy hxy
    simp only [B, Finset.coe_Ico, Set.mem_Ico] at hx hy
    dsimp only at hxy
    omega
  have hbind : (partPairs d).bind (fun p ↦ ({p.1, p.2} : Multiset ℂ)) =
      (B.val.map fun j ↦ ζ ^ j) + (B.val.map fun j ↦ ζ ^ (d - j)) := by
    rw [partPairs, Multiset.bind_map]
    have hsplit : (fun j ↦ ({(rootPair d j).1, (rootPair d j).2} : Multiset ℂ)) =
        fun j ↦ {ζ ^ j} + {ζ ^ (d - j)} := by
      ext j x
      simp [rootPair, ζ]
    rw [hsplit, Multiset.bind_add, Multiset.bind_singleton, Multiset.bind_singleton]
  have himg_map : B.val.map (fun j ↦ ζ ^ (d - j)) = (B.image (d - ·)).val.map (ζ ^ ·) := by
    rw [Finset.image_val_of_injOn hinj, Multiset.map_map]
    rfl
  rw [hbind, himg_map]
  by_cases heven : Even d
  · rw [ite_eq_left heven]
    have hdisj1 : Disjoint B {d / 2} := by
      rw [Finset.disjoint_singleton_right]
      intro hmem
      dsimp only [B] at hmem
      rw [Finset.mem_Ico] at hmem
      rcases heven with ⟨m, rfl⟩
      omega
    have hdisj2 : Disjoint (B ∪ {d / 2}) (B.image (d - ·)) := by
      rw [Finset.disjoint_iff_ne]
      intro x hx y hy hxy
      dsimp only [B] at hx hy
      rw [Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton] at hx
      rw [Finset.mem_image] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      rw [Finset.mem_Ico] at hz
      rcases heven with ⟨m, rfl⟩
      omega
    have hunion : Finset.Ico 1 d = ((B ∪ {d / 2}).disjUnion (B.image (d - ·)) hdisj2) := by
      ext x
      dsimp only [B]
      rw [Finset.disjUnion_eq_union, Finset.mem_union, Finset.mem_union, Finset.mem_Ico,
        Finset.mem_Ico, Finset.mem_singleton, Finset.mem_image]
      rcases heven with ⟨m, rfl⟩
      constructor
      · intro ⟨hx1, hxm⟩
        by_cases hx_lt : x < (m + m + 1) / 2
        · left; left; exact ⟨hx1, hx_lt⟩
        · by_cases hx_eq : x = (m + m) / 2
          · left; right; exact hx_eq
          · right
            exact ⟨m + m - x, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro h
        rcases h with (⟨hx1, hx2⟩ | rfl) | ⟨z, hz, rfl⟩
        · omega
        · omega
        · rw [Finset.mem_Ico] at hz; omega
    have hval : (Finset.Ico 1 d).val = B.val + {d / 2} + (B.image (d - ·)).val := by
      rw [hunion]
      change ((B ∪ {d / 2}).val + (B.image (d - ·)).val) = _
      rw [← Finset.disjUnion_eq_union B {d / 2} hdisj1]
      rfl
    rw [icoRoots, hval, Multiset.map_add, Multiset.map_add, Multiset.map_singleton,
      exp_half_eq_neg_one hd heven]
    rw [add_assoc, add_comm ({-1} : Multiset ℂ), ← add_assoc, add_comm (B.val.map (ζ ^ ·) + _)]
  · rw [ite_eq_right heven, zero_add]
    have hdisj : Disjoint B (B.image (d - ·)) := by
      rw [Finset.disjoint_iff_ne]
      intro x hx y hy hxy
      dsimp only [B] at hx hy
      rw [Finset.mem_Ico] at hx
      rw [Finset.mem_image] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      rw [Finset.mem_Ico] at hz
      have hodd := Nat.not_even_iff_odd.mp heven
      rcases hodd with ⟨m, rfl⟩
      omega
    have hunion : Finset.Ico 1 d = B.disjUnion (B.image (d - ·)) hdisj := by
      ext x
      dsimp only [B]
      rw [Finset.disjUnion_eq_union, Finset.mem_union, Finset.mem_Ico, Finset.mem_Ico,
        Finset.mem_image]
      have hodd := Nat.not_even_iff_odd.mp heven
      rcases hodd with ⟨m, rfl⟩
      constructor
      · intro ⟨hx1, hxm⟩
        by_cases hx_lt : x < (2 * m + 1 + 1) / 2
        · left; exact ⟨hx1, hx_lt⟩
        · right
          exact ⟨2 * m + 1 - x, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro h
        rcases h with ⟨hx1, hx2⟩ | ⟨z, hz, rfl⟩
        · omega
        · rw [Finset.mem_Ico] at hz; omega
    have hval : (Finset.Ico 1 d).val = B.val + (B.image (d - ·)).val := by
      rw [hunion]; rfl
    rw [icoRoots, hval, Multiset.map_add]

private theorem bind_ite_even_eq_replicate {s : Multiset ℕ} :
    (s.bind fun d ↦ if Even d then ({-1} : Multiset ℂ) else 0) =
      Multiset.replicate (s.filter Even).card (-1) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons d t ih =>
    rw [Multiset.cons_bind, ih, Multiset.filter_cons]
    by_cases hev : Even d
    · simp [hev, Multiset.replicate_succ]
    · simp [hev]

private theorem stdEigenvalues_eq_decomp {n : ℕ} (μ : n.Partition) :
    stdEigenvalues μ =
      Multiset.replicate (μ.parts.card - 1) 1 +
        Multiset.replicate (evenPartCount μ) (-1) +
        ((allPartPairs μ).bind fun p ↦ {p.1, p.2}) := by
  rw [stdEigenvalues_def]
  have hico : (μ.parts.bind fun d ↦ icoRoots d) =
      Multiset.replicate (evenPartCount μ) (-1) +
        ((allPartPairs μ).bind fun p ↦ {p.1, p.2}) := by
    have hcongr : (μ.parts.bind fun d ↦ icoRoots d) =
        μ.parts.bind fun d ↦
          (if Even d then ({-1} : Multiset ℂ) else 0) +
            (partPairs d).bind fun p ↦ {p.1, p.2} := by
      refine Multiset.bind_congr fun d hd ↦ icoRoots_eq_neg_one_add_partPairs (μ.parts_pos hd)
    rw [hcongr, Multiset.bind_add, bind_ite_even_eq_replicate, evenPartCount_def,
      allPartPairs, Multiset.bind_assoc]
  change Multiset.replicate (μ.parts.card - 1) 1 + (μ.parts.bind fun d ↦ icoRoots d) = _
  rw [hico, add_assoc]

private theorem card_bind_pairs (s : Multiset (ℂ × ℂ)) :
    (s.bind fun p ↦ ({p.1, p.2} : Multiset ℂ)).card = 2 * s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons p t ih =>
    rw [Multiset.cons_bind, Multiset.card_add, Multiset.card_cons, ih]
    have hpair : ({p.1, p.2} : Multiset ℂ).card = 2 := by
      rw [Multiset.insert_eq_cons, Multiset.card_cons, Multiset.card_singleton]
    rw [hpair]
    omega

private theorem prod_bind_pairs (s : Multiset (ℂ × ℂ)) (hs : ∀ p ∈ s, p.1 * p.2 = 1) :
    (s.bind fun p ↦ ({p.1, p.2} : Multiset ℂ)).prod = 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons p t ih =>
    rw [Multiset.cons_bind, Multiset.prod_add]
    have hp := hs p (Multiset.mem_cons_self _ _)
    have ht : ∀ q ∈ t, q.1 * q.2 = 1 := fun q hq ↦ hs q (Multiset.mem_cons_of_mem hq)
    have hpair : ({p.1, p.2} : Multiset ℂ).prod = 1 := by
      rw [Multiset.insert_eq_cons, Multiset.prod_cons, Multiset.prod_singleton, hp]
    rw [hpair, ih ht, one_mul]

private theorem card_decomp_eq {n : ℕ} (_hn : 1 ≤ n) (μ : n.Partition) :
    (μ.parts.card - 1) + evenPartCount μ + 2 * (allPartPairs μ).card = n - 1 := by
  have hcard := card_stdEigenvalues μ
  rw [stdEigenvalues_eq_decomp, Multiset.card_add, Multiset.card_add, Multiset.card_replicate,
    Multiset.card_replicate, card_bind_pairs] at hcard
  exact hcard

private theorem two_mul_evenPartCount_le {n : ℕ} (μ : n.Partition) :
    2 * evenPartCount μ ≤ n := by
  rw [evenPartCount_def]
  have hsum_le : ∀ s : Multiset ℕ, (∀ d ∈ s, 0 < d ∧ Even d) → 2 * s.card ≤ s.sum := by
    intro s hs
    induction s using Multiset.induction_on with
    | empty => simp
    | cons d t ih =>
      obtain ⟨hd0, hde⟩ := hs d (Multiset.mem_cons_self _ _)
      have hd2 : 2 ≤ d := by
        rcases hde with ⟨m, rfl⟩
        omega
      have ht : ∀ x ∈ t, 0 < x ∧ Even x := fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx)
      rw [Multiset.card_cons, Multiset.sum_cons]
      have := ih ht
      omega
  have hfilt : 2 * (μ.parts.filter Even).card ≤ (μ.parts.filter Even).sum := by
    refine hsum_le _ fun d hd ↦ ?_
    rw [Multiset.mem_filter] at hd
    exact ⟨μ.parts_pos hd.1, hd.2⟩
  have hle_sum : (μ.parts.filter Even).sum ≤ μ.parts.sum := by
    obtain ⟨u, hu⟩ := Multiset.le_iff_exists_add.mp (Multiset.filter_le Even μ.parts)
    have hsum_eq := congrArg Multiset.sum hu
    rw [Multiset.sum_add] at hsum_eq
    omega
  rw [μ.parts_sum] at hle_sum
  omega

private theorem evenPartCount_le_parts_card {n : ℕ} (μ : n.Partition) :
    evenPartCount μ ≤ μ.parts.card := by
  rw [evenPartCount_def]
  exact Multiset.card_le_card (Multiset.filter_le Even μ.parts)

private theorem even_of_evenPartCount_eq_parts_card {n : ℕ} (μ : n.Partition)
    (heq : evenPartCount μ = μ.parts.card) : Even n := by
  rw [evenPartCount_def] at heq
  have hfilt : μ.parts.filter Even = μ.parts :=
    Multiset.eq_of_le_of_card_le (Multiset.filter_le Even μ.parts) (by omega)
  have hall : ∀ d ∈ μ.parts, Even d := by
    intro d hd
    rw [← hfilt, Multiset.mem_filter] at hd
    exact hd.2
  have heven_sum : ∀ s : Multiset ℕ, (∀ d ∈ s, Even d) → Even s.sum := by
    intro s hs
    induction s using Multiset.induction_on with
    | empty => simp
    | cons d t ih =>
      rw [Multiset.sum_cons]
      exact (hs d (Multiset.mem_cons_self _ _)).add
        (ih fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx))
  rw [← μ.parts_sum]
  exact heven_sum μ.parts hall

private theorem ones_add_two_pairs_ge_of_two_le_parts {n k : ℕ} (hn : 1 ≤ n)
    (hkn : 2 * k ≤ n - 1) {μ : n.Partition} :
    k ≤ (μ.parts.card - 1) + 2 * (allPartPairs μ).card := by
  have hcard := card_decomp_eq hn μ
  have h2E := two_mul_evenPartCount_le μ
  have hEr := evenPartCount_le_parts_card μ
  by_cases heven_n : Even n
  · omega
  · have hodd_n : Odd n := Nat.not_even_iff_odd.mp heven_n
    by_cases hE_lt : 2 * evenPartCount μ = n - 1
    · have hne : evenPartCount μ ≠ μ.parts.card := by
        intro hEq
        exact heven_n (even_of_evenPartCount_eq_parts_card μ hEq)
      omega
    · omega

private theorem exists_submultiset_of_card_le {α : Type*} (m : Multiset α) {a : ℕ}
    (ha : a ≤ m.card) : ∃ t ≤ m, t.card = a := by
  have hpos : 0 < (m.powersetCard a).card := by
    rw [Multiset.card_powersetCard]
    exact Nat.choose_pos ha
  obtain ⟨t, ht⟩ := Multiset.card_pos_iff_exists_mem.mp hpos
  rw [Multiset.mem_powersetCard] at ht
  exact ⟨t, ht.1, ht.2⟩

private theorem exists_submultiset_ones_pairs_prod_one {c₁ : ℕ} (hc₁ : 1 ≤ c₁)
    (pairs : Multiset (ℂ × ℂ)) (hpairs : ∀ p ∈ pairs, p.1 * p.2 = 1)
    {m : ℕ} (hm : m ≤ c₁ + 2 * pairs.card) :
    ∃ s ≤ Multiset.replicate c₁ (1 : ℂ) + (pairs.bind fun p ↦ {p.1, p.2}),
      s.card = m ∧ s.prod = 1 := by
  let a : ℕ := min pairs.card (m / 2)
  have ha_le_pairs : a ≤ pairs.card := min_le_left _ _
  have ha_le_m : 2 * a ≤ m := by
    have : a ≤ m / 2 := min_le_right _ _
    omega
  let b : ℕ := m - 2 * a
  have hb_le_c1 : b ≤ c₁ := by
    by_cases hcmp : pairs.card ≤ m / 2
    · have ha_eq : a = pairs.card := min_eq_left hcmp
      dsimp [b]
      rw [ha_eq]
      omega
    · have ha_eq : a = m / 2 := min_eq_right (le_of_not_ge hcmp)
      dsimp [b]
      rw [ha_eq]
      omega
  obtain ⟨t, ht_le, ht_card⟩ := exists_submultiset_of_card_le pairs ha_le_pairs
  let s : Multiset ℂ := Multiset.replicate b 1 + (t.bind fun p ↦ {p.1, p.2})
  have hrep_le : Multiset.replicate b (1 : ℂ) ≤ Multiset.replicate c₁ 1 := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hb_le_c1
    rw [Multiset.replicate_add]
    exact Multiset.le_add_right _ _
  refine ⟨s, ?_, ?_, ?_⟩
  · refine add_le_add hrep_le ?_
    obtain ⟨u, rfl⟩ := Multiset.le_iff_exists_add.mp ht_le
    rw [Multiset.add_bind]
    exact Multiset.le_add_right _ _
  · change (Multiset.replicate b (1 : ℂ) + (t.bind fun p ↦ {p.1, p.2})).card = m
    rw [Multiset.card_add, Multiset.card_replicate, card_bind_pairs, ht_card]
    omega
  · dsimp [s]
    rw [Multiset.prod_add, Multiset.prod_replicate, one_pow, one_mul]
    exact prod_bind_pairs t fun p hp ↦ hpairs p (Multiset.mem_of_le ht_le hp)

end ExteriorAndPairing

/-! ### 4. Theorems `mainthm1`, `mainthm2`, and `mainthm` (`n ≥ 5`) -/

section MainTheorems

private theorem finset_ico_subset_stdEigenvalues {n : ℕ} {μ : n.Partition}
    (hpart : μ.parts = {n}) {A : Finset ℕ} (hA : A ⊆ Finset.Ico 1 n) :
    (A.val.map fun j ↦ (Complex.exp (2 * Real.pi * Complex.I / n)) ^ j) ≤
      stdEigenvalues μ := by
  rw [stdEigenvalues_def, hpart, Multiset.card_singleton, Nat.sub_self, Multiset.replicate_zero,
    zero_add, Multiset.singleton_bind]
  exact Multiset.map_le_map (Finset.val_le_iff.mpr hA)

private theorem exp_sum_eq_one_of_dvd {n : ℕ} (hn : 0 < n) {A : Finset ℕ}
    (hdvd : n ∣ ∑ j ∈ A, j) :
    ((A.val.map fun j ↦ (Complex.exp (2 * Real.pi * Complex.I / n)) ^ j).prod) = 1 := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn.ne'
  have hprod : (A.val.map (ζ ^ ·)).prod = ζ ^ (∑ j ∈ A, j) := by
    change (Finset.prod A (ζ ^ ·)) = _
    rw [Finset.prod_pow_eq_pow_sum]
  rw [hprod]
  obtain ⟨m, hm⟩ := hdvd
  rw [hm, pow_mul, hζ.pow_eq_one, one_pow]

private theorem exp_sum_eq_neg_one_of_half {n : ℕ} (hn : 0 < n) (heven : Even n) {A : Finset ℕ}
    {m : ℕ} (hm : ∑ j ∈ A, j = m * n + n / 2) :
    ((A.val.map fun j ↦ (Complex.exp (2 * Real.pi * Complex.I / n)) ^ j).prod) = -1 := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn.ne'
  have hprod : (A.val.map (ζ ^ ·)).prod = ζ ^ (∑ j ∈ A, j) := by
    change (Finset.prod A (ζ ^ ·)) = _
    rw [Finset.prod_pow_eq_pow_sum]
  rw [hprod, hm, pow_add, mul_comm m n, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
  exact exp_half_eq_neg_one hn heven

private theorem sum_ico_union_neg_image {n a : ℕ} (ha1 : 1 ≤ a) (ha_le : 2 * a ≤ n + 1) :
    let B : Finset ℕ := Finset.Ico 1 a
    let C : Finset ℕ := B.image (n - ·)
    B ⊆ Finset.Ico 1 n ∧ C ⊆ Finset.Ico 1 n ∧ Disjoint B C ∧
      C.card = B.card ∧ (∑ j ∈ B ∪ C, j) = B.card * n := by
  intro B C
  have hB_sub : B ⊆ Finset.Ico 1 n := by
    intro x hx
    rw [Finset.mem_Ico] at hx ⊢
    omega
  have hC_sub : C ⊆ Finset.Ico 1 n := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rw [Finset.mem_Ico] at hy ⊢
    omega
  have hdisj : Disjoint B C := by
    rw [Finset.disjoint_iff_ne]
    intro x hx y hy hxy
    rw [Finset.mem_image] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    rw [Finset.mem_Ico] at hx hz
    omega
  have hinj : Set.InjOn (fun j ↦ n - j) B := by
    intro x hx y hy hxy
    simp only [B, Finset.coe_Ico, Set.mem_Ico] at hx hy
    dsimp only at hxy
    omega
  have hC_card : C.card = B.card := Finset.card_image_of_injOn hinj
  have hsum : (∑ j ∈ B ∪ C, j) = B.card * n := by
    rw [Finset.sum_union hdisj, Finset.sum_image hinj, ← Finset.sum_add_distrib]
    have hterm : ∀ j ∈ B, j + (n - j) = n := by
      intro j hj
      rw [Finset.mem_Ico] at hj
      omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  exact ⟨hB_sub, hC_sub, hdisj, hC_card, hsum⟩

private theorem exists_submultiset_prod_one_of_parts_eq_singleton {n k : ℕ}
    (hk : 2 ≤ k) (hkn : 2 * k ≤ n - 1) {μ : n.Partition} (hpart : μ.parts = {n}) :
    ∃ s ≤ stdEigenvalues μ, s.card = k ∧ s.prod = 1 := by
  rcases Nat.even_or_odd k with hev | hodd
  · rcases hev with ⟨l, rfl⟩
    have hl : 1 ≤ l := by omega
    have hl2 : 2 * (l + 1) ≤ n + 1 := by omega
    obtain ⟨hB_sub, hC_sub, hdisj, hC_card, hsum⟩ :=
      sum_ico_union_neg_image (by omega : 1 ≤ l + 1) hl2
    let B : Finset ℕ := Finset.Ico 1 (l + 1)
    let C : Finset ℕ := B.image (n - ·)
    let A : Finset ℕ := B ∪ C
    have hA_sub : A ⊆ Finset.Ico 1 n := Finset.union_subset hB_sub hC_sub
    have hA_card : A.card = l + l := by
      rw [Finset.card_union_of_disjoint hdisj, hC_card]
      change B.card + B.card = l + l
      have hBc : B.card = l := by simp [B]
      omega
    refine ⟨A.val.map fun j ↦ (Complex.exp (2 * Real.pi * Complex.I / n)) ^ j,
      finset_ico_subset_stdEigenvalues hpart hA_sub, by simpa using hA_card, ?_⟩
    exact exp_sum_eq_one_of_dvd (by omega) ⟨B.card, by rw [hsum, mul_comm]⟩
  · rcases hodd with ⟨l, rfl⟩
    have hl : 1 ≤ l := by omega
    have hbound : 4 * l + 3 ≤ n := by omega
    obtain ⟨hB_sub, hC_sub, hdisjBC, hC_card, hsumBC⟩ :=
      sum_ico_union_neg_image (n := n) (a := l) hl (by omega)
    let B : Finset ℕ := Finset.Ico 1 l
    let C : Finset ℕ := B.image (n - ·)
    let T : Finset ℕ := {l, l + 1, n - 2 * l - 1}
    let A : Finset ℕ := (B ∪ C) ∪ T
    have hT_sub : T ⊆ Finset.Ico 1 n := by
      intro x hx
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_Ico]
      rcases hx with rfl | rfl | rfl <;> omega
    have hT_card : T.card = 3 := by
      have h13 : l ≠ n - 2 * l - 1 := by omega
      have h23 : l + 1 ≠ n - 2 * l - 1 := by omega
      simp [T, h13, h23]
    have hdisjT : Disjoint (B ∪ C) T := by
      rw [Finset.disjoint_iff_ne]
      intro x hx y hy hxy
      rw [Finset.mem_union] at hx
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hx with hxB | hxC
      · rw [Finset.mem_Ico] at hxB
        rcases hy with rfl | rfl | rfl <;> omega
      · rw [Finset.mem_image] at hxC
        obtain ⟨z, hz, rfl⟩ := hxC
        rw [Finset.mem_Ico] at hz
        rcases hy with rfl | rfl | rfl <;> omega
    have hA_sub : A ⊆ Finset.Ico 1 n :=
      Finset.union_subset (Finset.union_subset hB_sub hC_sub) hT_sub
    have hB_card : B.card = l - 1 := by simp [B]
    have hA_card : A.card = 2 * l + 1 := by
      rw [Finset.card_union_of_disjoint hdisjT, Finset.card_union_of_disjoint hdisjBC,
        hC_card, hT_card]
      change B.card + B.card + 3 = 2 * l + 1
      omega
    have hsumT : (∑ j ∈ T, j) = n := by
      have h12 : l ∉ ({l + 1, n - 2 * l - 1} : Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      have h23 : l + 1 ∉ ({n - 2 * l - 1} : Finset ℕ) := by
        simp only [Finset.mem_singleton]
        omega
      dsimp [T]
      rw [Finset.sum_insert h12, Finset.sum_insert h23, Finset.sum_singleton]
      omega
    have hsumA : (∑ j ∈ A, j) = (B.card + 1) * n := by
      rw [Finset.sum_union hdisjT, hsumBC, hsumT]
      ring
    refine ⟨A.val.map fun j ↦ (Complex.exp (2 * Real.pi * Complex.I / n)) ^ j,
      finset_ico_subset_stdEigenvalues hpart hA_sub, by simpa using hA_card, ?_⟩
    exact exp_sum_eq_one_of_dvd (by omega) ⟨B.card + 1, by rw [hsumA, mul_comm]⟩

/-- Theorem `mainthm1` (`arXiv:2406.16558`, Section 3): for all `n ≥ 5` and `2 ≤ k` with
`2 * k ≤ n - 1` (i.e. `k ≤ (n - 1) / 2`), the Gamma-shaped Specht module `S^{(n-k, 1^k)}` is
unisingular. This strictly generalizes the paper's `n ≥ 7` formulation to cover `n = 5, 6`. -/
theorem isUnisingular_spechtModuleℂ_hookPartition_of_le_half {n k : ℕ} (hn : 5 ≤ n)
    (hk : 2 ≤ k) (hkn : 2 * k ≤ n - 1) :
    IsUnisingular (TauCeti.spechtModuleℂ (Nat.Partition.hookPartition n k)) := by
  rw [isUnisingular_iff_hasEigenvalue]
  intro σ
  rw [hasEigenvalue_spechtModuleℂ_hookPartition_iff (by omega) (by omega) σ 1]
  have hstd_eq : stdEigenvalues σ.partition = stdEigenvalues (permPartition σ) := by
    simp only [stdEigenvalues_def, parts_permPartition]
  rw [hstd_eq]
  by_cases hcyc : (permPartition σ).parts = {n}
  · exact exists_submultiset_prod_one_of_parts_eq_singleton hk hkn hcyc
  · have hpos := parts_card_pos (by omega) σ
    have hnot1 : σ.partition.parts.card ≠ 1 := by
      intro h1
      apply hcyc
      rw [parts_permPartition]
      exact (parts_card_eq_one_iff_eq_singleton (by omega) σ).mp h1
    have hcard2 : 2 ≤ (permPartition σ).parts.card := by
      rw [parts_permPartition]; omega
    have hbound :=
      ones_add_two_pairs_ge_of_two_le_parts (by omega : 1 ≤ n) hkn (μ := permPartition σ)
    obtain ⟨s, hs_le, hs_card, hs_prod⟩ := exists_submultiset_ones_pairs_prod_one
      (by omega : 1 ≤ (permPartition σ).parts.card - 1) (allPartPairs (permPartition σ))
      (allPartPairs_prod_eq_one (permPartition σ)) hbound
    refine ⟨s, hs_le.trans ?_, hs_card, hs_prod⟩
    rw [stdEigenvalues_eq_decomp]
    calc Multiset.replicate ((permPartition σ).parts.card - 1) 1 +
          ((allPartPairs (permPartition σ)).bind fun p ↦ {p.1, p.2})
        ≤ Multiset.replicate ((permPartition σ).parts.card - 1) 1 +
            Multiset.replicate (evenPartCount (permPartition σ)) (-1) +
            ((allPartPairs (permPartition σ)).bind fun p ↦ {p.1, p.2}) :=
          add_le_add_left (Multiset.le_add_right _ _) _

private theorem exists_submultiset_prod_neg_one_of_parts_eq_singleton {n k' : ℕ}
    (heven : Even n) (hk' : 2 ≤ k') (hk'n : 2 * k' ≤ n - 1) {μ : n.Partition}
    (hpart : μ.parts = {n}) :
    ∃ s ≤ stdEigenvalues μ, s.card = k' ∧ s.prod = -1 := by
  have hn6 : 6 ≤ n := by
    rcases heven with ⟨m, rfl⟩
    omega
  rcases Nat.even_or_odd k' with hevk | hoddk
  · rcases hevk with ⟨q, rfl⟩
    have hq : 1 ≤ q := by omega
    have h4q : 4 * q ≤ n - 2 := by
      rcases heven with ⟨m, rfl⟩
      omega
    obtain ⟨hB_sub, hC_sub, hdisjBC, hC_card, hsumBC⟩ :=
      sum_ico_union_neg_image (n := n) (a := q) hq (by omega)
    let B : Finset ℕ := Finset.Ico 1 q
    let C : Finset ℕ := B.image (n - ·)
    let T : Finset ℕ := {q, n / 2 - q}
    let A : Finset ℕ := (B ∪ C) ∪ T
    have hT_sub : T ⊆ Finset.Ico 1 n := by
      intro x hx
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_Ico]
      rcases hx with rfl | rfl <;> omega
    have hT_card : T.card = 2 := by
      have hne : q ≠ n / 2 - q := by omega
      simp [T, hne]
    have hdisjT : Disjoint (B ∪ C) T := by
      rw [Finset.disjoint_iff_ne]
      intro x hx y hy hxy
      rw [Finset.mem_union] at hx
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hx with hxB | hxC
      · rw [Finset.mem_Ico] at hxB
        rcases hy with rfl | rfl <;> omega
      · rw [Finset.mem_image] at hxC
        obtain ⟨z, hz, rfl⟩ := hxC
        rw [Finset.mem_Ico] at hz
        rcases hy with rfl | rfl <;> omega
    have hA_sub : A ⊆ Finset.Ico 1 n :=
      Finset.union_subset (Finset.union_subset hB_sub hC_sub) hT_sub
    have hB_card : B.card = q - 1 := by simp [B]
    have hA_card : A.card = q + q := by
      rw [Finset.card_union_of_disjoint hdisjT, Finset.card_union_of_disjoint hdisjBC,
        hC_card, hT_card]
      change B.card + B.card + 2 = q + q
      omega
    have hsumT : (∑ j ∈ T, j) = n / 2 := by
      have hne : q ∉ ({n / 2 - q} : Finset ℕ) := by
        rw [Finset.mem_singleton]
        omega
      dsimp [T]
      rw [Finset.sum_insert hne, Finset.sum_singleton]
      omega
    have hsumA : (∑ j ∈ A, j) = B.card * n + n / 2 := by
      rw [Finset.sum_union hdisjT, hsumBC, hsumT]
    refine ⟨A.val.map fun j ↦ (Complex.exp (2 * Real.pi * Complex.I / n)) ^ j,
      finset_ico_subset_stdEigenvalues hpart hA_sub, by simpa using hA_card, ?_⟩
    exact exp_sum_eq_neg_one_of_half (by omega) heven hsumA
  · rcases hoddk with ⟨q, rfl⟩
    have hq : 1 ≤ q := by omega
    have h4q : 4 * q + 2 ≤ n - 2 := by
      rcases heven with ⟨m, rfl⟩
      omega
    obtain ⟨hB_sub, hC_sub, hdisjBC, hC_card, hsumBC⟩ :=
      sum_ico_union_neg_image (n := n) (a := q + 1) (by omega) (by omega)
    let B : Finset ℕ := Finset.Ico 1 (q + 1)
    let C : Finset ℕ := B.image (n - ·)
    let T : Finset ℕ := {n / 2}
    let A : Finset ℕ := (B ∪ C) ∪ T
    have hT_sub : T ⊆ Finset.Ico 1 n := by
      intro x hx
      rw [Finset.mem_singleton] at hx
      rw [Finset.mem_Ico]
      subst hx
      omega
    have hdisjT : Disjoint (B ∪ C) T := by
      rw [Finset.disjoint_iff_ne]
      intro x hx y hy hxy
      rw [Finset.mem_union] at hx
      rw [Finset.mem_singleton] at hy
      subst hy
      rcases hx with hxB | hxC
      · rw [Finset.mem_Ico] at hxB
        omega
      · rw [Finset.mem_image] at hxC
        obtain ⟨z, hz, rfl⟩ := hxC
        rw [Finset.mem_Ico] at hz
        omega
    have hA_sub : A ⊆ Finset.Ico 1 n :=
      Finset.union_subset (Finset.union_subset hB_sub hC_sub) hT_sub
    have hB_card : B.card = q := by simp [B]
    have hA_card : A.card = 2 * q + 1 := by
      have hT_card : T.card = 1 := Finset.card_singleton _
      rw [Finset.card_union_of_disjoint hdisjT, Finset.card_union_of_disjoint hdisjBC,
        hC_card, hT_card]
      change B.card + B.card + 1 = 2 * q + 1
      omega
    have hsumA : (∑ j ∈ A, j) = B.card * n + n / 2 := by
      rw [Finset.sum_union hdisjT, hsumBC]
      change (Finset.Ico 1 (q + 1)).card * n + ∑ j ∈ ({n / 2} : Finset ℕ), j =
        B.card * n + n / 2
      rw [Finset.sum_singleton]
    refine ⟨A.val.map fun j ↦ (Complex.exp (2 * Real.pi * Complex.I / n)) ^ j,
      finset_ico_subset_stdEigenvalues hpart hA_sub, by simpa using hA_card, ?_⟩
    exact exp_sum_eq_neg_one_of_half (by omega) heven hsumA

/-- Theorem `mainthm2` (`arXiv:2406.16558`, Section 3): for all `n ≥ 5` and `(n + 1) / 2 ≤ k`
with `k ≤ n - 3`, the Gamma-shaped Specht module `S^{(n-k, 1^k)}` is unisingular. This strictly
generalizes the paper's `n ≥ 7` formulation and handles `n`-cycles in the conjugate case without
assuming `1` was selected in Theorem `mainthm1`. -/
theorem isUnisingular_spechtModuleℂ_hookPartition_of_half_le {n k : ℕ} (hn : 5 ≤ n)
    (hk_low : (n + 1) / 2 ≤ k) (hk_high : k ≤ n - 3) :
    IsUnisingular (TauCeti.spechtModuleℂ (Nat.Partition.hookPartition n k)) := by
  let k' : ℕ := n - 1 - k
  have hk'2 : 2 ≤ k' := by omega
  have hk'n : 2 * k' ≤ n - 1 := by omega
  have hconj : (Nat.Partition.hookPartition n k').conjugate = Nat.Partition.hookPartition n k := by
    rw [Nat.Partition.conjugate_hookPartition (by omega : k' < n)]
    congr 1
    omega
  have hmain1 := isUnisingular_spechtModuleℂ_hookPartition_of_le_half hn hk'2 hk'n
  rw [isUnisingular_iff_hasEigenvalue]
  intro σ
  rw [← hconj]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hpos_sign | hneg_sign
  · rw [← hasEigenvalue_conjugate_of_even _ hpos_sign]
    exact (isUnisingular_iff_hasEigenvalue _).mp hmain1 σ
  · rw [hasEigenvalue_one_iff_neg_one_conjugate_of_odd _ hneg_sign,
      Nat.Partition.conjugate_conjugate,
      hasEigenvalue_spechtModuleℂ_hookPartition_iff (by omega) (by omega) σ (-1)]
    have hstd_eq : stdEigenvalues σ.partition = stdEigenvalues (permPartition σ) := by
      simp only [stdEigenvalues_def, parts_permPartition]
    rw [hstd_eq]
    have heven_odd : Odd (evenPartCount (permPartition σ)) := by
      rw [evenPartCount_def, parts_permPartition, ← evenPartCount_def]
      exact (sign_perm_eq_neg_one_iff_odd_evenPartCount σ).mp hneg_sign
    have hev_pos : 1 ≤ evenPartCount (permPartition σ) := heven_odd.pos
    by_cases hcyc : (permPartition σ).parts = {n}
    · have heven_n : Even n := by
        by_contra hodd
        have hn_odd : Odd n := Nat.not_even_iff_odd.mp hodd
        have hsign : Equiv.Perm.sign σ = 1 := by
          rw [sign_perm_eq_neg_one_pow_evenPartCount, evenPartCount_def,
            ← parts_permPartition, hcyc, Multiset.filter_singleton,
            ite_eq_right (Nat.not_even_iff_odd.mpr hn_odd)]
          simp
        rw [hneg_sign] at hsign
        exact absurd hsign (by decide)
      exact exists_submultiset_prod_neg_one_of_parts_eq_singleton heven_n hk'2 hk'n hcyc
    · have hpos := parts_card_pos (by omega) σ
      have hnot1 : σ.partition.parts.card ≠ 1 := by
        intro h1
        apply hcyc
        rw [parts_permPartition]
        exact (parts_card_eq_one_iff_eq_singleton (by omega) σ).mp h1
      have hcard2 : 2 ≤ (permPartition σ).parts.card := by
        rw [parts_permPartition]; omega
      have hbound :=
        ones_add_two_pairs_ge_of_two_le_parts (by omega : 1 ≤ n) hk'n (μ := permPartition σ)
      obtain ⟨s₀, hs₀_le, hs₀_card, hs₀_prod⟩ := exists_submultiset_ones_pairs_prod_one
        (by omega : 1 ≤ (permPartition σ).parts.card - 1) (allPartPairs (permPartition σ))
        (allPartPairs_prod_eq_one (permPartition σ)) (le_trans (Nat.sub_le k' 1) hbound)
      refine ⟨(-1 : ℂ) ::ₘ s₀, ?_, ?_, ?_⟩
      · rw [stdEigenvalues_eq_decomp]
        have hneg1_le : ({-1} : Multiset ℂ) ≤
            Multiset.replicate (evenPartCount (permPartition σ)) (-1) := by
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hev_pos
          rw [hd, add_comm 1 d, Multiset.replicate_add, Multiset.replicate_one]
          exact Multiset.le_add_left _ _
        rw [← Multiset.singleton_add]
        have hsum_le := add_le_add hs₀_le hneg1_le
        calc ({-1} : Multiset ℂ) + s₀
            = s₀ + ({-1} : Multiset ℂ) := add_comm _ _
          _ ≤ (Multiset.replicate ((permPartition σ).parts.card - 1) 1 +
                ((allPartPairs (permPartition σ)).bind fun p ↦ {p.1, p.2})) +
              Multiset.replicate (evenPartCount (permPartition σ)) (-1) := hsum_le
          _ = Multiset.replicate ((permPartition σ).parts.card - 1) 1 +
                Multiset.replicate (evenPartCount (permPartition σ)) (-1) +
                ((allPartPairs (permPartition σ)).bind fun p ↦ {p.1, p.2}) := by
              rw [add_assoc, add_comm ((allPartPairs (permPartition σ)).bind _), ← add_assoc]
      · rw [Multiset.card_cons, hs₀_card]
        omega
      · rw [Multiset.prod_cons, hs₀_prod, mul_one]

/-- Main theorem (`arXiv:2406.16558`, Theorem 1.2 / `mainthm`): for every integer `n ≥ 5`:
1. `S^{(n-1, 1)}` is not unisingular;
2. `S^{(n-k, 1^k)}` is unisingular for all `2 ≤ k ≤ n - 3`;
3. `S^{(2, 1^{n-2})}` is unisingular if and only if `n` is even. -/
theorem mainthm_gammaShaped {n : ℕ} (hn : 5 ≤ n) :
    ¬ IsUnisingular (TauCeti.spechtModuleℂ (Nat.Partition.hookPartition n 1)) ∧
      (∀ k : ℕ, 2 ≤ k → k ≤ n - 3 →
        IsUnisingular (TauCeti.spechtModuleℂ (Nat.Partition.hookPartition n k))) ∧
      (IsUnisingular (TauCeti.spechtModuleℂ (Nat.Partition.hookPartition n (n - 2))) ↔ Even n) := by
  refine ⟨not_isUnisingular_spechtModuleℂ_hookPartition_one (by omega), ?_,
    isUnisingular_spechtModuleℂ_two_ones_iff (by omega)⟩
  intro k hk2 hkn3
  rcases le_or_gt (2 * k) (n - 1) with hle | hgt
  · exact isUnisingular_spechtModuleℂ_hookPartition_of_le_half hn hk2 hle
  · exact isUnisingular_spechtModuleℂ_hookPartition_of_half_le hn (by omega) hkn3

/-- Unique offending class for `S^{(n-1, 1)}` (`n ≥ 2`, `main.tex:802, 846`): a conjugacy class
`C_μ` lacks eigenvalue `1` on `S^{(n-1, 1)}` if and only if `μ = (n)`. -/
theorem isOffendingClass_hookPartition_one_iff {n : ℕ} (hn : 2 ≤ n) (μ : n.Partition) :
    IsOffendingClass (Nat.Partition.hookPartition n 1) μ ↔ μ = Nat.Partition.indiscrete n := by
  rw [isOffendingClass_iff_forall]
  constructor
  · intro hall
    obtain ⟨σ, rfl⟩ := exists_perm_permPartition_eq μ
    have hnot := hall σ rfl
    rw [hasEigenvalue_one_spechtModuleℂ_hookPartition_one_iff hn σ] at hnot
    have hpos := parts_card_pos (by omega) σ
    have hcard1 : σ.partition.parts.card = 1 := by omega
    have hsing := (parts_card_eq_one_iff_eq_singleton (by omega) σ).mp hcard1
    apply Nat.Partition.ext
    rw [parts_permPartition, hsing, Nat.Partition.indiscrete_parts (by omega)]
  · rintro rfl σ hσ
    have hsing : σ.partition.parts = {n} := by
      rw [← parts_permPartition, hσ, Nat.Partition.indiscrete_parts (by omega)]
    exact not_hasEigenvalue_one_spechtModuleℂ_hookPartition_one_of_parts_eq_singleton hn hsing

/-- Unique offending class for `S^{(2, 1^{n-2})}` when `n ≥ 3` is odd (`main.tex:803`): a
conjugacy class `C_μ` lacks eigenvalue `1` on `S^{(2, 1^{n-2})}` if and only if `μ = (n)`. -/
theorem isOffendingClass_two_ones_iff_of_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n)
    (μ : n.Partition) :
    IsOffendingClass (Nat.Partition.hookPartition n (n - 2)) μ ↔
      μ = Nat.Partition.indiscrete n := by
  rw [isOffendingClass_iff_forall]
  constructor
  · intro hall
    obtain ⟨σ, rfl⟩ := exists_perm_permPartition_eq μ
    have hnot := hall σ rfl
    by_contra hne
    have hsing_not : σ.partition.parts ≠ {n} := fun hs ↦
      hne (Nat.Partition.ext (by
        rw [parts_permPartition, hs, Nat.Partition.indiscrete_parts (by omega)]))
    have hpos := parts_card_pos (by omega) σ
    have hcard2 : 2 ≤ σ.partition.parts.card := by
      by_contra hlt
      exact hsing_not ((parts_card_eq_one_iff_eq_singleton (by omega) σ).mp (by omega))
    apply hnot
    rw [← conjugate_hookPartition_one (by omega)]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hpos_s | hneg_s
    · rw [← hasEigenvalue_conjugate_of_even _ hpos_s]
      exact hasEigenvalue_one_spechtModuleℂ_hookPartition_one_of_not_cycle (by omega) hcard2
    · rw [hasEigenvalue_one_iff_neg_one_conjugate_of_odd _ hneg_s,
        Nat.Partition.conjugate_conjugate]
      have hev_odd : Odd (evenPartCount σ.partition) :=
        (sign_perm_eq_neg_one_iff_odd_evenPartCount σ).mp hneg_s
      rw [Module.End.hasEigenvalue_iff_isRoot_charpoly,
        ← Polynomial.rootMultiplicity_pos (LinearMap.charpoly_monic _).ne_zero,
        rootMultiplicity_neg_one_charpoly_spechtModuleℂ_hookPartition_one (by omega) σ]
      exact hev_odd.pos
  · rintro rfl σ hσ
    have hsing : σ.partition.parts = {n} := by
      rw [← parts_permPartition, hσ, Nat.Partition.indiscrete_parts (by omega)]
    have hsign : Equiv.Perm.sign σ = 1 := by
      rw [sign_perm_eq_neg_one_pow_evenPartCount, evenPartCount_def, hsing,
        Multiset.filter_singleton, ite_eq_right (Nat.not_even_iff_odd.mpr hodd)]
      simp
    rw [← conjugate_hookPartition_one (by omega), ← hasEigenvalue_conjugate_of_even _ hsign]
    exact not_hasEigenvalue_one_spechtModuleℂ_hookPartition_one_of_parts_eq_singleton
      (by omega) hsing

end MainTheorems

end Papers.arxiv_2406_16558
