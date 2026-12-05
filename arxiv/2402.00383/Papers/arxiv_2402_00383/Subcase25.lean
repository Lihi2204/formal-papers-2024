module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gang Chen, Jiawei He, Zhiman Wu, "Schur
   rings over free Abelian group of rank two", arXiv:2402.00383,
   https://arxiv.org/abs/2402.00383, DOI: https://doi.org/10.1016/j.jalgebra.2024.07.042.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_00383.Defs

import Papers.arxiv_2402_00383.BasicSetB
import Mathlib.Algebra.Group.Pointwise.Finset.Basic

/-!
# Subcase 2.5: Classification of `typeVII` Schur Rings over `ℤ × ℤ`

This module formalizes Subcase 2.5 of the classification of Schur rings over `Z2 = ℤ × ℤ`
under standard Lean axioms. Assuming `A` acts symmetrically on `⟨a⟩` and the basic set of `b`
is `{b, a^n b, b^{-1}, a^{-n} b^{-1}}` with `n ≠ 0`, we prove that `A = typeVII F n`.
-/

public section

namespace Papers.arxiv_2402_00383

open Algebra (SchurRing)
open Algebra.SchurRing
open scoped Pointwise

section Helpers

variable {F : Type*} [Field F]

/-- The `j`-th power image `{b^j, a^{nj} b^j, b^{-j}, a^{-nj} b^{-j}}` of the basic set `D`. -/
private def Dpow (n j : ℤ) : Finset Z2 :=
  {elem 0 j, elem (n * j) j, elem 0 (-j), elem (-(n * j)) (-j)}

private theorem mem_Dpow_iff (n j : ℤ) (g : Z2) :
    g ∈ Dpow n j ↔
      g = elem 0 j ∨ g = elem (n * j) j ∨ g = elem 0 (-j) ∨ g = elem (-(n * j)) (-j) := by
  simp [Dpow]

private theorem one_ne_two_field [CharZero F] : (1 : F) ≠ 2 := by
  intro h
  rw [← one_add_one_eq_two] at h
  have h' : (1 : F) + 0 = 1 + 1 := by rwa [add_zero]
  exact one_ne_zero (add_left_cancel h').symm

private theorem not_isASubgroup_genB (A : SchurRing F Z2) {n : ℤ} (hn : n ≠ 0)
    (hD : A.basicSet genB = {genB, elem n 1, genB⁻¹, elem (-n) (-1)}) :
    ¬ A.IsASubgroup (Subgroup.zpowers genB) := by
  intro hB
  rw [isASubgroup_def, isASet_def] at hB
  have hsub : (A.basicSet genB : Set Z2) ⊆ Subgroup.zpowers genB :=
    hB genB (Subgroup.mem_zpowers genB)
  have hmem : elem n 1 ∈ A.basicSet genB := by
    rw [hD]
    simp
  have hz : elem n 1 ∈ Subgroup.zpowers genB := hsub hmem
  exact hn ((mem_zpowers_genB_iff n 1).mp hz)

private theorem not_isASubgroup_genB_zpow [CharZero F] (A : SchurRing F Z2) {n : ℤ} (hn : n ≠ 0)
    (hD : A.basicSet genB = {genB, elem n 1, genB⁻¹, elem (-n) (-1)})
    {j : ℤ} (hj : j ≠ 0) :
    ¬ A.IsASubgroup (Subgroup.zpowers (genB ^ j)) :=
  fun h ↦ not_isASubgroup_genB A hn hD (isASubgroup_zpowers_genB_of_zpow A hj h)

private theorem not_singleton_b_zpow [CharZero F] (A : SchurRing F Z2) {n : ℤ} (hn : n ≠ 0)
    (hD : A.basicSet genB = {genB, elem n 1, genB⁻¹, elem (-n) (-1)})
    {j : ℤ} (hj : j ≠ 0) :
    ({elem 0 j} : Finset Z2) ∉ A.basicSets := by
  intro hsing
  have hsub : A.IsASubgroup (Subgroup.zpowers (elem 0 j)) :=
    A.isASubgroup_zpowers_of_singleton hsing
  rw [← genB_zpow j] at hsub
  exact not_isASubgroup_genB_zpow A hn hD hj hsub

private theorem not_isASet_symB_pair [CharZero F] (A : SchurRing F Z2) {n : ℤ} (hn : n ≠ 0)
    (hD : A.basicSet genB = {genB, elem n 1, genB⁻¹, elem (-n) (-1)})
    {j : ℤ} (hj : j ≠ 0) :
    ¬ A.IsASet ({elem 0 j, elem 0 (-j)} : Set Z2) := by
  intro hS
  have hcl : A.IsASubgroup (Subgroup.closure ({elem 0 j, elem 0 (-j)} : Set Z2)) :=
    A.isASubgroup_closure_of_isASet hS
  have heq : Subgroup.closure ({elem 0 j, elem 0 (-j)} : Set Z2) =
      Subgroup.zpowers (genB ^ j) := by
    apply le_antisymm
    · rw [Subgroup.closure_le]
      rintro x (rfl | rfl)
      · rw [← genB_zpow j]
        exact Subgroup.mem_zpowers _
      · have hinv : elem 0 (-j) = (genB ^ j)⁻¹ := by simp [genB_zpow]
        rw [hinv]
        exact Subgroup.inv_mem _ (Subgroup.mem_zpowers _)
    · rw [Subgroup.zpowers_le, genB_zpow]
      exact Subgroup.subset_closure (by simp)
  rw [heq] at hcl
  exact not_isASubgroup_genB_zpow A hn hD hj hcl

private theorem not_singleton_a_zpow (A : SchurRing F Z2)
    (hA : ∀ i : ℤ, A.basicSet (elem i 0) = {elem i 0, elem (-i) 0})
    {k : ℤ} (hk : k ≠ 0) :
    ({elem k 0} : Finset Z2) ∉ A.basicSets := by
  intro hsing
  have hEq : A.basicSet (elem k 0) = {elem k 0} :=
    A.basicSet_eq_of_mem hsing (Finset.mem_singleton_self _)
  rw [hA k] at hEq
  have hmem : elem (-k) 0 ∈ ({elem k 0} : Finset Z2) := by
    rw [← hEq]
    simp
  rw [Finset.mem_singleton, elem_eq_iff] at hmem
  omega

private theorem isASet_symA_finset (A : SchurRing F Z2)
    (hA : ∀ i : ℤ, A.basicSet (elem i 0) = {elem i 0, elem (-i) 0}) (i : ℤ) :
    A.IsASet (({elem i 0, elem (-i) 0} : Finset Z2) : Set Z2) := by
  rw [← hA i]
  exact A.isASet_basicSet (elem i 0)

private theorem symA_mem_of_hA (A : SchurRing F Z2)
    (hA : ∀ i : ℤ, A.basicSet (elem i 0) = {elem i 0, elem (-i) 0}) (i : ℤ) :
    symA F i ∈ A := by
  apply symA_mem A
  have h := isASet_symA_finset A hA i
  simpa using h

private theorem isASet_Dpow [CharZero F] (A : SchurRing F Z2) {n : ℤ}
    (hD : A.basicSet genB = {genB, elem n 1, genB⁻¹, elem (-n) (-1)})
    {j : ℤ} (hj : j ≠ 0) :
    A.IsASet ((Dpow n j : Finset Z2) : Set Z2) := by
  have himg := (isASet_image_zpow_Z2 A hj (A.isASet_basicSet genB)).1
  have heq : (A.basicSet genB).image (fun g : Z2 ↦ g ^ j) = Dpow n j := by
    rw [hD, Dpow]
    ext g
    simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨x, rfl | rfl | rfl | rfl, rfl⟩
      · left; simp [genB_def]
      · right; left; simp [elem_zpow, mul_comm]
      · right; right; left; simp [genB_def]
      · right; right; right
        rw [elem_zpow, elem_eq_iff]
        constructor <;> ring
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨genB, Or.inl rfl, by simp [genB_def]⟩
      · exact ⟨elem n 1, Or.inr (Or.inl rfl), by simp [elem_zpow, mul_comm]⟩
      · exact ⟨genB⁻¹, Or.inr (Or.inr (Or.inl rfl)), by simp [genB_def]⟩
      · refine ⟨elem (-n) (-1), Or.inr (Or.inr (Or.inr rfl)), ?_⟩
        rw [elem_zpow, elem_eq_iff]
        constructor <;> ring
  rwa [heq] at himg

/-- A 4-element `A`-set containing `a` equals `A.basicSet a` once all four singletons and all
three pairs containing `a` are excluded from `A.basicSets`. -/
private theorem basicSet_eq_quad_of_isASet (A : SchurRing F Z2) {a b c d : Z2}
    (hS : A.IsASet (({a, b, c, d} : Finset Z2) : Set Z2))
    (ha_sing : ({a} : Finset Z2) ∉ A.basicSets)
    (hb_sing : ({b} : Finset Z2) ∉ A.basicSets)
    (hc_sing : ({c} : Finset Z2) ∉ A.basicSets)
    (hd_sing : ({d} : Finset Z2) ∉ A.basicSets)
    (hab : ({a, b} : Finset Z2) ∉ A.basicSets)
    (hac : ({a, c} : Finset Z2) ∉ A.basicSets)
    (had : ({a, d} : Finset Z2) ∉ A.basicSets) :
    A.basicSet a = {a, b, c, d} := by
  set B := A.basicSet a
  have haB : a ∈ B := A.mem_basicSet_self a
  have hBmem : B ∈ A.basicSets := A.basicSet_mem a
  have hBsub : B ⊆ {a, b, c, d} := by
    have h := hS a (by simp)
    intro x hx
    exact h hx
  have hDiff : A.IsASet (((({a, b, c, d} : Finset Z2) \ B : Finset Z2) : Set Z2)) := by
    rw [Finset.coe_sdiff]
    exact A.isASet_sdiff hS (A.isASet_basicSet a)
  by_cases hb : b ∈ B <;> by_cases hc : c ∈ B <;> by_cases hd : d ∈ B
  · apply Finset.Subset.antisymm hBsub
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  · exfalso
    apply hd_sing
    apply A.singleton_mem_basicSets_of_isASet
    have hsdiff : ({a, b, c, d} : Finset Z2) \ B = {d} := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, hx⟩
        · exact (hx haB).elim
        · exact (hx hb).elim
        · exact (hx hc).elim
        · rfl
      · rintro rfl
        exact ⟨Or.inr (Or.inr (Or.inr rfl)), hd⟩
    simpa [hsdiff] using hDiff
  · exfalso
    apply hc_sing
    apply A.singleton_mem_basicSets_of_isASet
    have hsdiff : ({a, b, c, d} : Finset Z2) \ B = {c} := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, hx⟩
        · exact (hx haB).elim
        · exact (hx hb).elim
        · rfl
        · exact (hx hd).elim
      · rintro rfl
        exact ⟨Or.inr (Or.inr (Or.inl rfl)), hc⟩
    simpa [hsdiff] using hDiff
  · exfalso
    apply hab
    have hBeq : B = {a, b} := by
      apply Finset.Subset.antisymm
      · intro x hx
        have h' := hBsub hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at h' ⊢
        rcases h' with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact (hc hx).elim
        · exact (hd hx).elim
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
    rwa [← hBeq]
  · exfalso
    apply hb_sing
    apply A.singleton_mem_basicSets_of_isASet
    have hsdiff : ({a, b, c, d} : Finset Z2) \ B = {b} := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, hx⟩
        · exact (hx haB).elim
        · rfl
        · exact (hx hc).elim
        · exact (hx hd).elim
      · rintro rfl
        exact ⟨Or.inr (Or.inl rfl), hb⟩
    simpa [hsdiff] using hDiff
  · exfalso
    apply hac
    have hBeq : B = {a, c} := by
      apply Finset.Subset.antisymm
      · intro x hx
        have h' := hBsub hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at h' ⊢
        rcases h' with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact (hb hx).elim
        · exact Or.inr rfl
        · exact (hd hx).elim
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
    rwa [← hBeq]
  · exfalso
    apply had
    have hBeq : B = {a, d} := by
      apply Finset.Subset.antisymm
      · intro x hx
        have h' := hBsub hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at h' ⊢
        rcases h' with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact (hb hx).elim
        · exact (hc hx).elim
        · exact Or.inr rfl
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
    rwa [← hBeq]
  · exfalso
    apply ha_sing
    have hBeq : B = {a} := by
      apply Finset.Subset.antisymm
      · intro x hx
        have h' := hBsub hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at h' ⊢
        rcases h' with rfl | rfl | rfl | rfl
        · rfl
        · exact (hb hx).elim
        · exact (hc hx).elim
        · exact (hd hx).elim
      · intro x hx
        rw [Finset.mem_singleton] at hx
        subst hx
        exact haB
    rwa [← hBeq]

private theorem not_isASet_pair_nj [CharZero F] (A : SchurRing F Z2) {n : ℤ}
    (hD : A.basicSet genB = {genB, elem n 1, genB⁻¹, elem (-n) (-1)})
    {j : ℤ} (hj : j ≠ 0) :
    ¬ A.IsASet ({elem (n * j) j, elem 0 j} : Set Z2) := by
  intro hPair
  by_cases hj1 : j = 1
  · subst hj1
    let S : Finset Z2 := {elem n 1, elem 0 1}
    have hS : A.IsASet (S : Set Z2) := by
      simpa [S, mul_one] using hPair
    have hne : S.Nonempty := ⟨elem 0 1, by simp [S]⟩
    have hsub : S ⊆ A.basicSet genB := by
      rw [hD]
      intro x hx
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl genB_def.symm
    have hEq : A.basicSet genB = S := A.basicSet_eq_of_isASet_of_subset hS hne hsub
    have hinv : genB⁻¹ ∈ S := by
      rw [← hEq, hD]
      simp
    simp only [S, genB_def, elem_inv, neg_zero, Finset.mem_insert, Finset.mem_singleton,
      elem_eq_iff] at hinv
    omega
  · have hj1' : j - 1 ≠ 0 := sub_ne_zero.mpr hj1
    let P : Finset Z2 := {elem (n * j) j, elem 0 j}
    have hP : A.IsASet (P : Set Z2) := by simpa [P] using hPair
    have hDj1 : A.IsASet ((Dpow n (j - 1) : Finset Z2) : Set Z2) := isASet_Dpow A hD hj1'
    have hProd : A.IsASet (((P * Dpow n (j - 1) : Finset Z2) : Set Z2)) :=
      A.isASet_mul_finset hP hDj1
    let Q : Finset Z2 := (P * Dpow n (j - 1)) ∩ A.basicSet genB
    have hQ : A.IsASet (Q : Set Z2) := by
      rw [Finset.coe_inter]
      exact A.isASet_inter hProd (A.isASet_basicSet genB)
    have hgenB_prod : genB ∈ P * Dpow n (j - 1) := by
      rw [Finset.mem_mul]
      refine ⟨elem 0 j, by simp [P], elem 0 (-(j - 1)), ?_, ?_⟩
      · rw [mem_Dpow_iff]
        exact Or.inr (Or.inr (Or.inl rfl))
      · rw [elem_mul, genB_def, elem_eq_iff]
        constructor <;> omega
    have hQne : Q.Nonempty :=
      ⟨genB, Finset.mem_inter.mpr ⟨hgenB_prod, A.mem_basicSet_self genB⟩⟩
    have hQsub : Q ⊆ A.basicSet genB := Finset.inter_subset_right
    have hEq : A.basicSet genB = Q := A.basicSet_eq_of_isASet_of_subset hQ hQne hQsub
    have hinv : genB⁻¹ ∈ P * Dpow n (j - 1) := by
      have hm : genB⁻¹ ∈ Q := by
        rw [← hEq, hD]
        simp
      exact (Finset.mem_inter.mp hm).1
    rw [Finset.mem_mul] at hinv
    rcases hinv with ⟨p, hp, d, hd, hmul⟩
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
    rw [mem_Dpow_iff] at hd
    rcases hp with rfl | rfl <;> rcases hd with rfl | rfl | rfl | rfl <;>
      · simp only [elem_mul, genB_def, elem_inv, neg_zero, elem_eq_iff] at hmul
        omega

private theorem not_singleton_of_ne [CharZero F] (A : SchurRing F Z2)
    (hA : ∀ i : ℤ, A.basicSet (elem i 0) = {elem i 0, elem (-i) 0})
    {n : ℤ} (hn : n ≠ 0)
    (hD : A.basicSet genB = {genB, elem n 1, genB⁻¹, elem (-n) (-1)})
    {i j : ℤ} (hi : i ≠ 0) (hj : j ≠ 0) (h2i : 2 * i ≠ n * j) :
    ({elem i j} : Finset Z2) ∉ A.basicSets := by
  intro hsing
  have hS1 : A.IsASet (({elem i j} : Finset Z2) : Set Z2) := A.isASet_of_mem_basicSets hsing
  have hS2 : A.IsASet (({elem i 0, elem (-i) 0} : Finset Z2) : Set Z2) :=
    isASet_symA_finset A hA i
  have hProd : A.IsASet (((({elem i j} : Finset Z2) * {elem i 0, elem (-i) 0} : Finset Z2) :
      Set Z2)) := A.isASet_mul_finset hS1 hS2
  have hInter : A.IsASet
      (((((({elem i j} : Finset Z2) * {elem i 0, elem (-i) 0}) ∩ Dpow n j : Finset Z2) :
        Set Z2))) := by
    rw [Finset.coe_inter]
    exact A.isASet_inter hProd (isASet_Dpow A hD hj)
  have heq : (({elem i j} : Finset Z2) * {elem i 0, elem (-i) 0}) ∩ Dpow n j = {elem 0 j} := by
    ext g
    simp only [Finset.mem_inter, Finset.mem_mul, Finset.mem_singleton, Finset.mem_insert,
      mem_Dpow_iff]
    constructor
    · rintro ⟨⟨_, rfl, y, rfl | rfl, rfl⟩, hg⟩
      · rcases hg with h | h | h | h <;>
          · simp only [elem_mul, add_zero, elem_eq_iff] at h
            omega
      · simp
    · rintro rfl
      refine ⟨⟨elem i j, rfl, elem (-i) 0, Or.inr rfl, ?_⟩, Or.inl rfl⟩
      simp
  rw [heq] at hInter
  exact not_singleton_b_zpow A hn hD hj
    (A.singleton_mem_basicSets_of_isASet (by simpa using hInter))

private theorem not_cross_pair [CharZero F] (A : SchurRing F Z2)
    (hA : ∀ i : ℤ, A.basicSet (elem i 0) = {elem i 0, elem (-i) 0})
    {n i j : ℤ} (hj : j ≠ 0) (h2i : 2 * i ≠ n * j) :
    ({elem i j, elem (i - n * j) (-j)} : Finset Z2) ∉ A.basicSets := by
  intro hmem
  set g₁ := elem i j
  set g₂ := elem (i - n * j) (-j)
  have hne : g₁ ≠ g₂ := by
    intro h
    simp only [g₁, g₂, elem_eq_iff] at h
    omega
  have hsq_mem : simpleQuantity F ({g₁, g₂} : Finset Z2) ∈ A :=
    A.simpleQuantity_mem_of_mem_basicSets hmem
  set α : MonoidAlgebra F Z2 := MonoidAlgebra.single g₁ 1 + MonoidAlgebra.single g₂ 1
  have hα : α ∈ A := by
    have hsq : simpleQuantity F ({g₁, g₂} : Finset Z2) = α := by
      rw [simpleQuantity_def, Finset.sum_pair hne]
    rwa [hsq] at hsq_mem
  have hα2 : α * α ∈ A := A.mul_mem hα hα
  have hexp : α * α =
      MonoidAlgebra.single (elem (2 * i) (2 * j)) (1 : F) +
      MonoidAlgebra.single (elem (2 * i - 2 * (n * j)) (-2 * j)) 1 +
      MonoidAlgebra.single (elem (2 * i - n * j) 0) 2 := by
    have h11 : g₁ * g₁ = elem (2 * i) (2 * j) := by
      simp only [g₁, elem_mul, elem_eq_iff]
      constructor <;> ring
    have h22 : g₂ * g₂ = elem (2 * i - 2 * (n * j)) (-2 * j) := by
      simp only [g₂, elem_mul, elem_eq_iff]
      constructor <;> ring
    have h12 : g₁ * g₂ = elem (2 * i - n * j) 0 := by
      simp only [g₁, g₂, elem_mul, elem_eq_iff]
      constructor <;> ring
    have h21 : g₂ * g₁ = elem (2 * i - n * j) 0 := by
      simp only [g₁, g₂, elem_mul, elem_eq_iff]
      constructor <;> ring
    have hsum : MonoidAlgebra.single (elem (2 * i - n * j) 0) (1 : F) +
        MonoidAlgebra.single (elem (2 * i - n * j) 0) 1 =
        MonoidAlgebra.single (elem (2 * i - n * j) 0) 2 := by
      rw [← MonoidAlgebra.single_add, one_add_one_eq_two]
    rw [← hsum]
    simp only [α, add_mul, mul_add, MonoidAlgebra.single_mul_single, mul_one, h11, h12, h21, h22]
    abel
  have hset : A.IsASet {g : Z2 | (α * α).coeff g = (2 : F)} :=
    A.isASet_coeff_eq hα2 two_ne_zero
  have hcoeff : {g : Z2 | (α * α).coeff g = (2 : F)} = {elem (2 * i - n * j) 0} := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, hexp, MonoidAlgebra.coeff_add,
      MonoidAlgebra.coeff_single, Finsupp.add_apply, Finsupp.single_apply]
    by_cases h0 : elem (2 * i - n * j) 0 = g
    · subst h0
      have h1 : elem (2 * i) (2 * j) ≠ elem (2 * i - n * j) 0 := by
        intro h; rw [elem_eq_iff] at h; omega
      have h2 : elem (2 * i - 2 * (n * j)) (-2 * j) ≠ elem (2 * i - n * j) 0 := by
        intro h; rw [elem_eq_iff] at h; omega
      simp only [h1, h2, ↓reduceIte, zero_add]
    · have h0' : g ≠ elem (2 * i - n * j) 0 := fun h ↦ h0 h.symm
      simp only [h0, h0', ↓reduceIte, add_zero, iff_false]
      by_cases h1 : elem (2 * i) (2 * j) = g
      · subst h1
        have h2 : elem (2 * i - 2 * (n * j)) (-2 * j) ≠ elem (2 * i) (2 * j) := by
          intro h; rw [elem_eq_iff] at h; omega
        simp only [h2, ↓reduceIte, add_zero]
        exact one_ne_two_field
      · by_cases h2 : elem (2 * i - 2 * (n * j)) (-2 * j) = g
        · subst h2
          simp only [h1, ↓reduceIte, zero_add]
          exact one_ne_two_field
        · simp only [h1, h2, ↓reduceIte, add_zero]
          exact (two_ne_zero (α := F)).symm
  rw [hcoeff] at hset
  exact not_singleton_a_zpow A hA (sub_ne_zero.mpr h2i) (A.singleton_mem_basicSets_of_isASet hset)

end Helpers

/-! ### Main Results for Subcase 2.5 -/

section Subcase25

variable {F : Type*} [Field F] [CharZero F]

/-- When `j ≠ 0` and `2 * i = n * j`, the basic set of `a^i b^j` is
`{a^i b^j, a^{-i} b^{-j}}`. -/
theorem subcase_2_5_basicSet_of_two_mul_eq (A : SchurRing F Z2)
    (hA : ∀ i : ℤ, A.basicSet (elem i 0) = {elem i 0, elem (-i) 0})
    {n : ℤ} (hn : n ≠ 0)
    (hD : A.basicSet genB = {genB, elem n 1, genB⁻¹, elem (-n) (-1)})
    {i j : ℤ} (hj : j ≠ 0) (h2i : 2 * i = n * j) :
    A.basicSet (elem i j) = {elem i j, elem (-i) (-j)} := by
  have hi : i ≠ 0 := by
    intro h0
    have hnj : n * j = 0 := by omega
    exact (mul_ne_zero hn hj) hnj
  have hu : simpleQuantity F (Dpow n j) ∈ A :=
    (A.isASet_finset_iff_simpleQuantity_mem _).mp (isASet_Dpow A hD hj)
  have hx : simpleQuantity F (Dpow n j) * symA F i ∈ A :=
    A.mul_mem hu (symA_mem_of_hA A hA i)
  have hu_exp : simpleQuantity F (Dpow n j) =
      MonoidAlgebra.single (elem 0 j) (1 : F) +
      MonoidAlgebra.single (elem (2 * i) j) 1 +
      MonoidAlgebra.single (elem 0 (-j)) 1 +
      MonoidAlgebra.single (elem (-(2 * i)) (-j)) 1 := by
    have hDpow_eq : Dpow n j = {elem 0 j, elem (2 * i) j, elem 0 (-j), elem (-(2 * i)) (-j)} := by
      simp [Dpow, h2i]
    rw [hDpow_eq, simpleQuantity_def]
    have h1 : elem 0 j ∉ ({elem (2 * i) j, elem 0 (-j), elem (-(2 * i)) (-j)} : Finset Z2) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, elem_eq_iff]; omega
    have h2 : elem (2 * i) j ∉ ({elem 0 (-j), elem (-(2 * i)) (-j)} : Finset Z2) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, elem_eq_iff]; omega
    have h3 : elem 0 (-j) ∉ ({elem (-(2 * i)) (-j)} : Finset Z2) := by
      simp only [Finset.mem_singleton, elem_eq_iff]; omega
    rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3, Finset.sum_singleton]
    abel
  have hx_exp : simpleQuantity F (Dpow n j) * symA F i =
      MonoidAlgebra.single (elem (3 * i) j) (1 : F) +
      MonoidAlgebra.single (elem (-3 * i) (-j)) 1 +
      MonoidAlgebra.single (elem i (-j)) 1 +
      MonoidAlgebra.single (elem (-i) j) 1 +
      MonoidAlgebra.single (elem i j) 2 +
      MonoidAlgebra.single (elem (-i) (-j)) 2 := by
    rw [hu_exp, symA_def]
    simp only [add_mul, mul_add, MonoidAlgebra.single_mul_single, mul_one, elem_mul,
      add_zero, zero_add]
    have e1 : 2 * i + i = 3 * i := by ring
    have e2 : 2 * i + -i = i := by ring
    have e3 : -(2 * i) + i = -i := by ring
    have e4 : -(2 * i) + -i = -3 * i := by ring
    rw [e1, e2, e3, e4]
    have hsum1 : MonoidAlgebra.single (elem i j) (1 : F) + MonoidAlgebra.single (elem i j) 1 =
        MonoidAlgebra.single (elem i j) 2 := by
      rw [← MonoidAlgebra.single_add, one_add_one_eq_two]
    have hsum2 : MonoidAlgebra.single (elem (-i) (-j)) (1 : F) +
        MonoidAlgebra.single (elem (-i) (-j)) 1 =
        MonoidAlgebra.single (elem (-i) (-j)) 2 := by
      rw [← MonoidAlgebra.single_add, one_add_one_eq_two]
    rw [← hsum1, ← hsum2]
    abel
  have hset : A.IsASet {g : Z2 | (simpleQuantity F (Dpow n j) * symA F i).coeff g = (2 : F)} :=
    A.isASet_coeff_eq hx two_ne_zero
  have hcoeff : {g : Z2 | (simpleQuantity F (Dpow n j) * symA F i).coeff g = (2 : F)} =
      {elem i j, elem (-i) (-j)} := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, hx_exp,
      MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_single, Finsupp.add_apply,
      Finsupp.single_apply]
    by_cases h5 : elem i j = g
    · subst h5
      have h1 : elem (3 * i) j ≠ elem i j := by intro h; rw [elem_eq_iff] at h; omega
      have h2 : elem (-3 * i) (-j) ≠ elem i j := by intro h; rw [elem_eq_iff] at h; omega
      have h3 : elem i (-j) ≠ elem i j := by intro h; rw [elem_eq_iff] at h; omega
      have h4 : elem (-i) j ≠ elem i j := by intro h; rw [elem_eq_iff] at h; omega
      have h6 : elem (-i) (-j) ≠ elem i j := by intro h; rw [elem_eq_iff] at h; omega
      simp only [h1, h2, h3, h4, h6, ↓reduceIte, zero_add, add_zero, true_or]
    · by_cases h6 : elem (-i) (-j) = g
      · subst h6
        have h1 : elem (3 * i) j ≠ elem (-i) (-j) := by intro h; rw [elem_eq_iff] at h; omega
        have h2 : elem (-3 * i) (-j) ≠ elem (-i) (-j) := by intro h; rw [elem_eq_iff] at h; omega
        have h3 : elem i (-j) ≠ elem (-i) (-j) := by intro h; rw [elem_eq_iff] at h; omega
        have h4 : elem (-i) j ≠ elem (-i) (-j) := by intro h; rw [elem_eq_iff] at h; omega
        simp only [h1, h2, h3, h4, h5, ↓reduceIte, zero_add, or_true]
      · have h5' : g ≠ elem i j := fun h ↦ h5 h.symm
        have h6' : g ≠ elem (-i) (-j) := fun h ↦ h6 h.symm
        simp only [h5, h6, h5', h6', ↓reduceIte, add_zero, or_self, iff_false]
        by_cases h1 : elem (3 * i) j = g
        · subst h1
          have h2 : elem (-3 * i) (-j) ≠ elem (3 * i) j := by
            intro h; rw [elem_eq_iff] at h; omega
          have h3 : elem i (-j) ≠ elem (3 * i) j := by intro h; rw [elem_eq_iff] at h; omega
          have h4 : elem (-i) j ≠ elem (3 * i) j := by intro h; rw [elem_eq_iff] at h; omega
          simp only [h2, h3, h4, ↓reduceIte, add_zero]
          exact one_ne_two_field
        · by_cases h2 : elem (-3 * i) (-j) = g
          · subst h2
            have h3 : elem i (-j) ≠ elem (-3 * i) (-j) := by
              intro h; rw [elem_eq_iff] at h; omega
            have h4 : elem (-i) j ≠ elem (-3 * i) (-j) := by
              intro h; rw [elem_eq_iff] at h; omega
            simp only [h1, h3, h4, ↓reduceIte, zero_add, add_zero]
            exact one_ne_two_field
          · by_cases h3 : elem i (-j) = g
            · subst h3
              have h4 : elem (-i) j ≠ elem i (-j) := by intro h; rw [elem_eq_iff] at h; omega
              simp only [h1, h2, h4, ↓reduceIte, zero_add, add_zero]
              exact one_ne_two_field
            · by_cases h4 : elem (-i) j = g
              · subst h4
                simp only [h1, h2, h3, ↓reduceIte, zero_add]
                exact one_ne_two_field
              · simp only [h1, h2, h3, h4, ↓reduceIte, add_zero]
                exact (two_ne_zero (α := F)).symm
  rw [hcoeff] at hset
  have hsub : A.basicSet (elem i j) ⊆ {elem i j, elem (-i) (-j)} := by
    intro x hx
    have h := hset (elem i j) (Or.inl rfl) hx
    simpa using h
  by_cases hmem : elem (-i) (-j) ∈ A.basicSet (elem i j)
  · apply Finset.Subset.antisymm hsub
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact A.mem_basicSet_self _
    · exact hmem
  · exfalso
    have hsing : A.basicSet (elem i j) = {elem i j} := by
      apply Finset.Subset.antisymm
      · intro x hx
        have h' := hsub hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at h' ⊢
        rcases h' with rfl | rfl
        · rfl
        · exact (hmem hx).elim
      · intro x hx
        rw [Finset.mem_singleton] at hx
        subst hx
        exact A.mem_basicSet_self _
    have hS1 : A.IsASet (({elem i j} : Finset Z2) : Set Z2) := by
      rw [← hsing]
      exact A.isASet_basicSet _
    have hProd : A.IsASet (((({elem i j} : Finset Z2) * {elem i 0, elem (-i) 0} : Finset Z2) :
        Set Z2)) := A.isASet_mul_finset hS1 (isASet_symA_finset A hA i)
    have hProd_eq : (({elem i j} : Finset Z2) * {elem i 0, elem (-i) 0} : Finset Z2) =
        {elem (n * j) j, elem 0 j} := by
      ext g
      simp only [Finset.mem_mul, Finset.mem_singleton, Finset.mem_insert]
      constructor
      · rintro ⟨_, rfl, y, rfl | rfl, rfl⟩
        · left
          simp only [elem_mul, add_zero, elem_eq_iff, and_true]
          omega
        · right; simp
      · rintro (rfl | rfl)
        · refine ⟨elem i j, rfl, elem i 0, Or.inl rfl, ?_⟩
          simp only [elem_mul, add_zero, elem_eq_iff, and_true]
          omega
        · refine ⟨elem i j, rfl, elem (-i) 0, Or.inr rfl, ?_⟩
          simp
    rw [hProd_eq] at hProd
    exact not_isASet_pair_nj A hD hj (by simpa using hProd)

/-- For every nonzero `j`, the basic set of `b^j` in Subcase 2.5 is
`D^{(j)} = {b^j, a^{nj} b^j, b^{-j}, a^{-nj} b^{-j}}`. -/
theorem subcase_2_5_basicSet_zero (A : SchurRing F Z2)
    (hA : ∀ i : ℤ, A.basicSet (elem i 0) = {elem i 0, elem (-i) 0})
    {n : ℤ} (hn : n ≠ 0)
    (hD : A.basicSet genB = {genB, elem n 1, genB⁻¹, elem (-n) (-1)})
    {j : ℤ} (hj : j ≠ 0) :
    A.basicSet (elem 0 j) = {elem 0 j, elem (n * j) j, elem 0 (-j), elem (-(n * j)) (-j)} := by
  have hnj : n * j ≠ 0 := mul_ne_zero hn hj
  have h2nj : 2 * (n * j) ≠ n * j := by omega
  apply basicSet_eq_quad_of_isASet A (isASet_Dpow A hD hj)
  · exact not_singleton_b_zpow A hn hD hj
  · exact not_singleton_of_ne A hA hn hD hnj hj h2nj
  · exact not_singleton_b_zpow A hn hD (neg_ne_zero.mpr hj)
  · have h := not_singleton_of_ne A hA hn hD (neg_ne_zero.mpr hnj) (neg_ne_zero.mpr hj)
      (by rw [mul_neg, mul_neg]; omega)
    simpa [mul_neg] using h
  · intro hpair
    have hS : A.IsASet ({elem (n * j) j, elem 0 j} : Set Z2) := by
      have h := A.isASet_of_mem_basicSets hpair
      have hcomm : ({elem 0 j, elem (n * j) j} : Set Z2) = {elem (n * j) j, elem 0 j} :=
        Set.pair_comm _ _
      simpa [hcomm] using h
    exact not_isASet_pair_nj A hD hj hS
  · intro hpair
    exact not_isASet_symB_pair A hn hD hj (by simpa using A.isASet_of_mem_basicSets hpair)
  · have h := not_cross_pair A hA (n := n) (i := 0) hj (by omega)
    simpa using h

/-- Claim 4 of Subcase 2.5: if `i ≠ 0`, `j ≠ 0`, and `2 * i ≠ n * j`, then
`{a^i b^j, a^{-i} b^{-j}}` is not a basic set of `A`. -/
theorem claim4_not_inv_pair (A : SchurRing F Z2)
    (hA : ∀ i : ℤ, A.basicSet (elem i 0) = {elem i 0, elem (-i) 0})
    {n : ℤ} (hn : n ≠ 0)
    (hD : A.basicSet genB = {genB, elem n 1, genB⁻¹, elem (-n) (-1)})
    {i j : ℤ} (hi : i ≠ 0) (hj : j ≠ 0) (h2i : 2 * i ≠ n * j) :
    ({elem i j, elem (-i) (-j)} : Finset Z2) ∉ A.basicSets := by
  intro hmem
  have hV : A.IsASet (((({elem i 0, elem (-i) 0} : Finset Z2) *
      {elem i j, elem (-i) (-j)} : Finset Z2) : Set Z2)) :=
    A.isASet_mul_finset (isASet_symA_finset A hA i) (A.isASet_of_mem_basicSets hmem)
  have hInter : A.IsASet (((((({elem i 0, elem (-i) 0} : Finset Z2) *
      {elem i j, elem (-i) (-j)}) ∩ Dpow n j : Finset Z2) : Set Z2))) := by
    rw [Finset.coe_inter]
    exact A.isASet_inter hV (isASet_Dpow A hD hj)
  have heq : (({elem i 0, elem (-i) 0} : Finset Z2) * {elem i j, elem (-i) (-j)}) ∩ Dpow n j =
      {elem 0 j, elem 0 (-j)} := by
    ext g
    simp only [Finset.mem_inter, Finset.mem_mul, Finset.mem_insert, Finset.mem_singleton,
      mem_Dpow_iff]
    constructor
    · rintro ⟨⟨x, rfl | rfl, y, rfl | rfl, rfl⟩, hg⟩
      · rcases hg with h | h | h | h <;>
          · simp only [elem_mul, zero_add, elem_eq_iff] at h
            omega
      · right; simp
      · left; simp
      · rcases hg with h | h | h | h <;>
          · simp only [elem_mul, zero_add, elem_eq_iff] at h
            omega
    · rintro (rfl | rfl)
      · exact ⟨⟨elem (-i) 0, Or.inr rfl, elem i j, Or.inl rfl, by simp⟩, Or.inl rfl⟩
      · exact ⟨⟨elem i 0, Or.inl rfl, elem (-i) (-j), Or.inr rfl, by simp⟩,
          Or.inr (Or.inr (Or.inl rfl))⟩
  rw [heq] at hInter
  exact not_isASet_symB_pair A hn hD hj (by simpa using hInter)

/-- Claim 5 of Subcase 2.5: if `i ≠ 0`, `j ≠ 0`, and `2 * i ≠ n * j`, then
`{a^i b^j, a^{nj - i} b^j}` is not a basic set of `A`. -/
theorem claim5_not_refl_pair (A : SchurRing F Z2)
    (hA : ∀ i : ℤ, A.basicSet (elem i 0) = {elem i 0, elem (-i) 0})
    {n : ℤ}
    (hD : A.basicSet genB = {genB, elem n 1, genB⁻¹, elem (-n) (-1)})
    {i j : ℤ} (hi : i ≠ 0) (hj : j ≠ 0) (h2i : 2 * i ≠ n * j) :
    ({elem i j, elem (n * j - i) j} : Finset Z2) ∉ A.basicSets := by
  intro hmem
  have hW : A.IsASet (((({elem i 0, elem (-i) 0} : Finset Z2) *
      {elem i j, elem (n * j - i) j} : Finset Z2) : Set Z2)) :=
    A.isASet_mul_finset (isASet_symA_finset A hA i) (A.isASet_of_mem_basicSets hmem)
  have hInter : A.IsASet (((((({elem i 0, elem (-i) 0} : Finset Z2) *
      {elem i j, elem (n * j - i) j}) ∩ Dpow n j : Finset Z2) : Set Z2))) := by
    rw [Finset.coe_inter]
    exact A.isASet_inter hW (isASet_Dpow A hD hj)
  have heq : (({elem i 0, elem (-i) 0} : Finset Z2) *
      {elem i j, elem (n * j - i) j}) ∩ Dpow n j = {elem (n * j) j, elem 0 j} := by
    ext g
    simp only [Finset.mem_inter, Finset.mem_mul, Finset.mem_insert, Finset.mem_singleton,
      mem_Dpow_iff]
    constructor
    · rintro ⟨⟨x, rfl | rfl, y, rfl | rfl, rfl⟩, hg⟩
      · rcases hg with h | h | h | h <;>
          · simp only [elem_mul, zero_add, elem_eq_iff] at h
            omega
      · left; simp
      · right; simp
      · rcases hg with h | h | h | h <;>
          · simp only [elem_mul, zero_add, elem_eq_iff] at h
            omega
    · rintro (rfl | rfl)
      · exact ⟨⟨elem i 0, Or.inl rfl, elem (n * j - i) j, Or.inr rfl, by simp⟩,
          Or.inr (Or.inl rfl)⟩
      · exact ⟨⟨elem (-i) 0, Or.inr rfl, elem i j, Or.inl rfl, by simp⟩, Or.inl rfl⟩
  rw [heq] at hInter
  exact not_isASet_pair_nj A hD hj (by simpa using hInter)

/-- Claim 6 of Subcase 2.5: if `j ≠ 0` and `2 * i ≠ n * j`, then
`{a^i b^j, a^{i - nj} b^{-j}}` is not a basic set of `A`. -/
theorem claim6_not_cross_pair (A : SchurRing F Z2)
    (hA : ∀ i : ℤ, A.basicSet (elem i 0) = {elem i 0, elem (-i) 0})
    {n i j : ℤ} (hj : j ≠ 0) (h2i : 2 * i ≠ n * j) :
    ({elem i j, elem (i - n * j) (-j)} : Finset Z2) ∉ A.basicSets :=
  not_cross_pair A hA hj h2i

/-- Complete classification for Subcase 2.5: under the standing hypotheses, `A = typeVII F n`. -/
theorem subcase_2_5_classification (A : SchurRing F Z2)
    (hA : ∀ i : ℤ, A.basicSet (elem i 0) = {elem i 0, elem (-i) 0})
    {n : ℤ} (hn : n ≠ 0)
    (hD : A.basicSet genB = {genB, elem n 1, genB⁻¹, elem (-n) (-1)}) :
    A = typeVII F n := by
  apply schurRing_eq_of_forall_basicSet
  intro i j
  rw [typeVII_basicSet]
  by_cases hj : j = 0
  · subst hj
    rw [hA i]
    ext g
    simp only [mul_zero, zero_sub, neg_zero, sub_zero, Finset.mem_insert, Finset.mem_singleton]
    tauto
  · by_cases h2i : 2 * i = n * j
    · rw [subcase_2_5_basicSet_of_two_mul_eq A hA hn hD hj h2i]
      have h1 : n * j - i = i := by omega
      have h2 : i - n * j = -i := by omega
      ext g
      simp only [h1, h2, Finset.mem_insert, Finset.mem_singleton]
      tauto
    · by_cases hi0 : i = 0
      · subst hi0
        rw [subcase_2_5_basicSet_zero A hA hn hD hj]
        simp
      · by_cases hinj : i = n * j
        · subst hinj
          have hmem : elem (n * j) j ∈ A.basicSet (elem 0 j) := by
            rw [subcase_2_5_basicSet_zero A hA hn hD hj]
            simp
          rw [(A.basicSet_eq_iff _ _).mpr hmem,
            subcase_2_5_basicSet_zero A hA hn hD hj]
          ext g
          simp only [sub_self, Finset.mem_insert, Finset.mem_singleton]
          tauto
        · have hX : A.IsASet (((Dpow n j * {elem i 0, elem (-i) 0} : Finset Z2) : Set Z2)) :=
            A.isASet_mul_finset (isASet_Dpow A hD hj) (isASet_symA_finset A hA i)
          have hY : A.IsASet (((Dpow n j *
              {elem (i - n * j) 0, elem (-(i - n * j)) 0} : Finset Z2) : Set Z2)) :=
            A.isASet_mul_finset (isASet_Dpow A hD hj) (isASet_symA_finset A hA (i - n * j))
          have hXY : A.IsASet ((((Dpow n j * {elem i 0, elem (-i) 0}) ∩
              (Dpow n j * {elem (i - n * j) 0, elem (-(i - n * j)) 0}) : Finset Z2) : Set Z2)) := by
            rw [Finset.coe_inter]
            exact A.isASet_inter hX hY
          have hnj : n * j ≠ 0 := mul_ne_zero hn hj
          have hXY_eq : (Dpow n j * {elem i 0, elem (-i) 0}) ∩
              (Dpow n j * {elem (i - n * j) 0, elem (-(i - n * j)) 0}) =
              {elem i j, elem (n * j - i) j, elem (-i) (-j), elem (i - n * j) (-j)} := by
            ext g
            simp only [Finset.mem_inter, Finset.mem_mul, mem_Dpow_iff, Finset.mem_insert,
              Finset.mem_singleton]
            constructor
            · rintro ⟨⟨d₁, hd₁, s₁, hs₁, rfl⟩, ⟨d₂, hd₂, s₂, hs₂, heq⟩⟩
              rcases hd₁ with rfl | rfl | rfl | rfl <;>
                rcases hs₁ with rfl | rfl
              · exact Or.inl (by simp)
              · rcases hd₂ with rfl | rfl | rfl | rfl <;> rcases hs₂ with rfl | rfl <;>
                  · simp only [elem_mul, add_zero, zero_add, elem_eq_iff] at heq; omega
              · rcases hd₂ with rfl | rfl | rfl | rfl <;> rcases hs₂ with rfl | rfl <;>
                  · simp only [elem_mul, add_zero, zero_add, elem_eq_iff] at heq; omega
              · right; left
                simp only [elem_mul, add_zero, elem_eq_iff, and_true]
                ring
              · rcases hd₂ with rfl | rfl | rfl | rfl <;> rcases hs₂ with rfl | rfl <;>
                  · simp only [elem_mul, add_zero, zero_add, elem_eq_iff] at heq; omega
              · right; right; left; simp
              · right; right; right
                simp only [elem_mul, add_zero, elem_eq_iff, and_true]
                ring
              · rcases hd₂ with rfl | rfl | rfl | rfl <;> rcases hs₂ with rfl | rfl <;>
                  · simp only [elem_mul, add_zero, zero_add, elem_eq_iff] at heq; omega
            · rintro (rfl | rfl | rfl | rfl)
              · exact ⟨⟨elem 0 j, Or.inl rfl, elem i 0, Or.inl rfl, by simp⟩,
                  ⟨elem (n * j) j, Or.inr (Or.inl rfl), elem (i - n * j) 0, Or.inl rfl, by simp⟩⟩
              · refine ⟨⟨elem (n * j) j, Or.inr (Or.inl rfl), elem (-i) 0, Or.inr rfl, ?_⟩,
                  ⟨elem 0 j, Or.inl rfl, elem (-(i - n * j)) 0, Or.inr rfl, ?_⟩⟩
                · simp only [elem_mul, add_zero, elem_eq_iff, and_true]; ring
                · simp only [elem_mul, add_zero, zero_add, elem_eq_iff, and_true]; ring
              · refine ⟨⟨elem 0 (-j), Or.inr (Or.inr (Or.inl rfl)), elem (-i) 0, Or.inr rfl,
                    by simp⟩,
                  ⟨elem (-(n * j)) (-j), Or.inr (Or.inr (Or.inr rfl)),
                    elem (-(i - n * j)) 0, Or.inr rfl, ?_⟩⟩
                simp only [elem_mul, add_zero, elem_eq_iff, and_true]; ring
              · refine ⟨⟨elem (-(n * j)) (-j), Or.inr (Or.inr (Or.inr rfl)),
                    elem i 0, Or.inl rfl, ?_⟩,
                  ⟨elem 0 (-j), Or.inr (Or.inr (Or.inl rfl)),
                    elem (i - n * j) 0, Or.inl rfl, by simp⟩⟩
                simp only [elem_mul, add_zero, elem_eq_iff, and_true]; ring
          rw [hXY_eq] at hXY
          apply basicSet_eq_quad_of_isASet A hXY
          · exact not_singleton_of_ne A hA hn hD hi0 hj h2i
          · exact not_singleton_of_ne A hA hn hD (by omega) hj (by omega)
          · exact not_singleton_of_ne A hA hn hD (by omega) (by omega)
              (by rw [mul_neg, mul_neg]; omega)
          · exact not_singleton_of_ne A hA hn hD (by omega) (by omega)
              (by rw [mul_neg]; omega)
          · exact claim5_not_refl_pair A hA hD hi0 hj h2i
          · exact claim4_not_inv_pair A hA hn hD hi0 hj h2i
          · exact claim6_not_cross_pair A hA hj h2i

end Subcase25

end Papers.arxiv_2402_00383
