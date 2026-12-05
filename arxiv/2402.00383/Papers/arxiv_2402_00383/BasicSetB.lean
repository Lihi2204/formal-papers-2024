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
import Mathlib.Algebra.Group.Pointwise.Set.Basic

/-!
# Classification of the Basic Set Containing the Second Generator

This module proves the reduction from an `𝒜`-subgroup `⟨a^k⟩` (`k ≠ 0`) to `⟨a⟩`, establishes the
dichotomy for basic sets on `⟨a⟩` and the restriction of `A.basicSet genB` to the cosets
`b⟨a⟩ ∪ b⁻¹⟨a⟩`, proves Claims 1--3 on the slices of `A.basicSet genB`, and derives the
classification of `A.basicSet genB` (Theorem 3.1) and its corollary in the presence of a singleton
basic set outside `⟨a⟩` (Corollary 3.1).
-/

public section

namespace Papers.arxiv_2402_00383

open Algebra (SchurRing)
open Algebra.SchurRing
open scoped Pointwise

/-! ### Reduction from `⟨a^k⟩` to `⟨a⟩` and Symmetry in the Generators -/

private theorem isOfFinOrder_mk_zpowers_genA_zpow_iff {k : ℤ} (hk : k ≠ 0) (i j : ℤ) :
    IsOfFinOrder (QuotientGroup.mk' (Subgroup.zpowers (genA ^ k)) (elem i j)) ↔ j = 0 := by
  set K := Subgroup.zpowers (genA ^ k)
  constructor
  · intro hfin
    rcases isOfFinOrder_iff_pow_eq_one.mp hfin with ⟨m, hm, hpow⟩
    rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hpow
    have hz : elem i j ^ (m : ℤ) ∈ K := by simpa [zpow_natCast] using hpow
    rw [elem_zpow, mem_zpowers_genA_zpow_iff] at hz
    have hm' : (m : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt hm)
    exact (mul_eq_zero.mp hz.2).resolve_left hm'
  · rintro rfl
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨k.natAbs, Int.natAbs_pos.mpr hk, ?_⟩
    rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    change elem i 0 ^ k.natAbs ∈ K
    have hz : elem i 0 ^ k.natAbs = elem ((k.natAbs : ℤ) * i) 0 := by
      rw [← zpow_natCast, elem_zpow, mul_zero]
    rw [hz, mem_zpowers_genA_zpow_iff]
    exact ⟨dvd_mul_of_dvd_left (Int.dvd_natAbs.mpr dvd_rfl) i, rfl⟩

/-- If `⟨a^k⟩` is an `𝒜`-subgroup for some nonzero `k : ℤ`, then `⟨a⟩` is an `𝒜`-subgroup. -/
theorem isASubgroup_zpowers_genA_of_zpow {F : Type*} [Field F] [CharZero F]
    (A : SchurRing F Z2) {k : ℤ} (hk : k ≠ 0)
    (hA : A.IsASubgroup (Subgroup.zpowers (genA ^ k))) :
    A.IsASubgroup (Subgroup.zpowers genA) := by
  set K := Subgroup.zpowers (genA ^ k)
  set T := A.quotient K hA
  have hexp : ∃ e : ℕ, 0 < e ∧ ∀ q : Z2 ⧸ K, IsOfFinOrder q → q ^ e = 1 := by
    refine ⟨k.natAbs, Int.natAbs_pos.mpr hk, ?_⟩
    intro q hfin
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective K q
    rcases elem_surjective g with ⟨i, j, rfl⟩
    have hj : j = 0 := (isOfFinOrder_mk_zpowers_genA_zpow_iff hk i j).mp hfin
    subst hj
    rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    change elem i 0 ^ k.natAbs ∈ K
    have hz : elem i 0 ^ k.natAbs = elem ((k.natAbs : ℤ) * i) 0 := by
      rw [← zpow_natCast, elem_zpow, mul_zero]
    rw [hz, mem_zpowers_genA_zpow_iff]
    exact ⟨dvd_mul_of_dvd_left (Int.dvd_natAbs.mpr dvd_rfl) i, rfl⟩
  have htor : T.IsASubgroup (CommGroup.torsion (Z2 ⧸ K)) := T.isASubgroup_torsion hexp
  have hcomap : A.IsASubgroup ((CommGroup.torsion (Z2 ⧸ K)).comap (QuotientGroup.mk' K)) :=
    A.isASubgroup_comap_quotient htor
  have hEq : (CommGroup.torsion (Z2 ⧸ K)).comap (QuotientGroup.mk' K) = Subgroup.zpowers genA := by
    ext g
    rcases elem_surjective g with ⟨i, j, rfl⟩
    simp only [Subgroup.mem_comap, CommGroup.mem_torsion, mem_zpowers_genA_iff]
    exact isOfFinOrder_mk_zpowers_genA_zpow_iff hk i j
  rwa [hEq] at hcomap

private theorem prod_swap_elem (i j : ℤ) :
    Prod.swap (elem i j) = elem j i := by
  rw [elem_def, elem_def]
  rfl

/-- If `⟨b^k⟩` is an `𝒜`-subgroup for some nonzero `k : ℤ`, then `⟨b⟩` is an `𝒜`-subgroup. -/
theorem isASubgroup_zpowers_genB_of_zpow {F : Type*} [Field F] [CharZero F]
    (A : SchurRing F Z2) {k : ℤ} (hk : k ≠ 0)
    (hA : A.IsASubgroup (Subgroup.zpowers (genB ^ k))) :
    A.IsASubgroup (Subgroup.zpowers genB) := by
  let e : Z2 ≃* Z2 := MulEquiv.prodComm (M := Z) (N := Z)
  let B : SchurRing F Z2 := SchurRing.mapEquiv e A
  have hB : B.IsASubgroup (Subgroup.zpowers (genA ^ k)) := by
    rw [isASubgroup_def, isASet_def]
    intro g hg x hx
    rcases hg with ⟨m, rfl⟩
    rw [Finset.mem_coe, SchurRing.mapEquiv_basicSet, Finset.mem_map] at hx
    rcases hx with ⟨y, hy, rfl⟩
    have hpre : e.symm ((genA ^ k) ^ m) = (genB ^ k) ^ m := by
      simp [e, prod_swap_elem]
    rw [hpre] at hy
    have hyK : y ∈ Subgroup.zpowers (genB ^ k) :=
      hA _ (show (genB ^ k) ^ m ∈ (Subgroup.zpowers (genB ^ k) : Set Z2) from ⟨m, rfl⟩) hy
    rcases hyK with ⟨r, rfl⟩
    exact ⟨r, by simp [e, prod_swap_elem]⟩
  have hBa : B.IsASubgroup (Subgroup.zpowers genA) :=
    isASubgroup_zpowers_genA_of_zpow B hk hB
  rw [isASubgroup_def, isASet_def]
  intro g hg x hx
  rcases hg with ⟨m, rfl⟩
  have hmem : e x ∈ B.basicSet (e (genB ^ m)) := by
    rw [SchurRing.mapEquiv_basicSet_apply]
    exact Finset.mem_map.mpr ⟨x, hx, rfl⟩
  have hgen : e (genB ^ m) = genA ^ m := by simp [e, prod_swap_elem]
  rw [hgen] at hmem
  have hex : e x ∈ Subgroup.zpowers genA := by
    have hsub := hBa _ (show genA ^ m ∈ (Subgroup.zpowers genA : Set Z2) from ⟨m, rfl⟩)
    exact hsub hmem
  rcases hex with ⟨r, hr⟩
  refine ⟨r, ?_⟩
  have hsymm := congrArg e.symm hr
  simpa [e, prod_swap_elem] using hsymm

/-! ### Basic Sets on `⟨a⟩` and Coset Restriction for `A.basicSet genB` -/

private theorem zpowers_genA_gen :
    Subgroup.zpowers (⟨genA, Subgroup.mem_zpowers genA⟩ : Subgroup.zpowers genA) = ⊤ := by
  ext ⟨x, hx⟩
  simp only [Subgroup.mem_top, iff_true]
  rcases hx with ⟨i, rfl⟩
  exact ⟨i, Subtype.ext (by simp)⟩

private theorem not_isOfFinOrder_genA_sub :
    ¬ IsOfFinOrder (⟨genA, Subgroup.mem_zpowers genA⟩ : Subgroup.zpowers genA) := by
  intro hfin
  rcases isOfFinOrder_iff_pow_eq_one.mp hfin with ⟨n, hn, hpow⟩
  have hval : genA ^ n = 1 := congrArg Subtype.val hpow
  have hne : genA ≠ 1 := by
    intro h
    rw [genA_def, elem_eq_one_iff] at h
    exact one_ne_zero h.1
  exact z2_torsionFree genA hne (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hval⟩)

/-- When `⟨a⟩` is an `𝒜`-subgroup, the basic set of `a` is either `{a}` or `{a, a⁻¹}`. -/
theorem basicSet_genA_dichotomy {F : Type*} [Field F] [CharZero F]
    (A : SchurRing F Z2) (hA : A.IsASubgroup (Subgroup.zpowers genA)) :
    A.basicSet genA = {genA} ∨ A.basicSet genA = {genA, genA⁻¹} := by
  let z : Subgroup.zpowers genA := ⟨genA, Subgroup.mem_zpowers genA⟩
  have hdich := SchurRing.basicSet_zpow_or_inv_of_infiniteCyclic (A.restrict hA)
    zpowers_genA_gen not_isOfFinOrder_genA_sub
  rcases hdich with h1 | h2
  · left
    have hmap := A.restrict_basicSet hA z
    rw [h1] at hmap
    simpa [z] using hmap.symm
  · right
    have hmap := A.restrict_basicSet hA z
    rw [h2] at hmap
    simpa [z] using hmap.symm

/-- If the basic set of `a` is `{a}`, then every `a^i` forms a singleton basic set. -/
theorem basicSet_genA_zpow_singleton {F : Type*} [Field F]
    (A : SchurRing F Z2) (h : A.basicSet genA = {genA}) (i : ℤ) :
    A.basicSet (elem i 0) = {elem i 0} := by
  have hsing : ({genA} : Finset Z2) ∈ A.basicSets := h ▸ A.basicSet_mem genA
  have hpow : ({genA ^ i} : Finset Z2) ∈ A.basicSets :=
    A.singleton_zpow_mem_basicSets hsing i
  rw [genA_zpow] at hpow
  exact A.basicSet_eq_of_mem hpow (Finset.mem_singleton_self _)

private theorem closure_genA_pair :
    Subgroup.closure ({genA, genA⁻¹} : Set Z2) = Subgroup.zpowers genA := by
  rw [Subgroup.zpowers_eq_closure]
  apply le_antisymm
  · rw [Subgroup.closure_le]
    intro x hx
    rcases hx with rfl | rfl
    · exact Subgroup.subset_closure (Set.mem_singleton genA)
    · exact Subgroup.inv_mem _ (Subgroup.subset_closure (Set.mem_singleton genA))
  · exact Subgroup.closure_mono (Set.singleton_subset_iff.mpr (Set.mem_insert genA _))

/-- If the basic set of `a` is `{a, a⁻¹}`, then the basic set of `a^i` is `{a^i, a^{-i}}`. -/
theorem basicSet_genA_zpow_pair {F : Type*} [Field F] [CharZero F]
    (A : SchurRing F Z2) (h : A.basicSet genA = {genA, genA⁻¹}) (i : ℤ) :
    A.basicSet (elem i 0) = {elem i 0, elem (-i) 0} := by
  have hset : A.IsASet ({genA, genA⁻¹} : Set Z2) := by
    have hs := A.isASet_basicSet genA
    rw [h] at hs
    simpa using hs
  have hA : A.IsASubgroup (Subgroup.zpowers genA) := by
    rw [← closure_genA_pair]
    exact A.isASubgroup_closure_of_isASet hset
  let z : Subgroup.zpowers genA := ⟨genA, Subgroup.mem_zpowers genA⟩
  have hz : (A.restrict hA).basicSet z = {z, z⁻¹} := by
    apply Finset.map_injective ⟨Subtype.val, Subtype.val_injective⟩
    rw [A.restrict_basicSet hA z]
    simpa [z] using h
  have hi := SchurRing.basicSet_zpow_eq_pair_of_infiniteCyclic (A.restrict hA)
    zpowers_genA_gen not_isOfFinOrder_genA_sub hz i
  have hmap := A.restrict_basicSet hA (z ^ i)
  rw [hi] at hmap
  have hval : (z ^ i : Subgroup.zpowers genA).1 = elem i 0 := by simp [z]
  have hinv : ((z ^ i)⁻¹ : Subgroup.zpowers genA).1 = elem (-i) 0 := by simp [z]
  rw [hval] at hmap
  simpa [hval, hinv] using hmap.symm

/-- When `⟨a⟩` is an `𝒜`-subgroup, every pair `{a^i, a^{-i}}` is an `𝒜`-set. -/
theorem isASet_genA_pair {F : Type*} [Field F] [CharZero F]
    (A : SchurRing F Z2) (hA : A.IsASubgroup (Subgroup.zpowers genA)) (i : ℤ) :
    A.IsASet ({elem i 0, elem (-i) 0} : Set Z2) := by
  rcases basicSet_genA_dichotomy A hA with h1 | h2
  · have hpos : A.IsASet ({elem i 0} : Set Z2) := by
      have hs := A.isASet_basicSet (elem i 0)
      rw [basicSet_genA_zpow_singleton A h1 i] at hs
      simpa using hs
    have hneg : A.IsASet ({elem (-i) 0} : Set Z2) := by
      have hs := A.isASet_basicSet (elem (-i) 0)
      rw [basicSet_genA_zpow_singleton A h1 (-i)] at hs
      simpa using hs
    have hU := A.isASet_union hpos hneg
    rwa [Set.singleton_union] at hU
  · have hs := A.isASet_basicSet (elem i 0)
    rw [basicSet_genA_zpow_pair A h2 i] at hs
    simpa using hs

/-- When `⟨a⟩` is an `𝒜`-subgroup, every element of `A.basicSet genB` lies in `b⟨a⟩ ∪ b⁻¹⟨a⟩`. -/
theorem basicSet_genB_subset {F : Type*} [Field F] [CharZero F]
    (A : SchurRing F Z2) (hA : A.IsASubgroup (Subgroup.zpowers genA)) :
    ∀ x ∈ A.basicSet genB,
      x.2 = Multiplicative.ofAdd 1 ∨ x.2 = Multiplicative.ofAdd (-1) := by
  classical
  set K := Subgroup.zpowers genA
  set Q := A.quotient K hA
  set q := QuotientGroup.mk' K genB
  have hgen : Subgroup.zpowers q = ⊤ := by
    ext y
    simp only [Subgroup.mem_top, iff_true]
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective K y
    rcases elem_surjective g with ⟨i, j, rfl⟩
    refine ⟨j, ?_⟩
    dsimp only [q]
    rw [← map_zpow, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq]
    have hmul : (genB ^ j)⁻¹ * elem i j = elem i 0 := by
      rw [genB_zpow, elem_inv, elem_mul]
      simp
    rw [hmul, mem_zpowers_genA_iff]
  have hinf : ¬ IsOfFinOrder q := by
    intro hfin
    rcases isOfFinOrder_iff_pow_eq_one.mp hfin with ⟨n, hn, hpow⟩
    dsimp only [q] at hpow
    rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hpow
    have hz : elem 0 (n : ℤ) ∈ K := by
      rwa [← zpow_natCast, genB_zpow] at hpow
    rw [mem_zpowers_genA_iff] at hz
    exact Nat.ne_of_gt hn (Int.natCast_eq_zero.mp hz)
  have hdich := Q.basicSet_zpow_or_inv_of_infiniteCyclic hgen hinf
  intro x hx
  have hmem : QuotientGroup.mk' K x ∈ Q.basicSet q := by
    have hcoe := A.quotient_basicSet_coe K hA genB
    have hmem' : QuotientGroup.mk' K x ∈ (Q.basicSet q : Set (Z2 ⧸ K)) := by
      rw [hcoe]
      exact ⟨x, hx, rfl⟩
    exact hmem'
  have hcases : QuotientGroup.mk' K x = q ∨ QuotientGroup.mk' K x = q⁻¹ := by
    rcases hdich with h1 | h2
    · rw [h1, Finset.mem_singleton] at hmem
      exact Or.inl hmem
    · rw [h2, Finset.mem_insert, Finset.mem_singleton] at hmem
      exact hmem
  rcases elem_surjective x with ⟨i, j, rfl⟩
  simp only [elem_snd, EmbeddingLike.apply_eq_iff_eq]
  rcases hcases with hpos | hneg
  · left
    dsimp only [q] at hpos
    rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq] at hpos
    have hmul : (elem i j)⁻¹ * genB = elem (-i) (1 - j) := by
      rw [genB_def, elem_inv, elem_mul]
      simp [sub_eq_neg_add]
    rw [hmul, mem_zpowers_genA_iff] at hpos
    omega
  · right
    dsimp only [q] at hneg
    rw [← map_inv, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq] at hneg
    have hmul : (elem i j)⁻¹ * genB⁻¹ = elem (-i) (-1 - j) := by
      rw [genB_def, elem_inv, elem_inv, elem_mul]
      simp [sub_eq_neg_add]
    rw [hmul, mem_zpowers_genA_iff] at hneg
    omega

/-! ### Slices of `A.basicSet genB` and Claims 1--3 -/

/-- The `b⟨a⟩`-slice `{i : ℤ | a^i b ∈ D}` of a finite subset `D ⊆ Z2`. -/
def posSlice (D : Finset Z2) : Finset ℤ :=
  (D.filter fun x ↦ x.2 = Multiplicative.ofAdd 1).image (fun x ↦ Multiplicative.toAdd x.1)

/-- The `b⁻¹⟨a⟩`-slice `{j : ℤ | a^j b⁻¹ ∈ D}` of a finite subset `D ⊆ Z2`. -/
def negSlice (D : Finset Z2) : Finset ℤ :=
  (D.filter fun x ↦ x.2 = Multiplicative.ofAdd (-1)).image (fun x ↦ Multiplicative.toAdd x.1)

@[simp]
theorem mem_posSlice {D : Finset Z2} {i : ℤ} : i ∈ posSlice D ↔ elem i 1 ∈ D := by
  simp only [posSlice, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨x, ⟨hxD, hx2⟩, hx1⟩
    have hx : x = elem i 1 := by
      rw [z2_eta x, hx1, hx2, toAdd_ofAdd]
    rwa [← hx]
  · intro h
    exact ⟨elem i 1, ⟨h, elem_snd i 1⟩, by simp⟩

@[simp]
theorem mem_negSlice {D : Finset Z2} {j : ℤ} : j ∈ negSlice D ↔ elem j (-1) ∈ D := by
  simp only [negSlice, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨x, ⟨hxD, hx2⟩, hx1⟩
    have hx : x = elem j (-1) := by
      rw [z2_eta x, hx1, hx2, toAdd_ofAdd]
    rwa [← hx]
  · intro h
    exact ⟨elem j (-1), ⟨h, elem_snd j (-1)⟩, by simp⟩

private theorem slice_card_le_two {F : Type*} [Field F] [CharZero F]
    (A : SchurRing F Z2) (hA : A.IsASubgroup (Subgroup.zpowers genA)) (ε : ℤ) :
    ((A.basicSet genB).filter fun x ↦ x.2 = Multiplicative.ofAdd ε).card ≤ 2 := by
  set D := A.basicSet genB
  set S : Finset ℤ :=
    (D.filter fun x ↦ x.2 = Multiplicative.ofAdd ε).image (fun x ↦ Multiplicative.toAdd x.1)
  have hmemS : ∀ i : ℤ, i ∈ S ↔ elem i ε ∈ D := by
    intro i
    simp only [S, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨x, ⟨hxD, hx2⟩, hx1⟩
      have hx : x = elem i ε := by rw [z2_eta x, hx1, hx2, toAdd_ofAdd]
      rwa [← hx]
    · intro h
      exact ⟨elem i ε, ⟨h, elem_snd i ε⟩, by simp⟩
  have hcard : (D.filter fun x ↦ x.2 = Multiplicative.ofAdd ε).card = S.card := by
    symm
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_filter] at hx hy
    dsimp only at hxy
    rw [z2_eta x, z2_eta y, hx.2, hy.2, hxy]
  rw [hcard]
  by_contra hgt
  push Not at hgt
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  let m₁ := S.min' hne
  let m₂ := S.max' hne
  have hm₁S : m₁ ∈ S := Finset.min'_mem S hne
  have hm₂S : m₂ ∈ S := Finset.max'_mem S hne
  have hex : ∃ m ∈ S, m ≠ m₁ ∧ m ≠ m₂ := by
    by_contra hno
    push Not at hno
    have hsub : S ⊆ {m₁, m₂} := by
      intro m hm
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases h1 : m = m₁
      · exact Or.inl h1
      · exact Or.inr (hno m hm h1)
    have hle : S.card ≤ ({m₁, m₂} : Finset ℤ).card := Finset.card_le_card hsub
    have hle2 : ({m₁, m₂} : Finset ℤ).card ≤ 2 := Finset.card_le_two
    omega
  rcases hex with ⟨m, hmS, hm1, hm2⟩
  have hm_gt : m₁ < m := lt_of_le_of_ne (Finset.min'_le S m hmS) (Ne.symm hm1)
  have hm_lt : m < m₂ := lt_of_le_of_ne (Finset.le_max' S m hmS) hm2
  let d : ℤ := m₂ - m₁
  have hE : A.IsASet ((D : Set Z2) ∩ (({elem d 0, elem (-d) 0} : Set Z2) * (D : Set Z2))) :=
    A.isASet_inter (A.isASet_basicSet genB)
      (A.isASet_mul_set (isASet_genA_pair A hA d) (A.isASet_basicSet genB))
  have hm₁E : elem m₁ ε ∈
      (D : Set Z2) ∩ (({elem d 0, elem (-d) 0} : Set Z2) * (D : Set Z2)) := by
    refine ⟨(hmemS m₁).mp hm₁S, ?_⟩
    refine ⟨elem (-d) 0, Set.mem_insert_of_mem _ rfl, elem m₂ ε, (hmemS m₂).mp hm₂S, ?_⟩
    dsimp only
    rw [elem_mul, elem_eq_iff]
    exact ⟨by dsimp only [d]; omega, zero_add ε⟩
  have hsubE : (D : Set Z2) ⊆
      (D : Set Z2) ∩ (({elem d 0, elem (-d) 0} : Set Z2) * (D : Set Z2)) := by
    have hEq : A.basicSet (elem m₁ ε) = D :=
      A.basicSet_eq_of_mem (A.basicSet_mem genB) ((hmemS m₁).mp hm₁S)
    have hsub := hE (elem m₁ ε) hm₁E
    rwa [hEq] at hsub
  have hmE := hsubE ((hmemS m).mp hmS)
  rcases hmE.2 with ⟨u, hu, v, hv, huv⟩
  rcases elem_surjective v with ⟨r, s, rfl⟩
  dsimp only at huv
  rcases hu with rfl | rfl
  · rw [elem_mul, elem_eq_iff] at huv
    have hs : s = ε := (zero_add s).symm.trans huv.2
    have hrS : r ∈ S := (hmemS r).mpr (hs ▸ hv)
    have hle : m₁ ≤ r := Finset.min'_le S r hrS
    dsimp only [d] at huv
    omega
  · rw [elem_mul, elem_eq_iff] at huv
    have hs : s = ε := (zero_add s).symm.trans huv.2
    have hrS : r ∈ S := (hmemS r).mpr (hs ▸ hv)
    have hle : r ≤ m₂ := Finset.le_max' S r hrS
    dsimp only [d] at huv
    omega

/-- Claim 1: both `b⟨a⟩`- and `b⁻¹⟨a⟩`-slices of `A.basicSet genB` have cardinality at most `2`. -/
theorem claim1_slice_card_le_two {F : Type*} [Field F] [CharZero F]
    (A : SchurRing F Z2) (hA : A.IsASubgroup (Subgroup.zpowers genA)) :
    (posSlice (A.basicSet genB)).card ≤ 2 ∧ (negSlice (A.basicSet genB)).card ≤ 2 := by
  constructor
  · have hcard : (posSlice (A.basicSet genB)).card ≤
        ((A.basicSet genB).filter fun x ↦ x.2 = Multiplicative.ofAdd 1).card :=
      Finset.card_image_le
    exact hcard.trans (slice_card_le_two A hA 1)
  · have hcard : (negSlice (A.basicSet genB)).card ≤
        ((A.basicSet genB).filter fun x ↦ x.2 = Multiplicative.ofAdd (-1)).card :=
      Finset.card_image_le
    exact hcard.trans (slice_card_le_two A hA (-1))

private theorem coeff_single_one_mul_simpleQuantity {F : Type*} [Semiring F]
    (g : Z2) (D : Finset Z2) (h : Z2) :
    (MonoidAlgebra.single g (1 : F) * simpleQuantity F D).coeff h =
      if g⁻¹ * h ∈ D then (1 : F) else 0 := by
  rw [← simpleQuantity_singleton, simpleQuantity_mul_coeff]
  have hfilt : (({g} : Finset Z2) ×ˢ D).filter (fun p ↦ p.1 * p.2 = h) =
      if g⁻¹ * h ∈ D then {(g, g⁻¹ * h)} else ∅ := by
    ext ⟨u, v⟩
    split_ifs with hmem
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨rfl, _⟩, huv⟩
        exact ⟨rfl, eq_inv_mul_of_mul_eq huv⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨⟨rfl, hmem⟩, mul_inv_cancel_left _ h⟩
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton,
        Finset.notMem_empty, iff_false, not_and]
      rintro ⟨rfl, hv⟩ huv
      exact hmem (eq_inv_mul_of_mul_eq huv ▸ hv)
  rw [hfilt]
  split_ifs <;> simp

private theorem coeff_symA_mul_simpleQuantity {F : Type*} [Semiring F]
    (k : ℤ) (D : Finset Z2) (x y : ℤ) :
    (symA F k * simpleQuantity F D).coeff (elem x y) =
      (if elem (x - k) y ∈ D then (1 : F) else 0) +
      (if elem (x + k) y ∈ D then (1 : F) else 0) := by
  rw [symA_def, add_mul, MonoidAlgebra.coeff_add, Finsupp.add_apply,
    coeff_single_one_mul_simpleQuantity, coeff_single_one_mul_simpleQuantity]
  have h1 : (elem k 0)⁻¹ * elem x y = elem (x - k) y := by
    rw [elem_inv, elem_mul, elem_eq_iff]
    exact ⟨by ring, by ring⟩
  have h2 : (elem (-k) 0)⁻¹ * elem x y = elem (x + k) y := by
    rw [elem_inv, elem_mul, elem_eq_iff]
    exact ⟨by ring, by ring⟩
  rw [h1, h2]

private theorem posSlice_card_eq_negSlice_card_of_dual {D : Finset Z2} (h : D = dual D) :
    (posSlice D).card = (negSlice D).card := by
  have hmap : posSlice D = (negSlice D).image (fun j : ℤ ↦ -j) := by
    ext i
    simp only [mem_posSlice, Finset.mem_image, mem_negSlice]
    constructor
    · intro hi
      refine ⟨-i, ?_, neg_neg i⟩
      have hi' : elem i 1 ∈ dual D := h ▸ hi
      rw [mem_dual, elem_inv] at hi'
      exact hi'
    · rintro ⟨j, hj, rfl⟩
      rw [h, mem_dual, elem_inv, neg_neg]
      exact hj
  rw [hmap, Finset.card_image_of_injective _ neg_injective]

private theorem eq_dual_of_genB_inv_mem {F : Type*} [Field F] (A : SchurRing F Z2)
    (h : elem 0 (-1) ∈ A.basicSet genB) :
    A.basicSet genB = dual (A.basicSet genB) := by
  have hinv : genB⁻¹ = elem 0 (-1) := by rw [genB_def, elem_inv, neg_zero]
  rw [← hinv] at h
  rw [← A.basicSet_inv genB]
  exact (A.basicSet_eq_of_mem (A.basicSet_mem genB) h).symm

private theorem zero_mem_posSlice {F : Type*} [Field F] (A : SchurRing F Z2) :
    0 ∈ posSlice (A.basicSet genB) := by
  rw [mem_posSlice, ← genB_def]
  exact A.mem_basicSet_self genB

private theorem slice_card_one_of_zero {S : Finset ℤ} (h0 : 0 ∈ S) (hc : S.card = 1) :
    S = {0} := by
  rcases Finset.card_eq_one.mp hc with ⟨a, rfl⟩
  rw [Finset.mem_singleton] at h0
  subst h0
  rfl

private theorem slice_card_two_of_zero {S : Finset ℤ} (h0 : 0 ∈ S) (hc : S.card = 2) :
    ∃ i : ℤ, i ≠ 0 ∧ S = {0, i} := by
  rcases Finset.card_eq_two.mp hc with ⟨a, b, hab, rfl⟩
  rw [Finset.mem_insert, Finset.mem_singleton] at h0
  rcases h0 with rfl | rfl
  · exact ⟨b, hab.symm, rfl⟩
  · exact ⟨a, hab, Finset.pair_comm a 0⟩

private theorem mem_basicSet_genB_iff_slices {F : Type*} [Field F] [CharZero F]
    (A : SchurRing F Z2) (hA : A.IsASubgroup (Subgroup.zpowers genA)) (x : Z2) :
    x ∈ A.basicSet genB ↔
      (∃ i ∈ posSlice (A.basicSet genB), x = elem i 1) ∨
      (∃ j ∈ negSlice (A.basicSet genB), x = elem j (-1)) := by
  constructor
  · intro hx
    rcases basicSet_genB_subset A hA x hx with h1 | h2
    · left
      have hEq : elem (Multiplicative.toAdd x.1) 1 = x := by
        ext <;> simp [h1]
      exact ⟨Multiplicative.toAdd x.1, mem_posSlice.mpr (hEq.symm ▸ hx), hEq.symm⟩
    · right
      have hEq : elem (Multiplicative.toAdd x.1) (-1) = x := by
        ext <;> simp [h2]
      exact ⟨Multiplicative.toAdd x.1, mem_negSlice.mpr (hEq.symm ▸ hx), hEq.symm⟩
  · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
    · exact mem_posSlice.mp hi
    · exact mem_negSlice.mp hj

private theorem two_ne_one_field {F : Type*} [Field F] : (2 : F) ≠ 1 := by
  intro h
  have h1 : (1 : F) + 1 = 1 + 0 := by simpa [one_add_one_eq_two] using h
  exact one_ne_zero (add_left_cancel h1)

private theorem coeff_symA_mul_basicSet_genB_const_on_dual {F : Type*} [Field F] [CharZero F]
    (A : SchurRing F Z2) (hA : A.IsASubgroup (Subgroup.zpowers genA)) (j : ℤ)
    {x y : Z2} (hx : x ∈ dual (A.basicSet genB)) (hy : y ∈ dual (A.basicSet genB)) :
    (symA F j * simpleQuantity F (A.basicSet genB)).coeff x =
      (symA F j * simpleQuantity F (A.basicSet genB)).coeff y := by
  have hmem : symA F j * simpleQuantity F (A.basicSet genB) ∈ A :=
    A.mul_mem (symA_mem A (isASet_genA_pair A hA j))
      (A.simpleQuantity_mem_of_mem_basicSets (A.basicSet_mem genB))
  have hdualMem : dual (A.basicSet genB) ∈ A.basicSets := by
    rw [← A.basicSet_inv genB]
    exact A.basicSet_mem genB⁻¹
  exact (A.mem_iff_const_on_basicSets.mp hmem) _ hdualMem x hx y hy

private theorem zero_neg_one_mem_dual_basicSet_genB {F : Type*} [Field F] (A : SchurRing F Z2) :
    elem 0 (-1) ∈ dual (A.basicSet genB) := by
  rw [mem_dual, elem_inv, neg_zero, neg_neg, ← genB_def]
  exact A.mem_basicSet_self genB

/-- Claim 2: when `A.basicSet genB` meets `b⁻¹⟨a⟩`, its `b⟨a⟩`- and `b⁻¹⟨a⟩`-slices have equal
cardinality. -/
theorem claim2_slice_card_eq {F : Type*} [Field F] [CharZero F]
    (A : SchurRing F Z2) (hA : A.IsASubgroup (Subgroup.zpowers genA))
    (hne : (negSlice (A.basicSet genB)).Nonempty) :
    (posSlice (A.basicSet genB)).card = (negSlice (A.basicSet genB)).card := by
  set D := A.basicSet genB
  have h0 : 0 ∈ posSlice D := zero_mem_posSlice A
  have hpos_pos : 1 ≤ (posSlice D).card := Finset.card_pos.mpr ⟨0, h0⟩
  have hneg_pos : 1 ≤ (negSlice D).card := Finset.card_pos.mpr hne
  have hle1 := claim1_slice_card_le_two A hA
  have hpos_le : (posSlice D).card ≤ 2 := hle1.1
  have hneg_le : (negSlice D).card ≤ 2 := hle1.2
  by_contra hne_card
  have hcases :
      ((posSlice D).card = 1 ∧ (negSlice D).card = 2) ∨
      ((posSlice D).card = 2 ∧ (negSlice D).card = 1) := by omega
  rcases hcases with ⟨hpos1, hneg2⟩ | ⟨hpos2, hneg1⟩
  · have hP : posSlice D = {0} := slice_card_one_of_zero h0 hpos1
    rcases Finset.card_eq_two.mp hneg2 with ⟨j₁, j₂, hjne, hN⟩
    have hj₁D : elem j₁ (-1) ∈ D := mem_negSlice.mp (by rw [hN]; simp)
    have hj₂D : elem j₂ (-1) ∈ D := mem_negSlice.mp (by rw [hN]; simp)
    have hj₁_ne0 : j₁ ≠ 0 := by
      rintro rfl
      exact hne_card (posSlice_card_eq_negSlice_card_of_dual (eq_dual_of_genB_inv_mem A hj₁D))
    have hm1 : elem (-j₁) 1 ∈ dual D := by rw [mem_dual, elem_inv, neg_neg]; exact hj₁D
    have hm2 : elem (-j₂) 1 ∈ dual D := by rw [mem_dual, elem_inv, neg_neg]; exact hj₂D
    have hm0 : elem 0 (-1) ∈ dual D := zero_neg_one_mem_dual_basicSet_genB A
    have hcoeff1 : (symA F j₁ * simpleQuantity F D).coeff (elem (-j₁) 1) = 1 := by
      rw [coeff_symA_mul_simpleQuantity]
      have ha : elem (-j₁ - j₁) 1 ∉ D := by
        rw [← mem_posSlice, hP, Finset.mem_singleton]
        omega
      have hb : elem 0 1 ∈ D := by
        rw [← genB_def]
        exact A.mem_basicSet_self genB
      simp [ha, hb]
    have hcoeff2 : (symA F j₁ * simpleQuantity F D).coeff (elem (-j₂) 1) = 1 :=
      (coeff_symA_mul_basicSet_genB_const_on_dual A hA j₁ hm2 hm1).trans hcoeff1
    have hj2_eq : j₂ = -j₁ := by
      rw [coeff_symA_mul_simpleQuantity] at hcoeff2
      by_cases h1 : elem (-j₂ - j₁) 1 ∈ D
      · rw [← mem_posSlice, hP, Finset.mem_singleton] at h1
        omega
      · by_cases h2 : elem (-j₂ + j₁) 1 ∈ D
        · rw [← mem_posSlice, hP, Finset.mem_singleton] at h2
          omega
        · simp [h1, h2] at hcoeff2
    have hcoeff0 : (symA F j₁ * simpleQuantity F D).coeff (elem 0 (-1)) = 2 := by
      rw [coeff_symA_mul_simpleQuantity]
      have ha : elem (-j₁) (-1) ∈ D := by
        rw [← mem_negSlice, hN]
        simp [hj2_eq]
      simp [ha, hj₁D, one_add_one_eq_two]
    have heq : (2 : F) = 1 :=
      hcoeff0.symm.trans
        ((coeff_symA_mul_basicSet_genB_const_on_dual A hA j₁ hm0 hm1).trans hcoeff1)
    exact two_ne_one_field heq
  · rcases slice_card_two_of_zero h0 hpos2 with ⟨i₁, hi₁0, hP⟩
    rcases Finset.card_eq_one.mp hneg1 with ⟨j₁, hN⟩
    have hi₁D : elem i₁ 1 ∈ D := mem_posSlice.mp (by rw [hP]; simp)
    have hj₁D : elem j₁ (-1) ∈ D := mem_negSlice.mp (by rw [hN]; simp)
    have hj₁_ne0 : j₁ ≠ 0 := by
      rintro rfl
      exact hne_card (posSlice_card_eq_negSlice_card_of_dual (eq_dual_of_genB_inv_mem A hj₁D))
    have hm0 : elem 0 (-1) ∈ dual D := zero_neg_one_mem_dual_basicSet_genB A
    have hmi : elem (-i₁) (-1) ∈ dual D := by
      rw [mem_dual, elem_inv, neg_neg, neg_neg]
      exact hi₁D
    have hmj : elem (-j₁) 1 ∈ dual D := by
      rw [mem_dual, elem_inv, neg_neg]
      exact hj₁D
    have hcoeff0 : (symA F j₁ * simpleQuantity F D).coeff (elem 0 (-1)) = 1 := by
      rw [coeff_symA_mul_simpleQuantity]
      have ha : elem (-j₁) (-1) ∉ D := by
        rw [← mem_negSlice, hN, Finset.mem_singleton]
        omega
      simp [ha, hj₁D]
    have hcoeffi : (symA F j₁ * simpleQuantity F D).coeff (elem (-i₁) (-1)) = 1 :=
      (coeff_symA_mul_basicSet_genB_const_on_dual A hA j₁ hmi hm0).trans hcoeff0
    have hi1_eq : i₁ = -2 * j₁ := by
      rw [coeff_symA_mul_simpleQuantity] at hcoeffi
      by_cases h1 : elem (-i₁ - j₁) (-1) ∈ D
      · rw [← mem_negSlice, hN, Finset.mem_singleton] at h1
        omega
      · by_cases h2 : elem (-i₁ + j₁) (-1) ∈ D
        · rw [← mem_negSlice, hN, Finset.mem_singleton] at h2
          omega
        · simp [h1, h2] at hcoeffi
    have hcoeffj : (symA F j₁ * simpleQuantity F D).coeff (elem (-j₁) 1) = 2 := by
      rw [coeff_symA_mul_simpleQuantity]
      have ha : elem (-j₁ - j₁) 1 ∈ D := by
        rw [← mem_posSlice, hP]
        simp [hi1_eq]
        omega
      have hb : elem 0 1 ∈ D := by
        rw [← genB_def]
        exact A.mem_basicSet_self genB
      simp [ha, hb, one_add_one_eq_two]
    have heq : (2 : F) = 1 :=
      hcoeffj.symm.trans
        ((coeff_symA_mul_basicSet_genB_const_on_dual A hA j₁ hmj hm0).trans hcoeff0)
    exact two_ne_one_field heq

/-- Claim 3: in the four-element case `D = {b, a^{i₂}b, a^{j₁}b⁻¹, a^{i₂+j₁}b⁻¹}` with `i₂ ≠ 0`,
the relation `2 * j₁ = -i₂` cannot occur. -/
theorem claim3_not_two_j1_eq_neg_i2 {F : Type*} [Field F] [CharZero F]
    (A : SchurRing F Z2) (hA : A.IsASubgroup (Subgroup.zpowers genA))
    {i₂ j₁ : ℤ} (hi₂ : i₂ ≠ 0)
    (hD : A.basicSet genB = {elem 0 1, elem i₂ 1, elem j₁ (-1), elem (i₂ + j₁) (-1)}) :
    2 * j₁ ≠ -i₂ := by
  intro hrel
  have hi₂_eq : i₂ = -2 * j₁ := by omega
  have hj₁_ne0 : j₁ ≠ 0 := by omega
  set D := A.basicSet genB
  have hm0 : elem 0 (-1) ∈ dual D := zero_neg_one_mem_dual_basicSet_genB A
  have hm2 : elem (2 * j₁) (-1) ∈ dual D := by
    rw [mem_dual, elem_inv, neg_neg]
    have hmem : elem i₂ 1 ∈ D := by rw [hD]; simp
    have hneg : -(2 * j₁) = i₂ := by omega
    rwa [hneg]
  have hcoeff0 : (symA F j₁ * simpleQuantity F D).coeff (elem 0 (-1)) = 2 := by
    rw [coeff_symA_mul_simpleQuantity]
    have ha : elem (-j₁) (-1) ∈ D := by
      rw [hD]
      simp only [Finset.mem_insert, Finset.mem_singleton, elem_eq_iff, and_true]
      right; right; right
      omega
    have hb : elem j₁ (-1) ∈ D := by
      rw [hD]
      simp
    simp [ha, hb, one_add_one_eq_two]
  have hcoeff2 : (symA F j₁ * simpleQuantity F D).coeff (elem (2 * j₁) (-1)) = 1 := by
    rw [coeff_symA_mul_simpleQuantity]
    have ha : elem (2 * j₁ - j₁) (-1) ∈ D := by
      rw [hD]
      simp only [Finset.mem_insert, Finset.mem_singleton, elem_eq_iff, and_true]
      right; right; left
      omega
    have hb : elem (2 * j₁ + j₁) (-1) ∉ D := by
      rw [hD]
      simp only [Finset.mem_insert, Finset.mem_singleton, elem_eq_iff]
      omega
    simp [ha, hb]
  have heq : (2 : F) = 1 :=
    hcoeff0.symm.trans
      ((coeff_symA_mul_basicSet_genB_const_on_dual A hA j₁ hm0 hm2).trans hcoeff2)
  exact two_ne_one_field heq

/-! ### Theorem 3.1 and Corollary 3.1 -/

private theorem basicSet_genB_four_elem_reduction {F : Type*} [Field F] [CharZero F]
    (A : SchurRing F Z2) (hA : A.IsASubgroup (Subgroup.zpowers genA))
    {i₂ j₁ j₂ : ℤ} (hi₂ : i₂ ≠ 0) (hjne : j₁ ≠ j₂)
    (hP : posSlice (A.basicSet genB) = {0, i₂})
    (hN : negSlice (A.basicSet genB) = {j₁, j₂}) :
    ∃ j : ℤ, A.basicSet genB = {elem 0 1, elem i₂ 1, elem j (-1), elem (i₂ + j) (-1)} := by
  set D := A.basicSet genB
  have hDmem : D ∈ A.basicSets := A.basicSet_mem genB
  have hαMem : symA F i₂ * simpleQuantity F D ∈ A :=
    A.mul_mem (symA_mem A (isASet_genA_pair A hA i₂))
      (A.simpleQuantity_mem_of_mem_basicSets hDmem)
  have hconst := (A.mem_iff_const_on_basicSets.mp hαMem) D hDmem
  have hm0 : elem 0 1 ∈ D := by
    rw [← genB_def]
    exact A.mem_basicSet_self genB
  have hmj1 : elem j₁ (-1) ∈ D := mem_negSlice.mp (by rw [hN]; simp)
  have hcoeff0 : (symA F i₂ * simpleQuantity F D).coeff (elem 0 1) = 1 := by
    rw [coeff_symA_mul_simpleQuantity]
    have ha : elem (-i₂) 1 ∉ D := by
      rw [← mem_posSlice, hP]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    have hb : elem i₂ 1 ∈ D := by
      rw [← mem_posSlice, hP]
      simp
    simp [ha, hb]
  have hcoeffj : (symA F i₂ * simpleQuantity F D).coeff (elem j₁ (-1)) = 1 :=
    (hconst _ hmj1 _ hm0).trans hcoeff0
  have hrel : j₁ - i₂ = j₂ ∨ j₁ + i₂ = j₂ := by
    rw [coeff_symA_mul_simpleQuantity] at hcoeffj
    by_cases h1 : elem (j₁ - i₂) (-1) ∈ D
    · left
      rw [← mem_negSlice, hN, Finset.mem_insert, Finset.mem_singleton] at h1
      omega
    · by_cases h2 : elem (j₁ + i₂) (-1) ∈ D
      · right
        rw [← mem_negSlice, hN, Finset.mem_insert, Finset.mem_singleton] at h2
        omega
      · simp [h1, h2] at hcoeffj
  have hD_eq : ∀ a b : ℤ, negSlice D = {a, b} →
      D = {elem 0 1, elem i₂ 1, elem a (-1), elem b (-1)} := by
    intro a b hab
    ext x
    rw [mem_basicSet_genB_iff_slices A hA x, hP, hab]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (⟨i, rfl | rfl, rfl⟩ | ⟨j, rfl | rfl, rfl⟩) <;> simp
    · rintro (rfl | rfl | rfl | rfl)
      · exact Or.inl ⟨0, Or.inl rfl, rfl⟩
      · exact Or.inl ⟨i₂, Or.inr rfl, rfl⟩
      · exact Or.inr ⟨a, Or.inl rfl, rfl⟩
      · exact Or.inr ⟨b, Or.inr rfl, rfl⟩
  rcases hrel with hsub | hadd
  · refine ⟨j₂, ?_⟩
    have hN' : negSlice D = {j₂, i₂ + j₂} := by
      rw [hN, Finset.pair_comm]
      have : j₁ = i₂ + j₂ := by omega
      rw [this]
    exact hD_eq j₂ (i₂ + j₂) hN'
  · refine ⟨j₁, ?_⟩
    have hN' : negSlice D = {j₁, i₂ + j₁} := by
      rw [hN]
      have : j₂ = i₂ + j₁ := by omega
      rw [this]
    exact hD_eq j₁ (i₂ + j₁) hN'

private theorem basicSet_genB_four_elem_param {F : Type*} [Field F] [CharZero F]
    (A : SchurRing F Z2) (hA : A.IsASubgroup (Subgroup.zpowers genA))
    {i₂ j₁ : ℤ} (hi₂ : i₂ ≠ 0)
    (hD : A.basicSet genB = {elem 0 1, elem i₂ 1, elem j₁ (-1), elem (i₂ + j₁) (-1)}) :
    j₁ = -i₂ := by
  set D := A.basicSet genB
  have hj₁_ne0 : j₁ ≠ 0 := by
    rintro rfl
    have h0D : elem 0 (-1) ∈ D := by rw [hD]; simp
    have hEq : D = dual D := eq_dual_of_genB_inv_mem A h0D
    have hmem : elem (-i₂) 1 ∈ D := by
      rw [hEq, mem_dual, elem_inv, neg_neg, hD]
      simp
    rw [hD] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton, elem_eq_iff] at hmem
    omega
  have hm0 : elem 0 (-1) ∈ dual D := zero_neg_one_mem_dual_basicSet_genB A
  have hmi : elem (-i₂) (-1) ∈ dual D := by
    rw [mem_dual, elem_inv, neg_neg, neg_neg, hD]
    simp
  have hcoeff0_ne : (symA F j₁ * simpleQuantity F D).coeff (elem 0 (-1)) ≠ 0 := by
    rw [coeff_symA_mul_simpleQuantity]
    have hb : elem (0 + j₁) (-1) ∈ D := by rw [hD]; simp
    split_ifs with ha
    · rw [one_add_one_eq_two]
      exact two_ne_zero
    · rw [zero_add]
      exact one_ne_zero
  have hcoeffi_ne : (symA F j₁ * simpleQuantity F D).coeff (elem (-i₂) (-1)) ≠ 0 := by
    rwa [coeff_symA_mul_basicSet_genB_const_on_dual A hA j₁ hmi hm0]
  have hcases : 2 * j₁ = -i₂ ∨ j₁ = -i₂ := by
    rw [coeff_symA_mul_simpleQuantity] at hcoeffi_ne
    by_cases h1 : elem (-i₂ - j₁) (-1) ∈ D
    · rw [hD] at h1
      simp only [Finset.mem_insert, Finset.mem_singleton, elem_eq_iff] at h1
      omega
    · by_cases h2 : elem (-i₂ + j₁) (-1) ∈ D
      · rw [hD] at h2
        simp only [Finset.mem_insert, Finset.mem_singleton, elem_eq_iff] at h2
        omega
      · simp [h1, h2] at hcoeffi_ne
  exact hcases.resolve_left (claim3_not_two_j1_eq_neg_i2 A hA hi₂ hD)

/-- Classification of the basic set `A.basicSet genB` when `⟨a^k⟩` is an `𝒜`-subgroup for some
nonzero `k : ℤ`. -/
theorem theorem_3_1_basicSet_genB {F : Type*} [Field F] [CharZero F]
    (A : SchurRing F Z2) {k : ℤ} (hk : k ≠ 0)
    (hA : A.IsASubgroup (Subgroup.zpowers (genA ^ k))) :
    let D := A.basicSet genB
    D = {genB} ∨
    D = {genB, genB⁻¹} ∨
    (∃ i₀ : ℤ, i₀ ≠ 0 ∧ D = {elem i₀ 1, genB}) ∨
    (∃ i₁ : ℤ, i₁ ≠ 0 ∧ D = {elem i₁ (-1), genB}) ∨
    (∃ i₂ : ℤ, i₂ ≠ 0 ∧ D = {genB, elem i₂ 1, genB⁻¹, elem (-i₂) (-1)}) := by
  have hAa : A.IsASubgroup (Subgroup.zpowers genA) :=
    isASubgroup_zpowers_genA_of_zpow A hk hA
  set D := A.basicSet genB with hD_def
  have h0 : 0 ∈ posSlice D := zero_mem_posSlice A
  have hpos_pos : 1 ≤ (posSlice D).card := Finset.card_pos.mpr ⟨0, h0⟩
  have hle1 := claim1_slice_card_le_two A hAa
  have hpos_le : (posSlice D).card ≤ 2 := hle1.1
  have hneg_le : (negSlice D).card ≤ 2 := hle1.2
  by_cases hneg : (negSlice D).Nonempty
  · have hcardEq : (posSlice D).card = (negSlice D).card :=
      claim2_slice_card_eq A hAa hneg
    have hcases : (posSlice D).card = 1 ∨ (posSlice D).card = 2 := by omega
    rcases hcases with h1 | h2
    · have hP : posSlice D = {0} := slice_card_one_of_zero h0 h1
      have hN1 : (negSlice D).card = 1 := by omega
      rcases Finset.card_eq_one.mp hN1 with ⟨i₁, hN⟩
      have hD : D = {elem i₁ (-1), genB} := by
        ext x
        rw [mem_basicSet_genB_iff_slices A hAa x, hP, hN]
        simp only [Finset.mem_insert, Finset.mem_singleton, genB_def]
        constructor
        · rintro (⟨i, rfl, rfl⟩ | ⟨j, rfl, rfl⟩)
          · exact Or.inr rfl
          · exact Or.inl rfl
        · rintro (rfl | rfl)
          · exact Or.inr ⟨i₁, rfl, rfl⟩
          · exact Or.inl ⟨0, rfl, rfl⟩
      by_cases hi₁ : i₁ = 0
      · subst hi₁
        right; left
        have hinv : elem 0 (-1) = genB⁻¹ := by rw [genB_def, elem_inv, neg_zero]
        rw [hD, hinv, Finset.pair_comm]
      · right; right; right; left
        exact ⟨i₁, hi₁, hD⟩
    · rcases slice_card_two_of_zero h0 h2 with ⟨i₂, hi₂, hP⟩
      have hN2 : (negSlice D).card = 2 := by omega
      rcases Finset.card_eq_two.mp hN2 with ⟨j₁, j₂, hjne, hN⟩
      rcases basicSet_genB_four_elem_reduction A hAa hi₂ hjne hP hN with ⟨j, hDj⟩
      have hj : j = -i₂ := basicSet_genB_four_elem_param A hAa hi₂ hDj
      subst hj
      right; right; right; right
      refine ⟨i₂, hi₂, ?_⟩
      ext x
      rw [hD_def, hDj]
      simp only [Finset.mem_insert, Finset.mem_singleton, genB_def, elem_inv, neg_zero,
        add_neg_cancel]
      tauto
  · rw [Finset.not_nonempty_iff_eq_empty] at hneg
    have hcases : (posSlice D).card = 1 ∨ (posSlice D).card = 2 := by omega
    rcases hcases with h1 | h2
    · left
      have hP : posSlice D = {0} := slice_card_one_of_zero h0 h1
      ext x
      rw [mem_basicSet_genB_iff_slices A hAa x, hP, hneg]
      simp [genB_def]
    · right; right; left
      rcases slice_card_two_of_zero h0 h2 with ⟨i₀, hi₀, hP⟩
      refine ⟨i₀, hi₀, ?_⟩
      ext x
      rw [mem_basicSet_genB_iff_slices A hAa x, hP, hneg]
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, false_and,
        exists_false, or_false, genB_def]
      constructor
      · rintro ⟨i, rfl | rfl, rfl⟩
        · exact Or.inr rfl
        · exact Or.inl rfl
      · rintro (rfl | rfl)
        · exact ⟨i₀, Or.inr rfl, rfl⟩
        · exact ⟨0, Or.inl rfl, rfl⟩

private theorem zpowers_genB_gen :
    Subgroup.zpowers (⟨genB, Subgroup.mem_zpowers genB⟩ : Subgroup.zpowers genB) = ⊤ := by
  ext ⟨x, hx⟩
  simp only [Subgroup.mem_top, iff_true]
  rcases hx with ⟨j, rfl⟩
  exact ⟨j, Subtype.ext (by simp)⟩

private theorem not_isOfFinOrder_genB_sub :
    ¬ IsOfFinOrder (⟨genB, Subgroup.mem_zpowers genB⟩ : Subgroup.zpowers genB) := by
  intro hfin
  rcases isOfFinOrder_iff_pow_eq_one.mp hfin with ⟨n, hn, hpow⟩
  have hval : genB ^ n = 1 := congrArg Subtype.val hpow
  have hne : genB ≠ 1 := by
    intro h
    rw [genB_def, elem_eq_one_iff] at h
    exact one_ne_zero h.2
  exact z2_torsionFree genB hne (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hval⟩)

private theorem basicSet_genB_eq_singleton_of_zpow_singleton {F : Type*} [Field F] [CharZero F]
    (A : SchurRing F Z2) {j₀ : ℤ} (hj₀ : j₀ ≠ 0)
    (hsing : ({genB ^ j₀} : Finset Z2) ∈ A.basicSets) :
    A.basicSet genB = {genB} := by
  have hAb_pow : A.IsASubgroup (Subgroup.zpowers (genB ^ j₀)) :=
    A.isASubgroup_zpowers_of_singleton hsing
  have hAb : A.IsASubgroup (Subgroup.zpowers genB) :=
    isASubgroup_zpowers_genB_of_zpow A hj₀ hAb_pow
  let z : Subgroup.zpowers genB := ⟨genB, Subgroup.mem_zpowers genB⟩
  have hdich := SchurRing.basicSet_zpow_or_inv_of_infiniteCyclic (A.restrict hAb)
    zpowers_genB_gen not_isOfFinOrder_genB_sub
  rcases hdich with h1 | h2
  · have hmap := A.restrict_basicSet hAb z
    rw [h1] at hmap
    simpa [z] using hmap.symm
  · exfalso
    have hj := SchurRing.basicSet_zpow_eq_pair_of_infiniteCyclic (A.restrict hAb)
      zpowers_genB_gen not_isOfFinOrder_genB_sub h2 j₀
    have hmap := A.restrict_basicSet hAb (z ^ j₀)
    rw [hj] at hmap
    have hval : (z ^ j₀ : Subgroup.zpowers genB).1 = genB ^ j₀ := by simp [z]
    have hinv : ((z ^ j₀)⁻¹ : Subgroup.zpowers genB).1 = (genB ^ j₀)⁻¹ := by simp [z]
    have hpair : A.basicSet (genB ^ j₀) = {genB ^ j₀, (genB ^ j₀)⁻¹} := by
      rw [hval] at hmap
      simpa [hval, hinv] using hmap.symm
    have hsing_eq : A.basicSet (genB ^ j₀) = {genB ^ j₀} :=
      A.basicSet_eq_of_mem hsing (Finset.mem_singleton_self _)
    have hmem : (genB ^ j₀)⁻¹ ∈ ({genB ^ j₀} : Finset Z2) := by
      rw [← hsing_eq, hpair]
      simp
    rw [Finset.mem_singleton, genB_zpow, elem_inv, elem_eq_iff] at hmem
    omega

/-- Corollary 3.1: if `⟨a^k⟩` is an `𝒜`-subgroup (`k ≠ 0`) and `{a^{i₀} b^{j₀}}` is a singleton
basic set with `j₀ ≠ 0`, then `A.basicSet genB` is either `{b}`, `{a^{n₀}b, b}`, or
`{a^{n₁}b, a^{-n₁}b⁻¹, b, b⁻¹}` with `2 * i₀ = n * j₀`. -/
theorem corollary_3_1_of_singleton {F : Type*} [Field F] [CharZero F]
    (A : SchurRing F Z2) {k : ℤ} (hk : k ≠ 0)
    (hA : A.IsASubgroup (Subgroup.zpowers (genA ^ k)))
    {i₀ j₀ : ℤ} (hj₀ : j₀ ≠ 0)
    (hsing : ({elem i₀ j₀} : Finset Z2) ∈ A.basicSets) :
    let D := A.basicSet genB
    D = {genB} ∨
    (∃ n₀ : ℤ, n₀ ≠ 0 ∧ 2 * i₀ = n₀ * j₀ ∧ D = {elem n₀ 1, genB}) ∨
    (∃ n₁ : ℤ, n₁ ≠ 0 ∧ 2 * i₀ = n₁ * j₀ ∧ D = {elem n₁ 1, elem (-n₁) (-1), genB, genB⁻¹}) := by
  dsimp only
  have hAa : A.IsASubgroup (Subgroup.zpowers genA) :=
    isASubgroup_zpowers_genA_of_zpow A hk hA
  set D := A.basicSet genB with hD_def
  set Dj : Finset Z2 := D.image (fun g : Z2 ↦ g ^ j₀)
  have hDj : A.IsASet (Dj : Set Z2) :=
    (isASet_image_zpow_Z2 A hj₀ (A.isASet_basicSet genB)).1
  have hS : A.IsASet ({elem (2 * i₀) j₀, elem 0 j₀} : Set Z2) := by
    have hmul := A.isASet_mul_set (isASet_genA_pair A hAa i₀)
      (A.isASet_of_mem_basicSets hsing)
    have hEq : ({elem i₀ 0, elem (-i₀) 0} : Set Z2) * (({elem i₀ j₀} : Finset Z2) : Set Z2) =
        {elem (2 * i₀) j₀, elem 0 j₀} := by
      ext x
      simp only [Set.mem_mul, Set.mem_insert_iff, Set.mem_singleton_iff, Finset.coe_singleton]
      constructor
      · rintro ⟨u, rfl | rfl, v, rfl, rfl⟩
        · left; rw [elem_mul, elem_eq_iff]; exact ⟨by ring, by ring⟩
        · right; rw [elem_mul, elem_eq_iff]; exact ⟨by ring, by ring⟩
      · rintro (rfl | rfl)
        · exact ⟨elem i₀ 0, Or.inl rfl, elem i₀ j₀, rfl,
            by rw [elem_mul, elem_eq_iff]; exact ⟨by ring, by ring⟩⟩
        · exact ⟨elem (-i₀) 0, Or.inr rfl, elem i₀ j₀, rfl,
            by rw [elem_mul, elem_eq_iff]; exact ⟨by ring, by ring⟩⟩
    rwa [hEq] at hmul
  have h0Dj : elem 0 j₀ ∈ Dj :=
    Finset.mem_image.mpr ⟨genB, A.mem_basicSet_self genB, by simp⟩
  by_cases hcase : elem (2 * i₀) j₀ ∈ Dj ∧ i₀ ≠ 0
  · rcases hcase with ⟨hmemDj, hi₀⟩
    rcases Finset.mem_image.mp hmemDj with ⟨g, hgD, hgzpow⟩
    have h31 := theorem_3_1_basicSet_genB A hk hA
    dsimp only at h31
    rw [← hD_def] at h31
    rcases h31 with h1 | h2 | ⟨n₀, hn₀, h3⟩ | ⟨i₁, hi₁, h4⟩ | ⟨n₁, hn₁, h5⟩
    · exfalso
      rw [h1, Finset.mem_singleton] at hgD
      subst hgD
      rw [genB_zpow, elem_eq_iff] at hgzpow
      omega
    · exfalso
      rw [h2, Finset.mem_insert, Finset.mem_singleton] at hgD
      rcases hgD with rfl | rfl
      · rw [genB_zpow, elem_eq_iff] at hgzpow
        omega
      · rw [genB_def, elem_inv, elem_zpow, elem_eq_iff] at hgzpow
        omega
    · right; left
      refine ⟨n₀, hn₀, ?_, h3⟩
      rw [h3, Finset.mem_insert, Finset.mem_singleton] at hgD
      rcases hgD with rfl | rfl
      · rw [elem_zpow, elem_eq_iff] at hgzpow
        exact hgzpow.1.symm.trans (mul_comm j₀ n₀)
      · rw [genB_zpow, elem_eq_iff] at hgzpow
        omega
    · exfalso
      rw [h4, Finset.mem_insert, Finset.mem_singleton] at hgD
      rcases hgD with rfl | rfl
      · rw [elem_zpow, elem_eq_iff] at hgzpow
        omega
      · rw [genB_zpow, elem_eq_iff] at hgzpow
        omega
    · right; right
      have hrel : 2 * i₀ = n₁ * j₀ := by
        rw [h5] at hgD
        simp only [Finset.mem_insert, Finset.mem_singleton] at hgD
        rcases hgD with rfl | rfl | rfl | rfl
        · rw [genB_zpow, elem_eq_iff] at hgzpow
          omega
        · rw [elem_zpow, elem_eq_iff] at hgzpow
          exact hgzpow.1.symm.trans (mul_comm j₀ n₁)
        · rw [genB_def, elem_inv, elem_zpow, elem_eq_iff] at hgzpow
          omega
        · rw [elem_zpow, elem_eq_iff] at hgzpow
          omega
      refine ⟨n₁, hn₁, hrel, ?_⟩
      ext x
      rw [h5]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
  · left
    have hI : (Dj : Set Z2) ∩ ({elem (2 * i₀) j₀, elem 0 j₀} : Set Z2) = {genB ^ j₀} := by
      ext x
      simp only [Set.mem_inter_iff, Finset.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff,
        genB_zpow]
      constructor
      · rintro ⟨hxDj, rfl | rfl⟩
        · by_cases hi₀ : i₀ = 0
          · subst hi₀; simp
          · exact False.elim (hcase ⟨hxDj, hi₀⟩)
        · rfl
      · rintro rfl
        exact ⟨h0Dj, Or.inr rfl⟩
    have hset : A.IsASet ({genB ^ j₀} : Set Z2) := by
      rw [← hI]
      exact A.isASet_inter hDj hS
    exact basicSet_genB_eq_singleton_of_zpow_singleton A hj₀
      (A.singleton_mem_basicSets_of_isASet hset)

end Papers.arxiv_2402_00383
