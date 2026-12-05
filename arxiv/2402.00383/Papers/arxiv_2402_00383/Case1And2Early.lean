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
# Schur Rings over `ℤ × ℤ`: Discrete-Factor and Early Symmetric-Factor Cases

This module establishes the classification of Schur rings `A` over `Z2 = ⟨a⟩ × ⟨b⟩` in the case
where `⟨a⟩` is discrete (giving types `(i)`, `(iii)`, and `(v)`) and in the early subcases where
`⟨a⟩` is symmetric (giving types `(iii)`, `(ii)`, `(iv)`, and `(vi)`), proves the impossibility
of the remaining pairing `{a^n b⁻¹, b}` when `⟨a⟩` is symmetric, refutes the existence of a Schur
ring with the claimed eighth partition `typeVIIIPartition n` over any characteristic-zero field,
and proves that `typeVIIIPartition n` is neither an orbit partition nor a tensor-product partition.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2402_00383

open Algebra (SchurRing)
open Algebra.SchurRing
open scoped Pointwise

/-! ### Private Algebraic and Support Helpers -/

/-- The coefficient of a list sum of unit singletons in a monoid algebra is the cast of the
multiplicity of the element in the list. -/
private theorem coeff_list_sum_single_one {F G : Type*} [Semiring F] [DecidableEq G]
    (l : List G) (x : G) :
    ((l.map fun g ↦ MonoidAlgebra.single g (1 : F)).sum).coeff x = ((l.count x : ℕ) : F) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.count_cons]
    by_cases hax : a = x
    · subst hax
      simp [MonoidAlgebra.coeff_single, ih, add_comm]
    · simp [MonoidAlgebra.coeff_single, hax, Ne.symm hax, ih]

/-- In characteristic zero, an element lies in the support of a list sum of unit singletons iff
it appears in the list. -/
private theorem coeff_list_sum_single_one_ne_zero {F G : Type*} [Semiring F] [CharZero F]
    (l : List G) (x : G) :
    ((l.map fun g ↦ MonoidAlgebra.single g (1 : F)).sum).coeff x ≠ 0 ↔ x ∈ l := by
  classical
  rw [coeff_list_sum_single_one, Nat.cast_ne_zero, Nat.ne_zero_iff_zero_lt, List.count_pos_iff]

/-- If `A.basicSet genB = {genB, genB⁻¹}`, then `A.basicSet (elem 0 j) = {elem 0 j, elem 0 (-j)}`
for every integer `j`. -/
private theorem basicSet_elem_zero_of_pair {F : Type*} [Field F] [CharZero F]
    (A : SchurRing F Z2) (hD : A.basicSet genB = {genB, genB⁻¹}) (j : ℤ) :
    A.basicSet (elem 0 j) = {elem 0 j, elem 0 (-j)} := by
  have hS : A.IsASet ({genB, genB⁻¹} : Set Z2) := by
    have h := A.isASet_basicSet genB
    rwa [hD, Finset.coe_insert, Finset.coe_singleton] at h
  have hcl : Subgroup.closure ({genB, genB⁻¹} : Set Z2) = Subgroup.zpowers genB := by
    apply le_antisymm
    · rw [Subgroup.closure_le]
      rintro x (rfl | rfl)
      · exact Subgroup.mem_zpowers genB
      · exact Subgroup.inv_mem _ (Subgroup.mem_zpowers genB)
    · rw [Subgroup.zpowers_le]
      exact Subgroup.subset_closure (Set.mem_insert genB _)
  have hH : A.IsASubgroup (Subgroup.zpowers genB) := by
    rw [← hcl]
    exact A.isASubgroup_closure_of_isASet hS
  let B := A.restrict hH
  let z : Subgroup.zpowers genB := ⟨genB, Subgroup.mem_zpowers genB⟩
  have hz_gen : Subgroup.zpowers z = ⊤ := by
    ext ⟨x, hx⟩
    simp only [Subgroup.mem_top, iff_true]
    rcases hx with ⟨k, rfl⟩
    refine ⟨k, Subtype.ext ?_⟩
    simp [z]
  have hz_inf : ¬ IsOfFinOrder z := by
    intro hfin
    rcases isOfFinOrder_iff_pow_eq_one.mp hfin with ⟨k, hk, hpow⟩
    have hfin' : IsOfFinOrder genB :=
      isOfFinOrder_iff_pow_eq_one.mpr ⟨k, hk, by simpa [z] using congrArg Subtype.val hpow⟩
    refine z2_torsionFree genB ?_ hfin'
    intro h1
    rw [genB_def, elem_eq_one_iff] at h1
    omega
  have hz_basic : B.basicSet z = {z, z⁻¹} := by
    apply Finset.map_injective ⟨Subtype.val, Subtype.val_injective⟩
    rw [A.restrict_basicSet hH z]
    change A.basicSet genB = ({z, z⁻¹} : Finset (Subgroup.zpowers genB)).map
      ⟨Subtype.val, Subtype.val_injective⟩
    rw [hD]
    ext x
    simp [z]
  have hBj := B.basicSet_zpow_eq_pair_of_infiniteCyclic hz_gen hz_inf hz_basic j
  have hmap := congrArg (Finset.map ⟨Subtype.val, Subtype.val_injective⟩) hBj
  rw [A.restrict_basicSet hH (z ^ j)] at hmap
  have hval : (z ^ j : Subgroup.zpowers genB).1 = elem 0 j := by
    simp [z]
  rw [hval] at hmap
  rw [hmap]
  ext x
  simp [hval]

/-- Multiplying a pair basic set on the left by a singleton element shifts both entries. -/
private theorem finset_map_mulLeft_pair (g x y : Z2) :
    ({x, y} : Finset Z2).map (Equiv.mulLeft g).toEmbedding = {g * x, g * y} := by
  ext z
  simp only [Finset.mem_map, Finset.mem_insert, Finset.mem_singleton, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨w, rfl | rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨x, Or.inl rfl, rfl⟩
    · exact ⟨y, Or.inr rfl, rfl⟩

/-- Multiplying a pair basic set on the right by a singleton element shifts both entries. -/
private theorem finset_map_mulRight_pair (g x y : Z2) :
    ({x, y} : Finset Z2).map (Equiv.mulRight g).toEmbedding = {x * g, y * g} := by
  ext z
  simp only [Finset.mem_map, Finset.mem_insert, Finset.mem_singleton, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨w, rfl | rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨x, Or.inl rfl, rfl⟩
    · exact ⟨y, Or.inr rfl, rfl⟩

/-! ### Case 1: Discrete `⟨a⟩`-Subgroup -/

/-- When every power of `a` forms a singleton basic set and `n ≠ 0`, the basic set of `b`
cannot equal `{a^n b, b}`. -/
theorem case1_not_iii {F : Type*} [Field F] (A : SchurRing F Z2)
    (hA : ∀ i : ℤ, A.basicSet (elem i 0) = {elem i 0})
    {n : ℤ} (hn : n ≠ 0) :
    A.basicSet genB ≠ {elem n 1, genB} := by
  intro hD
  have hsing : ({elem (-n) 0} : Finset Z2) ∈ A.basicSets := by
    rw [← hA (-n)]
    exact A.basicSet_mem (elem (-n) 0)
  have hmem : elem n 1 ∈ A.basicSet genB := by
    rw [hD]
    exact Finset.mem_insert_self _ _
  have hEq : A.basicSet (elem n 1) = A.basicSet genB :=
    (A.basicSet_eq_iff (elem n 1) genB).mpr hmem
  have hmul := A.basicSet_mul_left_of_singleton hsing (elem n 1)
  have hprod : elem (-n) 0 * elem n 1 = genB := by
    rw [elem_mul, neg_add_cancel, zero_add, genB_def]
  rw [hprod, hEq, hD, finset_map_mulLeft_pair] at hmul
  have hin : elem (-n) 0 * genB ∈ ({elem n 1, genB} : Finset Z2) := by
    rw [hmul]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  rw [genB_def, elem_mul, add_zero, zero_add, Finset.mem_insert, Finset.mem_singleton,
    elem_eq_iff, elem_eq_iff] at hin
  omega

/-- When every power of `a` forms a singleton basic set and `n ≠ 0`, the basic set of `b`
cannot equal `{b, a^n b, b⁻¹, a^{-n} b⁻¹}`. -/
theorem case1_not_v {F : Type*} [Field F] (A : SchurRing F Z2)
    (hA : ∀ i : ℤ, A.basicSet (elem i 0) = {elem i 0})
    {n : ℤ} (hn : n ≠ 0) :
    A.basicSet genB ≠ {genB, elem n 1, genB⁻¹, elem (-n) (-1)} := by
  intro hD
  have hsing : ({elem (-n) 0} : Finset Z2) ∈ A.basicSets := by
    rw [← hA (-n)]
    exact A.basicSet_mem (elem (-n) 0)
  have hmem : elem n 1 ∈ A.basicSet genB := by
    rw [hD]
    simp
  have hEq : A.basicSet (elem n 1) = A.basicSet genB :=
    (A.basicSet_eq_iff (elem n 1) genB).mpr hmem
  have hmul := A.basicSet_mul_left_of_singleton hsing (elem n 1)
  have hprod : elem (-n) 0 * elem n 1 = genB := by
    rw [elem_mul, neg_add_cancel, zero_add, genB_def]
  rw [hprod, hEq] at hmul
  have hin : elem (-n) 0 * genB ∈ A.basicSet genB := by
    rw [hmul, Finset.mem_map]
    refine ⟨genB, ?_, rfl⟩
    rw [hD]
    simp
  rw [hD, genB_def, elem_mul, add_zero, zero_add, elem_inv] at hin
  simp only [Finset.mem_insert, Finset.mem_singleton, elem_eq_iff, neg_zero] at hin
  omega

/-- If every power of `a` is a singleton basic set and `b` has singleton basic set `{b}`, then
`A` is the discrete Schur ring `typeI F`. -/
theorem subcase_1_1 {F : Type*} [Field F] (A : SchurRing F Z2)
    (hA : ∀ i : ℤ, A.basicSet (elem i 0) = {elem i 0})
    (hD : A.basicSet genB = {genB}) :
    A = typeI F := by
  apply schurRing_eq_of_forall_basicSet
  intro i j
  have hAi : ({elem i 0} : Finset Z2) ∈ A.basicSets := by
    rw [← hA i]
    exact A.basicSet_mem (elem i 0)
  have hB1 : ({genB} : Finset Z2) ∈ A.basicSets := by
    rw [← hD]
    exact A.basicSet_mem genB
  have hBj : ({elem 0 j} : Finset Z2) ∈ A.basicSets := by
    simpa [genB_zpow] using A.singleton_zpow_mem_basicSets hB1 j
  have hmul : ({elem i j} : Finset Z2) ∈ A.basicSets := by
    simpa [elem_mul] using A.singleton_mul_mem_basicSets hAi hBj
  rw [typeI_basicSet]
  exact A.basicSet_eq_of_mem hmul (Finset.mem_singleton_self _)

/-- If every power of `a` is a singleton basic set and the basic set of `b` is `{b, b⁻¹}`, then
`A` equals the tensor product Schur ring `typeIIIa F`. -/
theorem subcase_1_2 {F : Type*} [Field F] [CharZero F] (A : SchurRing F Z2)
    (hA : ∀ i : ℤ, A.basicSet (elem i 0) = {elem i 0})
    (hD : A.basicSet genB = {genB, genB⁻¹}) :
    A = typeIIIa F := by
  apply schurRing_eq_of_forall_basicSet
  intro i j
  have hAi : ({elem i 0} : Finset Z2) ∈ A.basicSets := by
    rw [← hA i]
    exact A.basicSet_mem (elem i 0)
  have hBj := basicSet_elem_zero_of_pair A hD j
  have hmul := A.basicSet_mul_left_of_singleton hAi (elem 0 j)
  rw [elem_mul, add_zero, zero_add, hBj, finset_map_mulLeft_pair,
    elem_mul, elem_mul, add_zero, zero_add, zero_add] at hmul
  rw [hmul, typeIIIa_basicSet]

/-- If every power of `a` is a singleton basic set and the basic set of `b` is `{a^n b⁻¹, b}`,
then `A` equals `typeV F n`. -/
theorem subcase_1_3 {F : Type*} [Field F] [CharZero F] (A : SchurRing F Z2)
    (hA : ∀ i : ℤ, A.basicSet (elem i 0) = {elem i 0})
    {n : ℤ}
    (hD : A.basicSet genB = {elem n (-1), genB}) :
    A = typeV F n := by
  have hA_sub : A.IsASubgroup (Subgroup.zpowers (genA ^ (1 : ℤ))) := by
    rw [zpow_one, isASubgroup_def, isASet_def]
    intro g hg x hx
    rcases elem_surjective g with ⟨i, j, rfl⟩
    rw [SetLike.mem_coe, mem_zpowers_genA_iff] at hg
    subst hg
    rw [Finset.mem_coe, hA i, Finset.mem_singleton] at hx
    subst hx
    exact (mem_zpowers_genA_iff i 0).mpr rfl
  have hNoSingB : ∀ j : ℤ, j ≠ 0 → ({elem 0 j} : Finset Z2) ∉ A.basicSets := by
    intro j hj hsing
    have hcor := corollary_3_1_of_singleton A one_ne_zero hA_sub hj hsing
    dsimp only at hcor
    rw [hD] at hcor
    rcases hcor with h1 | ⟨n₀, _, _, h2⟩ | ⟨n₁, _, _, h3⟩
    · have hmem : elem n (-1) ∈ ({genB} : Finset Z2) := by
        rw [← h1]
        exact Finset.mem_insert_self _ _
      rw [Finset.mem_singleton, genB_def, elem_eq_iff] at hmem
      omega
    · have hmem : elem n (-1) ∈ ({elem n₀ 1, genB} : Finset Z2) := by
        rw [← h2]
        exact Finset.mem_insert_self _ _
      simp only [Finset.mem_insert, Finset.mem_singleton, genB_def, elem_eq_iff] at hmem
      omega
    · have hmem : elem n₁ 1 ∈ ({elem n (-1), genB} : Finset Z2) := by
        rw [h3]
        exact Finset.mem_insert_self _ _
      simp only [Finset.mem_insert, Finset.mem_singleton, genB_def, elem_eq_iff] at hmem
      omega
  apply schurRing_eq_of_forall_basicSet
  intro i j
  rw [typeV_basicSet]
  by_cases hj : j = 0
  · subst hj
    simp [hA i]
  · have hD_aset : A.IsASet (({elem n (-1), genB} : Finset Z2) : Set Z2) := by
      rw [← hD]
      exact A.isASet_basicSet genB
    have himg := (isASet_image_zpow_Z2 A hj hD_aset).1
    have himg_eq :
        ({elem n (-1), genB} : Finset Z2).image (fun g : Z2 ↦ g ^ j) =
          {elem (n * j) (-j), elem 0 j} := by
      ext x
      simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨g, rfl | rfl, rfl⟩
        · left
          rw [elem_zpow, mul_comm j n, mul_neg_one]
        · right
          exact genB_zpow j
      · rintro (rfl | rfl)
        · exact ⟨elem n (-1), Or.inl rfl, by rw [elem_zpow, mul_comm j n, mul_neg_one]⟩
        · exact ⟨genB, Or.inr rfl, genB_zpow j⟩
    rw [himg_eq] at himg
    have hsub : A.basicSet (elem 0 j) ⊆ {elem (n * j) (-j), elem 0 j} :=
      Finset.coe_subset.mp (himg (elem 0 j) (by simp))
    have hmem_other : elem (n * j) (-j) ∈ A.basicSet (elem 0 j) := by
      by_contra hnot
      have hsing : A.basicSet (elem 0 j) = {elem 0 j} := by
        ext x
        simp only [Finset.mem_singleton]
        constructor
        · intro hx
          have hx' := hsub hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
          rcases hx' with rfl | rfl
          · exact False.elim (hnot hx)
          · rfl
        · rintro rfl
          exact A.mem_basicSet_self (elem 0 j)
      exact hNoSingB j hj (hsing ▸ A.basicSet_mem (elem 0 j))
    have hBj : A.basicSet (elem 0 j) = {elem (n * j) (-j), elem 0 j} := by
      apply Finset.Subset.antisymm hsub
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hmem_other
      · exact A.mem_basicSet_self (elem 0 j)
    have hAi : ({elem i 0} : Finset Z2) ∈ A.basicSets := by
      rw [← hA i]
      exact A.basicSet_mem (elem i 0)
    have hmul := A.basicSet_mul_left_of_singleton hAi (elem 0 j)
    rw [elem_mul, add_zero, zero_add, hBj, finset_map_mulLeft_pair,
      elem_mul, elem_mul, add_zero, zero_add, zero_add, add_comm i (n * j)] at hmul
    exact hmul

/-! ### Case 2: Symmetric `⟨a⟩`-Subgroup (Early Subcases) -/

/-- If every power of `a` has symmetric basic set `{a^i, a^{-i}}` and `b` has singleton basic set
`{b}`, then `A` equals `typeIIIb F`. -/
theorem subcase_2_1 {F : Type*} [Field F] (A : SchurRing F Z2)
    (hA : ∀ i : ℤ, A.basicSet (elem i 0) = {elem i 0, elem (-i) 0})
    (hD : A.basicSet genB = {genB}) :
    A = typeIIIb F := by
  apply schurRing_eq_of_forall_basicSet
  intro i j
  have hB1 : ({genB} : Finset Z2) ∈ A.basicSets := by
    rw [← hD]
    exact A.basicSet_mem genB
  have hBj : ({elem 0 j} : Finset Z2) ∈ A.basicSets := by
    simpa [genB_zpow] using A.singleton_zpow_mem_basicSets hB1 j
  have hmul := A.basicSet_mul_right_of_singleton hBj (elem i 0)
  rw [elem_mul, add_zero, zero_add, hA i, finset_map_mulRight_pair,
    elem_mul, elem_mul, add_zero, zero_add, add_zero] at hmul
  rw [hmul, typeIIIb_basicSet]

/-- Auxiliary ruling out `{a^i b^j, a^i b^{-j}}` in the doubly symmetric subcase. -/
private theorem subcase_2_2_not_horiz {F : Type*} [Field F] [CharZero F]
    (A : SchurRing F Z2)
    (hA : ∀ i : ℤ, A.basicSet (elem i 0) = {elem i 0, elem (-i) 0})
    {i j : ℤ} (hi : i ≠ 0) (hj : j ≠ 0) :
    A.basicSet (elem i j) ≠ {elem i j, elem i (-j)} := by
  intro hEq
  have hne : elem i j ≠ elem i (-j) := by
    intro h
    rw [elem_eq_iff] at h
    omega
  let α : MonoidAlgebra F Z2 :=
    MonoidAlgebra.single (elem i j) 1 + MonoidAlgebra.single (elem i (-j)) 1
  have hα : α ∈ A := by
    have hmem := A.simpleQuantity_mem_of_mem_basicSets (A.basicSet_mem (elem i j))
    rw [hEq, simpleQuantity_def, Finset.sum_pair hne] at hmem
    exact hmem
  have hsq : α * α ∈ A := A.mul_mem hα hα
  have hlist :
      α * α =
        (([elem (2 * i) (2 * j), elem (2 * i) 0, elem (2 * i) 0,
            elem (2 * i) (-2 * j)] : List Z2).map
          fun g ↦ MonoidAlgebra.single g (1 : F)).sum := by
    simp only [α, mul_add, add_mul, MonoidAlgebra.single_mul_single, mul_one, elem_mul,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have h1 : i + i = 2 * i := by ring
    have h2 : j + j = 2 * j := by ring
    have h3 : j + -j = 0 := by ring
    have h4 : -j + j = 0 := by ring
    have h5 : -j + -j = -2 * j := by ring
    rw [h1, h2, h3, h4, h5]
    abel
  have hc_pos : (α * α).coeff (elem (2 * i) 0) = (2 : F) := by
    rw [hlist, coeff_list_sum_single_one]
    have hcount :
        ([elem (2 * i) (2 * j), elem (2 * i) 0, elem (2 * i) 0,
            elem (2 * i) (-2 * j)] : List Z2).count (elem (2 * i) 0) = 2 := by
      simp [hj]
    rw [hcount]
    norm_num
  have hc_zero : (α * α).coeff (elem (-(2 * i)) 0) = 0 := by
    rw [hlist, coeff_list_sum_single_one]
    have hnot :
        elem (-(2 * i)) 0 ∉
          ([elem (2 * i) (2 * j), elem (2 * i) 0, elem (2 * i) 0,
            elem (2 * i) (-2 * j)] : List Z2) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, elem_eq_iff]
      omega
    rw [List.count_eq_zero.mpr hnot, Nat.cast_zero]
  have hmemA : elem (-(2 * i)) 0 ∈ A.basicSet (elem (2 * i) 0) := by
    rw [hA (2 * i)]
    simp
  have hce := (A.mem_iff_coeff_eq_basicSet.mp hsq) (elem (2 * i) 0) (elem (-(2 * i)) 0) hmemA
  rw [hc_zero, hc_pos] at hce
  exact (two_ne_zero (α := F)) hce.symm

/-- Auxiliary ruling out `{a^i b^j, a^{-i} b^j}` in the doubly symmetric subcase. -/
private theorem subcase_2_2_not_vert {F : Type*} [Field F] [CharZero F]
    (A : SchurRing F Z2)
    (hB : ∀ j : ℤ, A.basicSet (elem 0 j) = {elem 0 j, elem 0 (-j)})
    {i j : ℤ} (hi : i ≠ 0) (hj : j ≠ 0) :
    A.basicSet (elem i j) ≠ {elem i j, elem (-i) j} := by
  intro hEq
  have hne : elem i j ≠ elem (-i) j := by
    intro h
    rw [elem_eq_iff] at h
    omega
  let α : MonoidAlgebra F Z2 :=
    MonoidAlgebra.single (elem i j) 1 + MonoidAlgebra.single (elem (-i) j) 1
  have hα : α ∈ A := by
    have hmem := A.simpleQuantity_mem_of_mem_basicSets (A.basicSet_mem (elem i j))
    rw [hEq, simpleQuantity_def, Finset.sum_pair hne] at hmem
    exact hmem
  have hsq : α * α ∈ A := A.mul_mem hα hα
  have hlist :
      α * α =
        (([elem (2 * i) (2 * j), elem 0 (2 * j), elem 0 (2 * j),
            elem (-2 * i) (2 * j)] : List Z2).map
          fun g ↦ MonoidAlgebra.single g (1 : F)).sum := by
    simp only [α, mul_add, add_mul, MonoidAlgebra.single_mul_single, mul_one, elem_mul,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have h1 : i + i = 2 * i := by ring
    have h2 : j + j = 2 * j := by ring
    have h3 : i + -i = 0 := by ring
    have h4 : -i + i = 0 := by ring
    have h5 : -i + -i = -2 * i := by ring
    rw [h1, h2, h3, h4, h5]
    abel
  have hc_pos : (α * α).coeff (elem 0 (2 * j)) = (2 : F) := by
    rw [hlist, coeff_list_sum_single_one]
    have hcount :
        ([elem (2 * i) (2 * j), elem 0 (2 * j), elem 0 (2 * j),
            elem (-2 * i) (2 * j)] : List Z2).count (elem 0 (2 * j)) = 2 := by
      simp [hi]
    rw [hcount]
    norm_num
  have hc_zero : (α * α).coeff (elem 0 (-(2 * j))) = 0 := by
    rw [hlist, coeff_list_sum_single_one]
    have hnot :
        elem 0 (-(2 * j)) ∉
          ([elem (2 * i) (2 * j), elem 0 (2 * j), elem 0 (2 * j),
            elem (-2 * i) (2 * j)] : List Z2) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, elem_eq_iff]
      omega
    rw [List.count_eq_zero.mpr hnot, Nat.cast_zero]
  have hmemB : elem 0 (-(2 * j)) ∈ A.basicSet (elem 0 (2 * j)) := by
    rw [hB (2 * j)]
    simp
  have hce := (A.mem_iff_coeff_eq_basicSet.mp hsq) (elem 0 (2 * j)) (elem 0 (-(2 * j))) hmemB
  rw [hc_zero, hc_pos] at hce
  exact (two_ne_zero (α := F)) hce.symm

/-- Auxiliary ruling out coexistence of a diagonal pair basic set and a four-element rectangle
basic set in the doubly symmetric subcase. -/
private theorem subcase_2_2_no_mix {F : Type*} [Field F] [CharZero F]
    (A : SchurRing F Z2)
    (hA : ∀ i : ℤ, A.basicSet (elem i 0) = {elem i 0, elem (-i) 0})
    (hB : ∀ j : ℤ, A.basicSet (elem 0 j) = {elem 0 j, elem 0 (-j)})
    {i₁ j₁ i₂ j₂ : ℤ} (hi₁ : i₁ ≠ 0) (hj₁ : j₁ ≠ 0) (hi₂ : i₂ ≠ 0) (hj₂ : j₂ ≠ 0)
    (h1 : A.basicSet (elem i₁ j₁) = {elem i₁ j₁, elem (-i₁) (-j₁)})
    (h2 : A.basicSet (elem i₂ j₂) =
      {elem i₂ j₂, elem i₂ (-j₂), elem (-i₂) j₂, elem (-i₂) (-j₂)}) :
    False := by
  have hgA : symA F (i₁ - i₂) ∈ A := by
    apply symA_mem A
    rw [← Finset.coe_singleton, ← Finset.coe_insert, ← hA (i₁ - i₂)]
    exact A.isASet_basicSet (elem (i₁ - i₂) 0)
  have hgB : symB F (j₁ - j₂) ∈ A := by
    apply symB_mem A
    rw [← Finset.coe_singleton, ← Finset.coe_insert, ← hB (j₁ - j₂)]
    exact A.isASet_basicSet (elem 0 (j₁ - j₂))
  have hne1 : elem i₁ j₁ ≠ elem (-i₁) (-j₁) := by
    intro h
    rw [elem_eq_iff] at h
    omega
  let p : MonoidAlgebra F Z2 :=
    MonoidAlgebra.single (elem i₁ j₁) 1 + MonoidAlgebra.single (elem (-i₁) (-j₁)) 1
  have hp : p ∈ A := by
    have hmem := A.simpleQuantity_mem_of_mem_basicSets (A.basicSet_mem (elem i₁ j₁))
    rw [h1, simpleQuantity_def, Finset.sum_pair hne1] at hmem
    exact hmem
  let h : MonoidAlgebra F Z2 := symA F (i₁ - i₂) * symB F (j₁ - j₂) * p
  have hh : h ∈ A := A.mul_mem (A.mul_mem hgA hgB) hp
  let L : List Z2 :=
    [ elem (2 * i₁ - i₂) (2 * j₁ - j₂),
      elem (-i₂) (-j₂),
      elem (2 * i₁ - i₂) j₂,
      elem (-i₂) (j₂ - 2 * j₁),
      elem i₂ (2 * j₁ - j₂),
      elem (i₂ - 2 * i₁) (-j₂),
      elem i₂ j₂,
      elem (i₂ - 2 * i₁) (j₂ - 2 * j₁) ]
  have hlist : h = (L.map fun g ↦ MonoidAlgebra.single g (1 : F)).sum := by
    simp only [h, symA_def, symB_def, p, L, mul_add, add_mul, MonoidAlgebra.single_mul_single,
      mul_one, elem_mul, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have e1 : i₁ - i₂ + i₁ = 2 * i₁ - i₂ := by ring
    have e2 : 0 + (j₁ - j₂) + j₁ = 2 * j₁ - j₂ := by ring
    have e3 : i₁ - i₂ + -i₁ = -i₂ := by ring
    have e4 : 0 + (j₁ - j₂) + -j₁ = -j₂ := by ring
    have e5 : 0 + -(j₁ - j₂) + j₁ = j₂ := by ring
    have e6 : 0 + -(j₁ - j₂) + -j₁ = j₂ - 2 * j₁ := by ring
    have e7 : -(i₁ - i₂) + i₁ = i₂ := by ring
    have e8 : -(i₁ - i₂) + -i₁ = i₂ - 2 * i₁ := by ring
    rw [e1, e2, e3, e4, e5, e6, e7, e8]
    abel
  have hpos : h.coeff (elem i₂ j₂) ≠ 0 := by
    rw [hlist, coeff_list_sum_single_one_ne_zero]
    simp [L]
  have hmem2 : elem i₂ (-j₂) ∈ A.basicSet (elem i₂ j₂) := by
    rw [h2]
    simp
  have hceq := (A.mem_iff_coeff_eq_basicSet.mp hh) (elem i₂ j₂) (elem i₂ (-j₂)) hmem2
  have hpos' : h.coeff (elem i₂ (-j₂)) ≠ 0 := by
    rwa [hceq]
  rw [hlist, coeff_list_sum_single_one_ne_zero] at hpos'
  simp only [L, List.mem_cons, List.not_mem_nil, or_false, elem_eq_iff] at hpos'
  omega

/-- If both `⟨a⟩` and `⟨b⟩` are symmetric, then `A` is either `typeII F` or `typeIV F`. -/
theorem subcase_2_2 {F : Type*} [Field F] [CharZero F] (A : SchurRing F Z2)
    (hA : ∀ i : ℤ, A.basicSet (elem i 0) = {elem i 0, elem (-i) 0})
    (hD : A.basicSet genB = {genB, genB⁻¹}) :
    A = typeII F ∨ A = typeIV F := by
  have hA_sub : A.IsASubgroup (Subgroup.zpowers (genA ^ (1 : ℤ))) := by
    rw [zpow_one, isASubgroup_def, isASet_def]
    intro g hg x hx
    rcases elem_surjective g with ⟨i, j, rfl⟩
    rw [SetLike.mem_coe, mem_zpowers_genA_iff] at hg
    subst hg
    rw [Finset.mem_coe, hA i, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact (mem_zpowers_genA_iff _ 0).mpr rfl
  have hNoSing : ∀ i j : ℤ, j ≠ 0 → ({elem i j} : Finset Z2) ∉ A.basicSets := by
    intro i j hj hsing
    have hcor := corollary_3_1_of_singleton A one_ne_zero hA_sub hj hsing
    dsimp only at hcor
    rw [hD] at hcor
    rcases hcor with h1 | ⟨n₀, hn₀, _, h2⟩ | ⟨n₁, hn₁, _, h3⟩
    · have hmem : genB⁻¹ ∈ ({genB} : Finset Z2) := by
        rw [← h1]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      rw [Finset.mem_singleton, genB_def, elem_inv, elem_eq_iff] at hmem
      omega
    · have hmem : elem n₀ 1 ∈ ({genB, genB⁻¹} : Finset Z2) := by
        rw [h2]
        exact Finset.mem_insert_self _ _
      simp only [Finset.mem_insert, Finset.mem_singleton, genB_def, elem_inv, elem_eq_iff] at hmem
      omega
    · have hmem : elem n₁ 1 ∈ ({genB, genB⁻¹} : Finset Z2) := by
        rw [h3]
        exact Finset.mem_insert_self _ _
      simp only [Finset.mem_insert, Finset.mem_singleton, genB_def, elem_inv, elem_eq_iff] at hmem
      omega
  have hB : ∀ j : ℤ, A.basicSet (elem 0 j) = {elem 0 j, elem 0 (-j)} :=
    basicSet_elem_zero_of_pair A hD
  let S : ℤ → ℤ → Finset Z2 := fun i j ↦
    {elem i j, elem i (-j), elem (-i) j, elem (-i) (-j)}
  have hrect : ∀ i j : ℤ, A.IsASet (S i j : Set Z2) := by
    intro i j
    have hAi : A.IsASet (({elem i 0, elem (-i) 0} : Finset Z2) : Set Z2) := by
      rw [← hA i]
      exact A.isASet_basicSet (elem i 0)
    have hBj : A.IsASet (({elem 0 j, elem 0 (-j)} : Finset Z2) : Set Z2) := by
      rw [← hB j]
      exact A.isASet_basicSet (elem 0 j)
    have hmul := A.isASet_mul_finset hAi hBj
    have heq :
        ({elem i 0, elem (-i) 0} : Finset Z2) * ({elem 0 j, elem 0 (-j)} : Finset Z2) = S i j := by
      ext x
      simp only [S, Finset.mem_mul, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨a, rfl | rfl, b, rfl | rfl, rfl⟩ <;> simp
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨elem i 0, Or.inl rfl, elem 0 j, Or.inl rfl, by simp⟩
        · exact ⟨elem i 0, Or.inl rfl, elem 0 (-j), Or.inr rfl, by simp⟩
        · exact ⟨elem (-i) 0, Or.inr rfl, elem 0 j, Or.inl rfl, by simp⟩
        · exact ⟨elem (-i) 0, Or.inr rfl, elem 0 (-j), Or.inr rfl, by simp⟩
    rwa [heq] at hmul
  have hdich : ∀ i j : ℤ, i ≠ 0 → j ≠ 0 →
      A.basicSet (elem i j) = {elem i j, elem (-i) (-j)} ∨ A.basicSet (elem i j) = S i j := by
    intro i j hi hj
    have hsub : A.basicSet (elem i j) ⊆ S i j :=
      Finset.coe_subset.mp (hrect i j (elem i j) (by simp [S]))
    have hnot_sdiff_sing : ∀ a b : ℤ, b ≠ 0 →
        (S i j : Set Z2) \ (A.basicSet (elem i j) : Set Z2) = {elem a b} → False := by
      intro a b hb hsd
      have haset : A.IsASet ({elem a b} : Set Z2) := by
        rw [← hsd]
        exact A.isASet_sdiff (hrect i j) (A.isASet_basicSet (elem i j))
      exact hNoSing a b hb (A.singleton_mem_basicSets_of_isASet haset)
    by_cases h1 : elem i (-j) ∈ A.basicSet (elem i j)
    · by_cases h2 : elem (-i) j ∈ A.basicSet (elem i j)
      · by_cases h3 : elem (-i) (-j) ∈ A.basicSet (elem i j)
        · right
          apply Finset.Subset.antisymm hsub
          intro x hx
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · exact A.mem_basicSet_self (elem i j)
          · exact h1
          · exact h2
          · exact h3
        · exfalso
          refine hnot_sdiff_sing (-i) (-j) (neg_ne_zero.mpr hj) ?_
          ext x
          simp only [Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff]
          constructor
          · rintro ⟨hxS, hxD⟩
            simp only [S, Finset.mem_insert, Finset.mem_singleton] at hxS
            rcases hxS with rfl | rfl | rfl | rfl
            · exact False.elim (hxD (A.mem_basicSet_self _))
            · exact False.elim (hxD h1)
            · exact False.elim (hxD h2)
            · rfl
          · rintro rfl
            exact ⟨by simp [S], h3⟩
      · by_cases h3 : elem (-i) (-j) ∈ A.basicSet (elem i j)
        · exfalso
          refine hnot_sdiff_sing (-i) j hj ?_
          ext x
          simp only [Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff]
          constructor
          · rintro ⟨hxS, hxD⟩
            simp only [S, Finset.mem_insert, Finset.mem_singleton] at hxS
            rcases hxS with rfl | rfl | rfl | rfl
            · exact False.elim (hxD (A.mem_basicSet_self _))
            · exact False.elim (hxD h1)
            · rfl
            · exact False.elim (hxD h3)
          · rintro rfl
            exact ⟨by simp [S], h2⟩
        · exfalso
          refine subcase_2_2_not_horiz A hA hi hj ?_
          ext x
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hx
            have hxS := hsub hx
            simp only [S, Finset.mem_insert, Finset.mem_singleton] at hxS
            rcases hxS with rfl | rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact False.elim (h2 hx)
            · exact False.elim (h3 hx)
          · rintro (rfl | rfl)
            · exact A.mem_basicSet_self _
            · exact h1
    · by_cases h2 : elem (-i) j ∈ A.basicSet (elem i j)
      · by_cases h3 : elem (-i) (-j) ∈ A.basicSet (elem i j)
        · exfalso
          refine hnot_sdiff_sing i (-j) (neg_ne_zero.mpr hj) ?_
          ext x
          simp only [Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff]
          constructor
          · rintro ⟨hxS, hxD⟩
            simp only [S, Finset.mem_insert, Finset.mem_singleton] at hxS
            rcases hxS with rfl | rfl | rfl | rfl
            · exact False.elim (hxD (A.mem_basicSet_self _))
            · rfl
            · exact False.elim (hxD h2)
            · exact False.elim (hxD h3)
          · rintro rfl
            exact ⟨by simp [S], h1⟩
        · exfalso
          refine subcase_2_2_not_vert A hB hi hj ?_
          ext x
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hx
            have hxS := hsub hx
            simp only [S, Finset.mem_insert, Finset.mem_singleton] at hxS
            rcases hxS with rfl | rfl | rfl | rfl
            · exact Or.inl rfl
            · exact False.elim (h1 hx)
            · exact Or.inr rfl
            · exact False.elim (h3 hx)
          · rintro (rfl | rfl)
            · exact A.mem_basicSet_self _
            · exact h2
      · by_cases h3 : elem (-i) (-j) ∈ A.basicSet (elem i j)
        · left
          ext x
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hx
            have hxS := hsub hx
            simp only [S, Finset.mem_insert, Finset.mem_singleton] at hxS
            rcases hxS with rfl | rfl | rfl | rfl
            · exact Or.inl rfl
            · exact False.elim (h1 hx)
            · exact False.elim (h2 hx)
            · exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact A.mem_basicSet_self _
            · exact h3
        · exfalso
          have hsing : A.basicSet (elem i j) = {elem i j} := by
            ext x
            simp only [Finset.mem_singleton]
            constructor
            · intro hx
              have hxS := hsub hx
              simp only [S, Finset.mem_insert, Finset.mem_singleton] at hxS
              rcases hxS with rfl | rfl | rfl | rfl
              · rfl
              · exact False.elim (h1 hx)
              · exact False.elim (h2 hx)
              · exact False.elim (h3 hx)
            · rintro rfl
              exact A.mem_basicSet_self _
          exact hNoSing i j hj (hsing ▸ A.basicSet_mem (elem i j))
  by_cases hex : ∃ i₁ j₁ : ℤ, i₁ ≠ 0 ∧ j₁ ≠ 0 ∧
      A.basicSet (elem i₁ j₁) = {elem i₁ j₁, elem (-i₁) (-j₁)}
  · left
    rcases hex with ⟨i₁, j₁, hi₁, hj₁, h1⟩
    apply schurRing_eq_of_forall_basicSet
    intro i j
    rw [typeII_basicSet]
    by_cases hi : i = 0
    · subst hi
      simp [hB j]
    · by_cases hj : j = 0
      · subst hj
        simp [hA i]
      · rcases hdich i j hi hj with hpair | hfour
        · exact hpair
        · exact False.elim (subcase_2_2_no_mix A hA hB hi₁ hj₁ hi hj h1 hfour)
  · right
    push Not at hex
    apply schurRing_eq_of_forall_basicSet
    intro i j
    rw [typeIV_basicSet]
    by_cases hi : i = 0
    · subst hi
      rw [hB j]
      ext x
      simp
    · by_cases hj : j = 0
      · subst hj
        rw [hA i]
        ext x
        simp
      · rcases hdich i j hi hj with hpair | hfour
        · exact False.elim (hex i j hi hj hpair)
        · exact hfour

/-- If every power of `a` has symmetric basic set `{a^i, a^{-i}}` and the basic set of `b` is
`{a^n b, b}` for nonzero `n`, then `A` equals `typeVI F n`. -/
theorem subcase_2_3 {F : Type*} [Field F] [CharZero F] (A : SchurRing F Z2)
    (hA : ∀ i : ℤ, A.basicSet (elem i 0) = {elem i 0, elem (-i) 0})
    {n : ℤ} (hn : n ≠ 0)
    (hD : A.basicSet genB = {elem n 1, genB}) :
    A = typeVI F n := by
  apply schurRing_eq_of_forall_basicSet
  intro i j
  rw [typeVI_basicSet]
  by_cases hj : j = 0
  · subst hj
    rw [hA i]
    ext x
    simp only [mul_zero, zero_sub, Finset.mem_insert, Finset.mem_singleton]
    tauto
  · have hnj : n * j ≠ 0 := mul_ne_zero hn hj
    have hD_aset : A.IsASet (({elem n 1, genB} : Finset Z2) : Set Z2) := by
      rw [← hD]
      exact A.isASet_basicSet genB
    have himg := (isASet_image_zpow_Z2 A hj hD_aset).1
    have himg_eq :
        ({elem n 1, genB} : Finset Z2).image (fun g : Z2 ↦ g ^ j) =
          {elem (n * j) j, elem 0 j} := by
      ext x
      simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨g, rfl | rfl, rfl⟩
        · left
          rw [elem_zpow, mul_comm j n, mul_one]
        · right
          exact genB_zpow j
      · rintro (rfl | rfl)
        · exact ⟨elem n 1, Or.inl rfl, by rw [elem_zpow, mul_comm j n, mul_one]⟩
        · exact ⟨genB, Or.inr rfl, genB_zpow j⟩
    rw [himg_eq] at himg
    have hne_dj : elem (n * j) j ≠ elem 0 j := by
      intro h
      rw [elem_eq_iff] at h
      exact hnj h.1
    let dj : MonoidAlgebra F Z2 :=
      MonoidAlgebra.single (elem (n * j) j) 1 + MonoidAlgebra.single (elem 0 j) 1
    have hdj : dj ∈ A := by
      have hmem := (A.isASet_finset_iff_simpleQuantity_mem _).mp himg
      rw [simpleQuantity_def, Finset.sum_pair hne_dj] at hmem
      exact hmem
    have hsym_mem : ∀ m : ℤ, symA F m ∈ A := fun m ↦ by
      apply symA_mem A
      rw [← Finset.coe_singleton, ← Finset.coe_insert, ← hA m]
      exact A.isASet_basicSet (elem m 0)
    let k : MonoidAlgebra F Z2 := symA F i * dj
    have hk : k ∈ A := A.mul_mem (hsym_mem i) hdj
    let Lk : List Z2 :=
      [elem (i + n * j) j, elem i j, elem (n * j - i) j, elem (-i) j]
    have hk_list : k = (Lk.map fun g ↦ MonoidAlgebra.single g (1 : F)).sum := by
      simp only [k, symA_def, dj, Lk, mul_add, add_mul, MonoidAlgebra.single_mul_single,
        mul_one, elem_mul, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have e1 : 0 + j = j := zero_add j
      have e3 : -i + n * j = n * j - i := by ring
      rw [e1, e3]
      abel
    by_cases h2 : 2 * i = n * j
    · have hi : i ≠ 0 := by omega
      have hnj_sub : n * j - i = i := by omega
      have hpair_eq : ({elem (n * j - i) j, elem i j} : Finset Z2) = {elem i j} := by
        rw [hnj_sub, Finset.pair_eq_singleton]
      rw [hpair_eq]
      have hkc : k.coeff (elem i j) = (2 : F) := by
        rw [hk_list, coeff_list_sum_single_one]
        have hcount : Lk.count (elem i j) = 2 := by
          have hni : -i ≠ i := by omega
          simp [Lk, hnj_sub, hni, hn, hj]
        rw [hcount]
        norm_num
      ext x
      simp only [Finset.mem_singleton]
      constructor
      · intro hx
        by_contra hxi
        have hceq := (A.mem_iff_coeff_eq_basicSet.mp hk) (elem i j) x hx
        rw [hkc, hk_list, coeff_list_sum_single_one] at hceq
        have hcnt_le : Lk.count x ≤ 1 := by
          have h14 : elem (i + n * j) j ≠ elem (-i) j := by
            intro h; rw [elem_eq_iff] at h; omega
          simp only [Lk, hnj_sub, List.count_cons, List.count_nil, beq_iff_eq, Ne.symm hxi,
            ↓reduceIte]
          split_ifs with h1 h2
          · rw [h1, h2] at h14
            exact False.elim (h14 rfl)
          · omega
          · omega
          · omega
        have hnat : Lk.count x = 2 := by
          exact Nat.cast_injective (R := F) (by simpa using hceq)
        omega
      · rintro rfl
        exact A.mem_basicSet_self (elem i j)
    · let l : MonoidAlgebra F Z2 := symA F (i - n * j) * dj
      have hl : l ∈ A := A.mul_mem (hsym_mem (i - n * j)) hdj
      let Ll : List Z2 :=
        [elem i j, elem (i - n * j) j, elem (2 * n * j - i) j, elem (n * j - i) j]
      have hl_list : l = (Ll.map fun g ↦ MonoidAlgebra.single g (1 : F)).sum := by
        simp only [l, symA_def, dj, Ll, mul_add, add_mul, MonoidAlgebra.single_mul_single,
          mul_one, elem_mul, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        have e1 : i - n * j + n * j = i := by ring
        have e2 : 0 + j = j := zero_add j
        have e4 : -(i - n * j) + n * j = 2 * n * j - i := by ring
        have e5 : -(i - n * j) = n * j - i := by ring
        rw [e1, e2, e4, e5]
        abel
      have hhad : hadamard k l ∈ A := A.hadamard_mem hk hl
      have hsupp :
          (hadamard k l).coeff.support = {elem (n * j - i) j, elem i j} := by
        rw [support_hadamard]
        ext x
        simp only [Finset.mem_inter, Finsupp.mem_support_iff, Finset.mem_insert,
          Finset.mem_singleton]
        rw [hk_list, hl_list, coeff_list_sum_single_one_ne_zero,
          coeff_list_sum_single_one_ne_zero]
        rcases elem_surjective x with ⟨a, b, rfl⟩
        simp only [Lk, Ll, List.mem_cons, List.not_mem_nil, or_false, elem_eq_iff]
        have h2nj : 2 * n * j = 2 * (n * j) := mul_assoc 2 n j
        rw [h2nj]
        omega
      have haset : A.IsASet (({elem (n * j - i) j, elem i j} : Finset Z2) : Set Z2) := by
        rw [← hsupp]
        exact A.isASet_support hhad
      have hsub : A.basicSet (elem i j) ⊆ {elem (n * j - i) j, elem i j} :=
        Finset.coe_subset.mp (haset (elem i j) (by simp))
      have hmem_other : elem (n * j - i) j ∈ A.basicSet (elem i j) := by
        by_contra hnot
        have hsing1 : A.basicSet (elem i j) = {elem i j} := by
          ext x
          simp only [Finset.mem_singleton]
          constructor
          · intro hx
            have hx' := hsub hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
            rcases hx' with rfl | rfl
            · exact False.elim (hnot hx)
            · rfl
          · rintro rfl
            exact A.mem_basicSet_self (elem i j)
        have hne_pair : elem (n * j - i) j ≠ elem i j := by
          intro h
          rw [elem_eq_iff] at h
          omega
        have hsd_eq :
            (({elem (n * j - i) j, elem i j} : Finset Z2) : Set Z2) \
              (A.basicSet (elem i j) : Set Z2) = {elem (n * j - i) j} := by
          rw [hsing1]
          ext x
          simp only [Set.mem_sdiff, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton,
            Set.mem_singleton_iff]
          constructor
          · rintro ⟨rfl | rfl, hne⟩
            · rfl
            · exact False.elim (hne rfl)
          · rintro rfl
            exact ⟨Or.inl rfl, hne_pair⟩
        have hsing2_aset : A.IsASet ({elem (n * j - i) j} : Set Z2) := by
          rw [← hsd_eq]
          exact A.isASet_sdiff haset (A.isASet_basicSet (elem i j))
        have hsing1_mem : ({elem i j} : Finset Z2) ∈ A.basicSets :=
          hsing1 ▸ A.basicSet_mem (elem i j)
        have hsing2_mem : ({elem (n * j - i) j} : Finset Z2) ∈ A.basicSets :=
          A.singleton_mem_basicSets_of_isASet hsing2_aset
        have hsing_diff : ({elem (2 * i - n * j) 0} : Finset Z2) ∈ A.basicSets := by
          have hinv := A.singleton_inv_mem_basicSets hsing2_mem
          have hprod := A.singleton_mul_mem_basicSets hsing1_mem hinv
          have hcalc : elem i j * (elem (n * j - i) j)⁻¹ = elem (2 * i - n * j) 0 := by
            rw [elem_inv, elem_mul, elem_eq_iff]
            constructor <;> ring
          rwa [hcalc] at hprod
        have hbas_diff : A.basicSet (elem (2 * i - n * j) 0) = {elem (2 * i - n * j) 0} :=
          A.basicSet_eq_of_mem hsing_diff (Finset.mem_singleton_self _)
        have hmem_neg : elem (-(2 * i - n * j)) 0 ∈ A.basicSet (elem (2 * i - n * j) 0) := by
          rw [hA (2 * i - n * j)]
          simp
        rw [hbas_diff, Finset.mem_singleton, elem_eq_iff] at hmem_neg
        omega
      apply Finset.Subset.antisymm hsub
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hmem_other
      · exact A.mem_basicSet_self (elem i j)

/-- Impossibility of the remaining pairing `{a^n b⁻¹, b}` when `⟨a⟩` is symmetric: squaring the
simple quantity of `b`'s basic set yields coefficient `2` at `a^n` and `0` at `a^{-n}`. -/
theorem subcase_2_4_impossible {F : Type*} [Field F] [CharZero F]
    (A : SchurRing F Z2)
    (hA : ∀ i : ℤ, A.basicSet (elem i 0) = {elem i 0, elem (-i) 0})
    {n : ℤ} (hn : n ≠ 0)
    (hD : A.basicSet genB = {elem n (-1), genB}) : False := by
  have hne : elem n (-1) ≠ genB := by
    intro h
    rw [genB_def, elem_eq_iff] at h
    omega
  let α : MonoidAlgebra F Z2 :=
    MonoidAlgebra.single (elem n (-1)) 1 + MonoidAlgebra.single genB 1
  have hα : α ∈ A := by
    have hmem := A.simpleQuantity_mem_of_mem_basicSets (A.basicSet_mem genB)
    rw [hD, simpleQuantity_def, Finset.sum_pair hne] at hmem
    exact hmem
  have hsq : α * α ∈ A := A.mul_mem hα hα
  let L : List Z2 := [elem (2 * n) (-2), elem n 0, elem n 0, elem 0 2]
  have hlist : α * α = (L.map fun g ↦ MonoidAlgebra.single g (1 : F)).sum := by
    simp only [α, genB_def, L, mul_add, add_mul, MonoidAlgebra.single_mul_single, mul_one,
      elem_mul, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have e1 : n + n = 2 * n := by ring
    have e2 : (-1 : ℤ) + -1 = -2 := by ring
    have e4 : (-1 : ℤ) + 1 = 0 := by ring
    have e5 : 0 + n = n := zero_add n
    have e6 : (1 : ℤ) + -1 = 0 := by ring
    have e7 : (1 : ℤ) + 1 = 2 := by ring
    rw [e1, e2, e4, e5, e6, e7]
    abel
  have hc_pos : (α * α).coeff (elem n 0) = (2 : F) := by
    rw [hlist, coeff_list_sum_single_one]
    have hcount : L.count (elem n 0) = 2 := by
      simp [L]
    rw [hcount]
    norm_num
  have hc_zero : (α * α).coeff (elem (-n) 0) = 0 := by
    rw [hlist, coeff_list_sum_single_one]
    have hnot : elem (-n) 0 ∉ L := by
      simp only [L, List.mem_cons, List.not_mem_nil, or_false, elem_eq_iff]
      omega
    rw [List.count_eq_zero.mpr hnot, Nat.cast_zero]
  have hmemA : elem (-n) 0 ∈ A.basicSet (elem n 0) := by
    rw [hA n]
    simp
  have hceq := (A.mem_iff_coeff_eq_basicSet.mp hsq) (elem n 0) (elem (-n) 0) hmemA
  rw [hc_zero, hc_pos] at hceq
  exact (two_ne_zero (α := F)) hceq.symm

/-! ### Disproof of the Claimed Eighth Partition and Non-Traditionality Checks -/

/-- No Schur ring over `Z2` over a field of characteristic zero has basic-set partition
`typeVIIIPartition n`, for any integer `n`. -/
theorem not_exists_typeVIII_schurRing {F : Type*} [Field F] [CharZero F] (n : ℤ) :
    ¬ ∃ A : SchurRing F Z2, A.basicSets = typeVIIIPartition n := by
  rintro ⟨A, hA⟩
  have hA_axis : ∀ i : ℤ, A.basicSet (elem i 0) = {elem i 0, elem (-i) 0} := by
    intro i
    have hmem : ({elem i 0, elem (-i) 0} : Finset Z2) ∈ A.basicSets := by
      rw [hA, typeVIIIPartition_def]
      exact Or.inl ⟨i, rfl⟩
    exact A.basicSet_eq_of_mem hmem (Finset.mem_insert_self _ _)
  by_cases hn : n = 0
  · subst hn
    have hpair_mem : ({elem 1 (-1), elem 1 1} : Finset Z2) ∈ A.basicSets := by
      rw [hA, typeVIIIPartition_def]
      exact Or.inr ⟨1, 1, one_ne_zero, by simp⟩
    have hne : elem 1 (-1) ≠ elem 1 1 := by
      intro h; rw [elem_eq_iff] at h; omega
    let α : MonoidAlgebra F Z2 :=
      MonoidAlgebra.single (elem 1 (-1)) 1 + MonoidAlgebra.single (elem 1 1) 1
    have hα : α ∈ A := by
      have hmem := A.simpleQuantity_mem_of_mem_basicSets hpair_mem
      rw [simpleQuantity_def, Finset.sum_pair hne] at hmem
      exact hmem
    have hsq : α * α ∈ A := A.mul_mem hα hα
    let L : List Z2 := [elem 2 (-2), elem 2 0, elem 2 0, elem 2 2]
    have hlist : α * α = (L.map fun g ↦ MonoidAlgebra.single g (1 : F)).sum := by
      simp only [α, L, mul_add, add_mul, MonoidAlgebra.single_mul_single, mul_one, elem_mul,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have e1 : (1 : ℤ) + 1 = 2 := by ring
      have e2 : (-1 : ℤ) + -1 = -2 := by ring
      have e3 : (-1 : ℤ) + 1 = 0 := by ring
      have e4 : (1 : ℤ) + -1 = 0 := by ring
      rw [e1, e2, e3, e4]
      abel
    have hc_pos : (α * α).coeff (elem 2 0) = (2 : F) := by
      rw [hlist, coeff_list_sum_single_one]
      have hcount : L.count (elem 2 0) = 2 := by
        simp [L]
      rw [hcount]
      norm_num
    have hc_zero : (α * α).coeff (elem (-2) 0) = 0 := by
      rw [hlist, coeff_list_sum_single_one]
      have hnot : elem (-2) 0 ∉ L := by
        simp only [L, List.mem_cons, List.not_mem_nil, or_false, elem_eq_iff]
        omega
      rw [List.count_eq_zero.mpr hnot, Nat.cast_zero]
    have hmem2 : elem (-2) 0 ∈ A.basicSet (elem 2 0) := by
      rw [hA_axis 2]
      simp
    have hceq := (A.mem_iff_coeff_eq_basicSet.mp hsq) (elem 2 0) (elem (-2) 0) hmem2
    rw [hc_zero, hc_pos] at hceq
    exact (two_ne_zero (α := F)) hceq.symm
  · have hD_mem : ({elem n (-1), genB} : Finset Z2) ∈ A.basicSets := by
      rw [hA, typeVIIIPartition_def]
      exact Or.inr ⟨0, 1, one_ne_zero, by simp [genB_def]⟩
    have hD : A.basicSet genB = {elem n (-1), genB} :=
      A.basicSet_eq_of_mem hD_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    exact subcase_2_4_impossible A hA_axis hn hD

/-- For every integer `n` and finite subgroup `K ≤ Aut(Z2)`, the orbit Schur ring associated to
`K` cannot have basic-set partition `typeVIIIPartition n`. -/
theorem not_orbit_typeVIIIPartition {F : Type*} [Field F] (n : ℤ)
    (K : Subgroup (MulAut Z2)) [Finite K] :
    (SchurRing.orbit F K).basicSets ≠ typeVIIIPartition n := by
  intro hEq
  let A := SchurRing.orbit F K
  have hmemA : ({elem 1 0, elem (-1) 0} : Finset Z2) ∈ A.basicSets := by
    rw [hEq, typeVIIIPartition_def]
    exact Or.inl ⟨1, rfl⟩
  have hmemB : ({elem n (-1), elem 0 1} : Finset Z2) ∈ A.basicSets := by
    rw [hEq, typeVIIIPartition_def]
    exact Or.inr ⟨0, 1, one_ne_zero, by simp⟩
  have hmemAB : ({elem (n + 1) (-1), elem 1 1} : Finset Z2) ∈ A.basicSets := by
    rw [hEq, typeVIIIPartition_def]
    exact Or.inr ⟨1, 1, one_ne_zero, by simp⟩
  have hbasA : A.basicSet (elem 1 0) = {elem 1 0, elem (-1) 0} :=
    A.basicSet_eq_of_mem hmemA (Finset.mem_insert_self _ _)
  have hbasB : A.basicSet (elem 0 1) = {elem n (-1), elem 0 1} :=
    A.basicSet_eq_of_mem hmemB (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hbasAB : A.basicSet (elem 1 1) = {elem (n + 1) (-1), elem 1 1} :=
    A.basicSet_eq_of_mem hmemAB (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hnegA : elem (-1) 0 ∈ A.basicSet (elem 1 0) := by
    rw [hbasA]
    simp
  rcases (SchurRing.mem_orbit_basicSet_iff F K (elem 1 0) (elem (-1) 0)).mp hnegA with
    ⟨σ, hσK, hσa⟩
  have hσb : σ (elem 0 1) ∈ A.basicSet (elem 0 1) :=
    (SchurRing.mem_orbit_basicSet_iff F K (elem 0 1) (σ (elem 0 1))).mpr ⟨σ, hσK, rfl⟩
  have hσab : σ (elem 1 1) ∈ A.basicSet (elem 1 1) :=
    (SchurRing.mem_orbit_basicSet_iff F K (elem 1 1) (σ (elem 1 1))).mpr ⟨σ, hσK, rfl⟩
  have hprod : elem 1 1 = elem 1 0 * elem 0 1 := by simp
  have hσab_mul : σ (elem 1 1) = elem (-1) 0 * σ (elem 0 1) := by
    rw [hprod, map_mul, hσa]
  rw [hσab_mul, hbasAB, Finset.mem_insert, Finset.mem_singleton] at hσab
  rw [hbasB, Finset.mem_insert, Finset.mem_singleton] at hσb
  rcases hσb with hσb1 | hσb2
  · rw [hσb1, elem_mul, elem_eq_iff, elem_eq_iff] at hσab
    omega
  · rw [hσb2, elem_mul, elem_eq_iff, elem_eq_iff] at hσab
    omega

/-- No nontrivial tensor-product Schur ring over `Z2` has basic-set partition `typeVIIIPartition n`.
-/
theorem not_tensorProd_typeVIIIPartition {F : Type*} [Field F] (n : ℤ)
    {H K : Subgroup Z2} (hH : H ≠ ⊥) (hK : K ≠ ⊥)
    (e : H × K ≃* Z2) (he : ∀ h k, e (h, k) = (h : Z2) * (k : Z2))
    (A₁ : SchurRing F H) (A₂ : SchurRing F K) :
    (SchurRing.mapEquiv e (A₁.tensorProd A₂)).basicSets ≠ typeVIIIPartition n := by
  intro hEq
  let A := SchurRing.mapEquiv e (A₁.tensorProd A₂)
  have hcard_le : ∀ D ∈ A.basicSets, D.card ≤ 2 := by
    intro D hD
    rw [hEq, typeVIIIPartition_def] at hD
    rcases hD with ⟨i, rfl⟩ | ⟨i, j, _, rfl⟩
    · exact Finset.card_le_two
    · exact Finset.card_le_two
  have hcard_ne_one : ∀ g : Z2, g ≠ 1 → (A.basicSet g).card = 2 := by
    intro g hg
    rcases elem_surjective g with ⟨i, j, rfl⟩
    by_cases hj : j = 0
    · subst hj
      have hi : i ≠ 0 := by
        intro hi0
        exact hg (by simp [hi0])
      have hmem : ({elem i 0, elem (-i) 0} : Finset Z2) ∈ A.basicSets := by
        rw [hEq, typeVIIIPartition_def]
        exact Or.inl ⟨i, rfl⟩
      rw [A.basicSet_eq_of_mem hmem (Finset.mem_insert_self _ _)]
      exact Finset.card_pair (by intro h; rw [elem_eq_iff] at h; omega)
    · have hmem : ({elem (n * j + i) (-j), elem i j} : Finset Z2) ∈ A.basicSets := by
        rw [hEq, typeVIIIPartition_def]
        exact Or.inr ⟨i, j, hj, rfl⟩
      rw [A.basicSet_eq_of_mem hmem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))]
      exact Finset.card_pair (by intro h; rw [elem_eq_iff] at h; omega)
  have hexH : ∃ h : H, (h : Z2) ≠ 1 := by
    by_contra h
    push Not at h
    apply hH
    rw [eq_bot_iff]
    intro x hx
    exact Subgroup.mem_bot.mpr (h ⟨x, hx⟩)
  have hexK : ∃ k : K, (k : Z2) ≠ 1 := by
    by_contra h
    push Not at h
    apply hK
    rw [eq_bot_iff]
    intro x hx
    exact Subgroup.mem_bot.mpr (h ⟨x, hx⟩)
  rcases hexH with ⟨h, hh⟩
  rcases hexK with ⟨k, hk⟩
  have hcard1 : (A₁.basicSet h).card = 2 := by
    have hbas : A.basicSet (e (h, 1)) =
        (A₁.basicSet h ×ˢ A₂.basicSet 1).map (e : H × K ≃ Z2).toEmbedding := by
      change (SchurRing.mapEquiv e (A₁.tensorProd A₂)).basicSet (e (h, 1)) = _
      rw [SchurRing.mapEquiv_basicSet_apply, SchurRing.tensorProd_basicSet]
    have hne : e (h, 1) ≠ 1 := by
      rw [he h 1, OneMemClass.coe_one, mul_one]
      exact hh
    have hc := hcard_ne_one (e (h, 1)) hne
    rw [hbas, Finset.card_map, Finset.card_product, A₂.basicSet_one, Finset.card_singleton,
      mul_one] at hc
    exact hc
  have hcard2 : (A₂.basicSet k).card = 2 := by
    have hbas : A.basicSet (e (1, k)) =
        (A₁.basicSet 1 ×ˢ A₂.basicSet k).map (e : H × K ≃ Z2).toEmbedding := by
      change (SchurRing.mapEquiv e (A₁.tensorProd A₂)).basicSet (e (1, k)) = _
      rw [SchurRing.mapEquiv_basicSet_apply, SchurRing.tensorProd_basicSet]
    have hne : e (1, k) ≠ 1 := by
      rw [he 1 k, OneMemClass.coe_one, one_mul]
      exact hk
    have hc := hcard_ne_one (e (1, k)) hne
    rw [hbas, Finset.card_map, Finset.card_product, A₁.basicSet_one, Finset.card_singleton,
      one_mul] at hc
    exact hc
  have hbasHK : A.basicSet (e (h, k)) =
      (A₁.basicSet h ×ˢ A₂.basicSet k).map (e : H × K ≃ Z2).toEmbedding := by
    change (SchurRing.mapEquiv e (A₁.tensorProd A₂)).basicSet (e (h, k)) = _
    rw [SchurRing.mapEquiv_basicSet_apply, SchurRing.tensorProd_basicSet]
  have hle := hcard_le (A.basicSet (e (h, k))) (A.basicSet_mem (e (h, k)))
  rw [hbasHK, Finset.card_map, Finset.card_product, hcard1, hcard2] at hle
  omega

end Papers.arxiv_2402_00383
