module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ted Dobson, Gregory Robson, "On the BCI
   Problem", arXiv:2411.07652, https://arxiv.org/abs/2411.07652. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07652.SemidirectReduction
public import Papers.arxiv_2411_07652.ConnectedCriteria
public import Papers.arxiv_2411_07652.DisconnectedCriteria

import Mathlib.GroupTheory.OrderOfElement

public import Papers.arxiv_2411_07652.DoubleCoverStability

/-!
# Odd-Order Shift Rigidity and Abelian Haar Isomorphism Reductions

This module formalizes Section 5 (Lemma 5.5, Theorem 5.6, Theorem 5.7, and Corollary 5.8) of
Dobson and Robson ("On the BCI Problem", arXiv:2411.07652v1) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2411.07652».odd_symm_semidirect_conj_eq_one`,
  `Papers.«arxiv-2411.07652».haarCayleySemidirectDirectProdEquiv`,
  `Papers.«arxiv-2411.07652».lemma_5_4_a_eq_one_and_direct_prod`,
  `Papers.«arxiv-2411.07652».lemma_5_4_shifted_a_eq_one_and_direct_prod`,
  `Papers.«arxiv-2411.07652».\
isNontriviallyUnstableCayley_iff_isNontriviallyUnstableGraph_mulCayley`:
  odd-order symmetric shift rigidity (`a = 1`), direct-product decomposition, and equivalence.
* `Papers.«arxiv-2411.07652».haarGraph_iso_reduction_of_not_isNontriviallyUnstableCayley`,
  `Papers.«arxiv-2411.07652».odd_symm_connected_twinFree_haarGraph_aut_eq`,
  `Papers.«arxiv-2411.07652».morris_odd_symm_mulCayley_haarGraph_aut`,
  `Papers.«arxiv-2411.07652».not_isNontriviallyUnstableCayley_of_odd_symm`,
  `Papers.«arxiv-2411.07652».odd_symm_haarGraph_iso_reduction`:
  main four-branch abelian Haar isomorphism reduction, Morris's odd-order symmetric Haar
  automorphism theorem, and the `a = 1` odd-order symmetric reduction corollary.

## Source correspondence

* `main.tex` (arXiv:2411.07652v1):
  * Section 5, L1176 & Lemma 5.5 (`\label{a = 0}`, L1176–1186):
    `odd_symm_semidirect_conj_eq_one`, `odd_symm_semidirect_conj_inv_eq_one`,
    `haarSwap_mem_haarCayleySemidirectSubgroup_of_symm`,
    `haarCayleySemidirectSubgroup_eq_sup_haarSwap_of_symm`,
    `haarCayleySemidirectDirectProdEquiv`, `lemma_5_4_a_eq_one_and_direct_prod`,
    `lemma_5_4_shifted_a_eq_one_and_direct_prod`,
    `isUnstableCayley_iff_isUnstableGraph_mulCayley`,
    `isNontriviallyUnstableCayley_iff_isNontriviallyUnstableGraph_mulCayley`.
  * Section 5, Theorem 5.6 (`\label{iso main}`, L1204–1217):
    `case4_dobson_of_isNontriviallyUnstableCayley`,
    `haarGraph_iso_reduction_of_not_isNontriviallyUnstableCayley`.
  * Section 5, Theorem 5.7 (`\label{Daves result}`, L1225–1227) & Corollary 5.8 (L1231–1233):
    `odd_symm_connected_twinFree_haarGraph_aut_eq`,
    `morris_odd_symm_mulCayley_haarGraph_aut`,
    `not_isNontriviallyUnstableCayley_of_odd_symm`,
    `odd_symm_haarGraph_iso_reduction`,
    `isNontriviallyUnstableGraph_zmod_twelve_circulant`.

## Formalization notes

* **Section 5, Theorem 5.6 (L1205)**:
  As in Theorem 4.5 and Lemma 4.10, under Lemma 2.1's `haarRightUpper a (1, x) = (1, x * a⁻¹)`,
  the conjugated semidirect subgroup is
  `(haarCayleySemidirectSubgroup A (S * {a})).map (MulAut.conj (haarRightUpper a)).toMonoidHom`,
  and Theorem 5.6 separates the degenerate `S = ∅` case (`IsABCIGraph A ∅`).
-/

@[expose] public section

namespace Papers.arxiv_2411_07652

open scoped Pointwise

/-! ### 4. Odd-Order Symmetric Shift Rigidity and Direct-Product Structure -/

section OddSymmShiftRigidity

private lemma set_mul_singleton_one {G : Type*} [Group G] (S : Set G) : S * {(1 : G)} = S := by
  simp

private lemma commInvMulAut_image_eq_of_symm {A : Type*} [CommGroup A] {S : Set A}
    (hinv : S⁻¹ = S) : (commInvMulAut A : A → A) '' S = S := by
  ext x
  have hx : x⁻¹ ∈ S ↔ x ∈ S := by simpa [Set.mem_inv] using Set.ext_iff.mp hinv x
  simp only [Set.mem_image, commInvMulAut_apply]
  exact ⟨by rintro ⟨y, hy, rfl⟩; exact (Set.ext_iff.mp hinv y⁻¹).mp (by simpa using hy),
    fun h ↦ ⟨x⁻¹, hx.mpr h, inv_inv x⟩⟩

private lemma commInvMulAut_mem_digraphAutPermSubgroup_of_symm {A : Type*} [CommGroup A]
    {S : Set A} (hinv : S⁻¹ = S) :
    MulAut.toPerm A (commInvMulAut A) ∈ digraphAutPermSubgroup (Digraph.cayley A S) := by
  rw [mem_digraphAutPermSubgroup_iff, permMapDigraph_mulAut_cayley,
    commInvMulAut_image_eq_of_symm hinv]

/-- **Odd-order symmetric shift rigidity**: on an abelian group `A` of odd order, if `S⁻¹ = S` and
`graphAutPermSubgroup (haarGraph A S)` equals
`(haarCayleySemidirectSubgroup A T).map (MulAut.conj (haarRightUpper a)).toMonoidHom` for any
`T : Set A`, then `a = 1`. -/
theorem odd_symm_semidirect_conj_eq_one {A : Type*} [CommGroup A] (hodd : Odd (Nat.card A))
    {S T : Set A} (hinv : S⁻¹ = S) {a : A}
    (hAut : graphAutPermSubgroup (haarGraph A S) =
      (haarCayleySemidirectSubgroup A T).map (MulAut.conj (haarRightUpper a)).toMonoidHom) :
    a = 1 := by
  let ιA : Equiv.Perm (ZMod 2 × A) := haarLiftAutHom A (commInvMulAut A)
  have hιA_aut : ιA ∈ graphAutPermSubgroup (haarGraph A S) := by
    rw [mem_graphAutPermSubgroup_iff_permMapGraph, permMapGraph_haarLiftAut,
      commInvMulAut_image_eq_of_symm hinv]
  rw [hAut, Subgroup.mem_map] at hιA_aut
  rcases hιA_aut with ⟨φ, hφ_mem, hφ_conj⟩
  have hφ_eq : φ = (haarRightUpper a)⁻¹ * ιA * haarRightUpper a := by
    change haarRightUpper a * φ * (haarRightUpper a)⁻¹ = ιA at hφ_conj; rw [← hφ_conj]; group
  rcases (mem_haarCayleySemidirectSubgroup_iff T φ).mp hφ_mem with ⟨i, σ, _, hφ_decomp⟩
  have hφ01 : φ (0, 1) = (0, 1) := by
    rw [hφ_eq]; change (haarRightUpper a)⁻¹ (ιA (haarRightUpper a (0, 1))) = (0, 1)
    rw [haarRightUpper_inv, haarRightUpper_apply_zero, haarLiftAutHom_apply, commInvMulAut_apply,
      inv_one, haarRightUpper_apply_zero]
  have hi0 : i = 0 := by
    rcases zmodTwo_cases i with rfl | rfl
    · rfl
    · exfalso
      have h1 : (((if (1 : ZMod 2) = 0 then 1 else haarInvSwap A) * haarLiftPerm σ) (0, 1)).1 =
          0 := by rw [← hφ_decomp, hφ01]
      simp [one_ne_zero] at h1
  subst hi0
  have hφ_lift : φ = haarLiftPerm σ := by simpa using hφ_decomp
  have hσ1 : σ 1 = 1 :=
    (congrArg Prod.snd (hφ01.symm.trans (by rw [hφ_lift]; rfl : φ (0, 1) = (0, σ 1)))).symm
  have ha_sq : a ^ 2 = 1 := by
    have h11_rhs : φ (1, 1) = (1, 1) := by rw [hφ_lift, haarLiftPerm_apply, hσ1]
    have h11_lhs : φ (1, 1) = (1, a * a) := by
      rw [hφ_eq]; change (haarRightUpper a)⁻¹ (ιA (haarRightUpper a (1, 1))) = (1, a * a)
      rw [haarRightUpper_inv, haarRightUpper_apply_one, one_mul, haarLiftAutHom_apply,
        commInvMulAut_apply, inv_inv, haarRightUpper_apply_one, inv_inv]
    rw [sq]; exact congrArg Prod.snd (h11_lhs.symm.trans h11_rhs)
  have hord_dvd : orderOf a ∣ Nat.gcd 2 (Nat.card A) :=
    Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one ha_sq) (orderOf_dvd_natCard a)
  rwa [Nat.coprime_two_left.mpr hodd, Nat.dvd_one, orderOf_eq_one_iff] at hord_dvd

/-- Inverse-shift variant of `odd_symm_semidirect_conj_eq_one` for conjugation by
`(haarRightUpper a)⁻¹`. -/
theorem odd_symm_semidirect_conj_inv_eq_one {A : Type*} [CommGroup A] (hodd : Odd (Nat.card A))
    {S T : Set A} (hinv : S⁻¹ = S) {a : A}
    (hAut : graphAutPermSubgroup (haarGraph A S) =
      (haarCayleySemidirectSubgroup A T).map (MulAut.conj (haarRightUpper a)⁻¹).toMonoidHom) :
    a = 1 := by
  rw [haarRightUpper_inv] at hAut
  exact inv_eq_one.mp (odd_symm_semidirect_conj_eq_one hodd hinv hAut)

/-- When `S⁻¹ = S`, the pure coordinate swap `haarSwap A` belongs to
`haarCayleySemidirectSubgroup A S`. -/
theorem haarSwap_mem_haarCayleySemidirectSubgroup_of_symm {A : Type*} [CommGroup A] {S : Set A}
    (hinv : S⁻¹ = S) :
    haarSwap A ∈ haarCayleySemidirectSubgroup A S := by
  have heq : haarSwap A = haarInvSwap A * (haarLiftAutHom A (commInvMulAut A))⁻¹ := by
    rw [haarInvSwap_eq_haarSwap_mul_liftInv, mul_inv_cancel_right]
  rw [heq]
  exact mul_mem (Subgroup.mem_sup_left (Subgroup.subset_closure rfl))
    (inv_mem (Subgroup.mem_sup_right ⟨MulAut.toPerm A (commInvMulAut A),
      commInvMulAut_mem_digraphAutPermSubgroup_of_symm hinv, rfl⟩))

/-- When `S⁻¹ = S`, `haarCayleySemidirectSubgroup A S` decomposes as the join of
`Subgroup.closure {haarSwap A}` and `haarLiftCayleyAutSubgroup A S`. -/
theorem haarCayleySemidirectSubgroup_eq_sup_haarSwap_of_symm {A : Type*} [CommGroup A]
    {S : Set A} (hinv : S⁻¹ = S) :
    haarCayleySemidirectSubgroup A S =
      Subgroup.closure {haarSwap A} ⊔ haarLiftCayleyAutSubgroup A S := by
  apply le_antisymm
  · rw [haarCayleySemidirectSubgroup_def, sup_le_iff, Subgroup.closure_le, Set.singleton_subset_iff]
    refine ⟨?_, le_sup_right⟩
    rw [SetLike.mem_coe, haarInvSwap_eq_haarSwap_mul_liftInv]
    exact mul_mem (Subgroup.mem_sup_left (Subgroup.subset_closure rfl))
      (Subgroup.mem_sup_right ⟨MulAut.toPerm A (commInvMulAut A),
        commInvMulAut_mem_digraphAutPermSubgroup_of_symm hinv, rfl⟩)
  · rw [sup_le_iff, Subgroup.closure_le, Set.singleton_subset_iff]
    exact ⟨haarSwap_mem_haarCayleySemidirectSubgroup_of_symm hinv, le_sup_right⟩

private lemma map_conj_haarRightUpper_one {G : Type*} [Group G]
    (H : Subgroup (Equiv.Perm (ZMod 2 × G))) :
    H.map (MulAut.conj (haarRightUpper (1 : G))).toMonoidHom = H := by
  ext x; simp [haarRightUpper_one]

/-- Every permutation in `haarCayleySemidirectSubgroup A T` acts as
`(i, x) ↦ (i + (φ (0, 1)).1, (φ (0, x)).2)`. -/
theorem haarCayleySemidirectSubgroup_apply_eq {A : Type*} [CommGroup A] {T : Set A}
    {φ : Equiv.Perm (ZMod 2 × A)} (hφ : φ ∈ haarCayleySemidirectSubgroup A T)
    (i : ZMod 2) (x : A) :
    φ (i, x) = (i + (φ (0, 1)).1, (φ (0, x)).2) := by
  rcases (mem_haarCayleySemidirectSubgroup_iff T φ).mp hφ with ⟨k, ρ, _, rfl⟩
  rcases zmodTwo_cases k with rfl | rfl
  · simp
  · simp [one_ne_zero]

/-- Second-coordinate permutation `x ↦ (φ (0, x)).2` extracted from an element `φ` of
`haarCayleySemidirectSubgroup A T`. -/
def haarCayleySemidirectSndPerm {A : Type*} [CommGroup A] {T : Set A}
    (φ : haarCayleySemidirectSubgroup A T) : Equiv.Perm A where
  toFun x := (φ.1 (0, x)).2
  invFun x := (φ.1⁻¹ (0, x)).2
  left_inv x := by
    have h1 := haarCayleySemidirectSubgroup_apply_eq φ.2 0 x
    have h2 := haarCayleySemidirectSubgroup_apply_eq (inv_mem φ.2) (0 + (φ.1 (0, 1)).1)
      (φ.1 (0, x)).2
    have hinv := Equiv.congr_fun (inv_mul_cancel φ.1) (0, x)
    change φ.1⁻¹ (φ.1 (0, x)) = (0, x) at hinv
    rw [h1, h2] at hinv
    exact congrArg Prod.snd hinv
  right_inv x := by
    have h1 := haarCayleySemidirectSubgroup_apply_eq (inv_mem φ.2) 0 x
    have h2 := haarCayleySemidirectSubgroup_apply_eq φ.2 (0 + (φ.1⁻¹ (0, 1)).1)
      (φ.1⁻¹ (0, x)).2
    have hinv := Equiv.congr_fun (mul_inv_cancel φ.1) (0, x)
    change φ.1 (φ.1⁻¹ (0, x)) = (0, x) at hinv
    rw [h1, h2] at hinv
    exact congrArg Prod.snd hinv

/-- When `S⁻¹ = S`, `haarCayleySemidirectSndPerm φ` is a Cayley digraph automorphism of
`Digraph.cayley A S` and reconstructs `φ`. -/
theorem haarCayleySemidirectSndPerm_mem_of_symm {A : Type*} [CommGroup A] {S : Set A}
    (hinv : S⁻¹ = S) (φ : haarCayleySemidirectSubgroup A S) :
    haarCayleySemidirectSndPerm φ ∈ digraphAutPermSubgroup (Digraph.cayley A S) := by
  have hlift : haarLiftPerm (haarCayleySemidirectSndPerm φ) =
      (if (φ.1 (0, 1)).1 = 0 then 1 else haarSwap A) * φ.1 := by
    ext ⟨i, x⟩
    · rcases zmodTwo_cases (φ.1 (0, 1)).1 with h0 | h1
      · simp only [h0, ↓reduceIte, one_mul, haarLiftPerm_apply,
          haarCayleySemidirectSubgroup_apply_eq φ.2 i x, add_zero]
      · simp only [h1, one_ne_zero, ↓reduceIte, Equiv.Perm.mul_apply, haarLiftPerm_apply,
          haarCayleySemidirectSubgroup_apply_eq φ.2 i x, haarSwap_apply]
        exact (zmodTwo_add_one_add_one i).symm
    · rcases zmodTwo_cases (φ.1 (0, 1)).1 with h0 | h1
      · simp only [h0, ↓reduceIte, one_mul, haarLiftPerm_apply,
          haarCayleySemidirectSubgroup_apply_eq φ.2 i x]; rfl
      · simp only [h1, one_ne_zero, ↓reduceIte, Equiv.Perm.mul_apply, haarLiftPerm_apply,
          haarCayleySemidirectSubgroup_apply_eq φ.2 i x, haarSwap_apply]; rfl
  rw [← haarLiftPerm_mem_graphAutPermSubgroup_iff]
  refine haarCayleySemidirectSubgroup_le_graphAutPermSubgroup A S ?_
  rw [hlift]
  refine mul_mem ?_ φ.2
  split_ifs
  · exact one_mem _
  · exact haarSwap_mem_haarCayleySemidirectSubgroup_of_symm hinv

/-- Helper membership proof for `(if m = 0 then 1 else haarSwap A) * haarLiftPerm σ` in
`haarCayleySemidirectSubgroup A S` when `S⁻¹ = S`. -/
theorem swap_mul_lift_mem_haarCayleySemidirectSubgroup_of_symm {A : Type*} [CommGroup A]
    {S : Set A} (hinv : S⁻¹ = S) (i : ZMod 2)
    (σ : digraphAutPermSubgroup (Digraph.cayley A S)) :
    (if i = 0 then 1 else haarSwap A) * haarLiftPerm σ.1 ∈
      haarCayleySemidirectSubgroup A S := by
  refine mul_mem ?_ (Subgroup.mem_sup_right ⟨σ.1, σ.2, rfl⟩)
  split_ifs
  · exact one_mem _
  · exact haarSwap_mem_haarCayleySemidirectSubgroup_of_symm hinv

/-- Explicit direct-product group isomorphism identifying `haarCayleySemidirectSubgroup A S` with
`Multiplicative (ZMod 2) × digraphAutPermSubgroup (Digraph.cayley A S)` whenever `S⁻¹ = S`. -/
def haarCayleySemidirectDirectProdEquiv {A : Type*} [CommGroup A] {S : Set A} (hinv : S⁻¹ = S) :
    haarCayleySemidirectSubgroup A S ≃*
      Multiplicative (ZMod 2) × digraphAutPermSubgroup (Digraph.cayley A S) :=
  MulEquiv.symm
    { toFun := fun p ↦
        ⟨(if p.1.toAdd = 0 then 1 else haarSwap A) * haarLiftPerm p.2.1,
          swap_mul_lift_mem_haarCayleySemidirectSubgroup_of_symm hinv p.1.toAdd p.2⟩
      invFun := fun φ ↦
        (Multiplicative.ofAdd (φ.1 (0, 1)).1,
          ⟨haarCayleySemidirectSndPerm φ, haarCayleySemidirectSndPerm_mem_of_symm hinv φ⟩)
      left_inv := fun ⟨m, ⟨σ, _⟩⟩ ↦
        Prod.ext (Multiplicative.toAdd.injective
          (by rcases zmodTwo_cases m.toAdd with h | h <;> simp [h, one_ne_zero]))
          (Subtype.ext (by
            ext x; rcases zmodTwo_cases m.toAdd with h | h <;>
              simp [h, one_ne_zero, haarCayleySemidirectSndPerm]))
      right_inv := fun φ ↦ Subtype.ext <| by
        ext ⟨i, x⟩ <;> rw [haarCayleySemidirectSubgroup_apply_eq φ.2 i x]
        · rcases zmodTwo_cases (φ.1 (0, 1)).1 with h | h <;> simp [h, one_ne_zero]
        · rcases zmodTwo_cases (φ.1 (0, 1)).1 with h | h <;>
            simp [h, one_ne_zero, haarCayleySemidirectSndPerm]
      map_mul' := fun p q ↦ Subtype.ext <| by
        simp only [Subgroup.coe_mul, Prod.fst_mul, Prod.snd_mul, toAdd_mul]
        ext ⟨i, x⟩
        · rcases zmodTwo_cases p.1.toAdd with hp | hp <;>
            rcases zmodTwo_cases q.1.toAdd with hq | hq
          · simp [hp, hq]
          · simp [hp, hq, one_ne_zero]
          · simp [hp, hq, one_ne_zero]
          · have hpq : p.1.toAdd + q.1.toAdd = 0 := by rw [hp, hq]; decide
            simp only [↓reduceIte, hp, hq, one_ne_zero, Equiv.Perm.mul_apply,
              haarLiftPerm_apply, haarSwap_apply]
            exact (zmodTwo_add_one_add_one i).symm
        · rcases zmodTwo_cases p.1.toAdd with hp | hp <;>
            rcases zmodTwo_cases q.1.toAdd with hq | hq
          · simp [hp, hq]
          · simp [hp, hq, one_ne_zero]
          · simp [hp, hq, one_ne_zero]
          · have hpq : p.1.toAdd + q.1.toAdd = 0 := by rw [hp, hq]; decide
            simp only [↓reduceIte, hp, hq, one_ne_zero, Equiv.Perm.mul_apply,
              haarLiftPerm_apply, haarSwap_apply]
            split_ifs <;> rfl }

/-- Evaluation of `(haarCayleySemidirectDirectProdEquiv hinv).symm` on `(m, σ)`. -/
@[simp, grind =]
theorem haarCayleySemidirectDirectProdEquiv_symm_coe {A : Type*} [CommGroup A] {S : Set A}
    (hinv : S⁻¹ = S) (m : Multiplicative (ZMod 2))
    (σ : digraphAutPermSubgroup (Digraph.cayley A S)) :
    ((haarCayleySemidirectDirectProdEquiv hinv).symm (m, σ)).1 =
      (if m.toAdd = 0 then 1 else haarSwap A) * haarLiftPerm σ.1 := rfl

/-- Unshifted odd-order symmetric shift rigidity and direct-product decomposition: if `A` has odd
order, `S⁻¹ = S`, and `graphAutPermSubgroup (haarGraph A S)` equals
`(haarCayleySemidirectSubgroup A S).map (MulAut.conj (haarRightUpper a)).toMonoidHom`, then `a = 1`
and `graphAutPermSubgroup (haarGraph A S)` is isomorphic to
`Multiplicative (ZMod 2) × digraphAutPermSubgroup (Digraph.cayley A S)`. -/
theorem lemma_5_4_a_eq_one_and_direct_prod {A : Type*} [CommGroup A] (hodd : Odd (Nat.card A))
    {S : Set A} (hinv : S⁻¹ = S) {a : A}
    (hAut : graphAutPermSubgroup (haarGraph A S) =
      (haarCayleySemidirectSubgroup A S).map (MulAut.conj (haarRightUpper a)).toMonoidHom) :
    a = 1 ∧
      graphAutPermSubgroup (haarGraph A S) = haarCayleySemidirectSubgroup A S ∧
      graphAutPermSubgroup (haarGraph A S) =
        Subgroup.closure {haarSwap A} ⊔ haarLiftCayleyAutSubgroup A S ∧
      Nonempty (graphAutPermSubgroup (haarGraph A S) ≃*
        Multiplicative (ZMod 2) × digraphAutPermSubgroup (Digraph.cayley A S)) := by
  have ha : a = 1 := odd_symm_semidirect_conj_eq_one hodd hinv hAut
  subst ha
  rw [map_conj_haarRightUpper_one] at hAut
  exact ⟨rfl, hAut, hAut.trans (haarCayleySemidirectSubgroup_eq_sup_haarSwap_of_symm hinv),
    ⟨(MulEquiv.subgroupCongr hAut).trans (haarCayleySemidirectDirectProdEquiv hinv)⟩⟩

/-- Shifted odd-order symmetric shift rigidity and direct-product decomposition: if `A` has odd
order, `S⁻¹ = S`, and `graphAutPermSubgroup (haarGraph A S)` equals
`(haarCayleySemidirectSubgroup A (S * {a})).map (MulAut.conj (haarRightUpper a)).toMonoidHom`, then
`a = 1` and `graphAutPermSubgroup (haarGraph A S)` is isomorphic to
`Multiplicative (ZMod 2) × digraphAutPermSubgroup (Digraph.cayley A S)`. -/
theorem lemma_5_4_shifted_a_eq_one_and_direct_prod {A : Type*} [CommGroup A]
    (hodd : Odd (Nat.card A)) {S : Set A} (hinv : S⁻¹ = S) {a : A}
    (hAut : graphAutPermSubgroup (haarGraph A S) =
      (haarCayleySemidirectSubgroup A (S * {a})).map (MulAut.conj (haarRightUpper a)).toMonoidHom) :
    a = 1 ∧
      graphAutPermSubgroup (haarGraph A S) = haarCayleySemidirectSubgroup A S ∧
      graphAutPermSubgroup (haarGraph A S) =
        Subgroup.closure {haarSwap A} ⊔ haarLiftCayleyAutSubgroup A S ∧
      Nonempty (graphAutPermSubgroup (haarGraph A S) ≃*
        Multiplicative (ZMod 2) × digraphAutPermSubgroup (Digraph.cayley A S)) := by
  have ha : a = 1 := odd_symm_semidirect_conj_eq_one hodd hinv hAut
  subst ha
  rw [set_mul_singleton_one] at hAut
  exact lemma_5_4_a_eq_one_and_direct_prod hodd hinv hAut

/-- Equivalence between `IsUnstableCayley A S` and `IsUnstableGraph (SimpleGraph.mulCayley S)` for
loopless symmetric connection sets on abelian groups of odd order. -/
theorem isUnstableCayley_iff_isUnstableGraph_mulCayley {A : Type*} [CommGroup A]
    (hodd : Odd (Nat.card A)) {S : Set A} (h1 : (1 : A) ∉ S) (hinv : S⁻¹ = S) :
    IsUnstableCayley A S ↔ IsUnstableGraph (SimpleGraph.mulCayley S) := by
  rw [isUnstableCayley_iff, isUnstableGraph_iff, not_iff_not]
  let Γ := SimpleGraph.mulCayley S
  let e : haarGraph A S ≃g Γ.bipartiteDoubleCover :=
    zmodTwoProdIsoDoubleCover h1 hinv (haarGraph A S) (haarGraph_adj_zero_one S)
      (haarGraph_not_adj_same S)
  have he0 (x : A) : e (0, x) = .inl x := rfl
  have he1 (x : A) : e (1, x) = .inr x := rfl
  have hcay_aut_iff (σ : Equiv.Perm A) :
      σ ∈ digraphAutPermSubgroup (Digraph.cayley A S) ↔ ∃ ψ : Γ ≃g Γ, ψ.toEquiv = σ := by
    rw [mem_digraphAutPermSubgroup_iff_iso]
    refine ⟨fun ⟨δ, hδ⟩ ↦ ⟨⟨σ, fun {u v} ↦ ?_⟩, rfl⟩, fun ⟨ψ, hψ⟩ ↦ ⟨⟨σ, fun {u v} ↦ ?_⟩, rfl⟩⟩
    · rw [mulCayley_adj_of_loopless_symm h1 hinv, mulCayley_adj_of_loopless_symm h1 hinv, ← hδ]
      exact δ.map_rel_iff
    · change (Digraph.cayley A S).Adj (σ u) (σ v) ↔ (Digraph.cayley A S).Adj u v
      rw [Digraph.cayley_adj, Digraph.cayley_adj, ← mulCayley_adj_of_loopless_symm h1 hinv,
        ← mulCayley_adj_of_loopless_symm h1 hinv, ← hψ]
      exact ψ.map_rel_iff
  constructor
  · rintro ⟨a, hAut⟩
    obtain ⟨_, hAut_eq, _, _⟩ := lemma_5_4_shifted_a_eq_one_and_direct_prod hodd hinv hAut
    rw [SimpleGraph.isStable_iff]; intro φ
    let Φ : haarGraph A S ≃g haarGraph A S := (e.trans φ).trans e.symm
    have hΦ_mem : Φ.toEquiv ∈ haarCayleySemidirectSubgroup A S := hAut_eq ▸ ⟨Φ, rfl⟩
    obtain ⟨⟨m, ⟨σ, hσ⟩⟩, hmσ⟩ :=
      (haarCayleySemidirectDirectProdEquiv hinv).symm.surjective ⟨Φ.toEquiv, hΦ_mem⟩
    have hΦ_decomp : Φ.toEquiv = (if m.toAdd = 0 then 1 else haarSwap A) * haarLiftPerm σ := by
      have h := congrArg Subtype.val hmσ
      rw [haarCayleySemidirectDirectProdEquiv_symm_coe] at h
      exact h.symm
    obtain ⟨ψ, hψ⟩ := (hcay_aut_iff σ).mp hσ
    rw [Γ.mem_canonicalDoubleCoverAut_iff]; refine ⟨ψ, ?_⟩
    have hΦ0 (x : A) : e (Φ.toEquiv (0, x)) = φ (.inl x) := by
      change e (e.symm (φ (e (0, x)))) = φ (.inl x); rw [he0, e.apply_symm_apply]
    have hΦ1 (x : A) : e (Φ.toEquiv (1, x)) = φ (.inr x) := by
      change e (e.symm (φ (e (1, x)))) = φ (.inr x); rw [he1, e.apply_symm_apply]
    rcases zmodTwo_cases m.toAdd with hm0 | hm1
    · left; ext (x | x)
      · rw [← hΦ0, hΦ_decomp, hm0]; simp only [↓reduceIte, one_mul, haarLiftPerm_apply, ← hψ]
        exact he0 (ψ x)
      · rw [← hΦ1, hΦ_decomp, hm0]; simp only [↓reduceIte, one_mul, haarLiftPerm_apply, ← hψ]
        exact he1 (ψ x)
    · right; ext (x | x)
      · rw [← hΦ0, hΦ_decomp, hm1]
        simp only [one_ne_zero, ↓reduceIte, Equiv.Perm.mul_apply, haarLiftPerm_apply,
          haarSwap_apply, zero_add, ← hψ]
        exact he1 (ψ x)
      · rw [← hΦ1, hΦ_decomp, hm1]
        have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        simp only [one_ne_zero, ↓reduceIte, Equiv.Perm.mul_apply, haarLiftPerm_apply,
          haarSwap_apply, h11, ← hψ]
        exact he0 (ψ x)
  · intro hstab; refine ⟨1, ?_⟩
    rw [set_mul_singleton_one, map_conj_haarRightUpper_one]
    apply le_antisymm _ (haarCayleySemidirectSubgroup_le_graphAutPermSubgroup A S)
    intro ρ hρ; obtain ⟨Φ, rfl⟩ := mem_graphAutPermSubgroup_iff.mp hρ
    let φ : Γ.bipartiteDoubleCover ≃g Γ.bipartiteDoubleCover := (e.symm.trans Φ).trans e
    obtain ⟨ψ, hψ | hψ⟩ := (Γ.mem_canonicalDoubleCoverAut_iff φ).mp
      ((SimpleGraph.isStable_iff.mp hstab) φ)
    · have hσ : ψ.toEquiv ∈ digraphAutPermSubgroup (Digraph.cayley A S) :=
        (hcay_aut_iff ψ.toEquiv).mpr ⟨ψ, rfl⟩
      have heq : Φ.toEquiv = haarLiftPerm ψ.toEquiv := Equiv.ext fun ⟨i, x⟩ ↦ by
        rcases zmodTwo_cases i with rfl | rfl
        · have h := DFunLike.congr_fun hψ (.inl x)
          change e (Φ.toEquiv (e.symm (.inl x))) = e (0, ψ x) at h
          exact e.injective h
        · have h := DFunLike.congr_fun hψ (.inr x)
          change e (Φ.toEquiv (e.symm (.inr x))) = e (1, ψ x) at h
          exact e.injective h
      rw [heq]; exact Subgroup.mem_sup_right ⟨ψ.toEquiv, hσ, rfl⟩
    · have hσ : ψ.toEquiv ∈ digraphAutPermSubgroup (Digraph.cayley A S) :=
        (hcay_aut_iff ψ.toEquiv).mpr ⟨ψ, rfl⟩
      have heq : Φ.toEquiv = haarSwap A * haarLiftPerm ψ.toEquiv := Equiv.ext fun ⟨i, x⟩ ↦ by
        rcases zmodTwo_cases i with rfl | rfl
        · have h := DFunLike.congr_fun hψ (.inl x)
          change e (Φ.toEquiv (e.symm (.inl x))) = e (1, ψ x) at h
          exact (e.injective h).trans (Prod.ext (zero_add 1).symm rfl)
        · have h := DFunLike.congr_fun hψ (.inr x)
          change e (Φ.toEquiv (e.symm (.inr x))) = e (0, ψ x) at h
          exact (e.injective h).trans (Prod.ext (by decide : (0 : ZMod 2) = 1 + 1) rfl)
      rw [heq]
      exact mul_mem (haarSwap_mem_haarCayleySemidirectSubgroup_of_symm hinv)
        (Subgroup.mem_sup_right ⟨ψ.toEquiv, hσ, rfl⟩)

/-- For loopless symmetric connection sets on abelian groups of odd order,
`IsNontriviallyUnstableCayley A S` agrees with
`IsNontriviallyUnstableGraph (SimpleGraph.mulCayley S)`. -/
theorem isNontriviallyUnstableCayley_iff_isNontriviallyUnstableGraph_mulCayley
    {A : Type*} [CommGroup A] (hodd : Odd (Nat.card A)) {S : Set A}
    (h1 : (1 : A) ∉ S) (hinv : S⁻¹ = S) :
    IsNontriviallyUnstableCayley A S ↔
      IsNontriviallyUnstableGraph (SimpleGraph.mulCayley S) := by
  rw [isNontriviallyUnstableCayley_iff, isNontriviallyUnstableGraph_iff,
    isWeaklyConnectedDigraph_cayley_iff_mulCayley_connected,
    isBipartiteDigraph_cayley_iff_mulCayley_isBipartite h1,
    isTwinFree_cayley_iff_mulCayley h1 hinv,
    isUnstableCayley_iff_isUnstableGraph_mulCayley hodd h1 hinv, isUnstableGraph_iff]

end OddSymmShiftRigidity

/-! ### 5. Main Abelian Haar Isomorphism Reduction and Morris's Odd-Order Theorem -/

section MainReductionAndMorris

private lemma haarGraph_quotient_connected {A : Type*} [CommGroup A] {S : Set A}
    (H : Subgroup A) (hconn : (haarGraph A S).Connected) :
    (haarGraph (A ⧸ H) (QuotientGroup.mk' H '' S)).Connected := by
  let hom : haarGraph A S →g haarGraph (A ⧸ H) (QuotientGroup.mk' H '' S) :=
    { toFun := fun p ↦ (p.1, QuotientGroup.mk' H p.2)
      map_rel' := by
        rintro ⟨i, x⟩ ⟨j, y⟩ (⟨rfl, rfl, hS⟩ | ⟨rfl, rfl, hS⟩)
        · exact Or.inl ⟨rfl, rfl, by rw [← map_inv, ← map_mul]; exact ⟨_, hS, rfl⟩⟩
        · exact Or.inr ⟨rfl, rfl, by rw [← map_inv, ← map_mul]; exact ⟨_, hS, rfl⟩⟩ }
  refine ⟨fun ⟨i, q₁⟩ ⟨j, q₂⟩ ↦ ?_⟩
  obtain ⟨x₁, rfl⟩ := QuotientGroup.mk'_surjective H q₁
  obtain ⟨x₂, rfl⟩ := QuotientGroup.mk'_surjective H q₂
  obtain ⟨w⟩ := hconn.preconnected (i, x₁) (j, x₂); exact ⟨w.map hom⟩

/-- If `haarGraph A S` is connected and `Digraph.cayley A S` is nontrivially unstable, then the
fourth branch of Dobson's classification holds: `haarStabAction A S 0` and `haarStabAction A S 1`
are faithful and non-equivalent permutation representations. -/
theorem case4_dobson_of_isNontriviallyUnstableCayley {A : Type*} [CommGroup A] {S : Set A}
    (hconn : (haarGraph A S).Connected) (huns : IsNontriviallyUnstableCayley A S) :
    Function.Injective (haarStabAction A S 0) ∧
      Function.Injective (haarStabAction A S 1) ∧
      ¬ AreEquivPermRep (haarStabAction A S 0) (haarStabAction A S 1) := by
  have hS : S.Nonempty := by
    by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty; subst hempty
    obtain ⟨w⟩ := hconn.preconnected (0, 1) (1, 1)
    cases w with | @cons _ _ _ hadj _ => rw [haarGraph_empty] at hadj; exact hadj
  have hbot : cayleyTwinSubgroup A S = ⊥ :=
    (isTwinFree_cayley_iff_cayleyTwinSubgroup_eq_bot S).mp huns.2.2.1
  rcases dobson_haarGraph_aut_classification hS with
    ⟨hdisc, _⟩ | ⟨_, _, hgt, _⟩ | ⟨_, hsemi⟩ | ⟨_, hinj0, hinj1, hnequiv⟩
  · exact (hdisc hconn).elim
  · rw [hbot] at hgt; exact (lt_irrefl _ hgt).elim
  · exact (huns.2.2.2 hsemi).elim
  · exact ⟨hinj0, hinj1, hnequiv⟩

/-- **Main Abelian Haar Isomorphism Reduction**: for any finite abelian group `A` and `S : Set A`
with `¬ IsNontriviallyUnstableCayley A S`, the isomorphism problem for `haarGraph A S` reduces to
one of four explicit cases (empty `S`, disconnected component subgroup, twin-free block quotient,
or shifted Cayley digraph `Digraph.cayley A (S * {a})`). -/
theorem haarGraph_iso_reduction_of_not_isNontriviallyUnstableCayley {A : Type*} [CommGroup A]
    [Finite A] {S : Set A} (hnot : ¬ IsNontriviallyUnstableCayley A S) :
    (S = ∅ ∧ IsABCIGraph A S ∧ IsHaarGraphSolvingSet A S (haarIsoSet A)) ∨
    (S.Nonempty ∧ ¬ (haarGraph A S).Connected ∧
      ∃ (a : A) (H : Subgroup A),
        (haarGraph A S).Reachable (0, 1) (1, a⁻¹) ∧
          H = Subgroup.closure ((S * {a}) * (S * {a})⁻¹) ∧ H < ⊤ ∧
          (∃ α_Q ω, IsCase1RelabelingFamily A H (Subtype.val ⁻¹' (S * {a})) α_Q ω) ∧
          ∀ α_Q ω, IsCase1RelabelingFamily A H (Subtype.val ⁻¹' (S * {a})) α_Q ω →
            ∀ T_H : Set (Equiv.Perm (ZMod 2 × H)),
              IsABCIExtensionHaarGraph H (Subtype.val ⁻¹' (S * {a})) T_H →
                let Ext_A :=
                  case1GeneralABCIExtension A H (Subtype.val ⁻¹' (S * {a})) a α_Q ω T_H
                IsABCIExtensionHaarGraph A S Ext_A ∧
                  IsHaarGraphSolvingSet A S
                    {if (s (0, 1)).1 = 0 then (haarLeftTrans (s (0, 1)).2)⁻¹ * s else s |
                      s ∈ haarIsoSet A * Ext_A}) ∨
    ((haarGraph A S).Connected ∧ ⊥ < cayleyTwinSubgroup A S ∧
      (let C := cayleyTwinSubgroup A S
       (haarGraph (A ⧸ C) (QuotientGroup.mk' C '' S)).Connected ∧
         (haarGraph (A ⧸ C) (QuotientGroup.mk' C '' S)).IsTwinFree ∧
         (∃ δ, IsCase2RelabelingFamily A S δ) ∧
         ∀ δ, IsCase2RelabelingFamily A S δ →
           ∀ Sol_D : Set (Equiv.Perm (ZMod 2 × (A ⧸ C))),
             IsHaarGraphSolvingSet (A ⧸ C) (QuotientGroup.mk' C '' S) Sol_D →
               IsHaarGraphSolvingSet A S (case2SolvingSet A S δ Sol_D))) ∨
    ((haarGraph A S).Connected ∧ cayleyTwinSubgroup A S = ⊥ ∧
      ∃ a : A,
        graphAutPermSubgroup (haarGraph A S) =
          (haarCayleySemidirectSubgroup A (S * {a})).map
            (MulAut.conj (haarRightUpper a)).toMonoidHom ∧
        ∀ T : Set (Equiv.Perm A),
          IsCIExtensionObj A (cayleyDigraphClass A) (Digraph.cayley A (S * {a})) T →
            IsABCIExtensionHaarGraph A S (case3ABCIExtension A a T) ∧
              IsHaarGraphSolvingSet A S (haarIsoSet A * case3ABCIExtension A a T)) := by
  by_cases hS : S.Nonempty
  · by_cases hconn : (haarGraph A S).Connected
    · by_cases hC_bot : cayleyTwinSubgroup A S = ⊥
      · refine Or.inr (Or.inr (Or.inr ⟨hconn, hC_bot, ?_⟩))
        obtain ⟨hwc, hnb⟩ := isWeaklyConnected_and_not_isBipartite_of_haarGraph_connected hconn
        have htf := (isTwinFree_cayley_iff_cayleyTwinSubgroup_eq_bot S).mpr hC_bot
        have hstab : ¬ IsUnstableCayley A S := fun huns ↦ hnot ⟨hwc, hnb, htf, huns⟩
        rw [isUnstableCayley_iff, not_not] at hstab; rcases hstab with ⟨a, hAut⟩
        exact ⟨a, hAut, fun T hT ↦
          let ⟨hExt, _, hSol⟩ := case3_abelian_isABCIExtensionHaarGraph S a hAut hT; ⟨hExt, hSol⟩⟩
      · refine Or.inr (Or.inr (Or.inl ⟨hconn, bot_lt_iff_ne_bot.mpr hC_bot, ?_⟩))
        let C := cayleyTwinSubgroup A S
        exact ⟨haarGraph_quotient_connected C hconn,
          (isTwinFree_zmodTwoBipartite_iff (hS.image _) _
            (haarGraph_adj_zero_one _) (haarGraph_not_adj_same _)).mpr
            (cayleyTwinSubgroup_quotient_eq_bot A S),
          exists_isCase2RelabelingFamily A S,
          fun _ hδ _ hSol ↦ case2_solvingSet_of_quotient_solvingSet hS hδ hSol⟩
    · refine Or.inr (Or.inl ⟨hS, hconn, ?_⟩)
      obtain ⟨s₀, hs₀⟩ := hS; let a : A := s₀⁻¹
      have ha : (haarGraph A S).Reachable (0, 1) (1, a⁻¹) := SimpleGraph.Adj.reachable
        (by rw [haarGraph_adj_zero_one, inv_one, one_mul, inv_inv]; exact hs₀)
      obtain ⟨⟨_, _, hlt⟩, _, hconn_H, _⟩ :=
        haarGraph_disconnected_wreath_components ⟨s₀, hs₀⟩ hconn ha
      exact ⟨a, _, ha, rfl, hlt, exists_isCase1RelabelingFamily hconn_H,
        fun _ _ hFam _ hExt_H ↦
          disconnected_general_isABCIExtensionHaarGraph ⟨s₀, hs₀⟩ hconn ha rfl hFam hExt_H⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hS; subst hS
    exact Or.inl ⟨rfl, isABCIGraph_empty A,
      (isABCIGraph_iff_isHaarGraphSolvingSet_haarIsoSet A ∅).mp (isABCIGraph_empty A)⟩

private lemma connected_haarGraph_aut_fst_add {G : Type*} [Group G] {S : Set G}
    (hconn : (haarGraph G S).Connected) (Φ : haarGraph G S ≃g haarGraph G S) :
    ∃ k : ZMod 2, ∀ p : ZMod 2 × G, (Φ p).1 = p.1 + k := by
  have hfst : ∀ {p q : ZMod 2 × G}, (haarGraph G S).Adj p q → p.1 ≠ q.1 := fun hpq heq ↦ by
    rcases (haarGraph_isBipartiteWith G S).mem_of_adj hpq with ⟨h0, h1⟩ | ⟨h1, h0⟩
    · exact zero_ne_one ((h0.symm.trans heq).trans h1)
    · exact one_ne_zero ((h1.symm.trans heq).trans h0)
  have hadj : ∀ {p q : ZMod 2 × G}, (haarGraph G S).Adj p q → (Φ q).1 = (Φ p).1 + 1 :=
    fun hpq ↦ zmodTwo_eq_add_one_of_ne (hfst (Φ.map_rel_iff.mpr hpq)).symm
  have hwalk : ∀ {p q : ZMod 2 × G},
      (haarGraph G S).Walk p q → (Φ q).1 - q.1 = (Φ p).1 - p.1 := by
    intro p q w; induction w with
    | nil => rfl
    | @cons u v _ hvu _ ih => rw [ih, hadj hvu, zmodTwo_eq_add_one_of_ne (hfst hvu).symm]; ring
  refine ⟨(Φ (0, 1)).1, fun p ↦ ?_⟩
  obtain ⟨w⟩ := hconn.preconnected (0, 1) p
  have hw := hwalk w; simp only [sub_zero] at hw; exact eq_add_of_sub_eq' hw

/-- **Morris's Theorem for Odd-Order Symmetric Haar Graphs**: if `A` is a finite abelian group of
odd order, `S⁻¹ = S`, `haarGraph A S` is connected, and `Digraph.cayley A S` is twin-free, then
`graphAutPermSubgroup (haarGraph A S) = haarCayleySemidirectSubgroup A S` and
`Aut(Haar(A, S)) ≅ ZMod 2 × Aut(Cay(A, S))`. -/
theorem odd_symm_connected_twinFree_haarGraph_aut_eq {A : Type*} [CommGroup A] [Finite A]
    (hodd : Odd (Nat.card A)) {S : Set A} (hinv : S⁻¹ = S)
    (hconn : (haarGraph A S).Connected) (htf : (Digraph.cayley A S).IsTwinFree) :
    graphAutPermSubgroup (haarGraph A S) = haarCayleySemidirectSubgroup A S ∧
      Nonempty (graphAutPermSubgroup (haarGraph A S) ≃*
        Multiplicative (ZMod 2) × digraphAutPermSubgroup (Digraph.cayley A S)) := by
  have heq : graphAutPermSubgroup (haarGraph A S) = haarCayleySemidirectSubgroup A S := by
    apply le_antisymm _ (haarCayleySemidirectSubgroup_le_graphAutPermSubgroup A S)
    have hfix_case (Ψ : haarGraph A S ≃g haarGraph A S)
        (hΨ_fst : ∀ p : ZMod 2 × A, (Ψ p).1 = p.1) :
        Ψ.toEquiv ∈ haarCayleySemidirectSubgroup A S := by
      have hΨ_symm_fst (p : ZMod 2 × A) : (Ψ.symm p).1 = p.1 := by
        have h := hΨ_fst (Ψ.symm p); rw [Ψ.apply_symm_apply] at h; exact h.symm
      let mkComp (i : ZMod 2) : Equiv.Perm A :=
        ⟨fun x ↦ (Ψ (i, x)).2, fun x ↦ (Ψ.symm (i, x)).2,
          fun x ↦ by
            have h : (i, (Ψ (i, x)).2) = Ψ (i, x) := Prod.ext (hΨ_fst (i, x)).symm rfl
            change (Ψ.symm (i, (Ψ (i, x)).2)).2 = x; rw [h, Ψ.symm_apply_apply],
          fun x ↦ by
            have h : (i, (Ψ.symm (i, x)).2) = Ψ.symm (i, x) :=
              Prod.ext (hΨ_symm_fst (i, x)).symm rfl
            change (Ψ (i, (Ψ.symm (i, x)).2)).2 = x; rw [h, Ψ.apply_symm_apply]⟩
      have hpair (u v : A) : (mkComp 0 u)⁻¹ * mkComp 1 v ∈ S ↔ u⁻¹ * v ∈ S := by
        rw [← haarGraph_adj_zero_one, ← haarGraph_adj_zero_one]
        have hu : (0, mkComp 0 u) = Ψ (0, u) := Prod.ext (hΨ_fst (0, u)).symm rfl
        have hv : (1, mkComp 1 v) = Ψ (1, v) := Prod.ext (hΨ_fst (1, v)).symm rfl
        rw [hu, hv]; exact Ψ.map_rel_iff
      have hg_eq : mkComp 0 = mkComp 1 := eq_of_symmCayleyPairAut_of_odd_card hodd hinv htf hpair
      have hΨ_lift : Ψ.toEquiv = haarLiftPerm (mkComp 0) := by
        ext ⟨i, x⟩
        · exact hΨ_fst (i, x)
        · rcases zmodTwo_cases i with rfl | rfl; · rfl
          · change mkComp 1 x = mkComp 0 x; rw [hg_eq]
      have hg_aut : mkComp 0 ∈ digraphAutPermSubgroup (Digraph.cayley A S) := by
        rw [← haarLiftPerm_mem_graphAutPermSubgroup_iff, ← hΨ_lift]; exact ⟨Ψ, rfl⟩
      rw [hΨ_lift]; exact Subgroup.mem_sup_right ⟨mkComp 0, hg_aut, rfl⟩
    intro φ hφ; obtain ⟨Φ, rfl⟩ := mem_graphAutPermSubgroup_iff.mp hφ
    obtain ⟨k, hk⟩ := connected_haarGraph_aut_fst_add hconn Φ
    rcases zmodTwo_cases k with rfl | rfl
    · exact hfix_case Φ fun p ↦ by rw [hk p, add_zero]
    · have hτ_mem := haarSwap_mem_haarCayleySemidirectSubgroup_of_symm hinv
      obtain ⟨τAut, hτAut⟩ := mem_graphAutPermSubgroup_iff.mp
        (haarCayleySemidirectSubgroup_le_graphAutPermSubgroup A S hτ_mem)
      let Ψ := τAut * Φ
      have hΨ_fst (p : ZMod 2 × A) : (Ψ p).1 = p.1 := by
        change (τAut.toEquiv (Φ p)).1 = p.1
        rw [hτAut, show Φ p = (p.1 + 1, (Φ p).2) from Prod.ext (hk p) rfl]
        exact zmodTwo_add_one_add_one p.1
      have hΦ_eq : haarSwap A * Ψ.toEquiv = Φ.toEquiv := by
        change haarSwap A * (τAut.toEquiv * Φ.toEquiv) = Φ.toEquiv
        rw [hτAut, ← mul_assoc, haarSwap_mul_self, one_mul]
      rw [← hΦ_eq]; exact mul_mem hτ_mem (hfix_case Ψ hΨ_fst)
  exact ⟨heq, ⟨(MulEquiv.subgroupCongr heq).trans (haarCayleySemidirectDirectProdEquiv hinv)⟩⟩

/-- Undirected Cayley graph form of Morris's odd-order theorem: if `A` is a finite abelian group of
odd order, `(1 : A) ∉ S`, `S⁻¹ = S`, and `SimpleGraph.mulCayley S` is connected and twin-free, then
`graphAutPermSubgroup (haarGraph A S) = haarCayleySemidirectSubgroup A S` and
`Aut(Haar(A, S)) ≅ ZMod 2 × Aut(Cay(A, S))`. -/
theorem morris_odd_symm_mulCayley_haarGraph_aut {A : Type*} [CommGroup A] [Finite A]
    (hodd : Odd (Nat.card A)) {S : Set A} (h1 : (1 : A) ∉ S) (hinv : S⁻¹ = S)
    (hconn : (SimpleGraph.mulCayley S).Connected) (htf : (SimpleGraph.mulCayley S).IsTwinFree) :
    graphAutPermSubgroup (haarGraph A S) = haarCayleySemidirectSubgroup A S ∧
      Nonempty (graphAutPermSubgroup (haarGraph A S) ≃*
        Multiplicative (ZMod 2) × digraphAutPermSubgroup (Digraph.cayley A S)) := by
  by_cases hnt : Nontrivial A
  · have hnb := not_isBipartite_mulCayley_of_odd_card hodd hnt hconn
    have hconn_bdc : (SimpleGraph.mulCayley S).bipartiteDoubleCover.Connected :=
      ((SimpleGraph.mulCayley S).connected_bipartiteDoubleCover_iff).mpr ⟨hconn, hnb⟩
    have hconn_cdc : (canonicalDoubleCover (SimpleGraph.mulCayley S)).Connected := by
      let e := (canonicalDoubleCoverIsoBipartiteDoubleCover (SimpleGraph.mulCayley S)).symm
      refine ⟨fun p q ↦ ?_⟩
      obtain ⟨w⟩ := hconn_bdc.preconnected (e.symm p) (e.symm q)
      have hw := w.map e.toHom
      change (canonicalDoubleCover (SimpleGraph.mulCayley S)).Walk (e (e.symm p))
        (e (e.symm q)) at hw
      rw [e.apply_symm_apply, e.apply_symm_apply] at hw
      exact ⟨hw⟩
    rw [← haarGraph_eq_canonicalDoubleCover_mulCayley h1 hinv] at hconn_cdc
    exact odd_symm_connected_twinFree_haarGraph_aut_eq hodd hinv hconn_cdc
      ((isTwinFree_cayley_iff_mulCayley h1 hinv).mpr htf)
  · have : Subsingleton A := not_nontrivial_iff_subsingleton.mp hnt
    have heq : graphAutPermSubgroup (haarGraph A S) = haarCayleySemidirectSubgroup A S := by
      apply le_antisymm _ (haarCayleySemidirectSubgroup_le_graphAutPermSubgroup A S)
      intro φ _; rcases zmodTwo_cases (φ (0, 1)).1 with h0 | h1
      · have hφ1 : φ = 1 := by
          ext ⟨i, x⟩
          · rw [Subsingleton.elim x 1]; rcases zmodTwo_cases i with rfl | rfl
            · exact h0
            · rcases zmodTwo_cases (φ (1, 1)).1 with h10 | h11
              · exact (zero_ne_one (congrArg Prod.fst (φ.injective
                  (Prod.ext (h0.trans h10.symm) (Subsingleton.elim _ _))))).elim
              · exact h11
          · exact Subsingleton.elim _ _
        rw [hφ1]; exact one_mem _
      · have hφ_sw : φ = haarSwap A := by
          ext ⟨i, x⟩
          · rw [Subsingleton.elim x 1]; rcases zmodTwo_cases i with rfl | rfl
            · exact h1
            · rcases zmodTwo_cases (φ (1, 1)).1 with h10 | h11
              · exact h10.trans (by decide : (0 : ZMod 2) = 1 + 1)
              · exact (zero_ne_one (congrArg Prod.fst (φ.injective
                  (Prod.ext (h1.trans h11.symm) (Subsingleton.elim _ _))))).elim
          · exact Subsingleton.elim _ _
        rw [hφ_sw]; exact haarSwap_mem_haarCayleySemidirectSubgroup_of_symm hinv
    exact ⟨heq, ⟨(MulEquiv.subgroupCongr heq).trans (haarCayleySemidirectDirectProdEquiv hinv)⟩⟩

/-- No symmetric Cayley digraph (`S⁻¹ = S`) on a finite abelian group of odd order is nontrivially
unstable. -/
theorem not_isNontriviallyUnstableCayley_of_odd_symm {A : Type*} [CommGroup A] [Finite A]
    (hodd : Odd (Nat.card A)) {S : Set A} (hinv : S⁻¹ = S) :
    ¬ IsNontriviallyUnstableCayley A S := by
  rintro ⟨hwc, hnb, htf, huns⟩
  have hS : S.Nonempty := by
    by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty; subst hempty
    exact hnb ⟨fun _ ↦ false, fun _ _ hadj ↦ False.elim hadj⟩
  have hconn : (haarGraph A S).Connected := by
    by_contra hdisc
    obtain ⟨hlt, hsub, _⟩ :=
      disconnected_odd_symm_haarGraph_subset_proper_subgroup hodd hS hinv hdisc
    let H := Subgroup.closure S
    have ⟨x, hx⟩ : ∃ x : A, x ∉ H := by
      by_contra hall; push Not at hall; exact hlt.ne (eq_top_iff.mpr fun x _ ↦ hall x)
    have hconst : ∀ {u v : A},
        Relation.ReflTransGen
          (fun a b ↦ (Digraph.cayley A S).Adj a b ∨ (Digraph.cayley A S).Adj b a) u v →
          QuotientGroup.mk' H u = QuotientGroup.mk' H v := by
      intro u v hrel; induction hrel with
      | refl => rfl
      | @tail _ _ _ hyz ih =>
        exact ih.trans (hyz.elim (fun h ↦ QuotientGroup.eq.mpr (hsub h))
          fun h ↦ (QuotientGroup.eq.mpr (hsub h)).symm)
    have h1x := hconst (hwc.2 1 x)
    rw [map_one, eq_comm, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at h1x
    exact hx h1x
  obtain ⟨hAut, _⟩ := odd_symm_connected_twinFree_haarGraph_aut_eq hodd hinv hconn htf
  refine huns ⟨1, ?_⟩
  rwa [set_mul_singleton_one, map_conj_haarRightUpper_one]

private lemma closure_mul_inv_eq_closure_of_odd_symm {A : Type*} [CommGroup A]
    (hodd : Odd (Nat.card A)) {S : Set A} (hinv : S⁻¹ = S) :
    Subgroup.closure ((S * {(1 : A)}) * (S * {(1 : A)})⁻¹) = Subgroup.closure S := by
  rw [set_mul_singleton_one, hinv]
  apply le_antisymm
  · rw [Subgroup.closure_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact mul_mem (Subgroup.subset_closure hx) (Subgroup.subset_closure hy)
  · rw [Subgroup.closure_le]; intro s hs
    have hs2 : s * s ∈ Subgroup.closure (S * S) := Subgroup.subset_closure ⟨s, hs, s, hs, rfl⟩
    obtain ⟨m, hm⟩ := Odd.of_dvd_nat hodd (orderOf_dvd_natCard s)
    have hpow : (s * s) ^ m = s⁻¹ := by
      apply mul_left_cancel (a := s)
      calc s * (s * s) ^ m = s * s ^ (2 * m) := by rw [← sq, ← pow_mul]
        _ = s ^ (2 * m + 1) := (pow_succ' s (2 * m)).symm
        _ = s ^ orderOf s := by rw [hm]
        _ = 1 := pow_orderOf_eq_one s
        _ = s * s⁻¹ := (mul_inv_cancel s).symm
    exact inv_inv s ▸ inv_mem (hpow ▸ pow_mem hs2 m)

private lemma exists_case1RelabelingFamily_of_subgroup_eq {A : Type*} [CommGroup A] [Finite A]
    {H₁ H₂ : Subgroup A} (hH : H₁ = H₂) {T₁ T₂ : Set A} (hT : T₁ = T₂)
    (hconn : (haarGraph H₁ (Subtype.val ⁻¹' T₁)).Connected) :
    ∃ α_Q ω, IsCase1RelabelingFamily A H₂ (Subtype.val ⁻¹' T₂) α_Q ω := by
  subst hH; subst hT; exact exists_isCase1RelabelingFamily hconn

private lemma disconnected_general_isABCIExtensionHaarGraph_of_set_eq {A : Type*} [CommGroup A]
    {S T : Set A} (hS : S.Nonempty) (hdisc : ¬ (haarGraph A S).Connected) {a : A}
    (ha : (haarGraph A S).Reachable (0, 1) (1, a⁻¹)) {H : Subgroup A}
    (hH : H = Subgroup.closure ((S * {a}) * (S * {a})⁻¹)) (hT : T = S * {a})
    {α_Q : ∀ (K : Subgroup A), K ≠ H → Nat.card K = Nat.card H → (A ⧸ K) ≃ (A ⧸ H)}
    {ω : ∀ (K : Subgroup A), K ≠ H → Nat.card K = Nat.card H → ∀ (W_K : Set K),
      Nonempty (haarGraph K W_K ≃g haarGraph H (Subtype.val ⁻¹' T)) →
      ZMod 2 × K ≃ ZMod 2 × H}
    (hFam : IsCase1RelabelingFamily A H (Subtype.val ⁻¹' T) α_Q ω)
    {T_H : Set (Equiv.Perm (ZMod 2 × H))}
    (hExt_H : IsABCIExtensionHaarGraph H (Subtype.val ⁻¹' T) T_H) :
    let Ext_A := case1GeneralABCIExtension A H (Subtype.val ⁻¹' T) a α_Q ω T_H
    IsABCIExtensionHaarGraph A S Ext_A ∧
      IsHaarGraphSolvingSet A S
        {if (s (0, 1)).1 = 0 then (haarLeftTrans (s (0, 1)).2)⁻¹ * s else s |
          s ∈ haarIsoSet A * Ext_A} := by
  subst hT
  exact disconnected_general_isABCIExtensionHaarGraph hS hdisc ha hH hFam hExt_H

/-- **Odd-Order Symmetric Abelian Haar Isomorphism Reduction**: if `A` is a finite abelian group of
odd order and `S⁻¹ = S`, then the isomorphism problem for `haarGraph A S` reduces with shift `a = 1`
in both the disconnected and connected twin-free branches. -/
theorem odd_symm_haarGraph_iso_reduction {A : Type*} [CommGroup A] [Finite A]
    (hodd : Odd (Nat.card A)) {S : Set A} (hinv : S⁻¹ = S) :
    (S = ∅ ∧ IsABCIGraph A S ∧ IsHaarGraphSolvingSet A S (haarIsoSet A)) ∨
    (S.Nonempty ∧ ¬ (haarGraph A S).Connected ∧
      (let H := Subgroup.closure S
       H < ⊤ ∧ S ⊆ (H : Set A) ∧ (haarGraph A S).Reachable (0, 1) (1, 1) ∧
         (∃ α_Q ω, IsCase1RelabelingFamily A H (Subtype.val ⁻¹' S) α_Q ω) ∧
         ∀ α_Q ω, IsCase1RelabelingFamily A H (Subtype.val ⁻¹' S) α_Q ω →
           ∀ T_H : Set (Equiv.Perm (ZMod 2 × H)),
             IsABCIExtensionHaarGraph H (Subtype.val ⁻¹' S) T_H →
               let Ext_A := case1GeneralABCIExtension A H (Subtype.val ⁻¹' S) 1 α_Q ω T_H
               IsABCIExtensionHaarGraph A S Ext_A ∧
                 IsHaarGraphSolvingSet A S
                   {if (s (0, 1)).1 = 0 then (haarLeftTrans (s (0, 1)).2)⁻¹ * s else s |
                     s ∈ haarIsoSet A * Ext_A})) ∨
    ((haarGraph A S).Connected ∧ ⊥ < cayleyTwinSubgroup A S ∧
      (let C := cayleyTwinSubgroup A S
       (haarGraph (A ⧸ C) (QuotientGroup.mk' C '' S)).Connected ∧
         (haarGraph (A ⧸ C) (QuotientGroup.mk' C '' S)).IsTwinFree ∧
         (QuotientGroup.mk' C '' S)⁻¹ = QuotientGroup.mk' C '' S ∧
         Odd (Nat.card (A ⧸ C)) ∧
         (∃ δ, IsCase2RelabelingFamily A S δ) ∧
         ∀ δ, IsCase2RelabelingFamily A S δ →
           ∀ Sol_D : Set (Equiv.Perm (ZMod 2 × (A ⧸ C))),
             IsHaarGraphSolvingSet (A ⧸ C) (QuotientGroup.mk' C '' S) Sol_D →
               IsHaarGraphSolvingSet A S (case2SolvingSet A S δ Sol_D))) ∨
    ((haarGraph A S).Connected ∧ cayleyTwinSubgroup A S = ⊥ ∧
      graphAutPermSubgroup (haarGraph A S) = haarCayleySemidirectSubgroup A S ∧
      ∀ T : Set (Equiv.Perm A),
        IsCIExtensionObj A (cayleyDigraphClass A) (Digraph.cayley A S) T →
          IsABCIExtensionHaarGraph A S (case3ABCIExtension A 1 T) ∧
            IsHaarGraphSolvingSet A S (haarIsoSet A * case3ABCIExtension A 1 T)) := by
  by_cases hS : S.Nonempty
  · by_cases hconn : (haarGraph A S).Connected
    · by_cases hC_bot : cayleyTwinSubgroup A S = ⊥
      · refine Or.inr (Or.inr (Or.inr ⟨hconn, hC_bot, ?_⟩))
        have htf := (isTwinFree_cayley_iff_cayleyTwinSubgroup_eq_bot S).mpr hC_bot
        obtain ⟨hAut, _⟩ := odd_symm_connected_twinFree_haarGraph_aut_eq hodd hinv hconn htf
        have hAut1 : graphAutPermSubgroup (haarGraph A S) =
            (haarCayleySemidirectSubgroup A (S * {(1 : A)})).map
              (MulAut.conj (haarRightUpper 1)).toMonoidHom := by
          rwa [set_mul_singleton_one, map_conj_haarRightUpper_one]
        refine ⟨hAut, fun T hT ↦ ?_⟩
        have hT1 : IsCIExtensionObj A (cayleyDigraphClass A)
            (Digraph.cayley A (S * {(1 : A)})) T := by rwa [set_mul_singleton_one]
        obtain ⟨hExt, _, hSol⟩ := case3_abelian_isABCIExtensionHaarGraph S 1 hAut1 hT1
        exact ⟨hExt, hSol⟩
      · refine Or.inr (Or.inr (Or.inl ⟨hconn, bot_lt_iff_ne_bot.mpr hC_bot, ?_⟩))
        let C := cayleyTwinSubgroup A S
        have hoddQ : Odd (Nat.card (A ⧸ C)) := by
          have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup C
          rw [hmul] at hodd; exact (Nat.odd_mul.mp hodd).1
        exact ⟨haarGraph_quotient_connected C hconn,
          (isTwinFree_zmodTwoBipartite_iff (hS.image _) _
            (haarGraph_adj_zero_one _) (haarGraph_not_adj_same _)).mpr
            (cayleyTwinSubgroup_quotient_eq_bot A S),
          inv_image_quotientGroup_of_inv_eq_self C hinv, hoddQ,
          exists_isCase2RelabelingFamily A S,
          fun _ hδ _ hSol ↦ case2_solvingSet_of_quotient_solvingSet hS hδ hSol⟩
    · refine Or.inr (Or.inl ⟨hS, hconn, ?_⟩)
      obtain ⟨hlt, hsub, h01⟩ :=
        disconnected_odd_symm_haarGraph_subset_proper_subgroup hodd hS hinv hconn
      let H := Subgroup.closure S
      have hH_eq : H = Subgroup.closure ((S * {(1 : A)}) * (S * {(1 : A)})⁻¹) :=
        (closure_mul_inv_eq_closure_of_odd_symm hodd hinv).symm
      have ha1 : (haarGraph A S).Reachable (0, 1) (1, (1 : A)⁻¹) := by simpa using h01
      have hconn_H1 := (haarGraph_disconnected_wreath_components hS hconn ha1).2.2.1
      have hFam_ex := exists_case1RelabelingFamily_of_subgroup_eq hH_eq.symm
        (set_mul_singleton_one S) hconn_H1
      exact ⟨hlt, hsub, h01, hFam_ex, fun _ _ hFam _ hExt_H ↦
        disconnected_general_isABCIExtensionHaarGraph_of_set_eq hS hconn ha1 hH_eq
          (set_mul_singleton_one S).symm hFam hExt_H⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hS; subst hS
    exact Or.inl ⟨rfl, isABCIGraph_empty A,
      (isABCIGraph_iff_isHaarGraphSolvingSet_haarIsoSet A ∅).mp (isABCIGraph_empty A)⟩

/-- Concrete even-order witness for `IsNontriviallyUnstableGraph`: the `5`-regular circulant on
`Multiplicative (ZMod 12)` with connection set `{1, 2, 6, 10, 11}` is nontrivially unstable. -/
theorem isNontriviallyUnstableGraph_zmod_twelve_circulant :
    let S : Set (Multiplicative (ZMod 12)) :=
      Multiplicative.ofAdd '' (({1, 2, 6, 10, 11} : Finset (ZMod 12)) : Set (ZMod 12))
    IsNontriviallyUnstableGraph (SimpleGraph.mulCayley S) :=
  not_isStable_mulCayley_zmod_twelve_circulant

end MainReductionAndMorris

end Papers.arxiv_2411_07652
