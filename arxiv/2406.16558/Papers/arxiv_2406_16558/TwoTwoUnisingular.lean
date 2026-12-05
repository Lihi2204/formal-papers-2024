module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Cullinan, "Unisingular Specht
   Modules", arXiv:2406.16558, https://arxiv.org/abs/2406.16558. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Logic.Equiv.Fin.Rotate
public import Papers.arxiv_2406_16558.Defs
public import Papers.arxiv_2406_16558.TwoTwoTabloids
public import TauCeti.GroupTheory.Perm.Partition

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Defs
import Mathlib.GroupTheory.Perm.Fin
import Papers.arxiv_2406_16558.LinearAlgebra
import TauCeti.GroupTheory.Perm.OrbitCount.FinRotate
import TauCeti.LinearAlgebra.Charpoly.Permutation

/-!
# Section 4.3: Unisingularity Classification of `S^{(2^2, 1^{n-4})}`

This module completes Section 4.3 and proves Theorem 1.4 (`(2^2, 1^{n-4})`) of `arXiv:2406.16558`
under standard Lean axioms:

1. **Sum-block cycle decomposition on `2`-subsets (`fullCycleType_powersetCard_two_sumCongr`)**:
   for `π₁ : Equiv.Perm (Fin a)` and `π₂ : Equiv.Perm (Fin b)`, the full cycle type of
   `π₁.sumCongr π₂` on `Set.powersetCard (Fin a ⊕ Fin b) 2` splits as the sum of the intra-left
   cycle type, the product action `π₁.prodCongr π₂` on `Fin a × Fin b`, and the intra-right cycle
   type.
2. **Failure of unisingularity for odd `n ≥ 5` (`big_mult` and `nonunicor`)**:
   explicit characteristic polynomial `(X ^ (n - 2) - 1) ^ ((n - 3) / 2) * (X ^ (2 * n - 4) - 1) *
   (X - 1)` on `M^{(n-2, 2)}` for cycle type `(n - 2, 2)`, showing `S^{(2^2, 1^{n-4})}` is not
   unisingular when `n` is odd.
3. **Single-cycle divisibility (`char_div`) and disjoint transpositions (`aux_lem`)**:
   even-cycle subset orbit structure (`fullCycleType_powersetCard_two_finRotate_of_even`),
   characteristic-polynomial divisibility on `M^{(n-2, 2)}` from even and odd parts of
   `σ.partition`, and the exact characteristic polynomial `(X - 1) ^ m * (X ^ 2 - 1) ^ (m ^ 2 - m)`
   for `m` disjoint transpositions.
4. **Eigenvalue `-1` on `S^{(n-2, 2)}` (`uni_prop`) and Theorem `(2^2, 1^{n-4})`**:
   every odd permutation `σ ∉ C_{(n-2, 2)}` (`n ≥ 4`) has `-1` as an eigenvalue on `S^{(n-2, 2)}`;
   for `n ≥ 5`, `S^{(2^2, 1^{n-4})}` is unisingular if and only if `Even n`.

## Main declarations

* `Papers.arxiv_2406_16558.charpoly_permutationModule_twoRow_two_of_partition_twoRow_two`
* `Papers.arxiv_2406_16558.not_isUnisingular_spechtModuleℂ_twoTwoOnes_of_odd`
* `Papers.arxiv_2406_16558.fullCycleType_powersetCard_two_finRotate_of_even`
* `Papers.arxiv_2406_16558.dvd_charpoly_permutationModule_twoRow_two_of_even_part`
* `Papers.arxiv_2406_16558.dvd_charpoly_permutationModule_twoRow_two_of_odd_part`
* `Papers.arxiv_2406_16558.charpoly_permutationModule_twoRow_two_of_disjoint_transpositions`
* `Papers.arxiv_2406_16558.hasEigenvalue_neg_one_specht_twoRow_two_of_odd_perm`
* `Papers.arxiv_2406_16558.isUnisingular_spechtModuleℂ_twoTwoOnes_iff`

## Source correspondence

Formalizes `main.tex` (`arXiv:2406.16558`), Theorem 1.4
(lines 215–217) and Section 4.3 (lines 588–788):
* Lemma `big_mult` (lines 590–595): `charpoly_permutationModule_twoRow_two_of_partition_twoRow_two`.
* Corollary `nonunicor` (lines 613–615): `not_isUnisingular_spechtModuleℂ_twoTwoOnes_of_odd`.
* Proposition `char_div` (lines 622–628): `dvd_charpoly_permutationModule_twoRow_two_of_even_part`,
  `dvd_charpoly_permutationModule_twoRow_two_of_odd_part`.
* Lemma `aux_lem` (lines 700–702):
  `charpoly_permutationModule_twoRow_two_of_disjoint_transpositions`.
* Proposition `uni_prop` (lines 716–718): `hasEigenvalue_neg_one_specht_twoRow_two_of_odd_perm`.
* Theorem `(2^2, 1^{n-4})` (lines 215–217, 781–783):
  `isUnisingular_spechtModuleℂ_twoTwoOnes_iff`.

## Formalization Notes

None in the theorem statements of Section 4.3 (`n ≥ 5`). Proof-internally, Proposition `uni_prop`
handles `μ_i ≡ 2 (mod 4)` (`μ_i ≥ 6` still yields multiplicity `μ_i / 2 - 1 ≥ 2`) and covers
`μ = (2, 1^{n-2})` uniformly alongside odd cycles `≥ 3`.
-/

public section

namespace Papers.arxiv_2406_16558

open Polynomial
open scoped Pointwise

/-! ### 1. Sum-Block Cycle Decomposition on `2`-Element Subsets -/

section SumBlockDecomposition

private theorem X_pow_sub_one_ne_zero' {d : ℕ} (hd : 0 < d) : (X ^ d - (1 : ℂ[X])) ≠ 0 :=
  (monic_X_pow_sub_C (1 : ℂ) hd.ne').ne_zero

private theorem rootMultiplicity_neg_one_X_pow_sub_one' {d : ℕ} (hd : 0 < d) :
    (X ^ d - (1 : ℂ[X])).rootMultiplicity (-1) = if Even d then 1 else 0 := by
  have h := rootMultiplicity_neg_one_prod_X_pow_sub_one {d} (by simp [hd])
  rw [Multiset.map_singleton, Multiset.prod_singleton, Multiset.filter_singleton] at h
  rw [h]; split_ifs <;> simp

private theorem zpow_toPerm_powersetCard' {α : Type*} [DecidableEq α] {r : ℕ}
    (π : Equiv.Perm α) (k : ℤ) (s : Set.powersetCard α r) :
    ((MulAction.toPerm π : Equiv.Perm (Set.powersetCard α r)) ^ k) s = (π ^ k) • s := by
  change ((MulAction.toPermHom (Equiv.Perm α) (Set.powersetCard α r) π) ^ k) s =
    (MulAction.toPermHom (Equiv.Perm α) (Set.powersetCard α r) (π ^ k)) s
  rw [← map_zpow (MulAction.toPermHom (Equiv.Perm α) (Set.powersetCard α r)) π k]

private theorem mem_smul_powersetCard_iff' {α : Type*} [DecidableEq α] {r : ℕ}
    (g : Equiv.Perm α) (s : Set.powersetCard α r) (x : α) :
    x ∈ ((g • s : Set.powersetCard α r) : Finset α) ↔ g⁻¹ x ∈ (s : Finset α) := by
  rw [Set.powersetCard.coe_smul, Finset.mem_smul_finset]
  constructor
  · rintro ⟨y, hy, hyx⟩
    have hy' : y = g⁻¹ x := by
      rw [Equiv.Perm.smul_def] at hyx
      rw [← hyx, ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
    rwa [hy'] at hy
  · intro hx
    refine ⟨g⁻¹ x, hx, ?_⟩
    rw [Equiv.Perm.smul_def, ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]

private noncomputable def powersetCardCongr {α β : Type*}
    (e : α ≃ β) (r : ℕ) : Set.powersetCard α r ≃ Set.powersetCard β r where
  toFun s := ⟨(s : Finset α).map e.toEmbedding, by
    rw [Set.powersetCard.mem_iff, Finset.card_map, Set.powersetCard.mem_iff.mp s.2]⟩
  invFun t := ⟨(t : Finset β).map e.symm.toEmbedding, by
    rw [Set.powersetCard.mem_iff, Finset.card_map, Set.powersetCard.mem_iff.mp t.2]⟩
  left_inv s := Subtype.ext (by ext x; simp)
  right_inv t := Subtype.ext (by ext y; simp)

private theorem powersetCardCongr_permCongr_toPerm {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (r : ℕ) (σ : Equiv.Perm α) :
    (powersetCardCongr e r).permCongr (MulAction.toPerm σ) =
      MulAction.toPerm (e.permCongr σ) := by
  let τ : Equiv.Perm β := e.permCongr σ
  have hinv : ∀ u : β, τ⁻¹ u = e (σ⁻¹ (e.symm u)) := fun u ↦ by
    apply τ.injective
    rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
    symm
    dsimp only [τ]
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply, ← Equiv.Perm.mul_apply,
      mul_inv_cancel, Equiv.Perm.one_apply, Equiv.apply_symm_apply]
  refine Equiv.Perm.ext fun t ↦ Subtype.ext (Finset.ext fun y ↦ ?_)
  change y ∈ ((powersetCardCongr e r ((MulAction.toPerm σ) ((powersetCardCongr e r).symm t)) :
      Set.powersetCard β r) : Finset β) ↔
    y ∈ ((MulAction.toPerm τ t : Set.powersetCard β r) : Finset β)
  rw [MulAction.toPerm_apply τ, mem_smul_powersetCard_iff' τ t y, hinv]
  simp only [powersetCardCongr, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Finset.mem_map,
    Equiv.toEmbedding_apply, MulAction.toPerm_apply, mem_smul_powersetCard_iff']
  constructor
  · rintro ⟨x, ⟨z, hz, hzx⟩, rfl⟩
    have hz_eq : z = e (σ⁻¹ (e.symm (e x))) := by
      rw [Equiv.symm_apply_apply, ← hzx, Equiv.apply_symm_apply]
    rwa [← hz_eq]
  · intro hy
    exact ⟨e.symm y, ⟨e (σ⁻¹ (e.symm y)), hy, Equiv.symm_apply_apply e _⟩,
      Equiv.apply_symm_apply e y⟩

private abbrev isRightProp {α β : Type*} (x : α ⊕ β) : Prop := x.isRight = true
private abbrev isLeftProp {α β : Type*} (x : α ⊕ β) : Prop := x.isLeft = true

private def sumPairBlock {a b : ℕ} (s : Set.powersetCard (Fin a ⊕ Fin b) 2) : Fin 3 :=
  ⟨((s : Finset (Fin a ⊕ Fin b)).filter isRightProp).card, by
    have hc := Finset.card_le_card (Finset.filter_subset isRightProp (s : Finset (Fin a ⊕ Fin b)))
    rw [Set.powersetCard.mem_iff.mp s.2] at hc
    omega⟩

private theorem sumPairBlock_toPerm_sumCongr {a b : ℕ}
    (π₁ : Equiv.Perm (Fin a)) (π₂ : Equiv.Perm (Fin b))
    (s : Set.powersetCard (Fin a ⊕ Fin b) 2) :
    sumPairBlock ((MulAction.toPerm (π₁.sumCongr π₂) :
      Equiv.Perm (Set.powersetCard (Fin a ⊕ Fin b) 2)) s) = sumPairBlock s := by
  let πSum := π₁.sumCongr π₂
  ext
  simp only [sumPairBlock, MulAction.toPerm_apply]
  refine Finset.card_bij (fun x _ ↦ πSum⁻¹ x) ?_ (fun _ _ _ _ h ↦ πSum⁻¹.injective h) ?_
  · intro x hx
    rw [Finset.mem_filter, mem_smul_powersetCard_iff'] at hx
    refine Finset.mem_filter.mpr ⟨hx.1, ?_⟩
    cases x with
    | inl i => simp [Equiv.Perm.sumCongr, isRightProp] at hx ⊢
    | inr j => simp [πSum, Equiv.Perm.sumCongr, isRightProp]
  · intro y hy
    rw [Finset.mem_filter] at hy
    refine ⟨πSum y, Finset.mem_filter.mpr ⟨(mem_smul_powersetCard_iff' πSum s (πSum y)).mpr
      (by rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]; exact hy.1), ?_⟩,
      by rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]⟩
    cases y with
    | inl i => simp [isRightProp] at hy
    | inr j => simp [πSum, Equiv.Perm.sumCongr, isRightProp]

private theorem fullCycleType_powersetCard_two_sumCongr {a b : ℕ}
    (π₁ : Equiv.Perm (Fin a)) (π₂ : Equiv.Perm (Fin b)) :
    (MulAction.toPerm (π₁.sumCongr π₂) :
      Equiv.Perm (Set.powersetCard (Fin a ⊕ Fin b) 2)).fullCycleType =
      (MulAction.toPerm π₁ : Equiv.Perm (Set.powersetCard (Fin a) 2)).fullCycleType +
        Equiv.Perm.fullCycleType (π₁.prodCongr π₂) +
        (MulAction.toPerm π₂ : Equiv.Perm (Set.powersetCard (Fin b) 2)).fullCycleType := by
  let πSum := π₁.sumCongr π₂
  have hπ : ∀ s : Set.powersetCard (Fin a ⊕ Fin b) 2,
      sumPairBlock ((MulAction.toPerm πSum) s) = sumPairBlock s :=
    sumPairBlock_toPerm_sumCongr π₁ π₂
  have hp0 : ∀ s : Set.powersetCard (Fin a ⊕ Fin b) 2,
      sumPairBlock ((MulAction.toPerm πSum) s) = 0 ↔ sumPairBlock s = 0 :=
    fun s ↦ by rw [hπ]
  rw [Equiv.Perm.fullCycleType_eq_add_subtypePerm _ (fun s ↦ sumPairBlock s = 0) hp0]
  let τRest := (MulAction.toPerm πSum :
    Equiv.Perm (Set.powersetCard (Fin a ⊕ Fin b) 2)).subtypePerm
    (p := fun s ↦ ¬ sumPairBlock s = 0) (fun s ↦ not_congr (hp0 s))
  have hp1 : ∀ s : {s : Set.powersetCard (Fin a ⊕ Fin b) 2 // ¬ sumPairBlock s = 0},
      sumPairBlock (τRest s).1 = 1 ↔ sumPairBlock s.1 = 1 :=
    fun s ↦ by dsimp [τRest]; rw [hπ]
  rw [show (((MulAction.toPerm πSum :
      Equiv.Perm (Set.powersetCard (Fin a ⊕ Fin b) 2)).subtypePerm
      (p := fun s ↦ ¬ sumPairBlock s = 0) (fun s ↦ not_congr (hp0 s))).fullCycleType) =
      τRest.fullCycleType from rfl,
    Equiv.Perm.fullCycleType_eq_add_subtypePerm τRest (fun s ↦ sumPairBlock s.1 = 1) hp1,
    ← add_assoc]
  refine congr_arg₂ (· + ·) (congr_arg₂ (· + ·) ?_ ?_) ?_
  · -- Fiber 0: intra-left pairs
    let embL : Fin a ↪ Fin a ⊕ Fin b := ⟨Sum.inl, Sum.inl_injective⟩
    have hmap0 : ∀ s : {s : Set.powersetCard (Fin a ⊕ Fin b) 2 // sumPairBlock s = 0},
        (s.1.1.preimage Sum.inl Sum.inl_injective.injOn).map embL = s.1.1 := by
      intro s
      have hdisj : s.1.1.filter isRightProp = ∅ :=
        Finset.card_eq_zero.mp (congrArg Fin.val s.2)
      ext x
      rw [Finset.mem_map]
      cases x with
      | inl i =>
        constructor
        · rintro ⟨w, hw, hw_eq⟩
          have hweq : w = i := Sum.inl.inj hw_eq
          exact hweq ▸ Finset.mem_preimage.mp hw
        · intro hx
          exact ⟨i, Finset.mem_preimage.mpr hx, rfl⟩
      | inr j =>
        constructor
        · rintro ⟨_, _, hw_eq⟩
          simp [embL] at hw_eq
        · intro hx
          have hmem : Sum.inr j ∈ s.1.1.filter isRightProp := Finset.mem_filter.mpr ⟨hx, rfl⟩
          rw [hdisj] at hmem; exact absurd hmem (Finset.notMem_empty _)
    let e0 : {s : Set.powersetCard (Fin a ⊕ Fin b) 2 // sumPairBlock s = 0} ≃
        Set.powersetCard (Fin a) 2 :=
      { toFun := fun s ↦ ⟨s.1.1.preimage Sum.inl Sum.inl_injective.injOn, by
          rw [Set.powersetCard.mem_iff, ← Finset.card_map embL, hmap0 s]
          exact Set.powersetCard.mem_iff.mp s.1.2⟩
        invFun := fun t ↦ ⟨⟨t.1.map embL, by
          rw [Set.powersetCard.mem_iff, Finset.card_map]
          exact Set.powersetCard.mem_iff.mp t.2⟩,
          Fin.ext (by
            change ((t.1.map embL).filter isRightProp).card = 0
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro x hx
            obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
            simp [embL, isRightProp])⟩
        left_inv := fun s ↦ Subtype.ext (Subtype.ext (hmap0 s))
        right_inv := fun t ↦ Subtype.ext (Finset.ext fun i ↦ by
          dsimp only
          rw [Finset.mem_preimage, Finset.mem_map]
          exact ⟨fun ⟨_, ha, h⟩ ↦ Sum.inl.inj h ▸ ha, fun ha ↦ ⟨i, ha, rfl⟩⟩) }
    have he0_to (s) : (e0 s).1 = s.1.1.preimage Sum.inl Sum.inl_injective.injOn := rfl
    have he0_inv (t) : (e0.symm t).1.1 = t.1.map embL := rfl
    rw [← Equiv.Perm.fullCycleType_permCongr e0]
    refine congrArg Equiv.Perm.fullCycleType
      (Equiv.Perm.ext fun t ↦ Subtype.ext (Finset.ext fun i ↦ ?_))
    rw [Equiv.permCongr_apply, he0_to, Finset.mem_preimage]
    have hval : (((MulAction.toPerm πSum :
        Equiv.Perm (Set.powersetCard (Fin a ⊕ Fin b) 2)).subtypePerm hp0 (e0.symm t)).1) =
        MulAction.toPerm πSum (e0.symm t).1 := rfl
    rw [hval, MulAction.toPerm_apply, MulAction.toPerm_apply,
      mem_smul_powersetCard_iff', mem_smul_powersetCard_iff', he0_inv]
    have hinv : πSum⁻¹ (Sum.inl i) = Sum.inl (π₁⁻¹ i) := by simp [πSum, Equiv.Perm.sumCongr]
    rw [hinv, Finset.mem_map]
    exact ⟨fun ⟨_, ha, h⟩ ↦ Sum.inl.inj h ▸ ha, fun ha ↦ ⟨π₁⁻¹ i, ha, rfl⟩⟩
  · -- Fiber 1: mixed pairs ≃ Fin a × Fin b
    have hpair1 : ∀ i : Fin a, ∀ j : Fin b,
        sumPairBlock ⟨{Sum.inl i, Sum.inr j}, Finset.card_pair (by simp)⟩ = 1 := fun i j ↦
      Fin.ext (by
        change (({Sum.inl i, Sum.inr j} : Finset (Fin a ⊕ Fin b)).filter isRightProp).card = 1
        rw [Finset.filter_insert, ite_eq_right (by simp [isRightProp]),
          Finset.filter_singleton, ite_eq_left (by simp [isRightProp]), Finset.card_singleton])
    let e1 : Fin a × Fin b ≃
        {s : {s : Set.powersetCard (Fin a ⊕ Fin b) 2 // ¬ sumPairBlock s = 0} //
          sumPairBlock s.1 = 1} :=
      { toFun := fun ⟨i, j⟩ ↦
          ⟨⟨⟨{Sum.inl i, Sum.inr j}, Finset.card_pair (by simp)⟩,
            by rw [hpair1 i j]; decide⟩, hpair1 i j⟩
        invFun := fun s ↦
          let sL : Finset (Fin a) := s.1.1.1.preimage Sum.inl Sum.inl_injective.injOn
          let sR : Finset (Fin b) := s.1.1.1.preimage Sum.inr Sum.inr_injective.injOn
          have hsR : sR.Nonempty := by
            have hc : (s.1.1.1.filter isRightProp).card = 1 := congrArg Fin.val s.2
            obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [hc]; omega)
            rw [Finset.mem_filter] at hx
            cases x with
            | inl _ => simp [isRightProp] at hx
            | inr j => exact ⟨j, Finset.mem_preimage.mpr hx.1⟩
          have hsL : sL.Nonempty := by
            obtain ⟨u, v, huv, huv_eq⟩ :=
              Finset.card_eq_two.mp (Set.powersetCard.mem_iff.mp s.1.1.2)
            rcases u with i | j₁
            · exact ⟨i, Finset.mem_preimage.mpr (huv_eq ▸ Finset.mem_insert_self _ _)⟩
            · rcases v with i | j₂
              · exact ⟨i, Finset.mem_preimage.mpr
                  (huv_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
              · exfalso
                have hcR : (s.1.1.1.filter isRightProp).card = 1 := congrArg Fin.val s.2
                have hfilt : s.1.1.1.filter isRightProp = {Sum.inr j₁, Sum.inr j₂} := by
                  rw [huv_eq, Finset.filter_insert, ite_eq_left (by simp [isRightProp]),
                    Finset.filter_singleton, ite_eq_left (by simp [isRightProp])]
                rw [hfilt, Finset.card_pair huv] at hcR
                omega
          (sL.min' hsL, sR.min' hsR)
        left_inv := fun ⟨i, j⟩ ↦ by
          dsimp only
          have hL : Finset.preimage ({Sum.inl i, Sum.inr j} : Finset (Fin a ⊕ Fin b)) Sum.inl
              Sum.inl_injective.injOn = {i} := by ext x; simp
          have hR : Finset.preimage ({Sum.inl i, Sum.inr j} : Finset (Fin a ⊕ Fin b)) Sum.inr
              Sum.inr_injective.injOn = {j} := by ext y; simp
          simp_rw [hL, hR, Finset.min'_singleton]
        right_inv := fun s ↦ by
          refine Subtype.ext (Subtype.ext (Subtype.ext ?_))
          dsimp only
          apply Finset.eq_of_subset_of_card_le
          · intro y hy
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl
            · exact Finset.mem_preimage.mp (Finset.min'_mem _ _)
            · exact Finset.mem_preimage.mp (Finset.min'_mem _ _)
          · exact le_of_eq
              ((Set.powersetCard.mem_iff.mp s.1.1.2).trans (Finset.card_pair (by simp)).symm) }
    rw [← Equiv.Perm.fullCycleType_permCongr e1.symm]
    refine congrArg Equiv.Perm.fullCycleType (Equiv.Perm.ext fun ⟨i, j⟩ ↦ ?_)
    apply e1.injective
    rw [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
    refine Subtype.ext (Subtype.ext (Subtype.ext (Finset.ext fun x ↦ ?_)))
    have he1_to (u : Fin a) (v : Fin b) :
        (e1 (u, v)).1.1.1 = {Sum.inl u, Sum.inr v} := rfl
    have hval1 : (τRest.subtypePerm hp1 (e1 (i, j))).1.1 =
        MulAction.toPerm πSum (e1 (i, j)).1.1 := rfl
    rw [hval1, he1_to, MulAction.toPerm_apply, mem_smul_powersetCard_iff', he1_to]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    cases x with
    | inl u =>
      have hinv : πSum⁻¹ (Sum.inl u) = Sum.inl (π₁⁻¹ u) := by simp [πSum, Equiv.Perm.sumCongr]
      rw [hinv]
      simp only [Sum.inl.injEq, reduceCtorEq, or_false, Equiv.Perm.inv_def, Equiv.symm_apply_eq]
      exact Iff.rfl
    | inr v =>
      have hinv : πSum⁻¹ (Sum.inr v) = Sum.inr (π₂⁻¹ v) := by simp [πSum, Equiv.Perm.sumCongr]
      rw [hinv]
      simp only [Sum.inr.injEq, reduceCtorEq, false_or, Equiv.Perm.inv_def, Equiv.symm_apply_eq]
      exact Iff.rfl
  · -- Fiber 2: intra-right pairs
    let embR : Fin b ↪ Fin a ⊕ Fin b := ⟨Sum.inr, Sum.inr_injective⟩
    have hval2 : ∀ s : {s : {s : Set.powersetCard (Fin a ⊕ Fin b) 2 // ¬ sumPairBlock s = 0} //
        ¬ sumPairBlock s.1 = 1}, (s.1.1.1.filter isRightProp).card = 2 := by
      intro s
      have h0 : (sumPairBlock s.1.1).val ≠ 0 := fun h ↦ s.1.2 (Fin.ext h)
      have h1 : (sumPairBlock s.1.1).val ≠ 1 := fun h ↦ s.2 (Fin.ext h)
      have hlt : (sumPairBlock s.1.1).val < 3 := (sumPairBlock s.1.1).2
      change (sumPairBlock s.1.1).val = 2
      omega
    have hmap2 : ∀ s : {s : {s : Set.powersetCard (Fin a ⊕ Fin b) 2 // ¬ sumPairBlock s = 0} //
        ¬ sumPairBlock s.1 = 1},
        (s.1.1.1.preimage Sum.inr Sum.inr_injective.injOn).map embR = s.1.1.1 := by
      intro s
      have hsub_s : s.1.1.1.filter isRightProp = s.1.1.1 :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
          (by rw [hval2 s, Set.powersetCard.mem_iff.mp s.1.1.2])
      ext x
      rw [Finset.mem_map]
      cases x with
      | inr j =>
        constructor
        · rintro ⟨w, hw, hw_eq⟩
          have hweq : w = j := Sum.inr.inj hw_eq
          exact hweq ▸ Finset.mem_preimage.mp hw
        · intro hx
          exact ⟨j, Finset.mem_preimage.mpr hx, rfl⟩
      | inl i =>
        constructor
        · rintro ⟨_, _, hw_eq⟩
          simp [embR] at hw_eq
        · intro hx
          have hx' : Sum.inl i ∈ s.1.1.1.filter isRightProp := hsub_s.symm ▸ hx
          simp [isRightProp] at hx'
    have hpair2 : ∀ t : Set.powersetCard (Fin b) 2,
        sumPairBlock ⟨t.1.map embR, by
          rw [Set.powersetCard.mem_iff, Finset.card_map]
          exact Set.powersetCard.mem_iff.mp t.2⟩ = 2 := fun t ↦
      Fin.ext (by
        change ((t.1.map embR).filter isRightProp).card = 2
        have hfilt : (t.1.map embR).filter isRightProp = t.1.map embR := by
          rw [Finset.filter_eq_self]
          intro x hx
          obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hx
          simp [embR, isRightProp]
        rw [hfilt, Finset.card_map]
        exact Set.powersetCard.mem_iff.mp t.2)
    let e2 : {s : {s : Set.powersetCard (Fin a ⊕ Fin b) 2 // ¬ sumPairBlock s = 0} //
        ¬ sumPairBlock s.1 = 1} ≃ Set.powersetCard (Fin b) 2 :=
      { toFun := fun s ↦ ⟨s.1.1.1.preimage Sum.inr Sum.inr_injective.injOn, by
          rw [Set.powersetCard.mem_iff, ← Finset.card_map embR, hmap2 s]
          exact Set.powersetCard.mem_iff.mp s.1.1.2⟩
        invFun := fun t ↦ ⟨⟨⟨t.1.map embR, by
          rw [Set.powersetCard.mem_iff, Finset.card_map]
          exact Set.powersetCard.mem_iff.mp t.2⟩,
          by rw [hpair2 t]; decide⟩, by rw [hpair2 t]; decide⟩
        left_inv := fun s ↦ Subtype.ext (Subtype.ext (Subtype.ext (hmap2 s)))
        right_inv := fun t ↦ Subtype.ext (Finset.ext fun j ↦ by
          dsimp only
          rw [Finset.mem_preimage, Finset.mem_map]
          exact ⟨fun ⟨_, hb, h⟩ ↦ Sum.inr.inj h ▸ hb, fun hb ↦ ⟨j, hb, rfl⟩⟩) }
    have he2_to (s) : (e2 s).1 = s.1.1.1.preimage Sum.inr Sum.inr_injective.injOn := rfl
    have he2_inv (t) : (e2.symm t).1.1.1 = t.1.map embR := rfl
    rw [← Equiv.Perm.fullCycleType_permCongr e2]
    refine congrArg Equiv.Perm.fullCycleType
      (Equiv.Perm.ext fun t ↦ Subtype.ext (Finset.ext fun j ↦ ?_))
    rw [Equiv.permCongr_apply, he2_to, Finset.mem_preimage]
    have hval2' : ((τRest.subtypePerm (p := fun s ↦ ¬ sumPairBlock s.1 = 1)
        (fun s ↦ not_congr (hp1 s)) (e2.symm t)).1.1) =
        MulAction.toPerm πSum (e2.symm t).1.1 := rfl
    rw [hval2', MulAction.toPerm_apply, MulAction.toPerm_apply,
      mem_smul_powersetCard_iff', mem_smul_powersetCard_iff', he2_inv]
    have hinv : πSum⁻¹ (Sum.inr j) = Sum.inr (π₂⁻¹ j) := by simp [πSum, Equiv.Perm.sumCongr]
    rw [hinv, Finset.mem_map]
    exact ⟨fun ⟨_, hb, h⟩ ↦ Sum.inr.inj h ▸ hb, fun hb ↦ ⟨π₂⁻¹ j, hb, rfl⟩⟩

private theorem fullCycleType_sumCongr {a b : ℕ}
    (π₁ : Equiv.Perm (Fin a)) (π₂ : Equiv.Perm (Fin b)) :
    (π₁.sumCongr π₂).fullCycleType = π₁.fullCycleType + π₂.fullCycleType := by
  have hinvL : ∀ x : Fin a ⊕ Fin b, isLeftProp ((π₁.sumCongr π₂) x) ↔ isLeftProp x := by
    rintro (i | j) <;> simp [Equiv.Perm.sumCongr, isLeftProp]
  rw [Equiv.Perm.fullCycleType_eq_add_subtypePerm _ isLeftProp hinvL]
  let eL : {x : Fin a ⊕ Fin b // isLeftProp x} ≃ Fin a :=
    { toFun := fun ⟨x, hx⟩ ↦ match x with | Sum.inl i => i | Sum.inr _ => by simp [isLeftProp] at hx
      invFun := fun i ↦ ⟨Sum.inl i, rfl⟩
      left_inv := fun ⟨x, hx⟩ ↦ by cases x with | inl _ => rfl | inr _ => simp [isLeftProp] at hx
      right_inv := fun _ ↦ rfl }
  let eR : {x : Fin a ⊕ Fin b // ¬ isLeftProp x} ≃ Fin b :=
    { toFun := fun ⟨x, hx⟩ ↦ match x with | Sum.inr j => j | Sum.inl _ => by simp [isLeftProp] at hx
      invFun := fun j ↦ ⟨Sum.inr j, by simp [isLeftProp]⟩
      left_inv := fun ⟨x, hx⟩ ↦ by cases x with | inr _ => rfl | inl _ => simp [isLeftProp] at hx
      right_inv := fun _ ↦ rfl }
  have hL : eL.permCongr ((π₁.sumCongr π₂).subtypePerm hinvL) = π₁ := by
    ext i; simp [eL, Equiv.permCongr_apply, Equiv.Perm.subtypePerm_apply, Equiv.Perm.sumCongr]
  have hR : eR.permCongr ((π₁.sumCongr π₂).subtypePerm fun x ↦ not_congr (hinvL x)) = π₂ := by
    ext j; simp [eR, Equiv.permCongr_apply, Equiv.Perm.subtypePerm_apply, Equiv.Perm.sumCongr]
  rw [← Equiv.Perm.fullCycleType_permCongr eL, hL, ← Equiv.Perm.fullCycleType_permCongr eR, hR]

private theorem fullCycleType_powersetCard_two_finTwo :
    (MulAction.toPerm (finRotate 2) :
      Equiv.Perm (Set.powersetCard (Fin 2) 2)).fullCycleType = {1} := by
  let p0 : Set.powersetCard (Fin 2) 2 := ⟨{0, 1}, Finset.card_pair (by decide)⟩
  have huniq : ∀ s : Set.powersetCard (Fin 2) 2, s = p0 := by
    intro s
    apply Subtype.ext
    have heq := Finset.eq_of_subset_of_card_le (Finset.subset_univ (s : Finset (Fin 2)))
      (by rw [Set.powersetCard.mem_iff.mp s.2, Finset.card_univ, Fintype.card_fin])
    exact heq.trans (by decide : Finset.univ = (p0 : Finset (Fin 2)))
  rw [Equiv.Perm.fullCycleType_of_forall_sameCycle (x := p0) _ (fun s ↦ by rw [huniq s]),
    Fintype.card_eq_one_iff.mpr ⟨p0, huniq⟩]

open scoped Fin.CommRing in
private theorem fullCycleType_finRotate_prodCongr_finTwo {m : ℕ} (hm : Odd m) :
    Equiv.Perm.fullCycleType ((finRotate m).prodCongr (finRotate 2)) = {2 * m} := by
  have hm_pos : 0 < m := hm.pos
  have : NeZero m := ⟨hm_pos.ne'⟩
  let π1 : Equiv.Perm (Fin m × Fin 2) := (finRotate m).prodCongr (finRotate 2)
  have hpow : ∀ (k : ℕ) (p : Fin m × Fin 2),
      (π1 ^ k) p = (p.1 + (↑k : Fin m), p.2 + (↑k : Fin 2)) := by
    intro k
    induction k with
    | zero => intro p; simp
    | succ k ih =>
      intro ⟨i, j⟩
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      change (finRotate m (i + (↑k : Fin m)), finRotate 2 (j + (↑k : Fin 2))) = _
      rw [finRotate_apply, finRotate_apply]
      exact Prod.ext (by push_cast; ring) (by push_cast; ring)
  have hcycle : ∀ p : Fin m × Fin 2, π1.SameCycle (0, 0) p := by
    intro ⟨a, b⟩
    let k : ℕ := if a.1 % 2 = b.1 then a.1 else a.1 + m
    refine ⟨k, ?_⟩
    rw [zpow_natCast, hpow k (0, 0), zero_add, zero_add]
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · rw [Fin.val_natCast]; dsimp [k]; split_ifs <;> simp [Nat.mod_eq_of_lt a.2]
    · rw [Fin.val_natCast]; dsimp [k]
      split_ifs with hmod
      · exact hmod
      · have hb2 := b.2; have hm2 := Nat.odd_iff.mp hm; omega
  rw [Equiv.Perm.fullCycleType_of_forall_sameCycle (x := (0, 0)) π1 hcycle,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]

end SumBlockDecomposition

/-! ### 2. Lemma `big_mult` and Corollary `nonunicor` (`Odd n`, `n ≥ 5`) -/

section OddFailure

private noncomputable def twoRowWitnessPerm (n : ℕ) (hn : 4 ≤ n) : Equiv.Perm (Fin n) :=
  (finSumFinEquiv.trans (finCongr (by omega : (n - 2) + 2 = n))).permCongr
    ((finRotate (n - 2)).sumCongr (finRotate 2))

private theorem permPartition_twoRowWitnessPerm (n : ℕ) (hn : 4 ≤ n) :
    permPartition (twoRowWitnessPerm n hn) = Nat.Partition.twoRow n 2 hn := by
  apply Nat.Partition.ext
  rw [parts_permPartition, twoRowWitnessPerm, Equiv.Perm.parts_partition_permCongr,
    ← Equiv.Perm.fullCycleType_def, fullCycleType_sumCongr, Equiv.Perm.fullCycleType_def,
    Equiv.Perm.fullCycleType_def, TauCeti.parts_partition_finRotate (by omega),
    TauCeti.parts_partition_finRotate (by omega), Nat.Partition.twoRow_parts,
    ite_eq_left (by omega : 0 < 2)]
  simp

/-- For odd `n ≥ 5` (stated with `4 ≤ n` and `Odd n`) and any `σ : Equiv.Perm (Fin n)` with
`permPartition σ = Nat.Partition.twoRow n 2 hn`, the characteristic polynomial of `σ` on
`M^{(n-2, 2)}` over `ℂ` is `(X ^ (n - 2) - 1) ^ ((n - 3) / 2) * (X ^ (2 * n - 4) - 1) * (X - 1)`
(Lemma `big_mult`). -/
theorem charpoly_permutationModule_twoRow_two_of_partition_twoRow_two {n : ℕ} (hn : 4 ≤ n)
    (hodd : Odd n) {σ : Equiv.Perm (Fin n)} (hσ : permPartition σ = Nat.Partition.twoRow n 2 hn) :
    ((TauCeti.permutationModuleFDRep (R := ℂ) (Nat.Partition.twoRow n 2 hn)).ρ σ).charpoly =
      (X ^ (n - 2) - 1) ^ ((n - 3) / 2) * (X ^ (2 * n - 4) - 1) * (X - 1) := by
  have hodd_m : Odd (n - 2) := by
    obtain ⟨k, rfl⟩ := hodd
    exact ⟨k - 1, by omega⟩
  let π₀ := twoRowWitnessPerm n hn
  have hparts : σ.partition.parts = π₀.partition.parts := by
    rw [← parts_permPartition σ, ← parts_permPartition π₀, hσ,
      permPartition_twoRowWitnessPerm n hn]
  rw [charpoly_eq_of_parts_partition_eq _ hparts,
    charpoly_permutationModuleFDRep_twoRow_two_eq_ofMulAction hn π₀]
  dsimp only [π₀, twoRowWitnessPerm]
  rw [← powersetCardCongr_permCongr_toPerm _ 2 _,
    Equiv.Perm.fullCycleType_permCongr, fullCycleType_powersetCard_two_sumCongr,
    fullCycleType_powersetCard_two_finRotate_of_odd hodd_m,
    fullCycleType_finRotate_prodCongr_finTwo hodd_m,
    fullCycleType_powersetCard_two_finTwo]
  have h1 : (n - 2 - 1) / 2 = (n - 3) / 2 := by omega
  have h2 : 2 * (n - 2) = 2 * n - 4 := by omega
  rw [h1, h2]
  simp only [Multiset.map_add, Multiset.prod_add, Multiset.map_replicate,
    Multiset.prod_replicate, Multiset.map_singleton, Multiset.prod_singleton, pow_one]

/-- For odd `n ≥ 5`, no permutation `σ` of cycle type `(n - 2, 2)` has `1` as an eigenvalue on
`S^{(2^2, 1^{n-4})}` (witness for Corollary `nonunicor`). -/
theorem not_hasEigenvalue_one_twoTwoOnes_of_partition_twoRow_two_of_odd {n : ℕ}
    (hn : 5 ≤ n) (hodd : Odd n) {σ : Equiv.Perm (Fin n)}
    (hσ : permPartition σ = Nat.Partition.twoRow n 2 (by omega)) :
    ¬ Module.End.HasEigenvalue
      ((TauCeti.spechtModuleℂ (Nat.Partition.twoRow n 2 (by omega)).conjugate).ρ σ) 1 := by
  have hev : evenPartCount σ.partition = 1 := by
    rw [evenPartCount_def, ← parts_permPartition σ, hσ, Nat.Partition.twoRow_parts,
      ite_eq_left (by omega : 0 < 2)]
    have hodd_m : ¬ Even (n - 2) := Nat.not_even_iff_odd.mpr (by
      obtain ⟨k, rfl⟩ := hodd
      exact ⟨k - 1, by omega⟩)
    rw [Multiset.insert_eq_cons, Multiset.filter_cons, ite_eq_right hodd_m, zero_add,
      Multiset.filter_singleton, ite_eq_left even_two, Multiset.card_singleton]
  have hsign : Equiv.Perm.sign σ = -1 := by
    rw [sign_perm_eq_neg_one_iff_odd_evenPartCount, hev]
    exact odd_one
  rw [hasEigenvalue_one_iff_neg_one_conjugate_of_odd _ hsign, Nat.Partition.conjugate_conjugate,
    hasEigenvalue_neg_one_specht_twoRow_two_iff (by omega) σ,
    charpoly_permutationModule_twoRow_two_of_partition_twoRow_two (by omega) hodd hσ]
  have hf1 : (X ^ (n - 2) - (1 : ℂ[X])).rootMultiplicity (-1) = 0 := by
    rw [rootMultiplicity_neg_one_X_pow_sub_one' (by omega), ite_eq_right]
    exact Nat.not_even_iff_odd.mpr (by obtain ⟨k, rfl⟩ := hodd; exact ⟨k - 1, by omega⟩)
  have hf2 : (X ^ (2 * n - 4) - (1 : ℂ[X])).rootMultiplicity (-1) = 1 := by
    rw [rootMultiplicity_neg_one_X_pow_sub_one' (by omega), ite_eq_left ⟨n - 2, by omega⟩]
  have hf3 : (X - (1 : ℂ[X])).rootMultiplicity (-1) = 0 := by
    rw [← C_1, Polynomial.rootMultiplicity_X_sub_C, ite_eq_right (by norm_num)]
  have hp1_ne : (X ^ (n - 2) - (1 : ℂ[X])) ^ ((n - 3) / 2) ≠ 0 :=
    pow_ne_zero _ (X_pow_sub_one_ne_zero' (by omega))
  have hp2_ne : X ^ (2 * n - 4) - (1 : ℂ[X]) ≠ 0 := X_pow_sub_one_ne_zero' (by omega)
  have hp3_ne : X - (1 : ℂ[X]) ≠ 0 := by rw [← C_1]; exact Polynomial.X_sub_C_ne_zero 1
  have hm12 : ((X ^ (n - 2) - (1 : ℂ[X])) ^ ((n - 3) / 2) *
      (X ^ (2 * n - 4) - 1)).rootMultiplicity (-1) =
      ((X ^ (n - 2) - (1 : ℂ[X])) ^ ((n - 3) / 2)).rootMultiplicity (-1) + 1 := by
    rw [Polynomial.rootMultiplicity_mul (mul_ne_zero hp1_ne hp2_ne), hf2]
  have hm_pow : ((X ^ (n - 2) - (1 : ℂ[X])) ^ ((n - 3) / 2)).rootMultiplicity (-1) = 0 := by
    induction ((n - 3) / 2) with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _
        (X_pow_sub_one_ne_zero' (by omega))) (X_pow_sub_one_ne_zero' (by omega))), ih, hf1]
  rw [Polynomial.rootMultiplicity_mul (mul_ne_zero (mul_ne_zero hp1_ne hp2_ne) hp3_ne),
    hm12, hm_pow, hf3, hev]
  omega

/-- For odd `n ≥ 5`, the Specht module `S^{(2^2, 1^{n-4})}` is not unisingular
(Corollary `nonunicor`). -/
theorem not_isUnisingular_spechtModuleℂ_twoTwoOnes_of_odd {n : ℕ} (hn : 5 ≤ n) (hodd : Odd n) :
    ¬ IsUnisingular
      (TauCeti.spechtModuleℂ (Nat.Partition.twoRow n 2 (by omega)).conjugate) := by
  rw [not_isUnisingular_iff_exists_not_hasEigenvalue]
  exact ⟨twoRowWitnessPerm n (by omega),
    not_hasEigenvalue_one_twoTwoOnes_of_partition_twoRow_two_of_odd hn hodd
      (permPartition_twoRowWitnessPerm n (by omega))⟩

end OddFailure

/-! ### 3. Even-Cycle Subset Action, Proposition `char_div`, and Lemma `aux_lem` -/

section DivisibilityAndTranspositions

open scoped Fin.CommRing

private def cycDistEven {m : ℕ} (a b : Fin m) : ℕ := min (b - a).val (a - b).val

private theorem cycDistEven_comm {m : ℕ} (a b : Fin m) :
    cycDistEven a b = cycDistEven b a := min_comm _ _

private theorem cycDistEven_add_right {m : ℕ} [NeZero m] (a b c : Fin m) :
    cycDistEven (a + c) (b + c) = cycDistEven a b := by
  have h1 : b + c - (a + c) = b - a := by abel
  have h2 : a + c - (b + c) = a - b := by abel
  simp [cycDistEven, h1, h2]

private theorem cycDistEven_bounds {m : ℕ} [NeZero m] {a b : Fin m} (hab : a ≠ b) :
    1 ≤ cycDistEven a b ∧ cycDistEven a b ≤ m / 2 := by
  have hba_ne : (b - a).val ≠ 0 := fun h ↦ hab (sub_eq_zero.mp (Fin.ext (by simpa using h))).symm
  have hab_ne : (a - b).val ≠ 0 := fun h ↦ hab (sub_eq_zero.mp (Fin.ext (by simpa using h)))
  have hsum : (b - a).val + (a - b).val = m := by
    have hlt : (b - a).val < m := (b - a).2
    rw [(neg_sub b a).symm, Fin.val_neg' (b - a), Nat.mod_eq_of_lt (by omega)]; omega
  dsimp [cycDistEven]; omega

private noncomputable def pairDistEven {m : ℕ} (s : Set.powersetCard (Fin m) 2) : ℕ :=
  let hne : (s : Finset (Fin m)).Nonempty :=
    Finset.card_pos.mp (by rw [Set.powersetCard.mem_iff.mp s.2]; norm_num)
  cycDistEven ((s : Finset (Fin m)).min' hne) ((s : Finset (Fin m)).max' hne)

private theorem pairDistEven_eq_of_eq_pair {m : ℕ} {s : Set.powersetCard (Fin m) 2}
    {a b : Fin m} (hs : (s : Finset (Fin m)) = {a, b}) : pairDistEven s = cycDistEven a b := by
  have hne : (s : Finset (Fin m)).Nonempty :=
    Finset.card_pos.mp (by rw [Set.powersetCard.mem_iff.mp s.2]; norm_num)
  let x := (s : Finset (Fin m)).min' hne
  let y := (s : Finset (Fin m)).max' hne
  have hx_mem : x ∈ ({a, b} : Finset (Fin m)) := hs ▸ Finset.min'_mem _ hne
  have hy_mem : y ∈ ({a, b} : Finset (Fin m)) := hs ▸ Finset.max'_mem _ hne
  have hab : a ≠ b := fun h ↦ by
    have hc := Set.powersetCard.mem_iff.mp s.2
    rw [hs, h, Finset.pair_eq_singleton, Finset.card_singleton] at hc; omega
  have hxy : x < y := by
    by_contra hge
    have hxeq := le_antisymm (Finset.min'_le _ _ (Finset.max'_mem _ hne)) (not_lt.mp hge)
    have ha_mem : a ∈ (s : Finset (Fin m)) := hs ▸ Finset.mem_insert_self a {b}
    have hb_mem : b ∈ (s : Finset (Fin m)) := hs ▸ by simp
    have ha_eq := le_antisymm (hxeq ▸ Finset.le_max' _ a ha_mem) (Finset.min'_le _ a ha_mem)
    have hb_eq := le_antisymm (hxeq ▸ Finset.le_max' _ b hb_mem) (Finset.min'_le _ b hb_mem)
    exact hab (ha_eq.trans hb_eq.symm)
  change cycDistEven x y = cycDistEven a b
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx_mem hy_mem
  rcases hx_mem with hx | hx <;> rcases hy_mem with hy | hy
  · exact absurd (hx.trans hy.symm) hxy.ne
  · rw [hx, hy]
  · rw [hx, hy, cycDistEven_comm]
  · exact absurd (hx.trans hy.symm) hxy.ne

private theorem exists_pair_add_of_pairDistEven {m : ℕ} [NeZero m] (_hm2 : 2 ≤ m)
    (s : Set.powersetCard (Fin m) 2) :
    ∃ u : Fin m, (s : Finset (Fin m)) = {u, u + (↑(pairDistEven s) : Fin m)} := by
  obtain ⟨a, b, hab, hs⟩ := Finset.card_eq_two.mp (Set.powersetCard.mem_iff.mp s.2)
  have hdist : pairDistEven s = cycDistEven a b := pairDistEven_eq_of_eq_pair hs
  have hbnd := cycDistEven_bounds hab
  have hlt_m : pairDistEven s < m := by rw [hdist]; omega
  rcases min_cases (b - a).val (a - b).val with ⟨hmin, _⟩ | ⟨hmin, _⟩
  · refine ⟨a, ?_⟩
    have hval : (b - a).val = pairDistEven s := by rw [hdist, cycDistEven, hmin]
    have hfin : b - a = (↑(pairDistEven s) : Fin m) := Fin.ext (by
      rw [hval, Fin.val_natCast, Nat.mod_eq_of_lt hlt_m])
    have hb_eq : b = a + (↑(pairDistEven s) : Fin m) := by rw [← hfin]; abel
    rw [hs, hb_eq]
  · refine ⟨b, ?_⟩
    have hval : (a - b).val = pairDistEven s := by rw [hdist, cycDistEven, hmin]
    have hfin : a - b = (↑(pairDistEven s) : Fin m) := Fin.ext (by
      rw [hval, Fin.val_natCast, Nat.mod_eq_of_lt hlt_m])
    have ha_eq : a = b + (↑(pairDistEven s) : Fin m) := by rw [← hfin]; abel
    rw [hs, ha_eq, Finset.pair_comm]

private theorem finRotate_zpow_apply' {m : ℕ} [NeZero m] (k : ℤ) (x : Fin m) :
    ((finRotate m ^ k) : Equiv.Perm (Fin m)) x = x + (↑k : Fin m) := by
  induction k using Int.induction_on generalizing x with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one, Equiv.Perm.mul_apply, finRotate_apply, ih]
    push_cast
    ring
  | pred k ih =>
    have hstep : ∀ y : Fin m, (finRotate m)⁻¹ y = y - 1 := by
      intro y
      apply (finRotate m).injective
      have h1 : finRotate m ((finRotate m)⁻¹ y) = y := by
        rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
      rw [h1, finRotate_apply]
      abel
    rw [zpow_sub_one, Equiv.Perm.mul_apply, hstep, ih]
    push_cast
    ring

private theorem smul_pair_powersetCard' {α : Type*} [DecidableEq α]
    (g : Equiv.Perm α) (s : Set.powersetCard α 2) {a b : α} (hs : (s : Finset α) = {a, b}) :
    ((g • s : Set.powersetCard α 2) : Finset α) = {g a, g b} := by
  ext x
  rw [mem_smul_powersetCard_iff', hs]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (h | h)
    · left; rw [← h, ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
    · right; rw [← h, ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
  · rintro (rfl | rfl)
    · left; rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
    · right; rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]

private theorem cycDistEven_zero_natCast {m d : ℕ} [NeZero m] (hd1 : 1 ≤ d) (hd2 : d ≤ m / 2) :
    cycDistEven (0 : Fin m) (↑d : Fin m) = d := by
  have hm_pos : 0 < m := NeZero.pos m
  have hd_lt : d < m := by omega
  dsimp [cycDistEven]
  rw [sub_zero, zero_sub]
  have hval : (↑d : Fin m).val = d := by rw [Fin.val_natCast, Nat.mod_eq_of_lt hd_lt]
  have hneg : (-(↑d : Fin m)).val = m - d := by
    rw [Fin.val_neg' (↑d : Fin m), hval, Nat.mod_eq_of_lt (by omega)]
  rw [hval, hneg]
  exact min_eq_left (by omega)

/-- For any even natural number `m ≥ 2`, `finRotate m` acting on `Set.powersetCard (Fin m) 2`
decomposes into `m / 2 - 1` cycles of length `m` and one antipodal cycle of length `m / 2`. -/
theorem fullCycleType_powersetCard_two_finRotate_of_even {m : ℕ} (hm2 : 2 ≤ m) (heven : Even m) :
    (MulAction.toPerm (finRotate m) :
      Equiv.Perm (Set.powersetCard (Fin m) 2)).fullCycleType =
      (m / 2) ::ₘ Multiset.replicate (m / 2 - 1) m := by
  have : NeZero m := ⟨by omega⟩
  let τ : Equiv.Perm (Set.powersetCard (Fin m) 2) := MulAction.toPerm (finRotate m)
  have hsame : ∀ s t : Set.powersetCard (Fin m) 2,
      τ.SameCycle s t ↔ pairDistEven s = pairDistEven t := by
    intro s t
    constructor
    · rintro ⟨k, rfl⟩
      rw [zpow_toPerm_powersetCard']
      obtain ⟨u, hu⟩ := exists_pair_add_of_pairDistEven hm2 s
      have hrot := smul_pair_powersetCard' (finRotate m ^ k) s hu
      rw [finRotate_zpow_apply', finRotate_zpow_apply'] at hrot
      rw [pairDistEven_eq_of_eq_pair hrot, cycDistEven_add_right, ← pairDistEven_eq_of_eq_pair hu]
    · intro hst
      obtain ⟨u₁, hu₁⟩ := exists_pair_add_of_pairDistEven hm2 s
      obtain ⟨u₂, hu₂⟩ := exists_pair_add_of_pairDistEven hm2 t
      let k : ℤ := ((u₂ - u₁ : Fin m) : ℕ)
      refine ⟨k, Subtype.ext ?_⟩
      rw [zpow_toPerm_powersetCard']
      have hrot := smul_pair_powersetCard' (finRotate m ^ k) s hu₁
      have hk_fin : (↑k : Fin m) = u₂ - u₁ := by dsimp [k]; norm_cast
      rw [finRotate_zpow_apply', finRotate_zpow_apply', hk_fin] at hrot
      have h1 : u₁ + (u₂ - u₁) = u₂ := by abel
      have h2 : u₁ + (↑(pairDistEven s) : Fin m) + (u₂ - u₁) =
          u₂ + (↑(pairDistEven t) : Fin m) := by rw [hst]; abel
      rw [h1, h2] at hrot
      exact hrot.trans hu₂.symm
  rw [Equiv.Perm.fullCycleType_eq_map_card_filter τ pairDistEven hsame]
  trans ((Finset.Icc 1 (m / 2)).val.map fun c ↦
    (Finset.univ.filter fun s : Set.powersetCard (Fin m) 2 ↦ pairDistEven s = c).card)
  · refine Multiset.map_congr (congrArg Finset.val (Finset.ext fun d ↦ ?_))
      fun c _ ↦ congrArg Finset.card (Finset.filter_congr_decidable _ _ _)
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_Icc]
    constructor
    · rintro ⟨s, rfl⟩
      obtain ⟨a, b, hab, hs⟩ := Finset.card_eq_two.mp (Set.powersetCard.mem_iff.mp s.2)
      rw [pairDistEven_eq_of_eq_pair hs]
      exact cycDistEven_bounds hab
    · rintro ⟨hd1, hd2⟩
      have hne : (0 : Fin m) ≠ (↑d : Fin m) := by
        intro h
        have hv := congrArg Fin.val h
        rw [Fin.val_zero, Fin.val_natCast, Nat.mod_eq_of_lt (by omega)] at hv
        omega
      refine ⟨⟨{0, (↑d : Fin m)}, Finset.card_pair hne⟩, ?_⟩
      rw [pairDistEven_eq_of_eq_pair rfl]
      exact cycDistEven_zero_natCast hd1 hd2
  have hfib_lt : ∀ d ∈ Finset.Ico 1 (m / 2),
      (Finset.univ.filter fun s : Set.powersetCard (Fin m) 2 ↦ pairDistEven s = d).card = m := by
    intro d hd
    rw [Finset.mem_Ico] at hd
    have hne_d : ∀ u : Fin m, u ≠ u + (↑d : Fin m) := fun u h ↦ by
      have hv := congrArg Fin.val (show (↑d : Fin m) = 0 by simpa using (congrArg (· - u) h).symm)
      rw [Fin.val_zero, Fin.val_natCast, Nat.mod_eq_of_lt (by omega)] at hv; omega
    let phi : Fin m → {s : Set.powersetCard (Fin m) 2 // pairDistEven s = d} := fun u ↦
      ⟨⟨{u, u + (↑d : Fin m)}, Finset.card_pair (hne_d u)⟩, by
        rw [pairDistEven_eq_of_eq_pair rfl]
        have h0 := cycDistEven_add_right (0 : Fin m) (↑d : Fin m) u
        rw [zero_add, add_comm (↑d : Fin m) u] at h0
        rw [h0]
        exact cycDistEven_zero_natCast hd.1 (by omega)⟩
    have hbij : Function.Bijective phi := by
      constructor
      · intro u₁ u₂ hu
        have hset : ({u₁, u₁ + (↑d : Fin m)} : Finset (Fin m)) = {u₂, u₂ + (↑d : Fin m)} :=
          congrArg (fun s ↦ (s.1 : Finset (Fin m))) hu
        have hmem : u₁ ∈ ({u₂, u₂ + (↑d : Fin m)} : Finset (Fin m)) :=
          hset ▸ Finset.mem_insert_self _ _
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | hu₁
        · rfl
        · have hmem2 : u₁ + (↑d : Fin m) ∈ ({u₂, u₂ + (↑d : Fin m)} : Finset (Fin m)) :=
            hset ▸ by simp
          rw [hu₁] at hmem2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem2
          rcases hmem2 with heq | heq
          · have h2d : (↑(2 * d) : Fin m) = 0 := by
              have h' : (2 : Fin m) * (↑d : Fin m) = 0 := by
                rw [two_mul]; linear_combination heq
              simpa [Nat.cast_mul] using h'
            have hv := congrArg Fin.val h2d
            rw [Fin.val_zero, Fin.val_natCast, Nat.mod_eq_of_lt (by omega)] at hv; omega
          · have hv := congrArg Fin.val (show (↑d : Fin m) = 0 by linear_combination heq)
            rw [Fin.val_zero, Fin.val_natCast, Nat.mod_eq_of_lt (by omega)] at hv; omega
      · rintro ⟨s, hs⟩
        obtain ⟨u, hu⟩ := exists_pair_add_of_pairDistEven hm2 s
        rw [hs] at hu
        exact ⟨u, Subtype.ext (Subtype.ext hu.symm)⟩
    rw [← Fintype.card_subtype, ← Fintype.card_of_bijective hbij, Fintype.card_fin]
  have hfib_half :
      (Finset.univ.filter fun s : Set.powersetCard (Fin m) 2 ↦
        pairDistEven s = m / 2).card = m / 2 := by
    rcases heven with ⟨k, rfl⟩
    have hk1 : 1 ≤ k := by omega
    have hhalf : (k + k) / 2 = k := by omega
    rw [hhalf]
    have hne_k : ∀ u : Fin k, (⟨u.1, by omega⟩ : Fin (k + k)) ≠ ⟨u.1 + k, by omega⟩ :=
      fun u h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega
    let psi : Fin k → {s : Set.powersetCard (Fin (k + k)) 2 // pairDistEven s = k} := fun u ↦
      ⟨⟨{⟨u.1, by omega⟩, ⟨u.1 + k, by omega⟩}, Finset.card_pair (hne_k u)⟩, by
        rw [pairDistEven_eq_of_eq_pair rfl]
        have hcast : (⟨u.1 + k, by omega⟩ : Fin (k + k)) =
            (⟨u.1, by omega⟩ : Fin (k + k)) + (↑k : Fin (k + k)) := by
          ext
          rw [Fin.val_add, Fin.val_natCast, Nat.mod_eq_of_lt (by omega : k < k + k),
            Nat.mod_eq_of_lt (by omega : u.1 + k < k + k)]
        rw [hcast]
        have h0 := cycDistEven_add_right (0 : Fin (k + k)) (↑k : Fin (k + k)) ⟨u.1, by omega⟩
        rw [zero_add, add_comm (↑k : Fin (k + k))] at h0
        rw [h0]
        exact cycDistEven_zero_natCast hk1 (by omega)⟩
    have hbij : Function.Bijective psi := by
      constructor
      · intro u₁ u₂ hu
        have hset : ({(⟨u₁.1, by omega⟩ : Fin (k + k)), (⟨u₁.1 + k, by omega⟩ : Fin (k + k))} :
            Finset (Fin (k + k))) =
            {(⟨u₂.1, by omega⟩ : Fin (k + k)), (⟨u₂.1 + k, by omega⟩ : Fin (k + k))} :=
          congrArg (fun s ↦ (s.1 : Finset (Fin (k + k)))) hu
        have hmem : (⟨u₁.1, by omega⟩ : Fin (k + k)) ∈
            ({(⟨u₂.1, by omega⟩ : Fin (k + k)), (⟨u₂.1 + k, by omega⟩ : Fin (k + k))} :
              Finset (Fin (k + k))) :=
          hset ▸ Finset.mem_insert_self _ _
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hmem
        rcases hmem with h1 | h2
        · exact Fin.ext h1
        · omega
      · rintro ⟨s, hs⟩
        obtain ⟨w, hw⟩ := exists_pair_add_of_pairDistEven hm2 s
        rw [hs] at hw
        by_cases hlt : w.1 < k
        · refine ⟨⟨w.1, hlt⟩, Subtype.ext (Subtype.ext ?_)⟩
          have hadd : w + (↑k : Fin (k + k)) = ⟨w.1 + k, by omega⟩ := by
            ext
            rw [Fin.val_add, Fin.val_natCast, Nat.mod_eq_of_lt (by omega : k < k + k),
              Nat.mod_eq_of_lt (by omega : w.1 + k < k + k)]
          dsimp only [psi]
          rw [hw, hadd]
        · refine ⟨⟨w.1 - k, by omega⟩, Subtype.ext (Subtype.ext ?_)⟩
          have h1 : (⟨w.1 - k + k, by omega⟩ : Fin (k + k)) = w := Fin.ext (by dsimp; omega)
          have h2 : w + (↑k : Fin (k + k)) = ⟨w.1 - k, by omega⟩ := by
            ext
            rw [Fin.val_add, Fin.val_natCast, Nat.mod_eq_of_lt (by omega : k < k + k)]
            dsimp
            have hw2 : w.1 < k + k := w.2
            have heq : (w.1 + k) % (k + k) = w.1 - k := by
              have : w.1 + k = (w.1 - k) + (k + k) := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            exact heq
          dsimp only [psi]
          rw [hw, h1, h2, Finset.pair_comm]
    rw [← Fintype.card_subtype, ← Fintype.card_of_bijective hbij, Fintype.card_fin]
  have hicc : Finset.Icc 1 (m / 2) = insert (m / 2) (Finset.Ico 1 (m / 2)) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [hicc, Finset.insert_val_of_notMem (by simp), Multiset.map_cons, hfib_half]
  congr 1
  have hmap : ((Finset.Ico 1 (m / 2)).val.map fun d ↦
      (Finset.univ.filter fun s : Set.powersetCard (Fin m) 2 ↦ pairDistEven s = d).card) =
      (Finset.Ico 1 (m / 2)).val.map fun _ ↦ m := by
    refine Multiset.map_congr rfl fun d hd ↦ hfib_lt d (by simpa using hd)
  rw [hmap, Multiset.map_const', Finset.card_val, Nat.card_Ico]

private theorem dvd_charpoly_permutationModule_twoRow_two_of_mem_parts {n d : ℕ} (hn : 4 ≤ n)
    {σ : Equiv.Perm (Fin n)} (hd_mem : d ∈ σ.partition.parts) :
    ((MulAction.toPerm (finRotate d) :
      Equiv.Perm (Set.powersetCard (Fin d) 2)).fullCycleType.map fun c ↦
        (X ^ c - 1 : ℂ[X])).prod ∣
      ((TauCeti.permutationModuleFDRep (R := ℂ) (Nat.Partition.twoRow n 2 hn)).ρ σ).charpoly := by
  have hd_pos : 1 ≤ d := Nat.succ_le_of_lt (σ.partition.parts_pos hd_mem)
  have hsum_er : (σ.partition.parts.erase d).sum + d = n := by
    have hs := (permPartition σ).parts_sum
    rw [parts_permPartition, ← Multiset.cons_erase hd_mem, Multiset.sum_cons] at hs
    omega
  have hdn : d ≤ n := by omega
  let ν : (n - d).Partition :=
    ⟨σ.partition.parts.erase d, fun {x} hx ↦ σ.partition.parts_pos (Multiset.mem_of_mem_erase hx),
      by omega⟩
  obtain ⟨ρ, hρ⟩ := exists_perm_parts_partition_eq ν
  let π₀ : Equiv.Perm (Fin n) :=
    (finSumFinEquiv.trans (finCongr (by omega : d + (n - d) = n))).permCongr
      ((finRotate d).sumCongr ρ)
  have hpart : σ.partition = π₀.partition := by
    apply Nat.Partition.ext
    rw [Equiv.Perm.parts_partition_permCongr,
      ← Equiv.Perm.fullCycleType_def ((finRotate d).sumCongr ρ),
      fullCycleType_sumCongr, Equiv.Perm.fullCycleType_def, Equiv.Perm.fullCycleType_def,
      TauCeti.parts_partition_finRotate (by omega), hρ, Multiset.singleton_add,
      Multiset.cons_erase hd_mem]
  rw [charpoly_eq_of_partition_eq _ hpart,
    charpoly_permutationModuleFDRep_twoRow_two_eq_ofMulAction hn π₀,
    ← powersetCardCongr_permCongr_toPerm _ 2 _, Equiv.Perm.fullCycleType_permCongr,
    fullCycleType_powersetCard_two_sumCongr, Multiset.map_add, Multiset.map_add,
    Multiset.prod_add, Multiset.prod_add]
  exact ⟨_, mul_assoc _ _ _⟩

/-- Proposition `char_div`(1) (`arXiv:2406.16558`, Section 4.3): for `n ≥ 4`, `σ ∈ S_n`, and any
even part `d ≥ 2` of `σ.partition`, `(X ^ d - 1) ^ (d / 2 - 1) * (X ^ (d / 2) - 1)` divides the
characteristic polynomial of `σ` on `M^{(n-2, 2)}`. -/
theorem dvd_charpoly_permutationModule_twoRow_two_of_even_part {n d : ℕ} (hn : 4 ≤ n)
    {σ : Equiv.Perm (Fin n)} (hd_mem : d ∈ σ.partition.parts) (hd2 : 2 ≤ d) (heven : Even d) :
    ((X ^ d - 1 : ℂ[X]) ^ (d / 2 - 1) * (X ^ (d / 2) - 1)) ∣
      ((TauCeti.permutationModuleFDRep (R := ℂ) (Nat.Partition.twoRow n 2 hn)).ρ σ).charpoly := by
  have hdvd := dvd_charpoly_permutationModule_twoRow_two_of_mem_parts hn hd_mem
  rw [fullCycleType_powersetCard_two_finRotate_of_even hd2 heven, Multiset.map_cons,
    Multiset.prod_cons, Multiset.map_replicate, Multiset.prod_replicate, mul_comm] at hdvd
  exact hdvd

/-- Proposition `char_div`(2) (`arXiv:2406.16558`, Section 4.3): for `n ≥ 4`, `σ ∈ S_n`, and any
odd part `d ≥ 3` of `σ.partition`, `(X ^ d - 1) ^ ((d - 1) / 2)` divides the characteristic
polynomial of `σ` on `M^{(n-2, 2)}`. -/
theorem dvd_charpoly_permutationModule_twoRow_two_of_odd_part {n d : ℕ} (hn : 4 ≤ n)
    {σ : Equiv.Perm (Fin n)} (hd_mem : d ∈ σ.partition.parts) (_hd3 : 3 ≤ d) (hodd : Odd d) :
    ((X ^ d - 1 : ℂ[X]) ^ ((d - 1) / 2)) ∣
      ((TauCeti.permutationModuleFDRep (R := ℂ) (Nat.Partition.twoRow n 2 hn)).ρ σ).charpoly := by
  have hdvd := dvd_charpoly_permutationModule_twoRow_two_of_mem_parts hn hd_mem
  rw [fullCycleType_powersetCard_two_finRotate_of_odd hodd, Multiset.map_replicate,
    Multiset.prod_replicate] at hdvd
  exact hdvd

private noncomputable def transpositionsPerm : ∀ m : ℕ, Equiv.Perm (Fin (2 * m))
  | 0 => 1
  | m + 1 =>
    (finSumFinEquiv.trans (finCongr (by omega : 2 + 2 * m = 2 * (m + 1)))).permCongr
      ((finRotate 2).sumCongr (transpositionsPerm m))

private theorem transpositionsPerm_sq : ∀ m : ℕ, (transpositionsPerm m) ^ 2 = 1
  | 0 => by simp [transpositionsPerm]
  | m + 1 => Equiv.Perm.ext fun x ↦ by
    let e := finSumFinEquiv.trans (finCongr (by omega : 2 + 2 * m = 2 * (m + 1)))
    change e.permCongr ((finRotate 2).sumCongr (transpositionsPerm m))
      (e.permCongr ((finRotate 2).sumCongr (transpositionsPerm m)) x) = x
    simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply]
    set y := e.symm x
    have hy : ((finRotate 2).sumCongr (transpositionsPerm m))
        (((finRotate 2).sumCongr (transpositionsPerm m)) y) = y := by
      cases y with
      | inl i =>
        simp only [Equiv.Perm.sumCongr_apply, Sum.map_inl, Sum.inl.injEq]
        fin_cases i <;> decide
      | inr j =>
        simp only [Equiv.Perm.sumCongr_apply, Sum.map_inr, Sum.inr.injEq]
        have hm := Equiv.Perm.ext_iff.mp (transpositionsPerm_sq m) j
        simpa [sq] using hm
    rw [hy, Equiv.apply_symm_apply]

private theorem transpositionsPerm_no_fixed :
    ∀ (m : ℕ) (x : Fin (2 * m)), transpositionsPerm m x ≠ x
  | 0, x => Fin.elim0 x
  | m + 1, x => by
    intro h
    let e := finSumFinEquiv.trans (finCongr (by omega : 2 + 2 * m = 2 * (m + 1)))
    change e.permCongr ((finRotate 2).sumCongr (transpositionsPerm m)) x = x at h
    rw [Equiv.permCongr_apply] at h
    have h' := e.symm.congr_arg h
    rw [Equiv.symm_apply_apply] at h'
    rcases hy : e.symm x with i | j
    · rw [hy] at h'
      simp only [Equiv.Perm.sumCongr_apply, Sum.map_inl, Sum.inl.injEq] at h'
      fin_cases i <;> revert h' <;> decide
    · rw [hy] at h'
      simp only [Equiv.Perm.sumCongr_apply, Sum.map_inr, Sum.inr.injEq] at h'
      exact transpositionsPerm_no_fixed m j h'

private theorem parts_partition_transpositionsPerm :
    ∀ m : ℕ, (transpositionsPerm m).partition.parts = Multiset.replicate m 2
  | 0 => by simp [transpositionsPerm]
  | m + 1 => by
    rw [transpositionsPerm, Equiv.Perm.parts_partition_permCongr, ← Equiv.Perm.fullCycleType_def,
      fullCycleType_sumCongr, Equiv.Perm.fullCycleType_def,
      TauCeti.parts_partition_finRotate (by omega), Equiv.Perm.fullCycleType_def,
      parts_partition_transpositionsPerm m, Multiset.singleton_add, Multiset.replicate_succ]

private theorem fullCycleType_of_sq_eq_one_no_fixed {α : Type*} [Fintype α] [DecidableEq α]
    (τ : Equiv.Perm α) (hsq : τ ^ 2 = 1) (hnofix : ∀ x : α, τ x ≠ x) {k : ℕ}
    (hcard : Fintype.card α = 2 * k) :
    τ.fullCycleType = Multiset.replicate k 2 := by
  have hall2 : ∀ d ∈ τ.fullCycleType, d = 2 := by
    intro d hd
    have hpos := Equiv.Perm.pos_of_mem_fullCycleType hd
    rw [Equiv.Perm.fullCycleType_def] at hd
    have hdvd : d ∣ orderOf τ := Equiv.Perm.dvd_of_mem_parts_partition hd
    have hdvd2 : d ∣ 2 := hdvd.trans (orderOf_dvd_of_pow_eq_one hsq)
    have hle2 : d ≤ 2 := Nat.le_of_dvd (by omega) hdvd2
    have hne1 : d ≠ 1 := by
      rintro rfl
      have hc1 : 0 < τ.partition.parts.count 1 := Multiset.count_pos.mpr hd
      rw [Equiv.Perm.count_one_parts_partition] at hc1
      have hlt : τ.support.card < Fintype.card α := by omega
      have hsup : τ.support = Finset.univ := by
        ext x
        simp [Equiv.Perm.mem_support, hnofix x]
      rw [hsup, Finset.card_univ] at hlt
      omega
    omega
  have hrep : τ.fullCycleType = Multiset.replicate τ.fullCycleType.card 2 :=
    Multiset.eq_replicate_card.mpr hall2
  have hsum := Equiv.Perm.sum_fullCycleType τ
  rw [hrep, Multiset.sum_replicate, smul_eq_mul, hcard] at hsum
  have hkc : τ.fullCycleType.card = k := by omega
  rwa [hkc] at hrep

private theorem fullCycleType_powersetCard_two_transpositionsPerm :
    ∀ m : ℕ, (MulAction.toPerm (transpositionsPerm m) :
      Equiv.Perm (Set.powersetCard (Fin (2 * m)) 2)).fullCycleType =
      Multiset.replicate m 1 + Multiset.replicate (m ^ 2 - m) 2
  | 0 => by
    have : IsEmpty (Set.powersetCard (Fin 0) 2) := ⟨fun s ↦ by
      have hc := Finset.card_le_univ (s : Finset (Fin 0))
      rw [Set.powersetCard.mem_iff.mp s.2, Fintype.card_fin] at hc
      omega⟩
    rw [Equiv.Perm.fullCycleType_def, Equiv.Perm.parts_partition_of_isEmpty]
    simp
  | m + 1 => by
    rw [transpositionsPerm, ← powersetCardCongr_permCongr_toPerm _ 2 _,
      Equiv.Perm.fullCycleType_permCongr, fullCycleType_powersetCard_two_sumCongr,
      fullCycleType_powersetCard_two_finTwo,
      fullCycleType_powersetCard_two_transpositionsPerm m]
    have hprod : Equiv.Perm.fullCycleType ((finRotate 2).prodCongr (transpositionsPerm m)) =
        Multiset.replicate (2 * m) 2 := by
      refine fullCycleType_of_sq_eq_one_no_fixed _ ?_ ?_ ?_
      · refine Equiv.Perm.ext fun ⟨i, j⟩ ↦ Prod.ext ?_ ?_
        · change finRotate 2 (finRotate 2 i) = i; fin_cases i <;> decide
        · have hm := Equiv.Perm.ext_iff.mp (transpositionsPerm_sq m) j
          simpa [sq, Equiv.Perm.mul_apply] using hm
      · intro ⟨i, j⟩ h
        have hi : finRotate 2 i = i := congrArg Prod.fst h
        fin_cases i <;> revert hi <;> decide
      · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    rw [hprod]
    have hsq_eq : 2 * m + (m ^ 2 - m) = (m + 1) ^ 2 - (m + 1) := by
      rcases m with _ | m
      · simp
      · have h1 : (m + 1) ≤ (m + 1) ^ 2 := Nat.le_self_pow (by omega) _
        have h2 : (m + 1 + 1) ≤ (m + 1 + 1) ^ 2 := Nat.le_self_pow (by omega) _
        zify [h1, h2]
        ring
    have harr : ({1} : Multiset ℕ) + Multiset.replicate (2 * m) 2 +
        (Multiset.replicate m 1 + Multiset.replicate (m ^ 2 - m) 2) =
        ({1} + Multiset.replicate m 1) +
          (Multiset.replicate (2 * m) 2 + Multiset.replicate (m ^ 2 - m) 2) := by ac_rfl
    rw [harr, Multiset.singleton_add, ← Multiset.replicate_succ,
      ← Multiset.replicate_add (2 * m) (m ^ 2 - m) 2, hsq_eq]

/-- Lemma `aux_lem` (`arXiv:2406.16558`, Section 4.3): for every `m ≥ 2` (and in particular every
odd `m ≥ 3`, with `n = 2 * m ≥ 4`) and every product `σ ∈ S_{2m}` of `m` disjoint transpositions,
the characteristic polynomial of `σ` on `M^{(2m - 2, 2)}` is
`(X - 1) ^ m * (X ^ 2 - 1) ^ (m ^ 2 - m)`. -/
theorem charpoly_permutationModule_twoRow_two_of_disjoint_transpositions {m : ℕ} (hm : 2 ≤ m)
    {σ : Equiv.Perm (Fin (2 * m))} (hσ : σ.partition.parts = Multiset.replicate m 2) :
    ((TauCeti.permutationModuleFDRep (R := ℂ)
      (Nat.Partition.twoRow (2 * m) 2 (by omega))).ρ σ).charpoly =
      (X - 1) ^ m * (X ^ 2 - 1) ^ (m ^ 2 - m) := by
  have hpart : σ.partition = (transpositionsPerm m).partition :=
    Nat.Partition.ext (hσ.trans (parts_partition_transpositionsPerm m).symm)
  rw [charpoly_eq_of_partition_eq _ hpart,
    charpoly_permutationModuleFDRep_twoRow_two_eq_ofMulAction (by omega) (transpositionsPerm m),
    fullCycleType_powersetCard_two_transpositionsPerm m,
    Multiset.map_add, Multiset.prod_add, Multiset.map_replicate, Multiset.prod_replicate,
    Multiset.map_replicate, Multiset.prod_replicate, pow_one]

end DivisibilityAndTranspositions

/-! ### 4. Proposition `uni_prop` and Theorem `(2^2, 1^{n-4})` (`n ≥ 5`) -/

section MainTwoTwoTheorem

private noncomputable def permOfPartsList : ∀ L : List ℕ, Equiv.Perm (Fin L.sum)
  | [] => 1
  | d :: L =>
    (finSumFinEquiv.trans (finCongr (List.sum_cons).symm)).permCongr
      ((finRotate d).sumCongr (permOfPartsList L))

private theorem multiset_filter_replicate {α : Type*} (p : α → Prop) [DecidablePred p]
    (n : ℕ) (a : α) :
    (Multiset.replicate n a).filter p = if p a then Multiset.replicate n a else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Multiset.replicate_succ, Multiset.filter_cons, ih]
    split_ifs <;> simp

private theorem parts_partition_permOfPartsList :
    ∀ (L : List ℕ) (_ : ∀ d ∈ L, 1 ≤ d),
      (permOfPartsList L).partition.parts = Multiset.ofList L
  | [], _ => by
    have : IsEmpty (Fin [].sum) := by dsimp; infer_instance
    exact Equiv.Perm.parts_partition_of_isEmpty _
  | d :: L, hL => by
    have hd : 1 ≤ d := hL d List.mem_cons_self
    have hrest : ∀ x ∈ L, 1 ≤ x := fun x hx ↦ hL x (List.mem_cons_of_mem d hx)
    rw [permOfPartsList, Equiv.Perm.parts_partition_permCongr,
      ← Equiv.Perm.fullCycleType_def ((finRotate d).sumCongr (permOfPartsList L)),
      fullCycleType_sumCongr, Equiv.Perm.fullCycleType_def, Equiv.Perm.fullCycleType_def,
      TauCeti.parts_partition_finRotate (by omega), parts_partition_permOfPartsList L hrest]
    simp

private theorem even_cycles_finRotate_ge_two {d : ℕ} (hd4 : 4 ≤ d) (heven : Even d) :
    2 ≤ ((MulAction.toPerm (finRotate d) :
      Equiv.Perm (Set.powersetCard (Fin d) 2)).fullCycleType.filter Even).card := by
  rw [fullCycleType_powersetCard_two_finRotate_of_even (by omega) heven, Multiset.filter_cons,
    multiset_filter_replicate, ite_eq_left heven, Multiset.card_add, Multiset.card_replicate]
  rcases Nat.even_or_odd (d / 2) with hhalf | hhalf
  · rw [ite_eq_left hhalf, Multiset.card_singleton]; omega
  · rw [ite_eq_right (Nat.not_even_iff_odd.mpr hhalf), Multiset.card_zero, zero_add]
    rcases heven with ⟨k, rfl⟩
    rcases hhalf with ⟨q, hq⟩
    omega

private theorem even_cycles_permOfPartsList_ev4 :
    ∀ (L : List ℕ) (_ : ∀ d ∈ L, 4 ≤ d ∧ Even d),
      2 * L.length ≤ ((MulAction.toPerm (permOfPartsList L) :
        Equiv.Perm (Set.powersetCard (Fin L.sum) 2)).fullCycleType.filter Even).card
  | [], _ => by simp
  | d :: L, hL => by
    obtain ⟨hd4, hde⟩ := hL d List.mem_cons_self
    have hrest : ∀ x ∈ L, 4 ≤ x ∧ Even x := fun x hx ↦ hL x (List.mem_cons_of_mem d hx)
    rw [permOfPartsList, ← powersetCardCongr_permCongr_toPerm _ 2 _,
      Equiv.Perm.fullCycleType_permCongr, fullCycleType_powersetCard_two_sumCongr,
      Multiset.filter_add, Multiset.filter_add, Multiset.card_add, Multiset.card_add,
      List.length_cons]
    have h1 := even_cycles_finRotate_ge_two hd4 hde
    have h2 := even_cycles_permOfPartsList_ev4 L hrest
    omega

private theorem sum_replicate_two (m : ℕ) : (Multiset.replicate m 2).sum = 2 * m := by
  rw [Multiset.sum_replicate, smul_eq_mul, mul_comm]

/-- Proposition `uni_prop` (`arXiv:2406.16558`, Section 4.3): for every `n ≥ 4` and every odd
permutation `σ ∈ S_n` with `permPartition σ ≠ (n - 2, 2)`, `-1` is an eigenvalue of `σ` on
`S^{(n-2, 2)}`. -/
theorem hasEigenvalue_neg_one_specht_twoRow_two_of_odd_perm {n : ℕ} (hn : 4 ≤ n)
    {σ : Equiv.Perm (Fin n)} (hodd_perm : Equiv.Perm.sign σ = -1)
    (hne : permPartition σ ≠ Nat.Partition.twoRow n 2 hn) :
    Module.End.HasEigenvalue ((TauCeti.spechtModuleℂ (Nat.Partition.twoRow n 2 hn)).ρ σ) (-1) := by
  rw [hasEigenvalue_neg_one_specht_twoRow_two_iff hn σ,
    rootMultiplicity_neg_one_permutationModuleFDRep_twoRow_two hn σ]
  have hodd_E : Odd (evenPartCount σ.partition) :=
    (sign_perm_eq_neg_one_iff_odd_evenPartCount σ).mp hodd_perm
  let ev4M : Multiset ℕ := σ.partition.parts.filter fun d ↦ Even d ∧ 4 ≤ d
  let ev2M : Multiset ℕ := σ.partition.parts.filter fun d ↦ d = 2
  let oddM : Multiset ℕ := σ.partition.parts.filter Odd
  have hdecomp : σ.partition.parts = ev4M + ev2M + oddM := by
    have h1 := (Multiset.filter_add_not Even σ.partition.parts).symm
    have hnot_ev : σ.partition.parts.filter (fun d ↦ ¬ Even d) = oddM := by
      refine Multiset.filter_congr fun d _ ↦ ?_
      exact Nat.not_even_iff_odd
    have hev_split : σ.partition.parts.filter Even = ev4M + ev2M := by
      have h2 := (Multiset.filter_add_not (fun d ↦ 4 ≤ d) (σ.partition.parts.filter Even)).symm
      rw [Multiset.filter_filter, Multiset.filter_filter] at h2
      have hleft : (σ.partition.parts.filter fun a ↦ 4 ≤ a ∧ Even a) = ev4M :=
        Multiset.filter_congr fun d _ ↦ and_comm
      have hright : (σ.partition.parts.filter fun a ↦ ¬ 4 ≤ a ∧ Even a) = ev2M := by
        refine Multiset.filter_congr fun d hd ↦ ?_
        have hpos := σ.partition.parts_pos hd
        constructor
        · rintro ⟨hlt, ⟨k, rfl⟩⟩; omega
        · rintro rfl; exact ⟨by omega, even_two⟩
      rw [hleft, hright] at h2
      exact h2
    rw [hnot_ev, hev_split] at h1
    exact h1
  let k : ℕ := ev4M.card
  let m : ℕ := ev2M.card
  have hev2_eq : ev2M = Multiset.replicate m 2 :=
    Multiset.eq_replicate_card.mpr fun d hd ↦ (Multiset.mem_filter.mp hd).2
  have hE_eq : evenPartCount σ.partition = k + m := by
    rw [evenPartCount_def, hdecomp, Multiset.filter_add, Multiset.filter_add]
    have hf4 : ev4M.filter Even = ev4M :=
      Multiset.filter_eq_self.mpr fun d hd ↦ (Multiset.mem_filter.mp hd).2.1
    have hf2 : ev2M.filter Even = ev2M :=
      Multiset.filter_eq_self.mpr fun d hd ↦ by
        rw [(Multiset.mem_filter.mp hd).2]; exact even_two
    have hfo : oddM.filter Even = 0 :=
      Multiset.filter_eq_nil.mpr fun d hd hev ↦
        (Nat.not_even_iff_odd.mpr (Multiset.mem_filter.mp hd).2) hev
    rw [hf4, hf2, hfo, add_zero, Multiset.card_add]
  by_cases hkm01 : k = 0 ∧ m = 1
  · -- Case (k, m) = (0, 1): one transposition and at least two odd parts
    obtain ⟨hk0, hm1⟩ := hkm01
    have hev4_zero : ev4M = 0 := Multiset.card_eq_zero.mp hk0
    have hev2_two : ev2M = {2} := by rw [hev2_eq, hm1, Multiset.replicate_one]
    have hparts_odd : σ.partition.parts = 2 ::ₘ oddM := by
      rw [hdecomp, hev4_zero, zero_add, hev2_two, Multiset.singleton_add]
    have hsum_odd : oddM.sum = n - 2 := by
      have hs := σ.partition.parts_sum
      rw [hparts_odd, Multiset.sum_cons, Fintype.card_fin] at hs
      omega
    have hcard_odd2 : 2 ≤ oddM.card := by
      by_contra hlt
      rcases (by omega : oddM.card = 0 ∨ oddM.card = 1) with hc0 | hc1
      · have ho0 : oddM = 0 := Multiset.card_eq_zero.mp hc0
        rw [ho0, Multiset.sum_zero] at hsum_odd
        omega
      · obtain ⟨d₁, hd₁⟩ := Multiset.card_eq_one.mp hc1
        rw [hd₁, Multiset.sum_singleton] at hsum_odd
        apply hne
        apply Nat.Partition.ext
        rw [parts_permPartition, hparts_odd, hd₁, hsum_odd, Nat.Partition.twoRow_parts,
          ite_eq_left (by omega : 0 < 2), Multiset.insert_eq_cons]
        exact Multiset.cons_swap 2 (n - 2) 0
    have hLodd_len : 2 ≤ oddM.toList.length := by simpa using hcard_odd2
    rcases hL : oddM.toList with _ | ⟨d₁, _ | ⟨d₂, Lrest⟩⟩
    · rw [hL] at hLodd_len; simp at hLodd_len
    · rw [hL] at hLodd_len; simp at hLodd_len
    · have hLodd_eq : Multiset.ofList (d₁ :: d₂ :: Lrest) = oddM := by
        rw [← hL, Multiset.coe_toList]
      have hd₁_mem : d₁ ∈ oddM := by rw [← hLodd_eq]; simp
      have hd₂_mem : d₂ ∈ oddM := by rw [← hLodd_eq]; simp
      have hd₁_odd : Odd d₁ := (Multiset.mem_filter.mp hd₁_mem).2
      have hd₂_odd : Odd d₂ := (Multiset.mem_filter.mp hd₂_mem).2
      have hLrest_pos : ∀ x ∈ Lrest, 1 ≤ x := by
        intro x hx
        have hxm : x ∈ oddM := by rw [← hLodd_eq]; simp [hx]
        exact Nat.succ_le_of_lt (σ.partition.parts_pos (Multiset.mem_filter.mp hxm).1)
      have hsum_n : 2 + (d₁ + (d₂ + Lrest.sum)) = n := by
        have hs := congrArg Multiset.sum hLodd_eq
        simp only [Multiset.sum_coe, List.sum_cons] at hs
        omega
      let πRest := permOfPartsList Lrest
      let πOdd : Equiv.Perm (Fin d₁ ⊕ Fin (d₂ + Lrest.sum)) :=
        (finRotate d₁).sumCongr
          ((finSumFinEquiv.trans (finCongr rfl)).permCongr ((finRotate d₂).sumCongr πRest))
      let πRight : Equiv.Perm (Fin (d₁ + (d₂ + Lrest.sum))) :=
        finSumFinEquiv.permCongr πOdd
      let π₀ : Equiv.Perm (Fin n) :=
        (finSumFinEquiv.trans (finCongr hsum_n)).permCongr ((finRotate 2).sumCongr πRight)
      have hpart : σ.partition = π₀.partition := by
        apply Nat.Partition.ext
        rw [Equiv.Perm.parts_partition_permCongr,
          ← Equiv.Perm.fullCycleType_def ((finRotate 2).sumCongr πRight),
          fullCycleType_sumCongr, Equiv.Perm.fullCycleType_def,
          TauCeti.parts_partition_finRotate (by omega),
          Equiv.Perm.fullCycleType_permCongr, fullCycleType_sumCongr,
          Equiv.Perm.fullCycleType_def, TauCeti.parts_partition_finRotate hd₁_odd.pos.ne',
          Equiv.Perm.fullCycleType_permCongr, fullCycleType_sumCongr,
          Equiv.Perm.fullCycleType_def, TauCeti.parts_partition_finRotate hd₂_odd.pos.ne',
          Equiv.Perm.fullCycleType_def, parts_partition_permOfPartsList Lrest hLrest_pos,
          hparts_odd, ← hLodd_eq]
        simp
      have hconj := Equiv.Perm.partition_eq_of_isConj.mpr hpart
      obtain ⟨c, hc⟩ := isConj_iff.mp hconj
      let φ := MulAction.toPermHom (Equiv.Perm (Fin n)) (Set.powersetCard (Fin n) 2)
      have htoPerm_conj : IsConj
          (MulAction.toPerm π₀ : Equiv.Perm (Set.powersetCard (Fin n) 2))
          (MulAction.toPerm σ : Equiv.Perm (Set.powersetCard (Fin n) 2)) :=
        (isConj_iff.mpr ⟨φ c, by
          change φ c * φ σ * (φ c)⁻¹ = φ π₀
          rw [← map_inv, ← map_mul, ← map_mul, hc]⟩).symm
      rw [← Equiv.Perm.fullCycleType_eq_of_isConj htoPerm_conj,
        ← powersetCardCongr_permCongr_toPerm _ 2 _, Equiv.Perm.fullCycleType_permCongr,
        fullCycleType_powersetCard_two_sumCongr, Multiset.filter_add, Multiset.filter_add,
        Multiset.card_add, Multiset.card_add]
      -- Split `(finRotate 2).prodCongr πRight` into `d₁` and `d₂ + Lrest.sum`
      let eProd1 : Fin (d₁ + (d₂ + Lrest.sum)) × Fin 2 ≃ Fin 2 × Fin (d₁ + (d₂ + Lrest.sum)) :=
        Equiv.prodComm _ _
      have hprod_eq : eProd1.permCongr (πRight.prodCongr (finRotate 2)) =
          (finRotate 2).prodCongr πRight := by
        ext ⟨i, y⟩ <;> simp [eProd1, Equiv.permCongr_apply]
      rw [← hprod_eq, Equiv.Perm.fullCycleType_permCongr]
      -- Decompose `Fin (d₁ + (d₂ + Lrest.sum)) × Fin 2` along `finSumFinEquiv`
      let eSum1 : (Fin d₁ ⊕ Fin (d₂ + Lrest.sum)) × Fin 2 ≃
          Fin (d₁ + (d₂ + Lrest.sum)) × Fin 2 :=
        finSumFinEquiv.prodCongr (Equiv.refl (Fin 2))
      have hsum1_eq : eSum1.permCongr (πOdd.prodCongr (finRotate 2)) =
          πRight.prodCongr (finRotate 2) := by
        ext ⟨y, i⟩ <;> simp [eSum1, πRight, Equiv.permCongr_apply]
      rw [← hsum1_eq, Equiv.Perm.fullCycleType_permCongr]
      have hinv_p1 : ∀ p : (Fin d₁ ⊕ Fin (d₂ + Lrest.sum)) × Fin 2,
          isLeftProp ((πOdd.prodCongr (finRotate 2)) p).1 ↔ isLeftProp p.1 := by
        rintro ⟨x | y, i⟩ <;> simp [πOdd, Equiv.Perm.sumCongr, isLeftProp]
      have hsplit1 := Equiv.Perm.fullCycleType_eq_add_subtypePerm
        (πOdd.prodCongr (finRotate 2)) (fun p ↦ isLeftProp p.1) hinv_p1
      let eL1 : {p : (Fin d₁ ⊕ Fin (d₂ + Lrest.sum)) × Fin 2 // isLeftProp p.1} ≃ Fin d₁ × Fin 2 :=
        { toFun := fun ⟨⟨x, i⟩, hx⟩ ↦
            match x with | Sum.inl u => (u, i) | Sum.inr _ => by simp [isLeftProp] at hx
          invFun := fun ⟨u, i⟩ ↦ ⟨(Sum.inl u, i), rfl⟩
          left_inv := fun ⟨⟨x, i⟩, hx⟩ ↦ by
            cases x with | inl _ => rfl | inr _ => simp [isLeftProp] at hx
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      have hL1 : eL1.permCongr (Equiv.Perm.subtypePerm (πOdd.prodCongr (finRotate 2)) hinv_p1) =
          (finRotate d₁).prodCongr (finRotate 2) := by
        refine Equiv.Perm.ext fun ⟨u, i⟩ ↦ ?_
        simp [eL1, πOdd, Equiv.permCongr_apply, Equiv.Perm.subtypePerm_apply,
          Equiv.Perm.sumCongr]
      let πSub2 : Equiv.Perm (Fin d₂ ⊕ Fin Lrest.sum) := (finRotate d₂).sumCongr πRest
      let eR1 : {p : (Fin d₁ ⊕ Fin (d₂ + Lrest.sum)) × Fin 2 // ¬ isLeftProp p.1} ≃
          (Fin d₂ ⊕ Fin Lrest.sum) × Fin 2 :=
        { toFun := fun ⟨⟨x, i⟩, hx⟩ ↦
            match x with
            | Sum.inr v => (finSumFinEquiv.symm v, i)
            | Sum.inl _ => by simp [isLeftProp] at hx
          invFun := fun ⟨w, i⟩ ↦ ⟨(Sum.inr (finSumFinEquiv w), i), by simp [isLeftProp]⟩
          left_inv := fun ⟨⟨x, i⟩, hx⟩ ↦ by
            cases x with
            | inr v => simp
            | inl _ => simp [isLeftProp] at hx
          right_inv := fun ⟨w, i⟩ ↦ by simp }
      have hR1 : eR1.permCongr (Equiv.Perm.subtypePerm (πOdd.prodCongr (finRotate 2))
          fun p ↦ not_congr (hinv_p1 p)) = πSub2.prodCongr (finRotate 2) := by
        refine Equiv.Perm.ext fun ⟨w, i⟩ ↦ ?_
        simp [eR1, πOdd, πSub2, Equiv.permCongr_apply, Equiv.Perm.subtypePerm_apply,
          Equiv.Perm.sumCongr]
      have hinv_p2 : ∀ p : (Fin d₂ ⊕ Fin Lrest.sum) × Fin 2,
          isLeftProp ((πSub2.prodCongr (finRotate 2)) p).1 ↔ isLeftProp p.1 := by
        rintro ⟨x | y, i⟩ <;> simp [πSub2, Equiv.Perm.sumCongr, isLeftProp]
      have hsplit2 := Equiv.Perm.fullCycleType_eq_add_subtypePerm
        (πSub2.prodCongr (finRotate 2)) (fun p ↦ isLeftProp p.1) hinv_p2
      let eL2 : {p : (Fin d₂ ⊕ Fin Lrest.sum) × Fin 2 // isLeftProp p.1} ≃ Fin d₂ × Fin 2 :=
        { toFun := fun ⟨⟨x, i⟩, hx⟩ ↦
            match x with | Sum.inl u => (u, i) | Sum.inr _ => by simp [isLeftProp] at hx
          invFun := fun ⟨u, i⟩ ↦ ⟨(Sum.inl u, i), rfl⟩
          left_inv := fun ⟨⟨x, i⟩, hx⟩ ↦ by
            cases x with | inl _ => rfl | inr _ => simp [isLeftProp] at hx
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      have hL2 : eL2.permCongr (Equiv.Perm.subtypePerm (πSub2.prodCongr (finRotate 2)) hinv_p2) =
          (finRotate d₂).prodCongr (finRotate 2) := by
        refine Equiv.Perm.ext fun ⟨u, i⟩ ↦ ?_
        simp [eL2, πSub2, Equiv.permCongr_apply, Equiv.Perm.subtypePerm_apply,
          Equiv.Perm.sumCongr]
      rw [hsplit1, ← Equiv.Perm.fullCycleType_permCongr eL1, hL1,
        fullCycleType_finRotate_prodCongr_finTwo hd₁_odd,
        ← Equiv.Perm.fullCycleType_permCongr eR1, hR1, hsplit2,
        ← Equiv.Perm.fullCycleType_permCongr eL2, hL2,
        fullCycleType_finRotate_prodCongr_finTwo hd₂_odd]
      simp only [Multiset.filter_add, Multiset.card_add, Multiset.filter_singleton,
        ite_eq_left (even_two_mul d₁), ite_eq_left (even_two_mul d₂), Multiset.card_singleton]
      rw [hE_eq, hk0, hm1]
      omega
  · -- General case `(k, m) ≠ (0, 1)`: `2 * k + (m ^ 2 - m) > k + m`
    have hgt : k + m < 2 * k + (m ^ 2 - m) := by
      rw [hE_eq] at hodd_E
      rcases m with _ | _ | _ | m'
      · have := Nat.succ_le_of_lt hodd_E.pos; omega
      · rcases hodd_E with ⟨q, hq⟩
        have hk_ne0 : k ≠ 0 := fun hk0 ↦ hkm01 ⟨hk0, rfl⟩
        omega
      · rcases hodd_E with ⟨q, hq⟩; omega
      · change k + (m' + 3) < 2 * k + ((m' + 3) ^ 2 - (m' + 3))
        have hle : m' + 3 ≤ (m' + 3) ^ 2 := Nat.le_self_pow (by omega) _
        have hsq : (m' + 3) + 1 ≤ (m' + 3) ^ 2 - (m' + 3) := by zify [hle]; nlinarith
        omega
    let Lev4 : List ℕ := ev4M.toList
    let Lodd : List ℕ := oddM.toList
    have hLev4_coe : Multiset.ofList Lev4 = ev4M := Multiset.coe_toList ev4M
    have hLodd_coe : Multiset.ofList Lodd = oddM := Multiset.coe_toList oddM
    have hLev4_prop : ∀ d ∈ Lev4, 4 ≤ d ∧ Even d := by
      intro d hd
      have hdm : d ∈ ev4M := by rw [← hLev4_coe]; exact Multiset.mem_coe.mpr hd
      exact (Multiset.mem_filter.mp hdm).2.symm
    have hLev4_pos : ∀ d ∈ Lev4, 1 ≤ d := fun d hd ↦ by have := (hLev4_prop d hd).1; omega
    have hLodd_pos : ∀ d ∈ Lodd, 1 ≤ d := by
      intro d hd
      have hdm : d ∈ oddM := by rw [← hLodd_coe]; exact Multiset.mem_coe.mpr hd
      exact Nat.succ_le_of_lt (σ.partition.parts_pos (Multiset.mem_filter.mp hdm).1)
    have hsum_n : Lev4.sum + (2 * m + Lodd.sum) = n := by
      have hs := σ.partition.parts_sum
      rw [hdecomp, Multiset.sum_add, Multiset.sum_add, ← hLev4_coe, ← hLodd_coe,
        hev2_eq, sum_replicate_two, Fintype.card_fin] at hs
      simp only [Multiset.sum_coe] at hs
      omega
    let π4 := permOfPartsList Lev4
    let π2 := transpositionsPerm m
    let πo := permOfPartsList Lodd
    let π2o : Equiv.Perm (Fin (2 * m + Lodd.sum)) := finSumFinEquiv.permCongr (π2.sumCongr πo)
    let π₀ : Equiv.Perm (Fin n) :=
      (finSumFinEquiv.trans (finCongr hsum_n)).permCongr (π4.sumCongr π2o)
    have hpart : σ.partition = π₀.partition := by
      apply Nat.Partition.ext
      rw [Equiv.Perm.parts_partition_permCongr, ← Equiv.Perm.fullCycleType_def (π4.sumCongr π2o),
        fullCycleType_sumCongr, Equiv.Perm.fullCycleType_def,
        parts_partition_permOfPartsList Lev4 hLev4_pos,
        Equiv.Perm.fullCycleType_permCongr, fullCycleType_sumCongr,
        Equiv.Perm.fullCycleType_def, parts_partition_transpositionsPerm m,
        Equiv.Perm.fullCycleType_def, parts_partition_permOfPartsList Lodd hLodd_pos,
        hLev4_coe, hLodd_coe, ← hev2_eq, hdecomp, add_assoc]
    have hconj := Equiv.Perm.partition_eq_of_isConj.mpr hpart
    obtain ⟨c, hc⟩ := isConj_iff.mp hconj
    let φ := MulAction.toPermHom (Equiv.Perm (Fin n)) (Set.powersetCard (Fin n) 2)
    have htoPerm_conj : IsConj
        (MulAction.toPerm π₀ : Equiv.Perm (Set.powersetCard (Fin n) 2))
        (MulAction.toPerm σ : Equiv.Perm (Set.powersetCard (Fin n) 2)) :=
      (isConj_iff.mpr ⟨φ c, by
        change φ c * φ σ * (φ c)⁻¹ = φ π₀
        rw [← map_inv, ← map_mul, ← map_mul, hc]⟩).symm
    rw [← Equiv.Perm.fullCycleType_eq_of_isConj htoPerm_conj,
      ← powersetCardCongr_permCongr_toPerm _ 2 _, Equiv.Perm.fullCycleType_permCongr,
      fullCycleType_powersetCard_two_sumCongr,
      ← powersetCardCongr_permCongr_toPerm finSumFinEquiv 2 (π2.sumCongr πo),
      Equiv.Perm.fullCycleType_permCongr,
      fullCycleType_powersetCard_two_sumCongr]
    simp only [Multiset.filter_add, Multiset.card_add]
    have hb4 : 2 * k ≤ ((MulAction.toPerm π4 :
        Equiv.Perm (Set.powersetCard (Fin Lev4.sum) 2)).fullCycleType.filter Even).card := by
      have hlen : Lev4.length = k := by simp [Lev4, k]
      rw [← hlen]
      exact even_cycles_permOfPartsList_ev4 Lev4 hLev4_prop
    have hb2 : ((MulAction.toPerm π2 :
        Equiv.Perm (Set.powersetCard (Fin (2 * m)) 2)).fullCycleType.filter Even).card =
        m ^ 2 - m := by
      rw [fullCycleType_powersetCard_two_transpositionsPerm m, Multiset.filter_add,
        multiset_filter_replicate, multiset_filter_replicate,
        ite_eq_right Nat.not_even_one, ite_eq_left even_two, zero_add, Multiset.card_replicate]
    rw [hb2, hE_eq]
    omega

/-- Theorem `(2^2, 1^{n-4})` (`arXiv:2406.16558`, Theorem 1.4 and Section 4.3): for every `n ≥ 5`,
the Specht module `S^{(2^2, 1^{n-4})}` is unisingular if and only if `n` is even. -/
theorem isUnisingular_spechtModuleℂ_twoTwoOnes_iff {n : ℕ} (hn : 5 ≤ n) :
    IsUnisingular
      (TauCeti.spechtModuleℂ (Nat.Partition.twoRow n 2 (by omega)).conjugate) ↔ Even n := by
  constructor
  · intro huni
    by_contra hnot_ev
    exact not_isUnisingular_spechtModuleℂ_twoTwoOnes_of_odd hn
      (Nat.not_even_iff_odd.mp hnot_ev) huni
  · intro heven
    rw [isUnisingular_iff_hasEigenvalue]
    intro σ
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hpos | hneg
    · exact hasEigenvalue_one_twoTwoOnes_of_even hn hpos
    · rw [hasEigenvalue_one_iff_neg_one_conjugate_of_odd _ hneg, Nat.Partition.conjugate_conjugate]
      refine hasEigenvalue_neg_one_specht_twoRow_two_of_odd_perm (by omega) hneg ?_
      intro hpart
      have hev_twoRow : Even (evenPartCount (Nat.Partition.twoRow n 2 (by omega))) := by
        rw [evenPartCount_def, Nat.Partition.twoRow_parts, ite_eq_left (by omega : 0 < 2)]
        have hev_nm2 : Even (n - 2) := by
          rcases heven with ⟨q, rfl⟩
          exact ⟨q - 1, by omega⟩
        rw [Multiset.insert_eq_cons, Multiset.filter_cons, ite_eq_left hev_nm2,
          Multiset.filter_singleton, ite_eq_left even_two, Multiset.singleton_add,
          Multiset.card_cons, Multiset.card_singleton]
        exact even_two
      have hodd_E : Odd (evenPartCount (permPartition σ)) := by
        rw [evenPartCount_def, parts_permPartition, ← evenPartCount_def]
        exact (sign_perm_eq_neg_one_iff_odd_evenPartCount σ).mp hneg
      rw [hpart] at hodd_E
      exact (Nat.not_even_iff_odd.mpr hodd_E) hev_twoRow

end MainTwoTwoTheorem

end Papers.arxiv_2406_16558
