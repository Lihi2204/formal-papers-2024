module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Dolinka, D. G. FitzGerald, James D.
   Mitchell, "Semirigidity and the enumeration of nilpotent semigroups of index three",
   arXiv:2411.00466v2, https://arxiv.org/abs/2411.00466, DOI:
   https://doi.org/10.1007/s00233-025-10608-0. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_00466.CommutativityTwist
public import PaperLib.Combinatorics.Enumerative.FriezePartition.Stabilized

import Mathlib.GroupTheory.Perm.Fin

/-!
# Permutation Actions, Automorphisms, and Semirigidity for 3-Nilpotent Semigroups

Formalization of Section 4 (`Semirigid_rev1.tex`, lines 382–462) from Igor Dolinka,
D. G. FitzGerald, and James D. Mitchell, *Semirigidity and the enumeration of nilpotent
semigroups of index three* (`arXiv:2411.00466v2`).

## Main declarations

- **Cartesian and partition actions**: `cAction`, `cAction_apply`, `smul_cAction_card_parts`,
  `cAction_smul_eq_self_iff`, `smul_cAction_twistPartition`, `presentationSemigroupCongr`,
  `pOrbitSetoid`.
- **Orbit lemma & automorphism corollaries (`\label{orb}`, `\label{auts}`)**:
  `presentationSemigroup_mulEquiv_iff_sameOrbit`, `pStabilizer`,
  `mulAut_presentationSemigroup_mulEquiv`, `mulAut_presentationSemigroup_equiv`,
  `mulAut_presentationSemigroup_iff`, `isSelfDual_presentationSemigroup_iff`,
  `isSelfDual_presentationSemigroup_smul`, `isoClassRank`, `fixedRankIsoClassEquiv_pOrbits`,
  `isoClass_equiv_pOrbits`, `ThreeNilpSemigroup.tBar_eq_sum`.
- **Rigidity & semirigidity (`\label{subacts}`)**: `IsActSemirigid`, `IsRigidPart`,
  `IsSemirigidPart`, `IsRigidPart.isSemirigidPart`, `isRigid_presentationSemigroup_iff`,
  `isSemirigid_presentationSemigroup_iff`, `IsRigidOrbit`, `IsSemirigidOrbit`,
  `ThreeNilpSemigroup.r_eq_sum`, `ThreeNilpSemigroup.s_eq_sum`,
  `ThreeNilpSemigroup.rBar_eq_sum`, `ThreeNilpSemigroup.sBar_eq_sum`,
  `isRigidPart_smul`, `isSemirigidPart_smul`, `isActSemirigid_of_isSemirigidPart`,
  `discretePartition`, `exists_actSemirigid_not_isSemirigidPart`.
- **Example 1 continued (`\label{ex1-cont}`)**: `ex1_orderFour_semirigidity`.
-/

public section

namespace Papers.arxiv_2411_00466

open scoped Finset Nat
open Semigroup

/-! ### 1. Symmetric Group Actions on Pairs and Partial Partitions -/

section Actions

/-- The cartesian (c-)action of `Equiv.Perm X` on `X × X`, given by `(x, y) ↦ (π x, π y)`. -/
@[expose] def cAction (X : Type*) : Equiv.Perm X →* Equiv.Perm (X × X) where
  toFun π := Equiv.prodCongr π π
  map_one' := by ext ⟨x, y⟩ <;> rfl
  map_mul' _ _ := by ext ⟨x, y⟩ <;> rfl

/-- Definitional unfolding of `cAction`. -/
theorem cAction_def (X : Type*) (π : Equiv.Perm X) :
    cAction X π = Equiv.prodCongr π π := rfl

@[simp, grind =]
theorem cAction_apply (X : Type*) (π : Equiv.Perm X) (p : X × X) :
    cAction X π p = (π p.1, π p.2) := rfl

@[simp]
theorem cAction_symm_apply (X : Type*) (π : Equiv.Perm X) (p : X × X) :
    (cAction X π).symm p = (π⁻¹ p.1, π⁻¹ p.2) := rfl

/-- The p-action `cAction X π • P` preserves the block count `#P.parts`. -/
theorem smul_cAction_card_parts {X : Type*} [Fintype X] [DecidableEq X] (π : Equiv.Perm X)
    (P : PartialFinpartition (Finset.univ : Finset (X × X))) :
    #(cAction X π • P).parts = #P.parts :=
  PartialFinpartition.card_smul_parts (cAction X π) P

/-- A permutation `π` fixes `P` under the p-action iff every block of `P` maps to a block of
`P`. -/
theorem cAction_smul_eq_self_iff {X : Type*} [Fintype X] [DecidableEq X] (π : Equiv.Perm X)
    (P : PartialFinpartition (Finset.univ : Finset (X × X))) :
    cAction X π • P = P ↔ ∀ B ∈ P.parts, B.image (cAction X π) ∈ P.parts := by
  refine ⟨fun h B hB ↦ ?_, fun h ↦ PartialFinpartition.parts_injective ?_⟩
  · rw [← h, PartialFinpartition.smul_parts]; exact Finset.mem_image_of_mem _ hB
  · refine Finset.eq_of_subset_of_card_le (fun C hC ↦ ?_) (smul_cAction_card_parts π P).symm.le
    rw [PartialFinpartition.smul_parts, Finset.mem_image] at hC
    rcases hC with ⟨B, hB, rfl⟩; exact h B hB

/-- The p-action commutes with the twist involution `twistPartition`. -/
theorem smul_cAction_twistPartition {X : Type*} [Fintype X] [DecidableEq X] (π : Equiv.Perm X)
    (P : PartialFinpartition (Finset.univ : Finset (X × X))) :
    cAction X π • twistPartition P = twistPartition (cAction X π • P) := by
  refine PartialFinpartition.ext_parts fun B ↦ ?_
  simp only [PartialFinpartition.smul_parts, twistPartition_parts, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨C, hC, rfl⟩, rfl⟩
    exact ⟨C.image (cAction X π), ⟨C, hC, rfl⟩, by
      rw [Finset.image_image, Finset.image_image]; exact Finset.image_congr fun ⟨_, _⟩ _ ↦ rfl⟩
  · rintro ⟨_, ⟨C, hC, rfl⟩, rfl⟩
    exact ⟨C.image Prod.swap, ⟨C, hC, rfl⟩, by
      rw [Finset.image_image, Finset.image_image]; exact Finset.image_congr fun ⟨_, _⟩ _ ↦ rfl⟩

/-- The orbit equivalence relation of the p-action on rank-`k` partial partitions of `X × X`. -/
@[expose] def pOrbitSetoid (X : Type*) [Fintype X] [DecidableEq X] (k : ℕ) :
    Setoid {P : PartialFinpartition (Finset.univ : Finset (X × X)) // #P.parts = k} where
  r P₁ P₂ := ∃ π : Equiv.Perm X, cAction X π • P₁.1 = P₂.1
  iseqv :=
    { refl := fun P ↦ ⟨1, by rw [map_one, one_smul]⟩
      symm := fun ⟨π, h⟩ ↦ ⟨π⁻¹, by
        rw [← h, ← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]⟩
      trans := fun ⟨π₁, h₁⟩ ⟨π₂, h₂⟩ ↦ ⟨π₂ * π₁, by rw [map_mul, mul_smul, h₁, h₂]⟩ }

/-- Unfolding identity for `pOrbitSetoid`. -/
theorem pOrbitSetoid_rel_iff {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ}
    {P₁ P₂ : {P : PartialFinpartition (Finset.univ : Finset (X × X)) // #P.parts = k}} :
    (pOrbitSetoid X k).r P₁ P₂ ↔ ∃ π : Equiv.Perm X, cAction X π • P₁.1 = P₂.1 :=
  Iff.rfl

/-- Quotient equality in `pOrbitSetoid` reduces to lying in the same p-orbit. -/
theorem quotient_pOrbitSetoid_mk_eq_iff {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ}
    {P₁ P₂ : {P : PartialFinpartition (Finset.univ : Finset (X × X)) // #P.parts = k}} :
    Quotient.mk (pOrbitSetoid X k) P₁ = Quotient.mk (pOrbitSetoid X k) P₂ ↔
      ∃ π : Equiv.Perm X, cAction X π • P₁.1 = P₂.1 :=
  Quotient.eq

private def mkPresentationMulEquiv {X Y : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] {P : PartialFinpartition (Finset.univ : Finset (X × X))}
    {P' : PartialFinpartition (Finset.univ : Finset (Y × Y))} (e : X ≃ Y)
    (eK : P.parts ≃ P'.parts) (heK : ∀ (B : P.parts) (x y : X), (x, y) ∈ B.1 ↔
      (e x, e y) ∈ (eK B).1) : presentationSemigroup P ≃* presentationSemigroup P' where
  toFun u := match u.val with
    | none => 0
    | some (Sum.inl x) => ThreeNilpExt.gen (e x)
    | some (Sum.inr B) => ThreeNilpExt.prod (eK B)
  invFun v := match v.val with
    | none => 0
    | some (Sum.inl y) => ThreeNilpExt.gen (e.symm y)
    | some (Sum.inr B) => ThreeNilpExt.prod (eK.symm B)
  left_inv u := by
    induction u using ThreeNilpExt.cases <;> simp [ThreeNilpExt.val_gen, ThreeNilpExt.val_prod]
  right_inv v := by
    induction v using ThreeNilpExt.cases <;> simp [ThreeNilpExt.val_gen, ThreeNilpExt.val_prod]
  map_mul' u v := by
    induction u using ThreeNilpExt.cases with
    | h0 => simp [ThreeNilpExt.val_zero_eq]
    | hgen x =>
      induction v using ThreeNilpExt.cases with
      | h0 => simp [ThreeNilpExt.val_zero_eq, ThreeNilpExt.val_gen]
      | hgen y =>
        dsimp only [ThreeNilpExt.val_gen]; rw [ThreeNilpExt.gen_mul_gen, ThreeNilpExt.gen_mul_gen]
        cases hm : presentationMap P (x, y) with
        | none =>
          have hm' : presentationMap P' (e x, e y) = none := by
            rw [presentationMap_eq_none_iff] at hm ⊢; intro B' hB' hxy
            exact hm _ (eK.symm ⟨B', hB'⟩).2 ((heK _ x y).2 (by simpa using hxy))
          rw [hm']; rfl
        | some B =>
          rw [presentationMap_eq_some_iff.2 ((heK B x y).1 (presentationMap_eq_some_iff.1 hm))]; rfl
      | hprod _ => simp [ThreeNilpExt.val_gen, ThreeNilpExt.val_prod, ThreeNilpExt.val_zero_eq]
    | hprod _ => simp [ThreeNilpExt.val_prod, ThreeNilpExt.val_zero_eq]

private def permPartsEquiv {X : Type*} [Fintype X] [DecidableEq X]
    {P Q : PartialFinpartition (Finset.univ : Finset (X × X))} (π : Equiv.Perm X)
    (h : cAction X π • P = Q) : P.parts ≃ Q.parts where
  toFun B := ⟨B.1.image (cAction X π), by
    have hmem : B.1.image (cAction X π) ∈ (cAction X π • P).parts := by
      rw [PartialFinpartition.smul_parts]; exact Finset.mem_image_of_mem _ B.2
    rwa [h] at hmem⟩
  invFun B := ⟨B.1.image (cAction X π⁻¹), by
    simpa [map_inv] using (PartialFinpartition.mem_smul_parts_iff (cAction X π) P B.1).1
      (h.symm ▸ B.2)⟩
  left_inv B := Subtype.ext <| by
    dsimp only; rw [Finset.image_image]
    exact (Finset.image_congr fun ⟨_, _⟩ _ ↦ by simp).trans Finset.image_id
  right_inv B := Subtype.ext <| by
    dsimp only; rw [Finset.image_image]
    exact (Finset.image_congr fun ⟨_, _⟩ _ ↦ by simp).trans Finset.image_id

private lemma permPartsEquiv_iff {X : Type*} [Fintype X] [DecidableEq X]
    {P Q : PartialFinpartition (Finset.univ : Finset (X × X))} (π : Equiv.Perm X)
    (h : cAction X π • P = Q) (B : P.parts) (x y : X) :
    (x, y) ∈ B.1 ↔ (π x, π y) ∈ (permPartsEquiv π h B).1 := by
  change (x, y) ∈ B.1 ↔ (π x, π y) ∈ B.1.image (cAction X π)
  exact ⟨fun hx ↦ Finset.mem_image.2 ⟨(x, y), hx, rfl⟩, fun hx ↦ by
    rcases Finset.mem_image.1 hx with ⟨⟨a, b⟩, hab, heq⟩
    rwa [← π.injective (congrArg Prod.fst heq), ← π.injective (congrArg Prod.snd heq)]⟩

/-- Canonical multiplicative isomorphism between `presentationSemigroup P` and
`presentationSemigroup (cAction X π • P)` induced by `π : Equiv.Perm X`. -/
def presentationSemigroupCongr {X : Type*} [Fintype X] [DecidableEq X]
    (π : Equiv.Perm X) (P : PartialFinpartition (Finset.univ : Finset (X × X))) :
    presentationSemigroup P ≃* presentationSemigroup (cAction X π • P) :=
  mkPresentationMulEquiv π (permPartsEquiv π rfl) (permPartsEquiv_iff π rfl)

@[simp]
theorem presentationSemigroupCongr_zero {X : Type*} [Fintype X] [DecidableEq X]
    (π : Equiv.Perm X) (P : PartialFinpartition (Finset.univ : Finset (X × X))) :
    presentationSemigroupCongr π P 0 = 0 := by
  unfold presentationSemigroupCongr; rfl

@[simp]
theorem presentationSemigroupCongr_gen {X : Type*} [Fintype X] [DecidableEq X]
    (π : Equiv.Perm X) (P : PartialFinpartition (Finset.univ : Finset (X × X))) (x : X) :
    presentationSemigroupCongr π P (ThreeNilpExt.gen x) = ThreeNilpExt.gen (π x) := by
  unfold presentationSemigroupCongr; rfl

@[simp]
theorem presentationSemigroupCongr_prod {X : Type*} [Fintype X] [DecidableEq X]
    (π : Equiv.Perm X) (P : PartialFinpartition (Finset.univ : Finset (X × X))) (B : P.parts) :
    presentationSemigroupCongr π P (ThreeNilpExt.prod B) =
      ThreeNilpExt.prod ⟨B.1.image (cAction X π), by
        rw [PartialFinpartition.smul_parts]; exact Finset.mem_image_of_mem _ B.2⟩ := by
  unfold presentationSemigroupCongr; rfl

@[simp]
theorem presentationSemigroupCongr_symm_gen {X : Type*} [Fintype X] [DecidableEq X]
    (π : Equiv.Perm X) (P : PartialFinpartition (Finset.univ : Finset (X × X))) (y : X) :
    (presentationSemigroupCongr π P).symm (ThreeNilpExt.gen y) = ThreeNilpExt.gen (π⁻¹ y) := by
  unfold presentationSemigroupCongr; rfl

private def mapPartition {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (e : X ≃ Y) (P : PartialFinpartition (Finset.univ : Finset (X × X))) :
    PartialFinpartition (Finset.univ : Finset (Y × Y)) where
  parts := P.parts.image (Finset.image (Equiv.prodCongr e e))
  supIndep := Finset.supIndep_iff_pairwiseDisjoint.2 fun B₁ hB₁ B₂ hB₂ hne ↦ by
    obtain ⟨A₁, hA₁, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hB₁)
    obtain ⟨A₂, hA₂, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hB₂)
    refine Finset.disjoint_left.2 fun p hp₁ hp₂ ↦ hne ?_
    obtain ⟨q₁, hq₁, rfl⟩ := Finset.mem_image.1 hp₁
    obtain ⟨q₂, hq₂, hqeq⟩ := Finset.mem_image.1 hp₂
    rw [P.eq_of_mem_parts hA₁ hA₂ hq₁ (((Equiv.prodCongr e e).injective hqeq.symm) ▸ hq₂)]
  sup_le := Finset.subset_univ _
  bot_notMem := by
    rw [Finset.bot_eq_empty, Finset.mem_image]; rintro ⟨B, hB, hBe⟩
    obtain ⟨p, hp⟩ := P.nonempty_of_mem_parts hB
    exact Finset.notMem_empty (Equiv.prodCongr e e p)
      (hBe ▸ Finset.mem_image_of_mem (Equiv.prodCongr e e) hp)

private lemma mem_mapPartition_parts {X Y : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (e : X ≃ Y)
    {P : PartialFinpartition (Finset.univ : Finset (X × X))} {B : Finset (Y × Y)} :
    B ∈ (mapPartition e P).parts ↔ B.image (Equiv.prodCongr e.symm e.symm) ∈ P.parts := by
  have hinv : ∀ A : Finset (X × X),
      (A.image (Equiv.prodCongr e e)).image (Equiv.prodCongr e.symm e.symm) = A := fun A ↦ by
    ext ⟨x, y⟩; simp
  have hfwd : ∀ A : Finset (Y × Y),
      (A.image (Equiv.prodCongr e.symm e.symm)).image (Equiv.prodCongr e e) = A := fun A ↦ by
    ext ⟨x, y⟩; simp
  change B ∈ P.parts.image (Finset.image (Equiv.prodCongr e e)) ↔ _; rw [Finset.mem_image]
  exact ⟨fun ⟨A, hA, h⟩ ↦ h ▸ (hinv A).symm ▸ hA, fun hB ↦ ⟨_, hB, hfwd B⟩⟩

private lemma card_parts_mapPartition {X Y : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (e : X ≃ Y)
    (P : PartialFinpartition (Finset.univ : Finset (X × X))) :
    #(mapPartition e P).parts = #P.parts :=
  Finset.card_image_of_injective P.parts (Finset.image_injective (Equiv.prodCongr e e).injective)

private lemma mapPartition_trans {X Y Z : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z] (e₁ : X ≃ Y) (e₂ : Y ≃ Z)
    (P : PartialFinpartition (Finset.univ : Finset (X × X))) :
    mapPartition (e₁.trans e₂) P = mapPartition e₂ (mapPartition e₁ P) := by
  refine PartialFinpartition.ext_parts fun B ↦ ?_
  simp only [mapPartition, Finset.mem_image]; constructor
  · rintro ⟨A, hA, rfl⟩
    exact ⟨_, ⟨A, hA, rfl⟩, by rw [Finset.image_image]; exact Finset.image_congr fun ⟨_, _⟩ _ ↦ rfl⟩
  · rintro ⟨_, ⟨A, hA, rfl⟩, rfl⟩
    exact ⟨A, hA, by rw [Finset.image_image]; exact Finset.image_congr fun ⟨_, _⟩ _ ↦ rfl⟩

private def presentationSemigroupMapEquiv {X Y : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (e : X ≃ Y)
    (P : PartialFinpartition (Finset.univ : Finset (X × X))) :
    presentationSemigroup P ≃* presentationSemigroup (mapPartition e P) :=
  mkPresentationMulEquiv e
    { toFun := fun B ↦ ⟨B.1.image (Equiv.prodCongr e e), Finset.mem_image_of_mem _ B.2⟩
      invFun := fun B ↦ ⟨B.1.image (Equiv.prodCongr e.symm e.symm),
        (mem_mapPartition_parts e).1 B.2⟩
      left_inv := fun B ↦ Subtype.ext (by ext ⟨x, y⟩; simp)
      right_inv := fun B ↦ Subtype.ext (by ext ⟨x, y⟩; simp) }
    fun B x y ↦ by
      change (x, y) ∈ B.1 ↔ (e x, e y) ∈ B.1.image (Equiv.prodCongr e e)
      exact ⟨fun h ↦ Finset.mem_image.2 ⟨(x, y), h, rfl⟩, fun h ↦ by
        rcases Finset.mem_image.1 h with ⟨⟨a, b⟩, hab, heq⟩
        rwa [← e.injective (congrArg Prod.fst heq), ← e.injective (congrArg Prod.snd heq)]⟩

end Actions

/-! ### 2. Orbit Lemma (`\label{orb}`) and Automorphism Corollaries (`\label{auts}`) -/

section OrbitAndAuts

private lemma mulEquiv_mem_setMulPow_two {S T : Type*} [Semigroup S] [Semigroup T]
    (e : S ≃* T) {a : S} :
    a ∈ setMulPow (Set.univ : Set S) 2 ↔ e a ∈ setMulPow (Set.univ : Set T) 2 := by
  rw [mem_setMulPow_two_iff, mem_setMulPow_two_iff]
  exact ⟨fun ⟨u, v, huv⟩ ↦ ⟨e u, e v, by rw [← map_mul, huv]⟩,
    fun ⟨u, v, huv⟩ ↦ ⟨e.symm u, e.symm v, e.injective (by simp [huv])⟩⟩

private lemma presentationSemigroup_mulEquiv_map_zero {X Y : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] {P : PartialFinpartition (Finset.univ : Finset (X × X))}
    {P' : PartialFinpartition (Finset.univ : Finset (Y × Y))}
    (φ : presentationSemigroup P ≃* presentationSemigroup P') : φ 0 = 0 := by
  by_cases hP : P.parts.Nonempty
  · have h3P := (isThreeNilpotent_presentationSemigroup_iff P).2 hP
    have h3P' := IsThreeNilpotent.of_mulEquiv φ h3P
    have hz := mulEquiv_map_zero_of_isThreeNilpotent h3P h3P' φ
    rwa [threeNilpExt_zero_eq_zero_of_isThreeNilpotent h3P,
      threeNilpExt_zero_eq_zero_of_isThreeNilpotent h3P'] at hz
  · have hP'empty : P'.parts = ∅ := by
      by_contra hne
      exact hP ((isThreeNilpotent_presentationSemigroup_iff P).1
        (IsThreeNilpotent.of_mulEquiv φ.symm ((isThreeNilpotent_presentationSemigroup_iff P').2
          (Finset.nonempty_iff_ne_empty.2 hne))))
    have hnull : ∀ u v : presentationSemigroup P', u * v = 0 := fun u v ↦ by
      induction u using ThreeNilpExt.cases with
      | h0 => simp
      | hgen x =>
        induction v using ThreeNilpExt.cases with
        | h0 => simp
        | hgen y =>
          exact gen_mul_gen_presentationSemigroup_of_notMem fun B hB ↦ by
            rw [hP'empty] at hB; exact False.elim (Finset.notMem_empty B hB)
        | hprod B => exact False.elim (by rw [hP'empty] at B; exact Finset.notMem_empty _ B.2)
      | hprod B => exact False.elim (by rw [hP'empty] at B; exact Finset.notMem_empty _ B.2)
    calc φ 0 = φ (0 * 0) := by rw [zero_mul]
      _ = φ 0 * φ 0 := map_mul φ 0 0
      _ = 0 := hnull _ _

private lemma presentationSemigroup_mulEquiv_exists_gen {X Y : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] {P : PartialFinpartition (Finset.univ : Finset (X × X))}
    {P' : PartialFinpartition (Finset.univ : Finset (Y × Y))}
    (φ : presentationSemigroup P ≃* presentationSemigroup P') (x : X) :
    ∃ y : Y, φ (ThreeNilpExt.gen x) = ThreeNilpExt.gen y := by
  have hx : (ThreeNilpExt.gen x : presentationSemigroup P) ∉
      setMulPow (Set.univ : Set (presentationSemigroup P)) 2 :=
    (threeNilpExt_notMem_setMulPow_two_iff (presentationMap_surjective_some P)).2 ⟨x, rfl⟩
  have hfx : φ (ThreeNilpExt.gen x) ∉
      setMulPow (Set.univ : Set (presentationSemigroup P')) 2 := fun hmem ↦
    hx ((mulEquiv_mem_setMulPow_two φ).2 hmem)
  exact (threeNilpExt_notMem_setMulPow_two_iff (presentationMap_surjective_some P')).1 hfx

private noncomputable def extractGenPerm {X : Type*} [Fintype X] [DecidableEq X]
    {P P' : PartialFinpartition (Finset.univ : Finset (X × X))}
    (φ : presentationSemigroup P ≃* presentationSemigroup P') : Equiv.Perm X :=
  let f : X → X := fun x ↦ (presentationSemigroup_mulEquiv_exists_gen φ x).choose
  let g : X → X := fun y ↦ (presentationSemigroup_mulEquiv_exists_gen φ.symm y).choose
  have hf : ∀ x, φ (ThreeNilpExt.gen x) = ThreeNilpExt.gen (f x) :=
    fun x ↦ (presentationSemigroup_mulEquiv_exists_gen φ x).choose_spec
  have hg : ∀ y, φ.symm (ThreeNilpExt.gen y) = ThreeNilpExt.gen (g y) :=
    fun y ↦ (presentationSemigroup_mulEquiv_exists_gen φ.symm y).choose_spec
  { toFun := f, invFun := g
    left_inv := fun x ↦ ThreeNilpExt.gen_inj.1 (by rw [← hg (f x), ← hf x, φ.symm_apply_apply])
    right_inv := fun y ↦ ThreeNilpExt.gen_inj.1 (by rw [← hf (g y), ← hg y, φ.apply_symm_apply]) }

private lemma extractGenPerm_gen {X : Type*} [Fintype X] [DecidableEq X]
    {P P' : PartialFinpartition (Finset.univ : Finset (X × X))}
    (φ : presentationSemigroup P ≃* presentationSemigroup P') (x : X) :
    φ (ThreeNilpExt.gen x) = ThreeNilpExt.gen (extractGenPerm φ x) :=
  (presentationSemigroup_mulEquiv_exists_gen φ x).choose_spec

private lemma gen_mul_gen_eq_prod_iff {X : Type*} [Fintype X] [DecidableEq X]
    {P : PartialFinpartition (Finset.univ : Finset (X × X))} {B : P.parts} {x y : X} :
    (ThreeNilpExt.gen x : presentationSemigroup P) * ThreeNilpExt.gen y = ThreeNilpExt.prod B ↔
      (x, y) ∈ B.1 := by
  constructor
  · intro h; rw [ThreeNilpExt.gen_mul_gen] at h
    cases hm : presentationMap P (x, y) with
    | none => rw [hm] at h; exact absurd h (ThreeNilpExt.zero_ne_prod _)
    | some B' =>
      rw [hm, Option.elim_some, ThreeNilpExt.prod_inj] at h
      exact h ▸ presentationMap_eq_some_iff.1 hm
  · exact gen_mul_gen_presentationSemigroup_of_mem B.2

private lemma extractGenPerm_block_mem {X : Type*} [Fintype X] [DecidableEq X]
    {P P' : PartialFinpartition (Finset.univ : Finset (X × X))}
    (φ : presentationSemigroup P ≃* presentationSemigroup P') (B : P.parts) :
    ∃ B' : P'.parts, B.1.image (cAction X (extractGenPerm φ)) = B'.1 ∧
      φ (ThreeNilpExt.prod B) = ThreeNilpExt.prod B' := by
  let π : Equiv.Perm X := extractGenPerm φ
  obtain ⟨⟨x, y⟩, hxy⟩ := P.nonempty_of_mem_parts B.2
  have hmul : (ThreeNilpExt.gen (π x) : presentationSemigroup P') * ThreeNilpExt.gen (π y) =
      φ (ThreeNilpExt.prod B) := by
    rw [← extractGenPerm_gen φ x, ← extractGenPerm_gen φ y, ← map_mul,
      gen_mul_gen_presentationSemigroup_of_mem B.2 hxy]
  have hne : (ThreeNilpExt.gen (π x) : presentationSemigroup P') * ThreeNilpExt.gen (π y) ≠ 0 := by
    rw [hmul, ← presentationSemigroup_mulEquiv_map_zero φ]
    exact φ.injective.ne (ThreeNilpExt.prod_ne_zero B)
  obtain ⟨B', hB'm⟩ := Option.ne_none_iff_exists'.1 fun hnone ↦
    hne (ThreeNilpExt.gen_mul_gen_of_eq_none hnone)
  have hprod : φ (ThreeNilpExt.prod B) = ThreeNilpExt.prod B' :=
    hmul.symm.trans (ThreeNilpExt.gen_mul_gen_of_eq_some hB'm)
  refine ⟨B', ?_, hprod⟩; ext ⟨u', v'⟩
  simp only [Finset.mem_image, Prod.exists, cAction_apply, Prod.mk.injEq]
  have hiff : ∀ u v : X, (u, v) ∈ B.1 ↔ (π u, π v) ∈ B'.1 := fun u v ↦ by
    rw [← gen_mul_gen_eq_prod_iff (P := P) (B := B),
      ← gen_mul_gen_eq_prod_iff (P := P') (B := B'), ← hprod, ← extractGenPerm_gen φ u,
      ← extractGenPerm_gen φ v, ← map_mul]
    exact φ.injective.eq_iff.symm
  exact ⟨fun ⟨a, b, hab, ha, hb⟩ ↦ ha ▸ hb ▸ (hiff a b).1 hab,
    fun huv ↦ ⟨π⁻¹ u', π⁻¹ v', (hiff (π⁻¹ u') (π⁻¹ v')).2 (by simpa [π] using huv),
      by simp [π], by simp [π]⟩⟩

private lemma extractGenPerm_smul_eq {X : Type*} [Fintype X] [DecidableEq X]
    {P P' : PartialFinpartition (Finset.univ : Finset (X × X))}
    (φ : presentationSemigroup P ≃* presentationSemigroup P') :
    cAction X (extractGenPerm φ) • P = P' := by
  refine PartialFinpartition.parts_injective ?_
  have hcard : #P.parts = #P'.parts := by
    have hc := Fintype.card_congr φ.toEquiv
    rw [card_presentationSemigroup, card_presentationSemigroup] at hc; omega
  refine Finset.eq_of_subset_of_card_le (fun C hC ↦ ?_) (by rw [smul_cAction_card_parts, hcard])
  rw [PartialFinpartition.smul_parts, Finset.mem_image] at hC
  rcases hC with ⟨B, hB, rfl⟩
  obtain ⟨B', hB'eq, _⟩ := extractGenPerm_block_mem φ ⟨B, hB⟩
  exact hB'eq ▸ B'.2

/-- **Lemma (`\label{orb}`)**: Two partial-partition presentations $N(\mathbf{P})$ and
$N(\mathbf{P}')$ on the same generator set `X` are multiplicatively isomorphic if and only if
$\mathbf{P}$ and $\mathbf{P}'$ lie in the same orbit of the p-action of `Equiv.Perm X`. -/
theorem presentationSemigroup_mulEquiv_iff_sameOrbit {X : Type*} [Fintype X] [DecidableEq X]
    (P P' : PartialFinpartition (Finset.univ : Finset (X × X))) :
    Nonempty (presentationSemigroup P ≃* presentationSemigroup P') ↔
      ∃ π : Equiv.Perm X, cAction X π • P = P' :=
  ⟨fun ⟨φ⟩ ↦ ⟨extractGenPerm φ, extractGenPerm_smul_eq φ⟩,
   fun ⟨π, hπ⟩ ↦ ⟨(presentationSemigroupCongr π P).trans (by rw [hπ])⟩⟩

/-- The stabilizer subgroup of `P` under the p-action of `Equiv.Perm X`. -/
@[expose] def pStabilizer {X : Type*} [Fintype X] [DecidableEq X]
    (P : PartialFinpartition (Finset.univ : Finset (X × X))) : Subgroup (Equiv.Perm X) where
  carrier := {π : Equiv.Perm X | cAction X π • P = P}
  mul_mem' {π σ} hπ hσ := by change cAction X (π * σ) • P = P; rw [map_mul, mul_smul, hσ, hπ]
  one_mem' := by change cAction X 1 • P = P; rw [map_one, one_smul]
  inv_mem' {π} hπ := by
    change cAction X π⁻¹ • P = P
    rw [← (hπ : cAction X π • P = P), ← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul, hπ]

/-- Definitional unfolding for `pStabilizer`. -/
theorem pStabilizer_def {X : Type*} [Fintype X] [DecidableEq X]
    (P : PartialFinpartition (Finset.univ : Finset (X × X))) :
    (pStabilizer P : Set (Equiv.Perm X)) = {π : Equiv.Perm X | cAction X π • P = P} := rfl

@[simp, grind =]
theorem mem_pStabilizer_iff {X : Type*} [Fintype X] [DecidableEq X]
    {P : PartialFinpartition (Finset.univ : Finset (X × X))} {π : Equiv.Perm X} :
    π ∈ pStabilizer P ↔ cAction X π • P = P := Iff.rfl

private def mulAutOfStabilizer {X : Type*} [Fintype X] [DecidableEq X]
    {P : PartialFinpartition (Finset.univ : Finset (X × X))} {π : Equiv.Perm X}
    (hπ : cAction X π • P = P) : MulAut (presentationSemigroup P) :=
  mkPresentationMulEquiv π (permPartsEquiv π hπ) (permPartsEquiv_iff π hπ)

/-- **Corollary (`\label{auts}`(i), group isomorphism)**: The automorphism group
`MulAut (presentationSemigroup P)` is canonically isomorphic to `pStabilizer P`. -/
noncomputable def mulAut_presentationSemigroup_mulEquiv {X : Type*} [Fintype X] [DecidableEq X]
    (P : PartialFinpartition (Finset.univ : Finset (X × X))) :
    MulAut (presentationSemigroup P) ≃* pStabilizer P where
  toFun φ := ⟨extractGenPerm φ, extractGenPerm_smul_eq φ⟩
  invFun π := mulAutOfStabilizer π.2
  left_inv φ := by
    refine MulEquiv.ext fun u ↦ ?_
    induction u using ThreeNilpExt.cases with
    | h0 => exact (presentationSemigroup_mulEquiv_map_zero φ).symm
    | hgen x => exact (extractGenPerm_gen φ x).symm
    | hprod B =>
      obtain ⟨B', hB'eq, hB'val⟩ := extractGenPerm_block_mem φ B
      rw [hB'val]
      exact congrArg ThreeNilpExt.prod (Subtype.ext hB'eq)
  right_inv π := Subtype.ext <| Equiv.Perm.ext fun x ↦ ThreeNilpExt.gen_inj.1
    (extractGenPerm_gen (mulAutOfStabilizer π.2) x).symm
  map_mul' φ₁ φ₂ := Subtype.ext <| Equiv.Perm.ext fun x ↦ ThreeNilpExt.gen_inj.1 (by
    change (ThreeNilpExt.gen (extractGenPerm (φ₁ * φ₂) x) : presentationSemigroup P) =
      ThreeNilpExt.gen ((extractGenPerm φ₁ * extractGenPerm φ₂) x)
    rw [Equiv.Perm.mul_apply, ← extractGenPerm_gen φ₁, ← extractGenPerm_gen φ₂,
      ← MulAut.mul_apply, ← extractGenPerm_gen])

/-- **Corollary (`\label{auts}`(i), bijection)**: Automorphisms of `presentationSemigroup P`
are in canonical bijection with `{π : Equiv.Perm X // cAction X π • P = P}`. -/
noncomputable def mulAut_presentationSemigroup_equiv {X : Type*} [Fintype X] [DecidableEq X]
    (P : PartialFinpartition (Finset.univ : Finset (X × X))) :
    (presentationSemigroup P ≃* presentationSemigroup P) ≃
      {π : Equiv.Perm X // cAction X π • P = P} :=
  (mulAut_presentationSemigroup_mulEquiv P).toEquiv.trans
    (Equiv.subtypeEquivRight fun _ ↦ mem_pStabilizer_iff)

@[simp]
theorem mulAut_presentationSemigroup_equiv_gen {X : Type*} [Fintype X] [DecidableEq X]
    (P : PartialFinpartition (Finset.univ : Finset (X × X)))
    (φ : presentationSemigroup P ≃* presentationSemigroup P) (x : X) :
    ThreeNilpExt.gen ((mulAut_presentationSemigroup_equiv P φ).1 x) = φ (ThreeNilpExt.gen x) :=
  (extractGenPerm_gen φ x).symm

@[simp]
theorem mulAut_presentationSemigroup_equiv_symm_zero {X : Type*} [Fintype X] [DecidableEq X]
    (P : PartialFinpartition (Finset.univ : Finset (X × X)))
    (π : {π : Equiv.Perm X // cAction X π • P = P}) :
    (mulAut_presentationSemigroup_equiv P).symm π 0 = 0 := by
  unfold mulAut_presentationSemigroup_equiv mulAut_presentationSemigroup_mulEquiv
    mulAutOfStabilizer
  rfl

@[simp]
theorem mulAut_presentationSemigroup_equiv_symm_gen {X : Type*} [Fintype X] [DecidableEq X]
    (P : PartialFinpartition (Finset.univ : Finset (X × X)))
    (π : {π : Equiv.Perm X // cAction X π • P = P}) (x : X) :
    (mulAut_presentationSemigroup_equiv P).symm π (ThreeNilpExt.gen x) =
      ThreeNilpExt.gen (π.1 x) := by
  unfold mulAut_presentationSemigroup_equiv mulAut_presentationSemigroup_mulEquiv
    mulAutOfStabilizer
  rfl

@[simp]
theorem mulAut_presentationSemigroup_equiv_symm_prod {X : Type*} [Fintype X] [DecidableEq X]
    (P : PartialFinpartition (Finset.univ : Finset (X × X)))
    (π : {π : Equiv.Perm X // cAction X π • P = P}) (B : P.parts) :
    (mulAut_presentationSemigroup_equiv P).symm π (ThreeNilpExt.prod B) =
      ThreeNilpExt.prod ⟨B.1.image (cAction X π.1), by
        have h : B.1.image (cAction X π.1) ∈ (cAction X π.1 • P).parts := by
          rw [PartialFinpartition.smul_parts]; exact Finset.mem_image_of_mem _ B.2
        rwa [π.2] at h⟩ := by
  unfold mulAut_presentationSemigroup_equiv mulAut_presentationSemigroup_mulEquiv
    mulAutOfStabilizer
  rfl

/-- **Corollary (`\label{auts}`(i))**: A permutation `π : Equiv.Perm X` extends to an
automorphism of `presentationSemigroup P` iff `cAction X π • P = P` (equivalently, every block of
`P` maps to a block of `P`). -/
theorem mulAut_presentationSemigroup_iff {X : Type*} [Fintype X] [DecidableEq X]
    (P : PartialFinpartition (Finset.univ : Finset (X × X))) (π : Equiv.Perm X) :
    (∃ φ : presentationSemigroup P ≃* presentationSemigroup P,
        ∀ x : X, φ (ThreeNilpExt.gen x) = ThreeNilpExt.gen (π x)) ↔
      cAction X π • P = P := by
  constructor
  · rintro ⟨φ, hφ⟩
    have heq : (mulAut_presentationSemigroup_equiv P φ).1 = π := Equiv.Perm.ext fun x ↦
      ThreeNilpExt.gen_inj.1 (by rw [mulAut_presentationSemigroup_equiv_gen, hφ x])
    exact heq ▸ (mulAut_presentationSemigroup_equiv P φ).2
  · intro hπ
    exact ⟨(mulAut_presentationSemigroup_equiv P).symm ⟨π, hπ⟩,
      fun x ↦ mulAut_presentationSemigroup_equiv_symm_gen P ⟨π, hπ⟩ x⟩

/-- **Corollary (`\label{auts}`(ii))**: `presentationSemigroup P` is self-dual iff
`twistPartition P` and `P` lie in the same orbit of the p-action. -/
theorem isSelfDual_presentationSemigroup_iff {X : Type*} [Fintype X] [DecidableEq X]
    (P : PartialFinpartition (Finset.univ : Finset (X × X))) :
    Nonempty ((presentationSemigroup P)ᵐᵒᵖ ≃* presentationSemigroup P) ↔
      ∃ π : Equiv.Perm X, cAction X π • twistPartition P = P := by
  have heq : Nonempty ((presentationSemigroup P)ᵐᵒᵖ ≃* presentationSemigroup P) ↔
      Nonempty (presentationSemigroup (twistPartition P) ≃* presentationSemigroup P) :=
    ⟨fun ⟨φ⟩ ↦ ⟨(presentationSemigroupMulOppositeEquiv P).symm.trans φ⟩,
     fun ⟨φ⟩ ↦ ⟨(presentationSemigroupMulOppositeEquiv P).trans φ⟩⟩
  exact heq.trans (presentationSemigroup_mulEquiv_iff_sameOrbit (twistPartition P) P)

/-- **Corollary (`\label{auts}`(iii))**: Self-duality of `presentationSemigroup P` is invariant
under the p-action. -/
theorem isSelfDual_presentationSemigroup_smul {X : Type*} [Fintype X] [DecidableEq X]
    {P : PartialFinpartition (Finset.univ : Finset (X × X))} (π : Equiv.Perm X)
    (hP : Nonempty ((presentationSemigroup P)ᵐᵒᵖ ≃* presentationSemigroup P)) :
    Nonempty ((presentationSemigroup (cAction X π • P))ᵐᵒᵖ ≃*
      presentationSemigroup (cAction X π • P)) := by
  obtain ⟨σ, hσ⟩ := (isSelfDual_presentationSemigroup_iff P).1 hP
  refine (isSelfDual_presentationSemigroup_iff (cAction X π • P)).2 ⟨π * σ * π⁻¹, ?_⟩
  rw [← smul_cAction_twistPartition, mul_assoc, map_mul, mul_smul, map_mul, mul_smul,
    ← mul_smul (cAction X π⁻¹), ← map_mul, inv_mul_cancel, map_one, one_smul, hσ]

/-- Equivalence form of Corollary `\label{auts}`(iii): self-duality is constant on p-orbits. -/
theorem isSelfDual_presentationSemigroup_smul_iff {X : Type*} [Fintype X] [DecidableEq X]
    (π : Equiv.Perm X) (P : PartialFinpartition (Finset.univ : Finset (X × X))) :
    Nonempty ((presentationSemigroup (cAction X π • P))ᵐᵒᵖ ≃*
        presentationSemigroup (cAction X π • P)) ↔
      Nonempty ((presentationSemigroup P)ᵐᵒᵖ ≃* presentationSemigroup P) := by
  refine ⟨fun h ↦ ?_, isSelfDual_presentationSemigroup_smul π⟩
  have hinv := isSelfDual_presentationSemigroup_smul π⁻¹ h
  rwa [← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul] at hinv

/-- Number of minimal generators `|(S²)ᶜ|` of `S : ThreeNilpSemigroup n`. -/
@[expose] noncomputable def semigroupRank {n : ℕ} (S : Semigroup.ThreeNilpSemigroup n) : ℕ :=
  Nat.card {x : Fin n // x ∉ @setMulPow (Fin n) S.1 (Set.univ : Set (Fin n)) 2}

private lemma semigroupRank_of_mulEquiv {S T : Type*} [Semigroup S] [Semigroup T] (e : S ≃* T) :
    Nat.card {x : S // x ∉ setMulPow (Set.univ : Set S) 2} =
      Nat.card {y : T // y ∉ setMulPow (Set.univ : Set T) 2} :=
  Nat.card_congr
    { toFun := fun x ↦ ⟨e x.1, fun hmem ↦ x.2 ((mulEquiv_mem_setMulPow_two e).2 hmem)⟩
      invFun := fun y ↦ ⟨e.symm y.1, fun hmem ↦
        y.2 (by simpa using (mulEquiv_mem_setMulPow_two e).1 hmem)⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) }

/-- Rank `|(S²)ᶜ|` of an isomorphism class in `ThreeNilpSemigroup.IsoClass n`. -/
noncomputable def isoClassRank {n : ℕ} (c : Semigroup.ThreeNilpSemigroup.IsoClass n) : ℕ :=
  Quotient.liftOn' c semigroupRank fun S₁ S₂ h ↦
    let ⟨φ⟩ := Semigroup.ThreeNilpSemigroup.mulEquiv_iff_orbitRel.mpr h
    @semigroupRank_of_mulEquiv (Fin n) (Fin n) S₁.1 S₂.1 φ

@[simp]
theorem isoClassRank_mk {n : ℕ} (S : Semigroup.ThreeNilpSemigroup n) :
    isoClassRank (Semigroup.ThreeNilpSemigroup.isoMk S) = semigroupRank S := by
  unfold isoClassRank; rfl

private lemma presentation_semigroupRank {X : Type*} [Fintype X] [DecidableEq X]
    (P : PartialFinpartition (Finset.univ : Finset (X × X))) :
    Nat.card {a : presentationSemigroup P //
      a ∉ setMulPow (Set.univ : Set (presentationSemigroup P)) 2} = Fintype.card X := by
  have hiff := fun a ↦ threeNilpExt_notMem_setMulPow_two_iff
    (presentationMap_surjective_some P) (a := a)
  exact (Nat.card_congr
    { toFun := fun a ↦ (hiff a.1).1 a.2 |>.choose
      invFun := fun x ↦ ⟨ThreeNilpExt.gen x, (hiff (ThreeNilpExt.gen x)).2 ⟨x, rfl⟩⟩
      left_inv := fun a ↦ Subtype.ext ((hiff a.1).1 a.2 |>.choose_spec).symm
      right_inv := fun x ↦ ThreeNilpExt.gen_inj.1 ((hiff (ThreeNilpExt.gen x)).1
        ((hiff (ThreeNilpExt.gen x)).2 ⟨x, rfl⟩) |>.choose_spec).symm }).trans
    Nat.card_eq_fintype_card

private lemma semigroupRank_eq_card_repGens {n : ℕ} (S : Semigroup.ThreeNilpSemigroup n) :
    semigroupRank S = #(threeNilpSemigroupEquiv n S).1.1 := by
  let d := threeNilpSemigroupEquiv n S
  let φ := threeNilpSemigroupEquiv_mulEquiv_presentation S
  exact (@semigroupRank_of_mulEquiv (Fin n) (presentationSemigroup d.2.2.1.1) S.1
    ThreeNilpExt.instSemigroupWithZero.toSemigroup φ).trans
    ((presentation_semigroupRank d.2.2.1.1).trans (Fintype.card_coe d.1.1))

/-- Every isomorphism class `c : ThreeNilpSemigroup.IsoClass n` has rank in `1..n-2`. -/
theorem isoClassRank_mem_Icc {n : ℕ} (c : Semigroup.ThreeNilpSemigroup.IsoClass n) :
    isoClassRank c ∈ Finset.Icc 1 (n - 2) :=
  Semigroup.ThreeNilpSemigroup.isoClass_inductionOn c fun S ↦ by
    rw [isoClassRank_mk, semigroupRank_eq_card_repGens]
    exact Finset.mem_Icc.2 (threeNilpSemigroupEquiv n S).1.2

private def meSymm {A B : Type*} (mA : Mul A) (mB : Mul B) (e : @MulEquiv A B mA mB) :
    @MulEquiv B A mB mA := @MulEquiv.symm A B mA mB e

private def meTrans {A B C : Type*} (mA : Mul A) (mB : Mul B) (mC : Mul C)
    (e₁ : @MulEquiv A B mA mB) (e₂ : @MulEquiv B C mB mC) :
    @MulEquiv A C mA mC := @MulEquiv.trans A B C mA mB mC e₁ e₂

private noncomputable def presentationToThreeNilpSemigroup {X : Type*} [Fintype X] [DecidableEq X]
    {n : ℕ} (P : PartialFinpartition (Finset.univ : Finset (X × X))) (hP : P.parts.Nonempty)
    (hcard : Fintype.card X + #P.parts + 1 = n) : Semigroup.ThreeNilpSemigroup n :=
  let φ : Fin n ≃ presentationSemigroup P :=
    (Fintype.equivFinOfCardEq (by rw [card_presentationSemigroup, hcard])).symm
  let S : Semigroup (Fin n) := @Semigroup.mk (Fin n) ⟨fun a b ↦ φ.symm (φ a * φ b)⟩
    fun a b c ↦ congrArg φ.symm (by
      change φ (φ.symm (φ a * φ b)) * φ c = φ a * φ (φ.symm (φ b * φ c))
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, mul_assoc])
  let eInv := @MulEquiv.mk (presentationSemigroup P) (Fin n)
    ThreeNilpExt.instSemigroupWithZero.toMul S.toMul φ.symm fun u v ↦ by
      change φ.symm (u * v) = φ.symm (φ (φ.symm u) * φ (φ.symm v))
      rw [φ.apply_symm_apply, φ.apply_symm_apply]
  ⟨S, @IsThreeNilpotent.of_mulEquiv (presentationSemigroup P) (Fin n)
    ThreeNilpExt.instSemigroupWithZero.toSemigroup S eInv
    ((isThreeNilpotent_presentationSemigroup_iff P).2 hP)⟩

private lemma presentationToThreeNilpSemigroup_mulEquiv {X : Type*} [Fintype X] [DecidableEq X]
    (n : ℕ) (P : PartialFinpartition (Finset.univ : Finset (X × X))) (hP : P.parts.Nonempty)
    (hcard : Fintype.card X + #P.parts + 1 = n) :
    Nonempty (@MulEquiv (Fin n) (presentationSemigroup P)
      (presentationToThreeNilpSemigroup P hP hcard).1.toMul
      ThreeNilpExt.instSemigroupWithZero.toMul) := by
  let φ : Fin n ≃ presentationSemigroup P :=
    (Fintype.equivFinOfCardEq (by rw [card_presentationSemigroup, hcard])).symm
  exact ⟨@MulEquiv.mk (Fin n) (presentationSemigroup P)
    (presentationToThreeNilpSemigroup P hP hcard).1.toMul
    ThreeNilpExt.instSemigroupWithZero.toMul φ fun _ _ ↦ φ.apply_symm_apply _⟩

private lemma isoMk_presentation_eq_of_mulEquiv {n : ℕ} {X : Type*} [Fintype X] [DecidableEq X]
    {S : Semigroup.ThreeNilpSemigroup n}
    {P : PartialFinpartition (Finset.univ : Finset (X × X))}
    (hP : P.parts.Nonempty) (hcard : Fintype.card X + #P.parts + 1 = n)
    (e : @MulEquiv (Fin n) (presentationSemigroup P)
      S.1.toMul ThreeNilpExt.instSemigroupWithZero.toMul) :
    Semigroup.ThreeNilpSemigroup.isoMk (presentationToThreeNilpSemigroup P hP hcard) =
      Semigroup.ThreeNilpSemigroup.isoMk S := by
  rw [Semigroup.ThreeNilpSemigroup.isoMk_eq_iff_mulEquiv]
  obtain ⟨eP⟩ := presentationToThreeNilpSemigroup_mulEquiv n P hP hcard
  exact ⟨meTrans _ ThreeNilpExt.instSemigroupWithZero.toMul _ eP
    (meSymm S.1.toMul ThreeNilpExt.instSemigroupWithZero.toMul e)⟩

private lemma sigma_pOrbit_eq_of_mulEquiv {n r₁ r₂ : ℕ} {hr₁ : r₁ ∈ Finset.Icc 1 (n - 2)}
    {hr₂ : r₂ ∈ Finset.Icc 1 (n - 2)}
    {P₁ : {P : PartialFinpartition (Finset.univ : Finset (Fin r₁ × Fin r₁)) //
      #P.parts = n - r₁ - 1}}
    {P₂ : {P : PartialFinpartition (Finset.univ : Finset (Fin r₂ × Fin r₂)) //
      #P.parts = n - r₂ - 1}} (hr : r₁ = r₂)
    (hmul : Nonempty (presentationSemigroup (mapPartition (finCongr hr) P₁.1) ≃*
      presentationSemigroup P₂.1)) :
    (⟨⟨r₁, hr₁⟩, Quotient.mk (pOrbitSetoid (Fin r₁) (n - r₁ - 1)) P₁⟩ :
        Σ r : Finset.Icc 1 (n - 2), Quotient (pOrbitSetoid (Fin r) (n - r - 1))) =
      ⟨⟨r₂, hr₂⟩, Quotient.mk (pOrbitSetoid (Fin r₂) (n - r₂ - 1)) P₂⟩ := by
  subst hr
  have hmap : mapPartition (finCongr (rfl : r₁ = r₁)) P₁.1 = P₁.1 :=
    PartialFinpartition.ext_parts fun B ↦ by simp [mapPartition, finCongr]
  rw [hmap, presentationSemigroup_mulEquiv_iff_sameOrbit] at hmul
  exact congrArg (Sigma.mk (⟨r₁, hr₁⟩ : Finset.Icc 1 (n - 2)))
    (@Quotient.sound _ (pOrbitSetoid (Fin r₁) (n - r₁ - 1)) P₁ P₂ hmul)

private noncomputable def semigroupToPOrbit (n : ℕ) (S : Semigroup.ThreeNilpSemigroup n) :
    Σ r : Finset.Icc 1 (n - 2), Quotient (pOrbitSetoid (Fin r) (n - r - 1)) :=
  let d := threeNilpSemigroupEquiv n S
  let eX : d.1.1 ≃ Fin #d.1.1 := Fintype.equivFinOfCardEq (Fintype.card_coe d.1.1)
  ⟨⟨#d.1.1, Finset.mem_Icc.2 d.1.2⟩, Quotient.mk (pOrbitSetoid (Fin #d.1.1) (n - #d.1.1 - 1))
    ⟨mapPartition eX d.2.2.1.1, (card_parts_mapPartition eX d.2.2.1.1).trans d.2.2.1.2⟩⟩

private lemma semigroupToPOrbit_eq_mk {n r : ℕ} {S : Semigroup.ThreeNilpSemigroup n}
    (hr : r ∈ Finset.Icc 1 (n - 2))
    (P : {P : PartialFinpartition (Finset.univ : Finset (Fin r × Fin r)) // #P.parts = n - r - 1})
    (eS : @MulEquiv (Fin n) (presentationSemigroup P.1)
      S.1.toMul ThreeNilpExt.instSemigroupWithZero.toMul) :
    semigroupToPOrbit n S = ⟨⟨r, hr⟩, Quotient.mk (pOrbitSetoid (Fin r) (n - r - 1)) P⟩ := by
  let d := threeNilpSemigroupEquiv n S
  let eX : d.1.1 ≃ Fin #d.1.1 := Fintype.equivFinOfCardEq (Fintype.card_coe d.1.1)
  have hrank : #d.1.1 = r := by
    rw [← semigroupRank_eq_card_repGens S, semigroupRank,
      @semigroupRank_of_mulEquiv (Fin n) (presentationSemigroup P.1) S.1
        ThreeNilpExt.instSemigroupWithZero.toSemigroup eS,
      presentation_semigroupRank P.1, Fintype.card_fin]
  refine sigma_pOrbit_eq_of_mulEquiv hrank ?_
  let mP : Mul (presentationSemigroup P.1) := ThreeNilpExt.instSemigroupWithZero.toMul
  let mD : Mul (presentationSemigroup d.2.2.1.1) := ThreeNilpExt.instSemigroupWithZero.toMul
  let φDP : presentationSemigroup d.2.2.1.1 ≃* presentationSemigroup P.1 :=
    meTrans mD S.1.toMul mP
      (meSymm S.1.toMul mD (threeNilpSemigroupEquiv_mulEquiv_presentation S)) eS
  exact ⟨((presentationSemigroupMapEquiv eX d.2.2.1.1).trans
    (presentationSemigroupMapEquiv (finCongr hrank) (mapPartition eX d.2.2.1.1))).symm.trans φDP⟩

private lemma semigroupToPOrbit_eq_of_mulEquiv {n : ℕ} {S₁ S₂ : Semigroup.ThreeNilpSemigroup n}
    (φ : @MulEquiv (Fin n) (Fin n) S₁.1.toMul S₂.1.toMul) :
    semigroupToPOrbit n S₁ = semigroupToPOrbit n S₂ := by
  let d₂ := threeNilpSemigroupEquiv n S₂
  let eX₂ : d₂.1.1 ≃ Fin #d₂.1.1 := Fintype.equivFinOfCardEq (Fintype.card_coe d₂.1.1)
  let P₂ : {P : PartialFinpartition (Finset.univ : Finset (Fin #d₂.1.1 × Fin #d₂.1.1)) //
      #P.parts = n - #d₂.1.1 - 1} :=
    ⟨mapPartition eX₂ d₂.2.2.1.1, (card_parts_mapPartition eX₂ d₂.2.2.1.1).trans d₂.2.2.1.2⟩
  let mD₂ : Mul (presentationSemigroup d₂.2.2.1.1) := ThreeNilpExt.instSemigroupWithZero.toMul
  let mP₂ : Mul (presentationSemigroup P₂.1) := ThreeNilpExt.instSemigroupWithZero.toMul
  let e12 := meTrans S₁.1.toMul S₂.1.toMul mD₂ φ (threeNilpSemigroupEquiv_mulEquiv_presentation S₂)
  exact semigroupToPOrbit_eq_mk (Finset.mem_Icc.2 d₂.1.2) P₂
    (meTrans S₁.1.toMul mD₂ mP₂ e12 (presentationSemigroupMapEquiv eX₂ d₂.2.2.1.1))

private noncomputable def isoClassToPOrbitSigma (n : ℕ)
    (c : Semigroup.ThreeNilpSemigroup.IsoClass n) :
    Σ r : Finset.Icc 1 (n - 2), Quotient (pOrbitSetoid (Fin r) (n - r - 1)) :=
  Quotient.liftOn' c (semigroupToPOrbit n) fun _ _ h ↦
    let ⟨φ⟩ := Semigroup.ThreeNilpSemigroup.mulEquiv_iff_orbitRel.mpr h
    semigroupToPOrbit_eq_of_mulEquiv φ

private noncomputable def pOrbitSigmaToIsoClass (n : ℕ)
    (x : Σ r : Finset.Icc 1 (n - 2), Quotient (pOrbitSetoid (Fin r) (n - r - 1))) :
    Semigroup.ThreeNilpSemigroup.IsoClass n :=
  let ⟨⟨r, hr⟩, q⟩ := x
  have hr1 := (Finset.mem_Icc.1 hr).1; have hr2 := (Finset.mem_Icc.1 hr).2
  Quotient.liftOn q
    (fun P ↦
      have hP : #P.1.parts = n - r - 1 := P.2
      Semigroup.ThreeNilpSemigroup.isoMk (presentationToThreeNilpSemigroup P.1
        (Finset.card_pos.1 (by omega)) (by rw [Fintype.card_fin, hP]; omega)))
    (fun P₁ P₂ ⟨π, hπ⟩ ↦ by
      dsimp only
      have hP₁ : #P₁.1.parts = n - r - 1 := P₁.2
      have hP₂ : #P₂.1.parts = n - r - 1 := P₂.2
      have hc₁ : Fintype.card (Fin r) + #P₁.1.parts + 1 = n := by rw [Fintype.card_fin, hP₁]; omega
      have hc₂ : Fintype.card (Fin r) + #P₂.1.parts + 1 = n := by rw [Fintype.card_fin, hP₂]; omega
      obtain ⟨e₂⟩ := presentationToThreeNilpSemigroup_mulEquiv n P₂.1
        (Finset.card_pos.1 (by omega)) hc₂
      let φ : presentationSemigroup P₂.1 ≃* presentationSemigroup P₁.1 :=
        ((presentationSemigroupCongr π P₁.1).trans (by rw [hπ])).symm
      exact isoMk_presentation_eq_of_mulEquiv (Finset.card_pos.1 (by omega)) hc₁
        (meTrans _ ThreeNilpExt.instSemigroupWithZero.toMul _ e₂ φ))

/-- **Corollary (`\label{auts}`(iv), full bijection)**: Isomorphism classes of $3$-nilpotent
semigroups of order `n` are in canonical bijection with p-action orbits of partial partitions of
`Fin r × Fin r` of rank `n - r - 1` summed over `r ∈ Finset.Icc 1 (n - 2)`. -/
noncomputable def isoClass_equiv_pOrbits (n : ℕ) :
    Semigroup.ThreeNilpSemigroup.IsoClass n ≃
      Σ r : Finset.Icc 1 (n - 2), Quotient (pOrbitSetoid (Fin r) (n - r - 1)) where
  toFun := isoClassToPOrbitSigma n
  invFun := pOrbitSigmaToIsoClass n
  left_inv c := Semigroup.ThreeNilpSemigroup.isoClass_inductionOn c fun S ↦ by
    let d := threeNilpSemigroupEquiv n S
    let eX : d.1.1 ≃ Fin #d.1.1 := Fintype.equivFinOfCardEq (Fintype.card_coe d.1.1)
    let P' := mapPartition eX d.2.2.1.1
    have hP'card : #P'.parts = n - #d.1.1 - 1 :=
      (card_parts_mapPartition eX d.2.2.1.1).trans d.2.2.1.2
    have h1 := d.1.2.1; have h2 := d.1.2.2
    change pOrbitSigmaToIsoClass n ⟨⟨#d.1.1, Finset.mem_Icc.2 d.1.2⟩,
      Quotient.mk _ ⟨P', hP'card⟩⟩ = Semigroup.ThreeNilpSemigroup.isoMk S
    dsimp only [pOrbitSigmaToIsoClass]; rw [Quotient.liftOn_mk]
    exact isoMk_presentation_eq_of_mulEquiv (Finset.card_pos.1 (by rw [hP'card]; omega))
      (by rw [Fintype.card_fin, hP'card]; omega)
      (meTrans S.1.toMul ThreeNilpExt.instSemigroupWithZero.toMul
        ThreeNilpExt.instSemigroupWithZero.toMul
        (threeNilpSemigroupEquiv_mulEquiv_presentation S)
        (presentationSemigroupMapEquiv eX d.2.2.1.1))
  right_inv x := by
    rcases x with ⟨⟨r, hr⟩, q⟩
    induction q using Quotient.inductionOn with | h P =>
    have hP : #P.1.parts = n - r - 1 := P.2
    have h1 := (Finset.mem_Icc.1 hr).1; have h2 := (Finset.mem_Icc.1 hr).2
    obtain ⟨eS⟩ := presentationToThreeNilpSemigroup_mulEquiv n P.1
      (Finset.card_pos.1 (by omega)) (by rw [Fintype.card_fin, hP]; omega)
    exact semigroupToPOrbit_eq_mk hr P eS

private lemma isoClass_equiv_pOrbits_mk {n : ℕ} (S : Semigroup.ThreeNilpSemigroup n) :
    isoClass_equiv_pOrbits n (Semigroup.ThreeNilpSemigroup.isoMk S) = semigroupToPOrbit n S := rfl

@[simp]
theorem isoClass_equiv_pOrbits_fst {n : ℕ} (c : Semigroup.ThreeNilpSemigroup.IsoClass n) :
    (isoClass_equiv_pOrbits n c).1.1 = isoClassRank c :=
  Semigroup.ThreeNilpSemigroup.isoClass_inductionOn c fun S ↦ by
    rw [isoClass_equiv_pOrbits_mk, isoClassRank_mk, semigroupRank_eq_card_repGens]; rfl

private lemma sigma_pOrbit_eq_cast {n r₁ r₂ : ℕ} {hr₁ : r₁ ∈ Finset.Icc 1 (n - 2)}
    {hr₂ : r₂ ∈ Finset.Icc 1 (n - 2)} (h : r₁ = r₂)
    (q : Quotient (pOrbitSetoid (Fin r₁) (n - r₁ - 1))) :
    (⟨⟨r₂, hr₂⟩, cast (congrArg (fun k ↦ Quotient (pOrbitSetoid (Fin k) (n - k - 1))) h) q⟩ :
      Σ k : Finset.Icc 1 (n - 2), Quotient (pOrbitSetoid (Fin k) (n - k - 1))) =
      ⟨⟨r₁, hr₁⟩, q⟩ := by
  subst h; rfl

private lemma cast_snd_of_eq {n r : ℕ} {hr : r ∈ Finset.Icc 1 (n - 2)}
    {y : Σ k : Finset.Icc 1 (n - 2), Quotient (pOrbitSetoid (Fin k) (n - k - 1))}
    {q : Quotient (pOrbitSetoid (Fin r) (n - r - 1))}
    (hy : y = ⟨⟨r, hr⟩, q⟩) (h : y.1.1 = r) :
    cast (congrArg (fun k ↦ Quotient (pOrbitSetoid (Fin k) (n - k - 1))) h) y.2 = q := by
  cases hy; exact cast_eq _ q

/-- **Corollary (`\label{auts}`(iv), fixed-rank correspondence)**: Isomorphism classes of
order `n` and fixed rank `r ∈ Finset.Icc 1 (n - 2)` are in canonical bijection with p-action
orbits of partial partitions of `Fin r × Fin r` of rank `n - r - 1`. -/
noncomputable def fixedRankIsoClassEquiv_pOrbits (n r : ℕ) (hr : r ∈ Finset.Icc 1 (n - 2)) :
    {c : Semigroup.ThreeNilpSemigroup.IsoClass n // isoClassRank c = r} ≃
      Quotient (pOrbitSetoid (Fin r) (n - r - 1)) where
  toFun c :=
    cast (congrArg (fun k ↦ Quotient (pOrbitSetoid (Fin k) (n - k - 1)))
      ((isoClass_equiv_pOrbits_fst c.1).trans c.2)) (isoClass_equiv_pOrbits n c.1).2
  invFun q :=
    ⟨(isoClass_equiv_pOrbits n).symm ⟨⟨r, hr⟩, q⟩, by
      rw [← isoClass_equiv_pOrbits_fst, (isoClass_equiv_pOrbits n).apply_symm_apply]⟩
  left_inv c := Subtype.ext <| (isoClass_equiv_pOrbits n).injective <| by
    rw [(isoClass_equiv_pOrbits n).apply_symm_apply]
    exact sigma_pOrbit_eq_cast ((isoClass_equiv_pOrbits_fst c.1).trans c.2) _
  right_inv q :=
    cast_snd_of_eq ((isoClass_equiv_pOrbits n).apply_symm_apply ⟨⟨r, hr⟩, q⟩)
      (congrArg (fun z ↦ z.1.1) ((isoClass_equiv_pOrbits n).apply_symm_apply ⟨⟨r, hr⟩, q⟩))

/-- Orbit-sum decomposition of `tBar n` from Corollary `\label{auts}`(iv). -/
theorem ThreeNilpSemigroup.tBar_eq_sum (n : ℕ) :
    Semigroup.ThreeNilpSemigroup.tBar n =
      ∑ r ∈ Finset.Icc 1 (n - 2), Nat.card (Quotient (pOrbitSetoid (Fin r) (n - r - 1))) := by
  rw [Semigroup.ThreeNilpSemigroup.tBar_def, Nat.card_congr (isoClass_equiv_pOrbits n),
    Nat.card_sigma]
  exact Finset.sum_coe_sort (Finset.Icc 1 (n - 2))
    (fun r ↦ Nat.card (Quotient (pOrbitSetoid (Fin r) (n - r - 1))))

end OrbitAndAuts

/-! ### 3. Partition Rigidity, Semirigidity, and Lemma `\label{subacts}` -/

section RigidityAndSemirigidity

/-- A permutation `π : Equiv.Perm X` *acts semirigidly* on `P` if it fixes every block of `P`
setwise (`P.IsBlockFixed (cAction X π)`). -/
@[expose] def IsActSemirigid {X : Type*} [Fintype X] [DecidableEq X]
    (π : Equiv.Perm X) (P : PartialFinpartition (Finset.univ : Finset (X × X))) : Prop :=
  P.IsBlockFixed (cAction X π)

/-- Definitional unfolding of `IsActSemirigid`. -/
theorem isActSemirigid_def {X : Type*} [Fintype X] [DecidableEq X]
    (π : Equiv.Perm X) (P : PartialFinpartition (Finset.univ : Finset (X × X))) :
    IsActSemirigid π P = P.IsBlockFixed (cAction X π) := rfl

@[simp, grind =]
theorem isActSemirigid_iff {X : Type*} [Fintype X] [DecidableEq X]
    {π : Equiv.Perm X} {P : PartialFinpartition (Finset.univ : Finset (X × X))} :
    IsActSemirigid π P ↔ ∀ B ∈ P.parts, B.image (cAction X π) = B := Iff.rfl

instance instDecidableIsActSemirigid {X : Type*} [Fintype X] [DecidableEq X]
    (π : Equiv.Perm X) (P : PartialFinpartition (Finset.univ : Finset (X × X))) :
    Decidable (IsActSemirigid π P) :=
  decidable_of_iff' _ isActSemirigid_iff

/-- If `π` acts semirigidly on `P`, then `π` stabilizes `P` under the p-action. -/
theorem IsActSemirigid.smul_eq {X : Type*} [Fintype X] [DecidableEq X]
    {π : Equiv.Perm X} {P : PartialFinpartition (Finset.univ : Finset (X × X))}
    (h : IsActSemirigid π P) : cAction X π • P = P :=
  PartialFinpartition.IsBlockFixed.smul_eq h

/-- A partial partition `P` of `X × X` is *rigid* if its stabilizer in `Equiv.Perm X` is
trivial. -/
@[expose] def IsRigidPart {X : Type*} [Fintype X] [DecidableEq X]
    (P : PartialFinpartition (Finset.univ : Finset (X × X))) : Prop :=
  ∀ π : Equiv.Perm X, cAction X π • P = P → π = 1

/-- Definitional unfolding of `IsRigidPart`. -/
theorem isRigidPart_def {X : Type*} [Fintype X] [DecidableEq X]
    (P : PartialFinpartition (Finset.univ : Finset (X × X))) :
    IsRigidPart P = ∀ π : Equiv.Perm X, cAction X π • P = P → π = 1 := rfl

@[simp, grind =]
theorem isRigidPart_iff {X : Type*} [Fintype X] [DecidableEq X]
    {P : PartialFinpartition (Finset.univ : Finset (X × X))} :
    IsRigidPart P ↔ ∀ π : Equiv.Perm X, cAction X π • P = P → π = 1 := Iff.rfl

instance instDecidableIsRigidPart {X : Type*} [Fintype X] [DecidableEq X]
    (P : PartialFinpartition (Finset.univ : Finset (X × X))) :
    Decidable (IsRigidPart P) :=
  decidable_of_iff' _ isRigidPart_iff

/-- A partial partition `P` of `X × X` is *semirigid* if every permutation stabilizing `P` fixes
each block of `P` setwise (`IsActSemirigid π P`). -/
@[expose] def IsSemirigidPart {X : Type*} [Fintype X] [DecidableEq X]
    (P : PartialFinpartition (Finset.univ : Finset (X × X))) : Prop :=
  ∀ π : Equiv.Perm X, cAction X π • P = P → IsActSemirigid π P

/-- Definitional unfolding of `IsSemirigidPart`. -/
theorem isSemirigidPart_def {X : Type*} [Fintype X] [DecidableEq X]
    (P : PartialFinpartition (Finset.univ : Finset (X × X))) :
    IsSemirigidPart P = ∀ π : Equiv.Perm X, cAction X π • P = P → IsActSemirigid π P := rfl

@[simp, grind =]
theorem isSemirigidPart_iff {X : Type*} [Fintype X] [DecidableEq X]
    {P : PartialFinpartition (Finset.univ : Finset (X × X))} :
    IsSemirigidPart P ↔ ∀ π : Equiv.Perm X, cAction X π • P = P → IsActSemirigid π P := Iff.rfl

instance instDecidableIsSemirigidPart {X : Type*} [Fintype X] [DecidableEq X]
    (P : PartialFinpartition (Finset.univ : Finset (X × X))) :
    Decidable (IsSemirigidPart P) :=
  decidable_of_iff' _ isSemirigidPart_iff

/-- Every rigid partial partition is semirigid. -/
theorem IsRigidPart.isSemirigidPart {X : Type*} [Fintype X] [DecidableEq X]
    {P : PartialFinpartition (Finset.univ : Finset (X × X))} (hP : IsRigidPart P) :
    IsSemirigidPart P := fun π hπ ↦ by
  rw [hP π hπ, isActSemirigid_def, map_one]; exact PartialFinpartition.isBlockFixed_one P

/-- If `P` is semirigid and `π` stabilizes `P`, then `π` acts semirigidly on `P`. -/
theorem isActSemirigid_of_isSemirigidPart {X : Type*} [Fintype X] [DecidableEq X]
    {P : PartialFinpartition (Finset.univ : Finset (X × X))} {π : Equiv.Perm X}
    (hP : IsSemirigidPart P) (hπ : cAction X π • P = P) : IsActSemirigid π P :=
  hP π hπ

/-- `presentationSemigroup P` is rigid iff `P` is rigid (`IsRigidPart P`). -/
theorem isRigid_presentationSemigroup_iff {X : Type*} [Fintype X] [DecidableEq X]
    (P : PartialFinpartition (Finset.univ : Finset (X × X))) :
    IsRigid (presentationSemigroup P) ↔ IsRigidPart P := by
  rw [isRigid_iff_forall_eq_refl, isRigidPart_iff]; constructor
  · intro h π hπ
    have hrefl := h ((mulAut_presentationSemigroup_equiv P).symm ⟨π, hπ⟩)
    refine Equiv.Perm.ext fun x ↦ ?_
    have hgen : (ThreeNilpExt.gen (π x) : presentationSemigroup P) =
        ThreeNilpExt.gen ((1 : Equiv.Perm X) x) := by
      rw [← mulAut_presentationSemigroup_equiv_symm_gen P ⟨π, hπ⟩ x, hrefl]; rfl
    exact ThreeNilpExt.gen_inj.1 hgen
  · intro h φ
    have h1 : (mulAut_presentationSemigroup_equiv P φ).1 = 1 :=
      h _ (mulAut_presentationSemigroup_equiv P φ).2
    refine MulEquiv.ext fun u ↦ ?_
    induction u using ThreeNilpExt.cases with
    | h0 => exact presentationSemigroup_mulEquiv_map_zero φ
    | hgen x => rw [← mulAut_presentationSemigroup_equiv_gen P φ x, h1]; rfl
    | hprod B =>
      have hφ_eq : φ = (mulAut_presentationSemigroup_equiv P).symm
          (mulAut_presentationSemigroup_equiv P φ) :=
        ((mulAut_presentationSemigroup_equiv P).symm_apply_apply φ).symm
      conv_lhs => rw [hφ_eq, mulAut_presentationSemigroup_equiv_symm_prod]
      exact congrArg ThreeNilpExt.prod (Subtype.ext (by simp [h1]))

/-- `presentationSemigroup P` is semirigid iff `P` is semirigid (`IsSemirigidPart P`). -/
theorem isSemirigid_presentationSemigroup_iff {X : Type*} [Fintype X] [DecidableEq X]
    (P : PartialFinpartition (Finset.univ : Finset (X × X))) :
    IsSemirigid (presentationSemigroup P) ↔ IsSemirigidPart P := by
  rw [isSemirigid_iff_forall_mul_eq, isSemirigidPart_iff]; constructor
  · intro h π hπ B hB
    obtain ⟨⟨x, y⟩, hxy⟩ := P.nonempty_of_mem_parts hB
    have hfix := h ((mulAut_presentationSemigroup_equiv P).symm ⟨π, hπ⟩)
      (ThreeNilpExt.gen x) (ThreeNilpExt.gen y)
    rw [gen_mul_gen_presentationSemigroup_of_mem hB hxy,
      mulAut_presentationSemigroup_equiv_symm_prod] at hfix
    exact congrArg Subtype.val (ThreeNilpExt.prod_inj.1 hfix)
  · intro h φ a b
    have hfix := h _ (mulAut_presentationSemigroup_equiv P φ).2
    have hprod : ∀ B : P.parts, φ (ThreeNilpExt.prod B) = ThreeNilpExt.prod B := fun B ↦ by
      conv_lhs =>
        rw [← (mulAut_presentationSemigroup_equiv P).symm_apply_apply φ,
          mulAut_presentationSemigroup_equiv_symm_prod]
      exact congrArg ThreeNilpExt.prod (Subtype.ext (hfix B.1 B.2))
    induction a using ThreeNilpExt.cases with
    | h0 => rw [zero_mul, presentationSemigroup_mulEquiv_map_zero φ]
    | hgen x =>
      induction b using ThreeNilpExt.cases with
      | h0 => rw [mul_zero, presentationSemigroup_mulEquiv_map_zero φ]
      | hgen y =>
        rw [ThreeNilpExt.gen_mul_gen]
        cases presentationMap P (x, y) with
        | none => exact presentationSemigroup_mulEquiv_map_zero φ
        | some B => exact hprod B
      | hprod _ => rw [ThreeNilpExt.mul_prod, presentationSemigroup_mulEquiv_map_zero φ]
    | hprod _ => rw [ThreeNilpExt.prod_mul, presentationSemigroup_mulEquiv_map_zero φ]

/-- **Lemma (`\label{subacts}`, rigid part)**: `cAction X π • P` is rigid iff `P` is rigid. -/
theorem isRigidPart_smul {X : Type*} [Fintype X] [DecidableEq X] (π : Equiv.Perm X)
    (P : PartialFinpartition (Finset.univ : Finset (X × X))) :
    IsRigidPart (cAction X π • P) ↔ IsRigidPart P := by
  rw [← isRigid_presentationSemigroup_iff, ← isRigid_presentationSemigroup_iff]
  exact (isRigid_mulEquiv_iff (presentationSemigroupCongr π P)).symm

/-- Dot-notation form of `isRigidPart_smul`. -/
theorem IsRigidPart.smul {X : Type*} [Fintype X] [DecidableEq X]
    {P : PartialFinpartition (Finset.univ : Finset (X × X))} (hP : IsRigidPart P)
    (π : Equiv.Perm X) : IsRigidPart (cAction X π • P) :=
  (isRigidPart_smul π P).2 hP

/-- **Lemma (`\label{subacts}`, semirigid part)**: `cAction X π • P` is semirigid iff `P` is
semirigid. -/
theorem isSemirigidPart_smul {X : Type*} [Fintype X] [DecidableEq X] (π : Equiv.Perm X)
    (P : PartialFinpartition (Finset.univ : Finset (X × X))) :
    IsSemirigidPart (cAction X π • P) ↔ IsSemirigidPart P := by
  rw [← isSemirigid_presentationSemigroup_iff, ← isSemirigid_presentationSemigroup_iff]
  exact (isSemirigid_mulEquiv_iff (presentationSemigroupCongr π P)).symm

/-- Dot-notation form of `isSemirigidPart_smul`. -/
theorem IsSemirigidPart.smul {X : Type*} [Fintype X] [DecidableEq X]
    {P : PartialFinpartition (Finset.univ : Finset (X × X))} (hP : IsSemirigidPart P)
    (π : Equiv.Perm X) : IsSemirigidPart (cAction X π • P) :=
  (isSemirigidPart_smul π P).2 hP

private lemma isRigidPart_mapPartition {X Y : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (e : X ≃ Y)
    (P : PartialFinpartition (Finset.univ : Finset (X × X))) :
    IsRigidPart (mapPartition e P) ↔ IsRigidPart P := by
  rw [← isRigid_presentationSemigroup_iff, ← isRigid_presentationSemigroup_iff]
  exact (isRigid_mulEquiv_iff (presentationSemigroupMapEquiv e P)).symm

private lemma isSemirigidPart_mapPartition {X Y : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (e : X ≃ Y)
    (P : PartialFinpartition (Finset.univ : Finset (X × X))) :
    IsSemirigidPart (mapPartition e P) ↔ IsSemirigidPart P := by
  rw [← isSemirigid_presentationSemigroup_iff, ← isSemirigid_presentationSemigroup_iff]
  exact (isSemirigid_mulEquiv_iff (presentationSemigroupMapEquiv e P)).symm

/-- Orbit-level rigidity predicate on `Quotient (pOrbitSetoid X k)`. -/
def IsRigidOrbit {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ}
    (q : Quotient (pOrbitSetoid X k)) : Prop :=
  Quotient.liftOn q (fun P ↦ IsRigidPart P.1) fun P₁ P₂ ⟨π, h⟩ ↦
    propext (by rw [← h, isRigidPart_smul])

@[simp]
theorem isRigidOrbit_mk {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ}
    (P : {P : PartialFinpartition (Finset.univ : Finset (X × X)) // #P.parts = k}) :
    IsRigidOrbit (Quotient.mk (pOrbitSetoid X k) P) ↔ IsRigidPart P.1 := by
  unfold IsRigidOrbit; rfl

/-- Orbit-level semirigidity predicate on `Quotient (pOrbitSetoid X k)`. -/
def IsSemirigidOrbit {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ}
    (q : Quotient (pOrbitSetoid X k)) : Prop :=
  Quotient.liftOn q (fun P ↦ IsSemirigidPart P.1) fun P₁ P₂ ⟨π, h⟩ ↦
    propext (by rw [← h, isSemirigidPart_smul])

@[simp]
theorem isSemirigidOrbit_mk {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ}
    (P : {P : PartialFinpartition (Finset.univ : Finset (X × X)) // #P.parts = k}) :
    IsSemirigidOrbit (Quotient.mk (pOrbitSetoid X k) P) ↔ IsSemirigidPart P.1 := by
  unfold IsSemirigidOrbit; rfl

private lemma threeNilpSemigroup_isRigid_iff_part {n : ℕ} (S : Semigroup.ThreeNilpSemigroup n) :
    @IsRigid (Fin n) S.1 ↔ IsRigidPart (threeNilpSemigroupEquiv n S).2.2.1.1 :=
  (@isRigid_mulEquiv_iff (Fin n) (presentationSemigroup (threeNilpSemigroupEquiv n S).2.2.1.1)
    S.1 ThreeNilpExt.instSemigroupWithZero.toSemigroup
    (threeNilpSemigroupEquiv_mulEquiv_presentation S)).trans
    (isRigid_presentationSemigroup_iff _)

private lemma threeNilpSemigroup_isSemirigid_iff_part {n : ℕ}
    (S : Semigroup.ThreeNilpSemigroup n) :
    @IsSemirigid (Fin n) S.1 ↔ IsSemirigidPart (threeNilpSemigroupEquiv n S).2.2.1.1 :=
  (@isSemirigid_mulEquiv_iff (Fin n) (presentationSemigroup (threeNilpSemigroupEquiv n S).2.2.1.1)
    S.1 ThreeNilpExt.instSemigroupWithZero.toSemigroup
    (threeNilpSemigroupEquiv_mulEquiv_presentation S)).trans
    (isSemirigid_presentationSemigroup_iff _)

private lemma card_filter_mapPartition {X Y : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (e : X ≃ Y) (k : ℕ)
    (Q₁ : PartialFinpartition (Finset.univ : Finset (X × X)) → Prop)
    (Q₂ : PartialFinpartition (Finset.univ : Finset (Y × Y)) → Prop)
    [DecidablePred Q₁] [DecidablePred Q₂]
    (hQ : ∀ P, Q₂ (mapPartition e P) ↔ Q₁ P) :
    #{P : PartialFinpartition (Finset.univ : Finset (X × X)) | Q₁ P ∧ #P.parts = k} =
      #{P : PartialFinpartition (Finset.univ : Finset (Y × Y)) | Q₂ P ∧ #P.parts = k} := by
  have hinv : ∀ P, mapPartition e.symm (mapPartition e P) = P := fun P ↦ by
    rw [← mapPartition_trans]; exact PartialFinpartition.ext_parts fun B ↦ by simp [mapPartition]
  have hinv' : ∀ P, mapPartition e (mapPartition e.symm P) = P := fun P ↦ by
    rw [← mapPartition_trans]; exact PartialFinpartition.ext_parts fun B ↦ by simp [mapPartition]
  refine Finset.card_bij (fun P _ ↦ mapPartition e P) (fun P hP ↦ ?_)
    (fun P₁ _ P₂ _ h ↦ by have := congrArg (mapPartition e.symm) h; rwa [hinv, hinv] at this)
    (fun R hR ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢
    exact ⟨(hQ P).2 hP.1, (card_parts_mapPartition e P).trans hP.2⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hR
    refine ⟨mapPartition e.symm R, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_,
      (card_parts_mapPartition e.symm R).trans hR.2⟩, hinv' R⟩
    rw [← hQ, hinv']; exact hR.1

/-- Rank-stratified formula for `ThreeNilpSemigroup.r n` via rigid partial partitions. -/
theorem ThreeNilpSemigroup.r_eq_sum (n : ℕ) :
    Semigroup.ThreeNilpSemigroup.r n =
      ∑ r ∈ Finset.Icc 1 (n - 2),
        #{P : PartialFinpartition (Finset.univ : Finset (Fin r × Fin r)) |
          IsRigidPart P ∧ #P.parts = n - r - 1} * (n ! / r !) := by
  classical
  let e : {S : Semigroup.ThreeNilpSemigroup n // @IsRigid (Fin n) S.1} ≃
      {d : ThreeNilpPartRep n // IsRigidPart d.2.2.1.1} :=
    (Equiv.subtypeEquivRight threeNilpSemigroup_isRigid_iff_part).trans
      (Equiv.subtypeEquiv (threeNilpSemigroupEquiv n) fun _ ↦ Iff.rfl)
  rw [Semigroup.ThreeNilpSemigroup.r_def, Nat.card_congr e]
  refine card_threeNilpSemigroup_filter n (fun _ P ↦ IsRigidPart P)
    (fun r ↦ #{P : PartialFinpartition (Finset.univ : Finset (Fin r × Fin r)) |
      IsRigidPart P ∧ #P.parts = n - r - 1}) fun r X _ hXr ↦ ?_
  let eX : X ≃ Fin r := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hXr])
  exact card_filter_mapPartition eX (n - r - 1) IsRigidPart IsRigidPart
    (isRigidPart_mapPartition eX)

/-- Rank-stratified formula for `ThreeNilpSemigroup.s n` via semirigid partial partitions. -/
theorem ThreeNilpSemigroup.s_eq_sum (n : ℕ) :
    Semigroup.ThreeNilpSemigroup.s n =
      ∑ r ∈ Finset.Icc 1 (n - 2),
        #{P : PartialFinpartition (Finset.univ : Finset (Fin r × Fin r)) |
          IsSemirigidPart P ∧ #P.parts = n - r - 1} * (n ! / r !) := by
  classical
  let e : {S : Semigroup.ThreeNilpSemigroup n // @IsSemirigid (Fin n) S.1} ≃
      {d : ThreeNilpPartRep n // IsSemirigidPart d.2.2.1.1} :=
    (Equiv.subtypeEquivRight threeNilpSemigroup_isSemirigid_iff_part).trans
      (Equiv.subtypeEquiv (threeNilpSemigroupEquiv n) fun _ ↦ Iff.rfl)
  rw [Semigroup.ThreeNilpSemigroup.s_def, Nat.card_congr e]
  refine card_threeNilpSemigroup_filter n (fun _ P ↦ IsSemirigidPart P)
    (fun r ↦ #{P : PartialFinpartition (Finset.univ : Finset (Fin r × Fin r)) |
      IsSemirigidPart P ∧ #P.parts = n - r - 1}) fun r X _ hXr ↦ ?_
  let eX : X ≃ Fin r := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hXr])
  exact card_filter_mapPartition eX (n - r - 1) IsSemirigidPart IsSemirigidPart
    (isSemirigidPart_mapPartition eX)

private lemma isRigidClass_iff_isRigidOrbit {n : ℕ} (c : Semigroup.ThreeNilpSemigroup.IsoClass n) :
    Semigroup.ThreeNilpSemigroup.IsRigidClass c ↔
      IsRigidOrbit (isoClass_equiv_pOrbits n c).2 :=
  Semigroup.ThreeNilpSemigroup.isoClass_inductionOn c fun S ↦ by
    rw [Semigroup.ThreeNilpSemigroup.isRigidClass_mk, threeNilpSemigroup_isRigid_iff_part,
      isoClass_equiv_pOrbits_mk]
    unfold semigroupToPOrbit; dsimp only
    rw [isRigidOrbit_mk, isRigidPart_mapPartition]

private lemma isSemirigidClass_iff_isSemirigidOrbit {n : ℕ}
    (c : Semigroup.ThreeNilpSemigroup.IsoClass n) :
    Semigroup.ThreeNilpSemigroup.IsSemirigidClass c ↔
      IsSemirigidOrbit (isoClass_equiv_pOrbits n c).2 :=
  Semigroup.ThreeNilpSemigroup.isoClass_inductionOn c fun S ↦ by
    rw [Semigroup.ThreeNilpSemigroup.isSemirigidClass_mk, threeNilpSemigroup_isSemirigid_iff_part,
      isoClass_equiv_pOrbits_mk]
    unfold semigroupToPOrbit; dsimp only
    rw [isSemirigidOrbit_mk, isSemirigidPart_mapPartition]

private lemma card_isoClass_subtype_eq_sum (n : ℕ)
    (P : Semigroup.ThreeNilpSemigroup.IsoClass n → Prop)
    (Q : ∀ r : ℕ, Quotient (pOrbitSetoid (Fin r) (n - r - 1)) → Prop)
    (hPQ : ∀ c, P c ↔ Q (isoClass_equiv_pOrbits n c).1.1 (isoClass_equiv_pOrbits n c).2) :
    Nat.card {c : Semigroup.ThreeNilpSemigroup.IsoClass n // P c} =
      ∑ r ∈ Finset.Icc 1 (n - 2),
        Nat.card {q : Quotient (pOrbitSetoid (Fin r) (n - r - 1)) // Q r q} := by
  let e1 : {c // P c} ≃ {x : Σ r : Finset.Icc 1 (n - 2),
      Quotient (pOrbitSetoid (Fin r) (n - r - 1)) // Q x.1.1 x.2} :=
    (Equiv.subtypeEquivRight hPQ).trans
      (Equiv.subtypeEquiv (isoClass_equiv_pOrbits n) fun _ ↦ Iff.rfl)
  let e2 : {x : Σ r : Finset.Icc 1 (n - 2),
      Quotient (pOrbitSetoid (Fin r) (n - r - 1)) // Q x.1.1 x.2} ≃
      Σ r : Finset.Icc 1 (n - 2),
        {q : Quotient (pOrbitSetoid (Fin r) (n - r - 1)) // Q r q} :=
    ⟨fun x ↦ ⟨x.1.1, ⟨x.1.2, x.2⟩⟩, fun y ↦ ⟨⟨y.1, y.2.1⟩, y.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Nat.card_congr (e1.trans e2), Nat.card_sigma]
  exact Finset.sum_coe_sort (Finset.Icc 1 (n - 2))
    (fun r ↦ Nat.card {q : Quotient (pOrbitSetoid (Fin r) (n - r - 1)) // Q r q})

/-- Orbit-sum decomposition of `ThreeNilpSemigroup.rBar n` over rigid p-orbits. -/
theorem ThreeNilpSemigroup.rBar_eq_sum (n : ℕ) :
    Semigroup.ThreeNilpSemigroup.rBar n =
      ∑ r ∈ Finset.Icc 1 (n - 2),
        Nat.card {q : Quotient (pOrbitSetoid (Fin r) (n - r - 1)) // IsRigidOrbit q} :=
  (Semigroup.ThreeNilpSemigroup.rBar_def n).trans
    (card_isoClass_subtype_eq_sum n _ (fun _ q ↦ IsRigidOrbit q) isRigidClass_iff_isRigidOrbit)

/-- Orbit-sum decomposition of `ThreeNilpSemigroup.sBar n` over semirigid p-orbits. -/
theorem ThreeNilpSemigroup.sBar_eq_sum (n : ℕ) :
    Semigroup.ThreeNilpSemigroup.sBar n =
      ∑ r ∈ Finset.Icc 1 (n - 2),
        Nat.card {q : Quotient (pOrbitSetoid (Fin r) (n - r - 1)) // IsSemirigidOrbit q} :=
  (Semigroup.ThreeNilpSemigroup.sBar_def n).trans
    (card_isoClass_subtype_eq_sum n _ (fun _ q ↦ IsSemirigidOrbit q)
      isSemirigidClass_iff_isSemirigidOrbit)

/-- The discrete (singleton-block) partition of `X × X`, presenting the free $3$-nilpotent
semigroup $F_{|X|}$ of rank `|X|`. -/
@[expose] def discretePartition (X : Type*) [Fintype X] [DecidableEq X] :
    PartialFinpartition (Finset.univ : Finset (X × X)) where
  parts := (Finset.univ : Finset (X × X)).image fun p ↦ {p}
  supIndep := Finset.supIndep_iff_pairwiseDisjoint.2 fun B₁ hB₁ B₂ hB₂ hne ↦ by
    obtain ⟨p₁, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hB₁)
    obtain ⟨p₂, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hB₂)
    exact Finset.disjoint_singleton.2 fun hp ↦ hne (hp ▸ rfl)
  sup_le := Finset.subset_univ _
  bot_notMem := by
    rw [Finset.bot_eq_empty, Finset.mem_image]; rintro ⟨p, _, hp⟩
    exact Finset.singleton_ne_empty p hp

/-- Explicit separation witness (`Semirigid_rev1.tex`, lines 460–462): on the discrete
partition `discretePartition (Fin 2)` presenting $F_2$, the identity permutation `π = 1` acts
semirigidly (`IsActSemirigid 1 P`), even though `P` itself is not semirigid (`¬ IsSemirigidPart P`)
because `Equiv.swap 0 1` stabilizes `P` while permuting distinct singleton blocks. -/
theorem exists_actSemirigid_not_isSemirigidPart :
    let P := discretePartition (Fin 2)
    IsActSemirigid (1 : Equiv.Perm (Fin 2)) P ∧ ¬ IsSemirigidPart P ∧
      cAction (Fin 2) (Equiv.swap 0 1) • P = P ∧
      ¬ IsActSemirigid (Equiv.swap (0 : Fin 2) 1) P ∧
      ¬ IsSemirigid (presentationSemigroup P) := by
  dsimp only
  let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have h1 : IsActSemirigid (1 : Equiv.Perm (Fin 2)) (discretePartition (Fin 2)) := by
    rw [isActSemirigid_def, map_one]; exact PartialFinpartition.isBlockFixed_one _
  have hstab : cAction (Fin 2) σ • discretePartition (Fin 2) = discretePartition (Fin 2) := by
    refine PartialFinpartition.ext_parts fun B ↦ ?_
    change B ∈ (discretePartition (Fin 2)).parts.image (Finset.image (cAction (Fin 2) σ)) ↔
      B ∈ (discretePartition (Fin 2)).parts
    simp only [discretePartition, Finset.mem_image, Finset.mem_univ, true_and]; constructor
    · rintro ⟨_, ⟨p, rfl⟩, rfl⟩; exact ⟨cAction (Fin 2) σ p, Finset.image_singleton _ _⟩
    · rintro ⟨p, rfl⟩
      exact ⟨{(cAction (Fin 2) σ)⁻¹ p}, ⟨(cAction (Fin 2) σ)⁻¹ p, rfl⟩, by
        simp [Finset.image_singleton]⟩
  have hnot_act : ¬ IsActSemirigid σ (discretePartition (Fin 2)) := fun h ↦ by
    have heq := h _ (Finset.mem_image_of_mem _ (Finset.mem_univ ((0 : Fin 2), (0 : Fin 2))))
    rw [Finset.image_singleton] at heq; exact absurd heq (by decide)
  have hnot_semi : ¬ IsSemirigidPart (discretePartition (Fin 2)) := fun h ↦ hnot_act (h σ hstab)
  exact ⟨h1, hnot_semi, hstab, hnot_act,
    (isSemirigid_presentationSemigroup_iff (discretePartition (Fin 2))).not.2 hnot_semi⟩

end RigidityAndSemirigidity

/-! ### 4. Example 1 Continued (`\label{ex1-cont}`) -/

section Example1Continued

private lemma perm_finTwo_eq_one_or_swap (π : Equiv.Perm (Fin 2)) :
    π = 1 ∨ π = Equiv.swap 0 1 := by
  have hfin : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
  rcases hfin (π 0) with h0 | h0 <;> rcases hfin (π 1) with h1 | h1
  · exact absurd (π.injective (h0.trans h1.symm)) (by decide)
  · left; ext x; fin_cases x <;> simp [h0, h1]
  · right; ext x; fin_cases x <;> simp [h0, h1]
  · exact absurd (π.injective (h0.trans h1.symm)) (by decide)

private lemma isRigidPart_finTwo_iff
    (P : PartialFinpartition (Finset.univ : Finset (Fin 2 × Fin 2))) :
    IsRigidPart P ↔ cAction (Fin 2) (Equiv.swap 0 1) • P ≠ P := by
  rw [isRigidPart_iff]; refine ⟨fun h heq ↦ absurd (h _ heq) (by decide), fun h π hπ ↦ ?_⟩
  rcases perm_finTwo_eq_one_or_swap π with rfl | rfl
  · rfl
  · exact absurd hπ h

private lemma isSemirigidPart_finTwo_iff
    (P : PartialFinpartition (Finset.univ : Finset (Fin 2 × Fin 2))) :
    IsSemirigidPart P ↔
      (cAction (Fin 2) (Equiv.swap 0 1) • P = P →
        P.IsBlockFixed (cAction (Fin 2) (Equiv.swap 0 1))) := by
  rw [isSemirigidPart_iff]; refine ⟨fun h ↦ h _, fun h π hπ ↦ ?_⟩
  rcases perm_finTwo_eq_one_or_swap π with rfl | rfl
  · rw [isActSemirigid_def, map_one]; exact PartialFinpartition.isBlockFixed_one P
  · exact h hπ

private lemma cSwap_smul_ex1Partition_eq_iff (i j : Fin 15) :
    cAction (Fin 2) (Equiv.swap 0 1) • ex1Partition i = ex1Partition j ↔
      (ex1Block i).image (cAction (Fin 2) (Equiv.swap 0 1)) = ex1Block j := by
  rw [PartialFinpartition.parts_injective.eq_iff.symm, PartialFinpartition.smul_parts,
    ex1Partition_parts, ex1Partition_parts, Finset.image_singleton, Finset.singleton_inj]

private lemma isRigidPart_ex1Partition_iff (i : Fin 15) :
    IsRigidPart (ex1Partition i) ↔ i ∉ ({4, 9, 14} : Finset (Fin 15)) := by
  rw [isRigidPart_finTwo_iff, ne_eq, cSwap_smul_ex1Partition_eq_iff]; fin_cases i <;> decide

private lemma isActSemirigid_swap_ex1Partition_of_mem {i : Fin 15}
    (hi : i ∈ ({4, 9, 14} : Finset (Fin 15))) :
    IsActSemirigid (Equiv.swap (0 : Fin 2) 1) (ex1Partition i) := by
  rw [isActSemirigid_iff, ex1Partition_parts]
  intro B hB; rw [Finset.mem_singleton.1 hB]; fin_cases i <;> revert hi <;> decide

private lemma isSemirigidPart_ex1Partition (i : Fin 15) : IsSemirigidPart (ex1Partition i) := by
  rw [isSemirigidPart_finTwo_iff, cSwap_smul_ex1Partition_eq_iff,
    PartialFinpartition.isBlockFixed_iff, ex1Partition_parts]
  intro h B hB; rwa [Finset.mem_singleton.1 hB]

private def ex1RepOf : Fin 15 → Fin 9
  | ⟨0, _⟩  => 0 | ⟨1, _⟩  => 0 | ⟨2, _⟩  => 1 | ⟨3, _⟩  => 1 | ⟨4, _⟩  => 2
  | ⟨5, _⟩  => 3 | ⟨6, _⟩  => 3 | ⟨7, _⟩  => 4 | ⟨8, _⟩  => 4 | ⟨9, _⟩  => 5
  | ⟨10, _⟩ => 6 | ⟨11, _⟩ => 6 | ⟨12, _⟩ => 7 | ⟨13, _⟩ => 7 | ⟨14, _⟩ => 8

private lemma ex1Partition_sameOrbit_ex1RepOf (i : Fin 15) :
    ∃ π : Equiv.Perm (Fin 2),
      cAction (Fin 2) π • ex1Partition i = ex1Partition (ex1Rep (ex1RepOf i)) := by
  have h1 : ∀ (a : Fin 15) (b : Fin 9), ex1RepOf a = b →
      (ex1Block a).image (cAction (Fin 2) 1) = ex1Block (ex1Rep b) ∨
        (ex1Block a).image (cAction (Fin 2) (Equiv.swap 0 1)) = ex1Block (ex1Rep b) := by
    intro a b hab; subst hab; fin_cases a <;> decide
  rcases h1 i (ex1RepOf i) rfl with h | h <;>
    exact ⟨_, PartialFinpartition.parts_injective (by
      rw [PartialFinpartition.smul_parts, ex1Partition_parts, ex1Partition_parts,
        Finset.image_singleton, h])⟩

private noncomputable def finNineEquivPOrbitFour :
    Fin 9 ≃ Quotient (pOrbitSetoid (Fin 2) (4 - 2 - 1)) :=
  let f : Fin 9 → Quotient (pOrbitSetoid (Fin 2) (4 - 2 - 1)) := fun k ↦
    Quotient.mk (pOrbitSetoid (Fin 2) (4 - 2 - 1))
      ⟨ex1Partition (ex1Rep k), by rw [ex1Partition_parts, Finset.card_singleton]⟩
  Equiv.ofBijective f
    ⟨fun a b hab ↦ by
      rw [quotient_pOrbitSetoid_mk_eq_iff, ← presentationSemigroup_mulEquiv_iff_sameOrbit] at hab
      by_contra hne; exact ex1_orderFour_classification.2.1 a b hne hab,
     fun q ↦ by
      induction q using Quotient.inductionOn with | h P =>
      obtain ⟨i, hi⟩ := (mem_range_ex1Partition_iff P.1).1 P.2
      obtain ⟨π, hπ⟩ := ex1Partition_sameOrbit_ex1RepOf i
      refine ⟨ex1RepOf i, quotient_pOrbitSetoid_mk_eq_iff.2 ⟨π⁻¹, ?_⟩⟩
      change cAction (Fin 2) π⁻¹ • ex1Partition (ex1Rep (ex1RepOf i)) = P.1
      rw [← hπ, ← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul, hi]⟩

private lemma ex1_rank1_empty :
    IsEmpty {P : PartialFinpartition (Finset.univ : Finset (Fin 1 × Fin 1)) //
      #P.parts = 4 - 1 - 1} := ⟨fun P ↦ by
  have hle := P.1.card_parts_le_card
  have hc : #(Finset.univ : Finset (Fin 1 × Fin 1)) = 1 := by decide
  have := P.2; omega⟩

private lemma ex1_filter1_empty
    (Q : PartialFinpartition (Finset.univ : Finset (Fin 1 × Fin 1)) → Prop) [DecidablePred Q] :
    #{P : PartialFinpartition (Finset.univ : Finset (Fin 1 × Fin 1)) |
      Q P ∧ #P.parts = 4 - 1 - 1} = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro P _ h; exact ex1_rank1_empty.false ⟨P, h.2⟩

private lemma ex1_orbit1_empty_card (Q : Quotient (pOrbitSetoid (Fin 1) (4 - 1 - 1)) → Prop) :
    Nat.card {q : Quotient (pOrbitSetoid (Fin 1) (4 - 1 - 1)) // Q q} = 0 := by
  have : IsEmpty {q : Quotient (pOrbitSetoid (Fin 1) (4 - 1 - 1)) // Q q} :=
    ⟨fun q ↦ Quotient.inductionOn q.1 ex1_rank1_empty.false⟩
  exact Nat.card_of_isEmpty

private lemma sum_Icc_four_congr (f : ℕ → ℕ) {a b : ℕ} (h1 : f 1 = a) (h2 : f 2 = b) :
    ∑ r ∈ Finset.Icc 1 (4 - 2), f r * (4 ! / r !) = a * 24 + b * 12 := by
  have hs : ∀ r ∈ Finset.Icc 1 (4 - 2),
      f r * (4 ! / r !) = (if r = 1 then a else b) * (4 ! / r !) := fun r hr ↦ by
    have hmem : r = 1 ∨ r = 2 := by rw [Finset.mem_Icc] at hr; omega
    rcases hmem with rfl | rfl
    · rw [h1]; simp
    · rw [h2]; simp
  rw [Finset.sum_congr rfl hs, show Finset.Icc 1 (4 - 2) = {1, 2} by decide,
    Finset.sum_pair (by decide)]
  norm_num [Nat.factorial]

private lemma ex1_r_four : Semigroup.ThreeNilpSemigroup.r 4 = 144 := by
  have hr2 : #{P : PartialFinpartition (Finset.univ : Finset (Fin 2 × Fin 2)) |
      IsRigidPart P ∧ #P.parts = 4 - 2 - 1} = 12 := by
    have hbij : #{i : Fin 15 | i ∉ ({4, 9, 14} : Finset (Fin 15))} =
        #{P : PartialFinpartition (Finset.univ : Finset (Fin 2 × Fin 2)) |
          IsRigidPart P ∧ #P.parts = 4 - 2 - 1} := by
      refine Finset.card_bij (fun i _ ↦ ex1Partition i) (fun i hi ↦ ?_)
        (fun _ _ _ _ h ↦ ex1Partition_injective h) (fun P hP ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact ⟨(isRigidPart_ex1Partition_iff i).2 hi,
          by rw [ex1Partition_parts, Finset.card_singleton]⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP
        obtain ⟨i, rfl⟩ := (mem_range_ex1Partition_iff P).1 hP.2
        exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _,
          (isRigidPart_ex1Partition_iff i).1 hP.1⟩, rfl⟩
    exact hbij.symm.trans (by decide)
  rw [ThreeNilpSemigroup.r_eq_sum 4, sum_Icc_four_congr (fun r ↦
    #{P : PartialFinpartition (Finset.univ : Finset (Fin r × Fin r)) |
      IsRigidPart P ∧ #P.parts = 4 - r - 1}) (ex1_filter1_empty IsRigidPart) hr2]

private lemma ex1_s_four : Semigroup.ThreeNilpSemigroup.s 4 = 180 := by
  have hs2 : #{P : PartialFinpartition (Finset.univ : Finset (Fin 2 × Fin 2)) |
      IsSemirigidPart P ∧ #P.parts = 4 - 2 - 1} = 15 := by
    have heq : (Finset.univ.filter fun
        P : PartialFinpartition (Finset.univ : Finset (Fin 2 × Fin 2)) ↦
        IsSemirigidPart P ∧ #P.parts = 4 - 2 - 1) =
        (Finset.univ.filter fun P ↦ #P.parts = 1) := by
      ext P; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
      obtain ⟨i, rfl⟩ := (mem_range_ex1Partition_iff P).1 h
      exact isSemirigidPart_ex1Partition i
    rw [heq, card_rankOne_finTwo_eq_fifteen]
  rw [ThreeNilpSemigroup.s_eq_sum 4, sum_Icc_four_congr (fun r ↦
    #{P : PartialFinpartition (Finset.univ : Finset (Fin r × Fin r)) |
      IsSemirigidPart P ∧ #P.parts = 4 - r - 1}) (ex1_filter1_empty IsSemirigidPart) hs2]

private lemma ex1_rBar_four : Semigroup.ThreeNilpSemigroup.rBar 4 = 6 := by
  let eR : {k : Fin 9 // k ∉ ({2, 5, 8} : Finset (Fin 9))} ≃
      {q : Quotient (pOrbitSetoid (Fin 2) (4 - 2 - 1)) // IsRigidOrbit q} :=
    Equiv.subtypeEquiv finNineEquivPOrbitFour fun k ↦ by
      change k ∉ ({2, 5, 8} : Finset (Fin 9)) ↔
        IsRigidOrbit (Quotient.mk (pOrbitSetoid (Fin 2) (4 - 2 - 1))
          ⟨ex1Partition (ex1Rep k), by rw [ex1Partition_parts, Finset.card_singleton]⟩)
      rw [isRigidOrbit_mk, isRigidPart_ex1Partition_iff]
      revert k; decide
  have hr2 : Nat.card {q : Quotient (pOrbitSetoid (Fin 2) (4 - 2 - 1)) // IsRigidOrbit q} = 6 := by
    rw [← Nat.card_congr eR, Nat.card_eq_fintype_card]; decide
  rw [ThreeNilpSemigroup.rBar_eq_sum 4, show Finset.Icc 1 (4 - 2) = {1, 2} by decide,
    Finset.sum_pair (by decide), ex1_orbit1_empty_card IsRigidOrbit, hr2]

private lemma ex1_sBar_four : Semigroup.ThreeNilpSemigroup.sBar 4 = 9 := by
  let eS : Fin 9 ≃ {q : Quotient (pOrbitSetoid (Fin 2) (4 - 2 - 1)) // IsSemirigidOrbit q} :=
    (Equiv.subtypeUnivEquiv fun k ↦ by
      show IsSemirigidOrbit (finNineEquivPOrbitFour k)
      change IsSemirigidOrbit (Quotient.mk (pOrbitSetoid (Fin 2) (4 - 2 - 1))
        ⟨ex1Partition (ex1Rep k), by rw [ex1Partition_parts, Finset.card_singleton]⟩)
      rw [isSemirigidOrbit_mk]; exact isSemirigidPart_ex1Partition _).symm.trans
      (Equiv.subtypeEquiv finNineEquivPOrbitFour fun _ ↦ Iff.rfl)
  have hs2 : Nat.card {q : Quotient (pOrbitSetoid (Fin 2) (4 - 2 - 1)) //
      IsSemirigidOrbit q} = 9 := by
    rw [← Nat.card_congr eS, Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [ThreeNilpSemigroup.sBar_eq_sum 4, show Finset.Icc 1 (4 - 2) = {1, 2} by decide,
    Finset.sum_pair (by decide), ex1_orbit1_empty_card IsSemirigidOrbit, hs2]

/-- **Example 1 continued (`\label{ex1-cont}`, lines 448–450)**: Among the `15` rank-1
presentations `ex1Partition` of order `4`, the three cases `4, 9, 14` (`(v)`, `(x)`, `(xv)`) are
non-rigid yet semirigid (the transposition `Equiv.swap 0 1` fixes their unique block), while the
remaining `12` cases are rigid. Consequently `r 4 = 144`, `s 4 = 180 = t 4`, `rBar 4 = 6`, and
`sBar 4 = 9 = tBar 4`. -/
theorem ex1_orderFour_semirigidity :
    (∀ i ∈ ({4, 9, 14} : Finset (Fin 15)),
      IsActSemirigid (Equiv.swap (0 : Fin 2) 1) (ex1Partition i) ∧
        ¬ IsRigidPart (ex1Partition i) ∧
        ¬ IsRigid (presentationSemigroup (ex1Partition i)) ∧
        IsSemirigidPart (ex1Partition i) ∧
        IsSemirigid (presentationSemigroup (ex1Partition i))) ∧
      (∀ i : Fin 15, i ∉ ({4, 9, 14} : Finset (Fin 15)) →
        IsRigidPart (ex1Partition i) ∧ IsRigid (presentationSemigroup (ex1Partition i))) ∧
      Semigroup.ThreeNilpSemigroup.r 4 = 144 ∧
      Semigroup.ThreeNilpSemigroup.s 4 = 180 ∧
      Semigroup.ThreeNilpSemigroup.t 4 = 180 ∧
      Semigroup.ThreeNilpSemigroup.rBar 4 = 6 ∧
      Semigroup.ThreeNilpSemigroup.sBar 4 = 9 ∧
      Semigroup.ThreeNilpSemigroup.tBar 4 = 9 := by
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, ex1_r_four, ex1_s_four,
    ex1_lemma1_lemma2_evaluations.2.2.1, ex1_rBar_four, ex1_sBar_four, ex1_orderFour_counts.1⟩
  · have hnr : ¬ IsRigidPart (ex1Partition i) := by
      rw [isRigidPart_ex1Partition_iff]; exact not_not.2 hi
    exact ⟨isActSemirigid_swap_ex1Partition_of_mem hi, hnr,
      (isRigid_presentationSemigroup_iff _).not.2 hnr, isSemirigidPart_ex1Partition i,
      (isSemirigid_presentationSemigroup_iff _).2 (isSemirigidPart_ex1Partition i)⟩
  · have hr := (isRigidPart_ex1Partition_iff i).2 hi
    exact ⟨hr, (isRigid_presentationSemigroup_iff (ex1Partition i)).2 hr⟩

end Example1Continued

end Papers.arxiv_2411_00466

end
