module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gianira N. Alfarano, Eimear Byrne, Andrew
   Fulcher, "The Free Product of $q$-Matroids", arXiv:2412.13025,
   https://arxiv.org/abs/2412.13025, DOI: https://doi.org/10.37236/13647. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_13025.UniqueFactorization

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Primary Factorization and Unique Irreducible Factorization

This module formalizes the core structure theorems of Section 4.2 of Alfarano, Byrne, and Fulcher
(*The Free Product of $q$-Matroids*, `arXiv:2412.13025`):

- Definition 4.32: primary factors and the primary factorization of a $q$-matroid, together with
  the correspondence between free-separator chains and $k$-fold free products.
- Theorem 4.33 (`thm:unique_prim_factorisation`): uniqueness of the primary flag and primary
  factorization.
- Corollary 4.34 (uniqueness): uniqueness of the factorization into free-irreducible $q$-matroids.

Existence of irreducible factorizations, cancellation, supermultiplicativity of isomorphism
classes, and the Vámos $q$-matroid are formalized in `FactorizationCorollaries`.

All proofs use only standard Lean axioms.
-/

namespace Papers.arxiv_2412_13025

public section

noncomputable section

universe u v

/-! ### 0. Auxiliary Linear-Algebraic, Minor, and Chain Helpers -/

section Helpers

variable {F : Type*} [Field F]

private def minorEquivOfSubmoduleEquiv {E₁ E₂ : Type*}
    [AddCommGroup E₁] [Module F E₁] [FiniteDimensional F E₁]
    [AddCommGroup E₂] [Module F E₂] [FiniteDimensional F E₂]
    {M₁ : QMatroid F E₁} {M₂ : QMatroid F E₂}
    {A₁ B₁ : Submodule F E₁} {A₂ B₂ : Submodule F E₂}
    (eB : B₁ ≃ₗ[F] B₂)
    (hmapA : (A₁.comap B₁.subtype).map eB.toLinearMap = A₂.comap B₂.subtype)
    (hrkInf : M₂.rk (A₂ ⊓ B₂) = M₁.rk (A₁ ⊓ B₁))
    (hrkMap : ∀ S : Submodule F B₁,
      M₂.rk ((S.map eB.toLinearMap).map B₂.subtype) = M₁.rk (S.map B₁.subtype)) :
    (minor M₁ A₁ B₁).Equiv (minor M₂ A₂ B₂) := by
  let eQ := Submodule.Quotient.equiv (A₁.comap B₁.subtype) (A₂.comap B₂.subtype) eB hmapA
  refine { toLinearEquiv := eQ, map_rk' := fun U ↦ ?_ }
  rw [minor_rk_apply, minor_rk_apply, hrkInf]
  have hcomap : (U.map eQ.toLinearMap).comap (A₂.comap B₂.subtype).mkQ =
      (U.comap (A₁.comap B₁.subtype).mkQ).map eB.toLinearMap := by
    ext y
    simp only [Submodule.mem_comap, Submodule.mem_map, Submodule.mkQ_apply, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨q, hqU, hq⟩
      refine ⟨eB.symm y, ?_, eB.apply_symm_apply y⟩
      have heq : eQ (Submodule.Quotient.mk (eB.symm y)) = Submodule.Quotient.mk y := by
        change Submodule.Quotient.mk (eB (eB.symm y)) = Submodule.Quotient.mk y
        rw [eB.apply_symm_apply]
      exact eQ.injective (heq.trans hq.symm) ▸ hqU
    · rintro ⟨x, hxU, rfl⟩; exact ⟨Submodule.Quotient.mk x, hxU, rfl⟩
  rw [hcomap, hrkMap]

private def minorCongrEquiv {E E' : Type*} [AddCommGroup E] [Module F E] [FiniteDimensional F E]
    [AddCommGroup E'] [Module F E'] [FiniteDimensional F E']
    {M : QMatroid F E} {N : QMatroid F E'} (e : M.Equiv N) {A B : Submodule F E} (hAB : A ≤ B) :
    (minor M A B).Equiv
      (minor N (A.map e.toLinearEquiv.toLinearMap) (B.map e.toLinearEquiv.toLinearMap)) := by
  let eB := Submodule.equivMapOfInjective e.toLinearEquiv.toLinearMap e.toLinearEquiv.injective B
  refine minorEquivOfSubmoduleEquiv eB ?_
    (by rw [inf_eq_left.mpr hAB, inf_eq_left.mpr (Submodule.map_mono hAB), e.map_rk A])
    (fun S ↦ ?_)
  · ext ⟨y, hyB⟩
    simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.subtype_apply,
      LinearEquiv.coe_coe]
    exact ⟨fun ⟨⟨x, _⟩, hxA, hxy⟩ ↦ ⟨x, hxA, congrArg Subtype.val hxy⟩,
      fun ⟨x, hxA, hxy⟩ ↦ ⟨⟨x, hAB hxA⟩, hxA, Subtype.ext hxy⟩⟩
  · have hmap : (S.map eB.toLinearMap).map (B.map e.toLinearEquiv.toLinearMap).subtype =
        (S.map B.subtype).map e.toLinearEquiv.toLinearMap := by
      ext y; simp only [Submodule.mem_map, Submodule.subtype_apply, LinearEquiv.coe_coe]
      constructor
      · rintro ⟨_, ⟨⟨x, hxB⟩, hxS, rfl⟩, rfl⟩; exact ⟨x, ⟨⟨x, hxB⟩, hxS, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨⟨x, hxB⟩, hxS, rfl⟩, rfl⟩; exact ⟨eB ⟨x, hxB⟩, ⟨⟨x, hxB⟩, hxS, rfl⟩, rfl⟩
    rw [hmap, e.map_rk]

private def minorRestrictEquiv {E : Type*} [AddCommGroup E] [Module F E] [FiniteDimensional F E]
    (M : QMatroid F E) {A B C : Submodule F E} (hBC : B ≤ C) :
    (minor (M.restrict C) (A.comap C.subtype) (B.comap C.subtype)).Equiv (minor M A B) := by
  let eB : ↥(B.comap C.subtype) ≃ₗ[F] B :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩, invFun := fun x ↦ ⟨⟨x.1, hBC x.2⟩, x.2⟩,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  refine minorEquivOfSubmoduleEquiv eB ?_ ?_ ?_
  · ext ⟨x, hxB⟩
    simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.subtype_apply, LinearEquiv.coe_coe]
    refine ⟨fun ⟨⟨⟨u, _⟩, _⟩, huA, hux⟩ ↦ ?_, fun hxA ↦ ⟨⟨⟨x, hBC hxB⟩, hxB⟩, hxA, rfl⟩⟩
    exact (show u = x from congrArg Subtype.val hux) ▸ huA
  · rw [QMatroid.restrict_rk_apply]; congr 1; ext x
    simp only [Submodule.mem_map, Submodule.mem_inf, Submodule.mem_comap, Submodule.subtype_apply]
    exact ⟨fun ⟨hxA, hxB⟩ ↦ ⟨⟨x, hBC hxB⟩, ⟨hxA, hxB⟩, rfl⟩,
      fun ⟨⟨_, _⟩, ⟨huA, huB⟩, hux⟩ ↦ hux ▸ ⟨huA, huB⟩⟩
  · intro S; rw [QMatroid.restrict_rk_apply]; congr 1; ext x
    simp only [Submodule.mem_map, Submodule.subtype_apply, LinearEquiv.coe_coe]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨⟨⟨u, hC⟩, hB⟩, hS, rfl⟩, rfl⟩; exact ⟨⟨u, hC⟩, ⟨⟨⟨u, hC⟩, hB⟩, hS, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨⟨⟨u, hC⟩, hB⟩, hS, rfl⟩, rfl⟩; exact ⟨⟨u, hB⟩, ⟨⟨⟨u, hC⟩, hB⟩, hS, rfl⟩, rfl⟩

private def minorTopEquivContract {E : Type*} [AddCommGroup E] [Module F E]
    [FiniteDimensional F E] (M : QMatroid F E) (A : Submodule F E) :
    (minor M A ⊤).Equiv (M.contract A) := by
  have hmapA : (A.comap (⊤ : Submodule F E).subtype).map Submodule.topEquiv.toLinearMap = A := by
    ext x; simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.subtype_apply,
      LinearEquiv.coe_coe, Submodule.topEquiv_apply]
    exact ⟨fun ⟨⟨_, _⟩, hu, hux⟩ ↦ hux ▸ hu, fun hx ↦ ⟨⟨x, trivial⟩, hx, rfl⟩⟩
  let eQ := Submodule.Quotient.equiv _ _ Submodule.topEquiv hmapA
  refine { toLinearEquiv := eQ, map_rk' := fun U ↦ ?_ }
  rw [minor_rk_apply, QMatroid.contract_rk_apply, inf_top_eq]
  congr 2; ext x
  simp only [Submodule.mem_comap, Submodule.mem_map, Submodule.subtype_apply,
    Submodule.mkQ_apply, LinearEquiv.coe_coe]
  exact ⟨fun ⟨q, hqU, hq⟩ ↦ ⟨⟨x, trivial⟩,
      eQ.injective ((rfl : eQ (Submodule.Quotient.mk ⟨x, trivial⟩) =
        Submodule.Quotient.mk x).trans hq.symm) ▸ hqU, rfl⟩,
    by rintro ⟨⟨v, _⟩, hvU, rfl⟩; exact ⟨Submodule.Quotient.mk ⟨v, trivial⟩, hvU, rfl⟩⟩

private def minorBotEquivRestrict {E : Type*} [AddCommGroup E] [Module F E]
    [FiniteDimensional F E] (M : QMatroid F E) (B : Submodule F E) :
    (minor M ⊥ B).Equiv (M.restrict B) := by
  let eQ := Submodule.quotEquivOfEqBot ((⊥ : Submodule F E).comap B.subtype)
    (by ext ⟨x, hx⟩; simp)
  refine { toLinearEquiv := eQ, map_rk' := fun U ↦ ?_ }
  rw [minor_rk_apply, QMatroid.restrict_rk_apply, bot_inf_eq, QMatroid.rk_bot, Nat.sub_zero]
  congr 1; ext x
  simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.subtype_apply, Submodule.mkQ_apply,
    LinearEquiv.coe_coe]
  exact ⟨fun ⟨⟨u, huB⟩, ⟨q, hqU, hq⟩, hux⟩ ↦ ⟨⟨u, huB⟩,
      eQ.injective ((rfl : eQ (Submodule.Quotient.mk ⟨u, huB⟩) = ⟨u, huB⟩).trans hq.symm) ▸ hqU,
      hux⟩,
    fun ⟨⟨u, huB⟩, huU, hux⟩ ↦ ⟨⟨u, huB⟩, ⟨Submodule.Quotient.mk ⟨u, huB⟩, huU, rfl⟩, hux⟩⟩

private def minorRestrictIntervalEquiv {E : Type*} [AddCommGroup E] [Module F E]
    [FiniteDimensional F E] (M : QMatroid F E) {A B C : Submodule F E}
    (hAB : A ≤ B) (hBC : B ≤ C) :
    (minor M A B).Equiv
      ((minor M A C).restrict ((B.comap C.subtype).map (A.comap C.subtype).mkQ)) := by
  set B' : Submodule F (↥C ⧸ A.comap C.subtype) := (B.comap C.subtype).map (A.comap C.subtype).mkQ
  let g : B →ₗ[F] B' :=
    { toFun := fun x ↦ ⟨(A.comap C.subtype).mkQ ⟨x.1, hBC x.2⟩, ⟨⟨x.1, hBC x.2⟩, x.2, rfl⟩⟩
      map_add' := fun x y ↦
        Subtype.ext ((A.comap C.subtype).mkQ.map_add ⟨x.1, hBC x.2⟩ ⟨y.1, hBC y.2⟩)
      map_smul' := fun c x ↦ Subtype.ext ((A.comap C.subtype).mkQ.map_smul c ⟨x.1, hBC x.2⟩) }
  let f : (↥B ⧸ A.comap B.subtype) →ₗ[F] B' :=
    (A.comap B.subtype).liftQ g fun x hxA ↦ Subtype.ext <| by
      change Submodule.Quotient.mk (p := A.comap C.subtype) ⟨x.1, hBC x.2⟩ = 0
      exact (Submodule.Quotient.mk_eq_zero (A.comap C.subtype)).mpr (show x.1 ∈ A from hxA)
  have hf_bij : Function.Bijective f := by
    refine ⟨fun q₁ q₂ hq ↦ ?_, ?_⟩
    · rcases Submodule.Quotient.mk_surjective _ q₁ with ⟨⟨x₁, hx₁⟩, rfl⟩
      rcases Submodule.Quotient.mk_surjective _ q₂ with ⟨⟨x₂, hx₂⟩, rfl⟩
      have hmk : Submodule.Quotient.mk (p := A.comap C.subtype) ⟨x₁, hBC hx₁⟩ =
          Submodule.Quotient.mk ⟨x₂, hBC hx₂⟩ := congrArg Subtype.val hq
      have hsub : (⟨x₁, hBC hx₁⟩ : C) - ⟨x₂, hBC hx₂⟩ ∈ A.comap C.subtype :=
        (Submodule.Quotient.eq (A.comap C.subtype)).mp hmk
      exact (Submodule.Quotient.eq (A.comap B.subtype)).mpr (show x₁ - x₂ ∈ A from hsub)
    · rintro ⟨q, ⟨⟨x, hxC⟩, hxB, rfl⟩⟩; exact ⟨Submodule.Quotient.mk ⟨x, hxB⟩, rfl⟩
  let e : (↥B ⧸ A.comap B.subtype) ≃ₗ[F] B' := LinearEquiv.ofBijective f hf_bij
  refine { toLinearEquiv := e, map_rk' := fun U ↦ ?_ }
  rw [QMatroid.restrict_rk_apply, minor_rk_apply, minor_rk_apply, inf_eq_left.mpr hAB,
    inf_eq_left.mpr (hAB.trans hBC)]
  congr 2; ext x
  simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.subtype_apply, Submodule.mkQ_apply,
    LinearEquiv.coe_coe]
  constructor
  · rintro ⟨⟨y, hyC⟩, ⟨⟨q, hqB'⟩, ⟨u, huU, hue⟩, hqq⟩, rfl⟩
    rcases Submodule.Quotient.mk_surjective _ u with ⟨⟨z, hzB⟩, rfl⟩
    have hmk : Submodule.Quotient.mk (p := A.comap C.subtype) ⟨z, hBC hzB⟩ =
        Submodule.Quotient.mk ⟨y, hyC⟩ := (congrArg Subtype.val hue).trans hqq
    have hsub : (⟨z, hBC hzB⟩ : C) - ⟨y, hyC⟩ ∈ A.comap C.subtype :=
      (Submodule.Quotient.eq (A.comap C.subtype)).mp hmk
    change z - y ∈ A at hsub
    have hyB : y ∈ B := by simpa using sub_mem hzB (hAB hsub)
    refine ⟨⟨y, hyB⟩, ?_, rfl⟩
    have hmkB : Submodule.Quotient.mk (p := A.comap B.subtype) ⟨y, hyB⟩ =
        Submodule.Quotient.mk ⟨z, hzB⟩ :=
      (Submodule.Quotient.eq (A.comap B.subtype)).mpr (by
        change y - z ∈ A
        exact neg_mem_iff.mp (by simpa [sub_eq_add_neg, add_comm] using hsub))
    exact hmkB.symm ▸ huU
  · rintro ⟨⟨y, hyB⟩, hyU, rfl⟩
    refine ⟨⟨y, hBC hyB⟩, ⟨e (Submodule.Quotient.mk ⟨y, hyB⟩), ⟨_, hyU, rfl⟩, rfl⟩, rfl⟩

private def minorContractIntervalEquiv {E : Type*} [AddCommGroup E] [Module F E]
    [FiniteDimensional F E] (M : QMatroid F E) {A B C : Submodule F E}
    (hAB : A ≤ B) (hBC : B ≤ C) :
    ((minor M A C).contract ((B.comap C.subtype).map (A.comap C.subtype).mkQ)).Equiv
      (minor M B C) := by
  set A_C := A.comap C.subtype
  set B_C := B.comap C.subtype
  have hAC_le_BC : A_C ≤ B_C := Submodule.comap_mono hAB
  let e := Submodule.quotientQuotientEquivQuotient A_C B_C hAC_le_BC
  refine { toLinearEquiv := e, map_rk' := fun U ↦ ?_ }
  rw [QMatroid.contract_rk_apply, minor_rk_apply, minor_rk_apply, minor_rk_apply,
    inf_eq_left.mpr hBC, inf_eq_left.mpr (hAB.trans hBC)]
  have hB_map : ((B_C.map A_C.mkQ).comap A_C.mkQ).map C.subtype = B := by
    rw [Submodule.comap_map_mkQ, sup_eq_right.mpr hAC_le_BC, Submodule.map_comap_eq,
      Submodule.range_subtype, inf_eq_right.mpr hBC]
  have hU_map : ((U.map e.toLinearMap).comap B_C.mkQ).map C.subtype =
      ((U.comap (B_C.map A_C.mkQ).mkQ).comap A_C.mkQ).map C.subtype := by
    congr 1; ext x
    simp only [Submodule.mem_comap, Submodule.mem_map, Submodule.mkQ_apply, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨q, hqU, hq⟩
      have heq : e (Submodule.Quotient.mk (Submodule.Quotient.mk x)) =
          Submodule.Quotient.mk x := rfl
      exact e.injective (heq.trans hq.symm) ▸ hqU
    · intro hxU; exact ⟨Submodule.Quotient.mk (Submodule.Quotient.mk x), hxU, rfl⟩
  have hB_le_U : B ≤ ((U.comap (B_C.map A_C.mkQ).mkQ).comap A_C.mkQ).map C.subtype := by
    intro x hxB
    refine ⟨⟨x, hBC hxB⟩, ?_, rfl⟩
    change Submodule.Quotient.mk (p := B_C.map A_C.mkQ) (A_C.mkQ ⟨x, hBC hxB⟩) ∈ U
    rw [(Submodule.Quotient.mk_eq_zero (B_C.map A_C.mkQ)).mpr ⟨⟨x, hBC hxB⟩, hxB, rfl⟩]
    exact U.zero_mem
  rw [hB_map, hU_map]
  have h1 := M.rk_mono hAB
  have h2 := M.rk_mono hB_le_U
  dsimp only [A_C, B_C] at h2 ⊢
  omega

/-- For free separators `A ≤ B ≤ C` of `M`, `M[A, C] ≅ M[A, B] □ M[B, C]`. -/
theorem minor_isEquiv_freeProduct_of_isFreeSeparator {E : Type*} [AddCommGroup E] [Module F E]
    [FiniteDimensional F E] {M : QMatroid F E} {A B C : Submodule F E}
    (hA : IsFreeSeparator M A) (hB : IsFreeSeparator M B) (hC : IsFreeSeparator M C)
    (hAB : A ≤ B) (hBC : B ≤ C) :
    (minor M A C).IsEquiv (freeProduct (minor M A B) (minor M B C)) := by
  have hB' : IsFreeSeparator (minor M A C) ((B.comap C.subtype).map (A.comap C.subtype).mkQ) :=
    (minor_isFreeSeparator_iff hA hC hAB hBC).mpr hB
  exact (isEquiv_freeProduct_restrict_contract_of_isFreeSeparator hB').trans
    (freeProduct_congr_isEquiv ⟨(minorRestrictIntervalEquiv M hAB hBC).symm⟩
      ⟨minorContractIntervalEquiv M hAB hBC⟩)

private lemma equiv_subsingleton {E₁ E₂ : Type*}
    [AddCommGroup E₁] [Module F E₁] [FiniteDimensional F E₁] [Subsingleton E₁]
    [AddCommGroup E₂] [Module F E₂] [FiniteDimensional F E₂] [Subsingleton E₂]
    (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂) : M₁.IsEquiv M₂ :=
  ⟨{ toLinearEquiv :=
      { toFun := fun _ ↦ 0, invFun := fun _ ↦ 0, map_add' := fun _ _ ↦ by simp,
        map_smul' := fun _ _ ↦ by simp, left_inv := fun _ ↦ Subsingleton.elim _ _,
        right_inv := fun _ ↦ Subsingleton.elim _ _ }
     map_rk' := fun V ↦ by
      rw [Subsingleton.elim V ⊥, Submodule.map_bot, QMatroid.rk_bot, QMatroid.rk_bot] }⟩

private lemma freeProduct_isFreeSeparator_prod_bot_of_isFreeSeparator {E₁ E₂ : Type*}
    [AddCommGroup E₁] [Module F E₁] [FiniteDimensional F E₁]
    [AddCommGroup E₂] [Module F E₂] [FiniteDimensional F E₂]
    {M₁ : QMatroid F E₁} {M₂ : QMatroid F E₂} {A : Submodule F E₁} (hA : IsFreeSeparator M₁ A) :
    IsFreeSeparator (freeProduct M₁ M₂) (A.prod (⊥ : Submodule F E₂)) := by
  rw [isFreeSeparator_def] at hA ⊢; intro Z hZ
  rw [freeProduct_isCyclicFlat_iff, mem_freeProductCyclicFlatsBase_iff] at hZ
  rcases hZ with (⟨Z₁, hZ₁, _, rfl⟩ | ⟨Z₂, _, _, rfl⟩) | ⟨rfl, _, _⟩
  · exact (hA Z₁ hZ₁).imp (fun h ↦ Submodule.prod_mono h le_rfl)
      (fun h ↦ Submodule.prod_mono h le_rfl)
  · exact Or.inr (Submodule.prod_mono le_top bot_le)
  · exact Or.inr (Submodule.prod_mono le_top le_rfl)

private lemma restrict_isFreeSeparator_of_le_public {E : Type*} [AddCommGroup E] [Module F E]
    [FiniteDimensional F E] {M : QMatroid F E} {A B : Submodule F E}
    (hA : IsFreeSeparator M A) (hB : IsFreeSeparator M B) (hAB : A ≤ B) :
    IsFreeSeparator (M.restrict B) (A.comap B.subtype) := by
  have hmin : IsFreeSeparator (minor M ⊥ B)
      ((A.comap B.subtype).map ((⊥ : Submodule F E).comap B.subtype).mkQ) :=
    (minor_isFreeSeparator_iff (isFreeSeparator_bot M) hB bot_le hAB).mpr hA
  have hmap : (((A.comap B.subtype).map ((⊥ : Submodule F E).comap B.subtype).mkQ).map
      (minorBotEquivRestrict M B).toLinearEquiv.toLinearMap) = A.comap B.subtype := by
    ext x
    simp only [Submodule.mem_map, Submodule.mkQ_apply, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, hyx⟩
      exact (hyx : y = x) ▸ hy
    · intro hx; exact ⟨Submodule.Quotient.mk x, ⟨x, hx, rfl⟩, rfl⟩
  rw [← hmap]
  exact (equiv_map_isFreeSeparator_iff (minorBotEquivRestrict M B) _).mpr hmin

private lemma isFreeSeparator_map_subtype_of_restrict {E : Type*} [AddCommGroup E] [Module F E]
    [FiniteDimensional F E] {M : QMatroid F E} {B : Submodule F E}
    (hB : IsFreeSeparator M B) {W : Submodule F B} (hW : IsFreeSeparator (M.restrict B) W) :
    IsFreeSeparator M (W.map B.subtype) := by
  have hmin : IsFreeSeparator (minor M ⊥ B)
      (W.map ((⊥ : Submodule F E).comap B.subtype).mkQ) := by
    have hmap : ((W.map ((⊥ : Submodule F E).comap B.subtype).mkQ).map
        (minorBotEquivRestrict M B).toLinearEquiv.toLinearMap) = W := by
      ext x
      simp only [Submodule.mem_map, Submodule.mkQ_apply, LinearEquiv.coe_coe]
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, hyx⟩; exact (hyx : y = x) ▸ hy
      · intro hx; exact ⟨Submodule.Quotient.mk x, ⟨x, hx, rfl⟩, rfl⟩
    exact (equiv_map_isFreeSeparator_iff (minorBotEquivRestrict M B) _).mp (hmap.symm ▸ hW)
  have hcomap : (W.map B.subtype).comap B.subtype = W :=
    Submodule.comap_map_eq_of_injective B.injective_subtype W
  exact (minor_isFreeSeparator_iff (isFreeSeparator_bot M) hB bot_le
    (Submodule.map_subtype_le B W)).mp (hcomap.symm ▸ hmin)

private lemma exists_strictMono_Ioo_of_not_mem_range {α : Type*} [PartialOrder α] {ℓ : ℕ}
    {U : Fin (ℓ + 1) → α} (hU : StrictMono U) {x : α}
    (hx0 : U 0 ≤ x) (hxlast : x ≤ U (Fin.last ℓ)) (hnot : x ∉ Set.range U)
    (hcomp : ∀ j : Fin (ℓ + 1), U j ≤ x ∨ x ≤ U j) :
    ∃ i : Fin ℓ, U i.castSucc < x ∧ x < U i.succ := by
  induction ℓ with
  | zero =>
      exfalso
      have h0 : U 0 = U (Fin.last 0) := rfl
      exact hnot ⟨0, le_antisymm hx0 (h0 ▸ hxlast)⟩
  | succ k ih =>
      by_cases hle : x ≤ U (Fin.last k).castSucc
      · obtain ⟨i, h1, h2⟩ := ih (U := fun j ↦ U j.castSucc)
          (fun a b hab ↦ hU (Fin.castSucc_lt_castSucc_iff.mpr hab)) hx0 hle
          (fun ⟨j, hj⟩ ↦ hnot ⟨j.castSucc, hj⟩) (fun j ↦ hcomp j.castSucc)
        exact ⟨i.castSucc, h1, h2⟩
      · have hge : U (Fin.last k).castSucc ≤ x :=
          (hcomp (Fin.last k).castSucc).resolve_right hle
        refine ⟨Fin.last k, lt_of_le_of_ne hge (fun h ↦ hnot ⟨(Fin.last k).castSucc, h⟩),
          lt_of_le_of_ne hxlast (fun h ↦ hnot ⟨Fin.last (k + 1), h.symm⟩)⟩

private lemma strictMono_eq_of_range_eq {α : Type*} [PartialOrder α] {m n : ℕ}
    {f : Fin m → α} {g : Fin n → α} (hf : StrictMono f) (hg : StrictMono g)
    (hrange : Set.range f = Set.range g) :
    ∃ h : m = n, ∀ i : Fin m, f i = g (Fin.cast h i) := by
  have heq_range : Set.range f ≃ Set.range g :=
    { toFun := fun x ↦ ⟨x.1, hrange ▸ x.2⟩
      invFun := fun x ↦ ⟨x.1, hrange.symm ▸ x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have heq_fin : Fin m ≃ Fin n :=
    (Equiv.ofInjective f hf.injective).trans
      (heq_range.trans (Equiv.ofInjective g hg.injective).symm)
  have hcard : m = n := by simpa [Fintype.card_fin] using Fintype.card_congr heq_fin
  subst hcard
  refine ⟨rfl, fun i ↦ ?_⟩
  cases m with
  | zero => exact Fin.elim0 i
  | succ m' =>
    have hbij : ∀ j : Fin (m' + 1), ∃ k : Fin (m' + 1), g k = f j := fun j ↦ by
      have hm : f j ∈ Set.range g := hrange ▸ ⟨j, rfl⟩; exact hm
    choose σ hσ using hbij
    have hσ_strict : StrictMono σ :=
      fun a b hab ↦ hg.lt_iff_lt.mp (by rw [hσ a, hσ b]; exact hf hab)
    have hσ_ge : ∀ j : Fin (m' + 1), j ≤ σ j := fun j ↦ by
      induction j using Fin.induction with
      | zero => exact Fin.zero_le _
      | succ r ihr =>
          have hlt : σ r.castSucc < σ r.succ := hσ_strict (Fin.castSucc_lt_succ (i := r))
          exact Fin.le_iff_val_le_val.mpr (by
            have h1 : r.1 ≤ (σ r.castSucc).1 := ihr
            have h2 : (σ r.castSucc).1 < (σ r.succ).1 := hlt
            simp only [Fin.val_succ]; omega)
    have hσ_le : ∀ j : Fin (m' + 1), σ j ≤ j := fun j ↦ by
      induction j using Fin.reverseInduction with
      | last => exact Fin.le_last _
      | cast r ihr =>
          have hlt : σ r.castSucc < σ r.succ := hσ_strict (Fin.castSucc_lt_succ (i := r))
          exact Fin.le_iff_val_le_val.mpr (by
            have h1 : (σ r.succ).1 ≤ r.1 + 1 := ihr
            have h2 : (σ r.castSucc).1 < (σ r.succ).1 := hlt
            simp only [Fin.val_castSucc]; omega)
    have hσ_id : σ i = i := le_antisymm (hσ_le i) (hσ_ge i)
    simpa [hσ_id] using (hσ i).symm

private lemma finrank_minor_ground {E : Type*} [AddCommGroup E] [Module F E]
    [FiniteDimensional F E] {A B : Submodule F E} (hAB : A ≤ B) :
    Module.finrank F (B ⧸ A.comap B.subtype) + Module.finrank F A = Module.finrank F B := by
  have h := Submodule.finrank_quotient_add_finrank (A.comap B.subtype)
  have hA : Module.finrank F ↥(A.comap B.subtype) = Module.finrank F A := by
    have heq := (Submodule.equivMapOfInjective B.subtype B.injective_subtype
      (A.comap B.subtype)).finrank_eq
    rwa [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr hAB] at heq
  rwa [hA] at h

private lemma nontrivial_quotient_of_lt {E : Type*} [AddCommGroup E] [Module F E]
    [FiniteDimensional F E] {A B : Submodule F E} (hAB : A < B) :
    Nontrivial (B ⧸ A.comap B.subtype) := by
  have hdim := finrank_minor_ground (F := F) hAB.le
  have hlt := Submodule.finrank_lt_finrank_of_lt hAB
  exact Module.nontrivial_of_finrank_pos (R := F) (by omega)

end Helpers

/-! ### 1. Definition 4.32: Primary Factors, Chains, and Primary Factorization -/

section PrimaryFactorization

variable {F E : Type*} [Field F] [AddCommGroup E] [Module F E] [FiniteDimensional F E]

/-- Definition 4.32: the `i`-th primary factor `M[T_i, T_{i+1}]` of a $q$-matroid `M` along
its primary flag `⊥ = T₀ < T₁ < ⋯ < T_k = ⊤`. -/
def primaryFactor (M : QMatroid F E) (i : Fin (primaryFlagLength M)) :
    QMatroid F (↥(primaryFlag M i.succ) ⧸
      (primaryFlag M i.castSucc).comap (primaryFlag M i.succ).subtype) :=
  minor M (primaryFlag M i.castSucc) (primaryFlag M i.succ)

theorem primaryFactor_def (M : QMatroid F E) (i : Fin (primaryFlagLength M)) :
    primaryFactor M i = minor M (primaryFlag M i.castSucc) (primaryFlag M i.succ) := by rfl

/-- Every primary factor of `M` is either uniform or free-irreducible. -/
theorem primaryFactor_isUniform_or_isFreeIrreducible (M : QMatroid F E)
    (i : Fin (primaryFlagLength M)) :
    IsUniform (primaryFactor M i) ∨ IsFreeIrreducible (primaryFactor M i) := by
  rw [primaryFactor_def]
  by_cases hcov : ∀ D ∈ dLattice M,
      primaryFlag M i.castSucc ≤ D → D ≤ primaryFlag M i.succ →
        D = primaryFlag M i.castSucc ∨ D = primaryFlag M i.succ
  · exact Or.inl (primaryFlag_interval_of_covers M i hcov).2
  · push Not at hcov
    rcases hcov with ⟨D, hD, h1, h2, hne1, hne2⟩
    exact Or.inr (primaryFlag_interval_of_not_covers M i
      ⟨D, hD, lt_of_le_of_ne h1 (Ne.symm hne1), lt_of_le_of_ne h2 hne2⟩).2

/-- Any monotone chain of free separators `⊥ = U₀ ≤ U₁ ≤ ⋯ ≤ U_ℓ = ⊤` induces an equivalence
`M ≅ M[U₀, U₁] □ ⋯ □ M[U_{ℓ-1}, U_ℓ]`. -/
theorem isEquiv_finFreeProduct_minor_of_chain :
    ∀ {ℓ : ℕ} {E' : Type u} [AddCommGroup E'] [Module F E'] [FiniteDimensional F E']
      (M : QMatroid F E') (U : Fin (ℓ + 1) → Submodule F E'),
      Monotone U → U 0 = ⊥ → U (Fin.last ℓ) = ⊤ → (∀ j, IsFreeSeparator M (U j)) →
      M.IsEquiv (finFreeProduct fun i : Fin ℓ ↦ minor M (U i.castSucc) (U i.succ))
  | 0, E', _, _, _, M, U, _, hU0, hUlast, _ => by
      have hbt : (⊥ : Submodule F E') = ⊤ := hU0.symm.trans hUlast
      have : Subsingleton E' := ⟨fun x y ↦ by
        have hx : x ∈ (⊥ : Submodule F E') := hbt.symm ▸ Submodule.mem_top
        have hy : y ∈ (⊥ : Submodule F E') := hbt.symm ▸ Submodule.mem_top
        rw [Submodule.mem_bot] at hx hy; exact hx.trans hy.symm⟩
      exact equiv_subsingleton M _
  | k + 1, E', _, _, _, M, U, hUmono, hU0, hUlast, hUsep => by
      set B : Submodule F E' := U (Fin.last k).castSucc
      have hBsep : IsFreeSeparator M B := hUsep (Fin.last k).castSucc
      have hM_split : M.IsEquiv (freeProduct (M.restrict B) (M.contract B)) :=
        isEquiv_freeProduct_restrict_contract_of_isFreeSeparator hBsep
      let U' : Fin (k + 1) → Submodule F B := fun j ↦ (U j.castSucc).comap B.subtype
      have hU'mono : Monotone U' := fun a b hab ↦
        Submodule.comap_mono (hUmono (Fin.castSucc_le_castSucc_iff.mpr hab))
      have hU'0 : U' 0 = ⊥ := by
        ext ⟨x, hx⟩; simp [U', hU0]
      have hU'last : U' (Fin.last k) = ⊤ := by
        ext ⟨x, hx⟩; simp [U', B]
      have hU'sep : ∀ j : Fin (k + 1), IsFreeSeparator (M.restrict B) (U' j) := fun j ↦
        restrict_isFreeSeparator_of_le_public (hUsep j.castSucc) hBsep
          (hUmono (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last j)))
      have hIH :=
        isEquiv_finFreeProduct_minor_of_chain (M.restrict B) U' hU'mono hU'0 hU'last hU'sep
      have hcongr : (finFreeProduct fun i : Fin k ↦ minor (M.restrict B) (U' i.castSucc)
          (U' i.succ)).IsEquiv
            (finFreeProduct fun i : Fin k ↦ minor M (U i.castSucc.castSucc) (U i.castSucc.succ)) :=
        ⟨finFreeProductCongrEquiv fun i ↦
          let e₁ := minorRestrictEquiv M
            (hUmono (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i.succ)))
          let e₂ : (minor M (U i.castSucc.castSucc) (U i.succ.castSucc)).Equiv
              (minor M (U i.castSucc.castSucc) (U i.castSucc.succ)) := by
            have hidx : i.succ.castSucc = i.castSucc.succ := (Fin.succ_castSucc i).symm
            generalize i.succ.castSucc = a at hidx ⊢
            subst hidx
            exact QMatroid.Equiv.refl _
          e₁.trans e₂⟩
      have hlast : (M.contract B).IsEquiv
          (minor M (U (Fin.last k).castSucc) (U (Fin.last k).succ)) := by
        have htop : U (Fin.last k).succ = ⊤ := hUlast
        rw [htop]
        exact ⟨(minorTopEquivContract M B).symm⟩
      have hprod := hM_split.trans (freeProduct_congr_isEquiv (hIH.trans hcongr) hlast)
      rw [finFreeProduct_succ]
      exact hprod.trans ⟨(QMatroid.comapEquiv
        (freeProduct
          (finFreeProduct fun i : Fin k ↦ minor M (U i.castSucc.castSucc) (U i.castSucc.succ))
          (minor M (U (Fin.last k).castSucc) (U (Fin.last k).succ)))
        (finSplitLastEquiv fun i : Fin (k + 1) ↦
          ↥(U i.succ) ⧸ (U i.castSucc).comap (U i.succ).subtype)).symm⟩

/-- Definition 4.32 (primary factorization): every $q$-matroid `M` is isomorphic to the iterated
free product of its primary factors. -/
theorem isEquiv_finFreeProduct_primaryFactor (M : QMatroid F E) :
    M.IsEquiv (finFreeProduct (primaryFactor M)) :=
  isEquiv_finFreeProduct_minor_of_chain M (primaryFlag M)
    (primaryFlag_strictMono M).monotone (primaryFlag_zero M) (primaryFlag_last M)
    (primaryFlag_isFreeSeparator M)

private lemma exists_chain_of_isEquiv_finFreeProduct_aux :
    ∀ {ℓ : ℕ} {E' : Type v} [AddCommGroup E'] [Module F E'] [FiniteDimensional F E']
      {E_fam : Fin ℓ → Type u} [∀ i, AddCommGroup (E_fam i)] [∀ i, Module F (E_fam i)]
      [∀ i, FiniteDimensional F (E_fam i)] [∀ i, Nontrivial (E_fam i)]
      {M : QMatroid F E'} {M_fam : ∀ i : Fin ℓ, QMatroid F (E_fam i)},
      M.IsEquiv (finFreeProduct M_fam) →
      ∃ U : Fin (ℓ + 1) → Submodule F E',
        StrictMono U ∧ U 0 = ⊥ ∧ U (Fin.last ℓ) = ⊤ ∧
        (∀ j, IsFreeSeparator M (U j)) ∧
        ∀ i : Fin ℓ, (minor M (U i.castSucc) (U i.succ)).IsEquiv (M_fam i)
  | 0, E', _, _, _, E_fam, _, _, _, _, M, M_fam, hEq => by
      rcases hEq with ⟨e⟩
      have hsub : Subsingleton E' := e.toLinearEquiv.injective.subsingleton
      have hbot_top : (⊥ : Submodule F E') = ⊤ := Subsingleton.elim _ _
      refine ⟨fun _ ↦ ⊥, fun a b hab ↦ by omega, rfl, hbot_top,
        fun _ ↦ isFreeSeparator_bot M, fun i ↦ Fin.elim0 i⟩
  | k + 1, E', _, _, _, E_fam, _, _, _, hnt, M, M_fam, hEq => by
      let M₁ := finFreeProduct (fun i : Fin k ↦ M_fam i.castSucc)
      let M₂ := M_fam (Fin.last k)
      have hEq' : M.IsEquiv (freeProduct M₁ M₂) := by
        rw [finFreeProduct_succ] at hEq
        exact hEq.trans ⟨QMatroid.comapEquiv (freeProduct M₁ M₂) (finSplitLastEquiv E_fam)⟩
      rcases hEq' with ⟨e⟩
      let L : Submodule F (finFreeProductSpace k (fun i ↦ E_fam i.castSucc) ×
          E_fam (Fin.last k)) := LinearMap.range (LinearMap.inl F _ _)
      have hL_eq : L = (⊤ : Submodule F _).prod (⊥ : Submodule F _) := by
        ext ⟨x, y⟩; simp only [L, LinearMap.mem_range, LinearMap.inl_apply, Prod.mk.injEq,
          Submodule.mem_prod, Submodule.mem_top, Submodule.mem_bot, true_and]
        exact ⟨fun ⟨_, _, hy⟩ ↦ hy.symm, fun hy ↦ ⟨x, rfl, hy.symm⟩⟩
      have hLsep : IsFreeSeparator (freeProduct M₁ M₂) L :=
        hL_eq ▸ freeProduct_isFreeSeparator_prod_bot_of_isFreeSeparator (isFreeSeparator_top M₁)
      let A : Submodule F E' := L.map e.toLinearEquiv.symm.toLinearMap
      have hAmap : A.map e.toLinearEquiv.toLinearMap = L := by
        ext y; simp only [A, Submodule.mem_map, LinearEquiv.coe_coe]
        exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, hy⟩ ↦ by simpa [← hy] using hz,
          fun hy ↦ ⟨e.toLinearEquiv.symm y, ⟨y, hy, rfl⟩, e.toLinearEquiv.apply_symm_apply y⟩⟩
      have hAsep : IsFreeSeparator M A :=
        (equiv_map_isFreeSeparator_iff e A).mp (hAmap.symm ▸ hLsep)
      have hA_ne_top : A ≠ ⊤ := fun htop ↦ by
        obtain ⟨v, hv⟩ := exists_ne (0 : E_fam (Fin.last k))
        have hmemL : ((0 : finFreeProductSpace k (fun i ↦ E_fam i.castSucc)), v) ∈ L := by
          rw [← hAmap, htop, Submodule.map_top, LinearEquiv.range]; exact Submodule.mem_top
        rw [hL_eq, Submodule.mem_prod, Submodule.mem_bot] at hmemL; exact hv hmemL.2
      have hRestr : (M.restrict A).IsEquiv M₁ := by
        have hc := minorCongrEquiv e (bot_le : (⊥ : Submodule F E') ≤ A)
        rw [Submodule.map_bot, hAmap] at hc
        exact ((QMatroid.IsEquiv.trans ⟨(minorBotEquivRestrict M A).symm⟩ ⟨hc⟩).trans
          ⟨minorBotEquivRestrict (freeProduct M₁ M₂) L⟩).trans ⟨freeProductRestrictInlEquiv M₁ M₂⟩
      have hContr : (minor M A ⊤).IsEquiv M₂ := by
        have hc := minorCongrEquiv e (le_top : A ≤ ⊤)
        rw [hAmap, Submodule.map_top, LinearEquiv.range] at hc
        exact (QMatroid.IsEquiv.trans ⟨hc⟩ ⟨minorTopEquivContract (freeProduct M₁ M₂) L⟩).trans
          ⟨freeProductContractInlEquiv M₁ M₂⟩
      obtain ⟨U', hU'strict, hU'0, hU'last, hU'sep, hU'min⟩ :=
        exists_chain_of_isEquiv_finFreeProduct_aux (E_fam := fun i : Fin k ↦ E_fam i.castSucc)
          hRestr
      let U : Fin (k + 2) → Submodule F E' :=
        Fin.snoc (fun j : Fin (k + 1) ↦ (U' j).map A.subtype) ⊤
      have hU_cast : ∀ j : Fin (k + 1), U j.castSucc = (U' j).map A.subtype := fun j ↦ by simp [U]
      have hU_last : U (Fin.last (k + 1)) = ⊤ := by simp [U]
      refine ⟨U, ?_, ?_, hU_last, ?_, ?_⟩
      · intro a b hab; revert a hab
        refine Fin.lastCases (fun a hab ↦ ?_) (fun r a hab ↦ ?_) b
        · rw [show a = (⟨a.1, hab⟩ : Fin (k + 1)).castSucc from Fin.ext rfl, hU_cast, hU_last]
          exact lt_of_le_of_lt (Submodule.map_subtype_le A _) (lt_top_iff_ne_top.mpr hA_ne_top)
        · have ha_lt : a.1 < k + 1 := lt_trans hab r.isLt
          rw [show a = (⟨a.1, ha_lt⟩ : Fin (k + 1)).castSucc from Fin.ext rfl, hU_cast, hU_cast]
          have hlt : U' ⟨a.1, ha_lt⟩ < U' r := hU'strict hab
          refine lt_of_le_of_ne (Submodule.map_mono hlt.le) fun heq ↦ hlt.ne ?_
          simpa [Submodule.comap_map_eq_of_injective A.injective_subtype] using
            congrArg (Submodule.comap A.subtype) heq
      · rw [show (0 : Fin (k + 2)) = (0 : Fin (k + 1)).castSucc from rfl, hU_cast, hU'0,
          Submodule.map_bot]
      · exact Fin.lastCases (by rw [hU_last]; exact isFreeSeparator_top M)
          (fun r ↦ by rw [hU_cast]; exact isFreeSeparator_map_subtype_of_restrict hAsep (hU'sep r))
      · refine Fin.lastCases ?_ (fun j ↦ ?_)
        · rw [hU_cast, hU'last, Submodule.map_top, Submodule.range_subtype,
            show U (Fin.last k).succ = ⊤ from hU_last]
          exact hContr
        · rw [hU_cast j.castSucc, Fin.succ_castSucc, hU_cast j.succ]
          have hr := (minorRestrictEquiv M (A := (U' j.castSucc).map A.subtype)
            (Submodule.map_subtype_le A (U' j.succ))).symm
          rw [Submodule.comap_map_eq_of_injective A.injective_subtype,
            Submodule.comap_map_eq_of_injective A.injective_subtype] at hr
          exact QMatroid.IsEquiv.trans ⟨hr⟩ (hU'min j)

/-- Conversely, any equivalence `M ≅ finFreeProduct M_fam` with nontrivial factors induces a
strictly increasing chain of free separators `⊥ = U₀ < U₁ < ⋯ < U_ℓ = ⊤` whose consecutive
minors are isomorphic to `M_fam i`. -/
theorem exists_chain_of_isEquiv_finFreeProduct {ℓ : ℕ} {E_fam : Fin ℓ → Type u}
    [∀ i, AddCommGroup (E_fam i)] [∀ i, Module F (E_fam i)] [∀ i, FiniteDimensional F (E_fam i)]
    [∀ i, Nontrivial (E_fam i)] {M : QMatroid F E}
    {M_fam : ∀ i : Fin ℓ, QMatroid F (E_fam i)} (hEq : M.IsEquiv (finFreeProduct M_fam)) :
    ∃ U : Fin (ℓ + 1) → Submodule F E,
      StrictMono U ∧ U 0 = ⊥ ∧ U (Fin.last ℓ) = ⊤ ∧
      (∀ j, IsFreeSeparator M (U j)) ∧
      ∀ i : Fin ℓ, (minor M (U i.castSucc) (U i.succ)).IsEquiv (M_fam i) :=
  exists_chain_of_isEquiv_finFreeProduct_aux hEq

end PrimaryFactorization

/-! ### 2. Theorem 4.33: Uniqueness of the Primary Flag and Primary Factorization -/

section UniquePrimaryFactorization

variable {F E : Type*} [Field F] [AddCommGroup E] [Module F E] [FiniteDimensional F E]

private lemma not_isUniform_minor_of_lt_dLattice_lt {M : QMatroid F E} {A B D : Submodule F E}
    (hA : IsFreeSeparator M A) (hB : IsFreeSeparator M B) (hD : D ∈ dLattice M)
    (hAD : A < D) (hDB : D < B) :
    ¬ IsUniform (minor M A B) := by
  intro hUnif
  have hAB : A ≤ B := hAD.le.trans hDB.le
  set W : Submodule F (↥B ⧸ A.comap B.subtype) :=
    (D.comap B.subtype).map (A.comap B.subtype).mkQ
  have hW_ne_bot : W ≠ ⊥ := fun hb ↦ hAD.ne' <| le_antisymm (fun x hxD ↦ by
    have hq : Submodule.Quotient.mk (p := A.comap B.subtype) ⟨x, hDB.le hxD⟩ = 0 :=
      (Submodule.mem_bot F).mp (hb ▸ ⟨⟨x, hDB.le hxD⟩, hxD, rfl⟩)
    exact (Submodule.Quotient.mk_eq_zero (A.comap B.subtype)).mp hq) hAD.le
  have hW_ne_top : W ≠ ⊤ := fun ht ↦ hDB.ne <| le_antisymm hDB.le fun x hxB ↦ by
    have hq : (A.comap B.subtype).mkQ ⟨x, hxB⟩ ∈ W := ht.symm ▸ Submodule.mem_top
    rcases hq with ⟨⟨y, hyB⟩, hyD, hmk⟩
    have hyD' : y ∈ D := hyD
    have hsub : (⟨y, hyB⟩ : B) - ⟨x, hxB⟩ ∈ A.comap B.subtype :=
      (Submodule.Quotient.eq (A.comap B.subtype)).mp hmk
    change y - x ∈ A at hsub
    simpa using sub_mem hyD' (hAD.le hsub)
  obtain ⟨K, hK⟩ := Submodule.exists_isCompl W
  set X : Submodule F E := (K.comap (A.comap B.subtype).mkQ).map B.subtype
  have hAX : A ≤ X := fun x hxA ↦ ⟨⟨x, hAB hxA⟩, by
    change Submodule.Quotient.mk (p := A.comap B.subtype) ⟨x, hAB hxA⟩ ∈ K
    rw [(Submodule.Quotient.mk_eq_zero (A.comap B.subtype)).mpr hxA]; exact K.zero_mem, rfl⟩
  have hXB : X ≤ B := Submodule.map_subtype_le B _
  have hX_map : (X.comap B.subtype).map (A.comap B.subtype).mkQ = K := by
    rw [Submodule.comap_map_eq_of_injective B.injective_subtype,
      Submodule.map_comap_eq_of_surjective (Submodule.mkQ_surjective _)]
  have hKsep : IsFreeSeparator (minor M A B) K := by
    have hall := (isUniform_iff_freeSeparators_eq_univ (minor M A B)).mp hUnif
    have hmem : K ∈ freeSeparators (minor M A B) := hall.symm ▸ Set.mem_univ K
    exact (mem_freeSeparators_iff _ _).mp hmem
  have hXsep : IsFreeSeparator M X :=
    (minor_isFreeSeparator_iff hA hB hAX hXB).mp (hX_map.symm ▸ hKsep)
  rcases isFreeSeparator_comparable_dLattice hXsep hD with hDX | hXD
  · have hWK : W ≤ K := hX_map ▸ Submodule.map_mono (Submodule.comap_mono hDX)
    exact hW_ne_bot (le_bot_iff.mp (hK.inf_eq_bot ▸ le_inf le_rfl hWK))
  · have hKW : K ≤ W := hX_map ▸ Submodule.map_mono (Submodule.comap_mono hXD)
    exact hW_ne_top (top_le_iff.mp (hK.sup_eq_top ▸ sup_le le_rfl hKW))

private lemma not_isFreeIrreducible_minor_of_lt_freeSep_lt {M : QMatroid F E}
    {A B P : Submodule F E} (hA : IsFreeSeparator M A) (hB : IsFreeSeparator M B)
    (hP : IsFreeSeparator M P) (hAP : A < P) (hPB : P < B) :
    ¬ IsFreeIrreducible (minor M A B) := by
  have : Nontrivial (↥B ⧸ A.comap B.subtype) := nontrivial_quotient_of_lt (hAP.trans hPB)
  rw [isFreeIrreducible_iff_no_nontrivial_freeSeparator]
  push Not
  refine ⟨(P.comap B.subtype).map (A.comap B.subtype).mkQ,
    (minor_isFreeSeparator_iff hA hB hAP.le hPB.le).mpr hP, ?_, ?_⟩
  · intro hb
    exact hAP.ne' <| le_antisymm (fun x hxP ↦ by
      have hq : Submodule.Quotient.mk (p := A.comap B.subtype) ⟨x, hPB.le hxP⟩ = 0 :=
        (Submodule.mem_bot F).mp (hb ▸ ⟨⟨x, hPB.le hxP⟩, hxP, rfl⟩)
      exact (Submodule.Quotient.mk_eq_zero (A.comap B.subtype)).mp hq) hAP.le
  · intro ht
    exact hPB.ne <| le_antisymm hPB.le fun x hxB ↦ by
      have hq : (A.comap B.subtype).mkQ ⟨x, hxB⟩ ∈
          (P.comap B.subtype).map (A.comap B.subtype).mkQ := ht.symm ▸ Submodule.mem_top
      rcases hq with ⟨⟨y, hyB⟩, hyP, hmk⟩
      have hyP' : y ∈ P := hyP
      have hsub : (⟨y, hyB⟩ : B) - ⟨x, hxB⟩ ∈ A.comap B.subtype :=
        (Submodule.Quotient.eq (A.comap B.subtype)).mp hmk
      change y - x ∈ A at hsub
      simpa using sub_mem hyP' (hAP.le hsub)

/-- Theorem 4.33 (`thm:unique_prim_factorisation`), flag-uniqueness form: a strictly increasing
chain of free separators `⊥ = U₀ < U₁ < ⋯ < U_ℓ = ⊤` has every consecutive minor uniform or
free-irreducible and no adjacent two-step minor uniform if and only if it is the primary flag of
`M`. -/
theorem primaryFlag_unique_iff (M : QMatroid F E) {ℓ : ℕ}
    (U : Fin (ℓ + 1) → Submodule F E) (hUstrict : StrictMono U)
    (hU0 : U 0 = ⊥) (hUlast : U (Fin.last ℓ) = ⊤) (hUsep : ∀ j, IsFreeSeparator M (U j)) :
    ((∀ i : Fin ℓ, IsUniform (minor M (U i.castSucc) (U i.succ)) ∨
        IsFreeIrreducible (minor M (U i.castSucc) (U i.succ))) ∧
      (∀ (i : ℕ) (hi : i + 1 < ℓ),
        ¬ IsUniform (minor M (U ⟨i, by omega⟩) (U ⟨i + 2, by omega⟩)))) ↔
    ∃ h : ℓ = primaryFlagLength M,
      ∀ j : Fin (ℓ + 1), U j = primaryFlag M (Fin.cast (congrArg (· + 1) h) j) := by
  constructor
  · rintro ⟨hfac, hnotunif⟩
    have hT_sub_U : Set.range (primaryFlag M) ⊆ Set.range U := by
      rintro _ ⟨r, rfl⟩
      by_contra hnot
      have hcomp : ∀ j : Fin (ℓ + 1), U j ≤ primaryFlag M r ∨ primaryFlag M r ≤ U j := fun j ↦
        (isFreeSeparator_comparable_dLattice (hUsep j)
          ((isPinchpoint_def _ _).mp (primaryFlag_isPinchpoint M r)).1).symm
      obtain ⟨i, h1, h2⟩ := exists_strictMono_Ioo_of_not_mem_range hUstrict
        (hU0 ▸ bot_le) (hUlast ▸ le_top) hnot hcomp
      rcases hfac i with hUnif | hIrred
      · exact not_isUniform_minor_of_lt_dLattice_lt (hUsep i.castSucc) (hUsep i.succ)
          ((isPinchpoint_def _ _).mp (primaryFlag_isPinchpoint M r)).1 h1 h2 hUnif
      · exact not_isFreeIrreducible_minor_of_lt_freeSep_lt (hUsep i.castSucc) (hUsep i.succ)
          (primaryFlag_isFreeSeparator M r) h1 h2 hIrred
    have hU_sub_T : Set.range U ⊆ Set.range (primaryFlag M) := by
      rintro _ ⟨m, rfl⟩
      by_contra hnot
      have hm0 : m ≠ 0 := fun h ↦ hnot ⟨0, by rw [primaryFlag_zero, h, hU0]⟩
      have hmlast : m ≠ Fin.last ℓ := fun h ↦
        hnot ⟨Fin.last (primaryFlagLength M), by rw [primaryFlag_last, h, hUlast]⟩
      have hm_pos : 0 < m.1 := Nat.pos_of_ne_zero (fun h ↦ hm0 (Fin.ext h))
      have hm_lt : m.1 < ℓ := lt_of_le_of_ne (Nat.lt_succ_iff.mp m.isLt)
        (fun h ↦ hmlast (Fin.ext h))
      have : Nontrivial E := by
        have hlt : (⊥ : Submodule F E) < ⊤ := by
          rw [← hU0, ← hUlast]
          exact (hUstrict (Fin.lt_def.mpr hm_pos)).trans_le (hUstrict.monotone (Fin.le_last m))
        exact Module.nontrivial_of_finrank_pos (R := F)
          (by have := Submodule.finrank_lt_finrank_of_lt hlt; rw [finrank_bot, finrank_top] at this
              exact this)
      obtain ⟨j, hj1, hj2⟩ := exists_mem_primaryFlag_Icc_of_isFreeSeparator (hUsep m)
      have hlt1 : primaryFlag M j.castSucc < U m :=
        lt_of_le_of_ne hj1 (fun h ↦ hnot ⟨j.castSucc, h⟩)
      have hlt2 : U m < primaryFlag M j.succ :=
        lt_of_le_of_ne hj2 (fun h ↦ hnot ⟨j.succ, h.symm⟩)
      have hcov : ∀ D ∈ dLattice M, primaryFlag M j.castSucc ≤ D → D ≤ primaryFlag M j.succ →
          D = primaryFlag M j.castSucc ∨ D = primaryFlag M j.succ := by
        by_contra hncov
        push Not at hncov
        rcases hncov with ⟨D, hD, hD1, hD2, hne1, hne2⟩
        rcases (primaryFlag_interval_of_not_covers M j
          ⟨D, hD, lt_of_le_of_ne hD1 (Ne.symm hne1), lt_of_le_of_ne hD2 hne2⟩).1
            (U m) hj1 hj2 (hUsep m) with h | h
        · exact hlt1.ne' h
        · exact hlt2.ne h
      have hall_sep := (primaryFlag_interval_of_covers M j hcov).1
      rcases hT_sub_U ⟨j.castSucc, rfl⟩ with ⟨a, ha⟩
      rcases hT_sub_U ⟨j.succ, rfl⟩ with ⟨b, hb⟩
      have ham : a.1 < m.1 := hUstrict.lt_iff_lt.mp (ha.symm ▸ hlt1)
      have hmb : m.1 < b.1 := hUstrict.lt_iff_lt.mp (hb.symm ▸ hlt2)
      let idx1 : Fin (ℓ + 1) := ⟨m.1 - 1, by omega⟩
      let idx2 : Fin (ℓ + 1) := ⟨m.1 + 1, by omega⟩
      have hle1 : primaryFlag M j.castSucc ≤ U idx1 :=
        ha ▸ hUstrict.monotone (Fin.le_iff_val_le_val.mpr (by simp [idx1]; omega))
      have hle2 : U idx2 ≤ primaryFlag M j.succ :=
        hb ▸ hUstrict.monotone (Fin.le_iff_val_le_val.mpr (by simp [idx2]; omega))
      have h12 : U idx1 ≤ U idx2 :=
        hUstrict.monotone (Fin.le_iff_val_le_val.mpr (by simp [idx1, idx2]; omega))
      have hunif_step : IsUniform (minor M (U idx1) (U idx2)) := by
        rw [isUniform_iff_freeSeparators_eq_univ, Set.eq_univ_iff_forall]
        intro Y
        set W : Submodule F E :=
          (Y.comap ((U idx1).comap (U idx2).subtype).mkQ).map (U idx2).subtype
        have hW1 : U idx1 ≤ W := fun x hx ↦ ⟨⟨x, h12 hx⟩, by
          change Submodule.Quotient.mk (p := (U idx1).comap (U idx2).subtype) ⟨x, h12 hx⟩ ∈ Y
          rw [(Submodule.Quotient.mk_eq_zero ((U idx1).comap (U idx2).subtype)).mpr hx]
          exact Y.zero_mem, rfl⟩
        have hW2 : W ≤ U idx2 := Submodule.map_subtype_le _ _
        have hWmap : (W.comap (U idx2).subtype).map ((U idx1).comap (U idx2).subtype).mkQ = Y := by
          rw [Submodule.comap_map_eq_of_injective (U idx2).injective_subtype,
            Submodule.map_comap_eq_of_surjective (Submodule.mkQ_surjective _)]
        rw [mem_freeSeparators_iff, ← hWmap]
        exact (minor_isFreeSeparator_iff (hUsep idx1) (hUsep idx2) hW1 hW2).mpr
          (hall_sep W (hle1.trans hW1) (hW2.trans hle2))
      have hidx2_eq : idx2 = ⟨(m.1 - 1) + 2, by omega⟩ := Fin.ext (by simp [idx2]; omega)
      rw [hidx2_eq] at hunif_step
      exact hnotunif (m.1 - 1) (by omega) hunif_step
    obtain ⟨h1, h2⟩ := strictMono_eq_of_range_eq hUstrict (primaryFlag_strictMono M)
      (Set.Subset.antisymm hU_sub_T hT_sub_U)
    exact ⟨Nat.succ.inj h1, fun j ↦ h2 j⟩
  · rintro ⟨rfl, hUeq⟩
    have hUeq' : ∀ j, U j = primaryFlag M j := fun j ↦ by simpa using hUeq j
    refine ⟨fun i ↦ ?_, fun i hi ↦ ?_⟩
    · rw [hUeq' i.castSucc, hUeq' i.succ]
      exact primaryFactor_isUniform_or_isFreeIrreducible M i
    · rw [hUeq' ⟨i, by omega⟩, hUeq' ⟨i + 2, by omega⟩]
      exact not_isUniform_minor_of_lt_dLattice_lt
        (primaryFlag_isFreeSeparator M ⟨i, by omega⟩)
        (primaryFlag_isFreeSeparator M ⟨i + 2, by omega⟩)
        ((isPinchpoint_def _ _).mp (primaryFlag_isPinchpoint M ⟨i + 1, by omega⟩)).1
        (primaryFlag_strictMono M (Fin.lt_def.mpr (by simp)))
        (primaryFlag_strictMono M (Fin.lt_def.mpr (by simp)))

/-- Theorem 4.33 (`thm:unique_prim_factorisation`), sequence-uniqueness form: if
`M ≅ M₀ □ ⋯ □ M_{ℓ-1}` with nontrivial factors where each `M_i` is uniform or free-irreducible
and no consecutive product `M_i □ M_{i+1}` is uniform, then `ℓ = primaryFlagLength M` and each
`M_i` is isomorphic to the `i`-th primary factor of `M`. -/
theorem unique_primary_factorisation {ℓ : ℕ} {E_fam : Fin ℓ → Type u}
    [∀ i, AddCommGroup (E_fam i)] [∀ i, Module F (E_fam i)] [∀ i, FiniteDimensional F (E_fam i)]
    [∀ i, Nontrivial (E_fam i)] (M : QMatroid F E)
    (M_fam : ∀ i : Fin ℓ, QMatroid F (E_fam i))
    (hEq : M.IsEquiv (finFreeProduct M_fam))
    (hfac : ∀ i : Fin ℓ, IsUniform (M_fam i) ∨ IsFreeIrreducible (M_fam i))
    (hnotunif : ∀ (i : ℕ) (hi : i + 1 < ℓ),
      ¬ IsUniform (freeProduct (M_fam ⟨i, by omega⟩) (M_fam ⟨i + 1, hi⟩))) :
    ∃ h : ℓ = primaryFlagLength M,
      ∀ i : Fin ℓ, (M_fam i).IsEquiv (primaryFactor M (Fin.cast h i)) := by
  obtain ⟨U, hUstrict, hU0, hUlast, hUsep, hmin⟩ := exists_chain_of_isEquiv_finFreeProduct hEq
  have hcond1 : ∀ i : Fin ℓ, IsUniform (minor M (U i.castSucc) (U i.succ)) ∨
      IsFreeIrreducible (minor M (U i.castSucc) (U i.succ)) := fun i ↦
    (hfac i).imp (isEquiv_isUniform_iff (hmin i)).mpr (isEquiv_isFreeIrreducible_iff (hmin i)).mpr
  have hcond2 : ∀ (i : ℕ) (hi : i + 1 < ℓ),
      ¬ IsUniform (minor M (U ⟨i, by omega⟩) (U ⟨i + 2, by omega⟩)) := fun i hi hunif ↦ by
    have h12 : U ⟨i, by omega⟩ ≤ U ⟨i + 1, by omega⟩ :=
      hUstrict.monotone (Fin.le_iff_val_le_val.mpr (by simp))
    have h23 : U ⟨i + 1, by omega⟩ ≤ U ⟨i + 2, by omega⟩ :=
      hUstrict.monotone (Fin.le_iff_val_le_val.mpr (by simp))
    have hpair : (minor M (U ⟨i, by omega⟩) (U ⟨i + 2, by omega⟩)).IsEquiv
        (freeProduct (M_fam ⟨i, by omega⟩) (M_fam ⟨i + 1, hi⟩)) :=
      (minor_isEquiv_freeProduct_of_isFreeSeparator (hUsep _) (hUsep _) (hUsep _) h12 h23).trans
        (freeProduct_congr_isEquiv (hmin ⟨i, by omega⟩) (hmin ⟨i + 1, hi⟩))
    exact hnotunif i hi ((isEquiv_isUniform_iff hpair).mp hunif)
  obtain ⟨hℓ, hUeq⟩ := (primaryFlag_unique_iff M U hUstrict hU0 hUlast hUsep).mp ⟨hcond1, hcond2⟩
  subst hℓ
  refine ⟨rfl, fun i ↦ ?_⟩
  have hUeq' : ∀ j, U j = primaryFlag M j := fun j ↦ by simpa using hUeq j
  have hmin_i := (hmin i).symm
  rw [hUeq' i.castSucc, hUeq' i.succ] at hmin_i
  exact hmin_i

end UniquePrimaryFactorization

/-! ### 3. Corollary 4.34: Unique Irreducible Factorization -/

section UniqueIrreducibleAndCancellation

variable {F : Type*} [Field F]

private lemma finrank_eq_one_of_isUniform_and_isFreeIrreducible {E : Type*} [AddCommGroup E]
    [Module F E] [FiniteDimensional F E] {M : QMatroid F E}
    (hUnif : IsUniform M) (hIrred : IsFreeIrreducible M) :
    Module.finrank F E = 1 := by
  have hnt : Nontrivial E := ((isFreeIrreducible_def M).mp hIrred).1
  have hpos : 0 < Module.finrank F E := Module.finrank_pos
  by_contra hne
  have hge : 2 ≤ Module.finrank F E := by omega
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let L : Submodule F E := F ∙ v
  have hLdim : Module.finrank F L = 1 := finrank_span_singleton hv
  have hL0 : L ≠ ⊥ := fun hb ↦ by rw [hb, finrank_bot] at hLdim; omega
  have hLt : L ≠ ⊤ := fun ht ↦ by rw [ht, finrank_top] at hLdim; omega
  have hLsep : IsFreeSeparator M L := by
    have hall := (isUniform_iff_freeSeparators_eq_univ M).mp hUnif
    exact (mem_freeSeparators_iff M L).mp (hall.symm ▸ Set.mem_univ L)
  rcases (isFreeIrreducible_iff_no_nontrivial_freeSeparator M).mp hIrred L hLsep with h | h
  · exact hL0 h
  · exact hLt h

private lemma isEquiv_of_finrank_eq_one_of_rank_eq {E₁ E₂ : Type*}
    [AddCommGroup E₁] [Module F E₁] [FiniteDimensional F E₁]
    [AddCommGroup E₂] [Module F E₂] [FiniteDimensional F E₂]
    {M₁ : QMatroid F E₁} {M₂ : QMatroid F E₂}
    (h1 : Module.finrank F E₁ = 1) (h2 : Module.finrank F E₂ = 1)
    (hrk : M₁.rank = M₂.rank) : M₁.IsEquiv M₂ := by
  let e : E₁ ≃ₗ[F] E₂ := LinearEquiv.ofFinrankEq E₁ E₂ (h1.trans h2.symm)
  refine ⟨{ toLinearEquiv := e, map_rk' := fun V ↦ ?_ }⟩
  have hVle : Module.finrank F V ≤ 1 := h1 ▸ Submodule.finrank_le V
  by_cases hV0 : Module.finrank F V = 0
  · have hVb : V = ⊥ := Submodule.finrank_eq_zero.mp hV0
    rw [hVb, Submodule.map_bot, QMatroid.rk_bot, QMatroid.rk_bot]
  · have hVt : V = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
    rw [hVt, Submodule.map_top, LinearEquiv.range, QMatroid.rk_top, QMatroid.rk_top, hrk]

private lemma isUniform_minor_of_interval_freeSep {E : Type*} [AddCommGroup E] [Module F E]
    [FiniteDimensional F E] {M : QMatroid F E} {A B : Submodule F E}
    (hA : IsFreeSeparator M A) (hB : IsFreeSeparator M B) (hAB : A ≤ B)
    (hall : ∀ X : Submodule F E, A ≤ X → X ≤ B → IsFreeSeparator M X) :
    IsUniform (minor M A B) := by
  rw [isUniform_iff_freeSeparators_eq_univ, Set.eq_univ_iff_forall]
  intro Y
  set W : Submodule F E := (Y.comap (A.comap B.subtype).mkQ).map B.subtype
  have hW1 : A ≤ W := fun x hx ↦ ⟨⟨x, hAB hx⟩, by
    change Submodule.Quotient.mk (p := A.comap B.subtype) ⟨x, hAB hx⟩ ∈ Y
    rw [(Submodule.Quotient.mk_eq_zero (A.comap B.subtype)).mpr hx]; exact Y.zero_mem, rfl⟩
  have hW2 : W ≤ B := Submodule.map_subtype_le B _
  have hWmap : (W.comap B.subtype).map (A.comap B.subtype).mkQ = Y := by
    rw [Submodule.comap_map_eq_of_injective B.injective_subtype,
      Submodule.map_comap_eq_of_surjective (Submodule.mkQ_surjective _)]
  rw [mem_freeSeparators_iff, ← hWmap]
  exact (minor_isFreeSeparator_iff hA hB hW1 hW2).mpr (hall W hW1 hW2)

private lemma minor_rank_eq_sub {E : Type*} [AddCommGroup E] [Module F E]
    [FiniteDimensional F E] (M : QMatroid F E) {A B : Submodule F E} (hAB : A ≤ B) :
    (minor M A B).rank = M.rk B - M.rk A := by
  rw [QMatroid.rank_def, minor_rk_apply, inf_eq_left.mpr hAB]
  have htop : ((⊤ : Submodule F (↥B ⧸ A.comap B.subtype)).comap (A.comap B.subtype).mkQ).map
      B.subtype = B := by
    rw [Submodule.comap_top, Submodule.map_top, Submodule.range_subtype]
  rw [htop]

private lemma uniform_minor_rk_sub_eq_min {E : Type*} [AddCommGroup E] [Module F E]
    [FiniteDimensional F E] {M : QMatroid F E} {A B X : Submodule F E}
    (hAX : A ≤ X) (hXB : X ≤ B) (hUnif : IsUniform (minor M A B)) :
    M.rk X - M.rk A = min (Module.finrank F X - Module.finrank F A) (minor M A B).rank := by
  have hAB : A ≤ B := hAX.trans hXB
  have hUeq := (isUniform_iff_eq_uniform_rank (minor M A B)).mp hUnif
  set Y : Submodule F (↥B ⧸ A.comap B.subtype) := (X.comap B.subtype).map (A.comap B.subtype).mkQ
  have hrkY : (minor M A B).rk Y = min (Module.finrank F Y) (minor M A B).rank := by
    conv_lhs => rw [hUeq]
    rw [QMatroid.uniform_rk_apply, min_comm]
  have hcomapY : (Y.comap (A.comap B.subtype).mkQ).map B.subtype = X := by
    rw [Submodule.comap_map_mkQ, sup_eq_right.mpr (Submodule.comap_mono hAX),
      Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr hXB]
  have hrkY' : (minor M A B).rk Y = M.rk X - M.rk A := by
    rw [minor_rk_apply, inf_eq_left.mpr hAB, hcomapY]
  have hdimY : Module.finrank F Y = Module.finrank F X - Module.finrank F A := by
    have h1 := Submodule.finrank_quotient_add_finrank (A.comap B.subtype)
    have h2 : Module.finrank F ↥(Y.comap (A.comap B.subtype).mkQ) =
        Module.finrank F Y + Module.finrank F ↥(A.comap B.subtype) := by
      let g : ↥(Y.comap (A.comap B.subtype).mkQ) →ₗ[F] (↥B ⧸ A.comap B.subtype) :=
        (A.comap B.subtype).mkQ.comp (Y.comap (A.comap B.subtype).mkQ).subtype
      have hrange : LinearMap.range g = Y := by
        ext q
        simp only [g, LinearMap.mem_range, LinearMap.comp_apply, Submodule.coe_subtype,
          Submodule.mkQ_apply]
        constructor
        · rintro ⟨⟨x, hx⟩, rfl⟩; exact hx
        · intro hq
          rcases Submodule.Quotient.mk_surjective _ q with ⟨x, rfl⟩
          exact ⟨⟨x, hq⟩, rfl⟩
      have hker : (LinearMap.ker g).map (Y.comap (A.comap B.subtype).mkQ).subtype =
          A.comap B.subtype := by
        ext x
        simp only [g, Submodule.mem_map, LinearMap.mem_ker, LinearMap.comp_apply,
          Submodule.coe_subtype, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        constructor
        · rintro ⟨⟨y, _⟩, hyA, rfl⟩; exact hyA
        · intro hxA
          refine ⟨⟨x, ?_⟩, hxA, rfl⟩
          change Submodule.Quotient.mk (p := A.comap B.subtype) x ∈ Y
          rw [(Submodule.Quotient.mk_eq_zero (A.comap B.subtype)).mpr hxA]
          exact Y.zero_mem
      have hker_dim : Module.finrank F (LinearMap.ker g) = Module.finrank F ↥(A.comap B.subtype) :=
        (Submodule.equivMapOfInjective _ (Y.comap (A.comap B.subtype).mkQ).injective_subtype
          _).finrank_eq.trans (congrArg (fun S : Submodule F B ↦ Module.finrank F S) hker)
      have hdim := LinearMap.finrank_range_add_finrank_ker g
      rw [hrange, hker_dim] at hdim; exact hdim.symm
    have hdimA : Module.finrank F ↥(A.comap B.subtype) = Module.finrank F A := by
      have heq := (Submodule.equivMapOfInjective B.subtype B.injective_subtype
        (A.comap B.subtype)).finrank_eq
      rwa [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr hAB] at heq
    have hdimX : Module.finrank F ↥(Y.comap (A.comap B.subtype).mkQ) = Module.finrank F X := by
      have heq := (Submodule.equivMapOfInjective B.subtype B.injective_subtype
        (Y.comap (A.comap B.subtype).mkQ)).finrank_eq
      rwa [hcomapY] at heq
    omega
  rw [← hrkY', hrkY, hdimY]

private lemma irred_chain_contains_primaryFlag {E : Type*} [AddCommGroup E] [Module F E]
    [FiniteDimensional F E] {M : QMatroid F E} {k : ℕ}
    {U : Fin (k + 1) → Submodule F E} (hUstrict : StrictMono U)
    (hU0 : U 0 = ⊥) (hUlast : U (Fin.last k) = ⊤) (hUsep : ∀ j, IsFreeSeparator M (U j))
    (hIrred : ∀ i : Fin k, IsFreeIrreducible (minor M (U i.castSucc) (U i.succ))) :
    ∃ a : Fin (primaryFlagLength M + 1) → Fin (k + 1),
      StrictMono a ∧ a 0 = 0 ∧ a (Fin.last (primaryFlagLength M)) = Fin.last k ∧
      ∀ j, U (a j) = primaryFlag M j := by
  have hmem : ∀ j : Fin (primaryFlagLength M + 1), ∃ idx : Fin (k + 1), U idx = primaryFlag M j :=
    fun j ↦ by
      by_contra hnot
      have hnot' : primaryFlag M j ∉ Set.range U := fun ⟨idx, h⟩ ↦ hnot ⟨idx, h⟩
      have hcomp : ∀ r : Fin (k + 1), U r ≤ primaryFlag M j ∨ primaryFlag M j ≤ U r := fun r ↦
        (isFreeSeparator_comparable_dLattice (hUsep r)
          ((isPinchpoint_def _ _).mp (primaryFlag_isPinchpoint M j)).1).symm
      obtain ⟨i, h1, h2⟩ := exists_strictMono_Ioo_of_not_mem_range hUstrict
        (hU0 ▸ bot_le) (hUlast ▸ le_top) hnot' hcomp
      exact not_isFreeIrreducible_minor_of_lt_freeSep_lt (hUsep i.castSucc) (hUsep i.succ)
        (primaryFlag_isFreeSeparator M j) h1 h2 (hIrred i)
  choose a ha using hmem
  refine ⟨a, fun r s hrs ↦ hUstrict.lt_iff_lt.mp ?_,
    hUstrict.injective (by rw [ha 0, primaryFlag_zero, hU0]),
    hUstrict.injective (by rw [ha (Fin.last _), primaryFlag_last, hUlast]), ha⟩
  rw [ha r, ha s]
  exact primaryFlag_strictMono M hrs

private lemma irred_chain_interval_stats {E : Type*} [AddCommGroup E] [Module F E]
    [FiniteDimensional F E] {M : QMatroid F E} {k : ℕ}
    {U : Fin (k + 1) → Submodule F E} (hUstrict : StrictMono U)
    (hUsep : ∀ j, IsFreeSeparator M (U j))
    (hIrred : ∀ i : Fin k, IsFreeIrreducible (minor M (U i.castSucc) (U i.succ)))
    {a : Fin (primaryFlagLength M + 1) → Fin (k + 1)}
    (ha : ∀ j, U (a j) = primaryFlag M j) (j : Fin (primaryFlagLength M)) :
    (∀ D ∈ dLattice M, primaryFlag M j.castSucc ≤ D → D ≤ primaryFlag M j.succ →
        D = primaryFlag M j.castSucc ∨ D = primaryFlag M j.succ) →
      (a j.succ).1 = (a j.castSucc).1 + Module.finrank F (primaryFlag M j.succ) -
          Module.finrank F (primaryFlag M j.castSucc) ∧
      ∀ (d : ℕ) (hd : (a j.castSucc).1 + d < (a j.succ).1),
        Module.finrank F
          (↥(U ⟨(a j.castSucc).1 + d + 1, Nat.lt_of_le_of_lt hd (a j.succ).isLt⟩) ⧸
            (U ⟨(a j.castSucc).1 + d, lt_trans hd (a j.succ).isLt⟩).comap
              (U ⟨(a j.castSucc).1 + d + 1,
                Nat.lt_of_le_of_lt hd (a j.succ).isLt⟩).subtype) = 1 ∧
        (minor M (U ⟨(a j.castSucc).1 + d, lt_trans hd (a j.succ).isLt⟩)
          (U ⟨(a j.castSucc).1 + d + 1, Nat.lt_of_le_of_lt hd (a j.succ).isLt⟩)).rank =
            if d < (primaryFactor M j).rank then 1 else 0 := by
  intro hcov
  have hcov_res := primaryFlag_interval_of_covers M j hcov
  have hstep_dim : ∀ (t : ℕ) (ht1 : (a j.castSucc).1 ≤ t) (ht2 : t < (a j.succ).1),
      Module.finrank F (U ⟨t + 1, by omega⟩) = Module.finrank F (U ⟨t, by omega⟩) + 1 := by
    intro t ht1 ht2
    let idx : Fin k := ⟨t, by omega⟩
    have h1 : primaryFlag M j.castSucc ≤ U idx.castSucc :=
      ha j.castSucc ▸ hUstrict.monotone (Fin.le_iff_val_le_val.mpr ht1)
    have h2 : U idx.succ ≤ primaryFlag M j.succ :=
      ha j.succ ▸ hUstrict.monotone (Fin.le_iff_val_le_val.mpr (by simp [idx]; omega))
    have h12 : U idx.castSucc ≤ U idx.succ := hUstrict.monotone (Fin.castSucc_le_succ idx)
    have hunif := isUniform_minor_of_interval_freeSep (hUsep idx.castSucc) (hUsep idx.succ) h12
      (fun X hX1 hX2 ↦ hcov_res.1 X (h1.trans hX1) (hX2.trans h2))
    have hdim1 := finrank_eq_one_of_isUniform_and_isFreeIrreducible hunif (hIrred idx)
    have hq := finrank_minor_ground (F := F) h12
    rw [hdim1] at hq
    have hc : idx.castSucc = ⟨t, by omega⟩ := Fin.ext rfl
    have hs : idx.succ = ⟨t + 1, by omega⟩ := Fin.ext rfl
    rw [hc, hs] at hq
    omega
  have hdim_add : ∀ (d : ℕ) (hd : (a j.castSucc).1 + d ≤ (a j.succ).1),
      Module.finrank F (U ⟨(a j.castSucc).1 + d, by omega⟩) =
        Module.finrank F (primaryFlag M j.castSucc) + d := by
    intro d
    induction d with
    | zero =>
        intro _
        have hidx : (⟨(a j.castSucc).1 + 0, by omega⟩ : Fin (k + 1)) = a j.castSucc :=
          Fin.ext (by simp)
        rw [hidx, ha j.castSucc, add_zero]
    | succ d ih =>
        intro hd
        have hstep := hstep_dim ((a j.castSucc).1 + d) (by omega) (by omega)
        have hprev := ih (by omega)
        have hidx : (⟨(a j.castSucc).1 + (d + 1), by omega⟩ : Fin (k + 1)) =
            ⟨(a j.castSucc).1 + d + 1, by omega⟩ := Fin.ext (by simp; omega)
        rw [hidx]
        omega
  have hle_a : (a j.castSucc).1 ≤ (a j.succ).1 :=
    hUstrict.le_iff_le.mp (by
      rw [ha j.castSucc, ha j.succ]
      exact (primaryFlag_strictMono M).monotone (Fin.castSucc_le_succ j))
  have hdim_end := hdim_add ((a j.succ).1 - (a j.castSucc).1) (by omega)
  have hidx_end : (⟨(a j.castSucc).1 + ((a j.succ).1 - (a j.castSucc).1), by omega⟩ :
      Fin (k + 1)) = a j.succ := Fin.ext (by simp; omega)
  rw [hidx_end, ha j.succ] at hdim_end
  refine ⟨by omega, fun d hd ↦ ?_⟩
  let u1 : Fin (k + 1) := ⟨(a j.castSucc).1 + d, by omega⟩
  let u2 : Fin (k + 1) := ⟨(a j.castSucc).1 + d + 1, by omega⟩
  have hu12 : U u1 ≤ U u2 := hUstrict.monotone (Fin.le_iff_val_le_val.mpr (by simp [u1, u2]))
  have hdim_u1 : Module.finrank F (U u1) = Module.finrank F (primaryFlag M j.castSucc) + d :=
    hdim_add d (by omega)
  have hdim_u2 :
      Module.finrank F (U u2) = Module.finrank F (primaryFlag M j.castSucc) + (d + 1) := by
    have hidx : u2 = ⟨(a j.castSucc).1 + (d + 1), by omega⟩ := Fin.ext (by simp [u2]; omega)
    rw [hidx]
    exact hdim_add (d + 1) (by omega)
  have hq := finrank_minor_ground (F := F) hu12
  refine ⟨by change Module.finrank F (↥(U u2) ⧸ (U u1).comap (U u2).subtype) = 1; omega, ?_⟩
  have h1 : primaryFlag M j.castSucc ≤ U u1 :=
    ha j.castSucc ▸ hUstrict.monotone (Fin.le_iff_val_le_val.mpr (by simp [u1]))
  have h2 : U u2 ≤ primaryFlag M j.succ :=
    ha j.succ ▸ hUstrict.monotone (Fin.le_iff_val_le_val.mpr (by simp [u2]; omega))
  have hrk1 := uniform_minor_rk_sub_eq_min h1 (hu12.trans h2) hcov_res.2
  have hrk2 := uniform_minor_rk_sub_eq_min (h1.trans hu12) h2 hcov_res.2
  rw [hdim_u1, Nat.add_sub_cancel_left] at hrk1
  rw [hdim_u2, Nat.add_sub_cancel_left] at hrk2
  have hmrk := minor_rank_eq_sub M hu12
  have hmono1 := M.rk_mono h1
  have hmono12 := M.rk_mono hu12
  rw [primaryFactor_def]
  rw [hmrk]
  change M.rk (U u2) - M.rk (U u1) = if d < (minor M _ _).rank then 1 else 0
  split_ifs <;> omega

/-- Corollary 4.34: uniqueness of factorization into free-irreducible $q$-matroids. -/
theorem unique_irreducible_factorisation {E : Type*} [AddCommGroup E] [Module F E]
    [FiniteDimensional F E] {k r : ℕ}
    {E₁ : Fin k → Type u} [∀ i, AddCommGroup (E₁ i)] [∀ i, Module F (E₁ i)]
    [∀ i, FiniteDimensional F (E₁ i)]
    {E₂ : Fin r → Type v} [∀ j, AddCommGroup (E₂ j)] [∀ j, Module F (E₂ j)]
    [∀ j, FiniteDimensional F (E₂ j)]
    (M : QMatroid F E)
    (M_fam : ∀ i : Fin k, QMatroid F (E₁ i))
    (N_fam : ∀ j : Fin r, QMatroid F (E₂ j))
    (hM_irred : ∀ i : Fin k, IsFreeIrreducible (M_fam i))
    (hN_irred : ∀ j : Fin r, IsFreeIrreducible (N_fam j))
    (hM_eq : M.IsEquiv (finFreeProduct M_fam))
    (hN_eq : M.IsEquiv (finFreeProduct N_fam)) :
    ∃ h : k = r, ∀ i : Fin k, (M_fam i).IsEquiv (N_fam (Fin.cast h i)) := by
  have : ∀ i, Nontrivial (E₁ i) := fun i ↦ ((isFreeIrreducible_def _).mp (hM_irred i)).1
  have : ∀ j, Nontrivial (E₂ j) := fun j ↦ ((isFreeIrreducible_def _).mp (hN_irred j)).1
  obtain ⟨U, hUstrict, hU0, hUlast, hUsep, hUmin⟩ := exists_chain_of_isEquiv_finFreeProduct hM_eq
  obtain ⟨V, hVstrict, hV0, hVlast, hVsep, hVmin⟩ := exists_chain_of_isEquiv_finFreeProduct hN_eq
  have hUirred : ∀ i : Fin k, IsFreeIrreducible (minor M (U i.castSucc) (U i.succ)) := fun i ↦
    (isEquiv_isFreeIrreducible_iff (hUmin i)).mpr (hM_irred i)
  have hVirred : ∀ j : Fin r, IsFreeIrreducible (minor M (V j.castSucc) (V j.succ)) := fun j ↦
    (isEquiv_isFreeIrreducible_iff (hVmin j)).mpr (hN_irred j)
  obtain ⟨a, ha_strict, ha0, halast, haU⟩ :=
    irred_chain_contains_primaryFlag hUstrict hU0 hUlast hUsep hUirred
  obtain ⟨b, hb_strict, hb0, hblast, hbV⟩ :=
    irred_chain_contains_primaryFlag hVstrict hV0 hVlast hVsep hVirred
  have hstep : ∀ j : Fin (primaryFlagLength M),
      ((a j.succ).1 - (a j.castSucc).1 = (b j.succ).1 - (b j.castSucc).1) ∧
      ∀ (d : ℕ) (hd : (a j.castSucc).1 + d < (a j.succ).1)
        (hd' : (b j.castSucc).1 + d < (b j.succ).1),
        (M_fam ⟨(a j.castSucc).1 + d, by omega⟩).IsEquiv
          (N_fam ⟨(b j.castSucc).1 + d, by omega⟩) := by
    intro j
    have ha_lt : (a j.castSucc).1 < (a j.succ).1 := ha_strict (Fin.castSucc_lt_succ (i := j))
    have hb_lt : (b j.castSucc).1 < (b j.succ).1 := hb_strict (Fin.castSucc_lt_succ (i := j))
    by_cases hcov : ∀ D ∈ dLattice M,
        primaryFlag M j.castSucc ≤ D → D ≤ primaryFlag M j.succ →
          D = primaryFlag M j.castSucc ∨ D = primaryFlag M j.succ
    · obtain ⟨ha_len, ha_stats⟩ := irred_chain_interval_stats hUstrict hUsep hUirred haU j hcov
      obtain ⟨hb_len, hb_stats⟩ := irred_chain_interval_stats hVstrict hVsep hVirred hbV j hcov
      have hdim_le : Module.finrank F (primaryFlag M j.castSucc) ≤
          Module.finrank F (primaryFlag M j.succ) :=
        Submodule.finrank_mono ((primaryFlag_strictMono M).monotone (Fin.castSucc_le_succ j))
      refine ⟨by omega, fun d hd hd' ↦ ?_⟩
      obtain ⟨hdimA, hrkA⟩ := ha_stats d hd
      obtain ⟨hdimB, hrkB⟩ := hb_stats d hd'
      have heq_min := isEquiv_of_finrank_eq_one_of_rank_eq hdimA hdimB (hrkA.trans hrkB.symm)
      exact (hUmin ⟨(a j.castSucc).1 + d, by omega⟩).symm.trans
        (heq_min.trans (hVmin ⟨(b j.castSucc).1 + d, by omega⟩))
    · push Not at hcov
      rcases hcov with ⟨D, hD, hD1, hD2, hne1, hne2⟩
      have hncov := primaryFlag_interval_of_not_covers M j
        ⟨D, hD, lt_of_le_of_ne hD1 (Ne.symm hne1), lt_of_le_of_ne hD2 hne2⟩
      have hstep1 : ∀ {m : ℕ} {W : Fin (m + 1) → Submodule F E} {c : Fin (primaryFlagLength M + 1) →
          Fin (m + 1)}, StrictMono W → (∀ i, IsFreeSeparator M (W i)) →
          (∀ i, W (c i) = primaryFlag M i) → (c j.castSucc).1 < (c j.succ).1 →
          (c j.succ).1 = (c j.castSucc).1 + 1 := by
        intro m W c hWs hWsep hc hc_lt; by_contra hne
        let mid : Fin (m + 1) := ⟨(c j.castSucc).1 + 1, by omega⟩
        have h1 : primaryFlag M j.castSucc < W mid :=
          hc j.castSucc ▸ hWs (Fin.lt_def.mpr (by simp [mid]))
        have h2 : W mid < primaryFlag M j.succ :=
          hc j.succ ▸ hWs (Fin.lt_def.mpr (by simp [mid]; omega))
        rcases hncov.1 (W mid) h1.le h2.le (hWsep mid) with h | h
        · exact h1.ne' h
        · exact h2.ne h
      have ha1 := hstep1 hUstrict hUsep haU ha_lt
      have hb1 := hstep1 hVstrict hVsep hbV hb_lt
      refine ⟨by omega, fun d hd hd' ↦ ?_⟩
      obtain rfl : d = 0 := by omega
      have hU_eq := (hUmin ⟨(a j.castSucc).1 + 0, by omega⟩).symm
      have hV_eq := hVmin ⟨(b j.castSucc).1 + 0, by omega⟩
      rw [show (⟨(a j.castSucc).1 + 0, by omega⟩ : Fin k).castSucc = a j.castSucc from
            Fin.ext (by simp),
          show (⟨(a j.castSucc).1 + 0, by omega⟩ : Fin k).succ = a j.succ from
            Fin.ext (by simp [ha1]),
          haU j.castSucc, haU j.succ] at hU_eq
      rw [show (⟨(b j.castSucc).1 + 0, by omega⟩ : Fin r).castSucc = b j.castSucc from
            Fin.ext (by simp),
          show (⟨(b j.castSucc).1 + 0, by omega⟩ : Fin r).succ = b j.succ from
            Fin.ext (by simp [hb1]),
          hbV j.castSucc, hbV j.succ] at hV_eq
      exact hU_eq.trans hV_eq
  have hab_eq : ∀ j : Fin (primaryFlagLength M + 1), (a j).1 = (b j).1 := fun j ↦ by
    induction j using Fin.induction with
    | zero => simp [ha0, hb0]
    | succ j ih =>
        have hdiff := (hstep j).1
        have ha_lt : (a j.castSucc).1 < (a j.succ).1 := ha_strict (Fin.castSucc_lt_succ (i := j))
        have hb_lt : (b j.castSucc).1 < (b j.succ).1 := hb_strict (Fin.castSucc_lt_succ (i := j))
        omega
  have hkr : k = r := by
    have h := hab_eq (Fin.last (primaryFlagLength M))
    simpa [halast, hblast] using h
  refine ⟨hkr, fun i ↦ ?_⟩
  have hex : ∃ j : Fin (primaryFlagLength M), (a j.castSucc).1 ≤ i.1 ∧ i.1 < (a j.succ).1 := by
    by_cases hmem : i.castSucc ∈ Set.range a
    · rcases hmem with ⟨j, hj⟩
      have hj_lt : j.1 < primaryFlagLength M := by
        by_contra hge
        have hlast : j = Fin.last (primaryFlagLength M) :=
          Fin.ext (by simp [Fin.val_last]; omega)
        rw [hlast, halast] at hj
        have hval := congrArg Fin.val hj
        simp at hval; omega
      refine ⟨⟨j.1, hj_lt⟩, ?_, ?_⟩
      · have : (⟨j.1, hj_lt⟩ : Fin (primaryFlagLength M)).castSucc = j := Fin.ext rfl
        rw [this, hj]; exact le_rfl
      · have hlt := ha_strict (Fin.castSucc_lt_succ (i := (⟨j.1, hj_lt⟩ : Fin _)))
        have : (⟨j.1, hj_lt⟩ : Fin (primaryFlagLength M)).castSucc = j := Fin.ext rfl
        rw [this, hj] at hlt; exact hlt
    · obtain ⟨j, h1, h2⟩ := exists_strictMono_Ioo_of_not_mem_range ha_strict
        (ha0 ▸ Fin.zero_le _) (halast ▸ Fin.le_last _) hmem (fun r ↦ le_total _ _)
      exact ⟨j, le_of_lt h1, h2⟩
  rcases hex with ⟨j, h1, h2⟩
  have hab_j := hab_eq j.castSucc
  have hab_js := hab_eq j.succ
  have heq := (hstep j).2 (i.1 - (a j.castSucc).1) (by omega) (by omega)
  have hi1 : (⟨(a j.castSucc).1 + (i.1 - (a j.castSucc).1), by omega⟩ : Fin k) = i :=
    Fin.ext (by simp; omega)
  have hi2 : (⟨(b j.castSucc).1 + (i.1 - (a j.castSucc).1), by omega⟩ : Fin r) =
      Fin.cast hkr i := Fin.ext (by simp; omega)
  rwa [hi1, hi2] at heq

end UniqueIrreducibleAndCancellation

end

end

end Papers.arxiv_2412_13025
