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

public import Papers.arxiv_2412_13025.Defs
public import Papers.arxiv_2412_13025.FreeProduct
public import Papers.arxiv_2412_13025.AlgebraicProps

import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Unique Factorization of $q$-Matroids under the Free Product (Section 4.2)

This module formalizes Section 4.2 of Alfarano, Byrne, and Fulcher (*The Free Product of
$q$-Matroids*, `arXiv:2412.13025`), proving the free-separator characterization of free products,
irreducibility criteria via free separators and pinchpoints of $\mathcal{D}(M)$, the lattice
isomorphism for free-separator intervals, and the primary flag (Lemma 4.31); unique primary
factorization, unique irreducible factorization, cancellation, counting bounds, and the Vámos
example follow in `PrimaryFactorization` and `FactorizationCorollaries`.

All proofs use only standard Lean axioms.
-/

namespace Papers.arxiv_2412_13025

public section

noncomputable section

universe u v

/-! ### 0. Shared Linear-Algebraic and Minor Helpers -/

section Helpers

variable {F : Type*} [DivisionRing F]

private lemma exists_split_linearEquiv {E : Type*} [AddCommGroup E] [Module F E]
    (A : Submodule F E) :
    ∃ e : (A × (E ⧸ A)) ≃ₗ[F] E,
      (∀ a : A, e (a, 0) = a.1) ∧ (∀ p : A × (E ⧸ A), A.mkQ (e p) = p.2) := by
  obtain ⟨K, hK⟩ := Submodule.exists_isCompl A
  let fK : K →ₗ[F] E ⧸ A := A.mkQ.comp K.subtype
  have hfK : Function.Bijective fK := ⟨by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]; rintro ⟨k, hk⟩ h
    exact Subtype.ext (by
      have hm : k ∈ A ⊓ K := ⟨(Submodule.Quotient.mk_eq_zero A).mp h, hk⟩
      rwa [hK.inf_eq_bot, Submodule.mem_bot] at hm), fun q ↦ by
    rcases Submodule.Quotient.mk_surjective A q with ⟨x, rfl⟩
    rcases Submodule.mem_sup.mp (hK.sup_eq_top ▸ Submodule.mem_top : x ∈ A ⊔ K) with
      ⟨a, ha, k, hk, rfl⟩
    exact ⟨⟨k, hk⟩, by
      change A.mkQ k = A.mkQ (a + k)
      simp [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero A).mpr ha]⟩⟩
  let eK : (E ⧸ A) ≃ₗ[F] K := (LinearEquiv.ofBijective fK hfK).symm
  have heK : ∀ q : E ⧸ A, A.mkQ (eK q).1 = q := (LinearEquiv.ofBijective fK hfK).apply_symm_apply
  let eFun : (A × (E ⧸ A)) →ₗ[F] E := A.subtype.coprod (K.subtype.comp eK.toLinearMap)
  have heFun : Function.Bijective eFun := ⟨by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]; rintro ⟨a, q⟩ hp
    have hsum : a.1 + (eK q).1 = 0 := hp
    have hq : q = 0 := by
      have h := congrArg A.mkQ hsum
      rw [map_add, map_zero, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero A).mpr a.2,
        zero_add, heK] at h; exact h
    subst hq; exact Prod.ext (Subtype.ext (by simpa using hsum)) rfl, fun x ↦ by
    rcases Submodule.mem_sup.mp (hK.sup_eq_top ▸ Submodule.mem_top : x ∈ A ⊔ K) with
      ⟨a, ha, k, hk, rfl⟩
    refine ⟨(⟨a, ha⟩, A.mkQ k), ?_⟩
    have hk_eq := (LinearEquiv.ofBijective fK hfK).symm_apply_apply ⟨k, hk⟩
    change eK (A.mkQ k) = ⟨k, hk⟩ at hk_eq
    change a + (eK (A.mkQ k)).1 = a + k; rw [hk_eq]⟩
  refine ⟨LinearEquiv.ofBijective eFun heFun, fun a ↦ by change a.1 + (eK 0).1 = a.1; simp,
    fun ⟨a, q⟩ ↦ by
      change A.mkQ (a.1 + (eK q).1) = q
      rw [map_add, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero A).mpr a.2, zero_add, heK]⟩

private lemma finrank_comap_mkQ {E : Type*} [AddCommGroup E] [Module F E] [FiniteDimensional F E]
    (V : Submodule F E) (W : Submodule F (E ⧸ V)) :
    Module.finrank F ↥(W.comap V.mkQ) = Module.finrank F W + Module.finrank F V := by
  let g : ↥(W.comap V.mkQ) →ₗ[F] (E ⧸ V) := V.mkQ.comp (W.comap V.mkQ).subtype
  have hrange : LinearMap.range g = W := by
    ext q; simp only [g, LinearMap.mem_range, LinearMap.comp_apply, Submodule.coe_subtype,
      Submodule.mkQ_apply, Subtype.exists]
    exact ⟨fun ⟨_, hx, h⟩ ↦ h ▸ hx, fun hq ↦ by
      rcases Submodule.Quotient.mk_surjective V q with ⟨x, rfl⟩; exact ⟨x, hq, rfl⟩⟩
  have hker : (LinearMap.ker g).map (W.comap V.mkQ).subtype = V := by
    ext x; simp only [g, Submodule.mem_map, LinearMap.mem_ker, LinearMap.comp_apply,
      Submodule.coe_subtype, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_comap, Subtype.exists]
    exact ⟨fun ⟨_, _, haV, hax⟩ ↦ hax ▸ haV, fun hxV ↦ ⟨x, by
      change V.mkQ x ∈ W; rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero V).mpr hxV]
      exact W.zero_mem, hxV, rfl⟩⟩
  have hker_dim : Module.finrank F (LinearMap.ker g) = Module.finrank F V :=
    (Submodule.equivMapOfInjective _ (W.comap V.mkQ).injective_subtype _).finrank_eq.trans
      (congrArg (fun S : Submodule F E ↦ Module.finrank F S) hker)
  have hdim := LinearMap.finrank_range_add_finrank_ker g
  rw [hrange, hker_dim] at hdim; exact hdim.symm

private lemma finrank_map_mkQ_of_le {E : Type*} [AddCommGroup E] [Module F E]
    [FiniteDimensional F E] {A X : Submodule F E} (hAX : A ≤ X) :
    Module.finrank F ↥(X.map A.mkQ) + Module.finrank F A = Module.finrank F X := by
  have hcomap : (X.map A.mkQ).comap A.mkQ = X := by
    rw [Submodule.comap_map_mkQ, sup_eq_right.mpr hAX]
  have h := finrank_comap_mkQ A (X.map A.mkQ)
  rw [hcomap] at h; exact h.symm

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

private lemma map_symm_map_eq {E₁ E₂ : Type*} [AddCommGroup E₁] [Module F E₁]
    [AddCommGroup E₂] [Module F E₂] (e : E₁ ≃ₗ[F] E₂) (W : Submodule F E₂) :
    (W.map e.symm.toLinearMap).map e.toLinearMap = W := by
  rw [← Submodule.map_comp]; ext y; simp

private lemma map_map_symm_eq {E₁ E₂ : Type*} [AddCommGroup E₁] [Module F E₁]
    [AddCommGroup E₂] [Module F E₂] (e : E₁ ≃ₗ[F] E₂) (V : Submodule F E₁) :
    (V.map e.toLinearMap).map e.symm.toLinearMap = V := by
  rw [← Submodule.map_comp]; ext x; simp

private lemma split_map_prod_bot {E : Type*} [AddCommGroup E] [Module F E]
    {A : Submodule F E} (e : (A × (E ⧸ A)) ≃ₗ[F] E)
    (he_inl : ∀ a : A, e (a, 0) = a.1) (he_mkQ : ∀ p : A × (E ⧸ A), A.mkQ (e p) = p.2)
    {Z : Submodule F E} (hZA : Z ≤ A) :
    Z.map e.symm.toLinearMap = (Z.comap A.subtype).prod (⊥ : Submodule F (E ⧸ A)) := by
  ext ⟨a, q⟩
  simp only [Submodule.mem_map, Submodule.mem_prod, Submodule.mem_comap, Submodule.subtype_apply,
    Submodule.mem_bot, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨z, hzZ, hze⟩
    have hz_eq : e (a, q) = z := by rw [← hze, e.apply_symm_apply]
    have hq : q = 0 := by
      have h1 := he_mkQ (a, q)
      rw [hz_eq, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero A).mpr (hZA hzZ)] at h1
      exact h1.symm
    subst hq; rw [he_inl] at hz_eq; exact ⟨hz_eq ▸ hzZ, rfl⟩
  · rintro ⟨haZ, rfl⟩
    exact ⟨a.1, haZ, by rw [← he_inl a, e.symm_apply_apply]⟩

private lemma split_map_top_prod {E : Type*} [AddCommGroup E] [Module F E]
    {A : Submodule F E} (e : (A × (E ⧸ A)) ≃ₗ[F] E)
    (he_mkQ : ∀ p : A × (E ⧸ A), A.mkQ (e p) = p.2)
    {Z : Submodule F E} (hAZ : A ≤ Z) :
    Z.map e.symm.toLinearMap = (⊤ : Submodule F A).prod (Z.map A.mkQ) := by
  ext ⟨a, q⟩
  simp only [Submodule.mem_map, Submodule.mem_prod, Submodule.mem_top, true_and,
    LinearEquiv.coe_coe]
  constructor
  · rintro ⟨z, hzZ, hze⟩
    have hz_eq : e (a, q) = z := by rw [← hze, e.apply_symm_apply]
    exact ⟨z, hzZ, by rw [← hz_eq, he_mkQ]⟩
  · rintro ⟨z, hzZ, hzq⟩
    have hdiff : e (a, q) - z ∈ A := by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, he_mkQ, hzq, sub_self]
    exact ⟨e (a, q), by simpa using add_mem (hAZ hdiff) hzZ, e.symm_apply_apply (a, q)⟩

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

end Helpers

/-! ### 1. Free Separators, Free Products, and Irreducibility -/

section FreeSeparators

variable {F E E₁ E₂ : Type*} [Field F]
  [AddCommGroup E] [Module F E] [FiniteDimensional F E]
  [AddCommGroup E₁] [Module F E₁] [FiniteDimensional F E₁]
  [AddCommGroup E₂] [Module F E₂] [FiniteDimensional F E₂]

private lemma restrict_isCyclicFlat_of_le (M : QMatroid F E) {A Z : Submodule F E}
    (hZA : Z ≤ A) (hZ : M.IsCyclicFlat Z) :
    (M.restrict A).IsCyclicFlat (Z.comap A.subtype) := by
  have hmapZ : (Z.comap A.subtype).map A.subtype = Z := by
    rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr hZA]
  rw [QMatroid.isCyclicFlat_iff_isFlat_and_isCyclic]
  refine ⟨(QMatroid.isFlat_def _ _).mpr fun x hx ↦ ?_,
    (QMatroid.isCyclic_iff_forall_codim_one _ _).mpr fun W hWZ hdim ↦ ?_⟩
  · have hsup : ((Z.comap A.subtype) ⊔ F ∙ x).map A.subtype = Z ⊔ F ∙ x.1 := by
      rw [Submodule.map_sup, hmapZ, Submodule.map_span, Set.image_singleton]; rfl
    rw [QMatroid.restrict_rk_apply, QMatroid.restrict_rk_apply, hmapZ, hsup]
    exact (QMatroid.isFlat_def M Z).mp hZ.isFlat x.1 hx
  · have hWle : W.map A.subtype ≤ Z := hmapZ ▸ Submodule.map_mono hWZ
    have hdimW : Module.finrank F ↥(W.map A.subtype) = Module.finrank F W :=
      (Submodule.equivMapOfInjective A.subtype A.injective_subtype W).finrank_eq.symm
    have hdimZ := (Submodule.equivMapOfInjective A.subtype A.injective_subtype
      (Z.comap A.subtype)).finrank_eq.symm
    rw [hmapZ] at hdimZ
    rw [QMatroid.restrict_rk_apply, QMatroid.restrict_rk_apply, hmapZ]
    exact (QMatroid.isCyclic_iff_forall_codim_one M Z).mp hZ.isCyclic
      (W.map A.subtype) hWle (by omega)

private lemma contract_isCyclicFlat_of_le (M : QMatroid F E) {A Z : Submodule F E}
    (hAZ : A ≤ Z) (hZ : M.IsCyclicFlat Z) :
    (M.contract A).IsCyclicFlat (Z.map A.mkQ) := by
  have hcomapZ : (Z.map A.mkQ).comap A.mkQ = Z := by
    rw [Submodule.comap_map_mkQ, sup_eq_right.mpr hAZ]
  rw [QMatroid.isCyclicFlat_iff_isFlat_and_isCyclic]
  refine ⟨(QMatroid.isFlat_def _ _).mpr fun q hq ↦ ?_,
    (QMatroid.isCyclic_iff_forall_codim_one _ _).mpr fun W hWZ hdim ↦ ?_⟩
  · rcases Submodule.Quotient.mk_surjective A q with ⟨x, rfl⟩
    have hxZ : x ∉ Z := fun hx ↦ hq ⟨x, hx, rfl⟩
    have hsup : (Z.map A.mkQ ⊔ F ∙ Submodule.Quotient.mk (p := A) x).comap A.mkQ = Z ⊔ F ∙ x := by
      ext y; simp only [Submodule.mem_comap, Submodule.mkQ_apply, Submodule.mem_sup,
        Submodule.mem_map, Submodule.mem_span_singleton]
      constructor
      · rintro ⟨_, ⟨z, hzZ, rfl⟩, _, ⟨c, rfl⟩, hEq⟩
        have hsub : y - (z + c • x) ∈ A := by
          rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, map_add, map_smul]
          simp [Submodule.mkQ_apply, hEq]
        exact ⟨z + (y - (z + c • x)), add_mem hzZ (hAZ hsub), c • x, ⟨c, rfl⟩, by abel⟩
      · rintro ⟨z, hzZ, _, ⟨c, rfl⟩, rfl⟩
        exact ⟨Submodule.Quotient.mk z, ⟨z, hzZ, rfl⟩, c • Submodule.Quotient.mk x, ⟨c, rfl⟩,
          by simp⟩
    rw [QMatroid.contract_rk_apply, QMatroid.contract_rk_apply, hcomapZ, hsup]
    have hlt := (QMatroid.isFlat_def M Z).mp hZ.isFlat x hxZ
    have hle := M.rk_mono hAZ; omega
  · have hWle : W.comap A.mkQ ≤ Z := hcomapZ ▸ Submodule.comap_mono hWZ
    have hdimW := finrank_comap_mkQ A W
    have hdimZ := finrank_map_mkQ_of_le hAZ
    rw [QMatroid.contract_rk_apply, QMatroid.contract_rk_apply, hcomapZ,
      (QMatroid.isCyclic_iff_forall_codim_one M Z).mp hZ.isCyclic (W.comap A.mkQ) hWle (by omega)]

/-- Every equivalence of $q$-matroids preserves free separators. -/
theorem equiv_map_isFreeSeparator_iff {M₁ : QMatroid F E₁} {M₂ : QMatroid F E₂}
    (e : M₁.Equiv M₂) (A : Submodule F E₁) :
    IsFreeSeparator M₂ (A.map e.toLinearEquiv.toLinearMap) ↔ IsFreeSeparator M₁ A := by
  rw [isFreeSeparator_def, isFreeSeparator_def]
  have hmono := Submodule.map_le_map_iff_of_injective e.toLinearEquiv.injective
  refine ⟨fun h Z hZ ↦ (h _ ((e.map_isCyclicFlat_iff Z).mpr hZ)).imp
      (hmono _ _).mp (hmono _ _).mp, fun h Z hZ ↦ ?_⟩
  set Z' := Z.map e.toLinearEquiv.symm.toLinearMap
  have hZ' : Z'.map e.toLinearEquiv.toLinearMap = Z := map_symm_map_eq e.toLinearEquiv Z
  exact (h Z' ((e.map_isCyclicFlat_iff Z').mp (hZ'.symm ▸ hZ))).imp
    (fun hle ↦ hZ' ▸ Submodule.map_mono hle) (fun hle ↦ hZ' ▸ Submodule.map_mono hle)

/-- `⊤ × ⊥` is always a free separator of `freeProduct M₁ M₂`. -/
theorem freeProduct_isFreeSeparator_top_prod_bot (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂) :
    IsFreeSeparator (freeProduct M₁ M₂) ((⊤ : Submodule F E₁).prod (⊥ : Submodule F E₂)) := by
  rw [isFreeSeparator_def]
  intro Z hZ
  rw [freeProduct_isCyclicFlat_iff, mem_freeProductCyclicFlatsBase_iff] at hZ
  rcases hZ with (⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩) | ⟨rfl, _, _⟩
  · exact Or.inl (Submodule.prod_mono le_top le_rfl)
  · exact Or.inr (Submodule.prod_mono le_rfl bot_le)
  · exact Or.inl le_rfl

/-- Theorem 4.19 (`thm:free_sep_free_prod`), general splitting form: for any linear splitting
`e : (A × (E ⧸ A)) ≃ₗ[F] E` respecting the inclusion of `A` and projection onto `E ⧸ A`,
`M = ((M | A) □ (M / A)).mapEquiv e` if and only if `A` is a free separator of `M`. -/
theorem eq_mapEquiv_freeProduct_restrict_contract_iff_isFreeSeparator
    (M : QMatroid F E) (A : Submodule F E) (e : (A × (E ⧸ A)) ≃ₗ[F] E)
    (he_inl : ∀ a : A, e (a, 0) = a.1) (he_mkQ : ∀ p : A × (E ⧸ A), A.mkQ (e p) = p.2) :
    M = (freeProduct (M.restrict A) (M.contract A)).mapEquiv e ↔ IsFreeSeparator M A := by
  set P := freeProduct (M.restrict A) (M.contract A)
  set N := P.mapEquiv e
  have htop_map : ((⊤ : Submodule F A).prod (⊥ : Submodule F (E ⧸ A))).map e.toLinearMap = A := by
    ext x; simp only [Submodule.mem_map, Submodule.mem_prod, Submodule.mem_top, true_and,
      Submodule.mem_bot, LinearEquiv.coe_coe]
    exact ⟨fun ⟨⟨a, q⟩, hq, hax⟩ ↦ by subst hq; rw [he_inl] at hax; exact hax ▸ a.2,
      fun hxA ↦ ⟨(⟨x, hxA⟩, 0), rfl, he_inl ⟨x, hxA⟩⟩⟩
  constructor
  · intro hEq
    rw [hEq, ← htop_map]
    exact (equiv_map_isFreeSeparator_iff (P.mapEquivEquiv e) _).mpr
      (freeProduct_isFreeSeparator_top_prod_bot (M.restrict A) (M.contract A))
  · intro hSep
    have hle_N : ∀ W : Submodule F E, M.rk W ≤ N.rk W := fun W ↦ by
      have hw := (isWeakIso_def _ _ _).mp
        (freeProduct_restrict_contract_weakIso M A e he_inl he_mkQ) (W.map e.symm.toLinearMap)
      rwa [linearEquivSubmoduleOrderIso_apply, map_symm_map_eq] at hw
    have hZ_sub : ∀ Z : Submodule F E, M.IsCyclicFlat Z → N.IsCyclicFlat Z ∧ M.rk Z = N.rk Z := by
      intro Z hZ
      have hcf_iff : N.IsCyclicFlat Z ↔ P.IsCyclicFlat (Z.map e.symm.toLinearMap) := by
        have h := (P.mapEquivEquiv e).map_isCyclicFlat_iff (Z.map e.symm.toLinearMap)
        change N.IsCyclicFlat ((Z.map e.symm.toLinearMap).map e.toLinearMap) ↔ _ at h
        rwa [map_symm_map_eq] at h
      rw [hcf_iff, QMatroid.mapEquiv_rk_apply P e Z]
      by_cases hEqA : Z = A
      · subst hEqA
        have hcomap_top : Z.comap Z.subtype = ⊤ := by ext x; simp
        have hbot_eq : Z.map Z.mkQ = ⊥ := by
          ext q; simp only [Submodule.mem_map, Submodule.mem_bot, Submodule.mkQ_apply]
          exact ⟨fun ⟨x, hx, hq⟩ ↦ hq ▸ (Submodule.Quotient.mk_eq_zero Z).mpr hx,
            fun hq ↦ ⟨0, Z.zero_mem, hq.symm⟩⟩
        rw [split_map_prod_bot e he_inl he_mkQ le_rfl, hcomap_top, freeProduct_isCyclicFlat_iff,
          freeProduct_rk_prod_bot, QMatroid.restrict_rk_apply, Submodule.map_top,
          Submodule.range_subtype]
        refine ⟨Or.inr ⟨rfl, ?_, ?_⟩, rfl⟩
        · exact (isColoopless_iff_isCyclicFlat_top _).mpr
            (hcomap_top ▸ restrict_isCyclicFlat_of_le M le_rfl hZ)
        · exact (isLoopless_iff_isCyclicFlat_bot _).mpr
            (hbot_eq ▸ contract_isCyclicFlat_of_le M le_rfl hZ)
      · rcases (isFreeSeparator_def M A).mp hSep Z hZ with hZA | hAZ
        · rw [split_map_prod_bot e he_inl he_mkQ hZA, freeProduct_isCyclicFlat_iff,
            mem_freeProductCyclicFlatsBase_iff, freeProduct_rk_prod_bot,
            QMatroid.restrict_rk_apply, Submodule.map_comap_eq, Submodule.range_subtype,
            inf_eq_right.mpr hZA]
          have hne : Z.comap A.subtype ≠ ⊤ := fun ht ↦ hEqA (le_antisymm hZA fun x hxA ↦ by
            have : (⟨x, hxA⟩ : A) ∈ Z.comap A.subtype := ht.symm ▸ Submodule.mem_top; exact this)
          exact ⟨Or.inl (Or.inl ⟨Z.comap A.subtype,
            restrict_isCyclicFlat_of_le M hZA hZ, hne, rfl⟩), rfl⟩
        · rw [split_map_top_prod e he_mkQ hAZ, freeProduct_isCyclicFlat_iff,
            mem_freeProductCyclicFlatsBase_iff, freeProduct_rk_top_prod, QMatroid.rank_def,
            QMatroid.restrict_rk_apply, Submodule.map_top, Submodule.range_subtype,
            QMatroid.contract_rk_apply, Submodule.comap_map_mkQ, sup_eq_right.mpr hAZ]
          have hne : Z.map A.mkQ ≠ ⊥ := fun hb ↦ hEqA (le_antisymm (fun x hxZ ↦ by
            have hq : A.mkQ x ∈ (⊥ : Submodule F (E ⧸ A)) := hb ▸ ⟨x, hxZ, rfl⟩
            exact (Submodule.Quotient.mk_eq_zero A).mp hq) hAZ)
          have hle := M.rk_mono hAZ
          exact ⟨Or.inl (Or.inr ⟨Z.map A.mkQ,
            contract_isCyclicFlat_of_le M hAZ hZ, hne, rfl⟩), by omega⟩
    have hN_le : ∀ W : Submodule F E, N.rk W ≤ M.rk W :=
      (isWeakIso_def _ _ _).mp (id_isWeakIso_of_cyclicFlat_subset
        (fun Z hZ ↦ (hZ_sub Z hZ).1) (fun Z hZ ↦ (hZ_sub Z hZ).2))
    exact QMatroid.ext_rk fun W ↦ le_antisymm (hle_N W) (hN_le W)

end FreeSeparators

/-- Canonical linear splitting `(E₁ × 0) × ((E₁ × E₂) ⧸ (E₁ × 0)) ≃ₗ[F] E₁ × E₂`. -/
def prodInlSplitEquiv (F E₁ E₂ : Type*) [DivisionRing F]
    [AddCommGroup E₁] [Module F E₁] [AddCommGroup E₂] [Module F E₂] :
    (LinearMap.range (LinearMap.inl F E₁ E₂) ×
      ((E₁ × E₂) ⧸ LinearMap.range (LinearMap.inl F E₁ E₂))) ≃ₗ[F] (E₁ × E₂) :=
  let e₁ := (LinearEquiv.ofInjective (LinearMap.inl F E₁ E₂) LinearMap.inl_injective).symm
  let f₂ := (LinearMap.range (LinearMap.inl F E₁ E₂)).liftQ (LinearMap.snd F E₁ E₂)
    (fun _ ⟨_, h⟩ ↦ by subst h; simp)
  have hf₂ : Function.Bijective f₂ := ⟨by
    rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ, eq_bot_iff]
    rintro q ⟨⟨x, y⟩, hy, rfl⟩; change y = 0 at hy; subst hy
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩,
    fun y ↦ ⟨Submodule.Quotient.mk (0, y), rfl⟩⟩
  e₁.prodCongr (LinearEquiv.ofBijective f₂ hf₂)

section FreeSeparatorsCont

variable {F E E₁ E₂ : Type*} [Field F]
  [AddCommGroup E] [Module F E] [FiniteDimensional F E]
  [AddCommGroup E₁] [Module F E₁] [FiniteDimensional F E₁]
  [AddCommGroup E₂] [Module F E₂] [FiniteDimensional F E₂]

/-- Theorem 4.19 (`thm:free_sep_free_prod`), product-space form on `E₁ × E₂`. -/
theorem eq_freeProduct_restrict_contract_iff_isFreeSeparator (M : QMatroid F (E₁ × E₂)) :
    let E10 := LinearMap.range (LinearMap.inl F E₁ E₂)
    M = (freeProduct (M.restrict E10) (M.contract E10)).mapEquiv (prodInlSplitEquiv F E₁ E₂) ↔
      IsFreeSeparator M E10 := by
  intro E10
  refine eq_mapEquiv_freeProduct_restrict_contract_iff_isFreeSeparator M E10
    (prodInlSplitEquiv F E₁ E₂) ?_ ?_
  · rintro ⟨⟨x, y⟩, ⟨a, ha⟩⟩
    simp only [LinearMap.inl_apply, Prod.mk.injEq] at ha; rcases ha with ⟨rfl, rfl⟩
    change ((LinearEquiv.ofInjective (LinearMap.inl F E₁ E₂) LinearMap.inl_injective).symm
      ⟨(a, 0), ⟨a, rfl⟩⟩, (0 : E₂)) = (a, 0)
    ext
    · exact (LinearEquiv.ofInjective (LinearMap.inl F E₁ E₂)
        LinearMap.inl_injective).symm_apply_apply a
    · rfl
  · rintro ⟨⟨⟨x, y⟩, ⟨a, ha⟩⟩, q⟩
    rcases Submodule.Quotient.mk_surjective E10 q with ⟨⟨u, v⟩, rfl⟩
    change Submodule.Quotient.mk ((LinearEquiv.ofInjective (LinearMap.inl F E₁ E₂)
      LinearMap.inl_injective).symm ⟨(x, y), ⟨a, ha⟩⟩, v) = Submodule.Quotient.mk (u, v)
    rw [Submodule.Quotient.eq]
    refine ⟨(LinearEquiv.ofInjective (LinearMap.inl F E₁ E₂)
      LinearMap.inl_injective).symm ⟨(x, y), ⟨a, ha⟩⟩ - u, ?_⟩
    ext <;> simp

/-- If `A` is a free separator of `M`, then `M ≅ (M | A) □ (M / A)`. -/
theorem isEquiv_freeProduct_restrict_contract_of_isFreeSeparator
    {M : QMatroid F E} {A : Submodule F E} (hA : IsFreeSeparator M A) :
    M.IsEquiv (freeProduct (M.restrict A) (M.contract A)) := by
  obtain ⟨e, he_inl, he_mkQ⟩ := exists_split_linearEquiv (F := F) A
  have hEq :=
    (eq_mapEquiv_freeProduct_restrict_contract_iff_isFreeSeparator M A e he_inl he_mkQ).mpr hA
  exact ((QMatroid.isEquiv_iff_exists_mapEquiv _ _).mpr ⟨e, hEq.symm⟩).symm

private lemma nontrivial_freeSeparator_of_freeProduct_equiv {M : QMatroid F E}
    {M₁ : QMatroid F E₁} {M₂ : QMatroid F E₂} [Nontrivial E₁] [Nontrivial E₂]
    (e : M.Equiv (freeProduct M₁ M₂)) :
    ∃ B : Submodule F E, B ≠ ⊥ ∧ B ≠ ⊤ ∧ IsFreeSeparator M B := by
  let B : Submodule F E :=
    ((⊤ : Submodule F E₁).prod (⊥ : Submodule F E₂)).map e.toLinearEquiv.symm.toLinearMap
  have hBmap : B.map e.toLinearEquiv.toLinearMap =
      (⊤ : Submodule F E₁).prod (⊥ : Submodule F E₂) := map_symm_map_eq e.toLinearEquiv _
  refine ⟨B, ?_, ?_, (equiv_map_isFreeSeparator_iff e B).mp
    (hBmap ▸ freeProduct_isFreeSeparator_top_prod_bot M₁ M₂)⟩
  · intro hbot; rw [hbot, Submodule.map_bot] at hBmap
    obtain ⟨a, ha⟩ := exists_ne (0 : E₁)
    have hmem : (a, (0 : E₂)) ∈ (⊤ : Submodule F E₁).prod (⊥ : Submodule F E₂) := ⟨trivial, rfl⟩
    rw [← hBmap, Submodule.mem_bot, Prod.mk_eq_zero] at hmem; exact ha hmem.1
  · intro htop; rw [htop, Submodule.map_top, LinearEquiv.range] at hBmap
    obtain ⟨b, hb⟩ := exists_ne (0 : E₂)
    have hmem : ((0 : E₁), b) ∈ (⊤ : Submodule F (E₁ × E₂)) := trivial
    rw [hBmap, Submodule.mem_prod, Submodule.mem_bot] at hmem; exact hb hmem.2

omit [FiniteDimensional F E] in
private lemma nontrivial_of_ne_bot {A : Submodule F E} (hA0 : A ≠ ⊥) : Nontrivial A := by
  by_contra h; rw [not_nontrivial_iff_subsingleton] at h
  exact hA0 (eq_bot_iff.mpr fun x hx ↦
    (Submodule.mem_bot F).mpr (congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : A) 0)))

omit [FiniteDimensional F E] in
private lemma nontrivial_quot_of_ne_top {A : Submodule F E} (hAt : A ≠ ⊤) :
    Nontrivial (E ⧸ A) := by
  by_contra h; rw [not_nontrivial_iff_subsingleton] at h
  exact hAt (eq_top_iff.mpr fun x _ ↦
    (Submodule.Quotient.mk_eq_zero A).mp (Subsingleton.elim (Submodule.Quotient.mk x) 0))

/-- `IsFreeReducible M` holds iff `M` has a nontrivial free separator. -/
theorem isFreeReducible_iff_exists_nontrivial_freeSeparator (M : QMatroid F E) :
    IsFreeReducible M ↔ ∃ A : Submodule F E, A ≠ ⊥ ∧ A ≠ ⊤ ∧ IsFreeSeparator M A := by
  rw [isFreeReducible_def]
  constructor
  · rintro ⟨A, hA0, hAt, ⟨e⟩⟩
    have := nontrivial_of_ne_bot hA0; have := nontrivial_quot_of_ne_top hAt
    exact nontrivial_freeSeparator_of_freeProduct_equiv e
  · rintro ⟨A, hA0, hAt, hAsep⟩
    exact ⟨A, hA0, hAt, isEquiv_freeProduct_restrict_contract_of_isFreeSeparator hAsep⟩

end FreeSeparatorsCont

section FreeReducibleExternal

variable {F : Type*} [Field F]

/-- External characterization of `IsFreeReducible`: `M` is free-reducible iff `M ≅ M₁ □ M₂` for
two nontrivial $q$-matroids `M₁`, `M₂`. -/
theorem isFreeReducible_iff_exists_freeProduct {E : Type u} [AddCommGroup E] [Module F E]
    [FiniteDimensional F E] (M : QMatroid F E) :
    IsFreeReducible M ↔
      ∃ (E₁ E₂ : Type u) (_ : AddCommGroup E₁) (_ : Module F E₁) (_ : FiniteDimensional F E₁)
        (_ : AddCommGroup E₂) (_ : Module F E₂) (_ : FiniteDimensional F E₂)
        (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂),
        Nontrivial E₁ ∧ Nontrivial E₂ ∧ M.IsEquiv (freeProduct M₁ M₂) := by
  constructor
  · intro hRed; rw [isFreeReducible_def] at hRed; rcases hRed with ⟨A, hA0, hAt, hEq⟩
    exact ⟨↥A, E ⧸ A, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, M.restrict A, M.contract A, nontrivial_of_ne_bot hA0,
      nontrivial_quot_of_ne_top hAt, hEq⟩
  · rintro ⟨E₁, E₂, _, _, _, _, _, _, M₁, M₂, _, _, ⟨e⟩⟩
    exact (isFreeReducible_iff_exists_nontrivial_freeSeparator M).mpr
      (nontrivial_freeSeparator_of_freeProduct_equiv e)

end FreeReducibleExternal

section FreeSeparatorsInvariance

variable {F E E₁ E₂ : Type*} [Field F]
  [AddCommGroup E] [Module F E] [FiniteDimensional F E]
  [AddCommGroup E₁] [Module F E₁] [FiniteDimensional F E₁]
  [AddCommGroup E₂] [Module F E₂] [FiniteDimensional F E₂]

/-- Corollary 4.20 (`thm:irred_iff_no_free_sep`): a nontrivial $q$-matroid `M` is irreducible
with respect to the free product if and only if it has no nontrivial free separator. -/
theorem isFreeIrreducible_iff_no_nontrivial_freeSeparator [Nontrivial E] (M : QMatroid F E) :
    IsFreeIrreducible M ↔ ∀ A : Submodule F E, IsFreeSeparator M A → A = ⊥ ∨ A = ⊤ := by
  rw [isFreeIrreducible_def, isFreeReducible_iff_exists_nontrivial_freeSeparator]
  refine ⟨fun ⟨_, hno⟩ A hA ↦ by by_contra h; push Not at h; exact hno ⟨A, h.1, h.2, hA⟩,
    fun hall ↦ ⟨inferInstance, fun ⟨A, hA0, hAt, hA⟩ ↦ by
      rcases hall A hA with rfl | rfl <;> contradiction⟩⟩

private lemma isFreeReducible_of_equiv {M₁ : QMatroid F E₁} {M₂ : QMatroid F E₂}
    (f : M₁.Equiv M₂) (h1 : IsFreeReducible M₁) : IsFreeReducible M₂ := by
  rw [isFreeReducible_iff_exists_nontrivial_freeSeparator] at h1 ⊢
  rcases h1 with ⟨X, hX0, hXt, hX⟩
  refine ⟨X.map f.toLinearEquiv.toLinearMap, fun hbot ↦ hX0 ?_, fun htop ↦ hXt ?_,
    (equiv_map_isFreeSeparator_iff f X).mpr hX⟩
  · have := congrArg (Submodule.map f.toLinearEquiv.symm.toLinearMap) hbot
    rwa [map_map_symm_eq, Submodule.map_bot] at this
  · have := congrArg (Submodule.map f.toLinearEquiv.symm.toLinearMap) htop
    rwa [map_map_symm_eq, Submodule.map_top, LinearEquiv.range] at this

/-- `IsFreeReducible` is invariant under $q$-matroid equivalence. -/
theorem isEquiv_isFreeReducible_iff {M₁ : QMatroid F E₁} {M₂ : QMatroid F E₂}
    (h : M₁.IsEquiv M₂) : IsFreeReducible M₁ ↔ IsFreeReducible M₂ := by
  rcases h with ⟨e⟩; exact ⟨isFreeReducible_of_equiv e, isFreeReducible_of_equiv e.symm⟩

/-- `IsFreeIrreducible` is invariant under $q$-matroid equivalence. -/
theorem isEquiv_isFreeIrreducible_iff {M₁ : QMatroid F E₁} {M₂ : QMatroid F E₂}
    (h : M₁.IsEquiv M₂) : IsFreeIrreducible M₁ ↔ IsFreeIrreducible M₂ := by
  rw [isFreeIrreducible_def, isFreeIrreducible_def, isEquiv_isFreeReducible_iff h]
  rcases h with ⟨e⟩
  exact and_congr_left fun _ ↦ ⟨fun _ ↦ e.toLinearEquiv.injective.nontrivial,
    fun _ ↦ e.toLinearEquiv.symm.injective.nontrivial⟩

private lemma isUniform_of_equiv {M₁ : QMatroid F E₁} {M₂ : QMatroid F E₂}
    (f : M₁.Equiv M₂) (h1 : IsUniform M₁) : IsUniform M₂ := by
  rw [isUniform_def] at h1 ⊢; rcases h1 with ⟨k, hk, rfl⟩
  refine ⟨k, f.toLinearEquiv.finrank_eq ▸ hk, QMatroid.ext_rk fun W ↦ ?_⟩
  have hmap := f.symm.map_rk W
  rw [QMatroid.uniform_rk_apply] at hmap ⊢
  rw [← (Submodule.equivMapOfInjective _ f.symm.toLinearEquiv.injective W).finrank_eq] at hmap
  exact hmap.symm

/-- `IsUniform` is invariant under $q$-matroid equivalence. -/
theorem isEquiv_isUniform_iff {M₁ : QMatroid F E₁} {M₂ : QMatroid F E₂}
    (h : M₁.IsEquiv M₂) : IsUniform M₁ ↔ IsUniform M₂ := by
  rcases h with ⟨e⟩; exact ⟨isUniform_of_equiv e, isUniform_of_equiv e.symm⟩

/-- Corollary 4.22: every loopless, coloopless, disconnected $q$-matroid is free-irreducible. -/
theorem isFreeIrreducible_of_isLoopless_isColoopless_isDisconnected {M : QMatroid F E}
    (hloop : IsLoopless M) (hcoloop : IsColoopless M) (hdisc : IsDisconnected M) :
    IsFreeIrreducible M := by
  rw [isDisconnected_def, QMatroid.isReducible_def] at hdisc
  rcases hdisc with ⟨A₁, A₂, hnt1, hnt2, _, hEq⟩
  obtain ⟨E₁, E₂, hcompl, hE₁, hE₂, hM_eq⟩ := hEq.exists_isCompl_restrict_directSum
  have hfull : M.IsFull := (QMatroid.isFull_iff_closure_bot_and_cyc_top M).mpr
    ⟨(isLoopless_iff_closure_bot M).mp hloop, (isColoopless_iff_cyc_top M).mp hcoloop⟩
  obtain ⟨hcf1, hcf2⟩ := hfull.isCyclicFlat_of_isCompl hcompl hM_eq
  have hne_of_equiv : ∀ {X Y : Submodule F E} [Nontrivial Y],
      (M.restrict X).IsEquiv (M.restrict Y) → X ≠ ⊥ := by
    intro X Y _ ⟨e⟩ hbot
    have : Subsingleton X := ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ by
      rw [hbot, Submodule.mem_bot] at hx hy; exact Subtype.ext (hx.trans hy.symm)⟩
    have : Subsingleton Y := e.toLinearEquiv.symm.injective.subsingleton
    exact false_of_nontrivial_of_subsingleton Y
  have hE1_ne : E₁ ≠ ⊥ := hne_of_equiv hE₁
  have hE2_ne : E₂ ≠ ⊥ := hne_of_equiv hE₂
  have : Nontrivial E := by
    obtain ⟨⟨x, _⟩, ⟨y, _⟩, hxy⟩ := exists_pair_ne A₁
    exact ⟨⟨x, y, fun h ↦ hxy (Subtype.ext h)⟩⟩
  rw [isFreeIrreducible_iff_no_nontrivial_freeSeparator]
  intro A hA
  rcases (isFreeSeparator_def M A).mp hA E₁ hcf1 with h1 | h1 <;>
  rcases (isFreeSeparator_def M A).mp hA E₂ hcf2 with h2 | h2
  · exact Or.inr (top_le_iff.mp (hcompl.sup_eq_top ▸ sup_le h1 h2))
  · exact absurd (le_bot_iff.mp (hcompl.inf_eq_bot ▸ le_inf le_rfl (h1.trans h2))) hE1_ne
  · exact absurd (le_bot_iff.mp (hcompl.inf_eq_bot ▸ le_inf (h2.trans h1) le_rfl)) hE2_ne
  · exact Or.inl (le_bot_iff.mp (hcompl.inf_eq_bot ▸ le_inf h1 h2))

end FreeSeparatorsInvariance

/-! ### 2. The Lattice $\mathcal{D}(M)$, Pinchpoints, and Free-Separator Intervals -/

section DLatticeAndIntervals

variable {F E : Type*} [Field F] [AddCommGroup E] [Module F E] [FiniteDimensional F E]

private lemma dLattice_eq_bot_top_of_cyclicFlat_sub {M : QMatroid F E}
    (hcf : ∀ Z : Submodule F E, M.IsCyclicFlat Z → Z = ⊥ ∨ Z = ⊤) :
    dLattice M = {⊥, ⊤} := by
  ext X
  simp only [mem_dLattice_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (⟨S, hS, rfl⟩ | ⟨S, hS, rfl⟩)
    · by_cases hbot : ⊥ ∈ S
      · exact Or.inl (le_antisymm (sInf_le hbot) bot_le)
      · exact Or.inr (le_antisymm le_top (le_sInf fun Z hZS ↦
          (hcf Z (hS Z hZS)).elim (fun h ↦ absurd (h ▸ hZS) hbot) (fun h ↦ h ▸ le_rfl)))
    · by_cases htop : ⊤ ∈ S
      · exact Or.inr (le_antisymm le_top (le_sSup htop))
      · exact Or.inl (le_antisymm (sSup_le fun Z hZS ↦
          (hcf Z (hS Z hZS)).elim (fun h ↦ h ▸ le_rfl) (fun h ↦ absurd (h ▸ hZS) htop)) bot_le)
  · rintro (rfl | rfl)
    · exact (mem_dLattice_iff M ⊥).mp (bot_mem_dLattice M)
    · exact (mem_dLattice_iff M ⊤).mp (top_mem_dLattice M)

/-- Proposition 4.26 (`prop:D(M)_of_uniform`): a $q$-matroid `M` is uniform if and only if
`dLattice M = {⊥, ⊤}`. -/
theorem isUniform_iff_dLattice_eq_bot_top (M : QMatroid F E) :
    IsUniform M ↔ dLattice M = {⊥, ⊤} := by
  constructor
  · intro hU; rw [isUniform_def] at hU; rcases hU with ⟨k, hk, rfl⟩
    refine dLattice_eq_bot_top_of_cyclicFlat_sub fun Z hZ ↦ ?_
    by_cases hk0 : k = 0
    · subst hk0
      have heq : QMatroid.uniform F E 0 = QMatroid.trivial F E :=
        QMatroid.ext_rk fun V ↦ by simp [QMatroid.uniform_rk_apply]
      exact Or.inr ((QMatroid.trivial_isCyclicFlat_iff Z).mp (heq ▸ hZ))
    · by_cases hkn : k = Module.finrank F E
      · subst hkn
        have heq : QMatroid.uniform F E (Module.finrank F E) = QMatroid.free F E :=
          QMatroid.ext_rk fun V ↦ by
            rw [QMatroid.uniform_rk_apply, QMatroid.free_rk_apply]
            exact Nat.min_eq_right (Submodule.finrank_le V)
        exact Or.inl ((QMatroid.free_isCyclicFlat_iff Z).mp (heq ▸ hZ))
      · exact (QMatroid.uniform_isCyclicFlat_iff k (by omega) (by omega) Z).mp hZ
  · intro hD
    have hcf_sub : ∀ Z : Submodule F E, M.IsCyclicFlat Z → Z = ⊥ ∨ Z = ⊤ := fun Z hZ ↦ by
      have hm : Z ∈ dLattice M := isCyclicFlat_mem_dLattice hZ; rwa [hD] at hm
    rw [isUniform_iff_eq_uniform_rank]
    by_cases hr0 : M.rank = 0
    · exact QMatroid.ext_rk fun V ↦ by
        rw [QMatroid.uniform_rk_apply, hr0, Nat.zero_min]; have := M.rk_le_rank V; omega
    · by_cases hrn : M.rank = Module.finrank F E
      · exact QMatroid.ext_rk fun V ↦ by
          rw [QMatroid.uniform_rk_apply, hrn, Nat.min_eq_right (Submodule.finrank_le V)]
          have h1 := M.rk_le_finrank V
          have h2 := M.rk_sub_le_rk_sup_add_finrank (le_top : V ≤ ⊤)
          rw [QMatroid.rk_top, finrank_top] at h2; omega
      · refine QMatroid.eq_uniform_of_cyclicFlat_eq_bot_top (by omega)
          (lt_of_le_of_ne M.rank_le_finrank hrn) fun Z ↦ ⟨hcf_sub Z, ?_⟩
        rintro (rfl | rfl)
        · have hbot := (⊥ : M.CyclicFlat).isCyclicFlat
          rcases hcf_sub _ hbot with hEq | hEq
          · exact hEq ▸ hbot
          · have hrk := QMatroid.CyclicFlat.rk_bot (M := M)
            rw [hEq, QMatroid.rk_top] at hrk; exact absurd hrk hr0
        · have htop := (⊤ : M.CyclicFlat).isCyclicFlat
          rcases hcf_sub _ htop with hEq | hEq
          · have hrk := QMatroid.CyclicFlat.rk_top_add_finrank (M := M)
            rw [QMatroid.CyclicFlat.carrier_top] at hEq
            have hq : Module.finrank F (E ⧸ M.cyc ⊤) = Module.finrank F E := by
              have h := Submodule.finrank_quotient_add_finrank (M.cyc ⊤)
              have h0 : Module.finrank F (M.cyc ⊤) = 0 := by rw [hEq, finrank_bot]
              omega
            rw [QMatroid.CyclicFlat.carrier_top, hq, hEq, QMatroid.rk_bot, zero_add] at hrk
            exact absurd hrk.symm hrn
          · exact hEq ▸ htop

/-- Every free separator is comparable to every element of `dLattice M`. -/
theorem isFreeSeparator_comparable_dLattice {M : QMatroid F E} {A D : Submodule F E}
    (hA : IsFreeSeparator M A) (hD : D ∈ dLattice M) : D ≤ A ∨ A ≤ D := by
  rw [isFreeSeparator_def] at hA; rw [mem_dLattice_iff] at hD
  rcases hD with ⟨S, hS, rfl⟩ | ⟨S, hS, rfl⟩
  · by_cases hex : ∃ Z ∈ S, Z ≤ A
    · rcases hex with ⟨Z, hZS, hZA⟩; exact Or.inl ((sInf_le hZS).trans hZA)
    · push Not at hex
      exact Or.inr (le_sInf fun Z hZS ↦ (hA Z (hS Z hZS)).resolve_left (hex Z hZS))
  · by_cases hex : ∃ Z ∈ S, A ≤ Z
    · rcases hex with ⟨Z, hZS, hAZ⟩; exact Or.inr (hAZ.trans (le_sSup hZS))
    · push Not at hex
      exact Or.inl (sSup_le fun Z hZS ↦ (hA Z (hS Z hZS)).resolve_right (hex Z hZS))

/-- Every pinchpoint of `dLattice M` is a free separator of `M`. -/
theorem isFreeSeparator_of_isPinchpoint {M : QMatroid F E} {x : Submodule F E}
    (hx : IsPinchpoint (dLattice M) x) : IsFreeSeparator M x :=
  (isFreeSeparator_def M x).mpr fun Z hZ ↦
    ((isPinchpoint_def _ _).mp hx).2 Z (isCyclicFlat_mem_dLattice hZ)

private lemma exists_pinchpoint_bracket_of_isFreeSeparator {M : QMatroid F E}
    {A : Submodule F E} (hA : IsFreeSeparator M A) :
    ∃ L U : Submodule F E,
      IsPinchpoint (dLattice M) L ∧ IsPinchpoint (dLattice M) U ∧ L ≤ A ∧ A ≤ U ∧
      ∀ D ∈ dLattice M, L ≤ D → D ≤ U → D = L ∨ D = U := by
  rw [isFreeSeparator_def] at hA
  set 𝒵₁ : Set (Submodule F E) := {Z | M.IsCyclicFlat Z ∧ Z ≤ A}
  set 𝒵₂ : Set (Submodule F E) := {Z | M.IsCyclicFlat Z ∧ A ≤ Z}
  set L : Submodule F E := sSup 𝒵₁
  set U : Submodule F E := sInf 𝒵₂
  have hL_mem : L ∈ dLattice M := (mem_dLattice_iff M L).mpr (Or.inr ⟨𝒵₁, fun _ h ↦ h.1, rfl⟩)
  have hU_mem : U ∈ dLattice M := (mem_dLattice_iff M U).mpr (Or.inl ⟨𝒵₂, fun _ h ↦ h.1, rfl⟩)
  have hLA : L ≤ A := sSup_le fun _ h ↦ h.2
  have hAU : A ≤ U := le_sInf fun _ h ↦ h.2
  have hLU : L ≤ U := hLA.trans hAU
  have htrich : ∀ D ∈ dLattice M, D ≤ L ∨ U ≤ D := fun D hD ↦ by
    rw [mem_dLattice_iff] at hD
    rcases hD with ⟨S, hS, rfl⟩ | ⟨S, hS, rfl⟩
    · by_cases hex : ∃ Z ∈ S, Z ≤ A
      · rcases hex with ⟨Z, hZS, hZA⟩
        exact Or.inl ((sInf_le hZS).trans (le_sSup (⟨hS Z hZS, hZA⟩ : Z ∈ 𝒵₁)))
      · push Not at hex
        exact Or.inr (le_sInf fun Z hZS ↦
          sInf_le (⟨hS Z hZS, (hA Z (hS Z hZS)).resolve_left (hex Z hZS)⟩ : Z ∈ 𝒵₂))
    · by_cases hex : ∃ Z ∈ S, A ≤ Z
      · rcases hex with ⟨Z, hZS, hAZ⟩
        exact Or.inr ((sInf_le (⟨hS Z hZS, hAZ⟩ : Z ∈ 𝒵₂)).trans (le_sSup hZS))
      · push Not at hex
        exact Or.inl (sSup_le fun Z hZS ↦
          le_sSup (⟨hS Z hZS, (hA Z (hS Z hZS)).resolve_right (hex Z hZS)⟩ : Z ∈ 𝒵₁))
  refine ⟨L, U,
    (isPinchpoint_def _ _).mpr ⟨hL_mem, fun D hD ↦ (htrich D hD).imp id hLU.trans⟩,
    (isPinchpoint_def _ _).mpr ⟨hU_mem, fun D hD ↦ (htrich D hD).imp (·.trans hLU) id⟩,
    hLA, hAU,
    fun D hD hLD hDU ↦ (htrich D hD).imp (fun h ↦ le_antisymm h hLD) (fun h ↦ le_antisymm hDU h)⟩

/-- Theorem 4.27 (`thm:no_pinchp_iff_irred`): a non-uniform $q$-matroid `M` is free-irreducible
if and only if `dLattice M` has no nontrivial pinchpoint. -/
theorem isFreeIrreducible_iff_no_nontrivial_pinchpoint {M : QMatroid F E} (hnu : ¬ IsUniform M) :
    IsFreeIrreducible M ↔ ∀ x : Submodule F E, IsPinchpoint (dLattice M) x → x = ⊥ ∨ x = ⊤ := by
  have : Nontrivial E := by
    by_contra h; rw [not_nontrivial_iff_subsingleton] at h
    exact hnu ((isUniform_def M).mpr ⟨0, Nat.zero_le _, QMatroid.ext_rk fun V ↦ by
      rw [Subsingleton.elim V ⊥, QMatroid.rk_bot, QMatroid.uniform_rk_apply, Nat.zero_min]⟩)
  rw [isFreeIrreducible_iff_no_nontrivial_freeSeparator]
  refine ⟨fun h x hx ↦ h x (isFreeSeparator_of_isPinchpoint hx), fun hpinch A hA ↦ ?_⟩
  by_contra hnt; push Not at hnt
  obtain ⟨L, U, hLp, hUp, hLA, hAU, hcov⟩ := exists_pinchpoint_bracket_of_isFreeSeparator hA
  have hL_bot : L = ⊥ := (hpinch L hLp).resolve_right fun htop ↦ hnt.2 (top_le_iff.mp (htop ▸ hLA))
  have hU_top : U = ⊤ := (hpinch U hUp).resolve_left fun hbot ↦ hnt.1 (le_bot_iff.mp (hbot ▸ hAU))
  apply hnu; rw [isUniform_iff_dLattice_eq_bot_top]
  ext D; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun hD ↦ by simpa [hL_bot, hU_top] using hcov D hD (hL_bot ▸ bot_le) (hU_top ▸ le_top),
    fun h ↦ h.elim (fun h ↦ h ▸ bot_mem_dLattice M) (fun h ↦ h ▸ top_mem_dLattice M)⟩

/-- `freeSeparators M` is closed under supremum (join). -/
theorem isFreeSeparator_sup {M : QMatroid F E} {A B : Submodule F E}
    (hA : IsFreeSeparator M A) (hB : IsFreeSeparator M B) : IsFreeSeparator M (A ⊔ B) := by
  rw [isFreeSeparator_def] at hA hB ⊢
  intro Z hZ
  rcases hA Z hZ with hZA | hAZ
  · exact Or.inl (hZA.trans le_sup_left)
  · exact (hB Z hZ).imp (·.trans le_sup_right) (sup_le hAZ)

/-- `freeSeparators M` is closed under infimum (meet). -/
theorem isFreeSeparator_inf {M : QMatroid F E} {A B : Submodule F E}
    (hA : IsFreeSeparator M A) (hB : IsFreeSeparator M B) : IsFreeSeparator M (A ⊓ B) := by
  rw [isFreeSeparator_def] at hA hB ⊢
  intro Z hZ
  rcases hA Z hZ with hZA | hAZ
  · exact (hB Z hZ).imp (le_inf hZA) (inf_le_right.trans ·)
  · exact Or.inr (inf_le_left.trans hAZ)

private lemma restrict_isCyclicFlat_iff_of_isFreeSeparator_lt {M : QMatroid F E}
    {B X : Submodule F E} (hB : IsFreeSeparator M B) (hXB : X < B) :
    (M.restrict B).IsCyclicFlat (X.comap B.subtype) ↔ M.IsCyclicFlat X := by
  obtain ⟨e, he_inl, he_mkQ⟩ := exists_split_linearEquiv (F := F) B
  have hM :=
    (eq_mapEquiv_freeProduct_restrict_contract_iff_isFreeSeparator M B e he_inl he_mkQ).mpr hB
  set P := freeProduct (M.restrict B) (M.contract B)
  have hcf : M.IsCyclicFlat X ↔ P.IsCyclicFlat (X.map e.symm.toLinearMap) := by
    have h := (P.mapEquivEquiv e).map_isCyclicFlat_iff (X.map e.symm.toLinearMap)
    change (P.mapEquiv e).IsCyclicFlat ((X.map e.symm.toLinearMap).map e.toLinearMap) ↔ _ at h
    rwa [← hM, map_symm_map_eq] at h
  have hne_top : X.comap B.subtype ≠ ⊤ := fun ht ↦ hXB.ne (le_antisymm hXB.le fun x hxB ↦ by
    have : (⟨x, hxB⟩ : B) ∈ X.comap B.subtype := ht.symm ▸ Submodule.mem_top; exact this)
  rw [hcf, split_map_prod_bot e he_inl he_mkQ hXB.le, freeProduct_isCyclicFlat_iff,
    mem_freeProductCyclicFlatsBase_iff]
  refine ⟨fun h ↦ Or.inl (Or.inl ⟨X.comap B.subtype, h, hne_top, rfl⟩), ?_⟩
  rintro ((⟨Z₁, hZ₁, _, hEq⟩ | ⟨Z₂, _, hZ₂ne, hEq⟩) | ⟨hEq, _, _⟩)
  · have h1 : X.comap B.subtype = Z₁ := by simpa using congrArg fstInfInl hEq
    exact h1 ▸ hZ₁
  · have h2 : (⊥ : Submodule F (E ⧸ B)) = Z₂ := by simpa using congrArg sndProj hEq
    exact absurd h2.symm hZ₂ne
  · have h1 : X.comap B.subtype = ⊤ := by simpa using congrArg fstInfInl hEq
    exact absurd h1 hne_top

private lemma restrict_isFreeSeparator_of_le {M : QMatroid F E} {A B : Submodule F E}
    (hA : IsFreeSeparator M A) (hB : IsFreeSeparator M B) :
    IsFreeSeparator (M.restrict B) (A.comap B.subtype) := by
  rw [isFreeSeparator_def] at hA ⊢
  intro U hU
  by_cases hUt : U = ⊤
  · exact Or.inr (hUt ▸ le_top)
  · have hlt : U.map B.subtype < B := lt_of_le_of_ne (Submodule.map_subtype_le B U) fun hEq ↦ by
      apply hUt; ext ⟨x, hxB⟩; simp only [Submodule.mem_top, iff_true]
      rcases Submodule.mem_map.mp (hEq.symm ▸ hxB) with ⟨⟨y, hyB⟩, hyU, hyx⟩
      exact (Subtype.ext hyx : (⟨y, hyB⟩ : B) = ⟨x, hxB⟩) ▸ hyU
    have hcomap : (U.map B.subtype).comap B.subtype = U :=
      Submodule.comap_map_eq_of_injective B.injective_subtype U
    have hcfM : M.IsCyclicFlat (U.map B.subtype) :=
      (restrict_isCyclicFlat_iff_of_isFreeSeparator_lt hB hlt).mp (hcomap.symm ▸ hU)
    exact (hA _ hcfM).imp (fun hle ↦ hcomap ▸ Submodule.comap_mono hle)
      (fun hle ↦ hcomap ▸ Submodule.comap_mono hle)

private lemma contract_isCyclicFlat_iff_of_isFreeSeparator_gt {M : QMatroid F E}
    {A X : Submodule F E} (hA : IsFreeSeparator M A) (hAX : A < X) :
    (M.contract A).IsCyclicFlat (X.map A.mkQ) ↔ M.IsCyclicFlat X := by
  obtain ⟨e, he_inl, he_mkQ⟩ := exists_split_linearEquiv (F := F) A
  have hM :=
    (eq_mapEquiv_freeProduct_restrict_contract_iff_isFreeSeparator M A e he_inl he_mkQ).mpr hA
  set P := freeProduct (M.restrict A) (M.contract A)
  have hcf : M.IsCyclicFlat X ↔ P.IsCyclicFlat (X.map e.symm.toLinearMap) := by
    have h := (P.mapEquivEquiv e).map_isCyclicFlat_iff (X.map e.symm.toLinearMap)
    change (P.mapEquiv e).IsCyclicFlat ((X.map e.symm.toLinearMap).map e.toLinearMap) ↔ _ at h
    rwa [← hM, map_symm_map_eq] at h
  have hne_bot : X.map A.mkQ ≠ ⊥ := fun hb ↦ hAX.ne' (le_antisymm (fun x hxX ↦ by
    have hq : A.mkQ x ∈ (⊥ : Submodule F (E ⧸ A)) := hb ▸ ⟨x, hxX, rfl⟩
    exact (Submodule.Quotient.mk_eq_zero A).mp hq) hAX.le)
  rw [hcf, split_map_top_prod e he_mkQ hAX.le, freeProduct_isCyclicFlat_iff,
    mem_freeProductCyclicFlatsBase_iff]
  refine ⟨fun h ↦ Or.inl (Or.inr ⟨X.map A.mkQ, h, hne_bot, rfl⟩), ?_⟩
  rintro ((⟨Z₁, _, hZ₁ne, hEq⟩ | ⟨Z₂, hZ₂, _, hEq⟩) | ⟨hEq, _, _⟩)
  · have h1 : (⊤ : Submodule F A) = Z₁ := by simpa using congrArg fstInfInl hEq
    exact absurd h1.symm hZ₁ne
  · have h2 : X.map A.mkQ = Z₂ := by simpa using congrArg sndProj hEq
    exact h2 ▸ hZ₂
  · have h2 : X.map A.mkQ = ⊥ := by simpa using congrArg sndProj hEq
    exact absurd h2 hne_bot

/-- Cyclic flat correspondence in a free-separator interval `A < X < B`. -/
theorem minor_isCyclicFlat_iff_of_isFreeSeparator {M : QMatroid F E} {A B X : Submodule F E}
    (hA : IsFreeSeparator M A) (hB : IsFreeSeparator M B) (hAX : A < X) (hXB : X < B) :
    (minor M A B).IsCyclicFlat ((X.comap B.subtype).map (A.comap B.subtype).mkQ) ↔
      M.IsCyclicFlat X := by
  have hAB : A ≤ B := hAX.le.trans hXB.le
  have hlt' : A.comap B.subtype < X.comap B.subtype :=
    lt_of_le_of_ne (Submodule.comap_mono hAX.le) fun hEq ↦ hAX.ne <| by
      have hm := congrArg (Submodule.map B.subtype) hEq
      rwa [Submodule.map_comap_eq, Submodule.map_comap_eq, Submodule.range_subtype,
        inf_eq_right.mpr hAB, inf_eq_right.mpr hXB.le] at hm
  rw [minor_def,
    contract_isCyclicFlat_iff_of_isFreeSeparator_gt (restrict_isFreeSeparator_of_le hA hB) hlt',
    restrict_isCyclicFlat_iff_of_isFreeSeparator_lt hB hXB]

private def intervalSubmoduleOrderIso {A B : Submodule F E} (hAB : A ≤ B) :
    {X : Submodule F E // A ≤ X ∧ X ≤ B} ≃o Submodule F (B ⧸ A.comap B.subtype) where
  toFun X := (X.1.comap B.subtype).map (A.comap B.subtype).mkQ
  invFun Y :=
    ⟨(Y.comap (A.comap B.subtype).mkQ).map B.subtype,
      fun x hxA ↦ ⟨⟨x, hAB hxA⟩, by
        have h0 : Submodule.Quotient.mk (p := A.comap B.subtype) ⟨x, hAB hxA⟩ = 0 :=
          (Submodule.Quotient.mk_eq_zero _).mpr hxA
        change Submodule.Quotient.mk (p := A.comap B.subtype) ⟨x, hAB hxA⟩ ∈ Y
        rw [h0]; exact Y.zero_mem, rfl⟩,
      Submodule.map_subtype_le B _⟩
  left_inv X := Subtype.ext <| by
    change (((X.1.comap B.subtype).map (A.comap B.subtype).mkQ).comap
      (A.comap B.subtype).mkQ).map B.subtype = X.1
    rw [Submodule.comap_map_mkQ, sup_eq_right.mpr (Submodule.comap_mono X.2.1),
      Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr X.2.2]
  right_inv Y := by
    change (((Y.comap (A.comap B.subtype).mkQ).map B.subtype).comap B.subtype).map
      (A.comap B.subtype).mkQ = Y
    rw [Submodule.comap_map_eq_of_injective B.injective_subtype,
      Submodule.map_comap_eq_of_surjective (Submodule.mkQ_surjective _)]
  map_rel_iff' {X₁ X₂} := ⟨fun h ↦ by
    change (X₁.1.comap B.subtype).map (A.comap B.subtype).mkQ ≤
      (X₂.1.comap B.subtype).map (A.comap B.subtype).mkQ at h
    have h1 : X₁.1.comap B.subtype ≤ X₂.1.comap B.subtype := by
      have hc := Submodule.comap_mono (f := (A.comap B.subtype).mkQ) h
      rwa [Submodule.comap_map_mkQ, Submodule.comap_map_mkQ,
        sup_eq_right.mpr (Submodule.comap_mono X₁.2.1),
        sup_eq_right.mpr (Submodule.comap_mono X₂.2.1)] at hc
    have hm := Submodule.map_mono (f := B.subtype) h1
    rwa [Submodule.map_comap_eq, Submodule.map_comap_eq, Submodule.range_subtype,
      inf_eq_right.mpr X₁.2.2, inf_eq_right.mpr X₂.2.2] at hm,
    fun h ↦ Submodule.map_mono (Submodule.comap_mono h)⟩

/-- Free-separator correspondence in a free-separator interval `A ≤ X ≤ B`. -/
theorem minor_isFreeSeparator_iff {M : QMatroid F E} {A B X : Submodule F E}
    (hA : IsFreeSeparator M A) (hB : IsFreeSeparator M B) (hAX : A ≤ X) (hXB : X ≤ B) :
    IsFreeSeparator (minor M A B) ((X.comap B.subtype).map (A.comap B.subtype).mkQ) ↔
      IsFreeSeparator M X := by
  have hAB : A ≤ B := hAX.trans hXB
  let iso := intervalSubmoduleOrderIso hAB
  have hA_bot : iso ⟨A, le_rfl, hAB⟩ = ⊥ := by
    change (A.comap B.subtype).map (A.comap B.subtype).mkQ = ⊥
    ext q; simp only [Submodule.mem_map, Submodule.mem_bot, Submodule.mkQ_apply]
    exact ⟨fun ⟨x, hx, hq⟩ ↦ hq ▸ (Submodule.Quotient.mk_eq_zero _).mpr hx,
      fun hq ↦ ⟨0, (A.comap B.subtype).zero_mem, hq.symm⟩⟩
  have hB_top : iso ⟨B, hAB, le_rfl⟩ = ⊤ := by
    change (B.comap B.subtype).map (A.comap B.subtype).mkQ = ⊤
    have hcom : B.comap B.subtype = ⊤ := by ext x; simp
    rw [hcom, Submodule.map_top, Submodule.range_mkQ]
  change IsFreeSeparator (minor M A B) (iso ⟨X, hAX, hXB⟩) ↔ IsFreeSeparator M X
  constructor
  · intro hSep; rw [isFreeSeparator_def] at hSep ⊢; intro Z hZ
    rcases (isFreeSeparator_def M A).mp hA Z hZ with hZA | hAZ
    · exact Or.inl (hZA.trans hAX)
    · rcases (isFreeSeparator_def M B).mp hB Z hZ with hZB | hBZ
      · by_cases hEqA : Z = A
        · exact Or.inl (hEqA ▸ hAX)
        · by_cases hEqB : Z = B
          · exact Or.inr (hEqB ▸ hXB)
          · have hcf : (minor M A B).IsCyclicFlat (iso ⟨Z, hAZ, hZB⟩) :=
              (minor_isCyclicFlat_iff_of_isFreeSeparator hA hB
                (lt_of_le_of_ne hAZ (Ne.symm hEqA)) (lt_of_le_of_ne hZB hEqB)).mpr hZ
            rcases hSep (iso ⟨Z, hAZ, hZB⟩) hcf with hle | hle
            · exact Or.inl (iso.le_iff_le.mp hle)
            · exact Or.inr (iso.le_iff_le.mp hle)
      · exact Or.inr (hXB.trans hBZ)
  · intro hSep; rw [isFreeSeparator_def] at hSep ⊢; intro Y hY
    by_cases hYb : Y = ⊥
    · exact Or.inl (hYb ▸ bot_le)
    · by_cases hYt : Y = ⊤
      · exact Or.inr (hYt ▸ le_top)
      · set W := iso.symm Y
        have hW_iso : iso W = Y := iso.apply_symm_apply Y
        have hW_gt : A < W.1 := lt_of_le_of_ne W.2.1 fun hEq ↦ hYb <| by
          have : W = ⟨A, le_rfl, hAB⟩ := Subtype.ext hEq.symm
          rw [← hW_iso, this, hA_bot]
        have hW_lt : W.1 < B := lt_of_le_of_ne W.2.2 fun hEq ↦ hYt <| by
          have : W = ⟨B, hAB, le_rfl⟩ := Subtype.ext hEq
          rw [← hW_iso, this, hB_top]
        have hY' :
            (minor M A B).IsCyclicFlat ((W.1.comap B.subtype).map (A.comap B.subtype).mkQ) := by
          change (minor M A B).IsCyclicFlat (iso W); rwa [hW_iso]
        have hcfM : M.IsCyclicFlat W.1 :=
          (minor_isCyclicFlat_iff_of_isFreeSeparator hA hB hW_gt hW_lt).mp hY'
        rcases hSep W.1 hcfM with hle | hle
        · left; have h1 : iso W ≤ iso ⟨X, hAX, hXB⟩ := iso.le_iff_le.mpr hle; rwa [hW_iso] at h1
        · right; have h1 : iso ⟨X, hAX, hXB⟩ ≤ iso W := iso.le_iff_le.mpr hle; rwa [hW_iso] at h1

/-- Lemma 4.29 (`lem:free_sep_isom`): for free separators `A ≤ B` of `M`, the map `X ↦ X / A`
induces an order isomorphism (hence lattice isomorphism) between `[A, B]_ℱ` and
`freeSeparators (minor M A B)`. -/
def freeSeparatorIntervalOrderIso (M : QMatroid F E) {A B : Submodule F E}
    (hA : IsFreeSeparator M A) (hB : IsFreeSeparator M B) (hAB : A ≤ B) :
    {X : Submodule F E // A ≤ X ∧ X ≤ B ∧ IsFreeSeparator M X} ≃o
      {Y : Submodule F (B ⧸ A.comap B.subtype) // IsFreeSeparator (minor M A B) Y} :=
  let iso := intervalSubmoduleOrderIso hAB
  { toFun := fun X ↦ ⟨iso ⟨X.1, X.2.1, X.2.2.1⟩,
      (minor_isFreeSeparator_iff hA hB X.2.1 X.2.2.1).mpr X.2.2.2⟩
    invFun := fun Y ↦
      let W := iso.symm Y.1
      have hWiso : (W.1.comap B.subtype).map (A.comap B.subtype).mkQ = Y.1 :=
        iso.apply_symm_apply Y.1
      ⟨W.1, W.2.1, W.2.2, (minor_isFreeSeparator_iff hA hB W.2.1 W.2.2).mp (hWiso.symm ▸ Y.2)⟩
    left_inv := fun X ↦ Subtype.ext <| by
      change (iso.symm (iso ⟨X.1, X.2.1, X.2.2.1⟩)).1 = X.1
      rw [iso.symm_apply_apply]
    right_inv := fun Y ↦ Subtype.ext (iso.right_inv Y.1)
    map_rel_iff' := fun {X₁ X₂} ↦ iso.le_iff_le }

/-- Lemma 4.30 (`lem:unif_lat_of_free_seps`): `M` is uniform if and only if every subspace of `E`
is a free separator of `M`. -/
theorem isUniform_iff_freeSeparators_eq_univ (M : QMatroid F E) :
    IsUniform M ↔ freeSeparators M = Set.univ := by
  rw [Set.eq_univ_iff_forall]
  simp only [mem_freeSeparators_iff]
  constructor
  · intro hU A; rw [isFreeSeparator_def]; intro Z hZ
    have hD : Z ∈ dLattice M := isCyclicFlat_mem_dLattice hZ
    rw [(isUniform_iff_dLattice_eq_bot_top M).mp hU] at hD
    rcases hD with rfl | rfl
    · exact Or.inl bot_le
    · exact Or.inr le_top
  · intro hall
    rw [isUniform_iff_dLattice_eq_bot_top]
    refine dLattice_eq_bot_top_of_cyclicFlat_sub fun Z hZ ↦ ?_
    by_contra hnt; push Not at hnt
    obtain ⟨K, hK⟩ := Submodule.exists_isCompl Z
    rcases (isFreeSeparator_def M K).mp (hall K) Z hZ with hZK | hKZ
    · exact hnt.1 (le_bot_iff.mp (hK.inf_eq_bot ▸ le_inf le_rfl hZK))
    · exact hnt.2 (top_le_iff.mp (hK.sup_eq_top ▸ sup_le le_rfl hKZ))

end DLatticeAndIntervals

/-! ### 3. The Primary Flag and Lemma 4.31 -/

section PrimaryFlag

variable {F E : Type*} [Field F] [AddCommGroup E] [Module F E] [FiniteDimensional F E]

private lemma pinchpoints_total {M : QMatroid F E} {T₁ T₂ : Submodule F E}
    (h₁ : IsPinchpoint (dLattice M) T₁) (h₂ : IsPinchpoint (dLattice M) T₂) :
    T₁ ≤ T₂ ∨ T₂ ≤ T₁ :=
  ((isPinchpoint_def _ _).mp h₂).2 T₁ ((isPinchpoint_def _ _).mp h₁).1

private lemma pinchpoints_finrank_inj (M : QMatroid F E) :
    Set.InjOn (fun T : Submodule F E ↦ Module.finrank F T)
      {T : Submodule F E | IsPinchpoint (dLattice M) T} := fun _ h₁ _ h₂ hdim ↦
  (pinchpoints_total h₁ h₂).elim (fun h ↦ Submodule.eq_of_le_of_finrank_eq h hdim)
    (fun h ↦ (Submodule.eq_of_le_of_finrank_eq h hdim.symm).symm)

private lemma pinchpoints_finite (M : QMatroid F E) :
    {T : Submodule F E | IsPinchpoint (dLattice M) T}.Finite :=
  Set.Finite.of_finite_image ((Set.finite_Iic (Module.finrank F E)).subset
    (by rintro _ ⟨T, _, rfl⟩; exact Submodule.finrank_le T)) (pinchpoints_finrank_inj M)

private lemma bot_isPinchpoint_dLattice (M : QMatroid F E) : IsPinchpoint (dLattice M) ⊥ :=
  (isPinchpoint_def _ _).mpr ⟨bot_mem_dLattice M, fun _ _ ↦ Or.inr bot_le⟩

private lemma top_isPinchpoint_dLattice (M : QMatroid F E) : IsPinchpoint (dLattice M) ⊤ :=
  (isPinchpoint_def _ _).mpr ⟨top_mem_dLattice M, fun _ _ ↦ Or.inl le_top⟩

private def pinchpointDims (M : QMatroid F E) : Finset ℕ :=
  (pinchpoints_finite M).toFinset.image (fun T : Submodule F E ↦ Module.finrank F T)

private lemma pinchpointDims_pos (M : QMatroid F E) : 0 < (pinchpointDims M).card :=
  Finset.card_pos.mpr ⟨0, Finset.mem_image.mpr
    ⟨⊥, (pinchpoints_finite M).mem_toFinset.mpr (bot_isPinchpoint_dLattice M), finrank_bot F E⟩⟩

/-- The length `k` of the primary flag `⊥ = T₀ < T₁ < ⋯ < T_k = ⊤` of `M`. -/
def primaryFlagLength (M : QMatroid F E) : ℕ :=
  (pinchpointDims M).card - 1

/-- The primary flag `T : Fin (primaryFlagLength M + 1) → Submodule F E` consisting of all
pinchpoints of `dLattice M` in strictly increasing order (Definition 4.25). -/
def primaryFlag (M : QMatroid F E) (i : Fin (primaryFlagLength M + 1)) : Submodule F E :=
  have hcard : primaryFlagLength M + 1 = (pinchpointDims M).card :=
    Nat.sub_add_cancel (pinchpointDims_pos M)
  Classical.choose (Finset.mem_image.mp (Finset.orderEmbOfFin_mem (pinchpointDims M) hcard.symm i))

private lemma primaryFlag_spec (M : QMatroid F E) (i : Fin (primaryFlagLength M + 1)) :
    IsPinchpoint (dLattice M) (primaryFlag M i) ∧
      Module.finrank F (primaryFlag M i) =
        (pinchpointDims M).orderEmbOfFin (Nat.sub_add_cancel (pinchpointDims_pos M)).symm i := by
  have hcard : (pinchpointDims M).card = primaryFlagLength M + 1 :=
    (Nat.sub_add_cancel (pinchpointDims_pos M)).symm
  have hspec := Classical.choose_spec
    (Finset.mem_image.mp (Finset.orderEmbOfFin_mem (pinchpointDims M) hcard i))
  exact ⟨(pinchpoints_finite M).mem_toFinset.mp hspec.1, hspec.2⟩

theorem primaryFlag_isPinchpoint (M : QMatroid F E) (i : Fin (primaryFlagLength M + 1)) :
    IsPinchpoint (dLattice M) (primaryFlag M i) :=
  (primaryFlag_spec M i).1

theorem primaryFlag_isFreeSeparator (M : QMatroid F E) (i : Fin (primaryFlagLength M + 1)) :
    IsFreeSeparator M (primaryFlag M i) :=
  isFreeSeparator_of_isPinchpoint (primaryFlag_isPinchpoint M i)

theorem primaryFlag_strictMono (M : QMatroid F E) : StrictMono (primaryFlag M) := by
  intro i j hij
  have hi := primaryFlag_spec M i; have hj := primaryFlag_spec M j
  have hdim_lt : Module.finrank F (primaryFlag M i) < Module.finrank F (primaryFlag M j) := by
    rw [hi.2, hj.2]; exact ((pinchpointDims M).orderEmbOfFin _).strictMono hij
  rcases pinchpoints_total hi.1 hj.1 with hle | hle
  · exact lt_of_le_of_ne hle fun hEq ↦ by rw [hEq] at hdim_lt; exact lt_irrefl _ hdim_lt
  · exact absurd (Submodule.finrank_mono hle) (not_le_of_gt hdim_lt)

theorem primaryFlag_range (M : QMatroid F E) :
    Set.range (primaryFlag M) = {T : Submodule F E | IsPinchpoint (dLattice M) T} := by
  ext T
  refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ primaryFlag_isPinchpoint M i, fun hT ↦ ?_⟩
  have hcard : primaryFlagLength M + 1 = (pinchpointDims M).card :=
    Nat.sub_add_cancel (pinchpointDims_pos M)
  have hmem : Module.finrank F T ∈
      Set.range ((pinchpointDims M).orderEmbOfFin hcard.symm) := by
    rw [Finset.range_orderEmbOfFin]
    exact Finset.mem_image.mpr ⟨T, (pinchpoints_finite M).mem_toFinset.mpr hT, rfl⟩
  rcases hmem with ⟨i, hi⟩
  exact ⟨i, pinchpoints_finrank_inj M (primaryFlag_isPinchpoint M i) hT
    ((primaryFlag_spec M i).2.trans hi)⟩

private lemma exists_primaryFlag_eq {M : QMatroid F E} {P : Submodule F E}
    (hP : IsPinchpoint (dLattice M) P) : ∃ i, primaryFlag M i = P := by
  have hm : P ∈ Set.range (primaryFlag M) := by rw [primaryFlag_range]; exact hP
  exact hm

theorem primaryFlag_zero (M : QMatroid F E) : primaryFlag M 0 = ⊥ := by
  rcases exists_primaryFlag_eq (bot_isPinchpoint_dLattice M) with ⟨i, hi⟩
  exact le_bot_iff.mp (hi ▸ (primaryFlag_strictMono M).monotone (Fin.zero_le i))

theorem primaryFlag_last (M : QMatroid F E) :
    primaryFlag M (Fin.last (primaryFlagLength M)) = ⊤ := by
  rcases exists_primaryFlag_eq (top_isPinchpoint_dLattice M) with ⟨i, hi⟩
  exact top_le_iff.mp (hi ▸ (primaryFlag_strictMono M).monotone (Fin.le_last i))

theorem primaryFlagLength_pos_of_nontrivial [Nontrivial E] (M : QMatroid F E) :
    0 < primaryFlagLength M := by
  by_contra h0
  have heq : primaryFlagLength M = 0 := Nat.eq_zero_of_not_pos h0
  have hidx : (0 : Fin (primaryFlagLength M + 1)) = Fin.last (primaryFlagLength M) :=
    Fin.ext (by simp [heq])
  have htop := primaryFlag_last M
  rw [← hidx, primaryFlag_zero] at htop; exact bot_ne_top htop

private lemma primaryFlag_no_pinchpoint_between (M : QMatroid F E)
    (i : Fin (primaryFlagLength M)) {P : Submodule F E} (hP : IsPinchpoint (dLattice M) P)
    (h1 : primaryFlag M i.castSucc ≤ P) (h2 : P ≤ primaryFlag M i.succ) :
    P = primaryFlag M i.castSucc ∨ P = primaryFlag M i.succ := by
  rcases exists_primaryFlag_eq hP with ⟨j, rfl⟩
  have hj1 : i.1 ≤ j.1 := (primaryFlag_strictMono M).le_iff_le.mp h1
  have hj2 : j.1 ≤ i.1 + 1 := (primaryFlag_strictMono M).le_iff_le.mp h2
  rcases (by omega : j.1 = i.1 ∨ j.1 = i.1 + 1) with h | h
  · exact Or.inl (congrArg (primaryFlag M) (Fin.ext h))
  · exact Or.inr (congrArg (primaryFlag M) (Fin.ext h))

/-- Lemma 4.31 (`lem:prim_flag_free_seps`), part 1: every free separator of a nontrivial
$q$-matroid `M` lies in some consecutive primary-flag interval `[T i, T (i+1)]`. -/
theorem exists_mem_primaryFlag_Icc_of_isFreeSeparator [Nontrivial E] {M : QMatroid F E}
    {A : Submodule F E} (hA : IsFreeSeparator M A) :
    ∃ i : Fin (primaryFlagLength M),
      primaryFlag M i.castSucc ≤ A ∧ A ≤ primaryFlag M i.succ := by
  obtain ⟨L, U, hLp, hUp, hLA, hAU, hcov⟩ := exists_pinchpoint_bracket_of_isFreeSeparator hA
  rcases exists_primaryFlag_eq hLp with ⟨a, rfl⟩
  rcases exists_primaryFlag_eq hUp with ⟨b, rfl⟩
  have hab : a ≤ b := (primaryFlag_strictMono M).le_iff_le.mp (hLA.trans hAU)
  have hpos := primaryFlagLength_pos_of_nontrivial M
  by_cases hEq : a = b
  · subst hEq
    by_cases ha0 : a.1 = 0
    · have ha : a = (⟨0, hpos⟩ : Fin (primaryFlagLength M)).castSucc := Fin.ext ha0
      exact ⟨⟨0, hpos⟩, ha ▸ hLA,
        hAU.trans (ha ▸ (primaryFlag_strictMono M).monotone (Fin.castSucc_le_succ _))⟩
    · refine ⟨⟨a.1 - 1, by omega⟩, ((primaryFlag_strictMono M).monotone
        (Fin.le_iff_val_le_val.mpr (by simp))).trans hLA, ?_⟩
      have hEq' : (⟨a.1 - 1, by omega⟩ : Fin (primaryFlagLength M)).succ = a :=
        Fin.ext (by simp; omega)
      exact hEq'.symm ▸ hAU
  · have hlt : a.1 < b.1 := lt_of_le_of_ne hab (Fin.val_ne_of_ne hEq)
    have hsucc : b.1 = a.1 + 1 := by
      by_contra hne
      let c : Fin (primaryFlagLength M + 1) := ⟨a.1 + 1, by omega⟩
      have h1 : primaryFlag M a < primaryFlag M c :=
        primaryFlag_strictMono M (Fin.lt_def.mpr (by simp [c]))
      have h2 : primaryFlag M c < primaryFlag M b :=
        primaryFlag_strictMono M (Fin.lt_def.mpr (by simp [c]; omega))
      rcases hcov (primaryFlag M c) ((isPinchpoint_def _ _).mp (primaryFlag_isPinchpoint M c)).1
        h1.le h2.le with h | h
      · exact h1.ne' h
      · exact h2.ne h
    refine ⟨⟨a.1, by omega⟩, hLA, ?_⟩
    have hb : b = (⟨a.1, by omega⟩ : Fin (primaryFlagLength M)).succ := Fin.ext hsucc
    exact hb ▸ hAU

/-- Lemma 4.31 (`lem:prim_flag_free_seps`), covering branch: if `T (i+1)` covers `T i` in
`dLattice M`, then every subspace in `[T i, T (i+1)]` is a free separator and
`minor M (T i) (T (i+1))` is uniform. -/
theorem primaryFlag_interval_of_covers (M : QMatroid F E) (i : Fin (primaryFlagLength M))
    (hcov : ∀ D ∈ dLattice M,
      primaryFlag M i.castSucc ≤ D → D ≤ primaryFlag M i.succ →
        D = primaryFlag M i.castSucc ∨ D = primaryFlag M i.succ) :
    (∀ X : Submodule F E, primaryFlag M i.castSucc ≤ X → X ≤ primaryFlag M i.succ →
      IsFreeSeparator M X) ∧
      IsUniform (minor M (primaryFlag M i.castSucc) (primaryFlag M i.succ)) := by
  have h1 : ∀ X : Submodule F E, primaryFlag M i.castSucc ≤ X → X ≤ primaryFlag M i.succ →
      IsFreeSeparator M X := fun X h1X hX2 ↦ (isFreeSeparator_def M X).mpr fun Z hZ ↦ by
    have hD : Z ∈ dLattice M := isCyclicFlat_mem_dLattice hZ
    rcases ((isPinchpoint_def _ _).mp (primaryFlag_isPinchpoint M i.castSucc)).2 Z hD with
      hle | hge
    · exact Or.inl (hle.trans h1X)
    · rcases ((isPinchpoint_def _ _).mp (primaryFlag_isPinchpoint M i.succ)).2 Z hD with
        hle2 | hge2
      · rcases hcov Z hD hge hle2 with rfl | rfl
        · exact Or.inl h1X
        · exact Or.inr hX2
      · exact Or.inr (hX2.trans hge2)
  refine ⟨h1, ?_⟩
  rw [isUniform_iff_freeSeparators_eq_univ, Set.eq_univ_iff_forall]
  intro Y
  let iso :=
    intervalSubmoduleOrderIso ((primaryFlag_strictMono M).monotone (Fin.castSucc_le_succ i))
  set W := iso.symm Y
  have hWiso : (W.1.comap _).map _ = Y := iso.apply_symm_apply Y
  rw [mem_freeSeparators_iff, ← hWiso]
  exact (minor_isFreeSeparator_iff (primaryFlag_isFreeSeparator M i.castSucc)
    (primaryFlag_isFreeSeparator M i.succ) W.2.1 W.2.2).mpr (h1 W.1 W.2.1 W.2.2)

/-- Lemma 4.31 (`lem:prim_flag_free_seps`), non-covering branch: if `T (i+1)` does not cover `T i`
in `dLattice M`, then the only free separators in `[T i, T (i+1)]` are the endpoints `T i` and
`T (i+1)`, and `minor M (T i) (T (i+1))` is free-irreducible. -/
theorem primaryFlag_interval_of_not_covers (M : QMatroid F E) (i : Fin (primaryFlagLength M))
    (hncov : ∃ D ∈ dLattice M, primaryFlag M i.castSucc < D ∧ D < primaryFlag M i.succ) :
    (∀ X : Submodule F E, primaryFlag M i.castSucc ≤ X → X ≤ primaryFlag M i.succ →
      IsFreeSeparator M X → X = primaryFlag M i.castSucc ∨ X = primaryFlag M i.succ) ∧
      IsFreeIrreducible (minor M (primaryFlag M i.castSucc) (primaryFlag M i.succ)) := by
  have hAB_lt : primaryFlag M i.castSucc < primaryFlag M i.succ :=
    primaryFlag_strictMono M (Fin.castSucc_lt_succ (i := i))
  have h1 : ∀ X : Submodule F E, primaryFlag M i.castSucc ≤ X → X ≤ primaryFlag M i.succ →
      IsFreeSeparator M X → X = primaryFlag M i.castSucc ∨ X = primaryFlag M i.succ := by
    intro X h1X hX2 hXsep
    by_contra hnt; push Not at hnt
    have hlt1 : primaryFlag M i.castSucc < X := lt_of_le_of_ne h1X (Ne.symm hnt.1)
    have hlt2 : X < primaryFlag M i.succ := lt_of_le_of_ne hX2 hnt.2
    obtain ⟨L, U, hLp, hUp, hLX, hXU, hcovLU⟩ := exists_pinchpoint_bracket_of_isFreeSeparator hXsep
    have hL_le : L ≤ primaryFlag M i.castSucc :=
      (pinchpoints_total hLp (primaryFlag_isPinchpoint M i.castSucc)).elim id fun h ↦
        (primaryFlag_no_pinchpoint_between M i hLp h (hLX.trans hX2)).elim le_of_eq
          (fun hEq ↦ absurd (hEq ▸ hLX) (not_le_of_gt hlt2))
    have hU_ge : primaryFlag M i.succ ≤ U :=
      (pinchpoints_total (primaryFlag_isPinchpoint M i.succ) hUp).elim id fun h ↦
        (primaryFlag_no_pinchpoint_between M i hUp (h1X.trans hXU) h).elim
          (fun hEq ↦ absurd (hEq ▸ hXU) (not_le_of_gt hlt1)) (fun hEq ↦ hEq.symm.le)
    rcases hncov with ⟨D, hD, hD1, hD2⟩
    rcases hcovLU D hD (hL_le.trans hD1.le) (hD2.le.trans hU_ge) with hEq | hEq
    · exact not_le_of_gt hD1 (hEq ▸ hL_le)
    · exact not_le_of_gt hD2 (hEq ▸ hU_ge)
  refine ⟨h1, ?_⟩
  have : Nontrivial (↥(primaryFlag M i.succ) ⧸
      (primaryFlag M i.castSucc).comap (primaryFlag M i.succ).subtype) :=
    nontrivial_quotient_of_lt hAB_lt
  rw [isFreeIrreducible_iff_no_nontrivial_freeSeparator]
  intro Y hY
  let iso := intervalSubmoduleOrderIso hAB_lt.le
  set W := iso.symm Y
  have hWiso : (W.1.comap _).map _ = Y := iso.apply_symm_apply Y
  have hWsep : IsFreeSeparator M W.1 :=
    (minor_isFreeSeparator_iff (primaryFlag_isFreeSeparator M i.castSucc)
      (primaryFlag_isFreeSeparator M i.succ) W.2.1 W.2.2).mp (hWiso.symm ▸ hY)
  rcases h1 W.1 W.2.1 W.2.2 hWsep with hEq | hEq
  · left; rw [← hWiso, hEq]
    ext q; simp only [Submodule.mem_map, Submodule.mem_bot, Submodule.mkQ_apply]
    exact ⟨fun ⟨x, hx, hq⟩ ↦ hq ▸ (Submodule.Quotient.mk_eq_zero _).mpr hx,
      fun hq ↦ ⟨0, Submodule.zero_mem _, hq.symm⟩⟩
  · right; rw [← hWiso, hEq]
    have htop : (primaryFlag M i.succ).comap (primaryFlag M i.succ).subtype = ⊤ := by ext x; simp
    rw [htop, Submodule.map_top, Submodule.range_mkQ]

end PrimaryFlag

end

end

end Papers.arxiv_2412_13025
